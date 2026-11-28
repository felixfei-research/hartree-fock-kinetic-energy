"""Density-response diagnostics for two-electron HeH3(3+).

The first decomposition is an identity for the computed wave function.
The relative-Fisher identity requires a strictly positive reference density
and justified integration limits. The exploratory relative-Fisher fields here
are rejected diagnostics: the Gaussian orbital has tiny nodal tails and the
weighted integrals are not grid converged. They are kept for audit only.
Replacing the Weizsaecker potential by the local HF potential would also
require continuum stationarity. No diagnostic is a continuum error bound.
"""
import os
os.environ.setdefault('OMP_NUM_THREADS', '2')
os.environ.setdefault('OPENBLAS_NUM_THREADS', '2')
import argparse, json, time
from pathlib import Path
import numpy as np
import scipy
from pyscf import gto, scf, dft, lib, __version__ as pyscf_version

lib.num_threads(2)

def run(basis, outdir):
    started = time.time()
    outdir = Path(outdir); outdir.mkdir(parents=True, exist_ok=True)
    atoms = [('He',(-1.8,0,0)), ('H',(1.8,-2.7,0)),
             ('H',(1.8,0,0)), ('H',(1.8,2.7,0))]
    mol = gto.M(atom=atoms, unit='Bohr', basis=basis, charge=3,
                spin=0, verbose=0, max_memory=1200)
    eri = mol.intor('int2e', aosym='s8')
    t = mol.intor_symmetric('int1e_kin')
    vn = mol.intor_symmetric('int1e_nuc')
    s = mol.intor_symmetric('int1e_ovlp')
    mf = scf.RHF(mol); mf._eri=eri
    mf.conv_tol=1e-13; mf.conv_tol_grad=1e-10; mf.max_cycle=200
    mf.kernel()
    if not mf.converged: raise RuntimeError('HF did not converge')
    c=mf.mo_coeff; n=c.shape[1]; h=c.T@mf.get_hcore()@c
    ii,jj=np.tril_indices(n); weights=np.where(ii==jj,1.,np.sqrt(2.))
    def unpack(v):
        z=np.zeros((n,n)); z[ii,jj]=v/weights; z[jj,ii]=z[ii,jj]
        return z
    def action(v):
        z=unpack(v)
        _,k=scf.hf.dot_eri_dm(eri,c@z@c.T,hermi=0,with_j=False)
        a=h@z+z@h.T+c.T@k@c
        return weights*(a[ii,jj]+a[jj,ii])/2
    guess=np.zeros(len(ii)); guess[0]=1
    ok,e,vecs=lib.davidson1(lambda vs:[action(v) for v in vs], [guess],
        h.diagonal()[ii]+h.diagonal()[jj], nroots=1,tol=1e-13,
        tol_residual=5e-10,max_cycle=250,max_space=40,lindep=1e-20,verbose=0)
    if not ok[0]: raise RuntimeError('FCI did not converge')
    v=vecs[0]/np.linalg.norm(vecs[0]); z=unpack(v)
    dm_fci=c@(2*z@z.T)@c.T; dm_hf=mf.make_rdm1(); delta=dm_fci-dm_hf
    tf=float(np.einsum('ij,ji',t,dm_fci)); th=float(np.einsum('ij,ji',t,dm_hf))
    j0=mf.get_j(dm=np.outer(c[:,0],c[:,0]))
    linear_response=-float(np.einsum('ij,ji',vn+j0,delta))
    out={'basis':basis,'geometry_bohr':atoms,'nao':n,
         'E_HF_total':float(mf.e_tot),'E_FCI_total':float(v@action(v)+mol.energy_nuc()),
         'T_HF':th,'T_FCI':tf,'delta_T':tf-th,
         'FCI_residual_norm':float(np.linalg.norm(action(v)-(v@action(v))*v)),
         'density_trace_HF':float(np.einsum('ij,ji',s,dm_hf)),
         'density_trace_FCI':float(np.einsum('ij,ji',s,dm_fci)),
         'minus_HF_effective_potential_delta_n':linear_response,
         'environment':{'pyscf':pyscf_version,'numpy':np.__version__,'scipy':scipy.__version__},
         'quadrature':[]}
    np.savez_compressed(outdir/'density_matrices.npz', dm_fci=dm_fci,dm_hf=dm_hf,
        mo_coeff=c,pair_amplitude=z,kinetic=t,overlap=s,nuclear_potential=vn,
        hartree_orbital=j0)
    del eri
    for level in (4,5,6):
        grid=dft.gen_grid.Grids(mol); grid.level=level; grid.build()
        row={'level':level,'points':len(grid.weights),'N_FCI':0.,'N_HF':0.,
             'TW_FCI':0.,'TW_HF':0.,'relative_fisher':0.,
             'weizsaecker_linear':0.,'relative_integral_omitted_abs_density':0.,
             'minimum_phi_on_relevant_grid':None}
        for start in range(0,len(grid.weights),3000):
            xyz=grid.coords[start:start+3000]; w=grid.weights[start:start+3000]
            ao=dft.numint.eval_ao(mol,xyz,deriv=2)
            rho=dft.numint.eval_rho(mol,ao[:4],dm_fci,xctype='GGA',hermi=1)
            phi=ao[0]@c[:,0]; grad_phi=ao[1:4]@c[:,0]
            m=2*phi**2; grad_m=4*phi[None,:]*grad_phi
            lapl_phi=(ao[4]+ao[7]+ao[9])@c[:,0]
            nden=rho[0]; grad_n=rho[1:4]
            row['N_FCI']+=float(w@nden); row['N_HF']+=float(w@m)
            goodn=nden>1e-24; goodm=m>1e-24
            row['TW_FCI']+=float(w[goodn]@(np.sum(grad_n[:,goodn]**2,axis=0)/nden[goodn]))/8
            row['TW_HF']+=float(w[goodm]@(np.sum(grad_m[:,goodm]**2,axis=0)/m[goodm]))/8
            valid=(nden>1e-20)&(m>1e-20)
            g=grad_n[:,valid]/nden[None,valid]-grad_m[:,valid]/m[None,valid]
            row['relative_fisher']+=float(w[valid]@(nden[valid]*np.sum(g*g,axis=0)))/8
            vw=-0.5*lapl_phi[valid]/phi[valid]
            row['weizsaecker_linear']+=float(w[valid]@(vw*(nden[valid]-m[valid])))
            row['relative_integral_omitted_abs_density']+=float(np.abs(w[~valid])@np.abs(nden[~valid]-m[~valid]))
            if np.any(valid):
                pp=float(np.min(phi[valid]))
                old=row['minimum_phi_on_relevant_grid']
                row['minimum_phi_on_relevant_grid']=pp if old is None else min(old,pp)
        row['same_density_excess']=tf-row['TW_FCI']
        row['density_relaxation']=row['TW_FCI']-th
        row['HF_TW_defect']=row['TW_HF']-th
        row['relative_fisher_identity_defect']=row['TW_FCI']-row['TW_HF']-row['weizsaecker_linear']-row['relative_fisher']
        row['finite_basis_HF_Euler_defect']=row['weizsaecker_linear']-linear_response
        row['three_term_sum_with_Euler_defect']=row['same_density_excess']+linear_response+row['relative_fisher']+row['finite_basis_HF_Euler_defect']+row['HF_TW_defect']
        out['quadrature'].append(row)
        print(json.dumps(row),flush=True)
    # A section of the density is a visualization, not a population partition.
    xx=np.linspace(-4.8,4.8,241); yy=np.linspace(-5.5,5.5,251)
    xg,yg=np.meshgrid(xx,yy,indexing='xy'); xyz=np.c_[xg.ravel(),yg.ravel(),np.zeros(xg.size)]
    nf=[]; nh=[]
    for start in range(0,len(xyz),3000):
        ao=dft.numint.eval_ao(mol,xyz[start:start+3000])
        nf.extend(np.einsum('pi,ij,pj->p',ao,dm_fci,ao).tolist())
        nh.extend(np.einsum('pi,ij,pj->p',ao,dm_hf,ao).tolist())
    np.savez_compressed(outdir/'density_slice.npz',x=xx,y=yy,
                        n_fci=np.array(nf).reshape(xg.shape),n_hf=np.array(nh).reshape(xg.shape))
    out['seconds']=time.time()-started
    (outdir/'density_response.json').write_text(json.dumps(out,indent=2))
    return out

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--basis',default='cc-pvqz')
    p.add_argument('--output',default=str(Path(__file__).resolve().parents[1]/'reruns'/'density'))
    args=p.parse_args(); print(json.dumps(run(args.basis,args.output)),flush=True)
