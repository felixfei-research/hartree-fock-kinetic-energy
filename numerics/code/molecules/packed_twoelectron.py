"""Memory-conscious two-electron singlet calculation with packed AO integrals.

Hamiltonian acts on a symmetric pair-amplitude matrix C by h C + C h^T
plus its Coulomb exchange contraction. Independent implementation adapted
from the earlier research archive's packed_solver.py, verified against the
ordinary PySCF FCI driver at TZ. All residuals are floating-point diagnostics.
"""
import os
os.environ.setdefault('OMP_NUM_THREADS','2')
os.environ.setdefault('OPENBLAS_NUM_THREADS','2')
import argparse,json,time
from pathlib import Path
import numpy as np
from pyscf import gto,scf,lib
from scipy.linalg import eigh
lib.num_threads(2)

def solve(R,b,basis,atom_override=None):
    tm=time.time()
    atom=[('He',(-R,0,0)),('H',(R,-b,0)),('H',(R,0,0)),('H',(R,b,0))]
    if atom_override is not None: atom=atom_override
    basis_spec=basis
    if basis=='He5Z_HQZ': basis_spec={'He':'cc-pv5z','H':'cc-pvqz'}
    if basis=='augHeQZ_HQZ': basis_spec={'He':'aug-cc-pvqz','H':'cc-pvqz'}
    mol=gto.M(atom=atom,unit='Bohr',basis=basis_spec,charge=3,spin=0,verbose=0,max_memory=1600)
    eri=mol.intor('int2e',aosym='s8'); s=mol.intor_symmetric('int1e_ovlp'); t=mol.intor_symmetric('int1e_kin')
    hf=scf.RHF(mol); hf._eri=eri; hf.conv_tol=1e-13; hf.conv_tol_grad=1e-9; hf.max_cycle=200; hf.kernel()
    if not hf.converged: hf=hf.newton().run(conv_tol=1e-13)
    c=hf.mo_coeff; h=c.T@hf.get_hcore()@c; tt=c.T@t@c; n=len(h)
    i,j=np.tril_indices(n); scales=np.where(i==j,1,np.sqrt(2))
    def unpack(v):
        cc=np.zeros((n,n)); cc[i,j]=v/scales; cc[j,i]=cc[i,j]; return cc
    def act(v):
        cc=unpack(v); _,k=scf.hf.dot_eri_dm(eri,c@cc@c.T,hermi=0,with_j=False)
        y=h@cc+cc@h.T+c.T@k@c
        return scales*(y[i,j]+y[j,i])*.5
    diag=h.diagonal()[i]+h.diagonal()[j]
    guess=np.zeros(len(i)); guess[0]=1
    ok,e,vs=lib.davidson1(lambda xs:[act(v) for v in xs],[guess],diag,nroots=1,tol=2e-13,tol_residual=2e-9,max_cycle=200,max_space=35,lindep=1e-20,verbose=0)
    v=vs[0]/np.linalg.norm(vs[0]); av=act(v); ef=float(v@av); residual=float(np.linalg.norm(av-ef*v)); cc=unpack(v); dm=2*cc@cc.T
    st=hf.stability(internal=True,external=True,return_status=True)
    # Explicit closed-shell Hessians, using the same equations as stability.
    j0,k0=hf.get_jk(dm=np.outer(c[:,0],c[:,0])); ff=c.T@(hf.get_hcore()+2*j0-k0)@c
    cv=c[:,1:]; jj=cv.T@j0@cv; kk=cv.T@k0@cv; dd=ff[1:,1:]-ff[0,0]*np.eye(n-1)
    hm={name:float(eigh(a,eigvals_only=True,subset_by_index=[0,0])[0]) for name,a in [('rhf_internal',4*(dd+3*kk-jj)),('rhf_to_uhf',dd-jj-kk),('real_to_complex',dd-jj+kk)]}
    eps=eigh(hf.get_hcore(),s,eigvals_only=True)
    grad=hf.nuc_grad_method().kernel()
    out=dict(system='HeH3+3',R_bohr=R,b_bohr=b,basis=basis,nao=n,E_nuclear=float(mol.energy_nuc()),E_RHF=float(hf.e_tot),T_RHF=float(2*tt[0,0]),E_FCI=ef+mol.energy_nuc(),T_FCI=float(np.einsum('ij,ji->',dm,tt)),deltaT=float(np.einsum('ij,ji->',dm,tt)-2*tt[0,0]),FCI_residual=residual,FCI_converged=bool(ok[0]),pair_normalization=float(np.linalg.norm(cc)),RDM_trace=float(np.trace(dm)),natural_occupations=np.linalg.eigvalsh(dm)[::-1].tolist(),RHF_internal_stable=bool(st[2]),RHF_external_stable=bool(st[3]),hessian_minima=hm,one_electron_energy=float(eps[0]+mol.energy_nuc()),vertical_ionization_energy=float(eps[0]-ef),HF_nuclear_energy_gradient_Eh_per_bohr=grad.tolist(),packed_integral_bytes=int(eri.nbytes),seconds=time.time()-tm,geometry_bohr=atom)
    return out

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--R',type=float,default=1.8);p.add_argument('--b',type=float,default=2.7);p.add_argument('--basis',default='cc-pvqz');p.add_argument('--output',required=True);a=p.parse_args()
    output=Path(a.output);output.parent.mkdir(parents=True,exist_ok=True)
    out=solve(a.R,a.b,a.basis);output.write_text(json.dumps(out,indent=2));print(json.dumps(out),flush=True)
