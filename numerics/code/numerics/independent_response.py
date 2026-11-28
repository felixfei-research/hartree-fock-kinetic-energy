"""Independent dense alpha-beta FCI and Hellmann--Feynman consistency check.

The full M_S=0 Hamiltonian contains singlets and triplets. It is assembled
explicitly in a fixed orthonormal MO basis using a transformed four-index
integral tensor, not the archive's AO exchange-contraction pair solver.
All nuclei, AO functions and electron repulsion integrals remain fixed while
multiplying the true AO kinetic operator by s.
"""
import os
os.environ.setdefault('OMP_NUM_THREADS','2');os.environ.setdefault('OPENBLAS_NUM_THREADS','2')
from pathlib import Path
import json,time,sys,platform,argparse
import numpy as np
import scipy
from scipy.linalg import eigh
from pyscf import gto,scf,ao2mo,fci,lib
import pyscf
lib.num_threads(2)
package=Path(__file__).resolve().parents[2]
p=argparse.ArgumentParser();p.add_argument('--reference-dir',type=Path,default=package/'data/molecules');p.add_argument('--output',type=Path,default=package/'reruns/numerics/independent_response.json');args=p.parse_args()
args.output.parent.mkdir(parents=True,exist_ok=True)
tm=time.time();R=1.8;b=2.7;basis='cc-pvtz'
mol=gto.M(atom=[('He',(-R,0,0)),('H',(R,-b,0)),('H',(R,0,0)),('H',(R,b,0))],unit='Bohr',basis=basis,charge=3,spin=0,verbose=0,max_memory=2000)
t=mol.intor_symmetric('int1e_kin');v=mol.intor_symmetric('int1e_nuc');eri=mol.intor('int2e',aosym='s8');enuc=mol.energy_nuc()
mf=scf.RHF(mol);mf._eri=eri;mf.conv_tol=1e-14;mf.conv_tol_grad=1e-11;mf.kernel()
if not mf.converged:mf=mf.newton().run(conv_tol=1e-14)
c=mf.mo_coeff;n=c.shape[1];tt=c.T@t@c;vv=c.T@v@c
em=ao2mo.restore(1,ao2mo.kernel(mol,c,compact=True),n)
w=em.transpose(0,2,1,3).reshape(n*n,n*n).copy();tkron=np.kron(tt,np.eye(n))+np.kron(np.eye(n),tt)
h=np.kron(tt+vv,np.eye(n))+np.kron(np.eye(n),tt+vv)+w
assert np.max(abs(h-h.T))<1e-10
es,us=eigh(h,subset_by_index=[0,2],driver='evr')
cc=us[:,0].reshape(n,n);dm=cc@cc.T+cc.T@cc
th=float(np.einsum('ij,ji',t,mf.make_rdm1()));tf=float(np.einsum('ij,ji',tt,dm));dt=tf-th
res=[float(np.linalg.norm(h@us[:,k]-es[k]*us[:,k])) for k in range(len(es))]
ss=[float(np.linalg.norm(us[:,k].reshape(n,n)-us[:,k].reshape(n,n).T)) for k in range(len(es))]
calc=fci.direct_spin1.FCI(mol);calc.conv_tol=1e-14;calc.max_cycle=200
ed,cd=calc.kernel(tt+vv,em,n,(1,1));dmd=calc.make_rdm1(cd,n,(1,1));td=float(np.einsum('ij,ji',tt,dmd))
refdir=args.reference_dir
old=json.loads((refdir/'tz_reference.json').read_text())
assert old['R_bohr']==R and old['b_bohr']==b
kin_norm=float(2*eigh(tt,eigvals_only=True)[-1]);gap=float(es[1]-es[0])
out={'system':'HeH3+3','R_bohr':R,'b_bohr':b,'basis':basis,'nao':n,'dimension_Ms0':n*n,'E_nuclear':enuc,'RHF_converged':bool(mf.converged),'E_RHF':float(mf.e_tot),'T_RHF':th,'E_FCI_dense':float(es[0]+enuc),'T_FCI_dense':tf,'deltaT_dense':dt,'dense_levels_electronic':es.tolist(),'dense_residuals':res,'ground_symmetric_pair_defect':ss[0],'spatial_exchange_defects':ss,'FCI_ground_gap':gap,'FCI_RDM_trace':float(np.trace(dm)),'pyscf_FCI_converged':bool(calc.converged),'pyscf_FCI_energy_difference':float(ed-es[0]),'pyscf_FCI_T_difference':td-tf,'archive_energy_difference':float(es[0]+enuc-old['reference_E']),'archive_T_difference':tf-old['reference_T'],'archive_deltaT_difference':dt-old['reference_deltaT'],'kinetic_operator_norm':kin_norm,'conditional_residual_T_error_estimate':2*kin_norm*res[0]/gap,'conditional_error_note':'Residual/gap expression is a floating-point finite-matrix estimate; no outward rounding or continuum error bound.','response':[]}
for step in [1e-3,5e-4,1e-4]:
 row={'step':step}
 for sign in [-1,1]:
  s=1+sign*step;hp=h+sign*step*tkron
  ep=eigh(hp,subset_by_index=[0,0],driver='evr',eigvals_only=True)[0]
  fh=scf.RHF(mol);fh._eri=eri;hh=s*t+v;fh.get_hcore=lambda *args:hh;fh.conv_tol=1e-14;fh.conv_tol_grad=1e-11;fh.max_cycle=200;fh.kernel(dm0=mf.make_rdm1())
  if not fh.converged:fh=fh.newton().run(conv_tol=1e-14)
  if not fh.converged:raise RuntimeError('HF response not converged')
  label='plus' if sign>0 else 'minus';row['E_FCI_'+label]=float(ep+enuc);row['E_RHF_'+label]=float(fh.e_tot)
 row['T_FCI_derivative']=(row['E_FCI_plus']-row['E_FCI_minus'])/(2*step)
 row['T_RHF_derivative']=(row['E_RHF_plus']-row['E_RHF_minus'])/(2*step)
 row['deltaT_derivative']=row['T_FCI_derivative']-row['T_RHF_derivative']
 row['FCI_derivative_error']=row['T_FCI_derivative']-tf;row['RHF_derivative_error']=row['T_RHF_derivative']-th;row['deltaT_derivative_error']=row['deltaT_derivative']-dt
 out['response'].append(row);print(json.dumps(row),flush=True)
out['environment']={'python':platform.python_version(),'numpy':np.__version__,'scipy':scipy.__version__,'pyscf':pyscf.__version__,'threads':lib.num_threads()};out['seconds']=time.time()-tm
args.output.write_text(json.dumps(out,indent=2));print(json.dumps(out),flush=True)
