"""QZ targeted complex-GHF checks. Numerical searches, not global proof."""
import os
os.environ.setdefault('OMP_NUM_THREADS','2');os.environ.setdefault('OPENBLAS_NUM_THREADS','2')
from pathlib import Path
import json,time,argparse
import numpy as np
from scipy.linalg import block_diag,eigh
from pyscf import gto,scf,lib
lib.num_threads(2)
package=Path(__file__).resolve().parents[2]
p=argparse.ArgumentParser();p.add_argument('--output',type=Path,default=package/'reruns/numerics/ghf_qz_targeted.json');p.add_argument('--starts',type=int,default=5,choices=range(1,7));args=p.parse_args();args.output.parent.mkdir(parents=True,exist_ok=True)
tm=time.time();seed=2711202607;rng=np.random.default_rng(seed)
mol=gto.M(atom=[('He',(-1.8,0,0)),('H',(1.8,-2.7,0)),('H',(1.8,0,0)),('H',(1.8,2.7,0))],unit='Bohr',basis='cc-pvqz',charge=3,spin=0,verbose=0,max_memory=1800)
f=scf.RHF(mol);f.conv_tol=1e-13;f.conv_tol_grad=1e-10;f.kernel();c=f.mo_coeff;n=c.shape[1];cc=block_diag(c,c);tt=block_diag(mol.intor_symmetric('int1e_kin'),mol.intor_symmetric('int1e_kin'))
trials=[]
x=np.zeros((2*n,2));x[0,0]=x[n,1]=np.sqrt(.5);x[1,0]=np.sqrt(.5);x[n+1,1]=-np.sqrt(.5);trials.append(('opposite_spin_45deg',x))
x=np.zeros((2*n,2));x[0,0]=1;x[1,1]=1;trials.append(('fully_polarized_low_MO',x))
for complex_initial in [False,True]:
 for case in range(2):
  q=np.zeros((2*n,2),dtype=complex if complex_initial else float);loc=rng.normal(size=(8,2))
  if complex_initial:loc=loc+1j*rng.normal(size=(8,2))
  loc=np.linalg.qr(loc)[0];q[np.r_[np.arange(4),n+np.arange(4)],:]=loc;trials.append((('complex' if complex_initial else 'real')+'_low4_'+str(case),q))
out={'system':'HeH3+3','R_bohr':1.8,'b_bohr':2.7,'basis':'cc-pvqz','nao':n,'seed':seed,'E_RHF':float(f.e_tot),'runs':[],'scope':'Targeted finite-basis multistart evidence; not a global certificate.'}
for label,u in trials[:args.starts]:
 trial=cc@u;mf=scf.GHF(mol);mf._eri=f._eri;mf.conv_tol=1e-13;mf.conv_tol_grad=1e-9;mf.max_cycle=200;mf.kernel(dm0=trial@trial.conj().T)
 if not mf.converged:mf=mf.newton().run(conv_tol=1e-13)
 row={'label':label,'converged':bool(mf.converged),'E':float(mf.e_tot),'E_minus_RHF':float(mf.e_tot-f.e_tot),'T':float(np.einsum('ij,ji',tt,mf.make_rdm1()).real),'S2':float(mf.spin_square()[0])};out['runs'].append(row);out['complete']=False;args.output.write_text(json.dumps(out,indent=2));print(json.dumps(row),flush=True)
out['seconds']=time.time()-tm;out['complete']=True;args.output.write_text(json.dumps(out,indent=2))
