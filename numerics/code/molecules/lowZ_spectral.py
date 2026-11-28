"""Low-Z pair-sector gaps and an earlier conservative HF-bound diagnostic.

The determinant margin is reported only as a diagnostic. No interval arithmetic
or continuum certification is implemented. A nonpositive margin certifies nothing.
"""
import os
os.environ.setdefault('OMP_NUM_THREADS','2')
os.environ.setdefault('OPENBLAS_NUM_THREADS','2')
import argparse,json
from pathlib import Path
import numpy as np
from pyscf import gto,scf,lib
from scipy.linalg import eigh
lib.num_threads(2)

def sector(h,t,c,eri,triplet=False):
 n=len(h);ii,jj=np.tril_indices(n,-1 if triplet else 0); scale=np.where(ii==jj,1,np.sqrt(2));sgn=-1 if triplet else 1
 def unpack(v):
  cc=np.zeros_like(h);cc[ii,jj]=v/scale;cc[jj,ii]=sgn*cc[ii,jj];return cc
 def act(v):
  cc=unpack(v);_,k=scf.hf.dot_eri_dm(eri,c@cc@c.T,hermi=0,with_j=False);y=h@cc+cc@h.T+c.T@k@c;return scale*(y[ii,jj]+sgn*y[jj,ii])*.5
 diag=h.diagonal()[ii]+h.diagonal()[jj];nr=1 if triplet else 2; guesses=[]
 for j in np.argsort(diag)[:nr]:v=np.zeros(len(ii));v[j]=1;guesses.append(v)
 ok,en,vec=lib.davidson1(lambda xs:[act(x) for x in xs],guesses,diag,nroots=nr,tol=1e-13,tol_residual=2e-9,max_cycle=200,max_space=40,lindep=1e-20,verbose=0)
 rows=[]
 for o,e,v in zip(ok,en,vec):
  v/=np.linalg.norm(v);av=act(v);ev=float(v@av);cc=unpack(v);dm=cc@cc.T+cc.T@cc
  rows.append(dict(energy_electronic=ev,residual=float(np.linalg.norm(av-ev*v)),T=float(np.einsum('ij,ji->',dm,t)),converged=bool(o)))
 return rows

def compute(R,b,basis):
 atom=[('He',(-R,0,0)),('H',(R,-b,0)),('H',(R,0,0)),('H',(R,b,0))]
 mol=gto.M(atom=atom,unit='Bohr',charge=3,spin=0,basis=basis,verbose=0,max_memory=1600)
 eri=mol.intor('int2e',aosym='s8');mf=scf.RHF(mol);mf._eri=eri;mf.conv_tol=1e-13;mf.conv_tol_grad=1e-9;mf.kernel()
 c=mf.mo_coeff;h=c.T@mf.get_hcore()@c;t=c.T@mol.intor_symmetric('int1e_kin')@c
 sing=sector(h,t,c,eri);trip=sector(h,t,c,eri,True)
 j,k=mf.get_jk(dm=np.outer(c[:,0],c[:,0]));kv=c[:,1:].T@k@c[:,1:];knorm=float(np.linalg.eigvalsh(kv)[-1]);eref=mf.e_tot-mol.energy_nuc()
 margin=sing[0]['energy_electronic']+min(sing[1]['energy_electronic'],trip[0]['energy_electronic'])-2*eref-knorm
 ep=np.linalg.eigvalsh(h)
 return dict(system='HeH3+3',R_bohr=R,b_bohr=b,basis=basis,singlet=sing,triplet=trip,singlet_triplet_gap=trip[0]['energy_electronic']-sing[0]['energy_electronic'],singlet_gap=sing[1]['energy_electronic']-sing[0]['energy_electronic'],virtual_exchange_norm=knorm,earlier_determinant_margin_diagnostic=margin,one_electron_eigenvalues=ep[:4].tolist(),singlet_third_level_floor=min(2*ep[1],ep[0]+ep[2]),triplet_second_level_floor=ep[0]+ep[2],note='Floating-point diagnostics only. Positive margin would require independent derivation and rigorous spectral bounds; nonpositive margin gives no global-HF certificate.')

if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--R',type=float,default=1.8);p.add_argument('--b',type=float,default=2.7);p.add_argument('--basis',default='cc-pvqz');p.add_argument('--output',default=str(Path(__file__).resolve().parents[2]/'reruns/numerics/main_spectrum_qz.json'));a=p.parse_args();output=Path(a.output);output.parent.mkdir(parents=True,exist_ok=True);x=compute(a.R,a.b,a.basis);output.write_text(json.dumps(x,indent=2));print(json.dumps(x),flush=True)
