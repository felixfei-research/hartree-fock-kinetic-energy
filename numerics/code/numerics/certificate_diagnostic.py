"""Sharper finite-basis determinant lower-bound diagnostic.

All eigenvalues are floating-point diagnostics, not interval certificates.
Coulomb contraction in AO space; K is subtracted only in the singles sector.
"""
import os
os.environ.setdefault('OMP_NUM_THREADS','2');os.environ.setdefault('OPENBLAS_NUM_THREADS','2')
import json,argparse,time
from pathlib import Path
import numpy as np
from scipy.linalg import eigh
from pyscf import gto,scf,lib
lib.num_threads(2)
p=argparse.ArgumentParser();p.add_argument('--basis',default='cc-pvtz');p.add_argument('--output',type=Path);a=p.parse_args()
output=a.output or Path(__file__).resolve().parents[2]/'reruns/numerics'/('certificate_'+a.basis+'.json')
output.parent.mkdir(parents=True,exist_ok=True)
t0=time.time(); R=1.8;b=2.7
mol=gto.M(atom=[('He',(-R,0,0)),('H',(R,-b,0)),('H',(R,0,0)),('H',(R,b,0))],unit='Bohr',basis=a.basis,charge=3,spin=0,verbose=0,max_memory=1800)
eri=mol.intor('int2e',aosym='s8');s=mol.intor_symmetric('int1e_ovlp');h_ao=mol.intor_symmetric('int1e_kin')+mol.intor_symmetric('int1e_nuc')
f=scf.RHF(mol);f._eri=eri;f.conv_tol=1e-14;f.conv_tol_grad=1e-10;f.max_cycle=200;f.kernel()
if not f.converged:f=f.newton().run(conv_tol=1e-14)
c=f.mo_coeff;h=c.T@h_ao@c;n=len(h);eref=f.e_tot-mol.energy_nuc()
j,k=f.get_jk(dm=np.outer(c[:,0],c[:,0]));kv=c[:,1:].T@k@c[:,1:]
hh=c.T@(h_ao+j)@c;eps0=float(hh[0,0]);heps=eigh(hh,eigvals_only=True)
out={'R_bohr':R,'b_bohr':b,'basis':a.basis,'nao':n,'E_RHF':float(f.e_tot),'RHF_converged':bool(f.converged),'hartree_ground_difference':float(heps[0]-eps0),'hartree_gap':float(heps[1]-heps[0]),'RHF_global_lower_energy_diagnostic':float(f.e_tot+2*(heps[0]-eps0)),'hartree_orbital_residual':float(np.linalg.norm(hh[:,0]-eps0*np.eye(n)[:,0])),'virtual_exchange_norm':float(eigh(kv,eigvals_only=True)[-1]),'sectors':{}}
for trip in [False,True]:
 ii,jj=np.tril_indices(n,-1 if trip else 0);mask=(ii+jj)>0;ii=ii[mask];jj=jj[mask];sign=-1 if trip else 1;scales=np.where(ii==jj,1,np.sqrt(2));single=(jj==0);idx=np.flatnonzero(single)
 def unpack(v):
  cc=np.zeros((n,n));cc[ii,jj]=v/scales;cc[jj,ii]=sign*cc[ii,jj];return cc
 def act(v):
  cc=unpack(v);_,kk=scf.hf.dot_eri_dm(eri,c@cc@c.T,hermi=0,with_j=False)
  y=h@cc+cc@h.T+c.T@kk@c
  z=scales*(y[ii,jj]+sign*y[jj,ii])*.5-eref*v
  z[idx]-=kv@v[idx]
  return z
 diag=h.diagonal()[ii]+h.diagonal()[jj]-eref;diag[idx]-=np.diag(kv)
 guesses=[]
 for z in idx[:min(4,len(idx))]:
  v=np.zeros(len(ii));v[z]=1;guesses.append(v)
 ok,en,vs=lib.davidson1(lambda xs:[act(v) for v in xs],guesses,diag,nroots=2,tol=1e-13,tol_residual=5e-10,max_cycle=200,max_space=40,lindep=1e-20,verbose=0)
 out['sectors']['triplet' if trip else 'singlet_Q']=[{'eigenvalue':float(v@act(v)/(v@v)),'residual':float(np.linalg.norm(act(v)-e*v)),'converged':bool(o),'single_weight':float(v[idx]@v[idx])} for o,e,v in zip(ok,en,vs)]
 print(json.dumps(out['sectors']),flush=True)
out['seconds']=time.time()-t0
with output.open('w') as file:json.dump(out,file,indent=2)
print(json.dumps(out),flush=True)
