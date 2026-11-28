"""Reproducible complex GHF multistart cross-check, not global certification."""
import os
os.environ.setdefault('OMP_NUM_THREADS','2')
os.environ.setdefault('OPENBLAS_NUM_THREADS','2')
import json,argparse
from pathlib import Path
import numpy as np
from scipy.linalg import eigh,block_diag
from pyscf import gto,scf,lib
lib.num_threads(2)

p=argparse.ArgumentParser();p.add_argument('--system',choices=['HeH3+3','lowZ'],default='HeH3+3',help='lowZ is an explicit alias for HeH3+3');p.add_argument('--R',type=float,default=1.8);p.add_argument('--b',type=float,default=2.7);p.add_argument('--starts',type=int,default=24);p.add_argument('--output',default=str(Path(__file__).resolve().parents[2]/'reruns/molecules/lowZ_interior_ghf_multistart.json'));a=p.parse_args()
if a.system=='lowZ':a.system='HeH3+3'
output=Path(a.output);output.parent.mkdir(parents=True,exist_ok=True)
atom=[('He',(-a.R,0,0)),('H',(a.R,-a.b,0)),('H',(a.R,0,0)),('H',(a.R,a.b,0))];charge=3
mol=gto.M(atom=atom,charge=charge,unit='Bohr',basis='cc-pvtz',spin=0,verbose=0,max_memory=1600)
s=mol.intor_symmetric('int1e_ovlp'); w,v=eigh(s); x=(v*w**-.5)@v.T
xx=block_diag(x,x); t=block_diag(mol.intor_symmetric('int1e_kin'),mol.intor_symmetric('int1e_kin'))
rng=np.random.default_rng(27112026)
out=[]
for k in range(a.starts):
    z=rng.normal(size=(2*mol.nao,2))
    if k>=a.starts//2:z=z+1j*rng.normal(size=z.shape)
    q=np.linalg.qr(z)[0]; c=xx@q; dm=c@c.conj().T
    mf=scf.GHF(mol); mf.verbose=0; mf.conv_tol=1e-12; mf.conv_tol_grad=1e-8; mf.max_cycle=200
    mf.kernel(dm0=dm)
    if not mf.converged:mf=mf.newton().run(conv_tol=1e-12)
    out.append({'start':k,'complex_initial':k>=a.starts//2,'converged':bool(mf.converged),'energy':float(mf.e_tot),'kinetic':float(np.einsum('ij,ji->',t,mf.make_rdm1()).real),'S2':float(mf.spin_square()[0])})
    print(out[-1],flush=True)
output.write_text(json.dumps({'system':a.system,'R_bohr':a.R,'b_bohr':a.b,'basis':'cc-pvtz','seed':27112026,'note':'Numerical multistart only; not a global optimality proof.','runs':out},indent=2))
