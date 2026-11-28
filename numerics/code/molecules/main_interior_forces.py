"""Finite-difference FCI nuclear forces at the recommended low-Z geometry.

Default: reuse the bundled centre-point energy and recompute four displaced
geometries. --recompute-center also recomputes the centre, for a fresh run
independent of previously saved numerical data.
"""
import argparse,json
from pathlib import Path
from packed_twoelectron import solve

def main():
 p=argparse.ArgumentParser()
 p.add_argument('--output',type=Path,default=Path(__file__).resolve().parents[2]/'reruns/molecules/lowZ_main_interior_forces_qz.json')
 p.add_argument('--center-data',type=Path,default=Path(__file__).resolve().parents[2]/'data/molecules/lowZ_robustness_qz.jsonl')
 p.add_argument('--recompute-center',action='store_true')
 a=p.parse_args();a.output.parent.mkdir(parents=True,exist_ok=True)
 R0,b0,step=1.8,2.7,.005
 if a.recompute_center or not a.center_data.exists():
  base=solve(R0,b0,'cc-pvqz')
 else:
  matches=[x for x in map(json.loads,a.center_data.read_text().splitlines()) if x['R_bohr']==R0 and x['b_bohr']==b0 and x['basis']=='cc-pvqz']
  base=matches[0] if matches else solve(R0,b0,'cc-pvqz')
 rows=[]
 for R,b in [(R0-step,b0),(R0+step,b0),(R0,b0-step),(R0,b0+step)]:
  x=solve(R,b,'cc-pvqz');rows.append(x);print(R,b,x['E_FCI'],flush=True)
 g={}
 for name in ['FCI','RHF']:
  g['dE_'+name+'_dR']=(rows[1]['E_'+name]-rows[0]['E_'+name])/(2*step)
  g['dE_'+name+'_db']=(rows[3]['E_'+name]-rows[2]['E_'+name])/(2*step)
 dEc=R0*(g['dE_FCI_dR']-g['dE_RHF_dR'])+b0*(g['dE_FCI_db']-g['dE_RHF_db'])
 tv=-(base['E_FCI']-base['E_RHF'])-dEc
 out={'R_bohr':R0,'b_bohr':b0,'basis':'cc-pvqz','step_bohr':step,**g,'outer_proton_y_force_magnitude_Eh_per_bohr':-g['dE_FCI_db']/2,'correlation_uniform_scale_derivative':dEc,'deltaT_virial':tv,'deltaT_direct':base['deltaT'],'virial_defect':base['deltaT']-tv,'points':rows}
 a.output.write_text(json.dumps(out,indent=2));print({k:v for k,v in out.items() if k!='points'},flush=True)

if __name__=='__main__':main()
