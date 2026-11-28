"""Recompute saved low-Z geometric checks using their explicit coordinates.

Supports JSONL records produced by packed_twoelectron.solve, including the
2D robustness grid and asymmetric 3D distortions. This avoids relying on a
new random-number draw to reconstruct a previously tested geometry.
"""
import argparse,json
from pathlib import Path
from packed_twoelectron import solve

def main():
 p=argparse.ArgumentParser();p.add_argument('--input',type=Path,required=True);p.add_argument('--output',type=Path,required=True);a=p.parse_args()
 if a.input.resolve()==a.output.resolve():p.error('Input and output must be different files.')
 cases=[json.loads(line) for line in a.input.read_text().splitlines() if line.strip()]
 a.output.parent.mkdir(parents=True,exist_ok=True)
 with a.output.open('w') as f:
  for i,case in enumerate(cases):
   row=solve(case['R_bohr'],case['b_bohr'],case['basis'],atom_override=case.get('geometry_bohr'))
   row['replayed_source_name']=a.input.name;row['replayed_source_record']=i
   f.write(json.dumps(row)+'\n');f.flush();print(i,row['R_bohr'],row['b_bohr'],row['basis'],row['deltaT'],flush=True)

if __name__=='__main__':main()
