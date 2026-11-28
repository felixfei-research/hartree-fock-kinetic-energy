"""Exact algebra checks for proof constants, scaling and the complex GHF bound.

These checks supplement, and do not replace, the analytic operator proofs.
Run from the package root: python3 code/verify_symbolic.py
"""
from pathlib import Path
import json
import sympy as s

out = {}
R = s.Rational
assert 12*R(1,64)+8*R(1,64)**2 == R(97,512)
assert R(97,512)+R(1,4) == R(225,512)
assert 2-R(225,512) == R(799,512)
assert R(225,1024)+R(3,4) == R(993,1024)
assert R(1,511) < R(1,256)
out['HF_constants'] = {
    'noninteracting_Hessian_deviation': '97/512',
    'total_Hessian_deviation': '225/512',
    'strong_convexity': '799/512',
    'contraction': '225/1024',
    'closed_ball_image_radius_fraction': '993/1024',
}
assert 2048*1568 == 3211264
out['detuned_full_spectrum_bound'] = {'C_bound': '1568/s0',
                                     'sufficient_gap': '25*s0/3211264'}

kin, lam, M = s.symbols('kin lam M', positive=True)
q = lam/kin
scale = kin/lam**2
assert s.simplify(scale*kin*q**2) == 1
assert s.simplify(scale*lam*q) == 1
assert s.simplify(scale*q) == 1/lam
assert s.simplify((q**-2*lam**2).subs(lam,1/M)) == kin**2
out['dilation'] = {'kinetic_coefficient': '1', 'interaction_coefficient': '1',
                   'charge_factor': '1/lambda', 'physical_kinetic_limit_factor': 's^2'}

# Charge-alpha 1s Coulomb self-interaction from the radial shell formula.
a,r,t=s.symbols('a r t', positive=True)
rho=lambda x:a**3/s.pi*s.exp(-2*a*x)
inner=s.integrate(t**2*rho(t),(t,0,r))
J=s.simplify(32*s.pi**2*s.integrate(r*rho(r)*inner,(r,0,s.oo)))
assert J == 5*a/8
out['hydrogenic_self_interaction'] = str(J)

# Exact polynomial identity for two virtual dimensions and arbitrary complex
# singles coefficients.  Real symmetry of K is the only algebraic condition.
k11,k12,k22=s.symbols('k11 k12 k22', real=True)
K=s.Matrix([[k11,k12],[k12,k22]])
vs=[]
for name in ('ua','ub','va','vb'):
    re=s.symbols(name+'r1 '+name+'r2', real=True)
    im=s.symbols(name+'i1 '+name+'i2', real=True)
    vs.append(s.Matrix([re[i]+s.I*im[i] for i in range(2)]))
ua,ub,va,vb=vs
cross=2*s.re((ua.T*K*vb-ub.T*K*va)[0])
normsum=sum((v.conjugate().T*K*v)[0] for v in vs)
x=ua+vb.conjugate();y=ub-va.conjugate()
squares=(x.conjugate().T*K*x+y.conjugate().T*K*y)[0]
assert s.expand(cross+normsum-squares)==0
out['complex_GHF_PluckER_bound'] = 'Exact symbolic identity passed; no extra factor 2.'

mu,eta=s.symbols('mu eta',positive=True)
delta=(s.sqrt(mu**2+4*eta**2)-mu)/2
assert s.simplify(delta**2+mu*delta-eta**2)==0
out['nonstationary_finite_HF_bound']={
 'energy_lower_offset':'(sqrt(mu^2+4*eta^2)-mu)/2',
 'determinant_distance_squared':'4*eta^2/(mu^2+4*eta^2)',
}
out['status']='All exact symbolic checks passed.'
target=Path(__file__).resolve().parents[1]/'reruns'/'symbolic_checks.json'
target.parent.mkdir(parents=True,exist_ok=True)
target.write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out,indent=2))
