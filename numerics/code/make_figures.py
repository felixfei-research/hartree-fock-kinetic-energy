"""Recreate the two manuscript figures from archived numerical data."""
from pathlib import Path
import csv, json
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.colors import SymLogNorm

ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'reruns'/'figures'; OUT.mkdir(parents=True,exist_ok=True)
plt.rcParams.update({'font.size':13,'axes.spines.top':False,
                     'axes.spines.right':False,'savefig.dpi':220,
                     'pdf.fonttype':42,'ps.fonttype':42})
rows=list(csv.DictReader((ROOT/'data/main_basis_table.csv').open()))
values={r['basis'].lower():1000*float(r['deltaT']) for r in rows}
fig,axes=plt.subplots(1,2,figsize=(10.3,3.9),gridspec_kw={'width_ratios':[.82,1.18]},layout='constrained')
ax=axes[0]
ax.scatter([-1.8],[0],s=230,c='#335f9f',edgecolors='white',zorder=4)
ax.scatter([1.8]*3,[-2.7,0,2.7],s=110,c='#bd7530',edgecolors='white',zorder=4)
ax.text(-1.8,.50,'He',ha='center');ax.text(2.25,2.7,'H',va='center')
ax.text(2.25,0,'H',va='center');ax.text(2.25,-2.7,'H',va='center')
ax.plot([-1.8,1.8],[0,0],':',lw=1,c='.55')
ax.annotate('',xy=(1.8,-.65),xytext=(-1.8,-.65),arrowprops={'arrowstyle':'<->','color':'.3'})
ax.text(0,-1.05,'3.6 bohr',ha='center',fontsize=12)
ax.axvline(0,c='.7',ls='--',lw=.7)
ax.set(xlim=(-3.4,3.4),ylim=(-3.6,3.6),xlabel='$x$ (bohr)',ylabel='$y$ (bohr)')
ax.set_aspect('equal');ax.set_title('(a) Fixed nuclei, two electrons',loc='left',fontsize=13)
ax=axes[1]
keys=['cc-pvtz','cc-pvqz','cc-pv5z','he5z_hqz','aug-cc-pvqz']
ys=[values[k] for k in keys]
ax.plot([0,1,2],ys[:3],'-o',c='#335f9f',lw=1.5,label='Cardinal sequence')
ax.scatter([3,4],ys[3:],marker='s',c='#bd7530',s=40,label='Mixed / augmented')
ax.axhline(0,c='.3',ls='--',lw=1)
for x,y in enumerate(ys):ax.text(x,y-.55,f'{y:.3f}',ha='center',va='top',fontsize=12)
ax.set_xticks(range(5),['TZ','QZ','5Z','He 5Z\nH QZ','aug-QZ'])
ax.set(ylabel=r'$T_{\rm FCI}-T_{\rm RHF}$ (m$E_h$)',ylim=(-18.6,1.5),xlim=(-.5,4.5))
ax.set_title('(b) Basis dependence at the same geometry',loc='left',fontsize=13)
ax.legend(frameon=False,loc='upper left',bbox_to_anchor=(.01,.88),fontsize=12)
fig.savefig(OUT/'basis_and_geometry.pdf');fig.savefig(OUT/'basis_and_geometry.png');plt.close(fig)

data=np.load(ROOT/'data/density/density_slice.npz')
delta=data['n_fci']-data['n_hf'];vmax=float(np.max(abs(delta)))
meta=json.loads((ROOT/'data/density/density_response.json').read_text());q=meta['quadrature'][-1]
fig,axes=plt.subplots(1,2,figsize=(10.3,4.5),gridspec_kw={'width_ratios':[1.08,1]},layout='constrained')
ax=axes[0]
im=ax.pcolormesh(data['x'],data['y'],delta,shading='auto',cmap='RdBu_r',
  norm=SymLogNorm(linthresh=5e-4,linscale=.8,vmin=-vmax,vmax=vmax))
ax.scatter([-1.8,1.8,1.8,1.8],[0,-2.7,0,2.7],marker='+',s=38,c='black',lw=1)
ax.set(xlabel='$x$ (bohr)',ylabel='$y$ (bohr)',xlim=(-4.2,4.2),ylim=(-4.6,4.6))
ax.set_aspect('equal');ax.set_title('(a) Density change at $z=0$',loc='left',fontsize=13)
cb=fig.colorbar(im,ax=ax,shrink=.75,pad=.02)
cb.set_ticks([-1e-2,-1e-3,0,1e-3,1e-2])
cb.set_label(r'$n_{\rm FCI}-n_{\rm RHF}$ ($a_0^{-3}$)',fontsize=12)
ax=axes[1]
components=np.array([q['same_density_excess'],q['density_relaxation'],meta['delta_T']])*1000
bars=ax.bar(range(3),components,color=['#bd7530','#335f9f','#404856'],width=.62)
ax.axhline(0,c='.3',lw=.8)
for b,y in zip(bars,components):
 ax.text(b.get_x()+b.get_width()/2,y+(1.7 if y>0 else -1.7),f'{y:+.3f}',ha='center',va='bottom' if y>0 else 'top')
ax.set_xticks(range(3),['Same-density\nkinetic excess','Density\nrelaxation','Total\ndifference'])
ax.set(ylabel='Kinetic contribution (m$E_h$)',ylim=(-64,51))
ax.set_title('(b) Weizsäcker decomposition',loc='left',fontsize=13)
fig.savefig(OUT/'density_mechanism.pdf');fig.savefig(OUT/'density_mechanism.png');plt.close(fig)
print('Created manuscript figures from archived data.')
