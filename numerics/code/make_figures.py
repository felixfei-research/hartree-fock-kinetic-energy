"""Render manuscript figures from the archived basis and density calculations."""
from pathlib import Path
import csv
import json
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import SymLogNorm
import numpy as np

root = Path(__file__).resolve().parents[1]
out = root / "reruns/figures"
out.mkdir(parents=True, exist_ok=True)
plt.rcParams.update({"font.family": "STIXGeneral", "mathtext.fontset": "stix",
                     "font.size": 14, "axes.linewidth": .8, "axes.spines.top": False,
                     "axes.spines.right": False, "pdf.fonttype": 42})
ink, accent = "#252a2e", "#236766"

def save(fig, name):
    for ext in ("pdf", "png"):
        fig.savefig(out / f"{name}.{ext}", dpi=240)
    plt.close(fig)

def panel(ax, letter, title):
    ax.set_title(f"({letter})  {title}", loc="left", pad=9, fontsize=15)

fig, (geom, basis) = plt.subplots(1, 2, figsize=(10.3, 3.9))
fig.subplots_adjust(left=.08, right=.93, bottom=.19, top=.85, wspace=.58)
geom.set(aspect="equal", xlim=(-3.25,3.25), ylim=(-3.5,3.5),
         xticks=[-2,0,2], yticks=[-3,0,3], xlabel="$x$ (bohr)", ylabel="$y$ (bohr)")
geom.scatter([-1.8],[0],s=100,color=ink)
geom.scatter([1.8]*3,[-2.7,0,2.7],s=62,facecolors="white",edgecolors=ink)
geom.text(-1.8,.31,"He",ha="center")
for y in (-2.7,0,2.7):
    geom.text(2.15,y,"H",va="center")
geom.annotate("",xy=(1.8,-.78),xytext=(-1.8,-.78),arrowprops=dict(arrowstyle="<->",lw=.8))
geom.text(0,-1.05,"3.6 bohr",ha="center",va="top")
panel(geom,"a","Nuclear geometry")
with (root/"data/main_basis_table.csv").open() as f:
    values={r["basis"].lower():1000*float(r["deltaT"]) for r in csv.DictReader(f)}
keys=["cc-pvtz","cc-pvqz","cc-pv5z","he5z_hqz","aug-cc-pvqz"]
for i,k in enumerate(keys):
    x=values[k]
    basis.plot(x,i,"o" if i<3 else "s",mfc=accent if i<3 else "white",mec=accent,ms=7)
    basis.annotate(f"{x:.3f}",(x,i),xytext=(8,0),textcoords="offset points",va="center")
basis.axhline(2.5,color=".72",lw=.7)
basis.set(yticks=range(5),yticklabels=["cc-pVTZ","cc-pVQZ","cc-pV5Z","He 5Z / H QZ","aug-cc-pVQZ"],
          ylim=(4.55,-.55),xlim=(-16.5,-10.8),xticks=[-16,-14,-12],
          xlabel=r"$T_{\rm FCI}-T_{\rm RHF}$ (m$E_h$)")
basis.tick_params(axis="y",length=0,pad=7)
basis.spines["left"].set_visible(False)
panel(basis,"b","Kinetic difference by basis")
save(fig,"basis_and_geometry")

data=np.load(root/"data/density/density_slice.npz")
delta=data["n_fci"]-data["n_hf"]
meta=json.loads((root/"data/density/density_response.json").read_text())
q=meta["quadrature"][-1]
fig,(density,energy)=plt.subplots(1,2,figsize=(10.3,4.5))
fig.subplots_adjust(left=.075,right=.985,bottom=.17,top=.83,wspace=.46)
vmax=np.max(np.abs(delta))
im=density.pcolormesh(data["x"],data["y"],delta,cmap="RdBu_r",shading="auto",
                      rasterized=True,norm=SymLogNorm(5e-4,linscale=.8,vmin=-vmax,vmax=vmax))
density.plot([-1.8,1.8,1.8,1.8],[0,-2.7,0,2.7],"+",color=ink,ms=7)
density.set(aspect="equal",xlim=(-4.2,4.2),ylim=(-4.6,4.6),xlabel="$x$ (bohr)",ylabel="$y$ (bohr)")
cbar=fig.colorbar(im,ax=density,fraction=.045,pad=.04)
cbar.set_ticks([-.01,-.001,0,.001,.01])
cbar.ax.tick_params(labelsize=11)
panel(density,"a",r"$n_{\rm FCI}-n_{\rm RHF}$ at $z=0$ ($a_0^{-3}$)")
a,b,total=1000*np.array([q["same_density_excess"],q["density_relaxation"],meta["delta_T"]])
energy.axhline(0,color=".43",lw=.8)
for i,(base,height) in enumerate([(0,a),(a,b),(0,total)]):
    energy.bar(i,height,bottom=base,width=.57,color=[accent,"#c8d6d1",ink][i],edgecolor=ink,lw=.7)
    energy.text(i, base+height/2,f"{height:+.3f}",color="white" if i!=1 else ink,va="center",ha="center",fontsize=13)
for i,y in enumerate([a,a+b]):
    energy.plot([i+.285,i+.715],[y,y],color=".5",ls=":",lw=.9)
energy.set(xticks=range(3),xticklabels=["Same-density\nexcess","Density\nrelaxation","Total"],ylim=(-22,47),
           ylabel="Cumulative kinetic difference (m$E_h$)")
panel(energy,"b","Weizsäcker decomposition")
save(fig,"density_mechanism")
