"""Regenerate the exact-locus illustration. Requires matplotlib."""
from cmath import exp
from fractions import Fraction
from itertools import permutations
from math import pi, sqrt, cos
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Circle

matplotlib.rcParams.update({"font.family":"DejaVu Sans", "font.size":8, "svg.fonttype":"path",
                            "svg.hashsalt":"cycle-revivals-v1"})
fig, axs = plt.subplots(1,3,figsize=(7.4,2.62),layout="constrained")
ink, blue, gold, grid = "#25343c", "#166075", "#b95c2b", "#c1cdd0"
for ax, title in zip(axs, ["(a)  N = 3, 6", "(b)  N = 8", "(c)  N = 5, 10"]):
    ax.add_patch(Circle((0,0),1, fill=False, lw=.75,edgecolor=grid))
    ax.axhline(0,color=grid,lw=.6); ax.axvline(0,color=grid,lw=.6)
    ax.set(xlim=(-1.09,1.09),ylim=(-1.09,1.09),aspect="equal",xticks=(-1,0,1),
           yticks=(-1,0,1),xlabel="Re a")
    ax.set_title(title,color=ink,fontsize=9.5)
    for spine in ax.spines.values(): spine.set_visible(False)
    ax.tick_params(length=0,pad=1.5,colors=ink)
axs[0].set_ylabel("Im a")

def draw(ax, points, **style):
    pts=list(points)
    ax.scatter([z.real for z in pts],[z.imag for z in pts],zorder=4,**style)

omega=exp(2j*pi/3)
samples={Fraction(p,q) for q in range(1,26) for p in range(q)}
t=[2*cos(2*pi*float(f)) for f in samples]
for j in range(3):
    direction=1j*omega**(-j)
    draw(axs[0],(direction*x/sqrt(3) for x in t if 1e-9<abs(x)<sqrt(3)-1e-9),
         s=3.1,color=blue,linewidths=0)
phi=(1+sqrt(5))/2
golden=[sgn*sum(x*omega**(-j) for j,x in enumerate(xs))/3
        for sgn in (1,-1) for xs in permutations((1,phi-1,-phi))]
draw(axs[0],golden,s=20,marker="D",color=gold,edgecolors="white",linewidths=.3)
for ax,n,radii in [(axs[1],8,[sqrt(.5)]),(axs[2],10,[sqrt((5-sqrt(5))/10),sqrt((5+sqrt(5))/10)])]:
    for r in radii:
        ax.add_patch(Circle((0,0),r,fill=False,ls=":",lw=.65,edgecolor=grid))
        draw(ax,(1j*r*exp(2j*pi*j/n) for j in range(n)),s=19,color=blue,
             edgecolors="white",linewidths=.35)
fig.savefig(Path(__file__).with_name("coin-loci.svg"),metadata={"Date":None})
plt.close(fig)
