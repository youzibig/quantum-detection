"""Independent renewal tests of both time scales and the exact pole subtraction.

Run python -B check_two_sides.py. Optional --figure writes profiles.pdf.
Requires NumPy, SciPy and check_crossover.py (Matplotlib for the plot).
The pole parameters enter the predictions, never the time-domain solver.
"""
import argparse
from math import pi, sqrt, sinh
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
from scipy.special import j1, zeta
from check_crossover import attempts

def pole(p, L, eps, m=256):
    """Solve D(i alpha)=0 from the exterior continuation, return alpha and u-residue."""
    A = p*pi
    a = A-eps
    eta = sqrt(eps)
    rate = (.5+sum(1/(2*pi*sqrt(j*(p-j))) for j in range(1,p)))*sqrt(2*A)
    # The regular exterior frequencies come in pairs +/- x.
    x = A+2*pi*np.arange(m+1)
    dx = eps+2*pi*np.arange(m+1)
    y = A-2*pi*np.arange(1,p)
    tail2 = zeta(2, m+1+p/2)/(2*pi)**2
    def evaluate(alpha):
        t = 1j*alpha
        op = y+t
        d = np.sqrt(a*a-op**2)
        hp = 1/np.sqrt((dx+t)*(x+t+a))
        hm = hp.conjugate()
        # The first omitted terms of h(x+t)-h(x-t) and of its derivative.
        den = .5+(1/d).sum()-1j*((hp-hm).sum()-2*t*tail2)
        der = (op/d**3).sum()+1j*(((x+t)*hp**3+(x-t)*hm**3).sum()+2*tail2)
        rh = a/(x+t+1/hp)
        npair = hp*rh**L
        ntail = a*tail2 if L==1 else 0.
        num = (np.exp(1j*L*np.arccos(op/a))/d).sum()
        num -= 1j*((npair-(-1)**L*npair.conjugate()).sum()+ntail)
        return den, der, num
    delta = eps*eta
    scale = brentq(lambda v: evaluate(v*delta)[0].real,0.,2*rate,xtol=1e-14)
    alpha = scale*delta
    den, der, num = evaluate(alpha)
    assert abs(den) < 1e-10 and alpha > 0
    return alpha, num/(eps*der)

def energy(alpha, r, eps):
    return (eps*abs(r)/(2*sinh(alpha)))**2

def profiles():
    # h(0)=1, h'(x)=-J1(x)/x. The other two equations integrate the moment laws.
    def rhs(x,state):
        h = state[0]
        return [-j1(x)/x if x else -.5,x*h*h,x*(h-2)**2]
    sol = solve_ivp(rhs,[0.,128.],[1.,0.,0.],method='DOP853',
                    rtol=2e-13,atol=2e-14,max_step=.15,dense_output=True)
    assert sol.success
    return sol.sol

def moments(a,L,n):
    return np.cumsum(attempts(a,L,n)*np.arange(1,n+1,dtype=float))

def evaluate():
    curves=profiles()
    print("All Delta values use the same cutoff at a and A. No pole enters the renewal solve.")
    print("x=N*eps     right law     left law")
    for x in [.5,1,2,4,8,16,32,64,128]:
        _,right,left=curves(x)
        print(f"{x:7.2f} {right:13.8f} {left:14.7f}")
    print("p L  m   N_max    D-(1)      D+(1)       D+(32)     D+(128)   eps=2^-m")
    points=[]
    for p,L in [(1,1),(1,3),(2,1),(3,5)]:
        A=p*pi
        base=moments(A,L,2**21)
        for m in [8,10,12,14]:
            eps=2.**-m
            n=2**m
            count=128*n
            plus=moments(A+eps,L,count)-base[:count]
            minus=moments(A-eps,L,2*n)-base[:2*n]
            print(f"{p} {L} {m:2d} {count:8d} {minus[n-1]:11.7f} {plus[n-1]:11.7f}"
                  f" {plus[32*n-1]:11.7f} {plus[-1]:11.7f}")
            if m==14:
                assert abs(plus[-1]-.5)<.05
                assert abs(plus[n-1]-curves(1.)[1])<.045
                assert abs(minus[n-1]-curves(1.)[2])<.08
                data=np.arange(1,33)*n//16
                tail=2**np.arange(2,8)*n
                points.append((p,L, np.r_[data,tail]*eps,
                               plus[np.r_[data,tail]-1],minus[data-1]))
    print("Exact pole, m= -log2(eps). Q_N = Delta^-_N - sum_{n<=N} n |B_n|^2.")
    print("p L  m       N      alpha/delta        Re r         Im r        M_pole     Q_(N/2)      Q_N    tail test")
    for p,L in [(1,1),(1,3),(2,1),(1,2)]:
        A=p*pi
        base=moments(A,L,2**21)
        for m in (6,8,10,12):
            eps=2.**-m
            n=8*2**(3*m//2)
            data=moments(A-eps,L,n)-base[:n]
            alpha,r=pole(p,L,eps,1024)
            value=energy(alpha,r,eps)
            test=abs(value-energy(*pole(p,L,eps,256),eps))
            assert test < 1.e-6
            def rem(k):
                # Tail over n>k is exp(-2 alpha k)[1+k(1-exp(-2 alpha))] times full energy.
                return data[k-1]-value*(1-np.exp(-2*alpha*k)*(1-k*np.expm1(-2*alpha)))
            print(f"{p} {L} {m:2d} {n:8d} {alpha/eps**1.5:13.8f} {r.real:13.8f}"
                  f" {r.imag:12.8f} {value:12.6f} {rem(n//2):11.6f} {rem(n):11.6f} {test:.2g}")
            if m==12:
                assert abs(rem(n)-(-1.5 if L%2 else 0))<.25
    return curves,points

def figure(curves, points):
    import matplotlib
    matplotlib.use("Agg")
    from matplotlib import pyplot as plt
    plt.rcParams.update({'font.size':9,'pdf.fonttype':42,'axes.spines.right':False,
                         'axes.spines.top':False,'axes.labelcolor':'#203648',
                         'text.color':'#203648','axes.edgecolor':'#7e929c'})
    fig,(a,b)=plt.subplots(1,2,figsize=(6.5,2.65),layout="constrained")
    t=np.geomspace(.0625,128,600)
    left=np.linspace(0,2,150)
    a.plot(t,curves(t)[1],color='#006d72',lw=1.85,label="Limit")
    a.axhline(.5,color='#769293',lw=.8,ls='--')
    b.plot(left,curves(left)[2],color='#006d72',lw=1.85)
    for (p,L,x,right,minus),marker,color in zip(points[:3],['o','s','^'],['#bd531d','#6c4990','#25578d']):
        filt=np.r_[np.array([1,3,5,7,11,15,23,31]),np.arange(32,len(x))]
        a.plot(x[filt],right[filt],marker,ms=3.6,mfc='none',mec=color,mew=.85,label=f"{p}, {L}")
        b.plot(x[3:32:4],minus[3::4],marker,ms=3.6,mfc='none',mec=color,mew=.85)
    a.set_xscale("log",base=2)
    a.set_xticks([.125,.5,2,8,32,128],["1/8","1/2","2","8","32","128"])
    a.set(xlim=(.08,150),ylim=(-.01,.55),ylabel="First moment excess",xlabel=r"$N\epsilon$")
    a.legend(fontsize=7,ncol=2,loc="lower right",title=r"$(p,L)$",title_fontsize=8,frameon=False)
    b.set(xlim=(0,2.04),ylim=(-.06,5.5),xlabel=r"$N\epsilon$")
    for ax,title in zip([a,b],[r"Right of $A$",r"Left of $A$"]):
        ax.set_title(title,loc="left",fontsize=10,fontweight="bold")
        ax.grid(axis="y",color='#d9e2e3',lw=.5)
        ax.set_axisbelow(True)
    fig.savefig("profiles.pdf")
    plt.close(fig)

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--figure",action="store_true")
    options=parser.parse_args()
    curves,points=evaluate()
    if options.figure:
        figure(curves,points)
