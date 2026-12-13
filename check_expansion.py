"""Test the odd-distance expansion without fitting any coefficients.

Use the exact pole for a small-parameter test and independently compute the
late moment by renewal at a shorter set of horizons. No plot files required.
"""
from math import pi, sqrt
import numpy as np
from scipy.special import zeta
from check_two_sides import pole, energy, moments


def prediction(p, L, m=4096):
    assert L % 2 == 1
    A = pi*p
    c = 1/sqrt(2*A)
    j = np.arange(1,p)
    d = 2*pi*np.sqrt(j*(p-j))
    R = .5 + (1/d).sum()
    rate = R/c
    s3 = A*(d**-3).sum()
    x = A+2*pi*np.arange(1,m+1)
    root = np.sqrt((x-A)*(x+A))
    closed = -2*np.sum((A/(x+root))**L/root)
    if L == 1:
        closed -= A*zeta(2,m+1+p/2)/(2*pi)**2
    interior = np.sum(np.sin(L*np.arccos(1-2*j/p))/d)
    b = L*sqrt(2/A)
    mu = b+(interior+closed)/(2*c)
    constant = .25+(mu**2+b**2+.5/A-2*s3/R)/rate**2
    return rate, mu, constant


if __name__ == "__main__":
    print("Subtract both divergent terms of the odd left moment excess.")
    print("p L    mu        constant   eps       pole minus 3/2     time     N")
    for p, L in ((1,1),(1,3),(2,1),(3,3)):
        rate, mu, pred = prediction(p,L)
        A = p*pi
        base = moments(A,L,2**21)
        for m in (8,10,12,16,20):
            eps = 2.**-m
            alpha,r = pole(p,L,eps,4096)
            divergent = (1/eps-2*mu/sqrt(eps))/rate**2
            calc = energy(alpha,r,eps)-1.5-divergent
            line = f"{p} {L} {mu:10.7f} {pred:11.7f}  2^-{m:2d}  {calc:13.7f}"
            if m<=12:
                n = 8*2**(3*m//2)
                raw = moments(A-eps,L,n)[-1]-base[n-1]-divergent
                line += f" {raw:14.7f} {n:8d}"
            print(line)
            if m == 20:
                assert abs(calc-pred)<.05
    print("The time column is a finite sum. The pole column uses no renewal data.")
