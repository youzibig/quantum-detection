"""Time-domain check of the threshold profile for the first moment.

Run python -B check_moment_profile.py with NumPy, SciPy and the companion
check_crossover.py. The renewal solver uses only the free Bessel propagator.
All estimates are floating-point diagnostics. Regression tolerances are not
rigorous bounds on the asymptotic remainder or on numerical error.
"""

from math import acos, cos, exp, pi, sqrt
import sys

import numpy as np
import scipy
from scipy.special import j0, jv

from check_crossover import attempts


CASES = ((1, 2), (1, 4), (2, 2), (3, 4), (1, 1))
POWERS = (8, 10, 12, 14)
MAX_N = 2**21
TIMES = (0.125, 0.25, 0.5, 1., 2., 4.)
PREFIX = 2048


def prediction(p, distance):
    """Return lambda and the full left excess in the chosen normalization."""
    interior = [(1 - 2*j/p, 1/(2*pi*sqrt(j*(p-j)))) for j in range(1, p)]
    r = 0.5 + sum(weight for _, weight in interior)
    rate = r*sqrt(2*p*pi)
    if distance % 2:
        return rate, 1/rate**2
    h0 = -0.5 + sum((cos(distance*acos(x)) - 1)*weight
                    for x, weight in interior)
    return rate, (h0/(2*r))**2


def direct_prefix(a, distance, length):
    """Quadratic recurrence with individual J_L(n*a) on the right-hand side."""
    x = a*np.arange(length + 1, dtype=float)
    kernel = j0(x)
    phi = jv(distance, x[1:])
    # The omitted phase i**distance has unit modulus.
    for i in range(1, length):
        phi[i] -= kernel[i:0:-1] @ phi[:i]
    return phi**2


def moments(a, distance, horizons):
    """Compute every requested partial moment from a single forward solve."""
    count = max(horizons)
    weights = attempts(a, distance, count)
    prefix = direct_prefix(a, distance, min(PREFIX, count))
    discrepancy = np.max(np.abs(weights[:len(prefix)] - prefix))
    if not np.isfinite(discrepancy) or discrepancy > 1e-10:
        raise ArithmeticError(f"direct prefix discrepancy {discrepancy:g}")
    # Sum disjoint blocks in double precision, retaining only the requested N.
    values = {}
    start, moment = 0, 0.
    for n in sorted(set(horizons)):
        moment += float(weights[start:n] @ np.arange(start+1., n+1.))
        if not np.isfinite(moment):
            raise ArithmeticError("nonfinite first moment")
        values[n] = moment
        start = n
    return values, discrepancy


def run():
    print(f"Python {sys.version.split()[0]}, NumPy {np.__version__}, SciPy {scipy.__version__}")
    print("A=p*pi, eps=2^(-m), N=s*eps^(-3/2) exactly; N <= 2^21.")
    print("D- and D+ are scale*[M_L,N(A +/- eps) - M_L,N(A)] on the indicated sides.")
    print("scale=1 for even L, eps for odd L. Theory column is the left limit.")
    print("Right limit is zero. No asymptotic profile is inserted into the solver.")
    grids = {m: [(s, int(s*2**(3*m//2))) for s in TIMES
                 if s*2**(3*m//2) <= MAX_N] for m in POWERS}
    horizons = {n for pairs in grids.values() for _, n in pairs}
    worst_prefix = 0.
    summary = {}
    for p, distance in CASES:
        a0 = p*pi
        rate, full = prediction(p, distance)
        base, diff = moments(a0, distance, horizons)
        worst_prefix = max(worst_prefix, diff)
        print(f"\np={p} L={distance} lambda={rate:.10f} full_left={full:.10f}")
        print(" m      s         N       M_L,N(A)            D-        theory"
              "      D--theory            D+")
        for m, pairs in grids.items():
            eps = 2.**(-m)
            scale = eps if distance % 2 else 1.
            ns = [n for _, n in pairs]
            left, diff1 = moments(a0-eps, distance, ns)
            right, diff2 = moments(a0+eps, distance, ns)
            worst_prefix = max(worst_prefix, diff1, diff2)
            for s, n in pairs:
                q = 2*rate*s
                target = full*(1 - (1+q)*exp(-q))
                lower = scale*(left[n]-base[n])
                upper = scale*(right[n]-base[n])
                error = lower-target
                print(f"{m:2d} {s:6.3f} {n:9d} {base[n]:14.10f} {lower:13.9f}"
                      f" {target:13.9f} {error:14.9f} {upper:13.9f}")
                if s <= 1.:
                    key = (distance % 2, m)
                    e, r = summary.get(key, (0., 0.))
                    summary[key] = max(e, abs(error)), max(r, abs(upper))

    print("\nMaximum absolute errors on common s in {1/8,1/4,1/2,1}")
    print("parity  m         left        right")
    for (odd, m), (e, r) in sorted(summary.items()):
        parity = "odd" if odd else "even"
        print(f"{parity:6s} {m:2d} {e:12.9f} {r:12.9f}")
        if m == POWERS[-1] and max(e, r) > (0.05 if odd else 0.002):
            raise ArithmeticError(f"unexpected profile error for {parity} distances")
    print(f"Maximum discrepancy in |phi_n|^2 over direct prefixes up to n={PREFIX}:"
          f" {worst_prefix:.3e}")
    print("Each solve also checks the signed renewal equation at 1, nmax/4,"
          " nmax/2, nmax (absolute residual tolerance 1e-9).")
    print("All profile checks passed.")


if __name__ == "__main__":
    run()
