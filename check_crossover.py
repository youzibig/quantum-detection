"""Finite-horizon diagnostics for quantum_detection.tex (NumPy and SciPy).

Only the free Bessel propagator enters the time evolution. Solve a lower
triangular Toeplitz system by recursively eliminating its left half. In
contrast to a spectral quadrature there is no collision-peak model in this
solver. The checks are floating-point diagnostics, not error certificates.
Run: python check_crossover.py
"""

from math import exp, pi, sqrt

import numpy as np
from scipy.fft import irfft, rfft
from scipy.linalg import solve_triangular, toeplitz
from scipy.special import j0, jv


def attempts(a, distance, count):
    """Return |phi_n|^2 for 1 <= n <= count by block forward substitution."""
    size = 1 << (count - 1).bit_length()
    grid = a * np.arange(size, dtype=float)
    kernel = j0(grid)
    rhs = jv(distance, grid + a)
    del grid
    # The common factor i^distance has modulus one. At a block of size 2b
    # the known b amplitudes on its left contribute to the last b equations
    # by circular convolution of length 2b. There is no wrap in those rows.
    leaf = min(256, size)
    tri = toeplitz(kernel[:leaf], np.zeros(leaf))
    transforms = {}

    def solve(block):
        n = len(block)
        if n == leaf:
            block[:] = solve_triangular(tri, block, lower=True, unit_diagonal=True,
                                        check_finite=False)
            return
        b = n // 2
        solve(block[:b])
        if n not in transforms:
            transforms[n] = rfft(kernel[:n])
        block[b:] -= irfft(rfft(block[:b], n) * transforms[n], n)[b:]
        solve(block[b:])

    solve(rhs)
    for n in (1, count // 4, count // 2, count):
        err = kernel[:n] @ rhs[n-1::-1] - jv(distance, a*n)
        if abs(err) > 1e-9:
            raise ArithmeticError(f"renewal error at n={n}: {err:g}")
    return rhs[:count] ** 2


def fixed_distance():
    """Check Theorem 5 and the truncated first moment from Theorem 6."""
    print("Fixed distance. Columns U and V are the scaled probability and moment.")
    print(" p  L     eps       N         U       U_theory       V       V_theory")
    for p, distance in ((1, 1), (1, 5), (1, 6), (2, 5)):
        a0 = p*pi
        r = 0.5 + sum(1/(2*pi*sqrt(j*(p-j))) for j in range(1, p))
        rate = r * sqrt(2*a0)
        parity = distance % 2
        epsilons = (4e-3, 1e-3, 2.5e-4)
        horizon = int(round(epsilons[-1]**-1.5))
        base = attempts(a0, distance, horizon)
        for eps in epsilons:
            n = int(round(eps**-1.5))
            weights = attempts(a0 - eps, distance, n)
            q = 2 * rate * eps**1.5 * n
            u = (weights.sum() - base[:n].sum()) / sqrt(eps)
            v = eps * (weights @ np.arange(1., n+1.))
            u0 = 2 * parity / rate * (1 - exp(-q))
            v0 = parity / rate**2 * (1 - (1+q)*exp(-q))
            print(f"{p:2d} {distance:2d} {eps:9.6f} {n:7d} {u:11.6f} {u0:11.6f}"
                  f" {v:11.6f} {v0:11.6f}")
            if eps == epsilons[-1]:
                assert abs(u-u0) < 0.25 and abs(v-v0) < 0.10


def joint_scaling():
    """Use two clock times so P_infty cancels from the finite-size formula."""
    print("\nFirst threshold. L times detection probability in (L^3/4, 2L^3].")
    print(" L    v       lower      upper       computed    prediction")
    for v in (1., 1.5):
        for distance in (9, 17, 33, 65, 64):
            a = pi - pi*v*v/(8*distance**2)
            n0, n1 = distance**3//4, 2*distance**3
            weights = attempts(a, distance, n1)
            computed = distance * weights[n0:n1].sum()
            rate = pi**2*v**3 / 16
            target = (distance % 2) * v * exp(-v) * (exp(-rate/4)-exp(-2*rate))
            print(f"{distance:2d}  {v:3.1f} {n0:10d} {n1:10d} {computed:13.8f}"
                  f" {target:13.8f}")
            assert abs(computed-target) < 0.75/distance


if __name__ == "__main__":
    fixed_distance()
    joint_scaling()
    print("\nFinite-horizon checks passed.")
