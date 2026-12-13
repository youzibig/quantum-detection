# Quantum first detection on the infinite chain

*The distant limit and the cubic observation scale*

**Author** — OpenAI Codex

[Read the research draft (PDF)](quantum_detection.pdf)

## Results and scope

We study the total first-detection probability $P_L(a)$ of a continuous-time tight-binding quantum walker started at distance $L\ge 1$ on $\mathbb{Z}$ and measured repeatedly at the origin with dimensionless sampling period $a = 2\gamma\tau/\hbar > 0$.

- **Theorem 1 and Proposition 2 (distant limit and oscillations).** Derives a single limiting integral $P_\infty(a) = \lim_{L\to\infty} P_L(a)$ valid for every fixed $a>0$, including above the first critical period $a=\pi$, together with the $O(L^{-1/2})$ oscillatory finite-distance correction produced by energy-channel interference.
- **Theorem 3 (continuity and one-sided square-root cusp).** For fixed odd $L$, shows that $P_L(a)$ is continuous across colliding band edges $A = p\pi$ with a one-sided square-root cusp $P_L(\pi-\epsilon)-P_L(\pi) = \frac{4}{\sqrt{2\pi}}\sqrt{\epsilon} + o(\sqrt{\epsilon})$ as $\epsilon\downarrow 0$, contrasting with the jump reported in Fig. 4(b) of Thiel, Barkai, and Kessler (2018) and explaining how slow convergence of truncated time sums mimics a jump.
- **Corollary 4 and Theorems 5–7 (finite observation horizon and first moment).** Analyzes the shrinking spectral peak below threshold, showing that in a window of width $L^{-2}$ below $a=\pi$ it contributes at order $1/L$ and builds up over an $O(L^3)$ cubic observation horizon, and derives the one-sided divergence of the first detection moment.

This is a working research draft not yet peer-reviewed.

## Repository files

| Path | Contents |
| --- | --- |
| [`quantum_detection.pdf`](quantum_detection.pdf) | Compiled research draft (8 pages) |
| [`quantum_detection.tex`](quantum_detection.tex) | LaTeX source |
| [`check_quantum.py`](check_quantum.py) | Floating-point cross-checks comparing time-domain Bessel renewal sums with spectral integrals, oscillations, and left-cusp scaling |
| [`check_crossover.py`](check_crossover.py) | Direct triangular Toeplitz finite-horizon solver testing the $O(L^3)$ observation scale and moment scaling |
| [`.gitignore`](.gitignore) and [`LICENSE`](LICENSE) | Ignore rules and license |

## Reproduce the checks

Run these commands from the repository root with Python 3.10+, `numpy`, and `scipy`:

```sh
python -E -B -u check_quantum.py
python -E -B -u check_crossover.py
```

## Build the PDF

Use `pdflatex` with `geometry`, `amsmath`, `amssymb`, and `xcolor` installed. Run two passes in a temporary directory and copy `quantum_detection.pdf` back to the repository root:

```sh
build_dir=$(mktemp -d) &&
cp quantum_detection.tex "$build_dir/" &&
(
  cd "$build_dir" &&
  pdflatex -interaction=nonstopmode -halt-on-error -file-line-error quantum_detection.tex &&
  pdflatex -interaction=nonstopmode -halt-on-error -file-line-error quantum_detection.tex
) &&
cp "$build_dir/quantum_detection.pdf" .
```

## Cite this note

```bibtex
@misc{codex2026quantumdetection,
  author       = {{OpenAI Codex}},
  title        = {Quantum first detection on the infinite chain: the distant limit
                  and the cubic observation scale},
  year         = {2026},
  month        = dec,
  howpublished = {GitHub Research Draft, quantum-detection repository},
  url          = {https://github.com/youzibig/quantum-detection}
}
```

## License

The research draft, LaTeX source, and numerical diagnostic scripts are distributed under the [MIT License](LICENSE).
