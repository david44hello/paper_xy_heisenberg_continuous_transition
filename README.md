# Continuous Phase Transition Proven for Classical XY and Heisenberg Magnets in 3D and Higher

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v1 (December 21, 2026, 10:44 UTC)  
**Zenodo DOI:** https://doi.org/10.5281/zenodo.25484460 (latest version: https://doi.org/10.5281/zenodo.25484459)  
**MSC 2020:** 82B26 (Primary); 82B20, 60K35, 82B05 (Secondary)

## Summary

We prove that spontaneous magnetization vanishes continuously at the onset of order in the nearest-neighbor classical XY and Heisenberg ferromagnets on $\mathbb{Z}^d$ for every $d \ge 3$. At and below the critical inverse temperature there is a unique translation-invariant Gibbs state. It is extremal among all Gibbs states and its spin correlation at distance $r$ is $O(r^{2-d})$. Invariance under just $d-1$ linearly independent lattice translations suffices for uniqueness. We also obtain convergence for arbitrary boundary spins in a closed semicircle for XY and in the intersection of two fixed closed hemispheres with nonparallel normals for Heisenberg. Uniqueness among arbitrary Gibbs states at criticality remains open. The proof orders absolute spin projections by coupling their conditional quantiles. A random-current argument in a stationary environment then rules out order of the embedded Ising signs. A local sampling rule from independent labels gives the result with fewer translation symmetries.

## Contents

- `xy_heisenberg_continuous_transition_v1.pdf` — Preprint PDF (25 pages).
- `xy_heisenberg_continuous_transition_v1.tex` — Self-contained LaTeX source (`amsart`, builds cleanly with `pdflatex`).
- [`timestamps/`](https://github.com/david44hello/paper_xy_heisenberg_continuous_transition/tree/main/timestamps) — Cryptographic timestamp proofs (RFC 3161 and OpenTimestamps).

## Build Instructions

```bash
pdflatex -interaction=nonstopmode xy_heisenberg_continuous_transition_v1.tex
pdflatex -interaction=nonstopmode xy_heisenberg_continuous_transition_v1.tex
```

## Rights

All rights reserved.
