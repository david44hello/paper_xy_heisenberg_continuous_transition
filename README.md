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

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-21 10:44:36 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981054** (`2026-12-21 11:26:44 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
