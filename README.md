# Continuous Phase Transition Proven for Classical XY and Heisenberg Magnets in 3D and Higher

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/CMXQU.RJUNE  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25811843  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25484459  
**Hexagon Math:** https://hexagonmath.org/2612.08243

## Abstract

We prove that spontaneous magnetization vanishes continuously at the onset of order in the nearest-neighbor classical XY and Heisenberg ferromagnets on Z^d for every d >= 3. At and below the critical inverse temperature there is a unique translation-invariant Gibbs state. It is extremal among all Gibbs states and its spin correlation at distance r is O(r^{2-d}). Invariance under just d-1 linearly independent lattice translations suffices for uniqueness. We also obtain convergence for arbitrary boundary spins in a closed semicircle for XY and in the intersection of two fixed closed hemispheres with nonparallel normals for Heisenberg. Uniqueness among arbitrary Gibbs states at criticality remains open. The proof orders absolute spin projections by coupling their conditional quantiles. A random-current argument in a stationary environment then rules out order of the embedded Ising signs. A local sampling rule from independent labels gives the result with fewer translation symmetries.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_xy_heisenberg_continuous_transition/tree/v1.02/lean (checked with `lake comparator` using `nanoda` 0.4.32; also mirrored at `main/lean`). All 11 checked statements (all 7 main theorems — Theorems 1.1, 5.1, 7.1, 8.1, 9.1, 11.1, and 12.1 — plus Corollary 8.2, Lemma 10.1, and Propositions 10.2 and 11.2) are formally proved directly from Mathlib using only Lean's three standard axioms, with no external results assumed, no custom axioms, and no steps of this paper's own proof assumed; see [`lean/README.md`](lean/README.md).

Theorem numbers as in version 3 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_xy_heisenberg_continuous_transition/

## Contents

- `paper/xy_heisenberg_continuous_transition_v3.pdf`: the paper (v3, 26 pages).
- `paper/xy_heisenberg_continuous_transition_v3.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_xy_heisenberg_continuous_transition/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_xy_heisenberg_continuous_transition/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-21 10:44:36 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981054** (`2026-12-21 11:26:44 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_xy_heisenberg_continuous_transition/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_xy_heisenberg_continuous_transition/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 07:20:21 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981660** (`2026-12-26 07:36:36 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_xy_heisenberg_continuous_transition/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_xy_heisenberg_continuous_transition/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 22:18:06 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982366** (`2026-12-30 22:24:01 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
