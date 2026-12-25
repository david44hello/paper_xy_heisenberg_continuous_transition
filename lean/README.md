<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

The formalized main theorems are proved using only Lean's three standard axioms, with no external results assumed (scope exceptions listed below).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's kernel checked every proof in `lean/` | passed |
| nanoda | an independent proof checker, run alongside Comparator | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_xy_heisenberg_continuous_transition/
<!-- LIVE-LINKS-END -->

# Lean 4 Formalization

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_xy_heisenberg_continuous_transition).

Theorem numbers as in version 1 of the paper.

This folder formalizes **Theorem 1.1** (continuous phase transition for the nearest-neighbor classical XY and Heisenberg ferromagnets on `Z^d`, `d >= 3`, `n in {2, 3}`) and **Theorem 5.1** (uniqueness and `O(n)`-invariance of the stationary zero-field Gibbs state at `β > 0` from any stationary periodic limit with vanishing block second moment) of *Continuous Phase Transition Proven for Classical XY and Heisenberg Magnets in 3D and Higher*.

- **What is proved (2 compared main theorems, zero outside inputs):** `XYHeisenberg.theorem_1_1_continuous_transition` (Theorem 1.1) and `XYHeisenberg.theorem_5_1_stationary_uniqueness` (Theorem 5.1) in `XYHeisenberg/Paper/Statements.lean`, stated directly on concrete Mathlib objects in `XYHeisenberg/Defs/Model.lean`. Every lemma used in their proofs (infrared bound on tori, pressure convexity and upper semicontinuity, ergodic decomposition, quantile sorting entropy, strict amplitude interaction and supermodularity, finite Ising Griffiths inequalities, random-current switching, and stationary opening-only cluster uniqueness) is proved in Lean from Mathlib with no outside inputs and no custom axioms.
- **What is assumed:** Nothing beyond Lean's three standard axioms and Mathlib.
- **What is not in Lean:** Later-section extensions of version 1 of the paper are not formalized in this package: Theorem 7.1 (nonconstant hemisphere boundary data), Theorem 8.1 and Corollary 8.2 (regular-axis and boundary-cost criteria for arbitrary Gibbs states, and extremality of `μ_β` among all Gibbs states), Theorem 9.1 (no-coexistence criterion), Lemma 10.1 and Proposition 10.2 (contact separation and local convergence at spatial infinity), Theorem 11.1 and Proposition 11.2 (surface-order total variation bound, hyperplane-translation uniqueness, and finitary i.i.d. coding), and Theorem 12.1 (quantitative `O(|x|^{2-d-|alpha|})` pointwise finite-difference decay).
- **Comparator files:** `RegistryChallenge.lean` contains the exact self-contained definitions and the 2 compared theorem statements with open proof bodies, checked by `lake comparator --config=comparator.json` against `RegistrySolution.lean`.

See [WHAT_TO_READ.md](WHAT_TO_READ.md) for the proof architecture, modeling details, module map, and verification runs.

## How to verify

Install Lean with `elan` (the version is pinned in `lean-toolchain`) and run from the `lean/` directory:

```bash
bash scripts/check.sh
```

The script checks frozen hashes, scans all Lean sources (verifying exactly 2 open proof goals in `RegistryChallenge.lean` and zero forbidden constructs elsewhere), builds `XYHeisenberg` and `RegistrySolution`, and checks `AUDIT.md` against Lean's axiom reports for all declarations in `CLAIM_MAP.tsv`. To run the independent statement comparison and `nanoda` check, run `lake comparator --config=comparator.json`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
