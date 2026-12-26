<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's kernel checked the proofs in the library | passed |
| nanoda | an independent proof checker, run alongside Comparator | passed |
| Comparator | the eleven proved theorems match the eleven Lean statements we give | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_xy_heisenberg_continuous_transition/
<!-- LIVE-LINKS-END -->

# Continuous Phase Transition Proven for Classical XY and Heisenberg Magnets in 3D and Higher

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_xy_heisenberg_continuous_transition).

Theorem numbers as in version 1 of the paper.

## What is proved

All seven main theorems, one corollary, one lemma and two propositions have direct proofs from Mathlib. The eleven statements in [RegistryChallenge.lean](RegistryChallenge.lean) cover the nearest-neighbor classical XY and Heisenberg ferromagnets on the integer lattice in dimensions `d ≥ 3`. Spins have `n = 2` or `n = 3` components.

| Paper | Conclusion and scope |
| --- | --- |
| 1.1 | The onset of positive spontaneous magnetization occurs at a positive finite inverse temperature. Magnetization vanishes there and is continuous there. From zero inverse temperature through criticality the stationary zero-field Gibbs state is unique, is invariant under all orthogonal spin transformations, and has two-point correlation tending to zero. |
| 5.1 | At any positive inverse temperature, a stationary periodic limit with vanishing block second moment is the unique stationary zero-field Gibbs state and has full orthogonal symmetry. |
| 7.1 | The kernels converge locally to the stationary state, uniformly for exterior neighbors in a common closed XY semicircle or two closed Heisenberg hemispheres with `abs(v · w) ≤ 1 − δ` for fixed `δ > 0`. This includes each fixed angular cap radius `0 ≤ θ < π/2`. |
| 8.1 | A zero-field Gibbs state with regular embedded signs along sufficient axes equals the stationary state. The stationary state is extremal among all zero-field Gibbs states. |
| 8.2 | The convergence of 7.1 persists when comparing boundary data b to admissible c with the same fixed separation. Any uniform bound on the relative entropy of the interior law for b with respect to that for c, the boundary cost or the number of changed exterior neighbors suffices. |
| 9.1 | Zero coexistence probability along sufficient axes identifies a zero-field Gibbs state with the stationary state. Other extremal states have almost sure coexistence for each fixed axis, with at most one exception up to sign in Heisenberg and none in XY. The expected fraction of sites in infinite open components in translated boxes tends to zero uniformly in the state, axis and translate. |
| 10.1 | At every `β ≥ 0` and integer `R ≥ 1`, the expected count of ordered pairs of sites in positive and negative infinite clusters, respectively, at ℓ¹ distance at most R, restricted to at most M contacts, is at most `C(d,n,β,R) (M+1)` uniformly over zero-field Gibbs states, axes and integers `M ≥ 0`. Almost surely, finitely many contacts imply separation at infinity for all radii. |
| 10.2 | If a zero-field Gibbs state has almost surely finitely many contacts along sufficient axes, its translates converge locally at infinity to the stationary state. |
| 11.1 | Fix an integer `k ≥ 0` and `a > 0`. Total variation distances to the stationary law on radius-k patches tend to zero on average, uniformly over both mixtures of zero-field kernels on B(4R) and sets of centers `A ⊆ B(R)` of size at least `a R^(d−1)`. Invariance under `d−1` independent translations, each optionally composed with a fixed orthogonal spin map, identifies a zero-field Gibbs state with the stationary one. |
| 11.2 | The stationary zero-field Gibbs state has an exact translation-equivariant finitary coding from independent identically distributed site labels. |
| 12.1 | Each mixed forward coordinate difference of order k of the stationary zero-field Gibbs state's two-point function is bounded in absolute value by `C (1 + ‖x‖∞)^(2−d−k)`, including order zero. |

The statements from Section 7 onward use `0 < β ≤ βc`, except for Lemma 10.1 as indicated. The reference state is the unique stationary zero-field Gibbs state. Candidate Gibbs states need not be stationary. Sufficient axes means one axis for XY or two nonparallel axes for Heisenberg. Uniqueness for arbitrary zero-field Gibbs states at criticality remains open.

## Assumptions and coverage

The theorem parameters and hypotheses are part of the statements. No proof relies on an assumed result of the paper, a cited axiom, or an unchecked numerical calculation. Lean reports only `propext`, `Classical.choice` and `Quot.sound`. The [claim map](CLAIM_MAP.tsv) lists all eleven results plus the consequence after Proposition 10.2 and an example at the critical inverse temperature. Those two additional proofs are included in the library and axiom audit. The comparison file covers the eleven selected numbered results. Seven supporting results are outside this comparison. In particular, the spectral density formula of Lemma 2.2 is not a separate comparison target.

See the [reading guide](WHAT_TO_READ.md) for the definitions, proof routes and checks.

## How to verify

Install Lean with `elan`. The package pins the toolchain. From this directory run

```bash
bash scripts/check.sh
```

The script verifies the file hashes, scans the sources, builds the library and checks the axiom reports. It ends with `PASS Build, source scan and mapped declaration audit.`

To compare the eleven statements with their proofs and run the bundled nanoda checker, run

```bash
PATH="$(lean --print-prefix)/bin:$PATH" lake comparator --config=comparator.json
```

Only the statement file has open proof bodies, one per comparison. [RegistrySolution.lean](RegistrySolution.lean) imports the proofs under the same names.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0. See [LICENSE](../LICENSE).
