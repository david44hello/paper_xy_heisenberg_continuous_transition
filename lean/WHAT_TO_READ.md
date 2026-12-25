# Reading Guide

Theorem numbers as in version 1 of *Continuous Phase Transition Proven for Classical XY and Heisenberg Magnets in 3D and Higher*.

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## 1. Scope and Formalized Results

This Lean 4 library formalizes **Theorem 1.1** (`XYHeisenberg.theorem_1_1_continuous_transition`) and **Theorem 5.1** (`XYHeisenberg.theorem_5_1_stationary_uniqueness`) in `XYHeisenberg/Paper/Statements.lean` for every lattice dimension `d >= 3` and both spin dimensions `n = 2` (XY) and `n = 3` (classical Heisenberg).

- **Assumed outside results:** None. Every intermediate analytic, probabilistic, combinatorial, and geometric lemma used in Sections 1 through 6 is proved directly in Lean from Mathlib.
- **Custom axioms / computer checks:** None. Both compared declarations depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Not formalized in this package:** The later-section results of version 1 — Theorem 7.1 (nonconstant boundary data in a semicircle or intersection of two nonparallel closed hemispheres), Theorem 8.1 and Corollary 8.2 (regular-axis and boundary-cost criteria for arbitrary Gibbs states, and extremality of `mu_beta` among all Gibbs states), Theorem 9.1 (no-coexistence criterion), Lemma 10.1 and Proposition 10.2 (contact separation and local convergence at spatial infinity), Theorem 11.1 and Proposition 11.2 (surface-order total variation bound, hyperplane-translation uniqueness, and finitary i.i.d. coding), and Theorem 12.1 (quantitative `O(|x|^{2-d-|alpha|})` decay of finite differences of the two-point function).

## 2. Concrete Definitions (`XYHeisenberg/Defs/Model.lean`)

All definitions referenced by the compared theorems reside in one file, `XYHeisenberg/Defs/Model.lean`, in the same order as in `RegistryChallenge.lean`:

- **Lattice:** `Site d = Fin d -> Z`, `box L = [-L, L]^d cap Z^d`, `touchingEdges`, `internalEdges`, `boundaryEdges`.
- **Spins and reference laws:** `Vec n = EuclideanSpace R (Fin n)`, `Spin n = Metric.sphere (0 : Vec n) 1`, `Config d n = Site d -> Spin n`, `uniformSpin n` (normalized uniform surface probability measure via `Measure.toSphere`), `refMeasure` (`Measure.pi`), and `infiniteRefMeasure` (`Measure.infinitePi`).
- **Gibbs specifications and symmetries:** `edgeEnergy`, `fieldEnergy`, `hamiltonian`, `zeroFieldGibbsKernel` (via `Measure.tilted`), `IsZeroFieldGibbsState` (DLR equations for all finite `Lambda` and measurable `A`), `IsStationary` (all lattice shifts `shiftSite z`), and `IsOnInvariant` (all linear isometries `R : Vec n ~=li[R] Vec n`).
- **Periodic torus limits:** `TorusSite d L = Fin d -> ZMod L`, `torusSpinLaw`, `periodicMeasure`, `LocalConverges` (convergence on all continuous finite-volume cylinder functions), `IsPeriodicLimit` (`L_k >= 3`, `0 <= beta_k`, `L_k -> infinity`, `beta_k -> beta`), and `VanishingBlockSecondMoment`.
- **Thermodynamic quantities:** `freePartition`, `pressure` (`Filter.limsup` of per-site free-boundary log-partition function), `spontaneousMag` (right derivative `derivWithin` of `pressure` at `h = 0` on `Set.Ici 0`), `betaC = sInf { beta : R | 0 <= beta /\ 0 < spontaneousMag d n beta u }`, and `twoPoint mu x = integral_omega (omega 0 . omega x) d mu`.
- **Modeling note on `beta_c < infinity`:** Because `sInf empty = 0` on `R`, `theorem_1_1_continuous_transition` pairs `0 < betaC d n u` with the explicit witness `exists beta : R, 0 <= beta /\ 0 < spontaneousMag d n beta u`.

## 3. Module Architecture (18 Library Modules)

Every module in `XYHeisenberg/` lies in the transitive import graph of `XYHeisenberg/Paper/Statements.lean`:

1. `XYHeisenberg/Defs/Model.lean` — Core definitions of the lattice, spins, Gibbs states, torus measures, pressure, spontaneous magnetization, and `beta_c`.
2. `XYHeisenberg/Proofs/Witness.lean` — Non-vacuous joint-consistency witness at `beta = 0` (`infiniteRefMeasure` is a stationary `O(n)`-invariant zero-field Gibbs state with zero two-point correlation for `x != 0`).
3. `XYHeisenberg/Proofs/Trifurcation.lean` — Finite graph trifurcation counting lemma (number of disjoint trifurcation blocks is bounded by boundary cardinality).
4. `XYHeisenberg/Proofs/StationaryCluster.lean` — Uniqueness of the infinite open cluster for any stationary opening-only edge law on `Z^d` (without assuming ergodicity or closing-edge finite energy).
5. `XYHeisenberg/Proofs/FiniteIsing.lean` — Finite-volume ferromagnetic Ising correlation inequalities (Griffiths I, Griffiths II, coupling/field monotonicity, doubled-sign comparison).
6. `XYHeisenberg/Proofs/RandomCurrentSwitch.lean` — Finite-volume random-current expansion and switching lemma for ferromagnetic Ising models.
7. `XYHeisenberg/Proofs/PlanarGinibre.lean` — Planar XY (`n = 2`) Ginibre correlation inequality and monotonicity.
8. `XYHeisenberg/Proofs/SortingEntropy.lean` — Conditional quantile sorting coupling and surface-order relative entropy bound (Lemma 3.2), parametrized to support both `n = 2` and `n = 3`.
9. `XYHeisenberg/Proofs/StrictInteraction.lean` — Strict supermodularity and cycle-dependent lower bound on mixed partial derivatives of the effective amplitude log-partition function (Lemma 3.3).
10. `XYHeisenberg/Proofs/ErgodicDecomp.lean` — Translation-ergodic decomposition of stationary zero-field Gibbs states on `Config d n`.
11. `XYHeisenberg/Proofs/InfraredBound.lean` — Reflection positivity and the Frohlich-Simon-Spencer infrared bound on finite tori `(Z/LZ)^d` (Section 2).
12. `XYHeisenberg/Proofs/PressureMag.lean` — Existence and convexity of free-boundary pressure, variational formula for `spontaneousMag`, and upper semicontinuity in `beta` (Lemma 2.1).
13. `XYHeisenberg/Proofs/Sec2PressureAndIR.lean` — Positivity and finiteness `0 < beta_c < infinity` and existence of critical/subcritical periodic limits with vanishing block second moment and decaying two-point function (Lemma 2.2).
14. `XYHeisenberg/Proofs/Sec3AmplitudeOrder.lean` — Stochastic ordering of amplitude fields for ergodic Gibbs states (Proposition 3.1) and conditional joint-amplitude equality for `n = 3`.
15. `XYHeisenberg/Proofs/Sec4EmbeddedIsing.lean` — Embedded Ising sign laws, double random-current uniqueness in a stationary amplitude environment (Proposition 4.1), and spin reconstruction from joint amplitudes and unique sign laws.
16. `XYHeisenberg/Proofs/Sec5StationaryUniqueness.lean` — Assembly of Theorem 5.1 (`O(n)`-invariance of every ergodic Gibbs state via hyperplane reflections and Cartan-Dieudonne, amplitude equality, embedded sign uniqueness, and ergodic decomposition).
17. `XYHeisenberg/Proofs/Sec6MainTheorem.lean` — Assembly of Theorem 1.1 (`beta = 0` via `Witness`, `0 < beta <= beta_c` via Lemma 2.2 and Theorem 5.1, `m(beta_c) = 0` via Lemma 2.1 and `O(n)`-invariance, and continuity at `beta_c` via upper semicontinuity).
18. `XYHeisenberg/Paper/Statements.lean` — Public statements of `theorem_5_1_stationary_uniqueness` and `theorem_1_1_continuous_transition`.

## 4. Verification Checks

- **Lean 4 kernel (`bash scripts/check.sh`):** Verifies `FROZEN_STATEMENTS_SHA256SUMS`, scans all Lean files for forbidden constructs (allowing only the 2 open proof goals in `RegistryChallenge.lean`), builds `XYHeisenberg` and `RegistrySolution`, and confirms `AUDIT.md` matches `#print axioms` for both declarations in `CLAIM_MAP.tsv`.
- **Statement comparison (`lake comparator --config=comparator.json`):** Independently checks that `RegistrySolution` proves the exact types stated in `RegistryChallenge.lean` for both `XYHeisenberg.theorem_5_1_stationary_uniqueness` and `XYHeisenberg.theorem_1_1_continuous_transition` under `[propext, Classical.choice, Quot.sound]`, and runs the independent `nanoda` kernel checker (`"enable_nanoda": true`).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
