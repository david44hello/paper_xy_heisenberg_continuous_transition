# Reading guide

Theorem numbers follow version 1 of *Continuous Phase Transition Proven for Classical XY and Heisenberg Magnets in 3D and Higher*. All paths in this guide are relative to the Lean directory. Within the library, `Paper/`, `Proofs/` and `Defs/` are subdirectories of [XYHeisenberg](XYHeisenberg/).

The comments above the compared theorems summarize the mathematical hypotheses and conclusions. The model and reference state are specified below. Other comments, including those at the head of a file, are short descriptions that may omit hypotheses. What is proved is the Lean statement below each theorem comment.

## Where to start

[RegistryChallenge.lean](RegistryChallenge.lean) presents the definitions and eleven statements together. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) links them to declarations in the `XYHeisenberg` namespace. The proof files below establish those statements using Mathlib and Lean's three standard axioms. All the work needed from other mathematical results is proved or imported as proved library theorems. There are no cited axioms, numerical inputs or assumptions replacing steps in the paper.

| Paper | Read the conclusions in |
| --- | --- |
| 1.1, 5.1 | [Paper/Statements.lean](XYHeisenberg/Paper/Statements.lean) |
| 7.1 | [Paper/Section7.lean](XYHeisenberg/Paper/Section7.lean) |
| 8.1, 8.2, 9.1, 10.2 | [Paper/Sections8to10.lean](XYHeisenberg/Paper/Sections8to10.lean) |
| 10.1 | [Proofs/Surgery.lean](XYHeisenberg/Proofs/Surgery.lean) |
| 11.1, 11.2 | [Paper/Section11.lean](XYHeisenberg/Paper/Section11.lean) |
| 12.1 | [Paper/Section12.lean](XYHeisenberg/Paper/Section12.lean) |

Unless a different range is stated, the later theorems are for lattice dimension at least three, two or three spin components and positive inverse temperature at most the critical value. For any unit direction u the critical value is `betaC d n u`. The reference measure μ, where present, is any stationary zero-field Gibbs state. Theorem 1.1 gives its existence and uniqueness in this range. A candidate Gibbs state η need not be stationary. Lemma 10.1 uses no reference state and applies at all nonnegative inverse temperatures.

## Model and limiting operations

[Defs/Model.lean](XYHeisenberg/Defs/Model.lean) defines sites as integer vectors and spins as vectors on the Euclidean unit sphere. The reference law is normalized surface measure. Each unordered nearest-neighbor bond touching the volume contributes once to the Gibbs exponent. Here `hamiltonian` is the log of the unnormalized weight with a positive coefficient β on the sum of spin inner products. The finite kernel tilts product measure and glues the interior spins to the prescribed exterior. The infinite Gibbs condition imposes the resulting integral identities for every finite volume and measurable event. Translation invariance is a separate hypothesis.

The pressure uses the upper limit of free-boundary log partition functions divided by volume. The spontaneous magnetization is the derivative from the right at zero field in the unit direction `u`. The critical inverse temperature is the infimum of the nonnegative inverse temperatures with positive magnetization in this direction. Theorem 1.1 includes a witness that this set is nonempty as well as a positive lower bound for its infimum. The pressure and derivative arguments are in `PressureMag` and `Sec2PressureAndIR`.

The same file defines `LocalConverges`, `UniformLocalLimit` and the predicates for regular axes, bonds, coding and decay. Convergence at spatial infinity uses the cofinite filter on the integer lattice, so the test must hold outside a finite set. The uniform local limits test continuous functions of spins in each fixed finite window. The uniformity extends to all admissible lattice cubes containing a sufficiently large centered box.

## Proof routes

### Criticality and stationary uniqueness

The lemmas in `InfraredBound` and `Sec2PressureAndIR` use even tori of side at least four to construct periodic limits with vanishing block second moments in the positive range through criticality. A periodic limit is a local limit along growing tori with inverse temperatures converging to the target. [CriticalWitness.lean](XYHeisenberg/Proofs/CriticalWitness.lean) supplies a state meeting the hypotheses of Theorem 5.1 at the positive critical point in each model. The uniqueness criterion of Theorem 5.1 accepts any sequence satisfying its hypotheses, without a parity restriction.

At β = 0, `unique_zeroFieldGibbsState_zero` in `Sec6MainTheorem` gives the product law even without stationarity. This implies extremality and the reduced-symmetry uniqueness assertion at zero. In `Witness`, `zeroFieldGibbsInterior_zero` identifies the interior law independently of the boundary and the product two-point function vanishes away from the origin. These facts give the elementary endpoint cases of boundary convergence and the two-point bound. The later numbered comparisons use positive β except as noted for Lemma 10.1.

The comparison of absolute spin components uses `SortingEntropy`, `StrictInteraction` and `Sec3AmplitudeOrder`. For the signs, `FiniteIsing`, `RandomCurrentSwitch`, `StationaryCluster` and `Sec4EmbeddedIsing` establish correlation comparisons, the switching argument, infinite-cluster control and reconstruction. The stationary proof combines this with ergodic decomposition in `Sec5StationaryUniqueness`. `Sec6MainTheorem` combines uniqueness, symmetry and the pressure estimates.

### Boundary data, arbitrary Gibbs states and contacts

Theorem 7.1 uses `Caps` and `Boundary`. The proof compares transverse lengths, averages translates of enclosing boxes in `MovingBoxes`, and uses angular modes and the equality cases of the resulting bounds. In three components the joint-amplitude step is in `Saturation` and `JointAmplitude`. The order of the conclusions differs from their numbering. The finite-window comparison in `WindowComparison` first gives the criterion of Theorem 9.1. It then yields Theorem 8.1 and the bounded-cost statement. The comparison in Corollary 8.2 uses the relative entropy of the interior law for b with respect to that for c. Its real cutoff is nonnegative before conversion to an extended nonnegative real. Regularity refers to uniqueness of the embedded sign law for almost every amplitude environment.

For each projection axis, the bond law uses one independent label per unoriented edge. The cluster has a sign determined by the projection. The statements about exceptional axes are for each fixed axis. In the three-component case, two nonparallel exceptions are excluded. The expected fraction of sites in infinite open components in translated boxes tends to zero uniformly over zero-field Gibbs states, axes and translates.

Lemma 10.1 counts ordered pairs of sites, the first in a positive infinite cluster and the second in a negative one, at ℓ¹ distance at most R. The expectation includes the indicator of at most M contacts. The proof uses local changes one neighbor at a time and then induction on displacement. This argument works at every positive inverse temperature. At zero inverse temperature all bonds are closed almost surely, so there are no pairs to count. Proposition 10.2 passes to limits of translates by comparing finite windows before removing their boundaries. The additional [ContactTail.lean](XYHeisenberg/Proofs/ContactTail.lean) proves the consequence following the proposition. A finite modification affects membership in infinite components only within a finite set, so finiteness of contacts is a tail event. If translates of an extremal state fail to converge locally to the stationary state, contacts must be infinite almost surely for each fixed axis with the stated limit on exceptions.

### Coding and surface order

The initial sampling order is lexicographic. Translating a finite set preserves the order, and restricting to an inner box preserves the relative order of its sites. `CodingFKG` implements the sequential common-quantile draws. `AmplitudeOrder` compares the absolute first coordinate in nested boxes. The two-component reduction is in `RadialLimit` and the three-component application is in `Paper/Section11`. Theorem 7.1 makes the lower and upper limits agree. For the conditional second amplitude in three components, `CircleGap` identifies the difference of the squared-amplitude means with a weighted angular harmonic. Its weight avoids division by a vanishing transverse length. `CircleOrder` and `CircleLimit` prove convergence by first fixing an inner box, passing to the limit of the inputs there, and then increasing its size.

`BoxLaw` proves that the joint sample has the exact interior Gibbs marginal for the reference boundary along the second axis. `BandMeasure` transfers each limiting amplitude law to the corresponding stationary marginal. `SignSamples` and `SampleReady` use independent sign quantiles and exclude ties. For almost every original label array the finite samplers converge stably under arbitrary changes outside growing boxes. `SampleLimit` turns that stability into approximate local determination. The final sweep in `CodingSweep` gives exact determination at each site on a single measurable set of full measure.

`Transport` and `Twisted` deduce the surface estimate and the uniqueness statement. Local total variation is the supremum of the absolute differences of event probabilities. For fixed patch radius `k ≥ 0` and `a > 0`, the ambient laws are mixtures of zero-field kernels on B(4R). Average the distances from the stationary law over centers in `A ⊆ B(R)` with `|A| ≥ a R^(d−1)`. The average is well-defined for large R and tends to zero uniformly in both the law and A. The twisted symmetries allow one fixed orthogonal spin map per independent lattice translation. Identity maps give ordinary translation symmetries.

### Decay

`ReflectionPositivity`, `BlockMass`, `Radial`, `Directional` and `Decay` combine reflection inequalities, block estimates and bounds on differences. A list of coordinate indices describes iterated forward differences. A list of length `k` gives an upper bound in absolute value with exponent `2 − d − k`, with a constant allowed to depend on the list. The empty list recovers the two-point bound.

## Reproducing the checks

Use the pinned Lean toolchain and Mathlib revision. Run `bash scripts/check.sh` in this directory. It checks the file hashes, scans for disallowed constructs and checks the mapped axiom lists against [AUDIT.md](AUDIT.md). The command `lake env lean PrintAxioms.lean` displays the declarations and dependencies. The two additional entries in the axiom audit are the positive critical witness and the consequence about contacts.

For the eleven numbered conclusions, `PATH="$(lean --print-prefix)/bin:$PATH" lake comparator --config=comparator.json` compares the library proofs imported by `RegistrySolution.lean` against the independently elaborated statements in `RegistryChallenge.lean`. The configuration enables the nanoda checker bundled with Lean 4.35.0. Both nanoda and the default Lean kernel accepted the solution. A separate run of nanoda 0.4.32 checked the same exported solution. These are two runs of one independent checker. The same exported solution was also accepted by `leanchecker-paranoid --from-export`, `lean4lean --import`, `con-leche --verified` and `con-ron --verified` from the pinned toolchain. Each program ran separately on the same file. These checks concern the eleven comparison targets and their dependencies. A mathematical reading checks that the formal statements express the paper's claims.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0. See [LICENSE](../LICENSE).
