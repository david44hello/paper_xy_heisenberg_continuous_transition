-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Defs.Model
public import XYHeisenberg.Proofs.Sec5StationaryUniqueness
public import XYHeisenberg.Proofs.Sec6MainTheorem

@[expose] public section

/-!
# Main Theorem Statements

Main theorem statements for *Continuous Phase Transition Proven for Classical XY and Heisenberg
Magnets in 3D and Higher* (v1), stated directly on the real mathematical objects defined in
`XYHeisenberg.Defs.Model`.

Formalized main results:
- **Theorem 5.1 (`thm:stationary`)**: uniqueness and `O(n)`-invariance of the stationary
  zero-field Gibbs state at any `β > 0` admitting a periodic limit with vanishing block
  second moment.
- **Theorem 1.1 (`thm:main`)**: `0 < β_c < ∞`, continuity of the spontaneous magnetization
  `m(β_c) = 0` and `lim_{β → β_c} m(β) = 0`, uniqueness and `O(n)`-invariance of the
  stationary zero-field Gibbs state `μ_β` for every `0 ≤ β ≤ β_c`, and two-point decay
  `lim_{|x| → ∞} μ_β(S_0 · S_x) = 0`.
-/

noncomputable section

open MeasureTheory Filter Topology

namespace XYHeisenberg

/-- **Theorem 5.1 (`thm:stationary`)**:
Fix `d ≥ 3`, `n ∈ {2, 3}`, and `0 < β`. Suppose `μ` is a stationary probability measure on
`Config d n = (ℤ^d → S^{n-1})` that is a local limit of periodic zero-field spin measures on
tori `(ℤ/L_k ℤ)^d` (`L_k ≥ 3`, `L_k → ∞`) at nonnegative inverse temperatures `β_k → β`, and
satisfies the vanishing second moment condition
`lim_{L → ∞} μ(| |B_L|⁻¹ ∑_{x ∈ B_L} S_x |^2) = 0`.
Then at inverse temperature `β` there is a unique stationary (translation-invariant) zero-field
Gibbs state, namely `μ`, and it is `O(n)`-invariant. -/
theorem theorem_5_1_stationary_uniqueness
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (β : ℝ) (hβ : 0 < β)
    (μ : Measure (Config d n)) [IsProbabilityMeasure μ]
    (hstat : IsStationary μ)
    (hper : IsPeriodicLimit d n β μ)
    (hvan : VanishingBlockSecondMoment μ) :
    IsZeroFieldGibbsState β μ ∧
    IsOnInvariant μ ∧
    ∀ ν : Measure (Config d n),
      IsZeroFieldGibbsState β ν → IsStationary ν → ν = μ :=
  theorem_5_1_stationary_uniqueness_proof d n hd hn β hβ μ hstat hper hvan

/-- **Theorem 1.1 (`thm:main`)**:
Fix `d ≥ 3`, `n ∈ {2, 3}`, and any unit direction `u ∈ S^{n-1}`. Let `β_c = betaC d n u` be the
critical inverse temperature. Then:
1. `0 < β_c < ∞` (stated with explicit witness `∃ β ≥ 0, 0 < m(β)` alongside `0 < β_c`, ruling
   out the degenerate `sInf ∅ = 0` case on `ℝ`).
2. `m(β_c) = 0` and `lim_{β → β_c} m(β) = 0`.
3. For every `0 ≤ β ≤ β_c`, there is a unique stationary zero-field Gibbs state `μ`, it is
   `O(n)`-invariant, and its two-point function satisfies `lim_{|x| → ∞} μ(S_0 · S_x) = 0`
   (along `Filter.cofinite` on `ℤ^d`). -/
theorem theorem_1_1_continuous_transition
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (u : Spin n) :
    let βc := betaC d n u
    (∃ β : ℝ, 0 ≤ β ∧ 0 < spontaneousMag d n β u) ∧
    0 < βc ∧
    spontaneousMag d n βc u = 0 ∧
    Tendsto (fun β => spontaneousMag d n β u) (nhds βc) (nhds 0) ∧
    ∀ β : ℝ, 0 ≤ β → β ≤ βc →
      ∃ μ : Measure (Config d n),
        IsZeroFieldGibbsState β μ ∧
        IsStationary μ ∧
        IsOnInvariant μ ∧
        (∀ ν : Measure (Config d n),
          IsZeroFieldGibbsState β ν → IsStationary ν → ν = μ) ∧
        Tendsto (fun x : Site d => twoPoint μ x) cofinite (nhds 0) :=
  theorem_1_1_continuous_transition_proof d n hd hn u

end XYHeisenberg
