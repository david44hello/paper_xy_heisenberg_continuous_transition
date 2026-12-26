-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Paper.Section7
public import XYHeisenberg.Proofs.WindowComparison
public import XYHeisenberg.Proofs.Escape

/-! Theorems 8.1 and 9.1 and their consequences. The FK comparison is
independent of the regular-axis identification, so we apply it first. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal

namespace XYHeisenberg

/-- Theorem 9.1. For d ≥ 3 and 0 < β ≤ βc a zero-field Gibbs state with zero coexistence
probability on one XY or two nonparallel Heisenberg axes equals the stationary state.
In any other extremal state coexistence holds almost surely for each fixed axis with
at most one exception up to sign in Heisenberg and none in XY. The expected fraction
of sites in infinite clusters vanishes uniformly in Gibbs state, axis and box translate. -/
theorem theorem_9_1_opposite
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (u : Spin n)
    (β : ℝ) (hβ : 0 < β) (hc : β ≤ betaC d n u)
    (μ : Measure (Config d n)) (hg : IsZeroFieldGibbsState β μ) (hs : IsStationary μ) :
    (∀ η : Measure (Config d n), IsZeroFieldGibbsState β η →
      SufficientAxes (fun v => fkLaw β η v (coexistence v) = 0) → η = μ) ∧
    (∀ η : Measure (Config d n), ExtremalGibbs β η → η ≠ μ →
      ¬ SufficientAxes (fun v => fkLaw β η v (coexistence v) ≠ 1)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in atTop, ∀ η : Measure (Config d n),
      IsZeroFieldGibbsState β η → ∀ v z, fkDensity β η v z L < ε) := by
  apply opposite_of_criterion d n hd hn u β hβ hc μ hg hs
  refine no_coexistence_of_order (transverse_criterion d n hd hn u β hβ hc μ hg hs) ?_
  intro η hη v hv
  exact FKProof.transverseBound_of_approximation d n hn β hβ η hη v (Window.constant hη hv)

/-- Theorem 8.1. For d ≥ 3 and 0 < β ≤ βc a zero-field Gibbs state with one regular XY
axis or two nonparallel regular Heisenberg axes equals the stationary zero-field Gibbs
state. The latter is extremal among all zero-field Gibbs states. -/
theorem theorem_8_1_axes
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (u : Spin n)
    (β : ℝ) (hβ : 0 < β) (hc : β ≤ betaC d n u)
    (μ : Measure (Config d n)) (hg : IsZeroFieldGibbsState β μ) (hs : IsStationary μ) :
    (∀ η : Measure (Config d n), IsZeroFieldGibbsState β η →
      SufficientAxes (RegularAxis β η) → η = μ) ∧ ExtremalGibbs β μ := by
  exact axes_of_no_coexistence d n hd hn u β hβ hc μ hg hs
    (theorem_9_1_opposite d n hd hn u β hβ hc μ hg hs).1

/-- Corollary 8.2. For d ≥ 3 and 0 < β ≤ βc the uniform local limit of Theorem 7.1 holds
for b compared to admissible c (XY semicircle or Heisenberg hemispheres with
|v · w| ≤ 1 − δ for fixed δ > 0) under any fixed bound on the relative entropy
of the interior law for b with respect to that for c, the boundary cost or the
number of changed exterior neighbors. -/
theorem corollary_8_2_cost
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (u : Spin n)
    (β : ℝ) (hβ : 0 < β) (hc : β ≤ betaC d n u)
    (μ : Measure (Config d n)) (hg : IsZeroFieldGibbsState β μ) (hs : IsStationary μ) (δ : ℝ) (hδ : 0 < δ) :
    (∀ C : ℝ, 0 ≤ C → UniformLocalLimit β μ fun Λ b =>
      ∃ c, CapBoundary δ Λ c ∧ boundaryEntropy β Λ b c ≤ ENNReal.ofReal C) ∧
    (∀ C : ℝ, UniformLocalLimit β μ fun Λ b =>
      ∃ c, CapBoundary δ Λ c ∧ boundaryCost Λ b c ≤ C) ∧
    (∀ M : ℕ, UniformLocalLimit β μ fun Λ b =>
      ∃ c, CapBoundary δ Λ c ∧ ((exteriorSites Λ).filter fun j => b j ≠ c j).card ≤ M) := by
  have bounds := cost_of_caps d n hd hn u β hβ hc μ hg hs δ hδ
    ((theorem_7_1_caps d n hd hn u β hβ hc μ hg hs).1 δ hδ)
    (eq_of_ac_of_regular hn (stationary_regular d n hd hn u β hβ hc μ hg hs)
      (theorem_8_1_axes d n hd hn u β hβ hc μ hg hs).1)
  exact ⟨fun C _ => bounds.1 C, bounds.2⟩

/-- Proposition 10.2. For d ≥ 3 and 0 < β ≤ βc, if contacts are almost surely finite for
a zero-field Gibbs state along one XY axis or two nonparallel Heisenberg axes,
its translates converge locally at infinity to the stationary zero-field Gibbs state. -/
theorem proposition_10_2_far_contacts
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (u : Spin n)
    (β : ℝ) (hβ : 0 < β) (hc : β ≤ betaC d n u)
    (μ : Measure (Config d n)) (hg : IsZeroFieldGibbsState β μ) (hs : IsStationary μ)
    (η : Measure (Config d n)) (hη : IsZeroFieldGibbsState β η)
    (hfin : SufficientAxes (fun v => ∀ᵐ p ∂fkLaw β η v, (contacts v p).Finite)) :
    ∀ (D : Finset (Site d)) (f : (D → Spin n) → ℝ), Continuous f →
      Tendsto (fun z : Site d => ∫ ω, f (D.restrict (shiftSite z ω)) ∂η)
        cofinite (𝓝 (∫ ω, f (D.restrict ω) ∂μ)) := by
  exact Window.escape_of_comparison d n hd hn u β hβ hc μ hg hs η hη hfin
    (FKProof.transverseBound_of_approximation d n hn β hβ)

end XYHeisenberg
