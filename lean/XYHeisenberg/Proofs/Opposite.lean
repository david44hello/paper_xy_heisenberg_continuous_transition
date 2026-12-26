-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.Density
public import XYHeisenberg.Proofs.JointTail

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace XYHeisenberg

variable {d n : ℕ}

/-- Given the zero-coexistence criterion in the first part of Theorem 9.1, the
extremal alternative and uniform vanishing density hold at 0 < β ≤ βc. -/
theorem opposite_of_criterion
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (u : Spin n)
    (β : ℝ) (hβ : 0 < β) (hc : β ≤ betaC d n u)
    (μ : Measure (Config d n)) (hg : IsZeroFieldGibbsState β μ) (hs : IsStationary μ)
    (hcriterion : ∀ η : Measure (Config d n), IsZeroFieldGibbsState β η →
      SufficientAxes (fun v => fkLaw β η v (coexistence v) = 0) → η = μ) :
    (∀ η : Measure (Config d n), IsZeroFieldGibbsState β η →
      SufficientAxes (fun v => fkLaw β η v (coexistence v) = 0) → η = μ) ∧
    (∀ η : Measure (Config d n), ExtremalGibbs β η → η ≠ μ →
      ¬ SufficientAxes (fun v => fkLaw β η v (coexistence v) ≠ 1)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in atTop, ∀ η : Measure (Config d n),
      IsZeroFieldGibbsState β η → ∀ v z, fkDensity β η v z L < ε) :=
  ⟨hcriterion, fun _ he hne => JointTail.exceptional_axes hcriterion he hne,
    fk_density_tends_zero d n hd hn u β hβ hc μ hg hs⟩


/-- A regular axis excludes both signs of infinite cluster. Thus the
zero-coexistence criterion suffices also for the regular-axis theorem.
Here the criterion must be proved independently of Theorem 8.1. -/
theorem axes_of_no_coexistence
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (u : Spin n)
    (β : ℝ) (hβ : 0 < β) (hc : β ≤ betaC d n u)
    (μ : Measure (Config d n)) (hg : IsZeroFieldGibbsState β μ) (hs : IsStationary μ)
    (hcriterion : ∀ η : Measure (Config d n), IsZeroFieldGibbsState β η →
      SufficientAxes (fun v => fkLaw β η v (coexistence v) = 0) → η = μ) :
    (∀ η : Measure (Config d n), IsZeroFieldGibbsState β η →
      SufficientAxes (RegularAxis β η) → η = μ) ∧ ExtremalGibbs β μ := by
  have : NeZero n := ⟨by omega⟩
  have hreg : ∀ η : Measure (Config d n), IsZeroFieldGibbsState β η →
      SufficientAxes (RegularAxis β η) → η = μ := by
    intro η hη hv
    exact hcriterion η hη (hv.mono (FKDensity.regular_no_coexistence hβ hη))
  exact ⟨hreg,extremal_of_ac hg (eq_of_ac_of_regular hn
    (stationary_regular d n hd hn u β hβ hc μ hg hs) hreg)⟩

/-- The constant sequence case of the comparison used for translated limits.
Every finite test of coexistence vanishes under the full zero-probability hypothesis. -/
theorem finite_coex_vanishes {β : ℝ} {η : Measure (Config d n)} {v : Spin n}
    (hv : fkLaw β η v (coexistence v) = 0) (D : Finset (Site d)) :
    Tendsto (fun _ : ℕ => (fkLaw β η v).real
      {p | ∃ x ∈ D, ∃ y ∈ D, oppositePair v p x y}) atTop (nhds 0) := by
  have hz : fkLaw β η v {p | ∃ x ∈ D, ∃ y ∈ D, oppositePair v p x y} = 0 := by
    apply measure_mono_null _ hv
    rintro p ⟨x,_,y,_,h⟩
    exact ⟨x,y,h⟩
  simp only [Measure.real,hz,ENNReal.toReal_zero]
  exact tendsto_const_nhds

end XYHeisenberg
