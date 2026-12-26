-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.Interfaces
public import Mathlib.InformationTheory.KullbackLeibler.Basic

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Classical InformationTheory
open scoped ENNReal

namespace XYHeisenberg

variable {d n : ℕ}

/-- Theorem 5.1 identifies any stationary state with the periodic state of Lemma 2.2.
Thus Proposition 4.1 applies in every fixed direction. -/
theorem stationary_regular
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (u : Spin n)
    (β : ℝ) (hβ : 0 < β) (hc : β ≤ betaC d n u)
    (μ : Measure (Config d n)) (hg : IsZeroFieldGibbsState β μ) (hs : IsStationary μ) (v : Spin n) :
    RegularAxis β μ v := by
  obtain ⟨ρ, hρ, ht, hp, hv, _⟩ :=
    (lemma_2_2_from_below d n hd hn u).2.2 β hβ hc
  have : IsProbabilityMeasure ρ := hρ
  have heq := (theorem_5_1_stationary_uniqueness d n hd hn β hβ ρ ht hp hv).2.2 μ hg hs
  rw [heq]
  exact prop_4_1_ae_unique_sign_gibbs d n hd hn β hβ ρ ht hp hv v

theorem SufficientAxes.mono {P Q : Spin n → Prop} (h : SufficientAxes P)
    (imp : ∀ v, P v → Q v) : SufficientAxes Q := by
  rcases h with ⟨hn, v, hv⟩ | ⟨hn, v, w, hne, hv, hw⟩
  · exact Or.inl ⟨hn, v, imp v hv⟩
  · exact Or.inr ⟨hn, v, w, hne, imp v hv, imp w hw⟩

theorem sufficientAxes_of_all {P : Spin n → Prop} (hn : n = 2 ∨ n = 3)
    (h : ∀ v, P v) : SufficientAxes P := by
  have ho : Orthonormal ℝ (fun i : Fin n => EuclideanSpace.single i (1 : ℝ)) :=
    EuclideanSpace.orthonormal_single
  let axis : Fin n → Spin n := fun i =>
    ⟨EuclideanSpace.single i 1, mem_sphere_zero_iff_norm.mpr (ho.1 i)⟩
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  rcases hn with hn | hn
  · exact Or.inl ⟨hn, axis i, h _⟩
  · refine Or.inr ⟨hn, axis i, axis j, ?_, h _, h _⟩
    have hij : i ≠ j := by simp [i, j]
    have hz : spinDot (axis i) (axis j) = 0 := ho.2 hij
    simp [hz]

/-- A regularity criterion identifies every absolutely continuous Gibbs state,
even when its translation invariance is unknown. -/
theorem eq_of_ac_of_regular {β : ℝ} {μ : Measure (Config d n)}
    (hn : n = 2 ∨ n = 3) (hr : ∀ v, RegularAxis β μ v)
    (hid : ∀ η : Measure (Config d n), IsZeroFieldGibbsState β η →
      SufficientAxes (RegularAxis β η) → η = μ)
    (η : Measure (Config d n)) (hη : IsZeroFieldGibbsState β η) (hac : η ≪ μ) :
    η = μ := by
  apply hid η hη
  apply sufficientAxes_of_all hn
  intro v
  exact (hr v).filter_mono hac.ae_le

/-- A nontrivial convex decomposition is absolutely continuous in both components. -/
theorem extremal_of_ac {β : ℝ} {μ : Measure (Config d n)}
    (hg : IsZeroFieldGibbsState β μ)
    (hid : ∀ η : Measure (Config d n), IsZeroFieldGibbsState β η → η ≪ μ → η = μ) :
    ExtremalGibbs β μ := by
  refine ⟨hg, ?_⟩
  intro ν ξ hν hξ t ht ht' he
  have hleft : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.mpr ht).ne'
  have hright : ENNReal.ofReal (1 - t) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr ht')).ne'
  have hzero : ∀ A, μ A = 0 → ν A = 0 ∧ ξ A = 0 := by
    intro A hA
    rw [he, Measure.add_apply, Measure.smul_apply, Measure.smul_apply] at hA
    simpa [smul_eq_mul, add_eq_zero, mul_eq_zero, hleft, hright] using hA
  exact ⟨hid ν hν (fun A hA => (hzero A hA).1), hid ξ hξ (fun A hA => (hzero A hA).2)⟩

/-- The reduction in Section 8 isolates precisely the two stochastic comparison
steps. The regularity of the reference law and its inheritance are proved above. -/
theorem axes_of_transverse
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (u : Spin n)
    (β : ℝ) (hβ : 0 < β) (hc : β ≤ betaC d n u)
    (μ : Measure (Config d n)) (hg : IsZeroFieldGibbsState β μ) (hs : IsStationary μ)
    (hid : TransverseCriterion β μ)
    (horder : ∀ η : Measure (Config d n), IsZeroFieldGibbsState β η →
      ∀ v, RegularAxis β η v → TransverseBound β η v) :
    (∀ η : Measure (Config d n), IsZeroFieldGibbsState β η →
      SufficientAxes (RegularAxis β η) → η = μ) ∧ ExtremalGibbs β μ := by
  have hreg : ∀ η : Measure (Config d n), IsZeroFieldGibbsState β η →
      SufficientAxes (RegularAxis β η) → η = μ :=
    fun η hη haxes => hid η hη (haxes.mono (horder η hη))
  exact ⟨hreg, extremal_of_ac hg (eq_of_ac_of_regular hn
    (stationary_regular d n hd hn u β hβ hc μ hg hs) hreg)⟩

end XYHeisenberg
