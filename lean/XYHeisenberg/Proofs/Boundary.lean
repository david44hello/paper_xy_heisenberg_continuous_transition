-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.AngularCap
public import XYHeisenberg.Proofs.Caps
public import XYHeisenberg.Proofs.Opposite
public import XYHeisenberg.Proofs.Cost

@[expose] public section
noncomputable section
open MeasureTheory Classical

namespace XYHeisenberg

/-- Theorem 7.1 including all fixed angular caps, given identification by the
transverse stochastic order in the critical and subcritical regimes. -/
theorem caps_and_angles_of_transverse
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (u : Spin n)
    (β : ℝ) (hβ : 0 < β) (hc : β ≤ betaC d n u)
    (μ : Measure (Config d n)) (hg : IsZeroFieldGibbsState β μ) (hs : IsStationary μ)
    (hcrit : TransverseCriterion β μ) :
    (∀ δ : ℝ, 0 < δ → UniformLocalLimit β μ (CapBoundary δ)) ∧
    (∀ θ : ℝ, 0 ≤ θ → θ < Real.pi / 2 →
      UniformLocalLimit β μ (fun Λ b => ∃ w, ∀ j ∈ exteriorSites Λ, Real.cos θ ≤ spinDot w (b j))) := by
  have h := caps_of_transverse d n hd hn u β hβ hc μ hg hs hcrit
  exact ⟨h, angular_cap_limit hn h⟩

/-- It suffices to prove the transverse order on each axis on which the two
infinite colors do not coexist, with no assumption on other axes. -/
theorem no_coexistence_of_order {d n : ℕ} {β : ℝ} {μ : Measure (Config d n)}
    (hcrit : TransverseCriterion β μ)
    (horder : ∀ η : Measure (Config d n), IsZeroFieldGibbsState β η → ∀ v,
      fkLaw β η v (coexistence v) = 0 → TransverseBound β η v) :
    ∀ η : Measure (Config d n), IsZeroFieldGibbsState β η →
      SufficientAxes (fun v => fkLaw β η v (coexistence v) = 0) → η = μ :=
  fun η hη hv => hcrit η hη (hv.mono (horder η hη))

/-- Corollary 8.2 follows from the same two comparisons as Theorems 7.1–9.1.
The absolute-continuity implication is derived from the regular-axis criterion. -/
theorem cost_of_transverse_order
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (u : Spin n)
    (β : ℝ) (hβ : 0 < β) (hc : β ≤ betaC d n u)
    (μ : Measure (Config d n)) (hg : IsZeroFieldGibbsState β μ) (hs : IsStationary μ) (δ : ℝ) (hδ : 0 < δ)
    (hcrit : TransverseCriterion β μ)
    (horder : ∀ η : Measure (Config d n), IsZeroFieldGibbsState β η → ∀ v,
      fkLaw β η v (coexistence v) = 0 → TransverseBound β η v) :
    (∀ C : ℝ, UniformLocalLimit β μ fun Λ b =>
      ∃ c, CapBoundary δ Λ c ∧ boundaryEntropy β Λ b c ≤ ENNReal.ofReal C) ∧
    (∀ C : ℝ, UniformLocalLimit β μ fun Λ b =>
      ∃ c, CapBoundary δ Λ c ∧ boundaryCost Λ b c ≤ C) ∧
    (∀ M : ℕ, UniformLocalLimit β μ fun Λ b =>
      ∃ c, CapBoundary δ Λ c ∧ ((exteriorSites Λ).filter fun j => b j ≠ c j).card ≤ M) := by
  have hcap := caps_of_transverse d n hd hn u β hβ hc μ hg hs hcrit δ hδ
  have haxes := (axes_of_no_coexistence d n hd hn u β hβ hc μ hg hs
    (no_coexistence_of_order hcrit horder)).1
  exact cost_of_caps d n hd hn u β hβ hc μ hg hs δ hδ hcap
    (eq_of_ac_of_regular hn (stationary_regular d n hd hn u β hβ hc μ hg hs) haxes)

end XYHeisenberg
