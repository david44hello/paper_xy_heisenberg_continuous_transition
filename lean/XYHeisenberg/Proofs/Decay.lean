-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.BlockMass
public import XYHeisenberg.Proofs.Radial
public import XYHeisenberg.Proofs.Directional

@[expose] public section

noncomputable section

open MeasureTheory

namespace XYHeisenberg

variable {d n : ℕ}

theorem twoPoint_unit_bound (μ : Measure (Config d n)) [IsProbabilityMeasure μ] (x : Site d) :
    |twoPoint μ x| ≤ 1 := by
  have h : ∀ᵐ ω ∂μ, ‖spinDot (ω 0) (ω x)‖ ≤ 1 :=
    ae_of_all μ (fun ω => by rw [Real.norm_eq_abs]; exact abs_spinDot_le_one _ _)
  simpa [twoPoint, Real.norm_eq_abs] using norm_integral_le_of_norm_le_const h

/-- The quantitative decay statement follows from the directional estimates
once the box bound is applied to the stationary Gibbs state. -/
theorem decay_of_normal_estimates
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (u : Spin n)
    (β : ℝ) (hβ : 0 < β) (hc : β ≤ betaC d n u)
    (μ : Measure (Config d n)) (hg : IsZeroFieldGibbsState β μ) (hs : IsStationary μ)
    (hdir : NormalEstimates (twoPoint μ)) :
    PointwiseDecay (twoPoint μ) := by
  have : IsProbabilityMeasure μ := hg.1
  exact decay_of_estimates hd (twoPoint μ) (twoPoint_unit_bound μ)
    (twoPoint_box_mass d n hd hn u β hβ hc μ hg hs) hdir

/-- Reduction of Theorem 12.1 for the stationary state at 0 < β ≤ βc to
reflection symmetry and positivity on the coordinate and diagonal planes. -/
theorem decay_of_reflections
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (u : Spin n)
    (β : ℝ) (hβ : 0 < β) (hc : β ≤ betaC d n u)
    (μ : Measure (Config d n)) (hg : IsZeroFieldGibbsState β μ) (hs : IsStationary μ)
    (hsym : ReflectionSymmetry (twoPoint μ)) (hrp : ReflectionBound (twoPoint μ)) :
    PointwiseDecay (twoPoint μ) := by
  have : IsProbabilityMeasure μ := hg.1
  exact decay_of_normal_estimates d n hd hn u β hβ hc μ hg hs
    (NormalDirection.normal_estimates _ (twoPoint_unit_bound μ) hsym hrp)

end XYHeisenberg
