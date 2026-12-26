-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.Decay
public import XYHeisenberg.Proofs.ReflectionPositivity

@[expose] public section

noncomputable section

open MeasureTheory

namespace XYHeisenberg

/-- Theorem 12.1. For XY or Heisenberg, d ≥ 3 and 0 < β ≤ βc the stationary zero-field
Gibbs state's two-point function has every mixed forward coordinate difference of
order k bounded in absolute value by C (1 + ‖x‖∞)^(2−d−k), including k = 0. -/
theorem theorem_12_1_decay
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (u : Spin n)
    (β : ℝ) (hβ : 0 < β) (hc : β ≤ betaC d n u)
    (μ : Measure (Config d n)) (hg : IsZeroFieldGibbsState β μ) (hs : IsStationary μ) :
    PointwiseDecay (twoPoint μ) := by
  obtain ⟨hsym, hrp⟩ := twoPoint_reflections d n hd hn u β hβ hc μ hg hs
  exact decay_of_reflections d n hd hn u β hβ hc μ hg hs hsym hrp

end XYHeisenberg
