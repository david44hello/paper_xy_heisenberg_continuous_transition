-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.Criterion
public import XYHeisenberg.Proofs.Boundary

@[expose] public section
noncomputable section
open MeasureTheory
namespace XYHeisenberg

/-- Theorem 7.1. For d ≥ 3 and 0 < β ≤ βc the zero-field kernels converge locally to the
stationary Gibbs state uniformly over coupled exterior spins in a common closed semicircle
(XY) or two closed hemispheres with |v · w| ≤ 1 − δ for fixed δ > 0 (Heisenberg).
This includes each fixed cap radius 0 ≤ θ < π/2 with arbitrary center. -/
theorem theorem_7_1_caps
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (u : Spin n)
    (β : ℝ) (hβ : 0 < β) (hc : β ≤ betaC d n u)
    (μ : Measure (Config d n)) (hg : IsZeroFieldGibbsState β μ) (hs : IsStationary μ) :
    (∀ δ : ℝ, 0 < δ → UniformLocalLimit β μ (CapBoundary δ)) ∧
    (∀ θ : ℝ, 0 ≤ θ → θ < Real.pi / 2 →
      UniformLocalLimit β μ (fun Λ b => ∃ w, ∀ j ∈ exteriorSites Λ, Real.cos θ ≤ spinDot w (b j))) := by
  exact caps_and_angles_of_transverse d n hd hn u β hβ hc μ hg hs
    (transverse_criterion d n hd hn u β hβ hc μ hg hs)

end XYHeisenberg
