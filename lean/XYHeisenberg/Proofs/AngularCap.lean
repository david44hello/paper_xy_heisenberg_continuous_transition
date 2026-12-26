-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.CapGeometry
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section
noncomputable section

open MeasureTheory

namespace XYHeisenberg

/-- The fixed-cap sentence of Theorem 7.1 follows uniformly for each angular
radius strictly below π/2, even with a moving center. -/
theorem angular_cap_limit {d n : ℕ} (hn : n = 2 ∨ n = 3)
    {β : ℝ} {μ : Measure (Config d n)}
    (h : ∀ δ : ℝ, 0 < δ → UniformLocalLimit β μ (CapBoundary δ))
    (θ : ℝ) (hθ : 0 ≤ θ) (hπ : θ < Real.pi / 2) :
    UniformLocalLimit β μ (fun Λ b => ∃ w, ∀ j ∈ exteriorSites Λ,
      Real.cos θ ≤ spinDot w (b j)) :=
  fixed_cap_convergence hn h _ (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], hπ⟩)

end XYHeisenberg
