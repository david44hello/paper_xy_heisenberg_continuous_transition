-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.Twisted
public import XYHeisenberg.Proofs.Transport

@[expose] public section

noncomputable section

open MeasureTheory

namespace XYHeisenberg

variable {d n : ℕ}

/-- Both assertions of Theorem 11.1 follow from the exact finitary coding in
Proposition 11.2, in the stated range 0 < β ≤ βc. -/
theorem surface_and_symmetry_of_coding
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (u : Spin n)
    (β : ℝ) (hβ : 0 < β) (hc : β ≤ betaC d n u)
    (μ : Measure (Config d n)) (hg : IsZeroFieldGibbsState β μ) (hs : IsStationary μ)
    (hcode : FinitaryCoding μ) :
    SurfaceLimit β μ ∧
    ∀ η : Measure (Config d n), IsZeroFieldGibbsState β η → TwistedSymmetry η → η = μ := by
  have hlim := surface_of_coding d n hd hn u β hβ hc μ hg hs hcode
  exact ⟨hlim, twisted_of_surface d n hd hn u β hβ hc μ hg hs hlim⟩

end XYHeisenberg
