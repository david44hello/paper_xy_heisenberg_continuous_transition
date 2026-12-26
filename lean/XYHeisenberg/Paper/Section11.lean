-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.SampleReady
public import XYHeisenberg.Proofs.AmplitudeOrder
public import XYHeisenberg.Proofs.Surface

/-! Finitary coding, the surface limit and uniqueness with twisted lattice
translations. The first amplitude uses a common deterministic ordering
of sites which commutes with translations. -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace XYHeisenberg

namespace Sampling
variable {d : ℕ}

lemma first_height (β : ℝ) (D : Finset (Site d)) (up : Bool) :
    firstWeight 3 β D up = fun u => axialWeight 3 β D up (D.restrict u) := by
  funext p
  have he (b : Bool) (r : D → ℝ) :
      (if b then fun i : D => β * r i * ((nnNeighbors i.1 \ D).card : ℝ) else 0) =
        fun i => wall β D b i * r i := by
    cases b <;> ext i <;> simp [wall,pins,mul_right_comm]
  dsimp only [firstWeight]
  rw [he up,he (!up)]
  rfl

lemma ordered_three {β : ℝ} (hβ : 0 ≤ β) : OrderedFirst 3 β d := by
  intro D L hDL x hx up q
  have hh := firstAmp_cubeSeqSample_nested (n := 3) hβ hDL up q hx
  rw [first_height,first_height,first_height] at hh
  exact hh

end Sampling

/-- Proposition 11.2. For XY or Heisenberg, d ≥ 3 and 0 < β ≤ βc the stationary
zero-field Gibbs state admits a measurable equivariant coding from iid labels,
with exact determination at each site by a finite box on a common full-measure set. -/
theorem proposition_11_2_coding
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (u : Spin n)
    (β : ℝ) (hβ : 0 < β) (hc : β ≤ betaC d n u)
    (μ : Measure (Config d n)) (hg : IsZeroFieldGibbsState β μ) (hs : IsStationary μ) :
    FinitaryCoding μ := by
  have : NeZero n := ⟨by omega⟩
  have H : Sampling.State β μ := ⟨hd,hn,hβ,⟨u,hc⟩,hg,hs⟩
  apply finitaryCoding_of_approxCoding hn β hβ μ hg
  rcases hn with rfl | rfl
  · exact Sampling.coding_two H
  · exact Sampling.coding_of_order H (Sampling.ordered_three hβ.le)

/-- Theorem 11.1. For XY or Heisenberg, d ≥ 3 and 0 < β ≤ βc, fix k ≥ 0 and a > 0.
The mean total variation distance of radius-k patches from the stationary Gibbs law
tends to zero uniformly over both mixtures of zero-field kernels on B(4R) and sets
of centers A ⊆ B(R) with |A| ≥ a R^(d−1). A zero-field Gibbs state invariant under d−1
independent translations, each with an optional fixed orthogonal spin map,
equals the stationary state. -/
theorem theorem_11_1_surface
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (u : Spin n)
    (β : ℝ) (hβ : 0 < β) (hc : β ≤ betaC d n u)
    (μ : Measure (Config d n)) (hg : IsZeroFieldGibbsState β μ) (hs : IsStationary μ) :
    SurfaceLimit β μ ∧
    ∀ η : Measure (Config d n), IsZeroFieldGibbsState β η → TwistedSymmetry η → η = μ :=
  surface_and_symmetry_of_coding d n hd hn u β hβ hc μ hg hs
    (proposition_11_2_coding d n hd hn u β hβ hc μ hg hs)

end XYHeisenberg
