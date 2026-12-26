-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Defs.Later
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Classical InformationTheory
open scoped ENNReal

namespace XYHeisenberg

variable {d n : ℕ}

/-- An orthogonal direction, transported from the first two coordinate vectors. -/
lemma perpendicular_spin (hn : 2 ≤ n) (u : Spin n) :
    ∃ w : Spin n, spinDot u w = 0 := by
  have ho : Orthonormal ℝ (fun i : Fin n => EuclideanSpace.single i (1 : ℝ)) :=
    EuclideanSpace.orthonormal_single
  let e := fun i : Fin n => EuclideanSpace.single i (1 : ℝ)
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hi : ‖e i‖ = ‖u.val‖ := (ho.1 i).trans (mem_sphere_zero_iff_norm.mp u.2).symm
  have hex : ∃ T : Vec n ≃ₗᵢ[ℝ] Vec n, T (e i) = u.val :=
    ⟨_, Submodule.reflection_sub hi⟩
  obtain ⟨T,hT⟩ := hex
  refine ⟨⟨T (e j), mem_sphere_zero_iff_norm.mpr ((T.norm_map _).trans (ho.1 j))⟩, ?_⟩
  change inner ℝ u.val (T (e j)) = 0
  rw [← hT, T.inner_map_map]
  exact ho.2 (show i ≠ j by simp [i,j])

/-- A positive lower bound c on the projection is a cap of angular radius less
than π/2. Its two supporting hemispheres can be chosen with separation depending
only on c, even if the center of the cap varies with the cube. -/
theorem cap_has_normals (hn : n = 2 ∨ n = 3) (c : ℝ) (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (Λ : Finset (Site d)) (b : Config d n) (u : Spin n),
      (∀ j ∈ exteriorSites Λ, c ≤ spinDot u (b j)) → CapBoundary δ Λ b := by
  let r := Real.sqrt (1 + c^2)
  have hr : 1 < r := by
    have h : r ^ 2 = 1 + c^2 := Real.sq_sqrt (by positivity)
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    nlinarith [sq_pos_of_pos hc]
  have hr0 : 0 < r := by linarith
  have hinv : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  refine ⟨1 - r⁻¹, sub_pos.mpr hinv, ?_⟩
  intro Λ b u hu
  have hu0 : ∀ j ∈ exteriorSites Λ, 0 ≤ spinDot u (b j) :=
    fun j hj => hc.le.trans (hu j hj)
  rcases hn with hn | hn
  · exact Or.inl ⟨hn, u, hu0⟩
  obtain ⟨w, hw⟩ := perpendicular_spin (by omega) u
  let z := u.val + c • w.val
  have hz : ‖z‖ = r := by
    have he : ‖z‖ ^ 2 = 1 + c^2 := by
      change inner ℝ u.val w.val = 0 at hw
      unfold z
      rw [norm_add_sq_real, inner_smul_right, hw,
        mem_sphere_zero_iff_norm.mp u.2, norm_smul, Real.norm_eq_abs, abs_of_pos hc,
        mem_sphere_zero_iff_norm.mp w.2]
      ring
    rw [show r = Real.sqrt (1 + c^2) from rfl, ← he, Real.sqrt_sq (norm_nonneg z)]
  let v : Spin n := ⟨r⁻¹ • z, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr0), hz, inv_mul_cancel₀ hr0.ne'])⟩
  refine Or.inr ⟨hn, u, v, ?_, hu0, ?_⟩
  · have he : spinDot u v = r⁻¹ := by
      change inner ℝ u.val w.val = 0 at hw
      change inner ℝ u.val (r⁻¹ • (u.val + c • w.val)) = _
      rw [inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq,
        mem_sphere_zero_iff_norm.mp u.2, inner_smul_right, hw]
      ring
    rw [he, abs_of_pos (inv_pos.mpr hr0), sub_sub_cancel]
  · intro j hj
    have h1 := hu j hj
    have h2 := (abs_le.mp (abs_spinDot_le_one w (b j))).1
    change 0 ≤ inner ℝ (r⁻¹ • (u.val + c • w.val)) (b j).val
    rw [real_inner_smul_left, inner_add_left, real_inner_smul_left]
    apply mul_nonneg (inv_nonneg.mpr hr0.le)
    unfold spinDot at h1 h2
    nlinarith

theorem fixed_cap_convergence {β : ℝ} {μ : Measure (Config d n)}
    (hn : n = 2 ∨ n = 3)
    (h : ∀ δ : ℝ, 0 < δ → UniformLocalLimit β μ (CapBoundary δ))
    (c : ℝ) (hc : 0 < c) :
    UniformLocalLimit β μ (fun Λ b => ∃ u, ∀ j ∈ exteriorSites Λ, c ≤ spinDot u (b j)) := by
  obtain ⟨δ, hδ, hnormals⟩ := cap_has_normals (d := d) hn c hc
  intro D f hf ε hε
  obtain ⟨R, hR⟩ := h δ hδ D f hf ε hε
  refine ⟨R, ?_⟩
  rintro Λ hΛ hsub b ⟨u, hu⟩
  exact hR Λ hΛ hsub b (hnormals Λ b u hu)

end XYHeisenberg
