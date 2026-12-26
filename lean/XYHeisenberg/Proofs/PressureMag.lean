-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Defs.Model
public import XYHeisenberg.Proofs.Witness
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Pressure, Spontaneous Magnetization, and Upper Semicontinuity (Lemma 2.1)

This module proves Lemma 2.1 (`lem:pressure`):
1. The free-boundary log-partition function per site converges to `pressure d n β h u`.
2. `h ↦ pressure d n β h u` is convex and even on `ℝ`, so `spontaneousMag d n β u ≥ 0`.
3. For every `β ≥ 0` and unit `u : Spin n`, `spontaneousMag d n β u` equals the maximum of
   `∫ ω, spinDot u (ω 0) ∂η` over all stationary zero-field Gibbs states `η` at `β`.
4. `β ↦ spontaneousMag d n β u` is upper semicontinuous on `[0, ∞)`.
-/

noncomputable section

open MeasureTheory Filter Topology Classical Finset
open scoped ENNReal BigOperators

namespace XYHeisenberg

section Combinatorics

private lemma box_card (d L : ℕ) : (box (d := d) L).card = (2 * L + 1) ^ d := by
  unfold box
  rw [Fintype.card_piFinset]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
  congr 1
  omega

private lemma box_card_pos (d L : ℕ) : 0 < (box (d := d) L).card := by
  rw [box_card]
  positivity

private lemma nnNeighbors_card_le {d : ℕ} (x : Site d) : (nnNeighbors x).card ≤ 2 * d := by
  unfold nnNeighbors
  calc ((Finset.univ : Finset (Fin d)).biUnion (fun i => {x + unitStep i, x - unitStep i})).card
      ≤ ∑ i : Fin d, ({x + unitStep i, x - unitStep i} : Finset (Site d)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin d, 2 := Finset.sum_le_sum fun _ _ => Finset.card_le_two
    _ = 2 * d := by simp [mul_comm]

private lemma touchingEdges_card_le {d : ℕ} (Λ : Finset (Site d)) :
    (touchingEdges Λ).card ≤ 2 * d * Λ.card := by
  unfold touchingEdges
  calc (Λ.biUnion (fun x => (nnNeighbors x).image (fun y => s(x, y)))).card
      ≤ ∑ x ∈ Λ, ((nnNeighbors x).image (fun y => s(x, y))).card := Finset.card_biUnion_le
    _ ≤ ∑ x ∈ Λ, (nnNeighbors x).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ ≤ ∑ _x ∈ Λ, (2 * d) := Finset.sum_le_sum fun x _ => nnNeighbors_card_le x
    _ = 2 * d * Λ.card := by simp [mul_comm]

private lemma internalEdges_card_le {d : ℕ} (Λ : Finset (Site d)) :
    (internalEdges Λ).card ≤ 2 * d * Λ.card :=
  (Finset.card_filter_le _ _).trans (touchingEdges_card_le Λ)

private lemma mem_box_iff {d L : ℕ} {x : Site d} :
    x ∈ box (d := d) L ↔ ∀ i : Fin d, -(L : ℤ) ≤ x i ∧ x i ≤ (L : ℤ) := by
  simp [box, Fintype.mem_piFinset, Finset.mem_Icc]

private lemma boundaryEdges_box_card_le (d L : ℕ) [NeZero d] :
    (boundaryEdges (box (d := d) L)).card ≤ 2 * d * (2 * L + 1) ^ (d - 1) := by
  let facePos : Fin d → Finset (Site d) := fun i =>
    (box (d := d) L).filter (fun x => x i = (L : ℤ))
  let faceNeg : Fin d → Finset (Site d) := fun i =>
    (box (d := d) L).filter (fun x => x i = -(L : ℤ))
  have hface_card : ∀ (i : Fin d) (c : ℤ),
      ((box (d := d) L).filter (fun x => x i = c)).card ≤ (2 * L + 1) ^ (d - 1) := by
    intro i c
    let proj : Site d → ({j : Fin d // j ≠ i} → ℤ) := fun x j => x j.1
    let target : Finset ({j : Fin d // j ≠ i} → ℤ) :=
      Fintype.piFinset (fun _ => Finset.Icc (-(L : ℤ)) (L : ℤ))
    have hcard_le : ((box (d := d) L).filter (fun x => x i = c)).card ≤ target.card := by
      refine Finset.card_le_card_of_injOn proj (fun x hx => ?_) (fun x hx y hy hxy => ?_)
      · simp only [Finset.mem_coe, Finset.mem_filter, mem_box_iff] at hx
        simp only [Finset.mem_coe, target, Fintype.mem_piFinset, Finset.mem_Icc, proj]
        intro j
        exact hx.1 j.1
      · simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
        ext j
        by_cases hj : j = i
        · rw [hj, hx.2, hy.2]
        · exact congrFun hxy ⟨j, hj⟩
    have htcard : target.card = (2 * L + 1) ^ (d - 1) := by
      unfold target
      rw [Fintype.card_piFinset]
      simp only [Finset.prod_const, Finset.card_univ, Int.card_Icc]
      have hfc : Fintype.card {j : Fin d // j ≠ i} = d - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      rw [hfc]
      congr 1
      omega
    exact hcard_le.trans htcard.le
  have hsub : boundaryEdges (box (d := d) L) ⊆
      (Finset.univ : Finset (Fin d)).biUnion (fun i =>
        (facePos i).image (fun x => s(x, x + unitStep i)) ∪
        (faceNeg i).image (fun x => s(x, x - unitStep i))) := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨htouch, hnotint⟩
    rcases Finset.mem_biUnion.mp htouch with ⟨x, hx, hye⟩
    rcases Finset.mem_image.mp hye with ⟨y, hy, rfl⟩
    have hy_not : y ∉ box (d := d) L := by
      intro hybox
      apply hnotint
      intro v hv
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact hx
      · exact hybox
    rcases Finset.mem_biUnion.mp hy with ⟨i, _, hyi⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hyi
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
    rcases hyi with rfl | rfl
    · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, ?_, rfl⟩)
      refine Finset.mem_filter.mpr ⟨hx, ?_⟩
      have hxb := mem_box_iff.mp hx
      by_contra hne
      apply hy_not
      refine mem_box_iff.mpr fun j => ?_
      by_cases hj : j = i
      · subst hj
        simp only [Pi.add_apply, unitStep, ↓reduceIte]
        have := hxb j
        omega
      · simp only [Pi.add_apply, unitStep, hj, ↓reduceIte, add_zero]
        exact hxb j
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, ?_, rfl⟩)
      refine Finset.mem_filter.mpr ⟨hx, ?_⟩
      have hxb := mem_box_iff.mp hx
      by_contra hne
      apply hy_not
      refine mem_box_iff.mpr fun j => ?_
      by_cases hj : j = i
      · subst hj
        simp only [Pi.sub_apply, unitStep, ↓reduceIte]
        have := hxb j
        omega
      · simp only [Pi.sub_apply, unitStep, hj, ↓reduceIte, sub_zero]
        exact hxb j
  calc (boundaryEdges (box (d := d) L)).card
      ≤ ((Finset.univ : Finset (Fin d)).biUnion (fun i =>
          (facePos i).image (fun x => s(x, x + unitStep i)) ∪
          (faceNeg i).image (fun x => s(x, x - unitStep i)))).card := Finset.card_le_card hsub
    _ ≤ ∑ i : Fin d, ((facePos i).image (fun x => s(x, x + unitStep i)) ∪
          (faceNeg i).image (fun x => s(x, x - unitStep i))).card := Finset.card_biUnion_le
    _ ≤ ∑ i : Fin d, (((facePos i).image (fun x => s(x, x + unitStep i))).card +
          ((faceNeg i).image (fun x => s(x, x - unitStep i))).card) :=
        Finset.sum_le_sum fun _ _ => Finset.card_union_le _ _
    _ ≤ ∑ i : Fin d, ((facePos i).card + (faceNeg i).card) :=
        Finset.sum_le_sum fun _ _ => add_le_add Finset.card_image_le Finset.card_image_le
    _ ≤ ∑ _i : Fin d, ((2 * L + 1) ^ (d - 1) + (2 * L + 1) ^ (d - 1)) :=
        Finset.sum_le_sum fun i _ => add_le_add (hface_card i _) (hface_card i _)
    _ = 2 * d * (2 * L + 1) ^ (d - 1) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring

private lemma boundaryEdges_box_div_card_le (d L : ℕ) [NeZero d] :
    ((boundaryEdges (box (d := d) L)).card : ℝ) / ((box (d := d) L).card : ℝ) ≤
      (2 * (d : ℝ)) / (2 * (L : ℝ) + 1) := by
  have hd : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
  have h1 : (boundaryEdges (box (d := d) L)).card ≤ 2 * d * (2 * L + 1) ^ (d - 1) :=
    boundaryEdges_box_card_le d L
  have h2 : (box (d := d) L).card = (2 * L + 1) * (2 * L + 1) ^ (d - 1) := by
    rw [box_card, ← pow_succ', Nat.sub_add_cancel hd]
  have hpos1 : (0 : ℝ) < (2 * (L : ℝ) + 1) := by positivity
  have hpos2 : (0 : ℝ) < ((2 * L + 1) ^ (d - 1) : ℕ) := by positivity
  rw [h2, Nat.cast_mul, show ((2 * L + 1 : ℕ) : ℝ) = 2 * (L : ℝ) + 1 by push_cast; ring]
  rw [div_le_div_iff₀ (mul_pos hpos1 hpos2) hpos1]
  have h1r : ((boundaryEdges (box (d := d) L)).card : ℝ) ≤
      2 * (d : ℝ) * (((2 * L + 1) ^ (d - 1) : ℕ) : ℝ) := by
    exact_mod_cast h1
  nlinarith

private lemma nnNeighbors_translate {d : ℕ} (t x : Site d) :
    nnNeighbors (t + x) = (nnNeighbors x).image (fun y => t + y) := by
  ext z
  simp only [nnNeighbors, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_image]
  constructor
  · rintro ⟨i, rfl | rfl⟩
    · exact ⟨x + unitStep i, ⟨i, Or.inl rfl⟩, (add_assoc t x (unitStep i)).symm⟩
    · exact ⟨x - unitStep i, ⟨i, Or.inr rfl⟩, (add_sub_assoc t x (unitStep i)).symm⟩
  · rintro ⟨y, ⟨i, rfl | rfl⟩, rfl⟩
    · exact ⟨i, Or.inl (add_assoc t x (unitStep i)).symm⟩
    · exact ⟨i, Or.inr (add_sub_assoc t x (unitStep i)).symm⟩

private lemma touchingEdges_translate {d : ℕ} (t : Site d) (Λ : Finset (Site d)) :
    touchingEdges (Λ.image (fun x => t + x)) =
      (touchingEdges Λ).image (Sym2.map (fun x => t + x)) := by
  ext e
  simp only [touchingEdges, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨x', ⟨x, hx, rfl⟩, y', hy', rfl⟩
    rw [nnNeighbors_translate] at hy'
    rcases Finset.mem_image.mp hy' with ⟨y, hy, rfl⟩
    exact ⟨s(x, y), ⟨x, hx, y, hy, rfl⟩, rfl⟩
  · rintro ⟨e', ⟨x, hx, y, hy, rfl⟩, rfl⟩
    refine ⟨t + x, ⟨x, hx, rfl⟩, t + y, ?_, rfl⟩
    rw [nnNeighbors_translate]
    exact Finset.mem_image.mpr ⟨y, hy, rfl⟩

private lemma internalEdges_translate {d : ℕ} (t : Site d) (Λ : Finset (Site d)) :
    internalEdges (Λ.image (fun x => t + x)) =
      (internalEdges Λ).image (Sym2.map (fun x => t + x)) := by
  have hinj : Function.Injective (fun x : Site d => t + x) := add_right_injective t
  ext e
  simp only [internalEdges, Finset.mem_filter, touchingEdges_translate, Finset.mem_image]
  constructor
  · rintro ⟨⟨e', he', rfl⟩, hall⟩
    refine ⟨e', ⟨he', fun v hv => ?_⟩, rfl⟩
    have hv' : ∃ a ∈ Λ, t + a = t + v :=
      hall (t + v) (Sym2.mem_map.mpr ⟨v, hv, rfl⟩)
    rcases hv' with ⟨w, hw, htw⟩
    exact (hinj htw) ▸ hw
  · rintro ⟨e', ⟨he', hall⟩, rfl⟩
    refine ⟨⟨e', he', rfl⟩, fun v hv => ?_⟩
    rcases Sym2.mem_map.mp hv with ⟨w, hw, rfl⟩
    exact ⟨w, hall w hw, rfl⟩

private lemma boundaryEdges_translate {d : ℕ} (t : Site d) (Λ : Finset (Site d)) :
    boundaryEdges (Λ.image (fun x => t + x)) =
      (boundaryEdges Λ).image (Sym2.map (fun x => t + x)) := by
  have hinj : Function.Injective (fun x : Site d => t + x) := add_right_injective t
  ext e
  simp only [boundaryEdges, Finset.mem_filter, touchingEdges_translate, Finset.mem_image]
  constructor
  · rintro ⟨⟨e', he', rfl⟩, hnot⟩
    refine ⟨e', ⟨he', fun hall => hnot fun v hv => ?_⟩, rfl⟩
    rcases Sym2.mem_map.mp hv with ⟨w, hw, rfl⟩
    exact ⟨w, hall w hw, rfl⟩
  · rintro ⟨e', ⟨he', hnot⟩, rfl⟩
    refine ⟨⟨e', he', rfl⟩, fun hall => hnot fun v hv => ?_⟩
    have hv' : ∃ a ∈ Λ, t + a = t + v :=
      hall (t + v) (Sym2.mem_map.mpr ⟨v, hv, rfl⟩)
    rcases hv' with ⟨w, hw, htw⟩
    exact (hinj htw) ▸ hw

end Combinatorics

section FreePartitionAndConvergence

private lemma continuous_freeHamiltonian {d n : ℕ} (β h : ℝ) (u : Spin n) (Λ : Finset (Site d)) :
    Continuous (freeHamiltonian (d := d) (n := n) β h u Λ) := by
  unfold freeHamiltonian
  refine Continuous.add ?_ ?_
  · refine continuous_const.mul (continuous_finsetSum _ fun e _ => ?_)
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Sym2.lift_mk, freeEdgeDot]
      by_cases hx : x ∈ Λ
      · by_cases hy : y ∈ Λ
        · simp only [hx, hy, ↓reduceDIte]
          exact Continuous.inner
            (continuous_subtype_val.comp (continuous_apply (⟨x, hx⟩ : Λ)))
            (continuous_subtype_val.comp (continuous_apply (⟨y, hy⟩ : Λ)))
        · simp only [hx, hy, ↓reduceDIte]; exact continuous_const
      · simp only [hx, ↓reduceDIte]; exact continuous_const
  · refine continuous_const.mul (continuous_finsetSum _ fun x _ => ?_)
    exact Continuous.inner continuous_const (continuous_subtype_val.comp (continuous_apply x))

private lemma abs_freeHamiltonian_le {d n : ℕ} (β h : ℝ) (u : Spin n) (Λ : Finset (Site d))
    (σ : Λ → Spin n) :
    |freeHamiltonian β h u Λ σ| ≤ (2 * (d : ℝ) * |β| + |h|) * (Λ.card : ℝ) := by
  unfold freeHamiltonian
  have h1 : |β * ∑ e ∈ internalEdges Λ,
      Sym2.lift ⟨freeEdgeDot Λ σ, freeEdgeDot_symm Λ σ⟩ e| ≤
      2 * (d : ℝ) * |β| * (Λ.card : ℝ) := by
    rw [abs_mul]
    have hsum : |∑ e ∈ internalEdges Λ,
        Sym2.lift ⟨freeEdgeDot Λ σ, freeEdgeDot_symm Λ σ⟩ e| ≤
        ((internalEdges Λ).card : ℝ) := by
      calc |∑ e ∈ internalEdges Λ,
              Sym2.lift ⟨freeEdgeDot Λ σ, freeEdgeDot_symm Λ σ⟩ e|
          ≤ ∑ e ∈ internalEdges Λ,
              |Sym2.lift ⟨freeEdgeDot Λ σ, freeEdgeDot_symm Λ σ⟩ e| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _e ∈ internalEdges Λ, (1 : ℝ) := by
            refine Finset.sum_le_sum fun e _ => ?_
            induction e using Sym2.ind with
            | _ x y =>
              simp only [Sym2.lift_mk, freeEdgeDot]
              by_cases hx : x ∈ Λ
              · by_cases hy : y ∈ Λ
                · simp only [hx, hy, ↓reduceDIte]; exact abs_spinDot_le_one _ _
                · simp [hx, hy]
              · simp [hx]
        _ = ((internalEdges Λ).card : ℝ) := by simp
    have hcard : ((internalEdges Λ).card : ℝ) ≤ 2 * (d : ℝ) * (Λ.card : ℝ) := by
      exact_mod_cast internalEdges_card_le Λ
    calc |β| * |∑ e ∈ internalEdges Λ,
            Sym2.lift ⟨freeEdgeDot Λ σ, freeEdgeDot_symm Λ σ⟩ e|
        ≤ |β| * (2 * (d : ℝ) * (Λ.card : ℝ)) :=
          mul_le_mul_of_nonneg_left (hsum.trans hcard) (abs_nonneg _)
      _ = 2 * (d : ℝ) * |β| * (Λ.card : ℝ) := by ring
  have h2 : |h * ∑ x : Λ, spinDot u (σ x)| ≤ |h| * (Λ.card : ℝ) := by
    rw [abs_mul]
    have hsum : |∑ x : Λ, spinDot u (σ x)| ≤ (Λ.card : ℝ) := by
      calc |∑ x : Λ, spinDot u (σ x)|
          ≤ ∑ x : Λ, |spinDot u (σ x)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _x : Λ, (1 : ℝ) := Finset.sum_le_sum fun x _ => abs_spinDot_le_one _ _
        _ = (Λ.card : ℝ) := by simp
    exact mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
  calc |β * ∑ e ∈ internalEdges Λ,
          Sym2.lift ⟨freeEdgeDot Λ σ, freeEdgeDot_symm Λ σ⟩ e +
        h * ∑ x : Λ, spinDot u (σ x)|
      ≤ |β * ∑ e ∈ internalEdges Λ,
          Sym2.lift ⟨freeEdgeDot Λ σ, freeEdgeDot_symm Λ σ⟩ e| +
        |h * ∑ x : Λ, spinDot u (σ x)| := abs_add_le _ _
    _ ≤ 2 * (d : ℝ) * |β| * (Λ.card : ℝ) + |h| * (Λ.card : ℝ) := add_le_add h1 h2
    _ = (2 * (d : ℝ) * |β| + |h|) * (Λ.card : ℝ) := by ring

private lemma freePartition_pos (d n : ℕ) [NeZero n] (β h : ℝ) (u : Spin n) (L : ℕ) :
    0 < freePartition d n β h u L := by
  unfold freePartition
  exact integral_exp_pos
    ((Real.continuous_exp.comp (continuous_freeHamiltonian β h u _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

private lemma abs_pressureSeq_le (d n : ℕ) [NeZero n] (β h : ℝ) (u : Spin n) (L : ℕ) :
    |((box (d := d) L).card : ℝ)⁻¹ * Real.log (freePartition d n β h u L)| ≤
      2 * (d : ℝ) * |β| + |h| := by
  set B := box (d := d) L
  set C : ℝ := (2 * (d : ℝ) * |β| + |h|) * (B.card : ℝ)
  have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (box_card_pos d L)
  have hint : Integrable (fun σ : B → Spin n => Real.exp (freeHamiltonian β h u B σ))
      (refMeasure B n) :=
    (Real.continuous_exp.comp (continuous_freeHamiltonian β h u B)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hlo : Real.exp (-C) ≤ freePartition d n β h u L := by
    calc Real.exp (-C) = ∫ _σ : B → Spin n, Real.exp (-C) ∂(refMeasure B n) := by simp
      _ ≤ freePartition d n β h u L :=
        integral_mono (integrable_const _) hint fun σ =>
          Real.exp_le_exp.mpr (abs_le.mp (abs_freeHamiltonian_le β h u B σ)).1
  have hhi : freePartition d n β h u L ≤ Real.exp C := by
    calc freePartition d n β h u L
        ≤ ∫ _σ : B → Spin n, Real.exp C ∂(refMeasure B n) :=
          integral_mono hint (integrable_const _) fun σ =>
            Real.exp_le_exp.mpr (abs_le.mp (abs_freeHamiltonian_le β h u B σ)).2
      _ = Real.exp C := by simp
  have hlog_lo : -C ≤ Real.log (freePartition d n β h u L) := by
    rw [← Real.log_exp (-C)]
    exact Real.log_le_log (Real.exp_pos _) hlo
  have hlog_hi : Real.log (freePartition d n β h u L) ≤ C := by
    rw [← Real.log_exp C]
    exact Real.log_le_log (freePartition_pos d n β h u L) hhi
  have habs : |Real.log (freePartition d n β h u L)| ≤ C := abs_le.mpr ⟨hlog_lo, hlog_hi⟩
  rw [abs_mul, abs_of_pos (inv_pos.mpr hBpos)]
  calc (B.card : ℝ)⁻¹ * |Real.log (freePartition d n β h u L)|
      ≤ (B.card : ℝ)⁻¹ * C := mul_le_mul_of_nonneg_left habs (inv_pos.mpr hBpos).le
    _ = 2 * (d : ℝ) * |β| + |h| := by
        dsimp [C]
        field_simp [hBpos.ne']

/-- Factorization of a product of continuous observables supported on pairwise disjoint subsets
under `refMeasure Λ n`. -/
private lemma integral_prod_of_pairwiseDisjoint {d n : ℕ} [NeZero n]
    {ι : Type*} (s : Finset ι) (Λ : Finset (Site d))
    (A : ι → Finset (Site d))
    (hsub : ∀ i ∈ s, A i ⊆ Λ)
    (hdisj : (s : Set ι).PairwiseDisjoint A)
    (g : (i : ι) → (A i → Spin n) → ℝ)
    (hg : ∀ i ∈ s, Continuous (g i)) :
    ∫ σ : Λ → Spin n, (∏ i ∈ s.attach, g i.1 (fun x => σ ⟨x.1, hsub i.1 i.2 x.2⟩))
      ∂(refMeasure Λ n) =
    ∏ i ∈ s, ∫ τ : A i → Spin n, g i τ ∂(refMeasure (A i) n) := by
  classical
  induction s using Finset.induction_on generalizing Λ with
  | empty => simp
  | @insert a s ha ih =>
    have hsub_a : A a ⊆ Λ := hsub a (Finset.mem_insert_self a s)
    have hsub_s : ∀ i ∈ s, A i ⊆ Λ \ A a := by
      intro i hi x hx
      refine Finset.mem_sdiff.mpr ⟨hsub i (Finset.mem_insert_of_mem hi) hx, ?_⟩
      intro hxAa
      have hda : Disjoint (A a) (A i) :=
        hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
          (fun h => ha (h ▸ hi))
      exact Finset.disjoint_left.mp hda hxAa hx
    have hdisj_s : (s : Set ι).PairwiseDisjoint A :=
      hdisj.subset (by intro i hi; exact Finset.mem_insert_of_mem hi)
    let e1 : Λ ≃ A a ⊕ (Λ \ A a : Finset (Site d)) :=
      { toFun := fun x =>
          if hx : x.1 ∈ A a then Sum.inl ⟨x.1, hx⟩
          else Sum.inr ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩
        invFun := fun y => match y with
          | Sum.inl x => ⟨x.1, hsub_a x.2⟩
          | Sum.inr x => ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩
        left_inv := fun ⟨x, hx⟩ => by
          by_cases hxa : x ∈ A a <;> simp [hxa]
        right_inv := fun y => by
          cases y with
          | inl x => simp [x.2]
          | inr x =>
            have hxnot : x.1 ∉ A a := (Finset.mem_sdiff.mp x.2).2
            simp [hxnot] }
    let em : (Λ → Spin n) ≃ᵐ (A a → Spin n) × ((Λ \ A a : Finset (Site d)) → Spin n) :=
      { toFun := fun σ =>
          (fun x => σ ⟨x.1, hsub_a x.2⟩,
           fun x => σ ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩)
        invFun := fun p x =>
          if hx : x.1 ∈ A a then p.1 ⟨x.1, hx⟩
          else p.2 ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩
        left_inv := fun σ => by
          funext ⟨x, hx⟩
          by_cases hxa : x ∈ A a <;> simp [hxa]
        right_inv := fun ⟨p1, p2⟩ => by
          ext x
          · simp [x.2]
          · have hxnot : x.1 ∉ A a := (Finset.mem_sdiff.mp x.2).2
            simp [hxnot]
        measurable_toFun :=
          (measurable_pi_iff.mpr fun x => measurable_pi_apply _).prodMk
            (measurable_pi_iff.mpr fun x => measurable_pi_apply _)
        measurable_invFun := measurable_pi_iff.mpr fun x => by
          change Measurable (fun p : (A a → Spin n) × ((Λ \ A a : Finset (Site d)) → Spin n) =>
            if hx : x.1 ∈ A a then p.1 ⟨x.1, hx⟩
            else p.2 ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩)
          by_cases hxa : x.1 ∈ A a
          · have hfn : (fun p : (A a → Spin n) × ((Λ \ A a : Finset (Site d)) → Spin n) =>
                if hx : x.1 ∈ A a then p.1 ⟨x.1, hx⟩
                else p.2 ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩) =
                fun p => p.1 ⟨x.1, hxa⟩ := by funext p; simp [hxa]
            rw [hfn]
            exact (measurable_pi_apply (⟨x.1, hxa⟩ : A a)).comp measurable_fst
          · have hfn : (fun p : (A a → Spin n) × ((Λ \ A a : Finset (Site d)) → Spin n) =>
                if hx : x.1 ∈ A a then p.1 ⟨x.1, hx⟩
                else p.2 ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩) =
                fun p => p.2 ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hxa⟩⟩ := by funext p; simp [hxa]
            rw [hfn]
            exact (measurable_pi_apply (⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hxa⟩⟩ : (Λ \ A a : Finset (Site d)))).comp measurable_snd }
    have hmap_em : (refMeasure Λ n).map em =
        (refMeasure (A a) n).prod (refMeasure (Λ \ A a) n) := by
      have hinv : ((refMeasure (A a) n).prod (refMeasure (Λ \ A a) n)).map em.symm =
          refMeasure Λ n := by
        symm
        unfold refMeasure
        refine Measure.pi_eq fun t ht => ?_
        rw [Measure.map_apply em.symm.measurable (MeasurableSet.univ_pi ht)]
        let s₁ : A a → Set (Spin n) := fun x => t ⟨x.1, hsub_a x.2⟩
        let s₂ : (Λ \ A a : Finset (Site d)) → Set (Spin n) :=
          fun x => t ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩
        have hpre : em.symm ⁻¹' Set.univ.pi t = Set.univ.pi s₁ ×ˢ Set.univ.pi s₂ := by
          ext ⟨p1, p2⟩
          simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod,
            s₁, s₂, em]
          constructor
          · intro h
            refine ⟨fun x => ?_, fun x => ?_⟩
            · have := h ⟨x.1, hsub_a x.2⟩
              simpa [x.2] using this
            · have := h ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩
              have hxnot : x.1 ∉ A a := (Finset.mem_sdiff.mp x.2).2
              simpa [hxnot] using this
          · rintro ⟨h1, h2⟩ ⟨x, hx⟩
            by_cases hxa : x ∈ A a
            · simpa [hxa] using h1 ⟨x, hxa⟩
            · simpa [hxa] using h2 ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxa⟩⟩
        rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
        rw [← Equiv.prod_comp e1.symm, Fintype.prod_sum_type]
        rfl
      rw [← hinv, Measure.map_map em.measurable em.symm.measurable]
      simp
    let f1 : (A a → Spin n) → ℝ := g a
    let f2 : ((Λ \ A a : Finset (Site d)) → Spin n) → ℝ := fun τ =>
      ∏ i ∈ s.attach, g i.1 (fun x => τ ⟨x.1, hsub_s i.1 i.2 x.2⟩)
    have hf1_cont : Continuous f1 := hg a (Finset.mem_insert_self a s)
    have hf2_cont : Continuous f2 :=
      continuous_finsetProd _ fun i _ =>
        (hg i.1 (Finset.mem_insert_of_mem i.2)).comp
          (continuous_pi fun x => continuous_apply _)
    have hprod_eq : ∀ σ : Λ → Spin n,
        (∏ i ∈ (insert a s).attach, g i.1 (fun x => σ ⟨x.1, hsub i.1 i.2 x.2⟩)) =
          f1 (em σ).1 * f2 (em σ).2 := by
      intro σ
      have h1 : (∏ i ∈ (insert a s).attach, g i.1 (fun x => σ ⟨x.1, hsub i.1 i.2 x.2⟩)) =
          ∏ i ∈ insert a s,
            (if hi : i ∈ insert a s then g i (fun x => σ ⟨x.1, hsub i hi x.2⟩) else 1) := by
        rw [← Finset.prod_attach (insert a s)]
        refine Finset.prod_congr rfl fun i _ => by simp [i.2]
      rw [h1, Finset.prod_insert ha]
      simp only [Finset.mem_insert_self, ↓reduceDIte]
      congr 1
      rw [← Finset.prod_attach s]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [Finset.mem_insert_of_mem i.2, em]
    simp_rw [hprod_eq]
    have hcont_mul : Continuous (fun p : (A a → Spin n) × ((Λ \ A a : Finset (Site d)) → Spin n) =>
        f1 p.1 * f2 p.2) := (hf1_cont.comp continuous_fst).mul (hf2_cont.comp continuous_snd)
    rw [← integral_map em.measurable.aemeasurable hcont_mul.aestronglyMeasurable, hmap_em,
      integral_prod_mul, Finset.prod_insert ha]
    congr 1
    exact ih (Λ \ A a) hsub_s hdisj_s (fun i hi => hg i (Finset.mem_insert_of_mem hi))

private lemma freePartition_translate {d n : ℕ} [NeZero n] (β h : ℝ) (u : Spin n)
    (t : Site d) (Λ : Finset (Site d)) :
    ∫ σ : (Λ.image (fun x => t + x)) → Spin n,
        Real.exp (freeHamiltonian β h u (Λ.image (fun x => t + x)) σ)
      ∂(refMeasure (Λ.image (fun x => t + x)) n) =
    ∫ τ : Λ → Spin n, Real.exp (freeHamiltonian β h u Λ τ) ∂(refMeasure Λ n) := by
  let e : Λ ≃ (Λ.image (fun x => t + x) : Finset (Site d)) :=
    Equiv.ofBijective
      (fun x => ⟨t + x.1, Finset.mem_image_of_mem (fun y => t + y) x.2⟩)
      ⟨fun x y hxy => Subtype.ext (add_left_cancel (congrArg Subtype.val hxy)),
       fun ⟨y, hy⟩ => by
         rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
         exact ⟨⟨x, hx⟩, rfl⟩⟩
  let em : ((Λ.image (fun x => t + x)) → Spin n) ≃ᵐ (Λ → Spin n) :=
    { toFun := fun σ x => σ (e x)
      invFun := fun τ y => τ (e.symm y)
      left_inv := fun σ => by funext y; simp
      right_inv := fun τ => by funext x; simp
      measurable_toFun := measurable_pi_iff.mpr fun x => measurable_pi_apply (e x)
      measurable_invFun := measurable_pi_iff.mpr fun y => measurable_pi_apply (e.symm y) }
  have hmap : (refMeasure (Λ.image (fun x => t + x)) n).map em = refMeasure Λ n := by
    symm
    unfold refMeasure
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply em.measurable (MeasurableSet.univ_pi hs)]
    have hpre : em ⁻¹' Set.univ.pi s = Set.univ.pi (fun y => s (e.symm y)) := by
      ext σ
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, em]
      constructor
      · intro h y; simpa using h (e.symm y)
      · intro h x; simpa using h (e x)
    rw [hpre, Measure.pi_pi]
    exact (Equiv.prod_comp e (fun y => uniformSpin n (s (e.symm y)))).symm.trans
      (Fintype.prod_congr _ _ fun x => by simp)
  have hH : ∀ σ : (Λ.image (fun x => t + x)) → Spin n,
      freeHamiltonian β h u (Λ.image (fun x => t + x)) σ =
        freeHamiltonian β h u Λ (em σ) := by
    intro σ
    unfold freeHamiltonian
    congr 1
    · congr 1
      rw [internalEdges_translate, Finset.sum_image]
      · refine Finset.sum_congr rfl fun edge hedge => ?_
        induction edge using Sym2.ind with
        | _ x y =>
          have hx : x ∈ Λ := (Finset.mem_filter.mp hedge).2 x (Sym2.mem_mk_left _ _)
          have hy : y ∈ Λ := (Finset.mem_filter.mp hedge).2 y (Sym2.mem_mk_right _ _)
          have htx : t + x ∈ Λ.image (fun z => t + z) := Finset.mem_image_of_mem _ hx
          have hty : t + y ∈ Λ.image (fun z => t + z) := Finset.mem_image_of_mem _ hy
          change Sym2.lift ⟨freeEdgeDot (Λ.image (fun z => t + z)) σ, _⟩ s(t + x, t + y) =
            Sym2.lift ⟨freeEdgeDot Λ (em σ), _⟩ s(x, y)
          simp only [Sym2.lift_mk, freeEdgeDot, hx, hy, htx, hty, ↓reduceDIte]
          rfl
      · intro e₁ _ e₂ _ heq
        exact Sym2.map.injective (add_right_injective t) heq
    · congr 1
      exact (Equiv.sum_comp e (fun y => spinDot u (σ y))).symm
  simp_rw [hH]
  rw [← integral_map (f := fun τ : Λ → Spin n => Real.exp (freeHamiltonian β h u Λ τ))
    em.measurable.aemeasurable
    (Real.continuous_exp.comp (continuous_freeHamiltonian β h u Λ)).aestronglyMeasurable, hmap]

/-- Free-boundary log-partition function per site converges to `pressure d n β h u`. -/
theorem pressure_tendsto (d n : ℕ) [NeZero d] [NeZero n] (β h : ℝ) (hβ : 0 ≤ β) (u : Spin n) :
    Tendsto
      (fun L : ℕ => ((box (d := d) L).card : ℝ)⁻¹ * Real.log (freePartition d n β h u L))
      atTop (nhds (pressure d n β h u)) := by
  set p : ℕ → ℝ := fun L =>
    ((box (d := d) L).card : ℝ)⁻¹ * Real.log (freePartition d n β h u L)
  set Bnd : ℝ := 2 * (d : ℝ) * |β| + |h|
  have hp_bdd_above : IsBoundedUnder (· ≤ ·) atTop p :=
    ⟨Bnd, eventually_map.mpr (Eventually.of_forall fun L => (abs_le.mp (abs_pressureSeq_le d n β h u L)).2)⟩
  have hp_bdd_below : IsBoundedUnder (· ≥ ·) atTop p :=
    ⟨-Bnd, eventually_map.mpr (Eventually.of_forall fun L => (abs_le.mp (abs_pressureSeq_le d n β h u L)).1)⟩
  have hcobdd_above : IsCoboundedUnder (· ≤ ·) atTop p :=
    hp_bdd_below.isCoboundedUnder_le
  have hcobdd_below : IsCoboundedUnder (· ≥ ·) atTop p :=
    hp_bdd_above.isCoboundedUnder_ge
  -- For every fixed `L`, `liminf p ≥ p L - 2 * d * β / (2 * L + 1)`
  have hliminf_ge : ∀ L : ℕ, p L - (2 * (d : ℝ) * β) / (2 * (L : ℝ) + 1) ≤ liminf p atTop := by
    intro L
    set M : ℕ := 2 * L + 1
    have hMpos : 0 < M := by omega
    have hMposR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
    -- Tiling bound for every `N ≥ L`
    have htiling : ∀ N : ℕ, L ≤ N →
        let q : ℕ := (2 * N + 1) / M
        let α : ℝ := ((q * M : ℕ) : ℝ) ^ d / ((2 * N + 1 : ℕ) : ℝ) ^ d
        α * p L - (2 * (d : ℝ) * β) / (M : ℝ) - (2 * (d : ℝ) * β + |h|) * (1 - α) ≤ p N := by
      intro N hLN
      set q : ℕ := (2 * N + 1) / M
      have hq_pos : 0 < q := Nat.div_pos (by omega) hMpos
      have hqM_le : q * M ≤ 2 * N + 1 := Nat.div_mul_le_self (2 * N + 1) M
      let origin : (Fin d → Fin q) → Site d := fun a i =>
        -(N : ℤ) + (L : ℤ) + (a i : ℤ) * (M : ℤ)
      let tile : (Fin d → Fin q) → Finset (Site d) := fun a =>
        (box (d := d) L).image (fun y => origin a + y)
      have htile_mem : ∀ (a : Fin d → Fin q) (x : Site d),
          x ∈ tile a ↔ ∀ i : Fin d,
            -(N : ℤ) + (a i : ℤ) * (M : ℤ) ≤ x i ∧
            x i ≤ -(N : ℤ) + (a i : ℤ) * (M : ℤ) + 2 * (L : ℤ) := by
        intro a x
        simp only [tile, Finset.mem_image, mem_box_iff]
        constructor
        · rintro ⟨y, hy, rfl⟩ i
          have hyi := hy i
          simp only [Pi.add_apply, origin]
          omega
        · intro hx
          refine ⟨fun i => x i - origin a i, fun i => ?_, by ext i; simp⟩
          have hxi := hx i
          simp only [origin]
          omega
      have htile_sub : ∀ a : Fin d → Fin q, tile a ⊆ box (d := d) N := by
        intro a x hx
        rw [htile_mem] at hx
        refine mem_box_iff.mpr fun i => ?_
        have hxi := hx i
        have hai : (a i : ℕ) + 1 ≤ q := a i |>.isLt
        have h1 : ((a i : ℕ) + 1) * M ≤ 2 * N + 1 :=
          (Nat.mul_le_mul_right M hai).trans hqM_le
        have h2 : (a i : ℤ) * (M : ℤ) + (M : ℤ) ≤ 2 * (N : ℤ) + 1 := by
          have : (((a i : ℕ) + 1) * M : ℤ) ≤ (2 * N + 1 : ℤ) := by exact_mod_cast h1
          linarith
        have hM_eq : (M : ℤ) = 2 * (L : ℤ) + 1 := by omega
        constructor
        · have : (0 : ℤ) ≤ (a i : ℤ) * (M : ℤ) := by positivity
          linarith
        · linarith
      have htile_disj : ((Finset.univ : Finset (Fin d → Fin q)) : Set (Fin d → Fin q)).PairwiseDisjoint tile := by
        intro a _ b _ hab
        change Disjoint (tile a) (tile b)
        rw [Finset.disjoint_left]
        intro x hxa hxb
        apply hab
        ext i
        have ha1 := (htile_mem a x).mp hxa i
        have hb1 := (htile_mem b x).mp hxb i
        have hM_eq : (M : ℤ) = 2 * (L : ℤ) + 1 := by omega
        have hdiff : ((a i : ℤ) - (b i : ℤ)) * (M : ℤ) < (M : ℤ) ∧
            ((b i : ℤ) - (a i : ℤ)) * (M : ℤ) < (M : ℤ) := by
          constructor <;> nlinarith
        have hlt1 : (a i : ℤ) < (b i : ℤ) + 1 := by nlinarith
        have hlt2 : (b i : ℤ) < (a i : ℤ) + 1 := by nlinarith
        omega
      let U : Finset (Site d) := Finset.univ.biUnion tile
      let R : Finset (Site d) := box (d := d) N \ U
      have hU_sub : U ⊆ box (d := d) N :=
        Finset.biUnion_subset.mpr fun a _ => htile_sub a
      have hU_card : U.card = q ^ d * (box (d := d) L).card := by
        rw [Finset.card_biUnion (fun a ha b hb hab => htile_disj ha hb hab)]
        have hcard_a : ∀ a : Fin d → Fin q, (tile a).card = (box (d := d) L).card := fun a =>
          Finset.card_image_of_injective _ (add_right_injective (origin a))
        simp_rw [hcard_a]
        simp [Finset.sum_const, Fintype.card_fin]
      have hR_card : R.card = (box (d := d) N).card - q ^ d * (box (d := d) L).card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hU_sub, hU_card]
      -- Edge partition: internal edges of tiles are pairwise disjoint subsets of internal edges of `box N`
      let E_tiles : Finset (Sym2 (Site d)) := Finset.univ.biUnion (fun a => internalEdges (tile a))
      have hE_sub : E_tiles ⊆ internalEdges (box (d := d) N) := by
        refine Finset.biUnion_subset.mpr fun a _ e he => ?_
        rcases Finset.mem_filter.mp he with ⟨htouch, hall⟩
        refine Finset.mem_filter.mpr ⟨?_, fun v hv => htile_sub a (hall v hv)⟩
        rcases Finset.mem_biUnion.mp htouch with ⟨x, hx, hye⟩
        exact Finset.mem_biUnion.mpr ⟨x, htile_sub a hx, hye⟩
      have hE_disj : ((Finset.univ : Finset (Fin d → Fin q)) : Set (Fin d → Fin q)).PairwiseDisjoint
          (fun a => internalEdges (tile a)) := by
        intro a _ b _ hab
        change Disjoint (internalEdges (tile a)) (internalEdges (tile b))
        rw [Finset.disjoint_left]
        intro e hea heb
        rcases Finset.mem_filter.mp hea with ⟨htouch, halla⟩
        rcases Finset.mem_filter.mp heb with ⟨_, hallb⟩
        rcases Finset.mem_biUnion.mp htouch with ⟨x, hx, hye⟩
        rcases Finset.mem_image.mp hye with ⟨y, _, rfl⟩
        have hxb : x ∈ tile b := hallb x (Sym2.mem_mk_left _ _)
        exact Finset.disjoint_left.mp
          (htile_disj (Finset.mem_coe.mpr (Finset.mem_univ a))
            (Finset.mem_coe.mpr (Finset.mem_univ b)) hab) hx hxb
      -- Complement edges are covered by boundary edges of tiles plus touching edges of R
      have hE_rem_sub : internalEdges (box (d := d) N) \ E_tiles ⊆
          (Finset.univ.biUnion (fun a => boundaryEdges (tile a))) ∪ touchingEdges R := by
        intro e he
        rcases Finset.mem_sdiff.mp he with ⟨heN, heNot⟩
        rcases Finset.mem_filter.mp heN with ⟨htouchN, hallN⟩
        rcases Finset.mem_biUnion.mp htouchN with ⟨x, hxN, hye⟩
        rcases Finset.mem_image.mp hye with ⟨y, hy, rfl⟩
        by_cases hxU : x ∈ U
        · rcases Finset.mem_biUnion.mp hxU with ⟨a, _, hxa⟩
          refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, ?_⟩)
          refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨x, hxa, Finset.mem_image_of_mem _ hy⟩, ?_⟩
          intro halla
          apply heNot
          refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, ?_⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨x, hxa, Finset.mem_image_of_mem _ hy⟩, halla⟩
        · refine Finset.mem_union_right _ ?_
          exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hxN, hxU⟩, Finset.mem_image_of_mem _ hy⟩
      have hE_rem_card : (internalEdges (box (d := d) N) \ E_tiles).card ≤
          q ^ d * (2 * d * M ^ (d - 1)) + 2 * d * R.card := by
        calc (internalEdges (box (d := d) N) \ E_tiles).card
            ≤ ((Finset.univ.biUnion (fun a => boundaryEdges (tile a))) ∪ touchingEdges R).card :=
              Finset.card_le_card hE_rem_sub
          _ ≤ (Finset.univ.biUnion (fun a => boundaryEdges (tile a))).card + (touchingEdges R).card :=
              Finset.card_union_le _ _
          _ ≤ (∑ a : Fin d → Fin q, (boundaryEdges (tile a)).card) + 2 * d * R.card :=
              add_le_add Finset.card_biUnion_le (touchingEdges_card_le R)
          _ ≤ (∑ _a : Fin d → Fin q, (2 * d * M ^ (d - 1))) + 2 * d * R.card := by
              refine add_le_add (Finset.sum_le_sum fun a _ => ?_) le_rfl
              rw [boundaryEdges_translate, Finset.card_image_of_injective _
                (Sym2.map.injective (add_right_injective (origin a)))]
              exact boundaryEdges_box_card_le d L
          _ = q ^ d * (2 * d * M ^ (d - 1)) + 2 * d * R.card := by
              simp [Finset.sum_const, Fintype.card_fin]
      -- Compare Hamiltonians pointwise on `box N → Spin n`
      set C_err : ℝ :=
        β * ((q ^ d * (2 * d * M ^ (d - 1)) + 2 * d * R.card : ℕ) : ℝ) + |h| * (R.card : ℝ)
      have hH_lower : ∀ σ : box (d := d) N → Spin n,
          (∑ a : Fin d → Fin q, freeHamiltonian β h u (tile a) (fun x => σ ⟨x.1, htile_sub a x.2⟩)) -
            C_err ≤ freeHamiltonian β h u (box (d := d) N) σ := by
        intro σ
        -- Split internal edges of `box N` into `E_tiles` and `internalEdges (box N) \ E_tiles`
        have hEdgeSplit :
            (∑ e ∈ internalEdges (box (d := d) N),
              Sym2.lift ⟨freeEdgeDot (box (d := d) N) σ, freeEdgeDot_symm _ σ⟩ e) =
            (∑ a : Fin d → Fin q, ∑ e ∈ internalEdges (tile a),
              Sym2.lift ⟨freeEdgeDot (tile a) (fun x => σ ⟨x.1, htile_sub a x.2⟩),
                freeEdgeDot_symm _ _⟩ e) +
            (∑ e ∈ internalEdges (box (d := d) N) \ E_tiles,
              Sym2.lift ⟨freeEdgeDot (box (d := d) N) σ, freeEdgeDot_symm _ σ⟩ e) := by
          rw [← Finset.sum_sdiff hE_sub, add_comm]
          congr 1
          rw [Finset.sum_biUnion (fun a ha b hb hab => hE_disj ha hb hab)]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e he => ?_
          induction e using Sym2.ind with
          | _ x y =>
            have hx : x ∈ tile a := (Finset.mem_filter.mp he).2 x (Sym2.mem_mk_left _ _)
            have hy : y ∈ tile a := (Finset.mem_filter.mp he).2 y (Sym2.mem_mk_right _ _)
            have hxN : x ∈ box (d := d) N := htile_sub a hx
            have hyN : y ∈ box (d := d) N := htile_sub a hy
            simp [Sym2.lift_mk, freeEdgeDot, hx, hy, hxN, hyN]
        -- Split site sum over `box N` into `U` and `R`
        have hSiteSplit :
            (∑ x : box (d := d) N, spinDot u (σ x)) =
            (∑ a : Fin d → Fin q, ∑ x : tile a, spinDot u (σ ⟨x.1, htile_sub a x.2⟩)) +
            (∑ x ∈ R.attach, spinDot u (σ ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩)) := by
          have hspin_ne : Nonempty (Spin n) := by
            refine ⟨⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ (1 : ℝ), ?_⟩⟩
            rw [mem_sphere_zero_iff_norm, PiLp.norm_single, Real.norm_eq_abs, abs_one]
          obtain ⟨s₀⟩ := hspin_ne
          let σ_ext : Site d → Spin n := fun x => if hx : x ∈ box (d := d) N then σ ⟨x, hx⟩ else s₀
          have hL : (∑ x : box (d := d) N, spinDot u (σ x)) =
              ∑ x ∈ box (d := d) N, spinDot u (σ_ext x) := by
            rw [← Finset.sum_coe_sort (box (d := d) N) (fun x => spinDot u (σ_ext x))]
            refine Finset.sum_congr rfl fun x _ => by simp [σ_ext, x.2]
          have hU : (∑ a : Fin d → Fin q, ∑ x : tile a, spinDot u (σ ⟨x.1, htile_sub a x.2⟩)) =
              ∑ x ∈ U, spinDot u (σ_ext x) := by
            rw [Finset.sum_biUnion (fun a ha b hb hab => htile_disj ha hb hab)]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.sum_coe_sort (tile a) (fun x => spinDot u (σ_ext x))]
            refine Finset.sum_congr rfl fun x _ => by simp [σ_ext, htile_sub a x.2]
          have hR : (∑ x ∈ R.attach, spinDot u (σ ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩)) =
              ∑ x ∈ R, spinDot u (σ_ext x) := by
            rw [← Finset.sum_attach R (fun x => spinDot u (σ_ext x))]
            refine Finset.sum_congr rfl fun x _ => by
              simp [σ_ext, (Finset.mem_sdiff.mp x.2).1]
          rw [hL, hU, hR, ← Finset.sum_sdiff hU_sub, add_comm]
        have hDiffEq :
            freeHamiltonian β h u (box (d := d) N) σ -
              ∑ a : Fin d → Fin q, freeHamiltonian β h u (tile a) (fun x => σ ⟨x.1, htile_sub a x.2⟩) =
            β * (∑ e ∈ internalEdges (box (d := d) N) \ E_tiles,
              Sym2.lift ⟨freeEdgeDot (box (d := d) N) σ, freeEdgeDot_symm _ σ⟩ e) +
            h * (∑ x ∈ R.attach, spinDot u (σ ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩)) := by
          unfold freeHamiltonian
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hEdgeSplit, hSiteSplit]
          ring
        have hE_abs : |∑ e ∈ internalEdges (box (d := d) N) \ E_tiles,
            Sym2.lift ⟨freeEdgeDot (box (d := d) N) σ, freeEdgeDot_symm _ σ⟩ e| ≤
            ((q ^ d * (2 * d * M ^ (d - 1)) + 2 * d * R.card : ℕ) : ℝ) := by
          calc |∑ e ∈ internalEdges (box (d := d) N) \ E_tiles,
                  Sym2.lift ⟨freeEdgeDot (box (d := d) N) σ, freeEdgeDot_symm _ σ⟩ e|
              ≤ ∑ e ∈ internalEdges (box (d := d) N) \ E_tiles,
                  |Sym2.lift ⟨freeEdgeDot (box (d := d) N) σ, freeEdgeDot_symm _ σ⟩ e| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _e ∈ internalEdges (box (d := d) N) \ E_tiles, (1 : ℝ) := by
                refine Finset.sum_le_sum fun e _ => ?_
                induction e using Sym2.ind with
                | _ x y =>
                  simp only [Sym2.lift_mk, freeEdgeDot]
                  by_cases hx : x ∈ box (d := d) N
                  · by_cases hy : y ∈ box (d := d) N
                    · simp only [hx, hy, ↓reduceDIte]; exact abs_spinDot_le_one _ _
                    · simp [hx, hy]
                  · simp [hx]
            _ = ((internalEdges (box (d := d) N) \ E_tiles).card : ℝ) := by simp
            _ ≤ ((q ^ d * (2 * d * M ^ (d - 1)) + 2 * d * R.card : ℕ) : ℝ) := by
                exact_mod_cast hE_rem_card
        have hR_abs : |∑ x ∈ R.attach, spinDot u (σ ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩)| ≤
            (R.card : ℝ) := by
          calc |∑ x ∈ R.attach, spinDot u (σ ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩)|
              ≤ ∑ x ∈ R.attach, |spinDot u (σ ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _x ∈ R.attach, (1 : ℝ) := Finset.sum_le_sum fun x _ => abs_spinDot_le_one _ _
            _ = (R.card : ℝ) := by simp
        have hTot : |freeHamiltonian β h u (box (d := d) N) σ -
            ∑ a : Fin d → Fin q, freeHamiltonian β h u (tile a) (fun x => σ ⟨x.1, htile_sub a x.2⟩)| ≤
            C_err := by
          rw [hDiffEq]
          calc |β * _ + h * _|
              ≤ |β * _| + |h * _| := abs_add_le _ _
            _ = β * |_| + |h| * |_| := by rw [abs_mul, abs_mul, abs_of_nonneg hβ]
            _ ≤ C_err := add_le_add
                (mul_le_mul_of_nonneg_left hE_abs hβ)
                (mul_le_mul_of_nonneg_left hR_abs (abs_nonneg h))
        linarith [(abs_le.mp hTot).1]
      -- Integrate the exponential lower bound using `integral_prod_of_pairwiseDisjoint`
      have hfactor :
          ∫ σ : box (d := d) N → Spin n,
            Real.exp (∑ a : Fin d → Fin q,
              freeHamiltonian β h u (tile a) (fun x => σ ⟨x.1, htile_sub a x.2⟩))
            ∂(refMeasure (box (d := d) N) n) =
          (freePartition d n β h u L) ^ (q ^ d) := by
        have hexp_prod : ∀ σ : box (d := d) N → Spin n,
            Real.exp (∑ a : Fin d → Fin q,
              freeHamiltonian β h u (tile a) (fun x => σ ⟨x.1, htile_sub a x.2⟩)) =
            ∏ a ∈ (Finset.univ : Finset (Fin d → Fin q)).attach,
              Real.exp (freeHamiltonian β h u (tile a.1) (fun x => σ ⟨x.1, htile_sub a.1 x.2⟩)) := by
          intro σ
          rw [Real.exp_sum, ← Finset.prod_attach (Finset.univ : Finset (Fin d → Fin q))]
        simp_rw [hexp_prod]
        rw [integral_prod_of_pairwiseDisjoint Finset.univ (box (d := d) N) tile
          (fun a _ => htile_sub a) htile_disj
          (fun a τ => Real.exp (freeHamiltonian β h u (tile a) τ))
          (fun a _ => Real.continuous_exp.comp (continuous_freeHamiltonian β h u (tile a)))]
        have htr : ∀ a : Fin d → Fin q,
            (∫ τ : tile a → Spin n, Real.exp (freeHamiltonian β h u (tile a) τ)
              ∂(refMeasure (tile a) n)) = freePartition d n β h u L := fun a =>
          freePartition_translate β h u (origin a) (box (d := d) L)
        simp_rw [htr]
        simp [Finset.prod_const, Fintype.card_fin]
      have hint_lhs : Integrable (fun σ : box (d := d) N → Spin n =>
          Real.exp (-C_err) * Real.exp (∑ a : Fin d → Fin q,
            freeHamiltonian β h u (tile a) (fun x => σ ⟨x.1, htile_sub a x.2⟩)))
          (refMeasure (box (d := d) N) n) := by
        have hcont : Continuous (fun σ : box (d := d) N → Spin n =>
            Real.exp (-C_err) * Real.exp (∑ a : Fin d → Fin q,
              freeHamiltonian β h u (tile a) (fun x => σ ⟨x.1, htile_sub a x.2⟩))) :=
          continuous_const.mul (Real.continuous_exp.comp (continuous_finsetSum _ fun a _ =>
            (continuous_freeHamiltonian β h u (tile a)).comp
              (continuous_pi fun x => continuous_apply _)))
        exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint_rhs : Integrable (fun σ : box (d := d) N → Spin n =>
          Real.exp (freeHamiltonian β h u (box (d := d) N) σ))
          (refMeasure (box (d := d) N) n) :=
        (Real.continuous_exp.comp (continuous_freeHamiltonian β h u (box (d := d) N))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hZ_lower : Real.exp (-C_err) * (freePartition d n β h u L) ^ (q ^ d) ≤
          freePartition d n β h u N := by
        calc Real.exp (-C_err) * (freePartition d n β h u L) ^ (q ^ d)
            = ∫ σ : box (d := d) N → Spin n,
                Real.exp (-C_err) * Real.exp (∑ a : Fin d → Fin q,
                  freeHamiltonian β h u (tile a) (fun x => σ ⟨x.1, htile_sub a x.2⟩))
                ∂(refMeasure (box (d := d) N) n) := by
              rw [integral_const_mul, hfactor]
          _ ≤ freePartition d n β h u N := by
              refine integral_mono hint_lhs hint_rhs fun σ => ?_
              rw [← Real.exp_add]
              exact Real.exp_le_exp.mpr (by linarith [hH_lower σ])
      have hlog_lower : -C_err + (q ^ d : ℝ) * Real.log (freePartition d n β h u L) ≤
          Real.log (freePartition d n β h u N) := by
        have hpos_l : 0 < Real.exp (-C_err) * (freePartition d n β h u L) ^ (q ^ d) :=
          mul_pos (Real.exp_pos _) (pow_pos (freePartition_pos d n β h u L) _)
        have h1 := Real.log_le_log hpos_l hZ_lower
        rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos (freePartition_pos d n β h u L) _).ne',
          Real.log_exp, Real.log_pow] at h1
        simpa [Nat.cast_pow] using h1
      -- Divide by `(box N).card = (2 * N + 1) ^ d`
      have hBN_pos : (0 : ℝ) < ((box (d := d) N).card : ℝ) :=
        Nat.cast_pos.mpr (box_card_pos d N)
      have hBL_pos : (0 : ℝ) < ((box (d := d) L).card : ℝ) :=
        Nat.cast_pos.mpr (box_card_pos d L)
      have hα_eq : ((q * M : ℕ) : ℝ) ^ d / ((2 * N + 1 : ℕ) : ℝ) ^ d =
          ((q ^ d : ℝ) * ((box (d := d) L).card : ℝ)) / ((box (d := d) N).card : ℝ) := by
        rw [box_card, box_card, Nat.cast_mul, mul_pow]
        simp [M]
      have hR_div : (R.card : ℝ) / ((box (d := d) N).card : ℝ) =
          1 - ((q * M : ℕ) : ℝ) ^ d / ((2 * N + 1 : ℕ) : ℝ) ^ d := by
        have hle : q ^ d * (box (d := d) L).card ≤ (box (d := d) N).card := by
          rw [← hU_card]; exact Finset.card_le_card hU_sub
        rw [hR_card, Nat.cast_sub hle, sub_div, div_self hBN_pos.ne', hα_eq]
        push_cast
        rfl
      have hbd_div : ((q ^ d * (2 * d * M ^ (d - 1)) : ℕ) : ℝ) / ((box (d := d) N).card : ℝ) ≤
          (2 * (d : ℝ)) / (M : ℝ) := by
        have hd : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
        have hqM_pow : q ^ d * M ^ d ≤ (box (d := d) N).card := by
          rw [box_card, ← mul_pow]
          exact Nat.pow_le_pow_left hqM_le d
        have hMpow : M * M ^ (d - 1) = M ^ d := by
          rw [← pow_succ', Nat.sub_add_cancel hd]
        rw [div_le_div_iff₀ hBN_pos hMposR]
        have h1 : q ^ d * (2 * d * M ^ (d - 1)) * M = 2 * d * (q ^ d * M ^ d) := by
          calc q ^ d * (2 * d * M ^ (d - 1)) * M
              = 2 * d * (q ^ d * (M * M ^ (d - 1))) := by ring
            _ = 2 * d * (q ^ d * M ^ d) := by rw [hMpow]
        have h2 : (2 * d * (q ^ d * M ^ d) : ℝ) ≤ 2 * (d : ℝ) * ((box (d := d) N).card : ℝ) := by
          exact_mod_cast Nat.mul_le_mul_left (2 * d) hqM_pow
        have h1r : ((q ^ d * (2 * d * M ^ (d - 1)) : ℕ) : ℝ) * (M : ℝ) =
            (2 * d * (q ^ d * M ^ d) : ℝ) := by
          exact_mod_cast h1
        linarith
      have hCerr_div : C_err / ((box (d := d) N).card : ℝ) ≤
          (2 * (d : ℝ) * β) / (M : ℝ) +
          (2 * (d : ℝ) * β + |h|) * (1 - ((q * M : ℕ) : ℝ) ^ d / ((2 * N + 1 : ℕ) : ℝ) ^ d) := by
        dsimp only [C_err]
        rw [Nat.cast_add, mul_add, add_div, add_div]
        have h1 : β * ((q ^ d * (2 * d * M ^ (d - 1)) : ℕ) : ℝ) / ((box (d := d) N).card : ℝ) ≤
            (2 * (d : ℝ) * β) / (M : ℝ) := by
          rw [mul_div_assoc]
          calc β * (((q ^ d * (2 * d * M ^ (d - 1)) : ℕ) : ℝ) / ((box (d := d) N).card : ℝ))
              ≤ β * ((2 * (d : ℝ)) / (M : ℝ)) := mul_le_mul_of_nonneg_left hbd_div hβ
            _ = (2 * (d : ℝ) * β) / (M : ℝ) := by ring
        have h2 : β * ((2 * d * R.card : ℕ) : ℝ) / ((box (d := d) N).card : ℝ) =
            2 * (d : ℝ) * β * (1 - ((q * M : ℕ) : ℝ) ^ d / ((2 * N + 1 : ℕ) : ℝ) ^ d) := by
          rw [← hR_div]
          push_cast
          ring
        have h3 : |h| * (R.card : ℝ) / ((box (d := d) N).card : ℝ) =
            |h| * (1 - ((q * M : ℕ) : ℝ) ^ d / ((2 * N + 1 : ℕ) : ℝ) ^ d) := by
          rw [mul_div_assoc, hR_div]
        rw [h2, h3]
        linarith
      have hstep : (((q * M : ℕ) : ℝ) ^ d / ((2 * N + 1 : ℕ) : ℝ) ^ d) * p L -
          C_err / ((box (d := d) N).card : ℝ) ≤ p N := by
        dsimp only [p]
        rw [hα_eq]
        have hdiv := div_le_div_of_nonneg_right hlog_lower hBN_pos.le
        rw [add_div, neg_div] at hdiv
        have hrew : ((q ^ d : ℝ) * ((box (d := d) L).card : ℝ)) / ((box (d := d) N).card : ℝ) *
            (((box (d := d) L).card : ℝ)⁻¹ * Real.log (freePartition d n β h u L)) =
            ((q ^ d : ℝ) * Real.log (freePartition d n β h u L)) / ((box (d := d) N).card : ℝ) := by
          field_simp [hBL_pos.ne', hBN_pos.ne']
        rw [hrew, inv_mul_eq_div]
        linarith
      dsimp only
      linarith
    -- Show `α N → 1` as `N → ∞`
    let α : ℕ → ℝ := fun N =>
      ((((2 * N + 1) / M * M : ℕ) : ℝ) ^ d) / (((2 * N + 1 : ℕ) : ℝ) ^ d)
    have hα_tendsto : Tendsto α atTop (nhds 1) := by
      have hratio : Tendsto (fun N : ℕ => (((2 * N + 1) / M * M : ℕ) : ℝ) / ((2 * N + 1 : ℕ) : ℝ))
          atTop (nhds 1) := by
        have hlow : ∀ N : ℕ, 1 - (M : ℝ) / (2 * (N : ℝ) + 1) ≤
            (((2 * N + 1) / M * M : ℕ) : ℝ) / ((2 * N + 1 : ℕ) : ℝ) := by
          intro N
          have hpos : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
          have hmod : (2 * N + 1) % M < M := Nat.mod_lt _ hMpos
          have hdiv_add : (2 * N + 1) / M * M + (2 * N + 1) % M = 2 * N + 1 := by
            rw [mul_comm]; exact Nat.div_add_mod (2 * N + 1) M
          have hle : (2 * (N : ℝ) + 1) - (M : ℝ) ≤ (((2 * N + 1) / M * M : ℕ) : ℝ) := by
            have h1 : (((2 * N + 1) / M * M : ℕ) : ℝ) + (((2 * N + 1) % M : ℕ) : ℝ) =
                2 * (N : ℝ) + 1 := by exact_mod_cast hdiv_add
            have h2 : (((2 * N + 1) % M : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hmod.le
            linarith
          have hcast : ((2 * N + 1 : ℕ) : ℝ) = 2 * (N : ℝ) + 1 := by push_cast; ring
          rw [hcast, le_div_iff₀ hpos, sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
          exact hle
        have hhi : ∀ N : ℕ, (((2 * N + 1) / M * M : ℕ) : ℝ) / ((2 * N + 1 : ℕ) : ℝ) ≤ 1 := by
          intro N
          have hpos : (0 : ℝ) < ((2 * N + 1 : ℕ) : ℝ) := by positivity
          rw [div_le_one hpos]
          exact_mod_cast Nat.div_mul_le_self (2 * N + 1) M
        have ht_low : Tendsto (fun N : ℕ => 1 - (M : ℝ) / (2 * (N : ℝ) + 1)) atTop (nhds 1) := by
          have ht0 : Tendsto (fun N : ℕ => (M : ℝ) / (2 * (N : ℝ) + 1)) atTop (nhds 0) := by
            refine tendsto_const_nhds.div_atTop ?_
            exact (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds
          simpa using tendsto_const_nhds.sub ht0
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht_low tendsto_const_nhds hlow hhi
      have hpow : Tendsto (fun N : ℕ =>
          ((((2 * N + 1) / M * M : ℕ) : ℝ) / ((2 * N + 1 : ℕ) : ℝ)) ^ d) atTop (nhds (1 ^ d)) :=
        hratio.pow d
      simpa [α, div_pow, one_pow] using hpow
    have hlow_tendsto : Tendsto (fun N : ℕ =>
        α N * p L - (2 * (d : ℝ) * β) / (M : ℝ) - (2 * (d : ℝ) * β + |h|) * (1 - α N))
        atTop (nhds (p L - (2 * (d : ℝ) * β) / (2 * (L : ℝ) + 1))) := by
      have h1 := ((hα_tendsto.mul_const (p L)).sub
        (tendsto_const_nhds (x := (2 * (d : ℝ) * β) / (M : ℝ)))).sub
        ((tendsto_const_nhds (x := 2 * (d : ℝ) * β + |h|)).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).sub hα_tendsto))
      have hMeq : (M : ℝ) = 2 * (L : ℝ) + 1 := by simp [M]
      simpa [hMeq] using h1
    have hle_liminf : liminf (fun N : ℕ =>
        α N * p L - (2 * (d : ℝ) * β) / (M : ℝ) - (2 * (d : ℝ) * β + |h|) * (1 - α N)) atTop ≤
        liminf p atTop := by
      refine liminf_le_liminf ?_ ?_ hcobdd_below
      · filter_upwards [Filter.eventually_ge_atTop L] with N hLN
        exact htiling N hLN
      · exact hlow_tendsto.isBoundedUnder_ge
    rwa [hlow_tendsto.liminf_eq] at hle_liminf
  -- Take `limsup` over `L` to obtain `limsup p ≤ liminf p`
  have hlimsup_le : limsup p atTop ≤ liminf p atTop := by
    have ht_err : Tendsto (fun L : ℕ => (2 * (d : ℝ) * β) / (2 * (L : ℝ) + 1)) atTop (nhds 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      exact (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds
    have hsub_bdd_above : IsBoundedUnder (· ≤ ·) atTop
        (fun L : ℕ => p L - (2 * (d : ℝ) * β) / (2 * (L : ℝ) + 1)) := by
      refine ⟨Bnd, eventually_map.mpr (Eventually.of_forall fun L => ?_)⟩
      have hpL := (abs_le.mp (abs_pressureSeq_le d n β h u L)).2
      have herr : 0 ≤ (2 * (d : ℝ) * β) / (2 * (L : ℝ) + 1) := by positivity
      linarith
    have hsub_bdd_below : IsBoundedUnder (· ≥ ·) atTop
        (fun L : ℕ => p L - (2 * (d : ℝ) * β) / (2 * (L : ℝ) + 1)) := by
      refine ⟨-Bnd - 2 * (d : ℝ) * β, eventually_map.mpr (Eventually.of_forall fun L => ?_)⟩
      have hpL := (abs_le.mp (abs_pressureSeq_le d n β h u L)).1
      have herr : (2 * (d : ℝ) * β) / (2 * (L : ℝ) + 1) ≤ 2 * (d : ℝ) * β :=
        div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) L])
      linarith
    have hsub_le : limsup (fun L : ℕ => p L - (2 * (d : ℝ) * β) / (2 * (L : ℝ) + 1)) atTop ≤
        liminf p atTop :=
      limsup_le_of_le hsub_bdd_below.isCoboundedUnder_le (Eventually.of_forall hliminf_ge)
    -- Show `limsup p ≤ limsup (p - err) + limsup err = limsup (p - err)`
    have hadd_le : limsup p atTop ≤
        limsup (fun L : ℕ => p L - (2 * (d : ℝ) * β) / (2 * (L : ℝ) + 1)) atTop +
        limsup (fun L : ℕ => (2 * (d : ℝ) * β) / (2 * (L : ℝ) + 1)) atTop := by
      have hp_eq : p = fun L =>
          (p L - (2 * (d : ℝ) * β) / (2 * (L : ℝ) + 1)) +
          (2 * (d : ℝ) * β) / (2 * (L : ℝ) + 1) := by
        funext L; ring
      conv_lhs => rw [hp_eq]
      exact limsup_add_le hsub_bdd_below hsub_bdd_above
        ht_err.isBoundedUnder_ge.isCoboundedUnder_le ht_err.isBoundedUnder_le
    rw [ht_err.limsup_eq, add_zero] at hadd_le
    exact hadd_le.trans hsub_le
  have hlim_eq : liminf p atTop = limsup p atTop :=
    le_antisymm (liminf_le_limsup hp_bdd_above hp_bdd_below) hlimsup_le
  unfold pressure
  exact tendsto_of_le_liminf_of_limsup_le (by rw [hlim_eq]) le_rfl hp_bdd_above hp_bdd_below

end FreePartitionAndConvergence

section ConvexEvenUSC

/-- For fixed `β ≥ 0`, the pressure `h ↦ pressure d n β h u` is convex and even on `ℝ`. -/
theorem pressure_convex_even (d n : ℕ) [NeZero d] [NeZero n] (β : ℝ) (hβ : 0 ≤ β) (u : Spin n) :
    ConvexOn ℝ Set.univ (fun h => pressure d n β h u) ∧
    ∀ h : ℝ, pressure d n β (-h) u = pressure d n β h u := by
  constructor
  · refine ⟨convex_univ, fun h₁ _ h₂ _ a b ha hb hab => ?_⟩
    have ht1 := pressure_tendsto d n β h₁ hβ u
    have ht2 := pressure_tendsto d n β h₂ hβ u
    have ht12 := pressure_tendsto d n β (a * h₁ + b * h₂) hβ u
    have hstep : ∀ L : ℕ,
        ((box (d := d) L).card : ℝ)⁻¹ * Real.log (freePartition d n β (a * h₁ + b * h₂) u L) ≤
        a * (((box (d := d) L).card : ℝ)⁻¹ * Real.log (freePartition d n β h₁ u L)) +
        b * (((box (d := d) L).card : ℝ)⁻¹ * Real.log (freePartition d n β h₂ u L)) := by
      intro L
      set B := box (d := d) L
      set Z₁ := freePartition d n β h₁ u L
      set Z₂ := freePartition d n β h₂ u L
      set Z₁₂ := freePartition d n β (a * h₁ + b * h₂) u L
      have hZ1 : 0 < Z₁ := freePartition_pos d n β h₁ u L
      have hZ2 : 0 < Z₂ := freePartition_pos d n β h₂ u L
      have hZ12 : 0 < Z₁₂ := freePartition_pos d n β (a * h₁ + b * h₂) u L
      have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (box_card_pos d L)
      have hpt : ∀ σ : B → Spin n,
          Real.exp (freeHamiltonian β (a * h₁ + b * h₂) u B σ) / (Z₁ ^ a * Z₂ ^ b) ≤
          a * (Real.exp (freeHamiltonian β h₁ u B σ) / Z₁) +
          b * (Real.exp (freeHamiltonian β h₂ u B σ) / Z₂) := by
        intro σ
        have hH_comb : freeHamiltonian β (a * h₁ + b * h₂) u B σ =
            a * freeHamiltonian β h₁ u B σ + b * freeHamiltonian β h₂ u B σ := by
          unfold freeHamiltonian
          have hab' : a + b = 1 := hab
          calc β * ∑ e ∈ internalEdges B,
                  Sym2.lift ⟨freeEdgeDot B σ, freeEdgeDot_symm B σ⟩ e +
                (a * h₁ + b * h₂) * ∑ x : B, spinDot u (σ x)
              = (a + b) * (β * ∑ e ∈ internalEdges B,
                  Sym2.lift ⟨freeEdgeDot B σ, freeEdgeDot_symm B σ⟩ e) +
                (a * h₁ + b * h₂) * ∑ x : B, spinDot u (σ x) := by rw [hab', one_mul]
            _ = _ := by ring
        have hX : 0 ≤ Real.exp (freeHamiltonian β h₁ u B σ) / Z₁ :=
          div_nonneg (Real.exp_pos _).le hZ1.le
        have hY : 0 ≤ Real.exp (freeHamiltonian β h₂ u B σ) / Z₂ :=
          div_nonneg (Real.exp_pos _).le hZ2.le
        have hgm := Real.geom_mean_le_arith_mean2_weighted ha hb hX hY hab
        have hlhs : (Real.exp (freeHamiltonian β h₁ u B σ) / Z₁) ^ a *
            (Real.exp (freeHamiltonian β h₂ u B σ) / Z₂) ^ b =
            Real.exp (freeHamiltonian β (a * h₁ + b * h₂) u B σ) / (Z₁ ^ a * Z₂ ^ b) := by
          rw [Real.div_rpow (Real.exp_pos _).le hZ1.le, Real.div_rpow (Real.exp_pos _).le hZ2.le,
            ← Real.exp_mul, ← Real.exp_mul, div_mul_div_comm, ← Real.exp_add, hH_comb]
          ring_nf
        rwa [hlhs] at hgm
      have hintL : Integrable (fun σ : B → Spin n =>
          Real.exp (freeHamiltonian β (a * h₁ + b * h₂) u B σ) / (Z₁ ^ a * Z₂ ^ b))
          (refMeasure B n) :=
        ((Real.continuous_exp.comp (continuous_freeHamiltonian β _ u B)).div_const _).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hintR1 : Integrable (fun σ : B → Spin n =>
          Real.exp (freeHamiltonian β h₁ u B σ) / Z₁) (refMeasure B n) :=
        ((Real.continuous_exp.comp (continuous_freeHamiltonian β _ u B)).div_const _).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hintR2 : Integrable (fun σ : B → Spin n =>
          Real.exp (freeHamiltonian β h₂ u B σ) / Z₂) (refMeasure B n) :=
        ((Real.continuous_exp.comp (continuous_freeHamiltonian β _ u B)).div_const _).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint_le : Z₁₂ / (Z₁ ^ a * Z₂ ^ b) ≤ 1 := by
        have hintR : Integrable (fun σ : B → Spin n =>
            a * (Real.exp (freeHamiltonian β h₁ u B σ) / Z₁) +
            b * (Real.exp (freeHamiltonian β h₂ u B σ) / Z₂)) (refMeasure B n) :=
          (hintR1.const_mul a).add (hintR2.const_mul b)
        have h := integral_mono hintL hintR hpt
        rw [integral_div, integral_add (hintR1.const_mul a) (hintR2.const_mul b),
          integral_const_mul, integral_const_mul, integral_div, integral_div] at h
        have h1 : freePartition d n β h₁ u L / Z₁ = 1 := div_self hZ1.ne'
        have h2 : freePartition d n β h₂ u L / Z₂ = 1 := div_self hZ2.ne'
        change Z₁₂ / (Z₁ ^ a * Z₂ ^ b) ≤ a * (freePartition d n β h₁ u L / Z₁) +
          b * (freePartition d n β h₂ u L / Z₂) at h
        rw [h1, h2, mul_one, mul_one, hab] at h
        exact h
      have hZ_le : Z₁₂ ≤ Z₁ ^ a * Z₂ ^ b := by
        have hden : 0 < Z₁ ^ a * Z₂ ^ b := mul_pos (Real.rpow_pos_of_pos hZ1 a) (Real.rpow_pos_of_pos hZ2 b)
        rwa [div_le_one hden] at hint_le
      have hlog_le : Real.log Z₁₂ ≤ a * Real.log Z₁ + b * Real.log Z₂ := by
        have h := Real.log_le_log hZ12 hZ_le
        rw [Real.log_mul (Real.rpow_pos_of_pos hZ1 a).ne' (Real.rpow_pos_of_pos hZ2 b).ne',
          Real.log_rpow hZ1, Real.log_rpow hZ2] at h
        exact h
      have hmul := mul_le_mul_of_nonneg_left hlog_le (inv_pos.mpr hBpos).le
      linarith
    have ht_rhs : Tendsto (fun L : ℕ =>
        a * (((box (d := d) L).card : ℝ)⁻¹ * Real.log (freePartition d n β h₁ u L)) +
        b * (((box (d := d) L).card : ℝ)⁻¹ * Real.log (freePartition d n β h₂ u L)))
        atTop (nhds (a * pressure d n β h₁ u + b * pressure d n β h₂ u)) :=
      (ht1.const_mul a).add (ht2.const_mul b)
    exact le_of_tendsto_of_tendsto ht12 ht_rhs (Eventually.of_forall hstep)
  · intro h
    -- Antipodal reflection `-id ∈ O(n)` maps `freePartition β (-h)` to `freePartition β h`
    have hZ_eq : ∀ L : ℕ, freePartition d n β (-h) u L = freePartition d n β h u L := by
      intro L
      set B := box (d := d) L
      let R : Vec n ≃ₗᵢ[ℝ] Vec n :=
        { toLinearEquiv := LinearEquiv.neg ℝ
          norm_map' := norm_neg }
      let flip : (B → Spin n) → (B → Spin n) := fun σ x => rotateSpin R (σ x)
      have hmeas_flip : Measurable flip :=
        measurable_pi_iff.mpr fun x => (measurable_rotateSpin R).comp (measurable_pi_apply x)
      have hmap_flip : (refMeasure B n).map flip = refMeasure B n := by
        symm
        unfold refMeasure
        refine Measure.pi_eq fun s hs => ?_
        rw [Measure.map_apply hmeas_flip (MeasurableSet.univ_pi hs)]
        have hpre : flip ⁻¹' Set.univ.pi s = Set.univ.pi (fun x => rotateSpin R ⁻¹' s x) := by
          ext σ; simp [flip]
        rw [hpre, Measure.pi_pi]
        refine Fintype.prod_congr _ _ fun x => ?_
        rw [← Measure.map_apply (measurable_rotateSpin R) (hs x), uniformSpin_map_rotateSpin R]
      have hH_flip : ∀ σ : B → Spin n,
          freeHamiltonian β (-h) u B (flip σ) = freeHamiltonian β h u B σ := by
        intro σ
        unfold freeHamiltonian
        congr 1
        · congr 1
          refine Finset.sum_congr rfl fun e _ => ?_
          induction e using Sym2.ind with
          | _ x y =>
            simp only [Sym2.lift_mk, freeEdgeDot]
            by_cases hx : x ∈ B
            · by_cases hy : y ∈ B
              · simp only [hx, hy, ↓reduceDIte, flip]
                change inner ℝ (-(σ ⟨x, hx⟩ : Vec n)) (-(σ ⟨y, hy⟩ : Vec n)) =
                  inner ℝ (σ ⟨x, hx⟩ : Vec n) (σ ⟨y, hy⟩ : Vec n)
                exact inner_neg_neg _ _
              · simp [hx, hy]
            · simp [hx]
        · have hsum : ∑ x : B, spinDot u (flip σ x) = -∑ x : B, spinDot u (σ x) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun x _ => ?_
            change inner ℝ (u : Vec n) (-(σ x : Vec n)) = -inner ℝ (u : Vec n) (σ x : Vec n)
            exact inner_neg_right _ _
          rw [hsum]
          ring
      unfold freePartition
      conv_lhs => rw [← hmap_flip]
      rw [integral_map (f := fun σ : B → Spin n => Real.exp (freeHamiltonian β (-h) u B σ))
        hmeas_flip.aemeasurable
        (Real.continuous_exp.comp (continuous_freeHamiltonian β (-h) u B)).aestronglyMeasurable]
      exact integral_congr_ae (Eventually.of_forall fun σ => by dsimp only; rw [hH_flip σ])
    unfold pressure
    simp_rw [hZ_eq]

private lemma spontaneousMag_eq_sInf_slope (d n : ℕ) [NeZero d] [NeZero n]
    (β : ℝ) (hβ : 0 ≤ β) (u : Spin n) :
    spontaneousMag d n β u =
      sInf (slope (fun h => pressure d n β h u) 0 '' Set.Ioi (0 : ℝ)) := by
  have hconv : ConvexOn ℝ Set.univ (fun h => pressure d n β h u) :=
    (pressure_convex_even d n β hβ u).1
  have h0 : (0 : ℝ) ∈ interior (Set.univ : Set ℝ) := by simp
  have hderiv_Ioi : HasDerivWithinAt (fun h => pressure d n β h u)
      (sInf (slope (fun h => pressure d n β h u) 0 '' {y ∈ (Set.univ : Set ℝ) | (0 : ℝ) < y}))
      (Set.Ioi 0) 0 :=
    hconv.hasDerivWithinAt_sInf_slope_of_mem_interior h0
  have hset : {y ∈ (Set.univ : Set ℝ) | (0 : ℝ) < y} = Set.Ioi (0 : ℝ) := by
    ext y; simp
  rw [hset] at hderiv_Ioi
  have hderiv_Ici : HasDerivWithinAt (fun h => pressure d n β h u)
      (sInf (slope (fun h => pressure d n β h u) 0 '' Set.Ioi (0 : ℝ)))
      (Set.Ici 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have h1 : Set.Ici (0 : ℝ) \ {0} = Set.Ioi (0 : ℝ) := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_Ici, Set.mem_singleton_iff, Set.mem_Ioi]
      exact ⟨fun ⟨hle, hne⟩ => lt_of_le_of_ne hle (Ne.symm hne), fun hlt => ⟨hlt.le, ne_of_gt hlt⟩⟩
    have h2 : Set.Ioi (0 : ℝ) \ {0} = Set.Ioi (0 : ℝ) := by
      ext x; simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_singleton_iff, and_iff_left_iff_imp]
      intro hx; exact ne_of_gt hx
    rw [h1]
    have ht := hasDerivWithinAt_iff_tendsto_slope.mp hderiv_Ioi
    rwa [h2] at ht
  unfold spontaneousMag
  exact hderiv_Ici.derivWithin (uniqueDiffWithinAt_Ici 0)

private lemma spontaneousMag_le_slope (d n : ℕ) [NeZero d] [NeZero n]
    (β : ℝ) (hβ : 0 ≤ β) (u : Spin n) {h : ℝ} (hh : 0 < h) :
    spontaneousMag d n β u ≤ (pressure d n β h u - pressure d n β 0 u) / h := by
  rw [spontaneousMag_eq_sInf_slope d n β hβ u]
  have hconv : ConvexOn ℝ Set.univ (fun t => pressure d n β t u) :=
    (pressure_convex_even d n β hβ u).1
  have hbdd : BddBelow (slope (fun t => pressure d n β t u) 0 '' Set.Ioi (0 : ℝ)) := by
    have h0 : (0 : ℝ) ∈ interior (Set.univ : Set ℝ) := by simp
    have hb := bddBelow_slope_lt_of_mem_interior hconv h0
    have hset : {y ∈ (Set.univ : Set ℝ) | (0 : ℝ) < y} = Set.Ioi (0 : ℝ) := by ext y; simp
    rwa [hset] at hb
  have hle := csInf_le hbdd ⟨h, hh, rfl⟩
  simpa [slope, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul] using hle

/-- The spontaneous magnetization `m(β)` is nonnegative for every `β ≥ 0`. -/
theorem spontaneousMag_nonneg (d n : ℕ) [NeZero d] [NeZero n] (β : ℝ) (hβ : 0 ≤ β) (u : Spin n) :
    0 ≤ spontaneousMag d n β u := by
  rw [spontaneousMag_eq_sInf_slope d n β hβ u]
  have ⟨hconv, heven⟩ := pressure_convex_even d n β hβ u
  refine le_csInf ⟨slope (fun h => pressure d n β h u) 0 1, ⟨1, zero_lt_one, rfl⟩⟩ ?_
  rintro _ ⟨h, hh, rfl⟩
  have h0_le : pressure d n β 0 u ≤ pressure d n β h u := by
    have hc := hconv.2 (Set.mem_univ h) (Set.mem_univ (-h)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hcomb : (1 / 2 : ℝ) • h + (1 / 2 : ℝ) • (-h) = 0 := by ring
    dsimp only at hc
    rw [hcomb, heven h] at hc
    simp only [smul_eq_mul] at hc
    linarith
  simp only [slope, vsub_eq_sub, sub_zero, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr hh.le) (sub_nonneg.mpr h0_le)

private lemma abs_pressure_sub_le_beta (d n : ℕ) [NeZero d] [NeZero n]
    {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (h : ℝ) (u : Spin n) :
    |pressure d n β₁ h u - pressure d n β₂ h u| ≤ 2 * (d : ℝ) * |β₁ - β₂| := by
  have ht1 := pressure_tendsto d n β₁ h hβ₁ u
  have ht2 := pressure_tendsto d n β₂ h hβ₂ u
  have hstep : ∀ L : ℕ,
      |((box (d := d) L).card : ℝ)⁻¹ * Real.log (freePartition d n β₁ h u L) -
       ((box (d := d) L).card : ℝ)⁻¹ * Real.log (freePartition d n β₂ h u L)| ≤
      2 * (d : ℝ) * |β₁ - β₂| := by
    intro L
    set B := box (d := d) L
    set C : ℝ := 2 * (d : ℝ) * |β₁ - β₂| * (B.card : ℝ)
    have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (box_card_pos d L)
    have hdiff : ∀ σ : B → Spin n,
        |freeHamiltonian β₁ h u B σ - freeHamiltonian β₂ h u B σ| ≤ C := by
      intro σ
      have heq : freeHamiltonian β₁ h u B σ - freeHamiltonian β₂ h u B σ =
          (β₁ - β₂) * ∑ e ∈ internalEdges B,
            Sym2.lift ⟨freeEdgeDot B σ, freeEdgeDot_symm B σ⟩ e := by
        unfold freeHamiltonian; ring
      rw [heq, abs_mul]
      have hsum : |∑ e ∈ internalEdges B,
          Sym2.lift ⟨freeEdgeDot B σ, freeEdgeDot_symm B σ⟩ e| ≤ 2 * (d : ℝ) * (B.card : ℝ) := by
        calc |∑ e ∈ internalEdges B,
                Sym2.lift ⟨freeEdgeDot B σ, freeEdgeDot_symm B σ⟩ e|
            ≤ ∑ e ∈ internalEdges B,
                |Sym2.lift ⟨freeEdgeDot B σ, freeEdgeDot_symm B σ⟩ e| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _e ∈ internalEdges B, (1 : ℝ) := by
              refine Finset.sum_le_sum fun e _ => ?_
              induction e using Sym2.ind with
              | _ x y =>
                simp only [Sym2.lift_mk, freeEdgeDot]
                by_cases hx : x ∈ B
                · by_cases hy : y ∈ B
                  · simp only [hx, hy, ↓reduceDIte]; exact abs_spinDot_le_one _ _
                  · simp [hx, hy]
                · simp [hx]
          _ = ((internalEdges B).card : ℝ) := by simp
          _ ≤ 2 * (d : ℝ) * (B.card : ℝ) := by exact_mod_cast internalEdges_card_le B
      calc |β₁ - β₂| * |∑ e ∈ internalEdges B,
              Sym2.lift ⟨freeEdgeDot B σ, freeEdgeDot_symm B σ⟩ e|
          ≤ |β₁ - β₂| * (2 * (d : ℝ) * (B.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
        _ = C := by dsimp [C]; ring
    have hint1 : Integrable (fun σ : B → Spin n => Real.exp (freeHamiltonian β₁ h u B σ))
        (refMeasure B n) :=
      (Real.continuous_exp.comp (continuous_freeHamiltonian β₁ h u B)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun σ : B → Spin n => Real.exp (freeHamiltonian β₂ h u B σ))
        (refMeasure B n) :=
      (Real.continuous_exp.comp (continuous_freeHamiltonian β₂ h u B)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hhi : freePartition d n β₁ h u L ≤ Real.exp C * freePartition d n β₂ h u L := by
      unfold freePartition
      rw [← integral_const_mul]
      refine integral_mono hint1 (hint2.const_mul _) fun σ => ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hdiff σ)).2])
    have hlo : Real.exp (-C) * freePartition d n β₂ h u L ≤ freePartition d n β₁ h u L := by
      unfold freePartition
      rw [← integral_const_mul]
      refine integral_mono (hint2.const_mul _) hint1 fun σ => ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hdiff σ)).1])
    have hlog_hi : Real.log (freePartition d n β₁ h u L) - Real.log (freePartition d n β₂ h u L) ≤ C := by
      have h1 := Real.log_le_log (freePartition_pos d n β₁ h u L) hhi
      rw [Real.log_mul (Real.exp_pos _).ne' (freePartition_pos d n β₂ h u L).ne', Real.log_exp] at h1
      linarith
    have hlog_lo : -C ≤ Real.log (freePartition d n β₁ h u L) - Real.log (freePartition d n β₂ h u L) := by
      have h1 := Real.log_le_log (mul_pos (Real.exp_pos _) (freePartition_pos d n β₂ h u L)) hlo
      rw [Real.log_mul (Real.exp_pos _).ne' (freePartition_pos d n β₂ h u L).ne', Real.log_exp] at h1
      linarith
    have habs : |Real.log (freePartition d n β₁ h u L) - Real.log (freePartition d n β₂ h u L)| ≤ C :=
      abs_le.mpr ⟨hlog_lo, hlog_hi⟩
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hBpos)]
    calc (B.card : ℝ)⁻¹ * |Real.log (freePartition d n β₁ h u L) - Real.log (freePartition d n β₂ h u L)|
        ≤ (B.card : ℝ)⁻¹ * C := mul_le_mul_of_nonneg_left habs (inv_pos.mpr hBpos).le
      _ = 2 * (d : ℝ) * |β₁ - β₂| := by dsimp [C]; field_simp [hBpos.ne']
  exact le_of_tendsto ((ht1.sub ht2).abs) (Eventually.of_forall hstep)

/-- **Lemma 2.1 (Part 2 — Upper semicontinuity of `m(β)`)**:
`β ↦ spontaneousMag d n β u` is upper semicontinuous on `[0, ∞)`. -/
theorem lemma_2_1_spontaneousMag_usc (d n : ℕ) [NeZero d] [NeZero n] (u : Spin n) :
    UpperSemicontinuousOn (fun β => spontaneousMag d n β u) (Set.Ici 0) := by
  intro β₀ hβ₀ y hy
  -- Since `m(β₀) = sInf_{h > 0} (p(β₀, h) - p(β₀, 0)) / h < y`, pick `h > 0` with slope `< y`.
  dsimp only at hy
  rw [spontaneousMag_eq_sInf_slope d n β₀ hβ₀ u] at hy
  have hne : (slope (fun h => pressure d n β₀ h u) 0 '' Set.Ioi (0 : ℝ)).Nonempty :=
    ⟨slope (fun h => pressure d n β₀ h u) 0 1, 1, zero_lt_one, rfl⟩
  obtain ⟨_, ⟨h, hh, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne hy
  have hslope_lt : (pressure d n β₀ h u - pressure d n β₀ 0 u) / h < y := by
    simpa [slope, vsub_eq_sub, sub_zero, smul_eq_mul, div_eq_inv_mul] using hlt
  -- `g(β) = (p(β, h) - p(β, 0)) / h` is continuous on `Set.Ici 0`
  have hcont_p : ∀ t : ℝ, ContinuousOn (fun β => pressure d n β t u) (Set.Ici 0) := by
    intro t
    refine Metric.continuousOn_iff.mpr fun β₁ hβ₁ ε hε => ?_
    refine ⟨ε / (2 * (d : ℝ) + 1), by positivity, fun β₂ hβ₂ hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    calc |pressure d n β₂ t u - pressure d n β₁ t u|
        ≤ 2 * (d : ℝ) * |β₂ - β₁| := abs_pressure_sub_le_beta d n hβ₂ hβ₁ t u
      _ < 2 * (d : ℝ) * (ε / (2 * (d : ℝ) + 1)) := by
          have hdpos : (0 : ℝ) < 2 * (d : ℝ) := by
            have : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d); positivity
          exact mul_lt_mul_of_pos_left hdist hdpos
      _ ≤ ε := by
          have hdnn : (0 : ℝ) ≤ 2 * (d : ℝ) := by positivity
          rw [mul_div_assoc', div_le_iff₀ (by linarith)]
          nlinarith
  have hcont_g : ContinuousWithinAt
      (fun β => (pressure d n β h u - pressure d n β 0 u) / h) (Set.Ici 0) β₀ :=
    ((hcont_p h β₀ hβ₀).sub (hcont_p 0 β₀ hβ₀)).div_const h
  have hev_g : ∀ᶠ β in 𝓝[Set.Ici 0] β₀,
      (pressure d n β h u - pressure d n β 0 u) / h < y :=
    hcont_g.eventually (Iio_mem_nhds hslope_lt)
  filter_upwards [hev_g, self_mem_nhdsWithin] with β hβlt hβ
  exact (spontaneousMag_le_slope d n β hβ u hh).trans_lt hβlt

end ConvexEvenUSC

section VariationalUpperBound

/-- Elementary Jensen inequality for `exp` via `1 + t ≤ exp t`. -/
private lemma integral_le_log_integral_exp {α : Type*} [MeasurableSpace α]
    (γ : Measure α) [IsProbabilityMeasure γ]
    (F : α → ℝ) (hF : Integrable F γ) (hexp : Integrable (fun x => Real.exp (F x)) γ) :
    ∫ x, F x ∂γ ≤ Real.log (∫ x, Real.exp (F x) ∂γ) := by
  set m := ∫ x, F x ∂γ
  have hpos : 0 < ∫ x, Real.exp (F x) ∂γ := integral_exp_pos hexp
  have h1 : (1 : ℝ) ≤ Real.exp (-m) * ∫ x, Real.exp (F x) ∂γ := by
    have hint_lhs : Integrable (fun x => 1 + (F x - m)) γ :=
      (integrable_const 1).add (hF.sub (integrable_const m))
    have hint_rhs : Integrable (fun x => Real.exp (F x - m)) γ := by
      have : (fun x => Real.exp (F x - m)) = fun x => Real.exp (-m) * Real.exp (F x) := by
        funext x; rw [← Real.exp_add]; ring_nf
      rw [this]
      exact hexp.const_mul _
    have hmono : ∫ x, (1 + (F x - m)) ∂γ ≤ ∫ x, Real.exp (F x - m) ∂γ :=
      integral_mono hint_lhs hint_rhs fun x => by linarith [Real.add_one_le_exp (F x - m)]
    have hlhs_val : ∫ x, (1 + (F x - m)) ∂γ = 1 := by
      have hsub : Integrable (fun x => F x - m) γ := hF.sub (integrable_const m)
      rw [integral_add (integrable_const 1) hsub, integral_sub hF (integrable_const m)]
      simp [m]
    have hrhs_val : ∫ x, Real.exp (F x - m) ∂γ = Real.exp (-m) * ∫ x, Real.exp (F x) ∂γ := by
      have : (fun x => Real.exp (F x - m)) = fun x => Real.exp (-m) * Real.exp (F x) := by
        funext x; rw [← Real.exp_add]; ring_nf
      rw [this, integral_const_mul]
    linarith
  have h2 : Real.exp m ≤ ∫ x, Real.exp (F x) ∂γ := by
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos m).le
    rw [mul_one, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
    exact hmul
  rw [← Real.log_exp m]
  exact Real.log_le_log (Real.exp_pos m) h2

/-- Convert the DLR set equation for a zero-field Gibbs state into a Bochner integral identity
for continuous cylinder functions. -/
private lemma dlr_integral_eq {d n : ℕ} [NeZero n]
    (β : ℝ) (η : Measure (Config d n)) (hG : IsZeroFieldGibbsState β η)
    (Λ Δ : Finset (Site d)) (f : (Δ → Spin n) → ℝ) (hf : Continuous f) :
    ∫ ω, f (Δ.restrict ω) ∂η =
      ∫ ω, (∫ ω', f (Δ.restrict ω') ∂(zeroFieldGibbsKernel β Λ ω)) ∂η := by
  have : IsProbabilityMeasure η := hG.1
  have hmeas_ker : Measurable (zeroFieldGibbsKernel (d := d) (n := n) β Λ) := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have hrew : (fun ω : Config d n => zeroFieldGibbsKernel β Λ ω A) =
        fun ω => ∫⁻ σ : Λ → Spin n,
          ENNReal.ofReal (Real.exp (edgeEnergy β Λ (glue Λ σ ω)) /
            ∫ σ' : Λ → Spin n, Real.exp (edgeEnergy β Λ (glue Λ σ' ω)) ∂(refMeasure Λ n)) *
            A.indicator 1 (glue Λ σ ω) ∂(refMeasure Λ n) := by
      funext ω
      unfold zeroFieldGibbsKernel zeroFieldGibbsInterior
      rw [Measure.map_apply (continuous_glue Λ ω).measurable hA,
        tilted_apply' _ _ ((continuous_glue Λ ω).measurable hA),
        ← lintegral_indicator ((continuous_glue Λ ω).measurable hA)]
      refine lintegral_congr fun σ => ?_
      by_cases hmem : glue Λ σ ω ∈ A
      · simp [Set.indicator_of_mem, hmem]
      · simp [Set.indicator_of_notMem, hmem]
    rw [hrew]
    have hcont_glue2 : Continuous (fun p : Config d n × (Λ → Spin n) => glue Λ p.2 p.1) := by
      refine continuous_pi fun x => ?_
      unfold glue
      by_cases hx : x ∈ Λ
      · simp only [hx, ↓reduceDIte]; exact (continuous_apply (⟨x, hx⟩ : Λ)).comp continuous_snd
      · simp only [hx, ↓reduceDIte]; exact (continuous_apply x).comp continuous_fst
    have hcont_E2 : Continuous (fun p : Config d n × (Λ → Spin n) =>
        Real.exp (edgeEnergy β Λ (glue Λ p.2 p.1))) := by
      refine Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun e _ => ?_))
      induction e using Sym2.ind with
      | _ x y =>
        exact Continuous.inner
          (continuous_subtype_val.comp ((continuous_apply x).comp hcont_glue2))
          (continuous_subtype_val.comp ((continuous_apply y).comp hcont_glue2))
    have hmeas_Z : Measurable (fun ω : Config d n =>
        ∫ σ' : Λ → Spin n, Real.exp (edgeEnergy β Λ (glue Λ σ' ω)) ∂(refMeasure Λ n)) :=
      hcont_E2.stronglyMeasurable.integral_prod_right'.measurable
    have hmeas_int : Measurable (fun p : Config d n × (Λ → Spin n) =>
        ENNReal.ofReal (Real.exp (edgeEnergy β Λ (glue Λ p.2 p.1)) /
          ∫ σ' : Λ → Spin n, Real.exp (edgeEnergy β Λ (glue Λ σ' p.1)) ∂(refMeasure Λ n)) *
          A.indicator 1 (glue Λ p.2 p.1)) :=
      ((hcont_E2.measurable.div (hmeas_Z.comp measurable_fst)).ennreal_ofReal).mul
        ((measurable_const.indicator hA).comp hcont_glue2.measurable)
    exact hmeas_int.lintegral_prod_right'
  have hη_bind : η = η.bind (zeroFieldGibbsKernel β Λ) := by
    ext A hA
    rw [Measure.bind_apply hA hmeas_ker.aemeasurable]
    exact hG.2 Λ A hA
  have hcont_frest : Continuous (fun ω : Config d n => f (Δ.restrict ω)) :=
    hf.comp (continuous_pi fun x => continuous_apply x.1)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont_frest.continuousOn
  have hCabs : ∀ ω : Config d n, |f (Δ.restrict ω)| ≤ C := fun ω => by
    simpa [Real.norm_eq_abs] using hC ω (Set.mem_univ _)
  have hCnn : 0 ≤ C := by
    have hne : Nonempty (Config d n) := by
      refine ⟨fun _ => ⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ (1 : ℝ), ?_⟩⟩
      rw [mem_sphere_zero_iff_norm, PiLp.norm_single, Real.norm_eq_abs, abs_one]
    exact (abs_nonneg _).trans (hCabs (Classical.arbitrary _))
  let Fpos : Config d n → ℝ := fun ω => f (Δ.restrict ω) + C
  have hFpos_nn : ∀ ω, 0 ≤ Fpos ω := fun ω => by
    have := (abs_le.mp (hCabs ω)).1; dsimp [Fpos]; linarith
  have hFpos_cont : Continuous Fpos := hcont_frest.add continuous_const
  have hmeas_inner : Measurable (fun ω : Config d n =>
      ∫ ω', Fpos ω' ∂(zeroFieldGibbsKernel β Λ ω)) := by
    have hcont_glue2 : Continuous (fun p : Config d n × (Λ → Spin n) => glue Λ p.2 p.1) := by
      refine continuous_pi fun x => ?_
      unfold glue
      by_cases hx : x ∈ Λ
      · simp only [hx, ↓reduceDIte]; exact (continuous_apply (⟨x, hx⟩ : Λ)).comp continuous_snd
      · simp only [hx, ↓reduceDIte]; exact (continuous_apply x).comp continuous_fst
    let Efn : Config d n × (Λ → Spin n) → ℝ := fun p => Real.exp (edgeEnergy β Λ (glue Λ p.2 p.1))
    have hcont_E : Continuous Efn := by
      refine Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun e _ => ?_))
      induction e using Sym2.ind with
      | _ x y =>
        exact Continuous.inner
          (continuous_subtype_val.comp ((continuous_apply x).comp hcont_glue2))
          (continuous_subtype_val.comp ((continuous_apply y).comp hcont_glue2))
    let Nfn : Config d n × (Λ → Spin n) → ℝ := fun p => Efn p * Fpos (glue Λ p.2 p.1)
    have hcont_N : Continuous Nfn := hcont_E.mul (hFpos_cont.comp hcont_glue2)
    have hrew : (fun ω : Config d n => ∫ ω', Fpos ω' ∂(zeroFieldGibbsKernel β Λ ω)) =
        fun ω => (∫ σ : Λ → Spin n, Nfn (ω, σ) ∂(refMeasure Λ n)) /
          (∫ σ : Λ → Spin n, Efn (ω, σ) ∂(refMeasure Λ n)) := by
      funext ω
      unfold zeroFieldGibbsKernel zeroFieldGibbsInterior
      rw [integral_map (continuous_glue Λ ω).measurable.aemeasurable hFpos_cont.aestronglyMeasurable,
        Measure.tilted, integral_withDensity_eq_integral_toReal_smul]
      · have hnn : ∀ σ : Λ → Spin n, 0 ≤ Real.exp (edgeEnergy β Λ (glue Λ σ ω)) /
            ∫ σ' : Λ → Spin n, Real.exp (edgeEnergy β Λ (glue Λ σ' ω)) ∂(refMeasure Λ n) :=
          fun _ => div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (Real.exp_pos _).le)
        simp_rw [fun σ => ENNReal.toReal_ofReal (hnn σ), smul_eq_mul, div_mul_eq_mul_div, integral_div]
        rfl
      · exact ((Real.continuous_exp.comp (continuous_edgeEnergy_glue β Λ ω)).measurable.div_const _).ennreal_ofReal
      · exact Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
    rw [hrew]
    obtain ⟨CN, hCN⟩ := isCompact_univ.exists_bound_of_continuousOn hcont_N.continuousOn
    obtain ⟨CE, hCE⟩ := isCompact_univ.exists_bound_of_continuousOn hcont_E.continuousOn
    exact (Continuous.div
      (continuous_of_dominated (F := fun ω σ => Nfn (ω, σ))
        (fun ω => (hcont_N.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (fun ω => Eventually.of_forall fun σ => hCN (ω, σ) (Set.mem_univ _))
        (integrable_const CN)
        (Eventually.of_forall fun σ => hcont_N.comp (continuous_id.prodMk continuous_const)))
      (continuous_of_dominated (F := fun ω σ => Efn (ω, σ))
        (fun ω => (hcont_E.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (fun ω => Eventually.of_forall fun σ => hCE (ω, σ) (Set.mem_univ _))
        (integrable_const CE)
        (Eventually.of_forall fun σ => hcont_E.comp (continuous_id.prodMk continuous_const)))
      fun ω => ne_of_gt (integral_exp_pos
        ((Real.continuous_exp.comp (continuous_edgeEnergy_glue β Λ ω)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)))).measurable
  have hint_outer : Integrable (fun ω : Config d n =>
      ∫ ω', Fpos ω' ∂(zeroFieldGibbsKernel β Λ ω)) η := by
    refine Integrable.of_bound hmeas_inner.aestronglyMeasurable (2 * C) (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg hFpos_nn)]
    calc ∫ ω', Fpos ω' ∂(zeroFieldGibbsKernel β Λ ω)
        ≤ ∫ _ω', (2 * C) ∂(zeroFieldGibbsKernel β Λ ω) :=
          integral_mono (hFpos_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (integrable_const _) fun ω' => by dsimp [Fpos]; linarith [(abs_le.mp (hCabs ω')).2]
      _ = 2 * C := by simp
  have hpos_eq : ∫ ω, Fpos ω ∂η = ∫ ω, (∫ ω', Fpos ω' ∂(zeroFieldGibbsKernel β Λ ω)) ∂η := by
    conv_lhs => rw [hη_bind]
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hFpos_nn) hFpos_cont.aestronglyMeasurable,
      Measure.lintegral_bind hmeas_ker.aemeasurable hFpos_cont.measurable.ennreal_ofReal.aemeasurable]
    have hinner : ∀ ω : Config d n,
        ∫⁻ ω', ENNReal.ofReal (Fpos ω') ∂(zeroFieldGibbsKernel β Λ ω) =
          ENNReal.ofReal (∫ ω', Fpos ω' ∂(zeroFieldGibbsKernel β Λ ω)) := fun ω =>
      (ofReal_integral_eq_lintegral_ofReal
        (hFpos_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (Eventually.of_forall hFpos_nn)).symm
    simp_rw [hinner]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_outer
      (Eventually.of_forall fun ω => integral_nonneg hFpos_nn),
      ENNReal.toReal_ofReal (integral_nonneg fun ω => integral_nonneg hFpos_nn)]
  have hint_f : Integrable (fun ω : Config d n => f (Δ.restrict ω)) η :=
    hcont_frest.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hinner_add : ∀ ω : Config d n,
      ∫ ω', Fpos ω' ∂(zeroFieldGibbsKernel β Λ ω) =
        (∫ ω', f (Δ.restrict ω') ∂(zeroFieldGibbsKernel β Λ ω)) + C := by
    intro ω
    dsimp [Fpos]
    rw [integral_add (hcont_frest.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const C)]
    simp
  have hint_kern : Integrable (fun ω : Config d n =>
      ∫ ω', f (Δ.restrict ω') ∂(zeroFieldGibbsKernel β Λ ω)) η := by
    have : (fun ω : Config d n => ∫ ω', f (Δ.restrict ω') ∂(zeroFieldGibbsKernel β Λ ω)) =
        fun ω => (∫ ω', Fpos ω' ∂(zeroFieldGibbsKernel β Λ ω)) - C := by
      funext ω; linarith [hinner_add ω]
    rw [this]
    exact hint_outer.sub (integrable_const C)
  simp_rw [hinner_add] at hpos_eq
  dsimp [Fpos] at hpos_eq
  rw [integral_add hint_f (integrable_const C), integral_add hint_kern (integrable_const C)] at hpos_eq
  simp only [integral_const, probReal_univ, one_smul] at hpos_eq
  linarith

private lemma integral_tilted_eq_div {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (E f : α → ℝ) (hE : Measurable E) :
    ∫ x, f x ∂(μ.tilted E) =
      (∫ x, Real.exp (E x) * f x ∂μ) / (∫ x, Real.exp (E x) ∂μ) := by
  rw [Measure.tilted, integral_withDensity_eq_integral_toReal_smul]
  · have hnn : ∀ x, 0 ≤ Real.exp (E x) / ∫ y, Real.exp (E y) ∂μ :=
      fun _ => div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (Real.exp_pos _).le)
    simp_rw [fun x => ENNReal.toReal_ofReal (hnn x), smul_eq_mul, div_mul_eq_mul_div, integral_div]
  · exact ((Real.continuous_exp.measurable.comp hE).div_const _).ennreal_ofReal
  · exact Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

private lemma box_gibbs_jensen_bound (d n : ℕ) [NeZero n]
    (β : ℝ) (hβ : 0 ≤ β) (h : ℝ) (u : Spin n) (L : ℕ) (ω : Config d n) :
    ∫ ω', (h * ∑ x : box (d := d) L, spinDot u ((box (d := d) L).restrict ω' x))
        ∂(zeroFieldGibbsKernel β (box (d := d) L) ω) ≤
      Real.log (freePartition d n β h u L) - Real.log (freePartition d n β 0 u L) +
      2 * β * ((boundaryEdges (box (d := d) L)).card : ℝ) := by
  let Mfn : (box (d := d) L → Spin n) → ℝ := fun σ => h * ∑ x : box (d := d) L, spinDot u (σ x)
  have hMcont : Continuous Mfn :=
    continuous_const.mul (continuous_finsetSum _ fun x _ =>
      Continuous.inner continuous_const (continuous_subtype_val.comp (continuous_apply x)))
  have hmap_M : ∫ ω', Mfn ((box (d := d) L).restrict ω')
      ∂(zeroFieldGibbsKernel β (box (d := d) L) ω) =
      ∫ σ : box (d := d) L → Spin n, Mfn σ ∂(zeroFieldGibbsInterior β (box (d := d) L) ω) := by
    unfold zeroFieldGibbsKernel
    rw [integral_map (f := fun ω' : Config d n => Mfn ((box (d := d) L).restrict ω'))
      (continuous_glue (box (d := d) L) ω).measurable.aemeasurable
      (hMcont.comp (continuous_pi fun x => continuous_apply x.1)).aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    exact congrArg Mfn (funext fun ⟨x, hx⟩ => by simp [Finset.restrict, glue, hx])
  have hgoal_eq : (∫ ω', (h * ∑ x : box (d := d) L, spinDot u ((box (d := d) L).restrict ω' x))
      ∂(zeroFieldGibbsKernel β (box (d := d) L) ω)) =
      ∫ σ : box (d := d) L → Spin n, Mfn σ ∂(zeroFieldGibbsInterior β (box (d := d) L) ω) :=
    hmap_M
  rw [hgoal_eq]
  have hj := integral_le_log_integral_exp (zeroFieldGibbsInterior β (box (d := d) L) ω) Mfn
    (hMcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((Real.continuous_exp.comp hMcont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have htilted_ratio : ∫ σ : box (d := d) L → Spin n, Real.exp (Mfn σ)
      ∂(zeroFieldGibbsInterior β (box (d := d) L) ω) =
      (∫ σ : box (d := d) L → Spin n,
        Real.exp (edgeEnergy β (box (d := d) L) (glue (box (d := d) L) σ ω) + Mfn σ)
        ∂(refMeasure (box (d := d) L) n)) /
      (∫ σ : box (d := d) L → Spin n,
        Real.exp (edgeEnergy β (box (d := d) L) (glue (box (d := d) L) σ ω))
        ∂(refMeasure (box (d := d) L) n)) := by
    unfold zeroFieldGibbsInterior
    rw [integral_tilted_eq_div _ _ _ (continuous_edgeEnergy_glue β (box (d := d) L) ω).measurable]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun σ => (Real.exp_add _ _).symm)
  have hbd_diff : ∀ σ : box (d := d) L → Spin n,
      |edgeEnergy β (box (d := d) L) (glue (box (d := d) L) σ ω) -
        freeHamiltonian β 0 u (box (d := d) L) σ| ≤
        β * ((boundaryEdges (box (d := d) L)).card : ℝ) := by
    intro σ
    have hsplit : edgeEnergy β (box (d := d) L) (glue (box (d := d) L) σ ω) -
        freeHamiltonian β 0 u (box (d := d) L) σ =
        β * ∑ e ∈ boundaryEdges (box (d := d) L),
          Sym2.lift ⟨fun x y => spinDot (glue (box (d := d) L) σ ω x) (glue (box (d := d) L) σ ω y),
            fun _ _ => spinDot_symm _ _⟩ e := by
      unfold edgeEnergy freeHamiltonian
      rw [zero_mul, add_zero]
      have hpart := (Finset.sum_filter_add_sum_filter_not (touchingEdges (box (d := d) L))
        (fun e => ∀ v ∈ e, v ∈ box (d := d) L)
        (fun e => Sym2.lift ⟨fun x y => spinDot (glue (box (d := d) L) σ ω x) (glue (box (d := d) L) σ ω y),
          fun _ _ => spinDot_symm _ _⟩ e)).symm
      change β * ∑ e ∈ touchingEdges (box (d := d) L), _ - β * ∑ e ∈ internalEdges (box (d := d) L), _ = _
      rw [hpart, mul_add]
      have hint_eq : ∑ e ∈ internalEdges (box (d := d) L),
          Sym2.lift ⟨fun x y => spinDot (glue (box (d := d) L) σ ω x) (glue (box (d := d) L) σ ω y),
            fun _ _ => spinDot_symm _ _⟩ e =
          ∑ e ∈ internalEdges (box (d := d) L),
          Sym2.lift ⟨freeEdgeDot (box (d := d) L) σ, freeEdgeDot_symm (box (d := d) L) σ⟩ e := by
        refine Finset.sum_congr rfl fun e he => ?_
        induction e using Sym2.ind with
        | _ x y =>
          have hx : x ∈ box (d := d) L := (Finset.mem_filter.mp he).2 x (Sym2.mem_mk_left _ _)
          have hy : y ∈ box (d := d) L := (Finset.mem_filter.mp he).2 y (Sym2.mem_mk_right _ _)
          simp [Sym2.lift_mk, glue, freeEdgeDot, hx, hy]
      change β * (∑ e ∈ internalEdges (box (d := d) L), _) +
        β * (∑ e ∈ boundaryEdges (box (d := d) L), _) -
        β * (∑ e ∈ internalEdges (box (d := d) L), _) = _
      rw [hint_eq]
      ring
    rw [hsplit, abs_mul, abs_of_nonneg hβ]
    refine mul_le_mul_of_nonneg_left ?_ hβ
    calc |∑ e ∈ boundaryEdges (box (d := d) L),
            Sym2.lift ⟨fun x y => spinDot (glue (box (d := d) L) σ ω x) (glue (box (d := d) L) σ ω y),
              fun _ _ => spinDot_symm _ _⟩ e|
        ≤ ∑ e ∈ boundaryEdges (box (d := d) L),
            |Sym2.lift ⟨fun x y => spinDot (glue (box (d := d) L) σ ω x) (glue (box (d := d) L) σ ω y),
              fun _ _ => spinDot_symm _ _⟩ e| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e ∈ boundaryEdges (box (d := d) L), (1 : ℝ) := by
          refine Finset.sum_le_sum fun e _ => ?_
          induction e using Sym2.ind with
          | _ x y => exact abs_spinDot_le_one _ _
      _ = ((boundaryEdges (box (d := d) L)).card : ℝ) := by simp
  set Cbd : ℝ := β * ((boundaryEdges (box (d := d) L)).card : ℝ)
  have hnum_le : ∫ σ : box (d := d) L → Spin n,
      Real.exp (edgeEnergy β (box (d := d) L) (glue (box (d := d) L) σ ω) + Mfn σ)
      ∂(refMeasure (box (d := d) L) n) ≤
      Real.exp Cbd * freePartition d n β h u L := by
    unfold freePartition
    rw [← integral_const_mul]
    refine integral_mono
      ((Real.continuous_exp.comp ((continuous_edgeEnergy_glue β (box (d := d) L) ω).add hMcont)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (((Real.continuous_exp.comp (continuous_freeHamiltonian β h u (box (d := d) L))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).const_mul _) fun σ => ?_
    rw [← Real.exp_add]
    have hFh : freeHamiltonian β h u (box (d := d) L) σ =
        freeHamiltonian β 0 u (box (d := d) L) σ + Mfn σ := by
      unfold freeHamiltonian Mfn; ring
    rw [hFh]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hbd_diff σ)).2])
  have hden_ge : Real.exp (-Cbd) * freePartition d n β 0 u L ≤
      ∫ σ : box (d := d) L → Spin n,
        Real.exp (edgeEnergy β (box (d := d) L) (glue (box (d := d) L) σ ω))
        ∂(refMeasure (box (d := d) L) n) := by
    unfold freePartition
    rw [← integral_const_mul]
    refine integral_mono
      (((Real.continuous_exp.comp (continuous_freeHamiltonian β 0 u (box (d := d) L))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).const_mul _)
      ((Real.continuous_exp.comp (continuous_edgeEnergy_glue β (box (d := d) L) ω)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) fun σ => ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hbd_diff σ)).1])
  have hratio_le : ∫ σ : box (d := d) L → Spin n, Real.exp (Mfn σ)
      ∂(zeroFieldGibbsInterior β (box (d := d) L) ω) ≤
      Real.exp (2 * Cbd) * (freePartition d n β h u L / freePartition d n β 0 u L) := by
    rw [htilted_ratio]
    have h1 := div_le_div₀ (mul_nonneg (Real.exp_pos _).le (freePartition_pos d n β h u L).le)
      hnum_le (mul_pos (Real.exp_pos _) (freePartition_pos d n β 0 u L)) hden_ge
    have h2 : Real.exp Cbd * freePartition d n β h u L /
        (Real.exp (-Cbd) * freePartition d n β 0 u L) =
        Real.exp (2 * Cbd) * (freePartition d n β h u L / freePartition d n β 0 u L) := by
      rw [Real.exp_neg]
      have : Real.exp (2 * Cbd) = Real.exp Cbd * Real.exp Cbd := by
        rw [← Real.exp_add]; ring_nf
      rw [this]
      field_simp [(Real.exp_pos Cbd).ne', (freePartition_pos d n β 0 u L).ne']
    linarith
  have hlog := Real.log_le_log (integral_exp_pos ((Real.continuous_exp.comp hMcont).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))) hratio_le
  rw [Real.log_mul (Real.exp_pos _).ne'
    (div_pos (freePartition_pos d n β h u L) (freePartition_pos d n β 0 u L)).ne',
    Real.log_exp, Real.log_div (freePartition_pos d n β h u L).ne'
      (freePartition_pos d n β 0 u L).ne'] at hlog
  dsimp [Cbd] at hlog
  linarith

private lemma stationary_gibbs_mag_le (d n : ℕ) [NeZero d] [NeZero n]
    (β : ℝ) (hβ : 0 ≤ β) (u : Spin n)
    (η : Measure (Config d n)) (hG : IsZeroFieldGibbsState β η) (hstat : IsStationary η) :
    ∫ ω, spinDot u (ω 0) ∂η ≤ spontaneousMag d n β u := by
  have : IsProbabilityMeasure η := hG.1
  rw [spontaneousMag_eq_sInf_slope d n β hβ u]
  refine le_csInf ⟨slope (fun h => pressure d n β h u) 0 1, ⟨1, zero_lt_one, rfl⟩⟩ ?_
  rintro _ ⟨h, hh, rfl⟩
  simp only [slope, vsub_eq_sub, sub_zero, smul_eq_mul, ← div_eq_inv_mul]
  rw [le_div_iff₀ hh, mul_comm]
  -- Show `h * ∫ spinDot u (ω 0) ∂η ≤ p(β, h) - p(β, 0)` by passing to `L → ∞`
  have hstep : ∀ L : ℕ,
      h * ∫ ω, spinDot u (ω 0) ∂η ≤
        ((box (d := d) L).card : ℝ)⁻¹ * Real.log (freePartition d n β h u L) -
        ((box (d := d) L).card : ℝ)⁻¹ * Real.log (freePartition d n β 0 u L) +
        (4 * (d : ℝ) * β) / (2 * (L : ℝ) + 1) := by
    intro L
    have hBpos : (0 : ℝ) < ((box (d := d) L).card : ℝ) := Nat.cast_pos.mpr (box_card_pos d L)
    let Mfn : (box (d := d) L → Spin n) → ℝ := fun σ => h * ∑ x : box (d := d) L, spinDot u (σ x)
    have hMcont : Continuous Mfn :=
      continuous_const.mul (continuous_finsetSum _ fun x _ =>
        Continuous.inner continuous_const (continuous_subtype_val.comp (continuous_apply x)))
    -- Stationarity gives `∫ Mfn ((box L).restrict ω) ∂η = h * (box L).card * ∫ spinDot u (ω 0) ∂η`
    have hstat_sum : ∫ ω, Mfn ((box (d := d) L).restrict ω) ∂η =
        h * ((box (d := d) L).card : ℝ) * ∫ ω, spinDot u (ω 0) ∂η := by
      dsimp only [Mfn]
      rw [integral_const_mul, integral_finsetSum]
      · have heach : ∀ x : box (d := d) L, ∫ ω, spinDot u (ω x.1) ∂η = ∫ ω, spinDot u (ω 0) ∂η := by
          intro x
          have hmeas_s : Measurable (shiftSite (d := d) (n := n) x.1) :=
            measurable_pi_iff.mpr fun y => measurable_pi_apply (y + x.1)
          have hcont0 : Continuous (fun ω : Config d n => spinDot u (ω 0)) :=
            Continuous.inner continuous_const (continuous_subtype_val.comp (continuous_apply 0))
          conv_rhs => rw [← hstat x.1]
          rw [integral_map hmeas_s.aemeasurable hcont0.aestronglyMeasurable]
          simp [shiftSite]
        simp_rw [Finset.restrict, heach]
        simp [Finset.sum_const, mul_assoc]
      · intro x _
        exact (Continuous.inner continuous_const
          (continuous_subtype_val.comp (continuous_apply x.1))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    -- Apply DLR in volume `box L`
    have hdlr := dlr_integral_eq β η hG (box (d := d) L) (box (d := d) L) Mfn hMcont
    -- Pointwise Jensen bound for every exterior configuration `ω`
    have hpt : ∀ ω : Config d n,
        ∫ ω', Mfn ((box (d := d) L).restrict ω') ∂(zeroFieldGibbsKernel β (box (d := d) L) ω) ≤
          Real.log (freePartition d n β h u L) - Real.log (freePartition d n β 0 u L) +
          2 * β * ((boundaryEdges (box (d := d) L)).card : ℝ) := fun ω =>
      box_gibbs_jensen_bound d n β hβ h u L ω
    -- Integrate `hpt` over `ω ~ η`
    have hint_kern : Integrable (fun ω : Config d n =>
        ∫ ω', Mfn ((box (d := d) L).restrict ω') ∂(zeroFieldGibbsKernel β (box (d := d) L) ω)) η := by
      have hcont_k : Continuous (fun ω : Config d n =>
          ∫ ω', Mfn ((box (d := d) L).restrict ω') ∂(zeroFieldGibbsKernel β (box (d := d) L) ω)) := by
        have hcont_glue2 : Continuous (fun p : Config d n × (box (d := d) L → Spin n) =>
            glue (box (d := d) L) p.2 p.1) := by
          refine continuous_pi fun x => ?_
          unfold glue
          by_cases hx : x ∈ box (d := d) L
          · simp only [hx, ↓reduceDIte]; exact (continuous_apply (⟨x, hx⟩ : box (d := d) L)).comp continuous_snd
          · simp only [hx, ↓reduceDIte]; exact (continuous_apply x).comp continuous_fst
        let Efn : Config d n × (box (d := d) L → Spin n) → ℝ := fun p =>
          Real.exp (edgeEnergy β (box (d := d) L) (glue (box (d := d) L) p.2 p.1))
        have hcont_E : Continuous Efn := by
          refine Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun e _ => ?_))
          induction e using Sym2.ind with
          | _ x y =>
            exact Continuous.inner
              (continuous_subtype_val.comp ((continuous_apply x).comp hcont_glue2))
              (continuous_subtype_val.comp ((continuous_apply y).comp hcont_glue2))
        let Nfn : Config d n × (box (d := d) L → Spin n) → ℝ := fun p => Efn p * Mfn p.2
        have hcont_N : Continuous Nfn := hcont_E.mul (hMcont.comp continuous_snd)
        have hrew : (fun ω : Config d n =>
            ∫ ω', Mfn ((box (d := d) L).restrict ω') ∂(zeroFieldGibbsKernel β (box (d := d) L) ω)) =
            fun ω => (∫ σ : box (d := d) L → Spin n, Nfn (ω, σ) ∂(refMeasure (box (d := d) L) n)) /
              (∫ σ : box (d := d) L → Spin n, Efn (ω, σ) ∂(refMeasure (box (d := d) L) n)) := by
          funext ω
          unfold zeroFieldGibbsKernel zeroFieldGibbsInterior
          rw [integral_map (f := fun ω' : Config d n => Mfn ((box (d := d) L).restrict ω'))
            (continuous_glue (box (d := d) L) ω).measurable.aemeasurable
            (hMcont.comp (continuous_pi fun x => continuous_apply x.1)).aestronglyMeasurable]
          have harg : (fun σ : box (d := d) L → Spin n =>
              Mfn ((box (d := d) L).restrict (glue (box (d := d) L) σ ω))) = Mfn :=
            funext fun σ => congrArg Mfn (funext fun ⟨x, hx⟩ => by simp [Finset.restrict, glue, hx])
          rw [harg, integral_tilted_eq_div _ _ _ (continuous_edgeEnergy_glue β (box (d := d) L) ω).measurable]
        rw [hrew]
        obtain ⟨CN, hCN⟩ := isCompact_univ.exists_bound_of_continuousOn hcont_N.continuousOn
        obtain ⟨CE, hCE⟩ := isCompact_univ.exists_bound_of_continuousOn hcont_E.continuousOn
        refine Continuous.div
          (continuous_of_dominated (F := fun ω σ => Nfn (ω, σ))
            (fun ω => (hcont_N.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
            (fun ω => Eventually.of_forall fun σ => hCN (ω, σ) (Set.mem_univ _))
            (integrable_const CN)
            (Eventually.of_forall fun σ => hcont_N.comp (continuous_id.prodMk continuous_const)))
          (continuous_of_dominated (F := fun ω σ => Efn (ω, σ))
            (fun ω => (hcont_E.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
            (fun ω => Eventually.of_forall fun σ => hCE (ω, σ) (Set.mem_univ _))
            (integrable_const CE)
            (Eventually.of_forall fun σ => hcont_E.comp (continuous_id.prodMk continuous_const)))
          fun ω => ne_of_gt (integral_exp_pos
            ((Real.continuous_exp.comp (continuous_edgeEnergy_glue β (box (d := d) L) ω)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)))
      exact hcont_k.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_le := integral_mono hint_kern (integrable_const _) hpt
    simp only [integral_const, probReal_univ, one_smul] at hint_le
    rw [← hdlr, hstat_sum] at hint_le
    have hdiv := div_le_div_of_nonneg_right hint_le hBpos.le
    have hlhs : h * ((box (d := d) L).card : ℝ) * (∫ ω, spinDot u (ω 0) ∂η) / ((box (d := d) L).card : ℝ) =
        h * ∫ ω, spinDot u (ω 0) ∂η := by field_simp [hBpos.ne']
    rw [hlhs, add_div, sub_div, mul_div_assoc] at hdiv
    have hbd := boundaryEdges_box_div_card_le d L
    have hbd2 : 2 * β * (((boundaryEdges (box (d := d) L)).card : ℝ) / ((box (d := d) L).card : ℝ)) ≤
        (4 * (d : ℝ) * β) / (2 * (L : ℝ) + 1) := by
      calc 2 * β * (((boundaryEdges (box (d := d) L)).card : ℝ) / ((box (d := d) L).card : ℝ))
          ≤ 2 * β * ((2 * (d : ℝ)) / (2 * (L : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = (4 * (d : ℝ) * β) / (2 * (L : ℝ) + 1) := by ring
    simp only [inv_mul_eq_div]
    linarith
  have ht_rhs : Tendsto (fun L : ℕ =>
      ((box (d := d) L).card : ℝ)⁻¹ * Real.log (freePartition d n β h u L) -
      ((box (d := d) L).card : ℝ)⁻¹ * Real.log (freePartition d n β 0 u L) +
      (4 * (d : ℝ) * β) / (2 * (L : ℝ) + 1))
      atTop (nhds (pressure d n β h u - pressure d n β 0 u)) := by
    have ht0 : Tendsto (fun L : ℕ => (4 * (d : ℝ) * β) / (2 * (L : ℝ) + 1)) atTop (nhds 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      exact (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds
    simpa using ((pressure_tendsto d n β h hβ u).sub (pressure_tendsto d n β 0 hβ u)).add ht0
  exact ge_of_tendsto ht_rhs (Eventually.of_forall hstep)

end VariationalUpperBound

section PeriodicFieldAndMaximizer

/-- Periodic torus Hamiltonian with external field `h` along `u`. -/
private def torusEnergyField {d n L : ℕ} [NeZero L] (β h : ℝ) (u : Spin n)
    (σ : TorusSite d L → Spin n) : ℝ :=
  torusEnergy β σ + h * ∑ x : TorusSite d L, spinDot u (σ x)

private lemma continuous_torusEnergyField {d n L : ℕ} [NeZero L] (β h : ℝ) (u : Spin n) :
    Continuous (torusEnergyField (d := d) (n := n) (L := L) β h u) :=
  (continuous_torusEnergy β).add
    (continuous_const.mul (continuous_finsetSum _ fun x _ =>
      Continuous.inner continuous_const (continuous_subtype_val.comp (continuous_apply x))))

/-- Periodic torus spin measure with external field `h` along `u`. -/
private def torusSpinLawField (d n L : ℕ) [NeZero L] (β h : ℝ) (u : Spin n) :
    Measure (TorusSite d L → Spin n) :=
  (Measure.pi (fun _ : TorusSite d L => uniformSpin n)).tilted (torusEnergyField β h u)

private instance torusSpinLawField_isProbabilityMeasure (d n L : ℕ) [NeZero L] [NeZero n]
    (β h : ℝ) (u : Spin n) : IsProbabilityMeasure (torusSpinLawField d n L β h u) := by
  unfold torusSpinLawField
  have : IsProbabilityMeasure (Measure.pi (fun _ : TorusSite d L => uniformSpin n)) := inferInstance
  exact isProbabilityMeasure_tilted
    ((Real.continuous_exp.comp (continuous_torusEnergyField β h u)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

/-- Pushforward of `torusSpinLawField` to `Config d n`. -/
private def periodicMeasureField (d n L : ℕ) [NeZero L] (β h : ℝ) (u : Spin n) :
    Measure (Config d n) :=
  (torusSpinLawField d n L β h u).map torusToConfig

private instance periodicMeasureField_isProbabilityMeasure (d n L : ℕ) [NeZero L] [NeZero n]
    (β h : ℝ) (u : Spin n) : IsProbabilityMeasure (periodicMeasureField d n L β h u) := by
  unfold periodicMeasureField
  have hmeas : Measurable (torusToConfig (d := d) (n := n) (L := L)) :=
    measurable_pi_iff.mpr fun x => measurable_pi_apply (fun i => (x i : ZMod L))
  refine ⟨?_⟩
  rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]

private lemma tilted_map_eq_self {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (T : α → α) (hTmeas : Measurable T) (hT : ν.map T = ν)
    (E : α → ℝ) (hEmeas : Measurable E) (hE : ∀ x, E (T x) = E x) :
    (ν.tilted E).map T = ν.tilted E := by
  ext s hs
  rw [Measure.map_apply hTmeas hs, tilted_apply' ν E (hTmeas hs), tilted_apply' ν E hs]
  have hmeas_g : Measurable (fun x => ENNReal.ofReal (Real.exp (E x) / ∫ y, Real.exp (E y) ∂ν)) :=
    ((Real.continuous_exp.measurable.comp hEmeas).div_const _).ennreal_ofReal
  rw [← lintegral_indicator (hTmeas hs), ← lintegral_indicator hs]
  have hmap := lintegral_map (μ := ν) (hmeas_g.indicator hs) hTmeas
  rw [hT] at hmap
  rw [hmap]
  refine lintegral_congr fun x => ?_
  by_cases hx : T x ∈ s
  · simp [Set.indicator_of_mem, hx, hE x]
  · simp [Set.indicator_of_notMem, hx]

/-- Every periodic torus measure with field `h` is stationary on `ℤ^d`. -/
private lemma periodicMeasureField_isStationary (d n L : ℕ) [NeZero L] [NeZero n]
    (β h : ℝ) (u : Spin n) :
    IsStationary (periodicMeasureField d n L β h u) := by
  intro z
  let zT : TorusSite d L := fun i => (z i : ZMod L)
  let e : TorusSite d L ≃ TorusSite d L := Equiv.addRight zT
  let shiftT : (TorusSite d L → Spin n) → (TorusSite d L → Spin n) := fun σ x => σ (x + zT)
  have hmeas_sT : Measurable shiftT :=
    measurable_pi_iff.mpr fun x => measurable_pi_apply (x + zT)
  have hmeas_sC : Measurable (shiftSite (d := d) (n := n) z) :=
    measurable_pi_iff.mpr fun x => measurable_pi_apply (x + z)
  have hmeas_t2c : Measurable (torusToConfig (d := d) (n := n) (L := L)) :=
    measurable_pi_iff.mpr fun x => measurable_pi_apply (fun i => (x i : ZMod L))
  have hpi_inv : (Measure.pi (fun _ : TorusSite d L => uniformSpin n)).map shiftT =
      Measure.pi (fun _ : TorusSite d L => uniformSpin n) := by
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply hmeas_sT (MeasurableSet.univ_pi hs)]
    have hpre : shiftT ⁻¹' Set.univ.pi s = Set.univ.pi (fun x => s (e.symm x)) := by
      ext σ
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, shiftT, e]
      constructor
      · intro h x; simpa [sub_eq_add_neg] using h (x - zT)
      · intro h x; simpa using h (x + zT)
    rw [hpre, Measure.pi_pi]
    exact (Equiv.prod_comp e (fun x => uniformSpin n (s (e.symm x)))).symm.trans
      (Fintype.prod_congr _ _ fun x => by simp)
  have hE_inv : ∀ σ : TorusSite d L → Spin n,
      torusEnergyField β h u (shiftT σ) = torusEnergyField β h u σ := by
    intro σ
    unfold torusEnergyField torusEnergy
    congr 1
    · congr 1
      have hedges : (torusEdges d L).image (Sym2.map e) = torusEdges d L := by
        ext edge
        simp only [Finset.mem_image, torusEdges, torusNeighbors, Finset.mem_biUnion,
          Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, ⟨x, y, ⟨i, rfl | rfl⟩, rfl⟩, rfl⟩
          · refine ⟨e x, e (x + torusUnitStep i), ⟨i, Or.inl ?_⟩, rfl⟩
            change (x + torusUnitStep i) + zT = (x + zT) + torusUnitStep i; abel
          · refine ⟨e x, e (x - torusUnitStep i), ⟨i, Or.inr ?_⟩, rfl⟩
            change (x - torusUnitStep i) + zT = (x + zT) - torusUnitStep i; abel
        · rintro ⟨x, y, ⟨i, rfl | rfl⟩, rfl⟩
          · refine ⟨s(x - zT, (x - zT) + torusUnitStep i),
              ⟨x - zT, (x - zT) + torusUnitStep i, ⟨i, Or.inl rfl⟩, rfl⟩, ?_⟩
            change s((x - zT) + zT, ((x - zT) + torusUnitStep i) + zT) = _
            have h1 : (x - zT) + zT = x := sub_add_cancel x zT
            have h2 : ((x - zT) + torusUnitStep i) + zT = x + torusUnitStep i := by abel
            rw [h1, h2]
          · refine ⟨s(x - zT, (x - zT) - torusUnitStep i),
              ⟨x - zT, (x - zT) - torusUnitStep i, ⟨i, Or.inr rfl⟩, rfl⟩, ?_⟩
            change s((x - zT) + zT, ((x - zT) - torusUnitStep i) + zT) = _
            have h1 : (x - zT) + zT = x := sub_add_cancel x zT
            have h2 : ((x - zT) - torusUnitStep i) + zT = x - torusUnitStep i := by abel
            rw [h1, h2]
      conv_rhs => rw [← hedges]
      rw [Finset.sum_image (fun e₁ _ e₂ _ heq => Sym2.map.injective e.injective heq)]
      refine Finset.sum_congr rfl fun edge _ => ?_
      induction edge using Sym2.ind with
      | _ x y => rfl
    · congr 1
      exact Equiv.sum_comp e (fun x => spinDot u (σ x))
  have htorus_inv : (torusSpinLawField d n L β h u).map shiftT = torusSpinLawField d n L β h u :=
    tilted_map_eq_self _ shiftT hmeas_sT hpi_inv (torusEnergyField β h u)
      (continuous_torusEnergyField β h u).measurable hE_inv
  unfold periodicMeasureField
  rw [Measure.map_map hmeas_sC hmeas_t2c]
  have hcomp : shiftSite z ∘ torusToConfig (d := d) (n := n) (L := L) = torusToConfig ∘ shiftT := by
    funext σ x
    change σ (fun i => ((x i + z i : ℤ) : ZMod L)) = σ ((fun i => (x i : ZMod L)) + zT)
    congr 1
    funext i
    simp [zT, Pi.add_apply]
  rw [hcomp, ← Measure.map_map hmeas_t2c hmeas_sT, htorus_inv]

/-- Partition function of the periodic torus `(ℤ/Lℤ)^d` with field `h`. -/
private def torusPartitionField (d n L : ℕ) [NeZero L] (β h : ℝ) (u : Spin n) : ℝ :=
  ∫ σ : TorusSite d L → Spin n, Real.exp (torusEnergyField β h u σ)
    ∂(Measure.pi (fun _ : TorusSite d L => uniformSpin n))

private lemma torusPartitionField_pos (d n L : ℕ) [NeZero L] [NeZero n] (β h : ℝ) (u : Spin n) :
    0 < torusPartitionField d n L β h u := by
  unfold torusPartitionField
  have : IsProbabilityMeasure (Measure.pi (fun _ : TorusSite d L => uniformSpin n)) := inferInstance
  exact integral_exp_pos
    ((Real.continuous_exp.comp (continuous_torusEnergyField β h u)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

/-- Comparison between periodic torus log-partition function on `(ℤ/(2k+1)ℤ)^d` and free-boundary
log-partition function on `box k`. -/
private lemma abs_torusPressure_sub_free (d n k : ℕ) [NeZero d] [NeZero n]
    (β h : ℝ) (hβ : 0 ≤ β) (u : Spin n) (hk : 1 ≤ k) :
    let L := 2 * k + 1
    haveI : NeZero L := ⟨by omega⟩
    |((L ^ d : ℕ) : ℝ)⁻¹ * Real.log (torusPartitionField d n L β h u) -
     ((box (d := d) k).card : ℝ)⁻¹ * Real.log (freePartition d n β h u k)| ≤
      (2 * (d : ℝ) * β) / (2 * (k : ℝ) + 1) := by
  set L : ℕ := 2 * k + 1
  have : NeZero L := ⟨by omega⟩
  have hL3 : 3 ≤ L := by omega
  let red : Site d → TorusSite d L := fun x i => (x i : ZMod L)
  have hred_inj : Set.InjOn red (box (d := d) k : Set (Site d)) := by
    intro x hx y hy hxy
    ext i
    have hx' := mem_box_iff.mp hx i
    have hy' := mem_box_iff.mp hy i
    have hi := congrFun hxy i
    change ((x i : ℤ) : ZMod L) = ((y i : ℤ) : ZMod L) at hi
    have hdvd : (L : ℤ) ∣ (x i - y i) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact sub_eq_zero.mpr hi
    rcases hdvd with ⟨q, hq⟩
    have habs : (x i - y i).natAbs < L := by omega
    have hq0 : q = 0 := by
      by_contra hqne
      have h1 : 1 ≤ q.natAbs := Int.natAbs_pos.mpr hqne
      have h2 : L ≤ (x i - y i).natAbs := by
        rw [hq, Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.le_mul_of_pos_right L h1
      omega
    have hsub0 : x i - y i = 0 := by rw [hq, hq0, mul_zero]
    omega
  -- Bijection `e : box k ≃ TorusSite d L`
  have hcard_eq : Fintype.card (box (d := d) k) = Fintype.card (TorusSite d L) := by
    rw [Fintype.card_coe, box_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  let e : box (d := d) k ≃ TorusSite d L :=
    Equiv.ofBijective (fun x => red x.1)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun x y hxy => Subtype.ext (hred_inj x.2 y.2 hxy), hcard_eq⟩)
  let em : (TorusSite d L → Spin n) ≃ᵐ (box (d := d) k → Spin n) :=
    { toFun := fun σ x => σ (e x)
      invFun := fun τ y => τ (e.symm y)
      left_inv := fun σ => by funext y; simp
      right_inv := fun τ => by funext x; simp
      measurable_toFun := measurable_pi_iff.mpr fun x => measurable_pi_apply (e x)
      measurable_invFun := measurable_pi_iff.mpr fun y => measurable_pi_apply (e.symm y) }
  have hmap : (Measure.pi (fun _ : TorusSite d L => uniformSpin n)).map em =
      refMeasure (box (d := d) k) n := by
    symm
    unfold refMeasure
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply em.measurable (MeasurableSet.univ_pi hs)]
    have hpre : em ⁻¹' Set.univ.pi s = Set.univ.pi (fun y => s (e.symm y)) := by
      ext σ
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, em]
      constructor
      · intro h y; simpa using h (e.symm y)
      · intro h x; simpa using h (e x)
    rw [hpre, Measure.pi_pi]
    exact (Equiv.prod_comp e (fun y => uniformSpin n (s (e.symm y)))).symm.trans
      (Fintype.prod_congr _ _ fun x => by simp)
  -- Image of `internalEdges (box k)` under `Sym2.map red` is a subset of `torusEdges d L`
  let E_intT : Finset (Sym2 (TorusSite d L)) := (internalEdges (box (d := d) k)).image (Sym2.map red)
  have hred_step : ∀ (x : Site d) (i : Fin d),
      red (x + unitStep i) = red x + torusUnitStep i ∧
      red (x - unitStep i) = red x - torusUnitStep i := by
    intro x i
    constructor <;> funext j <;> simp [red, unitStep, torusUnitStep]
  have hE_intT_sub : E_intT ⊆ torusEdges d L := by
    intro edge hedge
    rcases Finset.mem_image.mp hedge with ⟨e', he', rfl⟩
    rcases Finset.mem_filter.mp he' with ⟨htouch, _⟩
    rcases Finset.mem_biUnion.mp htouch with ⟨x, _, hye⟩
    rcases Finset.mem_image.mp hye with ⟨y, hy, rfl⟩
    rcases Finset.mem_biUnion.mp hy with ⟨i, _, hyi⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hyi
    refine Finset.mem_biUnion.mpr ⟨red x, Finset.mem_univ _, Finset.mem_image.mpr ⟨red y, ?_, rfl⟩⟩
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
    rcases hyi with rfl | rfl
    · simp [(hred_step x i).1]
    · simp [(hred_step x i).2]
  have hE_rem_sub : torusEdges d L \ E_intT ⊆ (boundaryEdges (box (d := d) k)).image (Sym2.map red) := by
    intro edge hedge
    rcases Finset.mem_sdiff.mp hedge with ⟨htorus, hnotInt⟩
    rcases Finset.mem_biUnion.mp htorus with ⟨u, _, hve⟩
    rcases Finset.mem_image.mp hve with ⟨v, hv, rfl⟩
    rcases Finset.mem_biUnion.mp hv with ⟨i, _, hvi⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvi
    let x := (e.symm u).1
    have hx : x ∈ box (d := d) k := (e.symm u).2
    have hredx : red x = u := e.apply_symm_apply u
    rcases hvi with rfl | rfl
    · refine Finset.mem_image.mpr ⟨s(x, x + unitStep i), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr
          ⟨x + unitStep i, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_insert_self _ _⟩, rfl⟩⟩, ?_⟩
        intro hall
        apply hnotInt
        refine Finset.mem_image.mpr ⟨s(x, x + unitStep i), Finset.mem_filter.mpr ⟨
          Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr
            ⟨x + unitStep i, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_insert_self _ _⟩, rfl⟩⟩,
          hall⟩, ?_⟩
        change s(red x, red (x + unitStep i)) = s(u, u + torusUnitStep i)
        rw [(hred_step x i).1, hredx]
      · change s(red x, red (x + unitStep i)) = s(u, u + torusUnitStep i)
        rw [(hred_step x i).1, hredx]
    · refine Finset.mem_image.mpr ⟨s(x, x - unitStep i), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr
          ⟨x - unitStep i, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
            Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩, rfl⟩⟩, ?_⟩
        intro hall
        apply hnotInt
        refine Finset.mem_image.mpr ⟨s(x, x - unitStep i), Finset.mem_filter.mpr ⟨
          Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr
            ⟨x - unitStep i, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
              Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩, rfl⟩⟩,
          hall⟩, ?_⟩
        change s(red x, red (x - unitStep i)) = s(u, u - torusUnitStep i)
        rw [(hred_step x i).2, hredx]
      · change s(red x, red (x - unitStep i)) = s(u, u - torusUnitStep i)
        rw [(hred_step x i).2, hredx]
  have hE_inj : Set.InjOn (Sym2.map red) (internalEdges (box (d := d) k) : Set (Sym2 (Site d))) := by
    intro e₁ he₁ e₂ he₂ heq
    induction e₁ using Sym2.ind with
    | _ a b =>
      induction e₂ using Sym2.ind with
      | _ c g =>
        change s(red a, red b) = s(red c, red g) at heq
        rw [Sym2.eq_iff] at heq
        have ha : a ∈ box (d := d) k := (Finset.mem_filter.mp he₁).2 a (Sym2.mem_mk_left _ _)
        have hb : b ∈ box (d := d) k := (Finset.mem_filter.mp he₁).2 b (Sym2.mem_mk_right _ _)
        have hc : c ∈ box (d := d) k := (Finset.mem_filter.mp he₂).2 c (Sym2.mem_mk_left _ _)
        have hg : g ∈ box (d := d) k := (Finset.mem_filter.mp he₂).2 g (Sym2.mem_mk_right _ _)
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hred_inj ha hc h1, hred_inj hb hg h2]
        · rw [hred_inj ha hg h1, hred_inj hb hc h2, Sym2.eq_swap]
  set Cbd : ℝ := β * ((boundaryEdges (box (d := d) k)).card : ℝ)
  have hH_diff : ∀ σ : TorusSite d L → Spin n,
      |torusEnergyField β h u σ - freeHamiltonian β h u (box (d := d) k) (em σ)| ≤ Cbd := by
    intro σ
    have hfield : (∑ x : TorusSite d L, spinDot u (σ x)) =
        ∑ x : box (d := d) k, spinDot u (em σ x) :=
      (Equiv.sum_comp e (fun y => spinDot u (σ y))).symm
    have hedge_int :
        ∑ edge ∈ E_intT, Sym2.lift ⟨fun x y => spinDot (σ x) (σ y), fun _ _ => spinDot_symm _ _⟩ edge =
        ∑ edge ∈ internalEdges (box (d := d) k),
          Sym2.lift ⟨freeEdgeDot (box (d := d) k) (em σ), freeEdgeDot_symm _ _⟩ edge := by
      rw [Finset.sum_image hE_inj]
      refine Finset.sum_congr rfl fun edge hedge => ?_
      induction edge using Sym2.ind with
      | _ x y =>
        have hx : x ∈ box (d := d) k := (Finset.mem_filter.mp hedge).2 x (Sym2.mem_mk_left _ _)
        have hy : y ∈ box (d := d) k := (Finset.mem_filter.mp hedge).2 y (Sym2.mem_mk_right _ _)
        change Sym2.lift ⟨fun x y => spinDot (σ x) (σ y), _⟩ s(red x, red y) =
          Sym2.lift ⟨freeEdgeDot (box (d := d) k) (em σ), _⟩ s(x, y)
        simp only [Sym2.lift_mk, freeEdgeDot, hx, hy, ↓reduceDIte]
        rfl
    have heq : torusEnergyField β h u σ - freeHamiltonian β h u (box (d := d) k) (em σ) =
        β * ∑ edge ∈ torusEdges d L \ E_intT,
          Sym2.lift ⟨fun x y => spinDot (σ x) (σ y), fun _ _ => spinDot_symm _ _⟩ edge := by
      unfold torusEnergyField torusEnergy freeHamiltonian
      rw [hfield, ← Finset.sum_sdiff hE_intT_sub, hedge_int]
      ring
    rw [heq, abs_mul, abs_of_nonneg hβ]
    refine mul_le_mul_of_nonneg_left ?_ hβ
    calc |∑ edge ∈ torusEdges d L \ E_intT,
            Sym2.lift ⟨fun x y => spinDot (σ x) (σ y), fun _ _ => spinDot_symm _ _⟩ edge|
        ≤ ∑ edge ∈ torusEdges d L \ E_intT,
            |Sym2.lift ⟨fun x y => spinDot (σ x) (σ y), fun _ _ => spinDot_symm _ _⟩ edge| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _edge ∈ torusEdges d L \ E_intT, (1 : ℝ) := by
          refine Finset.sum_le_sum fun edge _ => ?_
          induction edge using Sym2.ind with
          | _ x y => exact abs_spinDot_le_one _ _
      _ = ((torusEdges d L \ E_intT).card : ℝ) := by simp
      _ ≤ (((boundaryEdges (box (d := d) k)).image (Sym2.map red)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hE_rem_sub
      _ ≤ ((boundaryEdges (box (d := d) k)).card : ℝ) := by
          exact_mod_cast Finset.card_image_le
  have hfree_rew : freePartition d n β h u k =
      ∫ σ : TorusSite d L → Spin n, Real.exp (freeHamiltonian β h u (box (d := d) k) (em σ))
        ∂(Measure.pi (fun _ : TorusSite d L => uniformSpin n)) := by
    unfold freePartition
    rw [← hmap, integral_map (f := fun τ : box (d := d) k → Spin n =>
      Real.exp (freeHamiltonian β h u (box (d := d) k) τ)) em.measurable.aemeasurable
      (Real.continuous_exp.comp (continuous_freeHamiltonian β h u (box (d := d) k))).aestronglyMeasurable]
  have hintT : Integrable (fun σ : TorusSite d L → Spin n => Real.exp (torusEnergyField β h u σ))
      (Measure.pi (fun _ : TorusSite d L => uniformSpin n)) :=
    (Real.continuous_exp.comp (continuous_torusEnergyField β h u)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hintF : Integrable (fun σ : TorusSite d L → Spin n =>
      Real.exp (freeHamiltonian β h u (box (d := d) k) (em σ)))
      (Measure.pi (fun _ : TorusSite d L => uniformSpin n)) :=
    (Real.continuous_exp.comp ((continuous_freeHamiltonian β h u (box (d := d) k)).comp
      (continuous_pi fun x => continuous_apply (e x)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hhi : torusPartitionField d n L β h u ≤ Real.exp Cbd * freePartition d n β h u k := by
    unfold torusPartitionField
    rw [hfree_rew, ← integral_const_mul]
    refine integral_mono hintT (hintF.const_mul _) fun σ => ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hH_diff σ)).2])
  have hlo : Real.exp (-Cbd) * freePartition d n β h u k ≤ torusPartitionField d n L β h u := by
    unfold torusPartitionField
    rw [hfree_rew, ← integral_const_mul]
    refine integral_mono (hintF.const_mul _) hintT fun σ => ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hH_diff σ)).1])
  have hlog_hi : Real.log (torusPartitionField d n L β h u) - Real.log (freePartition d n β h u k) ≤ Cbd := by
    have h1 := Real.log_le_log (torusPartitionField_pos d n L β h u) hhi
    rw [Real.log_mul (Real.exp_pos _).ne' (freePartition_pos d n β h u k).ne', Real.log_exp] at h1
    linarith
  have hlog_lo : -Cbd ≤ Real.log (torusPartitionField d n L β h u) - Real.log (freePartition d n β h u k) := by
    have h1 := Real.log_le_log (mul_pos (Real.exp_pos _) (freePartition_pos d n β h u k)) hlo
    rw [Real.log_mul (Real.exp_pos _).ne' (freePartition_pos d n β h u k).ne', Real.log_exp] at h1
    linarith
  have hcard : ((L ^ d : ℕ) : ℝ) = ((box (d := d) k).card : ℝ) := by
    rw [box_card]
  have hBpos : (0 : ℝ) < ((box (d := d) k).card : ℝ) := Nat.cast_pos.mpr (box_card_pos d k)
  dsimp only
  change |((L ^ d : ℕ) : ℝ)⁻¹ * Real.log (torusPartitionField d n L β h u) -
    ((box (d := d) k).card : ℝ)⁻¹ * Real.log (freePartition d n β h u k)| ≤ _
  rw [hcard, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hBpos)]
  calc ((box (d := d) k).card : ℝ)⁻¹ *
        |Real.log (torusPartitionField d n L β h u) - Real.log (freePartition d n β h u k)|
      ≤ ((box (d := d) k).card : ℝ)⁻¹ * Cbd :=
        mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hlog_lo, hlog_hi⟩) (inv_pos.mpr hBpos).le
    _ = β * (((boundaryEdges (box (d := d) k)).card : ℝ) / ((box (d := d) k).card : ℝ)) := by
        dsimp [Cbd]; ring
    _ ≤ β * ((2 * (d : ℝ)) / (2 * (k : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (boundaryEdges_box_div_card_le d k) hβ
    _ = (2 * (d : ℝ) * β) / (2 * (k : ℝ) + 1) := by ring

/-- Lower bound on single-site magnetization of `periodicMeasureField` via Jensen. -/
private lemma periodicMeasureField_mag_ge (d n L : ℕ) [NeZero L] [NeZero n]
    (β h : ℝ) (hh : 0 < h) (u : Spin n) :
    (((L ^ d : ℕ) : ℝ)⁻¹ * Real.log (torusPartitionField d n L β h u) -
     ((L ^ d : ℕ) : ℝ)⁻¹ * Real.log (torusPartitionField d n L β 0 u)) / h ≤
    ∫ ω, spinDot u (ω 0) ∂(periodicMeasureField d n L β h u) := by
  let μ_T : Measure (TorusSite d L → Spin n) := Measure.pi (fun _ : TorusSite d L => uniformSpin n)
  let Mfn : (TorusSite d L → Spin n) → ℝ := fun σ => -h * ∑ x : TorusSite d L, spinDot u (σ x)
  have hMcont : Continuous Mfn :=
    continuous_const.mul (continuous_finsetSum _ fun x _ =>
      Continuous.inner continuous_const (continuous_subtype_val.comp (continuous_apply x)))
  have hj := integral_le_log_integral_exp (torusSpinLawField d n L β h u) Mfn
    (hMcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((Real.continuous_exp.comp hMcont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  -- Evaluate `∫ exp(Mfn) ∂(torusSpinLawField β h) = Z_per(β, 0) / Z_per(β, h)`
  have hratio : ∫ σ : TorusSite d L → Spin n, Real.exp (Mfn σ) ∂(torusSpinLawField d n L β h u) =
      torusPartitionField d n L β 0 u / torusPartitionField d n L β h u := by
    unfold torusSpinLawField torusPartitionField
    rw [integral_tilted_eq_div _ _ _ (continuous_torusEnergyField β h u).measurable]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    dsimp only
    rw [← Real.exp_add]
    apply congrArg Real.exp
    unfold torusEnergyField Mfn
    ring
  rw [hratio, Real.log_div (torusPartitionField_pos d n L β 0 u).ne'
    (torusPartitionField_pos d n L β h u).ne'] at hj
  -- Evaluate `∫ Mfn ∂(torusSpinLawField) = -h * L^d * ∫ spinDot u (ω 0) ∂(periodicMeasureField)`
  have hstat := periodicMeasureField_isStationary d n L β h u
  have hmeas_t2c : Measurable (torusToConfig (d := d) (n := n) (L := L)) :=
    measurable_pi_iff.mpr fun x => measurable_pi_apply (fun i => (x i : ZMod L))
  have hlhs : ∫ σ : TorusSite d L → Spin n, Mfn σ ∂(torusSpinLawField d n L β h u) =
      -h * ((L ^ d : ℕ) : ℝ) * ∫ ω, spinDot u (ω 0) ∂(periodicMeasureField d n L β h u) := by
    dsimp only [Mfn]
    rw [integral_const_mul, integral_finsetSum]
    · have heach : ∀ x : TorusSite d L,
          ∫ σ, spinDot u (σ x) ∂(torusSpinLawField d n L β h u) =
            ∫ ω, spinDot u (ω 0) ∂(periodicMeasureField d n L β h u) := by
        intro x
        let z : Site d := fun i => ((x i).val : ℤ)
        have hz_mod : (fun i => (z i : ZMod L)) = x := by
          funext i; simp [z]
        have hmeas_s : Measurable (shiftSite (d := d) (n := n) z) :=
          measurable_pi_iff.mpr fun y => measurable_pi_apply (y + z)
        have hcont0 : Continuous (fun ω : Config d n => spinDot u (ω 0)) :=
          Continuous.inner continuous_const (continuous_subtype_val.comp (continuous_apply 0))
        conv_rhs => rw [← hstat z]
        unfold periodicMeasureField
        rw [integral_map (f := fun ω : Config d n => spinDot u (ω 0))
            hmeas_s.aemeasurable hcont0.aestronglyMeasurable,
          integral_map (f := fun ω : Config d n => spinDot u (shiftSite z ω 0))
            hmeas_t2c.aemeasurable
            (hcont0.comp (continuous_pi fun y => continuous_apply (y + z))).aestronglyMeasurable]
        refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
        simp only [shiftSite, torusToConfig, zero_add, hz_mod]
      simp_rw [heach]
      simp [Finset.sum_const, ZMod.card, Fintype.card_fin, mul_assoc]
    · intro x _
      exact (Continuous.inner continuous_const
        (continuous_subtype_val.comp (continuous_apply x))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [hlhs] at hj
  have hLd_pos : (0 : ℝ) < ((L ^ d : ℕ) : ℝ) := by
    have : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
    positivity
  rw [div_le_iff₀ hh]
  have h1 : Real.log (torusPartitionField d n L β h u) - Real.log (torusPartitionField d n L β 0 u) ≤
      h * ((L ^ d : ℕ) : ℝ) * ∫ ω, spinDot u (ω 0) ∂(periodicMeasureField d n L β h u) := by
    linarith
  have hdiv := div_le_div_of_nonneg_right h1 hLd_pos.le
  rw [sub_div] at hdiv
  have hr : h * ((L ^ d : ℕ) : ℝ) * (∫ ω, spinDot u (ω 0) ∂(periodicMeasureField d n L β h u)) /
      ((L ^ d : ℕ) : ℝ) = (∫ ω, spinDot u (ω 0) ∂(periodicMeasureField d n L β h u)) * h := by
    field_simp [hLd_pos.ne']
  rw [hr] at hdiv
  simpa only [inv_mul_eq_div] using hdiv

private lemma continuous_hamiltonian_glue {d n : ℕ} (β h : ℝ) (u : Spin n)
    (Λ : Finset (Site d)) (ω : Config d n) :
    Continuous (fun σ : Λ → Spin n => hamiltonian β h u Λ (glue Λ σ ω)) := by
  unfold hamiltonian fieldEnergy
  refine (continuous_edgeEnergy_glue β Λ ω).add ?_
  refine continuous_const.mul (continuous_finsetSum _ fun x _ => ?_)
  exact Continuous.inner continuous_const
    (continuous_subtype_val.comp ((continuous_apply x).comp (continuous_glue Λ ω)))

private instance finiteGibbsInterior_isProbabilityMeasure {d n : ℕ} [NeZero n]
    (β h : ℝ) (u : Spin n) (Λ : Finset (Site d)) (ω : Config d n) :
    IsProbabilityMeasure (finiteGibbsInterior β h u Λ ω) := by
  unfold finiteGibbsInterior
  exact isProbabilityMeasure_tilted
    ((Real.continuous_exp.comp (continuous_hamiltonian_glue β h u Λ ω)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

private instance gibbsKernel_isProbabilityMeasure {d n : ℕ} [NeZero n]
    (β h : ℝ) (u : Spin n) (Λ : Finset (Site d)) (ω : Config d n) :
    IsProbabilityMeasure (gibbsKernel β h u Λ ω) := by
  unfold gibbsKernel
  refine ⟨?_⟩
  rw [Measure.map_apply (continuous_glue Λ ω).measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

private lemma continuous_gibbsKernel_integral {d n : ℕ} [NeZero n]
    (β h : ℝ) (u : Spin n) (Λ Δ : Finset (Site d)) (F : (Δ → Spin n) → ℝ) (hF : Continuous F) :
    Continuous (fun ω : Config d n => ∫ ω', F (Δ.restrict ω') ∂(gibbsKernel β h u Λ ω)) := by
  have hcont_Frest : Continuous (fun ω : Config d n => F (Δ.restrict ω)) :=
    hF.comp (continuous_pi fun x => continuous_apply x.1)
  have hcont_glue2 : Continuous (fun p : Config d n × (Λ → Spin n) => glue Λ p.2 p.1) := by
    refine continuous_pi fun x => ?_
    unfold glue
    by_cases hx : x ∈ Λ
    · simp only [hx, ↓reduceDIte]; exact (continuous_apply (⟨x, hx⟩ : Λ)).comp continuous_snd
    · simp only [hx, ↓reduceDIte]; exact (continuous_apply x).comp continuous_fst
  let Efn : Config d n × (Λ → Spin n) → ℝ := fun p =>
    Real.exp (hamiltonian β h u Λ (glue Λ p.2 p.1))
  have hcont_E : Continuous Efn := by
    refine Real.continuous_exp.comp (Continuous.add ?_ ?_)
    · refine continuous_const.mul (continuous_finsetSum _ fun e _ => ?_)
      induction e using Sym2.ind with
      | _ x y =>
        exact Continuous.inner
          (continuous_subtype_val.comp ((continuous_apply x).comp hcont_glue2))
          (continuous_subtype_val.comp ((continuous_apply y).comp hcont_glue2))
    · refine continuous_const.mul (continuous_finsetSum _ fun x _ => ?_)
      exact Continuous.inner continuous_const
        (continuous_subtype_val.comp ((continuous_apply x).comp hcont_glue2))
  let Nfn : Config d n × (Λ → Spin n) → ℝ := fun p => Efn p * F (Δ.restrict (glue Λ p.2 p.1))
  have hcont_N : Continuous Nfn := hcont_E.mul (hcont_Frest.comp hcont_glue2)
  have hrew : (fun ω : Config d n => ∫ ω', F (Δ.restrict ω') ∂(gibbsKernel β h u Λ ω)) =
      fun ω => (∫ σ : Λ → Spin n, Nfn (ω, σ) ∂(refMeasure Λ n)) /
        (∫ σ : Λ → Spin n, Efn (ω, σ) ∂(refMeasure Λ n)) := by
    funext ω
    unfold gibbsKernel finiteGibbsInterior
    rw [integral_map (continuous_glue Λ ω).measurable.aemeasurable hcont_Frest.aestronglyMeasurable,
      Measure.tilted, integral_withDensity_eq_integral_toReal_smul]
    · have hnn : ∀ σ : Λ → Spin n, 0 ≤ Real.exp (hamiltonian β h u Λ (glue Λ σ ω)) /
          ∫ σ' : Λ → Spin n, Real.exp (hamiltonian β h u Λ (glue Λ σ' ω)) ∂(refMeasure Λ n) :=
        fun _ => div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (Real.exp_pos _).le)
      simp_rw [fun σ => ENNReal.toReal_ofReal (hnn σ), smul_eq_mul, div_mul_eq_mul_div, integral_div]
      rfl
    · exact ((Real.continuous_exp.comp (continuous_hamiltonian_glue β h u Λ ω)).measurable.div_const _).ennreal_ofReal
    · exact Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [hrew]
  obtain ⟨CN, hCN⟩ := isCompact_univ.exists_bound_of_continuousOn hcont_N.continuousOn
  obtain ⟨CE, hCE⟩ := isCompact_univ.exists_bound_of_continuousOn hcont_E.continuousOn
  refine Continuous.div
    (continuous_of_dominated (F := fun ω σ => Nfn (ω, σ))
      (fun ω => (hcont_N.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun ω => Eventually.of_forall fun σ => hCN (ω, σ) (Set.mem_univ _))
      (integrable_const CN)
      (Eventually.of_forall fun σ => hcont_N.comp (continuous_id.prodMk continuous_const)))
    (continuous_of_dominated (F := fun ω σ => Efn (ω, σ))
      (fun ω => (hcont_E.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun ω => Eventually.of_forall fun σ => hCE (ω, σ) (Set.mem_univ _))
      (integrable_const CE)
      (Eventually.of_forall fun σ => hcont_E.comp (continuous_id.prodMk continuous_const)))
    fun ω => ne_of_gt (integral_exp_pos
      ((Real.continuous_exp.comp (continuous_hamiltonian_glue β h u Λ ω)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)))

/-- Exact finite-volume Gibbs identity for `periodicMeasureField` on a box `Λ` embedded deeply
enough inside the torus `(ℤ/Lℤ)^d`. -/
private lemma periodicMeasureField_gibbs_eq {d n L : ℕ} [NeZero L] [NeZero n]
    (β h : ℝ) (u : Spin n) (Λ Δ : Finset (Site d)) (hΛΔ : Λ ⊆ Δ)
    (f : (Δ → Spin n) → ℝ) (hf : Continuous f)
    (hL : 2 * ((Δ ∪ Λ.biUnion nnNeighbors).sup linfNorm + 2) < L) :
    ∫ ω, f (Δ.restrict ω) ∂(periodicMeasureField d n L β h u) =
      ∫ ω, (∫ ω', f (Δ.restrict ω') ∂(gibbsKernel β h u Λ ω))
        ∂(periodicMeasureField d n L β h u) := by
  let Γ : Finset (Site d) := Δ ∪ Λ.biUnion nnNeighbors
  let M : ℕ := Γ.sup linfNorm
  let red : Site d → TorusSite d L := fun x i => (x i : ZMod L)
  have hred_inj : Set.InjOn red (Γ : Set (Site d)) := by
    intro x hx y hy hxy
    ext i
    have hi := congrFun hxy i
    change ((x i : ℤ) : ZMod L) = ((y i : ℤ) : ZMod L) at hi
    have hx_le : (x i).natAbs ≤ M :=
      (Finset.le_sup (f := fun j : Fin d => (x j).natAbs) (Finset.mem_univ i)).trans
        (Finset.le_sup (f := linfNorm) hx)
    have hy_le : (y i).natAbs ≤ M :=
      (Finset.le_sup (f := fun j : Fin d => (y j).natAbs) (Finset.mem_univ i)).trans
        (Finset.le_sup (f := linfNorm) hy)
    have hdvd : (L : ℤ) ∣ (x i - y i) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact sub_eq_zero.mpr hi
    have habs : (x i - y i).natAbs < L := by
      have hM : M = (Δ ∪ Λ.biUnion nnNeighbors).sup linfNorm := rfl
      have : (x i - y i).natAbs ≤ (x i).natAbs + (y i).natAbs := by omega
      omega
    rcases hdvd with ⟨q, hq⟩
    have hq0 : q = 0 := by
      by_contra hqne
      have h1 : 1 ≤ q.natAbs := Int.natAbs_pos.mpr hqne
      have h2 : L ≤ (x i - y i).natAbs := by
        rw [hq, Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.le_mul_of_pos_right L h1
      omega
    have hsub0 : x i - y i = 0 := by rw [hq, hq0, mul_zero]
    omega
  have hΛΓ : ∀ x ∈ Λ, x ∈ Γ := fun x hx => Finset.mem_union_left _ (hΛΔ hx)
  have hΔΓ : ∀ x ∈ Δ, x ∈ Γ := fun x hx => Finset.mem_union_left _ hx
  have hnbΓ : ∀ x ∈ Λ, ∀ y ∈ nnNeighbors x, y ∈ Γ := fun x hx y hy =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hx, hy⟩)
  let S : Finset (TorusSite d L) := Λ.image red
  let eS : Λ ≃ S := Equiv.ofBijective
    (fun x => ⟨red x.1, Finset.mem_image_of_mem red x.2⟩)
    ⟨fun x y hxy => Subtype.ext (hred_inj (hΛΓ x.1 x.2) (hΛΓ y.1 y.2) (congrArg Subtype.val hxy)),
     fun ⟨y, hy⟩ => by
       rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
       exact ⟨⟨x, hx⟩, rfl⟩⟩
  let em : (TorusSite d L → Spin n) ≃ᵐ
      (Λ → Spin n) × ({t : TorusSite d L // t ∉ S} → Spin n) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : TorusSite d L => Spin n)
      (fun t : TorusSite d L => t ∈ S)).trans
      ((MeasurableEquiv.piCongrLeft (fun _ : Λ => Spin n) eS.symm).prodCongr
        (MeasurableEquiv.refl _))
  let μ_T : Measure (TorusSite d L → Spin n) :=
    Measure.pi (fun _ : TorusSite d L => uniformSpin n)
  let μ_out : Measure ({t : TorusSite d L // t ∉ S} → Spin n) :=
    Measure.pi (fun _ : {t : TorusSite d L // t ∉ S} => uniformSpin n)
  have hmap_em : μ_T.map em = (refMeasure Λ n).prod μ_out := by
    have hinv : ((refMeasure Λ n).prod μ_out).map em.symm = μ_T := by
      symm
      refine Measure.pi_eq fun t ht => ?_
      rw [Measure.map_apply em.symm.measurable (MeasurableSet.univ_pi ht)]
      let s₁ : Λ → Set (Spin n) := fun x => t (red x.1)
      let s₂ : {w : TorusSite d L // w ∉ S} → Set (Spin n) := fun y => t y.1
      have hpre : em.symm ⁻¹' Set.univ.pi t = Set.univ.pi s₁ ×ˢ Set.univ.pi s₂ := by
        ext ⟨σ, τ⟩
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod, s₁, s₂]
        constructor
        · intro hall
          refine ⟨fun x => ?_, fun y => ?_⟩
          · have := hall (red x.1)
            have hmem : red x.1 ∈ S := Finset.mem_image_of_mem red x.2
            have heval : em.symm (σ, τ) (red x.1) = σ x := by
              change (if h' : red x.1 ∈ S then σ (eS.symm ⟨red x.1, h'⟩) else τ ⟨red x.1, h'⟩) = σ x
              simp only [hmem, ↓reduceDIte]
              have : eS.symm ⟨red x.1, hmem⟩ = x := eS.symm_apply_apply x
              rw [this]
            rwa [heval] at this
          · have := hall y.1
            have heval : em.symm (σ, τ) y.1 = τ y := by
              change (if h' : y.1 ∈ S then σ (eS.symm ⟨y.1, h'⟩) else τ ⟨y.1, h'⟩) = τ y
              simp only [y.2, ↓reduceDIte]
            rwa [heval] at this
        · rintro ⟨h1, h2⟩ w
          by_cases hw : w ∈ S
          · have heval : em.symm (σ, τ) w = σ (eS.symm ⟨w, hw⟩) := by
              change (if h' : w ∈ S then σ (eS.symm ⟨w, h'⟩) else τ ⟨w, h'⟩) = _
              simp [hw]
            rw [heval]
            have hred_eq : red (eS.symm ⟨w, hw⟩).1 = w := congrArg Subtype.val (eS.apply_symm_apply ⟨w, hw⟩)
            have := h1 (eS.symm ⟨w, hw⟩)
            rwa [hred_eq] at this
          · have heval : em.symm (σ, τ) w = τ ⟨w, hw⟩ := by
              change (if h' : w ∈ S then σ (eS.symm ⟨w, h'⟩) else τ ⟨w, h'⟩) = _
              simp [hw]
            rw [heval]
            exact h2 ⟨w, hw⟩
      rw [hpre, Measure.prod_prod]
      unfold refMeasure μ_out
      rw [Measure.pi_pi, Measure.pi_pi]
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun w : TorusSite d L => w ∈ S)
        (fun w => uniformSpin n (t w))]
      congr 1
      convert Equiv.prod_comp eS (fun y : S => uniformSpin n (t y.1))
      rfl
    rw [← hinv, Measure.map_map em.measurable em.symm.measurable]
    simp
  let E_in : Finset (Sym2 (TorusSite d L)) :=
    (torusEdges d L).filter (fun e => ∃ t ∈ S, t ∈ e)
  let E_out : Finset (Sym2 (TorusSite d L)) :=
    (torusEdges d L).filter (fun e => ¬ ∃ t ∈ S, t ∈ e)
  have hred_step : ∀ (x : Site d) (i : Fin d),
      red (x + unitStep i) = red x + torusUnitStep i ∧
      red (x - unitStep i) = red x - torusUnitStep i := by
    intro x i
    constructor <;> funext j <;> simp [red, unitStep, torusUnitStep]
  have hE_in_eq : (touchingEdges Λ).image (Sym2.map red) = E_in := by
    ext e
    simp only [Finset.mem_image, touchingEdges, Finset.mem_biUnion, nnNeighbors, Finset.mem_insert,
      Finset.mem_singleton, E_in, Finset.mem_filter, torusEdges, torusNeighbors, Finset.mem_univ,
      true_and, S]
    constructor
    · rintro ⟨e', ⟨x, hxΛ, y, ⟨i, rfl | rfl⟩, rfl⟩, rfl⟩
      · refine ⟨⟨red x, red (x + unitStep i), ⟨i, Or.inl (hred_step x i).1⟩, rfl⟩,
          ⟨red x, ⟨x, hxΛ, rfl⟩, Sym2.mem_mk_left _ _⟩⟩
      · refine ⟨⟨red x, red (x - unitStep i), ⟨i, Or.inr (hred_step x i).2⟩, rfl⟩,
          ⟨red x, ⟨x, hxΛ, rfl⟩, Sym2.mem_mk_left _ _⟩⟩
    · rintro ⟨⟨w, v, ⟨i, hvw | hvw⟩, rfl⟩, ⟨t, ⟨x, hxΛ, rfl⟩, hte⟩⟩
      · rcases Sym2.mem_iff.mp hte with rfl | rfl
        · refine ⟨s(x, x + unitStep i), ⟨x, hxΛ, x + unitStep i, ⟨i, Or.inl rfl⟩, rfl⟩, ?_⟩
          change s(red x, red (x + unitStep i)) = s(red x, v)
          rw [hvw, (hred_step x i).1]
        · have hw : w = red (x - unitStep i) := by
            have : w = red x - torusUnitStep i := eq_sub_of_add_eq hvw.symm
            rw [this, (hred_step x i).2]
          refine ⟨s(x, x - unitStep i), ⟨x, hxΛ, x - unitStep i, ⟨i, Or.inr rfl⟩, rfl⟩, ?_⟩
          change s(red x, red (x - unitStep i)) = s(w, red x)
          rw [← hw, Sym2.eq_swap]
      · rcases Sym2.mem_iff.mp hte with rfl | rfl
        · refine ⟨s(x, x - unitStep i), ⟨x, hxΛ, x - unitStep i, ⟨i, Or.inr rfl⟩, rfl⟩, ?_⟩
          change s(red x, red (x - unitStep i)) = s(red x, v)
          rw [hvw, (hred_step x i).2]
        · have hw : w = red (x + unitStep i) := by
            have : w = red x + torusUnitStep i := eq_add_of_sub_eq hvw.symm
            rw [this, (hred_step x i).1]
          refine ⟨s(x, x + unitStep i), ⟨x, hxΛ, x + unitStep i, ⟨i, Or.inl rfl⟩, rfl⟩, ?_⟩
          change s(red x, red (x + unitStep i)) = s(w, red x)
          rw [← hw, Sym2.eq_swap]
  have hmemΓ_touch : ∀ e ∈ touchingEdges Λ, ∀ v ∈ e, v ∈ Γ := by
    intro e he v hv
    rcases Finset.mem_biUnion.mp he with ⟨x0, hxΛ, hye⟩
    rcases Finset.mem_image.mp hye with ⟨y0, hy0, rfl⟩
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact hΛΓ _ hxΛ
    · exact hnbΓ _ hxΛ _ hy0
  have hmap_inj : Set.InjOn (Sym2.map red) (touchingEdges Λ : Set (Sym2 (Site d))) := by
    intro e₁ he₁ e₂ he₂ heq
    induction e₁ using Sym2.ind with
    | _ a b =>
      induction e₂ using Sym2.ind with
      | _ c g =>
        change s(red a, red b) = s(red c, red g) at heq
        rw [Sym2.eq_iff] at heq
        have ha : a ∈ Γ := hmemΓ_touch _ he₁ a (Sym2.mem_mk_left _ _)
        have hb : b ∈ Γ := hmemΓ_touch _ he₁ b (Sym2.mem_mk_right _ _)
        have hc : c ∈ Γ := hmemΓ_touch _ he₂ c (Sym2.mem_mk_left _ _)
        have hg : g ∈ Γ := hmemΓ_touch _ he₂ g (Sym2.mem_mk_right _ _)
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hred_inj ha hc h1, hred_inj hb hg h2]
        · rw [hred_inj ha hg h1, hred_inj hb hc h2, Sym2.eq_swap]
  have hspin_ne : Nonempty (Spin n) := by
    refine ⟨⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ (1 : ℝ), ?_⟩⟩
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single, Real.norm_eq_abs, abs_one]
  obtain ⟨s₀⟩ := hspin_ne
  let σ₀ : Λ → Spin n := fun _ => s₀
  let ωOf : ({t : TorusSite d L // t ∉ S} → Spin n) → Config d n :=
    fun τ => torusToConfig (em.symm (σ₀, τ))
  have hagree_Γ : ∀ (σ : Λ → Spin n) (τ : {t : TorusSite d L // t ∉ S} → Spin n)
      (x : Site d), x ∈ Γ →
      torusToConfig (em.symm (σ, τ)) x = glue Λ σ (ωOf τ) x := by
    intro σ τ x hxΓ
    unfold torusToConfig glue ωOf
    by_cases hxΛ : x ∈ Λ
    · simp only [hxΛ, ↓reduceDIte]
      have hmemS : red x ∈ S := Finset.mem_image_of_mem red hxΛ
      change (if h' : red x ∈ S then σ (eS.symm ⟨red x, h'⟩) else τ ⟨red x, h'⟩) = σ ⟨x, hxΛ⟩
      simp only [hmemS, ↓reduceDIte]
      have : eS.symm ⟨red x, hmemS⟩ = ⟨x, hxΛ⟩ := eS.symm_apply_apply ⟨x, hxΛ⟩
      rw [this]
    · simp only [hxΛ, ↓reduceDIte]
      have hnotS : red x ∉ S := by
        intro hmemS
        rcases Finset.mem_image.mp hmemS with ⟨y, hyΛ, hyx⟩
        have hxy : y = x := hred_inj (hΛΓ y hyΛ) hxΓ hyx
        exact hxΛ (hxy ▸ hyΛ)
      change (if h' : red x ∈ S then σ (eS.symm ⟨red x, h'⟩) else τ ⟨red x, h'⟩) =
        (if h' : red x ∈ S then σ₀ (eS.symm ⟨red x, h'⟩) else τ ⟨red x, h'⟩)
      simp [hnotS]
  let Eout : ({t : TorusSite d L // t ∉ S} → Spin n) → ℝ := fun τ =>
    β * ∑ e ∈ E_out,
      Sym2.lift ⟨fun x y => spinDot (em.symm (σ₀, τ) x) (em.symm (σ₀, τ) y),
        fun _ _ => spinDot_symm _ _⟩ e +
    h * ∑ w : {t : TorusSite d L // t ∉ S}, spinDot u (τ w)
  have henergy_split : ∀ (σ : Λ → Spin n) (τ : {t : TorusSite d L // t ∉ S} → Spin n),
      torusEnergyField β h u (em.symm (σ, τ)) =
        hamiltonian β h u Λ (glue Λ σ (ωOf τ)) + Eout τ := by
    intro σ τ
    unfold torusEnergyField torusEnergy hamiltonian edgeEnergy fieldEnergy Eout
    have hedge_split :
        β * ∑ e ∈ torusEdges d L,
          Sym2.lift ⟨fun x y => spinDot (em.symm (σ, τ) x) (em.symm (σ, τ) y),
            fun _ _ => spinDot_symm _ _⟩ e =
        β * ∑ e ∈ touchingEdges Λ,
          Sym2.lift ⟨fun x y => spinDot (glue Λ σ (ωOf τ) x) (glue Λ σ (ωOf τ) y),
            fun _ _ => spinDot_symm _ _⟩ e +
        β * ∑ e ∈ E_out,
          Sym2.lift ⟨fun x y => spinDot (em.symm (σ₀, τ) x) (em.symm (σ₀, τ) y),
            fun _ _ => spinDot_symm _ _⟩ e := by
      have hsum_split := (Finset.sum_filter_add_sum_filter_not (torusEdges d L)
        (fun e => ∃ t ∈ S, t ∈ e)
        (fun e => Sym2.lift ⟨fun x y => spinDot (em.symm (σ, τ) x) (em.symm (σ, τ) y),
          fun _ _ => spinDot_symm _ _⟩ e)).symm
      rw [hsum_split, mul_add]
      congr 1
      · congr 1
        change ∑ e ∈ E_in, _ = _
        rw [← hE_in_eq, Finset.sum_image hmap_inj]
        refine Finset.sum_congr rfl fun e he => ?_
        induction e using Sym2.ind with
        | _ x y =>
          change spinDot (em.symm (σ, τ) (red x)) (em.symm (σ, τ) (red y)) =
            spinDot (glue Λ σ (ωOf τ) x) (glue Λ σ (ωOf τ) y)
          exact congrArg₂ spinDot
            (hagree_Γ σ τ x (hmemΓ_touch _ he x (Sym2.mem_mk_left _ _)))
            (hagree_Γ σ τ y (hmemΓ_touch _ he y (Sym2.mem_mk_right _ _)))
      · congr 1
        refine Finset.sum_congr rfl fun e he => ?_
        have hnotS : ∀ t ∈ e, t ∉ S := fun t ht hS => (Finset.mem_filter.mp he).2 ⟨t, hS, ht⟩
        induction e using Sym2.ind with
        | _ w v =>
          have hw : w ∉ S := hnotS w (Sym2.mem_mk_left _ _)
          have hv : v ∉ S := hnotS v (Sym2.mem_mk_right _ _)
          have h1 : em.symm (σ, τ) w = em.symm (σ₀, τ) w := by
            change (if h' : w ∈ S then _ else τ ⟨w, h'⟩) = (if h' : w ∈ S then _ else τ ⟨w, h'⟩)
            simp [hw]
          have h2 : em.symm (σ, τ) v = em.symm (σ₀, τ) v := by
            change (if h' : v ∈ S then _ else τ ⟨v, h'⟩) = (if h' : v ∈ S then _ else τ ⟨v, h'⟩)
            simp [hv]
          simp only [Sym2.lift_mk, h1, h2]
    have hfield_split :
        ∑ w : TorusSite d L, spinDot u (em.symm (σ, τ) w) =
        (∑ x ∈ Λ, spinDot u (glue Λ σ (ωOf τ) x)) +
        (∑ w : {t : TorusSite d L // t ∉ S}, spinDot u (τ w)) := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun w : TorusSite d L => w ∈ S)]
      congr 1
      · rw [← Finset.sum_coe_sort Λ (fun x => spinDot u (glue Λ σ (ωOf τ) x))]
        convert (Fintype.sum_equiv eS (fun x : Λ => spinDot u (glue Λ σ (ωOf τ) x.1))
          (fun y : S => spinDot u (em.symm (σ, τ) y.1)) fun x => ?_).symm
        have hmemS : red x.1 ∈ S := Finset.mem_image_of_mem red x.2
        have h1 : em.symm (σ, τ) (eS x).1 = σ x := by
          change (if h' : red x.1 ∈ S then σ (eS.symm ⟨red x.1, h'⟩) else τ ⟨red x.1, h'⟩) = σ x
          simp only [hmemS, ↓reduceDIte]
          have : eS.symm ⟨red x.1, hmemS⟩ = x := eS.symm_apply_apply x
          rw [this]
        have h2 : glue Λ σ (ωOf τ) x.1 = σ x := by simp [glue, x.2]
        rw [h1, h2]
      · refine Finset.sum_congr rfl fun w _ => ?_
        have h1 : em.symm (σ, τ) w.1 = τ w := by
          change (if h' : w.1 ∈ S then _ else τ ⟨w.1, h'⟩) = τ w
          simp [w.2]
        rw [h1]
    rw [hedge_split, hfield_split, mul_add]
    ring
  let G : ({t : TorusSite d L // t ∉ S} → Spin n) → ℝ := fun τ =>
    ∫ ω', f (Δ.restrict ω') ∂(gibbsKernel β h u Λ (ωOf τ))
  have hker_indep : ∀ (σ : Λ → Spin n) (τ : {t : TorusSite d L // t ∉ S} → Spin n),
      (∫ ω', f (Δ.restrict ω') ∂(gibbsKernel β h u Λ (torusToConfig (em.symm (σ, τ))))) =
        G τ := by
    intro σ τ
    have hglue_eq : ∀ σ' : Λ → Spin n, ∀ x ∈ Γ,
        glue Λ σ' (torusToConfig (em.symm (σ, τ))) x = glue Λ σ' (ωOf τ) x := by
      intro σ' x hxΓ
      unfold glue
      by_cases hxΛ : x ∈ Λ
      · simp [hxΛ]
      · simp only [hxΛ, ↓reduceDIte]
        have h1 := hagree_Γ σ τ x hxΓ
        unfold glue at h1
        simp only [hxΛ, ↓reduceDIte] at h1
        exact h1
    have hH_eq : ∀ σ' : Λ → Spin n,
        hamiltonian β h u Λ (glue Λ σ' (torusToConfig (em.symm (σ, τ)))) =
          hamiltonian β h u Λ (glue Λ σ' (ωOf τ)) := by
      intro σ'
      unfold hamiltonian edgeEnergy fieldEnergy
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun e he => ?_
        induction e using Sym2.ind with
        | _ x y =>
          simp only [Sym2.lift_mk]
          rw [hglue_eq σ' x (hmemΓ_touch _ he x (Sym2.mem_mk_left _ _)),
            hglue_eq σ' y (hmemΓ_touch _ he y (Sym2.mem_mk_right _ _))]
      · congr 1
        refine Finset.sum_congr rfl fun x hx => ?_
        simp [glue, hx]
    have hf_eq : ∀ σ' : Λ → Spin n,
        f (Δ.restrict (glue Λ σ' (torusToConfig (em.symm (σ, τ))))) =
          f (Δ.restrict (glue Λ σ' (ωOf τ))) := by
      intro σ'; congr 1; funext ⟨x, hxΔ⟩; exact hglue_eq σ' x (hΔΓ x hxΔ)
    unfold G gibbsKernel finiteGibbsInterior
    have hcont_frest0 : Continuous (fun ω : Config d n => f (Δ.restrict ω)) :=
      hf.comp (continuous_pi fun x => continuous_apply x.1)
    rw [integral_map (continuous_glue Λ _).measurable.aemeasurable hcont_frest0.aestronglyMeasurable,
      integral_map (continuous_glue Λ _).measurable.aemeasurable hcont_frest0.aestronglyMeasurable,
      tilted_congr (Eventually.of_forall hH_eq)]
    exact integral_congr_ae (Eventually.of_forall hf_eq)
  have hmeas_t2c : Measurable (torusToConfig (d := d) (n := n) (L := L)) :=
    measurable_pi_iff.mpr fun x => measurable_pi_apply (fun i => (x i : ZMod L))
  have hcont_frest : Continuous (fun ω : Config d n => f (Δ.restrict ω)) :=
    hf.comp (continuous_pi fun x => continuous_apply x.1)
  have hcont_t2c : Continuous (torusToConfig (d := d) (n := n) (L := L)) :=
    continuous_pi fun x => continuous_apply (A := fun _ : TorusSite d L => Spin n) (fun i => (x i : ZMod L))
  have hcont_em_symm : Continuous em.symm := by
    refine continuous_pi fun w => ?_
    by_cases hw : w ∈ S
    · have : (fun p : (Λ → Spin n) × ({t : TorusSite d L // t ∉ S} → Spin n) => em.symm p w) =
          fun p => p.1 (eS.symm ⟨w, hw⟩) := by
        funext ⟨σ, τ⟩
        change (if h' : w ∈ S then σ (eS.symm ⟨w, h'⟩) else τ ⟨w, h'⟩) = _
        simp [hw]
      rw [this]
      exact (continuous_apply (eS.symm ⟨w, hw⟩)).comp continuous_fst
    · have : (fun p : (Λ → Spin n) × ({t : TorusSite d L // t ∉ S} → Spin n) => em.symm p w) =
          fun p => p.2 ⟨w, hw⟩ := by
        funext ⟨σ, τ⟩
        change (if h' : w ∈ S then σ (eS.symm ⟨w, h'⟩) else τ ⟨w, h'⟩) = _
        simp [hw]
      rw [this]
      exact (continuous_apply (⟨w, hw⟩ : {t : TorusSite d L // t ∉ S})).comp continuous_snd
  have hcont_G_on_config : Continuous (fun ω : Config d n =>
      ∫ ω', f (Δ.restrict ω') ∂(gibbsKernel β h u Λ ω)) :=
    continuous_gibbsKernel_integral β h u Λ Δ f hf
  unfold periodicMeasureField
  rw [integral_map hmeas_t2c.aemeasurable hcont_frest.aestronglyMeasurable,
    integral_map hmeas_t2c.aemeasurable hcont_G_on_config.aestronglyMeasurable]
  unfold torusSpinLawField
  have htilted_int : ∀ (φ : (TorusSite d L → Spin n) → ℝ), Continuous φ →
      ∫ σ, φ σ ∂(μ_T.tilted (torusEnergyField β h u)) =
        (∫ σ, Real.exp (torusEnergyField β h u σ) * φ σ ∂μ_T) /
          (∫ σ, Real.exp (torusEnergyField β h u σ) ∂μ_T) := by
    intro φ hφ
    rw [Measure.tilted, integral_withDensity_eq_integral_toReal_smul]
    · have hnn : ∀ σ : TorusSite d L → Spin n, 0 ≤ Real.exp (torusEnergyField β h u σ) /
          ∫ σ' : TorusSite d L → Spin n, Real.exp (torusEnergyField β h u σ') ∂μ_T :=
        fun _ => div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (Real.exp_pos _).le)
      simp_rw [fun σ => ENNReal.toReal_ofReal (hnn σ), smul_eq_mul, div_mul_eq_mul_div, integral_div]
    · exact ((Real.continuous_exp.comp (continuous_torusEnergyField β h u)).measurable.div_const _).ennreal_ofReal
    · exact Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  change ∫ σ, f (Δ.restrict (torusToConfig σ)) ∂(μ_T.tilted (torusEnergyField β h u)) =
      ∫ σ, (∫ ω', f (Δ.restrict ω') ∂(gibbsKernel β h u Λ (torusToConfig σ)))
        ∂(μ_T.tilted (torusEnergyField β h u))
  rw [htilted_int (fun σ => f (Δ.restrict (torusToConfig σ))) (hcont_frest.comp hcont_t2c),
    htilted_int (fun σ => ∫ ω', f (Δ.restrict ω') ∂(gibbsKernel β h u Λ (torusToConfig σ)))
      (hcont_G_on_config.comp hcont_t2c)]
  congr 1
  have hpush : ∀ (φ : (TorusSite d L → Spin n) → ℝ), Continuous φ →
      ∫ σ, Real.exp (torusEnergyField β h u σ) * φ σ ∂μ_T =
        ∫ p : (Λ → Spin n) × ({t : TorusSite d L // t ∉ S} → Spin n),
          Real.exp (torusEnergyField β h u (em.symm p)) * φ (em.symm p) ∂((refMeasure Λ n).prod μ_out) := by
    intro φ hφ
    rw [← hmap_em, integral_map em.measurable.aemeasurable]
    · refine integral_congr_ae (Eventually.of_forall fun σ => by simp)
    · exact ((Real.continuous_exp.comp ((continuous_torusEnergyField β h u).comp hcont_em_symm)).mul
        (hφ.comp hcont_em_symm)).aestronglyMeasurable
  rw [hpush (fun σ => f (Δ.restrict (torusToConfig σ))) (hcont_frest.comp hcont_t2c),
    hpush (fun σ => ∫ ω', f (Δ.restrict ω') ∂(gibbsKernel β h u Λ (torusToConfig σ)))
      (hcont_G_on_config.comp hcont_t2c)]
  have hint_L : Integrable (fun p : (Λ → Spin n) × ({t : TorusSite d L // t ∉ S} → Spin n) =>
      Real.exp (torusEnergyField β h u (em.symm p)) * f (Δ.restrict (torusToConfig (em.symm p))))
      ((refMeasure Λ n).prod μ_out) :=
    ((Real.continuous_exp.comp ((continuous_torusEnergyField β h u).comp hcont_em_symm)).mul
      ((hcont_frest.comp hcont_t2c).comp hcont_em_symm)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_R : Integrable (fun p : (Λ → Spin n) × ({t : TorusSite d L // t ∉ S} → Spin n) =>
      Real.exp (torusEnergyField β h u (em.symm p)) *
        (∫ ω', f (Δ.restrict ω') ∂(gibbsKernel β h u Λ (torusToConfig (em.symm p)))))
      ((refMeasure Λ n).prod μ_out) :=
    ((Real.continuous_exp.comp ((continuous_torusEnergyField β h u).comp hcont_em_symm)).mul
      ((hcont_G_on_config.comp hcont_t2c).comp hcont_em_symm)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_prod_symm _ hint_L, integral_prod_symm _ hint_R]
  refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
  have h1 : ∀ σ : Λ → Spin n,
      Real.exp (torusEnergyField β h u (em.symm (σ, τ))) * f (Δ.restrict (torusToConfig (em.symm (σ, τ)))) =
      Real.exp (Eout τ) *
        (Real.exp (hamiltonian β h u Λ (glue Λ σ (ωOf τ))) * f (Δ.restrict (glue Λ σ (ωOf τ)))) := by
    intro σ
    rw [henergy_split σ τ, Real.exp_add]
    have hrest : Δ.restrict (torusToConfig (em.symm (σ, τ))) = Δ.restrict (glue Λ σ (ωOf τ)) := by
      funext ⟨x, hxΔ⟩; exact hagree_Γ σ τ x (hΔΓ x hxΔ)
    rw [hrest]; ring
  have h2 : ∀ σ : Λ → Spin n,
      Real.exp (torusEnergyField β h u (em.symm (σ, τ))) *
        (∫ ω', f (Δ.restrict ω') ∂(gibbsKernel β h u Λ (torusToConfig (em.symm (σ, τ))))) =
      Real.exp (Eout τ) * (Real.exp (hamiltonian β h u Λ (glue Λ σ (ωOf τ))) * G τ) := by
    intro σ
    rw [henergy_split σ τ, Real.exp_add, hker_indep σ τ]; ring
  simp_rw [h1, h2, integral_const_mul, integral_mul_const]
  congr 1
  have hG_eq : G τ =
      (∫ σ : Λ → Spin n, Real.exp (hamiltonian β h u Λ (glue Λ σ (ωOf τ))) *
        f (Δ.restrict (glue Λ σ (ωOf τ))) ∂(refMeasure Λ n)) /
      (∫ σ : Λ → Spin n, Real.exp (hamiltonian β h u Λ (glue Λ σ (ωOf τ))) ∂(refMeasure Λ n)) := by
    unfold G gibbsKernel finiteGibbsInterior
    rw [integral_map (continuous_glue Λ _).measurable.aemeasurable hcont_frest.aestronglyMeasurable,
      Measure.tilted, integral_withDensity_eq_integral_toReal_smul]
    · have hnn : ∀ σ : Λ → Spin n, 0 ≤ Real.exp (hamiltonian β h u Λ (glue Λ σ (ωOf τ))) /
          ∫ σ' : Λ → Spin n, Real.exp (hamiltonian β h u Λ (glue Λ σ' (ωOf τ))) ∂(refMeasure Λ n) :=
        fun _ => div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (Real.exp_pos _).le)
      simp_rw [fun σ => ENNReal.toReal_ofReal (hnn σ), smul_eq_mul, div_mul_eq_mul_div, integral_div]
    · exact ((Real.continuous_exp.comp (continuous_hamiltonian_glue β h u Λ _)).measurable.div_const _).ennreal_ofReal
    · exact Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [hG_eq]
  have hZpos : 0 < ∫ σ : Λ → Spin n, Real.exp (hamiltonian β h u Λ (glue Λ σ (ωOf τ))) ∂(refMeasure Λ n) :=
    integral_exp_pos ((Real.continuous_exp.comp (continuous_hamiltonian_glue β h u Λ _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  exact (mul_div_cancel₀ _ hZpos.ne').symm

/-- Uniform error bound between `gibbsKernel β h u Λ ω` and `zeroFieldGibbsKernel β Λ ω`. -/
private lemma abs_gibbsKernel_sub_zeroField {d n : ℕ} [NeZero n]
    (β h : ℝ) (u : Spin n) (Λ Δ : Finset (Site d))
    (f : (Δ → Spin n) → ℝ) (hf : Continuous f) (C : ℝ) (hC : ∀ σ, |f σ| ≤ C) (_hCnn : 0 ≤ C)
    (ω : Config d n) :
    |(∫ ω', f (Δ.restrict ω') ∂(gibbsKernel β h u Λ ω)) -
     (∫ ω', f (Δ.restrict ω') ∂(zeroFieldGibbsKernel β Λ ω))| ≤
      2 * C * (Real.exp (2 * |h| * (Λ.card : ℝ)) - 1) := by
  let g : (Δ → Spin n) → ℝ := fun σ => f σ + C
  have hg_cont : Continuous g := hf.add continuous_const
  have hg_nn : ∀ σ, 0 ≤ g σ := fun σ => by dsimp [g]; linarith [(abs_le.mp (hC σ)).1]
  have hg_le : ∀ σ, g σ ≤ 2 * C := fun σ => by dsimp [g]; linarith [(abs_le.mp (hC σ)).2]
  have hcont_frest : Continuous (fun ω' : Config d n => f (Δ.restrict ω')) :=
    hf.comp (continuous_pi fun x => continuous_apply x.1)
  have hcont_grest : Continuous (fun ω' : Config d n => g (Δ.restrict ω')) :=
    hg_cont.comp (continuous_pi fun x => continuous_apply x.1)
  have hshift :
      (∫ ω', f (Δ.restrict ω') ∂(gibbsKernel β h u Λ ω)) -
      (∫ ω', f (Δ.restrict ω') ∂(zeroFieldGibbsKernel β Λ ω)) =
      (∫ ω', g (Δ.restrict ω') ∂(gibbsKernel β h u Λ ω)) -
      (∫ ω', g (Δ.restrict ω') ∂(zeroFieldGibbsKernel β Λ ω)) := by
    have h1 : ∫ ω', g (Δ.restrict ω') ∂(gibbsKernel β h u Λ ω) =
        (∫ ω', f (Δ.restrict ω') ∂(gibbsKernel β h u Λ ω)) + C := by
      dsimp [g]
      rw [integral_add (hcont_frest.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (integrable_const C)]
      simp
    have h2 : ∫ ω', g (Δ.restrict ω') ∂(zeroFieldGibbsKernel β Λ ω) =
        (∫ ω', f (Δ.restrict ω') ∂(zeroFieldGibbsKernel β Λ ω)) + C := by
      dsimp [g]
      rw [integral_add (hcont_frest.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (integrable_const C)]
      simp
    linarith
  rw [hshift]
  set δ : ℝ := |h| * (Λ.card : ℝ)
  have hδnn : 0 ≤ δ := by positivity
  have hF_bd : ∀ σ : Λ → Spin n, |fieldEnergy h u Λ (glue Λ σ ω)| ≤ δ := by
    intro σ
    unfold fieldEnergy
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg h)
    calc |∑ x ∈ Λ, spinDot u (glue Λ σ ω x)|
        ≤ ∑ x ∈ Λ, |spinDot u (glue Λ σ ω x)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ Λ, (1 : ℝ) := Finset.sum_le_sum fun x _ => abs_spinDot_le_one _ _
      _ = (Λ.card : ℝ) := by simp
  have hInt_h : ∫ ω', g (Δ.restrict ω') ∂(gibbsKernel β h u Λ ω) =
      (∫ σ : Λ → Spin n, Real.exp (hamiltonian β h u Λ (glue Λ σ ω)) *
        g (Δ.restrict (glue Λ σ ω)) ∂(refMeasure Λ n)) /
      (∫ σ : Λ → Spin n, Real.exp (hamiltonian β h u Λ (glue Λ σ ω)) ∂(refMeasure Λ n)) := by
    unfold gibbsKernel finiteGibbsInterior
    rw [integral_map (continuous_glue Λ ω).measurable.aemeasurable hcont_grest.aestronglyMeasurable,
      Measure.tilted, integral_withDensity_eq_integral_toReal_smul]
    · have hnn : ∀ σ : Λ → Spin n, 0 ≤ Real.exp (hamiltonian β h u Λ (glue Λ σ ω)) /
          ∫ σ' : Λ → Spin n, Real.exp (hamiltonian β h u Λ (glue Λ σ' ω)) ∂(refMeasure Λ n) :=
        fun _ => div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (Real.exp_pos _).le)
      simp_rw [fun σ => ENNReal.toReal_ofReal (hnn σ), smul_eq_mul, div_mul_eq_mul_div, integral_div]
    · exact ((Real.continuous_exp.comp (continuous_hamiltonian_glue β h u Λ ω)).measurable.div_const _).ennreal_ofReal
    · exact Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hInt_0 : ∫ ω', g (Δ.restrict ω') ∂(zeroFieldGibbsKernel β Λ ω) =
      (∫ σ : Λ → Spin n, Real.exp (edgeEnergy β Λ (glue Λ σ ω)) *
        g (Δ.restrict (glue Λ σ ω)) ∂(refMeasure Λ n)) /
      (∫ σ : Λ → Spin n, Real.exp (edgeEnergy β Λ (glue Λ σ ω)) ∂(refMeasure Λ n)) := by
    unfold zeroFieldGibbsKernel zeroFieldGibbsInterior
    rw [integral_map (continuous_glue Λ ω).measurable.aemeasurable hcont_grest.aestronglyMeasurable,
      Measure.tilted, integral_withDensity_eq_integral_toReal_smul]
    · have hnn : ∀ σ : Λ → Spin n, 0 ≤ Real.exp (edgeEnergy β Λ (glue Λ σ ω)) /
          ∫ σ' : Λ → Spin n, Real.exp (edgeEnergy β Λ (glue Λ σ' ω)) ∂(refMeasure Λ n) :=
        fun _ => div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (Real.exp_pos _).le)
      simp_rw [fun σ => ENNReal.toReal_ofReal (hnn σ), smul_eq_mul, div_mul_eq_mul_div, integral_div]
    · exact ((Real.continuous_exp.comp (continuous_edgeEnergy_glue β Λ ω)).measurable.div_const _).ennreal_ofReal
    · exact Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  set A0 := ∫ ω', g (Δ.restrict ω') ∂(zeroFieldGibbsKernel β Λ ω)
  set Ah := ∫ ω', g (Δ.restrict ω') ∂(gibbsKernel β h u Λ ω)
  have hA0_nn : 0 ≤ A0 := integral_nonneg fun ω' => hg_nn _
  have hA0_le : A0 ≤ 2 * C := by
    calc A0 ≤ ∫ _ω', (2 * C) ∂(zeroFieldGibbsKernel β Λ ω) :=
          integral_mono (hcont_grest.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (integrable_const _) fun ω' => hg_le _
      _ = 2 * C := by simp
  have hint_Nh : Integrable (fun σ : Λ → Spin n =>
      Real.exp (hamiltonian β h u Λ (glue Λ σ ω)) * g (Δ.restrict (glue Λ σ ω))) (refMeasure Λ n) :=
    ((Real.continuous_exp.comp (continuous_hamiltonian_glue β h u Λ ω)).mul
      (hcont_grest.comp (continuous_glue Λ ω))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_N0 : Integrable (fun σ : Λ → Spin n =>
      Real.exp (edgeEnergy β Λ (glue Λ σ ω)) * g (Δ.restrict (glue Λ σ ω))) (refMeasure Λ n) :=
    ((Real.continuous_exp.comp (continuous_edgeEnergy_glue β Λ ω)).mul
      (hcont_grest.comp (continuous_glue Λ ω))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_Dh : Integrable (fun σ : Λ → Spin n =>
      Real.exp (hamiltonian β h u Λ (glue Λ σ ω))) (refMeasure Λ n) :=
    (Real.continuous_exp.comp (continuous_hamiltonian_glue β h u Λ ω)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_D0 : Integrable (fun σ : Λ → Spin n =>
      Real.exp (edgeEnergy β Λ (glue Λ σ ω))) (refMeasure Λ n) :=
    (Real.continuous_exp.comp (continuous_edgeEnergy_glue β Λ ω)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hD0_pos : 0 < ∫ σ : Λ → Spin n, Real.exp (edgeEnergy β Λ (glue Λ σ ω)) ∂(refMeasure Λ n) :=
    integral_exp_pos hint_D0
  have hDh_pos : 0 < ∫ σ : Λ → Spin n, Real.exp (hamiltonian β h u Λ (glue Λ σ ω)) ∂(refMeasure Λ n) :=
    integral_exp_pos hint_Dh
  have hAh_hi : Ah ≤ Real.exp (2 * δ) * A0 := by
    rw [hInt_h, hInt_0]
    have hnum : (∫ σ : Λ → Spin n, Real.exp (hamiltonian β h u Λ (glue Λ σ ω)) *
        g (Δ.restrict (glue Λ σ ω)) ∂(refMeasure Λ n)) ≤
        Real.exp δ * (∫ σ : Λ → Spin n, Real.exp (edgeEnergy β Λ (glue Λ σ ω)) *
          g (Δ.restrict (glue Λ σ ω)) ∂(refMeasure Λ n)) := by
      rw [← integral_const_mul]
      refine integral_mono hint_Nh (hint_N0.const_mul _) fun σ => ?_
      rw [← mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hg_nn _)
      unfold hamiltonian
      linarith [(abs_le.mp (hF_bd σ)).2]
    have hden : Real.exp (-δ) * (∫ σ : Λ → Spin n, Real.exp (edgeEnergy β Λ (glue Λ σ ω)) ∂(refMeasure Λ n)) ≤
        ∫ σ : Λ → Spin n, Real.exp (hamiltonian β h u Λ (glue Λ σ ω)) ∂(refMeasure Λ n) := by
      rw [← integral_const_mul]
      refine integral_mono (hint_D0.const_mul _) hint_Dh fun σ => ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      unfold hamiltonian
      linarith [(abs_le.mp (hF_bd σ)).1]
    have h1 := div_le_div₀ (mul_nonneg (Real.exp_pos _).le (integral_nonneg fun σ =>
      mul_nonneg (Real.exp_pos _).le (hg_nn _))) hnum (mul_pos (Real.exp_pos _) hD0_pos) hden
    have h2 : Real.exp δ * (∫ σ : Λ → Spin n, Real.exp (edgeEnergy β Λ (glue Λ σ ω)) *
        g (Δ.restrict (glue Λ σ ω)) ∂(refMeasure Λ n)) /
        (Real.exp (-δ) * ∫ σ : Λ → Spin n, Real.exp (edgeEnergy β Λ (glue Λ σ ω)) ∂(refMeasure Λ n)) =
        Real.exp (2 * δ) * ((∫ σ : Λ → Spin n, Real.exp (edgeEnergy β Λ (glue Λ σ ω)) *
          g (Δ.restrict (glue Λ σ ω)) ∂(refMeasure Λ n)) /
          (∫ σ : Λ → Spin n, Real.exp (edgeEnergy β Λ (glue Λ σ ω)) ∂(refMeasure Λ n))) := by
      rw [Real.exp_neg]
      have : Real.exp (2 * δ) = Real.exp δ * Real.exp δ := by rw [← Real.exp_add]; ring_nf
      rw [this]
      field_simp [(Real.exp_pos δ).ne', hD0_pos.ne']
    linarith
  have hAh_lo : Real.exp (-(2 * δ)) * A0 ≤ Ah := by
    rw [hInt_h, hInt_0]
    have hnum : Real.exp (-δ) * (∫ σ : Λ → Spin n, Real.exp (edgeEnergy β Λ (glue Λ σ ω)) *
        g (Δ.restrict (glue Λ σ ω)) ∂(refMeasure Λ n)) ≤
        ∫ σ : Λ → Spin n, Real.exp (hamiltonian β h u Λ (glue Λ σ ω)) *
          g (Δ.restrict (glue Λ σ ω)) ∂(refMeasure Λ n) := by
      rw [← integral_const_mul]
      refine integral_mono (hint_N0.const_mul _) hint_Nh fun σ => ?_
      rw [← mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hg_nn _)
      unfold hamiltonian
      linarith [(abs_le.mp (hF_bd σ)).1]
    have hden : (∫ σ : Λ → Spin n, Real.exp (hamiltonian β h u Λ (glue Λ σ ω)) ∂(refMeasure Λ n)) ≤
        Real.exp δ * (∫ σ : Λ → Spin n, Real.exp (edgeEnergy β Λ (glue Λ σ ω)) ∂(refMeasure Λ n)) := by
      rw [← integral_const_mul]
      refine integral_mono hint_Dh (hint_D0.const_mul _) fun σ => ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      unfold hamiltonian
      linarith [(abs_le.mp (hF_bd σ)).2]
    have h1 := div_le_div₀ (integral_nonneg fun σ => mul_nonneg (Real.exp_pos _).le (hg_nn _))
      hnum hDh_pos hden
    have h2 : Real.exp (-δ) * (∫ σ : Λ → Spin n, Real.exp (edgeEnergy β Λ (glue Λ σ ω)) *
        g (Δ.restrict (glue Λ σ ω)) ∂(refMeasure Λ n)) /
        (Real.exp δ * ∫ σ : Λ → Spin n, Real.exp (edgeEnergy β Λ (glue Λ σ ω)) ∂(refMeasure Λ n)) =
        Real.exp (-(2 * δ)) * ((∫ σ : Λ → Spin n, Real.exp (edgeEnergy β Λ (glue Λ σ ω)) *
          g (Δ.restrict (glue Λ σ ω)) ∂(refMeasure Λ n)) /
          (∫ σ : Λ → Spin n, Real.exp (edgeEnergy β Λ (glue Λ σ ω)) ∂(refMeasure Λ n))) := by
      have : Real.exp (-(2 * δ)) = Real.exp (-δ) / Real.exp δ := by
        rw [← Real.exp_sub]; ring_nf
      rw [this]
      field_simp [(Real.exp_pos δ).ne', hD0_pos.ne']
    linarith
  have hexp_ge : 1 ≤ Real.exp (2 * δ) := Real.one_le_exp (by positivity)
  have hexp_neg : 1 - Real.exp (-(2 * δ)) ≤ Real.exp (2 * δ) - 1 := by
    have hprod : (Real.exp (2 * δ) - 1) * (Real.exp (2 * δ) - 1) ≥ 0 := mul_self_nonneg _
    have h1 : Real.exp (-(2 * δ)) * Real.exp (2 * δ) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hpos : 0 < Real.exp (2 * δ) := Real.exp_pos _
    nlinarith
  rw [abs_le]
  have hmul_eq : 2 * |h| * (Λ.card : ℝ) = 2 * δ := by dsimp [δ]; ring
  rw [hmul_eq]
  constructor
  · nlinarith
  · nlinarith

/-- Two probability measures on `Config d n` agreeing on all continuous cylinder observables are equal. -/
private lemma measure_eq_of_cylinder_eq {d n : ℕ}
    (μ₁ μ₂ : Measure (Config d n)) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h : ∀ (Λ : Finset (Site d)) (f : (Λ → Spin n) → ℝ), Continuous f →
      ∫ ω, f (Λ.restrict ω) ∂μ₁ = ∫ ω, f (Λ.restrict ω) ∂μ₂) :
    μ₁ = μ₂ := by
  have hmarg : ∀ Λ : Finset (Site d), μ₁.map Λ.restrict = μ₂.map Λ.restrict := by
    intro Λ
    have hmeas : Measurable (Λ.restrict : Config d n → (Λ → Spin n)) :=
      measurable_pi_iff.mpr fun x => measurable_pi_apply x.1
    have : IsProbabilityMeasure (μ₁.map Λ.restrict) :=
      ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have : IsProbabilityMeasure (μ₂.map Λ.restrict) :=
      ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    rw [integral_map hmeas.aemeasurable f.continuous.aestronglyMeasurable,
      integral_map hmeas.aemeasurable f.continuous.aestronglyMeasurable]
    exact h Λ f f.continuous
  let C : Set (Set (Config d n)) :=
    {A | ∃ (Λ : Finset (Site d)) (t : Site d → Set (Spin n)),
      (∀ x ∈ Λ, MeasurableSet (t x)) ∧ A = (Λ : Set (Site d)).pi t}
  have hpi : IsPiSystem C := by
    rintro A ⟨Λ₁, t₁, ht₁, rfl⟩ B ⟨Λ₂, t₂, ht₂, rfl⟩ _
    refine ⟨Λ₁ ∪ Λ₂, fun x =>
      (if x ∈ Λ₁ then t₁ x else Set.univ) ∩ (if x ∈ Λ₂ then t₂ x else Set.univ), ?_, ?_⟩
    · intro x _
      refine MeasurableSet.inter ?_ ?_
      · by_cases hx : x ∈ Λ₁ <;> [simpa [hx] using ht₁ x hx; simp [hx]]
      · by_cases hx : x ∈ Λ₂ <;> [simpa [hx] using ht₂ x hx; simp [hx]]
    · ext ω
      simp only [Set.mem_inter_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_union]
      constructor
      · rintro ⟨h1, h2⟩ x _
        refine ⟨?_, ?_⟩
        · by_cases hx : x ∈ Λ₁ <;> [simpa [hx] using h1 x hx; simp [hx]]
        · by_cases hx : x ∈ Λ₂ <;> [simpa [hx] using h2 x hx; simp [hx]]
      · intro h12
        exact ⟨fun x hx => by have := (h12 x (Or.inl hx)).1; simpa [hx] using this,
          fun x hx => by have := (h12 x (Or.inr hx)).2; simpa [hx] using this⟩
  have hgen : (inferInstance : MeasurableSpace (Config d n)) = MeasurableSpace.generateFrom C := by
    apply le_antisymm
    · change MeasurableSpace.pi ≤ MeasurableSpace.generateFrom C
      refine iSup_le fun x => ?_
      rintro A ⟨s, hs, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom ⟨{x}, fun _ => s, fun _ _ => hs, ?_⟩
      ext ω; simp
    · refine MeasurableSpace.generateFrom_le ?_
      rintro A ⟨Λ, t, ht, rfl⟩
      exact MeasurableSet.pi Λ.countable_toSet fun x hx => ht x hx
  refine ext_of_generate_finite C hgen hpi ?_ (by simp)
  rintro A ⟨Λ, t, ht, rfl⟩
  have hmeas : Measurable (Λ.restrict : Config d n → (Λ → Spin n)) :=
    measurable_pi_iff.mpr fun x => measurable_pi_apply x.1
  have hS : MeasurableSet (Set.univ.pi (fun x : Λ => t x.1)) :=
    MeasurableSet.univ_pi fun x => ht x.1 x.2
  have hpre : Λ.restrict ⁻¹' (Set.univ.pi (fun x : Λ => t x.1)) = (Λ : Set (Site d)).pi t := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Finset.mem_coe,
      Finset.restrict]
    exact ⟨fun h x hx => h ⟨x, hx⟩, fun h x => h x.1 x.2⟩
  rw [← hpre, ← Measure.map_apply hmeas hS, ← Measure.map_apply hmeas hS, hmarg Λ]

/-- **Lemma 2.1 (Part 1 — Variational characterization of `m(β)`)**:
For every `β ≥ 0` and unit `u : Spin n`:
1. Every stationary zero-field Gibbs state `η` at `β` satisfies
   `∫ ω, spinDot u (ω 0) ∂η ≤ spontaneousMag d n β u`.
2. There exists a stationary zero-field Gibbs state `η` at `β` achieving equality:
   `∫ ω, spinDot u (ω 0) ∂η = spontaneousMag d n β u`. -/
theorem lemma_2_1_spontaneousMag_max (d n : ℕ) [NeZero d] [NeZero n]
    (β : ℝ) (hβ : 0 ≤ β) (u : Spin n) :
    (∀ η : Measure (Config d n),
      IsZeroFieldGibbsState β η → IsStationary η →
      ∫ ω, spinDot u (ω 0) ∂η ≤ spontaneousMag d n β u) ∧
    (∃ η : Measure (Config d n),
      IsZeroFieldGibbsState β η ∧ IsStationary η ∧
      ∫ ω, spinDot u (ω 0) ∂η = spontaneousMag d n β u) := by
  refine ⟨fun η hG hstat => stationary_gibbs_mag_le d n β hβ u η hG hstat, ?_⟩
  -- Construct diagonal sequence of periodic torus measures with field `h_m = 1 / (m + 1) → 0`
  let hm : ℕ → ℝ := fun m => ((m : ℝ) + 1)⁻¹
  have hhm_pos : ∀ m : ℕ, 0 < hm m := fun m => by dsimp [hm]; positivity
  have hhm_tendsto : Tendsto hm atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  -- For each `m`, choose `k_m ≥ m + 1` so that torus pressure difference at `2*k_m+1` is close to `p(β, h_m) - p(β, 0)`
  have hex_k : ∀ m : ℕ, ∃ k : ℕ, m + 1 ≤ k ∧
      let L := 2 * k + 1
      haveI : NeZero L := ⟨by omega⟩
      (((L ^ d : ℕ) : ℝ)⁻¹ * Real.log (torusPartitionField d n L β (hm m) u) -
       ((L ^ d : ℕ) : ℝ)⁻¹ * Real.log (torusPartitionField d n L β 0 u)) ≥
      (pressure d n β (hm m) u - pressure d n β 0 u) - hm m / ((m : ℝ) + 1) := by
    intro m
    set ε : ℝ := hm m / ((m : ℝ) + 1)
    have hε : 0 < ε := div_pos (hhm_pos m) (by positivity)
    have ht_free_h := pressure_tendsto d n β (hm m) hβ u
    have ht_free_0 := pressure_tendsto d n β 0 hβ u
    have ht_err : Tendsto (fun k : ℕ => (2 * (d : ℝ) * β) / (2 * (k : ℝ) + 1)) atTop (nhds 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      exact (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds
    have ht_per : Tendsto (fun k : ℕ =>
        let L := 2 * k + 1
        haveI : NeZero L := ⟨by omega⟩
        (((L ^ d : ℕ) : ℝ)⁻¹ * Real.log (torusPartitionField d n L β (hm m) u) -
         ((L ^ d : ℕ) : ℝ)⁻¹ * Real.log (torusPartitionField d n L β 0 u)))
        atTop (nhds (pressure d n β (hm m) u - pressure d n β 0 u)) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      have h1 := Metric.tendsto_atTop.mp (ht_free_h.sub ht_free_0) (δ / 2) (by linarith)
      have h2 := Metric.tendsto_atTop.mp (ht_err.const_mul 2) (δ / 2) (by linarith)
      rcases h1 with ⟨N1, hN1⟩
      rcases h2 with ⟨N2, hN2⟩
      refine ⟨max (max N1 N2) 1, fun k hk => ?_⟩
      have hk1 : N1 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
      have hk2 : N2 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
      have hk_pos : 1 ≤ k := le_trans (le_max_right _ _) hk
      have hd1 := hN1 k hk1
      have hd2 := hN2 k hk2
      rw [Real.dist_eq] at hd1 hd2 ⊢
      have hcmp1 := abs_torusPressure_sub_free d n k β (hm m) hβ u hk_pos
      have hcmp0 := abs_torusPressure_sub_free d n k β 0 hβ u hk_pos
      have h2err : 2 * ((2 * (d : ℝ) * β) / (2 * (k : ℝ) + 1)) < δ / 2 := by
        have hnn : 0 ≤ 2 * ((2 * (d : ℝ) * β) / (2 * (k : ℝ) + 1)) := by positivity
        simpa [sub_zero, abs_of_nonneg hnn] using hd2
      have htri : |((((2 * k + 1) ^ d : ℕ) : ℝ)⁻¹ *
            Real.log (torusPartitionField d n (2 * k + 1) β (hm m) u) -
          (((2 * k + 1) ^ d : ℕ) : ℝ)⁻¹ *
            Real.log (torusPartitionField d n (2 * k + 1) β 0 u)) -
          (pressure d n β (hm m) u - pressure d n β 0 u)| ≤
          |(((2 * k + 1) ^ d : ℕ) : ℝ)⁻¹ *
            Real.log (torusPartitionField d n (2 * k + 1) β (hm m) u) -
            ((box (d := d) k).card : ℝ)⁻¹ * Real.log (freePartition d n β (hm m) u k)| +
          |(((2 * k + 1) ^ d : ℕ) : ℝ)⁻¹ *
            Real.log (torusPartitionField d n (2 * k + 1) β 0 u) -
            ((box (d := d) k).card : ℝ)⁻¹ * Real.log (freePartition d n β 0 u k)| +
          |(((box (d := d) k).card : ℝ)⁻¹ * Real.log (freePartition d n β (hm m) u k) -
            ((box (d := d) k).card : ℝ)⁻¹ * Real.log (freePartition d n β 0 u k)) -
            (pressure d n β (hm m) u - pressure d n β 0 u)| := by
        have hrew : ∀ a b c e f g : ℝ, (a - b) - (f - g) = (a - c) + (e - b) + ((c - e) - (f - g)) := by
          intros; ring
        set A1 := (((2 * k + 1) ^ d : ℕ) : ℝ)⁻¹ * Real.log (torusPartitionField d n (2 * k + 1) β (hm m) u)
        set B1 := (((2 * k + 1) ^ d : ℕ) : ℝ)⁻¹ * Real.log (torusPartitionField d n (2 * k + 1) β 0 u)
        set C1 := ((box (d := d) k).card : ℝ)⁻¹ * Real.log (freePartition d n β (hm m) u k)
        set E1 := ((box (d := d) k).card : ℝ)⁻¹ * Real.log (freePartition d n β 0 u k)
        set F1 := pressure d n β (hm m) u
        set G1 := pressure d n β 0 u
        rw [hrew A1 B1 C1 E1 F1 G1]
        have hstep1 : |(A1 - C1) + (E1 - B1) + ((C1 - E1) - (F1 - G1))| ≤
            |(A1 - C1) + (E1 - B1)| + |(C1 - E1) - (F1 - G1)| := abs_add_le _ _
        have hstep2 : |(A1 - C1) + (E1 - B1)| ≤ |A1 - C1| + |E1 - B1| := abs_add_le _ _
        rw [abs_sub_comm E1 B1] at hstep2
        linarith
      linarith
    have hev := (Metric.tendsto_atTop.mp ht_per) ε hε
    rcases hev with ⟨N0, hN0⟩
    refine ⟨max N0 (m + 1), le_max_right _ _, ?_⟩
    have hdist := hN0 (max N0 (m + 1)) (le_max_left _ _)
    rw [Real.dist_eq] at hdist
    linarith [(abs_lt.mp hdist).1]
  choose km hkm_ge hkm_bd using hex_k
  let Lm : ℕ → ℕ := fun m => 2 * km m + 1
  have hLm_ne : ∀ m, NeZero (Lm m) := fun m => ⟨by dsimp [Lm]; omega⟩
  have hLm_top : Tendsto Lm atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun m hm => by dsimp [Lm]; have := hkm_ge m; omega⟩
  let μs : ℕ → ProbabilityMeasure (Config d n) := fun m =>
    ⟨@periodicMeasureField d n (Lm m) (hLm_ne m) β (hm m) u,
      @periodicMeasureField_isProbabilityMeasure d n (Lm m) (hLm_ne m) _ β (hm m) u⟩
  have hμs_coe : ∀ m : ℕ, ((μs m : ProbabilityMeasure (Config d n)) : Measure (Config d n)) =
      @periodicMeasureField d n (Lm m) (hLm_ne m) β (hm m) u := fun _ => rfl
  -- Extract a cluster point `η` in the compact space `ProbabilityMeasure (Config d n)`
  obtain ⟨ηP, _, hηcl⟩ := isCompact_univ.exists_mapClusterPt (f := atTop) (u := μs) (by simp)
  let η : Measure (Config d n) := (ηP : Measure (Config d n))
  have : IsProbabilityMeasure η := ηP.prop
  -- Helper: any continuous function on compact `Config d n` gives a continuous integral functional on `ProbabilityMeasure`
  have hcont_int : ∀ (φ : Config d n → ℝ), Continuous φ →
      Continuous (fun ν : ProbabilityMeasure (Config d n) => ∫ ω, φ ω ∂(ν : Measure (Config d n))) := by
    intro φ hφ
    let bcf : BoundedContinuousFunction (Config d n) ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨φ, hφ⟩
    simpa [bcf] using ProbabilityMeasure.continuous_integral_boundedContinuousFunction bcf
  -- Helper: cluster point sends limits to equalities
  have hcl_eq : ∀ (Φ : ProbabilityMeasure (Config d n) → ℝ) (c : ℝ),
      Continuous Φ → Tendsto (Φ ∘ μs) atTop (nhds c) → Φ ηP = c := by
    intro Φ c hΦ ht
    have hcl : ClusterPt (Φ ηP) (map (Φ ∘ μs) atTop) :=
      hηcl.map hΦ.continuousAt tendsto_map
    exact eq_of_nhds_neBot (hcl.mono ht)
  -- 1. `IsStationary η`
  have hstat_η : IsStationary η := by
    intro z
    have hmeas_s : Measurable (shiftSite (d := d) (n := n) z) :=
      measurable_pi_iff.mpr fun x => measurable_pi_apply (x + z)
    have : IsProbabilityMeasure (η.map (shiftSite z)) :=
      ⟨by rw [Measure.map_apply hmeas_s MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    refine measure_eq_of_cylinder_eq (η.map (shiftSite z)) η fun Λ f hf => ?_
    have hcont_f : Continuous (fun ω : Config d n => f (Λ.restrict ω)) :=
      hf.comp (continuous_pi fun x => continuous_apply x.1)
    have hcont_fs : Continuous (fun ω : Config d n => f (Λ.restrict (shiftSite z ω))) :=
      hf.comp (continuous_pi fun x => continuous_apply (x.1 + z))
    rw [integral_map hmeas_s.aemeasurable hcont_f.aestronglyMeasurable]
    let Φ : ProbabilityMeasure (Config d n) → ℝ := fun ν =>
      (∫ ω, f (Λ.restrict (shiftSite z ω)) ∂(ν : Measure (Config d n))) -
      (∫ ω, f (Λ.restrict ω) ∂(ν : Measure (Config d n)))
    have hΦ_cont : Continuous Φ := (hcont_int _ hcont_fs).sub (hcont_int _ hcont_f)
    have hΦ_zero : ∀ m : ℕ, Φ (μs m) = 0 := by
      intro m
      change (∫ ω, f (Λ.restrict (shiftSite z ω)) ∂((μs m : ProbabilityMeasure (Config d n)) : Measure (Config d n))) -
        (∫ ω, f (Λ.restrict ω) ∂((μs m : ProbabilityMeasure (Config d n)) : Measure (Config d n))) = 0
      rw [hμs_coe m]
      have hs := @periodicMeasureField_isStationary d n (Lm m) (hLm_ne m) _ β (hm m) u z
      have heq : ∫ ω, f (Λ.restrict (shiftSite z ω)) ∂(@periodicMeasureField d n (Lm m) (hLm_ne m) β (hm m) u) =
          ∫ ω, f (Λ.restrict ω) ∂(@periodicMeasureField d n (Lm m) (hLm_ne m) β (hm m) u) := by
        conv_rhs => rw [← hs]
        rw [integral_map hmeas_s.aemeasurable hcont_f.aestronglyMeasurable]
      linarith
    have h0 := hcl_eq Φ 0 hΦ_cont
      ((tendsto_const_nhds (x := (0 : ℝ))).congr fun m => (hΦ_zero m).symm)
    dsimp only [Φ] at h0
    linarith
  -- 2. `IsZeroFieldGibbsState β η`
  have hG_η : IsZeroFieldGibbsState β η := by
    refine ⟨inferInstance, fun Λ => ?_⟩
    have hmeas_ker : Measurable (zeroFieldGibbsKernel (d := d) (n := n) β Λ) := by
      refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
      have hrew : (fun ω : Config d n => zeroFieldGibbsKernel β Λ ω A) =
          fun ω => ∫⁻ σ : Λ → Spin n,
            ENNReal.ofReal (Real.exp (edgeEnergy β Λ (glue Λ σ ω)) /
              ∫ σ' : Λ → Spin n, Real.exp (edgeEnergy β Λ (glue Λ σ' ω)) ∂(refMeasure Λ n)) *
              A.indicator 1 (glue Λ σ ω) ∂(refMeasure Λ n) := by
        funext ω
        unfold zeroFieldGibbsKernel zeroFieldGibbsInterior
        rw [Measure.map_apply (continuous_glue Λ ω).measurable hA,
          tilted_apply' _ _ ((continuous_glue Λ ω).measurable hA),
          ← lintegral_indicator ((continuous_glue Λ ω).measurable hA)]
        refine lintegral_congr fun σ => ?_
        by_cases hmem : glue Λ σ ω ∈ A
        · simp [Set.indicator_of_mem, hmem]
        · simp [Set.indicator_of_notMem, hmem]
      rw [hrew]
      have hcont_glue2 : Continuous (fun p : Config d n × (Λ → Spin n) => glue Λ p.2 p.1) := by
        refine continuous_pi fun x => ?_
        unfold glue
        by_cases hx : x ∈ Λ
        · simp only [hx, ↓reduceDIte]; exact (continuous_apply (⟨x, hx⟩ : Λ)).comp continuous_snd
        · simp only [hx, ↓reduceDIte]; exact (continuous_apply x).comp continuous_fst
      have hcont_E2 : Continuous (fun p : Config d n × (Λ → Spin n) =>
          Real.exp (edgeEnergy β Λ (glue Λ p.2 p.1))) := by
        refine Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun e _ => ?_))
        induction e using Sym2.ind with
        | _ x y =>
          exact Continuous.inner
            (continuous_subtype_val.comp ((continuous_apply x).comp hcont_glue2))
            (continuous_subtype_val.comp ((continuous_apply y).comp hcont_glue2))
      have hmeas_Z : Measurable (fun ω : Config d n =>
          ∫ σ' : Λ → Spin n, Real.exp (edgeEnergy β Λ (glue Λ σ' ω)) ∂(refMeasure Λ n)) :=
        hcont_E2.stronglyMeasurable.integral_prod_right'.measurable
      have hmeas_int : Measurable (fun p : Config d n × (Λ → Spin n) =>
          ENNReal.ofReal (Real.exp (edgeEnergy β Λ (glue Λ p.2 p.1)) /
            ∫ σ' : Λ → Spin n, Real.exp (edgeEnergy β Λ (glue Λ σ' p.1)) ∂(refMeasure Λ n)) *
            A.indicator 1 (glue Λ p.2 p.1)) :=
        ((hcont_E2.measurable.div (hmeas_Z.comp measurable_fst)).ennreal_ofReal).mul
          ((measurable_const.indicator hA).comp hcont_glue2.measurable)
      exact hmeas_int.lintegral_prod_right'
    let ν : Measure (Config d n) := η.bind (zeroFieldGibbsKernel β Λ)
    have hν_prob : IsProbabilityMeasure ν := by
      refine ⟨?_⟩
      rw [Measure.bind_apply MeasurableSet.univ hmeas_ker.aemeasurable]
      simp [measure_univ]
    have hην : η = ν := by
      refine measure_eq_of_cylinder_eq η ν fun Δ f hf => ?_
      let Δ' : Finset (Site d) := Δ ∪ Λ
      let f' : (Δ' → Spin n) → ℝ := fun σ => f (fun x => σ ⟨x.1, Finset.mem_union_left _ x.2⟩)
      have hf' : Continuous f' :=
        hf.comp (continuous_pi fun x => continuous_apply (⟨x.1, Finset.mem_union_left _ x.2⟩ : Δ'))
      have hf_eq : ∀ ω : Config d n, f (Δ.restrict ω) = f' (Δ'.restrict ω) := fun _ => rfl
      simp_rw [hf_eq]
      have hcont_f'rest : Continuous (fun ω : Config d n => f' (Δ'.restrict ω)) :=
        hf'.comp (continuous_pi fun x => continuous_apply x.1)
      -- First rewrite `∫ f' ∂ν` as `∫ (∫ f' ∂(zeroFieldGibbsKernel β Λ ω)) ∂η`
      obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf'.continuousOn
      have hCabs : ∀ σ : Δ' → Spin n, |f' σ| ≤ C := fun σ => by
        simpa [Real.norm_eq_abs] using hC σ (Set.mem_univ _)
      have hCnn : 0 ≤ C := by
        have hne : Nonempty (Δ' → Spin n) := by
          refine ⟨fun _ => ⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ (1 : ℝ), ?_⟩⟩
          rw [mem_sphere_zero_iff_norm, PiLp.norm_single, Real.norm_eq_abs, abs_one]
        exact (abs_nonneg _).trans (hCabs (Classical.arbitrary _))
      have hcont_k0 : Continuous (fun ω : Config d n =>
          ∫ ω', f' (Δ'.restrict ω') ∂(zeroFieldGibbsKernel β Λ ω)) := by
        have h0eq : (fun ω : Config d n => ∫ ω', f' (Δ'.restrict ω') ∂(zeroFieldGibbsKernel β Λ ω)) =
            fun ω => ∫ ω', f' (Δ'.restrict ω') ∂(gibbsKernel β 0 u Λ ω) := by
          funext ω
          unfold zeroFieldGibbsKernel zeroFieldGibbsInterior gibbsKernel finiteGibbsInterior
            hamiltonian fieldEnergy
          simp only [zero_mul, add_zero]
        rw [h0eq]
        exact continuous_gibbsKernel_integral β 0 u Λ Δ' f' hf'
      have hrhs_bind : ∫ ω', f' (Δ'.restrict ω') ∂ν =
          ∫ ω, (∫ ω', f' (Δ'.restrict ω') ∂(zeroFieldGibbsKernel β Λ ω)) ∂η := by
        let Fpos : Config d n → ℝ := fun ω => f' (Δ'.restrict ω) + C
        have hFpos_nn : ∀ ω, 0 ≤ Fpos ω := fun ω => by
          have := (abs_le.mp (hCabs (Δ'.restrict ω))).1
          dsimp [Fpos]; linarith
        have hFpos_cont : Continuous Fpos := hcont_f'rest.add continuous_const
        have hinner_add : ∀ ω : Config d n,
            ∫ ω', Fpos ω' ∂(zeroFieldGibbsKernel β Λ ω) =
              (∫ ω', f' (Δ'.restrict ω') ∂(zeroFieldGibbsKernel β Λ ω)) + C := by
          intro ω; dsimp [Fpos]
          rw [integral_add (hcont_f'rest.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (integrable_const C)]
          simp
        have hpos_eq : ∫ ω', Fpos ω' ∂ν = ∫ ω, (∫ ω', Fpos ω' ∂(zeroFieldGibbsKernel β Λ ω)) ∂η := by
          rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hFpos_nn) hFpos_cont.aestronglyMeasurable,
            Measure.lintegral_bind hmeas_ker.aemeasurable hFpos_cont.measurable.ennreal_ofReal.aemeasurable]
          have hinner : ∀ ω : Config d n,
              ∫⁻ ω', ENNReal.ofReal (Fpos ω') ∂(zeroFieldGibbsKernel β Λ ω) =
                ENNReal.ofReal (∫ ω', Fpos ω' ∂(zeroFieldGibbsKernel β Λ ω)) := fun ω =>
            (ofReal_integral_eq_lintegral_ofReal
              (hFpos_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
              (Eventually.of_forall hFpos_nn)).symm
          simp_rw [hinner]
          have hint_out : Integrable (fun ω => ∫ ω', Fpos ω' ∂(zeroFieldGibbsKernel β Λ ω)) η := by
            simp_rw [hinner_add]
            exact (hcont_k0.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).add
              (integrable_const C)
          rw [← ofReal_integral_eq_lintegral_ofReal hint_out
            (Eventually.of_forall fun ω => integral_nonneg hFpos_nn),
            ENNReal.toReal_ofReal (integral_nonneg fun ω => integral_nonneg hFpos_nn)]
        simp_rw [hinner_add] at hpos_eq
        dsimp [Fpos] at hpos_eq
        rw [integral_add (hcont_f'rest.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (integrable_const C),
          integral_add (hcont_k0.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (integrable_const C)] at hpos_eq
        simp only [integral_const, probReal_univ, one_smul] at hpos_eq
        linarith
      rw [hrhs_bind]
      -- Now use `hcl_eq` on `Φ(ρ) = ∫ f' ∂ρ - ∫ (∫ f' ∂(zeroFieldGibbsKernel β Λ ω)) ∂ρ`
      let Φ : ProbabilityMeasure (Config d n) → ℝ := fun ρ =>
        (∫ ω, f' (Δ'.restrict ω) ∂(ρ : Measure (Config d n))) -
        (∫ ω, (∫ ω', f' (Δ'.restrict ω') ∂(zeroFieldGibbsKernel β Λ ω)) ∂(ρ : Measure (Config d n)))
      have hΦ_cont : Continuous Φ := (hcont_int _ hcont_f'rest).sub (hcont_int _ hcont_k0)
      have hΦ_tendsto : Tendsto (Φ ∘ μs) atTop (nhds 0) := by
        have hbd_ev : ∀ᶠ m in atTop,
            |Φ (μs m)| ≤ 2 * C * (Real.exp (2 * |hm m| * (Λ.card : ℝ)) - 1) := by
          have hL_ev : ∀ᶠ m in atTop,
              2 * ((Δ' ∪ Λ.biUnion nnNeighbors).sup linfNorm + 2) < Lm m :=
            hLm_top.eventually (Filter.eventually_gt_atTop _)
          filter_upwards [hL_ev] with m hLm_gt
          change |(∫ ω, f' (Δ'.restrict ω) ∂((μs m : ProbabilityMeasure (Config d n)) : Measure (Config d n))) -
            (∫ ω, (∫ ω', f' (Δ'.restrict ω') ∂(zeroFieldGibbsKernel β Λ ω))
              ∂((μs m : ProbabilityMeasure (Config d n)) : Measure (Config d n)))| ≤ _
          rw [hμs_coe m]
          have hgibbs_m := @periodicMeasureField_gibbs_eq d n (Lm m) (hLm_ne m) _ β (hm m) u
            Λ Δ' Finset.subset_union_right f' hf' hLm_gt
          rw [hgibbs_m, ← integral_sub
            ((continuous_gibbsKernel_integral β (hm m) u Λ Δ' f' hf').integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            (hcont_k0.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
          calc |∫ ω, ((∫ ω', f' (Δ'.restrict ω') ∂(gibbsKernel β (hm m) u Λ ω)) -
                (∫ ω', f' (Δ'.restrict ω') ∂(zeroFieldGibbsKernel β Λ ω)))
                ∂(@periodicMeasureField d n (Lm m) (hLm_ne m) β (hm m) u)|
              ≤ ∫ ω, |(∫ ω', f' (Δ'.restrict ω') ∂(gibbsKernel β (hm m) u Λ ω)) -
                (∫ ω', f' (Δ'.restrict ω') ∂(zeroFieldGibbsKernel β Λ ω))|
                ∂(@periodicMeasureField d n (Lm m) (hLm_ne m) β (hm m) u) :=
                abs_integral_le_integral_abs
            _ ≤ ∫ _ω, (2 * C * (Real.exp (2 * |hm m| * (Λ.card : ℝ)) - 1))
                ∂(@periodicMeasureField d n (Lm m) (hLm_ne m) β (hm m) u) := by
                refine integral_mono
                  (((continuous_gibbsKernel_integral β (hm m) u Λ Δ' f' hf').sub hcont_k0).abs.integrable_of_hasCompactSupport
                    (HasCompactSupport.of_compactSpace _))
                  (integrable_const _) fun ω =>
                  abs_gibbsKernel_sub_zeroField β (hm m) u Λ Δ' f' hf' C hCabs hCnn ω
            _ = 2 * C * (Real.exp (2 * |hm m| * (Λ.card : ℝ)) - 1) := by simp
        have hrhs0 : Tendsto (fun m => 2 * C * (Real.exp (2 * |hm m| * (Λ.card : ℝ)) - 1))
            atTop (nhds 0) := by
          have ht1 : Tendsto (fun m => 2 * |hm m| * (Λ.card : ℝ)) atTop (nhds 0) := by
            simpa using ((hhm_tendsto.abs.const_mul 2).mul_const (Λ.card : ℝ))
          have ht2 : Tendsto (fun m => Real.exp (2 * |hm m| * (Λ.card : ℝ)) - 1) atTop (nhds 0) := by
            simpa using (Real.continuous_exp.continuousAt.tendsto.comp ht1).sub
              (tendsto_const_nhds (x := (1 : ℝ)))
          simpa using ht2.const_mul (2 * C)
        exact squeeze_zero_norm' (by simpa [Real.norm_eq_abs] using hbd_ev) hrhs0
      have h0 := hcl_eq Φ 0 hΦ_cont hΦ_tendsto
      dsimp only [Φ] at h0
      linarith
    intro A hA
    conv_lhs => rw [hην]
    exact Measure.bind_apply hA hmeas_ker.aemeasurable
  -- 3. `∫ ω, spinDot u (ω 0) ∂η ≥ spontaneousMag d n β u`, hence equality!
  have hmag_ge : spontaneousMag d n β u ≤ ∫ ω, spinDot u (ω 0) ∂η := by
    let Ψ : ProbabilityMeasure (Config d n) → ℝ := fun ρ =>
      ∫ ω, spinDot u (ω 0) ∂(ρ : Measure (Config d n))
    have hΨ_cont : Continuous Ψ :=
      hcont_int _ (Continuous.inner continuous_const (continuous_subtype_val.comp (continuous_apply 0)))
    have hΨ_lb : ∀ m : ℕ, spontaneousMag d n β u - ((m : ℝ) + 1)⁻¹ ≤ Ψ (μs m) := by
      intro m
      change spontaneousMag d n β u - ((m : ℝ) + 1)⁻¹ ≤
        ∫ ω, spinDot u (ω 0) ∂((μs m : ProbabilityMeasure (Config d n)) : Measure (Config d n))
      rw [hμs_coe m]
      have h1 := @periodicMeasureField_mag_ge d n (Lm m) (hLm_ne m) _ β (hm m) (hhm_pos m) u
      have h2 := hkm_bd m
      have h3 := spontaneousMag_le_slope d n β hβ u (hhm_pos m)
      have h4 : (pressure d n β (hm m) u - pressure d n β 0 u) / hm m - ((m : ℝ) + 1)⁻¹ ≤
          ((((Lm m) ^ d : ℕ) : ℝ)⁻¹ * Real.log (@torusPartitionField d n (Lm m) (hLm_ne m) β (hm m) u) -
           (((Lm m) ^ d : ℕ) : ℝ)⁻¹ * Real.log (@torusPartitionField d n (Lm m) (hLm_ne m) β 0 u)) /
            hm m := by
        have hdiv := div_le_div_of_nonneg_right h2 (hhm_pos m).le
        rw [sub_div, div_div_cancel_left' (hhm_pos m).ne'] at hdiv
        exact hdiv
      linarith
    by_contra hlt
    push Not at hlt
    set ε : ℝ := (spontaneousMag d n β u - Ψ ηP) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hcl_Ψ : MapClusterPt (Ψ ηP) atTop (Ψ ∘ μs) :=
      hηcl.map hΨ_cont.continuousAt tendsto_map
    have hfreq : ∃ᶠ m in atTop, Ψ (μs m) < Ψ ηP + ε :=
      (mapClusterPt_iff_frequently.mp hcl_Ψ) (Set.Iio (Ψ ηP + ε)) (Iio_mem_nhds (by linarith))
    have hev : ∀ᶠ m in atTop, Ψ ηP + ε ≤ Ψ (μs m) := by
      have ht : ∀ᶠ m : ℕ in atTop, ((m : ℝ) + 1)⁻¹ < ε :=
        hhm_tendsto.eventually (Iio_mem_nhds hε)
      filter_upwards [ht] with m hmε
      have := hΨ_lb m
      dsimp [ε] at hmε ⊢
      linarith
    rcases (hfreq.and_eventually hev).exists with ⟨m, hlt1, hge1⟩
    linarith
  exact ⟨η, hG_η, hstat_η, le_antisymm (stationary_gibbs_mag_le d n β hβ u η hG_η hstat_η) hmag_ge⟩

end PeriodicFieldAndMaximizer

end XYHeisenberg
