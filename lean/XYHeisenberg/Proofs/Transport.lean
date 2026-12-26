-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Defs.Later
public import XYHeisenberg.Proofs.Interfaces
public import XYHeisenberg.Proofs.LabelLaw
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.InformationTheory.KullbackLeibler.ChainRule
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.Composition.Lemmas
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology Classical Set
open scoped ENNReal NNReal BigOperators

namespace XYHeisenberg

/-! ### Section 1: Lattice Box and Layer Geometry -/

section LatticeGeometry

private lemma card_Icc_neg_int (L : ℕ) :
    (Finset.Icc (-(L : ℤ)) (L : ℤ)).card = 2 * L + 1 := by
  rw [Int.card_Icc]
  omega

private lemma card_box_eq (d L : ℕ) :
    (box (d := d) L).card = (2 * L + 1) ^ d := by
  rw [box, Fintype.card_piFinset]
  simp only [card_Icc_neg_int, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma card_shiftedBox_eq {d : ℕ} (x : Site d) (L : ℕ) :
    (shiftedBox x L).card = (2 * L + 1) ^ d := by
  rw [shiftedBox, Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h), card_box_eq]

private lemma mem_box_iff' {d : ℕ} {x : Site d} {L : ℕ} :
    x ∈ box L ↔ ∀ i : Fin d, -(L : ℤ) ≤ x i ∧ x i ≤ (L : ℤ) := by
  simp [box, Fintype.mem_piFinset, Finset.mem_Icc]

private lemma neg_mem_box' {d : ℕ} {y : Site d} {L : ℕ} (hy : y ∈ box L) :
    -y ∈ box L := by
  rw [mem_box_iff'] at hy ⊢
  intro i
  have := hy i
  simp only [Pi.neg_apply]
  omega

private lemma mem_shiftedBox_comm {d : ℕ} (x y : Site d) (L : ℕ) :
    y ∈ shiftedBox x L ↔ x ∈ shiftedBox y L := by
  constructor <;>
  · intro h
    rcases Finset.mem_image.mp h with ⟨z, hz, rfl⟩
    refine Finset.mem_image.mpr ⟨-z, neg_mem_box' hz, ?_⟩
    ext i
    simp

private lemma self_mem_shiftedBox {d : ℕ} (x : Site d) (L : ℕ) :
    x ∈ shiftedBox x L := by
  refine Finset.mem_image.mpr ⟨0, ?_, by simp⟩
  rw [mem_box_iff']
  intro i
  simp

private lemma box_mono' {d : ℕ} {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) :
    box (d := d) L₁ ⊆ box L₂ := by
  intro x hx
  rw [mem_box_iff'] at hx ⊢
  intro i
  have := hx i
  omega

private lemma shiftedBox_mono' {d : ℕ} (x : Site d) {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) :
    shiftedBox x L₁ ⊆ shiftedBox x L₂ :=
  Finset.image_subset_image (box_mono' h)

private lemma shiftedBox_zero_eq_box {d : ℕ} (L : ℕ) :
    shiftedBox (0 : Site d) L = box L := by
  simp [shiftedBox]

private lemma shiftedBox_subset_box_add {d : ℕ} {x : Site d} {R k : ℕ} (hx : x ∈ box R) :
    shiftedBox x k ⊆ box (R + k) := by
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
  rw [mem_box_iff'] at hx hz ⊢
  intro i
  have := hx i
  have := hz i
  simp only [Pi.add_apply]
  omega

private lemma exteriorSites_box_subset_sdiff {d : ℕ} (L : ℕ) :
    exteriorSites (box (d := d) L) ⊆ box (L + 1) \ box L := by
  intro y hy
  rcases Finset.mem_sdiff.mp hy with ⟨hbi, hnot⟩
  refine Finset.mem_sdiff.mpr ⟨?_, hnot⟩
  rcases Finset.mem_biUnion.mp hbi with ⟨x, hx, hyn⟩
  rw [mem_box_iff'] at hx ⊢
  simp only [nnNeighbors, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton] at hyn
  rcases hyn with ⟨a, rfl | rfl⟩
  · intro i
    have := hx i
    by_cases hia : i = a
    · subst hia; simp only [Pi.add_apply, unitStep, ↓reduceIte]; omega
    · simp only [Pi.add_apply, unitStep, hia, ↓reduceIte]; omega
  · intro i
    have := hx i
    by_cases hia : i = a
    · subst hia; simp only [Pi.sub_apply, unitStep, ↓reduceIte]; omega
    · simp only [Pi.sub_apply, unitStep, hia, ↓reduceIte]; omega

private def boxFace {d : ℕ} (L : ℕ) (a : Fin d) (pos : Bool) : Finset (Site d) :=
  Fintype.piFinset fun i : Fin d =>
    if i = a then {if pos then ((L : ℤ) + 1) else -((L : ℤ) + 1)}
    else Finset.Icc (-(L : ℤ)) (L : ℤ)

private lemma card_boxFace {d : ℕ} (L : ℕ) (a : Fin d) (pos : Bool) :
    (boxFace L a pos).card = (2 * L + 1) ^ (d - 1) := by
  rw [boxFace, Fintype.card_piFinset]
  have hterm : ∀ i : Fin d,
      (if i = a then ({if pos then ((L : ℤ) + 1) else -((L : ℤ) + 1)} : Finset ℤ)
        else Finset.Icc (-(L : ℤ)) (L : ℤ)).card =
      if i = a then 1 else 2 * L + 1 := by
    intro i
    by_cases h : i = a
    · simp [h]
    · simp only [h, ↓reduceIte, card_Icc_neg_int]
  simp_rw [hterm]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
  simp only [↓reduceIte, one_mul]
  have hcongr : ∏ x ∈ Finset.univ.erase a, (if x = a then 1 else 2 * L + 1) =
      ∏ _x ∈ Finset.univ.erase a, (2 * L + 1) := by
    refine Finset.prod_congr rfl fun x hx => ?_
    exact ite_eq_right_iff.mpr fun h => absurd h (Finset.ne_of_mem_erase hx)
  rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
    Fintype.card_fin]

private lemma card_exteriorSites_box_le (d L : ℕ) :
    (exteriorSites (box (d := d) L)).card ≤ 2 * d * (2 * L + 1) ^ (d - 1) := by
  have hsub : exteriorSites (box (d := d) L) ⊆
      (Finset.univ : Finset (Fin d × Bool)).biUnion (fun p => boxFace L p.1 p.2) := by
    intro y hy
    rcases Finset.mem_sdiff.mp hy with ⟨hbi, hnot⟩
    rcases Finset.mem_biUnion.mp hbi with ⟨x, hx, hyn⟩
    rw [mem_box_iff'] at hx
    simp only [nnNeighbors, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at hyn
    rcases hyn with ⟨a, rfl | rfl⟩
    · refine Finset.mem_biUnion.mpr ⟨(a, true), Finset.mem_univ _, ?_⟩
      rw [boxFace, Fintype.mem_piFinset]
      intro i
      by_cases hia : i = a
      · subst hia
        simp only [↓reduceIte, Finset.mem_singleton, Pi.add_apply, unitStep]
        by_contra hne
        apply hnot
        rw [mem_box_iff']
        intro j
        by_cases hja : j = i
        · subst hja
          have := hx j
          simp only [Pi.add_apply, unitStep, ↓reduceIte] at hne ⊢
          omega
        · simpa [unitStep, hja] using hx j
      · simpa [hia, unitStep, Finset.mem_Icc] using hx i
    · refine Finset.mem_biUnion.mpr ⟨(a, false), Finset.mem_univ _, ?_⟩
      rw [boxFace, Fintype.mem_piFinset]
      intro i
      by_cases hia : i = a
      · subst hia
        simp only [↓reduceIte, Bool.false_eq_true, Finset.mem_singleton, Pi.sub_apply, unitStep]
        by_contra hne
        apply hnot
        rw [mem_box_iff']
        intro j
        by_cases hja : j = i
        · subst hja
          have := hx j
          simp only [Pi.sub_apply, unitStep, ↓reduceIte] at hne ⊢
          omega
        · simpa [unitStep, hja] using hx j
      · simpa [hia, unitStep, Finset.mem_Icc] using hx i
  calc (exteriorSites (box (d := d) L)).card
      ≤ ((Finset.univ : Finset (Fin d × Bool)).biUnion (fun p => boxFace L p.1 p.2)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ p : Fin d × Bool, (boxFace L p.1 p.2).card := Finset.card_biUnion_le
    _ = ∑ _p : Fin d × Bool, (2 * L + 1) ^ (d - 1) := by
        refine Finset.sum_congr rfl fun p _ => card_boxFace L p.1 p.2
    _ = 2 * d * (2 * L + 1) ^ (d - 1) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_bool, smul_eq_mul]
        ring

private lemma layers_disjoint {d : ℕ} :
    Pairwise fun i j : ℕ => Disjoint (box (d := d) (i + 1) \ box i) (box (j + 1) \ box j) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro x hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hsub : box (d := d) (i + 1) ⊆ box j := box_mono' hlt
    exact (Finset.mem_sdiff.mp hxj).2 (hsub (Finset.mem_sdiff.mp hxi).1)
  · have hsub : box (d := d) (j + 1) ⊆ box i := box_mono' hgt
    exact (Finset.mem_sdiff.mp hxi).2 (hsub (Finset.mem_sdiff.mp hxj).1)

private lemma sum_layers_le_box {d : ℕ} (R : ℕ) (f : Site d → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ j ∈ Finset.Ico (2 * R) (4 * R), ∑ x ∈ box (j + 1) \ box j, f x ≤
      ∑ x ∈ box (4 * R), f x := by
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => hf x)
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨j, hj, hxj⟩
    have hj_lt : j < 4 * R := (Finset.mem_Ico.mp hj).2
    exact box_mono' (Nat.succ_le_of_lt hj_lt) (Finset.mem_sdiff.mp hxj).1
  · intro i _ j _ hij
    exact layers_disjoint hij

end LatticeGeometry

/-! ### Section 2: Pollard-Pinsker Inequality and Sequential Maximal Coupling -/

section PollardPinskerAndMaximalCoupling

private lemma three_mul_sq_le_mul_klFun {t : ℝ} (ht : 0 ≤ t) :
    3 * (t - 1) ^ 2 ≤ (2 * t + 4) * klFun t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · norm_num [klFun_zero]
  let g : ℝ → ℝ := fun x => (2 * x + 4) * klFun x - 3 * (x - 1) ^ 2
  let g₁ : ℝ → ℝ := fun x => 4 * (x + 1) * Real.log x - 8 * (x - 1)
  suffices hg_nn : 0 ≤ g t by
    dsimp [g] at hg_nn
    linarith
  have hg_deriv : ∀ x : ℝ, 0 < x → HasDerivAt g (g₁ x) x := by
    intro x hx
    have h1 : HasDerivAt (fun y : ℝ => 2 * y + 4) 2 x := by
      simpa using ((hasDerivAt_id' x).const_mul 2).add_const 4
    have h2 : HasDerivAt klFun (Real.log x) x := hasDerivAt_klFun hx.ne'
    have h3 : HasDerivAt (fun y : ℝ => 3 * (y - 1) ^ 2) (6 * (x - 1)) x := by
      have hsub : HasDerivAt (fun y : ℝ => y - 1) 1 x :=
        (hasDerivAt_id' x).sub_const 1
      convert (hsub.pow 2).const_mul 3 using 1
      ring
    convert (h1.mul h2).sub h3 using 1
    dsimp [g₁, klFun]
    ring
  have hg₁_deriv : ∀ x : ℝ, 0 < x → HasDerivAt g₁ (4 * (Real.log x + x⁻¹ - 1)) x := by
    intro x hx
    have h1 : HasDerivAt (fun y : ℝ => 4 * (y + 1)) 4 x := by
      simpa using ((hasDerivAt_id' x).add_const 1).const_mul 4
    have h2 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.ne'
    have h3 : HasDerivAt (fun y : ℝ => 8 * (y - 1)) 8 x := by
      simpa using ((hasDerivAt_id' x).sub_const 1).const_mul 8
    convert (h1.mul h2).sub h3 using 1
    have hne : x ≠ 0 := hx.ne'
    field_simp [hne]
    ring
  have hg₁_mono : MonotoneOn g₁ (Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
    · intro x hx
      exact (hg₁_deriv x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      exact (hg₁_deriv x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      rw [(hg₁_deriv x hx).deriv]
      have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
      rw [Real.log_inv] at hlog
      linarith
  have hg₁_one : g₁ 1 = 0 := by simp [g₁]
  have hg_one : g 1 = 0 := by simp [g, klFun_one]
  rcases le_total t 1 with htle | h1le
  · have hanti : AntitoneOn g (Icc t 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc t 1) ?_ ?_ ?_
      · intro x hx
        exact (hg_deriv x (lt_of_lt_of_le ht_pos hx.1)).continuousAt.continuousWithinAt
      · intro x hx
        have hpos : 0 < x := lt_of_lt_of_le ht_pos (interior_subset hx).1
        exact (hg_deriv x hpos).differentiableAt.differentiableWithinAt
      · intro x hx
        have hxI : x ∈ Icc t 1 := interior_subset hx
        have hpos : 0 < x := lt_of_lt_of_le ht_pos hxI.1
        rw [(hg_deriv x hpos).deriv, ← hg₁_one]
        exact hg₁_mono hpos (by norm_num : (0 : ℝ) < 1) hxI.2
    rw [← hg_one]
    exact hanti ⟨le_rfl, htle⟩ ⟨htle, le_rfl⟩ htle
  · have hmono : MonotoneOn g (Icc 1 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 1 t) ?_ ?_ ?_
      · intro x hx
        exact (hg_deriv x (lt_of_lt_of_le zero_lt_one hx.1)).continuousAt.continuousWithinAt
      · intro x hx
        have hpos : 0 < x := lt_of_lt_of_le zero_lt_one (interior_subset hx).1
        exact (hg_deriv x hpos).differentiableAt.differentiableWithinAt
      · intro x hx
        have hxI : x ∈ Icc 1 t := interior_subset hx
        have hpos : 0 < x := lt_of_lt_of_le zero_lt_one hxI.1
        rw [(hg_deriv x hpos).deriv, ← hg₁_one]
        exact hg₁_mono (by norm_num : (0 : ℝ) < 1) hpos hxI.1
    rw [← hg_one]
    exact hmono ⟨le_rfl, h1le⟩ ⟨h1le, le_rfl⟩ h1le

private lemma abs_sub_one_le_klFun_linear {t c : ℝ} (ht : 0 ≤ t) (hc : 0 < c) :
    |t - 1| ≤ (c / 2) * klFun t + (1 / (2 * c)) * ((2 * t + 4) / 3) := by
  have hden : 0 < 2 * t + 4 := by linarith
  have h1 : |t - 1| ≤ (c / 2) * (3 * (t - 1) ^ 2 / (2 * t + 4)) +
      (1 / (2 * c)) * ((2 * t + 4) / 3) := by
    have hpos : 0 < 6 * c * (2 * t + 4) := by positivity
    rw [← sub_nonneg]
    have hrew : (c / 2) * (3 * (t - 1) ^ 2 / (2 * t + 4)) +
        (1 / (2 * c)) * ((2 * t + 4) / 3) - |t - 1| =
        (3 * c * |t - 1| - (2 * t + 4)) ^ 2 / (6 * c * (2 * t + 4)) := by
      have hc_ne : c ≠ 0 := hc.ne'
      have hd_ne : 2 * t + 4 ≠ 0 := hden.ne'
      field_simp [hc_ne, hd_ne]
      rw [← sq_abs (t - 1)]
      ring
    rw [hrew]
    exact div_nonneg (sq_nonneg _) hpos.le
  have h2 : 3 * (t - 1) ^ 2 / (2 * t + 4) ≤ klFun t :=
    (div_le_iff₀ hden).mpr ((mul_comm (klFun t) (2 * t + 4)) ▸ three_mul_sq_le_mul_klFun ht)
  linarith [mul_le_mul_of_nonneg_left h2 (div_nonneg hc.le zero_le_two)]

private lemma sq_integral_abs_sub_one_le_two_integral_klFun
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (f : Ω → ℝ) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : Integrable f ν) (hf_one : ∫ x, f x ∂ν = 1)
    (hkl_int : Integrable (fun x => klFun (f x)) ν) :
    (∫ x, |f x - 1| ∂ν) ^ 2 ≤ 2 * ∫ x, klFun (f x) ∂ν := by
  have habs_int : Integrable (fun x => |f x - 1|) ν :=
    (hf_int.sub (integrable_const 1)).abs
  have hlin_int : Integrable (fun x => (2 * f x + 4) / 3) ν :=
    ((hf_int.const_mul 2).add (integrable_const 4)).div_const 3
  have hlin_val : ∫ x, (2 * f x + 4) / 3 ∂ν = 2 := by
    rw [integral_div, integral_add (hf_int.const_mul 2) (integrable_const 4),
      integral_const_mul, hf_one, integral_const]
    simp
    norm_num
  have hbound : ∀ c : ℝ, 0 < c →
      ∫ x, |f x - 1| ∂ν ≤ (c / 2) * (∫ x, klFun (f x) ∂ν) + 1 / c := by
    intro c hc
    have hrhs_int : Integrable (fun x => (c / 2) * klFun (f x) +
        (1 / (2 * c)) * ((2 * f x + 4) / 3)) ν :=
      (hkl_int.const_mul (c / 2)).add (hlin_int.const_mul (1 / (2 * c)))
    calc ∫ x, |f x - 1| ∂ν
        ≤ ∫ x, ((c / 2) * klFun (f x) + (1 / (2 * c)) * ((2 * f x + 4) / 3)) ∂ν :=
          integral_mono habs_int hrhs_int (fun x => abs_sub_one_le_klFun_linear (hf_nn x) hc)
      _ = (c / 2) * (∫ x, klFun (f x) ∂ν) + (1 / (2 * c)) * (∫ x, (2 * f x + 4) / 3 ∂ν) := by
          rw [integral_add (hkl_int.const_mul _) (hlin_int.const_mul _),
            integral_const_mul, integral_const_mul]
      _ = (c / 2) * (∫ x, klFun (f x) ∂ν) + 1 / c := by
          rw [hlin_val]
          have hc_ne : c ≠ 0 := hc.ne'
          field_simp [hc_ne]
  let K : ℝ := ∫ x, klFun (f x) ∂ν
  have hK_nn : 0 ≤ K := integral_nonneg fun x => klFun_nonneg (hf_nn x)
  have hA_nn : 0 ≤ ∫ x, |f x - 1| ∂ν := integral_nonneg fun _ => abs_nonneg _
  rcases eq_or_lt_of_le hK_nn with hK0 | hK_pos
  · have hA0 : ∫ x, |f x - 1| ∂ν = 0 := by
      by_contra hne
      have hpos : 0 < ∫ x, |f x - 1| ∂ν := lt_of_le_of_ne hA_nn (Ne.symm hne)
      have hc_pos : 0 < 2 / (∫ x, |f x - 1| ∂ν) := div_pos zero_lt_two hpos
      have hb := hbound (2 / (∫ x, |f x - 1| ∂ν)) hc_pos
      change ∫ x, |f x - 1| ∂ν ≤ _ * K + _ at hb
      rw [← hK0, mul_zero, zero_add, one_div_div] at hb
      linarith
    change (∫ x, |f x - 1| ∂ν) ^ 2 ≤ 2 * K
    rw [hA0, ← hK0]
    norm_num
  · let c : ℝ := Real.sqrt (2 / K)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos zero_lt_two hK_pos)
    have hb := hbound c hc_pos
    have hc_sq : c ^ 2 = 2 / K := Real.sq_sqrt (div_nonneg zero_le_two hK_pos.le)
    have hrhs_sq : ((c / 2) * K + 1 / c) ^ 2 = 2 * K := by
      have hc_ne : c ≠ 0 := hc_pos.ne'
      have hK_ne : K ≠ 0 := hK_pos.ne'
      have h1 : (c / 2) * K + 1 / c = ((c ^ 2) * K + 2) / (2 * c) := by
        field_simp [hc_ne]
      rw [h1, hc_sq, div_mul_cancel₀ 2 hK_ne]
      have h2 : (2 + 2 : ℝ) / (2 * c) = 2 / c := by
        have hfour : (2 + 2 : ℝ) = 2 * 2 := by norm_num
        rw [hfour, mul_div_mul_left (2 : ℝ) c two_ne_zero]
      rw [h2, div_pow, hc_sq, div_div_eq_mul_div]
      ring
    calc (∫ x, |f x - 1| ∂ν) ^ 2
        ≤ ((c / 2) * K + 1 / c) ^ 2 := sq_le_sq' (by linarith) hb
      _ = 2 * K := hrhs_sq

private lemma one_sub_min_eq_half_abs {t : ℝ} :
    1 - min t 1 = (1 / 2) * |t - 1| - (1 / 2) * (t - 1) := by
  rcases le_total t 1 with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

private lemma klDiv_prod_eq_add_gen {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [Nonempty Ω]
    (P : Measure (α × Ω)) [IsFiniteMeasure P]
    (ν : Measure α) [IsFiniteMeasure ν]
    (γ₁ : Measure Ω) [IsProbabilityMeasure γ₁] :
    klDiv P (ν.prod γ₁) = klDiv P.fst ν + klDiv P (P.fst.prod γ₁) := by
  have hdis : P.fst ⊗ₘ P.condKernel = P := P.disintegrate P.condKernel
  calc klDiv P (ν.prod γ₁)
      = klDiv (P.fst ⊗ₘ P.condKernel) (ν ⊗ₘ Kernel.const α γ₁) := by
          rw [hdis, Measure.compProd_const]
    _ = klDiv P.fst ν + klDiv (P.fst ⊗ₘ P.condKernel) (P.fst ⊗ₘ Kernel.const α γ₁) :=
          klDiv_compProd_eq_add P.fst ν P.condKernel (Kernel.const α γ₁)
    _ = klDiv P.fst ν + klDiv P (P.fst.prod γ₁) := by
          rw [hdis, Measure.compProd_const]

private lemma isProb_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf .univ, preimage_univ, measure_univ]⟩

private lemma klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : α ≃ᵐ β) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  have : IsFiniteMeasure (μ.map e) := Measure.isFiniteMeasure_map μ e
  have : IsFiniteMeasure (ν.map e) := Measure.isFiniteMeasure_map ν e
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h1 : (μ.map e).map e.symm = μ := by
    rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
  have h2 : (ν.map e).map e.symm = ν := by
    rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
  calc klDiv μ ν
      = klDiv ((μ.map e).map e.symm) ((ν.map e).map e.symm) := by rw [h1, h2]
    _ ≤ klDiv (μ.map e) (ν.map e) := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable

/-- Single conditional step of the sequential maximal coupling: given a joint law `P` on `𝓧 × Ω`
with `klDiv P (P.fst.prod γ₁) ≠ ⊤`, and a coupling `Π₀` of `P.fst` and `ν` on `𝓧 × 𝓧`, builds a
coupling `Π₁` of `P` and `ν.prod γ₁` extending `Π₀` whose `Ω`-mismatch probability squared is at
most `(klDiv P (P.fst.prod γ₁)).toReal / 2`. -/
private lemma maximal_coupling_step
    {𝓧 Ω : Type*} [MeasurableSpace 𝓧] [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (γ₁ : Measure Ω) [IsProbabilityMeasure γ₁]
    (P : Measure (𝓧 × Ω)) [IsProbabilityMeasure P]
    (ν : Measure 𝓧) [IsProbabilityMeasure ν]
    (hkl : klDiv P (P.fst.prod γ₁) ≠ ⊤)
    (cpl₀ : Measure (𝓧 × 𝓧)) [IsProbabilityMeasure cpl₀]
    (hcpl₀_fst : cpl₀.map Prod.fst = P.fst)
    (hcpl₀_snd : cpl₀.map Prod.snd = ν) :
    ∃ cpl₁ : Measure ((𝓧 × Ω) × (𝓧 × Ω)),
      IsProbabilityMeasure cpl₁ ∧
      cpl₁.map Prod.fst = P ∧
      cpl₁.map Prod.snd = ν.prod γ₁ ∧
      cpl₁.map (fun r => (r.1.1, r.2.1)) = cpl₀ ∧
      (cpl₁.real {r | r.1.2 ≠ r.2.2}) ^ 2 ≤ (klDiv P (P.fst.prod γ₁)).toReal / 2 := by
  let P₀ : Measure 𝓧 := P.fst
  have : IsProbabilityMeasure P₀ := isProb_map P measurable_fst
  obtain ⟨h_ac, hllr_int⟩ := klDiv_ne_top_iff.mp hkl
  let f₀ : 𝓧 × Ω → ℝ := fun p => (P.rnDeriv (P₀.prod γ₁) p).toReal
  have hf₀_meas : Measurable f₀ := (Measure.measurable_rnDeriv P (P₀.prod γ₁)).ennreal_toReal
  have hf₀_nn : ∀ p, 0 ≤ f₀ p := fun _ => ENNReal.toReal_nonneg
  have hofReal_f₀ : (fun p => ENNReal.ofReal (f₀ p)) =ᵐ[P₀.prod γ₁] P.rnDeriv (P₀.prod γ₁) := by
    filter_upwards [Measure.rnDeriv_lt_top P (P₀.prod γ₁)] with p hp
    exact ENNReal.ofReal_toReal hp.ne
  have hP_wd₀ : (P₀.prod γ₁).withDensity (fun p => ENNReal.ofReal (f₀ p)) = P := by
    rw [withDensity_congr_ae hofReal_f₀]
    exact Measure.withDensity_rnDeriv_eq P (P₀.prod γ₁) h_ac
  let L₀ : 𝓧 → ℝ≥0∞ := fun x => ∫⁻ y, ENNReal.ofReal (f₀ (x, y)) ∂γ₁
  have hL₀_meas : Measurable L₀ := hf₀_meas.ennreal_ofReal.lintegral_prod_right'
  have hL₀_ae : L₀ =ᵐ[P₀] fun _ => (1 : ℝ≥0∞) := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hL₀_meas measurable_const fun A hA _ => ?_
    calc ∫⁻ x in A, L₀ x ∂P₀
        = ∫⁻ x, (A.indicator (fun x => L₀ x) x) ∂P₀ := (lintegral_indicator hA _).symm
      _ = ∫⁻ x, (∫⁻ y, (A ×ˢ (univ : Set Ω)).indicator
            (fun p => ENNReal.ofReal (f₀ p)) (x, y) ∂γ₁) ∂P₀ := by
          refine lintegral_congr fun x => ?_
          by_cases hx : x ∈ A
          · simp [hx, L₀]
          · simp [hx]
      _ = ∫⁻ p, (A ×ˢ (univ : Set Ω)).indicator (fun p => ENNReal.ofReal (f₀ p)) p ∂(P₀.prod γ₁) := by
          rw [← lintegral_prod _ ((hf₀_meas.ennreal_ofReal.indicator (hA.prod .univ)).aemeasurable)]
      _ = ((P₀.prod γ₁).withDensity (fun p => ENNReal.ofReal (f₀ p))) (A ×ˢ univ) := by
          rw [withDensity_apply _ (hA.prod .univ), lintegral_indicator (hA.prod .univ)]
      _ = P (A ×ˢ univ) := by rw [hP_wd₀]
      _ = P₀ A := by
          dsimp [P₀]
          rw [Measure.fst_apply hA]
          congr 1; ext p; simp
      _ = ∫⁻ _x in A, (1 : ℝ≥0∞) ∂P₀ := by simp
  let G : Set 𝓧 := {x | L₀ x = 1}
  have hG_meas : MeasurableSet G := hL₀_meas (measurableSet_singleton 1)
  have hG_compl : P₀ Gᶜ = 0 := by
    have hae : ∀ᵐ x ∂P₀, x ∈ G := hL₀_ae
    rwa [ae_iff] at hae
  let f : 𝓧 × Ω → ℝ := fun p => if p.1 ∈ G then f₀ p else 1
  have hf_meas : Measurable f := Measurable.ite (hG_meas.preimage measurable_fst) hf₀_meas measurable_const
  have hf_nn : ∀ p, 0 ≤ f p := fun p => by
    dsimp [f]
    split_ifs
    · exact hf₀_nn p
    · exact zero_le_one
  have hf_ae : f =ᵐ[P₀.prod γ₁] f₀ := by
    have hnull : (P₀.prod γ₁) (Gᶜ ×ˢ (univ : Set Ω)) = 0 := by
      rw [Measure.prod_prod, hG_compl, zero_mul]
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun p hp => ?_) hnull
    change ¬ (if p.1 ∈ G then f₀ p else 1) = f₀ p at hp
    by_cases hx : p.1 ∈ G
    · simp [hx] at hp
    · exact ⟨hx, trivial⟩
  have hP_wd : (P₀.prod γ₁).withDensity (fun p => ENNReal.ofReal (f p)) = P := by
    have hae2 : (fun p => ENNReal.ofReal (f p)) =ᵐ[P₀.prod γ₁]
        fun p => ENNReal.ofReal (f₀ p) := hf_ae.mono fun _ hp => by dsimp; rw [hp]
    rw [withDensity_congr_ae hae2, hP_wd₀]
  have hf_lint : ∀ x : 𝓧, ∫⁻ y, ENNReal.ofReal (f (x, y)) ∂γ₁ = 1 := by
    intro x
    by_cases hx : x ∈ G
    · have h : (fun y => ENNReal.ofReal (f (x, y))) = fun y => ENNReal.ofReal (f₀ (x, y)) := by
        funext y; simp [f, hx]
      rw [h]; exact hx
    · have h : (fun y => ENNReal.ofReal (f (x, y))) = fun _ => (1 : ℝ≥0∞) := by
        funext y; simp [f, hx]
      rw [h, lintegral_const, measure_univ, mul_one]
  have hf_slice_int : ∀ x : 𝓧, Integrable (fun y => f (x, y)) γ₁ := by
    intro x
    have hsm : AEStronglyMeasurable (fun y => f (x, y)) γ₁ :=
      (hf_meas.comp measurable_prodMk_left).aestronglyMeasurable
    refine ⟨hsm, ?_⟩
    rw [HasFiniteIntegral]
    have hcongr : (fun y => ‖f (x, y)‖ₑ) = fun y => ENNReal.ofReal (f (x, y)) := by
      funext y
      rw [Real.enorm_eq_ofReal (hf_nn (x, y))]
    rw [hcongr, hf_lint x]
    exact ENNReal.one_lt_top
  have hf_slice_one : ∀ x : 𝓧, ∫ y, f (x, y) ∂γ₁ = 1 := by
    intro x
    have h := ofReal_integral_eq_lintegral_ofReal (hf_slice_int x)
      (ae_of_all _ fun y => hf_nn (x, y))
    rw [hf_lint x] at h
    have hnn : 0 ≤ ∫ y, f (x, y) ∂γ₁ := integral_nonneg fun y => hf_nn (x, y)
    have htr := congrArg ENNReal.toReal h
    simpa [ENNReal.toReal_ofReal hnn] using htr
  let m : 𝓧 × Ω → ℝ := fun p => min (f p) 1
  have hm_meas : Measurable m := hf_meas.min measurable_const
  have hm_nn : ∀ p, 0 ≤ m p := fun p => le_min (hf_nn p) zero_le_one
  have hm_le_one : ∀ p, m p ≤ 1 := fun _ => min_le_right _ _
  have hm_le_f : ∀ p, m p ≤ f p := fun _ => min_le_left _ _
  have hm_slice_int : ∀ x : 𝓧, Integrable (fun y => m (x, y)) γ₁ := by
    intro x
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (hm_meas.comp measurable_prodMk_left).aestronglyMeasurable ?_
    exact ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (hm_nn (x, y))]; exact hm_le_one (x, y)
  let a : 𝓧 → ℝ := fun x => ∫ y, m (x, y) ∂γ₁
  have ha_meas : Measurable a := hm_meas.stronglyMeasurable.integral_prod_right'.measurable
  have ha_le_one : ∀ x, a x ≤ 1 := fun x => by
    calc ∫ y, m (x, y) ∂γ₁ ≤ ∫ _y, (1 : ℝ) ∂γ₁ :=
          integral_mono (hm_slice_int x) (integrable_const 1) fun y => hm_le_one (x, y)
      _ = 1 := by simp
  have hsub_f_lint : ∀ x : 𝓧,
      ∫⁻ y, ENNReal.ofReal (f (x, y) - m (x, y)) ∂γ₁ = ENNReal.ofReal (1 - a x) := by
    intro x
    have hint : Integrable (fun y => f (x, y) - m (x, y)) γ₁ :=
      (hf_slice_int x).sub (hm_slice_int x)
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun y => sub_nonneg.mpr (hm_le_f (x, y))),
      integral_sub (hf_slice_int x) (hm_slice_int x), hf_slice_one x]
  have hsub_one_lint : ∀ x : 𝓧,
      ∫⁻ y, ENNReal.ofReal (1 - m (x, y)) ∂γ₁ = ENNReal.ofReal (1 - a x) := by
    intro x
    have hint : Integrable (fun y => 1 - m (x, y)) γ₁ :=
      (integrable_const 1).sub (hm_slice_int x)
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun y => sub_nonneg.mpr (hm_le_one (x, y))),
      integral_sub (integrable_const 1) (hm_slice_int x), integral_const]
    simp [a]
  let diag : Ω → Ω × Ω := fun y => (y, y)
  have hdiag_meas : Measurable diag := measurable_id.prodMk measurable_id
  let resDens : 𝓧 → Ω × Ω → ℝ≥0∞ := fun x yy =>
    ENNReal.ofReal ((f (x, yy.1) - m (x, yy.1)) * (1 - m (x, yy.2)) / (1 - a x))
  let C_diag : 𝓧 → Measure (Ω × Ω) := fun x =>
    (γ₁.withDensity fun y => ENNReal.ofReal (m (x, y))).map diag
  let C_res : 𝓧 → Measure (Ω × Ω) := fun x =>
    (γ₁.prod γ₁).withDensity (resDens x)
  let C_fun : 𝓧 → Measure (Ω × Ω) := fun x => C_diag x + C_res x
  have hC_meas : Measurable C_fun := by
    refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
    have hd : (fun x => C_diag x S) = fun x =>
        ∫⁻ y, ENNReal.ofReal (m (x, y)) * (diag ⁻¹' S).indicator 1 y ∂γ₁ := by
      funext x
      dsimp [C_diag]
      rw [Measure.map_apply hdiag_meas hS, withDensity_apply _ (hdiag_meas hS),
        ← lintegral_indicator (hdiag_meas hS)]
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ diag ⁻¹' S <;> simp [hy]
    have hr : (fun x => C_res x S) = fun x =>
        ∫⁻ yy, resDens x yy * S.indicator 1 yy ∂(γ₁.prod γ₁) := by
      funext x
      dsimp [C_res]
      rw [withDensity_apply _ hS, ← lintegral_indicator hS]
      refine lintegral_congr fun yy => ?_
      by_cases hyy : yy ∈ S <;> simp [hyy]
    have hsum_fn : (fun x => C_diag x S + C_res x S) = fun x =>
        (∫⁻ y, ENNReal.ofReal (m (x, y)) * (diag ⁻¹' S).indicator 1 y ∂γ₁) +
        (∫⁻ yy, resDens x yy * S.indicator 1 yy ∂(γ₁.prod γ₁)) :=
      funext fun x => by rw [congrFun hd x, congrFun hr x]
    change Measurable fun x => C_diag x S + C_res x S
    rw [hsum_fn]
    have hmd : Measurable (fun p : 𝓧 × Ω =>
        ENNReal.ofReal (m p) * (diag ⁻¹' S).indicator 1 p.2) :=
      hm_meas.ennreal_ofReal.mul ((measurable_const.indicator (hdiag_meas hS)).comp measurable_snd)
    have hmr : Measurable (fun p : 𝓧 × (Ω × Ω) =>
        resDens p.1 p.2 * S.indicator 1 p.2) := by
      have h1 : Measurable (fun p : 𝓧 × (Ω × Ω) => f (p.1, p.2.1) - m (p.1, p.2.1)) :=
        (hf_meas.sub hm_meas).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
      have h2 : Measurable (fun p : 𝓧 × (Ω × Ω) => 1 - m (p.1, p.2.2)) :=
        (measurable_const.sub hm_meas).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
      have h3 : Measurable (fun p : 𝓧 × (Ω × Ω) => 1 - a p.1) :=
        measurable_const.sub (ha_meas.comp measurable_fst)
      exact (((h1.mul h2).div h3).ennreal_ofReal).mul
        ((measurable_const.indicator hS).comp measurable_snd)
    exact hmd.lintegral_prod_right'.add hmr.lintegral_prod_right'
  have hC_fst : ∀ x : 𝓧, (C_fun x).map Prod.fst =
      γ₁.withDensity (fun y => ENNReal.ofReal (f (x, y))) := by
    intro x
    ext B hB
    have hd_fst : (C_diag x).map Prod.fst B =
        ∫⁻ y in B, ENNReal.ofReal (m (x, y)) ∂γ₁ := by
      dsimp [C_diag]
      rw [Measure.map_map measurable_fst hdiag_meas]
      have hid : Prod.fst ∘ diag = id := rfl
      rw [hid, Measure.map_id, withDensity_apply _ hB]
    have hr_fst : (C_res x).map Prod.fst B =
        ∫⁻ y in B, ENNReal.ofReal (f (x, y) - m (x, y)) ∂γ₁ := by
      dsimp [C_res]
      rw [Measure.map_apply measurable_fst hB]
      have hpre : Prod.fst ⁻¹' B = B ×ˢ (univ : Set Ω) := by ext yy; simp
      rw [hpre, withDensity_apply _ (hB.prod .univ), ← lintegral_indicator (hB.prod .univ)]
      have hmeas_ind : Measurable ((B ×ˢ (univ : Set Ω)).indicator (resDens x)) := by
        have h1 : Measurable (fun yy : Ω × Ω =>
            ((f (x, yy.1) - m (x, yy.1)) * (1 - m (x, yy.2)) / (1 - a x))) :=
          ((((hf_meas.sub hm_meas).comp (measurable_const.prodMk measurable_fst)).mul
            ((measurable_const.sub hm_meas).comp (measurable_const.prodMk measurable_snd))).div_const _)
        exact h1.ennreal_ofReal.indicator (hB.prod .univ)
      rw [lintegral_prod _ hmeas_ind.aemeasurable, ← lintegral_indicator hB]
      rcases lt_or_eq_of_le (sub_nonneg.mpr (ha_le_one x)) with hpos | hzero
      · refine lintegral_congr fun y => ?_
        by_cases hy : y ∈ B
        · have hrew : (fun y' : Ω => (B ×ˢ (univ : Set Ω)).indicator (resDens x) (y, y')) =
              fun y' => ENNReal.ofReal ((f (x, y) - m (x, y)) / (1 - a x)) *
                ENNReal.ofReal (1 - m (x, y')) := by
            funext y'
            have hmem : (y, y') ∈ B ×ˢ (univ : Set Ω) := ⟨hy, trivial⟩
            rw [indicator_of_mem hmem]
            dsimp [resDens]
            rw [mul_div_right_comm, ENNReal.ofReal_mul (div_nonneg (sub_nonneg.mpr (hm_le_f (x, y))) hpos.le)]
          have hm_sub : Measurable (fun y' : Ω => ENNReal.ofReal (1 - m (x, y'))) :=
            (measurable_const.sub (hm_meas.comp (measurable_const.prodMk measurable_id))).ennreal_ofReal
          simp only [hy, indicator_of_mem, hrew]
          rw [lintegral_const_mul _ hm_sub,
            hsub_one_lint x, ← ENNReal.ofReal_mul (div_nonneg (sub_nonneg.mpr (hm_le_f (x, y))) hpos.le),
            div_mul_cancel₀ _ hpos.ne']
        · have hrew : (fun y' : Ω => (B ×ˢ (univ : Set Ω)).indicator (resDens x) (y, y')) =
              fun _ => 0 := by
            funext y'
            have hmem : (y, y') ∉ B ×ˢ (univ : Set Ω) := fun h => hy h.1
            simp [hmem]
          rw [hrew]
          simp [hy]
      · have hzero' : 1 - a x = 0 := hzero.symm
        have hlhs0 : ∫⁻ y, (∫⁻ y', (B ×ˢ (univ : Set Ω)).indicator (resDens x) (y, y') ∂γ₁) ∂γ₁ = 0 := by
          refine (lintegral_eq_zero_iff ?_).mpr (ae_of_all _ fun y => ?_)
          · exact hmeas_ind.lintegral_prod_right'
          · refine (lintegral_eq_zero_iff (hmeas_ind.comp measurable_prodMk_left)).mpr (ae_of_all _ fun y' => ?_)
            change (B ×ˢ (univ : Set Ω)).indicator (resDens x) (y, y') = 0
            by_cases hy : y ∈ B
            · have hmem : (y, y') ∈ B ×ˢ (univ : Set Ω) := ⟨hy, trivial⟩
              rw [indicator_of_mem hmem]
              simp [resDens, hzero']
            · have hmem : (y, y') ∉ B ×ˢ (univ : Set Ω) := fun h => hy h.1
              simp [hmem]
        have hrhs0 : ∫⁻ y, B.indicator (fun y => ENNReal.ofReal (f (x, y) - m (x, y))) y ∂γ₁ = 0 := by
          refine le_antisymm ?_ zero_le
          calc ∫⁻ y, B.indicator (fun y => ENNReal.ofReal (f (x, y) - m (x, y))) y ∂γ₁
              ≤ ∫⁻ y, ENNReal.ofReal (f (x, y) - m (x, y)) ∂γ₁ := by
                refine lintegral_mono fun y => ?_
                by_cases hy : y ∈ B <;> simp [hy]
            _ = ENNReal.ofReal (1 - a x) := hsub_f_lint x
            _ = 0 := by simp [hzero']
        rw [hlhs0, hrhs0]
    have hm_y : Measurable (fun y : Ω => ENNReal.ofReal (m (x, y))) :=
      (hm_meas.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
    dsimp [C_fun]
    rw [Measure.map_add _ _ measurable_fst, Measure.add_apply, hd_fst, hr_fst,
      withDensity_apply _ hB, ← lintegral_add_left hm_y]
    refine lintegral_congr fun y => ?_
    rw [← ENNReal.ofReal_add (hm_nn (x, y)) (sub_nonneg.mpr (hm_le_f (x, y))), add_sub_cancel]
  have hC_snd : ∀ x : 𝓧, (C_fun x).map Prod.snd = γ₁ := by
    intro x
    ext B hB
    have hd_snd : (C_diag x).map Prod.snd B =
        ∫⁻ y in B, ENNReal.ofReal (m (x, y)) ∂γ₁ := by
      dsimp [C_diag]
      rw [Measure.map_map measurable_snd hdiag_meas]
      have hid : Prod.snd ∘ diag = id := rfl
      rw [hid, Measure.map_id, withDensity_apply _ hB]
    have hr_snd : (C_res x).map Prod.snd B =
        ∫⁻ y in B, ENNReal.ofReal (1 - m (x, y)) ∂γ₁ := by
      dsimp [C_res]
      rw [Measure.map_apply measurable_snd hB]
      have hpre : Prod.snd ⁻¹' B = (univ : Set Ω) ×ˢ B := by ext yy; simp
      rw [hpre, withDensity_apply _ (MeasurableSet.univ.prod hB),
        ← lintegral_indicator (MeasurableSet.univ.prod hB)]
      have hmeas_ind : Measurable (((univ : Set Ω) ×ˢ B).indicator (resDens x)) := by
        have h1 : Measurable (fun yy : Ω × Ω =>
            ((f (x, yy.1) - m (x, yy.1)) * (1 - m (x, yy.2)) / (1 - a x))) :=
          ((((hf_meas.sub hm_meas).comp (measurable_const.prodMk measurable_fst)).mul
            ((measurable_const.sub hm_meas).comp (measurable_const.prodMk measurable_snd))).div_const _)
        exact h1.ennreal_ofReal.indicator (MeasurableSet.univ.prod hB)
      rw [lintegral_prod_symm _ hmeas_ind.aemeasurable, ← lintegral_indicator hB]
      rcases lt_or_eq_of_le (sub_nonneg.mpr (ha_le_one x)) with hpos | hzero
      · refine lintegral_congr fun y' => ?_
        by_cases hy' : y' ∈ B
        · have hrew : (fun y : Ω => ((univ : Set Ω) ×ˢ B).indicator (resDens x) (y, y')) =
              fun y => ENNReal.ofReal ((1 - m (x, y')) / (1 - a x)) *
                ENNReal.ofReal (f (x, y) - m (x, y)) := by
            funext y
            have hmem : (y, y') ∈ (univ : Set Ω) ×ˢ B := ⟨trivial, hy'⟩
            rw [indicator_of_mem hmem]
            dsimp [resDens]
            rw [mul_comm (f (x, y) - m (x, y)), mul_div_right_comm,
              ENNReal.ofReal_mul (div_nonneg (sub_nonneg.mpr (hm_le_one (x, y'))) hpos.le)]
          have hfm_sub : Measurable (fun y : Ω => ENNReal.ofReal (f (x, y) - m (x, y))) :=
            ((hf_meas.sub hm_meas).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
          simp only [hy', indicator_of_mem, hrew]
          rw [lintegral_const_mul _ hfm_sub,
            hsub_f_lint x, ← ENNReal.ofReal_mul (div_nonneg (sub_nonneg.mpr (hm_le_one (x, y'))) hpos.le),
            div_mul_cancel₀ _ hpos.ne']
        · have hrew : (fun y : Ω => ((univ : Set Ω) ×ˢ B).indicator (resDens x) (y, y')) =
              fun _ => 0 := by
            funext y
            have hmem : (y, y') ∉ (univ : Set Ω) ×ˢ B := fun h => hy' h.2
            simp [hmem]
          rw [hrew]
          simp [hy']
      · have hzero' : 1 - a x = 0 := hzero.symm
        have hlhs0 : ∫⁻ y', (∫⁻ y, ((univ : Set Ω) ×ˢ B).indicator (resDens x) (y, y') ∂γ₁) ∂γ₁ = 0 := by
          refine (lintegral_eq_zero_iff ?_).mpr (ae_of_all _ fun y' => ?_)
          · exact hmeas_ind.lintegral_prod_left'
          · refine (lintegral_eq_zero_iff (hmeas_ind.comp measurable_prodMk_right)).mpr (ae_of_all _ fun y => ?_)
            change ((univ : Set Ω) ×ˢ B).indicator (resDens x) (y, y') = 0
            by_cases hy' : y' ∈ B
            · have hmem : (y, y') ∈ (univ : Set Ω) ×ˢ B := ⟨trivial, hy'⟩
              rw [indicator_of_mem hmem]
              simp [resDens, hzero']
            · have hmem : (y, y') ∉ (univ : Set Ω) ×ˢ B := fun h => hy' h.2
              simp [hmem]
        have hrhs0 : ∫⁻ y', B.indicator (fun y' => ENNReal.ofReal (1 - m (x, y'))) y' ∂γ₁ = 0 := by
          refine le_antisymm ?_ zero_le
          calc ∫⁻ y', B.indicator (fun y' => ENNReal.ofReal (1 - m (x, y'))) y' ∂γ₁
              ≤ ∫⁻ y', ENNReal.ofReal (1 - m (x, y')) ∂γ₁ := by
                refine lintegral_mono fun y' => ?_
                by_cases hy' : y' ∈ B <;> simp [hy']
            _ = ENNReal.ofReal (1 - a x) := hsub_one_lint x
            _ = 0 := by simp [hzero']
        rw [hlhs0, hrhs0]
    have hm_y : Measurable (fun y : Ω => ENNReal.ofReal (m (x, y))) :=
      (hm_meas.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
    dsimp [C_fun]
    rw [Measure.map_add _ _ measurable_snd, Measure.add_apply, hd_snd, hr_snd,
      ← lintegral_add_left hm_y]
    have h1 : (fun y : Ω => ENNReal.ofReal (m (x, y)) + ENNReal.ofReal (1 - m (x, y))) =
        fun _ => (1 : ℝ≥0∞) := by
      funext y
      rw [← ENNReal.ofReal_add (hm_nn (x, y)) (sub_nonneg.mpr (hm_le_one (x, y))),
        add_sub_cancel, ENNReal.ofReal_one]
    rw [h1, setLIntegral_one]
  let CK : Kernel 𝓧 (Ω × Ω) := ⟨C_fun, hC_meas⟩
  have : IsMarkovKernel CK := ⟨fun x => ⟨by
    change C_fun x univ = 1
    have := congrArg (fun μ => μ univ) (hC_snd x)
    simpa [Measure.map_apply measurable_snd .univ] using this⟩⟩
  let CK' : Kernel (𝓧 × 𝓧) (Ω × Ω) := Kernel.comap CK Prod.fst measurable_fst
  let cpl_joint : Measure ((𝓧 × 𝓧) × (Ω × Ω)) := cpl₀ ⊗ₘ CK'
  let swapMap : ((𝓧 × 𝓧) × (Ω × Ω)) → ((𝓧 × Ω) × (𝓧 × Ω)) :=
    fun r => ((r.1.1, r.2.1), (r.1.2, r.2.2))
  have hswap_meas : Measurable swapMap :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  let cpl₁ : Measure ((𝓧 × Ω) × (𝓧 × Ω)) := cpl_joint.map swapMap
  have : IsProbabilityMeasure cpl_joint := inferInstance
  have : IsProbabilityMeasure cpl₁ := isProb_map cpl_joint hswap_meas
  refine ⟨cpl₁, inferInstance, ?_, ?_, ?_, ?_⟩
  · -- First marginal: `cpl₁.map Prod.fst = P`
    ext S hS
    rw [Measure.map_apply measurable_fst hS, Measure.map_apply hswap_meas (measurable_fst hS)]
    dsimp [cpl_joint]
    rw [Measure.compProd_apply (hswap_meas (measurable_fst hS))]
    have hker_eq : ∀ q : 𝓧 × 𝓧,
        CK' q (Prod.mk q ⁻¹' (swapMap ⁻¹' (Prod.fst ⁻¹' S))) =
          ((C_fun q.1).map Prod.fst) (Prod.mk q.1 ⁻¹' S) := by
      intro q
      change C_fun q.1 {yy | (q.1, yy.1) ∈ S} = _
      rw [Measure.map_apply measurable_fst (measurable_prodMk_left hS)]
      rfl
    simp_rw [hker_eq]
    have hmeas_sec : Measurable (fun x : 𝓧 => ((C_fun x).map Prod.fst) (Prod.mk x ⁻¹' S)) := by
      have hsec : ∀ x : 𝓧, ((C_fun x).map Prod.fst) (Prod.mk x ⁻¹' S) =
          ∫⁻ y, ENNReal.ofReal (f (x, y)) * S.indicator 1 (x, y) ∂γ₁ := by
        intro x
        rw [hC_fst x, withDensity_apply _ (measurable_prodMk_left hS),
          ← lintegral_indicator (measurable_prodMk_left hS)]
        refine lintegral_congr fun y => ?_
        by_cases hxy : (x, y) ∈ S <;> simp [hxy]
      simp_rw [hsec]
      exact (hf_meas.ennreal_ofReal.mul (measurable_const.indicator hS)).lintegral_prod_right'
    have hpull : ∫⁻ q : 𝓧 × 𝓧, ((C_fun q.1).map Prod.fst) (Prod.mk q.1 ⁻¹' S) ∂cpl₀ =
        ∫⁻ x : 𝓧, ((C_fun x).map Prod.fst) (Prod.mk x ⁻¹' S) ∂P₀ := by
      dsimp [P₀]
      rw [← hcpl₀_fst, lintegral_map hmeas_sec measurable_fst]
    rw [hpull, ← hP_wd, withDensity_apply _ hS, ← lintegral_indicator hS,
      lintegral_prod _ ((hf_meas.ennreal_ofReal.indicator hS).aemeasurable)]
    refine lintegral_congr fun x => ?_
    rw [hC_fst x, withDensity_apply _ (measurable_prodMk_left hS),
      ← lintegral_indicator (measurable_prodMk_left hS)]
    refine lintegral_congr fun y => ?_
    by_cases hxy : (x, y) ∈ S <;> simp [hxy]
  · -- Second marginal: `cpl₁.map Prod.snd = ν.prod γ₁`
    symm
    refine Measure.prod_eq fun A B hA hB => ?_
    symm
    rw [Measure.map_apply measurable_snd (hA.prod hB),
      Measure.map_apply hswap_meas (measurable_snd (hA.prod hB))]
    dsimp [cpl_joint]
    rw [Measure.compProd_apply (hswap_meas (measurable_snd (hA.prod hB)))]
    have hker_eq : ∀ q : 𝓧 × 𝓧,
        CK' q (Prod.mk q ⁻¹' (swapMap ⁻¹' (Prod.snd ⁻¹' (A ×ˢ B)))) =
          A.indicator (fun _ => γ₁ B) q.2 := by
      intro q
      by_cases hq : q.2 ∈ A
      · have hset : Prod.mk q ⁻¹' (swapMap ⁻¹' (Prod.snd ⁻¹' (A ×ˢ B))) = Prod.snd ⁻¹' B := by
          ext yy; simp [swapMap, hq]
        rw [indicator_of_mem hq]
        change C_fun q.1 (Prod.mk q ⁻¹' (swapMap ⁻¹' (Prod.snd ⁻¹' (A ×ˢ B)))) = γ₁ B
        rw [hset, ← Measure.map_apply measurable_snd hB, hC_snd q.1]
      · have hset : Prod.mk q ⁻¹' (swapMap ⁻¹' (Prod.snd ⁻¹' (A ×ˢ B))) = ∅ := by
          ext yy; simp [swapMap, hq]
        rw [indicator_of_notMem hq]
        change C_fun q.1 (Prod.mk q ⁻¹' (swapMap ⁻¹' (Prod.snd ⁻¹' (A ×ˢ B)))) = 0
        rw [hset, measure_empty]
    simp_rw [hker_eq]
    have hind_comp : (fun q : 𝓧 × 𝓧 => A.indicator (fun _ => γ₁ B) q.2) =
        (Prod.snd ⁻¹' A).indicator (fun _ => γ₁ B) := by
      funext q; by_cases hq : q.2 ∈ A <;> simp [hq]
    rw [hind_comp, lintegral_indicator_const (measurable_snd hA),
      ← Measure.map_apply measurable_snd hA, hcpl₀_snd, mul_comm]
  · -- Prefix marginal: `cpl₁.map (fun r => (r.1.1, r.2.1)) = cpl₀`
    have hpre_meas : Measurable (fun r : (𝓧 × Ω) × (𝓧 × Ω) => (r.1.1, r.2.1)) :=
      (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
    have hcomp : (fun r : (𝓧 × Ω) × (𝓧 × Ω) => (r.1.1, r.2.1)) ∘ swapMap = Prod.fst := rfl
    dsimp [cpl₁]
    rw [Measure.map_map hpre_meas hswap_meas, hcomp]
    exact Measure.fst_compProd cpl₀ CK'
  · -- Mismatch probability bound via Pollard-Pinsker
    let D_ne : Set (Ω × Ω) := {yy | yy.1 ≠ yy.2}
    have hD_meas : MeasurableSet D_ne := (measurableSet_eq_fun measurable_fst measurable_snd).compl
    let E_ne : Set ((𝓧 × Ω) × (𝓧 × Ω)) := {r | r.1.2 ≠ r.2.2}
    have hE_meas : MeasurableSet E_ne :=
      (measurableSet_eq_fun (measurable_snd.comp measurable_fst)
        (measurable_snd.comp measurable_snd)).compl
    have hC_ne_le : ∀ x : 𝓧, C_fun x D_ne ≤ ENNReal.ofReal (1 - a x) := by
      intro x
      dsimp [C_fun]
      have hd0 : C_diag x D_ne = 0 := by
        dsimp [C_diag]
        rw [Measure.map_apply hdiag_meas hD_meas]
        have hempty : diag ⁻¹' D_ne = ∅ := by ext y; simp [diag, D_ne]
        rw [hempty, measure_empty]
      rw [hd0, zero_add]
      calc C_res x D_ne ≤ C_res x univ := measure_mono (subset_univ _)
        _ = ((C_res x).map Prod.snd) univ := by
            rw [Measure.map_apply measurable_snd .univ, preimage_univ]
        _ ≤ ENNReal.ofReal (1 - a x) := by
            dsimp [C_res]
            rw [Measure.map_apply measurable_snd .univ, preimage_univ, withDensity_apply _ .univ,
              Measure.restrict_univ]
            have hmeas_r : Measurable (resDens x) := by
              have h1 : Measurable (fun yy : Ω × Ω =>
                  ((f (x, yy.1) - m (x, yy.1)) * (1 - m (x, yy.2)) / (1 - a x))) :=
                ((((hf_meas.sub hm_meas).comp (measurable_const.prodMk measurable_fst)).mul
                  ((measurable_const.sub hm_meas).comp (measurable_const.prodMk measurable_snd))).div_const _)
              exact h1.ennreal_ofReal
            rw [lintegral_prod _ hmeas_r.aemeasurable]
            rcases lt_or_eq_of_le (sub_nonneg.mpr (ha_le_one x)) with hpos | hzero
            · have hm_sub : Measurable (fun y' : Ω => ENNReal.ofReal (1 - m (x, y'))) :=
                (measurable_const.sub (hm_meas.comp (measurable_const.prodMk measurable_id))).ennreal_ofReal
              have hinner : ∀ y : Ω, ∫⁻ y', resDens x (y, y') ∂γ₁ =
                  ENNReal.ofReal (f (x, y) - m (x, y)) := by
                intro y
                have hrew : (fun y' : Ω => resDens x (y, y')) =
                    fun y' => ENNReal.ofReal ((f (x, y) - m (x, y)) / (1 - a x)) *
                      ENNReal.ofReal (1 - m (x, y')) := by
                  funext y'
                  dsimp [resDens]
                  rw [mul_div_right_comm,
                    ENNReal.ofReal_mul (div_nonneg (sub_nonneg.mpr (hm_le_f (x, y))) hpos.le)]
                rw [hrew, lintegral_const_mul _ hm_sub,
                  hsub_one_lint x,
                  ← ENNReal.ofReal_mul (div_nonneg (sub_nonneg.mpr (hm_le_f (x, y))) hpos.le),
                  div_mul_cancel₀ _ hpos.ne']
              simp_rw [hinner, hsub_f_lint x, le_rfl]
            · have hzero' : 1 - a x = 0 := hzero.symm
              simp [resDens, hzero']
    have hcpl₁_ne : cpl₁ E_ne ≤ ∫⁻ x, ENNReal.ofReal (1 - a x) ∂P₀ := by
      dsimp [cpl₁]
      rw [Measure.map_apply hswap_meas hE_meas]
      dsimp [cpl_joint]
      rw [Measure.compProd_apply (hswap_meas hE_meas)]
      have hsec : ∀ q : 𝓧 × 𝓧, CK' q (Prod.mk q ⁻¹' (swapMap ⁻¹' E_ne)) = C_fun q.1 D_ne :=
        fun _ => rfl
      simp_rw [hsec]
      calc ∫⁻ q, C_fun q.1 D_ne ∂cpl₀
          ≤ ∫⁻ q, ENNReal.ofReal (1 - a q.1) ∂cpl₀ := lintegral_mono fun q => hC_ne_le q.1
        _ = ∫⁻ x, ENNReal.ofReal (1 - a x) ∂P₀ := by
            have hma : Measurable (fun x : 𝓧 => ENNReal.ofReal (1 - a x)) :=
              (measurable_const.sub ha_meas).ennreal_ofReal
            dsimp [P₀]
            rw [← hcpl₀_fst, lintegral_map hma measurable_fst]
    have hf_int_joint : Integrable f (P₀.prod γ₁) :=
      (Measure.integrable_toReal_rnDeriv (μ := P) (ν := P₀.prod γ₁)).congr hf_ae.symm
    have hf_one_joint : ∫ p, f p ∂(P₀.prod γ₁) = 1 := by
      rw [integral_prod _ hf_int_joint]
      simp_rw [hf_slice_one]
      simp
    have hkl_int_joint : Integrable (fun p => klFun (f p)) (P₀.prod γ₁) := by
      have h0 : Integrable (fun p => klFun (f₀ p)) (P₀.prod γ₁) :=
        (integrable_klFun_rnDeriv_iff h_ac).mpr hllr_int
      exact h0.congr (hf_ae.symm.fun_comp klFun)
    have hkl_eq_joint : ∫ p, klFun (f p) ∂(P₀.prod γ₁) = (klDiv P (P₀.prod γ₁)).toReal := by
      rw [toReal_klDiv_eq_integral_klFun h_ac]
      exact integral_congr_ae (hf_ae.fun_comp klFun)
    have habs_int_joint : Integrable (fun p => |f p - 1|) (P₀.prod γ₁) :=
      (hf_int_joint.sub (integrable_const 1)).abs
    have ha_int : Integrable (fun x => 1 - a x) P₀ := by
      have hm_int_joint : Integrable m (P₀.prod γ₁) := by
        refine Integrable.mono' (integrable_const (1 : ℝ)) hm_meas.aestronglyMeasurable ?_
        exact ae_of_all _ fun p => by rw [Real.norm_eq_abs, abs_of_nonneg (hm_nn p)]; exact hm_le_one p
      exact (integrable_const 1).sub hm_int_joint.integral_prod_left
    have ha_eq_half : ∫ x, (1 - a x) ∂P₀ = (1 / 2) * ∫ p, |f p - 1| ∂(P₀.prod γ₁) := by
      have hslice_eq : ∀ x : 𝓧, 1 - a x = (1 / 2) * ∫ y, |f (x, y) - 1| ∂γ₁ := by
        intro x
        have h1 : 1 - a x = ∫ y, (1 - m (x, y)) ∂γ₁ := by
          rw [integral_sub (integrable_const 1) (hm_slice_int x), integral_const]
          simp [a]
        rw [h1]
        have h2 : (fun y : Ω => 1 - m (x, y)) =
            fun y => (1 / 2) * |f (x, y) - 1| - (1 / 2) * (f (x, y) - 1) := by
          funext y; exact one_sub_min_eq_half_abs
        have hint_sub : Integrable (fun y : Ω => f (x, y) - 1) γ₁ :=
          (hf_slice_int x).sub (integrable_const 1)
        have hint_l : Integrable (fun y : Ω => (1 / 2) * |f (x, y) - 1|) γ₁ :=
          hint_sub.abs.const_mul (1 / 2)
        have hint_r : Integrable (fun y : Ω => (1 / 2) * (f (x, y) - 1)) γ₁ :=
          hint_sub.const_mul (1 / 2)
        rw [h2, integral_sub hint_l hint_r, integral_const_mul, integral_const_mul,
          integral_sub (hf_slice_int x) (integrable_const 1), hf_slice_one x, integral_const]
        simp
      simp_rw [hslice_eq]
      rw [integral_const_mul, ← integral_prod _ habs_int_joint]
    have hreal_le : cpl₁.real E_ne ≤ (1 / 2) * ∫ p, |f p - 1| ∂(P₀.prod γ₁) := by
      rw [Measure.real]
      have hrhs_eq : ∫⁻ x, ENNReal.ofReal (1 - a x) ∂P₀ =
          ENNReal.ofReal (∫ x, (1 - a x) ∂P₀) :=
        (ofReal_integral_eq_lintegral_ofReal ha_int
          (ae_of_all _ fun x => sub_nonneg.mpr (ha_le_one x))).symm
      rw [hrhs_eq, ha_eq_half] at hcpl₁_ne
      have hnn : 0 ≤ (1 / 2) * ∫ p, |f p - 1| ∂(P₀.prod γ₁) :=
        mul_nonneg (by positivity) (integral_nonneg fun _ => abs_nonneg _)
      calc (cpl₁ E_ne).toReal
          ≤ (ENNReal.ofReal ((1 / 2) * ∫ p, |f p - 1| ∂(P₀.prod γ₁))).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hcpl₁_ne
        _ = (1 / 2) * ∫ p, |f p - 1| ∂(P₀.prod γ₁) := ENNReal.toReal_ofReal hnn
    have hpinsker := sq_integral_abs_sub_one_le_two_integral_klFun (P₀.prod γ₁)
      f hf_nn hf_int_joint hf_one_joint hkl_int_joint
    rw [hkl_eq_joint] at hpinsker
    have hne_nn : 0 ≤ cpl₁.real E_ne := measureReal_nonneg
    calc (cpl₁.real E_ne) ^ 2
        ≤ ((1 / 2) * ∫ p, |f p - 1| ∂(P₀.prod γ₁)) ^ 2 := sq_le_sq' (by linarith) hreal_le
      _ = (1 / 4) * (∫ p, |f p - 1| ∂(P₀.prod γ₁)) ^ 2 := by ring
      _ ≤ (1 / 4) * (2 * (klDiv P (P₀.prod γ₁)).toReal) := by linarith
      _ = (klDiv P (P₀.prod γ₁)).toReal / 2 := by ring

private lemma sequential_maximal_coupling_fin
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    (γ₁ : Measure Ω) [IsProbabilityMeasure γ₁] :
    ∀ (m : ℕ) (P : Measure (Fin m → Ω)) [IsProbabilityMeasure P],
      klDiv P (Measure.pi fun _ : Fin m => γ₁) ≠ ⊤ →
      ∃ cpl : Measure ((Fin m → Ω) × (Fin m → Ω)),
        IsProbabilityMeasure cpl ∧
        cpl.map Prod.fst = P ∧
        cpl.map Prod.snd = Measure.pi (fun _ : Fin m => γ₁) ∧
        ∑ k : Fin m, (cpl.real {q | q.1 k ≠ q.2 k}) ^ 2 ≤
          (klDiv P (Measure.pi fun _ : Fin m => γ₁)).toReal / 2 := by
  intro m
  induction m with
  | zero =>
    intro P hP _
    let Q₀ : Measure (Fin 0 → Ω) := Measure.pi (fun _ : Fin 0 => γ₁)
    have hPQ : P = Q₀ := by
      ext s _
      by_cases hmem : (Fin.elim0 : Fin 0 → Ω) ∈ s
      · have huniv : s = univ := by
          ext x; simp only [mem_univ, iff_true]
          have hx : x = Fin.elim0 := funext fun i => Fin.elim0 i
          rwa [hx]
        rw [huniv, measure_univ, measure_univ]
      · have hempty : s = ∅ := by
          ext x; simp only [mem_empty_iff_false, iff_false]
          have hx : x = Fin.elim0 := funext fun i => Fin.elim0 i
          rwa [hx]
        rw [hempty, measure_empty, measure_empty]
    let dmap : (Fin 0 → Ω) → (Fin 0 → Ω) × (Fin 0 → Ω) := fun x => (x, x)
    have hd_meas : Measurable dmap := measurable_id.prodMk measurable_id
    let cpl : Measure ((Fin 0 → Ω) × (Fin 0 → Ω)) := P.map dmap
    have : IsProbabilityMeasure cpl := isProb_map P hd_meas
    refine ⟨cpl, inferInstance, ?_, ?_, ?_⟩
    · dsimp [cpl]
      rw [Measure.map_map measurable_fst hd_meas]
      exact Measure.map_id
    · dsimp [cpl]
      rw [Measure.map_map measurable_snd hd_meas]
      have hid2 : Prod.snd ∘ dmap = id := rfl
      rw [hid2, Measure.map_id, hPQ]
    · simp only [Finset.univ_eq_empty, Finset.sum_empty]
      exact div_nonneg ENNReal.toReal_nonneg zero_le_two
  | succ m ih =>
    intro P hP hkl
    let γₘ : Measure (Fin m → Ω) := Measure.pi (fun _ : Fin m => γ₁)
    let γₘ₁ : Measure (Fin (m + 1) → Ω) := Measure.pi (fun _ : Fin (m + 1) => γ₁)
    let e : (Fin (m + 1) → Ω) ≃ᵐ (Fin m → Ω) × Ω :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Ω) 0).trans
        MeasurableEquiv.prodComm
    have hmp_e : MeasurePreserving e γₘ₁ (γₘ.prod γ₁) := by
      have h1 : MeasurePreserving
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Ω) 0)
          γₘ₁ (γ₁.prod γₘ) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => γ₁) 0
      have h2 : MeasurePreserving
          (MeasurableEquiv.prodComm : Ω × (Fin m → Ω) ≃ᵐ (Fin m → Ω) × Ω)
          (γ₁.prod γₘ) (γₘ.prod γ₁) :=
        ⟨MeasurableEquiv.prodComm.measurable, Measure.prod_swap⟩
      exact h2.comp h1
    let P' : Measure ((Fin m → Ω) × Ω) := P.map e
    have : IsProbabilityMeasure P' := isProb_map P e.measurable
    have hkl_e : klDiv P' (γₘ.prod γ₁) = klDiv P γₘ₁ := by
      rw [← hmp_e.map_eq]
      exact klDiv_map_measurableEquiv P γₘ₁ e
    have hkl_split : klDiv P' (γₘ.prod γ₁) = klDiv P'.fst γₘ + klDiv P' (P'.fst.prod γ₁) :=
      klDiv_prod_eq_add_gen P' γₘ γ₁
    have hkl'_ne_top : klDiv P' (γₘ.prod γ₁) ≠ ⊤ := by rwa [hkl_e]
    have hkl_fst_ne_top : klDiv P'.fst γₘ ≠ ⊤ := by
      intro htop
      apply hkl'_ne_top
      simp [hkl_split, htop]
    have hkl_cond_ne_top : klDiv P' (P'.fst.prod γ₁) ≠ ⊤ := by
      intro htop
      apply hkl'_ne_top
      simp [hkl_split, htop]
    have : IsProbabilityMeasure P'.fst := isProb_map P' measurable_fst
    obtain ⟨cpl₀, hcpl₀_prob, hcpl₀_fst, hcpl₀_snd, hcpl₀_sum⟩ := ih P'.fst hkl_fst_ne_top
    obtain ⟨cpl₁, hcpl₁_prob, hcpl₁_fst, hcpl₁_snd, hcpl₁_pre, hcpl₁_last⟩ :=
      maximal_coupling_step γ₁ P' γₘ hkl_cond_ne_top cpl₀ hcpl₀_fst hcpl₀_snd
    let e2 : ((Fin m → Ω) × Ω) × ((Fin m → Ω) × Ω) ≃ᵐ
        (Fin (m + 1) → Ω) × (Fin (m + 1) → Ω) :=
      e.symm.prodCongr e.symm
    let cpl : Measure ((Fin (m + 1) → Ω) × (Fin (m + 1) → Ω)) := cpl₁.map e2
    have : IsProbabilityMeasure cpl := isProb_map cpl₁ e2.measurable
    refine ⟨cpl, inferInstance, ?_, ?_, ?_⟩
    · dsimp [cpl]
      rw [Measure.map_map measurable_fst e2.measurable]
      have hcomp : Prod.fst ∘ (e2 : _ → _) = e.symm ∘ Prod.fst := rfl
      rw [hcomp, ← Measure.map_map e.symm.measurable measurable_fst, hcpl₁_fst]
      dsimp [P']
      rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
    · dsimp [cpl]
      rw [Measure.map_map measurable_snd e2.measurable]
      have hcomp : Prod.snd ∘ (e2 : _ → _) = e.symm ∘ Prod.snd := rfl
      rw [hcomp, ← Measure.map_map e.symm.measurable measurable_snd, hcpl₁_snd,
        ← hmp_e.map_eq, Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self,
        Measure.map_id]
    · rw [Fin.sum_univ_succ]
      have he_zero : ∀ u : (Fin m → Ω) × Ω, e.symm u 0 = u.2 := by
        intro u
        change (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Ω) 0).symm (u.2, u.1) 0 = u.2
        simp
      have he_succ : ∀ (u : (Fin m → Ω) × Ω) (j : Fin m), e.symm u j.succ = u.1 j := by
        intro u j
        change (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Ω) 0).symm (u.2, u.1) j.succ = u.1 j
        simp
      have hterm0 : cpl.real {q | q.1 0 ≠ q.2 0} = cpl₁.real {r | r.1.2 ≠ r.2.2} := by
        have hmeas0 : MeasurableSet {q : (Fin (m + 1) → Ω) × (Fin (m + 1) → Ω) | q.1 0 ≠ q.2 0} :=
          (measurableSet_eq_fun ((measurable_pi_apply 0).comp measurable_fst)
            ((measurable_pi_apply 0).comp measurable_snd)).compl
        dsimp [cpl]
        rw [measureReal_def, measureReal_def, Measure.map_apply e2.measurable hmeas0]
        congr 2
      have hpre_meas_m : Measurable
          (fun r : ((Fin m → Ω) × Ω) × ((Fin m → Ω) × Ω) => (r.1.1, r.2.1)) :=
        (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
      have hterms : ∀ j : Fin m,
          cpl.real {q | q.1 j.succ ≠ q.2 j.succ} = cpl₀.real {q | q.1 j ≠ q.2 j} := by
        intro j
        have hmeasj : MeasurableSet
            {q : (Fin (m + 1) → Ω) × (Fin (m + 1) → Ω) | q.1 j.succ ≠ q.2 j.succ} :=
          (measurableSet_eq_fun ((measurable_pi_apply j.succ).comp measurable_fst)
            ((measurable_pi_apply j.succ).comp measurable_snd)).compl
        have hmeasj0 : MeasurableSet {q : (Fin m → Ω) × (Fin m → Ω) | q.1 j ≠ q.2 j} :=
          (measurableSet_eq_fun ((measurable_pi_apply j).comp measurable_fst)
            ((measurable_pi_apply j).comp measurable_snd)).compl
        dsimp [cpl]
        rw [measureReal_def, measureReal_def, ← hcpl₁_pre,
          Measure.map_apply e2.measurable hmeasj,
          Measure.map_apply hpre_meas_m hmeasj0]
        congr 2
      simp_rw [hterm0, hterms]
      have htoReal_add : (klDiv P γₘ₁).toReal =
          (klDiv P'.fst γₘ).toReal + (klDiv P' (P'.fst.prod γ₁)).toReal := by
        rw [← hkl_e, hkl_split, ENNReal.toReal_add hkl_fst_ne_top hkl_cond_ne_top]
      rw [htoReal_add]
      linarith

/-- Sequential maximal coupling indexed by any `U : Finset ι`: couples any law `P` on `U → Ω`
having finite KL divergence with `Measure.pi (fun _ : U => γ₁)` so that the sum of squared
single-site mismatch probabilities is at most `(klDiv P (Measure.pi _)).toReal / 2`. -/
private lemma sequential_maximal_coupling_finset
    {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    (U : Finset ι) (γ₁ : Measure Ω) [IsProbabilityMeasure γ₁]
    (P : Measure (U → Ω)) [IsProbabilityMeasure P]
    (hkl : klDiv P (Measure.pi fun _ : U => γ₁) ≠ ⊤) :
    ∃ cpl : Measure ((U → Ω) × (U → Ω)),
      IsProbabilityMeasure cpl ∧
      cpl.map Prod.fst = P ∧
      cpl.map Prod.snd = Measure.pi (fun _ : U => γ₁) ∧
      ∑ j : U, (cpl.real {q | q.1 j ≠ q.2 j}) ^ 2 ≤
        (klDiv P (Measure.pi fun _ : U => γ₁)).toReal / 2 := by
  let m := U.card
  let eqv : ↥U ≃ Fin m := U.equivFin
  let em : (U → Ω) ≃ᵐ (Fin m → Ω) := MeasurableEquiv.piCongrLeft (fun _ : Fin m => Ω) eqv
  have hmp : MeasurePreserving em (Measure.pi fun _ : U => γ₁) (Measure.pi fun _ : Fin m => γ₁) :=
    measurePreserving_piCongrLeft (fun _ : Fin m => γ₁) eqv
  let P_fin : Measure (Fin m → Ω) := P.map em
  have : IsProbabilityMeasure P_fin := isProb_map P em.measurable
  have hkl_eq : klDiv P_fin (Measure.pi fun _ : Fin m => γ₁) =
      klDiv P (Measure.pi fun _ : U => γ₁) := by
    rw [← hmp.map_eq]
    exact klDiv_map_measurableEquiv P _ em
  have hkl_fin : klDiv P_fin (Measure.pi fun _ : Fin m => γ₁) ≠ ⊤ := by rwa [hkl_eq]
  obtain ⟨cpl_fin, hprob, hfst, hsnd, hsum⟩ :=
    sequential_maximal_coupling_fin γ₁ m P_fin hkl_fin
  let em2 : (Fin m → Ω) × (Fin m → Ω) ≃ᵐ (U → Ω) × (U → Ω) :=
    em.symm.prodCongr em.symm
  let cpl : Measure ((U → Ω) × (U → Ω)) := cpl_fin.map em2
  have : IsProbabilityMeasure cpl := isProb_map cpl_fin em2.measurable
  refine ⟨cpl, inferInstance, ?_, ?_, ?_⟩
  · dsimp [cpl]
    rw [Measure.map_map measurable_fst em2.measurable]
    have hcomp : Prod.fst ∘ (em2 : _ → _) = em.symm ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map em.symm.measurable measurable_fst, hfst]
    dsimp [P_fin]
    rw [Measure.map_map em.symm.measurable em.measurable, em.symm_comp_self, Measure.map_id]
  · dsimp [cpl]
    rw [Measure.map_map measurable_snd em2.measurable]
    have hcomp : Prod.snd ∘ (em2 : _ → _) = em.symm ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map em.symm.measurable measurable_snd, hsnd,
      ← hmp.map_eq, Measure.map_map em.symm.measurable em.measurable, em.symm_comp_self,
      Measure.map_id]
  · rw [← hkl_eq]
    refine (le_of_eq ?_).trans hsum
    refine Fintype.sum_equiv eqv _ _ fun j => ?_
    congr 1
    have hmeasU : MeasurableSet {q : (U → Ω) × (U → Ω) | q.1 j ≠ q.2 j} :=
      (measurableSet_eq_fun ((measurable_pi_apply j).comp measurable_fst)
        ((measurable_pi_apply j).comp measurable_snd)).compl
    dsimp [cpl]
    rw [measureReal_def, measureReal_def, Measure.map_apply em2.measurable hmeasU]
    congr 2

end PollardPinskerAndMaximalCoupling

/-! ### Section 3 & 4: Measurable Local Coding Approximants and Label Mismatch Coupling -/

section CodingAndLabelMismatch

private def defaultSpin (n : ℕ) [NeZero n] : Spin n :=
  ⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ (1 : ℝ), by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single, Real.norm_eq_abs, abs_one]⟩

private instance (n : ℕ) [NeZero n] : Nonempty (Spin n) := ⟨defaultSpin n⟩

private lemma standardBorelSpace_spin (n : ℕ) : StandardBorelSpace (Spin n) := by
  have : PolishSpace (Spin n) := Metric.isClosed_sphere.polishSpace
  infer_instance

private abbrev SingleLabel := ℕ → ℝ

private instance : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := by
  constructor
  rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

private def singleSiteLaw : Measure SingleLabel :=
  Measure.infinitePi (fun _ : ℕ => volume.restrict (Icc (0 : ℝ) 1))

private instance : IsProbabilityMeasure singleSiteLaw := by
  unfold singleSiteLaw
  infer_instance

private def glueLabels {d : ℕ} (Λ : Finset (Site d))
    (u : Λ → SingleLabel) (v : SiteLabels d) : SiteLabels d :=
  fun x => if hx : x ∈ Λ then u ⟨x, hx⟩ else v x

private lemma measurable_glueLabels {d : ℕ} (Λ : Finset (Site d)) :
    Measurable (fun p : (Λ → SingleLabel) × SiteLabels d => glueLabels Λ p.1 p.2) := by
  refine measurable_pi_iff.mpr fun x => ?_
  dsimp [glueLabels]
  by_cases hx : x ∈ Λ
  · simp only [hx, ↓reduceDIte]
    exact (measurable_pi_apply (⟨x, hx⟩ : Λ)).comp measurable_fst
  · simp only [hx, ↓reduceDIte]
    exact (measurable_pi_apply x).comp measurable_snd

private lemma restrict_glueLabels {d : ℕ} (Λ : Finset (Site d))
    (u : Λ → SingleLabel) (v : SiteLabels d) :
    Λ.restrict (glueLabels Λ u v) = u := by
  funext x
  simp [glueLabels, x.2]

private lemma iidSiteLabels_glue {d : ℕ} (Λ : Finset (Site d)) :
    ((Measure.pi fun _ : Λ => singleSiteLaw).prod (iidSiteLabels d)).map
      (fun p => glueLabels Λ p.1 p.2) = iidSiteLabels d := by
  have : IsProbabilityMeasure (iidSiteLabels d) := LabelLaw.site_probability d
  change _ = Measure.infinitePi (fun _ : Site d => singleSiteLaw)
  apply Measure.eq_infinitePi
  intro I t ht
  have hmeas_g := measurable_glueLabels Λ
  rw [Measure.map_apply hmeas_g (MeasurableSet.pi I.countable_toSet fun i _ => ht i)]
  let s₁ : Λ → Set SingleLabel := fun x => if x.1 ∈ I then t x.1 else univ
  let I₂ : Finset (Site d) := I.filter (fun x => x ∉ Λ)
  have hpre : (fun p : (Λ → SingleLabel) × SiteLabels d => glueLabels Λ p.1 p.2) ⁻¹'
      (I : Set (Site d)).pi t = (univ.pi s₁) ×ˢ ((I₂ : Set (Site d)).pi t) := by
    ext ⟨u, v⟩
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, mem_univ, true_implies,
      glueLabels, s₁, I₂, Finset.mem_filter]
    constructor
    · intro h
      refine ⟨fun x => ?_, fun x hx => ?_⟩
      · by_cases hxI : x.1 ∈ I
        · simpa [hxI, x.2] using h x.1 hxI
        · simp [hxI]
      · simpa [hx.2] using h x hx.1
    · rintro ⟨h1, h2⟩ x hxI
      by_cases hxΛ : x ∈ Λ
      · have := h1 ⟨x, hxΛ⟩
        simpa [hxI, hxΛ] using this
      · simpa [hxΛ] using h2 x ⟨hxI, hxΛ⟩
  rw [hpre, Measure.prod_prod]
  have h1 : (Measure.pi fun _ : Λ => singleSiteLaw) (univ.pi s₁) =
      ∏ x ∈ I.filter (fun y => y ∈ Λ), singleSiteLaw (t x) := by
    rw [Measure.pi_pi]
    trans ∏ x ∈ Λ, singleSiteLaw (if x ∈ I then t x else univ)
    · exact Finset.prod_coe_sort Λ (fun y => singleSiteLaw (if y ∈ I then t y else univ))
    have hsub : I.filter (fun y => y ∈ Λ) ⊆ Λ := fun x hx => (Finset.mem_filter.mp hx).2
    rw [← Finset.prod_subset hsub]
    · refine Finset.prod_congr rfl fun x hx => ?_
      have hxI : x ∈ I := (Finset.mem_filter.mp hx).1
      simp [hxI]
    · intro x hxΛ hxnot
      have hxI : x ∉ I := fun hI => hxnot (Finset.mem_filter.mpr ⟨hI, hxΛ⟩)
      simp [hxI]
  have h2 : (iidSiteLabels d) ((I₂ : Set (Site d)).pi t) =
      ∏ x ∈ I.filter (fun y => y ∉ Λ), singleSiteLaw (t x) := by
    change (Measure.infinitePi fun _ : Site d => singleSiteLaw) ((I₂ : Set (Site d)).pi t) = _
    rw [Measure.infinitePi_pi _ (fun x _ => ht x)]
  rw [h1, h2, Finset.prod_filter_mul_prod_filter_not I (fun y => y ∈ Λ)]

private def shiftLabels {d : ℕ} (z : Site d) (l : SiteLabels d) : SiteLabels d :=
  fun x => l (x + z)

private lemma measurable_shiftLabels {d : ℕ} (z : Site d) :
    Measurable (shiftLabels z) :=
  measurable_pi_iff.mpr fun x => measurable_pi_apply (x + z)

private lemma iidSiteLabels_map_shiftLabels {d : ℕ} (z : Site d) :
    (iidSiteLabels d).map (shiftLabels z) = iidSiteLabels d := by
  change (Measure.infinitePi fun _ : Site d => singleSiteLaw).map (shiftLabels z) =
    Measure.infinitePi fun _ : Site d => singleSiteLaw
  let e : Site d ≃ Site d := Equiv.addRight (-z)
  have h := Measure.infinitePi_map_piCongrLeft (μ := fun _ : Site d => singleSiteLaw) e
  have heq : (shiftLabels z : SiteLabels d → SiteLabels d) =
      Equiv.piCongrLeft (fun _ : Site d => SingleLabel) e := by
    funext l x
    simp [shiftLabels, Equiv.piCongrLeft, e]
  rw [heq]
  exact h

private def condSpinMean {d n : ℕ} (F : SiteLabels d → Config d n) (r : ℕ)
    (u : box (d := d) r → SingleLabel) : Vec n :=
  ∫ v, (F (glueLabels (box r) u v) 0 : Vec n) ∂(iidSiteLabels d)

private lemma measurable_condSpinMean {d n : ℕ} {F : SiteLabels d → Config d n}
    (hF : Measurable F) (r : ℕ) :
    Measurable (condSpinMean F r) := by
  have : IsProbabilityMeasure (iidSiteLabels d) := LabelLaw.site_probability d
  have hpair : Measurable
      (fun p : (box (d := d) r → SingleLabel) × SiteLabels d =>
        (F (glueLabels (box r) p.1 p.2) 0 : Vec n)) :=
    measurable_subtype_coe.comp (((measurable_pi_apply (0 : Site d)).comp hF).comp
      (measurable_glueLabels (box r)))
  exact hpair.stronglyMeasurable.integral_prod_right'.measurable

private lemma integrable_spinSlice {d n : ℕ} {F : SiteLabels d → Config d n}
    (hF : Measurable F) (r : ℕ) (u : box (d := d) r → SingleLabel) :
    Integrable (fun v : SiteLabels d => (F (glueLabels (box r) u v) 0 : Vec n))
      (iidSiteLabels d) := by
  have : IsProbabilityMeasure (iidSiteLabels d) := LabelLaw.site_probability d
  have hm : Measurable (fun v : SiteLabels d => (F (glueLabels (box r) u v) 0 : Vec n)) :=
    measurable_subtype_coe.comp (((measurable_pi_apply (0 : Site d)).comp hF).comp
      ((measurable_glueLabels (box r)).comp (measurable_const.prodMk measurable_id)))
  refine Integrable.mono' (integrable_const (1 : ℝ)) hm.aestronglyMeasurable ?_
  exact ae_of_all _ fun v => (mem_sphere_zero_iff_norm.mp (F (glueLabels (box r) u v) 0).2).le

private lemma integral_norm_sub_condSpinMean_sq {d n : ℕ} {F : SiteLabels d → Config d n}
    (hF : Measurable F) (r : ℕ) (u : box (d := d) r → SingleLabel) :
    ∫ v, ‖(F (glueLabels (box r) u v) 0 : Vec n) - condSpinMean F r u‖ ^ 2 ∂(iidSiteLabels d) =
      1 - ‖condSpinMean F r u‖ ^ 2 := by
  have : IsProbabilityMeasure (iidSiteLabels d) := LabelLaw.site_probability d
  let X : SiteLabels d → Vec n := fun v => (F (glueLabels (box r) u v) 0 : Vec n)
  let m : Vec n := condSpinMean F r u
  have hX_int : Integrable X (iidSiteLabels d) := integrable_spinSlice hF r u
  let L : Vec n →L[ℝ] ℝ := innerSL ℝ m
  have hL_int : Integrable (fun v => inner ℝ (X v) m) (iidSiteLabels d) := by
    have heq : (fun v => inner ℝ (X v) m) = fun v => L (X v) := by
      funext v; exact real_inner_comm m (X v)
    rw [heq]
    exact L.integrable_comp hX_int
  have hL_val : ∫ v, inner ℝ (X v) m ∂(iidSiteLabels d) = ‖m‖ ^ 2 := by
    have heq : (fun v => inner ℝ (X v) m) = fun v => L (X v) := by
      funext v; exact real_inner_comm m (X v)
    rw [heq, L.integral_comp_comm hX_int]
    exact real_inner_self_eq_norm_sq m
  have hexpand : (fun v => ‖X v - m‖ ^ 2) =
      fun v => (1 + ‖m‖ ^ 2) - 2 * inner ℝ (X v) m := by
    funext v
    have hnorm1 : ‖X v‖ = 1 := mem_sphere_zero_iff_norm.mp (F (glueLabels (box r) u v) 0).2
    rw [norm_sub_sq_real, hnorm1]
    ring
  rw [hexpand, integral_sub (integrable_const _) (hL_int.const_mul 2),
    integral_const, integral_const_mul, hL_val]
  simp
  ring

private def certSet {d n : ℕ} (F : SiteLabels d → Config d n) (r : ℕ) :
    Set (box (d := d) r → SingleLabel) :=
  {u | ‖condSpinMean F r u‖ = 1}

private lemma measurableSet_certSet {d n : ℕ} {F : SiteLabels d → Config d n}
    (hF : Measurable F) (r : ℕ) :
    MeasurableSet (certSet F r) :=
  (continuous_norm.measurable.comp (measurable_condSpinMean hF r)) (measurableSet_singleton 1)

private def localDecodeVec {d n : ℕ} [NeZero n] (F : SiteLabels d → Config d n) (r : ℕ)
    (u : box (d := d) r → SingleLabel) : Vec n :=
  if ‖condSpinMean F r u‖ = 1 then condSpinMean F r u else (defaultSpin n : Vec n)

private lemma norm_localDecodeVec {d n : ℕ} [NeZero n] (F : SiteLabels d → Config d n) (r : ℕ)
    (u : box (d := d) r → SingleLabel) : ‖localDecodeVec F r u‖ = 1 := by
  unfold localDecodeVec
  split_ifs with h
  · exact h
  · exact mem_sphere_zero_iff_norm.mp (defaultSpin n).2

private def localDecode {d n : ℕ} [NeZero n] (F : SiteLabels d → Config d n) (r : ℕ)
    (u : box (d := d) r → SingleLabel) : Spin n :=
  ⟨localDecodeVec F r u, mem_sphere_zero_iff_norm.mpr (norm_localDecodeVec F r u)⟩

private lemma measurable_localDecode {d n : ℕ} [NeZero n] {F : SiteLabels d → Config d n}
    (hF : Measurable F) (r : ℕ) :
    Measurable (localDecode F r) :=
  (Measurable.ite (measurableSet_certSet hF r) (measurable_condSpinMean hF r)
    measurable_const).subtype_mk

private lemma cert_mismatch_zero_origin {d n : ℕ} [NeZero n] {F : SiteLabels d → Config d n}
    (hF : Measurable F) (r : ℕ) :
    (iidSiteLabels d) {l | (box r).restrict l ∈ certSet F r ∧
      F l 0 ≠ localDecode F r ((box r).restrict l)} = 0 := by
  have : IsProbabilityMeasure (iidSiteLabels d) := LabelLaw.site_probability d
  have : StandardBorelSpace (Spin n) := standardBorelSpace_spin n
  have hres_meas : Measurable ((box (d := d) r).restrict : SiteLabels d → _) :=
    measurable_pi_iff.mpr fun y => measurable_pi_apply y.1
  let Bad0 : Set (SiteLabels d) :=
    {l | (box r).restrict l ∈ certSet F r ∧ F l 0 ≠ localDecode F r ((box r).restrict l)}
  have hBad0_meas : MeasurableSet Bad0 :=
    ((measurableSet_certSet hF r).preimage hres_meas).inter
      (measurableSet_eq_fun ((measurable_pi_apply (0 : Site d)).comp hF)
        ((measurable_localDecode hF r).comp hres_meas)).compl
  change (iidSiteLabels d) Bad0 = 0
  rw [← iidSiteLabels_glue (box r), Measure.map_apply (measurable_glueLabels (box r)) hBad0_meas,
    Measure.prod_apply ((measurable_glueLabels (box r)) hBad0_meas)]
  refine (lintegral_eq_zero_iff ?_).mpr (ae_of_all _ fun u => ?_)
  · exact measurable_measure_prodMk_left ((measurable_glueLabels (box r)) hBad0_meas)
  · by_cases hu : u ∈ certSet F r
    · have hdec_eq : (localDecode F r u : Vec n) = condSpinMean F r u := by
        change localDecodeVec F r u = _
        have hnorm : ‖condSpinMean F r u‖ = 1 := hu
        simp [localDecodeVec, hnorm]
      have hint_sq : Integrable (fun v : SiteLabels d =>
          ‖(F (glueLabels (box r) u v) 0 : Vec n) - condSpinMean F r u‖ ^ 2)
          (iidSiteLabels d) := by
        have hm : Measurable (fun v : SiteLabels d =>
            ‖(F (glueLabels (box r) u v) 0 : Vec n) - condSpinMean F r u‖ ^ 2) :=
          ((continuous_norm.measurable.comp
            ((measurable_subtype_coe.comp (((measurable_pi_apply (0 : Site d)).comp hF).comp
              ((measurable_glueLabels (box r)).comp (measurable_const.prodMk measurable_id)))).sub
              measurable_const)).pow_const 2)
        refine Integrable.mono' (integrable_const ((1 + ‖condSpinMean F r u‖) ^ 2))
          hm.aestronglyMeasurable (ae_of_all _ fun v => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hle : ‖(F (glueLabels (box r) u v) 0 : Vec n) - condSpinMean F r u‖ ≤
            1 + ‖condSpinMean F r u‖ := by
          calc ‖(F (glueLabels (box r) u v) 0 : Vec n) - condSpinMean F r u‖
              ≤ ‖(F (glueLabels (box r) u v) 0 : Vec n)‖ + ‖condSpinMean F r u‖ := norm_sub_le _ _
            _ = 1 + ‖condSpinMean F r u‖ := by
                rw [mem_sphere_zero_iff_norm.mp (F (glueLabels (box r) u v) 0).2]
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      have hzero_int : ∫ v, ‖(F (glueLabels (box r) u v) 0 : Vec n) - condSpinMean F r u‖ ^ 2
          ∂(iidSiteLabels d) = 0 := by
        rw [integral_norm_sub_condSpinMean_sq hF r u]
        have hnorm : ‖condSpinMean F r u‖ = 1 := hu
        rw [hnorm]
        norm_num
      have hae_zero : ∀ᵐ v ∂(iidSiteLabels d),
          ‖(F (glueLabels (box r) u v) 0 : Vec n) - condSpinMean F r u‖ ^ 2 = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) hint_sq).mp hzero_int
      have hae_eq : ∀ᵐ v ∂(iidSiteLabels d),
          F (glueLabels (box r) u v) 0 = localDecode F r u := by
        filter_upwards [hae_zero] with v hv
        apply Subtype.ext
        rw [hdec_eq]
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hv))
      rw [ae_iff] at hae_eq
      refine measure_mono_null (fun v hv => ?_) hae_eq
      change (box r).restrict (glueLabels (box r) u v) ∈ certSet F r ∧
        F (glueLabels (box r) u v) 0 ≠
          localDecode F r ((box r).restrict (glueLabels (box r) u v)) at hv
      rw [restrict_glueLabels] at hv
      exact hv.2
    · have hempty : Prod.mk u ⁻¹' ((fun p => glueLabels (box r) p.1 p.2) ⁻¹' Bad0) = ∅ := by
        ext v
        simp only [mem_preimage, mem_empty_iff_false, iff_false]
        intro hmem
        change (box r).restrict (glueLabels (box r) u v) ∈ certSet F r ∧
          F (glueLabels (box r) u v) 0 ≠
            localDecode F r ((box r).restrict (glueLabels (box r) u v)) at hmem
        rw [restrict_glueLabels] at hmem
        exact hu hmem.1
      change iidSiteLabels d (Prod.mk u ⁻¹' ((fun p => glueLabels (box r) p.1 p.2) ⁻¹' Bad0)) = 0
      rw [hempty, measure_empty]

private def certTail {d n : ℕ} (F : SiteLabels d → Config d n) (r : ℕ) : ℝ :=
  (iidSiteLabels d).real {l | (box r).restrict l ∉ certSet F r}

private lemma tendsto_certTail_zero {d n : ℕ} {F : SiteLabels d → Config d n}
    (hF : Measurable F)
    {E : Set (SiteLabels d)} (hE_meas : MeasurableSet E) (hE_one : iidSiteLabels d E = 1)
    (hE_fin : ∀ l ∈ E, ∀ x, ∃ R, ∀ l' ∈ E, (∀ y ∈ shiftedBox x R, l' y = l y) → F l' x = F l x) :
    Tendsto (certTail F) atTop (𝓝 0) := by
  have : IsProbabilityMeasure (iidSiteLabels d) := LabelLaw.site_probability d
  have hEc_zero : iidSiteLabels d Eᶜ = 0 := (prob_compl_eq_zero_iff hE_meas).mpr hE_one
  let U_good : ∀ r : ℕ, Set (box (d := d) r → SingleLabel) :=
    fun r => {u | iidSiteLabels d {v | glueLabels (box r) u v ∉ E} = 0}
  have hU_meas : ∀ r : ℕ, MeasurableSet (U_good r) := by
    intro r
    have hm : Measurable (fun u : box (d := d) r → SingleLabel =>
        iidSiteLabels d (Prod.mk u ⁻¹' ((fun p => glueLabels (box r) p.1 p.2) ⁻¹' Eᶜ))) :=
      measurable_measure_prodMk_left ((measurable_glueLabels (box r)) hE_meas.compl)
    exact hm (measurableSet_singleton 0)
  have hEslice_compl : ∀ r : ℕ,
      iidSiteLabels d {l | (box r).restrict l ∉ U_good r} = 0 := by
    intro r
    have hres_meas : Measurable ((box (d := d) r).restrict : SiteLabels d → _) :=
      measurable_pi_iff.mpr fun y => measurable_pi_apply y.1
    have hpull : iidSiteLabels d {l | (box r).restrict l ∉ U_good r} =
        ((iidSiteLabels d).map (box r).restrict) (U_good r)ᶜ := by
      rw [Measure.map_apply hres_meas (hU_meas r).compl]
      rfl
    rw [hpull, LabelLaw.site_marginal (box r)]
    change (Measure.pi fun _ : box (d := d) r => singleSiteLaw) (U_good r)ᶜ = 0
    have hglue_Ec : ∫⁻ u, iidSiteLabels d {v | glueLabels (box r) u v ∉ E}
        ∂(Measure.pi fun _ : box (d := d) r => singleSiteLaw) = 0 := by
      have h1 := hEc_zero
      rw [← iidSiteLabels_glue (box r),
        Measure.map_apply (measurable_glueLabels (box r)) hE_meas.compl,
        Measure.prod_apply ((measurable_glueLabels (box r)) hE_meas.compl)] at h1
      exact h1
    have hm : Measurable (fun u : box (d := d) r → SingleLabel =>
        iidSiteLabels d {v | glueLabels (box r) u v ∉ E}) :=
      measurable_measure_prodMk_left ((measurable_glueLabels (box r)) hE_meas.compl)
    have hae := (lintegral_eq_zero_iff hm).mp hglue_Ec
    have hae2 : ∀ᵐ u ∂(Measure.pi fun _ : box (d := d) r => singleSiteLaw), u ∈ U_good r := by
      filter_upwards [hae] with u hu
      exact hu
    rwa [ae_iff] at hae2
  let E_star : Set (SiteLabels d) :=
    E ∩ ⋂ r : ℕ, {l | (box r).restrict l ∈ U_good r}
  have hE_star_ae : ∀ᵐ l ∂(iidSiteLabels d), l ∈ E_star := by
    rw [ae_iff]
    have hsub : E_starᶜ ⊆ Eᶜ ∪ ⋃ r : ℕ, {l | (box r).restrict l ∉ U_good r} := by
      intro l hl
      simp only [E_star, mem_compl_iff, mem_inter_iff, mem_iInter, not_and_or, not_forall] at hl
      rcases hl with hlE | ⟨r, hlr⟩
      · exact Or.inl hlE
      · exact Or.inr (mem_iUnion.mpr ⟨r, hlr⟩)
    exact measure_mono_null hsub
      (measure_union_null hEc_zero (measure_iUnion_null hEslice_compl))
  have hpt_cert : ∀ l ∈ E_star, ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      (box r).restrict l ∈ certSet F r := by
    intro l ⟨hlE, hlU⟩
    obtain ⟨R, hR⟩ := hE_fin l hlE 0
    rw [shiftedBox_zero_eq_box] at hR
    refine ⟨R, fun r hr => ?_⟩
    have hlUr : iidSiteLabels d {v | glueLabels (box r) ((box r).restrict l) v ∉ E} = 0 :=
      mem_iInter.mp hlU r
    have hae_E : ∀ᵐ v ∂(iidSiteLabels d), glueLabels (box r) ((box r).restrict l) v ∈ E := by
      rwa [ae_iff]
    have hae_val : (fun v : SiteLabels d =>
        (F (glueLabels (box r) ((box r).restrict l) v) 0 : Vec n)) =ᵐ[iidSiteLabels d]
        fun _ => (F l 0 : Vec n) := by
      filter_upwards [hae_E] with v hv
      congr 1
      refine hR _ hv fun y hy => ?_
      have hyr : y ∈ box r := box_mono' hr hy
      unfold glueLabels
      simp [hyr]
    have hmean_eq : condSpinMean F r ((box r).restrict l) = (F l 0 : Vec n) := by
      unfold condSpinMean
      rw [integral_congr_ae hae_val, integral_const]
      simp
    change ‖condSpinMean F r ((box r).restrict l)‖ = 1
    rw [hmean_eq]
    exact mem_sphere_zero_iff_norm.mp (F l 0).2
  let badSet : ∀ r : ℕ, Set (SiteLabels d) := fun r => {l | (box r).restrict l ∉ certSet F r}
  have hbad_meas : ∀ r : ℕ, MeasurableSet (badSet r) := fun r =>
    ((measurableSet_certSet hF r).preimage
      (measurable_pi_iff.mpr fun y => measurable_pi_apply y.1)).compl
  let badInd : ℕ → SiteLabels d → ℝ := fun r => (badSet r).indicator (fun _ => (1 : ℝ))
  have htail_eq : ∀ r : ℕ, certTail F r = ∫ l, badInd r l ∂(iidSiteLabels d) := by
    intro r
    dsimp [certTail, badInd]
    rw [integral_indicator_const _ (hbad_meas r), smul_eq_mul, mul_one]
  rw [show certTail F = fun r => ∫ l, badInd r l ∂(iidSiteLabels d) from funext htail_eq]
  have hzero_int : (0 : ℝ) = ∫ _l, (0 : ℝ) ∂(iidSiteLabels d) := by simp
  rw [hzero_int]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_
    (integrable_const 1) ?_ ?_
  · exact fun r => (measurable_const.indicator (hbad_meas r)).aestronglyMeasurable
  · intro r
    refine ae_of_all _ fun l => ?_
    dsimp [badInd]
    by_cases hl : l ∈ badSet r <;> simp [hl]
  · filter_upwards [hE_star_ae] with l hl
    obtain ⟨R, hR⟩ := hpt_cert l hl
    refine tendsto_atTop_of_eventually_const (i₀ := R) fun r hr => ?_
    have hnot : l ∉ badSet r := fun h => h (hR r hr)
    simp [badInd, hnot]

private lemma map_withDensity_comp' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure α) {φ : α → β} (hφ : Measurable φ) {g : β → ℝ≥0∞} (hg : Measurable g) :
    (ν.withDensity (fun x => g (φ x))).map φ = (ν.map φ).withDensity g := by
  ext s hs
  rw [Measure.map_apply hφ hs, withDensity_apply _ (hφ hs), withDensity_apply _ hs,
    ← lintegral_indicator (hφ hs), ← lintegral_indicator hs,
    lintegral_map (hg.indicator hs) hφ]
  refine lintegral_congr fun x => ?_
  by_cases hx : φ x ∈ s <;> simp [Set.indicator, hx]

/-- **Proposition 11.2 + Lemma 11.3 (`lem:label`)**:
From `FinitaryCoding μ`, produces a non-negative sequence `p : ℕ → ℝ` tending to `0` such that
for every finite set `D`, probability measure `ρ` on `D → Spin n`, `H ≥ 0` with
`klDiv ρ (μ.map D.restrict) ≤ ENNReal.ofReal H`, and radius `r : ℕ`, there exists a coupling of
`ρ` and `μ.map D.restrict` with expected site disagreements at most
`|D| * p r + (2 * r + 1)^d * √(|D| * H / 2)`. -/
private lemma exists_coding_tail {d n : ℕ} [NeZero n]
    {μ : Measure (Config d n)} (hcode : FinitaryCoding μ) :
    ∃ p : ℕ → ℝ, (∀ r, 0 ≤ p r) ∧ Tendsto p atTop (𝓝 0) ∧
      ∀ (D : Finset (Site d)) (ρ : Measure (D → Spin n)), IsProbabilityMeasure ρ →
        ∀ (H : ℝ), 0 ≤ H → klDiv ρ (μ.map D.restrict) ≤ ENNReal.ofReal H →
          ∀ r : ℕ, ∃ cpl : Measure ((D → Spin n) × (D → Spin n)),
            IsProbabilityMeasure cpl ∧
            cpl.map Prod.fst = ρ ∧
            cpl.map Prod.snd = μ.map D.restrict ∧
            ∑ i : D, cpl.real {q | q.1 i ≠ q.2 i} ≤
              (D.card : ℝ) * p r + ((2 * r + 1) ^ d : ℝ) * Real.sqrt ((D.card : ℝ) * H / 2) := by
  obtain ⟨F, hF, hmapF, hshiftF, E, hE_meas, hE_one, hE_fin⟩ := hcode
  have : IsProbabilityMeasure (iidSiteLabels d) := LabelLaw.site_probability d
  have : StandardBorelSpace (Spin n) := standardBorelSpace_spin n
  refine ⟨certTail F, fun _ => measureReal_nonneg,
    tendsto_certTail_zero hF hE_meas hE_one hE_fin, ?_⟩
  intro D ρ hρ_prob H hH_nn hkl_H r
  let γ : Measure (SiteLabels d) := iidSiteLabels d
  have hD_res_meas : Measurable (D.restrict : Config d n → (D → Spin n)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply i.1
  let Φ_D : SiteLabels d → (D → Spin n) := fun l => D.restrict (F l)
  have hΦ_D_meas : Measurable Φ_D := hD_res_meas.comp hF
  let μ_D : Measure (D → Spin n) := μ.map D.restrict
  have hγ_map_Φ : γ.map Φ_D = μ_D := by
    dsimp [μ_D, Φ_D, γ]
    rw [← hmapF, Measure.map_map hD_res_meas hF]
    rfl
  have : IsProbabilityMeasure μ_D := by
    rw [← hγ_map_Φ]; exact isProb_map γ hΦ_D_meas
  have hkl_ne_top : klDiv ρ μ_D ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl_H
  obtain ⟨h_ac, _⟩ := klDiv_ne_top_iff.mp hkl_ne_top
  let w : (D → Spin n) → ℝ≥0∞ := ρ.rnDeriv μ_D
  have hw_meas : Measurable w := Measure.measurable_rnDeriv ρ μ_D
  have hρ_wd : μ_D.withDensity w = ρ := Measure.withDensity_rnDeriv_eq ρ μ_D h_ac
  let γ_tilde : Measure (SiteLabels d) := γ.withDensity (fun l => w (Φ_D l))
  have hγ_tilde_map : γ_tilde.map Φ_D = ρ := by
    dsimp [γ_tilde]
    rw [map_withDensity_comp' γ hΦ_D_meas hw_meas, hγ_map_Φ, hρ_wd]
  have : IsProbabilityMeasure γ_tilde := ⟨by
    have h1 := congrArg (fun ν => ν univ) hγ_tilde_map
    simpa [Measure.map_apply hΦ_D_meas .univ] using h1⟩
  have hγ_tilde_ac : γ_tilde ≪ γ := withDensity_absolutelyContinuous γ _
  have hkl_tilde_le : klDiv γ_tilde γ ≤ ENNReal.ofReal H := by
    have hkl_eq : klDiv γ_tilde γ = klDiv ρ μ_D := by
      have hmk : Measurable (fun σ : D → Spin n => ENNReal.ofReal (klFun (w σ).toReal)) :=
        (measurable_klFun.comp hw_meas.ennreal_toReal).ennreal_ofReal
      rw [klDiv_eq_lintegral_klFun_of_ac hγ_tilde_ac, klDiv_eq_lintegral_klFun_of_ac h_ac]
      change ∫⁻ l, ENNReal.ofReal (klFun ((γ_tilde.rnDeriv γ l).toReal)) ∂γ =
        ∫⁻ σ, ENNReal.ofReal (klFun (w σ).toReal) ∂μ_D
      rw [← hγ_map_Φ, lintegral_map hmk hΦ_D_meas]
      refine lintegral_congr_ae ?_
      have hrn : γ_tilde.rnDeriv γ =ᵐ[γ] fun l => w (Φ_D l) :=
        Measure.rnDeriv_withDensity γ (hw_meas.comp hΦ_D_meas)
      filter_upwards [hrn] with l hl
      rw [hl]
    exact hkl_eq.le.trans hkl_H
  let U : Finset (Site d) := D.biUnion (fun i => shiftedBox i r)
  have hU_res_meas : Measurable (U.restrict : SiteLabels d → (U → SingleLabel)) :=
    measurable_pi_iff.mpr fun j => measurable_pi_apply j.1
  let P_U : Measure (U → SingleLabel) := γ_tilde.map U.restrict
  let γ_U : Measure (U → SingleLabel) := Measure.pi (fun _ : U => singleSiteLaw)
  have hγ_map_U : γ.map U.restrict = γ_U := LabelLaw.site_marginal U
  have : IsProbabilityMeasure P_U := isProb_map γ_tilde hU_res_meas
  have hkl_U_le : klDiv P_U γ_U ≤ ENNReal.ofReal H := by
    rw [← hγ_map_U]
    exact (klDiv_map_le γ_tilde γ hU_res_meas).trans hkl_tilde_le
  have hkl_U_ne_top : klDiv P_U γ_U ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl_U_le
  have hkl_U_toReal : (klDiv P_U γ_U).toReal ≤ H := by
    calc (klDiv P_U γ_U).toReal ≤ (ENNReal.ofReal H).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl_U_le
      _ = H := ENNReal.toReal_ofReal hH_nn
  obtain ⟨cpl_U, hcpl_U_prob, hcpl_U_fst, hcpl_U_snd, hcpl_U_sum⟩ :=
    sequential_maximal_coupling_finset U singleSiteLaw P_U hkl_U_ne_top
  -- Disintegrate `(U.restrict, Φ_D)` under `γ_tilde` and `γ` and extend `cpl_U`
  let Ψ : SiteLabels d → (U → SingleLabel) × (D → Spin n) := fun l => (U.restrict l, Φ_D l)
  have hΨ_meas : Measurable Ψ := hU_res_meas.prodMk hΦ_D_meas
  let J₁ : Measure ((U → SingleLabel) × (D → Spin n)) := γ_tilde.map Ψ
  let J₂ : Measure ((U → SingleLabel) × (D → Spin n)) := γ.map Ψ
  have : IsProbabilityMeasure J₁ := isProb_map γ_tilde hΨ_meas
  have : IsProbabilityMeasure J₂ := isProb_map γ hΨ_meas
  have hJ₁_fst : J₁.fst = P_U := by
    dsimp [J₁, P_U, Ψ]
    rw [Measure.fst, Measure.map_map measurable_fst hΨ_meas]
    rfl
  have hJ₂_fst : J₂.fst = γ_U := by
    dsimp [J₂, Ψ]
    rw [Measure.fst, Measure.map_map measurable_fst hΨ_meas]
    exact hγ_map_U
  have hJ₁_snd : J₁.map Prod.snd = ρ := by
    dsimp [J₁, Ψ]
    rw [Measure.map_map measurable_snd hΨ_meas]
    exact hγ_tilde_map
  have hJ₂_snd : J₂.map Prod.snd = μ_D := by
    dsimp [J₂, Ψ]
    rw [Measure.map_map measurable_snd hΨ_meas]
    exact hγ_map_Φ
  let κ₁ : Kernel (U → SingleLabel) (D → Spin n) := J₁.condKernel
  let κ₂ : Kernel (U → SingleLabel) (D → Spin n) := J₂.condKernel
  have hJ₁_dis : P_U ⊗ₘ κ₁ = J₁ := by rw [← hJ₁_fst]; exact J₁.disintegrate κ₁
  have hJ₂_dis : γ_U ⊗ₘ κ₂ = J₂ := by rw [← hJ₂_fst]; exact J₂.disintegrate κ₂
  let cpl_full : Measure (((U → SingleLabel) × (U → SingleLabel)) ×
      ((D → Spin n) × (D → Spin n))) :=
    cpl_U ⊗ₘ (κ₁ ∥ₖ κ₂)
  have : IsProbabilityMeasure cpl_full := inferInstance
  let proj₁ : (((U → SingleLabel) × (U → SingleLabel)) × ((D → Spin n) × (D → Spin n))) →
      (U → SingleLabel) × (D → Spin n) := fun z => (z.1.1, z.2.1)
  let proj₂ : (((U → SingleLabel) × (U → SingleLabel)) × ((D → Spin n) × (D → Spin n))) →
      (U → SingleLabel) × (D → Spin n) := fun z => (z.1.2, z.2.2)
  have hproj₁_meas : Measurable proj₁ :=
    (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
  have hproj₂_meas : Measurable proj₂ :=
    (measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)
  have hfull_proj₁ : cpl_full.map proj₁ = J₁ := by
    ext S hS
    rw [Measure.map_apply hproj₁_meas hS]
    dsimp [cpl_full]
    rw [Measure.compProd_apply (hproj₁_meas hS)]
    have hsec : ∀ uu : (U → SingleLabel) × (U → SingleLabel),
        (κ₁ ∥ₖ κ₂) uu (Prod.mk uu ⁻¹' (proj₁ ⁻¹' S)) = κ₁ uu.1 (Prod.mk uu.1 ⁻¹' S) := by
      intro uu
      rw [Kernel.parallelComp_apply]
      have hset : Prod.mk uu ⁻¹' (proj₁ ⁻¹' S) = (Prod.mk uu.1 ⁻¹' S) ×ˢ univ := by
        ext σσ; simp [proj₁]
      rw [hset, Measure.prod_prod, measure_univ, mul_one]
    simp_rw [hsec]
    have hm_sec : Measurable (fun u₁ : U → SingleLabel => κ₁ u₁ (Prod.mk u₁ ⁻¹' S)) := by
      have heq : (fun u₁ : U → SingleLabel => κ₁ u₁ (Prod.mk u₁ ⁻¹' S)) =
          fun u₁ => ((Kernel.id ×ₖ κ₁) u₁) S := by
        funext u₁
        rw [Kernel.prod_apply' _ _ _ hS, Kernel.id_apply,
          lintegral_dirac' u₁ (measurable_measure_prodMk_left hS)]
      rw [heq]
      exact Kernel.measurable_coe _ hS
    rw [← lintegral_map hm_sec measurable_fst, hcpl_U_fst, ← Measure.compProd_apply hS, hJ₁_dis]
  have hfull_proj₂ : cpl_full.map proj₂ = J₂ := by
    ext S hS
    rw [Measure.map_apply hproj₂_meas hS]
    dsimp [cpl_full]
    rw [Measure.compProd_apply (hproj₂_meas hS)]
    have hsec : ∀ uu : (U → SingleLabel) × (U → SingleLabel),
        (κ₁ ∥ₖ κ₂) uu (Prod.mk uu ⁻¹' (proj₂ ⁻¹' S)) = κ₂ uu.2 (Prod.mk uu.2 ⁻¹' S) := by
      intro uu
      rw [Kernel.parallelComp_apply]
      have hset : Prod.mk uu ⁻¹' (proj₂ ⁻¹' S) = univ ×ˢ (Prod.mk uu.2 ⁻¹' S) := by
        ext σσ; simp [proj₂]
      rw [hset, Measure.prod_prod, measure_univ, one_mul]
    simp_rw [hsec]
    have hm_sec : Measurable (fun u₂ : U → SingleLabel => κ₂ u₂ (Prod.mk u₂ ⁻¹' S)) := by
      have heq : (fun u₂ : U → SingleLabel => κ₂ u₂ (Prod.mk u₂ ⁻¹' S)) =
          fun u₂ => ((Kernel.id ×ₖ κ₂) u₂) S := by
        funext u₂
        rw [Kernel.prod_apply' _ _ _ hS, Kernel.id_apply,
          lintegral_dirac' u₂ (measurable_measure_prodMk_left hS)]
      rw [heq]
      exact Kernel.measurable_coe _ hS
    rw [← lintegral_map hm_sec measurable_snd, hcpl_U_snd, ← Measure.compProd_apply hS, hJ₂_dis]
  have hfull_fst : cpl_full.map Prod.fst = cpl_U := Measure.fst_compProd cpl_U (κ₁ ∥ₖ κ₂)
  let cpl_D : Measure ((D → Spin n) × (D → Spin n)) := cpl_full.map Prod.snd
  have : IsProbabilityMeasure cpl_D := isProb_map cpl_full measurable_snd
  refine ⟨cpl_D, inferInstance, ?_, ?_, ?_⟩
  · dsimp [cpl_D]
    rw [Measure.map_map measurable_fst measurable_snd]
    have hcomp : Prod.fst ∘ (Prod.snd : _ → (D → Spin n) × (D → Spin n)) = Prod.snd ∘ proj₁ := rfl
    rw [hcomp, ← Measure.map_map measurable_snd hproj₁_meas, hfull_proj₁, hJ₁_snd]
  · dsimp [cpl_D]
    rw [Measure.map_map measurable_snd measurable_snd]
    have hcomp : Prod.snd ∘ (Prod.snd : _ → (D → Spin n) × (D → Spin n)) = Prod.snd ∘ proj₂ := rfl
    rw [hcomp, ← Measure.map_map measurable_snd hproj₂_meas, hfull_proj₂, hJ₂_snd]
  · -- Sitewise mismatch union bound + weighted Cauchy-Schwarz
    have hmem_U : ∀ (i : D) (y : box (d := d) r), y.1 + i.1 ∈ U := by
      intro i y
      refine Finset.mem_biUnion.mpr ⟨i.1, i.2, ?_⟩
      refine Finset.mem_image.mpr ⟨y.1, y.2, add_comm i.1 y.1⟩
    let subBox : ∀ (i : D), (U → SingleLabel) → (box (d := d) r → SingleLabel) :=
      fun i u y => u ⟨y.1 + i.1, hmem_U i y⟩
    have hsubBox_meas : ∀ i : D, Measurable (subBox i) := fun i =>
      measurable_pi_iff.mpr fun y => measurable_pi_apply (⟨y.1 + i.1, hmem_U i y⟩ : U)
    let e_U : U → ℝ := fun j => cpl_U.real {q | q.1 j ≠ q.2 j}
    let N_sub : D → Finset U := fun i => Finset.univ.filter (fun j : U => j.1 ∈ shiftedBox i.1 r)
    have hsite_le : ∀ i : D,
        cpl_D.real {q | q.1 i ≠ q.2 i} ≤ certTail F r + ∑ j ∈ N_sub i, e_U j := by
      intro i
      have hbad_γ : γ ((Ψ ⁻¹' {p : (U → SingleLabel) × (D → Spin n) |
          subBox i p.1 ∈ certSet F r ∧ p.2 i ≠ localDecode F r (subBox i p.1)})) = 0 := by
        have hpre_shift : Ψ ⁻¹' {p : (U → SingleLabel) × (D → Spin n) |
            subBox i p.1 ∈ certSet F r ∧ p.2 i ≠ localDecode F r (subBox i p.1)} =
            (shiftLabels i.1) ⁻¹' {l : SiteLabels d |
              (box r).restrict l ∈ certSet F r ∧ F l 0 ≠ localDecode F r ((box r).restrict l)} := by
          ext l
          have hsub_eq : subBox i (U.restrict l) = (box r).restrict (shiftLabels i.1 l) := rfl
          have hF_eq : F (shiftLabels i.1 l) 0 = F l i.1 := by
            unfold shiftLabels
            have hsh := congrFun (hshiftF i.1 l) 0
            simpa [shiftSite] using hsh
          change (subBox i (U.restrict l) ∈ certSet F r ∧
              F l i.1 ≠ localDecode F r (subBox i (U.restrict l))) ↔
            ((box r).restrict (shiftLabels i.1 l) ∈ certSet F r ∧
              F (shiftLabels i.1 l) 0 ≠ localDecode F r ((box r).restrict (shiftLabels i.1 l)))
          rw [hsub_eq, hF_eq]
        have hmeas_b0 : MeasurableSet {l : SiteLabels d |
            (box r).restrict l ∈ certSet F r ∧ F l 0 ≠ localDecode F r ((box r).restrict l)} :=
          ((measurableSet_certSet hF r).preimage
            (measurable_pi_iff.mpr fun y => measurable_pi_apply y.1)).inter
            (measurableSet_eq_fun ((measurable_pi_apply (0 : Site d)).comp hF)
              ((measurable_localDecode hF r).comp
                (measurable_pi_iff.mpr fun y => measurable_pi_apply y.1))).compl
        rw [hpre_shift, ← Measure.map_apply (measurable_shiftLabels i.1) hmeas_b0]
        dsimp [γ]
        rw [iidSiteLabels_map_shiftLabels i.1]
        exact cert_mismatch_zero_origin hF r
      let BadPair : Set ((U → SingleLabel) × (D → Spin n)) :=
        {p | subBox i p.1 ∈ certSet F r ∧ p.2 i ≠ localDecode F r (subBox i p.1)}
      have hBadPair_meas : MeasurableSet BadPair :=
        ((measurableSet_certSet hF r).preimage ((hsubBox_meas i).comp measurable_fst)).inter
          (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_snd)
            ((measurable_localDecode hF r).comp ((hsubBox_meas i).comp measurable_fst))).compl
      let Bad₁ := proj₁ ⁻¹' BadPair
      let Bad₂ := proj₂ ⁻¹' BadPair
      have hBad₁_zero : cpl_full Bad₁ = 0 := by
        rw [← Measure.map_apply hproj₁_meas hBadPair_meas, hfull_proj₁]
        dsimp [J₁]
        rw [Measure.map_apply hΨ_meas hBadPair_meas]
        exact hγ_tilde_ac hbad_γ
      have hBad₂_zero : cpl_full Bad₂ = 0 := by
        rw [← Measure.map_apply hproj₂_meas hBadPair_meas, hfull_proj₂]
        dsimp [J₂]
        rw [Measure.map_apply hΨ_meas hBadPair_meas]
        exact hbad_γ
      let Tail₂ : Set (((U → SingleLabel) × (U → SingleLabel)) ×
          ((D → Spin n) × (D → Spin n))) :=
        {z | subBox i z.1.2 ∉ certSet F r}
      let DiffU : U → Set (((U → SingleLabel) × (U → SingleLabel)) ×
          ((D → Spin n) × (D → Spin n))) :=
        fun j => {z | z.1.1 j ≠ z.1.2 j}
      let SpinNe : Set (((U → SingleLabel) × (U → SingleLabel)) ×
          ((D → Spin n) × (D → Spin n))) :=
        {z | z.2.1 i ≠ z.2.2 i}
      have hSpinNe_sub : SpinNe ⊆ (Bad₁ ∪ Bad₂) ∪ (Tail₂ ∪ ⋃ j ∈ N_sub i, DiffU j) := by
        intro z hz
        by_cases htail : z ∈ Tail₂
        · exact Or.inr (Or.inl htail)
        by_cases hdiff : ∃ j ∈ N_sub i, z ∈ DiffU j
        · rcases hdiff with ⟨j, hj, hzj⟩
          exact Or.inr (Or.inr (mem_iUnion₂.mpr ⟨j, hj, hzj⟩))
        push Not at hdiff
        have hcert₂ : subBox i z.1.2 ∈ certSet F r := not_not.mp htail
        have hsub_eq : subBox i z.1.1 = subBox i z.1.2 := by
          funext y
          let j : U := ⟨y.1 + i.1, hmem_U i y⟩
          have hjN : j ∈ N_sub i := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
            exact Finset.mem_image.mpr ⟨y.1, y.2, add_comm i.1 y.1⟩
          exact not_not.mp (hdiff j hjN)
        have hcert₁ : subBox i z.1.1 ∈ certSet F r := hsub_eq ▸ hcert₂
        by_contra hnotB
        simp only [mem_union, not_or] at hnotB
        have h1 : z.2.1 i = localDecode F r (subBox i z.1.1) := by
          by_contra hne1
          exact hnotB.1.1 ⟨hcert₁, hne1⟩
        have h2 : z.2.2 i = localDecode F r (subBox i z.1.2) := by
          by_contra hne2
          exact hnotB.1.2 ⟨hcert₂, hne2⟩
        apply hz
        rw [h1, h2, hsub_eq]
      have hmeas_neD : MeasurableSet {q : (D → Spin n) × (D → Spin n) | q.1 i ≠ q.2 i} :=
        (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst)
          ((measurable_pi_apply i).comp measurable_snd)).compl
      have hcpl_D_eq : cpl_D {q | q.1 i ≠ q.2 i} = cpl_full SpinNe :=
        Measure.map_apply measurable_snd hmeas_neD
      have hTail_eq : (cpl_full Tail₂).toReal = certTail F r := by
        have hT_meas : MeasurableSet {u₂ : U → SingleLabel | subBox i u₂ ∉ certSet F r} :=
          ((measurableSet_certSet hF r).preimage (hsubBox_meas i)).compl
        have h1 : cpl_full Tail₂ = ((cpl_full.map Prod.fst).map Prod.snd)
            {u₂ | subBox i u₂ ∉ certSet F r} := by
          rw [Measure.map_apply measurable_snd hT_meas,
            Measure.map_apply measurable_fst (measurable_snd hT_meas)]
          rfl
        rw [h1, hfull_fst, hcpl_U_snd]
        change (γ_U {u₂ | subBox i u₂ ∉ certSet F r}).toReal = certTail F r
        rw [← hγ_map_U, Measure.map_apply hU_res_meas hT_meas]
        have hpre : U.restrict ⁻¹' {u₂ : U → SingleLabel | subBox i u₂ ∉ certSet F r} =
            (shiftLabels i.1) ⁻¹' {l : SiteLabels d | (box r).restrict l ∉ certSet F r} := rfl
        have hB_meas : MeasurableSet {l : SiteLabels d | (box r).restrict l ∉ certSet F r} :=
          ((measurableSet_certSet hF r).preimage
            (measurable_pi_iff.mpr fun y => measurable_pi_apply y.1)).compl
        rw [hpre, ← Measure.map_apply (measurable_shiftLabels i.1) hB_meas]
        dsimp [γ]
        rw [iidSiteLabels_map_shiftLabels i.1]
        rfl
      have hDiff_eq : ∀ j : U, (cpl_full (DiffU j)).toReal = e_U j := by
        intro j
        have hDj_meas : MeasurableSet {q : (U → SingleLabel) × (U → SingleLabel) | q.1 j ≠ q.2 j} :=
          (measurableSet_eq_fun ((measurable_pi_apply j).comp measurable_fst)
            ((measurable_pi_apply j).comp measurable_snd)).compl
        have h1 : cpl_full (DiffU j) = (cpl_full.map Prod.fst) {q | q.1 j ≠ q.2 j} := by
          rw [Measure.map_apply measurable_fst hDj_meas]
          rfl
        rw [h1, hfull_fst]
        rfl
      have hB_zero : cpl_full (Bad₁ ∪ Bad₂) = 0 :=
        measure_union_null hBad₁_zero hBad₂_zero
      have hbound_enn : cpl_full SpinNe ≤ cpl_full Tail₂ + ∑ j ∈ N_sub i, cpl_full (DiffU j) := by
        calc cpl_full SpinNe
            ≤ cpl_full ((Bad₁ ∪ Bad₂) ∪ (Tail₂ ∪ ⋃ j ∈ N_sub i, DiffU j)) :=
              measure_mono hSpinNe_sub
          _ ≤ cpl_full (Bad₁ ∪ Bad₂) + cpl_full (Tail₂ ∪ ⋃ j ∈ N_sub i, DiffU j) :=
              measure_union_le _ _
          _ = cpl_full (Tail₂ ∪ ⋃ j ∈ N_sub i, DiffU j) := by rw [hB_zero, zero_add]
          _ ≤ cpl_full Tail₂ + cpl_full (⋃ j ∈ N_sub i, DiffU j) := measure_union_le _ _
          _ ≤ cpl_full Tail₂ + ∑ j ∈ N_sub i, cpl_full (DiffU j) :=
              add_le_add le_rfl (measure_biUnion_finset_le (N_sub i) DiffU)
      have hrhs_ne_top : cpl_full Tail₂ + ∑ j ∈ N_sub i, cpl_full (DiffU j) ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,
          ENNReal.sum_ne_top.mpr fun j _ => measure_ne_top _ _⟩
      rw [measureReal_def, hcpl_D_eq]
      calc (cpl_full SpinNe).toReal
          ≤ (cpl_full Tail₂ + ∑ j ∈ N_sub i, cpl_full (DiffU j)).toReal :=
            ENNReal.toReal_mono hrhs_ne_top hbound_enn
        _ = (cpl_full Tail₂).toReal + (∑ j ∈ N_sub i, cpl_full (DiffU j)).toReal :=
            ENNReal.toReal_add (measure_ne_top _ _)
              (ENNReal.sum_ne_top.mpr fun j _ => measure_ne_top _ _)
        _ = certTail F r + ∑ j ∈ N_sub i, e_U j := by
            rw [hTail_eq, ENNReal.toReal_sum fun j _ => measure_ne_top _ _]
            simp_rw [hDiff_eq]
    -- Sum over `i : D` and apply weighted Cauchy-Schwarz
    let wt : U → ℝ := fun j =>
      ((Finset.univ.filter (fun i : D => j.1 ∈ shiftedBox i.1 r)).card : ℝ)
    let V : ℝ := ((2 * r + 1) ^ d : ℝ)
    have hV_nn : 0 ≤ V := by positivity
    have hdouble : ∑ i : D, ∑ j ∈ N_sub i, e_U j = ∑ j : U, wt j * e_U j := by
      have h1 : ∀ i : D, ∑ j ∈ N_sub i, e_U j =
          ∑ j : U, (if j.1 ∈ shiftedBox i.1 r then e_U j else 0) :=
        fun i => Finset.sum_filter _ _
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h2 : ∑ i : D, (if j.1 ∈ shiftedBox i.1 r then e_U j else 0) =
          ∑ _i ∈ Finset.univ.filter (fun i : D => j.1 ∈ shiftedBox i.1 r), e_U j :=
        (Finset.sum_filter _ _).symm
      rw [h2, Finset.sum_const, nsmul_eq_mul]
    have hwt_nn : ∀ j : U, 0 ≤ wt j := fun _ => Nat.cast_nonneg _
    have hwt_le_V : ∀ j : U, wt j ≤ V := by
      intro j
      have hnat : (Finset.univ.filter (fun i : D => j.1 ∈ shiftedBox i.1 r)).card ≤
          (2 * r + 1) ^ d :=
        (Finset.card_le_card_of_injOn (fun i : D => i.1)
          (fun i hi => (mem_shiftedBox_comm i.1 j.1 r).mp (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h => Subtype.ext h)).trans (card_shiftedBox_eq j.1 r).le
      dsimp [wt, V]
      exact_mod_cast hnat
    have hN_le_V : ∀ i : D, ((N_sub i).card : ℝ) ≤ V := by
      intro i
      have hnat : (N_sub i).card ≤ (2 * r + 1) ^ d :=
        (Finset.card_le_card_of_injOn (fun j : U => j.1)
          (fun j hj => (Finset.mem_filter.mp hj).2)
          (fun _ _ _ _ h => Subtype.ext h)).trans (card_shiftedBox_eq i.1 r).le
      dsimp [V]
      exact_mod_cast hnat
    have hsum_wt_le : ∑ j : U, wt j ≤ (D.card : ℝ) * V := by
      have heq : ∑ j : U, wt j = ∑ i : D, ((N_sub i).card : ℝ) := by
        have h1 : ∀ j : U, wt j =
            ∑ i : D, (if j.1 ∈ shiftedBox i.1 r then (1 : ℝ) else 0) := by
          intro j
          dsimp [wt]
          rw [← Finset.sum_filter]
          simp
        have h2 : ∀ i : D, ((N_sub i).card : ℝ) =
            ∑ j : U, (if j.1 ∈ shiftedBox i.1 r then (1 : ℝ) else 0) := by
          intro i
          dsimp [N_sub]
          rw [← Finset.sum_filter]
          simp
        calc ∑ j : U, wt j
            = ∑ j : U, ∑ i : D, (if j.1 ∈ shiftedBox i.1 r then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl fun j _ => h1 j
          _ = ∑ i : D, ∑ j : U, (if j.1 ∈ shiftedBox i.1 r then (1 : ℝ) else 0) :=
              Finset.sum_comm
          _ = ∑ i : D, ((N_sub i).card : ℝ) :=
              Finset.sum_congr rfl fun i _ => (h2 i).symm
      rw [heq]
      calc ∑ i : D, ((N_sub i).card : ℝ) ≤ ∑ _i : D, V :=
            Finset.sum_le_sum fun i _ => hN_le_V i
        _ = (D.card : ℝ) * V := by simp
    have hsum_wt_sq : ∑ j : U, wt j ^ 2 ≤ (D.card : ℝ) * V ^ 2 := by
      calc ∑ j : U, wt j ^ 2 = ∑ j : U, wt j * wt j := by simp_rw [sq]
        _ ≤ ∑ j : U, V * wt j :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hwt_le_V j) (hwt_nn j)
        _ = V * ∑ j : U, wt j := (Finset.mul_sum _ _ _).symm
        _ ≤ V * ((D.card : ℝ) * V) := mul_le_mul_of_nonneg_left hsum_wt_le hV_nn
        _ = (D.card : ℝ) * V ^ 2 := by ring
    have hsum_e_sq : ∑ j : U, e_U j ^ 2 ≤ H / 2 :=
      hcpl_U_sum.trans (div_le_div_of_nonneg_right hkl_U_toReal zero_le_two)
    have hcs : ∑ j : U, wt j * e_U j ≤ V * Real.sqrt ((D.card : ℝ) * H / 2) := by
      calc ∑ j : U, wt j * e_U j
          ≤ Real.sqrt (∑ j : U, wt j ^ 2) * Real.sqrt (∑ j : U, e_U j ^ 2) :=
            Real.sum_mul_le_sqrt_mul_sqrt Finset.univ wt e_U
        _ ≤ Real.sqrt ((D.card : ℝ) * V ^ 2) * Real.sqrt (H / 2) :=
            mul_le_mul (Real.sqrt_le_sqrt hsum_wt_sq) (Real.sqrt_le_sqrt hsum_e_sq)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = Real.sqrt (V ^ 2 * ((D.card : ℝ) * H / 2)) := by
            rw [← Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg V))]
            congr 1
            ring
        _ = V * Real.sqrt ((D.card : ℝ) * H / 2) := by
            rw [Real.sqrt_mul (sq_nonneg V), Real.sqrt_sq hV_nn]
    calc ∑ i : D, cpl_D.real {q | q.1 i ≠ q.2 i}
        ≤ ∑ i : D, (certTail F r + ∑ j ∈ N_sub i, e_U j) :=
          Finset.sum_le_sum fun i _ => hsite_le i
      _ = (D.card : ℝ) * certTail F r + ∑ i : D, ∑ j ∈ N_sub i, e_U j := by
          rw [Finset.sum_add_distrib]
          simp
      _ = (D.card : ℝ) * certTail F r + ∑ j : U, wt j * e_U j := by rw [hdouble]
      _ ≤ (D.card : ℝ) * certTail F r + V * Real.sqrt ((D.card : ℝ) * H / 2) := by linarith

end CodingAndLabelMismatch

/-! ### Section 5: Gibbs Mixture Entropy Bounds, DLR Tower, and Uniform Surface Limit -/

section GibbsMixturesAndSurfaceLimit

private lemma mem_nnNeighbors_symm {d : ℕ} {x y : Site d} :
    y ∈ nnNeighbors x ↔ x ∈ nnNeighbors y := by
  simp only [nnNeighbors, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor <;> rintro ⟨i, rfl | rfl⟩
  · exact ⟨i, Or.inr (add_sub_cancel_right x (unitStep i)).symm⟩
  · exact ⟨i, Or.inl (sub_add_cancel x (unitStep i)).symm⟩
  · exact ⟨i, Or.inr (add_sub_cancel_right y (unitStep i)).symm⟩
  · exact ⟨i, Or.inl (sub_add_cancel y (unitStep i)).symm⟩

private lemma card_nnNeighbors_le_two_mul {d : ℕ} (y : Site d) :
    (nnNeighbors y).card ≤ 2 * d := by
  unfold nnNeighbors
  calc ((Finset.univ : Finset (Fin d)).biUnion
        (fun i => {y + unitStep i, y - unitStep i})).card
      ≤ ∑ i : Fin d, ({y + unitStep i, y - unitStep i} : Finset (Site d)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin d, 2 := Finset.sum_le_sum fun _ _ => Finset.card_le_two
    _ = 2 * d := by simp [mul_comm]

private lemma abs_spinDot_le_one' {n : ℕ} (s t : Spin n) : |spinDot s t| ≤ 1 := by
  calc |inner ℝ (s : Vec n) (t : Vec n)|
      ≤ ‖(s : Vec n)‖ * ‖(t : Vec n)‖ := abs_real_inner_le_norm _ _
    _ = 1 * 1 := by rw [mem_sphere_zero_iff_norm.mp s.2, mem_sphere_zero_iff_norm.mp t.2]
    _ = 1 := one_mul 1

private lemma abs_edgeEnergy_glue_sub_le {d n : ℕ} (β : ℝ) (Λ : Finset (Site d))
    (ω₁ ω₂ : Config d n) (σ : Λ → Spin n) :
    |edgeEnergy β Λ (glue Λ σ ω₁) - edgeEnergy β Λ (glue Λ σ ω₂)| ≤
      4 * (d : ℝ) * |β| * (((exteriorSites Λ).filter (fun y => ω₁ y ≠ ω₂ y)).card : ℝ) := by
  let Δ : Finset (Site d) := (exteriorSites Λ).filter (fun y => ω₁ y ≠ ω₂ y)
  let E_bad : Finset (Sym2 (Site d)) :=
    Δ.biUnion (fun z => (nnNeighbors z).image (fun w => s(z, w)))
  have hE_bad_card : E_bad.card ≤ 2 * d * Δ.card := by
    calc E_bad.card
        ≤ ∑ z ∈ Δ, ((nnNeighbors z).image (fun w => s(z, w))).card := Finset.card_biUnion_le
      _ ≤ ∑ z ∈ Δ, (nnNeighbors z).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ ≤ ∑ _z ∈ Δ, (2 * d) := Finset.sum_le_sum fun z _ => card_nnNeighbors_le_two_mul z
      _ = 2 * d * Δ.card := by simp [mul_comm]
  let term : Config d n → Sym2 (Site d) → ℝ := fun ω e =>
    Sym2.lift ⟨fun x y => spinDot (glue Λ σ ω x) (glue Λ σ ω y), fun _ _ => spinDot_symm _ _⟩ e
  have hterm_eq : ∀ e ∈ touchingEdges Λ, e ∉ E_bad → term ω₁ e = term ω₂ e := by
    intro e he hnot
    rcases Finset.mem_biUnion.mp he with ⟨x, hxΛ, hy_img⟩
    rcases Finset.mem_image.mp hy_img with ⟨y, hxy, rfl⟩
    simp only [term, Sym2.lift_mk]
    have hx_eq : glue Λ σ ω₁ x = glue Λ σ ω₂ x := by simp [glue, hxΛ]
    have hy_eq : glue Λ σ ω₁ y = glue Λ σ ω₂ y := by
      by_cases hyΛ : y ∈ Λ
      · simp [glue, hyΛ]
      · simp only [glue, hyΛ, ↓reduceDIte]
        by_contra hne
        apply hnot
        have hy_ext : y ∈ exteriorSites Λ :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨x, hxΛ, hxy⟩, hyΛ⟩
        have hy_Δ : y ∈ Δ := Finset.mem_filter.mpr ⟨hy_ext, hne⟩
        refine Finset.mem_biUnion.mpr ⟨y, hy_Δ, ?_⟩
        exact Finset.mem_image.mpr ⟨x, mem_nnNeighbors_symm.mp hxy, Sym2.eq_swap⟩
    rw [hx_eq, hy_eq]
  have hterm_le : ∀ e : Sym2 (Site d), |term ω₁ e - term ω₂ e| ≤ 2 := by
    intro e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [term, Sym2.lift_mk]
      have h1 := abs_spinDot_le_one' (glue Λ σ ω₁ u) (glue Λ σ ω₁ v)
      have h2 := abs_spinDot_le_one' (glue Λ σ ω₂ u) (glue Λ σ ω₂ v)
      linarith [abs_sub (spinDot (glue Λ σ ω₁ u) (glue Λ σ ω₁ v))
        (spinDot (glue Λ σ ω₂ u) (glue Λ σ ω₂ v))]
  change |β * ∑ e ∈ touchingEdges Λ, term ω₁ e - β * ∑ e ∈ touchingEdges Λ, term ω₂ e| ≤ _
  rw [← mul_sub, abs_mul, ← Finset.sum_sub_distrib]
  have hsum_le : |∑ e ∈ touchingEdges Λ, (term ω₁ e - term ω₂ e)| ≤ 2 * (E_bad.card : ℝ) := by
    calc |∑ e ∈ touchingEdges Λ, (term ω₁ e - term ω₂ e)|
        ≤ ∑ e ∈ touchingEdges Λ, |term ω₁ e - term ω₂ e| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ e ∈ (touchingEdges Λ).filter (· ∈ E_bad), |term ω₁ e - term ω₂ e| +
            ∑ e ∈ (touchingEdges Λ).filter (· ∉ E_bad), |term ω₁ e - term ω₂ e| :=
          (Finset.sum_filter_add_sum_filter_not (touchingEdges Λ) (· ∈ E_bad) _).symm
      _ = ∑ e ∈ (touchingEdges Λ).filter (· ∈ E_bad), |term ω₁ e - term ω₂ e| := by
          have hz : ∑ e ∈ (touchingEdges Λ).filter (· ∉ E_bad), |term ω₁ e - term ω₂ e| = 0 :=
            Finset.sum_eq_zero fun e he => by
              rw [hterm_eq e (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2,
                sub_self, abs_zero]
          rw [hz, add_zero]
      _ ≤ ∑ e ∈ E_bad, |term ω₁ e - term ω₂ e| :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun e he => (Finset.mem_filter.mp he).2) (fun _ _ _ => abs_nonneg _)
      _ ≤ ∑ _e ∈ E_bad, (2 : ℝ) := Finset.sum_le_sum fun e _ => hterm_le e
      _ = 2 * (E_bad.card : ℝ) := by simp [mul_comm]
  calc |β| * |∑ e ∈ touchingEdges Λ, (term ω₁ e - term ω₂ e)|
      ≤ |β| * (2 * (E_bad.card : ℝ)) := mul_le_mul_of_nonneg_left hsum_le (abs_nonneg β)
    _ ≤ |β| * (2 * ((2 * d * Δ.card : ℕ) : ℝ)) := by gcongr
    _ = 4 * (d : ℝ) * |β| * (Δ.card : ℝ) := by push_cast; ring

private lemma zeroFieldGibbsInterior_congr_exterior {d n : ℕ} (β : ℝ) (Λ : Finset (Site d))
    {ω₁ ω₂ : Config d n} (h : ∀ y ∈ exteriorSites Λ, ω₁ y = ω₂ y) :
    zeroFieldGibbsInterior β Λ ω₁ = zeroFieldGibbsInterior β Λ ω₂ := by
  unfold zeroFieldGibbsInterior
  refine tilted_congr (ae_of_all _ fun σ => ?_)
  have hfilter : (exteriorSites Λ).filter (fun y => ω₁ y ≠ ω₂ y) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro y hy hne
    exact hne (h y hy)
  have hle := abs_edgeEnergy_glue_sub_le β Λ ω₁ ω₂ σ
  rw [hfilter, Finset.card_empty, Nat.cast_zero, mul_zero] at hle
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

private lemma continuous_exp_edgeEnergy_pair {d n : ℕ} (β : ℝ) (Λ : Finset (Site d)) :
    Continuous (fun p : Config d n × (Λ → Spin n) =>
      Real.exp (edgeEnergy β Λ (glue Λ p.2 p.1))) := by
  have hcont_glue2 : Continuous (fun p : Config d n × (Λ → Spin n) => glue Λ p.2 p.1) := by
    refine continuous_pi fun x => ?_
    unfold glue
    by_cases hx : x ∈ Λ
    · simp only [hx, ↓reduceDIte]; exact (continuous_apply (⟨x, hx⟩ : Λ)).comp continuous_snd
    · simp only [hx, ↓reduceDIte]; exact (continuous_apply x).comp continuous_fst
  refine Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun e _ => ?_))
  induction e using Sym2.ind with
  | _ x y =>
    exact Continuous.inner
      (continuous_subtype_val.comp ((continuous_apply x).comp hcont_glue2))
      (continuous_subtype_val.comp ((continuous_apply y).comp hcont_glue2))

private lemma measurable_zeroFieldGibbsInterior {d n : ℕ} [NeZero n]
    (β : ℝ) (Λ : Finset (Site d)) :
    Measurable (zeroFieldGibbsInterior (d := d) (n := n) β Λ) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have hrew : (fun ω : Config d n => zeroFieldGibbsInterior β Λ ω S) =
      fun ω => ∫⁻ σ : Λ → Spin n,
        ENNReal.ofReal (Real.exp (edgeEnergy β Λ (glue Λ σ ω)) /
          ∫ σ' : Λ → Spin n, Real.exp (edgeEnergy β Λ (glue Λ σ' ω)) ∂(refMeasure Λ n)) *
          S.indicator 1 σ ∂(refMeasure Λ n) := by
    funext ω
    unfold zeroFieldGibbsInterior
    rw [tilted_apply' _ _ hS, ← lintegral_indicator hS]
    refine lintegral_congr fun σ => ?_
    by_cases hmem : σ ∈ S <;> simp [Set.indicator, hmem]
  rw [hrew]
  have hcont_E2 := continuous_exp_edgeEnergy_pair (n := n) β Λ
  have hmeas_Z : Measurable (fun ω : Config d n =>
      ∫ σ' : Λ → Spin n, Real.exp (edgeEnergy β Λ (glue Λ σ' ω)) ∂(refMeasure Λ n)) :=
    hcont_E2.stronglyMeasurable.integral_prod_right'.measurable
  have hmeas_int : Measurable (fun p : Config d n × (Λ → Spin n) =>
      ENNReal.ofReal (Real.exp (edgeEnergy β Λ (glue Λ p.2 p.1)) /
        ∫ σ' : Λ → Spin n, Real.exp (edgeEnergy β Λ (glue Λ σ' p.1)) ∂(refMeasure Λ n)) *
        S.indicator 1 p.2) :=
    ((hcont_E2.measurable.div (hmeas_Z.comp measurable_fst)).ennreal_ofReal).mul
      ((measurable_const.indicator hS).comp measurable_snd)
  exact hmeas_int.lintegral_prod_right'

private lemma measurable_zeroFieldGibbsKernel' {d n : ℕ} [NeZero n]
    (β : ℝ) (Λ : Finset (Site d)) :
    Measurable (zeroFieldGibbsKernel (d := d) (n := n) β Λ) := by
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
    by_cases hmem : glue Λ σ ω ∈ A <;> simp [Set.indicator, hmem]
  rw [hrew]
  have hcont_glue2 : Continuous (fun p : Config d n × (Λ → Spin n) => glue Λ p.2 p.1) := by
    refine continuous_pi fun x => ?_
    unfold glue
    by_cases hx : x ∈ Λ
    · simp only [hx, ↓reduceDIte]; exact (continuous_apply (⟨x, hx⟩ : Λ)).comp continuous_snd
    · simp only [hx, ↓reduceDIte]; exact (continuous_apply x).comp continuous_fst
  have hcont_E2 := continuous_exp_edgeEnergy_pair (n := n) β Λ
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

private def splitSubvol' {d n : ℕ} {Λ₁ Λ₂ : Finset (Site d)}
    (p : (Λ₁ → Spin n) × ({x : Λ₂ // x.1 ∉ Λ₁} → Spin n)) : Λ₂ → Spin n :=
  fun x => if hx : x.1 ∈ Λ₁ then p.1 ⟨x.1, hx⟩ else p.2 ⟨x, hx⟩

private lemma continuous_splitSubvol' {d n : ℕ} {Λ₁ Λ₂ : Finset (Site d)} :
    Continuous (splitSubvol' (d := d) (n := n) (Λ₁ := Λ₁) (Λ₂ := Λ₂)) := by
  refine continuous_pi fun x => ?_
  unfold splitSubvol'
  by_cases hx : x.1 ∈ Λ₁
  · simp only [hx, ↓reduceDIte]; exact (continuous_apply (⟨x.1, hx⟩ : Λ₁)).comp continuous_fst
  · simp only [hx, ↓reduceDIte]; exact (continuous_apply (⟨x, hx⟩ : {y : Λ₂ // y.1 ∉ Λ₁})).comp continuous_snd

private lemma refMeasure_eq_map_splitSubvol' {d n : ℕ} [NeZero n]
    {Λ₁ Λ₂ : Finset (Site d)} (hsub : Λ₁ ⊆ Λ₂) :
    ((refMeasure Λ₁ n).prod (Measure.pi fun _ : {x : Λ₂ // x.1 ∉ Λ₁} => uniformSpin n)).map
      (splitSubvol' (Λ₁ := Λ₁) (Λ₂ := Λ₂)) = refMeasure Λ₂ n := by
  let R := {x : Λ₂ // x.1 ∉ Λ₁}
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply continuous_splitSubvol'.measurable (MeasurableSet.univ_pi hs)]
  have hpre : (splitSubvol' (Λ₁ := Λ₁) (Λ₂ := Λ₂)) ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun x : Λ₁ => s ⟨x.1, hsub x.2⟩) ×ˢ (Set.univ.pi fun y : R => s y.1) := by
    ext ⟨σ₁, σ₂⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod, splitSubvol']
    constructor
    · intro h
      refine ⟨fun x => ?_, fun y => ?_⟩
      · have hx := h ⟨x.1, hsub x.2⟩; simp only [x.2, ↓reduceDIte] at hx; exact hx
      · have hy := h y.1; simp only [y.2, ↓reduceDIte] at hy; exact hy
    · rintro ⟨h1, h2⟩ x
      by_cases hx : x.1 ∈ Λ₁
      · simp only [hx, ↓reduceDIte]; exact h1 ⟨x.1, hx⟩
      · simp only [hx, ↓reduceDIte]; exact h2 ⟨x, hx⟩
  rw [hpre, Measure.prod_prod, refMeasure, Measure.pi_pi, Measure.pi_pi]
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun x : Λ₂ => x.1 ∈ Λ₁)
    (fun x : Λ₂ => uniformSpin n (s x))]
  congr 1
  let e₁ : Λ₁ ≃ {x : Λ₂ // x.1 ∈ Λ₁} :=
    { toFun := fun x => ⟨⟨x.1, hsub x.2⟩, x.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Equiv.prod_comp e₁ (fun y : {x : Λ₂ // x.1 ∈ Λ₁} => uniformSpin n (s y.1))

private lemma touchingEdges_mono' {d : ℕ} {Λ₁ Λ₂ : Finset (Site d)} (hsub : Λ₁ ⊆ Λ₂) :
    touchingEdges Λ₁ ⊆ touchingEdges Λ₂ := by
  intro e he
  simp only [touchingEdges, Finset.mem_biUnion, Finset.mem_image] at he ⊢
  rcases he with ⟨x, hx, y, hy, rfl⟩
  exact ⟨x, hsub hx, y, hy, rfl⟩

private lemma not_mem_of_mem_touchingEdges_sdiff' {d : ℕ} {Λ₁ Λ₂ : Finset (Site d)}
    {e : Sym2 (Site d)} (he : e ∈ touchingEdges Λ₂ \ touchingEdges Λ₁)
    {v : Site d} (hv : v ∈ e) : v ∉ Λ₁ := by
  rcases Finset.mem_sdiff.mp he with ⟨he2, he1⟩
  simp only [touchingEdges, Finset.mem_biUnion, Finset.mem_image] at he2
  rcases he2 with ⟨x, _, y, hxy, rfl⟩
  intro hv1
  apply he1
  simp only [touchingEdges, Finset.mem_biUnion, Finset.mem_image]
  rcases Sym2.mem_iff.mp hv with rfl | rfl
  · exact ⟨v, hv1, y, hxy, rfl⟩
  · exact ⟨v, hv1, x, mem_nnNeighbors_symm.mp hxy, Sym2.eq_swap⟩

private lemma zeroFieldGibbsKernel_bind_tower' {d n : ℕ} [NeZero n]
    (β : ℝ) {Λ₁ Λ₂ : Finset (Site d)} (hsub : Λ₁ ⊆ Λ₂) (b : Config d n) :
    (zeroFieldGibbsKernel β Λ₂ b).bind (zeroFieldGibbsKernel β Λ₁) =
      zeroFieldGibbsKernel β Λ₂ b := by
  let R := {x : Λ₂ // x.1 ∉ Λ₁}
  let μ₁ := refMeasure Λ₁ n
  let extR : (R → Spin n) → Config d n := fun σ₂ x =>
    if hx2 : x ∈ Λ₂ then (if hx1 : x ∈ Λ₁ then b x else σ₂ ⟨⟨x, hx2⟩, hx1⟩) else b x
  have hcont_extR : Continuous extR := by
    refine continuous_pi fun x => ?_
    unfold extR
    by_cases hx2 : x ∈ Λ₂
    · by_cases hx1 : x ∈ Λ₁
      · simp only [hx2, hx1, ↓reduceDIte]; exact continuous_const
      · simp only [hx2, hx1, ↓reduceDIte]
        exact continuous_apply (⟨⟨x, hx2⟩, hx1⟩ : R)
    · simp only [hx2, ↓reduceDIte]; exact continuous_const
  have hglue_eq : ∀ (σ₁ : Λ₁ → Spin n) (σ₂ : R → Spin n),
      glue Λ₁ σ₁ (extR σ₂) = glue Λ₂ (splitSubvol' (σ₁, σ₂)) b := by
    intro σ₁ σ₂; ext x : 1
    unfold glue extR splitSubvol'
    by_cases hx1 : x ∈ Λ₁
    · simp [hx1, hsub hx1]
    · by_cases hx2 : x ∈ Λ₂ <;> simp [hx1, hx2]
  have hglue_ignore : ∀ (σ₁ τ₁ : Λ₁ → Spin n) (σ₂ : R → Spin n),
      glue Λ₁ σ₁ (glue Λ₂ (splitSubvol' (τ₁, σ₂)) b) = glue Λ₁ σ₁ (extR σ₂) := by
    intro σ₁ τ₁ σ₂; ext x : 1
    unfold glue extR splitSubvol'
    by_cases hx1 : x ∈ Λ₁
    · simp [hx1]
    · by_cases hx2 : x ∈ Λ₂ <;> simp [hx1, hx2]
  have hK₁_ignore : ∀ (τ₁ : Λ₁ → Spin n) (σ₂ : R → Spin n),
      zeroFieldGibbsKernel β Λ₁ (glue Λ₂ (splitSubvol' (τ₁, σ₂)) b) =
        zeroFieldGibbsKernel β Λ₁ (extR σ₂) := by
    intro τ₁ σ₂
    ext A hA
    rw [zeroFieldGibbsKernel, zeroFieldGibbsKernel,
      Measure.map_apply (continuous_glue Λ₁ _).measurable hA,
      Measure.map_apply (continuous_glue Λ₁ _).measurable hA]
    have hfn : (fun σ₁ : Λ₁ → Spin n => glue Λ₁ σ₁ (glue Λ₂ (splitSubvol' (τ₁, σ₂)) b)) =
        fun σ₁ => glue Λ₁ σ₁ (extR σ₂) := funext fun σ₁ => hglue_ignore σ₁ τ₁ σ₂
    simp_rw [zeroFieldGibbsInterior, hfn, hglue_ignore _ τ₁ σ₂]
  let E_rest : (R → Spin n) → ℝ := fun σ₂ =>
    β * ∑ e ∈ touchingEdges Λ₂ \ touchingEdges Λ₁,
      Sym2.lift ⟨fun x y => spinDot (extR σ₂ x) (extR σ₂ y), fun _ _ => spinDot_symm _ _⟩ e
  have hE_split : ∀ (σ₁ : Λ₁ → Spin n) (σ₂ : R → Spin n),
      edgeEnergy β Λ₂ (glue Λ₂ (splitSubvol' (σ₁, σ₂)) b) =
        edgeEnergy β Λ₁ (glue Λ₁ σ₁ (extR σ₂)) + E_rest σ₂ := by
    intro σ₁ σ₂
    rw [← hglue_eq σ₁ σ₂]
    unfold edgeEnergy E_rest
    rw [← mul_add]; congr 1
    rw [← Finset.sum_sdiff (touchingEdges_mono' hsub), add_comm]
    refine congr_arg₂ (· + ·) rfl (Finset.sum_congr rfl fun e he => ?_)
    induction e using Sym2.ind with
    | _ x y =>
      have hx1 : x ∉ Λ₁ := not_mem_of_mem_touchingEdges_sdiff' he (Sym2.mem_mk_left _ _)
      have hy1 : y ∉ Λ₁ := not_mem_of_mem_touchingEdges_sdiff' he (Sym2.mem_mk_right _ _)
      simp [glue, hx1, hy1]
  let Z₂ : ℝ := ∫ σ : Λ₂ → Spin n, Real.exp (edgeEnergy β Λ₂ (glue Λ₂ σ b)) ∂(refMeasure Λ₂ n)
  let Z₁ : (R → Spin n) → ℝ := fun σ₂ =>
    ∫ σ₁ : Λ₁ → Spin n, Real.exp (edgeEnergy β Λ₁ (glue Λ₁ σ₁ (extR σ₂))) ∂μ₁
  have hZ₁_pos : ∀ σ₂ : R → Spin n, 0 < Z₁ σ₂ := fun σ₂ =>
    integral_exp_pos ((Real.continuous_exp.comp (continuous_edgeEnergy_glue β Λ₁ (extR σ₂))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  have hZ₁_eq_lint : ∀ σ₂ : R → Spin n,
      ENNReal.ofReal (Z₁ σ₂) =
        ∫⁻ σ₁ : Λ₁ → Spin n, ENNReal.ofReal (Real.exp (edgeEnergy β Λ₁ (glue Λ₁ σ₁ (extR σ₂)))) ∂μ₁ :=
    fun σ₂ => ofReal_integral_eq_lintegral_ofReal
      ((Real.continuous_exp.comp (continuous_edgeEnergy_glue β Λ₁ (extR σ₂))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)
  ext A hA
  have hK₁_m : Measurable (fun ω : Config d n => zeroFieldGibbsKernel β Λ₁ ω A) :=
    (Measure.measurable_coe hA).comp (measurable_zeroFieldGibbsKernel' β Λ₁)
  rw [Measure.bind_apply hA (measurable_zeroFieldGibbsKernel' β Λ₁).aemeasurable,
    zeroFieldGibbsKernel, lintegral_map hK₁_m (continuous_glue Λ₂ b).measurable,
    Measure.map_apply (continuous_glue Λ₂ b).measurable hA,
    zeroFieldGibbsInterior, tilted_apply' (refMeasure Λ₂ n) _ ((continuous_glue Λ₂ b).measurable hA),
    lintegral_tilted (μ := refMeasure Λ₂ n) (fun σ => edgeEnergy β Λ₂ (glue Λ₂ σ b))]
  have href := refMeasure_eq_map_splitSubvol' (n := n) hsub
  have hw_m : Measurable (fun σ : Λ₂ → Spin n =>
      ENNReal.ofReal (Real.exp (edgeEnergy β Λ₂ (glue Λ₂ σ b)) / Z₂)) :=
    ENNReal.continuous_ofReal.measurable.comp
      ((Real.continuous_exp.comp (continuous_edgeEnergy_glue β Λ₂ b)).measurable.div_const _)
  have hL_m : Measurable (fun σ : Λ₂ → Spin n =>
      ENNReal.ofReal (Real.exp (edgeEnergy β Λ₂ (glue Λ₂ σ b)) / Z₂) *
        zeroFieldGibbsKernel β Λ₁ (glue Λ₂ σ b) A) :=
    hw_m.mul (hK₁_m.comp (continuous_glue Λ₂ b).measurable)
  have hR_m : Measurable (((fun σ : Λ₂ → Spin n => glue Λ₂ σ b) ⁻¹' A).indicator
      (fun σ : Λ₂ → Spin n => ENNReal.ofReal (Real.exp (edgeEnergy β Λ₂ (glue Λ₂ σ b)) / Z₂))) :=
    hw_m.indicator ((continuous_glue Λ₂ b).measurable hA)
  rw [← lintegral_indicator ((continuous_glue Λ₂ b).measurable hA)]
  change ∫⁻ σ, ENNReal.ofReal (Real.exp (edgeEnergy β Λ₂ (glue Λ₂ σ b)) / Z₂) *
        zeroFieldGibbsKernel β Λ₁ (glue Λ₂ σ b) A ∂(refMeasure Λ₂ n) =
      ∫⁻ σ, ((fun σ => glue Λ₂ σ b) ⁻¹' A).indicator
        (fun σ => ENNReal.ofReal (Real.exp (edgeEnergy β Λ₂ (glue Λ₂ σ b)) / Z₂)) σ
        ∂(refMeasure Λ₂ n)
  rw [← href,
    lintegral_map hL_m continuous_splitSubvol'.measurable,
    lintegral_map hR_m continuous_splitSubvol'.measurable]
  have hprod1_m : Measurable (fun p : (Λ₁ → Spin n) × (R → Spin n) =>
      ENNReal.ofReal (Real.exp (edgeEnergy β Λ₂ (glue Λ₂ (splitSubvol' p) b)) / Z₂) *
        zeroFieldGibbsKernel β Λ₁ (glue Λ₂ (splitSubvol' p) b) A) :=
    hL_m.comp continuous_splitSubvol'.measurable
  have hprod2_m : Measurable (fun p : (Λ₁ → Spin n) × (R → Spin n) =>
      ((fun σ : Λ₂ → Spin n => glue Λ₂ σ b) ⁻¹' A).indicator
        (fun σ => ENNReal.ofReal (Real.exp (edgeEnergy β Λ₂ (glue Λ₂ σ b)) / Z₂))
        (splitSubvol' p)) :=
    hR_m.comp continuous_splitSubvol'.measurable
  rw [lintegral_prod_symm _ hprod1_m.aemeasurable,
    lintegral_prod_symm _ hprod2_m.aemeasurable]
  refine lintegral_congr fun σ₂ => ?_
  simp_rw [hK₁_ignore _ σ₂, hE_split _ σ₂, Real.exp_add]
  have hZ₂_nn : 0 ≤ Z₂ := integral_nonneg fun _ => (Real.exp_pos _).le
  have hfac : ∀ τ₁ : Λ₁ → Spin n,
      ENNReal.ofReal ((Real.exp (edgeEnergy β Λ₁ (glue Λ₁ τ₁ (extR σ₂))) *
        Real.exp (E_rest σ₂)) / Z₂) =
      ENNReal.ofReal (Real.exp (E_rest σ₂) / Z₂) *
        ENNReal.ofReal (Real.exp (edgeEnergy β Λ₁ (glue Λ₁ τ₁ (extR σ₂)))) := fun τ₁ => by
    rw [← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le hZ₂_nn)]
    congr 1; ring
  simp_rw [hfac]
  have he₁_m : Measurable (fun τ₁ : Λ₁ → Spin n =>
      ENNReal.ofReal (Real.exp (edgeEnergy β Λ₁ (glue Λ₁ τ₁ (extR σ₂))))) :=
    ENNReal.continuous_ofReal.measurable.comp
      (Real.continuous_exp.comp (continuous_edgeEnergy_glue β Λ₁ (extR σ₂))).measurable
  rw [lintegral_mul_const _ (he₁_m.const_mul _), lintegral_const_mul _ he₁_m, ← hZ₁_eq_lint σ₂]
  rw [zeroFieldGibbsKernel, Measure.map_apply (continuous_glue Λ₁ (extR σ₂)).measurable hA,
    zeroFieldGibbsInterior, tilted_apply' μ₁ _ ((continuous_glue Λ₁ (extR σ₂)).measurable hA),
    ← lintegral_indicator ((continuous_glue Λ₁ (extR σ₂)).measurable hA)]
  have hZ₁_ne0 : ENNReal.ofReal (Z₁ σ₂) ≠ 0 := (ENNReal.ofReal_pos.mpr (hZ₁_pos σ₂)).ne'
  have hZ₁_netop : ENNReal.ofReal (Z₁ σ₂) ≠ ∞ := ENNReal.ofReal_ne_top
  have hdiv_pull : ∀ σ₁ : Λ₁ → Spin n,
      ((fun σ₁ => glue Λ₁ σ₁ (extR σ₂)) ⁻¹' A).indicator
        (fun σ₁ => ENNReal.ofReal (Real.exp (edgeEnergy β Λ₁ (glue Λ₁ σ₁ (extR σ₂))) / Z₁ σ₂)) σ₁ =
      (ENNReal.ofReal (Z₁ σ₂))⁻¹ *
        ((fun σ₁ => glue Λ₁ σ₁ (extR σ₂)) ⁻¹' A).indicator
          (fun σ₁ => ENNReal.ofReal (Real.exp (edgeEnergy β Λ₁ (glue Λ₁ σ₁ (extR σ₂))))) σ₁ := by
    intro σ₁
    by_cases hmem : glue Λ₁ σ₁ (extR σ₂) ∈ A
    · simp only [Set.indicator, Set.mem_preimage, hmem, ↓reduceIte, div_eq_inv_mul,
        ENNReal.ofReal_mul (inv_nonneg.mpr (hZ₁_pos σ₂).le),
        ENNReal.ofReal_inv_of_pos (hZ₁_pos σ₂)]
    · simp [Set.indicator, hmem]
  rw [lintegral_congr hdiv_pull]
  rw [lintegral_const_mul _ (he₁_m.indicator ((continuous_glue Λ₁ (extR σ₂)).measurable hA)),
    mul_assoc, ← mul_assoc (ENNReal.ofReal (Z₁ σ₂)) (ENNReal.ofReal (Z₁ σ₂))⁻¹,
    ENNReal.mul_inv_cancel hZ₁_ne0 hZ₁_netop, one_mul,
    ← lintegral_const_mul _ (he₁_m.indicator ((continuous_glue Λ₁ (extR σ₂)).measurable hA))]
  refine lintegral_congr fun σ₁ => ?_
  have hmem_iff : glue Λ₁ σ₁ (extR σ₂) ∈ A ↔ glue Λ₂ (splitSubvol' (σ₁, σ₂)) b ∈ A := by
    rw [hglue_eq σ₁ σ₂]
  by_cases hmem : glue Λ₂ (splitSubvol' (σ₁, σ₂)) b ∈ A
  · have hmem1 : glue Λ₁ σ₁ (extR σ₂) ∈ A := hmem_iff.mpr hmem
    simp [Set.indicator, Set.mem_preimage, hmem, hmem1, hE_split σ₁ σ₂, Real.exp_add, hfac σ₁]
  · have hmem1 : glue Λ₁ σ₁ (extR σ₂) ∉ A := fun h => hmem (hmem_iff.mp h)
    simp [Set.indicator, Set.mem_preimage, hmem, hmem1]

private lemma zeroFieldGibbsState_bind_eq' {d n : ℕ} [NeZero n] (β : ℝ)
    (Λ : Finset (Site d)) {μ : Measure (Config d n)} (hg : IsZeroFieldGibbsState β μ) :
    μ.bind (zeroFieldGibbsKernel β Λ) = μ := by
  ext A hA
  rw [Measure.bind_apply hA (measurable_zeroFieldGibbsKernel' β Λ).aemeasurable, ← hg.2 Λ A hA]

private lemma isProb_of_isKernelMixture {d n : ℕ} [NeZero n] {β : ℝ} {D : Finset (Site d)}
    {η : Measure (Config d n)} (hη : IsKernelMixture β D η) :
    IsProbabilityMeasure η := by
  rcases hη with ⟨ρ, hρ, rfl⟩
  have : IsProbabilityMeasure ρ := hρ
  refine ⟨?_⟩
  rw [Measure.bind_apply .univ (measurable_zeroFieldGibbsKernel' β D).aemeasurable]
  simp [measure_univ]

private lemma isKernelMixture_bind_eq {d n : ℕ} [NeZero n] {β : ℝ}
    {Λ₁ Λ₂ : Finset (Site d)} (hsub : Λ₁ ⊆ Λ₂)
    {η : Measure (Config d n)} (hη : IsKernelMixture β Λ₂ η) :
    η.bind (zeroFieldGibbsKernel β Λ₁) = η := by
  rcases hη with ⟨ρ, _, rfl⟩
  rw [Measure.bind_bind (measurable_zeroFieldGibbsKernel' β Λ₂).aemeasurable
    (measurable_zeroFieldGibbsKernel' β Λ₁).aemeasurable]
  simp_rw [zeroFieldGibbsKernel_bind_tower' β hsub]

private lemma map_restrict_bind_zeroFieldGibbsKernel {d n : ℕ} [NeZero n]
    (β : ℝ) (Λ : Finset (Site d)) (ν : Measure (Config d n)) :
    (ν.bind (zeroFieldGibbsKernel β Λ)).map Λ.restrict =
      ν.bind (zeroFieldGibbsInterior β Λ) := by
  have hres : Measurable (Λ.restrict : Config d n → (Λ → Spin n)) :=
    measurable_pi_iff.mpr fun x => measurable_pi_apply x.1
  have hpt : ∀ ω : Config d n,
      (zeroFieldGibbsKernel β Λ ω).map Λ.restrict = zeroFieldGibbsInterior β Λ ω := by
    intro ω
    unfold zeroFieldGibbsKernel
    rw [Measure.map_map hres (continuous_glue Λ ω).measurable]
    have hid : Λ.restrict ∘ (fun σ : Λ → Spin n => glue Λ σ ω) = id := by
      funext σ x
      simp [glue, x.2]
    rw [hid, Measure.map_id]
  ext S hS
  rw [Measure.map_apply hres hS,
    Measure.bind_apply (hres hS) (measurable_zeroFieldGibbsKernel' β Λ).aemeasurable,
    Measure.bind_apply hS (measurable_zeroFieldGibbsInterior β Λ).aemeasurable]
  refine lintegral_congr fun ω => ?_
  rw [← Measure.map_apply hres hS, hpt ω]

private lemma filter_card_eq_sum_indicator {d n : ℕ} (S : Finset (Site d))
    (p : Config d n × Config d n) :
    ((S.filter (fun y => p.1 y ≠ p.2 y)).card : ℝ) =
      ∑ y ∈ S, ({q : Config d n × Config d n | q.1 y ≠ q.2 y}).indicator (fun _ => (1 : ℝ)) p := by
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hne : p.1 y ≠ p.2 y <;> simp [Set.indicator, hne]

private lemma measurableSet_pair_site_ne {d n : ℕ} (y : Site d) :
    MeasurableSet {q : Config d n × Config d n | q.1 y ≠ q.2 y} :=
  (measurableSet_eq_fun ((measurable_pi_apply y).comp measurable_fst)
    ((measurable_pi_apply y).comp measurable_snd)).compl

private lemma measurable_filter_card {d n : ℕ} (S : Finset (Site d)) :
    Measurable (fun p : Config d n × Config d n =>
      ((S.filter (fun y => p.1 y ≠ p.2 y)).card : ℝ)) := by
  have heq : (fun p : Config d n × Config d n => ((S.filter (fun y => p.1 y ≠ p.2 y)).card : ℝ)) =
      fun p => ∑ y ∈ S, ({q : Config d n × Config d n | q.1 y ≠ q.2 y}).indicator
        (fun _ => (1 : ℝ)) p :=
    funext (filter_card_eq_sum_indicator S)
  rw [heq]
  exact Finset.measurable_sum S fun y _ => measurable_const.indicator (measurableSet_pair_site_ne y)

private lemma integrable_filter_card {d n : ℕ} (S : Finset (Site d))
    (π : Measure (Config d n × Config d n)) [IsProbabilityMeasure π] :
    Integrable (fun p : Config d n × Config d n =>
      ((S.filter (fun y => p.1 y ≠ p.2 y)).card : ℝ)) π := by
  have heq : (fun p : Config d n × Config d n => ((S.filter (fun y => p.1 y ≠ p.2 y)).card : ℝ)) =
      fun p => ∑ y ∈ S, ({q : Config d n × Config d n | q.1 y ≠ q.2 y}).indicator
        (fun _ => (1 : ℝ)) p :=
    funext (filter_card_eq_sum_indicator S)
  rw [heq]
  exact integrable_finsetSum S fun y _ =>
    (integrable_const (1 : ℝ)).indicator (measurableSet_pair_site_ne y)

private lemma integral_filter_card_eq_sum {d n : ℕ} (S : Finset (Site d))
    (π : Measure (Config d n × Config d n)) [IsProbabilityMeasure π] :
    ∫ p, ((S.filter (fun y => p.1 y ≠ p.2 y)).card : ℝ) ∂π =
      ∑ y ∈ S, π.real {q | q.1 y ≠ q.2 y} := by
  have heq : (fun p : Config d n × Config d n => ((S.filter (fun y => p.1 y ≠ p.2 y)).card : ℝ)) =
      fun p => ∑ y ∈ S, ({q : Config d n × Config d n | q.1 y ≠ q.2 y}).indicator
        (fun _ => (1 : ℝ)) p :=
    funext (filter_card_eq_sum_indicator S)
  rw [heq, integral_finsetSum S (fun y _ =>
    (integrable_const (1 : ℝ)).indicator (measurableSet_pair_site_ne y))]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_indicator_const _ (measurableSet_pair_site_ne y), smul_eq_mul, mul_one]

/-- Joint convexity and boundary-disagreement KL bound for mixtures of finite-volume zero-field
Gibbs interior laws under an arbitrary exterior coupling `π`. -/
private lemma klDiv_bind_zeroFieldGibbsInterior_le {d n : ℕ} [NeZero n]
    (β : ℝ) (Λ : Finset (Site d))
    (π : Measure (Config d n × Config d n)) [IsProbabilityMeasure π] :
    klDiv ((π.map Prod.fst).bind (zeroFieldGibbsInterior β Λ))
      ((π.map Prod.snd).bind (zeroFieldGibbsInterior β Λ)) ≤
      ENNReal.ofReal (8 * (d : ℝ) * |β| *
        ∫ p, (((exteriorSites Λ).filter (fun y => p.1 y ≠ p.2 y)).card : ℝ) ∂π) := by
  let K₁ : Kernel (Config d n × Config d n) (Λ → Spin n) :=
    { toFun := fun p => zeroFieldGibbsInterior β Λ p.1
      measurable' := (measurable_zeroFieldGibbsInterior β Λ).comp measurable_fst }
  let K₂ : Kernel (Config d n × Config d n) (Λ → Spin n) :=
    { toFun := fun p => zeroFieldGibbsInterior β Λ p.2
      measurable' := (measurable_zeroFieldGibbsInterior β Λ).comp measurable_snd }
  have : IsMarkovKernel K₁ :=
    ⟨fun p => by change IsProbabilityMeasure (zeroFieldGibbsInterior β Λ p.1); infer_instance⟩
  have : IsMarkovKernel K₂ :=
    ⟨fun p => by change IsProbabilityMeasure (zeroFieldGibbsInterior β Λ p.2); infer_instance⟩
  have hsnd₁ : (π ⊗ₘ K₁).map Prod.snd = (π.map Prod.fst).bind (zeroFieldGibbsInterior β Λ) := by
    ext S hS
    have hmS : Measurable (fun a : Config d n => zeroFieldGibbsInterior β Λ a S) :=
      (Measure.measurable_coe hS).comp (measurable_zeroFieldGibbsInterior β Λ)
    rw [Measure.map_apply measurable_snd hS, Measure.compProd_apply (measurable_snd hS),
      Measure.bind_apply hS (measurable_zeroFieldGibbsInterior β Λ).aemeasurable,
      lintegral_map hmS measurable_fst]
    rfl
  have hsnd₂ : (π ⊗ₘ K₂).map Prod.snd = (π.map Prod.snd).bind (zeroFieldGibbsInterior β Λ) := by
    ext S hS
    have hmS : Measurable (fun a : Config d n => zeroFieldGibbsInterior β Λ a S) :=
      (Measure.measurable_coe hS).comp (measurable_zeroFieldGibbsInterior β Λ)
    rw [Measure.map_apply measurable_snd hS, Measure.compProd_apply (measurable_snd hS),
      Measure.bind_apply hS (measurable_zeroFieldGibbsInterior β Λ).aemeasurable,
      lintegral_map hmS measurable_snd]
    rfl
  let Z : Config d n → ℝ := fun ω =>
    ∫ σ : Λ → Spin n, Real.exp (edgeEnergy β Λ (glue Λ σ ω)) ∂(refMeasure Λ n)
  have hZ_pos : ∀ ω : Config d n, 0 < Z ω := fun ω =>
    integral_exp_pos ((Real.continuous_exp.comp (continuous_edgeEnergy_glue β Λ ω)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  have hcont_E2 := continuous_exp_edgeEnergy_pair (n := n) β Λ
  have hZ_meas : Measurable Z := hcont_E2.stronglyMeasurable.integral_prod_right'.measurable
  let d₁ : ((Config d n × Config d n) × (Λ → Spin n)) → ℝ := fun q =>
    Real.exp (edgeEnergy β Λ (glue Λ q.2 q.1.1)) / Z q.1.1
  let d₂ : ((Config d n × Config d n) × (Λ → Spin n)) → ℝ := fun q =>
    Real.exp (edgeEnergy β Λ (glue Λ q.2 q.1.2)) / Z q.1.2
  let r : ((Config d n × Config d n) × (Λ → Spin n)) → ℝ := fun q => d₁ q / d₂ q
  have hd₁_pos : ∀ q, 0 < d₁ q := fun q => div_pos (Real.exp_pos _) (hZ_pos q.1.1)
  have hd₂_pos : ∀ q, 0 < d₂ q := fun q => div_pos (Real.exp_pos _) (hZ_pos q.1.2)
  have hr_pos : ∀ q, 0 < r q := fun q => div_pos (hd₁_pos q) (hd₂_pos q)
  have hd₁_meas : Measurable d₁ :=
    (hcont_E2.measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).div
      (hZ_meas.comp (measurable_fst.comp measurable_fst))
  have hd₂_meas : Measurable d₂ :=
    (hcont_E2.measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).div
      (hZ_meas.comp (measurable_snd.comp measurable_fst))
  have hr_meas : Measurable r := hd₁_meas.div hd₂_meas
  let μ_base : Measure ((Config d n × Config d n) × (Λ → Spin n)) := π.prod (refMeasure Λ n)
  have hK₁_wd : π ⊗ₘ K₁ = μ_base.withDensity (fun q => ENNReal.ofReal (d₁ q)) := by
    ext S hS
    rw [Measure.compProd_apply hS, withDensity_apply _ hS, ← lintegral_indicator hS,
      lintegral_prod _ (hd₁_meas.ennreal_ofReal.indicator hS).aemeasurable]
    refine lintegral_congr fun p => ?_
    change zeroFieldGibbsInterior β Λ p.1 (Prod.mk p ⁻¹' S) = _
    rw [zeroFieldGibbsInterior, tilted_apply' _ _ (measurable_prodMk_left hS),
      ← lintegral_indicator (measurable_prodMk_left hS)]
    refine lintegral_congr fun σ => ?_
    by_cases hmem : (p, σ) ∈ S <;> simp [Set.indicator, hmem, d₁, Z]
  have hK₂_wd : π ⊗ₘ K₂ = μ_base.withDensity (fun q => ENNReal.ofReal (d₂ q)) := by
    ext S hS
    rw [Measure.compProd_apply hS, withDensity_apply _ hS, ← lintegral_indicator hS,
      lintegral_prod _ (hd₂_meas.ennreal_ofReal.indicator hS).aemeasurable]
    refine lintegral_congr fun p => ?_
    change zeroFieldGibbsInterior β Λ p.2 (Prod.mk p ⁻¹' S) = _
    rw [zeroFieldGibbsInterior, tilted_apply' _ _ (measurable_prodMk_left hS),
      ← lintegral_indicator (measurable_prodMk_left hS)]
    refine lintegral_congr fun σ => ?_
    by_cases hmem : (p, σ) ∈ S <;> simp [Set.indicator, hmem, d₂, Z]
  have hK₁_from_K₂ : (π ⊗ₘ K₂).withDensity (fun q => ENNReal.ofReal (r q)) = π ⊗ₘ K₁ := by
    rw [hK₂_wd, ← withDensity_mul μ_base hd₂_meas.ennreal_ofReal hr_meas.ennreal_ofReal, hK₁_wd]
    refine withDensity_congr_ae (ae_of_all _ fun q => ?_)
    simp only [Pi.mul_apply, ← ENNReal.ofReal_mul (hd₂_pos q).le]
    congr 1
    exact mul_div_cancel₀ (d₁ q) (hd₂_pos q).ne'
  have h_ac : π ⊗ₘ K₁ ≪ π ⊗ₘ K₂ := by
    rw [← hK₁_from_K₂]
    exact withDensity_absolutelyContinuous (π ⊗ₘ K₂) _
  have hkl_comp : klDiv (π ⊗ₘ K₁) (π ⊗ₘ K₂) =
      ∫⁻ p, (∫⁻ σ, ENNReal.ofReal (klFun (r (p, σ))) ∂(K₂ p)) ∂π := by
    rw [klDiv_eq_lintegral_klFun_of_ac h_ac]
    have hcongr : ∫⁻ q, ENNReal.ofReal (klFun (((π ⊗ₘ K₁).rnDeriv (π ⊗ₘ K₂) q).toReal)) ∂(π ⊗ₘ K₂) =
        ∫⁻ q, ENNReal.ofReal (klFun (r q)) ∂(π ⊗ₘ K₂) := by
      refine lintegral_congr_ae ?_
      have hrn := Measure.rnDeriv_withDensity (π ⊗ₘ K₂) hr_meas.ennreal_ofReal
      rw [hK₁_from_K₂] at hrn
      filter_upwards [hrn] with q hq
      rw [hq, ENNReal.toReal_ofReal (hr_pos q).le]
    have hm_kl : Measurable (fun q => ENNReal.ofReal (klFun (r q))) :=
      (measurable_klFun.comp hr_meas).ennreal_ofReal
    rw [hcongr, Measure.lintegral_compProd hm_kl]
  have hslice_le : ∀ p : Config d n × Config d n,
      ∫⁻ σ, ENNReal.ofReal (klFun (r (p, σ))) ∂(K₂ p) ≤
        ENNReal.ofReal (8 * (d : ℝ) * |β| *
          (((exteriorSites Λ).filter (fun y => p.1 y ≠ p.2 y)).card : ℝ)) := by
    intro p
    let m : ℝ := (((exteriorSites Λ).filter (fun y => p.1 y ≠ p.2 y)).card : ℝ)
    let M : ℝ := 4 * (d : ℝ) * |β| * m
    have hM_nn : 0 ≤ M := by positivity
    have hE_diff : ∀ σ : Λ → Spin n,
        |edgeEnergy β Λ (glue Λ σ p.1) - edgeEnergy β Λ (glue Λ σ p.2)| ≤ M :=
      fun σ => abs_edgeEnergy_glue_sub_le β Λ p.1 p.2 σ
    have hZ₂_le : Z p.2 ≤ Real.exp M * Z p.1 := by
      have h1 : ∀ σ : Λ → Spin n,
          Real.exp (edgeEnergy β Λ (glue Λ σ p.2)) ≤
            Real.exp M * Real.exp (edgeEnergy β Λ (glue Λ σ p.1)) := by
        intro σ
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have := (abs_le.mp (hE_diff σ)).1
        linarith
      calc Z p.2
          ≤ ∫ σ : Λ → Spin n, Real.exp M * Real.exp (edgeEnergy β Λ (glue Λ σ p.1))
              ∂(refMeasure Λ n) :=
            integral_mono
              ((Real.continuous_exp.comp (continuous_edgeEnergy_glue β Λ p.2)).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
              (((Real.continuous_exp.comp (continuous_edgeEnergy_glue β Λ p.1)).const_mul _).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
              h1
        _ = Real.exp M * Z p.1 := integral_const_mul _ _
    have hlog_Z : Real.log (Z p.2 / Z p.1) ≤ M := by
      have hdiv_le : Z p.2 / Z p.1 ≤ Real.exp M :=
        (div_le_iff₀ (hZ_pos p.1)).mpr hZ₂_le
      calc Real.log (Z p.2 / Z p.1)
          ≤ Real.log (Real.exp M) :=
            Real.log_le_log (div_pos (hZ_pos p.2) (hZ_pos p.1)) hdiv_le
        _ = M := Real.log_exp M
    have hkl_pt : ∀ σ : Λ → Spin n, klFun (r (p, σ)) ≤ 2 * M * r (p, σ) + 1 - r (p, σ) := by
      intro σ
      have hr_eq : r (p, σ) =
          Real.exp (edgeEnergy β Λ (glue Λ σ p.1) - edgeEnergy β Λ (glue Λ σ p.2)) *
            (Z p.2 / Z p.1) := by
        dsimp [r, d₁, d₂]
        rw [Real.exp_sub]
        field_simp [(hZ_pos p.1).ne', (hZ_pos p.2).ne', (Real.exp_pos _).ne']
      have hlog_r : Real.log (r (p, σ)) ≤ 2 * M := by
        rw [hr_eq, Real.log_mul (Real.exp_pos _).ne' (div_pos (hZ_pos p.2) (hZ_pos p.1)).ne',
          Real.log_exp]
        have := (abs_le.mp (hE_diff σ)).2
        linarith
      have hmul : r (p, σ) * Real.log (r (p, σ)) ≤ r (p, σ) * (2 * M) :=
        mul_le_mul_of_nonneg_left hlog_r (hr_pos (p, σ)).le
      rw [klFun_apply]
      linarith
    have hr_cont : Continuous (fun σ : Λ → Spin n => r (p, σ)) :=
      ((Real.continuous_exp.comp (continuous_edgeEnergy_glue β Λ p.1)).div_const (Z p.1)).div
        ((Real.continuous_exp.comp (continuous_edgeEnergy_glue β Λ p.2)).div_const (Z p.2))
        (fun σ => (hd₂_pos (p, σ)).ne')
    have hr_int : Integrable (fun σ : Λ → Spin n => r (p, σ)) (K₂ p) :=
      hr_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hkl_cont : Continuous (fun σ : Λ → Spin n => klFun (r (p, σ))) :=
      continuous_klFun.comp hr_cont
    have hkl_int : Integrable (fun σ : Λ → Spin n => klFun (r (p, σ))) (K₂ p) :=
      hkl_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hr_int_one : ∫ σ : Λ → Spin n, r (p, σ) ∂(K₂ p) = 1 := by
      change ∫ σ : Λ → Spin n, r (p, σ) ∂(zeroFieldGibbsInterior β Λ p.2) = 1
      unfold zeroFieldGibbsInterior
      rw [integral_tilted]
      have hcancel : ∀ σ : Λ → Spin n,
          (Real.exp (edgeEnergy β Λ (glue Λ σ p.2)) / Z p.2) • r (p, σ) = d₁ (p, σ) := by
        intro σ
        rw [smul_eq_mul]
        exact mul_div_cancel₀ (d₁ (p, σ)) (hd₂_pos (p, σ)).ne'
      refine (integral_congr_ae (ae_of_all _ hcancel)).trans ?_
      dsimp [d₁]
      rw [integral_div]
      exact div_self (hZ_pos p.1).ne'
    have hlint_eq : ∫⁻ σ, ENNReal.ofReal (klFun (r (p, σ))) ∂(K₂ p) =
        ENNReal.ofReal (∫ σ, klFun (r (p, σ)) ∂(K₂ p)) :=
      (ofReal_integral_eq_lintegral_ofReal hkl_int
        (ae_of_all _ fun σ => klFun_nonneg (hr_pos (p, σ)).le)).symm
    rw [hlint_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have hrhs_int : Integrable (fun σ : Λ → Spin n => (2 * M - 1) * r (p, σ) + 1) (K₂ p) :=
      (hr_int.const_mul (2 * M - 1)).add (integrable_const 1)
    have hpt' : ∀ σ : Λ → Spin n, klFun (r (p, σ)) ≤ (2 * M - 1) * r (p, σ) + 1 := fun σ => by
      linarith [hkl_pt σ]
    calc ∫ σ, klFun (r (p, σ)) ∂(K₂ p)
        ≤ ∫ σ, ((2 * M - 1) * r (p, σ) + 1) ∂(K₂ p) := integral_mono hkl_int hrhs_int hpt'
      _ = (2 * M - 1) * (∫ σ, r (p, σ) ∂(K₂ p)) + ∫ _σ, (1 : ℝ) ∂(K₂ p) := by
          rw [integral_add (hr_int.const_mul _) (integrable_const 1), integral_const_mul]
      _ = (2 * M - 1) * 1 + 1 := by
          rw [hr_int_one, integral_const]
          simp
      _ = 8 * (d : ℝ) * |β| * m := by
          dsimp [M]
          ring
  rw [← hsnd₁, ← hsnd₂]
  refine (klDiv_map_le (π ⊗ₘ K₁) (π ⊗ₘ K₂) measurable_snd).trans ?_
  rw [hkl_comp]
  have hint_cnt : Integrable (fun p : Config d n × Config d n =>
      8 * (d : ℝ) * |β| * (((exteriorSites Λ).filter (fun y => p.1 y ≠ p.2 y)).card : ℝ)) π :=
    (integrable_filter_card (exteriorSites Λ) π).const_mul (8 * (d : ℝ) * |β|)
  calc ∫⁻ p, (∫⁻ σ, ENNReal.ofReal (klFun (r (p, σ))) ∂(K₂ p)) ∂π
      ≤ ∫⁻ p, ENNReal.ofReal (8 * (d : ℝ) * |β| *
          (((exteriorSites Λ).filter (fun y => p.1 y ≠ p.2 y)).card : ℝ)) ∂π :=
        lintegral_mono hslice_le
    _ = ENNReal.ofReal (∫ p, (8 * (d : ℝ) * |β| *
          (((exteriorSites Λ).filter (fun y => p.1 y ≠ p.2 y)).card : ℝ)) ∂π) :=
        (ofReal_integral_eq_lintegral_ofReal hint_cnt
          (ae_of_all _ fun _ => by positivity)).symm
    _ = ENNReal.ofReal (8 * (d : ℝ) * |β| *
          ∫ p, (((exteriorSites Λ).filter (fun y => p.1 y ≠ p.2 y)).card : ℝ) ∂π) := by
        rw [integral_const_mul]

/-- Patch total variation on `P ⊆ D` is bounded by the sum of single-site spin disagreement
probabilities under any coupling on `D`. -/
private lemma patchTV_le_sum_disagree {d n : ℕ} {P D : Finset (Site d)} (hPD : P ⊆ D)
    {η μ : Measure (Config d n)}
    (cpl : Measure ((D → Spin n) × (D → Spin n))) [IsProbabilityMeasure cpl]
    (hcpl_fst : cpl.map Prod.fst = η.map D.restrict)
    (hcpl_snd : cpl.map Prod.snd = μ.map D.restrict) :
    patchTV P η μ ≤
      ∑ i ∈ Finset.univ.filter (fun i : D => i.1 ∈ P), cpl.real {q | q.1 i ≠ q.2 i} := by
  unfold patchTV
  have hne : {r : ℝ | ∃ B : Set (P → Spin n), MeasurableSet B ∧
      r = |(η.map P.restrict).real B - (μ.map P.restrict).real B|}.Nonempty :=
    ⟨_, ∅, .empty, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨B, hB, rfl⟩
  let projP : (D → Spin n) → (P → Spin n) := fun σ y => σ ⟨y.1, hPD y.2⟩
  have hprojP_meas : Measurable projP :=
    measurable_pi_iff.mpr fun y => measurable_pi_apply (⟨y.1, hPD y.2⟩ : D)
  have hD_meas : Measurable (D.restrict : Config d n → (D → Spin n)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply i.1
  have hcomp : projP ∘ (D.restrict : Config d n → (D → Spin n)) = P.restrict := rfl
  let E₁ : Set ((D → Spin n) × (D → Spin n)) := {q | projP q.1 ∈ B}
  let E₂ : Set ((D → Spin n) × (D → Spin n)) := {q | projP q.2 ∈ B}
  have hE₁_eq : (η.map P.restrict) B = cpl E₁ := by
    rw [← hcomp, ← Measure.map_map hprojP_meas hD_meas, ← hcpl_fst,
      Measure.map_apply hprojP_meas hB,
      Measure.map_apply measurable_fst (hprojP_meas hB)]
    rfl
  have hE₂_eq : (μ.map P.restrict) B = cpl E₂ := by
    rw [← hcomp, ← Measure.map_map hprojP_meas hD_meas, ← hcpl_snd,
      Measure.map_apply hprojP_meas hB,
      Measure.map_apply measurable_snd (hprojP_meas hB)]
    rfl
  let I_P : Finset D := Finset.univ.filter (fun i : D => i.1 ∈ P)
  let Diff : D → Set ((D → Spin n) × (D → Spin n)) := fun i => {q | q.1 i ≠ q.2 i}
  have hsub₁₂ : E₁ ⊆ E₂ ∪ ⋃ i ∈ I_P, Diff i := by
    intro q hq
    by_cases hdiff : ∃ i ∈ I_P, q ∈ Diff i
    · rcases hdiff with ⟨i, hi, hqi⟩
      exact Or.inr (mem_iUnion₂.mpr ⟨i, hi, hqi⟩)
    push Not at hdiff
    have heq : projP q.1 = projP q.2 := by
      funext y
      let i : D := ⟨y.1, hPD y.2⟩
      have hi : i ∈ I_P := Finset.mem_filter.mpr ⟨Finset.mem_univ i, y.2⟩
      exact not_not.mp (hdiff i hi)
    exact Or.inl (by dsimp [E₁, E₂] at hq ⊢; rwa [← heq])
  have hsub₂₁ : E₂ ⊆ E₁ ∪ ⋃ i ∈ I_P, Diff i := by
    intro q hq
    by_cases hdiff : ∃ i ∈ I_P, q ∈ Diff i
    · rcases hdiff with ⟨i, hi, hqi⟩
      exact Or.inr (mem_iUnion₂.mpr ⟨i, hi, hqi⟩)
    push Not at hdiff
    have heq : projP q.1 = projP q.2 := by
      funext y
      let i : D := ⟨y.1, hPD y.2⟩
      have hi : i ∈ I_P := Finset.mem_filter.mpr ⟨Finset.mem_univ i, y.2⟩
      exact not_not.mp (hdiff i hi)
    exact Or.inl (by dsimp [E₁, E₂] at hq ⊢; rwa [heq])
  have hle₁ : cpl.real E₁ ≤ cpl.real E₂ + ∑ i ∈ I_P, cpl.real (Diff i) := by
    have henn : cpl E₁ ≤ cpl E₂ + ∑ i ∈ I_P, cpl (Diff i) :=
      (measure_mono hsub₁₂).trans ((measure_union_le _ _).trans
        (add_le_add le_rfl (measure_biUnion_finset_le I_P Diff)))
    have hnt : cpl E₂ + ∑ i ∈ I_P, cpl (Diff i) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,
        ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _⟩
    calc (cpl E₁).toReal ≤ (cpl E₂ + ∑ i ∈ I_P, cpl (Diff i)).toReal :=
          ENNReal.toReal_mono hnt henn
      _ = (cpl E₂).toReal + ∑ i ∈ I_P, (cpl (Diff i)).toReal := by
          rw [ENNReal.toReal_add (measure_ne_top _ _)
            (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _),
            ENNReal.toReal_sum fun _ _ => measure_ne_top _ _]
      _ = cpl.real E₂ + ∑ i ∈ I_P, cpl.real (Diff i) := rfl
  have hle₂ : cpl.real E₂ ≤ cpl.real E₁ + ∑ i ∈ I_P, cpl.real (Diff i) := by
    have henn : cpl E₂ ≤ cpl E₁ + ∑ i ∈ I_P, cpl (Diff i) :=
      (measure_mono hsub₂₁).trans ((measure_union_le _ _).trans
        (add_le_add le_rfl (measure_biUnion_finset_le I_P Diff)))
    have hnt : cpl E₁ + ∑ i ∈ I_P, cpl (Diff i) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,
        ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _⟩
    calc (cpl E₂).toReal ≤ (cpl E₁ + ∑ i ∈ I_P, cpl (Diff i)).toReal :=
          ENNReal.toReal_mono hnt henn
      _ = (cpl E₁).toReal + ∑ i ∈ I_P, (cpl (Diff i)).toReal := by
          rw [ENNReal.toReal_add (measure_ne_top _ _)
            (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _),
            ENNReal.toReal_sum fun _ _ => measure_ne_top _ _]
      _ = cpl.real E₁ + ∑ i ∈ I_P, cpl.real (Diff i) := rfl
  rw [measureReal_def, measureReal_def, hE₁_eq, hE₂_eq, ← measureReal_def, ← measureReal_def]
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- **Theorem 11.1, Part 1 (`thm:surface`, from exact finitary coding)**:
Uniformly over all finite-volume Gibbs kernel mixtures `η` on `box (4 * R)` and all subsets
`A ⊆ box R` of surface size `|A| ≥ a R^{d-1}`, the `A`-averaged `B_k(x)`-patch total variation
distance between `η` and `μ` vanishes as `R → ∞`. -/
theorem surface_of_coding
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (u : Spin n)
    (β : ℝ) (hβ : 0 < β) (hc : β ≤ betaC d n u)
    (μ : Measure (Config d n)) (hg : IsZeroFieldGibbsState β μ) (hs : IsStationary μ)
    (hcode : FinitaryCoding μ) :
    SurfaceLimit β μ := by
  let _ := hc
  let _ := hs
  have : NeZero n := ⟨by omega⟩
  have : IsProbabilityMeasure μ := hg.1
  obtain ⟨τ, hτ_nn, hτ_lim, hcouple⟩ := exists_coding_tail hcode
  intro k a ha ε hε
  let V_k : ℝ := ((2 * k + 1) ^ d : ℝ)
  have hVk_pos : 0 < V_k := by positivity
  -- Step A: Choose outer coding radius `r₂` so `V_k^2 * τ r₂ < ε / 2`
  have hε_r2_pos : 0 < ε / (2 * V_k ^ 2) := by positivity
  have hev_r2 : ∀ᶠ r : ℕ in atTop, τ r < ε / (2 * V_k ^ 2) :=
    (tendsto_order.mp hτ_lim).2 _ hε_r2_pos
  obtain ⟨r₂, hr₂⟩ := hev_r2.exists
  have hterm_r2 : V_k ^ 2 * τ r₂ < ε / 2 := by
    have := (lt_div_iff₀ (by positivity : 0 < 2 * V_k ^ 2)).mp hr₂
    linarith
  -- Step B: Choose target intermediate KL coefficient `δ₂ > 0` on `box (2 * R)`
  let W₂ : ℝ := V_k * ((2 * r₂ + 1) ^ d : ℝ)
  have hW₂_pos : 0 < W₂ := by positivity
  let δ₂ : ℝ := (2 * a / V_k) * (ε / (2 * W₂)) ^ 2
  have hδ₂_pos : 0 < δ₂ := by positivity
  have hterm_δ2 : W₂ * Real.sqrt (V_k * δ₂ / (2 * a)) = ε / 2 := by
    have harg : V_k * δ₂ / (2 * a) = (ε / (2 * W₂)) ^ 2 := by
      dsimp [δ₂]
      field_simp [hVk_pos.ne', ha.ne']
    rw [harg, Real.sqrt_sq (by positivity : 0 ≤ ε / (2 * W₂))]
    field_simp [hW₂_pos.ne']
  -- Step C: Choose inner coding radius `r₁` for the `box (4 * R)` -> `box (2 * R)` step
  let C₁ : ℝ := 16 * (d : ℝ) ^ 2 * β * (11 : ℝ) ^ (d - 1)
  have hC₁_pos : 0 < C₁ := by
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    positivity
  let K_tail₁ : ℝ := 4 * (d : ℝ) * β * (9 : ℝ) ^ d
  have hK_tail₁_pos : 0 < K_tail₁ := by
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    positivity
  have hev_r1 : ∀ᶠ r : ℕ in atTop, τ r < (δ₂ / 2) / K_tail₁ :=
    (tendsto_order.mp hτ_lim).2 _ (div_pos (half_pos hδ₂_pos) hK_tail₁_pos)
  obtain ⟨r₁, hr₁⟩ := hev_r1.exists
  have hterm_r1 : K_tail₁ * τ r₁ ≤ δ₂ / 2 := by
    rw [mul_comm]
    exact ((lt_div_iff₀ hK_tail₁_pos).mp hr₁).le
  -- Step D: Choose scale threshold `R₀` uniformly over all mixtures `η` and sets `A`
  let K_sqrt₁ : ℝ :=
    4 * (d : ℝ) * β * ((2 * r₁ + 1) ^ d : ℝ) * Real.sqrt ((9 : ℝ) ^ d * C₁ / 2)
  have hK_sqrt₁_pos : 0 < K_sqrt₁ := by
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hsub_pos : 0 < (9 : ℝ) ^ d * C₁ / 2 := by positivity
    have hsq_pos : 0 < Real.sqrt ((9 : ℝ) ^ d * C₁ / 2) := Real.sqrt_pos.mpr hsub_pos
    positivity
  obtain ⟨R_sq, hR_sq⟩ := exists_nat_gt ((K_sqrt₁ / (δ₂ / 2)) ^ 2)
  let R₀ : ℕ := max (max 1 k) R_sq
  filter_upwards [eventually_ge_atTop R₀] with R hR η hη A hA_sub hA_card
  have hR₁ : 1 ≤ R := le_trans (le_trans (le_max_left 1 k) (le_max_left _ _)) hR
  have hkR : k ≤ R := le_trans (le_trans (le_max_right 1 k) (le_max_left _ _)) hR
  have hR_gt_sq : (K_sqrt₁ / (δ₂ / 2)) ^ 2 < (R : ℝ) :=
    lt_of_lt_of_le hR_sq (by exact_mod_cast le_trans (le_max_right _ _) hR)
  have hR_pos_real : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hR_pow_pos : (0 : ℝ) < (R : ℝ) ^ (d - 1) := pow_pos hR_pos_real (d - 1)
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := lt_of_lt_of_le (mul_pos ha hR_pow_pos) hA_card
  have : IsProbabilityMeasure η := isProb_of_isKernelMixture hη
  have habs_β : |β| = β := abs_of_pos hβ
  -- =========================================================================
  -- Step 1: Initial surface-order KL bound on `box (4 * R)` (`H₁ = C₁ R^{d-1}`)
  -- =========================================================================
  have hkl_4R : klDiv (η.map (box (4 * R)).restrict) (μ.map (box (4 * R)).restrict) ≤
      ENNReal.ofReal (C₁ * (R : ℝ) ^ (d - 1)) := by
    rcases hη with ⟨ρ₀, hρ₀_prob, hη_eq⟩
    have : IsProbabilityMeasure ρ₀ := hρ₀_prob
    let π₀ : Measure (Config d n × Config d n) := ρ₀.prod μ
    have hπ₀_fst : π₀.map Prod.fst = ρ₀ := by simp [π₀]
    have hπ₀_snd : π₀.map Prod.snd = μ := by simp [π₀]
    have hη_4R : η.map (box (4 * R)).restrict =
        (π₀.map Prod.fst).bind (zeroFieldGibbsInterior β (box (4 * R))) := by
      rw [hπ₀_fst, hη_eq, map_restrict_bind_zeroFieldGibbsKernel]
    have hμ_4R : μ.map (box (4 * R)).restrict =
        (π₀.map Prod.snd).bind (zeroFieldGibbsInterior β (box (4 * R))) := by
      rw [hπ₀_snd, ← map_restrict_bind_zeroFieldGibbsKernel,
        zeroFieldGibbsState_bind_eq' β (box (4 * R)) hg]
    rw [hη_4R, hμ_4R]
    refine (klDiv_bind_zeroFieldGibbsInterior_le β (box (4 * R)) π₀).trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    rw [habs_β, integral_filter_card_eq_sum]
    have hsum_le_card : ∑ y ∈ exteriorSites (box (d := d) (4 * R)),
        π₀.real {q | q.1 y ≠ q.2 y} ≤ ((exteriorSites (box (d := d) (4 * R))).card : ℝ) := by
      calc ∑ y ∈ exteriorSites (box (d := d) (4 * R)), π₀.real {q | q.1 y ≠ q.2 y}
          ≤ ∑ _y ∈ exteriorSites (box (d := d) (4 * R)), (1 : ℝ) :=
            Finset.sum_le_sum fun y _ => by
              rw [measureReal_def]
              exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
        _ = ((exteriorSites (box (d := d) (4 * R))).card : ℝ) := by simp
    have hcard_ext : ((exteriorSites (box (d := d) (4 * R))).card : ℝ) ≤
        2 * (d : ℝ) * (11 : ℝ) ^ (d - 1) * (R : ℝ) ^ (d - 1) := by
      have h1 : (exteriorSites (box (d := d) (4 * R))).card ≤
          2 * d * (2 * (4 * R) + 1) ^ (d - 1) := card_exteriorSites_box_le d (4 * R)
      have h2 : 2 * (4 * R) + 1 ≤ 11 * R := by omega
      have h3 : (2 * (4 * R) + 1) ^ (d - 1) ≤ (11 * R) ^ (d - 1) :=
        Nat.pow_le_pow_left h2 (d - 1)
      calc ((exteriorSites (box (d := d) (4 * R))).card : ℝ)
          ≤ ((2 * d * (11 * R) ^ (d - 1) : ℕ) : ℝ) := by
            exact_mod_cast h1.trans (Nat.mul_le_mul_left (2 * d) h3)
        _ = 2 * (d : ℝ) * (11 : ℝ) ^ (d - 1) * (R : ℝ) ^ (d - 1) := by
            push_cast
            rw [mul_pow]
            ring
    have hcoeff_nn : 0 ≤ 8 * (d : ℝ) * β := by positivity
    calc 8 * (d : ℝ) * β * ∑ y ∈ exteriorSites (box (d := d) (4 * R)),
            π₀.real {q | q.1 y ≠ q.2 y}
        ≤ 8 * (d : ℝ) * β * ((exteriorSites (box (d := d) (4 * R))).card : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_le_card hcoeff_nn
      _ ≤ 8 * (d : ℝ) * β * (2 * (d : ℝ) * (11 : ℝ) ^ (d - 1) * (R : ℝ) ^ (d - 1)) :=
          mul_le_mul_of_nonneg_left hcard_ext hcoeff_nn
      _ = C₁ * (R : ℝ) ^ (d - 1) := by dsimp [C₁]; ring
  -- =========================================================================
  -- Step 2: Coupling on `box (4 * R)`, pigeonhole layer `j ∈ [2R, 4R)`,
  --         and improved KL bound `H₂ = δ₂ R^{d-1}` on `box (2 * R)`
  -- =========================================================================
  have hH₁_nn : 0 ≤ C₁ * (R : ℝ) ^ (d - 1) := by positivity
  have hres_4R : Measurable ((box (d := d) (4 * R)).restrict : Config d n → _) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply i.1
  obtain ⟨cpl₁, hcpl₁_prob, hcpl₁_fst, hcpl₁_snd, hcpl₁_sum⟩ :=
    hcouple (box (4 * R)) (η.map (box (4 * R)).restrict) (isProb_map η hres_4R)
      (C₁ * (R : ℝ) ^ (d - 1)) hH₁_nn hkl_4R r₁
  have : IsProbabilityMeasure cpl₁ := hcpl₁_prob
  let e₁ : box (d := d) (4 * R) → ℝ := fun i => cpl₁.real {q | q.1 i ≠ q.2 i}
  have he₁_nn : ∀ i, 0 ≤ e₁ i := fun _ => ENNReal.toReal_nonneg
  let layerSub : ℕ → Finset (box (d := d) (4 * R)) := fun j =>
    Finset.univ.filter (fun i : box (d := d) (4 * R) => i.1 ∈ box (j + 1) \ box j)
  let layerSum : ℕ → ℝ := fun j => ∑ i ∈ layerSub j, e₁ i
  have hsum_layers : ∑ j ∈ Finset.Ico (2 * R) (4 * R), layerSum j ≤
      ∑ i : box (d := d) (4 * R), e₁ i := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.Ico (2 * R) (4 * R)) : Set ℕ) layerSub := by
      intro j₁ _ j₂ _ hjne
      change Disjoint (layerSub j₁) (layerSub j₂)
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      have h1 : i.1 ∈ box (j₁ + 1) \ box j₁ := (Finset.mem_filter.mp hi₁).2
      have h2 : i.1 ∈ box (j₂ + 1) \ box j₂ := (Finset.mem_filter.mp hi₂).2
      exact Finset.disjoint_left.mp (layers_disjoint hjne) h1 h2
    rw [← Finset.sum_biUnion hdisj]
    exact Finset.sum_le_univ_sum_of_nonneg he₁_nn
  have hIco_ne : (Finset.Ico (2 * R) (4 * R)).Nonempty := by
    rw [Finset.nonempty_Ico]; omega
  obtain ⟨j, hj_mem, hj_le⟩ : ∃ j ∈ Finset.Ico (2 * R) (4 * R),
      layerSum j ≤ (∑ i : box (d := d) (4 * R), e₁ i) / (2 * (R : ℝ)) := by
    by_contra h_all
    push Not at h_all
    have hlt : ∑ _j ∈ Finset.Ico (2 * R) (4 * R),
        ((∑ i : box (d := d) (4 * R), e₁ i) / (2 * (R : ℝ))) <
        ∑ j ∈ Finset.Ico (2 * R) (4 * R), layerSum j :=
      Finset.sum_lt_sum_of_nonempty hIco_ne h_all
    rw [Finset.sum_const, Nat.card_Ico, show 4 * R - 2 * R = 2 * R by omega,
      nsmul_eq_mul, Nat.cast_mul, Nat.cast_two,
      mul_div_cancel₀ _ (by positivity : (2 * (R : ℝ)) ≠ 0)] at hlt
    linarith
  have hj_ge : 2 * R ≤ j := (Finset.mem_Ico.mp hj_mem).1
  have hj_lt : j < 4 * R := (Finset.mem_Ico.mp hj_mem).2
  -- Lift `cpl₁` to `Config d n × Config d n` and apply Gibbs mixture KL bound on `box j`
  let ω₀ : Config d n := fun _ => u
  let liftCfg : (box (d := d) (4 * R) → Spin n) → Config d n :=
    fun σ => glue (box (4 * R)) σ ω₀
  have hlift_meas : Measurable liftCfg := (continuous_glue (box (4 * R)) ω₀).measurable
  let π₁ : Measure (Config d n × Config d n) := cpl₁.map (Prod.map liftCfg liftCfg)
  have hpair_lift_meas : Measurable (Prod.map liftCfg liftCfg) := hlift_meas.prodMap hlift_meas
  have : IsProbabilityMeasure π₁ := isProb_map cpl₁ hpair_lift_meas
  have hext_j_sub_4R : exteriorSites (box (d := d) j) ⊆ box (4 * R) := by
    intro y hy
    have hy_layer : y ∈ box (j + 1) \ box j := exteriorSites_box_subset_sdiff j hy
    exact box_mono' (by omega : j + 1 ≤ 4 * R) (Finset.mem_sdiff.mp hy_layer).1
  have hπ₁_fst_bind : (π₁.map Prod.fst).bind (zeroFieldGibbsInterior β (box j)) =
      η.map (box j).restrict := by
    have hmap1 : π₁.map Prod.fst = η.map (liftCfg ∘ (box (4 * R)).restrict) := by
      dsimp [π₁]
      rw [Measure.map_map measurable_fst hpair_lift_meas]
      have hcomp1 : Prod.fst ∘ Prod.map liftCfg liftCfg = liftCfg ∘ Prod.fst := rfl
      rw [hcomp1, ← Measure.map_map hlift_meas measurable_fst, hcpl₁_fst,
        Measure.map_map hlift_meas hres_4R]
    rw [hmap1, Measure.bind_map (hlift_meas.comp hres_4R).aemeasurable
      (measurable_zeroFieldGibbsInterior β (box j)).aemeasurable]
    have hcongr_ext : (fun ω : Config d n =>
        zeroFieldGibbsInterior β (box j) ((liftCfg ∘ (box (4 * R)).restrict) ω)) =
          zeroFieldGibbsInterior β (box j) := by
      funext ω
      refine zeroFieldGibbsInterior_congr_exterior β (box j) fun y hy => ?_
      have hy4R : y ∈ box (4 * R) := hext_j_sub_4R hy
      simp [liftCfg, glue, hy4R]
    rw [hcongr_ext, ← map_restrict_bind_zeroFieldGibbsKernel,
      isKernelMixture_bind_eq (box_mono' (Nat.le_of_lt hj_lt)) hη]
  have hπ₁_snd_bind : (π₁.map Prod.snd).bind (zeroFieldGibbsInterior β (box j)) =
      μ.map (box j).restrict := by
    have hmap2 : π₁.map Prod.snd = μ.map (liftCfg ∘ (box (4 * R)).restrict) := by
      dsimp [π₁]
      rw [Measure.map_map measurable_snd hpair_lift_meas]
      have hcomp2 : Prod.snd ∘ Prod.map liftCfg liftCfg = liftCfg ∘ Prod.snd := rfl
      rw [hcomp2, ← Measure.map_map hlift_meas measurable_snd, hcpl₁_snd,
        Measure.map_map hlift_meas hres_4R]
    rw [hmap2, Measure.bind_map (hlift_meas.comp hres_4R).aemeasurable
      (measurable_zeroFieldGibbsInterior β (box j)).aemeasurable]
    have hcongr_ext : (fun ω : Config d n =>
        zeroFieldGibbsInterior β (box j) ((liftCfg ∘ (box (4 * R)).restrict) ω)) =
          zeroFieldGibbsInterior β (box j) := by
      funext ω
      refine zeroFieldGibbsInterior_congr_exterior β (box j) fun y hy => ?_
      have hy4R : y ∈ box (4 * R) := hext_j_sub_4R hy
      simp [liftCfg, glue, hy4R]
    rw [hcongr_ext, ← map_restrict_bind_zeroFieldGibbsKernel,
      zeroFieldGibbsState_bind_eq' β (box j) hg]
  have hint_π₁_le : ∫ p, (((exteriorSites (box j)).filter (fun y => p.1 y ≠ p.2 y)).card : ℝ) ∂π₁ ≤
      layerSum j := by
    rw [integral_filter_card_eq_sum]
    rw [← Finset.sum_attach (exteriorSites (box (d := d) j))]
    let emb : {y // y ∈ exteriorSites (box (d := d) j)} → box (d := d) (4 * R) :=
      fun y => ⟨y.1, hext_j_sub_4R y.2⟩
    have hemb_inj : Function.Injective emb := fun _ _ h =>
      Subtype.ext (congrArg (·.1) h)
    have hemb_mem : ∀ y : {y // y ∈ exteriorSites (box (d := d) j)}, emb y ∈ layerSub j := by
      intro y
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, exteriorSites_box_subset_sdiff j y.2⟩
    have hval_eq : ∀ y : {y // y ∈ exteriorSites (box (d := d) j)},
        π₁.real {q | q.1 y.1 ≠ q.2 y.1} = e₁ (emb y) := by
      intro y
      have hpre : (Prod.map liftCfg liftCfg) ⁻¹' {q : Config d n × Config d n | q.1 y.1 ≠ q.2 y.1} =
          {q : (box (4 * R) → Spin n) × (box (4 * R) → Spin n) | q.1 (emb y) ≠ q.2 (emb y)} := by
        ext ⟨σ₁, σ₂⟩
        have hy4R : y.1 ∈ box (4 * R) := hext_j_sub_4R y.2
        simp [Prod.map, liftCfg, glue, hy4R, emb]
      rw [measureReal_def, Measure.map_apply hpair_lift_meas (measurableSet_pair_site_ne y.1),
        hpre]
      rfl
    rw [Finset.sum_congr rfl fun y _ => hval_eq y,
      ← Finset.sum_image (f := e₁) (g := emb) (fun y₁ _ y₂ _ h => hemb_inj h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi => by rcases Finset.mem_image.mp hi with ⟨y, _, rfl⟩; exact hemb_mem y)
      (fun i _ _ => he₁_nn i)
  have hcard_4R_le : ((box (d := d) (4 * R)).card : ℝ) ≤
      (9 : ℝ) ^ d * (R : ℝ) * (R : ℝ) ^ (d - 1) := by
    have h1 : (box (d := d) (4 * R)).card = (2 * (4 * R) + 1) ^ d := card_box_eq d (4 * R)
    have h2 : 2 * (4 * R) + 1 ≤ 9 * R := by omega
    have h3 : (2 * (4 * R) + 1) ^ d ≤ (9 * R) ^ d := Nat.pow_le_pow_left h2 d
    have hd_split : d = (d - 1) + 1 := by omega
    calc ((box (d := d) (4 * R)).card : ℝ)
        ≤ (((9 * R) ^ d : ℕ) : ℝ) := by exact_mod_cast (h1 ▸ h3)
      _ = (9 : ℝ) ^ d * (R : ℝ) ^ d := by push_cast; rw [mul_pow]
      _ = (9 : ℝ) ^ d * (R : ℝ) * (R : ℝ) ^ (d - 1) := by
          have hR_split : (R : ℝ) ^ d = (R : ℝ) ^ (d - 1) * (R : ℝ) := by
            conv_lhs => rw [hd_split, pow_succ]
          rw [hR_split]
          ring
  have hkl_2R : klDiv (η.map (box (2 * R)).restrict) (μ.map (box (2 * R)).restrict) ≤
      ENNReal.ofReal (δ₂ * (R : ℝ) ^ (d - 1)) := by
    let sub2R : (box (d := d) j → Spin n) → (box (d := d) (2 * R) → Spin n) :=
      fun σ x => σ ⟨x.1, box_mono' hj_ge x.2⟩
    have hsub2R_meas : Measurable sub2R :=
      measurable_pi_iff.mpr fun x => measurable_pi_apply (⟨x.1, box_mono' hj_ge x.2⟩ : box j)
    have hres_j : Measurable ((box (d := d) j).restrict : Config d n → _) :=
      measurable_pi_iff.mpr fun x => measurable_pi_apply x.1
    have hcomp_2R : sub2R ∘ ((box (d := d) j).restrict : Config d n → _) =
        (box (2 * R)).restrict := rfl
    have hη_sub : (η.map (box j).restrict).map sub2R = η.map (box (2 * R)).restrict := by
      rw [Measure.map_map hsub2R_meas hres_j, hcomp_2R]
    have hμ_sub : (μ.map (box j).restrict).map sub2R = μ.map (box (2 * R)).restrict := by
      rw [Measure.map_map hsub2R_meas hres_j, hcomp_2R]
    rw [← hη_sub, ← hμ_sub]
    refine (klDiv_map_le _ _ hsub2R_meas).trans ?_
    rw [← hπ₁_fst_bind, ← hπ₁_snd_bind]
    refine (klDiv_bind_zeroFieldGibbsInterior_le β (box j) π₁).trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    rw [habs_β]
    -- Bound `8 * d * β * layerSum j ≤ δ₂ * R^(d-1)`
    have hsqrt_le : Real.sqrt (((box (d := d) (4 * R)).card : ℝ) * (C₁ * (R : ℝ) ^ (d - 1)) / 2) ≤
        (R : ℝ) ^ (d - 1) * Real.sqrt ((9 : ℝ) ^ d * C₁ / 2) * Real.sqrt (R : ℝ) := by
      have hin : ((box (d := d) (4 * R)).card : ℝ) * (C₁ * (R : ℝ) ^ (d - 1)) / 2 ≤
          ((R : ℝ) ^ (d - 1)) ^ 2 * ((9 : ℝ) ^ d * C₁ / 2) * (R : ℝ) := by
        calc ((box (d := d) (4 * R)).card : ℝ) * (C₁ * (R : ℝ) ^ (d - 1)) / 2
            ≤ ((9 : ℝ) ^ d * (R : ℝ) * (R : ℝ) ^ (d - 1)) * (C₁ * (R : ℝ) ^ (d - 1)) / 2 := by
              gcongr
          _ = ((R : ℝ) ^ (d - 1)) ^ 2 * ((9 : ℝ) ^ d * C₁ / 2) * (R : ℝ) := by ring
      calc Real.sqrt (((box (d := d) (4 * R)).card : ℝ) * (C₁ * (R : ℝ) ^ (d - 1)) / 2)
          ≤ Real.sqrt (((R : ℝ) ^ (d - 1)) ^ 2 * ((9 : ℝ) ^ d * C₁ / 2) * (R : ℝ)) :=
            Real.sqrt_le_sqrt hin
        _ = Real.sqrt (((R : ℝ) ^ (d - 1)) ^ 2 * ((9 : ℝ) ^ d * C₁ / 2)) * Real.sqrt (R : ℝ) :=
            Real.sqrt_mul (by positivity) (R : ℝ)
        _ = (R : ℝ) ^ (d - 1) * Real.sqrt ((9 : ℝ) ^ d * C₁ / 2) * Real.sqrt (R : ℝ) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hR_pow_pos.le]
    have hsum_e₁_le : ∑ i : box (d := d) (4 * R), e₁ i ≤
        (9 : ℝ) ^ d * (R : ℝ) * (R : ℝ) ^ (d - 1) * τ r₁ +
          ((2 * r₁ + 1) ^ d : ℝ) * (R : ℝ) ^ (d - 1) *
            Real.sqrt ((9 : ℝ) ^ d * C₁ / 2) * Real.sqrt (R : ℝ) := by
      have h1 : ((box (d := d) (4 * R)).card : ℝ) * τ r₁ ≤
          (9 : ℝ) ^ d * (R : ℝ) * (R : ℝ) ^ (d - 1) * τ r₁ :=
        mul_le_mul_of_nonneg_right hcard_4R_le (hτ_nn r₁)
      have h2 : ((2 * r₁ + 1) ^ d : ℝ) *
          Real.sqrt (((box (d := d) (4 * R)).card : ℝ) * (C₁ * (R : ℝ) ^ (d - 1)) / 2) ≤
          ((2 * r₁ + 1) ^ d : ℝ) *
            ((R : ℝ) ^ (d - 1) * Real.sqrt ((9 : ℝ) ^ d * C₁ / 2) * Real.sqrt (R : ℝ)) :=
        mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      calc ∑ i : box (d := d) (4 * R), e₁ i
          ≤ ((box (d := d) (4 * R)).card : ℝ) * τ r₁ +
              ((2 * r₁ + 1) ^ d : ℝ) *
                Real.sqrt (((box (d := d) (4 * R)).card : ℝ) * (C₁ * (R : ℝ) ^ (d - 1)) / 2) :=
            hcpl₁_sum
        _ ≤ (9 : ℝ) ^ d * (R : ℝ) * (R : ℝ) ^ (d - 1) * τ r₁ +
              ((2 * r₁ + 1) ^ d : ℝ) * (R : ℝ) ^ (d - 1) *
                Real.sqrt ((9 : ℝ) ^ d * C₁ / 2) * Real.sqrt (R : ℝ) := by linarith
    have hsqrt_R_term : K_sqrt₁ / Real.sqrt (R : ℝ) ≤ δ₂ / 2 := by
      have hsqrt_R_gt : K_sqrt₁ / (δ₂ / 2) < Real.sqrt (R : ℝ) := by
        rw [← Real.sqrt_sq (div_nonneg hK_sqrt₁_pos.le (half_pos hδ₂_pos).le)]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hR_gt_sq
      have hsqrt_R_pos : 0 < Real.sqrt (R : ℝ) := Real.sqrt_pos.mpr hR_pos_real
      rw [div_le_iff₀ hsqrt_R_pos, mul_comm]
      exact ((div_lt_iff₀ (half_pos hδ₂_pos)).mp hsqrt_R_gt).le
    have h8_layer : 8 * (d : ℝ) * β * layerSum j ≤
        (K_tail₁ * τ r₁ + K_sqrt₁ / Real.sqrt (R : ℝ)) * (R : ℝ) ^ (d - 1) := by
      have hlayer_bound := hj_le.trans (div_le_div_of_nonneg_right hsum_e₁_le (by positivity))
      have hcoeff_nn : 0 ≤ 8 * (d : ℝ) * β := by positivity
      calc 8 * (d : ℝ) * β * layerSum j
          ≤ 8 * (d : ℝ) * β *
              (((9 : ℝ) ^ d * (R : ℝ) * (R : ℝ) ^ (d - 1) * τ r₁ +
                ((2 * r₁ + 1) ^ d : ℝ) * (R : ℝ) ^ (d - 1) *
                  Real.sqrt ((9 : ℝ) ^ d * C₁ / 2) * Real.sqrt (R : ℝ)) / (2 * (R : ℝ))) :=
            mul_le_mul_of_nonneg_left hlayer_bound hcoeff_nn
        _ = (K_tail₁ * τ r₁ + K_sqrt₁ * (Real.sqrt (R : ℝ) / (R : ℝ))) * (R : ℝ) ^ (d - 1) := by
            dsimp [K_tail₁, K_sqrt₁]
            field_simp [hR_pos_real.ne']
            ring
        _ = (K_tail₁ * τ r₁ + K_sqrt₁ / Real.sqrt (R : ℝ)) * (R : ℝ) ^ (d - 1) := by
            have hsqrt_R_pos : 0 < Real.sqrt (R : ℝ) := Real.sqrt_pos.mpr hR_pos_real
            have hsq : Real.sqrt (R : ℝ) * Real.sqrt (R : ℝ) = (R : ℝ) :=
              Real.mul_self_sqrt hR_pos_real.le
            have hratio : Real.sqrt (R : ℝ) / (R : ℝ) = 1 / Real.sqrt (R : ℝ) := by
              rw [div_eq_div_iff hR_pos_real.ne' hsqrt_R_pos.ne', one_mul, hsq]
            rw [hratio, mul_one_div]
    calc 8 * (d : ℝ) * β *
            ∫ p, (((exteriorSites (box j)).filter (fun y => p.1 y ≠ p.2 y)).card : ℝ) ∂π₁
        ≤ 8 * (d : ℝ) * β * layerSum j :=
          mul_le_mul_of_nonneg_left hint_π₁_le (by positivity)
      _ ≤ (K_tail₁ * τ r₁ + K_sqrt₁ / Real.sqrt (R : ℝ)) * (R : ℝ) ^ (d - 1) := h8_layer
      _ ≤ (δ₂ / 2 + δ₂ / 2) * (R : ℝ) ^ (d - 1) :=
          mul_le_mul_of_nonneg_right (add_le_add hterm_r1 hsqrt_R_term) hR_pow_pos.le
      _ = δ₂ * (R : ℝ) ^ (d - 1) := by ring
  -- =========================================================================
  -- Step 3: Restrict to `D = ⋃_{x ∈ A} B_k(x) ⊆ box (2 * R)`, couple on `D`
  --         at radius `r₂`, and average `patchTV (shiftedBox x k) η μ` over `A`
  -- =========================================================================
  let D : Finset (Site d) := A.biUnion (fun x => shiftedBox x k)
  have hD_sub_2R : D ⊆ box (2 * R) := by
    intro y hy
    rcases Finset.mem_biUnion.mp hy with ⟨x, hxA, hyx⟩
    exact box_mono' (by omega : R + k ≤ 2 * R) (shiftedBox_subset_box_add (hA_sub hxA) hyx)
  have hD_card_le : (D.card : ℝ) ≤ V_k * (A.card : ℝ) := by
    have h1 : D.card ≤ A.card * (2 * k + 1) ^ d := by
      calc D.card ≤ ∑ x ∈ A, (shiftedBox x k).card := Finset.card_biUnion_le
        _ = ∑ _x ∈ A, (2 * k + 1) ^ d := Finset.sum_congr rfl fun x _ => card_shiftedBox_eq x k
        _ = A.card * (2 * k + 1) ^ d := by simp
    calc (D.card : ℝ) ≤ ((A.card * (2 * k + 1) ^ d : ℕ) : ℝ) := by exact_mod_cast h1
      _ = V_k * (A.card : ℝ) := by dsimp [V_k]; push_cast; ring
  have hkl_D : klDiv (η.map D.restrict) (μ.map D.restrict) ≤
      ENNReal.ofReal ((δ₂ / a) * (A.card : ℝ)) := by
    let subD : (box (d := d) (2 * R) → Spin n) → (D → Spin n) :=
      fun σ i => σ ⟨i.1, hD_sub_2R i.2⟩
    have hsubD_meas : Measurable subD :=
      measurable_pi_iff.mpr fun i => measurable_pi_apply (⟨i.1, hD_sub_2R i.2⟩ : box (2 * R))
    have hres_2R : Measurable ((box (d := d) (2 * R)).restrict : Config d n → _) :=
      measurable_pi_iff.mpr fun x => measurable_pi_apply x.1
    have hcomp_D : subD ∘ ((box (d := d) (2 * R)).restrict : Config d n → _) = D.restrict := rfl
    have hη_D : (η.map (box (2 * R)).restrict).map subD = η.map D.restrict := by
      rw [Measure.map_map hsubD_meas hres_2R, hcomp_D]
    have hμ_D : (μ.map (box (2 * R)).restrict).map subD = μ.map D.restrict := by
      rw [Measure.map_map hsubD_meas hres_2R, hcomp_D]
    rw [← hη_D, ← hμ_D]
    refine (klDiv_map_le _ _ hsubD_meas).trans (hkl_2R.trans (ENNReal.ofReal_le_ofReal ?_))
    have hR_le_A : (R : ℝ) ^ (d - 1) ≤ (A.card : ℝ) / a := (le_div_iff₀' ha).mpr hA_card
    calc δ₂ * (R : ℝ) ^ (d - 1)
        ≤ δ₂ * ((A.card : ℝ) / a) := mul_le_mul_of_nonneg_left hR_le_A hδ₂_pos.le
      _ = (δ₂ / a) * (A.card : ℝ) := by ring
  have hHD_nn : 0 ≤ (δ₂ / a) * (A.card : ℝ) := by positivity
  have hres_D : Measurable (D.restrict : Config d n → _) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply i.1
  obtain ⟨cpl_D, hcpl_D_prob, hcpl_D_fst, hcpl_D_snd, hcpl_D_sum⟩ :=
    hcouple D (η.map D.restrict) (isProb_map η hres_D)
      ((δ₂ / a) * (A.card : ℝ)) hHD_nn hkl_D r₂
  have : IsProbabilityMeasure cpl_D := hcpl_D_prob
  have hpatch_sum : ∑ x ∈ A, patchTV (shiftedBox x k) η μ ≤
      V_k * ∑ i : D, cpl_D.real {q | q.1 i ≠ q.2 i} := by
    have hpt : ∀ x ∈ A, patchTV (shiftedBox x k) η μ ≤
        ∑ i ∈ Finset.univ.filter (fun i : D => i.1 ∈ shiftedBox x k),
          cpl_D.real {q | q.1 i ≠ q.2 i} := by
      intro x hxA
      have hsub_xk : shiftedBox x k ⊆ D := fun y hy => Finset.mem_biUnion.mpr ⟨x, hxA, hy⟩
      exact patchTV_le_sum_disagree hsub_xk cpl_D hcpl_D_fst hcpl_D_snd
    calc ∑ x ∈ A, patchTV (shiftedBox x k) η μ
        ≤ ∑ x ∈ A, ∑ i ∈ Finset.univ.filter (fun i : D => i.1 ∈ shiftedBox x k),
            cpl_D.real {q | q.1 i ≠ q.2 i} := Finset.sum_le_sum hpt
      _ = ∑ x ∈ A, ∑ i : D,
            (if i.1 ∈ shiftedBox x k then cpl_D.real {q | q.1 i ≠ q.2 i} else 0) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_filter _ _
      _ = ∑ i : D, ∑ x ∈ A,
            (if i.1 ∈ shiftedBox x k then cpl_D.real {q | q.1 i ≠ q.2 i} else 0) :=
          Finset.sum_comm
      _ = ∑ i : D, (((A.filter (fun x => i.1 ∈ shiftedBox x k)).card : ℝ) *
            cpl_D.real {q | q.1 i ≠ q.2 i}) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i : D, (V_k * cpl_D.real {q | q.1 i ≠ q.2 i}) := by
          refine Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
          have hsub_i : A.filter (fun x => i.1 ∈ shiftedBox x k) ⊆ shiftedBox i.1 k :=
            fun x hx => (mem_shiftedBox_comm x i.1 k).mp (Finset.mem_filter.mp hx).2
          have hc_le : (A.filter (fun x => i.1 ∈ shiftedBox x k)).card ≤ (2 * k + 1) ^ d :=
            (Finset.card_le_card hsub_i).trans (card_shiftedBox_eq i.1 k).le
          dsimp [V_k]
          exact_mod_cast hc_le
      _ = V_k * ∑ i : D, cpl_D.real {q | q.1 i ≠ q.2 i} := (Finset.mul_sum _ _ _).symm
  have hsum_D_le : ∑ i : D, cpl_D.real {q | q.1 i ≠ q.2 i} ≤
      (V_k * τ r₂ + ((2 * r₂ + 1) ^ d : ℝ) * Real.sqrt (V_k * δ₂ / (2 * a))) * (A.card : ℝ) := by
    have h1 : (D.card : ℝ) * τ r₂ ≤ V_k * (A.card : ℝ) * τ r₂ :=
      mul_le_mul_of_nonneg_right hD_card_le (hτ_nn r₂)
    have h2 : Real.sqrt ((D.card : ℝ) * ((δ₂ / a) * (A.card : ℝ)) / 2) ≤
        Real.sqrt (V_k * δ₂ / (2 * a)) * (A.card : ℝ) := by
      have hin : (D.card : ℝ) * ((δ₂ / a) * (A.card : ℝ)) / 2 ≤
          (V_k * δ₂ / (2 * a)) * (A.card : ℝ) ^ 2 := by
        calc (D.card : ℝ) * ((δ₂ / a) * (A.card : ℝ)) / 2
            ≤ (V_k * (A.card : ℝ)) * ((δ₂ / a) * (A.card : ℝ)) / 2 := by gcongr
          _ = (V_k * δ₂ / (2 * a)) * (A.card : ℝ) ^ 2 := by
              field_simp [ha.ne']
      calc Real.sqrt ((D.card : ℝ) * ((δ₂ / a) * (A.card : ℝ)) / 2)
          ≤ Real.sqrt ((V_k * δ₂ / (2 * a)) * (A.card : ℝ) ^ 2) := Real.sqrt_le_sqrt hin
        _ = Real.sqrt (V_k * δ₂ / (2 * a)) * Real.sqrt ((A.card : ℝ) ^ 2) :=
            Real.sqrt_mul (by positivity) _
        _ = Real.sqrt (V_k * δ₂ / (2 * a)) * (A.card : ℝ) := by
            rw [Real.sqrt_sq hA_pos.le]
    have h3 : ((2 * r₂ + 1) ^ d : ℝ) * Real.sqrt ((D.card : ℝ) * ((δ₂ / a) * (A.card : ℝ)) / 2) ≤
        ((2 * r₂ + 1) ^ d : ℝ) * (Real.sqrt (V_k * δ₂ / (2 * a)) * (A.card : ℝ)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    calc ∑ i : D, cpl_D.real {q | q.1 i ≠ q.2 i}
        ≤ (D.card : ℝ) * τ r₂ +
            ((2 * r₂ + 1) ^ d : ℝ) * Real.sqrt ((D.card : ℝ) * ((δ₂ / a) * (A.card : ℝ)) / 2) :=
          hcpl_D_sum
      _ ≤ V_k * (A.card : ℝ) * τ r₂ +
            ((2 * r₂ + 1) ^ d : ℝ) * (Real.sqrt (V_k * δ₂ / (2 * a)) * (A.card : ℝ)) := by
          linarith
      _ = (V_k * τ r₂ + ((2 * r₂ + 1) ^ d : ℝ) * Real.sqrt (V_k * δ₂ / (2 * a))) *
            (A.card : ℝ) := by ring
  rw [div_lt_iff₀ hA_pos]
  calc ∑ x ∈ A, patchTV (shiftedBox x k) η μ
      ≤ V_k * ∑ i : D, cpl_D.real {q | q.1 i ≠ q.2 i} := hpatch_sum
    _ ≤ V_k * ((V_k * τ r₂ + ((2 * r₂ + 1) ^ d : ℝ) * Real.sqrt (V_k * δ₂ / (2 * a))) *
          (A.card : ℝ)) := mul_le_mul_of_nonneg_left hsum_D_le hVk_pos.le
    _ = (V_k ^ 2 * τ r₂ + W₂ * Real.sqrt (V_k * δ₂ / (2 * a))) * (A.card : ℝ) := by
        dsimp [W₂]; ring
    _ < (ε / 2 + ε / 2) * (A.card : ℝ) := by
        refine mul_lt_mul_of_pos_right ?_ hA_pos
        rw [hterm_δ2]
        linarith
    _ = ε * (A.card : ℝ) := by ring

end GibbsMixturesAndSurfaceLimit

end XYHeisenberg
