-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Defs.Later
public import XYHeisenberg.Proofs.Interfaces
import XYHeisenberg.Proofs.Inheritance
import all XYHeisenberg.Proofs.JointTail
import all XYHeisenberg.Proofs.FKTools
import all XYHeisenberg.Proofs.Sec3AmplitudeOrder
import all XYHeisenberg.Proofs.Sec4EmbeddedIsing
import all XYHeisenberg.Proofs.StrictInteraction
import all XYHeisenberg.Proofs.PlanarGinibre
import all XYHeisenberg.Proofs.FiniteIsing
import Mathlib.Analysis.Calculus.ParametricIntegral
import XYHeisenberg.Proofs.WindowLimit

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Classical Finset BigOperators
open scoped ENNReal BoundedContinuousFunction

namespace XYHeisenberg

namespace FKProof

section FiniteEdgeRandomCluster

variable {d n : ℕ}

set_option maxHeartbeats 800000 in
/-- **Finite-Volume Edwards–Sokal Free Correlation Lower Bound (Section 9, S49)**:
For any `Δ ⊆ Λ`, `x, y ∈ Δ`, nonnegative amplitudes `r`, and exterior signs `τ₀`, the finite-volume
Ising two-point correlation on `Λ` with boundary `τ₀` exceeds the free Ising two-point correlation
on `Δ` up to an error of `-2` times the joint `(Ising_Λ ⊗ iidBondLabels)` probability of opposite-sign
connections from `Δ` to `Λᶜ`. -/
private theorem isingExpect_ge_free_sub_two_coexBox
    (β : ℝ) (hβ : 0 ≤ β) (r : Site d → ℝ) (hr : ∀ z, 0 ≤ r z)
    (Δ Λ : Finset (Site d)) (hΔΛ : Δ ⊆ Λ)
    (x y : Site d) (hx : x ∈ Δ) (hy : y ∈ Δ) (τ₀ : SignConfig d) :
    let g0 : ℝ := (isingExpect (internalEdgesSub Δ) (JSub β r Δ) 0
      (fun σ => isingSpin (σ ⟨x, hx⟩) * isingSpin (σ ⟨y, hy⟩)))
    (-2) * isingExpect (internalEdgesSub Λ) (JSub β r Λ) (bdryField β r Λ τ₀)
        (fun σ => (iidBondLabels d).real
          {l | CoexBox Δ Λ (glueSign Λ σ τ₀) (ampSignBonds β r (glueSign Λ σ τ₀) l)}) ≤
      isingExpect (internalEdgesSub Λ) (JSub β r Λ) (bdryField β r Λ τ₀)
        (fun σ => isingSpin (σ ⟨x, hΔΛ hx⟩) * isingSpin (σ ⟨y, hΔΛ hy⟩) - g0) := by
  intro g0
  let B : Finset (LatticeBond d) := touchingBonds Λ
  let E_in : Finset (LatticeBond d) := internalBondsFar Δ
  have hEin_B : E_in ⊆ B := internalBondsFar_subset_touchingBonds hΔΛ
  let E_out : Finset (LatticeBond d) := B \ E_in
  let J : LatticeBond d → ℝ := fun b => β * r b.1 * r (b.1 + unitStep b.2)
  have hJ_nn : ∀ b, 0 ≤ J b := fun b => mul_nonneg (mul_nonneg hβ (hr _)) (hr _)
  let wb : LatticeBond d → Bool → ℝ := fun b ob =>
    if ob then (1 - Real.exp (-2 * J b)) else Real.exp (-2 * J b)
  have hwb_nn : ∀ b ob, 0 ≤ wb b ob := fun b ob => by
    cases ob
    · dsimp [wb]; exact (Real.exp_pos _).le
    · dsimp [wb]; linarith [Real.exp_le_one_iff.mpr (by linarith [hJ_nn b] : -2 * J b ≤ 0)]
  let Win : (E_in → Bool) → ℝ := fun η => ∏ b : E_in, wb b.1 (η b)
  let Wout : (E_out → Bool) → ℝ := fun η => ∏ b : E_out, wb b.1 (η b)
  have hWin_nn : ∀ η, 0 ≤ Win η := fun η => Finset.prod_nonneg fun b _ => hwb_nn _ _
  have hWout_nn : ∀ η, 0 ≤ Wout η := fun η => Finset.prod_nonneg fun b _ => hwb_nn _ _
  let u₁ : E_in → Δ := fun b => ⟨b.1.1, (Finset.mem_product.mp (Finset.mem_filter.mp b.2).1).1⟩
  let v₁ : E_in → Δ := fun b => ⟨b.1.1 + unitStep b.1.2, (Finset.mem_filter.mp b.2).2⟩
  let H₁ : (E_in → Bool) → Finset (Δ → Bool) := fun η =>
    Finset.univ.filter (fun σ : Δ → Bool => ∀ b : E_in, η b = true → σ (u₁ b) = σ (v₁ b))
  have hH₁_cl : ∀ η, ∀ a ∈ H₁ η, ∀ b ∈ H₁ η, (fun v => xor (a v) (b v)) ∈ H₁ η := by
    intro η a ha b hb
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he => by simp [ha' e he, hb' e he]⟩
  let P₁ : (E_in → Bool) → ℝ := fun η =>
    if (∀ σ ∈ H₁ η, σ ⟨x, hx⟩ = σ ⟨y, hy⟩) then 1 else 0
  have hg0_rc : g0 =
      (∑ η : E_in → Bool, (Win η * ((H₁ η).card : ℝ)) * P₁ η) /
        (∑ η : E_in → Bool, Win η * ((H₁ η).card : ℝ)) := by
    let CΔ : ℝ := ∏ b ∈ E_in, Real.exp (J b)
    have hCΔ_pos : 0 < CΔ := Finset.prod_pos fun _ _ => Real.exp_pos _
    have hwt_Δ : ∀ σ : Δ → Bool,
        isingWeight (internalEdgesSub Δ) (JSub β r Δ) 0 σ =
          CΔ * ∑ η : E_in → Bool, Win η *
            (if ∀ b : E_in, η b = true → σ (u₁ b) = σ (v₁ b) then 1 else 0) := by
      intro σ
      let σExt := glueSign Δ σ (fun _ => false)
      have hpart : ∑ η : E_in → Bool,
          (iidBondLabels d).real {l | E_in.restrict (ampSignBonds β r σExt l) = η} = 1 := by
        have hdisj : Pairwise fun η₁ η₂ : E_in → Bool =>
            Disjoint {l | E_in.restrict (ampSignBonds β r σExt l) = η₁}
                     {l | E_in.restrict (ampSignBonds β r σExt l) = η₂} :=
          fun _ _ hne => Set.disjoint_left.mpr fun _ h1 h2 => hne (h1.symm.trans h2)
        have hm : ∀ η : E_in → Bool,
            MeasurableSet {l | E_in.restrict (ampSignBonds β r σExt l) = η} :=
          fun η => (iidBondLabels_ampSignBonds_cyl β hβ r hr E_in σExt η).1
        rw [← measureReal_biUnion_finset (fun η₁ _ η₂ _ h => hdisj h) (fun η _ => hm η)]
        have hu2 : (⋃ η ∈ (Finset.univ : Finset (E_in → Bool)),
            {l : BondLabels d | E_in.restrict (ampSignBonds β r σExt l) = η}) = Set.univ := by
          ext l; simp
        rw [hu2, probReal_univ]
      unfold isingWeight
      rw [isingEnergy_free_eq_sum_internalBonds]
      change Real.exp (∑ b ∈ E_in, (β * r b.1 * r (b.1 + unitStep b.2)) *
        (isingSpin (σExt b.1) * isingSpin (σExt (b.1 + unitStep b.2)))) = _
      have hexp1 : Real.exp (∑ b ∈ E_in, (β * r b.1 * r (b.1 + unitStep b.2)) *
          (isingSpin (σExt b.1) * isingSpin (σExt (b.1 + unitStep b.2)))) =
          Real.exp (∑ b ∈ E_in, (β * r b.1 * r (b.1 + unitStep b.2)) *
            (isingSpin (σExt b.1) * isingSpin (σExt (b.1 + unitStep b.2)))) *
          ∑ η : E_in → Bool, (iidBondLabels d).real
            {l | E_in.restrict (ampSignBonds β r σExt l) = η} := by
        rw [hpart, mul_one]
      rw [hexp1, Finset.mul_sum (R := ℝ) Finset.univ _ _]
      simp_rw [fun η => (iidBondLabels_ampSignBonds_cyl β hβ r hr E_in σExt η).2]
      rw [Finset.mul_sum (s := Finset.univ) (a := CΔ)]
      refine Finset.sum_congr rfl fun η _ => ?_
      rw [mul_assoc]
      congr 1
      have hiff : (∀ b : E_in, η b = true → σExt b.1.1 = σExt (b.1.1 + unitStep b.1.2)) ↔
          (∀ b : E_in, η b = true → σ (u₁ b) = σ (v₁ b)) := by
        refine forall₂_congr fun b _ => ?_
        have h1 : σExt b.1.1 = σ (u₁ b) := by
          simp only [σExt, glueSign, u₁, (u₁ b).2, ↓reduceDIte]
        have h2 : σExt (b.1.1 + unitStep b.1.2) = σ (v₁ b) := by
          simp only [σExt, glueSign, v₁, (v₁ b).2, ↓reduceDIte]
        rw [h1, h2]
      by_cases h1 : ∀ b : E_in, η b = true → σ (u₁ b) = σ (v₁ b)
      · rw [ite_eq_left_iff.mpr fun h => (h (hiff.mpr h1)).elim,
          ite_eq_left_iff.mpr fun h => (h h1).elim]
      · rw [ite_eq_right_iff.mpr fun h => (h1 (hiff.mp h)).elim,
          ite_eq_right_iff.mpr fun h => (h1 h).elim]
    have hZΔ : isingZ (internalEdgesSub Δ) (JSub β r Δ) 0 =
        CΔ * ∑ η : E_in → Bool, Win η * ((H₁ η).card : ℝ) := by
      unfold isingZ
      simp_rw [hwt_Δ, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun η _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_boole]
    have hnumΔ : (∑ σ : Δ → Bool, isingWeight (internalEdgesSub Δ) (JSub β r Δ) 0 σ *
        (isingSpin (σ ⟨x, hx⟩) * isingSpin (σ ⟨y, hy⟩))) =
        CΔ * ∑ η : E_in → Bool, (Win η * ((H₁ η).card : ℝ)) * P₁ η := by
      simp_rw [hwt_Δ, mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun η _ => ?_
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum]
      have hsub : (∑ σ : Δ → Bool,
          (if ∀ b : E_in, η b = true → σ (u₁ b) = σ (v₁ b) then (1 : ℝ) else 0) *
            (isingSpin (σ ⟨x, hx⟩) * isingSpin (σ ⟨y, hy⟩))) =
          ((H₁ η).card : ℝ) * P₁ η := by
        simp_rw [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
        change (∑ σ ∈ H₁ η, isingSpin (σ ⟨x, hx⟩) * isingSpin (σ ⟨y, hy⟩)) = _
        have hxorsp : ∀ σ : Δ → Bool,
            isingSpin (σ ⟨x, hx⟩) * isingSpin (σ ⟨y, hy⟩) =
              xorSpin (σ ⟨x, hx⟩) * xorSpin (σ ⟨y, hy⟩) := fun σ => by
          have h0 := isingSpin_xor_mul_eq (σ ⟨x, hx⟩) (σ ⟨y, hy⟩) false
          rwa [Bool.xor_false, Bool.xor_false] at h0
        simp_rw [hxorsp]
        rw [xorSpin_subgroup_corr (H₁ η) (hH₁_cl η)]
        dsimp [P₁]; split_ifs <;> ring
      rw [hsub]
    dsimp [g0, isingExpect]
    rw [hnumΔ, hZΔ, mul_div_mul_left _ _ hCΔ_pos.ne']
  have hg0_bounds : 0 ≤ g0 ∧ g0 ≤ 1 := by
    have h1 : 0 ≤ g0 := by
      dsimp [g0]
      by_cases hxy : (⟨x, hx⟩ : Δ) = ⟨y, hy⟩
      · have : (fun σ : Δ → Bool => isingSpin (σ ⟨x, hx⟩) * isingSpin (σ ⟨y, hy⟩)) = fun _ => 1 := by
          ext σ; rw [hxy, isingSpin_mul_self]
        rw [this]
        unfold isingExpect
        simp_rw [mul_one]
        exact div_nonneg (isingZ_pos _ _ _).le (isingZ_pos _ _ _).le
      · have : (fun σ : Δ → Bool => isingSpin (σ ⟨x, hx⟩) * isingSpin (σ ⟨y, hy⟩)) =
            spinProd {⟨x, hx⟩, ⟨y, hy⟩} := by
          ext σ; rw [← edgeSpin_mk, edgeSpin_eq_spinProd]; simp [hxy]
        rw [this]
        exact ising_griffiths_first _ _ _
          (fun e _ => by
            induction e using Sym2.ind with
            | _ a b => exact mul_nonneg (mul_nonneg hβ (hr _)) (hr _))
          (fun _ => le_rfl) _
    have h2 : g0 ≤ 1 := by
      dsimp [g0, isingExpect]
      refine (div_le_one (isingZ_pos _ _ _)).mpr (Finset.sum_le_sum fun σ _ => ?_)
      have hle : isingSpin (σ ⟨x, hx⟩) * isingSpin (σ ⟨y, hy⟩) ≤ 1 := by
        cases σ ⟨x, hx⟩ <;> cases σ ⟨y, hy⟩ <;> norm_num [isingSpin]
      exact mul_le_of_le_one_right (isingWeight_pos _ _ _ _).le hle
    exact ⟨h1, h2⟩
  let mergeB : (E_in → Bool) → (E_out → Bool) → (B → Bool) := fun η_i η_o b =>
    if h : b.1 ∈ E_in then η_i ⟨b.1, h⟩
    else η_o ⟨b.1, Finset.mem_sdiff.mpr ⟨b.2, h⟩⟩
  let mergeEquiv : ((E_in → Bool) × (E_out → Bool)) ≃ (B → Bool) :=
    { toFun := fun p => mergeB p.1 p.2
      invFun := fun η => (fun b => η ⟨b.1, hEin_B b.2⟩,
        fun b => η ⟨b.1, (Finset.mem_sdiff.mp b.2).1⟩)
      left_inv := fun ⟨η_i, η_o⟩ => Prod.ext
        (funext fun b => by simp [mergeB, b.2])
        (funext fun b => by
          have hnot : b.1 ∉ E_in := (Finset.mem_sdiff.mp b.2).2
          simp [mergeB, hnot])
      right_inv := fun η => funext fun b => by
        by_cases h : b.1 ∈ E_in <;> simp [mergeB, h] }
  let extOut : (E_out → Bool) → BondConfig d := fun η_o b =>
    if h : b ∈ E_out then η_o ⟨b, h⟩ else false
  let extB : (B → Bool) → BondConfig d := fun η b =>
    if h : b ∈ B then η ⟨b, h⟩ else false
  let G_out : (E_out → Bool) → SimpleGraph (Site d) := fun η_o =>
    openGraphOnBonds E_out (extOut η_o)
  let BadOut : (E_out → Bool) → Prop := fun η_o =>
    (∃ u ∈ Δ, ∃ w ∉ Λ, (G_out η_o).Reachable u w ∧ τ₀ w = true) ∧
    (∃ u ∈ Δ, ∃ w ∉ Λ, (G_out η_o).Reachable u w ∧ τ₀ w = false)
  let CompOut : SignConfig d → (E_out → Bool) → Prop := fun σExt η_o =>
    ∀ b : E_out, η_o b = true → σExt b.1.1 = σExt (b.1.1 + unitStep b.1.2)
  let CompIn : SignConfig d → (E_in → Bool) → Prop := fun σExt η_i =>
    ∀ b : E_in, η_i b = true → σExt b.1.1 = σExt (b.1.1 + unitStep b.1.2)
  let CΛ : ℝ := ∏ b ∈ B, Real.exp (J b)
  have hCΛ_pos : 0 < CΛ := Finset.prod_pos fun _ _ => Real.exp_pos _
  have hWin_out : ∀ (η_i : E_in → Bool) (η_o : E_out → Bool),
      (∏ b : B, wb b.1 (mergeB η_i η_o b)) = Win η_i * Wout η_o := by
    intro η_i η_o
    have hdisj : Disjoint E_in E_out := Finset.disjoint_sdiff
    have hunion : E_in ∪ E_out = B := Finset.union_sdiff_of_subset hEin_B
    have h1 : (∏ b : B, wb b.1 (mergeB η_i η_o b)) =
        ∏ b ∈ B, wb b (if h : b ∈ E_in then η_i ⟨b, h⟩
          else if h2 : b ∈ E_out then η_o ⟨b, h2⟩ else false) := by
      rw [← Finset.prod_attach B]
      refine Finset.prod_congr rfl fun b _ => ?_
      dsimp [mergeB]
      by_cases h : b.1 ∈ E_in
      · simp [h]
      · have h2 : b.1 ∈ E_out := Finset.mem_sdiff.mpr ⟨b.2, h⟩
        simp [h, h2]
    rw [h1, ← hunion, Finset.prod_union hdisj]
    congr 1
    · rw [← Finset.prod_attach E_in]
      exact Finset.prod_congr rfl fun b _ => by simp [b.2]
    · rw [← Finset.prod_attach E_out]
      refine Finset.prod_congr rfl fun b _ => ?_
      have hnot : b.1 ∉ E_in := (Finset.mem_sdiff.mp b.2).2
      simp [hnot, b.2]
  have hcomp_merge : ∀ (σExt : SignConfig d) (η_i : E_in → Bool) (η_o : E_out → Bool),
      (∀ b : B, mergeB η_i η_o b = true → σExt b.1.1 = σExt (b.1.1 + unitStep b.1.2)) ↔
        (CompIn σExt η_i ∧ CompOut σExt η_o) := by
    intro σExt η_i η_o
    constructor
    · intro hall
      refine ⟨fun b hb => ?_, fun b hb => ?_⟩
      · have := hall ⟨b.1, hEin_B b.2⟩ (by simp [mergeB, b.2, hb]); exact this
      · have hnot : b.1 ∉ E_in := (Finset.mem_sdiff.mp b.2).2
        have := hall ⟨b.1, (Finset.mem_sdiff.mp b.2).1⟩ (by simp [mergeB, hnot, hb]); exact this
    · rintro ⟨hi, ho⟩ b hb
      by_cases h : b.1 ∈ E_in
      · simp only [mergeB, h, ↓reduceDIte] at hb
        exact hi ⟨b.1, h⟩ hb
      · simp only [mergeB, h, ↓reduceDIte] at hb
        exact ho ⟨b.1, Finset.mem_sdiff.mpr ⟨b.2, h⟩⟩ hb
  have hgood_nonneg : ∀ η_o : E_out → Bool, ¬ BadOut η_o →
      0 ≤ ∑ η_i : E_in → Bool, Wout η_o * Win η_i *
        ∑ σ : Λ → Bool,
          (if CompIn (glueSign Λ σ τ₀) η_i ∧ CompOut (glueSign Λ σ τ₀) η_o then (1 : ℝ) else 0) *
            (isingSpin (σ ⟨x, hΔΛ hx⟩) * isingSpin (σ ⟨y, hΔΛ hy⟩) - g0) := by
    intro η_o hgood
    by_cases hex : ∃ σ₀ : Λ → Bool, CompOut (glueSign Λ σ₀ τ₀) η_o
    · rcases hex with ⟨σ₀, hσ₀⟩
      let σ₀Ext := glueSign Λ σ₀ τ₀
      have hconst_walk : ∀ {a c : Site d}, (G_out η_o).Reachable a c → σ₀Ext a = σ₀Ext c := by
        rintro a c ⟨p⟩
        induction p with
        | nil => rfl
        | @cons a u c hadj _ ih =>
          have hau : σ₀Ext a = σ₀Ext u := by
            rcases hadj with ⟨i, hi, rfl, hop⟩ | ⟨i, hi, rfl, hop⟩
            · simp only [extOut, hi, ↓reduceDIte] at hop
              exact hσ₀ ⟨(a, i), hi⟩ hop
            · simp only [extOut, hi, ↓reduceDIte] at hop
              exact (hσ₀ ⟨(u, i), hi⟩ hop).symm
          exact hau.trans ih
      let OutPin : Set (Site d) := {z : Site d | ∃ w ∉ Λ, (G_out η_o).Reachable z w}
      let s_star : Bool :=
        if hne : ∃ u ∈ Δ, u ∈ OutPin then σ₀Ext hne.choose else true
      have hs_star : ∀ u ∈ Δ, u ∈ OutPin → σ₀Ext u = s_star := by
        intro u hu_Δ hu_pin
        have hne : ∃ u' ∈ Δ, u' ∈ OutPin := ⟨u, hu_Δ, hu_pin⟩
        dsimp only [s_star]
        simp only [hne, ↓reduceDIte]
        let u' := hne.choose
        have hu'_Δ : u' ∈ Δ := hne.choose_spec.1
        have hu'_pin : u' ∈ OutPin := hne.choose_spec.2
        rcases hu_pin with ⟨w₁, hw₁, hr₁⟩
        rcases hu'_pin with ⟨w₂, hw₂, hr₂⟩
        have h1 : σ₀Ext u = τ₀ w₁ := (hconst_walk hr₁).trans (by simp [σ₀Ext, glueSign, hw₁])
        have h2 : σ₀Ext u' = τ₀ w₂ := (hconst_walk hr₂).trans (by simp [σ₀Ext, glueSign, hw₂])
        by_contra hdiff
        rw [h1, h2] at hdiff
        cases hw1_val : τ₀ w₁ <;> cases hw2_val : τ₀ w₂
        · exact hdiff (hw1_val.trans hw2_val.symm)
        · exact hgood ⟨⟨u', hu'_Δ, w₂, hw₂, hr₂, hw2_val⟩, ⟨u, hu_Δ, w₁, hw₁, hr₁, hw1_val⟩⟩
        · exact hgood ⟨⟨u, hu_Δ, w₁, hw₁, hr₁, hw1_val⟩, ⟨u', hu'_Δ, w₂, hw₂, hr₂, hw2_val⟩⟩
        · exact hdiff (hw1_val.trans hw2_val.symm)
      let σ₁ : Λ → Bool := fun z => if z.1 ∈ OutPin then σ₀ z else s_star
      let σ₁Ext : SignConfig d := glueSign Λ σ₁ τ₀
      have hσ₁Ext_val : ∀ z : Site d, σ₁Ext z = if z ∈ OutPin then σ₀Ext z else s_star := by
        intro z
        by_cases hz : z ∈ Λ
        · simp only [σ₁Ext, σ₀Ext, glueSign, hz, ↓reduceDIte, σ₁]
        · have hz_pin : z ∈ OutPin := ⟨z, hz, .rfl⟩
          simp [σ₁Ext, σ₀Ext, glueSign, hz, hz_pin]
      have hσ₁Ext_out : CompOut σ₁Ext η_o := by
        intro b hb
        have hadj : (G_out η_o).Adj b.1.1 (b.1.1 + unitStep b.1.2) :=
          Or.inl ⟨b.1.2, b.2, rfl, by simp [extOut, b.2, hb]⟩
        have hiff_pin : b.1.1 ∈ OutPin ↔ (b.1.1 + unitStep b.1.2) ∈ OutPin :=
          ⟨fun ⟨w, hw, hr⟩ => ⟨w, hw, hadj.symm.reachable.trans hr⟩,
           fun ⟨w, hw, hr⟩ => ⟨w, hw, hadj.reachable.trans hr⟩⟩
        rw [hσ₁Ext_val, hσ₁Ext_val]
        by_cases hp : b.1.1 ∈ OutPin
        · have hp2 : b.1.1 + unitStep b.1.2 ∈ OutPin := hiff_pin.mp hp
          simp only [hp, hp2, ↓reduceIte]; exact hσ₀ b hb
        · have hp2 : b.1.1 + unitStep b.1.2 ∉ OutPin := fun h => hp (hiff_pin.mpr h)
          simp only [hp, hp2, ↓reduceIte]
      have hσ₁Ext_Δ : ∀ u ∈ Δ, σ₁Ext u = s_star := by
        intro u hu
        rw [hσ₁Ext_val]
        by_cases hp : u ∈ OutPin
        · simp only [hp, ↓reduceIte]; exact hs_star u hu hp
        · simp only [hp, ↓reduceIte]
      let δExt : (Λ → Bool) → SignConfig d := fun δ => glueSign Λ δ (fun _ => false)
      let H₂₀ : Finset (Λ → Bool) :=
        Finset.univ.filter (fun δ : Λ → Bool => CompOut (δExt δ) η_o)
      have h0₂ : (fun _ : Λ => false) ∈ H₂₀ := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b _ => ?_⟩
        have hconst : ∀ z, δExt (fun _ => false) z = false := fun z => by
          by_cases hz : z ∈ Λ <;> simp [δExt, glueSign, hz]
        rw [hconst, hconst]
      have hcl₂ : ∀ a ∈ H₂₀, ∀ c ∈ H₂₀, (fun v => xor (a v) (c v)) ∈ H₂₀ := by
        intro a ha c hc
        have ha' := (Finset.mem_filter.mp ha).2
        have hc' := (Finset.mem_filter.mp hc).2
        have hδ_xor : ∀ z, δExt (fun v => xor (a v) (c v)) z = xor (δExt a z) (δExt c z) := fun z => by
          by_cases hz : z ∈ Λ <;> simp [δExt, glueSign, hz]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b hb => ?_⟩
        rw [hδ_xor, hδ_xor, ha' b hb, hc' b hb]
      let u₂ : E_in → Λ := fun b => ⟨(u₁ b).1, hΔΛ (u₁ b).2⟩
      let v₂ : E_in → Λ := fun b => ⟨(v₁ b).1, hΔΛ (v₁ b).2⟩
      let H₂ : (E_in → Bool) → Finset (Λ → Bool) := fun η_i =>
        H₂₀.filter (fun δ => ∀ b : E_in, η_i b = true → δ (u₂ b) = δ (v₂ b))
      have hH₂_cl : ∀ η_i, ∀ a ∈ H₂ η_i, ∀ c ∈ H₂ η_i, (fun v => xor (a v) (c v)) ∈ H₂ η_i := by
        intro η_i a ha c hc
        rcases Finset.mem_filter.mp ha with ⟨ha₀, hae⟩
        rcases Finset.mem_filter.mp hc with ⟨hc₀, hce⟩
        exact Finset.mem_filter.mpr ⟨hcl₂ a ha₀ c hc₀, fun b hb => by simp [hae b hb, hce b hb]⟩
      let P₂ : (E_in → Bool) → ℝ := fun η_i =>
        if (∀ δ ∈ H₂ η_i, δ ⟨x, hΔΛ hx⟩ = δ ⟨y, hΔΛ hy⟩) then 1 else 0
      have hsum_σ : ∀ η_i : E_in → Bool,
          (∑ σ : Λ → Bool,
            (if CompIn (glueSign Λ σ τ₀) η_i ∧ CompOut (glueSign Λ σ τ₀) η_o then (1 : ℝ) else 0) *
              (isingSpin (σ ⟨x, hΔΛ hx⟩) * isingSpin (σ ⟨y, hΔΛ hy⟩) - g0)) =
            ((H₂ η_i).card : ℝ) * (P₂ η_i - g0) := by
        intro η_i
        let xEquiv : (Λ → Bool) ≃ (Λ → Bool) :=
          { toFun := fun δ z => xor (δ z) (σ₁ z)
            invFun := fun σ z => xor (σ z) (σ₁ z)
            left_inv := fun δ => funext fun z => by dsimp; cases δ z <;> cases σ₁ z <;> rfl
            right_inv := fun σ => funext fun z => by dsimp; cases σ z <;> cases σ₁ z <;> rfl }
        rw [← Equiv.sum_comp xEquiv]
        have hglue_xor : ∀ (δ : Λ → Bool) (z : Site d),
            glueSign Λ (xEquiv δ) τ₀ z = xor (δExt δ z) (σ₁Ext z) := fun δ z => by
          by_cases hz : z ∈ Λ <;> simp [xEquiv, δExt, σ₁Ext, glueSign, hz]
        have hiff_H₂ : ∀ δ : Λ → Bool,
            (CompIn (glueSign Λ (xEquiv δ) τ₀) η_i ∧ CompOut (glueSign Λ (xEquiv δ) τ₀) η_o) ↔
              δ ∈ H₂ η_i := by
          intro δ
          have hxor_eq : ∀ a₁ a₂ s : Bool, (xor a₁ s = xor a₂ s) ↔ (a₁ = a₂) := by
            intro a₁ a₂ s; cases a₁ <;> cases a₂ <;> cases s <;> simp
          have hout : CompOut (glueSign Λ (xEquiv δ) τ₀) η_o ↔ δ ∈ H₂₀ := by
            simp only [H₂₀, Finset.mem_filter, Finset.mem_univ, true_and, CompOut, hglue_xor]
            refine forall₂_congr fun b hb => ?_
            rw [hσ₁Ext_out b hb, hxor_eq]
          have hin : CompIn (glueSign Λ (xEquiv δ) τ₀) η_i ↔
              (∀ b : E_in, η_i b = true → δ (u₂ b) = δ (v₂ b)) := by
            simp only [CompIn, hglue_xor]
            refine forall₂_congr fun b _ => ?_
            have hs1 : σ₁Ext b.1.1 = s_star := hσ₁Ext_Δ _ (u₁ b).2
            have hs2 : σ₁Ext (b.1.1 + unitStep b.1.2) = s_star := hσ₁Ext_Δ _ (v₁ b).2
            have hd1 : δExt δ b.1.1 = δ (u₂ b) := by simp [δExt, glueSign, (u₂ b).2, u₂, u₁]
            have hd2 : δExt δ (b.1.1 + unitStep b.1.2) = δ (v₂ b) := by
              simp [δExt, glueSign, (v₂ b).2, v₂, v₁]
            rw [hs1, hs2, hd1, hd2, hxor_eq]
          rw [hin, hout, and_comm]
          simp [H₂]
        simp_rw [hiff_H₂, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
        have hfilt : Finset.univ.filter (fun δ => δ ∈ H₂ η_i) = H₂ η_i := by
          ext δ; simp
        rw [hfilt]
        have hσ₁_x : σ₁ ⟨x, hΔΛ hx⟩ = s_star := by
          have := hσ₁Ext_Δ x hx; simpa [σ₁Ext, glueSign, hΔΛ hx] using this
        have hσ₁_y : σ₁ ⟨y, hΔΛ hy⟩ = s_star := by
          have := hσ₁Ext_Δ y hy; simpa [σ₁Ext, glueSign, hΔΛ hy] using this
        have hterm : ∀ δ ∈ H₂ η_i,
            isingSpin (xEquiv δ ⟨x, hΔΛ hx⟩) * isingSpin (xEquiv δ ⟨y, hΔΛ hy⟩) - g0 =
              xorSpin (δ ⟨x, hΔΛ hx⟩) * xorSpin (δ ⟨y, hΔΛ hy⟩) - g0 := by
          intro δ _
          dsimp [xEquiv]
          rw [hσ₁_x, hσ₁_y, isingSpin_xor_mul_eq]
        rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
          xorSpin_subgroup_corr (H₂ η_i) (hH₂_cl η_i), Finset.sum_const, nsmul_eq_mul]
        dsimp [P₂]; split_ifs <;> ring
      simp_rw [hsum_σ, mul_assoc, ← Finset.mul_sum]
      refine mul_nonneg (hWout_nn η_o) ?_
      let π : (Λ → Bool) → (Δ → Bool) := fun δ z => δ ⟨z.1, hΔΛ z.2⟩
      obtain ⟨hpos₁, hpos₂, hmap, hcard_hol⟩ := subgroup_card_holley
        (Finset.univ : Finset (Δ → Bool)) H₂₀
        (Finset.mem_univ _) h0₂
        (fun _ _ _ _ => Finset.mem_univ _) hcl₂
        u₁ v₁ u₂ v₂ π (fun _ _ => Finset.mem_univ _) (fun _ _ => ⟨rfl, rfl⟩)
      let w₁ : (E_in → Bool) → ℝ := fun η => Win η * ((H₁ η).card : ℝ)
      let w₂ : (E_in → Bool) → ℝ := fun η => Win η * ((H₂ η).card : ℝ)
      have hw₁_nn : ∀ η, 0 ≤ w₁ η := fun η => mul_nonneg (hWin_nn η) (Nat.cast_nonneg _)
      have hw₂_nn : ∀ η, 0 ≤ w₂ η := fun η => mul_nonneg (hWin_nn η) (Nat.cast_nonneg _)
      have hWin_false_pos : 0 < Win (fun _ => false) :=
        Finset.prod_pos fun b _ => by simp [wb, Real.exp_pos]
      have hZ₁_pos : 0 < ∑ η, w₁ η :=
        lt_of_lt_of_le (mul_pos hWin_false_pos (Nat.cast_pos.mpr (hpos₁ _)))
          (Finset.single_le_sum (fun η _ => hw₁_nn η) (Finset.mem_univ (fun _ => false)))
      have hZ₂_pos : 0 < ∑ η, w₂ η :=
        lt_of_lt_of_le (mul_pos hWin_false_pos (Nat.cast_pos.mpr (hpos₂ _)))
          (Finset.single_le_sum (fun η _ => hw₂_nn η) (Finset.mem_univ (fun _ => false)))
      have hWin_lat : ∀ a b, Win a * Win b = Win (bOr a b) * Win (bAnd a b) := by
        intro a b
        dsimp [Win]
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun e _ => ?_
        rcases Bool.eq_false_or_eq_true (a e) with ha | ha <;>
          rcases Bool.eq_false_or_eq_true (b e) with hb | hb <;>
          simp [bOr, bAnd, wb, ha, hb, mul_comm]
      have hw_hol : ∀ a b, w₁ a * w₂ b ≤ w₂ (bOr a b) * w₁ (bAnd a b) := by
        intro a b
        calc (Win a * ((H₁ a).card : ℝ)) * (Win b * ((H₂ b).card : ℝ))
            = (Win a * Win b) * (((H₁ a).card : ℝ) * ((H₂ b).card : ℝ)) := by ring
          _ ≤ (Win (bOr a b) * Win (bAnd a b)) *
                (((H₂ (bOr a b)).card : ℝ) * ((H₁ (bAnd a b)).card : ℝ)) := by
              rw [← hWin_lat]
              exact mul_le_mul_of_nonneg_left (hcard_hol a b)
                (mul_nonneg (hWin_nn a) (hWin_nn b))
          _ = (Win (bOr a b) * ((H₂ (bOr a b)).card : ℝ)) *
                (Win (bAnd a b) * ((H₁ (bAnd a b)).card : ℝ)) := by ring
      have hP_mono : ∀ a b, bLe a b → P₁ a ≤ P₂ b := by
        intro a b hab
        dsimp [P₁, P₂]
        by_cases h1 : ∀ σ ∈ H₁ a, σ ⟨x, hx⟩ = σ ⟨y, hy⟩
        · have h2 : ∀ δ ∈ H₂ b, δ ⟨x, hΔΛ hx⟩ = δ ⟨y, hΔΛ hy⟩ :=
            fun δ hδ => h1 (π δ) (hmap a b hab δ hδ)
          rw [ite_eq_left_iff.mpr fun h => (h h1).elim,
            ite_eq_left_iff.mpr fun h => (h h2).elim]
        · rw [ite_eq_right_iff.mpr fun h => (h1 h).elim]; split_ifs <;> norm_num
      have hhol := holley_finset w₁ w₂ P₁ P₂ hw₁_nn hw₂_nn hZ₁_pos hZ₂_pos hw_hol
        (fun _ => by dsimp [P₁]; split_ifs <;> norm_num)
        (fun _ => by dsimp [P₂]; split_ifs <;> norm_num)
        hP_mono
      rw [← hg0_rc] at hhol
      have hmul := (le_div_iff₀ hZ₂_pos).mp hhol
      have hrew : (∑ η_i : E_in → Bool, Win η_i * (((H₂ η_i).card : ℝ) * (P₂ η_i - g0))) =
          (∑ y, w₂ y * P₂ y) - g0 * (∑ y, w₂ y) := by
        have h1 : ∀ η_i : E_in → Bool,
            Win η_i * (((H₂ η_i).card : ℝ) * (P₂ η_i - g0)) =
              w₂ η_i * P₂ η_i - g0 * w₂ η_i := fun _ => by dsimp [w₂]; ring
        simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
      linarith
    · have hzero : ∀ (η_i : E_in → Bool) (σ : Λ → Bool),
          CompIn (glueSign Λ σ τ₀) η_i ∧ CompOut (glueSign Λ σ τ₀) η_o ↔ False :=
        fun _ σ => ⟨fun h => hex ⟨σ, h.2⟩, False.elim⟩
      simp [hzero]
  have hbad_coex : ∀ (σ : Λ → Bool) (η_i : E_in → Bool) (η_o : E_out → Bool) (l : BondLabels d),
      BadOut η_o →
      CompOut (glueSign Λ σ τ₀) η_o →
      B.restrict (ampSignBonds β r (glueSign Λ σ τ₀) l) = mergeB η_i η_o →
      CoexBox Δ Λ (glueSign Λ σ τ₀) (ampSignBonds β r (glueSign Λ σ τ₀) l) := by
    intro σ η_i η_o l ⟨⟨u_p, hu_p, w_p, hw_p, hr_p, hτ_p⟩, ⟨u_m, hu_m, w_m, hw_m, hr_m, hτ_m⟩⟩
      hco hrest
    let σExt := glueSign Λ σ τ₀
    let ω_b := ampSignBonds β r σExt l
    have hconst : ∀ {a c : Site d}, (G_out η_o).Reachable a c → σExt a = σExt c := by
      rintro a c ⟨p⟩
      induction p with
      | nil => rfl
      | @cons a u c hadj _ ih =>
        have hau : σExt a = σExt u := by
          rcases hadj with ⟨i, hi, rfl, hop⟩ | ⟨i, hi, rfl, hop⟩
          · simp only [extOut, hi, ↓reduceDIte] at hop
            exact hco ⟨(a, i), hi⟩ hop
          · simp only [extOut, hi, ↓reduceDIte] at hop
            exact (hco ⟨(u, i), hi⟩ hop).symm
        exact hau.trans ih
    have hsub_gr : G_out η_o ≤ openBondGraph ω_b := by
      intro a c hadj
      rcases hadj with ⟨i, hi, rfl, hop⟩ | ⟨i, hi, rfl, hop⟩
      · simp only [extOut, hi, ↓reduceDIte] at hop
        have hB : (a, i) ∈ B := (Finset.mem_sdiff.mp hi).1
        have hnot : (a, i) ∉ E_in := (Finset.mem_sdiff.mp hi).2
        have hω : ω_b (a, i) = true := by
          have h1 := congrFun hrest ⟨(a, i), hB⟩
          simp only [Finset.restrict, mergeB, hnot, ↓reduceDIte] at h1
          exact h1.trans hop
        exact Or.inl ⟨i, rfl, hω⟩
      · simp only [extOut, hi, ↓reduceDIte] at hop
        have hB : (c, i) ∈ B := (Finset.mem_sdiff.mp hi).1
        have hnot : (c, i) ∉ E_in := (Finset.mem_sdiff.mp hi).2
        have hω : ω_b (c, i) = true := by
          have h1 := congrFun hrest ⟨(c, i), hB⟩
          simp only [Finset.restrict, mergeB, hnot, ↓reduceDIte] at h1
          exact h1.trans hop
        exact Or.inr ⟨i, rfl, hω⟩
    have hs_p : σExt u_p = true := (hconst hr_p).trans (by simp [σExt, glueSign, hw_p, hτ_p])
    have hs_m : σExt u_m = false := (hconst hr_m).trans (by simp [σExt, glueSign, hw_m, hτ_m])
    exact ⟨⟨u_p, hu_p, hs_p, w_p, hw_p, hr_p.mono hsub_gr⟩,
           ⟨u_m, hu_m, hs_m, w_m, hw_m, hr_m.mono hsub_gr⟩⟩
  have hZΛ_pos := isingZ_pos (internalEdgesSub Λ) (JSub β r Λ) (bdryField β r Λ τ₀)
  unfold isingExpect
  rw [← mul_div_assoc]
  refine (div_le_div_iff_of_pos_right hZΛ_pos).mpr ?_
  rw [Finset.mul_sum]
  have hσ_cyl : ∀ σ : Λ → Bool,
      let σExt := glueSign Λ σ τ₀
      let cyl := fun η : B → Bool => {l : BondLabels d | B.restrict (ampSignBonds β r σExt l) = η}
      (∀ η, MeasurableSet (cyl η)) ∧
      ((iidBondLabels d).real {l | CoexBox Δ Λ σExt (ampSignBonds β r σExt l)} ≥
        ∑ p : (E_in → Bool) × (E_out → Bool),
          if BadOut p.2 ∧ CompOut σExt p.2 then (iidBondLabels d).real (cyl (mergeB p.1 p.2)) else 0) ∧
      (∑ p : (E_in → Bool) × (E_out → Bool), (iidBondLabels d).real (cyl (mergeB p.1 p.2)) = 1) := by
    intro σ σExt cyl
    have hm : ∀ η : B → Bool, MeasurableSet (cyl η) :=
      fun η => (iidBondLabels_ampSignBonds_cyl β hβ r hr B σExt η).1
    have hdisj : Pairwise fun η₁ η₂ : B → Bool => Disjoint (cyl η₁) (cyl η₂) :=
      fun _ _ hne => Set.disjoint_left.mpr fun _ h1 h2 => hne (h1.symm.trans h2)
    let BadPairs : Finset ((E_in → Bool) × (E_out → Bool)) :=
      Finset.univ.filter (fun p => BadOut p.2 ∧ CompOut σExt p.2)
    refine ⟨hm, ?_, ?_⟩
    · rw [← Finset.sum_filter]
      change (∑ p ∈ BadPairs, (iidBondLabels d).real (cyl (mergeB p.1 p.2))) ≤ _
      have hdisj_p : Set.Pairwise (BadPairs : Set ((E_in → Bool) × (E_out → Bool)))
          (fun (p₁ p₂ : (E_in → Bool) × (E_out → Bool)) =>
            Disjoint (cyl (mergeB p₁.1 p₁.2)) (cyl (mergeB p₂.1 p₂.2))) :=
        fun p₁ _ p₂ _ hne => hdisj (fun hEq => hne (mergeEquiv.injective hEq))
      rw [← measureReal_biUnion_finset (μ := iidBondLabels d) hdisj_p (fun p _ => hm _)]
      refine measureReal_mono ?_
      intro l hl
      rcases Set.mem_iUnion₂.mp hl with ⟨p, hp, hlp⟩
      rcases (Finset.mem_filter.mp hp).2 with ⟨hbad, hco⟩
      exact hbad_coex σ p.1 p.2 l hbad hco hlp
    · change (∑ p : (E_in → Bool) × (E_out → Bool),
          (iidBondLabels d).real (cyl (mergeEquiv p))) = 1
      rw [Equiv.sum_comp mergeEquiv (fun η => (iidBondLabels d).real (cyl η)),
        ← measureReal_biUnion_finset (μ := iidBondLabels d)
            (fun η₁ _ η₂ _ h => hdisj h) (fun η _ => hm η)]
      have huniv : (⋃ η ∈ (Finset.univ : Finset (B → Bool)), cyl η) = Set.univ := by
        ext l; simp [cyl]
      rw [huniv, probReal_univ]
  have hwt_cyl : ∀ (σ : Λ → Bool) (η_i : E_in → Bool) (η_o : E_out → Bool),
      isingWeight (internalEdgesSub Λ) (JSub β r Λ) (bdryField β r Λ τ₀) σ *
        (iidBondLabels d).real
          {l | B.restrict (ampSignBonds β r (glueSign Λ σ τ₀) l) = mergeB η_i η_o} =
      CΛ * (Wout η_o * Win η_i) *
        (if CompIn (glueSign Λ σ τ₀) η_i ∧ CompOut (glueSign Λ σ τ₀) η_o then 1 else 0) := by
    intro σ η_i η_o
    unfold isingWeight
    rw [isingEnergy_eq_sum_touchingBonds,
      (iidBondLabels_ampSignBonds_cyl β hβ r hr B (glueSign Λ σ τ₀) (mergeB η_i η_o)).2]
    change CΛ * (∏ b : B, wb b.1 (mergeB η_i η_o b)) * _ = _
    rw [hWin_out, mul_comm (Win η_i) (Wout η_o)]
    simp only [hcomp_merge]
  have hlhs_le :
      (∑ σ : Λ → Bool, -2 * (isingWeight (internalEdgesSub Λ) (JSub β r Λ) (bdryField β r Λ τ₀) σ *
        (iidBondLabels d).real
          {l | CoexBox Δ Λ (glueSign Λ σ τ₀) (ampSignBonds β r (glueSign Λ σ τ₀) l)})) ≤
      CΛ * ∑ η_o : E_out → Bool,
        if BadOut η_o then
          -2 * ∑ η_i : E_in → Bool, Wout η_o * Win η_i *
            ∑ σ : Λ → Bool,
              (if CompIn (glueSign Λ σ τ₀) η_i ∧ CompOut (glueSign Λ σ τ₀) η_o then (1 : ℝ) else 0)
        else 0 := by
    have hstep1 : ∀ σ : Λ → Bool,
        -2 * (isingWeight (internalEdgesSub Λ) (JSub β r Λ) (bdryField β r Λ τ₀) σ *
          (iidBondLabels d).real
            {l | CoexBox Δ Λ (glueSign Λ σ τ₀) (ampSignBonds β r (glueSign Λ σ τ₀) l)}) ≤
        ∑ p : (E_in → Bool) × (E_out → Bool),
          if BadOut p.2 then
            -2 * (CΛ * (Wout p.2 * Win p.1) *
              (if CompIn (glueSign Λ σ τ₀) p.1 ∧ CompOut (glueSign Λ σ τ₀) p.2 then 1 else 0))
          else 0 := by
      intro σ
      have h1 := (hσ_cyl σ).2.1
      have hw_pos := (isingWeight_pos (internalEdgesSub Λ) (JSub β r Λ) (bdryField β r Λ τ₀) σ).le
      have h2 : -2 * (isingWeight (internalEdgesSub Λ) (JSub β r Λ) (bdryField β r Λ τ₀) σ *
            (iidBondLabels d).real
              {l | CoexBox Δ Λ (glueSign Λ σ τ₀) (ampSignBonds β r (glueSign Λ σ τ₀) l)}) ≤
          -2 * (isingWeight (internalEdgesSub Λ) (JSub β r Λ) (bdryField β r Λ τ₀) σ *
            ∑ p : (E_in → Bool) × (E_out → Bool),
              if BadOut p.2 ∧ CompOut (glueSign Λ σ τ₀) p.2 then
                (iidBondLabels d).real
                  {l | B.restrict (ampSignBonds β r (glueSign Λ σ τ₀) l) = mergeB p.1 p.2}
              else 0) := by
        nlinarith
      refine h2.trans_eq ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hb : BadOut p.2
      · by_cases hc : CompOut (glueSign Λ σ τ₀) p.2
        · rw [ite_eq_left_iff.mpr fun h => (h ⟨hb, hc⟩).elim,
            ite_eq_left_iff.mpr fun h => (h hb).elim, hwt_cyl σ p.1 p.2]
        · rw [ite_eq_right_iff.mpr fun h => (hc h.2).elim,
            ite_eq_left_iff.mpr fun h => (h hb).elim]
          simp [hc]
      · simp [hb]
    refine (Finset.sum_le_sum fun σ _ => hstep1 σ).trans_eq ?_
    rw [Finset.sum_comm, Fintype.sum_prod_type_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun η_o _ => ?_
    by_cases hb : BadOut η_o
    · simp only [hb, ↓reduceIte, Finset.mul_sum]
      exact Finset.sum_congr rfl fun η_i _ => Finset.sum_congr rfl fun σ _ => by ring
    · simp [hb]
  have hrhs_eq :
      (∑ σ : Λ → Bool, isingWeight (internalEdgesSub Λ) (JSub β r Λ) (bdryField β r Λ τ₀) σ *
        (isingSpin (σ ⟨x, hΔΛ hx⟩) * isingSpin (σ ⟨y, hΔΛ hy⟩) - g0)) =
      CΛ * ∑ η_o : E_out → Bool,
        ∑ η_i : E_in → Bool, Wout η_o * Win η_i *
          ∑ σ : Λ → Bool,
            (if CompIn (glueSign Λ σ τ₀) η_i ∧ CompOut (glueSign Λ σ τ₀) η_o then (1 : ℝ) else 0) *
              (isingSpin (σ ⟨x, hΔΛ hx⟩) * isingSpin (σ ⟨y, hΔΛ hy⟩) - g0) := by
    have h1 : ∀ σ : Λ → Bool,
        isingWeight (internalEdgesSub Λ) (JSub β r Λ) (bdryField β r Λ τ₀) σ *
          (isingSpin (σ ⟨x, hΔΛ hx⟩) * isingSpin (σ ⟨y, hΔΛ hy⟩) - g0) =
        ∑ p : (E_in → Bool) × (E_out → Bool),
          (CΛ * (Wout p.2 * Win p.1) *
            (if CompIn (glueSign Λ σ τ₀) p.1 ∧ CompOut (glueSign Λ σ τ₀) p.2 then 1 else 0)) *
            (isingSpin (σ ⟨x, hΔΛ hx⟩) * isingSpin (σ ⟨y, hΔΛ hy⟩) - g0) := by
      intro σ
      conv_lhs =>
        rw [← mul_one (isingWeight _ _ _ σ), ← (hσ_cyl σ).2.2, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hwt_cyl σ p.1 p.2]
    simp_rw [h1]
    rw [Finset.sum_comm, Fintype.sum_prod_type_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun η_o _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun η_i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => by ring
  rw [hrhs_eq]
  refine hlhs_le.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun η_o _ => ?_) hCΛ_pos.le)
  by_cases hb : BadOut η_o
  · simp only [hb, ↓reduceIte]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun η_i _ => ?_
    have hW_nn : 0 ≤ Wout η_o * Win η_i := mul_nonneg (hWout_nn η_o) (hWin_nn η_i)
    have hrew_lhs : -2 * (Wout η_o * Win η_i *
        ∑ σ : Λ → Bool,
          if CompIn (glueSign Λ σ τ₀) η_i ∧ CompOut (glueSign Λ σ τ₀) η_o then (1 : ℝ) else 0) =
        (Wout η_o * Win η_i) * ∑ σ : Λ → Bool,
          (-2) * (if CompIn (glueSign Λ σ τ₀) η_i ∧ CompOut (glueSign Λ σ τ₀) η_o then (1 : ℝ) else 0) := by
      rw [← Finset.mul_sum]; ring
    rw [hrew_lhs]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => ?_) hW_nn
    have hsp_ge : -1 ≤ isingSpin (σ ⟨x, hΔΛ hx⟩) * isingSpin (σ ⟨y, hΔΛ hy⟩) := by
      cases σ ⟨x, hΔΛ hx⟩ <;> cases σ ⟨y, hΔΛ hy⟩ <;> norm_num [isingSpin]
    have hdiff_ge : -2 ≤ isingSpin (σ ⟨x, hΔΛ hx⟩) * isingSpin (σ ⟨y, hΔΛ hy⟩) - g0 := by
      linarith [hg0_bounds.2]
    by_cases hc : CompIn (glueSign Λ σ τ₀) η_i ∧ CompOut (glueSign Λ σ τ₀) η_o
    · rw [ite_eq_left_iff.mpr fun h => (h hc).elim]
      linarith
    · rw [ite_eq_right_iff.mpr fun h => (hc h).elim]
      linarith
  · simp only [hb, ↓reduceIte]
    exact hgood_nonneg η_o hb

private def CoexInBox (v : Spin n) (Δ Λ : Finset (Site d)) : Set (FKSample d n) :=
  {p | (∃ x ∈ Δ, 0 < spinDot v (p.1 x) ∧ ∃ w ∉ Λ, (openBondGraph p.2).Reachable x w) ∧
       (∃ y ∈ Δ, spinDot v (p.1 y) < 0 ∧ ∃ w ∉ Λ, (openBondGraph p.2).Reachable y w)}

private lemma mem_box_iff_linfNorm_le_fk {z : Site d} {L : ℕ} :
    z ∈ box L ↔ linfNorm z ≤ L := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, linfNorm, Finset.sup_le_iff,
    Finset.mem_univ, true_implies]
  refine forall_congr' fun i => ?_
  obtain h1 | h1 := Int.natAbs_eq (z i) <;> omega

private lemma measurableSet_coexInBox (v : Spin n) (Δ Λ : Finset (Site d)) (hΔΛ : Δ ⊆ Λ) :
    MeasurableSet (CoexInBox v Δ Λ) := by
  let B := touchingBonds Λ
  let extB : (B → Bool) → BondConfig d := fun s b => if hb : b ∈ B then s ⟨b, hb⟩ else false
  have hreach_m : ∀ x ∈ Δ,
      MeasurableSet {ω_b : BondConfig d | ∃ w ∉ Λ, (openBondGraph ω_b).Reachable x w} := by
    intro x hx
    have hEq : {ω_b : BondConfig d | ∃ w ∉ Λ, (openBondGraph ω_b).Reachable x w} =
        {ω_b | ∃ w ∉ Λ, (openGraphOnBonds B (extB (B.restrict ω_b))).Reachable x w} := by
      ext ω_b
      have hgr : openGraphOnBonds B (extB (B.restrict ω_b)) = openGraphOnBonds B ω_b := by
        ext a c
        simp only [openGraphOnBonds, extB, Finset.restrict]
        constructor
        · rintro (⟨i, hi, rfl, h1⟩ | ⟨i, hi, rfl, h1⟩)
          · exact Or.inl ⟨i, hi, rfl, by simpa [hi] using h1⟩
          · exact Or.inr ⟨i, hi, rfl, by simpa [hi] using h1⟩
        · rintro (⟨i, hi, rfl, h1⟩ | ⟨i, hi, rfl, h1⟩)
          · exact Or.inl ⟨i, hi, rfl, by simpa [hi] using h1⟩
          · exact Or.inr ⟨i, hi, rfl, by simpa [hi] using h1⟩
      simp only [Set.mem_ofPred_eq, hgr]
      exact reachable_out_iff_touchingBonds Λ ω_b (hΔΛ hx)
    rw [hEq]
    exact measurableSet_finite_bond_pred B
      (fun s => ∃ w ∉ Λ, (openGraphOnBonds B (extB s)).Reachable x w)
  have hpos_m : MeasurableSet {p : FKSample d n |
      ∃ x ∈ Δ, 0 < spinDot v (p.1 x) ∧ ∃ w ∉ Λ, (openBondGraph p.2).Reachable x w} := by
    have hEq : {p : FKSample d n |
        ∃ x ∈ Δ, 0 < spinDot v (p.1 x) ∧ ∃ w ∉ Λ, (openBondGraph p.2).Reachable x w} =
        ⋃ x ∈ Δ, ({p : FKSample d n | 0 < spinDot v (p.1 x)} ∩
          {p : FKSample d n | ∃ w ∉ Λ, (openBondGraph p.2).Reachable x w}) := by
      ext p; simp [and_left_comm]
    rw [hEq]
    exact Δ.measurableSet_biUnion fun x hx =>
      (measurableSet_lt measurable_const
        (continuous_spinDot.comp (continuous_const.prodMk
          ((continuous_apply x).comp continuous_fst))).measurable).inter
        (measurable_snd (hreach_m x hx))
  have hneg_m : MeasurableSet {p : FKSample d n |
      ∃ y ∈ Δ, spinDot v (p.1 y) < 0 ∧ ∃ w ∉ Λ, (openBondGraph p.2).Reachable y w} := by
    have hEq : {p : FKSample d n |
        ∃ y ∈ Δ, spinDot v (p.1 y) < 0 ∧ ∃ w ∉ Λ, (openBondGraph p.2).Reachable y w} =
        ⋃ y ∈ Δ, ({p : FKSample d n | spinDot v (p.1 y) < 0} ∩
          {p : FKSample d n | ∃ w ∉ Λ, (openBondGraph p.2).Reachable y w}) := by
      ext p; simp [and_left_comm]
    rw [hEq]
    exact Δ.measurableSet_biUnion fun y hy =>
      (measurableSet_lt
        (continuous_spinDot.comp (continuous_const.prodMk
          ((continuous_apply y).comp continuous_fst))).measurable measurable_const).inter
        (measurable_snd (hreach_m y hy))
  exact hpos_m.inter hneg_m

private lemma iInter_coexInBox_eq_coexIn (v : Spin n) (Δ : Finset (Site d)) (L₀ : ℕ) :
    (⋂ L : ℕ, CoexInBox v Δ (box (L₀ + L + 1))) = CoexIn v Δ := by
  ext p
  simp only [Set.mem_iInter, CoexInBox, CoexIn, Set.mem_ofPred_eq, oppositePair]
  constructor
  · intro hall
    have hex_pos : ∃ x ∈ Δ, InInfiniteCluster p.2 x ∧ 0 < spinDot v (p.1 x) := by
      by_contra hnone
      have hfin : ∀ x ∈ Δ.filter (fun x => 0 < spinDot v (p.1 x)),
          (openCluster p.2 x).Finite := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxΔ, hpos⟩
        by_contra hinf
        exact hnone ⟨x, hxΔ, hinf, hpos⟩
      have hu_fin : (⋃ x ∈ Δ.filter (fun x => 0 < spinDot v (p.1 x)),
          openCluster p.2 x).Finite :=
        (Δ.filter _).finite_toSet.biUnion fun x hx => hfin x hx
      let L : ℕ := hu_fin.toFinset.sup linfNorm
      rcases (hall L).1 with ⟨x, hxΔ, hpos, w, hw_out, hreach⟩
      have hw_mem : w ∈ hu_fin.toFinset :=
        hu_fin.mem_toFinset.mpr
          (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hxΔ, hpos⟩) hreach)
      have hw_le : linfNorm w ≤ L := Finset.le_sup (f := linfNorm) hw_mem
      exact hw_out (mem_box_iff_linfNorm_le_fk.mpr (by omega))
    have hex_neg : ∃ y ∈ Δ, InInfiniteCluster p.2 y ∧ spinDot v (p.1 y) < 0 := by
      by_contra hnone
      have hfin : ∀ y ∈ Δ.filter (fun y => spinDot v (p.1 y) < 0),
          (openCluster p.2 y).Finite := by
        intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hyΔ, hneg⟩
        by_contra hinf
        exact hnone ⟨y, hyΔ, hinf, hneg⟩
      have hu_fin : (⋃ y ∈ Δ.filter (fun y => spinDot v (p.1 y) < 0),
          openCluster p.2 y).Finite :=
        (Δ.filter _).finite_toSet.biUnion fun y hy => hfin y hy
      let L : ℕ := hu_fin.toFinset.sup linfNorm
      rcases (hall L).2 with ⟨y, hyΔ, hneg, w, hw_out, hreach⟩
      have hw_mem : w ∈ hu_fin.toFinset :=
        hu_fin.mem_toFinset.mpr
          (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hyΔ, hneg⟩) hreach)
      have hw_le : linfNorm w ≤ L := Finset.le_sup (f := linfNorm) hw_mem
      exact hw_out (mem_box_iff_linfNorm_le_fk.mpr (by omega))
    rcases hex_pos with ⟨x, hxΔ, hx_inf, hx_pos⟩
    rcases hex_neg with ⟨y, hyΔ, hy_inf, hy_neg⟩
    exact ⟨x, hxΔ, y, hyΔ, hx_inf, hx_pos, hy_inf, hy_neg⟩
  · rintro ⟨x, hxΔ, y, hyΔ, hx_inf, hx_pos, hy_inf, hy_neg⟩ L
    have hout : ∀ z : Site d, InInfiniteCluster p.2 z →
        ∃ w ∉ box (L₀ + L + 1), (openBondGraph p.2).Reachable z w := by
      intro z hz
      have hnot : ¬ openCluster p.2 z ⊆ ((box (d := d) (L₀ + L + 1) : Finset (Site d)) : Set (Site d)) :=
        fun hsub => hz ((box (d := d) (L₀ + L + 1)).finite_toSet.subset hsub)
      rcases Set.not_subset.mp hnot with ⟨w, hw_cl, hw_out⟩
      exact ⟨w, hw_out, hw_cl⟩
    exact ⟨⟨x, hxΔ, hx_pos, hout x hx_inf⟩, ⟨y, hyΔ, hy_neg, hout y hy_inf⟩⟩

private lemma coexInBox_tendsto_coexIn (β : ℝ) (η : Measure (Config d n))
    [IsProbabilityMeasure η] (v : Spin n) (Δ : Finset (Site d))
    (L₀ : ℕ) (hΔ : Δ ⊆ box L₀) :
    Tendsto (fun L : ℕ => (fkLaw β η v).real (CoexInBox v Δ (box (L₀ + L + 1))))
      atTop (𝓝 ((fkLaw β η v).real (CoexIn v Δ))) := by
  have : IsProbabilityMeasure (fkLaw β η v) := isProb_map_far (measurable_fkPair β v)
  have hbox_sub : ∀ {a b : ℕ}, a ≤ b → (box a : Finset (Site d)) ⊆ box b := by
    intro a b hab z hz
    exact mem_box_iff_linfNorm_le_fk.mpr ((mem_box_iff_linfNorm_le_fk.mp hz).trans hab)
  have hant : Antitone (fun L : ℕ => CoexInBox v Δ (box (L₀ + L + 1))) := by
    intro L₁ L₂ h12 p ⟨⟨x, hx, hxp, wx, hwx, hrx⟩, ⟨y, hy, hyn, wy, hwy, hry⟩⟩
    have hsub : box (L₀ + L₁ + 1) ⊆ box (L₀ + L₂ + 1) := hbox_sub (by omega)
    exact ⟨⟨x, hx, hxp, wx, fun h => hwx (hsub h), hrx⟩,
           ⟨y, hy, hyn, wy, fun h => hwy (hsub h), hry⟩⟩
  have hm : ∀ L : ℕ, MeasurableSet (CoexInBox v Δ (box (L₀ + L + 1))) := fun L =>
    measurableSet_coexInBox v Δ _ (hΔ.trans (hbox_sub (by omega)))
  have ht := tendsto_measure_iInter_atTop (μ := fkLaw β η v)
    (fun L => (hm L).nullMeasurableSet) hant ⟨0, measure_ne_top _ _⟩
  rw [iInter_coexInBox_eq_coexIn] at ht
  exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp ht

private lemma ae_iidBondLabels_finset_nonneg (B : Finset (LatticeBond d)) :
    ∀ᵐ l ∂(iidBondLabels d), ∀ b ∈ B, 0 ≤ l b := by
  rw [Filter.eventually_all_finset]
  intro b _
  rw [ae_iff]
  have hEq : {l : BondLabels d | ¬ 0 ≤ l b} =
      Set.pi ({b} : Finset (LatticeBond d)) (fun _ => Set.Iio (0 : ℝ)) := by
    ext l; simp
  rw [hEq]
  unfold iidBondLabels
  rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_Iio), Finset.prod_singleton]
  rw [Measure.restrict_apply measurableSet_Iio]
  have hempty : Set.Iio (0 : ℝ) ∩ Set.Icc 0 1 = ∅ := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_empty_iff_false,
      iff_false]; intro ⟨h1, h2, _⟩; linarith
  rw [hempty, measure_empty]

end FiniteEdgeRandomCluster

/-! ## Part 2: Pinned-Amplitude Conditional Law, Sign-Flip Resampling, and FK Correlation Bound -/

section PinnedAmplitudeLaw

variable {d n : ℕ}

private def e0Spin (n : ℕ) [NeZero n] : Spin n :=
  stdSpin 0

private lemma spinDot_e0Spin [NeZero n] (s : Spin n) :
    spinDot (e0Spin n) s = (s : Vec n) 0 :=
  spinDot_stdSpin 0 s

private def flip0Fun {n : ℕ} (v : Vec n) : Vec n :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm (fun k => if k.val = 0 then -v k else v k)

private def flip0Iso (n : ℕ) : Vec n ≃ₗᵢ[ℝ] Vec n where
  toFun := flip0Fun
  invFun := flip0Fun
  map_add' x y := by
    ext k
    change (if k.val = 0 then -(x k + y k) else x k + y k) =
      (if k.val = 0 then -x k else x k) + (if k.val = 0 then -y k else y k)
    split_ifs <;> ring
  map_smul' c x := by
    ext k
    change (if k.val = 0 then -(c * x k) else c * x k) = c * (if k.val = 0 then -x k else x k)
    split_ifs <;> ring
  left_inv x := by
    ext k
    change (if k.val = 0 then -(if k.val = 0 then -x k else x k)
      else (if k.val = 0 then -x k else x k)) = x k
    split_ifs <;> ring
  right_inv x := by
    ext k
    change (if k.val = 0 then -(if k.val = 0 then -x k else x k)
      else (if k.val = 0 then -x k else x k)) = x k
    split_ifs <;> ring
  norm_map' x := by
    change ‖flip0Fun x‖ = ‖x‖
    have hsq : ‖flip0Fun x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun k _ => ?_
      change ‖if k.val = 0 then -x k else x k‖ ^ 2 = ‖x k‖ ^ 2
      split_ifs <;> simp [Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (flip0Fun x), norm_nonneg x]

private def flipSpinBool {n : ℕ} (b : Bool) (s : Spin n) : Spin n :=
  if b then rotateSpin (flip0Iso n) s else s

private lemma flipSpinBool_apply {n : ℕ} (b : Bool) (s : Spin n) (k : Fin n) :
    (flipSpinBool b s : Vec n) k =
      if k.val = 0 then xorSpin b * (s : Vec n) k else (s : Vec n) k := by
  cases b
  · simp [flipSpinBool, xorSpin]
  · dsimp [flipSpinBool, rotateSpin, flip0Iso, flip0Fun, xorSpin]
    change (if k.val = 0 then -(s : Vec n) k else (s : Vec n) k) = _
    split_ifs <;> ring

private lemma flipSpinBool_flipSpinBool {n : ℕ} (b₁ b₂ : Bool) (s : Spin n) :
    flipSpinBool b₁ (flipSpinBool b₂ s) = flipSpinBool (xor b₁ b₂) s := by
  apply Subtype.ext; ext k
  rw [flipSpinBool_apply, flipSpinBool_apply, flipSpinBool_apply]
  split_ifs
  · rw [xorSpin_xor, mul_assoc]
  · rfl

private lemma spinDot_e0_flipSpinBool [NeZero n] (b : Bool) (s : Spin n) :
    spinDot (e0Spin n) (flipSpinBool b s) = xorSpin b * spinDot (e0Spin n) s := by
  rw [spinDot_e0Spin, spinDot_e0Spin, flipSpinBool_apply]
  simp

private lemma spinDot_flipSpinBool_trans_eq [NeZero n] (b₁ b₂ : Bool) (s t : Spin n) :
    spinDot (flipSpinBool b₁ s) (flipSpinBool b₂ t) -
        spinDot (e0Spin n) (flipSpinBool b₁ s) * spinDot (e0Spin n) (flipSpinBool b₂ t) =
      spinDot s t - spinDot (e0Spin n) s * spinDot (e0Spin n) t := by
  let k₀ : Fin n := 0
  have hexp : ∀ u v : Spin n,
      spinDot u v - spinDot (e0Spin n) u * spinDot (e0Spin n) v =
        ∑ k ∈ Finset.univ.erase k₀, (u : Vec n) k * (v : Vec n) k := by
    intro u v
    rw [spinDot_e0Spin, spinDot_e0Spin]
    unfold spinDot
    rw [PiLp.inner_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)]
    simp [k₀, mul_comm]
  rw [hexp, hexp]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk0 : k.val ≠ 0 := by
    intro h
    apply Finset.ne_of_mem_erase hk
    apply Fin.ext
    simpa [k₀] using h
  rw [flipSpinBool_apply, flipSpinBool_apply]
  simp [hk0]

private def flipOn (Λ : Finset (Site d)) (b : Λ → Bool) (ω : Config d n) : Config d n :=
  fun z => if hz : z ∈ Λ then flipSpinBool (b ⟨z, hz⟩) (ω z) else ω z

private lemma continuous_flipOn (Λ : Finset (Site d)) (b : Λ → Bool) :
    Continuous (flipOn (d := d) (n := n) Λ b) := by
  refine continuous_pi fun z => ?_
  unfold flipOn
  by_cases hz : z ∈ Λ
  · simp only [hz, ↓reduceDIte, flipSpinBool]
    by_cases hb : b ⟨z, hz⟩
    · simp only [hb]; exact (continuous_rotateSpin _).comp (continuous_apply z)
    · simp only [hb]; exact continuous_apply z
  · simp only [hz, ↓reduceDIte]; exact continuous_apply z

private lemma flipOn_flipOn (Λ : Finset (Site d)) (b₁ b₂ : Λ → Bool) (ω : Config d n) :
    flipOn Λ b₁ (flipOn Λ b₂ ω) = flipOn Λ (fun x => xor (b₁ x) (b₂ x)) ω := by
  ext z
  unfold flipOn
  by_cases hz : z ∈ Λ
  · simp [hz, flipSpinBool_flipSpinBool]
  · simp [hz]

private lemma flipOn_invol (Λ : Finset (Site d)) (b : Λ → Bool) (ω : Config d n) :
    flipOn Λ b (flipOn Λ b ω) = ω := by
  rw [flipOn_flipOn]
  ext z
  unfold flipOn
  by_cases hz : z ∈ Λ
  · simp [hz, flipSpinBool]
  · simp [hz]

private lemma ampField_flipOn [NeZero n] (Λ : Finset (Site d)) (b : Λ → Bool) (ω : Config d n) :
    ampField (e0Spin n) (flipOn Λ b ω) = ampField (e0Spin n) ω := by
  ext z
  unfold ampField flipOn
  by_cases hz : z ∈ Λ
  · simp only [hz, ↓reduceDIte, spinDot_e0_flipSpinBool, abs_mul]
    have h1 : |xorSpin (b ⟨z, hz⟩)| = 1 := by cases b ⟨z, hz⟩ <;> norm_num [xorSpin]
    rw [h1, one_mul]
  · simp [hz]

private def sign0 [NeZero n] (ω : Config d n) : SignConfig d :=
  fun z => decide (0 ≤ spinDot (e0Spin n) (ω z))

private lemma spinDot_e0_eq_sign0 [NeZero n] (ω : Config d n) (z : Site d) :
    spinDot (e0Spin n) (ω z) = isingSpin (sign0 ω z) * ampField (e0Spin n) ω z := by
  unfold sign0 ampField
  by_cases h : 0 ≤ spinDot (e0Spin n) (ω z)
  · simp [h, isingSpin, abs_of_nonneg h]
  · simp [h, isingSpin, abs_of_neg (lt_of_not_ge h)]

private lemma xorSpin_mul_isingSpin (b s : Bool) :
    xorSpin b * isingSpin s = isingSpin (xor b s) := by
  cases b <;> cases s <;> norm_num [xorSpin, isingSpin]

private lemma spinDot_e0_flipOn [NeZero n] (Λ : Finset (Site d)) (b : Λ → Bool)
    (ω : Config d n) (z : Site d) :
    spinDot (e0Spin n) (flipOn Λ b ω z) =
      isingSpin (glueSign Λ (fun x => xor (b x) (sign0 ω x.1)) (sign0 ω) z) *
        ampField (e0Spin n) ω z := by
  by_cases hz : z ∈ Λ
  · simp only [flipOn, glueSign, hz, ↓reduceDIte, spinDot_e0_flipSpinBool]
    rw [spinDot_e0_eq_sign0 ω z, ← mul_assoc, xorSpin_mul_isingSpin]
  · simp only [flipOn, glueSign, hz, ↓reduceDIte]
    exact spinDot_e0_eq_sign0 ω z

private def transEdgeEnergy [NeZero n] (β : ℝ) (Λ : Finset (Site d)) (ω : Config d n) : ℝ :=
  edgeEnergy β Λ ω -
    β * ∑ e ∈ touchingEdges Λ,
      Sym2.lift ⟨fun u v => spinDot (e0Spin n) (ω u) * spinDot (e0Spin n) (ω v),
        fun _ _ => mul_comm _ _⟩ e

private lemma transEdgeEnergy_flipOn [NeZero n] (β : ℝ) (Λ : Finset (Site d))
    (b : Λ → Bool) (ω : Config d n) :
    transEdgeEnergy β Λ (flipOn Λ b ω) = transEdgeEnergy β Λ ω := by
  unfold transEdgeEnergy edgeEnergy
  rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  induction e using Sym2.ind with
  | _ u v =>
    dsimp only [Sym2.lift_mk]
    let bu : Bool := if hu : u ∈ Λ then b ⟨u, hu⟩ else false
    let bv : Bool := if hv : v ∈ Λ then b ⟨v, hv⟩ else false
    have hfu : flipOn Λ b ω u = flipSpinBool bu (ω u) := by
      dsimp [flipOn, bu]; split_ifs <;> simp [flipSpinBool]
    have hfv : flipOn Λ b ω v = flipSpinBool bv (ω v) := by
      dsimp [flipOn, bv]; split_ifs <;> simp [flipSpinBool]
    rw [hfu, hfv]
    exact spinDot_flipSpinBool_trans_eq bu bv (ω u) (ω v)

private lemma edgeEnergy_flipOn_eq [NeZero n] (β : ℝ) (Λ : Finset (Site d))
    (b : Λ → Bool) (ω : Config d n) :
    edgeEnergy β Λ (flipOn Λ b ω) =
      transEdgeEnergy β Λ ω +
        isingEnergy (internalEdgesSub Λ) (JSub β (ampField (e0Spin n) ω) Λ)
          (bdryField β (ampField (e0Spin n) ω) Λ (sign0 ω))
          (fun x => xor (b x) (sign0 ω x.1)) := by
  have h1 : edgeEnergy β Λ (flipOn Λ b ω) =
      transEdgeEnergy β Λ (flipOn Λ b ω) +
        β * ∑ e ∈ touchingEdges Λ,
          Sym2.lift ⟨fun u v => spinDot (e0Spin n) (flipOn Λ b ω u) *
            spinDot (e0Spin n) (flipOn Λ b ω v), fun _ _ => mul_comm _ _⟩ e := by
    unfold transEdgeEnergy; ring
  rw [h1, transEdgeEnergy_flipOn]
  congr 1
  rw [isingEnergy_eq_sum_touchingBonds, ← image_bondEdgeFar_touchingBonds,
    Finset.sum_image (fun _ _ _ _ h => bondEdgeFar_injective h), Finset.mul_sum]
  refine Finset.sum_congr rfl fun bnd _ => ?_
  dsimp [bondEdgeFar]
  rw [spinDot_e0_flipOn, spinDot_e0_flipOn]
  ring

/-! ### Finite-Volume `D ⊆ Λ` Splitting and DLR Cancellation -/

private def partZ [NeZero n] (β : ℝ) (Λ : Finset (Site d)) (ω : Config d n) : ℝ :=
  ∫ σ : Λ → Spin n, Real.exp (edgeEnergy β Λ (glue Λ σ ω)) ∂(refMeasure Λ n)

private lemma continuous_glue_joint (Λ : Finset (Site d)) :
    Continuous (fun p : Config d n × (Λ → Spin n) => glue Λ p.2 p.1) := by
  refine continuous_pi fun z => ?_
  unfold glue
  by_cases hz : z ∈ Λ
  · simp only [hz, ↓reduceDIte]; exact (continuous_apply (⟨z, hz⟩ : Λ)).comp continuous_snd
  · simp only [hz, ↓reduceDIte]; exact (continuous_apply z).comp continuous_fst

private lemma continuous_edgeEnergy_joint (β : ℝ) (Λ : Finset (Site d)) :
    Continuous (fun p : Config d n × (Λ → Spin n) => edgeEnergy β Λ (glue Λ p.2 p.1)) := by
  refine continuous_const.mul (continuous_finsetSum _ fun e _ => ?_)
  induction e using Sym2.ind with
  | _ u v =>
    exact Continuous.inner
      (continuous_subtype_val.comp ((continuous_apply u).comp (continuous_glue_joint Λ)))
      (continuous_subtype_val.comp ((continuous_apply v).comp (continuous_glue_joint Λ)))

private lemma abs_edgeEnergy_le_card (β : ℝ) (Λ : Finset (Site d)) (ω : Config d n) :
    |edgeEnergy β Λ ω| ≤ |β| * ((touchingEdges Λ).card : ℝ) := by
  unfold edgeEnergy
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc (∑ e ∈ touchingEdges Λ, |Sym2.lift ⟨fun x y => spinDot (ω x) (ω y),
          fun _ _ => spinDot_symm _ _⟩ e|)
      ≤ ∑ _e ∈ touchingEdges Λ, (1 : ℝ) := by
        refine Finset.sum_le_sum fun e _ => ?_
        induction e using Sym2.ind with
        | _ u v => exact abs_spinDot_le_one (ω u) (ω v)
    _ = ((touchingEdges Λ).card : ℝ) := by simp

private lemma partZ_bounds [NeZero n] (β : ℝ) (Λ : Finset (Site d)) (ω : Config d n) :
    Real.exp (-(|β| * ((touchingEdges Λ).card : ℝ))) ≤ partZ β Λ ω ∧
      partZ β Λ ω ≤ Real.exp (|β| * ((touchingEdges Λ).card : ℝ)) := by
  let B := |β| * ((touchingEdges Λ).card : ℝ)
  have hint : Integrable (fun σ : Λ → Spin n => Real.exp (edgeEnergy β Λ (glue Λ σ ω)))
      (refMeasure Λ n) :=
    ((Real.continuous_exp.comp (continuous_edgeEnergy_joint β Λ)).comp
      (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  constructor
  · calc Real.exp (-B) = ∫ _σ, Real.exp (-B) ∂(refMeasure Λ n) := by simp
      _ ≤ partZ β Λ ω := integral_mono (integrable_const _) hint fun σ =>
          Real.exp_le_exp.mpr (abs_le.mp (abs_edgeEnergy_le_card β Λ _)).1
  · calc partZ β Λ ω ≤ ∫ _σ, Real.exp B ∂(refMeasure Λ n) :=
          integral_mono hint (integrable_const _) fun σ =>
            Real.exp_le_exp.mpr (abs_le.mp (abs_edgeEnergy_le_card β Λ _)).2
      _ = Real.exp B := by simp

private lemma partZ_pos [NeZero n] (β : ℝ) (Λ : Finset (Site d)) (ω : Config d n) :
    0 < partZ β Λ ω :=
  lt_of_lt_of_le (Real.exp_pos _) (partZ_bounds β Λ ω).1

private lemma measurable_partZ [NeZero n] (β : ℝ) (Λ : Finset (Site d)) :
    Measurable (partZ (d := d) (n := n) β Λ) :=
  (Real.continuous_exp.comp (continuous_edgeEnergy_joint (d := d) (n := n) β Λ)).stronglyMeasurable.integral_prod_right'.measurable

private lemma glue_glue_self_fk (D : Finset (Site d)) (σ₁ σ₂ : D → Spin n) (ω : Config d n) :
    glue D σ₁ (glue D σ₂ ω) = glue D σ₁ ω := by
  ext z; unfold glue; by_cases hz : z ∈ D <;> simp [hz]

private lemma partZ_glue_self [NeZero n] (β : ℝ) (D : Finset (Site d))
    (σ₀ : D → Spin n) (ω : Config d n) :
    partZ β D (glue D σ₀ ω) = partZ β D ω := by
  unfold partZ
  simp_rw [glue_glue_self_fk]

private lemma integral_tilted_real_fk {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f g : α → ℝ) (hf : Integrable (fun x => Real.exp (f x)) μ) :
    ∫ x, g x ∂(μ.tilted f) = (∫ x, Real.exp (f x) ∂μ)⁻¹ * ∫ x, Real.exp (f x) * g x ∂μ := by
  rw [Measure.tilted, integral_withDensity_eq_integral_toReal_smul₀]
  · have hnn : ∀ x, 0 ≤ Real.exp (f x) / ∫ y, Real.exp (f y) ∂μ :=
      fun _ => div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (Real.exp_pos _).le)
    simp_rw [fun x => ENNReal.toReal_ofReal (hnn x), smul_eq_mul, div_eq_inv_mul,
      mul_comm _ (Real.exp _), mul_assoc]
    rw [← integral_const_mul]
    congr 1; ext x; ring
  · exact (hf.div_const _).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  · exact Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

private lemma isZeroFieldGibbsState_integral_bounded [NeZero n]
    {β : ℝ} {η : Measure (Config d n)} (hG : IsZeroFieldGibbsState β η)
    (Λ : Finset (Site d)) (H : Config d n → ℝ) (hHm : Measurable H)
    (M : ℝ) (hH_bd : ∀ ω, |H ω| ≤ M) :
    ∫ ω, H ω ∂η =
      ∫ ω_outer, (partZ β Λ ω_outer)⁻¹ *
        (∫ σ : Λ → Spin n, Real.exp (edgeEnergy β Λ (glue Λ σ ω_outer)) *
          H (glue Λ σ ω_outer) ∂(refMeasure Λ n)) ∂η := by
  have : IsProbabilityMeasure η := hG.1
  have hmeas_ker := measurable_zeroFieldGibbsKernel (d := d) (n := n) β Λ
  have hbind : η = η.bind (zeroFieldGibbsKernel β Λ) := by
    ext A hA
    rw [Measure.bind_apply hA hmeas_ker.aemeasurable, hG.2 Λ A hA]
  let G : Config d n → ℝ := fun ω => H ω + |M|
  have hG_nn : ∀ ω, 0 ≤ G ω := fun ω => by
    have := (abs_le.mp ((hH_bd ω).trans (le_abs_self M))).1; dsimp [G]; linarith
  have hG_ub : ∀ ω, G ω ≤ 2 * |M| := fun ω => by
    have := (abs_le.mp ((hH_bd ω).trans (le_abs_self M))).2; dsimp [G]; linarith
  have hGm : Measurable G := hHm.add measurable_const
  have hker_G : ∀ ω_outer : Config d n,
      ∫ ω, G ω ∂(zeroFieldGibbsKernel β Λ ω_outer) =
        (partZ β Λ ω_outer)⁻¹ *
          ∫ σ : Λ → Spin n, Real.exp (edgeEnergy β Λ (glue Λ σ ω_outer)) *
            G (glue Λ σ ω_outer) ∂(refMeasure Λ n) := by
    intro ω_outer
    unfold zeroFieldGibbsKernel zeroFieldGibbsInterior
    rw [integral_map (continuous_glue Λ ω_outer).measurable.aemeasurable hGm.aestronglyMeasurable]
    exact integral_tilted_real_fk (refMeasure Λ n)
      (fun σ => edgeEnergy β Λ (glue Λ σ ω_outer))
      (fun σ => G (glue Λ σ ω_outer))
      ((Real.continuous_exp.comp (continuous_edgeEnergy_glue β Λ ω_outer)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
  have houter_G_meas : Measurable (fun ω_outer =>
      ∫ ω, G ω ∂(zeroFieldGibbsKernel β Λ ω_outer)) := by
    simp_rw [hker_G]
    have hjoint : Measurable (fun p : Config d n × (Λ → Spin n) =>
        Real.exp (edgeEnergy β Λ (glue Λ p.2 p.1)) * G (glue Λ p.2 p.1)) :=
      (Real.continuous_exp.comp (continuous_edgeEnergy_joint β Λ)).measurable.mul
        (hGm.comp (continuous_glue_joint Λ).measurable)
    exact (measurable_partZ β Λ).inv.mul
      (StronglyMeasurable.integral_prod_right' hjoint.stronglyMeasurable).measurable
  have houter_G_int : Integrable (fun ω_outer =>
      ∫ ω, G ω ∂(zeroFieldGibbsKernel β Λ ω_outer)) η := by
    refine Integrable.of_bound houter_G_meas.aestronglyMeasurable (2 * |M|)
      (Filter.Eventually.of_forall fun ω_outer => ?_)
    rw [hker_G, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (partZ_pos β Λ ω_outer))]
    have hle : |∫ σ : Λ → Spin n, Real.exp (edgeEnergy β Λ (glue Λ σ ω_outer)) *
        G (glue Λ σ ω_outer) ∂(refMeasure Λ n)| ≤ (2 * |M|) * partZ β Λ ω_outer := by
      have hint1 : Integrable (fun σ : Λ → Spin n => Real.exp (edgeEnergy β Λ (glue Λ σ ω_outer)) *
          G (glue Λ σ ω_outer)) (refMeasure Λ n) :=
        Integrable.of_bound
          (((Real.continuous_exp.comp (continuous_edgeEnergy_glue β Λ ω_outer)).measurable).mul
            (hGm.comp (continuous_glue Λ ω_outer).measurable)).aestronglyMeasurable
          (Real.exp (|β| * ((touchingEdges Λ).card : ℝ)) * (2 * |M|))
          (Filter.Eventually.of_forall fun σ => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hG_nn _)]
            exact mul_le_mul (Real.exp_le_exp.mpr (abs_le.mp (abs_edgeEnergy_le_card β Λ _)).2)
              (hG_ub _) (hG_nn _) (Real.exp_pos _).le)
      have hint2 : Integrable (fun σ : Λ → Spin n =>
          (2 * |M|) * Real.exp (edgeEnergy β Λ (glue Λ σ ω_outer))) (refMeasure Λ n) :=
        (((Real.continuous_exp.comp (continuous_edgeEnergy_glue β Λ ω_outer)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).const_mul (2 * |M|))
      rw [abs_of_nonneg (integral_nonneg fun σ => mul_nonneg (Real.exp_pos _).le (hG_nn _))]
      calc ∫ σ, Real.exp (edgeEnergy β Λ (glue Λ σ ω_outer)) * G (glue Λ σ ω_outer) ∂(refMeasure Λ n)
          ≤ ∫ σ, (2 * |M|) * Real.exp (edgeEnergy β Λ (glue Λ σ ω_outer)) ∂(refMeasure Λ n) :=
            integral_mono hint1 hint2 fun σ => by
              nlinarith [hG_ub (glue Λ σ ω_outer), Real.exp_pos (edgeEnergy β Λ (glue Λ σ ω_outer))]
        _ = (2 * |M|) * partZ β Λ ω_outer := by rw [integral_const_mul]; rfl
    calc (partZ β Λ ω_outer)⁻¹ * |∫ σ, Real.exp (edgeEnergy β Λ (glue Λ σ ω_outer)) *
          G (glue Λ σ ω_outer) ∂(refMeasure Λ n)|
        ≤ (partZ β Λ ω_outer)⁻¹ * ((2 * |M|) * partZ β Λ ω_outer) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (partZ_pos β Λ ω_outer).le)
      _ = 2 * |M| := by field_simp [(partZ_pos β Λ ω_outer).ne']
  have hG_bind_eq : ∫ ω, G ω ∂η = ∫ ω_outer, (∫ ω, G ω ∂(zeroFieldGibbsKernel β Λ ω_outer)) ∂η := by
    conv_lhs => rw [hbind]
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hG_nn) hGm.aestronglyMeasurable,
      Measure.lintegral_bind hmeas_ker.aemeasurable hGm.ennreal_ofReal.aemeasurable]
    have hinner : ∀ ω_outer, ∫⁻ ω, ENNReal.ofReal (G ω) ∂(zeroFieldGibbsKernel β Λ ω_outer) =
        ENNReal.ofReal (∫ ω, G ω ∂(zeroFieldGibbsKernel β Λ ω_outer)) := by
      intro ω_outer
      have : IsProbabilityMeasure (zeroFieldGibbsKernel β Λ ω_outer) := by
        unfold zeroFieldGibbsKernel zeroFieldGibbsInterior
        have hexp_int : Integrable (fun σ : Λ → Spin n =>
            Real.exp (edgeEnergy β Λ (glue Λ σ ω_outer))) (refMeasure Λ n) :=
          (Real.continuous_exp.comp (continuous_edgeEnergy_glue β Λ ω_outer)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have : IsProbabilityMeasure ((refMeasure Λ n).tilted (fun σ => edgeEnergy β Λ (glue Λ σ ω_outer))) :=
          isProbabilityMeasure_tilted hexp_int
        exact isProb_map_far (continuous_glue Λ ω_outer).measurable
      have hintG : Integrable G (zeroFieldGibbsKernel β Λ ω_outer) :=
        Integrable.of_bound hGm.aestronglyMeasurable (2 * |M|)
          (Filter.Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hG_nn ω)]; exact hG_ub ω)
      exact (ofReal_integral_eq_lintegral_ofReal hintG (Filter.Eventually.of_forall hG_nn)).symm
    simp_rw [hinner]
    rw [← ofReal_integral_eq_lintegral_ofReal houter_G_int
      (Filter.Eventually.of_forall fun ω_outer => integral_nonneg hG_nn),
      ENNReal.toReal_ofReal (integral_nonneg fun ω_outer => integral_nonneg hG_nn)]
  have hH_int : Integrable H η :=
    Integrable.of_bound hHm.aestronglyMeasurable |M|
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact (hH_bd ω).trans (le_abs_self M))
  have hlhs : ∫ ω, G ω ∂η = (∫ ω, H ω ∂η) + |M| := by
    dsimp [G]; rw [integral_add hH_int (integrable_const |M|), integral_const]; simp
  have hker_split : ∀ ω_outer,
      ∫ ω, G ω ∂(zeroFieldGibbsKernel β Λ ω_outer) =
        (partZ β Λ ω_outer)⁻¹ *
          (∫ σ : Λ → Spin n, Real.exp (edgeEnergy β Λ (glue Λ σ ω_outer)) *
            H (glue Λ σ ω_outer) ∂(refMeasure Λ n)) + |M| := by
    intro ω_outer
    rw [hker_G]
    have hint1 : Integrable (fun σ : Λ → Spin n =>
        Real.exp (edgeEnergy β Λ (glue Λ σ ω_outer)) * H (glue Λ σ ω_outer)) (refMeasure Λ n) :=
      Integrable.of_bound
        (((Real.continuous_exp.comp (continuous_edgeEnergy_glue β Λ ω_outer)).measurable).mul
          (hHm.comp (continuous_glue Λ ω_outer).measurable)).aestronglyMeasurable
        (Real.exp (|β| * ((touchingEdges Λ).card : ℝ)) * |M|)
        (Filter.Eventually.of_forall fun σ => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul (Real.exp_le_exp.mpr (abs_le.mp (abs_edgeEnergy_le_card β Λ _)).2)
            ((hH_bd _).trans (le_abs_self M)) (abs_nonneg _) (Real.exp_pos _).le)
    have hint2 : Integrable (fun σ : Λ → Spin n =>
        |M| * Real.exp (edgeEnergy β Λ (glue Λ σ ω_outer))) (refMeasure Λ n) :=
      (((Real.continuous_exp.comp (continuous_edgeEnergy_glue β Λ ω_outer)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).const_mul |M|)
    have hpt : (fun σ : Λ → Spin n => Real.exp (edgeEnergy β Λ (glue Λ σ ω_outer)) *
        G (glue Λ σ ω_outer)) =
        fun σ => Real.exp (edgeEnergy β Λ (glue Λ σ ω_outer)) * H (glue Λ σ ω_outer) +
          |M| * Real.exp (edgeEnergy β Λ (glue Λ σ ω_outer)) := by
      ext σ; dsimp [G]; ring
    rw [hpt, integral_add hint1 hint2, integral_const_mul, mul_add]
    congr 1
    change (partZ β Λ ω_outer)⁻¹ * (|M| * partZ β Λ ω_outer) = |M|
    field_simp [(partZ_pos β Λ ω_outer).ne']
  have houter_H_int : Integrable (fun ω_outer =>
      (partZ β Λ ω_outer)⁻¹ *
        ∫ σ : Λ → Spin n, Real.exp (edgeEnergy β Λ (glue Λ σ ω_outer)) *
          H (glue Λ σ ω_outer) ∂(refMeasure Λ n)) η := by
    have heq : (fun ω_outer => (partZ β Λ ω_outer)⁻¹ *
        ∫ σ : Λ → Spin n, Real.exp (edgeEnergy β Λ (glue Λ σ ω_outer)) *
          H (glue Λ σ ω_outer) ∂(refMeasure Λ n)) =
        fun ω_outer => (∫ ω, G ω ∂(zeroFieldGibbsKernel β Λ ω_outer)) - |M| := by
      ext ω_outer; linarith [hker_split ω_outer]
    rw [heq]
    exact houter_G_int.sub (integrable_const |M|)
  simp_rw [hker_split] at hG_bind_eq
  rw [hlhs, integral_add houter_H_int (integrable_const |M|), integral_const] at hG_bind_eq
  simp only [probReal_univ, one_smul] at hG_bind_eq
  linarith

private lemma touchingEdges_subset_fk {D Λ : Finset (Site d)} (h : D ⊆ Λ) :
    touchingEdges D ⊆ touchingEdges Λ := by
  intro e he
  simp only [touchingEdges, Finset.mem_biUnion, Finset.mem_image] at he ⊢
  rcases he with ⟨x, hx, y, hy, rfl⟩
  exact ⟨x, h hx, y, hy, rfl⟩

private lemma not_mem_of_mem_touchingEdges_sdiff_fk {D Λ : Finset (Site d)}
    {e : Sym2 (Site d)} (he : e ∈ touchingEdges Λ \ touchingEdges D) :
    ∀ z ∈ e, z ∉ D := by
  rcases Finset.mem_sdiff.mp he with ⟨heΛ, heD⟩
  simp only [touchingEdges, Finset.mem_biUnion, Finset.mem_image] at heΛ
  rcases heΛ with ⟨x, _, y, hy, rfl⟩
  intro z hz hzD
  rw [Sym2.mem_iff] at hz
  apply heD
  simp only [touchingEdges, Finset.mem_biUnion, Finset.mem_image]
  rcases hz with rfl | rfl
  · exact ⟨z, hzD, y, hy, rfl⟩
  · have hxy : x ∈ nnNeighbors z := by
      rcases mem_nnNeighbors_iff_far.mp hy with ⟨i, rfl | rfl⟩
      · exact mem_nnNeighbors_iff_far.mpr ⟨i, Or.inr (by abel)⟩
      · exact mem_nnNeighbors_iff_far.mpr ⟨i, Or.inl (by abel)⟩
    exact ⟨z, hzD, x, hxy, Sym2.eq_swap⟩

private def restEnergy (β : ℝ) (D Λ : Finset (Site d)) (ω : Config d n) : ℝ :=
  β * ∑ e ∈ touchingEdges Λ \ touchingEdges D,
    Sym2.lift ⟨fun x y => spinDot (ω x) (ω y), fun _ _ => spinDot_symm _ _⟩ e

private lemma edgeEnergy_split_of_subset (β : ℝ) {D Λ : Finset (Site d)} (hDΛ : D ⊆ Λ)
    (σ_D : D → Spin n) (ω_mid : Config d n) :
    edgeEnergy β Λ (glue D σ_D ω_mid) =
      edgeEnergy β D (glue D σ_D ω_mid) + restEnergy β D Λ ω_mid := by
  unfold edgeEnergy restEnergy
  rw [← mul_add]
  congr 1
  have hunion : touchingEdges D ∪ (touchingEdges Λ \ touchingEdges D) = touchingEdges Λ :=
    Finset.union_sdiff_of_subset (touchingEdges_subset_fk hDΛ)
  conv_lhs => rw [← hunion]
  rw [Finset.sum_union Finset.disjoint_sdiff]
  congr 1
  refine Finset.sum_congr rfl fun e he => ?_
  have hnot := not_mem_of_mem_touchingEdges_sdiff_fk he
  induction e using Sym2.ind with
  | _ u v =>
    have hu : u ∉ D := hnot u (Sym2.mem_mk_left u v)
    have hv : v ∉ D := hnot v (Sym2.mem_mk_right u v)
    simp [glue, hu, hv]

private def mergeSpin {D Λ : Finset (Site d)} (_hDΛ : D ⊆ Λ)
    (σ_D : D → Spin n) (σ_out : ↥(Λ \ D) → Spin n) : Λ → Spin n :=
  fun x => if hx : x.1 ∈ D then σ_D ⟨x.1, hx⟩ else σ_out ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩

private lemma glue_mergeSpin {D Λ : Finset (Site d)} (hDΛ : D ⊆ Λ)
    (σ_D : D → Spin n) (σ_out : ↥(Λ \ D) → Spin n) (ω : Config d n) :
    glue Λ (mergeSpin hDΛ σ_D σ_out) ω = glue D σ_D (glue (Λ \ D) σ_out ω) := by
  ext z
  by_cases hzD : z ∈ D
  · have hzΛ : z ∈ Λ := hDΛ hzD
    simp [glue, mergeSpin, hzD, hzΛ]
  · by_cases hzΛ : z ∈ Λ
    · have hzS : z ∈ Λ \ D := Finset.mem_sdiff.mpr ⟨hzΛ, hzD⟩
      simp [glue, mergeSpin, hzD, hzΛ, hzS]
    · have hzS : z ∉ Λ \ D := fun h => hzΛ (Finset.mem_sdiff.mp h).1
      simp [glue, hzD, hzΛ, hzS]

private lemma refMeasure_map_mergeSpin [NeZero n] {D Λ : Finset (Site d)} (hDΛ : D ⊆ Λ) :
    ((refMeasure D n).prod (refMeasure (Λ \ D) n)).map (fun p => mergeSpin hDΛ p.1 p.2) =
      refMeasure Λ n := by
  let M : (D → Spin n) × (↥(Λ \ D) → Spin n) → (Λ → Spin n) := fun p => mergeSpin hDΛ p.1 p.2
  have hMm : Measurable M := by
    refine measurable_pi_iff.mpr fun x => ?_
    dsimp [M, mergeSpin]
    by_cases hx : x.1 ∈ D
    · simp only [hx, ↓reduceDIte]
      exact (measurable_pi_apply (⟨x.1, hx⟩ : D)).comp measurable_fst
    · simp only [hx, ↓reduceDIte]
      exact (measurable_pi_apply (⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩ : ↥(Λ \ D))).comp
        measurable_snd
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hMm (MeasurableSet.univ_pi hs)]
  have hpre : M ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun x : D => s ⟨x.1, hDΛ x.2⟩) ×ˢ
        (Set.univ.pi fun y : ↥(Λ \ D) => s ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) := by
    ext ⟨σ_D, σ_out⟩
    simp only [M, mergeSpin, Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h
      refine ⟨fun x => ?_, fun y => ?_⟩
      · simpa [x.2] using h ⟨x.1, hDΛ x.2⟩
      · have hynot : y.1 ∉ D := (Finset.mem_sdiff.mp y.2).2
        simpa [hynot] using h ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩
    · rintro ⟨h1, h2⟩ x
      by_cases hx : x.1 ∈ D
      · simpa [hx] using h1 ⟨x.1, hx⟩
      · simpa [hx] using h2 ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩
  rw [hpre, Measure.prod_prod, refMeasure, refMeasure, Measure.pi_pi, Measure.pi_pi]
  have hprod : (∏ x : Λ, uniformSpin n (s x)) =
      (∏ x ∈ Λ, uniformSpin n (if hx : x ∈ Λ then s ⟨x, hx⟩ else ∅)) := by
    rw [← Finset.prod_attach Λ]
    exact Finset.prod_congr rfl fun x _ => by simp [x.2]
  have hD : (∏ x : D, uniformSpin n (s ⟨x.1, hDΛ x.2⟩)) =
      ∏ x ∈ D, uniformSpin n (if hx : x ∈ Λ then s ⟨x, hx⟩ else ∅) := by
    rw [← Finset.prod_attach D]
    exact Finset.prod_congr rfl fun x _ => by simp [hDΛ x.2]
  have hS : (∏ y : ↥(Λ \ D), uniformSpin n (s ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩)) =
      ∏ y ∈ Λ \ D, uniformSpin n (if hy : y ∈ Λ then s ⟨y, hy⟩ else ∅) := by
    rw [← Finset.prod_attach (Λ \ D)]
    exact Finset.prod_congr rfl fun y _ => by simp [(Finset.mem_sdiff.mp y.2).1]
  rw [hprod, hD, hS, ← Finset.prod_union Finset.disjoint_sdiff,
    Finset.union_sdiff_of_subset hDΛ]

/-! ### Abstract Pinned-Amplitude Model on `D` -/

private structure PinnedModel (d n : ℕ) [NeZero n] (D : Finset (Site d)) where
  Aux : Type
  instMeas : MeasurableSpace Aux
  auxMeas : Measure Aux
  instProb : IsProbabilityMeasure auxMeas
  mkSpin : (D → ℝ) → Aux → (D → Spin n)
  meas_mkSpin_at : ∀ r : D → ℝ, Measurable (mkSpin r)
  amp_mkSpin : ∀ (r : D → ℝ) (a : Aux) (x : D),
    |spinDot (e0Spin n) (mkSpin r a x)| = idClamp (r x)
  flipAux : (D → Bool) → Aux → Aux
  meas_flipAux : ∀ b : D → Bool, Measurable (flipAux b)
  map_flipAux : ∀ b : D → Bool, auxMeas.map (flipAux b) = auxMeas
  mkSpin_flipAux : ∀ (b : D → Bool) (r : D → ℝ) (a : Aux) (x : D),
    mkSpin r (flipAux b a) x = flipSpinBool (b x) (mkSpin r a x)

attribute [instance] PinnedModel.instMeas PinnedModel.instProb

private def pinnedPhi [NeZero n] {D : Finset (Site d)} (M : PinnedModel d n D)
    (r : D → ℝ) (p : Config d n × M.Aux) : Config d n :=
  glue D (M.mkSpin r p.2) p.1

private lemma measurable_pinnedPhi [NeZero n] {D : Finset (Site d)} (M : PinnedModel d n D)
    (r : D → ℝ) : Measurable (pinnedPhi M r) := by
  refine measurable_pi_iff.mpr fun z => ?_
  unfold pinnedPhi glue
  by_cases hz : z ∈ D
  · simp only [hz, ↓reduceDIte]
    exact ((measurable_pi_apply (⟨z, hz⟩ : D)).comp (M.meas_mkSpin_at r)).comp measurable_snd
  · simp only [hz, ↓reduceDIte]
    exact (measurable_pi_apply z).comp measurable_fst

private def pinnedKernelWeight [NeZero n] {D : Finset (Site d)} (M : PinnedModel d n D)
    (β : ℝ) (r : D → ℝ) (p : Config d n × M.Aux) : ℝ :=
  (partZ β D p.1)⁻¹ * Real.exp (edgeEnergy β D (pinnedPhi M r p))

private lemma measurable_pinnedKernelWeight [NeZero n] {D : Finset (Site d)}
    (M : PinnedModel d n D) (β : ℝ) (r : D → ℝ) :
    Measurable (pinnedKernelWeight M β r) := by
  unfold pinnedKernelWeight
  have hE : Measurable (fun ω : Config d n => edgeEnergy β D ω) :=
    (continuous_edgeEnergy β D).measurable
  exact ((measurable_partZ β D).inv.comp measurable_fst).mul
    (Real.continuous_exp.measurable.comp (hE.comp (measurable_pinnedPhi M r)))

private lemma pinnedKernelWeight_bounds [NeZero n] {D : Finset (Site d)}
    (M : PinnedModel d n D) (β : ℝ) (r : D → ℝ) (p : Config d n × M.Aux) :
    let B := |β| * ((touchingEdges D).card : ℝ)
    Real.exp (-2 * B) ≤ pinnedKernelWeight M β r p ∧
      pinnedKernelWeight M β r p ≤ Real.exp (2 * B) := by
  intro B
  unfold pinnedKernelWeight
  have hZ := partZ_bounds β D p.1
  have hE := abs_le.mp (abs_edgeEnergy_le_card β D (pinnedPhi M r p))
  have hZ_pos := partZ_pos β D p.1
  constructor
  · calc Real.exp (-2 * B) = (Real.exp B)⁻¹ * Real.exp (-B) := by
          rw [← Real.exp_neg]; rw [← Real.exp_add]; congr 1; ring
      _ ≤ (partZ β D p.1)⁻¹ * Real.exp (edgeEnergy β D (pinnedPhi M r p)) :=
          mul_le_mul (inv_anti₀ hZ_pos hZ.2) (Real.exp_le_exp.mpr hE.1)
            (Real.exp_pos _).le (inv_nonneg.mpr hZ_pos.le)
  · calc (partZ β D p.1)⁻¹ * Real.exp (edgeEnergy β D (pinnedPhi M r p))
        ≤ (Real.exp (-B))⁻¹ * Real.exp B :=
          mul_le_mul (inv_anti₀ (Real.exp_pos _) hZ.1) (Real.exp_le_exp.mpr hE.2)
            (Real.exp_pos _).le (inv_nonneg.mpr (Real.exp_pos _).le)
      _ = Real.exp (2 * B) := by
          rw [← Real.exp_neg, neg_neg, ← Real.exp_add]; congr 1; ring

private def pinnedDensity [NeZero n] {D : Finset (Site d)} (M : PinnedModel d n D)
    (β : ℝ) (η : Measure (Config d n)) (r : D → ℝ) : ℝ :=
  ∫ p, pinnedKernelWeight M β r p ∂(η.prod M.auxMeas)

private lemma pinnedDensity_pos [NeZero n] {D : Finset (Site d)} (M : PinnedModel d n D)
    (β : ℝ) (η : Measure (Config d n)) [IsProbabilityMeasure η] (r : D → ℝ) :
    0 < pinnedDensity M β η r := by
  let B := |β| * ((touchingEdges D).card : ℝ)
  have hint : Integrable (pinnedKernelWeight M β r) (η.prod M.auxMeas) :=
    Integrable.of_bound (measurable_pinnedKernelWeight M β r).aestronglyMeasurable
      (Real.exp (2 * B))
      (Filter.Eventually.of_forall fun p => by
        have hb := pinnedKernelWeight_bounds M β r p
        have hnn : 0 ≤ pinnedKernelWeight M β r p := (Real.exp_pos _).le.trans hb.1
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]; exact hb.2)
  calc 0 < Real.exp (-2 * B) := Real.exp_pos _
    _ = ∫ _p, Real.exp (-2 * B) ∂(η.prod M.auxMeas) := by simp
    _ ≤ pinnedDensity M β η r :=
        integral_mono (integrable_const _) hint fun p => (pinnedKernelWeight_bounds M β r p).1

private def pinnedMeasure [NeZero n] {D : Finset (Site d)} (M : PinnedModel d n D)
    (β : ℝ) (η : Measure (Config d n)) (r : D → ℝ) : Measure (Config d n) :=
  (((η.prod M.auxMeas).withDensity
    (fun p => ENNReal.ofReal ((pinnedDensity M β η r)⁻¹ * pinnedKernelWeight M β r p)))).map
    (pinnedPhi M r)

private lemma integral_pinnedMeasure_bounded [NeZero n] {D : Finset (Site d)}
    (M : PinnedModel d n D) (β : ℝ) (η : Measure (Config d n)) [IsProbabilityMeasure η]
    (r : D → ℝ) (F : Config d n → ℝ) (hFm : Measurable F) (BF : ℝ) (_hF_bd : ∀ ω, |F ω| ≤ BF) :
    ∫ ω', F ω' ∂(pinnedMeasure M β η r) =
      (pinnedDensity M β η r)⁻¹ *
        ∫ p, pinnedKernelWeight M β r p * F (pinnedPhi M r p) ∂(η.prod M.auxMeas) := by
  let B := |β| * ((touchingEdges D).card : ℝ)
  let W := pinnedDensity M β η r
  have hW_pos := pinnedDensity_pos M β η r
  let ρ : Config d n × M.Aux → ℝ := fun p => W⁻¹ * pinnedKernelWeight M β r p
  have hρm : Measurable ρ := measurable_const.mul (measurable_pinnedKernelWeight M β r)
  have hρ_nn : ∀ p, 0 ≤ ρ p := fun p =>
    mul_nonneg (inv_nonneg.mpr hW_pos.le)
      ((Real.exp_pos _).le.trans (pinnedKernelWeight_bounds M β r p).1)
  have hρ_bd : ∀ p, ρ p ≤ W⁻¹ * Real.exp (2 * B) := fun p =>
    mul_le_mul_of_nonneg_left (pinnedKernelWeight_bounds M β r p).2 (inv_nonneg.mpr hW_pos.le)
  have hρ_lt_top : ∀ᵐ p ∂(η.prod M.auxMeas), ENNReal.ofReal (ρ p) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  let Q := (η.prod M.auxMeas).withDensity (fun p => ENNReal.ofReal (ρ p))
  have hQ_univ : Q Set.univ = 1 := by
    have hρ_int : Integrable ρ (η.prod M.auxMeas) :=
      Integrable.of_bound hρm.aestronglyMeasurable (W⁻¹ * Real.exp (2 * B))
        (Filter.Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hρ_nn p)]; exact hρ_bd p)
    dsimp [Q]
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hρ_int (Filter.Eventually.of_forall hρ_nn)]
    dsimp [ρ]
    rw [integral_const_mul]
    change ENNReal.ofReal (W⁻¹ * W) = 1
    rw [inv_mul_cancel₀ hW_pos.ne', ENNReal.ofReal_one]
  have : IsProbabilityMeasure Q := ⟨hQ_univ⟩
  unfold pinnedMeasure
  change ∫ ω', F ω' ∂(Q.map (pinnedPhi M r)) = _
  rw [integral_map (measurable_pinnedPhi M r).aemeasurable hFm.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hρm.ennreal_ofReal hρ_lt_top]
  simp_rw [smul_eq_mul, ENNReal.toReal_ofReal (hρ_nn _)]
  dsimp [ρ, W]
  simp_rw [mul_assoc]
  rw [integral_const_mul]

private lemma isProbabilityMeasure_pinnedMeasure [NeZero n] {D : Finset (Site d)}
    (M : PinnedModel d n D) (β : ℝ) (η : Measure (Config d n)) [IsProbabilityMeasure η]
    (r : D → ℝ) : IsProbabilityMeasure (pinnedMeasure M β η r) := by
  let B := |β| * ((touchingEdges D).card : ℝ)
  let W := pinnedDensity M β η r
  have hW_pos := pinnedDensity_pos M β η r
  let ρ : Config d n × M.Aux → ℝ := fun p => W⁻¹ * pinnedKernelWeight M β r p
  have hρm : Measurable ρ := measurable_const.mul (measurable_pinnedKernelWeight M β r)
  have hρ_nn : ∀ p, 0 ≤ ρ p := fun p =>
    mul_nonneg (inv_nonneg.mpr hW_pos.le)
      ((Real.exp_pos _).le.trans (pinnedKernelWeight_bounds M β r p).1)
  have hρ_bd : ∀ p, ρ p ≤ W⁻¹ * Real.exp (2 * B) := fun p =>
    mul_le_mul_of_nonneg_left (pinnedKernelWeight_bounds M β r p).2 (inv_nonneg.mpr hW_pos.le)
  let Q := (η.prod M.auxMeas).withDensity (fun p => ENNReal.ofReal (ρ p))
  have hQ_univ : Q Set.univ = 1 := by
    have hρ_int : Integrable ρ (η.prod M.auxMeas) :=
      Integrable.of_bound hρm.aestronglyMeasurable (W⁻¹ * Real.exp (2 * B))
        (Filter.Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hρ_nn p)]; exact hρ_bd p)
    dsimp [Q]
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hρ_int (Filter.Eventually.of_forall hρ_nn)]
    dsimp [ρ]
    rw [integral_const_mul]
    change ENNReal.ofReal (W⁻¹ * W) = 1
    rw [inv_mul_cancel₀ hW_pos.ne', ENNReal.ofReal_one]
  have : IsProbabilityMeasure Q := ⟨hQ_univ⟩
  exact isProb_map_far (measurable_pinnedPhi M r)

set_option maxHeartbeats 800000 in
private lemma pinnedMeasure_flipOn_quasi [NeZero n] {D : Finset (Site d)}
    (M : PinnedModel d n D) (β : ℝ) {η : Measure (Config d n)} (hG : IsZeroFieldGibbsState β η)
    (r : D → ℝ) {Λ : Finset (Site d)} (hDΛ : D ⊆ Λ) (b : Λ → Bool)
    (G : Config d n → ℝ) (hGm : Measurable G) (BG : ℝ) (hG_bd : ∀ ω, |G ω| ≤ BG) :
    ∫ ω', G ω' ∂(pinnedMeasure M β η r) =
      ∫ ω', Real.exp (edgeEnergy β Λ (flipOn Λ b ω') - edgeEnergy β Λ ω') *
        G (flipOn Λ b ω') ∂(pinnedMeasure M β η r) := by
  have : IsProbabilityMeasure η := hG.1
  let BΛ := |β| * ((touchingEdges Λ).card : ℝ)
  let BD := |β| * ((touchingEdges D).card : ℝ)
  let G₂ : Config d n → ℝ := fun ω' =>
    Real.exp (edgeEnergy β Λ (flipOn Λ b ω') - edgeEnergy β Λ ω') * G (flipOn Λ b ω')
  have hEΛ_m : Measurable (fun ω : Config d n => edgeEnergy β Λ ω) :=
    (continuous_edgeEnergy β Λ).measurable
  have hG₂m : Measurable G₂ :=
    (Real.continuous_exp.measurable.comp
      ((hEΛ_m.comp (continuous_flipOn Λ b).measurable).sub hEΛ_m)).mul
      (hGm.comp (continuous_flipOn Λ b).measurable)
  have hG₂_bd : ∀ ω, |G₂ ω| ≤ Real.exp (2 * BΛ) * |BG| := fun ω => by
    dsimp [G₂]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 := abs_le.mp (abs_edgeEnergy_le_card β Λ (flipOn Λ b ω))
    have h2 := abs_le.mp (abs_edgeEnergy_le_card β Λ ω)
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith))
      ((hG_bd _).trans (le_abs_self _)) (abs_nonneg _) (Real.exp_pos _).le
  have hΛ_repr : ∀ (F : Config d n → ℝ), Measurable F → ∀ BF : ℝ, (∀ ω, |F ω| ≤ BF) →
      ∫ ω', F ω' ∂(pinnedMeasure M β η r) =
        (pinnedDensity M β η r)⁻¹ *
          ∫ ω_outer, (partZ β Λ ω_outer)⁻¹ *
            (∫ q : (↥(Λ \ D) → Spin n) × M.Aux,
              Real.exp (edgeEnergy β Λ (glue D (M.mkSpin r q.2) (glue (Λ \ D) q.1 ω_outer))) *
                F (glue D (M.mkSpin r q.2) (glue (Λ \ D) q.1 ω_outer))
              ∂((refMeasure (Λ \ D) n).prod M.auxMeas)) ∂η := by
    intro F hFm BF hF_bd
    rw [integral_pinnedMeasure_bounded M β η r F hFm BF hF_bd]
    congr 1
    have hint_prod : Integrable (fun p : Config d n × M.Aux =>
        pinnedKernelWeight M β r p * F (pinnedPhi M r p)) (η.prod M.auxMeas) :=
      Integrable.of_bound
        ((measurable_pinnedKernelWeight M β r).mul
          (hFm.comp (measurable_pinnedPhi M r))).aestronglyMeasurable
        (Real.exp (2 * BD) * |BF|)
        (Filter.Eventually.of_forall fun p => by
          have hb := pinnedKernelWeight_bounds M β r p
          have hnn : 0 ≤ pinnedKernelWeight M β r p := (Real.exp_pos _).le.trans hb.1
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
          exact mul_le_mul hb.2 ((hF_bd _).trans (le_abs_self _)) (abs_nonneg _) (Real.exp_pos _).le)
    rw [integral_prod _ hint_prod]
    let H : Config d n → ℝ := fun ω_ext =>
      ∫ a : M.Aux, pinnedKernelWeight M β r (ω_ext, a) * F (pinnedPhi M r (ω_ext, a)) ∂M.auxMeas
    have hHm : Measurable H :=
      (StronglyMeasurable.integral_prod_right'
        ((measurable_pinnedKernelWeight M β r).mul
          (hFm.comp (measurable_pinnedPhi M r))).stronglyMeasurable).measurable
    have hH_bd : ∀ ω_ext, |H ω_ext| ≤ Real.exp (2 * BD) * |BF| := fun ω_ext => by
      dsimp [H]
      have hint_a : Integrable (fun a : M.Aux =>
          pinnedKernelWeight M β r (ω_ext, a) * F (pinnedPhi M r (ω_ext, a))) M.auxMeas :=
        Integrable.of_bound
          (((measurable_pinnedKernelWeight M β r).mul
            (hFm.comp (measurable_pinnedPhi M r))).comp
            (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          (Real.exp (2 * BD) * |BF|)
          (Filter.Eventually.of_forall fun a => by
            have hb := pinnedKernelWeight_bounds M β r (ω_ext, a)
            have hnn : 0 ≤ pinnedKernelWeight M β r (ω_ext, a) := (Real.exp_pos _).le.trans hb.1
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
            exact mul_le_mul hb.2 ((hF_bd _).trans (le_abs_self _)) (abs_nonneg _) (Real.exp_pos _).le)
      refine abs_integral_le_integral_abs.trans ?_
      calc ∫ a, |pinnedKernelWeight M β r (ω_ext, a) * F (pinnedPhi M r (ω_ext, a))| ∂M.auxMeas
          ≤ ∫ _a, (Real.exp (2 * BD) * |BF|) ∂M.auxMeas :=
            integral_mono hint_a.abs (integrable_const _) fun a => by
              have hb := pinnedKernelWeight_bounds M β r (ω_ext, a)
              have hnn : 0 ≤ pinnedKernelWeight M β r (ω_ext, a) := (Real.exp_pos _).le.trans hb.1
              rw [abs_mul, abs_of_nonneg hnn]
              exact mul_le_mul hb.2 ((hF_bd _).trans (le_abs_self _)) (abs_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (2 * BD) * |BF| := by simp
    have hH_D_indep : ∀ (σ_D : D → Spin n) (ω_mid : Config d n),
        H (glue D σ_D ω_mid) = H ω_mid := by
      intro σ_D ω_mid
      dsimp [H, pinnedKernelWeight, pinnedPhi]
      simp_rw [partZ_glue_self, glue_glue_self_fk]
    change ∫ ω_ext, H ω_ext ∂η = _
    rw [isZeroFieldGibbsState_integral_bounded hG Λ H hHm _ hH_bd]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω_outer => ?_)
    dsimp only
    congr 1
    have hmerge_m : Measurable (fun p : (D → Spin n) × (↥(Λ \ D) → Spin n) =>
        mergeSpin hDΛ p.1 p.2) := by
      refine measurable_pi_iff.mpr fun x => ?_
      dsimp [mergeSpin]
      by_cases hx : x.1 ∈ D
      · simp only [hx, ↓reduceDIte]
        exact (measurable_pi_apply (⟨x.1, hx⟩ : D)).comp measurable_fst
      · simp only [hx, ↓reduceDIte]
        exact (measurable_pi_apply (⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩ : ↥(Λ \ D))).comp
          measurable_snd
    have hintegrand_m : Measurable (fun σ : Λ → Spin n =>
        Real.exp (edgeEnergy β Λ (glue Λ σ ω_outer)) * H (glue Λ σ ω_outer)) :=
      (Real.continuous_exp.comp (continuous_edgeEnergy_glue β Λ ω_outer)).measurable.mul
        (hHm.comp (continuous_glue Λ ω_outer).measurable)
    rw [← refMeasure_map_mergeSpin hDΛ,
      integral_map hmerge_m.aemeasurable hintegrand_m.aestronglyMeasurable]
    have hint_split : Integrable (fun p : (D → Spin n) × (↥(Λ \ D) → Spin n) =>
        Real.exp (edgeEnergy β Λ (glue Λ (mergeSpin hDΛ p.1 p.2) ω_outer)) *
          H (glue Λ (mergeSpin hDΛ p.1 p.2) ω_outer))
        ((refMeasure D n).prod (refMeasure (Λ \ D) n)) :=
      Integrable.of_bound (hintegrand_m.comp hmerge_m).aestronglyMeasurable
        (Real.exp BΛ * (Real.exp (2 * BD) * |BF|))
        (Filter.Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul (Real.exp_le_exp.mpr (abs_le.mp (abs_edgeEnergy_le_card β Λ _)).2)
            (hH_bd _) (abs_nonneg _) (Real.exp_pos _).le)
    rw [integral_prod_symm _ hint_split]
    have hmid_eq : ∀ σ_out : ↥(Λ \ D) → Spin n,
        (∫ σ_D : D → Spin n,
          Real.exp (edgeEnergy β Λ (glue Λ (mergeSpin hDΛ σ_D σ_out) ω_outer)) *
            H (glue Λ (mergeSpin hDΛ σ_D σ_out) ω_outer) ∂(refMeasure D n)) =
        ∫ a : M.Aux,
          Real.exp (edgeEnergy β Λ (glue D (M.mkSpin r a) (glue (Λ \ D) σ_out ω_outer))) *
            F (glue D (M.mkSpin r a) (glue (Λ \ D) σ_out ω_outer)) ∂M.auxMeas := by
      intro σ_out
      let ω_mid := glue (Λ \ D) σ_out ω_outer
      simp_rw [glue_mergeSpin hDΛ, hH_D_indep, edgeEnergy_split_of_subset β hDΛ, Real.exp_add]
      have hfactor : (fun σ_D : D → Spin n =>
          (Real.exp (edgeEnergy β D (glue D σ_D ω_mid)) * Real.exp (restEnergy β D Λ ω_mid)) *
            H ω_mid) =
          fun σ_D => (Real.exp (restEnergy β D Λ ω_mid) * H ω_mid) *
            Real.exp (edgeEnergy β D (glue D σ_D ω_mid)) := by
        ext σ_D; ring
      rw [hfactor, integral_const_mul]
      change (Real.exp (restEnergy β D Λ ω_mid) * H ω_mid) * partZ β D ω_mid = _
      dsimp [H, pinnedKernelWeight, pinnedPhi]
      have hZD_ne := (partZ_pos β D ω_mid).ne'
      have ha_int : Integrable (fun a : M.Aux =>
          (partZ β D ω_mid)⁻¹ * Real.exp (edgeEnergy β D (glue D (M.mkSpin r a) ω_mid)) *
            F (glue D (M.mkSpin r a) ω_mid)) M.auxMeas :=
        Integrable.of_bound
          (((measurable_pinnedKernelWeight M β r).mul
            (hFm.comp (measurable_pinnedPhi M r))).comp
            (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          (Real.exp (2 * BD) * |BF|)
          (Filter.Eventually.of_forall fun a => by
            have hb := pinnedKernelWeight_bounds M β r (ω_mid, a)
            have hnn : 0 ≤ (partZ β D ω_mid)⁻¹ *
                Real.exp (edgeEnergy β D (glue D (M.mkSpin r a) ω_mid)) :=
              (Real.exp_pos _).le.trans hb.1
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
            exact mul_le_mul hb.2 ((hF_bd _).trans (le_abs_self _)) (abs_nonneg _) (Real.exp_pos _).le)
      have hpull : (Real.exp (restEnergy β D Λ ω_mid) *
          ∫ a : M.Aux, (partZ β D ω_mid)⁻¹ *
            Real.exp (edgeEnergy β D (glue D (M.mkSpin r a) ω_mid)) *
              F (glue D (M.mkSpin r a) ω_mid) ∂M.auxMeas) * partZ β D ω_mid =
          (Real.exp (restEnergy β D Λ ω_mid) * partZ β D ω_mid) *
            ∫ a : M.Aux, (partZ β D ω_mid)⁻¹ *
              Real.exp (edgeEnergy β D (glue D (M.mkSpin r a) ω_mid)) *
                F (glue D (M.mkSpin r a) ω_mid) ∂M.auxMeas := by ring
      rw [hpull, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
      dsimp only [ω_mid]
      have hcancel : partZ β D (glue (Λ \ D) σ_out ω_outer) *
          (partZ β D (glue (Λ \ D) σ_out ω_outer))⁻¹ = 1 :=
        mul_inv_cancel₀ hZD_ne
      linear_combination
        Real.exp (restEnergy β D Λ (glue (Λ \ D) σ_out ω_outer)) *
          Real.exp (edgeEnergy β D (glue D (M.mkSpin r a) (glue (Λ \ D) σ_out ω_outer))) *
            F (glue D (M.mkSpin r a) (glue (Λ \ D) σ_out ω_outer)) * hcancel
    simp_rw [hmid_eq]
    have hq_m : Measurable (fun q : (↥(Λ \ D) → Spin n) × M.Aux =>
        glue D (M.mkSpin r q.2) (glue (Λ \ D) q.1 ω_outer)) := by
      refine measurable_pi_iff.mpr fun z => ?_
      by_cases hzD : z ∈ D
      · simp only [glue, hzD, ↓reduceDIte]
        exact ((measurable_pi_apply (⟨z, hzD⟩ : D)).comp (M.meas_mkSpin_at r)).comp measurable_snd
      · by_cases hzS : z ∈ Λ \ D
        · simp only [glue, hzD, hzS, ↓reduceDIte]
          exact (measurable_pi_apply (⟨z, hzS⟩ : ↥(Λ \ D))).comp measurable_fst
        · simp only [glue, hzD, hzS, ↓reduceDIte]
          exact measurable_const
    have hq_int : Integrable (fun q : (↥(Λ \ D) → Spin n) × M.Aux =>
        Real.exp (edgeEnergy β Λ (glue D (M.mkSpin r q.2) (glue (Λ \ D) q.1 ω_outer))) *
          F (glue D (M.mkSpin r q.2) (glue (Λ \ D) q.1 ω_outer)))
        ((refMeasure (Λ \ D) n).prod M.auxMeas) :=
      Integrable.of_bound
        ((Real.continuous_exp.measurable.comp (hEΛ_m.comp hq_m)).mul (hFm.comp hq_m)).aestronglyMeasurable
        (Real.exp BΛ * |BF|)
        (Filter.Eventually.of_forall fun q => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul (Real.exp_le_exp.mpr (abs_le.mp (abs_edgeEnergy_le_card β Λ _)).2)
            ((hF_bd _).trans (le_abs_self _)) (abs_nonneg _) (Real.exp_pos _).le)
    exact (integral_prod _ hq_int).symm
  rw [hΛ_repr G hGm BG hG_bd, hΛ_repr G₂ hG₂m _ hG₂_bd]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω_outer => ?_)
  dsimp only
  congr 1
  let bD : D → Bool := fun x => b ⟨x.1, hDΛ x.2⟩
  let flipOut : (↥(Λ \ D) → Spin n) → (↥(Λ \ D) → Spin n) :=
    fun σ_out y => flipSpinBool (b ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) (σ_out y)
  have hflipOut_m : Measurable flipOut := by
    refine measurable_pi_iff.mpr fun y => ?_
    dsimp [flipOut, flipSpinBool]
    by_cases hb : b ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩
    · simp only [hb]; exact (measurable_rotateSpin _).comp (measurable_pi_apply y)
    · simp only [hb]; exact measurable_pi_apply y
  have hflipOut_map : (refMeasure (Λ \ D) n).map flipOut = refMeasure (Λ \ D) n := by
    unfold refMeasure flipOut
    have h1 := Measure.pi_map_pi (μ := fun _ : ↥(Λ \ D) => uniformSpin n)
      (f := fun y : ↥(Λ \ D) => flipSpinBool (b ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩))
      (fun y => by
        cases hb : b ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩
        · exact measurable_id.aemeasurable
        · exact (measurable_rotateSpin _).aemeasurable)
    refine h1.trans ?_
    congr 1; funext y
    cases hb : b ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩
    · exact Measure.map_id
    · exact uniformSpin_map_rotateSpin _
  let T : (↥(Λ \ D) → Spin n) × M.Aux → (↥(Λ \ D) → Spin n) × M.Aux :=
    Prod.map flipOut (M.flipAux bD)
  have hTm : Measurable T := hflipOut_m.prodMap (M.meas_flipAux bD)
  have hTmap : ((refMeasure (Λ \ D) n).prod M.auxMeas).map T =
      (refMeasure (Λ \ D) n).prod M.auxMeas := by
    rw [← map_prod_map_eq _ _ hflipOut_m (M.meas_flipAux bD), hflipOut_map, M.map_flipAux bD]
  have hΨ_T : ∀ q : (↥(Λ \ D) → Spin n) × M.Aux,
      glue D (M.mkSpin r (T q).2) (glue (Λ \ D) (T q).1 ω_outer) =
        flipOn Λ b (glue D (M.mkSpin r q.2) (glue (Λ \ D) q.1 ω_outer)) := by
    intro ⟨σ_out, a⟩
    ext z
    dsimp [T, Prod.map]
    by_cases hzD : z ∈ D
    · have hzΛ : z ∈ Λ := hDΛ hzD
      simp [glue, flipOn, hzD, hzΛ, M.mkSpin_flipAux, bD]
    · by_cases hzΛ : z ∈ Λ
      · have hzS : z ∈ Λ \ D := Finset.mem_sdiff.mpr ⟨hzΛ, hzD⟩
        simp [glue, flipOn, hzD, hzΛ, hzS, flipOut]
      · have hzS : z ∉ Λ \ D := fun h => hzΛ (Finset.mem_sdiff.mp h).1
        simp [glue, flipOn, hzD, hzΛ, hzS]
  have hq_m : Measurable (fun q : (↥(Λ \ D) → Spin n) × M.Aux =>
      glue D (M.mkSpin r q.2) (glue (Λ \ D) q.1 ω_outer)) := by
    refine measurable_pi_iff.mpr fun z => ?_
    by_cases hzD : z ∈ D
    · simp only [glue, hzD, ↓reduceDIte]
      exact ((measurable_pi_apply (⟨z, hzD⟩ : D)).comp (M.meas_mkSpin_at r)).comp measurable_snd
    · by_cases hzS : z ∈ Λ \ D
      · simp only [glue, hzD, hzS, ↓reduceDIte]
        exact (measurable_pi_apply (⟨z, hzS⟩ : ↥(Λ \ D))).comp measurable_fst
      · simp only [glue, hzD, hzS, ↓reduceDIte]
        exact measurable_const
  let lhsFun : (↥(Λ \ D) → Spin n) × M.Aux → ℝ := fun q =>
    Real.exp (edgeEnergy β Λ (glue D (M.mkSpin r q.2) (glue (Λ \ D) q.1 ω_outer))) *
      G (glue D (M.mkSpin r q.2) (glue (Λ \ D) q.1 ω_outer))
  have hlhs_m : Measurable lhsFun :=
    (Real.continuous_exp.measurable.comp (hEΛ_m.comp hq_m)).mul (hGm.comp hq_m)
  change (∫ q, lhsFun q ∂((refMeasure (Λ \ D) n).prod M.auxMeas)) = _
  have hlhs_map : (∫ q, lhsFun q ∂((refMeasure (Λ \ D) n).prod M.auxMeas)) =
      ∫ q, lhsFun (T q) ∂((refMeasure (Λ \ D) n).prod M.auxMeas) := by
    conv_lhs => rw [← hTmap]
    exact integral_map hTm.aemeasurable (by rw [hTmap]; exact hlhs_m.aestronglyMeasurable)
  rw [hlhs_map]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  dsimp [lhsFun, G₂]
  rw [hΨ_T q]
  set ω' := glue D (M.mkSpin r q.2) (glue (Λ \ D) q.1 ω_outer)
  have hexp_prod : Real.exp (edgeEnergy β Λ ω') *
      Real.exp (edgeEnergy β Λ (flipOn Λ b ω') - edgeEnergy β Λ ω') =
      Real.exp (edgeEnergy β Λ (flipOn Λ b ω')) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (edgeEnergy β Λ (flipOn Λ b ω')) * G (flipOn Λ b ω')
      = (Real.exp (edgeEnergy β Λ ω') *
          Real.exp (edgeEnergy β Λ (flipOn Λ b ω') - edgeEnergy β Λ ω')) * G (flipOn Λ b ω') := by
          rw [hexp_prod]
    _ = Real.exp (edgeEnergy β Λ ω') *
          (Real.exp (edgeEnergy β Λ (flipOn Λ b ω') - edgeEnergy β Λ ω') * G (flipOn Λ b ω')) :=
          mul_assoc _ _ _

set_option maxHeartbeats 800000 in
private lemma pinnedMeasure_ising_resample [NeZero n] {D : Finset (Site d)}
    (M : PinnedModel d n D) (β : ℝ) {η : Measure (Config d n)} (hG : IsZeroFieldGibbsState β η)
    (r : D → ℝ) {Λ : Finset (Site d)} (hDΛ : D ⊆ Λ)
    (F : Config d n → ℝ) (hFm : Measurable F) (BF : ℝ) (hF_bd : ∀ ω, |F ω| ≤ BF) :
    ∫ ω', F ω' ∂(pinnedMeasure M β η r) =
      ∫ ω', isingExpect (internalEdgesSub Λ) (JSub β (ampField (e0Spin n) ω') Λ)
        (bdryField β (ampField (e0Spin n) ω') Λ (sign0 ω'))
        (fun σ => F (flipOn Λ (fun x => xor (σ x) (sign0 ω' x.1)) ω'))
      ∂(pinnedMeasure M β η r) := by
  have : IsProbabilityMeasure η := hG.1
  have : IsProbabilityMeasure (pinnedMeasure M β η r) :=
    isProbabilityMeasure_pinnedMeasure M β η r
  let BΛ := |β| * ((touchingEdges Λ).card : ℝ)
  let Zflip : Config d n → ℝ := fun ω' =>
    ∑ b' : Λ → Bool, Real.exp (edgeEnergy β Λ (flipOn Λ b' ω'))
  have hEΛ_m : Measurable (fun ω : Config d n => edgeEnergy β Λ ω) :=
    (continuous_edgeEnergy β Λ).measurable
  have hZflip_m : Measurable Zflip :=
    Finset.measurable_sum (Finset.univ : Finset (Λ → Bool)) fun b' _ =>
      Real.continuous_exp.measurable.comp (hEΛ_m.comp (continuous_flipOn Λ b').measurable)
  have hZflip_pos : ∀ ω', 0 < Zflip ω' := fun ω' =>
    Finset.sum_pos (fun _ _ => Real.exp_pos _)
      ⟨fun _ => false, Finset.mem_univ _⟩
  have hZflip_lb : ∀ ω', Real.exp (-BΛ) ≤ Zflip ω' := fun ω' =>
    calc Real.exp (-BΛ)
        ≤ Real.exp (edgeEnergy β Λ (flipOn Λ (fun _ => false) ω')) :=
          Real.exp_le_exp.mpr (abs_le.mp (abs_edgeEnergy_le_card β Λ _)).1
      _ ≤ Zflip ω' :=
          Finset.single_le_sum
            (f := fun b' : Λ → Bool => Real.exp (edgeEnergy β Λ (flipOn Λ b' ω')))
            (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ (fun _ => false))
  have hZflip_inv : ∀ (b : Λ → Bool) (ω' : Config d n), Zflip (flipOn Λ b ω') = Zflip ω' := by
    intro b ω'
    dsimp [Zflip]
    simp_rw [flipOn_flipOn]
    let eXor : (Λ → Bool) ≃ (Λ → Bool) :=
      { toFun := fun b' x => xor (b' x) (b x)
        invFun := fun b' x => xor (b' x) (b x)
        left_inv := fun b' => funext fun x => by dsimp; cases b' x <;> cases b x <;> rfl
        right_inv := fun b' => funext fun x => by dsimp; cases b' x <;> cases b x <;> rfl }
    exact Equiv.sum_comp eXor (fun b'' => Real.exp (edgeEnergy β Λ (flipOn Λ b'' ω')))
  let term : (Λ → Bool) → Config d n → ℝ := fun b ω' =>
    (Real.exp (edgeEnergy β Λ (flipOn Λ b ω')) / Zflip ω') * F ω'
  have hterm_m : ∀ b, Measurable (term b) := fun b =>
    ((Real.continuous_exp.measurable.comp
      (hEΛ_m.comp (continuous_flipOn Λ b).measurable)).div hZflip_m).mul hFm
  have hterm_bd : ∀ b ω', |term b ω'| ≤ Real.exp (2 * BΛ) * |BF| := fun b ω' => by
    dsimp [term]
    rw [abs_mul, abs_of_pos (div_pos (Real.exp_pos _) (hZflip_pos ω'))]
    have h1 := Real.exp_le_exp.mpr (abs_le.mp (abs_edgeEnergy_le_card β Λ (flipOn Λ b ω'))).2
    have h2 : Real.exp (edgeEnergy β Λ (flipOn Λ b ω')) / Zflip ω' ≤ Real.exp (2 * BΛ) := by
      calc Real.exp (edgeEnergy β Λ (flipOn Λ b ω')) / Zflip ω'
          ≤ Real.exp BΛ / Real.exp (-BΛ) :=
            div_le_div₀ (Real.exp_pos _).le h1 (Real.exp_pos _) (hZflip_lb ω')
        _ = Real.exp (2 * BΛ) := by rw [← Real.exp_sub]; congr 1; ring
    exact mul_le_mul h2 ((hF_bd _).trans (le_abs_self _)) (abs_nonneg _) (Real.exp_pos _).le
  have hterm_int : ∀ b ∈ (Finset.univ : Finset (Λ → Bool)),
      Integrable (term b) (pinnedMeasure M β η r) := fun b _ =>
    Integrable.of_bound (hterm_m b).aestronglyMeasurable (Real.exp (2 * BΛ) * |BF|)
      (Filter.Eventually.of_forall fun ω' => by rw [Real.norm_eq_abs]; exact hterm_bd b ω')
  have hsum_F : F = fun ω' => ∑ b : Λ → Bool, term b ω' := by
    ext ω'
    dsimp [term]
    rw [← Finset.sum_mul, ← Finset.sum_div, div_self (hZflip_pos ω').ne', one_mul]
  have hlhs_sum : ∫ ω', F ω' ∂(pinnedMeasure M β η r) =
      ∑ b : Λ → Bool, ∫ ω', term b ω' ∂(pinnedMeasure M β η r) := by
    conv_lhs => rw [hsum_F]
    exact integral_finsetSum Finset.univ hterm_int
  rw [hlhs_sum]
  have hquasi_b : ∀ b : Λ → Bool,
      ∫ ω', term b ω' ∂(pinnedMeasure M β η r) =
        ∫ ω', (Real.exp (edgeEnergy β Λ (flipOn Λ b ω')) / Zflip ω') *
          F (flipOn Λ b ω') ∂(pinnedMeasure M β η r) := by
    intro b
    rw [pinnedMeasure_flipOn_quasi M β hG r hDΛ b (term b) (hterm_m b) _ (hterm_bd b)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω' => ?_)
    dsimp [term]
    rw [flipOn_invol, hZflip_inv]
    have hexp : Real.exp (edgeEnergy β Λ (flipOn Λ b ω') - edgeEnergy β Λ ω') *
        Real.exp (edgeEnergy β Λ ω') = Real.exp (edgeEnergy β Λ (flipOn Λ b ω')) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (edgeEnergy β Λ (flipOn Λ b ω') - edgeEnergy β Λ ω') *
          (Real.exp (edgeEnergy β Λ ω') / Zflip ω' * F (flipOn Λ b ω'))
        = ((Real.exp (edgeEnergy β Λ (flipOn Λ b ω') - edgeEnergy β Λ ω') *
            Real.exp (edgeEnergy β Λ ω')) / Zflip ω') * F (flipOn Λ b ω') := by ring
      _ = (Real.exp (edgeEnergy β Λ (flipOn Λ b ω')) / Zflip ω') * F (flipOn Λ b ω') := by
          rw [hexp]
  simp_rw [hquasi_b]
  have hrhs_int : ∀ b ∈ (Finset.univ : Finset (Λ → Bool)),
      Integrable (fun ω' => (Real.exp (edgeEnergy β Λ (flipOn Λ b ω')) / Zflip ω') *
        F (flipOn Λ b ω')) (pinnedMeasure M β η r) := fun b _ =>
    Integrable.of_bound
      ((((Real.continuous_exp.measurable.comp
        (hEΛ_m.comp (continuous_flipOn Λ b).measurable)).div hZflip_m)).mul
        (hFm.comp (continuous_flipOn Λ b).measurable)).aestronglyMeasurable
      (Real.exp (2 * BΛ) * |BF|)
      (Filter.Eventually.of_forall fun ω' => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos (Real.exp_pos _) (hZflip_pos ω'))]
        have h1 := Real.exp_le_exp.mpr (abs_le.mp (abs_edgeEnergy_le_card β Λ (flipOn Λ b ω'))).2
        have h2 : Real.exp (edgeEnergy β Λ (flipOn Λ b ω')) / Zflip ω' ≤ Real.exp (2 * BΛ) :=
          (div_le_div₀ (Real.exp_pos _).le h1 (Real.exp_pos _) (hZflip_lb ω')).trans_eq
            (by rw [← Real.exp_sub]; congr 1; ring)
        exact mul_le_mul h2 ((hF_bd _).trans (le_abs_self _)) (abs_nonneg _) (Real.exp_pos _).le)
  rw [← integral_finsetSum Finset.univ hrhs_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω' => ?_)
  -- Reindex `b ↦ σ = fun x => xor (b x) (sign0 ω' x.1)` and cancel `exp (transEdgeEnergy β Λ ω')`
  let sEquiv : (Λ → Bool) ≃ (Λ → Bool) :=
    { toFun := fun b x => xor (b x) (sign0 ω' x.1)
      invFun := fun σ x => xor (σ x) (sign0 ω' x.1)
      left_inv := fun b => funext fun x => by dsimp; cases b x <;> cases sign0 ω' x.1 <;> rfl
      right_inv := fun σ => funext fun x => by dsimp; cases σ x <;> cases sign0 ω' x.1 <;> rfl }
  have hwt_b : ∀ b : Λ → Bool,
      Real.exp (edgeEnergy β Λ (flipOn Λ b ω')) =
        Real.exp (transEdgeEnergy β Λ ω') *
          isingWeight (internalEdgesSub Λ) (JSub β (ampField (e0Spin n) ω') Λ)
            (bdryField β (ampField (e0Spin n) ω') Λ (sign0 ω')) (sEquiv b) := by
    intro b
    rw [edgeEnergy_flipOn_eq, Real.exp_add]; rfl
  have hZ_eq : Zflip ω' = Real.exp (transEdgeEnergy β Λ ω') *
      isingZ (internalEdgesSub Λ) (JSub β (ampField (e0Spin n) ω') Λ)
        (bdryField β (ampField (e0Spin n) ω') Λ (sign0 ω')) := by
    dsimp [Zflip, isingZ]
    simp_rw [hwt_b, ← Finset.mul_sum]
    congr 1
    exact Equiv.sum_comp sEquiv _
  simp_rw [hwt_b, hZ_eq]
  have hct_ne := (Real.exp_pos (transEdgeEnergy β Λ ω')).ne'
  unfold isingExpect
  dsimp only
  change (∑ b : Λ → Bool,
      (Real.exp (transEdgeEnergy β Λ ω') *
        isingWeight (internalEdgesSub Λ) (JSub β (ampField (e0Spin n) ω') Λ)
          (bdryField β (ampField (e0Spin n) ω') Λ (sign0 ω')) (sEquiv b)) /
      (Real.exp (transEdgeEnergy β Λ ω') *
        isingZ (internalEdgesSub Λ) (JSub β (ampField (e0Spin n) ω') Λ)
          (bdryField β (ampField (e0Spin n) ω') Λ (sign0 ω'))) *
      F (flipOn Λ b ω')) =
    (∑ σ : Λ → Bool,
      isingWeight (internalEdgesSub Λ) (JSub β (ampField (e0Spin n) ω') Λ)
        (bdryField β (ampField (e0Spin n) ω') Λ (sign0 ω')) σ *
      F (flipOn Λ (sEquiv.symm σ) ω')) /
    isingZ (internalEdgesSub Λ) (JSub β (ampField (e0Spin n) ω') Λ)
      (bdryField β (ampField (e0Spin n) ω') Λ (sign0 ω'))
  rw [← Equiv.sum_comp sEquiv (fun σ =>
    isingWeight (internalEdgesSub Λ) (JSub β (ampField (e0Spin n) ω') Λ)
      (bdryField β (ampField (e0Spin n) ω') Λ (sign0 ω')) σ *
      F (flipOn Λ (sEquiv.symm σ) ω'))]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sEquiv.symm_apply_apply]
  field_simp [hct_ne, (isingZ_pos (internalEdgesSub Λ) (JSub β (ampField (e0Spin n) ω') Λ)
    (bdryField β (ampField (e0Spin n) ω') Λ (sign0 ω'))).ne']

/-! ### Finite-window error in the lower bound for longitudinal correlations -/

private lemma coexBox_le_fkBonds_flipOn [NeZero n] (β : ℝ) (_hβ : 0 < β)
    (Δ Λ : Finset (Site d)) (hΔΛ : Δ ⊆ Λ)
    (ω : Config d n) (σ : Λ → Bool) :
    let ω'' := flipOn Λ (fun x => xor (σ x) (sign0 ω x.1)) ω
    (iidBondLabels d).real
      {l | CoexBox Δ Λ (glueSign Λ σ (sign0 ω))
        (ampSignBonds β (ampField (e0Spin n) ω) (glueSign Λ σ (sign0 ω)) l)} ≤
    (iidBondLabels d).real
      {l | (ω'', fkBonds β (e0Spin n) ω'' l) ∈ CoexInBox (e0Spin n) Δ Λ} := by
  intro ω''
  let σExt := glueSign Λ σ (sign0 ω)
  let r_ω := ampField (e0Spin n) ω
  let B := touchingBonds Λ
  let N : Set (BondLabels d) := {l | ¬ ∀ b ∈ B, 0 ≤ l b}
  have hN : (iidBondLabels d) N = 0 := by
    have hae := ae_iidBondLabels_finset_nonneg B
    rwa [ae_iff] at hae
  have hdot_ω'' : ∀ z : Site d, spinDot (e0Spin n) (ω'' z) = isingSpin (σExt z) * r_ω z := by
    intro z
    dsimp [ω'', σExt, r_ω]
    rw [spinDot_e0_flipOn]
    have hxor : (fun x : Λ => xor (xor (σ x) (sign0 ω x.1)) (sign0 ω x.1)) = σ := by
      ext x; cases σ x <;> cases sign0 ω x.1 <;> rfl
    rw [hxor]
  have hamp_ω'' : ampField (e0Spin n) ω'' = r_ω := ampField_flipOn Λ _ ω
  have hsub : {l | CoexBox Δ Λ σExt (ampSignBonds β r_ω σExt l)} ⊆
      {l | (ω'', fkBonds β (e0Spin n) ω'' l) ∈ CoexInBox (e0Spin n) Δ Λ} ∪ N := by
    intro l hco
    by_cases hl : ∀ b ∈ B, 0 ≤ l b
    · left
      have hgr_le : openGraphOnBonds B (ampSignBonds β r_ω σExt l) ≤
          openGraphOnBonds B (fkBonds β (e0Spin n) ω'' l) := by
        have hb_imp : ∀ b ∈ B,
            ampSignBonds β r_ω σExt l b = true → fkBonds β (e0Spin n) ω'' l b = true := by
          intro b hbB hop
          simp only [ampSignBonds, decide_eq_true_eq] at hop
          rcases hop with ⟨hs_eq, hl_lt⟩
          have hpos_prod : 0 < r_ω b.1 * r_ω (b.1 + unitStep b.2) := by
            by_contra hnp
            have h0 : r_ω b.1 * r_ω (b.1 + unitStep b.2) = 0 :=
              le_antisymm (not_lt.mp hnp) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            have : -2 * β * r_ω b.1 * r_ω (b.1 + unitStep b.2) = 0 := by
              calc -2 * β * r_ω b.1 * r_ω (b.1 + unitStep b.2)
                  = (-2 * β) * (r_ω b.1 * r_ω (b.1 + unitStep b.2)) := by ring
                _ = 0 := by rw [h0, mul_zero]
            rw [this, Real.exp_zero, sub_self] at hl_lt
            linarith [hl b hbB]
          have hab_pos : 0 < spinDot (e0Spin n) (ω'' b.1) *
              spinDot (e0Spin n) (ω'' (b.1 + unitStep b.2)) := by
            rw [hdot_ω'' b.1, hdot_ω'' (b.1 + unitStep b.2)]
            have hsp : isingSpin (σExt b.1) * isingSpin (σExt (b.1 + unitStep b.2)) = 1 := by
              rw [hs_eq, isingSpin_mul_self]
            calc (isingSpin (σExt b.1) * r_ω b.1) *
                  (isingSpin (σExt (b.1 + unitStep b.2)) * r_ω (b.1 + unitStep b.2))
                = (isingSpin (σExt b.1) * isingSpin (σExt (b.1 + unitStep b.2))) *
                    (r_ω b.1 * r_ω (b.1 + unitStep b.2)) := by ring
              _ = r_ω b.1 * r_ω (b.1 + unitStep b.2) := by rw [hsp, one_mul]
              _ > 0 := hpos_prod
          have ha1 : |spinDot (e0Spin n) (ω'' b.1)| = r_ω b.1 := congrFun hamp_ω'' b.1
          have ha2 : |spinDot (e0Spin n) (ω'' (b.1 + unitStep b.2))| = r_ω (b.1 + unitStep b.2) :=
            congrFun hamp_ω'' (b.1 + unitStep b.2)
          simp only [fkBonds, decide_eq_true_eq]
          rw [ha1, ha2]
          exact ⟨hab_pos, hl_lt⟩
        intro a c hadj
        rcases hadj with ⟨i, hi, rfl, h1⟩ | ⟨i, hi, rfl, h1⟩
        · exact Or.inl ⟨i, hi, rfl, hb_imp (a, i) hi h1⟩
        · exact Or.inr ⟨i, hi, rfl, hb_imp (c, i) hi h1⟩
      have hamp_pos_of_reach : ∀ u ∈ Δ,
          (∃ w ∉ Λ, (openGraphOnBonds B (fkBonds β (e0Spin n) ω'' l)).Reachable u w) →
          0 < r_ω u := by
        intro u hu ⟨w, hw_out, ⟨p⟩⟩
        cases p with
        | nil => exact (hw_out (hΔΛ hu)).elim
        | @cons _ z _ hadj _ =>
          have hne : spinDot (e0Spin n) (ω'' u) ≠ 0 := by
            rcases hadj with ⟨i, _, rfl, hfk⟩ | ⟨i, _, hEq, hfk⟩
            · simp only [fkBonds, decide_eq_true_eq] at hfk
              exact fun h0 => by rw [h0, zero_mul] at hfk; exact lt_irrefl 0 hfk.1
            · simp only [fkBonds, decide_eq_true_eq] at hfk
              rw [← hEq] at hfk
              exact fun h0 => by rw [h0, mul_zero] at hfk; exact lt_irrefl 0 hfk.1
          rw [← congrFun hamp_ω'' u]
          exact abs_pos.mpr hne
      rcases hco with ⟨⟨up, hup, hsp, hreach_p⟩, ⟨um, hum, hsm, hreach_m⟩⟩
      rw [reachable_out_iff_touchingBonds Λ _ (hΔΛ hup)] at hreach_p
      rw [reachable_out_iff_touchingBonds Λ _ (hΔΛ hum)] at hreach_m
      rcases hreach_p with ⟨wp, hwp, hrp⟩
      rcases hreach_m with ⟨wm, hwm, hrm⟩
      have hrp' : ∃ w ∉ Λ, (openGraphOnBonds B (fkBonds β (e0Spin n) ω'' l)).Reachable up w :=
        ⟨wp, hwp, hrp.mono hgr_le⟩
      have hrm' : ∃ w ∉ Λ, (openGraphOnBonds B (fkBonds β (e0Spin n) ω'' l)).Reachable um w :=
        ⟨wm, hwm, hrm.mono hgr_le⟩
      have hap : 0 < r_ω up := hamp_pos_of_reach up hup hrp'
      have ham : 0 < r_ω um := hamp_pos_of_reach um hum hrm'
      have hdot_p : 0 < spinDot (e0Spin n) (ω'' up) := by
        rw [hdot_ω'' up, show σExt up = true from hsp]; simp [isingSpin, hap]
      have hdot_m : spinDot (e0Spin n) (ω'' um) < 0 := by
        rw [hdot_ω'' um, show σExt um = false from hsm]; simp [isingSpin]; linarith
      exact ⟨⟨up, hup, hdot_p, (reachable_out_iff_touchingBonds Λ _ (hΔΛ hup)).mpr hrp'⟩,
             ⟨um, hum, hdot_m, (reachable_out_iff_touchingBonds Λ _ (hΔΛ hum)).mpr hrm'⟩⟩
    · exact Or.inr hl
  have h1 : (iidBondLabels d) {l | CoexBox Δ Λ σExt (ampSignBonds β r_ω σExt l)} ≤
      (iidBondLabels d) {l | (ω'', fkBonds β (e0Spin n) ω'' l) ∈ CoexInBox (e0Spin n) Δ Λ} := by
    calc (iidBondLabels d) {l | CoexBox Δ Λ σExt (ampSignBonds β r_ω σExt l)}
        ≤ (iidBondLabels d) ({l | (ω'', fkBonds β (e0Spin n) ω'' l) ∈
            CoexInBox (e0Spin n) Δ Λ} ∪ N) := measure_mono hsub
      _ ≤ (iidBondLabels d) {l | (ω'', fkBonds β (e0Spin n) ω'' l) ∈
            CoexInBox (e0Spin n) Δ Λ} + (iidBondLabels d) N := measure_union_le _ _
      _ = (iidBondLabels d) {l | (ω'', fkBonds β (e0Spin n) ω'' l) ∈
            CoexInBox (e0Spin n) Δ Λ} := by rw [hN, add_zero]
  exact ENNReal.toReal_mono (measure_ne_top _ _) h1

private lemma pinnedMeasure_long_corr_error [NeZero n] {D : Finset (Site d)}
    (M : PinnedModel d n D) (β : ℝ) (hβ : 0 < β)
    {η : Measure (Config d n)} (hG : IsZeroFieldGibbsState β η)
    (r : D → ℝ) (hr : ∀ x : D, 0 < r x ∧ r x < 1)
    (i : D) (y : Site d) :
    let Δ : Finset (Site d) := insert y D
    let hiΔ : i.1 ∈ Δ := Finset.mem_insert_of_mem i.2
    let hyΔ : y ∈ Δ := Finset.mem_insert_self y D
    (-2) * (fkLaw β (pinnedMeasure M β η r) (e0Spin n)).real (CoexIn (e0Spin n) Δ) ≤ ∫ ω', ((spinDot (e0Spin n) (ω' i.1) / r i) * spinDot (e0Spin n) (ω' y) -
      ampField (e0Spin n) ω' y *
        isingExpect (internalEdgesSub Δ) (JSub β (ampField (e0Spin n) ω') Δ) 0
          (fun σ => isingSpin (σ ⟨i.1, hiΔ⟩) * isingSpin (σ ⟨y, hyΔ⟩)))
      ∂(pinnedMeasure M β η r) := by
  have : IsProbabilityMeasure η := hG.1
  have : IsProbabilityMeasure (pinnedMeasure M β η r) :=
    isProbabilityMeasure_pinnedMeasure M β η r
  intro Δ hiΔ hyΔ
  let g0_fn : Config d n → ℝ := fun ω' =>
    isingExpect (internalEdgesSub Δ) (JSub β (ampField (e0Spin n) ω') Δ) 0
      (fun σ => isingSpin (σ ⟨i.1, hiΔ⟩) * isingSpin (σ ⟨y, hyΔ⟩))
  have hg0_m : Measurable g0_fn := by
    unfold g0_fn isingExpect isingZ isingWeight isingEnergy
    have hE_m : ∀ σ : Δ → Bool, Measurable (fun ω' : Config d n =>
        ∑ e ∈ internalEdgesSub Δ, JSub β (ampField (e0Spin n) ω') Δ e * edgeSpin σ e +
          ∑ v : Δ, (0 : Δ → ℝ) v * isingSpin (σ v)) := by
      intro σ
      refine (Finset.measurable_sum _ fun e _ => ?_).add measurable_const
      induction e using Sym2.ind with
      | _ u v =>
        dsimp [JSub, embeddedCoupling]
        exact ((measurable_const.mul
          (continuous_abs.measurable.comp
            (continuous_spinDot.measurable.comp (measurable_const.prodMk (measurable_pi_apply u.1))))).mul
          (continuous_abs.measurable.comp
            (continuous_spinDot.measurable.comp (measurable_const.prodMk (measurable_pi_apply v.1))))).mul
          measurable_const
    exact (Finset.measurable_sum _ fun σ _ =>
      (Real.continuous_exp.measurable.comp (hE_m σ)).mul measurable_const).div
      (Finset.measurable_sum _ fun σ _ => Real.continuous_exp.measurable.comp (hE_m σ))
  have hg0_bd : ∀ ω', |g0_fn ω'| ≤ 1 := fun ω' => by
    dsimp [g0_fn, isingExpect]
    rw [abs_div, abs_of_pos (isingZ_pos _ _ _)]
    refine (div_le_one (isingZ_pos _ _ _)).mpr ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
    rw [abs_mul, abs_of_pos (isingWeight_pos _ _ _ _)]
    have hsp : |isingSpin (σ ⟨i.1, hiΔ⟩) * isingSpin (σ ⟨y, hyΔ⟩)| ≤ 1 := by
      cases σ ⟨i.1, hiΔ⟩ <;> cases σ ⟨y, hyΔ⟩ <;> norm_num [isingSpin]
    exact mul_le_of_le_one_right (isingWeight_pos _ _ _ _).le hsp
  let F : Config d n → ℝ := fun ω' =>
    (spinDot (e0Spin n) (ω' i.1) / r i) * spinDot (e0Spin n) (ω' y) -
      ampField (e0Spin n) ω' y * g0_fn ω'
  have hFm : Measurable F := by
    have hd_m : ∀ z : Site d, Measurable (fun ω' : Config d n => spinDot (e0Spin n) (ω' z)) :=
      fun z => continuous_spinDot.measurable.comp (measurable_const.prodMk (measurable_pi_apply z))
    exact (((hd_m i.1).div_const (r i)).mul (hd_m y)).sub
      ((continuous_abs.measurable.comp (hd_m y)).mul hg0_m)
  let BF : ℝ := (r i)⁻¹ + 1
  have hF_bd : ∀ ω', |F ω'| ≤ BF := fun ω' => by
    dsimp [F, BF]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_div, abs_of_pos (hr i).1]
      have h1 : |spinDot (e0Spin n) (ω' i.1)| ≤ 1 := abs_spinDot_le_one _ _
      have h2 : |spinDot (e0Spin n) (ω' y)| ≤ 1 := abs_spinDot_le_one _ _
      calc |spinDot (e0Spin n) (ω' i.1)| / r i * |spinDot (e0Spin n) (ω' y)|
          ≤ (1 / r i) * 1 := mul_le_mul
            (div_le_div_of_nonneg_right h1 (hr i).1.le) h2 (abs_nonneg _)
            (div_nonneg zero_le_one (hr i).1.le)
        _ = (r i)⁻¹ := by ring
    · rw [abs_mul]
      calc |ampField (e0Spin n) ω' y| * |g0_fn ω'|
          ≤ 1 * 1 := mul_le_mul
            (by unfold ampField; rw [abs_of_nonneg (abs_nonneg _)]; exact abs_spinDot_le_one _ _)
            (hg0_bd ω') (abs_nonneg _) zero_le_one
        _ = 1 := mul_one 1
  -- On `pinnedMeasure M β η r`, `ampField (e0Spin n) ω' i.1 = r i` a.e.!
  have hae_amp_i : ∀ᵐ ω' ∂(pinnedMeasure M β η r), ampField (e0Spin n) ω' i.1 = r i := by
    have hset_m : MeasurableSet {ω' : Config d n | ampField (e0Spin n) ω' i.1 = r i} :=
      measurableSet_eq_fun
        (continuous_abs.measurable.comp
          (continuous_spinDot.measurable.comp (measurable_const.prodMk (measurable_pi_apply i.1))))
        measurable_const
    rw [ae_iff]
    have hcompl_m : MeasurableSet {ω' : Config d n | ¬ ampField (e0Spin n) ω' i.1 = r i} :=
      hset_m.compl
    unfold pinnedMeasure
    rw [Measure.map_apply (measurable_pinnedPhi M r) hcompl_m]
    have hempty : pinnedPhi M r ⁻¹' {ω' : Config d n | ¬ ampField (e0Spin n) ω' i.1 = r i} = ∅ := by
      ext p
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false, not_not, pinnedPhi, ampField, glue, i.2, ↓reduceDIte, M.amp_mkSpin]
      exact idClamp_eq_of_mem (hr i).1.le (hr i).2.le
    rw [hempty, measure_empty]
  let L₀ : ℕ := Δ.sup linfNorm
  have hΔ_L₀ : Δ ⊆ box L₀ := fun z hz =>
    mem_box_iff_linfNorm_le_fk.mpr (Finset.le_sup (f := linfNorm) hz)
  have hD_Δ : D ⊆ Δ := Finset.subset_insert y D
  -- Bound for every `L : ℕ` using `Λ = box (L₀ + L + 1)`
  have hL_bound : ∀ L : ℕ,
      (-2) * (fkLaw β (pinnedMeasure M β η r) (e0Spin n)).real
        (CoexInBox (e0Spin n) Δ (box (L₀ + L + 1))) ≤
      ∫ ω', F ω' ∂(pinnedMeasure M β η r) := by
    intro L
    let Λ := box (d := d) (L₀ + L + 1)
    have hΔΛ : Δ ⊆ Λ := hΔ_L₀.trans fun z hz =>
      mem_box_iff_linfNorm_le_fk.mpr ((mem_box_iff_linfNorm_le_fk.mp hz).trans (by omega))
    have hDΛ : D ⊆ Λ := hD_Δ.trans hΔΛ
    rw [pinnedMeasure_ising_resample M β hG r hDΛ F hFm BF hF_bd]
    -- Also rewrite `(fkLaw β (pinnedMeasure ...) (e0Spin n)).real (CoexInBox ...)` via resampling
    have hm_box := measurableSet_coexInBox (n := n) (e0Spin n) Δ Λ hΔΛ
    let A_box : Set (Config d n × BondLabels d) :=
      (fun p : Config d n × BondLabels d => (p.1, fkBonds β (e0Spin n) p.1 p.2)) ⁻¹'
        CoexInBox (e0Spin n) Δ Λ
    have hA_box_m : MeasurableSet A_box := hm_box.preimage (measurable_fkPair β (e0Spin n))
    let G_box : Config d n → ℝ := fun ω' => (iidBondLabels d).real (Prod.mk ω' ⁻¹' A_box)
    have hG_box_m : Measurable G_box := by
      have hEq : G_box = fun ω' =>
          (∫⁻ l, A_box.indicator (fun _ => (1 : ℝ≥0∞)) (ω', l) ∂(iidBondLabels d)).toReal := by
        ext ω'
        dsimp [G_box, Measure.real]
        congr 1
        have hsec : (fun l => A_box.indicator (fun _ => (1 : ℝ≥0∞)) (ω', l)) =
            (Prod.mk ω' ⁻¹' A_box).indicator (fun _ => (1 : ℝ≥0∞)) := by
          ext l; by_cases h : (ω', l) ∈ A_box <;> simp [h]
        rw [hsec, lintegral_indicator (hA_box_m.preimage measurable_prodMk_left), setLIntegral_one]
      rw [hEq]
      exact ENNReal.measurable_toReal.comp
        (Measurable.lintegral_prod_right' (measurable_const.indicator hA_box_m))
    have hG_box_bd : ∀ ω', |G_box ω'| ≤ 1 := fun ω' => by
      dsimp [G_box]; rw [abs_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have hfk_eq : (fkLaw β (pinnedMeasure M β η r) (e0Spin n)).real (CoexInBox (e0Spin n) Δ Λ) =
        ∫ ω', G_box ω' ∂(pinnedMeasure M β η r) := by
      unfold fkLaw Measure.real
      rw [Measure.map_apply (measurable_fkPair β (e0Spin n)) hm_box, Measure.prod_apply hA_box_m]
      have hmeas_enn : Measurable (fun ω' => (iidBondLabels d) (Prod.mk ω' ⁻¹' A_box)) := by
        have hEq : (fun ω' => (iidBondLabels d) (Prod.mk ω' ⁻¹' A_box)) =
            fun ω' => ∫⁻ l, A_box.indicator (fun _ => (1 : ℝ≥0∞)) (ω', l) ∂(iidBondLabels d) := by
          ext ω'
          have hsec : (fun l => A_box.indicator (fun _ => (1 : ℝ≥0∞)) (ω', l)) =
              (Prod.mk ω' ⁻¹' A_box).indicator (fun _ => (1 : ℝ≥0∞)) := by
            ext l; by_cases h : (ω', l) ∈ A_box <;> simp [h]
          rw [hsec, lintegral_indicator (hA_box_m.preimage measurable_prodMk_left), setLIntegral_one]
        rw [hEq]
        exact Measurable.lintegral_prod_right' (measurable_const.indicator hA_box_m)
      exact (integral_toReal hmeas_enn.aemeasurable
        (Filter.Eventually.of_forall fun _ => measure_lt_top _ _)).symm
    change (-2) * (fkLaw β (pinnedMeasure M β η r) (e0Spin n)).real (CoexInBox (e0Spin n) Δ Λ) ≤ _
    rw [hfk_eq, pinnedMeasure_ising_resample M β hG r hDΛ G_box hG_box_m 1 hG_box_bd,
      ← integral_const_mul]
    have hising_meas : ∀ (H : Config d n → ℝ), Measurable H →
        Measurable (fun ω' : Config d n =>
          isingExpect (internalEdgesSub Λ) (JSub β (ampField (e0Spin n) ω') Λ)
            (bdryField β (ampField (e0Spin n) ω') Λ (sign0 ω'))
            (fun σ => H (flipOn Λ (fun x => xor (σ x) (sign0 ω' x.1)) ω'))) := by
      intro H hHm
      unfold isingExpect isingZ isingWeight isingEnergy
      have hd_m : ∀ z : Site d, Measurable (fun ω' : Config d n => spinDot (e0Spin n) (ω' z)) :=
        fun z => continuous_spinDot.measurable.comp (measurable_const.prodMk (measurable_pi_apply z))
      have ha_m : ∀ z : Site d, Measurable (fun ω' : Config d n => ampField (e0Spin n) ω' z) :=
        fun z => continuous_abs.measurable.comp (hd_m z)
      have hs_m : ∀ z : Site d, Measurable (fun ω' : Config d n => isingSpin (sign0 ω' z)) := by
        intro z
        have hEq : (fun ω' : Config d n => isingSpin (sign0 ω' z)) =
            fun ω' => if 0 ≤ spinDot (e0Spin n) (ω' z) then (1 : ℝ) else -1 := by
          ext ω'; unfold sign0
          by_cases h : 0 ≤ spinDot (e0Spin n) (ω' z) <;> simp [h, isingSpin]
        rw [hEq]
        exact Measurable.ite (measurableSet_le measurable_const (hd_m z))
          measurable_const measurable_const
      have hH_flip_m : ∀ σ : Λ → Bool, Measurable (fun ω' : Config d n =>
          H (flipOn Λ (fun x => xor (σ x) (sign0 ω' x.1)) ω')) := by
        intro σ
        refine hHm.comp (measurable_pi_iff.mpr fun z => ?_)
        by_cases hz : z ∈ Λ
        · simp only [flipOn, hz, ↓reduceDIte]
          have hEq : (fun ω' : Config d n =>
              flipSpinBool (xor (σ ⟨z, hz⟩) (sign0 ω' z)) (ω' z)) =
              fun ω' => if 0 ≤ spinDot (e0Spin n) (ω' z)
                then flipSpinBool (xor (σ ⟨z, hz⟩) true) (ω' z)
                else flipSpinBool (xor (σ ⟨z, hz⟩) false) (ω' z) := by
            ext ω'; unfold sign0
            by_cases h : 0 ≤ spinDot (e0Spin n) (ω' z) <;> simp [h]
          rw [hEq]
          have hm_b : ∀ b : Bool, Measurable (fun ω' : Config d n => flipSpinBool b (ω' z)) := by
            intro b; cases b
            · exact measurable_pi_apply z
            · exact (measurable_rotateSpin _).comp (measurable_pi_apply z)
          exact Measurable.ite (measurableSet_le measurable_const (hd_m z))
            (hm_b _) (hm_b _)
        · simp only [flipOn, hz, ↓reduceDIte]
          exact measurable_pi_apply z
      have hE_σ_m : ∀ σ : Λ → Bool, Measurable (fun ω' : Config d n =>
          ∑ e ∈ internalEdgesSub Λ, JSub β (ampField (e0Spin n) ω') Λ e * edgeSpin σ e +
            ∑ x : Λ, bdryField β (ampField (e0Spin n) ω') Λ (sign0 ω') x * isingSpin (σ x)) := by
        intro σ
        refine (Finset.measurable_sum _ fun e _ => ?_).add
          (Finset.measurable_sum _ fun x _ => ?_)
        · induction e using Sym2.ind with
          | _ u v =>
            exact (((measurable_const.mul (ha_m u.1)).mul (ha_m v.1)).mul measurable_const)
        · refine (Finset.measurable_sum _ fun w _ => ?_).mul measurable_const
          exact ((measurable_const.mul (ha_m x.1)).mul (ha_m w)).mul (hs_m w)
      exact (Finset.measurable_sum _ fun σ _ =>
        (Real.continuous_exp.measurable.comp (hE_σ_m σ)).mul (hH_flip_m σ)).div
        (Finset.measurable_sum _ fun σ _ => Real.continuous_exp.measurable.comp (hE_σ_m σ))
    have hint_lhs : Integrable (fun ω' : Config d n =>
        (-2) * isingExpect (internalEdgesSub Λ) (JSub β (ampField (e0Spin n) ω') Λ)
          (bdryField β (ampField (e0Spin n) ω') Λ (sign0 ω'))
          (fun σ => G_box (flipOn Λ (fun x => xor (σ x) (sign0 ω' x.1)) ω')))
        (pinnedMeasure M β η r) :=
      Integrable.of_bound ((hising_meas G_box hG_box_m).const_mul (-2)).aestronglyMeasurable 2
        (Filter.Eventually.of_forall fun ω' => by
          rw [Real.norm_eq_abs, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
          unfold isingExpect
          rw [abs_div, abs_of_pos (isingZ_pos _ _ _)]
          have h1 : |∑ σ : Λ → Bool, isingWeight (internalEdgesSub Λ)
              (JSub β (ampField (e0Spin n) ω') Λ)
              (bdryField β (ampField (e0Spin n) ω') Λ (sign0 ω')) σ *
              G_box (flipOn Λ (fun x => xor (σ x) (sign0 ω' x.1)) ω')| ≤
              isingZ (internalEdgesSub Λ) (JSub β (ampField (e0Spin n) ω') Λ)
                (bdryField β (ampField (e0Spin n) ω') Λ (sign0 ω')) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
            rw [abs_mul, abs_of_pos (isingWeight_pos _ _ _ _)]
            exact mul_le_of_le_one_right (isingWeight_pos _ _ _ _).le (hG_box_bd _)
          have h2 : |∑ σ : Λ → Bool, isingWeight (internalEdgesSub Λ)
              (JSub β (ampField (e0Spin n) ω') Λ)
              (bdryField β (ampField (e0Spin n) ω') Λ (sign0 ω')) σ *
              G_box (flipOn Λ (fun x => xor (σ x) (sign0 ω' x.1)) ω')| /
              isingZ (internalEdgesSub Λ) (JSub β (ampField (e0Spin n) ω') Λ)
                (bdryField β (ampField (e0Spin n) ω') Λ (sign0 ω')) ≤ 1 :=
            (div_le_one (isingZ_pos _ _ _)).mpr h1
          linarith)
    have hint_rhs : Integrable (fun ω' : Config d n =>
        isingExpect (internalEdgesSub Λ) (JSub β (ampField (e0Spin n) ω') Λ)
          (bdryField β (ampField (e0Spin n) ω') Λ (sign0 ω'))
          (fun σ => F (flipOn Λ (fun x => xor (σ x) (sign0 ω' x.1)) ω')))
        (pinnedMeasure M β η r) :=
      Integrable.of_bound (hising_meas F hFm).aestronglyMeasurable |BF|
        (Filter.Eventually.of_forall fun ω' => by
          rw [Real.norm_eq_abs]
          unfold isingExpect
          rw [abs_div, abs_of_pos (isingZ_pos _ _ _), div_le_iff₀ (isingZ_pos _ _ _)]
          calc |∑ σ : Λ → Bool, isingWeight (internalEdgesSub Λ)
                (JSub β (ampField (e0Spin n) ω') Λ)
                (bdryField β (ampField (e0Spin n) ω') Λ (sign0 ω')) σ *
                F (flipOn Λ (fun x => xor (σ x) (sign0 ω' x.1)) ω')|
              ≤ ∑ σ : Λ → Bool, isingWeight (internalEdgesSub Λ)
                  (JSub β (ampField (e0Spin n) ω') Λ)
                  (bdryField β (ampField (e0Spin n) ω') Λ (sign0 ω')) σ * |BF| := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
                rw [abs_mul, abs_of_pos (isingWeight_pos _ _ _ _)]
                exact mul_le_mul_of_nonneg_left ((hF_bd _).trans (le_abs_self _))
                  (isingWeight_pos _ _ _ _).le
            _ = |BF| * isingZ (internalEdgesSub Λ) (JSub β (ampField (e0Spin n) ω') Λ)
                  (bdryField β (ampField (e0Spin n) ω') Λ (sign0 ω')) := by
                rw [← Finset.sum_mul, mul_comm]; rfl)
    refine integral_mono_ae hint_lhs hint_rhs ?_
    filter_upwards [hae_amp_i] with ω' hamp_i
    let r_ω := ampField (e0Spin n) ω'
    -- Rewrite `F (flipOn Λ ... ω')` for `ω'` with `r_ω i.1 = r i`
    have hF_σ : ∀ σ : Λ → Bool,
        F (flipOn Λ (fun x => xor (σ x) (sign0 ω' x.1)) ω') =
          r_ω y * (isingSpin (σ ⟨i.1, hΔΛ hiΔ⟩) * isingSpin (σ ⟨y, hΔΛ hyΔ⟩) - g0_fn ω') := by
      intro σ
      let b : Λ → Bool := fun x => xor (σ x) (sign0 ω' x.1)
      have hxor : (fun x : Λ => xor (b x) (sign0 ω' x.1)) = σ := by
        ext x; dsimp [b]; cases σ x <;> cases sign0 ω' x.1 <;> rfl
      have hdot_i : spinDot (e0Spin n) (flipOn Λ b ω' i.1) =
          isingSpin (σ ⟨i.1, hΔΛ hiΔ⟩) * r i := by
        rw [spinDot_e0_flipOn, hxor]
        simp [glueSign, hΔΛ hiΔ, hamp_i]
      have hdot_y : spinDot (e0Spin n) (flipOn Λ b ω' y) =
          isingSpin (σ ⟨y, hΔΛ hyΔ⟩) * r_ω y := by
        rw [spinDot_e0_flipOn, hxor]
        simp [glueSign, hΔΛ hyΔ, r_ω]
      have hg0_flip : g0_fn (flipOn Λ b ω') = g0_fn ω' := by
        dsimp [g0_fn]; rw [ampField_flipOn]
      have hamp_y_flip : ampField (e0Spin n) (flipOn Λ b ω') y = r_ω y :=
        congrFun (ampField_flipOn Λ b ω') y
      dsimp [F]
      change (spinDot (e0Spin n) (flipOn Λ b ω' i.1) / r i) *
          spinDot (e0Spin n) (flipOn Λ b ω' y) -
          ampField (e0Spin n) (flipOn Λ b ω') y * g0_fn (flipOn Λ b ω') = _
      rw [hdot_i, hdot_y, hg0_flip, hamp_y_flip, mul_div_cancel_right₀ _ (hr i).1.ne']
      ring
    simp_rw [hF_σ]
    have hpull_ry : isingExpect (internalEdgesSub Λ) (JSub β r_ω Λ) (bdryField β r_ω Λ (sign0 ω'))
        (fun σ => r_ω y * (isingSpin (σ ⟨i.1, hΔΛ hiΔ⟩) * isingSpin (σ ⟨y, hΔΛ hyΔ⟩) - g0_fn ω')) =
        r_ω y * isingExpect (internalEdgesSub Λ) (JSub β r_ω Λ) (bdryField β r_ω Λ (sign0 ω'))
          (fun σ => isingSpin (σ ⟨i.1, hΔΛ hiΔ⟩) * isingSpin (σ ⟨y, hΔΛ hyΔ⟩) - g0_fn ω') := by
      unfold isingExpect
      simp_rw [← mul_assoc, mul_comm _ (r_ω y), mul_assoc]
      rw [← Finset.mul_sum, mul_div_assoc]
    rw [hpull_ry]
    have hfree_lb := isingExpect_ge_free_sub_two_coexBox β hβ.le r_ω (fun _ => abs_nonneg _)
      Δ Λ hΔΛ i.1 y hiΔ hyΔ (sign0 ω')
    have hry_01 : 0 ≤ r_ω y ∧ r_ω y ≤ 1 := ⟨abs_nonneg _, abs_spinDot_le_one _ _⟩
    have hcoex_nn : 0 ≤ isingExpect (internalEdgesSub Λ) (JSub β r_ω Λ)
        (bdryField β r_ω Λ (sign0 ω'))
        (fun σ => (iidBondLabels d).real
          {l | CoexBox Δ Λ (glueSign Λ σ (sign0 ω'))
            (ampSignBonds β r_ω (glueSign Λ σ (sign0 ω')) l)}) := by
      unfold isingExpect
      exact div_nonneg (Finset.sum_nonneg fun _ _ =>
        mul_nonneg (isingWeight_pos _ _ _ _).le measureReal_nonneg) (isingZ_pos _ _ _).le
    have hcoex_le : isingExpect (internalEdgesSub Λ) (JSub β r_ω Λ)
        (bdryField β r_ω Λ (sign0 ω'))
        (fun σ => (iidBondLabels d).real
          {l | CoexBox Δ Λ (glueSign Λ σ (sign0 ω'))
            (ampSignBonds β r_ω (glueSign Λ σ (sign0 ω')) l)}) ≤
        isingExpect (internalEdgesSub Λ) (JSub β r_ω Λ)
          (bdryField β r_ω Λ (sign0 ω'))
          (fun σ => G_box (flipOn Λ (fun x => xor (σ x) (sign0 ω' x.1)) ω')) := by
      unfold isingExpect
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _ => ?_) (isingZ_pos _ _ _).le
      exact mul_le_mul_of_nonneg_left
        (coexBox_le_fkBonds_flipOn β hβ Δ Λ hΔΛ ω' σ) (isingWeight_pos _ _ _ _).le
    nlinarith [mul_le_mul_of_nonneg_left hfree_lb hry_01.1]
  -- Pass `L → ∞`
  have htend := coexInBox_tendsto_coexIn β (pinnedMeasure M β η r) (e0Spin n) Δ L₀ hΔ_L₀
  exact le_of_tendsto' (htend.const_mul (-2)) hL_bound

private lemma continuous_partZ_window [NeZero n] (β : ℝ) (D : Finset (Site d)) :
    Continuous (partZ (n := n) β D) := by
  let E := fun p : Config d n × (D → Spin n) => Real.exp (edgeEnergy β D (glue D p.2 p.1))
  have hc : Continuous E := Real.continuous_exp.comp (continuous_edgeEnergy_joint _ _)
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact continuous_of_dominated (F := fun s t => E (s,t))
    (fun s => (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun s => Eventually.of_forall fun t => hC (s,t) (Set.mem_univ _))
    (integrable_const C)
    (Eventually.of_forall fun t => hc.comp (continuous_id.prodMk continuous_const))

private lemma continuous_free_test (β : ℝ) (v : Spin n) (Δ : Finset (Site d))
    (f : (Δ → Bool) → ℝ) :
    Continuous (fun s : Config d n =>
      isingExpect (internalEdgesSub Δ) (JSub β (ampField v s) Δ) 0 f) := by
  have ha (x : Site d) : Continuous (fun s : Config d n => ampField v s x) :=
    (continuous_spinDot.comp (continuous_const.prodMk (continuous_apply x))).abs
  have hj (e : Sym2 Δ) : Continuous (fun s : Config d n => JSub β (ampField v s) Δ e) := by
    induction e using Sym2.inductionOn with
    | _ x y => exact (continuous_const.mul (ha x.1)).mul (ha y.1)
  have hw (σ : Δ → Bool) : Continuous (fun s : Config d n =>
      isingWeight (internalEdgesSub Δ) (JSub β (ampField v s) Δ) 0 σ) := by
    unfold isingWeight isingEnergy
    exact Real.continuous_exp.comp
      ((continuous_finsetSum _ (fun e _ => (hj e).mul continuous_const)).add continuous_const)
  unfold isingExpect
  exact (continuous_finsetSum _ fun σ _ => (hw σ).mul continuous_const).div
    (continuous_finsetSum _ fun σ _ => hw σ) (fun _ => (isingZ_pos _ _ _).ne')

private lemma pinned_limit [NeZero n] {D : Finset (Site d)}
    (M : PinnedModel d n D) (β : ℝ) {η : Measure (Config d n)} (hg : IsZeroFieldGibbsState β η)
    (hcoex : Window.Approximable β η (e0Spin n)) (r : D → ℝ)
    (Δ : Finset (Site d)) (F : Config d n → ℝ) (hf : Continuous F)
    (hl : ∀ μ, IsZeroFieldGibbsState β μ →
      -2 * (fkLaw β (pinnedMeasure M β μ r) (e0Spin n)).real (CoexIn (e0Spin n) Δ) ≤
        ∫ s, F s ∂pinnedMeasure M β μ r) :
    0 ≤ ∫ s, F s ∂pinnedMeasure M β η r := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hcont (a : M.Aux) : Continuous (fun s : Config d n => pinnedPhi M r (s,a)) := by
    change Continuous ((fun p : Config d n × (D → Spin n) => glue D p.2 p.1) ∘
      (fun s : Config d n => (s,M.mkSpin r a)))
    exact (continuous_glue_joint D).comp (continuous_id.prodMk continuous_const)
  refine Window.transfer hg hcoex M.auxMeas D Δ (pinnedPhi M r) (measurable_pinnedPhi M r)
    ?_ hcont (pinnedKernelWeight M β r) (measurable_pinnedKernelWeight M β r)
    ?_ (B := Real.exp (2 * (|β| * ((touchingEdges D).card : ℝ)))) ?_
    (fun μ => pinnedDensity M β μ r) (fun _ _ => rfl) ?_
    (fun μ => pinnedMeasure M β μ r) (fun _ _ => rfl) F hf ?_ hl
  · intro p i hi
    simp [pinnedPhi,glue,hi]
  · intro a
    unfold pinnedKernelWeight
    dsimp only
    have hc : Continuous (fun s : Config d n => edgeEnergy β D (pinnedPhi M r (s,a))) :=
      (continuous_edgeEnergy β D).comp (hcont a)
    exact ((continuous_partZ_window (n := n) β D).inv₀
      (fun s => (partZ_pos β D s).ne')).mul (Real.continuous_exp.comp hc)
  · intro p
    exact ⟨(Real.exp_pos _).le.trans (pinnedKernelWeight_bounds M β r p).1,
      (pinnedKernelWeight_bounds M β r p).2⟩
  · intro μ hμ
    have : IsProbabilityMeasure μ := hμ.1
    exact pinnedDensity_pos M β μ r
  · intro μ hμ
    have : IsProbabilityMeasure μ := hμ.1
    exact integral_pinnedMeasure_bounded M β μ r F hf.measurable C
      (fun s => by simpa [Real.norm_eq_abs] using hC s (Set.mem_univ _))

private lemma pinnedMeasure_long_corr_ge_free [NeZero n] {D : Finset (Site d)}
    (M : PinnedModel d n D) (β : ℝ) (hβ : 0 < β)
    {η : Measure (Config d n)} (hG : IsZeroFieldGibbsState β η)
    (hcoex : Window.Approximable β η (e0Spin n))
    (r : D → ℝ) (hr : ∀ x : D, 0 < r x ∧ r x < 1)
    (i : D) (y : Site d) :
    let Δ : Finset (Site d) := insert y D
    let hiΔ : i.1 ∈ Δ := Finset.mem_insert_of_mem i.2
    let hyΔ : y ∈ Δ := Finset.mem_insert_self y D
    0 ≤ ∫ ω', ((spinDot (e0Spin n) (ω' i.1) / r i) * spinDot (e0Spin n) (ω' y) -
      ampField (e0Spin n) ω' y *
        isingExpect (internalEdgesSub Δ) (JSub β (ampField (e0Spin n) ω') Δ) 0
          (fun σ => isingSpin (σ ⟨i.1, hiΔ⟩) * isingSpin (σ ⟨y, hyΔ⟩)))
      ∂(pinnedMeasure M β η r) := by
  intro Δ hiΔ hyΔ
  refine pinned_limit M β hG hcoex r Δ _ ?_ (fun μ hμ =>
    pinnedMeasure_long_corr_error M β hβ hμ r hr i y)
  have hs (x : Site d) : Continuous (fun s : Config d n => spinDot (e0Spin n) (s x)) :=
    continuous_spinDot.comp (continuous_const.prodMk (continuous_apply x))
  exact (((hs i.1).div_const (r i)).mul (hs y)).sub ((hs y).abs.mul
    (continuous_free_test β (e0Spin n) Δ
      (fun σ => isingSpin (σ ⟨i.1, hiΔ⟩) * isingSpin (σ ⟨y, hyΔ⟩))))

end PinnedAmplitudeLaw

end FKProof
end XYHeisenberg
