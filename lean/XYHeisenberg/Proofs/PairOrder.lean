-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.CircleGap
import all XYHeisenberg.Proofs.Sec4EmbeddedIsing
import all XYHeisenberg.Proofs.WindowOrder
import all XYHeisenberg.Proofs.WindowModels

/-! Pinned and free comparisons for a single sign component.  The
second endpoint of an incident bond can be outside the smaller box.
For this case the comparison uses a conditional one-point function. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Classical
open scoped ENNReal
namespace XYHeisenberg.Sampling
variable {d n : ℕ}

variable {β : ℝ} {D L : Finset (Site d)} {x y : Site d} {r s : Site d → ℝ}

def pairMean (β : ℝ) (D : Finset (Site d)) (r : Site d → ℝ) (x y : Site d) :=
  ∫ σ, isingSpin (σ x) * isingSpin (σ y) ∂signGibbsKernel β r D (fun _ => true)

private lemma pair_inside (β : ℝ) (r : Site d → ℝ) (hx : x ∈ D) (hy : y ∈ D) :
    pairMean β D r x y =
    isingExpect (internalEdgesSub D) (JΛ β r D) (plusField β r D)
      (fun σ => edgeSpin σ s(⟨x,hx⟩, ⟨y,hy⟩)) := by
  rw [pairMean, integral_signGibbsKernel_eq_isingExpect, boundaryField_true]
  simp only [glueSign, hx, hy, ↓reduceDIte, edgeSpin_mk]

private lemma pair_outside (β : ℝ) (r : Site d → ℝ) (hx : x ∈ D) (hy : y ∉ D) :
    pairMean β D r x y =
    isingExpect (internalEdgesSub D) (JΛ β r D) (plusField β r D)
      (spinProd {⟨x,hx⟩}) := by
  rw [pairMean, integral_signGibbsKernel_eq_isingExpect, boundaryField_true]
  congr 1
  ext σ
  simp [glueSign, hx, hy, spinProd, isingSpin]

private lemma pair_as_product (hx : x ∈ D) (hne : x ≠ y) :
    ∃ A : Finset D, ∀ (β : ℝ) (r : Site d → ℝ),
      pairMean β D r x y =
        isingExpect (internalEdgesSub D) (JΛ β r D) (plusField β r D) (spinProd A) := by
  by_cases hy : y ∈ D
  · refine ⟨{⟨x,hx⟩,⟨y,hy⟩},fun β r => ?_⟩
    have h : (⟨x,hx⟩ : D) ≠ ⟨y,hy⟩ := fun he => hne (congrArg Subtype.val he)
    rw [pair_inside β r hx hy]
    congr 1
    ext σ
    simp [edgeSpin_mk, spinProd, h]
  · exact ⟨{⟨x,hx⟩},fun β r => pair_outside β r hx hy⟩

lemma pair_nn (hβ : 0 ≤ β) (hr : 0 ≤ r) (hx : x ∈ D) (hne : x ≠ y) :
    0 ≤ pairMean β D r x y := by
  obtain ⟨A,hA⟩ := pair_as_product hx hne
  rw [hA]
  exact ising_griffiths_first _ _ _ (fun e _ => JΛ_nonneg hβ hr D e)
    (plusField_nonneg hβ hr D) A

lemma pair_mono (hβ : 0 ≤ β) (hr : 0 ≤ r) (hrs : r ≤ s) (hx : x ∈ D) (hne : x ≠ y) :
    pairMean β D r x y ≤ pairMean β D s x y := by
  obtain ⟨A,hA⟩ := pair_as_product hx hne
  rw [hA, hA]
  have h (i j : Site d) : β * r i * r j ≤ β * s i * s j :=
    mul_le_mul (mul_le_mul_of_nonneg_left (hrs i) hβ) (hrs j) (hr j)
      (mul_nonneg hβ (hr i |>.trans (hrs i)))
  refine ising_mono_coupling_field _ _ _ _ _ (fun e _ => JΛ_nonneg hβ hr D e) ?_
    (plusField_nonneg hβ hr D) ?_ _
  · exact fun e _ => Sym2.ind (fun i j => h i.1 j.1) e
  · exact fun i => Finset.sum_le_sum fun j _ => h i.1 j

private lemma crossing_bound (hβ : 0 ≤ β) (hr : 0 ≤ r) (hx : x ∈ D) (hy : y ∉ D)
    (τ : SignConfig d) :
    (∫ σ, isingSpin (σ x) * isingSpin (σ y) ∂signGibbsKernel β r D τ) ≤
      pairMean β D r x y := by
  let A : Finset D := {⟨x,hx⟩}
  let E := internalEdgesSub D
  let J := JΛ β r D
  let b := boundaryField β r D τ
  have hJ : ∀ e ∈ E, 0 ≤ J e := fun e _ => JΛ_nonneg hβ hr D e
  have hb := ising_doubled_sign_comparison E J b hJ A
  have hm := ising_mono_coupling_field E J J (fun i => |b i|) (plusField β r D)
    hJ (fun _ _ => le_rfl) (fun _ => abs_nonneg _) (abs_boundaryField_le_plusField hβ hr D τ) A
  rw [integral_signGibbsKernel_eq_isingExpect, pair_outside β r hx hy]
  have he : (fun σ : D → Bool => isingSpin (glueSign D σ τ x) * isingSpin (glueSign D σ τ y)) =
      fun σ => isingSpin (τ y) * spinProd A σ + 0 * spinProd A σ := by
    ext σ; simp [glueSign,hx,hy,A,spinProd,mul_comm]
  rw [he, isingExpect_linear_comb, zero_mul, add_zero]
  refine le_trans (le_abs_self _) ?_
  rw [abs_mul, show |isingSpin (τ y)| = 1 by cases τ y <;> simp [isingSpin], one_mul]
  exact hb.trans hm

lemma pair_pinned (hβ : 0 ≤ β) (hr : 0 ≤ r) (hDL : D ⊆ L) (hx : x ∈ D) (hne : x ≠ y) :
    pairMean β L r x y ≤ pairMean β D r x y := by
  by_cases hy : y ∈ D
  · have hA : ({x,y} : Finset (Site d)) ⊆ D := by
      exact Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
    simpa only [pairMean, signProd, Finset.prod_insert (by simpa using hne : x ∉ ({y} : Finset _)),
      Finset.prod_singleton] using spinProdPlus_antitone_subset hβ hr hA hDL
  · unfold pairMean
    rw [← signGibbsKernel_comp_of_subset β r hDL, integral_signGibbsKernel_eq_isingExpect]
    exact (isingExpect_mono_fn _ _ _ (fun σ => crossing_bound hβ hr hx hy
      (glueSign L σ (fun _ => true)))).trans_eq (isingExpect_const _ _ _ _)

def cut (D : Finset (Site d)) (r : Site d → ℝ) (x : Site d) :=
  if x ∈ D then r x else 0

lemma cut_nn (hr : 0 ≤ r) (D : Finset (Site d)) : 0 ≤ cut D r := by
  intro x
  by_cases hx : x ∈ D
  · simpa [cut,hx] using hr x
  · simp [cut,hx]

private lemma free_fields (β : ℝ) (r : Site d → ℝ) (D : Finset (Site d)) :
    JΛ β (cut D r) D = JΛ β r D ∧ plusField β (cut D r) D = 0 := by
  constructor
  · ext e
    induction e using Sym2.inductionOn with
    | _ i j => simp [JΛ, embeddedCoupling, cut, i.2, j.2]
  · ext i
    exact Finset.sum_eq_zero (fun y hy => by simp [cut,(Finset.mem_filter.mp hy).2])

private lemma free_pair (β : ℝ) (r : Site d → ℝ) (hne : x ≠ y)
    (hA : ({x,y} : Finset (Site d)) ⊆ D) :
    pairMean β D (cut D r) x y =
      isingExpect (internalEdgesSub D) (JΛ β r D) 0
        (spinProd (({x,y} : Finset (Site d)).attach.image (fun i => ⟨i.1,hA i.2⟩))) := by
  rw [pairMean, integral_signGibbsKernel_eq_isingExpect, boundaryField_true,
    (free_fields β r D).1, (free_fields β r D).2]
  congr 1
  ext σ
  simpa [signProd,hne] using signProd_glue_of_subset hA σ (fun _ => true)

lemma pair_free (hβ : 0 ≤ β) (hr : 0 ≤ r) (hDL : D ⊆ L)
    (hx : x ∈ D) (hy : y ∈ D) (hne : x ≠ y) :
    pairMean β D (cut D r) x y ≤ pairMean β L (cut L r) x y := by
  have hA : ({x,y} : Finset (Site d)) ⊆ D := by
    exact Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
  rw [free_pair β r hne hA, free_pair β r hne (hA.trans hDL)]
  exact isingExpect_free_mono_subset hβ hr hA hDL

end XYHeisenberg.Sampling
