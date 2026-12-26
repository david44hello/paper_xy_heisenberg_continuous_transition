-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.PairOrder
import all XYHeisenberg.Proofs.PairOrder
import all XYHeisenberg.Proofs.Sec4EmbeddedIsing
import all XYHeisenberg.Proofs.StrictInteraction
import all XYHeisenberg.Proofs.WindowOrder
import all XYHeisenberg.Proofs.WindowModels

/-! A log derivative comparison for variable lengths. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Classical
open scoped ENNReal
namespace XYHeisenberg.Sampling
variable {d n : ℕ}

variable {β : ℝ} {D L : Finset (Site d)} {x y : Site d} {r s : Site d → ℝ}

def pins (β : ℝ) (D : Finset (Site d)) (r : Site d → ℝ) (i : D) :=
  β * ∑ y ∈ nnNeighbors i.1 \ D, r y

def layerZ (β : ℝ) (D : Finset (Site d)) (r : Site d → ℝ) :=
  componentZ β (D.restrict r) (pins β D r)

lemma layerZ_pos (β : ℝ) (D : Finset (Site d)) (r : Site d → ℝ) :
    0 < layerZ β D r := componentZ_pos ..

lemma restrict_update (D : Finset (Site d)) (r : Site d → ℝ) (i : D) (a : ℝ) :
    D.restrict (Function.update r i.1 a) = Function.update (D.restrict r) i a := by
  ext j
  by_cases h : j = i
  · subst j; simp [Finset.restrict]
  · have h' : j.1 ≠ i.1 := fun hh => h (Subtype.ext hh)
    simp [Finset.restrict,h,h']

lemma pins_update (β : ℝ) (r : Site d → ℝ) (hx : x ∈ D) (a : ℝ) :
    pins β D (Function.update r x a) = pins β D r := by
  ext i
  refine congrArg (β * ·) (Finset.sum_congr rfl fun j hj => ?_)
  exact Function.update_of_ne (fun h : j = x => (Finset.mem_sdiff.mp hj).2 (h.symm ▸ hx)) _ _

def force (β : ℝ) (D : Finset (Site d)) (r : Site d → ℝ) (x : Site d) :=
  ∑ y ∈ nnNeighbors x, r y * (β * pairMean β D r x y)

private lemma layer_ising (β : ℝ) (D : Finset (Site d)) (r : Site d → ℝ) :
    (fun e => β * edgeValProd (D.restrict r) e) = JΛ β r D ∧
    (fun i => pins β D r i * D.restrict r i) = plusField β r D := by
  constructor
  · ext e
    induction e using Sym2.inductionOn with
    | _ i j => simp [JΛ,embeddedCoupling,edgeValProd,Finset.restrict,mul_assoc]
  · ext i
    have he : nnNeighbors i.1 \ D = (nnNeighbors i.1).filter (· ∉ D) := by ext; simp
    rw [pins, he, Finset.mul_sum, Finset.sum_mul, plusField]
    exact Finset.sum_congr rfl fun j _ => by simp only [Finset.restrict]; ring

lemma force_deriv (β : ℝ) (r : Site d → ℝ) (hx : x ∈ D) :
    HasDerivAt (fun t => Real.log (layerZ β D (Function.update r x t)))
      (force β D r x) (r x) := by
  let i : D := ⟨x,hx⟩
  let E := internalEdgesSub D
  let F := isingExpect E (JΛ β r D) (plusField β r D)
  let B := fun e => F (fun σ => edgeSpin σ e)
  let M := F (fun σ => isingSpin (σ i))
  have hd := FKProof.hasDerivAt_log_isingZ_r_field E β (pins β D r) (D.restrict r) i
  have he (t : ℝ) :
      layerZ β D (Function.update r x t) = componentZ β (Function.update (D.restrict r) i t)
        (pins β D r) := by
    rw [layerZ, pins_update β r hx, restrict_update D r i]
  simp_rw [he]
  rw [(layer_ising β D r).1, (layer_ising β D r).2] at hd
  have heq : force β D r x =
      (∑ e ∈ E, B e * (β * edgeProdD1 id (fun _ => (1:ℝ)) i (D.restrict r) e)) +
       M * pins β D r i := by
    have hsum := FKProof.sum_internalEdgesSub_edgeProdD1_id D (D.restrict r) i (fun e => β * B e)
    have hcomm (e : Sym2 D) :
        B e * (β * edgeProdD1 id (fun _ => (1:ℝ)) i (D.restrict r) e) =
          edgeProdD1 id (fun _ => (1:ℝ)) i (D.restrict r) e * (β * B e) := by ring
    have hset : nnNeighbors i.1 \ D = (nnNeighbors i.1).filter (· ∉ D) := by ext; simp
    simp_rw [hcomm]
    unfold E
    rw [hsum, pins, hset, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, force]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ D
    · simp only [hy, ↓reduceDIte, not_true_eq_false, ↓reduceIte, mul_zero, add_zero,
        pair_inside β r hx hy]
      rfl
    · simp only [hy, ↓reduceDIte, not_false_eq_true, ↓reduceIte, zero_add,
        pair_outside β r hx hy]
      have hm : isingExpect (internalEdgesSub D) (JΛ β r D) (plusField β r D)
          (spinProd {i}) = M := by unfold M F; congr 1; ext σ; simp [spinProd]
      change r y * (β * isingExpect _ _ _ (spinProd {i})) = _
      rw [hm]
      ring
  rw [heq]; exact hd

lemma force_mono (hβ : 0 ≤ β) (hr : 0 ≤ r) (hrs : r ≤ s) (hx : x ∈ D) :
    force β D r x ≤ force β D s x := by
  refine Finset.sum_le_sum fun y hy => ?_
  have hn : x ≠ y := fun h => FKProof.not_mem_nnNeighbors_self x (h.symm ▸ hy)
  exact mul_le_mul (hrs y) (mul_le_mul_of_nonneg_left (pair_mono hβ hr hrs hx hn) hβ)
    (mul_nonneg hβ (pair_nn hβ hr hx hn)) ((hr.trans hrs) y)

lemma force_pinned (hβ : 0 ≤ β) (hr : 0 ≤ r) (hDL : D ⊆ L) (hx : x ∈ D) :
    force β L r x ≤ force β D r x := by
  refine Finset.sum_le_sum fun y hy => ?_
  have hn : x ≠ y := fun h => FKProof.not_mem_nnNeighbors_self x (h.symm ▸ hy)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pair_pinned hβ hr hDL hx hn) hβ) (hr y)

lemma force_free (hβ : 0 ≤ β) (hr : 0 ≤ r) (hDL : D ⊆ L) (hx : x ∈ D) :
    force β D (cut D r) x ≤ force β L (cut L r) x := by
  refine Finset.sum_le_sum fun y hy => ?_
  have hn : x ≠ y := fun h => FKProof.not_mem_nnNeighbors_self x (h.symm ▸ hy)
  by_cases h : y ∈ D
  · rw [show cut D r y = r y from if_pos h, show cut L r y = r y from if_pos (hDL h)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pair_free hβ hr hDL hx h hn) hβ)
      (hr y)
  · rw [show cut D r y = 0 from if_neg h, zero_mul]
    exact mul_nonneg (cut_nn hr L y) (mul_nonneg hβ (pair_nn hβ (cut_nn hr L) (hDL hx) hn))

lemma log_layer (β : ℝ) (r : Site d → ℝ) (hx : x ∈ D) (a : ℝ) :
    HasDerivAt (fun t => Real.log (layerZ β D (Function.update r x t)))
      (force β D (Function.update r x a) x) a := by
  simpa only [Function.update_self,Function.update_idem] using
    force_deriv β (Function.update r x a) hx

lemma layer_ratio {a b : ℝ} (hab : a ≤ b) (hx : x ∈ D) (hxl : x ∈ L)
    (h : ∀ t ∈ Set.Icc a b, force β D (Function.update r x t) x ≤
      force β L (Function.update s x t) x) :
    layerZ β D (Function.update r x b) * layerZ β L (Function.update s x a) ≤
    layerZ β D (Function.update r x a) * layerZ β L (Function.update s x b) := by
  let f := fun t => Real.log (layerZ β L (Function.update s x t)) -
    Real.log (layerZ β D (Function.update r x t))
  let g := fun t => force β L (Function.update s x t) x - force β D (Function.update r x t) x
  have hd (t) : HasDerivAt f (g t) t := (log_layer β s hxl t).sub (log_layer β r hx t)
  have hm : MonotoneOn f (Set.Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).hasDerivWithinAt)
      (fun t ht => sub_nonneg.mpr (h t (interior_subset ht)))
  rw [← Real.log_le_log_iff (mul_pos (layerZ_pos ..) (layerZ_pos ..))
    (mul_pos (layerZ_pos ..) (layerZ_pos ..)),
    Real.log_mul (layerZ_pos ..).ne' (layerZ_pos ..).ne',
    Real.log_mul (layerZ_pos ..).ne' (layerZ_pos ..).ne']
  have ht := hm (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  unfold f at ht
  linarith only [ht]

end XYHeisenberg.Sampling
