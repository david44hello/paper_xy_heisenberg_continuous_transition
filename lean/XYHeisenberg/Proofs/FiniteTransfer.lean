-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.LocalLabels
import all XYHeisenberg.Proofs.FKTools
import all XYHeisenberg.Proofs.PressureMag

/-! Comparison of the two local events after conditioning on exterior labels. -/

noncomputable section
open MeasureTheory Classical
open scoped ENNReal
namespace XYHeisenberg.Surgery

variable {d n : ℕ} {β : ℝ}

@[expose] public def Covers (B : Finset (LatticeBond d)) (D : Finset (Site d)) : Prop :=
  ∀ e ∉ B, e.1 ∉ D ∧ second e ∉ D

public lemma covering (x w : Site d) :
    ∃ B : Finset (LatticeBond d), Covers B {x,w} ∧ B.card ≤ 4*d := by
  let D : Finset (Site d) := {x,w}
  refine ⟨touchingBonds D,?_,?_⟩
  · intro e h
    change e.1 ∉ D ∧ second e ∉ D
    have he : e.1 ∈ D ∨ second e ∈ D → e ∈ touchingBonds D := by
      intro he
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_,Finset.mem_univ _⟩,he⟩
      by_cases hd : e.1 ∈ D
      · exact Finset.mem_union_left _ hd
      · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨?_,hd⟩)
        exact Finset.mem_biUnion.mpr ⟨second e,he.resolve_left hd,
          mem_nnNeighbors_iff_far.mpr ⟨e.2,Or.inr (by simp [second])⟩⟩
    exact not_or.mp (mt he h)
  · rw [← Finset.card_image_of_injective _ bondEdgeFar_injective,
        image_bondEdgeFar_touchingBonds]
    refine (touchingEdges_card_le D).trans ?_
    have hd : D.card ≤ 2 := Finset.card_le_two
    exact (Nat.mul_le_mul_left (2*d) hd).trans_eq (by ring)

@[expose] public def draw (β : ℝ) (v : Spin n) (B : Finset (LatticeBond d))
    (l : BondLabels d) (A : Set (FKSample d n)) (ω : Config d n) : ℝ≥0∞ :=
  iidBondLabels d {r | (ω, fkBonds β v ω (refresh B l r)) ∈ A}

private lemma restrict_refresh (β : ℝ) (v : Spin n) (ω : Config d n)
    (B : Finset (LatticeBond d)) (l r : BondLabels d) :
    B.restrict (fkBonds β v ω (refresh B l r)) = B.restrict (fkBonds β v ω r) := by
  funext e
  simp [Finset.restrict, fkBonds, refresh, e.2]

private lemma image_sample {x w : Site d} (β : ℝ) (v : Spin n)
    (B : Finset (LatticeBond d)) (hB : Covers B {x,w})
    (l r r' : BondLabels d) (ω ω' : Config d n)
    (he : ∀ i, i ≠ x → i ≠ w → ω' i = ω i)
    (h : B.restrict (fkBonds β v ω' r') =
      B.restrict (attachLeaf x w (fkBonds β v ω (refresh B l r)))) :
    fkBonds β v ω' (refresh B l r') = attachLeaf x w (fkBonds β v ω (refresh B l r)) := by
  funext e
  by_cases hb : e ∈ B
  · rw [← restrict_refresh β v ω' B l r'] at h
    exact congrFun h ⟨e,hb⟩
  have ht := hB e hb
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ht
  have h1 := he _ ht.1.1 ht.1.2
  have h2 := he _ ht.2.1 ht.2.2
  rw [attachLeaf,ite_eq_right ht.1.2,ite_eq_right ht.2.2]
  unfold second at h2
  simp [fkBonds,h1,h2,refresh,hb]

@[expose] public def charge (d : ℕ) (β : ℝ) : ℝ := (2 * factor β) ^ (4*d)

public theorem draw_comparison (hβ : 0 < β) (v : Spin n) (M : ℕ)
    {x w y : Site d} (hadj : IsNeighbor x w)
    (B : Finset (LatticeBond d)) (hB : Covers B {x,w}) (hcard : B.card ≤ 4*d)
    (l : BondLabels d) (ω ω' : Config d n)
    (hx : 1/2 < spinDot v (ω' x)) (hw : 1/2 < spinDot v (ω' w))
    (he : ∀ i, i ≠ x → i ≠ w → ω' i = ω i) :
    draw β v B l (finiteCase v M x w y) ω ≤
      ENNReal.ofReal (charge d β) * draw β v B l (event v (M+2*d) w y) ω' := by
  let A := finiteCase v M x w y
  let C := event v (M+2*d) w y
  let f := fun r => fkBonds β v ω (refresh B l r)
  let F := fun q : B → Bool => {r : BondLabels d | (ω,f r) ∈ A ∧ B.restrict (f r) = q}
  have hp : 0 ≤ factor β := by linarith [(factor_ge hβ).1]
  have bound (q : B → Bool) :
      iidBondLabels d (F q) ≤ ENNReal.ofReal (factor β ^ B.card) * draw β v B l C ω' := by
    by_cases h : (F q).Nonempty
    swap
    · rw [Set.not_nonempty_iff_eq_empty.mp h, measure_empty]
      exact bot_le
    obtain ⟨r,ha,hq⟩ := h
    have hpos : 0 < spinDot v (ω x) := ha.1.1.2.1
    have hc : (ω',attachLeaf x w (f r)) ∈ C :=
      leaf_event v hadj ha.1 ha.2 ω' (by linarith) (by linarith) he
    have hi : F q ⊆ {r' | B.restrict (fkBonds β v ω r') = B.restrict (f r)} := by
      intro r' hr'
      rw [Set.mem_ofPred_eq,← restrict_refresh β v ω B l r']
      exact hr'.2.trans hq.symm
    have hj : {r' | B.restrict (fkBonds β v ω' r') = B.restrict (attachLeaf x w (f r))} ⊆
        {r' | (ω',fkBonds β v ω' (refresh B l r')) ∈ C} := by
      intro r' hr'
      rw [Set.mem_ofPred_eq,image_sample β v B hB l r r' ω ω' he hr']
      exact hc
    have hle := ENNReal.ofReal_le_ofReal (pattern_cost hβ v x w ω ω' hpos hx hw he B (f r))
    rw [ENNReal.ofReal_mul (pow_nonneg hp _),← pattern_probability hβ,
      ← pattern_probability hβ] at hle
    exact (measure_mono hi).trans (hle.trans (mul_le_mul_right (measure_mono hj) _))
  have hc : {r | (ω,f r) ∈ A} ⊆ ⋃ q, F q :=
    fun r hr => Set.mem_iUnion.mpr ⟨B.restrict (f r),hr,rfl⟩
  refine (measure_mono hc).trans ((measure_iUnion_fintype_le _ F).trans ?_)
  refine (Finset.sum_le_sum (fun q _ => bound q)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_coe,← mul_assoc]
  gcongr
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), Nat.cast_pow,
    Nat.cast_ofNat,← mul_pow]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ (by linarith [(factor_ge hβ).1]) hcard)

end XYHeisenberg.Surgery
