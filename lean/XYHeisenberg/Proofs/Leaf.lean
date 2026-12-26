-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.Shorten
import all XYHeisenberg.Proofs.Cost

/-! One step of the contact surgery. Make w a leaf attached to x.
Removing its old edges is safe when its old component is finite. -/

@[expose] public section
noncomputable section

open MeasureTheory Classical
open scoped ENat

namespace XYHeisenberg.Surgery

variable {d n : ℕ} {x w : Site d} {b : BondConfig d}

def second (e : LatticeBond d) : Site d := e.1 + unitStep e.2

def attachLeaf (x w : Site d) (b : BondConfig d) : BondConfig d :=
  fun e => if e.1 = w then decide (second e = x)
    else if second e = w then decide (e.1 = x) else b e

lemma neighbor_step {x w : Site d} (h : IsNeighbor x w) :
    ∃ i : Fin d, w = x + unitStep i ∨ x = w + unitStep i := by
  let f := fun i : Fin d => (x i - w i).natAbs
  change ∑ i, f i = 1 at h
  have hi : ∃ i, f i ≠ 0 := by
    by_contra! hall
    simp [hall] at h
  obtain ⟨i,hi⟩ := hi
  have hone : f i = 1 := by
    have hle := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hoff (j : Fin d) (hj : j ≠ i) : x j = w j := by
    have h0 : ∑ k ∈ Finset.univ.erase i, f k = 0 := by
      have he := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)
      omega
    have hj0 := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _)
      (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ j⟩)
    have : f j = 0 := by omega
    unfold f at this
    omega
  unfold f at hone
  refine ⟨i, ?_⟩
  by_cases hl : x i ≤ w i
  · left
    funext j
    by_cases hj : j = i
    · subst j; simp [unitStep]; omega
    · simp [unitStep,hj,hoff j hj]
  · right
    funext j
    by_cases hj : j = i
    · subst j; simp [unitStep]; omega
    · simp [unitStep,hj,hoff j hj]

lemma neighbor_in (h : IsNeighbor x w) : w ∈ nnNeighbors x := by
  obtain ⟨i,hi⟩ := neighbor_step h
  apply Finset.mem_biUnion.mpr
  refine ⟨i,Finset.mem_univ i,?_⟩
  rcases hi with h | h
  · exact Finset.mem_insert.mpr (Or.inl h)
  · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
      (by rw [h,add_sub_cancel_right])))

lemma leaf_adj (h : IsNeighbor x w) (b : BondConfig d) :
    (openBondGraph (attachLeaf x w b)).Adj x w := by
  obtain ⟨i,hi⟩ := neighbor_step h
  have hn : x ≠ w := by
    intro he
    subst w
    simp [IsNeighbor,l1Dist] at h
  rcases hi with h | h
  · exact Or.inl ⟨i,h,by simp [attachLeaf,second,hn,← h]⟩
  · exact Or.inr ⟨i,h,by simp [attachLeaf,second,← h]⟩

lemma preserve_adj {i j : Site d} (hi : i ≠ w) (hj : j ≠ w)
    (h : (openBondGraph b).Adj i j) :
    (openBondGraph (attachLeaf x w b)).Adj i j := by
  rcases h with ⟨k,hk,ho⟩ | ⟨k,hk,ho⟩
  · exact Or.inl ⟨k,hk,by simpa only [attachLeaf,second,← hk,hi,hj,↓reduceIte] using ho⟩
  · exact Or.inr ⟨k,hk,by simpa only [attachLeaf,second,← hk,hi,hj,↓reduceIte] using ho⟩

lemma transfer_inf {i j : Site d} (hi : InInfiniteCluster b i)
    (h : (openBondGraph b).Reachable i j) : InInfiniteCluster b j :=
  hi.mono fun _ hy => h.symm.trans hy

lemma preserve_inf (hw : ¬ InInfiniteCluster b w) {i : Site d} (hi : InInfiniteCluster b i) :
    InInfiniteCluster (attachLeaf x w b) i := by
  apply hi.mono
  intro j hj
  obtain ⟨p⟩ := hj
  change (openBondGraph (attachLeaf x w b)).Reachable i j
  induction p with
  | nil => exact .rfl
  | @cons a c _ h _ ih =>
    have hnext := transfer_inf hi h.reachable
    have ha : a ≠ w := by intro he; apply hw; rw [← he]; exact hi
    have hc : c ≠ w := by intro he; apply hw; rw [← he]; exact hnext
    exact (preserve_adj (x := x) ha hc h).reachable.trans (ih hnext)

def collapse (x w z : Site d) := if z = w then x else z

private lemma collapse_step (x w : Site d) (b : BondConfig d) (e : LatticeBond d)
    (ho : attachLeaf x w b e = true) :
    (openBondGraph b).Reachable (collapse x w e.1) (collapse x w (second e)) := by
  by_cases hi : e.1 = w
  · have he : second e = x := by simpa [attachLeaf,hi] using ho
    rw [he,hi]; simp [collapse]
  by_cases hj : second e = w
  · have he : e.1 = x := by simpa [attachLeaf,hi,hj] using ho
    simp [collapse,hj,he]
  have hb : b e = true := by simpa [attachLeaf,hi,hj] using ho
  rw [collapse,collapse,ite_eq_right hi,ite_eq_right hj]
  exact SimpleGraph.Adj.reachable (Or.inl ⟨e.2,rfl,hb⟩ :
    (openBondGraph b).Adj e.1 (second e))

lemma collapse_path {i j : Site d}
    (h : (openBondGraph (attachLeaf x w b)).Reachable i j) :
    (openBondGraph b).Reachable (collapse x w i) (collapse x w j) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact .rfl
  | @cons i j k h _ ih =>
    apply SimpleGraph.Reachable.trans _ ih
    rcases h with ⟨a,rfl,ho⟩ | ⟨a,rfl,ho⟩
    · exact collapse_step x w b (i,a) ho
    · exact (collapse_step x w b (j,a) ho).symm

lemma old_inf {i : Site d} (hi : i ≠ w)
    (h : InInfiniteCluster (attachLeaf x w b) i) : InInfiniteCluster b i := by
  by_contra hf
  have hfin : (openCluster b i).Finite := not_not.mp hf
  apply h
  refine (hfin.insert w).subset ?_
  intro j hj
  by_cases he : j = w
  · exact Or.inl he
  right
  change (openBondGraph b).Reachable i j
  simpa [collapse,hi,he] using collapse_path hj

private lemma new_contacts (v : Spin n) (ω ω' : Config d n)
    (hx : 0 < spinDot v (ω x)) (hx' : 0 < spinDot v (ω' x))
    (hw' : 0 < spinDot v (ω' w))
    (heq : ∀ j, j ≠ x → j ≠ w → ω' j = ω j) (b : BondConfig d) :
    contacts v (ω',attachLeaf x w b) ⊆ contacts v (ω,b) ∪
      (({w} : Set (Site d)) ×ˢ (nnNeighbors w : Set (Site d))) := by
  rintro ⟨a,c⟩ ⟨⟨ha,hpa,hc,hnc⟩,hadj⟩
  change 0 < spinDot v (ω' a) at hpa
  change spinDot v (ω' c) < 0 at hnc
  change IsNeighbor a c at hadj
  by_cases haw : a = w
  · subst a
    exact Or.inr ⟨rfl,neighbor_in hadj⟩
  have hcw : c ≠ w := by intro e; subst c; exact lt_asymm hw' hnc
  have hcx : c ≠ x := by intro e; subst c; exact lt_asymm hx' hnc
  have hp : 0 < spinDot v (ω a) := by
    by_cases hax : a = x
    · rwa [hax]
    · rwa [heq a hax haw] at hpa
  rw [heq c hcx hcw] at hnc
  exact Or.inl ⟨⟨old_inf haw ha,hp,old_inf hcw hc,hnc⟩,hadj⟩

/-- The leaf operation adds at most the degree of the new site to the
contact count and shortens the distance to the negative site by one step
when w is chosen on a shortest path. -/
theorem leaf_event (v : Spin n) {M : ℕ} {y : Site d} (h : IsNeighbor x w)
    {ω : Config d n} (hp : (ω,b) ∈ event v M x y) (hw : ¬InInfiniteCluster b w)
    (ω' : Config d n) (hx' : 0 < spinDot v (ω' x)) (hw' : 0 < spinDot v (ω' w))
    (heq : ∀ j, j ≠ x → j ≠ w → ω' j = ω j) :
    (ω',attachLeaf x w b) ∈ event v (M + 2*d) w y := by
  obtain ⟨⟨hix,hx,hiy,hy⟩,hcut⟩ := hp
  have hyx : y ≠ x := by intro e; subst y; exact lt_asymm hx hy
  have hyw : y ≠ w := by intro e; subst y; exact hw hiy
  have hwn := transfer_inf (preserve_inf (x := x) hw hix) (leaf_adj h b).reachable
  refine ⟨⟨hwn,hw',preserve_inf hw hiy,?_⟩,?_⟩
  · change spinDot v (ω' y) < 0
    rw [heq y hyx hyw]
    exact hy
  · change (contacts v (ω',attachLeaf x w b)).encard ≤ _
    have hc := Set.encard_le_encard (new_contacts v ω ω' hx hx' hw' heq b)
    refine (hc.trans (Set.encard_union_le _ _)).trans ?_
    rw [Set.encard_prod, Set.encard_singleton, one_mul, Set.encard_coe_eq_coe_finsetCard,
      Nat.cast_add]
    exact add_le_add hcut (by exact_mod_cast card_nnNeighbors_le w)

end XYHeisenberg.Surgery
