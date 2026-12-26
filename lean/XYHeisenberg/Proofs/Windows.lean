-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.JointTail
public import XYHeisenberg.Proofs.Interfaces
import all XYHeisenberg.Proofs.JointTail
import all XYHeisenberg.Proofs.FKTools
import all XYHeisenberg.Proofs.StationaryCluster

/-! Vanishing probabilities in each finite window, along a sequence of
Gibbs states. An infinite branch survives outside a finite change, and
the starting point of the branch lies in a controlled finite set. -/

noncomputable section
open MeasureTheory Filter Topology Classical
open scoped ENNReal BoundedContinuousFunction

namespace XYHeisenberg.Window
variable {d n : ℕ} {β : ℝ} {v : Spin n}

@[expose] public def both (v : Spin n) (D : Finset (Site d)) : Set (FKSample d n) :=
  {p | ∃ x ∈ D, ∃ y ∈ D, oppositePair v p x y}

public theorem both_meas (v : Spin n) (D : Finset (Site d)) :
    MeasurableSet (both v D) := measurableSet_coexIn _ _

@[expose] public def Approximable (β : ℝ) (η : Measure (Config d n)) (v : Spin n) : Prop :=
  ∃ ν : ℕ → Measure (Config d n), (∀ k, IsZeroFieldGibbsState β (ν k)) ∧
    (∀ g : Config d n →ᵇ ℝ,
      Tendsto (fun k => ∫ ω, g ω ∂ν k) atTop (𝓝 (∫ ω, g ω ∂η))) ∧
    (∀ D : Finset (Site d), Tendsto (fun k => (fkLaw β (ν k) v).real (both v D)) atTop (𝓝 0))

public lemma constant {η : Measure (Config d n)} (hg : IsZeroFieldGibbsState β η)
    (h : fkLaw β η v (coexistence v) = 0) : Approximable β η v := by
  refine ⟨fun _ => η,fun _ => hg,fun _ => tendsto_const_nhds,?_⟩
  intro D
  have hs : both v D ⊆ coexistence (d := d) v := by
    rintro p ⟨x,_,y,_,hx⟩
    exact ⟨x,y,hx⟩
  simpa only [Measure.real,measure_mono_null hs h,ENNReal.toReal_zero] using
    (tendsto_const_nhds (x := (0:ℝ)) (f := (atTop : Filter ℕ)))

private lemma local_color (β : ℝ) (v : Spin n) (ω ω' : Config d n)
    (l l' : BondLabels d) (S : Finset (Site d))
    (hs : ∀ i ∉ S, ω i = ω' i)
    (hl : ∀ e : LatticeBond d, e.1 ∉ S → l e = l' e)
    (x : Site d) (hm : x ∈ S) (hx : InInfiniteCluster (fkBonds β v ω l) x) (c : ℝ)
    (hc : 0 < c * spinDot v (ω x)) :
    ∃ y ∈ S.biUnion nnNeighbors, InInfiniteCluster (fkBonds β v ω' l') y ∧ 0 < c * spinDot v (ω' y) := by
  obtain ⟨a,haS,y,hy,ha,hay,hinfinite⟩ := exists_infinite_deleteSet_branch
    (A := insert x S) (Finset.mem_insert_self _ _) hx
  have hy' : y ∉ S := fun h => hy (Finset.mem_insert_of_mem h)
  have sub : deleteSet (openBondGraph (fkBonds β v ω l)) (insert x S) ≤
      openBondGraph (fkBonds β v ω' l') := by
    intro i j hij
    obtain ⟨hi,hj,h⟩ := hij
    have hi' : i ∉ S := fun ha => hi (Finset.mem_insert_of_mem ha)
    have hj' : j ∉ S := fun ha => hj (Finset.mem_insert_of_mem ha)
    have eq (p : Site d) (k : Fin d) (hp : p ∉ S) (hq : p + unitStep k ∉ S) :
        fkBonds β v ω l (p,k) = fkBonds β v ω' l' (p,k) := by
      simp only [fkBonds,hs p hp,hs _ hq,hl (p,k) hp]
    rcases h with ⟨k,rfl,ho⟩ | ⟨k,rfl,ho⟩
    · exact Or.inl ⟨k,rfl,(eq _ k hi' hj').symm.trans ho⟩
    · exact Or.inr ⟨k,rfl,(eq _ k hj' hi').symm.trans ho⟩
  have haS' : a ∈ S := by simpa only [Finset.insert_eq_of_mem hm] using haS
  have hnn : y ∈ nnNeighbors a := by
    rcases hay with ⟨i,h,_⟩ | ⟨i,h,_⟩
    · exact mem_nnNeighbors_iff_far.mpr ⟨i,Or.inl h⟩
    · exact mem_nnNeighbors_iff_far.mpr ⟨i,Or.inr (by rw [h,add_sub_cancel_right])⟩
  refine ⟨y,Finset.mem_biUnion.mpr ⟨a,haS',hnn⟩,hinfinite.mono (fun _ hpath => SimpleGraph.Reachable.mono sub hpath),?_⟩
  rw [← hs y hy']
  exact JointTail.color_constant β v ω l (ha.trans hay.reachable) c hc


public lemma local_survival (β : ℝ) (v : Spin n) (D Δ : Finset (Site d))
    (ω ω' : Config d n) (l : BondLabels d) (he : ∀ i ∉ D, ω i = ω' i) :
    (ω, fkBonds β v ω l) ∈ both v Δ →
      (ω', fkBonds β v ω' l) ∈ both v ((Δ ∪ D).biUnion nnNeighbors) := by
  rintro ⟨x,hx,y,hy,hix,hpx,hiy,hny⟩
  have h : ∀ i ∉ Δ ∪ D, ω i = ω' i := fun i hi =>
    he i (fun hd => hi (Finset.mem_union_right _ hd))
  obtain ⟨a,ha,hia,hpa⟩ := local_color β v ω ω' l l (Δ ∪ D) h (fun _ _ => rfl)
    x (Finset.mem_union_left _ hx) hix 1 (by simpa using hpx)
  obtain ⟨b,hb,hib,hnb⟩ := local_color β v ω ω' l l (Δ ∪ D) h (fun _ _ => rfl)
    y (Finset.mem_union_left _ hy) hiy (-1) (by simpa using hny)
  exact ⟨a,ha,b,hb,hia,by simpa using hpa,hib,by simpa using hnb⟩

end XYHeisenberg.Window
