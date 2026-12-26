-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Paper.Sections8to10
public import XYHeisenberg.Proofs.Surgery
import all XYHeisenberg.Proofs.JointTail
import all XYHeisenberg.Proofs.StationaryCluster

/-! The consequence following Proposition 10.2. A finite change can
affect membership in infinite clusters at only finitely many sites.
Work with a fixed axis throughout the zero-one argument. -/

noncomputable section
open MeasureTheory Filter Classical
open scoped ENNReal ENat
namespace XYHeisenberg.JointTail
variable {d n : ℕ} {β : ℝ} {η : Measure (Config d n)}

private lemma finite_exceptions {a b : BondConfig d} (S : Finset (Site d))
    (h : ∀ x ∉ S, ∀ y ∉ S, (openBondGraph b).Adj x y → (openBondGraph a).Adj x y) :
    ∃ T : Finset (Site d), S ⊆ T ∧
      ∀ x ∉ T, InInfiniteCluster b x → InInfiniteCluster a x := by
  let U := S ∪ S.biUnion nnNeighbors
  let small := fun x => if h : (openCluster a x).Finite then h.toFinset else ∅
  let T := S ∪ U.biUnion small
  refine ⟨T,Finset.subset_union_left,?_⟩
  intro x hx hb hf
  have hfin : (openCluster a x).Finite := hf
  have far (y : Site d) (hr : (openBondGraph a).Reachable x y) : y ∉ U := by
    intro hy
    have hyf : (openCluster a y).Finite := hfin.subset fun _ hz => hr.trans hz
    have hsm : x ∈ small y := by
      rw [show small y = hyf.toFinset from dif_pos hyf]
      exact hyf.mem_toFinset.mpr hr.symm
    exact hx (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y,hy,hsm⟩))
  apply hb
  refine hfin.subset ?_
  intro z hz
  have lift (u v : Site d) (w : (openBondGraph b).Walk u v)
      (hu : (openBondGraph a).Reachable x u) : (openBondGraph a).Reachable x v := by
    induction w with
    | nil => exact hu
    | @cons i j k he _ ih =>
      have h₁ : i ∉ S := fun hi => far i hu (Finset.mem_union_left _ hi)
      have h₂ : j ∉ S := fun hj => far i hu (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨j,hj,adj_mem_nnNeighbors he.symm⟩))
      exact ih (hu.trans (h i h₁ j h₂ he).reachable)
  obtain ⟨w⟩ := hz
  exact lift x z w .rfl

private lemma preserve_finite (β : ℝ) (v : Spin n) (ω ω' : Config d n)
    (l l' : BondLabels d) (S : Finset (Site d))
    (hs : ∀ i ∉ S, ω i = ω' i)
    (hl : ∀ e : LatticeBond d, e.1 ∉ S → l e = l' e)
    (hf : (contacts v (ω,fkBonds β v ω l)).Finite) :
    (contacts v (ω',fkBonds β v ω' l')).Finite := by
  have sub (x) (hx : x ∉ S) (y) (hy : y ∉ S)
      (h : (openBondGraph (fkBonds β v ω' l')).Adj x y) :
      (openBondGraph (fkBonds β v ω l)).Adj x y := by
    have eq (p : Site d) (k : Fin d) (hp : p ∉ S) (hq : p + unitStep k ∉ S) :
        fkBonds β v ω l (p,k) = fkBonds β v ω' l' (p,k) := by
      simp only [fkBonds,hs p hp,hs _ hq,hl (p,k) hp]
    rcases h with ⟨k,rfl,ho⟩ | ⟨k,rfl,ho⟩
    · exact Or.inl ⟨k,rfl,(eq _ k hx hy).trans ho⟩
    · exact Or.inr ⟨k,rfl,(eq _ k hy hx).trans ho⟩
  obtain ⟨T,hT,hfar⟩ := finite_exceptions S sub
  let U := T ∪ T.biUnion nnNeighbors
  refine (hf.union (U.finite_toSet.prod U.finite_toSet)).subset ?_
  rintro ⟨x,y⟩ ⟨⟨hx,hpx,hy,hny⟩,hxy⟩
  have h₁ : y ∈ nnNeighbors x := Surgery.neighbor_in hxy
  have h₂ : x ∈ nnNeighbors y := (nnNeighbors_symm.mp h₁)
  by_cases ha : x ∈ T
  · exact Or.inr ⟨Finset.mem_union_left _ ha,Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨x,ha,h₁⟩)⟩
  by_cases hb : y ∈ T
  · exact Or.inr ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y,hb,h₂⟩),
      Finset.mem_union_left _ hb⟩
  refine Or.inl ⟨⟨hfar x ha hx,?_,hfar y hb hy,?_⟩,hxy⟩
  · change 0 < spinDot v (ω x)
    rw [hs x (mt (fun h => hT h) ha)]; exact hpx
  · change spinDot v (ω y) < 0
    rw [hs y (mt (fun h => hT h) hb)]; exact hny

private lemma fin_meas (d : ℕ) (v : Spin n) :
    MeasurableSet {p : FKSample d n | (contacts v p).Finite} := by
  have he : {p : FKSample d n | (contacts v p).Finite} = ⋃ m : ℕ, Surgery.cut v m := by
    ext p
    rw [Set.mem_iUnion]
    constructor
    · intro h
      obtain ⟨m,hm⟩ := Set.Finite.exists_encard_eq_coe (s := contacts v p) h
      exact ⟨m,hm.le⟩
    · rintro ⟨m,hm⟩
      by_contra hinf
      have hi : (contacts v p).Infinite := hinf
      change (contacts v p).encard ≤ m at hm
      rw [hi.encard_eq] at hm
      exact (not_le_of_gt (ENat.coe_lt_top m)) hm
  rw [he]
  exact MeasurableSet.iUnion (Surgery.cut_meas v)

private lemma contact_zero_one (hext : ExtremalGibbs β η) (v : Spin n) :
    (∀ᵐ p ∂fkLaw β η v, (contacts v p).Finite) ∨
    (∀ᵐ p ∂fkLaw β η v, (contacts v p).Infinite) := by
  have : IsProbabilityMeasure η := hext.1.1
  have : IsProbabilityMeasure (fkLaw β η v) := LabelLaw.fk_probability β η v
  let B := {p : FKSample d n | (contacts v p).Finite}
  let E := (fun p : Config d n × BondLabels d => (p.1, fkBonds β v p.1 p.2)) ⁻¹' B
  have hm : MeasurableSet E := (fin_meas d v).preimage (LabelLaw.measurable_sample β v)
  have hs (l : BondLabels d) : Tail ((fun ω => (ω,l)) ⁻¹' E) := by
    intro S ω ω' h
    exact ⟨preserve_finite β v ω ω' l l S h (fun _ _ => rfl),
      preserve_finite β v ω' ω l l S (fun i hi => (h i hi).symm) (fun _ _ => rfl)⟩
  have hl (ω : Config d n) : Tail (Prod.mk ω ⁻¹' E) := by
    intro S l l' h
    let A := S.image Prod.fst
    have he : ∀ e : LatticeBond d, e.1 ∉ A → l e = l' e :=
      fun e hn => h e (fun he => hn (Finset.mem_image_of_mem Prod.fst he))
    exact ⟨preserve_finite β v ω ω l l' A (fun _ _ => rfl) he,
      preserve_finite β v ω ω l' l A (fun _ _ => rfl) (fun e h => (he e h).symm)⟩
  have hz : fkLaw β η v B = 0 ∨ fkLaw β η v B = 1 := by
    rw [fkLaw, Measure.map_apply (LabelLaw.measurable_sample β v) (fin_meas d v)]
    exact joint_zero_one hext E hm hs hl
  rcases hz with h | h
  · right
    apply ae_iff.mpr
    have he : {p : FKSample d n | ¬ (contacts v p).Infinite} = B :=
      Set.ext fun p => not_not
    rwa [he]
  · left
    exact ae_iff.mpr ((prob_compl_eq_zero_iff (fin_meas d v)).mpr h)

/-- Consequence following Proposition 10.2. If translates of an extremal
state fail to converge locally to the stationary state at infinity,
then almost surely there are infinitely many contacts for each fixed
axis in the two-component case, and for each fixed axis with at most
one exception up to sign in the three-component case. -/
public theorem infinite_contacts_of_nonconvergence (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3)
    (u : Spin n) (hβ : 0 < β) (hc : β ≤ betaC d n u)
    (μ : Measure (Config d n)) (hg : IsZeroFieldGibbsState β μ) (hs : IsStationary μ)
    (he : ExtremalGibbs β η)
    (hneq : ¬ ∀ (D : Finset (Site d)) (f : (D → Spin n) → ℝ), Continuous f →
      Tendsto (fun z : Site d => ∫ ω, f (D.restrict (shiftSite z ω)) ∂η)
        cofinite (nhds (∫ ω, f (D.restrict ω) ∂μ))) :
    ¬ SufficientAxes (fun v => ¬ ∀ᵐ p ∂fkLaw β η v, (contacts v p).Infinite) := by
  intro ha
  apply hneq
  apply proposition_10_2_far_contacts d n hd hn u β hβ hc μ hg hs η he.1
  have h (v : Spin n) := (contact_zero_one he v).resolve_right
  rcases ha with ⟨h₂,v,hv⟩ | ⟨h₃,v,w,hvw,hv,hw⟩
  · exact Or.inl ⟨h₂,v,h v hv⟩
  · exact Or.inr ⟨h₃,v,w,hvw,h v hv,h w hw⟩

end XYHeisenberg.JointTail
