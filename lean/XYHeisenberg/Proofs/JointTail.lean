-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.LabelLaw
import all XYHeisenberg.Proofs.StationaryCluster
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.ZeroOne

/-! Section 9: the zero-one argument for the joint law.
Condition on the bond labels first. A spin section is a Gibbs tail event.
The event that its probability is one is a tail event of the labels. -/

noncomputable section

open MeasureTheory ProbabilityTheory Classical Filter
open scoped ENNReal

namespace XYHeisenberg
namespace JointTail
variable {d n : ℕ} {β : ℝ} {η : Measure (Config d n)}

/-- Invariance under changing any finite set of coordinates. -/
def Tail {X Y : Type*} (E : Set (X → Y)) : Prop :=
  ∀ (S : Finset X) (x y : X → Y), (∀ i ∉ S, x i = y i) → (x ∈ E ↔ y ∈ E)

private def given (η : Measure (Config d n)) (E : Set (Config d n)) :=
  (η E)⁻¹ • η.restrict E

private lemma cond_gibbs (hg : IsZeroFieldGibbsState β η)
    {E : Set (Config d n)} (hm : MeasurableSet E) (ht : Tail E) (hp : η E ≠ 0) :
    IsZeroFieldGibbsState β (given η E) := by
  have : IsProbabilityMeasure η := hg.1
  constructor
  · constructor
    rw [given,Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul,
      ENNReal.inv_mul_cancel hp (measure_ne_top _ _)]
  intro D B hB
  have hkernel (ω : Config d n) : zeroFieldGibbsKernel β D ω (B ∩ E) =
      E.indicator (fun w => zeroFieldGibbsKernel β D w B) ω := by
    have me := (continuous_glue D ω).measurable
    have he (σ : D → Spin n) : glue D σ ω ∈ E ↔ ω ∈ E :=
      ht D _ _ (fun x hx => by simp [glue,hx])
    by_cases hw : ω ∈ E
    · rw [Set.indicator_of_mem hw, zeroFieldGibbsKernel,
        Measure.map_apply me (hB.inter hm), Measure.map_apply me hB]
      congr 1
      ext σ
      simp [he σ,hw]
    · rw [Set.indicator_of_notMem hw, zeroFieldGibbsKernel,
        Measure.map_apply me (hB.inter hm)]
      have hempty : (fun σ => glue D σ ω) ⁻¹' (B ∩ E) = ∅ := by
        ext σ
        simp [he σ,hw]
      rw [hempty,measure_empty]
  rw [given,Measure.smul_apply,Measure.restrict_apply hB,smul_eq_mul,lintegral_smul_measure,
    hg.2 D (B ∩ E) (hB.inter hm)]
  simp_rw [hkernel]
  rw [lintegral_indicator hm, smul_eq_mul]

private lemma spin_zero_one (hext : ExtremalGibbs β η) (E : Set (Config d n))
    (hm : MeasurableSet E) (ht : Tail E) : η E = 0 ∨ η E = 1 := by
  have : IsProbabilityMeasure η := hext.1.1
  by_cases hp : η E = 0
  · exact Or.inl hp
  right
  by_contra hq
  have hpc : η Eᶜ ≠ 0 := mt (prob_compl_eq_zero_iff hm).mp hq
  have htc : Tail Eᶜ := fun S x y h => not_congr (ht S x y h)
  have h0 : 0 < (η E).toReal := ENNReal.toReal_pos hp (measure_ne_top _ _)
  have h1 : (η E).toReal < 1 := by
    have hlt : η E < 1 := lt_of_le_of_ne prob_le_one hq
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_lt_toReal (measure_ne_top η E) ENNReal.one_ne_top).mpr hlt
  have hdecomp : η = ENNReal.ofReal (η E).toReal • given η E +
      ENNReal.ofReal (1 - (η E).toReal) • given η Eᶜ := by
    rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top _ _),
      ENNReal.ofReal_one, ← prob_compl_eq_one_sub hm]
    unfold given
    rw [smul_smul,smul_smul,ENNReal.mul_inv_cancel hp (measure_ne_top _ _),
      ENNReal.mul_inv_cancel hpc (measure_ne_top _ _),one_smul,one_smul,
      Measure.restrict_add_restrict_compl hm]
  have hid := (hext.2 _ _ (cond_gibbs hext.1 hm ht hp) (cond_gibbs hext.1 hm.compl htc hpc)
    _ h0 h1 hdecomp).1
  apply hq
  calc η E = given η E E := by rw [hid]
    _ = 1 := by
      rw [given,Measure.smul_apply,Measure.restrict_apply hm,Set.inter_self,smul_eq_mul,
        ENNReal.inv_mul_cancel hp (measure_ne_top _ _)]

private lemma iid_zero_one (d : ℕ) (E : Set (BondLabels d))
    (hm : MeasurableSet E) (ht : Tail E) :
    iidBondLabels d E = 0 ∨ iidBondLabels d E = 1 := by
  let s := fun i : LatticeBond d =>
    MeasurableSpace.comap (fun l : BondLabels d => l i) (inferInstance : MeasurableSpace ℝ)
  have hs : ∀ i, s i ≤ (inferInstance : MeasurableSpace (BondLabels d)) :=
    fun i => (measurable_pi_apply i).comap_le
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    constructor
    rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  have hind : iIndep s (iidBondLabels d) :=
    iIndepFun_infinitePi (P := fun _ : LatticeBond d => volume.restrict (Set.Icc (0 : ℝ) 1))
      (X := fun _ => id) (fun _ => measurable_id)
  apply measure_zero_or_one_of_measurableSet_limsup
    (p := Set.Finite) (f := cofinite) (ns := fun S : Finset (LatticeBond d) => (S : Set _))
    hs hind (fun _ h => mem_cofinite.mpr (by simpa using h))
    (fun a b => ⟨a ∪ b,Finset.subset_union_left,Finset.subset_union_right⟩)
    (fun a => a.finite_toSet) (fun i => ⟨{i}, by simp⟩)
  rw [limsup_eq_iInf_iSup]
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro S
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro hS
  let f : BondLabels d → BondLabels d := fun l i => if i ∈ S then l i else 0
  have hf : Measurable[⨆ i ∈ S, s i] f := by
    let : MeasurableSpace (BondLabels d) := ⨆ i ∈ S, s i
    apply measurable_pi_iff.mpr
    intro i
    by_cases hi : i ∈ S
    · simp only [f,ite_eq_left hi]
      exact Measurable.of_comap_le (le_iSup₂_of_le i hi (le_refl (s i)))
    · simp only [f,ite_eq_right hi]
      exact measurable_const
  have he : f ⁻¹' E = E := by
    ext l
    refine ht (mem_cofinite.mp hS).toFinset (f l) l ?_
    intro i hi
    have hi' : i ∈ S := by simpa using hi
    simp [f,hi']
  exact he ▸ hf hm

private lemma joint_zero_one (hext : ExtremalGibbs β η)
    (E : Set (Config d n × BondLabels d)) (hm : MeasurableSet E)
    (hspin : ∀ l, Tail ((fun ω => (ω,l)) ⁻¹' E))
    (hbond : ∀ ω, Tail (Prod.mk ω ⁻¹' E)) :
    (η.prod (iidBondLabels d)) E = 0 ∨ (η.prod (iidBondLabels d)) E = 1 := by
  have : IsProbabilityMeasure η := hext.1.1
  have : IsProbabilityMeasure (iidBondLabels d) := LabelLaw.bond_probability d
  let A := fun l : BondLabels d => (fun ω => (ω,l)) ⁻¹' E
  let B := {l | η (A l) = 1}
  have hB : MeasurableSet B := measurableSet_eq_fun
    (measurable_measure_prodMk_right (μ := η) hm) measurable_const
  have ht : Tail B := by
    intro S l r h
    have he : A l = A r := Set.ext fun ω => hbond ω S l r h
    change η (A l) = 1 ↔ η (A r) = 1
    rw [he]
  have heq : (η.prod (iidBondLabels d)) E = iidBondLabels d B := by
    rw [Measure.prod_apply_symm hm, ← setLIntegral_one, ← lintegral_indicator hB]
    refine lintegral_congr fun l => ?_
    change η (A l) = B.indicator 1 l
    by_cases h : l ∈ B
    · rw [Set.indicator_of_mem h]; exact h
    · rw [Set.indicator_of_notMem h]
      exact (spin_zero_one hext (A l) (hm.preimage
        (measurable_id.prodMk measurable_const)) (hspin l)).resolve_right h
  rw [heq]
  exact iid_zero_one d B hB ht

private lemma open_mul_pos (β : ℝ) (v : Spin n) (ω : Config d n) (l : BondLabels d)
    {x y : Site d} (h : (openBondGraph (fkBonds β v ω l)).Adj x y) :
    0 < spinDot v (ω x) * spinDot v (ω y) := by
  have he (x : Site d) (i : Fin d) (hh : fkBonds β v ω l (x,i) = true) :
      0 < spinDot v (ω x) * spinDot v (ω (x + unitStep i)) := by
    simp only [fkBonds,decide_eq_true_eq] at hh
    exact hh.1
  rcases h with ⟨i,rfl,ht⟩ | ⟨i,rfl,ht⟩
  · exact he _ i ht
  · rw [mul_comm]; exact he _ i ht

private lemma color_constant (β : ℝ) (v : Spin n) (ω : Config d n) (l : BondLabels d)
    {x y : Site d} (h : (openBondGraph (fkBonds β v ω l)).Reachable x y) (c : ℝ)
    (hc : 0 < c * spinDot v (ω x)) : 0 < c * spinDot v (ω y) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact hc
  | cons hadj _ ih =>
    apply ih
    rcases mul_pos_iff.mp hc with h | h <;>
      rcases mul_pos_iff.mp (open_mul_pos β v ω l hadj) with h' | h' <;>
      first | exact mul_pos h.1 h'.2 | exact mul_pos_of_neg_of_neg h.1 h'.2 | linarith

private lemma color_survives (β : ℝ) (v : Spin n) (ω ω' : Config d n)
    (l l' : BondLabels d) (S : Finset (Site d))
    (hs : ∀ i ∉ S, ω i = ω' i)
    (hl : ∀ e : LatticeBond d, e.1 ∉ S → l e = l' e)
    (x : Site d) (hx : InInfiniteCluster (fkBonds β v ω l) x) (c : ℝ)
    (hc : 0 < c * spinDot v (ω x)) :
    ∃ y, InInfiniteCluster (fkBonds β v ω' l') y ∧ 0 < c * spinDot v (ω' y) := by
  obtain ⟨a,_,y,hy,ha,hay,hinfinite⟩ := exists_infinite_deleteSet_branch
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
  refine ⟨y,hinfinite.mono (fun _ hpath => SimpleGraph.Reachable.mono sub hpath),?_⟩
  rw [← hs y hy']
  exact color_constant β v ω l (ha.trans hay.reachable) c hc

private lemma preserve (β : ℝ) (v : Spin n) (ω ω' : Config d n) (l l' : BondLabels d)
    (S : Finset (Site d)) (hs : ∀ i ∉ S, ω i = ω' i)
    (hl : ∀ e : LatticeBond d, e.1 ∉ S → l e = l' e)
    (h : (ω, fkBonds β v ω l) ∈ coexistence v) :
    (ω', fkBonds β v ω' l') ∈ coexistence v := by
  obtain ⟨x,y,hx,hpx,hy,hny⟩ := h
  obtain ⟨a,ha,hpa⟩ := color_survives β v ω ω' l l' S hs hl x hx 1
    (by simpa using hpx)
  obtain ⟨b,hb,hnb⟩ := color_survives β v ω ω' l l' S hs hl y hy (-1)
    (by simpa using hny)
  exact ⟨a,b,ha,by simpa using hpa,hb,by simpa using hnb⟩

private lemma coex_meas (d : ℕ) (v : Spin n) :
    MeasurableSet (coexistence (d := d) v) := by
  have h (x : Site d) : Measurable (fun p : FKSample d n => spinDot v (p.1 x)) :=
    continuous_spinDot.measurable.comp
      (measurable_const.prodMk ((measurable_pi_apply x).comp measurable_fst))
  have hI (x : Site d) : MeasurableSet {p : FKSample d n | InInfiniteCluster p.2 x} :=
    (measurableSet_inInfiniteCluster x).preimage measurable_snd
  simp only [coexistence, Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro x
  apply MeasurableSet.iUnion
  intro y
  exact (hI x).inter ((measurableSet_lt measurable_const (h x)).inter
    ((hI y).inter (measurableSet_lt (h y) measurable_const)))

/-- Extremality makes coexistence a zero-one event for each fixed axis. -/
public theorem coexistence_zero_one (hext : ExtremalGibbs β η) (v : Spin n) :
    fkLaw β η v (coexistence v) = 0 ∨ fkLaw β η v (coexistence v) = 1 := by
  let E := (fun p : Config d n × BondLabels d => (p.1, fkBonds β v p.1 p.2)) ⁻¹' coexistence v
  have hm : MeasurableSet E := (coex_meas d v).preimage (LabelLaw.measurable_sample β v)
  have hs (l : BondLabels d) : Tail ((fun ω => (ω,l)) ⁻¹' E) := by
    intro S ω ω' h
    exact ⟨preserve β v ω ω' l l S h (fun _ _ => rfl),
      preserve β v ω' ω l l S (fun i hi => (h i hi).symm) (fun _ _ => rfl)⟩
  have hl (ω : Config d n) : Tail (Prod.mk ω ⁻¹' E) := by
    intro S l l' h
    let A := S.image Prod.fst
    have he : ∀ e : LatticeBond d, e.1 ∉ A → l e = l' e :=
      fun e hn => h e (fun he => hn (Finset.mem_image_of_mem Prod.fst he))
    exact ⟨preserve β v ω ω l l' A (fun _ _ => rfl) he,
      preserve β v ω ω l' l A (fun _ _ => rfl) (fun e h => (he e h).symm)⟩
  rw [fkLaw, Measure.map_apply (LabelLaw.measurable_sample β v) (coex_meas d v)]
  exact joint_zero_one hext E hm hs hl

/-- The extremal conclusion of Theorem 9.1 follows from its zero-coexistence
criterion, without a simultaneous assertion over uncountably many directions. -/
public theorem exceptional_axes {μ : Measure (Config d n)}
    (huniq : ∀ ξ : Measure (Config d n), IsZeroFieldGibbsState β ξ →
      SufficientAxes (fun v => fkLaw β ξ v (coexistence v) = 0) → ξ = μ)
    (he : ExtremalGibbs β η) (hne : η ≠ μ) :
    ¬ SufficientAxes (fun v => fkLaw β η v (coexistence v) ≠ 1) := by
  intro h
  have hz : ∀ v, fkLaw β η v (coexistence v) ≠ 1 → fkLaw β η v (coexistence v) = 0 :=
    fun v => (coexistence_zero_one he v).resolve_right
  apply hne
  apply huniq η he.1
  rcases h with ⟨hn,v,hv⟩ | ⟨hn,v,w,hvw,hv,hw⟩
  · exact Or.inl ⟨hn,v,hz v hv⟩
  · exact Or.inr ⟨hn,v,w,hvw,hz v hv,hz w hw⟩

end JointTail
end XYHeisenberg
