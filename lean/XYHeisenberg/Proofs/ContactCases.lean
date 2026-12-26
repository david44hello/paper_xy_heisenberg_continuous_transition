-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.Leaf
public import XYHeisenberg.Proofs.JointTail
import all XYHeisenberg.Proofs.StationaryCluster

noncomputable section
open MeasureTheory Classical
open scoped ENNReal
namespace XYHeisenberg.Surgery

variable {d n : ℕ} {x w y : Site d}

@[expose] public def finiteCase (v : Spin n) (M : ℕ) (x w y : Site d) :
    Set (FKSample d n) :=
  event v M x y ∩ {p | ¬ InInfiniteCluster p.2 w}

private lemma pair_event_meas (v : Spin n) (x y : Site d) :
    MeasurableSet {p : FKSample d n | oppositePair v p x y} := by
  simpa only [pairs,Set.mem_ofPred_eq,le_refl,and_true] using
    (pairs_meas v (l1Dist x y) x y)

public lemma event_meas (v : Spin n) (M : ℕ) (x y : Site d) :
    MeasurableSet (event (d := d) v M x y) :=
  (pair_event_meas v x y).inter (cut_meas v M)

public lemma finiteCase_meas (v : Spin n) (M : ℕ) (x w y : Site d) :
    MeasurableSet (finiteCase v M x w y) :=
  (event_meas v M x y).inter
    (((measurableSet_inInfiniteCluster w).preimage measurable_snd).compl)

private lemma projection_ne (β : ℝ) (v : Spin n) (ω : Config d n) (l : BondLabels d)
    (hw : InInfiniteCluster (fkBonds β v ω l) w) : spinDot v (ω w) ≠ 0 := by
  obtain ⟨a,ha,b,_,_,hadj,_⟩ := exists_infinite_deleteSet_branch
    (A := {w}) (Finset.mem_singleton_self w) hw
  have he : a = w := Finset.mem_singleton.mp ha
  subst a
  intro hz
  rcases hadj with ⟨i,rfl,h⟩ | ⟨i,hi,h⟩
  · simp [fkBonds,hz] at h
  · have hz' : spinDot v (ω (b + unitStep i)) = 0 := by rw [← hi,hz]
    simp [fkBonds,hz'] at h

/-- Resampling is needed only if w lies in a finite cluster. Otherwise
the original event already yields the contact at x,w or the pair w,y. -/
public theorem extension_of_finite {β : ℝ} (η : Measure (Config d n))
    [IsProbabilityMeasure η] (v : Spin n) (K : ℕ)
    (h : ∀ (M : ℕ) (x w y : Site d), IsNeighbor x w →
      fkLaw β η v (finiteCase v M x w y) ≤
        K * fkLaw β η v (event v (M + 2*d) w y)) :
    Extension (fkLaw β η v) v (K+1) := by
  intro M x w y hw
  let P := fkLaw β η v
  let A := event v M x w
  let B := event v (M + 2*d) w y
  let C := finiteCase v M x w y
  have hae : ∀ᵐ p ∂P, InInfiniteCluster p.2 w → spinDot v (p.1 w) ≠ 0 := by
    have ht : MeasurableSet {p : FKSample d n |
        InInfiniteCluster p.2 w → spinDot v (p.1 w) ≠ 0} := by
      have hm : Measurable (fun p : FKSample d n => spinDot v (p.1 w)) :=
        continuous_spinDot.measurable.comp
          (measurable_const.prodMk ((measurable_pi_apply w).comp measurable_fst))
      simp only [imp_iff_not_or]
      exact ((measurableSet_inInfiniteCluster w).preimage measurable_snd).compl.union
        (measurableSet_eq_fun hm measurable_const).compl
    unfold P fkLaw
    apply (ae_map_iff (LabelLaw.measurable_sample β v).aemeasurable ht).mpr
    exact ae_of_all _ fun p => projection_ne β v p.1 p.2
  have he : event v M x y ≤ᵐ[P] (A ∪ B) ∪ C := by
    filter_upwards [hae] with p hp
    intro hy
    by_cases hi : InInfiniteCluster p.2 w
    · left
      rcases lt_or_gt_of_ne (hp hi) with hneg | hpos
      · exact Or.inl ⟨⟨hy.1.1,hy.1.2.1,hi,hneg⟩,hy.2⟩
      · refine Or.inr ⟨⟨hi,hpos,hy.1.2.2⟩,?_⟩
        have hc : (contacts v p).encard ≤ M := hy.2
        exact hc.trans (Nat.cast_le.mpr (Nat.le_add_right M (2*d)))
    · exact Or.inr ⟨hy,hi⟩
  refine (measure_mono_ae he).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add (measure_union_le A B) (h M x w y hw)).trans_eq ?_
  change P A + P B + K * P B = P A + ((K+1 : ℕ) : ℝ≥0∞) * P B
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_assoc,add_comm (P B)]

end XYHeisenberg.Surgery
