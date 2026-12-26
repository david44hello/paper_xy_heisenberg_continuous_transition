-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.EdgeCost
public import XYHeisenberg.Proofs.ContactCases
import all XYHeisenberg.Proofs.FKTools

/-! Resampling an arbitrary finite set of bond labels preserves their joint law.
The marginal probability of each pattern is a product of the individual coins. -/

noncomputable section
open MeasureTheory Classical
open scoped ENNReal
namespace XYHeisenberg.Surgery

variable {d n : ℕ} {β : ℝ}

private instance probU : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  constructor
  rw [Measure.restrict_apply_univ, Real.volume_Icc,sub_zero,ENNReal.ofReal_one]

@[expose] public def refresh (B : Finset (LatticeBond d)) (l r : BondLabels d) : BondLabels d :=
  fun e => if e ∈ B then r e else l e

public lemma refresh_meas (B : Finset (LatticeBond d)) :
    Measurable (fun p : BondLabels d × BondLabels d => refresh B p.1 p.2) := by
  apply measurable_pi_iff.mpr
  intro e
  by_cases h : e ∈ B
  · simp only [refresh,h,↓reduceIte]
    exact (measurable_pi_apply e).comp measurable_snd
  · simp only [refresh,h,↓reduceIte]
    exact (measurable_pi_apply e).comp measurable_fst

public lemma refresh_law (B : Finset (LatticeBond d)) :
    ((iidBondLabels d).prod (iidBondLabels d)).map
      (fun p => refresh B p.1 p.2) = iidBondLabels d := by
  unfold iidBondLabels
  refine Measure.eq_infinitePi _ fun S t ht => ?_
  have he : (fun p : BondLabels d × BondLabels d => refresh B p.1 p.2) ⁻¹'
      Set.pi (S : Set (LatticeBond d)) t =
      Set.pi (↑(S \ B) : Set (LatticeBond d)) t ×ˢ Set.pi (↑(S ∩ B) : Set (LatticeBond d)) t := by
    ext p
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Finset.mem_coe,
      Finset.mem_sdiff, Finset.mem_inter, refresh]
    constructor
    · intro h
      exact ⟨fun e he => by simpa [he.2] using h e he.1,
        fun e he => by simpa [he.2] using h e he.1⟩
    · rintro ⟨hl,hr⟩ e he
      split
      · exact hr e ⟨he,‹_›⟩
      · exact hl e ⟨he,‹_›⟩
  rw [Measure.map_apply (refresh_meas B) (MeasurableSet.pi S.countable_toSet (fun e _ => ht e)),
    he,Measure.prod_prod,Measure.infinitePi_pi _ (fun e _ => ht e),
    Measure.infinitePi_pi _ (fun e _ => ht e),mul_comm, Finset.prod_inter_mul_prod_sdiff]

private def toss (β a b : ℝ) (q : Bool) : Set ℝ :=
  {t | decide (0 < a*b ∧ t < 1 - Real.exp (-2 * β * |a| * |b|)) = q}

private lemma toss_rule (hβ : 0 < β) (a b : ℝ) (q : Bool) :
    MeasurableSet (toss β a b q) ∧
      volume.restrict (Set.Icc (0:ℝ) 1) (toss β a b q) = ENNReal.ofReal (coin β a b q) := by
  by_cases h : 0 < a*b
  · let p := 1 - Real.exp (-2 * β * |a| * |b|)
    have he : coin β a b true = p := by
      simp only [coin, ↓reduceIte,max_eq_right h.le]
      rw [← abs_of_pos h,abs_mul]
      dsimp [p]
      ring_nf
    have hp := coin_range hβ a b true
    rw [he] at hp
    have hu := uniform01_lt_prob hp.1 hp.2
    have hm : MeasurableSet {t : ℝ | t < p} := measurableSet_lt measurable_id measurable_const
    cases q
    · have ht : toss β a b false = {t : ℝ | ¬ t < p} := by ext; simp [toss,h,p]
      have hc : coin β a b false = 1 - p := by
        rw [← he]; simp [coin]
      rw [ht,hc,← hu.2,ofReal_measureReal]
      exact ⟨hm.compl,rfl⟩
    · have ht : toss β a b true = {t : ℝ | t < p} := by ext; simp [toss,h,p]
      rw [ht,he]
      refine ⟨hm,?_⟩
      exact (ofReal_measureReal (μ := volume.restrict (Set.Icc (0:ℝ) 1))
        (s := {t : ℝ | t < p})).symm.trans (congrArg ENNReal.ofReal hu.1)
  · cases q <;> simp [toss,coin,h,max_eq_left (not_lt.mp h)]

public lemma pattern_probability (hβ : 0 < β) (v : Spin n) (ω : Config d n)
    (B : Finset (LatticeBond d)) (q : B → Bool) :
    iidBondLabels d {r | B.restrict (fkBonds β v ω r) = q} =
      ENNReal.ofReal (patternWeight β v ω B q) := by
  let t : B → Set ℝ := fun e => toss β (spinDot v (ω e.1.1)) (spinDot v (ω (second e))) (q e)
  have ht : MeasurableSet (Set.univ.pi t) :=
    MeasurableSet.univ_pi fun e => (toss_rule hβ _ _ _).1
  have he : {r : BondLabels d | B.restrict (fkBonds β v ω r) = q} =
      B.restrict ⁻¹' Set.univ.pi t := by
    ext r
    simp only [Set.mem_ofPred_eq,Set.mem_preimage,Set.mem_pi,Set.mem_univ,forall_true_left,
      funext_iff,t,toss,Finset.restrict,fkBonds,second]
    apply forall_congr'
    intro i
    cases q i <;> simp
  have hm : Measurable (B.restrict : BondLabels d → (B → ℝ)) :=
    measurable_pi_iff.mpr fun e => measurable_pi_apply e.1
  rw [he, ← Measure.map_apply hm ht,LabelLaw.bond_marginal,Measure.pi_pi,
    patternWeight,ENNReal.ofReal_prod_of_nonneg (fun _ _ => (coin_range hβ _ _ _).1)]
  exact Finset.prod_congr rfl fun _ _ => (toss_rule hβ _ _ _).2

end XYHeisenberg.Surgery
