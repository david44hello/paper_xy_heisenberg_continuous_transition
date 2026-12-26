-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.SignSamples
public import XYHeisenberg.Proofs.SampleBands

/-! The sign brackets close and avoid ties simultaneously, with the
amplitude itself random. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Classical
open scoped ENNReal
namespace XYHeisenberg.Sampling
variable {d n : ℕ}

open CodingFKG
variable {β : ℝ}

lemma noTie_meas (xs : List (Site d)) {W : Field d → SignConfig d → ℝ}
    (hw : ∀ σ, Measurable (fun r => W r σ)) (b : SignConfig d) :
    MeasurableSet {p : Pair d | NoSignTie xs (W p.1) p.2 b} := by
  induction xs generalizing b with
  | nil => simp [NoSignTie]
  | cons x xs ih =>
    let t := fun p : Pair d => signThresh fun c => sumListBool xs (W p.1) (Function.update b x c)
    have h (c) : Measurable (fun p : Pair d => sumListBool xs (W p.1) (Function.update b x c)) :=
      (measurable_sumListBool_param xs hw _).comp measurable_fst
    have ht : Measurable t := (h false).div ((h false).add (h true))
    have hx : Measurable (fun p : Pair d => p.2 x) := (measurable_pi_apply x).comp measurable_snd
    have he : {p : Pair d | NoSignTie (x::xs) (W p.1) p.2 b} =
        ({p | p.2 x = t p})ᶜ ∩
        (({p | t p < p.2 x} ∩ {p | NoSignTie xs (W p.1) p.2 (Function.update b x true)}) ∪
         (({p | t p < p.2 x})ᶜ ∩ {p | NoSignTie xs (W p.1) p.2 (Function.update b x false)})) := by
      ext p
      by_cases hlt : t p < p.2 x
      · unfold t at hlt
        simp [NoSignTie,t,hlt]
      · change ¬ (signThresh fun c => sumListBool xs (W p.1)
          (Function.update b x c)) < p.2 x at hlt
        simp [NoSignTie,t,hlt]
    rw [he]
    exact (measurableSet_eq_fun hx ht).compl.inter
      (((measurableSet_lt ht hx).inter (ih _)).union ((measurableSet_lt ht hx).compl.inter (ih _)))

def Safe (β : ℝ) (p : Pair d) :=
  (∀ x : Site d, ∀ᶠ R : ℕ in atTop,
    signSample β p.1 (box R) (fun _ => false) p.2 x =
    signSample β p.1 (box R) (fun _ => true) p.2 x) ∧
  ∀ R : ℕ, ∀ b : Bool, NoSignTie (sortedSites (box R))
    (signWeight β p.1 (box R) (fun _ => b)) p.2 (fun _ => false)

lemma safe_meas (β : ℝ) : MeasurableSet {p : Pair d | Safe β p} := by
  simp only [Safe,Set.setOf_and]
  apply MeasurableSet.inter
  · simp only [eventually_atTop,Set.setOf_forall,Set.setOf_exists]
    refine MeasurableSet.iInter fun x => MeasurableSet.iUnion fun k =>
      MeasurableSet.iInter fun j : ℕ => MeasurableSet.iInter fun _ : k ≤ j => ?_
    exact measurableSet_eq_fun
      ((measurable_pi_apply x).comp (measurable_signSample_uncurry β (box j) (fun _ => false)))
      ((measurable_pi_apply x).comp (measurable_signSample_uncurry β (box j) (fun _ => true)))
  · simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun R => MeasurableSet.iInter fun b =>
      noTie_meas _ (W := fun r => signWeight β r (box R) (fun _ => b))
        (fun σ => (continuous_signWeight_amp ..).measurable) _

theorem safe_random (hβ : 0 < β) {μ : Measure (Field d)} [IsProbabilityMeasure μ]
    (hu : ∀ᵐ r ∂μ, (∀ x, 0 ≤ r x) ∧ HasUniqueSignGibbs β r) :
    ∀ᵐ p ∂μ.prod (iidQuantiles d), Safe β p := by
  rw [Measure.ae_prod_iff_ae_ae (safe_meas β)]
  filter_upwards [hu] with r hr
  filter_upwards [ae_signSample_bounds_agree_and_noSignTie hβ hr.1 hr.2] with q hq
  exact ⟨hq.1, fun R b => hq.2 R (fun _ => b)⟩

end XYHeisenberg.Sampling
