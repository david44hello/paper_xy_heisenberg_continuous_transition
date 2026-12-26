-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.RadialLimit

/-! Product laws for a fixed number of independent quantile channels. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Classical
open scoped ENNReal
namespace XYHeisenberg.Sampling
variable {d n : ℕ}

open CodingSweep CodingFKG

def channel (i : ℕ) (l : SiteLabels d) : Field d := fun x => l x i
lemma channel_cont (i : ℕ) : Continuous (channel (d := d) i) :=
  continuous_pi fun x => (continuous_apply i).comp (continuous_apply x)

lemma take_channel {X : Type} [MeasurableSpace X] {f : SiteLabels d → X} (h : Measurable f) :
    (iidSiteLabels d).map (fun l => (channel 0 l, f (restFromSweep l))) =
    (iidQuantiles d).prod ((iidSiteLabels d).map f) := by
  have hm : Measurable (fun l : SiteLabels d => (prioFromSweep l, restFromSweep l)) :=
    measurable_prioFromSweep.prodMk measurable_restFromSweep
  have he := Measure.map_prod_map (iidQuantiles d) (iidSiteLabels d) measurable_id h
  rw [Measure.map_id, ← map_prioRestFromSweep, Measure.map_map (measurable_id.prodMap h) hm] at he
  exact he.symm

lemma channel_zero : (iidSiteLabels d).map (channel 0) = iidQuantiles d := by
  have hm : Measurable (fun l : SiteLabels d => (prioFromSweep l, restFromSweep l)) :=
    measurable_prioFromSweep.prodMk measurable_restFromSweep
  have : IsProbabilityMeasure (iidSiteLabels d) := LabelLaw.site_probability d
  have he := congrArg (Measure.map Prod.fst) (map_prioRestFromSweep d)
  rw [Measure.map_map measurable_fst hm, Measure.map_fst_prod,measure_univ,one_smul] at he
  exact he

lemma channel_pair :
    (iidSiteLabels d).map (fun l => (channel 0 l,channel 1 l)) =
      (iidQuantiles d).prod (iidQuantiles d) := by
  have h := take_channel (d := d) (channel_cont 0).measurable
  rw [channel_zero] at h
  exact h

abbrev Three (d : ℕ) := Field d × Field d × Field d
abbrev Five (d : ℕ) := (Field d × Field d) × Three d
abbrev signLaw (d : ℕ) := (iidQuantiles d).prod ((iidQuantiles d).prod (iidQuantiles d))
abbrev inputs (d : ℕ) := ((iidQuantiles d).prod (iidQuantiles d)).prod (signLaw d)
def labels (l : SiteLabels d) : Five d :=
  ((channel 0 l,channel 1 l), channel 2 l,channel 3 l,channel 4 l)

lemma labels_cont : Continuous (labels (d := d)) :=
  ((channel_cont 0).prodMk (channel_cont 1)).prodMk
    ((channel_cont 2).prodMk ((channel_cont 3).prodMk (channel_cont 4)))

lemma labels_law : (iidSiteLabels d).map labels = inputs d := by
  let f2 := fun l : SiteLabels d => (channel 0 l,channel 1 l)
  let f3 := fun l : SiteLabels d => (channel 0 l,f2 (restFromSweep l))
  let f4 := fun l : SiteLabels d => (channel 0 l,f3 (restFromSweep l))
  have h2 : Measurable f2 := (channel_cont 0).measurable.prodMk (channel_cont 1).measurable
  have h3 : Measurable f3 := (channel_cont 0).measurable.prodMk (h2.comp measurable_restFromSweep)
  have h4 : Measurable f4 := (channel_cont 0).measurable.prodMk (h3.comp measurable_restFromSweep)
  have he2 : (iidSiteLabels d).map f2 = (iidQuantiles d).prod (iidQuantiles d) := channel_pair
  have he3 : (iidSiteLabels d).map f3 = signLaw d := by unfold f3; rw [take_channel h2,he2]
  have he4 : (iidSiteLabels d).map f4 = (iidQuantiles d).prod (signLaw d) := by
    unfold f4; rw [take_channel h3,he3]
  have he := take_channel h4
  rw [he4] at he
  have hp := (measurePreserving_prodAssoc (iidQuantiles d) (iidQuantiles d) (signLaw d)).symm
  rw [← he] at hp
  have hh := hp.map_eq
  have h5 : Measurable (fun l : SiteLabels d => (channel 0 l,f4 (restFromSweep l))) :=
    (channel_cont 0).measurable.prodMk (h4.comp measurable_restFromSweep)
  rw [Measure.map_map hp.measurable h5] at hh
  exact hh

def noise (i : Fin n) (p : Three d) :=
  if i.val = 0 then p.1 else if i.val = 1 then p.2.1 else p.2.2

lemma noise_cont (i : Fin n) : Continuous (noise (d := d) i) := by
  unfold noise; split_ifs <;> fun_prop

lemma noise_law (i : Fin n) : (signLaw d).map (noise i) = iidQuantiles d := by
  have h2 : ((iidQuantiles d).prod (iidQuantiles d)).map Prod.fst = iidQuantiles d := by
    rw [Measure.map_fst_prod,measure_univ,one_smul]
  have h3 : ((iidQuantiles d).prod (iidQuantiles d)).map Prod.snd = iidQuantiles d := by
    rw [Measure.map_snd_prod,measure_univ,one_smul]
  unfold noise signLaw
  split_ifs
  · rw [Measure.map_fst_prod,measure_univ,one_smul]
  · rw [show (fun p : Three d => p.2.1) = Prod.fst ∘ Prod.snd from rfl,
      ← Measure.map_map measurable_fst measurable_snd,Measure.map_snd_prod,measure_univ,one_smul,h2]
  · rw [show (fun p : Three d => p.2.2) = Prod.snd ∘ Prod.snd from rfl,
      ← Measure.map_map measurable_snd measurable_snd,Measure.map_snd_prod,measure_univ,one_smul,h3]

end XYHeisenberg.Sampling
