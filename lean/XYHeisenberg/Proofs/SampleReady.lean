-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.SampleBits

/-! Combining the three stages of the approximate sampler. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Classical
open scoped ENNReal
namespace XYHeisenberg.Sampling
variable {d n : ℕ}

open CodingFKG
variable [NeZero n] {β : ℝ} {μ : Measure (Config d n)}

lemma safe_labels (H : State β μ) (ho : OrderedFirst n β d) (i : Fin n) :
    ∀ᵐ l ∂iidSiteLabels d, Safe β (target β i (labels l).1,noise i (labels l).2) := by
  have hm := target_meas (d := d) β i
  have : IsProbabilityMeasure ((pairLaw d).map (target β i)) := idIsProb_map hm
  have hu : ∀ᵐ r ∂(pairLaw d).map (target β i), (∀ x, 0 ≤ r x) ∧ HasUniqueSignGibbs β r :=
    (ae_map_iff hm.aemeasurable (measurableSet_hasUniqueSignGibbs β H.hβ)).mpr
      (target_unique H ho i)
  have hh := safe_random H.hβ hu
  have he := Measure.map_prod_map (pairLaw d) (signLaw d) hm (noise_cont i).measurable
  rw [noise_law] at he
  rw [he] at hh
  have hs : ∀ᵐ p ∂inputs d, Safe β (target β i p.1,noise i p.2) :=
    ae_of_ae_map (hm.prodMap (noise_cont i).measurable).aemeasurable hh
  rw [← labels_law] at hs
  exact ae_of_ae_map labels_cont.measurable.aemeasurable hs

lemma signs_ready (H : State β μ) (ho : OrderedFirst n β d) :
    ∀ᵐ l ∂iidSiteLabels d, BitsReady n β l := by
  have hp := good_pair H ho
  rw [show pairLaw d = (iidSiteLabels d).map (fun l => (channel 0 l,channel 1 l))
    from channel_pair.symm] at hp
  have hm : Measurable (fun l : SiteLabels d => (channel 0 l,channel 1 l)) :=
    (channel_cont 0).measurable.prodMk (channel_cont 1).measurable
  filter_upwards [ae_of_ae_map hm.aemeasurable hp,ae_all_iff.mpr (safe_labels H ho)]
    with l hl hsafe
  have hg : GoodPair n β (labels l).1 := hl
  intro x i
  obtain ⟨hag,hnt⟩ := hsafe i
  let q := noise i (labels l).2
  have ht := actual_limit H.hn H.hβ.le ho hg grows_box tendsto_const_nhds i
  obtain ⟨b,hb,hs⟩ := stabilize_signSample H.hβ
    (fun k => actual_nn β (box k) i (labels l).1) ht
    (qs := fun _ => q) (q := q) (fun _ => Eventually.of_forall fun _ => rfl)
    (Λs := box) (fun R => grows_box (box R)) (fun _ _ => true) x
    (hag x) (fun R => hnt R false) (fun R => hnt R true)
  refine ⟨b,?_,?_⟩
  · filter_upwards [hs,grows_box {x}] with k hk hx
    rw [actual_bit β _ i _ (hx (Finset.mem_singleton_self x))]
    exact hk
  intro a ha L hL
  have hv := actual_limit H.hn H.hβ.le ho hg (grows_shift x hL) (pair_tends ha) i
  obtain ⟨c,hc,hs'⟩ := stabilize_signSample H.hβ
    (fun k => actual_nn β (shiftedBox x (L k)) i (labels (a k)).1) hv
    (qs := fun k => noise i (labels (a k)).2) (q := q) (noise_agree ha i)
    (Λs := fun k => shiftedBox x (L k)) (fun R => grows_shift x hL (box R))
    (fun _ _ => true) x (hag x) (fun R => hnt R false) (fun R => hnt R true)
  obtain ⟨_,h₁,h₂⟩ := (hb.and hc).exists
  have he : b = c := h₁.1.symm.trans h₂.1
  filter_upwards [hs'] with k hk
  rw [actual_moved, he]
  exact hk

theorem coding_of_order (H : State β μ) (ho : OrderedFirst n β d) :
    ApproxFinitaryCoding μ := approximate_complete H ho (signs_ready H ho)

theorem coding_two {ν : Measure (Config d 2)} (H : State β ν) :
    ApproxFinitaryCoding ν := coding_of_order H (ordered_two H.hβ.le)

end XYHeisenberg.Sampling
