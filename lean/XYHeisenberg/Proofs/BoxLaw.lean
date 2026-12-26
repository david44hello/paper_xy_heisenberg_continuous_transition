-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.SampleBoxes

/-! Identifying the labelled finite samples, first on the split channels
and then on the original iid site labels. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Classical
open scoped ENNReal
namespace XYHeisenberg.Sampling
variable {d n : ℕ}

open CodingFKG
variable {D : Finset (Site d)}

lemma flatten_three (f : Three d → ℝ) (hf : Measurable f) (C : ℝ) (hb : ∀ z, ‖f z‖ ≤ C) :
    ∫ p, f p ∂signLaw d = randoms d fun x => randoms d fun y => randoms d fun z => f (x,y,z) := by
  have hi := Integrable.of_bound (μ := signLaw d) hf.aestronglyMeasurable C (Eventually.of_forall hb)
  rw [integral_prod f hi]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hm : Measurable (fun p : Pair d => f (x,p)) :=
    hf.comp (measurable_const.prodMk measurable_id)
  exact integral_prod _ (Integrable.of_bound hm.aestronglyMeasurable C
    (Eventually.of_forall fun p => hb (x,p)))

lemma flatten_five (f : Five d → ℝ) (hf : Measurable f) (C : ℝ) (hb : ∀ z, ‖f z‖ ≤ C) :
    ∫ p, f p ∂inputs d = randoms d fun x => randoms d fun y =>
      randoms d fun z => randoms d fun u => randoms d fun v => f ((x,y),z,u,v) := by
  have hi := Integrable.of_bound (μ := inputs d) hf.aestronglyMeasurable C (Eventually.of_forall hb)
  rw [integral_prod f hi, integral_prod _ hi.integral_prod_left]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  exact flatten_three (fun t => f ((x,y),t)) (hf.comp (measurable_const.prodMk measurable_id))
    C (fun t => hb ((x,y),t))

lemma sampled_test {S : Five d → Config d n} (hm : Measurable S) (D : Finset (Site d))
    (f : (D → Spin n) → ℝ) (hf : Continuous f) :
    ∫ p, f (D.restrict (S p)) ∂inputs d =
      randoms d fun x => randoms d fun y => randoms d fun z => randoms d fun u =>
        randoms d fun v => f (D.restrict (S ((x,y),z,u,v))) := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact flatten_five _ (hf.measurable.comp (measurable_pi_iff.mpr fun j =>
    (measurable_pi_apply j.1).comp hm)) C (fun _ => hC _ (Set.mem_univ _))

def ExactBox [NeZero n] (β : ℝ) (D : Finset (Site d)) (S : Five d → Config d n) :=
  ∀ f : (D → Spin n) → ℝ, Continuous f →
    (∫ p, f (D.restrict (S p)) ∂inputs d) =
      ∫ s, f (D.restrict s) ∂zeroFieldGibbsKernel β D (fun _ => polarWall n false)

theorem exact_two (β : ℝ) (D : Finset (Site d)) : ExactBox β D (spin2 β D) := by
  intro f hf
  rw [sampled_test (spin2_meas β D) D f hf, ← two_kernel β D false f hf]
  simp only [spin2_restrict,params2,randoms_const]
  rfl

theorem exact_three (β : ℝ) (D : Finset (Site d)) : ExactBox β D (spin3 β D) := by
  intro f hf
  rw [sampled_test (spin3_meas β D) D f hf, ← three_kernel β D false f hf]
  simp only [spin3_restrict]
  rfl

lemma ExactBox.labels_test [NeZero n] {β : ℝ} {S : Five d → Config d n} (h : ExactBox β D S)
    (hm : Measurable S) (T : Finset (Site d)) (hTD : T ⊆ D)
    (f : (T → Spin n) → ℝ) (hf : Continuous f) :
    (∫ l, f (T.restrict (S (labels l))) ∂iidSiteLabels d) =
      ∫ s, f (T.restrict s) ∂zeroFieldGibbsKernel β D (fun _ => polarWall n false) := by
  have ht : Measurable (fun p => f (T.restrict (S p))) :=
    hf.measurable.comp (measurable_pi_iff.mpr fun i => (measurable_pi_apply i.1).comp hm)
  rw [← integral_map (f := fun p => f (T.restrict (S p))) labels_cont.measurable.aemeasurable
    ht.aestronglyMeasurable, labels_law]
  exact h (fun s => f fun i => s ⟨i.1,hTD i.2⟩)
    (hf.comp (continuous_pi fun i => continuous_apply (⟨i.1,hTD i.2⟩ : D)))

end XYHeisenberg.Sampling
