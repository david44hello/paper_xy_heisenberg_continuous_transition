-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.HarmonicGap

/-! The ordered sampler and product Lebesgue measure on the finite box. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Classical
open scoped ENNReal
namespace XYHeisenberg.Sampling
variable {d n : ℕ}

open CodingFKG

abbrev flat (D : Finset (Site d)) := Measure.pi fun _ : D => uniformIcc01

lemma int_one (xs : List (Site d)) (u : Site d → ℝ) :
    intList xs (fun _ => 1) u = 1 := by
  induction xs generalizing u with
  | nil => rfl
  | cons x xs ih => simp [intList, ih]

lemma quantile_one {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    invCDF1D (fun _ => 1) r = r := by
  have h := cdf1D_invCDF1D (w := fun _ => 1) continuous_const (fun _ => one_pos) r
  have hm := invCDF1D_mem_Icc (w := fun _ => 1) continuous_const (fun _ => one_pos) r
  simpa [cdf1D, CodingFKG.clamp01_eq_of_mem hr, CodingFKG.clamp01_eq_of_mem hm] using h

lemma unit_draw (xs : List (Site d)) (u q : Site d → ℝ) (x : Site d) (hx : x ∈ xs)
    (hq : q x ∈ Set.Icc (0 : ℝ) 1) : seqList xs (fun _ => 1) q u x = q x := by
  induction xs generalizing u with
  | nil => simp at hx
  | cons y xs ih =>
    rw [seqList]
    by_cases h : x ∈ xs
    · exact ih _ h
    have he := (List.mem_cons.mp hx).resolve_right h
    subst y
    simp only [seqList_off _ _ _ _ h, int_one, Function.update_self, quantile_one hq]

lemma flat_integral (D : Finset (Site d)) {f : (D → ℝ) → ℝ} (hf : Continuous f) :
    intList (sortedSites D) (fun u => f (D.restrict u)) (fun _ => 0) =
      ∫ t, f t ∂flat D := by
  have hr : Continuous (D.restrict : (Site d → ℝ) → D → ℝ) :=
    continuous_pi fun j => continuous_apply j.1
  have h := integral_cubeSeqSample D (W := fun _ => 1)
    continuous_const (fun _ => one_pos) (hf.comp hr)
  simp only [Function.comp_apply, one_mul, int_one, div_one] at h
  have hu : (iidQuantiles d).map D.restrict = flat D :=
    Measure.infinitePi_map_restrict (fun _ : Site d => u01)
  rw [← h, ← hu, integral_map hr.measurable.aemeasurable hf.aestronglyMeasurable]
  have ha (x : Site d) : ∀ᵐ q ∂iidQuantiles d, q x ∈ Set.Icc (0 : ℝ) 1 := by
    have hm : ∀ᵐ t ∂(iidQuantiles d).map (fun q => q x), t ∈ Set.Icc (0 : ℝ) 1 := by
      rw [iidQuantiles, Measure.infinitePi_map_eval]
      exact ae_restrict_mem measurableSet_Icc
    exact ae_of_ae_map (measurable_pi_apply x).aemeasurable hm
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.mpr ha] with q hq
  exact congrArg f (funext fun j => unit_draw _ _ _ _ (mem_sortedSites.mpr j.2) (hq j.1))

def draw (D : Finset (Site d)) (w : (D → ℝ) → ℝ) (q : Site d → ℝ) : D → ℝ :=
  D.restrict (cubeSeqSample D (fun t => w (D.restrict t)) q)

theorem draw_law {D : Finset (Site d)} {w f : (D → ℝ) → ℝ} (hw : Continuous w)
    (hp : ∀ t, 0 < w t) (hf : Continuous f) :
    ∫ q, f (draw D w q) ∂iidQuantiles d =
      (∫ t, w t * f t ∂flat D) / (∫ t, w t ∂flat D) := by
  have hr : Continuous (D.restrict : (Site d → ℝ) → D → ℝ) :=
    continuous_pi fun j => continuous_apply j.1
  exact (integral_cubeSeqSample D (hw.comp hr) (fun t => hp _) (hf.comp hr)).trans
    (congrArg₂ (· / ·) (flat_integral D (hw.mul hf)) (flat_integral D hw))

end XYHeisenberg.Sampling
