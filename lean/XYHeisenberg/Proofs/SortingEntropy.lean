-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.InformationTheory.KullbackLeibler.ChainRule
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.Composition.Lemmas
public import Mathlib.Probability.Kernel.Composition.WithDensity
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Sorting Entropy Inequality (Lemma 3.2 / S14)

Let `μ₀` be the uniform probability measure on `[0, 1]^m` (represented on `Fin m → ℝ` as the
product of `volume.restrict (Set.Icc 0 1)`). Given two probability densities `p, q` on
`[0, 1]^m` bounded above and away from zero (`0 < c ≤ p x, q x ≤ C`), there exists a
coupling `(R, T)` with marginals `P = p · μ₀` and `Q = q · μ₀` such that the coordinatewise
minimum `R ⊓ T` and maximum `R ⊔ T` satisfy
`klDiv P_min μ₀ + klDiv P_max μ₀ ≤ klDiv P μ₀ + klDiv Q μ₀`.

We also state the measurably parameterized version needed for the Heisenberg (`n = 3`)
conditional step in Section 5 (`S28`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ENNReal BigOperators

namespace XYHeisenberg

/-- Uniform probability measure on `[0, 1]`. -/
def uniformIcc01 : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

/-- Product uniform probability measure on `[0, 1]^m`. -/
def uniformCube (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi (fun _ : Fin m => uniformIcc01)

/-- Coordinatewise minimum on `Fin m → ℝ`. -/
def coordMin {m : ℕ} (p : (Fin m → ℝ) × (Fin m → ℝ)) : Fin m → ℝ :=
  fun i => min (p.1 i) (p.2 i)

/-- Coordinatewise maximum on `Fin m → ℝ`. -/
def coordMax {m : ℕ} (p : (Fin m → ℝ) × (Fin m → ℝ)) : Fin m → ℝ :=
  fun i => max (p.1 i) (p.2 i)

/-! ### Private Helpers -/

private instance uniformIcc01_isProbabilityMeasure : IsProbabilityMeasure uniformIcc01 := by
  constructor
  rw [uniformIcc01, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

private instance uniformCube_isProbabilityMeasure (m : ℕ) :
    IsProbabilityMeasure (uniformCube m) := by
  unfold uniformCube
  infer_instance

private lemma measurable_coordMin {m : ℕ} :
    Measurable (coordMin (m := m)) :=
  measurable_pi_iff.mpr fun i =>
    ((measurable_pi_apply i).comp measurable_fst).min
      ((measurable_pi_apply i).comp measurable_snd)

private lemma measurable_coordMax {m : ℕ} :
    Measurable (coordMax (m := m)) :=
  measurable_pi_iff.mpr fun i =>
    ((measurable_pi_apply i).comp measurable_fst).max
      ((measurable_pi_apply i).comp measurable_snd)

private def pushKernel {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure γ) [SFinite μ] (Φ : α × γ → β) (hΦ : Measurable Φ) :
    Kernel α β where
  toFun a := μ.map (fun u => Φ (a, u))
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have h1 : (fun a => (μ.map (fun u => Φ (a, u))) s) =
        fun a => μ (Prod.mk a ⁻¹' (Φ ⁻¹' s)) := by
      ext a
      exact Measure.map_apply (hΦ.comp measurable_prodMk_left) hs
    rw [h1]
    exact measurable_measure_prodMk_left (hΦ hs)

private lemma pushKernel_apply {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure γ) [SFinite μ] (Φ : α × γ → β) (hΦ : Measurable Φ) (a : α) :
    pushKernel μ Φ hΦ a = μ.map (fun u => Φ (a, u)) := rfl

private instance pushKernel_isMarkovKernel {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure γ) [IsProbabilityMeasure μ] (Φ : α × γ → β)
    (hΦ : Measurable Φ) : IsMarkovKernel (pushKernel μ Φ hΦ) :=
  ⟨fun a => by rw [pushKernel_apply]; infer_instance⟩

private lemma isProbabilityMeasure_withDensity_ofReal {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (p : α → ℝ) (hp_int : Integrable p ν)
    (hp_nn : ∀ x, 0 ≤ p x) (hp_prob : ∫ x, p x ∂ν = 1) :
    IsProbabilityMeasure (ν.withDensity (fun x => ENNReal.ofReal (p x))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hp_int (ae_of_all _ hp_nn), hp_prob, ENNReal.ofReal_one]

private lemma klDiv_withDensity_ofReal {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsFiniteMeasure ν] (p : α → ℝ) (hp_meas : Measurable p)
    (hp_nn : ∀ x, 0 ≤ p x)
    [IsFiniteMeasure (ν.withDensity (fun x => ENNReal.ofReal (p x)))] :
    klDiv (ν.withDensity (fun x => ENNReal.ofReal (p x))) ν =
      ∫⁻ x, ENNReal.ofReal (klFun (p x)) ∂ν := by
  have h_ac : ν.withDensity (fun x => ENNReal.ofReal (p x)) ≪ ν :=
    withDensity_absolutelyContinuous ν _
  rw [klDiv_eq_lintegral_klFun_of_ac h_ac]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_withDensity ν hp_meas.ennreal_ofReal] with x hx
  rw [hx, ENNReal.toReal_ofReal (hp_nn x)]

private lemma map_withDensity_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure α) {φ : α → β} (hφ : Measurable φ) {g : β → ℝ≥0∞} (hg : Measurable g) :
    (ν.withDensity (g ∘ φ)).map φ = (ν.map φ).withDensity g := by
  ext s hs
  rw [Measure.map_apply hφ hs, withDensity_apply _ (hφ hs), withDensity_apply _ hs,
    ← lintegral_indicator (hφ hs), ← lintegral_indicator hs,
    lintegral_map (hg.indicator hs) hφ]
  refine lintegral_congr fun x => ?_
  by_cases hx : φ x ∈ s <;> simp [Set.indicator, hx]

private lemma klDiv_map_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : α ≃ᵐ β) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  haveI : IsFiniteMeasure (μ.map e) := Measure.isFiniteMeasure_map μ e
  haveI : IsFiniteMeasure (ν.map e) := Measure.isFiniteMeasure_map ν e
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h1 : (μ.map e).map e.symm = μ := by
    rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
  have h2 : (ν.map e).map e.symm = ν := by
    rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
  calc klDiv μ ν
      = klDiv ((μ.map e).map e.symm) ((ν.map e).map e.symm) := by rw [h1, h2]
    _ ≤ klDiv (μ.map e) (ν.map e) := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable

private lemma klDiv_prod_eq_add {α : Type*} [MeasurableSpace α]
    (ρ : Measure (α × ℝ)) [IsFiniteMeasure ρ]
    (ν : Measure α) [IsFiniteMeasure ν]
    (μ₁ : Measure ℝ) [IsProbabilityMeasure μ₁] :
    klDiv ρ (ν.prod μ₁) = klDiv ρ.fst ν + klDiv ρ (ρ.fst.prod μ₁) := by
  have hdis : ρ.fst ⊗ₘ ρ.condKernel = ρ := ρ.disintegrate ρ.condKernel
  calc klDiv ρ (ν.prod μ₁)
      = klDiv (ρ.fst ⊗ₘ ρ.condKernel) (ν ⊗ₘ Kernel.const α μ₁) := by
          rw [hdis, Measure.compProd_const]
    _ = klDiv ρ.fst ν + klDiv (ρ.fst ⊗ₘ ρ.condKernel) (ρ.fst ⊗ₘ Kernel.const α μ₁) :=
          klDiv_compProd_eq_add ρ.fst ν ρ.condKernel (Kernel.const α μ₁)
    _ = klDiv ρ.fst ν + klDiv ρ (ρ.fst.prod μ₁) := by
          rw [hdis, Measure.compProd_const]

private lemma compProd_eq_prod_withDensity {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (π : Measure α) [SFinite π] (μ₁ : Measure β) [SFinite μ₁]
    (ξ : Kernel α β) [IsSFiniteKernel ξ] (h : α × β → ℝ≥0∞) (hh : Measurable h)
    (hξ : ∀ a, ξ a = μ₁.withDensity (fun b => h (a, b))) :
    π ⊗ₘ ξ = (π.prod μ₁).withDensity h := by
  ext S hS
  rw [Measure.compProd_apply hS, withDensity_apply _ hS, ← lintegral_indicator hS,
    lintegral_prod _ (hh.indicator hS).aemeasurable]
  refine lintegral_congr fun a => ?_
  rw [hξ a, withDensity_apply _ (measurable_prodMk_left hS),
    ← lintegral_indicator (measurable_prodMk_left hS)]
  refine lintegral_congr fun b => ?_
  by_cases hab : (a, b) ∈ S <;> simp [Set.indicator, hab]

/-! ### 1D Quantile Coupling Kernel -/

private lemma intervalIntegral_ite_pos_eq_max {d : ℝ → ℝ}
    (hd : IntervalIntegrable d volume 0 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..s, (if 0 < ∫ u in (0 : ℝ)..t, d u then d t else 0) =
      max (∫ u in (0 : ℝ)..s, d u) 0 := by
  let D : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, d u
  let M : ℝ → ℝ := fun t => max (D t) 0
  have hD_ac : AbsolutelyContinuousOnInterval D 0 1 :=
    hd.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hM_ac : AbsolutelyContinuousOnInterval M 0 1 :=
    (LipschitzWith.id.max_const 0).comp_absolutelyContinuousOnInterval hD_ac
  have hsub : uIcc (0 : ℝ) s ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le hs.1, uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact Icc_subset_Icc_right hs.2
  have hM_ac_s : AbsolutelyContinuousOnInterval M 0 s := hM_ac.mono hsub
  have hM0 : M 0 = 0 := by
    show max (∫ u in (0 : ℝ)..0, d u) 0 = 0
    simp
  have h_ftc : ∫ t in (0 : ℝ)..s, deriv M t = max (∫ u in (0 : ℝ)..s, d u) 0 := by
    change ∫ t in (0 : ℝ)..s, deriv M t = M s
    rw [hM_ac_s.integral_deriv_eq_sub, hM0, sub_zero]
  rw [← h_ftc]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hd.ae_hasDerivAt_integral] with t ht ht_mem
  have ht_uIcc : t ∈ uIcc (0 : ℝ) 1 := hsub (uIoc_subset_uIcc ht_mem)
  have hD_deriv : HasDerivAt D (d t) t := ht ht_uIcc 0 (by simp)
  by_cases hpos : 0 < D t
  · have h_ite : (if 0 < ∫ u in (0 : ℝ)..t, d u then d t else 0) = d t := if_pos hpos
    rw [h_ite]
    have h_ev : M =ᶠ[nhds t] D := by
      filter_upwards [hD_deriv.continuousAt (Ioi_mem_nhds hpos)] with y hy
      exact max_eq_left (le_of_lt hy)
    exact (hD_deriv.congr_of_eventuallyEq h_ev).deriv.symm
  · have h_ite : (if 0 < ∫ u in (0 : ℝ)..t, d u then d t else 0) = 0 := if_neg hpos
    rw [h_ite]
    have hle : D t ≤ 0 := not_lt.mp hpos
    have hmin : IsLocalMin M t :=
      Filter.Eventually.of_forall fun y => by
        show max (D t) 0 ≤ max (D y) 0
        rw [max_eq_right hle]
        exact le_max_right _ _
    exact hmin.deriv_eq_zero.symm

private def rawCDF {Ω : Type*} (f : Ω → ℝ → ℝ) (ω : Ω) (s : ℝ) : ℝ :=
  ∫ t in Iic s, f ω t ∂uniformIcc01

private lemma rawCDF_eq_zero_of_le_zero {Ω : Type*} (f : Ω → ℝ → ℝ) (ω : Ω) {s : ℝ} (hs : s ≤ 0) :
    rawCDF f ω s = 0 := by
  unfold rawCDF uniformIcc01
  rw [Measure.restrict_restrict measurableSet_Iic]
  have hsub : Iic s ∩ Icc (0 : ℝ) 1 ⊆ {(0 : ℝ)} := by
    intro x hx
    simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_singleton_iff] at hx ⊢
    linarith
  have hzero : volume.restrict (Iic s ∩ Icc (0 : ℝ) 1) = 0 :=
    Measure.restrict_eq_zero.mpr (measure_mono_null hsub (measure_singleton (0 : ℝ)))
  rw [hzero, integral_zero_measure]

private lemma rawCDF_eq_one_of_one_le {Ω : Type*} (f : Ω → ℝ → ℝ) (ω : Ω)
    (hf_prob : ∫ t, f ω t ∂uniformIcc01 = 1) {s : ℝ} (hs : 1 ≤ s) :
    rawCDF f ω s = 1 := by
  unfold rawCDF uniformIcc01
  rw [Measure.restrict_restrict measurableSet_Iic]
  have hinter : Iic s ∩ Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1 :=
    inter_eq_right.mpr fun x hx => le_trans hx.2 hs
  rw [hinter]
  exact hf_prob

private lemma rawCDF_eq_intervalIntegral {Ω : Type*} (f : Ω → ℝ → ℝ) (ω : Ω)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    rawCDF f ω s = ∫ t in (0 : ℝ)..s, f ω t := by
  unfold rawCDF uniformIcc01
  rw [Measure.restrict_restrict measurableSet_Iic]
  have hinter : Iic s ∩ Icc (0 : ℝ) 1 = Icc (0 : ℝ) s := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, le_trans h.2 hs.2⟩⟩
  rw [hinter, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs.1]

private lemma rawCDF_mono {Ω : Type*} (f : Ω → ℝ → ℝ) (ω : Ω)
    (hf_meas : Measurable (f ω)) {c C : ℝ} (hc : 0 < c)
    (hf_bd : ∀ t, c ≤ f ω t ∧ f ω t ≤ C) :
    Monotone (rawCDF f ω) := by
  intro a b hab
  have hint : Integrable (f ω) uniformIcc01 :=
    Integrable.of_mem_Icc c C hf_meas.aemeasurable (ae_of_all _ hf_bd)
  exact integral_mono_measure (Measure.restrict_mono (Iic_subset_Iic.mpr hab) le_rfl)
    (ae_of_all _ fun t => le_trans hc.le (hf_bd t).1) hint.integrableOn

private lemma rawCDF_continuousOn {Ω : Type*} (f : Ω → ℝ → ℝ) (ω : Ω)
    (hf_meas : Measurable (f ω)) {c C : ℝ} (hc : 0 < c)
    (hf_bd : ∀ t, c ≤ f ω t ∧ f ω t ≤ C) :
    ContinuousOn (rawCDF f ω) (Icc (0 : ℝ) 1) := by
  have hint_u : Integrable (f ω) uniformIcc01 :=
    Integrable.of_mem_Icc c C hf_meas.aemeasurable (ae_of_all _ hf_bd)
  have hint : IntervalIntegrable (f ω) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).mpr hint_u
  have hac : AbsolutelyContinuousOnInterval (fun s => ∫ t in (0 : ℝ)..s, f ω t) 0 1 :=
    hint.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have hcont : ContinuousOn (fun s => ∫ t in (0 : ℝ)..s, f ω t) (Icc (0 : ℝ) 1) := by
    simpa only [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hac.continuousOn
  exact hcont.congr fun s hs => rawCDF_eq_intervalIntegral f ω hs

private lemma measurable_uncurry_rawCDF {Ω : Type*} [MeasurableSpace Ω]
    (f : Ω → ℝ → ℝ) (hf_meas : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry (rawCDF f)) := by
  have hG_meas : Measurable
      (fun q : (Ω × ℝ) × ℝ => if q.2 ≤ q.1.2 then f q.1.1 q.2 else 0) :=
    Measurable.ite
      (measurableSet_le measurable_snd (measurable_snd.comp measurable_fst))
      (hf_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      measurable_const
  have h_int_meas : Measurable
      (fun p : Ω × ℝ => ∫ t, (if t ≤ p.2 then f p.1 t else 0) ∂uniformIcc01) :=
    hG_meas.stronglyMeasurable.integral_prod_right'.measurable
  have h_eq : Function.uncurry (rawCDF f) =
      fun p : Ω × ℝ => ∫ t, (if t ≤ p.2 then f p.1 t else 0) ∂uniformIcc01 := by
    ext ⟨ω, s⟩
    simp only [Function.uncurry_apply_pair, rawCDF, ← integral_indicator measurableSet_Iic]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    by_cases hts : t ≤ s <;> simp [Set.indicator, mem_Iic, hts]
  rw [h_eq]
  exact h_int_meas

private def invCDF {Ω : Type*} (f : Ω → ℝ → ℝ) (ω : Ω) (u : ℝ) : ℝ :=
  sInf (Icc (0 : ℝ) 1 ∩ (rawCDF f ω) ⁻¹' Ici (min u 1))

private lemma invCDF_mem {Ω : Type*} (f : Ω → ℝ → ℝ) (ω : Ω)
    (hf_meas : Measurable (f ω)) {c C : ℝ} (hc : 0 < c)
    (hf_bd : ∀ t, c ≤ f ω t ∧ f ω t ≤ C)
    (hf_prob : ∫ t, f ω t ∂uniformIcc01 = 1) (u : ℝ) :
    invCDF f ω u ∈ Icc (0 : ℝ) 1 ∧ min u 1 ≤ rawCDF f ω (invCDF f ω u) := by
  have hclosed : IsClosed (Icc (0 : ℝ) 1 ∩ (rawCDF f ω) ⁻¹' Ici (min u 1)) :=
    (rawCDF_continuousOn f ω hf_meas hc hf_bd).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  have hne : (Icc (0 : ℝ) 1 ∩ (rawCDF f ω) ⁻¹' Ici (min u 1)).Nonempty :=
    ⟨1, ⟨zero_le_one, le_rfl⟩, by
      simp only [mem_preimage, mem_Ici, rawCDF_eq_one_of_one_le f ω hf_prob le_rfl]
      exact min_le_right u 1⟩
  have hbdd : BddBelow (Icc (0 : ℝ) 1 ∩ (rawCDF f ω) ⁻¹' Ici (min u 1)) :=
    ⟨0, fun s hs => hs.1.1⟩
  exact hclosed.csInf_mem hne hbdd

private lemma invCDF_le_iff_of_mem_Icc {Ω : Type*} (f : Ω → ℝ → ℝ) (ω : Ω)
    (hf_meas : Measurable (f ω)) {c C : ℝ} (hc : 0 < c)
    (hf_bd : ∀ t, c ≤ f ω t ∧ f ω t ≤ C)
    (hf_prob : ∫ t, f ω t ∂uniformIcc01 = 1) (u : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    invCDF f ω u ≤ s ↔ min u 1 ≤ rawCDF f ω s := by
  constructor
  · intro hle
    exact le_trans (invCDF_mem f ω hf_meas hc hf_bd hf_prob u).2
      (rawCDF_mono f ω hf_meas hc hf_bd hle)
  · intro hle
    exact csInf_le ⟨0, fun t ht => ht.1.1⟩ ⟨hs, hle⟩

private lemma invCDF_le_iff_of_mem_Ioc {Ω : Type*} (f : Ω → ℝ → ℝ) (ω : Ω)
    (hf_meas : Measurable (f ω)) {c C : ℝ} (hc : 0 < c)
    (hf_bd : ∀ t, c ≤ f ω t ∧ f ω t ≤ C)
    (hf_prob : ∫ t, f ω t ∂uniformIcc01 = 1) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) (s : ℝ) :
    invCDF f ω u ≤ s ↔ u ≤ rawCDF f ω s := by
  by_cases hs0 : s < 0
  · have hmem := invCDF_mem f ω hf_meas hc hf_bd hf_prob u
    rw [rawCDF_eq_zero_of_le_zero f ω hs0.le]
    exact ⟨fun h => absurd (lt_of_lt_of_le hs0 (le_trans hmem.1.1 h)) (lt_irrefl s),
      fun h => absurd (lt_of_lt_of_le hu.1 h) (lt_irrefl (0 : ℝ))⟩
  · by_cases hs1 : 1 < s
    · have hmem := invCDF_mem f ω hf_meas hc hf_bd hf_prob u
      rw [rawCDF_eq_one_of_one_le f ω hf_prob hs1.le]
      exact ⟨fun _ => hu.2, fun _ => le_trans hmem.1.2 hs1.le⟩
    · rw [invCDF_le_iff_of_mem_Icc f ω hf_meas hc hf_bd hf_prob u ⟨not_lt.mp hs0, not_lt.mp hs1⟩,
        min_eq_left hu.2]

private lemma measurable_uncurry_invCDF {Ω : Type*} [MeasurableSpace Ω]
    (f : Ω → ℝ → ℝ) (hf_meas : Measurable (Function.uncurry f)) {c C : ℝ} (hc : 0 < c)
    (hf_bd : ∀ ω t, c ≤ f ω t ∧ f ω t ≤ C)
    (hf_prob : ∀ ω, ∫ t, f ω t ∂uniformIcc01 = 1) :
    Measurable (Function.uncurry (invCDF f)) := by
  refine measurable_of_Iic fun s => ?_
  by_cases hs0 : s < 0
  · have hemp : Function.uncurry (invCDF f) ⁻¹' Iic s = ∅ := by
      ext ⟨ω, u⟩
      simp only [mem_preimage, Function.uncurry_apply_pair, mem_Iic, mem_empty_iff_false,
        iff_false, not_le]
      exact lt_of_lt_of_le hs0
        (invCDF_mem f ω (hf_meas.comp measurable_prodMk_left) hc (hf_bd ω) (hf_prob ω) u).1.1
    rw [hemp]
    exact MeasurableSet.empty
  · by_cases hs1 : 1 < s
    · have huniv : Function.uncurry (invCDF f) ⁻¹' Iic s = univ := by
        ext ⟨ω, u⟩
        simp only [mem_preimage, Function.uncurry_apply_pair, mem_Iic, mem_univ, iff_true]
        exact le_trans
          (invCDF_mem f ω (hf_meas.comp measurable_prodMk_left) hc (hf_bd ω) (hf_prob ω) u).1.2
          hs1.le
      rw [huniv]
      exact MeasurableSet.univ
    · have hs : s ∈ Icc (0 : ℝ) 1 := ⟨not_lt.mp hs0, not_lt.mp hs1⟩
      have heq : Function.uncurry (invCDF f) ⁻¹' Iic s =
          {p : Ω × ℝ | min p.2 1 ≤ rawCDF f p.1 s} := by
        ext ⟨ω, u⟩
        simp only [mem_preimage, Function.uncurry_apply_pair, mem_Iic, mem_setOf_eq]
        exact invCDF_le_iff_of_mem_Icc f ω (hf_meas.comp measurable_prodMk_left)
          hc (hf_bd ω) (hf_prob ω) u hs
      rw [heq]
      exact measurableSet_le (measurable_snd.min measurable_const)
        ((measurable_uncurry_rawCDF f hf_meas).comp (measurable_fst.prodMk measurable_const))

private lemma uniformIcc01_apply_inter_Ioc {E : Set ℝ} (hE : MeasurableSet E) :
    uniformIcc01 E = volume (E ∩ Ioc (0 : ℝ) 1) := by
  rw [uniformIcc01, Measure.restrict_apply hE]
  have hsub : E ∩ Ioc (0 : ℝ) 1 ⊆ E ∩ Icc (0 : ℝ) 1 :=
    inter_subset_inter_right E Ioc_subset_Icc_self
  have hdiff : (E ∩ Icc (0 : ℝ) 1) \ (E ∩ Ioc (0 : ℝ) 1) ⊆ {(0 : ℝ)} := by
    intro x hx
    simp only [mem_diff, mem_inter_iff, mem_Icc, mem_Ioc, mem_singleton_iff, not_and] at hx ⊢
    have hle : x ≤ 0 := not_lt.mp fun hpos => hx.2 hx.1.1 hpos hx.1.2.2
    linarith [hx.1.2.1]
  exact (measure_eq_measure_of_null_sdiff hsub
    (measure_mono_null hdiff (measure_singleton (0 : ℝ)))).symm

private lemma uniformIcc01_map_eq_withDensity {φ h : ℝ → ℝ}
    (hφ_meas : Measurable φ) (hh_int : Integrable h uniformIcc01)
    (hh_nn : ∀ t, 0 ≤ h t) (hh_prob : ∫ t, h t ∂uniformIcc01 = 1)
    (h_galois : ∀ u ∈ Ioc (0 : ℝ) 1, ∀ s : ℝ, φ u ≤ s ↔ u ≤ ∫ t in Iic s, h t ∂uniformIcc01) :
    uniformIcc01.map φ = uniformIcc01.withDensity (fun t => ENNReal.ofReal (h t)) := by
  refine Measure.ext_of_Iic _ _ fun s => ?_
  have hy1 : ∫ t in Iic s, h t ∂uniformIcc01 ≤ 1 := by
    rw [← hh_prob]
    exact setIntegral_le_integral hh_int (ae_of_all _ hh_nn)
  rw [Measure.map_apply hφ_meas measurableSet_Iic,
    uniformIcc01_apply_inter_Ioc (hφ_meas measurableSet_Iic),
    withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal hh_int.integrableOn (ae_of_all _ hh_nn)]
  have hset : (φ ⁻¹' Iic s) ∩ Ioc (0 : ℝ) 1 = Ioc (0 : ℝ) (∫ t in Iic s, h t ∂uniformIcc01) := by
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc]
    constructor
    · rintro ⟨hφu, hu0, hu1⟩
      exact ⟨hu0, (h_galois u ⟨hu0, hu1⟩ s).mp hφu⟩
    · rintro ⟨hu0, huy⟩
      have hu1 : u ≤ 1 := le_trans huy hy1
      exact ⟨(h_galois u ⟨hu0, hu1⟩ s).mpr huy, hu0, hu1⟩
  rw [hset, Real.volume_Ioc, sub_zero]

private def hMin1d {Ω : Type*} (f g : Ω → ℝ → ℝ) (ω : Ω) (t : ℝ) : ℝ :=
  if rawCDF g ω t < rawCDF f ω t then f ω t else g ω t

private def hMax1d {Ω : Type*} (f g : Ω → ℝ → ℝ) (ω : Ω) (t : ℝ) : ℝ :=
  if rawCDF g ω t < rawCDF f ω t then g ω t else f ω t

private lemma measurable_uncurry_hMin1d {Ω : Type*} [MeasurableSpace Ω]
    (f g : Ω → ℝ → ℝ) (hf_meas : Measurable (Function.uncurry f))
    (hg_meas : Measurable (Function.uncurry g)) :
    Measurable (Function.uncurry (hMin1d f g)) := by
  have heq : Function.uncurry (hMin1d f g) =
      fun p : Ω × ℝ => if Function.uncurry (rawCDF g) p < Function.uncurry (rawCDF f) p
        then Function.uncurry f p else Function.uncurry g p := by
    ext ⟨ω, t⟩; rfl
  rw [heq]
  exact Measurable.ite
    (measurableSet_lt (measurable_uncurry_rawCDF g hg_meas) (measurable_uncurry_rawCDF f hf_meas))
    hf_meas hg_meas

private lemma measurable_uncurry_hMax1d {Ω : Type*} [MeasurableSpace Ω]
    (f g : Ω → ℝ → ℝ) (hf_meas : Measurable (Function.uncurry f))
    (hg_meas : Measurable (Function.uncurry g)) :
    Measurable (Function.uncurry (hMax1d f g)) := by
  have heq : Function.uncurry (hMax1d f g) =
      fun p : Ω × ℝ => if Function.uncurry (rawCDF g) p < Function.uncurry (rawCDF f) p
        then Function.uncurry g p else Function.uncurry f p := by
    ext ⟨ω, t⟩; rfl
  rw [heq]
  exact Measurable.ite
    (measurableSet_lt (measurable_uncurry_rawCDF g hg_meas) (measurable_uncurry_rawCDF f hf_meas))
    hg_meas hf_meas

private lemma hMin1d_bd {Ω : Type*} (f g : Ω → ℝ → ℝ) {c C : ℝ}
    (hf_bd : ∀ ω t, c ≤ f ω t ∧ f ω t ≤ C) (hg_bd : ∀ ω t, c ≤ g ω t ∧ g ω t ≤ C)
    (ω : Ω) (t : ℝ) :
    c ≤ hMin1d f g ω t ∧ hMin1d f g ω t ≤ C := by
  unfold hMin1d
  split_ifs
  · exact hf_bd ω t
  · exact hg_bd ω t

private lemma hMax1d_bd {Ω : Type*} (f g : Ω → ℝ → ℝ) {c C : ℝ}
    (hf_bd : ∀ ω t, c ≤ f ω t ∧ f ω t ≤ C) (hg_bd : ∀ ω t, c ≤ g ω t ∧ g ω t ≤ C)
    (ω : Ω) (t : ℝ) :
    c ≤ hMax1d f g ω t ∧ hMax1d f g ω t ≤ C := by
  unfold hMax1d
  split_ifs
  · exact hg_bd ω t
  · exact hf_bd ω t

private lemma hMin1d_add_hMax1d {Ω : Type*} (f g : Ω → ℝ → ℝ) (ω : Ω) (t : ℝ) :
    hMin1d f g ω t + hMax1d f g ω t = f ω t + g ω t := by
  unfold hMin1d hMax1d
  split_ifs
  · rfl
  · exact add_comm (g ω t) (f ω t)

private lemma klFun_hMin1d_add_hMax1d {Ω : Type*} (f g : Ω → ℝ → ℝ) (ω : Ω) (t : ℝ) :
    klFun (hMin1d f g ω t) + klFun (hMax1d f g ω t) = klFun (f ω t) + klFun (g ω t) := by
  unfold hMin1d hMax1d
  split_ifs
  · rfl
  · exact add_comm (klFun (g ω t)) (klFun (f ω t))

private lemma rawCDF_hMin1d {Ω : Type*} [MeasurableSpace Ω]
    (f g : Ω → ℝ → ℝ) (hf_meas : Measurable (Function.uncurry f))
    (hg_meas : Measurable (Function.uncurry g)) {c C : ℝ} (hc : 0 < c)
    (hf_bd : ∀ ω t, c ≤ f ω t ∧ f ω t ≤ C) (hg_bd : ∀ ω t, c ≤ g ω t ∧ g ω t ≤ C)
    (hf_prob : ∀ ω, ∫ t, f ω t ∂uniformIcc01 = 1)
    (hg_prob : ∀ ω, ∫ t, g ω t ∂uniformIcc01 = 1)
    (ω : Ω) (s : ℝ) :
    rawCDF (hMin1d f g) ω s = max (rawCDF f ω s) (rawCDF g ω s) := by
  have h_ic : ∀ r ∈ Icc (0 : ℝ) 1,
      rawCDF (hMin1d f g) ω r = max (rawCDF f ω r) (rawCDF g ω r) := by
    intro r hr
    have hf_w : Measurable (f ω) := hf_meas.comp measurable_prodMk_left
    have hg_w : Measurable (g ω) := hg_meas.comp measurable_prodMk_left
    have hh_w : Measurable (hMin1d f g ω) :=
      (measurable_uncurry_hMin1d f g hf_meas hg_meas).comp measurable_prodMk_left
    have hf_ii : IntervalIntegrable (f ω) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).mpr
        (Integrable.of_mem_Icc c C hf_w.aemeasurable (ae_of_all _ (hf_bd ω)))
    have hg_ii : IntervalIntegrable (g ω) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).mpr
        (Integrable.of_mem_Icc c C hg_w.aemeasurable (ae_of_all _ (hg_bd ω)))
    have hh_ii : IntervalIntegrable (hMin1d f g ω) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).mpr
        (Integrable.of_mem_Icc c C hh_w.aemeasurable (ae_of_all _ (hMin1d_bd f g hf_bd hg_bd ω)))
    have hsub : uIcc (0 : ℝ) r ⊆ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le hr.1, uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      exact Icc_subset_Icc_right hr.2
    have hf_ii_r : IntervalIntegrable (f ω) volume 0 r := hf_ii.mono_set hsub
    have hg_ii_r : IntervalIntegrable (g ω) volume 0 r := hg_ii.mono_set hsub
    have hh_ii_r : IntervalIntegrable (hMin1d f g ω) volume 0 r := hh_ii.mono_set hsub
    have h_diff : ∫ t in (0 : ℝ)..r, (hMin1d f g ω t - g ω t) =
        max (∫ u in (0 : ℝ)..r, (f ω u - g ω u)) 0 := by
      rw [← intervalIntegral_ite_pos_eq_max (hf_ii.sub hg_ii) hr]
      refine intervalIntegral.integral_congr fun t ht => ?_
      have ht_icc : t ∈ Icc (0 : ℝ) 1 := by
        rw [uIcc_of_le hr.1] at ht
        exact ⟨ht.1, le_trans ht.2 hr.2⟩
      have hsub_t : uIcc (0 : ℝ) t ⊆ uIcc (0 : ℝ) 1 := by
        rw [uIcc_of_le ht_icc.1, uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
        exact Icc_subset_Icc_right ht_icc.2
      have hfg_t : ∫ u in (0 : ℝ)..t, (f ω u - g ω u) = rawCDF f ω t - rawCDF g ω t := by
        rw [intervalIntegral.integral_sub (hf_ii.mono_set hsub_t) (hg_ii.mono_set hsub_t),
          ← rawCDF_eq_intervalIntegral f ω ht_icc, ← rawCDF_eq_intervalIntegral g ω ht_icc]
      rw [hfg_t]
      unfold hMin1d
      by_cases hlt : rawCDF g ω t < rawCDF f ω t
      · rw [if_pos hlt, if_pos (sub_pos.mpr hlt)]
      · rw [if_neg hlt, if_neg (mt sub_pos.mp hlt), sub_self]
    rw [intervalIntegral.integral_sub hh_ii_r hg_ii_r,
      intervalIntegral.integral_sub hf_ii_r hg_ii_r,
      ← rawCDF_eq_intervalIntegral (hMin1d f g) ω hr,
      ← rawCDF_eq_intervalIntegral f ω hr,
      ← rawCDF_eq_intervalIntegral g ω hr] at h_diff
    rcases le_total (rawCDF f ω r) (rawCDF g ω r) with hle | hge
    · rw [max_eq_right (sub_nonpos.mpr hle)] at h_diff
      rw [max_eq_right hle]
      linarith
    · rw [max_eq_left (sub_nonneg.mpr hge)] at h_diff
      rw [max_eq_left hge]
      linarith
  by_cases hs0 : s < 0
  · rw [rawCDF_eq_zero_of_le_zero _ _ hs0.le, rawCDF_eq_zero_of_le_zero _ _ hs0.le,
      rawCDF_eq_zero_of_le_zero _ _ hs0.le, max_self]
  · by_cases hs1 : 1 < s
    · have h1 : ∫ t, hMin1d f g ω t ∂uniformIcc01 = 1 := by
        have h_at_1 := h_ic 1 ⟨zero_le_one, le_rfl⟩
        rw [rawCDF_eq_one_of_one_le f ω (hf_prob ω) le_rfl,
          rawCDF_eq_one_of_one_le g ω (hg_prob ω) le_rfl, max_self] at h_at_1
        have hinter : Iic (1 : ℝ) ∩ Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1 :=
          inter_eq_right.mpr fun x hx => hx.2
        unfold rawCDF uniformIcc01 at h_at_1
        rwa [Measure.restrict_restrict measurableSet_Iic, hinter] at h_at_1
      rw [rawCDF_eq_one_of_one_le _ _ h1 hs1.le, rawCDF_eq_one_of_one_le _ _ (hf_prob ω) hs1.le,
        rawCDF_eq_one_of_one_le _ _ (hg_prob ω) hs1.le, max_self]
    · exact h_ic s ⟨not_lt.mp hs0, not_lt.mp hs1⟩

private lemma hMin1d_prob {Ω : Type*} [MeasurableSpace Ω]
    (f g : Ω → ℝ → ℝ) (hf_meas : Measurable (Function.uncurry f))
    (hg_meas : Measurable (Function.uncurry g)) {c C : ℝ} (hc : 0 < c)
    (hf_bd : ∀ ω t, c ≤ f ω t ∧ f ω t ≤ C) (hg_bd : ∀ ω t, c ≤ g ω t ∧ g ω t ≤ C)
    (hf_prob : ∀ ω, ∫ t, f ω t ∂uniformIcc01 = 1)
    (hg_prob : ∀ ω, ∫ t, g ω t ∂uniformIcc01 = 1) (ω : Ω) :
    ∫ t, hMin1d f g ω t ∂uniformIcc01 = 1 := by
  have h1 := rawCDF_hMin1d f g hf_meas hg_meas hc hf_bd hg_bd hf_prob hg_prob ω 1
  rw [rawCDF_eq_one_of_one_le f ω (hf_prob ω) le_rfl,
    rawCDF_eq_one_of_one_le g ω (hg_prob ω) le_rfl, max_self] at h1
  have hinter : Iic (1 : ℝ) ∩ Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1 :=
    inter_eq_right.mpr fun x hx => hx.2
  unfold rawCDF uniformIcc01 at h1
  rwa [Measure.restrict_restrict measurableSet_Iic, hinter] at h1

private lemma rawCDF_hMax1d {Ω : Type*} [MeasurableSpace Ω]
    (f g : Ω → ℝ → ℝ) (hf_meas : Measurable (Function.uncurry f))
    (hg_meas : Measurable (Function.uncurry g)) {c C : ℝ} (hc : 0 < c)
    (hf_bd : ∀ ω t, c ≤ f ω t ∧ f ω t ≤ C) (hg_bd : ∀ ω t, c ≤ g ω t ∧ g ω t ≤ C)
    (hf_prob : ∀ ω, ∫ t, f ω t ∂uniformIcc01 = 1)
    (hg_prob : ∀ ω, ∫ t, g ω t ∂uniformIcc01 = 1)
    (ω : Ω) (s : ℝ) :
    rawCDF (hMax1d f g) ω s = min (rawCDF f ω s) (rawCDF g ω s) := by
  have hf_int : Integrable (f ω) (uniformIcc01.restrict (Iic s)) :=
    (Integrable.of_mem_Icc c C (hf_meas.comp measurable_prodMk_left).aemeasurable
      (ae_of_all _ (hf_bd ω))).integrableOn
  have hg_int : Integrable (g ω) (uniformIcc01.restrict (Iic s)) :=
    (Integrable.of_mem_Icc c C (hg_meas.comp measurable_prodMk_left).aemeasurable
      (ae_of_all _ (hg_bd ω))).integrableOn
  have hmin_int : Integrable (hMin1d f g ω) (uniformIcc01.restrict (Iic s)) :=
    (Integrable.of_mem_Icc c C
      ((measurable_uncurry_hMin1d f g hf_meas hg_meas).comp measurable_prodMk_left).aemeasurable
      (ae_of_all _ (hMin1d_bd f g hf_bd hg_bd ω))).integrableOn
  have hmax_int : Integrable (hMax1d f g ω) (uniformIcc01.restrict (Iic s)) :=
    (Integrable.of_mem_Icc c C
      ((measurable_uncurry_hMax1d f g hf_meas hg_meas).comp measurable_prodMk_left).aemeasurable
      (ae_of_all _ (hMax1d_bd f g hf_bd hg_bd ω))).integrableOn
  have hsum : rawCDF (hMin1d f g) ω s + rawCDF (hMax1d f g) ω s =
      rawCDF f ω s + rawCDF g ω s := by
    unfold rawCDF
    rw [← integral_add hmin_int hmax_int, ← integral_add hf_int hg_int]
    exact integral_congr_ae (ae_of_all _ fun t => hMin1d_add_hMax1d f g ω t)
  rw [rawCDF_hMin1d f g hf_meas hg_meas hc hf_bd hg_bd hf_prob hg_prob ω s] at hsum
  rcases le_total (rawCDF f ω s) (rawCDF g ω s) with hle | hge
  · rw [max_eq_right hle] at hsum
    rw [min_eq_left hle]
    linarith
  · rw [max_eq_left hge] at hsum
    rw [min_eq_right hge]
    linarith

private lemma hMax1d_prob {Ω : Type*} [MeasurableSpace Ω]
    (f g : Ω → ℝ → ℝ) (hf_meas : Measurable (Function.uncurry f))
    (hg_meas : Measurable (Function.uncurry g)) {c C : ℝ} (hc : 0 < c)
    (hf_bd : ∀ ω t, c ≤ f ω t ∧ f ω t ≤ C) (hg_bd : ∀ ω t, c ≤ g ω t ∧ g ω t ≤ C)
    (hf_prob : ∀ ω, ∫ t, f ω t ∂uniformIcc01 = 1)
    (hg_prob : ∀ ω, ∫ t, g ω t ∂uniformIcc01 = 1) (ω : Ω) :
    ∫ t, hMax1d f g ω t ∂uniformIcc01 = 1 := by
  have h1 := rawCDF_hMax1d f g hf_meas hg_meas hc hf_bd hg_bd hf_prob hg_prob ω 1
  rw [rawCDF_eq_one_of_one_le f ω (hf_prob ω) le_rfl,
    rawCDF_eq_one_of_one_le g ω (hg_prob ω) le_rfl, min_self] at h1
  have hinter : Iic (1 : ℝ) ∩ Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1 :=
    inter_eq_right.mpr fun x hx => hx.2
  unfold rawCDF uniformIcc01 at h1
  rwa [Measure.restrict_restrict measurableSet_Iic, hinter] at h1

private theorem sorting_entropy_kernel_1d {Ω : Type*} [MeasurableSpace Ω]
    (f g : Ω → ℝ → ℝ) (hf_meas : Measurable (Function.uncurry f))
    (hg_meas : Measurable (Function.uncurry g)) {c C : ℝ} (hc : 0 < c)
    (hf_bd : ∀ ω t, c ≤ f ω t ∧ f ω t ≤ C) (hg_bd : ∀ ω t, c ≤ g ω t ∧ g ω t ≤ C)
    (hf_prob : ∀ ω, ∫ t, f ω t ∂uniformIcc01 = 1)
    (hg_prob : ∀ ω, ∫ t, g ω t ∂uniformIcc01 = 1) :
    ∃ η : Kernel Ω (ℝ × ℝ),
      IsMarkovKernel η ∧
      (∀ ω, (η ω).map Prod.fst =
        uniformIcc01.withDensity (fun t => ENNReal.ofReal (f ω t))) ∧
      (∀ ω, (η ω).map Prod.snd =
        uniformIcc01.withDensity (fun t => ENNReal.ofReal (g ω t))) ∧
      (∀ ω, (η ω).map (fun p : ℝ × ℝ => min p.1 p.2) =
        uniformIcc01.withDensity (fun t => ENNReal.ofReal (hMin1d f g ω t))) ∧
      (∀ ω, (η ω).map (fun p : ℝ × ℝ => max p.1 p.2) =
        uniformIcc01.withDensity (fun t => ENNReal.ofReal (hMax1d f g ω t))) := by
  have hinv_f_unc : Measurable (Function.uncurry (invCDF f)) :=
    measurable_uncurry_invCDF f hf_meas hc hf_bd hf_prob
  have hinv_g_unc : Measurable (Function.uncurry (invCDF g)) :=
    measurable_uncurry_invCDF g hg_meas hc hg_bd hg_prob
  have hΦ_meas : Measurable (fun q : Ω × ℝ => (invCDF f q.1 q.2, invCDF g q.1 q.2)) :=
    hinv_f_unc.prodMk hinv_g_unc
  have h_w : ∀ ω : Ω,
      Measurable (f ω) ∧ Measurable (g ω) ∧
      Measurable (invCDF f ω) ∧ Measurable (invCDF g ω) ∧
      Measurable (fun u : ℝ => (invCDF f ω u, invCDF g ω u)) := by
    intro ω
    have hmk : Measurable (Prod.mk ω : ℝ → Ω × ℝ) := measurable_prodMk_left
    have hf_raw := hf_meas.comp hmk
    have hg_raw := hg_meas.comp hmk
    have hif_raw := hinv_f_unc.comp hmk
    have hig_raw := hinv_g_unc.comp hmk
    have hf_w : Measurable (f ω) := hf_raw
    have hg_w : Measurable (g ω) := hg_raw
    have hif : Measurable (invCDF f ω) := hif_raw
    have hig : Measurable (invCDF g ω) := hig_raw
    exact ⟨hf_w, hg_w, hif, hig, hif.prodMk hig⟩
  refine ⟨pushKernel uniformIcc01 (fun q => (invCDF f q.1 q.2, invCDF g q.1 q.2)) hΦ_meas,
    inferInstance, ?_, ?_, ?_, ?_⟩
  · intro ω
    rcases h_w ω with ⟨hf_w, _, hinv_f, _, hΦ_w⟩
    rw [pushKernel_apply, Measure.map_map measurable_fst hΦ_w]
    have hcomp : (Prod.fst ∘ fun u : ℝ => (invCDF f ω u, invCDF g ω u)) = invCDF f ω := rfl
    rw [hcomp]
    exact uniformIcc01_map_eq_withDensity hinv_f
      (Integrable.of_mem_Icc c C hf_w.aemeasurable (ae_of_all _ (hf_bd ω)))
      (fun t => le_trans hc.le (hf_bd ω t).1) (hf_prob ω)
      (fun u hu s => invCDF_le_iff_of_mem_Ioc f ω hf_w hc (hf_bd ω) (hf_prob ω) hu s)
  · intro ω
    rcases h_w ω with ⟨_, hg_w, _, hinv_g, hΦ_w⟩
    rw [pushKernel_apply, Measure.map_map measurable_snd hΦ_w]
    have hcomp : (Prod.snd ∘ fun u : ℝ => (invCDF f ω u, invCDF g ω u)) = invCDF g ω := rfl
    rw [hcomp]
    exact uniformIcc01_map_eq_withDensity hinv_g
      (Integrable.of_mem_Icc c C hg_w.aemeasurable (ae_of_all _ (hg_bd ω)))
      (fun t => le_trans hc.le (hg_bd ω t).1) (hg_prob ω)
      (fun u hu s => invCDF_le_iff_of_mem_Ioc g ω hg_w hc (hg_bd ω) (hg_prob ω) hu s)
  · intro ω
    rcases h_w ω with ⟨hf_w, hg_w, hinv_f, hinv_g, hΦ_w⟩
    have hmin_pair : Measurable (fun p : ℝ × ℝ => min p.1 p.2) := measurable_fst.min measurable_snd
    rw [pushKernel_apply, Measure.map_map hmin_pair hΦ_w]
    have hcomp : ((fun p : ℝ × ℝ => min p.1 p.2) ∘ fun u : ℝ => (invCDF f ω u, invCDF g ω u)) =
        fun u : ℝ => min (invCDF f ω u) (invCDF g ω u) := rfl
    rw [hcomp]
    have hmk : Measurable (Prod.mk ω : ℝ → Ω × ℝ) := measurable_prodMk_left
    have hh_raw := (measurable_uncurry_hMin1d f g hf_meas hg_meas).comp hmk
    have hh_w : Measurable (hMin1d f g ω) := hh_raw
    refine uniformIcc01_map_eq_withDensity (hinv_f.min hinv_g)
      (Integrable.of_mem_Icc c C hh_w.aemeasurable (ae_of_all _ (hMin1d_bd f g hf_bd hg_bd ω)))
      (fun t => le_trans hc.le (hMin1d_bd f g hf_bd hg_bd ω t).1)
      (hMin1d_prob f g hf_meas hg_meas hc hf_bd hg_bd hf_prob hg_prob ω)
      (fun u hu s => ?_)
    simp only [min_le_iff,
      invCDF_le_iff_of_mem_Ioc f ω hf_w hc (hf_bd ω) (hf_prob ω) hu s,
      invCDF_le_iff_of_mem_Ioc g ω hg_w hc (hg_bd ω) (hg_prob ω) hu s, ← le_max_iff]
    rw [← rawCDF_hMin1d f g hf_meas hg_meas hc hf_bd hg_bd hf_prob hg_prob ω s]
    rfl
  · intro ω
    rcases h_w ω with ⟨hf_w, hg_w, hinv_f, hinv_g, hΦ_w⟩
    have hmax_pair : Measurable (fun p : ℝ × ℝ => max p.1 p.2) := measurable_fst.max measurable_snd
    rw [pushKernel_apply, Measure.map_map hmax_pair hΦ_w]
    have hcomp : ((fun p : ℝ × ℝ => max p.1 p.2) ∘ fun u : ℝ => (invCDF f ω u, invCDF g ω u)) =
        fun u : ℝ => max (invCDF f ω u) (invCDF g ω u) := rfl
    rw [hcomp]
    have hmk : Measurable (Prod.mk ω : ℝ → Ω × ℝ) := measurable_prodMk_left
    have hh_raw := (measurable_uncurry_hMax1d f g hf_meas hg_meas).comp hmk
    have hh_w : Measurable (hMax1d f g ω) := hh_raw
    refine uniformIcc01_map_eq_withDensity (hinv_f.max hinv_g)
      (Integrable.of_mem_Icc c C hh_w.aemeasurable (ae_of_all _ (hMax1d_bd f g hf_bd hg_bd ω)))
      (fun t => le_trans hc.le (hMax1d_bd f g hf_bd hg_bd ω t).1)
      (hMax1d_prob f g hf_meas hg_meas hc hf_bd hg_bd hf_prob hg_prob ω)
      (fun u hu s => ?_)
    simp only [max_le_iff,
      invCDF_le_iff_of_mem_Ioc f ω hf_w hc (hf_bd ω) (hf_prob ω) hu s,
      invCDF_le_iff_of_mem_Ioc g ω hg_w hc (hg_bd ω) (hg_prob ω) hu s, ← le_min_iff]
    rw [← rawCDF_hMax1d f g hf_meas hg_meas hc hf_bd hg_bd hf_prob hg_prob ω s]
    rfl

/-! ### Inductive Coordinate Splitting and KL Chain Rule -/

private def cubeSplitEquiv (m : ℕ) : (Fin (m + 1) → ℝ) ≃ᵐ (Fin m → ℝ) × ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).trans MeasurableEquiv.prodComm

private lemma cubeSplitEquiv_symm_apply (m : ℕ) (x' : Fin m → ℝ) (s : ℝ) :
    (cubeSplitEquiv m).symm (x', s) = Fin.insertNth (0 : Fin (m + 1)) s x' := rfl

private lemma measurePreserving_cubeSplitEquiv (m : ℕ) :
    MeasurePreserving (cubeSplitEquiv m) (uniformCube (m + 1))
      ((uniformCube m).prod uniformIcc01) := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0)
      (uniformCube (m + 1)) (uniformIcc01.prod (uniformCube m)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => uniformIcc01) 0
  have h2 : MeasurePreserving MeasurableEquiv.prodComm
      (uniformIcc01.prod (uniformCube m)) ((uniformCube m).prod uniformIcc01) :=
    Measure.measurePreserving_swap
  exact h2.comp h1

private lemma measurePreserving_cubeSplitEquiv_symm (m : ℕ) :
    MeasurePreserving (cubeSplitEquiv m).symm
      ((uniformCube m).prod uniformIcc01) (uniformCube (m + 1)) :=
  (measurePreserving_cubeSplitEquiv m).symm (cubeSplitEquiv m)

private lemma coordMin_cubeSplitEquiv_symm (m : ℕ) (r' t' : Fin m → ℝ) (r₀ t₀ : ℝ) :
    coordMin ((cubeSplitEquiv m).symm (r', r₀), (cubeSplitEquiv m).symm (t', t₀)) =
      (cubeSplitEquiv m).symm (coordMin (r', t'), min r₀ t₀) := by
  ext i
  rw [cubeSplitEquiv_symm_apply]
  cases i using Fin.succAboveCases (0 : Fin (m + 1)) <;>
    simp [coordMin, cubeSplitEquiv_symm_apply]

private lemma coordMax_cubeSplitEquiv_symm (m : ℕ) (r' t' : Fin m → ℝ) (r₀ t₀ : ℝ) :
    coordMax ((cubeSplitEquiv m).symm (r', r₀), (cubeSplitEquiv m).symm (t', t₀)) =
      (cubeSplitEquiv m).symm (coordMax (r', t'), max r₀ t₀) := by
  ext i
  rw [cubeSplitEquiv_symm_apply]
  cases i using Fin.succAboveCases (0 : Fin (m + 1)) <;>
    simp [coordMax, cubeSplitEquiv_symm_apply]

private def splitDensity {Ω : Type*} {m : ℕ} (p : Ω → (Fin (m + 1) → ℝ) → ℝ)
    (ω : Ω) (z : (Fin m → ℝ) × ℝ) : ℝ :=
  p ω ((cubeSplitEquiv m).symm z)

private def margDensity {Ω : Type*} {m : ℕ} (p : Ω → (Fin (m + 1) → ℝ) → ℝ)
    (ω : Ω) (x' : Fin m → ℝ) : ℝ :=
  ∫ s, splitDensity p ω (x', s) ∂uniformIcc01

private def condDensity {Ω : Type*} {m : ℕ} (p : Ω → (Fin (m + 1) → ℝ) → ℝ)
    (ω : Ω) (x' : Fin m → ℝ) (s : ℝ) : ℝ :=
  splitDensity p ω (x', s) / margDensity p ω x'

private def condLeft {Ω : Type*} {m : ℕ} (p : Ω → (Fin (m + 1) → ℝ) → ℝ)
    (w : Ω × ((Fin m → ℝ) × (Fin m → ℝ))) (s : ℝ) : ℝ :=
  condDensity p w.1 w.2.1 s

private def condRight {Ω : Type*} {m : ℕ} (q : Ω → (Fin (m + 1) → ℝ) → ℝ)
    (w : Ω × ((Fin m → ℝ) × (Fin m → ℝ))) (s : ℝ) : ℝ :=
  condDensity q w.1 w.2.2 s

private lemma measurable_uncurry_splitDensity {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (p : Ω → (Fin (m + 1) → ℝ) → ℝ) (hp_meas : Measurable (Function.uncurry p)) :
    Measurable (Function.uncurry (splitDensity p)) := by
  have heq : Function.uncurry (splitDensity p) =
      Function.uncurry p ∘
        fun q : Ω × ((Fin m → ℝ) × ℝ) => (q.1, (cubeSplitEquiv m).symm q.2) := by
    ext ⟨ω, z⟩; rfl
  rw [heq]
  exact hp_meas.comp
    (measurable_fst.prodMk ((cubeSplitEquiv m).symm.measurable.comp measurable_snd))

private lemma splitDensity_bd {Ω : Type*} {m : ℕ} (p : Ω → (Fin (m + 1) → ℝ) → ℝ)
    {c C : ℝ} (hp_bd : ∀ ω x, c ≤ p ω x ∧ p ω x ≤ C) (ω : Ω) (z : (Fin m → ℝ) × ℝ) :
    c ≤ splitDensity p ω z ∧ splitDensity p ω z ≤ C :=
  hp_bd ω ((cubeSplitEquiv m).symm z)

private lemma splitDensity_prob {Ω : Type*} {m : ℕ} (p : Ω → (Fin (m + 1) → ℝ) → ℝ)
    (hp_prob : ∀ ω, ∫ x, p ω x ∂(uniformCube (m + 1)) = 1) (ω : Ω) :
    ∫ z, splitDensity p ω z ∂((uniformCube m).prod uniformIcc01) = 1 := by
  have hmp := measurePreserving_cubeSplitEquiv_symm m
  unfold splitDensity
  rw [hmp.integral_comp (cubeSplitEquiv m).symm.measurableEmbedding (p ω)]
  exact hp_prob ω

private lemma measurable_uncurry_margDensity {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (p : Ω → (Fin (m + 1) → ℝ) → ℝ) (hp_meas : Measurable (Function.uncurry p)) :
    Measurable (Function.uncurry (margDensity p)) := by
  have h_meas : Measurable (fun q : (Ω × (Fin m → ℝ)) × ℝ => splitDensity p q.1.1 (q.1.2, q.2)) :=
    (measurable_uncurry_splitDensity p hp_meas).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have heq : Function.uncurry (margDensity p) =
      fun p' : Ω × (Fin m → ℝ) => ∫ s, splitDensity p p'.1 (p'.2, s) ∂uniformIcc01 := by
    ext ⟨ω, x'⟩; rfl
  rw [heq]
  exact h_meas.stronglyMeasurable.integral_prod_right'.measurable

private lemma margDensity_bd {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (p : Ω → (Fin (m + 1) → ℝ) → ℝ) (hp_meas : Measurable (Function.uncurry p))
    {c C : ℝ} (hp_bd : ∀ ω x, c ≤ p ω x ∧ p ω x ≤ C) (ω : Ω) (x' : Fin m → ℝ) :
    c ≤ margDensity p ω x' ∧ margDensity p ω x' ≤ C := by
  have h_meas_s : Measurable (fun s : ℝ => splitDensity p ω (x', s)) :=
    (measurable_uncurry_splitDensity p hp_meas).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hint : Integrable (fun s : ℝ => splitDensity p ω (x', s)) uniformIcc01 :=
    Integrable.of_mem_Icc c C h_meas_s.aemeasurable
      (ae_of_all _ fun s => splitDensity_bd p hp_bd ω (x', s))
  constructor
  · calc c = ∫ _ : ℝ, c ∂uniformIcc01 := by
          rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      _ ≤ ∫ s, splitDensity p ω (x', s) ∂uniformIcc01 :=
          integral_mono (integrable_const c) hint fun s => (splitDensity_bd p hp_bd ω (x', s)).1
  · calc ∫ s, splitDensity p ω (x', s) ∂uniformIcc01
      _ ≤ ∫ _ : ℝ, C ∂uniformIcc01 :=
          integral_mono hint (integrable_const C) fun s => (splitDensity_bd p hp_bd ω (x', s)).2
      _ = C := by
          rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma margDensity_prob {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (p : Ω → (Fin (m + 1) → ℝ) → ℝ) (hp_meas : Measurable (Function.uncurry p))
    {c C : ℝ} (hp_bd : ∀ ω x, c ≤ p ω x ∧ p ω x ≤ C)
    (hp_prob : ∀ ω, ∫ x, p ω x ∂(uniformCube (m + 1)) = 1) (ω : Ω) :
    ∫ x', margDensity p ω x' ∂(uniformCube m) = 1 := by
  have h_meas : Measurable (splitDensity p ω) :=
    (measurable_uncurry_splitDensity p hp_meas).comp measurable_prodMk_left
  have hint : Integrable (splitDensity p ω) ((uniformCube m).prod uniformIcc01) :=
    Integrable.of_mem_Icc c C h_meas.aemeasurable (ae_of_all _ (splitDensity_bd p hp_bd ω))
  unfold margDensity
  rw [← integral_prod (splitDensity p ω) hint]
  exact splitDensity_prob p hp_prob ω

private lemma measurable_uncurry_condLeft {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (p : Ω → (Fin (m + 1) → ℝ) → ℝ) (hp_meas : Measurable (Function.uncurry p)) :
    Measurable (Function.uncurry (condLeft p)) := by
  have h_num : Measurable
      (fun u : (Ω × ((Fin m → ℝ) × (Fin m → ℝ))) × ℝ =>
        splitDensity p u.1.1 (u.1.2.1, u.2)) :=
    (measurable_uncurry_splitDensity p hp_meas).comp
      ((measurable_fst.comp measurable_fst).prodMk
        (((measurable_fst.comp measurable_snd).comp measurable_fst).prodMk measurable_snd))
  have h_den : Measurable
      (fun u : (Ω × ((Fin m → ℝ) × (Fin m → ℝ))) × ℝ =>
        margDensity p u.1.1 u.1.2.1) :=
    (measurable_uncurry_margDensity p hp_meas).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_fst.comp measurable_snd).comp measurable_fst))
  have heq : Function.uncurry (condLeft p) =
      fun u : (Ω × ((Fin m → ℝ) × (Fin m → ℝ))) × ℝ =>
        splitDensity p u.1.1 (u.1.2.1, u.2) / margDensity p u.1.1 u.1.2.1 := by
    ext ⟨w, s⟩; rfl
  rw [heq]
  exact h_num.div h_den

private lemma measurable_uncurry_condRight {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (q : Ω → (Fin (m + 1) → ℝ) → ℝ) (hq_meas : Measurable (Function.uncurry q)) :
    Measurable (Function.uncurry (condRight q)) := by
  have h_num : Measurable
      (fun u : (Ω × ((Fin m → ℝ) × (Fin m → ℝ))) × ℝ =>
        splitDensity q u.1.1 (u.1.2.2, u.2)) :=
    (measurable_uncurry_splitDensity q hq_meas).comp
      ((measurable_fst.comp measurable_fst).prodMk
        (((measurable_snd.comp measurable_snd).comp measurable_fst).prodMk measurable_snd))
  have h_den : Measurable
      (fun u : (Ω × ((Fin m → ℝ) × (Fin m → ℝ))) × ℝ =>
        margDensity q u.1.1 u.1.2.2) :=
    (measurable_uncurry_margDensity q hq_meas).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_snd).comp measurable_fst))
  have heq : Function.uncurry (condRight q) =
      fun u : (Ω × ((Fin m → ℝ) × (Fin m → ℝ))) × ℝ =>
        splitDensity q u.1.1 (u.1.2.2, u.2) / margDensity q u.1.1 u.1.2.2 := by
    ext ⟨w, s⟩; rfl
  rw [heq]
  exact h_num.div h_den

private lemma condDensity_bd {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (p : Ω → (Fin (m + 1) → ℝ) → ℝ) (hp_meas : Measurable (Function.uncurry p))
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (hp_bd : ∀ ω x, c ≤ p ω x ∧ p ω x ≤ C)
    (ω : Ω) (x' : Fin m → ℝ) (s : ℝ) :
    c / C ≤ condDensity p ω x' s ∧ condDensity p ω x' s ≤ C / c := by
  have hm := margDensity_bd p hp_meas hp_bd ω x'
  have hs := splitDensity_bd p hp_bd ω (x', s)
  have hm_pos : 0 < margDensity p ω x' := lt_of_lt_of_le hc hm.1
  unfold condDensity
  constructor
  · rw [div_le_div_iff₀ hC hm_pos]
    exact mul_le_mul hs.1 hm.2 hm_pos.le (le_trans hc.le hs.1)
  · rw [div_le_div_iff₀ hm_pos hc]
    exact mul_le_mul hs.2 hm.1 hc.le hC.le

private lemma condDensity_prob {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (p : Ω → (Fin (m + 1) → ℝ) → ℝ) (hp_meas : Measurable (Function.uncurry p))
    {c C : ℝ} (hc : 0 < c) (hp_bd : ∀ ω x, c ≤ p ω x ∧ p ω x ≤ C)
    (ω : Ω) (x' : Fin m → ℝ) :
    ∫ s, condDensity p ω x' s ∂uniformIcc01 = 1 := by
  have hm_pos : 0 < margDensity p ω x' :=
    lt_of_lt_of_le hc (margDensity_bd p hp_meas hp_bd ω x').1
  unfold condDensity
  simp_rw [div_eq_inv_mul, ← smul_eq_mul, integral_smul, smul_eq_mul]
  change (margDensity p ω x')⁻¹ * margDensity p ω x' = 1
  exact inv_mul_cancel₀ (ne_of_gt hm_pos)

private lemma splitMeasure_eq_prod_withDensity_cond {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (p : Ω → (Fin (m + 1) → ℝ) → ℝ) (hp_meas : Measurable (Function.uncurry p))
    {c C : ℝ} (hc : 0 < c) (hp_bd : ∀ ω x, c ≤ p ω x ∧ p ω x ≤ C)
    (hp_prob : ∀ ω, ∫ x, p ω x ∂(uniformCube (m + 1)) = 1) (ω : Ω) :
    ((uniformCube m).prod uniformIcc01).withDensity
        (fun z => ENNReal.ofReal (splitDensity p ω z)) =
      (((uniformCube m).withDensity
        (fun x' => ENNReal.ofReal (margDensity p ω x'))).prod uniformIcc01).withDensity
        (fun z => ENNReal.ofReal (condDensity p ω z.1 z.2)) := by
  have hm_meas : Measurable (margDensity p ω) :=
    (measurable_uncurry_margDensity p hp_meas).comp measurable_prodMk_left
  have hs_meas : Measurable (splitDensity p ω) :=
    (measurable_uncurry_splitDensity p hp_meas).comp measurable_prodMk_left
  have hc_meas : Measurable (fun z : (Fin m → ℝ) × ℝ => condDensity p ω z.1 z.2) :=
    hs_meas.div (hm_meas.comp measurable_fst)
  have hm_int : Integrable (margDensity p ω) (uniformCube m) :=
    Integrable.of_mem_Icc c C hm_meas.aemeasurable
      (ae_of_all _ (margDensity_bd p hp_meas hp_bd ω))
  haveI : IsProbabilityMeasure ((uniformCube m).withDensity
      (fun x' => ENNReal.ofReal (margDensity p ω x'))) :=
    isProbabilityMeasure_withDensity_ofReal (uniformCube m) (margDensity p ω) hm_int
      (fun x' => le_trans hc.le (margDensity_bd p hp_meas hp_bd ω x').1)
      (margDensity_prob p hp_meas hp_bd hp_prob ω)
  have hprod : ((uniformCube m).withDensity
      (fun x' => ENNReal.ofReal (margDensity p ω x'))).prod uniformIcc01 =
      ((uniformCube m).prod uniformIcc01).withDensity
      (fun z => ENNReal.ofReal (margDensity p ω z.1)) := by
    rw [← Measure.compProd_const, Measure.withDensity_compProd hm_meas.ennreal_ofReal,
      Measure.compProd_const]
  have hm_z_raw := hm_meas.comp
    (measurable_fst : Measurable (Prod.fst : (Fin m → ℝ) × ℝ → Fin m → ℝ))
  have hm_z : Measurable (fun z : (Fin m → ℝ) × ℝ => margDensity p ω z.1) := hm_z_raw
  rw [hprod, ← withDensity_mul _ hm_z.ennreal_ofReal hc_meas.ennreal_ofReal]
  congr 1
  ext ⟨x', s⟩
  rw [Pi.mul_apply]
  have hm_pos : 0 < margDensity p ω x' :=
    lt_of_lt_of_le hc (margDensity_bd p hp_meas hp_bd ω x').1
  rw [← ENNReal.ofReal_mul hm_pos.le]
  unfold condDensity
  rw [mul_div_cancel₀ _ (ne_of_gt hm_pos)]

private lemma fst_splitMeasure_eq_margMeasure {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (p : Ω → (Fin (m + 1) → ℝ) → ℝ) (hp_meas : Measurable (Function.uncurry p))
    {c C : ℝ} (hc : 0 < c) (hp_bd : ∀ ω x, c ≤ p ω x ∧ p ω x ≤ C) (ω : Ω) :
    (((uniformCube m).prod uniformIcc01).withDensity
      (fun z => ENNReal.ofReal (splitDensity p ω z))).fst =
      (uniformCube m).withDensity (fun x' => ENNReal.ofReal (margDensity p ω x')) := by
  have hs_meas : Measurable (splitDensity p ω) :=
    (measurable_uncurry_splitDensity p hp_meas).comp measurable_prodMk_left
  ext A hA
  rw [Measure.fst_apply hA, ← prod_univ,
    withDensity_apply _ (hA.prod MeasurableSet.univ),
    setLIntegral_prod _ hs_meas.ennreal_ofReal.aemeasurable,
    withDensity_apply _ hA]
  refine lintegral_congr fun x' => ?_
  have h_meas_s : Measurable (fun s : ℝ => splitDensity p ω (x', s)) :=
    hs_meas.comp (measurable_const.prodMk measurable_id)
  have hint_s : Integrable (fun s : ℝ => splitDensity p ω (x', s)) uniformIcc01 :=
    Integrable.of_mem_Icc c C h_meas_s.aemeasurable
      (ae_of_all _ fun s => splitDensity_bd p hp_bd ω (x', s))
  rw [Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint_s
      (ae_of_all _ fun s => le_trans hc.le (splitDensity_bd p hp_bd ω (x', s)).1)]
  rfl

private lemma klDiv_splitMeasure_eq {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (p : Ω → (Fin (m + 1) → ℝ) → ℝ) (hp_meas : Measurable (Function.uncurry p))
    {c C : ℝ} (hc : 0 < c) (hp_bd : ∀ ω x, c ≤ p ω x ∧ p ω x ≤ C)
    (hp_prob : ∀ ω, ∫ x, p ω x ∂(uniformCube (m + 1)) = 1) (ω : Ω) :
    klDiv ((uniformCube (m + 1)).withDensity (fun x => ENNReal.ofReal (p ω x)))
        (uniformCube (m + 1)) =
      klDiv ((uniformCube m).withDensity (fun x' => ENNReal.ofReal (margDensity p ω x')))
        (uniformCube m) +
      ∫⁻ z, ENNReal.ofReal (klFun (condDensity p ω z.1 z.2))
        ∂(((uniformCube m).withDensity
          (fun x' => ENNReal.ofReal (margDensity p ω x'))).prod uniformIcc01) := by
  have hp_w : Measurable (p ω) := hp_meas.comp measurable_prodMk_left
  have hs_meas : Measurable (splitDensity p ω) :=
    (measurable_uncurry_splitDensity p hp_meas).comp measurable_prodMk_left
  have hm_meas : Measurable (margDensity p ω) :=
    (measurable_uncurry_margDensity p hp_meas).comp measurable_prodMk_left
  have hc_meas : Measurable (fun z : (Fin m → ℝ) × ℝ => condDensity p ω z.1 z.2) :=
    hs_meas.div (hm_meas.comp measurable_fst)
  have hp_int : Integrable (p ω) (uniformCube (m + 1)) :=
    Integrable.of_mem_Icc c C hp_w.aemeasurable (ae_of_all _ (hp_bd ω))
  haveI : IsProbabilityMeasure
      ((uniformCube (m + 1)).withDensity (fun x => ENNReal.ofReal (p ω x))) :=
    isProbabilityMeasure_withDensity_ofReal (uniformCube (m + 1)) (p ω) hp_int
      (fun x => le_trans hc.le (hp_bd ω x).1) (hp_prob ω)
  have hs_int : Integrable (splitDensity p ω) ((uniformCube m).prod uniformIcc01) :=
    Integrable.of_mem_Icc c C hs_meas.aemeasurable (ae_of_all _ (splitDensity_bd p hp_bd ω))
  haveI : IsProbabilityMeasure (((uniformCube m).prod uniformIcc01).withDensity
      (fun z => ENNReal.ofReal (splitDensity p ω z))) :=
    isProbabilityMeasure_withDensity_ofReal ((uniformCube m).prod uniformIcc01)
      (splitDensity p ω) hs_int
      (fun z => le_trans hc.le (splitDensity_bd p hp_bd ω z).1)
      (splitDensity_prob p hp_prob ω)
  have hm_int : Integrable (margDensity p ω) (uniformCube m) :=
    Integrable.of_mem_Icc c C hm_meas.aemeasurable
      (ae_of_all _ (margDensity_bd p hp_meas hp_bd ω))
  haveI : IsProbabilityMeasure
      ((uniformCube m).withDensity (fun x' => ENNReal.ofReal (margDensity p ω x'))) :=
    isProbabilityMeasure_withDensity_ofReal (uniformCube m) (margDensity p ω) hm_int
      (fun x' => le_trans hc.le (margDensity_bd p hp_meas hp_bd ω x').1)
      (margDensity_prob p hp_meas hp_bd hp_prob ω)
  have h_comp : (fun x => ENNReal.ofReal (p ω x)) =
      (fun z => ENNReal.ofReal (splitDensity p ω z)) ∘ (cubeSplitEquiv m) := by
    ext x
    simp only [Function.comp_apply, splitDensity, MeasurableEquiv.symm_apply_apply]
  have h_map_P : ((uniformCube (m + 1)).withDensity (fun x => ENNReal.ofReal (p ω x))).map
      (cubeSplitEquiv m) =
      ((uniformCube m).prod uniformIcc01).withDensity
        (fun z => ENNReal.ofReal (splitDensity p ω z)) := by
    rw [h_comp,
      map_withDensity_comp (uniformCube (m + 1)) (cubeSplitEquiv m).measurable
        hs_meas.ennreal_ofReal,
      (measurePreserving_cubeSplitEquiv m).map_eq]
  rw [← klDiv_map_equiv _ _ (cubeSplitEquiv m), h_map_P,
    (measurePreserving_cubeSplitEquiv m).map_eq,
    klDiv_prod_eq_add _ (uniformCube m) uniformIcc01,
    fst_splitMeasure_eq_margMeasure p hp_meas hc hp_bd ω]
  congr 1
  have h_cond_eq := splitMeasure_eq_prod_withDensity_cond p hp_meas hc hp_bd hp_prob ω
  haveI : IsProbabilityMeasure
      ((((uniformCube m).withDensity
        (fun x' => ENNReal.ofReal (margDensity p ω x'))).prod uniformIcc01).withDensity
        (fun z => ENNReal.ofReal (condDensity p ω z.1 z.2))) := by
    rw [← h_cond_eq]
    infer_instance
  rw [h_cond_eq]
  refine klDiv_withDensity_ofReal _ _ hc_meas fun z => ?_
  have hm_pos : 0 < margDensity p ω z.1 :=
    lt_of_lt_of_le hc (margDensity_bd p hp_meas hp_bd ω z.1).1
  exact div_nonneg (le_trans hc.le (splitDensity_bd p hp_bd ω z).1) hm_pos.le

private def pairEmbed (m : ℕ)
    (w : ((Fin m → ℝ) × (Fin m → ℝ)) × (ℝ × ℝ)) :
    (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) :=
  ((cubeSplitEquiv m).symm (w.1.1, w.2.1), (cubeSplitEquiv m).symm (w.1.2, w.2.2))

private lemma measurable_pairEmbed (m : ℕ) : Measurable (pairEmbed m) :=
  ((cubeSplitEquiv m).symm.measurable.comp
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).prodMk
    ((cubeSplitEquiv m).symm.measurable.comp
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))

private lemma marginal_coupled_step {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (p : Ω → (Fin (m + 1) → ℝ) → ℝ) (hp_meas : Measurable (Function.uncurry p))
    {c C : ℝ} (hc : 0 < c) (hp_bd : ∀ ω x, c ≤ p ω x ∧ p ω x ≤ C)
    (hp_prob : ∀ ω, ∫ x, p ω x ∂(uniformCube (m + 1)) = 1) (ω : Ω)
    (π_m : Measure ((Fin m → ℝ) × (Fin m → ℝ))) [IsProbabilityMeasure π_m]
    (η : Kernel ((Fin m → ℝ) × (Fin m → ℝ)) (ℝ × ℝ)) [IsMarkovKernel η]
    (proj_m : (Fin m → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)) (hproj_m : Measurable proj_m)
    (proj_1 : ℝ × ℝ → ℝ) (hproj_1 : Measurable proj_1)
    (proj_succ : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ))
    (hproj_succ : Measurable proj_succ)
    (h_compat : ∀ w, proj_succ (pairEmbed m w) =
      (cubeSplitEquiv m).symm (proj_m w.1, proj_1 w.2))
    (hπ_proj : π_m.map proj_m =
      (uniformCube m).withDensity (fun x' => ENNReal.ofReal (margDensity p ω x')))
    (hη_proj : ∀ rt', (η rt').map proj_1 =
      uniformIcc01.withDensity (fun s => ENNReal.ofReal (condDensity p ω (proj_m rt') s))) :
    ((π_m ⊗ₘ η).map (pairEmbed m)).map proj_succ =
      (uniformCube (m + 1)).withDensity (fun x => ENNReal.ofReal (p ω x)) := by
  have hp_w : Measurable (p ω) := hp_meas.comp measurable_prodMk_left
  have hs_meas : Measurable (splitDensity p ω) :=
    (measurable_uncurry_splitDensity p hp_meas).comp measurable_prodMk_left
  have hm_meas : Measurable (margDensity p ω) :=
    (measurable_uncurry_margDensity p hp_meas).comp measurable_prodMk_left
  have hc_meas : Measurable (fun z : (Fin m → ℝ) × ℝ => condDensity p ω z.1 z.2) :=
    hs_meas.div (hm_meas.comp measurable_fst)
  have h_chain : proj_succ ∘ pairEmbed m =
      (cubeSplitEquiv m).symm ∘ Prod.map proj_m id ∘ Prod.map id proj_1 := by
    funext w
    exact h_compat w
  rw [Measure.map_map hproj_succ (measurable_pairEmbed m), h_chain,
    ← Measure.map_map (cubeSplitEquiv m).symm.measurable
      ((hproj_m.prodMap measurable_id).comp (measurable_id.prodMap hproj_1)),
    ← Measure.map_map (hproj_m.prodMap measurable_id) (measurable_id.prodMap hproj_1),
    ← Measure.compProd_map hproj_1]
  have h_step1 : π_m ⊗ₘ (η.map proj_1) =
      (π_m.prod uniformIcc01).withDensity
        ((fun z : (Fin m → ℝ) × ℝ => ENNReal.ofReal (condDensity p ω z.1 z.2)) ∘
          Prod.map proj_m id) := by
    refine compProd_eq_prod_withDensity π_m uniformIcc01 (η.map proj_1) _
      (hc_meas.ennreal_ofReal.comp (hproj_m.prodMap measurable_id)) fun rt' => ?_
    rw [Kernel.map_apply η hproj_1 rt', hη_proj rt']
    rfl
  rw [h_step1,
    map_withDensity_comp (π_m.prod uniformIcc01) (hproj_m.prodMap measurable_id)
      hc_meas.ennreal_ofReal,
    ← Measure.map_prod_map π_m uniformIcc01 hproj_m measurable_id,
    Measure.map_id, hπ_proj,
    ← splitMeasure_eq_prod_withDensity_cond p hp_meas hc hp_bd hp_prob ω]
  have h_split_comp : (fun z => ENNReal.ofReal (splitDensity p ω z)) =
      (fun x => ENNReal.ofReal (p ω x)) ∘ (cubeSplitEquiv m).symm := rfl
  rw [h_split_comp,
    map_withDensity_comp ((uniformCube m).prod uniformIcc01) (cubeSplitEquiv m).symm.measurable
      hp_w.ennreal_ofReal,
    (measurePreserving_cubeSplitEquiv_symm m).map_eq]

private lemma klDiv_op_coupled_step {m : ℕ}
    (π_m : Measure ((Fin m → ℝ) × (Fin m → ℝ))) [IsProbabilityMeasure π_m]
    (η : Kernel ((Fin m → ℝ) × (Fin m → ℝ)) (ℝ × ℝ)) [IsMarkovKernel η]
    (op_m : (Fin m → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)) (hop_m : Measurable op_m)
    (op_1 : ℝ × ℝ → ℝ) (hop_1 : Measurable op_1)
    (op_succ : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ))
    (hop_succ : Measurable op_succ)
    (h_compat : ∀ w, op_succ (pairEmbed m w) =
      (cubeSplitEquiv m).symm (op_m w.1, op_1 w.2))
    (h_1d : ((Fin m → ℝ) × (Fin m → ℝ)) → ℝ → ℝ)
    (hh_meas : Measurable (Function.uncurry h_1d))
    (hh_nn : ∀ rt' s, 0 ≤ h_1d rt' s)
    (hη_op : ∀ rt', (η rt').map op_1 =
      uniformIcc01.withDensity (fun s => ENNReal.ofReal (h_1d rt' s))) :
    klDiv (((π_m ⊗ₘ η).map (pairEmbed m)).map op_succ) (uniformCube (m + 1)) ≤
      klDiv (π_m.map op_m) (uniformCube m) +
        ∫⁻ z, ENNReal.ofReal (klFun (h_1d z.1 z.2)) ∂(π_m.prod uniformIcc01) := by
  haveI : IsMarkovKernel (η.map op_1) := Kernel.IsMarkovKernel.map η hop_1
  have hh_z : Measurable (fun z : ((Fin m → ℝ) × (Fin m → ℝ)) × ℝ => h_1d z.1 z.2) :=
    hh_meas.comp (measurable_fst.prodMk measurable_snd)
  have h_chain : op_succ ∘ pairEmbed m =
      (cubeSplitEquiv m).symm ∘ Prod.map op_m id ∘ Prod.map id op_1 := by
    funext w
    exact h_compat w
  have h_map_op : (((π_m ⊗ₘ η).map (pairEmbed m)).map op_succ).map (cubeSplitEquiv m) =
      ((π_m ⊗ₘ (η.map op_1)).map (Prod.map op_m id)) := by
    rw [Measure.map_map hop_succ (measurable_pairEmbed m), h_chain,
      ← Measure.map_map (cubeSplitEquiv m).symm.measurable
        ((hop_m.prodMap measurable_id).comp (measurable_id.prodMap hop_1)),
      Measure.map_map (cubeSplitEquiv m).measurable (cubeSplitEquiv m).symm.measurable,
      (cubeSplitEquiv m).self_comp_symm, Measure.map_id,
      ← Measure.map_map (hop_m.prodMap measurable_id) (measurable_id.prodMap hop_1),
      ← Measure.compProd_map hop_1]
  have h_fst : ((π_m ⊗ₘ (η.map op_1)).map (Prod.map op_m id)).fst = π_m.map op_m := by
    rw [Measure.fst, Measure.map_map measurable_fst (hop_m.prodMap measurable_id)]
    have h_fst_comp : Prod.fst ∘ Prod.map op_m (id : ℝ → ℝ) = op_m ∘ Prod.fst := rfl
    rw [h_fst_comp, ← Measure.map_map hop_m measurable_fst, ← Measure.fst,
      Measure.fst_compProd π_m (η.map op_1)]
  have h_prod_map : (π_m.prod uniformIcc01).map (Prod.map op_m id) =
      (π_m.map op_m).prod uniformIcc01 := by
    rw [← Measure.map_prod_map π_m uniformIcc01 hop_m measurable_id, Measure.map_id]
  have h_nu_eq : π_m ⊗ₘ (η.map op_1) =
      (π_m.prod uniformIcc01).withDensity (fun z => ENNReal.ofReal (h_1d z.1 z.2)) := by
    refine compProd_eq_prod_withDensity π_m uniformIcc01 (η.map op_1) _
      hh_z.ennreal_ofReal fun rt' => ?_
    rw [Kernel.map_apply η hop_1 rt', hη_op rt']
  haveI : IsProbabilityMeasure
      ((π_m.prod uniformIcc01).withDensity (fun z => ENNReal.ofReal (h_1d z.1 z.2))) := by
    rw [← h_nu_eq]
    infer_instance
  rw [← klDiv_map_equiv _ _ (cubeSplitEquiv m), h_map_op,
    (measurePreserving_cubeSplitEquiv m).map_eq,
    klDiv_prod_eq_add _ (uniformCube m) uniformIcc01,
    h_fst, ← h_prod_map]
  refine add_le_add le_rfl ?_
  calc klDiv ((π_m ⊗ₘ (η.map op_1)).map (Prod.map op_m id))
        ((π_m.prod uniformIcc01).map (Prod.map op_m id))
      ≤ klDiv (π_m ⊗ₘ (η.map op_1)) (π_m.prod uniformIcc01) :=
          klDiv_map_le _ _ (hop_m.prodMap measurable_id)
    _ = ∫⁻ z, ENNReal.ofReal (klFun (h_1d z.1 z.2)) ∂(π_m.prod uniformIcc01) := by
          rw [h_nu_eq]
          exact klDiv_withDensity_ofReal (π_m.prod uniformIcc01)
            (fun z => h_1d z.1 z.2) hh_z (fun z => hh_nn z.1 z.2)

private lemma measurable_condDensity_apply {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (p : Ω → (Fin (m + 1) → ℝ) → ℝ) (hp_meas : Measurable (Function.uncurry p)) (ω : Ω) :
    Measurable (fun y : (Fin m → ℝ) × ℝ => condDensity p ω y.1 y.2) := by
  have hs_mk : Measurable (Prod.mk ω : (Fin m → ℝ) × ℝ → Ω × ((Fin m → ℝ) × ℝ)) :=
    measurable_prodMk_left
  have hm_mk : Measurable (Prod.mk ω : (Fin m → ℝ) → Ω × (Fin m → ℝ)) :=
    measurable_prodMk_left
  have hs_raw := (measurable_uncurry_splitDensity p hp_meas).comp hs_mk
  have hm_raw := (measurable_uncurry_margDensity p hp_meas).comp hm_mk
  have hs : Measurable (fun y : (Fin m → ℝ) × ℝ => splitDensity p ω (y.1, y.2)) := hs_raw
  have hm : Measurable (margDensity p ω) := hm_raw
  have hm1_raw := hm.comp
    (measurable_fst : Measurable (Prod.fst : (Fin m → ℝ) × ℝ → Fin m → ℝ))
  have hm1 : Measurable (fun y : (Fin m → ℝ) × ℝ => margDensity p ω y.1) := hm1_raw
  exact hs.div hm1

private lemma sorting_entropy_kernel_succ_kl {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (p q : Ω → (Fin (m + 1) → ℝ) → ℝ)
    (hp_meas : Measurable (Function.uncurry p)) (hq_meas : Measurable (Function.uncurry q))
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hp_bd : ∀ ω x, c ≤ p ω x ∧ p ω x ≤ C) (hq_bd : ∀ ω x, c ≤ q ω x ∧ q ω x ≤ C)
    (hp_prob : ∀ ω, ∫ x, p ω x ∂(uniformCube (m + 1)) = 1)
    (hq_prob : ∀ ω, ∫ x, q ω x ∂(uniformCube (m + 1)) = 1)
    (ω : Ω)
    (π_m : Measure ((Fin m → ℝ) × (Fin m → ℝ))) [IsProbabilityMeasure π_m]
    (ξ₁ : Kernel ((Fin m → ℝ) × (Fin m → ℝ)) (ℝ × ℝ)) [IsMarkovKernel ξ₁]
    (hπ_fst : π_m.map Prod.fst =
      (uniformCube m).withDensity (fun x' => ENNReal.ofReal (margDensity p ω x')))
    (hπ_snd : π_m.map Prod.snd =
      (uniformCube m).withDensity (fun x' => ENNReal.ofReal (margDensity q ω x')))
    (hπ_kl : klDiv (π_m.map coordMin) (uniformCube m) +
        klDiv (π_m.map coordMax) (uniformCube m) ≤
      klDiv ((uniformCube m).withDensity (fun x' => ENNReal.ofReal (margDensity p ω x')))
        (uniformCube m) +
      klDiv ((uniformCube m).withDensity (fun x' => ENNReal.ofReal (margDensity q ω x')))
        (uniformCube m))
    (hξ_min : ∀ rt', (ξ₁ rt').map (fun u : ℝ × ℝ => min u.1 u.2) =
      uniformIcc01.withDensity
        (fun s => ENNReal.ofReal (hMin1d (condLeft p) (condRight q) (ω, rt') s)))
    (hξ_max : ∀ rt', (ξ₁ rt').map (fun u : ℝ × ℝ => max u.1 u.2) =
      uniformIcc01.withDensity
        (fun s => ENNReal.ofReal (hMax1d (condLeft p) (condRight q) (ω, rt') s))) :
    klDiv (((π_m ⊗ₘ ξ₁).map (pairEmbed m)).map coordMin) (uniformCube (m + 1)) +
      klDiv (((π_m ⊗ₘ ξ₁).map (pairEmbed m)).map coordMax) (uniformCube (m + 1)) ≤
    klDiv ((uniformCube (m + 1)).withDensity (fun x => ENNReal.ofReal (p ω x)))
      (uniformCube (m + 1)) +
    klDiv ((uniformCube (m + 1)).withDensity (fun x => ENNReal.ofReal (q ω x)))
      (uniformCube (m + 1)) := by
  have h_embed : Measurable
      (fun z : ((Fin m → ℝ) × (Fin m → ℝ)) × ℝ => ((ω, z.1), z.2)) :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have h_min_raw := (measurable_uncurry_hMin1d (condLeft p) (condRight q)
    (measurable_uncurry_condLeft p hp_meas)
    (measurable_uncurry_condRight q hq_meas)).comp h_embed
  have h_min_meas : Measurable
      (Function.uncurry (fun rt' : (Fin m → ℝ) × (Fin m → ℝ) =>
        hMin1d (condLeft p) (condRight q) (ω, rt'))) := h_min_raw
  have h_max_raw := (measurable_uncurry_hMax1d (condLeft p) (condRight q)
    (measurable_uncurry_condLeft p hp_meas)
    (measurable_uncurry_condRight q hq_meas)).comp h_embed
  have h_max_meas : Measurable
      (Function.uncurry (fun rt' : (Fin m → ℝ) × (Fin m → ℝ) =>
        hMax1d (condLeft p) (condRight q) (ω, rt'))) := h_max_raw
  have hc' : 0 < c / C := div_pos hc hC
  have h_min_nn : ∀ (rt' : (Fin m → ℝ) × (Fin m → ℝ)) (s : ℝ),
      0 ≤ hMin1d (condLeft p) (condRight q) (ω, rt') s := fun rt' s =>
    le_trans hc'.le
      (hMin1d_bd (condLeft p) (condRight q)
        (fun w t => condDensity_bd p hp_meas hc hC hp_bd w.1 w.2.1 t)
        (fun w t => condDensity_bd q hq_meas hc hC hq_bd w.1 w.2.2 t) (ω, rt') s).1
  have h_max_nn : ∀ (rt' : (Fin m → ℝ) × (Fin m → ℝ)) (s : ℝ),
      0 ≤ hMax1d (condLeft p) (condRight q) (ω, rt') s := fun rt' s =>
    le_trans hc'.le
      (hMax1d_bd (condLeft p) (condRight q)
        (fun w t => condDensity_bd p hp_meas hc hC hp_bd w.1 w.2.1 t)
        (fun w t => condDensity_bd q hq_meas hc hC hq_bd w.1 w.2.2 t) (ω, rt') s).1
  have h_kl_min := klDiv_op_coupled_step π_m ξ₁
    coordMin measurable_coordMin
    (fun u : ℝ × ℝ => min u.1 u.2) (measurable_fst.min measurable_snd)
    coordMin measurable_coordMin
    (fun w => coordMin_cubeSplitEquiv_symm m w.1.1 w.1.2 w.2.1 w.2.2)
    (fun rt' => hMin1d (condLeft p) (condRight q) (ω, rt'))
    h_min_meas h_min_nn hξ_min
  have h_kl_max := klDiv_op_coupled_step π_m ξ₁
    coordMax measurable_coordMax
    (fun u : ℝ × ℝ => max u.1 u.2) (measurable_fst.max measurable_snd)
    coordMax measurable_coordMax
    (fun w => coordMax_cubeSplitEquiv_symm m w.1.1 w.1.2 w.2.1 w.2.2)
    (fun rt' => hMax1d (condLeft p) (condRight q) (ω, rt'))
    h_max_meas h_max_nn hξ_max
  have h_cond_p_meas : Measurable (fun y : (Fin m → ℝ) × ℝ => condDensity p ω y.1 y.2) :=
    measurable_condDensity_apply p hp_meas ω
  have h_cond_q_meas : Measurable (fun y : (Fin m → ℝ) × ℝ => condDensity q ω y.1 y.2) :=
    measurable_condDensity_apply q hq_meas ω
  have h_klp_raw := (measurable_klFun.comp h_cond_p_meas).ennreal_ofReal
  have h_klp_meas : Measurable
      (fun y : (Fin m → ℝ) × ℝ => ENNReal.ofReal (klFun (condDensity p ω y.1 y.2))) := h_klp_raw
  have h_klq_raw := (measurable_klFun.comp h_cond_q_meas).ennreal_ofReal
  have h_klq_meas : Measurable
      (fun y : (Fin m → ℝ) × ℝ => ENNReal.ofReal (klFun (condDensity q ω y.1 y.2))) := h_klq_raw
  have h_sum_int :
      (∫⁻ z, ENNReal.ofReal (klFun (hMin1d (condLeft p) (condRight q) (ω, z.1) z.2))
        ∂(π_m.prod uniformIcc01)) +
      (∫⁻ z, ENNReal.ofReal (klFun (hMax1d (condLeft p) (condRight q) (ω, z.1) z.2))
        ∂(π_m.prod uniformIcc01)) =
      (∫⁻ y, ENNReal.ofReal (klFun (condDensity p ω y.1 y.2))
        ∂(((uniformCube m).withDensity
          (fun x' => ENNReal.ofReal (margDensity p ω x'))).prod uniformIcc01)) +
      (∫⁻ y, ENNReal.ofReal (klFun (condDensity q ω y.1 y.2))
        ∂(((uniformCube m).withDensity
          (fun x' => ENNReal.ofReal (margDensity q ω x'))).prod uniformIcc01)) := by
    have hm0_raw := measurable_klFun.comp h_min_meas
    have hm1 : Measurable
        (fun z : ((Fin m → ℝ) × (Fin m → ℝ)) × ℝ =>
          ENNReal.ofReal (klFun (hMin1d (condLeft p) (condRight q) (ω, z.1) z.2))) :=
      hm0_raw.ennreal_ofReal
    have h_proj_fst : Measurable
        (Prod.map (Prod.fst : (Fin m → ℝ) × (Fin m → ℝ) → Fin m → ℝ) (id : ℝ → ℝ)) :=
      measurable_fst.prodMap measurable_id
    have hf1_raw := h_klp_meas.comp h_proj_fst
    have hf1 : Measurable
        (fun z : ((Fin m → ℝ) × (Fin m → ℝ)) × ℝ =>
          ENNReal.ofReal (klFun (condDensity p ω z.1.1 z.2))) := hf1_raw
    rw [← lintegral_add_left hm1]
    have h_pt : (fun z : ((Fin m → ℝ) × (Fin m → ℝ)) × ℝ =>
          ENNReal.ofReal (klFun (hMin1d (condLeft p) (condRight q) (ω, z.1) z.2)) +
          ENNReal.ofReal (klFun (hMax1d (condLeft p) (condRight q) (ω, z.1) z.2))) =
        fun z =>
          ENNReal.ofReal (klFun (condDensity p ω z.1.1 z.2)) +
          ENNReal.ofReal (klFun (condDensity q ω z.1.2 z.2)) := by
      ext z
      have hfp_nn : 0 ≤ condLeft p (ω, z.1) z.2 :=
        le_trans hc'.le (condDensity_bd p hp_meas hc hC hp_bd ω z.1.1 z.2).1
      have hgq_nn : 0 ≤ condRight q (ω, z.1) z.2 :=
        le_trans hc'.le (condDensity_bd q hq_meas hc hC hq_bd ω z.1.2 z.2).1
      rw [← ENNReal.ofReal_add (klFun_nonneg (h_min_nn z.1 z.2))
          (klFun_nonneg (h_max_nn z.1 z.2)),
        klFun_hMin1d_add_hMax1d,
        ENNReal.ofReal_add (klFun_nonneg hfp_nn) (klFun_nonneg hgq_nn)]
      rfl
    rw [h_pt, lintegral_add_left hf1]
    congr 1
    · have h_map_fst : (π_m.prod uniformIcc01).map (Prod.map Prod.fst id) =
          ((uniformCube m).withDensity
            (fun x' => ENNReal.ofReal (margDensity p ω x'))).prod uniformIcc01 := by
        rw [← Measure.map_prod_map π_m uniformIcc01 measurable_fst measurable_id,
          Measure.map_id, hπ_fst]
      rw [← h_map_fst, lintegral_map h_klp_meas h_proj_fst]
      rfl
    · have h_proj_snd : Measurable
          (Prod.map (Prod.snd : (Fin m → ℝ) × (Fin m → ℝ) → Fin m → ℝ) (id : ℝ → ℝ)) :=
        measurable_snd.prodMap measurable_id
      have h_map_snd : (π_m.prod uniformIcc01).map (Prod.map Prod.snd id) =
          ((uniformCube m).withDensity
            (fun x' => ENNReal.ofReal (margDensity q ω x'))).prod uniformIcc01 := by
        rw [← Measure.map_prod_map π_m uniformIcc01 measurable_snd measurable_id,
          Measure.map_id, hπ_snd]
      rw [← h_map_snd, lintegral_map h_klq_meas h_proj_snd]
      rfl
  rw [klDiv_splitMeasure_eq p hp_meas hc hp_bd hp_prob ω,
    klDiv_splitMeasure_eq q hq_meas hc hq_bd hq_prob ω]
  calc klDiv (((π_m ⊗ₘ ξ₁).map (pairEmbed m)).map coordMin) (uniformCube (m + 1)) +
        klDiv (((π_m ⊗ₘ ξ₁).map (pairEmbed m)).map coordMax) (uniformCube (m + 1))
      ≤ (klDiv (π_m.map coordMin) (uniformCube m) +
          ∫⁻ z, ENNReal.ofReal (klFun (hMin1d (condLeft p) (condRight q) (ω, z.1) z.2))
            ∂(π_m.prod uniformIcc01)) +
        (klDiv (π_m.map coordMax) (uniformCube m) +
          ∫⁻ z, ENNReal.ofReal (klFun (hMax1d (condLeft p) (condRight q) (ω, z.1) z.2))
            ∂(π_m.prod uniformIcc01)) :=
          add_le_add h_kl_min h_kl_max
    _ = (klDiv (π_m.map coordMin) (uniformCube m) +
          klDiv (π_m.map coordMax) (uniformCube m)) +
        ((∫⁻ z, ENNReal.ofReal (klFun (hMin1d (condLeft p) (condRight q) (ω, z.1) z.2))
            ∂(π_m.prod uniformIcc01)) +
          (∫⁻ z, ENNReal.ofReal (klFun (hMax1d (condLeft p) (condRight q) (ω, z.1) z.2))
            ∂(π_m.prod uniformIcc01))) :=
          add_add_add_comm _ _ _ _
    _ ≤ (klDiv ((uniformCube m).withDensity
            (fun x' => ENNReal.ofReal (margDensity p ω x'))) (uniformCube m) +
          klDiv ((uniformCube m).withDensity
            (fun x' => ENNReal.ofReal (margDensity q ω x'))) (uniformCube m)) +
        ((∫⁻ y, ENNReal.ofReal (klFun (condDensity p ω y.1 y.2))
            ∂(((uniformCube m).withDensity
              (fun x' => ENNReal.ofReal (margDensity p ω x'))).prod uniformIcc01)) +
          (∫⁻ y, ENNReal.ofReal (klFun (condDensity q ω y.1 y.2))
            ∂(((uniformCube m).withDensity
              (fun x' => ENNReal.ofReal (margDensity q ω x'))).prod uniformIcc01))) := by
          rw [h_sum_int]
          exact add_le_add hπ_kl le_rfl
    _ = _ := add_add_add_comm _ _ _ _

private theorem sorting_entropy_kernel_aux {Ω : Type*} [MeasurableSpace Ω] (m : ℕ)
    (p q : Ω → (Fin m → ℝ) → ℝ)
    (hp_meas : Measurable (Function.uncurry p)) (hq_meas : Measurable (Function.uncurry q))
    (c C : ℝ) (hc : 0 < c)
    (hp_bd : ∀ ω x, c ≤ p ω x ∧ p ω x ≤ C) (hq_bd : ∀ ω x, c ≤ q ω x ∧ q ω x ≤ C)
    (hp_prob : ∀ ω, ∫ x, p ω x ∂(uniformCube m) = 1)
    (hq_prob : ∀ ω, ∫ x, q ω x ∂(uniformCube m) = 1) :
    ∃ κ : Kernel Ω ((Fin m → ℝ) × (Fin m → ℝ)),
      IsMarkovKernel κ ∧
      (∀ ω, (κ ω).map Prod.fst = (uniformCube m).withDensity (fun x => ENNReal.ofReal (p ω x))) ∧
      (∀ ω, (κ ω).map Prod.snd = (uniformCube m).withDensity (fun x => ENNReal.ofReal (q ω x))) ∧
      ∀ ω,
        klDiv ((κ ω).map coordMin) (uniformCube m) + klDiv ((κ ω).map coordMax) (uniformCube m) ≤
          klDiv ((uniformCube m).withDensity (fun x => ENNReal.ofReal (p ω x))) (uniformCube m) +
          klDiv ((uniformCube m).withDensity (fun x => ENNReal.ofReal (q ω x))) (uniformCube m) := by
  revert p q hp_meas hq_meas hp_bd hq_bd hp_prob hq_prob
  induction m with
  | zero =>
    intro p q hp_meas hq_meas _ _ hp_prob hq_prob
    let x₀ : Fin 0 → ℝ := Fin.elim0
    have h_sub : ∀ x : Fin 0 → ℝ, x = x₀ := fun x => funext fun i => Fin.elim0 i
    have hμ₀ : uniformCube 0 = Measure.dirac x₀ :=
      Measure.pi_of_empty (fun _ : Fin 0 => uniformIcc01) x₀
    refine ⟨Kernel.const Ω (Measure.dirac (x₀, x₀)), inferInstance, ?_, ?_, ?_⟩
    · intro ω
      have hp_x0 : p ω x₀ = 1 := by
        have h1 := hp_prob ω
        rw [hμ₀, integral_dirac' (p ω) x₀ (hp_meas.comp measurable_prodMk_left).stronglyMeasurable]
          at h1
        exact h1
      have h_dens : (fun x : Fin 0 → ℝ => ENNReal.ofReal (p ω x)) = 1 := by
        ext x
        rw [h_sub x, hp_x0, ENNReal.ofReal_one, Pi.one_apply]
      rw [Kernel.const_apply, Measure.map_dirac' measurable_fst (x₀, x₀), h_dens,
        withDensity_one, hμ₀]
    · intro ω
      have hq_x0 : q ω x₀ = 1 := by
        have h1 := hq_prob ω
        rw [hμ₀, integral_dirac' (q ω) x₀ (hq_meas.comp measurable_prodMk_left).stronglyMeasurable]
          at h1
        exact h1
      have h_dens : (fun x : Fin 0 → ℝ => ENNReal.ofReal (q ω x)) = 1 := by
        ext x
        rw [h_sub x, hq_x0, ENNReal.ofReal_one, Pi.one_apply]
      rw [Kernel.const_apply, Measure.map_dirac' measurable_snd (x₀, x₀), h_dens,
        withDensity_one, hμ₀]
    · intro ω
      have hp_x0 : p ω x₀ = 1 := by
        have h1 := hp_prob ω
        rw [hμ₀, integral_dirac' (p ω) x₀ (hp_meas.comp measurable_prodMk_left).stronglyMeasurable]
          at h1
        exact h1
      have hq_x0 : q ω x₀ = 1 := by
        have h1 := hq_prob ω
        rw [hμ₀, integral_dirac' (q ω) x₀ (hq_meas.comp measurable_prodMk_left).stronglyMeasurable]
          at h1
        exact h1
      have hp_dens : (fun x : Fin 0 → ℝ => ENNReal.ofReal (p ω x)) = 1 := by
        ext x; rw [h_sub x, hp_x0, ENNReal.ofReal_one, Pi.one_apply]
      have hq_dens : (fun x : Fin 0 → ℝ => ENNReal.ofReal (q ω x)) = 1 := by
        ext x; rw [h_sub x, hq_x0, ENNReal.ofReal_one, Pi.one_apply]
      rw [Kernel.const_apply,
        Measure.map_dirac' measurable_coordMin (x₀, x₀), h_sub (coordMin (x₀, x₀)),
        Measure.map_dirac' measurable_coordMax (x₀, x₀), h_sub (coordMax (x₀, x₀)),
        ← hμ₀, hp_dens, hq_dens, withDensity_one, klDiv_self]
  | succ m ih =>
    intro p q hp_meas hq_meas hp_bd hq_bd hp_prob hq_prob
    by_cases hΩ : Nonempty Ω
    swap
    · haveI : IsEmpty Ω := not_nonempty_iff.mp hΩ
      let x_def : Fin (m + 1) → ℝ := fun _ => 0
      exact ⟨Kernel.const Ω (Measure.dirac (x_def, x_def)), inferInstance,
        fun ω => isEmptyElim ω, fun ω => isEmptyElim ω, fun ω => isEmptyElim ω⟩
    obtain ⟨ω₀⟩ := hΩ
    have hC : 0 < C :=
      lt_of_lt_of_le hc (le_trans (hp_bd ω₀ (fun _ => 0)).1 (hp_bd ω₀ (fun _ => 0)).2)
    obtain ⟨κ_m, hκ_m_markov, hκ_m_fst, hκ_m_snd, hκ_m_kl⟩ :=
      ih (margDensity p) (margDensity q)
        (measurable_uncurry_margDensity p hp_meas)
        (measurable_uncurry_margDensity q hq_meas)
        (margDensity_bd p hp_meas hp_bd)
        (margDensity_bd q hq_meas hq_bd)
        (margDensity_prob p hp_meas hp_bd hp_prob)
        (margDensity_prob q hq_meas hq_bd hq_prob)
    obtain ⟨η₁, hη₁_markov, hη₁_fst, hη₁_snd, hη₁_min, hη₁_max⟩ :=
      sorting_entropy_kernel_1d (condLeft p) (condRight q)
        (measurable_uncurry_condLeft p hp_meas)
        (measurable_uncurry_condRight q hq_meas)
        (div_pos hc hC)
        (fun w s => condDensity_bd p hp_meas hc hC hp_bd w.1 w.2.1 s)
        (fun w s => condDensity_bd q hq_meas hc hC hq_bd w.1 w.2.2 s)
        (fun w => condDensity_prob p hp_meas hc hp_bd w.1 w.2.1)
        (fun w => condDensity_prob q hq_meas hc hq_bd w.1 w.2.2)
    haveI : IsMarkovKernel κ_m := hκ_m_markov
    haveI : IsMarkovKernel η₁ := hη₁_markov
    haveI : IsMarkovKernel ((κ_m ⊗ₖ η₁).map (pairEmbed m)) :=
      Kernel.IsMarkovKernel.map (κ_m ⊗ₖ η₁) (measurable_pairEmbed m)
    refine ⟨(κ_m ⊗ₖ η₁).map (pairEmbed m), inferInstance, ?_, ?_, ?_⟩
    · intro ω
      rw [Kernel.map_apply _ (measurable_pairEmbed m) ω,
        Kernel.compProd_apply_eq_compProd_sectR κ_m η₁ ω]
      exact marginal_coupled_step p hp_meas hc hp_bd hp_prob ω (κ_m ω) (Kernel.sectR η₁ ω)
        Prod.fst measurable_fst Prod.fst measurable_fst Prod.fst measurable_fst
        (fun _ => rfl) (hκ_m_fst ω)
        (fun rt' => hη₁_fst (ω, rt'))
    · intro ω
      rw [Kernel.map_apply _ (measurable_pairEmbed m) ω,
        Kernel.compProd_apply_eq_compProd_sectR κ_m η₁ ω]
      exact marginal_coupled_step q hq_meas hc hq_bd hq_prob ω (κ_m ω) (Kernel.sectR η₁ ω)
        Prod.snd measurable_snd Prod.snd measurable_snd Prod.snd measurable_snd
        (fun _ => rfl) (hκ_m_snd ω)
        (fun rt' => hη₁_snd (ω, rt'))
    · intro ω
      rw [Kernel.map_apply _ (measurable_pairEmbed m) ω,
        Kernel.compProd_apply_eq_compProd_sectR κ_m η₁ ω]
      exact sorting_entropy_kernel_succ_kl p q hp_meas hq_meas hc hC hp_bd hq_bd hp_prob hq_prob
        ω (κ_m ω) (Kernel.sectR η₁ ω) (hκ_m_fst ω) (hκ_m_snd ω) (hκ_m_kl ω)
        (fun rt' => hη₁_min (ω, rt')) (fun rt' => hη₁_max (ω, rt'))

/-- **Lemma 3.2 (Sorting entropy inequality on `[0, 1]^m`)**:
For any `m : ℕ` and measurable probability densities `p, q : (Fin m → ℝ) → ℝ` with respect to
`uniformCube m` that are bounded above and away from zero (`0 < c ≤ p x, q x ≤ C`), there exists
a probability coupling `π` on `(Fin m → ℝ) × (Fin m → ℝ)` whose marginals are
`P = (uniformCube m).withDensity (fun x => ENNReal.ofReal (p x))` and
`Q = (uniformCube m).withDensity (fun x => ENNReal.ofReal (q x))`, such that
`klDiv (π.map coordMin) (uniformCube m) + klDiv (π.map coordMax) (uniformCube m) ≤ klDiv P (uniformCube m) + klDiv Q (uniformCube m)`. -/
theorem sorting_entropy_inequality (m : ℕ)
    (p q : (Fin m → ℝ) → ℝ)
    (hp_meas : Measurable p) (hq_meas : Measurable q)
    (c C : ℝ) (hc : 0 < c)
    (hp_bd : ∀ x, c ≤ p x ∧ p x ≤ C) (hq_bd : ∀ x, c ≤ q x ∧ q x ≤ C)
    (hp_prob : ∫ x, p x ∂(uniformCube m) = 1)
    (hq_prob : ∫ x, q x ∂(uniformCube m) = 1) :
    let P := (uniformCube m).withDensity (fun x => ENNReal.ofReal (p x))
    let Q := (uniformCube m).withDensity (fun x => ENNReal.ofReal (q x))
    ∃ π : Measure ((Fin m → ℝ) × (Fin m → ℝ)),
      IsProbabilityMeasure π ∧
      π.map Prod.fst = P ∧
      π.map Prod.snd = Q ∧
      klDiv (π.map coordMin) (uniformCube m) + klDiv (π.map coordMax) (uniformCube m) ≤
        klDiv P (uniformCube m) + klDiv Q (uniformCube m) := by
  have hp' : Measurable (Function.uncurry (fun _ : Unit => p)) := by
    have heq : Function.uncurry (fun _ : Unit => p) = p ∘ Prod.snd := by
      ext ⟨_, x⟩; rfl
    rw [heq]
    exact hp_meas.comp measurable_snd
  have hq' : Measurable (Function.uncurry (fun _ : Unit => q)) := by
    have heq : Function.uncurry (fun _ : Unit => q) = q ∘ Prod.snd := by
      ext ⟨_, x⟩; rfl
    rw [heq]
    exact hq_meas.comp measurable_snd
  obtain ⟨κ, hκ_markov, hκ_fst, hκ_snd, hκ_kl⟩ :=
    sorting_entropy_kernel_aux (Ω := Unit) m (fun _ => p) (fun _ => q)
      hp' hq' c C hc (fun _ => hp_bd) (fun _ => hq_bd) (fun _ => hp_prob) (fun _ => hq_prob)
  haveI : IsMarkovKernel κ := hκ_markov
  exact ⟨κ (), inferInstance, hκ_fst (), hκ_snd (), hκ_kl ()⟩

/-- **Measurably parameterized Lemma 3.2 (for `n = 3` / `S28`)**:
Given a measurable parameter space `Ω` and jointly measurable families of probability densities
`p, q : Ω → (Fin m → ℝ) → ℝ` uniformly bounded above and away from zero, there exists a Markov
kernel `κ : Kernel Ω ((Fin m → ℝ) × (Fin m → ℝ))` whose marginals at every `ω` are `P ω` and
`Q ω` and which satisfies the sorting entropy inequality at every `ω`. -/
theorem sorting_entropy_kernel {Ω : Type*} [MeasurableSpace Ω] (m : ℕ)
    (p q : Ω → (Fin m → ℝ) → ℝ)
    (hp_meas : Measurable (Function.uncurry p)) (hq_meas : Measurable (Function.uncurry q))
    (c C : ℝ) (hc : 0 < c)
    (hp_bd : ∀ ω x, c ≤ p ω x ∧ p ω x ≤ C) (hq_bd : ∀ ω x, c ≤ q ω x ∧ q ω x ≤ C)
    (hp_prob : ∀ ω, ∫ x, p ω x ∂(uniformCube m) = 1)
    (hq_prob : ∀ ω, ∫ x, q ω x ∂(uniformCube m) = 1) :
    ∃ κ : Kernel Ω ((Fin m → ℝ) × (Fin m → ℝ)),
      IsMarkovKernel κ ∧
      (∀ ω, (κ ω).map Prod.fst = (uniformCube m).withDensity (fun x => ENNReal.ofReal (p ω x))) ∧
      (∀ ω, (κ ω).map Prod.snd = (uniformCube m).withDensity (fun x => ENNReal.ofReal (q ω x))) ∧
      ∀ ω,
        klDiv ((κ ω).map coordMin) (uniformCube m) + klDiv ((κ ω).map coordMax) (uniformCube m) ≤
          klDiv ((uniformCube m).withDensity (fun x => ENNReal.ofReal (p ω x))) (uniformCube m) +
          klDiv ((uniformCube m).withDensity (fun x => ENNReal.ofReal (q ω x))) (uniformCube m) :=
  sorting_entropy_kernel_aux m p q hp_meas hq_meas c C hc hp_bd hq_bd hp_prob hq_prob

end XYHeisenberg
