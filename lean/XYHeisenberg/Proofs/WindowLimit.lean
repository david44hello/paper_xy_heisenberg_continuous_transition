-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.WindowBound

/-! A local lower bound survives in weak limits. Only the approximating
states are asked about the existence of infinite clusters. -/

noncomputable section
open MeasureTheory Filter Topology Classical
open scoped ENNReal BoundedContinuousFunction

namespace XYHeisenberg.Window
variable {d n : ℕ} {β : ℝ} {v : Spin n}

variable {X : Type*} [MeasurableSpace X]

/-- A finite replacement with positive bounded weight and continuous
dependence on the exterior preserves the limiting correlation estimate. -/
public theorem transfer {η : Measure (Config d n)} (hη : IsZeroFieldGibbsState β η)
    (h : Approximable β η v) (ρ : Measure X) [IsProbabilityMeasure ρ]
    (D Δ : Finset (Site d)) (Φ : Config d n × X → Config d n)
    (hm : Measurable Φ) (he : ∀ p i, i ∉ D → Φ p i = p.1 i)
    (hc : ∀ a, Continuous (fun s => Φ (s,a)))
    (W : Config d n × X → ℝ) (hw : Measurable W) (hwc : ∀ a, Continuous (fun s => W (s,a)))
    {B : ℝ} (hb : ∀ p, 0 ≤ W p ∧ W p ≤ B)
    (Z : Measure (Config d n) → ℝ) (hz : ∀ μ, IsZeroFieldGibbsState β μ →
      Z μ = ∫ p, W p ∂μ.prod ρ) (hpos : ∀ μ, IsZeroFieldGibbsState β μ → 0 < Z μ)
    (P : Measure (Config d n) → Measure (Config d n))
    (hp : ∀ μ, IsZeroFieldGibbsState β μ →
      P μ = ((μ.prod ρ).withDensity (fun p => ENNReal.ofReal ((Z μ)⁻¹ * W p))).map Φ)
    (F : Config d n → ℝ) (hf : Continuous F)
    (hint : ∀ μ, IsZeroFieldGibbsState β μ →
      (∫ s, F s ∂P μ) = (Z μ)⁻¹ * ∫ p, W p * F (Φ p) ∂μ.prod ρ)
    (hl : ∀ μ, IsZeroFieldGibbsState β μ →
      -2 * (fkLaw β (P μ) v).real (both v Δ) ≤ ∫ s, F s ∂P μ) :
    0 ≤ ∫ s, F s ∂P η := by
  obtain ⟨ν,hg,hlim,hv⟩ := h
  have : IsProbabilityMeasure η := hη.1
  have hprob (j : ℕ) : IsProbabilityMeasure (ν j) := (hg j).1
  have hw' (p) : |W p| ≤ |B| := by
    rw [abs_of_nonneg (hb p).1]
    exact (hb p).2.trans (le_abs_self _)
  have hZ : Tendsto (fun j => Z (ν j)) atTop (𝓝 (Z η)) := by
    rw [hz η hη]
    exact (weak_average (ρ := ρ) ν hprob hlim W hw _ hw' hwc).congr'
      (Eventually.of_forall fun j => (hz (ν j) (hg j)).symm)
  have hi := hZ.inv₀ (hpos η hη).ne'
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have htest := weak_average (ρ := ρ) ν hprob hlim (fun p => W p * F (Φ p))
    (hw.mul (hf.measurable.comp hm)) (|B| * C) (fun p => by
      rw [abs_mul]
      exact mul_le_mul (hw' p) (by simpa [Real.norm_eq_abs] using hC (Φ p) (Set.mem_univ _))
        (abs_nonneg _) (abs_nonneg _)) (fun a => (hwc a).mul (hf.comp (hc a)))
  have hconv : Tendsto (fun j => ∫ s, F s ∂P (ν j)) atTop (𝓝 (∫ s, F s ∂P η)) := by
    rw [hint η hη]
    exact (hi.mul htest).congr' (Eventually.of_forall fun j => (hint _ (hg j)).symm)
  let S := (Δ ∪ D).biUnion nnNeighbors
  have herr : Tendsto (fun j => (fkLaw β (P (ν j)) v).real (both v Δ)) atTop (𝓝 0) := by
    have ht : Tendsto (fun j => ((Z (ν j))⁻¹ * |B|) *
        (fkLaw β (ν j) v).real (both v S)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (hi.mul_const |B|).mul (hv S)
    refine squeeze_zero (fun j => measureReal_nonneg) ?_ ht
    intro j
    have hzj := (inv_pos.mpr (hpos _ (hg j))).le
    rw [hp _ (hg j)]
    exact replace_bound (ρ := ρ) β v D Δ Φ hm he (fun p => (Z (ν j))⁻¹ * W p)
      (measurable_const.mul hw) (mul_nonneg hzj (abs_nonneg _)) (fun p =>
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hw' p)) hzj)
  have hh := le_of_tendsto_of_tendsto' (herr.const_mul (-2)) hconv (fun j => hl _ (hg j))
  simpa using hh

end XYHeisenberg.Window
