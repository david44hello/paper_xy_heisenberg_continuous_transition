-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.Windows

/-! Absolute comparison for the probability of two colors after replacing
finitely many spins and changing the joint density by a bounded factor. -/

noncomputable section
open MeasureTheory Filter Topology Classical
open scoped ENNReal BoundedContinuousFunction

namespace XYHeisenberg.Window
variable {d n : ℕ} {β : ℝ} {v : Spin n}

variable {X : Type*} [MeasurableSpace X] {ρ : Measure X} [IsProbabilityMeasure ρ]
  {η : Measure (Config d n)} [IsProbabilityMeasure η]

private def chance (β : ℝ) (v : Spin n) (Δ : Finset (Site d)) (ω : Config d n) : ℝ≥0∞ :=
  iidBondLabels d {l | (ω,fkBonds β v ω l) ∈ both v Δ}

private lemma chance_meas (β : ℝ) (v : Spin n) (Δ : Finset (Site d)) :
    Measurable (chance β v Δ) := by
  have : IsProbabilityMeasure (iidBondLabels d) := LabelLaw.bond_probability d
  exact measurable_measure_prodMk_left (ν := iidBondLabels d)
    ((LabelLaw.measurable_sample β v) (both_meas v Δ))

private lemma chance_int (β : ℝ) (v : Spin n) (Δ : Finset (Site d))
    (μ : Measure (Config d n)) : fkLaw β μ v (both v Δ) = ∫⁻ ω, chance β v Δ ω ∂μ := by
  have : IsProbabilityMeasure (iidBondLabels d) := LabelLaw.bond_probability d
  rw [fkLaw,Measure.map_apply (LabelLaw.measurable_sample β v) (both_meas v Δ),
    Measure.prod_apply ((LabelLaw.measurable_sample β v) (both_meas v Δ))]
  rfl

public lemma replace_bound (β : ℝ) (v : Spin n) (D Δ : Finset (Site d))
    (Φ : Config d n × X → Config d n) (hm : Measurable Φ)
    (he : ∀ p i, i ∉ D → Φ p i = p.1 i)
    (W : Config d n × X → ℝ) (hW : Measurable W) {C : ℝ}
    (hc : 0 ≤ C) (hb : ∀ p, W p ≤ C) :
    (fkLaw β (((η.prod ρ).withDensity (fun p => ENNReal.ofReal (W p))).map Φ) v).real (both v Δ) ≤
      C * (fkLaw β η v).real (both v ((Δ ∪ D).biUnion nnNeighbors)) := by
  let S := (Δ ∪ D).biUnion nnNeighbors
  have : IsProbabilityMeasure (fkLaw β η v) := LabelLaw.fk_probability β η v
  have hle : fkLaw β (((η.prod ρ).withDensity (fun p => ENNReal.ofReal (W p))).map Φ) v
      (both v Δ) ≤ ENNReal.ofReal C * fkLaw β η v (both v S) := by
    rw [chance_int,chance_int,lintegral_map (chance_meas β v Δ) hm,
      lintegral_withDensity_eq_lintegral_mul _ hW.ennreal_ofReal (g := fun p => chance β v Δ (Φ p))
        ((chance_meas β v Δ).comp hm)]
    have hu : (∫⁻ p, chance β v S p.1 ∂η.prod ρ) = ∫⁻ ω, chance β v S ω ∂η := by
      rw [← lintegral_map (chance_meas β v S) measurable_fst,Measure.map_fst_prod,measure_univ,one_smul]
    rw [← hu,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun p => mul_le_mul' (ENNReal.ofReal_le_ofReal (hb p)) ?_
    exact measure_mono fun l => local_survival β v D Δ (Φ p) p.1 l (he p)
  have ht : ENNReal.ofReal C * fkLaw β η v (both v S) ≠ ∞ := by finiteness
  have hh := ENNReal.toReal_mono ht hle
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc] at hh
  exact hh

public lemma weak_average
    (ν : ℕ → Measure (Config d n)) (hp : ∀ j, IsProbabilityMeasure (ν j))
    (hw : ∀ g : Config d n →ᵇ ℝ,
      Tendsto (fun k => ∫ ω, g ω ∂ν k) atTop (𝓝 (∫ ω, g ω ∂η)))
    (F : Config d n × X → ℝ) (hm : Measurable F) (C : ℝ) (hb : ∀ p, |F p| ≤ C)
    (hcont : ∀ a, Continuous (fun ω => F (ω,a))) :
    Tendsto (fun k => ∫ p, F p ∂(ν k).prod ρ) atTop (𝓝 (∫ p, F p ∂η.prod ρ)) := by
  let G := fun ω => ∫ a, F (ω,a) ∂ρ
  have hc : Continuous G := continuous_of_dominated
    (F := fun ω a => F (ω,a)) (fun ω => (hm.comp measurable_prodMk_left).aestronglyMeasurable)
    (fun ω => Eventually.of_forall fun a => by rw [Real.norm_eq_abs]; exact hb (ω,a))
    (integrable_const C) (Eventually.of_forall hcont)
  have he (μ : Measure (Config d n)) [IsProbabilityMeasure μ] :
      (∫ p, F p ∂μ.prod ρ) = ∫ ω, G ω ∂μ :=
    integral_prod _ (Integrable.of_bound hm.aestronglyMeasurable C
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hb p))
  simp_rw [he]
  exact hw (BoundedContinuousFunction.mkOfCompact ⟨G,hc⟩)

end XYHeisenberg.Window
