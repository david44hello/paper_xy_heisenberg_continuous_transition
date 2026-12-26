-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.Windows
public import XYHeisenberg.Proofs.Criterion
public import XYHeisenberg.Proofs.Surgery
import all XYHeisenberg.Proofs.FKTools

/-! Passing from finite contact to the vanishing finite-window hypothesis.
Only the actual approximating states are tested for infinite clusters. -/

noncomputable section
open MeasureTheory Filter Topology Classical
open scoped ENNReal BoundedContinuousFunction

namespace XYHeisenberg.Window
variable {d n : ℕ} {β : ℝ} {v : Spin n}

public lemma Approximable.rotate [NeZero n] {η : Measure (Config d n)}
    (h : Approximable β η v) (R : Vec n ≃ₗᵢ[ℝ] Vec n) :
    Approximable β (η.map (rotateConfig R)) (rotateSpin R v) := by
  obtain ⟨ν,hg,hw,hc⟩ := h
  have hr : Continuous (rotateConfig (d := d) R) := continuous_rotateConfig_far R
  refine ⟨fun k => (ν k).map (rotateConfig R),
    fun k => isZeroFieldGibbsState_map_rotateConfig_far β R (hg k),?_,?_⟩
  · intro g
    have he (ρ : Measure (Config d n)) :
        (∫ s, g s ∂ρ.map (rotateConfig R)) = ∫ s, g (rotateConfig R s) ∂ρ :=
      integral_map hr.measurable.aemeasurable g.continuous.aestronglyMeasurable
    simp_rw [he]
    exact hw (BoundedContinuousFunction.mkOfCompact ⟨_,g.continuous.comp hr⟩)
  · intro D
    refine (hc D).congr' (Eventually.of_forall fun k => ?_)
    have : IsProbabilityMeasure (ν k) := (hg k).1
    have hm : Measurable (fun p : FKSample d n => (rotateConfig R p.1,p.2)) :=
      (hr.measurable.comp measurable_fst).prodMk measurable_snd
    have he : (fun p : FKSample d n => (rotateConfig R p.1,p.2)) ⁻¹'
        both (rotateSpin R v) D = both v D := by
      ext ⟨s,b⟩
      have hd (x : Site d) : spinDot (rotateSpin R v) (rotateConfig R s x) = spinDot v (s x) :=
        R.inner_map_map _ _
      simp only [Set.mem_preimage,both,Set.mem_ofPred_eq,oppositePair,hd]
    dsimp only
    rw [fkLaw_map_rotateConfig,map_measureReal_apply hm (both_meas _ _),he]

/-- Proposition 10.2 given the transverse comparison for limits with
vanishing finite-window coexistence probabilities. -/
public theorem escape_of_comparison
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (u : Spin n)
    (β : ℝ) (hβ : 0 < β) (hc : β ≤ betaC d n u)
    (μ : Measure (Config d n)) (hg : IsZeroFieldGibbsState β μ) (hs : IsStationary μ)
    (η : Measure (Config d n)) (hη : IsZeroFieldGibbsState β η)
    (hfin : SufficientAxes (fun v => ∀ᵐ p ∂fkLaw β η v, (contacts v p).Finite))
    (hbridge : ∀ ξ : Measure (Config d n), IsZeroFieldGibbsState β ξ →
      ∀ v, Approximable β ξ v → TransverseBound β ξ v) :
    ∀ (D : Finset (Site d)) (f : (D → Spin n) → ℝ), Continuous f →
      Tendsto (fun z : Site d => ∫ ω, f (D.restrict (shiftSite z ω)) ∂η)
        cofinite (𝓝 (∫ ω, f (D.restrict ω) ∂μ)) := by
  have : NeZero n := ⟨by rcases hn with rfl | rfl <;> omega⟩
  have : IsProbabilityMeasure η := hη.1
  intro D f hf
  by_contra hnot
  rw [Metric.tendsto_nhds] at hnot
  simp only [not_forall] at hnot
  rcases hnot with ⟨ε, hε_pos, hnot_ev⟩
  have hinf : {z : Site d |
      ε ≤ dist (∫ ω, f (D.restrict (shiftSite z ω)) ∂η) (∫ ω, f (D.restrict ω) ∂μ)}.Infinite := by
    rw [Filter.eventually_cofinite] at hnot_ev
    exact fun hfin => hnot_ev (hfin.subset fun z hz => not_lt.mp hz)
  let e₀ := hinf.natEmbedding
  let z₀ : ℕ → Site d := fun k => (e₀ k).1
  have hz₀_inj : Function.Injective z₀ := fun a b h => e₀.injective (Subtype.ext h)
  have hz₀_mem : ∀ k : ℕ,
      ε ≤ dist (∫ ω, f (D.restrict (shiftSite (z₀ k) ω)) ∂η) (∫ ω, f (D.restrict ω) ∂μ) :=
    fun k => (e₀ k).2
  have hG₀ : ∀ k : ℕ, IsZeroFieldGibbsState β (η.map (shiftSite (z₀ k))) :=
    fun k => isZeroFieldGibbsState_map_shiftSite β (z₀ k) hη
  let ηs : ℕ → ProbabilityMeasure (Config d n) := fun k =>
    have : IsProbabilityMeasure (η.map (shiftSite (z₀ k))) := (hG₀ k).1
    (η.map (shiftSite (z₀ k))).toProbabilityMeasure
  obtain ⟨ξ_prob, φ, hφ_mono, hφ_conv⟩ :=
    CompactSpace.tendsto_subseq (x := ηs)
  let z : ℕ → Site d := fun k => z₀ (φ k)
  have hz_inj : Function.Injective z := hz₀_inj.comp hφ_mono.injective
  let ξ : Measure (Config d n) := (ξ_prob : Measure (Config d n))
  have hηs_coe : ∀ k : ℕ, ((ηs (φ k) : ProbabilityMeasure (Config d n)) : Measure (Config d n)) =
      η.map (shiftSite (z k)) := fun _ => rfl
  have hξ_gibbs : IsZeroFieldGibbsState β ξ :=
    isZeroFieldGibbsState_of_weak_tendsto β (ηs ∘ φ) ξ_prob hφ_conv
      (fun k => hG₀ (φ k))
  have hwk : ∀ g : Config d n →ᵇ ℝ,
      Tendsto (fun k => ∫ ω, g ω ∂(η.map (shiftSite (z k)))) atTop (𝓝 (∫ ω, g ω ∂ξ)) :=
    fun g => ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hφ_conv g
  have hξ_axes : SufficientAxes (TransverseBound β ξ) := by
    refine hfin.mono fun v hv_fin => ?_
    refine hbridge ξ hξ_gibbs v ⟨fun k => η.map (shiftSite (z k)),
      fun k => isZeroFieldGibbsState_map_shiftSite β (z k) hη,hwk,fun Δ => ?_⟩
    exact fkLaw_coexIn_tendsto_zero β η v (fun R hR => ((lemma_10_1_separation d n hd hn β hβ.le).2 η hη v).mono
      (fun _ hp ht => (hp ht R hR).1)) hv_fin Δ z hz_inj
  have hξ_eq_μ : ξ = μ := transverse_criterion d n hd hn u β hβ hc μ hg hs ξ hξ_gibbs hξ_axes
  -- Evaluate the cylinder observable `ω ↦ f (D.restrict ω)` along the subsequence `z k`
  have hF_cont : Continuous (fun ω : Config d n => f (D.restrict ω)) :=
    hf.comp (continuous_pi fun x => continuous_apply x.1)
  let F_bcf : Config d n →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun ω => f (D.restrict ω), hF_cont⟩
  have ht_cyl : Tendsto (fun k => ∫ ω, f (D.restrict ω) ∂(η.map (shiftSite (z k))))
      atTop (𝓝 (∫ ω, f (D.restrict ω) ∂μ)) := by
    rw [← hξ_eq_μ]
    exact hwk F_bcf
  have hmap_int : ∀ k : ℕ,
      ∫ ω, f (D.restrict ω) ∂(η.map (shiftSite (z k))) =
        ∫ ω, f (D.restrict (shiftSite (z k) ω)) ∂η := fun k =>
    integral_map (continuous_shiftSite_far (z k)).measurable.aemeasurable hF_cont.aestronglyMeasurable
  simp_rw [hmap_int] at ht_cyl
  have hdist_zero : Tendsto
      (fun k => dist (∫ ω, f (D.restrict (shiftSite (z k) ω)) ∂η) (∫ ω, f (D.restrict ω) ∂μ))
      atTop (𝓝 0) := by
    simpa [dist_self] using
      (ht_cyl.dist (tendsto_const_nhds (x := ∫ ω, f (D.restrict ω) ∂μ)))
  have hε_le_zero : ε ≤ 0 :=
    ge_of_tendsto' hdist_zero (fun k => hz₀_mem (φ k))
  linarith


end XYHeisenberg.Window
