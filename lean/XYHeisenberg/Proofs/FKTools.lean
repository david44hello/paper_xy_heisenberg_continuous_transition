-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Defs.Later
public import XYHeisenberg.Proofs.Interfaces
public import XYHeisenberg.Proofs.Inheritance
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic

@[expose] public section

/-! Lattice translations and rotations of Gibbs states, finite-edge
probabilities, the four-functions comparison and the Edwards–Sokal identity.
These facts are shared by the density and finite-contact arguments. -/

noncomputable section

open MeasureTheory Filter Topology Classical Finset BigOperators
open scoped ENNReal BoundedContinuousFunction

namespace XYHeisenberg

section ShiftRotateAndWeakGibbs

variable {d n : ℕ}

private lemma isProb_map_far {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma tilted_map_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [TopologicalSpace β] [OpensMeasurableSpace β]
    (ν₁ : Measure α) (ν₂ : Measure β) (T : α → β) (hTm : Measurable T) (hT : ν₁.map T = ν₂)
    (E : β → ℝ) (hEc : Continuous E) :
    (ν₁.tilted (E ∘ T)).map T = ν₂.tilted E := by
  have hEm : Measurable E := hEc.measurable
  have hZ : ∫ x, Real.exp (E (T x)) ∂ν₁ = ∫ y, Real.exp (E y) ∂ν₂ := by
    rw [← hT, integral_map hTm.aemeasurable
      (f := fun y => Real.exp (E y)) (Real.continuous_exp.comp hEc).aestronglyMeasurable]
  ext s hs
  rw [Measure.map_apply hTm hs, tilted_apply' ν₁ (E ∘ T) (hTm hs), tilted_apply' ν₂ E hs]
  let g : β → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.exp (E y) / ∫ z, Real.exp (E z) ∂ν₂)
  have hmeas_g : Measurable g :=
    ((Real.continuous_exp.measurable.comp hEm).div_const _).ennreal_ofReal
  rw [← lintegral_indicator (hTm hs), ← lintegral_indicator hs]
  have hmap := lintegral_map (μ := ν₁) (f := s.indicator g) (hmeas_g.indicator hs) hTm
  rw [hT] at hmap
  rw [hmap]
  refine lintegral_congr fun x => ?_
  by_cases hx : T x ∈ s
  · simp [g, Set.indicator_of_mem, hx, hZ]
  · simp [g, Set.indicator_of_notMem, hx]

private lemma measurable_zeroFieldGibbsKernel [NeZero n] (β : ℝ) (Λ : Finset (Site d)) :
    Measurable (zeroFieldGibbsKernel (d := d) (n := n) β Λ) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have hrew : (fun ω : Config d n => zeroFieldGibbsKernel β Λ ω A) =
      fun ω => ∫⁻ σ : Λ → Spin n,
        ENNReal.ofReal (Real.exp (edgeEnergy β Λ (glue Λ σ ω)) /
          ∫ σ' : Λ → Spin n, Real.exp (edgeEnergy β Λ (glue Λ σ' ω)) ∂(refMeasure Λ n)) *
          A.indicator 1 (glue Λ σ ω) ∂(refMeasure Λ n) := by
    funext ω
    unfold zeroFieldGibbsKernel zeroFieldGibbsInterior
    rw [Measure.map_apply (continuous_glue Λ ω).measurable hA,
      tilted_apply' _ _ ((continuous_glue Λ ω).measurable hA),
      ← lintegral_indicator ((continuous_glue Λ ω).measurable hA)]
    refine lintegral_congr fun σ => ?_
    by_cases hmem : glue Λ σ ω ∈ A
    · simp [Set.indicator_of_mem, hmem]
    · simp [Set.indicator_of_notMem, hmem]
  rw [hrew]
  have hcont_glue2 : Continuous (fun p : Config d n × (Λ → Spin n) => glue Λ p.2 p.1) := by
    refine continuous_pi fun x => ?_
    unfold glue
    by_cases hx : x ∈ Λ
    · simp only [hx, ↓reduceDIte]; exact (continuous_apply (⟨x, hx⟩ : Λ)).comp continuous_snd
    · simp only [hx, ↓reduceDIte]; exact (continuous_apply x).comp continuous_fst
  have hcont_E2 : Continuous (fun p : Config d n × (Λ → Spin n) =>
      Real.exp (edgeEnergy β Λ (glue Λ p.2 p.1))) := by
    refine Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun e _ => ?_))
    induction e using Sym2.ind with
    | _ x y =>
      exact Continuous.inner
        (continuous_subtype_val.comp ((continuous_apply x).comp hcont_glue2))
        (continuous_subtype_val.comp ((continuous_apply y).comp hcont_glue2))
  have hmeas_Z : Measurable (fun ω : Config d n =>
      ∫ σ' : Λ → Spin n, Real.exp (edgeEnergy β Λ (glue Λ σ' ω)) ∂(refMeasure Λ n)) :=
    hcont_E2.stronglyMeasurable.integral_prod_right'.measurable
  have hmeas_int : Measurable (fun p : Config d n × (Λ → Spin n) =>
      ENNReal.ofReal (Real.exp (edgeEnergy β Λ (glue Λ p.2 p.1)) /
        ∫ σ' : Λ → Spin n, Real.exp (edgeEnergy β Λ (glue Λ σ' p.1)) ∂(refMeasure Λ n)) *
        A.indicator 1 (glue Λ p.2 p.1)) :=
    ((hcont_E2.measurable.div (hmeas_Z.comp measurable_fst)).ennreal_ofReal).mul
      ((measurable_const.indicator hA).comp hcont_glue2.measurable)
  exact hmeas_int.lintegral_prod_right'

/-! ### Lattice translation invariance of the zero-field Gibbs specification -/

private lemma continuous_shiftSite_far (z : Site d) :
    Continuous (shiftSite (d := d) (n := n) z) :=
  continuous_pi fun x => continuous_apply (x + z)

private lemma l1Dist_add_right (x y z : Site d) :
    l1Dist (x + z) (y + z) = l1Dist x y := by
  unfold l1Dist
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (x + z) i - (y + z) i = x i - y i := by simp
  rw [h]

private def shiftFinset (z : Site d) (Λ : Finset (Site d)) : Finset (Site d) :=
  Λ.image (fun x => x + z)

private lemma mem_shiftFinset_iff {z : Site d} {Λ : Finset (Site d)} {y : Site d} :
    y ∈ shiftFinset z Λ ↔ y - z ∈ Λ := by
  simp only [shiftFinset, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa [add_sub_cancel_right] using hx
  · intro hy
    exact ⟨y - z, hy, sub_add_cancel y z⟩

private lemma add_mem_shiftFinset_iff {z : Site d} {Λ : Finset (Site d)} {x : Site d} :
    x + z ∈ shiftFinset z Λ ↔ x ∈ Λ := by
  rw [mem_shiftFinset_iff, add_sub_cancel_right]

private lemma nnNeighbors_add_right (x z : Site d) :
    nnNeighbors (x + z) = (nnNeighbors x).image (fun y => y + z) := by
  ext w
  simp only [nnNeighbors, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
  constructor
  · rintro ⟨i, rfl | rfl⟩
    · exact ⟨x + unitStep i, ⟨i, Or.inl rfl⟩, by abel⟩
    · exact ⟨x - unitStep i, ⟨i, Or.inr rfl⟩, by abel⟩
  · rintro ⟨y, ⟨i, rfl | rfl⟩, rfl⟩
    · exact ⟨i, Or.inl (by abel)⟩
    · exact ⟨i, Or.inr (by abel)⟩

private lemma touchingEdges_shiftFinset (z : Site d) (Λ : Finset (Site d)) :
    touchingEdges (shiftFinset z Λ) =
      (touchingEdges Λ).image (Sym2.map (fun x => x + z)) := by
  ext e
  simp only [touchingEdges, shiftFinset, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, w, hw, rfl⟩
    rw [nnNeighbors_add_right, Finset.mem_image] at hw
    rcases hw with ⟨y, hy, rfl⟩
    exact ⟨s(x, y), ⟨x, hx, y, hy, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    refine ⟨x + z, ⟨x, hx, rfl⟩, y + z, ?_, rfl⟩
    rw [nnNeighbors_add_right, Finset.mem_image]
    exact ⟨y, hy, rfl⟩

private lemma edgeEnergy_shiftSite (β : ℝ) (z : Site d) (Λ : Finset (Site d))
    (ω : Config d n) :
    edgeEnergy β Λ (shiftSite z ω) = edgeEnergy β (shiftFinset z Λ) ω := by
  unfold edgeEnergy
  rw [touchingEdges_shiftFinset, Finset.sum_image]
  · congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    induction e using Sym2.ind with
    | _ x y => rfl
  · intro e₁ _ e₂ _ h
    exact Sym2.map.injective (add_left_injective z) h

private def shiftInteriorEquiv (z : Site d) (Λ : Finset (Site d)) :
    (shiftFinset z Λ) ≃ Λ where
  toFun y := ⟨y.1 - z, mem_shiftFinset_iff.mp y.2⟩
  invFun x := ⟨x.1 + z, add_mem_shiftFinset_iff.mpr x.2⟩
  left_inv y := Subtype.ext (sub_add_cancel y.1 z)
  right_inv x := Subtype.ext (add_sub_cancel_right x.1 z)

private lemma refMeasure_map_shiftInterior [NeZero n] (z : Site d) (Λ : Finset (Site d)) :
    (refMeasure (shiftFinset z Λ) n).map
      (fun (σ : shiftFinset z Λ → Spin n) (x : Λ) => σ ((shiftInteriorEquiv z Λ).symm x)) =
      refMeasure Λ n := by
  let T : (shiftFinset z Λ → Spin n) → (Λ → Spin n) :=
    fun σ x => σ ((shiftInteriorEquiv z Λ).symm x)
  have hTm : Measurable T :=
    measurable_pi_iff.mpr fun x => measurable_pi_apply ((shiftInteriorEquiv z Λ).symm x)
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hTm (MeasurableSet.univ_pi hs)]
  have hpre : T ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun y : shiftFinset z Λ => s (shiftInteriorEquiv z Λ y)) := by
    ext σ
    simp only [T, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    exact ⟨fun h y => by simpa using h (shiftInteriorEquiv z Λ y),
      fun h x => by simpa only [Equiv.apply_symm_apply] using h ((shiftInteriorEquiv z Λ).symm x)⟩
  rw [hpre, refMeasure, Measure.pi_pi]
  exact Fintype.prod_equiv (shiftInteriorEquiv z Λ) _ _ (fun _ => rfl)

private lemma shiftSite_glue (z : Site d) (Λ : Finset (Site d))
    (σ : shiftFinset z Λ → Spin n) (ω : Config d n) :
    shiftSite z (glue (shiftFinset z Λ) σ ω) =
      glue Λ (fun x => σ ((shiftInteriorEquiv z Λ).symm x)) (shiftSite z ω) := by
  ext x
  simp only [shiftSite, glue]
  by_cases hx : x ∈ Λ
  · have hxz : x + z ∈ shiftFinset z Λ := add_mem_shiftFinset_iff.mpr hx
    simp [hx, hxz, shiftInteriorEquiv]
  · have hxz : x + z ∉ shiftFinset z Λ := fun h => hx (add_mem_shiftFinset_iff.mp h)
    simp [hx, hxz]

private lemma zeroFieldGibbsKernel_shiftSite [NeZero n] (β : ℝ) (z : Site d)
    (Λ : Finset (Site d)) (ω : Config d n) :
    zeroFieldGibbsKernel β Λ (shiftSite z ω) =
      (zeroFieldGibbsKernel β (shiftFinset z Λ) ω).map (shiftSite z) := by
  let T : (shiftFinset z Λ → Spin n) → (Λ → Spin n) :=
    fun σ x => σ ((shiftInteriorEquiv z Λ).symm x)
  have hTc : Continuous T :=
    continuous_pi fun x => continuous_apply ((shiftInteriorEquiv z Λ).symm x)
  have hTmap : (refMeasure (shiftFinset z Λ) n).map T = refMeasure Λ n :=
    refMeasure_map_shiftInterior z Λ
  let E : (Λ → Spin n) → ℝ := fun σ => edgeEnergy β Λ (glue Λ σ (shiftSite z ω))
  have hEc : Continuous E := continuous_edgeEnergy_glue β Λ (shiftSite z ω)
  have hET : E ∘ T = fun σ => edgeEnergy β (shiftFinset z Λ) (glue (shiftFinset z Λ) σ ω) := by
    funext σ
    dsimp [E, T]
    rw [← shiftSite_glue, edgeEnergy_shiftSite]
  have hint_eq : zeroFieldGibbsInterior β Λ (shiftSite z ω) =
      (zeroFieldGibbsInterior β (shiftFinset z Λ) ω).map T := by
    unfold zeroFieldGibbsInterior
    rw [← hET]
    exact (tilted_map_equiv _ _ T hTc.measurable hTmap E hEc).symm
  unfold zeroFieldGibbsKernel
  rw [hint_eq, Measure.map_map (continuous_glue Λ (shiftSite z ω)).measurable hTc.measurable,
    Measure.map_map (continuous_shiftSite_far z).measurable
      (continuous_glue (shiftFinset z Λ) ω).measurable]
  congr 1
  funext σ
  exact (shiftSite_glue z Λ σ ω).symm

private lemma isZeroFieldGibbsState_map_shiftSite [NeZero n] (β : ℝ) (z : Site d)
    {η : Measure (Config d n)} (hη : IsZeroFieldGibbsState β η) :
    IsZeroFieldGibbsState β (η.map (shiftSite z)) := by
  have : IsProbabilityMeasure η := hη.1
  have hsh_m : Measurable (shiftSite (d := d) (n := n) z) :=
    (continuous_shiftSite_far z).measurable
  refine ⟨isProb_map_far hsh_m, fun Λ A hA => ?_⟩
  have hker_m : Measurable (fun ω : Config d n => zeroFieldGibbsKernel β Λ ω A) :=
    (Measure.measurable_coe hA).comp (measurable_zeroFieldGibbsKernel β Λ)
  rw [Measure.map_apply hsh_m hA, lintegral_map hker_m hsh_m, hη.2 (shiftFinset z Λ) _ (hsh_m hA)]
  refine lintegral_congr fun ω => ?_
  rw [zeroFieldGibbsKernel_shiftSite, Measure.map_apply hsh_m hA]

/-! ### Weak limit of zero-field Gibbs states is a zero-field Gibbs state -/

private lemma integral_bind_continuous_cylinder [NeZero n] (β : ℝ) (Λ Δ : Finset (Site d))
    (μ : Measure (Config d n)) [IsProbabilityMeasure μ]
    (f : (Δ → Spin n) → ℝ) (hf : Continuous f) :
    ∫ ω', f (Δ.restrict ω') ∂(μ.bind (zeroFieldGibbsKernel β Λ)) =
      ∫ ω, (∫ ω', f (Δ.restrict ω') ∂(zeroFieldGibbsKernel β Λ ω)) ∂μ := by
  have hmeas_ker := measurable_zeroFieldGibbsKernel (d := d) (n := n) β Λ
  let ν : Measure (Config d n) := μ.bind (zeroFieldGibbsKernel β Λ)
  have : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [Measure.bind_apply MeasurableSet.univ hmeas_ker.aemeasurable]
    simp [measure_univ]
  have hcont : Continuous (fun ω : Config d n => f (Δ.restrict ω)) :=
    hf.comp (continuous_pi fun x => continuous_apply x.1)
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ ω : Config d n, |f (Δ.restrict ω)| ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
    exact ⟨C, fun ω => by simpa [Real.norm_eq_abs] using hC ω (Set.mem_univ _)⟩
  let Fpos : Config d n → ℝ := fun ω => f (Δ.restrict ω) + C
  have hFpos_nn : ∀ ω, 0 ≤ Fpos ω := fun ω => by
    have := (abs_le.mp (hC ω)).1; dsimp [Fpos]; linarith
  have hFpos_cont : Continuous Fpos := hcont.add continuous_const
  have h1 : ∫ ω', Fpos ω' ∂ν = (∫⁻ ω', ENNReal.ofReal (Fpos ω') ∂ν).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hFpos_nn)
      hFpos_cont.aestronglyMeasurable
  have h2 : ∫⁻ ω', ENNReal.ofReal (Fpos ω') ∂ν =
      ∫⁻ ω, (∫⁻ ω', ENNReal.ofReal (Fpos ω') ∂(zeroFieldGibbsKernel β Λ ω)) ∂μ :=
    Measure.lintegral_bind hmeas_ker.aemeasurable hFpos_cont.measurable.ennreal_ofReal.aemeasurable
  have hinner_eq : ∀ ω : Config d n,
      ∫⁻ ω', ENNReal.ofReal (Fpos ω') ∂(zeroFieldGibbsKernel β Λ ω) =
        ENNReal.ofReal (∫ ω', Fpos ω' ∂(zeroFieldGibbsKernel β Λ ω)) := fun ω =>
    (ofReal_integral_eq_lintegral_ofReal
      (hFpos_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (Eventually.of_forall hFpos_nn)).symm
  have hcont_outer : Continuous (fun ω : Config d n =>
      ∫ ω', Fpos ω' ∂(zeroFieldGibbsKernel β Λ ω)) :=
    continuous_zeroFieldGibbsKernel_integral β Λ Δ (fun σ => f σ + C) (hf.add continuous_const)
  have hpos_eq : ∫ ω', Fpos ω' ∂ν = ∫ ω, (∫ ω', Fpos ω' ∂(zeroFieldGibbsKernel β Λ ω)) ∂μ := by
    rw [h1, h2]
    simp_rw [hinner_eq]
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hcont_outer.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (Eventually.of_forall fun ω => integral_nonneg hFpos_nn)]
    exact ENNReal.toReal_ofReal (integral_nonneg fun ω => integral_nonneg hFpos_nn)
  have hint_ν : Integrable (fun ω : Config d n => f (Δ.restrict ω)) ν :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_ker_outer : Integrable (fun ω : Config d n =>
      ∫ ω', f (Δ.restrict ω') ∂(zeroFieldGibbsKernel β Λ ω)) μ :=
    (continuous_zeroFieldGibbsKernel_integral β Λ Δ f hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hadd_ν : ∫ ω', Fpos ω' ∂ν = (∫ ω', f (Δ.restrict ω') ∂ν) + C := by
    change ∫ ω', (f (Δ.restrict ω') + C) ∂ν = _
    rw [integral_add hint_ν (integrable_const C), integral_const]
    simp
  have hadd_ker : ∀ ω : Config d n,
      ∫ ω', Fpos ω' ∂(zeroFieldGibbsKernel β Λ ω) =
        (∫ ω', f (Δ.restrict ω') ∂(zeroFieldGibbsKernel β Λ ω)) + C := fun ω => by
    change ∫ ω', (f (Δ.restrict ω') + C) ∂(zeroFieldGibbsKernel β Λ ω) = _
    rw [integral_add (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const C), integral_const]
    simp
  simp_rw [hadd_ker] at hpos_eq
  rw [hadd_ν, integral_add hint_ker_outer (integrable_const C), integral_const] at hpos_eq
  simp only [probReal_univ, one_smul] at hpos_eq
  linarith

private lemma isZeroFieldGibbsState_of_weak_tendsto [NeZero n] (β : ℝ)
    (ηs : ℕ → ProbabilityMeasure (Config d n)) (ξ : ProbabilityMeasure (Config d n))
    (hconv : Tendsto ηs atTop (𝓝 ξ))
    (hG : ∀ k : ℕ, IsZeroFieldGibbsState β (ηs k : Measure (Config d n))) :
    IsZeroFieldGibbsState β (ξ : Measure (Config d n)) := by
  let μ : Measure (Config d n) := (ξ : Measure (Config d n))
  have : IsProbabilityMeasure μ := inferInstance
  refine ⟨inferInstance, fun Λ => ?_⟩
  have hmeas_ker := measurable_zeroFieldGibbsKernel (d := d) (n := n) β Λ
  let ν : Measure (Config d n) := μ.bind (zeroFieldGibbsKernel β Λ)
  have : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [Measure.bind_apply MeasurableSet.univ hmeas_ker.aemeasurable]
    simp [measure_univ]
  have hμν : μ = ν := by
    refine measure_eq_of_forall_cylinder_integral_eq μ ν fun Δ f hf => ?_
    rw [integral_bind_continuous_cylinder β Λ Δ μ f hf]
    let F_lhs : Config d n →ᵇ ℝ :=
      BoundedContinuousFunction.mkOfCompact
        ⟨fun ω => f (Δ.restrict ω), hf.comp (continuous_pi fun x => continuous_apply x.1)⟩
    let F_rhs : Config d n →ᵇ ℝ :=
      BoundedContinuousFunction.mkOfCompact
        ⟨fun ω => ∫ ω', f (Δ.restrict ω') ∂(zeroFieldGibbsKernel β Λ ω),
          continuous_zeroFieldGibbsKernel_integral β Λ Δ f hf⟩
    have ht_lhs := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv F_lhs
    have ht_rhs := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv F_rhs
    have heq_k : ∀ k : ℕ, ∫ ω, F_lhs ω ∂(ηs k : Measure (Config d n)) =
        ∫ ω, F_rhs ω ∂(ηs k : Measure (Config d n)) := by
      intro k
      have hbind_k : (ηs k : Measure (Config d n)).bind (zeroFieldGibbsKernel β Λ) =
          (ηs k : Measure (Config d n)) := by
        ext A hA
        rw [Measure.bind_apply hA hmeas_ker.aemeasurable, (hG k).2 Λ A hA]
      have h1 := integral_bind_continuous_cylinder β Λ Δ (ηs k : Measure (Config d n)) f hf
      rw [hbind_k] at h1
      exact h1
    have ht_rhs' : Tendsto (fun k => ∫ ω, F_rhs ω ∂(ηs k : Measure (Config d n))) atTop
        (𝓝 (∫ ω, (∫ ω', f (Δ.restrict ω') ∂(zeroFieldGibbsKernel β Λ ω)) ∂μ)) := ht_rhs
    exact tendsto_nhds_unique ht_lhs (by simpa only [heq_k] using ht_rhs')
  intro A hA
  change μ A = _
  rw [hμν]
  exact Measure.bind_apply hA hmeas_ker.aemeasurable

/-! ### Orthogonal rotation aligning `(v, w)` with `(e₀, e₁)` -/

private def stdSpin {n : ℕ} (a : Fin n) : Spin n :=
  ⟨EuclideanSpace.single a (1 : ℝ), by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single, Real.norm_eq_abs, abs_one]⟩

private lemma spinDot_stdSpin {n : ℕ} (a : Fin n) (s : Spin n) :
    spinDot (stdSpin a) s = (s : Vec n) a := by
  unfold spinDot stdSpin
  rw [PiLp.inner_apply, Finset.sum_eq_single a]
  · simp
  · intro i _ hia; simp [hia]
  · intro ha; exact absurd (Finset.mem_univ a) ha

private def householderVec {n : ℕ} (a x : Vec n) : Vec n :=
  x - (2 * inner ℝ a x / ‖a‖ ^ 2) • a

private def householderSpinIso {n : ℕ} (u e : Spin n) : Vec n ≃ₗᵢ[ℝ] Vec n :=
  if h : u = e then
    LinearIsometryEquiv.refl ℝ (Vec n)
  else
    let a : Vec n := (u : Vec n) - (e : Vec n)
    have ha : a ≠ 0 := sub_ne_zero.mpr (fun heq => h (Subtype.ext heq))
    have han : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
    have hinvol : ∀ x : Vec n, householderVec a (householderVec a x) = x := fun x => by
      have hin : inner ℝ a (householderVec a x) = -inner ℝ a x := by
        simp only [householderVec, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp; ring
      change householderVec a x - (2 * inner ℝ a (householderVec a x) / ‖a‖ ^ 2) • a = x
      rw [hin]
      unfold householderVec
      have hneg : 2 * -inner ℝ a x / ‖a‖ ^ 2 = -(2 * inner ℝ a x / ‖a‖ ^ 2) := by ring
      rw [hneg, neg_smul, sub_neg_eq_add, sub_add_cancel]
    { toFun := householderVec a
      invFun := householderVec a
      map_add' := fun x y => by
        simp only [householderVec, inner_add_right]
        have h1 : 2 * (inner ℝ a x + inner ℝ a y) / ‖a‖ ^ 2 =
            2 * inner ℝ a x / ‖a‖ ^ 2 + 2 * inner ℝ a y / ‖a‖ ^ 2 := by ring
        rw [h1, add_smul]; abel
      map_smul' := fun c x => by
        simp only [householderVec, inner_smul_right, smul_sub, smul_smul, RingHom.id_apply]
        congr 2; ring
      left_inv := hinvol
      right_inv := hinvol
      norm_map' := fun x => by
        change ‖householderVec a x‖ = ‖x‖
        have hsq : ‖householderVec a x‖ ^ 2 = ‖x‖ ^ 2 := by
          unfold householderVec
          rw [norm_sub_sq_real, inner_smul_right, real_inner_comm x a, norm_smul,
            Real.norm_eq_abs, mul_pow, sq_abs]
          field_simp; ring
        have hnn1 : 0 ≤ ‖householderVec a x‖ := norm_nonneg _
        have hnn2 : 0 ≤ ‖x‖ := norm_nonneg _
        nlinarith }

private lemma rotateSpin_householderSpinIso {n : ℕ} (u e : Spin n) :
    rotateSpin (householderSpinIso u e) u = e := by
  by_cases h : u = e
  · subst h; ext; simp [householderSpinIso, rotateSpin]
  · apply Subtype.ext
    simp only [householderSpinIso, h, ↓reduceDIte, rotateSpin]
    change householderVec ((u : Vec n) - (e : Vec n)) (u : Vec n) = (e : Vec n)
    unfold householderVec
    set a : Vec n := (u : Vec n) - (e : Vec n)
    have ha : a ≠ 0 := sub_ne_zero.mpr (fun heq => h (Subtype.ext heq))
    have han : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
    have hu : ‖(u : Vec n)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have he : ‖(e : Vec n)‖ = 1 := mem_sphere_zero_iff_norm.mp e.2
    have hnorm : ‖a‖ ^ 2 = 2 - 2 * inner ℝ (u : Vec n) (e : Vec n) := by
      dsimp [a]; rw [norm_sub_sq_real, hu, he]; ring
    have hin : inner ℝ a (u : Vec n) = 1 - inner ℝ (u : Vec n) (e : Vec n) := by
      dsimp [a]; rw [inner_sub_left, real_inner_self_eq_norm_sq, hu,
        real_inner_comm (e : Vec n) (u : Vec n)]; ring
    have hcoeff : 2 * inner ℝ a (u : Vec n) / ‖a‖ ^ 2 = 1 := by
      rw [div_eq_one_iff_eq han, hnorm, hin]; ring
    rw [hcoeff, one_smul]; dsimp [a]; abel

private lemma rotateSpin_householderSpinIso_fix {n : ℕ} (u e z : Spin n)
    (huz : spinDot u z = 0) (hez : spinDot e z = 0) :
    rotateSpin (householderSpinIso u e) z = z := by
  by_cases h : u = e
  · subst h; ext; simp [householderSpinIso, rotateSpin]
  · apply Subtype.ext
    simp only [householderSpinIso, h, ↓reduceDIte, rotateSpin]
    change householderVec ((u : Vec n) - (e : Vec n)) (z : Vec n) = (z : Vec n)
    unfold householderVec
    have hin : inner ℝ ((u : Vec n) - (e : Vec n)) (z : Vec n) = 0 := by
      rw [inner_sub_left]; change spinDot u z - spinDot e z = 0; linarith
    rw [hin]; simp

private lemma exists_ortho_pair_isometry {n : ℕ} (hn : 2 ≤ n) (v w : Spin n)
    (hvw : spinDot v w = 0) :
    ∃ R : Vec n ≃ₗᵢ[ℝ] Vec n,
      rotateSpin R v = stdSpin ⟨0, by omega⟩ ∧
      rotateSpin R w = stdSpin ⟨1, by omega⟩ := by
  let e0 : Spin n := stdSpin ⟨0, by omega⟩
  let e1 : Spin n := stdSpin ⟨1, by omega⟩
  let R1 := householderSpinIso v e0
  have hv1 : rotateSpin R1 v = e0 := rotateSpin_householderSpinIso v e0
  let w1 := rotateSpin R1 w
  have he0w1 : spinDot e0 w1 = 0 := by
    rw [← hv1]; change inner ℝ (R1 v.1) (R1 w.1) = 0
    rw [R1.inner_map_map]; exact hvw
  have he1e0 : spinDot e1 e0 = 0 := by
    rw [spinDot_symm, spinDot_stdSpin]; simp [e1, stdSpin]
  let R2 := householderSpinIso w1 e1
  have hw2 : rotateSpin R2 w1 = e1 := rotateSpin_householderSpinIso w1 e1
  have he0_fix : rotateSpin R2 e0 = e0 :=
    rotateSpin_householderSpinIso_fix w1 e1 e0 (by rwa [spinDot_symm]) he1e0
  refine ⟨R1.trans R2, ?_, ?_⟩
  · change rotateSpin R2 (rotateSpin R1 v) = e0
    rw [hv1, he0_fix]
  · change rotateSpin R2 w1 = e1
    exact hw2

private lemma continuous_rotateConfig_far (R : Vec n ≃ₗᵢ[ℝ] Vec n) :
    Continuous (rotateConfig (d := d) R) :=
  continuous_pi fun x => (continuous_rotateSpin R).comp (continuous_apply x)

private lemma refMeasure_map_rotate_far [NeZero n] (Λ : Finset (Site d))
    (R : Vec n ≃ₗᵢ[ℝ] Vec n) :
    (refMeasure Λ n).map (fun (σ : Λ → Spin n) (x : Λ) => rotateSpin R (σ x)) = refMeasure Λ n := by
  unfold refMeasure
  have h := Measure.pi_map_pi (μ := fun _ : Λ => uniformSpin n)
    (f := fun _ : Λ => rotateSpin R) (fun _ => (measurable_rotateSpin R).aemeasurable)
  simpa [uniformSpin_map_rotateSpin R] using h

private lemma zeroFieldGibbsKernel_map_rotateConfig [NeZero n] (β : ℝ)
    (Λ : Finset (Site d)) (R : Vec n ≃ₗᵢ[ℝ] Vec n) (ω : Config d n) :
    zeroFieldGibbsKernel β Λ (rotateConfig R ω) =
      (zeroFieldGibbsKernel β Λ ω).map (rotateConfig R) := by
  let T : (Λ → Spin n) → (Λ → Spin n) := fun σ x => rotateSpin R (σ x)
  have hTc : Continuous T :=
    continuous_pi fun x => (continuous_rotateSpin R).comp (continuous_apply x)
  have hTmap : (refMeasure Λ n).map T = refMeasure Λ n := refMeasure_map_rotate_far Λ R
  let E : (Λ → Spin n) → ℝ := fun σ => edgeEnergy β Λ (glue Λ σ (rotateConfig R ω))
  have hEc : Continuous E := continuous_edgeEnergy_glue β Λ (rotateConfig R ω)
  have hglue_rot : ∀ σ : Λ → Spin n,
      glue Λ (T σ) (rotateConfig R ω) = rotateConfig R (glue Λ σ ω) := fun σ => by
    ext x; simp only [glue, rotateConfig, T]; split_ifs <;> rfl
  have hET : E ∘ T = fun σ => edgeEnergy β Λ (glue Λ σ ω) := by
    funext σ
    dsimp [E]
    rw [hglue_rot]
    unfold edgeEnergy
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    induction e using Sym2.ind with
    | _ x y => exact R.inner_map_map _ _
  have hint_eq : zeroFieldGibbsInterior β Λ (rotateConfig R ω) =
      (zeroFieldGibbsInterior β Λ ω).map T := by
    unfold zeroFieldGibbsInterior
    rw [← hET]
    exact (tilted_map_equiv _ _ T hTc.measurable hTmap E hEc).symm
  unfold zeroFieldGibbsKernel
  rw [hint_eq, Measure.map_map (continuous_glue Λ (rotateConfig R ω)).measurable hTc.measurable,
    Measure.map_map (continuous_rotateConfig_far R).measurable (continuous_glue Λ ω).measurable]
  congr 1
  funext σ
  exact hglue_rot σ

private lemma isZeroFieldGibbsState_map_rotateConfig_far [NeZero n] (β : ℝ)
    (R : Vec n ≃ₗᵢ[ℝ] Vec n) {η : Measure (Config d n)} (hη : IsZeroFieldGibbsState β η) :
    IsZeroFieldGibbsState β (η.map (rotateConfig R)) := by
  have : IsProbabilityMeasure η := hη.1
  have hrm : Measurable (rotateConfig (d := d) R) := (continuous_rotateConfig_far R).measurable
  refine ⟨isProb_map_far hrm, fun Λ A hA => ?_⟩
  have hker_m : Measurable (fun ω : Config d n => zeroFieldGibbsKernel β Λ ω A) :=
    (Measure.measurable_coe hA).comp (measurable_zeroFieldGibbsKernel β Λ)
  rw [Measure.map_apply hrm hA, lintegral_map hker_m hrm, hη.2 Λ _ (hrm hA)]
  refine lintegral_congr fun ω => ?_
  rw [zeroFieldGibbsKernel_map_rotateConfig, Measure.map_apply hrm hA]

end ShiftRotateAndWeakGibbs

/-! ## Section 2: FK Separation and Vanishing Coexistence in Finite Windows -/

section FKSeparationVanishing

variable {d n : ℕ}

private instance isProbabilityMeasure_restrict_Icc01 :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

private instance isProbabilityMeasure_iidBondLabels (d : ℕ) :
    IsProbabilityMeasure (iidBondLabels d) := by
  unfold iidBondLabels
  infer_instance

private lemma measurable_fkBonds (β : ℝ) (v : Spin n) :
    Measurable (fun p : Config d n × BondLabels d => fkBonds β v p.1 p.2) := by
  refine measurable_pi_iff.mpr fun e => ?_
  let a : Config d n × BondLabels d → ℝ := fun p => spinDot v (p.1 e.1)
  let b : Config d n × BondLabels d → ℝ := fun p => spinDot v (p.1 (e.1 + unitStep e.2))
  have ha : Measurable a :=
    (continuous_spinDot.comp (continuous_const.prodMk
      ((continuous_apply e.1).comp continuous_fst))).measurable
  have hb : Measurable b :=
    (continuous_spinDot.comp (continuous_const.prodMk
      ((continuous_apply (e.1 + unitStep e.2)).comp continuous_fst))).measurable
  have hl : Measurable (fun p : Config d n × BondLabels d => p.2 e) :=
    (measurable_pi_apply e).comp measurable_snd
  have hthresh : Measurable (fun p : Config d n × BondLabels d =>
      1 - Real.exp (-2 * β * |a p| * |b p|)) :=
    measurable_const.sub (Real.continuous_exp.measurable.comp
      (((measurable_const.mul (continuous_abs.measurable.comp ha)).mul
        (continuous_abs.measurable.comp hb))))
  have hset : MeasurableSet {p : Config d n × BondLabels d |
      0 < a p * b p ∧ p.2 e < 1 - Real.exp (-2 * β * |a p| * |b p|)} :=
    (measurableSet_lt measurable_const (ha.mul hb)).inter (measurableSet_lt hl hthresh)
  have hEq : (fun p : Config d n × BondLabels d => fkBonds β v p.1 p.2 e) =
      fun p => if (0 < a p * b p ∧ p.2 e < 1 - Real.exp (-2 * β * |a p| * |b p|))
        then true else false := by
    funext p
    change decide (0 < a p * b p ∧ p.2 e < 1 - Real.exp (-2 * β * |a p| * |b p|)) = _
    by_cases h : (0 < a p * b p ∧ p.2 e < 1 - Real.exp (-2 * β * |a p| * |b p|))
    · simp [h]
    · rw [ite_eq_right_iff.mpr fun hc => (h hc).elim, decide_eq_false h]
  rw [hEq]
  exact Measurable.ite hset measurable_const measurable_const

private lemma measurable_fkPair (β : ℝ) (v : Spin n) :
    Measurable (fun p : Config d n × BondLabels d => (p.1, fkBonds β v p.1 p.2)) :=
  measurable_fst.prodMk (measurable_fkBonds β v)

private def shiftBondLabels (z : Site d) (l : BondLabels d) : BondLabels d :=
  fun e => l (e.1 + z, e.2)

private lemma measurable_shiftBondLabels (z : Site d) :
    Measurable (shiftBondLabels (d := d) z) :=
  measurable_pi_iff.mpr fun e => measurable_pi_apply (e.1 + z, e.2)

private lemma iidBondLabels_map_shift (z : Site d) :
    (iidBondLabels d).map (shiftBondLabels z) = iidBondLabels d := by
  unfold iidBondLabels
  let e : LatticeBond d ≃ LatticeBond d :=
    { toFun := fun b => (b.1 - z, b.2)
      invFun := fun b => (b.1 + z, b.2)
      left_inv := fun b => Prod.ext (sub_add_cancel b.1 z) rfl
      right_inv := fun b => Prod.ext (add_sub_cancel_right b.1 z) rfl }
  have h := Measure.infinitePi_map_piCongrLeft
    (μ := fun _ : LatticeBond d => volume.restrict (Set.Icc (0 : ℝ) 1)) e
  have heq : shiftBondLabels z = (Equiv.piCongrLeft (fun _ : LatticeBond d => ℝ) e) := by
    funext l b
    simp [Equiv.piCongrLeft, e, shiftBondLabels]
  rw [heq]
  exact h

private lemma measurable_shiftBond (z : Site d) :
    Measurable (shiftBond (d := d) z) :=
  measurable_pi_iff.mpr fun e => measurable_pi_apply (e.1 + z, e.2)

private lemma fkBonds_shift (β : ℝ) (v : Spin n) (z : Site d)
    (ω : Config d n) (l : BondLabels d) :
    fkBonds β v (shiftSite z ω) (shiftBondLabels z l) = shiftBond z (fkBonds β v ω l) := by
  ext e
  have hstep : e.1 + unitStep e.2 + z = (e.1 + z) + unitStep e.2 := by abel
  simp [fkBonds, shiftSite, shiftBondLabels, shiftBond, hstep]

private lemma map_prod_map_eq {α₁ α₂ β₁ β₂ : Type*}
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β₁] [MeasurableSpace β₂]
    (μ : Measure α₁) (ν : Measure β₁) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : α₁ → α₂} {g : β₁ → β₂} (hf : Measurable f) (hg : Measurable g) :
    (μ.map f).prod (ν.map g) = (μ.prod ν).map (Prod.map f g) := by
  have : IsProbabilityMeasure (μ.map f) := isProb_map_far hf
  have : IsProbabilityMeasure (ν.map g) := isProb_map_far hg
  refine Measure.prod_eq fun s t hs ht => ?_
  have hpre : Prod.map f g ⁻¹' (s ×ˢ t) = (f ⁻¹' s) ×ˢ (g ⁻¹' t) := by
    ext ⟨x, y⟩; simp [Prod.map]
  rw [Measure.map_apply (hf.prodMap hg) (hs.prod ht), hpre,
    Measure.prod_prod, Measure.map_apply hf hs, Measure.map_apply hg ht]

private lemma fkLaw_map_shiftSite (β : ℝ) (v : Spin n) (z : Site d)
    (η : Measure (Config d n)) [IsProbabilityMeasure η] :
    fkLaw β (η.map (shiftSite z)) v =
      (fkLaw β η v).map (fun p => (shiftSite z p.1, shiftBond z p.2)) := by
  unfold fkLaw
  have hsh_m := (continuous_shiftSite_far (d := d) (n := n) z).measurable
  have hlbl_m := measurable_shiftBondLabels (d := d) z
  have hprod : (η.map (shiftSite z)).prod (iidBondLabels d) =
      (η.prod (iidBondLabels d)).map (Prod.map (shiftSite z) (shiftBondLabels z)) := by
    conv_lhs => rw [← iidBondLabels_map_shift z]
    exact map_prod_map_eq η (iidBondLabels d) hsh_m hlbl_m
  have htr_m : Measurable (fun p : FKSample d n => (shiftSite z p.1, shiftBond z p.2)) :=
    (hsh_m.comp measurable_fst).prodMk ((measurable_shiftBond z).comp measurable_snd)
  rw [hprod,
    Measure.map_map (measurable_fkPair β v) (hsh_m.prodMap hlbl_m),
    Measure.map_map htr_m (measurable_fkPair β v)]
  congr 1
  funext ⟨ω, l⟩
  simp [Prod.map, fkBonds_shift]

private lemma fkLaw_map_rotateConfig (β : ℝ) (R : Vec n ≃ₗᵢ[ℝ] Vec n)
    (η : Measure (Config d n)) [IsProbabilityMeasure η] (v : Spin n) :
    fkLaw β (η.map (rotateConfig R)) (rotateSpin R v) =
      (fkLaw β η v).map (fun p => (rotateConfig R p.1, p.2)) := by
  unfold fkLaw
  have hrm := (continuous_rotateConfig_far (d := d) R).measurable
  have hprod : (η.map (rotateConfig R)).prod (iidBondLabels d) =
      (η.prod (iidBondLabels d)).map (Prod.map (rotateConfig R) id) := by
    conv_lhs => rw [← Measure.map_id (μ := iidBondLabels d)]
    exact map_prod_map_eq η (iidBondLabels d) hrm measurable_id
  have htr_m : Measurable (fun p : FKSample d n => (rotateConfig R p.1, p.2)) :=
    (hrm.comp measurable_fst).prodMk measurable_snd
  rw [hprod,
    Measure.map_map (measurable_fkPair β (rotateSpin R v)) (hrm.prodMap measurable_id),
    Measure.map_map htr_m (measurable_fkPair β v)]
  congr 1
  funext ⟨ω, l⟩
  refine Prod.ext rfl (funext fun e => ?_)
  have h1 : spinDot (rotateSpin R v) (rotateConfig R ω e.1) = spinDot v (ω e.1) :=
    R.inner_map_map _ _
  have h2 : spinDot (rotateSpin R v) (rotateConfig R ω (e.1 + unitStep e.2)) =
      spinDot v (ω (e.1 + unitStep e.2)) :=
    R.inner_map_map _ _
  simp [Prod.map, fkBonds, h1, h2]

/-! ### Measurability of `InInfiniteCluster` and `CoexIn` -/

private def armEventFar (x : Site d) (l : ℕ) : Set (BondConfig d) :=
  {ω_b | ∃ z ∈ shiftedBox x l, linfNorm (z - x) = l ∧
    (restrictSet (openBondGraph ω_b) (shiftedBox x l)).Reachable x z}

private lemma mem_shiftedBox_iff_far {x z : Site d} {l : ℕ} :
    z ∈ shiftedBox x l ↔ linfNorm (z - x) ≤ l := by
  simp only [shiftedBox, box, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_Icc,
    linfNorm, Finset.sup_le_iff, Finset.mem_univ, true_implies]
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    have hi := hy i
    rw [add_sub_cancel_left]
    obtain h1 | h1 := Int.natAbs_eq (y i) <;> omega
  · intro h
    refine ⟨z - x, fun i => ?_, add_sub_cancel x z⟩
    have hi := h i
    obtain h1 | h1 := Int.natAbs_eq ((z - x) i) <;> omega

private lemma linfNorm_add_le_far (x y : Site d) :
    linfNorm (x + y) ≤ linfNorm x + linfNorm y := by
  simp only [linfNorm, Finset.sup_le_iff, Finset.mem_univ, true_implies]
  intro i
  calc (x i + y i).natAbs ≤ (x i).natAbs + (y i).natAbs := Int.natAbs_add_le _ _
    _ ≤ Finset.univ.sup (fun j => (x j).natAbs) + Finset.univ.sup (fun j => (y j).natAbs) :=
      Nat.add_le_add (Finset.le_sup (f := fun j => (x j).natAbs) (Finset.mem_univ i))
        (Finset.le_sup (f := fun j => (y j).natAbs) (Finset.mem_univ i))

private lemma linfNorm_adj_le_one {ω_b : BondConfig d} {u w : Site d}
    (h : (openBondGraph ω_b).Adj u w) : linfNorm (w - u) ≤ 1 := by
  simp only [linfNorm, Finset.sup_le_iff, Finset.mem_univ, true_implies]
  intro j
  rcases h with ⟨i, rfl, _⟩ | ⟨i, rfl, _⟩
  · rw [add_sub_cancel_left]; by_cases hj : j = i <;> simp [unitStep, hj]
  · have hsub : (w - (w + unitStep i)) j = -(unitStep i j) := by simp
    rw [hsub, Int.natAbs_neg]; by_cases hj : j = i <;> simp [unitStep, hj]

private lemma walk_first_exit_far (ω_b : BondConfig d) (x : Site d) (l : ℕ) :
    ∀ {u z : Site d}, (openBondGraph ω_b).Walk u z →
      linfNorm (u - x) ≤ l → l ≤ linfNorm (z - x) →
      ∃ w ∈ shiftedBox x l, linfNorm (w - x) = l ∧
        (restrictSet (openBondGraph ω_b) (shiftedBox x l)).Reachable u w := by
  intro u z p
  induction p with
  | @nil a =>
    intro hu hz
    exact ⟨a, mem_shiftedBox_iff_far.mpr hu, le_antisymm hu hz, .rfl⟩
  | @cons u w z hadj p' ih =>
    intro hu hz
    by_cases heq : linfNorm (u - x) = l
    · exact ⟨u, mem_shiftedBox_iff_far.mpr hu, heq, .rfl⟩
    · have hw_le : linfNorm (w - x) ≤ l := by
        have h1 : w - x = (w - u) + (u - x) := by abel
        have h2 := linfNorm_add_le_far (w - u) (u - x)
        have h3 := linfNorm_adj_le_one hadj
        rw [h1] at *; omega
      rcases ih hw_le hz with ⟨v, hv_mem, hv_norm, hv_reach⟩
      have hadj_box : (restrictSet (openBondGraph ω_b) (shiftedBox x l)).Adj u w :=
        ⟨mem_shiftedBox_iff_far.mpr hu, mem_shiftedBox_iff_far.mpr hw_le, hadj⟩
      exact ⟨v, hv_mem, hv_norm, hadj_box.reachable.trans hv_reach⟩

private lemma inInfiniteCluster_eq_iInter_armEventFar (x : Site d) :
    {ω_b : BondConfig d | InInfiniteCluster ω_b x} = ⋂ l : ℕ, armEventFar x l := by
  ext ω_b
  simp only [Set.mem_ofPred_eq, Set.mem_iInter, InInfiniteCluster, openCluster, armEventFar]
  constructor
  · intro hinf l
    have hnot : ¬ {y : Site d | (openBondGraph ω_b).Reachable x y} ⊆
        (shiftedBox x l : Set (Site d)) :=
      fun hsub => hinf ((shiftedBox x l).finite_toSet.subset hsub)
    rcases Set.not_subset.mp hnot with ⟨z, ⟨p⟩, hz_out⟩
    have hz_gt : l < linfNorm (z - x) := by
      by_contra hle
      exact hz_out (mem_shiftedBox_iff_far.mpr (not_lt.mp hle))
    exact walk_first_exit_far ω_b x l p (by simp [linfNorm]) hz_gt.le
  · intro hall hfin
    let M : ℕ := hfin.toFinset.sup (fun z => linfNorm (z - x))
    rcases hall (M + 1) with ⟨z, _, hz_norm, hreach⟩
    have hz_mem : z ∈ hfin.toFinset :=
      hfin.mem_toFinset.mpr (hreach.mono (restrictSet_le _ _))
    have hle : linfNorm (z - x) ≤ M := Finset.le_sup (f := fun w => linfNorm (w - x)) hz_mem
    omega

private lemma measurableSet_finite_bond_pred (S : Finset (LatticeBond d))
    (P : (S → Bool) → Prop) :
    MeasurableSet {ω_b : BondConfig d | P (S.restrict ω_b)} := by
  have hcont : Continuous (S.restrict : BondConfig d → (S → Bool)) :=
    continuous_pi fun e => continuous_apply e.1
  exact hcont.measurable (IsOpen.measurableSet (isOpen_discrete {s : S → Bool | P s}))

private lemma measurableSet_inInfiniteCluster (x : Site d) :
    MeasurableSet {ω_b : BondConfig d | InInfiniteCluster ω_b x} := by
  rw [inInfiniteCluster_eq_iInter_armEventFar]
  refine MeasurableSet.iInter fun l => ?_
  let S : Finset (LatticeBond d) := shiftedBox x l ×ˢ Finset.univ
  let extS : (S → Bool) → BondConfig d := fun s b => if hb : b ∈ S then s ⟨b, hb⟩ else false
  have hEq : armEventFar x l = {ω_b | extS (S.restrict ω_b) ∈ armEventFar x l} := by
    ext ω_b
    have hgr : restrictSet (openBondGraph (extS (S.restrict ω_b))) (shiftedBox x l) =
        restrictSet (openBondGraph ω_b) (shiftedBox x l) := by
      ext u w
      simp only [restrictSet, openBondGraph, extS, S, Finset.mem_product, Finset.mem_univ,
        and_true, Finset.restrict]
      constructor
      · rintro ⟨hu, hw, ⟨i, rfl, h1⟩ | ⟨i, rfl, h1⟩⟩
        · exact ⟨hu, hw, Or.inl ⟨i, rfl, by simpa [hu] using h1⟩⟩
        · exact ⟨hu, hw, Or.inr ⟨i, rfl, by simpa [hw] using h1⟩⟩
      · rintro ⟨hu, hw, ⟨i, rfl, h1⟩ | ⟨i, rfl, h1⟩⟩
        · exact ⟨hu, hw, Or.inl ⟨i, rfl, by simpa [hu] using h1⟩⟩
        · exact ⟨hu, hw, Or.inr ⟨i, rfl, by simpa [hw] using h1⟩⟩
    change ω_b ∈ armEventFar x l ↔ extS (S.restrict ω_b) ∈ armEventFar x l
    simp only [armEventFar, Set.mem_ofPred_eq, hgr]
  rw [hEq]
  exact measurableSet_finite_bond_pred S (fun s => extS s ∈ armEventFar x l)

private def CoexIn (v : Spin n) (Δ : Finset (Site d)) : Set (FKSample d n) :=
  {p | ∃ x ∈ Δ, ∃ y ∈ Δ, oppositePair v p x y}

private lemma measurableSet_coexIn (v : Spin n) (Δ : Finset (Site d)) :
    MeasurableSet (CoexIn v Δ) := by
  have hpair : ∀ x y : Site d, MeasurableSet {p : FKSample d n | oppositePair v p x y} := by
    intro x y
    unfold oppositePair
    have h1 : MeasurableSet {p : FKSample d n | InInfiniteCluster p.2 x} :=
      measurable_snd (measurableSet_inInfiniteCluster x)
    have h2 : MeasurableSet {p : FKSample d n | 0 < spinDot v (p.1 x)} :=
      measurableSet_lt measurable_const
        (continuous_spinDot.comp (continuous_const.prodMk
          ((continuous_apply x).comp continuous_fst))).measurable
    have h3 : MeasurableSet {p : FKSample d n | InInfiniteCluster p.2 y} :=
      measurable_snd (measurableSet_inInfiniteCluster y)
    have h4 : MeasurableSet {p : FKSample d n | spinDot v (p.1 y) < 0} :=
      measurableSet_lt
        (continuous_spinDot.comp (continuous_const.prodMk
          ((continuous_apply y).comp continuous_fst))).measurable
        measurable_const
    exact h1.inter (h2.inter (h3.inter h4))
  have hEq : CoexIn v Δ = ⋃ x ∈ Δ, ⋃ y ∈ Δ, {p : FKSample d n | oppositePair v p x y} := by
    ext p; simp [CoexIn]
  rw [hEq]
  exact Δ.measurableSet_biUnion fun x _ => Δ.measurableSet_biUnion fun y _ => hpair x y

private lemma openBondGraph_shiftBond_reachable_far (z : Site d) (ω_b : BondConfig d)
    (u w : Site d) :
    (openBondGraph (shiftBond z ω_b)).Reachable u w ↔
      (openBondGraph ω_b).Reachable (u + z) (w + z) := by
  have hadj : ∀ a b : Site d,
      (openBondGraph (shiftBond z ω_b)).Adj a b ↔ (openBondGraph ω_b).Adj (a + z) (b + z) := by
    intro a b
    have hstep : ∀ x y : Site d, ∀ i : Fin d,
        y = x + unitStep i ↔ y + z = (x + z) + unitStep i := fun x y i =>
      ⟨fun h => by rw [h]; abel, fun h => by
        calc y = (y + z) - z := by abel
          _ = ((x + z) + unitStep i) - z := by rw [h]
          _ = x + unitStep i := by abel⟩
    simp only [openBondGraph, shiftBond]
    constructor
    · rintro (⟨i, h1, h2⟩ | ⟨i, h1, h2⟩)
      · exact Or.inl ⟨i, (hstep a b i).mp h1, h2⟩
      · exact Or.inr ⟨i, (hstep b a i).mp h1, h2⟩
    · rintro (⟨i, h1, h2⟩ | ⟨i, h1, h2⟩)
      · exact Or.inl ⟨i, (hstep a b i).mpr h1, h2⟩
      · exact Or.inr ⟨i, (hstep b a i).mpr h1, h2⟩
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact .rfl
    | @cons a b c h _ ih => exact ((hadj a b).mp h).reachable.trans ih
  · intro hr
    have hbwd : ∀ {a b : Site d}, (openBondGraph ω_b).Reachable a b →
        (openBondGraph (shiftBond z ω_b)).Reachable (a - z) (b - z) := by
      intro a b ⟨p⟩
      induction p with
      | nil => exact .rfl
      | @cons x y c h _ ih =>
        have h' : (openBondGraph ω_b).Adj ((x - z) + z) ((y - z) + z) := by
          simpa [sub_add_cancel] using h
        exact ((hadj _ _).mpr h').reachable.trans ih
    simpa [add_sub_cancel_right] using hbwd hr

private lemma oppositePair_shift (v : Spin n) (z : Site d) (p : FKSample d n) (x y : Site d) :
    oppositePair v (shiftSite z p.1, shiftBond z p.2) x y ↔
      oppositePair v p (x + z) (y + z) := by
  have hinf : ∀ u : Site d,
      InInfiniteCluster (shiftBond z p.2) u ↔ InInfiniteCluster p.2 (u + z) := by
    intro u
    unfold InInfiniteCluster openCluster
    have hEq : {w : Site d | (openBondGraph (shiftBond z p.2)).Reachable u w} =
        (fun w : Site d => w - z) '' {w : Site d | (openBondGraph p.2).Reachable (u + z) w} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_image, openBondGraph_shiftBond_reachable_far]
      exact ⟨fun hw => ⟨w + z, hw, add_sub_cancel_right w z⟩,
        fun ⟨w', hw', hEq⟩ => by rw [← hEq, sub_add_cancel]; exact hw'⟩
    rw [hEq]
    exact Set.infinite_image_iff (fun a _ b _ hab => by
      calc a = (a - z) + z := by abel
        _ = (b - z) + z := by rw [hab]
        _ = b := by abel)
  simp only [oppositePair, hinf, shiftSite]

/-- Along any injective sequence of lattice translations `z : ℕ → Site d`, the `fkLaw` probability
that `Δ` meets infinite open clusters of both opposite colors tends to `0`. -/
private lemma fkLaw_coexIn_tendsto_zero
    (β : ℝ) (η : Measure (Config d n)) [IsProbabilityMeasure η] (v : Spin n)
    (hsep : ∀ (R : ℕ), 1 ≤ R → ∀ᵐ p ∂fkLaw β η v,
      (contacts v p).Finite →
        {xy : Site d × Site d | oppositePair v p xy.1 xy.2 ∧ l1Dist xy.1 xy.2 ≤ R}.Finite)
    (hfin : ∀ᵐ p ∂fkLaw β η v, (contacts v p).Finite)
    (Δ : Finset (Site d)) (z : ℕ → Site d) (hz : Function.Injective z) :
    Tendsto (fun k : ℕ => (fkLaw β (η.map (shiftSite (z k))) v).real (CoexIn v Δ))
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure (fkLaw β η v) :=
    isProb_map_far (measurable_fkPair β v)
  let R : ℕ := max 1 ((Δ ×ˢ Δ).sup (fun xy => l1Dist xy.1 xy.2))
  have hR1 : 1 ≤ R := le_max_left 1 _
  have hae : ∀ᵐ p ∂fkLaw β η v,
      {xy : Site d × Site d | oppositePair v p xy.1 xy.2 ∧ l1Dist xy.1 xy.2 ≤ R}.Finite := by
    filter_upwards [hfin, hsep R hR1] with p hp1 hp2
    exact hp2 hp1
  have hmeas_tr : ∀ k : ℕ, Measurable (fun p : FKSample d n =>
      (shiftSite (z k) p.1, shiftBond (z k) p.2)) := fun k =>
    ((continuous_shiftSite_far (z k)).measurable.comp measurable_fst).prodMk
      ((measurable_shiftBond (z k)).comp measurable_snd)
  let ind_k : ℕ → FKSample d n → ℝ := fun k p =>
    (CoexIn v Δ).indicator (fun _ => (1 : ℝ)) (shiftSite (z k) p.1, shiftBond (z k) p.2)
  have hrew : ∀ k : ℕ, (fkLaw β (η.map (shiftSite (z k))) v).real (CoexIn v Δ) =
      ∫ p, ind_k k p ∂(fkLaw β η v) := by
    intro k
    rw [fkLaw_map_shiftSite, map_measureReal_apply (hmeas_tr k) (measurableSet_coexIn v Δ),
      ← integral_indicator_one ((measurableSet_coexIn v Δ).preimage (hmeas_tr k))]
    rfl
  simp_rw [hrew]
  have hzero : ∫ _ : FKSample d n, (0 : ℝ) ∂(fkLaw β η v) = 0 := by simp
  rw [← hzero]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_
    (integrable_const (1 : ℝ)) ?_ ?_
  · intro k
    exact (measurable_const.indicator ((measurableSet_coexIn v Δ).preimage (hmeas_tr k))).aestronglyMeasurable
  · intro k
    refine Eventually.of_forall fun p => ?_
    dsimp [ind_k]
    by_cases h : (shiftSite (z k) p.1, shiftBond (z k) p.2) ∈ CoexIn v Δ <;> simp [h]
  · filter_upwards [hae] with p hp_fin
    let BadZ : Set (Site d) := ((fun q : (Site d × Site d) × Site d => q.1.1 - q.2) ''
      ({xy : Site d × Site d | oppositePair v p xy.1 xy.2 ∧ l1Dist xy.1 xy.2 ≤ R} ×ˢ
        (Δ : Set (Site d))))
    have hBadZ_fin : BadZ.Finite := (hp_fin.prod Δ.finite_toSet).image _
    have hpre_fin : (z ⁻¹' BadZ).Finite := hBadZ_fin.preimage hz.injOn
    have hev : ∀ᶠ k : ℕ in atTop, ind_k k p = 0 := by
      rw [eventually_atTop]
      by_cases hne : (z ⁻¹' BadZ).Nonempty
      · refine ⟨hpre_fin.toFinset.max' (by simpa [hpre_fin.mem_toFinset] using hne) + 1,
          fun k hk => ?_⟩
        have hnot : (shiftSite (z k) p.1, shiftBond (z k) p.2) ∉ CoexIn v Δ := by
          rintro ⟨x, hx, y, hy, hop⟩
          rw [oppositePair_shift] at hop
          have hxy_mem : (x, y) ∈ Δ ×ˢ Δ := Finset.mem_product.mpr ⟨hx, hy⟩
          have hdist : l1Dist (x + z k) (y + z k) ≤ R := by
            rw [l1Dist_add_right]
            exact le_trans (Finset.le_sup (f := fun xy : Site d × Site d => l1Dist xy.1 xy.2)
              hxy_mem) (le_max_right 1 _)
          have hzk : z k ∈ BadZ :=
            ⟨((x + z k, y + z k), x), ⟨⟨hop, hdist⟩, hx⟩, by dsimp; abel⟩
          have hk_mem : k ∈ hpre_fin.toFinset := hpre_fin.mem_toFinset.mpr hzk
          have hk_le := Finset.le_max' hpre_fin.toFinset k hk_mem
          omega
        simp [ind_k, hnot]
      · refine ⟨0, fun k _ => ?_⟩
        have hnot : (shiftSite (z k) p.1, shiftBond (z k) p.2) ∉ CoexIn v Δ := by
          rintro ⟨x, hx, y, hy, hop⟩
          rw [oppositePair_shift] at hop
          have hxy_mem : (x, y) ∈ Δ ×ˢ Δ := Finset.mem_product.mpr ⟨hx, hy⟩
          have hdist : l1Dist (x + z k) (y + z k) ≤ R := by
            rw [l1Dist_add_right]
            exact le_trans (Finset.le_sup (f := fun xy : Site d × Site d => l1Dist xy.1 xy.2)
              hxy_mem) (le_max_right 1 _)
          exact hne ⟨k, ⟨((x + z k, y + z k), x), ⟨⟨hop, hdist⟩, hx⟩, by dsimp; abel⟩⟩
        simp [ind_k, hnot]
    exact tendsto_const_nhds.congr' (hev.mono fun k hk => hk.symm)

end FKSeparationVanishing

/-! ## Section 3: Finite-Volume Edwards–Sokal Free Correlation Lower Bound -/

section FiniteVolumeEdwardsSokal

variable {d : ℕ}

/-! ### Ahlswede–Daykin Four Functions Theorem and Holley Inequality on Boolean Hypercubes -/

private def bOr {ι : Type*} (x y : ι → Bool) : ι → Bool := fun i => x i || y i
private def bAnd {ι : Type*} (x y : ι → Bool) : ι → Bool := fun i => x i && y i
private def bLe {ι : Type*} (x y : ι → Bool) : Prop := ∀ i, x i = true → y i = true

private lemma ahlswede_daykin_one {a0 a1 b0 b1 c0 c1 d0 d1 : ℝ}
    (_ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (_hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1)
    (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hd0 : 0 ≤ d0) (hd1 : 0 ≤ d1)
    (h00 : a0 * b0 ≤ c0 * d0) (h01 : a0 * b1 ≤ c1 * d0)
    (h10 : a1 * b0 ≤ c1 * d0) (h11 : a1 * b1 ≤ c1 * d1) :
    (a0 + a1) * (b0 + b1) ≤ (c0 + c1) * (d0 + d1) := by
  rcases eq_or_lt_of_le hc1 with rfl | hc1_pos
  · nlinarith
  · rcases eq_or_lt_of_le hd0 with rfl | hd0_pos
    · nlinarith
    · have hid : (c1 * d0) * ((c0 + c1) * (d0 + d1) - (a0 + a1) * (b0 + b1)) =
          (c1 * d0) * (c0 * d0 - a0 * b0) + (c1 * d0) * (c1 * d1 - a1 * b1) +
            ((c0 * d0) * (c1 * d1) - (a0 * b0) * (a1 * b1)) +
            (c1 * d0 - a0 * b1) * (c1 * d0 - a1 * b0) := by ring
      have hprod : (a0 * b0) * (a1 * b1) ≤ (c0 * d0) * (c1 * d1) :=
        mul_le_mul h00 h11 (mul_nonneg ha1 hb1) (mul_nonneg hc0 hd0)
      have hpos : 0 < c1 * d0 := mul_pos hc1_pos hd0_pos
      have hnn : 0 ≤ (c1 * d0) * ((c0 + c1) * (d0 + d1) - (a0 + a1) * (b0 + b1)) := by
        rw [hid]
        have t1 : 0 ≤ (c1 * d0) * (c0 * d0 - a0 * b0) :=
          mul_nonneg hpos.le (sub_nonneg.mpr h00)
        have t2 : 0 ≤ (c1 * d0) * (c1 * d1 - a1 * b1) :=
          mul_nonneg hpos.le (sub_nonneg.mpr h11)
        have t3 : 0 ≤ (c0 * d0) * (c1 * d1) - (a0 * b0) * (a1 * b1) := sub_nonneg.mpr hprod
        have t4 : 0 ≤ (c1 * d0 - a0 * b1) * (c1 * d0 - a1 * b0) :=
          mul_nonneg (sub_nonneg.mpr h01) (sub_nonneg.mpr h10)
        linarith
      nlinarith

private lemma sum_fin_succ_bool {m : ℕ} (f : (Fin (m + 1) → Bool) → ℝ) :
    (∑ x : Fin (m + 1) → Bool, f x) =
      (∑ x' : Fin m → Bool, f (Fin.cons false x')) +
        (∑ x' : Fin m → Bool, f (Fin.cons true x')) := by
  let e : (Bool × (Fin m → Bool)) ≃ (Fin (m + 1) → Bool) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun x => (x 0, Fin.tail x)
      left_inv := fun ⟨b, x'⟩ =>
        Prod.ext (Fin.cons_zero (α := fun _ => Bool) b x')
          (Fin.tail_cons (α := fun _ => Bool) b x')
      right_inv := fun x => Fin.cons_self_tail x }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, e]
  exact add_comm _ _

private lemma ahlswede_daykin_fin :
    ∀ (m : ℕ) (fa fb fc fd : (Fin m → Bool) → ℝ),
      (∀ x, 0 ≤ fa x) → (∀ x, 0 ≤ fb x) → (∀ x, 0 ≤ fc x) → (∀ x, 0 ≤ fd x) →
      (∀ x y, fa x * fb y ≤ fc (bOr x y) * fd (bAnd x y)) →
      (∑ x, fa x) * (∑ y, fb y) ≤ (∑ z, fc z) * (∑ w, fd w)
  | 0, fa, fb, fc, fd, _, _, _, _, h => by
      have huniq : ∀ x : Fin 0 → Bool, x = Fin.elim0 := fun x => funext fun i => Fin.elim0 i
      have hsum : ∀ g : (Fin 0 → Bool) → ℝ, (∑ x, g x) = g Fin.elim0 := fun g => by
        rw [Finset.sum_eq_single Fin.elim0 (fun x _ hx => (hx (huniq x)).elim)
          (fun h0 => (h0 (Finset.mem_univ _)).elim)]
      rw [hsum fa, hsum fb, hsum fc, hsum fd]
      have hor : bOr (Fin.elim0 : Fin 0 → Bool) Fin.elim0 = Fin.elim0 := huniq _
      have hand : bAnd (Fin.elim0 : Fin 0 → Bool) Fin.elim0 = Fin.elim0 := huniq _
      simpa [hor, hand] using h Fin.elim0 Fin.elim0
  | m + 1, fa, fb, fc, fd, hfa, hfb, hfc, hfd, h => by
      rw [sum_fin_succ_bool fa, sum_fin_succ_bool fb, sum_fin_succ_bool fc, sum_fin_succ_bool fd]
      have hpair : ∀ s t : Bool,
          (∑ x', fa (Fin.cons s x')) * (∑ y', fb (Fin.cons t y')) ≤
            (∑ z', fc (Fin.cons (s || t) z')) * (∑ w', fd (Fin.cons (s && t) w')) := by
        intro s t
        refine ahlswede_daykin_fin m
          (fun x' => fa (Fin.cons s x')) (fun y' => fb (Fin.cons t y'))
          (fun z' => fc (Fin.cons (s || t) z')) (fun w' => fd (Fin.cons (s && t) w'))
          (fun x' => hfa _) (fun y' => hfb _) (fun z' => hfc _) (fun w' => hfd _) (fun x' y' => ?_)
        have hor : bOr (Fin.cons s x') (Fin.cons t y') = Fin.cons (s || t) (bOr x' y') := by
          ext j; refine Fin.cases rfl (fun k => rfl) j
        have hand : bAnd (Fin.cons s x') (Fin.cons t y') = Fin.cons (s && t) (bAnd x' y') := by
          ext j; refine Fin.cases rfl (fun k => rfl) j
        simpa only [hor, hand] using h (Fin.cons s x') (Fin.cons t y')
      exact ahlswede_daykin_one
        (Finset.sum_nonneg fun _ _ => hfa _) (Finset.sum_nonneg fun _ _ => hfa _)
        (Finset.sum_nonneg fun _ _ => hfb _) (Finset.sum_nonneg fun _ _ => hfb _)
        (Finset.sum_nonneg fun _ _ => hfc _) (Finset.sum_nonneg fun _ _ => hfc _)
        (Finset.sum_nonneg fun _ _ => hfd _) (Finset.sum_nonneg fun _ _ => hfd _)
        (hpair false false) (hpair false true) (hpair true false) (hpair true true)

private lemma holley_finset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w₁ w₂ f₁ f₂ : (ι → Bool) → ℝ)
    (hw₁ : ∀ x, 0 ≤ w₁ x) (hw₂ : ∀ y, 0 ≤ w₂ y)
    (hZ₁ : 0 < ∑ x, w₁ x) (hZ₂ : 0 < ∑ y, w₂ y)
    (hhol : ∀ x y, w₁ x * w₂ y ≤ w₂ (bOr x y) * w₁ (bAnd x y))
    (hf₁ : ∀ x, 0 ≤ f₁ x) (hf₂ : ∀ y, 0 ≤ f₂ y)
    (hmono : ∀ x y, bLe x y → f₁ x ≤ f₂ y) :
    (∑ x, w₁ x * f₁ x) / (∑ x, w₁ x) ≤ (∑ y, w₂ y * f₂ y) / (∑ y, w₂ y) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let tr : (Fin (Fintype.card ι) → Bool) ≃ (ι → Bool) := Equiv.piCongrLeft' (fun _ => Bool) e.symm
  have htr_or : ∀ a b, tr (bOr a b) = bOr (tr a) (tr b) := fun _ _ => rfl
  have htr_and : ∀ a b, tr (bAnd a b) = bAnd (tr a) (tr b) := fun _ _ => rfl
  have had := ahlswede_daykin_fin (Fintype.card ι)
    (fun a => w₁ (tr a) * f₁ (tr a))
    (fun b => w₂ (tr b))
    (fun c => w₂ (tr c) * f₂ (tr c))
    (fun d => w₁ (tr d))
    (fun a => mul_nonneg (hw₁ _) (hf₁ _))
    (fun b => hw₂ _)
    (fun c => mul_nonneg (hw₂ _) (hf₂ _))
    (fun d => hw₁ _)
    (fun a b => by
      have hle : bLe (tr a) (tr (bOr a b)) := fun i hi => by
        rw [htr_or]; dsimp [bOr]; simp [hi]
      have h1 : w₁ (tr a) * w₂ (tr b) ≤ w₂ (tr (bOr a b)) * w₁ (tr (bAnd a b)) := by
        rw [htr_or, htr_and]; exact hhol (tr a) (tr b)
      have h2 : f₁ (tr a) ≤ f₂ (tr (bOr a b)) := hmono _ _ hle
      calc (w₁ (tr a) * f₁ (tr a)) * w₂ (tr b)
          = (w₁ (tr a) * w₂ (tr b)) * f₁ (tr a) := by ring
        _ ≤ (w₂ (tr (bOr a b)) * w₁ (tr (bAnd a b))) * f₂ (tr (bOr a b)) :=
          mul_le_mul h1 h2 (hf₁ _) (mul_nonneg (hw₂ _) (hw₁ _))
        _ = (w₂ (tr (bOr a b)) * f₂ (tr (bOr a b))) * w₁ (tr (bAnd a b)) := by ring)
  rw [Equiv.sum_comp tr (fun x => w₁ x * f₁ x), Equiv.sum_comp tr w₂,
    Equiv.sum_comp tr (fun z => w₂ z * f₂ z), Equiv.sum_comp tr w₁] at had
  exact (div_le_div_iff₀ hZ₁ hZ₂).mpr (by linarith)

/-! ### Boolean `xor` Subgroups and Edge-Filter Ratios -/

private def xorSpin (b : Bool) : ℝ := if b then -1 else 1

private lemma xorSpin_xor (a b : Bool) : xorSpin (xor a b) = xorSpin a * xorSpin b := by
  cases a <;> cases b <;> norm_num [xorSpin]

private lemma xorSpin_mul_eq_ite (a b : Bool) :
    xorSpin a * xorSpin b = if a = b then 1 else -1 := by
  cases a <;> cases b <;> norm_num [xorSpin]

private lemma isingSpin_xor_mul_eq (a b s : Bool) :
    isingSpin (xor a s) * isingSpin (xor b s) = xorSpin a * xorSpin b := by
  cases a <;> cases b <;> cases s <;> norm_num [isingSpin, xorSpin]

private lemma xorSpin_subgroup_corr {V : Type*} [Fintype V] [DecidableEq V]
    (H : Finset (V → Bool))
    (hclosed : ∀ a ∈ H, ∀ b ∈ H, (fun v => xor (a v) (b v)) ∈ H)
    (x y : V) :
    (∑ a ∈ H, xorSpin (a x) * xorSpin (a y)) =
      if (∀ a ∈ H, a x = a y) then (H.card : ℝ) else 0 := by
  by_cases hall : ∀ a ∈ H, a x = a y
  · rw [ite_eq_left_iff.mpr fun h => (h hall).elim]
    calc (∑ a ∈ H, xorSpin (a x) * xorSpin (a y))
        = ∑ _a ∈ H, (1 : ℝ) := Finset.sum_congr rfl fun a ha => by
          rw [xorSpin_mul_eq_ite]; simp [hall a ha]
      _ = (H.card : ℝ) := by simp
  · rw [ite_eq_right_iff.mpr fun h => (hall h).elim]
    rcases not_forall.mp hall with ⟨a₀, ha₀'⟩
    rcases not_imp.mp ha₀' with ⟨ha₀, hne⟩
    have hprod₀ : xorSpin (a₀ x) * xorSpin (a₀ y) = -1 := by
      rw [xorSpin_mul_eq_ite]; simp [hne]
    let S : ℝ := ∑ a ∈ H, xorSpin (a x) * xorSpin (a y)
    have hbij : S = -S := by
      dsimp [S]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun a _ => fun v => xor (a₀ v) (a v))
        (fun a ha => hclosed a₀ ha₀ a ha)
        (fun a₁ _ a₂ _ hEq => funext fun v => by
          have hv := congrFun hEq v
          change (a₀ v ^^ a₁ v) = (a₀ v ^^ a₂ v) at hv
          simpa using congrArg (fun b => xor (a₀ v) b) hv)
        (fun b hb => ⟨fun v => xor (a₀ v) (b v), hclosed a₀ ha₀ b hb,
          funext fun v => by
            change (a₀ v ^^ (a₀ v ^^ b v)) = b v
            cases a₀ v <;> cases b v <;> rfl⟩)
        (fun a _ => by
          rw [xorSpin_xor, xorSpin_xor]
          have hr : xorSpin (a₀ x) * xorSpin (a x) * (xorSpin (a₀ y) * xorSpin (a y)) =
              (xorSpin (a₀ x) * xorSpin (a₀ y)) * (xorSpin (a x) * xorSpin (a y)) := by ring
          rw [hr, hprod₀]; ring)
    linarith

private lemma xorSpin_subgroup_filter_card {V : Type*} [Fintype V] [DecidableEq V]
    (H : Finset (V → Bool))
    (hclosed : ∀ a ∈ H, ∀ b ∈ H, (fun v => xor (a v) (b v)) ∈ H)
    (u v : V) :
    ((H.filter (fun a => a u = a v)).card : ℝ) =
      (if (∀ a ∈ H, a u = a v) then (1 : ℝ) else (1 / 2 : ℝ)) * (H.card : ℝ) := by
  let H' := H.filter (fun a => a u = a v)
  have hcorr := xorSpin_subgroup_corr H hclosed u v
  have hsum : (∑ a ∈ H, xorSpin (a u) * xorSpin (a v)) = 2 * (H'.card : ℝ) - (H.card : ℝ) := by
    simp_rw [xorSpin_mul_eq_ite]
    have hsplit : (∑ a ∈ H, if a u = a v then (1 : ℝ) else -1) =
        (∑ a ∈ H', (1 : ℝ)) + (∑ a ∈ H.filter (fun a => ¬ a u = a v), (-1 : ℝ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not H (fun a : V → Bool => a u = a v)]
      congr 1
      · exact Finset.sum_congr rfl fun a ha => by simp [(Finset.mem_filter.mp ha).2]
      · exact Finset.sum_congr rfl fun a ha => by simp [(Finset.mem_filter.mp ha).2]
    have hcardR : (H'.card : ℝ) + ((H.filter (fun a => ¬ a u = a v)).card : ℝ) = (H.card : ℝ) := by
      have h1 := Finset.sum_filter_add_sum_filter_not H (fun a : V → Bool => a u = a v)
        (fun _ => (1 : ℝ))
      simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using h1
    rw [hsplit]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg]
    linarith
  rw [hsum] at hcorr
  by_cases hall : ∀ a ∈ H, a u = a v
  · rw [ite_eq_left_iff.mpr fun h => (h hall).elim] at hcorr ⊢; linarith
  · rw [ite_eq_right_iff.mpr fun h => (hall h).elim] at hcorr ⊢; linarith

private lemma subgroup_card_holley
    {ι V₁ V₂ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (H₁₀ : Finset (V₁ → Bool)) (H₂₀ : Finset (V₂ → Bool))
    (h0₁ : (fun _ => false) ∈ H₁₀) (h0₂ : (fun _ => false) ∈ H₂₀)
    (hcl₁ : ∀ a ∈ H₁₀, ∀ b ∈ H₁₀, (fun v => xor (a v) (b v)) ∈ H₁₀)
    (hcl₂ : ∀ a ∈ H₂₀, ∀ b ∈ H₂₀, (fun v => xor (a v) (b v)) ∈ H₂₀)
    (u₁ v₁ : ι → V₁) (u₂ v₂ : ι → V₂)
    (π : (V₂ → Bool) → (V₁ → Bool))
    (hπ₀ : ∀ d ∈ H₂₀, π d ∈ H₁₀)
    (hπ_uv : ∀ (e : ι) (d : V₂ → Bool), π d (u₁ e) = d (u₂ e) ∧ π d (v₁ e) = d (v₂ e)) :
    let H₁ : (ι → Bool) → Finset (V₁ → Bool) := fun η =>
      H₁₀.filter (fun a => ∀ e, η e = true → a (u₁ e) = a (v₁ e))
    let H₂ : (ι → Bool) → Finset (V₂ → Bool) := fun η =>
      H₂₀.filter (fun d => ∀ e, η e = true → d (u₂ e) = d (v₂ e))
    (∀ η, 0 < (H₁ η).card) ∧ (∀ η, 0 < (H₂ η).card) ∧
    (∀ A B, bLe A B → ∀ d ∈ H₂ B, π d ∈ H₁ A) ∧
    (∀ η₁ η₂, ((H₁ η₁).card : ℝ) * ((H₂ η₂).card : ℝ) ≤
      ((H₂ (bOr η₁ η₂)).card : ℝ) * ((H₁ (bAnd η₁ η₂)).card : ℝ)) := by
  intro H₁ H₂
  have hpos₁ : ∀ η, 0 < (H₁ η).card := fun η =>
    Finset.card_pos.mpr ⟨fun _ => false, Finset.mem_filter.mpr ⟨h0₁, fun _ _ => rfl⟩⟩
  have hpos₂ : ∀ η, 0 < (H₂ η).card := fun η =>
    Finset.card_pos.mpr ⟨fun _ => false, Finset.mem_filter.mpr ⟨h0₂, fun _ _ => rfl⟩⟩
  have hcl_H₁ : ∀ (η : ι → Bool), ∀ a ∈ H₁ η, ∀ b ∈ H₁ η, (fun v => xor (a v) (b v)) ∈ H₁ η := by
    intro η a ha b hb
    rcases Finset.mem_filter.mp ha with ⟨ha₀, hae⟩
    rcases Finset.mem_filter.mp hb with ⟨hb₀, hbe⟩
    exact Finset.mem_filter.mpr ⟨hcl₁ a ha₀ b hb₀, fun e he => by simp [hae e he, hbe e he]⟩
  have hcl_H₂ : ∀ (η : ι → Bool), ∀ a ∈ H₂ η, ∀ b ∈ H₂ η, (fun v => xor (a v) (b v)) ∈ H₂ η := by
    intro η a ha b hb
    rcases Finset.mem_filter.mp ha with ⟨ha₀, hae⟩
    rcases Finset.mem_filter.mp hb with ⟨hb₀, hbe⟩
    exact Finset.mem_filter.mpr ⟨hcl₂ a ha₀ b hb₀, fun e he => by simp [hae e he, hbe e he]⟩
  have hmap : ∀ A B, bLe A B → ∀ d ∈ H₂ B, π d ∈ H₁ A := by
    intro A B hAB d hd
    rcases Finset.mem_filter.mp hd with ⟨hd₀, hde⟩
    refine Finset.mem_filter.mpr ⟨hπ₀ d hd₀, fun e he => ?_⟩
    rw [(hπ_uv e d).1, (hπ_uv e d).2]
    exact hde e (hAB e he)
  refine ⟨hpos₁, hpos₂, hmap, fun η₁ η₂ => ?_⟩
  -- Swap `η₁ ↔ η₂`: add edges of `S = {e | η₁ e = true ∧ η₂ e = false}` to `η₁ ⊓ η₂` and `η₂`
  let S₀ : Finset ι := Finset.univ.filter (fun e => η₁ e = true ∧ η₂ e = false)
  let A_of : Finset ι → (ι → Bool) := fun S e => (η₁ e && η₂ e) || decide (e ∈ S)
  let B_of : Finset ι → (ι → Bool) := fun S e => η₂ e || decide (e ∈ S)
  have hstep : ∀ S : Finset ι, S ⊆ S₀ →
      ((H₁ (A_of S)).card : ℝ) * ((H₂ η₂).card : ℝ) ≤
        ((H₂ (B_of S)).card : ℝ) * ((H₁ (bAnd η₁ η₂)).card : ℝ) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      have hA : A_of ∅ = bAnd η₁ η₂ := by ext e; simp [A_of, bAnd]
      have hB : B_of ∅ = η₂ := by ext e; simp [B_of]
      rw [hA, hB, mul_comm]
    | @insert e₀ S he₀ ih =>
      intro hsub
      have he₀_S₀ : e₀ ∈ S₀ := hsub (Finset.mem_insert_self e₀ S)
      have hS_sub : S ⊆ S₀ := fun x hx => hsub (Finset.mem_insert_of_mem hx)
      have hih := ih hS_sub
      have hη₂_false : η₂ e₀ = false := (Finset.mem_filter.mp he₀_S₀).2.2
      have hle_AB : bLe (A_of S) (B_of S) := fun e he => by
        dsimp [A_of, B_of] at he ⊢
        rcases Bool.or_eq_true_iff.mp he with h1 | h2
        · exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.and_eq_true_iff.mp h1).2)
        · exact Bool.or_eq_true_iff.mpr (Or.inr h2)
      have hA_ins : H₁ (A_of (insert e₀ S)) =
          (H₁ (A_of S)).filter (fun a => a (u₁ e₀) = a (v₁ e₀)) := by
        ext a
        simp only [H₁, Finset.mem_filter, A_of, Finset.mem_insert]
        constructor
        · rintro ⟨ha₀, hall⟩
          refine ⟨⟨ha₀, fun e he => hall e ?_⟩, hall e₀ (by simp)⟩
          rcases Bool.or_eq_true_iff.mp he with h1 | h2
          · simp [h1]
          · simp [h2]
        · rintro ⟨⟨ha₀, hall⟩, heq₀⟩
          refine ⟨ha₀, fun e he => ?_⟩
          rcases Bool.or_eq_true_iff.mp he with h1 | h2
          · exact hall e (by simp [h1])
          · rw [decide_eq_true_eq] at h2
            rcases h2 with rfl | hmem
            · exact heq₀
            · exact hall e (by simp [hmem])
      have hB_ins : H₂ (B_of (insert e₀ S)) =
          (H₂ (B_of S)).filter (fun d => d (u₂ e₀) = d (v₂ e₀)) := by
        ext d
        simp only [H₂, Finset.mem_filter, B_of, Finset.mem_insert]
        constructor
        · rintro ⟨hd₀, hall⟩
          refine ⟨⟨hd₀, fun e he => hall e ?_⟩, hall e₀ (by simp)⟩
          rcases Bool.or_eq_true_iff.mp he with h1 | h2
          · simp [h1]
          · simp [h2]
        · rintro ⟨⟨hd₀, hall⟩, heq₀⟩
          refine ⟨hd₀, fun e he => ?_⟩
          rcases Bool.or_eq_true_iff.mp he with h1 | h2
          · exact hall e (by simp [h1])
          · rw [decide_eq_true_eq] at h2
            rcases h2 with rfl | hmem
            · exact heq₀
            · exact hall e (by simp [hmem])
      rw [hA_ins, hB_ins,
        xorSpin_subgroup_filter_card (H₁ (A_of S)) (hcl_H₁ (A_of S)),
        xorSpin_subgroup_filter_card (H₂ (B_of S)) (hcl_H₂ (B_of S))]
      let c₁ : ℝ := if (∀ a ∈ H₁ (A_of S), a (u₁ e₀) = a (v₁ e₀)) then 1 else (1 / 2 : ℝ)
      let c₂ : ℝ := if (∀ d ∈ H₂ (B_of S), d (u₂ e₀) = d (v₂ e₀)) then 1 else (1 / 2 : ℝ)
      have hc₁_pos : 0 < c₁ := by dsimp [c₁]; split_ifs <;> norm_num
      have hc_le : c₁ ≤ c₂ := by
        dsimp [c₁, c₂]
        by_cases h1 : ∀ a ∈ H₁ (A_of S), a (u₁ e₀) = a (v₁ e₀)
        · have h2 : ∀ d ∈ H₂ (B_of S), d (u₂ e₀) = d (v₂ e₀) := fun d hd => by
            have := h1 (π d) (hmap _ _ hle_AB d hd)
            rwa [(hπ_uv e₀ d).1, (hπ_uv e₀ d).2] at this
          rw [ite_eq_left_iff.mpr fun h => (h h1).elim, ite_eq_left_iff.mpr fun h => (h h2).elim]
        · rw [ite_eq_right_iff.mpr fun h => (h1 h).elim]; split_ifs <;> norm_num
      calc (c₁ * ((H₁ (A_of S)).card : ℝ)) * ((H₂ η₂).card : ℝ)
          = c₁ * (((H₁ (A_of S)).card : ℝ) * ((H₂ η₂).card : ℝ)) := by ring
        _ ≤ c₂ * (((H₂ (B_of S)).card : ℝ) * ((H₁ (bAnd η₁ η₂)).card : ℝ)) :=
          mul_le_mul hc_le hih (by positivity) (hc₁_pos.le.trans hc_le)
        _ = (c₂ * ((H₂ (B_of S)).card : ℝ)) * ((H₁ (bAnd η₁ η₂)).card : ℝ) := by ring
  have hAS₀ : A_of S₀ = η₁ := by
    ext e; dsimp [A_of, S₀]
    cases h1 : η₁ e <;> cases h2 : η₂ e <;> simp [h1, h2]
  have hBS₀ : B_of S₀ = bOr η₁ η₂ := by
    ext e; dsimp [B_of, bOr, S₀]
    cases h1 : η₁ e <;> cases h2 : η₂ e <;> simp [h1, h2]
  simpa only [hAS₀, hBS₀] using hstep S₀ (Finset.Subset.refl S₀)

/-! ### Finite Lattice Bond Bijections and Ising Energy Identities -/

private def bondEdgeFar (b : LatticeBond d) : Sym2 (Site d) :=
  s(b.1, b.1 + unitStep b.2)

private lemma bondEdgeFar_injective : Function.Injective (bondEdgeFar (d := d)) := by
  rintro ⟨x₁, i₁⟩ ⟨x₂, i₂⟩ h
  rw [bondEdgeFar, bondEdgeFar, Sym2.eq_iff] at h
  rcases h with ⟨rfl, hstep⟩ | ⟨h1, h2⟩
  · refine Prod.ext rfl ?_
    by_contra hij
    have h0 := congrFun (add_left_cancel hstep) i₁
    simp [unitStep, hij] at h0
  · exfalso
    have hsum : unitStep i₁ + unitStep i₂ = (0 : Site d) := by
      ext j
      have h1j := congrFun h1 j
      have h2j := congrFun h2 j
      simp only [Pi.add_apply, Pi.zero_apply] at h1j h2j ⊢
      linarith
    have hi₁ := congrFun hsum i₁
    by_cases hij : i₁ = i₂
    · subst hij; simp [unitStep] at hi₁
    · simp [unitStep, hij] at hi₁

private def touchingBonds (Λ : Finset (Site d)) : Finset (LatticeBond d) :=
  ((Λ ∪ exteriorSites Λ) ×ˢ (Finset.univ : Finset (Fin d))).filter
    (fun b => b.1 ∈ Λ ∨ b.1 + unitStep b.2 ∈ Λ)

private def internalBondsFar (Δ : Finset (Site d)) : Finset (LatticeBond d) :=
  (Δ ×ˢ (Finset.univ : Finset (Fin d))).filter (fun b => b.1 + unitStep b.2 ∈ Δ)

private lemma mem_nnNeighbors_iff_far {x y : Site d} :
    y ∈ nnNeighbors x ↔ ∃ i : Fin d, y = x + unitStep i ∨ y = x - unitStep i := by
  simp [nnNeighbors]

private lemma image_bondEdgeFar_touchingBonds (Λ : Finset (Site d)) :
    (touchingBonds Λ).image bondEdgeFar = touchingEdges Λ := by
  ext e
  simp only [Finset.mem_image, touchingBonds, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, and_true, touchingEdges, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨x, i⟩, ⟨_, hx | hxi⟩, rfl⟩
    · exact ⟨x, hx, x + unitStep i, mem_nnNeighbors_iff_far.mpr ⟨i, Or.inl rfl⟩, rfl⟩
    · refine ⟨x + unitStep i, hxi, x, mem_nnNeighbors_iff_far.mpr ⟨i, Or.inr (by abel)⟩, ?_⟩
      exact Sym2.eq_swap
  · rintro ⟨x, hx, y, hy, rfl⟩
    rcases mem_nnNeighbors_iff_far.mp hy with ⟨i, rfl | rfl⟩
    · exact ⟨(x, i), ⟨Finset.mem_union_left _ hx, Or.inl hx⟩, rfl⟩
    · refine ⟨(x - unitStep i, i), ⟨?_, Or.inr (by simpa using hx)⟩, ?_⟩
      · by_cases hmem : x - unitStep i ∈ Λ
        · exact Finset.mem_union_left _ hmem
        · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨?_, hmem⟩)
          exact Finset.mem_biUnion.mpr ⟨x, hx, mem_nnNeighbors_iff_far.mpr ⟨i, Or.inr rfl⟩⟩
      · dsimp [bondEdgeFar]
        rw [sub_add_cancel]
        exact Sym2.eq_swap

private lemma image_bondEdgeFar_internalBondsFar (Δ : Finset (Site d)) :
    (internalBondsFar Δ).image bondEdgeFar = internalEdges Δ := by
  ext e
  simp only [Finset.mem_image, internalBondsFar, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, and_true, internalEdges, touchingEdges, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨x, i⟩, ⟨hx, hxi⟩, rfl⟩
    refine ⟨⟨x, hx, x + unitStep i, mem_nnNeighbors_iff_far.mpr ⟨i, Or.inl rfl⟩, rfl⟩,
      fun v hv => ?_⟩
    rw [bondEdgeFar, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl <;> assumption
  · rintro ⟨⟨a, _, b, hb, hEq⟩, hall⟩
    have ha : a ∈ Δ := hall a (hEq ▸ Sym2.mem_mk_left a b)
    have hbΔ : b ∈ Δ := hall b (hEq ▸ Sym2.mem_mk_right a b)
    rcases mem_nnNeighbors_iff_far.mp hb with ⟨i, rfl | rfl⟩
    · exact ⟨(a, i), ⟨ha, hbΔ⟩, hEq⟩
    · refine ⟨(a - unitStep i, i), ⟨hbΔ, by simpa using ha⟩, ?_⟩
      rw [← hEq, bondEdgeFar, sub_add_cancel, Sym2.eq_swap]

private lemma internalBondsFar_subset_touchingBonds {Δ Λ : Finset (Site d)} (h : Δ ⊆ Λ) :
    internalBondsFar Δ ⊆ touchingBonds Λ := by
  intro b hb
  simp only [internalBondsFar, touchingBonds, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, and_true] at hb ⊢
  exact ⟨Finset.mem_union_left _ (h hb.1), Or.inl (h hb.1)⟩

private def JSub (β : ℝ) (r : Site d → ℝ) (Λ : Finset (Site d)) : Sym2 Λ → ℝ :=
  fun e => embeddedCoupling β r (Sym2.map Subtype.val e)

private def bdryField (β : ℝ) (r : Site d → ℝ) (Λ : Finset (Site d))
    (τ : SignConfig d) (x : Λ) : ℝ :=
  ∑ y ∈ nnNeighbors x.1 \ Λ, β * r x.1 * r y * isingSpin (τ y)

private lemma image_internalEdgesSub_far (Λ : Finset (Site d)) :
    (internalEdgesSub Λ).image (Sym2.map Subtype.val) = internalEdges Λ := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨e', he', hmap_eq⟩
      rw [← hmap_eq]
      induction e' using Sym2.ind with
      | _ a b =>
        simp only [internalEdgesSub, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
          Finset.mem_attach, true_and] at he'
        rcases he' with ⟨⟨u, v⟩, huv, hEq⟩
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact huv
        · simpa [Sym2.eq_swap] using huv
    · intro he
      have hall := (Finset.mem_filter.mp he).2
      have hx : x ∈ Λ := hall x (Sym2.mem_mk_left x y)
      have hy : y ∈ Λ := hall y (Sym2.mem_mk_right x y)
      refine ⟨s(⟨x, hx⟩, ⟨y, hy⟩), ?_, by simp⟩
      simp only [internalEdgesSub, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
        Finset.mem_attach, true_and]
      exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), he, rfl⟩

private lemma boundaryEdges_eq_biUnion_far (Λ : Finset (Site d)) :
    boundaryEdges Λ = Λ.biUnion (fun x => (nnNeighbors x \ Λ).image (fun y => s(x, y))) := by
  ext e
  simp only [boundaryEdges, touchingEdges, Finset.mem_filter, Finset.mem_biUnion,
    Finset.mem_image, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨x, hx, y, hy, rfl⟩, hnot⟩
    have hy_out : y ∉ Λ := fun hyΛ => hnot fun v hv => by
      rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> assumption
    exact ⟨x, hx, y, ⟨hy, hy_out⟩, rfl⟩
  · rintro ⟨x, hx, y, ⟨hy, hy_out⟩, rfl⟩
    exact ⟨⟨x, hx, y, hy, rfl⟩, fun hall => hy_out (hall y (Sym2.mem_mk_right x y))⟩

private lemma isingEnergy_eq_sum_touchingBonds (β : ℝ) (r : Site d → ℝ)
    (Λ : Finset (Site d)) (τ : SignConfig d) (σ : Λ → Bool) :
    isingEnergy (internalEdgesSub Λ) (JSub β r Λ) (bdryField β r Λ τ) σ =
      ∑ b ∈ touchingBonds Λ,
        (β * r b.1 * r (b.1 + unitStep b.2)) *
          (isingSpin (glueSign Λ σ τ b.1) * isingSpin (glueSign Λ σ τ (b.1 + unitStep b.2))) := by
  have hrhs : (∑ b ∈ touchingBonds Λ,
      (β * r b.1 * r (b.1 + unitStep b.2)) *
        (isingSpin (glueSign Λ σ τ b.1) * isingSpin (glueSign Λ σ τ (b.1 + unitStep b.2)))) =
      ∑ e ∈ touchingEdges Λ, embeddedCoupling β r e * edgeSpin (glueSign Λ σ τ) e := by
    rw [← image_bondEdgeFar_touchingBonds, Finset.sum_image (fun _ _ _ _ h => bondEdgeFar_injective h)]
    rfl
  rw [hrhs]
  have hsplit : (∑ e ∈ touchingEdges Λ, embeddedCoupling β r e * edgeSpin (glueSign Λ σ τ) e) =
      (∑ e ∈ internalEdges Λ, embeddedCoupling β r e * edgeSpin (glueSign Λ σ τ) e) +
      (∑ e ∈ boundaryEdges Λ, embeddedCoupling β r e * edgeSpin (glueSign Λ σ τ) e) :=
    (Finset.sum_filter_add_sum_filter_not (touchingEdges Λ)
      (fun e : Sym2 (Site d) => ∀ v ∈ e, v ∈ Λ) _).symm
  rw [hsplit]
  unfold isingEnergy
  congr 1
  · rw [← image_internalEdgesSub_far, Finset.sum_image (fun _ _ _ _ h =>
      Sym2.map.injective Subtype.val_injective h)]
    refine Finset.sum_congr rfl fun e _ => ?_
    induction e using Sym2.ind with
    | _ a b => simp [JSub, glueSign, a.2, b.2, edgeSpin_mk]
  · rw [boundaryEdges_eq_biUnion_far, Finset.sum_biUnion]
    · rw [← Finset.sum_attach Λ]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_image]
      · unfold bdryField
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y hy => ?_
        have hy_out : y ∉ Λ := (Finset.mem_sdiff.mp hy).2
        simp only [embeddedCoupling, Sym2.lift_mk, edgeSpin_mk, glueSign, x.2, hy_out, ↓reduceDIte]
        ring
      · intro y₁ hy₁ y₂ hy₂ hEq
        have h1 : y₁ ∉ Λ := (Finset.mem_sdiff.mp hy₁).2
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨_, rfl⟩ | ⟨_, hy1⟩
        · rfl
        · exact (h1 (hy1.symm ▸ x.2)).elim
    · intro x₁ hx₁ x₂ hx₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      simp only [Finset.mem_image, Finset.mem_sdiff] at he₁ he₂
      rcases he₁ with ⟨y₁, ⟨_, hy₁_out⟩, rfl⟩
      rcases he₂ with ⟨y₂, ⟨_, hy₂_out⟩, hEq⟩
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨rfl, _⟩ | ⟨hx21, _⟩
      · exact hne rfl
      · exact hy₁_out (hx21 ▸ hx₂)

private lemma isingEnergy_free_eq_sum_internalBonds (β : ℝ) (r : Site d → ℝ)
    (Δ : Finset (Site d)) (σ : Δ → Bool) :
    isingEnergy (internalEdgesSub Δ) (JSub β r Δ) 0 σ =
      ∑ b ∈ internalBondsFar Δ,
        (β * r b.1 * r (b.1 + unitStep b.2)) *
          (isingSpin (glueSign Δ σ (fun _ => false) b.1) *
            isingSpin (glueSign Δ σ (fun _ => false) (b.1 + unitStep b.2))) := by
  have hrhs : (∑ b ∈ internalBondsFar Δ,
      (β * r b.1 * r (b.1 + unitStep b.2)) *
        (isingSpin (glueSign Δ σ (fun _ => false) b.1) *
          isingSpin (glueSign Δ σ (fun _ => false) (b.1 + unitStep b.2)))) =
      ∑ e ∈ internalEdges Δ, embeddedCoupling β r e * edgeSpin (glueSign Δ σ (fun _ => false)) e := by
    rw [← image_bondEdgeFar_internalBondsFar,
      Finset.sum_image (fun _ _ _ _ h => bondEdgeFar_injective h)]
    rfl
  unfold isingEnergy
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  refine Eq.trans ?_ hrhs.symm
  rw [← image_internalEdgesSub_far, Finset.sum_image (fun _ _ _ _ h =>
    Sym2.map.injective Subtype.val_injective h)]
  refine Finset.sum_congr rfl fun e _ => ?_
  induction e using Sym2.ind with
  | _ a b => simp [JSub, glueSign, a.2, b.2, edgeSpin_mk]

private lemma integral_signGibbsKernel_eq_isingExpect_far (β : ℝ) (r : Site d → ℝ)
    (Λ : Finset (Site d)) (τ : SignConfig d) (f : SignConfig d → ℝ) :
    ∫ ω_s, f ω_s ∂(signGibbsKernel β r Λ τ) =
      isingExpect (internalEdgesSub Λ) (JSub β r Λ) (bdryField β r Λ τ)
        (fun σ => f (glueSign Λ σ τ)) := by
  unfold signGibbsKernel
  have hw_eq : ∀ σ : Λ → Bool,
      Real.exp (∑ e ∈ touchingEdges Λ, embeddedCoupling β r e * edgeSpin (glueSign Λ σ τ) e) =
        isingWeight (internalEdgesSub Λ) (JSub β r Λ) (bdryField β r Λ τ) σ := by
    intro σ
    unfold isingWeight
    congr 1
    rw [isingEnergy_eq_sum_touchingBonds, ← image_bondEdgeFar_touchingBonds,
      Finset.sum_image (fun _ _ _ _ h => bondEdgeFar_injective h)]
    rfl
  simp_rw [hw_eq]
  change ∫ ω_s, f ω_s ∂(∑ σ : Λ → Bool,
      ENNReal.ofReal (isingWeight (internalEdgesSub Λ) (JSub β r Λ) (bdryField β r Λ τ) σ /
        isingZ (internalEdgesSub Λ) (JSub β r Λ) (bdryField β r Λ τ)) •
        Measure.dirac (glueSign Λ σ τ)) = _
  have hint : ∀ σ ∈ (Finset.univ : Finset (Λ → Bool)),
      Integrable f
        (ENNReal.ofReal (isingWeight (internalEdgesSub Λ) (JSub β r Λ) (bdryField β r Λ τ) σ /
          isingZ (internalEdgesSub Λ) (JSub β r Λ) (bdryField β r Λ τ)) •
          Measure.dirac (glueSign Λ σ τ)) := fun σ _ =>
    (integrable_dirac (a := glueSign Λ σ τ) (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_finsetSum_measure hint]
  unfold isingExpect
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (div_nonneg (isingWeight_pos _ _ _ _).le
    (isingZ_pos _ _ _).le), integral_dirac, smul_eq_mul]
  ring

/-! ### Finite-Volume Edwards–Sokal Identity and Free Correlation Lower Bound -/

private def ampSignBonds (β : ℝ) (r : Site d → ℝ) (σExt : SignConfig d) (l : BondLabels d) :
    BondConfig d :=
  fun b => decide (σExt b.1 = σExt (b.1 + unitStep b.2) ∧
    l b < 1 - Real.exp (-2 * β * r b.1 * r (b.1 + unitStep b.2)))

private def openGraphOnBonds (S : Finset (LatticeBond d)) (ω_b : BondConfig d) :
    SimpleGraph (Site d) where
  Adj u v :=
    (∃ i : Fin d, (u, i) ∈ S ∧ v = u + unitStep i ∧ ω_b (u, i) = true) ∨
    (∃ i : Fin d, (v, i) ∈ S ∧ u = v + unitStep i ∧ ω_b (v, i) = true)
  symm := ⟨fun _ _ h => by rcases h with h1 | h2; exact Or.inr h1; exact Or.inl h2⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨i, _, hi, _⟩ | ⟨i, _, hi, _⟩ <;>
      { have h0 := congrFun hi i; simp [unitStep] at h0 }⟩

private lemma openGraphOnBonds_le (S : Finset (LatticeBond d)) (ω_b : BondConfig d) :
    openGraphOnBonds S ω_b ≤ openBondGraph ω_b := by
  intro u v h
  rcases h with ⟨i, _, h1, h2⟩ | ⟨i, _, h1, h2⟩
  · exact Or.inl ⟨i, h1, h2⟩
  · exact Or.inr ⟨i, h1, h2⟩

private lemma reachable_out_iff_touchingBonds (Λ : Finset (Site d)) (ω_b : BondConfig d)
    {u : Site d} (hu : u ∈ Λ) :
    (∃ w ∉ Λ, (openBondGraph ω_b).Reachable u w) ↔
      (∃ w ∉ Λ, (openGraphOnBonds (touchingBonds Λ) ω_b).Reachable u w) := by
  constructor
  · rintro ⟨w, hw_out, ⟨p⟩⟩
    have hwalk : ∀ {a c : Site d}, (openBondGraph ω_b).Walk a c → a ∈ Λ → c ∉ Λ →
        ∃ w' ∉ Λ, (openGraphOnBonds (touchingBonds Λ) ω_b).Reachable a w' := by
      intro a c q
      induction q with
      | nil => intro ha hc; exact (hc ha).elim
      | @cons a x c hadj q' ih =>
        intro ha hc
        have hadj_B : (openGraphOnBonds (touchingBonds Λ) ω_b).Adj a x := by
          rcases hadj with ⟨i, rfl, hopen⟩ | ⟨i, ha_eq, hopen⟩
          · exact Or.inl ⟨i, Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨Finset.mem_union_left _ ha, Finset.mem_univ _⟩,
                Or.inl ha⟩, rfl, hopen⟩
          · refine Or.inr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩,
              Or.inr (ha_eq ▸ ha)⟩, ha_eq, hopen⟩
            by_cases hx : x ∈ Λ
            · exact Finset.mem_union_left _ hx
            · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨?_, hx⟩)
              exact Finset.mem_biUnion.mpr ⟨a, ha, mem_nnNeighbors_iff_far.mpr
                ⟨i, Or.inr (by rw [ha_eq]; abel)⟩⟩
        by_cases hx : x ∈ Λ
        · rcases ih hx hc with ⟨w', hw', hr⟩
          exact ⟨w', hw', hadj_B.reachable.trans hr⟩
        · exact ⟨x, hx, hadj_B.reachable⟩
    exact hwalk p hu hw_out
  · rintro ⟨w, hw_out, hr⟩
    exact ⟨w, hw_out, hr.mono (openGraphOnBonds_le (touchingBonds Λ) ω_b)⟩

private def CoexBox (Δ Λ : Finset (Site d)) (σExt : SignConfig d) (ω_b : BondConfig d) : Prop :=
  (∃ u ∈ Δ, σExt u = true ∧ ∃ w ∉ Λ, (openBondGraph ω_b).Reachable u w) ∧
  (∃ u ∈ Δ, σExt u = false ∧ ∃ w ∉ Λ, (openBondGraph ω_b).Reachable u w)

private lemma uniform01_lt_prob {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).real {t : ℝ | t < p} = p ∧
    (volume.restrict (Set.Icc (0 : ℝ) 1)).real {t : ℝ | ¬ t < p} = 1 - p := by
  have hm1 : MeasurableSet {t : ℝ | t < p} := measurableSet_lt measurable_id measurable_const
  have h1 : {t : ℝ | t < p} ∩ Set.Icc (0 : ℝ) 1 = Set.Ico 0 p := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ico]
    exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.le.trans hp1⟩⟩
  have h2 : {t : ℝ | ¬ t < p} ∩ Set.Icc (0 : ℝ) 1 = Set.Icc p 1 := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, not_lt]
    exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h2⟩ => ⟨h1, hp0.trans h1, h2⟩⟩
  constructor
  · simp only [Measure.real, Measure.restrict_apply hm1, h1, Real.volume_Ico, sub_zero,
      ENNReal.toReal_ofReal hp0]
  · have hcompl : {t : ℝ | ¬ t < p} = {t : ℝ | t < p}ᶜ := rfl
    rw [Measure.real, hcompl, Measure.restrict_apply hm1.compl, ← hcompl, h2, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

private lemma iidBondLabels_ampSignBonds_cyl (β : ℝ) (hβ : 0 ≤ β)
    (r : Site d → ℝ) (hr : ∀ z, 0 ≤ r z)
    (B : Finset (LatticeBond d)) (σExt : SignConfig d) (η_B : B → Bool) :
    MeasurableSet {l : BondLabels d | B.restrict (ampSignBonds β r σExt l) = η_B} ∧
    Real.exp (∑ b ∈ B, (β * r b.1 * r (b.1 + unitStep b.2)) *
        (isingSpin (σExt b.1) * isingSpin (σExt (b.1 + unitStep b.2)))) *
      (iidBondLabels d).real {l : BondLabels d | B.restrict (ampSignBonds β r σExt l) = η_B} =
    (∏ b ∈ B, Real.exp (β * r b.1 * r (b.1 + unitStep b.2))) *
      (∏ b : B, if η_B b then (1 - Real.exp (-2 * (β * r b.1.1 * r (b.1.1 + unitStep b.1.2))))
                 else Real.exp (-2 * (β * r b.1.1 * r (b.1.1 + unitStep b.1.2)))) *
      (if (∀ b : B, η_B b = true → σExt b.1.1 = σExt (b.1.1 + unitStep b.1.2)) then 1 else 0) := by
  let J : LatticeBond d → ℝ := fun b => β * r b.1 * r (b.1 + unitStep b.2)
  let p : LatticeBond d → ℝ := fun b => 1 - Real.exp (-2 * J b)
  have hJ_nn : ∀ b, 0 ≤ J b := fun b => mul_nonneg (mul_nonneg hβ (hr _)) (hr _)
  have hp0 : ∀ b, 0 ≤ p b := fun b => by
    dsimp [p]; linarith [Real.exp_le_one_iff.mpr (by linarith [hJ_nn b] : -2 * J b ≤ 0)]
  have hp1 : ∀ b, p b ≤ 1 := fun b => by dsimp [p]; linarith [Real.exp_pos (-2 * J b)]
  let tSet : LatticeBond d → Set ℝ := fun b =>
    if hb : b ∈ B then
      if η_B ⟨b, hb⟩ then
        if σExt b.1 = σExt (b.1 + unitStep b.2) then {t : ℝ | t < p b} else ∅
      else
        if σExt b.1 = σExt (b.1 + unitStep b.2) then {t : ℝ | ¬ t < p b} else Set.univ
    else Set.univ
  have ht_meas : ∀ b ∈ B, MeasurableSet (tSet b) := by
    intro b hb
    have hEq : tSet b =
        (if η_B ⟨b, hb⟩ then
          if σExt b.1 = σExt (b.1 + unitStep b.2) then {t : ℝ | t < p b} else ∅
        else
          if σExt b.1 = σExt (b.1 + unitStep b.2) then {t : ℝ | ¬ t < p b} else Set.univ) :=
      dite_eq_left hb
    rw [hEq]
    have hm : MeasurableSet {t : ℝ | t < p b} := measurableSet_lt measurable_id measurable_const
    cases η_B ⟨b, hb⟩ <;> split_ifs <;>
      first | exact hm | exact hm.compl | exact MeasurableSet.empty | exact MeasurableSet.univ
  have hset_eq : {l : BondLabels d | B.restrict (ampSignBonds β r σExt l) = η_B} =
      Set.pi (B : Set (LatticeBond d)) tSet := by
    ext l
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, funext_iff, Subtype.forall,
      Finset.restrict, ampSignBonds]
    refine forall₂_congr fun b hb => ?_
    have hEq : tSet b =
        (if η_B ⟨b, hb⟩ then
          if σExt b.1 = σExt (b.1 + unitStep b.2) then {t : ℝ | t < p b} else ∅
        else
          if σExt b.1 = σExt (b.1 + unitStep b.2) then {t : ℝ | ¬ t < p b} else Set.univ) :=
      dite_eq_left hb
    rw [hEq]
    dsimp only [p, J]
    have hmul : -2 * (β * r b.1 * r (b.1 + unitStep b.2)) =
        -2 * β * r b.1 * r (b.1 + unitStep b.2) := by ring
    rw [hmul]
    cases η_B ⟨b, hb⟩ <;> by_cases hs : σExt b.1 = σExt (b.1 + unitStep b.2) <;>
      simp [hs]
  have hmeas_cyl : MeasurableSet {l : BondLabels d | B.restrict (ampSignBonds β r σExt l) = η_B} := by
    rw [hset_eq]
    exact MeasurableSet.pi B.countable_toSet ht_meas
  refine ⟨hmeas_cyl, ?_⟩
  rw [hset_eq]
  have hprob : (iidBondLabels d).real (Set.pi (B : Set (LatticeBond d)) tSet) =
      ∏ b ∈ B, (volume.restrict (Set.Icc (0 : ℝ) 1)).real (tSet b) := by
    unfold Measure.real iidBondLabels
    rw [Measure.infinitePi_pi _ ht_meas, ENNReal.toReal_prod]
  rw [hprob, Real.exp_sum, ← Finset.prod_mul_distrib]
  have hedge : ∀ (b : LatticeBond d) (hb : b ∈ B),
      Real.exp (J b * (isingSpin (σExt b.1) * isingSpin (σExt (b.1 + unitStep b.2)))) *
        (volume.restrict (Set.Icc (0 : ℝ) 1)).real (tSet b) =
      Real.exp (J b) *
        (if η_B ⟨b, hb⟩ then p b else Real.exp (-2 * J b)) *
        (if η_B ⟨b, hb⟩ = true → σExt b.1 = σExt (b.1 + unitStep b.2) then 1 else 0) := by
    intro b hb
    have hEq : tSet b =
        (if η_B ⟨b, hb⟩ then
          if σExt b.1 = σExt (b.1 + unitStep b.2) then {t : ℝ | t < p b} else ∅
        else
          if σExt b.1 = σExt (b.1 + unitStep b.2) then {t : ℝ | ¬ t < p b} else Set.univ) :=
      dite_eq_left hb
    rw [hEq]
    have hu := uniform01_lt_prob (hp0 b) (hp1 b)
    have h1mp : 1 - p b = Real.exp (-2 * J b) := by dsimp [p]; ring
    cases hη : η_B ⟨b, hb⟩
    · by_cases hs : σExt b.1 = σExt (b.1 + unitStep b.2)
      · rw [ite_eq_right_iff.mpr (by simp), ite_eq_left_iff.mpr fun h => (h hs).elim, hu.2, h1mp]
        have hsp : isingSpin (σExt b.1) * isingSpin (σExt (b.1 + unitStep b.2)) = 1 := by
          rw [hs, isingSpin_mul_self]
        rw [hsp]; simp
      · rw [ite_eq_right_iff.mpr (by simp), ite_eq_right_iff.mpr fun h => (hs h).elim]
        have huniv : (volume.restrict (Set.Icc (0 : ℝ) 1)).real Set.univ = 1 := by simp
        have hsp : isingSpin (σExt b.1) * isingSpin (σExt (b.1 + unitStep b.2)) = -1 := by
          cases h1 : σExt b.1 <;> cases h2 : σExt (b.1 + unitStep b.2) <;>
            simp_all [isingSpin]
        rw [huniv, hsp]
        simp only [Bool.false_eq_true, IsEmpty.forall_iff, ↓reduceIte, mul_one]
        rw [← Real.exp_add]
        congr 1; ring
    · by_cases hs : σExt b.1 = σExt (b.1 + unitStep b.2)
      · rw [ite_eq_left_iff.mpr (by simp), ite_eq_left_iff.mpr fun h => (h hs).elim, hu.1]
        have hsp : isingSpin (σExt b.1) * isingSpin (σExt (b.1 + unitStep b.2)) = 1 := by
          rw [hs, isingSpin_mul_self]
        rw [hsp]; simp [hs]
      · rw [ite_eq_left_iff.mpr (by simp), ite_eq_right_iff.mpr fun h => (hs h).elim]
        simp [hs]
  have hprod_eq : (∏ b ∈ B,
      Real.exp (J b * (isingSpin (σExt b.1) * isingSpin (σExt (b.1 + unitStep b.2)))) *
        (volume.restrict (Set.Icc (0 : ℝ) 1)).real (tSet b)) =
      ∏ b : B, (Real.exp (J b.1) *
        (if η_B b then p b.1 else Real.exp (-2 * J b.1)) *
        (if η_B b = true → σExt b.1.1 = σExt (b.1.1 + unitStep b.1.2) then 1 else 0)) := by
    rw [← Finset.prod_coe_sort B]
    exact Finset.prod_congr rfl fun b _ => hedge b.1 b.2
  change (∏ b ∈ B, Real.exp (J b * (isingSpin (σExt b.1) * isingSpin (σExt (b.1 + unitStep b.2)))) *
      (volume.restrict (Set.Icc (0 : ℝ) 1)).real (tSet b)) = _
  rw [hprod_eq, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_coe_sort B (fun b => Real.exp (J b))]
  congr 1
  by_cases hall : ∀ b : B, η_B b = true → σExt b.1.1 = σExt (b.1.1 + unitStep b.1.2)
  · rw [ite_eq_left_iff.mpr fun h => (h hall).elim]
    exact Finset.prod_eq_one fun b _ => ite_eq_left_iff.mpr fun h => (h (hall b)).elim
  · rw [ite_eq_right_iff.mpr fun h => (hall h).elim]
    rcases not_forall.mp hall with ⟨b₀, hb₀'⟩
    rcases not_imp.mp hb₀' with ⟨hb₀, hne₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ b₀)
      (ite_eq_right_iff.mpr fun h => (hne₀ (h hb₀)).elim)

end FiniteVolumeEdwardsSokal
end XYHeisenberg
