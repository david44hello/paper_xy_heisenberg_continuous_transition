-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.IdentifySpinFactor
public import XYHeisenberg.Proofs.Caps
import all XYHeisenberg.Proofs.Density
import all XYHeisenberg.Proofs.FKTools
import all XYHeisenberg.Proofs.Sec3AmplitudeOrder

/-! A common lower bound for all enclosing cubes passes to the stationary state.
Use a spatial average over the middle half of each large cube. Every local
Gibbs identity holds eventually, and every subsequential limit is stationary. -/

noncomputable section
open MeasureTheory Filter Topology Classical
open scoped ENNReal BoundedContinuousFunction
namespace XYHeisenberg
namespace MovingBoxes

variable {d n : ℕ} [NeZero n] {β : ℝ}

private def large (β : ℝ) (v : Spin n) (L : ℕ) : Measure (Config d n) :=
  zeroFieldGibbsKernel β (box (2*L)) (fun _ => v)

private instance large_prob (β : ℝ) (v : Spin n) (L : ℕ) :
    IsProbabilityMeasure (large (d := d) β v L) := by unfold large; infer_instance

private def avg (β : ℝ) (v : Spin n) (L : ℕ) : ProbabilityMeasure (Config d n) :=
  FKDensity.average L (large β v L) inferInstance

private lemma room (D : Finset (Site d)) {L : ℕ} (hL : D.sup linfNorm ≤ L)
    {x : Site d} (hx : x ∈ box L) : D ⊆ shiftFinset (-x) (box (2*L)) := by
  intro y hy
  have hy' := CapsProof.subset_box_of_sup_linfNorm_le hL hy
  rw [mem_shiftFinset_iff,sub_neg_eq_add]
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc,Pi.add_apply] at hx hy' ⊢
  intro i
  specialize hx i
  specialize hy' i
  omega

private lemma cube (L : ℕ) (x : Site d) : IsLatticeCube (shiftFinset (-x) (box (2*L))) := by
  have h : shiftFinset (-x) (box (2*L)) = shiftedBox (-x) (2*L) := by
    unfold shiftFinset shiftedBox
    congr 1
    funext z
    exact add_comm z _
  rw [h]
  exact isLatticeCube_shiftedBox _ _

private lemma average_integral (β : ℝ) (v : Spin n) (L : ℕ)
    (g : Config d n → ℝ) (hg : Continuous g) :
    (∫ ω, g ω ∂(avg (d := d) β v L : Measure (Config d n))) =
      ((box (d := d) L).card : ℝ)⁻¹ * ∑ x ∈ box (d := d) L,
        ∫ ω, g ω ∂zeroFieldGibbsKernel β (shiftFinset (-x) (box (2*L))) (fun _ => v) := by
  change (∫ ω, g ω ∂cesaroBox L (large β v L)) = _
  rw [integral_cesaroBox _ _ _ hg]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  have he : shiftFinset x (shiftFinset (-x) (box (2*L))) = box (2*L) := by
    ext y
    rw [mem_shiftFinset_iff,mem_shiftFinset_iff,sub_neg_eq_add,sub_add_cancel]
  have hm := zeroFieldGibbsKernel_shiftSite β x (shiftFinset (-x) (box (2*L))) (fun _ => v)
  rw [he] at hm
  change zeroFieldGibbsKernel β _ (fun _ => v) = (large β v L).map (shiftSite x) at hm
  rw [hm,integral_map (idContinuous_shiftSite x).measurable.aemeasurable hg.aestronglyMeasurable]
  rfl

private lemma cluster (β : ℝ) (v : Spin n) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (ξ : ProbabilityMeasure (Config d n)) (hlim : Tendsto (avg (d := d) β v ∘ φ) atTop (𝓝 ξ)) :
    IsZeroFieldGibbsState β (ξ : Measure (Config d n)) ∧ IsStationary (ξ : Measure (Config d n)) := by
  refine ⟨⟨inferInstance,?_⟩, FKDensity.stationary_limit (fun i => large β v (φ i))
    (fun _ => inferInstance) φ hφ.tendsto_atTop ξ hlim⟩
  intro D
  let ν := (ξ : Measure (Config d n))
  let ρ := ν.bind (zeroFieldGibbsKernel β D)
  have hk : Measurable (zeroFieldGibbsKernel (n := n) β D) :=
    CapsProof.measurable_zeroFieldGibbsKernel β D
  have : IsProbabilityMeasure ρ := by
    constructor
    rw [show ρ = ν.bind _ from rfl,Measure.bind_apply MeasurableSet.univ hk.aemeasurable]
    simp
  have he : ν = ρ := by
    apply measure_eq_of_forall_cylinder_integral_eq
    intro Δ f hf
    let g := fun ω : Config d n => f (Δ.restrict ω)
    let G := fun ω : Config d n => ∫ ω', f (Δ.restrict ω') ∂zeroFieldGibbsKernel β D ω
    have hg : Continuous g := hf.comp (continuous_pi fun i => continuous_apply i.1)
    have hG : Continuous G := continuous_zeroFieldGibbsKernel_integral β D Δ f hf
    have conv (F : Config d n → ℝ) (hc : Continuous F) :
        Tendsto (fun i => ∫ ω, F ω ∂(avg (d := d) β v (φ i) : Measure (Config d n))) atTop
          (𝓝 (∫ ω, F ω ∂ν)) :=
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim
        (BoundedContinuousFunction.mkOfCompact ⟨F,hc⟩)
    unfold ρ
    rw [integral_bind_continuous_cylinder β D Δ ν f hf]
    apply tendsto_nhds_unique (conv g hg)
    refine (conv G hG).congr' ?_
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop (D.sup linfNorm))] with i hi
    rw [average_integral β v _ G hG,average_integral β v _ g hg]
    congr 1
    exact Finset.sum_congr rfl fun x hx =>
      (CapsProof.zeroFieldGibbsKernel_gibbs_eq β (room D hi hx) (fun _ => v) Δ f hf).symm
  intro A hA
  exact (congrArg (fun m : Measure (Config d n) => m A) he).trans
    (Measure.bind_apply hA hk.aemeasurable)

/-- Only uniform lower bounds are needed in the transverse comparison.
The centers can vary before passing to the limit. -/
public theorem transfer (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (u : Spin n)
    (hβ : 0 < β) (hc : β ≤ betaC d n u)
    {μ : Measure (Config d n)} (hg : IsZeroFieldGibbsState β μ) (hs : IsStationary μ)
    (v : Spin n) (Δ : Finset (Site d)) (f : (Δ → Spin n) → ℝ) (hf : Continuous f)
    (c : ℝ) (h : ∀ D : Finset (Site d), Δ ⊆ D → IsLatticeCube D →
      c ≤ ∫ ω, f (Δ.restrict ω) ∂zeroFieldGibbsKernel β D (fun _ => v)) :
    c ≤ ∫ ω, f (Δ.restrict ω) ∂μ := by
  obtain ⟨ξ,φ,hφ,hlim⟩ := CompactSpace.tendsto_subseq (x := avg (d := d) β v)
  obtain ⟨hG,hS⟩ := cluster β v φ hφ ξ hlim
  obtain ⟨μ₀,_,_,_,huniq,_⟩ :=
    (theorem_1_1_continuous_transition d n hd hn u).2.2.2.2 β hβ.le hc
  have he := (huniq _ hG hS).trans (huniq μ hg hs).symm
  let g := fun ω : Config d n => f (Δ.restrict ω)
  have hcont : Continuous g := hf.comp (continuous_pi fun i => continuous_apply i.1)
  have hcvg : Tendsto (fun i => ∫ ω, g ω ∂(avg (d := d) β v (φ i) : Measure (Config d n))) atTop
      (𝓝 (∫ ω, g ω ∂μ)) := by
    rw [← he]
    exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim
      (BoundedContinuousFunction.mkOfCompact ⟨g,hcont⟩)
  refine ge_of_tendsto hcvg ?_
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop (Δ.sup linfNorm))] with i hi
  rw [average_integral β v _ g hcont]
  have hpos : (0:ℝ) < ((box (d := d) (φ i)).card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr ⟨0,by simp [box]⟩ : 0 < (box (d := d) (φ i)).card)
  apply (le_inv_mul_iff₀ hpos).mpr
  rw [← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun x hx => h _ (room Δ hi hx) (cube _ x)

end MovingBoxes
end XYHeisenberg
