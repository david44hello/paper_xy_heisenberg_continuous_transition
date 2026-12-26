-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.SampleKernel

/-! Identify a limiting real field from finite-volume marginal identities. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Classical
open scoped ENNReal
namespace XYHeisenberg.Sampling
variable {d n : ℕ}

variable [NeZero n] {β : ℝ} {μ : Measure (Config d n)}

structure State (β : ℝ) (μ : Measure (Config d n)) : Prop where
  hd : 3 ≤ d
  hn : n = 2 ∨ n = 3
  hβ : 0 < β
  hc : ∃ u : Spin n, β ≤ betaC d n u
  gibbs : IsZeroFieldGibbsState β μ
  stat : IsStationary μ

lemma State.axial {ν : Measure (Config d 3)} (H : State β ν) : Axial.Reference β ν :=
  ⟨H.hd,H.hβ,H.hc,H.gibbs,H.stat⟩

def coord (i : Fin n) (s : Spin n) := |spinDot (idBasisSpin i) s|

lemma coord_cont (i : Fin n) : Continuous (coord i) :=
  (continuous_spinDot.comp (continuous_const.prodMk continuous_id)).abs

lemma State.aligned_limit (H : State β μ) (v : Spin n)
    {L : ℕ → Finset (Site d)} (hL : Grows L) (hc : ∀ k, IsLatticeCube (L k))
    (D : Finset (Site d)) (f : (D → Spin n) → ℝ) (hf : Continuous f) :
    Tendsto (fun k => ∫ s, f (D.restrict s) ∂zeroFieldGibbsKernel β (L k) (fun _ => v))
      atTop (𝓝 (∫ s, f (D.restrict s) ∂μ)) := by
  obtain ⟨u,hu⟩ := H.hc
  have hl := (theorem_7_1_caps d n H.hd H.hn u β H.hβ hu μ H.gibbs H.stat).2 0
    le_rfl (by positivity)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨R,hR⟩ := hl D f hf ε hε
  filter_upwards [hL (box R)] with k hk
  rw [Real.dist_eq]
  exact hR _ (hc k) hk (fun _ => v) ⟨v,fun _ _ => by rw [Real.cos_zero,spinDot_self]⟩

variable {X : Type} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]

def FieldLaw (β : ℝ) (ν : Measure X) (D : Finset (Site d)) (v : Spin n) (i : Fin n)
    (F : X → Field d) :=
  ∀ f : (D → ℝ) → ℝ, Continuous f →
    (∫ u, f (D.restrict (F u)) ∂ν) =
    ∫ s, f (D.restrict (ampField (idBasisSpin i) s)) ∂zeroFieldGibbsKernel β D (fun _ => v)

lemma FieldLaw.crop {L : Finset (Site d)} {v : Spin n} {i : Fin n} {F : X → Field d}
    (hw : FieldLaw β ν L v i F) (D : Finset (Site d)) (hDL : D ⊆ L)
    (f : (D → ℝ) → ℝ) (hf : Continuous f) :
    (∫ u, f (D.restrict (F u)) ∂ν) =
      ∫ s, f (D.restrict (ampField (idBasisSpin i) s)) ∂zeroFieldGibbsKernel β L (fun _ => v) :=
  hw (fun p => f fun j => p ⟨j.1,hDL j.2⟩)
    (hf.comp (continuous_pi fun j => continuous_apply (⟨j.1,hDL j.2⟩ : L)))

lemma State.field_tendsto (H : State β μ) (v : Spin n) (i : Fin n)
    {L : ℕ → Finset (Site d)} (hL : Grows L) (hc : ∀ k, IsLatticeCube (L k))
    {F : ℕ → X → Field d} (hw : ∀ k, FieldLaw β ν (L k) v i (F k))
    (D : Finset (Site d)) (f : (D → ℝ) → ℝ) (hf : Continuous f) :
    Tendsto (fun k => ∫ u, f (D.restrict (F k u)) ∂ν) atTop
      (𝓝 (∫ s, f (D.restrict (ampField (idBasisSpin i) s)) ∂μ)) := by
  have ht := H.aligned_limit v hL hc D (fun s => f fun j => coord i (s j))
    (hf.comp (continuous_pi fun j => (coord_cont i).comp (continuous_apply j)))
  refine ht.congr' ?_
  filter_upwards [hL D] with k hk
  exact ((hw k).crop D hk f hf).symm

theorem State.field_map (H : State β μ) (v : Spin n) (i : Fin n)
    {F : ℕ → X → Field d} {G : X → Field d} (hm : ∀ k, Measurable (F k))
    (hg : Measurable G) (ht : ∀ᵐ u ∂ν, Tendsto (fun k => F k u) atTop (𝓝 (G u)))
    (hw : ∀ k, FieldLaw β ν (box k) v i (F k)) :
    ν.map G = μ.map (ampField (idBasisSpin i)) := by
  have : IsProbabilityMeasure μ := H.gibbs.1
  let P := fun D : Finset (Site d) => (ν.map G).map D.restrict
  have hP : IsProjectiveLimit (ν.map G) P := fun _ => rfl
  refine hP.unique fun D => ?_
  have hr : Continuous (D.restrict : Field d → D → ℝ) :=
    continuous_pi fun j => continuous_apply j.1
  have ha := idContinuous_ampField (d := d) (idBasisSpin i)
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  unfold P
  rw [integral_map hr.measurable.aemeasurable f.continuous.aestronglyMeasurable,
    integral_map hr.measurable.aemeasurable f.continuous.aestronglyMeasurable,
    integral_map (f := fun r => f (D.restrict r)) ha.measurable.aemeasurable (f.continuous.comp hr).aestronglyMeasurable,
    integral_map (f := fun r => f (D.restrict r)) hg.aemeasurable (f.continuous.comp hr).aestronglyMeasurable]
  refine tendsto_nhds_unique (H.field_tendsto v i grows_box isLatticeCube_box hw D f f.continuous) ?_
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    (fun k => ((f.continuous.comp hr).measurable.comp (hm k)).aestronglyMeasurable)
    (integrable_const _) (fun k => Eventually.of_forall fun u => f.norm_coe_le_norm _) ?_
  filter_upwards [ht] with u hu
  exact ((f.continuous.comp hr).tendsto (G u)).comp hu

end XYHeisenberg.Sampling
