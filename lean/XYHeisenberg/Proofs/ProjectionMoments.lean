-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.Latitudes

/-! Projection laws are direction-independent in the presence of two
nonparallel transverse bounds. The one-site second moment is then 1/3. -/

@[expose] public section
noncomputable section
open MeasureTheory Classical Filter Topology
open scoped ENNReal
namespace XYHeisenberg.Axial

variable {d : ℕ} {β : ℝ} {D : Finset (Site d)}

variable {η μ : Measure (Config d 3)}

def projection (u : Spin 3) (s : D → Spin 3) (i : D) := spinDot u (s i)

def mean (η : Measure (Config d 3)) (f : (D → ℝ) → ℝ) (u : Spin 3) :=
  ev η (f ∘ projection u)

lemma projection_cont (u : Spin 3) : Continuous (projection (D := D) u) :=
  continuous_pi fun i => continuous_spinDot.comp (continuous_const.prodMk (continuous_apply i))

lemma continuous_mean [IsProbabilityMeasure η] {f : (D → ℝ) → ℝ} (hf : Continuous f) :
    Continuous (mean η f) := by
  let F := fun p : Spin 3 × Config d 3 => f (projection p.1 (D.restrict p.2))
  have hc : Continuous F := hf.comp (continuous_pi fun i =>
    continuous_spinDot.comp (continuous_fst.prodMk ((continuous_apply i.1).comp continuous_snd)))
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact continuous_of_dominated (F := fun u s => F (u,s))
    (fun u => (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun u => Eventually.of_forall fun s => hC (u,s) (Set.mem_univ _))
    (integrable_const C)
    (Eventually.of_forall fun s => hc.comp (continuous_id.prodMk continuous_const))

lemma mean_rotate (η : Measure (Config d 3)) {f : (D → ℝ) → ℝ} (hf : Continuous f)
    (R : Vec 3 ≃ₗᵢ[ℝ] Vec 3) (u : Spin 3) :
    mean (η.map (rotateConfig R)) f (rotateSpin R u) = mean η f u := by
  have hc : Continuous (fun s : Config d 3 => f (projection (rotateSpin R u) (D.restrict s))) :=
    (hf.comp (projection_cont _)).comp (continuous_pi fun i => continuous_apply i.1)
  unfold mean ev
  simp only [Function.comp_apply]
  rw [integral_map (idContinuous_rotateConfig _).measurable.aemeasurable hc.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  dsimp only
  congr 1
  exact funext fun i => idSpinDot_rotateSpin R _ _

lemma zonal_mean (H : Reference β μ) (hη : IsZeroFieldGibbsState β η)
    {u : Spin 3} (hT : TransverseBound β η u)
    {f : (D → ℝ) → ℝ} (hf : Continuous f) :
    Zonal (mean η f) u := by
  have : IsProbabilityMeasure η := hη.1
  let R := idHouseholderIso u (idBasisSpin 0)
  have hu : rotateSpin R u = idBasisSpin 0 := rotateSpin_idHouseholderIso _ _
  let ν := η.map (rotateConfig R)
  have ht : TransverseBound β ν (idBasisSpin 0) := by
    rw [← hu]
    exact transverseBound_map_rotateConfig β η u hT R
  have hg := idIsZeroFieldGibbsState_map_rotateConfig β η hη R
  intro s t h
  have he : spinDot (idBasisSpin 0) (rotateSpin R s) =
      spinDot (idBasisSpin 0) (rotateSpin R t) := by
    rw [← hu,idSpinDot_rotateSpin,idSpinDot_rotateSpin,h]
  obtain ⟨a,ha⟩ := same_latitude _ _ he
  have hi := mean_rotate ν hf (turn a) (rotateSpin R s)
  rw [rotation_invariant H hg ht a,ha] at hi
  exact (mean_rotate η hf R s).symm.trans (hi.symm.trans (mean_rotate η hf R t))

def Isotropic (η : Measure (Config d 3)) :=
  ∀ (D : Finset (Site d)) (f : (D → ℝ) → ℝ), Continuous f →
    ∀ u v : Spin 3, mean η f u = mean η f v

theorem isotropic_of_pair (H : Reference β μ) (hη : IsZeroFieldGibbsState β η)
    {u v : Spin 3} (huv : |spinDot u v| < 1)
    (hu : TransverseBound β η u) (hv : TransverseBound β η v) : Isotropic η := by
  have : IsProbabilityMeasure η := hη.1
  intro D f hf
  exact zonal_constant huv (continuous_mean hf) (zonal_mean H hη hu hf) (zonal_mean H hη hv hf)

lemma Reference.isotropic (H : Reference β μ) : Isotropic μ := by
  intro D f hf u v
  have he := mean_rotate μ hf (idHouseholderIso u v) u
  rw [H.symm,rotateSpin_idHouseholderIso] at he
  exact he.symm

lemma Isotropic.second_moment [IsProbabilityMeasure η] (h : Isotropic η) (x : Site d) :
    (∫ s, ((s x : Vec 3) 0) ^ 2 ∂η) = 1/3 := by
  let c := fun (i : Fin 3) (s : Config d 3) => ((s x : Vec 3) i)^2
  have hi (i : Fin 3) : Integrable (c i) η := by
    have hc : Continuous (c i) := by
      unfold c
      simp_rw [← spinDot_idBasisSpin i]
      exact (continuous_spinDot.comp (continuous_const.prodMk (continuous_apply x))).pow 2
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let E : Finset (Site d) := {x}
  let j : E := ⟨x,Finset.mem_singleton_self _⟩
  have he (i : Fin 3) : (∫ s, c i s ∂η) = ∫ s, c 0 s ∂η := by
    have e := h E (fun p => (p j)^2) ((continuous_apply j).pow 2) (idBasisSpin i) (idBasisSpin 0)
    simpa only [mean,ev,Function.comp_def,projection,Finset.restrict,spinDot_idBasisSpin,c,j] using! e
  have heq : ∀ s, c 0 s + c 1 s + c 2 s = 1 := fun s => idSpin3_norm_sq (s x)
  have hsum : (∫ s, c 0 s + c 1 s + c 2 s ∂η) = 1 := by simp [heq]
  rw [integral_add (f := fun s => c 0 s + c 1 s) ((hi 0).add (hi 1)) (hi 2),integral_add (hi 0) (hi 1),he 1,he 2] at hsum
  change (∫ s, c 0 s ∂η) = 1/3
  linarith

end XYHeisenberg.Axial
