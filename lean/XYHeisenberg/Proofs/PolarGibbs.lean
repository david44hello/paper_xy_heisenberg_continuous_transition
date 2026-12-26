-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.AngularOrder

/-! Disintegrate a Gibbs kernel at fixed longitudinal signs and lengths.
A conditional planar inequality then integrates to the same inequality
for the spin law. -/

@[expose] public section
noncomputable section
open MeasureTheory Classical Filter Topology
open scoped ENNReal
namespace XYHeisenberg.Axial

variable {d : ℕ} {β : ℝ} {D : Finset (Site d)}

def lengths (r : D → ℝ) (i : D) : ℝ := sqrtComp (clamp01 (r i))

def polar (r : D → ℝ) (b : D → Bool) (θ : D → ℝ) (i : D) : Spin 3 :=
  idSphereSpinFromSpin2 (r i) (b i) (idCircleSpin (θ i))

def qField (s : D → Spin 3) (i : D) : ℝ := Real.sqrt (1 - ((s i : Vec 3) 0)^2)

lemma q_polar (r : D → ℝ) (b : D → Bool) (θ : D → ℝ) :
    qField (polar r b θ) = lengths r := by
  funext i
  change Real.sqrt (1 - (isingSpin (b i) * clamp01 (r i))^2) = _
  rw [mul_pow,isingSpin_sq,one_mul]
  rfl

lemma continuous_q : Continuous (qField (D := D)) := by
  have he : (qField (D := D)) =
      fun s i => Real.sqrt (1 - spinDot (idBasisSpin 0) (s i) ^ 2) := by
    ext s i
    rw [spinDot_idBasisSpin]
    rfl
  rw [he]
  exact continuous_pi fun i => Real.continuous_sqrt.comp (continuous_const.sub
    ((continuous_spinDot.comp (continuous_const.prodMk (continuous_apply i))).pow 2))

lemma lengths_nn (r : D → ℝ) (i : D) : 0 ≤ lengths r i := Real.sqrt_nonneg _
lemma lengths_one (r : D → ℝ) (i : D) : lengths r i ≤ 1 :=
  Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))
lemma clamp_length (r : D → ℝ) (i : D) : clamp01 (lengths r i) = lengths r i :=
  clamp01_eq_of_mem (lengths_nn _ _) (lengths_one _ _)

def field (β : ℝ) (ω : Config d 3) (r : D → ℝ) (i : D) :=
  polarMag (bdryCoordField β D ω 1 i) (bdryCoordField β D ω 2 i) * lengths r i
def offset (β : ℝ) (ω : Config d 3) (D : Finset (Site d)) (i : D) :=
  polarAng (bdryCoordField β D ω 1 i) (bdryCoordField β D ω 2 i)

lemma field_nn (β : ℝ) (ω : Config d 3) (r : D → ℝ) (i : D) : 0 ≤ field β ω r i :=
  mul_nonneg (polarMag_nonneg _ _) (lengths_nn _ _)

lemma field_le (hβ : 0 ≤ β) (ω : Config d 3) (r : D → ℝ) (i : D) :
    field β ω r i ≤ pin β (lengths r) i := by
  rw [pin,clamp_length]
  exact mul_le_mul_of_nonneg_right (polarMag_bdry_le hβ D ω 1 2 (by decide) i) (lengths_nn _ _)

def aligned (d : ℕ) : Config d 3 := fun _ => idBasisSpin 1

lemma aligned_values (hβ : 0 ≤ β) (r : D → ℝ) :
    field β (aligned d) r = pin β (lengths r) ∧ offset β (aligned d) D = 0 := by
  have he (i : D) : bdryCoordField β D (aligned d) 1 i = β * ((nnNeighbors i.1 \ D).card : ℝ) :=
    bdryCoordField_idBasisSpin_self _ _ _ _
  have hz (i : D) : bdryCoordField β D (aligned d) 2 i = 0 :=
    bdryCoordField_idBasisSpin_ne _ _ (by decide) _
  have hm (x : ℝ) (hx : 0 ≤ x) : polarMag x 0 = x := by
    simp [polarMag,Real.sqrt_sq hx]
  constructor
  · funext i
    rw [field,he,hz,hm _ (by positivity),pin,clamp_length]
  · funext i
    rw [offset,he,hz,polarAng,hm _ (by positivity)]
    split
    · rfl
    · simp [div_self (by assumption)]

private lemma polar_meas (D : Finset (Site d)) :
    Measurable (fun p : (D → ℝ) × (D → Bool) × (D → ℝ) =>
      fun x => idSphereSpinFromSpin2 (p.1 x) (p.2.1 x) (idCircleSpin (p.2.2 x))) := by
  apply measurable_pi_iff.mpr
  intro i
  let f := fun p : (D → ℝ) × (D → Bool) × (D → ℝ) => ((p.1 i,p.2.1 i),idCircleSpin (p.2.2 i))
  have hf : Measurable f := by
    exact (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))).prodMk
      (continuous_idCircleSpin.measurable.comp ((measurable_pi_apply i).comp
        (measurable_snd.comp measurable_snd)))
  change Measurable ((fun q : (ℝ × Bool) × Spin 2 => idSphereSpinFromSpin2 q.1.1 q.1.2 q.2) ∘ f)
  have hh : Measurable (fun q : (ℝ × Bool) × Spin 2 => idSphereSpinFromSpin2 q.1.1 q.1.2 q.2) :=
    continuous_idSphereSpinFromSpin2.measurable
  exact hh.comp hf

private lemma energy_split (β : ℝ) (ω : Config d 3) (r : D → ℝ) (b : D → Bool) :
    ∃ c : ℝ, ∀ θ, edgeEnergy β D (glue D (polar r b θ) ω) = c +
      planarEnergy (internalEdgesSub D) (bond β (lengths r)) (field β ω r) (offset β ω D) θ := by
  refine ⟨isingEnergy (internalEdgesSub D)
    (fun e => β * edgeValProd (fun i => clamp01 (r i)) e)
    (fun i => bdryCoordField β D ω 0 i * clamp01 (r i)) b,?_⟩
  intro θ
  have hb : bond β (lengths r) = fun e => β * edgeValProd (lengths r) e := by
    funext e
    simp only [bond,clamp_length]
  rw [hb]
  simpa only [Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero,polar,field,offset,lengths] using!
    edgeEnergy_three_cyl_eq β D ω 0 r b θ

private lemma prod_nonpos {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] (f : X × Y → ℝ)
    (h : ∀ x, (∫ y, f (x,y) ∂ν) ≤ 0) : (∫ z, f z ∂μ.prod ν) ≤ 0 := by
  by_cases hi : Integrable f (μ.prod ν)
  · rw [integral_prod f hi]
    exact integral_nonpos h
  · rw [integral_undef hi]

lemma kernel_nonpos (β : ℝ) (ω : Config d 3) (f : (D → Spin 3) → ℝ) (hf : Continuous f)
    (h : ∀ (r : D → ℝ) (b : D → Bool),
      planarExpect (internalEdgesSub D) (bond β (lengths r)) (field β ω r) (offset β ω D)
        (fun θ => f (polar r b θ)) ≤ 0) :
    (∫ s, f (D.restrict s) ∂zeroFieldGibbsKernel β D ω) ≤ 0 := by
  let E := fun σ => edgeEnergy β D (glue D σ ω)
  let Z := ∫ σ, Real.exp (E σ) ∂refMeasure D 3
  have hZ : 0 < Z := integral_exp_pos
    ((Real.continuous_exp.comp (continuous_edgeEnergy_glue β D ω)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  have hc : Continuous (fun s : Config d 3 => f (D.restrict s)) :=
    hf.comp (continuous_pi fun i => continuous_apply i.1)
  rw [zeroFieldGibbsKernel, integral_map (continuous_glue D ω).measurable.aemeasurable
    hc.aestronglyMeasurable]
  have he (σ : D → Spin 3) : D.restrict (glue D σ ω) = σ := by
    ext i; simp [Finset.restrict,glue,i.2]
  simp_rw [he]
  rw [zeroFieldGibbsInterior,integral_tilted]
  change (∫ σ, Real.exp (E σ) / Z * f σ ∂refMeasure D 3) ≤ 0
  have hw : Continuous (fun σ => Real.exp (E σ) / Z * f σ) :=
    ((Real.continuous_exp.comp (continuous_edgeEnergy_glue β D ω)).div_const Z).mul hf
  rw [refMeasure_three_eq_map_cyl_pi, integral_map (polar_meas D).aemeasurable
    hw.aestronglyMeasurable]
  refine prod_nonpos _ fun r => prod_nonpos _ fun b => ?_
  obtain ⟨c,hc⟩ := energy_split β ω r b
  have h0 := h r b
  unfold planarExpect at h0
  rw [div_le_iff₀ (planarZ_pos_all _ _ _ _),zero_mul] at h0
  let P := planarEnergy (internalEdgesSub D) (bond β (lengths r)) (field β ω r) (offset β ω D)
  change (∫ θ, Real.exp (E (polar r b θ)) / Z * f (polar r b θ) ∂angleProdMeasure D) ≤ 0
  have hs (θ : D → ℝ) : Real.exp (E (polar r b θ)) / Z * f (polar r b θ) =
      (Real.exp c / Z) * (Real.exp (P θ) * f (polar r b θ)) := by
    unfold E P
    rw [hc,Real.exp_add]
    ring
  simp_rw [hs, integral_const_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (div_pos (Real.exp_pos _) hZ).le h0

end XYHeisenberg.Axial
