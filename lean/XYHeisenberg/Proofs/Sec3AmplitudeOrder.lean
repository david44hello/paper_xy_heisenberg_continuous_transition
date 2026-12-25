-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Defs.Model
public import XYHeisenberg.Proofs.SortingEntropy
public import XYHeisenberg.Proofs.StrictInteraction
public import XYHeisenberg.Proofs.ErgodicDecomp
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Tactic

@[expose] public section

/-!
# Section 3 & Section 5 (`n = 3`) Amplitude Ordering (Proposition 3.1 and Heisenberg Joint-Amplitude Equality)

Combines `SortingEntropy` (Lemma 3.2) and `StrictInteraction` (Lemma 3.3) to prove:
1. **Proposition 3.1 (`prop:sorting`)**: for any two translation-ergodic stationary zero-field
   Gibbs states `η₁, η₂` at the same `β > 0` and any unit axes `u₁, u₂ : Spin n`, their
   amplitude fields `|u₁ · S|` and `|u₂ · S|` possess a stationary coupling ordered coordinatewise
   everywhere (with deterministic direction determined by one-site second moments); equal
   second moments imply identical amplitude laws.
2. **Heisenberg Conditional Joint-Amplitude Equality**: for `n = 3`, if two
   translation-ergodic stationary zero-field Gibbs states `η₁, η₂` have identical first
   absolute coordinate laws `|S^1|` and equal one-site second moments `1/3` in coordinate `2`,
   then their joint absolute coordinate laws `(|S^1|, |S^2|, |S^3|)` coincide.
-/

noncomputable section

open MeasureTheory Filter Topology Classical
open scoped ENNReal Pointwise

namespace XYHeisenberg

section AmplitudeOrdering

/-- Amplitude field `x ↦ |u · ω_x|` along a unit vector `u : Spin n`. -/
def ampField {d n : ℕ} (u : Spin n) (ω : Config d n) : Site d → ℝ :=
  fun x => |spinDot u (ω x)|

/-- Translation of an amplitude field by `z : Site d`. -/
def shiftAmp {d : ℕ} (z : Site d) (r : Site d → ℝ) : Site d → ℝ :=
  fun x => r (x + z)

/-- Joint absolute coordinate field `x ↦ (fun a : Fin n => |(ω x).1 a|)`. -/
def absCoordField {d n : ℕ} (ω : Config d n) : Site d → Fin n → ℝ :=
  fun x a => |((ω x : Spin n) : Vec n) a|

/-! ### Standard basis spins, `O(n)` rotations, and Householder reflections -/

private lemma norm_euclideanSingle_one {n : ℕ} (a : Fin n) :
    ‖EuclideanSpace.single a (1 : ℝ)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single a (1 : ℝ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Pi.single_apply]
  nlinarith [norm_nonneg (EuclideanSpace.single a (1 : ℝ))]

private def stdBasisSpin {n : ℕ} (a : Fin n) : Spin n :=
  ⟨EuclideanSpace.single a (1 : ℝ), mem_sphere_zero_iff_norm.mpr (norm_euclideanSingle_one a)⟩

private lemma spinDot_stdBasisSpin {n : ℕ} (a : Fin n) (s : Spin n) :
    spinDot (stdBasisSpin a) s = (s : Vec n) a := by
  have h1 : ∀ r : ℝ, inner ℝ (1 : ℝ) r = r := by
    intro r
    have hr : r = r • (1 : ℝ) := by simp
    conv_lhs => rw [hr]
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    simp
  have h1' : ∀ r : ℝ, inner ℝ r (1 : ℝ) = r := fun r => by rw [real_inner_comm, h1]
  unfold spinDot stdBasisSpin
  rw [PiLp.inner_apply, Finset.sum_eq_single a]
  · simp [Pi.single_apply, h1, h1']
  · intro i _ hia
    simp [Pi.single_apply, hia, hia.symm]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

private def swapCoordIso {n : ℕ} (a b : Fin n) : Vec n ≃ₗᵢ[ℝ] Vec n where
  toFun v := (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i => v (Equiv.swap a b i))
  invFun v := (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i => v (Equiv.swap a b i))
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp
  norm_map' x := by
    change ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (fun i => x (Equiv.swap a b i))‖ = ‖x‖
    have hsq : ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (fun i => x (Equiv.swap a b i))‖ ^ 2 =
        ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simpa [Real.norm_eq_abs, sq_abs] using
        Equiv.sum_comp (Equiv.swap a b) (fun i => (x i) ^ 2)
    nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin n) ℝ).symm (fun i => x (Equiv.swap a b i))),
      norm_nonneg x]

private lemma swapCoordIso_apply {n : ℕ} (a b : Fin n) (v : Vec n) (i : Fin n) :
    (swapCoordIso a b v) i = v (Equiv.swap a b i) := rfl

private def householderFun {n : ℕ} (v x : Vec n) : Vec n :=
  x - (2 * inner ℝ v x / ‖v‖ ^ 2) • v

private lemma householderFun_add {n : ℕ} (v x y : Vec n) :
    householderFun v (x + y) = householderFun v x + householderFun v y := by
  simp only [householderFun, inner_add_right]
  have h : 2 * (inner ℝ v x + inner ℝ v y) / ‖v‖ ^ 2 =
      2 * inner ℝ v x / ‖v‖ ^ 2 + 2 * inner ℝ v y / ‖v‖ ^ 2 := by ring
  rw [h, add_smul]
  abel

private lemma householderFun_smul {n : ℕ} (v x : Vec n) (c : ℝ) :
    householderFun v (c • x) = c • householderFun v x := by
  simp only [householderFun, inner_smul_right, smul_sub, smul_smul]
  congr 2
  ring

private lemma inner_householderFun {n : ℕ} {v : Vec n} (hv : v ≠ 0) (x : Vec n) :
    inner ℝ v (householderFun v x) = -inner ℝ v x := by
  have hvn : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  simp only [householderFun, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp
  ring

private lemma householderFun_invol {n : ℕ} {v : Vec n} (hv : v ≠ 0) (x : Vec n) :
    householderFun v (householderFun v x) = x := by
  have hin := inner_householderFun hv x
  rw [show householderFun v (householderFun v x) =
      householderFun v x - (2 * inner ℝ v (householderFun v x) / ‖v‖ ^ 2) • v from rfl]
  rw [hin]
  unfold householderFun
  have hneg : 2 * -inner ℝ v x / ‖v‖ ^ 2 = -(2 * inner ℝ v x / ‖v‖ ^ 2) := by ring
  rw [hneg, neg_smul, sub_neg_eq_add, sub_add_cancel]

private lemma norm_householderFun {n : ℕ} {v : Vec n} (hv : v ≠ 0) (x : Vec n) :
    ‖householderFun v x‖ = ‖x‖ := by
  have hvn : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have hsq : ‖householderFun v x‖ ^ 2 = ‖x‖ ^ 2 := by
    unfold householderFun
    rw [norm_sub_sq_real, inner_smul_right, real_inner_comm x v, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    field_simp
    ring
  nlinarith [norm_nonneg (householderFun v x), norm_nonneg x]

private lemma householderFun_map_spin {n : ℕ} (u e : Spin n) (hne : u ≠ e) :
    householderFun ((u : Vec n) - (e : Vec n)) (u : Vec n) = (e : Vec n) := by
  have hv : (u : Vec n) - (e : Vec n) ≠ 0 :=
    sub_ne_zero.mpr (fun h => hne (Subtype.ext h))
  have hvn : ‖(u : Vec n) - (e : Vec n)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have hu : ‖(u : Vec n)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have he : ‖(e : Vec n)‖ = 1 := mem_sphere_zero_iff_norm.mp e.2
  have hnorm : ‖(u : Vec n) - (e : Vec n)‖ ^ 2 = 2 - 2 * inner ℝ (u : Vec n) (e : Vec n) := by
    rw [norm_sub_sq_real, hu, he]; ring
  have hin : inner ℝ ((u : Vec n) - (e : Vec n)) (u : Vec n) =
      1 - inner ℝ (u : Vec n) (e : Vec n) := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq, hu, real_inner_comm (e : Vec n) (u : Vec n)]
    ring
  have hcoeff : 2 * inner ℝ ((u : Vec n) - (e : Vec n)) (u : Vec n) /
      ‖(u : Vec n) - (e : Vec n)‖ ^ 2 = 1 := by
    rw [div_eq_one_iff_eq hvn, hnorm, hin]; ring
  simp [householderFun, hcoeff]

private def householderIso {n : ℕ} (u e : Spin n) : Vec n ≃ₗᵢ[ℝ] Vec n :=
  if h : u = e then
    LinearIsometryEquiv.refl ℝ (Vec n)
  else
    let v : Vec n := (u : Vec n) - (e : Vec n)
    have hv : v ≠ 0 := sub_ne_zero.mpr (fun heq => h (Subtype.ext heq))
    { toFun := householderFun v
      invFun := householderFun v
      map_add' := householderFun_add v
      map_smul' := fun c x => householderFun_smul v x c
      left_inv := householderFun_invol hv
      right_inv := householderFun_invol hv
      norm_map' := norm_householderFun hv }

private lemma rotateSpin_householderIso {n : ℕ} (u e : Spin n) :
    rotateSpin (householderIso u e) u = e := by
  by_cases h : u = e
  · subst h
    apply Subtype.ext
    simp [householderIso, rotateSpin]
  · apply Subtype.ext
    simpa [householderIso, h, rotateSpin] using householderFun_map_spin u e h

private lemma spinDot_rotateSpin {n : ℕ} (R : Vec n ≃ₗᵢ[ℝ] Vec n) (s t : Spin n) :
    spinDot (rotateSpin R s) (rotateSpin R t) = spinDot s t :=
  R.inner_map_map s.1 t.1

/-! ### Continuity, measurability, and equivariance of field maps -/

private lemma continuous_ampField {d n : ℕ} (u : Spin n) :
    Continuous (ampField (d := d) u) :=
  continuous_pi fun x =>
    continuous_abs.comp (continuous_spinDot.comp (continuous_const.prodMk (continuous_apply x)))

private lemma continuous_shiftAmp {d : ℕ} (z : Site d) :
    Continuous (shiftAmp (d := d) z) :=
  continuous_pi fun x => continuous_apply (x + z)

private lemma continuous_shiftSite {d n : ℕ} (z : Site d) :
    Continuous (shiftSite (d := d) (n := n) z) :=
  continuous_pi fun x => continuous_apply (x + z)

private lemma continuous_rotateConfig {d n : ℕ} (R : Vec n ≃ₗᵢ[ℝ] Vec n) :
    Continuous (rotateConfig (d := d) R) :=
  continuous_pi fun x => (continuous_rotateSpin R).comp (continuous_apply x)

private lemma continuous_absCoordField {d n : ℕ} :
    Continuous (absCoordField (d := d) (n := n)) := by
  refine continuous_pi fun x => continuous_pi fun a => ?_
  have h : (fun ω : Config d n => absCoordField ω x a) =
      fun ω : Config d n => |spinDot (stdBasisSpin a) (ω x)| := by
    ext ω; simp [absCoordField, spinDot_stdBasisSpin]
  rw [h]
  exact continuous_abs.comp (continuous_spinDot.comp (continuous_const.prodMk (continuous_apply x)))

private lemma ampField_shiftSite {d n : ℕ} (u : Spin n) (z : Site d) (ω : Config d n) :
    ampField u (shiftSite z ω) = shiftAmp z (ampField u ω) := rfl

private lemma ampField_rotateConfig {d n : ℕ} (R : Vec n ≃ₗᵢ[ℝ] Vec n) (u : Spin n)
    (ω : Config d n) :
    ampField (rotateSpin R u) (rotateConfig R ω) = ampField u ω := by
  ext x
  simp [ampField, rotateConfig, spinDot_rotateSpin]

private lemma ampField_mem_Icc {d n : ℕ} (u : Spin n) (ω : Config d n) (x : Site d) :
    0 ≤ ampField u ω x ∧ ampField u ω x ≤ 1 :=
  ⟨abs_nonneg _, abs_spinDot_le_one u (ω x)⟩

private lemma rotateConfig_shiftSite {d n : ℕ} (R : Vec n ≃ₗᵢ[ℝ] Vec n) (z : Site d)
    (ω : Config d n) :
    rotateConfig R (shiftSite z ω) = shiftSite z (rotateConfig R ω) := rfl

private lemma rotateConfig_symm_comp {d n : ℕ} (R : Vec n ≃ₗᵢ[ℝ] Vec n) (ω : Config d n) :
    rotateConfig R.symm (rotateConfig R ω) = ω := by
  ext x : 1
  ext
  simp [rotateConfig, rotateSpin]

private lemma edgeEnergy_rotateConfig {d n : ℕ} (β : ℝ) (Λ : Finset (Site d))
    (R : Vec n ≃ₗᵢ[ℝ] Vec n) (η : Config d n) :
    edgeEnergy β Λ (rotateConfig R η) = edgeEnergy β Λ η := by
  simp only [edgeEnergy]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  induction e using Sym2.ind with
  | _ x y => exact spinDot_rotateSpin R (η x) (η y)

private lemma rotateConfig_glue {d n : ℕ} (Λ : Finset (Site d)) (R : Vec n ≃ₗᵢ[ℝ] Vec n)
    (σ : Λ → Spin n) (ω : Config d n) :
    rotateConfig R (glue Λ σ ω) = glue Λ (fun x => rotateSpin R (σ x)) (rotateConfig R ω) := by
  ext x : 1
  simp only [rotateConfig, glue]
  split_ifs <;> rfl

private lemma isProb_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma refMeasure_map_rotate {d n : ℕ} [NeZero n] (Λ : Finset (Site d))
    (R : Vec n ≃ₗᵢ[ℝ] Vec n) :
    (refMeasure Λ n).map (fun σ (x : Λ) => rotateSpin R (σ x)) = refMeasure Λ n := by
  change (refMeasure Λ n).map (fun σ (x : Λ) => rotateSpin R (σ x)) =
    Measure.pi (fun _ : Λ => uniformSpin n)
  symm
  apply Measure.pi_eq
  intro s hs
  have hmeas : Measurable (fun σ : Λ → Spin n => fun x : Λ => rotateSpin R (σ x)) :=
    measurable_pi_iff.mpr fun x => (measurable_rotateSpin R).comp (measurable_pi_apply x)
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun σ : Λ → Spin n => fun x : Λ => rotateSpin R (σ x)) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun x : Λ => rotateSpin R ⁻¹' s x) := by
    ext σ; simp
  rw [hpre, refMeasure, Measure.pi_pi]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [← Measure.map_apply (measurable_rotateSpin R) (hs x), uniformSpin_map_rotateSpin R]

private lemma continuous_glue_prod {d n : ℕ} (Λ : Finset (Site d)) :
    Continuous (fun p : Config d n × (Λ → Spin n) => glue Λ p.2 p.1) := by
  refine continuous_pi fun x => ?_
  by_cases hx : x ∈ Λ
  · simp only [glue, hx, ↓reduceDIte]
    exact (continuous_apply (⟨x, hx⟩ : Λ)).comp continuous_snd
  · simp only [glue, hx, ↓reduceDIte]
    exact (continuous_apply x).comp continuous_fst

private lemma continuous_edgeEnergy {d n : ℕ} (β : ℝ) (Λ : Finset (Site d)) :
    Continuous (edgeEnergy (d := d) (n := n) β Λ) := by
  unfold edgeEnergy
  refine continuous_const.mul (continuous_finset_sum _ fun e _ => ?_)
  induction e using Sym2.ind with
  | _ x y =>
    change Continuous (fun η : Config d n => spinDot (η x) (η y))
    have hpair : Continuous (fun η : Config d n => (η x, η y)) :=
      (continuous_apply x).prodMk (continuous_apply y)
    exact continuous_spinDot.comp hpair

private lemma measurable_zeroFieldGibbsKernel_apply {d n : ℕ} [NeZero n] (β : ℝ)
    (Λ : Finset (Site d)) {A : Set (Config d n)} (hA : MeasurableSet A) :
    Measurable (fun ω : Config d n => zeroFieldGibbsKernel β Λ ω A) := by
  have hglue := continuous_glue_prod (d := d) (n := n) Λ
  have hE := (continuous_edgeEnergy (d := d) (n := n) β Λ).comp hglue
  have hZ_eq : ∀ ω : Config d n,
      (∫ σ, Real.exp (edgeEnergy β Λ (glue Λ σ ω)) ∂(refMeasure Λ n)) =
        (∫⁻ σ, ENNReal.ofReal (Real.exp (edgeEnergy β Λ (glue Λ σ ω))) ∂(refMeasure Λ n)).toReal := by
    intro ω
    have hint : Integrable (fun σ : Λ → Spin n => Real.exp (edgeEnergy β Λ (glue Λ σ ω)))
        (refMeasure Λ n) :=
      (Real.continuous_exp.comp (continuous_edgeEnergy_glue β Λ ω)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hnn : 0 ≤ᵐ[refMeasure Λ n] fun σ : Λ → Spin n => Real.exp (edgeEnergy β Λ (glue Λ σ ω)) :=
      ae_of_all _ fun _ => (Real.exp_pos _).le
    have hof := ofReal_integral_eq_lintegral_ofReal hint hnn
    rw [← hof, ENNReal.toReal_ofReal (integral_nonneg fun _ => (Real.exp_pos _).le)]
  have hZ_meas : Measurable (fun ω : Config d n =>
      ∫ σ, Real.exp (edgeEnergy β Λ (glue Λ σ ω)) ∂(refMeasure Λ n)) := by
    have hfn : (fun ω : Config d n =>
        ∫ σ, Real.exp (edgeEnergy β Λ (glue Λ σ ω)) ∂(refMeasure Λ n)) =
        fun ω => (∫⁻ σ, ENNReal.ofReal (Real.exp (edgeEnergy β Λ (glue Λ σ ω))) ∂(refMeasure Λ n)).toReal :=
      funext hZ_eq
    rw [hfn]
    exact ENNReal.measurable_toReal.comp
      ((ENNReal.continuous_ofReal.measurable.comp
        (Real.continuous_exp.measurable.comp hE.measurable)).lintegral_prod_right')
  let S : Set (Config d n × (Λ → Spin n)) := (fun p => glue Λ p.2 p.1) ⁻¹' A
  have hS : MeasurableSet S := hglue.measurable hA
  let F : Config d n × (Λ → Spin n) → ℝ≥0∞ :=
    S.indicator (fun p =>
      ENNReal.ofReal (Real.exp (edgeEnergy β Λ (glue Λ p.2 p.1)) /
        ∫ σ, Real.exp (edgeEnergy β Λ (glue Λ σ p.1)) ∂(refMeasure Λ n)))
  have hF_meas : Measurable F :=
    (ENNReal.continuous_ofReal.measurable.comp
      ((Real.continuous_exp.measurable.comp hE.measurable).div
        (hZ_meas.comp measurable_fst))).indicator hS
  have hfun : (fun ω : Config d n => zeroFieldGibbsKernel β Λ ω A) =
      fun ω => ∫⁻ σ, F (ω, σ) ∂(refMeasure Λ n) := by
    funext ω
    rw [zeroFieldGibbsKernel, Measure.map_apply (continuous_glue Λ ω).measurable hA,
      zeroFieldGibbsInterior, tilted_apply' (refMeasure Λ n) _ ((continuous_glue Λ ω).measurable hA),
      ← lintegral_indicator ((continuous_glue Λ ω).measurable hA)]
    congr 1
  rw [hfun]
  exact hF_meas.lintegral_prod_right'

private lemma zeroFieldGibbsKernel_rotateConfig {d n : ℕ} [NeZero n] (β : ℝ)
    (Λ : Finset (Site d)) (R : Vec n ≃ₗᵢ[ℝ] Vec n) (ω : Config d n)
    {A : Set (Config d n)} (hA : MeasurableSet A) :
    zeroFieldGibbsKernel β Λ (rotateConfig R ω) A =
      zeroFieldGibbsKernel β Λ ω (rotateConfig R ⁻¹' A) := by
  let rotΛ : (Λ → Spin n) → (Λ → Spin n) := fun σ x => rotateSpin R (σ x)
  have hrotΛ_m : Measurable rotΛ :=
    measurable_pi_iff.mpr fun x => (measurable_rotateSpin R).comp (measurable_pi_apply x)
  have hE_eq : ∀ σ : Λ → Spin n,
      edgeEnergy β Λ (glue Λ (rotΛ σ) (rotateConfig R ω)) = edgeEnergy β Λ (glue Λ σ ω) := by
    intro σ
    rw [← rotateConfig_glue, edgeEnergy_rotateConfig]
  have hZ_eq :
      ∫ σ, Real.exp (edgeEnergy β Λ (glue Λ σ (rotateConfig R ω))) ∂(refMeasure Λ n) =
        ∫ σ, Real.exp (edgeEnergy β Λ (glue Λ σ ω)) ∂(refMeasure Λ n) := by
    have hcont : Continuous (fun σ : Λ → Spin n =>
        Real.exp (edgeEnergy β Λ (glue Λ σ (rotateConfig R ω)))) :=
      Real.continuous_exp.comp (continuous_edgeEnergy_glue β Λ (rotateConfig R ω))
    have hmap : (refMeasure Λ n).map rotΛ = refMeasure Λ n := refMeasure_map_rotate Λ R
    conv_lhs => rw [← hmap]
    rw [integral_map hrotΛ_m.aemeasurable hcont.aestronglyMeasurable]
    congr 1; funext σ; rw [hE_eq σ]
  set S₁ : Set (Λ → Spin n) := (fun σ => glue Λ σ (rotateConfig R ω)) ⁻¹' A
  set S₀ : Set (Λ → Spin n) := (fun σ => glue Λ σ ω) ⁻¹' (rotateConfig R ⁻¹' A)
  have hS₁ : MeasurableSet S₁ := (continuous_glue Λ (rotateConfig R ω)).measurable hA
  have hS₀ : MeasurableSet S₀ :=
    (continuous_glue Λ ω).measurable ((continuous_rotateConfig R).measurable hA)
  set f₁ : (Λ → Spin n) → ℝ≥0∞ := fun σ =>
    ENNReal.ofReal (Real.exp (edgeEnergy β Λ (glue Λ σ (rotateConfig R ω))) /
      ∫ σ', Real.exp (edgeEnergy β Λ (glue Λ σ' (rotateConfig R ω))) ∂(refMeasure Λ n))
  set f₀ : (Λ → Spin n) → ℝ≥0∞ := fun σ =>
    ENNReal.ofReal (Real.exp (edgeEnergy β Λ (glue Λ σ ω)) /
      ∫ σ', Real.exp (edgeEnergy β Λ (glue Λ σ' ω)) ∂(refMeasure Λ n))
  have hf₁ : Measurable f₁ :=
    ENNReal.continuous_ofReal.measurable.comp
      ((Real.continuous_exp.comp (continuous_edgeEnergy_glue β Λ (rotateConfig R ω))).measurable.div
        measurable_const)
  have hind : ∀ σ : Λ → Spin n, S₁.indicator f₁ (rotΛ σ) = S₀.indicator f₀ σ := by
    intro σ
    have hmem : rotΛ σ ∈ S₁ ↔ σ ∈ S₀ := by
      simp only [S₁, S₀, rotΛ, Set.mem_preimage, ← rotateConfig_glue]
    by_cases h : σ ∈ S₀
    · have h' : rotΛ σ ∈ S₁ := hmem.mpr h
      simp only [Set.indicator, h, h', ↓reduceIte, f₁, f₀, hE_eq, hZ_eq]
    · have h' : rotΛ σ ∉ S₁ := fun hc => h (hmem.mp hc)
      simp only [Set.indicator, h, h', ↓reduceIte]
  calc zeroFieldGibbsKernel β Λ (rotateConfig R ω) A
      = zeroFieldGibbsInterior β Λ (rotateConfig R ω) S₁ :=
        Measure.map_apply (continuous_glue Λ (rotateConfig R ω)).measurable hA
    _ = ∫⁻ σ in S₁, f₁ σ ∂(refMeasure Λ n) :=
        tilted_apply' (refMeasure Λ n) _ hS₁
    _ = ∫⁻ σ, S₁.indicator f₁ σ ∂(refMeasure Λ n) :=
        (lintegral_indicator hS₁ f₁).symm
    _ = ∫⁻ σ, S₁.indicator f₁ σ ∂((refMeasure Λ n).map rotΛ) := by
        rw [refMeasure_map_rotate Λ R]
    _ = ∫⁻ σ, S₁.indicator f₁ (rotΛ σ) ∂(refMeasure Λ n) :=
        lintegral_map (hf₁.indicator hS₁) hrotΛ_m
    _ = ∫⁻ σ, S₀.indicator f₀ σ ∂(refMeasure Λ n) := by
        congr 1; funext σ; exact hind σ
    _ = ∫⁻ σ in S₀, f₀ σ ∂(refMeasure Λ n) :=
        lintegral_indicator hS₀ f₀
    _ = zeroFieldGibbsInterior β Λ ω S₀ :=
        (tilted_apply' (refMeasure Λ n) _ hS₀).symm
    _ = zeroFieldGibbsKernel β Λ ω (rotateConfig R ⁻¹' A) :=
        (Measure.map_apply (continuous_glue Λ ω).measurable
          ((continuous_rotateConfig R).measurable hA)).symm

private lemma isZeroFieldGibbsState_map_rotateConfig {d n : ℕ} [NeZero n] (β : ℝ)
    (μ : Measure (Config d n)) (hG : IsZeroFieldGibbsState β μ) (R : Vec n ≃ₗᵢ[ℝ] Vec n) :
    IsZeroFieldGibbsState β (μ.map (rotateConfig R)) := by
  rcases hG with ⟨hprob, hdlr⟩
  have hRm : Measurable (rotateConfig (d := d) R) := (continuous_rotateConfig R).measurable
  refine ⟨isProb_map hRm, fun Λ A hA => ?_⟩
  rw [Measure.map_apply hRm hA, hdlr Λ (rotateConfig R ⁻¹' A) (hRm hA),
    lintegral_map (measurable_zeroFieldGibbsKernel_apply β Λ hA) hRm]
  congr 1; funext ω
  exact (zeroFieldGibbsKernel_rotateConfig β Λ R ω hA).symm

private lemma isErgodicShift_map_rotateConfig {d n : ℕ} (μ : Measure (Config d n))
    (hE : IsErgodicShift μ) (R : Vec n ≃ₗᵢ[ℝ] Vec n) :
    IsErgodicShift (μ.map (rotateConfig R)) := by
  rcases hE with ⟨hprob, hstat, herg⟩
  have hRm : Measurable (rotateConfig (d := d) R) := (continuous_rotateConfig R).measurable
  refine ⟨isProb_map hRm, ?_, ?_⟩
  · intro z
    rw [Measure.map_map (continuous_shiftSite z).measurable hRm]
    have hcomp : shiftSite z ∘ rotateConfig R = rotateConfig R ∘ shiftSite z := by
      ext ω x : 2; rfl
    rw [hcomp, ← Measure.map_map hRm (continuous_shiftSite z).measurable, hstat z]
  · intro A hA hAinv
    have hpre_meas : MeasurableSet (rotateConfig R ⁻¹' A) := hRm hA
    have hpre_inv : ∀ z : Site d, shiftSite z ⁻¹' (rotateConfig R ⁻¹' A) = rotateConfig R ⁻¹' A := by
      intro z
      ext ω
      simp only [Set.mem_preimage, rotateConfig_shiftSite]
      have hz := Set.ext_iff.mp (hAinv z) (rotateConfig R ω)
      simpa using hz
    rcases herg (rotateConfig R ⁻¹' A) hpre_meas hpre_inv with h0 | h1
    · left; rw [Measure.map_apply hRm hA, h0]
    · right; rw [Measure.map_apply hRm hA.compl]; simpa [Set.preimage_compl] using h1

/-! ### `O(n)`-invariant one-site second moments -/

private lemma integrable_sq_spinDot {d n : ℕ} (μ : Measure (Config d n)) [IsProbabilityMeasure μ]
    (u : Spin n) :
    Integrable (fun ω : Config d n => (spinDot u (ω 0)) ^ 2) μ := by
  have h1 : Continuous (fun ω : Config d n => spinDot u (ω 0)) :=
    continuous_spinDot.comp ((continuous_const (y := u)).prodMk (continuous_apply 0))
  have hcont : Continuous (fun ω : Config d n => (spinDot u (ω 0)) ^ 2) := h1.pow 2
  refine Integrable.of_bound hcont.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => ?_)
  have h1 : |spinDot u (ω 0)| ≤ 1 := abs_spinDot_le_one u (ω 0)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  nlinarith [abs_nonneg (spinDot u (ω 0)), sq_abs (spinDot u (ω 0))]

private lemma secondMoment_eq_inv_dim_of_isOnInvariant {d n : ℕ} (hn : 0 < n)
    (μ : Measure (Config d n)) [IsProbabilityMeasure μ] (hO : IsOnInvariant μ) (a : Fin n) :
    ∫ ω, (spinDot (stdBasisSpin a) (ω 0)) ^ 2 ∂μ = (n : ℝ)⁻¹ := by
  have heq : ∀ b : Fin n,
      ∫ ω, (spinDot (stdBasisSpin b) (ω 0)) ^ 2 ∂μ =
        ∫ ω, (spinDot (stdBasisSpin a) (ω 0)) ^ 2 ∂μ := by
    intro b
    have h1 : Continuous (fun ω : Config d n => spinDot (stdBasisSpin a) (ω 0)) :=
      continuous_spinDot.comp
        ((continuous_const (y := stdBasisSpin a)).prodMk (continuous_apply 0))
    have hcont : Continuous (fun ω : Config d n => (spinDot (stdBasisSpin a) (ω 0)) ^ 2) :=
      h1.pow 2
    have hRm : Measurable (rotateConfig (d := d) (swapCoordIso a b)) :=
      (continuous_rotateConfig _).measurable
    calc ∫ ω, (spinDot (stdBasisSpin b) (ω 0)) ^ 2 ∂μ
        = ∫ ω, (spinDot (stdBasisSpin a) ((rotateConfig (swapCoordIso a b) ω) 0)) ^ 2 ∂μ := by
          congr 1; ext ω
          simp [spinDot_stdBasisSpin, rotateConfig, rotateSpin, swapCoordIso_apply]
      _ = ∫ ω, (spinDot (stdBasisSpin a) (ω 0)) ^ 2 ∂(μ.map (rotateConfig (swapCoordIso a b))) :=
          (integral_map hRm.aemeasurable hcont.aestronglyMeasurable).symm
      _ = ∫ ω, (spinDot (stdBasisSpin a) (ω 0)) ^ 2 ∂μ := by rw [hO (swapCoordIso a b)]
  have hsum : (n : ℝ) * ∫ ω, (spinDot (stdBasisSpin a) (ω 0)) ^ 2 ∂μ = 1 := by
    calc (n : ℝ) * ∫ ω, (spinDot (stdBasisSpin a) (ω 0)) ^ 2 ∂μ
        = ∑ b : Fin n, ∫ ω, (spinDot (stdBasisSpin b) (ω 0)) ^ 2 ∂μ := by
          rw [Finset.sum_congr rfl (fun b _ => heq b), Finset.sum_const, Finset.card_fin,
            nsmul_eq_mul]
      _ = ∫ ω, (∑ b : Fin n, (spinDot (stdBasisSpin b) (ω 0)) ^ 2) ∂μ :=
          (integral_finset_sum Finset.univ fun b _ => integrable_sq_spinDot μ (stdBasisSpin b)).symm
      _ = ∫ _ω, (1 : ℝ) ∂μ := by
          congr 1; ext ω
          have hnorm : ‖((ω 0 : Spin n) : Vec n)‖ = 1 := mem_sphere_zero_iff_norm.mp (ω 0).2
          have hsq := EuclideanSpace.norm_sq_eq ((ω 0 : Spin n) : Vec n)
          rw [hnorm, one_pow] at hsq
          calc ∑ b : Fin n, (spinDot (stdBasisSpin b) (ω 0)) ^ 2
              = ∑ b : Fin n, ‖((ω 0 : Spin n) : Vec n) b‖ ^ 2 := by
                refine Finset.sum_congr rfl fun b _ => ?_
                rw [spinDot_stdBasisSpin, Real.norm_eq_abs, sq_abs]
            _ = 1 := hsq.symm
      _ = 1 := by simp
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  exact eq_inv_of_mul_eq_one_right (by linarith)

/-! ### Box cardinality and boundary-to-volume asymptotics -/

private lemma mem_box_iff {d : ℕ} (L : ℕ) (x : Site d) :
    x ∈ box (d := d) L ↔ ∀ i : Fin d, -(L : ℤ) ≤ x i ∧ x i ≤ (L : ℤ) := by
  simp [box, Fintype.mem_piFinset, Finset.mem_Icc]

private lemma box_card (d L : ℕ) : (box (d := d) L).card = (2 * L + 1) ^ d := by
  simp only [box, Fintype.card_piFinset, Int.card_Icc]
  have h : (L : ℤ) + 1 - -(L : ℤ) = ((2 * L + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [h, Int.toNat_natCast]
  simp

private lemma box_subset_of_le {d L₁ L₂ : ℕ} (h : L₁ ≤ L₂) :
    box (d := d) L₁ ⊆ box (d := d) L₂ := by
  intro x hx
  rw [mem_box_iff] at hx ⊢
  intro i
  have hi := hx i
  omega

private lemma nnNeighbors_card_le {d : ℕ} (x : Site d) :
    (nnNeighbors x).card ≤ 2 * d := by
  unfold nnNeighbors
  calc ((Finset.univ : Finset (Fin d)).biUnion (fun i => {x + unitStep i, x - unitStep i})).card
      ≤ ∑ i : Fin d, ({x + unitStep i, x - unitStep i} : Finset (Site d)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin d, 2 := Finset.sum_le_sum fun _ _ => Finset.card_le_two
    _ = 2 * d := by simp [mul_comm]

private lemma nnNeighbors_subset_box_of_mem_pred {d L : ℕ} (hL : 1 ≤ L)
    {x y : Site d} (hx : x ∈ box (d := d) (L - 1)) (hy : y ∈ nnNeighbors x) :
    y ∈ box (d := d) L := by
  rw [mem_box_iff] at hx ⊢
  simp only [nnNeighbors, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with ⟨i, rfl | rfl⟩ <;> intro j
  · have hj := hx j
    simp only [Pi.add_apply, unitStep]
    split_ifs <;> omega
  · have hj := hx j
    simp only [Pi.sub_apply, unitStep]
    split_ifs <;> omega

private lemma boundaryEdges_box_subset {d L : ℕ} (hL : 1 ≤ L) :
    boundaryEdges (box (d := d) L) ⊆
      (box (d := d) L \ box (d := d) (L - 1)).biUnion
        (fun x => (nnNeighbors x).image (fun y => s(x, y))) := by
  intro e he
  simp only [boundaryEdges, touchingEdges, Finset.mem_filter, Finset.mem_biUnion,
    Finset.mem_image] at he
  rcases he with ⟨⟨x, hxL, y, hy, rfl⟩, hnot⟩
  refine Finset.mem_biUnion.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hxL, ?_⟩,
    Finset.mem_image.mpr ⟨y, hy, rfl⟩⟩
  intro hxpred
  apply hnot
  intro v hv
  rcases Sym2.mem_iff.mp hv with rfl | rfl
  · exact hxL
  · exact nnNeighbors_subset_box_of_mem_pred hL hxpred hy

private lemma boundaryEdges_box_card_le {d L : ℕ} (hL : 1 ≤ L) :
    (boundaryEdges (box (d := d) L)).card ≤
      2 * d * ((box (d := d) L).card - (box (d := d) (L - 1)).card) := by
  have hsub := boundaryEdges_box_subset (d := d) hL
  have hdiff : (box (d := d) L \ box (d := d) (L - 1)).card =
      (box (d := d) L).card - (box (d := d) (L - 1)).card := by
    have hadd := Finset.card_sdiff_add_card_eq_card (box_subset_of_le (d := d) (Nat.sub_le L 1))
    omega
  calc (boundaryEdges (box (d := d) L)).card
      ≤ ((box (d := d) L \ box (d := d) (L - 1)).biUnion
          (fun x => (nnNeighbors x).image (fun y => s(x, y)))).card := Finset.card_le_card hsub
    _ ≤ ∑ x ∈ box (d := d) L \ box (d := d) (L - 1),
          ((nnNeighbors x).image (fun y => s(x, y))).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ box (d := d) L \ box (d := d) (L - 1), (2 * d) :=
        Finset.sum_le_sum fun x _ => le_trans Finset.card_image_le (nnNeighbors_card_le x)
    _ = 2 * d * ((box (d := d) L).card - (box (d := d) (L - 1)).card) := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm, hdiff]

private lemma tendsto_box_shell_ratio (d R : ℕ) :
    Tendsto (fun L : ℕ => (((box (d := d) L).card - (box (d := d) (L - R)).card : ℕ) : ℝ) /
      ((box (d := d) L).card : ℝ)) atTop (nhds 0) := by
  have h2L : Tendsto (fun L : ℕ => 2 * (L : ℝ) + 1) atTop atTop :=
    Filter.tendsto_atTop_mono (fun L : ℕ => by linarith) tendsto_natCast_atTop_atTop
  have hbase : Tendsto (fun L : ℕ => ((2 * (L - R) + 1 : ℕ) : ℝ) / ((2 * L + 1 : ℕ) : ℝ))
      atTop (nhds 1) := by
    have hsub : Tendsto (fun L : ℕ => (1 : ℝ) - (2 * R : ℝ) / (2 * (L : ℝ) + 1))
        atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop h2L)
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop R] with (L : ℕ) hLR
    have hpos : (2 * (L : ℝ) + 1) ≠ 0 := by positivity
    have hnum : ((2 * (L - R) + 1 : ℕ) : ℝ) = 2 * ((L : ℝ) - R) + 1 := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hLR]; push_cast; ring
    have hden : ((2 * L + 1 : ℕ) : ℝ) = 2 * (L : ℝ) + 1 := by push_cast; ring
    rw [hnum, hden]
    field_simp
    ring
  have hpow : Tendsto (fun L : ℕ => (1 : ℝ) -
      (((2 * (L - R) + 1 : ℕ) : ℝ) / ((2 * L + 1 : ℕ) : ℝ)) ^ d)
      atTop (nhds (1 - 1 ^ d)) :=
    tendsto_const_nhds.sub (hbase.pow d)
  rw [one_pow, sub_self] at hpow
  refine hpow.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop R] with (L : ℕ) hLR
  have hle : (box (d := d) (L - R)).card ≤ (box (d := d) L).card :=
    Finset.card_le_card (box_subset_of_le (Nat.sub_le L R))
  rw [Nat.cast_sub hle, box_card, box_card]
  push_cast
  have hpos : (2 * (L : ℝ) + 1) ^ d ≠ 0 := by positivity
  rw [div_pow, sub_div, div_self hpos]

private lemma tendsto_boundaryEdges_box_ratio (d : ℕ) :
    Tendsto (fun L : ℕ => ((boundaryEdges (box (d := d) L)).card : ℝ) /
      ((box (d := d) L).card : ℝ)) atTop (nhds 0) := by
  have hupper : Tendsto (fun L : ℕ => (2 * (d : ℝ)) *
      ((((box (d := d) L).card - (box (d := d) (L - 1)).card : ℕ) : ℝ) /
        ((box (d := d) L).card : ℝ))) atTop (nhds 0) := by
    simpa using (tendsto_box_shell_ratio d 1).const_mul (2 * (d : ℝ))
  refine squeeze_zero' (Filter.Eventually.of_forall fun L => by positivity) ?_ hupper
  filter_upwards [Filter.eventually_ge_atTop 1] with (L : ℕ) hL
  have hle : ((boundaryEdges (box (d := d) L)).card : ℝ) ≤
      (2 * (d : ℝ)) * (((box (d := d) L).card - (box (d := d) (L - 1)).card : ℕ) : ℝ) := by
    exact_mod_cast boundaryEdges_box_card_le (d := d) hL
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hle (Nat.cast_nonneg _)

/-! ### Ergodic uniqueness for stationary absolutely continuous measures -/

private lemma stationary_eq_of_ac_ergodic
    {d : ℕ} {X : Type*} [MeasurableSpace X]
    (T : Site d → X → X)
    (hT_meas : ∀ z : Site d, Measurable (T z))
    (hT_zero : ∀ x : X, T 0 x = x)
    (hT_add : ∀ z w : Site d, ∀ x : X, T z (T w x) = T (w + z) x)
    (ν ν' : Measure X) [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (hν_stat : ∀ z : Site d, ν.map (T z) = ν)
    (hν_erg : ∀ A : Set X, MeasurableSet A → (∀ z : Site d, T z ⁻¹' A = A) → ν A = 0 ∨ ν Aᶜ = 0)
    (hν'_stat : ∀ z : Site d, ν'.map (T z) = ν')
    (h_ac : ν' ≪ ν) :
    ν' = ν := by
  let f : X → ℝ≥0∞ := ν'.rnDeriv ν
  have hf : Measurable f := Measure.measurable_rnDeriv ν' ν
  have hwd : ν.withDensity f = ν' := Measure.withDensity_rnDeriv_eq ν' ν h_ac
  have hint1 : ∫⁻ x, f x ∂ν = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply f MeasurableSet.univ, hwd, measure_univ]
  have hset_eq : ∀ (z : Site d) (B : Set X), MeasurableSet B →
      ∫⁻ x in B, f (T z x) ∂ν = ∫⁻ x in B, f x ∂ν := by
    intro z B hB
    have hB' : MeasurableSet (T (-z) ⁻¹' B) := hT_meas (-z) hB
    have hind : ∀ x : X, B.indicator (fun y => f (T z y)) x =
        (T (-z) ⁻¹' B).indicator f (T z x) := by
      intro x
      by_cases hx : x ∈ B
      · have hx' : T z x ∈ T (-z) ⁻¹' B := by
          simp only [Set.mem_preimage, hT_add, add_neg_cancel, hT_zero, hx]
        simp [Set.indicator, hx, hx']
      · have hx' : T z x ∉ T (-z) ⁻¹' B := by
          simp only [Set.mem_preimage, hT_add, add_neg_cancel, hT_zero, hx, not_false_eq_true]
        simp [Set.indicator, hx, hx']
    calc ∫⁻ x in B, f (T z x) ∂ν
        = ∫⁻ x, B.indicator (fun y => f (T z y)) x ∂ν := (lintegral_indicator hB _).symm
      _ = ∫⁻ x, (T (-z) ⁻¹' B).indicator f (T z x) ∂ν := by
          congr 1; ext x; exact hind x
      _ = ∫⁻ y, (T (-z) ⁻¹' B).indicator f y ∂(ν.map (T z)) :=
          (lintegral_map (hf.indicator hB') (hT_meas z)).symm
      _ = ∫⁻ y, (T (-z) ⁻¹' B).indicator f y ∂ν := by rw [hν_stat z]
      _ = ∫⁻ y in T (-z) ⁻¹' B, f y ∂ν := lintegral_indicator hB' f
      _ = ν' (T (-z) ⁻¹' B) := by rw [← withDensity_apply f hB', hwd]
      _ = (ν'.map (T (-z))) B := (Measure.map_apply (hT_meas (-z)) hB).symm
      _ = ν' B := by rw [hν'_stat (-z)]
      _ = ∫⁻ x in B, f x ∂ν := by rw [← hwd, withDensity_apply f hB]
  have hae_inv : ∀ z : Site d, ∀ᵐ x ∂ν, f (T z x) = f x := by
    intro z
    have hfz : Measurable (fun x => f (T z x)) := hf.comp (hT_meas z)
    have hlt1 : ν {x | f (T z x) < f x} = 0 := by
      set B := {x | f (T z x) < f x}
      have hB : MeasurableSet B := measurableSet_lt hfz hf
      have hfin : ∫⁻ x in B, f (T z x) ∂ν ≠ ∞ := by
        rw [hset_eq z B hB]
        exact ne_top_of_le_ne_top (by rw [hint1]; exact ENNReal.one_ne_top)
          (setLIntegral_le_lintegral B f)
      have hsub0 : ∫⁻ x in B, (f x - f (T z x)) ∂ν = 0 := by
        rw [lintegral_sub hfz hfin (ae_restrict_of_forall_mem hB fun x hx => le_of_lt hx),
          hset_eq z B hB, tsub_self]
      have hae0 : ∀ᵐ x ∂(ν.restrict B), f x - f (T z x) = 0 :=
        (lintegral_eq_zero_iff (hf.sub hfz)).mp hsub0
      have hae_imp : ∀ᵐ x ∂ν, x ∈ B → f x - f (T z x) = 0 :=
        (ae_restrict_iff' hB).mp hae0
      have hzero : ∀ᵐ x ∂ν, x ∉ B := by
        filter_upwards [hae_imp] with x hx hmem
        have hle : f x ≤ f (T z x) := tsub_eq_zero_iff_le.mp (hx hmem)
        exact not_lt_of_ge hle hmem
      simpa using ae_iff.mp hzero
    have hlt2 : ν {x | f x < f (T z x)} = 0 := by
      set B := {x | f x < f (T z x)}
      have hB : MeasurableSet B := measurableSet_lt hf hfz
      have hfin : ∫⁻ x in B, f x ∂ν ≠ ∞ :=
        ne_top_of_le_ne_top (by rw [hint1]; exact ENNReal.one_ne_top)
          (setLIntegral_le_lintegral B f)
      have hsub0 : ∫⁻ x in B, (f (T z x) - f x) ∂ν = 0 := by
        rw [lintegral_sub hf hfin (ae_restrict_of_forall_mem hB fun x hx => le_of_lt hx),
          hset_eq z B hB, tsub_self]
      have hae0 : ∀ᵐ x ∂(ν.restrict B), f (T z x) - f x = 0 :=
        (lintegral_eq_zero_iff (hfz.sub hf)).mp hsub0
      have hae_imp : ∀ᵐ x ∂ν, x ∈ B → f (T z x) - f x = 0 :=
        (ae_restrict_iff' hB).mp hae0
      have hzero : ∀ᵐ x ∂ν, x ∉ B := by
        filter_upwards [hae_imp] with x hx hmem
        have hle : f (T z x) ≤ f x := tsub_eq_zero_iff_le.mp (hx hmem)
        exact not_lt_of_ge hle hmem
      simpa using ae_iff.mp hzero
    have h1 : ∀ᵐ x ∂ν, ¬ f (T z x) < f x := ae_iff.mpr (by simpa using hlt1)
    have h2 : ∀ᵐ x ∂ν, ¬ f x < f (T z x) := ae_iff.mpr (by simpa using hlt2)
    filter_upwards [h1, h2] with x hx1 hx2
    exact le_antisymm (not_lt.mp hx2) (not_lt.mp hx1)
  set A : Set X := {x | (1 : ℝ≥0∞) < f x}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hf
  set A' : Set X := ⋃ z : Site d, T z ⁻¹' A
  have hA' : MeasurableSet A' := MeasurableSet.iUnion fun z => hT_meas z hA
  have hA'_inv : ∀ w : Site d, T w ⁻¹' A' = A' := by
    intro w
    ext x
    simp only [A', Set.mem_preimage, Set.mem_iUnion]
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨w + z, by simpa [hT_add] using hz⟩
    · rintro ⟨z, hz⟩
      refine ⟨z - w, ?_⟩
      have hw : w + (z - w) = z := by abel
      simpa [hT_add, hw] using hz
  have hdiff_zero : ν (A' \ A) = 0 := by
    have hsub : A' \ A ⊆ ⋃ z : Site d, {x | f (T z x) ≠ f x} := by
      intro x hx
      rcases Set.mem_iUnion.mp hx.1 with ⟨z, hz⟩
      refine Set.mem_iUnion.mpr ⟨z, ?_⟩
      intro heq
      apply hx.2
      change (1 : ℝ≥0∞) < f x
      rw [← heq]
      exact hz
    refine measure_mono_null hsub (measure_iUnion_null fun z => ?_)
    exact ae_iff.mp (hae_inv z)
  have hA_sub : A ⊆ A' := fun x hx => Set.mem_iUnion.mpr ⟨0, by simpa [hT_zero] using hx⟩
  have hA_zero : ν A = 0 := by
    rcases hν_erg A' hA' hA'_inv with h0 | h1
    · exact measure_mono_null hA_sub h0
    · exfalso
      have hAc : ν Aᶜ = 0 := by
        have hsub : Aᶜ ⊆ A'ᶜ ∪ (A' \ A) := by
          intro x hx
          by_cases hx' : x ∈ A'
          · exact Or.inr ⟨hx', hx⟩
          · exact Or.inl hx'
        exact measure_mono_null hsub (measure_union_null h1 hdiff_zero)
      have hA1 : ν A = 1 := by
        have := measure_add_measure_compl hA (μ := ν)
        rw [hAc, add_zero, measure_univ] at this
        exact this
      have hcover : A ⊆ ⋃ k : ℕ, {x | 1 + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ f x} := by
        intro x hx
        change (1 : ℝ≥0∞) < f x at hx
        by_cases htop : f x = ∞
        · exact Set.mem_iUnion.mpr ⟨0, by simp [htop]⟩
        · have hpos : (0 : ℝ) < (f x - 1).toReal := by
            have hne : f x - 1 ≠ 0 := by
              intro h0
              exact not_le_of_gt hx (tsub_eq_zero_iff_le.mp h0)
            have hntop : f x - 1 ≠ ∞ := ne_top_of_le_ne_top htop tsub_le_self
            exact ENNReal.toReal_pos hne hntop
          rcases exists_nat_one_div_lt hpos with ⟨k, hk⟩
          refine Set.mem_iUnion.mpr ⟨k, ?_⟩
          have hε : ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ f x - 1 := by
            have hk' : ENNReal.ofReal (1 / ((k : ℝ) + 1)) ≤ f x - 1 := by
              rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top htop tsub_le_self)]
              exact ENNReal.ofReal_le_ofReal hk.le
            have hcast : ENNReal.ofReal (1 / ((k : ℝ) + 1)) = ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
              rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
              congr 1
              rw [ENNReal.ofReal_add (Nat.cast_nonneg k) zero_le_one, ENNReal.ofReal_natCast,
                ENNReal.ofReal_one]
              push_cast
              rfl
            rwa [hcast] at hk'
          have := add_le_add_left hε 1
          rw [tsub_add_cancel_of_le hx.le, add_comm] at this
          exact this
      have hex : ∃ k : ℕ, ν {x | 1 + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ f x} ≠ 0 := by
        by_contra hall
        push_neg at hall
        have := measure_mono_null hcover (measure_iUnion_null hall)
        rw [hA1] at this
        exact one_ne_zero this
      rcases hex with ⟨k, hk⟩
      set ε : ℝ≥0∞ := ((k + 1 : ℕ) : ℝ≥0∞)⁻¹
      set B : Set X := {x | 1 + ε ≤ f x}
      have hB : MeasurableSet B := measurableSet_le measurable_const hf
      have hle_ae : ∀ᵐ x ∂ν, 1 + B.indicator (fun _ => ε) x ≤ f x := by
        have hmemA : ∀ᵐ x ∂ν, x ∈ A := ae_iff.mpr hAc
        filter_upwards [hmemA] with x hx
        by_cases hxB : x ∈ B
        · simp only [Set.indicator, hxB, ↓reduceIte]
          exact hxB
        · simp only [Set.indicator, hxB, ↓reduceIte, add_zero]
          exact le_of_lt hx
      have hlint : 1 + ε * ν B ≤ 1 := by
        calc 1 + ε * ν B
            = (∫⁻ _x, (1 : ℝ≥0∞) ∂ν) + ∫⁻ x, B.indicator (fun _ => ε) x ∂ν := by
              rw [lintegral_const, measure_univ, mul_one, lintegral_indicator hB,
                setLIntegral_const]
          _ = ∫⁻ x, (1 + B.indicator (fun _ => ε) x) ∂ν :=
              (lintegral_add_left measurable_const _).symm
          _ ≤ ∫⁻ x, f x ∂ν := lintegral_mono_ae hle_ae
          _ = 1 := hint1
      have hε0 : ε ≠ 0 := by
        simp [ε, ENNReal.inv_eq_zero]
      have hprod0 : ε * ν B ≠ 0 := mul_ne_zero hε0 hk
      exact not_lt_of_ge hlint (ENNReal.lt_add_right ENNReal.one_ne_top hprod0)
  have hfle1 : ∀ᵐ x ∂ν, f x ≤ 1 := by
    have : ∀ᵐ x ∂ν, ¬ (1 : ℝ≥0∞) < f x := ae_iff.mpr (by simpa [A] using hA_zero)
    filter_upwards [this] with x hx
    exact not_lt.mp hx
  have hsub_one : ∫⁻ x, (1 - f x) ∂ν = 0 := by
    rw [lintegral_sub hf (by rw [hint1]; exact ENNReal.one_ne_top) hfle1,
      lintegral_const, measure_univ, mul_one, hint1, tsub_self]
  have h1lef : ∀ᵐ x ∂ν, (1 : ℝ≥0∞) ≤ f x := by
    filter_upwards [(lintegral_eq_zero_iff (measurable_const.sub hf)).mp hsub_one] with x hx
    exact tsub_eq_zero_iff_le.mp hx
  have hfeq1 : f =ᵐ[ν] 1 := by
    filter_upwards [hfle1, h1lef] with x h1 h2
    exact le_antisymm h1 h2
  rw [← hwd, withDensity_congr_ae hfeq1, withDensity_one]

private lemma isErgodic_map_of_isErgodicShift'
    {d n : ℕ} {X : Type*} [MeasurableSpace X]
    (η : Measure (Config d n)) (hE : IsErgodicShift η)
    (F : Config d n → X) (hF : Measurable F)
    (T : Site d → X → X) (hTm : ∀ z : Site d, Measurable (T z))
    (hcomm : ∀ z ω, F (shiftSite z ω) = T z (F ω)) :
    (∀ z : Site d, (η.map F).map (T z) = η.map F) ∧
    (∀ A : Set X, MeasurableSet A → (∀ z : Site d, T z ⁻¹' A = A) →
      (η.map F) A = 0 ∨ (η.map F) Aᶜ = 0) := by
  rcases hE with ⟨_, hstat, herg⟩
  refine ⟨?_, ?_⟩
  · intro z
    rw [Measure.map_map (hTm z) hF]
    have hcomp : T z ∘ F = F ∘ shiftSite z := by ext ω; exact (hcomm z ω).symm
    rw [hcomp, ← Measure.map_map hF (continuous_shiftSite z).measurable, hstat z]
  · intro A hA hAinv
    have hpre : MeasurableSet (F ⁻¹' A) := hF hA
    have hpre_inv : ∀ z : Site d, shiftSite z ⁻¹' (F ⁻¹' A) = F ⁻¹' A := by
      intro z
      ext ω
      simp only [Set.mem_preimage, hcomm]
      have hz := Set.ext_iff.mp (hAinv z) (F ω)
      simpa using hz
    rcases herg (F ⁻¹' A) hpre hpre_inv with h0 | h1
    · left; rw [Measure.map_apply hF hA, h0]
    · right; rw [Measure.map_apply hF hA.compl]; simpa [Set.preimage_compl] using h1

/-! ### Global ordering from stationary no-crossing -/

private lemma ae_ordered_of_no_crossing
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (π : Measure Ω)
    (T : Site d → Ω → Ω) (hT_meas : ∀ z : Site d, Measurable (T z))
    (hstat : ∀ z : Site d, π.map (T z) = π)
    (f₁ f₂ : Ω → Site d → ℝ)
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hshift₁ : ∀ z ω, f₁ (T z ω) = shiftAmp z (f₁ ω))
    (hshift₂ : ∀ z ω, f₂ (T z ω) = shiftAmp z (f₂ ω))
    (hnc : ∀ z : Site d, z ≠ 0 →
      ∀ᵐ ω ∂π, max (f₁ ω 0 - f₂ ω 0) 0 * max (f₂ ω z - f₁ ω z) 0 = 0) :
    ∀ᵐ ω ∂π, (∀ x : Site d, f₁ ω x ≤ f₂ ω x) ∨ (∀ x : Site d, f₂ ω x ≤ f₁ ω x) := by
  have hpair : ∀ x y : Site d, ∀ᵐ ω ∂π, f₁ ω x ≤ f₂ ω x ∨ f₂ ω y ≤ f₁ ω y := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      exact Filter.Eventually.of_forall fun ω => le_total (f₁ ω x) (f₂ ω x)
    · set z : Site d := y - x
      have hz : z ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
      set A0 : Set Ω := {ω | max (f₁ ω 0 - f₂ ω 0) 0 * max (f₂ ω z - f₁ ω z) 0 = 0}
      have hA0 : MeasurableSet A0 := by
        have hm1 : Measurable (fun ω => f₁ ω 0) := (measurable_pi_apply 0).comp hf₁
        have hm2 : Measurable (fun ω => f₂ ω 0) := (measurable_pi_apply 0).comp hf₂
        have hm3 : Measurable (fun ω => f₁ ω z) := (measurable_pi_apply z).comp hf₁
        have hm4 : Measurable (fun ω => f₂ ω z) := (measurable_pi_apply z).comp hf₂
        exact measurableSet_eq_fun
          (((hm1.sub hm2).max measurable_const).mul ((hm4.sub hm3).max measurable_const))
          measurable_const
      have hA0c : π A0ᶜ = 0 := ae_iff.mp (hnc z hz)
      have hpre : π (T x ⁻¹' A0ᶜ) = 0 := by
        rw [← Measure.map_apply (hT_meas x) hA0.compl, hstat x, hA0c]
      have hae_shift : ∀ᵐ ω ∂π, T x ω ∈ A0 := ae_iff.mpr hpre
      filter_upwards [hae_shift] with ω hω
      have h10 : f₁ (T x ω) 0 = f₁ ω x := by simp [hshift₁, shiftAmp]
      have h20 : f₂ (T x ω) 0 = f₂ ω x := by simp [hshift₂, shiftAmp]
      have h1z : f₁ (T x ω) z = f₁ ω y := by
        simp [hshift₁, shiftAmp, z, sub_add_cancel]
      have h2z : f₂ (T x ω) z = f₂ ω y := by
        simp [hshift₂, shiftAmp, z, sub_add_cancel]
      change max (f₁ (T x ω) 0 - f₂ (T x ω) 0) 0 * max (f₂ (T x ω) z - f₁ (T x ω) z) 0 = 0 at hω
      rw [h10, h20, h1z, h2z] at hω
      rcases mul_eq_zero.mp hω with hL | hR
      · left
        have : f₁ ω x - f₂ ω x ≤ 0 := max_eq_right_iff.mp hL
        linarith
      · right
        have : f₂ ω y - f₁ ω y ≤ 0 := max_eq_right_iff.mp hR
        linarith
  have hall : ∀ᵐ ω ∂π, ∀ x y : Site d, f₁ ω x ≤ f₂ ω x ∨ f₂ ω y ≤ f₁ ω y :=
    ae_all_iff.mpr fun x => ae_all_iff.mpr fun y => hpair x y
  filter_upwards [hall] with ω hω
  by_cases h : ∀ x : Site d, f₁ ω x ≤ f₂ ω x
  · exact Or.inl h
  · push_neg at h
    rcases h with ⟨x, hx⟩
    exact Or.inr fun y => (hω x y).resolve_left (not_le.mpr hx)

/-! ### Finite-volume free-boundary energy decomposition and bounds -/

private def freeEdgeEnergy {d n : ℕ} (β : ℝ) (Λ : Finset (Site d)) (σ : Λ → Spin n) : ℝ :=
  β * ∑ e ∈ internalEdges Λ, Sym2.lift ⟨freeEdgeDot Λ σ, freeEdgeDot_symm Λ σ⟩ e

private def bdryEdgeEnergy {d n : ℕ} (β : ℝ) (Λ : Finset (Site d))
    (σ : Λ → Spin n) (ω : Config d n) : ℝ :=
  β * ∑ e ∈ boundaryEdges Λ,
    Sym2.lift ⟨fun x y => spinDot (glue Λ σ ω x) (glue Λ σ ω y),
      fun _ _ => spinDot_symm _ _⟩ e

private lemma edgeEnergy_glue_eq_free_add_bdry {d n : ℕ} (β : ℝ) (Λ : Finset (Site d))
    (σ : Λ → Spin n) (ω : Config d n) :
    edgeEnergy β Λ (glue Λ σ ω) = freeEdgeEnergy β Λ σ + bdryEdgeEnergy β Λ σ ω := by
  unfold edgeEnergy freeEdgeEnergy bdryEdgeEnergy
  rw [← mul_add]
  congr 1
  unfold internalEdges boundaryEdges
  rw [← Finset.sum_filter_add_sum_filter_not (touchingEdges Λ) (fun e => ∀ v ∈ e, v ∈ Λ)]
  refine congrArg (· + _) (Finset.sum_congr rfl fun e he => ?_)
  have hall : ∀ v ∈ e, v ∈ Λ := (Finset.mem_filter.mp he).2
  induction e using Sym2.ind with
  | _ x y =>
    have hx : x ∈ Λ := hall x (Sym2.mem_iff.mpr (Or.inl rfl))
    have hy : y ∈ Λ := hall y (Sym2.mem_iff.mpr (Or.inr rfl))
    simp [freeEdgeDot, glue, hx, hy]

private lemma abs_bdryEdgeEnergy_le {d n : ℕ} {β : ℝ} (hβ : 0 ≤ β) (Λ : Finset (Site d))
    (σ : Λ → Spin n) (ω : Config d n) :
    |bdryEdgeEnergy β Λ σ ω| ≤ β * ((boundaryEdges Λ).card : ℝ) := by
  unfold bdryEdgeEnergy
  rw [abs_mul, abs_of_nonneg hβ]
  refine mul_le_mul_of_nonneg_left ?_ hβ
  calc |∑ e ∈ boundaryEdges Λ,
          Sym2.lift ⟨fun x y => spinDot (glue Λ σ ω x) (glue Λ σ ω y),
            fun _ _ => spinDot_symm _ _⟩ e|
      ≤ ∑ e ∈ boundaryEdges Λ,
          |Sym2.lift ⟨fun x y => spinDot (glue Λ σ ω x) (glue Λ σ ω y),
            fun _ _ => spinDot_symm _ _⟩ e| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _e ∈ boundaryEdges Λ, (1 : ℝ) := by
        refine Finset.sum_le_sum fun e _ => ?_
        induction e using Sym2.ind with
        | _ x y => exact abs_spinDot_le_one _ _
    _ = ((boundaryEdges Λ).card : ℝ) := by simp

private lemma continuous_freeEdgeEnergy {d n : ℕ} (β : ℝ) (Λ : Finset (Site d)) :
    Continuous (freeEdgeEnergy (d := d) (n := n) β Λ) := by
  unfold freeEdgeEnergy
  refine continuous_const.mul (continuous_finset_sum _ fun e _ => ?_)
  induction e using Sym2.ind with
  | _ x y =>
    dsimp [freeEdgeDot]
    split_ifs with hx hy
    · have hpair : Continuous (fun σ : Λ → Spin n => (σ ⟨x, hx⟩, σ ⟨y, hy⟩)) :=
        (continuous_apply (⟨x, hx⟩ : Λ)).prodMk (continuous_apply (⟨y, hy⟩ : Λ))
      exact continuous_spinDot.comp hpair
    · exact continuous_const
    · exact continuous_const

private def freeSpinLaw {d n : ℕ} (β : ℝ) (Λ : Finset (Site d)) : Measure (Λ → Spin n) :=
  (refMeasure Λ n).tilted (freeEdgeEnergy β Λ)

private lemma freeSpinLaw_isProbabilityMeasure {d n : ℕ} [NeZero n] (β : ℝ)
    (Λ : Finset (Site d)) :
    IsProbabilityMeasure (freeSpinLaw (d := d) (n := n) β Λ) := by
  unfold freeSpinLaw
  have hint : Integrable (fun σ : Λ → Spin n => Real.exp (freeEdgeEnergy β Λ σ))
      (refMeasure Λ n) :=
    (Real.continuous_exp.comp (continuous_freeEdgeEnergy β Λ)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact isProbabilityMeasure_tilted hint

private def restrictΛ {d n : ℕ} (Λ : Finset (Site d)) (ω : Config d n) : Λ → Spin n :=
  fun x => ω x.1

private lemma continuous_restrictΛ {d n : ℕ} (Λ : Finset (Site d)) :
    Continuous (restrictΛ (d := d) (n := n) Λ) :=
  continuous_pi fun x => continuous_apply x.1

private lemma restrictΛ_glue {d n : ℕ} (Λ : Finset (Site d)) (σ : Λ → Spin n) (ω : Config d n) :
    restrictΛ Λ (glue Λ σ ω) = σ := by
  ext x : 1
  simp [restrictΛ, glue, x.2]

private lemma abs_freeEdgeEnergy_le {d n : ℕ} (β : ℝ) (Λ : Finset (Site d)) (σ : Λ → Spin n) :
    |freeEdgeEnergy β Λ σ| ≤ |β| * ((internalEdges Λ).card : ℝ) := by
  unfold freeEdgeEnergy
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg β)
  calc |∑ e ∈ internalEdges Λ, Sym2.lift ⟨freeEdgeDot Λ σ, freeEdgeDot_symm Λ σ⟩ e|
      ≤ ∑ e ∈ internalEdges Λ, |Sym2.lift ⟨freeEdgeDot Λ σ, freeEdgeDot_symm Λ σ⟩ e| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _e ∈ internalEdges Λ, (1 : ℝ) := by
        refine Finset.sum_le_sum fun e _ => ?_
        induction e using Sym2.ind with
        | _ x y =>
          dsimp [freeEdgeDot]
          split_ifs
          · exact abs_spinDot_le_one _ _
          · simp
          · simp
    _ = ((internalEdges Λ).card : ℝ) := by simp

private lemma freePartitionΛ_pos {d n : ℕ} [NeZero n] (β : ℝ) (Λ : Finset (Site d)) :
    0 < ∫ σ : Λ → Spin n, Real.exp (freeEdgeEnergy β Λ σ) ∂(refMeasure Λ n) := by
  have hint : Integrable (fun σ : Λ → Spin n => Real.exp (freeEdgeEnergy β Λ σ))
      (refMeasure Λ n) :=
    (Real.continuous_exp.comp (continuous_freeEdgeEnergy β Λ)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  set C : ℝ := |β| * ((internalEdges Λ).card : ℝ)
  have hC : ∀ σ : Λ → Spin n, -C ≤ freeEdgeEnergy β Λ σ := by
    intro σ
    have habs : |freeEdgeEnergy β Λ σ| ≤ C := by
      unfold freeEdgeEnergy
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg β)
      calc |∑ e ∈ internalEdges Λ, Sym2.lift ⟨freeEdgeDot Λ σ, freeEdgeDot_symm Λ σ⟩ e|
          ≤ ∑ e ∈ internalEdges Λ, |Sym2.lift ⟨freeEdgeDot Λ σ, freeEdgeDot_symm Λ σ⟩ e| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _e ∈ internalEdges Λ, (1 : ℝ) := by
            refine Finset.sum_le_sum fun e _ => ?_
            induction e using Sym2.ind with
            | _ x y =>
              dsimp [freeEdgeDot]
              split_ifs
              · exact abs_spinDot_le_one _ _
              · simp
              · simp
        _ = ((internalEdges Λ).card : ℝ) := by simp
    linarith [(abs_le.mp habs).1]
  have hle : Real.exp (-C) ≤ ∫ σ : Λ → Spin n, Real.exp (freeEdgeEnergy β Λ σ) ∂(refMeasure Λ n) := by
    calc Real.exp (-C)
        = ∫ _σ : Λ → Spin n, Real.exp (-C) ∂(refMeasure Λ n) := by simp
      _ ≤ ∫ σ : Λ → Spin n, Real.exp (freeEdgeEnergy β Λ σ) ∂(refMeasure Λ n) :=
          integral_mono (integrable_const _) hint fun σ => Real.exp_le_exp.mpr (hC σ)
  exact lt_of_lt_of_le (Real.exp_pos (-C)) hle

private def freePartitionΛ {d : ℕ} (n : ℕ) (β : ℝ) (Λ : Finset (Site d)) : ℝ :=
  ∫ σ : Λ → Spin n, Real.exp (freeEdgeEnergy β Λ σ) ∂(refMeasure Λ n)

private def bdryPartitionΛ {d n : ℕ} (β : ℝ) (Λ : Finset (Site d)) (ω : Config d n) : ℝ :=
  ∫ σ : Λ → Spin n, Real.exp (edgeEnergy β Λ (glue Λ σ ω)) ∂(refMeasure Λ n)

private def gibbsBdryRatio {d n : ℕ} (β : ℝ) (Λ : Finset (Site d))
    (ω : Config d n) (σ : Λ → Spin n) : ℝ :=
  (freePartitionΛ n β Λ / bdryPartitionΛ β Λ ω) * Real.exp (bdryEdgeEnergy β Λ σ ω)

private lemma bdryPartitionΛ_bounds {d n : ℕ} [NeZero n] {β : ℝ} (hβ : 0 ≤ β)
    (Λ : Finset (Site d)) (ω : Config d n) :
    Real.exp (-(β * ((boundaryEdges Λ).card : ℝ))) * freePartitionΛ n β Λ ≤
      bdryPartitionΛ β Λ ω ∧
    bdryPartitionΛ β Λ ω ≤
      Real.exp (β * ((boundaryEdges Λ).card : ℝ)) * freePartitionΛ n β Λ := by
  set M : ℝ := β * ((boundaryEdges Λ).card : ℝ)
  have hint_f : Integrable (fun σ : Λ → Spin n => Real.exp (freeEdgeEnergy β Λ σ))
      (refMeasure Λ n) :=
    (Real.continuous_exp.comp (continuous_freeEdgeEnergy β Λ)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_e : Integrable (fun σ : Λ → Spin n => Real.exp (edgeEnergy β Λ (glue Λ σ ω)))
      (refMeasure Λ n) :=
    (Real.continuous_exp.comp (continuous_edgeEnergy_glue β Λ ω)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  constructor
  · calc Real.exp (-M) * freePartitionΛ n β Λ
        = ∫ σ, Real.exp (-M) * Real.exp (freeEdgeEnergy β Λ σ) ∂(refMeasure Λ n) :=
          (integral_const_mul _ _).symm
      _ ≤ bdryPartitionΛ β Λ ω := by
          refine integral_mono (hint_f.const_mul _) hint_e fun σ => ?_
          rw [edgeEnergy_glue_eq_free_add_bdry, Real.exp_add,
            mul_comm (Real.exp (freeEdgeEnergy β Λ σ))]
          exact mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (abs_le.mp (abs_bdryEdgeEnergy_le hβ Λ σ ω)).1)
            (Real.exp_pos _).le
  · calc bdryPartitionΛ β Λ ω
        ≤ ∫ σ, Real.exp M * Real.exp (freeEdgeEnergy β Λ σ) ∂(refMeasure Λ n) := by
          refine integral_mono hint_e (hint_f.const_mul _) fun σ => ?_
          rw [edgeEnergy_glue_eq_free_add_bdry, Real.exp_add,
            mul_comm (Real.exp (freeEdgeEnergy β Λ σ))]
          exact mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (abs_le.mp (abs_bdryEdgeEnergy_le hβ Λ σ ω)).2)
            (Real.exp_pos _).le
      _ = Real.exp M * freePartitionΛ n β Λ := integral_const_mul _ _

private lemma measurable_bdryPartitionΛ {d n : ℕ} [NeZero n] (β : ℝ) (Λ : Finset (Site d)) :
    Measurable (bdryPartitionΛ (d := d) (n := n) β Λ) := by
  have hZ_eq : ∀ ω : Config d n,
      bdryPartitionΛ β Λ ω =
        (∫⁻ σ, ENNReal.ofReal (Real.exp (edgeEnergy β Λ (glue Λ σ ω))) ∂(refMeasure Λ n)).toReal := by
    intro ω
    have hint : Integrable (fun σ : Λ → Spin n => Real.exp (edgeEnergy β Λ (glue Λ σ ω)))
        (refMeasure Λ n) :=
      (Real.continuous_exp.comp (continuous_edgeEnergy_glue β Λ ω)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hnn : 0 ≤ᵐ[refMeasure Λ n] fun σ : Λ → Spin n => Real.exp (edgeEnergy β Λ (glue Λ σ ω)) :=
      ae_of_all _ fun _ => (Real.exp_pos _).le
    have hof := ofReal_integral_eq_lintegral_ofReal hint hnn
    rw [bdryPartitionΛ, ← hof, ENNReal.toReal_ofReal (integral_nonneg fun _ => (Real.exp_pos _).le)]
  have hfn : bdryPartitionΛ (d := d) (n := n) β Λ = fun ω =>
      (∫⁻ σ, ENNReal.ofReal (Real.exp (edgeEnergy β Λ (glue Λ σ ω))) ∂(refMeasure Λ n)).toReal :=
    funext hZ_eq
  rw [hfn]
  exact ENNReal.measurable_toReal.comp
    ((ENNReal.continuous_ofReal.measurable.comp
      (Real.continuous_exp.measurable.comp
        ((continuous_edgeEnergy β Λ).comp (continuous_glue_prod Λ)).measurable)).lintegral_prod_right')

private lemma continuous_bdryEdgeEnergy_prod {d n : ℕ} (β : ℝ) (Λ : Finset (Site d)) :
    Continuous (fun p : Config d n × (Λ → Spin n) => bdryEdgeEnergy β Λ p.2 p.1) := by
  have heq : (fun p : Config d n × (Λ → Spin n) => bdryEdgeEnergy β Λ p.2 p.1) =
      fun p => edgeEnergy β Λ (glue Λ p.2 p.1) - freeEdgeEnergy β Λ p.2 := by
    funext p
    linarith [edgeEnergy_glue_eq_free_add_bdry β Λ p.2 p.1]
  rw [heq]
  exact ((continuous_edgeEnergy β Λ).comp (continuous_glue_prod Λ)).sub
    ((continuous_freeEdgeEnergy β Λ).comp continuous_snd)

private lemma measurable_gibbsBdryRatio_prod {d n : ℕ} [NeZero n] (β : ℝ) (Λ : Finset (Site d)) :
    Measurable (fun p : Config d n × (Λ → Spin n) => gibbsBdryRatio β Λ p.1 p.2) := by
  unfold gibbsBdryRatio
  have h1 : Measurable (fun p : Config d n × (Λ → Spin n) =>
      freePartitionΛ n β Λ / bdryPartitionΛ β Λ p.1) :=
    measurable_const.div ((measurable_bdryPartitionΛ β Λ).comp measurable_fst)
  have h2 : Measurable (fun p : Config d n × (Λ → Spin n) =>
      Real.exp (bdryEdgeEnergy β Λ p.2 p.1)) :=
    Real.continuous_exp.measurable.comp (continuous_bdryEdgeEnergy_prod β Λ).measurable
  exact h1.mul h2

private lemma measurable_gibbsBdryRatio_left {d n : ℕ} [NeZero n] (β : ℝ) (Λ : Finset (Site d))
    (σ : Λ → Spin n) :
    Measurable (fun ω : Config d n => gibbsBdryRatio β Λ ω σ) := by
  unfold gibbsBdryRatio
  have h1 : Measurable (fun ω : Config d n => freePartitionΛ n β Λ / bdryPartitionΛ β Λ ω) :=
    measurable_const.div (measurable_bdryPartitionΛ β Λ)
  have hpair : Continuous (fun ω : Config d n => (ω, σ)) := continuous_id.prodMk continuous_const
  have h2 : Measurable (fun ω : Config d n => Real.exp (bdryEdgeEnergy β Λ σ ω)) :=
    Real.continuous_exp.measurable.comp ((continuous_bdryEdgeEnergy_prod β Λ).comp hpair).measurable
  exact h1.mul h2

private lemma gibbsBdryRatio_bounds {d n : ℕ} [NeZero n] {β : ℝ} (hβ : 0 ≤ β)
    (Λ : Finset (Site d)) (ω : Config d n) (σ : Λ → Spin n) :
    Real.exp (-2 * (β * ((boundaryEdges Λ).card : ℝ))) ≤ gibbsBdryRatio β Λ ω σ ∧
    gibbsBdryRatio β Λ ω σ ≤ Real.exp (2 * (β * ((boundaryEdges Λ).card : ℝ))) := by
  set M : ℝ := β * ((boundaryEdges Λ).card : ℝ)
  have hZf_pos : 0 < freePartitionΛ n β Λ := freePartitionΛ_pos β Λ
  have ⟨hlo, hhi⟩ := bdryPartitionΛ_bounds (n := n) hβ Λ ω
  have hZω_pos : 0 < bdryPartitionΛ (n := n) β Λ ω :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) hZf_pos) hlo
  have hratio_lo : Real.exp (-M) ≤ freePartitionΛ n β Λ / bdryPartitionΛ (n := n) β Λ ω := by
    rw [le_div_iff₀ hZω_pos]
    calc Real.exp (-M) * bdryPartitionΛ β Λ ω
        ≤ Real.exp (-M) * (Real.exp M * freePartitionΛ n β Λ) :=
          mul_le_mul_of_nonneg_left hhi (Real.exp_pos _).le
      _ = (Real.exp (-M) * Real.exp M) * freePartitionΛ n β Λ := by ring
      _ = freePartitionΛ n β Λ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hratio_hi : freePartitionΛ n β Λ / bdryPartitionΛ (n := n) β Λ ω ≤ Real.exp M := by
    rw [div_le_iff₀ hZω_pos]
    calc freePartitionΛ n β Λ
        = (Real.exp M * Real.exp (-M)) * freePartitionΛ n β Λ := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ = Real.exp M * (Real.exp (-M) * freePartitionΛ n β Λ) := by ring
      _ ≤ Real.exp M * bdryPartitionΛ β Λ ω := mul_le_mul_of_nonneg_left hlo (Real.exp_pos _).le
  have hb := abs_le.mp (abs_bdryEdgeEnergy_le hβ Λ σ ω)
  have hexp_lo : Real.exp (-M) ≤ Real.exp (bdryEdgeEnergy β Λ σ ω) := Real.exp_le_exp.mpr hb.1
  have hexp_hi : Real.exp (bdryEdgeEnergy β Λ σ ω) ≤ Real.exp M := Real.exp_le_exp.mpr hb.2
  rw [gibbsBdryRatio]
  constructor
  · calc Real.exp (-2 * M) = Real.exp (-M) * Real.exp (-M) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ (freePartitionΛ n β Λ / bdryPartitionΛ β Λ ω) * Real.exp (bdryEdgeEnergy β Λ σ ω) :=
          mul_le_mul hratio_lo hexp_lo (Real.exp_pos _).le (le_trans (Real.exp_pos _).le hratio_lo)
  · calc (freePartitionΛ n β Λ / bdryPartitionΛ β Λ ω) * Real.exp (bdryEdgeEnergy β Λ σ ω)
        ≤ Real.exp M * Real.exp M :=
          mul_le_mul hratio_hi hexp_hi (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (2 * M) := by rw [← Real.exp_add]; congr 1; ring

private lemma gibbsBdryRatio_mul_eq {d n : ℕ} [NeZero n] {β : ℝ} (hβ : 0 ≤ β)
    (Λ : Finset (Site d)) (ω : Config d n) (σ : Λ → Spin n) :
    gibbsBdryRatio β Λ ω σ * (Real.exp (freeEdgeEnergy β Λ σ) / freePartitionΛ n β Λ) =
      Real.exp (edgeEnergy β Λ (glue Λ σ ω)) / bdryPartitionΛ β Λ ω := by
  have hZf_pos : 0 < freePartitionΛ n β Λ := freePartitionΛ_pos β Λ
  have hZω_pos : 0 < bdryPartitionΛ (n := n) β Λ ω :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) hZf_pos) (bdryPartitionΛ_bounds (n := n) hβ Λ ω).1
  have hZf0 : freePartitionΛ n β Λ ≠ 0 := ne_of_gt hZf_pos
  have hZω0 : bdryPartitionΛ (n := n) β Λ ω ≠ 0 := ne_of_gt hZω_pos
  simp only [gibbsBdryRatio, edgeEnergy_glue_eq_free_add_bdry, Real.exp_add]
  field_simp

private lemma gibbs_restrictΛ_eq_withDensity {d n : ℕ} [NeZero n] {β : ℝ} (hβ : 0 ≤ β)
    (Λ : Finset (Site d)) (η : Measure (Config d n)) (hG : IsZeroFieldGibbsState β η) :
    let M : ℝ := β * ((boundaryEdges Λ).card : ℝ)
    let Zf : ℝ := ∫ σ : Λ → Spin n, Real.exp (freeEdgeEnergy β Λ σ) ∂(refMeasure Λ n)
    ∃ h : (Λ → Spin n) → ℝ,
      Measurable h ∧
      (∀ σ, Real.exp (-2 * M) ≤ h σ ∧ h σ ≤ Real.exp (2 * M)) ∧
      η.map (restrictΛ Λ) =
        (refMeasure Λ n).withDensity (fun σ =>
          ENNReal.ofReal (h σ * (Real.exp (freeEdgeEnergy β Λ σ) / Zf))) := by
  haveI : IsProbabilityMeasure η := hG.1
  set M : ℝ := β * ((boundaryEdges Λ).card : ℝ)
  let h_enn : (Λ → Spin n) → ℝ≥0∞ := fun σ => ∫⁻ ω, ENNReal.ofReal (gibbsBdryRatio β Λ ω σ) ∂η
  have hh_enn_meas : Measurable h_enn :=
    ((ENNReal.continuous_ofReal.measurable.comp
      (measurable_gibbsBdryRatio_prod β Λ)).comp measurable_swap).lintegral_prod_right'
  let h : (Λ → Spin n) → ℝ := fun σ => (h_enn σ).toReal
  have hh_meas : Measurable h := ENNReal.measurable_toReal.comp hh_enn_meas
  have hh_enn_bounds : ∀ σ,
      ENNReal.ofReal (Real.exp (-2 * M)) ≤ h_enn σ ∧ h_enn σ ≤ ENNReal.ofReal (Real.exp (2 * M)) := by
    intro σ
    constructor
    · calc ENNReal.ofReal (Real.exp (-2 * M))
          = ∫⁻ _ω, ENNReal.ofReal (Real.exp (-2 * M)) ∂η := by
            rw [lintegral_const, measure_univ, mul_one]
        _ ≤ h_enn σ := lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (gibbsBdryRatio_bounds hβ Λ ω σ).1
    · calc h_enn σ
          ≤ ∫⁻ _ω, ENNReal.ofReal (Real.exp (2 * M)) ∂η :=
            lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (gibbsBdryRatio_bounds hβ Λ ω σ).2
        _ = ENNReal.ofReal (Real.exp (2 * M)) := by
            rw [lintegral_const, measure_univ, mul_one]
  have hh_ofReal : ∀ σ, ENNReal.ofReal (h σ) = h_enn σ := fun σ =>
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hh_enn_bounds σ).2)
  have hh_bounds : ∀ σ, Real.exp (-2 * M) ≤ h σ ∧ h σ ≤ Real.exp (2 * M) := by
    intro σ
    constructor
    · rw [← ENNReal.toReal_ofReal (Real.exp_pos (-2 * M)).le]
      exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hh_enn_bounds σ).2)
        (hh_enn_bounds σ).1
    · rw [← ENNReal.toReal_ofReal (Real.exp_pos (2 * M)).le]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hh_enn_bounds σ).2
  let w : (Λ → Spin n) → ℝ := fun σ => Real.exp (freeEdgeEnergy β Λ σ) / freePartitionΛ n β Λ
  have hw_meas : Measurable w :=
    (Real.continuous_exp.comp (continuous_freeEdgeEnergy β Λ)).measurable.div measurable_const
  refine ⟨h, hh_meas, hh_bounds, ?_⟩
  ext B hB
  rw [Measure.map_apply (continuous_restrictΛ Λ).measurable hB,
    hG.2 Λ (restrictΛ Λ ⁻¹' B) ((continuous_restrictΛ Λ).measurable hB),
    withDensity_apply _ hB]
  let K : Config d n × (Λ → Spin n) → ℝ≥0∞ :=
    (Set.univ ×ˢ B).indicator (fun p =>
      ENNReal.ofReal (gibbsBdryRatio β Λ p.1 p.2) * ENNReal.ofReal (w p.2))
  have hK_meas : Measurable K :=
    ((ENNReal.continuous_ofReal.measurable.comp (measurable_gibbsBdryRatio_prod β Λ)).mul
      ((ENNReal.continuous_ofReal.measurable.comp hw_meas).comp measurable_snd)).indicator
      (MeasurableSet.univ.prod hB)
  have hstep1 : ∀ ω : Config d n,
      zeroFieldGibbsKernel β Λ ω (restrictΛ Λ ⁻¹' B) = ∫⁻ σ, K (ω, σ) ∂(refMeasure Λ n) := by
    intro ω
    have hpre : (fun σ : Λ → Spin n => glue Λ σ ω) ⁻¹' (restrictΛ Λ ⁻¹' B) = B := by
      ext σ; simp [restrictΛ_glue]
    rw [zeroFieldGibbsKernel,
      Measure.map_apply (continuous_glue Λ ω).measurable ((continuous_restrictΛ Λ).measurable hB),
      hpre, zeroFieldGibbsInterior, tilted_apply' (refMeasure Λ n) _ hB, ← lintegral_indicator hB]
    congr 1; funext σ
    by_cases hσ : σ ∈ B
    · simp only [K, Set.indicator, Set.mem_prod, Set.mem_univ, true_and, hσ, ↓reduceIte]
      rw [← ENNReal.ofReal_mul (le_trans (Real.exp_pos _).le (gibbsBdryRatio_bounds hβ Λ ω σ).1)]
      exact congrArg ENNReal.ofReal (gibbsBdryRatio_mul_eq hβ Λ ω σ).symm
    · simp [K, Set.indicator, hσ]
  have hstep2 : ∀ σ : Λ → Spin n,
      ∫⁻ ω, K (ω, σ) ∂η = B.indicator (fun σ => ENNReal.ofReal (h σ * w σ)) σ := by
    intro σ
    by_cases hσ : σ ∈ B
    · simp only [K, Set.indicator, Set.mem_prod, Set.mem_univ, true_and, hσ, ↓reduceIte]
      have hgσ_meas : Measurable (fun ω : Config d n => ENNReal.ofReal (gibbsBdryRatio β Λ ω σ)) :=
        ENNReal.continuous_ofReal.measurable.comp (measurable_gibbsBdryRatio_left β Λ σ)
      rw [lintegral_mul_const (ENNReal.ofReal (w σ)) hgσ_meas]
      change h_enn σ * ENNReal.ofReal (w σ) = ENNReal.ofReal (h σ * w σ)
      rw [← hh_ofReal σ, ENNReal.ofReal_mul (le_trans (Real.exp_pos _).le (hh_bounds σ).1)]
    · simp [K, Set.indicator, hσ]
  calc ∫⁻ ω, zeroFieldGibbsKernel β Λ ω (restrictΛ Λ ⁻¹' B) ∂η
      = ∫⁻ ω, ∫⁻ σ, K (ω, σ) ∂(refMeasure Λ n) ∂η := by
        congr 1; funext ω; exact hstep1 ω
    _ = ∫⁻ σ, ∫⁻ ω, K (ω, σ) ∂η ∂(refMeasure Λ n) :=
        lintegral_lintegral_swap hK_meas.aemeasurable
    _ = ∫⁻ σ, B.indicator (fun σ => ENNReal.ofReal (h σ * w σ)) σ ∂(refMeasure Λ n) := by
        congr 1; funext σ; exact hstep2 σ
    _ = ∫⁻ σ in B, ENNReal.ofReal (h σ * w σ) ∂(refMeasure Λ n) :=
        lintegral_indicator hB _

/-! ### Circle (`S¹`) uniform spin representation -/

private lemma circleAngleLaw_isProbabilityMeasure : IsProbabilityMeasure circleAngleLaw := by
  refine ⟨?_⟩
  have h2pi : 0 < 2 * Real.pi := by positivity
  rw [circleAngleLaw, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Icc, sub_zero,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr h2pi).ne' ENNReal.ofReal_ne_top]

private lemma lintegral_circleAngleLaw_shift (g : ℝ → ℝ≥0∞)
    (hper : ∀ θ : ℝ, g (θ + 2 * Real.pi) = g θ) (φ : ℝ) :
    ∫⁻ θ, g (θ + φ) ∂circleAngleLaw = ∫⁻ θ, g θ ∂circleAngleLaw := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hper_nat : ∀ (m : ℕ) (θ : ℝ), g (θ + (m : ℝ) * (2 * Real.pi)) = g θ := by
    intro m
    induction m with
    | zero => intro θ; simp
    | succ m ih =>
      intro θ
      have h1 : θ + ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) =
          (θ + (m : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
      rw [h1, hper, ih]
  have hper_int : ∀ (k : ℤ) (θ : ℝ), g (θ + (k : ℝ) * (2 * Real.pi)) = g θ := by
    intro k θ
    cases k with
    | ofNat m => simpa using hper_nat m θ
    | negSucc m =>
      have h1 : (θ + ((Int.negSucc m : ℤ) : ℝ) * (2 * Real.pi)) +
          ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) = θ := by
        simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
        ring
      rw [← hper_nat (m + 1) (θ + ((Int.negSucc m : ℤ) : ℝ) * (2 * Real.pi)), h1]
  set k : ℤ := ⌊φ / (2 * Real.pi)⌋
  set c : ℝ := φ - (k : ℝ) * (2 * Real.pi)
  have hc0 : 0 ≤ c := by
    have hmul := (le_div_iff₀ h2pi).mp (Int.floor_le (φ / (2 * Real.pi)))
    linarith
  have hc1 : c < 2 * Real.pi := by
    have hmul := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (φ / (2 * Real.pi)))
    linarith
  have hgc : ∀ θ : ℝ, g (θ + φ) = g (θ + c) := by
    intro θ
    have h1 : θ + φ = (θ + c) + (k : ℝ) * (2 * Real.pi) := by simp [c]; ring
    rw [h1, hper_int k]
  have hIco : volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi)) =
      volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi)) :=
    Measure.restrict_congr_set Ico_ae_eq_Icc.symm
  rw [circleAngleLaw, lintegral_smul_measure, lintegral_smul_measure, hIco]
  congr 1
  have hfg : (fun θ : ℝ => g (θ + φ)) = fun θ : ℝ => g (θ + c) := funext hgc
  rw [hfg]
  set a : ℝ := 2 * Real.pi - c
  have hunion1 : Set.Ico (0 : ℝ) (2 * Real.pi) = Set.Ico 0 a ∪ Set.Ico a (2 * Real.pi) := by
    ext x; simp only [Set.mem_union, Set.mem_Ico]
    constructor
    · intro hx; by_cases hxa : x < a
      · exact Or.inl ⟨hx.1, hxa⟩
      · exact Or.inr ⟨not_lt.mp hxa, hx.2⟩
    · rintro (hx | hx) <;> constructor <;> linarith
  have hdisj1 : Disjoint (Set.Ico (0 : ℝ) a) (Set.Ico a (2 * Real.pi)) :=
    Set.disjoint_left.mpr fun x hx1 hx2 => not_lt_of_ge hx2.1 hx1.2
  have hunion2 : Set.Ico (0 : ℝ) (2 * Real.pi) = Set.Ico 0 c ∪ Set.Ico c (2 * Real.pi) := by
    ext x; simp only [Set.mem_union, Set.mem_Ico]
    constructor
    · intro hx; by_cases hxc : x < c
      · exact Or.inl ⟨hx.1, hxc⟩
      · exact Or.inr ⟨not_lt.mp hxc, hx.2⟩
    · rintro (hx | hx) <;> constructor <;> linarith
  have hdisj2 : Disjoint (Set.Ico (0 : ℝ) c) (Set.Ico c (2 * Real.pi)) :=
    Set.disjoint_left.mpr fun x hx1 hx2 => not_lt_of_ge hx2.1 hx1.2
  have hpart1 : ∫⁻ θ in Set.Ico (0 : ℝ) a, g (θ + c) ∂volume =
      ∫⁻ u in Set.Ico c (2 * Real.pi), g u ∂volume := by
    rw [← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ico,
      ← lintegral_add_right_eq_self (fun u => (Set.Ico c (2 * Real.pi)).indicator g u) c]
    congr 1; funext θ
    by_cases hθ : θ ∈ Set.Ico (0 : ℝ) a
    · have hθ' : θ + c ∈ Set.Ico c (2 * Real.pi) := by
        simp only [Set.mem_Ico] at hθ ⊢; constructor <;> linarith
      simp [Set.indicator, hθ, hθ']
    · have hθ' : θ + c ∉ Set.Ico c (2 * Real.pi) := by
        intro h; apply hθ; simp only [Set.mem_Ico] at h ⊢; constructor <;> linarith
      simp [Set.indicator, hθ, hθ']
  have hpart2 : ∫⁻ θ in Set.Ico a (2 * Real.pi), g (θ + c) ∂volume =
      ∫⁻ u in Set.Ico (0 : ℝ) c, g u ∂volume := by
    rw [← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ico,
      ← lintegral_add_right_eq_self (fun u => (Set.Ico (0 : ℝ) c).indicator g u) (c - 2 * Real.pi)]
    congr 1; funext θ
    by_cases hθ : θ ∈ Set.Ico a (2 * Real.pi)
    · have hθ' : θ + (c - 2 * Real.pi) ∈ Set.Ico (0 : ℝ) c := by
        simp only [Set.mem_Ico] at hθ ⊢; constructor <;> linarith
      have hg_eq : g (θ + c) = g (θ + (c - 2 * Real.pi)) := by
        rw [← hper (θ + (c - 2 * Real.pi))]; congr 1; ring
      simp [Set.indicator, hθ, hθ', hg_eq]
    · have hθ' : θ + (c - 2 * Real.pi) ∉ Set.Ico (0 : ℝ) c := by
        intro h; apply hθ; simp only [Set.mem_Ico] at h ⊢; constructor <;> linarith
      simp [Set.indicator, hθ, hθ']
  calc ∫⁻ θ in Set.Ico (0 : ℝ) (2 * Real.pi), g (θ + c) ∂volume
      = ∫⁻ θ in Set.Ico (0 : ℝ) a ∪ Set.Ico a (2 * Real.pi), g (θ + c) ∂volume := by rw [hunion1]
    _ = (∫⁻ θ in Set.Ico (0 : ℝ) a, g (θ + c) ∂volume) +
        (∫⁻ θ in Set.Ico a (2 * Real.pi), g (θ + c) ∂volume) :=
        lintegral_union measurableSet_Ico hdisj1
    _ = (∫⁻ u in Set.Ico c (2 * Real.pi), g u ∂volume) +
        (∫⁻ u in Set.Ico (0 : ℝ) c, g u ∂volume) := by rw [hpart1, hpart2]
    _ = (∫⁻ u in Set.Ico (0 : ℝ) c, g u ∂volume) +
        (∫⁻ u in Set.Ico c (2 * Real.pi), g u ∂volume) := add_comm _ _
    _ = ∫⁻ u in Set.Ico (0 : ℝ) c ∪ Set.Ico c (2 * Real.pi), g u ∂volume :=
        (lintegral_union measurableSet_Ico hdisj2).symm
    _ = ∫⁻ u in Set.Ico (0 : ℝ) (2 * Real.pi), g u ∂volume := by rw [← hunion2]

private def rot2Fun (θ : ℝ) (v : Vec 2) : Vec 2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    (fun i => if i.val = 0 then Real.cos θ * v 0 - Real.sin θ * v 1
              else Real.sin θ * v 0 + Real.cos θ * v 1)

private lemma rot2Fun_add (θ : ℝ) (x y : Vec 2) :
    rot2Fun θ (x + y) = rot2Fun θ x + rot2Fun θ y := by
  ext i
  fin_cases i
  · change Real.cos θ * (x 0 + y 0) - Real.sin θ * (x 1 + y 1) =
      (Real.cos θ * x 0 - Real.sin θ * x 1) + (Real.cos θ * y 0 - Real.sin θ * y 1)
    ring
  · change Real.sin θ * (x 0 + y 0) + Real.cos θ * (x 1 + y 1) =
      (Real.sin θ * x 0 + Real.cos θ * x 1) + (Real.sin θ * y 0 + Real.cos θ * y 1)
    ring

private lemma rot2Fun_smul (θ c : ℝ) (x : Vec 2) :
    rot2Fun θ (c • x) = c • rot2Fun θ x := by
  ext i
  fin_cases i
  · change Real.cos θ * (c * x 0) - Real.sin θ * (c * x 1) =
      c * (Real.cos θ * x 0 - Real.sin θ * x 1)
    ring
  · change Real.sin θ * (c * x 0) + Real.cos θ * (c * x 1) =
      c * (Real.sin θ * x 0 + Real.cos θ * x 1)
    ring

private lemma rot2Fun_comp (θ φ : ℝ) (v : Vec 2) :
    rot2Fun θ (rot2Fun φ v) = rot2Fun (θ + φ) v := by
  ext i
  fin_cases i
  · change Real.cos θ * (Real.cos φ * v 0 - Real.sin φ * v 1) -
      Real.sin θ * (Real.sin φ * v 0 + Real.cos φ * v 1) =
      Real.cos (θ + φ) * v 0 - Real.sin (θ + φ) * v 1
    rw [Real.cos_add, Real.sin_add]; ring
  · change Real.sin θ * (Real.cos φ * v 0 - Real.sin φ * v 1) +
      Real.cos θ * (Real.sin φ * v 0 + Real.cos φ * v 1) =
      Real.sin (θ + φ) * v 0 + Real.cos (θ + φ) * v 1
    rw [Real.cos_add, Real.sin_add]; ring

private lemma rot2Fun_zero (v : Vec 2) : rot2Fun 0 v = v := by
  ext i
  fin_cases i
  · change Real.cos 0 * v 0 - Real.sin 0 * v 1 = v 0; simp
  · change Real.sin 0 * v 0 + Real.cos 0 * v 1 = v 1; simp

private lemma norm_rot2Fun (θ : ℝ) (v : Vec 2) : ‖rot2Fun θ v‖ = ‖v‖ := by
  have hsq : ‖rot2Fun θ v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    change (Real.cos θ * v 0 - Real.sin θ * v 1) ^ 2 +
      (Real.sin θ * v 0 + Real.cos θ * v 1) ^ 2 = v 0 ^ 2 + v 1 ^ 2
    calc (Real.cos θ * v 0 - Real.sin θ * v 1) ^ 2 + (Real.sin θ * v 0 + Real.cos θ * v 1) ^ 2
        = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by ring
      _ = v 0 ^ 2 + v 1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, one_mul]
  nlinarith [norm_nonneg (rot2Fun θ v), norm_nonneg v]

private def rot2 (θ : ℝ) : Vec 2 ≃ₗᵢ[ℝ] Vec 2 where
  toFun := rot2Fun θ
  invFun := rot2Fun (-θ)
  map_add' := rot2Fun_add θ
  map_smul' := fun c x => rot2Fun_smul θ c x
  left_inv := fun v => by rw [rot2Fun_comp, neg_add_cancel, rot2Fun_zero]
  right_inv := fun v => by rw [rot2Fun_comp, add_neg_cancel, rot2Fun_zero]
  norm_map' := norm_rot2Fun θ

private def circleSpin (θ : ℝ) : Spin 2 :=
  ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i => if i.val = 0 then Real.cos θ else Real.sin θ), by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm
        (fun i : Fin 2 => if i.val = 0 then Real.cos θ else Real.sin θ)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simpa [Real.norm_eq_abs, sq_abs] using Real.cos_sq_add_sin_sq θ
    nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin 2) ℝ).symm
      (fun i : Fin 2 => if i.val = 0 then Real.cos θ else Real.sin θ))]⟩

private lemma rotateSpin_rot2_circleSpin (θ φ : ℝ) :
    rotateSpin (rot2 θ) (circleSpin φ) = circleSpin (θ + φ) := by
  apply Subtype.ext
  ext i
  fin_cases i
  · change Real.cos θ * Real.cos φ - Real.sin θ * Real.sin φ = Real.cos (θ + φ)
    rw [Real.cos_add]
  · change Real.sin θ * Real.cos φ + Real.cos θ * Real.sin φ = Real.sin (θ + φ)
    rw [Real.sin_add]

private lemma circleSpin_add_two_pi (θ : ℝ) : circleSpin (θ + 2 * Real.pi) = circleSpin θ := by
  apply Subtype.ext
  ext i
  fin_cases i
  · change Real.cos (θ + 2 * Real.pi) = Real.cos θ; exact Real.cos_add_two_pi θ
  · change Real.sin (θ + 2 * Real.pi) = Real.sin θ; exact Real.sin_add_two_pi θ

private lemma circleSpin_surj (s : Spin 2) : ∃ φ : ℝ, circleSpin φ = s := by
  set x : ℝ := (s : Vec 2) 0
  set y : ℝ := (s : Vec 2) 1
  have hsq : x ^ 2 + y ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq (s : Vec 2)
    rw [mem_sphere_zero_iff_norm.mp s.2, one_pow, Fin.sum_univ_two] at h
    simpa [x, y, Real.norm_eq_abs, sq_abs] using h.symm
  have hx_lo : -1 ≤ x := by nlinarith [sq_nonneg y]
  have hx_hi : x ≤ 1 := by nlinarith [sq_nonneg y]
  refine ⟨if 0 ≤ y then Real.arccos x else -Real.arccos x, ?_⟩
  apply Subtype.ext
  ext i
  fin_cases i
  · change Real.cos (if 0 ≤ y then Real.arccos x else -Real.arccos x) = x
    split_ifs
    · exact Real.cos_arccos hx_lo hx_hi
    · rw [Real.cos_neg]; exact Real.cos_arccos hx_lo hx_hi
  · change Real.sin (if 0 ≤ y then Real.arccos x else -Real.arccos x) = y
    have hsqrt : Real.sqrt (1 - x ^ 2) = |y| := by
      have : 1 - x ^ 2 = y ^ 2 := by linarith
      rw [this, Real.sqrt_sq_eq_abs]
    split_ifs with hy
    · rw [Real.sin_arccos, hsqrt, abs_of_nonneg hy]
    · rw [Real.sin_neg, Real.sin_arccos, hsqrt, abs_of_neg (not_le.mp hy), neg_neg]

private lemma continuous_circleSpin : Continuous circleSpin := by
  refine Continuous.subtype_mk ?_ _
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  by_cases hi : i.val = 0
  · simp only [hi, ↓reduceIte]; exact Real.continuous_cos
  · simp only [hi, ↓reduceIte]; exact Real.continuous_sin

private lemma uniformSpin_two_eq_map_circleAngleLaw :
    uniformSpin 2 = circleAngleLaw.map circleSpin := by
  haveI : IsProbabilityMeasure circleAngleLaw := circleAngleLaw_isProbabilityMeasure
  have hrot_cont : Continuous (fun p : ℝ × Spin 2 => rotateSpin (rot2 p.1) p.2) := by
    refine Continuous.subtype_mk ?_ _
    have h0 : Continuous (fun p : ℝ × Spin 2 => (p.2 : Vec 2) 0) := by
      have h : (fun p : ℝ × Spin 2 => (p.2 : Vec 2) 0) =
          fun p => spinDot (stdBasisSpin (0 : Fin 2)) p.2 := by
        ext p; exact (spinDot_stdBasisSpin 0 p.2).symm
      rw [h]; exact continuous_spinDot.comp (continuous_const.prodMk continuous_snd)
    have h1 : Continuous (fun p : ℝ × Spin 2 => (p.2 : Vec 2) 1) := by
      have h : (fun p : ℝ × Spin 2 => (p.2 : Vec 2) 1) =
          fun p => spinDot (stdBasisSpin (1 : Fin 2)) p.2 := by
        ext p; exact (spinDot_stdBasisSpin 1 p.2).symm
      rw [h]; exact continuous_spinDot.comp (continuous_const.prodMk continuous_snd)
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    by_cases hi : i.val = 0
    · simp only [rot2, rot2Fun, hi, ↓reduceIte]
      exact ((Real.continuous_cos.comp continuous_fst).mul h0).sub
        ((Real.continuous_sin.comp continuous_fst).mul h1)
    · simp only [rot2, rot2Fun, hi, ↓reduceIte]
      exact ((Real.continuous_sin.comp continuous_fst).mul h0).add
        ((Real.continuous_cos.comp continuous_fst).mul h1)
  ext A hA
  have hF_meas : Measurable (fun p : ℝ × Spin 2 =>
      A.indicator (fun _ : Spin 2 => (1 : ℝ≥0∞)) (rotateSpin (rot2 p.1) p.2)) :=
    (measurable_const.indicator hA).comp hrot_cont.measurable
  have hconst_θ : ∀ θ : ℝ,
      ∫⁻ s, A.indicator (fun _ : Spin 2 => (1 : ℝ≥0∞)) (rotateSpin (rot2 θ) s) ∂(uniformSpin 2) =
        uniformSpin 2 A := by
    intro θ
    have hind : (fun s : Spin 2 => A.indicator (fun _ : Spin 2 => (1 : ℝ≥0∞)) (rotateSpin (rot2 θ) s)) =
        (rotateSpin (rot2 θ) ⁻¹' A).indicator (fun _ => (1 : ℝ≥0∞)) := by
      ext s; by_cases hs : rotateSpin (rot2 θ) s ∈ A <;> simp [Set.indicator, hs]
    rw [hind, lintegral_indicator (measurable_rotateSpin (rot2 θ) hA), setLIntegral_const, one_mul,
      ← Measure.map_apply (measurable_rotateSpin (rot2 θ)) hA, uniformSpin_map_rotateSpin]
  have hconst_s : ∀ s : Spin 2,
      ∫⁻ θ, A.indicator (fun _ : Spin 2 => (1 : ℝ≥0∞)) (rotateSpin (rot2 θ) s) ∂circleAngleLaw =
        (circleAngleLaw.map circleSpin) A := by
    intro s
    rcases circleSpin_surj s with ⟨φ, rfl⟩
    have hrot_eq : ∀ θ : ℝ, rotateSpin (rot2 θ) (circleSpin φ) = circleSpin (θ + φ) :=
      fun θ => rotateSpin_rot2_circleSpin θ φ
    simp_rw [hrot_eq]
    have hper : ∀ θ : ℝ, A.indicator (fun _ : Spin 2 => (1 : ℝ≥0∞)) (circleSpin (θ + 2 * Real.pi)) =
        A.indicator (fun _ : Spin 2 => (1 : ℝ≥0∞)) (circleSpin θ) := by
      intro θ; congr 1; exact circleSpin_add_two_pi θ
    rw [lintegral_circleAngleLaw_shift (fun θ => A.indicator (fun _ : Spin 2 => (1 : ℝ≥0∞)) (circleSpin θ)) hper φ]
    have hind : (fun θ : ℝ => A.indicator (fun _ : Spin 2 => (1 : ℝ≥0∞)) (circleSpin θ)) =
        (circleSpin ⁻¹' A).indicator (fun _ => (1 : ℝ≥0∞)) := by
      ext θ; by_cases hθ : circleSpin θ ∈ A <;> simp [Set.indicator, hθ]
    rw [hind, lintegral_indicator (continuous_circleSpin.measurable hA), setLIntegral_const, one_mul,
      Measure.map_apply continuous_circleSpin.measurable hA]
  calc uniformSpin 2 A
      = ∫⁻ _θ, uniformSpin 2 A ∂circleAngleLaw := by
        rw [lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ θ, ∫⁻ s, A.indicator (fun _ : Spin 2 => (1 : ℝ≥0∞)) (rotateSpin (rot2 θ) s) ∂(uniformSpin 2) ∂circleAngleLaw := by
        congr 1; funext θ; exact (hconst_θ θ).symm
    _ = ∫⁻ s, ∫⁻ θ, A.indicator (fun _ : Spin 2 => (1 : ℝ≥0∞)) (rotateSpin (rot2 θ) s) ∂circleAngleLaw ∂(uniformSpin 2) :=
        lintegral_lintegral_swap hF_meas.aemeasurable
    _ = ∫⁻ _s, (circleAngleLaw.map circleSpin) A ∂(uniformSpin 2) := by
        congr 1; funext s; exact hconst_s s
    _ = (circleAngleLaw.map circleSpin) A := by
        rw [lintegral_const, measure_univ, mul_one]

/-! ### Uniform discrete sign laws, monotone amplitude maps, and energy factorizations -/

private def uniformBool : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true

private instance uniformBool_isProbabilityMeasure : IsProbabilityMeasure uniformBool := by
  refine ⟨?_⟩
  rw [uniformBool, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    smul_eq_mul, smul_eq_mul, measure_univ, measure_univ, mul_one,
    ENNReal.inv_two_add_inv_two]

private lemma uniformBool_singleton (b : Bool) : uniformBool {b} = (2⁻¹ : ℝ≥0∞) := by
  rw [uniformBool, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    smul_eq_mul, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton b),
    Measure.dirac_apply' _ (measurableSet_singleton b)]
  cases b <;> simp

private lemma lintegral_uniformBool (f : Bool → ℝ≥0∞) :
    ∫⁻ b, f b ∂uniformBool = (2⁻¹ : ℝ≥0∞) * f false + (2⁻¹ : ℝ≥0∞) * f true := by
  have hf : (fun b : Bool => f b) = fun b =>
      ({false} : Set Bool).indicator (fun _ => f false) b +
      ({true} : Set Bool).indicator (fun _ => f true) b := by
    funext b; cases b <;> simp [Set.indicator]
  have hm : Measurable (fun b : Bool => ({false} : Set Bool).indicator (fun _ => f false) b) :=
    measurable_const.indicator (measurableSet_singleton false)
  rw [hf, lintegral_add_left hm,
    lintegral_indicator (measurableSet_singleton false),
    lintegral_indicator (measurableSet_singleton true),
    setLIntegral_const, setLIntegral_const, uniformBool_singleton, uniformBool_singleton,
    mul_comm (f false), mul_comm (f true)]

private def uniformBoolPi (V : Type*) [Fintype V] : Measure (V → Bool) :=
  Measure.pi (fun _ : V => uniformBool)

private instance uniformBoolPi_isProbabilityMeasure (V : Type*) [Fintype V] :
    IsProbabilityMeasure (uniformBoolPi V) := by
  unfold uniformBoolPi
  infer_instance

private lemma uniformBoolPi_singleton {V : Type*} [Fintype V] (σ : V → Bool) :
    uniformBoolPi V {σ} = ((2 : ℝ≥0∞) ^ Fintype.card V)⁻¹ := by
  have hpi : ({σ} : Set (V → Bool)) = Set.univ.pi (fun v : V => ({σ v} : Set Bool)) := by
    ext τ; simp [funext_iff]
  have hpow : ∀ k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k = ((2 : ℝ≥0∞) ^ k)⁻¹ := by
    intro k
    have hne0 : (2 : ℝ≥0∞) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    have hnetop : (2 : ℝ≥0∞) ^ k ≠ ∞ := by
      clear hne0
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ]; exact ENNReal.mul_ne_top ih (by norm_num)
    have hmul : (2⁻¹ : ℝ≥0∞) ^ k * (2 : ℝ≥0∞) ^ k = 1 := by
      rw [← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow]
    calc (2⁻¹ : ℝ≥0∞) ^ k
        = (2⁻¹ : ℝ≥0∞) ^ k * ((2 : ℝ≥0∞) ^ k * ((2 : ℝ≥0∞) ^ k)⁻¹) := by
          rw [ENNReal.mul_inv_cancel hne0 hnetop, mul_one]
      _ = ((2⁻¹ : ℝ≥0∞) ^ k * (2 : ℝ≥0∞) ^ k) * ((2 : ℝ≥0∞) ^ k)⁻¹ := by rw [mul_assoc]
      _ = ((2 : ℝ≥0∞) ^ k)⁻¹ := by rw [hmul, one_mul]
  rw [hpi, uniformBoolPi, Measure.pi_pi]
  simp only [uniformBool_singleton, Finset.prod_const, Finset.card_univ, hpow]

private lemma lintegral_uniformBoolPi {V : Type*} [Fintype V] (f : (V → Bool) → ℝ≥0∞) :
    ∫⁻ σ, f σ ∂(uniformBoolPi V) =
      ((2 : ℝ≥0∞) ^ Fintype.card V)⁻¹ * ∑ σ : V → Bool, f σ := by
  have hf_eq : f = fun τ => ∑ σ : V → Bool, ({σ} : Set (V → Bool)).indicator (fun _ => f σ) τ := by
    funext τ
    rw [Finset.sum_eq_single τ]
    · simp
    · intro σ _ hστ; simp [Set.indicator, Ne.symm hστ]
    · intro h; exact absurd (Finset.mem_univ τ) h
  conv_lhs => rw [hf_eq]
  rw [lintegral_finset_sum _ fun σ _ => measurable_const.indicator (measurableSet_singleton σ)]
  have hterm : ∀ σ : V → Bool,
      ∫⁻ τ, ({σ} : Set (V → Bool)).indicator (fun _ => f σ) τ ∂(uniformBoolPi V) =
        ((2 : ℝ≥0∞) ^ Fintype.card V)⁻¹ * f σ := by
    intro σ
    rw [lintegral_indicator (measurableSet_singleton σ), setLIntegral_const,
      uniformBoolPi_singleton, mul_comm]
  simp_rw [hterm]
  rw [← Finset.mul_sum]

private lemma integral_uniformBoolPi {V : Type*} [Fintype V] (f : (V → Bool) → ℝ) :
    ∫ σ, f σ ∂(uniformBoolPi V) =
      ((2 : ℝ) ^ Fintype.card V)⁻¹ * ∑ σ : V → Bool, f σ := by
  have hf_eq : f = fun τ => ∑ σ : V → Bool, ({σ} : Set (V → Bool)).indicator (fun _ => f σ) τ := by
    funext τ
    rw [Finset.sum_eq_single τ]
    · simp
    · intro σ _ hστ; simp [Set.indicator, Ne.symm hστ]
    · intro h; exact absurd (Finset.mem_univ τ) h
  have hint : ∀ σ : V → Bool,
      Integrable (({σ} : Set (V → Bool)).indicator (fun _ => f σ)) (uniformBoolPi V) :=
    fun σ => (integrable_const (f σ)).indicator (measurableSet_singleton σ)
  conv_lhs => rw [hf_eq]
  rw [integral_finset_sum _ fun σ _ => hint σ]
  have hterm : ∀ σ : V → Bool,
      ∫ τ, ({σ} : Set (V → Bool)).indicator (fun _ => f σ) τ ∂(uniformBoolPi V) =
        ((2 : ℝ) ^ Fintype.card V)⁻¹ * f σ := by
    intro σ
    rw [integral_indicator (measurableSet_singleton σ), setIntegral_const, smul_eq_mul,
      Measure.real, uniformBoolPi_singleton, ENNReal.toReal_inv, ENNReal.toReal_pow]
    norm_num
  simp_rw [hterm]
  rw [← Finset.mul_sum]

private lemma isingZ_congr_inst {V : Type*} (f₁ f₂ : Fintype V) (d₁ d₂ : DecidableEq V)
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ) :
    @isingZ V f₁ d₁ E J h = @isingZ V f₂ d₂ E J h := by
  cases Subsingleton.elim f₁ f₂
  cases Subsingleton.elim d₁ d₂
  rfl

private lemma planarZ_congr_inst {V : Type*} (f₁ f₂ : Fintype V)
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h α : V → ℝ) :
    @planarZ V f₁ E J h α = @planarZ V f₂ E J h α := by
  cases Subsingleton.elim f₁ f₂
  rfl

private lemma integral_uniformBoolPi_isingWeight {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ) :
    ∫ σ : V → Bool, isingWeight E J h σ ∂(uniformBoolPi V) =
      ((2 : ℝ) ^ Fintype.card V)⁻¹ * isingZ E J h := by
  rw [integral_uniformBoolPi]
  congr 1
  unfold isingZ
  exact Finset.sum_congr (by congr 1; exact Subsingleton.elim _ _) (fun _ _ => rfl)

private instance uniformIcc01_isProbabilityMeasure : IsProbabilityMeasure uniformIcc01 := by
  refine ⟨?_⟩
  rw [uniformIcc01, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

private instance uniformCube_isProbabilityMeasure (m : ℕ) : IsProbabilityMeasure (uniformCube m) := by
  unfold uniformCube
  infer_instance

private instance angleProdMeasure_isProbabilityMeasure (V : Type*) [Fintype V] :
    IsProbabilityMeasure (angleProdMeasure V) := by
  haveI : IsProbabilityMeasure circleAngleLaw := circleAngleLaw_isProbabilityMeasure
  unfold angleProdMeasure
  infer_instance

private lemma uniformIcc01_ae_Ioo : ∀ᵐ t ∂uniformIcc01, 0 < t ∧ t < 1 := by
  rw [ae_iff]
  have hsub : {t : ℝ | ¬ (0 < t ∧ t < 1)} ∩ Set.Icc (0 : ℝ) 1 ⊆ ({0} : Set ℝ) ∪ {1} := by
    intro t ⟨hnot, h0, h1⟩
    rcases eq_or_lt_of_le h0 with rfl | h0'
    · exact Or.inl rfl
    · rcases eq_or_lt_of_le h1 with rfl | h1'
      · exact Or.inr rfl
      · exact absurd ⟨h0', h1'⟩ hnot
  rw [uniformIcc01, Measure.restrict_apply' measurableSet_Icc]
  exact measure_mono_null hsub (measure_union_null Real.volume_singleton Real.volume_singleton)

private lemma uniformCube_ae_Ioo (m : ℕ) :
    ∀ᵐ u ∂(uniformCube m), ∀ i : Fin m, 0 < u i ∧ u i < 1 := by
  refine ae_all_iff.mpr fun i => ?_
  rw [ae_iff]
  set S : Set ℝ := {t : ℝ | ¬ (0 < t ∧ t < 1)}
  have hpre : {u : Fin m → ℝ | ¬ (0 < u i ∧ u i < 1)} =
      Set.univ.pi (fun j : Fin m => if j = i then S else Set.univ) := by
    ext u; simp [S]
  rw [hpre, uniformCube, Measure.pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp only [↓reduceIte]
  exact ae_iff.mp uniformIcc01_ae_Ioo

private def idClamp (t : ℝ) : ℝ := max 0 (min 1 t)

private lemma continuous_idClamp : Continuous idClamp :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma monotone_idClamp : Monotone idClamp :=
  fun _ _ h => max_le_max_left 0 (min_le_min_left 1 h)

private lemma idClamp_mem_Icc (t : ℝ) : 0 ≤ idClamp t ∧ idClamp t ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma idClamp_eq_of_mem {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : idClamp t = t := by
  simp [idClamp, min_eq_right h1, max_eq_right h0]

private lemma idClamp_Ioo {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : 0 < idClamp t ∧ idClamp t < 1 := by
  rw [idClamp_eq_of_mem h0.le h1.le]; exact ⟨h0, h1⟩

private def phi2Clamp (t : ℝ) : ℝ := Real.sin ((Real.pi / 2) * idClamp t)

private lemma continuous_phi2Clamp : Continuous phi2Clamp :=
  Real.continuous_sin.comp (continuous_const.mul continuous_idClamp)

private lemma monotone_phi2Clamp : Monotone phi2Clamp := by
  intro s t hst
  have hpi : 0 < Real.pi / 2 := by positivity
  have hs := idClamp_mem_Icc s
  have ht := idClamp_mem_Icc t
  have hle : (Real.pi / 2) * idClamp s ≤ (Real.pi / 2) * idClamp t :=
    mul_le_mul_of_nonneg_left (monotone_idClamp hst) hpi.le
  exact Real.strictMonoOn_sin.monotoneOn
    ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ hle

private lemma phi2Clamp_mem_Icc (t : ℝ) : 0 ≤ phi2Clamp t ∧ phi2Clamp t ≤ 1 := by
  have hpi : 0 < Real.pi / 2 := by positivity
  have ht := idClamp_mem_Icc t
  exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith), Real.sin_le_one _⟩

private lemma phi2Clamp_Ioo {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    0 < phi2Clamp t ∧ phi2Clamp t < 1 := by
  have hpi : 0 < Real.pi / 2 := by positivity
  rw [phi2Clamp, idClamp_eq_of_mem h0.le h1.le]
  constructor
  · exact Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)
  · rw [← Real.sin_pi_div_two]
    exact Real.strictMonoOn_sin ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, le_rfl⟩ (by nlinarith)

private lemma sqrt_one_sub_phi2Clamp_sq (t : ℝ) :
    Real.sqrt (1 - (phi2Clamp t) ^ 2) = Real.cos ((Real.pi / 2) * idClamp t) := by
  have hpi : 0 < Real.pi / 2 := by positivity
  have ht := idClamp_mem_Icc t
  have hcos_nn : 0 ≤ Real.cos ((Real.pi / 2) * idClamp t) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩
  have hsq : 1 - (phi2Clamp t) ^ 2 = Real.cos ((Real.pi / 2) * idClamp t) ^ 2 := by
    unfold phi2Clamp
    linarith [Real.sin_sq_add_cos_sq ((Real.pi / 2) * idClamp t)]
  rw [hsq, Real.sqrt_sq hcos_nn]

private lemma real_inner_eq_mul (a b : ℝ) : inner ℝ a b = a * b := by
  have ha : a = a • (1 : ℝ) := by simp
  have hb : b = b • (1 : ℝ) := by simp
  conv_lhs => rw [ha, hb]
  rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
  simp

private lemma spinDot_two (s t : Spin 2) :
    spinDot s t = (s : Vec 2) 0 * (t : Vec 2) 0 + (s : Vec 2) 1 * (t : Vec 2) 1 := by
  unfold spinDot
  rw [PiLp.inner_apply, Fin.sum_univ_two, real_inner_eq_mul, real_inner_eq_mul]

private lemma spinDot_three (s t : Spin 3) :
    spinDot s t = (s : Vec 3) 0 * (t : Vec 3) 0 + (s : Vec 3) 1 * (t : Vec 3) 1 +
      (s : Vec 3) 2 * (t : Vec 3) 2 := by
  unfold spinDot
  rw [PiLp.inner_apply, Fin.sum_univ_three, real_inner_eq_mul, real_inner_eq_mul, real_inner_eq_mul]

private def circleSpinFromQuad (t : ℝ) (b₁ b₂ : Bool) : Spin 2 :=
  ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm
    (fun i => if i.val = 0 then isingSpin b₁ * phi2Clamp t
              else isingSpin b₂ * Real.sqrt (1 - (phi2Clamp t) ^ 2)), by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm
        (fun i : Fin 2 => if i.val = 0 then isingSpin b₁ * phi2Clamp t
                          else isingSpin b₂ * Real.sqrt (1 - (phi2Clamp t) ^ 2))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      change (isingSpin b₁ * phi2Clamp t) ^ 2 +
        (isingSpin b₂ * Real.sqrt (1 - (phi2Clamp t) ^ 2)) ^ 2 = 1
      have h01 := phi2Clamp_mem_Icc t
      have hnn : 0 ≤ 1 - (phi2Clamp t) ^ 2 := by nlinarith
      rw [mul_pow, mul_pow, isingSpin_sq, isingSpin_sq, one_mul, one_mul, Real.sq_sqrt hnn]
      ring
    nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin 2) ℝ).symm
      (fun i : Fin 2 => if i.val = 0 then isingSpin b₁ * phi2Clamp t
                        else isingSpin b₂ * Real.sqrt (1 - (phi2Clamp t) ^ 2)))]⟩

private lemma continuous_circleSpinFromQuad :
    Continuous (fun p : (ℝ × Bool) × Bool => circleSpinFromQuad p.1.1 p.1.2 p.2) := by
  have hising : Continuous isingSpin := continuous_of_discreteTopology
  refine Continuous.subtype_mk ?_ _
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  by_cases hi : i.val = 0
  · simp only [hi, ↓reduceIte]
    have h1 : Continuous (fun p : (ℝ × Bool) × Bool => isingSpin p.1.2) :=
      hising.comp (continuous_snd.comp continuous_fst)
    have h2 : Continuous (fun p : (ℝ × Bool) × Bool => phi2Clamp p.1.1) :=
      continuous_phi2Clamp.comp (continuous_fst.comp continuous_fst)
    exact h1.mul h2
  · simp only [hi, ↓reduceIte]
    have h1 : Continuous (fun p : (ℝ × Bool) × Bool => isingSpin p.2) :=
      hising.comp continuous_snd
    have h2 : Continuous (fun p : (ℝ × Bool) × Bool => Real.sqrt (1 - (phi2Clamp p.1.1) ^ 2)) :=
      Real.continuous_sqrt.comp
        (continuous_const.sub ((continuous_phi2Clamp.comp (continuous_fst.comp continuous_fst)).pow 2))
    exact h1.mul h2

private lemma spinDot_circleSpinFromQuad (t₁ t₂ : ℝ) (b₁₁ b₁₂ b₂₁ b₂₂ : Bool) :
    spinDot (circleSpinFromQuad t₁ b₁₁ b₁₂) (circleSpinFromQuad t₂ b₂₁ b₂₂) =
      (isingSpin b₁₁ * isingSpin b₂₁) * (phi2Clamp t₁ * phi2Clamp t₂) +
      (isingSpin b₁₂ * isingSpin b₂₂) *
        (Real.sqrt (1 - (phi2Clamp t₁) ^ 2) * Real.sqrt (1 - (phi2Clamp t₂) ^ 2)) := by
  rw [spinDot_two]
  change (isingSpin b₁₁ * phi2Clamp t₁) * (isingSpin b₂₁ * phi2Clamp t₂) +
    (isingSpin b₁₂ * Real.sqrt (1 - (phi2Clamp t₁) ^ 2)) *
      (isingSpin b₂₂ * Real.sqrt (1 - (phi2Clamp t₂) ^ 2)) = _
  ring

private def sphereSpinFromSpin2 (r : ℝ) (b : Bool) (w : Spin 2) : Spin 3 :=
  ⟨(EuclideanSpace.equiv (Fin 3) ℝ).symm
    (fun i => if i.val = 0 then isingSpin b * idClamp r
              else if i.val = 1 then Real.sqrt (1 - (idClamp r) ^ 2) * (w : Vec 2) 0
              else Real.sqrt (1 - (idClamp r) ^ 2) * (w : Vec 2) 1), by
    rw [mem_sphere_zero_iff_norm]
    have hw : ((w : Vec 2) 0) ^ 2 + ((w : Vec 2) 1) ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq (w : Vec 2)
      rw [mem_sphere_zero_iff_norm.mp w.2, one_pow, Fin.sum_univ_two] at h
      simpa [Real.norm_eq_abs, sq_abs] using h.symm
    have hsq : ‖(EuclideanSpace.equiv (Fin 3) ℝ).symm
        (fun i : Fin 3 => if i.val = 0 then isingSpin b * idClamp r
                          else if i.val = 1 then Real.sqrt (1 - (idClamp r) ^ 2) * (w : Vec 2) 0
                          else Real.sqrt (1 - (idClamp r) ^ 2) * (w : Vec 2) 1)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      change (isingSpin b * idClamp r) ^ 2 +
        (Real.sqrt (1 - (idClamp r) ^ 2) * (w : Vec 2) 0) ^ 2 +
        (Real.sqrt (1 - (idClamp r) ^ 2) * (w : Vec 2) 1) ^ 2 = 1
      have h01 := idClamp_mem_Icc r
      have hnn : 0 ≤ 1 - (idClamp r) ^ 2 := by nlinarith
      rw [mul_pow, mul_pow, mul_pow, isingSpin_sq, one_mul, Real.sq_sqrt hnn]
      calc (idClamp r) ^ 2 + (1 - (idClamp r) ^ 2) * ((w : Vec 2) 0) ^ 2 +
            (1 - (idClamp r) ^ 2) * ((w : Vec 2) 1) ^ 2
          = (idClamp r) ^ 2 + (1 - (idClamp r) ^ 2) * (((w : Vec 2) 0) ^ 2 + ((w : Vec 2) 1) ^ 2) := by ring
        _ = 1 := by rw [hw]; ring
    nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin 3) ℝ).symm
      (fun i : Fin 3 => if i.val = 0 then isingSpin b * idClamp r
                        else if i.val = 1 then Real.sqrt (1 - (idClamp r) ^ 2) * (w : Vec 2) 0
                        else Real.sqrt (1 - (idClamp r) ^ 2) * (w : Vec 2) 1))]⟩

private lemma continuous_sphereSpinFromSpin2 :
    Continuous (fun p : (ℝ × Bool) × Spin 2 => sphereSpinFromSpin2 p.1.1 p.1.2 p.2) := by
  have hising : Continuous isingSpin := continuous_of_discreteTopology
  have hw0 : Continuous (fun p : (ℝ × Bool) × Spin 2 => (p.2 : Vec 2) 0) := by
    have h : (fun p : (ℝ × Bool) × Spin 2 => (p.2 : Vec 2) 0) =
        fun p => spinDot (stdBasisSpin (0 : Fin 2)) p.2 := by
      ext p; exact (spinDot_stdBasisSpin 0 p.2).symm
    rw [h]; exact continuous_spinDot.comp (continuous_const.prodMk continuous_snd)
  have hw1 : Continuous (fun p : (ℝ × Bool) × Spin 2 => (p.2 : Vec 2) 1) := by
    have h : (fun p : (ℝ × Bool) × Spin 2 => (p.2 : Vec 2) 1) =
        fun p => spinDot (stdBasisSpin (1 : Fin 2)) p.2 := by
      ext p; exact (spinDot_stdBasisSpin 1 p.2).symm
    rw [h]; exact continuous_spinDot.comp (continuous_const.prodMk continuous_snd)
  refine Continuous.subtype_mk ?_ _
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  by_cases hi0 : i.val = 0
  · simp only [hi0, ↓reduceIte]
    have h1 : Continuous (fun p : (ℝ × Bool) × Spin 2 => isingSpin p.1.2) :=
      hising.comp (continuous_snd.comp continuous_fst)
    have h2 : Continuous (fun p : (ℝ × Bool) × Spin 2 => idClamp p.1.1) :=
      continuous_idClamp.comp (continuous_fst.comp continuous_fst)
    exact h1.mul h2
  · by_cases hi1 : i.val = 1
    · simp only [hi0, hi1, ↓reduceIte]
      exact (Real.continuous_sqrt.comp
        (continuous_const.sub ((continuous_idClamp.comp (continuous_fst.comp continuous_fst)).pow 2))).mul hw0
    · simp only [hi0, hi1, ↓reduceIte]
      exact (Real.continuous_sqrt.comp
        (continuous_const.sub ((continuous_idClamp.comp (continuous_fst.comp continuous_fst)).pow 2))).mul hw1

private lemma spinDot_sphereSpinFromSpin2 (r₁ r₂ : ℝ) (b₁ b₂ : Bool) (w₁ w₂ : Spin 2) :
    spinDot (sphereSpinFromSpin2 r₁ b₁ w₁) (sphereSpinFromSpin2 r₂ b₂ w₂) =
      (isingSpin b₁ * isingSpin b₂) * (idClamp r₁ * idClamp r₂) +
      (Real.sqrt (1 - (idClamp r₁) ^ 2) * Real.sqrt (1 - (idClamp r₂) ^ 2)) * spinDot w₁ w₂ := by
  rw [spinDot_three, spinDot_two]
  change (isingSpin b₁ * idClamp r₁) * (isingSpin b₂ * idClamp r₂) +
    (Real.sqrt (1 - (idClamp r₁) ^ 2) * (w₁ : Vec 2) 0) *
      (Real.sqrt (1 - (idClamp r₂) ^ 2) * (w₂ : Vec 2) 0) +
    (Real.sqrt (1 - (idClamp r₁) ^ 2) * (w₁ : Vec 2) 1) *
      (Real.sqrt (1 - (idClamp r₂) ^ 2) * (w₂ : Vec 2) 1) = _
  ring

private lemma spinDot_circleSpin (θ₁ θ₂ : ℝ) :
    spinDot (circleSpin θ₁) (circleSpin θ₂) = Real.cos (θ₁ - θ₂) := by
  rw [spinDot_two]
  change Real.cos θ₁ * Real.cos θ₂ + Real.sin θ₁ * Real.sin θ₂ = Real.cos (θ₁ - θ₂)
  rw [Real.cos_sub]

private lemma sym2_map_mk {α β : Type*} (f : α → β) (a b : α) :
    Sym2.map f s(a, b) = s(f a, f b) := rfl

private lemma sum_internalEdges_eq_internalEdgesSub {d : ℕ} (Λ : Finset (Site d))
    (f : Sym2 (Site d) → ℝ) :
    ∑ e ∈ internalEdges Λ, f e =
      ∑ e ∈ internalEdgesSub Λ, f (Sym2.map Subtype.val e) := by
  have himg : (internalEdgesSub Λ).image (Sym2.map Subtype.val) = internalEdges Λ := by
    ext e
    simp only [Finset.mem_image, internalEdgesSub, Finset.mem_filter, Finset.mem_product,
      Finset.mem_attach, true_and]
    constructor
    · rintro ⟨e', ⟨⟨p, hp, rfl⟩, rfl⟩⟩
      simpa using hp
    · intro he
      have hall : ∀ v ∈ e, v ∈ Λ := (Finset.mem_filter.mp he).2
      induction e using Sym2.ind with
      | _ x y =>
        have hx : x ∈ Λ := hall x (Sym2.mem_iff.mpr (Or.inl rfl))
        have hy : y ∈ Λ := hall y (Sym2.mem_iff.mpr (Or.inr rfl))
        exact ⟨s(⟨x, hx⟩, ⟨y, hy⟩), ⟨⟨(⟨x, hx⟩, ⟨y, hy⟩), he, rfl⟩, rfl⟩⟩
  rw [← himg, Finset.sum_image]
  intro e₁ _ e₂ _ h
  induction e₁ using Sym2.ind with
  | _ a b =>
    induction e₂ using Sym2.ind with
    | _ c d =>
      rw [sym2_map_mk, sym2_map_mk, Sym2.eq_iff] at h
      rw [Sym2.eq_iff]
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
      · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩

private lemma freeEdgeEnergy_circleSpinFromQuad {d : ℕ} (β : ℝ) (Λ : Finset (Site d))
    (t : Λ → ℝ) (b₁ b₂ : Λ → Bool) :
    freeEdgeEnergy β Λ (fun x => circleSpinFromQuad (t x) (b₁ x) (b₂ x)) =
      isingEnergy (internalEdgesSub Λ)
        (fun e => β * edgeValProd (fun x => phi2Clamp (t x)) e) 0 b₁ +
      isingEnergy (internalEdgesSub Λ)
        (fun e => β * edgeValProd (fun x => Real.sqrt (1 - (phi2Clamp (t x)) ^ 2)) e) 0 b₂ := by
  rw [freeEdgeEnergy, sum_internalEdges_eq_internalEdgesSub, Finset.mul_sum]
  simp only [isingEnergy, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  induction e using Sym2.ind with
  | _ x y =>
    simp only [sym2_map_mk, Sym2.lift_mk, freeEdgeDot, x.2, y.2, ↓reduceDIte,
      edgeValProd, edgeSpin, spinDot_circleSpinFromQuad]
    ring

private lemma freeEdgeEnergy_sphereSpinFromCyl {d : ℕ} (β : ℝ) (Λ : Finset (Site d))
    (r : Λ → ℝ) (b : Λ → Bool) (θ : Λ → ℝ) :
    freeEdgeEnergy β Λ (fun x => sphereSpinFromSpin2 (r x) (b x) (circleSpin (θ x))) =
      isingEnergy (internalEdgesSub Λ)
        (fun e => β * edgeValProd (fun x => idClamp (r x)) e) 0 b +
      planarEnergy (internalEdgesSub Λ)
        (fun e => β * edgeValProd (fun x => Real.sqrt (1 - (idClamp (r x)) ^ 2)) e) 0 0 θ := by
  rw [freeEdgeEnergy, sum_internalEdges_eq_internalEdgesSub, Finset.mul_sum]
  simp only [isingEnergy, planarEnergy, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  induction e using Sym2.ind with
  | _ x y =>
    simp only [sym2_map_mk, Sym2.lift_mk, freeEdgeDot, x.2, y.2, ↓reduceDIte,
      edgeValProd, edgeSpin, edgeCos, spinDot_sphereSpinFromSpin2, spinDot_circleSpin]
    ring

private def radialCoupling {d : ℕ} (β : ℝ) (Λ : Finset (Site d)) (r : Λ → ℝ) :
    Sym2 (Site d) → ℝ :=
  fun e => β * edgeValProd
    (fun x : Site d => if hx : x ∈ Λ then Real.sqrt (1 - (idClamp (r ⟨x, hx⟩)) ^ 2) else 0) e

private lemma freeEdgeEnergy_sphereSpinFromQuad {d : ℕ} (β : ℝ) (Λ : Finset (Site d))
    (r u : Λ → ℝ) (b c₁ c₂ : Λ → Bool) :
    freeEdgeEnergy β Λ (fun x => sphereSpinFromSpin2 (r x) (b x)
        (circleSpinFromQuad (u x) (c₁ x) (c₂ x))) =
      isingEnergy (internalEdgesSub Λ)
        (fun e => β * edgeValProd (fun x => idClamp (r x)) e) 0 b +
      (isingEnergy (internalEdgesSub Λ)
        (fun e => radialCoupling β Λ r (Sym2.map Subtype.val e) *
          edgeValProd (fun x => phi2Clamp (u x)) e) 0 c₁ +
       isingEnergy (internalEdgesSub Λ)
        (fun e => radialCoupling β Λ r (Sym2.map Subtype.val e) *
          edgeValProd (fun x => Real.sqrt (1 - (phi2Clamp (u x)) ^ 2)) e) 0 c₂) := by
  rw [freeEdgeEnergy, sum_internalEdges_eq_internalEdgesSub, Finset.mul_sum]
  simp only [isingEnergy, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  induction e using Sym2.ind with
  | _ x y =>
    simp only [sym2_map_mk, Sym2.lift_mk, freeEdgeDot, radialCoupling, x.2, y.2, ↓reduceDIte,
      edgeValProd, edgeSpin, spinDot_sphereSpinFromSpin2, spinDot_circleSpinFromQuad]
    ring

private lemma planarZ_pos {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) :
    0 < planarZ E J 0 0 := by
  unfold planarZ
  set C : ℝ := ∑ e ∈ E, |J e|
  have hcont : Continuous (fun θ : V → ℝ => Real.exp (planarEnergy E J 0 0 θ)) := by
    refine Real.continuous_exp.comp ((continuous_finset_sum _ fun e _ => ?_).add ?_)
    · refine continuous_const.mul ?_
      induction e using Sym2.ind with
      | _ u v =>
        exact Real.continuous_cos.comp ((continuous_apply u).sub (continuous_apply v))
    · exact continuous_finset_sum _ fun v _ =>
        continuous_const.mul (Real.continuous_cos.comp ((continuous_apply v).sub continuous_const))
  have hbd : ∀ θ : V → ℝ, |planarEnergy E J 0 0 θ| ≤ C := by
    intro θ
    simp only [planarEnergy, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    calc |∑ e ∈ E, J e * edgeCos θ e|
        ≤ ∑ e ∈ E, |J e * edgeCos θ e| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ e ∈ E, |J e| := by
          refine Finset.sum_le_sum fun e _ => ?_
          rw [abs_mul]
          have hcos : |edgeCos θ e| ≤ 1 := by
            induction e using Sym2.ind with
            | _ u v => exact Real.abs_cos_le_one (θ u - θ v)
          nlinarith [abs_nonneg (J e)]
  have hint : Integrable (fun θ : V → ℝ => Real.exp (planarEnergy E J 0 0 θ)) (angleProdMeasure V) := by
    refine Integrable.of_bound hcont.aestronglyMeasurable (Real.exp C) (Filter.Eventually.of_forall fun θ => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (abs_le.mp (hbd θ)).2
  have hle : Real.exp (-C) ≤ ∫ θ, Real.exp (planarEnergy E J 0 0 θ) ∂(angleProdMeasure V) := by
    calc Real.exp (-C)
        = ∫ _θ, Real.exp (-C) ∂(angleProdMeasure V) := by simp
      _ ≤ ∫ θ, Real.exp (planarEnergy E J 0 0 θ) ∂(angleProdMeasure V) :=
          integral_mono (integrable_const _) hint fun θ =>
            Real.exp_le_exp.mpr (abs_le.mp (hbd θ)).1
  exact lt_of_lt_of_le (Real.exp_pos (-C)) hle

private lemma integral_exp_freeEdgeEnergy_two {d : ℕ} (β : ℝ) (Λ : Finset (Site d)) (t : Λ → ℝ) :
    ∫ p : (Λ → Bool) × (Λ → Bool),
        Real.exp (freeEdgeEnergy β Λ (fun x => circleSpinFromQuad (t x) (p.1 x) (p.2 x)))
        ∂((uniformBoolPi Λ).prod (uniformBoolPi Λ)) =
      (((2 : ℝ) ^ Λ.card)⁻¹ * ((2 : ℝ) ^ Λ.card)⁻¹) *
        Real.exp (ampFreeLogZ 2 Λ (fun _ => β) (fun x => phi2Clamp (t x))) := by
  let E := internalEdgesSub Λ
  let J₁ : Sym2 Λ → ℝ := fun e => β * edgeValProd (fun x => phi2Clamp (t x)) e
  let J₂ : Sym2 Λ → ℝ := fun e => β * edgeValProd (fun x => Real.sqrt (1 - (phi2Clamp (t x)) ^ 2)) e
  have hfn : (fun p : (Λ → Bool) × (Λ → Bool) =>
      Real.exp (freeEdgeEnergy β Λ (fun x => circleSpinFromQuad (t x) (p.1 x) (p.2 x)))) =
      fun p => isingWeight E J₁ 0 p.1 * isingWeight E J₂ 0 p.2 := by
    funext p
    rw [freeEdgeEnergy_circleSpinFromQuad, Real.exp_add]
    rfl
  have hint : Integrable (fun p : (Λ → Bool) × (Λ → Bool) =>
      isingWeight E J₁ 0 p.1 * isingWeight E J₂ 0 p.2)
      ((uniformBoolPi Λ).prod (uniformBoolPi Λ)) :=
    continuous_of_discreteTopology.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hfn, integral_prod _ hint]
  have hinner : ∀ b₁ : Λ → Bool,
      ∫ b₂ : Λ → Bool, isingWeight E J₁ 0 b₁ * isingWeight E J₂ 0 b₂ ∂(uniformBoolPi Λ) =
        isingWeight E J₁ 0 b₁ * (((2 : ℝ) ^ Λ.card)⁻¹ * isingZ E J₂ 0) := by
    intro b₁
    rw [integral_const_mul, integral_uniformBoolPi_isingWeight, Fintype.card_coe]
  simp_rw [hinner]
  rw [integral_mul_const, integral_uniformBoolPi_isingWeight, Fintype.card_coe]
  have hexp : Real.exp (ampFreeLogZ 2 Λ (fun _ => β) (fun x => phi2Clamp (t x))) =
      isingZ E J₁ 0 * isingZ E J₂ 0 := by
    simp only [ampFreeLogZ, ↓reduceIte, Real.exp_add,
      Real.exp_log (isingZ_pos _ _ _), Real.exp_log (isingZ_pos _ _ _)]
    exact congrArg₂ (· * ·) (isingZ_congr_inst _ _ _ _ E J₁ 0) (isingZ_congr_inst _ _ _ _ E J₂ 0)
  rw [hexp]
  ring

private lemma integral_exp_freeEdgeEnergy_three {d : ℕ} (β : ℝ) (Λ : Finset (Site d)) (r : Λ → ℝ) :
    ∫ p : (Λ → Bool) × (Λ → ℝ),
        Real.exp (freeEdgeEnergy β Λ (fun x => sphereSpinFromSpin2 (r x) (p.1 x) (circleSpin (p.2 x))))
        ∂((uniformBoolPi Λ).prod (angleProdMeasure Λ)) =
      ((2 : ℝ) ^ Λ.card)⁻¹ *
        Real.exp (ampFreeLogZ 3 Λ (fun _ => β) (fun x => idClamp (r x))) := by
  let E := internalEdgesSub Λ
  let J₁ : Sym2 Λ → ℝ := fun e => β * edgeValProd (fun x => idClamp (r x)) e
  let J₂ : Sym2 Λ → ℝ := fun e => β * edgeValProd (fun x => Real.sqrt (1 - (idClamp (r x)) ^ 2)) e
  have hfn : (fun p : (Λ → Bool) × (Λ → ℝ) =>
      Real.exp (freeEdgeEnergy β Λ (fun x => sphereSpinFromSpin2 (r x) (p.1 x) (circleSpin (p.2 x))))) =
      fun p => isingWeight E J₁ 0 p.1 * Real.exp (planarEnergy E J₂ 0 0 p.2) := by
    funext p
    rw [freeEdgeEnergy_sphereSpinFromCyl, Real.exp_add]
    rfl
  have hcont_p : Continuous (fun p : (Λ → Bool) × (Λ → ℝ) =>
      Real.exp (freeEdgeEnergy β Λ (fun x => sphereSpinFromSpin2 (r x) (p.1 x) (circleSpin (p.2 x))))) := by
    refine Real.continuous_exp.comp ((continuous_freeEdgeEnergy β Λ).comp (continuous_pi fun x => ?_))
    have h1 : Continuous (fun p : (Λ → Bool) × (Λ → ℝ) => (r x, p.1 x)) :=
      continuous_const.prodMk ((continuous_apply x).comp continuous_fst)
    have h2 : Continuous (fun p : (Λ → Bool) × (Λ → ℝ) => circleSpin (p.2 x)) :=
      continuous_circleSpin.comp ((continuous_apply x).comp continuous_snd)
    exact continuous_sphereSpinFromSpin2.comp (h1.prodMk h2)
  have hbd : ∀ p : (Λ → Bool) × (Λ → ℝ),
      ‖Real.exp (freeEdgeEnergy β Λ (fun x => sphereSpinFromSpin2 (r x) (p.1 x) (circleSpin (p.2 x))))‖ ≤
        Real.exp (|β| * ((internalEdges Λ).card : ℝ)) := by
    intro p
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (abs_le.mp (abs_freeEdgeEnergy_le β Λ _)).2
  have hint : Integrable (fun p : (Λ → Bool) × (Λ → ℝ) =>
      isingWeight E J₁ 0 p.1 * Real.exp (planarEnergy E J₂ 0 0 p.2))
      ((uniformBoolPi Λ).prod (angleProdMeasure Λ)) := by
    rw [← hfn]
    exact Integrable.of_bound hcont_p.aestronglyMeasurable
      (Real.exp (|β| * ((internalEdges Λ).card : ℝ))) (Filter.Eventually.of_forall hbd)
  rw [hfn, integral_prod _ hint]
  have hinner : ∀ b : Λ → Bool,
      ∫ θ : Λ → ℝ, isingWeight E J₁ 0 b * Real.exp (planarEnergy E J₂ 0 0 θ) ∂(angleProdMeasure Λ) =
        isingWeight E J₁ 0 b * planarZ E J₂ 0 0 := by
    intro b
    rw [integral_const_mul]
    rfl
  simp_rw [hinner]
  rw [integral_mul_const, integral_uniformBoolPi_isingWeight, Fintype.card_coe]
  have hexp : Real.exp (ampFreeLogZ 3 Λ (fun _ => β) (fun x => idClamp (r x))) =
      isingZ E J₁ 0 * planarZ E J₂ 0 0 := by
    simp only [ampFreeLogZ, show ¬ (3 : ℕ) = 2 by decide, ↓reduceIte, Real.exp_add,
      Real.exp_log (isingZ_pos _ _ _), Real.exp_log (planarZ_pos _ _)]
    exact congrArg₂ (· * ·) (isingZ_congr_inst _ _ _ _ E J₁ 0) (planarZ_congr_inst _ _ E J₂ 0 0)
  rw [hexp]
  ring

private lemma integral_exp_freeEdgeEnergy_three_quad {d : ℕ} (β : ℝ) (Λ : Finset (Site d))
    (r u : Λ → ℝ) :
    ∫ p : (Λ → Bool) × (Λ → Bool) × (Λ → Bool),
        Real.exp (freeEdgeEnergy β Λ
          (fun x => sphereSpinFromSpin2 (r x) (p.1 x) (circleSpinFromQuad (u x) (p.2.1 x) (p.2.2 x))))
        ∂((uniformBoolPi Λ).prod ((uniformBoolPi Λ).prod (uniformBoolPi Λ))) =
      (((2 : ℝ) ^ Λ.card)⁻¹ * (((2 : ℝ) ^ Λ.card)⁻¹ * ((2 : ℝ) ^ Λ.card)⁻¹)) *
        isingZ (internalEdgesSub Λ) (fun e => β * edgeValProd (fun x => idClamp (r x)) e) 0 *
        Real.exp (ampFreeLogZ 2 Λ (radialCoupling β Λ r) (fun x => phi2Clamp (u x))) := by
  let E := internalEdgesSub Λ
  let J₀ : Sym2 Λ → ℝ := fun e => β * edgeValProd (fun x => idClamp (r x)) e
  let J₁ : Sym2 Λ → ℝ := fun e =>
    radialCoupling β Λ r (Sym2.map Subtype.val e) * edgeValProd (fun x => phi2Clamp (u x)) e
  let J₂ : Sym2 Λ → ℝ := fun e =>
    radialCoupling β Λ r (Sym2.map Subtype.val e) *
      edgeValProd (fun x => Real.sqrt (1 - (phi2Clamp (u x)) ^ 2)) e
  have hfn : (fun p : (Λ → Bool) × (Λ → Bool) × (Λ → Bool) =>
      Real.exp (freeEdgeEnergy β Λ
        (fun x => sphereSpinFromSpin2 (r x) (p.1 x) (circleSpinFromQuad (u x) (p.2.1 x) (p.2.2 x))))) =
      fun p => isingWeight E J₀ 0 p.1 * (isingWeight E J₁ 0 p.2.1 * isingWeight E J₂ 0 p.2.2) := by
    funext p
    rw [freeEdgeEnergy_sphereSpinFromQuad, Real.exp_add, Real.exp_add]
    rfl
  have hint : Integrable (fun p : (Λ → Bool) × (Λ → Bool) × (Λ → Bool) =>
      isingWeight E J₀ 0 p.1 * (isingWeight E J₁ 0 p.2.1 * isingWeight E J₂ 0 p.2.2))
      ((uniformBoolPi Λ).prod ((uniformBoolPi Λ).prod (uniformBoolPi Λ))) :=
    continuous_of_discreteTopology.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun q : (Λ → Bool) × (Λ → Bool) =>
      isingWeight E J₁ 0 q.1 * isingWeight E J₂ 0 q.2)
      ((uniformBoolPi Λ).prod (uniformBoolPi Λ)) :=
    continuous_of_discreteTopology.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hq_int : ∫ q : (Λ → Bool) × (Λ → Bool),
      isingWeight E J₁ 0 q.1 * isingWeight E J₂ 0 q.2 ∂((uniformBoolPi Λ).prod (uniformBoolPi Λ)) =
      (((2 : ℝ) ^ Λ.card)⁻¹ * ((2 : ℝ) ^ Λ.card)⁻¹) * (isingZ E J₁ 0 * isingZ E J₂ 0) := by
    rw [integral_prod _ hint2]
    have h1 : ∀ c₁ : Λ → Bool,
        ∫ c₂ : Λ → Bool, isingWeight E J₁ 0 c₁ * isingWeight E J₂ 0 c₂ ∂(uniformBoolPi Λ) =
          isingWeight E J₁ 0 c₁ * (((2 : ℝ) ^ Λ.card)⁻¹ * isingZ E J₂ 0) := by
      intro c₁
      rw [integral_const_mul, integral_uniformBoolPi_isingWeight, Fintype.card_coe]
    simp_rw [h1]
    rw [integral_mul_const, integral_uniformBoolPi_isingWeight, Fintype.card_coe]
    ring
  rw [hfn, integral_prod _ hint]
  have houter : ∀ b : Λ → Bool,
      ∫ q : (Λ → Bool) × (Λ → Bool),
        isingWeight E J₀ 0 b * (isingWeight E J₁ 0 q.1 * isingWeight E J₂ 0 q.2)
        ∂((uniformBoolPi Λ).prod (uniformBoolPi Λ)) =
        isingWeight E J₀ 0 b *
          ((((2 : ℝ) ^ Λ.card)⁻¹ * ((2 : ℝ) ^ Λ.card)⁻¹) * (isingZ E J₁ 0 * isingZ E J₂ 0)) := by
    intro b
    rw [integral_const_mul, hq_int]
  simp_rw [houter]
  rw [integral_mul_const, integral_uniformBoolPi_isingWeight, Fintype.card_coe]
  have hexp : Real.exp (ampFreeLogZ 2 Λ (radialCoupling β Λ r) (fun x => phi2Clamp (u x))) =
      isingZ E J₁ 0 * isingZ E J₂ 0 := by
    simp only [ampFreeLogZ, ↓reduceIte, Real.exp_add,
      Real.exp_log (isingZ_pos _ _ _), Real.exp_log (isingZ_pos _ _ _)]
    exact congrArg₂ (· * ·) (isingZ_congr_inst _ _ _ _ E J₁ 0) (isingZ_congr_inst _ _ _ _ E J₂ 0)
  rw [hexp]
  ring

private def ramp (a x : ℝ) : ℝ := max 0 (min 1 ((x - a) / a))

private lemma continuous_ramp (a : ℝ) : Continuous (ramp a) :=
  continuous_const.max (continuous_const.min ((continuous_id.sub continuous_const).div_const a))

private lemma ramp_nonneg (a x : ℝ) : 0 ≤ ramp a x := le_max_left _ _

private lemma ramp_le_one (a x : ℝ) : ramp a x ≤ 1 := max_le zero_le_one (min_le_left _ _)

private lemma ramp_eq_zero_of_le {a x : ℝ} (ha : 0 < a) (hx : x ≤ a) : ramp a x = 0 := by
  unfold ramp
  have hle : (x - a) / a ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le
  exact max_eq_left (le_trans (min_le_right _ _) hle)

private lemma ramp_eq_one_of_ge {a x : ℝ} (ha : 0 < a) (hx : 2 * a ≤ x) : ramp a x = 1 := by
  unfold ramp
  have hge : 1 ≤ (x - a) / a := by
    rw [one_le_div ha]; linarith
  rw [min_eq_left hge, max_eq_right zero_le_one]

private lemma prod_map_right {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {g : β → γ} (hg : Measurable g) :
    μ.prod (ν.map g) = (μ.prod ν).map (fun p => (p.1, g p.2)) := by
  haveI : IsProbabilityMeasure (ν.map g) := isProb_map hg
  apply Measure.prod_eq
  intro s t hs ht
  have hgm : Measurable (fun p : α × β => (p.1, g p.2)) :=
    measurable_fst.prodMk (hg.comp measurable_snd)
  rw [Measure.map_apply hgm (hs.prod ht)]
  have hpre : (fun p : α × β => (p.1, g p.2)) ⁻¹' (s ×ˢ t) = s ×ˢ (g ⁻¹' t) := by
    ext ⟨a, b⟩; simp
  rw [hpre, Measure.prod_prod, Measure.map_apply hg ht]

/-! ### Single-site spin measure factorizations (`S¹` quadrant folding & `S²` Archimedes hat-box) -/

private lemma lintegral_Ioo_affine (g : ℝ → ℝ≥0∞) (hg : Measurable g) (c s : ℝ) (hs : s ≠ 0) :
    ∫⁻ θ in (fun t : ℝ => c + s * t) '' Set.Ioo (0 : ℝ) 1, g θ ∂volume =
      ENNReal.ofReal |s| * ∫⁻ t, g (c + s * t) ∂uniformIcc01 := by
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun t : ℝ => c + s * t) s (Set.Ioo 0 1) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => c + s * t) (0 + s * 1) t :=
      (hasDerivAt_const t c).add ((hasDerivAt_id t).const_mul s)
    simpa using h1.hasDerivWithinAt
  have hinj : Set.InjOn (fun t : ℝ => c + s * t) (Set.Ioo (0 : ℝ) 1) := by
    intro x _ y _ hxy
    exact mul_left_cancel₀ hs (by linarith)
  have hgm : Measurable (fun t : ℝ => g (c + s * t)) :=
    hg.comp (measurable_const.add (measurable_const.mul measurable_id))
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj g,
    lintegral_const_mul _ hgm]
  congr 1
  rw [uniformIcc01, Measure.restrict_congr_set Ioo_ae_eq_Icc]

private lemma uniformSpin_two_eq_map_quad :
    uniformSpin 2 =
      ((uniformIcc01.prod uniformBool).prod uniformBool).map
        (fun p => circleSpinFromQuad p.1.1 p.1.2 p.2) := by
  set p : ℝ := Real.pi / 2
  have hpi : 0 < Real.pi := Real.pi_pos
  have hp : 0 < p := by positivity
  have hp0 : p ≠ 0 := ne_of_gt hp
  have hnp0 : -p ≠ 0 := neg_ne_zero.mpr hp0
  have himg1 : (fun t : ℝ => p + (-p) * t) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 p := by
    ext x
    simp only [Set.mem_image, Set.mem_Ioo]
    constructor
    · rintro ⟨t, ⟨h0, h1⟩, rfl⟩; exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨h0, h1⟩
      refine ⟨(p - x) / p, ⟨div_pos (by linarith) hp, (div_lt_one hp).mpr (by linarith)⟩, ?_⟩
      field_simp; ring
  have himg2 : (fun t : ℝ => p + p * t) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo p Real.pi := by
    ext x
    simp only [Set.mem_image, Set.mem_Ioo]
    constructor
    · rintro ⟨t, ⟨h0, h1⟩, rfl⟩; exact ⟨by nlinarith, by simp only [p]; nlinarith [hpi]⟩
    · rintro ⟨h0, h1⟩
      refine ⟨(x - p) / p, ⟨div_pos (by linarith) hp, (div_lt_one hp).mpr (by simp only [p] at *; linarith)⟩, ?_⟩
      field_simp; ring
  have himg3 : (fun t : ℝ => 3 * p + (-p) * t) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo Real.pi (3 * p) := by
    ext x
    simp only [Set.mem_image, Set.mem_Ioo]
    constructor
    · rintro ⟨t, ⟨h0, h1⟩, rfl⟩; exact ⟨by simp only [p]; nlinarith [hpi], by nlinarith⟩
    · rintro ⟨h0, h1⟩
      refine ⟨(3 * p - x) / p, ⟨div_pos (by linarith) hp, (div_lt_one hp).mpr (by simp only [p] at *; linarith)⟩, ?_⟩
      field_simp; ring
  have himg4 : (fun t : ℝ => 3 * p + p * t) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (3 * p) (2 * Real.pi) := by
    ext x
    simp only [Set.mem_image, Set.mem_Ioo]
    constructor
    · rintro ⟨t, ⟨h0, h1⟩, rfl⟩; exact ⟨by nlinarith, by simp only [p]; nlinarith [hpi]⟩
    · rintro ⟨h0, h1⟩
      refine ⟨(x - 3 * p) / p, ⟨div_pos (by linarith) hp, (div_lt_one hp).mpr (by simp only [p] at *; linarith)⟩, ?_⟩
      field_simp; ring
  have hq_tt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      circleSpin (p + (-p) * t) = circleSpinFromQuad t true true := by
    intro t ht
    apply Subtype.ext; ext i; fin_cases i
    · change Real.cos (p + (-p) * t) = isingSpin true * phi2Clamp t
      rw [show p + (-p) * t = Real.pi / 2 - p * t by simp only [p]; ring,
        Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp [isingSpin, phi2Clamp, idClamp_eq_of_mem ht.1 ht.2, p]
    · change Real.sin (p + (-p) * t) = isingSpin true * Real.sqrt (1 - (phi2Clamp t) ^ 2)
      rw [sqrt_one_sub_phi2Clamp_sq,
        show p + (-p) * t = Real.pi / 2 - p * t by simp only [p]; ring,
        Real.sin_sub, Real.sin_pi_div_two, Real.cos_pi_div_two]
      simp [isingSpin, idClamp_eq_of_mem ht.1 ht.2, p]
  have hq_ft : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      circleSpin (p + p * t) = circleSpinFromQuad t false true := by
    intro t ht
    apply Subtype.ext; ext i; fin_cases i
    · change Real.cos (p + p * t) = isingSpin false * phi2Clamp t
      rw [show p + p * t = Real.pi / 2 + p * t by rfl,
        Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp [isingSpin, phi2Clamp, idClamp_eq_of_mem ht.1 ht.2, p]
    · change Real.sin (p + p * t) = isingSpin true * Real.sqrt (1 - (phi2Clamp t) ^ 2)
      rw [sqrt_one_sub_phi2Clamp_sq, show p + p * t = Real.pi / 2 + p * t by rfl,
        Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]
      simp [isingSpin, idClamp_eq_of_mem ht.1 ht.2, p]
  have hq_ff : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      circleSpin (3 * p + (-p) * t) = circleSpinFromQuad t false false := by
    intro t ht
    apply Subtype.ext; ext i; fin_cases i
    · change Real.cos (3 * p + (-p) * t) = isingSpin false * phi2Clamp t
      rw [show 3 * p + (-p) * t = (Real.pi / 2 - p * t) + Real.pi by simp only [p]; ring,
        Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_sub, Real.cos_pi_div_two,
        Real.sin_pi_div_two]
      simp [isingSpin, phi2Clamp, idClamp_eq_of_mem ht.1 ht.2, p]
    · change Real.sin (3 * p + (-p) * t) = isingSpin false * Real.sqrt (1 - (phi2Clamp t) ^ 2)
      rw [sqrt_one_sub_phi2Clamp_sq,
        show 3 * p + (-p) * t = (Real.pi / 2 - p * t) + Real.pi by simp only [p]; ring,
        Real.sin_add, Real.cos_pi, Real.sin_pi, Real.sin_sub, Real.sin_pi_div_two,
        Real.cos_pi_div_two]
      simp [isingSpin, idClamp_eq_of_mem ht.1 ht.2, p]
  have hq_tf : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      circleSpin (3 * p + p * t) = circleSpinFromQuad t true false := by
    intro t ht
    apply Subtype.ext; ext i; fin_cases i
    · change Real.cos (3 * p + p * t) = isingSpin true * phi2Clamp t
      rw [show 3 * p + p * t = (Real.pi / 2 + p * t) + Real.pi by simp only [p]; ring,
        Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_add, Real.cos_pi_div_two,
        Real.sin_pi_div_two]
      simp [isingSpin, phi2Clamp, idClamp_eq_of_mem ht.1 ht.2, p]
    · change Real.sin (3 * p + p * t) = isingSpin false * Real.sqrt (1 - (phi2Clamp t) ^ 2)
      rw [sqrt_one_sub_phi2Clamp_sq,
        show 3 * p + p * t = (Real.pi / 2 + p * t) + Real.pi by simp only [p]; ring,
        Real.sin_add, Real.cos_pi, Real.sin_pi, Real.sin_add, Real.sin_pi_div_two,
        Real.cos_pi_div_two]
      simp [isingSpin, idClamp_eq_of_mem ht.1 ht.2, p]
  let I₁ : Set ℝ := Set.Ioo 0 p
  let I₂ : Set ℝ := Set.Ioo p Real.pi
  let I₃ : Set ℝ := Set.Ioo Real.pi (3 * p)
  let I₄ : Set ℝ := Set.Ioo (3 * p) (2 * Real.pi)
  let U : Set ℝ := ((I₁ ∪ I₂) ∪ I₃) ∪ I₄
  have hdisj12 : Disjoint I₁ I₂ :=
    Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.2, h2.1]
  have hdisj123 : Disjoint (I₁ ∪ I₂) I₃ :=
    Set.disjoint_left.mpr fun x h1 h2 => by
      rcases h1 with h1 | h1 <;>
        linarith [h1.2, h2.1, show p < Real.pi by simp only [p]; linarith [hpi]]
  have hdisj1234 : Disjoint ((I₁ ∪ I₂) ∪ I₃) I₄ :=
    Set.disjoint_left.mpr fun x h1 h2 => by
      rcases h1 with (h1 | h1) | h1 <;>
        linarith [h1.2, h2.1, show p < Real.pi by simp only [p]; linarith [hpi],
          show Real.pi < 3 * p by simp only [p]; linarith [hpi]]
  have hae_set : Set.Icc (0 : ℝ) (2 * Real.pi) =ᵐ[volume] U := by
    refine ae_eq_set.mpr ⟨?_, ?_⟩
    · have hsub : Set.Icc (0 : ℝ) (2 * Real.pi) \ U ⊆
          ({0} : Set ℝ) ∪ ({p} ∪ ({Real.pi} ∪ ({3 * p} ∪ {2 * Real.pi}))) := by
        intro x ⟨⟨hx0, hx2pi⟩, hnot⟩
        simp only [U, I₁, I₂, I₃, I₄, Set.mem_union, Set.mem_Ioo, not_or, not_and_or, not_lt] at hnot
        rcases hnot with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
        by_cases e0 : x = 0
        · exact Or.inl e0
        by_cases ep : x = p
        · exact Or.inr (Or.inl ep)
        by_cases epi : x = Real.pi
        · exact Or.inr (Or.inr (Or.inl epi))
        by_cases e3p : x = 3 * p
        · exact Or.inr (Or.inr (Or.inr (Or.inl e3p)))
        by_cases e2pi : x = 2 * Real.pi
        · exact Or.inr (Or.inr (Or.inr (Or.inr e2pi)))
        exfalso
        have h0' : 0 < x := lt_of_le_of_ne hx0 (Ne.symm e0)
        have h1' : p ≤ x := h1.resolve_left (not_le.mpr h0')
        have hp' : p < x := lt_of_le_of_ne h1' (Ne.symm ep)
        have h2' : Real.pi ≤ x := h2.resolve_left (not_le.mpr hp')
        have hpi' : Real.pi < x := lt_of_le_of_ne h2' (Ne.symm epi)
        have h3' : 3 * p ≤ x := h3.resolve_left (not_le.mpr hpi')
        have h3p' : 3 * p < x := lt_of_le_of_ne h3' (Ne.symm e3p)
        have h4' : 2 * Real.pi ≤ x := h4.resolve_left (not_le.mpr h3p')
        exact e2pi (le_antisymm hx2pi h4')
      exact measure_mono_null hsub (measure_union_null Real.volume_singleton
        (measure_union_null Real.volume_singleton
          (measure_union_null Real.volume_singleton
            (measure_union_null Real.volume_singleton Real.volume_singleton))))
    · have hempty : U \ Set.Icc (0 : ℝ) (2 * Real.pi) = ∅ := by
        rw [Set.diff_eq_empty]
        intro x hx
        simp only [U, I₁, I₂, I₃, I₄, Set.mem_union, Set.mem_Ioo] at hx
        rcases hx with (((h | h) | h) | h) <;> constructor <;>
          linarith [h.1, h.2, hp, hpi, show p = Real.pi / 2 from rfl]
      rw [hempty, measure_empty]
  have hconst : (ENNReal.ofReal (2 * Real.pi))⁻¹ * ENNReal.ofReal p =
      (2⁻¹ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) := by
    have h2pi : 0 < 2 * Real.pi := by positivity
    have h4 : p = (2 * Real.pi) * ((2 : ℝ)⁻¹ * (2 : ℝ)⁻¹) := by simp only [p]; ring
    rw [h4, ENNReal.ofReal_mul h2pi.le, ← mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr h2pi).ne' ENNReal.ofReal_ne_top, one_mul,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num),
      ENNReal.ofReal_ofNat]
  rw [uniformSpin_two_eq_map_circleAngleLaw]
  ext A hA
  set g : ℝ → ℝ≥0∞ := (circleSpin ⁻¹' A).indicator (fun _ => (1 : ℝ≥0∞))
  have hg_meas : Measurable g := measurable_const.indicator (continuous_circleSpin.measurable hA)
  set F : (ℝ × Bool) × Bool → ℝ≥0∞ :=
    fun q => A.indicator (fun _ : Spin 2 => (1 : ℝ≥0∞)) (circleSpinFromQuad q.1.1 q.1.2 q.2)
  have hF_meas : Measurable F :=
    (measurable_const.indicator hA).comp continuous_circleSpinFromQuad.measurable
  have hcongr : ∀ (f : ℝ → ℝ) (b₁ b₂ : Bool),
      (∀ t ∈ Set.Icc (0 : ℝ) 1, circleSpin (f t) = circleSpinFromQuad t b₁ b₂) →
      ∫⁻ t, g (f t) ∂uniformIcc01 = ∫⁻ t, F ((t, b₁), b₂) ∂uniformIcc01 := by
    intro f b₁ b₂ hf
    rw [uniformIcc01, ← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc]
    congr 1; funext t
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · simp only [Set.indicator, ht, ↓reduceIte, g, F, Set.mem_preimage, hf t ht]
    · simp only [Set.indicator, ht, ↓reduceIte]
  have hL : (circleAngleLaw.map circleSpin) A =
      (2⁻¹ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) *
        (((∫⁻ t, F ((t, true), true) ∂uniformIcc01 + ∫⁻ t, F ((t, false), true) ∂uniformIcc01) +
          ∫⁻ t, F ((t, false), false) ∂uniformIcc01) +
          ∫⁻ t, F ((t, true), false) ∂uniformIcc01) := by
    rw [Measure.map_apply continuous_circleSpin.measurable hA, circleAngleLaw,
      Measure.smul_apply, smul_eq_mul, Measure.restrict_congr_set hae_set,
      ← one_mul ((volume.restrict U) (circleSpin ⁻¹' A)), ← setLIntegral_const,
      ← lintegral_indicator (continuous_circleSpin.measurable hA)]
    change (ENNReal.ofReal (2 * Real.pi))⁻¹ * ∫⁻ θ in U, g θ ∂volume = _
    rw [lintegral_union measurableSet_Ioo hdisj1234,
      lintegral_union measurableSet_Ioo hdisj123,
      lintegral_union measurableSet_Ioo hdisj12]
    dsimp only [I₁, I₂, I₃, I₄]
    rw [← himg1, ← himg2, ← himg3, ← himg4,
      lintegral_Ioo_affine g hg_meas p (-p) hnp0,
      lintegral_Ioo_affine g hg_meas p p hp0,
      lintegral_Ioo_affine g hg_meas (3 * p) (-p) hnp0,
      lintegral_Ioo_affine g hg_meas (3 * p) p hp0,
      abs_neg, abs_of_pos hp,
      hcongr _ true true hq_tt, hcongr _ false true hq_ft,
      hcongr _ false false hq_ff, hcongr _ true false hq_tf,
      ← mul_add, ← mul_add, ← mul_add, ← mul_assoc, hconst]
  have hR : (((uniformIcc01.prod uniformBool).prod uniformBool).map
      (fun q => circleSpinFromQuad q.1.1 q.1.2 q.2)) A =
      (2⁻¹ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) *
        (((∫⁻ t, F ((t, true), true) ∂uniformIcc01 + ∫⁻ t, F ((t, false), true) ∂uniformIcc01) +
          ∫⁻ t, F ((t, false), false) ∂uniformIcc01) +
          ∫⁻ t, F ((t, true), false) ∂uniformIcc01) := by
    rw [Measure.map_apply continuous_circleSpinFromQuad.measurable hA,
      ← one_mul (((uniformIcc01.prod uniformBool).prod uniformBool) _),
      ← setLIntegral_const, ← lintegral_indicator (continuous_circleSpinFromQuad.measurable hA)]
    have hind : ((fun q : (ℝ × Bool) × Bool => circleSpinFromQuad q.1.1 q.1.2 q.2) ⁻¹' A).indicator
        (fun _ => (1 : ℝ≥0∞)) = F := by
      funext q; by_cases hq : circleSpinFromQuad q.1.1 q.1.2 q.2 ∈ A <;> simp [Set.indicator, F, hq]
    rw [hind, lintegral_prod _ hF_meas.aemeasurable]
    simp_rw [lintegral_uniformBool]
    have hF_f : Measurable (fun x : ℝ × Bool => F (x, false)) :=
      hF_meas.comp (measurable_id.prodMk measurable_const)
    have hF_t : Measurable (fun x : ℝ × Bool => F (x, true)) :=
      hF_meas.comp (measurable_id.prodMk measurable_const)
    have hF_ft_m : Measurable (fun x : ℝ × Bool =>
        (2⁻¹ : ℝ≥0∞) * F (x, false) + (2⁻¹ : ℝ≥0∞) * F (x, true)) :=
      (measurable_const.mul hF_f).add (measurable_const.mul hF_t)
    rw [lintegral_prod _ hF_ft_m.aemeasurable]
    simp_rw [lintegral_uniformBool]
    have h1 : Measurable (fun t : ℝ => F ((t, false), false)) :=
      hF_f.comp (measurable_id.prodMk measurable_const)
    have h2 : Measurable (fun t : ℝ => F ((t, false), true)) :=
      hF_t.comp (measurable_id.prodMk measurable_const)
    have h3 : Measurable (fun t : ℝ => F ((t, true), false)) :=
      hF_f.comp (measurable_id.prodMk measurable_const)
    have h4 : Measurable (fun t : ℝ => F ((t, true), true)) :=
      hF_t.comp (measurable_id.prodMk measurable_const)
    have h1m : Measurable (fun t : ℝ => (2⁻¹ : ℝ≥0∞) * F ((t, false), false)) :=
      measurable_const.mul h1
    have h3m : Measurable (fun t : ℝ => (2⁻¹ : ℝ≥0∞) * F ((t, true), false)) :=
      measurable_const.mul h3
    have h12m : Measurable (fun t : ℝ =>
        (2⁻¹ : ℝ≥0∞) * F ((t, false), false) + (2⁻¹ : ℝ≥0∞) * F ((t, false), true)) :=
      h1m.add (measurable_const.mul h2)
    have h34m : Measurable (fun t : ℝ =>
        (2⁻¹ : ℝ≥0∞) * F ((t, true), false) + (2⁻¹ : ℝ≥0∞) * F ((t, true), true)) :=
      h3m.add (measurable_const.mul h4)
    have hL1m : Measurable (fun t : ℝ =>
        (2⁻¹ : ℝ≥0∞) * ((2⁻¹ : ℝ≥0∞) * F ((t, false), false) +
          (2⁻¹ : ℝ≥0∞) * F ((t, false), true))) :=
      measurable_const.mul h12m
    rw [lintegral_add_left hL1m,
      lintegral_const_mul _ h12m, lintegral_const_mul _ h34m,
      lintegral_add_left h1m, lintegral_add_left h3m,
      lintegral_const_mul _ h1, lintegral_const_mul _ h2,
      lintegral_const_mul _ h3, lintegral_const_mul _ h4]
    simp only [mul_add, ← mul_assoc]
    ac_rfl
  rw [hL, hR]

private lemma lintegral_mul_left_real (g : ℝ → ℝ≥0∞) (hg : Measurable g) {r : ℝ} (hr : 0 < r) :
    ∫⁻ y, g y ∂volume = ENNReal.ofReal r * ∫⁻ x, g (r * x) ∂volume := by
  have hderiv : ∀ x ∈ (Set.univ : Set ℝ), HasDerivWithinAt (fun x : ℝ => r * x) r Set.univ x := by
    intro x _
    simpa using (hasDerivAt_id x).const_mul r
  have hinj : Set.InjOn (fun x : ℝ => r * x) Set.univ := by
    intro x _ y _ hxy
    exact mul_left_cancel₀ hr.ne' hxy
  have himg : (fun x : ℝ => r * x) '' (Set.univ : Set ℝ) = Set.univ := by
    ext y
    simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
    exact ⟨r⁻¹ * y, by field_simp [hr.ne']⟩
  have hgm : Measurable (fun x : ℝ => g (r * x)) := hg.comp (measurable_const.mul measurable_id)
  calc ∫⁻ y, g y ∂volume
      = ∫⁻ y in (fun x : ℝ => r * x) '' Set.univ, g y ∂volume := by rw [himg, Measure.restrict_univ]
    _ = ∫⁻ x in Set.univ, ENNReal.ofReal |r| * g (r * x) ∂volume :=
        lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ hderiv hinj g
    _ = ENNReal.ofReal r * ∫⁻ x, g (r * x) ∂volume := by
        rw [Measure.restrict_univ, abs_of_pos hr, lintegral_const_mul _ hgm]

private lemma lintegral_fin2_eq_iterated (g : (Fin 2 → ℝ) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x : Fin 2 → ℝ, g x ∂volume =
      ∫⁻ a : ℝ, ∫⁻ b : ℝ, g (fun i : Fin 2 => if i = 0 then a else b) ∂volume ∂volume := by
  let e2 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0
  have hmp2 := measurePreserving_piFinSuccAbove (fun _ : Fin 2 => (volume : Measure ℝ)) 0
  let e1 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 1 => ℝ) 0
  have hmp1 := measurePreserving_piFinSuccAbove (fun _ : Fin 1 => (volume : Measure ℝ)) 0
  have h0univ : (Measure.pi fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = 1 := by
    simp [Measure.pi_univ]
  have hge2 : Measurable (fun p : ℝ × (Fin 1 → ℝ) => g (e2.symm p)) := hg.comp e2.symm.measurable
  change ∫⁻ x : Fin 2 → ℝ, g x ∂(Measure.pi fun _ : Fin 2 => (volume : Measure ℝ)) = _
  rw [← hmp2.symm.map_eq, lintegral_map hg e2.symm.measurable, lintegral_prod _ hge2.aemeasurable]
  congr 1; funext a
  have hga : Measurable (fun u : Fin 1 → ℝ => g (e2.symm (a, u))) :=
    hge2.comp (measurable_const.prodMk measurable_id)
  have hge1 : Measurable (fun q : ℝ × (Fin 0 → ℝ) => g (e2.symm (a, e1.symm q))) :=
    hga.comp e1.symm.measurable
  rw [← hmp1.symm.map_eq, lintegral_map hga e1.symm.measurable, lintegral_prod _ hge1.aemeasurable]
  congr 1; funext b
  have hval : ∀ q : Fin 0 → ℝ,
      e2.symm (a, e1.symm (b, q)) = fun i : Fin 2 => if i = 0 then a else b := by
    intro q
    ext i
    fin_cases i
    · change e2.symm (a, e1.symm (b, q)) 0 = a
      simp [e2]
    · change e2.symm (a, e1.symm (b, q)) (Fin.succ 0) = b
      rw [show (Fin.succ (0 : Fin 1) : Fin 2) = Fin.succAbove 0 0 from
        (congrFun Fin.succAbove_zero 0).symm]
      simp [e2, e1]
  simp_rw [hval]
  rw [lintegral_const, h0univ, mul_one]

private lemma volume_vec2_preimage_inv_smul {S : Set (Vec 2)} (hS : MeasurableSet S)
    {r : ℝ} (hr : 0 < r) :
    (volume : Measure (Vec 2)) ((fun y : Vec 2 => r⁻¹ • y) ⁻¹' S) =
      ENNReal.ofReal (r ^ 2) * (volume : Measure (Vec 2)) S := by
  have hmap : (volume : Measure (Fin 2 → ℝ)).map (EuclideanSpace.equiv (Fin 2) ℝ).symm =
      (volume : Measure (Vec 2)) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm.map_eq
  have htoVec_m : Measurable ((EuclideanSpace.equiv (Fin 2) ℝ).symm : (Fin 2 → ℝ) → Vec 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.measurable
  have hsmul_m : Measurable (fun y : Vec 2 => r⁻¹ • y) :=
    (continuous_const_smul r⁻¹).measurable
  let h : (Fin 2 → ℝ) → ℝ≥0∞ :=
    fun x => S.indicator (fun _ => (1 : ℝ≥0∞)) ((EuclideanSpace.equiv (Fin 2) ℝ).symm x)
  have hh_m : Measurable h := (measurable_const.indicator hS).comp htoVec_m
  have hcomp_eq : ∀ x : Fin 2 → ℝ,
      ((fun y : Vec 2 => r⁻¹ • y) ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞))
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm x) = h (fun i => r⁻¹ * x i) := by
    intro x
    have hsm : r⁻¹ • (EuclideanSpace.equiv (Fin 2) ℝ).symm x =
        (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i => r⁻¹ * x i) := by
      ext i; rfl
    by_cases hx : r⁻¹ • (EuclideanSpace.equiv (Fin 2) ℝ).symm x ∈ S
    · have hx' : (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i => r⁻¹ * x i) ∈ S := by rwa [← hsm]
      simp only [Set.indicator, Set.mem_preimage, h, hx, hx', ↓reduceIte]
    · have hx' : (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i => r⁻¹ * x i) ∉ S := by rwa [← hsm]
      simp only [Set.indicator, Set.mem_preimage, h, hx, hx', ↓reduceIte]
  have hscale : ∫⁻ x : Fin 2 → ℝ, h (fun i => r⁻¹ * x i) ∂volume =
      ENNReal.ofReal (r ^ 2) * ∫⁻ x : Fin 2 → ℝ, h x ∂volume := by
    have hh_sc : Measurable (fun x : Fin 2 → ℝ => h (fun i => r⁻¹ * x i)) :=
      hh_m.comp (measurable_pi_iff.mpr fun i => measurable_const.mul (measurable_pi_apply i))
    rw [lintegral_fin2_eq_iterated _ hh_sc, lintegral_fin2_eq_iterated h hh_m]
    have hpair : Measurable (fun p : ℝ × ℝ => h (fun i : Fin 2 => r⁻¹ * (if i = 0 then p.1 else p.2))) :=
      hh_m.comp (measurable_pi_iff.mpr fun i => by
        by_cases hi : i = 0
        · simp only [hi, ↓reduceIte]; exact measurable_const.mul measurable_fst
        · simp only [hi, ↓reduceIte]; exact measurable_const.mul measurable_snd)
    have hG_m : Measurable (fun a : ℝ =>
        ∫⁻ b : ℝ, h (fun i : Fin 2 => r⁻¹ * (if i = 0 then a else b)) ∂volume) :=
      hpair.lintegral_prod_right'
    rw [lintegral_mul_left_real _ hG_m hr]
    have hinner : ∀ a : ℝ,
        ∫⁻ b : ℝ, h (fun i : Fin 2 => r⁻¹ * (if i = 0 then r * a else b)) ∂volume =
          ENNReal.ofReal r * ∫⁻ b : ℝ, h (fun i : Fin 2 => if i = 0 then a else b) ∂volume := by
      intro a
      have hba : Measurable (fun b : ℝ =>
          h (fun i : Fin 2 => r⁻¹ * (if i = 0 then r * a else b))) :=
        hpair.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_mul_left_real _ hba hr]
      congr 1; congr 1; funext b
      congr 1; ext i; fin_cases i <;> simp [inv_mul_cancel_left₀ hr.ne']
    simp_rw [hinner]
    have hpair0 : Measurable (fun p : ℝ × ℝ => h (fun i : Fin 2 => if i = 0 then p.1 else p.2)) :=
      hh_m.comp (measurable_pi_iff.mpr fun i => by
        by_cases hi : i = 0
        · simp only [hi, ↓reduceIte]; exact measurable_fst
        · simp only [hi, ↓reduceIte]; exact measurable_snd)
    have hG0_m : Measurable (fun a : ℝ =>
        ∫⁻ b : ℝ, h (fun i : Fin 2 => if i = 0 then a else b) ∂volume) :=
      hpair0.lintegral_prod_right'
    rw [lintegral_const_mul _ hG0_m, ← mul_assoc, ← ENNReal.ofReal_mul hr.le, ← sq]
  calc (volume : Measure (Vec 2)) ((fun y : Vec 2 => r⁻¹ • y) ⁻¹' S)
      = ∫⁻ y : Vec 2, ((fun y : Vec 2 => r⁻¹ • y) ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞)) y ∂volume := by
        rw [lintegral_indicator (hsmul_m hS), setLIntegral_const, one_mul]
    _ = ∫⁻ x : Fin 2 → ℝ, ((fun y : Vec 2 => r⁻¹ • y) ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞))
          ((EuclideanSpace.equiv (Fin 2) ℝ).symm x) ∂volume := by
        rw [← hmap, lintegral_map (measurable_const.indicator (hsmul_m hS)) htoVec_m]
    _ = ∫⁻ x : Fin 2 → ℝ, h (fun i => r⁻¹ * x i) ∂volume :=
        lintegral_congr hcomp_eq
    _ = ENNReal.ofReal (r ^ 2) * ∫⁻ x : Fin 2 → ℝ, h x ∂volume := hscale
    _ = ENNReal.ofReal (r ^ 2) * ∫⁻ y : Vec 2, S.indicator (fun _ => (1 : ℝ≥0∞)) y ∂volume := by
        congr 1
        rw [← hmap, lintegral_map (measurable_const.indicator hS) htoVec_m]
    _ = ENNReal.ofReal (r ^ 2) * (volume : Measure (Vec 2)) S := by
        rw [lintegral_indicator hS, setLIntegral_const, one_mul]

private def normSpin2 (y : Vec 2) : Spin 2 :=
  if hy : y = 0 then stdBasisSpin (0 : Fin 2)
  else ⟨‖y‖⁻¹ • y, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hy)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]⟩

private lemma measurable_normSpin2 : Measurable normSpin2 := by
  have hval : Measurable (fun y : Vec 2 => (normSpin2 y : Vec 2)) := by
    have hfun : (fun y : Vec 2 => (normSpin2 y : Vec 2)) =
        ({y : Vec 2 | y = 0}).piecewise (fun _ => (stdBasisSpin (0 : Fin 2) : Vec 2))
          (fun y => ‖y‖⁻¹ • y) := by
      funext y
      by_cases hy : y = 0 <;> simp [Set.piecewise, normSpin2, hy]
    rw [hfun]
    exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
      ((continuous_norm.measurable.inv).smul measurable_id)
  exact hval.subtype_mk

private lemma normSpin2_smul_pos {y : Vec 2} (hy : y ≠ 0) {r : ℝ} (hr : 0 < r) :
    normSpin2 (r • y) = normSpin2 y := by
  have hry : r • y ≠ 0 := smul_ne_zero hr.ne' hy
  apply Subtype.ext
  simp only [normSpin2, hy, hry, ↓reduceDIte]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, smul_smul, mul_inv]
  congr 1
  field_simp [hr.ne']

private lemma volume_annulus_vec2 {B : Set (Spin 2)} (hB : MeasurableSet B)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂) :
    (volume : Measure (Vec 2)) {y : Vec 2 | y ≠ 0 ∧ r₁ < ‖y‖ ∧ ‖y‖ < r₂ ∧ normSpin2 y ∈ B} =
      ENNReal.ofReal ((r₂ ^ 2 - r₁ ^ 2) / 2) * (volume : Measure (Vec 2)).toSphere B := by
  set σ : ℝ≥0∞ := (volume : Measure (Vec 2)).toSphere B
  have hσ_nt : σ ≠ ∞ := measure_ne_top _ B
  let S : ℝ → Set (Vec 2) := fun r => {y : Vec 2 | y ≠ 0 ∧ ‖y‖ < r ∧ normSpin2 y ∈ B}
  let S_le : ℝ → Set (Vec 2) := fun r => {y : Vec 2 | y ≠ 0 ∧ ‖y‖ ≤ r ∧ normSpin2 y ∈ B}
  have hS_m : ∀ r : ℝ, MeasurableSet (S r) := fun r =>
    (measurableSet_singleton (0 : Vec 2)).compl.inter
      ((measurableSet_lt continuous_norm.measurable measurable_const).inter (measurable_normSpin2 hB))
  have hSle_m : ∀ r : ℝ, MeasurableSet (S_le r) := fun r =>
    (measurableSet_singleton (0 : Vec 2)).compl.inter
      ((measurableSet_le continuous_norm.measurable measurable_const).inter (measurable_normSpin2 hB))
  have hS1_eq : S 1 = Set.Ioo (0 : ℝ) 1 • (Subtype.val '' B) := by
    ext y
    simp only [S, Set.mem_setOf_eq, Set.mem_smul, Set.mem_Ioo, Set.mem_image]
    constructor
    · rintro ⟨hy, hlt, hmem⟩
      refine ⟨‖y‖, ⟨norm_pos_iff.mpr hy, hlt⟩, (normSpin2 y : Vec 2), ⟨normSpin2 y, hmem, rfl⟩, ?_⟩
      simp only [normSpin2, hy, ↓reduceDIte, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy), one_smul]
    · rintro ⟨t, ⟨ht0, ht1⟩, _, ⟨w, hwB, rfl⟩, rfl⟩
      have hwn : ‖(w : Vec 2)‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
      have hnorm : ‖t • (w : Vec 2)‖ = t := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0, hwn, mul_one]
      have hne : t • (w : Vec 2) ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hnorm; linarith
      refine ⟨hne, by linarith, ?_⟩
      have hnw : normSpin2 (t • (w : Vec 2)) = w := by
        apply Subtype.ext
        simp only [normSpin2, hne, ↓reduceDIte, hnorm, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
      rwa [hnw]
  have htoSphere : σ = 2 * (volume : Measure (Vec 2)) (S 1) := by
    have hdim : Module.finrank ℝ (Vec 2) = 2 := finrank_euclideanSpace_fin
    have h := (volume : Measure (Vec 2)).toSphere_apply' hB
    rw [hdim, ← hS1_eq] at h
    simpa [σ] using h
  have hS_vol : ∀ r : ℝ, 0 ≤ r →
      (volume : Measure (Vec 2)) (S r) = ENNReal.ofReal (r ^ 2 / 2) * σ := by
    intro r hr
    rcases eq_or_lt_of_le hr with rfl | hrpos
    · have hempty : S 0 = ∅ := by
        ext y; simp only [S, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hy hlt; exact absurd hlt (not_lt_of_ge (norm_nonneg y))
      simp [hempty]
    · have hpre : S r = (fun y : Vec 2 => r⁻¹ • y) ⁻¹' S 1 := by
        ext y
        simp only [S, Set.mem_preimage, Set.mem_setOf_eq]
        constructor
        · rintro ⟨hy, hlt, hmem⟩
          have hry : r⁻¹ • y ≠ 0 := smul_ne_zero (inv_ne_zero hrpos.ne') hy
          refine ⟨hry, ?_, ?_⟩
          · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrpos), inv_mul_lt_iff₀ hrpos]
            simpa using hlt
          · rwa [normSpin2_smul_pos hy (inv_pos.mpr hrpos)]
        · rintro ⟨hry, hlt, hmem⟩
          have hy : y ≠ 0 := fun h0 => hry (by simp [h0])
          refine ⟨hy, ?_, ?_⟩
          · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrpos), inv_mul_lt_iff₀ hrpos] at hlt
            simpa using hlt
          · rwa [normSpin2_smul_pos hy (inv_pos.mpr hrpos)] at hmem
      rw [hpre, volume_vec2_preimage_inv_smul (hS_m 1) hrpos, htoSphere,
        div_eq_mul_inv, ENNReal.ofReal_mul (sq_nonneg r),
        ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat,
        mul_assoc, ← mul_assoc (2⁻¹ : ℝ≥0∞) 2,
        ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  have hSle_vol : ∀ r : ℝ, 0 ≤ r →
      (volume : Measure (Vec 2)) (S_le r) = ENNReal.ofReal (r ^ 2 / 2) * σ := by
    intro r hr
    rcases eq_or_lt_of_le hr with rfl | hrpos
    · have hempty : S_le 0 = ∅ := by
        ext y; simp only [S_le, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hy hle; exact absurd (norm_le_zero_iff.mp hle) hy
      simp [hempty]
    · have hlo : ENNReal.ofReal (r ^ 2 / 2) * σ ≤ (volume : Measure (Vec 2)) (S_le r) := by
        rw [← hS_vol r hr]
        exact measure_mono fun y ⟨hy, hlt, hm⟩ => ⟨hy, hlt.le, hm⟩
      have hhi_eps : ∀ ε : ℝ, 0 < ε →
          (volume : Measure (Vec 2)) (S_le r) ≤ ENNReal.ofReal ((r + ε) ^ 2 / 2) * σ := by
        intro ε hε
        rw [← hS_vol (r + ε) (by linarith)]
        exact measure_mono fun y ⟨hy, hle, hm⟩ => ⟨hy, by linarith, hm⟩
      have hnt : (volume : Measure (Vec 2)) (S_le r) ≠ ∞ :=
        ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hσ_nt) (hhi_eps 1 zero_lt_one)
      have hhi : (volume : Measure (Vec 2)) (S_le r) ≤ ENNReal.ofReal (r ^ 2 / 2) * σ := by
        have hrhs_nt : ENNReal.ofReal (r ^ 2 / 2) * σ ≠ ∞ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top hσ_nt
        rw [← ENNReal.ofReal_toReal hnt, ← ENNReal.ofReal_toReal hrhs_nt]
        apply ENNReal.ofReal_le_ofReal
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
        set v : ℝ := ((volume : Measure (Vec 2)) (S_le r)).toReal
        set s : ℝ := σ.toReal
        have hs_nn : 0 ≤ s := ENNReal.toReal_nonneg
        have hv_le : ∀ ε : ℝ, 0 < ε → v ≤ ((r + ε) ^ 2 / 2) * s := by
          intro ε hε
          have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hσ_nt) (hhi_eps ε hε)
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
          exact h1
        by_contra hlt
        change ¬ (v ≤ (r ^ 2 / 2) * s) at hlt
        push_neg at hlt
        set δ : ℝ := v - (r ^ 2 / 2) * s
        have hδ_eq : δ = v - (r ^ 2 / 2) * s := rfl
        have hδ : 0 < δ := sub_pos.mpr hlt
        have hs_pos : 0 < s := by
          rcases eq_or_lt_of_le hs_nn with h0 | hpos
          · have hv0 : v ≤ 0 := by simpa [← h0] using hv_le 1 zero_lt_one
            linarith [show (r ^ 2 / 2) * s = 0 by rw [← h0, mul_zero]]
          · exact hpos
        set ε : ℝ := min 1 (δ / ((2 * r + 1) * s))
        have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hδ (by positivity))
        have hε_le1 : ε ≤ 1 := min_le_left _ _
        have hε_le2 : ε * ((2 * r + 1) * s) ≤ δ :=
          (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
        have hv_bd := hv_le ε hε_pos
        have hexp : ((r + ε) ^ 2 / 2) * s = (r ^ 2 / 2) * s + ((2 * r + ε) * ε / 2) * s := by ring
        have h2 : ((2 * r + ε) * ε / 2) * s ≤ ε * ((2 * r + 1) * s) / 2 := by nlinarith
        linarith [hδ_eq]
      exact le_antisymm hhi hlo
  rcases eq_or_lt_of_le hr₁₂ with rfl | hlt
  · have hempty : {y : Vec 2 | y ≠ 0 ∧ r₁ < ‖y‖ ∧ ‖y‖ < r₁ ∧ normSpin2 y ∈ B} = ∅ := by
      ext y; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ h1 h2 _; linarith
    simp [hempty]
  · have heq : {y : Vec 2 | y ≠ 0 ∧ r₁ < ‖y‖ ∧ ‖y‖ < r₂ ∧ normSpin2 y ∈ B} = S r₂ \ S_le r₁ := by
      ext y
      simp only [S, S_le, Set.mem_diff, Set.mem_setOf_eq]
      constructor
      · rintro ⟨hy, h1, h2, hm⟩; exact ⟨⟨hy, h2, hm⟩, fun ⟨_, hle, _⟩ => not_lt_of_ge hle h1⟩
      · rintro ⟨⟨hy, h2, hm⟩, hnot⟩
        refine ⟨hy, ?_, h2, hm⟩
        by_contra hle; push_neg at hle; exact hnot ⟨hy, hle, hm⟩
    have hsub : S_le r₁ ⊆ S r₂ := fun y ⟨hy, hle, hm⟩ => ⟨hy, lt_of_le_of_lt hle hlt, hm⟩
    have hSle_nt : (volume : Measure (Vec 2)) (S_le r₁) ≠ ∞ := by
      rw [hSle_vol r₁ hr₁]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hσ_nt
    rw [heq, measure_diff hsub (hSle_m r₁).nullMeasurableSet hSle_nt,
      hS_vol r₂ (by linarith), hSle_vol r₁ hr₁]
    have hadd : ENNReal.ofReal ((r₂ ^ 2 - r₁ ^ 2) / 2) * σ + ENNReal.ofReal (r₁ ^ 2 / 2) * σ =
        ENNReal.ofReal (r₂ ^ 2 / 2) * σ := by
      rw [← add_mul, ← ENNReal.ofReal_add (by nlinarith) (by positivity)]
      congr 2; ring
    rw [← hadd, ENNReal.add_sub_cancel_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hσ_nt)]

private lemma spin3_norm_sq (s : Spin 3) :
    ((s : Vec 3) 0) ^ 2 + ((s : Vec 3) 1) ^ 2 + ((s : Vec 3) 2) ^ 2 = 1 := by
  have hnorm : ‖(s : Vec 3)‖ = 1 := mem_sphere_zero_iff_norm.mp s.2
  have h := EuclideanSpace.norm_sq_eq (s : Vec 3)
  rw [hnorm, one_pow, Fin.sum_univ_three] at h
  simpa [Real.norm_eq_abs, sq_abs] using h.symm

private def proj2Vec (s : Spin 3) : Vec 2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i => if i = 0 then (s : Vec 3) 1 else (s : Vec 3) 2)

private lemma continuous_proj2Vec : Continuous proj2Vec := by
  have h1 : Continuous (fun s : Spin 3 => (s : Vec 3) 1) := by
    have h : (fun s : Spin 3 => (s : Vec 3) 1) = fun s => spinDot (stdBasisSpin (1 : Fin 3)) s := by
      ext s; exact (spinDot_stdBasisSpin 1 s).symm
    rw [h]; exact continuous_spinDot.comp (continuous_const.prodMk continuous_id)
  have h2 : Continuous (fun s : Spin 3 => (s : Vec 3) 2) := by
    have h : (fun s : Spin 3 => (s : Vec 3) 2) = fun s => spinDot (stdBasisSpin (2 : Fin 3)) s := by
      ext s; exact (spinDot_stdBasisSpin 2 s).symm
    rw [h]; exact continuous_spinDot.comp (continuous_const.prodMk continuous_id)
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  by_cases hi : i = 0
  · simp only [hi, ↓reduceIte]; exact h1
  · simp only [hi, ↓reduceIte]; exact h2

private def split3Fun (v : Vec 3) : ℝ × Vec 2 :=
  (v 0, (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i => if i = 0 then v 1 else v 2))

private lemma measurePreserving_split3Fun :
    MeasurePreserving split3Fun (volume : Measure (Vec 3))
      ((volume : Measure ℝ).prod (volume : Measure (Vec 2))) := by
  have hmp3 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hmp_pi := measurePreserving_piFinSuccAbove (fun _ : Fin 3 => (volume : Measure ℝ)) 0
  have hmp2 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm
  have hcomp := ((MeasurePreserving.id (volume : Measure ℝ)).prod hmp2).comp (hmp_pi.comp hmp3)
  have hfun : (fun v : Vec 3 =>
      ((Prod.map id (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
          ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm v)))) = split3Fun := by
    funext v
    refine Prod.ext rfl ?_
    ext i
    fin_cases i
    · change v (Fin.succAbove 0 0) = v 1; rfl
    · change v (Fin.succAbove 0 1) = v 2; rfl
  convert hcomp using 1
  exact hfun.symm

private def flip0Iso : Vec 3 ≃ₗᵢ[ℝ] Vec 3 where
  toFun v := (EuclideanSpace.equiv (Fin 3) ℝ).symm (fun i => if i = 0 then -v 0 else v i)
  invFun v := (EuclideanSpace.equiv (Fin 3) ℝ).symm (fun i => if i = 0 then -v 0 else v i)
  map_add' x y := by ext i; fin_cases i <;> simp [neg_add, add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    change ‖(EuclideanSpace.equiv (Fin 3) ℝ).symm
        (fun i : Fin 3 => if i = 0 then -x 0 else x i)‖ = ‖x‖
    have hsq : ‖(EuclideanSpace.equiv (Fin 3) ℝ).symm
        (fun i : Fin 3 => if i = 0 then -x 0 else x i)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_three, Fin.sum_univ_three]
      simp [Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin 3) ℝ).symm
      (fun i : Fin 3 => if i = 0 then -x 0 else x i)), norm_nonneg x]

private def bandSet (sgn : Bool) (b : ℝ) (B : Set (Spin 2)) : Set (Spin 3) :=
  {s : Spin 3 | (if sgn then 0 < (s : Vec 3) 0 ∧ (s : Vec 3) 0 < b
                 else -b < (s : Vec 3) 0 ∧ (s : Vec 3) 0 < 0) ∧
                normSpin2 (proj2Vec s) ∈ B}

private lemma measurableSet_bandSet (sgn : Bool) (b : ℝ) {B : Set (Spin 2)} (hB : MeasurableSet B) :
    MeasurableSet (bandSet sgn b B) := by
  have hs0 : Measurable (fun s : Spin 3 => (s : Vec 3) 0) := by
    have h : (fun s : Spin 3 => (s : Vec 3) 0) = fun s => spinDot (stdBasisSpin (0 : Fin 3)) s := by
      ext s; exact (spinDot_stdBasisSpin 0 s).symm
    rw [h]; exact (continuous_spinDot.comp (continuous_const.prodMk continuous_id)).measurable
  have h2 : MeasurableSet {s : Spin 3 | normSpin2 (proj2Vec s) ∈ B} :=
    (measurable_normSpin2.comp continuous_proj2Vec.measurable) hB
  cases sgn
  · exact ((measurableSet_lt measurable_const hs0).inter
      (measurableSet_lt hs0 measurable_const)).inter h2
  · exact ((measurableSet_lt measurable_const hs0).inter
      (measurableSet_lt hs0 measurable_const)).inter h2

private lemma toSphere_three_bandSet_true {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1)
    {B : Set (Spin 2)} (hB : MeasurableSet B) :
    (volume : Measure (Vec 3)).toSphere (bandSet true b B) =
      ENNReal.ofReal b * (volume : Measure (Vec 2)).toSphere B := by
  let C : Set (ℝ × Vec 2) :=
    {p : ℝ × Vec 2 | 0 < p.1 ∧ p.1 < b ∧ p.2 ≠ 0 ∧
      p.1 * Real.sqrt (1 - b ^ 2) / b < ‖p.2‖ ∧
      ‖p.2‖ < Real.sqrt (1 - p.1 ^ 2) ∧ normSpin2 p.2 ∈ B}
  have hC_m : MeasurableSet C := by
    have h1 : MeasurableSet {p : ℝ × Vec 2 | 0 < p.1} :=
      measurableSet_lt measurable_const measurable_fst
    have h2 : MeasurableSet {p : ℝ × Vec 2 | p.1 < b} :=
      measurableSet_lt measurable_fst measurable_const
    have h3 : MeasurableSet {p : ℝ × Vec 2 | p.2 ≠ 0} :=
      (measurableSet_eq_fun measurable_snd measurable_const).compl
    have h4 : MeasurableSet {p : ℝ × Vec 2 | p.1 * Real.sqrt (1 - b ^ 2) / b < ‖p.2‖} :=
      measurableSet_lt ((measurable_fst.mul measurable_const).div measurable_const)
        (continuous_norm.measurable.comp measurable_snd)
    have h5 : MeasurableSet {p : ℝ × Vec 2 | ‖p.2‖ < Real.sqrt (1 - p.1 ^ 2)} :=
      measurableSet_lt (continuous_norm.measurable.comp measurable_snd)
        (Real.continuous_sqrt.measurable.comp
          (measurable_const.sub ((continuous_pow 2).measurable.comp measurable_fst)))
    have h6 : MeasurableSet {p : ℝ × Vec 2 | normSpin2 p.2 ∈ B} :=
      (measurable_normSpin2.comp measurable_snd) hB
    exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))
  have hpre : split3Fun ⁻¹' C = Set.Ioo (0 : ℝ) 1 • (Subtype.val '' bandSet true b B) := by
    ext v
    simp only [C, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_smul, Set.mem_Ioo, Set.mem_image,
      split3Fun]
    set z : ℝ := v 0
    set y : Vec 2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i => if i = 0 then v 1 else v 2)
    have hv_norm_sq : ‖v‖ ^ 2 = z ^ 2 + ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      change v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = z ^ 2 + (y 0 ^ 2 + y 1 ^ 2)
      have hy0 : y 0 = v 1 := rfl
      have hy1 : y 1 = v 2 := rfl
      rw [hy0, hy1]; ring
    constructor
    · rintro ⟨hz0, hzb, hy0, hlo, hhi, hBmem⟩
      have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hz1 : 0 ≤ 1 - z ^ 2 := by nlinarith
      have hysq : ‖y‖ ^ 2 < 1 - z ^ 2 := by
        have h1 : ‖y‖ ^ 2 < (Real.sqrt (1 - z ^ 2)) ^ 2 := by nlinarith [Real.sqrt_nonneg (1 - z ^ 2)]
        rwa [Real.sq_sqrt hz1] at h1
      have hv_pos : 0 < ‖v‖ := by
        have : 0 < ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖y‖]
        nlinarith [norm_nonneg v]
      have hv_lt1 : ‖v‖ < 1 := by
        have : ‖v‖ ^ 2 < 1 := by linarith
        nlinarith [norm_nonneg v]
      let s : Spin 3 := ⟨‖v‖⁻¹ • v, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']⟩
      have hs0 : (s : Vec 3) 0 = ‖v‖⁻¹ * z := rfl
      have hproj : proj2Vec s = ‖v‖⁻¹ • y := by
        ext i; fin_cases i <;> rfl
      have hs0_lt_b : (s : Vec 3) 0 < b := by
        rw [hs0, inv_mul_lt_iff₀ hv_pos]
        have h1b : 0 ≤ 1 - b ^ 2 := by nlinarith
        have hlo_nn : 0 ≤ z * Real.sqrt (1 - b ^ 2) / b :=
          div_nonneg (mul_nonneg hz0.le (Real.sqrt_nonneg _)) hb0.le
        have hsq_lo : (z * Real.sqrt (1 - b ^ 2) / b) ^ 2 < ‖y‖ ^ 2 := by nlinarith
        rw [div_pow, mul_pow, Real.sq_sqrt h1b, div_lt_iff₀ (sq_pos_of_pos hb0)] at hsq_lo
        have hsq_goal : z ^ 2 < (b * ‖v‖) ^ 2 := by nlinarith
        nlinarith [mul_pos hb0 hv_pos]
      refine ⟨‖v‖, ⟨hv_pos, hv_lt1⟩, (s : Vec 3), ⟨s, ?_, rfl⟩, ?_⟩
      · refine ⟨⟨by rw [hs0]; positivity, hs0_lt_b⟩, ?_⟩
        rw [hproj, normSpin2_smul_pos hy0 (inv_pos.mpr hv_pos)]
        exact hBmem
      · change ‖v‖ • (‖v‖⁻¹ • v) = v
        rw [smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
    · rintro ⟨ρ, ⟨hρ0, hρ1⟩, _, ⟨s, ⟨⟨hs0_pos, hs0_lt⟩, hsB⟩, rfl⟩, hv_eq⟩
      have hv0 : z = ρ * (s : Vec 3) 0 := by
        have := congrArg (fun w : Vec 3 => w 0) hv_eq; simpa [z] using this.symm
      have hvy : y = ρ • proj2Vec s := by
        ext i
        fin_cases i
        · have := congrArg (fun w : Vec 3 => w 1) hv_eq; simpa [y, proj2Vec] using this.symm
        · have := congrArg (fun w : Vec 3 => w 2) hv_eq; simpa [y, proj2Vec] using this.symm
      have hproj_sq : ‖proj2Vec s‖ ^ 2 = 1 - ((s : Vec 3) 0) ^ 2 := by
        have h3 := spin3_norm_sq s
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]
        change ((s : Vec 3) 1) ^ 2 + ((s : Vec 3) 2) ^ 2 = 1 - ((s : Vec 3) 0) ^ 2
        linarith
      have hproj_pos : 0 < ‖proj2Vec s‖ := by
        have : 0 < 1 - ((s : Vec 3) 0) ^ 2 := by nlinarith
        nlinarith [norm_nonneg (proj2Vec s)]
      have hproj_ne : proj2Vec s ≠ 0 := norm_pos_iff.mp hproj_pos
      have hy_ne : y ≠ 0 := by rw [hvy]; exact smul_ne_zero hρ0.ne' hproj_ne
      have hynorm : ‖y‖ = ρ * ‖proj2Vec s‖ := by
        rw [hvy, norm_smul, Real.norm_eq_abs, abs_of_pos hρ0]
      refine ⟨by rw [hv0]; positivity, by rw [hv0]; nlinarith, hy_ne, ?_, ?_, ?_⟩
      · rw [hv0, hynorm, div_lt_iff₀ hb0]
        have h1b : 0 ≤ 1 - b ^ 2 := by nlinarith
        have hsq : (ρ * (s : Vec 3) 0 * Real.sqrt (1 - b ^ 2)) ^ 2 <
            (ρ * ‖proj2Vec s‖ * b) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt h1b, hproj_sq]
          have hlt_sq : ((s : Vec 3) 0) ^ 2 < b ^ 2 := by nlinarith
          nlinarith [sq_pos_of_pos hρ0]
        have hrhs_pos : 0 < ρ * ‖proj2Vec s‖ * b := by positivity
        have hlhs_nn : 0 ≤ ρ * (s : Vec 3) 0 * Real.sqrt (1 - b ^ 2) := by positivity
        nlinarith
      · apply Real.lt_sqrt_of_sq_lt
        rw [hynorm, hv0, mul_pow, mul_pow, hproj_sq]
        have hρsq : ρ ^ 2 < 1 := by nlinarith
        nlinarith
      · rw [hvy, normSpin2_smul_pos hproj_ne hρ0]
        exact hsB
  have hvol_cone : (volume : Measure (Vec 3)) (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' bandSet true b B)) =
      ENNReal.ofReal (b / 3) * (volume : Measure (Vec 2)).toSphere B := by
    rw [← hpre, measurePreserving_split3Fun.measure_preimage hC_m.nullMeasurableSet,
      Measure.prod_apply hC_m]
    have hslice : ∀ z : ℝ,
        (volume : Measure (Vec 2)) (Prod.mk z ⁻¹' C) =
          (Set.Ioo (0 : ℝ) b).indicator
            (fun z => ENNReal.ofReal ((1 - z ^ 2 / b ^ 2) / 2) *
              (volume : Measure (Vec 2)).toSphere B) z := by
      intro z
      by_cases hz : z ∈ Set.Ioo (0 : ℝ) b
      · simp only [Set.indicator, hz, ↓reduceIte]
        have h1b : 0 ≤ 1 - b ^ 2 := by nlinarith
        have h1z : 0 ≤ 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
        have hr1_nn : 0 ≤ z * Real.sqrt (1 - b ^ 2) / b :=
          div_nonneg (mul_nonneg hz.1.le (Real.sqrt_nonneg _)) hb0.le
        have hr12 : z * Real.sqrt (1 - b ^ 2) / b ≤ Real.sqrt (1 - z ^ 2) := by
          apply Real.le_sqrt_of_sq_le
          rw [div_pow, mul_pow, Real.sq_sqrt h1b, div_le_iff₀ (sq_pos_of_pos hb0)]
          nlinarith [hz.1, hz.2]
        have hset : Prod.mk z ⁻¹' C =
            {y : Vec 2 | y ≠ 0 ∧ z * Real.sqrt (1 - b ^ 2) / b < ‖y‖ ∧
              ‖y‖ < Real.sqrt (1 - z ^ 2) ∧ normSpin2 y ∈ B} := by
          ext y; simp [C, hz.1, hz.2]
        rw [hset, volume_annulus_vec2 hB hr1_nn hr12]
        congr 2
        rw [Real.sq_sqrt h1z, div_pow, mul_pow, Real.sq_sqrt h1b]
        field_simp [hb0.ne']
        ring
      · simp only [Set.indicator, hz, ↓reduceIte]
        have hempty : Prod.mk z ⁻¹' C = ∅ := by
          ext y
          simp only [C, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨h1, h2, _⟩; exact hz ⟨h1, h2⟩
        rw [hempty, measure_empty]
    simp_rw [hslice]
    have hf_m : Measurable (fun z : ℝ => ENNReal.ofReal ((1 - z ^ 2 / b ^ 2) / 2)) :=
      ENNReal.continuous_ofReal.measurable.comp
        ((measurable_const.sub ((continuous_pow 2).measurable.div measurable_const)).div measurable_const)
    rw [lintegral_indicator measurableSet_Ioo, lintegral_mul_const _ hf_m]
    congr 1
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hint1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 b := intervalIntegrable_const
    have hint2 : IntervalIntegrable (fun z : ℝ => z ^ 2 / b ^ 2) volume 0 b :=
      ((continuous_pow 2).intervalIntegrable 0 b).div_const (b ^ 2)
    have hint : IntervalIntegrable (fun z : ℝ => (1 - z ^ 2 / b ^ 2) / 2) volume 0 b :=
      (hint1.sub hint2).div_const 2
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 b)] fun z : ℝ => (1 - z ^ 2 / b ^ 2) / 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      have hsq : z ^ 2 ≤ b ^ 2 := by nlinarith [hz.1, hz.2]
      have hdiv : z ^ 2 / b ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hb0)).mpr hsq
      change 0 ≤ (1 - z ^ 2 / b ^ 2) / 2
      linarith
    rw [← ofReal_integral_eq_lintegral_ofReal hint.1 hnn, ← intervalIntegral.integral_of_le hb0.le,
      intervalIntegral.integral_div, intervalIntegral.integral_sub hint1 hint2,
      intervalIntegral.integral_const, intervalIntegral.integral_div, integral_pow]
    simp only [smul_eq_mul, sub_zero, zero_pow (by decide : 2 + 1 ≠ 0), Nat.cast_ofNat]
    congr 1
    field_simp [hb0.ne']
    ring
  have hdim3 : Module.finrank ℝ (Vec 3) = 3 := finrank_euclideanSpace_fin
  rw [(volume : Measure (Vec 3)).toSphere_apply' (measurableSet_bandSet true b hB),
    hdim3, hvol_cone, ← mul_assoc]
  congr 1
  have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
  rw [Nat.cast_ofNat, h3, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

private lemma uniformSpin_three_eq_map_spin2 :
    uniformSpin 3 =
      ((uniformIcc01.prod uniformBool).prod (uniformSpin 2)).map
        (fun p => sphereSpinFromSpin2 p.1.1 p.1.2 p.2) := by
  let U₀ : Set (Spin 3) := {s : Spin 3 | (s : Vec 3) 0 ≠ 0 ∧ |(s : Vec 3) 0| < 1}
  have hs0_m : Measurable (fun s : Spin 3 => (s : Vec 3) 0) := by
    have h : (fun s : Spin 3 => (s : Vec 3) 0) = fun s => spinDot (stdBasisSpin (0 : Fin 3)) s := by
      ext s; exact (spinDot_stdBasisSpin 0 s).symm
    rw [h]; exact (continuous_spinDot.comp (continuous_const.prodMk continuous_id)).measurable
  have hU₀_m : MeasurableSet U₀ :=
    (measurableSet_eq_fun hs0_m measurable_const).compl.inter
      (measurableSet_lt (continuous_abs.measurable.comp hs0_m) measurable_const)
  have htoSphere3_U₀c : (volume : Measure (Vec 3)).toSphere U₀ᶜ = 0 := by
    have hdim3 : Module.finrank ℝ (Vec 3) = 3 := finrank_euclideanSpace_fin
    rw [(volume : Measure (Vec 3)).toSphere_apply' hU₀_m.compl, hdim3]
    set Z : Set (ℝ × Vec 2) := (({0} : Set ℝ) ×ˢ Set.univ) ∪ (Set.univ ×ˢ ({0} : Set (Vec 2)))
    have hZ_m : MeasurableSet Z :=
      ((measurableSet_singleton (0 : ℝ)).prod MeasurableSet.univ).union
        (MeasurableSet.univ.prod (measurableSet_singleton (0 : Vec 2)))
    have hsub : Set.Ioo (0 : ℝ) 1 • (Subtype.val '' U₀ᶜ) ⊆ split3Fun ⁻¹' Z := by
      rintro v ⟨ρ, ⟨hρ0, _⟩, _, ⟨s, hs, rfl⟩, rfl⟩
      simp only [U₀, Set.mem_compl_iff, Set.mem_setOf_eq, not_and_or, not_ne_iff, not_lt] at hs
      simp only [Z, split3Fun, Set.mem_preimage, Set.mem_union, Set.mem_prod,
        Set.mem_singleton_iff, Set.mem_univ, and_true, true_and]
      rcases hs with h0 | h1
      · left; change ρ * (s : Vec 3) 0 = 0; rw [h0, mul_zero]
      · right
        have h3 := spin3_norm_sq s
        have hsq : ((s : Vec 3) 0) ^ 2 ≥ 1 := by nlinarith [sq_abs ((s : Vec 3) 0)]
        have hs1 : (s : Vec 3) 1 = 0 := by nlinarith [sq_nonneg ((s : Vec 3) 1), sq_nonneg ((s : Vec 3) 2)]
        have hs2 : (s : Vec 3) 2 = 0 := by nlinarith [sq_nonneg ((s : Vec 3) 1), sq_nonneg ((s : Vec 3) 2)]
        ext i; fin_cases i
        · change ρ * (s : Vec 3) 1 = 0; rw [hs1, mul_zero]
        · change ρ * (s : Vec 3) 2 = 0; rw [hs2, mul_zero]
    have hZ0 : ((volume : Measure ℝ).prod (volume : Measure (Vec 2))) Z = 0 := by
      refine measure_union_null ?_ ?_
      · rw [Measure.prod_prod, Real.volume_singleton, zero_mul]
      · rw [Measure.prod_prod, measure_singleton (0 : Vec 2), mul_zero]
    have hvol0 : (volume : Measure (Vec 3)) (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' U₀ᶜ)) = 0 := by
      refine measure_mono_null hsub ?_
      rw [measurePreserving_split3Fun.measure_preimage hZ_m.nullMeasurableSet, hZ0]
    rw [hvol0, mul_zero]
  have huniform3_U₀c : uniformSpin 3 U₀ᶜ = 0 := by
    simp [uniformSpin, htoSphere3_U₀c]
  have hband_flip : ∀ (b : ℝ) {B : Set (Spin 2)} (hB : MeasurableSet B),
      uniformSpin 3 (bandSet false b B) = uniformSpin 3 (bandSet true b B) := by
    intro b B hB
    have hpre : rotateSpin flip0Iso ⁻¹' bandSet true b B = bandSet false b B := by
      ext s
      have h0 : (rotateSpin flip0Iso s : Vec 3) 0 = -(s : Vec 3) 0 := rfl
      have hp : proj2Vec (rotateSpin flip0Iso s) = proj2Vec s := by
        ext i; fin_cases i <;> rfl
      simp only [Set.mem_preimage, bandSet, Set.mem_setOf_eq, ↓reduceIte, Bool.false_eq_true, h0, hp]
      constructor <;> rintro ⟨⟨ha, hb⟩, hc⟩ <;> exact ⟨⟨by linarith, by linarith⟩, hc⟩
    rw [← hpre, ← Measure.map_apply (measurable_rotateSpin flip0Iso) (measurableSet_bandSet true b hB),
      uniformSpin_map_rotateSpin flip0Iso]
  have htoSphere_univ : (volume : Measure (Vec 3)).toSphere Set.univ =
      2 * (volume : Measure (Vec 2)).toSphere Set.univ := by
    have hunion : U₀ = bandSet true 1 Set.univ ∪ bandSet false 1 Set.univ := by
      ext s
      simp only [U₀, bandSet, Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, and_true,
        ↓reduceIte, Bool.false_eq_true]
      constructor
      · rintro ⟨hne, habs⟩
        have h := abs_lt.mp habs
        rcases lt_or_gt_of_ne hne with hneg | hpos
        · exact Or.inr ⟨h.1, hneg⟩
        · exact Or.inl ⟨hpos, h.2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1.ne', abs_lt.mpr ⟨by linarith, h2⟩⟩
        · exact ⟨h2.ne, abs_lt.mpr ⟨h1, by linarith⟩⟩
    have hdisj : Disjoint (bandSet true 1 Set.univ) (bandSet false 1 Set.univ) := by
      refine Set.disjoint_left.mpr fun s h1 h2 => ?_
      simp only [bandSet, Set.mem_setOf_eq, ↓reduceIte, Bool.false_eq_true] at h1 h2
      linarith [h1.1.1, h2.1.2]
    have htrue : (volume : Measure (Vec 3)).toSphere (bandSet true 1 Set.univ) =
        (volume : Measure (Vec 2)).toSphere Set.univ := by
      simpa using toSphere_three_bandSet_true zero_lt_one le_rfl MeasurableSet.univ
    have hfalse : (volume : Measure (Vec 3)).toSphere (bandSet false 1 Set.univ) =
        (volume : Measure (Vec 2)).toSphere Set.univ := by
      have hu := hband_flip 1 MeasurableSet.univ
      have hne3 : (volume : Measure (Vec 3)).toSphere Set.univ ≠ 0 := by
        intro h0
        have := (uniformSpin_isProbabilityMeasure 3).measure_univ
        simp [uniformSpin, h0] at this
      have hnt3 : (volume : Measure (Vec 3)).toSphere Set.univ ≠ ∞ := measure_ne_top _ _
      simp only [uniformSpin, Measure.smul_apply, smul_eq_mul] at hu
      have hmul := congrArg ((volume : Measure (Vec 3)).toSphere Set.univ * ·) hu
      simp only [← mul_assoc, ENNReal.mul_inv_cancel hne3 hnt3, one_mul] at hmul
      exact hmul.trans htrue
    have hU : (volume : Measure (Vec 3)).toSphere U₀ =
        2 * (volume : Measure (Vec 2)).toSphere Set.univ := by
      rw [hunion, measure_union hdisj (measurableSet_bandSet false 1 MeasurableSet.univ),
        htrue, hfalse, two_mul]
    have htot := measure_add_measure_compl hU₀_m (μ := (volume : Measure (Vec 3)).toSphere)
    rw [hU, htoSphere3_U₀c, add_zero] at htot
    exact htot.symm
  have huniform_band : ∀ (sgn : Bool) {b : ℝ}, 0 < b → b ≤ 1 → ∀ {B : Set (Spin 2)},
      MeasurableSet B →
      uniformSpin 3 (bandSet sgn b B) =
        (2⁻¹ : ℝ≥0∞) * ENNReal.ofReal b * uniformSpin 2 B := by
    intro sgn b hb0 hb1 B hB
    cases sgn
    · rw [hband_flip b hB]
      rw [uniformSpin, Measure.smul_apply, smul_eq_mul, htoSphere_univ,
        toSphere_three_bandSet_true hb0 hb1 hB,
        ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      simp only [uniformSpin, Measure.smul_apply, smul_eq_mul]
      ac_rfl
    · rw [uniformSpin, Measure.smul_apply, smul_eq_mul, htoSphere_univ,
        toSphere_three_bandSet_true hb0 hb1 hB,
        ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      simp only [uniformSpin, Measure.smul_apply, smul_eq_mul]
      ac_rfl
  let unfoldSpin3 : Spin 3 → (ℝ × Bool) × Spin 2 :=
    fun s => ((|(s : Vec 3) 0|, decide (0 ≤ (s : Vec 3) 0)), normSpin2 (proj2Vec s))
  have hunfold_m : Measurable unfoldSpin3 := by
    have hb_m : Measurable (fun s : Spin 3 => decide (0 ≤ (s : Vec 3) 0)) := by
      have hfun : (fun s : Spin 3 => decide (0 ≤ (s : Vec 3) 0)) =
          {s : Spin 3 | 0 ≤ (s : Vec 3) 0}.piecewise (fun _ => true) (fun _ => false) := by
        funext s; by_cases hs : 0 ≤ (s : Vec 3) 0 <;> simp [Set.piecewise, hs]
      rw [hfun]
      exact Measurable.ite (measurableSet_le measurable_const hs0_m) measurable_const measurable_const
    exact ((continuous_abs.measurable.comp hs0_m).prodMk hb_m).prodMk
      (measurable_normSpin2.comp continuous_proj2Vec.measurable)
  have hleft_inv : ∀ s ∈ U₀,
      sphereSpinFromSpin2 (unfoldSpin3 s).1.1 (unfoldSpin3 s).1.2 (unfoldSpin3 s).2 = s := by
    intro s ⟨hne, habs⟩
    have h3 := spin3_norm_sq s
    have hq_pos : 0 < 1 - ((s : Vec 3) 0) ^ 2 := by
      nlinarith [sq_abs ((s : Vec 3) 0), abs_nonneg ((s : Vec 3) 0)]
    have hproj_norm : ‖proj2Vec s‖ = Real.sqrt (1 - ((s : Vec 3) 0) ^ 2) := by
      have hsq : ‖proj2Vec s‖ ^ 2 = 1 - ((s : Vec 3) 0) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]
        change ((s : Vec 3) 1) ^ 2 + ((s : Vec 3) 2) ^ 2 = 1 - ((s : Vec 3) 0) ^ 2
        linarith
      rw [← Real.sqrt_sq (norm_nonneg (proj2Vec s)), hsq]
    have hproj_ne : proj2Vec s ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hproj_norm
      linarith [Real.sqrt_pos.mpr hq_pos]
    have hcl : idClamp |(s : Vec 3) 0| = |(s : Vec 3) 0| :=
      idClamp_eq_of_mem (abs_nonneg _) habs.le
    apply Subtype.ext
    ext i
    fin_cases i
    · change isingSpin (decide (0 ≤ (s : Vec 3) 0)) * idClamp |(s : Vec 3) 0| = (s : Vec 3) 0
      rw [hcl]
      by_cases hs : 0 ≤ (s : Vec 3) 0
      · simp [isingSpin, hs, abs_of_nonneg hs]
      · simp [isingSpin, hs, abs_of_neg (not_le.mp hs)]
    · change Real.sqrt (1 - (idClamp |(s : Vec 3) 0|) ^ 2) * (normSpin2 (proj2Vec s) : Vec 2) 0 = (s : Vec 3) 1
      rw [hcl, sq_abs]
      simp only [normSpin2, hproj_ne, ↓reduceDIte, hproj_norm]
      change Real.sqrt (1 - ((s : Vec 3) 0) ^ 2) *
        ((Real.sqrt (1 - ((s : Vec 3) 0) ^ 2))⁻¹ * (s : Vec 3) 1) = (s : Vec 3) 1
      rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hq_pos).ne', one_mul]
    · change Real.sqrt (1 - (idClamp |(s : Vec 3) 0|) ^ 2) * (normSpin2 (proj2Vec s) : Vec 2) 1 = (s : Vec 3) 2
      rw [hcl, sq_abs]
      simp only [normSpin2, hproj_ne, ↓reduceDIte, hproj_norm]
      change Real.sqrt (1 - ((s : Vec 3) 0) ^ 2) *
        ((Real.sqrt (1 - ((s : Vec 3) 0) ^ 2))⁻¹ * (s : Vec 3) 2) = (s : Vec 3) 2
      rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hq_pos).ne', one_mul]
  let M₁ : Measure ((ℝ × Bool) × Spin 2) := (uniformSpin 3).map unfoldSpin3
  let M₂ : Measure ((ℝ × Bool) × Spin 2) := (uniformIcc01.prod uniformBool).prod (uniformSpin 2)
  haveI : IsProbabilityMeasure M₁ := isProb_map hunfold_m
  have hM_eq : M₁ = M₂ := by
    symm
    apply Measure.prod_eq
    intro E B hE hB
    have hE_split : E = ({r : ℝ | (r, true) ∈ E} ×ˢ ({true} : Set Bool)) ∪
        ({r : ℝ | (r, false) ∈ E} ×ˢ ({false} : Set Bool)) := by
      ext ⟨r, b⟩; cases b <;> simp
    have hE_disj : Disjoint ({r : ℝ | (r, true) ∈ E} ×ˢ ({true} : Set Bool))
        ({r : ℝ | (r, false) ∈ E} ×ˢ ({false} : Set Bool)) := by
      refine Set.disjoint_left.mpr fun ⟨r, b⟩ h1 h2 => ?_
      simp only [Set.mem_prod, Set.mem_singleton_iff] at h1 h2
      rw [h1.2] at h2; cases h2.2
    have hEt_m : MeasurableSet {r : ℝ | (r, true) ∈ E} :=
      (measurable_id.prodMk measurable_const) hE
    have hEf_m : MeasurableSet {r : ℝ | (r, false) ∈ E} :=
      (measurable_id.prodMk measurable_const) hE
    have hslice_eq : ∀ (sgn : Bool) (I : Set ℝ), MeasurableSet I →
        M₁ ((I ×ˢ {sgn}) ×ˢ B) = (2⁻¹ : ℝ≥0∞) * uniformSpin 2 B * uniformIcc01 I := by
      intro sgn
      set c : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) * uniformSpin 2 B
      have hc_nt : c ≠ ∞ := ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)
      have hm_r : Measurable (fun p : (ℝ × Bool) × Spin 2 => p.1.1) :=
        measurable_fst.comp measurable_fst
      let μ₁ : Measure ℝ :=
        (M₁.restrict ((Set.univ ×ˢ ({sgn} : Set Bool)) ×ˢ B)).map (fun p => p.1.1)
      let μ₂ : Measure ℝ := c • uniformIcc01
      have hμ₁_fin : IsFiniteMeasure μ₁ :=
        ⟨by rw [Measure.map_apply hm_r MeasurableSet.univ,
              Set.preimage_univ]; exact measure_lt_top _ _⟩
      have hμ₂_fin : IsFiniteMeasure μ₂ :=
        ⟨by rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]; exact lt_top_iff_ne_top.mpr hc_nt⟩
      have hμ₁_apply : ∀ J : Set ℝ, MeasurableSet J → μ₁ J = M₁ ((J ×ˢ {sgn}) ×ˢ B) := by
        intro J hJ
        rw [Measure.map_apply hm_r hJ, Measure.restrict_apply (hm_r hJ)]
        congr 1; ext ⟨⟨r, b⟩, w⟩; simp [and_assoc]
      have hμ₁_Ioo : ∀ {b : ℝ}, 0 < b → b ≤ 1 → μ₁ (Set.Ioo 0 b) = c * ENNReal.ofReal b := by
        intro b hb0 hb1
        rw [hμ₁_apply _ measurableSet_Ioo, Measure.map_apply hunfold_m
          ((measurableSet_Ioo.prod (measurableSet_singleton sgn)).prod hB)]
        have hpre_eq : unfoldSpin3 ⁻¹' ((Set.Ioo 0 b ×ˢ {sgn}) ×ˢ B) = bandSet sgn b B := by
          ext s
          cases sgn
          · simp only [unfoldSpin3, bandSet, Set.mem_preimage, Set.mem_prod, Set.mem_Ioo,
              Set.mem_singleton_iff, Set.mem_setOf_eq, Bool.false_eq_true, ↓reduceIte,
              decide_eq_false_iff_not, not_le]
            constructor
            · rintro ⟨⟨⟨h1, h2⟩, hneg⟩, hw⟩
              rw [abs_of_neg hneg] at h1 h2
              exact ⟨⟨by linarith, hneg⟩, hw⟩
            · rintro ⟨⟨h1, h2⟩, hw⟩
              rw [abs_of_neg h2]
              exact ⟨⟨⟨by linarith, by linarith⟩, h2⟩, hw⟩
          · simp only [unfoldSpin3, bandSet, Set.mem_preimage, Set.mem_prod, Set.mem_Ioo,
              Set.mem_singleton_iff, Set.mem_setOf_eq, ↓reduceIte, decide_eq_true_eq]
            constructor
            · rintro ⟨⟨⟨h1, h2⟩, hnn⟩, hw⟩
              rw [abs_of_nonneg hnn] at h1 h2
              exact ⟨⟨h1, h2⟩, hw⟩
            · rintro ⟨⟨h1, h2⟩, hw⟩
              rw [abs_of_nonneg h1.le]
              exact ⟨⟨⟨h1, h2⟩, h1.le⟩, hw⟩
        rw [hpre_eq, huniform_band sgn hb0 hb1 hB]
        simp only [c]; ac_rfl
      have hμ₁_null : μ₁ (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
        rw [hμ₁_apply _ measurableSet_Ioo.compl, Measure.map_apply hunfold_m
          ((measurableSet_Ioo.compl.prod (measurableSet_singleton sgn)).prod hB)]
        refine measure_mono_null ?_ huniform3_U₀c
        intro s hs ⟨hne, habs⟩
        simp only [unfoldSpin3, Set.mem_preimage, Set.mem_prod, Set.mem_compl_iff, Set.mem_Ioo] at hs
        exact hs.1.1 ⟨abs_pos.mpr hne, habs⟩
      have hμ₂_null : μ₂ (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
        simp only [μ₂, Measure.smul_apply, smul_eq_mul]
        have h0 : uniformIcc01 (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := ae_iff.mp uniformIcc01_ae_Ioo
        rw [h0, mul_zero]
      have hμ₂_Ioo : ∀ {b : ℝ}, 0 < b → b ≤ 1 → μ₂ (Set.Ioo 0 b) = c * ENNReal.ofReal b := by
        intro b hb0 hb1
        simp only [μ₂, Measure.smul_apply, smul_eq_mul, uniformIcc01,
          Measure.restrict_apply measurableSet_Ioo]
        have hinter : Set.Ioo (0 : ℝ) b ∩ Set.Icc 0 1 = Set.Ioo 0 b :=
          Set.inter_eq_left.mpr fun x ⟨h1, h2⟩ => ⟨h1.le, le_trans h2.le hb1⟩
        rw [hinter, Real.volume_Ioo, sub_zero]
      have hμ_eq : μ₁ = μ₂ := by
        apply Measure.ext_of_Iic
        intro a
        have hsplit : ∀ (μ : Measure ℝ), μ (Set.Ioo (0 : ℝ) 1)ᶜ = 0 →
            μ (Set.Iic a) = μ (Set.Iic a ∩ Set.Ioo 0 1) := by
          intro μ hnull
          have hu : Set.Iic a = (Set.Iic a ∩ Set.Ioo 0 1) ∪ (Set.Iic a \ Set.Ioo 0 1) :=
            (Set.inter_union_diff _ _).symm
          conv_lhs => rw [hu]
          have hdisj_is : Disjoint (Set.Iic a ∩ Set.Ioo 0 1) (Set.Iic a \ Set.Ioo 0 1) :=
            Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
          have h2 : μ (Set.Iic a \ Set.Ioo 0 1) = 0 := measure_mono_null (fun x hx => hx.2) hnull
          rw [measure_union hdisj_is (measurableSet_Iic.diff measurableSet_Ioo), h2, add_zero]
        rw [hsplit μ₁ hμ₁_null, hsplit μ₂ hμ₂_null]
        by_cases ha0 : a ≤ 0
        · have hempty : Set.Iic a ∩ Set.Ioo (0 : ℝ) 1 = ∅ := by
            ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_empty_iff_false,
              iff_false, not_and]; intro h1 h2 _; linarith
          rw [hempty, measure_empty, measure_empty]
        · push_neg at ha0
          by_cases ha1 : 1 ≤ a
          · have heq : Set.Iic a ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 1 :=
              Set.inter_eq_right.mpr fun x ⟨_, h2⟩ => le_trans h2.le ha1
            rw [heq, hμ₁_Ioo zero_lt_one le_rfl, hμ₂_Ioo zero_lt_one le_rfl]
          · push_neg at ha1
            have heq : Set.Iic a ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioc 0 a := by
              ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ioc]
              constructor
              · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
              · rintro ⟨h1, h2⟩; exact ⟨h2, h1, lt_of_le_of_lt h2 ha1⟩
            rw [heq]
            have hμ₂_Ioc : μ₂ (Set.Ioc 0 a) = c * ENNReal.ofReal a := by
              simp only [μ₂, Measure.smul_apply, smul_eq_mul, uniformIcc01,
                Measure.restrict_apply measurableSet_Ioc]
              have hinter : Set.Ioc (0 : ℝ) a ∩ Set.Icc 0 1 = Set.Ioc 0 a :=
                Set.inter_eq_left.mpr fun x ⟨h1, h2⟩ => ⟨h1.le, le_trans h2 ha1.le⟩
              rw [hinter, Real.volume_Ioc, sub_zero]
            rw [hμ₂_Ioc]
            have hlo : c * ENNReal.ofReal a ≤ μ₁ (Set.Ioc 0 a) := by
              rw [← hμ₁_Ioo ha0 ha1.le]; exact measure_mono Set.Ioo_subset_Ioc_self
            have hhi_eps : ∀ ε : ℝ, 0 < ε → a + ε ≤ 1 →
                μ₁ (Set.Ioc 0 a) ≤ c * ENNReal.ofReal (a + ε) := by
              intro ε hε hle
              rw [← hμ₁_Ioo (by linarith) hle]
              exact measure_mono fun x ⟨h1, h2⟩ => ⟨h1, by linarith⟩
            have hnt : μ₁ (Set.Ioc 0 a) ≠ ∞ := measure_ne_top μ₁ _
            have hhi : μ₁ (Set.Ioc 0 a) ≤ c * ENNReal.ofReal a := by
              rw [← ENNReal.ofReal_toReal hnt,
                ← ENNReal.ofReal_toReal (ENNReal.mul_ne_top hc_nt ENNReal.ofReal_ne_top)]
              apply ENNReal.ofReal_le_ofReal
              rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha0.le]
              by_contra hlt; push_neg at hlt
              set δ : ℝ := (μ₁ (Set.Ioc 0 a)).toReal - c.toReal * a
              have hδ : 0 < δ := by linarith
              have hc_pos : 0 < c.toReal := by
                rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := c)) with h0 | hpos
                · have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top hc_nt ENNReal.ofReal_ne_top)
                    (hhi_eps ((1 - a) / 2) (by linarith) (by linarith))
                  rw [ENNReal.toReal_mul, ← h0, zero_mul] at h1
                  linarith [show c.toReal * a = 0 by rw [← h0, zero_mul]]
                · exact hpos
              set ε : ℝ := min ((1 - a) / 2) (δ / (2 * c.toReal))
              have hε_pos : 0 < ε := lt_min (by linarith) (div_pos hδ (by positivity))
              have hε_le1 : a + ε ≤ 1 := by linarith [min_le_left ((1 - a) / 2) (δ / (2 * c.toReal))]
              have hε_le2 : ε * (2 * c.toReal) ≤ δ :=
                (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
              have hbd := ENNReal.toReal_mono (ENNReal.mul_ne_top hc_nt ENNReal.ofReal_ne_top)
                (hhi_eps ε hε_pos hε_le1)
              rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at hbd
              linarith
            exact le_antisymm hhi hlo
      intro I hI
      rw [← hμ₁_apply I hI, hμ_eq]
      simp [μ₂, c]
    rw [hE_split, Set.union_prod,
      measure_union (Set.disjoint_prod.mpr (Or.inl hE_disj))
        ((hEf_m.prod (measurableSet_singleton false)).prod hB),
      measure_union hE_disj (hEf_m.prod (measurableSet_singleton false)),
      hslice_eq true _ hEt_m, hslice_eq false _ hEf_m,
      Measure.prod_prod, Measure.prod_prod, uniformBool_singleton, uniformBool_singleton]
    ring
  have hmap_left : M₁.map (fun p => sphereSpinFromSpin2 p.1.1 p.1.2 p.2) = uniformSpin 3 := by
    rw [Measure.map_map continuous_sphereSpinFromSpin2.measurable hunfold_m]
    have hae : (fun s : Spin 3 => sphereSpinFromSpin2 (unfoldSpin3 s).1.1
        (unfoldSpin3 s).1.2 (unfoldSpin3 s).2) =ᵐ[uniformSpin 3] id := by
      filter_upwards [ae_iff.mpr huniform3_U₀c] with s hs
      exact hleft_inv s hs
    exact (Measure.map_congr hae).trans Measure.map_id
  rw [← hmap_left, hM_eq]

private lemma uniformSpin_three_eq_map_cyl :
    uniformSpin 3 =
      ((uniformIcc01.prod uniformBool).prod circleAngleLaw).map
        (fun p => sphereSpinFromSpin2 p.1.1 p.1.2 (circleSpin p.2)) := by
  haveI : IsProbabilityMeasure circleAngleLaw := circleAngleLaw_isProbabilityMeasure
  have hm_g : Measurable (fun p : (ℝ × Bool) × ℝ => (p.1, circleSpin p.2)) :=
    measurable_fst.prodMk (continuous_circleSpin.measurable.comp measurable_snd)
  rw [uniformSpin_three_eq_map_spin2, uniformSpin_two_eq_map_circleAngleLaw,
    prod_map_right (uniformIcc01.prod uniformBool) circleAngleLaw continuous_circleSpin.measurable,
    Measure.map_map continuous_sphereSpinFromSpin2.measurable hm_g]
  congr 1

private lemma uniformSpin_three_eq_map_quad :
    uniformSpin 3 =
      ((uniformIcc01.prod uniformBool).prod ((uniformIcc01.prod uniformBool).prod uniformBool)).map
        (fun p => sphereSpinFromSpin2 p.1.1 p.1.2 (circleSpinFromQuad p.2.1.1 p.2.1.2 p.2.2)) := by
  have hm_g : Measurable (fun p : (ℝ × Bool) × ((ℝ × Bool) × Bool) =>
      (p.1, circleSpinFromQuad p.2.1.1 p.2.1.2 p.2.2)) :=
    measurable_fst.prodMk (continuous_circleSpinFromQuad.measurable.comp measurable_snd)
  rw [uniformSpin_three_eq_map_spin2, uniformSpin_two_eq_map_quad,
    prod_map_right (uniformIcc01.prod uniformBool) ((uniformIcc01.prod uniformBool).prod uniformBool)
      continuous_circleSpinFromQuad.measurable,
    Measure.map_map continuous_sphereSpinFromSpin2.measurable hm_g]
  congr 1

/-! ### Finite-volume product measure factorizations and amplitude densities -/

private lemma prod_map_left {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f : α → γ} (hf : Measurable f) :
    (μ.map f).prod ν = (μ.prod ν).map (fun p => (f p.1, p.2)) := by
  haveI : IsProbabilityMeasure (μ.map f) := isProb_map hf
  apply Measure.prod_eq
  intro s t hs ht
  have hfm : Measurable (fun p : α × β => (f p.1, p.2)) :=
    (hf.comp measurable_fst).prodMk measurable_snd
  rw [Measure.map_apply hfm (hs.prod ht)]
  have hpre : (fun p : α × β => (f p.1, p.2)) ⁻¹' (s ×ˢ t) = (f ⁻¹' s) ×ˢ t := by
    ext ⟨a, b⟩; simp
  rw [hpre, Measure.prod_prod, Measure.map_apply hf hs]

private lemma prod_assoc_map {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) (ρ : Measure γ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] :
    (μ.prod ν).prod ρ = (μ.prod (ν.prod ρ)).map (fun p => ((p.1, p.2.1), p.2.2)) := by
  have hm : Measurable (fun p : α × β × γ => ((p.1, p.2.1), p.2.2)) :=
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd)
  haveI : IsProbabilityMeasure ((μ.prod (ν.prod ρ)).map (fun p => ((p.1, p.2.1), p.2.2))) :=
    isProb_map hm
  apply Measure.prod_eq
  intro s t hs ht
  rw [Measure.map_apply hm (hs.prod ht)]
  have h1 : ∀ p : α × β × γ,
      ((fun p : α × β × γ => ((p.1, p.2.1), p.2.2)) ⁻¹' (s ×ˢ t)).indicator (fun _ => (1 : ℝ≥0∞)) p =
        s.indicator (fun _ => (1 : ℝ≥0∞)) (p.1, p.2.1) * t.indicator (fun _ => (1 : ℝ≥0∞)) p.2.2 := by
    intro ⟨a, b, c⟩
    by_cases h1 : (a, b) ∈ s <;> by_cases h2 : c ∈ t <;> simp [Set.indicator, h1, h2]
  calc (μ.prod (ν.prod ρ)) ((fun p : α × β × γ => ((p.1, p.2.1), p.2.2)) ⁻¹' (s ×ˢ t))
      = ∫⁻ p, s.indicator (fun _ => (1 : ℝ≥0∞)) (p.1, p.2.1) *
          t.indicator (fun _ => (1 : ℝ≥0∞)) p.2.2 ∂(μ.prod (ν.prod ρ)) := by
        rw [← one_mul ((μ.prod (ν.prod ρ)) _), ← setLIntegral_const,
          ← lintegral_indicator (hm (hs.prod ht))]
        congr 1; funext p; exact h1 p
    _ = ∫⁻ a, ∫⁻ q : β × γ, s.indicator (fun _ => (1 : ℝ≥0∞)) (a, q.1) *
          t.indicator (fun _ => (1 : ℝ≥0∞)) q.2 ∂(ν.prod ρ) ∂μ := by
        refine lintegral_prod _ ?_
        exact (((measurable_const.indicator hs).comp
          (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
          ((measurable_const.indicator ht).comp (measurable_snd.comp measurable_snd))).aemeasurable
    _ = ∫⁻ a, (∫⁻ b, s.indicator (fun _ => (1 : ℝ≥0∞)) (a, b) ∂ν) * ρ t ∂μ := by
        congr 1; funext a
        have hq_m : Measurable (fun q : β × γ =>
            s.indicator (fun _ => (1 : ℝ≥0∞)) (a, q.1) * t.indicator (fun _ => (1 : ℝ≥0∞)) q.2) :=
          ((measurable_const.indicator hs).comp (measurable_const.prodMk measurable_fst)).mul
            ((measurable_const.indicator ht).comp measurable_snd)
        rw [lintegral_prod _ hq_m.aemeasurable]
        have hinner : ∀ b : β,
            ∫⁻ c, s.indicator (fun _ => (1 : ℝ≥0∞)) (a, b) *
              t.indicator (fun _ => (1 : ℝ≥0∞)) c ∂ρ =
            s.indicator (fun _ => (1 : ℝ≥0∞)) (a, b) * ρ t := by
          intro b
          rw [lintegral_const_mul _ (measurable_const.indicator ht),
            lintegral_indicator ht, setLIntegral_const, one_mul]
        simp_rw [hinner]
        have hb_m : Measurable (fun b : β => s.indicator (fun _ => (1 : ℝ≥0∞)) (a, b)) :=
          (measurable_const.indicator hs).comp (measurable_const.prodMk measurable_id)
        rw [lintegral_mul_const _ hb_m]
    _ = (μ.prod ν) s * ρ t := by
        rw [lintegral_mul_const _ ((measurable_const.indicator hs).lintegral_prod_right'),
          ← lintegral_prod _ (measurable_const.indicator hs).aemeasurable,
          lintegral_indicator hs, setLIntegral_const, one_mul]

private lemma prod_interchange {α₁ α₂ β₁ β₂ : Type*}
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β₁] [MeasurableSpace β₂]
    (μ₁ : Measure α₁) (μ₂ : Measure α₂) (ν₁ : Measure β₁) (ν₂ : Measure β₂)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    (μ₁.prod ν₁).prod (μ₂.prod ν₂) =
      ((μ₁.prod μ₂).prod (ν₁.prod ν₂)).map (fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))) := by
  have hm : Measurable (fun p : (α₁ × α₂) × (β₁ × β₂) => ((p.1.1, p.2.1), (p.1.2, p.2.2))) :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  haveI : IsProbabilityMeasure (((μ₁.prod μ₂).prod (ν₁.prod ν₂)).map
      (fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2)))) := isProb_map hm
  apply Measure.prod_eq
  intro s t hs ht
  rw [Measure.map_apply hm (hs.prod ht)]
  have h1 : ∀ p : (α₁ × α₂) × (β₁ × β₂),
      ((fun p : (α₁ × α₂) × (β₁ × β₂) => ((p.1.1, p.2.1), (p.1.2, p.2.2))) ⁻¹' (s ×ˢ t)).indicator
        (fun _ => (1 : ℝ≥0∞)) p =
        s.indicator (fun _ => (1 : ℝ≥0∞)) (p.1.1, p.2.1) *
        t.indicator (fun _ => (1 : ℝ≥0∞)) (p.1.2, p.2.2) := by
    intro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩
    by_cases h1 : (a₁, b₁) ∈ s <;> by_cases h2 : (a₂, b₂) ∈ t <;> simp [Set.indicator, h1, h2]
  have hf_m : Measurable (fun p : (α₁ × α₂) × (β₁ × β₂) =>
      s.indicator (fun _ => (1 : ℝ≥0∞)) (p.1.1, p.2.1) *
      t.indicator (fun _ => (1 : ℝ≥0∞)) (p.1.2, p.2.2)) :=
    ((measurable_const.indicator hs).comp
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).mul
    ((measurable_const.indicator ht).comp
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))
  calc ((μ₁.prod μ₂).prod (ν₁.prod ν₂))
        ((fun p : (α₁ × α₂) × (β₁ × β₂) => ((p.1.1, p.2.1), (p.1.2, p.2.2))) ⁻¹' (s ×ˢ t))
      = ∫⁻ p, s.indicator (fun _ => (1 : ℝ≥0∞)) (p.1.1, p.2.1) *
          t.indicator (fun _ => (1 : ℝ≥0∞)) (p.1.2, p.2.2) ∂((μ₁.prod μ₂).prod (ν₁.prod ν₂)) := by
        rw [← one_mul (((μ₁.prod μ₂).prod (ν₁.prod ν₂)) _), ← setLIntegral_const,
          ← lintegral_indicator (hm (hs.prod ht))]
        congr 1; funext p; exact h1 p
    _ = ∫⁻ x : α₁ × α₂, ∫⁻ y : β₁ × β₂,
          s.indicator (fun _ => (1 : ℝ≥0∞)) (x.1, y.1) *
          t.indicator (fun _ => (1 : ℝ≥0∞)) (x.2, y.2) ∂(ν₁.prod ν₂) ∂(μ₁.prod μ₂) :=
        lintegral_prod _ hf_m.aemeasurable
    _ = ∫⁻ x : α₁ × α₂,
          (∫⁻ b₁, s.indicator (fun _ => (1 : ℝ≥0∞)) (x.1, b₁) ∂ν₁) *
          (∫⁻ b₂, t.indicator (fun _ => (1 : ℝ≥0∞)) (x.2, b₂) ∂ν₂) ∂(μ₁.prod μ₂) := by
        congr 1; funext x
        have hy_m : Measurable (fun y : β₁ × β₂ =>
            s.indicator (fun _ => (1 : ℝ≥0∞)) (x.1, y.1) *
            t.indicator (fun _ => (1 : ℝ≥0∞)) (x.2, y.2)) :=
          ((measurable_const.indicator hs).comp (measurable_const.prodMk measurable_fst)).mul
            ((measurable_const.indicator ht).comp (measurable_const.prodMk measurable_snd))
        rw [lintegral_prod _ hy_m.aemeasurable]
        have hinner : ∀ b₁ : β₁,
            ∫⁻ b₂, s.indicator (fun _ => (1 : ℝ≥0∞)) (x.1, b₁) *
              t.indicator (fun _ => (1 : ℝ≥0∞)) (x.2, b₂) ∂ν₂ =
            s.indicator (fun _ => (1 : ℝ≥0∞)) (x.1, b₁) *
              ∫⁻ b₂, t.indicator (fun _ => (1 : ℝ≥0∞)) (x.2, b₂) ∂ν₂ := fun b₁ =>
          lintegral_const_mul _ ((measurable_const.indicator ht).comp (measurable_const.prodMk measurable_id))
        simp_rw [hinner]
        have hb1_m : Measurable (fun b₁ : β₁ => s.indicator (fun _ => (1 : ℝ≥0∞)) (x.1, b₁)) :=
          (measurable_const.indicator hs).comp (measurable_const.prodMk measurable_id)
        rw [lintegral_mul_const _ hb1_m]
    _ = (μ₁.prod ν₁) s * (μ₂.prod ν₂) t := by
        have hm1 : Measurable (fun a₁ : α₁ => ∫⁻ b₁, s.indicator (fun _ => (1 : ℝ≥0∞)) (a₁, b₁) ∂ν₁) :=
          (measurable_const.indicator hs).lintegral_prod_right'
        have hm2 : Measurable (fun a₂ : α₂ => ∫⁻ b₂, t.indicator (fun _ => (1 : ℝ≥0∞)) (a₂, b₂) ∂ν₂) :=
          (measurable_const.indicator ht).lintegral_prod_right'
        have hx_m : Measurable (fun x : α₁ × α₂ =>
            (∫⁻ b₁, s.indicator (fun _ => (1 : ℝ≥0∞)) (x.1, b₁) ∂ν₁) *
            (∫⁻ b₂, t.indicator (fun _ => (1 : ℝ≥0∞)) (x.2, b₂) ∂ν₂)) :=
          (hm1.comp measurable_fst).mul (hm2.comp measurable_snd)
        rw [lintegral_prod _ hx_m.aemeasurable]
        have hinner : ∀ a₁ : α₁,
            ∫⁻ a₂, (∫⁻ b₁, s.indicator (fun _ => (1 : ℝ≥0∞)) (a₁, b₁) ∂ν₁) *
              (∫⁻ b₂, t.indicator (fun _ => (1 : ℝ≥0∞)) (a₂, b₂) ∂ν₂) ∂μ₂ =
            (∫⁻ b₁, s.indicator (fun _ => (1 : ℝ≥0∞)) (a₁, b₁) ∂ν₁) * (μ₂.prod ν₂) t := by
          intro a₁
          rw [lintegral_const_mul _ hm2,
            ← lintegral_prod _ (measurable_const.indicator ht).aemeasurable,
            lintegral_indicator ht, setLIntegral_const, one_mul]
        simp_rw [hinner]
        rw [lintegral_mul_const _ hm1,
          ← lintegral_prod _ (measurable_const.indicator hs).aemeasurable,
          lintegral_indicator hs, setLIntegral_const, one_mul]

private lemma lintegral_pi_fin_prod {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] :
    ∀ (m : ℕ) (f : Fin m → α → ℝ≥0∞), (∀ i, Measurable (f i)) →
      ∫⁻ x : Fin m → α, ∏ i : Fin m, f i (x i) ∂(Measure.pi fun _ : Fin m => μ) =
        ∏ i : Fin m, ∫⁻ a : α, f i a ∂μ
  | 0, _, _ => by simp
  | m + 1, f, hf => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => α) 0
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) 0
    let G : α × (Fin m → α) → ℝ≥0∞ := fun p => f 0 p.1 * ∏ j : Fin m, f j.succ (p.2 j)
    have hG_meas : Measurable G :=
      ((hf 0).comp measurable_fst).mul
        (Finset.measurable_prod _ fun j _ =>
          (hf j.succ).comp ((measurable_pi_apply j).comp measurable_snd))
    have hcomp : ∀ x : Fin (m + 1) → α, ∏ i : Fin (m + 1), f i (x i) = G (e x) := by
      intro x
      rw [Fin.prod_univ_succ]
      change f 0 (x 0) * ∏ j : Fin m, f j.succ (x j.succ) =
        f 0 (x 0) * ∏ j : Fin m, f j.succ (x (Fin.succAbove 0 j))
      simp [Fin.succAbove_zero]
    calc ∫⁻ x : Fin (m + 1) → α, ∏ i : Fin (m + 1), f i (x i) ∂(Measure.pi fun _ : Fin (m + 1) => μ)
        = ∫⁻ x : Fin (m + 1) → α, G (e x) ∂(Measure.pi fun _ : Fin (m + 1) => μ) := by
          congr 1; funext x; exact hcomp x
      _ = ∫⁻ p : α × (Fin m → α), G p ∂((Measure.pi fun _ : Fin (m + 1) => μ).map e) :=
          (lintegral_map hG_meas e.measurable).symm
      _ = ∫⁻ p : α × (Fin m → α), G p ∂(μ.prod (Measure.pi fun _ : Fin m => μ)) := by
          rw [hmp.map_eq]
      _ = ∫⁻ a : α, ∫⁻ y : Fin m → α, f 0 a * ∏ j : Fin m, f j.succ (y j)
            ∂(Measure.pi fun _ : Fin m => μ) ∂μ := lintegral_prod G hG_meas.aemeasurable
      _ = ∫⁻ a : α, f 0 a * ∏ j : Fin m, ∫⁻ b : α, f j.succ b ∂μ ∂μ := by
          congr 1; funext a
          have hprod_m : Measurable (fun y : Fin m → α => ∏ j : Fin m, f j.succ (y j)) :=
            Finset.measurable_prod _ fun j _ => (hf j.succ).comp (measurable_pi_apply j)
          rw [lintegral_const_mul _ hprod_m,
            lintegral_pi_fin_prod μ m (fun j => f j.succ) (fun j => hf j.succ)]
      _ = (∫⁻ a : α, f 0 a ∂μ) * ∏ j : Fin m, ∫⁻ b : α, f j.succ b ∂μ :=
          lintegral_mul_const _ (hf 0)
      _ = ∏ i : Fin (m + 1), ∫⁻ a : α, f i a ∂μ :=
          (Fin.prod_univ_succ (fun i : Fin (m + 1) => ∫⁻ a : α, f i a ∂μ)).symm

private lemma map_pi_comp_equiv {V W α : Type*} [Fintype V] [Fintype W] [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (e : W ≃ V) :
    (Measure.pi fun _ : V => μ).map (fun x : V → α => fun w : W => x (e w)) =
      Measure.pi fun _ : W => μ := by
  symm
  apply Measure.pi_eq
  intro s hs
  have hmeas : Measurable (fun x : V → α => fun w : W => x (e w)) :=
    measurable_pi_iff.mpr fun w => measurable_pi_apply (e w)
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun x : V → α => fun w : W => x (e w)) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun v : V => s (e.symm v)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    exact ⟨fun h v => by simpa using h (e.symm v), fun h w => by simpa using h (e w)⟩
  rw [hpre, Measure.pi_pi]
  exact Equiv.prod_comp e.symm (fun w => μ (s w))

private lemma lintegral_pi_prod {V α : Type*} [Fintype V] [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ]
    (f : V → α → ℝ≥0∞) (hf : ∀ v, Measurable (f v)) :
    ∫⁻ x : V → α, ∏ v : V, f v (x v) ∂(Measure.pi fun _ : V => μ) =
      ∏ v : V, ∫⁻ a : α, f v a ∂μ := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hmeas_e : Measurable (fun y : Fin (Fintype.card V) → α => fun v : V => y (e v)) :=
    measurable_pi_iff.mpr fun v => measurable_pi_apply (e v)
  have hprod_meas : Measurable (fun x : V → α => ∏ v : V, f v (x v)) :=
    Finset.measurable_prod _ fun v _ => (hf v).comp (measurable_pi_apply v)
  rw [← map_pi_comp_equiv μ e, lintegral_map hprod_meas hmeas_e]
  have hrew : ∀ y : Fin (Fintype.card V) → α,
      ∏ v : V, f v (y (e v)) = ∏ i : Fin (Fintype.card V), f (e.symm i) (y i) := by
    intro y
    exact (Equiv.prod_comp e.symm (fun v => f v (y (e v)))).symm.trans
      (Finset.prod_congr rfl fun i _ => by simp)
  simp_rw [hrew]
  rw [lintegral_pi_fin_prod μ (Fintype.card V) (fun i => f (e.symm i)) (fun i => hf (e.symm i))]
  exact Equiv.prod_comp e.symm (fun v => ∫⁻ a, f v a ∂μ)

private lemma pi_map_prod {V α β γ : Type*} [Fintype V]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν₁ : Measure β) (ν₂ : Measure γ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (φ : β × γ → α) (hφ : Measurable φ) (hμ : μ = (ν₁.prod ν₂).map φ) :
    Measure.pi (fun _ : V => μ) =
      ((Measure.pi fun _ : V => ν₁).prod (Measure.pi fun _ : V => ν₂)).map
        (fun p v => φ (p.1 v, p.2 v)) := by
  apply Measure.pi_eq
  intro s hs
  let Φ : (V → β) × (V → γ) → (V → α) := fun p v => φ (p.1 v, p.2 v)
  have hΦ : Measurable Φ :=
    measurable_pi_iff.mpr fun v =>
      hφ.comp (((measurable_pi_apply v).comp measurable_fst).prodMk
        ((measurable_pi_apply v).comp measurable_snd))
  rw [Measure.map_apply hΦ (MeasurableSet.univ_pi hs)]
  have h1 : ∀ p : (V → β) × (V → γ),
      (Φ ⁻¹' Set.univ.pi s).indicator (fun _ => (1 : ℝ≥0∞)) p =
        ∏ v : V, (s v).indicator (fun _ => (1 : ℝ≥0∞)) (φ (p.1 v, p.2 v)) := by
    intro p
    by_cases hp : p ∈ Φ ⁻¹' Set.univ.pi s
    · simp only [Set.indicator, hp, ↓reduceIte]
      symm
      refine Finset.prod_eq_one fun v _ => ?_
      have hv : φ (p.1 v, p.2 v) ∈ s v := hp v trivial
      simp only [hv, ↓reduceIte]
    · simp only [Set.indicator, hp, ↓reduceIte]
      simp only [Φ, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hp
      rcases hp with ⟨v, hv⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
      simp only [hv, ↓reduceIte]
  have hind_meas : ∀ v : V, Measurable (fun p : (V → β) × (V → γ) =>
      (s v).indicator (fun _ => (1 : ℝ≥0∞)) (φ (p.1 v, p.2 v))) := fun v =>
    (measurable_const.indicator (hs v)).comp
      (hφ.comp (((measurable_pi_apply v).comp measurable_fst).prodMk
        ((measurable_pi_apply v).comp measurable_snd)))
  calc ((Measure.pi fun _ : V => ν₁).prod (Measure.pi fun _ : V => ν₂)) (Φ ⁻¹' Set.univ.pi s)
      = ∫⁻ p, (Φ ⁻¹' Set.univ.pi s).indicator (fun _ => (1 : ℝ≥0∞)) p
          ∂((Measure.pi fun _ : V => ν₁).prod (Measure.pi fun _ : V => ν₂)) := by
        rw [lintegral_indicator (hΦ (MeasurableSet.univ_pi hs)), setLIntegral_const, one_mul]
    _ = ∫⁻ p, ∏ v : V, (s v).indicator (fun _ => (1 : ℝ≥0∞)) (φ (p.1 v, p.2 v))
          ∂((Measure.pi fun _ : V => ν₁).prod (Measure.pi fun _ : V => ν₂)) := by
        congr 1; funext p; exact h1 p
    _ = ∫⁻ x : V → β, ∫⁻ y : V → γ, ∏ v : V, (s v).indicator (fun _ => (1 : ℝ≥0∞)) (φ (x v, y v))
          ∂(Measure.pi fun _ : V => ν₂) ∂(Measure.pi fun _ : V => ν₁) :=
        lintegral_prod _ (Finset.measurable_prod _ fun v _ => hind_meas v).aemeasurable
    _ = ∫⁻ x : V → β, ∏ v : V, ∫⁻ c : γ, (s v).indicator (fun _ => (1 : ℝ≥0∞)) (φ (x v, c)) ∂ν₂
          ∂(Measure.pi fun _ : V => ν₁) := by
        congr 1; funext x
        exact lintegral_pi_prod ν₂ _ fun v =>
          (measurable_const.indicator (hs v)).comp (hφ.comp (measurable_const.prodMk measurable_id))
    _ = ∏ v : V, ∫⁻ b : β, ∫⁻ c : γ, (s v).indicator (fun _ => (1 : ℝ≥0∞)) (φ (b, c)) ∂ν₂ ∂ν₁ :=
        lintegral_pi_prod ν₁ _ fun v =>
          ((measurable_const.indicator (hs v)).comp hφ).lintegral_prod_right'
    _ = ∏ v : V, ∫⁻ q : β × γ, (s v).indicator (fun _ => (1 : ℝ≥0∞)) (φ q) ∂(ν₁.prod ν₂) := by
        refine Finset.prod_congr rfl fun v _ =>
          (lintegral_prod _ ((measurable_const.indicator (hs v)).comp hφ).aemeasurable).symm
    _ = ∏ v : V, μ (s v) := by
        refine Finset.prod_congr rfl fun v _ => ?_
        rw [hμ, Measure.map_apply hφ (hs v), ← one_mul ((ν₁.prod ν₂) (φ ⁻¹' s v)),
          ← setLIntegral_const, ← lintegral_indicator (hφ (hs v))]
        refine lintegral_congr fun q => ?_
        by_cases hq : φ q ∈ s v <;> simp [Set.indicator, hq]

private lemma uniformSpin_three_eq_map_quad_reordered :
    uniformSpin 3 =
      ((uniformIcc01.prod uniformIcc01).prod (uniformBool.prod (uniformBool.prod uniformBool))).map
        (fun p => sphereSpinFromSpin2 p.1.1 p.2.1 (circleSpinFromQuad p.1.2 p.2.2.1 p.2.2.2)) := by
  have hm_assoc : Measurable (fun p : ℝ × (Bool × Bool) => ((p.1, p.2.1), p.2.2)) :=
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd)
  have hm_r : Measurable (fun p : (ℝ × Bool) × (ℝ × (Bool × Bool)) =>
      (p.1, ((p.2.1, p.2.2.1), p.2.2.2))) :=
    measurable_fst.prodMk (hm_assoc.comp measurable_snd)
  have hm_int : Measurable (fun p : (ℝ × ℝ) × (Bool × (Bool × Bool)) =>
      ((p.1.1, p.2.1), (p.1.2, p.2.2))) :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  have h1 : (uniformIcc01.prod uniformBool).prod ((uniformIcc01.prod uniformBool).prod uniformBool) =
      ((uniformIcc01.prod uniformIcc01).prod (uniformBool.prod (uniformBool.prod uniformBool))).map
        (fun p => ((p.1.1, p.2.1), ((p.1.2, p.2.2.1), p.2.2.2))) := by
    rw [prod_assoc_map uniformIcc01 uniformBool uniformBool,
      prod_map_right (uniformIcc01.prod uniformBool)
        (uniformIcc01.prod (uniformBool.prod uniformBool)) hm_assoc,
      prod_interchange uniformIcc01 uniformIcc01 uniformBool (uniformBool.prod uniformBool),
      Measure.map_map hm_r hm_int]
    congr 1
  have hm_outer : Measurable (fun p : (ℝ × Bool) × ((ℝ × Bool) × Bool) =>
      sphereSpinFromSpin2 p.1.1 p.1.2 (circleSpinFromQuad p.2.1.1 p.2.1.2 p.2.2)) :=
    (continuous_sphereSpinFromSpin2.comp
      (continuous_fst.prodMk (continuous_circleSpinFromQuad.comp continuous_snd))).measurable
  have hm_inner : Measurable (fun p : (ℝ × ℝ) × (Bool × (Bool × Bool)) =>
      ((p.1.1, p.2.1), ((p.1.2, p.2.2.1), p.2.2.2))) :=
    hm_r.comp hm_int
  rw [uniformSpin_three_eq_map_quad, h1, Measure.map_map hm_outer hm_inner]
  congr 1

private lemma refMeasure_two_eq_map_quad {d : ℕ} (Λ : Finset (Site d)) :
    let eΛ : Λ ≃ Fin Λ.card := Fintype.equivFinOfCardEq (Fintype.card_coe Λ)
    refMeasure Λ 2 =
      ((uniformCube Λ.card).prod ((uniformBoolPi Λ).prod (uniformBoolPi Λ))).map
        (fun p x => circleSpinFromQuad (p.1 (eΛ x)) (p.2.1 x) (p.2.2 x)) := by
  intro eΛ
  have hm_assoc : Measurable (fun p : ℝ × (Bool × Bool) => ((p.1, p.2.1), p.2.2)) :=
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd)
  have h1 : uniformSpin 2 = (uniformIcc01.prod (uniformBool.prod uniformBool)).map
      (fun p => circleSpinFromQuad p.1 p.2.1 p.2.2) := by
    rw [uniformSpin_two_eq_map_quad, prod_assoc_map uniformIcc01 uniformBool uniformBool,
      Measure.map_map continuous_circleSpinFromQuad.measurable hm_assoc]
    rfl
  have hΦ₁ : Measurable (fun p : ℝ × (Bool × Bool) => circleSpinFromQuad p.1 p.2.1 p.2.2) :=
    continuous_circleSpinFromQuad.measurable.comp hm_assoc
  have hstep1 : refMeasure Λ 2 =
      ((Measure.pi fun _ : Λ => uniformIcc01).prod
        (Measure.pi fun _ : Λ => uniformBool.prod uniformBool)).map
        (fun p x => circleSpinFromQuad (p.1 x) (p.2 x).1 (p.2 x).2) :=
    pi_map_prod (uniformSpin 2) uniformIcc01 (uniformBool.prod uniformBool) _ hΦ₁ h1
  have hstep2 : Measure.pi (fun _ : Λ => uniformBool.prod uniformBool) =
      ((uniformBoolPi Λ).prod (uniformBoolPi Λ)).map (fun q x => (q.1 x, q.2 x)) :=
    pi_map_prod (uniformBool.prod uniformBool) uniformBool uniformBool id measurable_id Measure.map_id.symm
  have hstep3 : Measure.pi (fun _ : Λ => uniformIcc01) =
      (uniformCube Λ.card).map (fun u (x : Λ) => u (eΛ x)) :=
    (map_pi_comp_equiv uniformIcc01 eΛ).symm
  have hm_u : Measurable (fun u : Fin Λ.card → ℝ => fun x : Λ => u (eΛ x)) :=
    measurable_pi_iff.mpr fun x => measurable_pi_apply (eΛ x)
  have hm_b : Measurable (fun q : (Λ → Bool) × (Λ → Bool) => fun x : Λ => (q.1 x, q.2 x)) :=
    measurable_pi_iff.mpr fun x =>
      ((measurable_pi_apply x).comp measurable_fst).prodMk ((measurable_pi_apply x).comp measurable_snd)
  have hm_outer : Measurable (fun p : (Λ → ℝ) × (Λ → Bool × Bool) =>
      fun x : Λ => circleSpinFromQuad (p.1 x) (p.2 x).1 (p.2 x).2) := by
    refine measurable_pi_iff.mpr fun x => ?_
    have harg : Measurable (fun p : (Λ → ℝ) × (Λ → Bool × Bool) => (p.1 x, p.2 x)) :=
      ((measurable_pi_apply x).comp measurable_fst).prodMk
        ((measurable_pi_apply x).comp measurable_snd)
    exact hΦ₁.comp harg
  have hm_l_wrap : Measurable (fun p : (Fin Λ.card → ℝ) × (Λ → Bool × Bool) =>
      (fun x : Λ => p.1 (eΛ x), p.2)) :=
    (hm_u.comp measurable_fst).prodMk measurable_snd
  have hm_r_wrap : Measurable (fun p : (Fin Λ.card → ℝ) × ((Λ → Bool) × (Λ → Bool)) =>
      (p.1, fun x : Λ => (p.2.1 x, p.2.2 x))) :=
    measurable_fst.prodMk (hm_b.comp measurable_snd)
  rw [hstep1, hstep2, hstep3,
    prod_map_left (uniformCube Λ.card) _ hm_u,
    prod_map_right (uniformCube Λ.card) ((uniformBoolPi Λ).prod (uniformBoolPi Λ)) hm_b,
    Measure.map_map hm_outer hm_l_wrap,
    Measure.map_map (hm_outer.comp hm_l_wrap) hm_r_wrap]
  congr 1

set_option maxHeartbeats 400000 in
private lemma refMeasure_three_eq_map_cyl {d : ℕ} (Λ : Finset (Site d)) :
    let eΛ : Λ ≃ Fin Λ.card := Fintype.equivFinOfCardEq (Fintype.card_coe Λ)
    refMeasure Λ 3 =
      ((uniformCube Λ.card).prod ((uniformBoolPi Λ).prod (angleProdMeasure Λ))).map
        (fun p x => sphereSpinFromSpin2 (p.1 (eΛ x)) (p.2.1 x) (circleSpin (p.2.2 x))) := by
  intro eΛ
  haveI : IsProbabilityMeasure circleAngleLaw := circleAngleLaw_isProbabilityMeasure
  have hm_cyl : Measurable (fun p : (ℝ × Bool) × ℝ =>
      sphereSpinFromSpin2 p.1.1 p.1.2 (circleSpin p.2)) :=
    (continuous_sphereSpinFromSpin2.comp
      (continuous_fst.prodMk (continuous_circleSpin.comp continuous_snd))).measurable
  have hm_assoc : Measurable (fun p : ℝ × (Bool × ℝ) => ((p.1, p.2.1), p.2.2)) :=
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd)
  have h1 : uniformSpin 3 = (uniformIcc01.prod (uniformBool.prod circleAngleLaw)).map
      (fun p => sphereSpinFromSpin2 p.1 p.2.1 (circleSpin p.2.2)) := by
    rw [uniformSpin_three_eq_map_cyl, prod_assoc_map uniformIcc01 uniformBool circleAngleLaw,
      Measure.map_map hm_cyl hm_assoc]
    refine congrArg (fun f => Measure.map f _) ?_
    funext p; rfl
  have hΦ₁ : Measurable (fun p : ℝ × (Bool × ℝ) => sphereSpinFromSpin2 p.1 p.2.1 (circleSpin p.2.2)) := by
    have hc1 : Continuous (fun p : ℝ × (Bool × ℝ) => ((p.1, p.2.1), circleSpin p.2.2)) :=
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
        (continuous_circleSpin.comp (continuous_snd.comp continuous_snd))
    exact (continuous_sphereSpinFromSpin2.comp hc1).measurable
  have hstep1 : refMeasure Λ 3 =
      ((Measure.pi fun _ : Λ => uniformIcc01).prod
        (Measure.pi fun _ : Λ => uniformBool.prod circleAngleLaw)).map
        (fun p x => sphereSpinFromSpin2 (p.1 x) (p.2 x).1 (circleSpin (p.2 x).2)) :=
    pi_map_prod (uniformSpin 3) uniformIcc01 (uniformBool.prod circleAngleLaw) _ hΦ₁ h1
  have hstep2 : Measure.pi (fun _ : Λ => uniformBool.prod circleAngleLaw) =
      ((uniformBoolPi Λ).prod (angleProdMeasure Λ)).map (fun q x => (q.1 x, q.2 x)) :=
    pi_map_prod (uniformBool.prod circleAngleLaw) uniformBool circleAngleLaw id measurable_id Measure.map_id.symm
  have hstep3 : Measure.pi (fun _ : Λ => uniformIcc01) =
      (uniformCube Λ.card).map (fun u (x : Λ) => u (eΛ x)) :=
    (map_pi_comp_equiv uniformIcc01 eΛ).symm
  have hm_u : Measurable (fun u : Fin Λ.card → ℝ => fun x : Λ => u (eΛ x)) :=
    measurable_pi_iff.mpr fun x => measurable_pi_apply (eΛ x)
  have hm_b : Measurable (fun q : (Λ → Bool) × (Λ → ℝ) => fun x : Λ => (q.1 x, q.2 x)) :=
    measurable_pi_iff.mpr fun x =>
      ((measurable_pi_apply x).comp measurable_fst).prodMk ((measurable_pi_apply x).comp measurable_snd)
  have hm_outer : Measurable (fun p : (Λ → ℝ) × (Λ → Bool × ℝ) =>
      fun x : Λ => sphereSpinFromSpin2 (p.1 x) (p.2 x).1 (circleSpin (p.2 x).2)) := by
    refine measurable_pi_iff.mpr fun x => ?_
    have harg : Measurable (fun p : (Λ → ℝ) × (Λ → Bool × ℝ) => (p.1 x, p.2 x)) :=
      ((measurable_pi_apply x).comp measurable_fst).prodMk
        ((measurable_pi_apply x).comp measurable_snd)
    change Measurable ((fun q : ℝ × (Bool × ℝ) => sphereSpinFromSpin2 q.1 q.2.1 (circleSpin q.2.2)) ∘
      (fun p : (Λ → ℝ) × (Λ → Bool × ℝ) => (p.1 x, p.2 x)))
    exact hΦ₁.comp harg
  have hm_l_wrap : Measurable (fun p : (Fin Λ.card → ℝ) × (Λ → Bool × ℝ) =>
      (fun x : Λ => p.1 (eΛ x), p.2)) :=
    (hm_u.comp measurable_fst).prodMk measurable_snd
  have hm_r_wrap : Measurable (fun p : (Fin Λ.card → ℝ) × ((Λ → Bool) × (Λ → ℝ)) =>
      (p.1, fun x : Λ => (p.2.1 x, p.2.2 x))) :=
    measurable_fst.prodMk (hm_b.comp measurable_snd)
  rw [hstep1, hstep2, hstep3,
    prod_map_left (uniformCube Λ.card) _ hm_u,
    prod_map_right (uniformCube Λ.card) ((uniformBoolPi Λ).prod (angleProdMeasure Λ)) hm_b,
    Measure.map_map hm_outer hm_l_wrap,
    Measure.map_map (hm_outer.comp hm_l_wrap) hm_r_wrap]
  refine congrArg (fun f => Measure.map f _) ?_
  funext p x; rfl

set_option maxHeartbeats 400000 in
private lemma refMeasure_three_eq_map_quad {d : ℕ} (Λ : Finset (Site d)) :
    let eΛ : Λ ≃ Fin Λ.card := Fintype.equivFinOfCardEq (Fintype.card_coe Λ)
    refMeasure Λ 3 =
      (((uniformCube Λ.card).prod (uniformCube Λ.card)).prod
        ((uniformBoolPi Λ).prod ((uniformBoolPi Λ).prod (uniformBoolPi Λ)))).map
        (fun p x => sphereSpinFromSpin2 (p.1.1 (eΛ x)) (p.2.1 x)
          (circleSpinFromQuad (p.1.2 (eΛ x)) (p.2.2.1 x) (p.2.2.2 x))) := by
  intro eΛ
  have hΦ₁ : Measurable (fun p : (ℝ × ℝ) × (Bool × (Bool × Bool)) =>
      sphereSpinFromSpin2 p.1.1 p.2.1 (circleSpinFromQuad p.1.2 p.2.2.1 p.2.2.2)) := by
    have hc1 : Continuous (fun p : (ℝ × ℝ) × (Bool × (Bool × Bool)) =>
        ((p.1.2, p.2.2.1), p.2.2.2)) :=
      ((continuous_snd.comp continuous_fst).prodMk
        (continuous_fst.comp (continuous_snd.comp continuous_snd))).prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_snd))
    have hc2 : Continuous (fun p : (ℝ × ℝ) × (Bool × (Bool × Bool)) =>
        circleSpinFromQuad p.1.2 p.2.2.1 p.2.2.2) :=
      continuous_circleSpinFromQuad.comp hc1
    have hc3 : Continuous (fun p : (ℝ × ℝ) × (Bool × (Bool × Bool)) =>
        ((p.1.1, p.2.1), circleSpinFromQuad p.1.2 p.2.2.1 p.2.2.2)) :=
      ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)).prodMk hc2
    exact (continuous_sphereSpinFromSpin2.comp hc3).measurable
  have hstep1 : refMeasure Λ 3 =
      ((Measure.pi fun _ : Λ => uniformIcc01.prod uniformIcc01).prod
        (Measure.pi fun _ : Λ => uniformBool.prod (uniformBool.prod uniformBool))).map
        (fun p x => sphereSpinFromSpin2 (p.1 x).1 (p.2 x).1
          (circleSpinFromQuad (p.1 x).2 (p.2 x).2.1 (p.2 x).2.2)) :=
    pi_map_prod (uniformSpin 3) (uniformIcc01.prod uniformIcc01)
      (uniformBool.prod (uniformBool.prod uniformBool)) _ hΦ₁ uniformSpin_three_eq_map_quad_reordered
  have hstep2_l : Measure.pi (fun _ : Λ => uniformIcc01.prod uniformIcc01) =
      ((uniformCube Λ.card).prod (uniformCube Λ.card)).map
        (fun q x => (q.1 (eΛ x), q.2 (eΛ x))) := by
    have ha := pi_map_prod (uniformIcc01.prod uniformIcc01) uniformIcc01 uniformIcc01
      id measurable_id Measure.map_id.symm (V := Λ)
    have hb : Measure.pi (fun _ : Λ => uniformIcc01) =
        (uniformCube Λ.card).map (fun u (x : Λ) => u (eΛ x)) :=
      (map_pi_comp_equiv uniformIcc01 eΛ).symm
    have hm_u : Measurable (fun u : Fin Λ.card → ℝ => fun x : Λ => u (eΛ x)) :=
      measurable_pi_iff.mpr fun x => measurable_pi_apply (eΛ x)
    have hm_p : Measurable (fun q : (Λ → ℝ) × (Λ → ℝ) => fun x : Λ => (q.1 x, q.2 x)) :=
      measurable_pi_iff.mpr fun x =>
        ((measurable_pi_apply x).comp measurable_fst).prodMk ((measurable_pi_apply x).comp measurable_snd)
    have hm_lw : Measurable (fun q : (Fin Λ.card → ℝ) × (Λ → ℝ) => (fun x : Λ => q.1 (eΛ x), q.2)) :=
      (hm_u.comp measurable_fst).prodMk measurable_snd
    have hm_rw : Measurable (fun q : (Fin Λ.card → ℝ) × (Fin Λ.card → ℝ) =>
        (q.1, fun x : Λ => q.2 (eΛ x))) :=
      measurable_fst.prodMk (hm_u.comp measurable_snd)
    rw [ha, hb]
    simp only [id_eq]
    rw [prod_map_left (uniformCube Λ.card) _ hm_u,
      prod_map_right (uniformCube Λ.card) (uniformCube Λ.card) hm_u,
      Measure.map_map hm_p hm_lw,
      Measure.map_map (hm_p.comp hm_lw) hm_rw]
    refine congrArg (fun f => Measure.map f _) ?_
    funext q x; rfl
  have hstep2_r : Measure.pi (fun _ : Λ => uniformBool.prod (uniformBool.prod uniformBool)) =
      ((uniformBoolPi Λ).prod ((uniformBoolPi Λ).prod (uniformBoolPi Λ))).map
        (fun q x => (q.1 x, (q.2.1 x, q.2.2 x))) := by
    have ha := pi_map_prod (uniformBool.prod (uniformBool.prod uniformBool))
      uniformBool (uniformBool.prod uniformBool) id measurable_id Measure.map_id.symm (V := Λ)
    have hb := pi_map_prod (uniformBool.prod uniformBool)
      uniformBool uniformBool id measurable_id Measure.map_id.symm (V := Λ)
    have hm_b2 : Measurable (fun q : (Λ → Bool) × (Λ → Bool) => fun x : Λ => (q.1 x, q.2 x)) :=
      measurable_pi_iff.mpr fun x =>
        ((measurable_pi_apply x).comp measurable_fst).prodMk ((measurable_pi_apply x).comp measurable_snd)
    have hm_b3 : Measurable (fun q : (Λ → Bool) × (Λ → Bool × Bool) => fun x : Λ => (q.1 x, q.2 x)) :=
      measurable_pi_iff.mpr fun x =>
        ((measurable_pi_apply x).comp measurable_fst).prodMk ((measurable_pi_apply x).comp measurable_snd)
    have hm_b2w : Measurable (fun q : (Λ → Bool) × ((Λ → Bool) × (Λ → Bool)) =>
        (q.1, fun x : Λ => (q.2.1 x, q.2.2 x))) :=
      measurable_fst.prodMk (hm_b2.comp measurable_snd)
    rw [ha, hb]
    simp only [id_eq]
    change (((uniformBoolPi Λ).prod (((uniformBoolPi Λ).prod (uniformBoolPi Λ)).map
      (fun p v => (p.1 v, p.2 v)))).map (fun p v => (p.1 v, p.2 v))) = _
    rw [prod_map_right (uniformBoolPi Λ) ((uniformBoolPi Λ).prod (uniformBoolPi Λ)) hm_b2,
      Measure.map_map hm_b3 hm_b2w]
    refine congrArg (fun f => Measure.map f _) ?_
    funext q x; rfl
  have hm_l : Measurable (fun q : (Fin Λ.card → ℝ) × (Fin Λ.card → ℝ) =>
      fun x : Λ => (q.1 (eΛ x), q.2 (eΛ x))) :=
    measurable_pi_iff.mpr fun x =>
      ((measurable_pi_apply (eΛ x)).comp measurable_fst).prodMk
        ((measurable_pi_apply (eΛ x)).comp measurable_snd)
  have hm_r : Measurable (fun q : (Λ → Bool) × ((Λ → Bool) × (Λ → Bool)) =>
      fun x : Λ => (q.1 x, (q.2.1 x, q.2.2 x))) :=
    measurable_pi_iff.mpr fun x =>
      ((measurable_pi_apply x).comp measurable_fst).prodMk
        (((measurable_pi_apply x).comp (measurable_fst.comp measurable_snd)).prodMk
          ((measurable_pi_apply x).comp (measurable_snd.comp measurable_snd)))
  have hm_outer : Measurable (fun p : (Λ → ℝ × ℝ) × (Λ → Bool × (Bool × Bool)) =>
      fun x : Λ => sphereSpinFromSpin2 (p.1 x).1 (p.2 x).1
        (circleSpinFromQuad (p.1 x).2 (p.2 x).2.1 (p.2 x).2.2)) := by
    refine measurable_pi_iff.mpr fun x => ?_
    have harg : Measurable (fun p : (Λ → ℝ × ℝ) × (Λ → Bool × (Bool × Bool)) => (p.1 x, p.2 x)) :=
      ((measurable_pi_apply x).comp measurable_fst).prodMk
        ((measurable_pi_apply x).comp measurable_snd)
    change Measurable ((fun q : (ℝ × ℝ) × (Bool × (Bool × Bool)) =>
      sphereSpinFromSpin2 q.1.1 q.2.1 (circleSpinFromQuad q.1.2 q.2.2.1 q.2.2.2)) ∘
      (fun p : (Λ → ℝ × ℝ) × (Λ → Bool × (Bool × Bool)) => (p.1 x, p.2 x)))
    exact hΦ₁.comp harg
  have hm_lw : Measurable (fun p : ((Fin Λ.card → ℝ) × (Fin Λ.card → ℝ)) × (Λ → Bool × (Bool × Bool)) =>
      (fun x : Λ => (p.1.1 (eΛ x), p.1.2 (eΛ x)), p.2)) :=
    (hm_l.comp measurable_fst).prodMk measurable_snd
  have hm_rw : Measurable (fun p : ((Fin Λ.card → ℝ) × (Fin Λ.card → ℝ)) ×
      ((Λ → Bool) × ((Λ → Bool) × (Λ → Bool))) =>
      (p.1, fun x : Λ => (p.2.1 x, (p.2.2.1 x, p.2.2.2 x)))) :=
    measurable_fst.prodMk (hm_r.comp measurable_snd)
  rw [hstep1, hstep2_l, hstep2_r,
    prod_map_left ((uniformCube Λ.card).prod (uniformCube Λ.card)) _ hm_l,
    prod_map_right ((uniformCube Λ.card).prod (uniformCube Λ.card))
      ((uniformBoolPi Λ).prod ((uniformBoolPi Λ).prod (uniformBoolPi Λ))) hm_r,
    Measure.map_map hm_outer hm_lw,
    Measure.map_map (hm_outer.comp hm_lw) hm_rw]
  refine congrArg (fun f => Measure.map f _) ?_
  funext p x; rfl

private def ampMap (n : ℕ) (t : ℝ) : ℝ :=
  if n = 2 then phi2Clamp t else idClamp t

private lemma continuous_ampMap (n : ℕ) : Continuous (ampMap n) := by
  unfold ampMap
  split_ifs
  · exact continuous_phi2Clamp
  · exact continuous_idClamp

private lemma monotone_ampMap (n : ℕ) : Monotone (ampMap n) := by
  unfold ampMap
  split_ifs
  · exact monotone_phi2Clamp
  · exact monotone_idClamp

private lemma ampMap_Ioo (n : ℕ) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    0 < ampMap n t ∧ ampMap n t < 1 := by
  unfold ampMap
  split_ifs
  · exact phi2Clamp_Ioo h0 h1
  · exact idClamp_Ioo h0 h1

set_option maxHeartbeats 800000 in
private lemma gibbs_amp_u_density_aux {d n : ℕ} [NeZero n] {Aux : Type*} [MeasurableSpace Aux]
    (aux : Measure Aux) [IsProbabilityMeasure aux]
    {β : ℝ} (hβ : 0 ≤ β) (Λ : Finset (Site d))
    (η : Measure (Config d n)) (hG : IsZeroFieldGibbsState β η)
    (eΛ : Λ ≃ Fin Λ.card) (e0 : Spin n)
    (Φ : (Fin Λ.card → ℝ) × Aux → (Λ → Spin n)) (hΦ_m : Measurable Φ)
    (href : refMeasure Λ n = ((uniformCube Λ.card).prod aux).map Φ)
    (H : (Fin Λ.card → ℝ) → ℝ)
    (C_Λ : ℝ) (hC_pos : 0 < C_Λ)
    (hfactor : ∀ u : Fin Λ.card → ℝ,
      ∫ a : Aux, Real.exp (freeEdgeEnergy β Λ (Φ (u, a))) ∂aux = C_Λ * Real.exp (H u))
    (hamp_eq : ∀ p : (Fin Λ.card → ℝ) × Aux,
      (fun x : Λ => |spinDot e0 (Φ p x)|) = fun x : Λ => ampMap n (p.1 (eΛ x))) :
    let M : ℝ := β * ((boundaryEdges Λ).card : ℝ)
    let Z : ℝ := ∫ u, Real.exp (H u) ∂(uniformCube Λ.card)
    Measurable H ∧
    (∃ B : ℝ, ∀ u, |H u| ≤ B) ∧
    ∃ p : (Fin Λ.card → ℝ) → ℝ,
      Measurable p ∧
      (∫ u, p u ∂(uniformCube Λ.card) = 1) ∧
      (∀ u, Real.exp (-2 * M) * (Real.exp (H u) / Z) ≤ p u ∧
            p u ≤ Real.exp (2 * M) * (Real.exp (H u) / Z)) ∧
      ((uniformCube Λ.card).withDensity (fun u => ENNReal.ofReal (p u))).map
          (fun u (x : Λ) => ampMap n (u (eΛ x))) =
        η.map (fun ω (x : Λ) => ampField e0 ω x.1) := by
  haveI : IsProbabilityMeasure η := hG.1
  set M : ℝ := β * ((boundaryEdges Λ).card : ℝ)
  set E_bd : ℝ := |β| * ((internalEdges Λ).card : ℝ)
  set Z : ℝ := ∫ u, Real.exp (H u) ∂(uniformCube Λ.card)
  obtain ⟨W_enn, hW_enn_def⟩ : ∃ W_enn : (Fin Λ.card → ℝ) → ℝ≥0∞,
      W_enn = fun u => ∫⁻ a : Aux, ENNReal.ofReal (Real.exp (freeEdgeEnergy β Λ (Φ (u, a)))) ∂aux :=
    ⟨_, rfl⟩
  have hE_m : Measurable (fun p : (Fin Λ.card → ℝ) × Aux =>
      Real.exp (freeEdgeEnergy β Λ (Φ p))) :=
    (Real.continuous_exp.comp (continuous_freeEdgeEnergy β Λ)).measurable.comp hΦ_m
  have hW_meas : Measurable W_enn := by
    rw [hW_enn_def]; exact (ENNReal.continuous_ofReal.measurable.comp hE_m).lintegral_prod_right'
  have hW_eq : ∀ u : Fin Λ.card → ℝ, W_enn u = ENNReal.ofReal (C_Λ * Real.exp (H u)) := by
    intro u
    rw [hW_enn_def]
    have hmu : Measurable (fun a : Aux => Real.exp (freeEdgeEnergy β Λ (Φ (u, a)))) :=
      hE_m.comp (measurable_const.prodMk measurable_id)
    have hint : Integrable (fun a : Aux => Real.exp (freeEdgeEnergy β Λ (Φ (u, a)))) aux := by
      refine Integrable.of_bound hmu.aestronglyMeasurable (Real.exp E_bd) (Filter.Eventually.of_forall fun a => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (abs_le.mp (abs_freeEdgeEnergy_le β Λ _)).2
    rw [← hfactor u, ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  have hH_eq : ∀ u : Fin Λ.card → ℝ, H u = Real.log ((W_enn u).toReal / C_Λ) := by
    intro u
    rw [hW_eq u, ENNReal.toReal_ofReal (mul_pos hC_pos (Real.exp_pos _)).le,
      mul_div_cancel_left₀ _ (ne_of_gt hC_pos), Real.log_exp]
  have hH_meas : Measurable H := by
    have : H = fun u => Real.log ((W_enn u).toReal / C_Λ) := funext hH_eq
    rw [this]
    exact Real.measurable_log.comp ((ENNReal.measurable_toReal.comp hW_meas).div measurable_const)
  have hW_bd : ∀ u : Fin Λ.card → ℝ,
      Real.exp (-E_bd) ≤ C_Λ * Real.exp (H u) ∧ C_Λ * Real.exp (H u) ≤ Real.exp E_bd := by
    intro u
    have hmu : Measurable (fun a : Aux => Real.exp (freeEdgeEnergy β Λ (Φ (u, a)))) :=
      hE_m.comp (measurable_const.prodMk measurable_id)
    have hint : Integrable (fun a : Aux => Real.exp (freeEdgeEnergy β Λ (Φ (u, a)))) aux := by
      refine Integrable.of_bound hmu.aestronglyMeasurable (Real.exp E_bd) (Filter.Eventually.of_forall fun a => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (abs_le.mp (abs_freeEdgeEnergy_le β Λ _)).2
    rw [← hfactor u]
    constructor
    · calc Real.exp (-E_bd) = ∫ _a : Aux, Real.exp (-E_bd) ∂aux := by simp
        _ ≤ ∫ a : Aux, Real.exp (freeEdgeEnergy β Λ (Φ (u, a))) ∂aux :=
            integral_mono (integrable_const _) hint fun a =>
              Real.exp_le_exp.mpr (abs_le.mp (abs_freeEdgeEnergy_le β Λ _)).1
    · calc ∫ a : Aux, Real.exp (freeEdgeEnergy β Λ (Φ (u, a))) ∂aux
          ≤ ∫ _a : Aux, Real.exp E_bd ∂aux :=
            integral_mono hint (integrable_const _) fun a =>
              Real.exp_le_exp.mpr (abs_le.mp (abs_freeEdgeEnergy_le β Λ _)).2
        _ = Real.exp E_bd := by simp
  have hH_bd : ∃ B : ℝ, ∀ u, |H u| ≤ B := by
    refine ⟨E_bd + |Real.log C_Λ|, fun u => ?_⟩
    have h1 := Real.log_le_log (Real.exp_pos _) (hW_bd u).1
    have h2 := Real.log_le_log (mul_pos hC_pos (Real.exp_pos _)) (hW_bd u).2
    rw [Real.log_exp, Real.log_mul (ne_of_gt hC_pos) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at h1 h2
    rw [abs_le]
    have hl := abs_le.mp (le_refl |Real.log C_Λ|)
    constructor <;> linarith
  have hexpH_int : Integrable (fun u => Real.exp (H u)) (uniformCube Λ.card) := by
    refine Integrable.of_bound (Real.continuous_exp.measurable.comp hH_meas).aestronglyMeasurable
      (Real.exp E_bd / C_Λ) (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), le_div_iff₀' hC_pos]
    exact (hW_bd u).2
  have hZ_pos : 0 < Z := by
    have hle : Real.exp (-E_bd) / C_Λ ≤ Z := by
      calc Real.exp (-E_bd) / C_Λ
          = ∫ _u, (Real.exp (-E_bd) / C_Λ) ∂(uniformCube Λ.card) := by simp
        _ ≤ Z := integral_mono (integrable_const _) hexpH_int fun u => by
            rw [div_le_iff₀' hC_pos]; exact (hW_bd u).1
    exact lt_of_lt_of_le (div_pos (Real.exp_pos _) hC_pos) hle
  have hZf_eq : freePartitionΛ n β Λ = C_Λ * Z := by
    have hint_f : Integrable (fun σ : Λ → Spin n => Real.exp (freeEdgeEnergy β Λ σ))
        (refMeasure Λ n) :=
      (Real.continuous_exp.comp (continuous_freeEdgeEnergy β Λ)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h1 : ENNReal.ofReal (freePartitionΛ n β Λ) = ENNReal.ofReal (C_Λ * Z) := by
      calc ENNReal.ofReal (freePartitionΛ n β Λ)
          = ∫⁻ σ, ENNReal.ofReal (Real.exp (freeEdgeEnergy β Λ σ)) ∂(refMeasure Λ n) :=
            ofReal_integral_eq_lintegral_ofReal hint_f (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
        _ = ∫⁻ q, ENNReal.ofReal (Real.exp (freeEdgeEnergy β Λ (Φ q))) ∂((uniformCube Λ.card).prod aux) := by
            have hσ_m : Measurable (fun σ : Λ → Spin n => ENNReal.ofReal (Real.exp (freeEdgeEnergy β Λ σ))) :=
              ENNReal.continuous_ofReal.measurable.comp
                (Real.continuous_exp.comp (continuous_freeEdgeEnergy β Λ)).measurable
            rw [href, lintegral_map hσ_m hΦ_m]
        _ = ∫⁻ u, W_enn u ∂(uniformCube Λ.card) := by
            rw [hW_enn_def]
            exact lintegral_prod _ (ENNReal.continuous_ofReal.measurable.comp hE_m).aemeasurable
        _ = ∫⁻ u, ENNReal.ofReal (C_Λ * Real.exp (H u)) ∂(uniformCube Λ.card) := by
            congr 1; funext u; exact hW_eq u
        _ = ENNReal.ofReal (∫ u, C_Λ * Real.exp (H u) ∂(uniformCube Λ.card)) :=
            (ofReal_integral_eq_lintegral_ofReal (hexpH_int.const_mul C_Λ)
              (Filter.Eventually.of_forall fun _ => (mul_pos hC_pos (Real.exp_pos _)).le)).symm
        _ = ENNReal.ofReal (C_Λ * Z) := by rw [integral_const_mul]
    have h1' := congrArg ENNReal.toReal h1
    have hZf_nn : 0 ≤ freePartitionΛ n β Λ := (freePartitionΛ_pos (n := n) β Λ).le
    rw [ENNReal.toReal_ofReal hZf_nn,
      ENNReal.toReal_ofReal (mul_pos hC_pos hZ_pos).le] at h1'
    exact h1'
  rcases gibbs_restrictΛ_eq_withDensity hβ Λ η hG with ⟨h, hh_meas, hh_bd, hη_eq⟩
  obtain ⟨w, hw_def⟩ : ∃ w : (Λ → Spin n) → ℝ,
      w = fun σ => h σ * (Real.exp (freeEdgeEnergy β Λ σ) / freePartitionΛ n β Λ) := ⟨_, rfl⟩
  have hw_meas : Measurable (fun σ : Λ → Spin n => ENNReal.ofReal (w σ)) := by
    rw [hw_def]
    exact ENNReal.continuous_ofReal.measurable.comp
      (hh_meas.mul ((Real.continuous_exp.comp (continuous_freeEdgeEnergy β Λ)).measurable.div measurable_const))
  obtain ⟨p_enn, hp_enn_def⟩ : ∃ p_enn : (Fin Λ.card → ℝ) → ℝ≥0∞,
      p_enn = fun u => ∫⁻ a : Aux, ENNReal.ofReal (w (Φ (u, a))) ∂aux := ⟨_, rfl⟩
  have hp_enn_meas : Measurable p_enn := by
    rw [hp_enn_def]; exact (hw_meas.comp hΦ_m).lintegral_prod_right'
  obtain ⟨p, hp_def⟩ : ∃ p : (Fin Λ.card → ℝ) → ℝ, p = fun u => (p_enn u).toReal := ⟨_, rfl⟩
  have hp_meas : Measurable p := by rw [hp_def]; exact ENNReal.measurable_toReal.comp hp_enn_meas
  have hZf_pos : 0 < freePartitionΛ n β Λ := freePartitionΛ_pos β Λ
  have hp_enn_bd : ∀ u : Fin Λ.card → ℝ,
      ENNReal.ofReal (Real.exp (-2 * M) * (Real.exp (H u) / Z)) ≤ p_enn u ∧
      p_enn u ≤ ENNReal.ofReal (Real.exp (2 * M) * (Real.exp (H u) / Z)) := by
    intro u
    have hfrac : (freePartitionΛ n β Λ)⁻¹ * (C_Λ * Real.exp (H u)) = Real.exp (H u) / Z := by
      rw [hZf_eq]; field_simp
    have hW_div : ∫⁻ a : Aux, ENNReal.ofReal (Real.exp (freeEdgeEnergy β Λ (Φ (u, a))) / freePartitionΛ n β Λ) ∂aux =
        ENNReal.ofReal (Real.exp (H u) / Z) := by
      have heq : (fun a : Aux => ENNReal.ofReal (Real.exp (freeEdgeEnergy β Λ (Φ (u, a))) / freePartitionΛ n β Λ)) =
          fun a => ENNReal.ofReal ((freePartitionΛ n β Λ)⁻¹) *
            ENNReal.ofReal (Real.exp (freeEdgeEnergy β Λ (Φ (u, a)))) := by
        funext a
        rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hZf_pos.le)]
      have hm_e : Measurable (fun a : Aux => ENNReal.ofReal (Real.exp (freeEdgeEnergy β Λ (Φ (u, a))))) :=
        (ENNReal.continuous_ofReal.measurable.comp hE_m).comp (measurable_const.prodMk measurable_id)
      rw [heq, lintegral_const_mul _ hm_e, ← congrFun hW_enn_def u, hW_eq u,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hZf_pos.le), hfrac]
    have hm_div : Measurable (fun a : Aux =>
        ENNReal.ofReal (Real.exp (freeEdgeEnergy β Λ (Φ (u, a))) / freePartitionΛ n β Λ)) :=
      ENNReal.continuous_ofReal.measurable.comp
        ((hE_m.comp (measurable_const.prodMk measurable_id)).div measurable_const)
    constructor
    · calc ENNReal.ofReal (Real.exp (-2 * M) * (Real.exp (H u) / Z))
          = ENNReal.ofReal (Real.exp (-2 * M)) * ENNReal.ofReal (Real.exp (H u) / Z) :=
            ENNReal.ofReal_mul (Real.exp_pos _).le
        _ = ∫⁻ a : Aux, ENNReal.ofReal (Real.exp (-2 * M)) *
              ENNReal.ofReal (Real.exp (freeEdgeEnergy β Λ (Φ (u, a))) / freePartitionΛ n β Λ) ∂aux := by
            rw [lintegral_const_mul _ hm_div, hW_div]
        _ ≤ p_enn u := by
            rw [hp_enn_def]
            refine lintegral_mono fun a => ?_
            rw [hw_def, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
            exact ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_right (hh_bd (Φ (u, a))).1
                (div_nonneg (Real.exp_pos _).le hZf_pos.le))
    · calc p_enn u
          ≤ ∫⁻ a : Aux, ENNReal.ofReal (Real.exp (2 * M)) *
              ENNReal.ofReal (Real.exp (freeEdgeEnergy β Λ (Φ (u, a))) / freePartitionΛ n β Λ) ∂aux := by
            rw [hp_enn_def]
            refine lintegral_mono fun a => ?_
            rw [hw_def, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
            exact ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_right (hh_bd (Φ (u, a))).2
                (div_nonneg (Real.exp_pos _).le hZf_pos.le))
        _ = ENNReal.ofReal (Real.exp (2 * M)) * ENNReal.ofReal (Real.exp (H u) / Z) := by
            rw [lintegral_const_mul _ hm_div, hW_div]
        _ = ENNReal.ofReal (Real.exp (2 * M) * (Real.exp (H u) / Z)) :=
            (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
  have hp_ofReal : ∀ u, ENNReal.ofReal (p u) = p_enn u := fun u => by
    rw [hp_def]
    exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hp_enn_bd u).2)
  have hp_bd : ∀ u, Real.exp (-2 * M) * (Real.exp (H u) / Z) ≤ p u ∧
      p u ≤ Real.exp (2 * M) * (Real.exp (H u) / Z) := by
    intro u
    rw [hp_def]
    constructor
    · rw [← ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le (div_nonneg (Real.exp_pos _).le hZ_pos.le))]
      exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hp_enn_bd u).2)
        (hp_enn_bd u).1
    · rw [← ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le (div_nonneg (Real.exp_pos _).le hZ_pos.le))]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hp_enn_bd u).2
  set ampΛ : (Λ → Spin n) → (Λ → ℝ) := fun σ x => |spinDot e0 (σ x)|
  set ampU : (Fin Λ.card → ℝ) → (Λ → ℝ) := fun u x => ampMap n (u (eΛ x))
  have hampΛ_m : Measurable ampΛ :=
    (continuous_pi fun x => continuous_abs.comp
      (continuous_spinDot.comp (continuous_const.prodMk (continuous_apply x)))).measurable
  have hampU_m : Measurable ampU :=
    (continuous_pi fun x => (continuous_ampMap n).comp (continuous_apply (eΛ x))).measurable
  have hamp_ω_m : Measurable (fun ω : Config d n => fun x : Λ => ampField e0 ω x.1) :=
    (continuous_pi fun x : Λ => (continuous_apply x.1).comp (continuous_ampField e0)).measurable
  have hmap_eq : ((uniformCube Λ.card).withDensity (fun u => ENNReal.ofReal (p u))).map ampU =
      η.map (fun ω (x : Λ) => ampField e0 ω x.1) := by
    ext A hA
    calc ((uniformCube Λ.card).withDensity (fun u => ENNReal.ofReal (p u))).map ampU A
        = ∫⁻ u in ampU ⁻¹' A, ENNReal.ofReal (p u) ∂(uniformCube Λ.card) := by
          rw [Measure.map_apply hampU_m hA, withDensity_apply _ (hampU_m hA)]
      _ = ∫⁻ u, (ampU ⁻¹' A).indicator p_enn u ∂(uniformCube Λ.card) := by
          rw [← lintegral_indicator (hampU_m hA)]
          refine lintegral_congr fun u => ?_
          by_cases hu : u ∈ ampU ⁻¹' A <;> simp [Set.indicator, hu, hp_ofReal]
      _ = ∫⁻ u, ∫⁻ a : Aux, (ampU ⁻¹' A).indicator (fun _ => (1 : ℝ≥0∞)) u *
            ENNReal.ofReal (w (Φ (u, a))) ∂aux ∂(uniformCube Λ.card) := by
          refine lintegral_congr fun u => ?_
          by_cases hu : u ∈ ampU ⁻¹' A
          · simp only [Set.indicator, hu, ↓reduceIte, one_mul, hp_enn_def]
          · simp only [Set.indicator, hu, ↓reduceIte, zero_mul, lintegral_zero]
      _ = ∫⁻ q : (Fin Λ.card → ℝ) × Aux,
            (ampΛ ⁻¹' A).indicator (fun σ => ENNReal.ofReal (w σ)) (Φ q)
            ∂((uniformCube Λ.card).prod aux) := by
          have hq_m : Measurable (fun q : (Fin Λ.card → ℝ) × Aux =>
              (ampU ⁻¹' A).indicator (fun _ => (1 : ℝ≥0∞)) q.1 * ENNReal.ofReal (w (Φ q))) :=
            ((measurable_const.indicator (hampU_m hA)).comp measurable_fst).mul (hw_meas.comp hΦ_m)
          rw [← lintegral_prod _ hq_m.aemeasurable]
          refine lintegral_congr fun ⟨u, a⟩ => ?_
          have hmem : Φ (u, a) ∈ ampΛ ⁻¹' A ↔ u ∈ ampU ⁻¹' A := by
            simp only [Set.mem_preimage, ampΛ, ampU, hamp_eq]
          by_cases hu : u ∈ ampU ⁻¹' A
          · have hΦ : Φ (u, a) ∈ ampΛ ⁻¹' A := hmem.mpr hu
            simp [Set.indicator, hu, hΦ]
          · have hΦ : Φ (u, a) ∉ ampΛ ⁻¹' A := fun hc => hu (hmem.mp hc)
            simp [Set.indicator, hu, hΦ]
      _ = ∫⁻ σ, (ampΛ ⁻¹' A).indicator (fun σ => ENNReal.ofReal (w σ)) σ ∂(refMeasure Λ n) := by
          rw [href, lintegral_map (hw_meas.indicator (hampΛ_m hA)) hΦ_m]
      _ = (η.map (restrictΛ Λ)) (ampΛ ⁻¹' A) := by
          have hη_eq' : η.map (restrictΛ Λ) =
              (refMeasure Λ n).withDensity (fun σ => ENNReal.ofReal (w σ)) := by
            rw [hw_def]; exact hη_eq
          rw [lintegral_indicator (hampΛ_m hA), ← withDensity_apply _ (hampΛ_m hA), ← hη_eq']
      _ = (η.map (fun ω (x : Λ) => ampField e0 ω x.1)) A := by
          rw [Measure.map_apply (continuous_restrictΛ Λ).measurable (hampΛ_m hA),
            Measure.map_apply hamp_ω_m hA]
          congr 1
  have hp_prob : ∫ u, p u ∂(uniformCube Λ.card) = 1 := by
    have hp_int : Integrable p (uniformCube Λ.card) := by
      refine Integrable.of_bound hp_meas.aestronglyMeasurable
        (Real.exp (2 * M) * (Real.exp E_bd / C_Λ / Z)) (Filter.Eventually.of_forall fun u => ?_)
      have hp_nn : 0 ≤ p u := le_trans
        (mul_nonneg (Real.exp_pos _).le (div_nonneg (Real.exp_pos _).le hZ_pos.le)) (hp_bd u).1
      rw [Real.norm_eq_abs, abs_of_nonneg hp_nn]
      refine le_trans (hp_bd u).2 (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right ((le_div_iff₀' hC_pos).mpr (hW_bd u).2) hZ_pos.le)
        (Real.exp_pos _).le)
    have hp_nn : 0 ≤ᵐ[uniformCube Λ.card] p := Filter.Eventually.of_forall fun u =>
      le_trans (mul_nonneg (Real.exp_pos _).le (div_nonneg (Real.exp_pos _).le hZ_pos.le)) (hp_bd u).1
    have h1 : ENNReal.ofReal (∫ u, p u ∂(uniformCube Λ.card)) = 1 := by
      rw [ofReal_integral_eq_lintegral_ofReal hp_int hp_nn, ← setLIntegral_univ,
        ← withDensity_apply _ MeasurableSet.univ,
        ← Set.preimage_univ (f := ampU), ← Measure.map_apply hampU_m MeasurableSet.univ,
        hmap_eq, Measure.map_apply hamp_ω_m MeasurableSet.univ, Set.preimage_univ, measure_univ]
    have h1' := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hp_nn), ENNReal.toReal_one] at h1'
    exact h1'
  exact ⟨hH_meas, hH_bd, p, hp_meas, hp_prob, hp_bd, hmap_eq⟩

private lemma gibbs_amp_u_density {d n : ℕ} (hn : n = 2 ∨ n = 3) {β : ℝ} (hβ : 0 ≤ β)
    (Λ : Finset (Site d)) (η : Measure (Config d n)) (hG : IsZeroFieldGibbsState β η) :
    let eΛ : Λ ≃ Fin Λ.card := Fintype.equivFinOfCardEq (Fintype.card_coe Λ)
    let e0 : Spin n := stdBasisSpin ⟨0, by omega⟩
    let M : ℝ := β * ((boundaryEdges Λ).card : ℝ)
    let H : (Fin Λ.card → ℝ) → ℝ := fun u =>
      ampFreeLogZ n Λ (fun _ => β) (fun x => ampMap n (u (eΛ x)))
    let Z : ℝ := ∫ u, Real.exp (H u) ∂(uniformCube Λ.card)
    Measurable H ∧
    (∃ B : ℝ, ∀ u, |H u| ≤ B) ∧
    ∃ p : (Fin Λ.card → ℝ) → ℝ,
      Measurable p ∧
      (∫ u, p u ∂(uniformCube Λ.card) = 1) ∧
      (∀ u, Real.exp (-2 * M) * (Real.exp (H u) / Z) ≤ p u ∧
            p u ≤ Real.exp (2 * M) * (Real.exp (H u) / Z)) ∧
      ((uniformCube Λ.card).withDensity (fun u => ENNReal.ofReal (p u))).map
          (fun u (x : Λ) => ampMap n (u (eΛ x))) =
        η.map (fun ω (x : Λ) => ampField e0 ω x.1) := by
  rcases hn with rfl | rfl
  · intro eΛ e0 M H Z
    let Φ : (Fin Λ.card → ℝ) × ((Λ → Bool) × (Λ → Bool)) → (Λ → Spin 2) :=
      fun p x => circleSpinFromQuad (p.1 (eΛ x)) (p.2.1 x) (p.2.2 x)
    have hΦ_m : Measurable Φ := by
      refine measurable_pi_iff.mpr fun x => ?_
      have harg : Measurable (fun p : (Fin Λ.card → ℝ) × ((Λ → Bool) × (Λ → Bool)) =>
          ((p.1 (eΛ x), p.2.1 x), p.2.2 x)) :=
        (((measurable_pi_apply (eΛ x)).comp measurable_fst).prodMk
          ((measurable_pi_apply x).comp (measurable_fst.comp measurable_snd))).prodMk
          ((measurable_pi_apply x).comp (measurable_snd.comp measurable_snd))
      exact continuous_circleSpinFromQuad.measurable.comp harg
    refine gibbs_amp_u_density_aux ((uniformBoolPi Λ).prod (uniformBoolPi Λ)) hβ Λ η hG eΛ e0 Φ hΦ_m
      (refMeasure_two_eq_map_quad Λ) H (((2 : ℝ) ^ Λ.card)⁻¹ * ((2 : ℝ) ^ Λ.card)⁻¹) (by positivity)
      (fun u => by
        simp only [Φ, H, ampMap, ↓reduceIte]
        exact integral_exp_freeEdgeEnergy_two β Λ (fun x => u (eΛ x)))
      (fun p => by
        funext x
        rw [spinDot_stdBasisSpin]
        change |isingSpin (p.2.1 x) * phi2Clamp (p.1 (eΛ x))| = ampMap 2 (p.1 (eΛ x))
        rw [abs_mul, abs_of_nonneg (phi2Clamp_mem_Icc _).1]
        have hb : |isingSpin (p.2.1 x)| = 1 := by cases p.2.1 x <;> simp [isingSpin]
        rw [hb, one_mul]; simp [ampMap])
  · intro eΛ e0 M H Z
    let Φ : (Fin Λ.card → ℝ) × ((Λ → Bool) × (Λ → ℝ)) → (Λ → Spin 3) :=
      fun p x => sphereSpinFromSpin2 (p.1 (eΛ x)) (p.2.1 x) (circleSpin (p.2.2 x))
    have hΦ_m : Measurable Φ := by
      refine measurable_pi_iff.mpr fun x => ?_
      have harg : Measurable (fun p : (Fin Λ.card → ℝ) × ((Λ → Bool) × (Λ → ℝ)) =>
          ((p.1 (eΛ x), p.2.1 x), circleSpin (p.2.2 x))) :=
        (((measurable_pi_apply (eΛ x)).comp measurable_fst).prodMk
          ((measurable_pi_apply x).comp (measurable_fst.comp measurable_snd))).prodMk
          (continuous_circleSpin.measurable.comp ((measurable_pi_apply x).comp (measurable_snd.comp measurable_snd)))
      change Measurable ((fun q : (ℝ × Bool) × Spin 2 => sphereSpinFromSpin2 q.1.1 q.1.2 q.2) ∘
        (fun p : (Fin Λ.card → ℝ) × ((Λ → Bool) × (Λ → ℝ)) =>
          ((p.1 (eΛ x), p.2.1 x), circleSpin (p.2.2 x))))
      exact continuous_sphereSpinFromSpin2.measurable.comp harg
    refine gibbs_amp_u_density_aux ((uniformBoolPi Λ).prod (angleProdMeasure Λ)) hβ Λ η hG eΛ e0 Φ hΦ_m
      (refMeasure_three_eq_map_cyl Λ) H ((2 : ℝ) ^ Λ.card)⁻¹ (by positivity)
      (fun u => by
        simp only [Φ, H, ampMap, show ¬ (3 : ℕ) = 2 by decide, ↓reduceIte]
        exact integral_exp_freeEdgeEnergy_three β Λ (fun x => u (eΛ x)))
      (fun p => by
        funext x
        rw [spinDot_stdBasisSpin]
        change |isingSpin (p.2.1 x) * idClamp (p.1 (eΛ x))| = ampMap 3 (p.1 (eΛ x))
        rw [abs_mul, abs_of_nonneg (idClamp_mem_Icc _).1]
        have hb : |isingSpin (p.2.1 x)| = 1 := by cases p.2.1 x <;> simp [isingSpin]
        rw [hb, one_mul]; simp [ampMap])

/-! ### KL-divergence to supermodularity bound on `[0, 1]^m` -/

private lemma mul_log_le_klFun_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a * Real.log b ≤ InformationTheory.klFun a + b - 1 := by
  unfold InformationTheory.klFun
  rcases eq_or_lt_of_le ha with rfl | hapos
  · simp [hb.le]
  · have h1 : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb hapos)
    rw [Real.log_div hb.ne' hapos.ne'] at h1
    have h2 : a * (Real.log b - Real.log a) ≤ a * (b / a - 1) :=
      mul_le_mul_of_nonneg_left h1 hapos.le
    have h3 : a * (b / a - 1) = b - a := by field_simp [hapos.ne']
    linarith

private lemma klFun_nonneg_of_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ InformationTheory.klFun a := by
  have h := mul_log_le_klFun_add ha zero_lt_one
  simp only [Real.log_one, mul_zero, add_sub_cancel_right] at h
  exact h

private lemma rnDeriv_withDensity_ofReal_ae {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ]
    (p : α → ℝ) (hp_meas : Measurable p) (hp_nn : ∀ x, 0 ≤ p x)
    (hp_int : Integrable p μ) (hp_prob : ∫ x, p x ∂μ = 1) :
    (μ.withDensity (fun x => ENNReal.ofReal (p x))).rnDeriv μ =ᵐ[μ]
      fun x => ENNReal.ofReal (p x) := by
  set P : Measure α := μ.withDensity (fun x => ENNReal.ofReal (p x))
  set f : α → ℝ≥0∞ := P.rnDeriv μ
  set g : α → ℝ≥0∞ := fun x => ENNReal.ofReal (p x)
  have hf_m : Measurable f := Measure.measurable_rnDeriv P μ
  have hg_m : Measurable g := ENNReal.continuous_ofReal.measurable.comp hp_meas
  have hP_ac : P ≪ μ := withDensity_absolutelyContinuous μ g
  have hwd : μ.withDensity f = P := Measure.withDensity_rnDeriv_eq P μ hP_ac
  have hset_eq : ∀ B : Set α, MeasurableSet B → ∫⁻ x in B, f x ∂μ = ∫⁻ x in B, g x ∂μ := by
    intro B hB
    rw [← withDensity_apply f hB, hwd, withDensity_apply g hB]
  have hint_g : ∫⁻ x, g x ∂μ = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hp_int (Filter.Eventually.of_forall hp_nn),
      hp_prob, ENNReal.ofReal_one]
  have hlt1 : μ {x | f x < g x} = 0 := by
    set B := {x | f x < g x}
    have hB : MeasurableSet B := measurableSet_lt hf_m hg_m
    have hfin : ∫⁻ x in B, f x ∂μ ≠ ∞ := by
      rw [hset_eq B hB]
      exact ne_top_of_le_ne_top (by rw [hint_g]; exact ENNReal.one_ne_top)
        (setLIntegral_le_lintegral B g)
    have hsub0 : ∫⁻ x in B, (g x - f x) ∂μ = 0 := by
      rw [lintegral_sub hf_m hfin (ae_restrict_of_forall_mem hB fun x hx => le_of_lt hx),
        hset_eq B hB, tsub_self]
    have hae0 : ∀ᵐ x ∂(μ.restrict B), g x - f x = 0 :=
      (lintegral_eq_zero_iff (hg_m.sub hf_m)).mp hsub0
    have hae_imp : ∀ᵐ x ∂μ, x ∈ B → g x - f x = 0 := (ae_restrict_iff' hB).mp hae0
    have hzero : ∀ᵐ x ∂μ, x ∉ B := by
      filter_upwards [hae_imp] with x hx hmem
      exact not_lt_of_ge (tsub_eq_zero_iff_le.mp (hx hmem)) hmem
    simpa using ae_iff.mp hzero
  have hlt2 : μ {x | g x < f x} = 0 := by
    set B := {x | g x < f x}
    have hB : MeasurableSet B := measurableSet_lt hg_m hf_m
    have hfin : ∫⁻ x in B, g x ∂μ ≠ ∞ :=
      ne_top_of_le_ne_top (by rw [hint_g]; exact ENNReal.one_ne_top)
        (setLIntegral_le_lintegral B g)
    have hsub0 : ∫⁻ x in B, (f x - g x) ∂μ = 0 := by
      rw [lintegral_sub hg_m hfin (ae_restrict_of_forall_mem hB fun x hx => le_of_lt hx),
        hset_eq B hB, tsub_self]
    have hae0 : ∀ᵐ x ∂(μ.restrict B), f x - g x = 0 :=
      (lintegral_eq_zero_iff (hf_m.sub hg_m)).mp hsub0
    have hae_imp : ∀ᵐ x ∂μ, x ∈ B → f x - g x = 0 := (ae_restrict_iff' hB).mp hae0
    have hzero : ∀ᵐ x ∂μ, x ∉ B := by
      filter_upwards [hae_imp] with x hx hmem
      exact not_lt_of_ge (tsub_eq_zero_iff_le.mp (hx hmem)) hmem
    simpa using ae_iff.mp hzero
  have h1 : ∀ᵐ x ∂μ, ¬ f x < g x := ae_iff.mpr (by simpa using hlt1)
  have h2 : ∀ᵐ x ∂μ, ¬ g x < f x := ae_iff.mpr (by simpa using hlt2)
  filter_upwards [h1, h2] with x hx1 hx2
  exact le_antisymm (not_lt.mp hx2) (not_lt.mp hx1)

private lemma integral_bounded_eq_integral_rnDeriv_mul {α : Type*} [MeasurableSpace α]
    (A μ : Measure α) [IsProbabilityMeasure A] [IsProbabilityMeasure μ]
    (hA : A ≪ μ) (g : α → ℝ) (hg_meas : Measurable g) (M : ℝ) (hM : ∀ x, |g x| ≤ M) :
    Integrable (fun x => (A.rnDeriv μ x).toReal * g x) μ ∧
    ∫ x, g x ∂A = ∫ x, (A.rnDeriv μ x).toReal * g x ∂μ := by
  set ρ : α → ℝ≥0∞ := A.rnDeriv μ
  have hρ_m : Measurable ρ := Measure.measurable_rnDeriv A μ
  have hwd : μ.withDensity ρ = A := Measure.withDensity_rnDeriv_eq A μ hA
  have hρ_lint : ∫⁻ x, ρ x ∂μ = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply ρ MeasurableSet.univ, hwd, measure_univ]
  have hρ_lt_top : ∀ᵐ x ∂μ, ρ x < ∞ :=
    ae_lt_top hρ_m (by rw [hρ_lint]; exact ENNReal.one_ne_top)
  have hρ_toReal_int : Integrable (fun x => (ρ x).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hρ_m.aemeasurable (by rw [hρ_lint]; exact ENNReal.one_ne_top)
  have hρ_toReal_prob : ∫ x, (ρ x).toReal ∂μ = 1 := by
    have hof : ENNReal.ofReal (∫ x, (ρ x).toReal ∂μ) = 1 := by
      rw [ofReal_integral_eq_lintegral_ofReal hρ_toReal_int
        (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)]
      have hae : (fun x => ENNReal.ofReal (ρ x).toReal) =ᵐ[μ] ρ := by
        filter_upwards [hρ_lt_top] with x hx
        exact ENNReal.ofReal_toReal (ne_of_lt hx)
      rw [lintegral_congr_ae hae, hρ_lint]
    have hto := congrArg ENNReal.toReal hof
    rw [ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg), ENNReal.toReal_one] at hto
    exact hto
  have hM_nn : 0 ≤ M := by
    have hne : Nonempty α := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      have : A Set.univ = 0 := by rw [Set.univ_eq_empty_iff.mpr hempty, measure_empty]
      rw [measure_univ] at this; exact one_ne_zero this
    exact le_trans (abs_nonneg (g (Classical.arbitrary α))) (hM (Classical.arbitrary α))
  set g' : α → ℝ := fun x => g x + M
  have hg'_m : Measurable g' := hg_meas.add measurable_const
  have hg'_nn : ∀ x, 0 ≤ g' x := fun x => by linarith [(abs_le.mp (hM x)).1]
  have hg'_bd : ∀ x, g' x ≤ 2 * M := fun x => by linarith [(abs_le.mp (hM x)).2]
  have hg'_int_A : Integrable g' A := by
    refine Integrable.of_bound hg'_m.aestronglyMeasurable (2 * M) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hg'_nn x)]; exact hg'_bd x
  have hg'_lint : ∫⁻ x, ENNReal.ofReal (g' x) ∂A = ∫⁻ x, ρ x * ENNReal.ofReal (g' x) ∂μ := by
    rw [← hwd]
    exact lintegral_withDensity_eq_lintegral_mul μ hρ_m (ENNReal.continuous_ofReal.measurable.comp hg'_m)
  have hprod_lint_nt : ∫⁻ x, ρ x * ENNReal.ofReal (g' x) ∂μ ≠ ∞ := by
    rw [← hg'_lint, ← ofReal_integral_eq_lintegral_ofReal hg'_int_A (Filter.Eventually.of_forall hg'_nn)]
    exact ENNReal.ofReal_ne_top
  have hprod_toReal_int : Integrable (fun x => (ρ x * ENNReal.ofReal (g' x)).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top
      (hρ_m.mul (ENNReal.continuous_ofReal.measurable.comp hg'_m)).aemeasurable hprod_lint_nt
  have hprod_ae : (fun x => (ρ x * ENNReal.ofReal (g' x)).toReal) =ᵐ[μ]
      fun x => (ρ x).toReal * g' x := by
    filter_upwards [hρ_lt_top] with x _
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hg'_nn x)]
  have hρg'_int : Integrable (fun x => (ρ x).toReal * g' x) μ :=
    hprod_toReal_int.congr hprod_ae
  have hρg'_eq : ∫ x, g' x ∂A = ∫ x, (ρ x).toReal * g' x ∂μ := by
    have hof : ENNReal.ofReal (∫ x, g' x ∂A) = ENNReal.ofReal (∫ x, (ρ x).toReal * g' x ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hg'_int_A (Filter.Eventually.of_forall hg'_nn),
        hg'_lint,
        ofReal_integral_eq_lintegral_ofReal hρg'_int
          (Filter.Eventually.of_forall fun x => mul_nonneg ENNReal.toReal_nonneg (hg'_nn x))]
      refine lintegral_congr_ae ?_
      filter_upwards [hρ_lt_top] with x hx
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ne_of_lt hx)]
    have hto := congrArg ENNReal.toReal hof
    rw [ENNReal.toReal_ofReal (integral_nonneg hg'_nn),
      ENNReal.toReal_ofReal (integral_nonneg fun x => mul_nonneg ENNReal.toReal_nonneg (hg'_nn x))] at hto
    exact hto
  have hρg_int : Integrable (fun x => (ρ x).toReal * g x) μ := by
    have hfun : (fun x => (ρ x).toReal * g x) = fun x => (ρ x).toReal * g' x - (ρ x).toReal * M := by
      funext x; simp only [g']; ring
    rw [hfun]
    exact hρg'_int.sub (hρ_toReal_int.mul_const M)
  have hg_int_A : Integrable g A := by
    refine Integrable.of_bound hg_meas.aestronglyMeasurable M (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]; exact hM x
  refine ⟨hρg_int, ?_⟩
  have hL : ∫ x, g' x ∂A = (∫ x, g x ∂A) + M := by
    simpa [g'] using integral_add hg_int_A (integrable_const M)
  have hR : ∫ x, (ρ x).toReal * g' x ∂μ = (∫ x, (ρ x).toReal * g x ∂μ) + M := by
    have hfun : (fun x => (ρ x).toReal * g' x) = fun x => (ρ x).toReal * g x + (ρ x).toReal * M := by
      funext x; simp only [g']; ring
    rw [hfun, integral_add hρg_int (hρ_toReal_int.mul_const M), integral_mul_const, hρ_toReal_prob, one_mul]
  linarith

private lemma kl_supermod_bound (m : ℕ)
    (H : (Fin m → ℝ) → ℝ) (hH_meas : Measurable H) (B : ℝ) (hH_bd : ∀ x, |H x| ≤ B)
    (p q : (Fin m → ℝ) → ℝ) (hp_meas : Measurable p) (hq_meas : Measurable q)
    (D : ℝ) (hD : 0 ≤ D)
    (hp_prob : ∫ x, p x ∂(uniformCube m) = 1) (hq_prob : ∫ x, q x ∂(uniformCube m) = 1)
    (hZ : let Z := ∫ x, Real.exp (H x) ∂(uniformCube m)
          (∀ x, Real.exp (-D) * (Real.exp (H x) / Z) ≤ p x ∧ p x ≤ Real.exp D * (Real.exp (H x) / Z)) ∧
          (∀ x, Real.exp (-D) * (Real.exp (H x) / Z) ≤ q x ∧ q x ≤ Real.exp D * (Real.exp (H x) / Z)))
    (π : Measure ((Fin m → ℝ) × (Fin m → ℝ))) [IsProbabilityMeasure π]
    (hπ_fst : π.map Prod.fst = (uniformCube m).withDensity (fun x => ENNReal.ofReal (p x)))
    (hπ_snd : π.map Prod.snd = (uniformCube m).withDensity (fun x => ENNReal.ofReal (q x)))
    (hsort : InformationTheory.klDiv (π.map coordMin) (uniformCube m) +
             InformationTheory.klDiv (π.map coordMax) (uniformCube m) ≤
             InformationTheory.klDiv ((uniformCube m).withDensity (fun x => ENNReal.ofReal (p x))) (uniformCube m) +
             InformationTheory.klDiv ((uniformCube m).withDensity (fun x => ENNReal.ofReal (q x))) (uniformCube m)) :
    ∫ z, (H (coordMax z) + H (coordMin z) - H z.1 - H z.2) ∂π ≤ 2 * D := by
  set μ₀ : Measure (Fin m → ℝ) := uniformCube m
  set Z : ℝ := ∫ x, Real.exp (H x) ∂μ₀
  have hB_nn : 0 ≤ B := le_trans (abs_nonneg (H 0)) (hH_bd 0)
  have hexpH_int : Integrable (fun x => Real.exp (H x)) μ₀ := by
    refine Integrable.of_bound (Real.continuous_exp.measurable.comp hH_meas).aestronglyMeasurable
      (Real.exp B) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (abs_le.mp (hH_bd x)).2
  have hZ_pos : 0 < Z := by
    have hle : Real.exp (-B) ≤ Z := by
      calc Real.exp (-B) = ∫ _x, Real.exp (-B) ∂μ₀ := by simp
        _ ≤ Z := integral_mono (integrable_const _) hexpH_int fun x =>
            Real.exp_le_exp.mpr (abs_le.mp (hH_bd x)).1
    exact lt_of_lt_of_le (Real.exp_pos _) hle
  have hZ_div_int : ∫ x, (Real.exp (H x) / Z) ∂μ₀ = 1 := by
    rw [integral_div, div_self hZ_pos.ne']
  have hlow_bound : ∀ (A : Measure (Fin m → ℝ)), [IsProbabilityMeasure A] →
      InformationTheory.klDiv A μ₀ ≠ ∞ →
      (∫ x, H x ∂A) - Real.log Z ≤ (InformationTheory.klDiv A μ₀).toReal := by
    intro A _ hne
    have hA_ac : A ≪ μ₀ := (InformationTheory.klDiv_ne_top_iff.mp hne).1
    have hkl_eq : InformationTheory.klDiv A μ₀ =
        ∫⁻ x, ENNReal.ofReal (InformationTheory.klFun (A.rnDeriv μ₀ x).toReal) ∂μ₀ := by
      rw [InformationTheory.klDiv_eq_lintegral_klFun, if_pos hA_ac]
    set f : (Fin m → ℝ) → ℝ := fun x => (A.rnDeriv μ₀ x).toReal
    have hf_m : Measurable f := ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv A μ₀)
    have hklf_m : Measurable (fun x => InformationTheory.klFun (f x)) := by
      have hfun : (fun x => InformationTheory.klFun (f x)) = fun x => f x * Real.log (f x) + 1 - f x := by
        funext x; rfl
      rw [hfun]
      exact ((hf_m.mul (Real.measurable_log.comp hf_m)).add measurable_const).sub hf_m
    have hklf_nn : ∀ x, 0 ≤ InformationTheory.klFun (f x) := fun x =>
      klFun_nonneg_of_nonneg ENNReal.toReal_nonneg
    have hklf_lint_nt : ∫⁻ x, ENNReal.ofReal (InformationTheory.klFun (f x)) ∂μ₀ ≠ ∞ := by
      rwa [← hkl_eq]
    have hklf_int : Integrable (fun x => InformationTheory.klFun (f x)) μ₀ := by
      have h1 := integrable_toReal_of_lintegral_ne_top
        (ENNReal.continuous_ofReal.measurable.comp hklf_m).aemeasurable hklf_lint_nt
      refine h1.congr (Filter.Eventually.of_forall fun x => ?_)
      exact ENNReal.toReal_ofReal (hklf_nn x)
    have hkl_toReal : (InformationTheory.klDiv A μ₀).toReal =
        ∫ x, InformationTheory.klFun (f x) ∂μ₀ := by
      rw [hkl_eq, ← ofReal_integral_eq_lintegral_ofReal hklf_int (Filter.Eventually.of_forall hklf_nn),
        ENNReal.toReal_ofReal (integral_nonneg hklf_nn)]
    have h1 := integral_bounded_eq_integral_rnDeriv_mul A μ₀ hA_ac H hH_meas B hH_bd
    have h1_const := integral_bounded_eq_integral_rnDeriv_mul A μ₀ hA_ac
      (fun _ => Real.log Z) measurable_const |Real.log Z| (fun _ => le_rfl)
    have hpt : ∀ x, f x * (H x - Real.log Z) ≤
        InformationTheory.klFun (f x) + (Real.exp (H x) / Z) - 1 := by
      intro x
      have hb : 0 < Real.exp (H x) / Z := div_pos (Real.exp_pos _) hZ_pos
      have hlog : Real.log (Real.exp (H x) / Z) = H x - Real.log Z := by
        rw [Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]
      simpa [hlog] using mul_log_le_klFun_add (a := f x) ENNReal.toReal_nonneg hb
    have hLHS_int : Integrable (fun x => f x * (H x - Real.log Z)) μ₀ := by
      have hfun : (fun x => f x * (H x - Real.log Z)) =
          fun x => f x * H x - f x * Real.log Z := by funext x; ring
      rw [hfun]; exact h1.1.sub h1_const.1
    have hRHS_int : Integrable (fun x => InformationTheory.klFun (f x) + (Real.exp (H x) / Z) - 1) μ₀ :=
      (hklf_int.add (hexpH_int.div_const Z)).sub (integrable_const 1)
    have hmono := integral_mono hLHS_int hRHS_int hpt
    have hLHS_val : ∫ x, f x * (H x - Real.log Z) ∂μ₀ = (∫ x, H x ∂A) - Real.log Z := by
      have hfun : (fun x => f x * (H x - Real.log Z)) =
          fun x => f x * H x - f x * Real.log Z := by funext x; ring
      rw [hfun, integral_sub h1.1 h1_const.1, ← h1.2, ← h1_const.2]
      simp
    have hRHS_val : ∫ x, (InformationTheory.klFun (f x) + (Real.exp (H x) / Z) - 1) ∂μ₀ =
        (InformationTheory.klDiv A μ₀).toReal := by
      have hadd_int : Integrable (fun x => InformationTheory.klFun (f x) + Real.exp (H x) / Z) μ₀ :=
        hklf_int.add (hexpH_int.div_const Z)
      rw [integral_sub hadd_int (integrable_const (1 : ℝ)),
        integral_add hklf_int (hexpH_int.div_const Z), hZ_div_int, ← hkl_toReal]
      simp
    linarith
  have hup_bound : ∀ (r : (Fin m → ℝ) → ℝ) (hr_meas : Measurable r)
      (hr_prob : ∫ x, r x ∂μ₀ = 1)
      (hr_bd : ∀ x, Real.exp (-D) * (Real.exp (H x) / Z) ≤ r x ∧
                    r x ≤ Real.exp D * (Real.exp (H x) / Z)),
      let R := μ₀.withDensity (fun x => ENNReal.ofReal (r x))
      IsProbabilityMeasure R →
      InformationTheory.klDiv R μ₀ ≠ ∞ ∧
      (InformationTheory.klDiv R μ₀).toReal ≤ D + (∫ x, H x ∂R) - Real.log Z := by
    intro r hr_meas hr_prob hr_bd R hR_prob
    haveI : IsProbabilityMeasure R := hR_prob
    have hr_pos : ∀ x, 0 < r x := fun x =>
      lt_of_lt_of_le (mul_pos (Real.exp_pos _) (div_pos (Real.exp_pos _) hZ_pos)) (hr_bd x).1
    have hr_nn : ∀ x, 0 ≤ r x := fun x => (hr_pos x).le
    set C_r : ℝ := Real.exp D * (Real.exp B / Z)
    have hr_le_C : ∀ x, r x ≤ C_r := fun x =>
      le_trans (hr_bd x).2 (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (abs_le.mp (hH_bd x)).2) hZ_pos.le)
        (Real.exp_pos _).le)
    have hr_int : Integrable r μ₀ := by
      refine Integrable.of_bound hr_meas.aestronglyMeasurable C_r (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hr_nn x)]; exact hr_le_C x
    have hR_ac : R ≪ μ₀ := withDensity_absolutelyContinuous μ₀ _
    have hrn := rnDeriv_withDensity_ofReal_ae μ₀ r hr_meas hr_nn hr_int hr_prob
    have hkl_r_m : Measurable (fun x => InformationTheory.klFun (r x)) := by
      have hfun : (fun x => InformationTheory.klFun (r x)) = fun x => r x * Real.log (r x) + 1 - r x := by
        funext x; rfl
      rw [hfun]
      exact ((hr_meas.mul (Real.measurable_log.comp hr_meas)).add measurable_const).sub hr_meas
    have hkl_r_le : ∀ x, InformationTheory.klFun (r x) ≤
        r x * (D + H x - Real.log Z) + 1 - r x := by
      intro x
      unfold InformationTheory.klFun
      have hlog_le : Real.log (r x) ≤ D + H x - Real.log Z := by
        have h1 := Real.log_le_log (hr_pos x) (hr_bd x).2
        rw [Real.log_mul (Real.exp_pos _).ne' (div_pos (Real.exp_pos _) hZ_pos).ne',
          Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp, Real.log_exp] at h1
        linarith
      nlinarith [hr_pos x]
    have hkl_r_int : Integrable (fun x => InformationTheory.klFun (r x)) μ₀ := by
      have hC_nn : 0 ≤ C_r := le_trans (hr_nn 0) (hr_le_C 0)
      refine Integrable.of_bound hkl_r_m.aestronglyMeasurable
        (C_r * (D + B + |Real.log Z|) + 1) (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (klFun_nonneg_of_nonneg (hr_nn x))]
      have hH_le : H x ≤ B := (abs_le.mp (hH_bd x)).2
      have hlog_le : -Real.log Z ≤ |Real.log Z| := neg_le_abs _
      have h1 : D + H x - Real.log Z ≤ D + B + |Real.log Z| := by linarith
      have h2 : r x * (D + H x - Real.log Z) ≤ C_r * (D + B + |Real.log Z|) := by
        nlinarith [hr_nn x, hr_le_C x, abs_nonneg (Real.log Z)]
      linarith [hkl_r_le x, hr_nn x]
    have hkl_eq : InformationTheory.klDiv R μ₀ =
        ENNReal.ofReal (∫ x, InformationTheory.klFun (r x) ∂μ₀) := by
      rw [InformationTheory.klDiv_eq_lintegral_klFun, if_pos hR_ac,
        ofReal_integral_eq_lintegral_ofReal hkl_r_int
          (Filter.Eventually.of_forall fun x => klFun_nonneg_of_nonneg (hr_nn x))]
      refine lintegral_congr_ae ?_
      filter_upwards [hrn] with x hx
      rw [hx, ENNReal.toReal_ofReal (hr_nn x)]
    refine ⟨by rw [hkl_eq]; exact ENNReal.ofReal_ne_top, ?_⟩
    rw [hkl_eq, ENNReal.toReal_ofReal (integral_nonneg fun x => klFun_nonneg_of_nonneg (hr_nn x))]
    have hrH := integral_bounded_eq_integral_rnDeriv_mul R μ₀ hR_ac H hH_meas B hH_bd
    have hrH_eq : ∫ x, r x * H x ∂μ₀ = ∫ x, H x ∂R := by
      rw [hrH.2]
      refine integral_congr_ae ?_
      filter_upwards [hrn] with x hx
      rw [hx, ENNReal.toReal_ofReal (hr_nn x)]
    have hrH_int : Integrable (fun x => r x * H x) μ₀ := by
      refine hrH.1.congr ?_
      filter_upwards [hrn] with x hx
      rw [hx, ENNReal.toReal_ofReal (hr_nn x)]
    have hRHS_int : Integrable (fun x => r x * (D + H x - Real.log Z) + 1 - r x) μ₀ := by
      have hfun : (fun x => r x * (D + H x - Real.log Z) + 1 - r x) =
          fun x => (r x * (D - Real.log Z - 1) + r x * H x) + 1 := by funext x; ring
      rw [hfun]
      exact ((hr_int.mul_const _).add hrH_int).add (integrable_const 1)
    have hmono := integral_mono hkl_r_int hRHS_int hkl_r_le
    have hRHS_val : ∫ x, (r x * (D + H x - Real.log Z) + 1 - r x) ∂μ₀ =
        D + (∫ x, H x ∂R) - Real.log Z := by
      have hfun : (fun x => r x * (D + H x - Real.log Z) + 1 - r x) =
          fun x => (r x * (D - Real.log Z - 1) + r x * H x) + 1 := by funext x; ring
      have hlin_int : Integrable (fun x => r x * (D - Real.log Z - 1) + r x * H x) μ₀ :=
        (hr_int.mul_const _).add hrH_int
      rw [hfun, integral_add hlin_int (integrable_const (1 : ℝ)),
        integral_add (hr_int.mul_const _) hrH_int, integral_mul_const, hr_prob, hrH_eq]
      simp; ring
    linarith
  have hmin_m : Measurable (coordMin (m := m)) :=
    measurable_pi_iff.mpr fun i =>
      ((measurable_pi_apply i).comp measurable_fst).min ((measurable_pi_apply i).comp measurable_snd)
  have hmax_m : Measurable (coordMax (m := m)) :=
    measurable_pi_iff.mpr fun i =>
      ((measurable_pi_apply i).comp measurable_fst).max ((measurable_pi_apply i).comp measurable_snd)
  haveI hP_prob : IsProbabilityMeasure (μ₀.withDensity (fun x => ENNReal.ofReal (p x))) := by
    rw [← hπ_fst]; exact isProb_map measurable_fst
  haveI hQ_prob : IsProbabilityMeasure (μ₀.withDensity (fun x => ENNReal.ofReal (q x))) := by
    rw [← hπ_snd]; exact isProb_map measurable_snd
  haveI hmin_prob : IsProbabilityMeasure (π.map coordMin) := isProb_map hmin_m
  haveI hmax_prob : IsProbabilityMeasure (π.map coordMax) := isProb_map hmax_m
  rcases hup_bound p hp_meas hp_prob hZ.1 hP_prob with ⟨hP_nt, hP_up⟩
  rcases hup_bound q hq_meas hq_prob hZ.2 hQ_prob with ⟨hQ_nt, hQ_up⟩
  have hsum_nt : InformationTheory.klDiv (π.map coordMin) μ₀ +
      InformationTheory.klDiv (π.map coordMax) μ₀ ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hP_nt, hQ_nt⟩) hsort
  have ⟨hmin_nt, hmax_nt⟩ := ENNReal.add_ne_top.mp hsum_nt
  have hmin_lo := hlow_bound (π.map coordMin) hmin_nt
  have hmax_lo := hlow_bound (π.map coordMax) hmax_nt
  have hsort_real : (InformationTheory.klDiv (π.map coordMin) μ₀).toReal +
      (InformationTheory.klDiv (π.map coordMax) μ₀).toReal ≤
      (InformationTheory.klDiv (μ₀.withDensity (fun x => ENNReal.ofReal (p x))) μ₀).toReal +
      (InformationTheory.klDiv (μ₀.withDensity (fun x => ENNReal.ofReal (q x))) μ₀).toReal := by
    rw [← ENNReal.toReal_add hmin_nt hmax_nt, ← ENNReal.toReal_add hP_nt hQ_nt]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hP_nt, hQ_nt⟩) hsort
  have hmap_min : ∫ x, H x ∂(π.map coordMin) = ∫ z, H (coordMin z) ∂π :=
    integral_map hmin_m.aemeasurable hH_meas.aestronglyMeasurable
  have hmap_max : ∫ x, H x ∂(π.map coordMax) = ∫ z, H (coordMax z) ∂π :=
    integral_map hmax_m.aemeasurable hH_meas.aestronglyMeasurable
  have hmap_fst : ∫ x, H x ∂(μ₀.withDensity (fun x => ENNReal.ofReal (p x))) = ∫ z, H z.1 ∂π := by
    rw [← hπ_fst]; exact integral_map measurable_fst.aemeasurable hH_meas.aestronglyMeasurable
  have hmap_snd : ∫ x, H x ∂(μ₀.withDensity (fun x => ENNReal.ofReal (q x))) = ∫ z, H z.2 ∂π := by
    rw [← hπ_snd]; exact integral_map measurable_snd.aemeasurable hH_meas.aestronglyMeasurable
  have hint_max : Integrable (fun z => H (coordMax z)) π :=
    Integrable.of_bound (hH_meas.comp hmax_m).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hH_bd _)
  have hint_min : Integrable (fun z => H (coordMin z)) π :=
    Integrable.of_bound (hH_meas.comp hmin_m).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hH_bd _)
  have hint_fst : Integrable (fun z : (Fin m → ℝ) × (Fin m → ℝ) => H z.1) π :=
    Integrable.of_bound (hH_meas.comp measurable_fst).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hH_bd _)
  have hint_snd : Integrable (fun z : (Fin m → ℝ) × (Fin m → ℝ) => H z.2) π :=
    Integrable.of_bound (hH_meas.comp measurable_snd).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hH_bd _)
  have hcomb : ∫ z, (H (coordMax z) + H (coordMin z) - H z.1 - H z.2) ∂π =
      (∫ z, H (coordMax z) ∂π) + (∫ z, H (coordMin z) ∂π) -
        (∫ z, H z.1 ∂π) - (∫ z, H z.2 ∂π) := by
    have h12 : Integrable (fun z => H (coordMax z) + H (coordMin z)) π := hint_max.add hint_min
    have h123 : Integrable (fun z => H (coordMax z) + H (coordMin z) - H z.1) π := h12.sub hint_fst
    rw [integral_sub h123 hint_snd, integral_sub h12 hint_fst, integral_add hint_max hint_min]
  linarith

/-! ### Generic weak-limit & Cesàro-averaging helpers on `Site d → Y` -/

private def shiftY {d : ℕ} {Y : Type*} (z : Site d) (ω : Site d → Y) : Site d → Y :=
  fun x => ω (x + z)

private lemma continuous_shiftY {d : ℕ} {Y : Type*} [TopologicalSpace Y] (z : Site d) :
    Continuous (shiftY (d := d) (Y := Y) z) :=
  continuous_pi fun x => continuous_apply (x + z)

private lemma shiftY_add {d : ℕ} {Y : Type*} (z w : Site d) (ω : Site d → Y) :
    shiftY z (shiftY w ω) = shiftY (w + z) ω := by
  ext x; simp only [shiftY]; congr 1; abel

private lemma measure_eq_of_cylinder_eq_site {d : ℕ} {Y : Type*}
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ₁ μ₂ : Measure (Site d → Y)) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h : ∀ (Λ : Finset (Site d)) (f : (Λ → Y) → ℝ), Continuous f →
      ∫ ω, f (Λ.restrict ω) ∂μ₁ = ∫ ω, f (Λ.restrict ω) ∂μ₂) :
    μ₁ = μ₂ := by
  have hmarg : ∀ Λ : Finset (Site d), μ₁.map Λ.restrict = μ₂.map Λ.restrict := by
    intro Λ
    have hmeas : Measurable (Λ.restrict : (Site d → Y) → (Λ → Y)) :=
      measurable_pi_iff.mpr fun x => measurable_pi_apply x.1
    have : IsProbabilityMeasure (μ₁.map Λ.restrict) := isProb_map hmeas
    have : IsProbabilityMeasure (μ₂.map Λ.restrict) := isProb_map hmeas
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    rw [integral_map hmeas.aemeasurable f.continuous.aestronglyMeasurable,
      integral_map hmeas.aemeasurable f.continuous.aestronglyMeasurable]
    exact h Λ f f.continuous
  let C : Set (Set (Site d → Y)) :=
    {A | ∃ (Λ : Finset (Site d)) (t : Site d → Set Y),
      (∀ x ∈ Λ, MeasurableSet (t x)) ∧ A = (Λ : Set (Site d)).pi t}
  have hpi : IsPiSystem C := by
    rintro A ⟨Λ₁, t₁, ht₁, rfl⟩ B ⟨Λ₂, t₂, ht₂, rfl⟩ _
    refine ⟨Λ₁ ∪ Λ₂, fun x =>
      (if x ∈ Λ₁ then t₁ x else Set.univ) ∩ (if x ∈ Λ₂ then t₂ x else Set.univ), ?_, ?_⟩
    · intro x _
      refine MeasurableSet.inter ?_ ?_
      · by_cases hx : x ∈ Λ₁ <;> [simpa [hx] using ht₁ x hx; simp [hx]]
      · by_cases hx : x ∈ Λ₂ <;> [simpa [hx] using ht₂ x hx; simp [hx]]
    · ext ω
      simp only [Set.mem_inter_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_union]
      constructor
      · rintro ⟨h1, h2⟩ x _
        refine ⟨?_, ?_⟩
        · by_cases hx : x ∈ Λ₁ <;> [simpa [hx] using h1 x hx; simp [hx]]
        · by_cases hx : x ∈ Λ₂ <;> [simpa [hx] using h2 x hx; simp [hx]]
      · intro h12
        exact ⟨fun x hx => by have := (h12 x (Or.inl hx)).1; simpa [hx] using this,
          fun x hx => by have := (h12 x (Or.inr hx)).2; simpa [hx] using this⟩
  have hgen : (inferInstance : MeasurableSpace (Site d → Y)) = MeasurableSpace.generateFrom C := by
    apply le_antisymm
    · change MeasurableSpace.pi ≤ MeasurableSpace.generateFrom C
      refine iSup_le fun x => ?_
      rintro A ⟨s, hs, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom ⟨{x}, fun _ => s, fun _ _ => hs, ?_⟩
      ext ω; simp
    · refine MeasurableSpace.generateFrom_le ?_
      rintro A ⟨Λ, t, ht, rfl⟩
      exact MeasurableSet.pi Λ.countable_toSet fun x hx => ht x hx
  refine ext_of_generate_finite C hgen hpi ?_ (by simp)
  rintro A ⟨Λ, t, ht, rfl⟩
  have hmeas : Measurable (Λ.restrict : (Site d → Y) → (Λ → Y)) :=
    measurable_pi_iff.mpr fun x => measurable_pi_apply x.1
  have hS : MeasurableSet (Set.univ.pi (fun x : Λ => t x.1)) :=
    MeasurableSet.univ_pi fun x => ht x.1 x.2
  have hpre : Λ.restrict ⁻¹' (Set.univ.pi (fun x : Λ => t x.1)) = (Λ : Set (Site d)).pi t := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Finset.mem_coe,
      Finset.restrict]
    exact ⟨fun h x hx => h ⟨x, hx⟩, fun h x => h x.1 x.2⟩
  rw [← hpre, ← Measure.map_apply hmeas hS, ← Measure.map_apply hmeas hS, hmarg Λ]

private lemma integral_finset_sum_measure_aux {ι α : Type*} [MeasurableSpace α] [DecidableEq ι]
    (s : Finset ι) (μ : ι → Measure α) (f : α → ℝ) (hf : ∀ i ∈ s, Integrable f (μ i)) :
    Integrable f (∑ i ∈ s, μ i) ∧ ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp [integrable_zero_measure]
  | @insert a t ha ih =>
    have ha_int : Integrable f (μ a) := hf a (Finset.mem_insert_self a t)
    have ht_int := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    refine ⟨ha_int.add_measure ht_int.1, ?_⟩
    rw [integral_add_measure ha_int ht_int.1, ht_int.2]

private lemma finset_subset_box {d : ℕ} (Λ : Finset (Site d)) :
    ∃ R : ℕ, Λ ⊆ box (d := d) R := by
  induction Λ using Finset.induction_on with
  | empty => exact ⟨0, Finset.empty_subset _⟩
  | @insert x s _ ih =>
    rcases ih with ⟨R, hR⟩
    let Rx : ℕ := Finset.univ.sup fun i : Fin d => (x i).natAbs
    refine ⟨max Rx R, ?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hys
    · rw [mem_box_iff]
      intro i
      have hle : (y i).natAbs ≤ Rx := Finset.le_sup (f := fun i : Fin d => (y i).natAbs) (Finset.mem_univ i)
      have hle' : (y i).natAbs ≤ max Rx R := le_trans hle (le_max_left _ _)
      have habs : |y i| ≤ ((max Rx R : ℕ) : ℤ) := by
        rw [← Int.natCast_natAbs]; exact_mod_cast hle'
      exact abs_le.mp habs
    · exact box_subset_of_le (le_max_right Rx R) (hR hys)

private lemma add_mem_box_of_sub {d L R : ℕ} (hRL : R ≤ L) {x y : Site d}
    (hx : x ∈ box (d := d) (L - R)) (hy : y ∈ box (d := d) R) :
    x + y ∈ box (d := d) L := by
  rw [mem_box_iff] at hx hy ⊢
  intro i
  have hxi := hx i
  have hyi := hy i
  have hsub : ((L - R : ℕ) : ℤ) = (L : ℤ) - (R : ℤ) := Int.ofNat_sub hRL
  simp only [Pi.add_apply]
  omega

private lemma sub_mem_box_of_sub {d L R : ℕ} (hRL : R ≤ L) {x y : Site d}
    (hx : x ∈ box (d := d) (L - R)) (hy : y ∈ box (d := d) R) :
    x - y ∈ box (d := d) L := by
  rw [mem_box_iff] at hx hy ⊢
  intro i
  have hxi := hx i
  have hyi := hy i
  have hsub : ((L - R : ℕ) : ℤ) = (L : ℤ) - (R : ℤ) := Int.ofNat_sub hRL
  simp only [Pi.sub_apply]
  omega

private def cesaroBox {d : ℕ} {Y : Type*} [MeasurableSpace Y] (L : ℕ) (ν : Measure (Site d → Y)) :
    Measure (Site d → Y) :=
  (((box (d := d) L).card : ℝ≥0∞)⁻¹) • ∑ x ∈ box (d := d) L, ν.map (shiftY x)

private lemma box_card_pos (d L : ℕ) : 0 < (box (d := d) L).card := by
  rw [box_card]; positivity

private lemma cesaroBox_isProbabilityMeasure {d : ℕ} {Y : Type*} [MeasurableSpace Y]
    (L : ℕ) (ν : Measure (Site d → Y)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (cesaroBox L ν) := by
  refine ⟨?_⟩
  unfold cesaroBox
  rw [Measure.smul_apply, smul_eq_mul, Measure.finset_sum_apply]
  have hterm : ∀ x ∈ box (d := d) L, (ν.map (shiftY x)) Set.univ = 1 := by
    intro x _
    have hm : Measurable (shiftY (d := d) (Y := Y) x) :=
      measurable_pi_iff.mpr fun y => measurable_pi_apply (y + x)
    rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hpos : ((box (d := d) L).card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (box_card_pos d L).ne'
  exact ENNReal.inv_mul_cancel hpos (ENNReal.natCast_ne_top _)

private lemma integral_cesaroBox {d : ℕ} {Y : Type*}
    [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (L : ℕ) (ν : Measure (Site d → Y)) [IsProbabilityMeasure ν]
    (g : (Site d → Y) → ℝ) (hg : Continuous g) :
    ∫ ω, g ω ∂(cesaroBox L ν) =
      ((box (d := d) L).card : ℝ)⁻¹ * ∑ x ∈ box (d := d) L, ∫ ω, g (shiftY x ω) ∂ν := by
  unfold cesaroBox
  have hg_int : ∀ x ∈ box (d := d) L, Integrable g (ν.map (shiftY x)) := by
    intro x _
    haveI : IsProbabilityMeasure (ν.map (shiftY x)) :=
      isProb_map (continuous_shiftY x).measurable
    exact hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_smul_measure, (integral_finset_sum_measure_aux _ _ _ hg_int).2, smul_eq_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  exact integral_map (continuous_shiftY x).measurable.aemeasurable hg.aestronglyMeasurable

private lemma cesaroBox_shift_diff_bound {d : ℕ} {Y : Type*}
    [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (L R : ℕ) (hRL : R ≤ L) (ν : Measure (Site d → Y)) [IsProbabilityMeasure ν]
    (z : Site d) (hz : z ∈ box (d := d) R)
    (g : (Site d → Y) → ℝ) (hg : Continuous g) (B : ℝ) (hB : 0 ≤ B) (hg_bd : ∀ ω, |g ω| ≤ B) :
    |∫ ω, g (shiftY z ω) ∂(cesaroBox L ν) - ∫ ω, g ω ∂(cesaroBox L ν)| ≤
      (2 * B) * ((((box (d := d) L).card - (box (d := d) (L - R)).card : ℕ) : ℝ) /
        ((box (d := d) L).card : ℝ)) := by
  have hg_shift : Continuous (fun ω => g (shiftY z ω)) := hg.comp (continuous_shiftY z)
  rw [integral_cesaroBox L ν _ hg_shift, integral_cesaroBox L ν g hg]
  set F : Site d → ℝ := fun y => ∫ ω, g (shiftY y ω) ∂ν
  have hF_bd : ∀ y, |F y| ≤ B := by
    intro y
    calc |∫ ω, g (shiftY y ω) ∂ν|
        ≤ ∫ ω, |g (shiftY y ω)| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ _ω, B ∂ν := integral_mono
          ((hg.comp (continuous_shiftY y)).abs.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          (integrable_const B) (fun ω => hg_bd _)
      _ = B := by simp
  have hsum1 : ∑ x ∈ box (d := d) L, ∫ ω, g (shiftY z (shiftY x ω)) ∂ν =
      ∑ y ∈ (box (d := d) L).image (fun x => x + z), F y := by
    rw [Finset.sum_image (fun a _ b _ hab => add_right_cancel hab)]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [F, shiftY_add]
  rw [hsum1]
  change |((box (d := d) L).card : ℝ)⁻¹ * ∑ y ∈ (box (d := d) L).image (fun x => x + z), F y -
      ((box (d := d) L).card : ℝ)⁻¹ * ∑ y ∈ box (d := d) L, F y| ≤ _
  rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  have hsub1 : box (d := d) (L - R) ⊆ box (d := d) L := box_subset_of_le (Nat.sub_le L R)
  have hsub2 : box (d := d) (L - R) ⊆ (box (d := d) L).image (fun x => x + z) := by
    intro y hy
    refine Finset.mem_image.mpr ⟨y - z, sub_mem_box_of_sub hRL hy hz, sub_add_cancel y z⟩
  have hsplit1 := (Finset.sum_sdiff hsub2 (f := F)).symm
  have hsplit2 := (Finset.sum_sdiff hsub1 (f := F)).symm
  rw [hsplit1, hsplit2, add_sub_add_right_eq_sub]
  have hcard_img : ((box (d := d) L).image (fun x => x + z)).card = (box (d := d) L).card :=
    Finset.card_image_of_injective _ (fun a b hab => add_right_cancel hab)
  have hcard_diff1 : (((box (d := d) L).image (fun x => x + z)) \ box (d := d) (L - R)).card =
      (box (d := d) L).card - (box (d := d) (L - R)).card := by
    have := Finset.card_sdiff_add_card_eq_card hsub2
    omega
  have hcard_diff2 : (box (d := d) L \ box (d := d) (L - R)).card =
      (box (d := d) L).card - (box (d := d) (L - R)).card := by
    have := Finset.card_sdiff_add_card_eq_card hsub1
    omega
  have hbd1 : |∑ y ∈ (box (d := d) L).image (fun x => x + z) \ box (d := d) (L - R), F y| ≤
      (((box (d := d) L).card - (box (d := d) (L - R)).card : ℕ) : ℝ) * B := by
    calc |∑ y ∈ (box (d := d) L).image (fun x => x + z) \ box (d := d) (L - R), F y|
        ≤ ∑ y ∈ (box (d := d) L).image (fun x => x + z) \ box (d := d) (L - R), |F y| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _y ∈ (box (d := d) L).image (fun x => x + z) \ box (d := d) (L - R), B :=
          Finset.sum_le_sum fun y _ => hF_bd y
      _ = (((box (d := d) L).card - (box (d := d) (L - R)).card : ℕ) : ℝ) * B := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_diff1]
  have hbd2 : |∑ y ∈ box (d := d) L \ box (d := d) (L - R), F y| ≤
      (((box (d := d) L).card - (box (d := d) (L - R)).card : ℕ) : ℝ) * B := by
    calc |∑ y ∈ box (d := d) L \ box (d := d) (L - R), F y|
        ≤ ∑ y ∈ box (d := d) L \ box (d := d) (L - R), |F y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _y ∈ box (d := d) L \ box (d := d) (L - R), B := Finset.sum_le_sum fun y _ => hF_bd y
      _ = (((box (d := d) L).card - (box (d := d) (L - R)).card : ℕ) : ℝ) * B := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_diff2]
  have htri : |∑ y ∈ (box (d := d) L).image (fun x => x + z) \ box (d := d) (L - R), F y -
      ∑ y ∈ box (d := d) L \ box (d := d) (L - R), F y| ≤
      (2 * B) * (((box (d := d) L).card - (box (d := d) (L - R)).card : ℕ) : ℝ) := by
    have := abs_sub (∑ y ∈ (box (d := d) L).image (fun x => x + z) \ box (d := d) (L - R), F y)
      (∑ y ∈ box (d := d) L \ box (d := d) (L - R), F y)
    linarith
  have hmul := mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr (Nat.cast_nonneg (box (d := d) L).card))
  calc ((box (d := d) L).card : ℝ)⁻¹ *
        |∑ y ∈ (box (d := d) L).image (fun x => x + z) \ box (d := d) (L - R), F y -
          ∑ y ∈ box (d := d) L \ box (d := d) (L - R), F y|
      ≤ ((box (d := d) L).card : ℝ)⁻¹ *
        ((2 * B) * (((box (d := d) L).card - (box (d := d) (L - R)).card : ℕ) : ℝ)) := hmul
    _ = (2 * B) * ((((box (d := d) L).card - (box (d := d) (L - R)).card : ℕ) : ℝ) /
        ((box (d := d) L).card : ℝ)) := by ring

private lemma cesaroBox_marginal_diff_bound {d : ℕ} {Y Z : Type*}
    [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    [TopologicalSpace Z] [CompactSpace Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (L R : ℕ) (hRL : R ≤ L)
    (proj : Y → Z) (hproj : Continuous proj)
    (ν : Measure (Site d → Y)) [IsProbabilityMeasure ν]
    (μ_t : Measure (Site d → Z)) [IsProbabilityMeasure μ_t]
    (hstat : ∀ z : Site d, μ_t.map (shiftY z) = μ_t)
    (hmatch : ν.map (fun ω (x : box (d := d) L) => proj (ω x.1)) =
              μ_t.map (fun η (x : box (d := d) L) => η x.1))
    (Λ : Finset (Site d)) (hΛR : Λ ⊆ box (d := d) R)
    (f : (Λ → Z) → ℝ) (hf : Continuous f) (B : ℝ) (hB : 0 ≤ B) (hf_bd : ∀ u, |f u| ≤ B) :
    |∫ ω, f (fun y : Λ => proj (ω y.1)) ∂(cesaroBox L ν) - ∫ η, f (Λ.restrict η) ∂μ_t| ≤
      (2 * B) * ((((box (d := d) L).card - (box (d := d) (L - R)).card : ℕ) : ℝ) /
        ((box (d := d) L).card : ℝ)) := by
  set I : ℝ := ∫ η, f (Λ.restrict η) ∂μ_t
  have hI_bd : |I| ≤ B := by
    calc |∫ η, f (Λ.restrict η) ∂μ_t|
        ≤ ∫ η, |f (Λ.restrict η)| ∂μ_t := abs_integral_le_integral_abs
      _ ≤ ∫ _η, B ∂μ_t := integral_mono
          ((hf.comp (continuous_pi fun y : Λ => continuous_apply y.1)).abs.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          (integrable_const B) (fun η => hf_bd _)
      _ = B := by simp
  have hg_cont : Continuous (fun ω : Site d → Y => f (fun y : Λ => proj (ω y.1))) :=
    hf.comp (continuous_pi fun y : Λ => hproj.comp (continuous_apply y.1))
  rw [integral_cesaroBox L ν _ hg_cont]
  set F : Site d → ℝ := fun x => ∫ ω, f (fun y : Λ => proj (shiftY x ω y.1)) ∂ν
  have hF_bd : ∀ x, |F x| ≤ B := by
    intro x
    calc |∫ ω, f (fun y : Λ => proj (shiftY x ω y.1)) ∂ν|
        ≤ ∫ ω, |f (fun y : Λ => proj (shiftY x ω y.1))| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ _ω, B ∂ν := integral_mono
          ((hg_cont.comp (continuous_shiftY x)).abs.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          (integrable_const B) (fun ω => hf_bd _)
      _ = B := by simp
  have hF_eq : ∀ x ∈ box (d := d) (L - R), F x = I := by
    intro x hx
    have hmem : ∀ y : Λ, y.1 + x ∈ box (d := d) L := fun y => by
      rw [add_comm]
      exact add_mem_box_of_sub hRL hx (hΛR y.2)
    let φ : (box (d := d) L → Z) → ℝ := fun u => f (fun y : Λ => u ⟨y.1 + x, hmem y⟩)
    have hφ_cont : Continuous φ :=
      hf.comp (continuous_pi fun y : Λ => continuous_apply (⟨y.1 + x, hmem y⟩ : box (d := d) L))
    have hm1 : Measurable (fun ω : Site d → Y => fun v : box (d := d) L => proj (ω v.1)) :=
      (continuous_pi fun v : box (d := d) L => hproj.comp (continuous_apply v.1)).measurable
    have hm2 : Measurable (fun η : Site d → Z => fun v : box (d := d) L => η v.1) :=
      (continuous_pi fun v : box (d := d) L => continuous_apply v.1).measurable
    have hf_η_cont : Continuous (fun η : Site d → Z => f (Λ.restrict η)) :=
      hf.comp (continuous_pi fun y : Λ => continuous_apply y.1)
    calc F x
        = ∫ u, φ u ∂(ν.map (fun ω (v : box (d := d) L) => proj (ω v.1))) :=
          (integral_map hm1.aemeasurable hφ_cont.aestronglyMeasurable).symm
      _ = ∫ u, φ u ∂(μ_t.map (fun η (v : box (d := d) L) => η v.1)) := by rw [hmatch]
      _ = ∫ η, f (Λ.restrict (shiftY x η)) ∂μ_t :=
          integral_map hm2.aemeasurable hφ_cont.aestronglyMeasurable
      _ = ∫ η, f (Λ.restrict η) ∂(μ_t.map (shiftY x)) :=
          (integral_map (continuous_shiftY x).measurable.aemeasurable hf_η_cont.aestronglyMeasurable).symm
      _ = I := by rw [hstat x]
  have hpos_card : ((box (d := d) L).card : ℝ) ≠ 0 := by exact_mod_cast (box_card_pos d L).ne'
  have hI_sum : I = ((box (d := d) L).card : ℝ)⁻¹ * ∑ _x ∈ box (d := d) L, I := by
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hpos_card, one_mul]
  conv_lhs => rw [hI_sum]
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  have hsub : box (d := d) (L - R) ⊆ box (d := d) L := box_subset_of_le (Nat.sub_le L R)
  rw [← Finset.sum_sdiff hsub]
  have hzero_in : ∑ x ∈ box (d := d) (L - R), (F x - I) = 0 :=
    Finset.sum_eq_zero fun x hx => by rw [hF_eq x hx, sub_self]
  rw [hzero_in, add_zero]
  have hcard_diff : (box (d := d) L \ box (d := d) (L - R)).card =
      (box (d := d) L).card - (box (d := d) (L - R)).card := by
    have := Finset.card_sdiff_add_card_eq_card hsub; omega
  have htri : |∑ x ∈ box (d := d) L \ box (d := d) (L - R), (F x - I)| ≤
      (2 * B) * (((box (d := d) L).card - (box (d := d) (L - R)).card : ℕ) : ℝ) := by
    calc |∑ x ∈ box (d := d) L \ box (d := d) (L - R), (F x - I)|
        ≤ ∑ x ∈ box (d := d) L \ box (d := d) (L - R), |F x - I| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ box (d := d) L \ box (d := d) (L - R), (2 * B) :=
          Finset.sum_le_sum fun x _ => by
            have := abs_sub (F x) I
            linarith [hF_bd x, hI_bd]
      _ = (2 * B) * (((box (d := d) L).card - (box (d := d) (L - R)).card : ℕ) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_diff, mul_comm]
  have hmul := mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr (Nat.cast_nonneg (box (d := d) L).card))
  calc ((box (d := d) L).card : ℝ)⁻¹ * |∑ x ∈ box (d := d) L \ box (d := d) (L - R), (F x - I)|
      ≤ ((box (d := d) L).card : ℝ)⁻¹ *
        ((2 * B) * (((box (d := d) L).card - (box (d := d) (L - R)).card : ℕ) : ℝ)) := hmul
    _ = (2 * B) * ((((box (d := d) L).card - (box (d := d) (L - R)).card : ℕ) : ℝ) /
        ((box (d := d) L).card : ℝ)) := by ring

private lemma measurableSet_not_Ioo_cube (m : ℕ) :
    MeasurableSet {u : Fin m → ℝ | ¬ ∀ k : Fin m, 0 < u k ∧ u k < 1} := by
  have heq : {u : Fin m → ℝ | ¬ ∀ k : Fin m, 0 < u k ∧ u k < 1} =
      (⋂ k : Fin m, ({u : Fin m → ℝ | 0 < u k} ∩ {u : Fin m → ℝ | u k < 1}))ᶜ := by
    ext u; simp
  rw [heq]
  exact (MeasurableSet.iInter fun k =>
    (measurableSet_lt measurable_const (measurable_pi_apply k)).inter
      (measurableSet_lt (measurable_pi_apply k) measurable_const)).compl

private lemma finset_prod_le_one_real {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have ht0 : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have ht1 : ∏ i ∈ t, f i ≤ 1 :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    calc f a * ∏ i ∈ t, f i ≤ 1 * 1 := mul_le_mul (h1 a (Finset.mem_insert_self a t)) ht1 ht0 zero_le_one
      _ = 1 := one_mul 1

private lemma ampMap_mem_Icc (n : ℕ) (t : ℝ) : ampMap n t ∈ Set.Icc (0 : ℝ) 1 := by
  unfold ampMap
  split_ifs
  · exact phi2Clamp_mem_Icc t
  · exact idClamp_mem_Icc t

private lemma ampField_ae_Ioo {d n : ℕ} (hn : n = 2 ∨ n = 3) {β : ℝ} (hβ : 0 ≤ β)
    (η : Measure (Config d n)) (hG : IsZeroFieldGibbsState β η) (x : Site d) :
    let e0 : Spin n := stdBasisSpin ⟨0, by omega⟩
    ∀ᵐ ω ∂η, 0 < ampField e0 ω x ∧ ampField e0 ω x < 1 := by
  intro e0
  set Λ : Finset (Site d) := {x}
  set eΛ : Λ ≃ Fin Λ.card := Fintype.equivFinOfCardEq (Fintype.card_coe Λ)
  rcases gibbs_amp_u_density hn hβ Λ η hG with ⟨_, _, p, _, _, _, hmap⟩
  set x0 : Λ := ⟨x, Finset.mem_singleton_self x⟩
  set S : Set (Λ → ℝ) := {f | ¬ (0 < f x0 ∧ f x0 < 1)}
  have hS : MeasurableSet S :=
    ((measurableSet_lt measurable_const (measurable_pi_apply x0)).inter
      (measurableSet_lt (measurable_pi_apply x0) measurable_const)).compl
  have hω_m : Measurable (fun ω : Config d n => fun y : Λ => ampField e0 ω y.1) :=
    (continuous_pi fun y : Λ => (continuous_apply y.1).comp (continuous_ampField e0)).measurable
  have hu_m : Measurable (fun u : Fin Λ.card → ℝ => fun y : Λ => ampMap n (u (eΛ y))) :=
    (continuous_pi fun y : Λ => (continuous_ampMap n).comp (continuous_apply (eΛ y))).measurable
  have hnull_u : (uniformCube Λ.card) ((fun u : Fin Λ.card → ℝ => fun y : Λ => ampMap n (u (eΛ y))) ⁻¹' S) = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp (uniformCube_ae_Ioo Λ.card))
    intro u hu hall
    simp only [S, Set.mem_preimage, Set.mem_setOf_eq] at hu
    exact hu (ampMap_Ioo n (hall (eΛ x0)).1 (hall (eΛ x0)).2)
  have hnull_wd : ((uniformCube Λ.card).withDensity (fun u => ENNReal.ofReal (p u)))
      ((fun u : Fin Λ.card → ℝ => fun y : Λ => ampMap n (u (eΛ y))) ⁻¹' S) = 0 :=
    withDensity_absolutelyContinuous _ _ hnull_u
  rw [ae_iff]
  change η ((fun ω : Config d n => fun y : Λ => ampField e0 ω y.1) ⁻¹' S) = 0
  rw [← Measure.map_apply hω_m hS, ← hmap, Measure.map_apply hu_m hS]
  exact hnull_wd

/-! ### Finite-volume sorting entropy & weak-limit couplings (core analytical engines) -/

set_option maxHeartbeats 800000 in
private lemma exists_stationary_no_crossing_coupling
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (β : ℝ) (hβ : 0 < β)
    (η₁ η₂ : Measure (Config d n))
    (hG₁ : IsZeroFieldGibbsState β η₁) (hE₁ : IsErgodicShift η₁)
    (hG₂ : IsZeroFieldGibbsState β η₂) (hE₂ : IsErgodicShift η₂) :
    let e0 : Spin n := stdBasisSpin ⟨0, by omega⟩
    ∃ π : Measure ((Site d → ℝ) × (Site d → ℝ)),
      IsProbabilityMeasure π ∧
      (∀ z : Site d, π.map (fun p => (shiftAmp z p.1, shiftAmp z p.2)) = π) ∧
      π.map Prod.fst = η₁.map (ampField e0) ∧
      π.map Prod.snd = η₂.map (ampField e0) ∧
      ∀ z : Site d, z ≠ 0 →
        ∀ᵐ p ∂π, max (p.1 0 - p.2 0) 0 * max (p.2 z - p.1 z) 0 = 0 := by
  intro e0
  haveI : NeZero n := ⟨by omega⟩
  haveI : IsProbabilityMeasure η₁ := hG₁.1
  haveI : IsProbabilityMeasure η₂ := hG₂.1
  let I01 := Set.Icc (0 : ℝ) 1
  let Y := I01 × I01
  let ampIcc : Config d n → (Site d → I01) :=
    fun ω x => ⟨ampField e0 ω x, ampField_mem_Icc e0 ω x⟩
  have hampIcc_cont : Continuous ampIcc :=
    continuous_pi fun x =>
      Continuous.subtype_mk ((continuous_apply x).comp (continuous_ampField e0)) _
  let μ₁ : Measure (Site d → I01) := η₁.map ampIcc
  let μ₂ : Measure (Site d → I01) := η₂.map ampIcc
  haveI : IsProbabilityMeasure μ₁ := isProb_map hampIcc_cont.measurable
  haveI : IsProbabilityMeasure μ₂ := isProb_map hampIcc_cont.measurable
  have hμ₁_stat : ∀ z : Site d, μ₁.map (shiftY z) = μ₁ := by
    intro z
    rw [Measure.map_map (continuous_shiftY z).measurable hampIcc_cont.measurable]
    have hcomp : shiftY z ∘ ampIcc = ampIcc ∘ shiftSite z := by
      funext ω x; apply Subtype.ext; rfl
    rw [hcomp, ← Measure.map_map hampIcc_cont.measurable (continuous_shiftSite z).measurable,
      hE₁.2.1 z]
  have hμ₂_stat : ∀ z : Site d, μ₂.map (shiftY z) = μ₂ := by
    intro z
    rw [Measure.map_map (continuous_shiftY z).measurable hampIcc_cont.measurable]
    have hcomp : shiftY z ∘ ampIcc = ampIcc ∘ shiftSite z := by
      funext ω x; apply Subtype.ext; rfl
    rw [hcomp, ← Measure.map_map hampIcc_cont.measurable (continuous_shiftSite z).measurable,
      hE₂.2.1 z]
  -- Build finite-volume sorting couplings `νL L` on `Site d → Y` for each box `box L`
  have hex_box : ∀ L : ℕ,
      let Λ := box (d := d) L
      let M : ℝ := β * ((boundaryEdges Λ).card : ℝ)
      ∃ ν : Measure (Site d → Y),
        IsProbabilityMeasure ν ∧
        ν.map (fun ω (x : Λ) => (ω x.1).1) = μ₁.map (fun r (x : Λ) => r x.1) ∧
        ν.map (fun ω (x : Λ) => (ω x.1).2) = μ₂.map (fun r (x : Λ) => r x.1) ∧
        (∀ (z : Site d) (hz : z ≠ 0) (C_z : Finset (Site d)) (h0 : (0 : Site d) ∈ C_z)
            (hzC : z ∈ C_z) (R_C : ℕ) (hCR : C_z ⊆ box (d := d) R_C) (hRL : R_C ≤ L)
            (a c : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (hc : 0 < c)
            (hlb : ∀ (R T : Λ → ℝ),
              (∀ x : Λ, 0 < R x ∧ R x < 1) → (∀ x : Λ, 0 < T x ∧ T x < 1) →
              c * (∑ i ∈ Λ,
                if hgood : ∃ (hiC : ∀ x ∈ C_z, i + x ∈ Λ),
                           (∀ e ∈ internalEdges (C_z.image (fun x => i + x)), β ≤ β) ∧
                           (∀ (x : Site d) (hx : x ∈ C_z),
                             a ≤ min (R ⟨i + x, hiC x hx⟩) (T ⟨i + x, hiC x hx⟩))
                then max (R ⟨i, by simpa using hgood.choose 0 h0⟩ -
                          T ⟨i, by simpa using hgood.choose 0 h0⟩) 0 *
                     max (T ⟨i + z, hgood.choose z hzC⟩ -
                          R ⟨i + z, hgood.choose z hzC⟩) 0
                else 0) ≤
              ampFreeLogZ n Λ (fun _ => β) (fun x => max (R x) (T x)) +
              ampFreeLogZ n Λ (fun _ => β) (fun x => min (R x) (T x)) -
              ampFreeLogZ n Λ (fun _ => β) R -
              ampFreeLogZ n Λ (fun _ => β) T),
          ∑ i ∈ box (d := d) (L - R_C),
            ∫ ω, ((∏ x ∈ C_z, ramp a (min ((shiftY i ω x).1 : ℝ) ((shiftY i ω x).2 : ℝ))) *
              max (((shiftY i ω 0).1 : ℝ) - ((shiftY i ω 0).2 : ℝ)) 0 *
              max (((shiftY i ω z).2 : ℝ) - ((shiftY i ω z).1 : ℝ)) 0) ∂ν ≤
            4 * M / c) := by
    intro L Λ M
    set eΛ : Λ ≃ Fin Λ.card := Fintype.equivFinOfCardEq (Fintype.card_coe Λ)
    set H : (Fin Λ.card → ℝ) → ℝ := fun u =>
      ampFreeLogZ n Λ (fun _ => β) (fun x => ampMap n (u (eΛ x)))
    set Z : ℝ := ∫ u, Real.exp (H u) ∂(uniformCube Λ.card)
    rcases gibbs_amp_u_density hn hβ.le Λ η₁ hG₁ with
      ⟨hH_meas, ⟨B, hH_bd⟩, p, hp_meas, hp_prob, hp_bd, hp_map⟩
    rcases gibbs_amp_u_density hn hβ.le Λ η₂ hG₂ with
      ⟨_, _, q, hq_meas, hq_prob, hq_bd, hq_map⟩
    have hB_nn : 0 ≤ B := le_trans (abs_nonneg (H 0)) (hH_bd 0)
    have hexpH_int : Integrable (fun u => Real.exp (H u)) (uniformCube Λ.card) := by
      refine Integrable.of_bound (Real.continuous_exp.measurable.comp hH_meas).aestronglyMeasurable
        (Real.exp B) (Filter.Eventually.of_forall fun u => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (abs_le.mp (hH_bd u)).2
    have hZ_pos : 0 < Z := by
      have hle : Real.exp (-B) ≤ Z := by
        calc Real.exp (-B) = ∫ _u, Real.exp (-B) ∂(uniformCube Λ.card) := by simp
          _ ≤ Z := integral_mono (integrable_const _) hexpH_int fun u =>
              Real.exp_le_exp.mpr (abs_le.mp (hH_bd u)).1
      exact lt_of_lt_of_le (Real.exp_pos _) hle
    set c_d : ℝ := Real.exp (-2 * M) * (Real.exp (-B) / Z)
    set C_d : ℝ := Real.exp (2 * M) * (Real.exp B / Z)
    have hc_d : 0 < c_d := mul_pos (Real.exp_pos _) (div_pos (Real.exp_pos _) hZ_pos)
    have hp_cC : ∀ u, c_d ≤ p u ∧ p u ≤ C_d := fun u =>
      ⟨le_trans (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (abs_le.mp (hH_bd u)).1) hZ_pos.le)
          (Real.exp_pos _).le) (hp_bd u).1,
       le_trans (hp_bd u).2 (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (abs_le.mp (hH_bd u)).2) hZ_pos.le)
          (Real.exp_pos _).le)⟩
    have hq_cC : ∀ u, c_d ≤ q u ∧ q u ≤ C_d := fun u =>
      ⟨le_trans (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (abs_le.mp (hH_bd u)).1) hZ_pos.le)
          (Real.exp_pos _).le) (hq_bd u).1,
       le_trans (hq_bd u).2 (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (abs_le.mp (hH_bd u)).2) hZ_pos.le)
          (Real.exp_pos _).le)⟩
    rcases sorting_entropy_inequality Λ.card p q hp_meas hq_meas c_d C_d hc_d
        hp_cC hq_cC hp_prob hq_prob with ⟨π_u, hπu_prob, hπu_fst, hπu_snd, hπu_sort⟩
    haveI : IsProbabilityMeasure π_u := hπu_prob
    have hM_nn : 0 ≤ 2 * M := by positivity
    have hkl_bd : ∫ w, (H (coordMax w) + H (coordMin w) - H w.1 - H w.2) ∂π_u ≤ 4 * M := by
      have hp_bd' : ∀ u, Real.exp (-(2 * M)) * (Real.exp (H u) / Z) ≤ p u ∧
          p u ≤ Real.exp (2 * M) * (Real.exp (H u) / Z) := by simpa [neg_mul] using hp_bd
      have hq_bd' : ∀ u, Real.exp (-(2 * M)) * (Real.exp (H u) / Z) ≤ q u ∧
          q u ≤ Real.exp (2 * M) * (Real.exp (H u) / Z) := by simpa [neg_mul] using hq_bd
      have h := kl_supermod_bound Λ.card H hH_meas B hH_bd p q hp_meas hq_meas (2 * M) hM_nn
        hp_prob hq_prob ⟨hp_bd', hq_bd'⟩ π_u hπu_fst hπu_snd hπu_sort
      linarith
    let embed : (Fin Λ.card → ℝ) × (Fin Λ.card → ℝ) → (Site d → Y) := fun w x =>
      if hx : x ∈ Λ then
        (⟨ampMap n (w.1 (eΛ ⟨x, hx⟩)), ampMap_mem_Icc n _⟩,
         ⟨ampMap n (w.2 (eΛ ⟨x, hx⟩)), ampMap_mem_Icc n _⟩)
      else (⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩)
    have hembed_cont : Continuous embed := by
      refine continuous_pi fun x => ?_
      by_cases hx : x ∈ Λ
      · simp only [embed, hx, ↓reduceDIte]
        exact (Continuous.subtype_mk
            ((continuous_ampMap n).comp ((continuous_apply (eΛ ⟨x, hx⟩)).comp continuous_fst)) _).prodMk
          (Continuous.subtype_mk
            ((continuous_ampMap n).comp ((continuous_apply (eΛ ⟨x, hx⟩)).comp continuous_snd)) _)
      · simp only [embed, hx, ↓reduceDIte]
        exact continuous_const
    let ν : Measure (Site d → Y) := π_u.map embed
    haveI hν_prob : IsProbabilityMeasure ν := isProb_map hembed_cont.measurable
    have hproj_eq : ∀ (η : Measure (Config d n)) (r : (Fin Λ.card → ℝ) → ℝ)
        (hr_map : ((uniformCube Λ.card).withDensity (fun u => ENNReal.ofReal (r u))).map
            (fun u (x : Λ) => ampMap n (u (eΛ x))) =
          η.map (fun ω (x : Λ) => ampField e0 ω x.1)),
        ((uniformCube Λ.card).withDensity (fun u => ENNReal.ofReal (r u))).map
            (fun u (x : Λ) => (⟨ampMap n (u (eΛ x)), ampMap_mem_Icc n _⟩ : I01)) =
          (η.map ampIcc).map (fun f (x : Λ) => f x.1) := by
      intro η r hr_map
      let P_u := (uniformCube Λ.card).withDensity (fun u => ENNReal.ofReal (r u))
      let f_u : (Fin Λ.card → ℝ) → (Λ → I01) :=
        fun u x => ⟨ampMap n (u (eΛ x)), ampMap_mem_Icc n _⟩
      let f_ω : Config d n → (Λ → I01) := fun ω x => ampIcc ω x.1
      let valΛ : (Λ → I01) → (Λ → ℝ) := fun s x => (s x : ℝ)
      have hf_u_m : Measurable f_u :=
        (continuous_pi fun x : Λ => Continuous.subtype_mk
          ((continuous_ampMap n).comp (continuous_apply (eΛ x))) _).measurable
      have hf_ω_m : Measurable f_ω :=
        (continuous_pi fun x : Λ => (continuous_apply x.1).comp hampIcc_cont).measurable
      have hvalΛ_m : Measurable valΛ :=
        (continuous_pi fun x : Λ => continuous_subtype_val.comp (continuous_apply x)).measurable
      have hvalΛ_emb : MeasurableEmbedding valΛ := by
        refine MeasurableEmbedding.mk ?_ hvalΛ_m ?_
        · intro s₁ s₂ h; ext x; exact congrFun h x
        · intro s hs
          have hcont : Continuous valΛ :=
            continuous_pi fun x : Λ => continuous_subtype_val.comp (continuous_apply x)
          have hinj : Function.Injective valΛ := fun s₁ s₂ h => by ext x; exact congrFun h x
          exact hcont.isClosedEmbedding hinj |> fun hce => hce.measurableEmbedding.measurableSet_image' hs
      rw [Measure.map_map (continuous_pi fun x : Λ => continuous_apply x.1).measurable hampIcc_cont.measurable]
      change P_u.map f_u = η.map f_ω
      have hval_eq : (P_u.map f_u).map valΛ = (η.map f_ω).map valΛ := by
        rw [Measure.map_map hvalΛ_m hf_u_m, Measure.map_map hvalΛ_m hf_ω_m]
        exact hr_map
      ext A hA
      have himg : valΛ ⁻¹' (valΛ '' A) = A := Set.preimage_image_eq A hvalΛ_emb.injective
      have h1 := congrArg (fun m : Measure (Λ → ℝ) => m (valΛ '' A)) hval_eq
      rw [Measure.map_apply hvalΛ_m (hvalΛ_emb.measurableSet_image' hA),
        Measure.map_apply hvalΛ_m (hvalΛ_emb.measurableSet_image' hA), himg] at h1
      exact h1
    have hν_m1 : ν.map (fun ω (x : Λ) => (ω x.1).1) = μ₁.map (fun r (x : Λ) => r x.1) := by
      have hm1 : Measurable (fun ω : Site d → Y => fun x : Λ => (ω x.1).1) :=
        (continuous_pi fun x : Λ => continuous_fst.comp (continuous_apply x.1)).measurable
      have hf_u_m : Measurable (fun u : Fin Λ.card → ℝ => fun x : Λ =>
          (⟨ampMap n (u (eΛ x)), ampMap_mem_Icc n _⟩ : I01)) :=
        (continuous_pi fun x : Λ => Continuous.subtype_mk
          ((continuous_ampMap n).comp (continuous_apply (eΛ x))) _).measurable
      rw [Measure.map_map hm1 hembed_cont.measurable]
      have hcomp : (fun ω : Site d → Y => fun x : Λ => (ω x.1).1) ∘ embed =
          (fun u : Fin Λ.card → ℝ => fun x : Λ => (⟨ampMap n (u (eΛ x)), ampMap_mem_Icc n _⟩ : I01)) ∘
            Prod.fst := by
        funext w x; simp [embed, x.2]
      rw [hcomp, ← Measure.map_map hf_u_m measurable_fst, hπu_fst]
      exact hproj_eq η₁ p hp_map
    have hν_m2 : ν.map (fun ω (x : Λ) => (ω x.1).2) = μ₂.map (fun r (x : Λ) => r x.1) := by
      have hm2 : Measurable (fun ω : Site d → Y => fun x : Λ => (ω x.1).2) :=
        (continuous_pi fun x : Λ => continuous_snd.comp (continuous_apply x.1)).measurable
      have hf_u_m : Measurable (fun u : Fin Λ.card → ℝ => fun x : Λ =>
          (⟨ampMap n (u (eΛ x)), ampMap_mem_Icc n _⟩ : I01)) :=
        (continuous_pi fun x : Λ => Continuous.subtype_mk
          ((continuous_ampMap n).comp (continuous_apply (eΛ x))) _).measurable
      rw [Measure.map_map hm2 hembed_cont.measurable]
      have hcomp : (fun ω : Site d → Y => fun x : Λ => (ω x.1).2) ∘ embed =
          (fun u : Fin Λ.card → ℝ => fun x : Λ => (⟨ampMap n (u (eΛ x)), ampMap_mem_Icc n _⟩ : I01)) ∘
            Prod.snd := by
        funext w x; simp [embed, x.2]
      rw [hcomp, ← Measure.map_map hf_u_m measurable_snd, hπu_snd]
      exact hproj_eq η₂ q hq_map
    refine ⟨ν, hν_prob, hν_m1, hν_m2, ?_⟩
    intro z hz C_z h0 hzC R_C hCR hRL a c ha0 ha1 hc hlb
    have hae_w1 : ∀ᵐ w ∂π_u, ∀ k : Fin Λ.card, 0 < w.1 k ∧ w.1 k < 1 := by
      set Bad : Set (Fin Λ.card → ℝ) := {u | ¬ ∀ k : Fin Λ.card, 0 < u k ∧ u k < 1}
      have hBad : MeasurableSet Bad := measurableSet_not_Ioo_cube Λ.card
      rw [ae_iff]
      change π_u (Prod.fst ⁻¹' Bad) = 0
      rw [← Measure.map_apply measurable_fst hBad, hπu_fst]
      exact withDensity_absolutelyContinuous _ _ (ae_iff.mp (uniformCube_ae_Ioo Λ.card))
    have hae_w2 : ∀ᵐ w ∂π_u, ∀ k : Fin Λ.card, 0 < w.2 k ∧ w.2 k < 1 := by
      set Bad : Set (Fin Λ.card → ℝ) := {u | ¬ ∀ k : Fin Λ.card, 0 < u k ∧ u k < 1}
      have hBad : MeasurableSet Bad := measurableSet_not_Ioo_cube Λ.card
      rw [ae_iff]
      change π_u (Prod.snd ⁻¹' Bad) = 0
      rw [← Measure.map_apply measurable_snd hBad, hπu_snd]
      exact withDensity_absolutelyContinuous _ _ (ae_iff.mp (uniformCube_ae_Ioo Λ.card))
    let Fz : (Site d → Y) → ℝ := fun ω =>
      (∏ x ∈ C_z, ramp a (min ((ω x).1 : ℝ) ((ω x).2 : ℝ))) *
      max (((ω 0).1 : ℝ) - ((ω 0).2 : ℝ)) 0 *
      max (((ω z).2 : ℝ) - ((ω z).1 : ℝ)) 0
    have hFz_cont : Continuous Fz := by
      have h1 : Continuous (fun ω : Site d → Y => ∏ x ∈ C_z, ramp a (min ((ω x).1 : ℝ) ((ω x).2 : ℝ))) :=
        continuous_finset_prod _ fun x _ => (continuous_ramp a).comp
          ((continuous_subtype_val.comp (continuous_fst.comp (continuous_apply x))).min
            (continuous_subtype_val.comp (continuous_snd.comp (continuous_apply x))))
      have h2 : Continuous (fun ω : Site d → Y => max (((ω 0).1 : ℝ) - ((ω 0).2 : ℝ)) 0) :=
        ((continuous_subtype_val.comp (continuous_fst.comp (continuous_apply 0))).sub
          (continuous_subtype_val.comp (continuous_snd.comp (continuous_apply 0)))).max continuous_const
      have h3 : Continuous (fun ω : Site d → Y => max (((ω z).2 : ℝ) - ((ω z).1 : ℝ)) 0) :=
        ((continuous_subtype_val.comp (continuous_snd.comp (continuous_apply z))).sub
          (continuous_subtype_val.comp (continuous_fst.comp (continuous_apply z)))).max continuous_const
      exact (h1.mul h2).mul h3
    have hpt_ae : ∀ᵐ w ∂π_u,
        c * ∑ i ∈ box (d := d) (L - R_C), Fz (shiftY i (embed w)) ≤
          H (coordMax w) + H (coordMin w) - H w.1 - H w.2 := by
      filter_upwards [hae_w1, hae_w2] with w hw1 hw2
      let R : Λ → ℝ := fun x => ampMap n (w.1 (eΛ x))
      let T : Λ → ℝ := fun x => ampMap n (w.2 (eΛ x))
      have hR : ∀ x : Λ, 0 < R x ∧ R x < 1 := fun x => ampMap_Ioo n (hw1 (eΛ x)).1 (hw1 (eΛ x)).2
      have hT : ∀ x : Λ, 0 < T x ∧ T x < 1 := fun x => ampMap_Ioo n (hw2 (eΛ x)).1 (hw2 (eΛ x)).2
      have hmax_eq : (fun x : Λ => ampMap n (coordMax w (eΛ x))) = fun x : Λ => max (R x) (T x) := by
        funext x; exact (monotone_ampMap n).map_max
      have hmin_eq : (fun x : Λ => ampMap n (coordMin w (eΛ x))) = fun x : Λ => min (R x) (T x) := by
        funext x; exact (monotone_ampMap n).map_min
      have hlb_w := hlb R T hR hT
      have hH_rew : H (coordMax w) + H (coordMin w) - H w.1 - H w.2 =
          ampFreeLogZ n Λ (fun _ => β) (fun x => max (R x) (T x)) +
          ampFreeLogZ n Λ (fun _ => β) (fun x => min (R x) (T x)) -
          ampFreeLogZ n Λ (fun _ => β) R -
          ampFreeLogZ n Λ (fun _ => β) T := by
        simp only [H, hmax_eq, hmin_eq, R, T]
      rw [hH_rew]
      refine le_trans ?_ hlb_w
      refine mul_le_mul_of_nonneg_left ?_ hc.le
      refine Finset.sum_le_sum_of_subset_of_nonneg (box_subset_of_le (Nat.sub_le L R_C))
        (fun i _ _ => by
          split_ifs
          · exact mul_nonneg (le_max_right _ _) (le_max_right _ _)
          · exact le_rfl) |> le_trans ?_
      refine Finset.sum_le_sum fun i hi => ?_
      have hiC : ∀ x ∈ C_z, i + x ∈ Λ := fun x hx => add_mem_box_of_sub hRL hi (hCR hx)
      by_cases hgood_a : ∀ (x : Site d) (hx : x ∈ C_z), a ≤ min (R ⟨i + x, hiC x hx⟩) (T ⟨i + x, hiC x hx⟩)
      · have hgood : ∃ (hiC' : ∀ x ∈ C_z, i + x ∈ Λ),
            (∀ e ∈ internalEdges (C_z.image (fun x => i + x)), β ≤ β) ∧
            (∀ (x : Site d) (hx : x ∈ C_z), a ≤ min (R ⟨i + x, hiC' x hx⟩) (T ⟨i + x, hiC' x hx⟩)) :=
          ⟨hiC, fun _ _ => le_rfl, hgood_a⟩
        rw [dif_pos hgood]
        have hprod_le : ∏ x ∈ C_z, ramp a (min ((shiftY i (embed w) x).1 : ℝ)
            ((shiftY i (embed w) x).2 : ℝ)) ≤ 1 :=
          finset_prod_le_one_real C_z _ (fun x _ => ramp_nonneg _ _) (fun x _ => ramp_le_one _ _)
        have h0_mem : i ∈ Λ := by simpa using hiC 0 h0
        have hz_mem : i + z ∈ Λ := hiC z hzC
        have hv01 : ((shiftY i (embed w) 0).1 : ℝ) = R ⟨i, h0_mem⟩ := by
          simp [shiftY, embed, h0_mem, R]
        have hv02 : ((shiftY i (embed w) 0).2 : ℝ) = T ⟨i, h0_mem⟩ := by
          simp [shiftY, embed, h0_mem, T]
        have hvz1 : ((shiftY i (embed w) z).1 : ℝ) = R ⟨i + z, hz_mem⟩ := by
          simp [shiftY, embed, hz_mem, add_comm z i, R]
        have hvz2 : ((shiftY i (embed w) z).2 : ℝ) = T ⟨i + z, hz_mem⟩ := by
          simp [shiftY, embed, hz_mem, add_comm z i, T]
        dsimp only [Fz]
        rw [hv01, hv02, hvz1, hvz2, mul_assoc]
        calc (∏ x ∈ C_z, ramp a (min ((shiftY i (embed w) x).1 : ℝ) ((shiftY i (embed w) x).2 : ℝ))) *
              (max (R ⟨i, h0_mem⟩ - T ⟨i, h0_mem⟩) 0 * max (T ⟨i + z, hz_mem⟩ - R ⟨i + z, hz_mem⟩) 0)
            ≤ 1 * (max (R ⟨i, h0_mem⟩ - T ⟨i, h0_mem⟩) 0 * max (T ⟨i + z, hz_mem⟩ - R ⟨i + z, hz_mem⟩) 0) :=
              mul_le_mul_of_nonneg_right hprod_le (mul_nonneg (le_max_right _ _) (le_max_right _ _))
          _ = max (R ⟨i, h0_mem⟩ - T ⟨i, h0_mem⟩) 0 * max (T ⟨i + z, hz_mem⟩ - R ⟨i + z, hz_mem⟩) 0 := one_mul _
      · push_neg at hgood_a
        rcases hgood_a with ⟨x0, hx0, hlt⟩
        have hprod0 : ∏ x ∈ C_z, ramp a (min ((shiftY i (embed w) x).1 : ℝ)
            ((shiftY i (embed w) x).2 : ℝ)) = 0 := by
          refine Finset.prod_eq_zero hx0 ?_
          have hmem : x0 + i ∈ Λ := by rw [add_comm]; exact hiC x0 hx0
          have hv1 : ((shiftY i (embed w) x0).1 : ℝ) = R ⟨i + x0, hiC x0 hx0⟩ := by
            dsimp only [shiftY, embed, R]; rw [dif_pos hmem]
            exact congrArg (fun v : Λ => ampMap n (w.1 (eΛ v))) (Subtype.ext (add_comm x0 i))
          have hv2 : ((shiftY i (embed w) x0).2 : ℝ) = T ⟨i + x0, hiC x0 hx0⟩ := by
            dsimp only [shiftY, embed, T]; rw [dif_pos hmem]
            exact congrArg (fun v : Λ => ampMap n (w.2 (eΛ v))) (Subtype.ext (add_comm x0 i))
          rw [hv1, hv2]
          exact ramp_eq_zero_of_le ha0 hlt.le
        have hFz0 : Fz (shiftY i (embed w)) = 0 := by simp [Fz, hprod0]
        rw [hFz0]
        split_ifs
        · exact mul_nonneg (le_max_right _ _) (le_max_right _ _)
        · exact le_rfl
    have hint_Fz : ∀ i ∈ box (d := d) (L - R_C), Integrable (fun w => Fz (shiftY i (embed w))) π_u := by
      intro i _
      refine Integrable.of_bound ((hFz_cont.comp (continuous_shiftY i)).comp hembed_cont).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun w => ?_)
      have hnn : 0 ≤ Fz (shiftY i (embed w)) :=
        mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => ramp_nonneg _ _) (le_max_right _ _))
          (le_max_right _ _)
      have hle : Fz (shiftY i (embed w)) ≤ 1 := by
        have hp1 : ∏ x ∈ C_z, ramp a (min ((shiftY i (embed w) x).1 : ℝ)
            ((shiftY i (embed w) x).2 : ℝ)) ≤ 1 :=
          finset_prod_le_one_real C_z _ (fun _ _ => ramp_nonneg _ _) (fun _ _ => ramp_le_one _ _)
        have hm1 : max (((shiftY i (embed w) 0).1 : ℝ) - ((shiftY i (embed w) 0).2 : ℝ)) 0 ≤ 1 := by
          have h1 := ((shiftY i (embed w) 0).1).2
          have h2 := ((shiftY i (embed w) 0).2).2
          exact max_le (by linarith [h1.2, h2.1]) zero_le_one
        have hm2 : max (((shiftY i (embed w) z).2 : ℝ) - ((shiftY i (embed w) z).1 : ℝ)) 0 ≤ 1 := by
          have h1 := ((shiftY i (embed w) z).1).2
          have h2 := ((shiftY i (embed w) z).2).2
          exact max_le (by linarith [h2.2, h1.1]) zero_le_one
        dsimp only [Fz]
        have h12 : (∏ x ∈ C_z, ramp a (min ((shiftY i (embed w) x).1 : ℝ)
            ((shiftY i (embed w) x).2 : ℝ))) *
            max (((shiftY i (embed w) 0).1 : ℝ) - ((shiftY i (embed w) 0).2 : ℝ)) 0 ≤ 1 := by
          calc _ ≤ 1 * 1 := mul_le_mul hp1 hm1 (le_max_right _ _) zero_le_one
            _ = 1 := one_mul 1
        calc _ ≤ 1 * 1 := mul_le_mul h12 hm2 (le_max_right _ _) zero_le_one
          _ = 1 := one_mul 1
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]; exact hle
    have hmin_m : Measurable (coordMin (m := Λ.card)) :=
      measurable_pi_iff.mpr fun i =>
        ((measurable_pi_apply i).comp measurable_fst).min ((measurable_pi_apply i).comp measurable_snd)
    have hmax_m : Measurable (coordMax (m := Λ.card)) :=
      measurable_pi_iff.mpr fun i =>
        ((measurable_pi_apply i).comp measurable_fst).max ((measurable_pi_apply i).comp measurable_snd)
    have hint_H : Integrable (fun w => H (coordMax w) + H (coordMin w) - H w.1 - H w.2) π_u := by
      have h1 : Integrable (fun w => H (coordMax w)) π_u :=
        Integrable.of_bound (hH_meas.comp hmax_m).aestronglyMeasurable B
          (Filter.Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hH_bd _)
      have h2 : Integrable (fun w => H (coordMin w)) π_u :=
        Integrable.of_bound (hH_meas.comp hmin_m).aestronglyMeasurable B
          (Filter.Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hH_bd _)
      have h3 : Integrable (fun w : (Fin Λ.card → ℝ) × (Fin Λ.card → ℝ) => H w.1) π_u :=
        Integrable.of_bound (hH_meas.comp measurable_fst).aestronglyMeasurable B
          (Filter.Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hH_bd _)
      have h4 : Integrable (fun w : (Fin Λ.card → ℝ) × (Fin Λ.card → ℝ) => H w.2) π_u :=
        Integrable.of_bound (hH_meas.comp measurable_snd).aestronglyMeasurable B
          (Filter.Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hH_bd _)
      exact ((h1.add h2).sub h3).sub h4
    have hint_lhs : Integrable (fun w => c * ∑ i ∈ box (d := d) (L - R_C), Fz (shiftY i (embed w))) π_u :=
      (integrable_finset_sum _ hint_Fz).const_mul c
    have hmono := integral_mono_ae hint_lhs hint_H hpt_ae
    rw [integral_const_mul, integral_finset_sum _ hint_Fz] at hmono
    have hmap_sum : ∑ i ∈ box (d := d) (L - R_C), ∫ ω, Fz (shiftY i ω) ∂ν =
        ∑ i ∈ box (d := d) (L - R_C), ∫ w, Fz (shiftY i (embed w)) ∂π_u :=
      Finset.sum_congr rfl fun i _ =>
        integral_map hembed_cont.measurable.aemeasurable (hFz_cont.comp (continuous_shiftY i)).aestronglyMeasurable
    rw [le_div_iff₀ hc, mul_comm, hmap_sum]
    linarith
  choose νL hνL_prob hνL_m1 hνL_m2 hνL_nc using hex_box
  let μs : ℕ → ProbabilityMeasure (Site d → Y) := fun L =>
    ⟨cesaroBox L (νL L), @cesaroBox_isProbabilityMeasure d Y _ L (νL L) (hνL_prob L)⟩
  obtain ⟨πP, _, hπcl⟩ := isCompact_univ.exists_mapClusterPt (f := atTop) (u := μs) (by simp)
  let πY : Measure (Site d → Y) := (πP : Measure (Site d → Y))
  haveI : IsProbabilityMeasure πY := πP.prop
  have hcont_int : ∀ (φ : (Site d → Y) → ℝ), Continuous φ →
      Continuous (fun ρ : ProbabilityMeasure (Site d → Y) => ∫ ω, φ ω ∂(ρ : Measure (Site d → Y))) := by
    intro φ hφ
    let bcf : BoundedContinuousFunction (Site d → Y) ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨φ, hφ⟩
    simpa [bcf] using ProbabilityMeasure.continuous_integral_boundedContinuousFunction bcf
  have hcl_eq : ∀ (Φ : ProbabilityMeasure (Site d → Y) → ℝ) (c : ℝ),
      Continuous Φ → Tendsto (Φ ∘ μs) atTop (nhds c) → Φ πP = c := by
    intro Φ c hΦ ht
    have hcl : ClusterPt (Φ πP) (map (Φ ∘ μs) atTop) :=
      hπcl.map hΦ.continuousAt tendsto_map
    exact eq_of_nhds_neBot (hcl.mono ht)
  -- 1. Stationarity of `πY`
  have hπY_stat : ∀ z : Site d, πY.map (shiftY z) = πY := by
    intro z
    haveI : IsProbabilityMeasure (πY.map (shiftY z)) := isProb_map (continuous_shiftY z).measurable
    refine measure_eq_of_cylinder_eq_site (πY.map (shiftY z)) πY fun Λ f hf => ?_
    have hg_cont : Continuous (fun ω : Site d → Y => f (Λ.restrict ω)) :=
      hf.comp (continuous_pi fun x : Λ => continuous_apply x.1)
    have hgs_cont : Continuous (fun ω : Site d → Y => f (Λ.restrict (shiftY z ω))) :=
      hg_cont.comp (continuous_shiftY z)
    rw [integral_map (continuous_shiftY z).measurable.aemeasurable hg_cont.aestronglyMeasurable]
    obtain ⟨B0, hB0⟩ := isCompact_univ.exists_bound_of_continuousOn hg_cont.continuousOn
    set B : ℝ := max B0 0
    have hB_nn : 0 ≤ B := le_max_right _ _
    have hB_bd : ∀ ω : Site d → Y, |f (Λ.restrict ω)| ≤ B := fun ω => by
      have h := hB0 ω (Set.mem_univ ω)
      rw [Real.norm_eq_abs] at h
      exact le_trans h (le_max_left _ _)
    obtain ⟨Rz, hRz⟩ := finset_subset_box ({z} : Finset (Site d))
    have hzR : z ∈ box (d := d) Rz := hRz (Finset.mem_singleton_self z)
    let Φ : ProbabilityMeasure (Site d → Y) → ℝ := fun ρ =>
      (∫ ω, f (Λ.restrict (shiftY z ω)) ∂(ρ : Measure (Site d → Y))) -
      (∫ ω, f (Λ.restrict ω) ∂(ρ : Measure (Site d → Y)))
    have hΦ_cont : Continuous Φ := (hcont_int _ hgs_cont).sub (hcont_int _ hg_cont)
    have hΦ_tends : Tendsto (Φ ∘ μs) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hupper : Tendsto (fun L : ℕ => (2 * B) *
          ((((box (d := d) L).card - (box (d := d) (L - Rz)).card : ℕ) : ℝ) /
            ((box (d := d) L).card : ℝ))) atTop (nhds 0) := by
        simpa using (tendsto_box_shell_ratio d Rz).const_mul (2 * B)
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hupper
      filter_upwards [Filter.eventually_ge_atTop Rz] with L hRL
      haveI : IsProbabilityMeasure (νL L) := hνL_prob L
      rw [Function.comp_apply, Real.norm_eq_abs]
      exact cesaroBox_shift_diff_bound L Rz hRL (νL L) z hzR _ hg_cont B hB_nn hB_bd
    have h0 := hcl_eq Φ 0 hΦ_cont hΦ_tends
    exact sub_eq_zero.mp h0
  -- 2. Marginals of `πY`
  have hπY_m1 : πY.map (fun ω x => (ω x).1) = μ₁ := by
    have hm : Measurable (fun ω : Site d → Y => fun x : Site d => (ω x).1) :=
      (continuous_pi fun x => continuous_fst.comp (continuous_apply x)).measurable
    haveI : IsProbabilityMeasure (πY.map (fun ω x => (ω x).1)) := isProb_map hm
    refine measure_eq_of_cylinder_eq_site _ μ₁ fun Λ f hf => ?_
    have hf_cont : Continuous (fun r : Site d → I01 => f (Λ.restrict r)) :=
      hf.comp (continuous_pi fun x : Λ => continuous_apply x.1)
    have hfp_cont : Continuous (fun ω : Site d → Y => f (fun x : Λ => (ω x.1).1)) :=
      hf.comp (continuous_pi fun x : Λ => continuous_fst.comp (continuous_apply x.1))
    rw [integral_map hm.aemeasurable hf_cont.aestronglyMeasurable]
    obtain ⟨B0, hB0⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
    set B : ℝ := max B0 0
    have hB_nn : 0 ≤ B := le_max_right _ _
    have hB_bd : ∀ u, |f u| ≤ B := fun u => by
      have h := hB0 u (Set.mem_univ u)
      rw [Real.norm_eq_abs] at h
      exact le_trans h (le_max_left _ _)
    obtain ⟨R, hR⟩ := finset_subset_box Λ
    let Φ : ProbabilityMeasure (Site d → Y) → ℝ := fun ρ =>
      (∫ ω, f (fun x : Λ => (ω x.1).1) ∂(ρ : Measure (Site d → Y))) - (∫ r, f (Λ.restrict r) ∂μ₁)
    have hΦ_cont : Continuous Φ := (hcont_int _ hfp_cont).sub continuous_const
    have hΦ_tends : Tendsto (Φ ∘ μs) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hupper : Tendsto (fun L : ℕ => (2 * B) *
          ((((box (d := d) L).card - (box (d := d) (L - R)).card : ℕ) : ℝ) /
            ((box (d := d) L).card : ℝ))) atTop (nhds 0) := by
        simpa using (tendsto_box_shell_ratio d R).const_mul (2 * B)
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hupper
      filter_upwards [Filter.eventually_ge_atTop R] with L hRL
      haveI : IsProbabilityMeasure (νL L) := hνL_prob L
      rw [Function.comp_apply, Real.norm_eq_abs]
      exact cesaroBox_marginal_diff_bound L R hRL (Prod.fst : Y → I01) continuous_fst (νL L) μ₁
        hμ₁_stat (hνL_m1 L) Λ hR f hf B hB_nn hB_bd
    have h0 := hcl_eq Φ 0 hΦ_cont hΦ_tends
    exact sub_eq_zero.mp h0
  have hπY_m2 : πY.map (fun ω x => (ω x).2) = μ₂ := by
    have hm : Measurable (fun ω : Site d → Y => fun x : Site d => (ω x).2) :=
      (continuous_pi fun x => continuous_snd.comp (continuous_apply x)).measurable
    haveI : IsProbabilityMeasure (πY.map (fun ω x => (ω x).2)) := isProb_map hm
    refine measure_eq_of_cylinder_eq_site _ μ₂ fun Λ f hf => ?_
    have hf_cont : Continuous (fun r : Site d → I01 => f (Λ.restrict r)) :=
      hf.comp (continuous_pi fun x : Λ => continuous_apply x.1)
    have hfp_cont : Continuous (fun ω : Site d → Y => f (fun x : Λ => (ω x.1).2)) :=
      hf.comp (continuous_pi fun x : Λ => continuous_snd.comp (continuous_apply x.1))
    rw [integral_map hm.aemeasurable hf_cont.aestronglyMeasurable]
    obtain ⟨B0, hB0⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
    set B : ℝ := max B0 0
    have hB_nn : 0 ≤ B := le_max_right _ _
    have hB_bd : ∀ u, |f u| ≤ B := fun u => by
      have h := hB0 u (Set.mem_univ u)
      rw [Real.norm_eq_abs] at h
      exact le_trans h (le_max_left _ _)
    obtain ⟨R, hR⟩ := finset_subset_box Λ
    let Φ : ProbabilityMeasure (Site d → Y) → ℝ := fun ρ =>
      (∫ ω, f (fun x : Λ => (ω x.1).2) ∂(ρ : Measure (Site d → Y))) - (∫ r, f (Λ.restrict r) ∂μ₂)
    have hΦ_cont : Continuous Φ := (hcont_int _ hfp_cont).sub continuous_const
    have hΦ_tends : Tendsto (Φ ∘ μs) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hupper : Tendsto (fun L : ℕ => (2 * B) *
          ((((box (d := d) L).card - (box (d := d) (L - R)).card : ℕ) : ℝ) /
            ((box (d := d) L).card : ℝ))) atTop (nhds 0) := by
        simpa using (tendsto_box_shell_ratio d R).const_mul (2 * B)
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hupper
      filter_upwards [Filter.eventually_ge_atTop R] with L hRL
      haveI : IsProbabilityMeasure (νL L) := hνL_prob L
      rw [Function.comp_apply, Real.norm_eq_abs]
      exact cesaroBox_marginal_diff_bound L R hRL (Prod.snd : Y → I01) continuous_snd (νL L) μ₂
        hμ₂_stat (hνL_m2 L) Λ hR f hf B hB_nn hB_bd
    have h0 := hcl_eq Φ 0 hΦ_cont hΦ_tends
    exact sub_eq_zero.mp h0
  -- 3. No-crossing on `πY`
  have hπY_pos1 : ∀ᵐ ω ∂πY, ∀ x : Site d, 0 < ((ω x).1 : ℝ) := by
    refine ae_all_iff.mpr fun x => ?_
    set S : Set (Site d → I01) := {r | ¬ (0 < (r x : ℝ))}
    have hmx : Measurable (fun r : Site d → I01 => (r x : ℝ)) :=
      continuous_subtype_val.measurable.comp (measurable_pi_apply x)
    have hS : MeasurableSet S := (measurableSet_lt measurable_const hmx).compl
    have hm1 : Measurable (fun ω : Site d → Y => fun y : Site d => (ω y).1) :=
      (continuous_pi fun y => continuous_fst.comp (continuous_apply y)).measurable
    rw [ae_iff]
    change πY ((fun ω : Site d → Y => fun y : Site d => (ω y).1) ⁻¹' S) = 0
    rw [← Measure.map_apply hm1 hS, hπY_m1, Measure.map_apply hampIcc_cont.measurable hS]
    refine measure_mono_null ?_ (ae_iff.mp (ampField_ae_Ioo hn hβ.le η₁ hG₁ x))
    intro ω hω ⟨h0, _⟩; exact hω h0
  have hπY_pos2 : ∀ᵐ ω ∂πY, ∀ x : Site d, 0 < ((ω x).2 : ℝ) := by
    refine ae_all_iff.mpr fun x => ?_
    set S : Set (Site d → I01) := {r | ¬ (0 < (r x : ℝ))}
    have hmx : Measurable (fun r : Site d → I01 => (r x : ℝ)) :=
      continuous_subtype_val.measurable.comp (measurable_pi_apply x)
    have hS : MeasurableSet S := (measurableSet_lt measurable_const hmx).compl
    have hm2 : Measurable (fun ω : Site d → Y => fun y : Site d => (ω y).2) :=
      (continuous_pi fun y => continuous_snd.comp (continuous_apply y)).measurable
    rw [ae_iff]
    change πY ((fun ω : Site d → Y => fun y : Site d => (ω y).2) ⁻¹' S) = 0
    rw [← Measure.map_apply hm2 hS, hπY_m2, Measure.map_apply hampIcc_cont.measurable hS]
    refine measure_mono_null ?_ (ae_iff.mp (ampField_ae_Ioo hn hβ.le η₂ hG₂ x))
    intro ω hω ⟨h0, _⟩; exact hω h0
  have hπY_nc : ∀ z : Site d, z ≠ 0 →
      ∀ᵐ ω ∂πY, max (((ω 0).1 : ℝ) - ((ω 0).2 : ℝ)) 0 *
        max (((ω z).2 : ℝ) - ((ω z).1 : ℝ)) 0 = 0 := by
    intro z hz
    rcases strictInteraction_supermod_lower_bound d n (by omega) hn z hz with
      ⟨C_z, h0, hzC, hlb_all⟩
    obtain ⟨R_C, hCR⟩ := finset_subset_box C_z
    have hzero_k : ∀ k : ℕ,
        let a : ℝ := ((k : ℝ) + 3)⁻¹
        ∀ᵐ ω ∂πY, (∏ x ∈ C_z, ramp a (min ((ω x).1 : ℝ) ((ω x).2 : ℝ))) *
          max (((ω 0).1 : ℝ) - ((ω 0).2 : ℝ)) 0 *
          max (((ω z).2 : ℝ) - ((ω z).1 : ℝ)) 0 = 0 := by
      intro k a
      have ha0 : 0 < a := by positivity
      have ha1 : a < 1 := by
        dsimp only [a]; rw [inv_lt_one_iff₀]; right; linarith
      rcases hlb_all a β β ha0 ha1 hβ le_rfl with ⟨c, hc, hlb_c⟩
      let Fz : (Site d → Y) → ℝ := fun ω =>
        (∏ x ∈ C_z, ramp a (min ((ω x).1 : ℝ) ((ω x).2 : ℝ))) *
        max (((ω 0).1 : ℝ) - ((ω 0).2 : ℝ)) 0 *
        max (((ω z).2 : ℝ) - ((ω z).1 : ℝ)) 0
      have hFz_cont : Continuous Fz := by
        have h1 : Continuous (fun ω : Site d → Y => ∏ x ∈ C_z, ramp a (min ((ω x).1 : ℝ) ((ω x).2 : ℝ))) :=
          continuous_finset_prod _ fun x _ => (continuous_ramp a).comp
            ((continuous_subtype_val.comp (continuous_fst.comp (continuous_apply x))).min
              (continuous_subtype_val.comp (continuous_snd.comp (continuous_apply x))))
        have h2 : Continuous (fun ω : Site d → Y => max (((ω 0).1 : ℝ) - ((ω 0).2 : ℝ)) 0) :=
          ((continuous_subtype_val.comp (continuous_fst.comp (continuous_apply 0))).sub
            (continuous_subtype_val.comp (continuous_snd.comp (continuous_apply 0)))).max continuous_const
        have h3 : Continuous (fun ω : Site d → Y => max (((ω z).2 : ℝ) - ((ω z).1 : ℝ)) 0) :=
          ((continuous_subtype_val.comp (continuous_snd.comp (continuous_apply z))).sub
            (continuous_subtype_val.comp (continuous_fst.comp (continuous_apply z)))).max continuous_const
        exact (h1.mul h2).mul h3
      have hFz_nn : ∀ ω, 0 ≤ Fz ω := fun ω =>
        mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => ramp_nonneg _ _) (le_max_right _ _))
          (le_max_right _ _)
      have hFz_le1 : ∀ ω, Fz ω ≤ 1 := fun ω => by
        have hp1 : ∏ x ∈ C_z, ramp a (min ((ω x).1 : ℝ) ((ω x).2 : ℝ)) ≤ 1 :=
          finset_prod_le_one_real C_z _ (fun _ _ => ramp_nonneg _ _) (fun _ _ => ramp_le_one _ _)
        have hm1 : max (((ω 0).1 : ℝ) - ((ω 0).2 : ℝ)) 0 ≤ 1 :=
          max_le (by linarith [((ω 0).1).2.2, ((ω 0).2).2.1]) zero_le_one
        have hm2 : max (((ω z).2 : ℝ) - ((ω z).1 : ℝ)) 0 ≤ 1 :=
          max_le (by linarith [((ω z).2).2.2, ((ω z).1).2.1]) zero_le_one
        have h12 : (∏ x ∈ C_z, ramp a (min ((ω x).1 : ℝ) ((ω x).2 : ℝ))) *
            max (((ω 0).1 : ℝ) - ((ω 0).2 : ℝ)) 0 ≤ 1 := by
          calc _ ≤ 1 * 1 := mul_le_mul hp1 hm1 (le_max_right _ _) zero_le_one
            _ = 1 := one_mul 1
        dsimp only [Fz]
        calc _ ≤ 1 * 1 := mul_le_mul h12 hm2 (le_max_right _ _) zero_le_one
          _ = 1 := one_mul 1
      let Φ : ProbabilityMeasure (Site d → Y) → ℝ := fun ρ =>
        ∫ ω, Fz ω ∂(ρ : Measure (Site d → Y))
      have hΦ_cont : Continuous Φ := hcont_int Fz hFz_cont
      have hΦ_tends : Tendsto (Φ ∘ μs) atTop (nhds 0) := by
        have hupper : Tendsto (fun L : ℕ =>
            (4 * β / c) * (((boundaryEdges (box (d := d) L)).card : ℝ) / ((box (d := d) L).card : ℝ)) +
            ((((box (d := d) L).card - (box (d := d) (L - R_C)).card : ℕ) : ℝ) /
              ((box (d := d) L).card : ℝ))) atTop (nhds 0) := by
          have h1 := (tendsto_boundaryEdges_box_ratio d).const_mul (4 * β / c)
          have h2 := tendsto_box_shell_ratio d R_C
          simpa using h1.add h2
        refine squeeze_zero'
          (Filter.Eventually.of_forall fun L => integral_nonneg hFz_nn) ?_ hupper
        filter_upwards [Filter.eventually_ge_atTop R_C] with L hRL
        haveI : IsProbabilityMeasure (νL L) := hνL_prob L
        change ∫ ω, Fz ω ∂(cesaroBox L (νL L)) ≤ _
        rw [integral_cesaroBox L (νL L) Fz hFz_cont]
        have hsub : box (d := d) (L - R_C) ⊆ box (d := d) L := box_subset_of_le (Nat.sub_le L R_C)
        rw [← Finset.sum_sdiff hsub]
        have hnc_L := hνL_nc L z hz C_z h0 hzC R_C hCR hRL a c ha0 ha1 hc
          (fun R T hR hT => by
            simpa only [] using hlb_c (box (d := d) L) (fun _ => β) (fun _ => hβ.le) (fun _ => le_rfl) R T hR hT)
        have hshell : ∑ i ∈ box (d := d) L \ box (d := d) (L - R_C), ∫ ω, Fz (shiftY i ω) ∂(νL L) ≤
            (((box (d := d) L).card - (box (d := d) (L - R_C)).card : ℕ) : ℝ) := by
          have hcard : (box (d := d) L \ box (d := d) (L - R_C)).card =
              (box (d := d) L).card - (box (d := d) (L - R_C)).card := by
            have := Finset.card_sdiff_add_card_eq_card hsub; omega
          calc ∑ i ∈ box (d := d) L \ box (d := d) (L - R_C), ∫ ω, Fz (shiftY i ω) ∂(νL L)
              ≤ ∑ _i ∈ box (d := d) L \ box (d := d) (L - R_C), (1 : ℝ) :=
                Finset.sum_le_sum fun i _ => by
                  calc ∫ ω, Fz (shiftY i ω) ∂(νL L)
                      ≤ ∫ _ω, (1 : ℝ) ∂(νL L) := integral_mono
                        ((hFz_cont.comp (continuous_shiftY i)).integrable_of_hasCompactSupport
                          (HasCompactSupport.of_compactSpace _))
                        (integrable_const 1) (fun ω => hFz_le1 _)
                    _ = 1 := by simp
            _ = (((box (d := d) L).card - (box (d := d) (L - R_C)).card : ℕ) : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
        have hsum_le : (∑ i ∈ box (d := d) L \ box (d := d) (L - R_C), ∫ ω, Fz (shiftY i ω) ∂(νL L)) +
            (∑ i ∈ box (d := d) (L - R_C), ∫ ω, Fz (shiftY i ω) ∂(νL L)) ≤
            (((box (d := d) L).card - (box (d := d) (L - R_C)).card : ℕ) : ℝ) +
            4 * (β * ((boundaryEdges (box (d := d) L)).card : ℝ)) / c := by
          linarith
        have hmul := mul_le_mul_of_nonneg_left hsum_le
          (inv_nonneg.mpr (Nat.cast_nonneg (box (d := d) L).card))
        calc ((box (d := d) L).card : ℝ)⁻¹ *
              ((∑ i ∈ box (d := d) L \ box (d := d) (L - R_C), ∫ ω, Fz (shiftY i ω) ∂(νL L)) +
               (∑ i ∈ box (d := d) (L - R_C), ∫ ω, Fz (shiftY i ω) ∂(νL L)))
            ≤ ((box (d := d) L).card : ℝ)⁻¹ *
              ((((box (d := d) L).card - (box (d := d) (L - R_C)).card : ℕ) : ℝ) +
               4 * (β * ((boundaryEdges (box (d := d) L)).card : ℝ)) / c) := hmul
          _ = (4 * β / c) * (((boundaryEdges (box (d := d) L)).card : ℝ) / ((box (d := d) L).card : ℝ)) +
              ((((box (d := d) L).card - (box (d := d) (L - R_C)).card : ℕ) : ℝ) /
                ((box (d := d) L).card : ℝ)) := by ring
      have hint0 : ∫ ω, Fz ω ∂πY = 0 := hcl_eq Φ 0 hΦ_cont hΦ_tends
      exact (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hFz_nn)
        (hFz_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hint0
    filter_upwards [ae_all_iff.mpr hzero_k, hπY_pos1, hπY_pos2] with ω hωk hpos1 hpos2
    have hC_ne : C_z.Nonempty := ⟨0, h0⟩
    set m : ℝ := C_z.inf' hC_ne (fun x => min ((ω x).1 : ℝ) ((ω x).2 : ℝ))
    have hm_pos : 0 < m := by
      rw [Finset.lt_inf'_iff]
      intro x _
      exact lt_min (hpos1 x) (hpos2 x)
    obtain ⟨k, hk⟩ := exists_nat_gt (2 / m)
    set a : ℝ := ((k : ℝ) + 3)⁻¹
    have ha0 : 0 < a := by positivity
    have h2a_le : 2 * a ≤ m := by
      dsimp only [a]
      have hk_pos : 0 < (k : ℝ) + 3 := by positivity
      have h1 : 2 / m < (k : ℝ) + 3 := by linarith
      rw [div_lt_iff₀ hm_pos] at h1
      rw [mul_inv_le_iff₀ hk_pos]
      linarith
    have hprod1 : ∏ x ∈ C_z, ramp a (min ((ω x).1 : ℝ) ((ω x).2 : ℝ)) = 1 :=
      Finset.prod_eq_one fun x hx =>
        ramp_eq_one_of_ge ha0 (le_trans h2a_le (Finset.inf'_le _ hx))
    have hkz := hωk k
    rw [hprod1, one_mul] at hkz
    exact hkz
  -- 4. Push `πY` forward to `(Site d → ℝ) × (Site d → ℝ)`
  let toRealPair : (Site d → Y) → (Site d → ℝ) × (Site d → ℝ) :=
    fun ω => (fun x => ((ω x).1 : ℝ), fun x => ((ω x).2 : ℝ))
  have htrp_cont : Continuous toRealPair :=
    (continuous_pi fun x => continuous_subtype_val.comp (continuous_fst.comp (continuous_apply x))).prodMk
      (continuous_pi fun x => continuous_subtype_val.comp (continuous_snd.comp (continuous_apply x)))
  let π : Measure ((Site d → ℝ) × (Site d → ℝ)) := πY.map toRealPair
  haveI hπ_prob : IsProbabilityMeasure π := isProb_map htrp_cont.measurable
  refine ⟨π, hπ_prob, ?_, ?_, ?_, ?_⟩
  · intro z
    have hsp_m : Measurable (fun p : (Site d → ℝ) × (Site d → ℝ) => (shiftAmp z p.1, shiftAmp z p.2)) :=
      ((continuous_shiftAmp z).measurable.comp measurable_fst).prodMk
        ((continuous_shiftAmp z).measurable.comp measurable_snd)
    rw [Measure.map_map hsp_m htrp_cont.measurable]
    have hcomp : (fun p : (Site d → ℝ) × (Site d → ℝ) => (shiftAmp z p.1, shiftAmp z p.2)) ∘ toRealPair =
        toRealPair ∘ shiftY z := rfl
    rw [hcomp, ← Measure.map_map htrp_cont.measurable (continuous_shiftY z).measurable, hπY_stat z]
  · rw [Measure.map_map measurable_fst htrp_cont.measurable]
    have hcomp : Prod.fst ∘ toRealPair =
        (fun r : Site d → I01 => fun x : Site d => (r x : ℝ)) ∘ (fun ω : Site d → Y => fun x => (ω x).1) := rfl
    have hval_m : Measurable (fun r : Site d → I01 => fun x : Site d => (r x : ℝ)) :=
      (continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)).measurable
    have hm1 : Measurable (fun ω : Site d → Y => fun x : Site d => (ω x).1) :=
      (continuous_pi fun x => continuous_fst.comp (continuous_apply x)).measurable
    rw [hcomp, ← Measure.map_map hval_m hm1, hπY_m1,
      Measure.map_map hval_m hampIcc_cont.measurable]
    rfl
  · rw [Measure.map_map measurable_snd htrp_cont.measurable]
    have hcomp : Prod.snd ∘ toRealPair =
        (fun r : Site d → I01 => fun x : Site d => (r x : ℝ)) ∘ (fun ω : Site d → Y => fun x => (ω x).2) := rfl
    have hval_m : Measurable (fun r : Site d → I01 => fun x : Site d => (r x : ℝ)) :=
      (continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)).measurable
    have hm2 : Measurable (fun ω : Site d → Y => fun x : Site d => (ω x).2) :=
      (continuous_pi fun x => continuous_snd.comp (continuous_apply x)).measurable
    rw [hcomp, ← Measure.map_map hval_m hm2, hπY_m2,
      Measure.map_map hval_m hampIcc_cont.measurable]
    rfl
  · intro z hz
    set A : Set ((Site d → ℝ) × (Site d → ℝ)) :=
      {p | max (p.1 0 - p.2 0) 0 * max (p.2 z - p.1 z) 0 = 0}
    have hA : MeasurableSet A :=
      measurableSet_eq_fun
        ((((measurable_pi_apply 0).comp measurable_fst).sub ((measurable_pi_apply 0).comp measurable_snd)).max measurable_const
          |>.mul ((((measurable_pi_apply z).comp measurable_snd).sub ((measurable_pi_apply z).comp measurable_fst)).max measurable_const))
        measurable_const
    rw [ae_iff]
    change π Aᶜ = 0
    rw [Measure.map_apply htrp_cont.measurable hA.compl]
    exact ae_iff.mp (hπY_nc z hz)

/-! ### Proposition 3.1 and its equal-second-moment corollary -/

/-- **Proposition 3.1 (`prop:sorting`)**:
Let `d ≥ 3`, `n ∈ {2, 3}`, `0 < β`, and let `η₁, η₂` be translation-ergodic stationary
zero-field Gibbs states at `β` with unit axes `u₁, u₂ : Spin n`.
If `∫ ω, (spinDot u₁ (ω 0))^2 ∂η₁ ≤ ∫ ω, (spinDot u₂ (ω 0))^2 ∂η₂`, then there exists a
stationary probability coupling `π` of `η₁.map (ampField u₁)` and `η₂.map (ampField u₂)`
concentrated on `{p | ∀ x, p.1 x ≤ p.2 x}`.
In particular, if the two one-site second moments are equal, then
`η₁.map (ampField u₁) = η₂.map (ampField u₂)`. -/
theorem prop_3_1_amplitude_order
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (β : ℝ) (hβ : 0 < β)
    (η₁ η₂ : Measure (Config d n))
    (hG₁ : IsZeroFieldGibbsState β η₁) (hE₁ : IsErgodicShift η₁)
    (hG₂ : IsZeroFieldGibbsState β η₂) (hE₂ : IsErgodicShift η₂)
    (u₁ u₂ : Spin n)
    (hm2 : ∫ ω, (spinDot u₁ (ω 0)) ^ 2 ∂η₁ ≤ ∫ ω, (spinDot u₂ (ω 0)) ^ 2 ∂η₂) :
    ∃ π : Measure ((Site d → ℝ) × (Site d → ℝ)),
      IsProbabilityMeasure π ∧
      (∀ z : Site d, π.map (fun p => (shiftAmp z p.1, shiftAmp z p.2)) = π) ∧
      π.map Prod.fst = η₁.map (ampField u₁) ∧
      π.map Prod.snd = η₂.map (ampField u₂) ∧
      ∀ᵐ p ∂π, ∀ x : Site d, p.1 x ≤ p.2 x := by
  haveI : NeZero n := ⟨by omega⟩
  haveI : IsProbabilityMeasure η₁ := hG₁.1
  haveI : IsProbabilityMeasure η₂ := hG₂.1
  let e0 : Spin n := stdBasisSpin ⟨0, by omega⟩
  let R₁ : Vec n ≃ₗᵢ[ℝ] Vec n := householderIso u₁ e0
  let R₂ : Vec n ≃ₗᵢ[ℝ] Vec n := householderIso u₂ e0
  let η₁' : Measure (Config d n) := η₁.map (rotateConfig R₁)
  let η₂' : Measure (Config d n) := η₂.map (rotateConfig R₂)
  have hG₁' : IsZeroFieldGibbsState β η₁' := isZeroFieldGibbsState_map_rotateConfig β η₁ hG₁ R₁
  have hG₂' : IsZeroFieldGibbsState β η₂' := isZeroFieldGibbsState_map_rotateConfig β η₂ hG₂ R₂
  have hE₁' : IsErgodicShift η₁' := isErgodicShift_map_rotateConfig η₁ hE₁ R₁
  have hE₂' : IsErgodicShift η₂' := isErgodicShift_map_rotateConfig η₂ hE₂ R₂
  have hamp₁ : η₁'.map (ampField e0) = η₁.map (ampField u₁) := by
    rw [Measure.map_map (continuous_ampField e0).measurable (continuous_rotateConfig R₁).measurable]
    congr 1; funext ω
    have hrot : rotateSpin R₁ u₁ = e0 := rotateSpin_householderIso u₁ e0
    simpa [hrot] using ampField_rotateConfig R₁ u₁ ω
  have hamp₂ : η₂'.map (ampField e0) = η₂.map (ampField u₂) := by
    rw [Measure.map_map (continuous_ampField e0).measurable (continuous_rotateConfig R₂).measurable]
    congr 1; funext ω
    have hrot : rotateSpin R₂ u₂ = e0 := rotateSpin_householderIso u₂ e0
    simpa [hrot] using ampField_rotateConfig R₂ u₂ ω
  rcases exists_stationary_no_crossing_coupling d n hd hn β hβ η₁' η₂' hG₁' hE₁' hG₂' hE₂' with
    ⟨π, hπ_prob, hπ_stat, hπ_fst', hπ_snd', hπ_nc⟩
  haveI : IsProbabilityMeasure π := hπ_prob
  have hπ_fst : π.map Prod.fst = η₁.map (ampField u₁) := hπ_fst'.trans hamp₁
  have hπ_snd : π.map Prod.snd = η₂.map (ampField u₂) := hπ_snd'.trans hamp₂
  let shiftPair : Site d → ((Site d → ℝ) × (Site d → ℝ)) → ((Site d → ℝ) × (Site d → ℝ)) :=
    fun z p => (shiftAmp z p.1, shiftAmp z p.2)
  have hsp_meas : ∀ z : Site d, Measurable (shiftPair z) := fun z =>
    ((continuous_shiftAmp z).measurable.comp measurable_fst).prodMk
      ((continuous_shiftAmp z).measurable.comp measurable_snd)
  have hord : ∀ᵐ p ∂π, (∀ x : Site d, p.1 x ≤ p.2 x) ∨ (∀ x : Site d, p.2 x ≤ p.1 x) :=
    ae_ordered_of_no_crossing π shiftPair hsp_meas hπ_stat Prod.fst Prod.snd
      measurable_fst measurable_snd (fun _ _ => rfl) (fun _ _ => rfl) hπ_nc
  set E_le : Set ((Site d → ℝ) × (Site d → ℝ)) := {p | ∀ x : Site d, p.1 x ≤ p.2 x}
  have hE_meas : MeasurableSet E_le := by
    have : E_le = ⋂ x : Site d, {p : (Site d → ℝ) × (Site d → ℝ) | p.1 x ≤ p.2 x} := by
      ext p; simp [E_le]
    rw [this]
    exact MeasurableSet.iInter fun x =>
      measurableSet_le ((measurable_pi_apply x).comp measurable_fst)
        ((measurable_pi_apply x).comp measurable_snd)
  have hE_inv : ∀ z : Site d, shiftPair z ⁻¹' E_le = E_le := by
    intro z
    ext p
    simp only [E_le, shiftPair, shiftAmp, Set.mem_preimage, Set.mem_setOf_eq]
    constructor
    · intro h x; simpa using h (x - z)
    · intro h x; exact h (x + z)
  have hIcc1 : ∀ᵐ p ∂π, 0 ≤ p.1 0 ∧ p.1 0 ≤ 1 := by
    set B0 : Set (Site d → ℝ) := {r | 0 ≤ r 0 ∧ r 0 ≤ 1}
    have hB0 : MeasurableSet B0 :=
      (measurableSet_le measurable_const (measurable_pi_apply 0)).inter
        (measurableSet_le (measurable_pi_apply 0) measurable_const)
    have h0 : (η₁.map (ampField u₁)) B0ᶜ = 0 := by
      rw [Measure.map_apply (continuous_ampField u₁).measurable hB0.compl]
      have hempty : ampField u₁ ⁻¹' B0ᶜ = ∅ := by
        ext ω; simp [B0, ampField_mem_Icc]
      rw [hempty, measure_empty]
    rw [ae_iff]
    have hpre : {p : (Site d → ℝ) × (Site d → ℝ) | ¬ (0 ≤ p.1 0 ∧ p.1 0 ≤ 1)} = Prod.fst ⁻¹' B0ᶜ :=
      rfl
    rw [hpre, ← Measure.map_apply measurable_fst hB0.compl, hπ_fst, h0]
  have hIcc2 : ∀ᵐ p ∂π, 0 ≤ p.2 0 ∧ p.2 0 ≤ 1 := by
    set B0 : Set (Site d → ℝ) := {r | 0 ≤ r 0 ∧ r 0 ≤ 1}
    have hB0 : MeasurableSet B0 :=
      (measurableSet_le measurable_const (measurable_pi_apply 0)).inter
        (measurableSet_le (measurable_pi_apply 0) measurable_const)
    have h0 : (η₂.map (ampField u₂)) B0ᶜ = 0 := by
      rw [Measure.map_apply (continuous_ampField u₂).measurable hB0.compl]
      have hempty : ampField u₂ ⁻¹' B0ᶜ = ∅ := by
        ext ω; simp [B0, ampField_mem_Icc]
      rw [hempty, measure_empty]
    rw [ae_iff]
    have hpre : {p : (Site d → ℝ) × (Site d → ℝ) | ¬ (0 ≤ p.2 0 ∧ p.2 0 ≤ 1)} = Prod.snd ⁻¹' B0ᶜ :=
      rfl
    rw [hpre, ← Measure.map_apply measurable_snd hB0.compl, hπ_snd, h0]
  by_cases hpos : π E_le ≠ 0
  · let π' : Measure ((Site d → ℝ) × (Site d → ℝ)) := (π E_le)⁻¹ • π.restrict E_le
    haveI hπ'_prob : IsProbabilityMeasure π' := by
      refine ⟨?_⟩
      simp only [π', Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
      exact ENNReal.inv_mul_cancel hpos (measure_ne_top π E_le)
    have hπ'_stat : ∀ z : Site d, π'.map (shiftPair z) = π' := by
      intro z
      ext A hA
      rw [Measure.map_apply (hsp_meas z) hA]
      simp only [π', Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (hsp_meas z hA),
        Measure.restrict_apply hA]
      congr 1
      have hinter : shiftPair z ⁻¹' A ∩ E_le = shiftPair z ⁻¹' (A ∩ E_le) := by
        rw [Set.preimage_inter, hE_inv z]
      rw [hinter, ← Measure.map_apply (hsp_meas z) (hA.inter hE_meas), hπ_stat z]
    haveI : IsProbabilityMeasure (η₁.map (ampField u₁)) :=
      isProb_map (continuous_ampField u₁).measurable
    haveI : IsProbabilityMeasure (η₂.map (ampField u₂)) :=
      isProb_map (continuous_ampField u₂).measurable
    haveI : IsProbabilityMeasure (π'.map Prod.fst) := isProb_map measurable_fst
    haveI : IsProbabilityMeasure (π'.map Prod.snd) := isProb_map measurable_snd
    have hshift_zero : ∀ r : Site d → ℝ, shiftAmp 0 r = r := fun r => by
      ext x; simp [shiftAmp]
    have hshift_add : ∀ z w : Site d, ∀ r : Site d → ℝ,
        shiftAmp z (shiftAmp w r) = shiftAmp (w + z) r := fun z w r => by
      ext x; simp only [shiftAmp]; congr 1; abel
    have hπ'_fst_stat : ∀ z : Site d, (π'.map Prod.fst).map (shiftAmp z) = π'.map Prod.fst := by
      intro z
      rw [Measure.map_map (continuous_shiftAmp z).measurable measurable_fst]
      have hcomp : shiftAmp z ∘ Prod.fst =
          Prod.fst ∘ shiftPair z := rfl
      rw [hcomp, ← Measure.map_map measurable_fst (hsp_meas z), hπ'_stat z]
    have hπ'_snd_stat : ∀ z : Site d, (π'.map Prod.snd).map (shiftAmp z) = π'.map Prod.snd := by
      intro z
      rw [Measure.map_map (continuous_shiftAmp z).measurable measurable_snd]
      have hcomp : shiftAmp z ∘ Prod.snd =
          Prod.snd ∘ shiftPair z := rfl
      rw [hcomp, ← Measure.map_map measurable_snd (hsp_meas z), hπ'_stat z]
    have hπ'_fst_ac : π'.map Prod.fst ≪ η₁.map (ampField u₁) := by
      refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
      rw [← hπ_fst, Measure.map_apply measurable_fst hA] at h0
      rw [Measure.map_apply measurable_fst hA]
      simp only [π', Measure.smul_apply, smul_eq_mul,
        Measure.restrict_apply (measurable_fst hA)]
      have hsub : π (Prod.fst ⁻¹' A ∩ E_le) = 0 :=
        measure_mono_null Set.inter_subset_left h0
      rw [hsub, mul_zero]
    have hπ'_snd_ac : π'.map Prod.snd ≪ η₂.map (ampField u₂) := by
      refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
      rw [← hπ_snd, Measure.map_apply measurable_snd hA] at h0
      rw [Measure.map_apply measurable_snd hA]
      simp only [π', Measure.smul_apply, smul_eq_mul,
        Measure.restrict_apply (measurable_snd hA)]
      have hsub : π (Prod.snd ⁻¹' A ∩ E_le) = 0 :=
        measure_mono_null Set.inter_subset_left h0
      rw [hsub, mul_zero]
    have hE1_amp := isErgodic_map_of_isErgodicShift' η₁ hE₁ (ampField u₁)
      (continuous_ampField u₁).measurable shiftAmp (fun z => (continuous_shiftAmp z).measurable)
      (ampField_shiftSite u₁)
    have hE2_amp := isErgodic_map_of_isErgodicShift' η₂ hE₂ (ampField u₂)
      (continuous_ampField u₂).measurable shiftAmp (fun z => (continuous_shiftAmp z).measurable)
      (ampField_shiftSite u₂)
    have hπ'_fst : π'.map Prod.fst = η₁.map (ampField u₁) :=
      stationary_eq_of_ac_ergodic shiftAmp (fun z => (continuous_shiftAmp z).measurable)
        hshift_zero hshift_add (η₁.map (ampField u₁)) (π'.map Prod.fst)
        hE1_amp.1 hE1_amp.2 hπ'_fst_stat hπ'_fst_ac
    have hπ'_snd : π'.map Prod.snd = η₂.map (ampField u₂) :=
      stationary_eq_of_ac_ergodic shiftAmp (fun z => (continuous_shiftAmp z).measurable)
        hshift_zero hshift_add (η₂.map (ampField u₂)) (π'.map Prod.snd)
        hE2_amp.1 hE2_amp.2 hπ'_snd_stat hπ'_snd_ac
    have hπ'_le : ∀ᵐ p ∂π', ∀ x : Site d, p.1 x ≤ p.2 x := by
      rw [ae_iff]
      change π' E_leᶜ = 0
      simp [π', Measure.smul_apply, Measure.restrict_apply hE_meas.compl]
    exact ⟨π', hπ'_prob, hπ'_stat, hπ'_fst, hπ'_snd, hπ'_le⟩
  · push_neg at hpos
    have hge : ∀ᵐ p ∂π, ∀ x : Site d, p.2 x ≤ p.1 x := by
      have hnotle : ∀ᵐ p ∂π, p ∉ E_le := ae_iff.mpr (by simpa using hpos)
      filter_upwards [hord, hnotle] with p hp hnp
      exact hp.resolve_left hnp
    have hf_cont : Continuous (fun r : Site d → ℝ => (r 0) ^ 2) := (continuous_apply 0).pow 2
    have hint1 : ∫ p, (p.1 0) ^ 2 ∂π = ∫ ω, (spinDot u₁ (ω 0)) ^ 2 ∂η₁ := by
      calc ∫ p, (p.1 0) ^ 2 ∂π
          = ∫ r, (r 0) ^ 2 ∂(π.map Prod.fst) :=
            (integral_map measurable_fst.aemeasurable hf_cont.aestronglyMeasurable).symm
        _ = ∫ r, (r 0) ^ 2 ∂(η₁.map (ampField u₁)) := by rw [hπ_fst]
        _ = ∫ ω, (ampField u₁ ω 0) ^ 2 ∂η₁ :=
            integral_map (continuous_ampField u₁).measurable.aemeasurable hf_cont.aestronglyMeasurable
        _ = ∫ ω, (spinDot u₁ (ω 0)) ^ 2 ∂η₁ := by congr 1; ext ω; simp [ampField, sq_abs]
    have hint2 : ∫ p, (p.2 0) ^ 2 ∂π = ∫ ω, (spinDot u₂ (ω 0)) ^ 2 ∂η₂ := by
      calc ∫ p, (p.2 0) ^ 2 ∂π
          = ∫ r, (r 0) ^ 2 ∂(π.map Prod.snd) :=
            (integral_map measurable_snd.aemeasurable hf_cont.aestronglyMeasurable).symm
        _ = ∫ r, (r 0) ^ 2 ∂(η₂.map (ampField u₂)) := by rw [hπ_snd]
        _ = ∫ ω, (ampField u₂ ω 0) ^ 2 ∂η₂ :=
            integral_map (continuous_ampField u₂).measurable.aemeasurable hf_cont.aestronglyMeasurable
        _ = ∫ ω, (spinDot u₂ (ω 0)) ^ 2 ∂η₂ := by congr 1; ext ω; simp [ampField, sq_abs]
    have hint_p1 : Integrable (fun p : (Site d → ℝ) × (Site d → ℝ) => (p.1 0) ^ 2) π := by
      refine Integrable.of_bound (hf_cont.comp continuous_fst).aestronglyMeasurable 1 ?_
      filter_upwards [hIcc1] with p ⟨h0, h1⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith
    have hint_p2 : Integrable (fun p : (Site d → ℝ) × (Site d → ℝ) => (p.2 0) ^ 2) π := by
      refine Integrable.of_bound (hf_cont.comp continuous_snd).aestronglyMeasurable 1 ?_
      filter_upwards [hIcc2] with p ⟨h0, h1⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith
    have hdiff_nonneg : 0 ≤ᵐ[π] fun p : (Site d → ℝ) × (Site d → ℝ) => (p.1 0) ^ 2 - (p.2 0) ^ 2 := by
      filter_upwards [hge, hIcc1, hIcc2] with p hple ⟨h10, _⟩ ⟨h20, _⟩
      change 0 ≤ (p.1 0) ^ 2 - (p.2 0) ^ 2
      have := hple 0
      nlinarith
    have hdiff_int0 : ∫ p, ((p.1 0) ^ 2 - (p.2 0) ^ 2) ∂π = 0 := by
      have hle0 : ∫ p, ((p.1 0) ^ 2 - (p.2 0) ^ 2) ∂π ≤ 0 := by
        rw [integral_sub hint_p1 hint_p2, hint1, hint2]
        linarith
      exact le_antisymm hle0 (integral_nonneg_of_ae hdiff_nonneg)
    have hsq_eq : ∀ᵐ p ∂π, (p.1 0) ^ 2 - (p.2 0) ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hdiff_nonneg (hint_p1.sub hint_p2)).mp hdiff_int0
    have heq0 : ∀ᵐ p ∂π, p.1 0 = p.2 0 := by
      filter_upwards [hsq_eq, hIcc1, hIcc2] with p hsq ⟨h10, _⟩ ⟨h20, _⟩
      nlinarith
    have heq_all : ∀ᵐ p ∂π, ∀ x : Site d, p.1 x ≤ p.2 x := by
      refine ae_all_iff.mpr fun x => ?_
      set A0 : Set ((Site d → ℝ) × (Site d → ℝ)) := {p | p.1 0 = p.2 0}
      have hA0 : MeasurableSet A0 :=
        measurableSet_eq_fun ((measurable_pi_apply 0).comp measurable_fst)
          ((measurable_pi_apply 0).comp measurable_snd)
      have hA0c : π A0ᶜ = 0 := ae_iff.mp heq0
      have hpre : π (shiftPair x ⁻¹' A0ᶜ) = 0 := by
        rw [← Measure.map_apply (hsp_meas x) hA0.compl, hπ_stat x, hA0c]
      have hae_x : ∀ᵐ p ∂π, shiftPair x p ∈ A0 := ae_iff.mpr hpre
      filter_upwards [hae_x] with p hp
      have : p.1 x = p.2 x := by simpa [A0, shiftPair, shiftAmp] using hp
      exact le_of_eq this
    exact ⟨π, hπ_prob, hπ_stat, hπ_fst, hπ_snd, heq_all⟩

/-- Corollary of Proposition 3.1: equal one-site second moments imply equal full amplitude laws. -/
theorem prop_3_1_amplitude_eq_of_second_moment_eq
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (β : ℝ) (hβ : 0 < β)
    (η₁ η₂ : Measure (Config d n))
    (hG₁ : IsZeroFieldGibbsState β η₁) (hE₁ : IsErgodicShift η₁)
    (hG₂ : IsZeroFieldGibbsState β η₂) (hE₂ : IsErgodicShift η₂)
    (u₁ u₂ : Spin n)
    (hm2 : ∫ ω, (spinDot u₁ (ω 0)) ^ 2 ∂η₁ = ∫ ω, (spinDot u₂ (ω 0)) ^ 2 ∂η₂) :
    η₁.map (ampField u₁) = η₂.map (ampField u₂) := by
  rcases prop_3_1_amplitude_order d n hd hn β hβ η₁ η₂ hG₁ hE₁ hG₂ hE₂ u₁ u₂ hm2.le with
    ⟨π, hπ_prob, hπ_stat, hπ_fst, hπ_snd, hπ_le⟩
  haveI : IsProbabilityMeasure π := hπ_prob
  have hf_cont : Continuous (fun r : Site d → ℝ => (r 0) ^ 2) := (continuous_apply 0).pow 2
  have hIcc1 : ∀ᵐ p ∂π, 0 ≤ p.1 0 ∧ p.1 0 ≤ 1 := by
    set B0 : Set (Site d → ℝ) := {r | 0 ≤ r 0 ∧ r 0 ≤ 1}
    have hB0 : MeasurableSet B0 :=
      (measurableSet_le measurable_const (measurable_pi_apply 0)).inter
        (measurableSet_le (measurable_pi_apply 0) measurable_const)
    have h0 : (η₁.map (ampField u₁)) B0ᶜ = 0 := by
      rw [Measure.map_apply (continuous_ampField u₁).measurable hB0.compl]
      have hempty : ampField u₁ ⁻¹' B0ᶜ = ∅ := by ext ω; simp [B0, ampField_mem_Icc]
      rw [hempty, measure_empty]
    rw [ae_iff]
    change π (Prod.fst ⁻¹' B0ᶜ) = 0
    rw [← Measure.map_apply measurable_fst hB0.compl, hπ_fst, h0]
  have hIcc2 : ∀ᵐ p ∂π, 0 ≤ p.2 0 ∧ p.2 0 ≤ 1 := by
    set B0 : Set (Site d → ℝ) := {r | 0 ≤ r 0 ∧ r 0 ≤ 1}
    have hB0 : MeasurableSet B0 :=
      (measurableSet_le measurable_const (measurable_pi_apply 0)).inter
        (measurableSet_le (measurable_pi_apply 0) measurable_const)
    have h0 : (η₂.map (ampField u₂)) B0ᶜ = 0 := by
      rw [Measure.map_apply (continuous_ampField u₂).measurable hB0.compl]
      have hempty : ampField u₂ ⁻¹' B0ᶜ = ∅ := by ext ω; simp [B0, ampField_mem_Icc]
      rw [hempty, measure_empty]
    rw [ae_iff]
    change π (Prod.snd ⁻¹' B0ᶜ) = 0
    rw [← Measure.map_apply measurable_snd hB0.compl, hπ_snd, h0]
  have hint1 : ∫ p, (p.1 0) ^ 2 ∂π = ∫ ω, (spinDot u₁ (ω 0)) ^ 2 ∂η₁ := by
    calc ∫ p, (p.1 0) ^ 2 ∂π
        = ∫ r, (r 0) ^ 2 ∂(π.map Prod.fst) :=
          (integral_map measurable_fst.aemeasurable hf_cont.aestronglyMeasurable).symm
      _ = ∫ r, (r 0) ^ 2 ∂(η₁.map (ampField u₁)) := by rw [hπ_fst]
      _ = ∫ ω, (ampField u₁ ω 0) ^ 2 ∂η₁ :=
          integral_map (continuous_ampField u₁).measurable.aemeasurable hf_cont.aestronglyMeasurable
      _ = ∫ ω, (spinDot u₁ (ω 0)) ^ 2 ∂η₁ := by congr 1; ext ω; simp [ampField, sq_abs]
  have hint2 : ∫ p, (p.2 0) ^ 2 ∂π = ∫ ω, (spinDot u₂ (ω 0)) ^ 2 ∂η₂ := by
    calc ∫ p, (p.2 0) ^ 2 ∂π
        = ∫ r, (r 0) ^ 2 ∂(π.map Prod.snd) :=
          (integral_map measurable_snd.aemeasurable hf_cont.aestronglyMeasurable).symm
      _ = ∫ r, (r 0) ^ 2 ∂(η₂.map (ampField u₂)) := by rw [hπ_snd]
      _ = ∫ ω, (ampField u₂ ω 0) ^ 2 ∂η₂ :=
          integral_map (continuous_ampField u₂).measurable.aemeasurable hf_cont.aestronglyMeasurable
      _ = ∫ ω, (spinDot u₂ (ω 0)) ^ 2 ∂η₂ := by congr 1; ext ω; simp [ampField, sq_abs]
  have hint_p1 : Integrable (fun p : (Site d → ℝ) × (Site d → ℝ) => (p.1 0) ^ 2) π := by
    refine Integrable.of_bound (hf_cont.comp continuous_fst).aestronglyMeasurable 1 ?_
    filter_upwards [hIcc1] with p ⟨h0, h1⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith
  have hint_p2 : Integrable (fun p : (Site d → ℝ) × (Site d → ℝ) => (p.2 0) ^ 2) π := by
    refine Integrable.of_bound (hf_cont.comp continuous_snd).aestronglyMeasurable 1 ?_
    filter_upwards [hIcc2] with p ⟨h0, h1⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith
  have hdiff_nonneg : 0 ≤ᵐ[π] fun p : (Site d → ℝ) × (Site d → ℝ) => (p.2 0) ^ 2 - (p.1 0) ^ 2 := by
    filter_upwards [hπ_le, hIcc1, hIcc2] with p hple ⟨h10, _⟩ ⟨h20, _⟩
    change 0 ≤ (p.2 0) ^ 2 - (p.1 0) ^ 2
    have := hple 0
    nlinarith
  have hdiff_int0 : ∫ p, ((p.2 0) ^ 2 - (p.1 0) ^ 2) ∂π = 0 := by
    rw [integral_sub hint_p2 hint_p1, hint1, hint2, hm2, sub_self]
  have hsq_eq : ∀ᵐ p ∂π, (p.2 0) ^ 2 - (p.1 0) ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hdiff_nonneg (hint_p2.sub hint_p1)).mp hdiff_int0
  have heq0 : ∀ᵐ p ∂π, p.1 0 = p.2 0 := by
    filter_upwards [hsq_eq, hIcc1, hIcc2] with p hsq ⟨h10, _⟩ ⟨h20, _⟩
    nlinarith
  have heq_all : ∀ᵐ p ∂π, p.1 = p.2 := by
    have hcoord : ∀ x : Site d, ∀ᵐ p ∂π, p.1 x = p.2 x := by
      intro x
      set A0 : Set ((Site d → ℝ) × (Site d → ℝ)) := {p | p.1 0 = p.2 0}
      have hA0 : MeasurableSet A0 :=
        measurableSet_eq_fun ((measurable_pi_apply 0).comp measurable_fst)
          ((measurable_pi_apply 0).comp measurable_snd)
      have hsp_meas : Measurable (fun p : (Site d → ℝ) × (Site d → ℝ) =>
          (shiftAmp x p.1, shiftAmp x p.2)) :=
        ((continuous_shiftAmp x).measurable.comp measurable_fst).prodMk
          ((continuous_shiftAmp x).measurable.comp measurable_snd)
      have hA0c : π A0ᶜ = 0 := ae_iff.mp heq0
      have hpre : π ((fun p => (shiftAmp x p.1, shiftAmp x p.2)) ⁻¹' A0ᶜ) = 0 := by
        rw [← Measure.map_apply hsp_meas hA0.compl, hπ_stat x, hA0c]
      have hae_x : ∀ᵐ p ∂π, (shiftAmp x p.1, shiftAmp x p.2) ∈ A0 := ae_iff.mpr hpre
      filter_upwards [hae_x] with p hp
      simpa [A0, shiftAmp] using hp
    filter_upwards [ae_all_iff.mpr hcoord] with p hp
    exact funext hp
  rw [← hπ_fst, ← hπ_snd]
  exact Measure.map_congr heq_all

/-! ### Section 5 (`S28`): Joint absolute coordinate equality for `n = 2` and `n = 3` -/

private def reconstruct2 {d : ℕ} (r : Site d → ℝ) : Site d → Fin 2 → ℝ :=
  fun x a => if a = 0 then r x else Real.sqrt (1 - (r x) ^ 2)

private lemma continuous_reconstruct2 {d : ℕ} : Continuous (reconstruct2 (d := d)) := by
  refine continuous_pi fun x => continuous_pi fun a => ?_
  by_cases ha : a = 0
  · simp only [reconstruct2, ha, ↓reduceIte]
    exact continuous_apply x
  · simp only [reconstruct2, ha, ↓reduceIte]
    exact Real.continuous_sqrt.comp (continuous_const.sub ((continuous_apply x).pow 2))

private lemma reconstruct2_ampField {d : ℕ} (ω : Config d 2) :
    reconstruct2 (ampField (stdBasisSpin (0 : Fin 2)) ω) = absCoordField ω := by
  ext x a
  have hnorm : ‖((ω x : Spin 2) : Vec 2)‖ = 1 := mem_sphere_zero_iff_norm.mp (ω x).2
  have hsq : (((ω x : Spin 2) : Vec 2) 0) ^ 2 + (((ω x : Spin 2) : Vec 2) 1) ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq ((ω x : Spin 2) : Vec 2)
    rw [hnorm, one_pow, Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  fin_cases a
  · simp [reconstruct2, ampField, absCoordField, spinDot_stdBasisSpin]
  · dsimp only [reconstruct2, ampField, absCoordField]
    rw [if_neg (by decide), spinDot_stdBasisSpin, sq_abs]
    have hsub : 1 - (((ω x : Spin 2) : Vec 2) 0) ^ 2 = (((ω x : Spin 2) : Vec 2) 1) ^ 2 := by
      linarith
    rw [hsub, Real.sqrt_sq_eq_abs]
    rfl

private def rtField {d : ℕ} (ω : Config d 3) : (Site d → ℝ) × (Site d → ℝ) :=
  (fun x => |((ω x : Spin 3) : Vec 3) 0|,
   fun x => |((ω x : Spin 3) : Vec 3) 1| / Real.sqrt (1 - (((ω x : Spin 3) : Vec 3) 0) ^ 2))

private def reconstruct3 {d : ℕ} (rt : (Site d → ℝ) × (Site d → ℝ)) : Site d → Fin 3 → ℝ :=
  fun x a =>
    if a = 0 then rt.1 x
    else if a = 1 then Real.sqrt (1 - (rt.1 x) ^ 2) * rt.2 x
    else Real.sqrt (1 - (rt.1 x) ^ 2) * Real.sqrt (1 - (rt.2 x) ^ 2)

private lemma measurable_rtField {d : ℕ} : Measurable (rtField (d := d)) := by
  have hm0 : ∀ x : Site d, Measurable (fun ω : Config d 3 => ((ω x : Spin 3) : Vec 3) 0) := by
    intro x
    have h : (fun ω : Config d 3 => ((ω x : Spin 3) : Vec 3) 0) =
        fun ω => spinDot (stdBasisSpin (0 : Fin 3)) (ω x) := by
      ext ω; exact (spinDot_stdBasisSpin 0 (ω x)).symm
    rw [h]
    exact (continuous_spinDot.comp (continuous_const.prodMk (continuous_apply x))).measurable
  have hm1 : ∀ x : Site d, Measurable (fun ω : Config d 3 => ((ω x : Spin 3) : Vec 3) 1) := by
    intro x
    have h : (fun ω : Config d 3 => ((ω x : Spin 3) : Vec 3) 1) =
        fun ω => spinDot (stdBasisSpin (1 : Fin 3)) (ω x) := by
      ext ω; exact (spinDot_stdBasisSpin 1 (ω x)).symm
    rw [h]
    exact (continuous_spinDot.comp (continuous_const.prodMk (continuous_apply x))).measurable
  refine Measurable.prodMk
    (measurable_pi_iff.mpr fun x => continuous_abs.measurable.comp (hm0 x))
    (measurable_pi_iff.mpr fun x => ?_)
  exact (continuous_abs.measurable.comp (hm1 x)).div
    (Real.continuous_sqrt.measurable.comp
      (measurable_const.sub ((continuous_pow 2).measurable.comp (hm0 x))))

private lemma continuous_reconstruct3 {d : ℕ} : Continuous (reconstruct3 (d := d)) := by
  refine continuous_pi fun x => continuous_pi fun a => ?_
  have h1 : Continuous (fun rt : (Site d → ℝ) × (Site d → ℝ) => rt.1 x) :=
    (continuous_apply x).comp continuous_fst
  have h2 : Continuous (fun rt : (Site d → ℝ) × (Site d → ℝ) => rt.2 x) :=
    (continuous_apply x).comp continuous_snd
  by_cases ha0 : a = 0
  · simp only [reconstruct3, ha0, ↓reduceIte]; exact h1
  · by_cases ha1 : a = 1
    · simp only [reconstruct3, ha0, ha1, ↓reduceIte]
      exact (Real.continuous_sqrt.comp (continuous_const.sub (h1.pow 2))).mul h2
    · simp only [reconstruct3, ha0, ha1, ↓reduceIte]
      exact (Real.continuous_sqrt.comp (continuous_const.sub (h1.pow 2))).mul
        (Real.continuous_sqrt.comp (continuous_const.sub (h2.pow 2)))

private lemma rtField_shiftSite {d : ℕ} (z : Site d) (ω : Config d 3) :
    rtField (shiftSite z ω) = (shiftAmp z (rtField ω).1, shiftAmp z (rtField ω).2) := rfl

private lemma rtField_mem_Icc {d : ℕ} (ω : Config d 3) (x : Site d) :
    (0 ≤ (rtField ω).1 x ∧ (rtField ω).1 x ≤ 1) ∧
    (0 ≤ (rtField ω).2 x ∧ (rtField ω).2 x ≤ 1) := by
  have hsq := spin3_norm_sq (ω x)
  set s0 := ((ω x : Spin 3) : Vec 3) 0
  set s1 := ((ω x : Spin 3) : Vec 3) 1
  set s2 := ((ω x : Spin 3) : Vec 3) 2
  have hs0_le : |s0| ≤ 1 := by
    have : s0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg s1, sq_nonneg s2]
    nlinarith [sq_abs s0, abs_nonneg s0]
  have hq_nonneg : 0 ≤ 1 - s0 ^ 2 := by nlinarith [sq_nonneg s1, sq_nonneg s2]
  refine ⟨⟨abs_nonneg _, hs0_le⟩, ⟨div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _), ?_⟩⟩
  by_cases hq0 : Real.sqrt (1 - s0 ^ 2) = 0
  · simp [rtField, s0, s1, hq0]
  · have hqpos : 0 < Real.sqrt (1 - s0 ^ 2) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hq0)
    change |s1| / Real.sqrt (1 - s0 ^ 2) ≤ 1
    rw [div_le_one hqpos]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    nlinarith [sq_nonneg s2]

private lemma rtField_sq_eq {d : ℕ} (ω : Config d 3) (x : Site d) :
    (1 - ((rtField ω).1 x) ^ 2) * ((rtField ω).2 x) ^ 2 = (((ω x : Spin 3) : Vec 3) 1) ^ 2 := by
  have hsq := spin3_norm_sq (ω x)
  set s0 := ((ω x : Spin 3) : Vec 3) 0
  set s1 := ((ω x : Spin 3) : Vec 3) 1
  set s2 := ((ω x : Spin 3) : Vec 3) 2
  change (1 - |s0| ^ 2) * (|s1| / Real.sqrt (1 - s0 ^ 2)) ^ 2 = s1 ^ 2
  rw [sq_abs]
  by_cases h0 : 1 - s0 ^ 2 = 0
  · have hs1 : s1 ^ 2 = 0 := by nlinarith [sq_nonneg s1, sq_nonneg s2]
    rw [h0, zero_mul, hs1]
  · have hpos : 0 < 1 - s0 ^ 2 := lt_of_le_of_ne (by nlinarith [sq_nonneg s1, sq_nonneg s2]) (Ne.symm h0)
    rw [div_pow, sq_abs, Real.sq_sqrt hpos.le]
    field_simp

private lemma reconstruct3_rtField {d : ℕ} (ω : Config d 3) :
    reconstruct3 (rtField ω) = absCoordField ω := by
  ext x a
  have hsq := spin3_norm_sq (ω x)
  set s0 := ((ω x : Spin 3) : Vec 3) 0
  set s1 := ((ω x : Spin 3) : Vec 3) 1
  set s2 := ((ω x : Spin 3) : Vec 3) 2
  have hq_nonneg : 0 ≤ 1 - s0 ^ 2 := by nlinarith [sq_nonneg s1, sq_nonneg s2]
  fin_cases a
  · simp [reconstruct3, rtField, absCoordField]
  · dsimp only [reconstruct3, rtField, absCoordField]
    rw [if_neg (by decide), if_pos (by decide), sq_abs]
    change Real.sqrt (1 - s0 ^ 2) * (|s1| / Real.sqrt (1 - s0 ^ 2)) = |s1|
    by_cases h0 : 1 - s0 ^ 2 = 0
    · have hs1 : s1 = 0 := by nlinarith [sq_nonneg s1, sq_nonneg s2]
      simp [h0, hs1]
    · have hpos : 0 < 1 - s0 ^ 2 := lt_of_le_of_ne hq_nonneg (Ne.symm h0)
      exact mul_div_cancel₀ |s1| (ne_of_gt (Real.sqrt_pos.mpr hpos))
  · dsimp only [reconstruct3, rtField, absCoordField]
    rw [if_neg (by decide), if_neg (by decide), sq_abs]
    change Real.sqrt (1 - s0 ^ 2) * Real.sqrt (1 - (|s1| / Real.sqrt (1 - s0 ^ 2)) ^ 2) = |s2|
    by_cases h0 : 1 - s0 ^ 2 = 0
    · have hs2 : s2 = 0 := by nlinarith [sq_nonneg s1, sq_nonneg s2]
      simp [h0, hs2]
    · have hpos : 0 < 1 - s0 ^ 2 := lt_of_le_of_ne hq_nonneg (Ne.symm h0)
      rw [← Real.sqrt_mul hpos.le, div_pow, sq_abs, Real.sq_sqrt hpos.le]
      have hinner : (1 - s0 ^ 2) * (1 - s1 ^ 2 / (1 - s0 ^ 2)) = s2 ^ 2 := by
        have hne : 1 - s0 ^ 2 ≠ 0 := ne_of_gt hpos
        field_simp
        linarith
      rw [hinner, Real.sqrt_sq_eq_abs]

private lemma radialCoupling_bounds {d : ℕ} {β : ℝ} (hβ : 0 ≤ β) (Λ : Finset (Site d))
    (r : Λ → ℝ) (e : Sym2 (Site d)) :
    0 ≤ radialCoupling β Λ r e ∧ radialCoupling β Λ r e ≤ β := by
  unfold radialCoupling
  induction e using Sym2.ind with
  | _ x y =>
    simp only [edgeValProd, Sym2.lift_mk]
    have hbd : ∀ v : Site d,
        0 ≤ (if hv : v ∈ Λ then Real.sqrt (1 - (idClamp (r ⟨v, hv⟩)) ^ 2) else 0) ∧
        (if hv : v ∈ Λ then Real.sqrt (1 - (idClamp (r ⟨v, hv⟩)) ^ 2) else 0) ≤ 1 := by
      intro v
      by_cases hv : v ∈ Λ
      · simp only [hv, ↓reduceDIte]
        have h01 := idClamp_mem_Icc (r ⟨v, hv⟩)
        refine ⟨Real.sqrt_nonneg _, ?_⟩
        rw [Real.sqrt_le_one]; nlinarith
      · simp only [hv, ↓reduceDIte]; exact ⟨le_rfl, zero_le_one⟩
    have hx := hbd x
    have hy := hbd y
    exact ⟨mul_nonneg hβ (mul_nonneg hx.1 hy.1),
      by nlinarith [mul_le_mul hx.2 hy.2 hy.1 zero_le_one]⟩

private lemma radialCoupling_ge_of_one_sub_ge {d : ℕ} {β a : ℝ} (hβ : 0 ≤ β) (ha : 0 ≤ a)
    (Λ : Finset (Site d)) (r : Λ → ℝ) {x y : Site d} (hx : x ∈ Λ) (hy : y ∈ Λ)
    (hrx : a ≤ 1 - idClamp (r ⟨x, hx⟩)) (hry : a ≤ 1 - idClamp (r ⟨y, hy⟩)) :
    β * a ≤ radialCoupling β Λ r s(x, y) := by
  unfold radialCoupling
  simp only [edgeValProd, Sym2.lift_mk, hx, hy, ↓reduceDIte]
  have h1x := idClamp_mem_Icc (r ⟨x, hx⟩)
  have h1y := idClamp_mem_Icc (r ⟨y, hy⟩)
  have hsqx : a ≤ 1 - (idClamp (r ⟨x, hx⟩)) ^ 2 := by nlinarith
  have hsqy : a ≤ 1 - (idClamp (r ⟨y, hy⟩)) ^ 2 := by nlinarith
  have hsq_prod : a ≤ Real.sqrt (1 - (idClamp (r ⟨x, hx⟩)) ^ 2) *
      Real.sqrt (1 - (idClamp (r ⟨y, hy⟩)) ^ 2) := by
    calc a = Real.sqrt a * Real.sqrt a := (Real.mul_self_sqrt ha).symm
      _ ≤ Real.sqrt (1 - (idClamp (r ⟨x, hx⟩)) ^ 2) * Real.sqrt (1 - (idClamp (r ⟨y, hy⟩)) ^ 2) :=
          mul_le_mul (Real.sqrt_le_sqrt hsqx) (Real.sqrt_le_sqrt hsqy) (Real.sqrt_nonneg a)
            (Real.sqrt_nonneg _)
  exact mul_le_mul_of_nonneg_left hsq_prod hβ

private lemma isingZ_zero_bounds {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) {K : ℝ} (hK : 0 ≤ K) (hJ : ∀ e ∈ E, |J e| ≤ K) :
    ((2 : ℝ) ^ Fintype.card V) * Real.exp (-(K * (E.card : ℝ))) ≤ isingZ E J 0 ∧
    isingZ E J 0 ≤ ((2 : ℝ) ^ Fintype.card V) * Real.exp (K * (E.card : ℝ)) := by
  have hE_bd : ∀ σ : V → Bool, |isingEnergy E J 0 σ| ≤ K * (E.card : ℝ) := by
    intro σ
    simp only [isingEnergy, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    calc |∑ e ∈ E, J e * edgeSpin σ e|
        ≤ ∑ e ∈ E, |J e * edgeSpin σ e| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e ∈ E, K := Finset.sum_le_sum fun e he => by
          rw [abs_mul]
          have hs : |edgeSpin σ e| = 1 := by
            induction e using Sym2.ind with
            | _ u v =>
              simp only [edgeSpin, Sym2.lift_mk, abs_mul]
              have hu : |isingSpin (σ u)| = 1 := by cases σ u <;> simp [isingSpin]
              have hv : |isingSpin (σ v)| = 1 := by cases σ v <;> simp [isingSpin]
              rw [hu, hv, mul_one]
          rw [hs, mul_one]
          exact hJ e he
      _ = K * (E.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcard : ((Finset.univ : Finset (V → Bool)).card : ℝ) = (2 : ℝ) ^ Fintype.card V := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool]; push_cast; rfl
  unfold isingZ
  constructor
  · calc ((2 : ℝ) ^ Fintype.card V) * Real.exp (-(K * (E.card : ℝ)))
        = ∑ _σ : V → Bool, Real.exp (-(K * (E.card : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ ≤ ∑ σ : V → Bool, isingWeight E J 0 σ :=
          Finset.sum_le_sum fun σ _ => Real.exp_le_exp.mpr (abs_le.mp (hE_bd σ)).1
  · calc ∑ σ : V → Bool, isingWeight E J 0 σ
        ≤ ∑ _σ : V → Bool, Real.exp (K * (E.card : ℝ)) :=
          Finset.sum_le_sum fun σ _ => Real.exp_le_exp.mpr (abs_le.mp (hE_bd σ)).2
      _ = ((2 : ℝ) ^ Fintype.card V) * Real.exp (K * (E.card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]

private lemma continuous_isingZ_zero {α V : Type*} [TopologicalSpace α] [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : α → Sym2 V → ℝ) (hJ : ∀ e ∈ E, Continuous (fun a => J a e)) :
    Continuous (fun a => isingZ E (J a) 0) := by
  unfold isingZ isingWeight isingEnergy
  refine continuous_finset_sum _ fun σ _ => Real.continuous_exp.comp ?_
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  exact continuous_finset_sum _ fun e he => (hJ e he).mul continuous_const

set_option maxHeartbeats 600000 in
private lemma gibbs_rt_ru_density {d : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (Λ : Finset (Site d)) (η : Measure (Config d 3)) (hG : IsZeroFieldGibbsState β η) :
    let m : ℕ := Λ.card
    let eΛ : Λ ≃ Fin m := Fintype.equivFinOfCardEq (Fintype.card_coe Λ)
    let M : ℝ := β * ((boundaryEdges Λ).card : ℝ)
    let H_r : (Fin m → ℝ) → (Fin m → ℝ) → ℝ := fun r u =>
      ampFreeLogZ 2 Λ (radialCoupling β Λ (fun x => r (eΛ x))) (fun x => phi2Clamp (u (eΛ x)))
    let Z_u : (Fin m → ℝ) → ℝ := fun r => ∫ u, Real.exp (H_r r u) ∂(uniformCube m)
    Continuous (Function.uncurry H_r) ∧
    (∃ B : ℝ, 0 ≤ B ∧ ∀ r u, |H_r r u| ≤ B) ∧
    ∃ (g : (Fin m → ℝ) → ℝ) (p : (Fin m → ℝ) → (Fin m → ℝ) → ℝ),
      Measurable g ∧
      (∀ r, 0 < g r) ∧
      (∫ r, g r ∂(uniformCube m) = 1) ∧
      Measurable (Function.uncurry p) ∧
      (∀ r, ∫ u, p r u ∂(uniformCube m) = 1) ∧
      (∀ r u, Real.exp (-4 * M) * (Real.exp (H_r r u) / Z_u r) ≤ p r u ∧
              p r u ≤ Real.exp (4 * M) * (Real.exp (H_r r u) / Z_u r)) ∧
      ((uniformCube m).withDensity (fun r => ENNReal.ofReal (g r))).map
          (fun r (x : Λ) => idClamp (r (eΛ x))) =
        η.map (fun ω (x : Λ) => ampField (stdBasisSpin (0 : Fin 3)) ω x.1) ∧
      (((uniformCube m).prod (uniformCube m)).withDensity
          (fun q => ENNReal.ofReal (g q.1 * p q.1 q.2))).map
          (fun q => (fun x : Λ => idClamp (q.1 (eΛ x)), fun x : Λ => phi2Clamp (q.2 (eΛ x)))) =
        η.map (fun ω => (fun x : Λ => (rtField ω).1 x.1, fun x : Λ => (rtField ω).2 x.1)) := by
  intro m eΛ M H_r Z_u
  haveI : IsProbabilityMeasure η := hG.1
  let E := internalEdgesSub Λ
  -- 1. Continuity and uniform bound of `H_r`
  have hHr_cont : Continuous (Function.uncurry H_r) := by
    have hK_cont : ∀ e ∈ E, Continuous (fun q : (Fin m → ℝ) × (Fin m → ℝ) =>
        radialCoupling β Λ (fun x => q.1 (eΛ x)) (Sym2.map Subtype.val e)) := by
      intro e _
      induction e using Sym2.ind with
      | _ x y =>
        simp only [sym2_map_mk, radialCoupling, edgeValProd, Sym2.lift_mk, x.2, y.2, ↓reduceDIte]
        have hx : Continuous (fun q : (Fin m → ℝ) × (Fin m → ℝ) =>
            Real.sqrt (1 - (idClamp (q.1 (eΛ x))) ^ 2)) :=
          Real.continuous_sqrt.comp (continuous_const.sub
            ((continuous_idClamp.comp ((continuous_apply (eΛ x)).comp continuous_fst)).pow 2))
        have hy : Continuous (fun q : (Fin m → ℝ) × (Fin m → ℝ) =>
            Real.sqrt (1 - (idClamp (q.1 (eΛ y))) ^ 2)) :=
          Real.continuous_sqrt.comp (continuous_const.sub
            ((continuous_idClamp.comp ((continuous_apply (eΛ y)).comp continuous_fst)).pow 2))
        exact continuous_const.mul (hx.mul hy)
    have hJ1_cont : ∀ e ∈ E, Continuous (fun q : (Fin m → ℝ) × (Fin m → ℝ) =>
        radialCoupling β Λ (fun x => q.1 (eΛ x)) (Sym2.map Subtype.val e) *
          edgeValProd (fun x => phi2Clamp (q.2 (eΛ x))) e) := by
      intro e he
      refine (hK_cont e he).mul ?_
      induction e using Sym2.ind with
      | _ x y =>
        simp only [edgeValProd, Sym2.lift_mk]
        exact (continuous_phi2Clamp.comp ((continuous_apply (eΛ x)).comp continuous_snd)).mul
          (continuous_phi2Clamp.comp ((continuous_apply (eΛ y)).comp continuous_snd))
    have hJ2_cont : ∀ e ∈ E, Continuous (fun q : (Fin m → ℝ) × (Fin m → ℝ) =>
        radialCoupling β Λ (fun x => q.1 (eΛ x)) (Sym2.map Subtype.val e) *
          edgeValProd (fun x => Real.sqrt (1 - (phi2Clamp (q.2 (eΛ x))) ^ 2)) e) := by
      intro e he
      refine (hK_cont e he).mul ?_
      induction e using Sym2.ind with
      | _ x y =>
        simp only [edgeValProd, Sym2.lift_mk]
        exact (Real.continuous_sqrt.comp (continuous_const.sub
            ((continuous_phi2Clamp.comp ((continuous_apply (eΛ x)).comp continuous_snd)).pow 2))).mul
          (Real.continuous_sqrt.comp (continuous_const.sub
            ((continuous_phi2Clamp.comp ((continuous_apply (eΛ y)).comp continuous_snd)).pow 2)))
    have hfun : Function.uncurry H_r = fun q : (Fin m → ℝ) × (Fin m → ℝ) =>
        Real.log (isingZ E (fun e => radialCoupling β Λ (fun x => q.1 (eΛ x)) (Sym2.map Subtype.val e) *
          edgeValProd (fun x => phi2Clamp (q.2 (eΛ x))) e) 0) +
        Real.log (isingZ E (fun e => radialCoupling β Λ (fun x => q.1 (eΛ x)) (Sym2.map Subtype.val e) *
          edgeValProd (fun x => Real.sqrt (1 - (phi2Clamp (q.2 (eΛ x))) ^ 2)) e) 0) := by
      funext ⟨r, u⟩
      simp only [Function.uncurry, H_r, ampFreeLogZ, ↓reduceIte]
      exact congrArg₂ (· + ·) (congrArg Real.log (isingZ_congr_inst _ _ _ _ E _ 0))
        (congrArg Real.log (isingZ_congr_inst _ _ _ _ E _ 0))
    rw [hfun]
    exact ((continuous_isingZ_zero E _ hJ1_cont).log fun q => (isingZ_pos _ _ _).ne').add
      ((continuous_isingZ_zero E _ hJ2_cont).log fun q => (isingZ_pos _ _ _).ne')
  set B : ℝ := 2 * ((m : ℝ) * Real.log 2 + β * (E.card : ℝ))
  have hB_nn : 0 ≤ B := by
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  have hHr_bd : ∀ r u, |H_r r u| ≤ B := by
    intro r u
    have hK_bd := radialCoupling_bounds hβ Λ (fun x => r (eΛ x))
    have hJ1_bd : ∀ e ∈ E, |radialCoupling β Λ (fun x => r (eΛ x)) (Sym2.map Subtype.val e) *
        edgeValProd (fun x => phi2Clamp (u (eΛ x))) e| ≤ β := by
      intro e _
      induction e using Sym2.ind with
      | _ x y =>
        simp only [edgeValProd, Sym2.lift_mk, abs_mul]
        have hK := hK_bd (Sym2.map Subtype.val s(x, y))
        have hx := phi2Clamp_mem_Icc (u (eΛ x))
        have hy := phi2Clamp_mem_Icc (u (eΛ y))
        rw [abs_of_nonneg hK.1, abs_of_nonneg hx.1, abs_of_nonneg hy.1]
        nlinarith [mul_le_mul hx.2 hy.2 hy.1 zero_le_one]
    have hJ2_bd : ∀ e ∈ E, |radialCoupling β Λ (fun x => r (eΛ x)) (Sym2.map Subtype.val e) *
        edgeValProd (fun x => Real.sqrt (1 - (phi2Clamp (u (eΛ x))) ^ 2)) e| ≤ β := by
      intro e _
      induction e using Sym2.ind with
      | _ x y =>
        simp only [edgeValProd, Sym2.lift_mk, abs_mul]
        have hK := hK_bd (Sym2.map Subtype.val s(x, y))
        have hx : 0 ≤ Real.sqrt (1 - (phi2Clamp (u (eΛ x))) ^ 2) ∧
            Real.sqrt (1 - (phi2Clamp (u (eΛ x))) ^ 2) ≤ 1 :=
          ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (by nlinarith [phi2Clamp_mem_Icc (u (eΛ x))])⟩
        have hy : 0 ≤ Real.sqrt (1 - (phi2Clamp (u (eΛ y))) ^ 2) ∧
            Real.sqrt (1 - (phi2Clamp (u (eΛ y))) ^ 2) ≤ 1 :=
          ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (by nlinarith [phi2Clamp_mem_Icc (u (eΛ y))])⟩
        rw [abs_of_nonneg hK.1, abs_of_nonneg hx.1, abs_of_nonneg hy.1]
        nlinarith [mul_le_mul hx.2 hy.2 hy.1 zero_le_one]
    have hlog_bd : ∀ (J : Sym2 Λ → ℝ), (∀ e ∈ E, |J e| ≤ β) →
        |Real.log (isingZ E J 0)| ≤ (m : ℝ) * Real.log 2 + β * (E.card : ℝ) := by
      intro J hJ
      have hzb := isingZ_zero_bounds E J hβ hJ
      have hcard : Fintype.card Λ = m := Fintype.card_coe Λ
      rw [hcard] at hzb
      have h1 := Real.log_le_log (mul_pos (by positivity) (Real.exp_pos _)) hzb.1
      have h2 := Real.log_le_log (isingZ_pos E J 0) hzb.2
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at h1 h2
      rw [abs_le]
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      constructor <;> linarith [mul_nonneg (Nat.cast_nonneg m) hlog2]
    have heq : H_r r u =
        Real.log (isingZ E (fun e => radialCoupling β Λ (fun x => r (eΛ x)) (Sym2.map Subtype.val e) *
          edgeValProd (fun x => phi2Clamp (u (eΛ x))) e) 0) +
        Real.log (isingZ E (fun e => radialCoupling β Λ (fun x => r (eΛ x)) (Sym2.map Subtype.val e) *
          edgeValProd (fun x => Real.sqrt (1 - (phi2Clamp (u (eΛ x))) ^ 2)) e) 0) := by
      simp only [H_r, ampFreeLogZ, ↓reduceIte]
      exact congrArg₂ (· + ·) (congrArg Real.log (isingZ_congr_inst _ _ _ _ E _ 0))
        (congrArg Real.log (isingZ_congr_inst _ _ _ _ E _ 0))
    rw [heq]
    have h1 := hlog_bd _ hJ1_bd
    have h2 := hlog_bd _ hJ2_bd
    have htri := abs_add_le
      (Real.log (isingZ E (fun e => radialCoupling β Λ (fun x => r (eΛ x)) (Sym2.map Subtype.val e) *
        edgeValProd (fun x => phi2Clamp (u (eΛ x))) e) 0))
      (Real.log (isingZ E (fun e => radialCoupling β Λ (fun x => r (eΛ x)) (Sym2.map Subtype.val e) *
        edgeValProd (fun x => Real.sqrt (1 - (phi2Clamp (u (eΛ x))) ^ 2)) e) 0))
    linarith
  -- 2. Construct joint density `f (r, u)`, marginal `g r`, conditional `p r u`
  let Aux := (Λ → Bool) × ((Λ → Bool) × (Λ → Bool))
  let aux : Measure Aux := (uniformBoolPi Λ).prod ((uniformBoolPi Λ).prod (uniformBoolPi Λ))
  let Φ : ((Fin m → ℝ) × (Fin m → ℝ)) × Aux → (Λ → Spin 3) := fun q x =>
    sphereSpinFromSpin2 (q.1.1 (eΛ x)) (q.2.1 x)
      (circleSpinFromQuad (q.1.2 (eΛ x)) (q.2.2.1 x) (q.2.2.2 x))
  have hΦ_m : Measurable Φ := by
    refine measurable_pi_iff.mpr fun x => ?_
    have hm1 : Measurable (fun q : ((Fin m → ℝ) × (Fin m → ℝ)) × Aux =>
        ((q.1.2 (eΛ x), q.2.2.1 x), q.2.2.2 x)) :=
      (((measurable_pi_apply (eΛ x)).comp (measurable_snd.comp measurable_fst)).prodMk
        ((measurable_pi_apply x).comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))).prodMk
        ((measurable_pi_apply x).comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    have hm_c : Measurable (fun q : ((Fin m → ℝ) × (Fin m → ℝ)) × Aux =>
        circleSpinFromQuad (q.1.2 (eΛ x)) (q.2.2.1 x) (q.2.2.2 x)) := by
      change Measurable ((fun t : (ℝ × Bool) × Bool => circleSpinFromQuad t.1.1 t.1.2 t.2) ∘
        (fun q : ((Fin m → ℝ) × (Fin m → ℝ)) × Aux => ((q.1.2 (eΛ x), q.2.2.1 x), q.2.2.2 x)))
      exact continuous_circleSpinFromQuad.measurable.comp hm1
    have hm2 : Measurable (fun q : ((Fin m → ℝ) × (Fin m → ℝ)) × Aux =>
        ((q.1.1 (eΛ x), q.2.1 x), circleSpinFromQuad (q.1.2 (eΛ x)) (q.2.2.1 x) (q.2.2.2 x))) :=
      (((measurable_pi_apply (eΛ x)).comp (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_pi_apply x).comp (measurable_fst.comp measurable_snd))).prodMk hm_c
    change Measurable ((fun t : (ℝ × Bool) × Spin 2 => sphereSpinFromSpin2 t.1.1 t.1.2 t.2) ∘
      (fun q : ((Fin m → ℝ) × (Fin m → ℝ)) × Aux =>
        ((q.1.1 (eΛ x), q.2.1 x), circleSpinFromQuad (q.1.2 (eΛ x)) (q.2.2.1 x) (q.2.2.2 x))))
    exact continuous_sphereSpinFromSpin2.measurable.comp hm2
  have href : refMeasure Λ 3 = (((uniformCube m).prod (uniformCube m)).prod aux).map Φ :=
    refMeasure_three_eq_map_quad Λ
  rcases gibbs_restrictΛ_eq_withDensity hβ Λ η hG with ⟨h, hh_meas, hh_bd, hη_eq⟩
  set Zf : ℝ := freePartitionΛ 3 β Λ
  have hZf_pos : 0 < Zf := freePartitionΛ_pos β Λ
  set C_Λ : ℝ := ((2 : ℝ) ^ m)⁻¹ * (((2 : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹)
  have hC_pos : 0 < C_Λ := by positivity
  set Z_r : (Fin m → ℝ) → ℝ := fun r =>
    isingZ E (fun e => β * edgeValProd (fun x => idClamp (r (eΛ x))) e) 0
  have hZr_pos : ∀ r, 0 < Z_r r := fun r => isingZ_pos _ _ _
  have hZu_pos : ∀ r, 0 < Z_u r := by
    intro r
    have hint : Integrable (fun u => Real.exp (H_r r u)) (uniformCube m) := by
      refine Integrable.of_bound
        (Real.continuous_exp.comp (hHr_cont.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
        (Real.exp B) (Filter.Eventually.of_forall fun u => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (abs_le.mp (hHr_bd r u)).2
    have hle : Real.exp (-B) ≤ Z_u r := by
      calc Real.exp (-B) = ∫ _u, Real.exp (-B) ∂(uniformCube m) := by simp
        _ ≤ Z_u r := integral_mono (integrable_const _) hint fun u =>
            Real.exp_le_exp.mpr (abs_le.mp (hHr_bd r u)).1
    exact lt_of_lt_of_le (Real.exp_pos _) hle
  obtain ⟨w, hw_def⟩ : ∃ w : (Λ → Spin 3) → ℝ,
      w = fun σ => h σ * (Real.exp (freeEdgeEnergy β Λ σ) / Zf) := ⟨_, rfl⟩
  have hw_meas : Measurable (fun σ : Λ → Spin 3 => ENNReal.ofReal (w σ)) := by
    rw [hw_def]
    exact ENNReal.continuous_ofReal.measurable.comp
      (hh_meas.mul ((Real.continuous_exp.comp (continuous_freeEdgeEnergy β Λ)).measurable.div measurable_const))
  obtain ⟨f_enn, hf_enn_def⟩ : ∃ f_enn : (Fin m → ℝ) × (Fin m → ℝ) → ℝ≥0∞,
      f_enn = fun q => ∫⁻ b : Aux, ENNReal.ofReal (w (Φ (q, b))) ∂aux := ⟨_, rfl⟩
  have hf_enn_m : Measurable f_enn := by
    rw [hf_enn_def]; exact (hw_meas.comp hΦ_m).lintegral_prod_right'
  obtain ⟨f, hf_def⟩ : ∃ f : (Fin m → ℝ) × (Fin m → ℝ) → ℝ,
      f = fun q => (f_enn q).toReal := ⟨_, rfl⟩
  have hf_m : Measurable f := by rw [hf_def]; exact ENNReal.measurable_toReal.comp hf_enn_m
  have hW_free : ∀ q : (Fin m → ℝ) × (Fin m → ℝ),
      ∫⁻ b : Aux, ENNReal.ofReal (Real.exp (freeEdgeEnergy β Λ (Φ (q, b))) / Zf) ∂aux =
        ENNReal.ofReal ((C_Λ / Zf) * Z_r q.1 * Real.exp (H_r q.1 q.2)) := by
    intro ⟨r, u⟩
    have hint : Integrable (fun b : Aux => Real.exp (freeEdgeEnergy β Λ (Φ ((r, u), b)))) aux :=
      continuous_of_discreteTopology.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hfac := integral_exp_freeEdgeEnergy_three_quad β Λ (fun x => r (eΛ x)) (fun x => u (eΛ x))
    have h1 : ∫ b : Aux, Real.exp (freeEdgeEnergy β Λ (Φ ((r, u), b))) / Zf ∂aux =
        (C_Λ / Zf) * Z_r r * Real.exp (H_r r u) := by
      rw [integral_div, hfac]
      change (C_Λ * Z_r r * Real.exp (H_r r u)) / Zf = (C_Λ / Zf) * Z_r r * Real.exp (H_r r u)
      ring
    rw [← h1, ofReal_integral_eq_lintegral_ofReal (hint.div_const Zf)
      (Filter.Eventually.of_forall fun _ => div_nonneg (Real.exp_pos _).le hZf_pos.le)]
  have hf_enn_bd : ∀ q : (Fin m → ℝ) × (Fin m → ℝ),
      ENNReal.ofReal (Real.exp (-2 * M) * ((C_Λ / Zf) * Z_r q.1 * Real.exp (H_r q.1 q.2))) ≤ f_enn q ∧
      f_enn q ≤ ENNReal.ofReal (Real.exp (2 * M) * ((C_Λ / Zf) * Z_r q.1 * Real.exp (H_r q.1 q.2))) := by
    intro q
    have hm_div : Measurable (fun b : Aux =>
        ENNReal.ofReal (Real.exp (freeEdgeEnergy β Λ (Φ (q, b))) / Zf)) :=
      ENNReal.continuous_ofReal.measurable.comp
        ((((Real.continuous_exp.comp (continuous_freeEdgeEnergy β Λ)).measurable.comp hΦ_m).comp
          (measurable_const.prodMk measurable_id)).div measurable_const)
    constructor
    · calc ENNReal.ofReal (Real.exp (-2 * M) * ((C_Λ / Zf) * Z_r q.1 * Real.exp (H_r q.1 q.2)))
          = ENNReal.ofReal (Real.exp (-2 * M)) *
              ENNReal.ofReal ((C_Λ / Zf) * Z_r q.1 * Real.exp (H_r q.1 q.2)) :=
            ENNReal.ofReal_mul (Real.exp_pos _).le
        _ = ∫⁻ b : Aux, ENNReal.ofReal (Real.exp (-2 * M)) *
              ENNReal.ofReal (Real.exp (freeEdgeEnergy β Λ (Φ (q, b))) / Zf) ∂aux := by
            rw [lintegral_const_mul _ hm_div, hW_free q]
        _ ≤ f_enn q := by
            rw [hf_enn_def]
            refine lintegral_mono fun b => ?_
            rw [hw_def, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hh_bd (Φ (q, b))).1
              (div_nonneg (Real.exp_pos _).le hZf_pos.le))
    · calc f_enn q
          ≤ ∫⁻ b : Aux, ENNReal.ofReal (Real.exp (2 * M)) *
              ENNReal.ofReal (Real.exp (freeEdgeEnergy β Λ (Φ (q, b))) / Zf) ∂aux := by
            rw [hf_enn_def]
            refine lintegral_mono fun b => ?_
            rw [hw_def, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hh_bd (Φ (q, b))).2
              (div_nonneg (Real.exp_pos _).le hZf_pos.le))
        _ = ENNReal.ofReal (Real.exp (2 * M)) *
              ENNReal.ofReal ((C_Λ / Zf) * Z_r q.1 * Real.exp (H_r q.1 q.2)) := by
            rw [lintegral_const_mul _ hm_div, hW_free q]
        _ = ENNReal.ofReal (Real.exp (2 * M) * ((C_Λ / Zf) * Z_r q.1 * Real.exp (H_r q.1 q.2))) :=
            (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
  have hf_ofReal : ∀ q, ENNReal.ofReal (f q) = f_enn q := fun q => by
    rw [hf_def]
    exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hf_enn_bd q).2)
  have hf_bd : ∀ q : (Fin m → ℝ) × (Fin m → ℝ),
      Real.exp (-2 * M) * ((C_Λ / Zf) * Z_r q.1 * Real.exp (H_r q.1 q.2)) ≤ f q ∧
      f q ≤ Real.exp (2 * M) * ((C_Λ / Zf) * Z_r q.1 * Real.exp (H_r q.1 q.2)) := by
    intro q
    rw [hf_def]
    have hbase_nn : 0 ≤ (C_Λ / Zf) * Z_r q.1 * Real.exp (H_r q.1 q.2) :=
      mul_nonneg (mul_nonneg (div_nonneg hC_pos.le hZf_pos.le) (hZr_pos q.1).le) (Real.exp_pos _).le
    constructor
    · rw [← ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le hbase_nn)]
      exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hf_enn_bd q).2) (hf_enn_bd q).1
    · rw [← ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le hbase_nn)]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hf_enn_bd q).2
  obtain ⟨g_enn, hg_enn_def⟩ : ∃ g_enn : (Fin m → ℝ) → ℝ≥0∞,
      g_enn = fun r => ∫⁻ u, f_enn (r, u) ∂(uniformCube m) := ⟨_, rfl⟩
  have hg_enn_m : Measurable g_enn := by rw [hg_enn_def]; exact hf_enn_m.lintegral_prod_right'
  obtain ⟨g, hg_def⟩ : ∃ g : (Fin m → ℝ) → ℝ, g = fun r => (g_enn r).toReal := ⟨_, rfl⟩
  have hg_m : Measurable g := by rw [hg_def]; exact ENNReal.measurable_toReal.comp hg_enn_m
  have hZu_lint : ∀ r, ∫⁻ u, ENNReal.ofReal (Real.exp (H_r r u)) ∂(uniformCube m) =
      ENNReal.ofReal (Z_u r) := by
    intro r
    have hint : Integrable (fun u => Real.exp (H_r r u)) (uniformCube m) := by
      refine Integrable.of_bound
        (Real.continuous_exp.comp (hHr_cont.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
        (Real.exp B) (Filter.Eventually.of_forall fun u => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (abs_le.mp (hHr_bd r u)).2
    exact (ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)).symm
  have hg_enn_bd : ∀ r,
      ENNReal.ofReal (Real.exp (-2 * M) * ((C_Λ / Zf) * Z_r r * Z_u r)) ≤ g_enn r ∧
      g_enn r ≤ ENNReal.ofReal (Real.exp (2 * M) * ((C_Λ / Zf) * Z_r r * Z_u r)) := by
    intro r
    have hm_exp : Measurable (fun u : Fin m → ℝ => ENNReal.ofReal (Real.exp (H_r r u))) :=
      ENNReal.continuous_ofReal.measurable.comp
        (Real.continuous_exp.comp (hHr_cont.comp (continuous_const.prodMk continuous_id))).measurable
    have hc_nn1 : 0 ≤ Real.exp (-2 * M) * ((C_Λ / Zf) * Z_r r) :=
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (div_nonneg hC_pos.le hZf_pos.le) (hZr_pos r).le)
    have hc_nn2 : 0 ≤ Real.exp (2 * M) * ((C_Λ / Zf) * Z_r r) :=
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (div_nonneg hC_pos.le hZf_pos.le) (hZr_pos r).le)
    constructor
    · calc ENNReal.ofReal (Real.exp (-2 * M) * ((C_Λ / Zf) * Z_r r * Z_u r))
          = ENNReal.ofReal (Real.exp (-2 * M) * ((C_Λ / Zf) * Z_r r)) * ENNReal.ofReal (Z_u r) := by
            rw [← ENNReal.ofReal_mul hc_nn1]; congr 1; ring
        _ = ∫⁻ u, ENNReal.ofReal (Real.exp (-2 * M) * ((C_Λ / Zf) * Z_r r)) *
              ENNReal.ofReal (Real.exp (H_r r u)) ∂(uniformCube m) := by
            rw [lintegral_const_mul _ hm_exp, hZu_lint r]
        _ ≤ g_enn r := by
            rw [hg_enn_def]
            refine lintegral_mono fun u => ?_
            rw [← ENNReal.ofReal_mul hc_nn1]
            simpa [mul_assoc] using (hf_enn_bd (r, u)).1
    · calc g_enn r
          ≤ ∫⁻ u, ENNReal.ofReal (Real.exp (2 * M) * ((C_Λ / Zf) * Z_r r)) *
              ENNReal.ofReal (Real.exp (H_r r u)) ∂(uniformCube m) := by
            rw [hg_enn_def]
            refine lintegral_mono fun u => ?_
            rw [← ENNReal.ofReal_mul hc_nn2]
            simpa [mul_assoc] using (hf_enn_bd (r, u)).2
        _ = ENNReal.ofReal (Real.exp (2 * M) * ((C_Λ / Zf) * Z_r r)) * ENNReal.ofReal (Z_u r) := by
            rw [lintegral_const_mul _ hm_exp, hZu_lint r]
        _ = ENNReal.ofReal (Real.exp (2 * M) * ((C_Λ / Zf) * Z_r r * Z_u r)) := by
            rw [← ENNReal.ofReal_mul hc_nn2]; congr 1; ring
  have hg_ofReal : ∀ r, ENNReal.ofReal (g r) = g_enn r := fun r => by
    rw [hg_def]
    exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hg_enn_bd r).2)
  have hg_bd : ∀ r, Real.exp (-2 * M) * ((C_Λ / Zf) * Z_r r * Z_u r) ≤ g r ∧
      g r ≤ Real.exp (2 * M) * ((C_Λ / Zf) * Z_r r * Z_u r) := by
    intro r
    rw [hg_def]
    have hbase_nn : 0 ≤ (C_Λ / Zf) * Z_r r * Z_u r :=
      mul_nonneg (mul_nonneg (div_nonneg hC_pos.le hZf_pos.le) (hZr_pos r).le) (hZu_pos r).le
    constructor
    · rw [← ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le hbase_nn)]
      exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hg_enn_bd r).2) (hg_enn_bd r).1
    · rw [← ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le hbase_nn)]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hg_enn_bd r).2
  have hg_pos : ∀ r, 0 < g r := fun r =>
    lt_of_lt_of_le (mul_pos (Real.exp_pos _)
      (mul_pos (mul_pos (div_pos hC_pos hZf_pos) (hZr_pos r)) (hZu_pos r))) (hg_bd r).1
  obtain ⟨p, hp_def⟩ : ∃ p : (Fin m → ℝ) → (Fin m → ℝ) → ℝ, p = fun r u => f (r, u) / g r := ⟨_, rfl⟩
  have hp_m : Measurable (Function.uncurry p) := by
    have hfun : Function.uncurry p = fun q => f q / g q.1 := by funext ⟨r, u⟩; simp [hp_def]
    rw [hfun]; exact hf_m.div (hg_m.comp measurable_fst)
  have hgp_eq : ∀ q : (Fin m → ℝ) × (Fin m → ℝ), g q.1 * p q.1 q.2 = f q := fun q => by
    rw [hp_def]; exact mul_div_cancel₀ (f q) (hg_pos q.1).ne'
  have hp_bd : ∀ r u, Real.exp (-4 * M) * (Real.exp (H_r r u) / Z_u r) ≤ p r u ∧
      p r u ≤ Real.exp (4 * M) * (Real.exp (H_r r u) / Z_u r) := by
    intro r u
    rw [hp_def]
    have hfb := hf_bd (r, u)
    have hgb := hg_bd r
    have hgr : 0 < g r := hg_pos r
    have hbase_pos : 0 < (C_Λ / Zf) * Z_r r := mul_pos (div_pos hC_pos hZf_pos) (hZr_pos r)
    have hZu : 0 < Z_u r := hZu_pos r
    constructor
    · rw [le_div_iff₀ hgr]
      calc Real.exp (-4 * M) * (Real.exp (H_r r u) / Z_u r) * g r
          ≤ Real.exp (-4 * M) * (Real.exp (H_r r u) / Z_u r) *
              (Real.exp (2 * M) * ((C_Λ / Zf) * Z_r r * Z_u r)) :=
            mul_le_mul_of_nonneg_left hgb.2 (by positivity)
        _ = Real.exp (-2 * M) * ((C_Λ / Zf) * Z_r r * Real.exp (H_r r u)) := by
            have he : Real.exp (-4 * M) * Real.exp (2 * M) = Real.exp (-2 * M) := by
              rw [← Real.exp_add]; congr 1; ring
            have hZu0 : Z_u r ≠ 0 := hZu.ne'
            calc Real.exp (-4 * M) * (Real.exp (H_r r u) / Z_u r) *
                  (Real.exp (2 * M) * ((C_Λ / Zf) * Z_r r * Z_u r))
                = (Real.exp (-4 * M) * Real.exp (2 * M)) *
                  ((C_Λ / Zf) * Z_r r * Real.exp (H_r r u)) * (Z_u r / Z_u r) := by ring
              _ = Real.exp (-2 * M) * ((C_Λ / Zf) * Z_r r * Real.exp (H_r r u)) := by
                  rw [he, div_self hZu0, mul_one]
        _ ≤ f (r, u) := hfb.1
    · rw [div_le_iff₀ hgr]
      calc f (r, u)
          ≤ Real.exp (2 * M) * ((C_Λ / Zf) * Z_r r * Real.exp (H_r r u)) := hfb.2
        _ = Real.exp (4 * M) * (Real.exp (H_r r u) / Z_u r) *
              (Real.exp (-2 * M) * ((C_Λ / Zf) * Z_r r * Z_u r)) := by
            have he : Real.exp (4 * M) * Real.exp (-2 * M) = Real.exp (2 * M) := by
              rw [← Real.exp_add]; congr 1; ring
            have hZu0 : Z_u r ≠ 0 := hZu.ne'
            calc Real.exp (2 * M) * ((C_Λ / Zf) * Z_r r * Real.exp (H_r r u))
                = (Real.exp (4 * M) * Real.exp (-2 * M)) *
                  ((C_Λ / Zf) * Z_r r * Real.exp (H_r r u)) * (Z_u r / Z_u r) := by
                  rw [he, div_self hZu0, mul_one]
              _ = Real.exp (4 * M) * (Real.exp (H_r r u) / Z_u r) *
                  (Real.exp (-2 * M) * ((C_Λ / Zf) * Z_r r * Z_u r)) := by ring
        _ ≤ Real.exp (4 * M) * (Real.exp (H_r r u) / Z_u r) * g r :=
            mul_le_mul_of_nonneg_left hgb.1 (by positivity)
  have hp_prob : ∀ r, ∫ u, p r u ∂(uniformCube m) = 1 := by
    intro r
    have hp_r_m : Measurable (p r) := hp_m.comp (measurable_const.prodMk measurable_id)
    have hp_r_nn : ∀ u, 0 ≤ p r u := fun u =>
      le_trans (mul_nonneg (Real.exp_pos _).le (div_nonneg (Real.exp_pos _).le (hZu_pos r).le))
        (hp_bd r u).1
    have hp_r_int : Integrable (p r) (uniformCube m) := by
      refine Integrable.of_bound hp_r_m.aestronglyMeasurable
        (Real.exp (4 * M) * (Real.exp B / Z_u r)) (Filter.Eventually.of_forall fun u => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hp_r_nn u)]
      exact le_trans (hp_bd r u).2 (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (abs_le.mp (hHr_bd r u)).2) (hZu_pos r).le)
        (Real.exp_pos _).le)
    have hlint : ∫⁻ u, ENNReal.ofReal (p r u) ∂(uniformCube m) = 1 := by
      have hrew : (fun u => ENNReal.ofReal (p r u)) =
          fun u => ENNReal.ofReal ((g r)⁻¹) * f_enn (r, u) := by
        funext u
        simp only [hp_def, div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr (hg_pos r).le), hf_ofReal]
      have hfr_m : Measurable (fun u : Fin m → ℝ => f_enn (r, u)) :=
        hf_enn_m.comp (measurable_const.prodMk measurable_id)
      rw [hrew, lintegral_const_mul _ hfr_m,
        ← congrFun hg_enn_def r, ← hg_ofReal r, ← ENNReal.ofReal_mul (inv_nonneg.mpr (hg_pos r).le),
        inv_mul_cancel₀ (hg_pos r).ne', ENNReal.ofReal_one]
    have hof : ENNReal.ofReal (∫ u, p r u ∂(uniformCube m)) = 1 := by
      rw [ofReal_integral_eq_lintegral_ofReal hp_r_int (Filter.Eventually.of_forall hp_r_nn), hlint]
    have hto := congrArg ENNReal.toReal hof
    rw [ENNReal.toReal_ofReal (integral_nonneg hp_r_nn), ENNReal.toReal_one] at hto
    exact hto
  -- 3. Pushforward equalities for `g` and `g * p`
  let Ψ_rt : (Fin m → ℝ) × (Fin m → ℝ) → (Λ → ℝ) × (Λ → ℝ) :=
    fun q => (fun x : Λ => idClamp (q.1 (eΛ x)), fun x : Λ => phi2Clamp (q.2 (eΛ x)))
  have hΨ_rt_m : Measurable Ψ_rt :=
    (continuous_pi fun x : Λ => continuous_idClamp.comp ((continuous_apply (eΛ x)).comp continuous_fst)).measurable.prodMk
      (continuous_pi fun x : Λ => continuous_phi2Clamp.comp ((continuous_apply (eΛ x)).comp continuous_snd)).measurable
  let rtΛ : (Λ → Spin 3) → (Λ → ℝ) × (Λ → ℝ) := fun σ =>
    (fun x : Λ => |((σ x : Spin 3) : Vec 3) 0|,
     fun x : Λ => |((σ x : Spin 3) : Vec 3) 1| / Real.sqrt (1 - (((σ x : Spin 3) : Vec 3) 0) ^ 2))
  have hrtΛ_m : Measurable rtΛ := by
    have hm0 : ∀ x : Λ, Measurable (fun σ : Λ → Spin 3 => ((σ x : Spin 3) : Vec 3) 0) := by
      intro x
      have h : (fun σ : Λ → Spin 3 => ((σ x : Spin 3) : Vec 3) 0) =
          fun σ => spinDot (stdBasisSpin (0 : Fin 3)) (σ x) := by
        ext σ; exact (spinDot_stdBasisSpin 0 (σ x)).symm
      rw [h]; exact (continuous_spinDot.comp (continuous_const.prodMk (continuous_apply x))).measurable
    have hm1 : ∀ x : Λ, Measurable (fun σ : Λ → Spin 3 => ((σ x : Spin 3) : Vec 3) 1) := by
      intro x
      have h : (fun σ : Λ → Spin 3 => ((σ x : Spin 3) : Vec 3) 1) =
          fun σ => spinDot (stdBasisSpin (1 : Fin 3)) (σ x) := by
        ext σ; exact (spinDot_stdBasisSpin 1 (σ x)).symm
      rw [h]; exact (continuous_spinDot.comp (continuous_const.prodMk (continuous_apply x))).measurable
    exact (measurable_pi_iff.mpr fun x => continuous_abs.measurable.comp (hm0 x)).prodMk
      (measurable_pi_iff.mpr fun x => (continuous_abs.measurable.comp (hm1 x)).div
        (Real.continuous_sqrt.measurable.comp
          (measurable_const.sub ((continuous_pow 2).measurable.comp (hm0 x)))))
  have hrt_ω_m : Measurable (fun ω : Config d 3 =>
      (fun x : Λ => (rtField ω).1 x.1, fun x : Λ => (rtField ω).2 x.1)) :=
    (measurable_pi_iff.mpr fun x : Λ => (measurable_pi_apply x.1).comp (measurable_fst.comp measurable_rtField)).prodMk
      (measurable_pi_iff.mpr fun x : Λ => (measurable_pi_apply x.1).comp (measurable_snd.comp measurable_rtField))
  have hrt_Φ_eq : ∀ (q : (Fin m → ℝ) × (Fin m → ℝ)) (b : Aux),
      (∀ i : Fin m, 0 < q.1 i ∧ q.1 i < 1) → rtΛ (Φ (q, b)) = Ψ_rt q := by
    intro ⟨r, u⟩ b hr
    refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
    · change |isingSpin (b.1 x) * idClamp (r (eΛ x))| = idClamp (r (eΛ x))
      rw [abs_mul, abs_of_nonneg (idClamp_mem_Icc _).1]
      have hb : |isingSpin (b.1 x)| = 1 := by cases b.1 x <;> simp [isingSpin]
      rw [hb, one_mul]
    · change |Real.sqrt (1 - (idClamp (r (eΛ x))) ^ 2) * (isingSpin (b.2.1 x) * phi2Clamp (u (eΛ x)))| /
        Real.sqrt (1 - (isingSpin (b.1 x) * idClamp (r (eΛ x))) ^ 2) = phi2Clamp (u (eΛ x))
      have hrx := hr (eΛ x)
      have hcl : idClamp (r (eΛ x)) = r (eΛ x) := idClamp_eq_of_mem hrx.1.le hrx.2.le
      have hq_pos : 0 < 1 - (r (eΛ x)) ^ 2 := by nlinarith
      rw [hcl, mul_pow, isingSpin_sq, one_mul, abs_mul, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (phi2Clamp_mem_Icc _).1]
      have hb : |isingSpin (b.2.1 x)| = 1 := by cases b.2.1 x <;> simp [isingSpin]
      rw [hb, one_mul, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hq_pos).ne']
  have hrt_map : (((uniformCube m).prod (uniformCube m)).withDensity
      (fun q => ENNReal.ofReal (g q.1 * p q.1 q.2))).map Ψ_rt =
      η.map (fun ω => (fun x : Λ => (rtField ω).1 x.1, fun x : Λ => (rtField ω).2 x.1)) := by
    ext A hA
    have hae_q : ∀ᵐ q ∂((uniformCube m).prod (uniformCube m)), ∀ i : Fin m, 0 < q.1 i ∧ q.1 i < 1 := by
      set Bad : Set (Fin m → ℝ) := {r | ¬ ∀ i : Fin m, 0 < r i ∧ r i < 1}
      have hBad : MeasurableSet Bad := measurableSet_not_Ioo_cube m
      rw [ae_iff]
      have hset : {q : (Fin m → ℝ) × (Fin m → ℝ) | ¬ ∀ i : Fin m, 0 < q.1 i ∧ q.1 i < 1} =
          Bad ×ˢ Set.univ := by ext ⟨r, u⟩; simp [Bad]
      rw [hset, Measure.prod_prod, ae_iff.mp (uniformCube_ae_Ioo m), zero_mul]
    have hae_qb : ∀ᵐ p_qb ∂(((uniformCube m).prod (uniformCube m)).prod aux),
        ∀ i : Fin m, 0 < p_qb.1.1 i ∧ p_qb.1.1 i < 1 := by
      set BadQ : Set ((Fin m → ℝ) × (Fin m → ℝ)) := {q | ¬ ∀ i : Fin m, 0 < q.1 i ∧ q.1 i < 1}
      rw [ae_iff]
      have hset : {p_qb : ((Fin m → ℝ) × (Fin m → ℝ)) × Aux | ¬ ∀ i : Fin m, 0 < p_qb.1.1 i ∧ p_qb.1.1 i < 1} =
          BadQ ×ˢ Set.univ := by ext ⟨⟨r, u⟩, b⟩; simp [BadQ]
      rw [hset, Measure.prod_prod, ae_iff.mp hae_q, zero_mul]
    calc (((uniformCube m).prod (uniformCube m)).withDensity
            (fun q => ENNReal.ofReal (g q.1 * p q.1 q.2))).map Ψ_rt A
        = ∫⁻ q in Ψ_rt ⁻¹' A, ENNReal.ofReal (f q) ∂((uniformCube m).prod (uniformCube m)) := by
          rw [Measure.map_apply hΨ_rt_m hA, withDensity_apply _ (hΨ_rt_m hA)]
          refine setLIntegral_congr_fun (hΨ_rt_m hA) (fun q _ => by rw [hgp_eq q])
      _ = ∫⁻ q, (Ψ_rt ⁻¹' A).indicator f_enn q ∂((uniformCube m).prod (uniformCube m)) := by
          rw [← lintegral_indicator (hΨ_rt_m hA)]
          refine lintegral_congr fun q => ?_
          by_cases hq : q ∈ Ψ_rt ⁻¹' A <;> simp [Set.indicator, hq, hf_ofReal]
      _ = ∫⁻ q, ∫⁻ b : Aux, (Ψ_rt ⁻¹' A).indicator (fun _ => (1 : ℝ≥0∞)) q *
            ENNReal.ofReal (w (Φ (q, b))) ∂aux ∂((uniformCube m).prod (uniformCube m)) := by
          refine lintegral_congr fun q => ?_
          by_cases hq : q ∈ Ψ_rt ⁻¹' A
          · simp only [Set.indicator, hq, ↓reduceIte, one_mul, hf_enn_def]
          · simp only [Set.indicator, hq, ↓reduceIte, zero_mul, lintegral_zero]
      _ = ∫⁻ p_qb : ((Fin m → ℝ) × (Fin m → ℝ)) × Aux,
            (Ψ_rt ⁻¹' A).indicator (fun _ => (1 : ℝ≥0∞)) p_qb.1 * ENNReal.ofReal (w (Φ p_qb))
            ∂(((uniformCube m).prod (uniformCube m)).prod aux) := by
          have hm_qb : Measurable (fun p_qb : ((Fin m → ℝ) × (Fin m → ℝ)) × Aux =>
              (Ψ_rt ⁻¹' A).indicator (fun _ => (1 : ℝ≥0∞)) p_qb.1 * ENNReal.ofReal (w (Φ p_qb))) :=
            ((measurable_const.indicator (hΨ_rt_m hA)).comp measurable_fst).mul (hw_meas.comp hΦ_m)
          exact (lintegral_prod _ hm_qb.aemeasurable).symm
      _ = ∫⁻ p_qb : ((Fin m → ℝ) × (Fin m → ℝ)) × Aux,
            (rtΛ ⁻¹' A).indicator (fun σ => ENNReal.ofReal (w σ)) (Φ p_qb)
            ∂(((uniformCube m).prod (uniformCube m)).prod aux) := by
          refine lintegral_congr_ae ?_
          filter_upwards [hae_qb] with ⟨q, b⟩ hq
          have hmem : Φ (q, b) ∈ rtΛ ⁻¹' A ↔ q ∈ Ψ_rt ⁻¹' A := by
            simp only [Set.mem_preimage, hrt_Φ_eq q b hq]
          by_cases hqa : q ∈ Ψ_rt ⁻¹' A
          · have hΦ : Φ (q, b) ∈ rtΛ ⁻¹' A := hmem.mpr hqa
            simp [Set.indicator, hqa, hΦ]
          · have hΦ : Φ (q, b) ∉ rtΛ ⁻¹' A := fun hc => hqa (hmem.mp hc)
            simp [Set.indicator, hqa, hΦ]
      _ = ∫⁻ σ, (rtΛ ⁻¹' A).indicator (fun σ => ENNReal.ofReal (w σ)) σ ∂(refMeasure Λ 3) := by
          rw [href, lintegral_map (hw_meas.indicator (hrtΛ_m hA)) hΦ_m]
      _ = (η.map (restrictΛ Λ)) (rtΛ ⁻¹' A) := by
          have hη_eq' : η.map (restrictΛ Λ) =
              (refMeasure Λ 3).withDensity (fun σ => ENNReal.ofReal (w σ)) := by
            rw [hw_def]; exact hη_eq
          rw [lintegral_indicator (hrtΛ_m hA), ← withDensity_apply _ (hrtΛ_m hA), ← hη_eq']
      _ = (η.map (fun ω => (fun x : Λ => (rtField ω).1 x.1, fun x : Λ => (rtField ω).2 x.1))) A := by
          rw [Measure.map_apply (continuous_restrictΛ Λ).measurable (hrtΛ_m hA),
            Measure.map_apply hrt_ω_m hA]
          congr 1
  have hr_map : ((uniformCube m).withDensity (fun r => ENNReal.ofReal (g r))).map
      (fun r (x : Λ) => idClamp (r (eΛ x))) =
      η.map (fun ω (x : Λ) => ampField (stdBasisSpin (0 : Fin 3)) ω x.1) := by
    have h1 := congrArg (fun μ => μ.map Prod.fst) hrt_map
    rw [Measure.map_map measurable_fst hΨ_rt_m, Measure.map_map measurable_fst hrt_ω_m] at h1
    have hcomp_rhs : Prod.fst ∘ (fun ω : Config d 3 =>
        (fun x : Λ => (rtField ω).1 x.1, fun x : Λ => (rtField ω).2 x.1)) =
        fun ω (x : Λ) => ampField (stdBasisSpin (0 : Fin 3)) ω x.1 := by
      funext ω x; simp [rtField, ampField, spinDot_stdBasisSpin]
    rw [hcomp_rhs] at h1
    rw [← h1]
    have hm_r : Measurable (fun r : Fin m → ℝ => fun x : Λ => idClamp (r (eΛ x))) :=
      (continuous_pi fun x : Λ => continuous_idClamp.comp (continuous_apply (eΛ x))).measurable
    ext A hA
    rw [Measure.map_apply hm_r hA, Measure.map_apply (measurable_fst.comp hΨ_rt_m) hA,
      withDensity_apply _ (hm_r hA), withDensity_apply _ ((measurable_fst.comp hΨ_rt_m) hA)]
    have hpre : (Prod.fst ∘ Ψ_rt) ⁻¹' A = ((fun r : Fin m → ℝ => fun x : Λ => idClamp (r (eΛ x))) ⁻¹' A) ×ˢ Set.univ := by
      ext ⟨r, u⟩; simp [Ψ_rt]
    rw [hpre, ← lintegral_indicator (hm_r hA), ← lintegral_indicator ((hm_r hA).prod MeasurableSet.univ)]
    have hm_ind : Measurable ((((fun r : Fin m → ℝ => fun x : Λ => idClamp (r (eΛ x))) ⁻¹' A) ×ˢ Set.univ).indicator
        (fun q : (Fin m → ℝ) × (Fin m → ℝ) => ENNReal.ofReal (g q.1 * p q.1 q.2))) :=
      (ENNReal.continuous_ofReal.measurable.comp ((hg_m.comp measurable_fst).mul hp_m)).indicator
        ((hm_r hA).prod MeasurableSet.univ)
    rw [lintegral_prod _ hm_ind.aemeasurable]
    refine lintegral_congr fun r => ?_
    by_cases hr : r ∈ (fun r : Fin m → ℝ => fun x : Λ => idClamp (r (eΛ x))) ⁻¹' A
    · simp only [Set.indicator, hr, Set.mem_prod, Set.mem_univ, and_true, ↓reduceIte, hg_ofReal r, hg_enn_def]
      exact lintegral_congr fun u => by rw [hgp_eq (r, u), hf_ofReal]
    · simp only [Set.indicator, hr, Set.mem_prod, Set.mem_univ, and_true, ↓reduceIte, lintegral_zero]
  have hg_prob : ∫ r, g r ∂(uniformCube m) = 1 := by
    have hg_lint : ∫⁻ r, ENNReal.ofReal (g r) ∂(uniformCube m) = 1 := by
      have hm_r : Measurable (fun r : Fin m → ℝ => fun x : Λ => idClamp (r (eΛ x))) :=
        (continuous_pi fun x : Λ => continuous_idClamp.comp (continuous_apply (eΛ x))).measurable
      have hm_ω : Measurable (fun ω : Config d 3 => fun x : Λ => ampField (stdBasisSpin (0 : Fin 3)) ω x.1) :=
        (continuous_pi fun x : Λ => (continuous_apply x.1).comp (continuous_ampField _)).measurable
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
        ← Set.preimage_univ (f := fun r : Fin m → ℝ => fun x : Λ => idClamp (r (eΛ x))),
        ← Measure.map_apply hm_r MeasurableSet.univ, hr_map,
        Measure.map_apply hm_ω MeasurableSet.univ, Set.preimage_univ, measure_univ]
    have hg_int : Integrable g (uniformCube m) := by
      have hg_of_m : Measurable (fun r : Fin m → ℝ => ENNReal.ofReal (g r)) :=
        ENNReal.continuous_ofReal.measurable.comp hg_m
      have h1 := integrable_toReal_of_lintegral_ne_top hg_of_m.aemeasurable
        (by rw [hg_lint]; exact ENNReal.one_ne_top)
      exact h1.congr (Filter.Eventually.of_forall fun r => ENNReal.toReal_ofReal (hg_pos r).le)
    have hof : ENNReal.ofReal (∫ r, g r ∂(uniformCube m)) = 1 := by
      rw [ofReal_integral_eq_lintegral_ofReal hg_int (Filter.Eventually.of_forall fun r => (hg_pos r).le),
        hg_lint]
    have hto := congrArg ENNReal.toReal hof
    rw [ENNReal.toReal_ofReal (integral_nonneg fun r => (hg_pos r).le), ENNReal.toReal_one] at hto
    exact hto
  exact ⟨hHr_cont, ⟨B, hB_nn, hHr_bd⟩, g, p, hg_m, hg_pos, hg_prob, hp_m, hp_prob, hp_bd, hr_map, hrt_map⟩

private lemma rtField_ae_Ioo {d : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (η : Measure (Config d 3)) (hG : IsZeroFieldGibbsState β η) (x : Site d) :
    ∀ᵐ ω ∂η, (0 < (rtField ω).1 x ∧ (rtField ω).1 x < 1) ∧
             (0 < (rtField ω).2 x ∧ (rtField ω).2 x < 1) := by
  set Λ : Finset (Site d) := {x}
  set eΛ : Λ ≃ Fin Λ.card := Fintype.equivFinOfCardEq (Fintype.card_coe Λ)
  rcases gibbs_rt_ru_density hβ Λ η hG with
    ⟨_, _, g, p, _, _, _, _, _, _, _, hrt_map⟩
  set x0 : Λ := ⟨x, Finset.mem_singleton_self x⟩
  set S : Set ((Λ → ℝ) × (Λ → ℝ)) :=
    {q | ¬ ((0 < q.1 x0 ∧ q.1 x0 < 1) ∧ (0 < q.2 x0 ∧ q.2 x0 < 1))}
  have hS : MeasurableSet S :=
    ((((measurableSet_lt measurable_const ((measurable_pi_apply x0).comp measurable_fst)).inter
        (measurableSet_lt ((measurable_pi_apply x0).comp measurable_fst) measurable_const)).inter
      ((measurableSet_lt measurable_const ((measurable_pi_apply x0).comp measurable_snd)).inter
        (measurableSet_lt ((measurable_pi_apply x0).comp measurable_snd) measurable_const)))).compl
  have hω_m : Measurable (fun ω : Config d 3 =>
      (fun y : Λ => (rtField ω).1 y.1, fun y : Λ => (rtField ω).2 y.1)) :=
    (measurable_pi_iff.mpr fun y : Λ => (measurable_pi_apply y.1).comp (measurable_fst.comp measurable_rtField)).prodMk
      (measurable_pi_iff.mpr fun y : Λ => (measurable_pi_apply y.1).comp (measurable_snd.comp measurable_rtField))
  let Ψ : (Fin Λ.card → ℝ) × (Fin Λ.card → ℝ) → (Λ → ℝ) × (Λ → ℝ) :=
    fun q => (fun y : Λ => idClamp (q.1 (eΛ y)), fun y : Λ => phi2Clamp (q.2 (eΛ y)))
  have hΨ_m : Measurable Ψ :=
    (continuous_pi fun y : Λ => continuous_idClamp.comp ((continuous_apply (eΛ y)).comp continuous_fst)).measurable.prodMk
      (continuous_pi fun y : Λ => continuous_phi2Clamp.comp ((continuous_apply (eΛ y)).comp continuous_snd)).measurable
  have hnull_prod : ((uniformCube Λ.card).prod (uniformCube Λ.card)) (Ψ ⁻¹' S) = 0 := by
    set Bad : Set (Fin Λ.card → ℝ) := {u | ¬ ∀ i : Fin Λ.card, 0 < u i ∧ u i < 1}
    have hBad0 : (uniformCube Λ.card) Bad = 0 := ae_iff.mp (uniformCube_ae_Ioo Λ.card)
    have hsub : Ψ ⁻¹' S ⊆ (Bad ×ˢ Set.univ) ∪ (Set.univ ×ˢ Bad) := by
      intro ⟨r, u⟩ hru
      by_contra hnot
      simp only [Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, true_and, not_or, Bad,
        Set.mem_setOf_eq, not_not] at hnot
      simp only [S, Ψ, Set.mem_preimage, Set.mem_setOf_eq] at hru
      exact hru ⟨idClamp_Ioo (hnot.1 (eΛ x0)).1 (hnot.1 (eΛ x0)).2,
        phi2Clamp_Ioo (hnot.2 (eΛ x0)).1 (hnot.2 (eΛ x0)).2⟩
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [Measure.prod_prod, hBad0, zero_mul]
    · rw [Measure.prod_prod, hBad0, mul_zero]
  rw [ae_iff]
  change η ((fun ω : Config d 3 => (fun y : Λ => (rtField ω).1 y.1, fun y : Λ => (rtField ω).2 y.1)) ⁻¹' S) = 0
  rw [← Measure.map_apply hω_m hS, ← hrt_map, Measure.map_apply hΨ_m hS]
  exact withDensity_absolutelyContinuous _ _ hnull_prod

set_option maxHeartbeats 1200000 in
private lemma exists_stationary_no_crossing_rt_coupling
    (d : ℕ) (hd : 3 ≤ d) (β : ℝ) (hβ : 0 < β)
    (η₁ η₂ : Measure (Config d 3))
    (hG₁ : IsZeroFieldGibbsState β η₁) (hE₁ : IsErgodicShift η₁) (hO₁ : IsOnInvariant η₁)
    (hG₂ : IsZeroFieldGibbsState β η₂) (hE₂ : IsErgodicShift η₂) (hO₂ : IsOnInvariant η₂)
    (hr_eq : η₁.map (ampField (stdBasisSpin (0 : Fin 3))) =
             η₂.map (ampField (stdBasisSpin (0 : Fin 3)))) :
    ∃ π : Measure ((Site d → ℝ) × (Site d → ℝ) × (Site d → ℝ)),
      IsProbabilityMeasure π ∧
      (∀ z : Site d,
        π.map (fun q => (shiftAmp z q.1, shiftAmp z q.2.1, shiftAmp z q.2.2)) = π) ∧
      π.map (fun q => (q.1, q.2.1)) = η₁.map rtField ∧
      π.map (fun q => (q.1, q.2.2)) = η₂.map rtField ∧
      ∀ z : Site d, z ≠ 0 →
        ∀ᵐ q ∂π, max (q.2.1 0 - q.2.2 0) 0 * max (q.2.2 z - q.2.1 z) 0 = 0 := by
  haveI : IsProbabilityMeasure η₁ := hG₁.1
  haveI : IsProbabilityMeasure η₂ := hG₂.1
  let I01 := Set.Icc (0 : ℝ) 1
  let Z2 := I01 × I01
  let Y3 := I01 × (I01 × I01)
  let rtIcc : Config d 3 → (Site d → Z2) := fun ω x =>
    (⟨(rtField ω).1 x, (rtField_mem_Icc ω x).1⟩, ⟨(rtField ω).2 x, (rtField_mem_Icc ω x).2⟩)
  have hrtIcc_m : Measurable rtIcc :=
    measurable_pi_iff.mpr fun x =>
      ((measurable_pi_apply x).comp (measurable_fst.comp measurable_rtField)).subtype_mk.prodMk
        ((measurable_pi_apply x).comp (measurable_snd.comp measurable_rtField)).subtype_mk
  let μ₁ : Measure (Site d → Z2) := η₁.map rtIcc
  let μ₂ : Measure (Site d → Z2) := η₂.map rtIcc
  haveI : IsProbabilityMeasure μ₁ := isProb_map hrtIcc_m
  haveI : IsProbabilityMeasure μ₂ := isProb_map hrtIcc_m
  have hμ₁_stat : ∀ z : Site d, μ₁.map (shiftY z) = μ₁ := by
    intro z
    rw [Measure.map_map (continuous_shiftY z).measurable hrtIcc_m]
    have hcomp : shiftY z ∘ rtIcc = rtIcc ∘ shiftSite z := by
      funext ω x; exact Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
    rw [hcomp, ← Measure.map_map hrtIcc_m (continuous_shiftSite z).measurable, hE₁.2.1 z]
  have hμ₂_stat : ∀ z : Site d, μ₂.map (shiftY z) = μ₂ := by
    intro z
    rw [Measure.map_map (continuous_shiftY z).measurable hrtIcc_m]
    have hcomp : shiftY z ∘ rtIcc = rtIcc ∘ shiftSite z := by
      funext ω x; exact Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
    rw [hcomp, ← Measure.map_map hrtIcc_m (continuous_shiftSite z).measurable, hE₂.2.1 z]
  -- Build finite-volume conditional sorting couplings `νL L` on `Site d → Y3`
  have hex_box : ∀ L : ℕ,
      let Λ := box (d := d) L
      let M : ℝ := β * ((boundaryEdges Λ).card : ℝ)
      ∃ ν : Measure (Site d → Y3),
        IsProbabilityMeasure ν ∧
        ν.map (fun ω (x : Λ) => ((ω x.1).1, (ω x.1).2.1)) = μ₁.map (fun s (x : Λ) => s x.1) ∧
        ν.map (fun ω (x : Λ) => ((ω x.1).1, (ω x.1).2.2)) = μ₂.map (fun s (x : Λ) => s x.1) ∧
        (∀ (z : Site d) (hz : z ≠ 0) (C_z : Finset (Site d)) (h0 : (0 : Site d) ∈ C_z)
            (hzC : z ∈ C_z) (R_C : ℕ) (hCR : C_z ⊆ box (d := d) R_C) (hRL : R_C ≤ L)
            (a c : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (hc : 0 < c)
            (hlb : ∀ (K : Sym2 (Site d) → ℝ),
              (∀ e, 0 ≤ K e) → (∀ e, K e ≤ β) →
              ∀ (R T : Λ → ℝ),
              (∀ x : Λ, 0 < R x ∧ R x < 1) → (∀ x : Λ, 0 < T x ∧ T x < 1) →
              c * (∑ i ∈ Λ,
                if hgood : ∃ (hiC : ∀ x ∈ C_z, i + x ∈ Λ),
                           (∀ e ∈ internalEdges (C_z.image (fun x => i + x)), β * a ≤ K e) ∧
                           (∀ (x : Site d) (hx : x ∈ C_z),
                             a ≤ min (R ⟨i + x, hiC x hx⟩) (T ⟨i + x, hiC x hx⟩))
                then max (R ⟨i, by simpa using hgood.choose 0 h0⟩ -
                          T ⟨i, by simpa using hgood.choose 0 h0⟩) 0 *
                     max (T ⟨i + z, hgood.choose z hzC⟩ -
                          R ⟨i + z, hgood.choose z hzC⟩) 0
                else 0) ≤
              ampFreeLogZ 2 Λ K (fun x => max (R x) (T x)) +
              ampFreeLogZ 2 Λ K (fun x => min (R x) (T x)) -
              ampFreeLogZ 2 Λ K R -
              ampFreeLogZ 2 Λ K T),
          ∑ i ∈ box (d := d) (L - R_C),
            ∫ ω, ((∏ x ∈ C_z, ramp a (1 - ((shiftY i ω x).1 : ℝ)) *
                ramp a (min ((shiftY i ω x).2.1 : ℝ) ((shiftY i ω x).2.2 : ℝ))) *
              max (((shiftY i ω 0).2.1 : ℝ) - ((shiftY i ω 0).2.2 : ℝ)) 0 *
              max (((shiftY i ω z).2.2 : ℝ) - ((shiftY i ω z).2.1 : ℝ)) 0) ∂ν ≤
            8 * M / c) := by
    intro L Λ M
    set m : ℕ := Λ.card
    set eΛ : Λ ≃ Fin m := Fintype.equivFinOfCardEq (Fintype.card_coe Λ)
    set H_r : (Fin m → ℝ) → (Fin m → ℝ) → ℝ := fun r u =>
      ampFreeLogZ 2 Λ (radialCoupling β Λ (fun x => r (eΛ x))) (fun x => phi2Clamp (u (eΛ x)))
    set Z_u : (Fin m → ℝ) → ℝ := fun r => ∫ u, Real.exp (H_r r u) ∂(uniformCube m)
    rcases gibbs_rt_ru_density hβ.le Λ η₁ hG₁ with
      ⟨hHr_cont, ⟨B, hB_nn, hHr_bd⟩, g₁, p₁, hg₁_m, hg₁_pos, hg₁_prob, hp₁_m, hp₁_prob, hp₁_bd,
       hr₁_map, hrt₁_map⟩
    rcases gibbs_rt_ru_density hβ.le Λ η₂ hG₂ with
      ⟨_, _, g₂, p₂, hg₂_m, hg₂_pos, hg₂_prob, hp₂_m, hp₂_prob, hp₂_bd, hr₂_map, hrt₂_map⟩
    -- Common `r`-marginal on `[0, 1]^m`
    let μ_r : Measure (Fin m → ℝ) := (uniformCube m).withDensity (fun r => ENNReal.ofReal (g₁ r))
    have hμr_eq : (uniformCube m).withDensity (fun r => ENNReal.ofReal (g₂ r)) = μ_r := by
      have hmap_r : ((uniformCube m).withDensity (fun r => ENNReal.ofReal (g₁ r))).map
            (fun r (x : Λ) => idClamp (r (eΛ x))) =
          ((uniformCube m).withDensity (fun r => ENNReal.ofReal (g₂ r))).map
            (fun r (x : Λ) => idClamp (r (eΛ x))) := by
        rw [hr₁_map, hr₂_map]
        have hres_m : Measurable (fun f : Site d → ℝ => fun x : Λ => f x.1) :=
          (continuous_pi fun x : Λ => continuous_apply x.1).measurable
        have h1 := congrArg (fun μ => μ.map (fun f : Site d → ℝ => fun x : Λ => f x.1)) hr_eq
        rw [Measure.map_map hres_m (continuous_ampField _).measurable,
          Measure.map_map hres_m (continuous_ampField _).measurable] at h1
        exact h1
      let invR : (Λ → ℝ) → (Fin m → ℝ) := fun f i => f (eΛ.symm i)
      have hinvR_m : Measurable invR :=
        measurable_pi_iff.mpr fun i => measurable_pi_apply (eΛ.symm i)
      have hfR_m : Measurable (fun r : Fin m → ℝ => fun x : Λ => idClamp (r (eΛ x))) :=
        (continuous_pi fun x : Λ => continuous_idClamp.comp (continuous_apply (eΛ x))).measurable
      have h2 := congrArg (fun μ => μ.map invR) hmap_r
      rw [Measure.map_map hinvR_m hfR_m, Measure.map_map hinvR_m hfR_m] at h2
      have hae_id : ∀ (g : (Fin m → ℝ) → ℝ),
          ((uniformCube m).withDensity (fun r => ENNReal.ofReal (g r))).map
            (invR ∘ fun r (x : Λ) => idClamp (r (eΛ x))) =
          (uniformCube m).withDensity (fun r => ENNReal.ofReal (g r)) := by
        intro g
        have hae : (invR ∘ fun r (x : Λ) => idClamp (r (eΛ x))) =ᵐ[(uniformCube m).withDensity (fun r => ENNReal.ofReal (g r))] id := by
          have hae0 : ∀ᵐ r ∂(uniformCube m), (invR ∘ fun r (x : Λ) => idClamp (r (eΛ x))) r = r := by
            filter_upwards [uniformCube_ae_Ioo m] with r hr
            funext i
            simp only [Function.comp_apply, invR, Equiv.apply_symm_apply]
            exact idClamp_eq_of_mem (hr i).1.le (hr i).2.le
          exact withDensity_absolutelyContinuous _ _ hae0
        exact (Measure.map_congr hae).trans Measure.map_id
      rw [hae_id g₁, hae_id g₂] at h2
      exact h2.symm
    haveI hμr_prob : IsProbabilityMeasure μ_r := by
      refine ⟨?_⟩
      have hg₁_lint : ∫⁻ r, ENNReal.ofReal (g₁ r) ∂(uniformCube m) = 1 := by
        have hm_r : Measurable (fun r : Fin m → ℝ => fun x : Λ => idClamp (r (eΛ x))) :=
          (continuous_pi fun x : Λ => continuous_idClamp.comp (continuous_apply (eΛ x))).measurable
        have hm_ω : Measurable (fun ω : Config d 3 => fun x : Λ => ampField (stdBasisSpin (0 : Fin 3)) ω x.1) :=
          (continuous_pi fun x : Λ => (continuous_apply x.1).comp (continuous_ampField _)).measurable
        rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
          ← Set.preimage_univ (f := fun r : Fin m → ℝ => fun x : Λ => idClamp (r (eΛ x))),
          ← Measure.map_apply hm_r MeasurableSet.univ, hr₁_map,
          Measure.map_apply hm_ω MeasurableSet.univ, Set.preimage_univ, measure_univ]
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, hg₁_lint]
    -- Uniform bounds on `p₁`, `p₂` for `sorting_entropy_kernel`
    have hZu_bd : ∀ r, Real.exp (-B) ≤ Z_u r ∧ Z_u r ≤ Real.exp B := by
      intro r
      have hint : Integrable (fun u => Real.exp (H_r r u)) (uniformCube m) := by
        refine Integrable.of_bound
          (Real.continuous_exp.comp (hHr_cont.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
          (Real.exp B) (Filter.Eventually.of_forall fun u => ?_)
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (abs_le.mp (hHr_bd r u)).2
      exact ⟨calc Real.exp (-B) = ∫ _u, Real.exp (-B) ∂(uniformCube m) := by simp
          _ ≤ Z_u r := integral_mono (integrable_const _) hint fun u =>
              Real.exp_le_exp.mpr (abs_le.mp (hHr_bd r u)).1,
        calc Z_u r ≤ ∫ _u, Real.exp B ∂(uniformCube m) :=
            integral_mono hint (integrable_const _) fun u =>
              Real.exp_le_exp.mpr (abs_le.mp (hHr_bd r u)).2
          _ = Real.exp B := by simp⟩
    set c_d : ℝ := Real.exp (-4 * M) * (Real.exp (-B) / Real.exp B)
    set C_d : ℝ := Real.exp (4 * M) * (Real.exp B / Real.exp (-B))
    have hc_d : 0 < c_d := mul_pos (Real.exp_pos _) (div_pos (Real.exp_pos _) (Real.exp_pos _))
    have hp₁_cC : ∀ r u, c_d ≤ p₁ r u ∧ p₁ r u ≤ C_d := fun r u => by
      have hzu := hZu_bd r
      have hzu_pos : 0 < Z_u r := lt_of_lt_of_le (Real.exp_pos _) hzu.1
      constructor
      · refine le_trans ?_ (hp₁_bd r u).1
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (abs_le.mp (hHr_bd r u)).1) hzu_pos hzu.2
      · refine le_trans (hp₁_bd r u).2 ?_
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (abs_le.mp (hHr_bd r u)).2) (Real.exp_pos _) hzu.1
    have hp₂_cC : ∀ r u, c_d ≤ p₂ r u ∧ p₂ r u ≤ C_d := fun r u => by
      have hzu := hZu_bd r
      have hzu_pos : 0 < Z_u r := lt_of_lt_of_le (Real.exp_pos _) hzu.1
      constructor
      · refine le_trans ?_ (hp₂_bd r u).1
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (abs_le.mp (hHr_bd r u)).1) hzu_pos hzu.2
      · refine le_trans (hp₂_bd r u).2 ?_
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (abs_le.mp (hHr_bd r u)).2) (Real.exp_pos _) hzu.1
    rcases sorting_entropy_kernel m p₁ p₂ hp₁_m hp₂_m c_d C_d hc_d
        hp₁_cC hp₂_cC hp₁_prob hp₂_prob with ⟨κ, hκ_markov, hκ_fst, hκ_snd, hκ_sort⟩
    haveI : ProbabilityTheory.IsMarkovKernel κ := hκ_markov
    let π_ru : Measure ((Fin m → ℝ) × ((Fin m → ℝ) × (Fin m → ℝ))) := Measure.compProd μ_r κ
    haveI hπru_prob : IsProbabilityMeasure π_ru := inferInstance
    -- Marginals of `π_ru`
    have hπru_m1 : π_ru.map (fun q => (q.1, q.2.1)) =
        ((uniformCube m).prod (uniformCube m)).withDensity
          (fun q => ENNReal.ofReal (g₁ q.1 * p₁ q.1 q.2)) := by
      have hm1 : Measurable (fun q : (Fin m → ℝ) × ((Fin m → ℝ) × (Fin m → ℝ)) => (q.1, q.2.1)) :=
        measurable_fst.prodMk (measurable_fst.comp measurable_snd)
      ext S hS
      have hm_ind : Measurable (S.indicator (fun q : (Fin m → ℝ) × (Fin m → ℝ) =>
          ENNReal.ofReal (g₁ q.1 * p₁ q.1 q.2))) :=
        (ENNReal.continuous_ofReal.measurable.comp ((hg₁_m.comp measurable_fst).mul hp₁_m)).indicator hS
      rw [Measure.map_apply hm1 hS, Measure.compProd_apply (hm1 hS),
        withDensity_apply _ hS, ← lintegral_indicator hS, lintegral_prod _ hm_ind.aemeasurable]
      have hinner : ∀ r : Fin m → ℝ,
          κ r (Prod.mk r ⁻¹' ((fun q : (Fin m → ℝ) × ((Fin m → ℝ) × (Fin m → ℝ)) => (q.1, q.2.1)) ⁻¹' S)) =
            ∫⁻ u, S.indicator (fun q => ENNReal.ofReal (p₁ q.1 q.2)) (r, u) ∂(uniformCube m) := by
        intro r
        have hpre : Prod.mk r ⁻¹' ((fun q : (Fin m → ℝ) × ((Fin m → ℝ) × (Fin m → ℝ)) => (q.1, q.2.1)) ⁻¹' S) =
            Prod.fst ⁻¹' (Prod.mk r ⁻¹' S) := by
          ext ⟨u₁, u₂⟩; simp
        rw [hpre, ← Measure.map_apply measurable_fst (measurable_prodMk_left hS), hκ_fst r,
          withDensity_apply _ (measurable_prodMk_left hS), ← lintegral_indicator (measurable_prodMk_left hS)]
        refine lintegral_congr fun u => ?_
        by_cases hru : (r, u) ∈ S <;> simp [Set.indicator, hru]
      simp_rw [hinner]
      have hI_m : Measurable (fun r : Fin m → ℝ =>
          ∫⁻ u, S.indicator (fun q => ENNReal.ofReal (p₁ q.1 q.2)) (r, u) ∂(uniformCube m)) :=
        ((ENNReal.continuous_ofReal.measurable.comp hp₁_m).indicator hS).lintegral_prod_right'
      have hg₁_of_m : Measurable (fun r : Fin m → ℝ => ENNReal.ofReal (g₁ r)) :=
        ENNReal.continuous_ofReal.measurable.comp hg₁_m
      dsimp only [μ_r]
      rw [lintegral_withDensity_eq_lintegral_mul (uniformCube m) hg₁_of_m hI_m]
      refine lintegral_congr fun r => ?_
      have hpu_m : Measurable (fun u : Fin m → ℝ =>
          S.indicator (fun q => ENNReal.ofReal (p₁ q.1 q.2)) (r, u)) :=
        ((ENNReal.continuous_ofReal.measurable.comp hp₁_m).indicator hS).comp
          (measurable_const.prodMk measurable_id)
      simp only [Pi.mul_apply]
      rw [← lintegral_const_mul _ hpu_m]
      refine lintegral_congr fun u => ?_
      by_cases hru : (r, u) ∈ S
      · simp only [Set.indicator, hru, ↓reduceIte, ENNReal.ofReal_mul (hg₁_pos r).le]
      · simp only [Set.indicator, hru, ↓reduceIte, mul_zero]
    have hπru_m2 : π_ru.map (fun q => (q.1, q.2.2)) =
        ((uniformCube m).prod (uniformCube m)).withDensity
          (fun q => ENNReal.ofReal (g₂ q.1 * p₂ q.1 q.2)) := by
      have hm2 : Measurable (fun q : (Fin m → ℝ) × ((Fin m → ℝ) × (Fin m → ℝ)) => (q.1, q.2.2)) :=
        measurable_fst.prodMk (measurable_snd.comp measurable_snd)
      ext S hS
      have hm_ind : Measurable (S.indicator (fun q : (Fin m → ℝ) × (Fin m → ℝ) =>
          ENNReal.ofReal (g₂ q.1 * p₂ q.1 q.2))) :=
        (ENNReal.continuous_ofReal.measurable.comp ((hg₂_m.comp measurable_fst).mul hp₂_m)).indicator hS
      rw [Measure.map_apply hm2 hS, Measure.compProd_apply (hm2 hS),
        withDensity_apply _ hS, ← lintegral_indicator hS, lintegral_prod _ hm_ind.aemeasurable]
      have hinner : ∀ r : Fin m → ℝ,
          κ r (Prod.mk r ⁻¹' ((fun q : (Fin m → ℝ) × ((Fin m → ℝ) × (Fin m → ℝ)) => (q.1, q.2.2)) ⁻¹' S)) =
            ∫⁻ u, S.indicator (fun q => ENNReal.ofReal (p₂ q.1 q.2)) (r, u) ∂(uniformCube m) := by
        intro r
        have hpre : Prod.mk r ⁻¹' ((fun q : (Fin m → ℝ) × ((Fin m → ℝ) × (Fin m → ℝ)) => (q.1, q.2.2)) ⁻¹' S) =
            Prod.snd ⁻¹' (Prod.mk r ⁻¹' S) := by
          ext ⟨u₁, u₂⟩; simp
        rw [hpre, ← Measure.map_apply measurable_snd (measurable_prodMk_left hS), hκ_snd r,
          withDensity_apply _ (measurable_prodMk_left hS), ← lintegral_indicator (measurable_prodMk_left hS)]
        refine lintegral_congr fun u => ?_
        by_cases hru : (r, u) ∈ S <;> simp [Set.indicator, hru]
      simp_rw [hinner]
      have hI_m : Measurable (fun r : Fin m → ℝ =>
          ∫⁻ u, S.indicator (fun q => ENNReal.ofReal (p₂ q.1 q.2)) (r, u) ∂(uniformCube m)) :=
        ((ENNReal.continuous_ofReal.measurable.comp hp₂_m).indicator hS).lintegral_prod_right'
      have hg₂_of_m : Measurable (fun r : Fin m → ℝ => ENNReal.ofReal (g₂ r)) :=
        ENNReal.continuous_ofReal.measurable.comp hg₂_m
      rw [← hμr_eq, lintegral_withDensity_eq_lintegral_mul (uniformCube m) hg₂_of_m hI_m]
      refine lintegral_congr fun r => ?_
      have hpu_m : Measurable (fun u : Fin m → ℝ =>
          S.indicator (fun q => ENNReal.ofReal (p₂ q.1 q.2)) (r, u)) :=
        ((ENNReal.continuous_ofReal.measurable.comp hp₂_m).indicator hS).comp
          (measurable_const.prodMk measurable_id)
      simp only [Pi.mul_apply]
      rw [← lintegral_const_mul _ hpu_m]
      refine lintegral_congr fun u => ?_
      by_cases hru : (r, u) ∈ S
      · simp only [Set.indicator, hru, ↓reduceIte, ENNReal.ofReal_mul (hg₂_pos r).le]
      · simp only [Set.indicator, hru, ↓reduceIte, mul_zero]
    -- Embed into `Site d → Y3`
    let embed3 : (Fin m → ℝ) × ((Fin m → ℝ) × (Fin m → ℝ)) → (Site d → Y3) := fun q x =>
      if hx : x ∈ Λ then
        (⟨idClamp (q.1 (eΛ ⟨x, hx⟩)), idClamp_mem_Icc _⟩,
         (⟨phi2Clamp (q.2.1 (eΛ ⟨x, hx⟩)), phi2Clamp_mem_Icc _⟩,
          ⟨phi2Clamp (q.2.2 (eΛ ⟨x, hx⟩)), phi2Clamp_mem_Icc _⟩))
      else (⟨0, Set.left_mem_Icc.mpr zero_le_one⟩,
        (⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩))
    have hembed3_cont : Continuous embed3 := by
      refine continuous_pi fun x => ?_
      by_cases hx : x ∈ Λ
      · simp only [embed3, hx, ↓reduceDIte]
        have hr_c : Continuous (fun q : (Fin m → ℝ) × ((Fin m → ℝ) × (Fin m → ℝ)) =>
            (⟨idClamp (q.1 (eΛ ⟨x, hx⟩)), idClamp_mem_Icc _⟩ : I01)) :=
          Continuous.subtype_mk (continuous_idClamp.comp ((continuous_apply (eΛ ⟨x, hx⟩)).comp continuous_fst)) _
        have ht1_c : Continuous (fun q : (Fin m → ℝ) × ((Fin m → ℝ) × (Fin m → ℝ)) =>
            (⟨phi2Clamp (q.2.1 (eΛ ⟨x, hx⟩)), phi2Clamp_mem_Icc _⟩ : I01)) :=
          Continuous.subtype_mk (continuous_phi2Clamp.comp ((continuous_apply (eΛ ⟨x, hx⟩)).comp
            (continuous_fst.comp continuous_snd))) _
        have ht2_c : Continuous (fun q : (Fin m → ℝ) × ((Fin m → ℝ) × (Fin m → ℝ)) =>
            (⟨phi2Clamp (q.2.2 (eΛ ⟨x, hx⟩)), phi2Clamp_mem_Icc _⟩ : I01)) :=
          Continuous.subtype_mk (continuous_phi2Clamp.comp ((continuous_apply (eΛ ⟨x, hx⟩)).comp
            (continuous_snd.comp continuous_snd))) _
        exact hr_c.prodMk (ht1_c.prodMk ht2_c)
      · simp only [embed3, hx, ↓reduceDIte]; exact continuous_const
    let ν : Measure (Site d → Y3) := π_ru.map embed3
    haveI hν_prob : IsProbabilityMeasure ν := isProb_map hembed3_cont.measurable
    have hproj_eq : ∀ (η : Measure (Config d 3))
        (P : Measure ((Fin m → ℝ) × (Fin m → ℝ)))
        (hP_map : P.map (fun q => (fun x : Λ => idClamp (q.1 (eΛ x)), fun x : Λ => phi2Clamp (q.2 (eΛ x)))) =
          η.map (fun ω => (fun x : Λ => (rtField ω).1 x.1, fun x : Λ => (rtField ω).2 x.1))),
        P.map (fun q (x : Λ) => ((⟨idClamp (q.1 (eΛ x)), idClamp_mem_Icc _⟩ : I01),
          (⟨phi2Clamp (q.2 (eΛ x)), phi2Clamp_mem_Icc _⟩ : I01))) =
          (η.map rtIcc).map (fun s (x : Λ) => s x.1) := by
      intro η P hP_map
      let f_q : (Fin m → ℝ) × (Fin m → ℝ) → (Λ → Z2) := fun q x =>
        (⟨idClamp (q.1 (eΛ x)), idClamp_mem_Icc _⟩, ⟨phi2Clamp (q.2 (eΛ x)), phi2Clamp_mem_Icc _⟩)
      let f_ω : Config d 3 → (Λ → Z2) := fun ω x => rtIcc ω x.1
      let valΛ : (Λ → Z2) → (Λ → ℝ) × (Λ → ℝ) := fun s =>
        (fun x => ((s x).1 : ℝ), fun x => ((s x).2 : ℝ))
      have hf_q_m : Measurable f_q :=
        (continuous_pi fun x : Λ =>
          (Continuous.subtype_mk (continuous_idClamp.comp ((continuous_apply (eΛ x)).comp continuous_fst)) _).prodMk
          (Continuous.subtype_mk (continuous_phi2Clamp.comp ((continuous_apply (eΛ x)).comp continuous_snd)) _)).measurable
      have hf_ω_m : Measurable f_ω :=
        (continuous_pi fun x : Λ => continuous_apply x.1).measurable.comp hrtIcc_m
      have hvalΛ_cont : Continuous valΛ :=
        (continuous_pi fun x : Λ => continuous_subtype_val.comp (continuous_fst.comp (continuous_apply x))).prodMk
          (continuous_pi fun x : Λ => continuous_subtype_val.comp (continuous_snd.comp (continuous_apply x)))
      have hvalΛ_inj : Function.Injective valΛ := by
        intro s₁ s₂ h
        ext x
        · exact congrFun (congrArg Prod.fst h) x
        · exact congrFun (congrArg Prod.snd h) x
      have hvalΛ_emb : MeasurableEmbedding valΛ :=
        (hvalΛ_cont.isClosedEmbedding hvalΛ_inj).measurableEmbedding
      rw [Measure.map_map (continuous_pi fun x : Λ => continuous_apply x.1).measurable hrtIcc_m]
      change P.map f_q = η.map f_ω
      have hval_eq : (P.map f_q).map valΛ = (η.map f_ω).map valΛ := by
        rw [Measure.map_map hvalΛ_cont.measurable hf_q_m, Measure.map_map hvalΛ_cont.measurable hf_ω_m]
        exact hP_map
      ext A hA
      have himg : valΛ ⁻¹' (valΛ '' A) = A := Set.preimage_image_eq A hvalΛ_inj
      have h1 := congrArg (fun μ : Measure ((Λ → ℝ) × (Λ → ℝ)) => μ (valΛ '' A)) hval_eq
      rw [Measure.map_apply hvalΛ_cont.measurable (hvalΛ_emb.measurableSet_image' hA),
        Measure.map_apply hvalΛ_cont.measurable (hvalΛ_emb.measurableSet_image' hA), himg] at h1
      exact h1
    have hν_m1 : ν.map (fun ω (x : Λ) => ((ω x.1).1, (ω x.1).2.1)) = μ₁.map (fun s (x : Λ) => s x.1) := by
      have hm1 : Measurable (fun ω : Site d → Y3 => fun x : Λ => ((ω x.1).1, (ω x.1).2.1)) :=
        (continuous_pi fun x : Λ =>
          (continuous_fst.comp (continuous_apply x.1)).prodMk
            (continuous_fst.comp (continuous_snd.comp (continuous_apply x.1)))).measurable
      rw [Measure.map_map hm1 hembed3_cont.measurable]
      have hcomp : (fun ω : Site d → Y3 => fun x : Λ => ((ω x.1).1, (ω x.1).2.1)) ∘ embed3 =
          (fun q : (Fin m → ℝ) × (Fin m → ℝ) => fun x : Λ =>
            ((⟨idClamp (q.1 (eΛ x)), idClamp_mem_Icc _⟩ : I01),
             (⟨phi2Clamp (q.2 (eΛ x)), phi2Clamp_mem_Icc _⟩ : I01))) ∘
            (fun q => (q.1, q.2.1)) := by
        funext q x; simp [embed3, x.2]
      have hf_q_m : Measurable (fun q : (Fin m → ℝ) × (Fin m → ℝ) => fun x : Λ =>
          ((⟨idClamp (q.1 (eΛ x)), idClamp_mem_Icc _⟩ : I01),
           (⟨phi2Clamp (q.2 (eΛ x)), phi2Clamp_mem_Icc _⟩ : I01))) :=
        (continuous_pi fun x : Λ =>
          (Continuous.subtype_mk (continuous_idClamp.comp ((continuous_apply (eΛ x)).comp continuous_fst)) _).prodMk
          (Continuous.subtype_mk (continuous_phi2Clamp.comp ((continuous_apply (eΛ x)).comp continuous_snd)) _)).measurable
      have hq1_m : Measurable (fun q : (Fin m → ℝ) × ((Fin m → ℝ) × (Fin m → ℝ)) => (q.1, q.2.1)) :=
        measurable_fst.prodMk (measurable_fst.comp measurable_snd)
      rw [hcomp, ← Measure.map_map hf_q_m hq1_m, hπru_m1]
      exact hproj_eq η₁ _ hrt₁_map
    have hν_m2 : ν.map (fun ω (x : Λ) => ((ω x.1).1, (ω x.1).2.2)) = μ₂.map (fun s (x : Λ) => s x.1) := by
      have hm2 : Measurable (fun ω : Site d → Y3 => fun x : Λ => ((ω x.1).1, (ω x.1).2.2)) :=
        (continuous_pi fun x : Λ =>
          (continuous_fst.comp (continuous_apply x.1)).prodMk
            (continuous_snd.comp (continuous_snd.comp (continuous_apply x.1)))).measurable
      rw [Measure.map_map hm2 hembed3_cont.measurable]
      have hcomp : (fun ω : Site d → Y3 => fun x : Λ => ((ω x.1).1, (ω x.1).2.2)) ∘ embed3 =
          (fun q : (Fin m → ℝ) × (Fin m → ℝ) => fun x : Λ =>
            ((⟨idClamp (q.1 (eΛ x)), idClamp_mem_Icc _⟩ : I01),
             (⟨phi2Clamp (q.2 (eΛ x)), phi2Clamp_mem_Icc _⟩ : I01))) ∘
            (fun q => (q.1, q.2.2)) := by
        funext q x; simp [embed3, x.2]
      have hf_q_m : Measurable (fun q : (Fin m → ℝ) × (Fin m → ℝ) => fun x : Λ =>
          ((⟨idClamp (q.1 (eΛ x)), idClamp_mem_Icc _⟩ : I01),
           (⟨phi2Clamp (q.2 (eΛ x)), phi2Clamp_mem_Icc _⟩ : I01))) :=
        (continuous_pi fun x : Λ =>
          (Continuous.subtype_mk (continuous_idClamp.comp ((continuous_apply (eΛ x)).comp continuous_fst)) _).prodMk
          (Continuous.subtype_mk (continuous_phi2Clamp.comp ((continuous_apply (eΛ x)).comp continuous_snd)) _)).measurable
      have hq2_m : Measurable (fun q : (Fin m → ℝ) × ((Fin m → ℝ) × (Fin m → ℝ)) => (q.1, q.2.2)) :=
        measurable_fst.prodMk (measurable_snd.comp measurable_snd)
      rw [hcomp, ← Measure.map_map hf_q_m hq2_m, hπru_m2]
      exact hproj_eq η₂ _ hrt₂_map
    refine ⟨ν, hν_prob, hν_m1, hν_m2, ?_⟩
    intro z hz C_z h0 hzC R_C hCR hRL a c ha0 ha1 hc hlb
    let Gz : (Site d → Y3) → ℝ := fun ω =>
      (∏ x ∈ C_z, ramp a (1 - ((ω x).1 : ℝ)) * ramp a (min ((ω x).2.1 : ℝ) ((ω x).2.2 : ℝ))) *
      max (((ω 0).2.1 : ℝ) - ((ω 0).2.2 : ℝ)) 0 *
      max (((ω z).2.2 : ℝ) - ((ω z).2.1 : ℝ)) 0
    have hGz_cont : Continuous Gz := by
      have h1 : Continuous (fun ω : Site d → Y3 =>
          ∏ x ∈ C_z, ramp a (1 - ((ω x).1 : ℝ)) * ramp a (min ((ω x).2.1 : ℝ) ((ω x).2.2 : ℝ))) :=
        continuous_finset_prod _ fun x _ =>
          ((continuous_ramp a).comp (continuous_const.sub
            (continuous_subtype_val.comp (continuous_fst.comp (continuous_apply x))))).mul
          ((continuous_ramp a).comp
            ((continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp (continuous_apply x)))).min
              (continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp (continuous_apply x))))))
      have h2 : Continuous (fun ω : Site d → Y3 => max (((ω 0).2.1 : ℝ) - ((ω 0).2.2 : ℝ)) 0) :=
        ((continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp (continuous_apply 0)))).sub
          (continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp (continuous_apply 0))))).max continuous_const
      have h3 : Continuous (fun ω : Site d → Y3 => max (((ω z).2.2 : ℝ) - ((ω z).2.1 : ℝ)) 0) :=
        ((continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp (continuous_apply z)))).sub
          (continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp (continuous_apply z))))).max continuous_const
      exact (h1.mul h2).mul h3
    have hGz_nn : ∀ ω, 0 ≤ Gz ω := fun ω =>
      mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => mul_nonneg (ramp_nonneg _ _) (ramp_nonneg _ _))
        (le_max_right _ _)) (le_max_right _ _)
    have hGz_le1 : ∀ ω, Gz ω ≤ 1 := fun ω => by
      have hp1 : ∏ x ∈ C_z, ramp a (1 - ((ω x).1 : ℝ)) * ramp a (min ((ω x).2.1 : ℝ) ((ω x).2.2 : ℝ)) ≤ 1 :=
        finset_prod_le_one_real C_z _ (fun _ _ => mul_nonneg (ramp_nonneg _ _) (ramp_nonneg _ _))
          (fun _ _ => by calc _ ≤ 1 * 1 := mul_le_mul (ramp_le_one _ _) (ramp_le_one _ _) (ramp_nonneg _ _) zero_le_one
            _ = 1 := one_mul 1)
      have hm1 : max (((ω 0).2.1 : ℝ) - ((ω 0).2.2 : ℝ)) 0 ≤ 1 :=
        max_le (by linarith [((ω 0).2.1).2.2, ((ω 0).2.2).2.1]) zero_le_one
      have hm2 : max (((ω z).2.2 : ℝ) - ((ω z).2.1 : ℝ)) 0 ≤ 1 :=
        max_le (by linarith [((ω z).2.2).2.2, ((ω z).2.1).2.1]) zero_le_one
      have h12 : (∏ x ∈ C_z, ramp a (1 - ((ω x).1 : ℝ)) * ramp a (min ((ω x).2.1 : ℝ) ((ω x).2.2 : ℝ))) *
          max (((ω 0).2.1 : ℝ) - ((ω 0).2.2 : ℝ)) 0 ≤ 1 := by
        calc _ ≤ 1 * 1 := mul_le_mul hp1 hm1 (le_max_right _ _) zero_le_one
          _ = 1 := one_mul 1
      dsimp only [Gz]
      calc _ ≤ 1 * 1 := mul_le_mul h12 hm2 (le_max_right _ _) zero_le_one
        _ = 1 := one_mul 1
    let S_sum : (Fin m → ℝ) × ((Fin m → ℝ) × (Fin m → ℝ)) → ℝ := fun q =>
      c * ∑ i ∈ box (d := d) (L - R_C), Gz (shiftY i (embed3 q))
    have hS_cont : Continuous S_sum :=
      continuous_const.mul (continuous_finset_sum _ fun i _ =>
        (hGz_cont.comp (continuous_shiftY i)).comp hembed3_cont)
    have hS_nn : ∀ q, 0 ≤ S_sum q := fun q =>
      mul_nonneg hc.le (Finset.sum_nonneg fun _ _ => hGz_nn _)
    have hS_bd : ∀ q, S_sum q ≤ c * ((box (d := d) (L - R_C)).card : ℝ) := fun q =>
      mul_le_mul_of_nonneg_left
        (calc ∑ i ∈ box (d := d) (L - R_C), Gz (shiftY i (embed3 q))
            ≤ ∑ _i ∈ box (d := d) (L - R_C), (1 : ℝ) := Finset.sum_le_sum fun _ _ => hGz_le1 _
          _ = ((box (d := d) (L - R_C)).card : ℝ) := by simp) hc.le
    -- For every `r`, bound `∫ w, S_sum (r, w) ∂(κ r) ≤ 8 * M`
    have hr_bound : ∀ r : Fin m → ℝ, ∫ w, S_sum (r, w) ∂(κ r) ≤ 8 * M := by
      intro r
      have hHr_r_m : Measurable (H_r r) :=
        (hHr_cont.comp (continuous_const.prodMk continuous_id)).measurable
      have hp₁_r_m : Measurable (p₁ r) := hp₁_m.comp (measurable_const.prodMk measurable_id)
      have hp₂_r_m : Measurable (p₂ r) := hp₂_m.comp (measurable_const.prodMk measurable_id)
      have h4M_nn : 0 ≤ 4 * M := by positivity
      have hkl_r : ∫ w, (H_r r (coordMax w) + H_r r (coordMin w) - H_r r w.1 - H_r r w.2) ∂(κ r) ≤ 8 * M := by
        have hp₁_bd' : ∀ u, Real.exp (-(4 * M)) * (Real.exp (H_r r u) / Z_u r) ≤ p₁ r u ∧
            p₁ r u ≤ Real.exp (4 * M) * (Real.exp (H_r r u) / Z_u r) := by simpa [neg_mul] using hp₁_bd r
        have hp₂_bd' : ∀ u, Real.exp (-(4 * M)) * (Real.exp (H_r r u) / Z_u r) ≤ p₂ r u ∧
            p₂ r u ≤ Real.exp (4 * M) * (Real.exp (H_r r u) / Z_u r) := by simpa [neg_mul] using hp₂_bd r
        have h := kl_supermod_bound m (H_r r) hHr_r_m B (hHr_bd r) (p₁ r) (p₂ r) hp₁_r_m hp₂_r_m
          (4 * M) h4M_nn (hp₁_prob r) (hp₂_prob r) ⟨hp₁_bd', hp₂_bd'⟩ (κ r) (hκ_fst r) (hκ_snd r) (hκ_sort r)
        linarith
      have hae_w1 : ∀ᵐ w ∂(κ r), ∀ k : Fin m, 0 < w.1 k ∧ w.1 k < 1 := by
        set Bad : Set (Fin m → ℝ) := {u | ¬ ∀ k : Fin m, 0 < u k ∧ u k < 1}
        have hBad : MeasurableSet Bad := measurableSet_not_Ioo_cube m
        rw [ae_iff]
        change (κ r) (Prod.fst ⁻¹' Bad) = 0
        rw [← Measure.map_apply measurable_fst hBad, hκ_fst r]
        exact withDensity_absolutelyContinuous _ _ (ae_iff.mp (uniformCube_ae_Ioo m))
      have hae_w2 : ∀ᵐ w ∂(κ r), ∀ k : Fin m, 0 < w.2 k ∧ w.2 k < 1 := by
        set Bad : Set (Fin m → ℝ) := {u | ¬ ∀ k : Fin m, 0 < u k ∧ u k < 1}
        have hBad : MeasurableSet Bad := measurableSet_not_Ioo_cube m
        rw [ae_iff]
        change (κ r) (Prod.snd ⁻¹' Bad) = 0
        rw [← Measure.map_apply measurable_snd hBad, hκ_snd r]
        exact withDensity_absolutelyContinuous _ _ (ae_iff.mp (uniformCube_ae_Ioo m))
      have hpt_ae : ∀ᵐ w ∂(κ r),
          S_sum (r, w) ≤ H_r r (coordMax w) + H_r r (coordMin w) - H_r r w.1 - H_r r w.2 := by
        filter_upwards [hae_w1, hae_w2] with w hw1 hw2
        let K := radialCoupling β Λ (fun x => r (eΛ x))
        let R : Λ → ℝ := fun x => phi2Clamp (w.1 (eΛ x))
        let T : Λ → ℝ := fun x => phi2Clamp (w.2 (eΛ x))
        have hR : ∀ x : Λ, 0 < R x ∧ R x < 1 := fun x => phi2Clamp_Ioo (hw1 (eΛ x)).1 (hw1 (eΛ x)).2
        have hT : ∀ x : Λ, 0 < T x ∧ T x < 1 := fun x => phi2Clamp_Ioo (hw2 (eΛ x)).1 (hw2 (eΛ x)).2
        have hmax_eq : (fun x : Λ => phi2Clamp (coordMax w (eΛ x))) = fun x : Λ => max (R x) (T x) := by
          funext x; exact monotone_phi2Clamp.map_max
        have hmin_eq : (fun x : Λ => phi2Clamp (coordMin w (eΛ x))) = fun x : Λ => min (R x) (T x) := by
          funext x; exact monotone_phi2Clamp.map_min
        have hlb_w := hlb K (fun e => (radialCoupling_bounds hβ.le Λ _ e).1)
          (fun e => (radialCoupling_bounds hβ.le Λ _ e).2) R T hR hT
        have hH_rew : H_r r (coordMax w) + H_r r (coordMin w) - H_r r w.1 - H_r r w.2 =
            ampFreeLogZ 2 Λ K (fun x => max (R x) (T x)) +
            ampFreeLogZ 2 Λ K (fun x => min (R x) (T x)) -
            ampFreeLogZ 2 Λ K R -
            ampFreeLogZ 2 Λ K T := by
          simp only [H_r, K, hmax_eq, hmin_eq, R, T]
        rw [hH_rew]
        refine le_trans ?_ hlb_w
        refine mul_le_mul_of_nonneg_left ?_ hc.le
        refine Finset.sum_le_sum_of_subset_of_nonneg (box_subset_of_le (Nat.sub_le L R_C))
          (fun i _ _ => by
            split_ifs
            · exact mul_nonneg (le_max_right _ _) (le_max_right _ _)
            · exact le_rfl) |> le_trans ?_
        refine Finset.sum_le_sum fun i hi => ?_
        have hiC : ∀ x ∈ C_z, i + x ∈ Λ := fun x hx => add_mem_box_of_sub hRL hi (hCR hx)
        by_cases hgood_rt : (∀ (x : Site d) (hx : x ∈ C_z), a ≤ 1 - idClamp (r (eΛ ⟨i + x, hiC x hx⟩))) ∧
            (∀ (x : Site d) (hx : x ∈ C_z), a ≤ min (R ⟨i + x, hiC x hx⟩) (T ⟨i + x, hiC x hx⟩))
        · have hK_good : ∀ e ∈ internalEdges (C_z.image (fun x => i + x)), β * a ≤ K e := by
            intro e he
            simp only [internalEdges, touchingEdges, Finset.mem_filter, Finset.mem_biUnion,
              Finset.mem_image] at he
            rcases he with ⟨⟨u, ⟨xu, hxu, rfl⟩, v, _, rfl⟩, hall⟩
            rcases hall v (Sym2.mem_mk_right _ _) with ⟨xv, hxv, rfl⟩
            exact radialCoupling_ge_of_one_sub_ge hβ.le ha0.le Λ (fun x => r (eΛ x))
              (hiC xu hxu) (hiC xv hxv) (hgood_rt.1 xu hxu) (hgood_rt.1 xv hxv)
          have hgood : ∃ (hiC' : ∀ x ∈ C_z, i + x ∈ Λ),
              (∀ e ∈ internalEdges (C_z.image (fun x => i + x)), β * a ≤ K e) ∧
              (∀ (x : Site d) (hx : x ∈ C_z), a ≤ min (R ⟨i + x, hiC' x hx⟩) (T ⟨i + x, hiC' x hx⟩)) :=
            ⟨hiC, hK_good, hgood_rt.2⟩
          rw [dif_pos hgood]
          have hprod_le : ∏ x ∈ C_z, ramp a (1 - ((shiftY i (embed3 (r, w)) x).1 : ℝ)) *
              ramp a (min ((shiftY i (embed3 (r, w)) x).2.1 : ℝ) ((shiftY i (embed3 (r, w)) x).2.2 : ℝ)) ≤ 1 :=
            finset_prod_le_one_real C_z _ (fun _ _ => mul_nonneg (ramp_nonneg _ _) (ramp_nonneg _ _))
              (fun _ _ => by calc _ ≤ 1 * 1 := mul_le_mul (ramp_le_one _ _) (ramp_le_one _ _) (ramp_nonneg _ _) zero_le_one
                _ = 1 := one_mul 1)
          have h0_mem : i ∈ Λ := by simpa using hiC 0 h0
          have hz_mem : i + z ∈ Λ := hiC z hzC
          have hv01 : ((shiftY i (embed3 (r, w)) 0).2.1 : ℝ) = R ⟨i, h0_mem⟩ := by
            simp [shiftY, embed3, h0_mem, R]
          have hv02 : ((shiftY i (embed3 (r, w)) 0).2.2 : ℝ) = T ⟨i, h0_mem⟩ := by
            simp [shiftY, embed3, h0_mem, T]
          have hvz1 : ((shiftY i (embed3 (r, w)) z).2.1 : ℝ) = R ⟨i + z, hz_mem⟩ := by
            simp [shiftY, embed3, hz_mem, add_comm z i, R]
          have hvz2 : ((shiftY i (embed3 (r, w)) z).2.2 : ℝ) = T ⟨i + z, hz_mem⟩ := by
            simp [shiftY, embed3, hz_mem, add_comm z i, T]
          dsimp only [Gz]
          rw [hv01, hv02, hvz1, hvz2, mul_assoc]
          calc _ ≤ 1 * (max (R ⟨i, h0_mem⟩ - T ⟨i, h0_mem⟩) 0 * max (T ⟨i + z, hz_mem⟩ - R ⟨i + z, hz_mem⟩) 0) :=
                mul_le_mul_of_nonneg_right hprod_le (mul_nonneg (le_max_right _ _) (le_max_right _ _))
            _ = max (R ⟨i, h0_mem⟩ - T ⟨i, h0_mem⟩) 0 * max (T ⟨i + z, hz_mem⟩ - R ⟨i + z, hz_mem⟩) 0 := one_mul _
        · rw [not_and_or] at hgood_rt
          have hprod0 : ∏ x ∈ C_z, ramp a (1 - ((shiftY i (embed3 (r, w)) x).1 : ℝ)) *
              ramp a (min ((shiftY i (embed3 (r, w)) x).2.1 : ℝ) ((shiftY i (embed3 (r, w)) x).2.2 : ℝ)) = 0 := by
            rcases hgood_rt with hr_bad | ht_bad
            · push_neg at hr_bad
              rcases hr_bad with ⟨x0, hx0, hlt⟩
              refine Finset.prod_eq_zero hx0 ?_
              have hmem : x0 + i ∈ Λ := by rw [add_comm]; exact hiC x0 hx0
              have hvr : ((shiftY i (embed3 (r, w)) x0).1 : ℝ) = idClamp (r (eΛ ⟨i + x0, hiC x0 hx0⟩)) := by
                dsimp only [shiftY, embed3]; rw [dif_pos hmem]
                exact congrArg (fun v : Λ => idClamp (r (eΛ v))) (Subtype.ext (add_comm x0 i))
              rw [hvr, ramp_eq_zero_of_le ha0 hlt.le, zero_mul]
            · push_neg at ht_bad
              rcases ht_bad with ⟨x0, hx0, hlt⟩
              refine Finset.prod_eq_zero hx0 ?_
              have hmem : x0 + i ∈ Λ := by rw [add_comm]; exact hiC x0 hx0
              have hv1 : ((shiftY i (embed3 (r, w)) x0).2.1 : ℝ) = R ⟨i + x0, hiC x0 hx0⟩ := by
                dsimp only [shiftY, embed3, R]; rw [dif_pos hmem]
                exact congrArg (fun v : Λ => phi2Clamp (w.1 (eΛ v))) (Subtype.ext (add_comm x0 i))
              have hv2 : ((shiftY i (embed3 (r, w)) x0).2.2 : ℝ) = T ⟨i + x0, hiC x0 hx0⟩ := by
                dsimp only [shiftY, embed3, T]; rw [dif_pos hmem]
                exact congrArg (fun v : Λ => phi2Clamp (w.2 (eΛ v))) (Subtype.ext (add_comm x0 i))
              rw [hv1, hv2, ramp_eq_zero_of_le ha0 hlt.le, mul_zero]
          have hGz0 : Gz (shiftY i (embed3 (r, w))) = 0 := by simp [Gz, hprod0]
          rw [hGz0]
          split_ifs
          · exact mul_nonneg (le_max_right _ _) (le_max_right _ _)
          · exact le_rfl
      have hmin_m : Measurable (coordMin (m := m)) :=
        measurable_pi_iff.mpr fun i =>
          ((measurable_pi_apply i).comp measurable_fst).min ((measurable_pi_apply i).comp measurable_snd)
      have hmax_m : Measurable (coordMax (m := m)) :=
        measurable_pi_iff.mpr fun i =>
          ((measurable_pi_apply i).comp measurable_fst).max ((measurable_pi_apply i).comp measurable_snd)
      have hint_H : Integrable (fun w => H_r r (coordMax w) + H_r r (coordMin w) - H_r r w.1 - H_r r w.2) (κ r) := by
        have h1 : Integrable (fun w => H_r r (coordMax w)) (κ r) :=
          Integrable.of_bound (hHr_r_m.comp hmax_m).aestronglyMeasurable B
            (Filter.Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hHr_bd r _)
        have h2 : Integrable (fun w => H_r r (coordMin w)) (κ r) :=
          Integrable.of_bound (hHr_r_m.comp hmin_m).aestronglyMeasurable B
            (Filter.Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hHr_bd r _)
        have h3 : Integrable (fun w : (Fin m → ℝ) × (Fin m → ℝ) => H_r r w.1) (κ r) :=
          Integrable.of_bound (hHr_r_m.comp measurable_fst).aestronglyMeasurable B
            (Filter.Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hHr_bd r _)
        have h4 : Integrable (fun w : (Fin m → ℝ) × (Fin m → ℝ) => H_r r w.2) (κ r) :=
          Integrable.of_bound (hHr_r_m.comp measurable_snd).aestronglyMeasurable B
            (Filter.Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hHr_bd r _)
        exact ((h1.add h2).sub h3).sub h4
      have hint_S : Integrable (fun w => S_sum (r, w)) (κ r) :=
        Integrable.of_bound (hS_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
          (c * ((box (d := d) (L - R_C)).card : ℝ)) (Filter.Eventually.of_forall fun w => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hS_nn (r, w))]; exact hS_bd (r, w))
      exact le_trans (integral_mono_ae hint_S hint_H hpt_ae) hkl_r
    -- Integrate `hr_bound` over `μ_r` via `Measure.lintegral_compProd`
    have hint_S_ru : Integrable S_sum π_ru :=
      Integrable.of_bound hS_cont.aestronglyMeasurable (c * ((box (d := d) (L - R_C)).card : ℝ))
        (Filter.Eventually.of_forall fun q => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hS_nn q)]; exact hS_bd q)
    have hS_int_le : ∫ q, S_sum q ∂π_ru ≤ 8 * M := by
      have hS_of_m : Measurable (fun q => ENNReal.ofReal (S_sum q)) :=
        ENNReal.continuous_ofReal.measurable.comp hS_cont.measurable
      have hof_le : ENNReal.ofReal (∫ q, S_sum q ∂π_ru) ≤ ENNReal.ofReal (8 * M) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_S_ru (Filter.Eventually.of_forall hS_nn)]
        change ∫⁻ q, ENNReal.ofReal (S_sum q) ∂(Measure.compProd μ_r κ) ≤ ENNReal.ofReal (8 * M)
        rw [Measure.lintegral_compProd hS_of_m]
        calc ∫⁻ r, ∫⁻ w, ENNReal.ofReal (S_sum (r, w)) ∂(κ r) ∂μ_r
            ≤ ∫⁻ _r, ENNReal.ofReal (8 * M) ∂μ_r := lintegral_mono fun r => by
              have hint_Sr : Integrable (fun w => S_sum (r, w)) (κ r) :=
                Integrable.of_bound (hS_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
                  (c * ((box (d := d) (L - R_C)).card : ℝ)) (Filter.Eventually.of_forall fun w => by
                    rw [Real.norm_eq_abs, abs_of_nonneg (hS_nn (r, w))]; exact hS_bd (r, w))
              rw [← ofReal_integral_eq_lintegral_ofReal hint_Sr
                (Filter.Eventually.of_forall fun w => hS_nn (r, w))]
              exact ENNReal.ofReal_le_ofReal (hr_bound r)
          _ = ENNReal.ofReal (8 * M) := by simp
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hof_le
      rw [ENNReal.toReal_ofReal (integral_nonneg hS_nn), ENNReal.toReal_ofReal (by positivity)] at hto
      exact hto
    have hint_Gz : ∀ i ∈ box (d := d) (L - R_C), Integrable (fun q => Gz (shiftY i (embed3 q))) π_ru := by
      intro i _
      refine Integrable.of_bound ((hGz_cont.comp (continuous_shiftY i)).comp hembed3_cont).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun q => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hGz_nn _)]; exact hGz_le1 _)
    have hmap_sum : ∑ i ∈ box (d := d) (L - R_C), ∫ ω, Gz (shiftY i ω) ∂ν =
        ∑ i ∈ box (d := d) (L - R_C), ∫ q, Gz (shiftY i (embed3 q)) ∂π_ru :=
      Finset.sum_congr rfl fun i _ =>
        integral_map hembed3_cont.measurable.aemeasurable (hGz_cont.comp (continuous_shiftY i)).aestronglyMeasurable
    rw [le_div_iff₀ hc, mul_comm, hmap_sum, ← integral_finset_sum _ hint_Gz, ← integral_const_mul]
    exact hS_int_le
  choose νL hνL_prob hνL_m1 hνL_m2 hνL_nc using hex_box
  let μs : ℕ → ProbabilityMeasure (Site d → Y3) := fun L =>
    ⟨cesaroBox L (νL L), @cesaroBox_isProbabilityMeasure d Y3 _ L (νL L) (hνL_prob L)⟩
  obtain ⟨πP, _, hπcl⟩ := isCompact_univ.exists_mapClusterPt (f := atTop) (u := μs) (by simp)
  let πY : Measure (Site d → Y3) := (πP : Measure (Site d → Y3))
  haveI : IsProbabilityMeasure πY := πP.prop
  have hcont_int : ∀ (φ : (Site d → Y3) → ℝ), Continuous φ →
      Continuous (fun ρ : ProbabilityMeasure (Site d → Y3) => ∫ ω, φ ω ∂(ρ : Measure (Site d → Y3))) := by
    intro φ hφ
    let bcf : BoundedContinuousFunction (Site d → Y3) ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨φ, hφ⟩
    simpa [bcf] using ProbabilityMeasure.continuous_integral_boundedContinuousFunction bcf
  have hcl_eq : ∀ (Φ : ProbabilityMeasure (Site d → Y3) → ℝ) (c : ℝ),
      Continuous Φ → Tendsto (Φ ∘ μs) atTop (nhds c) → Φ πP = c := by
    intro Φ c hΦ ht
    have hcl : ClusterPt (Φ πP) (map (Φ ∘ μs) atTop) :=
      hπcl.map hΦ.continuousAt tendsto_map
    exact eq_of_nhds_neBot (hcl.mono ht)
  -- 1. Stationarity of `πY`
  have hπY_stat : ∀ z : Site d, πY.map (shiftY z) = πY := by
    intro z
    haveI : IsProbabilityMeasure (πY.map (shiftY z)) := isProb_map (continuous_shiftY z).measurable
    refine measure_eq_of_cylinder_eq_site (πY.map (shiftY z)) πY fun Λ f hf => ?_
    have hg_cont : Continuous (fun ω : Site d → Y3 => f (Λ.restrict ω)) :=
      hf.comp (continuous_pi fun x : Λ => continuous_apply x.1)
    have hgs_cont : Continuous (fun ω : Site d → Y3 => f (Λ.restrict (shiftY z ω))) :=
      hg_cont.comp (continuous_shiftY z)
    rw [integral_map (continuous_shiftY z).measurable.aemeasurable hg_cont.aestronglyMeasurable]
    obtain ⟨B0, hB0⟩ := isCompact_univ.exists_bound_of_continuousOn hg_cont.continuousOn
    set B : ℝ := max B0 0
    have hB_nn : 0 ≤ B := le_max_right _ _
    have hB_bd : ∀ ω : Site d → Y3, |f (Λ.restrict ω)| ≤ B := fun ω => by
      have h := hB0 ω (Set.mem_univ ω)
      rw [Real.norm_eq_abs] at h
      exact le_trans h (le_max_left _ _)
    obtain ⟨Rz, hRz⟩ := finset_subset_box ({z} : Finset (Site d))
    have hzR : z ∈ box (d := d) Rz := hRz (Finset.mem_singleton_self z)
    let Φ : ProbabilityMeasure (Site d → Y3) → ℝ := fun ρ =>
      (∫ ω, f (Λ.restrict (shiftY z ω)) ∂(ρ : Measure (Site d → Y3))) -
      (∫ ω, f (Λ.restrict ω) ∂(ρ : Measure (Site d → Y3)))
    have hΦ_cont : Continuous Φ := (hcont_int _ hgs_cont).sub (hcont_int _ hg_cont)
    have hΦ_tends : Tendsto (Φ ∘ μs) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hupper : Tendsto (fun L : ℕ => (2 * B) *
          ((((box (d := d) L).card - (box (d := d) (L - Rz)).card : ℕ) : ℝ) /
            ((box (d := d) L).card : ℝ))) atTop (nhds 0) := by
        simpa using (tendsto_box_shell_ratio d Rz).const_mul (2 * B)
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hupper
      filter_upwards [Filter.eventually_ge_atTop Rz] with L hRL
      haveI : IsProbabilityMeasure (νL L) := hνL_prob L
      rw [Function.comp_apply, Real.norm_eq_abs]
      exact cesaroBox_shift_diff_bound L Rz hRL (νL L) z hzR _ hg_cont B hB_nn hB_bd
    have h0 := hcl_eq Φ 0 hΦ_cont hΦ_tends
    exact sub_eq_zero.mp h0
  -- 2. Marginals of `πY`
  let pY1 : Y3 → Z2 := fun q => (q.1, q.2.1)
  let pY2 : Y3 → Z2 := fun q => (q.1, q.2.2)
  have hpY1_cont : Continuous pY1 := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hpY2_cont : Continuous pY2 := continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have hπY_m1 : πY.map (fun ω x => pY1 (ω x)) = μ₁ := by
    have hm : Measurable (fun ω : Site d → Y3 => fun x : Site d => pY1 (ω x)) :=
      (continuous_pi fun x => hpY1_cont.comp (continuous_apply x)).measurable
    haveI : IsProbabilityMeasure (πY.map (fun ω x => pY1 (ω x))) := isProb_map hm
    refine measure_eq_of_cylinder_eq_site _ μ₁ fun Λ f hf => ?_
    have hf_cont : Continuous (fun s : Site d → Z2 => f (Λ.restrict s)) :=
      hf.comp (continuous_pi fun x : Λ => continuous_apply x.1)
    have hfp_cont : Continuous (fun ω : Site d → Y3 => f (fun x : Λ => pY1 (ω x.1))) :=
      hf.comp (continuous_pi fun x : Λ => hpY1_cont.comp (continuous_apply x.1))
    rw [integral_map hm.aemeasurable hf_cont.aestronglyMeasurable]
    obtain ⟨B0, hB0⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
    set B : ℝ := max B0 0
    have hB_nn : 0 ≤ B := le_max_right _ _
    have hB_bd : ∀ u, |f u| ≤ B := fun u => by
      have h := hB0 u (Set.mem_univ u)
      rw [Real.norm_eq_abs] at h
      exact le_trans h (le_max_left _ _)
    obtain ⟨R, hR⟩ := finset_subset_box Λ
    let Φ : ProbabilityMeasure (Site d → Y3) → ℝ := fun ρ =>
      (∫ ω, f (fun x : Λ => pY1 (ω x.1)) ∂(ρ : Measure (Site d → Y3))) - (∫ s, f (Λ.restrict s) ∂μ₁)
    have hΦ_cont : Continuous Φ := (hcont_int _ hfp_cont).sub continuous_const
    have hΦ_tends : Tendsto (Φ ∘ μs) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hupper : Tendsto (fun L : ℕ => (2 * B) *
          ((((box (d := d) L).card - (box (d := d) (L - R)).card : ℕ) : ℝ) /
            ((box (d := d) L).card : ℝ))) atTop (nhds 0) := by
        simpa using (tendsto_box_shell_ratio d R).const_mul (2 * B)
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hupper
      filter_upwards [Filter.eventually_ge_atTop R] with L hRL
      haveI : IsProbabilityMeasure (νL L) := hνL_prob L
      rw [Function.comp_apply, Real.norm_eq_abs]
      exact cesaroBox_marginal_diff_bound L R hRL pY1 hpY1_cont (νL L) μ₁
        hμ₁_stat (hνL_m1 L) Λ hR f hf B hB_nn hB_bd
    have h0 := hcl_eq Φ 0 hΦ_cont hΦ_tends
    exact sub_eq_zero.mp h0
  have hπY_m2 : πY.map (fun ω x => pY2 (ω x)) = μ₂ := by
    have hm : Measurable (fun ω : Site d → Y3 => fun x : Site d => pY2 (ω x)) :=
      (continuous_pi fun x => hpY2_cont.comp (continuous_apply x)).measurable
    haveI : IsProbabilityMeasure (πY.map (fun ω x => pY2 (ω x))) := isProb_map hm
    refine measure_eq_of_cylinder_eq_site _ μ₂ fun Λ f hf => ?_
    have hf_cont : Continuous (fun s : Site d → Z2 => f (Λ.restrict s)) :=
      hf.comp (continuous_pi fun x : Λ => continuous_apply x.1)
    have hfp_cont : Continuous (fun ω : Site d → Y3 => f (fun x : Λ => pY2 (ω x.1))) :=
      hf.comp (continuous_pi fun x : Λ => hpY2_cont.comp (continuous_apply x.1))
    rw [integral_map hm.aemeasurable hf_cont.aestronglyMeasurable]
    obtain ⟨B0, hB0⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
    set B : ℝ := max B0 0
    have hB_nn : 0 ≤ B := le_max_right _ _
    have hB_bd : ∀ u, |f u| ≤ B := fun u => by
      have h := hB0 u (Set.mem_univ u)
      rw [Real.norm_eq_abs] at h
      exact le_trans h (le_max_left _ _)
    obtain ⟨R, hR⟩ := finset_subset_box Λ
    let Φ : ProbabilityMeasure (Site d → Y3) → ℝ := fun ρ =>
      (∫ ω, f (fun x : Λ => pY2 (ω x.1)) ∂(ρ : Measure (Site d → Y3))) - (∫ s, f (Λ.restrict s) ∂μ₂)
    have hΦ_cont : Continuous Φ := (hcont_int _ hfp_cont).sub continuous_const
    have hΦ_tends : Tendsto (Φ ∘ μs) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hupper : Tendsto (fun L : ℕ => (2 * B) *
          ((((box (d := d) L).card - (box (d := d) (L - R)).card : ℕ) : ℝ) /
            ((box (d := d) L).card : ℝ))) atTop (nhds 0) := by
        simpa using (tendsto_box_shell_ratio d R).const_mul (2 * B)
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hupper
      filter_upwards [Filter.eventually_ge_atTop R] with L hRL
      haveI : IsProbabilityMeasure (νL L) := hνL_prob L
      rw [Function.comp_apply, Real.norm_eq_abs]
      exact cesaroBox_marginal_diff_bound L R hRL pY2 hpY2_cont (νL L) μ₂
        hμ₂_stat (hνL_m2 L) Λ hR f hf B hB_nn hB_bd
    have h0 := hcl_eq Φ 0 hΦ_cont hΦ_tends
    exact sub_eq_zero.mp h0
  -- 3. Strict interior a.e. and no-crossing on `πY`
  have hπY_int1 : ∀ᵐ ω ∂πY, ∀ x : Site d, ((ω x).1 : ℝ) < 1 ∧ 0 < ((ω x).2.1 : ℝ) := by
    refine ae_all_iff.mpr fun x => ?_
    set S : Set (Site d → Z2) := {s | ¬ (((s x).1 : ℝ) < 1 ∧ 0 < ((s x).2 : ℝ))}
    have hmx1 : Measurable (fun s : Site d → Z2 => ((s x).1 : ℝ)) :=
      continuous_subtype_val.measurable.comp (measurable_fst.comp (measurable_pi_apply x))
    have hmx2 : Measurable (fun s : Site d → Z2 => ((s x).2 : ℝ)) :=
      continuous_subtype_val.measurable.comp (measurable_snd.comp (measurable_pi_apply x))
    have hS : MeasurableSet S :=
      ((measurableSet_lt hmx1 measurable_const).inter (measurableSet_lt measurable_const hmx2)).compl
    have hm1 : Measurable (fun ω : Site d → Y3 => fun y : Site d => pY1 (ω y)) :=
      (continuous_pi fun y => hpY1_cont.comp (continuous_apply y)).measurable
    rw [ae_iff]
    change πY ((fun ω : Site d → Y3 => fun y : Site d => pY1 (ω y)) ⁻¹' S) = 0
    rw [← Measure.map_apply hm1 hS, hπY_m1, Measure.map_apply hrtIcc_m hS]
    refine measure_mono_null ?_ (ae_iff.mp (rtField_ae_Ioo hβ.le η₁ hG₁ x))
    intro ω hω ⟨⟨_, hr1⟩, ⟨ht0, _⟩⟩; exact hω ⟨hr1, ht0⟩
  have hπY_int2 : ∀ᵐ ω ∂πY, ∀ x : Site d, 0 < ((ω x).2.2 : ℝ) := by
    refine ae_all_iff.mpr fun x => ?_
    set S : Set (Site d → Z2) := {s | ¬ (0 < ((s x).2 : ℝ))}
    have hmx2 : Measurable (fun s : Site d → Z2 => ((s x).2 : ℝ)) :=
      continuous_subtype_val.measurable.comp (measurable_snd.comp (measurable_pi_apply x))
    have hS : MeasurableSet S := (measurableSet_lt measurable_const hmx2).compl
    have hm2 : Measurable (fun ω : Site d → Y3 => fun y : Site d => pY2 (ω y)) :=
      (continuous_pi fun y => hpY2_cont.comp (continuous_apply y)).measurable
    rw [ae_iff]
    change πY ((fun ω : Site d → Y3 => fun y : Site d => pY2 (ω y)) ⁻¹' S) = 0
    rw [← Measure.map_apply hm2 hS, hπY_m2, Measure.map_apply hrtIcc_m hS]
    refine measure_mono_null ?_ (ae_iff.mp (rtField_ae_Ioo hβ.le η₂ hG₂ x))
    intro ω hω ⟨_, ⟨ht0, _⟩⟩; exact hω ht0
  have hπY_nc : ∀ z : Site d, z ≠ 0 →
      ∀ᵐ ω ∂πY, max (((ω 0).2.1 : ℝ) - ((ω 0).2.2 : ℝ)) 0 *
        max (((ω z).2.2 : ℝ) - ((ω z).2.1 : ℝ)) 0 = 0 := by
    intro z hz
    rcases strictInteraction_supermod_lower_bound d 2 (by omega) (Or.inl rfl) z hz with
      ⟨C_z, h0, hzC, hlb_all⟩
    obtain ⟨R_C, hCR⟩ := finset_subset_box C_z
    have hzero_k : ∀ k : ℕ,
        let a : ℝ := ((k : ℝ) + 3)⁻¹
        ∀ᵐ ω ∂πY, (∏ x ∈ C_z, ramp a (1 - ((ω x).1 : ℝ)) *
            ramp a (min ((ω x).2.1 : ℝ) ((ω x).2.2 : ℝ))) *
          max (((ω 0).2.1 : ℝ) - ((ω 0).2.2 : ℝ)) 0 *
          max (((ω z).2.2 : ℝ) - ((ω z).2.1 : ℝ)) 0 = 0 := by
      intro k a
      have ha0 : 0 < a := by positivity
      have ha1 : a < 1 := by dsimp only [a]; rw [inv_lt_one_iff₀]; right; linarith
      rcases hlb_all a (β * a) β ha0 ha1 (mul_pos hβ ha0) (by nlinarith) with ⟨c, hc, hlb_c⟩
      let Gz : (Site d → Y3) → ℝ := fun ω =>
        (∏ x ∈ C_z, ramp a (1 - ((ω x).1 : ℝ)) * ramp a (min ((ω x).2.1 : ℝ) ((ω x).2.2 : ℝ))) *
        max (((ω 0).2.1 : ℝ) - ((ω 0).2.2 : ℝ)) 0 *
        max (((ω z).2.2 : ℝ) - ((ω z).2.1 : ℝ)) 0
      have hGz_cont : Continuous Gz := by
        have h1 : Continuous (fun ω : Site d → Y3 =>
            ∏ x ∈ C_z, ramp a (1 - ((ω x).1 : ℝ)) * ramp a (min ((ω x).2.1 : ℝ) ((ω x).2.2 : ℝ))) :=
          continuous_finset_prod _ fun x _ =>
            ((continuous_ramp a).comp (continuous_const.sub
              (continuous_subtype_val.comp (continuous_fst.comp (continuous_apply x))))).mul
            ((continuous_ramp a).comp
              ((continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp (continuous_apply x)))).min
                (continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp (continuous_apply x))))))
        have h2 : Continuous (fun ω : Site d → Y3 => max (((ω 0).2.1 : ℝ) - ((ω 0).2.2 : ℝ)) 0) :=
          ((continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp (continuous_apply 0)))).sub
            (continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp (continuous_apply 0))))).max continuous_const
        have h3 : Continuous (fun ω : Site d → Y3 => max (((ω z).2.2 : ℝ) - ((ω z).2.1 : ℝ)) 0) :=
          ((continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp (continuous_apply z)))).sub
            (continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp (continuous_apply z))))).max continuous_const
        exact (h1.mul h2).mul h3
      have hGz_nn : ∀ ω, 0 ≤ Gz ω := fun ω =>
        mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => mul_nonneg (ramp_nonneg _ _) (ramp_nonneg _ _))
          (le_max_right _ _)) (le_max_right _ _)
      have hGz_le1 : ∀ ω, Gz ω ≤ 1 := fun ω => by
        have hp1 : ∏ x ∈ C_z, ramp a (1 - ((ω x).1 : ℝ)) * ramp a (min ((ω x).2.1 : ℝ) ((ω x).2.2 : ℝ)) ≤ 1 :=
          finset_prod_le_one_real C_z _ (fun _ _ => mul_nonneg (ramp_nonneg _ _) (ramp_nonneg _ _))
            (fun _ _ => by calc _ ≤ 1 * 1 := mul_le_mul (ramp_le_one _ _) (ramp_le_one _ _) (ramp_nonneg _ _) zero_le_one
              _ = 1 := one_mul 1)
        have hm1 : max (((ω 0).2.1 : ℝ) - ((ω 0).2.2 : ℝ)) 0 ≤ 1 :=
          max_le (by linarith [((ω 0).2.1).2.2, ((ω 0).2.2).2.1]) zero_le_one
        have hm2 : max (((ω z).2.2 : ℝ) - ((ω z).2.1 : ℝ)) 0 ≤ 1 :=
          max_le (by linarith [((ω z).2.2).2.2, ((ω z).2.1).2.1]) zero_le_one
        have h12 : (∏ x ∈ C_z, ramp a (1 - ((ω x).1 : ℝ)) * ramp a (min ((ω x).2.1 : ℝ) ((ω x).2.2 : ℝ))) *
            max (((ω 0).2.1 : ℝ) - ((ω 0).2.2 : ℝ)) 0 ≤ 1 := by
          calc _ ≤ 1 * 1 := mul_le_mul hp1 hm1 (le_max_right _ _) zero_le_one
            _ = 1 := one_mul 1
        dsimp only [Gz]
        calc _ ≤ 1 * 1 := mul_le_mul h12 hm2 (le_max_right _ _) zero_le_one
          _ = 1 := one_mul 1
      let Φ : ProbabilityMeasure (Site d → Y3) → ℝ := fun ρ =>
        ∫ ω, Gz ω ∂(ρ : Measure (Site d → Y3))
      have hΦ_cont : Continuous Φ := hcont_int Gz hGz_cont
      have hΦ_tends : Tendsto (Φ ∘ μs) atTop (nhds 0) := by
        have hupper : Tendsto (fun L : ℕ =>
            (8 * β / c) * (((boundaryEdges (box (d := d) L)).card : ℝ) / ((box (d := d) L).card : ℝ)) +
            ((((box (d := d) L).card - (box (d := d) (L - R_C)).card : ℕ) : ℝ) /
              ((box (d := d) L).card : ℝ))) atTop (nhds 0) := by
          have h1 := (tendsto_boundaryEdges_box_ratio d).const_mul (8 * β / c)
          have h2 := tendsto_box_shell_ratio d R_C
          simpa using h1.add h2
        refine squeeze_zero'
          (Filter.Eventually.of_forall fun L => integral_nonneg hGz_nn) ?_ hupper
        filter_upwards [Filter.eventually_ge_atTop R_C] with L hRL
        haveI : IsProbabilityMeasure (νL L) := hνL_prob L
        change ∫ ω, Gz ω ∂(cesaroBox L (νL L)) ≤ _
        rw [integral_cesaroBox L (νL L) Gz hGz_cont]
        have hsub : box (d := d) (L - R_C) ⊆ box (d := d) L := box_subset_of_le (Nat.sub_le L R_C)
        rw [← Finset.sum_sdiff hsub]
        have hnc_L := hνL_nc L z hz C_z h0 hzC R_C hCR hRL a c ha0 ha1 hc
          (fun K hK0 hK1 R T hR hT => by
            convert hlb_c (box (d := d) L) K hK0 hK1 R T hR hT)
        have hshell : ∑ i ∈ box (d := d) L \ box (d := d) (L - R_C), ∫ ω, Gz (shiftY i ω) ∂(νL L) ≤
            (((box (d := d) L).card - (box (d := d) (L - R_C)).card : ℕ) : ℝ) := by
          have hcard : (box (d := d) L \ box (d := d) (L - R_C)).card =
              (box (d := d) L).card - (box (d := d) (L - R_C)).card := by
            have := Finset.card_sdiff_add_card_eq_card hsub; omega
          calc ∑ i ∈ box (d := d) L \ box (d := d) (L - R_C), ∫ ω, Gz (shiftY i ω) ∂(νL L)
              ≤ ∑ _i ∈ box (d := d) L \ box (d := d) (L - R_C), (1 : ℝ) :=
                Finset.sum_le_sum fun i _ => by
                  calc ∫ ω, Gz (shiftY i ω) ∂(νL L)
                      ≤ ∫ _ω, (1 : ℝ) ∂(νL L) := integral_mono
                        ((hGz_cont.comp (continuous_shiftY i)).integrable_of_hasCompactSupport
                          (HasCompactSupport.of_compactSpace _))
                        (integrable_const 1) (fun ω => hGz_le1 _)
                    _ = 1 := by simp
            _ = (((box (d := d) L).card - (box (d := d) (L - R_C)).card : ℕ) : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
        have hsum_le : (∑ i ∈ box (d := d) L \ box (d := d) (L - R_C), ∫ ω, Gz (shiftY i ω) ∂(νL L)) +
            (∑ i ∈ box (d := d) (L - R_C), ∫ ω, Gz (shiftY i ω) ∂(νL L)) ≤
            (((box (d := d) L).card - (box (d := d) (L - R_C)).card : ℕ) : ℝ) +
            8 * (β * ((boundaryEdges (box (d := d) L)).card : ℝ)) / c := by
          linarith
        have hmul := mul_le_mul_of_nonneg_left hsum_le
          (inv_nonneg.mpr (Nat.cast_nonneg (box (d := d) L).card))
        calc ((box (d := d) L).card : ℝ)⁻¹ *
              ((∑ i ∈ box (d := d) L \ box (d := d) (L - R_C), ∫ ω, Gz (shiftY i ω) ∂(νL L)) +
               (∑ i ∈ box (d := d) (L - R_C), ∫ ω, Gz (shiftY i ω) ∂(νL L)))
            ≤ ((box (d := d) L).card : ℝ)⁻¹ *
              ((((box (d := d) L).card - (box (d := d) (L - R_C)).card : ℕ) : ℝ) +
               8 * (β * ((boundaryEdges (box (d := d) L)).card : ℝ)) / c) := hmul
          _ = (8 * β / c) * (((boundaryEdges (box (d := d) L)).card : ℝ) / ((box (d := d) L).card : ℝ)) +
              ((((box (d := d) L).card - (box (d := d) (L - R_C)).card : ℕ) : ℝ) /
                ((box (d := d) L).card : ℝ)) := by ring
      have hint0 : ∫ ω, Gz ω ∂πY = 0 := hcl_eq Φ 0 hΦ_cont hΦ_tends
      exact (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hGz_nn)
        (hGz_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hint0
    filter_upwards [ae_all_iff.mpr hzero_k, hπY_int1, hπY_int2] with ω hωk hint1 hint2
    have hC_ne : C_z.Nonempty := ⟨0, h0⟩
    set m : ℝ := C_z.inf' hC_ne (fun x => min (1 - ((ω x).1 : ℝ)) (min ((ω x).2.1 : ℝ) ((ω x).2.2 : ℝ)))
    have hm_pos : 0 < m := by
      rw [Finset.lt_inf'_iff]
      intro x _
      exact lt_min (by linarith [(hint1 x).1]) (lt_min (hint1 x).2 (hint2 x))
    obtain ⟨k, hk⟩ := exists_nat_gt (2 / m)
    set a : ℝ := ((k : ℝ) + 3)⁻¹
    have ha0 : 0 < a := by positivity
    have h2a_le : 2 * a ≤ m := by
      dsimp only [a]
      have hk_pos : 0 < (k : ℝ) + 3 := by positivity
      have h1 : 2 / m < (k : ℝ) + 3 := by linarith
      rw [div_lt_iff₀ hm_pos] at h1
      rw [mul_inv_le_iff₀ hk_pos]
      linarith
    have hprod1 : ∏ x ∈ C_z, ramp a (1 - ((ω x).1 : ℝ)) *
        ramp a (min ((ω x).2.1 : ℝ) ((ω x).2.2 : ℝ)) = 1 := by
      refine Finset.prod_eq_one fun x hx => ?_
      have hmx : m ≤ min (1 - ((ω x).1 : ℝ)) (min ((ω x).2.1 : ℝ) ((ω x).2.2 : ℝ)) :=
        Finset.inf'_le _ hx
      rw [ramp_eq_one_of_ge ha0 (le_trans h2a_le (le_trans hmx (min_le_left _ _))),
        ramp_eq_one_of_ge ha0 (le_trans h2a_le (le_trans hmx (min_le_right _ _))), one_mul]
    have hkz := hωk k
    rw [hprod1, one_mul] at hkz
    exact hkz
  -- 4. Push `πY` forward to `(Site d → ℝ) × (Site d → ℝ) × (Site d → ℝ)`
  let toRealTriple : (Site d → Y3) → (Site d → ℝ) × (Site d → ℝ) × (Site d → ℝ) :=
    fun ω => (fun x => ((ω x).1 : ℝ), fun x => ((ω x).2.1 : ℝ), fun x => ((ω x).2.2 : ℝ))
  have htrt_cont : Continuous toRealTriple :=
    (continuous_pi fun x => continuous_subtype_val.comp (continuous_fst.comp (continuous_apply x))).prodMk
      ((continuous_pi fun x => continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp (continuous_apply x)))).prodMk
        (continuous_pi fun x => continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp (continuous_apply x)))))
  let π : Measure ((Site d → ℝ) × (Site d → ℝ) × (Site d → ℝ)) := πY.map toRealTriple
  haveI hπ_prob : IsProbabilityMeasure π := isProb_map htrt_cont.measurable
  let toRealZ2 : (Site d → Z2) → (Site d → ℝ) × (Site d → ℝ) :=
    fun s => (fun x => ((s x).1 : ℝ), fun x => ((s x).2 : ℝ))
  have htrz2_cont : Continuous toRealZ2 :=
    (continuous_pi fun x => continuous_subtype_val.comp (continuous_fst.comp (continuous_apply x))).prodMk
      (continuous_pi fun x => continuous_subtype_val.comp (continuous_snd.comp (continuous_apply x)))
  refine ⟨π, hπ_prob, ?_, ?_, ?_, ?_⟩
  · intro z
    have hT3_m : Measurable (fun q : (Site d → ℝ) × (Site d → ℝ) × (Site d → ℝ) =>
        (shiftAmp z q.1, shiftAmp z q.2.1, shiftAmp z q.2.2)) :=
      ((continuous_shiftAmp z).measurable.comp measurable_fst).prodMk
        (((continuous_shiftAmp z).measurable.comp (measurable_fst.comp measurable_snd)).prodMk
          ((continuous_shiftAmp z).measurable.comp (measurable_snd.comp measurable_snd)))
    rw [Measure.map_map hT3_m htrt_cont.measurable]
    have hcomp : (fun q : (Site d → ℝ) × (Site d → ℝ) × (Site d → ℝ) =>
        (shiftAmp z q.1, shiftAmp z q.2.1, shiftAmp z q.2.2)) ∘ toRealTriple =
        toRealTriple ∘ shiftY z := rfl
    rw [hcomp, ← Measure.map_map htrt_cont.measurable (continuous_shiftY z).measurable, hπY_stat z]
  · have hp1_m : Measurable (fun q : (Site d → ℝ) × (Site d → ℝ) × (Site d → ℝ) => (q.1, q.2.1)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    rw [Measure.map_map hp1_m htrt_cont.measurable]
    have hcomp : (fun q : (Site d → ℝ) × (Site d → ℝ) × (Site d → ℝ) => (q.1, q.2.1)) ∘ toRealTriple =
        toRealZ2 ∘ (fun ω : Site d → Y3 => fun x => pY1 (ω x)) := rfl
    have hm1 : Measurable (fun ω : Site d → Y3 => fun x : Site d => pY1 (ω x)) :=
      (continuous_pi fun x => hpY1_cont.comp (continuous_apply x)).measurable
    rw [hcomp, ← Measure.map_map htrz2_cont.measurable hm1, hπY_m1,
      Measure.map_map htrz2_cont.measurable hrtIcc_m]
    rfl
  · have hp2_m : Measurable (fun q : (Site d → ℝ) × (Site d → ℝ) × (Site d → ℝ) => (q.1, q.2.2)) :=
      measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    rw [Measure.map_map hp2_m htrt_cont.measurable]
    have hcomp : (fun q : (Site d → ℝ) × (Site d → ℝ) × (Site d → ℝ) => (q.1, q.2.2)) ∘ toRealTriple =
        toRealZ2 ∘ (fun ω : Site d → Y3 => fun x => pY2 (ω x)) := rfl
    have hm2 : Measurable (fun ω : Site d → Y3 => fun x : Site d => pY2 (ω x)) :=
      (continuous_pi fun x => hpY2_cont.comp (continuous_apply x)).measurable
    rw [hcomp, ← Measure.map_map htrz2_cont.measurable hm2, hπY_m2,
      Measure.map_map htrz2_cont.measurable hrtIcc_m]
    rfl
  · intro z hz
    set A : Set ((Site d → ℝ) × (Site d → ℝ) × (Site d → ℝ)) :=
      {q | max (q.2.1 0 - q.2.2 0) 0 * max (q.2.2 z - q.2.1 z) 0 = 0}
    have hA : MeasurableSet A :=
      measurableSet_eq_fun
        ((((measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd)).sub
            ((measurable_pi_apply 0).comp (measurable_snd.comp measurable_snd))).max measurable_const
          |>.mul ((((measurable_pi_apply z).comp (measurable_snd.comp measurable_snd)).sub
            ((measurable_pi_apply z).comp (measurable_fst.comp measurable_snd))).max measurable_const))
        measurable_const
    rw [ae_iff]
    change π Aᶜ = 0
    rw [Measure.map_apply htrt_cont.measurable hA.compl]
    exact ae_iff.mp (hπY_nc z hz)

/-- **Section 5 (`S28`) — Joint Absolute Coordinate Equality**:
For `d ≥ 3`, `n ∈ {2, 3}`, `0 < β`, if two translation-ergodic stationary zero-field Gibbs
states `η₁, η₂` are `O(n)`-invariant (in particular, every coordinate has second moment `1/n`
and identical marginal amplitude laws), then their full joint absolute coordinate laws
`absCoordField` coincide. -/
theorem joint_absCoord_eq_of_ergodic
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (β : ℝ) (hβ : 0 < β)
    (η₁ η₂ : Measure (Config d n))
    (hG₁ : IsZeroFieldGibbsState β η₁) (hE₁ : IsErgodicShift η₁) (hO₁ : IsOnInvariant η₁)
    (hG₂ : IsZeroFieldGibbsState β η₂) (hE₂ : IsErgodicShift η₂) (hO₂ : IsOnInvariant η₂) :
    η₁.map absCoordField = η₂.map absCoordField := by
  haveI : IsProbabilityMeasure η₁ := hG₁.1
  haveI : IsProbabilityMeasure η₂ := hG₂.1
  rcases hn with rfl | rfl
  · have hm2 : ∫ ω, (spinDot (stdBasisSpin (0 : Fin 2)) (ω 0)) ^ 2 ∂η₁ =
        ∫ ω, (spinDot (stdBasisSpin (0 : Fin 2)) (ω 0)) ^ 2 ∂η₂ := by
      rw [secondMoment_eq_inv_dim_of_isOnInvariant (by omega) η₁ hO₁ 0,
        secondMoment_eq_inv_dim_of_isOnInvariant (by omega) η₂ hO₂ 0]
    have hamp : η₁.map (ampField (stdBasisSpin (0 : Fin 2))) =
        η₂.map (ampField (stdBasisSpin (0 : Fin 2))) :=
      prop_3_1_amplitude_eq_of_second_moment_eq d 2 hd (Or.inl rfl) β hβ η₁ η₂ hG₁ hE₁ hG₂ hE₂
        (stdBasisSpin 0) (stdBasisSpin 0) hm2
    have h1 : η₁.map absCoordField = (η₁.map (ampField (stdBasisSpin (0 : Fin 2)))).map reconstruct2 := by
      rw [Measure.map_map continuous_reconstruct2.measurable (continuous_ampField _).measurable]
      congr 1; funext ω; exact (reconstruct2_ampField ω).symm
    have h2 : η₂.map absCoordField = (η₂.map (ampField (stdBasisSpin (0 : Fin 2)))).map reconstruct2 := by
      rw [Measure.map_map continuous_reconstruct2.measurable (continuous_ampField _).measurable]
      congr 1; funext ω; exact (reconstruct2_ampField ω).symm
    rw [h1, h2, hamp]
  · have hm2_0 : ∫ ω, (spinDot (stdBasisSpin (0 : Fin 3)) (ω 0)) ^ 2 ∂η₁ =
        ∫ ω, (spinDot (stdBasisSpin (0 : Fin 3)) (ω 0)) ^ 2 ∂η₂ := by
      rw [secondMoment_eq_inv_dim_of_isOnInvariant (by omega) η₁ hO₁ 0,
        secondMoment_eq_inv_dim_of_isOnInvariant (by omega) η₂ hO₂ 0]
    have hm2_1 : ∫ ω, (spinDot (stdBasisSpin (1 : Fin 3)) (ω 0)) ^ 2 ∂η₁ =
        ∫ ω, (spinDot (stdBasisSpin (1 : Fin 3)) (ω 0)) ^ 2 ∂η₂ := by
      rw [secondMoment_eq_inv_dim_of_isOnInvariant (by omega) η₁ hO₁ 1,
        secondMoment_eq_inv_dim_of_isOnInvariant (by omega) η₂ hO₂ 1]
    have hr_eq : η₁.map (ampField (stdBasisSpin (0 : Fin 3))) =
        η₂.map (ampField (stdBasisSpin (0 : Fin 3))) :=
      prop_3_1_amplitude_eq_of_second_moment_eq d 3 hd (Or.inr rfl) β hβ η₁ η₂ hG₁ hE₁ hG₂ hE₂
        (stdBasisSpin 0) (stdBasisSpin 0) hm2_0
    rcases exists_stationary_no_crossing_rt_coupling d hd β hβ η₁ η₂ hG₁ hE₁ hO₁ hG₂ hE₂ hO₂ hr_eq with
      ⟨π, hπ_prob, hπ_stat, hπ_m1, hπ_m2, hπ_nc⟩
    haveI : IsProbabilityMeasure π := hπ_prob
    let T3 : Site d → ((Site d → ℝ) × (Site d → ℝ) × (Site d → ℝ)) →
        ((Site d → ℝ) × (Site d → ℝ) × (Site d → ℝ)) :=
      fun z q => (shiftAmp z q.1, shiftAmp z q.2.1, shiftAmp z q.2.2)
    have hT3_meas : ∀ z : Site d, Measurable (T3 z) := fun z =>
      ((continuous_shiftAmp z).measurable.comp measurable_fst).prodMk
        (((continuous_shiftAmp z).measurable.comp (measurable_fst.comp measurable_snd)).prodMk
          ((continuous_shiftAmp z).measurable.comp (measurable_snd.comp measurable_snd)))
    let proj1 : ((Site d → ℝ) × (Site d → ℝ) × (Site d → ℝ)) → ((Site d → ℝ) × (Site d → ℝ)) :=
      fun q => (q.1, q.2.1)
    let proj2 : ((Site d → ℝ) × (Site d → ℝ) × (Site d → ℝ)) → ((Site d → ℝ) × (Site d → ℝ)) :=
      fun q => (q.1, q.2.2)
    have hproj1_m : Measurable proj1 :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    have hproj2_m : Measurable proj2 :=
      measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    have hord : ∀ᵐ q ∂π, (∀ x : Site d, q.2.1 x ≤ q.2.2 x) ∨ (∀ x : Site d, q.2.2 x ≤ q.2.1 x) :=
      ae_ordered_of_no_crossing π T3 hT3_meas hπ_stat
        (fun q => q.2.1) (fun q => q.2.2)
        (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
        (fun _ _ => rfl) (fun _ _ => rfl) hπ_nc
    set E_le : Set ((Site d → ℝ) × (Site d → ℝ) × (Site d → ℝ)) :=
      {q | ∀ x : Site d, q.2.1 x ≤ q.2.2 x}
    set E_ge : Set ((Site d → ℝ) × (Site d → ℝ) × (Site d → ℝ)) :=
      {q | ∀ x : Site d, q.2.2 x ≤ q.2.1 x}
    have hEle_m : MeasurableSet E_le := by
      have : E_le = ⋂ x : Site d, {q : (Site d → ℝ) × (Site d → ℝ) × (Site d → ℝ) | q.2.1 x ≤ q.2.2 x} := by
        ext q; simp [E_le]
      rw [this]
      exact MeasurableSet.iInter fun x =>
        measurableSet_le ((measurable_pi_apply x).comp (measurable_fst.comp measurable_snd))
          ((measurable_pi_apply x).comp (measurable_snd.comp measurable_snd))
    have hEge_m : MeasurableSet E_ge := by
      have : E_ge = ⋂ x : Site d, {q : (Site d → ℝ) × (Site d → ℝ) × (Site d → ℝ) | q.2.2 x ≤ q.2.1 x} := by
        ext q; simp [E_ge]
      rw [this]
      exact MeasurableSet.iInter fun x =>
        measurableSet_le ((measurable_pi_apply x).comp (measurable_snd.comp measurable_snd))
          ((measurable_pi_apply x).comp (measurable_fst.comp measurable_snd))
    have hEle_inv : ∀ z : Site d, T3 z ⁻¹' E_le = E_le := by
      intro z; ext q; simp only [E_le, T3, shiftAmp, Set.mem_preimage, Set.mem_setOf_eq]
      exact ⟨fun h x => by simpa using h (x - z), fun h x => h (x + z)⟩
    have hEge_inv : ∀ z : Site d, T3 z ⁻¹' E_ge = E_ge := by
      intro z; ext q; simp only [E_ge, T3, shiftAmp, Set.mem_preimage, Set.mem_setOf_eq]
      exact ⟨fun h x => by simpa using h (x - z), fun h x => h (x + z)⟩
    have hcond : ∀ (E : Set ((Site d → ℝ) × (Site d → ℝ) × (Site d → ℝ))),
        MeasurableSet E → (∀ z : Site d, T3 z ⁻¹' E = E) → π E ≠ 0 →
        let π' := (π E)⁻¹ • π.restrict E
        IsProbabilityMeasure π' ∧
        (∀ z : Site d, π'.map (T3 z) = π') ∧
        π'.map proj1 = η₁.map rtField ∧
        π'.map proj2 = η₂.map rtField := by
      intro E hEm hEinv hEpos
      let π' := (π E)⁻¹ • π.restrict E
      haveI hprob' : IsProbabilityMeasure π' := by
        refine ⟨?_⟩
        simp only [π', Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
        exact ENNReal.inv_mul_cancel hEpos (measure_ne_top π E)
      have hstat' : ∀ z : Site d, π'.map (T3 z) = π' := by
        intro z; ext A hA
        rw [Measure.map_apply (hT3_meas z) hA]
        simp only [π', Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (hT3_meas z hA),
          Measure.restrict_apply hA]
        congr 1
        have hinter : T3 z ⁻¹' A ∩ E = T3 z ⁻¹' (A ∩ E) := by rw [Set.preimage_inter, hEinv z]
        rw [hinter, ← Measure.map_apply (hT3_meas z) (hA.inter hEm), hπ_stat z]
      let T2 : Site d → ((Site d → ℝ) × (Site d → ℝ)) → ((Site d → ℝ) × (Site d → ℝ)) :=
        fun z p => (shiftAmp z p.1, shiftAmp z p.2)
      have hT2_m : ∀ z : Site d, Measurable (T2 z) := fun z =>
        ((continuous_shiftAmp z).measurable.comp measurable_fst).prodMk
          ((continuous_shiftAmp z).measurable.comp measurable_snd)
      have hT2_zero : ∀ p : (Site d → ℝ) × (Site d → ℝ), T2 0 p = p := fun p => by
        ext x <;> simp [T2, shiftAmp]
      have hT2_add : ∀ z w : Site d, ∀ p : (Site d → ℝ) × (Site d → ℝ),
          T2 z (T2 w p) = T2 (w + z) p := fun z w p => by
        ext x <;> (simp only [T2, shiftAmp]; congr 1; abel)
      haveI : IsProbabilityMeasure (η₁.map rtField) := isProb_map measurable_rtField
      haveI : IsProbabilityMeasure (η₂.map rtField) := isProb_map measurable_rtField
      haveI : IsProbabilityMeasure (π'.map proj1) := isProb_map hproj1_m
      haveI : IsProbabilityMeasure (π'.map proj2) := isProb_map hproj2_m
      have hE1_rt := isErgodic_map_of_isErgodicShift' η₁ hE₁ rtField measurable_rtField
        T2 hT2_m rtField_shiftSite
      have hE2_rt := isErgodic_map_of_isErgodicShift' η₂ hE₂ rtField measurable_rtField
        T2 hT2_m rtField_shiftSite
      have hm1_stat : ∀ z : Site d, (π'.map proj1).map (T2 z) = π'.map proj1 := by
        intro z
        rw [Measure.map_map (hT2_m z) hproj1_m]
        have : T2 z ∘ proj1 = proj1 ∘ T3 z := rfl
        rw [this, ← Measure.map_map hproj1_m (hT3_meas z), hstat' z]
      have hm2_stat : ∀ z : Site d, (π'.map proj2).map (T2 z) = π'.map proj2 := by
        intro z
        rw [Measure.map_map (hT2_m z) hproj2_m]
        have : T2 z ∘ proj2 = proj2 ∘ T3 z := rfl
        rw [this, ← Measure.map_map hproj2_m (hT3_meas z), hstat' z]
      have hm1_ac : π'.map proj1 ≪ η₁.map rtField := by
        refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
        rw [← hπ_m1, Measure.map_apply hproj1_m hA] at h0
        rw [Measure.map_apply hproj1_m hA]
        simp only [π', Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (hproj1_m hA)]
        rw [measure_mono_null Set.inter_subset_left h0, mul_zero]
      have hm2_ac : π'.map proj2 ≪ η₂.map rtField := by
        refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
        rw [← hπ_m2, Measure.map_apply hproj2_m hA] at h0
        rw [Measure.map_apply hproj2_m hA]
        simp only [π', Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (hproj2_m hA)]
        rw [measure_mono_null Set.inter_subset_left h0, mul_zero]
      exact ⟨hprob', hstat',
        stationary_eq_of_ac_ergodic T2 hT2_m hT2_zero hT2_add (η₁.map rtField) (π'.map proj1)
          hE1_rt.1 hE1_rt.2 hm1_stat hm1_ac,
        stationary_eq_of_ac_ergodic T2 hT2_m hT2_zero hT2_add (η₂.map rtField) (π'.map proj2)
          hE2_rt.1 hE2_rt.2 hm2_stat hm2_ac⟩
    have hfinish : ∀ (π' : Measure ((Site d → ℝ) × (Site d → ℝ) × (Site d → ℝ))),
        IsProbabilityMeasure π' →
        (∀ z : Site d, π'.map (T3 z) = π') →
        π'.map proj1 = η₁.map rtField →
        π'.map proj2 = η₂.map rtField →
        ((∀ᵐ q ∂π', q.2.1 0 ≤ q.2.2 0) ∨ (∀ᵐ q ∂π', q.2.2 0 ≤ q.2.1 0)) →
        η₁.map absCoordField = η₂.map absCoordField := by
      intro π' hprob' hstat' hm1' hm2' hdir
      haveI : IsProbabilityMeasure π' := hprob'
      let g : (Site d → ℝ) × (Site d → ℝ) → ℝ := fun rt => (1 - (rt.1 0) ^ 2) * (rt.2 0) ^ 2
      have hg_cont : Continuous g := by
        have h1 : Continuous (fun rt : (Site d → ℝ) × (Site d → ℝ) => rt.1 0) :=
          (continuous_apply 0).comp continuous_fst
        have h2 : Continuous (fun rt : (Site d → ℝ) × (Site d → ℝ) => rt.2 0) :=
          (continuous_apply 0).comp continuous_snd
        exact (continuous_const.sub (h1.pow 2)).mul (h2.pow 2)
      have hIcc1 : ∀ᵐ q ∂π', (0 ≤ q.1 0 ∧ q.1 0 ≤ 1) ∧ (0 ≤ q.2.1 0 ∧ q.2.1 0 ≤ 1) := by
        set B0 : Set ((Site d → ℝ) × (Site d → ℝ)) :=
          {rt | (0 ≤ rt.1 0 ∧ rt.1 0 ≤ 1) ∧ (0 ≤ rt.2 0 ∧ rt.2 0 ≤ 1)}
        have hB0 : MeasurableSet B0 :=
          ((measurableSet_le measurable_const ((measurable_pi_apply 0).comp measurable_fst)).inter
            (measurableSet_le ((measurable_pi_apply 0).comp measurable_fst) measurable_const)).inter
          ((measurableSet_le measurable_const ((measurable_pi_apply 0).comp measurable_snd)).inter
            (measurableSet_le ((measurable_pi_apply 0).comp measurable_snd) measurable_const))
        have h0 : (η₁.map rtField) B0ᶜ = 0 := by
          rw [Measure.map_apply measurable_rtField hB0.compl]
          have hempty : rtField ⁻¹' B0ᶜ = ∅ := by ext ω; simp [B0, rtField_mem_Icc]
          rw [hempty, measure_empty]
        rw [ae_iff]
        change π' (proj1 ⁻¹' B0ᶜ) = 0
        rw [← Measure.map_apply hproj1_m hB0.compl, hm1', h0]
      have hIcc2 : ∀ᵐ q ∂π', (0 ≤ q.1 0 ∧ q.1 0 ≤ 1) ∧ (0 ≤ q.2.2 0 ∧ q.2.2 0 ≤ 1) := by
        set B0 : Set ((Site d → ℝ) × (Site d → ℝ)) :=
          {rt | (0 ≤ rt.1 0 ∧ rt.1 0 ≤ 1) ∧ (0 ≤ rt.2 0 ∧ rt.2 0 ≤ 1)}
        have hB0 : MeasurableSet B0 :=
          ((measurableSet_le measurable_const ((measurable_pi_apply 0).comp measurable_fst)).inter
            (measurableSet_le ((measurable_pi_apply 0).comp measurable_fst) measurable_const)).inter
          ((measurableSet_le measurable_const ((measurable_pi_apply 0).comp measurable_snd)).inter
            (measurableSet_le ((measurable_pi_apply 0).comp measurable_snd) measurable_const))
        have h0 : (η₂.map rtField) B0ᶜ = 0 := by
          rw [Measure.map_apply measurable_rtField hB0.compl]
          have hempty : rtField ⁻¹' B0ᶜ = ∅ := by ext ω; simp [B0, rtField_mem_Icc]
          rw [hempty, measure_empty]
        rw [ae_iff]
        change π' (proj2 ⁻¹' B0ᶜ) = 0
        rw [← Measure.map_apply hproj2_m hB0.compl, hm2', h0]
      have hint1 : ∫ q, g (proj1 q) ∂π' = ∫ ω, (spinDot (stdBasisSpin (1 : Fin 3)) (ω 0)) ^ 2 ∂η₁ := by
        calc ∫ q, g (proj1 q) ∂π'
            = ∫ rt, g rt ∂(π'.map proj1) :=
              (integral_map hproj1_m.aemeasurable hg_cont.aestronglyMeasurable).symm
          _ = ∫ rt, g rt ∂(η₁.map rtField) := by rw [hm1']
          _ = ∫ ω, g (rtField ω) ∂η₁ :=
              integral_map measurable_rtField.aemeasurable hg_cont.aestronglyMeasurable
          _ = ∫ ω, (spinDot (stdBasisSpin (1 : Fin 3)) (ω 0)) ^ 2 ∂η₁ := by
              congr 1; ext ω; rw [spinDot_stdBasisSpin]; exact rtField_sq_eq ω 0
      have hint2 : ∫ q, g (proj2 q) ∂π' = ∫ ω, (spinDot (stdBasisSpin (1 : Fin 3)) (ω 0)) ^ 2 ∂η₂ := by
        calc ∫ q, g (proj2 q) ∂π'
            = ∫ rt, g rt ∂(π'.map proj2) :=
              (integral_map hproj2_m.aemeasurable hg_cont.aestronglyMeasurable).symm
          _ = ∫ rt, g rt ∂(η₂.map rtField) := by rw [hm2']
          _ = ∫ ω, g (rtField ω) ∂η₂ :=
              integral_map measurable_rtField.aemeasurable hg_cont.aestronglyMeasurable
          _ = ∫ ω, (spinDot (stdBasisSpin (1 : Fin 3)) (ω 0)) ^ 2 ∂η₂ := by
              congr 1; ext ω; rw [spinDot_stdBasisSpin]; exact rtField_sq_eq ω 0
      have hint_g1 : Integrable (fun q => g (proj1 q)) π' := by
        refine Integrable.of_bound (hg_cont.measurable.comp hproj1_m).aestronglyMeasurable 1 ?_
        filter_upwards [hIcc1] with q ⟨⟨hr0, hr1⟩, ⟨ht0, ht1⟩⟩
        have h1 : 0 ≤ 1 - (q.1 0) ^ 2 := by nlinarith
        have h2 : 1 - (q.1 0) ^ 2 ≤ 1 := by nlinarith
        have h3 : (q.2.1 0) ^ 2 ≤ 1 := by nlinarith
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 (sq_nonneg _))]
        nlinarith
      have hint_g2 : Integrable (fun q => g (proj2 q)) π' := by
        refine Integrable.of_bound (hg_cont.measurable.comp hproj2_m).aestronglyMeasurable 1 ?_
        filter_upwards [hIcc2] with q ⟨⟨hr0, hr1⟩, ⟨ht0, ht1⟩⟩
        have h1 : 0 ≤ 1 - (q.1 0) ^ 2 := by nlinarith
        have h2 : 1 - (q.1 0) ^ 2 ≤ 1 := by nlinarith
        have h3 : (q.2.2 0) ^ 2 ≤ 1 := by nlinarith
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 (sq_nonneg _))]
        nlinarith
      have hprod_zero : ∀ᵐ q ∂π', (1 - (q.1 0) ^ 2) * ((q.2.2 0) ^ 2 - (q.2.1 0) ^ 2) = 0 := by
        rcases hdir with hle | hge
        · have hnn : 0 ≤ᵐ[π'] fun q => g (proj2 q) - g (proj1 q) := by
            filter_upwards [hle, hIcc1, hIcc2] with q hq ⟨⟨hr0, hr1⟩, ⟨ht10, _⟩⟩ ⟨_, ⟨ht20, _⟩⟩
            have h1 : 0 ≤ 1 - (q.1 0) ^ 2 := by nlinarith
            have h2 : 0 ≤ (q.2.2 0) ^ 2 - (q.2.1 0) ^ 2 := by nlinarith
            change 0 ≤ (1 - (q.1 0) ^ 2) * (q.2.2 0) ^ 2 - (1 - (q.1 0) ^ 2) * (q.2.1 0) ^ 2
            nlinarith
          have hz : ∫ q, (g (proj2 q) - g (proj1 q)) ∂π' = 0 := by
            rw [integral_sub hint_g2 hint_g1, hint1, hint2, hm2_1, sub_self]
          filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn (hint_g2.sub hint_g1)).mp hz] with q hq
          change (1 - (q.1 0) ^ 2) * (q.2.2 0) ^ 2 - (1 - (q.1 0) ^ 2) * (q.2.1 0) ^ 2 = 0 at hq
          linarith
        · have hnn : 0 ≤ᵐ[π'] fun q => g (proj1 q) - g (proj2 q) := by
            filter_upwards [hge, hIcc1, hIcc2] with q hq ⟨⟨hr0, hr1⟩, ⟨ht10, _⟩⟩ ⟨_, ⟨ht20, _⟩⟩
            have h1 : 0 ≤ 1 - (q.1 0) ^ 2 := by nlinarith
            have h2 : 0 ≤ (q.2.1 0) ^ 2 - (q.2.2 0) ^ 2 := by nlinarith
            change 0 ≤ (1 - (q.1 0) ^ 2) * (q.2.1 0) ^ 2 - (1 - (q.1 0) ^ 2) * (q.2.2 0) ^ 2
            nlinarith
          have hz : ∫ q, (g (proj1 q) - g (proj2 q)) ∂π' = 0 := by
            rw [integral_sub hint_g1 hint_g2, hint1, hint2, hm2_1, sub_self]
          filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn (hint_g1.sub hint_g2)).mp hz] with q hq
          change (1 - (q.1 0) ^ 2) * (q.2.1 0) ^ 2 - (1 - (q.1 0) ^ 2) * (q.2.2 0) ^ 2 = 0 at hq
          linarith
      have hrec0 : ∀ᵐ q ∂π', reconstruct3 (proj1 q) 0 = reconstruct3 (proj2 q) 0 := by
        filter_upwards [hprod_zero, hIcc1, hIcc2] with q hq ⟨_, ⟨ht10, _⟩⟩ ⟨_, ⟨ht20, _⟩⟩
        ext a
        rcases mul_eq_zero.mp hq with hr0 | ht0
        · simp [reconstruct3, proj1, proj2, hr0]
        · have hteq : q.2.1 0 = q.2.2 0 := by nlinarith
          simp [reconstruct3, proj1, proj2, hteq]
      have hrec_all : ∀ᵐ q ∂π', reconstruct3 (proj1 q) = reconstruct3 (proj2 q) := by
        have hcoord : ∀ x : Site d, ∀ᵐ q ∂π', reconstruct3 (proj1 q) x = reconstruct3 (proj2 q) x := by
          intro x
          set A0 : Set ((Site d → ℝ) × (Site d → ℝ) × (Site d → ℝ)) :=
            {q | reconstruct3 (proj1 q) 0 = reconstruct3 (proj2 q) 0}
          have hA0 : MeasurableSet A0 :=
            measurableSet_eq_fun
              (((measurable_pi_apply 0).comp continuous_reconstruct3.measurable).comp hproj1_m)
              (((measurable_pi_apply 0).comp continuous_reconstruct3.measurable).comp hproj2_m)
          have hA0c : π' A0ᶜ = 0 := ae_iff.mp hrec0
          have hpre : π' (T3 x ⁻¹' A0ᶜ) = 0 := by
            rw [← Measure.map_apply (hT3_meas x) hA0.compl, hstat' x, hA0c]
          have hae_x : ∀ᵐ q ∂π', T3 x q ∈ A0 := ae_iff.mpr hpre
          filter_upwards [hae_x] with q hq
          funext a
          have ha := congrFun hq a
          simpa [A0, T3, proj1, proj2, reconstruct3, shiftAmp] using ha
        filter_upwards [ae_all_iff.mpr hcoord] with q hq
        exact funext hq
      have hmap1 : η₁.map absCoordField = π'.map (reconstruct3 ∘ proj1) := by
        rw [← Measure.map_map continuous_reconstruct3.measurable hproj1_m, hm1',
          Measure.map_map continuous_reconstruct3.measurable measurable_rtField]
        congr 1; funext ω; exact (reconstruct3_rtField ω).symm
      have hmap2 : η₂.map absCoordField = π'.map (reconstruct3 ∘ proj2) := by
        rw [← Measure.map_map continuous_reconstruct3.measurable hproj2_m, hm2',
          Measure.map_map continuous_reconstruct3.measurable measurable_rtField]
        congr 1; funext ω; exact (reconstruct3_rtField ω).symm
      rw [hmap1, hmap2]
      exact Measure.map_congr hrec_all
    by_cases hpos : π E_le ≠ 0
    · rcases hcond E_le hEle_m hEle_inv hpos with ⟨hprob', hstat', hm1', hm2'⟩
      have hdir : ∀ᵐ q ∂((π E_le)⁻¹ • π.restrict E_le), q.2.1 0 ≤ q.2.2 0 := by
        have hE : ∀ᵐ q ∂((π E_le)⁻¹ • π.restrict E_le), q ∈ E_le := by
          rw [ae_iff]
          change ((π E_le)⁻¹ • π.restrict E_le) E_leᶜ = 0
          simp [Measure.smul_apply, Measure.restrict_apply hEle_m.compl]
        filter_upwards [hE] with q hq
        exact hq 0
      exact hfinish _ hprob' hstat' hm1' hm2' (Or.inl hdir)
    · push_neg at hpos
      have hEge_pos : π E_ge ≠ 0 := by
        intro hge0
        have hnot : ∀ᵐ q ∂π, q ∉ E_le ∧ q ∉ E_ge := by
          have h1 : ∀ᵐ q ∂π, q ∉ E_le := ae_iff.mpr (by simpa using hpos)
          have h2 : ∀ᵐ q ∂π, q ∉ E_ge := ae_iff.mpr (by simpa using hge0)
          exact h1.and h2
        have hcontra : ∀ᵐ _q ∂π, False := by
          filter_upwards [hord, hnot] with q hq ⟨hn1, hn2⟩
          exact hq.elim hn1 hn2
        have h0 : π Set.univ = 0 := by
          have hc := ae_iff.mp hcontra
          simpa only [not_false_eq_true, Set.setOf_true] using hc
        rw [measure_univ] at h0
        exact one_ne_zero h0
      rcases hcond E_ge hEge_m hEge_inv hEge_pos with ⟨hprob', hstat', hm1', hm2'⟩
      have hdir : ∀ᵐ q ∂((π E_ge)⁻¹ • π.restrict E_ge), q.2.2 0 ≤ q.2.1 0 := by
        have hE : ∀ᵐ q ∂((π E_ge)⁻¹ • π.restrict E_ge), q ∈ E_ge := by
          rw [ae_iff]
          change ((π E_ge)⁻¹ • π.restrict E_ge) E_geᶜ = 0
          simp [Measure.smul_apply, Measure.restrict_apply hEge_m.compl]
        filter_upwards [hE] with q hq
        exact hq 0
      exact hfinish _ hprob' hstat' hm1' hm2' (Or.inr hdir)

end AmplitudeOrdering

end XYHeisenberg
