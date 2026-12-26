-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Defs.Later
public import XYHeisenberg.Proofs.Interfaces
public import XYHeisenberg.Proofs.IdentifyFKG
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Tactic

@[expose] public section

/-!
# Spin Factorizations, Rotation Equivariance, DLR Tower, and Field Pinning

Infrastructure for Stage 2 (`Identify`):
1. Standard basis spins, `O(n)` rotations/reflections, Householder reflections, and equivariance
   of `zeroFieldGibbsKernel`, `IsZeroFieldGibbsState`, `IsStationary`, and `TransverseBound`.
2. Lattice cube witnesses (`IsLatticeCube (box L)`, `IsLatticeCube (shiftedBox z L)`),
   boundary-edge decomposition, Giry-monad finite-volume DLR tower property (`Λ₁ ⊆ Λ₂`) and
   infinite-volume DLR integral identity for all bounded measurable observables.
3. Exponential field-pinning limit (`H → +∞` on `Λ₂ \ Λ₁`) reducing the `H`-pinned measure on
   `Λ₂` with `v`-aligned boundary to `zeroFieldGibbsKernel β Λ₁ (fun _ => v)`.
4. Single-site and finite-volume spin measure & energy factorizations (`n = 2` angle and quadrant,
   `n = 3` cylindrical and full quadrant) with arbitrary boundary conditions and external pinning.
-/

noncomputable section

open MeasureTheory Filter Topology Classical Finset BigOperators
open scoped ENNReal Pointwise

namespace XYHeisenberg

/-! ### 1. Basis Spins, `O(n)` Rotations/Reflections, and Equivariance -/

lemma idNorm_euclideanSingle_one {n : ℕ} (a : Fin n) :
    ‖EuclideanSpace.single a (1 : ℝ)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single a (1 : ℝ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp
  nlinarith [norm_nonneg (EuclideanSpace.single a (1 : ℝ))]

/-- Standard basis unit spin `e_a ∈ Spin n`. -/
def idBasisSpin {n : ℕ} (a : Fin n) : Spin n :=
  ⟨EuclideanSpace.single a (1 : ℝ), mem_sphere_zero_iff_norm.mpr (idNorm_euclideanSingle_one a)⟩

lemma idReal_inner_eq_mul (a b : ℝ) : inner ℝ a b = a * b := by
  have ha : a = a • (1 : ℝ) := by simp
  have hb : b = b • (1 : ℝ) := by simp
  conv_lhs => rw [ha, hb]
  rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
  simp

lemma spinDot_idBasisSpin {n : ℕ} (a : Fin n) (s : Spin n) :
    spinDot (idBasisSpin a) s = (s : Vec n) a := by
  unfold spinDot idBasisSpin
  rw [PiLp.inner_apply, Finset.sum_eq_single a]
  · simp [idReal_inner_eq_mul]
  · intro i _ hia; simp [hia]
  · intro ha; exact (ha (Finset.mem_univ a)).elim

lemma spinDot_idBasisSpin_ne {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    spinDot (idBasisSpin a) (idBasisSpin b) = 0 := by
  rw [spinDot_idBasisSpin]
  change (EuclideanSpace.single b (1 : ℝ) : Vec n) a = 0
  simp [hab]

@[simp] lemma spinDot_self {n : ℕ} (u : Spin n) : spinDot u u = 1 := by
  unfold spinDot
  rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp u.2, one_pow]

/-- Coordinate swap linear isometry on `Vec n`. -/
def idSwapCoordIso {n : ℕ} (a b : Fin n) : Vec n ≃ₗᵢ[ℝ] Vec n where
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

/-- Single-coordinate sign flip linear isometry on `Vec n`. -/
def idFlipCoordIso {n : ℕ} (a : Fin n) : Vec n ≃ₗᵢ[ℝ] Vec n where
  toFun v := (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i => if i = a then -v i else v i)
  invFun v := (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i => if i = a then -v i else v i)
  map_add' x y := by
    ext i
    change (if i = a then -(x i + y i) else x i + y i) =
      (if i = a then -x i else x i) + (if i = a then -y i else y i)
    split_ifs <;> ring
  map_smul' c x := by
    ext i
    change (if i = a then -(c * x i) else c * x i) = c * (if i = a then -x i else x i)
    split_ifs <;> ring
  left_inv x := by
    ext i
    change (if i = a then -(if i = a then -x i else x i) else (if i = a then -x i else x i)) = x i
    split_ifs <;> ring
  right_inv x := by
    ext i
    change (if i = a then -(if i = a then -x i else x i) else (if i = a then -x i else x i)) = x i
    split_ifs <;> ring
  norm_map' x := by
    change ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (fun i => if i = a then -x i else x i)‖ = ‖x‖
    have hsq : ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (fun i => if i = a then -x i else x i)‖ ^ 2 =
        ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      change ‖if i = a then -x i else x i‖ ^ 2 = ‖x i‖ ^ 2
      split_ifs <;> simp [Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin n) ℝ).symm
      (fun i => if i = a then -x i else x i)), norm_nonneg x]

def idHouseholderFun {n : ℕ} (v x : Vec n) : Vec n :=
  x - (2 * inner ℝ v x / ‖v‖ ^ 2) • v

lemma idHouseholderFun_add {n : ℕ} (v x y : Vec n) :
    idHouseholderFun v (x + y) = idHouseholderFun v x + idHouseholderFun v y := by
  simp only [idHouseholderFun, inner_add_right]
  have h : 2 * (inner ℝ v x + inner ℝ v y) / ‖v‖ ^ 2 =
      2 * inner ℝ v x / ‖v‖ ^ 2 + 2 * inner ℝ v y / ‖v‖ ^ 2 := by ring
  rw [h, add_smul]; abel

lemma idHouseholderFun_smul {n : ℕ} (v x : Vec n) (c : ℝ) :
    idHouseholderFun v (c • x) = c • idHouseholderFun v x := by
  simp only [idHouseholderFun, inner_smul_right, smul_sub, smul_smul]
  congr 2; ring

lemma inner_idHouseholderFun {n : ℕ} {v : Vec n} (hv : v ≠ 0) (x : Vec n) :
    inner ℝ v (idHouseholderFun v x) = -inner ℝ v x := by
  have hvn : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  simp only [idHouseholderFun, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp; ring

lemma idHouseholderFun_invol {n : ℕ} {v : Vec n} (hv : v ≠ 0) (x : Vec n) :
    idHouseholderFun v (idHouseholderFun v x) = x := by
  have hin := inner_idHouseholderFun hv x
  change idHouseholderFun v x - (2 * inner ℝ v (idHouseholderFun v x) / ‖v‖ ^ 2) • v = x
  rw [hin]
  unfold idHouseholderFun
  have hneg : 2 * -inner ℝ v x / ‖v‖ ^ 2 = -(2 * inner ℝ v x / ‖v‖ ^ 2) := by ring
  rw [hneg, neg_smul, sub_neg_eq_add, sub_add_cancel]

lemma norm_idHouseholderFun {n : ℕ} {v : Vec n} (hv : v ≠ 0) (x : Vec n) :
    ‖idHouseholderFun v x‖ = ‖x‖ := by
  have hvn : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have hsq : ‖idHouseholderFun v x‖ ^ 2 = ‖x‖ ^ 2 := by
    unfold idHouseholderFun
    rw [norm_sub_sq_real, inner_smul_right, real_inner_comm x v, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    field_simp; ring
  nlinarith [norm_nonneg (idHouseholderFun v x), norm_nonneg x]

lemma idHouseholderFun_map_spin {n : ℕ} (u e : Spin n) (hne : u ≠ e) :
    idHouseholderFun ((u : Vec n) - (e : Vec n)) (u : Vec n) = (e : Vec n) := by
  have hv : (u : Vec n) - (e : Vec n) ≠ 0 := sub_ne_zero.mpr (fun h => hne (Subtype.ext h))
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
  simp [idHouseholderFun, hcoeff]

/-- Householder reflection mapping `u` to `e` (identity when `u = e`). -/
def idHouseholderIso {n : ℕ} (u e : Spin n) : Vec n ≃ₗᵢ[ℝ] Vec n :=
  if h : u = e then
    LinearIsometryEquiv.refl ℝ (Vec n)
  else
    let v : Vec n := (u : Vec n) - (e : Vec n)
    have hv : v ≠ 0 := sub_ne_zero.mpr (fun heq => h (Subtype.ext heq))
    { toFun := idHouseholderFun v
      invFun := idHouseholderFun v
      map_add' := idHouseholderFun_add v
      map_smul' := fun c x => idHouseholderFun_smul v x c
      left_inv := idHouseholderFun_invol hv
      right_inv := idHouseholderFun_invol hv
      norm_map' := norm_idHouseholderFun hv }

lemma rotateSpin_idHouseholderIso {n : ℕ} (u e : Spin n) :
    rotateSpin (idHouseholderIso u e) u = e := by
  by_cases h : u = e
  · subst h; apply Subtype.ext; simp [idHouseholderIso, rotateSpin]
  · apply Subtype.ext; simpa [idHouseholderIso, h, rotateSpin] using idHouseholderFun_map_spin u e h

lemma idSpinDot_rotateSpin {n : ℕ} (R : Vec n ≃ₗᵢ[ℝ] Vec n) (s t : Spin n) :
    spinDot (rotateSpin R s) (rotateSpin R t) = spinDot s t :=
  R.inner_map_map s.1 t.1

@[simp] lemma rotateSpin_symm_apply {n : ℕ} (R : Vec n ≃ₗᵢ[ℝ] Vec n) (s : Spin n) :
    rotateSpin R.symm (rotateSpin R s) = s := by
  apply Subtype.ext; simp [rotateSpin]

@[simp] lemma rotateSpin_apply_symm {n : ℕ} (R : Vec n ≃ₗᵢ[ℝ] Vec n) (s : Spin n) :
    rotateSpin R (rotateSpin R.symm s) = s := by
  apply Subtype.ext; simp [rotateSpin]

lemma rotateConfig_comp {d n : ℕ} (R₁ R₂ : Vec n ≃ₗᵢ[ℝ] Vec n) (ω : Config d n) :
    rotateConfig R₂ (rotateConfig R₁ ω) = rotateConfig (R₁.trans R₂) ω := by
  ext x : 1; apply Subtype.ext; rfl

@[simp] lemma idRotateConfig_symm_comp {d n : ℕ} (R : Vec n ≃ₗᵢ[ℝ] Vec n) (ω : Config d n) :
    rotateConfig R.symm (rotateConfig R ω) = ω := by
  ext x : 1; exact rotateSpin_symm_apply R (ω x)

@[simp] lemma idRotateConfig_comp_symm {d n : ℕ} (R : Vec n ≃ₗᵢ[ℝ] Vec n) (ω : Config d n) :
    rotateConfig R (rotateConfig R.symm ω) = ω := by
  ext x : 1; exact rotateSpin_apply_symm R (ω x)

lemma idContinuous_ampField {d n : ℕ} (u : Spin n) :
    Continuous (ampField (d := d) u) :=
  continuous_pi fun x =>
    continuous_abs.comp (continuous_spinDot.comp (continuous_const.prodMk (continuous_apply x)))

lemma idContinuous_shiftSite {d n : ℕ} (z : Site d) :
    Continuous (shiftSite (d := d) (n := n) z) :=
  continuous_pi fun x => continuous_apply (x + z)

lemma idContinuous_rotateConfig {d n : ℕ} (R : Vec n ≃ₗᵢ[ℝ] Vec n) :
    Continuous (rotateConfig (d := d) R) :=
  continuous_pi fun x => (continuous_rotateSpin R).comp (continuous_apply x)

lemma idContinuous_absCoordField {d n : ℕ} :
    Continuous (absCoordField (d := d) (n := n)) := by
  refine continuous_pi fun x => continuous_pi fun a => ?_
  have h : (fun ω : Config d n => absCoordField ω x a) =
      fun ω : Config d n => |spinDot (idBasisSpin a) (ω x)| := by
    ext ω; simp [absCoordField, spinDot_idBasisSpin]
  rw [h]
  exact continuous_abs.comp (continuous_spinDot.comp (continuous_const.prodMk (continuous_apply x)))

lemma idAmpField_rotateConfig {d n : ℕ} (R : Vec n ≃ₗᵢ[ℝ] Vec n) (u : Spin n)
    (ω : Config d n) :
    ampField (rotateSpin R u) (rotateConfig R ω) = ampField u ω := by
  ext x; simp [ampField, rotateConfig, idSpinDot_rotateSpin]

lemma idEdgeEnergy_rotateConfig {d n : ℕ} (β : ℝ) (Λ : Finset (Site d))
    (R : Vec n ≃ₗᵢ[ℝ] Vec n) (η : Config d n) :
    edgeEnergy β Λ (rotateConfig R η) = edgeEnergy β Λ η := by
  simp only [edgeEnergy]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  exact Sym2.ind (fun x y => idSpinDot_rotateSpin R (η x) (η y)) e

lemma idRotateConfig_glue {d n : ℕ} (Λ : Finset (Site d)) (R : Vec n ≃ₗᵢ[ℝ] Vec n)
    (σ : Λ → Spin n) (ω : Config d n) :
    rotateConfig R (glue Λ σ ω) = glue Λ (fun x => rotateSpin R (σ x)) (rotateConfig R ω) := by
  ext x : 1; simp only [rotateConfig, glue]; split_ifs <;> rfl

lemma idIsProb_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

lemma idRefMeasure_map_rotate {d n : ℕ} [NeZero n] (Λ : Finset (Site d))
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
      Set.univ.pi (fun x : Λ => rotateSpin R ⁻¹' s x) := by ext σ; simp
  rw [hpre, refMeasure, Measure.pi_pi]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [← Measure.map_apply (measurable_rotateSpin R) (hs x), uniformSpin_map_rotateSpin R]

lemma idContinuous_glue_prod {d n : ℕ} (Λ : Finset (Site d)) :
    Continuous (fun p : Config d n × (Λ → Spin n) => glue Λ p.2 p.1) := by
  refine continuous_pi fun x => ?_
  by_cases hx : x ∈ Λ
  · simp only [glue, hx, ↓reduceDIte]; exact (continuous_apply (⟨x, hx⟩ : Λ)).comp continuous_snd
  · simp only [glue, hx, ↓reduceDIte]; exact (continuous_apply x).comp continuous_fst

lemma idContinuous_edgeEnergy {d n : ℕ} (β : ℝ) (Λ : Finset (Site d)) :
    Continuous (edgeEnergy (d := d) (n := n) β Λ) := by
  unfold edgeEnergy
  refine continuous_const.mul (continuous_finsetSum _ fun e _ => ?_)
  induction e using Sym2.ind with
  | _ x y =>
    exact Continuous.inner
      (continuous_subtype_val.comp (continuous_apply (A := fun _ : Site d => Spin n) x))
      (continuous_subtype_val.comp (continuous_apply (A := fun _ : Site d => Spin n) y))

instance zeroFieldGibbsInterior_isProb {d n : ℕ} [NeZero n] (β : ℝ)
    (Λ : Finset (Site d)) (ω : Config d n) :
    IsProbabilityMeasure (zeroFieldGibbsInterior β Λ ω) := by
  unfold zeroFieldGibbsInterior
  exact isProbabilityMeasure_tilted
    ((Real.continuous_exp.comp (continuous_edgeEnergy_glue β Λ ω)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

instance zeroFieldGibbsKernel_isProb {d n : ℕ} [NeZero n] (β : ℝ)
    (Λ : Finset (Site d)) (ω : Config d n) :
    IsProbabilityMeasure (zeroFieldGibbsKernel β Λ ω) :=
  idIsProb_map (continuous_glue Λ ω).measurable

lemma idMeasurable_zeroFieldGibbsKernel_apply {d n : ℕ} [NeZero n] (β : ℝ)
    (Λ : Finset (Site d)) {A : Set (Config d n)} (hA : MeasurableSet A) :
    Measurable (fun ω : Config d n => zeroFieldGibbsKernel β Λ ω A) := by
  have hglue := idContinuous_glue_prod (d := d) (n := n) Λ
  have hE := (idContinuous_edgeEnergy (d := d) (n := n) β Λ).comp hglue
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
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
      ENNReal.toReal_ofReal (integral_nonneg fun _ => (Real.exp_pos _).le)]
  have hZ_meas : Measurable (fun ω : Config d n =>
      ∫ σ, Real.exp (edgeEnergy β Λ (glue Λ σ ω)) ∂(refMeasure Λ n)) := by
    rw [funext hZ_eq]
    exact ENNReal.measurable_toReal.comp
      ((ENNReal.continuous_ofReal.measurable.comp
        (Real.continuous_exp.measurable.comp hE.measurable)).lintegral_prod_right')
  let S : Set (Config d n × (Λ → Spin n)) := (fun p => glue Λ p.2 p.1) ⁻¹' A
  let F : Config d n × (Λ → Spin n) → ℝ≥0∞ :=
    S.indicator (fun p =>
      ENNReal.ofReal (Real.exp (edgeEnergy β Λ (glue Λ p.2 p.1)) /
        ∫ σ, Real.exp (edgeEnergy β Λ (glue Λ σ p.1)) ∂(refMeasure Λ n)))
  have hF_meas : Measurable F :=
    (ENNReal.continuous_ofReal.measurable.comp
      ((Real.continuous_exp.measurable.comp hE.measurable).div
        (hZ_meas.comp measurable_fst))).indicator (hglue.measurable hA)
  have hfun : (fun ω : Config d n => zeroFieldGibbsKernel β Λ ω A) =
      fun ω => ∫⁻ σ, F (ω, σ) ∂(refMeasure Λ n) := by
    funext ω
    rw [zeroFieldGibbsKernel, Measure.map_apply (continuous_glue Λ ω).measurable hA,
      zeroFieldGibbsInterior, tilted_apply' (refMeasure Λ n) _ ((continuous_glue Λ ω).measurable hA),
      ← lintegral_indicator ((continuous_glue Λ ω).measurable hA)]
    congr 1
  rw [hfun]
  exact hF_meas.lintegral_prod_right'

lemma measurable_zeroFieldGibbsKernel {d n : ℕ} [NeZero n] (β : ℝ) (Λ : Finset (Site d)) :
    Measurable (zeroFieldGibbsKernel (d := d) (n := n) β Λ) :=
  Measure.measurable_of_measurable_coe _ fun _ hA => idMeasurable_zeroFieldGibbsKernel_apply β Λ hA

theorem zeroFieldGibbsKernel_rotateConfig_apply {d n : ℕ} [NeZero n] (β : ℝ)
    (Λ : Finset (Site d)) (R : Vec n ≃ₗᵢ[ℝ] Vec n) (ω : Config d n)
    {A : Set (Config d n)} (hA : MeasurableSet A) :
    zeroFieldGibbsKernel β Λ (rotateConfig R ω) A =
      zeroFieldGibbsKernel β Λ ω (rotateConfig R ⁻¹' A) := by
  let rotΛ : (Λ → Spin n) → (Λ → Spin n) := fun σ x => rotateSpin R (σ x)
  have hrotΛ_m : Measurable rotΛ :=
    measurable_pi_iff.mpr fun x => (measurable_rotateSpin R).comp (measurable_pi_apply x)
  have hE_eq : ∀ σ : Λ → Spin n,
      edgeEnergy β Λ (glue Λ (rotΛ σ) (rotateConfig R ω)) = edgeEnergy β Λ (glue Λ σ ω) :=
    fun σ => by rw [← idRotateConfig_glue, idEdgeEnergy_rotateConfig]
  have hZ_eq :
      ∫ σ, Real.exp (edgeEnergy β Λ (glue Λ σ (rotateConfig R ω))) ∂(refMeasure Λ n) =
        ∫ σ, Real.exp (edgeEnergy β Λ (glue Λ σ ω)) ∂(refMeasure Λ n) := by
    have hcont : Continuous (fun σ : Λ → Spin n =>
        Real.exp (edgeEnergy β Λ (glue Λ σ (rotateConfig R ω)))) :=
      Real.continuous_exp.comp (continuous_edgeEnergy_glue β Λ (rotateConfig R ω))
    conv_lhs => rw [← idRefMeasure_map_rotate Λ R]
    rw [integral_map hrotΛ_m.aemeasurable hcont.aestronglyMeasurable]
    congr 1; funext σ; rw [hE_eq σ]
  set S₁ : Set (Λ → Spin n) := (fun σ => glue Λ σ (rotateConfig R ω)) ⁻¹' A
  set S₀ : Set (Λ → Spin n) := (fun σ => glue Λ σ ω) ⁻¹' (rotateConfig R ⁻¹' A)
  have hS₁ : MeasurableSet S₁ := (continuous_glue Λ (rotateConfig R ω)).measurable hA
  have hS₀ : MeasurableSet S₀ :=
    (continuous_glue Λ ω).measurable ((idContinuous_rotateConfig R).measurable hA)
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
      simp only [S₁, S₀, rotΛ, Set.mem_preimage, ← idRotateConfig_glue]
    by_cases h : σ ∈ S₀
    · simp only [Set.indicator, h, hmem.mpr h, ↓reduceIte, f₁, f₀, hE_eq, hZ_eq]
    · have h' : rotΛ σ ∉ S₁ := fun hc => h (hmem.mp hc)
      simp only [Set.indicator, h, h', ↓reduceIte]
  calc zeroFieldGibbsKernel β Λ (rotateConfig R ω) A
      = zeroFieldGibbsInterior β Λ (rotateConfig R ω) S₁ :=
        Measure.map_apply (continuous_glue Λ (rotateConfig R ω)).measurable hA
    _ = ∫⁻ σ in S₁, f₁ σ ∂(refMeasure Λ n) := tilted_apply' (refMeasure Λ n) _ hS₁
    _ = ∫⁻ σ, S₁.indicator f₁ σ ∂(refMeasure Λ n) := (lintegral_indicator hS₁ f₁).symm
    _ = ∫⁻ σ, S₁.indicator f₁ σ ∂((refMeasure Λ n).map rotΛ) := by rw [idRefMeasure_map_rotate Λ R]
    _ = ∫⁻ σ, S₁.indicator f₁ (rotΛ σ) ∂(refMeasure Λ n) := lintegral_map (hf₁.indicator hS₁) hrotΛ_m
    _ = ∫⁻ σ, S₀.indicator f₀ σ ∂(refMeasure Λ n) := by congr 1; funext σ; exact hind σ
    _ = ∫⁻ σ in S₀, f₀ σ ∂(refMeasure Λ n) := lintegral_indicator hS₀ f₀
    _ = zeroFieldGibbsInterior β Λ ω S₀ := (tilted_apply' (refMeasure Λ n) _ hS₀).symm
    _ = zeroFieldGibbsKernel β Λ ω (rotateConfig R ⁻¹' A) :=
        (Measure.map_apply (continuous_glue Λ ω).measurable
          ((idContinuous_rotateConfig R).measurable hA)).symm

theorem zeroFieldGibbsKernel_map_rotateConfig {d n : ℕ} [NeZero n] (β : ℝ)
    (Λ : Finset (Site d)) (R : Vec n ≃ₗᵢ[ℝ] Vec n) (ω : Config d n) :
    (zeroFieldGibbsKernel β Λ ω).map (rotateConfig R) =
      zeroFieldGibbsKernel β Λ (rotateConfig R ω) := by
  ext A hA
  rw [Measure.map_apply (idContinuous_rotateConfig R).measurable hA,
    zeroFieldGibbsKernel_rotateConfig_apply β Λ R ω hA]

theorem idIsZeroFieldGibbsState_map_rotateConfig {d n : ℕ} [NeZero n] (β : ℝ)
    (μ : Measure (Config d n)) (hG : IsZeroFieldGibbsState β μ) (R : Vec n ≃ₗᵢ[ℝ] Vec n) :
    IsZeroFieldGibbsState β (μ.map (rotateConfig R)) := by
  rcases hG with ⟨hprob, hdlr⟩
  have hRm : Measurable (rotateConfig (d := d) R) := (idContinuous_rotateConfig R).measurable
  refine ⟨idIsProb_map hRm, fun Λ A hA => ?_⟩
  rw [Measure.map_apply hRm hA, hdlr Λ (rotateConfig R ⁻¹' A) (hRm hA),
    lintegral_map (idMeasurable_zeroFieldGibbsKernel_apply β Λ hA) hRm]
  congr 1; funext ω
  exact (zeroFieldGibbsKernel_rotateConfig_apply β Λ R ω hA).symm

theorem isStationary_map_rotateConfig {d n : ℕ} (μ : Measure (Config d n))
    (hS : IsStationary μ) (R : Vec n ≃ₗᵢ[ℝ] Vec n) :
    IsStationary (μ.map (rotateConfig R)) := by
  intro z
  have hRm : Measurable (rotateConfig (d := d) R) := (idContinuous_rotateConfig R).measurable
  rw [Measure.map_map (idContinuous_shiftSite z).measurable hRm]
  have hcomp : shiftSite z ∘ rotateConfig R = rotateConfig R ∘ shiftSite z := by ext ω x : 2; rfl
  rw [hcomp, ← Measure.map_map hRm (idContinuous_shiftSite z).measurable, hS z]

theorem transverseBound_map_rotateConfig {d n : ℕ} [NeZero n] (β : ℝ)
    (η : Measure (Config d n)) [IsProbabilityMeasure η]
    (u : Spin n) (hTB : TransverseBound β η u) (R : Vec n ≃ₗᵢ[ℝ] Vec n) :
    TransverseBound β (η.map (rotateConfig R)) (rotateSpin R u) := by
  intro D hD v' hv' f hf_cont hf_mono
  let v : Spin n := rotateSpin R.symm v'
  have hRv : rotateSpin R v = v' := rotateSpin_apply_symm R v'
  have huv : spinDot u v = 0 := by
    rw [← idSpinDot_rotateSpin R u v, hRv]; exact hv'
  let q_u : Config d n → (D → ℝ) := fun ω x => Real.sqrt (1 - (spinDot u (ω x)) ^ 2)
  let q_Ru : Config d n → (D → ℝ) := fun ω x => Real.sqrt (1 - (spinDot (rotateSpin R u) (ω x)) ^ 2)
  have hq_cont : Continuous (fun ω : Config d n => f (q_Ru ω)) :=
    hf_cont.comp (continuous_pi fun x => Real.continuous_sqrt.comp
      (continuous_const.sub ((continuous_spinDot.comp
        (continuous_const.prodMk (continuous_apply x.1))).pow 2)))
  have hq_comp : ∀ ω : Config d n, q_Ru (rotateConfig R ω) = q_u ω := by
    intro ω; ext x; dsimp only [q_Ru, q_u, rotateConfig]; rw [idSpinDot_rotateSpin]
  have hRm : Measurable (rotateConfig (d := d) R) := (idContinuous_rotateConfig R).measurable
  have hL : ∫ ω', f (q_Ru ω') ∂(η.map (rotateConfig R)) = ∫ ω, f (q_u ω) ∂η := by
    rw [integral_map hRm.aemeasurable hq_cont.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun ω => by dsimp only; rw [hq_comp])
  have hK_eq : zeroFieldGibbsKernel β D (fun _ : Site d => v') =
      (zeroFieldGibbsKernel β D (fun _ : Site d => v)).map (rotateConfig R) := by
    rw [zeroFieldGibbsKernel_map_rotateConfig]
    congr 1; funext _; exact hRv.symm
  have hR_int : ∫ ω', f (q_Ru ω') ∂(zeroFieldGibbsKernel β D (fun _ => v')) =
      ∫ ω, f (q_u ω) ∂(zeroFieldGibbsKernel β D (fun _ => v)) := by
    rw [hK_eq, integral_map hRm.aemeasurable hq_cont.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun ω => by dsimp only; rw [hq_comp])
  change (∫ ω', f (q_Ru ω') ∂(η.map (rotateConfig R))) ≤
    (∫ ω', f (q_Ru ω') ∂(zeroFieldGibbsKernel β D (fun _ => v')))
  rw [hL, hR_int]
  exact hTB D hD v huv f hf_cont hf_mono

/-! ### 2. Lattice Cubes, Boundary Sums, and DLR Tower / Integral Identities -/

lemma isLatticeCube_box {d : ℕ} (L : ℕ) : IsLatticeCube (box (d := d) L) := by
  refine ⟨fun _ => -(L : ℤ), 2 * L, ?_⟩
  have h : -(L : ℤ) + 2 * (L : ℤ) = (L : ℤ) := by omega
  push_cast
  simp only [box, h]

lemma isLatticeCube_shiftedBox {d : ℕ} (x : Site d) (L : ℕ) :
    IsLatticeCube (shiftedBox x L) := by
  refine ⟨fun i => x i - (L : ℤ), 2 * L, ?_⟩
  ext y
  simp only [shiftedBox, box, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨w, hw, rfl⟩
    intro i; specialize hw i; dsimp; omega
  · intro hy
    refine ⟨y - x, fun i => ?_, by ext i; dsimp; omega⟩
    specialize hy i; dsimp at hy ⊢; omega

lemma nnNeighbors_symm {d : ℕ} {x y : Site d} :
    y ∈ nnNeighbors x ↔ x ∈ nnNeighbors y := by
  have h1 : ∀ {a b : Site d}, b ∈ nnNeighbors a → a ∈ nnNeighbors b := by
    intro a b hab
    simp only [nnNeighbors, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at hab ⊢
    rcases hab with ⟨i, rfl | rfl⟩
    · exact ⟨i, Or.inr (by ext j; dsimp; omega)⟩
    · exact ⟨i, Or.inl (by ext j; dsimp; omega)⟩
  exact ⟨h1, h1⟩

/-- Free-boundary internal edge energy `β ∑_{e ∈ internalEdges Λ} S_x · S_y`. -/
def idFreeEdgeEnergy {d n : ℕ} (β : ℝ) (Λ : Finset (Site d)) (σ : Λ → Spin n) : ℝ :=
  β * ∑ e ∈ internalEdges Λ, Sym2.lift ⟨freeEdgeDot Λ σ, freeEdgeDot_symm Λ σ⟩ e

/-- Boundary edge energy `β ∑_{e ∈ boundaryEdges Λ} (glue Λ σ ω)_x · (glue Λ σ ω)_y`. -/
def idBdryEdgeEnergy {d n : ℕ} (β : ℝ) (Λ : Finset (Site d))
    (σ : Λ → Spin n) (ω : Config d n) : ℝ :=
  β * ∑ e ∈ boundaryEdges Λ,
    Sym2.lift ⟨fun x y => spinDot (glue Λ σ ω x) (glue Λ σ ω y),
      fun _ _ => spinDot_symm _ _⟩ e

lemma edgeEnergy_glue_eq_idFree_add_idBdry {d n : ℕ} (β : ℝ) (Λ : Finset (Site d))
    (σ : Λ → Spin n) (ω : Config d n) :
    edgeEnergy β Λ (glue Λ σ ω) = idFreeEdgeEnergy β Λ σ + idBdryEdgeEnergy β Λ σ ω := by
  unfold edgeEnergy idFreeEdgeEnergy idBdryEdgeEnergy
  rw [← mul_add]; congr 1
  unfold internalEdges boundaryEdges
  rw [← Finset.sum_filter_add_sum_filter_not (touchingEdges Λ) (fun e => ∀ v ∈ e, v ∈ Λ)]
  refine congrArg (· + _) (Finset.sum_congr rfl fun e he => ?_)
  have hall : ∀ v ∈ e, v ∈ Λ := (Finset.mem_filter.mp he).2
  induction e using Sym2.ind with
  | _ x y =>
    have hx : x ∈ Λ := hall x (Sym2.mem_iff.mpr (Or.inl rfl))
    have hy : y ∈ Λ := hall y (Sym2.mem_iff.mpr (Or.inr rfl))
    simp [freeEdgeDot, glue, hx, hy]

/-- Exact bijection between `boundaryEdges Λ` and pairs `(x ∈ Λ, y ∈ nnNeighbors x \ Λ)`. -/
lemma idBdryEdgeEnergy_eq_sum_extNeighbors {d n : ℕ} (β : ℝ) (Λ : Finset (Site d))
    (σ : Λ → Spin n) (ω : Config d n) :
    idBdryEdgeEnergy β Λ σ ω =
      ∑ x : Λ, ∑ y ∈ nnNeighbors x.1 \ Λ, β * spinDot (σ x) (ω y) := by
  unfold idBdryEdgeEnergy
  let P : Finset (Λ × Site d) :=
    (Finset.univ : Finset Λ).biUnion (fun x => (nnNeighbors x.1 \ Λ).image (fun y => (x, y)))
  have himg : P.image (fun p => s(p.1.1, p.2)) = boundaryEdges Λ := by
    ext e
    constructor
    · intro he
      rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩
      rcases Finset.mem_biUnion.mp hp with ⟨x', _, hy'⟩
      rcases Finset.mem_image.mp hy' with ⟨y', hy'_mem, rfl⟩
      rcases Finset.mem_sdiff.mp hy'_mem with ⟨hy_nn, hy_not⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨x'.1, x'.2,
        Finset.mem_image.mpr ⟨y', hy_nn, rfl⟩⟩,
        fun hall => hy_not (hall y' (Sym2.mem_mk_right _ _))⟩
    · intro he
      rcases Finset.mem_filter.mp he with ⟨het, hnot⟩
      rcases Finset.mem_biUnion.mp het with ⟨x, hx, hye⟩
      rcases Finset.mem_image.mp hye with ⟨y, hy_nn, rfl⟩
      have hy_not : y ∉ Λ := fun hy => hnot fun v hv => by
        rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
      exact Finset.mem_image.mpr ⟨(⟨x, hx⟩, y),
        Finset.mem_biUnion.mpr ⟨⟨x, hx⟩, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨y, Finset.mem_sdiff.mpr ⟨hy_nn, hy_not⟩, rfl⟩⟩,
        rfl⟩
  have hinj : Set.InjOn (fun p : Λ × Site d => s(p.1.1, p.2)) (P : Set (Λ × Site d)) := by
    rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ heq
    have hy₁_not : y₁ ∉ Λ := by
      rcases Finset.mem_biUnion.mp hp₁ with ⟨_, _, hy⟩
      rcases Finset.mem_image.mp hy with ⟨_, hmem, heq'⟩
      rw [← (Prod.mk.inj heq').2]; exact (Finset.mem_sdiff.mp hmem).2
    have hy₂_not : y₂ ∉ Λ := by
      rcases Finset.mem_biUnion.mp hp₂ with ⟨_, _, hy⟩
      rcases Finset.mem_image.mp hy with ⟨_, hmem, heq'⟩
      rw [← (Prod.mk.inj heq').2]; exact (Finset.mem_sdiff.mp hmem).2
    rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hxy, _⟩
    · exact Prod.ext (Subtype.ext hx) hy
    · dsimp only at hxy; rw [← hxy] at hy₂_not; exact (hy₂_not x₁.2).elim
  rw [← himg, Finset.sum_image hinj, Finset.mul_sum]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hy_not : y ∉ Λ := (Finset.mem_sdiff.mp hy).2
    simp [glue, x.2, hy_not]
  · intro x₁ _ x₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
    rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨_, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm

/-- Generic integral identity from `m.bind K = m` for any bounded measurable `G`. -/
lemma integral_of_bind_eq {α : Type*} [MeasurableSpace α]
    (m : Measure α) [IsProbabilityMeasure m]
    (K : α → Measure α) [∀ a, IsProbabilityMeasure (K a)]
    (hK : Measurable K) (hbind : m.bind K = m)
    {G : α → ℝ} (hG_m : Measurable G) (B : ℝ) (hG_bd : ∀ a, |G a| ≤ B) :
    ∫ a, (∫ x, G x ∂(K a)) ∂m = ∫ x, G x ∂m := by
  let G₀ : α → ℝ := fun x => G x + |B|
  have hG₀_m : Measurable G₀ := hG_m.add measurable_const
  have hG₀_nn : ∀ x, 0 ≤ G₀ x := fun x => by
    dsimp only [G₀]; linarith [(abs_le.mp ((hG_bd x).trans (le_abs_self B))).1]
  have hG₀_le : ∀ x, G₀ x ≤ 2 * |B| := fun x => by
    dsimp only [G₀]; linarith [(abs_le.mp ((hG_bd x).trans (le_abs_self B))).2]
  have hint_ν : ∀ ν : Measure α, IsProbabilityMeasure ν → Integrable G₀ ν := fun ν _ =>
    Integrable.of_bound hG₀_m.aestronglyMeasurable (2 * |B|)
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hG₀_nn x)]; exact hG₀_le x)
  have hK_G₀_eq : ∀ a : α, ENNReal.ofReal (∫ x, G₀ x ∂(K a)) =
      ∫⁻ x, ENNReal.ofReal (G₀ x) ∂(K a) := fun a =>
    ofReal_integral_eq_lintegral_ofReal (hint_ν (K a) inferInstance) (Eventually.of_forall hG₀_nn)
  have hKG₀_m : Measurable (fun a : α => ∫ x, G₀ x ∂(K a)) := by
    have hfn : (fun a : α => ∫ x, G₀ x ∂(K a)) =
        fun a => (∫⁻ x, ENNReal.ofReal (G₀ x) ∂(K a)).toReal := by
      funext a; rw [← hK_G₀_eq a, ENNReal.toReal_ofReal (integral_nonneg hG₀_nn)]
    rw [hfn]
    exact ENNReal.measurable_toReal.comp
      ((Measure.measurable_lintegral (ENNReal.continuous_ofReal.measurable.comp hG₀_m)).comp hK)
  have hKG₀_int : Integrable (fun a : α => ∫ x, G₀ x ∂(K a)) m :=
    Integrable.of_bound hKG₀_m.aestronglyMeasurable (2 * |B|)
      (Eventually.of_forall fun a => by
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg hG₀_nn)]
        calc ∫ x, G₀ x ∂(K a) ≤ ∫ _, 2 * |B| ∂(K a) :=
              integral_mono (hint_ν (K a) inferInstance) (integrable_const _) hG₀_le
          _ = 2 * |B| := by simp)
  have hofReal_eq : ENNReal.ofReal (∫ a, (∫ x, G₀ x ∂(K a)) ∂m) =
      ENNReal.ofReal (∫ x, G₀ x ∂m) := by
    rw [ofReal_integral_eq_lintegral_ofReal hKG₀_int
      (Eventually.of_forall fun a => integral_nonneg hG₀_nn)]
    simp_rw [hK_G₀_eq]
    rw [← Measure.lintegral_bind hK.aemeasurable
      (by rw [hbind]; exact (ENNReal.continuous_ofReal.measurable.comp hG₀_m).aemeasurable),
      hbind,
      ← ofReal_integral_eq_lintegral_ofReal (hint_ν m inferInstance) (Eventually.of_forall hG₀_nn)]
  have hG₀_eq : ∫ a, (∫ x, G₀ x ∂(K a)) ∂m = ∫ x, G₀ x ∂m := by
    have h1 := congrArg ENNReal.toReal hofReal_eq
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun a => integral_nonneg hG₀_nn),
      ENNReal.toReal_ofReal (integral_nonneg hG₀_nn)] at h1
  have hG_int_ν : ∀ ν : Measure α, IsProbabilityMeasure ν → Integrable G ν := fun ν _ =>
    Integrable.of_bound hG_m.aestronglyMeasurable |B|
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact (hG_bd x).trans (le_abs_self B))
  have hKG_int : Integrable (fun a : α => ∫ x, G x ∂(K a)) m := by
    have hfn : (fun a : α => ∫ x, G x ∂(K a)) = fun a => (∫ x, G₀ x ∂(K a)) - |B| := by
      funext a
      dsimp only [G₀]
      rw [integral_add (hG_int_ν (K a) inferInstance) (integrable_const _)]
      simp
    rw [hfn]; exact hKG₀_int.sub (integrable_const _)
  have hL : ∫ a, (∫ x, G₀ x ∂(K a)) ∂m = (∫ a, (∫ x, G x ∂(K a)) ∂m) + |B| := by
    have hfn : (fun a : α => ∫ x, G₀ x ∂(K a)) = fun a => (∫ x, G x ∂(K a)) + |B| := by
      funext a
      dsimp only [G₀]
      rw [integral_add (hG_int_ν (K a) inferInstance) (integrable_const _)]
      simp
    rw [hfn, integral_add hKG_int (integrable_const _)]
    simp
  have hR : ∫ x, G₀ x ∂m = (∫ x, G x ∂m) + |B| := by
    dsimp only [G₀]
    rw [integral_add (hG_int_ν m inferInstance) (integrable_const _)]
    simp
  linarith

theorem zeroFieldGibbsState_bind_eq {d n : ℕ} [NeZero n] (β : ℝ)
    (Λ : Finset (Site d)) (η : Measure (Config d n)) (hG : IsZeroFieldGibbsState β η) :
    η.bind (zeroFieldGibbsKernel β Λ) = η := by
  ext A hA
  rw [Measure.bind_apply hA (measurable_zeroFieldGibbsKernel β Λ).aemeasurable, ← hG.2 Λ A hA]

theorem integral_zeroFieldGibbsState_kernel {d n : ℕ} [NeZero n] (β : ℝ)
    (Λ : Finset (Site d)) (η : Measure (Config d n)) (hG : IsZeroFieldGibbsState β η)
    {G : Config d n → ℝ} (hG_m : Measurable G) (B : ℝ) (hG_bd : ∀ ω, |G ω| ≤ B) :
    ∫ ω, (∫ ω', G ω' ∂(zeroFieldGibbsKernel β Λ ω)) ∂η = ∫ ω, G ω ∂η := by
  have : IsProbabilityMeasure η := hG.1
  exact integral_of_bind_eq η (zeroFieldGibbsKernel β Λ) (measurable_zeroFieldGibbsKernel β Λ)
    (zeroFieldGibbsState_bind_eq β Λ η hG) hG_m B hG_bd

/-- Splitting map `(Λ₁ → Spin n) × ({x : Λ₂ // x.1 ∉ Λ₁} → Spin n) → (Λ₂ → Spin n)` for `Λ₁ ⊆ Λ₂`. -/
def splitSubvol {d n : ℕ} {Λ₁ Λ₂ : Finset (Site d)}
    (p : (Λ₁ → Spin n) × ({x : Λ₂ // x.1 ∉ Λ₁} → Spin n)) : Λ₂ → Spin n :=
  fun x => if hx : x.1 ∈ Λ₁ then p.1 ⟨x.1, hx⟩ else p.2 ⟨x, hx⟩

lemma continuous_splitSubvol {d n : ℕ} {Λ₁ Λ₂ : Finset (Site d)} :
    Continuous (splitSubvol (d := d) (n := n) (Λ₁ := Λ₁) (Λ₂ := Λ₂)) := by
  refine continuous_pi fun x => ?_
  unfold splitSubvol
  by_cases hx : x.1 ∈ Λ₁
  · simp only [hx, ↓reduceDIte]; exact (continuous_apply (⟨x.1, hx⟩ : Λ₁)).comp continuous_fst
  · simp only [hx, ↓reduceDIte]
    exact (continuous_apply (⟨x, hx⟩ : {y : Λ₂ // y.1 ∉ Λ₁})).comp continuous_snd

lemma refMeasure_eq_map_splitSubvol {d n : ℕ} [NeZero n]
    {Λ₁ Λ₂ : Finset (Site d)} (hsub : Λ₁ ⊆ Λ₂) :
    ((refMeasure Λ₁ n).prod (Measure.pi fun _ : {x : Λ₂ // x.1 ∉ Λ₁} => uniformSpin n)).map
      (splitSubvol (Λ₁ := Λ₁) (Λ₂ := Λ₂)) = refMeasure Λ₂ n := by
  let R := {x : Λ₂ // x.1 ∉ Λ₁}
  let μR : Measure (R → Spin n) := Measure.pi fun _ : R => uniformSpin n
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply continuous_splitSubvol.measurable (MeasurableSet.univ_pi hs)]
  have hpre : (splitSubvol (Λ₁ := Λ₁) (Λ₂ := Λ₂)) ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun x : Λ₁ => s ⟨x.1, hsub x.2⟩) ×ˢ (Set.univ.pi fun y : R => s y.1) := by
    ext ⟨σ₁, σ₂⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod, splitSubvol]
    constructor
    · intro h
      refine ⟨fun x => ?_, fun y => ?_⟩
      · have hx := h ⟨x.1, hsub x.2⟩; simp only [x.2, ↓reduceDIte] at hx; exact hx
      · have hy := h y.1; simp only [y.2, ↓reduceDIte] at hy; exact hy
    · rintro ⟨h1, h2⟩ x
      by_cases hx : x.1 ∈ Λ₁
      · simp only [hx, ↓reduceDIte]; exact h1 ⟨x.1, hx⟩
      · simp only [hx, ↓reduceDIte]; exact h2 ⟨x, hx⟩
  rw [hpre, Measure.prod_prod, refMeasure, Measure.pi_pi, Measure.pi_pi]
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun x : Λ₂ => x.1 ∈ Λ₁)
    (fun x : Λ₂ => uniformSpin n (s x))]
  congr 1
  exact Finset.prod_bij (fun (x : Λ₁) _ => (⟨⟨x.1, hsub x.2⟩, x.2⟩ : {x : Λ₂ // x.1 ∈ Λ₁}))
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Subtype.ext (congrArg (fun z => z.1.1) h))
    (fun y _ => ⟨⟨y.1.1, y.2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ => rfl)

lemma touchingEdges_mono {d : ℕ} {Λ₁ Λ₂ : Finset (Site d)} (hsub : Λ₁ ⊆ Λ₂) :
    touchingEdges Λ₁ ⊆ touchingEdges Λ₂ := by
  intro e he
  simp only [touchingEdges, Finset.mem_biUnion, Finset.mem_image] at he ⊢
  rcases he with ⟨x, hx, y, hy, rfl⟩
  exact ⟨x, hsub hx, y, hy, rfl⟩

lemma not_mem_of_mem_touchingEdges_sdiff {d : ℕ} {Λ₁ Λ₂ : Finset (Site d)}
    {e : Sym2 (Site d)} (he : e ∈ touchingEdges Λ₂ \ touchingEdges Λ₁)
    {v : Site d} (hv : v ∈ e) : v ∉ Λ₁ := by
  rcases Finset.mem_sdiff.mp he with ⟨he2, he1⟩
  simp only [touchingEdges, Finset.mem_biUnion, Finset.mem_image] at he2
  rcases he2 with ⟨x, _, y, hxy, rfl⟩
  intro hv1
  apply he1
  simp only [touchingEdges, Finset.mem_biUnion, Finset.mem_image]
  rcases Sym2.mem_iff.mp hv with rfl | rfl
  · exact ⟨v, hv1, y, hxy, rfl⟩
  · exact ⟨v, hv1, x, nnNeighbors_symm.mp hxy, Sym2.eq_swap⟩

/-- Finite-volume Giry-monad DLR consistency (`Λ₁ ⊆ Λ₂`). -/
theorem zeroFieldGibbsKernel_bind_tower {d n : ℕ} [NeZero n]
    (β : ℝ) {Λ₁ Λ₂ : Finset (Site d)} (hsub : Λ₁ ⊆ Λ₂) (b : Config d n) :
    (zeroFieldGibbsKernel β Λ₂ b).bind (zeroFieldGibbsKernel β Λ₁) =
      zeroFieldGibbsKernel β Λ₂ b := by
  let R := {x : Λ₂ // x.1 ∉ Λ₁}
  let μ₁ := refMeasure Λ₁ n
  let μR : Measure (R → Spin n) := Measure.pi fun _ : R => uniformSpin n
  let extR : (R → Spin n) → Config d n := fun σ₂ x =>
    if hx2 : x ∈ Λ₂ then (if hx1 : x ∈ Λ₁ then b x else σ₂ ⟨⟨x, hx2⟩, hx1⟩) else b x
  have hcont_extR : Continuous extR := by
    refine continuous_pi fun x => ?_
    unfold extR
    by_cases hx2 : x ∈ Λ₂
    · by_cases hx1 : x ∈ Λ₁
      · simp only [hx2, hx1, ↓reduceDIte]; exact continuous_const
      · simp only [hx2, hx1, ↓reduceDIte]; exact continuous_apply (⟨⟨x, hx2⟩, hx1⟩ : R)
    · simp only [hx2, ↓reduceDIte]; exact continuous_const
  have hglue_eq : ∀ (σ₁ : Λ₁ → Spin n) (σ₂ : R → Spin n),
      glue Λ₁ σ₁ (extR σ₂) = glue Λ₂ (splitSubvol (σ₁, σ₂)) b := by
    intro σ₁ σ₂; ext x : 1
    unfold glue extR splitSubvol
    by_cases hx1 : x ∈ Λ₁
    · simp [hx1, hsub hx1]
    · by_cases hx2 : x ∈ Λ₂ <;> simp [hx1, hx2]
  have hglue_ignore : ∀ (σ₁ τ₁ : Λ₁ → Spin n) (σ₂ : R → Spin n),
      glue Λ₁ σ₁ (glue Λ₂ (splitSubvol (τ₁, σ₂)) b) = glue Λ₁ σ₁ (extR σ₂) := by
    intro σ₁ τ₁ σ₂; ext x : 1
    unfold glue extR splitSubvol
    by_cases hx1 : x ∈ Λ₁
    · simp [hx1]
    · by_cases hx2 : x ∈ Λ₂ <;> simp [hx1, hx2]
  have hK₁_ignore : ∀ (τ₁ : Λ₁ → Spin n) (σ₂ : R → Spin n),
      zeroFieldGibbsKernel β Λ₁ (glue Λ₂ (splitSubvol (τ₁, σ₂)) b) =
        zeroFieldGibbsKernel β Λ₁ (extR σ₂) := by
    intro τ₁ σ₂
    ext A hA
    rw [zeroFieldGibbsKernel, zeroFieldGibbsKernel,
      Measure.map_apply (continuous_glue Λ₁ _).measurable hA,
      Measure.map_apply (continuous_glue Λ₁ _).measurable hA]
    simp_rw [zeroFieldGibbsInterior, hglue_ignore _ τ₁ σ₂]
  let E_rest : (R → Spin n) → ℝ := fun σ₂ =>
    β * ∑ e ∈ touchingEdges Λ₂ \ touchingEdges Λ₁,
      Sym2.lift ⟨fun x y => spinDot (extR σ₂ x) (extR σ₂ y), fun _ _ => spinDot_symm _ _⟩ e
  have hE_rest_cont : Continuous E_rest :=
    continuous_const.mul (continuous_finsetSum _ fun e _ =>
      Sym2.ind (fun x y => continuous_spinDot.comp
        (((continuous_apply x).comp hcont_extR).prodMk ((continuous_apply y).comp hcont_extR))) e)
  have hE_split : ∀ (σ₁ : Λ₁ → Spin n) (σ₂ : R → Spin n),
      edgeEnergy β Λ₂ (glue Λ₂ (splitSubvol (σ₁, σ₂)) b) =
        edgeEnergy β Λ₁ (glue Λ₁ σ₁ (extR σ₂)) + E_rest σ₂ := by
    intro σ₁ σ₂
    rw [← hglue_eq σ₁ σ₂]
    unfold edgeEnergy E_rest
    rw [← mul_add]; congr 1
    rw [← Finset.sum_sdiff (touchingEdges_mono hsub), add_comm]
    congr 1
    refine Finset.sum_congr rfl fun e he => ?_
    induction e using Sym2.ind with
    | _ x y =>
      have hx1 : x ∉ Λ₁ := not_mem_of_mem_touchingEdges_sdiff he (Sym2.mem_mk_left _ _)
      have hy1 : y ∉ Λ₁ := not_mem_of_mem_touchingEdges_sdiff he (Sym2.mem_mk_right _ _)
      simp [glue, hx1, hy1]
  let Z₂ : ℝ := ∫ σ : Λ₂ → Spin n, Real.exp (edgeEnergy β Λ₂ (glue Λ₂ σ b)) ∂(refMeasure Λ₂ n)
  let Z₁ : (R → Spin n) → ℝ := fun σ₂ =>
    ∫ σ₁ : Λ₁ → Spin n, Real.exp (edgeEnergy β Λ₁ (glue Λ₁ σ₁ (extR σ₂))) ∂μ₁
  have hZ₁_pos : ∀ σ₂ : R → Spin n, 0 < Z₁ σ₂ := fun σ₂ =>
    integral_exp_pos ((Real.continuous_exp.comp (continuous_edgeEnergy_glue β Λ₁ (extR σ₂))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  have hZ₁_eq_lint : ∀ σ₂ : R → Spin n,
      ENNReal.ofReal (Z₁ σ₂) =
        ∫⁻ σ₁ : Λ₁ → Spin n, ENNReal.ofReal (Real.exp (edgeEnergy β Λ₁ (glue Λ₁ σ₁ (extR σ₂)))) ∂μ₁ :=
    fun σ₂ => ofReal_integral_eq_lintegral_ofReal
      ((Real.continuous_exp.comp (continuous_edgeEnergy_glue β Λ₁ (extR σ₂))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)
  ext A hA
  have hK₁_m : Measurable (fun ω : Config d n => zeroFieldGibbsKernel β Λ₁ ω A) :=
    idMeasurable_zeroFieldGibbsKernel_apply β Λ₁ hA
  have hw_m : Measurable (fun σ : Λ₂ → Spin n =>
      ENNReal.ofReal (Real.exp (edgeEnergy β Λ₂ (glue Λ₂ σ b)) /
        ∫ x : Λ₂ → Spin n, Real.exp (edgeEnergy β Λ₂ (glue Λ₂ x b)) ∂(refMeasure Λ₂ n))) :=
    ENNReal.continuous_ofReal.measurable.comp
      ((Real.continuous_exp.comp (continuous_edgeEnergy_glue β Λ₂ b)).measurable.div_const _)
  have hK₁_glue_m : Measurable (fun σ : Λ₂ → Spin n =>
      zeroFieldGibbsKernel β Λ₁ (glue Λ₂ σ b) A) :=
    hK₁_m.comp (continuous_glue Λ₂ b).measurable
  rw [Measure.bind_apply hA (measurable_zeroFieldGibbsKernel β Λ₁).aemeasurable,
    zeroFieldGibbsKernel, lintegral_map hK₁_m (continuous_glue Λ₂ b).measurable,
    Measure.map_apply (continuous_glue Λ₂ b).measurable hA,
    zeroFieldGibbsInterior, tilted_apply' (refMeasure Λ₂ n) _ ((continuous_glue Λ₂ b).measurable hA),
    Measure.tilted,
    lintegral_withDensity_eq_lintegral_mul _ hw_m hK₁_glue_m]
  have href := refMeasure_eq_map_splitSubvol (n := n) hsub
  have hL_m : Measurable (fun σ : Λ₂ → Spin n =>
      ENNReal.ofReal (Real.exp (edgeEnergy β Λ₂ (glue Λ₂ σ b)) / Z₂) *
        zeroFieldGibbsKernel β Λ₁ (glue Λ₂ σ b) A) :=
    hw_m.mul (hK₁_m.comp (continuous_glue Λ₂ b).measurable)
  have hR_m : Measurable (((fun σ : Λ₂ → Spin n => glue Λ₂ σ b) ⁻¹' A).indicator
      (fun σ : Λ₂ → Spin n => ENNReal.ofReal (Real.exp (edgeEnergy β Λ₂ (glue Λ₂ σ b)) / Z₂))) :=
    hw_m.indicator ((continuous_glue Λ₂ b).measurable hA)
  rw [← lintegral_indicator ((continuous_glue Λ₂ b).measurable hA)]
  change (∫⁻ σ : Λ₂ → Spin n,
      ENNReal.ofReal (Real.exp (edgeEnergy β Λ₂ (glue Λ₂ σ b)) / Z₂) *
        zeroFieldGibbsKernel β Λ₁ (glue Λ₂ σ b) A ∂(refMeasure Λ₂ n)) =
    ∫⁻ σ : Λ₂ → Spin n,
      ((fun σ => glue Λ₂ σ b) ⁻¹' A).indicator
        (fun σ => ENNReal.ofReal (Real.exp (edgeEnergy β Λ₂ (glue Λ₂ σ b)) / Z₂)) σ
        ∂(refMeasure Λ₂ n)
  rw [← href,
    lintegral_map hL_m continuous_splitSubvol.measurable,
    lintegral_map hR_m continuous_splitSubvol.measurable]
  have hprod1_m : Measurable (fun p : (Λ₁ → Spin n) × (R → Spin n) =>
      ENNReal.ofReal (Real.exp (edgeEnergy β Λ₂ (glue Λ₂ (splitSubvol p) b)) / Z₂) *
        zeroFieldGibbsKernel β Λ₁ (glue Λ₂ (splitSubvol p) b) A) :=
    hL_m.comp continuous_splitSubvol.measurable
  have hprod2_m : Measurable (fun p : (Λ₁ → Spin n) × (R → Spin n) =>
      ((fun σ : Λ₂ → Spin n => glue Λ₂ σ b) ⁻¹' A).indicator
        (fun σ => ENNReal.ofReal (Real.exp (edgeEnergy β Λ₂ (glue Λ₂ σ b)) / Z₂))
        (splitSubvol p)) :=
    hR_m.comp continuous_splitSubvol.measurable
  rw [lintegral_prod_symm _ hprod1_m.aemeasurable,
    lintegral_prod_symm _ hprod2_m.aemeasurable]
  refine lintegral_congr fun σ₂ => ?_
  simp_rw [hK₁_ignore _ σ₂, hE_split _ σ₂, Real.exp_add]
  have hZ₂_nn : 0 ≤ Z₂ := integral_nonneg fun _ => (Real.exp_pos _).le
  have hfac : ∀ τ₁ : Λ₁ → Spin n,
      ENNReal.ofReal ((Real.exp (edgeEnergy β Λ₁ (glue Λ₁ τ₁ (extR σ₂))) *
        Real.exp (E_rest σ₂)) / Z₂) =
      ENNReal.ofReal (Real.exp (E_rest σ₂) / Z₂) *
        ENNReal.ofReal (Real.exp (edgeEnergy β Λ₁ (glue Λ₁ τ₁ (extR σ₂)))) := fun τ₁ => by
    rw [← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le hZ₂_nn)]
    congr 1; ring
  simp_rw [hfac]
  have he₁_m : Measurable (fun τ₁ : Λ₁ → Spin n =>
      ENNReal.ofReal (Real.exp (edgeEnergy β Λ₁ (glue Λ₁ τ₁ (extR σ₂))))) :=
    ENNReal.continuous_ofReal.measurable.comp
      (Real.continuous_exp.comp (continuous_edgeEnergy_glue β Λ₁ (extR σ₂))).measurable
  rw [lintegral_mul_const _ (he₁_m.const_mul _), lintegral_const_mul _ he₁_m, ← hZ₁_eq_lint σ₂]
  rw [zeroFieldGibbsKernel, Measure.map_apply (continuous_glue Λ₁ (extR σ₂)).measurable hA,
    zeroFieldGibbsInterior, tilted_apply' μ₁ _ ((continuous_glue Λ₁ (extR σ₂)).measurable hA),
    ← lintegral_indicator ((continuous_glue Λ₁ (extR σ₂)).measurable hA)]
  have hZ₁_ne0 : ENNReal.ofReal (Z₁ σ₂) ≠ 0 := (ENNReal.ofReal_pos.mpr (hZ₁_pos σ₂)).ne'
  have hZ₁_netop : ENNReal.ofReal (Z₁ σ₂) ≠ ∞ := ENNReal.ofReal_ne_top
  have hdiv_pull : ∀ σ₁ : Λ₁ → Spin n,
      ((fun σ₁ => glue Λ₁ σ₁ (extR σ₂)) ⁻¹' A).indicator
        (fun σ₁ => ENNReal.ofReal (Real.exp (edgeEnergy β Λ₁ (glue Λ₁ σ₁ (extR σ₂))) /
          ∫ x : Λ₁ → Spin n, Real.exp (edgeEnergy β Λ₁ (glue Λ₁ x (extR σ₂))) ∂μ₁)) σ₁ =
      (ENNReal.ofReal (Z₁ σ₂))⁻¹ *
        ((fun σ₁ => glue Λ₁ σ₁ (extR σ₂)) ⁻¹' A).indicator
          (fun σ₁ => ENNReal.ofReal (Real.exp (edgeEnergy β Λ₁ (glue Λ₁ σ₁ (extR σ₂))))) σ₁ := by
    intro σ₁
    change ((fun σ₁ => glue Λ₁ σ₁ (extR σ₂)) ⁻¹' A).indicator
        (fun σ₁ => ENNReal.ofReal (Real.exp (edgeEnergy β Λ₁ (glue Λ₁ σ₁ (extR σ₂))) / Z₁ σ₂)) σ₁ = _
    by_cases hmem : glue Λ₁ σ₁ (extR σ₂) ∈ A
    · simp only [Set.indicator, Set.mem_preimage, hmem, ↓reduceIte, div_eq_inv_mul,
        ENNReal.ofReal_mul (inv_nonneg.mpr (hZ₁_pos σ₂).le),
        ENNReal.ofReal_inv_of_pos (hZ₁_pos σ₂)]
    · simp [Set.indicator, hmem]
  simp_rw [hdiv_pull]
  rw [lintegral_const_mul _ (he₁_m.indicator ((continuous_glue Λ₁ (extR σ₂)).measurable hA)),
    mul_assoc, ← mul_assoc (ENNReal.ofReal (Z₁ σ₂)) (ENNReal.ofReal (Z₁ σ₂))⁻¹,
    ENNReal.mul_inv_cancel hZ₁_ne0 hZ₁_netop, one_mul,
    ← lintegral_const_mul _ (he₁_m.indicator ((continuous_glue Λ₁ (extR σ₂)).measurable hA))]
  refine lintegral_congr fun σ₁ => ?_
  have hmem_iff : glue Λ₁ σ₁ (extR σ₂) ∈ A ↔ glue Λ₂ (splitSubvol (σ₁, σ₂)) b ∈ A := by
    rw [hglue_eq σ₁ σ₂]
  by_cases hmem : glue Λ₂ (splitSubvol (σ₁, σ₂)) b ∈ A
  · have hmem1 : glue Λ₁ σ₁ (extR σ₂) ∈ A := hmem_iff.mpr hmem
    simp only [Set.indicator, Set.mem_preimage, hmem, hmem1, ↓reduceIte, hE_split σ₁ σ₂,
      Real.exp_add, hfac σ₁]
  · have hmem1 : glue Λ₁ σ₁ (extR σ₂) ∉ A := fun hc => hmem (hmem_iff.mp hc)
    simp [Set.indicator, hmem, hmem1]

theorem integral_zeroFieldGibbsKernel_tower {d n : ℕ} [NeZero n]
    (β : ℝ) {Λ₁ Λ₂ : Finset (Site d)} (hsub : Λ₁ ⊆ Λ₂) (b : Config d n)
    {G : Config d n → ℝ} (hG_m : Measurable G) (B : ℝ) (hG_bd : ∀ ω, |G ω| ≤ B) :
    ∫ ω, (∫ ω', G ω' ∂(zeroFieldGibbsKernel β Λ₁ ω)) ∂(zeroFieldGibbsKernel β Λ₂ b) =
      ∫ ω, G ω ∂(zeroFieldGibbsKernel β Λ₂ b) :=
  integral_of_bind_eq (zeroFieldGibbsKernel β Λ₂ b) (zeroFieldGibbsKernel β Λ₁)
    (measurable_zeroFieldGibbsKernel β Λ₁) (zeroFieldGibbsKernel_bind_tower β hsub b)
    hG_m B hG_bd

/-! ### 3. Exponential Field-Pinning Limit (`H → +∞` on `Λ₂ \ Λ₁`) -/

/-- Every nonempty open cap `{s : Spin n | 1 - spinDot v s < r}` (`r > 0`) has positive
`uniformSpin n` measure (by compactness of `Spin n` and rotation invariance of `uniformSpin n`). -/
lemma uniformSpin_cap_pos {n : ℕ} [NeZero n] (v : Spin n) {r : ℝ} (hr : 0 < r) :
    0 < uniformSpin n {s : Spin n | 1 - spinDot v s < r} := by
  let U : Set (Spin n) := {s : Spin n | 1 - spinDot v s < r}
  have hU_open : IsOpen U :=
    isOpen_lt (continuous_const.sub (continuous_spinDot.comp (continuous_const.prodMk continuous_id)))
      continuous_const
  let Vw : Spin n → Set (Spin n) := fun w =>
    rotateSpin (idHouseholderIso v w).symm ⁻¹' U
  have hVw_open : ∀ w : Spin n, IsOpen (Vw w) := fun w =>
    hU_open.preimage (continuous_rotateSpin _)
  have hw_mem : ∀ w : Spin n, w ∈ Vw w := fun w => by
    change 1 - spinDot v (rotateSpin (idHouseholderIso v w).symm w) < r
    have h1 : rotateSpin (idHouseholderIso v w).symm w = v := by
      calc rotateSpin (idHouseholderIso v w).symm w
          = rotateSpin (idHouseholderIso v w).symm (rotateSpin (idHouseholderIso v w) v) := by
            congr 1; exact (rotateSpin_idHouseholderIso v w).symm
        _ = v := rotateSpin_symm_apply _ _
    rw [h1, spinDot_self, sub_self]; exact hr
  have hcover : (Set.univ : Set (Spin n)) ⊆ ⋃ w : Spin n, Vw w :=
    fun w _ => Set.mem_iUnion.mpr ⟨w, hw_mem w⟩
  obtain ⟨F, hF_cov⟩ := isCompact_univ.elim_finite_subcover Vw hVw_open hcover
  have hVw_meas : ∀ w : Spin n, uniformSpin n (Vw w) = uniformSpin n U := fun w => by
    rw [← Measure.map_apply (measurable_rotateSpin _) hU_open.measurableSet,
      uniformSpin_map_rotateSpin]
  by_contra hnot
  have hU0 : uniformSpin n U = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hnot)
  have huniv0 : uniformSpin n Set.univ = 0 :=
    nonpos_iff_eq_zero.mp
      ((measure_mono hF_cov).trans
        ((measure_biUnion_finset_le F Vw).trans
          (le_of_eq (Finset.sum_eq_zero fun w _ => by rw [hVw_meas w, hU0]))))
  have huniv1 : uniformSpin n Set.univ = 1 := measure_univ
  exact one_ne_zero (huniv1.symm.trans huniv0)

lemma norm_sub_sq_spin {n : ℕ} (u s : Spin n) :
    ‖(s : Vec n) - (u : Vec n)‖ ^ 2 = 2 * (1 - spinDot u s) := by
  rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp s.2, mem_sphere_zero_iff_norm.mp u.2,
    real_inner_comm (u : Vec n) (s : Vec n)]
  unfold spinDot; ring

lemma abs_spinDot_sub_le_norm {n : ℕ} (w s₁ s₂ : Spin n) :
    |spinDot w s₁ - spinDot w s₂| ≤ ‖(s₁ : Vec n) - (s₂ : Vec n)‖ := by
  have h : spinDot w s₁ - spinDot w s₂ = inner ℝ (w : Vec n) ((s₁ : Vec n) - (s₂ : Vec n)) := by
    unfold spinDot; rw [inner_sub_right]
  rw [h, ← Real.norm_eq_abs]
  exact (norm_inner_le_norm _ _).trans (by rw [mem_sphere_zero_iff_norm.mp w.2, one_mul])

set_option maxHeartbeats 600000 in
/-- Exponential field pinning on `Λ₂ \ Λ₁`: tilting `refMeasure Λ₂ n` by
`edgeEnergy β Λ₂ (glue Λ₂ σ (fun _ => v)) + H * ∑_{x ∈ Λ₂ \ Λ₁} spinDot v (σ x)` converges as
`H → +∞` on every continuous `Λ₁`-observable `F` to `zeroFieldGibbsInterior β Λ₁ (fun _ => v)`. -/
theorem tendsto_pinned_gibbs_to_subvolume {d n : ℕ} [NeZero n]
    (β : ℝ) {Λ₁ Λ₂ : Finset (Site d)} (hsub : Λ₁ ⊆ Λ₂) (v : Spin n)
    {F : (Λ₁ → Spin n) → ℝ} (hF : Continuous F) :
    Tendsto (fun H : ℝ =>
      ∫ σ : Λ₂ → Spin n, F (fun x : Λ₁ => σ ⟨x.1, hsub x.2⟩)
        ∂((refMeasure Λ₂ n).tilted (fun σ =>
          edgeEnergy β Λ₂ (glue Λ₂ σ (fun _ => v)) +
            H * ∑ x : Λ₂, if x.1 ∈ Λ₁ then 0 else spinDot v (σ x))))
      atTop
      (nhds (∫ σ₁ : Λ₁ → Spin n, F σ₁ ∂(zeroFieldGibbsInterior β Λ₁ (fun _ => v)))) := by
  let R := {x : Λ₂ // x.1 ∉ Λ₁}
  let μ₁ := refMeasure Λ₁ n
  let μR : Measure (R → Spin n) := Measure.pi fun _ : R => uniformSpin n
  let bv : Config d n := fun _ => v
  let E₁ : (Λ₁ → Spin n) → ℝ := fun σ₁ => edgeEnergy β Λ₁ (glue Λ₁ σ₁ bv)
  let E₂ : (Λ₁ → Spin n) × (R → Spin n) → ℝ :=
    fun p => edgeEnergy β Λ₂ (glue Λ₂ (splitSubvol p) bv)
  let Φ : (R → Spin n) → ℝ := fun σ₂ => ∑ y : R, (1 - spinDot v (σ₂ y))
  have hE₁_cont : Continuous E₁ := continuous_edgeEnergy_glue β Λ₁ bv
  have hE₂_cont : Continuous E₂ :=
    (continuous_edgeEnergy_glue β Λ₂ bv).comp continuous_splitSubvol
  have hΦ_cont : Continuous Φ :=
    continuous_finsetSum _ fun y _ =>
      continuous_const.sub (continuous_spinDot.comp (continuous_const.prodMk (continuous_apply y)))
  have hΦ_nn : ∀ σ₂ : R → Spin n, 0 ≤ Φ σ₂ := fun σ₂ =>
    Finset.sum_nonneg fun y _ => by linarith [(abs_le.mp (abs_spinDot_le_one v (σ₂ y))).2]
  -- At `σ₂ = fun _ => v`, `E₂ (σ₁, fun _ => v) = E₁ σ₁ + C₀`
  let C₀ : ℝ := β * ((touchingEdges Λ₂ \ touchingEdges Λ₁).card : ℝ)
  have hE₂_at_v : ∀ σ₁ : Λ₁ → Spin n, E₂ (σ₁, fun _ => v) = E₁ σ₁ + C₀ := by
    intro σ₁
    have hglue_v : glue Λ₂ (splitSubvol (σ₁, fun _ : R => v)) bv = glue Λ₁ σ₁ bv := by
      ext x : 1; unfold glue splitSubvol bv
      by_cases hx1 : x ∈ Λ₁
      · simp [hx1, hsub hx1]
      · by_cases hx2 : x ∈ Λ₂ <;> simp [hx1, hx2]
    dsimp only [E₂, E₁, C₀]
    rw [hglue_v]
    unfold edgeEnergy
    rw [← mul_add]; congr 1
    rw [← Finset.sum_sdiff (touchingEdges_mono hsub), add_comm]
    congr 1
    calc ∑ e ∈ touchingEdges Λ₂ \ touchingEdges Λ₁,
            Sym2.lift ⟨fun x y => spinDot (glue Λ₁ σ₁ bv x) (glue Λ₁ σ₁ bv y),
              fun _ _ => spinDot_symm _ _⟩ e
        = ∑ _e ∈ touchingEdges Λ₂ \ touchingEdges Λ₁, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun e he => ?_
          induction e using Sym2.ind with
          | _ x y =>
            have hx1 : x ∉ Λ₁ := not_mem_of_mem_touchingEdges_sdiff he (Sym2.mem_mk_left _ _)
            have hy1 : y ∉ Λ₁ := not_mem_of_mem_touchingEdges_sdiff he (Sym2.mem_mk_right _ _)
            simp [glue, hx1, hy1, bv]
      _ = ((touchingEdges Λ₂ \ touchingEdges Λ₁).card : ℝ) := by simp
  -- Explicit Lipschitz bound `|E₂(σ₁, σ₂) - (E₁ σ₁ + C₀)| ≤ C_lip * √(Φ σ₂)`
  let C_lip : ℝ := 2 * |β| * ((touchingEdges Λ₂).card : ℝ) * ((Fintype.card R : ℝ) + 1) * 2
  have hC_lip_nn : 0 ≤ C_lip := by positivity
  have hE₂_diff : ∀ (σ₁ : Λ₁ → Spin n) (σ₂ : R → Spin n),
      |E₂ (σ₁, σ₂) - (E₁ σ₁ + C₀)| ≤ C_lip * Real.sqrt (Φ σ₂) := by
    intro σ₁ σ₂
    rw [← hE₂_at_v σ₁]
    dsimp only [E₂, edgeEnergy]
    rw [← mul_sub, abs_mul]
    have hnorm_pt : ∀ x : Site d,
        ‖(glue Λ₂ (splitSubvol (σ₁, σ₂)) bv x : Vec n) -
          (glue Λ₂ (splitSubvol (σ₁, fun _ => v)) bv x : Vec n)‖ ≤
          Real.sqrt (2 * Φ σ₂) := by
      intro x
      unfold glue splitSubvol bv
      by_cases hx2 : x ∈ Λ₂
      · by_cases hx1 : x ∈ Λ₁
        · simp only [hx2, hx1, ↓reduceDIte, sub_self, norm_zero]; exact Real.sqrt_nonneg _
        · simp only [hx2, hx1, ↓reduceDIte]
          let y : R := ⟨⟨x, hx2⟩, hx1⟩
          have hle_sum : 1 - spinDot v (σ₂ y) ≤ Φ σ₂ :=
            Finset.single_le_sum (f := fun z : R => 1 - spinDot v (σ₂ z))
              (fun z _ => by linarith [(abs_le.mp (abs_spinDot_le_one v (σ₂ z))).2])
              (Finset.mem_univ y)
          rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_spin v (σ₂ y)]
          exact Real.sqrt_le_sqrt (by linarith)
      · simp only [hx2, ↓reduceDIte, sub_self, norm_zero]; exact Real.sqrt_nonneg _
    have hsum_le : |∑ e ∈ touchingEdges Λ₂,
        Sym2.lift ⟨fun x y => spinDot (glue Λ₂ (splitSubvol (σ₁, σ₂)) bv x)
          (glue Λ₂ (splitSubvol (σ₁, σ₂)) bv y), fun _ _ => spinDot_symm _ _⟩ e -
        ∑ e ∈ touchingEdges Λ₂,
        Sym2.lift ⟨fun x y => spinDot (glue Λ₂ (splitSubvol (σ₁, fun _ => v)) bv x)
          (glue Λ₂ (splitSubvol (σ₁, fun _ => v)) bv y), fun _ _ => spinDot_symm _ _⟩ e| ≤
        ((touchingEdges Λ₂).card : ℝ) * (2 * Real.sqrt (2 * Φ σ₂)) := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ e ∈ touchingEdges Λ₂, _
          ≤ ∑ _e ∈ touchingEdges Λ₂, (2 * Real.sqrt (2 * Φ σ₂)) := by
            refine Finset.sum_le_sum fun e _ => Sym2.ind (fun x y => ?_) e
            simp only [Sym2.lift_mk]
            let a₁ := glue Λ₂ (splitSubvol (σ₁, σ₂)) bv x
            let b₁ := glue Λ₂ (splitSubvol (σ₁, σ₂)) bv y
            let a₂ := glue Λ₂ (splitSubvol (σ₁, fun _ => v)) bv x
            let b₂ := glue Λ₂ (splitSubvol (σ₁, fun _ => v)) bv y
            calc |spinDot a₁ b₁ - spinDot a₂ b₂|
                ≤ |spinDot a₁ b₁ - spinDot a₁ b₂| + |spinDot b₂ a₁ - spinDot b₂ a₂| := by
                  have hsym : spinDot a₁ b₂ = spinDot b₂ a₁ := spinDot_symm _ _
                  have hsym2 : spinDot a₂ b₂ = spinDot b₂ a₂ := spinDot_symm _ _
                  calc |spinDot a₁ b₁ - spinDot a₂ b₂|
                      ≤ |spinDot a₁ b₁ - spinDot a₁ b₂| + |spinDot a₁ b₂ - spinDot a₂ b₂| :=
                        abs_sub_le _ _ _
                    _ = _ := by rw [hsym, hsym2]
              _ ≤ ‖(b₁ : Vec n) - (b₂ : Vec n)‖ + ‖(a₁ : Vec n) - (a₂ : Vec n)‖ :=
                  add_le_add (abs_spinDot_sub_le_norm a₁ b₁ b₂) (abs_spinDot_sub_le_norm b₂ a₁ a₂)
              _ ≤ Real.sqrt (2 * Φ σ₂) + Real.sqrt (2 * Φ σ₂) :=
                  add_le_add (hnorm_pt y) (hnorm_pt x)
              _ = 2 * Real.sqrt (2 * Φ σ₂) := by ring
        _ = ((touchingEdges Λ₂).card : ℝ) * (2 * Real.sqrt (2 * Φ σ₂)) := by simp
    have hsqrt2 : Real.sqrt (2 * Φ σ₂) ≤ 2 * Real.sqrt (Φ σ₂) := by
      rw [Real.sqrt_mul zero_le_two]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      exact Real.sqrt_le_iff.mpr ⟨zero_le_two, by norm_num⟩
    calc |β| * |∑ e ∈ touchingEdges Λ₂, _ - ∑ e ∈ touchingEdges Λ₂, _|
        ≤ |β| * (((touchingEdges Λ₂).card : ℝ) * (2 * Real.sqrt (2 * Φ σ₂))) :=
          mul_le_mul_of_nonneg_left hsum_le (abs_nonneg β)
      _ ≤ |β| * (((touchingEdges Λ₂).card : ℝ) * (2 * (2 * Real.sqrt (Φ σ₂)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt2 zero_le_two) (Nat.cast_nonneg _))
            (abs_nonneg β)
      _ = (4 * |β| * ((touchingEdges Λ₂).card : ℝ) * Real.sqrt (Φ σ₂)) * 1 := by ring
      _ ≤ (4 * |β| * ((touchingEdges Λ₂).card : ℝ) * Real.sqrt (Φ σ₂)) * ((Fintype.card R : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card R)]) (by positivity)
      _ = C_lip * Real.sqrt (Φ σ₂) := by dsimp only [C_lip]; ring
  -- Positive measure of `{σ₂ | Φ σ₂ < r}` for every `r > 0`
  have hμR_cap_pos : ∀ {r : ℝ}, 0 < r → 0 < μR {σ₂ : R → Spin n | Φ σ₂ < r} := by
    intro r hr
    let r₁ : ℝ := r / ((Fintype.card R : ℝ) + 1)
    have hr₁ : 0 < r₁ := div_pos hr (by positivity)
    let U₁ : Set (Spin n) := {s : Spin n | 1 - spinDot v s < r₁}
    have hU₁_open : IsOpen U₁ :=
      isOpen_lt (continuous_const.sub (continuous_spinDot.comp (continuous_const.prodMk continuous_id)))
        continuous_const
    have hsub_cap : Set.univ.pi (fun _ : R => U₁) ⊆ {σ₂ : R → Spin n | Φ σ₂ < r} := by
      intro σ₂ hσ₂
      change ∑ y : R, (1 - spinDot v (σ₂ y)) < r
      calc ∑ y : R, (1 - spinDot v (σ₂ y))
          ≤ ∑ _y : R, r₁ := Finset.sum_le_sum fun y _ => le_of_lt (hσ₂ y trivial)
        _ = (Fintype.card R : ℝ) * r₁ := by simp
        _ < ((Fintype.card R : ℝ) + 1) * r₁ := by nlinarith
        _ = r := mul_div_cancel₀ r (by positivity)
    refine lt_of_lt_of_le ?_ (measure_mono hsub_cap)
    rw [Measure.pi_pi]
    simp only [Finset.prod_const, Finset.card_univ]
    exact ENNReal.pow_pos (uniformSpin_cap_pos v hr₁) _
  -- Rewrite the `H`-pinned expectation in product coordinates `(σ₁, σ₂)` with `exp (-C₀ - H * Φ σ₂)` scaling
  let I₁ : (Λ₁ → Spin n) → ℝ := fun σ₁ => Real.exp (E₁ σ₁)
  let Z_lim : ℝ := ∫ σ₁, I₁ σ₁ ∂μ₁
  have hZ_lim_pos : 0 < Z_lim :=
    integral_exp_pos ((Real.continuous_exp.comp hE₁_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  obtain ⟨BF0, hBF0⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  let BF : ℝ := max BF0 1
  have hBF_pos : 0 < BF := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hF_bd : ∀ σ₁ : Λ₁ → Spin n, |F σ₁| ≤ BF := fun σ₁ => by
    have h0 := hBF0 σ₁ (Set.mem_univ _); rw [Real.norm_eq_abs] at h0
    exact h0.trans (le_max_left _ _)
  let M_lim : ℝ := ∫ σ₁ : Λ₁ → Spin n, F σ₁ ∂(zeroFieldGibbsInterior β Λ₁ bv)
  have hM_lim_eq : M_lim = (∫ σ₁, I₁ σ₁ * F σ₁ ∂μ₁) / Z_lim := by
    dsimp only [M_lim, zeroFieldGibbsInterior, Measure.tilted]
    rw [integral_withDensity_eq_integral_toReal_smul]
    · have hnn : ∀ σ₁, 0 ≤ Real.exp (edgeEnergy β Λ₁ (glue Λ₁ σ₁ bv)) /
          ∫ σ', Real.exp (edgeEnergy β Λ₁ (glue Λ₁ σ' bv)) ∂(refMeasure Λ₁ n) :=
        fun _ => div_nonneg (Real.exp_pos _).le hZ_lim_pos.le
      simp_rw [fun σ₁ => ENNReal.toReal_ofReal (hnn σ₁), smul_eq_mul, div_mul_eq_mul_div, integral_div]
      rfl
    · exact ((Real.continuous_exp.comp hE₁_cont).measurable.div_const _).ennreal_ofReal
    · exact Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  let WH : ℝ → (Λ₁ → Spin n) × (R → Spin n) → ℝ :=
    fun H p => Real.exp (E₂ p - C₀ - H * Φ p.2)
  have hWH_cont : ∀ H : ℝ, Continuous (WH H) := fun H =>
    Real.continuous_exp.comp ((hE₂_cont.sub continuous_const).sub
      (continuous_const.mul (hΦ_cont.comp continuous_snd)))
  have hExpect_eq : ∀ H : ℝ,
      (∫ σ : Λ₂ → Spin n, F (fun x : Λ₁ => σ ⟨x.1, hsub x.2⟩)
        ∂((refMeasure Λ₂ n).tilted (fun σ =>
          edgeEnergy β Λ₂ (glue Λ₂ σ bv) +
            H * ∑ x : Λ₂, if x.1 ∈ Λ₁ then 0 else spinDot v (σ x)))) =
      (∫ p, WH H p * F p.1 ∂(μ₁.prod μR)) / (∫ p, WH H p ∂(μ₁.prod μR)) := by
    intro H
    let EH : (Λ₂ → Spin n) → ℝ := fun σ =>
      edgeEnergy β Λ₂ (glue Λ₂ σ bv) + H * ∑ x : Λ₂, if x.1 ∈ Λ₁ then 0 else spinDot v (σ x)
    have hEH_cont : Continuous EH :=
      (continuous_edgeEnergy_glue β Λ₂ bv).add
        (continuous_const.mul (continuous_finsetSum _ fun x _ => by
          by_cases hx : x.1 ∈ Λ₁
          · simp only [hx, ↓reduceIte]; exact continuous_const
          · simp only [hx, ↓reduceIte]
            exact continuous_spinDot.comp (continuous_const.prodMk (continuous_apply x))))
    have hZH_pos : 0 < ∫ σ, Real.exp (EH σ) ∂(refMeasure Λ₂ n) :=
      integral_exp_pos ((Real.continuous_exp.comp hEH_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    have hF2_cont : Continuous (fun σ : Λ₂ → Spin n => F (fun x : Λ₁ => σ ⟨x.1, hsub x.2⟩)) :=
      hF.comp (continuous_pi fun x => continuous_apply (⟨x.1, hsub x.2⟩ : Λ₂))
    have hEH_w_m : Measurable (fun x : Λ₂ → Spin n =>
        ENNReal.ofReal (Real.exp (EH x) / ∫ σ, Real.exp (EH σ) ∂(refMeasure Λ₂ n))) :=
      ((Real.continuous_exp.comp hEH_cont).measurable.div_const _).ennreal_ofReal
    change (∫ σ : Λ₂ → Spin n, F (fun x : Λ₁ => σ ⟨x.1, hsub x.2⟩)
      ∂((refMeasure Λ₂ n).tilted EH)) = _
    rw [Measure.tilted, integral_withDensity_eq_integral_toReal_smul hEH_w_m
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hnn : ∀ σ, 0 ≤ Real.exp (EH σ) / ∫ σ', Real.exp (EH σ') ∂(refMeasure Λ₂ n) :=
      fun _ => div_nonneg (Real.exp_pos _).le hZH_pos.le
    simp_rw [fun σ => ENNReal.toReal_ofReal (hnn σ), smul_eq_mul, div_mul_eq_mul_div, integral_div]
    have href := refMeasure_eq_map_splitSubvol (n := n) hsub
    rw [← href,
      integral_map continuous_splitSubvol.measurable.aemeasurable
        (by rw [href]; exact ((Real.continuous_exp.comp hEH_cont).mul hF2_cont).aestronglyMeasurable),
      integral_map continuous_splitSubvol.measurable.aemeasurable
        (by rw [href]; exact (Real.continuous_exp.comp hEH_cont).aestronglyMeasurable)]
    -- Factor `Real.exp (C₀ + H * Fintype.card R)` out of numerator and denominator
    let cH : ℝ := Real.exp (C₀ + H * (Fintype.card R : ℝ))
    have hcH_ne : cH ≠ 0 := (Real.exp_pos _).ne'
    have hEH_split : ∀ p : (Λ₁ → Spin n) × (R → Spin n),
        Real.exp (EH (splitSubvol p)) = cH * WH H p := by
      intro ⟨σ₁, σ₂⟩
      dsimp only [cH, WH, EH]
      rw [← Real.exp_add]
      congr 1
      have hsum_R : (∑ x : Λ₂, if x.1 ∈ Λ₁ then (0 : ℝ) else spinDot v (splitSubvol (σ₁, σ₂) x)) =
          ∑ y : R, spinDot v (σ₂ y) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Λ₂ => x.1 ∈ Λ₁)]
        have h0 : ∑ x ∈ Finset.univ.filter (fun x : Λ₂ => x.1 ∈ Λ₁),
            (if x.1 ∈ Λ₁ then (0 : ℝ) else spinDot v (splitSubvol (σ₁, σ₂) x)) = 0 :=
          Finset.sum_eq_zero fun x hx => by simp [(Finset.mem_filter.mp hx).2]
        rw [h0, zero_add]
        exact (Finset.sum_bij (fun (y : R) _ => y.1)
          (fun y _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
          (fun y _ => by simp [splitSubvol, y.2])).symm
      have hΦ_exp : Φ σ₂ = (Fintype.card R : ℝ) - ∑ y : R, spinDot v (σ₂ y) := by
        dsimp only [Φ]; rw [Finset.sum_sub_distrib]; simp
      rw [hsum_R, hΦ_exp]; dsimp only [E₂]; ring
    have hF_split : ∀ p : (Λ₁ → Spin n) × (R → Spin n),
        F (fun x : Λ₁ => splitSubvol p ⟨x.1, hsub x.2⟩) = F p.1 := by
      intro ⟨σ₁, σ₂⟩; congr 1; ext x : 1; simp [splitSubvol, x.2]
    simp_rw [hEH_split, hF_split, mul_assoc]
    rw [integral_const_mul, integral_const_mul, mul_div_mul_left _ _ hcH_ne]
  -- Prove `ε-N` convergence via Laplace cap decomposition `U_δ = {σ₂ | Φ σ₂ < δ}`
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Shift `F` by `+ 2 * BF` so `F₊ σ₁ := F σ₁ + 2 * BF ∈ [BF, 3 * BF]` is strictly positive!
  -- Wait: direct ratio sandwich on `F₊ := F + 2 * BF ≥ BF > 0` makes multiplicative/additive bounds trivial!
  let Fp : (Λ₁ → Spin n) → ℝ := fun σ₁ => F σ₁ + 2 * BF
  have hFp_cont : Continuous Fp := hF.add continuous_const
  have hFp_lo : ∀ σ₁, BF ≤ Fp σ₁ := fun σ₁ => by dsimp [Fp]; linarith [(abs_le.mp (hF_bd σ₁)).1]
  have hFp_hi : ∀ σ₁, Fp σ₁ ≤ 3 * BF := fun σ₁ => by dsimp [Fp]; linarith [(abs_le.mp (hF_bd σ₁)).2]
  have hFp_nn : ∀ σ₁, 0 ≤ Fp σ₁ := fun σ₁ => hBF_pos.le.trans (hFp_lo σ₁)
  let Mp_lim : ℝ := (∫ σ₁, I₁ σ₁ * Fp σ₁ ∂μ₁) / Z_lim
  have hMp_pos : 0 < Mp_lim := by
    refine div_pos ?_ hZ_lim_pos
    have hle : BF * Z_lim ≤ ∫ σ₁, I₁ σ₁ * Fp σ₁ ∂μ₁ := by
      dsimp only [Z_lim]; rw [← integral_const_mul]
      refine integral_mono
        (((Real.continuous_exp.comp hE₁_cont).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).const_mul BF)
        (((Real.continuous_exp.comp hE₁_cont).mul hFp_cont).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        fun σ₁ => by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hFp_lo σ₁) (Real.exp_pos _).le
    exact lt_of_lt_of_le (mul_pos hBF_pos hZ_lim_pos) hle
  have hMp_le : Mp_lim ≤ 3 * BF := by
    rw [div_le_iff₀ hZ_lim_pos]
    dsimp only [Z_lim]; rw [← integral_const_mul]
    refine integral_mono
      (((Real.continuous_exp.comp hE₁_cont).mul hFp_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (((Real.continuous_exp.comp hE₁_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).const_mul (3 * BF))
      fun σ₁ => by rw [mul_comm (3 * BF)]; exact mul_le_mul_of_nonneg_left (hFp_hi σ₁) (Real.exp_pos _).le
  -- Choose `η > 0` small so `(exp (2 * η) + η) / (1 - η)` and `(exp (-2 * η))` stay within `ε / (24 * BF)` of `1`
  let η : ℝ := min (1 / 4) (ε / (48 * BF))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hε (by positivity))
  have hη_le_quarter : η ≤ 1 / 4 := min_le_left _ _
  have hη_le_eps : η ≤ ε / (48 * BF) := min_le_right _ _
  -- Choose `δ > 0` so `C_lip * √δ ≤ η / 2`
  let δ : ℝ := (η / (2 * (C_lip + 1))) ^ 2
  have hδ_pos : 0 < δ := sq_pos_of_pos (div_pos hη_pos (by positivity))
  have hlip_δ : C_lip * Real.sqrt δ ≤ η / 2 := by
    dsimp only [δ]
    rw [Real.sqrt_sq (div_nonneg hη_pos.le (by positivity))]
    calc C_lip * (η / (2 * (C_lip + 1)))
        ≤ (C_lip + 1) * (η / (2 * (C_lip + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hη_pos.le (by positivity))
      _ = η / 2 := by field_simp [show C_lip + 1 ≠ 0 by positivity]
  let Uδ : Set (R → Spin n) := {σ₂ | Φ σ₂ < δ}
  let Uhalf : Set (R → Spin n) := {σ₂ | Φ σ₂ < δ / 2}
  have hUδ_m : MeasurableSet Uδ := (isOpen_lt hΦ_cont continuous_const).measurableSet
  have hUhalf_m : MeasurableSet Uhalf := (isOpen_lt hΦ_cont continuous_const).measurableSet
  have hUhalf_sub : Uhalf ⊆ Uδ := fun _ h => lt_of_lt_of_le h (half_le_self hδ_pos.le)
  let c_cap : ℝ := (μR Uhalf).toReal
  have hc_cap_pos : 0 < c_cap :=
    ENNReal.toReal_pos (hμR_cap_pos (half_pos hδ_pos)).ne' (measure_ne_top _ _)
  -- Upper bound on `E₂ - C₀`: `|E₂ p - C₀| ≤ B_E2`
  obtain ⟨B_E2, hB_E2⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hE₂_cont.sub continuous_const).continuousOn
  let M_tail : ℝ := Real.exp (max B_E2 0)
  have hM_tail_pos : 0 < M_tail := Real.exp_pos _
  -- Choose `H₀ ≥ 0` so for all `H ≥ H₀`, `M_tail * exp (-H * (δ / 2)) ≤ c_cap * (η * min Z_lim (Z_lim * Mp_lim) / (4 * (3 * BF + 1)))`
  let K_small : ℝ := c_cap * (η * min Z_lim (Z_lim * Mp_lim)) / (4 * (3 * BF + 1))
  have hK_small_pos : 0 < K_small :=
    div_pos (mul_pos hc_cap_pos (mul_pos hη_pos (lt_min hZ_lim_pos (mul_pos hZ_lim_pos hMp_pos))))
      (by positivity)
  let H₀ : ℝ := max 1 ((2 / δ) * Real.log (M_tail / K_small + 1))
  refine ⟨H₀, fun H hH => ?_⟩
  have hH_nn : 0 ≤ H := le_trans zero_le_one ((le_max_left _ _).trans hH)
  have htail_exp : M_tail * Real.exp (-H * (δ / 2)) ≤ K_small := by
    have h1 : (2 / δ) * Real.log (M_tail / K_small + 1) ≤ H := (le_max_right _ _).trans hH
    have h2 : Real.log (M_tail / K_small + 1) ≤ H * (δ / 2) := by
      have hmul := mul_le_mul_of_nonneg_right h1 (half_pos hδ_pos).le
      have hcancel : (2 / δ) * (δ / 2) = 1 := by field_simp [hδ_pos.ne']
      calc Real.log (M_tail / K_small + 1)
          = ((2 / δ) * (δ / 2)) * Real.log (M_tail / K_small + 1) := by rw [hcancel, one_mul]
        _ = ((2 / δ) * Real.log (M_tail / K_small + 1)) * (δ / 2) := by ring
        _ ≤ H * (δ / 2) := hmul
    have h3 : M_tail / K_small ≤ Real.exp (H * (δ / 2)) := by
      have hpos : 0 < M_tail / K_small + 1 := by positivity
      calc M_tail / K_small ≤ M_tail / K_small + 1 := by linarith
        _ = Real.exp (Real.log (M_tail / K_small + 1)) := (Real.exp_log hpos).symm
        _ ≤ Real.exp (H * (δ / 2)) := Real.exp_le_exp.mpr h2
    rw [div_le_iff₀ hK_small_pos] at h3
    calc M_tail * Real.exp (-H * (δ / 2))
        = M_tail * (Real.exp (H * (δ / 2)))⁻¹ := by rw [← Real.exp_neg]; congr 2; ring
      _ ≤ (Real.exp (H * (δ / 2)) * K_small) * (Real.exp (H * (δ / 2)))⁻¹ :=
          mul_le_mul_of_nonneg_right h3 (inv_nonneg.mpr (Real.exp_pos _).le)
      _ = K_small := by field_simp [(Real.exp_pos (H * (δ / 2))).ne']
  -- Decompose numerator and denominator of `Fp` expectation over `Uδ` and `Uδᶜ`
  have hWH_int : Integrable (WH H) (μ₁.prod μR) :=
    (hWH_cont H).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hWHFp_int : Integrable (fun p => WH H p * Fp p.1) (μ₁.prod μR) :=
    ((hWH_cont H).mul (hFp_cont.comp continuous_fst)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let IH : ℝ := ∫ σ₂ in Uδ, Real.exp (-H * Φ σ₂) ∂μR
  have hIH_ge : c_cap * Real.exp (-H * (δ / 2)) ≤ IH := by
    have hint_e : Integrable (fun σ₂ : R → Spin n => Real.exp (-H * Φ σ₂)) μR :=
      (Real.continuous_exp.comp (continuous_const.mul hΦ_cont)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsub_int : ∫ σ₂ in Uhalf, Real.exp (-H * Φ σ₂) ∂μR ≤ IH :=
      setIntegral_mono_set hint_e.integrableOn (Eventually.of_forall fun _ => (Real.exp_pos _).le)
        hUhalf_sub.eventuallyLE
    have hlo_half : c_cap * Real.exp (-H * (δ / 2)) ≤ ∫ σ₂ in Uhalf, Real.exp (-H * Φ σ₂) ∂μR := by
      calc c_cap * Real.exp (-H * (δ / 2))
          = ∫ _σ₂ in Uhalf, Real.exp (-H * (δ / 2)) ∂μR := by
            rw [setIntegral_const, smul_eq_mul, Measure.real]
        _ ≤ ∫ σ₂ in Uhalf, Real.exp (-H * Φ σ₂) ∂μR :=
            setIntegral_mono_on (integrable_const _).integrableOn hint_e.integrableOn hUhalf_m
              fun σ₂ hσ₂ => Real.exp_le_exp.mpr (by
                have hle_mul := mul_le_mul_of_nonneg_left (le_of_lt hσ₂) hH_nn
                linarith only [hle_mul])
    exact hlo_half.trans hsub_int
  have hIH_pos : 0 < IH := lt_of_lt_of_le (mul_pos hc_cap_pos (Real.exp_pos _)) hIH_ge
  let S_U : Set ((Λ₁ → Spin n) × (R → Spin n)) := Set.univ ×ˢ Uδ
  have hSU_m : MeasurableSet S_U := MeasurableSet.univ.prod hUδ_m
  -- Bounds on `S_U` (`p.2 ∈ Uδ`): `exp(-η/2) * I₁ p.1 * exp(-H Φ p.2) ≤ WH H p ≤ exp(η/2) * I₁ p.1 * exp(-H Φ p.2)`
  have hWH_on_U : ∀ p ∈ S_U,
      Real.exp (-(η / 2)) * (I₁ p.1 * Real.exp (-H * Φ p.2)) ≤ WH H p ∧
      WH H p ≤ Real.exp (η / 2) * (I₁ p.1 * Real.exp (-H * Φ p.2)) := by
    rintro ⟨σ₁, σ₂⟩ ⟨_, hσ₂⟩
    have hdiff : |E₂ (σ₁, σ₂) - C₀ - E₁ σ₁| ≤ η / 2 := by
      have h1 : E₂ (σ₁, σ₂) - C₀ - E₁ σ₁ = E₂ (σ₁, σ₂) - (E₁ σ₁ + C₀) := by ring
      rw [h1]
      exact (hE₂_diff σ₁ σ₂).trans
        ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_of_lt hσ₂)) hC_lip_nn).trans hlip_δ)
    have habs := abs_le.mp hdiff
    dsimp only [WH, I₁]
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    exact ⟨Real.exp_le_exp.mpr (by linarith [habs.1]), Real.exp_le_exp.mpr (by linarith [habs.2])⟩
  -- Bounds on `S_Uᶜ` (`Φ p.2 ≥ δ`): `0 ≤ WH H p ≤ M_tail * exp (-H * δ)`
  have hWH_on_Uc : ∀ p ∈ S_Uᶜ, WH H p ≤ M_tail * Real.exp (-H * δ) := by
    rintro ⟨σ₁, σ₂⟩ hp
    have hΦ_ge : δ ≤ Φ σ₂ := not_lt.mp fun hlt => hp ⟨trivial, hlt⟩
    have hE2_le : E₂ (σ₁, σ₂) - C₀ ≤ max B_E2 0 := by
      have h0 := hB_E2 (σ₁, σ₂) (Set.mem_univ _); rw [Real.norm_eq_abs] at h0
      exact ((le_abs_self _).trans h0).trans (le_max_left _ _)
    dsimp only [WH, M_tail]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [hΦ_ge, hH_nn, hE2_le])
  -- Evaluate product integral of `I₁ p.1 * G₁ p.1 * Uδ.indicator (exp (-H * Φ p.2))`
  have hprod_U : ∀ (G₁ : (Λ₁ → Spin n) → ℝ), Continuous G₁ →
      ∫ p in S_U, (I₁ p.1 * G₁ p.1) * Real.exp (-H * Φ p.2) ∂(μ₁.prod μR) =
        (∫ σ₁, I₁ σ₁ * G₁ σ₁ ∂μ₁) * IH := by
    intro G₁ hG₁
    rw [← integral_indicator hSU_m]
    have hfn : S_U.indicator (fun p : (Λ₁ → Spin n) × (R → Spin n) =>
        (I₁ p.1 * G₁ p.1) * Real.exp (-H * Φ p.2)) =
        fun p => (I₁ p.1 * G₁ p.1) * Uδ.indicator (fun σ₂ => Real.exp (-H * Φ σ₂)) p.2 := by
      funext ⟨σ₁, σ₂⟩; by_cases h : σ₂ ∈ Uδ <;> simp [S_U, Set.indicator, h]
    rw [hfn, integral_prod_mul (fun σ₁ => I₁ σ₁ * G₁ σ₁) (Uδ.indicator fun σ₂ => Real.exp (-H * Φ σ₂)),
      integral_indicator hUδ_m]
  have htail_ratio : M_tail * Real.exp (-H * δ) ≤
      (η * min Z_lim (Z_lim * Mp_lim) / (4 * (3 * BF + 1))) * IH := by
    have hexp_split : Real.exp (-H * δ) = Real.exp (-H * (δ / 2)) * Real.exp (-H * (δ / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_split, ← mul_assoc]
    calc (M_tail * Real.exp (-H * (δ / 2))) * Real.exp (-H * (δ / 2))
        ≤ K_small * Real.exp (-H * (δ / 2)) :=
          mul_le_mul_of_nonneg_right htail_exp (Real.exp_pos _).le
      _ = (η * min Z_lim (Z_lim * Mp_lim) / (4 * (3 * BF + 1))) *
            (c_cap * Real.exp (-H * (δ / 2))) := by dsimp only [K_small]; ring
      _ ≤ (η * min Z_lim (Z_lim * Mp_lim) / (4 * (3 * BF + 1))) * IH :=
          mul_le_mul_of_nonneg_left hIH_ge
            (div_nonneg (mul_nonneg hη_pos.le (le_min hZ_lim_pos.le (mul_pos hZ_lim_pos hMp_pos).le))
              (by positivity))
  -- Denominator `DH := ∫ WH H` bounds
  let DH : ℝ := ∫ p, WH H p ∂(μ₁.prod μR)
  have hDH_split : DH = (∫ p in S_U, WH H p ∂(μ₁.prod μR)) + (∫ p in S_Uᶜ, WH H p ∂(μ₁.prod μR)) :=
    (integral_add_compl hSU_m hWH_int).symm
  have hI1_prod_int : Integrable (fun p : (Λ₁ → Spin n) × (R → Spin n) =>
      I₁ p.1 * Real.exp (-H * Φ p.2)) (μ₁.prod μR) :=
    (((Real.continuous_exp.comp hE₁_cont).comp continuous_fst).mul
      ((Real.continuous_exp.comp (continuous_const.mul hΦ_cont)).comp continuous_snd)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hDH_lo : Real.exp (-(η / 2)) * (Z_lim * IH) ≤ DH := by
    rw [hDH_split]
    have h1 : Real.exp (-(η / 2)) * (Z_lim * IH) ≤ ∫ p in S_U, WH H p ∂(μ₁.prod μR) := by
      have hpr := hprod_U (fun _ => 1) continuous_const
      simp only [mul_one] at hpr
      rw [← hpr, ← integral_const_mul]
      exact setIntegral_mono_on (hI1_prod_int.const_mul _).integrableOn hWH_int.integrableOn hSU_m
        fun p hp => (hWH_on_U p hp).1
    have h2 : 0 ≤ ∫ p in S_Uᶜ, WH H p ∂(μ₁.prod μR) :=
      setIntegral_nonneg hSU_m.compl fun _ _ => (Real.exp_pos _).le
    linarith
  have hDH_pos : 0 < DH := lt_of_lt_of_le (mul_pos (Real.exp_pos _) (mul_pos hZ_lim_pos hIH_pos)) hDH_lo
  have hDH_hi : DH ≤ (Real.exp (η / 2) + η / 4) * (Z_lim * IH) := by
    rw [hDH_split]
    have h1 : ∫ p in S_U, WH H p ∂(μ₁.prod μR) ≤ Real.exp (η / 2) * (Z_lim * IH) := by
      have hpr := hprod_U (fun _ => 1) continuous_const
      simp only [mul_one] at hpr
      rw [← hpr, ← integral_const_mul]
      exact setIntegral_mono_on hWH_int.integrableOn (hI1_prod_int.const_mul _).integrableOn hSU_m
        fun p hp => (hWH_on_U p hp).2
    have h2 : ∫ p in S_Uᶜ, WH H p ∂(μ₁.prod μR) ≤ M_tail * Real.exp (-H * δ) := by
      calc ∫ p in S_Uᶜ, WH H p ∂(μ₁.prod μR)
          ≤ ∫ _p in S_Uᶜ, (M_tail * Real.exp (-H * δ)) ∂(μ₁.prod μR) :=
            setIntegral_mono_on hWH_int.integrableOn (integrable_const _).integrableOn hSU_m.compl hWH_on_Uc
        _ ≤ ∫ _p, (M_tail * Real.exp (-H * δ)) ∂(μ₁.prod μR) :=
            setIntegral_le_integral (integrable_const _) (Eventually.of_forall fun _ => by positivity)
        _ = M_tail * Real.exp (-H * δ) := by simp
    have h3 : M_tail * Real.exp (-H * δ) ≤ (η / 4) * (Z_lim * IH) := by
      refine htail_ratio.trans ?_
      have hmin_le : min Z_lim (Z_lim * Mp_lim) ≤ Z_lim := min_le_left _ _
      have hden_ge : (1 : ℝ) ≤ 3 * BF + 1 := by linarith
      calc (η * min Z_lim (Z_lim * Mp_lim) / (4 * (3 * BF + 1))) * IH
          ≤ (η * Z_lim / (4 * 1)) * IH :=
            mul_le_mul_of_nonneg_right
              (div_le_div₀ (mul_nonneg hη_pos.le hZ_lim_pos.le)
                (mul_le_mul_of_nonneg_left hmin_le hη_pos.le)
                (by norm_num : (0 : ℝ) < 4 * 1) (by linarith only [hden_ge]))
              hIH_pos.le
        _ = (η / 4) * (Z_lim * IH) := by ring
    linarith
  -- Numerator `NH := ∫ WH H p * Fp p.1` bounds
  let NH : ℝ := ∫ p, WH H p * Fp p.1 ∂(μ₁.prod μR)
  have hNH_split : NH = (∫ p in S_U, WH H p * Fp p.1 ∂(μ₁.prod μR)) +
      (∫ p in S_Uᶜ, WH H p * Fp p.1 ∂(μ₁.prod μR)) :=
    (integral_add_compl hSU_m hWHFp_int).symm
  have hI1Fp_prod_int : Integrable (fun p : (Λ₁ → Spin n) × (R → Spin n) =>
      (I₁ p.1 * Fp p.1) * Real.exp (-H * Φ p.2)) (μ₁.prod μR) :=
    ((((Real.continuous_exp.comp hE₁_cont).mul hFp_cont).comp continuous_fst).mul
      ((Real.continuous_exp.comp (continuous_const.mul hΦ_cont)).comp continuous_snd)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hI1Fp_eq : ∫ σ₁, I₁ σ₁ * Fp σ₁ ∂μ₁ = Z_lim * Mp_lim := by
    dsimp only [Mp_lim]; exact (mul_div_cancel₀ _ hZ_lim_pos.ne').symm
  have hNH_lo : Real.exp (-(η / 2)) * (Z_lim * Mp_lim * IH) ≤ NH := by
    rw [hNH_split]
    have h1 : Real.exp (-(η / 2)) * (Z_lim * Mp_lim * IH) ≤
        ∫ p in S_U, WH H p * Fp p.1 ∂(μ₁.prod μR) := by
      have hpr := hprod_U Fp hFp_cont
      rw [hI1Fp_eq] at hpr
      rw [← hpr, ← integral_const_mul]
      refine setIntegral_mono_on (hI1Fp_prod_int.const_mul _).integrableOn hWHFp_int.integrableOn hSU_m
        fun p hp => ?_
      have hlo := mul_le_mul_of_nonneg_right (hWH_on_U p hp).1 (hFp_nn p.1)
      linarith [show Real.exp (-(η / 2)) * (I₁ p.1 * Real.exp (-H * Φ p.2)) * Fp p.1 =
        Real.exp (-(η / 2)) * ((I₁ p.1 * Fp p.1) * Real.exp (-H * Φ p.2)) by ring]
    have h2 : 0 ≤ ∫ p in S_Uᶜ, WH H p * Fp p.1 ∂(μ₁.prod μR) :=
      setIntegral_nonneg hSU_m.compl fun p _ => mul_nonneg (Real.exp_pos _).le (hFp_nn p.1)
    linarith
  have hNH_hi : NH ≤ (Real.exp (η / 2) + η / 4) * (Z_lim * Mp_lim * IH) := by
    rw [hNH_split]
    have h1 : ∫ p in S_U, WH H p * Fp p.1 ∂(μ₁.prod μR) ≤
        Real.exp (η / 2) * (Z_lim * Mp_lim * IH) := by
      have hpr := hprod_U Fp hFp_cont
      rw [hI1Fp_eq] at hpr
      rw [← hpr, ← integral_const_mul]
      refine setIntegral_mono_on hWHFp_int.integrableOn (hI1Fp_prod_int.const_mul _).integrableOn hSU_m
        fun p hp => ?_
      have hhi := mul_le_mul_of_nonneg_right (hWH_on_U p hp).2 (hFp_nn p.1)
      linarith [show Real.exp (η / 2) * (I₁ p.1 * Real.exp (-H * Φ p.2)) * Fp p.1 =
        Real.exp (η / 2) * ((I₁ p.1 * Fp p.1) * Real.exp (-H * Φ p.2)) by ring]
    have h2 : ∫ p in S_Uᶜ, WH H p * Fp p.1 ∂(μ₁.prod μR) ≤ (3 * BF) * (M_tail * Real.exp (-H * δ)) := by
      calc ∫ p in S_Uᶜ, WH H p * Fp p.1 ∂(μ₁.prod μR)
          ≤ ∫ _p in S_Uᶜ, ((3 * BF) * (M_tail * Real.exp (-H * δ))) ∂(μ₁.prod μR) :=
            setIntegral_mono_on hWHFp_int.integrableOn (integrable_const _).integrableOn hSU_m.compl
              fun p hp => by
                rw [mul_comm (3 * BF)]
                exact mul_le_mul (hWH_on_Uc p hp) (hFp_hi p.1) (hFp_nn p.1)
                  (mul_pos hM_tail_pos (Real.exp_pos _)).le
        _ ≤ ∫ _p, ((3 * BF) * (M_tail * Real.exp (-H * δ))) ∂(μ₁.prod μR) :=
            setIntegral_le_integral (integrable_const _) (Eventually.of_forall fun _ => by positivity)
        _ = (3 * BF) * (M_tail * Real.exp (-H * δ)) := by simp
    have h3 : (3 * BF) * (M_tail * Real.exp (-H * δ)) ≤ (η / 4) * (Z_lim * Mp_lim * IH) := by
      calc (3 * BF) * (M_tail * Real.exp (-H * δ))
          ≤ (3 * BF) * ((η * min Z_lim (Z_lim * Mp_lim) / (4 * (3 * BF + 1))) * IH) :=
            mul_le_mul_of_nonneg_left htail_ratio (by positivity)
        _ ≤ (3 * BF + 1) * ((η * (Z_lim * Mp_lim) / (4 * (3 * BF + 1))) * IH) := by
            refine mul_le_mul (by linarith) ?_
              (mul_nonneg (div_nonneg (mul_nonneg hη_pos.le
                (le_min hZ_lim_pos.le (mul_pos hZ_lim_pos hMp_pos).le)) (by positivity)) hIH_pos.le)
              (by positivity)
            exact mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) hη_pos.le)
                (by positivity))
              hIH_pos.le
        _ = (η / 4) * (Z_lim * Mp_lim * IH) := by
            field_simp [show 3 * BF + 1 ≠ 0 by positivity]
    linarith
  -- Combine `NH / DH` ratio bounds and relate back to `F = Fp - 2 * BF`
  have hFp_shift_H : (∫ p, WH H p * F p.1 ∂(μ₁.prod μR)) / DH = NH / DH - 2 * BF := by
    have hfn : (fun p : (Λ₁ → Spin n) × (R → Spin n) => WH H p * Fp p.1) =
        fun p => WH H p * F p.1 + (2 * BF) * WH H p := by funext p; dsimp only [Fp]; ring
    have hintF : Integrable (fun p => WH H p * F p.1) (μ₁.prod μR) :=
      ((hWH_cont H).mul (hF.comp continuous_fst)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    dsimp only [NH]
    rw [hfn, integral_add hintF (hWH_int.const_mul _), integral_const_mul, add_div,
      mul_div_cancel_right₀ _ hDH_pos.ne', add_sub_cancel_right]
  have hFp_shift_lim : M_lim = Mp_lim - 2 * BF := by
    rw [hM_lim_eq]
    dsimp only [Mp_lim]
    have hfn : (fun σ₁ : Λ₁ → Spin n => I₁ σ₁ * Fp σ₁) =
        fun σ₁ => I₁ σ₁ * F σ₁ + (2 * BF) * I₁ σ₁ := by funext σ₁; dsimp only [Fp]; ring
    have hint1 : Integrable (fun σ₁ => I₁ σ₁ * F σ₁) μ₁ :=
      ((Real.continuous_exp.comp hE₁_cont).mul hF).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint0 : Integrable I₁ μ₁ :=
      (Real.continuous_exp.comp hE₁_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hfn, integral_add hint1 (hint0.const_mul _), integral_const_mul, add_div,
      show ∫ σ₁, I₁ σ₁ ∂μ₁ = Z_lim from rfl,
      mul_div_cancel_right₀ _ hZ_lim_pos.ne', add_sub_cancel_right]
  -- Elementary exponential estimates for `0 < η ≤ 1/4`: `exp (η / 2) ≤ 1 + η` and `1 - η / 2 ≤ exp (-(η / 2))`
  have hexp_hi : Real.exp (η / 2) ≤ 1 + η := by
    have hhalf_le1 : η / 2 ≤ 1 := by linarith only [hη_le_quarter]
    have hbound := Real.exp_bound (x := η / 2) (by rw [abs_of_pos (half_pos hη_pos)]; exact hhalf_le1)
      (n := 2) (by decide)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.succ_eq_add_one] at hbound
    rw [abs_of_pos (half_pos hη_pos)] at hbound
    have h1 := (abs_le.mp hbound).2
    have hsq_le : (η / 2) ^ 2 * 3 / 4 ≤ η / 2 := by
      have hmul : η * (3 * η / 16) ≤ η * (1 / 2) :=
        mul_le_mul_of_nonneg_left (by linarith only [hη_le_quarter]) hη_pos.le
      linarith only [hmul, show (η / 2) ^ 2 * 3 / 4 = η * (3 * η / 16) by ring]
    linarith only [h1, hsq_le]
  have hexp_lo : 1 - η / 2 ≤ Real.exp (-(η / 2)) := by
    have h1 := Real.add_one_le_exp (-(η / 2))
    linarith only [h1]
  have hZI_pos : 0 < Z_lim * IH := mul_pos hZ_lim_pos hIH_pos
  have hratio_hi : NH / DH ≤ ((1 + 2 * η) / (1 - η / 2)) * Mp_lim := by
    have h1 : NH / DH ≤ ((Real.exp (η / 2) + η / 4) * (Z_lim * Mp_lim * IH)) /
        (Real.exp (-(η / 2)) * (Z_lim * IH)) :=
      div_le_div₀ (mul_nonneg (by positivity) (by positivity)) hNH_hi
        (mul_pos (Real.exp_pos _) hZI_pos) hDH_lo
    have hsimp : ((Real.exp (η / 2) + η / 4) * (Z_lim * Mp_lim * IH)) /
        (Real.exp (-(η / 2)) * (Z_lim * IH)) =
        ((Real.exp (η / 2) + η / 4) / Real.exp (-(η / 2))) * Mp_lim := by
      field_simp [hZ_lim_pos.ne', hIH_pos.ne', (Real.exp_pos (-(η / 2))).ne']
    rw [hsimp] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hMp_pos.le)
    exact div_le_div₀ (by linarith only [hη_pos]) (by linarith only [hexp_hi, hη_pos])
      (by linarith only [hη_le_quarter]) hexp_lo
  have hratio_lo : (Real.exp (-(η / 2)) / (Real.exp (η / 2) + η / 4)) * Mp_lim ≤ NH / DH := by
    have hNH_nn : 0 ≤ NH := le_trans (mul_nonneg (Real.exp_pos _).le (by positivity)) hNH_lo
    have h1 : (Real.exp (-(η / 2)) * (Z_lim * Mp_lim * IH)) /
        ((Real.exp (η / 2) + η / 4) * (Z_lim * IH)) ≤ NH / DH :=
      div_le_div₀ hNH_nn hNH_lo hDH_pos hDH_hi
    have hsimp : (Real.exp (-(η / 2)) * (Z_lim * Mp_lim * IH)) /
        ((Real.exp (η / 2) + η / 4) * (Z_lim * IH)) =
        (Real.exp (-(η / 2)) / (Real.exp (η / 2) + η / 4)) * Mp_lim := by
      field_simp [hZ_lim_pos.ne', hIH_pos.ne', show Real.exp (η / 2) + η / 4 ≠ 0 by positivity]
    rwa [hsimp] at h1
  have hratio_lo' : ((1 - η / 2) / (1 + 2 * η)) * Mp_lim ≤ NH / DH := by
    refine (mul_le_mul_of_nonneg_right ?_ hMp_pos.le).trans hratio_lo
    exact div_le_div₀ (Real.exp_pos _).le hexp_lo (by positivity)
      (by linarith only [hexp_hi, hη_pos])
  have herr_hi : ((1 + 2 * η) / (1 - η / 2)) * Mp_lim - Mp_lim ≤ 4 * η * Mp_lim := by
    have hden_pos : 0 < 1 - η / 2 := by linarith only [hη_le_quarter]
    have h1 : (1 + 2 * η) / (1 - η / 2) - 1 = (5 * η / 2) / (1 - η / 2) := by
      calc (1 + 2 * η) / (1 - η / 2) - 1
          = (1 + 2 * η) / (1 - η / 2) - (1 - η / 2) / (1 - η / 2) := by rw [div_self hden_pos.ne']
        _ = ((1 + 2 * η) - (1 - η / 2)) / (1 - η / 2) := (sub_div _ _ _).symm
        _ = (5 * η / 2) / (1 - η / 2) := by congr 1; ring
    have h2 : (5 * η / 2) / (1 - η / 2) ≤ 4 * η := by
      rw [div_le_iff₀ hden_pos]
      have hmul : η * (5 / 2) ≤ η * (4 * (1 - η / 2)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hη_le_quarter]) hη_pos.le
      linarith only [hmul, show 5 * η / 2 = η * (5 / 2) by ring,
        show 4 * η * (1 - η / 2) = η * (4 * (1 - η / 2)) by ring]
    have hmul_mp := mul_le_mul_of_nonneg_right h2 hMp_pos.le
    have h3 : ((1 + 2 * η) / (1 - η / 2)) * Mp_lim - Mp_lim =
        ((1 + 2 * η) / (1 - η / 2) - 1) * Mp_lim := by ring
    rw [h3, h1]; exact hmul_mp
  have herr_lo : Mp_lim - ((1 - η / 2) / (1 + 2 * η)) * Mp_lim ≤ 4 * η * Mp_lim := by
    have hden_pos : 0 < 1 + 2 * η := by linarith only [hη_pos]
    have h1 : 1 - (1 - η / 2) / (1 + 2 * η) = (5 * η / 2) / (1 + 2 * η) := by
      calc 1 - (1 - η / 2) / (1 + 2 * η)
          = (1 + 2 * η) / (1 + 2 * η) - (1 - η / 2) / (1 + 2 * η) := by rw [div_self hden_pos.ne']
        _ = ((1 + 2 * η) - (1 - η / 2)) / (1 + 2 * η) := (sub_div _ _ _).symm
        _ = (5 * η / 2) / (1 + 2 * η) := by congr 1; ring
    have h2 : (5 * η / 2) / (1 + 2 * η) ≤ 4 * η := by
      rw [div_le_iff₀ hden_pos]
      have hmul : η * (5 / 2) ≤ η * (4 * (1 + 2 * η)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hη_pos]) hη_pos.le
      linarith only [hmul, show 5 * η / 2 = η * (5 / 2) by ring,
        show 4 * η * (1 + 2 * η) = η * (4 * (1 + 2 * η)) by ring]
    have hmul_mp := mul_le_mul_of_nonneg_right h2 hMp_pos.le
    have h3 : Mp_lim - ((1 - η / 2) / (1 + 2 * η)) * Mp_lim =
        (1 - (1 - η / 2) / (1 + 2 * η)) * Mp_lim := by ring
    rw [h3, h1]; exact hmul_mp
  rw [Real.dist_eq, hExpect_eq H]
  change |(∫ p, WH H p * F p.1 ∂(μ₁.prod μR)) / DH - M_lim| < ε
  rw [hFp_shift_H, hFp_shift_lim, sub_sub_sub_cancel_right]
  have habs_le : |NH / DH - Mp_lim| ≤ 4 * η * Mp_lim :=
    abs_le.mpr ⟨by linarith only [hratio_lo', herr_lo], by linarith only [hratio_hi, herr_hi]⟩
  calc |NH / DH - Mp_lim|
      ≤ 4 * η * Mp_lim := habs_le
    _ ≤ 4 * η * (3 * BF) := mul_le_mul_of_nonneg_left hMp_le (by positivity)
    _ ≤ 4 * (ε / (48 * BF)) * (3 * BF) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_le_eps zero_le_four) (by positivity)
    _ = ε / 4 := by field_simp [hBF_pos.ne']; ring
    _ < ε := by linarith only [hε]

/-! ### 4. Single-Site & Finite-Volume Spin Measure and Energy Factorizations (`n = 2, 3`) -/

private lemma lintegral_circleAngleLaw_shift_id (g : ℝ → ℝ≥0∞)
    (hper : ∀ θ : ℝ, g (θ + 2 * Real.pi) = g θ) (φ : ℝ) :
    ∫⁻ θ, g (θ + φ) ∂circleAngleLaw = ∫⁻ θ, g θ ∂circleAngleLaw := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hper_nat : ∀ (m : ℕ) (θ : ℝ), g (θ + (m : ℝ) * (2 * Real.pi)) = g θ := by
    intro m; induction m with
    | zero => intro θ; simp
    | succ m ih =>
      intro θ
      have h1 : θ + ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) =
          (θ + (m : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
      rw [h1, hper, ih]
  have hper_int : ∀ (k : ℤ) (θ : ℝ), g (θ + (k : ℝ) * (2 * Real.pi)) = g θ := by
    intro k θ; cases k with
    | ofNat m => simpa using hper_nat m θ
    | negSucc m =>
      have h1 : (θ + ((Int.negSucc m : ℤ) : ℝ) * (2 * Real.pi)) +
          ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) = θ := by
        simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one]; ring
      rw [← hper_nat (m + 1) (θ + ((Int.negSucc m : ℤ) : ℝ) * (2 * Real.pi)), h1]
  set k : ℤ := ⌊φ / (2 * Real.pi)⌋
  set c : ℝ := φ - (k : ℝ) * (2 * Real.pi)
  have hc0 : 0 ≤ c := by linarith [(le_div_iff₀ h2pi).mp (Int.floor_le (φ / (2 * Real.pi)))]
  have hc1 : c < 2 * Real.pi := by linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (φ / (2 * Real.pi)))]
  have hgc : ∀ θ : ℝ, g (θ + φ) = g (θ + c) := fun θ => by
    have h1 : θ + φ = (θ + c) + (k : ℝ) * (2 * Real.pi) := by simp [c]; ring
    rw [h1, hper_int k]
  have hIco : volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi)) =
      volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi)) :=
    Measure.restrict_congr_set Ico_ae_eq_Icc.symm
  rw [circleAngleLaw, lintegral_smul_measure, lintegral_smul_measure, hIco]
  congr 1; rw [funext hgc]
  set a : ℝ := 2 * Real.pi - c
  have hunion1 : Set.Ico (0 : ℝ) (2 * Real.pi) = Set.Ico 0 a ∪ Set.Ico a (2 * Real.pi) := by
    ext x; simp only [Set.mem_union, Set.mem_Ico]; constructor
    · intro hx; by_cases hxa : x < a
      · exact Or.inl ⟨hx.1, hxa⟩
      · exact Or.inr ⟨not_lt.mp hxa, hx.2⟩
    · rintro (hx | hx) <;> constructor <;> linarith
  have hdisj1 : Disjoint (Set.Ico (0 : ℝ) a) (Set.Ico a (2 * Real.pi)) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 => not_lt_of_ge hx2.1 hx1.2
  have hunion2 : Set.Ico (0 : ℝ) (2 * Real.pi) = Set.Ico 0 c ∪ Set.Ico c (2 * Real.pi) := by
    ext x; simp only [Set.mem_union, Set.mem_Ico]; constructor
    · intro hx; by_cases hxc : x < c
      · exact Or.inl ⟨hx.1, hxc⟩
      · exact Or.inr ⟨not_lt.mp hxc, hx.2⟩
    · rintro (hx | hx) <;> constructor <;> linarith
  have hdisj2 : Disjoint (Set.Ico (0 : ℝ) c) (Set.Ico c (2 * Real.pi)) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 => not_lt_of_ge hx2.1 hx1.2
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

/-- Planar rotation by angle `θ` on `Vec 2`. -/
def idRot2Fun (θ : ℝ) (v : Vec 2) : Vec 2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    (fun i => if i.val = 0 then Real.cos θ * v 0 - Real.sin θ * v 1
              else Real.sin θ * v 0 + Real.cos θ * v 1)

lemma idRot2Fun_add (θ : ℝ) (x y : Vec 2) :
    idRot2Fun θ (x + y) = idRot2Fun θ x + idRot2Fun θ y := by
  ext i; fin_cases i
  · change Real.cos θ * (x 0 + y 0) - Real.sin θ * (x 1 + y 1) =
      (Real.cos θ * x 0 - Real.sin θ * x 1) + (Real.cos θ * y 0 - Real.sin θ * y 1); ring
  · change Real.sin θ * (x 0 + y 0) + Real.cos θ * (x 1 + y 1) =
      (Real.sin θ * x 0 + Real.cos θ * x 1) + (Real.sin θ * y 0 + Real.cos θ * y 1); ring

lemma idRot2Fun_smul (θ c : ℝ) (x : Vec 2) :
    idRot2Fun θ (c • x) = c • idRot2Fun θ x := by
  ext i; fin_cases i
  · change Real.cos θ * (c * x 0) - Real.sin θ * (c * x 1) =
      c * (Real.cos θ * x 0 - Real.sin θ * x 1); ring
  · change Real.sin θ * (c * x 0) + Real.cos θ * (c * x 1) =
      c * (Real.sin θ * x 0 + Real.cos θ * x 1); ring

lemma idRot2Fun_comp (θ φ : ℝ) (v : Vec 2) :
    idRot2Fun θ (idRot2Fun φ v) = idRot2Fun (θ + φ) v := by
  ext i; fin_cases i
  · change Real.cos θ * (Real.cos φ * v 0 - Real.sin φ * v 1) -
      Real.sin θ * (Real.sin φ * v 0 + Real.cos φ * v 1) =
      Real.cos (θ + φ) * v 0 - Real.sin (θ + φ) * v 1
    rw [Real.cos_add, Real.sin_add]; ring
  · change Real.sin θ * (Real.cos φ * v 0 - Real.sin φ * v 1) +
      Real.cos θ * (Real.sin φ * v 0 + Real.cos φ * v 1) =
      Real.sin (θ + φ) * v 0 + Real.cos (θ + φ) * v 1
    rw [Real.cos_add, Real.sin_add]; ring

lemma idRot2Fun_zero (v : Vec 2) : idRot2Fun 0 v = v := by
  ext i; fin_cases i
  · change Real.cos 0 * v 0 - Real.sin 0 * v 1 = v 0; simp
  · change Real.sin 0 * v 0 + Real.cos 0 * v 1 = v 1; simp

lemma norm_idRot2Fun (θ : ℝ) (v : Vec 2) : ‖idRot2Fun θ v‖ = ‖v‖ := by
  have hsq : ‖idRot2Fun θ v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    change (Real.cos θ * v 0 - Real.sin θ * v 1) ^ 2 +
      (Real.sin θ * v 0 + Real.cos θ * v 1) ^ 2 = v 0 ^ 2 + v 1 ^ 2
    calc (Real.cos θ * v 0 - Real.sin θ * v 1) ^ 2 + (Real.sin θ * v 0 + Real.cos θ * v 1) ^ 2
        = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by ring
      _ = v 0 ^ 2 + v 1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, one_mul]
  nlinarith [norm_nonneg (idRot2Fun θ v), norm_nonneg v]

/-- `SO(2)` rotation linear isometry by angle `θ`. -/
def idRot2 (θ : ℝ) : Vec 2 ≃ₗᵢ[ℝ] Vec 2 where
  toFun := idRot2Fun θ
  invFun := idRot2Fun (-θ)
  map_add' := idRot2Fun_add θ
  map_smul' := fun c x => idRot2Fun_smul θ c x
  left_inv := fun v => by rw [idRot2Fun_comp, neg_add_cancel, idRot2Fun_zero]
  right_inv := fun v => by rw [idRot2Fun_comp, add_neg_cancel, idRot2Fun_zero]
  norm_map' := norm_idRot2Fun θ

/-- Unit circle spin `(cos θ, sin θ) ∈ Spin 2`. -/
def idCircleSpin (θ : ℝ) : Spin 2 :=
  ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i => if i.val = 0 then Real.cos θ else Real.sin θ), by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm
        (fun i : Fin 2 => if i.val = 0 then Real.cos θ else Real.sin θ)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simpa [Real.norm_eq_abs, sq_abs] using Real.cos_sq_add_sin_sq θ
    nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin 2) ℝ).symm
      (fun i : Fin 2 => if i.val = 0 then Real.cos θ else Real.sin θ))]⟩

lemma rotateSpin_idRot2_idCircleSpin (θ φ : ℝ) :
    rotateSpin (idRot2 θ) (idCircleSpin φ) = idCircleSpin (θ + φ) := by
  apply Subtype.ext; ext i; fin_cases i
  · change Real.cos θ * Real.cos φ - Real.sin θ * Real.sin φ = Real.cos (θ + φ); rw [Real.cos_add]
  · change Real.sin θ * Real.cos φ + Real.cos θ * Real.sin φ = Real.sin (θ + φ); rw [Real.sin_add]

lemma idCircleSpin_add_two_pi (θ : ℝ) : idCircleSpin (θ + 2 * Real.pi) = idCircleSpin θ := by
  apply Subtype.ext; ext i; fin_cases i
  · change Real.cos (θ + 2 * Real.pi) = Real.cos θ; exact Real.cos_add_two_pi θ
  · change Real.sin (θ + 2 * Real.pi) = Real.sin θ; exact Real.sin_add_two_pi θ

lemma idCircleSpin_surj (s : Spin 2) : ∃ φ : ℝ, idCircleSpin φ = s := by
  set x : ℝ := (s : Vec 2) 0
  set y : ℝ := (s : Vec 2) 1
  have hsq : x ^ 2 + y ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq (s : Vec 2)
    rw [mem_sphere_zero_iff_norm.mp s.2, one_pow, Fin.sum_univ_two] at h
    simpa [x, y, Real.norm_eq_abs, sq_abs] using h.symm
  have hx_lo : -1 ≤ x := by nlinarith [sq_nonneg y]
  have hx_hi : x ≤ 1 := by nlinarith [sq_nonneg y]
  refine ⟨if 0 ≤ y then Real.arccos x else -Real.arccos x, ?_⟩
  apply Subtype.ext; ext i; fin_cases i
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

lemma continuous_idCircleSpin : Continuous idCircleSpin := by
  refine Continuous.subtype_mk ?_ _
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  by_cases hi : i.val = 0
  · simp only [hi, ↓reduceIte]; exact Real.continuous_cos
  · simp only [hi, ↓reduceIte]; exact Real.continuous_sin

theorem idUniformSpin_two_eq_map_circleAngleLaw :
    uniformSpin 2 = circleAngleLaw.map idCircleSpin := by
  have hrot_cont : Continuous (fun p : ℝ × Spin 2 => rotateSpin (idRot2 p.1) p.2) := by
    refine Continuous.subtype_mk ?_ _
    have h0 : Continuous (fun p : ℝ × Spin 2 => (p.2 : Vec 2) 0) := by
      have h : (fun p : ℝ × Spin 2 => (p.2 : Vec 2) 0) =
          fun p => spinDot (idBasisSpin (0 : Fin 2)) p.2 := by
        ext p; exact (spinDot_idBasisSpin 0 p.2).symm
      rw [h]; exact continuous_spinDot.comp (continuous_const.prodMk continuous_snd)
    have h1 : Continuous (fun p : ℝ × Spin 2 => (p.2 : Vec 2) 1) := by
      have h : (fun p : ℝ × Spin 2 => (p.2 : Vec 2) 1) =
          fun p => spinDot (idBasisSpin (1 : Fin 2)) p.2 := by
        ext p; exact (spinDot_idBasisSpin 1 p.2).symm
      rw [h]; exact continuous_spinDot.comp (continuous_const.prodMk continuous_snd)
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    by_cases hi : i.val = 0
    · simp only [hi, ↓reduceIte]; change Continuous fun p : ℝ × Spin 2 =>
        Real.cos p.1 * (p.2 : Vec 2) 0 - Real.sin p.1 * (p.2 : Vec 2) 1
      exact ((Real.continuous_cos.comp continuous_fst).mul h0).sub
        ((Real.continuous_sin.comp continuous_fst).mul h1)
    · simp only [hi, ↓reduceIte]; change Continuous fun p : ℝ × Spin 2 =>
        Real.sin p.1 * (p.2 : Vec 2) 0 + Real.cos p.1 * (p.2 : Vec 2) 1
      exact ((Real.continuous_sin.comp continuous_fst).mul h0).add
        ((Real.continuous_cos.comp continuous_fst).mul h1)
  ext A hA
  have hF_meas : Measurable (fun p : ℝ × Spin 2 =>
      A.indicator (fun _ : Spin 2 => (1 : ℝ≥0∞)) (rotateSpin (idRot2 p.1) p.2)) :=
    (measurable_const.indicator hA).comp hrot_cont.measurable
  have hconst_θ : ∀ θ : ℝ,
      ∫⁻ s, A.indicator (fun _ : Spin 2 => (1 : ℝ≥0∞)) (rotateSpin (idRot2 θ) s) ∂(uniformSpin 2) =
        uniformSpin 2 A := by
    intro θ
    have hind : (fun s : Spin 2 => A.indicator (fun _ : Spin 2 => (1 : ℝ≥0∞)) (rotateSpin (idRot2 θ) s)) =
        (rotateSpin (idRot2 θ) ⁻¹' A).indicator (fun _ => (1 : ℝ≥0∞)) := by
      ext s; by_cases hs : rotateSpin (idRot2 θ) s ∈ A <;> simp [Set.indicator, hs]
    rw [hind, lintegral_indicator (measurable_rotateSpin (idRot2 θ) hA), setLIntegral_const, one_mul,
      ← Measure.map_apply (measurable_rotateSpin (idRot2 θ)) hA, uniformSpin_map_rotateSpin]
  have hconst_s : ∀ s : Spin 2,
      ∫⁻ θ, A.indicator (fun _ : Spin 2 => (1 : ℝ≥0∞)) (rotateSpin (idRot2 θ) s) ∂circleAngleLaw =
        (circleAngleLaw.map idCircleSpin) A := by
    intro s
    rcases idCircleSpin_surj s with ⟨φ, rfl⟩
    simp_rw [fun θ => rotateSpin_idRot2_idCircleSpin θ φ]
    have hper : ∀ θ : ℝ, A.indicator (fun _ : Spin 2 => (1 : ℝ≥0∞)) (idCircleSpin (θ + 2 * Real.pi)) =
        A.indicator (fun _ : Spin 2 => (1 : ℝ≥0∞)) (idCircleSpin θ) :=
      fun θ => by congr 1; exact idCircleSpin_add_two_pi θ
    rw [lintegral_circleAngleLaw_shift_id
      (fun θ => A.indicator (fun _ : Spin 2 => (1 : ℝ≥0∞)) (idCircleSpin θ)) hper φ]
    have hind : (fun θ : ℝ => A.indicator (fun _ : Spin 2 => (1 : ℝ≥0∞)) (idCircleSpin θ)) =
        (idCircleSpin ⁻¹' A).indicator (fun _ => (1 : ℝ≥0∞)) := by
      ext θ; by_cases hθ : idCircleSpin θ ∈ A <;> simp [Set.indicator, hθ]
    rw [hind, lintegral_indicator (continuous_idCircleSpin.measurable hA), setLIntegral_const, one_mul,
      Measure.map_apply continuous_idCircleSpin.measurable hA]
  calc uniformSpin 2 A
      = ∫⁻ _θ, uniformSpin 2 A ∂circleAngleLaw := by rw [lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ θ, ∫⁻ s, A.indicator (fun _ : Spin 2 => (1 : ℝ≥0∞)) (rotateSpin (idRot2 θ) s)
          ∂(uniformSpin 2) ∂circleAngleLaw := by congr 1; funext θ; exact (hconst_θ θ).symm
    _ = ∫⁻ s, ∫⁻ θ, A.indicator (fun _ : Spin 2 => (1 : ℝ≥0∞)) (rotateSpin (idRot2 θ) s)
          ∂circleAngleLaw ∂(uniformSpin 2) := lintegral_lintegral_swap hF_meas.aemeasurable
    _ = ∫⁻ _s, (circleAngleLaw.map idCircleSpin) A ∂(uniformSpin 2) := by
        congr 1; funext s; exact hconst_s s
    _ = (circleAngleLaw.map idCircleSpin) A := by rw [lintegral_const, measure_univ, mul_one]

/-- Uniform probability measure on `Bool`. -/
def idUniformBool : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true

instance idUniformBool_isProb : IsProbabilityMeasure idUniformBool := by
  refine ⟨?_⟩
  rw [idUniformBool, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    smul_eq_mul, smul_eq_mul, measure_univ, measure_univ, mul_one, ENNReal.inv_two_add_inv_two]

lemma idUniformBool_singleton (b : Bool) : idUniformBool {b} = (2⁻¹ : ℝ≥0∞) := by
  rw [idUniformBool, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    smul_eq_mul, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton b),
    Measure.dirac_apply' _ (measurableSet_singleton b)]
  cases b <;> simp

lemma lintegral_idUniformBool (f : Bool → ℝ≥0∞) :
    ∫⁻ b, f b ∂idUniformBool = (2⁻¹ : ℝ≥0∞) * f false + (2⁻¹ : ℝ≥0∞) * f true := by
  have hf : (fun b : Bool => f b) = fun b =>
      ({false} : Set Bool).indicator (fun _ => f false) b +
      ({true} : Set Bool).indicator (fun _ => f true) b := by
    funext b; cases b <;> simp [Set.indicator]
  have hm : Measurable (fun b : Bool => ({false} : Set Bool).indicator (fun _ => f false) b) :=
    measurable_const.indicator (measurableSet_singleton false)
  rw [hf, lintegral_add_left hm,
    lintegral_indicator (measurableSet_singleton false),
    lintegral_indicator (measurableSet_singleton true),
    setLIntegral_const, setLIntegral_const, idUniformBool_singleton, idUniformBool_singleton,
    mul_comm (f false), mul_comm (f true)]

/-- Product uniform measure on `V → Bool`. -/
def idUniformBoolPi (V : Type*) [Fintype V] : Measure (V → Bool) :=
  Measure.pi (fun _ : V => idUniformBool)

instance idUniformBoolPi_isProb (V : Type*) [Fintype V] :
    IsProbabilityMeasure (idUniformBoolPi V) := by
  unfold idUniformBoolPi; infer_instance

lemma idUniformBoolPi_singleton {V : Type*} [Fintype V] (σ : V → Bool) :
    idUniformBoolPi V {σ} = ((2 : ℝ≥0∞) ^ Fintype.card V)⁻¹ := by
  have hpi : ({σ} : Set (V → Bool)) = Set.univ.pi (fun v : V => ({σ v} : Set Bool)) := by
    ext τ; simp [funext_iff]
  have hpow : ∀ k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k = ((2 : ℝ≥0∞) ^ k)⁻¹ := by
    intro k
    have hne0 : (2 : ℝ≥0∞) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    have hnetop : (2 : ℝ≥0∞) ^ k ≠ ∞ := by
      clear hne0; induction k with
      | zero => simp
      | succ k ih => rw [pow_succ]; exact ENNReal.mul_ne_top ih (by norm_num)
    have hmul : (2⁻¹ : ℝ≥0∞) ^ k * (2 : ℝ≥0∞) ^ k = 1 := by
      rw [← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow]
    calc (2⁻¹ : ℝ≥0∞) ^ k
        = (2⁻¹ : ℝ≥0∞) ^ k * ((2 : ℝ≥0∞) ^ k * ((2 : ℝ≥0∞) ^ k)⁻¹) := by
          rw [ENNReal.mul_inv_cancel hne0 hnetop, mul_one]
      _ = ((2⁻¹ : ℝ≥0∞) ^ k * (2 : ℝ≥0∞) ^ k) * ((2 : ℝ≥0∞) ^ k)⁻¹ := by rw [mul_assoc]
      _ = ((2 : ℝ≥0∞) ^ k)⁻¹ := by rw [hmul, one_mul]
  rw [hpi, idUniformBoolPi, Measure.pi_pi]
  simp only [idUniformBool_singleton, Finset.prod_const, Finset.card_univ, hpow]

lemma integral_idUniformBoolPi {V : Type*} [Fintype V] (f : (V → Bool) → ℝ) :
    ∫ σ, f σ ∂(idUniformBoolPi V) =
      ((2 : ℝ) ^ Fintype.card V)⁻¹ * ∑ σ : V → Bool, f σ := by
  have hf_eq : f = fun τ => ∑ σ : V → Bool, ({σ} : Set (V → Bool)).indicator (fun _ => f σ) τ := by
    funext τ
    rw [Finset.sum_eq_single τ]
    · simp
    · intro σ _ hστ; simp [Set.indicator, Ne.symm hστ]
    · intro h; exact (h (Finset.mem_univ τ)).elim
  have hint : ∀ σ : V → Bool,
      Integrable (({σ} : Set (V → Bool)).indicator (fun _ => f σ)) (idUniformBoolPi V) :=
    fun σ => (integrable_const (f σ)).indicator (measurableSet_singleton σ)
  conv_lhs => rw [hf_eq]
  dsimp only
  rw [integral_finsetSum _ fun σ _ => hint σ]
  have hterm : ∀ σ : V → Bool,
      ∫ τ, ({σ} : Set (V → Bool)).indicator (fun _ => f σ) τ ∂(idUniformBoolPi V) =
        ((2 : ℝ) ^ Fintype.card V)⁻¹ * f σ := by
    intro σ
    rw [integral_indicator (measurableSet_singleton σ), setIntegral_const, smul_eq_mul,
      Measure.real, idUniformBoolPi_singleton, ENNReal.toReal_inv, ENNReal.toReal_pow]
    norm_num
  simp_rw [hterm]; rw [← Finset.mul_sum]

lemma integral_idUniformBoolPi_isingWeight {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ) :
    ∫ σ : V → Bool, isingWeight E J h σ ∂(idUniformBoolPi V) =
      ((2 : ℝ) ^ Fintype.card V)⁻¹ * isingZ E J h := by
  rw [integral_idUniformBoolPi]
  congr 1; unfold isingZ
  exact Finset.sum_congr (by congr 1; exact Subsingleton.elim _ _) (fun _ _ => rfl)

instance idUniformIcc01_isProb : IsProbabilityMeasure uniformIcc01 := by
  refine ⟨?_⟩
  rw [uniformIcc01, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

lemma idUniformIcc01_ae_Ioo : ∀ᵐ t ∂uniformIcc01, t ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [ae_iff]
  have hsub : {t : ℝ | t ∉ Set.Ioo (0 : ℝ) 1} ∩ Set.Icc (0 : ℝ) 1 ⊆ ({0} : Set ℝ) ∪ {1} := by
    intro t ⟨hnot, h0, h1⟩
    rcases eq_or_lt_of_le h0 with rfl | h0'
    · exact Or.inl rfl
    · rcases eq_or_lt_of_le h1 with rfl | h1'
      · exact Or.inr rfl
      · exact (hnot ⟨h0', h1'⟩).elim
  rw [uniformIcc01, Measure.restrict_apply' measurableSet_Icc]
  exact measure_mono_null hsub (measure_union_null Real.volume_singleton Real.volume_singleton)

/-- Quadrant amplitude map `sin ((π / 2) * clamp01 t)`. -/
def phi2Clamp (t : ℝ) : ℝ := Real.sin ((Real.pi / 2) * clamp01 t)

lemma continuous_phi2Clamp : Continuous phi2Clamp :=
  Real.continuous_sin.comp (continuous_const.mul continuous_clamp01)

lemma monotone_phi2Clamp : Monotone phi2Clamp := by
  intro s t hst
  have hpi : 0 < Real.pi / 2 := by positivity
  have hs0 := clamp01_nonneg s; have hs1 := clamp01_le_one s
  have ht0 := clamp01_nonneg t; have ht1 := clamp01_le_one t
  exact Real.strictMonoOn_sin.monotoneOn
    ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩
    (mul_le_mul_of_nonneg_left (monotone_clamp01 hst) hpi.le)

lemma phi2Clamp_mem_Icc (t : ℝ) : 0 ≤ phi2Clamp t ∧ phi2Clamp t ≤ 1 := by
  have hpi : 0 < Real.pi / 2 := by positivity
  have ht0 := clamp01_nonneg t; have ht1 := clamp01_le_one t
  exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith), Real.sin_le_one _⟩

lemma phi2Clamp_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    phi2Clamp t ∈ Set.Ioo (0 : ℝ) 1 := by
  have hpi : 0 < Real.pi / 2 := by positivity
  rw [phi2Clamp, clamp01_eq_of_mem ht.1.le ht.2.le]
  refine ⟨Real.sin_pos_of_pos_of_lt_pi (by nlinarith [ht.1]) (by nlinarith [ht.2]), ?_⟩
  rw [← Real.sin_pi_div_two]
  exact Real.strictMonoOn_sin ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    ⟨by nlinarith, le_rfl⟩ (by nlinarith [ht.2])

/-- Pushforward single-site XY amplitude law `uniformIcc01.map phi2Clamp` on `(0, 1)`. -/
def xyAmpLaw : Measure ℝ := uniformIcc01.map phi2Clamp

instance xyAmpLaw_isProb : IsProbabilityMeasure xyAmpLaw :=
  idIsProb_map continuous_phi2Clamp.measurable

lemma xyAmpLaw_ae_Ioo : ∀ᵐ a ∂xyAmpLaw, a ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [ae_iff]
  change xyAmpLaw (Set.Ioo (0 : ℝ) 1)ᶜ = 0
  rw [xyAmpLaw, Measure.map_apply continuous_phi2Clamp.measurable measurableSet_Ioo.compl]
  refine measure_mono_null (fun t ht hmem => ht (phi2Clamp_mem_Ioo hmem))
    (ae_iff.mp idUniformIcc01_ae_Ioo)

lemma sqrtComp_phi2Clamp (t : ℝ) :
    sqrtComp (phi2Clamp t) = Real.cos ((Real.pi / 2) * clamp01 t) := by
  have hpi : 0 < Real.pi / 2 := by positivity
  have ht0 := clamp01_nonneg t; have ht1 := clamp01_le_one t
  have hcos_nn : 0 ≤ Real.cos ((Real.pi / 2) * clamp01 t) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩
  have hsq : 1 - (phi2Clamp t) ^ 2 = Real.cos ((Real.pi / 2) * clamp01 t) ^ 2 := by
    unfold phi2Clamp; linarith [Real.sin_sq_add_cos_sq ((Real.pi / 2) * clamp01 t)]
  unfold sqrtComp; rw [hsq, Real.sqrt_sq hcos_nn]

lemma idSpinDot_two (s t : Spin 2) :
    spinDot s t = (s : Vec 2) 0 * (t : Vec 2) 0 + (s : Vec 2) 1 * (t : Vec 2) 1 := by
  unfold spinDot; rw [PiLp.inner_apply, Fin.sum_univ_two, idReal_inner_eq_mul, idReal_inner_eq_mul]

lemma idSpinDot_three (s t : Spin 3) :
    spinDot s t = (s : Vec 3) 0 * (t : Vec 3) 0 + (s : Vec 3) 1 * (t : Vec 3) 1 +
      (s : Vec 3) 2 * (t : Vec 3) 2 := by
  unfold spinDot
  rw [PiLp.inner_apply, Fin.sum_univ_three, idReal_inner_eq_mul, idReal_inner_eq_mul, idReal_inner_eq_mul]

/-- Quadrant parametrization of `Spin 2`. -/
def idCircleSpinFromQuad (t : ℝ) (b₁ b₂ : Bool) : Spin 2 :=
  ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm
    (fun i => if i.val = 0 then isingSpin b₁ * phi2Clamp t
              else isingSpin b₂ * sqrtComp (phi2Clamp t)), by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm
        (fun i : Fin 2 => if i.val = 0 then isingSpin b₁ * phi2Clamp t
                          else isingSpin b₂ * sqrtComp (phi2Clamp t))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      change (isingSpin b₁ * phi2Clamp t) ^ 2 +
        (isingSpin b₂ * sqrtComp (phi2Clamp t)) ^ 2 = 1
      have h01 := phi2Clamp_mem_Icc t
      have hnn : 0 ≤ 1 - (phi2Clamp t) ^ 2 := by nlinarith
      unfold sqrtComp
      rw [mul_pow, mul_pow, isingSpin_sq, isingSpin_sq, one_mul, one_mul, Real.sq_sqrt hnn]; ring
    nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin 2) ℝ).symm
      (fun i : Fin 2 => if i.val = 0 then isingSpin b₁ * phi2Clamp t
                        else isingSpin b₂ * sqrtComp (phi2Clamp t)))]⟩

lemma continuous_idCircleSpinFromQuad :
    Continuous (fun p : (ℝ × Bool) × Bool => idCircleSpinFromQuad p.1.1 p.1.2 p.2) := by
  have hising : Continuous isingSpin := continuous_of_discreteTopology
  refine Continuous.subtype_mk ?_ _
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  by_cases hi : i.val = 0
  · simp only [hi, ↓reduceIte]
    exact (hising.comp (continuous_snd.comp continuous_fst)).mul
      (continuous_phi2Clamp.comp (continuous_fst.comp continuous_fst))
  · simp only [hi, ↓reduceIte]
    exact (hising.comp continuous_snd).mul
      (Real.continuous_sqrt.comp (continuous_const.sub
        ((continuous_phi2Clamp.comp (continuous_fst.comp continuous_fst)).pow 2)))

lemma spinDot_idCircleSpinFromQuad (t₁ t₂ : ℝ) (b₁₁ b₁₂ b₂₁ b₂₂ : Bool) :
    spinDot (idCircleSpinFromQuad t₁ b₁₁ b₁₂) (idCircleSpinFromQuad t₂ b₂₁ b₂₂) =
      (isingSpin b₁₁ * isingSpin b₂₁) * (phi2Clamp t₁ * phi2Clamp t₂) +
      (isingSpin b₁₂ * isingSpin b₂₂) * (sqrtComp (phi2Clamp t₁) * sqrtComp (phi2Clamp t₂)) := by
  rw [idSpinDot_two]
  change (isingSpin b₁₁ * phi2Clamp t₁) * (isingSpin b₂₁ * phi2Clamp t₂) +
    (isingSpin b₁₂ * sqrtComp (phi2Clamp t₁)) * (isingSpin b₂₂ * sqrtComp (phi2Clamp t₂)) = _
  ring

/-- Archimedes hat-box parametrization of `Spin 3` from `(r, b, w ∈ Spin 2)`. -/
def idSphereSpinFromSpin2 (r : ℝ) (b : Bool) (w : Spin 2) : Spin 3 :=
  ⟨(EuclideanSpace.equiv (Fin 3) ℝ).symm
    (fun i => if i.val = 0 then isingSpin b * clamp01 r
              else if i.val = 1 then sqrtComp (clamp01 r) * (w : Vec 2) 0
              else sqrtComp (clamp01 r) * (w : Vec 2) 1), by
    rw [mem_sphere_zero_iff_norm]
    have hw : ((w : Vec 2) 0) ^ 2 + ((w : Vec 2) 1) ^ 2 = 1 := by
      have h2 := EuclideanSpace.norm_sq_eq (w : Vec 2)
      rw [mem_sphere_zero_iff_norm.mp w.2, one_pow, Fin.sum_univ_two] at h2
      simpa [Real.norm_eq_abs, sq_abs] using h2.symm
    have hsq : ‖(EuclideanSpace.equiv (Fin 3) ℝ).symm
        (fun i : Fin 3 => if i.val = 0 then isingSpin b * clamp01 r
                          else if i.val = 1 then sqrtComp (clamp01 r) * (w : Vec 2) 0
                          else sqrtComp (clamp01 r) * (w : Vec 2) 1)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      change (isingSpin b * clamp01 r) ^ 2 +
        (sqrtComp (clamp01 r) * (w : Vec 2) 0) ^ 2 +
        (sqrtComp (clamp01 r) * (w : Vec 2) 1) ^ 2 = 1
      have hnn : 0 ≤ 1 - (clamp01 r) ^ 2 := by
        nlinarith [clamp01_nonneg r, clamp01_le_one r]
      unfold sqrtComp
      rw [mul_pow, mul_pow, mul_pow, isingSpin_sq, one_mul, Real.sq_sqrt hnn]
      calc (clamp01 r) ^ 2 + (1 - (clamp01 r) ^ 2) * ((w : Vec 2) 0) ^ 2 +
            (1 - (clamp01 r) ^ 2) * ((w : Vec 2) 1) ^ 2
          = (clamp01 r) ^ 2 + (1 - (clamp01 r) ^ 2) * (((w : Vec 2) 0) ^ 2 + ((w : Vec 2) 1) ^ 2) := by ring
        _ = 1 := by rw [hw]; ring
    nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin 3) ℝ).symm
      (fun i : Fin 3 => if i.val = 0 then isingSpin b * clamp01 r
                        else if i.val = 1 then sqrtComp (clamp01 r) * (w : Vec 2) 0
                        else sqrtComp (clamp01 r) * (w : Vec 2) 1))]⟩

lemma continuous_idSphereSpinFromSpin2 :
    Continuous (fun p : (ℝ × Bool) × Spin 2 => idSphereSpinFromSpin2 p.1.1 p.1.2 p.2) := by
  have hising : Continuous isingSpin := continuous_of_discreteTopology
  have hw0 : Continuous (fun p : (ℝ × Bool) × Spin 2 => (p.2 : Vec 2) 0) := by
    have h : (fun p : (ℝ × Bool) × Spin 2 => (p.2 : Vec 2) 0) =
        fun p => spinDot (idBasisSpin (0 : Fin 2)) p.2 := by
      ext p; exact (spinDot_idBasisSpin 0 p.2).symm
    rw [h]; exact continuous_spinDot.comp (continuous_const.prodMk continuous_snd)
  have hw1 : Continuous (fun p : (ℝ × Bool) × Spin 2 => (p.2 : Vec 2) 1) := by
    have h : (fun p : (ℝ × Bool) × Spin 2 => (p.2 : Vec 2) 1) =
        fun p => spinDot (idBasisSpin (1 : Fin 2)) p.2 := by
      ext p; exact (spinDot_idBasisSpin 1 p.2).symm
    rw [h]; exact continuous_spinDot.comp (continuous_const.prodMk continuous_snd)
  refine Continuous.subtype_mk ?_ _
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  by_cases hi0 : i.val = 0
  · simp only [hi0, ↓reduceIte]
    exact (hising.comp (continuous_snd.comp continuous_fst)).mul
      (continuous_clamp01.comp (continuous_fst.comp continuous_fst))
  · by_cases hi1 : i.val = 1
    · simp only [hi0, hi1, ↓reduceIte]
      exact (Real.continuous_sqrt.comp (continuous_const.sub
        ((continuous_clamp01.comp (continuous_fst.comp continuous_fst)).pow 2))).mul hw0
    · simp only [hi0, hi1, ↓reduceIte]
      exact (Real.continuous_sqrt.comp (continuous_const.sub
        ((continuous_clamp01.comp (continuous_fst.comp continuous_fst)).pow 2))).mul hw1

lemma spinDot_idSphereSpinFromSpin2 (r₁ r₂ : ℝ) (b₁ b₂ : Bool) (w₁ w₂ : Spin 2) :
    spinDot (idSphereSpinFromSpin2 r₁ b₁ w₁) (idSphereSpinFromSpin2 r₂ b₂ w₂) =
      (isingSpin b₁ * isingSpin b₂) * (clamp01 r₁ * clamp01 r₂) +
      (sqrtComp (clamp01 r₁) * sqrtComp (clamp01 r₂)) * spinDot w₁ w₂ := by
  rw [idSpinDot_three, idSpinDot_two]
  change (isingSpin b₁ * clamp01 r₁) * (isingSpin b₂ * clamp01 r₂) +
    (sqrtComp (clamp01 r₁) * (w₁ : Vec 2) 0) * (sqrtComp (clamp01 r₂) * (w₂ : Vec 2) 0) +
    (sqrtComp (clamp01 r₁) * (w₁ : Vec 2) 1) * (sqrtComp (clamp01 r₂) * (w₂ : Vec 2) 1) = _
  ring

lemma spinDot_idCircleSpin (θ₁ θ₂ : ℝ) :
    spinDot (idCircleSpin θ₁) (idCircleSpin θ₂) = Real.cos (θ₁ - θ₂) := by
  rw [idSpinDot_two]
  change Real.cos θ₁ * Real.cos θ₂ + Real.sin θ₁ * Real.sin θ₂ = Real.cos (θ₁ - θ₂)
  rw [Real.cos_sub]

private lemma lintegral_Ioo_affine_id (g : ℝ → ℝ≥0∞) (hg : Measurable g) (c s : ℝ) (hs : s ≠ 0) :
    ∫⁻ θ in (fun t : ℝ => c + s * t) '' Set.Ioo (0 : ℝ) 1, g θ ∂volume =
      ENNReal.ofReal |s| * ∫⁻ t, g (c + s * t) ∂uniformIcc01 := by
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun t : ℝ => c + s * t) s (Set.Ioo 0 1) t := fun t _ => by
    have h1 : HasDerivAt (fun t : ℝ => c + s * t) (0 + s * 1) t :=
      (hasDerivAt_const t c).add ((hasDerivAt_id t).const_mul s)
    simpa using h1.hasDerivWithinAt
  have hinj : Set.InjOn (fun t : ℝ => c + s * t) (Set.Ioo (0 : ℝ) 1) :=
    fun _ _ _ _ hxy => mul_left_cancel₀ hs (by linarith)
  have hgm : Measurable (fun t : ℝ => g (c + s * t)) :=
    hg.comp (measurable_const.add (measurable_const.mul measurable_id))
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj g,
    lintegral_const_mul _ hgm]
  congr 1; rw [uniformIcc01, Measure.restrict_congr_set Ioo_ae_eq_Icc]

theorem idUniformSpin_two_eq_map_quad :
    uniformSpin 2 =
      ((uniformIcc01.prod idUniformBool).prod idUniformBool).map
        (fun p => idCircleSpinFromQuad p.1.1 p.1.2 p.2) := by
  set p : ℝ := Real.pi / 2
  have hpi : 0 < Real.pi := Real.pi_pos
  have hp : 0 < p := by positivity
  have hp0 : p ≠ 0 := ne_of_gt hp
  have hnp0 : -p ≠ 0 := neg_ne_zero.mpr hp0
  have himg1 : (fun t : ℝ => p + (-p) * t) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 p := by
    ext x; simp only [Set.mem_image, Set.mem_Ioo]; constructor
    · rintro ⟨t, ⟨h0, h1⟩, rfl⟩; exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨h0, h1⟩
      refine ⟨(p - x) / p, ⟨div_pos (by linarith) hp, (div_lt_one hp).mpr (by linarith)⟩, ?_⟩
      field_simp; ring
  have himg2 : (fun t : ℝ => p + p * t) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo p Real.pi := by
    ext x; simp only [Set.mem_image, Set.mem_Ioo]; constructor
    · rintro ⟨t, ⟨h0, h1⟩, rfl⟩; exact ⟨by nlinarith, by simp only [p]; nlinarith [hpi]⟩
    · rintro ⟨h0, h1⟩
      refine ⟨(x - p) / p, ⟨div_pos (by linarith) hp, (div_lt_one hp).mpr (by simp only [p] at *; linarith)⟩, ?_⟩
      field_simp; ring
  have himg3 : (fun t : ℝ => 3 * p + (-p) * t) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo Real.pi (3 * p) := by
    ext x; simp only [Set.mem_image, Set.mem_Ioo]; constructor
    · rintro ⟨t, ⟨h0, h1⟩, rfl⟩; exact ⟨by simp only [p]; nlinarith [hpi], by nlinarith⟩
    · rintro ⟨h0, h1⟩
      refine ⟨(3 * p - x) / p, ⟨div_pos (by linarith) hp, (div_lt_one hp).mpr (by simp only [p] at *; linarith)⟩, ?_⟩
      field_simp; ring
  have himg4 : (fun t : ℝ => 3 * p + p * t) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (3 * p) (2 * Real.pi) := by
    ext x; simp only [Set.mem_image, Set.mem_Ioo]; constructor
    · rintro ⟨t, ⟨h0, h1⟩, rfl⟩; exact ⟨by nlinarith, by simp only [p]; nlinarith [hpi]⟩
    · rintro ⟨h0, h1⟩
      refine ⟨(x - 3 * p) / p, ⟨div_pos (by linarith) hp, (div_lt_one hp).mpr (by simp only [p] at *; linarith)⟩, ?_⟩
      field_simp; ring
  have hq_tt : ∀ t ∈ Set.Icc (0 : ℝ) 1, idCircleSpin (p + (-p) * t) = idCircleSpinFromQuad t true true := by
    intro t ht; apply Subtype.ext; ext i; fin_cases i
    · change Real.cos (p + (-p) * t) = isingSpin true * phi2Clamp t
      rw [show p + (-p) * t = Real.pi / 2 - p * t by simp only [p]; ring,
        Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp [isingSpin, phi2Clamp, clamp01_eq_of_mem ht.1 ht.2, p]
    · change Real.sin (p + (-p) * t) = isingSpin true * sqrtComp (phi2Clamp t)
      rw [sqrtComp_phi2Clamp, show p + (-p) * t = Real.pi / 2 - p * t by simp only [p]; ring,
        Real.sin_sub, Real.sin_pi_div_two, Real.cos_pi_div_two]
      simp [isingSpin, clamp01_eq_of_mem ht.1 ht.2, p]
  have hq_ft : ∀ t ∈ Set.Icc (0 : ℝ) 1, idCircleSpin (p + p * t) = idCircleSpinFromQuad t false true := by
    intro t ht; apply Subtype.ext; ext i; fin_cases i
    · change Real.cos (p + p * t) = isingSpin false * phi2Clamp t
      rw [show p + p * t = Real.pi / 2 + p * t by rfl,
        Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp [isingSpin, phi2Clamp, clamp01_eq_of_mem ht.1 ht.2, p]
    · change Real.sin (p + p * t) = isingSpin true * sqrtComp (phi2Clamp t)
      rw [sqrtComp_phi2Clamp, show p + p * t = Real.pi / 2 + p * t by rfl,
        Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]
      simp [isingSpin, clamp01_eq_of_mem ht.1 ht.2, p]
  have hq_ff : ∀ t ∈ Set.Icc (0 : ℝ) 1, idCircleSpin (3 * p + (-p) * t) = idCircleSpinFromQuad t false false := by
    intro t ht; apply Subtype.ext; ext i; fin_cases i
    · change Real.cos (3 * p + (-p) * t) = isingSpin false * phi2Clamp t
      rw [show 3 * p + (-p) * t = (Real.pi / 2 - p * t) + Real.pi by simp only [p]; ring,
        Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp [isingSpin, phi2Clamp, clamp01_eq_of_mem ht.1 ht.2, p]
    · change Real.sin (3 * p + (-p) * t) = isingSpin false * sqrtComp (phi2Clamp t)
      rw [sqrtComp_phi2Clamp,
        show 3 * p + (-p) * t = (Real.pi / 2 - p * t) + Real.pi by simp only [p]; ring,
        Real.sin_add, Real.cos_pi, Real.sin_pi, Real.sin_sub, Real.sin_pi_div_two, Real.cos_pi_div_two]
      simp [isingSpin, clamp01_eq_of_mem ht.1 ht.2, p]
  have hq_tf : ∀ t ∈ Set.Icc (0 : ℝ) 1, idCircleSpin (3 * p + p * t) = idCircleSpinFromQuad t true false := by
    intro t ht; apply Subtype.ext; ext i; fin_cases i
    · change Real.cos (3 * p + p * t) = isingSpin true * phi2Clamp t
      rw [show 3 * p + p * t = (Real.pi / 2 + p * t) + Real.pi by simp only [p]; ring,
        Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp [isingSpin, phi2Clamp, clamp01_eq_of_mem ht.1 ht.2, p]
    · change Real.sin (3 * p + p * t) = isingSpin false * sqrtComp (phi2Clamp t)
      rw [sqrtComp_phi2Clamp,
        show 3 * p + p * t = (Real.pi / 2 + p * t) + Real.pi by simp only [p]; ring,
        Real.sin_add, Real.cos_pi, Real.sin_pi, Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]
      simp [isingSpin, clamp01_eq_of_mem ht.1 ht.2, p]
  let I₁ : Set ℝ := Set.Ioo 0 p
  let I₂ : Set ℝ := Set.Ioo p Real.pi
  let I₃ : Set ℝ := Set.Ioo Real.pi (3 * p)
  let I₄ : Set ℝ := Set.Ioo (3 * p) (2 * Real.pi)
  let U : Set ℝ := ((I₁ ∪ I₂) ∪ I₃) ∪ I₄
  have hdisj12 : Disjoint I₁ I₂ := Set.disjoint_left.mpr fun _ h1 h2 => by linarith [h1.2, h2.1]
  have hdisj123 : Disjoint (I₁ ∪ I₂) I₃ := Set.disjoint_left.mpr fun _ h1 h2 => by
    rcases h1 with h1 | h1 <;> linarith [h1.2, h2.1, show p < Real.pi by simp only [p]; linarith [hpi]]
  have hdisj1234 : Disjoint ((I₁ ∪ I₂) ∪ I₃) I₄ := Set.disjoint_left.mpr fun _ h1 h2 => by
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
        by_cases e0 : x = 0; · exact Or.inl e0
        by_cases ep : x = p; · exact Or.inr (Or.inl ep)
        by_cases epi : x = Real.pi; · exact Or.inr (Or.inr (Or.inl epi))
        by_cases e3p : x = 3 * p; · exact Or.inr (Or.inr (Or.inr (Or.inl e3p)))
        by_cases e2pi : x = 2 * Real.pi; · exact Or.inr (Or.inr (Or.inr (Or.inr e2pi)))
        exfalso
        have h0' : 0 < x := lt_of_le_of_ne hx0 (Ne.symm e0)
        have hp' : p < x := lt_of_le_of_ne (h1.resolve_left (not_le.mpr h0')) (Ne.symm ep)
        have hpi' : Real.pi < x := lt_of_le_of_ne (h2.resolve_left (not_le.mpr hp')) (Ne.symm epi)
        have h3p' : 3 * p < x := lt_of_le_of_ne (h3.resolve_left (not_le.mpr hpi')) (Ne.symm e3p)
        exact e2pi (le_antisymm hx2pi (h4.resolve_left (not_le.mpr h3p')))
      exact measure_mono_null hsub (measure_union_null Real.volume_singleton
        (measure_union_null Real.volume_singleton
          (measure_union_null Real.volume_singleton
            (measure_union_null Real.volume_singleton Real.volume_singleton))))
    · have hempty : U \ Set.Icc (0 : ℝ) (2 * Real.pi) = ∅ := by
        rw [Set.diff_eq_empty]; intro x hx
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
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  rw [idUniformSpin_two_eq_map_circleAngleLaw]
  ext A hA
  set g : ℝ → ℝ≥0∞ := (idCircleSpin ⁻¹' A).indicator (fun _ => (1 : ℝ≥0∞))
  have hg_meas : Measurable g := measurable_const.indicator (continuous_idCircleSpin.measurable hA)
  set F : (ℝ × Bool) × Bool → ℝ≥0∞ :=
    fun q => A.indicator (fun _ : Spin 2 => (1 : ℝ≥0∞)) (idCircleSpinFromQuad q.1.1 q.1.2 q.2)
  have hF_meas : Measurable F :=
    (measurable_const.indicator hA).comp continuous_idCircleSpinFromQuad.measurable
  have hcongr : ∀ (f : ℝ → ℝ) (b₁ b₂ : Bool),
      (∀ t ∈ Set.Icc (0 : ℝ) 1, idCircleSpin (f t) = idCircleSpinFromQuad t b₁ b₂) →
      ∫⁻ t, g (f t) ∂uniformIcc01 = ∫⁻ t, F ((t, b₁), b₂) ∂uniformIcc01 := by
    intro f b₁ b₂ hf
    rw [uniformIcc01, ← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc]
    congr 1; funext t
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · simp only [Set.indicator, ht, ↓reduceIte, g, F, Set.mem_preimage, hf t ht]
    · simp only [Set.indicator, ht, ↓reduceIte]
  have hL : (circleAngleLaw.map idCircleSpin) A =
      (2⁻¹ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) *
        (((∫⁻ t, F ((t, true), true) ∂uniformIcc01 + ∫⁻ t, F ((t, false), true) ∂uniformIcc01) +
          ∫⁻ t, F ((t, false), false) ∂uniformIcc01) +
          ∫⁻ t, F ((t, true), false) ∂uniformIcc01) := by
    rw [Measure.map_apply continuous_idCircleSpin.measurable hA, circleAngleLaw,
      Measure.smul_apply, smul_eq_mul, Measure.restrict_congr_set hae_set,
      ← one_mul ((volume.restrict U) (idCircleSpin ⁻¹' A)), ← setLIntegral_const,
      ← lintegral_indicator (continuous_idCircleSpin.measurable hA)]
    change (ENNReal.ofReal (2 * Real.pi))⁻¹ * ∫⁻ θ in U, g θ ∂volume = _
    rw [lintegral_union measurableSet_Ioo hdisj1234,
      lintegral_union measurableSet_Ioo hdisj123,
      lintegral_union measurableSet_Ioo hdisj12]
    dsimp only [I₁, I₂, I₃, I₄]
    rw [← himg1, ← himg2, ← himg3, ← himg4,
      lintegral_Ioo_affine_id g hg_meas p (-p) hnp0,
      lintegral_Ioo_affine_id g hg_meas p p hp0,
      lintegral_Ioo_affine_id g hg_meas (3 * p) (-p) hnp0,
      lintegral_Ioo_affine_id g hg_meas (3 * p) p hp0,
      abs_neg, abs_of_pos hp,
      hcongr _ true true hq_tt, hcongr _ false true hq_ft,
      hcongr _ false false hq_ff, hcongr _ true false hq_tf,
      ← mul_add, ← mul_add, ← mul_add, ← mul_assoc, hconst]
  have hR : (((uniformIcc01.prod idUniformBool).prod idUniformBool).map
      (fun q => idCircleSpinFromQuad q.1.1 q.1.2 q.2)) A =
      (2⁻¹ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) *
        (((∫⁻ t, F ((t, true), true) ∂uniformIcc01 + ∫⁻ t, F ((t, false), true) ∂uniformIcc01) +
          ∫⁻ t, F ((t, false), false) ∂uniformIcc01) +
          ∫⁻ t, F ((t, true), false) ∂uniformIcc01) := by
    rw [Measure.map_apply continuous_idCircleSpinFromQuad.measurable hA,
      ← one_mul (((uniformIcc01.prod idUniformBool).prod idUniformBool) _),
      ← setLIntegral_const, ← lintegral_indicator (continuous_idCircleSpinFromQuad.measurable hA)]
    have hind : ((fun q : (ℝ × Bool) × Bool => idCircleSpinFromQuad q.1.1 q.1.2 q.2) ⁻¹' A).indicator
        (fun _ => (1 : ℝ≥0∞)) = F := by
      funext q; by_cases hq : idCircleSpinFromQuad q.1.1 q.1.2 q.2 ∈ A <;> simp [Set.indicator, F, hq]
    rw [hind, lintegral_prod _ hF_meas.aemeasurable]
    simp_rw [lintegral_idUniformBool]
    have hF_f : Measurable (fun x : ℝ × Bool => F (x, false)) :=
      hF_meas.comp (measurable_id.prodMk measurable_const)
    have hF_t : Measurable (fun x : ℝ × Bool => F (x, true)) :=
      hF_meas.comp (measurable_id.prodMk measurable_const)
    have hF_ft_m : Measurable (fun x : ℝ × Bool =>
        (2⁻¹ : ℝ≥0∞) * F (x, false) + (2⁻¹ : ℝ≥0∞) * F (x, true)) :=
      (measurable_const.mul hF_f).add (measurable_const.mul hF_t)
    rw [lintegral_prod _ hF_ft_m.aemeasurable]
    simp_rw [lintegral_idUniformBool]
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
    simp only [mul_add, ← mul_assoc]; ac_rfl
  rw [hL, hR]

private lemma lintegral_mul_left_real_id (g : ℝ → ℝ≥0∞) (hg : Measurable g) {r : ℝ} (hr : 0 < r) :
    ∫⁻ y, g y ∂volume = ENNReal.ofReal r * ∫⁻ x, g (r * x) ∂volume := by
  have hderiv : ∀ x ∈ (Set.univ : Set ℝ), HasDerivWithinAt (fun x : ℝ => r * x) r Set.univ x :=
    fun x _ => by simpa using (hasDerivAt_id x).const_mul r
  have hinj : Set.InjOn (fun x : ℝ => r * x) Set.univ := fun _ _ _ _ hxy => mul_left_cancel₀ hr.ne' hxy
  have himg : (fun x : ℝ => r * x) '' (Set.univ : Set ℝ) = Set.univ := by
    ext y; simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
    exact ⟨r⁻¹ * y, by field_simp [hr.ne']⟩
  have hgm : Measurable (fun x : ℝ => g (r * x)) := hg.comp (measurable_const.mul measurable_id)
  calc ∫⁻ y, g y ∂volume
      = ∫⁻ y in (fun x : ℝ => r * x) '' Set.univ, g y ∂volume := by rw [himg, Measure.restrict_univ]
    _ = ∫⁻ x in Set.univ, ENNReal.ofReal |r| * g (r * x) ∂volume :=
        lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ hderiv hinj g
    _ = ENNReal.ofReal r * ∫⁻ x, g (r * x) ∂volume := by
        rw [Measure.restrict_univ, abs_of_pos hr, lintegral_const_mul _ hgm]

private lemma lintegral_fin2_eq_iterated_id (g : (Fin 2 → ℝ) → ℝ≥0∞) (hg : Measurable g) :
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
    intro q; ext i; fin_cases i
    · change e2.symm (a, e1.symm (b, q)) 0 = a; simp [e2]
    · change e2.symm (a, e1.symm (b, q)) (Fin.succ 0) = b
      rw [show (Fin.succ (0 : Fin 1) : Fin 2) = Fin.succAbove 0 0 from
        (congrFun Fin.succAbove_zero 0).symm]
      simp [e2, e1]
  simp_rw [hval]; rw [lintegral_const, h0univ, mul_one]

private lemma volume_vec2_preimage_inv_smul_id {S : Set (Vec 2)} (hS : MeasurableSet S)
    {r : ℝ} (hr : 0 < r) :
    (volume : Measure (Vec 2)) ((fun y : Vec 2 => r⁻¹ • y) ⁻¹' S) =
      ENNReal.ofReal (r ^ 2) * (volume : Measure (Vec 2)) S := by
  have hmap : (volume : Measure (Fin 2 → ℝ)).map (EuclideanSpace.equiv (Fin 2) ℝ).symm =
      (volume : Measure (Vec 2)) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm.map_eq
  have htoVec_m : Measurable ((EuclideanSpace.equiv (Fin 2) ℝ).symm : (Fin 2 → ℝ) → Vec 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.measurable
  have hsmul_m : Measurable (fun y : Vec 2 => r⁻¹ • y) := (continuous_const_smul r⁻¹).measurable
  let h : (Fin 2 → ℝ) → ℝ≥0∞ :=
    fun x => S.indicator (fun _ => (1 : ℝ≥0∞)) ((EuclideanSpace.equiv (Fin 2) ℝ).symm x)
  have hh_m : Measurable h := (measurable_const.indicator hS).comp htoVec_m
  have hcomp_eq : ∀ x : Fin 2 → ℝ,
      ((fun y : Vec 2 => r⁻¹ • y) ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞))
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm x) = h (fun i => r⁻¹ * x i) := by
    intro x
    have hsm : r⁻¹ • (EuclideanSpace.equiv (Fin 2) ℝ).symm x =
        (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i => r⁻¹ * x i) := by ext i; rfl
    by_cases hx : r⁻¹ • (EuclideanSpace.equiv (Fin 2) ℝ).symm x ∈ S
    · have hx' : (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i => r⁻¹ * x i) ∈ S := by rwa [← hsm]
      simp only [Set.indicator, Set.mem_preimage, h, hx, hx', ↓reduceIte]
    · have hx' : (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i => r⁻¹ * x i) ∉ S := by rwa [← hsm]
      simp only [Set.indicator, Set.mem_preimage, h, hx, hx', ↓reduceIte]
  have hscale : ∫⁻ x : Fin 2 → ℝ, h (fun i => r⁻¹ * x i) ∂volume =
      ENNReal.ofReal (r ^ 2) * ∫⁻ x : Fin 2 → ℝ, h x ∂volume := by
    have hh_sc : Measurable (fun x : Fin 2 → ℝ => h (fun i => r⁻¹ * x i)) :=
      hh_m.comp (measurable_pi_iff.mpr fun i => measurable_const.mul (measurable_pi_apply i))
    rw [lintegral_fin2_eq_iterated_id _ hh_sc, lintegral_fin2_eq_iterated_id h hh_m]
    have hpair : Measurable (fun p : ℝ × ℝ => h (fun i : Fin 2 => r⁻¹ * (if i = 0 then p.1 else p.2))) :=
      hh_m.comp (measurable_pi_iff.mpr fun i => by
        by_cases hi : i = 0
        · simp only [hi, ↓reduceIte]; exact measurable_const.mul measurable_fst
        · simp only [hi, ↓reduceIte]; exact measurable_const.mul measurable_snd)
    rw [lintegral_mul_left_real_id _ hpair.lintegral_prod_right' hr]
    have hinner : ∀ a : ℝ,
        ∫⁻ b : ℝ, h (fun i : Fin 2 => r⁻¹ * (if i = 0 then r * a else b)) ∂volume =
          ENNReal.ofReal r * ∫⁻ b : ℝ, h (fun i : Fin 2 => if i = 0 then a else b) ∂volume := by
      intro a
      have hba : Measurable (fun b : ℝ => h (fun i : Fin 2 => r⁻¹ * (if i = 0 then r * a else b))) :=
        hpair.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_mul_left_real_id _ hba hr]
      congr 1; congr 1; funext b; congr 1; ext i; fin_cases i <;> simp [inv_mul_cancel_left₀ hr.ne']
    simp_rw [hinner]
    have hpair0 : Measurable (fun p : ℝ × ℝ => h (fun i : Fin 2 => if i = 0 then p.1 else p.2)) :=
      hh_m.comp (measurable_pi_iff.mpr fun i => by
        by_cases hi : i = 0
        · simp only [hi, ↓reduceIte]; exact measurable_fst
        · simp only [hi, ↓reduceIte]; exact measurable_snd)
    rw [lintegral_const_mul _ hpair0.lintegral_prod_right', ← mul_assoc,
      ← ENNReal.ofReal_mul hr.le, ← sq]
  calc (volume : Measure (Vec 2)) ((fun y : Vec 2 => r⁻¹ • y) ⁻¹' S)
      = ∫⁻ y : Vec 2, ((fun y : Vec 2 => r⁻¹ • y) ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞)) y ∂volume := by
        rw [lintegral_indicator (hsmul_m hS), setLIntegral_const, one_mul]
    _ = ∫⁻ x : Fin 2 → ℝ, ((fun y : Vec 2 => r⁻¹ • y) ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞))
          ((EuclideanSpace.equiv (Fin 2) ℝ).symm x) ∂volume := by
        rw [← hmap, lintegral_map (measurable_const.indicator (hsmul_m hS)) htoVec_m]
    _ = ∫⁻ x : Fin 2 → ℝ, h (fun i => r⁻¹ * x i) ∂volume := lintegral_congr hcomp_eq
    _ = ENNReal.ofReal (r ^ 2) * ∫⁻ x : Fin 2 → ℝ, h x ∂volume := hscale
    _ = ENNReal.ofReal (r ^ 2) * ∫⁻ y : Vec 2, S.indicator (fun _ => (1 : ℝ≥0∞)) y ∂volume := by
        congr 1; rw [← hmap, lintegral_map (measurable_const.indicator hS) htoVec_m]
    _ = ENNReal.ofReal (r ^ 2) * (volume : Measure (Vec 2)) S := by
        rw [lintegral_indicator hS, setLIntegral_const, one_mul]

private def idNormSpin2 (y : Vec 2) : Spin 2 :=
  if hy : y = 0 then idBasisSpin (0 : Fin 2)
  else ⟨‖y‖⁻¹ • y, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hy)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]⟩

private lemma measurable_idNormSpin2 : Measurable idNormSpin2 := by
  have hval : Measurable (fun y : Vec 2 => (idNormSpin2 y : Vec 2)) := by
    have hfun : (fun y : Vec 2 => (idNormSpin2 y : Vec 2)) =
        ({y : Vec 2 | y = 0}).piecewise (fun _ => (idBasisSpin (0 : Fin 2) : Vec 2))
          (fun y => ‖y‖⁻¹ • y) := by
      funext y; by_cases hy : y = 0 <;> simp [Set.piecewise, idNormSpin2, hy]
    rw [hfun]
    exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
      ((continuous_norm.measurable.inv).smul measurable_id)
  exact hval.subtype_mk

private lemma idNormSpin2_smul_pos {y : Vec 2} (hy : y ≠ 0) {r : ℝ} (hr : 0 < r) :
    idNormSpin2 (r • y) = idNormSpin2 y := by
  have hry : r • y ≠ 0 := smul_ne_zero hr.ne' hy
  apply Subtype.ext
  simp only [idNormSpin2, hy, hry, ↓reduceDIte]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, smul_smul, mul_inv]
  congr 1; field_simp [hr.ne']

private lemma volume_annulus_vec2_id {B : Set (Spin 2)} (hB : MeasurableSet B)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂) :
    (volume : Measure (Vec 2)) {y : Vec 2 | y ≠ 0 ∧ r₁ < ‖y‖ ∧ ‖y‖ < r₂ ∧ idNormSpin2 y ∈ B} =
      ENNReal.ofReal ((r₂ ^ 2 - r₁ ^ 2) / 2) * (volume : Measure (Vec 2)).toSphere B := by
  set σ : ℝ≥0∞ := (volume : Measure (Vec 2)).toSphere B
  have hσ_nt : σ ≠ ∞ := measure_ne_top _ B
  let S : ℝ → Set (Vec 2) := fun r => {y : Vec 2 | y ≠ 0 ∧ ‖y‖ < r ∧ idNormSpin2 y ∈ B}
  let S_le : ℝ → Set (Vec 2) := fun r => {y : Vec 2 | y ≠ 0 ∧ ‖y‖ ≤ r ∧ idNormSpin2 y ∈ B}
  have hS_m : ∀ r : ℝ, MeasurableSet (S r) := fun r =>
    (measurableSet_singleton (0 : Vec 2)).compl.inter
      ((measurableSet_lt continuous_norm.measurable measurable_const).inter (measurable_idNormSpin2 hB))
  have hSle_m : ∀ r : ℝ, MeasurableSet (S_le r) := fun r =>
    (measurableSet_singleton (0 : Vec 2)).compl.inter
      ((measurableSet_le continuous_norm.measurable measurable_const).inter (measurable_idNormSpin2 hB))
  have hS1_eq : S 1 = Set.Ioo (0 : ℝ) 1 • (Subtype.val '' B) := by
    ext y
    simp only [S, Set.mem_setOf_eq, Set.mem_smul, Set.mem_Ioo, Set.mem_image]
    constructor
    · rintro ⟨hy, hlt, hmem⟩
      refine ⟨‖y‖, ⟨norm_pos_iff.mpr hy, hlt⟩, (idNormSpin2 y : Vec 2), ⟨idNormSpin2 y, hmem, rfl⟩, ?_⟩
      simp only [idNormSpin2, hy, ↓reduceDIte, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy), one_smul]
    · rintro ⟨t, ⟨ht0, ht1⟩, _, ⟨w, hwB, rfl⟩, rfl⟩
      have hwn : ‖(w : Vec 2)‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
      have hnorm : ‖t • (w : Vec 2)‖ = t := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0, hwn, mul_one]
      have hne : t • (w : Vec 2) ≠ 0 := fun h0 => by rw [h0, norm_zero] at hnorm; linarith
      refine ⟨hne, by linarith, ?_⟩
      have hnw : idNormSpin2 (t • (w : Vec 2)) = w := by
        apply Subtype.ext
        simp only [idNormSpin2, hne, ↓reduceDIte, hnorm, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
      rwa [hnw]
  have htoSphere : σ = 2 * (volume : Measure (Vec 2)) (S 1) := by
    have hdim : Module.finrank ℝ (Vec 2) = 2 := finrank_euclideanSpace_fin
    have h := (volume : Measure (Vec 2)).toSphere_apply' hB
    rw [hdim, ← hS1_eq] at h; simpa [σ] using h
  have hS_vol : ∀ r : ℝ, 0 ≤ r →
      (volume : Measure (Vec 2)) (S r) = ENNReal.ofReal (r ^ 2 / 2) * σ := by
    intro r hr
    rcases eq_or_lt_of_le hr with rfl | hrpos
    · have hempty : S 0 = ∅ := by
        ext y; simp only [S, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro _ hlt; exact absurd hlt (not_lt_of_ge (norm_nonneg y))
      simp [hempty]
    · have hpre : S r = (fun y : Vec 2 => r⁻¹ • y) ⁻¹' S 1 := by
        ext y; simp only [S, Set.mem_preimage, Set.mem_setOf_eq]; constructor
        · rintro ⟨hy, hlt, hmem⟩
          have hry : r⁻¹ • y ≠ 0 := smul_ne_zero (inv_ne_zero hrpos.ne') hy
          refine ⟨hry, ?_, ?_⟩
          · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrpos), inv_mul_lt_iff₀ hrpos]
            simpa using hlt
          · rwa [idNormSpin2_smul_pos hy (inv_pos.mpr hrpos)]
        · rintro ⟨hry, hlt, hmem⟩
          have hy : y ≠ 0 := fun h0 => hry (by simp [h0])
          refine ⟨hy, ?_, ?_⟩
          · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrpos), inv_mul_lt_iff₀ hrpos] at hlt
            simpa using hlt
          · rwa [idNormSpin2_smul_pos hy (inv_pos.mpr hrpos)] at hmem
      rw [hpre, volume_vec2_preimage_inv_smul_id (hS_m 1) hrpos, htoSphere,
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
        rw [← hS_vol r hr]; exact measure_mono fun y ⟨hy, hlt, hm⟩ => ⟨hy, hlt.le, hm⟩
      have hhi_eps : ∀ ε : ℝ, 0 < ε →
          (volume : Measure (Vec 2)) (S_le r) ≤ ENNReal.ofReal ((r + ε) ^ 2 / 2) * σ := by
        intro ε hε; rw [← hS_vol (r + ε) (by linarith)]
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
        have hv_le : ∀ ε : ℝ, 0 < ε → v ≤ ((r + ε) ^ 2 / 2) * s := fun ε hε => by
          have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hσ_nt) (hhi_eps ε hε)
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1; exact h1
        by_contra hlt
        have hlt' : (r ^ 2 / 2) * s < v := not_le.mp hlt
        set δ : ℝ := v - (r ^ 2 / 2) * s
        have hδ_eq : δ = v - (r ^ 2 / 2) * s := rfl
        have hδ : 0 < δ := sub_pos.mpr hlt'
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
  · have hempty : {y : Vec 2 | y ≠ 0 ∧ r₁ < ‖y‖ ∧ ‖y‖ < r₁ ∧ idNormSpin2 y ∈ B} = ∅ := by
      ext y; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ h1 h2 _; linarith
    simp [hempty]
  · have heq : {y : Vec 2 | y ≠ 0 ∧ r₁ < ‖y‖ ∧ ‖y‖ < r₂ ∧ idNormSpin2 y ∈ B} = S r₂ \ S_le r₁ := by
      ext y; simp only [S, S_le, Set.mem_diff, Set.mem_setOf_eq]; constructor
      · rintro ⟨hy, h1, h2, hm⟩; exact ⟨⟨hy, h2, hm⟩, fun ⟨_, hle, _⟩ => not_lt_of_ge hle h1⟩
      · rintro ⟨⟨hy, h2, hm⟩, hnot⟩
        exact ⟨hy, lt_of_not_ge fun hle => hnot ⟨hy, hle, hm⟩, h2, hm⟩
    have hsub : S_le r₁ ⊆ S r₂ := fun y ⟨hy, hle, hm⟩ => ⟨hy, lt_of_le_of_lt hle hlt, hm⟩
    have hSle_nt : (volume : Measure (Vec 2)) (S_le r₁) ≠ ∞ := by
      rw [hSle_vol r₁ hr₁]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hσ_nt
    rw [heq, measure_diff hsub (hSle_m r₁).nullMeasurableSet hSle_nt,
      hS_vol r₂ (by linarith), hSle_vol r₁ hr₁]
    have hadd : ENNReal.ofReal ((r₂ ^ 2 - r₁ ^ 2) / 2) * σ + ENNReal.ofReal (r₁ ^ 2 / 2) * σ =
        ENNReal.ofReal (r₂ ^ 2 / 2) * σ := by
      rw [← add_mul, ← ENNReal.ofReal_add (by nlinarith) (by positivity)]
      congr 2; ring
    rw [← hadd, ENNReal.add_sub_cancel_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hσ_nt)]

lemma idSpin3_norm_sq (s : Spin 3) :
    ((s : Vec 3) 0) ^ 2 + ((s : Vec 3) 1) ^ 2 + ((s : Vec 3) 2) ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq (s : Vec 3)
  rw [mem_sphere_zero_iff_norm.mp s.2, one_pow, Fin.sum_univ_three] at h
  simpa [Real.norm_eq_abs, sq_abs] using h.symm

private def idProj2Vec (s : Spin 3) : Vec 2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i => if i = 0 then (s : Vec 3) 1 else (s : Vec 3) 2)

private lemma continuous_idProj2Vec : Continuous idProj2Vec := by
  have h1 : Continuous (fun s : Spin 3 => (s : Vec 3) 1) := by
    have h : (fun s : Spin 3 => (s : Vec 3) 1) = fun s => spinDot (idBasisSpin (1 : Fin 3)) s := by
      ext s; exact (spinDot_idBasisSpin 1 s).symm
    rw [h]; exact continuous_spinDot.comp (continuous_const.prodMk continuous_id)
  have h2 : Continuous (fun s : Spin 3 => (s : Vec 3) 2) := by
    have h : (fun s : Spin 3 => (s : Vec 3) 2) = fun s => spinDot (idBasisSpin (2 : Fin 3)) s := by
      ext s; exact (spinDot_idBasisSpin 2 s).symm
    rw [h]; exact continuous_spinDot.comp (continuous_const.prodMk continuous_id)
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  by_cases hi : i = 0
  · simp only [hi, ↓reduceIte]; exact h1
  · simp only [hi, ↓reduceIte]; exact h2

private def idSplit3Fun (v : Vec 3) : ℝ × Vec 2 :=
  (v 0, (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i => if i = 0 then v 1 else v 2))

private lemma measurePreserving_idSplit3Fun :
    MeasurePreserving idSplit3Fun (volume : Measure (Vec 3))
      ((volume : Measure ℝ).prod (volume : Measure (Vec 2))) := by
  have hmp3 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hmp_pi := measurePreserving_piFinSuccAbove (fun _ : Fin 3 => (volume : Measure ℝ)) 0
  have hmp2 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm
  have hcomp := ((MeasurePreserving.id (volume : Measure ℝ)).prod hmp2).comp (hmp_pi.comp hmp3)
  have hfun : (fun v : Vec 3 =>
      ((Prod.map id (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
          ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm v)))) = idSplit3Fun := by
    funext v; refine Prod.ext rfl ?_; ext i; fin_cases i
    · change v (Fin.succAbove 0 0) = v 1; rfl
    · change v (Fin.succAbove 0 1) = v 2; rfl
  convert hcomp using 1; exact hfun.symm

private def idBandSet (sgn : Bool) (b : ℝ) (B : Set (Spin 2)) : Set (Spin 3) :=
  {s : Spin 3 | (if sgn then 0 < (s : Vec 3) 0 ∧ (s : Vec 3) 0 < b
                 else -b < (s : Vec 3) 0 ∧ (s : Vec 3) 0 < 0) ∧
                idNormSpin2 (idProj2Vec s) ∈ B}

private lemma measurableSet_idBandSet (sgn : Bool) (b : ℝ) {B : Set (Spin 2)} (hB : MeasurableSet B) :
    MeasurableSet (idBandSet sgn b B) := by
  have hs0 : Measurable (fun s : Spin 3 => (s : Vec 3) 0) := by
    have h : (fun s : Spin 3 => (s : Vec 3) 0) = fun s => spinDot (idBasisSpin (0 : Fin 3)) s := by
      ext s; exact (spinDot_idBasisSpin 0 s).symm
    rw [h]; exact (continuous_spinDot.comp (continuous_const.prodMk continuous_id)).measurable
  have h2 : MeasurableSet {s : Spin 3 | idNormSpin2 (idProj2Vec s) ∈ B} :=
    (measurable_idNormSpin2.comp continuous_idProj2Vec.measurable) hB
  cases sgn <;>
    exact ((measurableSet_lt measurable_const hs0).inter (measurableSet_lt hs0 measurable_const)).inter h2

private lemma toSphere_three_idBandSet_true {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1)
    {B : Set (Spin 2)} (hB : MeasurableSet B) :
    (volume : Measure (Vec 3)).toSphere (idBandSet true b B) =
      ENNReal.ofReal b * (volume : Measure (Vec 2)).toSphere B := by
  let C : Set (ℝ × Vec 2) :=
    {p : ℝ × Vec 2 | 0 < p.1 ∧ p.1 < b ∧ p.2 ≠ 0 ∧
      p.1 * Real.sqrt (1 - b ^ 2) / b < ‖p.2‖ ∧
      ‖p.2‖ < Real.sqrt (1 - p.1 ^ 2) ∧ idNormSpin2 p.2 ∈ B}
  have hC_m : MeasurableSet C :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_const).inter
        ((measurableSet_eq_fun measurable_snd measurable_const).compl.inter
          ((measurableSet_lt ((measurable_fst.mul measurable_const).div measurable_const)
            (continuous_norm.measurable.comp measurable_snd)).inter
            ((measurableSet_lt (continuous_norm.measurable.comp measurable_snd)
              (Real.continuous_sqrt.measurable.comp
                (measurable_const.sub ((continuous_pow 2).measurable.comp measurable_fst)))).inter
              ((measurable_idNormSpin2.comp measurable_snd) hB)))))
  have hpre : idSplit3Fun ⁻¹' C = Set.Ioo (0 : ℝ) 1 • (Subtype.val '' idBandSet true b B) := by
    ext v
    simp only [C, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_smul, Set.mem_Ioo, Set.mem_image, idSplit3Fun]
    set z : ℝ := v 0
    set y : Vec 2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i => if i = 0 then v 1 else v 2)
    have hv_norm_sq : ‖v‖ ^ 2 = z ^ 2 + ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      change v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = z ^ 2 + (y 0 ^ 2 + y 1 ^ 2)
      have hy0 : y 0 = v 1 := rfl; have hy1 : y 1 = v 2 := rfl; rw [hy0, hy1]; ring
    constructor
    · rintro ⟨hz0, hzb, hy0, hlo, hhi, hBmem⟩
      have hz1 : 0 ≤ 1 - z ^ 2 := by nlinarith
      have hysq : ‖y‖ ^ 2 < 1 - z ^ 2 := by
        have h1 : ‖y‖ ^ 2 < (Real.sqrt (1 - z ^ 2)) ^ 2 :=
          pow_lt_pow_left₀ hhi (norm_nonneg y) (by decide : 2 ≠ 0)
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
      have hproj : idProj2Vec s = ‖v‖⁻¹ • y := by ext i; fin_cases i <;> rfl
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
        rw [hproj, idNormSpin2_smul_pos hy0 (inv_pos.mpr hv_pos)]; exact hBmem
      · change ‖v‖ • (‖v‖⁻¹ • v) = v; rw [smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
    · rintro ⟨ρ, ⟨hρ0, hρ1⟩, _, ⟨s, ⟨⟨hs0_pos, hs0_lt⟩, hsB⟩, rfl⟩, hv_eq⟩
      have hv0 : z = ρ * (s : Vec 3) 0 := by
        have := congrArg (fun w : Vec 3 => w 0) hv_eq; simpa [z] using this.symm
      have hvy : y = ρ • idProj2Vec s := by
        ext i; fin_cases i
        · have := congrArg (fun w : Vec 3 => w 1) hv_eq; simpa [y, idProj2Vec] using this.symm
        · have := congrArg (fun w : Vec 3 => w 2) hv_eq; simpa [y, idProj2Vec] using this.symm
      have hproj_sq : ‖idProj2Vec s‖ ^ 2 = 1 - ((s : Vec 3) 0) ^ 2 := by
        have h3 := idSpin3_norm_sq s
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]
        change ((s : Vec 3) 1) ^ 2 + ((s : Vec 3) 2) ^ 2 = 1 - ((s : Vec 3) 0) ^ 2; linarith
      have hproj_pos : 0 < ‖idProj2Vec s‖ := by
        have : 0 < 1 - ((s : Vec 3) 0) ^ 2 := by nlinarith
        nlinarith [norm_nonneg (idProj2Vec s)]
      have hproj_ne : idProj2Vec s ≠ 0 := norm_pos_iff.mp hproj_pos
      have hy_ne : y ≠ 0 := by rw [hvy]; exact smul_ne_zero hρ0.ne' hproj_ne
      have hynorm : ‖y‖ = ρ * ‖idProj2Vec s‖ := by
        rw [hvy, norm_smul, Real.norm_eq_abs, abs_of_pos hρ0]
      refine ⟨by rw [hv0]; positivity, by rw [hv0]; nlinarith, hy_ne, ?_, ?_, ?_⟩
      · rw [hv0, hynorm, div_lt_iff₀ hb0]
        have h1b : 0 ≤ 1 - b ^ 2 := by nlinarith
        have hsq : (ρ * (s : Vec 3) 0 * Real.sqrt (1 - b ^ 2)) ^ 2 <
            (ρ * ‖idProj2Vec s‖ * b) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt h1b, hproj_sq]
          nlinarith [sq_pos_of_pos hρ0, show ((s : Vec 3) 0) ^ 2 < b ^ 2 by nlinarith]
        nlinarith [show 0 < ρ * ‖idProj2Vec s‖ * b by positivity,
          show 0 ≤ ρ * (s : Vec 3) 0 * Real.sqrt (1 - b ^ 2) by positivity]
      · apply Real.lt_sqrt_of_sq_lt
        rw [hynorm, hv0, mul_pow, mul_pow, hproj_sq]
        nlinarith [show ρ ^ 2 < 1 by nlinarith]
      · rw [hvy, idNormSpin2_smul_pos hproj_ne hρ0]; exact hsB
  have hvol_cone : (volume : Measure (Vec 3)) (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' idBandSet true b B)) =
      ENNReal.ofReal (b / 3) * (volume : Measure (Vec 2)).toSphere B := by
    rw [← hpre, measurePreserving_idSplit3Fun.measure_preimage hC_m.nullMeasurableSet,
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
              ‖y‖ < Real.sqrt (1 - z ^ 2) ∧ idNormSpin2 y ∈ B} := by
          ext y; simp [C, hz.1, hz.2]
        rw [hset, volume_annulus_vec2_id hB hr1_nn hr12]
        congr 2; rw [Real.sq_sqrt h1z, div_pow, mul_pow, Real.sq_sqrt h1b]
        field_simp [hb0.ne']; ring
      · simp only [Set.indicator, hz, ↓reduceIte]
        have hempty : Prod.mk z ⁻¹' C = ∅ := by
          ext y; simp only [C, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨h1, h2, _⟩; exact hz ⟨h1, h2⟩
        rw [hempty, measure_empty]
    simp_rw [hslice]
    have hf_m : Measurable (fun z : ℝ => ENNReal.ofReal ((1 - z ^ 2 / b ^ 2) / 2)) :=
      ENNReal.continuous_ofReal.measurable.comp
        ((measurable_const.sub ((continuous_pow 2).measurable.div measurable_const)).div measurable_const)
    rw [lintegral_indicator measurableSet_Ioo, lintegral_mul_const _ hf_m]
    congr 1; rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hint1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 b := intervalIntegrable_const
    have hint2 : IntervalIntegrable (fun z : ℝ => z ^ 2 / b ^ 2) volume 0 b :=
      ((continuous_pow 2).intervalIntegrable 0 b).div_const (b ^ 2)
    have hint : IntervalIntegrable (fun z : ℝ => (1 - z ^ 2 / b ^ 2) / 2) volume 0 b :=
      (hint1.sub hint2).div_const 2
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 b)] fun z : ℝ => (1 - z ^ 2 / b ^ 2) / 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      have hdiv : z ^ 2 / b ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hb0)).mpr (by nlinarith [hz.1, hz.2])
      change 0 ≤ (1 - z ^ 2 / b ^ 2) / 2; linarith
    rw [← ofReal_integral_eq_lintegral_ofReal hint.1 hnn, ← intervalIntegral.integral_of_le hb0.le,
      intervalIntegral.integral_div, intervalIntegral.integral_sub hint1 hint2,
      intervalIntegral.integral_const, intervalIntegral.integral_div, integral_pow]
    simp only [smul_eq_mul, sub_zero, zero_pow (by decide : 2 + 1 ≠ 0), Nat.cast_ofNat]
    congr 1; field_simp [hb0.ne']; ring
  have hdim3 : Module.finrank ℝ (Vec 3) = 3 := finrank_euclideanSpace_fin
  rw [(volume : Measure (Vec 3)).toSphere_apply' (measurableSet_idBandSet true b hB),
    hdim3, hvol_cone, ← mul_assoc]
  congr 1
  have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
  rw [Nat.cast_ofNat, h3, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring

theorem idUniformSpin_three_eq_map_spin2 :
    uniformSpin 3 =
      ((uniformIcc01.prod idUniformBool).prod (uniformSpin 2)).map
        (fun p => idSphereSpinFromSpin2 p.1.1 p.1.2 p.2) := by
  let U₀ : Set (Spin 3) := {s : Spin 3 | (s : Vec 3) 0 ≠ 0 ∧ |(s : Vec 3) 0| < 1}
  have hs0_m : Measurable (fun s : Spin 3 => (s : Vec 3) 0) := by
    have h : (fun s : Spin 3 => (s : Vec 3) 0) = fun s => spinDot (idBasisSpin (0 : Fin 3)) s := by
      ext s; exact (spinDot_idBasisSpin 0 s).symm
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
    have hsub : Set.Ioo (0 : ℝ) 1 • (Subtype.val '' U₀ᶜ) ⊆ idSplit3Fun ⁻¹' Z := by
      rintro v ⟨ρ, ⟨_, _⟩, _, ⟨s, hs, rfl⟩, rfl⟩
      simp only [U₀, Set.mem_compl_iff, Set.mem_setOf_eq, not_and_or, not_ne_iff, not_lt] at hs
      simp only [Z, idSplit3Fun, Set.mem_preimage, Set.mem_union, Set.mem_prod,
        Set.mem_singleton_iff, Set.mem_univ, and_true, true_and]
      rcases hs with h0 | h1
      · left; change ρ * (s : Vec 3) 0 = 0; rw [h0, mul_zero]
      · right
        have h3 := idSpin3_norm_sq s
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
    have hvol0 : (volume : Measure (Vec 3)) (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' U₀ᶜ)) = 0 :=
      measure_mono_null hsub (by rw [measurePreserving_idSplit3Fun.measure_preimage hZ_m.nullMeasurableSet, hZ0])
    rw [hvol0, mul_zero]
  have huniform3_U₀c : uniformSpin 3 U₀ᶜ = 0 := by simp [uniformSpin, htoSphere3_U₀c]
  have hband_flip : ∀ (b : ℝ) {B : Set (Spin 2)} (hB : MeasurableSet B),
      uniformSpin 3 (idBandSet false b B) = uniformSpin 3 (idBandSet true b B) := by
    intro b B hB
    let flip0 := idFlipCoordIso (0 : Fin 3)
    have hpre : rotateSpin flip0 ⁻¹' idBandSet true b B = idBandSet false b B := by
      ext s
      have h0 : (rotateSpin flip0 s : Vec 3) 0 = -(s : Vec 3) 0 := rfl
      have hp : idProj2Vec (rotateSpin flip0 s) = idProj2Vec s := by ext i; fin_cases i <;> rfl
      simp only [Set.mem_preimage, idBandSet, Set.mem_setOf_eq, ↓reduceIte, Bool.false_eq_true, h0, hp]
      constructor <;> rintro ⟨⟨ha, hb⟩, hc⟩ <;> exact ⟨⟨by linarith, by linarith⟩, hc⟩
    rw [← hpre, ← Measure.map_apply (measurable_rotateSpin flip0) (measurableSet_idBandSet true b hB),
      uniformSpin_map_rotateSpin flip0]
  have htoSphere_univ : (volume : Measure (Vec 3)).toSphere Set.univ =
      2 * (volume : Measure (Vec 2)).toSphere Set.univ := by
    have hunion : U₀ = idBandSet true 1 Set.univ ∪ idBandSet false 1 Set.univ := by
      ext s
      simp only [U₀, idBandSet, Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, and_true,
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
    have hdisj : Disjoint (idBandSet true 1 Set.univ) (idBandSet false 1 Set.univ) :=
      Set.disjoint_left.mpr fun _ h1 h2 => by
        simp only [idBandSet, Set.mem_setOf_eq, ↓reduceIte, Bool.false_eq_true] at h1 h2
        linarith [h1.1.1, h2.1.2]
    have htrue : (volume : Measure (Vec 3)).toSphere (idBandSet true 1 Set.univ) =
        (volume : Measure (Vec 2)).toSphere Set.univ := by
      simpa using toSphere_three_idBandSet_true zero_lt_one le_rfl MeasurableSet.univ
    have hfalse : (volume : Measure (Vec 3)).toSphere (idBandSet false 1 Set.univ) =
        (volume : Measure (Vec 2)).toSphere Set.univ := by
      have hu := hband_flip 1 MeasurableSet.univ
      have hne3 : (volume : Measure (Vec 3)).toSphere Set.univ ≠ 0 := fun h0 => by
        have := (uniformSpin_isProbabilityMeasure 3).measure_univ
        simp [uniformSpin, h0] at this
      have hnt3 : (volume : Measure (Vec 3)).toSphere Set.univ ≠ ∞ := measure_ne_top _ _
      simp only [uniformSpin, Measure.smul_apply, smul_eq_mul] at hu
      have hmul := congrArg ((volume : Measure (Vec 3)).toSphere Set.univ * ·) hu
      simp only [← mul_assoc, ENNReal.mul_inv_cancel hne3 hnt3, one_mul] at hmul
      exact hmul.trans htrue
    have hU : (volume : Measure (Vec 3)).toSphere U₀ =
        2 * (volume : Measure (Vec 2)).toSphere Set.univ := by
      rw [hunion, measure_union hdisj (measurableSet_idBandSet false 1 MeasurableSet.univ),
        htrue, hfalse, two_mul]
    have htot := measure_add_measure_compl hU₀_m (μ := (volume : Measure (Vec 3)).toSphere)
    rw [hU, htoSphere3_U₀c, add_zero] at htot
    exact htot.symm
  have huniform_band : ∀ (sgn : Bool) {b : ℝ}, 0 < b → b ≤ 1 → ∀ {B : Set (Spin 2)},
      MeasurableSet B →
      uniformSpin 3 (idBandSet sgn b B) =
        (2⁻¹ : ℝ≥0∞) * ENNReal.ofReal b * uniformSpin 2 B := by
    intro sgn b hb0 hb1 B hB
    cases sgn
    · rw [hband_flip b hB, uniformSpin, Measure.smul_apply, smul_eq_mul, htoSphere_univ,
        toSphere_three_idBandSet_true hb0 hb1 hB,
        ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      simp only [uniformSpin, Measure.smul_apply, smul_eq_mul]; ac_rfl
    · rw [uniformSpin, Measure.smul_apply, smul_eq_mul, htoSphere_univ,
        toSphere_three_idBandSet_true hb0 hb1 hB,
        ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      simp only [uniformSpin, Measure.smul_apply, smul_eq_mul]; ac_rfl
  let unfoldSpin3 : Spin 3 → (ℝ × Bool) × Spin 2 :=
    fun s => ((|(s : Vec 3) 0|, decide (0 ≤ (s : Vec 3) 0)), idNormSpin2 (idProj2Vec s))
  have hunfold_m : Measurable unfoldSpin3 := by
    have hb_m : Measurable (fun s : Spin 3 => decide (0 ≤ (s : Vec 3) 0)) := by
      have hfun : (fun s : Spin 3 => decide (0 ≤ (s : Vec 3) 0)) =
          {s : Spin 3 | 0 ≤ (s : Vec 3) 0}.piecewise (fun _ => true) (fun _ => false) := by
        funext s; by_cases hs : 0 ≤ (s : Vec 3) 0 <;> simp [Set.piecewise, hs]
      rw [hfun]
      exact Measurable.ite (measurableSet_le measurable_const hs0_m) measurable_const measurable_const
    exact ((continuous_abs.measurable.comp hs0_m).prodMk hb_m).prodMk
      (measurable_idNormSpin2.comp continuous_idProj2Vec.measurable)
  have hleft_inv : ∀ s ∈ U₀,
      idSphereSpinFromSpin2 (unfoldSpin3 s).1.1 (unfoldSpin3 s).1.2 (unfoldSpin3 s).2 = s := by
    intro s ⟨_, habs⟩
    have h3 := idSpin3_norm_sq s
    have hq_pos : 0 < 1 - ((s : Vec 3) 0) ^ 2 := by
      nlinarith [sq_abs ((s : Vec 3) 0), abs_nonneg ((s : Vec 3) 0)]
    have hproj_norm : ‖idProj2Vec s‖ = Real.sqrt (1 - ((s : Vec 3) 0) ^ 2) := by
      have hsq : ‖idProj2Vec s‖ ^ 2 = 1 - ((s : Vec 3) 0) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]
        change ((s : Vec 3) 1) ^ 2 + ((s : Vec 3) 2) ^ 2 = 1 - ((s : Vec 3) 0) ^ 2; linarith
      rw [← Real.sqrt_sq (norm_nonneg (idProj2Vec s)), hsq]
    have hproj_ne : idProj2Vec s ≠ 0 := fun h0 => by
      rw [h0, norm_zero] at hproj_norm; linarith [Real.sqrt_pos.mpr hq_pos]
    have hcl : clamp01 |(s : Vec 3) 0| = |(s : Vec 3) 0| :=
      clamp01_eq_of_mem (abs_nonneg _) habs.le
    apply Subtype.ext; ext i; fin_cases i
    · change isingSpin (decide (0 ≤ (s : Vec 3) 0)) * clamp01 |(s : Vec 3) 0| = (s : Vec 3) 0
      rw [hcl]
      by_cases hs : 0 ≤ (s : Vec 3) 0
      · simp [isingSpin, hs, abs_of_nonneg hs]
      · simp [isingSpin, hs, abs_of_neg (not_le.mp hs)]
    · change sqrtComp (clamp01 |(s : Vec 3) 0|) * (idNormSpin2 (idProj2Vec s) : Vec 2) 0 = (s : Vec 3) 1
      unfold sqrtComp; rw [hcl, sq_abs]
      simp only [idNormSpin2, hproj_ne, ↓reduceDIte, hproj_norm]
      change Real.sqrt (1 - ((s : Vec 3) 0) ^ 2) *
        ((Real.sqrt (1 - ((s : Vec 3) 0) ^ 2))⁻¹ * (s : Vec 3) 1) = (s : Vec 3) 1
      rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hq_pos).ne', one_mul]
    · change sqrtComp (clamp01 |(s : Vec 3) 0|) * (idNormSpin2 (idProj2Vec s) : Vec 2) 1 = (s : Vec 3) 2
      unfold sqrtComp; rw [hcl, sq_abs]
      simp only [idNormSpin2, hproj_ne, ↓reduceDIte, hproj_norm]
      change Real.sqrt (1 - ((s : Vec 3) 0) ^ 2) *
        ((Real.sqrt (1 - ((s : Vec 3) 0) ^ 2))⁻¹ * (s : Vec 3) 2) = (s : Vec 3) 2
      rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hq_pos).ne', one_mul]
  let M₁ : Measure ((ℝ × Bool) × Spin 2) := (uniformSpin 3).map unfoldSpin3
  let M₂ : Measure ((ℝ × Bool) × Spin 2) := (uniformIcc01.prod idUniformBool).prod (uniformSpin 2)
  haveI : IsProbabilityMeasure M₁ := idIsProb_map hunfold_m
  have hM_eq : M₁ = M₂ := by
    symm; apply Measure.prod_eq; intro E B hE hB
    have hE_split : E = ({r : ℝ | (r, true) ∈ E} ×ˢ ({true} : Set Bool)) ∪
        ({r : ℝ | (r, false) ∈ E} ×ˢ ({false} : Set Bool)) := by
      ext ⟨r, b⟩; cases b <;> simp
    have hE_disj : Disjoint ({r : ℝ | (r, true) ∈ E} ×ˢ ({true} : Set Bool))
        ({r : ℝ | (r, false) ∈ E} ×ˢ ({false} : Set Bool)) := by
      refine Set.disjoint_left.mpr fun ⟨_, b⟩ h1 h2 => ?_
      simp only [Set.mem_prod, Set.mem_singleton_iff] at h1 h2
      rw [h1.2] at h2; cases h2.2
    have hEt_m : MeasurableSet {r : ℝ | (r, true) ∈ E} := (measurable_id.prodMk measurable_const) hE
    have hEf_m : MeasurableSet {r : ℝ | (r, false) ∈ E} := (measurable_id.prodMk measurable_const) hE
    have hslice_eq : ∀ (sgn : Bool) (I : Set ℝ), MeasurableSet I →
        M₁ ((I ×ˢ {sgn}) ×ˢ B) = (2⁻¹ : ℝ≥0∞) * uniformSpin 2 B * uniformIcc01 I := by
      intro sgn
      set c : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) * uniformSpin 2 B
      have hc_nt : c ≠ ∞ := ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)
      have hm_r : Measurable (fun p : (ℝ × Bool) × Spin 2 => p.1.1) := measurable_fst.comp measurable_fst
      let μ₁ : Measure ℝ := (M₁.restrict ((Set.univ ×ˢ ({sgn} : Set Bool)) ×ˢ B)).map (fun p => p.1.1)
      let μ₂ : Measure ℝ := c • uniformIcc01
      haveI : IsFiniteMeasure μ₁ :=
        ⟨by rw [Measure.map_apply hm_r MeasurableSet.univ, Set.preimage_univ]; exact measure_lt_top _ _⟩
      haveI : IsFiniteMeasure μ₂ :=
        ⟨by rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]; exact lt_top_iff_ne_top.mpr hc_nt⟩
      have hμ₁_apply : ∀ J : Set ℝ, MeasurableSet J → μ₁ J = M₁ ((J ×ˢ {sgn}) ×ˢ B) := by
        intro J hJ
        rw [Measure.map_apply hm_r hJ, Measure.restrict_apply (hm_r hJ)]
        congr 1; ext ⟨⟨r, b⟩, w⟩; simp [and_assoc]
      have hμ₁_Ioo : ∀ {b : ℝ}, 0 < b → b ≤ 1 → μ₁ (Set.Ioo 0 b) = c * ENNReal.ofReal b := by
        intro b hb0 hb1
        rw [hμ₁_apply _ measurableSet_Ioo, Measure.map_apply hunfold_m
          ((measurableSet_Ioo.prod (measurableSet_singleton sgn)).prod hB)]
        have hpre_eq : unfoldSpin3 ⁻¹' ((Set.Ioo 0 b ×ˢ {sgn}) ×ˢ B) = idBandSet sgn b B := by
          ext s; cases sgn
          · simp only [unfoldSpin3, idBandSet, Set.mem_preimage, Set.mem_prod, Set.mem_Ioo,
              Set.mem_singleton_iff, Set.mem_setOf_eq, Bool.false_eq_true, ↓reduceIte,
              decide_eq_false_iff_not, not_le]
            constructor
            · rintro ⟨⟨⟨h1, h2⟩, hneg⟩, hw⟩; rw [abs_of_neg hneg] at h1 h2; exact ⟨⟨by linarith, hneg⟩, hw⟩
            · rintro ⟨⟨h1, h2⟩, hw⟩; rw [abs_of_neg h2]; exact ⟨⟨⟨by linarith, by linarith⟩, h2⟩, hw⟩
          · simp only [unfoldSpin3, idBandSet, Set.mem_preimage, Set.mem_prod, Set.mem_Ioo,
              Set.mem_singleton_iff, Set.mem_setOf_eq, ↓reduceIte, decide_eq_true_eq]
            constructor
            · rintro ⟨⟨⟨h1, h2⟩, hnn⟩, hw⟩; rw [abs_of_nonneg hnn] at h1 h2; exact ⟨⟨h1, h2⟩, hw⟩
            · rintro ⟨⟨h1, h2⟩, hw⟩; rw [abs_of_nonneg h1.le]; exact ⟨⟨⟨h1, h2⟩, h1.le⟩, hw⟩
        rw [hpre_eq, huniform_band sgn hb0 hb1 hB]; simp only [c]; ac_rfl
      have hμ₁_null : μ₁ (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
        rw [hμ₁_apply _ measurableSet_Ioo.compl, Measure.map_apply hunfold_m
          ((measurableSet_Ioo.compl.prod (measurableSet_singleton sgn)).prod hB)]
        refine measure_mono_null ?_ huniform3_U₀c
        intro s hs hU0
        rcases hU0 with ⟨hne, habs⟩
        simp only [unfoldSpin3, Set.mem_preimage, Set.mem_prod, Set.mem_compl_iff, Set.mem_Ioo] at hs
        exact hs.1.1 ⟨abs_pos.mpr hne, habs⟩
      have hμ₂_null : μ₂ (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
        simp only [μ₂, Measure.smul_apply, smul_eq_mul]
        have h0 : uniformIcc01 (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := ae_iff.mp idUniformIcc01_ae_Ioo
        rw [h0, mul_zero]
      have hμ₂_Ioo : ∀ {b : ℝ}, 0 < b → b ≤ 1 → μ₂ (Set.Ioo 0 b) = c * ENNReal.ofReal b := by
        intro b _ hb1
        simp only [μ₂, Measure.smul_apply, smul_eq_mul, uniformIcc01, Measure.restrict_apply measurableSet_Ioo]
        have hinter : Set.Ioo (0 : ℝ) b ∩ Set.Icc 0 1 = Set.Ioo 0 b :=
          Set.inter_eq_left.mpr fun _ ⟨h1, h2⟩ => ⟨h1.le, le_trans h2.le hb1⟩
        rw [hinter, Real.volume_Ioo, sub_zero]
      have hμ_eq : μ₁ = μ₂ := by
        apply Measure.ext_of_Iic; intro a
        have hsplit : ∀ (μ : Measure ℝ), μ (Set.Ioo (0 : ℝ) 1)ᶜ = 0 →
            μ (Set.Iic a) = μ (Set.Iic a ∩ Set.Ioo 0 1) := by
          intro μ hnull
          conv_lhs => rw [(Set.inter_union_diff (Set.Iic a) (Set.Ioo 0 1)).symm]
          have hdisj_is : Disjoint (Set.Iic a ∩ Set.Ioo 0 1) (Set.Iic a \ Set.Ioo 0 1) :=
            Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
          have h2 : μ (Set.Iic a \ Set.Ioo 0 1) = 0 := measure_mono_null (fun _ hx => hx.2) hnull
          rw [measure_union hdisj_is (measurableSet_Iic.diff measurableSet_Ioo), h2, add_zero]
        rw [hsplit μ₁ hμ₁_null, hsplit μ₂ hμ₂_null]
        by_cases ha0 : a ≤ 0
        · have hempty : Set.Iic a ∩ Set.Ioo (0 : ℝ) 1 = ∅ := by
            ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_empty_iff_false,
              iff_false, not_and]; intro h1 h2 _; linarith
          rw [hempty, measure_empty, measure_empty]
        · have ha0' : 0 < a := not_le.mp ha0
          by_cases ha1 : 1 ≤ a
          · have heq : Set.Iic a ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 1 :=
              Set.inter_eq_right.mpr fun _ ⟨_, h2⟩ => le_trans h2.le ha1
            rw [heq, hμ₁_Ioo zero_lt_one le_rfl, hμ₂_Ioo zero_lt_one le_rfl]
          · have ha1' : a < 1 := not_le.mp ha1
            have heq : Set.Iic a ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioc 0 a := by
              ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ioc]
              exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, lt_of_le_of_lt h2 ha1'⟩⟩
            rw [heq]
            have hμ₂_Ioc : μ₂ (Set.Ioc 0 a) = c * ENNReal.ofReal a := by
              simp only [μ₂, Measure.smul_apply, smul_eq_mul, uniformIcc01,
                Measure.restrict_apply measurableSet_Ioc]
              have hinter : Set.Ioc (0 : ℝ) a ∩ Set.Icc 0 1 = Set.Ioc 0 a :=
                Set.inter_eq_left.mpr fun _ ⟨h1, h2⟩ => ⟨h1.le, le_trans h2 ha1'.le⟩
              rw [hinter, Real.volume_Ioc, sub_zero]
            rw [hμ₂_Ioc]
            have hlo : c * ENNReal.ofReal a ≤ μ₁ (Set.Ioc 0 a) := by
              rw [← hμ₁_Ioo ha0' ha1'.le]; exact measure_mono Set.Ioo_subset_Ioc_self
            have hhi_eps : ∀ ε : ℝ, 0 < ε → a + ε ≤ 1 →
                μ₁ (Set.Ioc 0 a) ≤ c * ENNReal.ofReal (a + ε) := fun ε _ hle => by
              rw [← hμ₁_Ioo (by linarith) hle]; exact measure_mono fun _ ⟨h1, h2⟩ => ⟨h1, by linarith⟩
            have hnt : μ₁ (Set.Ioc 0 a) ≠ ∞ := measure_ne_top μ₁ _
            have hhi : μ₁ (Set.Ioc 0 a) ≤ c * ENNReal.ofReal a := by
              rw [← ENNReal.ofReal_toReal hnt,
                ← ENNReal.ofReal_toReal (ENNReal.mul_ne_top hc_nt ENNReal.ofReal_ne_top)]
              apply ENNReal.ofReal_le_ofReal
              rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha0'.le]
              by_contra hlt
              have hlt' : c.toReal * a < (μ₁ (Set.Ioc 0 a)).toReal := not_le.mp hlt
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
      intro I hI; rw [← hμ₁_apply I hI, hμ_eq]; simp [μ₂, c]
    rw [hE_split, Set.union_prod,
      measure_union (Set.disjoint_prod.mpr (Or.inl hE_disj))
        ((hEf_m.prod (measurableSet_singleton false)).prod hB),
      measure_union hE_disj (hEf_m.prod (measurableSet_singleton false)),
      hslice_eq true _ hEt_m, hslice_eq false _ hEf_m,
      Measure.prod_prod, Measure.prod_prod, idUniformBool_singleton, idUniformBool_singleton]
    ring
  have hmap_left : M₁.map (fun p => idSphereSpinFromSpin2 p.1.1 p.1.2 p.2) = uniformSpin 3 := by
    rw [Measure.map_map continuous_idSphereSpinFromSpin2.measurable hunfold_m]
    have hae : (fun s : Spin 3 => idSphereSpinFromSpin2 (unfoldSpin3 s).1.1
        (unfoldSpin3 s).1.2 (unfoldSpin3 s).2) =ᵐ[uniformSpin 3] id := by
      filter_upwards [ae_iff.mpr huniform3_U₀c] with s hs; exact hleft_inv s hs
    exact (Measure.map_congr hae).trans Measure.map_id
  rw [← hmap_left, hM_eq]

private lemma idProd_map_right {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {g : β → γ} (hg : Measurable g) :
    μ.prod (ν.map g) = (μ.prod ν).map (fun p => (p.1, g p.2)) := by
  haveI : IsProbabilityMeasure (ν.map g) := idIsProb_map hg
  apply Measure.prod_eq; intro s t hs ht
  have hgm : Measurable (fun p : α × β => (p.1, g p.2)) :=
    measurable_fst.prodMk (hg.comp measurable_snd)
  rw [Measure.map_apply hgm (hs.prod ht)]
  have hpre : (fun p : α × β => (p.1, g p.2)) ⁻¹' (s ×ˢ t) = s ×ˢ (g ⁻¹' t) := by ext ⟨a, b⟩; simp
  rw [hpre, Measure.prod_prod, Measure.map_apply hg ht]

private lemma idProd_map_left {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f : α → γ} (hf : Measurable f) :
    (μ.map f).prod ν = (μ.prod ν).map (fun p => (f p.1, p.2)) := by
  haveI : IsProbabilityMeasure (μ.map f) := idIsProb_map hf
  apply Measure.prod_eq; intro s t hs ht
  have hfm : Measurable (fun p : α × β => (f p.1, p.2)) :=
    (hf.comp measurable_fst).prodMk measurable_snd
  rw [Measure.map_apply hfm (hs.prod ht)]
  have hpre : (fun p : α × β => (f p.1, p.2)) ⁻¹' (s ×ˢ t) = (f ⁻¹' s) ×ˢ t := by ext ⟨a, b⟩; simp
  rw [hpre, Measure.prod_prod, Measure.map_apply hf hs]

private lemma idProd_assoc_map {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) (ρ : Measure γ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] :
    (μ.prod ν).prod ρ = (μ.prod (ν.prod ρ)).map (fun p => ((p.1, p.2.1), p.2.2)) := by
  have hm : Measurable (fun p : α × β × γ => ((p.1, p.2.1), p.2.2)) :=
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd)
  haveI : IsProbabilityMeasure ((μ.prod (ν.prod ρ)).map (fun p => ((p.1, p.2.1), p.2.2))) :=
    idIsProb_map hm
  apply Measure.prod_eq; intro s t hs ht
  rw [Measure.map_apply hm (hs.prod ht)]
  have h1 : ∀ p : α × β × γ,
      ((fun p : α × β × γ => ((p.1, p.2.1), p.2.2)) ⁻¹' (s ×ˢ t)).indicator (fun _ => (1 : ℝ≥0∞)) p =
        s.indicator (fun _ => (1 : ℝ≥0∞)) (p.1, p.2.1) * t.indicator (fun _ => (1 : ℝ≥0∞)) p.2.2 := by
    intro ⟨a, b, c⟩; by_cases h1 : (a, b) ∈ s <;> by_cases h2 : c ∈ t <;> simp [Set.indicator, h1, h2]
  calc (μ.prod (ν.prod ρ)) ((fun p : α × β × γ => ((p.1, p.2.1), p.2.2)) ⁻¹' (s ×ˢ t))
      = ∫⁻ p, s.indicator (fun _ => (1 : ℝ≥0∞)) (p.1, p.2.1) *
          t.indicator (fun _ => (1 : ℝ≥0∞)) p.2.2 ∂(μ.prod (ν.prod ρ)) := by
        rw [← one_mul ((μ.prod (ν.prod ρ)) _), ← setLIntegral_const,
          ← lintegral_indicator (hm (hs.prod ht))]
        congr 1; funext p; exact h1 p
    _ = ∫⁻ a, ∫⁻ q : β × γ, s.indicator (fun _ => (1 : ℝ≥0∞)) (a, q.1) *
          t.indicator (fun _ => (1 : ℝ≥0∞)) q.2 ∂(ν.prod ρ) ∂μ :=
        lintegral_prod _
          ((((measurable_const.indicator hs).comp
            (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
            ((measurable_const.indicator ht).comp (measurable_snd.comp measurable_snd))).aemeasurable)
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
            s.indicator (fun _ => (1 : ℝ≥0∞)) (a, b) * ρ t := fun b => by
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

private lemma idProd_interchange {α₁ α₂ β₁ β₂ : Type*}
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
      (fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2)))) := idIsProb_map hm
  apply Measure.prod_eq; intro s t hs ht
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
              ∫⁻ b₂, t.indicator (fun _ => (1 : ℝ≥0∞)) (x.2, b₂) ∂ν₂ := fun _ =>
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
            (∫⁻ b₁, s.indicator (fun _ => (1 : ℝ≥0∞)) (a₁, b₁) ∂ν₁) * (μ₂.prod ν₂) t := fun _ => by
          rw [lintegral_const_mul _ hm2,
            ← lintegral_prod _ (measurable_const.indicator ht).aemeasurable,
            lintegral_indicator ht, setLIntegral_const, one_mul]
        simp_rw [hinner]
        rw [lintegral_mul_const _ hm1,
          ← lintegral_prod _ (measurable_const.indicator hs).aemeasurable,
          lintegral_indicator hs, setLIntegral_const, one_mul]

private lemma idLintegral_pi_fin_prod {α : Type*} [MeasurableSpace α]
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
    have hcomp : ∀ x : Fin (m + 1) → α, ∏ i : Fin (m + 1), f i (x i) = G (e x) := fun x => by
      rw [Fin.prod_univ_succ]
      change f 0 (x 0) * ∏ j : Fin m, f j.succ (x j.succ) =
        f 0 (x 0) * ∏ j : Fin m, f j.succ (x (Fin.succAbove 0 j))
      simp [Fin.succAbove_zero]
    calc ∫⁻ x : Fin (m + 1) → α, ∏ i : Fin (m + 1), f i (x i) ∂(Measure.pi fun _ : Fin (m + 1) => μ)
        = ∫⁻ x : Fin (m + 1) → α, G (e x) ∂(Measure.pi fun _ : Fin (m + 1) => μ) := by
          congr 1; funext x; exact hcomp x
      _ = ∫⁻ p : α × (Fin m → α), G p ∂((Measure.pi fun _ : Fin (m + 1) => μ).map e) :=
          (lintegral_map hG_meas e.measurable).symm
      _ = ∫⁻ p : α × (Fin m → α), G p ∂(μ.prod (Measure.pi fun _ : Fin m => μ)) := by rw [hmp.map_eq]
      _ = ∫⁻ a : α, ∫⁻ y : Fin m → α, f 0 a * ∏ j : Fin m, f j.succ (y j)
            ∂(Measure.pi fun _ : Fin m => μ) ∂μ := lintegral_prod G hG_meas.aemeasurable
      _ = ∫⁻ a : α, f 0 a * ∏ j : Fin m, ∫⁻ b : α, f j.succ b ∂μ ∂μ := by
          congr 1; funext a
          rw [lintegral_const_mul _ (Finset.measurable_prod _ fun j _ => (hf j.succ).comp (measurable_pi_apply j)),
            idLintegral_pi_fin_prod μ m (fun j => f j.succ) (fun j => hf j.succ)]
      _ = (∫⁻ a : α, f 0 a ∂μ) * ∏ j : Fin m, ∫⁻ b : α, f j.succ b ∂μ := lintegral_mul_const _ (hf 0)
      _ = ∏ i : Fin (m + 1), ∫⁻ a : α, f i a ∂μ :=
          (Fin.prod_univ_succ (fun i : Fin (m + 1) => ∫⁻ a : α, f i a ∂μ)).symm

private lemma idMap_pi_comp_equiv {V W α : Type*} [Fintype V] [Fintype W] [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (e : W ≃ V) :
    (Measure.pi fun _ : V => μ).map (fun x : V → α => fun w : W => x (e w)) =
      Measure.pi fun _ : W => μ := by
  symm; apply Measure.pi_eq; intro s hs
  have hmeas : Measurable (fun x : V → α => fun w : W => x (e w)) :=
    measurable_pi_iff.mpr fun w => measurable_pi_apply (e w)
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun x : V → α => fun w : W => x (e w)) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun v : V => s (e.symm v)) := by
    ext x; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    exact ⟨fun h v => by simpa using h (e.symm v), fun h w => by simpa using h (e w)⟩
  rw [hpre, Measure.pi_pi]; exact Equiv.prod_comp e.symm (fun w => μ (s w))

private lemma idLintegral_pi_prod {V α : Type*} [Fintype V] [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ]
    (f : V → α → ℝ≥0∞) (hf : ∀ v, Measurable (f v)) :
    ∫⁻ x : V → α, ∏ v : V, f v (x v) ∂(Measure.pi fun _ : V => μ) =
      ∏ v : V, ∫⁻ a : α, f v a ∂μ := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hmeas_e : Measurable (fun y : Fin (Fintype.card V) → α => fun v : V => y (e v)) :=
    measurable_pi_iff.mpr fun v => measurable_pi_apply (e v)
  have hprod_meas : Measurable (fun x : V → α => ∏ v : V, f v (x v)) :=
    Finset.measurable_prod _ fun v _ => (hf v).comp (measurable_pi_apply v)
  rw [← idMap_pi_comp_equiv μ e, lintegral_map hprod_meas hmeas_e]
  have hrew : ∀ y : Fin (Fintype.card V) → α,
      ∏ v : V, f v (y (e v)) = ∏ i : Fin (Fintype.card V), f (e.symm i) (y i) := fun y =>
    (Equiv.prod_comp e.symm (fun v => f v (y (e v)))).symm.trans
      (Finset.prod_congr rfl fun _ _ => by simp)
  simp_rw [hrew]
  rw [idLintegral_pi_fin_prod μ (Fintype.card V) (fun i => f (e.symm i)) (fun i => hf (e.symm i))]
  exact Equiv.prod_comp e.symm (fun v => ∫⁻ a, f v a ∂μ)

lemma idPi_map_unary {V α β : Type*} [Fintype V] [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure α) [IsProbabilityMeasure ν] {φ : α → β} (hφ : Measurable φ) :
    Measure.pi (fun _ : V => ν.map φ) = (Measure.pi fun _ : V => ν).map (fun x v => φ (x v)) := by
  haveI : IsProbabilityMeasure (ν.map φ) := idIsProb_map hφ
  apply Measure.pi_eq; intro s hs
  have hΦ : Measurable (fun x : V → α => fun v : V => φ (x v)) :=
    measurable_pi_iff.mpr fun v => hφ.comp (measurable_pi_apply v)
  rw [Measure.map_apply hΦ (MeasurableSet.univ_pi hs)]
  have hpre : (fun x : V → α => fun v : V => φ (x v)) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun v : V => φ ⁻¹' s v) := by ext x; simp
  rw [hpre, Measure.pi_pi]
  exact Finset.prod_congr rfl fun v _ => (Measure.map_apply hφ (hs v)).symm

lemma idPi_map_prod {V α β γ : Type*} [Fintype V]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν₁ : Measure β) (ν₂ : Measure γ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (φ : β × γ → α) (hφ : Measurable φ) (hμ : μ = (ν₁.prod ν₂).map φ) :
    Measure.pi (fun _ : V => μ) =
      ((Measure.pi fun _ : V => ν₁).prod (Measure.pi fun _ : V => ν₂)).map
        (fun p v => φ (p.1 v, p.2 v)) := by
  apply Measure.pi_eq; intro s hs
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
    · simp only [Set.indicator, hp, ↓reduceIte]; symm
      refine Finset.prod_eq_one fun v _ => ?_
      have hv : φ (p.1 v, p.2 v) ∈ s v := hp v trivial
      simp only [hv, ↓reduceIte]
    · simp only [Set.indicator, hp, ↓reduceIte]
      simp only [Φ, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hp
      rcases hp with ⟨v, hv⟩; symm
      refine Finset.prod_eq_zero (Finset.mem_univ v) ?_; simp only [hv, ↓reduceIte]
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
        exact idLintegral_pi_prod ν₂ _ fun v =>
          (measurable_const.indicator (hs v)).comp (hφ.comp (measurable_const.prodMk measurable_id))
    _ = ∏ v : V, ∫⁻ b : β, ∫⁻ c : γ, (s v).indicator (fun _ => (1 : ℝ≥0∞)) (φ (b, c)) ∂ν₂ ∂ν₁ :=
        idLintegral_pi_prod ν₁ _ fun v =>
          ((measurable_const.indicator (hs v)).comp hφ).lintegral_prod_right'
    _ = ∏ v : V, ∫⁻ q : β × γ, (s v).indicator (fun _ => (1 : ℝ≥0∞)) (φ q) ∂(ν₁.prod ν₂) :=
        Finset.prod_congr rfl fun v _ =>
          (lintegral_prod _ ((measurable_const.indicator (hs v)).comp hφ).aemeasurable).symm
    _ = ∏ v : V, μ (s v) := by
        refine Finset.prod_congr rfl fun v _ => ?_
        rw [hμ, Measure.map_apply hφ (hs v), ← one_mul ((ν₁.prod ν₂) (φ ⁻¹' s v)),
          ← setLIntegral_const, ← lintegral_indicator (hφ (hs v))]
        refine lintegral_congr fun q => ?_
        by_cases hq : φ q ∈ s v <;> simp [Set.indicator, hq]

/-- Finite-volume `refMeasure Λ 2` as pushforward of `angleProdMeasure Λ`. -/
theorem refMeasure_two_eq_map_angle {d : ℕ} (Λ : Finset (Site d)) :
    refMeasure Λ 2 = (angleProdMeasure Λ).map (fun θ (x : Λ) => idCircleSpin (θ x)) := by
  unfold refMeasure angleProdMeasure
  rw [idUniformSpin_two_eq_map_circleAngleLaw]
  exact idPi_map_unary circleAngleLaw continuous_idCircleSpin.measurable

set_option maxHeartbeats 400000 in
/-- Finite-volume `refMeasure Λ 2` in quadrant coordinates `(t : Λ → ℝ, b₁, b₂ : Λ → Bool)`. -/
theorem refMeasure_two_eq_map_quad_pi {d : ℕ} (Λ : Finset (Site d)) :
    refMeasure Λ 2 =
      ((Measure.pi fun _ : Λ => uniformIcc01).prod
        ((idUniformBoolPi Λ).prod (idUniformBoolPi Λ))).map
        (fun p (x : Λ) => idCircleSpinFromQuad (p.1 x) (p.2.1 x) (p.2.2 x)) := by
  have hm_assoc : Measurable (fun p : ℝ × (Bool × Bool) => ((p.1, p.2.1), p.2.2)) :=
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd)
  have h1 : uniformSpin 2 = (uniformIcc01.prod (idUniformBool.prod idUniformBool)).map
      (fun p => idCircleSpinFromQuad p.1 p.2.1 p.2.2) := by
    rw [idUniformSpin_two_eq_map_quad, idProd_assoc_map uniformIcc01 idUniformBool idUniformBool,
      Measure.map_map continuous_idCircleSpinFromQuad.measurable hm_assoc]
    exact congrArg (fun f => Measure.map f _) rfl
  have hΦ₁ : Measurable (fun p : ℝ × (Bool × Bool) => idCircleSpinFromQuad p.1 p.2.1 p.2.2) :=
    continuous_idCircleSpinFromQuad.measurable.comp hm_assoc
  have hstep1 : refMeasure Λ 2 =
      ((Measure.pi fun _ : Λ => uniformIcc01).prod
        (Measure.pi fun _ : Λ => idUniformBool.prod idUniformBool)).map
        (fun p x => idCircleSpinFromQuad (p.1 x) (p.2 x).1 (p.2 x).2) :=
    idPi_map_prod (uniformSpin 2) uniformIcc01 (idUniformBool.prod idUniformBool) _ hΦ₁ h1
  have hstep2 : Measure.pi (fun _ : Λ => idUniformBool.prod idUniformBool) =
      ((idUniformBoolPi Λ).prod (idUniformBoolPi Λ)).map (fun q x => (q.1 x, q.2 x)) :=
    idPi_map_prod (idUniformBool.prod idUniformBool) idUniformBool idUniformBool id measurable_id Measure.map_id.symm
  have hm_b : Measurable (fun q : (Λ → Bool) × (Λ → Bool) => fun x : Λ => (q.1 x, q.2 x)) :=
    measurable_pi_iff.mpr fun x =>
      ((measurable_pi_apply x).comp measurable_fst).prodMk ((measurable_pi_apply x).comp measurable_snd)
  have hm_outer : Measurable (fun p : (Λ → ℝ) × (Λ → Bool × Bool) =>
      fun x : Λ => idCircleSpinFromQuad (p.1 x) (p.2 x).1 (p.2 x).2) := by
    refine measurable_pi_iff.mpr fun x => ?_
    have harg : Measurable (fun p : (Λ → ℝ) × (Λ → Bool × Bool) => (p.1 x, p.2 x)) :=
      ((measurable_pi_apply x).comp measurable_fst).prodMk
        ((measurable_pi_apply x).comp measurable_snd)
    exact hΦ₁.comp harg
  have hm_rw : Measurable (fun p : (Λ → ℝ) × ((Λ → Bool) × (Λ → Bool)) =>
      (p.1, fun x : Λ => (p.2.1 x, p.2.2 x))) := measurable_fst.prodMk (hm_b.comp measurable_snd)
  rw [hstep1, hstep2,
    idProd_map_right (Measure.pi fun _ : Λ => uniformIcc01) ((idUniformBoolPi Λ).prod (idUniformBoolPi Λ)) hm_b,
    Measure.map_map hm_outer hm_rw]
  exact congrArg (fun f => Measure.map f _) (funext fun _ => funext fun _ => rfl)

set_option maxHeartbeats 400000 in
/-- Finite-volume `refMeasure Λ 3` in cylindrical coordinates `(r : Λ → ℝ, b : Λ → Bool, θ : Λ → ℝ)`. -/
theorem refMeasure_three_eq_map_cyl_pi {d : ℕ} (Λ : Finset (Site d)) :
    refMeasure Λ 3 =
      ((Measure.pi fun _ : Λ => uniformIcc01).prod
        ((idUniformBoolPi Λ).prod (angleProdMeasure Λ))).map
        (fun p (x : Λ) => idSphereSpinFromSpin2 (p.1 x) (p.2.1 x) (idCircleSpin (p.2.2 x))) := by
  have hm_g : Measurable (fun p : (ℝ × Bool) × ℝ => (p.1, idCircleSpin p.2)) :=
    measurable_fst.prodMk (continuous_idCircleSpin.measurable.comp measurable_snd)
  have hcyl_single : uniformSpin 3 =
      ((uniformIcc01.prod idUniformBool).prod circleAngleLaw).map
        (fun p => idSphereSpinFromSpin2 p.1.1 p.1.2 (idCircleSpin p.2)) := by
    rw [idUniformSpin_three_eq_map_spin2, idUniformSpin_two_eq_map_circleAngleLaw,
      idProd_map_right (uniformIcc01.prod idUniformBool) circleAngleLaw continuous_idCircleSpin.measurable,
      Measure.map_map continuous_idSphereSpinFromSpin2.measurable hm_g]
    exact congrArg (fun f => Measure.map f _) rfl
  have hm_cyl : Measurable (fun p : (ℝ × Bool) × ℝ =>
      idSphereSpinFromSpin2 p.1.1 p.1.2 (idCircleSpin p.2)) :=
    (continuous_idSphereSpinFromSpin2.comp
      (continuous_fst.prodMk (continuous_idCircleSpin.comp continuous_snd))).measurable
  have hm_assoc : Measurable (fun p : ℝ × (Bool × ℝ) => ((p.1, p.2.1), p.2.2)) :=
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd)
  have h1 : uniformSpin 3 = (uniformIcc01.prod (idUniformBool.prod circleAngleLaw)).map
      (fun p => idSphereSpinFromSpin2 p.1 p.2.1 (idCircleSpin p.2.2)) := by
    rw [hcyl_single, idProd_assoc_map uniformIcc01 idUniformBool circleAngleLaw,
      Measure.map_map hm_cyl hm_assoc]
    exact congrArg (fun f => Measure.map f _) rfl
  have hΦ₁ : Measurable (fun p : ℝ × (Bool × ℝ) => idSphereSpinFromSpin2 p.1 p.2.1 (idCircleSpin p.2.2)) := by
    have hc1 : Continuous (fun p : ℝ × (Bool × ℝ) => ((p.1, p.2.1), idCircleSpin p.2.2)) :=
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
        (continuous_idCircleSpin.comp (continuous_snd.comp continuous_snd))
    exact (continuous_idSphereSpinFromSpin2.comp hc1).measurable
  have hstep1 : refMeasure Λ 3 =
      ((Measure.pi fun _ : Λ => uniformIcc01).prod
        (Measure.pi fun _ : Λ => idUniformBool.prod circleAngleLaw)).map
        (fun p x => idSphereSpinFromSpin2 (p.1 x) (p.2 x).1 (idCircleSpin (p.2 x).2)) :=
    idPi_map_prod (uniformSpin 3) uniformIcc01 (idUniformBool.prod circleAngleLaw) _ hΦ₁ h1
  have hstep2 : Measure.pi (fun _ : Λ => idUniformBool.prod circleAngleLaw) =
      ((idUniformBoolPi Λ).prod (angleProdMeasure Λ)).map (fun q x => (q.1 x, q.2 x)) :=
    idPi_map_prod (idUniformBool.prod circleAngleLaw) idUniformBool circleAngleLaw id measurable_id Measure.map_id.symm
  have hm_b : Measurable (fun q : (Λ → Bool) × (Λ → ℝ) => fun x : Λ => (q.1 x, q.2 x)) :=
    measurable_pi_iff.mpr fun x =>
      ((measurable_pi_apply x).comp measurable_fst).prodMk ((measurable_pi_apply x).comp measurable_snd)
  have hm_outer : Measurable (fun p : (Λ → ℝ) × (Λ → Bool × ℝ) =>
      fun x : Λ => idSphereSpinFromSpin2 (p.1 x) (p.2 x).1 (idCircleSpin (p.2 x).2)) := by
    refine measurable_pi_iff.mpr fun x => ?_
    have harg : Measurable (fun p : (Λ → ℝ) × (Λ → Bool × ℝ) => (p.1 x, p.2 x)) :=
      ((measurable_pi_apply x).comp measurable_fst).prodMk
        ((measurable_pi_apply x).comp measurable_snd)
    change Measurable ((fun q : ℝ × (Bool × ℝ) => idSphereSpinFromSpin2 q.1 q.2.1 (idCircleSpin q.2.2)) ∘
      (fun p : (Λ → ℝ) × (Λ → Bool × ℝ) => (p.1 x, p.2 x)))
    exact hΦ₁.comp harg
  have hm_rw : Measurable (fun p : (Λ → ℝ) × ((Λ → Bool) × (Λ → ℝ)) =>
      (p.1, fun x : Λ => (p.2.1 x, p.2.2 x))) := measurable_fst.prodMk (hm_b.comp measurable_snd)
  rw [hstep1, hstep2,
    idProd_map_right (Measure.pi fun _ : Λ => uniformIcc01) ((idUniformBoolPi Λ).prod (angleProdMeasure Λ)) hm_b,
    Measure.map_map hm_outer hm_rw]
  exact congrArg (fun f => Measure.map f _) (funext fun _ => funext fun _ => rfl)

set_option maxHeartbeats 400000 in
/-- Finite-volume `refMeasure Λ 3` in full quadrant coordinates `((r, t), (b, c₁, c₂))`. -/
theorem refMeasure_three_eq_map_quad_pi {d : ℕ} (Λ : Finset (Site d)) :
    refMeasure Λ 3 =
      (((Measure.pi fun _ : Λ => uniformIcc01).prod (Measure.pi fun _ : Λ => uniformIcc01)).prod
        ((idUniformBoolPi Λ).prod ((idUniformBoolPi Λ).prod (idUniformBoolPi Λ)))).map
        (fun p (x : Λ) => idSphereSpinFromSpin2 (p.1.1 x) (p.2.1 x)
          (idCircleSpinFromQuad (p.1.2 x) (p.2.2.1 x) (p.2.2.2 x))) := by
  have hm_g : Measurable (fun p : (ℝ × Bool) × ((ℝ × Bool) × Bool) =>
      (p.1, idCircleSpinFromQuad p.2.1.1 p.2.1.2 p.2.2)) :=
    measurable_fst.prodMk (continuous_idCircleSpinFromQuad.measurable.comp measurable_snd)
  have hquad_single : uniformSpin 3 =
      ((uniformIcc01.prod idUniformBool).prod ((uniformIcc01.prod idUniformBool).prod idUniformBool)).map
        (fun p => idSphereSpinFromSpin2 p.1.1 p.1.2 (idCircleSpinFromQuad p.2.1.1 p.2.1.2 p.2.2)) := by
    rw [idUniformSpin_three_eq_map_spin2, idUniformSpin_two_eq_map_quad,
      idProd_map_right (uniformIcc01.prod idUniformBool)
        ((uniformIcc01.prod idUniformBool).prod idUniformBool)
        continuous_idCircleSpinFromQuad.measurable,
      Measure.map_map continuous_idSphereSpinFromSpin2.measurable hm_g]
    exact congrArg (fun f => Measure.map f _) rfl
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
  have hm_inner : Measurable (fun p : (ℝ × ℝ) × (Bool × (Bool × Bool)) =>
      ((p.1.1, p.2.1), ((p.1.2, p.2.2.1), p.2.2.2))) := hm_r.comp hm_int
  have hreord : uniformSpin 3 =
      ((uniformIcc01.prod uniformIcc01).prod (idUniformBool.prod (idUniformBool.prod idUniformBool))).map
        (fun p => idSphereSpinFromSpin2 p.1.1 p.2.1 (idCircleSpinFromQuad p.1.2 p.2.2.1 p.2.2.2)) := by
    have h1 : (uniformIcc01.prod idUniformBool).prod ((uniformIcc01.prod idUniformBool).prod idUniformBool) =
        ((uniformIcc01.prod uniformIcc01).prod (idUniformBool.prod (idUniformBool.prod idUniformBool))).map
          (fun p => ((p.1.1, p.2.1), ((p.1.2, p.2.2.1), p.2.2.2))) := by
      rw [idProd_assoc_map uniformIcc01 idUniformBool idUniformBool,
        idProd_map_right (uniformIcc01.prod idUniformBool)
          (uniformIcc01.prod (idUniformBool.prod idUniformBool)) hm_assoc,
        idProd_interchange uniformIcc01 uniformIcc01 idUniformBool (idUniformBool.prod idUniformBool),
        Measure.map_map hm_r hm_int]
      exact congrArg (fun f => Measure.map f _) rfl
    have hm_outer0 : Measurable (fun p : (ℝ × Bool) × ((ℝ × Bool) × Bool) =>
        idSphereSpinFromSpin2 p.1.1 p.1.2 (idCircleSpinFromQuad p.2.1.1 p.2.1.2 p.2.2)) :=
      (continuous_idSphereSpinFromSpin2.comp
        (continuous_fst.prodMk (continuous_idCircleSpinFromQuad.comp continuous_snd))).measurable
    rw [hquad_single, h1, Measure.map_map hm_outer0 hm_inner]
    exact congrArg (fun f => Measure.map f _) rfl
  have hΦ₁ : Measurable (fun p : (ℝ × ℝ) × (Bool × (Bool × Bool)) =>
      idSphereSpinFromSpin2 p.1.1 p.2.1 (idCircleSpinFromQuad p.1.2 p.2.2.1 p.2.2.2)) := by
    have hc1 : Continuous (fun p : (ℝ × ℝ) × (Bool × (Bool × Bool)) =>
        ((p.1.2, p.2.2.1), p.2.2.2)) :=
      ((continuous_snd.comp continuous_fst).prodMk
        (continuous_fst.comp (continuous_snd.comp continuous_snd))).prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_snd))
    have hc2 : Continuous (fun p : (ℝ × ℝ) × (Bool × (Bool × Bool)) =>
        idCircleSpinFromQuad p.1.2 p.2.2.1 p.2.2.2) :=
      continuous_idCircleSpinFromQuad.comp hc1
    have hc3 : Continuous (fun p : (ℝ × ℝ) × (Bool × (Bool × Bool)) =>
        ((p.1.1, p.2.1), idCircleSpinFromQuad p.1.2 p.2.2.1 p.2.2.2)) :=
      ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)).prodMk hc2
    exact (continuous_idSphereSpinFromSpin2.comp hc3).measurable
  have hstep1 : refMeasure Λ 3 =
      ((Measure.pi fun _ : Λ => uniformIcc01.prod uniformIcc01).prod
        (Measure.pi fun _ : Λ => idUniformBool.prod (idUniformBool.prod idUniformBool))).map
        (fun p x => idSphereSpinFromSpin2 (p.1 x).1 (p.2 x).1
          (idCircleSpinFromQuad (p.1 x).2 (p.2 x).2.1 (p.2 x).2.2)) :=
    idPi_map_prod (uniformSpin 3) (uniformIcc01.prod uniformIcc01)
      (idUniformBool.prod (idUniformBool.prod idUniformBool)) _ hΦ₁ hreord
  have hstep2_l : Measure.pi (fun _ : Λ => uniformIcc01.prod uniformIcc01) =
      ((Measure.pi fun _ : Λ => uniformIcc01).prod (Measure.pi fun _ : Λ => uniformIcc01)).map
        (fun q x => (q.1 x, q.2 x)) :=
    idPi_map_prod (uniformIcc01.prod uniformIcc01) uniformIcc01 uniformIcc01 id measurable_id Measure.map_id.symm
  have hstep2_r : Measure.pi (fun _ : Λ => idUniformBool.prod (idUniformBool.prod idUniformBool)) =
      ((idUniformBoolPi Λ).prod ((idUniformBoolPi Λ).prod (idUniformBoolPi Λ))).map
        (fun q x => (q.1 x, (q.2.1 x, q.2.2 x))) := by
    have ha := idPi_map_prod (idUniformBool.prod (idUniformBool.prod idUniformBool))
      idUniformBool (idUniformBool.prod idUniformBool) id measurable_id Measure.map_id.symm (V := Λ)
    have hb := idPi_map_prod (idUniformBool.prod idUniformBool)
      idUniformBool idUniformBool id measurable_id Measure.map_id.symm (V := Λ)
    have hm_b2 : Measurable (fun q : (Λ → Bool) × (Λ → Bool) => fun x : Λ => (q.1 x, q.2 x)) :=
      measurable_pi_iff.mpr fun x =>
        ((measurable_pi_apply x).comp measurable_fst).prodMk ((measurable_pi_apply x).comp measurable_snd)
    have hm_b3 : Measurable (fun q : (Λ → Bool) × (Λ → Bool × Bool) => fun x : Λ => (q.1 x, q.2 x)) :=
      measurable_pi_iff.mpr fun x =>
        ((measurable_pi_apply x).comp measurable_fst).prodMk ((measurable_pi_apply x).comp measurable_snd)
    have hm_b2w : Measurable (fun q : (Λ → Bool) × ((Λ → Bool) × (Λ → Bool)) =>
        (q.1, fun x : Λ => (q.2.1 x, q.2.2 x))) := measurable_fst.prodMk (hm_b2.comp measurable_snd)
    rw [ha, hb]; simp only [id_eq]
    change (((idUniformBoolPi Λ).prod (((idUniformBoolPi Λ).prod (idUniformBoolPi Λ)).map
      (fun p v => (p.1 v, p.2 v)))).map (fun p v => (p.1 v, p.2 v))) = _
    rw [idProd_map_right (idUniformBoolPi Λ) ((idUniformBoolPi Λ).prod (idUniformBoolPi Λ)) hm_b2,
      Measure.map_map hm_b3 hm_b2w]
    exact congrArg (fun f => Measure.map f _) (funext fun _ => funext fun _ => rfl)
  have hm_l : Measurable (fun q : (Λ → ℝ) × (Λ → ℝ) => fun x : Λ => (q.1 x, q.2 x)) :=
    measurable_pi_iff.mpr fun x =>
      ((measurable_pi_apply x).comp measurable_fst).prodMk ((measurable_pi_apply x).comp measurable_snd)
  have hm_r' : Measurable (fun q : (Λ → Bool) × ((Λ → Bool) × (Λ → Bool)) =>
      fun x : Λ => (q.1 x, (q.2.1 x, q.2.2 x))) :=
    measurable_pi_iff.mpr fun x =>
      ((measurable_pi_apply x).comp measurable_fst).prodMk
        (((measurable_pi_apply x).comp (measurable_fst.comp measurable_snd)).prodMk
          ((measurable_pi_apply x).comp (measurable_snd.comp measurable_snd)))
  have hm_outer : Measurable (fun p : (Λ → ℝ × ℝ) × (Λ → Bool × (Bool × Bool)) =>
      fun x : Λ => idSphereSpinFromSpin2 (p.1 x).1 (p.2 x).1
        (idCircleSpinFromQuad (p.1 x).2 (p.2 x).2.1 (p.2 x).2.2)) := by
    refine measurable_pi_iff.mpr fun x => ?_
    have harg : Measurable (fun p : (Λ → ℝ × ℝ) × (Λ → Bool × (Bool × Bool)) => (p.1 x, p.2 x)) :=
      ((measurable_pi_apply x).comp measurable_fst).prodMk
        ((measurable_pi_apply x).comp measurable_snd)
    change Measurable ((fun q : (ℝ × ℝ) × (Bool × (Bool × Bool)) =>
      idSphereSpinFromSpin2 q.1.1 q.2.1 (idCircleSpinFromQuad q.1.2 q.2.2.1 q.2.2.2)) ∘
      (fun p : (Λ → ℝ × ℝ) × (Λ → Bool × (Bool × Bool)) => (p.1 x, p.2 x)))
    exact hΦ₁.comp harg
  have hm_lw : Measurable (fun p : ((Λ → ℝ) × (Λ → ℝ)) × (Λ → Bool × (Bool × Bool)) =>
      (fun x : Λ => (p.1.1 x, p.1.2 x), p.2)) := (hm_l.comp measurable_fst).prodMk measurable_snd
  have hm_rw : Measurable (fun p : ((Λ → ℝ) × (Λ → ℝ)) ×
      ((Λ → Bool) × ((Λ → Bool) × (Λ → Bool))) =>
      (p.1, fun x : Λ => (p.2.1 x, (p.2.2.1 x, p.2.2.2 x)))) :=
    measurable_fst.prodMk (hm_r'.comp measurable_snd)
  rw [hstep1, hstep2_l, hstep2_r,
    idProd_map_left ((Measure.pi fun _ : Λ => uniformIcc01).prod (Measure.pi fun _ : Λ => uniformIcc01)) _ hm_l,
    idProd_map_right ((Measure.pi fun _ : Λ => uniformIcc01).prod (Measure.pi fun _ : Λ => uniformIcc01))
      ((idUniformBoolPi Λ).prod ((idUniformBoolPi Λ).prod (idUniformBoolPi Λ))) hm_r',
    Measure.map_map hm_outer hm_lw, Measure.map_map (hm_outer.comp hm_lw) hm_rw]
  exact congrArg (fun f => Measure.map f _) (funext fun _ => funext fun _ => rfl)

/-! ### 5. Polar Representation of 2D Boundary Fields & Exact Energy Decompositions -/

/-- Magnitude `√(x^2 + y^2)` of a 2D vector `(x, y)`. -/
def polarMag (x y : ℝ) : ℝ := Real.sqrt (x ^ 2 + y ^ 2)

/-- Polar angle `α` of `(x, y)` (`0` at the origin). -/
def polarAng (x y : ℝ) : ℝ :=
  if polarMag x y = 0 then 0
  else if 0 ≤ y then Real.arccos (x / polarMag x y)
  else -Real.arccos (x / polarMag x y)

lemma polarMag_nonneg (x y : ℝ) : 0 ≤ polarMag x y := Real.sqrt_nonneg _

lemma polar_cos_sub (x y θ : ℝ) :
    x * Real.cos θ + y * Real.sin θ = polarMag x y * Real.cos (θ - polarAng x y) := by
  by_cases hr : polarMag x y = 0
  · have hsq0 : x ^ 2 + y ^ 2 = 0 := by
      have h1 : Real.sqrt (x ^ 2 + y ^ 2) = 0 := hr
      nlinarith [Real.sq_sqrt (add_nonneg (sq_nonneg x) (sq_nonneg y)), sq_nonneg x, sq_nonneg y]
    have hx0 : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy0 : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    rw [hr, hx0, hy0]; simp
  · have hr_pos : 0 < polarMag x y := lt_of_le_of_ne (polarMag_nonneg x y) (Ne.symm hr)
    have hr_sq : (polarMag x y) ^ 2 = x ^ 2 + y ^ 2 :=
      Real.sq_sqrt (add_nonneg (sq_nonneg x) (sq_nonneg y))
    have hunit : (x / polarMag x y) ^ 2 + (y / polarMag x y) ^ 2 = 1 := by
      rw [div_pow, div_pow, ← add_div, ← hr_sq, div_self (sq_pos_of_pos hr_pos).ne']
    have hx_lo : -1 ≤ x / polarMag x y := by nlinarith [sq_nonneg (y / polarMag x y)]
    have hx_hi : x / polarMag x y ≤ 1 := by nlinarith [sq_nonneg (y / polarMag x y)]
    have hcos_α : Real.cos (polarAng x y) = x / polarMag x y := by
      unfold polarAng; simp only [hr, ↓reduceIte]
      split_ifs
      · exact Real.cos_arccos hx_lo hx_hi
      · rw [Real.cos_neg]; exact Real.cos_arccos hx_lo hx_hi
    have hsin_α : Real.sin (polarAng x y) = y / polarMag x y := by
      unfold polarAng; simp only [hr, ↓reduceIte]
      have hsqrt : Real.sqrt (1 - (x / polarMag x y) ^ 2) = |y / polarMag x y| := by
        have : 1 - (x / polarMag x y) ^ 2 = (y / polarMag x y) ^ 2 := by linarith
        rw [this, Real.sqrt_sq_eq_abs]
      split_ifs with hy
      · rw [Real.sin_arccos, hsqrt, abs_of_nonneg (div_nonneg hy hr_pos.le)]
      · rw [Real.sin_neg, Real.sin_arccos, hsqrt,
          abs_of_neg (div_neg_of_neg_of_pos (not_le.mp hy) hr_pos), neg_neg]
    rw [Real.cos_sub, hcos_α, hsin_α]
    field_simp [hr_pos.ne']

@[simp] lemma polarMag_nonneg_zero {x : ℝ} (hx : 0 ≤ x) : polarMag x 0 = x := by
  unfold polarMag; simp [Real.sqrt_sq hx]

@[simp] lemma polarAng_pos_zero {x : ℝ} (hx : 0 ≤ x) : polarAng x 0 = 0 := by
  by_cases h0 : x = 0
  · subst h0; simp [polarAng, polarMag]
  · have hpos : 0 < x := lt_of_le_of_ne hx (Ne.symm h0)
    unfold polarAng
    rw [polarMag_nonneg_zero hx]
    simp [hpos.ne']

lemma idSym2_map_mk {α β : Type*} (f : α → β) (a b : α) :
    Sym2.map f s(a, b) = s(f a, f b) := rfl

lemma sum_internalEdges_eq_internalEdgesSub_id {d : ℕ} (Λ : Finset (Site d))
    (f : Sym2 (Site d) → ℝ) :
    ∑ e ∈ internalEdges Λ, f e =
      ∑ e ∈ internalEdgesSub Λ, f (Sym2.map Subtype.val e) := by
  have himg : (internalEdgesSub Λ).image (Sym2.map Subtype.val) = internalEdges Λ := by
    ext e
    simp only [Finset.mem_image, internalEdgesSub, Finset.mem_filter, Finset.mem_product,
      Finset.mem_attach, true_and]
    constructor
    · rintro ⟨_, ⟨⟨p, hp, rfl⟩, rfl⟩⟩; simpa using hp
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
      rw [idSym2_map_mk, idSym2_map_mk, Sym2.eq_iff] at h
      rw [Sym2.eq_iff]
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
      · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩

/-- Coordinate `a` boundary field `∑_{y ∈ nnNeighbors x \ Λ} β * (ω y)_a` at `x : Λ`. -/
def bdryCoordField {d n : ℕ} (β : ℝ) (Λ : Finset (Site d)) (ω : Config d n)
    (a : Fin n) (x : Λ) : ℝ :=
  ∑ y ∈ nnNeighbors x.1 \ Λ, β * (ω y : Vec n) a

@[simp] lemma bdryCoordField_idBasisSpin_self {d n : ℕ} (β : ℝ) (Λ : Finset (Site d))
    (a : Fin n) (x : Λ) :
    bdryCoordField β Λ (fun _ => idBasisSpin a) a x =
      β * ((nnNeighbors x.1 \ Λ).card : ℝ) := by
  unfold bdryCoordField
  have h1 : (idBasisSpin a : Vec n) a = 1 := by
    rw [← spinDot_idBasisSpin, spinDot_self]
  simp_rw [h1, mul_one]
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

@[simp] lemma bdryCoordField_idBasisSpin_ne {d n : ℕ} (β : ℝ) (Λ : Finset (Site d))
    {a b : Fin n} (hab : a ≠ b) (x : Λ) :
    bdryCoordField β Λ (fun _ => idBasisSpin b) a x = 0 := by
  unfold bdryCoordField
  have h0 : (idBasisSpin b : Vec n) a = 0 := by
    rw [← spinDot_idBasisSpin]; exact spinDot_idBasisSpin_ne hab
  simp_rw [h0, mul_zero]; exact Finset.sum_const_zero

lemma polarMag_bdry_le {d n : ℕ} {β : ℝ} (hβ : 0 ≤ β) (Λ : Finset (Site d))
    (ω : Config d n) (a b : Fin n) (hab : a ≠ b) (x : Λ) :
    polarMag (bdryCoordField β Λ ω a x) (bdryCoordField β Λ ω b x) ≤
      β * ((nnNeighbors x.1 \ Λ).card : ℝ) := by
  let S := nnNeighbors x.1 \ Λ
  -- Use Euclidean norm triangle inequality in `Vec 2`!
  let v : Site d → Vec 2 := fun y =>
    (EuclideanSpace.equiv (Fin 2) ℝ).symm
      (fun i => if i = 0 then β * (ω y : Vec n) a else β * (ω y : Vec n) b)
  have hnorm_v : ∀ y : Site d, ‖v y‖ ≤ β := by
    intro y
    have hsq_le : ‖v y‖ ^ 2 ≤ β ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      change (β * (ω y : Vec n) a) ^ 2 + (β * (ω y : Vec n) b) ^ 2 ≤ β ^ 2
      have hpair : ({a, b} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have hsum_ab : ((ω y : Vec n) a) ^ 2 + ((ω y : Vec n) b) ^ 2 ≤ 1 := by
        have htot := EuclideanSpace.norm_sq_eq (ω y : Vec n)
        rw [mem_sphere_zero_iff_norm.mp (ω y).2, one_pow] at htot
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hpair
          (fun i _ _ => sq_nonneg ‖(ω y : Vec n) i‖)
        rw [Finset.sum_pair hab, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at hle
        linarith
      nlinarith [sq_nonneg β]
    nlinarith [norm_nonneg (v y)]
  have hpm_eq : polarMag (bdryCoordField β Λ ω a x) (bdryCoordField β Λ ω b x) =
      ‖∑ y ∈ S, v y‖ := by
    have hsq : ‖∑ y ∈ S, v y‖ ^ 2 =
        (bdryCoordField β Λ ω a x) ^ 2 + (bdryCoordField β Λ ω b x) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      have h0 : (∑ y ∈ S, v y) 0 = bdryCoordField β Λ ω a x := by
        change (EuclideanSpace.equiv (Fin 2) ℝ (∑ y ∈ S, v y)) 0 = _
        rw [map_sum, Finset.sum_apply]; rfl
      have h1 : (∑ y ∈ S, v y) 1 = bdryCoordField β Λ ω b x := by
        change (EuclideanSpace.equiv (Fin 2) ℝ (∑ y ∈ S, v y)) 1 = _
        rw [map_sum, Finset.sum_apply]; rfl
      rw [h0, h1]
    unfold polarMag
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [hpm_eq]
  calc ‖∑ y ∈ S, v y‖
      ≤ ∑ y ∈ S, ‖v y‖ := norm_sum_le S v
    _ ≤ ∑ _y ∈ S, β := Finset.sum_le_sum fun y _ => hnorm_v y
    _ = β * (S.card : ℝ) := by simp [mul_comm]

/-- `n = 2` angle energy decomposition for ANY exterior configuration `ω`. -/
theorem edgeEnergy_two_angle_eq {d : ℕ} (β : ℝ) (Λ : Finset (Site d))
    (ω : Config d 2) (θ : Λ → ℝ) :
    edgeEnergy β Λ (glue Λ (fun x => idCircleSpin (θ x)) ω) =
      planarEnergy (internalEdgesSub Λ) (fun _ => β)
        (fun x => polarMag (bdryCoordField β Λ ω 0 x) (bdryCoordField β Λ ω 1 x))
        (fun x => polarAng (bdryCoordField β Λ ω 0 x) (bdryCoordField β Λ ω 1 x))
        θ := by
  rw [edgeEnergy_glue_eq_idFree_add_idBdry, idBdryEdgeEnergy_eq_sum_extNeighbors]
  unfold idFreeEdgeEnergy planarEnergy
  congr 1
  · rw [sum_internalEdges_eq_internalEdgesSub_id, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => Sym2.ind (fun x y => ?_) e
    simp [freeEdgeDot, x.2, y.2, edgeCos, spinDot_idCircleSpin]
  · refine Finset.sum_congr rfl fun x _ => ?_
    have hpt : ∀ y : Site d, β * spinDot (idCircleSpin (θ x)) (ω y) =
        (β * (ω y : Vec 2) 0) * Real.cos (θ x) + (β * (ω y : Vec 2) 1) * Real.sin (θ x) := by
      intro y; rw [idSpinDot_two]
      change β * (Real.cos (θ x) * (ω y : Vec 2) 0 + Real.sin (θ x) * (ω y : Vec 2) 1) = _
      ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul]
    exact polar_cos_sub (bdryCoordField β Λ ω 0 x) (bdryCoordField β Λ ω 1 x) (θ x)

/-- `n = 2` quadrant energy decomposition with exterior `ω` and optional `e₀`-field `h_ext`. -/
theorem edgeEnergy_two_quad_eq {d : ℕ} (β : ℝ) (Λ : Finset (Site d))
    (ω : Config d 2) (h_ext : Λ → ℝ) (t : Λ → ℝ) (b₁ b₂ : Λ → Bool) :
    edgeEnergy β Λ (glue Λ (fun x => idCircleSpinFromQuad (t x) (b₁ x) (b₂ x)) ω) +
      (∑ x : Λ, h_ext x * spinDot (idBasisSpin 0) (idCircleSpinFromQuad (t x) (b₁ x) (b₂ x))) =
      isingEnergy (internalEdgesSub Λ)
        (fun e => β * edgeValProd (fun x => phi2Clamp (t x)) e)
        (fun x => (bdryCoordField β Λ ω 0 x + h_ext x) * phi2Clamp (t x)) b₁ +
      isingEnergy (internalEdgesSub Λ)
        (fun e => β * edgeValProd (fun x => sqrtComp (phi2Clamp (t x))) e)
        (fun x => bdryCoordField β Λ ω 1 x * sqrtComp (phi2Clamp (t x))) b₂ := by
  rw [edgeEnergy_glue_eq_idFree_add_idBdry, idBdryEdgeEnergy_eq_sum_extNeighbors]
  unfold idFreeEdgeEnergy isingEnergy
  rw [sum_internalEdges_eq_internalEdgesSub_id, Finset.mul_sum]
  have hint_eq : (∑ e ∈ internalEdgesSub Λ,
      β * Sym2.lift ⟨freeEdgeDot Λ (fun x => idCircleSpinFromQuad (t x) (b₁ x) (b₂ x)),
        freeEdgeDot_symm Λ _⟩ (Sym2.map Subtype.val e)) =
      (∑ e ∈ internalEdgesSub Λ, β * edgeValProd (fun x => phi2Clamp (t x)) e * edgeSpin b₁ e) +
      (∑ e ∈ internalEdgesSub Λ, β * edgeValProd (fun x => sqrtComp (phi2Clamp (t x))) e * edgeSpin b₂ e) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => Sym2.ind (fun x y => ?_) e
    simp only [idSym2_map_mk, Sym2.lift_mk, freeEdgeDot, x.2, y.2, ↓reduceDIte,
      edgeValProd, edgeSpin, spinDot_idCircleSpinFromQuad]
    ring
  have hbdry_eq : (∑ x : Λ, ∑ y ∈ nnNeighbors x.1 \ Λ,
      β * spinDot (idCircleSpinFromQuad (t x) (b₁ x) (b₂ x)) (ω y)) +
      (∑ x : Λ, h_ext x * spinDot (idBasisSpin 0) (idCircleSpinFromQuad (t x) (b₁ x) (b₂ x))) =
      (∑ x : Λ, (bdryCoordField β Λ ω 0 x + h_ext x) * phi2Clamp (t x) * isingSpin (b₁ x)) +
      (∑ x : Λ, bdryCoordField β Λ ω 1 x * sqrtComp (phi2Clamp (t x)) * isingSpin (b₂ x)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [spinDot_idBasisSpin]
    have h0 : (idCircleSpinFromQuad (t x) (b₁ x) (b₂ x) : Vec 2) 0 = isingSpin (b₁ x) * phi2Clamp (t x) := rfl
    have hpt : ∀ y : Site d, β * spinDot (idCircleSpinFromQuad (t x) (b₁ x) (b₂ x)) (ω y) =
        (β * (ω y : Vec 2) 0) * (phi2Clamp (t x) * isingSpin (b₁ x)) +
        (β * (ω y : Vec 2) 1) * (sqrtComp (phi2Clamp (t x)) * isingSpin (b₂ x)) := by
      intro y; rw [idSpinDot_two]
      change β * ((isingSpin (b₁ x) * phi2Clamp (t x)) * (ω y : Vec 2) 0 +
        (isingSpin (b₂ x) * sqrtComp (phi2Clamp (t x))) * (ω y : Vec 2) 1) = _
      ring
    simp_rw [hpt, h0, Finset.sum_add_distrib, ← Finset.sum_mul]
    unfold bdryCoordField; ring
  rw [hint_eq, add_assoc, hbdry_eq]; ring

/-- `n = 3` cylindrical energy decomposition with exterior `ω` and optional `e₀`-field `h_ext`. -/
theorem edgeEnergy_three_cyl_eq {d : ℕ} (β : ℝ) (Λ : Finset (Site d))
    (ω : Config d 3) (h_ext : Λ → ℝ) (r : Λ → ℝ) (b : Λ → Bool) (θ : Λ → ℝ) :
    edgeEnergy β Λ (glue Λ (fun x => idSphereSpinFromSpin2 (r x) (b x) (idCircleSpin (θ x))) ω) +
      (∑ x : Λ, h_ext x * spinDot (idBasisSpin 0)
        (idSphereSpinFromSpin2 (r x) (b x) (idCircleSpin (θ x)))) =
      isingEnergy (internalEdgesSub Λ)
        (fun e => β * edgeValProd (fun x => clamp01 (r x)) e)
        (fun x => (bdryCoordField β Λ ω 0 x + h_ext x) * clamp01 (r x)) b +
      planarEnergy (internalEdgesSub Λ)
        (fun e => β * edgeValProd (fun x => sqrtComp (clamp01 (r x))) e)
        (fun x => polarMag (bdryCoordField β Λ ω 1 x) (bdryCoordField β Λ ω 2 x) *
          sqrtComp (clamp01 (r x)))
        (fun x => polarAng (bdryCoordField β Λ ω 1 x) (bdryCoordField β Λ ω 2 x))
        θ := by
  rw [edgeEnergy_glue_eq_idFree_add_idBdry, idBdryEdgeEnergy_eq_sum_extNeighbors]
  unfold idFreeEdgeEnergy isingEnergy planarEnergy
  rw [sum_internalEdges_eq_internalEdgesSub_id, Finset.mul_sum]
  have hint_eq : (∑ e ∈ internalEdgesSub Λ,
      β * Sym2.lift ⟨freeEdgeDot Λ (fun x => idSphereSpinFromSpin2 (r x) (b x) (idCircleSpin (θ x))),
        freeEdgeDot_symm Λ _⟩ (Sym2.map Subtype.val e)) =
      (∑ e ∈ internalEdgesSub Λ, β * edgeValProd (fun x => clamp01 (r x)) e * edgeSpin b e) +
      (∑ e ∈ internalEdgesSub Λ, β * edgeValProd (fun x => sqrtComp (clamp01 (r x))) e * edgeCos θ e) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => Sym2.ind (fun x y => ?_) e
    simp only [idSym2_map_mk, Sym2.lift_mk, freeEdgeDot, x.2, y.2, ↓reduceDIte,
      edgeValProd, edgeSpin, edgeCos, spinDot_idSphereSpinFromSpin2, spinDot_idCircleSpin]
    ring
  have hbdry_eq : (∑ x : Λ, ∑ y ∈ nnNeighbors x.1 \ Λ,
      β * spinDot (idSphereSpinFromSpin2 (r x) (b x) (idCircleSpin (θ x))) (ω y)) +
      (∑ x : Λ, h_ext x * spinDot (idBasisSpin 0)
        (idSphereSpinFromSpin2 (r x) (b x) (idCircleSpin (θ x)))) =
      (∑ x : Λ, (bdryCoordField β Λ ω 0 x + h_ext x) * clamp01 (r x) * isingSpin (b x)) +
      (∑ x : Λ, polarMag (bdryCoordField β Λ ω 1 x) (bdryCoordField β Λ ω 2 x) *
        sqrtComp (clamp01 (r x)) *
        Real.cos (θ x - polarAng (bdryCoordField β Λ ω 1 x) (bdryCoordField β Λ ω 2 x))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [spinDot_idBasisSpin]
    have h0 : (idSphereSpinFromSpin2 (r x) (b x) (idCircleSpin (θ x)) : Vec 3) 0 =
        isingSpin (b x) * clamp01 (r x) := rfl
    have hpt : ∀ y : Site d,
        β * spinDot (idSphereSpinFromSpin2 (r x) (b x) (idCircleSpin (θ x))) (ω y) =
        (β * (ω y : Vec 3) 0) * (clamp01 (r x) * isingSpin (b x)) +
        sqrtComp (clamp01 (r x)) *
          ((β * (ω y : Vec 3) 1) * Real.cos (θ x) + (β * (ω y : Vec 3) 2) * Real.sin (θ x)) := by
      intro y; rw [idSpinDot_three]
      change β * ((isingSpin (b x) * clamp01 (r x)) * (ω y : Vec 3) 0 +
        (sqrtComp (clamp01 (r x)) * Real.cos (θ x)) * (ω y : Vec 3) 1 +
        (sqrtComp (clamp01 (r x)) * Real.sin (θ x)) * (ω y : Vec 3) 2) = _
      ring
    simp_rw [hpt, h0, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.sum_mul]
    have hpol := polar_cos_sub (bdryCoordField β Λ ω 1 x) (bdryCoordField β Λ ω 2 x) (θ x)
    unfold bdryCoordField at hpol ⊢
    rw [hpol]; ring
  rw [hint_eq, add_assoc, hbdry_eq]; ring

/-- `n = 3` full quadrant energy decomposition with arbitrary exterior configuration `ω`. -/
theorem edgeEnergy_three_quad_eq {d : ℕ} (β : ℝ) (Λ : Finset (Site d))
    (ω : Config d 3) (r t : Λ → ℝ) (b c₁ c₂ : Λ → Bool) :
    edgeEnergy β Λ (glue Λ (fun x => idSphereSpinFromSpin2 (r x) (b x)
        (idCircleSpinFromQuad (t x) (c₁ x) (c₂ x))) ω) =
      isingEnergy (internalEdgesSub Λ)
        (fun e => β * edgeValProd (fun x => clamp01 (r x)) e)
        (fun x => bdryCoordField β Λ ω 0 x * clamp01 (r x)) b +
      (isingEnergy (internalEdgesSub Λ)
        (fun e => β * edgeValProd (fun x => sqrtComp (clamp01 (r x)) * phi2Clamp (t x)) e)
        (fun x => bdryCoordField β Λ ω 1 x * (sqrtComp (clamp01 (r x)) * phi2Clamp (t x))) c₁ +
       isingEnergy (internalEdgesSub Λ)
        (fun e => β * edgeValProd (fun x => sqrtComp (clamp01 (r x)) * sqrtComp (phi2Clamp (t x))) e)
        (fun x => bdryCoordField β Λ ω 2 x * (sqrtComp (clamp01 (r x)) * sqrtComp (phi2Clamp (t x)))) c₂) := by
  rw [edgeEnergy_glue_eq_idFree_add_idBdry, idBdryEdgeEnergy_eq_sum_extNeighbors]
  unfold idFreeEdgeEnergy isingEnergy
  rw [sum_internalEdges_eq_internalEdgesSub_id, Finset.mul_sum]
  have hint_eq : (∑ e ∈ internalEdgesSub Λ,
      β * Sym2.lift ⟨freeEdgeDot Λ (fun x => idSphereSpinFromSpin2 (r x) (b x)
        (idCircleSpinFromQuad (t x) (c₁ x) (c₂ x))),
        freeEdgeDot_symm Λ _⟩ (Sym2.map Subtype.val e)) =
      (∑ e ∈ internalEdgesSub Λ, β * edgeValProd (fun x => clamp01 (r x)) e * edgeSpin b e) +
      ((∑ e ∈ internalEdgesSub Λ, β * edgeValProd (fun x => sqrtComp (clamp01 (r x)) * phi2Clamp (t x)) e * edgeSpin c₁ e) +
       (∑ e ∈ internalEdgesSub Λ, β * edgeValProd (fun x => sqrtComp (clamp01 (r x)) * sqrtComp (phi2Clamp (t x))) e * edgeSpin c₂ e)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => Sym2.ind (fun x y => ?_) e
    simp only [idSym2_map_mk, Sym2.lift_mk, freeEdgeDot, x.2, y.2, ↓reduceDIte,
      edgeValProd, edgeSpin, spinDot_idSphereSpinFromSpin2, spinDot_idCircleSpinFromQuad]
    ring
  have hbdry_eq : (∑ x : Λ, ∑ y ∈ nnNeighbors x.1 \ Λ,
      β * spinDot (idSphereSpinFromSpin2 (r x) (b x) (idCircleSpinFromQuad (t x) (c₁ x) (c₂ x))) (ω y)) =
      (∑ x : Λ, bdryCoordField β Λ ω 0 x * clamp01 (r x) * isingSpin (b x)) +
      ((∑ x : Λ, bdryCoordField β Λ ω 1 x * (sqrtComp (clamp01 (r x)) * phi2Clamp (t x)) * isingSpin (c₁ x)) +
       (∑ x : Λ, bdryCoordField β Λ ω 2 x * (sqrtComp (clamp01 (r x)) * sqrtComp (phi2Clamp (t x))) * isingSpin (c₂ x))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hpt : ∀ y : Site d,
        β * spinDot (idSphereSpinFromSpin2 (r x) (b x) (idCircleSpinFromQuad (t x) (c₁ x) (c₂ x))) (ω y) =
        (β * (ω y : Vec 3) 0) * (clamp01 (r x) * isingSpin (b x)) +
        ((β * (ω y : Vec 3) 1) * ((sqrtComp (clamp01 (r x)) * phi2Clamp (t x)) * isingSpin (c₁ x)) +
         (β * (ω y : Vec 3) 2) * ((sqrtComp (clamp01 (r x)) * sqrtComp (phi2Clamp (t x))) * isingSpin (c₂ x))) := by
      intro y; rw [idSpinDot_three]
      change β * ((isingSpin (b x) * clamp01 (r x)) * (ω y : Vec 3) 0 +
        (sqrtComp (clamp01 (r x)) * (isingSpin (c₁ x) * phi2Clamp (t x))) * (ω y : Vec 3) 1 +
        (sqrtComp (clamp01 (r x)) * (isingSpin (c₂ x) * sqrtComp (phi2Clamp (t x)))) * (ω y : Vec 3) 2) = _
      ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul]
    unfold bdryCoordField; ring
  rw [hint_eq, hbdry_eq]; ring

end XYHeisenberg
