-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Defs.Later
public import XYHeisenberg.Proofs.Interfaces
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Tactic

@[expose] public section

/-!
# Section 7: Nonconstant Boundary Data (`caps_of_transverse`)

Proves the uniform finite-volume cap / hemisphere convergence theorem (`caps_of_transverse`) from
`TransverseCriterion`:
1. Orthogonal alignment and Haar disintegration of `refMeasure Λ n` (`n ∈ {2, 3}`) into
   longitudinal amplitudes on `[0, 1]^Λ`, longitudinal Ising signs, and transverse signs/angles.
2. Continuous FKG association on `[0, 1]^V` for continuous strictly positive log-supermodular
   densities relative to any product probability prior.
3. Ghost-vertex identities, planar field monotonicity, and log-supermodularity of the aligned
   transverse reference amplitude weight.
4. One-hemisphere stochastic comparison and domain monotonicity via external-field pinning
   (`H → +∞`), yielding `finite_hemisphere_transverse_bound`.
5. Weak-limit DLR Gibbs inheritance, passage to `TransverseBound` along convergent boundary
   normals, and uniform local convergence by compactness.
-/

noncomputable section

open MeasureTheory Filter Topology Classical Finset BigOperators
open scoped ENNReal BoundedContinuousFunction

namespace XYHeisenberg

namespace CapsProof

/-! ## Part 1: Orthogonal Frames, Open-Set Positivity, and Haar Spin Disintegration -/

/-- The compact unit interval `[0, 1]`. -/
abbrev I01 : Type := ↥(Set.Icc (0 : ℝ) 1)

instance : Nonempty I01 := ⟨⟨0, by norm_num⟩⟩

lemma i01_nonneg (r : I01) : 0 ≤ (r : ℝ) := r.2.1
lemma i01_le_one (r : I01) : (r : ℝ) ≤ 1 := r.2.2
lemma one_sub_i01_sq_nonneg (r : I01) : 0 ≤ 1 - (r : ℝ) ^ 2 := by
  have h0 := r.2.1
  have h1 := r.2.2
  nlinarith

@[simp] lemma coe_i01_max (a b : I01) : ((a ⊔ b : I01) : ℝ) = max (a : ℝ) (b : ℝ) := rfl
@[simp] lemma coe_i01_min (a b : I01) : ((a ⊓ b : I01) : ℝ) = min (a : ℝ) (b : ℝ) := rfl

lemma isProb_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- Standard basis unit spin `e_a ∈ Spin n`. -/
def stdSpin {n : ℕ} (a : Fin n) : Spin n :=
  ⟨EuclideanSpace.single a (1 : ℝ), by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single, Real.norm_eq_abs, abs_one]⟩

lemma spinDot_stdSpin {n : ℕ} (a : Fin n) (s : Spin n) :
    spinDot (stdSpin a) s = (s : Vec n) a := by
  unfold spinDot stdSpin
  rw [PiLp.inner_apply, Finset.sum_eq_single a]
  · simp
  · intro i _ hia; simp [hia]
  · intro ha; exact absurd (Finset.mem_univ a) ha

lemma spinDot_two (s t : Spin 2) :
    spinDot s t = (s : Vec 2) 0 * (t : Vec 2) 0 + (s : Vec 2) 1 * (t : Vec 2) 1 := by
  unfold spinDot
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

lemma spinDot_three (s t : Spin 3) :
    spinDot s t = (s : Vec 3) 0 * (t : Vec 3) 0 + (s : Vec 3) 1 * (t : Vec 3) 1 +
      (s : Vec 3) 2 * (t : Vec 3) 2 := by
  unfold spinDot
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm]

/-- Householder reflection vector operation on `Vec n`. -/
def householderVec {n : ℕ} (a x : Vec n) : Vec n :=
  x - (2 * inner ℝ a x / ‖a‖ ^ 2) • a

lemma householderVec_add {n : ℕ} (a x y : Vec n) :
    householderVec a (x + y) = householderVec a x + householderVec a y := by
  simp only [householderVec, inner_add_right]
  have h : 2 * (inner ℝ a x + inner ℝ a y) / ‖a‖ ^ 2 =
      2 * inner ℝ a x / ‖a‖ ^ 2 + 2 * inner ℝ a y / ‖a‖ ^ 2 := by ring
  rw [h, add_smul]
  abel

lemma householderVec_smul {n : ℕ} (a x : Vec n) (c : ℝ) :
    householderVec a (c • x) = c • householderVec a x := by
  simp only [householderVec, inner_smul_right, smul_sub, smul_smul]
  congr 2
  ring

lemma inner_householderVec {n : ℕ} {a : Vec n} (ha : a ≠ 0) (x : Vec n) :
    inner ℝ a (householderVec a x) = -inner ℝ a x := by
  have han : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  simp only [householderVec, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp
  ring

lemma householderVec_invol {n : ℕ} {a : Vec n} (ha : a ≠ 0) (x : Vec n) :
    householderVec a (householderVec a x) = x := by
  have hin := inner_householderVec ha x
  rw [show householderVec a (householderVec a x) =
      householderVec a x - (2 * inner ℝ a (householderVec a x) / ‖a‖ ^ 2) • a from rfl]
  rw [hin]
  unfold householderVec
  have hneg : 2 * -inner ℝ a x / ‖a‖ ^ 2 = -(2 * inner ℝ a x / ‖a‖ ^ 2) := by ring
  rw [hneg, neg_smul, sub_neg_eq_add, sub_add_cancel]

lemma norm_householderVec {n : ℕ} {a : Vec n} (ha : a ≠ 0) (x : Vec n) :
    ‖householderVec a x‖ = ‖x‖ := by
  have han : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  have hsq : ‖householderVec a x‖ ^ 2 = ‖x‖ ^ 2 := by
    unfold householderVec
    rw [norm_sub_sq_real, inner_smul_right, real_inner_comm x a, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp
    ring
  nlinarith [norm_nonneg (householderVec a x), norm_nonneg x]

/-- Linear isometry equivalence mapping `u : Spin n` to `e : Spin n` via Householder reflection. -/
def householderSpinIso {n : ℕ} (u e : Spin n) : Vec n ≃ₗᵢ[ℝ] Vec n :=
  if h : u = e then
    LinearIsometryEquiv.refl ℝ (Vec n)
  else
    let a : Vec n := (u : Vec n) - (e : Vec n)
    have ha : a ≠ 0 := sub_ne_zero.mpr (fun heq => h (Subtype.ext heq))
    { toFun := householderVec a
      invFun := householderVec a
      map_add' := householderVec_add a
      map_smul' := fun c x => householderVec_smul a x c
      left_inv := householderVec_invol ha
      right_inv := householderVec_invol ha
      norm_map' := norm_householderVec ha }

lemma rotateSpin_householderSpinIso {n : ℕ} (u e : Spin n) :
    rotateSpin (householderSpinIso u e) u = e := by
  by_cases h : u = e
  · subst h; ext; simp [householderSpinIso, rotateSpin]
  · apply Subtype.ext
    unfold rotateSpin householderSpinIso
    simp only [h, ↓reduceDIte]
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
        real_inner_comm (e : Vec n) (u : Vec n)]
      ring
    have hcoeff : 2 * inner ℝ a (u : Vec n) / ‖a‖ ^ 2 = 1 := by
      rw [div_eq_one_iff_eq han, hnorm, hin]; ring
    rw [hcoeff, one_smul]; dsimp [a]; abel

lemma rotateSpin_householderSpinIso_fix {n : ℕ} (u e z : Spin n)
    (huz : spinDot u z = 0) (hez : spinDot e z = 0) :
    rotateSpin (householderSpinIso u e) z = z := by
  by_cases h : u = e
  · subst h; ext; simp [householderSpinIso, rotateSpin]
  · apply Subtype.ext
    unfold rotateSpin householderSpinIso
    simp only [h, ↓reduceDIte]
    change householderVec ((u : Vec n) - (e : Vec n)) (z : Vec n) = (z : Vec n)
    unfold householderVec
    have hin : inner ℝ ((u : Vec n) - (e : Vec n)) (z : Vec n) = 0 := by
      rw [inner_sub_left]; change spinDot u z - spinDot e z = 0; linarith
    simp [hin]

/-- Any orthogonal pair `(u, v)` in `Spin n` (`n ≥ 2`) can be mapped to `(e₀, e₁)` by `O(n)`. -/
lemma exists_ortho_pair_isometry {n : ℕ} (hn : 2 ≤ n) (u v : Spin n)
    (huv : spinDot u v = 0) :
    ∃ R : Vec n ≃ₗᵢ[ℝ] Vec n,
      rotateSpin R u = stdSpin ⟨0, by omega⟩ ∧
      rotateSpin R v = stdSpin ⟨1, by omega⟩ := by
  let e0 : Spin n := stdSpin ⟨0, by omega⟩
  let e1 : Spin n := stdSpin ⟨1, by omega⟩
  let R1 := householderSpinIso u e0
  have hu1 : rotateSpin R1 u = e0 := rotateSpin_householderSpinIso u e0
  let v1 := rotateSpin R1 v
  have he0v1 : spinDot e0 v1 = 0 := by
    rw [← hu1]; change inner ℝ (R1 u.1) (R1 v.1) = 0
    rw [R1.inner_map_map]; exact huv
  have he1e0 : spinDot e1 e0 = 0 := by
    rw [spinDot_symm, spinDot_stdSpin]; simp [e1, stdSpin]
  let R2 := householderSpinIso v1 e1
  have hv2 : rotateSpin R2 v1 = e1 := rotateSpin_householderSpinIso v1 e1
  have he0_fix : rotateSpin R2 e0 = e0 :=
    rotateSpin_householderSpinIso_fix v1 e1 e0 (by rwa [spinDot_symm]) he1e0
  refine ⟨R1.trans R2, ?_, ?_⟩
  · change rotateSpin R2 (rotateSpin R1 u) = e0
    rw [hu1, he0_fix]
  · change rotateSpin R2 v1 = e1
    exact hv2

lemma continuous_rotateConfig {d n : ℕ} (R : Vec n ≃ₗᵢ[ℝ] Vec n) :
    Continuous (rotateConfig (d := d) R) :=
  continuous_pi fun x => (continuous_rotateSpin R).comp (continuous_apply x)

lemma tilted_map_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [TopologicalSpace β] [OpensMeasurableSpace β]
    (ν₁ : Measure α) (ν₂ : Measure β) (T : α → β) (hTm : Measurable T) (hT : ν₁.map T = ν₂)
    (E : β → ℝ) (hEc : Continuous E) :
    (ν₁.tilted (E ∘ T)).map T = ν₂.tilted E := by
  have hEm : Measurable E := hEc.measurable
  have hZ : ∫ x, Real.exp (E (T x)) ∂ν₁ = ∫ y, Real.exp (E y) ∂ν₂ := by
    have hm := integral_map (μ := ν₁) (φ := T) hTm.aemeasurable
      (f := fun y => Real.exp (E y))
      (by rw [hT]; exact (Real.continuous_exp.comp hEc).aestronglyMeasurable)
    rw [hT] at hm
    exact hm.symm
  ext s hs
  rw [Measure.map_apply hTm hs, tilted_apply' ν₁ (E ∘ T) (hTm hs), tilted_apply' ν₂ E hs]
  let g : β → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.exp (E y) / ∫ z, Real.exp (E z) ∂ν₂)
  have hmeas_g : Measurable g :=
    ((Real.continuous_exp.measurable.comp hEm).div_const _).ennreal_ofReal
  rw [← lintegral_indicator (hTm hs), ← lintegral_indicator hs]
  have hlm := lintegral_map (μ := ν₁) (f := s.indicator g) (g := T) (hmeas_g.indicator hs) hTm
  rw [hT] at hlm
  change _ = ∫⁻ a, s.indicator g a ∂ν₂
  rw [hlm]
  refine lintegral_congr fun x => ?_
  by_cases hx : T x ∈ s
  · simp [g, Set.indicator_of_mem, hx, hZ]
  · simp [g, Set.indicator_of_notMem, hx]

lemma refMeasure_map_rotate {d n : ℕ} [NeZero n] (Λ : Finset (Site d))
    (R : Vec n ≃ₗᵢ[ℝ] Vec n) :
    (refMeasure Λ n).map (fun (σ : Λ → Spin n) (x : Λ) => rotateSpin R (σ x)) = refMeasure Λ n := by
  unfold refMeasure
  have h := Measure.pi_map_pi (μ := fun _ : Λ => uniformSpin n)
    (f := fun _ : Λ => rotateSpin R) (fun _ => (measurable_rotateSpin R).aemeasurable)
  simpa [uniformSpin_map_rotateSpin R] using h

lemma zeroFieldGibbsKernel_map_rotateConfig {d n : ℕ} [NeZero n] (β : ℝ)
    (Λ : Finset (Site d)) (R : Vec n ≃ₗᵢ[ℝ] Vec n) (ω : Config d n) :
    zeroFieldGibbsKernel β Λ (rotateConfig R ω) =
      (zeroFieldGibbsKernel β Λ ω).map (rotateConfig R) := by
  let T : (Λ → Spin n) → (Λ → Spin n) := fun σ x => rotateSpin R (σ x)
  have hTc : Continuous T :=
    continuous_pi fun x => (continuous_rotateSpin R).comp (continuous_apply x)
  have hTmap : (refMeasure Λ n).map T = refMeasure Λ n := refMeasure_map_rotate Λ R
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
    Measure.map_map (continuous_rotateConfig R).measurable (continuous_glue Λ ω).measurable]
  congr 1
  funext σ
  exact hglue_rot σ

/-- Every nonempty open set in `Spin n` has strictly positive `uniformSpin n` measure. -/
lemma uniformSpin_open_pos {n : ℕ} [NeZero n] {U : Set (Spin n)} (hU : IsOpen U)
    (hne : U.Nonempty) : 0 < uniformSpin n U := by
  rcases hne with ⟨e₀, he₀⟩
  let W : Spin n → Set (Spin n) := fun s => rotateSpin (householderSpinIso s e₀) ⁻¹' U
  have hW_open : ∀ s : Spin n, IsOpen (W s) :=
    fun s => hU.preimage (continuous_rotateSpin _)
  have hW_mem : ∀ s : Spin n, s ∈ W s := fun s => by
    change rotateSpin (householderSpinIso s e₀) s ∈ U
    rwa [rotateSpin_householderSpinIso]
  have hcover : (Set.univ : Set (Spin n)) ⊆ ⋃ s : Spin n, W s :=
    fun s _ => Set.mem_iUnion.mpr ⟨s, hW_mem s⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W hW_open hcover
  have hW_meas_eq : ∀ s : Spin n, uniformSpin n (W s) = uniformSpin n U := fun s => by
    rw [← Measure.map_apply (measurable_rotateSpin _) hU.measurableSet,
      uniformSpin_map_rotateSpin]
  by_contra hnot
  have h0 : uniformSpin n U = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hnot)
  have huniv : uniformSpin n Set.univ = 0 := by
    refine measure_mono_null ht ?_
    exact (measure_biUnion_null_iff t.countable_toSet).mpr fun s _ => by rw [hW_meas_eq s, h0]
  have h1 : uniformSpin n Set.univ = 1 := measure_univ
  rw [h1] at huniv
  exact one_ne_zero huniv

/-- Every nonempty open set in `V → Spin n` (`[Fintype V]`) has positive product uniform measure. -/
lemma pi_uniformSpin_open_pos {V : Type*} [Fintype V] {n : ℕ} [NeZero n]
    {U : Set (V → Spin n)} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < (Measure.pi (fun _ : V => uniformSpin n)) U := by
  rcases hne with ⟨σ₀, hσ₀⟩
  have hnhds : U ∈ 𝓝 σ₀ := hU.mem_nhds hσ₀
  rw [nhds_pi, Filter.mem_pi'] at hnhds
  rcases hnhds with ⟨I, t, ht, hsub⟩
  choose W hW_sub hW_open hW_mem using fun i : V => mem_nhds_iff.mp (ht i)
  let R : Set (V → Spin n) := Set.univ.pi (fun i : V => if i ∈ I then W i else Set.univ)
  have hR_sub : R ⊆ U := by
    refine Set.Subset.trans ?_ hsub
    intro σ hσ i hi
    have hi' : i ∈ I := Finset.mem_coe.mp hi
    have hmem : σ i ∈ (if i ∈ I then W i else Set.univ) := hσ i (Set.mem_univ i)
    simp only [hi', ↓reduceIte] at hmem
    exact hW_sub i hmem
  have hR_ne : (Measure.pi (fun _ : V => uniformSpin n)) R ≠ 0 := by
    rw [Measure.pi_pi]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    by_cases hi : i ∈ I
    · simp only [hi, ↓reduceIte]
      exact (uniformSpin_open_pos (hW_open i) ⟨σ₀ i, hW_mem i⟩).ne'
    · simp [hi]
  exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hR_ne) (measure_mono hR_sub)

/-! ### Single-site and finite-volume Haar disintegration -/

/-- Fair Bernoulli probability measure on `Bool`. -/
def uniformBool : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

instance uniformBool_isProbabilityMeasure : IsProbabilityMeasure uniformBool := by
  refine ⟨?_⟩
  simp only [uniformBool, Measure.smul_apply, Measure.add_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul]
  rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

lemma integral_uniformBool (f : Bool → ℝ) :
    ∫ b, f b ∂uniformBool = (2 : ℝ)⁻¹ * (f true + f false) := by
  simp only [uniformBool]
  rw [integral_smul_measure,
    integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac]
  have h2 : ((2⁻¹ : ℝ≥0∞).toReal) = (2 : ℝ)⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  rw [h2, smul_eq_mul]

/-- Product uniform Boolean measure on `V → Bool`. -/
def uniformBoolPi (V : Type*) [Fintype V] : Measure (V → Bool) :=
  Measure.pi (fun _ : V => uniformBool)

instance uniformBoolPi_isProbabilityMeasure (V : Type*) [Fintype V] :
    IsProbabilityMeasure (uniformBoolPi V) := by
  unfold uniformBoolPi
  infer_instance

lemma integral_uniformBoolPi {V : Type*} [Fintype V] [DecidableEq V] (f : (V → Bool) → ℝ) :
    ∫ σ, f σ ∂(uniformBoolPi V) = ((2 : ℝ) ^ Fintype.card V)⁻¹ * ∑ σ : V → Bool, f σ := by
  have hsing : ∀ σ : V → Bool, (uniformBoolPi V).real {σ} = ((2 : ℝ) ^ Fintype.card V)⁻¹ := by
    intro σ
    have hset : ({σ} : Set (V → Bool)) = Set.univ.pi (fun v => {σ v}) := by
      ext τ; simp [funext_iff]
    have hm : uniformBoolPi V {σ} = ((2⁻¹ : ℝ≥0∞) ^ Fintype.card V) := by
      rw [hset, uniformBoolPi, Measure.pi_pi]
      have hb : ∀ b : Bool, uniformBool {b} = (2⁻¹ : ℝ≥0∞) := by
        intro b; cases b <;> simp [uniformBool]
      simp [hb]
    rw [Measure.real, hm, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, inv_pow]
  rw [integral_fintype Integrable.of_finite]
  simp_rw [hsing, smul_eq_mul, ← Finset.mul_sum]

/-- Projection `s ↦ |s_0| ∈ [0, 1]` on `Spin n` (`n ≥ 1`). -/
def ampProj (n : ℕ) [NeZero n] (s : Spin n) : I01 :=
  ⟨|(s : Vec n) ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩|,
    ⟨abs_nonneg _, by
      rw [← spinDot_stdSpin]
      exact abs_spinDot_le_one _ _⟩⟩

lemma continuous_ampProj (n : ℕ) [NeZero n] : Continuous (ampProj n) := by
  refine Continuous.subtype_mk ?_ _
  have h : (fun s : Spin n => |(s : Vec n) ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩|) =
      fun s => |spinDot (stdSpin ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩) s| := by
    ext s; rw [spinDot_stdSpin]
  rw [h]
  exact continuous_abs.comp (continuous_spinDot.comp (continuous_const.prodMk continuous_id))

/-- Single-site longitudinal amplitude probability measure on `I01 = [0, 1]`. -/
def ampPrior (n : ℕ) [NeZero n] : Measure I01 :=
  (uniformSpin n).map (ampProj n)

instance ampPrior_isProbabilityMeasure (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (ampPrior n) :=
  isProb_map (continuous_ampProj n).measurable

/-- Reconstruct a spin in `Spin 2` from amplitude `r ∈ [0, 1]` and signs `b₁, b₂ : Bool`. -/
def mkSpin2 (r : I01) (b₁ b₂ : Bool) : Spin 2 :=
  ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm
    (fun i => if i.val = 0 then isingSpin b₁ * (r : ℝ)
              else isingSpin b₂ * Real.sqrt (1 - (r : ℝ) ^ 2)), by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm
        (fun i : Fin 2 => if i.val = 0 then isingSpin b₁ * (r : ℝ)
                          else isingSpin b₂ * Real.sqrt (1 - (r : ℝ) ^ 2))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      change (isingSpin b₁ * (r : ℝ)) ^ 2 +
        (isingSpin b₂ * Real.sqrt (1 - (r : ℝ) ^ 2)) ^ 2 = 1
      rw [mul_pow, mul_pow, isingSpin_sq, isingSpin_sq, one_mul, one_mul,
        Real.sq_sqrt (one_sub_i01_sq_nonneg r)]
      ring
    nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin 2) ℝ).symm
      (fun i : Fin 2 => if i.val = 0 then isingSpin b₁ * (r : ℝ)
                        else isingSpin b₂ * Real.sqrt (1 - (r : ℝ) ^ 2)))]⟩

lemma continuous_mkSpin2 :
    Continuous (fun p : I01 × (Bool × Bool) => mkSpin2 p.1 p.2.1 p.2.2) := by
  have hising : Continuous isingSpin := continuous_of_discreteTopology
  refine Continuous.subtype_mk ?_ _
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  by_cases hi : i.val = 0
  · simp only [hi, ↓reduceIte]
    exact (hising.comp (continuous_fst.comp continuous_snd)).mul
      (continuous_subtype_val.comp continuous_fst)
  · simp only [hi, ↓reduceIte]
    exact (hising.comp (continuous_snd.comp continuous_snd)).mul
      (Real.continuous_sqrt.comp (continuous_const.sub
        ((continuous_subtype_val.comp continuous_fst).pow 2)))

/-- Reconstruct a spin in `Spin 3` from amplitude `r ∈ [0, 1]`, sign `b : Bool`, and angle `θ : ℝ`. -/
def mkSpin3 (r : I01) (b : Bool) (θ : ℝ) : Spin 3 :=
  ⟨(EuclideanSpace.equiv (Fin 3) ℝ).symm
    (fun i => if i.val = 0 then isingSpin b * (r : ℝ)
              else if i.val = 1 then Real.sqrt (1 - (r : ℝ) ^ 2) * Real.cos θ
              else Real.sqrt (1 - (r : ℝ) ^ 2) * Real.sin θ), by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(EuclideanSpace.equiv (Fin 3) ℝ).symm
        (fun i : Fin 3 => if i.val = 0 then isingSpin b * (r : ℝ)
                          else if i.val = 1 then Real.sqrt (1 - (r : ℝ) ^ 2) * Real.cos θ
                          else Real.sqrt (1 - (r : ℝ) ^ 2) * Real.sin θ)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      change (isingSpin b * (r : ℝ)) ^ 2 +
        (Real.sqrt (1 - (r : ℝ) ^ 2) * Real.cos θ) ^ 2 +
        (Real.sqrt (1 - (r : ℝ) ^ 2) * Real.sin θ) ^ 2 = 1
      rw [mul_pow, mul_pow, mul_pow, isingSpin_sq, one_mul,
        Real.sq_sqrt (one_sub_i01_sq_nonneg r)]
      calc (r : ℝ) ^ 2 + (1 - (r : ℝ) ^ 2) * Real.cos θ ^ 2 + (1 - (r : ℝ) ^ 2) * Real.sin θ ^ 2
          = (r : ℝ) ^ 2 + (1 - (r : ℝ) ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = 1 := by rw [Real.cos_sq_add_sin_sq]; ring
    nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin 3) ℝ).symm
      (fun i : Fin 3 => if i.val = 0 then isingSpin b * (r : ℝ)
                        else if i.val = 1 then Real.sqrt (1 - (r : ℝ) ^ 2) * Real.cos θ
                        else Real.sqrt (1 - (r : ℝ) ^ 2) * Real.sin θ))]⟩

lemma continuous_mkSpin3 :
    Continuous (fun p : I01 × (Bool × ℝ) => mkSpin3 p.1 p.2.1 p.2.2) := by
  have hising : Continuous isingSpin := continuous_of_discreteTopology
  have hr : Continuous (fun p : I01 × (Bool × ℝ) => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hb : Continuous (fun p : I01 × (Bool × ℝ) => p.2.1) :=
    continuous_fst.comp continuous_snd
  have hθ : Continuous (fun p : I01 × (Bool × ℝ) => p.2.2) :=
    continuous_snd.comp continuous_snd
  have hq : Continuous (fun p : I01 × (Bool × ℝ) => Real.sqrt (1 - (p.1 : ℝ) ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_const.sub (hr.pow 2))
  refine Continuous.subtype_mk ?_ _
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  by_cases hi0 : i.val = 0
  · simp only [hi0, ↓reduceIte]
    exact (hising.comp hb).mul hr
  · by_cases hi1 : i.val = 1
    · simp only [hi1, ↓reduceIte]
      exact hq.mul (Real.continuous_cos.comp hθ)
    · simp only [hi0, hi1, ↓reduceIte]
      exact hq.mul (Real.continuous_sin.comp hθ)

private def flip2Fun (b₁ b₂ : Bool) (v : Vec 2) : Vec 2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    (fun i => (if i.val = 0 then isingSpin b₁ else isingSpin b₂) * v i)

private lemma flip2Fun_add (b₁ b₂ : Bool) (x y : Vec 2) :
    flip2Fun b₁ b₂ (x + y) = flip2Fun b₁ b₂ x + flip2Fun b₁ b₂ y := by
  ext i; fin_cases i
  · change isingSpin b₁ * (x 0 + y 0) = isingSpin b₁ * x 0 + isingSpin b₁ * y 0; ring
  · change isingSpin b₂ * (x 1 + y 1) = isingSpin b₂ * x 1 + isingSpin b₂ * y 1; ring

private lemma flip2Fun_smul (b₁ b₂ : Bool) (c : ℝ) (x : Vec 2) :
    flip2Fun b₁ b₂ (c • x) = c • flip2Fun b₁ b₂ x := by
  ext i; fin_cases i
  · change isingSpin b₁ * (c * x 0) = c * (isingSpin b₁ * x 0); ring
  · change isingSpin b₂ * (c * x 1) = c * (isingSpin b₂ * x 1); ring

private lemma flip2Fun_invol (b₁ b₂ : Bool) (x : Vec 2) :
    flip2Fun b₁ b₂ (flip2Fun b₁ b₂ x) = x := by
  ext i; fin_cases i
  · change isingSpin b₁ * (isingSpin b₁ * x 0) = x 0
    rw [← mul_assoc, isingSpin_mul_self, one_mul]
  · change isingSpin b₂ * (isingSpin b₂ * x 1) = x 1
    rw [← mul_assoc, isingSpin_mul_self, one_mul]

private lemma norm_flip2Fun (b₁ b₂ : Bool) (x : Vec 2) :
    ‖flip2Fun b₁ b₂ x‖ = ‖x‖ := by
  have hsq : ‖flip2Fun b₁ b₂ x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    change (isingSpin b₁ * x 0) ^ 2 + (isingSpin b₂ * x 1) ^ 2 = x 0 ^ 2 + x 1 ^ 2
    rw [mul_pow, mul_pow, isingSpin_sq, isingSpin_sq, one_mul, one_mul]
  nlinarith [norm_nonneg (flip2Fun b₁ b₂ x), norm_nonneg x]

/-- Quadrant sign-flip isometry on `Vec 2`. -/
private def flip2Iso (b₁ b₂ : Bool) : Vec 2 ≃ₗᵢ[ℝ] Vec 2 where
  toFun := flip2Fun b₁ b₂
  invFun := flip2Fun b₁ b₂
  map_add' := flip2Fun_add b₁ b₂
  map_smul' := flip2Fun_smul b₁ b₂
  left_inv := flip2Fun_invol b₁ b₂
  right_inv := flip2Fun_invol b₁ b₂
  norm_map' := norm_flip2Fun b₁ b₂

private lemma sum_bool_isingSpin_mul {α : Type*} [AddCommMonoid α] (x : ℝ) (f : ℝ → α) :
    (∑ b : Bool, f (isingSpin b * x)) = ∑ b : Bool, f (isingSpin b * |x|) := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
  · rw [abs_of_neg (not_le.mp hx)]
    simp only [Fintype.sum_bool, isingSpin, ↓reduceIte, Bool.false_eq_true, mul_neg,
      one_mul, neg_one_mul, neg_neg]
    exact add_comm _ _

/-- Haar quadrant disintegration of `uniformSpin 2`. -/
lemma uniformSpin_two_eq_map :
    uniformSpin 2 =
      ((ampPrior 2).prod (uniformBool.prod uniformBool)).map
        (fun p => mkSpin2 p.1 p.2.1 p.2.2) := by
  have : IsProbabilityMeasure
      (((ampPrior 2).prod (uniformBool.prod uniformBool)).map
        (fun p => mkSpin2 p.1 p.2.1 p.2.2)) :=
    isProb_map continuous_mkSpin2.measurable
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  rw [integral_map continuous_mkSpin2.measurable.aemeasurable g.continuous.aestronglyMeasurable]
  have hint_p : Integrable (fun p : I01 × (Bool × Bool) => g (mkSpin2 p.1 p.2.1 p.2.2))
      ((ampPrior 2).prod (uniformBool.prod uniformBool)) :=
    (g.continuous.comp continuous_mkSpin2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_prod _ hint_p]
  have hinner : ∀ r : I01,
      ∫ bb : Bool × Bool, g (mkSpin2 r bb.1 bb.2) ∂(uniformBool.prod uniformBool) =
        (4 : ℝ)⁻¹ * ∑ b₁ : Bool, ∑ b₂ : Bool, g (mkSpin2 r b₁ b₂) := by
    intro r
    rw [integral_prod _ Integrable.of_finite]
    simp_rw [integral_uniformBool]
    simp only [Fintype.sum_bool]
    ring
  simp_rw [hinner]
  unfold ampPrior
  have hcont_sum : Continuous (fun r : I01 =>
      (4 : ℝ)⁻¹ * ∑ b₁ : Bool, ∑ b₂ : Bool, g (mkSpin2 r b₁ b₂)) :=
    continuous_const.mul (continuous_finsetSum _ fun b₁ _ =>
      continuous_finsetSum _ fun b₂ _ =>
        g.continuous.comp (continuous_mkSpin2.comp
          (continuous_id.prodMk (continuous_const.prodMk continuous_const))))
  rw [integral_map (continuous_ampProj 2).measurable.aemeasurable hcont_sum.aestronglyMeasurable]
  have hpt : ∀ s : Spin 2,
      (∑ b₁ : Bool, ∑ b₂ : Bool, g (mkSpin2 (ampProj 2 s) b₁ b₂)) =
        ∑ b₁ : Bool, ∑ b₂ : Bool, g (rotateSpin (flip2Iso b₁ b₂) s) := by
    intro s
    have hnorm : ((s : Vec 2) 0) ^ 2 + ((s : Vec 2) 1) ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq (s : Vec 2)
      rw [mem_sphere_zero_iff_norm.mp s.2, one_pow, Fin.sum_univ_two] at h
      simpa [Real.norm_eq_abs, sq_abs] using h.symm
    have hq : Real.sqrt (1 - |(s : Vec 2) 0| ^ 2) = |(s : Vec 2) 1| := by
      rw [sq_abs, show 1 - ((s : Vec 2) 0) ^ 2 = ((s : Vec 2) 1) ^ 2 by linarith,
        Real.sqrt_sq_eq_abs]
    let mkVec (x₀ x₁ : ℝ) (hx : x₀ ^ 2 + x₁ ^ 2 = 1) : Spin 2 :=
      ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i => if i.val = 0 then x₀ else x₁), by
        rw [mem_sphere_zero_iff_norm]
        have hsq : ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm
            (fun i : Fin 2 => if i.val = 0 then x₀ else x₁)‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simpa [Real.norm_eq_abs, sq_abs] using hx
        nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin 2) ℝ).symm
          (fun i : Fin 2 => if i.val = 0 then x₀ else x₁))]⟩
    let F : ℝ → ℝ → ℝ := fun x₀ x₁ =>
      if hx : x₀ ^ 2 + x₁ ^ 2 = 1 then g (mkVec x₀ x₁ hx) else 0
    have hL : ∀ b₁ b₂ : Bool,
        g (mkSpin2 (ampProj 2 s) b₁ b₂) =
          F (isingSpin b₁ * |(s : Vec 2) 0|) (isingSpin b₂ * |(s : Vec 2) 1|) := by
      intro b₁ b₂
      have hx : (isingSpin b₁ * |(s : Vec 2) 0|) ^ 2 + (isingSpin b₂ * |(s : Vec 2) 1|) ^ 2 = 1 := by
        rw [mul_pow, mul_pow, isingSpin_sq, isingSpin_sq, one_mul, one_mul, sq_abs, sq_abs, hnorm]
      simp only [F, hx, ↓reduceDIte]
      refine congrArg g (Subtype.ext ?_)
      ext i; fin_cases i
      · rfl
      · change isingSpin b₂ * Real.sqrt (1 - |(s : Vec 2) 0| ^ 2) = isingSpin b₂ * |(s : Vec 2) 1|
        rw [hq]
    have hR : ∀ b₁ b₂ : Bool,
        g (rotateSpin (flip2Iso b₁ b₂) s) =
          F (isingSpin b₁ * (s : Vec 2) 0) (isingSpin b₂ * (s : Vec 2) 1) := by
      intro b₁ b₂
      have hx : (isingSpin b₁ * (s : Vec 2) 0) ^ 2 + (isingSpin b₂ * (s : Vec 2) 1) ^ 2 = 1 := by
        rw [mul_pow, mul_pow, isingSpin_sq, isingSpin_sq, one_mul, one_mul, hnorm]
      simp only [F, hx, ↓reduceDIte]
      refine congrArg g (Subtype.ext ?_)
      ext i; fin_cases i <;> rfl
    simp_rw [hL, hR]
    calc ∑ b₁ : Bool, ∑ b₂ : Bool,
            F (isingSpin b₁ * |(s : Vec 2) 0|) (isingSpin b₂ * |(s : Vec 2) 1|)
        = ∑ b₁ : Bool, ∑ b₂ : Bool,
            F (isingSpin b₁ * |(s : Vec 2) 0|) (isingSpin b₂ * (s : Vec 2) 1) := by
          refine Finset.sum_congr rfl fun b₁ _ => ?_
          exact (sum_bool_isingSpin_mul ((s : Vec 2) 1)
            (fun y => F (isingSpin b₁ * |(s : Vec 2) 0|) y)).symm
      _ = ∑ b₁ : Bool, ∑ b₂ : Bool,
            F (isingSpin b₁ * (s : Vec 2) 0) (isingSpin b₂ * (s : Vec 2) 1) :=
          (sum_bool_isingSpin_mul ((s : Vec 2) 0)
            (fun x => ∑ b₂ : Bool, F x (isingSpin b₂ * (s : Vec 2) 1))).symm
  simp_rw [hpt]
  rw [integral_const_mul]
  have hint_rot : ∀ b₁ b₂ : Bool,
      Integrable (fun s : Spin 2 => g (rotateSpin (flip2Iso b₁ b₂) s)) (uniformSpin 2) :=
    fun b₁ b₂ => (g.continuous.comp (continuous_rotateSpin _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hinv_term : ∀ b₁ b₂ : Bool,
      ∫ s, g (rotateSpin (flip2Iso b₁ b₂) s) ∂(uniformSpin 2) = ∫ s, g s ∂(uniformSpin 2) := by
    intro b₁ b₂
    have hm := integral_map (μ := uniformSpin 2) (φ := rotateSpin (flip2Iso b₁ b₂))
      (measurable_rotateSpin _).aemeasurable (f := g) g.continuous.aestronglyMeasurable
    rw [uniformSpin_map_rotateSpin] at hm
    exact hm.symm
  rw [integral_finsetSum _ (fun b₁ _ => integrable_finsetSum _ fun b₂ _ => hint_rot b₁ b₂)]
  have hrow : ∀ b₁ : Bool,
      ∫ s, (∑ b₂ : Bool, g (rotateSpin (flip2Iso b₁ b₂) s)) ∂(uniformSpin 2) =
        2 * ∫ s, g s ∂(uniformSpin 2) := by
    intro b₁
    rw [integral_finsetSum _ (fun b₂ _ => hint_rot b₁ b₂)]
    simp only [Fintype.sum_bool, hinv_term]
    ring
  simp_rw [hrow]
  simp only [Fintype.sum_bool]
  ring

/-! ### `S²` Haar cylindrical disintegration -/

abbrev S1 : Type := AddCircle (2 * Real.pi)
local instance fact_two_pi_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

instance circleAngleLaw_isProbabilityMeasure : IsProbabilityMeasure circleAngleLaw := by
  refine ⟨?_⟩
  rw [circleAngleLaw, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
    smul_eq_mul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
      ENNReal.ofReal_ne_top]

instance angleProdMeasure_isProbabilityMeasure (V : Type*) [Fintype V] :
    IsProbabilityMeasure (angleProdMeasure V) := by
  unfold angleProdMeasure
  infer_instance

lemma measurePreserving_mk_circleAngleLaw :
    MeasurePreserving ((↑) : ℝ → S1) circleAngleLaw
      (AddCircle.haarAddCircle (T := 2 * Real.pi)) := by
  refine ⟨AddCircle.measurable_mk', ?_⟩
  rw [circleAngleLaw, Measure.map_smul _ AddCircle.measurable_mk'.aemeasurable,
    Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi)).symm]
  have hmk := (AddCircle.measurePreserving_mk (2 * Real.pi) 0).map_eq
  rw [zero_add] at hmk
  rw [hmk, AddCircle.volume_eq_smul_haarAddCircle, smul_smul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne' ENNReal.ofReal_ne_top,
    one_smul]

/-- Shift invariance of `circleAngleLaw` for continuous `2π`-periodic functions. -/
lemma integral_circleAngleLaw_add_right {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_per : Function.Periodic f (2 * Real.pi)) (θ₀ : ℝ) :
    ∫ φ, f (φ + θ₀) ∂circleAngleLaw = ∫ φ, f φ ∂circleAngleLaw := by
  let fS : S1 → ℝ := hf_per.lift
  have hfS_cont : Continuous fS := hf_cont.quotient_liftOn' _
  have hmp := measurePreserving_mk_circleAngleLaw
  have h1 : ∫ φ, f φ ∂circleAngleLaw = ∫ z, fS z ∂(AddCircle.haarAddCircle (T := 2 * Real.pi)) := by
    have hmap := integral_map (μ := circleAngleLaw) hmp.measurable.aemeasurable
      (f := fS) (by rw [hmp.map_eq]; exact hfS_cont.aestronglyMeasurable)
    rw [hmp.map_eq] at hmap
    exact hmap.symm
  have h2 : ∫ φ, f (φ + θ₀) ∂circleAngleLaw =
      ∫ z, fS (z + (θ₀ : S1)) ∂(AddCircle.haarAddCircle (T := 2 * Real.pi)) := by
    have hfun : (fun φ : ℝ => f (φ + θ₀)) = fun (φ : ℝ) => fS ((φ : S1) + (θ₀ : S1)) := by
      funext φ; rw [← QuotientAddGroup.mk_add]; rfl
    rw [hfun]
    have hmap := integral_map (μ := circleAngleLaw) hmp.measurable.aemeasurable
      (f := fun z : S1 => fS (z + (θ₀ : S1)))
      (by rw [hmp.map_eq]; exact (hfS_cont.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
    rw [hmp.map_eq] at hmap
    exact hmap.symm
  rw [h1, h2]
  exact integral_add_right_eq_self fS (θ₀ : S1)

private def rot3Fun (b : Bool) (φ : ℝ) (v : Vec 3) : Vec 3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm
    (fun i => if i.val = 0 then isingSpin b * v 0
              else if i.val = 1 then v 1 * Real.cos φ - v 2 * Real.sin φ
              else v 1 * Real.sin φ + v 2 * Real.cos φ)

private def rot3InvFun (b : Bool) (φ : ℝ) (v : Vec 3) : Vec 3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm
    (fun i => if i.val = 0 then isingSpin b * v 0
              else if i.val = 1 then v 1 * Real.cos φ + v 2 * Real.sin φ
              else -v 1 * Real.sin φ + v 2 * Real.cos φ)

private lemma rot3Fun_add (b : Bool) (φ : ℝ) (x y : Vec 3) :
    rot3Fun b φ (x + y) = rot3Fun b φ x + rot3Fun b φ y := by
  ext i; fin_cases i
  · change isingSpin b * (x 0 + y 0) = isingSpin b * x 0 + isingSpin b * y 0; ring
  · change (x 1 + y 1) * Real.cos φ - (x 2 + y 2) * Real.sin φ =
      (x 1 * Real.cos φ - x 2 * Real.sin φ) + (y 1 * Real.cos φ - y 2 * Real.sin φ); ring
  · change (x 1 + y 1) * Real.sin φ + (x 2 + y 2) * Real.cos φ =
      (x 1 * Real.sin φ + x 2 * Real.cos φ) + (y 1 * Real.sin φ + y 2 * Real.cos φ); ring

private lemma rot3Fun_smul (b : Bool) (φ c : ℝ) (x : Vec 3) :
    rot3Fun b φ (c • x) = c • rot3Fun b φ x := by
  ext i; fin_cases i
  · change isingSpin b * (c * x 0) = c * (isingSpin b * x 0); ring
  · change (c * x 1) * Real.cos φ - (c * x 2) * Real.sin φ =
      c * (x 1 * Real.cos φ - x 2 * Real.sin φ); ring
  · change (c * x 1) * Real.sin φ + (c * x 2) * Real.cos φ =
      c * (x 1 * Real.sin φ + x 2 * Real.cos φ); ring

private lemma rot3Fun_left_inv (b : Bool) (φ : ℝ) (x : Vec 3) :
    rot3InvFun b φ (rot3Fun b φ x) = x := by
  have hsc := Real.cos_sq_add_sin_sq φ
  ext i; fin_cases i
  · change isingSpin b * (isingSpin b * x 0) = x 0
    rw [← mul_assoc, isingSpin_mul_self, one_mul]
  · change (x 1 * Real.cos φ - x 2 * Real.sin φ) * Real.cos φ +
      (x 1 * Real.sin φ + x 2 * Real.cos φ) * Real.sin φ = x 1
    calc (x 1 * Real.cos φ - x 2 * Real.sin φ) * Real.cos φ +
          (x 1 * Real.sin φ + x 2 * Real.cos φ) * Real.sin φ
        = x 1 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
      _ = x 1 := by rw [hsc, mul_one]
  · change -(x 1 * Real.cos φ - x 2 * Real.sin φ) * Real.sin φ +
      (x 1 * Real.sin φ + x 2 * Real.cos φ) * Real.cos φ = x 2
    calc -(x 1 * Real.cos φ - x 2 * Real.sin φ) * Real.sin φ +
          (x 1 * Real.sin φ + x 2 * Real.cos φ) * Real.cos φ
        = x 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
      _ = x 2 := by rw [hsc, mul_one]

private lemma rot3Fun_right_inv (b : Bool) (φ : ℝ) (x : Vec 3) :
    rot3Fun b φ (rot3InvFun b φ x) = x := by
  have hsc := Real.cos_sq_add_sin_sq φ
  ext i; fin_cases i
  · change isingSpin b * (isingSpin b * x 0) = x 0
    rw [← mul_assoc, isingSpin_mul_self, one_mul]
  · change (x 1 * Real.cos φ + x 2 * Real.sin φ) * Real.cos φ -
      (-x 1 * Real.sin φ + x 2 * Real.cos φ) * Real.sin φ = x 1
    calc (x 1 * Real.cos φ + x 2 * Real.sin φ) * Real.cos φ -
          (-x 1 * Real.sin φ + x 2 * Real.cos φ) * Real.sin φ
        = x 1 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
      _ = x 1 := by rw [hsc, mul_one]
  · change (x 1 * Real.cos φ + x 2 * Real.sin φ) * Real.sin φ +
      (-x 1 * Real.sin φ + x 2 * Real.cos φ) * Real.cos φ = x 2
    calc (x 1 * Real.cos φ + x 2 * Real.sin φ) * Real.sin φ +
          (-x 1 * Real.sin φ + x 2 * Real.cos φ) * Real.cos φ
        = x 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
      _ = x 2 := by rw [hsc, mul_one]

private lemma norm_rot3Fun (b : Bool) (φ : ℝ) (x : Vec 3) :
    ‖rot3Fun b φ x‖ = ‖x‖ := by
  have hsc := Real.cos_sq_add_sin_sq φ
  have hsq : ‖rot3Fun b φ x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    change (isingSpin b * x 0) ^ 2 + (x 1 * Real.cos φ - x 2 * Real.sin φ) ^ 2 +
      (x 1 * Real.sin φ + x 2 * Real.cos φ) ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
    rw [mul_pow, isingSpin_sq, one_mul]
    calc x 0 ^ 2 + (x 1 * Real.cos φ - x 2 * Real.sin φ) ^ 2 +
          (x 1 * Real.sin φ + x 2 * Real.cos φ) ^ 2
        = x 0 ^ 2 + (x 1 ^ 2 + x 2 ^ 2) * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
      _ = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by rw [hsc]; ring
  nlinarith [norm_nonneg (rot3Fun b φ x), norm_nonneg x]

/-- Sign flip in coordinate `0` and planar rotation by `φ` in coordinates `(1, 2)` on `Vec 3`. -/
private def rot3Iso (b : Bool) (φ : ℝ) : Vec 3 ≃ₗᵢ[ℝ] Vec 3 where
  toFun := rot3Fun b φ
  invFun := rot3InvFun b φ
  map_add' := rot3Fun_add b φ
  map_smul' := rot3Fun_smul b φ
  left_inv := rot3Fun_left_inv b φ
  right_inv := rot3Fun_right_inv b φ
  norm_map' := norm_rot3Fun b φ

/-- Polar angle existence for any 2D vector `(x, y) ∈ ℝ²`: `(x, y) = (ρ cos α, ρ sin α)` with
`ρ = √(x² + y²)`. -/
lemma exists_polar_two (x y : ℝ) :
    ∃ α : ℝ, x = Real.sqrt (x ^ 2 + y ^ 2) * Real.cos α ∧
             y = Real.sqrt (x ^ 2 + y ^ 2) * Real.sin α := by
  set ρ := Real.sqrt (x ^ 2 + y ^ 2)
  by_cases hρ : ρ = 0
  · have hx0 : x = 0 := by
      have h0 : x ^ 2 + y ^ 2 ≤ 0 := Real.sqrt_eq_zero'.mp hρ
      nlinarith [sq_nonneg x, sq_nonneg y]
    have hy0 : y = 0 := by
      have h0 : x ^ 2 + y ^ 2 ≤ 0 := Real.sqrt_eq_zero'.mp hρ
      nlinarith [sq_nonneg x, sq_nonneg y]
    exact ⟨0, by simp [hx0, hρ], by simp [hy0, hρ]⟩
  · have hρ_sq : ρ ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
    set u : ℝ := x / ρ
    set v : ℝ := y / ρ
    have huv : u ^ 2 + v ^ 2 = 1 := by
      dsimp [u, v]; field_simp [hρ]; linarith
    have hu_le : |u| ≤ 1 := by
      have h1 : |u| ^ 2 ≤ 1 ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg v]
      exact (abs_le_of_sq_le_sq' h1 zero_le_one).2
    let θ₀ : ℝ := Real.arccos u
    have hcos : Real.cos θ₀ = u := Real.cos_arccos (abs_le.mp hu_le).1 (abs_le.mp hu_le).2
    have hsin_sq : Real.sin θ₀ ^ 2 = v ^ 2 := by
      have := Real.cos_sq_add_sin_sq θ₀
      rw [hcos] at this; linarith
    have hsin_nn : 0 ≤ Real.sin θ₀ :=
      Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg u) (Real.arccos_le_pi u)
    by_cases hv : 0 ≤ v
    · have hsin : Real.sin θ₀ = v := by
        have h1 : |Real.sin θ₀| = |v| := by
          rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs, hsin_sq]
        rwa [abs_of_nonneg hsin_nn, abs_of_nonneg hv] at h1
      refine ⟨θ₀, ?_, ?_⟩
      · rw [hcos]; dsimp [u]; exact (mul_div_cancel₀ x hρ).symm
      · rw [hsin]; dsimp [v]; exact (mul_div_cancel₀ y hρ).symm
    · have hsin : Real.sin (-θ₀) = v := by
        rw [Real.sin_neg]
        have h1 : |Real.sin θ₀| = |v| := by
          rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs, hsin_sq]
        rw [abs_of_nonneg hsin_nn, abs_of_neg (not_le.mp hv)] at h1
        linarith
      refine ⟨-θ₀, ?_, ?_⟩
      · rw [Real.cos_neg, hcos]; dsimp [u]; exact (mul_div_cancel₀ x hρ).symm
      · rw [hsin]; dsimp [v]; exact (mul_div_cancel₀ y hρ).symm

/-- Haar cylindrical disintegration of `uniformSpin 3`. -/
lemma uniformSpin_three_eq_map :
    uniformSpin 3 =
      ((ampPrior 3).prod (uniformBool.prod circleAngleLaw)).map
        (fun p => mkSpin3 p.1 p.2.1 p.2.2) := by
  have : IsProbabilityMeasure
      (((ampPrior 3).prod (uniformBool.prod circleAngleLaw)).map
        (fun p => mkSpin3 p.1 p.2.1 p.2.2)) :=
    isProb_map continuous_mkSpin3.measurable
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  rw [integral_map continuous_mkSpin3.measurable.aemeasurable g.continuous.aestronglyMeasurable]
  have hbound_g : ∀ (r : I01) (b : Bool) (φ : ℝ), ‖g (mkSpin3 r b φ)‖ ≤ ‖g‖ :=
    fun r b φ => g.norm_coe_le_norm _
  have hint_p : Integrable (fun p : I01 × (Bool × ℝ) => g (mkSpin3 p.1 p.2.1 p.2.2))
      ((ampPrior 3).prod (uniformBool.prod circleAngleLaw)) :=
    Integrable.of_bound (g.continuous.comp continuous_mkSpin3).aestronglyMeasurable ‖g‖
      (Eventually.of_forall fun p => hbound_g p.1 p.2.1 p.2.2)
  rw [integral_prod _ hint_p]
  have hinner : ∀ r : I01,
      ∫ bφ : Bool × ℝ, g (mkSpin3 r bφ.1 bφ.2) ∂(uniformBool.prod circleAngleLaw) =
        (2 : ℝ)⁻¹ * ((∫ φ, g (mkSpin3 r true φ) ∂circleAngleLaw) +
          (∫ φ, g (mkSpin3 r false φ) ∂circleAngleLaw)) := by
    intro r
    have hint_r : Integrable (fun bφ : Bool × ℝ => g (mkSpin3 r bφ.1 bφ.2))
        (uniformBool.prod circleAngleLaw) :=
      Integrable.of_bound
        (g.continuous.comp (continuous_mkSpin3.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
        ‖g‖ (Eventually.of_forall fun bφ => hbound_g r bφ.1 bφ.2)
    rw [integral_prod _ hint_r, integral_uniformBool]
  simp_rw [hinner]
  unfold ampPrior
  have hmeas_b : ∀ b : Bool, AEStronglyMeasurable
      (fun r : I01 => ∫ φ, g (mkSpin3 r b φ) ∂circleAngleLaw)
      ((uniformSpin 3).map (ampProj 3)) := fun b =>
    ((g.continuous.comp (continuous_mkSpin3.comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))).stronglyMeasurable.integral_prod_right').aestronglyMeasurable
  have hm_amp := integral_map (μ := uniformSpin 3) (φ := ampProj 3)
    (continuous_ampProj 3).measurable.aemeasurable
    (f := fun r : I01 => (2 : ℝ)⁻¹ *
      ((∫ φ, g (mkSpin3 r true φ) ∂circleAngleLaw) + (∫ φ, g (mkSpin3 r false φ) ∂circleAngleLaw)))
    (((hmeas_b true).add (hmeas_b false)).const_mul _)
  rw [hm_amp]
  have hrot_cont : ∀ b : Bool, Continuous (fun p : Spin 3 × ℝ => rotateSpin (rot3Iso b p.2) p.1) := by
    intro b
    refine Continuous.subtype_mk ?_ _
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    have hv0 : Continuous (fun p : Spin 3 × ℝ => (p.1 : Vec 3) 0) := by
      have : (fun p : Spin 3 × ℝ => (p.1 : Vec 3) 0) = fun p => spinDot (stdSpin 0) p.1 := by
        ext p; rw [spinDot_stdSpin]
      rw [this]; exact continuous_spinDot.comp (continuous_const.prodMk continuous_fst)
    have hv1 : Continuous (fun p : Spin 3 × ℝ => (p.1 : Vec 3) 1) := by
      have : (fun p : Spin 3 × ℝ => (p.1 : Vec 3) 1) = fun p => spinDot (stdSpin 1) p.1 := by
        ext p; rw [spinDot_stdSpin]
      rw [this]; exact continuous_spinDot.comp (continuous_const.prodMk continuous_fst)
    have hv2 : Continuous (fun p : Spin 3 × ℝ => (p.1 : Vec 3) 2) := by
      have : (fun p : Spin 3 × ℝ => (p.1 : Vec 3) 2) = fun p => spinDot (stdSpin 2) p.1 := by
        ext p; rw [spinDot_stdSpin]
      rw [this]; exact continuous_spinDot.comp (continuous_const.prodMk continuous_fst)
    dsimp [rot3Iso, rot3Fun]
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceIte]
      exact continuous_const.mul hv0
    · by_cases hi1 : i.val = 1
      · simp only [hi1, ↓reduceIte]
        exact (hv1.mul (Real.continuous_cos.comp continuous_snd)).sub
          (hv2.mul (Real.continuous_sin.comp continuous_snd))
      · simp only [hi0, hi1, ↓reduceIte]
        exact (hv1.mul (Real.continuous_sin.comp continuous_snd)).add
          (hv2.mul (Real.continuous_cos.comp continuous_snd))
  have hpt : ∀ s : Spin 3,
      (∫ φ, g (mkSpin3 (ampProj 3 s) true φ) ∂circleAngleLaw) +
          (∫ φ, g (mkSpin3 (ampProj 3 s) false φ) ∂circleAngleLaw) =
        (∫ φ, g (rotateSpin (rot3Iso true φ) s) ∂circleAngleLaw) +
          (∫ φ, g (rotateSpin (rot3Iso false φ) s) ∂circleAngleLaw) := by
    intro s
    have hnorm : ((s : Vec 3) 0) ^ 2 + ((s : Vec 3) 1) ^ 2 + ((s : Vec 3) 2) ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq (s : Vec 3)
      rw [mem_sphere_zero_iff_norm.mp s.2, one_pow, Fin.sum_univ_three] at h
      simpa [Real.norm_eq_abs, sq_abs] using h.symm
    obtain ⟨θ₀, hx1, hx2⟩ := exists_polar_two ((s : Vec 3) 1) ((s : Vec 3) 2)
    have hq_eq : Real.sqrt (((s : Vec 3) 1) ^ 2 + ((s : Vec 3) 2) ^ 2) =
        Real.sqrt (1 - ((s : Vec 3) 0) ^ 2) := by
      congr 1; linarith
    rw [hq_eq] at hx1 hx2
    let mkCyl (x₀ φ : ℝ) (hx : x₀ ^ 2 = ((s : Vec 3) 0) ^ 2) : Spin 3 :=
      ⟨(EuclideanSpace.equiv (Fin 3) ℝ).symm
        (fun i => if i.val = 0 then x₀
                  else if i.val = 1 then Real.sqrt (1 - ((s : Vec 3) 0) ^ 2) * Real.cos φ
                  else Real.sqrt (1 - ((s : Vec 3) 0) ^ 2) * Real.sin φ), by
        rw [mem_sphere_zero_iff_norm]
        have hsq : ‖(EuclideanSpace.equiv (Fin 3) ℝ).symm
            (fun i : Fin 3 => if i.val = 0 then x₀
                              else if i.val = 1 then Real.sqrt (1 - ((s : Vec 3) 0) ^ 2) * Real.cos φ
                              else Real.sqrt (1 - ((s : Vec 3) 0) ^ 2) * Real.sin φ)‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          simp only [Real.norm_eq_abs, sq_abs]
          change x₀ ^ 2 + (Real.sqrt (1 - ((s : Vec 3) 0) ^ 2) * Real.cos φ) ^ 2 +
            (Real.sqrt (1 - ((s : Vec 3) 0) ^ 2) * Real.sin φ) ^ 2 = 1
          have h01 : 0 ≤ 1 - ((s : Vec 3) 0) ^ 2 := by
            linarith [sq_nonneg ((s : Vec 3) 1), sq_nonneg ((s : Vec 3) 2)]
          rw [mul_pow, mul_pow, Real.sq_sqrt h01, hx]
          calc ((s : Vec 3) 0) ^ 2 + (1 - ((s : Vec 3) 0) ^ 2) * Real.cos φ ^ 2 +
                (1 - ((s : Vec 3) 0) ^ 2) * Real.sin φ ^ 2
              = ((s : Vec 3) 0) ^ 2 + (1 - ((s : Vec 3) 0) ^ 2) * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
            _ = 1 := by rw [Real.cos_sq_add_sin_sq]; ring
        nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin 3) ℝ).symm
          (fun i : Fin 3 => if i.val = 0 then x₀
                            else if i.val = 1 then Real.sqrt (1 - ((s : Vec 3) 0) ^ 2) * Real.cos φ
                            else Real.sqrt (1 - ((s : Vec 3) 0) ^ 2) * Real.sin φ))]⟩
    have hshift_eq : ∀ (x₀ : ℝ) (hx : x₀ ^ 2 = ((s : Vec 3) 0) ^ 2),
        ∫ φ, g (mkCyl x₀ (φ + θ₀) hx) ∂circleAngleLaw =
          ∫ φ, g (mkCyl x₀ φ hx) ∂circleAngleLaw := by
      intro x₀ hx
      have hcont_c : Continuous (fun φ : ℝ => g (mkCyl x₀ φ hx)) := by
        refine g.continuous.comp (Continuous.subtype_mk ?_ _)
        refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
        by_cases hi0 : i.val = 0
        · simp only [hi0, ↓reduceIte]; exact continuous_const
        · by_cases hi1 : i.val = 1
          · simp only [hi1, ↓reduceIte]; exact continuous_const.mul Real.continuous_cos
          · simp only [hi0, hi1, ↓reduceIte]; exact continuous_const.mul Real.continuous_sin
      have hper_c : Function.Periodic (fun φ : ℝ => g (mkCyl x₀ φ hx)) (2 * Real.pi) := by
        intro φ
        refine congrArg g (Subtype.ext ?_)
        ext i; fin_cases i
        · rfl
        · change Real.sqrt _ * Real.cos (φ + 2 * Real.pi) = Real.sqrt _ * Real.cos φ
          rw [Real.cos_add_two_pi]
        · change Real.sqrt _ * Real.sin (φ + 2 * Real.pi) = Real.sqrt _ * Real.sin φ
          rw [Real.sin_add_two_pi]
      exact integral_circleAngleLaw_add_right hcont_c hper_c θ₀
    have hrot_eq : ∀ (b : Bool) (φ : ℝ),
        rotateSpin (rot3Iso b φ) s =
          mkCyl (isingSpin b * (s : Vec 3) 0) (φ + θ₀)
            (by rw [mul_pow, isingSpin_sq, one_mul]) := by
      intro b φ
      apply Subtype.ext; ext i; fin_cases i
      · rfl
      · change (s : Vec 3) 1 * Real.cos φ - (s : Vec 3) 2 * Real.sin φ =
          Real.sqrt (1 - ((s : Vec 3) 0) ^ 2) * Real.cos (φ + θ₀)
        rw [hx1, hx2, Real.cos_add]; ring
      · change (s : Vec 3) 1 * Real.sin φ + (s : Vec 3) 2 * Real.cos φ =
          Real.sqrt (1 - ((s : Vec 3) 0) ^ 2) * Real.sin (φ + θ₀)
        rw [hx1, hx2, Real.sin_add]; ring
    have hmk_eq : ∀ (b : Bool) (φ : ℝ),
        mkSpin3 (ampProj 3 s) b φ =
          mkCyl (isingSpin b * |(s : Vec 3) 0|) φ
            (by rw [mul_pow, isingSpin_sq, one_mul, sq_abs]) := by
      intro b φ
      apply Subtype.ext; ext i; fin_cases i
      · rfl
      · change Real.sqrt (1 - |(s : Vec 3) 0| ^ 2) * Real.cos φ =
          Real.sqrt (1 - ((s : Vec 3) 0) ^ 2) * Real.cos φ
        rw [sq_abs]
      · change Real.sqrt (1 - |(s : Vec 3) 0| ^ 2) * Real.sin φ =
          Real.sqrt (1 - ((s : Vec 3) 0) ^ 2) * Real.sin φ
        rw [sq_abs]
    simp_rw [hrot_eq, hshift_eq, hmk_eq]
    by_cases hs0 : 0 ≤ (s : Vec 3) 0
    · simp only [abs_of_nonneg hs0]
    · have hneg : |(s : Vec 3) 0| = -(s : Vec 3) 0 := abs_of_neg (not_le.mp hs0)
      have h1 : isingSpin true * |(s : Vec 3) 0| = isingSpin false * (s : Vec 3) 0 := by
        rw [hneg]; simp [isingSpin]
      have h2 : isingSpin false * |(s : Vec 3) 0| = isingSpin true * (s : Vec 3) 0 := by
        rw [hneg]; simp [isingSpin]
      have heq1 :
          (∫ φ, g (mkCyl (isingSpin true * |(s : Vec 3) 0|) φ
            (by rw [mul_pow, isingSpin_sq, one_mul, sq_abs])) ∂circleAngleLaw) =
          (∫ φ, g (mkCyl (isingSpin false * (s : Vec 3) 0) φ
            (by rw [mul_pow, isingSpin_sq, one_mul])) ∂circleAngleLaw) := by
        congr 1; funext φ; refine congrArg g (Subtype.ext ?_); ext i; fin_cases i <;> simp [h1]
      have heq2 :
          (∫ φ, g (mkCyl (isingSpin false * |(s : Vec 3) 0|) φ
            (by rw [mul_pow, isingSpin_sq, one_mul, sq_abs])) ∂circleAngleLaw) =
          (∫ φ, g (mkCyl (isingSpin true * (s : Vec 3) 0) φ
            (by rw [mul_pow, isingSpin_sq, one_mul])) ∂circleAngleLaw) := by
        congr 1; funext φ; refine congrArg g (Subtype.ext ?_); ext i; fin_cases i <;> simp [h2]
      rw [heq1, heq2, add_comm]
  simp_rw [hpt]
  rw [integral_const_mul]
  have hint_rot_s : ∀ b : Bool,
      Integrable (fun s : Spin 3 => ∫ φ, g (rotateSpin (rot3Iso b φ) s) ∂circleAngleLaw)
        (uniformSpin 3) := by
    intro b
    have hint_prod : Integrable (fun p : Spin 3 × ℝ => g (rotateSpin (rot3Iso b p.2) p.1))
        ((uniformSpin 3).prod circleAngleLaw) :=
      Integrable.of_bound (g.continuous.comp (hrot_cont b)).aestronglyMeasurable ‖g‖
        (Eventually.of_forall fun p => g.norm_coe_le_norm _)
    exact hint_prod.integral_prod_left
  rw [integral_add (hint_rot_s true) (hint_rot_s false)]
  have hterm_b : ∀ b : Bool,
      ∫ s, (∫ φ, g (rotateSpin (rot3Iso b φ) s) ∂circleAngleLaw) ∂(uniformSpin 3) =
        ∫ s, g s ∂(uniformSpin 3) := by
    intro b
    have hint_prod : Integrable (fun p : Spin 3 × ℝ => g (rotateSpin (rot3Iso b p.2) p.1))
        ((uniformSpin 3).prod circleAngleLaw) :=
      Integrable.of_bound (g.continuous.comp (hrot_cont b)).aestronglyMeasurable ‖g‖
        (Eventually.of_forall fun p => g.norm_coe_le_norm _)
    rw [← integral_prod _ hint_prod, integral_prod_symm _ hint_prod]
    have hφ_eq : ∀ φ : ℝ,
        ∫ s, g (rotateSpin (rot3Iso b φ) s) ∂(uniformSpin 3) = ∫ s, g s ∂(uniformSpin 3) := by
      intro φ
      have hm := integral_map (μ := uniformSpin 3) (φ := rotateSpin (rot3Iso b φ))
        (measurable_rotateSpin _).aemeasurable (f := g) g.continuous.aestronglyMeasurable
      rw [uniformSpin_map_rotateSpin] at hm
      exact hm.symm
    simp_rw [hφ_eq, integral_const, probReal_univ, one_smul]
  rw [hterm_b true, hterm_b false]
  ring

/-- Product longitudinal amplitude measure on `V → I01`. -/
def ampPriorPi (V : Type*) [Fintype V] (n : ℕ) [NeZero n] : Measure (V → I01) :=
  Measure.pi (fun _ : V => ampPrior n)

instance ampPriorPi_isProbabilityMeasure (V : Type*) [Fintype V] (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (ampPriorPi V n) := by
  unfold ampPriorPi
  infer_instance

lemma prod_map_right {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {g : β → γ} (hg : Measurable g) :
    μ.prod (ν.map g) = (μ.prod ν).map (Prod.map id g) := by
  have : IsProbabilityMeasure (ν.map g) := isProb_map hg
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [Measure.map_apply (measurable_id.prodMap hg) (hs.prod ht)]
  have hpre : Prod.map id g ⁻¹' (s ×ˢ t) = s ×ˢ (g ⁻¹' t) := by ext ⟨a, b⟩; simp
  rw [hpre, Measure.prod_prod, Measure.map_apply hg ht]

/-- Finite-volume Haar disintegration of `refMeasure Λ 2`. -/
lemma refMeasure_two_eq_map {d : ℕ} (Λ : Finset (Site d)) :
    refMeasure Λ 2 =
      ((ampPriorPi Λ 2).prod ((uniformBoolPi Λ).prod (uniformBoolPi Λ))).map
        (fun p (x : Λ) => mkSpin2 (p.1 x) (p.2.1 x) (p.2.2 x)) := by
  let e1 := MeasurableEquiv.arrowProdEquivProdArrow I01 (Bool × Bool) Λ
  let e2 := MeasurableEquiv.arrowProdEquivProdArrow Bool Bool Λ
  let F2 : (Λ → I01 × (Bool × Bool)) → (Λ → Spin 2) :=
    fun f (x : Λ) => mkSpin2 (f x).1 (f x).2.1 (f x).2.2
  have hF2m : Measurable F2 :=
    measurable_pi_iff.mpr fun x => continuous_mkSpin2.measurable.comp (measurable_pi_apply x)
  have hmp1 := measurePreserving_arrowProdEquivProdArrow I01 (Bool × Bool) Λ
    (fun _ => ampPrior 2) (fun _ => uniformBool.prod uniformBool)
  have hmp2 := measurePreserving_arrowProdEquivProdArrow Bool Bool Λ
    (fun _ => uniformBool) (fun _ => uniformBool)
  have hpi : refMeasure Λ 2 =
      (Measure.pi fun _ : Λ => (ampPrior 2).prod (uniformBool.prod uniformBool)).map F2 := by
    unfold refMeasure F2
    conv_lhs => simp only [uniformSpin_two_eq_map]
    exact (Measure.pi_map_pi (fun _ => continuous_mkSpin2.measurable.aemeasurable)).symm
  rw [hpi, ← hmp1.symm.map_eq, ← hmp2.symm.map_eq]
  have hprod_map :
      (Measure.pi fun _ : Λ => ampPrior 2).prod
        (((Measure.pi fun _ : Λ => uniformBool).prod
          (Measure.pi fun _ : Λ => uniformBool)).map e2.symm) =
      ((ampPriorPi Λ 2).prod ((uniformBoolPi Λ).prod (uniformBoolPi Λ))).map
        (Prod.map id e2.symm) :=
    prod_map_right (ampPriorPi Λ 2) ((uniformBoolPi Λ).prod (uniformBoolPi Λ)) e2.symm.measurable
  rw [hprod_map,
    Measure.map_map hF2m e1.symm.measurable,
    Measure.map_map (hF2m.comp e1.symm.measurable) (measurable_id.prodMap e2.symm.measurable)]
  rfl

/-- Finite-volume Haar disintegration of `refMeasure Λ 3`. -/
lemma refMeasure_three_eq_map {d : ℕ} (Λ : Finset (Site d)) :
    refMeasure Λ 3 =
      ((ampPriorPi Λ 3).prod ((uniformBoolPi Λ).prod (angleProdMeasure Λ))).map
        (fun p (x : Λ) => mkSpin3 (p.1 x) (p.2.1 x) (p.2.2 x)) := by
  let e1 := MeasurableEquiv.arrowProdEquivProdArrow I01 (Bool × ℝ) Λ
  let e2 := MeasurableEquiv.arrowProdEquivProdArrow Bool ℝ Λ
  let F3 : (Λ → I01 × (Bool × ℝ)) → (Λ → Spin 3) :=
    fun f (x : Λ) => mkSpin3 (f x).1 (f x).2.1 (f x).2.2
  have hF3m : Measurable F3 :=
    measurable_pi_iff.mpr fun x => continuous_mkSpin3.measurable.comp (measurable_pi_apply x)
  have hmp1 := measurePreserving_arrowProdEquivProdArrow I01 (Bool × ℝ) Λ
    (fun _ => ampPrior 3) (fun _ => uniformBool.prod circleAngleLaw)
  have hmp2 := measurePreserving_arrowProdEquivProdArrow Bool ℝ Λ
    (fun _ => uniformBool) (fun _ => circleAngleLaw)
  have hpi : refMeasure Λ 3 =
      (Measure.pi fun _ : Λ => (ampPrior 3).prod (uniformBool.prod circleAngleLaw)).map F3 := by
    unfold refMeasure F3
    conv_lhs => simp only [uniformSpin_three_eq_map]
    exact (Measure.pi_map_pi (fun _ => continuous_mkSpin3.measurable.aemeasurable)).symm
  rw [hpi, ← hmp1.symm.map_eq, ← hmp2.symm.map_eq]
  have hprod_map :
      (Measure.pi fun _ : Λ => ampPrior 3).prod
        (((Measure.pi fun _ : Λ => uniformBool).prod
          (Measure.pi fun _ : Λ => circleAngleLaw)).map e2.symm) =
      ((ampPriorPi Λ 3).prod ((uniformBoolPi Λ).prod (angleProdMeasure Λ))).map
        (Prod.map id e2.symm) :=
    prod_map_right (ampPriorPi Λ 3) ((uniformBoolPi Λ).prod (angleProdMeasure Λ)) e2.symm.measurable
  rw [hprod_map,
    Measure.map_map hF3m e1.symm.measurable,
    Measure.map_map (hF3m.comp e1.symm.measurable) (measurable_id.prodMap e2.symm.measurable)]
  rfl

/-! ## Part 2: Continuous FKG Association and Calculus-to-Lattice Criteria on `[0, 1]^V` -/

/-- Any continuous function on a compact space is integrable under any finite measure. -/
lemma continuous_integrable_compact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- A continuous strictly positive function on a nonempty compact space has strictly positive
integral under any probability measure. -/
lemma integral_pos_of_continuous_pos {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {w : X → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x) :
    0 < ∫ x, w x ∂μ := by
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hw_cont.continuousOn
  have hm_pos : 0 < w x₀ := hw_pos x₀
  have hle : ∀ x : X, w x₀ ≤ w x := fun x => hx₀ (Set.mem_univ x)
  calc 0 < w x₀ := hm_pos
    _ = ∫ _x : X, w x₀ ∂μ := by simp
    _ ≤ ∫ x : X, w x ∂μ := integral_mono (integrable_const _) (continuous_integrable_compact hw_cont) hle

/-- 1D weighted Chebyshev covariance inequality on `I01 = [0, 1]`. -/
lemma chebyshev_weighted_i01 (ν : Measure I01) [IsProbabilityMeasure ν]
    {w : I01 → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x)
    {f g : I01 → ℝ} (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_mono : Monotone f) (hg_mono : Monotone g) :
    let Z := ∫ x, w x ∂ν
    ((∫ x, w x * f x ∂ν) / Z) * ((∫ x, w x * g x ∂ν) / Z) ≤
      (∫ x, w x * (f x * g x) ∂ν) / Z := by
  intro Z
  have hZ_pos : 0 < Z := integral_pos_of_continuous_pos ν hw_cont hw_pos
  let K : I01 × I01 → ℝ := fun p =>
    w p.1 * w p.2 * ((f p.1 - f p.2) * (g p.1 - g p.2))
  have hK_nn : ∀ p : I01 × I01, 0 ≤ K p := by
    intro ⟨x, y⟩
    refine mul_nonneg (mul_nonneg (hw_pos x).le (hw_pos y).le) ?_
    rcases le_total x y with hxy | hyx
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (hf_mono hxy)) (sub_nonpos.mpr (hg_mono hxy))
    · exact mul_nonneg (sub_nonneg.mpr (hf_mono hyx)) (sub_nonneg.mpr (hg_mono hyx))
  have h0 : 0 ≤ ∫ p, K p ∂(ν.prod ν) := integral_nonneg hK_nn
  let f1 : I01 × I01 → ℝ := fun p => (w p.1 * (f p.1 * g p.1)) * w p.2
  let f2 : I01 × I01 → ℝ := fun p => w p.1 * (w p.2 * (f p.2 * g p.2))
  let f3 : I01 × I01 → ℝ := fun p => (w p.1 * f p.1) * (w p.2 * g p.2)
  let f4 : I01 × I01 → ℝ := fun p => (w p.1 * g p.1) * (w p.2 * f p.2)
  have hf1 : Integrable f1 (ν.prod ν) := continuous_integrable_compact
    (((hw_cont.mul (hf_cont.mul hg_cont)).comp continuous_fst).mul (hw_cont.comp continuous_snd))
  have hf2 : Integrable f2 (ν.prod ν) := continuous_integrable_compact
    ((hw_cont.comp continuous_fst).mul ((hw_cont.mul (hf_cont.mul hg_cont)).comp continuous_snd))
  have hf3 : Integrable f3 (ν.prod ν) := continuous_integrable_compact
    (((hw_cont.mul hf_cont).comp continuous_fst).mul ((hw_cont.mul hg_cont).comp continuous_snd))
  have hf4 : Integrable f4 (ν.prod ν) := continuous_integrable_compact
    (((hw_cont.mul hg_cont).comp continuous_fst).mul ((hw_cont.mul hf_cont).comp continuous_snd))
  have hK_eq : (∫ p, K p ∂(ν.prod ν)) =
      ∫ p, ((f1 p + f2 p) - (f3 p + f4 p)) ∂(ν.prod ν) := by
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp [K, f1, f2, f3, f4]; ring
  rw [hK_eq,
    integral_sub (f := fun p => f1 p + f2 p) (g := fun p => f3 p + f4 p) (hf1.add hf2) (hf3.add hf4),
    integral_add (f := f1) (g := f2) hf1 hf2,
    integral_add (f := f3) (g := f4) hf3 hf4] at h0
  dsimp only [f1, f2, f3, f4] at h0
  rw [integral_prod_mul (fun x => w x * (f x * g x)) w,
    integral_prod_mul w (fun x => w x * (f x * g x)),
    integral_prod_mul (fun x => w x * f x) (fun x => w x * g x),
    integral_prod_mul (fun x => w x * g x) (fun x => w x * f x)] at h0
  have hcross : (∫ x, w x * f x ∂ν) * (∫ x, w x * g x ∂ν) ≤
      (∫ x, w x * (f x * g x) ∂ν) * Z := by
    dsimp [Z]; linarith
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hZ_pos hZ_pos) hZ_pos]
  nlinarith

lemma fin_cons_continuous {m : ℕ} :
    Continuous (fun p : I01 × (Fin m → I01) => Fin.cons (α := fun _ => I01) p.1 p.2) :=
  continuous_pi fun j =>
    Fin.cases continuous_fst (fun i => (continuous_apply i).comp continuous_snd) j

lemma fin_cons_mono {m : ℕ} {a b : I01} {x y : Fin m → I01}
    (hab : a ≤ b) (hxy : x ≤ y) :
    (Fin.cons a x : Fin (m + 1) → I01) ≤ Fin.cons b y := by
  intro j
  refine Fin.cases hab (fun i => hxy i) j

lemma fin_cons_sup {m : ℕ} (a b : I01) (x y : Fin m → I01) :
    (Fin.cons a x : Fin (m + 1) → I01) ⊔ Fin.cons b y = Fin.cons (a ⊔ b) (x ⊔ y) := by
  ext j
  refine Fin.cases rfl (fun _ => rfl) j

lemma fin_cons_inf {m : ℕ} (a b : I01) (x y : Fin m → I01) :
    (Fin.cons a x : Fin (m + 1) → I01) ⊓ Fin.cons b y = Fin.cons (a ⊓ b) (x ⊓ y) := by
  ext j
  refine Fin.cases rfl (fun _ => rfl) j

lemma continuous_parametric_integral_compact
    {A B : Type*} [TopologicalSpace A] [CompactSpace A] [FirstCountableTopology A]
    [TopologicalSpace B] [CompactSpace B] [MeasurableSpace B] [OpensMeasurableSpace B]
    (μ : Measure B) [IsFiniteMeasure μ]
    {H : A × B → ℝ} (hH : Continuous H) :
    Continuous (fun a : A => ∫ b, H (a, b) ∂μ) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hH.continuousOn
  exact continuous_of_dominated (F := fun a b => H (a, b))
    (fun a => (hH.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun a => Eventually.of_forall fun b => hC (a, b) (Set.mem_univ _))
    (integrable_const C)
    (Eventually.of_forall fun b => hH.comp (continuous_id.prodMk continuous_const))

/-- **Continuous FKG Association on `Fin m → I01`** for any product probability prior and
continuous strictly positive lattice-supermodular weight `W`. -/
theorem fkg_fin (m : ℕ)
    (ν : Fin m → Measure I01) [∀ i, IsProbabilityMeasure (ν i)]
    (W : (Fin m → I01) → ℝ) (hW_cont : Continuous W) (hW_pos : ∀ x, 0 < W x)
    (hW_super : ∀ x y : Fin m → I01, W x * W y ≤ W (x ⊔ y) * W (x ⊓ y))
    (F G : (Fin m → I01) → ℝ) (hF_cont : Continuous F) (hG_cont : Continuous G)
    (hF_mono : Monotone F) (hG_mono : Monotone G) :
    let μ := Measure.pi ν
    let Z := ∫ x, W x ∂μ
    ((∫ x, W x * F x ∂μ) / Z) * ((∫ x, W x * G x ∂μ) / Z) ≤
      (∫ x, W x * (F x * G x) ∂μ) / Z := by
  induction m with
  | zero =>
    intro μ Z
    let x₀ : Fin 0 → I01 := Fin.elim0
    have hall : ∀ x : Fin 0 → I01, x = x₀ := fun x => Subsingleton.elim x x₀
    have hZ_eq : Z = W x₀ := by
      change ∫ x, W x ∂μ = W x₀
      simp_rw [fun x => congrArg W (hall x), integral_const, probReal_univ, one_smul]
    have hWF : ∫ x, W x * F x ∂μ = W x₀ * F x₀ := by
      simp_rw [fun x => show W x * F x = W x₀ * F x₀ by rw [hall x],
        integral_const, probReal_univ, one_smul]
    have hWG : ∫ x, W x * G x ∂μ = W x₀ * G x₀ := by
      simp_rw [fun x => show W x * G x = W x₀ * G x₀ by rw [hall x],
        integral_const, probReal_univ, one_smul]
    have hWFG : ∫ x, W x * (F x * G x) ∂μ = W x₀ * (F x₀ * G x₀) := by
      simp_rw [fun x => show W x * (F x * G x) = W x₀ * (F x₀ * G x₀) by rw [hall x],
        integral_const, probReal_univ, one_smul]
    have hW0 : W x₀ ≠ 0 := (hW_pos x₀).ne'
    rw [hZ_eq, hWF, hWG, hWFG, mul_div_cancel_left₀ _ hW0, mul_div_cancel_left₀ _ hW0,
      mul_div_cancel_left₀ _ hW0]
  | succ m ih =>
    intro μ Z
    let ν' : Fin m → Measure I01 := fun i => ν i.succ
    let μ' : Measure (Fin m → I01) := Measure.pi ν'
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => I01) 0
    have hmp := measurePreserving_piFinSuccAbove ν 0
    have hν'_eq : (fun j : Fin m => ν (Fin.succAbove 0 j)) = ν' := by
      funext j; simp [ν']
    rw [hν'_eq] at hmp
    have he_symm_eq : ∀ p : I01 × (Fin m → I01), e.symm p = Fin.cons p.1 p.2 := fun p => by
      ext j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp [e, MeasurableEquiv.piFinSuccAbove]
      · simp [e, MeasurableEquiv.piFinSuccAbove]
    have hpush_int : ∀ (H : (Fin (m + 1) → I01) → ℝ), Continuous H →
        ∫ x, H x ∂μ = ∫ a, (∫ x', H (Fin.cons a x') ∂μ') ∂(ν 0) := by
      intro H hH
      have h1 : ∫ x, H x ∂μ = ∫ p, H (e.symm p) ∂((ν 0).prod μ') := by
        rw [← hmp.map_eq, integral_map e.measurable.aemeasurable]
        · refine integral_congr_ae (Eventually.of_forall fun x => by simp)
        · have hce : Continuous e.symm := by
            rw [show (e.symm : I01 × (Fin m → I01) → _) = fun p => Fin.cons p.1 p.2 from
              funext he_symm_eq]
            exact fin_cons_continuous
          exact (hH.comp hce).aestronglyMeasurable
      rw [h1]
      simp_rw [he_symm_eq]
      exact integral_prod _ (continuous_integrable_compact (hH.comp fin_cons_continuous))
    let Z₁ : I01 → ℝ := fun a => ∫ x', W (Fin.cons a x') ∂μ'
    have hZ₁_cont : Continuous Z₁ :=
      continuous_parametric_integral_compact μ' (hW_cont.comp fin_cons_continuous)
    have hZ₁_pos : ∀ a : I01, 0 < Z₁ a := fun a =>
      integral_pos_of_continuous_pos μ'
        (hW_cont.comp (fin_cons_continuous.comp (continuous_const.prodMk continuous_id)))
        (fun x' => hW_pos (Fin.cons a x'))
    have hW_slice_super : ∀ (a : I01) (x' y' : Fin m → I01),
        W (Fin.cons a x') * W (Fin.cons a y') ≤
          W (Fin.cons a (x' ⊔ y')) * W (Fin.cons a (x' ⊓ y')) := by
      intro a x' y'
      have h := hW_super (Fin.cons a x') (Fin.cons a y')
      rwa [fin_cons_sup, fin_cons_inf, sup_idem, inf_idem] at h
    -- Helper establishing continuity and monotonicity of conditional expectation `E_Φ`
    have hcond_mono : ∀ (Φ : (Fin (m + 1) → I01) → ℝ), Continuous Φ → Monotone Φ →
        let EΦ : I01 → ℝ := fun a => (∫ x', W (Fin.cons a x') * Φ (Fin.cons a x') ∂μ') / Z₁ a
        Continuous EΦ ∧ Monotone EΦ := by
      intro Φ hΦ_cont hΦ_mono EΦ
      have hnum_cont : Continuous (fun a : I01 => ∫ x', W (Fin.cons a x') * Φ (Fin.cons a x') ∂μ') :=
        continuous_parametric_integral_compact μ'
          ((hW_cont.mul hΦ_cont).comp fin_cons_continuous)
      refine ⟨hnum_cont.div hZ₁_cont (fun a => (hZ₁_pos a).ne'), ?_⟩
      intro a b hab
      let Wa : (Fin m → I01) → ℝ := fun x' => W (Fin.cons a x')
      let Wb : (Fin m → I01) → ℝ := fun x' => W (Fin.cons b x')
      let R : (Fin m → I01) → ℝ := fun x' => Wb x' / Wa x'
      have hWa_cont : Continuous Wa :=
        hW_cont.comp (fin_cons_continuous.comp (continuous_const.prodMk continuous_id))
      have hWb_cont : Continuous Wb :=
        hW_cont.comp (fin_cons_continuous.comp (continuous_const.prodMk continuous_id))
      have hR_cont : Continuous R := hWb_cont.div hWa_cont (fun x' => (hW_pos _).ne')
      have hR_mono : Monotone R := by
        intro x₁' x₂' hx'
        dsimp [R, Wa, Wb]
        rw [div_le_div_iff₀ (hW_pos _) (hW_pos _)]
        have hsup : Fin.cons (α := fun _ => I01) a x₂' ⊔ Fin.cons (α := fun _ => I01) b x₁' =
            Fin.cons (α := fun _ => I01) b x₂' := by
          rw [fin_cons_sup, sup_eq_right.mpr hab, sup_eq_left.mpr hx']
        have hinf : Fin.cons (α := fun _ => I01) a x₂' ⊓ Fin.cons (α := fun _ => I01) b x₁' =
            Fin.cons (α := fun _ => I01) a x₁' := by
          rw [fin_cons_inf, inf_eq_left.mpr hab, inf_eq_right.mpr hx']
        have h := hW_super (Fin.cons a x₂') (Fin.cons b x₁')
        rw [hsup, hinf] at h
        linarith
      let Φa : (Fin m → I01) → ℝ := fun x' => Φ (Fin.cons a x')
      have hΦa_cont : Continuous Φa :=
        hΦ_cont.comp (fin_cons_continuous.comp (continuous_const.prodMk continuous_id))
      have hΦa_mono : Monotone Φa := fun x₁' x₂' hx' => hΦ_mono (fin_cons_mono le_rfl hx')
      have hih := ih ν' Wa hWa_cont (fun x' => hW_pos _) (hW_slice_super a)
        Φa R hΦa_cont hR_cont hΦa_mono hR_mono
      have hWR : ∀ x', Wa x' * R x' = Wb x' := fun x' =>
        mul_div_cancel₀ _ (hW_pos (Fin.cons a x')).ne'
      have hWΦR : ∀ x', Wa x' * (Φa x' * R x') = Wb x' * Φa x' := fun x' => by
        calc Wa x' * (Φa x' * R x') = (Wa x' * R x') * Φa x' := by ring
          _ = Wb x' * Φa x' := by rw [hWR x']
      dsimp only at hih
      change ((∫ x', Wa x' * Φa x' ∂μ') / Z₁ a) * ((∫ x', Wa x' * R x' ∂μ') / Z₁ a) ≤
        (∫ x', Wa x' * (Φa x' * R x') ∂μ') / Z₁ a at hih
      simp_rw [hWR, hWΦR] at hih
      have hZa_pos : 0 < Z₁ a := hZ₁_pos a
      have hZb_pos : 0 < Z₁ b := hZ₁_pos b
      have hmid : EΦ a ≤ (∫ x', Wb x' * Φa x' ∂μ') / Z₁ b := by
        dsimp [EΦ, Wa, Φa, Wb] at hih ⊢
        have hratio_pos : 0 < Z₁ b / Z₁ a := div_pos hZb_pos hZa_pos
        have h1 : ((∫ x', W (Fin.cons a x') * Φ (Fin.cons a x') ∂μ') / Z₁ a) * (Z₁ b / Z₁ a) ≤
            ((∫ x', W (Fin.cons b x') * Φ (Fin.cons a x') ∂μ') / Z₁ b) * (Z₁ b / Z₁ a) := by
          calc ((∫ x', W (Fin.cons a x') * Φ (Fin.cons a x') ∂μ') / Z₁ a) * (Z₁ b / Z₁ a)
              ≤ (∫ x', W (Fin.cons b x') * Φ (Fin.cons a x') ∂μ') / Z₁ a := hih
            _ = ((∫ x', W (Fin.cons b x') * Φ (Fin.cons a x') ∂μ') / Z₁ b) * (Z₁ b / Z₁ a) := by
                field_simp [hZa_pos.ne', hZb_pos.ne']
        exact le_of_mul_le_mul_right h1 hratio_pos
      refine hmid.trans ?_
      dsimp [EΦ, Wb, Φa]
      refine div_le_div_of_nonneg_right ?_ hZb_pos.le
      refine integral_mono
        (continuous_integrable_compact (hWb_cont.mul hΦa_cont))
        (continuous_integrable_compact (hWb_cont.mul
          (hΦ_cont.comp (fin_cons_continuous.comp (continuous_const.prodMk continuous_id)))))
        fun x' => mul_le_mul_of_nonneg_left
          (hΦ_mono (fin_cons_mono hab le_rfl)) (hW_pos _).le
    let EF : I01 → ℝ := fun a => (∫ x', W (Fin.cons a x') * F (Fin.cons a x') ∂μ') / Z₁ a
    let EG : I01 → ℝ := fun a => (∫ x', W (Fin.cons a x') * G (Fin.cons a x') ∂μ') / Z₁ a
    let EFG : I01 → ℝ := fun a =>
      (∫ x', W (Fin.cons a x') * (F (Fin.cons a x') * G (Fin.cons a x')) ∂μ') / Z₁ a
    obtain ⟨hEF_cont, hEF_mono⟩ := hcond_mono F hF_cont hF_mono
    obtain ⟨hEG_cont, hEG_mono⟩ := hcond_mono G hG_cont hG_mono
    have hZ_eq : Z = ∫ a, Z₁ a ∂(ν 0) := hpush_int W hW_cont
    have hZ_pos : 0 < Z := integral_pos_of_continuous_pos μ hW_cont hW_pos
    have hWF_eq : ∫ x, W x * F x ∂μ = ∫ a, Z₁ a * EF a ∂(ν 0) := by
      rw [hpush_int (fun x => W x * F x) (hW_cont.mul hF_cont)]
      refine integral_congr_ae (Eventually.of_forall fun a => ?_)
      dsimp [EF]; exact (mul_div_cancel₀ _ (hZ₁_pos a).ne').symm
    have hWG_eq : ∫ x, W x * G x ∂μ = ∫ a, Z₁ a * EG a ∂(ν 0) := by
      rw [hpush_int (fun x => W x * G x) (hW_cont.mul hG_cont)]
      refine integral_congr_ae (Eventually.of_forall fun a => ?_)
      dsimp [EG]; exact (mul_div_cancel₀ _ (hZ₁_pos a).ne').symm
    have hWFG_eq : ∫ x, W x * (F x * G x) ∂μ = ∫ a, Z₁ a * EFG a ∂(ν 0) := by
      rw [hpush_int (fun x => W x * (F x * G x)) (hW_cont.mul (hF_cont.mul hG_cont))]
      refine integral_congr_ae (Eventually.of_forall fun a => ?_)
      dsimp [EFG]; exact (mul_div_cancel₀ _ (hZ₁_pos a).ne').symm
    have hslice_le : ∀ a : I01, EF a * EG a ≤ EFG a := fun a =>
      ih ν' (fun x' => W (Fin.cons a x'))
        (hW_cont.comp (fin_cons_continuous.comp (continuous_const.prodMk continuous_id)))
        (fun x' => hW_pos _) (hW_slice_super a)
        (fun x' => F (Fin.cons a x')) (fun x' => G (Fin.cons a x'))
        (hF_cont.comp (fin_cons_continuous.comp (continuous_const.prodMk continuous_id)))
        (hG_cont.comp (fin_cons_continuous.comp (continuous_const.prodMk continuous_id)))
        (fun _ _ h => hF_mono (fin_cons_mono le_rfl h))
        (fun _ _ h => hG_mono (fin_cons_mono le_rfl h))
    have hcheb := chebyshev_weighted_i01 (ν 0) hZ₁_cont hZ₁_pos hEF_cont hEG_cont hEF_mono hEG_mono
    rw [hWF_eq, hWG_eq, hWFG_eq, hZ_eq]
    refine hcheb.trans ?_
    refine div_le_div_of_nonneg_right ?_ (by rw [← hZ_eq]; exact hZ_pos.le)
    have hnum_FG_cont : Continuous (fun a : I01 =>
        ∫ x', W (Fin.cons a x') * (F (Fin.cons a x') * G (Fin.cons a x')) ∂μ') :=
      continuous_parametric_integral_compact μ'
        ((hW_cont.mul (hF_cont.mul hG_cont)).comp fin_cons_continuous)
    have hEFG_cont : Continuous (fun a => Z₁ a * EFG a) :=
      hZ₁_cont.mul (hnum_FG_cont.div hZ₁_cont fun a => (hZ₁_pos a).ne')
    refine integral_mono
      (continuous_integrable_compact (hZ₁_cont.mul (hEF_cont.mul hEG_cont)))
      (continuous_integrable_compact hEFG_cont)
      fun a => mul_le_mul_of_nonneg_left (hslice_le a) (hZ₁_pos a).le

/-- **Continuous FKG Association on `V → I01`** for any `[Fintype V]`. -/
theorem fkg_pi {V : Type*} [Fintype V]
    (ν : V → Measure I01) [∀ v, IsProbabilityMeasure (ν v)]
    (W : (V → I01) → ℝ) (hW_cont : Continuous W) (hW_pos : ∀ x, 0 < W x)
    (hW_super : ∀ x y : V → I01, W x * W y ≤ W (x ⊔ y) * W (x ⊓ y))
    (F G : (V → I01) → ℝ) (hF_cont : Continuous F) (hG_cont : Continuous G)
    (hF_mono : Monotone F) (hG_mono : Monotone G) :
    let μ := Measure.pi ν
    let Z := ∫ x, W x ∂μ
    ((∫ x, W x * F x ∂μ) / Z) * ((∫ x, W x * G x ∂μ) / Z) ≤
      (∫ x, W x * (F x * G x) ∂μ) / Z := by
  intro μ Z
  let m := Fintype.card V
  let idx : V ≃ Fin m := Fintype.equivFin V
  let eFun : (Fin m → I01) → (V → I01) := fun x v => x (idx v)
  have he_cont : Continuous eFun := continuous_pi fun v => continuous_apply (idx v)
  have he_mono : Monotone eFun := fun x y hxy v => hxy (idx v)
  have he_sup : ∀ x y : Fin m → I01, eFun (x ⊔ y) = eFun x ⊔ eFun y := fun _ _ => rfl
  have he_inf : ∀ x y : Fin m → I01, eFun (x ⊓ y) = eFun x ⊓ eFun y := fun _ _ => rfl
  have hmap_e : (Measure.pi (fun i : Fin m => ν (idx.symm i))).map eFun = μ := by
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply he_cont.measurable (MeasurableSet.univ_pi hs)]
    have hpre : eFun ⁻¹' Set.univ.pi s = Set.univ.pi (fun i : Fin m => s (idx.symm i)) := by
      ext x
      simp only [eFun, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
      exact ⟨fun h i => by simpa using h (idx.symm i), fun h v => by simpa using h (idx v)⟩
    rw [hpre, Measure.pi_pi]
    exact idx.symm.prod_comp (fun v => ν v (s v))
  have hpush : ∀ (H : (V → I01) → ℝ), Continuous H →
      ∫ y, H y ∂μ = ∫ x, H (eFun x) ∂(Measure.pi (fun i : Fin m => ν (idx.symm i))) := by
    intro H hH
    rw [← hmap_e, integral_map he_cont.measurable.aemeasurable
      (by rw [hmap_e]; exact hH.aestronglyMeasurable)]
  rw [hpush (fun y => W y * F y) (hW_cont.mul hF_cont),
    hpush (fun y => W y * G y) (hW_cont.mul hG_cont),
    hpush (fun y => W y * (F y * G y)) (hW_cont.mul (hF_cont.mul hG_cont)),
    show Z = _ from hpush W hW_cont]
  exact fkg_fin m (fun i => ν (idx.symm i))
    (fun x => W (eFun x)) (hW_cont.comp he_cont) (fun x => hW_pos (eFun x))
    (fun x y => by simpa [he_sup, he_inf] using hW_super (eFun x) (eFun y))
    (fun x => F (eFun x)) (fun x => G (eFun x))
    (hF_cont.comp he_cont) (hG_cont.comp he_cont)
    (hF_mono.comp he_mono) (hG_mono.comp he_mono)

/-- FKG ratio comparison 1: if `F` is continuous **antitone**, `W_P` is lattice-supermodular,
and `W_Q / W_P` is **monotone**, then `E_Q[F] ≤ E_P[F]`. -/
lemma fkg_ratio_antitone_monotone {V : Type*} [Fintype V]
    (ν : V → Measure I01) [∀ v, IsProbabilityMeasure (ν v)]
    (WP WQ : (V → I01) → ℝ)
    (hWP_cont : Continuous WP) (hWP_pos : ∀ x, 0 < WP x)
    (hWP_super : ∀ x y : V → I01, WP x * WP y ≤ WP (x ⊔ y) * WP (x ⊓ y))
    (hWQ_cont : Continuous WQ) (hWQ_pos : ∀ x, 0 < WQ x)
    (hratio_mono : Monotone (fun x => WQ x / WP x))
    (F : (V → I01) → ℝ) (hF_cont : Continuous F) (hF_anti : Antitone F) :
    let μ := Measure.pi ν
    (∫ x, WQ x * F x ∂μ) / (∫ x, WQ x ∂μ) ≤ (∫ x, WP x * F x ∂μ) / (∫ x, WP x ∂μ) := by
  intro μ
  set ZP := ∫ x, WP x ∂μ
  set ZQ := ∫ x, WQ x ∂μ
  have hZP : 0 < ZP := integral_pos_of_continuous_pos μ hWP_cont hWP_pos
  have hZQ : 0 < ZQ := integral_pos_of_continuous_pos μ hWQ_cont hWQ_pos
  let R : (V → I01) → ℝ := fun x => WQ x / WP x
  have hR_cont : Continuous R := hWQ_cont.div hWP_cont (fun x => (hWP_pos x).ne')
  have hnegF_mono : Monotone (fun x => -F x) := fun _ _ h => neg_le_neg (hF_anti h)
  have hfkg := fkg_pi ν WP hWP_cont hWP_pos hWP_super
    (fun x => -F x) R hF_cont.neg hR_cont hnegF_mono hratio_mono
  dsimp only at hfkg
  have h1 : (∫ x, WP x * (-F x) ∂μ) = -(∫ x, WP x * F x ∂μ) := by
    simp_rw [mul_neg]; exact integral_neg _
  have h2 : (∫ x, WP x * R x ∂μ) = ZQ := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    exact mul_div_cancel₀ _ (hWP_pos x).ne'
  have h3 : (∫ x, WP x * (-F x * R x) ∂μ) = -(∫ x, WQ x * F x ∂μ) := by
    have heq : ∀ x, WP x * (-F x * R x) = -(WQ x * F x) := fun x => by
      have := mul_div_cancel₀ (WQ x) (hWP_pos x).ne'
      dsimp [R]; linarith [show WP x * (-F x * (WQ x / WP x)) = -(WP x * (WQ x / WP x)) * F x by ring,
        congrArg (· * F x) this]
    simp_rw [heq]; exact integral_neg _
  change ((∫ x, WP x * (-F x) ∂μ) / ZP) * ((∫ x, WP x * R x ∂μ) / ZP) ≤
    (∫ x, WP x * (-F x * R x) ∂μ) / ZP at hfkg
  rw [h1, h2, h3] at hfkg
  have hmul : (-(∫ x, WP x * F x ∂μ) / ZP) * (ZQ / ZP) ≤
      (-(∫ x, WQ x * F x ∂μ) / ZQ) * (ZQ / ZP) := by
    calc (-(∫ x, WP x * F x ∂μ) / ZP) * (ZQ / ZP)
        ≤ -(∫ x, WQ x * F x ∂μ) / ZP := hfkg
      _ = (-(∫ x, WQ x * F x ∂μ) / ZQ) * (ZQ / ZP) := by
          field_simp [hZP.ne', hZQ.ne']
  have hle := le_of_mul_le_mul_right hmul (div_pos hZQ hZP)
  rw [neg_div, neg_div] at hle
  linarith

/-- FKG ratio comparison 2: if `F` is continuous **antitone**, `W_P` is lattice-supermodular,
and `W_R / W_P` is **antitone**, then `E_P[F] ≤ E_R[F]`. -/
lemma fkg_ratio_antitone_antitone {V : Type*} [Fintype V]
    (ν : V → Measure I01) [∀ v, IsProbabilityMeasure (ν v)]
    (WP WR : (V → I01) → ℝ)
    (hWP_cont : Continuous WP) (hWP_pos : ∀ x, 0 < WP x)
    (hWP_super : ∀ x y : V → I01, WP x * WP y ≤ WP (x ⊔ y) * WP (x ⊓ y))
    (hWR_cont : Continuous WR) (hWR_pos : ∀ x, 0 < WR x)
    (hratio_anti : Antitone (fun x => WR x / WP x))
    (F : (V → I01) → ℝ) (hF_cont : Continuous F) (hF_anti : Antitone F) :
    let μ := Measure.pi ν
    (∫ x, WP x * F x ∂μ) / (∫ x, WP x ∂μ) ≤ (∫ x, WR x * F x ∂μ) / (∫ x, WR x ∂μ) := by
  intro μ
  set ZP := ∫ x, WP x ∂μ
  set ZR := ∫ x, WR x ∂μ
  have hZP : 0 < ZP := integral_pos_of_continuous_pos μ hWP_cont hWP_pos
  have hZR : 0 < ZR := integral_pos_of_continuous_pos μ hWR_cont hWR_pos
  let R : (V → I01) → ℝ := fun x => WR x / WP x
  have hR_cont : Continuous R := hWR_cont.div hWP_cont (fun x => (hWP_pos x).ne')
  have hnegF_mono : Monotone (fun x => -F x) := fun _ _ h => neg_le_neg (hF_anti h)
  have hnegR_mono : Monotone (fun x => -R x) := fun _ _ h => neg_le_neg (hratio_anti h)
  have hfkg := fkg_pi ν WP hWP_cont hWP_pos hWP_super
    (fun x => -F x) (fun x => -R x) hF_cont.neg hR_cont.neg hnegF_mono hnegR_mono
  dsimp only at hfkg
  have h1 : (∫ x, WP x * (-F x) ∂μ) = -(∫ x, WP x * F x ∂μ) := by
    simp_rw [mul_neg]; exact integral_neg _
  have h2 : (∫ x, WP x * (-R x) ∂μ) = -ZR := by
    have heq : ∀ x, WP x * (-R x) = -WR x := fun x => by
      dsimp [R]; rw [mul_neg, mul_div_cancel₀ _ (hWP_pos x).ne']
    simp_rw [heq]; exact integral_neg _
  have h3 : (∫ x, WP x * (-F x * -R x) ∂μ) = ∫ x, WR x * F x ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have := mul_div_cancel₀ (WR x) (hWP_pos x).ne'
    dsimp [R]
    calc WP x * (-F x * -(WR x / WP x)) = (WP x * (WR x / WP x)) * F x := by ring
      _ = WR x * F x := by rw [this]
  change ((∫ x, WP x * (-F x) ∂μ) / ZP) * ((∫ x, WP x * (-R x) ∂μ) / ZP) ≤
    (∫ x, WP x * (-F x * -R x) ∂μ) / ZP at hfkg
  rw [h1, h2, h3] at hfkg
  have hmul : ((∫ x, WP x * F x ∂μ) / ZP) * (ZR / ZP) ≤
      ((∫ x, WR x * F x ∂μ) / ZR) * (ZR / ZP) := by
    have hneg_neg : (-(∫ x, WP x * F x ∂μ) / ZP) * (-ZR / ZP) =
        ((∫ x, WP x * F x ∂μ) / ZP) * (ZR / ZP) := by ring
    rw [← hneg_neg]
    refine hfkg.trans_eq ?_
    field_simp [hZP.ne', hZR.ne']
  exact le_of_mul_le_mul_right hmul (div_pos hZR hZP)

/-! ### Calculus-to-lattice monotonicity and supermodularity criteria via affine interior shrink -/

/-- Coercion from `V → I01` to `V → ℝ`. -/
def coePi {V : Type*} (x : V → I01) : V → ℝ := fun v => (x v : ℝ)

lemma continuous_coePi {V : Type*} : Continuous (coePi (V := V)) :=
  continuous_pi fun v => continuous_subtype_val.comp (continuous_apply v)

def shrinkI01 (m : ℕ) (r : I01) : I01 :=
  let t : ℝ := 1 / ((m : ℝ) + 3)
  ⟨(1 - 2 * t) * (r : ℝ) + t, by
    have ht_pos : 0 < t := by dsimp [t]; positivity
    have ht_lt : 2 * t < 1 := by
      dsimp [t]; rw [mul_one_div, div_lt_one (by positivity)]; linarith
    have hr0 := r.2.1
    have hr1 := r.2.2
    constructor
    · nlinarith
    · nlinarith⟩

lemma shrinkI01_open (m : ℕ) (r : I01) :
    0 < (shrinkI01 m r : ℝ) ∧ (shrinkI01 m r : ℝ) < 1 := by
  set t : ℝ := 1 / ((m : ℝ) + 3)
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have ht_lt : 2 * t < 1 := by
    dsimp [t]; rw [mul_one_div, div_lt_one (by positivity)]; linarith
  have hr0 := r.2.1
  have hr1 := r.2.2
  change 0 < (1 - 2 * t) * (r : ℝ) + t ∧ (1 - 2 * t) * (r : ℝ) + t < 1
  exact ⟨by nlinarith, by nlinarith⟩

lemma shrinkI01_mono (m : ℕ) : Monotone (shrinkI01 m) := by
  intro a b hab
  set t : ℝ := 1 / ((m : ℝ) + 3)
  have ht_lt : 2 * t < 1 := by
    dsimp [t]; rw [mul_one_div, div_lt_one (by positivity)]; linarith
  change (1 - 2 * t) * (a : ℝ) + t ≤ (1 - 2 * t) * (b : ℝ) + t
  have hab' : (a : ℝ) ≤ (b : ℝ) := hab
  nlinarith

lemma shrinkI01_sup (m : ℕ) (a b : I01) :
    shrinkI01 m (a ⊔ b) = shrinkI01 m a ⊔ shrinkI01 m b :=
  (shrinkI01_mono m).map_sup a b

lemma shrinkI01_inf (m : ℕ) (a b : I01) :
    shrinkI01 m (a ⊓ b) = shrinkI01 m a ⊓ shrinkI01 m b :=
  (shrinkI01_mono m).map_inf a b

lemma tendsto_shrinkPi {V : Type*} (x : V → I01) :
    Tendsto (fun m : ℕ => fun v : V => shrinkI01 m (x v)) atTop (𝓝 x) := by
  rw [tendsto_pi_nhds]
  intro v
  rw [tendsto_subtype_rng]
  change Tendsto (fun m : ℕ => (1 - 2 * (1 / ((m : ℝ) + 3))) * (x v : ℝ) + 1 / ((m : ℝ) + 3))
    atTop (𝓝 (x v : ℝ))
  have ht0 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 3)) atTop (𝓝 (0 : ℝ)) := by
    have h1 : Tendsto (fun m : ℕ => (m : ℝ) + 3) atTop atTop :=
      Filter.tendsto_atTop_mono (fun m : ℕ => by linarith) tendsto_natCast_atTop_atTop
    exact (tendsto_const_nhds (x := (1 : ℝ))).div_atTop h1
  have hlim :=
    (((tendsto_const_nhds (x := (1 : ℝ))).sub (ht0.const_mul 2)).mul
      (tendsto_const_nhds (x := (x v : ℝ)))).add ht0
  simpa using hlim

lemma sum_range_telescope_real (f : ℕ → ℝ) (N : ℕ) :
    (∑ k ∈ Finset.range N, (f (k + 1) - f k)) = f N - f 0 := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; ring

/-- If `L : (V → ℝ) → ℝ` is continuous on `[0, 1]^V` and has nonnegative partial derivatives on
`(0, 1)^V`, then `x ↦ L (coePi x)` is `Monotone` on `V → I01`. -/
lemma monotone_on_i01_pi_of_deriv_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (L : (V → ℝ) → ℝ)
    (hL_cont : Continuous (fun x : V → I01 => L (coePi x)))
    (hL_deriv : ∀ (r : V → ℝ), (∀ v, 0 < r v ∧ r v < 1) → ∀ i : V,
      ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt (fun s => L (Function.update r i s)) d (r i)) :
    Monotone (fun x : V → I01 => L (coePi x)) := by
  have hopen_mono : ∀ x y : V → ℝ,
      (∀ v, 0 < x v ∧ x v < 1) → (∀ v, 0 < y v ∧ y v < 1) → (∀ v, x v ≤ y v) →
      L x ≤ L y := by
    intro x y hx hy hxy
    let N := Fintype.card V
    let idx : V ≃ Fin N := Fintype.equivFin V
    let q (k : ℕ) (v : V) : ℝ := if (idx v).val < k then y v else x v
    have hq_open : ∀ (k : ℕ) (v : V), 0 < q k v ∧ q k v < 1 := by
      intro k v; dsimp [q]; split_ifs <;> [exact hy v; exact hx v]
    have hq0 : q 0 = x := by ext v; simp [q]
    have hqN : q N = y := by ext v; simp [q, (idx v).isLt]
    have hstep : ∀ k : ℕ, (hk : k < N) → L (q k) ≤ L (q (k + 1)) := by
      intro k hk
      let v₀ : V := idx.symm ⟨k, hk⟩
      have hv₀_idx : (idx v₀).val = k := by simp [v₀]
      have hqk_eq : Function.update (q k) v₀ (x v₀) = q k := by
        ext v
        by_cases hv : v = v₀
        · subst hv; simp [q, hv₀_idx]
        · simp [Function.update_of_ne hv]
      have hqk1_eq : Function.update (q k) v₀ (y v₀) = q (k + 1) := by
        ext v
        by_cases hv : v = v₀
        · subst hv; simp [q, hv₀_idx]
        · rw [Function.update_of_ne hv]
          have hne : (idx v).val ≠ k := fun heq => hv (idx.injective (Fin.ext (heq.trans hv₀_idx.symm)))
          have hiff : ((idx v).val < k + 1) ↔ ((idx v).val < k) := by omega
          simp [q, hiff]
      have hdiff_s : ∀ s ∈ Set.Icc (x v₀) (y v₀),
          ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt (fun u => L (Function.update (q k) v₀ u)) d s := by
        intro s hs
        have hs01 : 0 < s ∧ s < 1 :=
          ⟨lt_of_lt_of_le (hx v₀).1 hs.1, lt_of_le_of_lt hs.2 (hy v₀).2⟩
        have hr_open : ∀ v : V, 0 < Function.update (q k) v₀ s v ∧ Function.update (q k) v₀ s v < 1 := by
          intro v; by_cases hv : v = v₀
          · subst hv; simpa using hs01
          · simpa [Function.update_of_ne hv] using hq_open k v
        obtain ⟨d, hd_nn, hd⟩ := hL_deriv (Function.update (q k) v₀ s) hr_open v₀
        simp only [Function.update_idem, Function.update_self] at hd
        exact ⟨d, hd_nn, hd⟩
      have hmono_1d : MonotoneOn (fun u => L (Function.update (q k) v₀ u)) (Set.Icc (x v₀) (y v₀)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        · intro s hs; obtain ⟨d, _, hd⟩ := hdiff_s s hs; exact hd.continuousAt.continuousWithinAt
        · intro s hs; obtain ⟨d, _, hd⟩ := hdiff_s s (interior_subset hs); exact hd.differentiableAt.differentiableWithinAt
        · intro s hs; obtain ⟨d, hd_nn, hd⟩ := hdiff_s s (interior_subset hs); rw [hd.deriv]; exact hd_nn
      have h1 := hmono_1d (Set.left_mem_Icc.mpr (hxy v₀)) (Set.right_mem_Icc.mpr (hxy v₀)) (hxy v₀)
      dsimp only at h1
      rwa [hqk_eq, hqk1_eq] at h1
    have hsum : 0 ≤ ∑ k ∈ Finset.range N, (L (q (k + 1)) - L (q k)) :=
      Finset.sum_nonneg fun k hk => sub_nonneg.mpr (hstep k (Finset.mem_range.mp hk))
    rw [sum_range_telescope_real (fun k => L (q k)) N, hq0, hqN] at hsum
    linarith
  intro x y hxy
  have hle_m : ∀ m : ℕ,
      L (coePi (fun v => shrinkI01 m (x v))) ≤ L (coePi (fun v => shrinkI01 m (y v))) := by
    intro m
    exact hopen_mono _ _ (fun v => shrinkI01_open m (x v)) (fun v => shrinkI01_open m (y v))
      (fun v => shrinkI01_mono m (hxy v))
  exact le_of_tendsto_of_tendsto
    (hL_cont.tendsto x |>.comp (tendsto_shrinkPi x))
    (hL_cont.tendsto y |>.comp (tendsto_shrinkPi y))
    (Eventually.of_forall hle_m)

/-- Antitone version: nonpositive partial derivatives on `(0, 1)^V` imply `Antitone` on `V → I01`. -/
lemma antitone_on_i01_pi_of_deriv_nonpos {V : Type*} [Fintype V] [DecidableEq V]
    (L : (V → ℝ) → ℝ)
    (hL_cont : Continuous (fun x : V → I01 => L (coePi x)))
    (hL_deriv : ∀ (r : V → ℝ), (∀ v, 0 < r v ∧ r v < 1) → ∀ i : V,
      ∃ d : ℝ, d ≤ 0 ∧ HasDerivAt (fun s => L (Function.update r i s)) d (r i)) :
    Antitone (fun x : V → I01 => L (coePi x)) := by
  have hmono : Monotone (fun x : V → I01 => -L (coePi x)) := by
    refine monotone_on_i01_pi_of_deriv_nonneg (fun r => -L r) hL_cont.neg ?_
    intro r hr i
    obtain ⟨d, hd_np, hd⟩ := hL_deriv r hr i
    exact ⟨-d, neg_nonneg.mpr hd_np, hd.neg⟩
  intro x y hxy
  have := hmono hxy
  dsimp only at this
  linarith

/-- Generic double 1D MVT + 2D grid telescoping: if `L : (V → ℝ) → ℝ` is continuous on `[0, 1]^V`,
coordinatewise differentiable on `(0, 1)^V`, and has `0 ≤ mixedPartialDerivAt L i j r` for all
`i ≠ j` on `(0, 1)^V`, then `W x = exp (L (coePi x))` is lattice-supermodular on `V → I01`. -/
lemma supermodular_exp_on_i01_pi_of_mixedDeriv_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (L : (V → ℝ) → ℝ)
    (hL_cont : Continuous (fun x : V → I01 => L (coePi x)))
    (hL_coord : ∀ (r : V → ℝ), (∀ v, 0 < r v ∧ r v < 1) → ∀ j : V,
      DifferentiableAt ℝ (fun s => L (Function.update r j s)) (r j))
    (hL_mixed_diff : ∀ (r : V → ℝ), (∀ v, 0 < r v ∧ r v < 1) → ∀ i j : V, i ≠ j →
      DifferentiableAt ℝ (fun s => partialDerivAt L j (Function.update r i s)) (r i))
    (hL_mixed_nn : ∀ (r : V → ℝ), (∀ v, 0 < r v ∧ r v < 1) → ∀ i j : V, i ≠ j →
      0 ≤ mixedPartialDerivAt L i j r) :
    ∀ x y : V → I01,
      Real.exp (L (coePi x)) * Real.exp (L (coePi y)) ≤
        Real.exp (L (coePi (x ⊔ y))) * Real.exp (L (coePi (x ⊓ y))) := by
  have hrect : ∀ (Rmin Rmax r₀ : V → ℝ),
      (∀ w, 0 < Rmin w) → (∀ w, Rmax w < 1) →
      (∀ w, Rmin w ≤ r₀ w ∧ r₀ w ≤ Rmax w) →
      ∀ (i j : V), i ≠ j → ∀ (ai bj : ℝ), 0 < ai → 0 < bj →
      r₀ i + ai ≤ Rmax i → r₀ j + bj ≤ Rmax j →
      0 ≤ L (Function.update (Function.update r₀ i (r₀ i + ai)) j (r₀ j + bj)) -
        L (Function.update r₀ j (r₀ j + bj)) -
        (L (Function.update r₀ i (r₀ i + ai)) - L r₀) := by
    intro Rmin Rmax r₀ hRmin hRmax hr₀ i j hij ai bj hai hbj hai_ub hbj_ub
    let rA := Function.update r₀ i (r₀ i + ai)
    have hrA_bounds : ∀ w : V, Rmin w ≤ rA w ∧ rA w ≤ Rmax w := fun w => by
      by_cases hwi : w = i
      · subst hwi; simp only [rA, Function.update_self]; exact ⟨by linarith [(hr₀ w).1], hai_ub⟩
      · simpa [rA, Function.update_of_ne hwi] using hr₀ w
    have hin_open : ∀ r' : V → ℝ, (∀ w, Rmin w ≤ r' w ∧ r' w ≤ Rmax w) →
        ∀ w, 0 < r' w ∧ r' w < 1 := fun r' hr' w =>
      ⟨lt_of_lt_of_le (hRmin w) (hr' w).1, lt_of_le_of_lt (hr' w).2 (hRmax w)⟩
    let ψ (t : ℝ) : ℝ := L (Function.update rA j t) - L (Function.update r₀ j t)
    let ψ' (t : ℝ) : ℝ :=
      partialDerivAt L j (Function.update rA j t) - partialDerivAt L j (Function.update r₀ j t)
    have hupd_open : ∀ {r' : V → ℝ}, (∀ w, 0 < r' w ∧ r' w < 1) → ∀ (k : V) {u : ℝ},
        0 < u → u < 1 → ∀ w, 0 < Function.update r' k u w ∧ Function.update r' k u w < 1 := by
      intro r' hr' k u hu0 hu1 w
      by_cases hwk : w = k
      · subst hwk; simpa using ⟨hu0, hu1⟩
      · simpa [Function.update_of_ne hwk] using hr' w
    have hψ_deriv : ∀ t ∈ Set.Icc (r₀ j) (r₀ j + bj), HasDerivAt ψ (ψ' t) t := by
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le (hRmin j) (le_trans (hr₀ j).1 ht.1)
      have ht1 : t < 1 := lt_of_le_of_lt (le_trans ht.2 hbj_ub) (hRmax j)
      have hd1 : HasDerivAt (fun u => L (Function.update rA j u))
          (partialDerivAt L j (Function.update rA j t)) t := by
        have hd := (hL_coord (Function.update rA j t)
          (hupd_open (hin_open rA hrA_bounds) j ht0 ht1) j).hasDerivAt
        simpa only [partialDerivAt, Function.update_idem, Function.update_self] using hd
      have hd0 : HasDerivAt (fun u => L (Function.update r₀ j u))
          (partialDerivAt L j (Function.update r₀ j t)) t := by
        have hd := (hL_coord (Function.update r₀ j t)
          (hupd_open (hin_open r₀ hr₀) j ht0 ht1) j).hasDerivAt
        simpa only [partialDerivAt, Function.update_idem, Function.update_self] using hd
      exact hd1.fun_sub hd0
    obtain ⟨t_star, ht_star, hslope_t⟩ := exists_hasDerivAt_eq_slope ψ ψ'
      (by linarith : r₀ j < r₀ j + bj)
      (fun t ht => (hψ_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => hψ_deriv t ⟨ht.1.le, ht.2.le⟩)
    let r₁ := Function.update r₀ j t_star
    have hr₁_bounds : ∀ w : V, Rmin w ≤ r₁ w ∧ r₁ w ≤ Rmax w := fun w => by
      by_cases hwj : w = j
      · subst hwj; simp only [r₁, Function.update_self]
        exact ⟨le_trans (hr₀ w).1 ht_star.1.le, le_trans ht_star.2.le hbj_ub⟩
      · simpa [r₁, Function.update_of_ne hwj] using hr₀ w
    have hr₁_i : r₁ i = r₀ i := Function.update_of_ne hij t_star r₀
    have hupdate_comm : Function.update rA j t_star = Function.update r₁ i (r₁ i + ai) := by
      rw [hr₁_i]; exact Function.update_comm hij (r₀ i + ai) t_star r₀
    let η (s : ℝ) : ℝ := partialDerivAt L j (Function.update r₁ i s)
    let η' (s : ℝ) : ℝ := mixedPartialDerivAt L i j (Function.update r₁ i s)
    have hη_deriv : ∀ s ∈ Set.Icc (r₁ i) (r₁ i + ai), HasDerivAt η (η' s) s := by
      intro s hs
      have hs0 : 0 < s := lt_of_lt_of_le (hRmin i) (le_trans (hr₁_bounds i).1 hs.1)
      have hs1 : s < 1 := by
        rw [hr₁_i] at hs; exact lt_of_le_of_lt (le_trans hs.2 hai_ub) (hRmax i)
      have hd := (hL_mixed_diff (Function.update r₁ i s)
        (hupd_open (hin_open r₁ hr₁_bounds) i hs0 hs1) i j hij).hasDerivAt
      simpa only [η, η', mixedPartialDerivAt, partialDerivAt, Function.update_idem,
        Function.update_self] using hd
    obtain ⟨s_star, hs_star, hslope_s⟩ := exists_hasDerivAt_eq_slope η η'
      (by linarith : r₁ i < r₁ i + ai)
      (fun s hs => (hη_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs => hη_deriv s ⟨hs.1.le, hs.2.le⟩)
    let r₂ := Function.update r₁ i s_star
    have hr₂_open : ∀ w : V, 0 < r₂ w ∧ r₂ w < 1 := by
      refine hin_open r₂ fun w => ?_
      by_cases hwi : w = i
      · subst hwi; simp only [r₂, Function.update_self]
        have hub : s_star < r₀ w + ai := by rw [← hr₁_i]; exact hs_star.2
        exact ⟨le_trans (hr₁_bounds w).1 hs_star.1.le, le_trans hub.le hai_ub⟩
      · simpa [r₂, Function.update_of_ne hwi] using hr₁_bounds w
    have hψ_diff : ψ (r₀ j + bj) - ψ (r₀ j) =
        L (Function.update (Function.update r₀ i (r₀ i + ai)) j (r₀ j + bj)) -
          L (Function.update r₀ j (r₀ j + bj)) -
          (L (Function.update r₀ i (r₀ i + ai)) - L r₀) := by
      dsimp [ψ, rA]
      have hrAj : Function.update r₀ i (r₀ i + ai) j = r₀ j :=
        Function.update_of_ne hij.symm (r₀ i + ai) r₀
      have h1 : Function.update (Function.update r₀ i (r₀ i + ai)) j (r₀ j) =
          Function.update r₀ i (r₀ i + ai) := by rw [← hrAj, Function.update_eq_self]
      rw [h1, Function.update_eq_self j r₀]
    have hη_diff : η (r₁ i + ai) - η (r₁ i) = ψ' t_star := by
      dsimp [η, ψ', r₁]; rw [hupdate_comm, Function.update_eq_self i r₁]
    have ht_eq : ψ (r₀ j + bj) - ψ (r₀ j) = bj * ψ' t_star := by
      have h := (eq_div_iff (by linarith : (r₀ j + bj) - r₀ j ≠ 0)).mp hslope_t; linarith
    have hs_eq : η (r₁ i + ai) - η (r₁ i) = ai * η' s_star := by
      have h := (eq_div_iff (by linarith : (r₁ i + ai) - r₁ i ≠ 0)).mp hslope_s; linarith
    have hval : L (Function.update (Function.update r₀ i (r₀ i + ai)) j (r₀ j + bj)) -
        L (Function.update r₀ j (r₀ j + bj)) -
        (L (Function.update r₀ i (r₀ i + ai)) - L r₀) =
        ai * bj * mixedPartialDerivAt L i j r₂ := by
      rw [← hψ_diff, ht_eq, ← hη_diff, hs_eq]; dsimp [η', r₂]; ring
    rw [hval]
    exact mul_nonneg (mul_nonneg hai.le hbj.le) (hL_mixed_nn r₂ hr₂_open i j hij)
  have hopen_super : ∀ R T : V → ℝ,
      (∀ v, 0 < R v ∧ R v < 1) → (∀ v, 0 < T v ∧ T v < 1) →
      L R + L T ≤ L (fun v => max (R v) (T v)) + L (fun v => min (R v) (T v)) := by
    intro R T hR hT
    let Rmax : V → ℝ := fun v => max (R v) (T v)
    let Rmin : V → ℝ := fun v => min (R v) (T v)
    let A (v : V) : ℝ := max (R v - T v) 0
    let B (v : V) : ℝ := max (T v - R v) 0
    have hA_nn : ∀ v, 0 ≤ A v := fun _ => le_max_right _ _
    have hB_nn : ∀ v, 0 ≤ B v := fun _ => le_max_right _ _
    have hRmin_pos : ∀ v, 0 < Rmin v := fun v => lt_min (hR v).1 (hT v).1
    have hRmax_lt : ∀ v, Rmax v < 1 := fun v => max_lt (hR v).2 (hT v).2
    have hRmin_A : ∀ v, Rmin v + A v = R v := fun v => by
      simp only [Rmin, A, min_def, max_def]; split_ifs <;> linarith
    have hRmin_B : ∀ v, Rmin v + B v = T v := fun v => by
      simp only [Rmin, B, min_def, max_def]; split_ifs <;> linarith
    have hRmin_AB : ∀ v, Rmin v + A v + B v = Rmax v := fun v => by
      simp only [Rmin, Rmax, A, B, min_def, max_def]; split_ifs <;> linarith
    have hAB_disj : ∀ v, A v = 0 ∨ B v = 0 := fun v => by
      by_cases hle : R v ≤ T v
      · exact Or.inl (max_eq_right (by linarith))
      · exact Or.inr (max_eq_right (by linarith))
    let N := Fintype.card V
    let idx : V ≃ Fin N := Fintype.equivFin V
    let q (k l : ℕ) (w : V) : ℝ :=
      Rmin w + (if (idx w).val < k then A w else 0) + (if (idx w).val < l then B w else 0)
    have hq_bounds : ∀ (k l : ℕ) (w : V), Rmin w ≤ q k l w ∧ q k l w ≤ Rmax w := by
      intro k l w
      have h1 : 0 ≤ (if (idx w).val < k then A w else 0) := by split_ifs <;> [exact hA_nn w; exact le_rfl]
      have h2 : 0 ≤ (if (idx w).val < l then B w else 0) := by split_ifs <;> [exact hB_nn w; exact le_rfl]
      have h3 : (if (idx w).val < k then A w else 0) ≤ A w := by split_ifs <;> [exact le_rfl; exact hA_nn w]
      have h4 : (if (idx w).val < l then B w else 0) ≤ B w := by split_ifs <;> [exact le_rfl; exact hB_nn w]
      dsimp [q]; exact ⟨by linarith, by linarith [hRmin_AB w]⟩
    have hq00 : q 0 0 = Rmin := by ext w; simp [q]
    have hqN0 : q N 0 = R := by ext w; simp [q, (idx w).isLt, hRmin_A w]
    have hq0N : q 0 N = T := by ext w; simp [q, (idx w).isLt, hRmin_B w]
    have hqNN : q N N = Rmax := by ext w; simp [q, (idx w).isLt, hRmin_AB w]
    let Δ_nat (k l : ℕ) : ℝ :=
      L (q (k + 1) (l + 1)) - L (q (k + 1) l) - (L (q k (l + 1)) - L (q k l))
    have htelescope : (∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N, Δ_nat k l) =
        L Rmax + L Rmin - L R - L T := by
      have hinner : ∀ k : ℕ, (∑ l ∈ Finset.range N, Δ_nat k l) =
          (L (q (k + 1) N) - L (q (k + 1) 0)) - (L (q k N) - L (q k 0)) := by
        intro k
        have heq : (∑ l ∈ Finset.range N, Δ_nat k l) =
            ∑ l ∈ Finset.range N,
              ((L (q (k + 1) (l + 1)) - L (q k (l + 1))) - (L (q (k + 1) l) - L (q k l))) :=
          Finset.sum_congr rfl fun l _ => by dsimp [Δ_nat]; ring
        rw [heq, sum_range_telescope_real (fun l => L (q (k + 1) l) - L (q k l)) N]; ring
      simp_rw [hinner]
      rw [sum_range_telescope_real (fun k => L (q k N) - L (q k 0)) N, hq00, hqN0, hq0N, hqNN]; ring
    have hΔ_nn : ∀ k ∈ Finset.range N, ∀ l ∈ Finset.range N, 0 ≤ Δ_nat k l := by
      intro k hk l hl
      let x : V := idx.symm ⟨k, Finset.mem_range.mp hk⟩
      let y : V := idx.symm ⟨l, Finset.mem_range.mp hl⟩
      have hx_val : (idx x).val = k := by simp [x]
      have hy_val : (idx y).val = l := by simp [y]
      have hA0 : A x = 0 → Δ_nat k l = 0 := by
        intro hAx
        have hqk : ∀ m : ℕ, q (k + 1) m = q k m := fun m => by
          ext w
          by_cases hwx : w = x
          · subst hwx; simp [q, hAx]
          · have hne : (idx w).val ≠ k := fun heq => hwx (idx.injective (Fin.ext (heq.trans hx_val.symm)))
            have hiff : ((idx w).val < k + 1) ↔ ((idx w).val < k) := by omega
            simp [q, hiff]
        dsimp [Δ_nat]; rw [hqk (l + 1), hqk l]; ring
      have hB0 : B y = 0 → Δ_nat k l = 0 := by
        intro hBy
        have hql : ∀ m : ℕ, q m (l + 1) = q m l := fun m => by
          ext w
          by_cases hwy : w = y
          · subst hwy; simp [q, hBy]
          · have hne : (idx w).val ≠ l := fun heq => hwy (idx.injective (Fin.ext (heq.trans hy_val.symm)))
            have hiff : ((idx w).val < l + 1) ↔ ((idx w).val < l) := by omega
            simp [q, hiff]
        dsimp [Δ_nat]; rw [hql (k + 1), hql k]; ring
      by_cases hxy : x = y
      · rcases hAB_disj x with hAx | hBx
        · rw [hA0 hAx]
        · rw [hB0 (hxy ▸ hBx)]
      · by_cases hAx0 : A x = 0
        · rw [hA0 hAx0]
        · by_cases hBy0 : B y = 0
          · rw [hB0 hBy0]
          · have hAx_pos : 0 < A x := lt_of_le_of_ne (hA_nn x) (Ne.symm hAx0)
            have hBy_pos : 0 < B y := lt_of_le_of_ne (hB_nn y) (Ne.symm hBy0)
            have hBx0 : B x = 0 := (hAB_disj x).resolve_left hAx0
            have hAy0 : A y = 0 := (hAB_disj y).resolve_right hBy0
            let r₀ := q k l
            have hr₀_x : r₀ x = Rmin x := by dsimp [r₀, q]; simp [hx_val, hBx0]
            have hr₀_y : r₀ y = Rmin y := by dsimp [r₀, q]; simp [hy_val, hAy0]
            have hq_k1_l : q (k + 1) l = Function.update r₀ x (r₀ x + A x) := by
              ext w; by_cases hwx : w = x
              · subst hwx; rw [Function.update_self, hr₀_x]; dsimp [q]; simp [hx_val, hBx0]
              · rw [Function.update_of_ne hwx]
                have hne : (idx w).val ≠ k := fun heq => hwx (idx.injective (Fin.ext (heq.trans hx_val.symm)))
                have hiff : ((idx w).val < k + 1) ↔ ((idx w).val < k) := by omega
                dsimp [r₀, q]; simp [hiff]
            have hq_k_l1 : q k (l + 1) = Function.update r₀ y (r₀ y + B y) := by
              ext w; by_cases hwy : w = y
              · subst hwy; rw [Function.update_self, hr₀_y]; dsimp [q]; simp [hy_val, hAy0]
              · rw [Function.update_of_ne hwy]
                have hne : (idx w).val ≠ l := fun heq => hwy (idx.injective (Fin.ext (heq.trans hy_val.symm)))
                have hiff : ((idx w).val < l + 1) ↔ ((idx w).val < l) := by omega
                dsimp [r₀, q]; simp [hiff]
            have hq_k1_l1 : q (k + 1) (l + 1) =
                Function.update (Function.update r₀ x (r₀ x + A x)) y (r₀ y + B y) := by
              ext w; by_cases hwy : w = y
              · subst hwy; rw [Function.update_self, hr₀_y]; dsimp [q]; simp [hy_val, hAy0]
              · rw [Function.update_of_ne hwy, ← hq_k1_l]
                have hne : (idx w).val ≠ l := fun heq => hwy (idx.injective (Fin.ext (heq.trans hy_val.symm)))
                have hiff : ((idx w).val < l + 1) ↔ ((idx w).val < l) := by omega
                dsimp [q]; simp [hiff]
            have hai_ub : r₀ x + A x ≤ Rmax x := by rw [hr₀_x, hRmin_A x]; exact le_max_left _ _
            have hbj_ub : r₀ y + B y ≤ Rmax y := by rw [hr₀_y, hRmin_B y]; exact le_max_right _ _
            have h0 := hrect Rmin Rmax r₀ hRmin_pos hRmax_lt (hq_bounds k l)
              x y hxy (A x) (B y) hAx_pos hBy_pos hai_ub hbj_ub
            dsimp [Δ_nat]
            rw [hq_k1_l1, hq_k_l1, hq_k1_l]
            linarith
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N, Δ_nat k l :=
      Finset.sum_nonneg fun k hk => Finset.sum_nonneg fun l hl => hΔ_nn k hk l hl
    rw [htelescope] at hsum_nn
    linarith
  intro x y
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have hle_m : ∀ m : ℕ,
      L (coePi (fun v => shrinkI01 m (x v))) + L (coePi (fun v => shrinkI01 m (y v))) ≤
        L (coePi (fun v => shrinkI01 m ((x ⊔ y) v))) +
          L (coePi (fun v => shrinkI01 m ((x ⊓ y) v))) := by
    intro m
    have h := hopen_super (coePi (fun v => shrinkI01 m (x v))) (coePi (fun v => shrinkI01 m (y v)))
      (fun v => shrinkI01_open m (x v)) (fun v => shrinkI01_open m (y v))
    have hsup : (fun v => max ((shrinkI01 m (x v) : I01) : ℝ) ((shrinkI01 m (y v) : I01) : ℝ)) =
        coePi (fun v => shrinkI01 m ((x ⊔ y) v)) := by
      ext v; change max _ _ = ((shrinkI01 m (x v ⊔ y v) : I01) : ℝ)
      rw [shrinkI01_sup, coe_i01_max]
    have hinf : (fun v => min ((shrinkI01 m (x v) : I01) : ℝ) ((shrinkI01 m (y v) : I01) : ℝ)) =
        coePi (fun v => shrinkI01 m ((x ⊓ y) v)) := by
      ext v; change min _ _ = ((shrinkI01 m (x v ⊓ y v) : I01) : ℝ)
      rw [shrinkI01_inf, coe_i01_min]
    dsimp only [coePi] at h
    rwa [hsup, hinf] at h
  exact le_of_tendsto_of_tendsto
    (((hL_cont.tendsto x).comp (tendsto_shrinkPi x)).add
      ((hL_cont.tendsto y).comp (tendsto_shrinkPi y)))
    (((hL_cont.tendsto (x ⊔ y)).comp (tendsto_shrinkPi (x ⊔ y))).add
      ((hL_cont.tendsto (x ⊓ y)).comp (tendsto_shrinkPi (x ⊓ y))))
    (Eventually.of_forall hle_m)

/-! ## Part 3: Ghost-Vertex Identities, Partition Derivatives, and Reference Supermodularity -/

def qFun (t : ℝ) : ℝ := Real.sqrt (1 - t ^ 2)
def qDeriv (t : ℝ) : ℝ := -t / Real.sqrt (1 - t ^ 2)

lemma hasDerivAt_qFun (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
    HasDerivAt qFun (qDeriv s) s := by
  have hpos : 0 < 1 - s ^ 2 := by nlinarith
  have hsqrt_ne : Real.sqrt (1 - s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
  have h1 : HasDerivAt (fun t : ℝ => (1 : ℝ) - t ^ 2) (-(2 * s)) s := by
    simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub hsq
  have h2 := h1.sqrt hpos.ne'
  have hd : -(2 * s) / (2 * Real.sqrt (1 - s ^ 2)) = qDeriv s := by
    unfold qDeriv; field_simp [hsqrt_ne]
  rwa [hd] at h2

lemma qFun_nonneg (t : ℝ) : 0 ≤ qFun t := Real.sqrt_nonneg _

lemma qFun_abs_le_one (t : ℝ) (_ht0 : 0 < t) (_ht1 : t < 1) : |qFun t| ≤ 1 := by
  unfold qFun
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  calc Real.sqrt (1 - t ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith)
    _ = 1 := Real.sqrt_one

lemma qDeriv_nonpos (t : ℝ) (ht0 : 0 < t) : qDeriv t ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _)

lemma qDeriv_abs_le_on_Icc {a b t : ℝ} (ha : 0 < a) (hb : b < 1) (ht : t ∈ Set.Icc a b) :
    |qDeriv t| ≤ 1 / Real.sqrt (1 - b ^ 2) := by
  have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
  have hb0 : 0 < b := lt_of_lt_of_le ht0 ht.2
  have ht1 : t < 1 := lt_of_le_of_lt ht.2 hb
  have hb_pos : 0 < 1 - b ^ 2 := by nlinarith
  unfold qDeriv
  rw [abs_div, abs_neg, abs_of_pos ht0, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div₀ zero_le_one ht1.le (Real.sqrt_pos.mpr hb_pos)
    (Real.sqrt_le_sqrt (by nlinarith [ht.2]))

def edgeProdD1 {V : Type*} [DecidableEq V] (g g' : ℝ → ℝ) (j : V) (r : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift
    ⟨fun u v =>
      (if u = j then g' (r j) else 0) * g (r v) + g (r u) * (if v = j then g' (r j) else 0),
     fun _ _ => by dsimp; ring⟩

def edgeProdD2 {V : Type*} [DecidableEq V] (g' : ℝ → ℝ) (i j : V) (r : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift
    ⟨fun u v =>
      (if u = j then g' (r j) else 0) * (if v = i then g' (r i) else 0) +
        (if u = i then g' (r i) else 0) * (if v = j then g' (r j) else 0),
     fun _ _ => by dsimp; ring⟩

lemma hasDerivAt_update_comp {V : Type*} [DecidableEq V]
    (g : ℝ → ℝ) (g' : ℝ) (j u : V) (r : V → ℝ) (s₀ : ℝ) (hg : HasDerivAt g g' s₀) :
    HasDerivAt (fun s : ℝ => g (Function.update r j s u)) (if u = j then g' else 0) s₀ := by
  by_cases huj : u = j
  · subst huj; simp only [↓reduceIte, Function.update_self]; exact hg
  · simp only [huj, ↓reduceIte, Function.update_of_ne huj]; exact hasDerivAt_const s₀ (g (r u))

lemma hasDerivAt_edgeValProd {V : Type*} [DecidableEq V]
    (g g' : ℝ → ℝ) (j : V) (r : V → ℝ) (s₀ : ℝ) (hg : HasDerivAt g (g' s₀) s₀) (e : Sym2 V) :
    HasDerivAt (fun s : ℝ => edgeValProd (fun x => g (Function.update r j s x)) e)
      (edgeProdD1 g g' j (Function.update r j s₀) e) s₀ := by
  refine Sym2.ind (fun u v => ?_) e
  simp only [edgeValProd, edgeProdD1, Sym2.lift_mk, Function.update_self]
  exact (hasDerivAt_update_comp g (g' s₀) j u r s₀ hg).fun_mul
    (hasDerivAt_update_comp g (g' s₀) j v r s₀ hg)

lemma hasDerivAt_edgeProdD1 {V : Type*} [DecidableEq V]
    (g g' : ℝ → ℝ) (i j : V) (hij : i ≠ j) (r : V → ℝ) (s₀ : ℝ)
    (hg : HasDerivAt g (g' s₀) s₀) (e : Sym2 V) :
    HasDerivAt (fun s : ℝ => edgeProdD1 g g' j (Function.update r i s) e)
      (edgeProdD2 g' i j (Function.update r i s₀) e) s₀ := by
  refine Sym2.ind (fun u v => ?_) e
  simp only [edgeProdD1, edgeProdD2, Sym2.lift_mk, Function.update_of_ne hij.symm,
    Function.update_self]
  exact ((hasDerivAt_update_comp g (g' s₀) i v r s₀ hg).const_mul
      (if u = j then g' (r j) else 0)).fun_add
    ((hasDerivAt_update_comp g (g' s₀) i u r s₀ hg).mul_const
      (if v = j then g' (r j) else 0))

lemma edgeValProd_nonneg {V : Type*} (f : V → ℝ) (hf : ∀ x, 0 ≤ f x) (e : Sym2 V) :
    0 ≤ edgeValProd f e :=
  Sym2.ind (fun u v => mul_nonneg (hf u) (hf v)) e

lemma edgeValProd_abs_le {V : Type*} (f : V → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ x, |f x| ≤ M) (e : Sym2 V) :
    |edgeValProd f e| ≤ M * M := by
  refine Sym2.ind (fun u v => ?_) e
  simp only [edgeValProd, Sym2.lift_mk, abs_mul]
  exact mul_le_mul (hf u) (hf v) (abs_nonneg _) hM

lemma edgeProdD1_nonneg {V : Type*} [DecidableEq V] (g g' : ℝ → ℝ) (j : V) (r : V → ℝ)
    (hg : ∀ x, 0 ≤ g (r x)) (hg' : 0 ≤ g' (r j)) (e : Sym2 V) :
    0 ≤ edgeProdD1 g g' j r e := by
  refine Sym2.ind (fun u v => ?_) e
  simp only [edgeProdD1, Sym2.lift_mk]
  refine add_nonneg (mul_nonneg ?_ (hg v)) (mul_nonneg (hg u) ?_)
  · split_ifs <;> [exact hg'; exact le_rfl]
  · split_ifs <;> [exact hg'; exact le_rfl]

lemma edgeProdD1_nonpos {V : Type*} [DecidableEq V] (g g' : ℝ → ℝ) (j : V) (r : V → ℝ)
    (hg : ∀ x, 0 ≤ g (r x)) (hg' : g' (r j) ≤ 0) (e : Sym2 V) :
    edgeProdD1 g g' j r e ≤ 0 := by
  refine Sym2.ind (fun u v => ?_) e
  simp only [edgeProdD1, Sym2.lift_mk]
  refine add_nonpos (mul_nonpos_of_nonpos_of_nonneg ?_ (hg v))
    (mul_nonpos_of_nonneg_of_nonpos (hg u) ?_)
  · split_ifs <;> [exact hg'; exact le_rfl]
  · split_ifs <;> [exact hg'; exact le_rfl]

lemma edgeProdD1_abs_le {V : Type*} [DecidableEq V] (g g' : ℝ → ℝ) (j : V) (r : V → ℝ)
    (M₀ M₁ : ℝ) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hg : ∀ x, |g (r x)| ≤ M₀) (hg' : |g' (r j)| ≤ M₁) (e : Sym2 V) :
    |edgeProdD1 g g' j r e| ≤ 2 * (M₀ * M₁) := by
  refine Sym2.ind (fun u v => ?_) e
  simp only [edgeProdD1, Sym2.lift_mk]
  have h1 : |(if u = j then g' (r j) else 0) * g (r v)| ≤ M₁ * M₀ := by
    rw [abs_mul]; refine mul_le_mul ?_ (hg v) (abs_nonneg _) hM₁
    split_ifs <;> [exact hg'; simpa using hM₁]
  have h2 : |g (r u) * (if v = j then g' (r j) else 0)| ≤ M₀ * M₁ := by
    rw [abs_mul]; refine mul_le_mul (hg u) ?_ (abs_nonneg _) hM₀
    split_ifs <;> [exact hg'; simpa using hM₁]
  calc |(if u = j then g' (r j) else 0) * g (r v) + g (r u) * (if v = j then g' (r j) else 0)|
      ≤ |(if u = j then g' (r j) else 0) * g (r v)| +
          |g (r u) * (if v = j then g' (r j) else 0)| := abs_add_le _ _
    _ ≤ M₁ * M₀ + M₀ * M₁ := add_le_add h1 h2
    _ = 2 * (M₀ * M₁) := by ring

lemma edgeProdD2_nonneg {V : Type*} [DecidableEq V] (g' : ℝ → ℝ) (i j : V) (r : V → ℝ)
    (hprod : 0 ≤ g' (r j) * g' (r i)) (e : Sym2 V) :
    0 ≤ edgeProdD2 g' i j r e := by
  refine Sym2.ind (fun u v => ?_) e
  simp only [edgeProdD2, Sym2.lift_mk]
  refine add_nonneg ?_ ?_
  · split_ifs <;> first | exact hprod | simp
  · split_ifs <;> linarith

/-! ### Ghost graph `(V ⊕ Unit, ghostEdges E, ghostCoupling E J h)` -/

def ghostEdges {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) : Finset (Sym2 (V ⊕ Unit)) :=
  E.image (Sym2.map Sum.inl) ∪ (Finset.univ : Finset V).image (fun v => s(Sum.inl v, Sum.inr ()))

def ghostCoupling {V : Type*} [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ) : Sym2 (V ⊕ Unit) → ℝ :=
  Sym2.lift
    ⟨fun a b =>
      match a, b with
      | Sum.inl u, Sum.inl v => if s(u, v) ∈ E then J s(u, v) else 0
      | Sum.inl v, Sum.inr () => h v
      | Sum.inr (), Sum.inl v => h v
      | Sum.inr (), Sum.inr () => 0,
     fun a b => by
      cases a <;> cases b <;> simp [Sym2.eq_swap]⟩

lemma ghostCoupling_nonneg {V : Type*} [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (hh : ∀ v, 0 ≤ h v) (ep : Sym2 (V ⊕ Unit)) :
    0 ≤ ghostCoupling E J h ep := by
  refine Sym2.ind (fun a b => ?_) ep
  cases a with
  | inl u =>
    cases b with
    | inl v =>
      change 0 ≤ if s(u, v) ∈ E then J s(u, v) else 0
      split_ifs with he
      · exact hJ _ he
      · exact le_rfl
    | inr _ => exact hh u
  | inr _ =>
    cases b with
    | inl v => exact hh v
    | inr _ => exact le_rfl

lemma ghostEdges_disjoint {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (Sym2 V)) :
    Disjoint (E.image (Sym2.map Sum.inl))
      ((Finset.univ : Finset V).image (fun v => s(Sum.inl v, Sum.inr ()))) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rcases Finset.mem_image.mp hx1 with ⟨e, _, rfl⟩
  rcases Finset.mem_image.mp hx2 with ⟨v, _, hv⟩
  refine Sym2.ind (fun a b => ?_) e hv
  intro hEq
  simp only [Sym2.map_mk, Sym2.eq_iff] at hEq
  rcases hEq with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact Sum.inr_ne_inl h2

/-! ### Ising partition derivatives, field monotonicity, and ghost identity -/

lemma exists_spinProd_eq_edgeSpin {V : Type*} [DecidableEq V] (e : Sym2 V) :
    ∃ A : Finset V, ∀ σ : V → Bool, edgeSpin σ e = spinProd A σ := by
  refine Sym2.ind (fun u v => ?_) e
  by_cases huv : u = v
  · subst huv; refine ⟨∅, fun σ => ?_⟩; rw [edgeSpin_eq_spinProd]; simp [spinProd]
  · refine ⟨{u, v}, fun σ => ?_⟩
    rw [edgeSpin_eq_spinProd, ite_eq_right_iff.mpr (fun h => absurd h huv)]

lemma ising_edgeSpin_mean_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (hh : ∀ v, 0 ≤ h v) (e : Sym2 V) :
    0 ≤ isingExpect E J h (fun σ => edgeSpin σ e) := by
  obtain ⟨A, hA⟩ := exists_spinProd_eq_edgeSpin e
  rw [show (fun σ : V → Bool => edgeSpin σ e) = spinProd A from funext hA]
  exact ising_griffiths_first E J h hJ hh A

lemma ising_edgeSpin_cov_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (hh : ∀ v, 0 ≤ h v) (e f : Sym2 V) :
    0 ≤ isingExpect E J h (fun σ => edgeSpin σ e * edgeSpin σ f) -
          isingExpect E J h (fun σ => edgeSpin σ e) *
            isingExpect E J h (fun σ => edgeSpin σ f) := by
  obtain ⟨A, hA⟩ := exists_spinProd_eq_edgeSpin e
  obtain ⟨B, hB⟩ := exists_spinProd_eq_edgeSpin f
  have heqA : (fun σ : V → Bool => edgeSpin σ e) = spinProd A := funext hA
  have heqB : (fun σ : V → Bool => edgeSpin σ f) = spinProd B := funext hB
  have heqAB : (fun σ : V → Bool => edgeSpin σ e * edgeSpin σ f) =
      (fun σ : V → Bool => spinProd A σ * spinProd B σ) := by ext σ; rw [hA σ, hB σ]
  rw [heqA, heqB, heqAB]
  exact sub_nonneg.mpr (ising_griffiths_second E J h hJ hh A B)

lemma continuous_isingZ {X V : Type*} [TopologicalSpace X] [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : X → Sym2 V → ℝ) (h : X → V → ℝ)
    (hJ : ∀ e ∈ E, Continuous (fun x => J x e)) (hh : ∀ v, Continuous (fun x => h x v)) :
    Continuous (fun x => isingZ E (J x) (h x)) := by
  unfold isingZ isingWeight isingEnergy
  refine continuous_finsetSum _ fun σ _ => Real.continuous_exp.comp ?_
  refine (continuous_finsetSum E fun e he => (hJ e he).mul continuous_const).add ?_
  exact continuous_finsetSum Finset.univ fun v _ => (hh v).mul continuous_const

lemma hasDerivAt_ising_weightedSum_full {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : ℝ → Sym2 V → ℝ) (J' : Sym2 V → ℝ)
    (h : ℝ → V → ℝ) (h' : V → ℝ) (φ : (V → Bool) → ℝ) (s₀ : ℝ)
    (hJ : ∀ e ∈ E, HasDerivAt (fun s => J s e) (J' e) s₀)
    (hh : ∀ v : V, HasDerivAt (fun s => h s v) (h' v) s₀) :
    HasDerivAt (fun s => ∑ σ : V → Bool, isingWeight E (J s) (h s) σ * φ σ)
      ((∑ e ∈ E, (∑ σ : V → Bool, isingWeight E (J s₀) (h s₀) σ * (φ σ * edgeSpin σ e)) * J' e) +
       (∑ v : V, (∑ σ : V → Bool, isingWeight E (J s₀) (h s₀) σ * (φ σ * isingSpin (σ v))) * h' v))
      s₀ := by
  have hterm : ∀ σ : V → Bool,
      HasDerivAt (fun s => isingWeight E (J s) (h s) σ * φ σ)
        (isingWeight E (J s₀) (h s₀) σ *
          ((∑ e ∈ E, J' e * edgeSpin σ e) + ∑ v : V, h' v * isingSpin (σ v)) * φ σ) s₀ := by
    intro σ
    have hE1 : HasDerivAt (fun s => ∑ e ∈ E, J s e * edgeSpin σ e)
        (∑ e ∈ E, J' e * edgeSpin σ e) s₀ :=
      HasDerivAt.fun_sum fun e he => (hJ e he).mul_const (edgeSpin σ e)
    have hE2 : HasDerivAt (fun s => ∑ v : V, h s v * isingSpin (σ v))
        (∑ v : V, h' v * isingSpin (σ v)) s₀ :=
      HasDerivAt.fun_sum fun v _ => (hh v).mul_const (isingSpin (σ v))
    exact (hE1.fun_add hE2).exp.mul_const (φ σ)
  convert HasDerivAt.fun_sum (u := (Finset.univ : Finset (V → Bool))) (fun σ _ => hterm σ) using 1
  have hL1 : (∑ e ∈ E, (∑ σ : V → Bool, isingWeight E (J s₀) (h s₀) σ * (φ σ * edgeSpin σ e)) * J' e) =
      ∑ σ : V → Bool, isingWeight E (J s₀) (h s₀) σ * (∑ e ∈ E, J' e * edgeSpin σ e) * φ σ := by
    calc _ = ∑ e ∈ E, ∑ σ : V → Bool, isingWeight E (J s₀) (h s₀) σ * (J' e * edgeSpin σ e) * φ σ :=
          Finset.sum_congr rfl fun e _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun σ _ => by ring
      _ = ∑ σ : V → Bool, ∑ e ∈ E, isingWeight E (J s₀) (h s₀) σ * (J' e * edgeSpin σ e) * φ σ :=
          Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun σ _ => by rw [Finset.mul_sum, Finset.sum_mul]
  have hL2 : (∑ v : V, (∑ σ : V → Bool, isingWeight E (J s₀) (h s₀) σ * (φ σ * isingSpin (σ v))) * h' v) =
      ∑ σ : V → Bool, isingWeight E (J s₀) (h s₀) σ * (∑ v : V, h' v * isingSpin (σ v)) * φ σ := by
    calc _ = ∑ v : V, ∑ σ : V → Bool, isingWeight E (J s₀) (h s₀) σ * (h' v * isingSpin (σ v)) * φ σ :=
          Finset.sum_congr rfl fun v _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun σ _ => by ring
      _ = ∑ σ : V → Bool, ∑ v : V, isingWeight E (J s₀) (h s₀) σ * (h' v * isingSpin (σ v)) * φ σ :=
          Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun σ _ => by rw [Finset.mul_sum, Finset.sum_mul]
  rw [hL1, hL2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun σ _ => by ring

lemma hasDerivAt_log_isingZ_full {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : ℝ → Sym2 V → ℝ) (J' : Sym2 V → ℝ)
    (h : ℝ → V → ℝ) (h' : V → ℝ) (s₀ : ℝ)
    (hJ : ∀ e ∈ E, HasDerivAt (fun s => J s e) (J' e) s₀)
    (hh : ∀ v : V, HasDerivAt (fun s => h s v) (h' v) s₀) :
    HasDerivAt (fun s => Real.log (isingZ E (J s) (h s)))
      ((∑ e ∈ E, isingExpect E (J s₀) (h s₀) (fun σ => edgeSpin σ e) * J' e) +
       (∑ v : V, isingExpect E (J s₀) (h s₀) (fun σ => isingSpin (σ v)) * h' v)) s₀ := by
  have hZ : HasDerivAt (fun s => isingZ E (J s) (h s))
      ((∑ e ∈ E, (∑ σ : V → Bool, isingWeight E (J s₀) (h s₀) σ * edgeSpin σ e) * J' e) +
       (∑ v : V, (∑ σ : V → Bool, isingWeight E (J s₀) (h s₀) σ * isingSpin (σ v)) * h' v)) s₀ := by
    convert hasDerivAt_ising_weightedSum_full E J J' h h' (fun _ => 1) s₀ hJ hh using 1
    · ext s; simp [isingZ]
    · congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by simp
  convert hZ.log (isingZ_pos E (J s₀) (h s₀)).ne' using 1
  rw [add_div, Finset.sum_div, Finset.sum_div]
  congr 1
  · exact Finset.sum_congr rfl fun e _ => by simp only [isingExpect, mul_div_right_comm]
  · exact Finset.sum_congr rfl fun v _ => by simp only [isingExpect, mul_div_right_comm]

lemma hasDerivAt_isingExpect_zero {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : ℝ → Sym2 V → ℝ) (J' : Sym2 V → ℝ)
    (φ : (V → Bool) → ℝ) (s₀ : ℝ)
    (hJ : ∀ e ∈ E, HasDerivAt (fun s => J s e) (J' e) s₀) :
    HasDerivAt (fun s => isingExpect E (J s) 0 φ)
      (∑ e ∈ E,
        (isingExpect E (J s₀) 0 (fun σ => φ σ * edgeSpin σ e) -
          isingExpect E (J s₀) 0 φ * isingExpect E (J s₀) 0 (fun σ => edgeSpin σ e)) * J' e) s₀ := by
  have hN := hasDerivAt_ising_weightedSum_full E J J' (fun _ => 0) 0 φ s₀ hJ
    (fun _ => hasDerivAt_const s₀ 0)
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at hN
  have hD : HasDerivAt (fun s => isingZ E (J s) 0)
      (∑ e ∈ E, (∑ σ : V → Bool, isingWeight E (J s₀) 0 σ * edgeSpin σ e) * J' e) s₀ := by
    have h1 := hasDerivAt_ising_weightedSum_full E J J' (fun _ => 0) 0 (fun _ => 1) s₀ hJ
      (fun _ => hasDerivAt_const s₀ 0)
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, one_mul] at h1
    convert h1 using 1; ext s; simp [isingZ]
  have hZ_ne : isingZ E (J s₀) 0 ≠ 0 := (isingZ_pos E (J s₀) 0).ne'
  convert hN.fun_div hD hZ_ne using 1
  · ext s; rfl
  · set Z := isingZ E (J s₀) 0
    set N₀ := ∑ σ : V → Bool, isingWeight E (J s₀) 0 σ * φ σ
    calc ∑ e ∈ E,
            (isingExpect E (J s₀) 0 (fun σ => φ σ * edgeSpin σ e) -
              isingExpect E (J s₀) 0 φ * isingExpect E (J s₀) 0 (fun σ => edgeSpin σ e)) * J' e
        = (∑ e ∈ E,
            ((∑ σ : V → Bool, isingWeight E (J s₀) 0 σ * (φ σ * edgeSpin σ e)) * J' e * Z -
              N₀ * ((∑ σ : V → Bool, isingWeight E (J s₀) 0 σ * edgeSpin σ e) * J' e))) / Z ^ 2 := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun e _ => ?_
            simp only [isingExpect]
            change (_ / Z - (N₀ / Z) * (_ / Z)) * J' e = _ / Z ^ 2
            field_simp [hZ_ne]
      _ = ((∑ e ∈ E, (∑ σ : V → Bool, isingWeight E (J s₀) 0 σ * (φ σ * edgeSpin σ e)) * J' e) * Z -
            N₀ * (∑ e ∈ E, (∑ σ : V → Bool, isingWeight E (J s₀) 0 σ * edgeSpin σ e) * J' e)) /
          Z ^ 2 := by rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]

/-- Ising ghost identity: `isingZ (ghostEdges E) (ghostCoupling E J h) 0 = 2 * isingZ E J h`,
and expectations of spin products matching the ghost spin agree. -/
lemma ising_ghost_sum_eq {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (φ : (V → Bool) → ℝ) :
    (∑ sigmap : V ⊕ Unit → Bool,
      isingWeight (ghostEdges E) (ghostCoupling E J h) 0 sigmap *
        φ (fun v => !(sigmap (Sum.inl v) ^^ sigmap (Sum.inr ())))) =
    2 * ∑ σ : V → Bool, isingWeight E J h σ * φ σ := by
  let equivSum : ((V → Bool) × Bool) ≃ (V ⊕ Unit → Bool) :=
    { toFun := fun p => Sum.elim (fun v => if p.2 then p.1 v else !(p.1 v)) (fun _ => p.2)
      invFun := fun sigmap => (fun v => !(sigmap (Sum.inl v) ^^ sigmap (Sum.inr ())), sigmap (Sum.inr ()))
      left_inv := fun ⟨σ, bg⟩ => by
        apply Prod.ext
        · ext v; cases bg <;> cases σ v <;> simp
        · rfl
      right_inv := fun sigmap => by
        ext x
        cases x with
        | inl v =>
          dsimp only [Sum.elim_inl]
          generalize hb : sigmap (Sum.inr ()) = b
          generalize ha : sigmap (Sum.inl v) = a
          cases b <;> cases a <;> rfl
        | inr u => cases u; rfl }
  rw [← Equiv.sum_comp equivSum, Fintype.sum_prod_type_right, Fintype.sum_bool]
  have henergy : ∀ (σ : V → Bool) (bg : Bool),
      isingEnergy (ghostEdges E) (ghostCoupling E J h) 0 (equivSum (σ, bg)) =
        isingEnergy E J h σ := by
    intro σ bg
    unfold isingEnergy ghostEdges
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_union (ghostEdges_disjoint E),
      Finset.sum_image (fun e₁ _ e₂ _ h => Sym2.map.injective Sum.inl_injective h),
      Finset.sum_image (fun v₁ _ v₂ _ h => by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Sum.inl.inj h1
        · exact (Sum.inl_ne_inr h1).elim)]
    congr 1
    · refine Finset.sum_congr rfl fun e he => ?_
      refine Sym2.ind (fun u v => ?_) e he
      intro huv
      simp only [Sym2.map_mk, ghostCoupling, Sym2.lift_mk, huv, ↓reduceIte, edgeSpin_mk]
      congr 1
      dsimp [equivSum]
      cases bg <;> cases σ u <;> cases σ v <;> norm_num [isingSpin]
    · refine Finset.sum_congr rfl fun v _ => ?_
      simp only [ghostCoupling, Sym2.lift_mk, edgeSpin_mk]
      congr 1
      dsimp [equivSum]
      cases bg <;> cases σ v <;> norm_num [isingSpin]
  have hobs : ∀ (σ : V → Bool) (bg : Bool),
      (fun v => !((equivSum (σ, bg)) (Sum.inl v) ^^ (equivSum (σ, bg)) (Sum.inr ()))) = σ := by
    intro σ bg; ext v; dsimp [equivSum]; cases bg <;> cases σ v <;> rfl
  have hterm : ∀ bg : Bool,
      (∑ σ : V → Bool,
        isingWeight (ghostEdges E) (ghostCoupling E J h) 0 (equivSum (σ, bg)) *
          φ (fun v => !((equivSum (σ, bg)) (Sum.inl v) ^^ (equivSum (σ, bg)) (Sum.inr ())))) =
      ∑ σ : V → Bool, isingWeight E J h σ * φ σ := by
    intro bg
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [isingWeight, henergy σ bg, hobs σ bg, ← isingWeight]
  rw [hterm true, hterm false, two_mul]

lemma isingZ_ghost_eq {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ) :
    isingZ (ghostEdges E) (ghostCoupling E J h) 0 = 2 * isingZ E J h := by
  have h := ising_ghost_sum_eq E J h (fun _ => 1)
  simpa [isingZ] using h

lemma isingExpect_ghost_edgeSpin {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ) (e : Sym2 V) :
    isingExpect (ghostEdges E) (ghostCoupling E J h) 0
      (fun sigmap => edgeSpin sigmap (Sym2.map Sum.inl e)) =
    isingExpect E J h (fun σ => edgeSpin σ e) := by
  unfold isingExpect
  rw [isingZ_ghost_eq]
  have hnum := ising_ghost_sum_eq E J h (fun σ => edgeSpin σ e)
  have hmatch : ∀ sigmap : V ⊕ Unit → Bool,
      edgeSpin (fun v => !(sigmap (Sum.inl v) ^^ sigmap (Sum.inr ()))) e =
        edgeSpin sigmap (Sym2.map Sum.inl e) := by
    intro sigmap
    refine Sym2.ind (fun u v => ?_) e
    simp only [Sym2.map_mk, edgeSpin_mk]
    cases sigmap (Sum.inr ()) <;> cases sigmap (Sum.inl u) <;> cases sigmap (Sum.inl v) <;> norm_num [isingSpin]
  simp_rw [hmatch] at hnum
  rw [hnum, mul_div_mul_left _ _ two_ne_zero]

lemma isingExpect_ghost_siteSpin {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ) (v : V) :
    isingExpect (ghostEdges E) (ghostCoupling E J h) 0
      (fun sigmap => edgeSpin sigmap s(Sum.inl v, Sum.inr ())) =
    isingExpect E J h (fun σ => isingSpin (σ v)) := by
  unfold isingExpect
  rw [isingZ_ghost_eq]
  have hnum := ising_ghost_sum_eq E J h (fun σ => isingSpin (σ v))
  have hmatch : ∀ sigmap : V ⊕ Unit → Bool,
      isingSpin (!(sigmap (Sum.inl v) ^^ sigmap (Sum.inr ()))) =
        edgeSpin sigmap s(Sum.inl v, Sum.inr ()) := by
    intro sigmap
    simp only [edgeSpin_mk]
    cases sigmap (Sum.inr ()) <;> cases sigmap (Sum.inl v) <;> norm_num [isingSpin]
  simp_rw [hmatch] at hnum
  rw [hnum, mul_div_mul_left _ _ two_ne_zero]

/-- Raising nonnegative couplings in zero-field Ising increases every `edgeSpin` expectation. -/
lemma isingExpect_zero_edgeSpin_mono_J {W : Type*} [Fintype W] [DecidableEq W]
    (E : Finset (Sym2 W)) (J₁ J₂ : Sym2 W → ℝ)
    (hJ₁ : ∀ e ∈ E, 0 ≤ J₁ e) (hJ : ∀ e ∈ E, J₁ e ≤ J₂ e) (e₀ : Sym2 W) :
    isingExpect E J₁ 0 (fun σ => edgeSpin σ e₀) ≤ isingExpect E J₂ 0 (fun σ => edgeSpin σ e₀) := by
  let Jt : ℝ → Sym2 W → ℝ := fun t e => (1 - t) * J₁ e + t * J₂ e
  let J' : Sym2 W → ℝ := fun e => J₂ e - J₁ e
  have hderiv : ∀ t : ℝ, HasDerivAt
      (fun s => isingExpect E (Jt s) 0 (fun σ => edgeSpin σ e₀))
      (∑ e ∈ E,
        (isingExpect E (Jt t) 0 (fun σ => edgeSpin σ e₀ * edgeSpin σ e) -
          isingExpect E (Jt t) 0 (fun σ => edgeSpin σ e₀) *
            isingExpect E (Jt t) 0 (fun σ => edgeSpin σ e)) * J' e) t := by
    intro t
    refine hasDerivAt_isingExpect_zero E Jt J' _ t fun e _ => ?_
    have h1 : HasDerivAt (fun s : ℝ => (1 - s) * J₁ e) (-J₁ e) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).mul_const (J₁ e)
    have h2 : HasDerivAt (fun s : ℝ => s * J₂ e) (J₂ e) t := by
      simpa using (hasDerivAt_id t).mul_const (J₂ e)
    convert h1.fun_add h2 using 1; dsimp [J']; ring
  have hmono : MonotoneOn (fun s => isingExpect E (Jt s) 0 (fun σ => edgeSpin σ e₀)) (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact fun t _ => (hderiv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht01 := interior_subset ht
      rw [(hderiv t).deriv]
      have hJt_nn : ∀ e ∈ E, 0 ≤ Jt t e := fun e he => by
        dsimp [Jt]; nlinarith [hJ₁ e he, hJ e he, ht01.1, ht01.2]
      refine Finset.sum_nonneg fun e he => mul_nonneg ?_ (sub_nonneg.mpr (hJ e he))
      exact ising_edgeSpin_cov_nonneg E (Jt t) 0 hJt_nn (fun _ => le_rfl) e₀ e
  have h01 := hmono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  have h0 : Jt 0 = J₁ := by ext e; simp [Jt]
  have h1 : Jt 1 = J₂ := by ext e; simp [Jt]
  simpa [h0, h1] using h01

lemma isingExpect_edgeSpin_mono_field {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h₁ h₂ : V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (hh₁ : ∀ v, 0 ≤ h₁ v) (hh : ∀ v, h₁ v ≤ h₂ v) (e : Sym2 V) :
    isingExpect E J h₁ (fun σ => edgeSpin σ e) ≤ isingExpect E J h₂ (fun σ => edgeSpin σ e) := by
  rw [← isingExpect_ghost_edgeSpin E J h₁ e, ← isingExpect_ghost_edgeSpin E J h₂ e]
  refine isingExpect_zero_edgeSpin_mono_J (ghostEdges E)
    (ghostCoupling E J h₁) (ghostCoupling E J h₂)
    (fun ep _ => ghostCoupling_nonneg E J h₁ hJ hh₁ ep) ?_ _
  intro ep _
  refine Sym2.ind (fun a b => ?_) ep
  cases a with
  | inl u =>
    cases b with
    | inl v => exact le_rfl
    | inr _ => exact hh u
  | inr _ =>
    cases b with
    | inl v => exact hh v
    | inr _ => exact le_rfl

lemma isingExpect_site_mono_field {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h₁ h₂ : V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (hh₁ : ∀ v, 0 ≤ h₁ v) (hh : ∀ v, h₁ v ≤ h₂ v) (v : V) :
    isingExpect E J h₁ (fun σ => isingSpin (σ v)) ≤
      isingExpect E J h₂ (fun σ => isingSpin (σ v)) := by
  rw [← isingExpect_ghost_siteSpin E J h₁ v, ← isingExpect_ghost_siteSpin E J h₂ v]
  refine isingExpect_zero_edgeSpin_mono_J (ghostEdges E)
    (ghostCoupling E J h₁) (ghostCoupling E J h₂)
    (fun ep _ => ghostCoupling_nonneg E J h₁ hJ hh₁ ep) ?_ _
  intro ep _
  refine Sym2.ind (fun a b => ?_) ep
  cases a with
  | inl u =>
    cases b with
    | inl w => exact le_rfl
    | inr _ => exact hh u
  | inr _ =>
    cases b with
    | inl w => exact hh w
    | inr _ => exact le_rfl

lemma isingExpect_edgeSpin_abs_le {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h h_ref : V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (hh : ∀ v, |h v| ≤ h_ref v) (e : Sym2 V) :
    |isingExpect E J h (fun σ => edgeSpin σ e)| ≤
      isingExpect E J h_ref (fun σ => edgeSpin σ e) := by
  obtain ⟨A, hA⟩ := exists_spinProd_eq_edgeSpin e
  have heq : (fun σ : V → Bool => edgeSpin σ e) = spinProd A := funext hA
  rw [heq]
  calc |isingExpect E J h (spinProd A)|
      ≤ isingExpect E J (fun v => |h v|) (spinProd A) :=
        ising_doubled_sign_comparison E J h hJ A
    _ = isingExpect E J (fun v => |h v|) (fun σ => edgeSpin σ e) := by rw [heq]
    _ ≤ isingExpect E J h_ref (fun σ => edgeSpin σ e) :=
        isingExpect_edgeSpin_mono_field E J (fun v => |h v|) h_ref hJ (fun v => abs_nonneg _) hh e
    _ = isingExpect E J h_ref (spinProd A) := by rw [heq]

lemma isingExpect_site_abs_le {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h h_ref : V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (hh : ∀ v, |h v| ≤ h_ref v) (v : V) :
    |isingExpect E J h (fun σ => isingSpin (σ v))| ≤
      isingExpect E J h_ref (fun σ => isingSpin (σ v)) := by
  have heq : (fun σ : V → Bool => isingSpin (σ v)) = spinProd {v} := by
    ext σ; simp [spinProd]
  rw [heq]
  calc |isingExpect E J h (spinProd {v})|
      ≤ isingExpect E J (fun u => |h u|) (spinProd {v}) :=
        ising_doubled_sign_comparison E J h hJ {v}
    _ = isingExpect E J (fun u => |h u|) (fun σ => isingSpin (σ v)) := by rw [heq]
    _ ≤ isingExpect E J h_ref (fun σ => isingSpin (σ v)) :=
        isingExpect_site_mono_field E J (fun u => |h u|) h_ref hJ (fun u => abs_nonneg _) hh v
    _ = isingExpect E J h_ref (spinProd {v}) := by rw [heq]

/-! ### Planar XY partition derivatives, ghost identities, and field monotonicity -/

lemma continuous_edgeCos {V : Type*} (e : Sym2 V) :
    Continuous (fun θ : V → ℝ => edgeCos θ e) :=
  Sym2.ind (fun u v => Real.continuous_cos.comp ((continuous_apply u).sub (continuous_apply v))) e

lemma abs_edgeCos_le_one {V : Type*} (θ : V → ℝ) (e : Sym2 V) : |edgeCos θ e| ≤ 1 :=
  Sym2.ind (fun u v => Real.abs_cos_le_one (θ u - θ v)) e

lemma continuous_planarEnergy_full {V : Type*} [Fintype V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h α : V → ℝ) :
    Continuous (fun θ : V → ℝ => planarEnergy E J h α θ) := by
  refine (continuous_finsetSum E fun e _ => continuous_const.mul (continuous_edgeCos e)).add ?_
  exact continuous_finsetSum Finset.univ fun v _ =>
    continuous_const.mul (Real.continuous_cos.comp ((continuous_apply v).sub continuous_const))

lemma abs_planarEnergy_full_le {V : Type*} [Fintype V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h α : V → ℝ) (θ : V → ℝ) :
    |planarEnergy E J h α θ| ≤ (∑ e ∈ E, |J e|) + ∑ v : V, |h v| := by
  unfold planarEnergy
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_edgeCos_le_one θ e)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

lemma integrable_angleProd_of_bounded {V : Type*} [Fintype V]
    (f : (V → ℝ) → ℝ) (C : ℝ) (hf_cont : Continuous f) (hf_bound : ∀ θ, |f θ| ≤ C) :
    Integrable f (angleProdMeasure V) :=
  Integrable.of_bound hf_cont.aestronglyMeasurable C
    (Eventually.of_forall fun θ => by rw [Real.norm_eq_abs]; exact hf_bound θ)

lemma planarZ_full_pos {V : Type*} [Fintype V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h α : V → ℝ) :
    0 < planarZ E J h α := by
  set B := (∑ e ∈ E, |J e|) + ∑ v : V, |h v|
  have hint : Integrable (fun θ : V → ℝ => Real.exp (planarEnergy E J h α θ))
      (angleProdMeasure V) := by
    refine integrable_angleProd_of_bounded _ (Real.exp B)
      (Real.continuous_exp.comp (continuous_planarEnergy_full E J h α)) fun θ => ?_
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_planarEnergy_full_le E J h α θ))
  calc 0 < Real.exp (-B) := Real.exp_pos (-B)
    _ = ∫ _θ : V → ℝ, Real.exp (-B) ∂(angleProdMeasure V) := by simp
    _ ≤ planarZ E J h α := integral_mono (integrable_const _) hint fun θ =>
        Real.exp_le_exp.mpr (neg_le_of_abs_le (abs_planarEnergy_full_le E J h α θ))

lemma continuous_planarZ {X V : Type*} [TopologicalSpace X] [CompactSpace X]
    [FirstCountableTopology X] [Fintype V]
    (E : Finset (Sym2 V)) (J : X → Sym2 V → ℝ) (h : X → V → ℝ) (α : V → ℝ)
    (hJ : ∀ e ∈ E, Continuous (fun x => J x e)) (hh : ∀ v, Continuous (fun x => h x v)) :
    Continuous (fun x => planarZ E (J x) (h x) α) := by
  let Bfn : X → ℝ := fun x => (∑ e ∈ E, |J x e|) + ∑ v : V, |h x v|
  have hB_cont : Continuous Bfn :=
    (continuous_finsetSum E fun e he => (hJ e he).abs).add
      (continuous_finsetSum Finset.univ fun v _ => (hh v).abs)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hB_cont.continuousOn
  have hB_le : ∀ x : X, Bfn x ≤ M := fun x =>
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM x (Set.mem_univ x))
  unfold planarZ
  refine continuous_of_dominated
    (F := fun x θ => Real.exp (planarEnergy E (J x) (h x) α θ))
    (fun x => (Real.continuous_exp.comp (continuous_planarEnergy_full E (J x) (h x) α)).aestronglyMeasurable)
    (fun x => Eventually.of_forall fun θ => ?_)
    (integrable_const (Real.exp M))
    (Eventually.of_forall fun θ => Real.continuous_exp.comp ?_)
  · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr
      (((le_abs_self _).trans (abs_planarEnergy_full_le E (J x) (h x) α θ)).trans (hB_le x))
  · refine (continuous_finsetSum E fun e he => (hJ e he).mul continuous_const).add ?_
    exact continuous_finsetSum Finset.univ fun v _ => (hh v).mul continuous_const

lemma hasDerivAt_planar_weightedIntegral_full {V : Type*} [Fintype V]
    (E : Finset (Sym2 V)) (J J' : ℝ → Sym2 V → ℝ) (h h' : ℝ → V → ℝ) (α : V → ℝ)
    (φ : (V → ℝ) → ℝ) (Mφ : ℝ) (_hMφ : 0 ≤ Mφ)
    (hφ_cont : Continuous φ) (hφ_bound : ∀ θ, |φ θ| ≤ Mφ)
    (a b s₀ : ℝ) (ha : a < s₀) (hb : s₀ < b)
    (M₁ M₂ : Sym2 V → ℝ) (N₁ N₂ : V → ℝ)
    (hJ_deriv : ∀ s ∈ Set.Icc a b, ∀ e ∈ E, HasDerivAt (fun y => J y e) (J' s e) s)
    (hh_deriv : ∀ s ∈ Set.Icc a b, ∀ v : V, HasDerivAt (fun y => h y v) (h' s v) s)
    (hJ_bound : ∀ s ∈ Set.Icc a b, ∀ e ∈ E, |J s e| ≤ M₁ e)
    (hJ'_bound : ∀ s ∈ Set.Icc a b, ∀ e ∈ E, |J' s e| ≤ M₂ e)
    (hh_bound : ∀ s ∈ Set.Icc a b, ∀ v : V, |h s v| ≤ N₁ v)
    (hh'_bound : ∀ s ∈ Set.Icc a b, ∀ v : V, |h' s v| ≤ N₂ v) :
    HasDerivAt
      (fun s => ∫ θ, Real.exp (planarEnergy E (J s) (h s) α θ) * φ θ ∂(angleProdMeasure V))
      ((∑ e ∈ E,
        (∫ θ, Real.exp (planarEnergy E (J s₀) (h s₀) α θ) * (φ θ * edgeCos θ e)
          ∂(angleProdMeasure V)) * J' s₀ e) +
       (∑ v : V,
        (∫ θ, Real.exp (planarEnergy E (J s₀) (h s₀) α θ) * (φ θ * Real.cos (θ v - α v))
          ∂(angleProdMeasure V)) * h' s₀ v)) s₀ := by
  let F (s : ℝ) (θ : V → ℝ) : ℝ := Real.exp (planarEnergy E (J s) (h s) α θ) * φ θ
  let F' (s : ℝ) (θ : V → ℝ) : ℝ :=
    Real.exp (planarEnergy E (J s) (h s) α θ) *
      ((∑ e ∈ E, J' s e * edgeCos θ e) + ∑ v : V, h' s v * Real.cos (θ v - α v)) * φ θ
  let B : ℝ := Real.exp ((∑ e ∈ E, M₁ e) + ∑ v : V, N₁ v) *
    ((∑ e ∈ E, M₂ e) + ∑ v : V, N₂ v) * Mφ
  have hs₀_mem : s₀ ∈ Set.Icc a b := ⟨ha.le, hb.le⟩
  have hM₂_nn : ∀ e ∈ E, 0 ≤ M₂ e := fun e he => (abs_nonneg _).trans (hJ'_bound s₀ hs₀_mem e he)
  have hN₂_nn : ∀ v : V, 0 ≤ N₂ v := fun v => (abs_nonneg _).trans (hh'_bound s₀ hs₀_mem v)
  have hF_cont : ∀ s : ℝ, Continuous (F s) := fun s =>
    (Real.continuous_exp.comp (continuous_planarEnergy_full E (J s) (h s) α)).mul hφ_cont
  have hF'_cont : Continuous (F' s₀) :=
    ((Real.continuous_exp.comp (continuous_planarEnergy_full E (J s₀) (h s₀) α)).mul
      ((continuous_finsetSum E fun e _ => continuous_const.mul (continuous_edgeCos e)).add
        (continuous_finsetSum Finset.univ fun v _ =>
          continuous_const.mul (Real.continuous_cos.comp ((continuous_apply v).sub continuous_const))))).mul
      hφ_cont
  let B₀ := (∑ e ∈ E, |J s₀ e|) + ∑ v : V, |h s₀ v|
  have hF_int : Integrable (F s₀) (angleProdMeasure V) := by
    refine integrable_angleProd_of_bounded (F s₀) (Real.exp B₀ * Mφ) (hF_cont s₀) fun θ => ?_
    dsimp [F]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul
      (Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_planarEnergy_full_le E (J s₀) (h s₀) α θ)))
      (hφ_bound θ) (abs_nonneg _) (Real.exp_pos _).le
  have h_bound : ∀ᵐ θ ∂(angleProdMeasure V), ∀ s ∈ Set.Icc a b, ‖F' s θ‖ ≤ B := by
    refine Eventually.of_forall fun θ s hs => ?_
    rw [Real.norm_eq_abs]; dsimp [F', B]
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (planarEnergy E (J s) (h s) α θ) ≤
        Real.exp ((∑ e ∈ E, M₁ e) + ∑ v : V, N₁ v) := by
      refine Real.exp_le_exp.mpr ?_
      calc planarEnergy E (J s) (h s) α θ
          ≤ |planarEnergy E (J s) (h s) α θ| := le_abs_self _
        _ ≤ (∑ e ∈ E, |J s e|) + ∑ v : V, |h s v| := abs_planarEnergy_full_le _ _ _ _ _
        _ ≤ (∑ e ∈ E, M₁ e) + ∑ v : V, N₁ v :=
            add_le_add (Finset.sum_le_sum fun e he => hJ_bound s hs e he)
              (Finset.sum_le_sum fun v _ => hh_bound s hs v)
    have hsum : |(∑ e ∈ E, J' s e * edgeCos θ e) + ∑ v : V, h' s v * Real.cos (θ v - α v)| ≤
        (∑ e ∈ E, M₂ e) + ∑ v : V, N₂ v := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e he => ?_)
        rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (abs_edgeCos_le_one θ e)).trans
          (hJ'_bound s hs e he)
      · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
        rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
          (hh'_bound s hs v)
    refine mul_le_mul (mul_le_mul hexp hsum (abs_nonneg _) (Real.exp_pos _).le)
      (hφ_bound θ) (abs_nonneg _)
      (mul_nonneg (Real.exp_pos _).le
        (add_nonneg (Finset.sum_nonneg hM₂_nn) (Finset.sum_nonneg fun v _ => hN₂_nn v)))
  have h_diff : ∀ᵐ θ ∂(angleProdMeasure V), ∀ s ∈ Set.Icc a b,
      HasDerivAt (fun y => F y θ) (F' s θ) s := by
    refine Eventually.of_forall fun θ s hs => ?_
    have hE1 : HasDerivAt (fun y => ∑ e ∈ E, J y e * edgeCos θ e)
        (∑ e ∈ E, J' s e * edgeCos θ e) s :=
      HasDerivAt.fun_sum fun e he => (hJ_deriv s hs e he).mul_const (edgeCos θ e)
    have hE2 : HasDerivAt (fun y => ∑ v : V, h y v * Real.cos (θ v - α v))
        (∑ v : V, h' s v * Real.cos (θ v - α v)) s :=
      HasDerivAt.fun_sum fun v _ => (hh_deriv s hs v).mul_const (Real.cos (θ v - α v))
    exact (hE1.fun_add hE2).exp.mul_const (φ θ)
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Icc_mem_nhds ha hb) (Eventually.of_forall fun s => (hF_cont s).aestronglyMeasurable)
    hF_int hF'_cont.aestronglyMeasurable h_bound (integrable_const B) h_diff).2
  convert key using 1
  let g1 : Sym2 V → (V → ℝ) → ℝ := fun e θ =>
    (Real.exp (planarEnergy E (J s₀) (h s₀) α θ) * (φ θ * edgeCos θ e)) * J' s₀ e
  let g2 : V → (V → ℝ) → ℝ := fun v θ =>
    (Real.exp (planarEnergy E (J s₀) (h s₀) α θ) * (φ θ * Real.cos (θ v - α v))) * h' s₀ v
  have hg1_int : ∀ e ∈ E, Integrable (g1 e) (angleProdMeasure V) := fun e _ => by
    refine integrable_angleProd_of_bounded (g1 e) (Real.exp B₀ * Mφ * |J' s₀ e|)
      (((Real.continuous_exp.comp (continuous_planarEnergy_full E (J s₀) (h s₀) α)).mul
        (hφ_cont.mul (continuous_edgeCos e))).mul continuous_const) fun θ => ?_
    dsimp [g1]; rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    exact mul_le_mul
      (Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_planarEnergy_full_le E (J s₀) (h s₀) α θ)))
      ((mul_le_of_le_one_right (abs_nonneg _) (abs_edgeCos_le_one θ e)).trans (hφ_bound θ))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.exp_pos _).le
  have hg2_int : ∀ v : V, Integrable (g2 v) (angleProdMeasure V) := fun v => by
    refine integrable_angleProd_of_bounded (g2 v) (Real.exp B₀ * Mφ * |h' s₀ v|)
      (((Real.continuous_exp.comp (continuous_planarEnergy_full E (J s₀) (h s₀) α)).mul
        (hφ_cont.mul (Real.continuous_cos.comp ((continuous_apply v).sub continuous_const)))).mul
        continuous_const) fun θ => ?_
    dsimp [g2]; rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    exact mul_le_mul
      (Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_planarEnergy_full_le E (J s₀) (h s₀) α θ)))
      ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (hφ_bound θ))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.exp_pos _).le
  have hrew : (fun θ => F' s₀ θ) =
      fun θ => (∑ e ∈ E, g1 e θ) + (∑ v : V, g2 v θ) := by
    funext θ; dsimp [F', g1, g2]
    rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hrew, integral_add (integrable_finsetSum E hg1_int)
      (integrable_finsetSum Finset.univ fun v _ => hg2_int v),
    integral_finsetSum E hg1_int,
    integral_finsetSum Finset.univ (fun v _ => hg2_int v)]
  congr 1
  · exact Finset.sum_congr rfl fun e _ => (integral_mul_const _ _).symm
  · exact Finset.sum_congr rfl fun v _ => (integral_mul_const _ _).symm

lemma hasDerivAt_log_planarZ_full {V : Type*} [Fintype V]
    (E : Finset (Sym2 V)) (J J' : ℝ → Sym2 V → ℝ) (h h' : ℝ → V → ℝ) (α : V → ℝ)
    (a b s₀ : ℝ) (ha : a < s₀) (hb : s₀ < b)
    (M₁ M₂ : Sym2 V → ℝ) (N₁ N₂ : V → ℝ)
    (hJ_deriv : ∀ s ∈ Set.Icc a b, ∀ e ∈ E, HasDerivAt (fun y => J y e) (J' s e) s)
    (hh_deriv : ∀ s ∈ Set.Icc a b, ∀ v : V, HasDerivAt (fun y => h y v) (h' s v) s)
    (hJ_bound : ∀ s ∈ Set.Icc a b, ∀ e ∈ E, |J s e| ≤ M₁ e)
    (hJ'_bound : ∀ s ∈ Set.Icc a b, ∀ e ∈ E, |J' s e| ≤ M₂ e)
    (hh_bound : ∀ s ∈ Set.Icc a b, ∀ v : V, |h s v| ≤ N₁ v)
    (hh'_bound : ∀ s ∈ Set.Icc a b, ∀ v : V, |h' s v| ≤ N₂ v) :
    HasDerivAt (fun s => Real.log (planarZ E (J s) (h s) α))
      ((∑ e ∈ E, planarExpect E (J s₀) (h s₀) α (fun θ => edgeCos θ e) * J' s₀ e) +
       (∑ v : V, planarExpect E (J s₀) (h s₀) α (fun θ => Real.cos (θ v - α v)) * h' s₀ v)) s₀ := by
  have hZ : HasDerivAt (fun s => planarZ E (J s) (h s) α)
      ((∑ e ∈ E,
        (∫ θ, Real.exp (planarEnergy E (J s₀) (h s₀) α θ) * edgeCos θ e
          ∂(angleProdMeasure V)) * J' s₀ e) +
       (∑ v : V,
        (∫ θ, Real.exp (planarEnergy E (J s₀) (h s₀) α θ) * Real.cos (θ v - α v)
          ∂(angleProdMeasure V)) * h' s₀ v)) s₀ := by
    convert hasDerivAt_planar_weightedIntegral_full E J J' h h' α
      (fun _ => 1) 1 zero_le_one continuous_const (fun _ => by norm_num)
      a b s₀ ha hb M₁ M₂ N₁ N₂ hJ_deriv hh_deriv hJ_bound hJ'_bound hh_bound hh'_bound using 1
    · ext s; simp [planarZ]
    · congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by simp
  convert hZ.log (planarZ_full_pos E (J s₀) (h s₀) α).ne' using 1
  rw [add_div, Finset.sum_div, Finset.sum_div]
  congr 1
  · exact Finset.sum_congr rfl fun e _ => by simp only [planarExpect, mul_div_right_comm]
  · exact Finset.sum_congr rfl fun v _ => by simp only [planarExpect, mul_div_right_comm]

lemma hasDerivAt_planarExpect_edgeCos_zero {V : Type*} [Fintype V]
    (E : Finset (Sym2 V)) (J J' : ℝ → Sym2 V → ℝ) (e₀ : Sym2 V)
    (a b s₀ : ℝ) (ha : a < s₀) (hb : s₀ < b)
    (M₁ M₂ : Sym2 V → ℝ)
    (hJ_deriv : ∀ s ∈ Set.Icc a b, ∀ e ∈ E, HasDerivAt (fun y => J y e) (J' s e) s)
    (hJ_bound : ∀ s ∈ Set.Icc a b, ∀ e ∈ E, |J s e| ≤ M₁ e)
    (hJ'_bound : ∀ s ∈ Set.Icc a b, ∀ e ∈ E, |J' s e| ≤ M₂ e) :
    HasDerivAt (fun s => planarExpect E (J s) 0 0 (fun θ => edgeCos θ e₀))
      (∑ e ∈ E,
        (planarExpect E (J s₀) 0 0 (fun θ => edgeCos θ e₀ * edgeCos θ e) -
          planarExpect E (J s₀) 0 0 (fun θ => edgeCos θ e₀) *
            planarExpect E (J s₀) 0 0 (fun θ => edgeCos θ e)) * J' s₀ e) s₀ := by
  have hN := hasDerivAt_planar_weightedIntegral_full E J J' (fun _ => 0) (fun _ => 0) 0
    (fun θ => edgeCos θ e₀) 1 zero_le_one (continuous_edgeCos e₀) (fun θ => abs_edgeCos_le_one θ e₀)
    a b s₀ ha hb M₁ M₂ (fun _ => 0) (fun _ => 0)
    hJ_deriv (fun s _ _ => hasDerivAt_const s 0)
    hJ_bound hJ'_bound (fun _ _ _ => by simp) (fun _ _ _ => by simp)
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at hN
  have hD : HasDerivAt (fun s => planarZ E (J s) 0 0)
      (∑ e ∈ E,
        (∫ θ, Real.exp (planarEnergy E (J s₀) 0 0 θ) * edgeCos θ e
          ∂(angleProdMeasure V)) * J' s₀ e) s₀ := by
    have h1 := hasDerivAt_planar_weightedIntegral_full E J J' (fun _ => 0) (fun _ => 0) 0
      (fun _ => 1) 1 zero_le_one continuous_const (fun _ => by norm_num)
      a b s₀ ha hb M₁ M₂ (fun _ => 0) (fun _ => 0)
      hJ_deriv (fun s _ _ => hasDerivAt_const s 0)
      hJ_bound hJ'_bound (fun _ _ _ => by simp) (fun _ _ _ => by simp)
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, one_mul] at h1
    convert h1 using 1; ext s; simp [planarZ]
  have hZ_ne : planarZ E (J s₀) 0 0 ≠ 0 := (planarZ_full_pos E (J s₀) 0 0).ne'
  convert hN.fun_div hD hZ_ne using 1
  · ext s; rfl
  · set Z := planarZ E (J s₀) 0 0
    set N₀ := ∫ θ, Real.exp (planarEnergy E (J s₀) 0 0 θ) * edgeCos θ e₀ ∂(angleProdMeasure V)
    calc ∑ e ∈ E,
            (planarExpect E (J s₀) 0 0 (fun θ => edgeCos θ e₀ * edgeCos θ e) -
              planarExpect E (J s₀) 0 0 (fun θ => edgeCos θ e₀) *
                planarExpect E (J s₀) 0 0 (fun θ => edgeCos θ e)) * J' s₀ e
        = (∑ e ∈ E,
            ((∫ θ, Real.exp (planarEnergy E (J s₀) 0 0 θ) * (edgeCos θ e₀ * edgeCos θ e)
                ∂(angleProdMeasure V)) * J' s₀ e * Z -
              N₀ * ((∫ θ, Real.exp (planarEnergy E (J s₀) 0 0 θ) * edgeCos θ e
                ∂(angleProdMeasure V)) * J' s₀ e))) / Z ^ 2 := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun e _ => ?_
            simp only [planarExpect]
            change (_ / Z - (N₀ / Z) * (_ / Z)) * J' s₀ e = _ / Z ^ 2
            field_simp [hZ_ne]
      _ = ((∑ e ∈ E,
              (∫ θ, Real.exp (planarEnergy E (J s₀) 0 0 θ) * (edgeCos θ e₀ * edgeCos θ e)
                ∂(angleProdMeasure V)) * J' s₀ e) * Z -
            N₀ * (∑ e ∈ E,
              (∫ θ, Real.exp (planarEnergy E (J s₀) 0 0 θ) * edgeCos θ e
                ∂(angleProdMeasure V)) * J' s₀ e)) / Z ^ 2 := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]

/-! #### Planar Ghost Identities via Torus Shift Invariance -/

def torusMeasureV (W : Type*) [Fintype W] : Measure (W → S1) :=
  Measure.pi (fun _ : W => AddCircle.haarAddCircle (T := 2 * Real.pi))

instance torusMeasureV_isProb (W : Type*) [Fintype W] :
    IsProbabilityMeasure (torusMeasureV W) := by
  unfold torusMeasureV; infer_instance

def toTorusV {W : Type*} (θ : W → ℝ) : W → S1 := fun v => (θ v : S1)

lemma measurePreserving_toTorusV (W : Type*) [Fintype W] :
    MeasurePreserving (toTorusV (W := W)) (angleProdMeasure W) (torusMeasureV W) :=
  measurePreserving_pi (fun _ : W => circleAngleLaw)
    (fun _ : W => AddCircle.haarAddCircle (T := 2 * Real.pi))
    (fun _ => measurePreserving_mk_circleAngleLaw)

lemma integral_angleProd_shift {V : Type*} [Fintype V]
    {ΦS : (V → S1) → ℝ} (hΦS : Continuous ΦS) (φ : ℝ) :
    ∫ θ, ΦS (toTorusV (fun v => θ v - φ)) ∂(angleProdMeasure V) =
      ∫ θ, ΦS (toTorusV θ) ∂(angleProdMeasure V) := by
  have hmp := measurePreserving_toTorusV V
  have hR : ∫ θ, ΦS (toTorusV θ) ∂(angleProdMeasure V) = ∫ z, ΦS z ∂(torusMeasureV V) := by
    have hm := integral_map (μ := angleProdMeasure V) hmp.measurable.aemeasurable
      (f := ΦS) (by rw [hmp.map_eq]; exact hΦS.aestronglyMeasurable)
    rw [hmp.map_eq] at hm; exact hm.symm
  let c : S1 := (φ : S1)
  let sh : (V → S1) → (V → S1) := fun z v => z v + (-c)
  have hsh_cont : Continuous sh := continuous_pi fun v => (continuous_apply v).add continuous_const
  have hsh_mp : MeasurePreserving sh (torusMeasureV V) (torusMeasureV V) :=
    measurePreserving_pi _ _ fun _ =>
      ⟨(continuous_id.add continuous_const).measurable, map_add_right_eq_self _ (-c)⟩
  have hfun : (fun θ : V → ℝ => ΦS (toTorusV (fun v => θ v - φ))) =
      fun θ => ΦS (sh (toTorusV θ)) := by
    funext θ; rfl
  rw [hfun, hR]
  have hm1 := integral_map (μ := angleProdMeasure V) hmp.measurable.aemeasurable
    (f := fun z => ΦS (sh z)) (by rw [hmp.map_eq]; exact (hΦS.comp hsh_cont).aestronglyMeasurable)
  rw [hmp.map_eq] at hm1
  rw [← hm1]
  have hm2 := integral_map (μ := torusMeasureV V) hsh_mp.measurable.aemeasurable
    (f := ΦS) (by rw [hsh_mp.map_eq]; exact hΦS.aestronglyMeasurable)
  rw [hsh_mp.map_eq] at hm2
  exact hm2.symm

lemma angleProdMeasure_sumUnit_eq {V : Type*} [Fintype V] :
    ((angleProdMeasure V).prod circleAngleLaw).map
      (fun p : (V → ℝ) × ℝ => Sum.elim p.1 (fun _ => p.2)) =
    angleProdMeasure (V ⊕ Unit) := by
  let unsplit : (V → ℝ) × ℝ → (V ⊕ Unit → ℝ) := fun p => Sum.elim p.1 (fun _ => p.2)
  have hunsplit_m : Measurable unsplit :=
    measurable_pi_iff.mpr fun x =>
      Sum.casesOn x (fun v => (measurable_pi_apply v).comp measurable_fst) (fun _ => measurable_snd)
  symm
  unfold angleProdMeasure
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hunsplit_m (MeasurableSet.univ_pi hs)]
  have hpre : unsplit ⁻¹' Set.univ.pi s =
      (Set.univ.pi (fun v : V => s (Sum.inl v))) ×ˢ (s (Sum.inr ())) := by
    ext ⟨θ, φ⟩
    simp only [unsplit, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    exact ⟨fun h => ⟨fun v => h (Sum.inl v), h (Sum.inr ())⟩,
      fun ⟨h1, h2⟩ x => Sum.casesOn x h1 (fun u => by cases u; exact h2)⟩
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Fintype.prod_sum_type]
  congr 1
  exact (Fintype.prod_unique (fun a₂ : Unit => circleAngleLaw (s (Sum.inr a₂)))).symm

lemma planarEnergy_ghost_eq {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ) (θ : V → ℝ) (φ : ℝ) :
    planarEnergy (ghostEdges E) (ghostCoupling E J h) 0 0 (Sum.elim θ (fun _ => φ)) =
      planarEnergy E J h 0 (fun v => θ v - φ) := by
  unfold planarEnergy ghostEdges
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, sub_zero]
  rw [Finset.sum_union (ghostEdges_disjoint E),
    Finset.sum_image (fun e₁ _ e₂ _ h => Sym2.map.injective Sum.inl_injective h),
    Finset.sum_image (fun v₁ _ v₂ _ h => by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Sum.inl.inj h1
      · exact (Sum.inl_ne_inr h1).elim)]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun e he => ?_
    refine Sym2.ind (fun u v => ?_) e he
    intro huv
    simp only [Sym2.map_mk, ghostCoupling, Sym2.lift_mk, huv, ↓reduceIte, edgeCos, Sum.elim_inl]
    congr 2; ring
  · refine Finset.sum_congr rfl fun v _ => ?_
    simp [ghostCoupling, edgeCos]

lemma planar_ghost_integral_eq {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (psip : (V ⊕ Unit → ℝ) → ℝ) (ψ : (V → ℝ) → ℝ) (ΦS : (V → S1) → ℝ)
    (hpsip_cont : Continuous psip) (hΦS_cont : Continuous ΦS)
    (hψ_match : ∀ (θ : V → ℝ) (φ : ℝ),
      psip (Sum.elim θ (fun _ => φ)) = ψ (fun v => θ v - φ))
    (hΦS_eq : ∀ θ : V → ℝ, Real.exp (planarEnergy E J h 0 θ) * ψ θ = ΦS (toTorusV θ)) :
    (∫ thetap, Real.exp (planarEnergy (ghostEdges E) (ghostCoupling E J h) 0 0 thetap) * psip thetap
      ∂(angleProdMeasure (V ⊕ Unit))) =
    (∫ θ, Real.exp (planarEnergy E J h 0 θ) * ψ θ ∂(angleProdMeasure V)) := by
  let unsplit : (V → ℝ) × ℝ → (V ⊕ Unit → ℝ) := fun p => Sum.elim p.1 (fun _ => p.2)
  have hunsplit_cont : Continuous unsplit :=
    continuous_pi fun x =>
      Sum.casesOn x (fun v => (continuous_apply v).comp continuous_fst) (fun _ => continuous_snd)
  have hint_cont : Continuous (fun thetap =>
      Real.exp (planarEnergy (ghostEdges E) (ghostCoupling E J h) 0 0 thetap) * psip thetap) :=
    (Real.continuous_exp.comp (continuous_planarEnergy_full _ _ 0 0)).mul hpsip_cont
  rw [← angleProdMeasure_sumUnit_eq,
    integral_map hunsplit_cont.measurable.aemeasurable
      (by rw [angleProdMeasure_sumUnit_eq]; exact hint_cont.aestronglyMeasurable)]
  have hprod_int : Integrable
      (fun p : (V → ℝ) × ℝ =>
        Real.exp (planarEnergy (ghostEdges E) (ghostCoupling E J h) 0 0 (unsplit p)) *
          psip (unsplit p))
      ((angleProdMeasure V).prod circleAngleLaw) := by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hΦS_cont.continuousOn
    refine Integrable.of_bound (hint_cont.comp hunsplit_cont).aestronglyMeasurable M
      (Eventually.of_forall fun ⟨θ, φ⟩ => ?_)
    dsimp [unsplit]
    rw [planarEnergy_ghost_eq, hψ_match, hΦS_eq]
    exact hM _ (Set.mem_univ _)
  rw [integral_prod_symm _ hprod_int]
  have hslice : ∀ φ : ℝ,
      ∫ θ, Real.exp (planarEnergy (ghostEdges E) (ghostCoupling E J h) 0 0 (unsplit (θ, φ))) *
        psip (unsplit (θ, φ)) ∂(angleProdMeasure V) =
      ∫ θ, Real.exp (planarEnergy E J h 0 θ) * ψ θ ∂(angleProdMeasure V) := by
    intro φ
    dsimp [unsplit]
    simp_rw [planarEnergy_ghost_eq, hψ_match, hΦS_eq]
    exact integral_angleProd_shift hΦS_cont φ
  simp_rw [hslice, integral_const, probReal_univ, one_smul]

def circleCosS1 : S1 → ℝ := Real.cos_periodic.lift
lemma continuous_circleCosS1 : Continuous circleCosS1 := Real.continuous_cos.quotient_liftOn' _
@[simp] lemma circleCosS1_coe (x : ℝ) : circleCosS1 (x : S1) = Real.cos x := rfl
lemma circleCosS1_neg (z : S1) : circleCosS1 (-z) = circleCosS1 z := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [← QuotientAddGroup.mk_neg, circleCosS1_coe, circleCosS1_coe, Real.cos_neg]

def torusEdgeCosV {W : Type*} (z : W → S1) : Sym2 W → ℝ :=
  Sym2.lift ⟨fun u v => circleCosS1 (z u - z v), fun u v => by
    dsimp; rw [← circleCosS1_neg, neg_sub]⟩

lemma continuous_torusEdgeCosV {W : Type*} (e : Sym2 W) :
    Continuous (fun z : W → S1 => torusEdgeCosV z e) :=
  Sym2.ind (fun u v => continuous_circleCosS1.comp ((continuous_apply u).sub (continuous_apply v))) e

lemma torusEdgeCosV_toTorusV {W : Type*} (θ : W → ℝ) (e : Sym2 W) :
    torusEdgeCosV (toTorusV θ) e = edgeCos θ e := by
  refine Sym2.ind (fun u v => ?_) e
  change circleCosS1 ((θ u : S1) - (θ v : S1)) = Real.cos (θ u - θ v)
  rw [← QuotientAddGroup.mk_sub, circleCosS1_coe]

def torusEnergyV {V : Type*} [Fintype V] (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (z : V → S1) : ℝ :=
  (∑ e ∈ E, J e * torusEdgeCosV z e) + ∑ v : V, h v * circleCosS1 (z v)

lemma continuous_torusEnergyV {V : Type*} [Fintype V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ) :
    Continuous (torusEnergyV E J h) :=
  (continuous_finsetSum E fun e _ => continuous_const.mul (continuous_torusEdgeCosV e)).add
    (continuous_finsetSum Finset.univ fun v _ =>
      continuous_const.mul (continuous_circleCosS1.comp (continuous_apply v)))

lemma torusEnergyV_toTorusV {V : Type*} [Fintype V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ) (θ : V → ℝ) :
    torusEnergyV E J h (toTorusV θ) = planarEnergy E J h 0 θ := by
  unfold torusEnergyV planarEnergy
  refine congrArg₂ (· + ·) ?_ ?_
  · exact Finset.sum_congr rfl fun e _ => by rw [torusEdgeCosV_toTorusV]
  · exact Finset.sum_congr rfl fun v _ => by simp [toTorusV, sub_zero]

lemma planarZ_ghost_eq {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ) :
    planarZ (ghostEdges E) (ghostCoupling E J h) 0 0 = planarZ E J h 0 := by
  have h := planar_ghost_integral_eq E J h (fun _ => 1) (fun _ => 1)
    (fun z => Real.exp (torusEnergyV E J h z))
    continuous_const (Real.continuous_exp.comp (continuous_torusEnergyV E J h))
    (fun _ _ => rfl)
    (fun θ => by simp [torusEnergyV_toTorusV])
  simpa [planarZ] using h

lemma planarExpect_ghost_edgeCos {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ) (e : Sym2 V) :
    planarExpect (ghostEdges E) (ghostCoupling E J h) 0 0
      (fun thetap => edgeCos thetap (Sym2.map Sum.inl e)) =
    planarExpect E J h 0 (fun θ => edgeCos θ e) := by
  unfold planarExpect
  rw [planarZ_ghost_eq]
  congr 1
  exact planar_ghost_integral_eq E J h
    (fun thetap => edgeCos thetap (Sym2.map Sum.inl e))
    (fun θ => edgeCos θ e)
    (fun z => Real.exp (torusEnergyV E J h z) * torusEdgeCosV z e)
    (continuous_edgeCos _)
    ((Real.continuous_exp.comp (continuous_torusEnergyV E J h)).mul (continuous_torusEdgeCosV e))
    (fun θ φ => by
      refine Sym2.ind (fun u v => ?_) e
      simp only [Sym2.map_mk, edgeCos, Sym2.lift_mk, Sum.elim_inl]
      congr 1; ring)
    (fun θ => by rw [torusEnergyV_toTorusV, torusEdgeCosV_toTorusV])

lemma planarExpect_ghost_siteCos {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ) (v : V) :
    planarExpect (ghostEdges E) (ghostCoupling E J h) 0 0
      (fun thetap => edgeCos thetap s(Sum.inl v, Sum.inr ())) =
    planarExpect E J h 0 (fun θ => Real.cos (θ v)) := by
  unfold planarExpect
  rw [planarZ_ghost_eq]
  congr 1
  exact planar_ghost_integral_eq E J h
    (fun thetap => edgeCos thetap s(Sum.inl v, Sum.inr ()))
    (fun θ => Real.cos (θ v))
    (fun z => Real.exp (torusEnergyV E J h z) * circleCosS1 (z v))
    (continuous_edgeCos _)
    ((Real.continuous_exp.comp (continuous_torusEnergyV E J h)).mul
      (continuous_circleCosS1.comp (continuous_apply v)))
    (fun θ φ => by simp [edgeCos])
    (fun θ => by rw [torusEnergyV_toTorusV]; simp [toTorusV])

/-- Raising nonnegative couplings in zero-field Planar XY increases every `edgeCos` expectation. -/
lemma planarExpect_zero_edgeCos_mono_J {W : Type*} [Fintype W] [DecidableEq W]
    (E : Finset (Sym2 W)) (J₁ J₂ : Sym2 W → ℝ)
    (hJ₁ : ∀ e ∈ E, 0 ≤ J₁ e) (hJ : ∀ e ∈ E, J₁ e ≤ J₂ e) (e₀ : Sym2 W) :
    planarExpect E J₁ 0 0 (fun θ => edgeCos θ e₀) ≤
      planarExpect E J₂ 0 0 (fun θ => edgeCos θ e₀) := by
  let Jt : ℝ → Sym2 W → ℝ := fun t e => (1 - t) * J₁ e + t * J₂ e
  let J' : ℝ → Sym2 W → ℝ := fun _ e => J₂ e - J₁ e
  have hderiv : ∀ t : ℝ, HasDerivAt
      (fun s => planarExpect E (Jt s) 0 0 (fun θ => edgeCos θ e₀))
      (∑ e ∈ E,
        (planarExpect E (Jt t) 0 0 (fun θ => edgeCos θ e₀ * edgeCos θ e) -
          planarExpect E (Jt t) 0 0 (fun θ => edgeCos θ e₀) *
            planarExpect E (Jt t) 0 0 (fun θ => edgeCos θ e)) * J' t e) t := by
    intro t
    refine hasDerivAt_planarExpect_edgeCos_zero E Jt J' e₀ (t - 1) (t + 1) t
      (by linarith) (by linarith)
      (fun e => (|t| + 2) * (|J₁ e| + |J₂ e|))
      (fun e => |J₂ e - J₁ e|)
      (fun s _ e _ => ?_) (fun s hs e _ => ?_) (fun _ _ e _ => le_rfl)
    · have h1 : HasDerivAt (fun y : ℝ => (1 - y) * J₁ e) (-J₁ e) s := by
        simpa using ((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)).mul_const (J₁ e)
      have h2 : HasDerivAt (fun y : ℝ => y * J₂ e) (J₂ e) s := by
        simpa using (hasDerivAt_id s).mul_const (J₂ e)
      convert h1.fun_add h2 using 1; dsimp [J']; ring
    · dsimp [Jt]
      have hs_abs : |s| ≤ |t| + 1 := by
        rw [abs_le]; constructor <;> linarith [hs.1, hs.2, le_abs_self t, neg_le_abs t]
      have h1s : |1 - s| ≤ |t| + 2 := by
        rw [abs_le]; constructor <;> linarith [hs.1, hs.2, le_abs_self t, neg_le_abs t]
      calc |(1 - s) * J₁ e + s * J₂ e|
          ≤ |1 - s| * |J₁ e| + |s| * |J₂ e| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ (|t| + 2) * |J₁ e| + (|t| + 2) * |J₂ e| :=
            add_le_add (mul_le_mul_of_nonneg_right h1s (abs_nonneg _))
              (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
        _ = (|t| + 2) * (|J₁ e| + |J₂ e|) := by ring
  have hmono : MonotoneOn (fun s => planarExpect E (Jt s) 0 0 (fun θ => edgeCos θ e₀)) (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact fun t _ => (hderiv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht01 := interior_subset ht
      rw [(hderiv t).deriv]
      have hJt_nn : ∀ e ∈ E, 0 ≤ Jt t e := fun e he => by
        dsimp [Jt]; nlinarith [hJ₁ e he, hJ e he, ht01.1, ht01.2]
      refine Finset.sum_nonneg fun e he => mul_nonneg ?_ (sub_nonneg.mpr (hJ e he))
      exact sub_nonneg.mpr (planar_cos_cov_nonneg E (Jt t) 0 hJt_nn (fun _ => le_rfl) e₀ e)
  have h01 := hmono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  have h0 : Jt 0 = J₁ := by ext e; simp [Jt]
  have h1 : Jt 1 = J₂ := by ext e; simp [Jt]
  simpa [h0, h1] using h01

lemma planarExpect_edgeCos_mono_field {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h₁ h₂ : V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (hh₁ : ∀ v, 0 ≤ h₁ v) (hh : ∀ v, h₁ v ≤ h₂ v) (e : Sym2 V) :
    planarExpect E J h₁ 0 (fun θ => edgeCos θ e) ≤
      planarExpect E J h₂ 0 (fun θ => edgeCos θ e) := by
  rw [← planarExpect_ghost_edgeCos E J h₁ e, ← planarExpect_ghost_edgeCos E J h₂ e]
  refine planarExpect_zero_edgeCos_mono_J (ghostEdges E)
    (ghostCoupling E J h₁) (ghostCoupling E J h₂)
    (fun ep _ => ghostCoupling_nonneg E J h₁ hJ hh₁ ep) ?_ _
  intro ep _
  refine Sym2.ind (fun a b => ?_) ep
  cases a with
  | inl u => cases b with | inl _ => exact le_rfl | inr _ => exact hh u
  | inr _ => cases b with | inl w => exact hh w | inr _ => exact le_rfl

lemma planarExpect_cos_mono_field {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h₁ h₂ : V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (hh₁ : ∀ v, 0 ≤ h₁ v) (hh : ∀ v, h₁ v ≤ h₂ v) (v : V) :
    planarExpect E J h₁ 0 (fun θ => Real.cos (θ v)) ≤
      planarExpect E J h₂ 0 (fun θ => Real.cos (θ v)) := by
  rw [← planarExpect_ghost_siteCos E J h₁ v, ← planarExpect_ghost_siteCos E J h₂ v]
  refine planarExpect_zero_edgeCos_mono_J (ghostEdges E)
    (ghostCoupling E J h₁) (ghostCoupling E J h₂)
    (fun ep _ => ghostCoupling_nonneg E J h₁ hJ hh₁ ep) ?_ _
  intro ep _
  refine Sym2.ind (fun a b => ?_) ep
  cases a with
  | inl u => cases b with | inl _ => exact le_rfl | inr _ => exact hh u
  | inr _ => cases b with | inl w => exact hh w | inr _ => exact le_rfl

lemma planarExpect_edgeCos_abs_le {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h_b h_ref α : V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (hh_b : ∀ v, 0 ≤ h_b v) (hh_le : ∀ v, h_b v ≤ h_ref v) (e : Sym2 V) :
    |planarExpect E J h_b α (fun θ => edgeCos θ e)| ≤
      planarExpect E J h_ref 0 (fun θ => edgeCos θ e) := by
  refine Sym2.ind (fun u w => ?_) e
  let k : V → ℤ := fun v => (if v = u then 1 else 0) - (if v = w then 1 else 0)
  have hcharge : ∀ θ : V → ℝ, ∑ v : V, (k v : ℝ) * θ v = θ u - θ w := by
    intro θ
    calc ∑ v : V, (k v : ℝ) * θ v
        = (∑ v : V, if v = u then θ v else 0) - (∑ v : V, if v = w then θ v else 0) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          dsimp [k]; split_ifs <;> push_cast <;> ring
      _ = θ u - θ w := by simp
  have hf := planar_fourier_boundary_le_aligned E J h_b α hJ hh_b k 0
  have heq1 : (fun θ : V → ℝ => Real.cos ((∑ v : V, (k v : ℝ) * θ v) + 0)) =
      fun θ => edgeCos θ s(u, w) := by ext θ; simp [hcharge, edgeCos]
  have heq0 : (fun θ : V → ℝ => Real.cos (∑ v : V, (k v : ℝ) * θ v)) =
      fun θ => edgeCos θ s(u, w) := by ext θ; simp [hcharge, edgeCos]
  rw [heq1, heq0] at hf
  exact hf.trans (planarExpect_edgeCos_mono_field E J h_b h_ref hJ hh_b hh_le s(u, w))

lemma planarExpect_siteCos_abs_le {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h_b h_ref α : V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (hh_b : ∀ v, 0 ≤ h_b v) (hh_le : ∀ v, h_b v ≤ h_ref v) (v : V) :
    |planarExpect E J h_b α (fun θ => Real.cos (θ v - α v))| ≤
      planarExpect E J h_ref 0 (fun θ => Real.cos (θ v)) := by
  let k : V → ℤ := fun u => if u = v then 1 else 0
  have hcharge : ∀ θ : V → ℝ, ∑ u : V, (k u : ℝ) * θ u = θ v := by
    intro θ
    calc ∑ u : V, (k u : ℝ) * θ u = ∑ u : V, if u = v then θ u else 0 :=
          Finset.sum_congr rfl fun u _ => by dsimp [k]; split_ifs <;> simp
      _ = θ v := by simp
  have hf := planar_fourier_boundary_le_aligned E J h_b α hJ hh_b k (-α v)
  have heq1 : (fun θ : V → ℝ => Real.cos ((∑ u : V, (k u : ℝ) * θ u) + (-α v))) =
      fun θ => Real.cos (θ v - α v) := by ext θ; rw [hcharge, sub_eq_add_neg]
  have heq0 : (fun θ : V → ℝ => Real.cos (∑ u : V, (k u : ℝ) * θ u)) =
      fun θ => Real.cos (θ v) := by ext θ; rw [hcharge]
  rw [heq1, heq0] at hf
  exact hf.trans (planarExpect_cos_mono_field E J h_b h_ref hJ hh_b hh_le v)

/-! ### Mixed partial nonnegativity and lattice supermodularity of aligned reference weights -/

lemma update_mem_Ioo_pi {W : Type*} [DecidableEq W]
    {r : W → ℝ} (hr : ∀ x : W, 0 < r x ∧ r x < 1) (j : W) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ x : W, 0 < Function.update r j s x ∧ Function.update r j s x < 1 := by
  intro x
  by_cases hxj : x = j
  · subst hxj; simpa using hs
  · simpa [Function.update_of_ne hxj] using hr x

lemma hasDerivAt_isingFactor_coord_gen {W : Type*} [Fintype W] [DecidableEq W]
    (E : Finset (Sym2 W)) (Ksub : Sym2 W → ℝ) (g g' : ℝ → ℝ)
    (hg : ∀ s : ℝ, 0 < s → s < 1 → HasDerivAt g (g' s) s)
    (r : W → ℝ) (hr : ∀ x : W, 0 < r x ∧ r x < 1) (j : W) :
    HasDerivAt
      (fun s : ℝ =>
        Real.log (isingZ E (fun e => Ksub e *
          edgeValProd (fun x => g (Function.update r j s x)) e) 0))
      (∑ e ∈ E,
        isingExpect E (fun e' => Ksub e' * edgeValProd (fun x => g (r x)) e') 0
          (fun σ => edgeSpin σ e) *
        (Ksub e * edgeProdD1 g g' j r e)) (r j) := by
  have h1 := hasDerivAt_log_isingZ_full E
    (fun s e => Ksub e * edgeValProd (fun x => g (Function.update r j s x)) e)
    (fun e => Ksub e * edgeProdD1 g g' j r e)
    (fun _ => 0) 0 (r j)
    (fun e _ => by
      have hd := hasDerivAt_edgeValProd g g' j r (r j) (hg (r j) (hr j).1 (hr j).2) e
      rw [Function.update_eq_self] at hd
      exact hd.const_mul (Ksub e))
    (fun _ => hasDerivAt_const _ 0)
  simpa only [Function.update_eq_self, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] using h1

lemma hasDerivAt_isingFactor_mixed_gen {W : Type*} [Fintype W] [DecidableEq W]
    (E : Finset (Sym2 W)) (Ksub : Sym2 W → ℝ) (g g' : ℝ → ℝ)
    (hg : ∀ s : ℝ, 0 < s → s < 1 → HasDerivAt g (g' s) s)
    (r : W → ℝ) (hr : ∀ x : W, 0 < r x ∧ r x < 1) (i j : W) (hij : i ≠ j) :
    let Jg : (W → ℝ) → Sym2 W → ℝ := fun r' e => Ksub e * edgeValProd (fun x => g (r' x)) e
    HasDerivAt
      (fun s : ℝ =>
        partialDerivAt (fun r' => Real.log (isingZ E (Jg r') 0)) j (Function.update r i s))
      ((∑ e ∈ E, isingExpect E (Jg r) 0 (fun σ => edgeSpin σ e) *
          (Ksub e * edgeProdD2 g' i j r e)) +
        ∑ e₂ ∈ E, ∑ e₁ ∈ E,
          (isingExpect E (Jg r) 0 (fun σ => edgeSpin σ e₂ * edgeSpin σ e₁) -
            isingExpect E (Jg r) 0 (fun σ => edgeSpin σ e₂) *
              isingExpect E (Jg r) 0 (fun σ => edgeSpin σ e₁)) *
          (Ksub e₁ * edgeProdD1 g g' i r e₁) *
          (Ksub e₂ * edgeProdD1 g g' j r e₂)) (r i) := by
  intro Jg
  let G (r' : W → ℝ) : ℝ :=
    ∑ e₂ ∈ E, isingExpect E (Jg r') 0 (fun σ => edgeSpin σ e₂) *
      (Ksub e₂ * edgeProdD1 g g' j r' e₂)
  have hev : (fun s : ℝ => partialDerivAt (fun r' => Real.log (isingZ E (Jg r') 0)) j
      (Function.update r i s)) =ᶠ[nhds (r i)]
      (fun s : ℝ => G (Function.update r i s)) := by
    refine Filter.eventually_of_mem (Ioo_mem_nhds (hr i).1 (hr i).2) fun s hs =>
      (hasDerivAt_isingFactor_coord_gen E Ksub g g' hg
        (Function.update r i s) (update_mem_Ioo_pi hr i hs) j).deriv
  have hG_deriv : HasDerivAt (fun s : ℝ => G (Function.update r i s))
      ((∑ e ∈ E, isingExpect E (Jg r) 0 (fun σ => edgeSpin σ e) *
          (Ksub e * edgeProdD2 g' i j r e)) +
        ∑ e₂ ∈ E, ∑ e₁ ∈ E,
          (isingExpect E (Jg r) 0 (fun σ => edgeSpin σ e₂ * edgeSpin σ e₁) -
            isingExpect E (Jg r) 0 (fun σ => edgeSpin σ e₂) *
              isingExpect E (Jg r) 0 (fun σ => edgeSpin σ e₁)) *
          (Ksub e₁ * edgeProdD1 g g' i r e₁) *
          (Ksub e₂ * edgeProdD1 g g' j r e₂)) (r i) := by
    have hterm : ∀ e₂ ∈ E, HasDerivAt
        (fun s : ℝ =>
          isingExpect E (Jg (Function.update r i s)) 0 (fun σ => edgeSpin σ e₂) *
            (Ksub e₂ * edgeProdD1 g g' j (Function.update r i s) e₂))
        ((∑ e₁ ∈ E,
            (isingExpect E (Jg r) 0 (fun σ => edgeSpin σ e₂ * edgeSpin σ e₁) -
              isingExpect E (Jg r) 0 (fun σ => edgeSpin σ e₂) *
                isingExpect E (Jg r) 0 (fun σ => edgeSpin σ e₁)) *
            (Ksub e₁ * edgeProdD1 g g' i r e₁)) *
          (Ksub e₂ * edgeProdD1 g g' j r e₂) +
          isingExpect E (Jg r) 0 (fun σ => edgeSpin σ e₂) *
            (Ksub e₂ * edgeProdD2 g' i j r e₂)) (r i) := by
      intro e₂ _
      have hexp : HasDerivAt
          (fun s : ℝ => isingExpect E (Jg (Function.update r i s)) 0 (fun σ => edgeSpin σ e₂))
          (∑ e₁ ∈ E,
            (isingExpect E (Jg r) 0 (fun σ => edgeSpin σ e₂ * edgeSpin σ e₁) -
              isingExpect E (Jg r) 0 (fun σ => edgeSpin σ e₂) *
                isingExpect E (Jg r) 0 (fun σ => edgeSpin σ e₁)) *
            (Ksub e₁ * edgeProdD1 g g' i r e₁)) (r i) := by
        have h1 := hasDerivAt_isingExpect_zero E (fun s => Jg (Function.update r i s))
          (fun e₁ => Ksub e₁ * edgeProdD1 g g' i r e₁) (fun σ => edgeSpin σ e₂) (r i)
          (fun e₁ _ => by
            have hd := hasDerivAt_edgeValProd g g' i r (r i) (hg (r i) (hr i).1 (hr i).2) e₁
            rw [Function.update_eq_self] at hd
            exact hd.const_mul (Ksub e₁))
        simpa only [Function.update_eq_self] using h1
      have hd1 : HasDerivAt
          (fun s : ℝ => Ksub e₂ * edgeProdD1 g g' j (Function.update r i s) e₂)
          (Ksub e₂ * edgeProdD2 g' i j r e₂) (r i) := by
        have hd := hasDerivAt_edgeProdD1 g g' i j hij r (r i) (hg (r i) (hr i).1 (hr i).2) e₂
        rw [Function.update_eq_self] at hd
        exact hd.const_mul (Ksub e₂)
      simpa only [Function.update_eq_self] using hexp.fun_mul hd1
    convert HasDerivAt.fun_sum hterm using 1
    rw [Finset.sum_add_distrib, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun e₂ _ => by rw [Finset.sum_mul]
  exact hG_deriv.congr_of_eventuallyEq hev

lemma hasDerivAt_planarFactor_J2_coord_gen {W : Type*} [Fintype W] [DecidableEq W]
    (E : Finset (Sym2 W)) (Ksub : Sym2 W → ℝ)
    (r : W → ℝ) (hr : ∀ x : W, 0 < r x ∧ r x < 1) (j : W) :
    HasDerivAt
      (fun s : ℝ =>
        Real.log (planarZ E (fun e => Ksub e *
          edgeValProd (fun x => qFun (Function.update r j s x)) e) 0 0))
      (∑ e ∈ E,
        planarExpect E (fun e' => Ksub e' * edgeValProd (fun x => qFun (r x)) e') 0 0
          (fun θ => edgeCos θ e) *
        (Ksub e * edgeProdD1 qFun qDeriv j r e)) (r j) := by
  let a := r j / 2
  let b := (r j + 1) / 2
  have ha0 : 0 < a := by dsimp [a]; linarith [(hr j).1]
  have har : a < r j := by dsimp [a]; linarith [(hr j).1]
  have hrb : r j < b := by dsimp [b]; linarith [(hr j).2]
  have hb1 : b < 1 := by dsimp [b]; linarith [(hr j).2]
  let Mq : ℝ := 1 / Real.sqrt (1 - b ^ 2)
  have hMq : 0 ≤ Mq := div_nonneg zero_le_one (Real.sqrt_nonneg _)
  have h1 := hasDerivAt_log_planarZ_full E
    (fun s e => Ksub e * edgeValProd (fun x => qFun (Function.update r j s x)) e)
    (fun s e => Ksub e * edgeProdD1 qFun qDeriv j (Function.update r j s) e)
    (fun _ => 0) (fun _ => 0) 0 a b (r j) har hrb
    (fun e => |Ksub e|) (fun e => |Ksub e| * (2 * (1 * Mq))) (fun _ => 0) (fun _ => 0)
    (fun s hs e _ => by
      have hs0 : 0 < s := lt_of_lt_of_le ha0 hs.1
      have hs1 : s < 1 := lt_of_le_of_lt hs.2 hb1
      exact (hasDerivAt_edgeValProd qFun qDeriv j r s (hasDerivAt_qFun s hs0 hs1) e).const_mul (Ksub e))
    (fun s _ _ => hasDerivAt_const s 0)
    (fun s hs e _ => by
      have hr' := update_mem_Ioo_pi hr j ⟨lt_of_lt_of_le ha0 hs.1, lt_of_le_of_lt hs.2 hb1⟩
      rw [abs_mul]
      calc |Ksub e| * |edgeValProd (fun x => qFun (Function.update r j s x)) e|
          ≤ |Ksub e| * (1 * 1) := mul_le_mul_of_nonneg_left
              (edgeValProd_abs_le _ 1 zero_le_one (fun x => qFun_abs_le_one _ (hr' x).1 (hr' x).2) e)
              (abs_nonneg _)
        _ = |Ksub e| := by ring)
    (fun s hs e _ => by
      have hr' := update_mem_Ioo_pi hr j ⟨lt_of_lt_of_le ha0 hs.1, lt_of_le_of_lt hs.2 hb1⟩
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine edgeProdD1_abs_le qFun qDeriv j (Function.update r j s) 1 Mq zero_le_one hMq
        (fun x => qFun_abs_le_one _ (hr' x).1 (hr' x).2) ?_ e
      simpa only [Function.update_self] using qDeriv_abs_le_on_Icc ha0 hb1 hs)
    (fun _ _ _ => by simp) (fun _ _ _ => by simp)
  simpa only [Function.update_eq_self, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] using h1

lemma hasDerivAt_planarFactor_J2_mixed_gen {W : Type*} [Fintype W] [DecidableEq W]
    (E : Finset (Sym2 W)) (Ksub : Sym2 W → ℝ)
    (r : W → ℝ) (hr : ∀ x : W, 0 < r x ∧ r x < 1) (i j : W) (hij : i ≠ j) :
    let J₂ : (W → ℝ) → Sym2 W → ℝ := fun r' e => Ksub e * edgeValProd (fun x => qFun (r' x)) e
    HasDerivAt
      (fun s : ℝ =>
        partialDerivAt (fun r' => Real.log (planarZ E (J₂ r') 0 0)) j (Function.update r i s))
      ((∑ e ∈ E, planarExpect E (J₂ r) 0 0 (fun θ => edgeCos θ e) *
          (Ksub e * edgeProdD2 qDeriv i j r e)) +
        ∑ e₂ ∈ E, ∑ e₁ ∈ E,
          (planarExpect E (J₂ r) 0 0 (fun θ => edgeCos θ e₂ * edgeCos θ e₁) -
            planarExpect E (J₂ r) 0 0 (fun θ => edgeCos θ e₂) *
              planarExpect E (J₂ r) 0 0 (fun θ => edgeCos θ e₁)) *
          (Ksub e₁ * edgeProdD1 qFun qDeriv i r e₁) *
          (Ksub e₂ * edgeProdD1 qFun qDeriv j r e₂)) (r i) := by
  intro J₂
  let G (r' : W → ℝ) : ℝ :=
    ∑ e₂ ∈ E, planarExpect E (J₂ r') 0 0 (fun θ => edgeCos θ e₂) *
      (Ksub e₂ * edgeProdD1 qFun qDeriv j r' e₂)
  have hev : (fun s : ℝ => partialDerivAt (fun r' => Real.log (planarZ E (J₂ r') 0 0)) j
      (Function.update r i s)) =ᶠ[nhds (r i)]
      (fun s : ℝ => G (Function.update r i s)) := by
    refine Filter.eventually_of_mem (Ioo_mem_nhds (hr i).1 (hr i).2) fun s hs =>
      (hasDerivAt_planarFactor_J2_coord_gen E Ksub
        (Function.update r i s) (update_mem_Ioo_pi hr i hs) j).deriv
  let a := r i / 2
  let b := (r i + 1) / 2
  have ha0 : 0 < a := by dsimp [a]; linarith [(hr i).1]
  have har : a < r i := by dsimp [a]; linarith [(hr i).1]
  have hrb : r i < b := by dsimp [b]; linarith [(hr i).2]
  have hb1 : b < 1 := by dsimp [b]; linarith [(hr i).2]
  let Mq : ℝ := 1 / Real.sqrt (1 - b ^ 2)
  have hMq : 0 ≤ Mq := div_nonneg zero_le_one (Real.sqrt_nonneg _)
  have hG_deriv : HasDerivAt (fun s : ℝ => G (Function.update r i s))
      ((∑ e ∈ E, planarExpect E (J₂ r) 0 0 (fun θ => edgeCos θ e) *
          (Ksub e * edgeProdD2 qDeriv i j r e)) +
        ∑ e₂ ∈ E, ∑ e₁ ∈ E,
          (planarExpect E (J₂ r) 0 0 (fun θ => edgeCos θ e₂ * edgeCos θ e₁) -
            planarExpect E (J₂ r) 0 0 (fun θ => edgeCos θ e₂) *
              planarExpect E (J₂ r) 0 0 (fun θ => edgeCos θ e₁)) *
          (Ksub e₁ * edgeProdD1 qFun qDeriv i r e₁) *
          (Ksub e₂ * edgeProdD1 qFun qDeriv j r e₂)) (r i) := by
    have hterm : ∀ e₂ ∈ E, HasDerivAt
        (fun s : ℝ =>
          planarExpect E (J₂ (Function.update r i s)) 0 0 (fun θ => edgeCos θ e₂) *
            (Ksub e₂ * edgeProdD1 qFun qDeriv j (Function.update r i s) e₂))
        ((∑ e₁ ∈ E,
            (planarExpect E (J₂ r) 0 0 (fun θ => edgeCos θ e₂ * edgeCos θ e₁) -
              planarExpect E (J₂ r) 0 0 (fun θ => edgeCos θ e₂) *
                planarExpect E (J₂ r) 0 0 (fun θ => edgeCos θ e₁)) *
            (Ksub e₁ * edgeProdD1 qFun qDeriv i r e₁)) *
          (Ksub e₂ * edgeProdD1 qFun qDeriv j r e₂) +
          planarExpect E (J₂ r) 0 0 (fun θ => edgeCos θ e₂) *
            (Ksub e₂ * edgeProdD2 qDeriv i j r e₂)) (r i) := by
      intro e₂ _
      have hexp : HasDerivAt
          (fun s : ℝ => planarExpect E (J₂ (Function.update r i s)) 0 0 (fun θ => edgeCos θ e₂))
          (∑ e₁ ∈ E,
            (planarExpect E (J₂ r) 0 0 (fun θ => edgeCos θ e₂ * edgeCos θ e₁) -
              planarExpect E (J₂ r) 0 0 (fun θ => edgeCos θ e₂) *
                planarExpect E (J₂ r) 0 0 (fun θ => edgeCos θ e₁)) *
            (Ksub e₁ * edgeProdD1 qFun qDeriv i r e₁)) (r i) := by
        have h1 := hasDerivAt_planarExpect_edgeCos_zero E
          (fun s => J₂ (Function.update r i s))
          (fun s e₁ => Ksub e₁ * edgeProdD1 qFun qDeriv i (Function.update r i s) e₁)
          e₂ a b (r i) har hrb
          (fun e₁ => |Ksub e₁|) (fun e₁ => |Ksub e₁| * (2 * (1 * Mq)))
          (fun s hs e₁ _ => by
            exact (hasDerivAt_edgeValProd qFun qDeriv i r s
              (hasDerivAt_qFun s (lt_of_lt_of_le ha0 hs.1) (lt_of_le_of_lt hs.2 hb1)) e₁).const_mul (Ksub e₁))
          (fun s hs e₁ _ => by
            have hr' := update_mem_Ioo_pi hr i ⟨lt_of_lt_of_le ha0 hs.1, lt_of_le_of_lt hs.2 hb1⟩
            rw [abs_mul]
            calc |Ksub e₁| * |edgeValProd (fun x => qFun (Function.update r i s x)) e₁|
                ≤ |Ksub e₁| * (1 * 1) := mul_le_mul_of_nonneg_left
                    (edgeValProd_abs_le _ 1 zero_le_one (fun x => qFun_abs_le_one _ (hr' x).1 (hr' x).2) e₁)
                    (abs_nonneg _)
              _ = |Ksub e₁| := by ring)
          (fun s hs e₁ _ => by
            have hr' := update_mem_Ioo_pi hr i ⟨lt_of_lt_of_le ha0 hs.1, lt_of_le_of_lt hs.2 hb1⟩
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            refine edgeProdD1_abs_le qFun qDeriv i (Function.update r i s) 1 Mq zero_le_one hMq
              (fun x => qFun_abs_le_one _ (hr' x).1 (hr' x).2) ?_ e₁
            simpa only [Function.update_self] using qDeriv_abs_le_on_Icc ha0 hb1 hs)
        simpa only [Function.update_eq_self] using h1
      have hd1 : HasDerivAt
          (fun s : ℝ => Ksub e₂ * edgeProdD1 qFun qDeriv j (Function.update r i s) e₂)
          (Ksub e₂ * edgeProdD2 qDeriv i j r e₂) (r i) := by
        have hd := hasDerivAt_edgeProdD1 qFun qDeriv i j hij r (r i)
          (hasDerivAt_qFun (r i) (hr i).1 (hr i).2) e₂
        rw [Function.update_eq_self] at hd
        exact hd.const_mul (Ksub e₂)
      simpa only [Function.update_eq_self] using hexp.fun_mul hd1
    convert HasDerivAt.fun_sum hterm using 1
    rw [Finset.sum_add_distrib, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun e₂ _ => by rw [Finset.sum_mul]
  exact hG_deriv.congr_of_eventuallyEq hev

lemma planar_edgeCos_mean_nonneg {W : Type*} [Fintype W] [DecidableEq W]
    (E : Finset (Sym2 W)) (J : Sym2 W → ℝ) (hJ : ∀ e ∈ E, 0 ≤ J e) (e : Sym2 W) :
    0 ≤ planarExpect E J 0 0 (fun θ => edgeCos θ e) := by
  refine Sym2.ind (fun u v => ?_) e
  let k : W → ℤ := fun w => (if w = u then 1 else 0) - (if w = v then 1 else 0)
  have hk := planar_cos_mean_nonneg E J 0 hJ (fun _ => le_rfl) k
  convert hk using 2
  ext θ; simp only [edgeCos, Sym2.lift_mk]; congr 1
  calc θ u - θ v
      = (∑ w : W, if w = u then θ w else 0) - (∑ w : W, if w = v then θ w else 0) := by simp
    _ = ∑ w : W, ((k w : ℝ) * θ w) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun w _ => ?_
          dsimp [k]; split_ifs <;> push_cast <;> ring

lemma mixedPartial_ising_J1_nonneg_gen {W : Type*} [Fintype W] [DecidableEq W]
    (E : Finset (Sym2 W)) (Ksub : Sym2 W → ℝ) (hK : ∀ e, 0 ≤ Ksub e)
    (r : W → ℝ) (hr : ∀ x : W, 0 < r x ∧ r x < 1) (i j : W) (hij : i ≠ j) :
    0 ≤ mixedPartialDerivAt
          (fun r' : W → ℝ => Real.log (isingZ E (fun e => Ksub e * edgeValProd r' e) 0))
          i j r := by
  have hd := hasDerivAt_isingFactor_mixed_gen E Ksub id (fun _ => (1 : ℝ))
    (fun s _ _ => hasDerivAt_id s) r hr i j hij
  dsimp only [id_eq] at hd
  change 0 ≤ deriv _ (r i)
  rw [hd.deriv]
  have hJ_nn : ∀ e ∈ E, 0 ≤ Ksub e * edgeValProd (fun x => id (r x)) e := fun e _ =>
    mul_nonneg (hK e) (edgeValProd_nonneg r (fun x => (hr x).1.le) e)
  refine add_nonneg (Finset.sum_nonneg fun e _ => ?_)
    (Finset.sum_nonneg fun e₂ _ => Finset.sum_nonneg fun e₁ _ => ?_)
  · exact mul_nonneg (ising_edgeSpin_mean_nonneg E _ 0 hJ_nn (fun _ => le_rfl) e)
      (mul_nonneg (hK e) (edgeProdD2_nonneg (fun _ => (1 : ℝ)) i j r (by norm_num) e))
  · refine mul_nonneg
      (mul_nonneg (ising_edgeSpin_cov_nonneg E _ 0 hJ_nn (fun _ => le_rfl) e₂ e₁) ?_) ?_
    · exact mul_nonneg (hK e₁)
        (edgeProdD1_nonneg id (fun _ => (1 : ℝ)) i r (fun x => (hr x).1.le) zero_le_one e₁)
    · exact mul_nonneg (hK e₂)
        (edgeProdD1_nonneg id (fun _ => (1 : ℝ)) j r (fun x => (hr x).1.le) zero_le_one e₂)

lemma mixedPartial_ising_J2_nonneg_gen {W : Type*} [Fintype W] [DecidableEq W]
    (E : Finset (Sym2 W)) (Ksub : Sym2 W → ℝ) (hK : ∀ e, 0 ≤ Ksub e)
    (r : W → ℝ) (hr : ∀ x : W, 0 < r x ∧ r x < 1) (i j : W) (hij : i ≠ j) :
    0 ≤ mixedPartialDerivAt
          (fun r' : W → ℝ => Real.log (isingZ E
            (fun e => Ksub e * edgeValProd (fun x => qFun (r' x)) e) 0))
          i j r := by
  have hd := hasDerivAt_isingFactor_mixed_gen E Ksub qFun qDeriv hasDerivAt_qFun r hr i j hij
  dsimp only at hd
  change 0 ≤ deriv _ (r i)
  rw [hd.deriv]
  have hJ_nn : ∀ e ∈ E, 0 ≤ Ksub e * edgeValProd (fun x => qFun (r x)) e := fun e _ =>
    mul_nonneg (hK e) (edgeValProd_nonneg _ (fun _ => Real.sqrt_nonneg _) e)
  refine add_nonneg (Finset.sum_nonneg fun e _ => ?_)
    (Finset.sum_nonneg fun e₂ _ => Finset.sum_nonneg fun e₁ _ => ?_)
  · refine mul_nonneg (ising_edgeSpin_mean_nonneg E _ 0 hJ_nn (fun _ => le_rfl) e)
      (mul_nonneg (hK e) ?_)
    exact edgeProdD2_nonneg qDeriv i j r
      (mul_nonneg_of_nonpos_of_nonpos (qDeriv_nonpos _ (hr j).1) (qDeriv_nonpos _ (hr i).1)) e
  · rw [mul_assoc]
    refine mul_nonneg (ising_edgeSpin_cov_nonneg E _ 0 hJ_nn (fun _ => le_rfl) e₂ e₁) ?_
    exact mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (hK e₁)
        (edgeProdD1_nonpos qFun qDeriv i r (fun _ => Real.sqrt_nonneg _) (qDeriv_nonpos _ (hr i).1) e₁))
      (mul_nonpos_of_nonneg_of_nonpos (hK e₂)
        (edgeProdD1_nonpos qFun qDeriv j r (fun _ => Real.sqrt_nonneg _) (qDeriv_nonpos _ (hr j).1) e₂))

lemma mixedPartial_planar_J2_nonneg_gen {W : Type*} [Fintype W] [DecidableEq W]
    (E : Finset (Sym2 W)) (Ksub : Sym2 W → ℝ) (hK : ∀ e, 0 ≤ Ksub e)
    (r : W → ℝ) (hr : ∀ x : W, 0 < r x ∧ r x < 1) (i j : W) (hij : i ≠ j) :
    0 ≤ mixedPartialDerivAt
          (fun r' : W → ℝ => Real.log (planarZ E
            (fun e => Ksub e * edgeValProd (fun x => qFun (r' x)) e) 0 0))
          i j r := by
  have hd := hasDerivAt_planarFactor_J2_mixed_gen E Ksub r hr i j hij
  dsimp only at hd
  change 0 ≤ deriv _ (r i)
  rw [hd.deriv]
  have hJ_nn : ∀ e ∈ E, 0 ≤ Ksub e * edgeValProd (fun x => qFun (r x)) e := fun e _ =>
    mul_nonneg (hK e) (edgeValProd_nonneg _ (fun _ => Real.sqrt_nonneg _) e)
  refine add_nonneg (Finset.sum_nonneg fun e _ => ?_)
    (Finset.sum_nonneg fun e₂ _ => Finset.sum_nonneg fun e₁ _ => ?_)
  · refine mul_nonneg (planar_edgeCos_mean_nonneg E _ hJ_nn e) (mul_nonneg (hK e) ?_)
    exact edgeProdD2_nonneg qDeriv i j r
      (mul_nonneg_of_nonpos_of_nonpos (qDeriv_nonpos _ (hr j).1) (qDeriv_nonpos _ (hr i).1)) e
  · rw [mul_assoc]
    have hcov := sub_nonneg.mpr (planar_cos_cov_nonneg E _ 0 hJ_nn (fun _ => le_rfl) e₂ e₁)
    refine mul_nonneg hcov ?_
    exact mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (hK e₁)
        (edgeProdD1_nonpos qFun qDeriv i r (fun _ => Real.sqrt_nonneg _) (qDeriv_nonpos _ (hr i).1) e₁))
      (mul_nonpos_of_nonneg_of_nonpos (hK e₂)
        (edgeProdD1_nonpos qFun qDeriv j r (fun _ => Real.sqrt_nonneg _) (qDeriv_nonpos _ (hr j).1) e₂))

/-- Aligned reference log-partition weight for `n = 2`. -/
def alignedRefLogZ2 {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (β : ℝ) (c : V → ℝ) (r : V → ℝ) : ℝ :=
  Real.log (isingZ E (fun e => β * edgeValProd r e) 0) +
    Real.log (isingZ E (fun e => β * edgeValProd (fun v => qFun (r v)) e)
      (fun v => c v * qFun (r v)))

/-- Aligned reference log-partition weight for `n = 3`. -/
def alignedRefLogZ3 {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (β : ℝ) (c : V → ℝ) (r : V → ℝ) : ℝ :=
  Real.log (isingZ E (fun e => β * edgeValProd r e) 0) +
    Real.log (planarZ E (fun e => β * edgeValProd (fun v => qFun (r v)) e)
      (fun v => c v * qFun (r v)) 0)

lemma ghost_q_coupling_eq {V : Type*} [DecidableEq V]
    (E : Finset (Sym2 V)) (β : ℝ) (c : V → ℝ) (r : V → ℝ) :
    let qg := qFun (1 / 2)
    let Kp := ghostCoupling E (fun _ => β) (fun v => c v / qg)
    let rp : V ⊕ Unit → ℝ := Sum.elim r (fun _ => 1 / 2)
    ghostCoupling E (fun e => β * edgeValProd (fun v => qFun (r v)) e)
      (fun v => c v * qFun (r v)) =
    fun ep => Kp ep * edgeValProd (fun w => qFun (rp w)) ep := by
  intro qg Kp rp
  have hqg_pos : 0 < qg := by
    dsimp [qg, qFun]; exact Real.sqrt_pos.mpr (by norm_num)
  funext ep
  refine Sym2.ind (fun a b => ?_) ep
  cases a with
  | inl u =>
    cases b with
    | inl v =>
      change (if s(u, v) ∈ E then β * (qFun (r u) * qFun (r v)) else 0) =
        (if s(u, v) ∈ E then β else 0) * (qFun (r u) * qFun (r v))
      split_ifs <;> ring
    | inr u' =>
      cases u'
      change c u * qFun (r u) = (c u / qg) * (qFun (r u) * qg)
      field_simp [hqg_pos.ne']
  | inr u' =>
    cases u'
    cases b with
    | inl v =>
      change c v * qFun (r v) = (c v / qg) * (qg * qFun (r v))
      field_simp [hqg_pos.ne']
    | inr v' =>
      cases v'
      change (0 : ℝ) = 0 * (qg * qg)
      ring

lemma sumElim_update_inl {V : Type*} [DecidableEq V] (r : V → ℝ) (c₀ : ℝ) (i : V) (s : ℝ) :
    Sum.elim (Function.update r i s) (fun _ : Unit => c₀) =
      Function.update (Sum.elim r (fun _ : Unit => c₀)) (Sum.inl i) s := by
  ext w
  cases w with
  | inl v =>
    by_cases hvi : v = i
    · subst hvi; simp
    · simp [Function.update_of_ne hvi, Function.update_of_ne (show Sum.inl v ≠ Sum.inl i from
        fun h => hvi (Sum.inl.inj h))]
  | inr u => simp

lemma sumElim_half_mem_Ioo {V : Type*} {r : V → ℝ} (hr : ∀ v, 0 < r v ∧ r v < 1) :
    ∀ w : V ⊕ Unit, 0 < Sum.elim r (fun _ : Unit => (1 / 2 : ℝ)) w ∧
      Sum.elim r (fun _ : Unit => (1 / 2 : ℝ)) w < 1 := by
  intro w
  cases w with
  | inl v => exact hr v
  | inr _ => norm_num

/-- Lattice supermodularity of `exp (alignedRefLogZ2 E β c)` on `V → I01`. -/
lemma alignedRefWeight2_supermodular {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) {β : ℝ} (hβ : 0 ≤ β) (c : V → ℝ) (hc : ∀ v, 0 ≤ c v) :
    ∀ x y : V → I01,
      Real.exp (alignedRefLogZ2 E β c (coePi x)) *
        Real.exp (alignedRefLogZ2 E β c (coePi y)) ≤
      Real.exp (alignedRefLogZ2 E β c (coePi (x ⊔ y))) *
        Real.exp (alignedRefLogZ2 E β c (coePi (x ⊓ y))) := by
  let qg := qFun (1 / 2)
  have hqg_pos : 0 < qg := by dsimp [qg, qFun]; exact Real.sqrt_pos.mpr (by norm_num)
  let Kp := ghostCoupling E (fun _ => β) (fun v => c v / qg)
  have hKp_nn : ∀ ep, 0 ≤ Kp ep :=
    ghostCoupling_nonneg E (fun _ => β) (fun v => c v / qg) (fun _ _ => hβ)
      (fun v => div_nonneg (hc v) hqg_pos.le)
  let F₁ : (V → ℝ) → ℝ := fun r => Real.log (isingZ E (fun e => β * edgeValProd r e) 0)
  let G₂ : (V ⊕ Unit → ℝ) → ℝ := fun rp =>
    Real.log (isingZ (ghostEdges E) (fun ep => Kp ep * edgeValProd (fun w => qFun (rp w)) ep) 0)
  let F₂ : (V → ℝ) → ℝ := fun r => G₂ (Sum.elim r (fun _ => 1 / 2)) - Real.log 2
  have hL_eq : alignedRefLogZ2 E β c = fun r => F₁ r + F₂ r := by
    ext r
    unfold alignedRefLogZ2 F₁ F₂ G₂
    have hZ := isingZ_ghost_eq E (fun e => β * edgeValProd (fun v => qFun (r v)) e)
      (fun v => c v * qFun (r v))
    rw [ghost_q_coupling_eq E β c r] at hZ
    have hpos := isingZ_pos E (fun e => β * edgeValProd (fun v => qFun (r v)) e)
      (fun v => c v * qFun (r v))
    have hlog : Real.log (2 * isingZ E (fun e => β * edgeValProd (fun v => qFun (r v)) e)
        (fun v => c v * qFun (r v))) =
        Real.log 2 + Real.log (isingZ E (fun e => β * edgeValProd (fun v => qFun (r v)) e)
          (fun v => c v * qFun (r v))) :=
      Real.log_mul two_ne_zero hpos.ne'
    dsimp [qg, Kp] at hZ ⊢
    rw [hZ, hlog]; ring
  have hq_cont : ∀ v : V, Continuous (fun x : V → I01 => qFun (coePi x v)) := fun v =>
    Real.continuous_sqrt.comp (continuous_const.sub (((continuous_apply v).comp continuous_coePi).pow 2))
  have hcont : Continuous (fun x : V → I01 => alignedRefLogZ2 E β c (coePi x)) := by
    unfold alignedRefLogZ2
    refine (Continuous.log (continuous_isingZ E _ _ (fun e _ => ?_) (fun _ => continuous_const))
      (fun x => (isingZ_pos _ _ _).ne')).add
      (Continuous.log (continuous_isingZ E _ _ (fun e _ => ?_) (fun v => continuous_const.mul (hq_cont v)))
        (fun x => (isingZ_pos _ _ _).ne'))
    · refine Sym2.ind (fun u v => ?_) e
      exact continuous_const.mul (((continuous_apply u).comp continuous_coePi).mul
        ((continuous_apply v).comp continuous_coePi))
    · refine Sym2.ind (fun u v => ?_) e
      exact continuous_const.mul ((hq_cont u).mul (hq_cont v))
  have hF₁_coord : ∀ r : V → ℝ, (∀ v, 0 < r v ∧ r v < 1) → ∀ j : V,
      DifferentiableAt ℝ (fun s => F₁ (Function.update r j s)) (r j) := fun r hr j =>
    (hasDerivAt_isingFactor_coord_gen E (fun _ => β) id (fun _ => 1)
      (fun s _ _ => hasDerivAt_id s) r hr j).differentiableAt
  have hF₂_partial : ∀ (r : V → ℝ) (j : V),
      partialDerivAt F₂ j r = partialDerivAt G₂ (Sum.inl j) (Sum.elim r (fun _ => 1 / 2)) := by
    intro r j
    unfold partialDerivAt F₂
    have hfun : (fun s => G₂ (Sum.elim (Function.update r j s) (fun _ => 1 / 2)) - Real.log 2) =
        fun s => G₂ (Function.update (Sum.elim r (fun _ => 1 / 2)) (Sum.inl j) s) - Real.log 2 := by
      ext s; rw [sumElim_update_inl]
    rw [hfun, deriv_sub_const]
    rfl
  have hF₂_coord : ∀ r : V → ℝ, (∀ v, 0 < r v ∧ r v < 1) → ∀ j : V,
      DifferentiableAt ℝ (fun s => F₂ (Function.update r j s)) (r j) := by
    intro r hr j
    have hfun : (fun s => F₂ (Function.update r j s)) =
        fun s => G₂ (Function.update (Sum.elim r (fun _ => 1 / 2)) (Sum.inl j) s) - Real.log 2 := by
      ext s; dsimp [F₂]; rw [sumElim_update_inl]
    rw [hfun]
    exact (hasDerivAt_isingFactor_coord_gen (ghostEdges E) Kp qFun qDeriv hasDerivAt_qFun
      (Sum.elim r (fun _ => 1 / 2)) (sumElim_half_mem_Ioo hr) (Sum.inl j)).differentiableAt.sub_const _
  refine supermodular_exp_on_i01_pi_of_mixedDeriv_nonneg (alignedRefLogZ2 E β c) hcont
    (fun r hr j => by rw [hL_eq]; exact (hF₁_coord r hr j).add (hF₂_coord r hr j))
    (fun r hr i j hij => ?_) (fun r hr i j hij => ?_)
  · rw [hL_eq]
    have hev : (fun s => partialDerivAt (fun r' => F₁ r' + F₂ r') j (Function.update r i s)) =ᶠ[nhds (r i)]
        fun s => partialDerivAt F₁ j (Function.update r i s) +
          partialDerivAt G₂ (Sum.inl j) (Function.update (Sum.elim r (fun _ => 1 / 2)) (Sum.inl i) s) := by
      refine Filter.eventually_of_mem (Ioo_mem_nhds (hr i).1 (hr i).2) fun s hs => ?_
      have hr' := update_mem_Ioo_pi hr i hs
      have hadd := (((hF₁_coord _ hr' j).hasDerivAt).fun_add ((hF₂_coord _ hr' j).hasDerivAt)).deriv
      dsimp only [partialDerivAt]
      rw [hadd]
      change partialDerivAt F₁ j (Function.update r i s) + partialDerivAt F₂ j (Function.update r i s) = _
      rw [hF₂_partial, sumElim_update_inl]
      rfl
    have hd1 := (hasDerivAt_isingFactor_mixed_gen E (fun _ => β) id (fun _ => 1)
      (fun s _ _ => hasDerivAt_id s) r hr i j hij).differentiableAt
    have hd2 := (hasDerivAt_isingFactor_mixed_gen (ghostEdges E) Kp qFun qDeriv hasDerivAt_qFun
      (Sum.elim r (fun _ => 1 / 2)) (sumElim_half_mem_Ioo hr)
      (Sum.inl i) (Sum.inl j) (fun h => hij (Sum.inl.inj h))).differentiableAt
    exact (hd1.add hd2).congr_of_eventuallyEq hev
  · rw [hL_eq]
    have hev : (fun s => partialDerivAt (fun r' => F₁ r' + F₂ r') j (Function.update r i s)) =ᶠ[nhds (r i)]
        fun s => partialDerivAt F₁ j (Function.update r i s) +
          partialDerivAt G₂ (Sum.inl j) (Function.update (Sum.elim r (fun _ => 1 / 2)) (Sum.inl i) s) := by
      refine Filter.eventually_of_mem (Ioo_mem_nhds (hr i).1 (hr i).2) fun s hs => ?_
      have hr' := update_mem_Ioo_pi hr i hs
      have hadd := (((hF₁_coord _ hr' j).hasDerivAt).fun_add ((hF₂_coord _ hr' j).hasDerivAt)).deriv
      dsimp only [partialDerivAt]
      rw [hadd]
      change partialDerivAt F₁ j (Function.update r i s) + partialDerivAt F₂ j (Function.update r i s) = _
      rw [hF₂_partial, sumElim_update_inl]
      rfl
    have hd1 := hasDerivAt_isingFactor_mixed_gen E (fun _ => β) id (fun _ => 1)
      (fun s _ _ => hasDerivAt_id s) r hr i j hij
    have hd2 := hasDerivAt_isingFactor_mixed_gen (ghostEdges E) Kp qFun qDeriv hasDerivAt_qFun
      (Sum.elim r (fun _ => 1 / 2)) (sumElim_half_mem_Ioo hr)
      (Sum.inl i) (Sum.inl j) (fun h => hij (Sum.inl.inj h))
    have hsum_d := ((hd1.differentiableAt.hasDerivAt).fun_add (hd2.differentiableAt.hasDerivAt)).congr_of_eventuallyEq hev
    change 0 ≤ deriv _ (r i)
    rw [hsum_d.deriv]
    exact add_nonneg
      (mixedPartial_ising_J1_nonneg_gen E (fun _ => β) (fun _ => hβ) r hr i j hij)
      (mixedPartial_ising_J2_nonneg_gen (ghostEdges E) Kp hKp_nn
        (Sum.elim r (fun _ => 1 / 2)) (sumElim_half_mem_Ioo hr)
        (Sum.inl i) (Sum.inl j) (fun h => hij (Sum.inl.inj h)))

/-- Lattice supermodularity of `exp (alignedRefLogZ3 E β c)` on `V → I01`. -/
lemma alignedRefWeight3_supermodular {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) {β : ℝ} (hβ : 0 ≤ β) (c : V → ℝ) (hc : ∀ v, 0 ≤ c v) :
    ∀ x y : V → I01,
      Real.exp (alignedRefLogZ3 E β c (coePi x)) *
        Real.exp (alignedRefLogZ3 E β c (coePi y)) ≤
      Real.exp (alignedRefLogZ3 E β c (coePi (x ⊔ y))) *
        Real.exp (alignedRefLogZ3 E β c (coePi (x ⊓ y))) := by
  let qg := qFun (1 / 2)
  have hqg_pos : 0 < qg := by dsimp [qg, qFun]; exact Real.sqrt_pos.mpr (by norm_num)
  let Kp := ghostCoupling E (fun _ => β) (fun v => c v / qg)
  have hKp_nn : ∀ ep, 0 ≤ Kp ep :=
    ghostCoupling_nonneg E (fun _ => β) (fun v => c v / qg) (fun _ _ => hβ)
      (fun v => div_nonneg (hc v) hqg_pos.le)
  let F₁ : (V → ℝ) → ℝ := fun r => Real.log (isingZ E (fun e => β * edgeValProd r e) 0)
  let G₂ : (V ⊕ Unit → ℝ) → ℝ := fun rp =>
    Real.log (planarZ (ghostEdges E) (fun ep => Kp ep * edgeValProd (fun w => qFun (rp w)) ep) 0 0)
  let F₂ : (V → ℝ) → ℝ := fun r => G₂ (Sum.elim r (fun _ => 1 / 2))
  have hL_eq : alignedRefLogZ3 E β c = fun r => F₁ r + F₂ r := by
    ext r
    unfold alignedRefLogZ3 F₁ F₂ G₂
    have hZ := planarZ_ghost_eq E (fun e => β * edgeValProd (fun v => qFun (r v)) e)
      (fun v => c v * qFun (r v))
    rw [ghost_q_coupling_eq E β c r] at hZ
    dsimp [qg, Kp] at hZ ⊢
    rw [hZ]
  have hq_cont : ∀ v : V, Continuous (fun x : V → I01 => qFun (coePi x v)) := fun v =>
    Real.continuous_sqrt.comp (continuous_const.sub (((continuous_apply v).comp continuous_coePi).pow 2))
  have hcont : Continuous (fun x : V → I01 => alignedRefLogZ3 E β c (coePi x)) := by
    unfold alignedRefLogZ3
    refine (Continuous.log (continuous_isingZ E _ _ (fun e _ => ?_) (fun _ => continuous_const))
      (fun x => (isingZ_pos _ _ _).ne')).add
      (Continuous.log (continuous_planarZ E _ _ 0 (fun e _ => ?_) (fun v => continuous_const.mul (hq_cont v)))
        (fun x => (planarZ_full_pos _ _ _ _).ne'))
    · refine Sym2.ind (fun u v => ?_) e
      exact continuous_const.mul (((continuous_apply u).comp continuous_coePi).mul
        ((continuous_apply v).comp continuous_coePi))
    · refine Sym2.ind (fun u v => ?_) e
      exact continuous_const.mul ((hq_cont u).mul (hq_cont v))
  have hF₁_coord : ∀ r : V → ℝ, (∀ v, 0 < r v ∧ r v < 1) → ∀ j : V,
      DifferentiableAt ℝ (fun s => F₁ (Function.update r j s)) (r j) := fun r hr j =>
    (hasDerivAt_isingFactor_coord_gen E (fun _ => β) id (fun _ => 1)
      (fun s _ _ => hasDerivAt_id s) r hr j).differentiableAt
  have hF₂_partial : ∀ (r : V → ℝ) (j : V),
      partialDerivAt F₂ j r = partialDerivAt G₂ (Sum.inl j) (Sum.elim r (fun _ => 1 / 2)) := by
    intro r j
    unfold partialDerivAt F₂
    have hfun : (fun s => G₂ (Sum.elim (Function.update r j s) (fun _ => 1 / 2))) =
        fun s => G₂ (Function.update (Sum.elim r (fun _ => 1 / 2)) (Sum.inl j) s) := by
      ext s; rw [sumElim_update_inl]
    rw [hfun]
    rfl
  have hF₂_coord : ∀ r : V → ℝ, (∀ v, 0 < r v ∧ r v < 1) → ∀ j : V,
      DifferentiableAt ℝ (fun s => F₂ (Function.update r j s)) (r j) := by
    intro r hr j
    have hfun : (fun s => F₂ (Function.update r j s)) =
        fun s => G₂ (Function.update (Sum.elim r (fun _ => 1 / 2)) (Sum.inl j) s) := by
      ext s; dsimp [F₂]; rw [sumElim_update_inl]
    rw [hfun]
    exact (hasDerivAt_planarFactor_J2_coord_gen (ghostEdges E) Kp
      (Sum.elim r (fun _ => 1 / 2)) (sumElim_half_mem_Ioo hr) (Sum.inl j)).differentiableAt
  refine supermodular_exp_on_i01_pi_of_mixedDeriv_nonneg (alignedRefLogZ3 E β c) hcont
    (fun r hr j => by rw [hL_eq]; exact (hF₁_coord r hr j).add (hF₂_coord r hr j))
    (fun r hr i j hij => ?_) (fun r hr i j hij => ?_)
  · rw [hL_eq]
    have hev : (fun s => partialDerivAt (fun r' => F₁ r' + F₂ r') j (Function.update r i s)) =ᶠ[nhds (r i)]
        fun s => partialDerivAt F₁ j (Function.update r i s) +
          partialDerivAt G₂ (Sum.inl j) (Function.update (Sum.elim r (fun _ => 1 / 2)) (Sum.inl i) s) := by
      refine Filter.eventually_of_mem (Ioo_mem_nhds (hr i).1 (hr i).2) fun s hs => ?_
      have hr' := update_mem_Ioo_pi hr i hs
      have hadd := (((hF₁_coord _ hr' j).hasDerivAt).fun_add ((hF₂_coord _ hr' j).hasDerivAt)).deriv
      dsimp only [partialDerivAt]
      rw [hadd]
      change partialDerivAt F₁ j (Function.update r i s) + partialDerivAt F₂ j (Function.update r i s) = _
      rw [hF₂_partial, sumElim_update_inl]
      rfl
    have hd1 := (hasDerivAt_isingFactor_mixed_gen E (fun _ => β) id (fun _ => 1)
      (fun s _ _ => hasDerivAt_id s) r hr i j hij).differentiableAt
    have hd2 := (hasDerivAt_planarFactor_J2_mixed_gen (ghostEdges E) Kp
      (Sum.elim r (fun _ => 1 / 2)) (sumElim_half_mem_Ioo hr)
      (Sum.inl i) (Sum.inl j) (fun h => hij (Sum.inl.inj h))).differentiableAt
    exact (hd1.add hd2).congr_of_eventuallyEq hev
  · rw [hL_eq]
    have hev : (fun s => partialDerivAt (fun r' => F₁ r' + F₂ r') j (Function.update r i s)) =ᶠ[nhds (r i)]
        fun s => partialDerivAt F₁ j (Function.update r i s) +
          partialDerivAt G₂ (Sum.inl j) (Function.update (Sum.elim r (fun _ => 1 / 2)) (Sum.inl i) s) := by
      refine Filter.eventually_of_mem (Ioo_mem_nhds (hr i).1 (hr i).2) fun s hs => ?_
      have hr' := update_mem_Ioo_pi hr i hs
      have hadd := (((hF₁_coord _ hr' j).hasDerivAt).fun_add ((hF₂_coord _ hr' j).hasDerivAt)).deriv
      dsimp only [partialDerivAt]
      rw [hadd]
      change partialDerivAt F₁ j (Function.update r i s) + partialDerivAt F₂ j (Function.update r i s) = _
      rw [hF₂_partial, sumElim_update_inl]
      rfl
    have hd1 := hasDerivAt_isingFactor_mixed_gen E (fun _ => β) id (fun _ => 1)
      (fun s _ _ => hasDerivAt_id s) r hr i j hij
    have hd2 := hasDerivAt_planarFactor_J2_mixed_gen (ghostEdges E) Kp
      (Sum.elim r (fun _ => 1 / 2)) (sumElim_half_mem_Ioo hr)
      (Sum.inl i) (Sum.inl j) (fun h => hij (Sum.inl.inj h))
    have hsum_d := ((hd1.differentiableAt.hasDerivAt).fun_add (hd2.differentiableAt.hasDerivAt)).congr_of_eventuallyEq hev
    change 0 ≤ deriv _ (r i)
    rw [hsum_d.deriv]
    exact add_nonneg
      (mixedPartial_ising_J1_nonneg_gen E (fun _ => β) (fun _ => hβ) r hr i j hij)
      (mixedPartial_planar_J2_nonneg_gen (ghostEdges E) Kp hKp_nn
        (Sum.elim r (fun _ => 1 / 2)) (sumElim_half_mem_Ioo hr)
        (Sum.inl i) (Sum.inl j) (fun h => hij (Sum.inl.inj h)))

/-! ## Part 4: One-Hemisphere Comparison, Domain Monotonicity, and Finite-Volume Bound -/

lemma inner_stdSpin {n : ℕ} (a : Fin n) (w : Vec n) :
    inner ℝ ((stdSpin a : Spin n) : Vec n) w = w a := by
  unfold stdSpin
  rw [PiLp.inner_apply, Finset.sum_eq_single a]
  · simp
  · intro i _ hia; simp [hia]
  · intro ha; exact absurd (Finset.mem_univ a) ha

lemma nnNeighbors_symm {d : ℕ} (x y : Site d) :
    y ∈ nnNeighbors x ↔ x ∈ nnNeighbors y := by
  constructor <;>
  · intro h
    simp only [nnNeighbors, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at h ⊢
    rcases h with ⟨i, h | h⟩
    · refine ⟨i, Or.inr ?_⟩
      ext k
      have hk := congrFun h k
      simp only [Pi.add_apply, Pi.sub_apply] at hk ⊢
      omega
    · refine ⟨i, Or.inl ?_⟩
      ext k
      have hk := congrFun h k
      simp only [Pi.add_apply, Pi.sub_apply] at hk ⊢
      omega

lemma touchingEdges_subset_of_subset {d : ℕ} {Λ Λ' : Finset (Site d)} (h : Λ ⊆ Λ') :
    touchingEdges Λ ⊆ touchingEdges Λ' := by
  intro e he
  simp only [touchingEdges, Finset.mem_biUnion, Finset.mem_image] at he ⊢
  rcases he with ⟨x, hx, y, hy, rfl⟩
  exact ⟨x, h hx, y, hy, rfl⟩

lemma not_mem_of_mem_touchingEdges_sdiff {d : ℕ} {Λ Λ' : Finset (Site d)}
    {e : Sym2 (Site d)} (he : e ∈ touchingEdges Λ' \ touchingEdges Λ) :
    ∀ v ∈ e, v ∉ Λ := by
  rcases Finset.mem_sdiff.mp he with ⟨he', henot⟩
  simp only [touchingEdges, Finset.mem_biUnion, Finset.mem_image] at he'
  rcases he' with ⟨x, _, y, hyn, rfl⟩
  intro v hv hvΛ
  apply henot
  simp only [touchingEdges, Finset.mem_biUnion, Finset.mem_image]
  rcases Sym2.mem_iff.mp hv with rfl | rfl
  · exact ⟨v, hvΛ, y, hyn, rfl⟩
  · exact ⟨v, hvΛ, x, (nnNeighbors_symm x v).mp hyn, Sym2.eq_swap⟩

/-- Exterior boundary field vector at `x : Λ` induced by exterior configuration `b`. -/
def bdryFieldVec {d n : ℕ} (β : ℝ) (Λ : Finset (Site d)) (b : Config d n) (x : Λ) : Vec n :=
  β • ∑ j ∈ nnNeighbors x.1 \ Λ, (b j : Vec n)

/-- Number of exterior nearest neighbors of `x : Λ` outside `Λ`. -/
def extDeg {d : ℕ} (Λ : Finset (Site d)) (x : Λ) : ℝ :=
  ((nnNeighbors x.1 \ Λ).card : ℝ)

lemma extDeg_nonneg {d : ℕ} (Λ : Finset (Site d)) (x : Λ) : 0 ≤ extDeg Λ x :=
  Nat.cast_nonneg _

/-- Interior spin energy on `Λ → Spin n` with arbitrary sitewise field `B : Λ → Vec n`. -/
def interiorEnergyVec {d n : ℕ} (β : ℝ) (Λ : Finset (Site d))
    (B : Λ → Vec n) (σ : Λ → Spin n) : ℝ :=
  (β * ∑ e ∈ internalEdgesSub Λ,
    Sym2.lift ⟨fun u v : Λ => spinDot (σ u) (σ v), fun _ _ => spinDot_symm _ _⟩ e) +
  ∑ x : Λ, inner ℝ (σ x : Vec n) (B x)

lemma continuous_interiorEnergyVec {d n : ℕ} (β : ℝ) (Λ : Finset (Site d)) (B : Λ → Vec n) :
    Continuous (interiorEnergyVec β Λ B) := by
  unfold interiorEnergyVec
  refine (continuous_const.mul (continuous_finsetSum _ fun e _ => ?_)).add
    (continuous_finsetSum _ fun x _ => ?_)
  · refine Sym2.ind (fun u v => ?_) e
    have hu : Continuous (fun σ : Λ → Spin n => σ u) := continuous_apply u
    have hv : Continuous (fun σ : Λ → Spin n => σ v) := continuous_apply v
    exact continuous_spinDot.comp (hu.prodMk hv)
  · exact Continuous.inner (continuous_subtype_val.comp (continuous_apply x)) continuous_const

lemma edgeEnergy_glue_split {d n : ℕ} (β : ℝ) (Λ : Finset (Site d))
    (b : Config d n) (σ : Λ → Spin n) :
    edgeEnergy β Λ (glue Λ σ b) = interiorEnergyVec β Λ (bdryFieldVec β Λ b) σ := by
  let term : Config d n → Sym2 (Site d) → ℝ := fun ω e =>
    Sym2.lift ⟨fun x y => spinDot (ω x) (ω y), fun _ _ => spinDot_symm _ _⟩ e
  unfold edgeEnergy interiorEnergyVec
  rw [← Finset.sum_filter_add_sum_filter_not (touchingEdges Λ) (fun e => ∀ v ∈ e, v ∈ Λ),
    mul_add]
  change β * (∑ e ∈ internalEdges Λ, term (glue Λ σ b) e) +
      β * (∑ e ∈ boundaryEdges Λ, term (glue Λ σ b) e) = _
  refine congrArg₂ (· + ·) ?_ ?_
  · congr 1
    symm
    refine Finset.sum_bij (fun (e : Sym2 Λ) _ => Sym2.map Subtype.val e) ?_ ?_ ?_ ?_
    · intro e he
      unfold internalEdgesSub at he
      rcases Finset.mem_image.mp he with ⟨⟨u, v⟩, hp, rfl⟩
      simpa using (Finset.mem_filter.mp hp).2
    · intro e₁ _ e₂ _ h
      exact Sym2.map.injective Subtype.val_injective h
    · intro e he
      refine Sym2.ind (fun x y => ?_) e he
      intro hxy
      have hall := (Finset.mem_filter.mp hxy).2
      have hx : x ∈ Λ := hall x (Sym2.mem_mk_left x y)
      have hy : y ∈ Λ := hall y (Sym2.mem_mk_right x y)
      refine ⟨s(⟨x, hx⟩, ⟨y, hy⟩), ?_, by simp⟩
      unfold internalEdgesSub
      refine Finset.mem_image.mpr ⟨(⟨x, hx⟩, ⟨y, hy⟩), ?_, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩, hxy⟩
    · intro e _
      refine Sym2.ind (fun u v => ?_) e
      simp [term, glue, u.2, v.2]
  · have hbij : (∑ e ∈ boundaryEdges Λ, term (glue Λ σ b) e) =
        ∑ ij ∈ Λ.sigma (fun i => nnNeighbors i \ Λ),
          spinDot (glue Λ σ b ij.1) (b ij.2) := by
      symm
      refine Finset.sum_bij (fun ij _ => s(ij.1, ij.2)) ?_ ?_ ?_ ?_
      · intro ij hij
        rcases Finset.mem_sigma.mp hij with ⟨hi, hj⟩
        rcases Finset.mem_sdiff.mp hj with ⟨hjn, hjnotΛ⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
          ⟨ij.1, hi, Finset.mem_image.mpr ⟨ij.2, hjn, rfl⟩⟩, ?_⟩
        intro hall
        exact hjnotΛ (hall ij.2 (Sym2.mem_mk_right _ _))
      · intro ij₁ hij₁ ij₂ hij₂ heq
        rcases Finset.mem_sigma.mp hij₁ with ⟨hi₁, _⟩
        rcases Finset.mem_sigma.mp hij₂ with ⟨_, hj₂⟩
        have hj₂not : ij₂.2 ∉ Λ := (Finset.mem_sdiff.mp hj₂).2
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact Sigma.ext h1 (heq_of_eq h2)
        · exfalso; exact hj₂not (h1 ▸ hi₁)
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨het, hnotall⟩
        rcases Finset.mem_biUnion.mp het with ⟨i, hi, himg⟩
        rcases Finset.mem_image.mp himg with ⟨j, hjn, rfl⟩
        have hjnot : j ∉ Λ := by
          intro hjΛ
          apply hnotall
          intro v hv
          rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
        exact ⟨⟨i, j⟩, Finset.mem_sigma.mpr ⟨hi, Finset.mem_sdiff.mpr ⟨hjn, hjnot⟩⟩, rfl⟩
      · intro ij hij
        rcases Finset.mem_sigma.mp hij with ⟨hi, hj⟩
        have hjnot : ij.2 ∉ Λ := (Finset.mem_sdiff.mp hj).2
        simp [term, glue, hi, hjnot]
    rw [hbij, Finset.sum_sigma, Finset.mul_sum, ← Finset.sum_attach Λ]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold bdryFieldVec
    rw [inner_smul_right, inner_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [glue, x.2, spinDot]

lemma tilted_refMeasure_integral_eq {d n : ℕ} [NeZero n] (Λ : Finset (Site d))
    (E g : (Λ → Spin n) → ℝ) (hE : Continuous E) (_hg : Continuous g) :
    ∫ σ, g σ ∂((refMeasure Λ n).tilted E) =
      (∫ σ, Real.exp (E σ) * g σ ∂(refMeasure Λ n)) /
        (∫ σ, Real.exp (E σ) ∂(refMeasure Λ n)) := by
  rw [Measure.tilted, integral_withDensity_eq_integral_toReal_smul]
  · have hnn : ∀ σ : Λ → Spin n,
        0 ≤ Real.exp (E σ) / ∫ σ' : Λ → Spin n, Real.exp (E σ') ∂(refMeasure Λ n) :=
      fun _ => div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (Real.exp_pos _).le)
    simp_rw [fun σ => ENNReal.toReal_ofReal (hnn σ), smul_eq_mul,
      div_mul_eq_mul_div, integral_div]
  · exact ((Real.continuous_exp.comp hE).measurable.div_const _).ennreal_ofReal
  · exact Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

lemma zeroFieldGibbsKernel_restrict_integral_eq {d n : ℕ} [NeZero n] (β : ℝ)
    {D Λ : Finset (Site d)} (hDΛ : D ⊆ Λ) (b : Config d n)
    (g : (D → Spin n) → ℝ) (hg : Continuous g) :
    ∫ ω, g (D.restrict ω) ∂zeroFieldGibbsKernel β Λ b =
      (∫ σ : Λ → Spin n,
        Real.exp (interiorEnergyVec β Λ (bdryFieldVec β Λ b) σ) *
          g (fun x : D => σ ⟨x.1, hDΛ x.2⟩) ∂(refMeasure Λ n)) /
      (∫ σ : Λ → Spin n,
        Real.exp (interiorEnergyVec β Λ (bdryFieldVec β Λ b) σ) ∂(refMeasure Λ n)) := by
  have hcont_f : Continuous (fun ω : Config d n => g (D.restrict ω)) :=
    hg.comp (continuous_pi fun x => continuous_apply x.1)
  unfold zeroFieldGibbsKernel zeroFieldGibbsInterior
  rw [integral_map (continuous_glue Λ b).measurable.aemeasurable hcont_f.aestronglyMeasurable,
    tilted_refMeasure_integral_eq Λ _ (fun σ => g (D.restrict (glue Λ σ b)))
      (continuous_edgeEnergy_glue β Λ b) (hcont_f.comp (continuous_glue Λ b))]
  have hrest : ∀ σ : Λ → Spin n,
      D.restrict (glue Λ σ b) = fun x : D => σ ⟨x.1, hDΛ x.2⟩ := fun σ => by
    ext x; simp [Finset.restrict, glue, hDΛ x.2]
  simp_rw [edgeEnergy_glue_split, hrest]

lemma bdryFieldVec_apply {d n : ℕ} (β : ℝ) (Λ : Finset (Site d))
    (b : Config d n) (x : Λ) (a : Fin n) :
    bdryFieldVec β Λ b x a = β * ∑ j ∈ nnNeighbors x.1 \ Λ, (b j : Vec n) a := by
  rw [← inner_stdSpin a]
  unfold bdryFieldVec
  rw [inner_smul_right, inner_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => inner_stdSpin a (b j : Vec n)

lemma bdryFieldVec_const_stdSpin {d n : ℕ} (β : ℝ) (Λ : Finset (Site d))
    (a₁ a : Fin n) (x : Λ) :
    bdryFieldVec β Λ (fun _ => stdSpin a₁) x a =
      if a = a₁ then β * extDeg Λ x else 0 := by
  rw [bdryFieldVec_apply]
  have hcoord : ((stdSpin a₁ : Spin n) : Vec n) a = if a = a₁ then 1 else 0 := by
    unfold stdSpin
    simp [PiLp.single_apply, eq_comm]
  rw [hcoord]
  by_cases ha : a = a₁
  · simp [ha, extDeg]
  · simp [ha]

lemma bdryFieldVec_zero_nonneg {d n : ℕ} {β : ℝ} (hβ : 0 ≤ β) (Λ : Finset (Site d))
    (a₀ : Fin n) (b : Config d n)
    (hb : ∀ j ∈ exteriorSites Λ, 0 ≤ (b j : Vec n) a₀) (x : Λ) :
    0 ≤ bdryFieldVec β Λ b x a₀ := by
  rw [bdryFieldVec_apply]
  refine mul_nonneg hβ (Finset.sum_nonneg fun j hj => hb j ?_)
  rcases Finset.mem_sdiff.mp hj with ⟨hjn, hjnot⟩
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨x.1, x.2, hjn⟩, hjnot⟩

lemma norm_bdryFieldVec_le {d n : ℕ} {β : ℝ} (hβ : 0 ≤ β) (Λ : Finset (Site d))
    (b : Config d n) (x : Λ) :
    ‖bdryFieldVec β Λ b x‖ ≤ β * extDeg Λ x := by
  unfold bdryFieldVec extDeg
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hβ]
  refine mul_le_mul_of_nonneg_left ?_ hβ
  calc ‖∑ j ∈ nnNeighbors x.1 \ Λ, (b j : Vec n)‖
      ≤ ∑ j ∈ nnNeighbors x.1 \ Λ, ‖(b j : Vec n)‖ := norm_sum_le _ _
    _ = ∑ _j ∈ nnNeighbors x.1 \ Λ, (1 : ℝ) :=
        Finset.sum_congr rfl fun j _ => mem_sphere_zero_iff_norm.mp (b j).2
    _ = ((nnNeighbors x.1 \ Λ).card : ℝ) := by simp

/-! ### Amplitude-Space Weights and Disintegration Identities (`n = 2` and `n = 3`) -/

def ampWeight2 {d : ℕ} (Λ : Finset (Site d)) (β : ℝ) (b₀ b₁ : Λ → ℝ) (r : Λ → I01) : ℝ :=
  isingZ (internalEdgesSub Λ) (fun e => β * edgeValProd (coePi r) e)
      (fun x => b₀ x * coePi r x) *
    isingZ (internalEdgesSub Λ) (fun e => β * edgeValProd (fun y => qFun (coePi r y)) e)
      (fun x => b₁ x * qFun (coePi r x))

def ampWeight3 {d : ℕ} (Λ : Finset (Site d)) (β : ℝ) (b₀ b_perp α : Λ → ℝ) (r : Λ → I01) : ℝ :=
  isingZ (internalEdgesSub Λ) (fun e => β * edgeValProd (coePi r) e)
      (fun x => b₀ x * coePi r x) *
    planarZ (internalEdgesSub Λ) (fun e => β * edgeValProd (fun y => qFun (coePi r y)) e)
      (fun x => b_perp x * qFun (coePi r x)) α

lemma ampWeight2_pos {d : ℕ} (Λ : Finset (Site d)) (β : ℝ) (b₀ b₁ : Λ → ℝ) (r : Λ → I01) :
    0 < ampWeight2 Λ β b₀ b₁ r :=
  mul_pos (isingZ_pos _ _ _) (isingZ_pos _ _ _)

lemma ampWeight3_pos {d : ℕ} (Λ : Finset (Site d)) (β : ℝ) (b₀ b_perp α : Λ → ℝ) (r : Λ → I01) :
    0 < ampWeight3 Λ β b₀ b_perp α r :=
  mul_pos (isingZ_pos _ _ _) (planarZ_full_pos _ _ _ _)

lemma continuous_ampWeight2 {d : ℕ} (Λ : Finset (Site d)) (β : ℝ) (b₀ b₁ : Λ → ℝ) :
    Continuous (ampWeight2 Λ β b₀ b₁) := by
  have hq_cont : ∀ v : Λ, Continuous (fun x : Λ → I01 => qFun (coePi x v)) := fun v =>
    Real.continuous_sqrt.comp (continuous_const.sub (((continuous_apply v).comp continuous_coePi).pow 2))
  refine (continuous_isingZ (internalEdgesSub Λ) _ _ (fun e _ => ?_) (fun v => ?_)).mul
    (continuous_isingZ (internalEdgesSub Λ) _ _ (fun e _ => ?_) (fun v => ?_))
  · refine Sym2.ind (fun u v => ?_) e
    exact continuous_const.mul (((continuous_apply u).comp continuous_coePi).mul
      ((continuous_apply v).comp continuous_coePi))
  · exact continuous_const.mul ((continuous_apply v).comp continuous_coePi)
  · refine Sym2.ind (fun u v => ?_) e
    exact continuous_const.mul ((hq_cont u).mul (hq_cont v))
  · exact continuous_const.mul (hq_cont v)

lemma continuous_ampWeight3 {d : ℕ} (Λ : Finset (Site d)) (β : ℝ) (b₀ b_perp α : Λ → ℝ) :
    Continuous (ampWeight3 Λ β b₀ b_perp α) := by
  have hq_cont : ∀ v : Λ, Continuous (fun x : Λ → I01 => qFun (coePi x v)) := fun v =>
    Real.continuous_sqrt.comp (continuous_const.sub (((continuous_apply v).comp continuous_coePi).pow 2))
  refine (continuous_isingZ (internalEdgesSub Λ) _ _ (fun e _ => ?_) (fun v => ?_)).mul
    (continuous_planarZ (internalEdgesSub Λ) _ _ α (fun e _ => ?_) (fun v => ?_))
  · refine Sym2.ind (fun u v => ?_) e
    exact continuous_const.mul (((continuous_apply u).comp continuous_coePi).mul
      ((continuous_apply v).comp continuous_coePi))
  · exact continuous_const.mul ((continuous_apply v).comp continuous_coePi)
  · refine Sym2.ind (fun u v => ?_) e
    exact continuous_const.mul ((hq_cont u).mul (hq_cont v))
  · exact continuous_const.mul (hq_cont v)

lemma ampWeight2_aligned_eq {d : ℕ} (Λ : Finset (Site d)) (β : ℝ) (c : Λ → ℝ) (r : Λ → I01) :
    ampWeight2 Λ β 0 c r = Real.exp (alignedRefLogZ2 (internalEdgesSub Λ) β c (coePi r)) := by
  unfold ampWeight2 alignedRefLogZ2
  simp only [Pi.zero_apply, zero_mul]
  have h0 : (fun _ : Λ => (0 : ℝ)) = 0 := rfl
  rw [h0, Real.exp_add, Real.exp_log (isingZ_pos _ _ _), Real.exp_log (isingZ_pos _ _ _)]

lemma ampWeight3_aligned_eq {d : ℕ} (Λ : Finset (Site d)) (β : ℝ) (c : Λ → ℝ) (r : Λ → I01) :
    ampWeight3 Λ β 0 c 0 r = Real.exp (alignedRefLogZ3 (internalEdgesSub Λ) β c (coePi r)) := by
  unfold ampWeight3 alignedRefLogZ3
  simp only [Pi.zero_apply, zero_mul]
  have h0 : (fun _ : Λ => (0 : ℝ)) = 0 := rfl
  rw [h0, Real.exp_add, Real.exp_log (isingZ_pos _ _ _), Real.exp_log (planarZ_full_pos _ _ _ _)]

lemma interior_integral_two_eq {d : ℕ} (β : ℝ) (Λ : Finset (Site d))
    (B : Λ → Vec 2) (G : (Λ → ℝ) → ℝ) (hG : Continuous G) :
    ∫ σ : Λ → Spin 2, Real.exp (interiorEnergyVec β Λ B σ) *
      G (fun x : Λ => qFun ((σ x : Vec 2) 0)) ∂(refMeasure Λ 2) =
    (((2 : ℝ) ^ Fintype.card Λ)⁻¹ * ((2 : ℝ) ^ Fintype.card Λ)⁻¹) *
      ∫ r : Λ → I01, ampWeight2 Λ β (fun x => B x 0) (fun x => B x 1) r *
        G (fun x : Λ => qFun (coePi r x)) ∂(ampPriorPi Λ 2) := by
  let Phi2 : (Λ → I01) × ((Λ → Bool) × (Λ → Bool)) → (Λ → Spin 2) :=
    fun p x => mkSpin2 (p.1 x) (p.2.1 x) (p.2.2 x)
  have hp1 : Continuous (fun p : (Λ → I01) × ((Λ → Bool) × (Λ → Bool)) => p.1) := continuous_fst
  have hp21 : Continuous (fun p : (Λ → I01) × ((Λ → Bool) × (Λ → Bool)) => p.2.1) :=
    continuous_fst.comp continuous_snd
  have hp22 : Continuous (fun p : (Λ → I01) × ((Λ → Bool) × (Λ → Bool)) => p.2.2) :=
    continuous_snd.comp continuous_snd
  have hPhi2_cont : Continuous Phi2 :=
    continuous_pi fun x => continuous_mkSpin2.comp
      (((continuous_apply x).comp hp1).prodMk
        (((continuous_apply x).comp hp21).prodMk ((continuous_apply x).comp hp22)))
  let Ψ : (Λ → Spin 2) → ℝ := fun σ =>
    Real.exp (interiorEnergyVec β Λ B σ) * G (fun x : Λ => qFun ((σ x : Vec 2) 0))
  have hΨ_cont : Continuous Ψ := by
    refine (Real.continuous_exp.comp (continuous_interiorEnergyVec β Λ B)).mul
      (hG.comp (continuous_pi fun x => Real.continuous_sqrt.comp (continuous_const.sub ?_)))
    simp_rw [← spinDot_stdSpin 0]
    exact (continuous_spinDot.comp (continuous_const.prodMk (continuous_apply x))).pow 2
  rw [refMeasure_two_eq_map Λ,
    integral_map hPhi2_cont.measurable.aemeasurable
      (by rw [← refMeasure_two_eq_map Λ]; exact hΨ_cont.aestronglyMeasurable)]
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hΨ_cont.continuousOn
  have hint_all : Integrable (fun p => Ψ (Phi2 p))
      ((ampPriorPi Λ 2).prod ((uniformBoolPi Λ).prod (uniformBoolPi Λ))) :=
    Integrable.of_bound (hΨ_cont.comp hPhi2_cont).aestronglyMeasurable C
      (Eventually.of_forall fun p => hC (Phi2 p) (Set.mem_univ _))
  rw [integral_prod _ hint_all]
  let cBool : ℝ := ((2 : ℝ) ^ Fintype.card Λ)⁻¹ * ((2 : ℝ) ^ Fintype.card Λ)⁻¹
  have hslice : ∀ r : Λ → I01,
      ∫ bb : (Λ → Bool) × (Λ → Bool), Ψ (Phi2 (r, bb)) ∂((uniformBoolPi Λ).prod (uniformBoolPi Λ)) =
        cBool * (ampWeight2 Λ β (fun x => B x 0) (fun x => B x 1) r *
          G (fun x : Λ => qFun (coePi r x))) := by
    intro r
    rw [integral_prod _ Integrable.of_finite]
    simp_rw [integral_uniformBoolPi]
    have hpt : ∀ (σ₁ σ₂ : Λ → Bool),
        Ψ (Phi2 (r, (σ₁, σ₂))) =
          isingWeight (internalEdgesSub Λ) (fun e => β * edgeValProd (coePi r) e)
            (fun x => B x 0 * coePi r x) σ₁ *
          isingWeight (internalEdgesSub Λ) (fun e => β * edgeValProd (fun y => qFun (coePi r y)) e)
            (fun x => B x 1 * qFun (coePi r x)) σ₂ *
          G (fun x : Λ => qFun (coePi r x)) := by
      intro σ₁ σ₂
      have hG_eq : (fun x : Λ => qFun ((Phi2 (r, (σ₁, σ₂)) x : Vec 2) 0)) =
          fun x : Λ => qFun (coePi r x) := by
        ext x
        change Real.sqrt (1 - (isingSpin (σ₁ x) * (r x : ℝ)) ^ 2) = Real.sqrt (1 - (coePi r x) ^ 2)
        rw [mul_pow, isingSpin_sq, one_mul]; rfl
      have hE_eq : interiorEnergyVec β Λ B (Phi2 (r, (σ₁, σ₂))) =
          isingEnergy (internalEdgesSub Λ) (fun e => β * edgeValProd (coePi r) e)
            (fun x => B x 0 * coePi r x) σ₁ +
          isingEnergy (internalEdgesSub Λ) (fun e => β * edgeValProd (fun y => qFun (coePi r y)) e)
            (fun x => B x 1 * qFun (coePi r x)) σ₂ := by
        unfold interiorEnergyVec isingEnergy
        have hedge : β * (∑ e ∈ internalEdgesSub Λ,
            Sym2.lift ⟨fun u v : Λ => spinDot (Phi2 (r, (σ₁, σ₂)) u) (Phi2 (r, (σ₁, σ₂)) v),
              fun _ _ => spinDot_symm _ _⟩ e) =
            (∑ e ∈ internalEdgesSub Λ, (β * edgeValProd (coePi r) e) * edgeSpin σ₁ e) +
            (∑ e ∈ internalEdgesSub Λ,
              (β * edgeValProd (fun y => qFun (coePi r y)) e) * edgeSpin σ₂ e) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_
          refine Sym2.ind (fun u v => ?_) e
          simp only [Sym2.lift_mk, spinDot_two, edgeValProd, edgeSpin_mk]
          change β * ((isingSpin (σ₁ u) * coePi r u) * (isingSpin (σ₁ v) * coePi r v) +
              (isingSpin (σ₂ u) * qFun (coePi r u)) * (isingSpin (σ₂ v) * qFun (coePi r v))) =
            (β * (coePi r u * coePi r v)) * (isingSpin (σ₁ u) * isingSpin (σ₁ v)) +
            (β * (qFun (coePi r u) * qFun (coePi r v))) * (isingSpin (σ₂ u) * isingSpin (σ₂ v))
          ring
        have hsite : (∑ x : Λ, inner ℝ (Phi2 (r, (σ₁, σ₂)) x : Vec 2) (B x)) =
            (∑ x : Λ, (B x 0 * coePi r x) * isingSpin (σ₁ x)) +
            (∑ x : Λ, (B x 1 * qFun (coePi r x)) * isingSpin (σ₂ x)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [PiLp.inner_apply, Fin.sum_univ_two]
          change B x 0 * (isingSpin (σ₁ x) * coePi r x) +
              B x 1 * (isingSpin (σ₂ x) * qFun (coePi r x)) =
            (B x 0 * coePi r x) * isingSpin (σ₁ x) +
            (B x 1 * qFun (coePi r x)) * isingSpin (σ₂ x)
          ring
        rw [hedge, hsite]; ring
      dsimp [Ψ]
      rw [hG_eq, hE_eq, Real.exp_add]
      rfl
    simp_rw [hpt]
    unfold ampWeight2 isingZ
    dsimp only [cBool]
    have hsum2 : ∀ σ₁ : Λ → Bool,
        (∑ σ₂ : Λ → Bool,
          isingWeight (internalEdgesSub Λ) (fun e => β * edgeValProd (coePi r) e)
            (fun x => B x 0 * coePi r x) σ₁ *
          isingWeight (internalEdgesSub Λ) (fun e => β * edgeValProd (fun y => qFun (coePi r y)) e)
            (fun x => B x 1 * qFun (coePi r x)) σ₂ *
          G (fun x : Λ => qFun (coePi r x))) =
        isingWeight (internalEdgesSub Λ) (fun e => β * edgeValProd (coePi r) e)
          (fun x => B x 0 * coePi r x) σ₁ *
        (∑ σ₂ : Λ → Bool,
          isingWeight (internalEdgesSub Λ) (fun e => β * edgeValProd (fun y => qFun (coePi r y)) e)
            (fun x => B x 1 * qFun (coePi r x)) σ₂) *
        G (fun x : Λ => qFun (coePi r x)) := fun σ₁ => by
      rw [Finset.mul_sum, Finset.sum_mul]
    simp_rw [hsum2]
    rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul]
    ring
  simp_rw [hslice]
  exact integral_const_mul cBool _

lemma interior_ratio_two_eq {d : ℕ} (β : ℝ) (Λ : Finset (Site d))
    (B : Λ → Vec 2) (G : (Λ → ℝ) → ℝ) (hG : Continuous G) :
    (∫ σ : Λ → Spin 2, Real.exp (interiorEnergyVec β Λ B σ) *
      G (fun x : Λ => qFun ((σ x : Vec 2) 0)) ∂(refMeasure Λ 2)) /
    (∫ σ : Λ → Spin 2, Real.exp (interiorEnergyVec β Λ B σ) ∂(refMeasure Λ 2)) =
    (∫ r : Λ → I01, ampWeight2 Λ β (fun x => B x 0) (fun x => B x 1) r *
      G (fun x : Λ => qFun (coePi r x)) ∂(ampPriorPi Λ 2)) /
    (∫ r : Λ → I01, ampWeight2 Λ β (fun x => B x 0) (fun x => B x 1) r ∂(ampPriorPi Λ 2)) := by
  have hN := interior_integral_two_eq β Λ B G hG
  have hD := interior_integral_two_eq β Λ B (fun _ => 1) continuous_const
  simp only [mul_one] at hD
  have hc : (((2 : ℝ) ^ Fintype.card Λ)⁻¹ * ((2 : ℝ) ^ Fintype.card Λ)⁻¹) ≠ 0 := by positivity
  rw [hN, hD, mul_div_mul_left _ _ hc]

lemma interior_integral_three_eq {d : ℕ} (β : ℝ) (Λ : Finset (Site d))
    (B : Λ → Vec 3) (b₀ b_perp α : Λ → ℝ)
    (hB0 : ∀ x, B x 0 = b₀ x)
    (hB1 : ∀ x, B x 1 = b_perp x * Real.cos (α x))
    (hB2 : ∀ x, B x 2 = b_perp x * Real.sin (α x))
    (G : (Λ → ℝ) → ℝ) (hG : Continuous G) :
    ∫ σ : Λ → Spin 3, Real.exp (interiorEnergyVec β Λ B σ) *
      G (fun x : Λ => qFun ((σ x : Vec 3) 0)) ∂(refMeasure Λ 3) =
    ((2 : ℝ) ^ Fintype.card Λ)⁻¹ *
      ∫ r : Λ → I01, ampWeight3 Λ β b₀ b_perp α r *
        G (fun x : Λ => qFun (coePi r x)) ∂(ampPriorPi Λ 3) := by
  let Phi3 : (Λ → I01) × ((Λ → Bool) × (Λ → ℝ)) → (Λ → Spin 3) :=
    fun p x => mkSpin3 (p.1 x) (p.2.1 x) (p.2.2 x)
  have hp1 : Continuous (fun p : (Λ → I01) × ((Λ → Bool) × (Λ → ℝ)) => p.1) := continuous_fst
  have hp21 : Continuous (fun p : (Λ → I01) × ((Λ → Bool) × (Λ → ℝ)) => p.2.1) :=
    continuous_fst.comp continuous_snd
  have hp22 : Continuous (fun p : (Λ → I01) × ((Λ → Bool) × (Λ → ℝ)) => p.2.2) :=
    continuous_snd.comp continuous_snd
  have hPhi3_cont : Continuous Phi3 :=
    continuous_pi fun x => continuous_mkSpin3.comp
      (((continuous_apply x).comp hp1).prodMk
        (((continuous_apply x).comp hp21).prodMk ((continuous_apply x).comp hp22)))
  let Ψ : (Λ → Spin 3) → ℝ := fun σ =>
    Real.exp (interiorEnergyVec β Λ B σ) * G (fun x : Λ => qFun ((σ x : Vec 3) 0))
  have hΨ_cont : Continuous Ψ := by
    refine (Real.continuous_exp.comp (continuous_interiorEnergyVec β Λ B)).mul
      (hG.comp (continuous_pi fun x => Real.continuous_sqrt.comp (continuous_const.sub ?_)))
    simp_rw [← spinDot_stdSpin 0]
    exact (continuous_spinDot.comp (continuous_const.prodMk (continuous_apply x))).pow 2
  rw [refMeasure_three_eq_map Λ,
    integral_map hPhi3_cont.measurable.aemeasurable
      (by rw [← refMeasure_three_eq_map Λ]; exact hΨ_cont.aestronglyMeasurable)]
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hΨ_cont.continuousOn
  have hint_all : Integrable (fun p => Ψ (Phi3 p))
      ((ampPriorPi Λ 3).prod ((uniformBoolPi Λ).prod (angleProdMeasure Λ))) :=
    Integrable.of_bound (hΨ_cont.comp hPhi3_cont).aestronglyMeasurable C
      (Eventually.of_forall fun p => hC (Phi3 p) (Set.mem_univ _))
  rw [integral_prod _ hint_all]
  let cBool : ℝ := ((2 : ℝ) ^ Fintype.card Λ)⁻¹
  have hslice : ∀ r : Λ → I01,
      ∫ bθ : (Λ → Bool) × (Λ → ℝ), Ψ (Phi3 (r, bθ)) ∂((uniformBoolPi Λ).prod (angleProdMeasure Λ)) =
        cBool * (ampWeight3 Λ β b₀ b_perp α r *
          G (fun x : Λ => qFun (coePi r x))) := by
    intro r
    have hint_r : Integrable (fun bθ : (Λ → Bool) × (Λ → ℝ) => Ψ (Phi3 (r, bθ)))
        ((uniformBoolPi Λ).prod (angleProdMeasure Λ)) :=
      Integrable.of_bound
        (hΨ_cont.comp (hPhi3_cont.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
        C (Eventually.of_forall fun bθ => hC (Phi3 (r, bθ)) (Set.mem_univ _))
    rw [integral_prod _ hint_r, integral_uniformBoolPi]
    have hpt : ∀ (σ₁ : Λ → Bool) (θ : Λ → ℝ),
        Ψ (Phi3 (r, (σ₁, θ))) =
          (isingWeight (internalEdgesSub Λ) (fun e => β * edgeValProd (coePi r) e)
            (fun x => b₀ x * coePi r x) σ₁ *
          G (fun x : Λ => qFun (coePi r x))) *
          Real.exp (planarEnergy (internalEdgesSub Λ)
            (fun e => β * edgeValProd (fun y => qFun (coePi r y)) e)
            (fun x => b_perp x * qFun (coePi r x)) α θ) := by
      intro σ₁ θ
      have hG_eq : (fun x : Λ => qFun ((Phi3 (r, (σ₁, θ)) x : Vec 3) 0)) =
          fun x : Λ => qFun (coePi r x) := by
        ext x
        change Real.sqrt (1 - (isingSpin (σ₁ x) * (r x : ℝ)) ^ 2) = Real.sqrt (1 - (coePi r x) ^ 2)
        rw [mul_pow, isingSpin_sq, one_mul]; rfl
      have hE_eq : interiorEnergyVec β Λ B (Phi3 (r, (σ₁, θ))) =
          isingEnergy (internalEdgesSub Λ) (fun e => β * edgeValProd (coePi r) e)
            (fun x => b₀ x * coePi r x) σ₁ +
          planarEnergy (internalEdgesSub Λ)
            (fun e => β * edgeValProd (fun y => qFun (coePi r y)) e)
            (fun x => b_perp x * qFun (coePi r x)) α θ := by
        unfold interiorEnergyVec isingEnergy planarEnergy
        have hedge : β * (∑ e ∈ internalEdgesSub Λ,
            Sym2.lift ⟨fun u v : Λ => spinDot (Phi3 (r, (σ₁, θ)) u) (Phi3 (r, (σ₁, θ)) v),
              fun _ _ => spinDot_symm _ _⟩ e) =
            (∑ e ∈ internalEdgesSub Λ, (β * edgeValProd (coePi r) e) * edgeSpin σ₁ e) +
            (∑ e ∈ internalEdgesSub Λ,
              (β * edgeValProd (fun y => qFun (coePi r y)) e) * edgeCos θ e) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_
          refine Sym2.ind (fun u v => ?_) e
          simp only [Sym2.lift_mk, spinDot_three, edgeValProd, edgeSpin_mk, edgeCos]
          change β * ((isingSpin (σ₁ u) * coePi r u) * (isingSpin (σ₁ v) * coePi r v) +
              (qFun (coePi r u) * Real.cos (θ u)) * (qFun (coePi r v) * Real.cos (θ v)) +
              (qFun (coePi r u) * Real.sin (θ u)) * (qFun (coePi r v) * Real.sin (θ v))) =
            (β * (coePi r u * coePi r v)) * (isingSpin (σ₁ u) * isingSpin (σ₁ v)) +
            (β * (qFun (coePi r u) * qFun (coePi r v))) * Real.cos (θ u - θ v)
          rw [Real.cos_sub]; ring
        have hsite : (∑ x : Λ, inner ℝ (Phi3 (r, (σ₁, θ)) x : Vec 3) (B x)) =
            (∑ x : Λ, (b₀ x * coePi r x) * isingSpin (σ₁ x)) +
            (∑ x : Λ, (b_perp x * qFun (coePi r x)) * Real.cos (θ x - α x)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [PiLp.inner_apply, Fin.sum_univ_three]
          change B x 0 * (isingSpin (σ₁ x) * coePi r x) +
              B x 1 * (qFun (coePi r x) * Real.cos (θ x)) +
              B x 2 * (qFun (coePi r x) * Real.sin (θ x)) =
            (b₀ x * coePi r x) * isingSpin (σ₁ x) +
            (b_perp x * qFun (coePi r x)) * Real.cos (θ x - α x)
          rw [hB0 x, hB1 x, hB2 x, Real.cos_sub]; ring
        rw [hedge, hsite]; ring
      dsimp [Ψ]
      rw [hG_eq, hE_eq, Real.exp_add]
      change (isingWeight _ _ _ σ₁ * Real.exp (planarEnergy _ _ _ _ θ)) * _ = _
      ring
    simp_rw [hpt, integral_const_mul]
    unfold ampWeight3 isingZ planarZ
    dsimp only [cBool]
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    ring
  simp_rw [hslice]
  exact integral_const_mul cBool _

lemma interior_ratio_three_eq {d : ℕ} (β : ℝ) (Λ : Finset (Site d))
    (B : Λ → Vec 3) (b₀ b_perp α : Λ → ℝ)
    (hB0 : ∀ x, B x 0 = b₀ x)
    (hB1 : ∀ x, B x 1 = b_perp x * Real.cos (α x))
    (hB2 : ∀ x, B x 2 = b_perp x * Real.sin (α x))
    (G : (Λ → ℝ) → ℝ) (hG : Continuous G) :
    (∫ σ : Λ → Spin 3, Real.exp (interiorEnergyVec β Λ B σ) *
      G (fun x : Λ => qFun ((σ x : Vec 3) 0)) ∂(refMeasure Λ 3)) /
    (∫ σ : Λ → Spin 3, Real.exp (interiorEnergyVec β Λ B σ) ∂(refMeasure Λ 3)) =
    (∫ r : Λ → I01, ampWeight3 Λ β b₀ b_perp α r *
      G (fun x : Λ => qFun (coePi r x)) ∂(ampPriorPi Λ 3)) /
    (∫ r : Λ → I01, ampWeight3 Λ β b₀ b_perp α r ∂(ampPriorPi Λ 3)) := by
  have hN := interior_integral_three_eq β Λ B b₀ b_perp α hB0 hB1 hB2 G hG
  have hD := interior_integral_three_eq β Λ B b₀ b_perp α hB0 hB1 hB2 (fun _ => 1) continuous_const
  simp only [mul_one] at hD
  have hc : ((2 : ℝ) ^ Fintype.card Λ)⁻¹ ≠ 0 := by positivity
  rw [hN, hD, mul_div_mul_left _ _ hc]

/-! ### Coordinate Derivatives of Field-Tilted Log-Partition Factors -/

lemma ising_site_mean_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (hh : ∀ v, 0 ≤ h v) (i : V) :
    0 ≤ isingExpect E J h (fun σ => isingSpin (σ i)) := by
  have heq : (fun σ : V → Bool => isingSpin (σ i)) = spinProd {i} := by
    ext σ; simp [spinProd]
  rw [heq]
  exact ising_griffiths_first E J h hJ hh {i}

lemma planar_siteCos_mean_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (hh : ∀ v, 0 ≤ h v) (i : V) :
    0 ≤ planarExpect E J h 0 (fun θ => Real.cos (θ i)) := by
  let k : V → ℤ := fun v => if v = i then 1 else 0
  have hk := planar_cos_mean_nonneg E J h hJ hh k
  convert hk using 2
  ext θ
  congr 1
  calc θ i = ∑ v : V, if v = i then θ v else 0 := by simp
    _ = ∑ v : V, (k v : ℝ) * θ v :=
        Finset.sum_congr rfl fun v _ => by dsimp [k]; split_ifs <;> simp

lemma hasDerivAt_log_isingZ_r_field {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (β : ℝ) (c : V → ℝ) (r : V → ℝ) (i : V) :
    HasDerivAt
      (fun s : ℝ =>
        Real.log (isingZ E (fun e => β * edgeValProd (Function.update r i s) e)
          (fun v => c v * Function.update r i s v)))
      ((∑ e ∈ E,
        isingExpect E (fun e' => β * edgeValProd r e') (fun v => c v * r v)
          (fun σ => edgeSpin σ e) *
        (β * edgeProdD1 id (fun _ => (1 : ℝ)) i r e)) +
       isingExpect E (fun e' => β * edgeValProd r e') (fun v => c v * r v)
         (fun σ => isingSpin (σ i)) * c i) (r i) := by
  have h1 := hasDerivAt_log_isingZ_full E
    (fun s e => β * edgeValProd (Function.update r i s) e)
    (fun e => β * edgeProdD1 id (fun _ => (1 : ℝ)) i r e)
    (fun s v => c v * Function.update r i s v)
    (fun v => if v = i then c i else 0) (r i)
    (fun e _ => by
      have hd := hasDerivAt_edgeValProd id (fun _ => (1 : ℝ)) i r (r i) (hasDerivAt_id (r i)) e
      dsimp only [id_eq] at hd
      rw [Function.update_eq_self] at hd
      exact hd.const_mul β)
    (fun v => by
      have hd := (hasDerivAt_update_comp id (1 : ℝ) i v r (r i) (hasDerivAt_id (r i))).const_mul (c v)
      dsimp only [id_eq] at hd
      convert hd using 1
      by_cases hvi : v = i
      · subst hvi; simp
      · simp [hvi])
  simp only [Function.update_eq_self] at h1
  convert h1 using 1
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro v _ hvi; simp [hvi]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma hasDerivAt_log_isingZ_q_field {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (β : ℝ) (c : V → ℝ) (r : V → ℝ)
    (hr : ∀ v : V, 0 < r v ∧ r v < 1) (i : V) :
    HasDerivAt
      (fun s : ℝ =>
        Real.log (isingZ E
          (fun e => β * edgeValProd (fun v => qFun (Function.update r i s v)) e)
          (fun v => c v * qFun (Function.update r i s v))))
      ((∑ e ∈ E,
        isingExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
          (fun v => c v * qFun (r v)) (fun σ => edgeSpin σ e) *
        (β * edgeProdD1 qFun qDeriv i r e)) +
       isingExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
         (fun v => c v * qFun (r v)) (fun σ => isingSpin (σ i)) *
         (c i * qDeriv (r i))) (r i) := by
  have hq_i := hasDerivAt_qFun (r i) (hr i).1 (hr i).2
  have h1 := hasDerivAt_log_isingZ_full E
    (fun s e => β * edgeValProd (fun v => qFun (Function.update r i s v)) e)
    (fun e => β * edgeProdD1 qFun qDeriv i r e)
    (fun s v => c v * qFun (Function.update r i s v))
    (fun v => if v = i then c i * qDeriv (r i) else 0) (r i)
    (fun e _ => by
      have hd := hasDerivAt_edgeValProd qFun qDeriv i r (r i) hq_i e
      rw [Function.update_eq_self] at hd
      exact hd.const_mul β)
    (fun v => by
      have hd := (hasDerivAt_update_comp qFun (qDeriv (r i)) i v r (r i) hq_i).const_mul (c v)
      convert hd using 1
      by_cases hvi : v = i
      · subst hvi; simp
      · simp [hvi])
  simp only [Function.update_eq_self] at h1
  convert h1 using 1
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro v _ hvi; simp [hvi]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma hasDerivAt_log_planarZ_q_field {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (β : ℝ) (c α : V → ℝ) (r : V → ℝ)
    (hr : ∀ v : V, 0 < r v ∧ r v < 1) (i : V) :
    HasDerivAt
      (fun s : ℝ =>
        Real.log (planarZ E
          (fun e => β * edgeValProd (fun v => qFun (Function.update r i s v)) e)
          (fun v => c v * qFun (Function.update r i s v)) α))
      ((∑ e ∈ E,
        planarExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
          (fun v => c v * qFun (r v)) α (fun θ => edgeCos θ e) *
        (β * edgeProdD1 qFun qDeriv i r e)) +
       planarExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
         (fun v => c v * qFun (r v)) α (fun θ => Real.cos (θ i - α i)) *
         (c i * qDeriv (r i))) (r i) := by
  let a := r i / 2
  let b := (r i + 1) / 2
  have ha0 : 0 < a := by dsimp [a]; linarith [(hr i).1]
  have har : a < r i := by dsimp [a]; linarith [(hr i).1]
  have hrb : r i < b := by dsimp [b]; linarith [(hr i).2]
  have hb1 : b < 1 := by dsimp [b]; linarith [(hr i).2]
  let Mq : ℝ := 1 / Real.sqrt (1 - b ^ 2)
  have hMq : 0 ≤ Mq := div_nonneg zero_le_one (Real.sqrt_nonneg _)
  have h1 := hasDerivAt_log_planarZ_full E
    (fun s e => β * edgeValProd (fun v => qFun (Function.update r i s v)) e)
    (fun s e => β * edgeProdD1 qFun qDeriv i (Function.update r i s) e)
    (fun s v => c v * qFun (Function.update r i s v))
    (fun s v => if v = i then c i * qDeriv s else 0)
    α a b (r i) har hrb
    (fun _ => |β|) (fun _ => |β| * (2 * (1 * Mq)))
    (fun v => |c v|) (fun v => |c v| * Mq)
    (fun s hs e _ => by
      have hs0 : 0 < s := lt_of_lt_of_le ha0 hs.1
      have hs1 : s < 1 := lt_of_le_of_lt hs.2 hb1
      exact (hasDerivAt_edgeValProd qFun qDeriv i r s (hasDerivAt_qFun s hs0 hs1) e).const_mul β)
    (fun s hs v => by
      have hs0 : 0 < s := lt_of_lt_of_le ha0 hs.1
      have hs1 : s < 1 := lt_of_le_of_lt hs.2 hb1
      have hd := (hasDerivAt_update_comp qFun (qDeriv s) i v r s
        (hasDerivAt_qFun s hs0 hs1)).const_mul (c v)
      convert hd using 1
      by_cases hvi : v = i
      · subst hvi; simp
      · simp [hvi])
    (fun s hs e _ => by
      have hr' := update_mem_Ioo_pi hr i ⟨lt_of_lt_of_le ha0 hs.1, lt_of_le_of_lt hs.2 hb1⟩
      rw [abs_mul]
      calc |β| * |edgeValProd (fun v => qFun (Function.update r i s v)) e|
          ≤ |β| * (1 * 1) := mul_le_mul_of_nonneg_left
              (edgeValProd_abs_le _ 1 zero_le_one (fun v => qFun_abs_le_one _ (hr' v).1 (hr' v).2) e)
              (abs_nonneg _)
        _ = |β| := by ring)
    (fun s hs e _ => by
      have hr' := update_mem_Ioo_pi hr i ⟨lt_of_lt_of_le ha0 hs.1, lt_of_le_of_lt hs.2 hb1⟩
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine edgeProdD1_abs_le qFun qDeriv i (Function.update r i s) 1 Mq zero_le_one hMq
        (fun v => qFun_abs_le_one _ (hr' v).1 (hr' v).2) ?_ e
      simpa only [Function.update_self] using qDeriv_abs_le_on_Icc ha0 hb1 hs)
    (fun s hs v => by
      have hr' := update_mem_Ioo_pi hr i ⟨lt_of_lt_of_le ha0 hs.1, lt_of_le_of_lt hs.2 hb1⟩
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (qFun_abs_le_one _ (hr' v).1 (hr' v).2))
    (fun s hs v => by
      by_cases hvi : v = i
      · subst hvi; simp only [↓reduceIte, abs_mul]
        exact mul_le_mul_of_nonneg_left (qDeriv_abs_le_on_Icc ha0 hb1 hs) (abs_nonneg _)
      · simp only [hvi, ↓reduceIte, abs_zero]
        exact mul_nonneg (abs_nonneg _) hMq)
  simp only [Function.update_eq_self] at h1
  convert h1 using 1
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro v _ hvi; simp [hvi]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-! ### Step A: One-Hemisphere Comparison on `Λ` -/

lemma ampWeight2_hemisphere_ratio_mono {d : ℕ} (Λ : Finset (Site d))
    {β : ℝ} (hβ : 0 ≤ β) (b₀ b₁ c_ref : Λ → ℝ)
    (hb₀ : ∀ v, 0 ≤ b₀ v) (hb₁ : ∀ v, |b₁ v| ≤ c_ref v) :
    Monotone (fun r : Λ → I01 => ampWeight2 Λ β b₀ b₁ r / ampWeight2 Λ β 0 c_ref r) := by
  let E := internalEdgesSub Λ
  let L : (Λ → ℝ) → ℝ := fun r =>
    (Real.log (isingZ E (fun e => β * edgeValProd r e) (fun v => b₀ v * r v)) -
      Real.log (isingZ E (fun e => β * edgeValProd r e) 0)) +
    (Real.log (isingZ E (fun e => β * edgeValProd (fun v => qFun (r v)) e)
        (fun v => b₁ v * qFun (r v))) -
      Real.log (isingZ E (fun e => β * edgeValProd (fun v => qFun (r v)) e)
        (fun v => c_ref v * qFun (r v))))
  have hratio_eq : ∀ r : Λ → I01,
      ampWeight2 Λ β b₀ b₁ r / ampWeight2 Λ β 0 c_ref r = Real.exp (L (coePi r)) := by
    intro r
    dsimp [L, E]
    have h0 : (fun _ : Λ => (0 : ℝ)) = 0 := rfl
    rw [Real.exp_add, Real.exp_sub, Real.exp_sub,
      Real.exp_log (isingZ_pos _ _ _), Real.exp_log (isingZ_pos _ _ _),
      Real.exp_log (isingZ_pos _ _ _), Real.exp_log (isingZ_pos _ _ _)]
    unfold ampWeight2
    simp only [Pi.zero_apply, zero_mul, h0]
    exact (div_mul_div_comm _ _ _ _).symm
  have hL_cont : Continuous (fun r : Λ → I01 => L (coePi r)) := by
    have hexp_cont : Continuous (fun r : Λ → I01 => Real.exp (L (coePi r))) := by
      simp_rw [← hratio_eq]
      exact (continuous_ampWeight2 Λ β b₀ b₁).div (continuous_ampWeight2 Λ β 0 c_ref)
        fun r => (ampWeight2_pos _ _ _ _ r).ne'
    have hlog := Continuous.log hexp_cont fun r => (Real.exp_pos _).ne'
    simpa only [Real.log_exp] using hlog
  have hL_mono : Monotone (fun r : Λ → I01 => L (coePi r)) := by
    refine monotone_on_i01_pi_of_deriv_nonneg L hL_cont fun r hr i => ?_
    have hd_long_b := hasDerivAt_log_isingZ_r_field E β b₀ r i
    have hd_long_0 := hasDerivAt_log_isingZ_r_field E β 0 r i
    simp only [Pi.zero_apply, zero_mul, mul_zero, add_zero] at hd_long_0
    have h0_fn : (fun _ : Λ => (0 : ℝ)) = 0 := rfl
    rw [h0_fn] at hd_long_0
    have hd_trans_b := hasDerivAt_log_isingZ_q_field E β b₁ r hr i
    have hd_trans_ref := hasDerivAt_log_isingZ_q_field E β c_ref r hr i
    have hd_all := (hd_long_b.fun_sub hd_long_0).fun_add (hd_trans_b.fun_sub hd_trans_ref)
    refine ⟨_, ?_, hd_all⟩
    have hJ1_nn : ∀ e ∈ E, 0 ≤ β * edgeValProd r e := fun e _ =>
      mul_nonneg hβ (edgeValProd_nonneg r (fun v => (hr v).1.le) e)
    have hh1_nn : ∀ v : Λ, 0 ≤ b₀ v * r v := fun v => mul_nonneg (hb₀ v) (hr v).1.le
    have hJ2_nn : ∀ e ∈ E, 0 ≤ β * edgeValProd (fun v => qFun (r v)) e := fun e _ =>
      mul_nonneg hβ (edgeValProd_nonneg _ (fun v => qFun_nonneg _) e)
    have hh2_le : ∀ v : Λ, |b₁ v * qFun (r v)| ≤ c_ref v * qFun (r v) := fun v => by
      rw [abs_mul, abs_of_nonneg (qFun_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hb₁ v) (qFun_nonneg _)
    have hh2_ref_nn : ∀ v : Λ, 0 ≤ c_ref v * qFun (r v) := fun v =>
      (abs_nonneg _).trans (hh2_le v)
    have hc_ref_nn : 0 ≤ c_ref i := (abs_nonneg _).trans (hb₁ i)
    have hlong_nn : 0 ≤
        ((∑ e ∈ E, isingExpect E (fun e' => β * edgeValProd r e') (fun v => b₀ v * r v)
            (fun σ => edgeSpin σ e) * (β * edgeProdD1 id (fun _ => (1 : ℝ)) i r e)) +
          isingExpect E (fun e' => β * edgeValProd r e') (fun v => b₀ v * r v)
            (fun σ => isingSpin (σ i)) * b₀ i) -
        (∑ e ∈ E, isingExpect E (fun e' => β * edgeValProd r e') 0
            (fun σ => edgeSpin σ e) * (β * edgeProdD1 id (fun _ => (1 : ℝ)) i r e)) := by
      rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
      refine add_nonneg (Finset.sum_nonneg fun e _ => ?_)
        (mul_nonneg (ising_site_mean_nonneg E _ _ hJ1_nn hh1_nn i) (hb₀ i))
      rw [← sub_mul]
      exact mul_nonneg
        (sub_nonneg.mpr (isingExpect_edgeSpin_mono_field E _ 0 _ hJ1_nn (fun _ => le_rfl) hh1_nn e))
        (mul_nonneg hβ (edgeProdD1_nonneg id (fun _ => (1 : ℝ)) i r (fun v => (hr v).1.le) zero_le_one e))
    have htrans_nn : 0 ≤
        ((∑ e ∈ E, isingExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
            (fun v => b₁ v * qFun (r v)) (fun σ => edgeSpin σ e) *
            (β * edgeProdD1 qFun qDeriv i r e)) +
          isingExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
            (fun v => b₁ v * qFun (r v)) (fun σ => isingSpin (σ i)) * (b₁ i * qDeriv (r i))) -
        ((∑ e ∈ E, isingExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
            (fun v => c_ref v * qFun (r v)) (fun σ => edgeSpin σ e) *
            (β * edgeProdD1 qFun qDeriv i r e)) +
          isingExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
            (fun v => c_ref v * qFun (r v)) (fun σ => isingSpin (σ i)) * (c_ref i * qDeriv (r i))) := by
      rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
      refine add_nonneg (Finset.sum_nonneg fun e _ => ?_) ?_
      · rw [← sub_mul]
        have hexp_le : isingExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
            (fun v => b₁ v * qFun (r v)) (fun σ => edgeSpin σ e) ≤
            isingExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
            (fun v => c_ref v * qFun (r v)) (fun σ => edgeSpin σ e) :=
          (le_abs_self _).trans (isingExpect_edgeSpin_abs_le E _ _ _ hJ2_nn hh2_le e)
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hexp_le)
          (mul_nonpos_of_nonneg_of_nonpos hβ
            (edgeProdD1_nonpos qFun qDeriv i r (fun _ => qFun_nonneg _) (qDeriv_nonpos _ (hr i).1) e))
      · have hfactor :
            isingExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
              (fun v => b₁ v * qFun (r v)) (fun σ => isingSpin (σ i)) * (b₁ i * qDeriv (r i)) -
            isingExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
              (fun v => c_ref v * qFun (r v)) (fun σ => isingSpin (σ i)) * (c_ref i * qDeriv (r i)) =
            (isingExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
              (fun v => b₁ v * qFun (r v)) (fun σ => isingSpin (σ i)) * b₁ i -
             isingExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
              (fun v => c_ref v * qFun (r v)) (fun σ => isingSpin (σ i)) * c_ref i) * qDeriv (r i) := by
          ring
        rw [hfactor]
        have hsite_abs := isingExpect_site_abs_le E _ _ _ hJ2_nn hh2_le i
        have hprod_le :
            isingExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
              (fun v => b₁ v * qFun (r v)) (fun σ => isingSpin (σ i)) * b₁ i ≤
            isingExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
              (fun v => c_ref v * qFun (r v)) (fun σ => isingSpin (σ i)) * c_ref i := by
          calc _ ≤ |isingExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
                    (fun v => b₁ v * qFun (r v)) (fun σ => isingSpin (σ i)) * b₁ i| := le_abs_self _
            _ = |isingExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
                    (fun v => b₁ v * qFun (r v)) (fun σ => isingSpin (σ i))| * |b₁ i| := abs_mul _ _
            _ ≤ isingExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
                    (fun v => c_ref v * qFun (r v)) (fun σ => isingSpin (σ i)) * c_ref i :=
                  mul_le_mul hsite_abs (hb₁ i) (abs_nonneg _)
                    (ising_site_mean_nonneg E _ _ hJ2_nn hh2_ref_nn i)
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hprod_le) (qDeriv_nonpos _ (hr i).1)
    exact add_nonneg hlong_nn htrans_nn
  intro x y hxy
  dsimp only
  rw [hratio_eq x, hratio_eq y, Real.exp_le_exp]
  exact hL_mono hxy

lemma ampWeight3_hemisphere_ratio_mono {d : ℕ} (Λ : Finset (Site d))
    {β : ℝ} (hβ : 0 ≤ β) (b₀ b_perp c_ref α : Λ → ℝ)
    (hb₀ : ∀ v, 0 ≤ b₀ v) (hb_perp_nn : ∀ v, 0 ≤ b_perp v) (hb_perp_le : ∀ v, b_perp v ≤ c_ref v) :
    Monotone (fun r : Λ → I01 => ampWeight3 Λ β b₀ b_perp α r / ampWeight3 Λ β 0 c_ref 0 r) := by
  let E := internalEdgesSub Λ
  let L : (Λ → ℝ) → ℝ := fun r =>
    (Real.log (isingZ E (fun e => β * edgeValProd r e) (fun v => b₀ v * r v)) -
      Real.log (isingZ E (fun e => β * edgeValProd r e) 0)) +
    (Real.log (planarZ E (fun e => β * edgeValProd (fun v => qFun (r v)) e)
        (fun v => b_perp v * qFun (r v)) α) -
      Real.log (planarZ E (fun e => β * edgeValProd (fun v => qFun (r v)) e)
        (fun v => c_ref v * qFun (r v)) 0))
  have hratio_eq : ∀ r : Λ → I01,
      ampWeight3 Λ β b₀ b_perp α r / ampWeight3 Λ β 0 c_ref 0 r = Real.exp (L (coePi r)) := by
    intro r
    dsimp [L, E]
    have h0 : (fun _ : Λ => (0 : ℝ)) = 0 := rfl
    rw [Real.exp_add, Real.exp_sub, Real.exp_sub,
      Real.exp_log (isingZ_pos _ _ _), Real.exp_log (isingZ_pos _ _ _),
      Real.exp_log (planarZ_full_pos _ _ _ _), Real.exp_log (planarZ_full_pos _ _ _ _)]
    unfold ampWeight3
    simp only [Pi.zero_apply, zero_mul, h0]
    exact (div_mul_div_comm _ _ _ _).symm
  have hL_cont : Continuous (fun r : Λ → I01 => L (coePi r)) := by
    have hexp_cont : Continuous (fun r : Λ → I01 => Real.exp (L (coePi r))) := by
      simp_rw [← hratio_eq]
      exact (continuous_ampWeight3 Λ β b₀ b_perp α).div (continuous_ampWeight3 Λ β 0 c_ref 0)
        fun r => (ampWeight3_pos _ _ _ _ _ r).ne'
    have hlog := Continuous.log hexp_cont fun r => (Real.exp_pos _).ne'
    simpa only [Real.log_exp] using hlog
  have hL_mono : Monotone (fun r : Λ → I01 => L (coePi r)) := by
    refine monotone_on_i01_pi_of_deriv_nonneg L hL_cont fun r hr i => ?_
    have hd_long_b := hasDerivAt_log_isingZ_r_field E β b₀ r i
    have hd_long_0 := hasDerivAt_log_isingZ_r_field E β 0 r i
    simp only [Pi.zero_apply, zero_mul, mul_zero, add_zero] at hd_long_0
    have h0_fn : (fun _ : Λ => (0 : ℝ)) = 0 := rfl
    rw [h0_fn] at hd_long_0
    have hd_trans_b := hasDerivAt_log_planarZ_q_field E β b_perp α r hr i
    have hd_trans_ref := hasDerivAt_log_planarZ_q_field E β c_ref 0 r hr i
    have hd_all := (hd_long_b.fun_sub hd_long_0).fun_add (hd_trans_b.fun_sub hd_trans_ref)
    refine ⟨_, ?_, hd_all⟩
    have hJ1_nn : ∀ e ∈ E, 0 ≤ β * edgeValProd r e := fun e _ =>
      mul_nonneg hβ (edgeValProd_nonneg r (fun v => (hr v).1.le) e)
    have hh1_nn : ∀ v : Λ, 0 ≤ b₀ v * r v := fun v => mul_nonneg (hb₀ v) (hr v).1.le
    have hJ2_nn : ∀ e ∈ E, 0 ≤ β * edgeValProd (fun v => qFun (r v)) e := fun e _ =>
      mul_nonneg hβ (edgeValProd_nonneg _ (fun v => qFun_nonneg _) e)
    have hh2_b_nn : ∀ v : Λ, 0 ≤ b_perp v * qFun (r v) := fun v =>
      mul_nonneg (hb_perp_nn v) (qFun_nonneg _)
    have hh2_le : ∀ v : Λ, b_perp v * qFun (r v) ≤ c_ref v * qFun (r v) := fun v =>
      mul_le_mul_of_nonneg_right (hb_perp_le v) (qFun_nonneg _)
    have hh2_ref_nn : ∀ v : Λ, 0 ≤ c_ref v * qFun (r v) := fun v =>
      (hh2_b_nn v).trans (hh2_le v)
    have hlong_nn : 0 ≤
        ((∑ e ∈ E, isingExpect E (fun e' => β * edgeValProd r e') (fun v => b₀ v * r v)
            (fun σ => edgeSpin σ e) * (β * edgeProdD1 id (fun _ => (1 : ℝ)) i r e)) +
          isingExpect E (fun e' => β * edgeValProd r e') (fun v => b₀ v * r v)
            (fun σ => isingSpin (σ i)) * b₀ i) -
        (∑ e ∈ E, isingExpect E (fun e' => β * edgeValProd r e') 0
            (fun σ => edgeSpin σ e) * (β * edgeProdD1 id (fun _ => (1 : ℝ)) i r e)) := by
      rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
      refine add_nonneg (Finset.sum_nonneg fun e _ => ?_)
        (mul_nonneg (ising_site_mean_nonneg E _ _ hJ1_nn hh1_nn i) (hb₀ i))
      rw [← sub_mul]
      exact mul_nonneg
        (sub_nonneg.mpr (isingExpect_edgeSpin_mono_field E _ 0 _ hJ1_nn (fun _ => le_rfl) hh1_nn e))
        (mul_nonneg hβ (edgeProdD1_nonneg id (fun _ => (1 : ℝ)) i r (fun v => (hr v).1.le) zero_le_one e))
    have htrans_nn : 0 ≤
        ((∑ e ∈ E, planarExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
            (fun v => b_perp v * qFun (r v)) α (fun θ => edgeCos θ e) *
            (β * edgeProdD1 qFun qDeriv i r e)) +
          planarExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
            (fun v => b_perp v * qFun (r v)) α (fun θ => Real.cos (θ i - α i)) *
            (b_perp i * qDeriv (r i))) -
        ((∑ e ∈ E, planarExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
            (fun v => c_ref v * qFun (r v)) 0 (fun θ => edgeCos θ e) *
            (β * edgeProdD1 qFun qDeriv i r e)) +
          planarExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
            (fun v => c_ref v * qFun (r v)) 0 (fun θ => Real.cos (θ i - (0 : Λ → ℝ) i)) *
            (c_ref i * qDeriv (r i))) := by
      rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
      refine add_nonneg (Finset.sum_nonneg fun e _ => ?_) ?_
      · rw [← sub_mul]
        have hexp_le : planarExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
            (fun v => b_perp v * qFun (r v)) α (fun θ => edgeCos θ e) ≤
            planarExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
            (fun v => c_ref v * qFun (r v)) 0 (fun θ => edgeCos θ e) :=
          (le_abs_self _).trans (planarExpect_edgeCos_abs_le E _ _ _ α hJ2_nn hh2_b_nn hh2_le e)
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hexp_le)
          (mul_nonpos_of_nonneg_of_nonpos hβ
            (edgeProdD1_nonpos qFun qDeriv i r (fun _ => qFun_nonneg _) (qDeriv_nonpos _ (hr i).1) e))
      · simp only [Pi.zero_apply, sub_zero]
        have hfactor :
            planarExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
              (fun v => b_perp v * qFun (r v)) α (fun θ => Real.cos (θ i - α i)) *
              (b_perp i * qDeriv (r i)) -
            planarExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
              (fun v => c_ref v * qFun (r v)) 0 (fun θ => Real.cos (θ i)) *
              (c_ref i * qDeriv (r i)) =
            (planarExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
              (fun v => b_perp v * qFun (r v)) α (fun θ => Real.cos (θ i - α i)) * b_perp i -
             planarExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
              (fun v => c_ref v * qFun (r v)) 0 (fun θ => Real.cos (θ i)) * c_ref i) * qDeriv (r i) := by
          ring
        rw [hfactor]
        have hsite_abs := planarExpect_siteCos_abs_le E _ _ _ α hJ2_nn hh2_b_nn hh2_le i
        have hprod_le :
            planarExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
              (fun v => b_perp v * qFun (r v)) α (fun θ => Real.cos (θ i - α i)) * b_perp i ≤
            planarExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
              (fun v => c_ref v * qFun (r v)) 0 (fun θ => Real.cos (θ i)) * c_ref i := by
          calc _ ≤ |planarExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
                    (fun v => b_perp v * qFun (r v)) α (fun θ => Real.cos (θ i - α i))| * b_perp i :=
                  mul_le_mul_of_nonneg_right (le_abs_self _) (hb_perp_nn i)
            _ ≤ planarExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
                    (fun v => c_ref v * qFun (r v)) 0 (fun θ => Real.cos (θ i)) * c_ref i :=
                  mul_le_mul hsite_abs (hb_perp_le i) (hb_perp_nn i)
                    (planar_siteCos_mean_nonneg E _ _ hJ2_nn hh2_ref_nn i)
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hprod_le) (qDeriv_nonpos _ (hr i).1)
    exact add_nonneg hlong_nn htrans_nn
  intro x y hxy
  dsimp only
  rw [hratio_eq x, hratio_eq y, Real.exp_le_exp]
  exact hL_mono hxy

/-! ### Step B1: Aligned Field-Pinning Ratio Antitonicity -/

lemma ampWeight2_pin_ratio_anti {d : ℕ} (Λ : Finset (Site d))
    {β : ℝ} (hβ : 0 ≤ β) (c_ref c_H : Λ → ℝ)
    (hc_ref : ∀ v, 0 ≤ c_ref v) (hc_le : ∀ v, c_ref v ≤ c_H v) :
    Antitone (fun r : Λ → I01 => ampWeight2 Λ β 0 c_H r / ampWeight2 Λ β 0 c_ref r) := by
  let E := internalEdgesSub Λ
  let L : (Λ → ℝ) → ℝ := fun r =>
    Real.log (isingZ E (fun e => β * edgeValProd (fun v => qFun (r v)) e)
        (fun v => c_H v * qFun (r v))) -
      Real.log (isingZ E (fun e => β * edgeValProd (fun v => qFun (r v)) e)
        (fun v => c_ref v * qFun (r v)))
  have hratio_eq : ∀ r : Λ → I01,
      ampWeight2 Λ β 0 c_H r / ampWeight2 Λ β 0 c_ref r = Real.exp (L (coePi r)) := by
    intro r
    dsimp [L, E]
    rw [Real.exp_sub, Real.exp_log (isingZ_pos _ _ _), Real.exp_log (isingZ_pos _ _ _)]
    unfold ampWeight2
    have h1 := (isingZ_pos E (fun e => β * edgeValProd (coePi r) e)
      (fun x => (0 : Λ → ℝ) x * coePi r x)).ne'
    exact mul_div_mul_left _ _ h1
  have hL_cont : Continuous (fun r : Λ → I01 => L (coePi r)) := by
    have hexp_cont : Continuous (fun r : Λ → I01 => Real.exp (L (coePi r))) := by
      simp_rw [← hratio_eq]
      exact (continuous_ampWeight2 Λ β 0 c_H).div (continuous_ampWeight2 Λ β 0 c_ref)
        fun r => (ampWeight2_pos _ _ _ _ r).ne'
    have hlog := Continuous.log hexp_cont fun r => (Real.exp_pos _).ne'
    simpa only [Real.log_exp] using hlog
  have hL_anti : Antitone (fun r : Λ → I01 => L (coePi r)) := by
    refine antitone_on_i01_pi_of_deriv_nonpos L hL_cont fun r hr i => ?_
    have hd_H := hasDerivAt_log_isingZ_q_field E β c_H r hr i
    have hd_ref := hasDerivAt_log_isingZ_q_field E β c_ref r hr i
    refine ⟨_, ?_, hd_H.fun_sub hd_ref⟩
    have hJ2_nn : ∀ e ∈ E, 0 ≤ β * edgeValProd (fun v => qFun (r v)) e := fun e _ =>
      mul_nonneg hβ (edgeValProd_nonneg _ (fun v => qFun_nonneg _) e)
    have hh_ref_nn : ∀ v : Λ, 0 ≤ c_ref v * qFun (r v) := fun v =>
      mul_nonneg (hc_ref v) (qFun_nonneg _)
    have hh_le : ∀ v : Λ, c_ref v * qFun (r v) ≤ c_H v * qFun (r v) := fun v =>
      mul_le_mul_of_nonneg_right (hc_le v) (qFun_nonneg _)
    rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
    refine add_nonpos (Finset.sum_nonpos fun e _ => ?_) ?_
    · rw [← sub_mul]
      exact mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (isingExpect_edgeSpin_mono_field E _ _ _ hJ2_nn hh_ref_nn hh_le e))
        (mul_nonpos_of_nonneg_of_nonpos hβ
          (edgeProdD1_nonpos qFun qDeriv i r (fun _ => qFun_nonneg _) (qDeriv_nonpos _ (hr i).1) e))
    · have hfactor :
          isingExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
            (fun v => c_H v * qFun (r v)) (fun σ => isingSpin (σ i)) * (c_H i * qDeriv (r i)) -
          isingExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
            (fun v => c_ref v * qFun (r v)) (fun σ => isingSpin (σ i)) * (c_ref i * qDeriv (r i)) =
          (isingExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
            (fun v => c_H v * qFun (r v)) (fun σ => isingSpin (σ i)) * c_H i -
           isingExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
            (fun v => c_ref v * qFun (r v)) (fun σ => isingSpin (σ i)) * c_ref i) * qDeriv (r i) := by
        ring
      rw [hfactor]
      have hprod_le :
          isingExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
            (fun v => c_ref v * qFun (r v)) (fun σ => isingSpin (σ i)) * c_ref i ≤
          isingExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
            (fun v => c_H v * qFun (r v)) (fun σ => isingSpin (σ i)) * c_H i :=
        mul_le_mul (isingExpect_site_mono_field E _ _ _ hJ2_nn hh_ref_nn hh_le i)
          (hc_le i) (hc_ref i)
          (ising_site_mean_nonneg E _ _ hJ2_nn (fun v => (hh_ref_nn v).trans (hh_le v)) i)
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hprod_le) (qDeriv_nonpos _ (hr i).1)
  intro x y hxy
  dsimp only
  rw [hratio_eq x, hratio_eq y, Real.exp_le_exp]
  exact hL_anti hxy

lemma ampWeight3_pin_ratio_anti {d : ℕ} (Λ : Finset (Site d))
    {β : ℝ} (hβ : 0 ≤ β) (c_ref c_H : Λ → ℝ)
    (hc_ref : ∀ v, 0 ≤ c_ref v) (hc_le : ∀ v, c_ref v ≤ c_H v) :
    Antitone (fun r : Λ → I01 => ampWeight3 Λ β 0 c_H 0 r / ampWeight3 Λ β 0 c_ref 0 r) := by
  let E := internalEdgesSub Λ
  let L : (Λ → ℝ) → ℝ := fun r =>
    Real.log (planarZ E (fun e => β * edgeValProd (fun v => qFun (r v)) e)
        (fun v => c_H v * qFun (r v)) 0) -
      Real.log (planarZ E (fun e => β * edgeValProd (fun v => qFun (r v)) e)
        (fun v => c_ref v * qFun (r v)) 0)
  have hratio_eq : ∀ r : Λ → I01,
      ampWeight3 Λ β 0 c_H 0 r / ampWeight3 Λ β 0 c_ref 0 r = Real.exp (L (coePi r)) := by
    intro r
    dsimp [L, E]
    rw [Real.exp_sub, Real.exp_log (planarZ_full_pos _ _ _ _),
      Real.exp_log (planarZ_full_pos _ _ _ _)]
    unfold ampWeight3
    have h1 := (isingZ_pos E (fun e => β * edgeValProd (coePi r) e)
      (fun x => (0 : Λ → ℝ) x * coePi r x)).ne'
    exact mul_div_mul_left _ _ h1
  have hL_cont : Continuous (fun r : Λ → I01 => L (coePi r)) := by
    have hexp_cont : Continuous (fun r : Λ → I01 => Real.exp (L (coePi r))) := by
      simp_rw [← hratio_eq]
      exact (continuous_ampWeight3 Λ β 0 c_H 0).div (continuous_ampWeight3 Λ β 0 c_ref 0)
        fun r => (ampWeight3_pos _ _ _ _ _ r).ne'
    have hlog := Continuous.log hexp_cont fun r => (Real.exp_pos _).ne'
    simpa only [Real.log_exp] using hlog
  have hL_anti : Antitone (fun r : Λ → I01 => L (coePi r)) := by
    refine antitone_on_i01_pi_of_deriv_nonpos L hL_cont fun r hr i => ?_
    have hd_H := hasDerivAt_log_planarZ_q_field E β c_H 0 r hr i
    have hd_ref := hasDerivAt_log_planarZ_q_field E β c_ref 0 r hr i
    refine ⟨_, ?_, hd_H.fun_sub hd_ref⟩
    have hJ2_nn : ∀ e ∈ E, 0 ≤ β * edgeValProd (fun v => qFun (r v)) e := fun e _ =>
      mul_nonneg hβ (edgeValProd_nonneg _ (fun v => qFun_nonneg _) e)
    have hh_ref_nn : ∀ v : Λ, 0 ≤ c_ref v * qFun (r v) := fun v =>
      mul_nonneg (hc_ref v) (qFun_nonneg _)
    have hh_le : ∀ v : Λ, c_ref v * qFun (r v) ≤ c_H v * qFun (r v) := fun v =>
      mul_le_mul_of_nonneg_right (hc_le v) (qFun_nonneg _)
    rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
    refine add_nonpos (Finset.sum_nonpos fun e _ => ?_) ?_
    · rw [← sub_mul]
      exact mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (planarExpect_edgeCos_mono_field E _ _ _ hJ2_nn hh_ref_nn hh_le e))
        (mul_nonpos_of_nonneg_of_nonpos hβ
          (edgeProdD1_nonpos qFun qDeriv i r (fun _ => qFun_nonneg _) (qDeriv_nonpos _ (hr i).1) e))
    · simp only [Pi.zero_apply, sub_zero]
      have hfactor :
          planarExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
            (fun v => c_H v * qFun (r v)) 0 (fun θ => Real.cos (θ i)) * (c_H i * qDeriv (r i)) -
          planarExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
            (fun v => c_ref v * qFun (r v)) 0 (fun θ => Real.cos (θ i)) * (c_ref i * qDeriv (r i)) =
          (planarExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
            (fun v => c_H v * qFun (r v)) 0 (fun θ => Real.cos (θ i)) * c_H i -
           planarExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
            (fun v => c_ref v * qFun (r v)) 0 (fun θ => Real.cos (θ i)) * c_ref i) * qDeriv (r i) := by
        ring
      rw [hfactor]
      have hprod_le :
          planarExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
            (fun v => c_ref v * qFun (r v)) 0 (fun θ => Real.cos (θ i)) * c_ref i ≤
          planarExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
            (fun v => c_H v * qFun (r v)) 0 (fun θ => Real.cos (θ i)) * c_H i :=
        mul_le_mul (planarExpect_cos_mono_field E _ _ _ hJ2_nn hh_ref_nn hh_le i)
          (hc_le i) (hc_ref i)
          (planar_siteCos_mean_nonneg E _ _ hJ2_nn (fun v => (hh_ref_nn v).trans (hh_le v)) i)
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hprod_le) (qDeriv_nonpos _ (hr i).1)
  intro x y hxy
  dsimp only
  rw [hratio_eq x, hratio_eq y, Real.exp_le_exp]
  exact hL_anti hxy

/-! ### Step B2: Laplace External-Field Pinning Limit (`H → +∞`) -/

lemma spin_eq_of_spinDot_eq_one {n : ℕ} {e s : Spin n} (h : spinDot e s = 1) : s = e := by
  have he : ‖(e : Vec n)‖ = 1 := mem_sphere_zero_iff_norm.mp e.2
  have hs : ‖(s : Vec n)‖ = 1 := mem_sphere_zero_iff_norm.mp s.2
  have hsq : ‖(s : Vec n) - (e : Vec n)‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hs, he, real_inner_comm (e : Vec n) (s : Vec n)]
    change 1 ^ 2 - 2 * spinDot e s + 1 ^ 2 = 0
    linarith
  have h0 : ‖(s : Vec n) - (e : Vec n)‖ = 0 := by
    nlinarith [norm_nonneg ((s : Vec n) - (e : Vec n))]
  exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp h0))

lemma laplace_ratio_tendsto {Out : Type*} [Fintype Out] {n : ℕ} [NeZero n]
    (A B S : (Out → Spin n) → ℝ)
    (hA_cont : Continuous A) (hB_cont : Continuous B) (hS_cont : Continuous S)
    (hB_pos : ∀ τ, 0 < B τ)
    (τ₀ : Out → Spin n)
    (_hS_nonpos : ∀ τ, S τ ≤ 0) (hS_zero : S τ₀ = 0)
    (hS_uniq : ∀ τ, S τ = 0 → τ = τ₀) :
    let μ_out := Measure.pi (fun _ : Out => uniformSpin n)
    Tendsto (fun H : ℝ =>
      (∫ τ, Real.exp (H * S τ) * A τ ∂μ_out) /
        (∫ τ, Real.exp (H * S τ) * B τ ∂μ_out))
      atTop (𝓝 (A τ₀ / B τ₀)) := by
  intro μ_out
  have : Nonempty (Out → Spin n) := ⟨τ₀⟩
  let r₀ : ℝ := A τ₀ / B τ₀
  let C_fn : (Out → Spin n) → ℝ := fun τ => A τ - r₀ * B τ
  have hC_cont : Continuous C_fn := hA_cont.sub (continuous_const.mul hB_cont)
  have hC_zero : C_fn τ₀ = 0 := by
    dsimp [C_fn, r₀]; rw [div_mul_cancel₀ _ (hB_pos τ₀).ne', sub_self]
  rw [Metric.tendsto_atTop]
  intro ε hε
  let b₀ : ℝ := B τ₀ / 2
  have hb₀_pos : 0 < b₀ := half_pos (hB_pos τ₀)
  let η : ℝ := (ε / 2) * b₀
  have hη_pos : 0 < η := mul_pos (half_pos hε) hb₀_pos
  let U : Set (Out → Spin n) := {τ | |C_fn τ| < η} ∩ {τ | b₀ < B τ}
  have hU_open : IsOpen U :=
    (isOpen_lt hC_cont.abs continuous_const).inter (isOpen_lt continuous_const hB_cont)
  have hτ₀_U : τ₀ ∈ U := by
    refine ⟨?_, ?_⟩
    · show |C_fn τ₀| < η; rw [hC_zero, abs_zero]; exact hη_pos
    · show b₀ < B τ₀; dsimp [b₀]; linarith [hB_pos τ₀]
  have hZH_pos : ∀ H : ℝ, 0 < ∫ τ, Real.exp (H * S τ) * B τ ∂μ_out := fun H =>
    integral_pos_of_continuous_pos μ_out
      ((Real.continuous_exp.comp (continuous_const.mul hS_cont)).mul hB_cont)
      (fun τ => mul_pos (Real.exp_pos _) (hB_pos τ))
  have hdiff_eq : ∀ H : ℝ,
      dist ((∫ τ, Real.exp (H * S τ) * A τ ∂μ_out) /
              (∫ τ, Real.exp (H * S τ) * B τ ∂μ_out)) r₀ =
        |∫ τ, Real.exp (H * S τ) * C_fn τ ∂μ_out| /
          (∫ τ, Real.exp (H * S τ) * B τ ∂μ_out) := by
    intro H
    set ZH := ∫ τ, Real.exp (H * S τ) * B τ ∂μ_out
    have hZH : 0 < ZH := hZH_pos H
    have hExpCont : Continuous (fun τ => Real.exp (H * S τ)) :=
      Real.continuous_exp.comp (continuous_const.mul hS_cont)
    have hnum : (∫ τ, Real.exp (H * S τ) * A τ ∂μ_out) - r₀ * ZH =
        ∫ τ, Real.exp (H * S τ) * C_fn τ ∂μ_out := by
      dsimp [ZH]
      rw [← integral_const_mul,
        ← integral_sub
          (f := fun τ => Real.exp (H * S τ) * A τ)
          (g := fun τ => r₀ * (Real.exp (H * S τ) * B τ))
          (continuous_integrable_compact (hExpCont.mul hA_cont))
          (continuous_integrable_compact (continuous_const.mul (hExpCont.mul hB_cont)))]
      refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
      dsimp [C_fn]; ring
    rw [Real.dist_eq, div_sub' hZH.ne', mul_comm ZH r₀, hnum, abs_div, abs_of_pos hZH]
  by_cases hUc : Uᶜ.Nonempty
  · have hUc_compact : IsCompact Uᶜ := hU_open.isClosed_compl.isCompact
    obtain ⟨τ₁, hτ₁_mem, hτ₁_max⟩ := hUc_compact.exists_isMaxOn hUc hS_cont.continuousOn
    have hτ₁_ne : τ₁ ≠ τ₀ := fun h => hτ₁_mem (h ▸ hτ₀_U)
    have hS_τ₁_neg : S τ₁ < 0 :=
      lt_of_le_of_ne (_hS_nonpos τ₁) (fun h0 => hτ₁_ne (hS_uniq τ₁ h0))
    let δ : ℝ := -S τ₁
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    have hS_le_compl : ∀ τ ∈ Uᶜ, S τ ≤ -δ := fun τ hτ => by
      have hm : S τ ≤ S τ₁ := hτ₁_max hτ
      dsimp [δ]; linarith
    let V : Set (Out → Spin n) := U ∩ {τ | -δ / 2 < S τ}
    have hV_open : IsOpen V := hU_open.inter (isOpen_lt continuous_const hS_cont)
    have hτ₀_S : -δ / 2 < S τ₀ := by rw [hS_zero]; linarith
    have hV_ne : V.Nonempty := ⟨τ₀, hτ₀_U, hτ₀_S⟩
    have hV_meas_pos : 0 < μ_out V := pi_uniformSpin_open_pos hV_open hV_ne
    have hV_real_pos : 0 < μ_out.real V := by
      rw [Measure.real]
      exact ENNReal.toReal_pos hV_meas_pos.ne' (measure_ne_top _ _)
    obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn hC_cont.continuousOn
    let M : ℝ := max M₀ 0
    have hM_nn : 0 ≤ M := le_max_right _ _
    have hC_bound : ∀ τ, |C_fn τ| ≤ M := fun τ => by
      have h1 : |C_fn τ| ≤ M₀ := by simpa [Real.norm_eq_abs] using hM₀ τ (Set.mem_univ τ)
      exact h1.trans (le_max_left _ _)
    let K : ℝ := (M + 1) / (b₀ * μ_out.real V)
    have hden_pos : 0 < b₀ * μ_out.real V := mul_pos hb₀_pos hV_real_pos
    have hK_pos : 0 < K := div_pos (by linarith) hden_pos
    let N : ℝ := max 0 (-(2 / δ) * Real.log ((ε / 2) / K) + 1)
    refine ⟨N, fun H hH => ?_⟩
    have hH_nn : 0 ≤ H := (le_max_left _ _).trans hH
    have hH_gt : -(2 / δ) * Real.log ((ε / 2) / K) < H :=
      lt_of_lt_of_le (by linarith [le_max_right (0 : ℝ) (-(2 / δ) * Real.log ((ε / 2) / K) + 1)]) hH
    rw [hdiff_eq H]
    set ZH := ∫ τ, Real.exp (H * S τ) * B τ ∂μ_out
    have hZH : 0 < ZH := hZH_pos H
    have hExpCont : Continuous (fun τ => Real.exp (H * S τ)) :=
      Real.continuous_exp.comp (continuous_const.mul hS_cont)
    -- Lower bound on `ZH`
    let g_low : (Out → Spin n) → ℝ := V.indicator (fun _ => Real.exp (-H * (δ / 2)) * b₀)
    have hZH_ge : Real.exp (-H * (δ / 2)) * (b₀ * μ_out.real V) ≤ ZH := by
      have hglow_int : Integrable g_low μ_out :=
        (integrable_const _).indicator hV_open.measurableSet
      have hglow_val : ∫ τ, g_low τ ∂μ_out = Real.exp (-H * (δ / 2)) * (b₀ * μ_out.real V) := by
        dsimp [g_low]
        rw [integral_indicator hV_open.measurableSet, setIntegral_const, smul_eq_mul]
        ring
      rw [← hglow_val]
      refine integral_mono hglow_int (continuous_integrable_compact (hExpCont.mul hB_cont)) fun τ => ?_
      by_cases hτ : τ ∈ V
      · simp only [g_low, Set.indicator_of_mem hτ]
        have hbτ : b₀ < B τ := hτ.1.2
        have hSτ : -δ / 2 < S τ := hτ.2
        exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith)) hbτ.le hb₀_pos.le (Real.exp_pos _).le
      · simp only [g_low, Set.indicator_of_notMem hτ]
        exact mul_nonneg (Real.exp_pos _).le (hB_pos τ).le
    -- Pointwise upper bound on `|exp(H * S τ) * C_fn τ|`
    have hpt_ub : ∀ τ,
        |Real.exp (H * S τ) * C_fn τ| ≤
          (ε / 2) * (Real.exp (H * S τ) * B τ) + Real.exp (-H * δ) * M := by
      intro τ
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      by_cases hτU : τ ∈ U
      · have hCτ : |C_fn τ| < η := hτU.1
        have hbτ : b₀ < B τ := hτU.2
        have h1 : Real.exp (H * S τ) * |C_fn τ| ≤ (ε / 2) * (Real.exp (H * S τ) * B τ) := by
          have hCB : |C_fn τ| ≤ (ε / 2) * B τ := by
            calc |C_fn τ| ≤ η := hCτ.le
              _ = (ε / 2) * b₀ := rfl
              _ ≤ (ε / 2) * B τ := mul_le_mul_of_nonneg_left hbτ.le (by linarith)
          calc Real.exp (H * S τ) * |C_fn τ|
              ≤ Real.exp (H * S τ) * ((ε / 2) * B τ) :=
                mul_le_mul_of_nonneg_left hCB (Real.exp_pos _).le
            _ = (ε / 2) * (Real.exp (H * S τ) * B τ) := by ring
        have h2 : 0 ≤ Real.exp (-H * δ) * M := mul_nonneg (Real.exp_pos _).le hM_nn
        linarith
      · have hSτ : S τ ≤ -δ := hS_le_compl τ hτU
        have h1 : Real.exp (H * S τ) * |C_fn τ| ≤ Real.exp (-H * δ) * M :=
          mul_le_mul (Real.exp_le_exp.mpr (by nlinarith)) (hC_bound τ) (abs_nonneg _)
            (Real.exp_pos _).le
        have h2 : 0 ≤ (ε / 2) * (Real.exp (H * S τ) * B τ) :=
          mul_nonneg (by linarith) (mul_nonneg (Real.exp_pos _).le (hB_pos τ).le)
        linarith
    have hint_abs_le :
        |∫ τ, Real.exp (H * S τ) * C_fn τ ∂μ_out| ≤
          (ε / 2) * ZH + Real.exp (-H * δ) * M := by
      have h1 : |∫ τ, Real.exp (H * S τ) * C_fn τ ∂μ_out| ≤
          ∫ τ, |Real.exp (H * S τ) * C_fn τ| ∂μ_out := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun τ => Real.exp (H * S τ) * C_fn τ)
      have h2 : ∫ τ, |Real.exp (H * S τ) * C_fn τ| ∂μ_out ≤
          ∫ τ, ((ε / 2) * (Real.exp (H * S τ) * B τ) + Real.exp (-H * δ) * M) ∂μ_out :=
        integral_mono
          (continuous_integrable_compact ((hExpCont.mul hC_cont).abs))
          ((continuous_integrable_compact (continuous_const.mul (hExpCont.mul hB_cont))).add
            (integrable_const _))
          hpt_ub
      rw [integral_add
          (f := fun τ => (ε / 2) * (Real.exp (H * S τ) * B τ))
          (g := fun _ => Real.exp (-H * δ) * M)
          (continuous_integrable_compact (continuous_const.mul (hExpCont.mul hB_cont)))
          (integrable_const _),
        integral_const_mul, integral_const, probReal_univ, one_smul] at h2
      exact h1.trans h2
    have htail_lt : (Real.exp (-H * δ) * M) / ZH < ε / 2 := by
      have htail_le : (Real.exp (-H * δ) * M) / ZH ≤ K * Real.exp (-H * (δ / 2)) := by
        calc (Real.exp (-H * δ) * M) / ZH
            ≤ (Real.exp (-H * δ) * M) / (Real.exp (-H * (δ / 2)) * (b₀ * μ_out.real V)) :=
              div_le_div_of_nonneg_left (mul_nonneg (Real.exp_pos _).le hM_nn)
                (mul_pos (Real.exp_pos _) hden_pos) hZH_ge
          _ = (M / (b₀ * μ_out.real V)) * (Real.exp (-H * δ) / Real.exp (-H * (δ / 2))) := by
              ring
          _ = (M / (b₀ * μ_out.real V)) * Real.exp (-H * (δ / 2)) := by
              rw [← Real.exp_sub]
              congr 2; ring
          _ ≤ K * Real.exp (-H * (δ / 2)) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
              dsimp [K]
              exact div_le_div_of_nonneg_right (by linarith) hden_pos.le
      have hexp_lt : K * Real.exp (-H * (δ / 2)) < ε / 2 := by
        have hmul : (-(2 / δ) * Real.log ((ε / 2) / K)) * (δ / 2) < H * (δ / 2) :=
          mul_lt_mul_of_pos_right hH_gt (half_pos hδ_pos)
        have hcancel : (-(2 / δ) * Real.log ((ε / 2) / K)) * (δ / 2) =
            -Real.log ((ε / 2) / K) := by
          field_simp [hδ_pos.ne']
        rw [hcancel] at hmul
        have hlog_lt : -H * (δ / 2) < Real.log ((ε / 2) / K) := by linarith
        have hexp1 : Real.exp (-H * (δ / 2)) < (ε / 2) / K := by
          have h := Real.exp_lt_exp.mpr hlog_lt
          rwa [Real.exp_log (div_pos (half_pos hε) hK_pos)] at h
        calc K * Real.exp (-H * (δ / 2))
            < K * ((ε / 2) / K) := mul_lt_mul_of_pos_left hexp1 hK_pos
          _ = ε / 2 := mul_div_cancel₀ _ hK_pos.ne'
      exact htail_le.trans_lt hexp_lt
    calc |∫ τ, Real.exp (H * S τ) * C_fn τ ∂μ_out| / ZH
        ≤ ((ε / 2) * ZH + Real.exp (-H * δ) * M) / ZH :=
          div_le_div_of_nonneg_right hint_abs_le hZH.le
      _ = ε / 2 + (Real.exp (-H * δ) * M) / ZH := by
          rw [add_div, mul_div_cancel_right₀ _ hZH.ne']
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := add_halves ε
  · refine ⟨0, fun H _ => ?_⟩
    have hallU : ∀ τ, τ ∈ U := fun τ => by
      by_contra hnot
      exact hUc ⟨τ, hnot⟩
    rw [hdiff_eq H]
    set ZH := ∫ τ, Real.exp (H * S τ) * B τ ∂μ_out
    have hZH : 0 < ZH := hZH_pos H
    have hExpCont : Continuous (fun τ => Real.exp (H * S τ)) :=
      Real.continuous_exp.comp (continuous_const.mul hS_cont)
    have hint_le : |∫ τ, Real.exp (H * S τ) * C_fn τ ∂μ_out| ≤ (ε / 2) * ZH := by
      have h1 : |∫ τ, Real.exp (H * S τ) * C_fn τ ∂μ_out| ≤
          ∫ τ, |Real.exp (H * S τ) * C_fn τ| ∂μ_out := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun τ => Real.exp (H * S τ) * C_fn τ)
      have h2 : ∫ τ, |Real.exp (H * S τ) * C_fn τ| ∂μ_out ≤
          ∫ τ, (ε / 2) * (Real.exp (H * S τ) * B τ) ∂μ_out := by
        refine integral_mono
          (continuous_integrable_compact ((hExpCont.mul hC_cont).abs))
          (continuous_integrable_compact (continuous_const.mul (hExpCont.mul hB_cont)))
          fun τ => ?_
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have hCτ : |C_fn τ| ≤ (ε / 2) * B τ := by
          calc |C_fn τ| ≤ η := (hallU τ).1.le
            _ = (ε / 2) * b₀ := rfl
            _ ≤ (ε / 2) * B τ := mul_le_mul_of_nonneg_left (hallU τ).2.le (by linarith)
        calc Real.exp (H * S τ) * |C_fn τ|
            ≤ Real.exp (H * S τ) * ((ε / 2) * B τ) :=
              mul_le_mul_of_nonneg_left hCτ (Real.exp_pos _).le
          _ = (ε / 2) * (Real.exp (H * S τ) * B τ) := by ring
      rw [integral_const_mul] at h2
      exact h1.trans h2
    calc |∫ τ, Real.exp (H * S τ) * C_fn τ ∂μ_out| / ZH
        ≤ ((ε / 2) * ZH) / ZH := div_le_div_of_nonneg_right hint_le hZH.le
      _ = ε / 2 := mul_div_cancel_right₀ _ hZH.ne'
      _ < ε := half_lt_self hε

/-- Splitting `refMeasure Λ n` into `(refMeasure D n).prod (Measure.pi fun _ : Out => uniformSpin n)`
for `D ⊆ Λ`, where `Out = {x : ↥Λ // x.1 ∉ D}`. -/
def splitVolumeFun {d n : ℕ} {D Λ : Finset (Site d)} (_hDΛ : D ⊆ Λ)
    (q : (D → Spin n) × ({x : ↥Λ // x.1 ∉ D} → Spin n)) (x : Λ) : Spin n :=
  if hxD : x.1 ∈ D then q.1 ⟨x.1, hxD⟩ else q.2 ⟨x, hxD⟩

lemma continuous_splitVolumeFun {d n : ℕ} {D Λ : Finset (Site d)} (hDΛ : D ⊆ Λ) :
    Continuous (splitVolumeFun (n := n) hDΛ) := by
  refine continuous_pi fun x => ?_
  by_cases hxD : x.1 ∈ D
  · simp only [splitVolumeFun, hxD, ↓reduceDIte]
    exact (continuous_apply (⟨x.1, hxD⟩ : D)).comp continuous_fst
  · simp only [splitVolumeFun, hxD, ↓reduceDIte]
    exact (continuous_apply (⟨x, hxD⟩ : {z : ↥Λ // z.1 ∉ D})).comp continuous_snd

lemma map_splitVolumeFun_eq {d n : ℕ} [NeZero n] {D Λ : Finset (Site d)} (hDΛ : D ⊆ Λ) :
    ((refMeasure D n).prod (Measure.pi (fun _ : {x : ↥Λ // x.1 ∉ D} => uniformSpin n))).map
      (splitVolumeFun hDΛ) = refMeasure Λ n := by
  symm
  unfold refMeasure
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (continuous_splitVolumeFun hDΛ).measurable (MeasurableSet.univ_pi hs)]
  have hpre : splitVolumeFun hDΛ ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun u : D => s ⟨u.1, hDΛ u.2⟩) ×ˢ
        (Set.univ.pi fun y : {x : ↥Λ // x.1 ∉ D} => s y.1) := by
    ext ⟨σ, τ⟩
    simp only [splitVolumeFun, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies,
      Set.mem_prod]
    refine ⟨fun h => ⟨fun u => ?_, fun y => ?_⟩, fun ⟨h1, h2⟩ x => ?_⟩
    · have hu := h ⟨u.1, hDΛ u.2⟩
      simpa [u.2] using hu
    · have hy := h y.1
      simpa [y.2] using hy
    · by_cases hxD : x.1 ∈ D
      · simp only [hxD, ↓reduceDIte]
        have hEq : s ⟨x.1, hDΛ hxD⟩ = s x := congrArg s (Subtype.ext rfl)
        rw [← hEq]
        exact h1 ⟨x.1, hxD⟩
      · simp only [hxD, ↓reduceDIte]
        exact h2 ⟨x, hxD⟩
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun x : Λ => x.1 ∈ D)]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine Finset.prod_bij (fun (u : D) _ => (⟨u.1, hDΛ u.2⟩ : Λ)) ?_ ?_ ?_ ?_
    · intro u _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩
    · intro u₁ _ u₂ _ h
      have hval : u₁.1 = u₂.1 := congrArg (Subtype.val : Λ → Site d) h
      exact Subtype.ext hval
    · intro x hx
      exact ⟨⟨x.1, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩
    · intro _ _; rfl
  · refine Finset.prod_bij (fun (y : {x : ↥Λ // x.1 ∉ D}) _ => y.1) ?_ ?_ ?_ ?_
    · intro y _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩
    · intro y₁ _ y₂ _ h
      exact Subtype.ext h
    · intro x hx
      exact ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl

/-- Pinning field limit on `Λ` around exterior spin `e : Spin n`: as `H → +∞`, tilting
`zeroFieldGibbsInterior β Λ (fun _ => e)` by `H * ∑_{x ∈ Λ \ D} spinDot e (σ x)` converges to
`zeroFieldGibbsKernel β D (fun _ => e)` on any continuous test `Φ : (D → Spin n) → ℝ`. -/
lemma tendsto_pinned_gibbs_to_subdomain {d n : ℕ} [NeZero n] (β : ℝ)
    {D Λ : Finset (Site d)} (hDΛ : D ⊆ Λ) (e : Spin n)
    (Φ : (D → Spin n) → ℝ) (hΦ_cont : Continuous Φ) :
    Tendsto (fun H : ℝ =>
      (∫ σ : Λ → Spin n,
        Real.exp (edgeEnergy β Λ (glue Λ σ (fun _ => e)) +
          H * ∑ x : Λ, (if x.1 ∈ D then 0 else spinDot e (σ x))) *
        Φ (fun x : D => σ ⟨x.1, hDΛ x.2⟩) ∂(refMeasure Λ n)) /
      (∫ σ : Λ → Spin n,
        Real.exp (edgeEnergy β Λ (glue Λ σ (fun _ => e)) +
          H * ∑ x : Λ, (if x.1 ∈ D then 0 else spinDot e (σ x))) ∂(refMeasure Λ n)))
      atTop (𝓝 (∫ ω, Φ (D.restrict ω) ∂zeroFieldGibbsKernel β D (fun _ => e))) := by
  let Out : Type := {x : ↥Λ // x.1 ∉ D}
  let μ_out : Measure (Out → Spin n) := Measure.pi (fun _ : Out => uniformSpin n)
  let ωOf : (Out → Spin n) → Config d n := fun τ z =>
    if hzΛ : z ∈ Λ then (if hzD : z ∈ D then e else τ ⟨⟨z, hzΛ⟩, hzD⟩) else e
  have hωOf_cont : Continuous ωOf := by
    refine continuous_pi fun z => ?_
    by_cases hzΛ : z ∈ Λ
    · by_cases hzD : z ∈ D
      · simp only [ωOf, hzΛ, hzD, ↓reduceDIte]; exact continuous_const
      · simp only [ωOf, hzΛ, hzD, ↓reduceDIte]; exact continuous_apply (⟨⟨z, hzΛ⟩, hzD⟩ : Out)
    · simp only [ωOf, hzΛ, ↓reduceDIte]; exact continuous_const
  let τ₀ : Out → Spin n := fun _ => e
  have hωOf_τ₀ : ωOf τ₀ = (fun _ => e) := by
    funext z; unfold ωOf; split_ifs <;> rfl
  have hglue_split : ∀ (σ : D → Spin n) (τ : Out → Spin n),
      glue Λ (splitVolumeFun hDΛ (σ, τ)) (fun _ => e) = glue D σ (ωOf τ) := by
    intro σ τ; funext z
    by_cases hzD : z ∈ D
    · have hzΛ : z ∈ Λ := hDΛ hzD
      simp [glue, splitVolumeFun, hzΛ, hzD]
    · by_cases hzΛ : z ∈ Λ
      · simp [glue, splitVolumeFun, ωOf, hzΛ, hzD]
      · simp [glue, ωOf, hzΛ, hzD]
  let Eout : (Out → Spin n) → ℝ := fun τ =>
    β * ∑ ed ∈ touchingEdges Λ \ touchingEdges D,
      Sym2.lift ⟨fun x y => spinDot (ωOf τ x) (ωOf τ y), fun _ _ => spinDot_symm _ _⟩ ed
  have hEout_cont : Continuous Eout := by
    refine continuous_const.mul (continuous_finsetSum _ fun ed _ => ?_)
    refine Sym2.ind (fun x y => ?_) ed
    exact continuous_spinDot.comp
      (((continuous_apply x).comp hωOf_cont).prodMk ((continuous_apply y).comp hωOf_cont))
  have henergy_split : ∀ (σ : D → Spin n) (τ : Out → Spin n),
      edgeEnergy β Λ (glue Λ (splitVolumeFun hDΛ (σ, τ)) (fun _ => e)) =
        edgeEnergy β D (glue D σ (ωOf τ)) + Eout τ := by
    intro σ τ
    rw [hglue_split σ τ]
    unfold edgeEnergy Eout
    rw [← mul_add, ← Finset.sum_sdiff (touchingEdges_subset_of_subset hDΛ), add_comm]
    congr 2
    refine Finset.sum_congr rfl fun ed hed => ?_
    refine Sym2.ind (fun x y => ?_) ed hed
    intro hed'
    have hnot := not_mem_of_mem_touchingEdges_sdiff hed'
    have hx : x ∉ D := hnot x (Sym2.mem_mk_left x y)
    have hy : y ∉ D := hnot y (Sym2.mem_mk_right x y)
    simp [glue, hx, hy]
  have hpin_sum : ∀ (σ : D → Spin n) (τ : Out → Spin n),
      (∑ x : Λ, (if x.1 ∈ D then 0 else spinDot e (splitVolumeFun hDΛ (σ, τ) x))) =
        ∑ y : Out, spinDot e (τ y) := by
    intro σ τ
    have hfilt : (∑ x : Λ, (if x.1 ∈ D then 0 else spinDot e (splitVolumeFun hDΛ (σ, τ) x))) =
        ∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∉ D),
          spinDot e (splitVolumeFun hDΛ (σ, τ) x) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hxD : x.1 ∈ D <;> simp [hxD]
    rw [hfilt]
    refine Finset.sum_bij (fun (x : Λ) hx => ⟨x, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x₁ _ x₂ _ h; exact congrArg Subtype.val h
    · intro y _; exact ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, Subtype.ext rfl⟩
    · intro x hx
      have hxnot : x.1 ∉ D := (Finset.mem_filter.mp hx).2
      simp [splitVolumeFun, hxnot]
  let S : (Out → Spin n) → ℝ := fun τ => ∑ y : Out, (spinDot e (τ y) - 1)
  have hS_cont : Continuous S :=
    continuous_finsetSum _ fun y _ =>
      (continuous_spinDot.comp (continuous_const.prodMk (continuous_apply y))).sub continuous_const
  have hS_nonpos : ∀ τ, S τ ≤ 0 := fun τ =>
    Finset.sum_nonpos fun y _ => sub_nonpos.mpr ((le_abs_self _).trans (abs_spinDot_le_one e (τ y)))
  have hS_zero : S τ₀ = 0 := by
    dsimp [S, τ₀]
    refine Finset.sum_eq_zero fun y _ => ?_
    have h1 : spinDot e e = 1 := by
      unfold spinDot
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp e.2, one_pow]
    rw [h1, sub_self]
  have hS_uniq : ∀ τ, S τ = 0 → τ = τ₀ := by
    intro τ h0
    have hall := (Finset.sum_eq_zero_iff_of_nonpos
      (fun y _ => sub_nonpos.mpr ((le_abs_self _).trans (abs_spinDot_le_one e (τ y))))).mp h0
    funext y
    have hy := hall y (Finset.mem_univ y)
    exact spin_eq_of_spinDot_eq_one (sub_eq_zero.mp hy)
  have hjoint_E_cont : Continuous (fun p : (Out → Spin n) × (D → Spin n) =>
      Real.exp (edgeEnergy β D (glue D p.2 (ωOf p.1)))) := by
    refine Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun ed _ => ?_))
    refine Sym2.ind (fun x y => ?_) ed
    have hgx : Continuous (fun p : (Out → Spin n) × (D → Spin n) => glue D p.2 (ωOf p.1) x) := by
      by_cases hxD : x ∈ D
      · simp only [glue, hxD, ↓reduceDIte]; exact (continuous_apply (⟨x, hxD⟩ : D)).comp continuous_snd
      · simp only [glue, hxD, ↓reduceDIte]; exact (continuous_apply x).comp (hωOf_cont.comp continuous_fst)
    have hgy : Continuous (fun p : (Out → Spin n) × (D → Spin n) => glue D p.2 (ωOf p.1) y) := by
      by_cases hyD : y ∈ D
      · simp only [glue, hyD, ↓reduceDIte]; exact (continuous_apply (⟨y, hyD⟩ : D)).comp continuous_snd
      · simp only [glue, hyD, ↓reduceDIte]; exact (continuous_apply y).comp (hωOf_cont.comp continuous_fst)
    exact continuous_spinDot.comp (hgx.prodMk hgy)
  let A : (Out → Spin n) → ℝ := fun τ =>
    Real.exp (Eout τ) *
      ∫ σ : D → Spin n, Real.exp (edgeEnergy β D (glue D σ (ωOf τ))) * Φ σ ∂(refMeasure D n)
  let B : (Out → Spin n) → ℝ := fun τ =>
    Real.exp (Eout τ) *
      ∫ σ : D → Spin n, Real.exp (edgeEnergy β D (glue D σ (ωOf τ))) ∂(refMeasure D n)
  have hA_cont : Continuous A :=
    (Real.continuous_exp.comp hEout_cont).mul
      (continuous_parametric_integral_compact (refMeasure D n)
        (hjoint_E_cont.mul (hΦ_cont.comp continuous_snd)))
  have hB_cont : Continuous B :=
    (Real.continuous_exp.comp hEout_cont).mul
      (continuous_parametric_integral_compact (refMeasure D n) hjoint_E_cont)
  have : Nonempty (D → Spin n) := ⟨fun _ => e⟩
  have hB_pos : ∀ τ, 0 < B τ := fun τ =>
    mul_pos (Real.exp_pos _)
      (integral_pos_of_continuous_pos (refMeasure D n)
        (Real.continuous_exp.comp (continuous_edgeEnergy_glue β D (ωOf τ)))
        (fun _ => Real.exp_pos _))
  have hrew_int : ∀ (H : ℝ) (Ψ : (D → Spin n) → ℝ), Continuous Ψ →
      ∫ σ : Λ → Spin n,
        Real.exp (edgeEnergy β Λ (glue Λ σ (fun _ => e)) +
          H * ∑ x : Λ, (if x.1 ∈ D then 0 else spinDot e (σ x))) *
        Ψ (fun x : D => σ ⟨x.1, hDΛ x.2⟩) ∂(refMeasure Λ n) =
      Real.exp (H * (Fintype.card Out : ℝ)) *
        ∫ τ : Out → Spin n, Real.exp (H * S τ) *
          (Real.exp (Eout τ) *
            ∫ σ : D → Spin n, Real.exp (edgeEnergy β D (glue D σ (ωOf τ))) * Ψ σ
              ∂(refMeasure D n)) ∂μ_out := by
    intro H Ψ hΨ
    have hcont_big : Continuous (fun σ : Λ → Spin n =>
        Real.exp (edgeEnergy β Λ (glue Λ σ (fun _ => e)) +
          H * ∑ x : Λ, (if x.1 ∈ D then 0 else spinDot e (σ x))) *
        Ψ (fun x : D => σ ⟨x.1, hDΛ x.2⟩)) := by
      refine (Real.continuous_exp.comp ((continuous_edgeEnergy_glue β Λ (fun _ => e)).add
        (continuous_const.mul (continuous_finsetSum _ fun x _ => ?_)))).mul
        (hΨ.comp (continuous_pi fun x => continuous_apply (⟨x.1, hDΛ x.2⟩ : Λ)))
      by_cases hxD : x.1 ∈ D
      · simp only [hxD, ↓reduceIte]; exact continuous_const
      · simp only [hxD, ↓reduceIte]
        exact continuous_spinDot.comp (continuous_const.prodMk (continuous_apply x))
    rw [← map_splitVolumeFun_eq hDΛ,
      integral_map (continuous_splitVolumeFun hDΛ).measurable.aemeasurable
        (by rw [map_splitVolumeFun_eq hDΛ]; exact hcont_big.aestronglyMeasurable)]
    have hint_prod : Integrable (fun q : (D → Spin n) × (Out → Spin n) =>
        Real.exp (edgeEnergy β Λ (glue Λ (splitVolumeFun hDΛ q) (fun _ => e)) +
          H * ∑ x : Λ, (if x.1 ∈ D then 0 else spinDot e (splitVolumeFun hDΛ q x))) *
        Ψ (fun x : D => splitVolumeFun hDΛ q ⟨x.1, hDΛ x.2⟩))
        ((refMeasure D n).prod μ_out) :=
      continuous_integrable_compact (hcont_big.comp (continuous_splitVolumeFun hDΛ))
    rw [integral_prod_symm _ hint_prod]
    have hS_decomp : ∀ τ : Out → Spin n,
        H * ∑ y : Out, spinDot e (τ y) = H * (Fintype.card Out : ℝ) + H * S τ := by
      intro τ
      dsimp [S]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      ring
    have hrest_split : ∀ (σ : D → Spin n) (τ : Out → Spin n),
        (fun x : D => splitVolumeFun hDΛ (σ, τ) ⟨x.1, hDΛ x.2⟩) = σ := by
      intro σ τ; ext x; simp [splitVolumeFun, x.2]
    have hpt_eq : ∀ τ : Out → Spin n,
        (∫ σ : D → Spin n,
          Real.exp (edgeEnergy β Λ (glue Λ (splitVolumeFun hDΛ (σ, τ)) (fun _ => e)) +
            H * ∑ x : Λ, (if x.1 ∈ D then 0 else spinDot e (splitVolumeFun hDΛ (σ, τ) x))) *
          Ψ (fun x : D => splitVolumeFun hDΛ (σ, τ) ⟨x.1, hDΛ x.2⟩) ∂(refMeasure D n)) =
        Real.exp (H * (Fintype.card Out : ℝ)) *
          (Real.exp (H * S τ) *
            (Real.exp (Eout τ) *
              ∫ σ : D → Spin n, Real.exp (edgeEnergy β D (glue D σ (ωOf τ))) * Ψ σ
                ∂(refMeasure D n))) := by
      intro τ
      have hσ : ∀ σ : D → Spin n,
          Real.exp (edgeEnergy β Λ (glue Λ (splitVolumeFun hDΛ (σ, τ)) (fun _ => e)) +
            H * ∑ x : Λ, (if x.1 ∈ D then 0 else spinDot e (splitVolumeFun hDΛ (σ, τ) x))) *
          Ψ (fun x : D => splitVolumeFun hDΛ (σ, τ) ⟨x.1, hDΛ x.2⟩) =
          (Real.exp (H * (Fintype.card Out : ℝ)) * Real.exp (H * S τ) * Real.exp (Eout τ)) *
            (Real.exp (edgeEnergy β D (glue D σ (ωOf τ))) * Ψ σ) := by
        intro σ
        rw [henergy_split σ τ, hpin_sum σ τ, hS_decomp τ, hrest_split σ τ,
          Real.exp_add, Real.exp_add, Real.exp_add]
        ring
      simp_rw [hσ, integral_const_mul]
      ring
    simp_rw [hpt_eq]
    exact integral_const_mul _ _
  have hratio_H : ∀ H : ℝ,
      (∫ σ : Λ → Spin n,
        Real.exp (edgeEnergy β Λ (glue Λ σ (fun _ => e)) +
          H * ∑ x : Λ, (if x.1 ∈ D then 0 else spinDot e (σ x))) *
        Φ (fun x : D => σ ⟨x.1, hDΛ x.2⟩) ∂(refMeasure Λ n)) /
      (∫ σ : Λ → Spin n,
        Real.exp (edgeEnergy β Λ (glue Λ σ (fun _ => e)) +
          H * ∑ x : Λ, (if x.1 ∈ D then 0 else spinDot e (σ x))) ∂(refMeasure Λ n)) =
      (∫ τ, Real.exp (H * S τ) * A τ ∂μ_out) /
        (∫ τ, Real.exp (H * S τ) * B τ ∂μ_out) := by
    intro H
    have hN := hrew_int H Φ hΦ_cont
    have hD := hrew_int H (fun _ => 1) continuous_const
    simp only [mul_one] at hD
    rw [hN, hD, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  have htarget_eq : A τ₀ / B τ₀ =
      ∫ ω, Φ (D.restrict ω) ∂zeroFieldGibbsKernel β D (fun _ => e) := by
    dsimp [A, B]
    rw [hωOf_τ₀, mul_div_mul_left _ _ (Real.exp_pos _).ne']
    have hkr := zeroFieldGibbsKernel_restrict_integral_eq β (Subset.rfl : D ⊆ D) (fun _ => e)
      Φ hΦ_cont
    simp_rw [← edgeEnergy_glue_split] at hkr
    exact hkr.symm
  simp_rw [hratio_H, ← htarget_eq]
  exact laplace_ratio_tendsto A B S hA_cont hB_cont hS_cont hB_pos τ₀ hS_nonpos hS_zero hS_uniq

/-! ### Combining Step A + Step B into `finite_hemisphere_transverse_bound` -/

lemma pinEnergy_eq_interiorEnergyVec {d n : ℕ} (β H : ℝ)
    {D Λ : Finset (Site d)} (_hDΛ : D ⊆ Λ) (a₁ : Fin n) (σ : Λ → Spin n) :
    edgeEnergy β Λ (glue Λ σ (fun _ => stdSpin a₁)) +
      H * ∑ x : Λ, (if x.1 ∈ D then 0 else spinDot (stdSpin a₁) (σ x)) =
    interiorEnergyVec β Λ
      (fun x => bdryFieldVec β Λ (fun _ => stdSpin a₁) x +
        (if x.1 ∈ D then (0 : ℝ) else H) • ((stdSpin a₁ : Spin n) : Vec n)) σ := by
  rw [edgeEnergy_glue_split]
  unfold interiorEnergyVec
  rw [add_assoc]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [inner_add_right, inner_smul_right,
    real_inner_comm ((stdSpin a₁ : Spin n) : Vec n) (σ x : Vec n)]
  change inner ℝ (σ x : Vec n) (bdryFieldVec β Λ (fun _ => stdSpin a₁) x) +
      H * (if x.1 ∈ D then 0 else spinDot (stdSpin a₁) (σ x)) =
    inner ℝ (σ x : Vec n) (bdryFieldVec β Λ (fun _ => stdSpin a₁) x) +
      (if x.1 ∈ D then (0 : ℝ) else H) * spinDot (stdSpin a₁) (σ x)
  by_cases hxD : x.1 ∈ D <;> simp [hxD]

lemma finite_hemisphere_transverse_bound_two {d : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {D Λ : Finset (Site d)} (hDΛ : D ⊆ Λ)
    (b : Config d 2) (hb : ∀ j ∈ exteriorSites Λ, 0 ≤ (b j : Vec 2) 0)
    (f : (D → ℝ) → ℝ) (hf_cont : Continuous f) (hf_mono : Monotone f) :
    let e0 : Spin 2 := stdSpin 0
    let e1 : Spin 2 := stdSpin 1
    let q0 := fun ω : Config d 2 => fun x : D => Real.sqrt (1 - (spinDot e0 (ω x)) ^ 2)
    (∫ ω, f (q0 ω) ∂zeroFieldGibbsKernel β Λ b) ≤
      (∫ ω, f (q0 ω) ∂zeroFieldGibbsKernel β D (fun _ => e1)) := by
  intro e0 e1 q0
  let G : (Λ → ℝ) → ℝ := fun qv => f (fun x : D => qv ⟨x.1, hDΛ x.2⟩)
  have hG_cont : Continuous G :=
    hf_cont.comp (continuous_pi fun x => continuous_apply (⟨x.1, hDΛ x.2⟩ : Λ))
  let F : (Λ → I01) → ℝ := fun r => G (fun x : Λ => qFun (coePi r x))
  have hF_cont : Continuous F :=
    hG_cont.comp (continuous_pi fun x =>
      Real.continuous_sqrt.comp (continuous_const.sub
        (((continuous_apply x).comp continuous_coePi).pow 2)))
  have hF_anti : Antitone F := by
    intro r₁ r₂ hr
    refine hf_mono fun x => ?_
    change Real.sqrt (1 - (r₂ ⟨x.1, hDΛ x.2⟩ : ℝ) ^ 2) ≤
      Real.sqrt (1 - (r₁ ⟨x.1, hDΛ x.2⟩ : ℝ) ^ 2)
    have hle : (r₁ ⟨x.1, hDΛ x.2⟩ : ℝ) ≤ (r₂ ⟨x.1, hDΛ x.2⟩ : ℝ) := hr _
    have hr1_nn : 0 ≤ (r₁ ⟨x.1, hDΛ x.2⟩ : ℝ) := (r₁ _).2.1
    exact Real.sqrt_le_sqrt (by nlinarith)
  let Φ : (D → Spin 2) → ℝ := fun σ => f (fun x : D => qFun ((σ x : Vec 2) 0))
  have hΦ_cont : Continuous Φ := by
    refine hf_cont.comp (continuous_pi fun x => Real.continuous_sqrt.comp (continuous_const.sub ?_))
    simp_rw [← spinDot_stdSpin 0]
    exact (continuous_spinDot.comp (continuous_const.prodMk (continuous_apply x))).pow 2
  have hq0_eq : ∀ ω : Config d 2, f (q0 ω) = Φ (D.restrict ω) := fun ω => by
    dsimp [q0, Φ, qFun]; congr 1; ext x; rw [spinDot_stdSpin]
  simp_rw [hq0_eq]
  let B_b := bdryFieldVec β Λ b
  let c_ref : Λ → ℝ := fun x => β * extDeg Λ x
  have hc_ref_nn : ∀ x : Λ, 0 ≤ c_ref x := fun x => mul_nonneg hβ (extDeg_nonneg Λ x)
  -- Express LHS in amplitude space
  have hLHS : ∫ ω, Φ (D.restrict ω) ∂zeroFieldGibbsKernel β Λ b =
      (∫ r : Λ → I01, ampWeight2 Λ β (fun x => B_b x 0) (fun x => B_b x 1) r * F r
        ∂(ampPriorPi Λ 2)) /
      (∫ r : Λ → I01, ampWeight2 Λ β (fun x => B_b x 0) (fun x => B_b x 1) r
        ∂(ampPriorPi Λ 2)) := by
    rw [zeroFieldGibbsKernel_restrict_integral_eq β hDΛ b Φ hΦ_cont]
    exact interior_ratio_two_eq β Λ B_b G hG_cont
  -- Step A: compare `b` to aligned `e1` on `Λ`
  have hb0_nn : ∀ x : Λ, 0 ≤ B_b x 0 := bdryFieldVec_zero_nonneg hβ Λ 0 b hb
  have hb1_le : ∀ x : Λ, |B_b x 1| ≤ c_ref x := fun x => by
    calc |B_b x 1| = ‖B_b x 1‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖B_b x‖ := PiLp.norm_apply_le (B_b x) 1
      _ ≤ c_ref x := norm_bdryFieldVec_le hβ Λ b x
  have hWP_super : ∀ x y : Λ → I01,
      ampWeight2 Λ β 0 c_ref x * ampWeight2 Λ β 0 c_ref y ≤
        ampWeight2 Λ β 0 c_ref (x ⊔ y) * ampWeight2 Λ β 0 c_ref (x ⊓ y) := by
    intro x y
    simp only [ampWeight2_aligned_eq]
    exact alignedRefWeight2_supermodular (internalEdgesSub Λ) hβ c_ref hc_ref_nn x y
  have hStepA :
      (∫ r : Λ → I01, ampWeight2 Λ β (fun x => B_b x 0) (fun x => B_b x 1) r * F r
        ∂(ampPriorPi Λ 2)) /
      (∫ r : Λ → I01, ampWeight2 Λ β (fun x => B_b x 0) (fun x => B_b x 1) r
        ∂(ampPriorPi Λ 2)) ≤
      (∫ r : Λ → I01, ampWeight2 Λ β 0 c_ref r * F r ∂(ampPriorPi Λ 2)) /
      (∫ r : Λ → I01, ampWeight2 Λ β 0 c_ref r ∂(ampPriorPi Λ 2)) :=
    fkg_ratio_antitone_monotone (fun _ => ampPrior 2)
      (ampWeight2 Λ β 0 c_ref) (ampWeight2 Λ β (fun x => B_b x 0) (fun x => B_b x 1))
      (continuous_ampWeight2 Λ β 0 c_ref) (ampWeight2_pos Λ β 0 c_ref) hWP_super
      (continuous_ampWeight2 Λ β _ _) (ampWeight2_pos Λ β _ _)
      (ampWeight2_hemisphere_ratio_mono Λ hβ _ _ c_ref hb0_nn hb1_le)
      F hF_cont hF_anti
  -- Step B: for all `H ≥ 0`, aligned `e1` on `Λ` is `≤` `H`-pinned `e1` on `Λ`, which tends to `D`
  let E_pin (H : ℝ) : ℝ :=
    (∫ σ : Λ → Spin 2,
      Real.exp (edgeEnergy β Λ (glue Λ σ (fun _ => e1)) +
        H * ∑ x : Λ, (if x.1 ∈ D then 0 else spinDot e1 (σ x))) *
      Φ (fun x : D => σ ⟨x.1, hDΛ x.2⟩) ∂(refMeasure Λ 2)) /
    (∫ σ : Λ → Spin 2,
      Real.exp (edgeEnergy β Λ (glue Λ σ (fun _ => e1)) +
        H * ∑ x : Λ, (if x.1 ∈ D then 0 else spinDot e1 (σ x))) ∂(refMeasure Λ 2))
  have hStepB1 : ∀ H : ℝ, 0 ≤ H →
      (∫ r : Λ → I01, ampWeight2 Λ β 0 c_ref r * F r ∂(ampPriorPi Λ 2)) /
      (∫ r : Λ → I01, ampWeight2 Λ β 0 c_ref r ∂(ampPriorPi Λ 2)) ≤ E_pin H := by
    intro H hH
    let c_H : Λ → ℝ := fun x => c_ref x + if x.1 ∈ D then 0 else H
    have hc_le : ∀ x : Λ, c_ref x ≤ c_H x := fun x => by
      dsimp [c_H]; split_ifs <;> linarith
    let B_H : Λ → Vec 2 := fun x =>
      bdryFieldVec β Λ (fun _ => e1) x + (if x.1 ∈ D then (0 : ℝ) else H) • (e1 : Vec 2)
    have hBH_0 : (fun x : Λ => B_H x 0) = 0 := by
      ext x
      rw [← inner_stdSpin 0]
      dsimp [B_H, e1]
      rw [inner_add_right, inner_smul_right, inner_stdSpin 0,
        bdryFieldVec_const_stdSpin β Λ 1 0 x, inner_stdSpin 0]
      simp [stdSpin]
    have hBH_1 : (fun x : Λ => B_H x 1) = c_H := by
      ext x
      rw [← inner_stdSpin 1]
      dsimp [B_H, e1, c_H, c_ref]
      rw [inner_add_right, inner_smul_right, inner_stdSpin 1,
        bdryFieldVec_const_stdSpin β Λ 1 1 x, inner_stdSpin 1]
      simp [stdSpin]
    have hEpin_eq : E_pin H =
        (∫ r : Λ → I01, ampWeight2 Λ β 0 c_H r * F r ∂(ampPriorPi Λ 2)) /
        (∫ r : Λ → I01, ampWeight2 Λ β 0 c_H r ∂(ampPriorPi Λ 2)) := by
      dsimp only [E_pin, e1]
      simp_rw [pinEnergy_eq_interiorEnergyVec β H hDΛ 1]
      change (∫ σ : Λ → Spin 2, Real.exp (interiorEnergyVec β Λ B_H σ) *
          G (fun x : Λ => qFun ((σ x : Vec 2) 0)) ∂(refMeasure Λ 2)) /
        (∫ σ : Λ → Spin 2, Real.exp (interiorEnergyVec β Λ B_H σ) ∂(refMeasure Λ 2)) = _
      rw [interior_ratio_two_eq β Λ B_H G hG_cont, hBH_0, hBH_1]
    rw [hEpin_eq]
    exact fkg_ratio_antitone_antitone (fun _ => ampPrior 2)
      (ampWeight2 Λ β 0 c_ref) (ampWeight2 Λ β 0 c_H)
      (continuous_ampWeight2 Λ β 0 c_ref) (ampWeight2_pos Λ β 0 c_ref) hWP_super
      (continuous_ampWeight2 Λ β 0 c_H) (ampWeight2_pos Λ β 0 c_H)
      (ampWeight2_pin_ratio_anti Λ hβ c_ref c_H hc_ref_nn hc_le)
      F hF_cont hF_anti
  have hStepB2 : Tendsto E_pin atTop
      (𝓝 (∫ ω, Φ (D.restrict ω) ∂zeroFieldGibbsKernel β D (fun _ => e1))) :=
    tendsto_pinned_gibbs_to_subdomain β hDΛ e1 Φ hΦ_cont
  have hStepB :
      (∫ r : Λ → I01, ampWeight2 Λ β 0 c_ref r * F r ∂(ampPriorPi Λ 2)) /
      (∫ r : Λ → I01, ampWeight2 Λ β 0 c_ref r ∂(ampPriorPi Λ 2)) ≤
      ∫ ω, Φ (D.restrict ω) ∂zeroFieldGibbsKernel β D (fun _ => e1) :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hStepB2
      ((Filter.eventually_ge_atTop (0 : ℝ)).mono hStepB1)
  rw [hLHS]
  exact hStepA.trans hStepB

lemma finite_hemisphere_transverse_bound_three {d : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {D Λ : Finset (Site d)} (hDΛ : D ⊆ Λ)
    (b : Config d 3) (hb : ∀ j ∈ exteriorSites Λ, 0 ≤ (b j : Vec 3) 0)
    (f : (D → ℝ) → ℝ) (hf_cont : Continuous f) (hf_mono : Monotone f) :
    let e0 : Spin 3 := stdSpin 0
    let e1 : Spin 3 := stdSpin 1
    let q0 := fun ω : Config d 3 => fun x : D => Real.sqrt (1 - (spinDot e0 (ω x)) ^ 2)
    (∫ ω, f (q0 ω) ∂zeroFieldGibbsKernel β Λ b) ≤
      (∫ ω, f (q0 ω) ∂zeroFieldGibbsKernel β D (fun _ => e1)) := by
  intro e0 e1 q0
  let G : (Λ → ℝ) → ℝ := fun qv => f (fun x : D => qv ⟨x.1, hDΛ x.2⟩)
  have hG_cont : Continuous G :=
    hf_cont.comp (continuous_pi fun x => continuous_apply (⟨x.1, hDΛ x.2⟩ : Λ))
  let F : (Λ → I01) → ℝ := fun r => G (fun x : Λ => qFun (coePi r x))
  have hF_cont : Continuous F :=
    hG_cont.comp (continuous_pi fun x =>
      Real.continuous_sqrt.comp (continuous_const.sub
        (((continuous_apply x).comp continuous_coePi).pow 2)))
  have hF_anti : Antitone F := by
    intro r₁ r₂ hr
    refine hf_mono fun x => ?_
    change Real.sqrt (1 - (r₂ ⟨x.1, hDΛ x.2⟩ : ℝ) ^ 2) ≤
      Real.sqrt (1 - (r₁ ⟨x.1, hDΛ x.2⟩ : ℝ) ^ 2)
    have hle : (r₁ ⟨x.1, hDΛ x.2⟩ : ℝ) ≤ (r₂ ⟨x.1, hDΛ x.2⟩ : ℝ) := hr _
    have hr1_nn : 0 ≤ (r₁ ⟨x.1, hDΛ x.2⟩ : ℝ) := (r₁ _).2.1
    exact Real.sqrt_le_sqrt (by nlinarith)
  let Φ : (D → Spin 3) → ℝ := fun σ => f (fun x : D => qFun ((σ x : Vec 3) 0))
  have hΦ_cont : Continuous Φ := by
    refine hf_cont.comp (continuous_pi fun x => Real.continuous_sqrt.comp (continuous_const.sub ?_))
    simp_rw [← spinDot_stdSpin 0]
    exact (continuous_spinDot.comp (continuous_const.prodMk (continuous_apply x))).pow 2
  have hq0_eq : ∀ ω : Config d 3, f (q0 ω) = Φ (D.restrict ω) := fun ω => by
    dsimp [q0, Φ, qFun]; congr 1; ext x; rw [spinDot_stdSpin]
  simp_rw [hq0_eq]
  let B_b := bdryFieldVec β Λ b
  let b₀ : Λ → ℝ := fun x => B_b x 0
  let b_perp : Λ → ℝ := fun x => Real.sqrt ((B_b x 1) ^ 2 + (B_b x 2) ^ 2)
  choose α hα1 hα2 using fun x : Λ => exists_polar_two (B_b x 1) (B_b x 2)
  let c_ref : Λ → ℝ := fun x => β * extDeg Λ x
  have hc_ref_nn : ∀ x : Λ, 0 ≤ c_ref x := fun x => mul_nonneg hβ (extDeg_nonneg Λ x)
  have hLHS : ∫ ω, Φ (D.restrict ω) ∂zeroFieldGibbsKernel β Λ b =
      (∫ r : Λ → I01, ampWeight3 Λ β b₀ b_perp α r * F r ∂(ampPriorPi Λ 3)) /
      (∫ r : Λ → I01, ampWeight3 Λ β b₀ b_perp α r ∂(ampPriorPi Λ 3)) := by
    rw [zeroFieldGibbsKernel_restrict_integral_eq β hDΛ b Φ hΦ_cont]
    exact interior_ratio_three_eq β Λ B_b b₀ b_perp α (fun _ => rfl) hα1 hα2 G hG_cont
  have hb0_nn : ∀ x : Λ, 0 ≤ b₀ x := bdryFieldVec_zero_nonneg hβ Λ 0 b hb
  have hb_perp_nn : ∀ x : Λ, 0 ≤ b_perp x := fun _ => Real.sqrt_nonneg _
  have hb_perp_le : ∀ x : Λ, b_perp x ≤ c_ref x := fun x => by
    have hnorm_sq : (B_b x 0) ^ 2 + (B_b x 1) ^ 2 + (B_b x 2) ^ 2 = ‖B_b x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
    calc b_perp x = Real.sqrt ((B_b x 1) ^ 2 + (B_b x 2) ^ 2) := rfl
      _ ≤ Real.sqrt (‖B_b x‖ ^ 2) :=
          Real.sqrt_le_sqrt (by linarith [sq_nonneg (B_b x 0), hnorm_sq])
      _ = ‖B_b x‖ := Real.sqrt_sq (norm_nonneg _)
      _ ≤ c_ref x := norm_bdryFieldVec_le hβ Λ b x
  have hWP_super : ∀ x y : Λ → I01,
      ampWeight3 Λ β 0 c_ref 0 x * ampWeight3 Λ β 0 c_ref 0 y ≤
        ampWeight3 Λ β 0 c_ref 0 (x ⊔ y) * ampWeight3 Λ β 0 c_ref 0 (x ⊓ y) := by
    intro x y
    simp only [ampWeight3_aligned_eq]
    exact alignedRefWeight3_supermodular (internalEdgesSub Λ) hβ c_ref hc_ref_nn x y
  have hStepA :
      (∫ r : Λ → I01, ampWeight3 Λ β b₀ b_perp α r * F r ∂(ampPriorPi Λ 3)) /
      (∫ r : Λ → I01, ampWeight3 Λ β b₀ b_perp α r ∂(ampPriorPi Λ 3)) ≤
      (∫ r : Λ → I01, ampWeight3 Λ β 0 c_ref 0 r * F r ∂(ampPriorPi Λ 3)) /
      (∫ r : Λ → I01, ampWeight3 Λ β 0 c_ref 0 r ∂(ampPriorPi Λ 3)) :=
    fkg_ratio_antitone_monotone (fun _ => ampPrior 3)
      (ampWeight3 Λ β 0 c_ref 0) (ampWeight3 Λ β b₀ b_perp α)
      (continuous_ampWeight3 Λ β 0 c_ref 0) (ampWeight3_pos Λ β 0 c_ref 0) hWP_super
      (continuous_ampWeight3 Λ β b₀ b_perp α) (ampWeight3_pos Λ β b₀ b_perp α)
      (ampWeight3_hemisphere_ratio_mono Λ hβ b₀ b_perp c_ref α hb0_nn hb_perp_nn hb_perp_le)
      F hF_cont hF_anti
  let E_pin (H : ℝ) : ℝ :=
    (∫ σ : Λ → Spin 3,
      Real.exp (edgeEnergy β Λ (glue Λ σ (fun _ => e1)) +
        H * ∑ x : Λ, (if x.1 ∈ D then 0 else spinDot e1 (σ x))) *
      Φ (fun x : D => σ ⟨x.1, hDΛ x.2⟩) ∂(refMeasure Λ 3)) /
    (∫ σ : Λ → Spin 3,
      Real.exp (edgeEnergy β Λ (glue Λ σ (fun _ => e1)) +
        H * ∑ x : Λ, (if x.1 ∈ D then 0 else spinDot e1 (σ x))) ∂(refMeasure Λ 3))
  have hStepB1 : ∀ H : ℝ, 0 ≤ H →
      (∫ r : Λ → I01, ampWeight3 Λ β 0 c_ref 0 r * F r ∂(ampPriorPi Λ 3)) /
      (∫ r : Λ → I01, ampWeight3 Λ β 0 c_ref 0 r ∂(ampPriorPi Λ 3)) ≤ E_pin H := by
    intro H hH
    let c_H : Λ → ℝ := fun x => c_ref x + if x.1 ∈ D then 0 else H
    have hc_le : ∀ x : Λ, c_ref x ≤ c_H x := fun x => by
      dsimp [c_H]; split_ifs <;> linarith
    let B_H : Λ → Vec 3 := fun x =>
      bdryFieldVec β Λ (fun _ => e1) x + (if x.1 ∈ D then (0 : ℝ) else H) • (e1 : Vec 3)
    have hBH_0 : ∀ x : Λ, B_H x 0 = (0 : Λ → ℝ) x := fun x => by
      rw [← inner_stdSpin 0]
      dsimp [B_H, e1]
      rw [inner_add_right, inner_smul_right, inner_stdSpin 0,
        bdryFieldVec_const_stdSpin β Λ 1 0 x, inner_stdSpin 0]
      simp [stdSpin]
    have hBH_1 : ∀ x : Λ, B_H x 1 = c_H x * Real.cos ((0 : Λ → ℝ) x) := fun x => by
      rw [← inner_stdSpin 1]
      dsimp [B_H, e1, c_H, c_ref]
      rw [inner_add_right, inner_smul_right, inner_stdSpin 1,
        bdryFieldVec_const_stdSpin β Λ 1 1 x, inner_stdSpin 1]
      simp [stdSpin]
    have hBH_2 : ∀ x : Λ, B_H x 2 = c_H x * Real.sin ((0 : Λ → ℝ) x) := fun x => by
      rw [← inner_stdSpin 2]
      dsimp [B_H, e1]
      rw [inner_add_right, inner_smul_right, inner_stdSpin 2,
        bdryFieldVec_const_stdSpin β Λ 1 2 x, inner_stdSpin 2]
      simp [stdSpin]
    have hEpin_eq : E_pin H =
        (∫ r : Λ → I01, ampWeight3 Λ β 0 c_H 0 r * F r ∂(ampPriorPi Λ 3)) /
        (∫ r : Λ → I01, ampWeight3 Λ β 0 c_H 0 r ∂(ampPriorPi Λ 3)) := by
      dsimp only [E_pin, e1]
      simp_rw [pinEnergy_eq_interiorEnergyVec β H hDΛ 1]
      change (∫ σ : Λ → Spin 3, Real.exp (interiorEnergyVec β Λ B_H σ) *
          G (fun x : Λ => qFun ((σ x : Vec 3) 0)) ∂(refMeasure Λ 3)) /
        (∫ σ : Λ → Spin 3, Real.exp (interiorEnergyVec β Λ B_H σ) ∂(refMeasure Λ 3)) = _
      exact interior_ratio_three_eq β Λ B_H 0 c_H 0 hBH_0 hBH_1 hBH_2 G hG_cont
    rw [hEpin_eq]
    exact fkg_ratio_antitone_antitone (fun _ => ampPrior 3)
      (ampWeight3 Λ β 0 c_ref 0) (ampWeight3 Λ β 0 c_H 0)
      (continuous_ampWeight3 Λ β 0 c_ref 0) (ampWeight3_pos Λ β 0 c_ref 0) hWP_super
      (continuous_ampWeight3 Λ β 0 c_H 0) (ampWeight3_pos Λ β 0 c_H 0)
      (ampWeight3_pin_ratio_anti Λ hβ c_ref c_H hc_ref_nn hc_le)
      F hF_cont hF_anti
  have hStepB2 : Tendsto E_pin atTop
      (𝓝 (∫ ω, Φ (D.restrict ω) ∂zeroFieldGibbsKernel β D (fun _ => e1))) :=
    tendsto_pinned_gibbs_to_subdomain β hDΛ e1 Φ hΦ_cont
  have hStepB :
      (∫ r : Λ → I01, ampWeight3 Λ β 0 c_ref 0 r * F r ∂(ampPriorPi Λ 3)) /
      (∫ r : Λ → I01, ampWeight3 Λ β 0 c_ref 0 r ∂(ampPriorPi Λ 3)) ≤
      ∫ ω, Φ (D.restrict ω) ∂zeroFieldGibbsKernel β D (fun _ => e1) :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hStepB2
      ((Filter.eventually_ge_atTop (0 : ℝ)).mono hStepB1)
  rw [hLHS]
  exact hStepA.trans hStepB

lemma measurable_rotateConfig {d n : ℕ} (R : Vec n ≃ₗᵢ[ℝ] Vec n) :
    Measurable (rotateConfig (d := d) R) :=
  measurable_pi_iff.mpr fun x => (measurable_rotateSpin R).comp (measurable_pi_apply x)

lemma measurable_restrict_finset {d n : ℕ} (D : Finset (Site d)) :
    Measurable (D.restrict : Config d n → (D → Spin n)) :=
  measurable_pi_iff.mpr fun x => measurable_pi_apply x.1

lemma aestronglyMeasurable_cylinder {d n : ℕ} (D : Finset (Site d))
    {g : (D → Spin n) → ℝ} (hg : Continuous g) {μ : Measure (Config d n)} :
    AEStronglyMeasurable (fun ω : Config d n => g (D.restrict ω)) μ :=
  (hg.measurable.comp (measurable_restrict_finset D)).aestronglyMeasurable

lemma integrable_cylinder {d n : ℕ} (D : Finset (Site d))
    {g : (D → Spin n) → ℝ} (hg : Continuous g)
    (μ : Measure (Config d n)) [IsFiniteMeasure μ] :
    Integrable (fun ω : Config d n => g (D.restrict ω)) μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact Integrable.of_bound (aestronglyMeasurable_cylinder D hg) C
    (Eventually.of_forall fun ω => hC (D.restrict ω) (Set.mem_univ _))

lemma continuous_qSpinTest {d n : ℕ} (D : Finset (Site d)) (u : Spin n)
    {f : (D → ℝ) → ℝ} (hf : Continuous f) :
    Continuous (fun σ : D → Spin n =>
      f (fun x : D => Real.sqrt (1 - (spinDot u (σ x)) ^ 2))) :=
  hf.comp (continuous_pi fun x : D => Real.continuous_sqrt.comp (continuous_const.sub
    ((continuous_spinDot.comp (continuous_const.prodMk (continuous_apply x))).pow 2)))

/-- **Finite-Volume Hemisphere Transverse Bound** (Section 7, Proposition `prop:one-hemisphere` +
Lemma `lem:domain-mono`): for `n ∈ {2, 3}`, `β ≥ 0`, `D ⊆ Λ`, orthogonal unit vectors `u ⊥ v`,
and any boundary configuration `b` lying in the `u`-hemisphere (`∀ j ∈ exteriorSites Λ, 0 ≤ u · b_j`),
every continuous increasing test `f` of the transverse amplitude `q_u|_D` satisfies
`E_{Λ, b}[f(q_u|_D)] ≤ E_{D, v}[f(q_u|_D)]`. -/
theorem finite_hemisphere_transverse_bound
    {d n : ℕ} (hn : n = 2 ∨ n = 3)
    {β : ℝ} (hβ : 0 ≤ β)
    {D Λ : Finset (Site d)} (hDΛ : D ⊆ Λ)
    (u v : Spin n) (huv : spinDot u v = 0)
    (b : Config d n) (hb : ∀ j ∈ exteriorSites Λ, 0 ≤ spinDot u (b j))
    (f : (D → ℝ) → ℝ) (hf_cont : Continuous f) (hf_mono : Monotone f) :
    let q := fun ω : Config d n => fun x : D => Real.sqrt (1 - (spinDot u (ω x)) ^ 2)
    (∫ ω, f (q ω) ∂zeroFieldGibbsKernel β Λ b) ≤
      (∫ ω, f (q ω) ∂zeroFieldGibbsKernel β D (fun _ => v)) := by
  intro q
  have hn2 : 2 ≤ n := by omega
  have : NeZero n := ⟨by omega⟩
  obtain ⟨R, huR, hvR⟩ := exists_ortho_pair_isometry hn2 u v huv
  let e0 : Spin n := stdSpin ⟨0, by omega⟩
  let e1 : Spin n := stdSpin ⟨1, by omega⟩
  let q0 := fun ω : Config d n => fun x : D => Real.sqrt (1 - (spinDot e0 (ω x)) ^ 2)
  have hq_rot : ∀ ω : Config d n, q0 (rotateConfig R ω) = q ω := fun ω => by
    ext x
    change Real.sqrt (1 - (spinDot e0 (rotateSpin R (ω x))) ^ 2) =
      Real.sqrt (1 - (spinDot u (ω x)) ^ 2)
    have hdot : spinDot e0 (rotateSpin R (ω x)) = spinDot u (ω x) := by
      change spinDot (stdSpin ⟨0, by omega⟩) (rotateSpin R (ω x)) = _
      rw [← huR]
      exact R.inner_map_map u.1 (ω x).1
    rw [hdot]
  have hfq0_meas : ∀ {ν : Measure (Config d n)},
      AEStronglyMeasurable (fun ω : Config d n => f (q0 ω)) ν :=
    aestronglyMeasurable_cylinder D (continuous_qSpinTest D e0 hf_cont)
  have hLHS_rot :
      ∫ ω', f (q0 ω') ∂zeroFieldGibbsKernel β Λ (rotateConfig R b) =
        ∫ ω, f (q ω) ∂zeroFieldGibbsKernel β Λ b := by
    rw [zeroFieldGibbsKernel_map_rotateConfig,
      integral_map (μ := zeroFieldGibbsKernel β Λ b) (φ := rotateConfig R)
        (measurable_rotateConfig R).aemeasurable hfq0_meas]
    simp_rw [hq_rot]
  have hconst_rot : (fun _ : Site d => e1) = rotateConfig R (fun _ => v) := by
    funext x; exact hvR.symm
  have hRHS_rot :
      ∫ ω', f (q0 ω') ∂zeroFieldGibbsKernel β D (fun _ => e1) =
        ∫ ω, f (q ω) ∂zeroFieldGibbsKernel β D (fun _ => v) := by
    rw [hconst_rot, zeroFieldGibbsKernel_map_rotateConfig,
      integral_map (μ := zeroFieldGibbsKernel β D (fun _ => v)) (φ := rotateConfig R)
        (measurable_rotateConfig R).aemeasurable hfq0_meas]
    simp_rw [hq_rot]
  have hb_rot : ∀ j ∈ exteriorSites Λ, 0 ≤ (rotateConfig R b j : Vec n) ⟨0, by omega⟩ := by
    intro j hj
    rw [← spinDot_stdSpin]
    change 0 ≤ spinDot (stdSpin ⟨0, by omega⟩) (rotateSpin R (b j))
    rw [← huR]
    change 0 ≤ inner ℝ (R u.1) (R (b j).1)
    rw [R.inner_map_map]
    exact hb j hj
  rw [← hLHS_rot, ← hRHS_rot]
  rcases hn with rfl | rfl
  · exact finite_hemisphere_transverse_bound_two hβ hDΛ (rotateConfig R b) hb_rot f hf_cont hf_mono
  · exact finite_hemisphere_transverse_bound_three hβ hDΛ (rotateConfig R b) hb_rot f hf_cont hf_mono

/-! ## Part 5: Weak-Limit DLR Gibbs Inheritance, Passage to `TransverseBound`, and Compactness -/

lemma subset_box_of_sup_linfNorm_le {d : ℕ} {Λ₀ : Finset (Site d)} {R : ℕ}
    (hR : Λ₀.sup linfNorm ≤ R) : Λ₀ ⊆ box R := by
  intro x hx
  rw [box, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  have h1 : (x i).natAbs ≤ linfNorm x :=
    Finset.le_sup (f := fun j : Fin d => (x j).natAbs) (Finset.mem_univ i)
  have h2 : linfNorm x ≤ R := (Finset.le_sup hx).trans hR
  omega

lemma glue_glue_self {d n : ℕ} (Λ : Finset (Site d))
    (σ' σ : Λ → Spin n) (ω : Config d n) :
    glue Λ σ' (glue Λ σ ω) = glue Λ σ' ω := by
  funext x
  unfold glue
  by_cases hx : x ∈ Λ <;> simp [hx]

lemma zeroFieldGibbsKernel_glue_self {d n : ℕ} (β : ℝ) (Λ : Finset (Site d))
    (σ : Λ → Spin n) (ω : Config d n) :
    zeroFieldGibbsKernel β Λ (glue Λ σ ω) = zeroFieldGibbsKernel β Λ ω := by
  unfold zeroFieldGibbsKernel zeroFieldGibbsInterior
  have hfun : (fun σ' : Λ → Spin n => glue Λ σ' (glue Λ σ ω)) =
      fun σ' : Λ → Spin n => glue Λ σ' ω :=
    funext fun σ' => glue_glue_self Λ σ' σ ω
  have hE : (fun σ' : Λ → Spin n => edgeEnergy β Λ (glue Λ σ' (glue Λ σ ω))) =
      fun σ' : Λ → Spin n => edgeEnergy β Λ (glue Λ σ' ω) := by
    funext σ'; rw [glue_glue_self]
  rw [hfun, hE]

/-- Finite-volume DLR consistency of `zeroFieldGibbsKernel` for nested volumes `Λ ⊆ Λ'`. -/
lemma zeroFieldGibbsKernel_gibbs_eq {d n : ℕ} [NeZero n]
    (β : ℝ) {Λ Λ' : Finset (Site d)} (hΛ : Λ ⊆ Λ') (b : Config d n)
    (Δ : Finset (Site d)) (f : (Δ → Spin n) → ℝ) (hf : Continuous f) :
    ∫ ω, f (Δ.restrict ω) ∂(zeroFieldGibbsKernel β Λ' b) =
      ∫ ω, (∫ ω', f (Δ.restrict ω') ∂(zeroFieldGibbsKernel β Λ ω))
        ∂(zeroFieldGibbsKernel β Λ' b) := by
  let Out : Type := {x : ↥Λ' // x.1 ∉ Λ}
  let μ_out : Measure (Out → Spin n) := Measure.pi (fun _ : Out => uniformSpin n)
  let ωOf : (Out → Spin n) → Config d n := fun τ x =>
    if hx' : x ∈ Λ' then (if hx : x ∈ Λ then b x else τ ⟨⟨x, hx'⟩, hx⟩) else b x
  have hglue_eq : ∀ (σ : Λ → Spin n) (τ : Out → Spin n),
      glue Λ' (splitVolumeFun hΛ (σ, τ)) b = glue Λ σ (ωOf τ) := by
    intro σ τ; funext x
    by_cases hx : x ∈ Λ
    · have hx' : x ∈ Λ' := hΛ hx
      simp [glue, splitVolumeFun, hx', hx]
    · by_cases hx' : x ∈ Λ'
      · simp [glue, splitVolumeFun, ωOf, hx', hx]
      · simp [glue, ωOf, hx', hx]
  let Eout : (Out → Spin n) → ℝ := fun τ =>
    β * ∑ ed ∈ touchingEdges Λ' \ touchingEdges Λ,
      Sym2.lift ⟨fun x y => spinDot (ωOf τ x) (ωOf τ y), fun _ _ => spinDot_symm _ _⟩ ed
  have henergy_split : ∀ (σ : Λ → Spin n) (τ : Out → Spin n),
      edgeEnergy β Λ' (glue Λ' (splitVolumeFun hΛ (σ, τ)) b) =
        edgeEnergy β Λ (glue Λ σ (ωOf τ)) + Eout τ := by
    intro σ τ
    rw [hglue_eq σ τ]
    unfold edgeEnergy Eout
    rw [← mul_add, ← Finset.sum_sdiff (touchingEdges_subset_of_subset hΛ), add_comm]
    congr 2
    refine Finset.sum_congr rfl fun ed hed => ?_
    refine Sym2.ind (fun x y => ?_) ed hed
    intro hed'
    have hnot := not_mem_of_mem_touchingEdges_sdiff hed'
    have hx : x ∉ Λ := hnot x (Sym2.mem_mk_left x y)
    have hy : y ∉ Λ := hnot y (Sym2.mem_mk_right x y)
    simp [glue, hx, hy]
  let H₁ : Config d n → ℝ := fun ω => f (Δ.restrict ω)
  let H₂ : Config d n → ℝ := fun ω =>
    ∫ ω', f (Δ.restrict ω') ∂(zeroFieldGibbsKernel β Λ ω)
  have hcont_H₁ : Continuous H₁ :=
    hf.comp (continuous_pi fun x => continuous_apply x.1)
  have hcont_H₂ : Continuous H₂ :=
    continuous_zeroFieldGibbsKernel_integral β Λ Δ f hf
  have hcont_glue' : Continuous (fun σ' : Λ' → Spin n => glue Λ' σ' b) :=
    continuous_glue Λ' b
  unfold zeroFieldGibbsKernel zeroFieldGibbsInterior
  change ∫ ω, H₁ ω ∂(((refMeasure Λ' n).tilted (fun σ' => edgeEnergy β Λ' (glue Λ' σ' b))).map
      (fun σ' => glue Λ' σ' b)) =
    ∫ ω, H₂ ω ∂(((refMeasure Λ' n).tilted (fun σ' => edgeEnergy β Λ' (glue Λ' σ' b))).map
      (fun σ' => glue Λ' σ' b))
  rw [integral_map hcont_glue'.measurable.aemeasurable hcont_H₁.aestronglyMeasurable,
    integral_map hcont_glue'.measurable.aemeasurable hcont_H₂.aestronglyMeasurable,
    tilted_refMeasure_integral_eq Λ' _ (fun σ' => H₁ (glue Λ' σ' b))
      (continuous_edgeEnergy_glue β Λ' b) (hcont_H₁.comp hcont_glue'),
    tilted_refMeasure_integral_eq Λ' _ (fun σ' => H₂ (glue Λ' σ' b))
      (continuous_edgeEnergy_glue β Λ' b) (hcont_H₂.comp hcont_glue')]
  congr 1
  have hpush : ∀ (g : (Λ' → Spin n) → ℝ), Continuous g →
      ∫ σ', Real.exp (edgeEnergy β Λ' (glue Λ' σ' b)) * g σ' ∂(refMeasure Λ' n) =
        ∫ q : (Λ → Spin n) × (Out → Spin n),
          Real.exp (edgeEnergy β Λ' (glue Λ' (splitVolumeFun hΛ q) b)) * g (splitVolumeFun hΛ q)
            ∂((refMeasure Λ n).prod μ_out) := by
    intro g hg
    have hcg : Continuous (fun σ' => Real.exp (edgeEnergy β Λ' (glue Λ' σ' b)) * g σ') :=
      (Real.continuous_exp.comp (continuous_edgeEnergy_glue β Λ' b)).mul hg
    rw [← map_splitVolumeFun_eq hΛ,
      integral_map (continuous_splitVolumeFun hΛ).measurable.aemeasurable
        (by rw [map_splitVolumeFun_eq hΛ]; exact hcg.aestronglyMeasurable)]
  rw [hpush (fun σ' => H₁ (glue Λ' σ' b)) (hcont_H₁.comp hcont_glue'),
    hpush (fun σ' => H₂ (glue Λ' σ' b)) (hcont_H₂.comp hcont_glue')]
  have hint_L : Integrable (fun q : (Λ → Spin n) × (Out → Spin n) =>
      Real.exp (edgeEnergy β Λ' (glue Λ' (splitVolumeFun hΛ q) b)) *
        H₁ (glue Λ' (splitVolumeFun hΛ q) b))
      ((refMeasure Λ n).prod μ_out) :=
    continuous_integrable_compact
      (((Real.continuous_exp.comp (continuous_edgeEnergy_glue β Λ' b)).mul
        (hcont_H₁.comp hcont_glue')).comp (continuous_splitVolumeFun hΛ))
  have hint_R : Integrable (fun q : (Λ → Spin n) × (Out → Spin n) =>
      Real.exp (edgeEnergy β Λ' (glue Λ' (splitVolumeFun hΛ q) b)) *
        H₂ (glue Λ' (splitVolumeFun hΛ q) b))
      ((refMeasure Λ n).prod μ_out) :=
    continuous_integrable_compact
      (((Real.continuous_exp.comp (continuous_edgeEnergy_glue β Λ' b)).mul
        (hcont_H₂.comp hcont_glue')).comp (continuous_splitVolumeFun hΛ))
  rw [integral_prod_symm _ hint_L, integral_prod_symm _ hint_R]
  refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
  have h1 : ∀ σ : Λ → Spin n,
      Real.exp (edgeEnergy β Λ' (glue Λ' (splitVolumeFun hΛ (σ, τ)) b)) *
        H₁ (glue Λ' (splitVolumeFun hΛ (σ, τ)) b) =
      Real.exp (Eout τ) *
        (Real.exp (edgeEnergy β Λ (glue Λ σ (ωOf τ))) * H₁ (glue Λ σ (ωOf τ))) := by
    intro σ
    rw [henergy_split σ τ, hglue_eq σ τ, Real.exp_add]
    ring
  have h2 : ∀ σ : Λ → Spin n,
      Real.exp (edgeEnergy β Λ' (glue Λ' (splitVolumeFun hΛ (σ, τ)) b)) *
        H₂ (glue Λ' (splitVolumeFun hΛ (σ, τ)) b) =
      Real.exp (Eout τ) *
        (Real.exp (edgeEnergy β Λ (glue Λ σ (ωOf τ))) * H₂ (ωOf τ)) := by
    intro σ
    have hH₂_eq : H₂ (glue Λ' (splitVolumeFun hΛ (σ, τ)) b) = H₂ (ωOf τ) := by
      rw [hglue_eq σ τ]
      dsimp [H₂]
      rw [zeroFieldGibbsKernel_glue_self]
    rw [henergy_split σ τ, hH₂_eq, Real.exp_add]
    ring
  simp_rw [h1, h2, integral_const_mul, integral_mul_const]
  congr 1
  have hH₂_val : H₂ (ωOf τ) =
      (∫ σ : Λ → Spin n, Real.exp (edgeEnergy β Λ (glue Λ σ (ωOf τ))) *
        H₁ (glue Λ σ (ωOf τ)) ∂(refMeasure Λ n)) /
      (∫ σ : Λ → Spin n, Real.exp (edgeEnergy β Λ (glue Λ σ (ωOf τ))) ∂(refMeasure Λ n)) := by
    dsimp [H₂]
    unfold zeroFieldGibbsKernel zeroFieldGibbsInterior
    rw [integral_map (continuous_glue Λ (ωOf τ)).measurable.aemeasurable
        hcont_H₁.aestronglyMeasurable,
      tilted_refMeasure_integral_eq Λ _ (fun σ => H₁ (glue Λ σ (ωOf τ)))
        (continuous_edgeEnergy_glue β Λ (ωOf τ)) (hcont_H₁.comp (continuous_glue Λ (ωOf τ)))]
  rw [hH₂_val]
  have : Nonempty (Λ → Spin n) := ⟨fun _ => stdSpin ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
  have hZpos : 0 < ∫ σ : Λ → Spin n,
      Real.exp (edgeEnergy β Λ (glue Λ σ (ωOf τ))) ∂(refMeasure Λ n) :=
    integral_pos_of_continuous_pos (refMeasure Λ n)
      (Real.continuous_exp.comp (continuous_edgeEnergy_glue β Λ (ωOf τ)))
      (fun _ => Real.exp_pos _)
  exact (mul_div_cancel₀ _ hZpos.ne').symm

lemma measurable_zeroFieldGibbsKernel {d n : ℕ} [NeZero n]
    (β : ℝ) (Λ : Finset (Site d)) :
    Measurable (zeroFieldGibbsKernel (d := d) (n := n) β Λ) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have hrew : (fun ω : Config d n => zeroFieldGibbsKernel β Λ ω A) =
      fun ω => ∫⁻ σ : Λ → Spin n,
        ENNReal.ofReal (Real.exp (edgeEnergy β Λ (glue Λ σ ω)) /
          ∫ σ' : Λ → Spin n, Real.exp (edgeEnergy β Λ (glue Λ σ' ω)) ∂(refMeasure Λ n)) *
          A.indicator 1 (glue Λ σ ω) ∂(refMeasure Λ n) := by
    funext ω
    unfold zeroFieldGibbsKernel zeroFieldGibbsInterior
    have hmeas_g : Measurable (fun σ : Λ → Spin n => glue Λ σ ω) :=
      (continuous_glue Λ ω).measurable
    rw [Measure.map_apply hmeas_g hA, tilted_apply' _ _ (hmeas_g hA),
      ← lintegral_indicator (hmeas_g hA)]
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
    refine Sym2.ind (fun x y => ?_) e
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

/-- Any weak limit of finite-volume zero-field Gibbs kernels along exhausting finite volumes is a
zero-field Gibbs state. -/
lemma isZeroFieldGibbsState_of_tendsto_kernels {d n : ℕ} [NeZero n]
    (β : ℝ) (Λs : ℕ → Finset (Site d)) (bs : ℕ → Config d n)
    (hexhaust : ∀ Λ₀ : Finset (Site d), ∀ᶠ j in atTop, Λ₀ ⊆ Λs j)
    (ps : ℕ → ProbabilityMeasure (Config d n))
    (hps : ∀ j, (ps j : Measure (Config d n)) = zeroFieldGibbsKernel β (Λs j) (bs j))
    (η_prob : ProbabilityMeasure (Config d n))
    (hconv : Tendsto ps atTop (𝓝 η_prob)) :
    IsZeroFieldGibbsState β (η_prob : Measure (Config d n)) := by
  let η : Measure (Config d n) := (η_prob : Measure (Config d n))
  refine ⟨η_prob.prop, fun Λ => ?_⟩
  have hmeas_ker : Measurable (zeroFieldGibbsKernel (d := d) (n := n) β Λ) :=
    measurable_zeroFieldGibbsKernel β Λ
  let ν : Measure (Config d n) := η.bind (zeroFieldGibbsKernel β Λ)
  have : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [Measure.bind_apply MeasurableSet.univ hmeas_ker.aemeasurable]
    simp [measure_univ]
  have hην : η = ν := by
    refine measure_eq_of_forall_cylinder_integral_eq η ν fun Δ f hf => ?_
    have hcont_frest : Continuous (fun ω : Config d n => f (Δ.restrict ω)) :=
      hf.comp (continuous_pi fun x => continuous_apply x.1)
    have hcont_ker : Continuous (fun ω : Config d n =>
        ∫ ω', f (Δ.restrict ω') ∂(zeroFieldGibbsKernel β Λ ω)) :=
      continuous_zeroFieldGibbsKernel_integral β Λ Δ f hf
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont_frest.continuousOn
    have hCabs : ∀ ω : Config d n, |f (Δ.restrict ω)| ≤ C := fun ω => by
      simpa [Real.norm_eq_abs] using hC ω (Set.mem_univ _)
    have hrhs_bind : ∫ ω', f (Δ.restrict ω') ∂ν =
        ∫ ω, (∫ ω', f (Δ.restrict ω') ∂(zeroFieldGibbsKernel β Λ ω)) ∂η := by
      let Fpos : Config d n → ℝ := fun ω => f (Δ.restrict ω) + C
      have hFpos_nn : ∀ ω, 0 ≤ Fpos ω := fun ω => by
        have := (abs_le.mp (hCabs ω)).1
        dsimp [Fpos]; linarith
      have hFpos_cont : Continuous Fpos := hcont_frest.add continuous_const
      have hinner_add : ∀ ω : Config d n,
          ∫ ω', Fpos ω' ∂(zeroFieldGibbsKernel β Λ ω) =
            (∫ ω', f (Δ.restrict ω') ∂(zeroFieldGibbsKernel β Λ ω)) + C := by
        intro ω
        dsimp [Fpos]
        rw [integral_add
          (f := fun ω' : Config d n => f (Δ.restrict ω')) (g := fun _ : Config d n => C)
          (integrable_cylinder Δ hf _) (integrable_const C)]
        simp
      have hpos_eq : ∫ ω', Fpos ω' ∂ν =
          ∫ ω, (∫ ω', Fpos ω' ∂(zeroFieldGibbsKernel β Λ ω)) ∂η := by
        rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hFpos_nn)
            (aestronglyMeasurable_cylinder Δ (hf.add continuous_const)),
          Measure.lintegral_bind hmeas_ker.aemeasurable hFpos_cont.measurable.ennreal_ofReal.aemeasurable]
        have hinner : ∀ ω : Config d n,
            ∫⁻ ω', ENNReal.ofReal (Fpos ω') ∂(zeroFieldGibbsKernel β Λ ω) =
              ENNReal.ofReal (∫ ω', Fpos ω' ∂(zeroFieldGibbsKernel β Λ ω)) := fun ω =>
          (ofReal_integral_eq_lintegral_ofReal
            (integrable_cylinder Δ (hf.add continuous_const) _)
            (Eventually.of_forall hFpos_nn)).symm
        simp_rw [hinner]
        have hint_out : Integrable (fun ω => ∫ ω', Fpos ω' ∂(zeroFieldGibbsKernel β Λ ω)) η := by
          simp_rw [hinner_add]
          exact (hcont_ker.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).add
            (integrable_const C)
        rw [← ofReal_integral_eq_lintegral_ofReal hint_out
          (Eventually.of_forall fun ω => integral_nonneg hFpos_nn),
          ENNReal.toReal_ofReal (integral_nonneg fun ω => integral_nonneg hFpos_nn)]
      simp_rw [hinner_add] at hpos_eq
      dsimp [Fpos] at hpos_eq
      rw [integral_add (f := fun ω' : Config d n => f (Δ.restrict ω'))
            (g := fun _ : Config d n => C)
            (integrable_cylinder Δ hf _) (integrable_const C),
          integral_add (f := fun ω : Config d n => ∫ ω', f (Δ.restrict ω') ∂(zeroFieldGibbsKernel β Λ ω))
            (g := fun _ : Config d n => C)
            (hcont_ker.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (integrable_const C)] at hpos_eq
      simp only [integral_const, probReal_univ, one_smul] at hpos_eq
      linarith
    rw [hrhs_bind]
    let F₁_bdd : Config d n →ᵇ ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨fun ω => f (Δ.restrict ω), hcont_frest⟩
    let F₂_bdd : Config d n →ᵇ ℝ :=
      BoundedContinuousFunction.mkOfCompact
        ⟨fun ω => ∫ ω', f (Δ.restrict ω') ∂(zeroFieldGibbsKernel β Λ ω), hcont_ker⟩
    have ht₁ := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv F₁_bdd
    have ht₂ := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv F₂_bdd
    have hev_eq : (fun j : ℕ => ∫ ω, F₁_bdd ω ∂(ps j : Measure (Config d n))) =ᶠ[atTop]
        fun j : ℕ => ∫ ω, F₂_bdd ω ∂(ps j : Measure (Config d n)) := by
      filter_upwards [hexhaust Λ] with j hj
      rw [hps j]
      exact zeroFieldGibbsKernel_gibbs_eq β hj (bs j) Δ f hf
    exact tendsto_nhds_unique ht₁ (ht₂.congr' hev_eq.symm)
  intro A hA
  change η A = _
  rw [hην]
  exact Measure.bind_apply hA hmeas_ker.aemeasurable

/-- Joint limit of `∫ ω, f (q_{us j} ω) ∂(ps j)` when `ps j → η_prob` weakly and `us j → u_lim`. -/
lemma tendsto_integral_q_of_weak_and_spin {d n : ℕ} [NeZero n]
    (D : Finset (Site d)) (f : (D → ℝ) → ℝ) (hf_cont : Continuous f)
    (ps : ℕ → ProbabilityMeasure (Config d n)) (η_prob : ProbabilityMeasure (Config d n))
    (us : ℕ → Spin n) (u_lim : Spin n)
    (hconv_p : Tendsto ps atTop (𝓝 η_prob))
    (hconv_u : Tendsto us atTop (𝓝 u_lim)) :
    Tendsto
      (fun j : ℕ =>
        ∫ ω, f (fun x : D => Real.sqrt (1 - (spinDot (us j) (ω x)) ^ 2))
          ∂(ps j : Measure (Config d n)))
      atTop
      (𝓝 (∫ ω, f (fun x : D => Real.sqrt (1 - (spinDot u_lim (ω x)) ^ 2))
          ∂(η_prob : Measure (Config d n)))) := by
  let Ψ : Spin n × (D → Spin n) → ℝ := fun p =>
    f (fun x : D => Real.sqrt (1 - (spinDot p.1 (p.2 x)) ^ 2))
  have hΨ_cont : Continuous Ψ := by
    have hp1 : Continuous (fun p : Spin n × (D → Spin n) => p.1) := continuous_fst
    have hp2 : Continuous (fun p : Spin n × (D → Spin n) => p.2) := continuous_snd
    exact hf_cont.comp (continuous_pi fun x : D =>
      Real.continuous_sqrt.comp (continuous_const.sub
        ((continuous_spinDot.comp (hp1.prodMk ((continuous_apply x).comp hp2))).pow 2)))
  have hΨ_uc : UniformContinuous Ψ := CompactSpace.uniformContinuous_of_continuous hΨ_cont
  have hslice_cont : ∀ u' : Spin n, Continuous (fun σ : D → Spin n => Ψ (u', σ)) :=
    fun u' => continuous_qSpinTest D u' hf_cont
  have hrest_cont : Continuous (D.restrict : Config d n → (D → Spin n)) :=
    continuous_pi fun x : D => continuous_apply x.1
  let F_bdd : Config d n →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun ω => Ψ (u_lim, D.restrict ω), (hslice_cont u_lim).comp hrest_cont⟩
  have ht_fixed := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv_p F_bdd
  rw [Metric.tendsto_atTop] at ht_fixed ⊢
  intro ε hε
  obtain ⟨δ_u, hδ_u, huc⟩ := Metric.uniformContinuous_iff.mp hΨ_uc (ε / 2) (half_pos hε)
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hconv_u) δ_u hδ_u
  obtain ⟨N₂, hN₂⟩ := ht_fixed (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun j hj => ?_⟩
  have hj₁ : N₁ ≤ j := (le_max_left _ _).trans hj
  have hj₂ : N₂ ≤ j := (le_max_right _ _).trans hj
  let μj : Measure (Config d n) := (ps j : Measure (Config d n))
  have : IsProbabilityMeasure μj := (ps j).prop
  let η : Measure (Config d n) := (η_prob : Measure (Config d n))
  have hpt_lt : ∀ ω : Config d n,
      |Ψ (us j, D.restrict ω) - Ψ (u_lim, D.restrict ω)| ≤ ε / 2 := by
    intro ω
    have hd_prod : dist ((us j, D.restrict ω) : Spin n × (D → Spin n)) (u_lim, D.restrict ω) < δ_u := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact hN₁ j hj₁
    have hlt := huc hd_prod
    rw [Real.dist_eq] at hlt
    exact hlt.le
  have hint_j : Integrable (fun ω : Config d n => Ψ (us j, D.restrict ω)) μj :=
    integrable_cylinder D (hslice_cont (us j)) μj
  have hint_lim : Integrable (fun ω : Config d n => Ψ (u_lim, D.restrict ω)) μj :=
    integrable_cylinder D (hslice_cont u_lim) μj
  have hint_abs : Integrable
      (fun ω : Config d n => |Ψ (us j, D.restrict ω) - Ψ (u_lim, D.restrict ω)|) μj :=
    integrable_cylinder D (((hslice_cont (us j)).sub (hslice_cont u_lim)).abs) μj
  have hdiff1 : |(∫ ω, Ψ (us j, D.restrict ω) ∂μj) - (∫ ω, Ψ (u_lim, D.restrict ω) ∂μj)| ≤ ε / 2 := by
    rw [← integral_sub
      (f := fun ω : Config d n => Ψ (us j, D.restrict ω))
      (g := fun ω : Config d n => Ψ (u_lim, D.restrict ω))
      hint_j hint_lim]
    calc |∫ ω, (Ψ (us j, D.restrict ω) - Ψ (u_lim, D.restrict ω)) ∂μj|
        ≤ ∫ ω, |Ψ (us j, D.restrict ω) - Ψ (u_lim, D.restrict ω)| ∂μj := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (μ := μj)
              (fun ω : Config d n => Ψ (us j, D.restrict ω) - Ψ (u_lim, D.restrict ω))
      _ ≤ ∫ _ω : Config d n, (ε / 2) ∂μj :=
          integral_mono hint_abs (integrable_const _) hpt_lt
      _ = ε / 2 := by simp
  have hdiff2 : |(∫ ω, Ψ (u_lim, D.restrict ω) ∂μj) - (∫ ω, Ψ (u_lim, D.restrict ω) ∂η)| < ε / 2 := by
    have h2 := hN₂ j hj₂
    rw [Real.dist_eq] at h2
    exact h2
  rw [Real.dist_eq]
  change |(∫ ω, Ψ (us j, D.restrict ω) ∂μj) - (∫ ω, Ψ (u_lim, D.restrict ω) ∂η)| < ε
  calc |(∫ ω, Ψ (us j, D.restrict ω) ∂μj) - (∫ ω, Ψ (u_lim, D.restrict ω) ∂η)|
      ≤ |(∫ ω, Ψ (us j, D.restrict ω) ∂μj) - (∫ ω, Ψ (u_lim, D.restrict ω) ∂μj)| +
          |(∫ ω, Ψ (u_lim, D.restrict ω) ∂μj) - (∫ ω, Ψ (u_lim, D.restrict ω) ∂η)| :=
        abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

lemma integral_q_zeroFieldGibbsKernel_ortho_eq {d n : ℕ} [NeZero n]
    (β : ℝ) (D : Finset (Site d)) (u₁ u₂ v₁ : Spin n) (huv₁ : spinDot u₁ v₁ = 0)
    (f : (D → ℝ) → ℝ) (hf_cont : Continuous f) :
    ∃ v₂ : Spin n, spinDot u₂ v₂ = 0 ∧
      (∫ ω', f (fun x : D => Real.sqrt (1 - (spinDot u₂ (ω' x)) ^ 2))
        ∂zeroFieldGibbsKernel β D (fun _ => v₂)) =
      (∫ ω, f (fun x : D => Real.sqrt (1 - (spinDot u₁ (ω x)) ^ 2))
        ∂zeroFieldGibbsKernel β D (fun _ => v₁)) := by
  obtain ⟨R, huR⟩ : ∃ R : Vec n ≃ₗᵢ[ℝ] Vec n, rotateSpin R u₁ = u₂ :=
    ⟨householderSpinIso u₁ u₂, rotateSpin_householderSpinIso u₁ u₂⟩
  let v₂ : Spin n := rotateSpin R v₁
  have huv₂ : spinDot u₂ v₂ = 0 := by
    rw [← huR]
    change inner ℝ (R u₁.1) (R v₁.1) = 0
    rw [R.inner_map_map]
    exact huv₁
  refine ⟨v₂, huv₂, ?_⟩
  have hconst : (fun _ : Site d => v₂) = rotateConfig R (fun _ => v₁) := by
    funext _; rfl
  let q₁ := fun ω : Config d n => fun x : D => Real.sqrt (1 - (spinDot u₁ (ω x)) ^ 2)
  let q₂ := fun ω : Config d n => fun x : D => Real.sqrt (1 - (spinDot u₂ (ω x)) ^ 2)
  have hq_rot : ∀ ω : Config d n, q₂ (rotateConfig R ω) = q₁ ω := fun ω => by
    ext x
    change Real.sqrt (1 - (spinDot u₂ (rotateSpin R (ω x))) ^ 2) =
      Real.sqrt (1 - (spinDot u₁ (ω x)) ^ 2)
    have hdot : spinDot u₂ (rotateSpin R (ω x)) = spinDot u₁ (ω x) := by
      rw [← huR]
      exact R.inner_map_map u₁.1 (ω x).1
    rw [hdot]
  have hfq₂_meas : ∀ {ν : Measure (Config d n)},
      AEStronglyMeasurable (fun ω' : Config d n => f (q₂ ω')) ν :=
    aestronglyMeasurable_cylinder D (continuous_qSpinTest D u₂ hf_cont)
  change (∫ ω', f (q₂ ω') ∂zeroFieldGibbsKernel β D (fun _ => v₂)) =
    (∫ ω, f (q₁ ω) ∂zeroFieldGibbsKernel β D (fun _ => v₁))
  rw [hconst, zeroFieldGibbsKernel_map_rotateConfig,
    integral_map (μ := zeroFieldGibbsKernel β D (fun _ => v₁)) (φ := rotateConfig R)
      (measurable_rotateConfig R).aemeasurable hfq₂_meas]
  simp_rw [hq_rot]

/-- Passage from finite-volume hemisphere boundaries to `TransverseBound` in the weak limit. -/
lemma transverseBound_of_tendsto_hemisphere {d n : ℕ} (hn : n = 2 ∨ n = 3)
    {β : ℝ} (hβ : 0 ≤ β)
    (Λs : ℕ → Finset (Site d)) (bs : ℕ → Config d n)
    (hexhaust : ∀ Λ₀ : Finset (Site d), ∀ᶠ j in atTop, Λ₀ ⊆ Λs j)
    (ps : ℕ → ProbabilityMeasure (Config d n))
    (hps : ∀ j, (ps j : Measure (Config d n)) = zeroFieldGibbsKernel β (Λs j) (bs j))
    (us : ℕ → Spin n) (u_lim : Spin n)
    (hhemi : ∀ j, ∀ x ∈ exteriorSites (Λs j), 0 ≤ spinDot (us j) (bs j x))
    (η_prob : ProbabilityMeasure (Config d n))
    (hconv_p : Tendsto ps atTop (𝓝 η_prob))
    (hconv_u : Tendsto us atTop (𝓝 u_lim)) :
    TransverseBound β (η_prob : Measure (Config d n)) u_lim := by
  have : NeZero n := ⟨by omega⟩
  intro D _hD v huv f hf_cont hf_mono
  dsimp only
  have hev_le : ∀ᶠ j : ℕ in atTop,
      (∫ ω, f (fun x : D => Real.sqrt (1 - (spinDot (us j) (ω x)) ^ 2))
        ∂(ps j : Measure (Config d n))) ≤
      (∫ ω, f (fun x : D => Real.sqrt (1 - (spinDot u_lim (ω x)) ^ 2))
        ∂zeroFieldGibbsKernel β D (fun _ => v)) := by
    filter_upwards [hexhaust D] with j hjD
    obtain ⟨vj, huv_j, hRHS_j⟩ :=
      integral_q_zeroFieldGibbsKernel_ortho_eq β D u_lim (us j) v huv f hf_cont
    rw [hps j, ← hRHS_j]
    exact finite_hemisphere_transverse_bound hn hβ hjD (us j) vj huv_j
      (bs j) (hhemi j) f hf_cont hf_mono
  exact le_of_tendsto_of_tendsto
    (tendsto_integral_q_of_weak_and_spin D f hf_cont ps η_prob us u_lim hconv_p hconv_u)
    tendsto_const_nhds hev_le

def gibbsKernelProb {d n : ℕ} [NeZero n] (β : ℝ) (Λ : Finset (Site d)) (b : Config d n) :
    ProbabilityMeasure (Config d n) :=
  ⟨zeroFieldGibbsKernel β Λ b, inferInstance⟩

lemma gibbsKernelProb_coe {d n : ℕ} [NeZero n] (β : ℝ) (Λ : Finset (Site d))
    (b : Config d n) :
    ((gibbsKernelProb β Λ b : ProbabilityMeasure (Config d n)) : Measure (Config d n)) =
      zeroFieldGibbsKernel β Λ b := rfl

lemma extract_prob_subseq {d n : ℕ} [NeZero n]
    (ps : ℕ → ProbabilityMeasure (Config d n)) :
    ∃ (η_prob : ProbabilityMeasure (Config d n)) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (ps ∘ φ) atTop (𝓝 η_prob) :=
  CompactSpace.tendsto_subseq ps

lemma extract_prob_aux_subseq {d n : ℕ} [NeZero n] {α : Type*}
    [TopologicalSpace α] [CompactSpace α] [FirstCountableTopology α]
    (ps : ℕ → ProbabilityMeasure (Config d n)) (as : ℕ → α) :
    ∃ (η_prob : ProbabilityMeasure (Config d n)) (a_lim : α) (φ : ℕ → ℕ),
      StrictMono φ ∧
      Tendsto (ps ∘ φ) atTop (𝓝 η_prob) ∧
      Tendsto (as ∘ φ) atTop (𝓝 a_lim) := by
  obtain ⟨η_prob, φ₁, hφ₁_mono, hconv₁⟩ := extract_prob_subseq ps
  obtain ⟨a_lim, φ₂, hφ₂_mono, hconv₂⟩ := CompactSpace.tendsto_subseq (as ∘ φ₁)
  exact ⟨η_prob, a_lim, φ₁ ∘ φ₂, hφ₁_mono.comp hφ₂_mono,
    hconv₁.comp hφ₂_mono.tendsto_atTop, hconv₂⟩

lemma abs_spinDot_le_of_tendsto {n : ℕ} {c : ℝ}
    (u₁s u₂s : ℕ → Spin n) (u₁_lim u₂_lim : Spin n)
    (hu₁ : Tendsto u₁s atTop (𝓝 u₁_lim))
    (hu₂ : Tendsto u₂s atTop (𝓝 u₂_lim))
    (hsep : ∀ j : ℕ, |spinDot (u₁s j) (u₂s j)| ≤ c) :
    |spinDot u₁_lim u₂_lim| ≤ c := by
  by_contra hnot
  have hε : 0 < |spinDot u₁_lim u₂_lim| - c := sub_pos.mpr (not_le.mp hnot)
  have hev₁ := Metric.tendsto_nhds.mp hu₁ ((|spinDot u₁_lim u₂_lim| - c) / 2) (half_pos hε)
  have hev₂ := Metric.tendsto_nhds.mp hu₂ ((|spinDot u₁_lim u₂_lim| - c) / 2) (half_pos hε)
  obtain ⟨j, hj₁, hj₂⟩ := (hev₁.and hev₂).exists
  rw [Subtype.dist_eq, dist_eq_norm] at hj₁ hj₂
  have hid : spinDot u₁_lim u₂_lim - spinDot (u₁s j) (u₂s j) =
      inner ℝ (u₁_lim.1 - (u₁s j).1) u₂_lim.1 +
      inner ℝ (u₁s j).1 (u₂_lim.1 - (u₂s j).1) := by
    unfold spinDot
    rw [inner_sub_left, inner_sub_right]
    ring
  have h₁ : |inner ℝ (u₁_lim.1 - (u₁s j).1) u₂_lim.1| ≤ ‖(u₁s j).1 - u₁_lim.1‖ := by
    calc |inner ℝ (u₁_lim.1 - (u₁s j).1) u₂_lim.1|
        ≤ ‖u₁_lim.1 - (u₁s j).1‖ * ‖u₂_lim.1‖ := abs_real_inner_le_norm _ _
      _ = ‖(u₁s j).1 - u₁_lim.1‖ * 1 := by
          rw [norm_sub_rev, mem_sphere_zero_iff_norm.mp u₂_lim.2]
      _ = ‖(u₁s j).1 - u₁_lim.1‖ := mul_one _
  have h₂ : |inner ℝ (u₁s j).1 (u₂_lim.1 - (u₂s j).1)| ≤ ‖(u₂s j).1 - u₂_lim.1‖ := by
    calc |inner ℝ (u₁s j).1 (u₂_lim.1 - (u₂s j).1)|
        ≤ ‖(u₁s j).1‖ * ‖u₂_lim.1 - (u₂s j).1‖ := abs_real_inner_le_norm _ _
      _ = 1 * ‖(u₂s j).1 - u₂_lim.1‖ := by
          rw [norm_sub_rev, mem_sphere_zero_iff_norm.mp (u₁s j).2]
      _ = ‖(u₂s j).1 - u₂_lim.1‖ := one_mul _
  have habs : |spinDot u₁_lim u₂_lim| ≤
      |spinDot u₁_lim u₂_lim - spinDot (u₁s j) (u₂s j)| + |spinDot (u₁s j) (u₂s j)| := by
    simpa only [sub_zero] using abs_sub_le (spinDot u₁_lim u₂_lim) (spinDot (u₁s j) (u₂s j)) 0
  have hdiff : |spinDot u₁_lim u₂_lim - spinDot (u₁s j) (u₂s j)| ≤
      ‖(u₁s j).1 - u₁_lim.1‖ + ‖(u₂s j).1 - u₂_lim.1‖ := by
    rw [hid]
    exact (abs_add_le _ _).trans (add_le_add h₁ h₂)
  linarith [hsep j]

lemma contradict_cylinder_gap_of_tendsto {d n : ℕ} [NeZero n]
    (D₀ : Finset (Site d)) (f₀ : (D₀ → Spin n) → ℝ) (hf₀ : Continuous f₀)
    {ε : ℝ} (hε : 0 < ε)
    (ps : ℕ → ProbabilityMeasure (Config d n))
    (η_prob : ProbabilityMeasure (Config d n))
    (μ : Measure (Config d n))
    (hconv_p : Tendsto ps atTop (𝓝 η_prob))
    (hη_eq : (η_prob : Measure (Config d n)) = μ)
    (hge : ∀ j : ℕ,
      ε ≤ |(∫ ω, f₀ (D₀.restrict ω) ∂(ps j : Measure (Config d n))) -
        ∫ ω, f₀ (D₀.restrict ω) ∂μ|) : False := by
  have hcont_f₀ : Continuous (fun ω : Config d n => f₀ (D₀.restrict ω)) :=
    hf₀.comp (continuous_pi fun x => continuous_apply x.1)
  let F₀_bdd : Config d n →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun ω => f₀ (D₀.restrict ω), hcont_f₀⟩
  have ht_cyl : Tendsto
      (fun j : ℕ => ∫ ω, f₀ (D₀.restrict ω) ∂(ps j : Measure (Config d n)))
      atTop (𝓝 (∫ ω, f₀ (D₀.restrict ω) ∂μ)) := by
    rw [← hη_eq]
    exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv_p F₀_bdd
  have ht_diff : Tendsto
      (fun j : ℕ =>
        |(∫ ω, f₀ (D₀.restrict ω) ∂(ps j : Measure (Config d n))) -
          ∫ ω, f₀ (D₀.restrict ω) ∂μ|)
      atTop (𝓝 0) := by
    have h0 : |(∫ ω, f₀ (D₀.restrict ω) ∂μ) - (∫ ω, f₀ (D₀.restrict ω) ∂μ)| = 0 := by simp
    rw [← h0]
    exact ((continuous_abs.comp (continuous_id.sub continuous_const)).tendsto
      (∫ ω, f₀ (D₀.restrict ω) ∂μ)).comp ht_cyl
  have hε_le : ε ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds ht_diff (Eventually.of_forall hge)
  linarith

lemma caps_of_transverse_two {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {μ : Measure (Config d 2)} (hcrit : TransverseCriterion β μ)
    {δ : ℝ} (_hδ : 0 < δ) :
    UniformLocalLimit β μ (CapBoundary δ) := by
  intro D₀ f₀ hf₀ ε hε
  by_contra hnot
  have hseq : ∀ k : ℕ, ∃ (Λ : Finset (Site d)) (b : Config d 2),
      IsLatticeCube Λ ∧ box k ⊆ Λ ∧ CapBoundary δ Λ b ∧
      ε ≤ |(∫ ω, f₀ (D₀.restrict ω) ∂zeroFieldGibbsKernel β Λ b) -
        ∫ ω, f₀ (D₀.restrict ω) ∂μ| := by
    intro k
    by_contra hk
    apply hnot
    refine ⟨k, fun Λ hcube hbox b hcap => ?_⟩
    by_contra hge
    exact hk ⟨Λ, b, hcube, hbox, hcap, not_lt.mp hge⟩
  choose Λs bs _hcube hbox hcap hge using hseq
  have hcap2 : ∀ k : ℕ, ∃ u₁ : Spin 2,
      ∀ j ∈ exteriorSites (Λs k), 0 ≤ spinDot u₁ (bs k j) := fun k =>
    ((hcap k).resolve_right (by rintro ⟨h, _⟩; omega)).2
  choose us hus using hcap2
  obtain ⟨η_prob, u_lim, φ, hφ_mono, hconv_p, hconv_u⟩ :=
    extract_prob_aux_subseq (fun k => gibbsKernelProb β (Λs k) (bs k)) us
  have hexhaust : ∀ Λ₀ : Finset (Site d), ∀ᶠ j in atTop, Λ₀ ⊆ Λs (φ j) := by
    intro Λ₀
    filter_upwards [Filter.eventually_ge_atTop (Λ₀.sup linfNorm)] with j hj
    exact (subset_box_of_sup_linfNorm_le (hj.trans (hφ_mono.id_le j))).trans (hbox (φ j))
  have hps : ∀ j : ℕ,
      ((gibbsKernelProb β (Λs (φ j)) (bs (φ j)) : ProbabilityMeasure (Config d 2)) :
        Measure (Config d 2)) = zeroFieldGibbsKernel β (Λs (φ j)) (bs (φ j)) :=
    fun j => gibbsKernelProb_coe β (Λs (φ j)) (bs (φ j))
  have hη_gibbs : IsZeroFieldGibbsState β (η_prob : Measure (Config d 2)) :=
    isZeroFieldGibbsState_of_tendsto_kernels β
      (fun j => Λs (φ j)) (fun j => bs (φ j)) hexhaust
      ((fun k => gibbsKernelProb β (Λs k) (bs k)) ∘ φ) hps η_prob hconv_p
  have hTB : TransverseBound β (η_prob : Measure (Config d 2)) u_lim :=
    transverseBound_of_tendsto_hemisphere (Or.inl rfl) hβ.le
      (fun j => Λs (φ j)) (fun j => bs (φ j)) hexhaust
      ((fun k => gibbsKernelProb β (Λs k) (bs k)) ∘ φ) hps
      (us ∘ φ) u_lim (fun j => hus (φ j)) η_prob hconv_p hconv_u
  have hη_eq : (η_prob : Measure (Config d 2)) = μ :=
    hcrit (η_prob : Measure (Config d 2)) hη_gibbs (Or.inl ⟨rfl, u_lim, hTB⟩)
  exact contradict_cylinder_gap_of_tendsto D₀ f₀ hf₀ hε
    ((fun k => gibbsKernelProb β (Λs k) (bs k)) ∘ φ) η_prob μ hconv_p hη_eq
    (fun j => by rw [Function.comp_apply, hps j]; exact hge (φ j))

lemma caps_of_transverse_three {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {μ : Measure (Config d 3)} (hcrit : TransverseCriterion β μ)
    {δ : ℝ} (hδ : 0 < δ) :
    UniformLocalLimit β μ (CapBoundary δ) := by
  intro D₀ f₀ hf₀ ε hε
  by_contra hnot
  have hseq : ∀ k : ℕ, ∃ (Λ : Finset (Site d)) (b : Config d 3),
      IsLatticeCube Λ ∧ box k ⊆ Λ ∧ CapBoundary δ Λ b ∧
      ε ≤ |(∫ ω, f₀ (D₀.restrict ω) ∂zeroFieldGibbsKernel β Λ b) -
        ∫ ω, f₀ (D₀.restrict ω) ∂μ| := by
    intro k
    by_contra hk
    apply hnot
    refine ⟨k, fun Λ hcube hbox b hcap => ?_⟩
    by_contra hge
    exact hk ⟨Λ, b, hcube, hbox, hcap, not_lt.mp hge⟩
  choose Λs bs _hcube hbox hcap hge using hseq
  have hcap3 : ∀ k : ℕ, ∃ u₁ u₂ : Spin 3,
      |spinDot u₁ u₂| ≤ 1 - δ ∧
      (∀ j ∈ exteriorSites (Λs k), 0 ≤ spinDot u₁ (bs k j)) ∧
      (∀ j ∈ exteriorSites (Λs k), 0 ≤ spinDot u₂ (bs k j)) := fun k =>
    ((hcap k).resolve_left (by rintro ⟨h, _⟩; omega)).2
  choose u₁s u₂s hsep hu₁ hu₂ using hcap3
  obtain ⟨η_prob, ⟨u₁_lim, u₂_lim⟩, φ, hφ_mono, hconv_p, hconv_u12⟩ :=
    extract_prob_aux_subseq (fun k => gibbsKernelProb β (Λs k) (bs k))
      (fun k => (u₁s k, u₂s k))
  have hconv_u₁ : Tendsto (u₁s ∘ φ) atTop (𝓝 u₁_lim) :=
    (continuous_fst.tendsto (u₁_lim, u₂_lim)).comp hconv_u12
  have hconv_u₂ : Tendsto (u₂s ∘ φ) atTop (𝓝 u₂_lim) :=
    (continuous_snd.tendsto (u₁_lim, u₂_lim)).comp hconv_u12
  have hexhaust : ∀ Λ₀ : Finset (Site d), ∀ᶠ j in atTop, Λ₀ ⊆ Λs (φ j) := by
    intro Λ₀
    filter_upwards [Filter.eventually_ge_atTop (Λ₀.sup linfNorm)] with j hj
    exact (subset_box_of_sup_linfNorm_le (hj.trans (hφ_mono.id_le j))).trans (hbox (φ j))
  have hps : ∀ j : ℕ,
      ((gibbsKernelProb β (Λs (φ j)) (bs (φ j)) : ProbabilityMeasure (Config d 3)) :
        Measure (Config d 3)) = zeroFieldGibbsKernel β (Λs (φ j)) (bs (φ j)) :=
    fun j => gibbsKernelProb_coe β (Λs (φ j)) (bs (φ j))
  have hη_gibbs : IsZeroFieldGibbsState β (η_prob : Measure (Config d 3)) :=
    isZeroFieldGibbsState_of_tendsto_kernels β
      (fun j => Λs (φ j)) (fun j => bs (φ j)) hexhaust
      ((fun k => gibbsKernelProb β (Λs k) (bs k)) ∘ φ) hps η_prob hconv_p
  have hTB₁ : TransverseBound β (η_prob : Measure (Config d 3)) u₁_lim :=
    transverseBound_of_tendsto_hemisphere (Or.inr rfl) hβ.le
      (fun j => Λs (φ j)) (fun j => bs (φ j)) hexhaust
      ((fun k => gibbsKernelProb β (Λs k) (bs k)) ∘ φ) hps
      (u₁s ∘ φ) u₁_lim (fun j => hu₁ (φ j)) η_prob hconv_p hconv_u₁
  have hTB₂ : TransverseBound β (η_prob : Measure (Config d 3)) u₂_lim :=
    transverseBound_of_tendsto_hemisphere (Or.inr rfl) hβ.le
      (fun j => Λs (φ j)) (fun j => bs (φ j)) hexhaust
      ((fun k => gibbsKernelProb β (Λs k) (bs k)) ∘ φ) hps
      (u₂s ∘ φ) u₂_lim (fun j => hu₂ (φ j)) η_prob hconv_p hconv_u₂
  have hsep_lim : |spinDot u₁_lim u₂_lim| ≤ 1 - δ :=
    abs_spinDot_le_of_tendsto (u₁s ∘ φ) (u₂s ∘ φ) u₁_lim u₂_lim
      hconv_u₁ hconv_u₂ (fun j => hsep (φ j))
  have hsep_lt : |spinDot u₁_lim u₂_lim| < 1 := by linarith
  have hη_eq : (η_prob : Measure (Config d 3)) = μ :=
    hcrit (η_prob : Measure (Config d 3)) hη_gibbs
      (Or.inr ⟨rfl, u₁_lim, u₂_lim, hsep_lt, hTB₁, hTB₂⟩)
  exact contradict_cylinder_gap_of_tendsto D₀ f₀ hf₀ hε
    ((fun k => gibbsKernelProb β (Λs k) (bs k)) ∘ φ) η_prob μ hconv_p hη_eq
    (fun j => by rw [Function.comp_apply, hps j]; exact hge (φ j))

end CapsProof

/-- **Uniform Finite-Volume Cap Convergence from the Transverse Criterion**
(Section 7, `caps_of_transverse`): for `d ≥ 3`, `n ∈ {2, 3}`, `0 < β ≤ β_c`, and any stationary
zero-field Gibbs state `μ` satisfying `TransverseCriterion β μ`, finite-volume zero-field Gibbs
kernels `zeroFieldGibbsKernel β Λ b` converge uniformly on cylinder observables to `μ` across all
expanding lattice cubes `Λ ⊇ box R` and all `δ`-cap boundaries `CapBoundary δ Λ b` (`δ > 0`). -/
theorem caps_of_transverse
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (u : Spin n)
    (β : ℝ) (hβ : 0 < β) (hc : β ≤ betaC d n u)
    (μ : Measure (Config d n)) (hg : IsZeroFieldGibbsState β μ) (hs : IsStationary μ)
    (hcrit : TransverseCriterion β μ) :
    ∀ δ : ℝ, 0 < δ → UniformLocalLimit β μ (CapBoundary δ) := by
  have _ := hd
  have _ := hc
  have _ := hg
  have _ := hs
  let _ := u
  intro δ hδ
  rcases hn with rfl | rfl
  · exact CapsProof.caps_of_transverse_two hβ hcrit hδ
  · exact CapsProof.caps_of_transverse_three hβ hcrit hδ

end XYHeisenberg
