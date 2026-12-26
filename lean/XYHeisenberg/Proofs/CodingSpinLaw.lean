-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Defs.Later
public import XYHeisenberg.Proofs.CodingFKG

@[expose] public section

/-!
# Single-Site Spin Factorizations and Uniform `[0, 1]^2 → Spin n` Sampling

Provides public single-site spin parameterizations and measure factorizations for `XYHeisenberg.Proofs.Coding*`:
1. Quadrant parameterization `circleSpinFromQuad` of `uniformSpin 2` over `(u01 × uniformBool) × uniformBool`
   with smooth `[0, 1]` amplitude `phi2Clamp t = sin((π / 2) * clamp01 t)`.
2. Archimedes hat-box cylindrical parameterization `sphereSpinFromSpin2` of `uniformSpin 3` over
   `(u01 × uniformBool) × uniformSpin 2` with `[0, 1]` amplitude `clamp01 r`.
3. The samplers `spinFromUnitPair2` and `spinFromUnitPair3` push `u01.prod u01` to `uniformSpin n` for `n ∈ {2, 3}`,
   used by the Stage 4 single-site Gibbs rejection sampler.
-/

noncomputable section

open MeasureTheory Filter Topology Classical Set
open scoped ENNReal Pointwise

namespace XYHeisenberg

namespace CodingSpinLaw

open CodingFKG

/-! ### Standard Basis Spins and Basic Inner-Product Helpers -/

lemma norm_euclideanSingle_one {n : ℕ} (a : Fin n) :
    ‖EuclideanSpace.single a (1 : ℝ)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single a (1 : ℝ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Pi.single_apply]
  nlinarith [norm_nonneg (EuclideanSpace.single a (1 : ℝ))]

def stdBasisSpin {n : ℕ} (a : Fin n) : Spin n :=
  ⟨EuclideanSpace.single a (1 : ℝ), mem_sphere_zero_iff_norm.mpr (norm_euclideanSingle_one a)⟩

lemma spinDot_stdBasisSpin {n : ℕ} (a : Fin n) (s : Spin n) :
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

lemma continuous_spinDot_pair {n : ℕ} :
    Continuous (fun p : Spin n × Spin n => spinDot p.1 p.2) :=
  continuous_inner.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))

lemma abs_spinDot_le_one {n : ℕ} (s t : Spin n) : |spinDot s t| ≤ 1 := by
  have hs : ‖(s : Vec n)‖ = 1 := mem_sphere_zero_iff_norm.mp s.2
  have ht : ‖(t : Vec n)‖ = 1 := mem_sphere_zero_iff_norm.mp t.2
  calc |spinDot s t|
      ≤ ‖(s : Vec n)‖ * ‖(t : Vec n)‖ := abs_real_inner_le_norm (s : Vec n) (t : Vec n)
    _ = 1 := by rw [hs, ht, mul_one]

private lemma isProb_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

lemma prod_map_right {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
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

lemma prod_map_prod {α₁ α₂ β₁ β₂ : Type*}
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β₁] [MeasurableSpace β₂]
    (μ₁ : Measure α₁) (μ₂ : Measure α₂) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {f₁ : α₁ → β₁} {f₂ : α₂ → β₂} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    (μ₁.map f₁).prod (μ₂.map f₂) = (μ₁.prod μ₂).map (fun p => (f₁ p.1, f₂ p.2)) := by
  haveI : IsProbabilityMeasure (μ₁.map f₁) := isProb_map hf₁
  haveI : IsProbabilityMeasure (μ₂.map f₂) := isProb_map hf₂
  apply Measure.prod_eq
  intro s t hs ht
  have hfm : Measurable (fun p : α₁ × α₂ => (f₁ p.1, f₂ p.2)) :=
    (hf₁.comp measurable_fst).prodMk (hf₂.comp measurable_snd)
  rw [Measure.map_apply hfm (hs.prod ht)]
  have hpre : (fun p : α₁ × α₂ => (f₁ p.1, f₂ p.2)) ⁻¹' (s ×ˢ t) = (f₁ ⁻¹' s) ×ˢ (f₂ ⁻¹' t) := by
    ext ⟨a, b⟩; simp
  rw [hpre, Measure.prod_prod, Measure.map_apply hf₁ hs, Measure.map_apply hf₂ ht]

/-! ### Uniform Boolean Measure and Circle Spin Representation -/

def uniformBool : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true

instance uniformBool_isProbabilityMeasure : IsProbabilityMeasure uniformBool := by
  refine ⟨?_⟩
  rw [uniformBool, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    smul_eq_mul, smul_eq_mul, measure_univ, measure_univ, mul_one,
    ENNReal.inv_two_add_inv_two]

lemma uniformBool_singleton (b : Bool) : uniformBool {b} = (2⁻¹ : ℝ≥0∞) := by
  rw [uniformBool, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    smul_eq_mul, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton b),
    Measure.dirac_apply' _ (measurableSet_singleton b)]
  cases b <;> simp

lemma lintegral_uniformBool (f : Bool → ℝ≥0∞) :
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

def uniformBoolPi (V : Type*) [Fintype V] : Measure (V → Bool) :=
  Measure.pi (fun _ : V => uniformBool)

instance uniformBoolPi_isProbabilityMeasure (V : Type*) [Fintype V] :
    IsProbabilityMeasure (uniformBoolPi V) := by
  unfold uniformBoolPi
  infer_instance

lemma uniformBoolPi_singleton {V : Type*} [Fintype V] (σ : V → Bool) :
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

lemma integral_uniformBoolPi {V : Type*} [Fintype V] (f : (V → Bool) → ℝ) :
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

lemma u01_ae_Ioo : ∀ᵐ t ∂u01, 0 < t ∧ t < 1 := by
  rw [ae_iff]
  have hsub : {t : ℝ | ¬ (0 < t ∧ t < 1)} ∩ Set.Icc (0 : ℝ) 1 ⊆ ({0} : Set ℝ) ∪ {1} := by
    intro t ⟨hnot, h0, h1⟩
    rcases eq_or_lt_of_le h0 with rfl | h0'
    · exact Or.inl rfl
    · rcases eq_or_lt_of_le h1 with rfl | h1'
      · exact Or.inr rfl
      · exact absurd ⟨h0', h1'⟩ hnot
  rw [u01, Measure.restrict_apply' measurableSet_Icc]
  exact measure_mono_null hsub (measure_union_null Real.volume_singleton Real.volume_singleton)

instance circleAngleLaw_isProb : IsProbabilityMeasure circleAngleLaw := by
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
  ext i; fin_cases i
  · change Real.cos θ * (x 0 + y 0) - Real.sin θ * (x 1 + y 1) =
      (Real.cos θ * x 0 - Real.sin θ * x 1) + (Real.cos θ * y 0 - Real.sin θ * y 1); ring
  · change Real.sin θ * (x 0 + y 0) + Real.cos θ * (x 1 + y 1) =
      (Real.sin θ * x 0 + Real.cos θ * x 1) + (Real.sin θ * y 0 + Real.cos θ * y 1); ring

private lemma rot2Fun_smul (θ c : ℝ) (x : Vec 2) :
    rot2Fun θ (c • x) = c • rot2Fun θ x := by
  ext i; fin_cases i
  · change Real.cos θ * (c * x 0) - Real.sin θ * (c * x 1) =
      c * (Real.cos θ * x 0 - Real.sin θ * x 1); ring
  · change Real.sin θ * (c * x 0) + Real.cos θ * (c * x 1) =
      c * (Real.sin θ * x 0 + Real.cos θ * x 1); ring

private lemma rot2Fun_comp (θ φ : ℝ) (v : Vec 2) :
    rot2Fun θ (rot2Fun φ v) = rot2Fun (θ + φ) v := by
  ext i; fin_cases i
  · change Real.cos θ * (Real.cos φ * v 0 - Real.sin φ * v 1) -
      Real.sin θ * (Real.sin φ * v 0 + Real.cos φ * v 1) =
      Real.cos (θ + φ) * v 0 - Real.sin (θ + φ) * v 1
    rw [Real.cos_add, Real.sin_add]; ring
  · change Real.sin θ * (Real.cos φ * v 0 - Real.sin φ * v 1) +
      Real.cos θ * (Real.sin φ * v 0 + Real.cos φ * v 1) =
      Real.sin (θ + φ) * v 0 + Real.cos (θ + φ) * v 1
    rw [Real.cos_add, Real.sin_add]; ring

private lemma rot2Fun_zero (v : Vec 2) : rot2Fun 0 v = v := by
  ext i; fin_cases i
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

def circleSpin (θ : ℝ) : Spin 2 :=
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
  apply Subtype.ext; ext i; fin_cases i
  · change Real.cos θ * Real.cos φ - Real.sin θ * Real.sin φ = Real.cos (θ + φ)
    rw [Real.cos_add]
  · change Real.sin θ * Real.cos φ + Real.cos θ * Real.sin φ = Real.sin (θ + φ)
    rw [Real.sin_add]

private lemma circleSpin_add_two_pi (θ : ℝ) : circleSpin (θ + 2 * Real.pi) = circleSpin θ := by
  apply Subtype.ext; ext i; fin_cases i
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

lemma continuous_circleSpin : Continuous circleSpin := by
  refine Continuous.subtype_mk ?_ _
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  by_cases hi : i.val = 0
  · simp only [hi, ↓reduceIte]; exact Real.continuous_cos
  · simp only [hi, ↓reduceIte]; exact Real.continuous_sin

theorem uniformSpin_two_eq_map_circleAngleLaw :
    uniformSpin 2 = circleAngleLaw.map circleSpin := by
  have hrot_cont : Continuous (fun p : ℝ × Spin 2 => rotateSpin (rot2 p.1) p.2) := by
    refine Continuous.subtype_mk ?_ _
    have h0 : Continuous (fun p : ℝ × Spin 2 => (p.2 : Vec 2) 0) := by
      have h : (fun p : ℝ × Spin 2 => (p.2 : Vec 2) 0) =
          fun p => spinDot (stdBasisSpin (0 : Fin 2)) p.2 := by
        ext p; exact (spinDot_stdBasisSpin 0 p.2).symm
      rw [h]; exact continuous_spinDot_pair.comp (continuous_const.prodMk continuous_snd)
    have h1 : Continuous (fun p : ℝ × Spin 2 => (p.2 : Vec 2) 1) := by
      have h : (fun p : ℝ × Spin 2 => (p.2 : Vec 2) 1) =
          fun p => spinDot (stdBasisSpin (1 : Fin 2)) p.2 := by
        ext p; exact (spinDot_stdBasisSpin 1 p.2).symm
      rw [h]; exact continuous_spinDot_pair.comp (continuous_const.prodMk continuous_snd)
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
      = ∫⁻ _θ, uniformSpin 2 A ∂circleAngleLaw := by rw [lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ θ, ∫⁻ s, A.indicator (fun _ : Spin 2 => (1 : ℝ≥0∞)) (rotateSpin (rot2 θ) s) ∂(uniformSpin 2) ∂circleAngleLaw := by
        congr 1; funext θ; exact (hconst_θ θ).symm
    _ = ∫⁻ s, ∫⁻ θ, A.indicator (fun _ : Spin 2 => (1 : ℝ≥0∞)) (rotateSpin (rot2 θ) s) ∂circleAngleLaw ∂(uniformSpin 2) :=
        lintegral_lintegral_swap hF_meas.aemeasurable
    _ = ∫⁻ _s, (circleAngleLaw.map circleSpin) A ∂(uniformSpin 2) := by
        congr 1; funext s; exact hconst_s s
    _ = (circleAngleLaw.map circleSpin) A := by rw [lintegral_const, measure_univ, mul_one]

/-! ### Quadrant & Cylindrical Parameterizations (`phi2Clamp`, `circleSpinFromQuad`, `sphereSpinFromSpin2`) -/

def phi2Clamp (t : ℝ) : ℝ := Real.sin ((Real.pi / 2) * clamp01 t)

lemma continuous_phi2Clamp : Continuous phi2Clamp :=
  Real.continuous_sin.comp (continuous_const.mul continuous_clamp01)

lemma monotone_phi2Clamp : Monotone phi2Clamp := by
  intro s t hst
  have hpi : 0 < Real.pi / 2 := by positivity
  have hs := clamp01_mem_Icc s
  have ht := clamp01_mem_Icc t
  have hle : (Real.pi / 2) * clamp01 s ≤ (Real.pi / 2) * clamp01 t :=
    mul_le_mul_of_nonneg_left (monotone_clamp01 hst) hpi.le
  exact Real.strictMonoOn_sin.monotoneOn
    ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
    ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩ hle

lemma phi2Clamp_mem_Icc (t : ℝ) : phi2Clamp t ∈ Icc (0 : ℝ) 1 := by
  have hpi : 0 < Real.pi / 2 := by positivity
  have ht := clamp01_mem_Icc t
  exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [ht.1, ht.2])
    (by nlinarith [ht.1, ht.2]), Real.sin_le_one _⟩

lemma phi2Clamp_Ioo {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    0 < phi2Clamp t ∧ phi2Clamp t < 1 := by
  have hpi : 0 < Real.pi / 2 := by positivity
  rw [phi2Clamp, clamp01_eq_of_mem ⟨h0.le, h1.le⟩]
  constructor
  · exact Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)
  · rw [← Real.sin_pi_div_two]
    exact Real.strictMonoOn_sin ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, le_rfl⟩ (by nlinarith)

lemma sqrt_one_sub_phi2Clamp_sq (t : ℝ) :
    Real.sqrt (1 - (phi2Clamp t) ^ 2) = Real.cos ((Real.pi / 2) * clamp01 t) := by
  have hpi : 0 < Real.pi / 2 := by positivity
  have ht := clamp01_mem_Icc t
  have hcos_nn : 0 ≤ Real.cos ((Real.pi / 2) * clamp01 t) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  have hsq : 1 - (phi2Clamp t) ^ 2 = Real.cos ((Real.pi / 2) * clamp01 t) ^ 2 := by
    unfold phi2Clamp
    linarith [Real.sin_sq_add_cos_sq ((Real.pi / 2) * clamp01 t)]
  rw [hsq, Real.sqrt_sq hcos_nn]

private lemma real_inner_eq_mul (a b : ℝ) : inner ℝ a b = a * b := by
  have ha : a = a • (1 : ℝ) := by simp
  have hb : b = b • (1 : ℝ) := by simp
  conv_lhs => rw [ha, hb]
  rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
  simp

lemma spinDot_two (s t : Spin 2) :
    spinDot s t = (s : Vec 2) 0 * (t : Vec 2) 0 + (s : Vec 2) 1 * (t : Vec 2) 1 := by
  unfold spinDot
  rw [PiLp.inner_apply, Fin.sum_univ_two, real_inner_eq_mul, real_inner_eq_mul]

lemma spinDot_three (s t : Spin 3) :
    spinDot s t = (s : Vec 3) 0 * (t : Vec 3) 0 + (s : Vec 3) 1 * (t : Vec 3) 1 +
      (s : Vec 3) 2 * (t : Vec 3) 2 := by
  unfold spinDot
  rw [PiLp.inner_apply, Fin.sum_univ_three, real_inner_eq_mul, real_inner_eq_mul, real_inner_eq_mul]

lemma spinDot_circleSpin (θ₁ θ₂ : ℝ) :
    spinDot (circleSpin θ₁) (circleSpin θ₂) = Real.cos (θ₁ - θ₂) := by
  rw [spinDot_two]
  change Real.cos θ₁ * Real.cos θ₂ + Real.sin θ₁ * Real.sin θ₂ = Real.cos (θ₁ - θ₂)
  rw [Real.cos_sub]

def circleSpinFromQuad (t : ℝ) (b₁ b₂ : Bool) : Spin 2 :=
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
      have hnn : 0 ≤ 1 - (phi2Clamp t) ^ 2 := by nlinarith [h01.1, h01.2]
      rw [mul_pow, mul_pow, isingSpin_sq, isingSpin_sq, one_mul, one_mul, Real.sq_sqrt hnn]
      ring
    nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin 2) ℝ).symm
      (fun i : Fin 2 => if i.val = 0 then isingSpin b₁ * phi2Clamp t
                        else isingSpin b₂ * Real.sqrt (1 - (phi2Clamp t) ^ 2)))]⟩

lemma continuous_circleSpinFromQuad :
    Continuous (fun p : (ℝ × Bool) × Bool => circleSpinFromQuad p.1.1 p.1.2 p.2) := by
  have hising : Continuous isingSpin := continuous_of_discreteTopology
  refine Continuous.subtype_mk ?_ _
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  by_cases hi : i.val = 0
  · simp only [hi, ↓reduceIte]
    exact (hising.comp (continuous_snd.comp continuous_fst)).mul
      (continuous_phi2Clamp.comp (continuous_fst.comp continuous_fst))
  · simp only [hi, ↓reduceIte]
    exact (hising.comp continuous_snd).mul
      (Real.continuous_sqrt.comp
        (continuous_const.sub ((continuous_phi2Clamp.comp (continuous_fst.comp continuous_fst)).pow 2)))

lemma spinDot_circleSpinFromQuad (t₁ t₂ : ℝ) (b₁₁ b₁₂ b₂₁ b₂₂ : Bool) :
    spinDot (circleSpinFromQuad t₁ b₁₁ b₁₂) (circleSpinFromQuad t₂ b₂₁ b₂₂) =
      (isingSpin b₁₁ * isingSpin b₂₁) * (phi2Clamp t₁ * phi2Clamp t₂) +
      (isingSpin b₁₂ * isingSpin b₂₂) *
        (Real.sqrt (1 - (phi2Clamp t₁) ^ 2) * Real.sqrt (1 - (phi2Clamp t₂) ^ 2)) := by
  rw [spinDot_two]
  change (isingSpin b₁₁ * phi2Clamp t₁) * (isingSpin b₂₁ * phi2Clamp t₂) +
    (isingSpin b₁₂ * Real.sqrt (1 - (phi2Clamp t₁) ^ 2)) *
      (isingSpin b₂₂ * Real.sqrt (1 - (phi2Clamp t₂) ^ 2)) = _
  ring

def sphereSpinFromSpin2 (r : ℝ) (b : Bool) (w : Spin 2) : Spin 3 :=
  ⟨(EuclideanSpace.equiv (Fin 3) ℝ).symm
    (fun i => if i.val = 0 then isingSpin b * clamp01 r
              else if i.val = 1 then Real.sqrt (1 - (clamp01 r) ^ 2) * (w : Vec 2) 0
              else Real.sqrt (1 - (clamp01 r) ^ 2) * (w : Vec 2) 1), by
    rw [mem_sphere_zero_iff_norm]
    have hw : ((w : Vec 2) 0) ^ 2 + ((w : Vec 2) 1) ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq (w : Vec 2)
      rw [mem_sphere_zero_iff_norm.mp w.2, one_pow, Fin.sum_univ_two] at h
      simpa [Real.norm_eq_abs, sq_abs] using h.symm
    have hsq : ‖(EuclideanSpace.equiv (Fin 3) ℝ).symm
        (fun i : Fin 3 => if i.val = 0 then isingSpin b * clamp01 r
                          else if i.val = 1 then Real.sqrt (1 - (clamp01 r) ^ 2) * (w : Vec 2) 0
                          else Real.sqrt (1 - (clamp01 r) ^ 2) * (w : Vec 2) 1)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      change (isingSpin b * clamp01 r) ^ 2 +
        (Real.sqrt (1 - (clamp01 r) ^ 2) * (w : Vec 2) 0) ^ 2 +
        (Real.sqrt (1 - (clamp01 r) ^ 2) * (w : Vec 2) 1) ^ 2 = 1
      have h01 := clamp01_mem_Icc r
      have hnn : 0 ≤ 1 - (clamp01 r) ^ 2 := by nlinarith [h01.1, h01.2]
      rw [mul_pow, mul_pow, mul_pow, isingSpin_sq, one_mul, Real.sq_sqrt hnn]
      calc (clamp01 r) ^ 2 + (1 - (clamp01 r) ^ 2) * ((w : Vec 2) 0) ^ 2 +
            (1 - (clamp01 r) ^ 2) * ((w : Vec 2) 1) ^ 2
          = (clamp01 r) ^ 2 + (1 - (clamp01 r) ^ 2) * (((w : Vec 2) 0) ^ 2 + ((w : Vec 2) 1) ^ 2) := by ring
        _ = 1 := by rw [hw]; ring
    nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin 3) ℝ).symm
      (fun i : Fin 3 => if i.val = 0 then isingSpin b * clamp01 r
                        else if i.val = 1 then Real.sqrt (1 - (clamp01 r) ^ 2) * (w : Vec 2) 0
                        else Real.sqrt (1 - (clamp01 r) ^ 2) * (w : Vec 2) 1))]⟩

lemma continuous_sphereSpinFromSpin2 :
    Continuous (fun p : (ℝ × Bool) × Spin 2 => sphereSpinFromSpin2 p.1.1 p.1.2 p.2) := by
  have hising : Continuous isingSpin := continuous_of_discreteTopology
  have hw0 : Continuous (fun p : (ℝ × Bool) × Spin 2 => (p.2 : Vec 2) 0) := by
    have h : (fun p : (ℝ × Bool) × Spin 2 => (p.2 : Vec 2) 0) =
        fun p => spinDot (stdBasisSpin (0 : Fin 2)) p.2 := by
      ext p; exact (spinDot_stdBasisSpin 0 p.2).symm
    rw [h]; exact continuous_spinDot_pair.comp (continuous_const.prodMk continuous_snd)
  have hw1 : Continuous (fun p : (ℝ × Bool) × Spin 2 => (p.2 : Vec 2) 1) := by
    have h : (fun p : (ℝ × Bool) × Spin 2 => (p.2 : Vec 2) 1) =
        fun p => spinDot (stdBasisSpin (1 : Fin 2)) p.2 := by
      ext p; exact (spinDot_stdBasisSpin 1 p.2).symm
    rw [h]; exact continuous_spinDot_pair.comp (continuous_const.prodMk continuous_snd)
  refine Continuous.subtype_mk ?_ _
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  by_cases hi0 : i.val = 0
  · simp only [hi0, ↓reduceIte]
    exact (hising.comp (continuous_snd.comp continuous_fst)).mul
      (continuous_clamp01.comp (continuous_fst.comp continuous_fst))
  · by_cases hi1 : i.val = 1
    · simp only [hi0, hi1, ↓reduceIte]
      exact (Real.continuous_sqrt.comp
        (continuous_const.sub ((continuous_clamp01.comp (continuous_fst.comp continuous_fst)).pow 2))).mul hw0
    · simp only [hi0, hi1, ↓reduceIte]
      exact (Real.continuous_sqrt.comp
        (continuous_const.sub ((continuous_clamp01.comp (continuous_fst.comp continuous_fst)).pow 2))).mul hw1

lemma spinDot_sphereSpinFromSpin2 (r₁ r₂ : ℝ) (b₁ b₂ : Bool) (w₁ w₂ : Spin 2) :
    spinDot (sphereSpinFromSpin2 r₁ b₁ w₁) (sphereSpinFromSpin2 r₂ b₂ w₂) =
      (isingSpin b₁ * isingSpin b₂) * (clamp01 r₁ * clamp01 r₂) +
      (Real.sqrt (1 - (clamp01 r₁) ^ 2) * Real.sqrt (1 - (clamp01 r₂) ^ 2)) * spinDot w₁ w₂ := by
  rw [spinDot_three, spinDot_two]
  change (isingSpin b₁ * clamp01 r₁) * (isingSpin b₂ * clamp01 r₂) +
    (Real.sqrt (1 - (clamp01 r₁) ^ 2) * (w₁ : Vec 2) 0) *
      (Real.sqrt (1 - (clamp01 r₂) ^ 2) * (w₂ : Vec 2) 0) +
    (Real.sqrt (1 - (clamp01 r₁) ^ 2) * (w₁ : Vec 2) 1) *
      (Real.sqrt (1 - (clamp01 r₂) ^ 2) * (w₂ : Vec 2) 1) = _
  ring

private lemma lintegral_Ioo_affine (g : ℝ → ℝ≥0∞) (hg : Measurable g) (c s : ℝ) (hs : s ≠ 0) :
    ∫⁻ θ in (fun t : ℝ => c + s * t) '' Set.Ioo (0 : ℝ) 1, g θ ∂volume =
      ENNReal.ofReal |s| * ∫⁻ t, g (c + s * t) ∂u01 := by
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
  rw [u01, Measure.restrict_congr_set Ioo_ae_eq_Icc]

theorem uniformSpin_two_eq_map_quad :
    uniformSpin 2 =
      ((u01.prod uniformBool).prod uniformBool).map
        (fun p => circleSpinFromQuad p.1.1 p.1.2 p.2) := by
  set p : ℝ := Real.pi / 2
  have hpi : 0 < Real.pi := Real.pi_pos
  have hp : 0 < p := by positivity
  have hp0 : p ≠ 0 := ne_of_gt hp
  have hnp0 : -p ≠ 0 := neg_ne_zero.mpr hp0
  have himg1 : (fun t : ℝ => p + (-p) * t) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 p := by
    ext x; simp only [Set.mem_image, Set.mem_Ioo]
    constructor
    · rintro ⟨t, ⟨h0, h1⟩, rfl⟩; exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨h0, h1⟩
      refine ⟨(p - x) / p, ⟨div_pos (by linarith) hp, (div_lt_one hp).mpr (by linarith)⟩, ?_⟩
      field_simp; ring
  have himg2 : (fun t : ℝ => p + p * t) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo p Real.pi := by
    ext x; simp only [Set.mem_image, Set.mem_Ioo]
    constructor
    · rintro ⟨t, ⟨h0, h1⟩, rfl⟩; exact ⟨by nlinarith, by simp only [p]; nlinarith [hpi]⟩
    · rintro ⟨h0, h1⟩
      refine ⟨(x - p) / p, ⟨div_pos (by linarith) hp, (div_lt_one hp).mpr (by simp only [p] at *; linarith)⟩, ?_⟩
      field_simp; ring
  have himg3 : (fun t : ℝ => 3 * p + (-p) * t) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo Real.pi (3 * p) := by
    ext x; simp only [Set.mem_image, Set.mem_Ioo]
    constructor
    · rintro ⟨t, ⟨h0, h1⟩, rfl⟩; exact ⟨by simp only [p]; nlinarith [hpi], by nlinarith⟩
    · rintro ⟨h0, h1⟩
      refine ⟨(3 * p - x) / p, ⟨div_pos (by linarith) hp, (div_lt_one hp).mpr (by simp only [p] at *; linarith)⟩, ?_⟩
      field_simp; ring
  have himg4 : (fun t : ℝ => 3 * p + p * t) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (3 * p) (2 * Real.pi) := by
    ext x; simp only [Set.mem_image, Set.mem_Ioo]
    constructor
    · rintro ⟨t, ⟨h0, h1⟩, rfl⟩; exact ⟨by nlinarith, by simp only [p]; nlinarith [hpi]⟩
    · rintro ⟨h0, h1⟩
      refine ⟨(x - 3 * p) / p, ⟨div_pos (by linarith) hp, (div_lt_one hp).mpr (by simp only [p] at *; linarith)⟩, ?_⟩
      field_simp; ring
  have hq_tt : ∀ t ∈ Set.Icc (0 : ℝ) 1, circleSpin (p + (-p) * t) = circleSpinFromQuad t true true := by
    intro t ht; apply Subtype.ext; ext i; fin_cases i
    · change Real.cos (p + (-p) * t) = isingSpin true * phi2Clamp t
      rw [show p + (-p) * t = Real.pi / 2 - p * t by simp only [p]; ring,
        Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp [isingSpin, phi2Clamp, clamp01_eq_of_mem ht, p]
    · change Real.sin (p + (-p) * t) = isingSpin true * Real.sqrt (1 - (phi2Clamp t) ^ 2)
      rw [sqrt_one_sub_phi2Clamp_sq, show p + (-p) * t = Real.pi / 2 - p * t by simp only [p]; ring,
        Real.sin_sub, Real.sin_pi_div_two, Real.cos_pi_div_two]
      simp [isingSpin, clamp01_eq_of_mem ht, p]
  have hq_ft : ∀ t ∈ Set.Icc (0 : ℝ) 1, circleSpin (p + p * t) = circleSpinFromQuad t false true := by
    intro t ht; apply Subtype.ext; ext i; fin_cases i
    · change Real.cos (p + p * t) = isingSpin false * phi2Clamp t
      rw [show p + p * t = Real.pi / 2 + p * t by rfl,
        Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp [isingSpin, phi2Clamp, clamp01_eq_of_mem ht, p]
    · change Real.sin (p + p * t) = isingSpin true * Real.sqrt (1 - (phi2Clamp t) ^ 2)
      rw [sqrt_one_sub_phi2Clamp_sq, show p + p * t = Real.pi / 2 + p * t by rfl,
        Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]
      simp [isingSpin, clamp01_eq_of_mem ht, p]
  have hq_ff : ∀ t ∈ Set.Icc (0 : ℝ) 1, circleSpin (3 * p + (-p) * t) = circleSpinFromQuad t false false := by
    intro t ht; apply Subtype.ext; ext i; fin_cases i
    · change Real.cos (3 * p + (-p) * t) = isingSpin false * phi2Clamp t
      rw [show 3 * p + (-p) * t = (Real.pi / 2 - p * t) + Real.pi by simp only [p]; ring,
        Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp [isingSpin, phi2Clamp, clamp01_eq_of_mem ht, p]
    · change Real.sin (3 * p + (-p) * t) = isingSpin false * Real.sqrt (1 - (phi2Clamp t) ^ 2)
      rw [sqrt_one_sub_phi2Clamp_sq,
        show 3 * p + (-p) * t = (Real.pi / 2 - p * t) + Real.pi by simp only [p]; ring,
        Real.sin_add, Real.cos_pi, Real.sin_pi, Real.sin_sub, Real.sin_pi_div_two, Real.cos_pi_div_two]
      simp [isingSpin, clamp01_eq_of_mem ht, p]
  have hq_tf : ∀ t ∈ Set.Icc (0 : ℝ) 1, circleSpin (3 * p + p * t) = circleSpinFromQuad t true false := by
    intro t ht; apply Subtype.ext; ext i; fin_cases i
    · change Real.cos (3 * p + p * t) = isingSpin true * phi2Clamp t
      rw [show 3 * p + p * t = (Real.pi / 2 + p * t) + Real.pi by simp only [p]; ring,
        Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp [isingSpin, phi2Clamp, clamp01_eq_of_mem ht, p]
    · change Real.sin (3 * p + p * t) = isingSpin false * Real.sqrt (1 - (phi2Clamp t) ^ 2)
      rw [sqrt_one_sub_phi2Clamp_sq,
        show 3 * p + p * t = (Real.pi / 2 + p * t) + Real.pi by simp only [p]; ring,
        Real.sin_add, Real.cos_pi, Real.sin_pi, Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]
      simp [isingSpin, clamp01_eq_of_mem ht, p]
  let I₁ : Set ℝ := Set.Ioo 0 p
  let I₂ : Set ℝ := Set.Ioo p Real.pi
  let I₃ : Set ℝ := Set.Ioo Real.pi (3 * p)
  let I₄ : Set ℝ := Set.Ioo (3 * p) (2 * Real.pi)
  let U : Set ℝ := ((I₁ ∪ I₂) ∪ I₃) ∪ I₄
  have hdisj12 : Disjoint I₁ I₂ := Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.2, h2.1]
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
      ∫⁻ t, g (f t) ∂u01 = ∫⁻ t, F ((t, b₁), b₂) ∂u01 := by
    intro f b₁ b₂ hf
    rw [u01, ← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc]
    congr 1; funext t
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · simp only [Set.indicator, ht, ↓reduceIte, g, F, Set.mem_preimage, hf t ht]
    · simp only [Set.indicator, ht, ↓reduceIte]
  have hL : (circleAngleLaw.map circleSpin) A =
      (2⁻¹ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) *
        (((∫⁻ t, F ((t, true), true) ∂u01 + ∫⁻ t, F ((t, false), true) ∂u01) +
          ∫⁻ t, F ((t, false), false) ∂u01) + ∫⁻ t, F ((t, true), false) ∂u01) := by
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
  have hR : (((u01.prod uniformBool).prod uniformBool).map
      (fun q => circleSpinFromQuad q.1.1 q.1.2 q.2)) A =
      (2⁻¹ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) *
        (((∫⁻ t, F ((t, true), true) ∂u01 + ∫⁻ t, F ((t, false), true) ∂u01) +
          ∫⁻ t, F ((t, false), false) ∂u01) + ∫⁻ t, F ((t, true), false) ∂u01) := by
    rw [Measure.map_apply continuous_circleSpinFromQuad.measurable hA,
      ← one_mul (((u01.prod uniformBool).prod uniformBool) _),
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
    have h1 : Measurable (fun t : ℝ => F ((t, false), false)) := hF_f.comp (measurable_id.prodMk measurable_const)
    have h2 : Measurable (fun t : ℝ => F ((t, false), true)) := hF_t.comp (measurable_id.prodMk measurable_const)
    have h3 : Measurable (fun t : ℝ => F ((t, true), false)) := hF_f.comp (measurable_id.prodMk measurable_const)
    have h4 : Measurable (fun t : ℝ => F ((t, true), true)) := hF_t.comp (measurable_id.prodMk measurable_const)
    have h1m : Measurable (fun t : ℝ => (2⁻¹ : ℝ≥0∞) * F ((t, false), false)) := measurable_const.mul h1
    have h3m : Measurable (fun t : ℝ => (2⁻¹ : ℝ≥0∞) * F ((t, true), false)) := measurable_const.mul h3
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

/-! ### Archimedes Hat-Box Theorem (`uniformSpin 3`) -/

private lemma lintegral_mul_left_real (g : ℝ → ℝ≥0∞) (hg : Measurable g) {r : ℝ} (hr : 0 < r) :
    ∫⁻ y, g y ∂volume = ENNReal.ofReal r * ∫⁻ x, g (r * x) ∂volume := by
  have hderiv : ∀ x ∈ (Set.univ : Set ℝ), HasDerivWithinAt (fun x : ℝ => r * x) r Set.univ x :=
    fun x _ => by simpa using (hasDerivAt_id x).const_mul r
  have hinj : Set.InjOn (fun x : ℝ => r * x) Set.univ :=
    fun x _ y _ hxy => mul_left_cancel₀ hr.ne' hxy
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
    intro q; ext i; fin_cases i
    · change e2.symm (a, e1.symm (b, q)) 0 = a; simp [e2]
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
    rw [lintegral_fin2_eq_iterated _ hh_sc, lintegral_fin2_eq_iterated h hh_m]
    have hpair : Measurable (fun p : ℝ × ℝ => h (fun i : Fin 2 => r⁻¹ * (if i = 0 then p.1 else p.2))) :=
      hh_m.comp (measurable_pi_iff.mpr fun i => by
        by_cases hi : i = 0
        · simp only [hi, ↓reduceIte]; exact measurable_const.mul measurable_fst
        · simp only [hi, ↓reduceIte]; exact measurable_const.mul measurable_snd)
    rw [lintegral_mul_left_real _ hpair.lintegral_prod_right' hr]
    have hinner : ∀ a : ℝ,
        ∫⁻ b : ℝ, h (fun i : Fin 2 => r⁻¹ * (if i = 0 then r * a else b)) ∂volume =
          ENNReal.ofReal r * ∫⁻ b : ℝ, h (fun i : Fin 2 => if i = 0 then a else b) ∂volume := by
      intro a
      have hba : Measurable (fun b : ℝ =>
          h (fun i : Fin 2 => r⁻¹ * (if i = 0 then r * a else b))) :=
        hpair.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_mul_left_real _ hba hr]
      congr 1; congr 1; funext b; congr 1; ext i; fin_cases i <;> simp [inv_mul_cancel_left₀ hr.ne']
    simp_rw [hinner]
    have hpair0 : Measurable (fun p : ℝ × ℝ => h (fun i : Fin 2 => if i = 0 then p.1 else p.2)) :=
      hh_m.comp (measurable_pi_iff.mpr fun i => by
        by_cases hi : i = 0
        · simp only [hi, ↓reduceIte]; exact measurable_fst
        · simp only [hi, ↓reduceIte]; exact measurable_snd)
    rw [lintegral_const_mul _ hpair0.lintegral_prod_right', ← mul_assoc, ← ENNReal.ofReal_mul hr.le, ← sq]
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
      funext y; by_cases hy : y = 0 <;> simp [Set.piecewise, normSpin2, hy]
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
  congr 1; field_simp [hr.ne']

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
    ext y; simp only [S, Set.mem_setOf_eq, Set.mem_smul, Set.mem_Ioo, Set.mem_image]
    constructor
    · rintro ⟨hy, hlt, hmem⟩
      refine ⟨‖y‖, ⟨norm_pos_iff.mpr hy, hlt⟩, (normSpin2 y : Vec 2), ⟨normSpin2 y, hmem, rfl⟩, ?_⟩
      simp only [normSpin2, hy, ↓reduceDIte, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy), one_smul]
    · rintro ⟨t, ⟨ht0, ht1⟩, _, ⟨w, hwB, rfl⟩, rfl⟩
      have hwn : ‖(w : Vec 2)‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
      have hnorm : ‖t • (w : Vec 2)‖ = t := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0, hwn, mul_one]
      have hne : t • (w : Vec 2) ≠ 0 := by intro h0; rw [h0, norm_zero] at hnorm; linarith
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
        intro _ hlt; exact absurd hlt (not_lt_of_ge (norm_nonneg y))
      simp [hempty]
    · have hpre : S r = (fun y : Vec 2 => r⁻¹ • y) ⁻¹' S 1 := by
        ext y; simp only [S, Set.mem_preimage, Set.mem_setOf_eq]
        constructor
        · rintro ⟨hy, hlt, hmem⟩
          refine ⟨smul_ne_zero (inv_ne_zero hrpos.ne') hy, ?_, ?_⟩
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
        have hv_le : ∀ ε : ℝ, 0 < ε → v ≤ ((r + ε) ^ 2 / 2) * s := by
          intro ε hε
          have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hσ_nt) (hhi_eps ε hε)
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
          exact h1
        by_contra hlt
        change ¬ (v ≤ (r ^ 2 / 2) * s) at hlt; push_neg at hlt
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
      ext y; simp only [S, S_le, Set.mem_diff, Set.mem_setOf_eq]
      constructor
      · rintro ⟨hy, h1, h2, hm⟩; exact ⟨⟨hy, h2, hm⟩, fun ⟨_, hle, _⟩ => not_lt_of_ge hle h1⟩
      · rintro ⟨⟨hy, h2, hm⟩, hnot⟩
        refine ⟨hy, ?_, h2, hm⟩
        by_contra hle; push_neg at hle; exact hnot ⟨hy, hle, hm⟩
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
    rw [h]; exact continuous_spinDot_pair.comp (continuous_const.prodMk continuous_id)
  have h2 : Continuous (fun s : Spin 3 => (s : Vec 3) 2) := by
    have h : (fun s : Spin 3 => (s : Vec 3) 2) = fun s => spinDot (stdBasisSpin (2 : Fin 3)) s := by
      ext s; exact (spinDot_stdBasisSpin 2 s).symm
    rw [h]; exact continuous_spinDot_pair.comp (continuous_const.prodMk continuous_id)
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
    funext v; refine Prod.ext rfl ?_
    ext i; fin_cases i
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
    rw [h]; exact (continuous_spinDot_pair.comp (continuous_const.prodMk continuous_id)).measurable
  have h2 : MeasurableSet {s : Spin 3 | normSpin2 (proj2Vec s) ∈ B} :=
    (measurable_normSpin2.comp continuous_proj2Vec.measurable) hB
  cases sgn
  · exact ((measurableSet_lt measurable_const hs0).inter (measurableSet_lt hs0 measurable_const)).inter h2
  · exact ((measurableSet_lt measurable_const hs0).inter (measurableSet_lt hs0 measurable_const)).inter h2

private lemma toSphere_three_bandSet_true {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1)
    {B : Set (Spin 2)} (hB : MeasurableSet B) :
    (volume : Measure (Vec 3)).toSphere (bandSet true b B) =
      ENNReal.ofReal b * (volume : Measure (Vec 2)).toSphere B := by
  let C : Set (ℝ × Vec 2) :=
    {p : ℝ × Vec 2 | 0 < p.1 ∧ p.1 < b ∧ p.2 ≠ 0 ∧
      p.1 * Real.sqrt (1 - b ^ 2) / b < ‖p.2‖ ∧
      ‖p.2‖ < Real.sqrt (1 - p.1 ^ 2) ∧ normSpin2 p.2 ∈ B}
  have hC_m : MeasurableSet C := by
    have h1 : MeasurableSet {p : ℝ × Vec 2 | 0 < p.1} := measurableSet_lt measurable_const measurable_fst
    have h2 : MeasurableSet {p : ℝ × Vec 2 | p.1 < b} := measurableSet_lt measurable_fst measurable_const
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
    simp only [C, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_smul, Set.mem_Ioo, Set.mem_image, split3Fun]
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
      have hproj : proj2Vec s = ‖v‖⁻¹ • y := by ext i; fin_cases i <;> rfl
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
        ext i; fin_cases i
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
              ‖y‖ < Real.sqrt (1 - z ^ 2) ∧ normSpin2 y ∈ B} := by ext y; simp [C, hz.1, hz.2]
        rw [hset, volume_annulus_vec2 hB hr1_nn hr12]
        congr 2
        rw [Real.sq_sqrt h1z, div_pow, mul_pow, Real.sq_sqrt h1b]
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
    congr 1
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hint1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 b := intervalIntegrable_const
    have hint2 : IntervalIntegrable (fun z : ℝ => z ^ 2 / b ^ 2) volume 0 b :=
      ((continuous_pow 2).intervalIntegrable (μ := volume) 0 b).div_const (b ^ 2)
    have hint : IntervalIntegrable (fun z : ℝ => (1 - z ^ 2 / b ^ 2) / 2) volume 0 b :=
      (hint1.sub hint2).div_const 2
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 b)] fun z : ℝ => (1 - z ^ 2 / b ^ 2) / 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      have hsq : z ^ 2 ≤ b ^ 2 := by nlinarith [hz.1, hz.2]
      have hdiv : z ^ 2 / b ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hb0)).mpr hsq
      change 0 ≤ (1 - z ^ 2 / b ^ 2) / 2; linarith
    rw [← ofReal_integral_eq_lintegral_ofReal hint.1 hnn, ← intervalIntegral.integral_of_le hb0.le,
      intervalIntegral.integral_div, intervalIntegral.integral_sub hint1 hint2,
      intervalIntegral.integral_const, intervalIntegral.integral_div, integral_pow]
    simp only [smul_eq_mul, sub_zero, zero_pow (by decide : 2 + 1 ≠ 0), Nat.cast_ofNat]
    congr 1; field_simp [hb0.ne']; ring
  have hdim3 : Module.finrank ℝ (Vec 3) = 3 := finrank_euclideanSpace_fin
  rw [(volume : Measure (Vec 3)).toSphere_apply' (measurableSet_bandSet true b hB),
    hdim3, hvol_cone, ← mul_assoc]
  congr 1
  have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
  rw [Nat.cast_ofNat, h3, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

theorem uniformSpin_three_eq_map_spin2 :
    uniformSpin 3 =
      ((u01.prod uniformBool).prod (uniformSpin 2)).map
        (fun p => sphereSpinFromSpin2 p.1.1 p.1.2 p.2) := by
  let U₀ : Set (Spin 3) := {s : Spin 3 | (s : Vec 3) 0 ≠ 0 ∧ |(s : Vec 3) 0| < 1}
  have hs0_m : Measurable (fun s : Spin 3 => (s : Vec 3) 0) := by
    have h : (fun s : Spin 3 => (s : Vec 3) 0) = fun s => spinDot (stdBasisSpin (0 : Fin 3)) s := by
      ext s; exact (spinDot_stdBasisSpin 0 s).symm
    rw [h]; exact (continuous_spinDot_pair.comp (continuous_const.prodMk continuous_id)).measurable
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
      rintro v ⟨ρ, ⟨_, _⟩, _, ⟨s, hs, rfl⟩, rfl⟩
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
    have hZ0 : ((volume : Measure ℝ).prod (volume : Measure (Vec 2))) Z = 0 :=
      measure_union_null
        (by rw [Measure.prod_prod, Real.volume_singleton, zero_mul])
        (by rw [Measure.prod_prod, measure_singleton (0 : Vec 2), mul_zero])
    have hvol0 : (volume : Measure (Vec 3)) (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' U₀ᶜ)) = 0 := by
      refine measure_mono_null hsub ?_
      rw [measurePreserving_split3Fun.measure_preimage hZ_m.nullMeasurableSet, hZ0]
    rw [hvol0, mul_zero]
  have huniform3_U₀c : uniformSpin 3 U₀ᶜ = 0 := by simp [uniformSpin, htoSphere3_U₀c]
  have hband_flip : ∀ (b : ℝ) {B : Set (Spin 2)} (_ : MeasurableSet B),
      uniformSpin 3 (bandSet false b B) = uniformSpin 3 (bandSet true b B) := by
    intro b B hB
    have hpre : rotateSpin flip0Iso ⁻¹' bandSet true b B = bandSet false b B := by
      ext s
      have h0 : (rotateSpin flip0Iso s : Vec 3) 0 = -(s : Vec 3) 0 := rfl
      have hp : proj2Vec (rotateSpin flip0Iso s) = proj2Vec s := by ext i; fin_cases i <;> rfl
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
      simp only [uniformSpin, Measure.smul_apply, smul_eq_mul]; ac_rfl
    · rw [uniformSpin, Measure.smul_apply, smul_eq_mul, htoSphere_univ,
        toSphere_three_bandSet_true hb0 hb1 hB,
        ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      simp only [uniformSpin, Measure.smul_apply, smul_eq_mul]; ac_rfl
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
    intro s ⟨_, habs⟩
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
      intro h0; rw [h0, norm_zero] at hproj_norm; linarith [Real.sqrt_pos.mpr hq_pos]
    have hcl : clamp01 |(s : Vec 3) 0| = |(s : Vec 3) 0| :=
      clamp01_eq_of_mem ⟨abs_nonneg _, habs.le⟩
    apply Subtype.ext; ext i; fin_cases i
    · change isingSpin (decide (0 ≤ (s : Vec 3) 0)) * clamp01 |(s : Vec 3) 0| = (s : Vec 3) 0
      rw [hcl]
      by_cases hs : 0 ≤ (s : Vec 3) 0
      · simp [isingSpin, hs, abs_of_nonneg hs]
      · simp [isingSpin, hs, abs_of_neg (not_le.mp hs)]
    · change Real.sqrt (1 - (clamp01 |(s : Vec 3) 0|) ^ 2) * (normSpin2 (proj2Vec s) : Vec 2) 0 = (s : Vec 3) 1
      rw [hcl, sq_abs]; simp only [normSpin2, hproj_ne, ↓reduceDIte, hproj_norm]
      change Real.sqrt (1 - ((s : Vec 3) 0) ^ 2) *
        ((Real.sqrt (1 - ((s : Vec 3) 0) ^ 2))⁻¹ * (s : Vec 3) 1) = (s : Vec 3) 1
      rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hq_pos).ne', one_mul]
    · change Real.sqrt (1 - (clamp01 |(s : Vec 3) 0|) ^ 2) * (normSpin2 (proj2Vec s) : Vec 2) 1 = (s : Vec 3) 2
      rw [hcl, sq_abs]; simp only [normSpin2, hproj_ne, ↓reduceDIte, hproj_norm]
      change Real.sqrt (1 - ((s : Vec 3) 0) ^ 2) *
        ((Real.sqrt (1 - ((s : Vec 3) 0) ^ 2))⁻¹ * (s : Vec 3) 2) = (s : Vec 3) 2
      rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hq_pos).ne', one_mul]
  let M₁ : Measure ((ℝ × Bool) × Spin 2) := (uniformSpin 3).map unfoldSpin3
  let M₂ : Measure ((ℝ × Bool) × Spin 2) := (u01.prod uniformBool).prod (uniformSpin 2)
  haveI : IsProbabilityMeasure M₁ := isProb_map hunfold_m
  have hM_eq : M₁ = M₂ := by
    symm; apply Measure.prod_eq; intro E B hE hB
    have hE_split : E = ({r : ℝ | (r, true) ∈ E} ×ˢ ({true} : Set Bool)) ∪
        ({r : ℝ | (r, false) ∈ E} ×ˢ ({false} : Set Bool)) := by
      ext ⟨r, b⟩; cases b <;> simp
    have hE_disj : Disjoint ({r : ℝ | (r, true) ∈ E} ×ˢ ({true} : Set Bool))
        ({r : ℝ | (r, false) ∈ E} ×ˢ ({false} : Set Bool)) := by
      refine Set.disjoint_left.mpr fun ⟨r, b⟩ h1 h2 => ?_
      simp only [Set.mem_prod, Set.mem_singleton_iff] at h1 h2
      rw [h1.2] at h2; cases h2.2
    have hEt_m : MeasurableSet {r : ℝ | (r, true) ∈ E} := (measurable_id.prodMk measurable_const) hE
    have hEf_m : MeasurableSet {r : ℝ | (r, false) ∈ E} := (measurable_id.prodMk measurable_const) hE
    have hslice_eq : ∀ (sgn : Bool) (I : Set ℝ), MeasurableSet I →
        M₁ ((I ×ˢ {sgn}) ×ˢ B) = (2⁻¹ : ℝ≥0∞) * uniformSpin 2 B * u01 I := by
      intro sgn
      set c : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) * uniformSpin 2 B
      have hc_nt : c ≠ ∞ := ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)
      have hm_r : Measurable (fun p : (ℝ × Bool) × Spin 2 => p.1.1) := measurable_fst.comp measurable_fst
      let μ₁ : Measure ℝ := (M₁.restrict ((Set.univ ×ˢ ({sgn} : Set Bool)) ×ˢ B)).map (fun p => p.1.1)
      let μ₂ : Measure ℝ := c • u01
      have hμ₁_fin : IsFiniteMeasure μ₁ :=
        ⟨by rw [Measure.map_apply hm_r MeasurableSet.univ, Set.preimage_univ]; exact measure_lt_top _ _⟩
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
          ext s; cases sgn
          · simp only [unfoldSpin3, bandSet, Set.mem_preimage, Set.mem_prod, Set.mem_Ioo,
              Set.mem_singleton_iff, Set.mem_setOf_eq, Bool.false_eq_true, ↓reduceIte,
              decide_eq_false_iff_not, not_le]
            constructor
            · rintro ⟨⟨⟨h1, h2⟩, hneg⟩, hw⟩; rw [abs_of_neg hneg] at h1 h2; exact ⟨⟨by linarith, hneg⟩, hw⟩
            · rintro ⟨⟨h1, h2⟩, hw⟩; rw [abs_of_neg h2]; exact ⟨⟨⟨by linarith, by linarith⟩, h2⟩, hw⟩
          · simp only [unfoldSpin3, bandSet, Set.mem_preimage, Set.mem_prod, Set.mem_Ioo,
              Set.mem_singleton_iff, Set.mem_setOf_eq, ↓reduceIte, decide_eq_true_eq]
            constructor
            · rintro ⟨⟨⟨h1, h2⟩, hnn⟩, hw⟩; rw [abs_of_nonneg hnn] at h1 h2; exact ⟨⟨h1, h2⟩, hw⟩
            · rintro ⟨⟨h1, h2⟩, hw⟩; rw [abs_of_nonneg h1.le]; exact ⟨⟨⟨h1, h2⟩, h1.le⟩, hw⟩
        rw [hpre_eq, huniform_band sgn hb0 hb1 hB]; simp only [c]; ac_rfl
      have hμ₁_null : μ₁ (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
        rw [hμ₁_apply _ measurableSet_Ioo.compl, Measure.map_apply hunfold_m
          ((measurableSet_Ioo.compl.prod (measurableSet_singleton sgn)).prod hB)]
        refine measure_mono_null ?_ huniform3_U₀c
        intro s hs ⟨hne, habs⟩
        simp only [unfoldSpin3, Set.mem_preimage, Set.mem_prod, Set.mem_compl_iff, Set.mem_Ioo] at hs
        exact hs.1.1 ⟨abs_pos.mpr hne, habs⟩
      have hμ₂_null : μ₂ (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
        simp only [μ₂, Measure.smul_apply, smul_eq_mul]
        have h0 : u01 (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := ae_iff.mp u01_ae_Ioo
        rw [h0, mul_zero]
      have hμ₂_Ioo : ∀ {b : ℝ}, 0 < b → b ≤ 1 → μ₂ (Set.Ioo 0 b) = c * ENNReal.ofReal b := by
        intro b _ hb1
        simp only [μ₂, Measure.smul_apply, smul_eq_mul, u01, Measure.restrict_apply measurableSet_Ioo]
        have hinter : Set.Ioo (0 : ℝ) b ∩ Set.Icc 0 1 = Set.Ioo 0 b :=
          Set.inter_eq_left.mpr fun x ⟨h1, h2⟩ => ⟨h1.le, le_trans h2.le hb1⟩
        rw [hinter, Real.volume_Ioo, sub_zero]
      have hμ_eq : μ₁ = μ₂ := by
        apply Measure.ext_of_Iic; intro a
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
              exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, lt_of_le_of_lt h2 ha1⟩⟩
            rw [heq]
            have hμ₂_Ioc : μ₂ (Set.Ioc 0 a) = c * ENNReal.ofReal a := by
              simp only [μ₂, Measure.smul_apply, smul_eq_mul, u01, Measure.restrict_apply measurableSet_Ioc]
              have hinter : Set.Ioc (0 : ℝ) a ∩ Set.Icc 0 1 = Set.Ioc 0 a :=
                Set.inter_eq_left.mpr fun x ⟨h1, h2⟩ => ⟨h1.le, le_trans h2 ha1.le⟩
              rw [hinter, Real.volume_Ioc, sub_zero]
            rw [hμ₂_Ioc]
            have hlo : c * ENNReal.ofReal a ≤ μ₁ (Set.Ioc 0 a) := by
              rw [← hμ₁_Ioo ha0 ha1.le]; exact measure_mono Set.Ioo_subset_Ioc_self
            have hhi_eps : ∀ ε : ℝ, 0 < ε → a + ε ≤ 1 →
                μ₁ (Set.Ioc 0 a) ≤ c * ENNReal.ofReal (a + ε) := by
              intro ε _ hle; rw [← hμ₁_Ioo (by linarith) hle]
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
      intro I hI; rw [← hμ₁_apply I hI, hμ_eq]; simp [μ₂, c]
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

theorem uniformSpin_three_eq_map_cyl :
    uniformSpin 3 =
      ((u01.prod uniformBool).prod circleAngleLaw).map
        (fun p => sphereSpinFromSpin2 p.1.1 p.1.2 (circleSpin p.2)) := by
  have hm_g : Measurable (fun p : (ℝ × Bool) × ℝ => (p.1, circleSpin p.2)) :=
    measurable_fst.prodMk (continuous_circleSpin.measurable.comp measurable_snd)
  rw [uniformSpin_three_eq_map_spin2, uniformSpin_two_eq_map_circleAngleLaw,
    prod_map_right (u01.prod uniformBool) circleAngleLaw continuous_circleSpin.measurable,
    Measure.map_map continuous_sphereSpinFromSpin2.measurable hm_g]
  congr 1

theorem uniformSpin_three_eq_map_quad :
    uniformSpin 3 =
      ((u01.prod uniformBool).prod ((u01.prod uniformBool).prod uniformBool)).map
        (fun p => sphereSpinFromSpin2 p.1.1 p.1.2 (circleSpinFromQuad p.2.1.1 p.2.1.2 p.2.2)) := by
  have hm_g : Measurable (fun p : (ℝ × Bool) × ((ℝ × Bool) × Bool) =>
      (p.1, circleSpinFromQuad p.2.1.1 p.2.1.2 p.2.2)) :=
    measurable_fst.prodMk (continuous_circleSpinFromQuad.measurable.comp measurable_snd)
  rw [uniformSpin_three_eq_map_spin2, uniformSpin_two_eq_map_quad,
    prod_map_right (u01.prod uniformBool) ((u01.prod uniformBool).prod uniformBool)
      continuous_circleSpinFromQuad.measurable,
    Measure.map_map continuous_sphereSpinFromSpin2.measurable hm_g]
  congr 1

/-! ### Direct sampling from two independent uniform labels -/

lemma u01_map_two_pi : u01.map (fun u : ℝ => (2 * Real.pi) * u) = circleAngleLaw := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hm : Measurable (fun u : ℝ => (2 * Real.pi) * u) := measurable_const.mul measurable_id
  ext A hA
  rw [Measure.map_apply hm hA, circleAngleLaw, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  have himg : (fun t : ℝ => 0 + (2 * Real.pi) * t) '' Set.Ioo (0 : ℝ) 1 =
      Set.Ioo 0 (2 * Real.pi) := by
    ext x; simp only [zero_add, Set.mem_image, Set.mem_Ioo]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩; exact ⟨by positivity, by nlinarith⟩
    · rintro ⟨hx0, hx1⟩
      refine ⟨x / (2 * Real.pi), ⟨div_pos hx0 h2pi, (div_lt_one h2pi).mpr hx1⟩, ?_⟩
      field_simp [h2pi.ne']
  set g : ℝ → ℝ≥0∞ := A.indicator (fun _ => 1)
  have hg : Measurable g := measurable_const.indicator hA
  have hRHS : (volume.restrict (Set.Ioo 0 (2 * Real.pi))) A =
      ∫⁻ θ in (fun t : ℝ => 0 + (2 * Real.pi) * t) '' Set.Ioo (0 : ℝ) 1, g θ ∂volume := by
    rw [← one_mul ((volume.restrict (Set.Ioo 0 (2 * Real.pi))) A), ← setLIntegral_const,
      ← lintegral_indicator hA, himg]
  rw [hRHS, lintegral_Ioo_affine g hg 0 (2 * Real.pi) h2pi.ne', abs_of_pos h2pi, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr h2pi).ne' ENNReal.ofReal_ne_top, one_mul]
  simp only [zero_add, g]
  have hpre : (fun t : ℝ => A.indicator (fun _ => (1 : ℝ≥0∞)) ((2 * Real.pi) * t)) =
      ((fun t : ℝ => (2 * Real.pi) * t) ⁻¹' A).indicator (fun _ => 1) := by
    funext t; by_cases ht : (2 * Real.pi) * t ∈ A <;> simp [Set.indicator, ht]
  rw [hpre, lintegral_indicator (hm hA), setLIntegral_const, one_mul]

/-- Split a single uniform `[0, 1]` variable at `1/2` into an independent pair in `u01 × uniformBool`. -/
def splitSignedU01 (u : ℝ) : ℝ × Bool :=
  if (1 / 2 : ℝ) ≤ u then (2 * u - 1, true) else (2 * u, false)

lemma measurable_splitSignedU01 : Measurable splitSignedU01 := by
  unfold splitSignedU01
  exact Measurable.ite (measurableSet_le measurable_const measurable_id)
    (((measurable_const.mul measurable_id).sub measurable_const).prodMk measurable_const)
    ((measurable_const.mul measurable_id).prodMk measurable_const)

lemma u01_map_splitSignedU01 : u01.map splitSignedU01 = u01.prod uniformBool := by
  ext A hA
  set F : ℝ × Bool → ℝ≥0∞ := A.indicator (fun _ => 1)
  have hF : Measurable F := measurable_const.indicator hA
  have himg1 : (fun t : ℝ => 0 + (1 / 2 : ℝ) * t) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 (1 / 2) := by
    ext x; simp only [zero_add, Set.mem_image, Set.mem_Ioo]
    constructor
    · rintro ⟨t, ⟨h0, h1⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨h0, h1⟩; exact ⟨2 * x, ⟨by linarith, by linarith⟩, by ring⟩
  have himg2 : (fun t : ℝ => (1 / 2 : ℝ) + (1 / 2 : ℝ) * t) '' Set.Ioo (0 : ℝ) 1 =
      Set.Ioo (1 / 2) 1 := by
    ext x; simp only [Set.mem_image, Set.mem_Ioo]
    constructor
    · rintro ⟨t, ⟨h0, h1⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨h0, h1⟩; exact ⟨2 * x - 1, ⟨by linarith, by linarith⟩, by ring⟩
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) (1 / 2)) (Set.Ioo (1 / 2) 1) :=
    Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.2, h2.1]
  have hae : Set.Icc (0 : ℝ) 1 =ᵐ[volume] Set.Ioo (0 : ℝ) (1 / 2) ∪ Set.Ioo (1 / 2) 1 := by
    refine ae_eq_set.mpr ⟨?_, ?_⟩
    · have hsub : Set.Icc (0 : ℝ) 1 \ (Set.Ioo 0 (1 / 2) ∪ Set.Ioo (1 / 2) 1) ⊆
          ({0} : Set ℝ) ∪ ({1 / 2} ∪ {1}) := by
        intro x ⟨⟨hx0, hx1⟩, hnot⟩
        simp only [Set.mem_union, Set.mem_Ioo, not_or, not_and_or, not_lt] at hnot
        rcases hnot with ⟨h1, h2⟩
        by_cases e0 : x = 0; · exact Or.inl e0
        by_cases eh : x = 1 / 2; · exact Or.inr (Or.inl eh)
        by_cases e1 : x = 1; · exact Or.inr (Or.inr e1)
        exfalso
        have h0' : 0 < x := lt_of_le_of_ne hx0 (Ne.symm e0)
        have hh' : 1 / 2 < x := lt_of_le_of_ne (h1.resolve_left (not_le.mpr h0')) (Ne.symm eh)
        exact e1 (le_antisymm hx1 (h2.resolve_left (not_le.mpr hh')))
      exact measure_mono_null hsub (measure_union_null Real.volume_singleton
        (measure_union_null Real.volume_singleton Real.volume_singleton))
    · have hempty : (Set.Ioo (0 : ℝ) (1 / 2) ∪ Set.Ioo (1 / 2) 1) \ Set.Icc 0 1 = ∅ := by
        rw [Set.diff_eq_empty]; intro x hx
        rcases hx with (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
      rw [hempty, measure_empty]
  set g : ℝ → ℝ≥0∞ := fun u => F (splitSignedU01 u)
  have hg : Measurable g := hF.comp measurable_splitSignedU01
  have hL : (u01.map splitSignedU01) A =
      (2⁻¹ : ℝ≥0∞) * ∫⁻ t, F (t, false) ∂u01 + (2⁻¹ : ℝ≥0∞) * ∫⁻ t, F (t, true) ∂u01 := by
    rw [Measure.map_apply measurable_splitSignedU01 hA]
    have hpre : (splitSignedU01 ⁻¹' A).indicator (fun _ => (1 : ℝ≥0∞)) = g := by
      funext u; by_cases hu : splitSignedU01 u ∈ A <;> simp [Set.indicator, g, F, hu]
    have hLHS : ∫⁻ x, g x ∂u01 =
        ∫⁻ x in Set.Ioo (0 : ℝ) (1 / 2) ∪ Set.Ioo (1 / 2) 1, g x ∂volume := by
      rw [u01, Measure.restrict_congr_set hae]
    rw [← one_mul (u01 (splitSignedU01 ⁻¹' A)), ← setLIntegral_const,
      ← lintegral_indicator (measurable_splitSignedU01 hA), hpre,
      hLHS, lintegral_union measurableSet_Ioo hdisj,
      ← himg1, ← himg2,
      lintegral_Ioo_affine g hg 0 (1 / 2) (by norm_num),
      lintegral_Ioo_affine g hg (1 / 2) (1 / 2) (by norm_num)]
    have hhalf : ENNReal.ofReal |(1 / 2 : ℝ)| = (2⁻¹ : ℝ≥0∞) := by
      rw [abs_of_pos (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num),
        ENNReal.ofReal_ofNat]
    rw [hhalf]
    have hbranch1 : ∫⁻ t, g (0 + (1 / 2 : ℝ) * t) ∂u01 = ∫⁻ t, F (t, false) ∂u01 := by
      rw [u01, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm,
        ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
      congr 1; funext t
      by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
      · have hn : ¬ (1 / 2 : ℝ) ≤ 0 + (1 / 2) * t := by linarith [ht.2]
        have heq : 2 * (0 + (1 / 2 : ℝ) * t) = t := by ring
        simp only [Set.indicator, ht, ↓reduceIte, g, splitSignedU01, hn, heq]
      · simp only [Set.indicator, ht, ↓reduceIte]
    have hbranch2 : ∫⁻ t, g ((1 / 2 : ℝ) + (1 / 2 : ℝ) * t) ∂u01 = ∫⁻ t, F (t, true) ∂u01 := by
      rw [u01, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm,
        ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
      congr 1; funext t
      by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
      · have hp : (1 / 2 : ℝ) ≤ 1 / 2 + (1 / 2) * t := by linarith [ht.1]
        have heq : 2 * ((1 / 2 : ℝ) + (1 / 2) * t) - 1 = t := by ring
        simp only [Set.indicator, ht, ↓reduceIte, g, splitSignedU01, hp, heq]
      · simp only [Set.indicator, ht, ↓reduceIte]
    rw [hbranch1, hbranch2]
  have hR : (u01.prod uniformBool) A =
      (2⁻¹ : ℝ≥0∞) * ∫⁻ t, F (t, false) ∂u01 + (2⁻¹ : ℝ≥0∞) * ∫⁻ t, F (t, true) ∂u01 := by
    rw [← one_mul ((u01.prod uniformBool) A), ← setLIntegral_const, ← lintegral_indicator hA]
    change ∫⁻ p, F p ∂(u01.prod uniformBool) = _
    rw [lintegral_prod _ hF.aemeasurable]
    simp_rw [lintegral_uniformBool]
    have hf1 : Measurable (fun t : ℝ => F (t, false)) := hF.comp (measurable_id.prodMk measurable_const)
    have hf2 : Measurable (fun t : ℝ => F (t, true)) := hF.comp (measurable_id.prodMk measurable_const)
    have hf1m : Measurable (fun t : ℝ => (2⁻¹ : ℝ≥0∞) * F (t, false)) := measurable_const.mul hf1
    rw [lintegral_add_left hf1m,
      lintegral_const_mul _ hf1, lintegral_const_mul _ hf2]
  rw [hL, hR]

def spinFromUnitPair2 (p : ℝ × ℝ) : Spin 2 :=
  circleSpin ((2 * Real.pi) * p.1)

def spinFromUnitPair3 : ℝ × ℝ → Spin 3 :=
  (fun q : (ℝ × Bool) × Spin 2 => sphereSpinFromSpin2 q.1.1 q.1.2 q.2) ∘
    (fun p : ℝ × ℝ => (splitSignedU01 p.1, circleSpin ((2 * Real.pi) * p.2)))

lemma measurable_spinFromUnitPair2 : Measurable spinFromUnitPair2 :=
  continuous_circleSpin.measurable.comp ((measurable_const.mul measurable_id).comp measurable_fst)

lemma measurable_spinFromUnitPair3 : Measurable spinFromUnitPair3 := by
  have hm_mul : Measurable (fun u : ℝ => (2 * Real.pi) * u) := measurable_const.mul measurable_id
  have hg : Measurable (fun p : ℝ × ℝ =>
      (splitSignedU01 p.1, circleSpin ((2 * Real.pi) * p.2))) :=
    (measurable_splitSignedU01.comp measurable_fst).prodMk
      ((continuous_circleSpin.measurable.comp hm_mul).comp measurable_snd)
  exact continuous_sphereSpinFromSpin2.measurable.comp hg

lemma map_spinFromUnitPair2 :
    (u01.prod u01).map spinFromUnitPair2 = uniformSpin 2 := by
  have hm_mul : Measurable (fun u : ℝ => (2 * Real.pi) * u) := measurable_const.mul measurable_id
  have hcomp : spinFromUnitPair2 =
      (circleSpin ∘ fun u : ℝ => (2 * Real.pi) * u) ∘ Prod.fst := rfl
  rw [hcomp, ← Measure.map_map (continuous_circleSpin.measurable.comp hm_mul) measurable_fst,
    Measure.map_fst_prod, measure_univ, one_smul,
    ← Measure.map_map continuous_circleSpin.measurable hm_mul,
    u01_map_two_pi, uniformSpin_two_eq_map_circleAngleLaw]

lemma map_spinFromUnitPair3 :
    (u01.prod u01).map spinFromUnitPair3 = uniformSpin 3 := by
  have hm_mul : Measurable (fun u : ℝ => (2 * Real.pi) * u) := measurable_const.mul measurable_id
  have hm_cs : Measurable (fun u : ℝ => circleSpin ((2 * Real.pi) * u)) :=
    continuous_circleSpin.measurable.comp hm_mul
  have hg : Measurable (fun p : ℝ × ℝ =>
      (splitSignedU01 p.1, circleSpin ((2 * Real.pi) * p.2))) :=
    (measurable_splitSignedU01.comp measurable_fst).prodMk (hm_cs.comp measurable_snd)
  have hcs_map : u01.map (fun u : ℝ => circleSpin ((2 * Real.pi) * u)) = uniformSpin 2 := by
    change u01.map (circleSpin ∘ fun u : ℝ => (2 * Real.pi) * u) = uniformSpin 2
    rw [← Measure.map_map continuous_circleSpin.measurable hm_mul,
      u01_map_two_pi, ← uniformSpin_two_eq_map_circleAngleLaw]
  rw [spinFromUnitPair3, ← Measure.map_map continuous_sphereSpinFromSpin2.measurable hg,
    ← prod_map_prod u01 u01 measurable_splitSignedU01 hm_cs,
    u01_map_splitSignedU01, hcs_map, ← uniformSpin_three_eq_map_spin2]

/-- Existence of a measurable sampler `[0, 1]^2 → Spin n` pushing `u01.prod u01` to `uniformSpin n`
for `n ∈ {2, 3}`. -/
theorem exists_spinFromUnitPair {n : ℕ} (hn : n = 2 ∨ n = 3) :
    ∃ samp : ℝ × ℝ → Spin n, Measurable samp ∧ (u01.prod u01).map samp = uniformSpin n := by
  rcases hn with rfl | rfl
  · exact ⟨spinFromUnitPair2, measurable_spinFromUnitPair2, map_spinFromUnitPair2⟩
  · exact ⟨spinFromUnitPair3, measurable_spinFromUnitPair3, map_spinFromUnitPair3⟩

end CodingSpinLaw

end XYHeisenberg
