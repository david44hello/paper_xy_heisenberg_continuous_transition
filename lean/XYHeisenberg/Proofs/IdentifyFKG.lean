-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Defs.Later
public import XYHeisenberg.Proofs.Interfaces
public import XYHeisenberg.Proofs.FiniteIsing
public import XYHeisenberg.Proofs.PlanarGinibre
public import XYHeisenberg.Proofs.StrictInteraction
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Classical BigOperators
open scoped ENNReal

namespace XYHeisenberg

/-! ### 1. Stone–Weierstrass Measure Uniqueness on Compact Spaces -/

/-- If two probability measures on a compact Hausdorff space `X` agree on a point-separating
multiplicative submonoid `M : Submonoid C(X, ℝ)`, they agree on all continuous real functions. -/
theorem integral_eq_of_submonoid_separatesPoints
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ₁ μ₂ : Measure X) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (M : Submonoid C(X, ℝ))
    (hsep : ∀ x y : X, x ≠ y → ∃ f ∈ M, f x ≠ f y)
    (heq : ∀ f ∈ M, ∫ x, f x ∂μ₁ = ∫ x, f x ∂μ₂)
    (f : X → ℝ) (hf : Continuous f) :
    ∫ x, f x ∂μ₁ = ∫ x, f x ∂μ₂ := by
  let fc : C(X, ℝ) := ⟨f, hf⟩
  let E : Submodule ℝ C(X, ℝ) :=
    { carrier := {g : C(X, ℝ) | ∫ x, g x ∂μ₁ = ∫ x, g x ∂μ₂}
      add_mem' := fun {a b} ha hb => by
        change ∫ x, (a x + b x) ∂μ₁ = ∫ x, (a x + b x) ∂μ₂
        have ha1 : Integrable a μ₁ :=
          a.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hb1 : Integrable b μ₁ :=
          b.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have ha2 : Integrable a μ₂ :=
          a.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hb2 : Integrable b μ₂ :=
          b.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        rw [integral_add ha1 hb1, integral_add ha2 hb2, ha, hb]
      zero_mem' := by change ∫ x, (0 : ℝ) ∂μ₁ = ∫ x, (0 : ℝ) ∂μ₂; simp
      smul_mem' := fun c {a} ha => by
        change ∫ x, c * a x ∂μ₁ = ∫ x, c * a x ∂μ₂
        rw [integral_const_mul, integral_const_mul, ha] }
  let A : Subalgebra ℝ C(X, ℝ) := Algebra.adjoin ℝ (M : Set C(X, ℝ))
  have hA_sub : (A : Set C(X, ℝ)) ⊆ (E : Set C(X, ℝ)) := by
    change (A.toSubmodule : Set C(X, ℝ)) ⊆ (E : Set C(X, ℝ))
    rw [Algebra.adjoin_eq_span, Submonoid.closure_eq]
    exact Submodule.span_le.mpr heq
  have hA_sep : A.SeparatesPoints := by
    intro x y hxy
    obtain ⟨g, hgM, hgne⟩ := hsep x y hxy
    exact ⟨g, ⟨g, Algebra.subset_adjoin hgM, rfl⟩, hgne⟩
  have hA_top : A.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hA_sep
  have hInt_cont : ∀ ν : Measure X, IsProbabilityMeasure ν →
      Continuous (fun g : C(X, ℝ) => ∫ x, g x ∂ν) := by
    intro ν hν
    rw [Metric.continuous_iff]
    intro g ε hε
    refine ⟨ε, hε, fun h hdist => ?_⟩
    rw [Real.dist_eq]
    have hg_int : Integrable g ν :=
      g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hh_int : Integrable h ν :=
      h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub hh_int hg_int]
    calc |∫ x, (h x - g x) ∂ν|
        ≤ ∫ x, |h x - g x| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ _x, dist h g ∂ν :=
          integral_mono (hh_int.sub hg_int).abs (integrable_const _) fun x => by
            simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := h) (g := g) x
      _ = dist h g := by simp
      _ < ε := hdist
  have hE_closed : IsClosed (E : Set C(X, ℝ)) :=
    isClosed_eq (hInt_cont μ₁ inferInstance) (hInt_cont μ₂ inferInstance)
  have hfc_top : fc ∈ A.topologicalClosure := by rw [hA_top]; trivial
  exact hE_closed.closure_subset_iff.mpr hA_sub hfc_top

/-! ### 2. Elementary Stochastic-Domination-to-Equality on `[0, 1]^V` -/

/-- Clamp a real number to `[0, 1]`. -/
def clamp01 (t : ℝ) : ℝ := min (max t 0) 1

lemma continuous_clamp01 : Continuous clamp01 :=
  (continuous_id.max continuous_const).min continuous_const

lemma monotone_clamp01 : Monotone clamp01 :=
  fun _ _ h => min_le_min_right 1 (max_le_max_right 0 h)

lemma clamp01_nonneg (t : ℝ) : 0 ≤ clamp01 t :=
  le_min (le_max_right t 0) zero_le_one

lemma clamp01_le_one (t : ℝ) : clamp01 t ≤ 1 :=
  min_le_right _ 1

lemma clamp01_eq_of_mem {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : clamp01 t = t := by
  simp [clamp01, max_eq_left h0, min_eq_left h1]

lemma finset_prod_le_one {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have ht0 : 0 ≤ ∏ i ∈ t, f i :=
      Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have ht1 : ∏ i ∈ t, f i ≤ 1 :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
         (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    calc f a * ∏ i ∈ t, f i
        ≤ 1 * 1 := mul_le_mul (h1 a (Finset.mem_insert_self a t)) ht1 ht0 zero_le_one
      _ = 1 := one_mul 1

lemma finset_prod_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_in : a ∈ insert a t := Finset.mem_insert_self a t
    have ht_in : ∀ i ∈ t, i ∈ insert a t := fun _ hi => Finset.mem_insert_of_mem hi
    exact mul_le_mul (hfg a ha_in)
      (ih (fun i hi => h0 i (ht_in i hi)) (fun i hi => hfg i (ht_in i hi)))
      (Finset.prod_nonneg fun i hi => h0 i (ht_in i hi))
      ((h0 a ha_in).trans (hfg a ha_in))

lemma pow_sub_pow_le_mul_sub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) (k : ℕ) :
    b ^ k - a ^ k ≤ (k : ℝ) * (b - a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hak1 : a ^ k ≤ 1 := pow_le_one₀ ha (hab.trans hb1)
    calc b ^ (k + 1) - a ^ (k + 1)
        = b * (b ^ k - a ^ k) + (b - a) * a ^ k := by ring
      _ ≤ 1 * ((k : ℝ) * (b - a)) + (b - a) * 1 := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_left hak1 (sub_nonneg.mpr hab))
          have h1 : 0 ≤ b ^ k - a ^ k := sub_nonneg.mpr (pow_le_pow_left₀ ha hab k)
          exact mul_le_mul hb1 ih h1 zero_le_one
      _ = ((k + 1 : ℕ) : ℝ) * (b - a) := by push_cast; ring

lemma prod_sub_prod_le_sum_sub {V : Type*} [DecidableEq V] (s : Finset V)
    (u v : V → ℝ) (k : V → ℕ)
    (hu0 : ∀ i ∈ s, 0 ≤ u i) (huv : ∀ i ∈ s, u i ≤ v i) (hv1 : ∀ i ∈ s, v i ≤ 1) :
    (∏ i ∈ s, v i ^ k i) - (∏ i ∈ s, u i ^ k i) ≤
      ∑ i ∈ s, (k i : ℝ) * (v i - u i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have ha_in : a ∈ insert a t := Finset.mem_insert_self a t
    have ht_in : ∀ i ∈ t, i ∈ insert a t := fun _ hi => Finset.mem_insert_of_mem hi
    have hvt_le1 : ∏ i ∈ t, v i ^ k i ≤ 1 :=
      finset_prod_le_one t _
        (fun i hi => pow_nonneg ((hu0 i (ht_in i hi)).trans (huv i (ht_in i hi))) _)
        (fun i hi => pow_le_one₀ ((hu0 i (ht_in i hi)).trans (huv i (ht_in i hi))) (hv1 i (ht_in i hi)))
    have hua_le1 : u a ^ k a ≤ 1 :=
      pow_le_one₀ (hu0 a ha_in) ((huv a ha_in).trans (hv1 a ha_in))
    have hd_t : 0 ≤ (∏ i ∈ t, v i ^ k i) - (∏ i ∈ t, u i ^ k i) :=
      sub_nonneg.mpr (finset_prod_le_prod t _ _
        (fun i hi => pow_nonneg (hu0 i (ht_in i hi)) _)
        (fun i hi => pow_le_pow_left₀ (hu0 i (ht_in i hi)) (huv i (ht_in i hi)) (k i)))
    calc v a ^ k a * (∏ i ∈ t, v i ^ k i) - u a ^ k a * (∏ i ∈ t, u i ^ k i)
        = (v a ^ k a - u a ^ k a) * (∏ i ∈ t, v i ^ k i) +
            u a ^ k a * ((∏ i ∈ t, v i ^ k i) - (∏ i ∈ t, u i ^ k i)) := by ring
      _ ≤ ((k a : ℝ) * (v a - u a)) * 1 +
            1 * (∑ i ∈ t, (k i : ℝ) * (v i - u i)) := by
          refine add_le_add
            (mul_le_mul (pow_sub_pow_le_mul_sub (hu0 a ha_in) (huv a ha_in) (hv1 a ha_in) (k a))
              hvt_le1 (Finset.prod_nonneg fun i hi =>
                pow_nonneg ((hu0 i (ht_in i hi)).trans (huv i (ht_in i hi))) _)
              (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (huv a ha_in))))
            (mul_le_mul hua_le1
              (ih (fun i hi => hu0 i (ht_in i hi)) (fun i hi => huv i (ht_in i hi))
                (fun i hi => hv1 i (ht_in i hi)))
              hd_t zero_le_one)
      _ = (k a : ℝ) * (v a - u a) + ∑ i ∈ t, (k i : ℝ) * (v i - u i) := by ring

/-- Clamped multivariate monomial `∏_{v ∈ V} clamp01(x v)^{k v}`. -/
def clampedMonomial {V : Type*} [Fintype V] (k : V → ℕ) (x : V → ℝ) : ℝ :=
  ∏ v : V, (clamp01 (x v)) ^ (k v)

lemma continuous_clampedMonomial {V : Type*} [Fintype V] (k : V → ℕ) :
    Continuous (clampedMonomial k) :=
  continuous_finsetProd _ fun v _ => (continuous_clamp01.comp (continuous_apply v)).pow (k v)

lemma monotone_clampedMonomial {V : Type*} [Fintype V] [DecidableEq V] (k : V → ℕ) :
    Monotone (clampedMonomial k) := by
  intro x y hxy
  exact finset_prod_le_prod Finset.univ _ _ (fun _ _ => pow_nonneg (clamp01_nonneg _) _)
    (fun v _ => pow_le_pow_left₀ (clamp01_nonneg _) (monotone_clamp01 (hxy v)) (k v))

lemma clampedMonomial_mem_Icc {V : Type*} [Fintype V] [DecidableEq V] (k : V → ℕ) (x : V → ℝ) :
    0 ≤ clampedMonomial k x ∧ clampedMonomial k x ≤ 1 :=
  ⟨Finset.prod_nonneg fun _ _ => pow_nonneg (clamp01_nonneg _) _,
   finset_prod_le_one Finset.univ _ (fun _ _ => pow_nonneg (clamp01_nonneg _) _)
     (fun _ _ => pow_le_one₀ (clamp01_nonneg _) (clamp01_le_one _))⟩

lemma monotone_linear_sub_clampedMonomial {V : Type*} [Fintype V] [DecidableEq V] (k : V → ℕ) :
    Monotone (fun x : V → ℝ => (∑ v : V, (k v : ℝ) * clamp01 (x v)) - clampedMonomial k x) := by
  intro x y hxy
  dsimp only [clampedMonomial]
  have h := prod_sub_prod_le_sum_sub Finset.univ (fun v => clamp01 (x v)) (fun v => clamp01 (y v)) k
    (fun _ _ => clamp01_nonneg _) (fun v _ => monotone_clamp01 (hxy v)) (fun _ _ => clamp01_le_one _)
  have hlin : ∑ v : V, (k v : ℝ) * (clamp01 (y v) - clamp01 (x v)) =
      (∑ v : V, (k v : ℝ) * clamp01 (y v)) - (∑ v : V, (k v : ℝ) * clamp01 (x v)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  linarith

/-- Quantitative 1D first-moment difference bound from second-moment difference under `P ≤_{st} Q`. -/
theorem first_moment_diff_le_of_stoch_le {V : Type*} [Fintype V]
    (P Q : Measure (V → ℝ)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hst : ∀ f : (V → ℝ) → ℝ, Continuous f → Monotone f → ∫ x, f x ∂P ≤ ∫ x, f x ∂Q)
    (v : V) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    0 ≤ (∫ x, clamp01 (x v) ∂Q) - (∫ x, clamp01 (x v) ∂P) ∧
    (∫ x, clamp01 (x v) ∂Q) - (∫ x, clamp01 (x v) ∂P) ≤
      ((∫ x, (clamp01 (x v)) ^ 2 ∂Q) - (∫ x, (clamp01 (x v)) ^ 2 ∂P)) / (2 * ε) + (3 / 2) * ε := by
  let u : (V → ℝ) → ℝ := fun x => clamp01 (x v)
  let w : (V → ℝ) → ℝ := fun x => max (u x) ε
  have hu_cont : Continuous u := continuous_clamp01.comp (continuous_apply v)
  have hw_cont : Continuous w := hu_cont.max continuous_const
  have hu_mono : Monotone u := fun _ _ hxy => monotone_clamp01 (hxy v)
  have hnn : 0 ≤ (∫ x, u x ∂Q) - (∫ x, u x ∂P) := sub_nonneg.mpr (hst u hu_cont hu_mono)
  refine ⟨hnn, ?_⟩
  let φ : (V → ℝ) → ℝ := fun x => (w x) ^ 2 - 2 * ε * w x
  have hφ_cont : Continuous φ := (hw_cont.pow 2).sub (continuous_const.mul hw_cont)
  have hφ_mono : Monotone φ := by
    intro x y hxy
    have hwx : ε ≤ w x := le_max_right _ _
    have hwy : ε ≤ w y := le_max_right _ _
    have hwxy : w x ≤ w y := max_le_max_right ε (hu_mono hxy)
    dsimp only [φ]
    nlinarith
  have hφ_le := hst φ hφ_cont hφ_mono
  have hint_u : ∀ ν : Measure (V → ℝ), IsProbabilityMeasure ν → Integrable u ν := fun ν _ =>
    Integrable.of_bound hu_cont.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
      dsimp only [u]; rw [Real.norm_eq_abs, abs_of_nonneg (clamp01_nonneg _)]; exact clamp01_le_one _)
  have hint_u2 : ∀ ν : Measure (V → ℝ), IsProbabilityMeasure ν →
      Integrable (fun x => (u x) ^ 2) ν := fun ν _ =>
    Integrable.of_bound (hu_cont.pow 2).aestronglyMeasurable 1 (Eventually.of_forall fun x => by
      dsimp only [u]; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (clamp01_nonneg _) (clamp01_le_one _))
  have hint_w : ∀ ν : Measure (V → ℝ), IsProbabilityMeasure ν → Integrable w ν := fun ν _ =>
    Integrable.of_bound hw_cont.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
      have hw0 : 0 ≤ w x := le_trans hε0.le (le_max_right _ _)
      rw [Real.norm_eq_abs, abs_of_nonneg hw0]
      exact max_le (clamp01_le_one _) hε1)
  have hint_w2 : ∀ ν : Measure (V → ℝ), IsProbabilityMeasure ν →
      Integrable (fun x => (w x) ^ 2) ν := fun ν _ =>
    Integrable.of_bound (hw_cont.pow 2).aestronglyMeasurable 1 (Eventually.of_forall fun x => by
      have hw0 : 0 ≤ w x := le_trans hε0.le (le_max_right _ _)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ hw0 (max_le (clamp01_le_one _) hε1))
  have hφP : ∫ x, φ x ∂P = (∫ x, (w x) ^ 2 ∂P) - 2 * ε * (∫ x, w x ∂P) := by
    dsimp only [φ]
    rw [integral_sub (hint_w2 P inferInstance) ((hint_w P inferInstance).const_mul (2 * ε)),
      integral_const_mul]
  have hφQ : ∫ x, φ x ∂Q = (∫ x, (w x) ^ 2 ∂Q) - 2 * ε * (∫ x, w x ∂Q) := by
    dsimp only [φ]
    rw [integral_sub (hint_w2 Q inferInstance) ((hint_w Q inferInstance).const_mul (2 * ε)),
      integral_const_mul]
  rw [hφP, hφQ] at hφ_le
  have hw2_Q : ∫ x, (w x) ^ 2 ∂Q ≤ (∫ x, (u x) ^ 2 ∂Q) + ε ^ 2 := by
    have hpt : ∀ x, (w x) ^ 2 ≤ (u x) ^ 2 + ε ^ 2 := fun x => by
      dsimp only [w]
      rcases le_total (u x) ε with h | h
      · rw [max_eq_right h]; nlinarith [sq_nonneg (u x)]
      · rw [max_eq_left h]; nlinarith [sq_nonneg ε]
    calc ∫ x, (w x) ^ 2 ∂Q
        ≤ ∫ x, ((u x) ^ 2 + ε ^ 2) ∂Q :=
          integral_mono (hint_w2 Q inferInstance) ((hint_u2 Q inferInstance).add (integrable_const _)) hpt
      _ = (∫ x, (u x) ^ 2 ∂Q) + ε ^ 2 := by
          rw [integral_add (hint_u2 Q inferInstance) (integrable_const _), integral_const]; simp
  have hw2_P : ∫ x, (u x) ^ 2 ∂P ≤ ∫ x, (w x) ^ 2 ∂P :=
    integral_mono (hint_u2 P inferInstance) (hint_w2 P inferInstance) fun _ =>
      pow_le_pow_left₀ (clamp01_nonneg _) (le_max_left _ _) 2
  have hu_le_w : ∫ x, u x ∂Q ≤ ∫ x, w x ∂Q :=
    integral_mono (hint_u Q inferInstance) (hint_w Q inferInstance) fun _ => le_max_left _ _
  have hw_le_u : ∫ x, w x ∂P ≤ (∫ x, u x ∂P) + ε := by
    have hpt : ∀ x, w x ≤ u x + ε := fun x => max_le (by linarith) (by linarith [clamp01_nonneg (x v)])
    calc ∫ x, w x ∂P
        ≤ ∫ x, (u x + ε) ∂P :=
          integral_mono (hint_w P inferInstance) ((hint_u P inferInstance).add (integrable_const _)) hpt
      _ = (∫ x, u x ∂P) + ε := by
          rw [integral_add (hint_u P inferInstance) (integrable_const _), integral_const]; simp
  have h2ε : 0 < 2 * ε := by linarith
  have hw_div : (∫ x, w x ∂Q) - (∫ x, w x ∂P) ≤
      (((∫ x, (u x) ^ 2 ∂Q) - (∫ x, (u x) ^ 2 ∂P)) + ε ^ 2) / (2 * ε) :=
    (le_div_iff₀ h2ε).mpr (by linarith)
  have halg : (((∫ x, (u x) ^ 2 ∂Q) - (∫ x, (u x) ^ 2 ∂P)) + ε ^ 2) / (2 * ε) + ε =
      ((∫ x, (u x) ^ 2 ∂Q) - (∫ x, (u x) ^ 2 ∂P)) / (2 * ε) + (3 / 2) * ε := by
    field_simp [hε0.ne']; ring
  linarith

/-- Quantitative multivariate monomial difference bound under `P ≤_{st} Q`. -/
theorem monomial_diff_le_of_stoch_le {V : Type*} [Fintype V] [DecidableEq V]
    (P Q : Measure (V → ℝ)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hst : ∀ f : (V → ℝ) → ℝ, Continuous f → Monotone f → ∫ x, f x ∂P ≤ ∫ x, f x ∂Q)
    (k : V → ℕ) :
    0 ≤ (∫ x, clampedMonomial k x ∂Q) - (∫ x, clampedMonomial k x ∂P) ∧
    (∫ x, clampedMonomial k x ∂Q) - (∫ x, clampedMonomial k x ∂P) ≤
      ∑ v : V, (k v : ℝ) * ((∫ x, clamp01 (x v) ∂Q) - (∫ x, clamp01 (x v) ∂P)) := by
  have h1 : 0 ≤ (∫ x, clampedMonomial k x ∂Q) - (∫ x, clampedMonomial k x ∂P) :=
    sub_nonneg.mpr (hst _ (continuous_clampedMonomial k) (monotone_clampedMonomial k))
  refine ⟨h1, ?_⟩
  let G : (V → ℝ) → ℝ := fun x => (∑ v : V, (k v : ℝ) * clamp01 (x v)) - clampedMonomial k x
  have hG_cont : Continuous G :=
    (continuous_finsetSum _ fun v _ =>
      continuous_const.mul (continuous_clamp01.comp (continuous_apply v))).sub
      (continuous_clampedMonomial k)
  have hG_le := hst G hG_cont (monotone_linear_sub_clampedMonomial k)
  have hint_u : ∀ (ν : Measure (V → ℝ)), IsProbabilityMeasure ν → ∀ v ∈ (Finset.univ : Finset V),
      Integrable (fun x : V → ℝ => (k v : ℝ) * clamp01 (x v)) ν := fun ν _ v _ =>
    (Integrable.of_bound (f := fun x : V → ℝ => clamp01 (x v))
      (continuous_clamp01.comp (continuous_apply v)).aestronglyMeasurable 1
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (clamp01_nonneg (x v))]; exact clamp01_le_one (x v))).const_mul _
  have hint_M : ∀ (ν : Measure (V → ℝ)), IsProbabilityMeasure ν →
      Integrable (clampedMonomial k) ν := fun ν _ =>
    Integrable.of_bound (continuous_clampedMonomial k).aestronglyMeasurable 1
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (clampedMonomial_mem_Icc k x).1]
        exact (clampedMonomial_mem_Icc k x).2)
  have hGP : ∫ x, G x ∂P =
      (∑ v : V, (k v : ℝ) * ∫ x, clamp01 (x v) ∂P) - ∫ x, clampedMonomial k x ∂P := by
    dsimp only [G]
    rw [integral_sub (integrable_finsetSum _ (hint_u P inferInstance)) (hint_M P inferInstance),
      integral_finsetSum _ (hint_u P inferInstance)]
    congr 1; refine Finset.sum_congr rfl fun _ _ => integral_const_mul _ _
  have hGQ : ∫ x, G x ∂Q =
      (∑ v : V, (k v : ℝ) * ∫ x, clamp01 (x v) ∂Q) - ∫ x, clampedMonomial k x ∂Q := by
    dsimp only [G]
    rw [integral_sub (integrable_finsetSum _ (hint_u Q inferInstance)) (hint_M Q inferInstance),
      integral_finsetSum _ (hint_u Q inferInstance)]
    congr 1; refine Finset.sum_congr rfl fun _ _ => integral_const_mul _ _
  rw [hGP, hGQ] at hG_le
  have hsum_sub : (∑ v : V, (k v : ℝ) * ∫ x, clamp01 (x v) ∂Q) -
      (∑ v : V, (k v : ℝ) * ∫ x, clamp01 (x v) ∂P) =
      ∑ v : V, (k v : ℝ) * ((∫ x, clamp01 (x v) ∂Q) - (∫ x, clamp01 (x v) ∂P)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => (mul_sub _ _ _).symm
  linarith

/-- On `[0, 1]^V`, stochastic domination `P ≤_{st} Q` together with equal one-site second moments
implies `∫ f dP = ∫ f dQ` for every continuous `f : (V → ℝ) → ℝ`. -/
theorem integral_eq_of_stoch_le_of_sq_eq {V : Type*} [Fintype V] [DecidableEq V]
    (P Q : Measure (V → ℝ)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP01 : ∀ᵐ x ∂P, ∀ v : V, 0 ≤ x v ∧ x v ≤ 1)
    (hQ01 : ∀ᵐ x ∂Q, ∀ v : V, 0 ≤ x v ∧ x v ≤ 1)
    (hst : ∀ f : (V → ℝ) → ℝ, Continuous f → Monotone f → ∫ x, f x ∂P ≤ ∫ x, f x ∂Q)
    (hsq : ∀ v : V, ∫ x, (x v) ^ 2 ∂P = ∫ x, (x v) ^ 2 ∂Q)
    (f : (V → ℝ) → ℝ) (hf : Continuous f) :
    ∫ x, f x ∂P = ∫ x, f x ∂Q := by
  let I01 := Set.Icc (0 : ℝ) 1
  let toCube : (V → ℝ) → (V → I01) := fun x v =>
    ⟨clamp01 (x v), clamp01_nonneg _, clamp01_le_one _⟩
  let fromCube : (V → I01) → (V → ℝ) := fun y v => (y v).1
  have hto_cont : Continuous toCube :=
    continuous_pi fun v => Continuous.subtype_mk (continuous_clamp01.comp (continuous_apply v)) _
  have hfrom_cont : Continuous fromCube :=
    continuous_pi fun v => continuous_subtype_val.comp (continuous_apply v)
  let P' : Measure (V → I01) := P.map toCube
  let Q' : Measure (V → I01) := Q.map toCube
  have : IsProbabilityMeasure P' :=
    ⟨by rw [Measure.map_apply hto_cont.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure Q' :=
    ⟨by rw [Measure.map_apply hto_cont.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hcl_sq : ∀ v : V, ∫ x, (clamp01 (x v)) ^ 2 ∂P = ∫ x, (clamp01 (x v)) ^ 2 ∂Q := by
    intro v
    have hP_eq : ∫ x, (clamp01 (x v)) ^ 2 ∂P = ∫ x, (x v) ^ 2 ∂P :=
      integral_congr_ae (hP01.mono fun x hx => by
        dsimp only; rw [clamp01_eq_of_mem (hx v).1 (hx v).2])
    have hQ_eq : ∫ x, (clamp01 (x v)) ^ 2 ∂Q = ∫ x, (x v) ^ 2 ∂Q :=
      integral_congr_ae (hQ01.mono fun x hx => by
        dsimp only; rw [clamp01_eq_of_mem (hx v).1 (hx v).2])
    rw [hP_eq, hQ_eq, hsq v]
  have hcl_first : ∀ v : V, ∫ x, clamp01 (x v) ∂Q - ∫ x, clamp01 (x v) ∂P = 0 := by
    intro v
    have h0 : 0 ≤ ∫ x, clamp01 (x v) ∂Q - ∫ x, clamp01 (x v) ∂P :=
      (first_moment_diff_le_of_stoch_le P Q hst v one_pos le_rfl).1
    have hle : ∫ x, clamp01 (x v) ∂Q - ∫ x, clamp01 (x v) ∂P ≤ 0 := by
      by_contra hgt
      push Not at hgt
      let ε : ℝ := min 1 ((∫ x, clamp01 (x v) ∂Q - ∫ x, clamp01 (x v) ∂P) / 3)
      have hε0 : 0 < ε := lt_min one_pos (by linarith)
      have hε1 : ε ≤ 1 := min_le_left _ _
      have hbd := (first_moment_diff_le_of_stoch_le P Q hst v hε0 hε1).2
      rw [hcl_sq v, sub_self, zero_div, zero_add] at hbd
      have hε_le : ε ≤ (∫ x, clamp01 (x v) ∂Q - ∫ x, clamp01 (x v) ∂P) / 3 := min_le_right _ _
      linarith
    linarith
  have hmon_eq : ∀ k : V → ℕ, ∫ x, clampedMonomial k x ∂P = ∫ x, clampedMonomial k x ∂Q := by
    intro k
    obtain ⟨h0, hhi⟩ := monomial_diff_le_of_stoch_le P Q hst k
    simp_rw [hcl_first, mul_zero, Finset.sum_const_zero] at hhi
    linarith
  let monC : (V → ℕ) → C(V → I01, ℝ) := fun k =>
    ⟨fun y => ∏ v : V, ((y v).1) ^ (k v),
     continuous_finsetProd _ fun v _ => (continuous_subtype_val.comp (continuous_apply v)).pow (k v)⟩
  let M : Submonoid C(V → I01, ℝ) :=
    { carrier := Set.range monC
      one_mem' := ⟨0, by ext y; simp [monC]⟩
      mul_mem' := by
        rintro _ _ ⟨k₁, rfl⟩ ⟨k₂, rfl⟩
        refine ⟨k₁ + k₂, ?_⟩
        ext y
        simp only [ContinuousMap.mul_apply, monC, ContinuousMap.coe_mk, Pi.add_apply, pow_add,
          Finset.prod_mul_distrib] }
  have hsep : ∀ y₁ y₂ : V → I01, y₁ ≠ y₂ → ∃ g ∈ M, g y₁ ≠ g y₂ := by
    intro y₁ y₂ hne
    have hex : ∃ v : V, (y₁ v).1 ≠ (y₂ v).1 := by
      by_contra hall; push Not at hall
      exact hne (funext fun v => Subtype.ext (hall v))
    rcases hex with ⟨v₀, hv₀⟩
    refine ⟨monC (Pi.single v₀ 1), ⟨Pi.single v₀ 1, rfl⟩, ?_⟩
    have heval : ∀ y : V → I01, monC (Pi.single v₀ 1) y = (y v₀).1 := fun y => by
      change ∏ v : V, ((y v).1) ^ (Pi.single v₀ 1 v) = (y v₀).1
      rw [Finset.prod_eq_single v₀]
      · simp
      · intro v _ hvv₀; simp [Pi.single_eq_of_ne hvv₀]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rwa [heval, heval]
  have hM_eq : ∀ g ∈ M, ∫ y, g y ∂P' = ∫ y, g y ∂Q' := by
    rintro _ ⟨k, rfl⟩
    rw [integral_map hto_cont.measurable.aemeasurable (monC k).continuous.aestronglyMeasurable,
      integral_map hto_cont.measurable.aemeasurable (monC k).continuous.aestronglyMeasurable]
    exact hmon_eq k
  have hcube_eq := integral_eq_of_submonoid_separatesPoints P' Q' M hsep hM_eq
    (f ∘ fromCube) (hf.comp hfrom_cont)
  rw [integral_map hto_cont.measurable.aemeasurable (hf.comp hfrom_cont).aestronglyMeasurable,
    integral_map hto_cont.measurable.aemeasurable (hf.comp hfrom_cont).aestronglyMeasurable] at hcube_eq
  have hP_f : ∫ x, (f ∘ fromCube) (toCube x) ∂P = ∫ x, f x ∂P :=
    integral_congr_ae (hP01.mono fun x hx => by
      dsimp only [Function.comp_apply]
      exact congrArg f (funext fun v => clamp01_eq_of_mem (hx v).1 (hx v).2))
  have hQ_f : ∫ x, (f ∘ fromCube) (toCube x) ∂Q = ∫ x, f x ∂Q :=
    integral_congr_ae (hQ01.mono fun x hx => by
      dsimp only [Function.comp_apply]
      exact congrArg f (funext fun v => clamp01_eq_of_mem (hx v).1 (hx v).2))
  rwa [hP_f, hQ_f] at hcube_eq

/-! ### 3. Ising and Planar Charge Covariance & Coupling/Field Monotonicity -/

/-- Raising nonnegative couplings `J` and nonnegative fields `h` increases `<σ_A>` in finite Ising. -/
theorem ising_mono_coupling_field {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J₁ J₂ : Sym2 V → ℝ) (h₁ h₂ : V → ℝ)
    (hJ₁ : ∀ e ∈ E, 0 ≤ J₁ e) (hJ : ∀ e ∈ E, J₁ e ≤ J₂ e)
    (hh₁ : ∀ v : V, 0 ≤ h₁ v) (hh : ∀ v : V, h₁ v ≤ h₂ v) (A : Finset V) :
    isingExpect E J₁ h₁ (spinProd A) ≤ isingExpect E J₂ h₂ (spinProd A) := by
  let Jt : ℝ → Sym2 V → ℝ := fun t e => (1 - t) * J₁ e + t * J₂ e
  let ht : ℝ → V → ℝ := fun t v => (1 - t) * h₁ v + t * h₂ v
  let D : (V → Bool) → ℝ := fun σ =>
    (∑ e ∈ E, (J₂ e - J₁ e) * edgeSpin σ e) + ∑ v : V, (h₂ v - h₁ v) * isingSpin (σ v)
  let N : ℝ → ℝ := fun t => ∑ σ : V → Bool, isingWeight E (Jt t) (ht t) σ * spinProd A σ
  let Z : ℝ → ℝ := fun t => isingZ E (Jt t) (ht t)
  let φ : ℝ → ℝ := fun t => isingExpect E (Jt t) (ht t) (spinProd A)
  have hderiv_H : ∀ (t : ℝ) (σ : V → Bool),
      HasDerivAt (fun s => isingEnergy E (Jt s) (ht s) σ) (D σ) t := by
    intro t σ
    unfold isingEnergy
    have hE' : HasDerivAt (fun s => ∑ e ∈ E, Jt s e * edgeSpin σ e)
        (∑ e ∈ E, (J₂ e - J₁ e) * edgeSpin σ e) t := by
      refine HasDerivAt.fun_sum fun e _ => ?_
      have hlin : HasDerivAt (fun s => (1 - s) * J₁ e + s * J₂ e) (J₂ e - J₁ e) t := by
        have h1 : HasDerivAt (fun s : ℝ => (1 - s) * J₁ e) (-J₁ e) t := by
          simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const (J₁ e)
        have h2 : HasDerivAt (fun s : ℝ => s * J₂ e) (J₂ e) t := by
          simpa using (hasDerivAt_id t).mul_const (J₂ e)
        convert h1.add h2 using 1; ring
      exact hlin.mul_const (edgeSpin σ e)
    have hV' : HasDerivAt (fun s => ∑ v : V, ht s v * isingSpin (σ v))
        (∑ v : V, (h₂ v - h₁ v) * isingSpin (σ v)) t := by
      refine HasDerivAt.fun_sum fun v _ => ?_
      have hlin : HasDerivAt (fun s => (1 - s) * h₁ v + s * h₂ v) (h₂ v - h₁ v) t := by
        have h1 : HasDerivAt (fun s : ℝ => (1 - s) * h₁ v) (-h₁ v) t := by
          simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const (h₁ v)
        have h2 : HasDerivAt (fun s : ℝ => s * h₂ v) (h₂ v) t := by
          simpa using (hasDerivAt_id t).mul_const (h₂ v)
        convert h1.add h2 using 1; ring
      exact hlin.mul_const (isingSpin (σ v))
    exact hE'.add hV'
  have hderiv_N : ∀ t : ℝ, HasDerivAt N
      (∑ σ : V → Bool, isingWeight E (Jt t) (ht t) σ * D σ * spinProd A σ) t := fun t => by
    change HasDerivAt (fun s => ∑ σ : V → Bool, Real.exp (isingEnergy E (Jt s) (ht s) σ) * spinProd A σ)
      (∑ σ : V → Bool, Real.exp (isingEnergy E (Jt t) (ht t) σ) * D σ * spinProd A σ) t
    exact HasDerivAt.fun_sum (u := (Finset.univ : Finset (V → Bool))) fun σ _ =>
      ((hderiv_H t σ).exp).mul_const (spinProd A σ)
  have hderiv_Z : ∀ t : ℝ, HasDerivAt Z
      (∑ σ : V → Bool, isingWeight E (Jt t) (ht t) σ * D σ) t := fun t => by
    change HasDerivAt (fun s => ∑ σ : V → Bool, Real.exp (isingEnergy E (Jt s) (ht s) σ))
      (∑ σ : V → Bool, Real.exp (isingEnergy E (Jt t) (ht t) σ) * D σ) t
    exact HasDerivAt.fun_sum (u := (Finset.univ : Finset (V → Bool))) fun σ _ =>
      (hderiv_H t σ).exp
  have hderiv_φ : ∀ t : ℝ, HasDerivAt φ
      (isingExpect E (Jt t) (ht t) (fun σ => D σ * spinProd A σ) -
        isingExpect E (Jt t) (ht t) D * isingExpect E (Jt t) (ht t) (spinProd A)) t := by
    intro t
    have hZpos : Z t ≠ 0 := (isingZ_pos E (Jt t) (ht t)).ne'
    refine ((hderiv_N t).div (hderiv_Z t) hZpos).congr_deriv ?_
    unfold isingExpect
    change ((∑ σ, isingWeight E (Jt t) (ht t) σ * D σ * spinProd A σ) * Z t -
        N t * ∑ σ, isingWeight E (Jt t) (ht t) σ * D σ) / (Z t) ^ 2 =
      (∑ σ, isingWeight E (Jt t) (ht t) σ * (D σ * spinProd A σ)) / Z t -
        ((∑ σ, isingWeight E (Jt t) (ht t) σ * D σ) / Z t) * (N t / Z t)
    have heq : (∑ σ, isingWeight E (Jt t) (ht t) σ * (D σ * spinProd A σ)) =
        (∑ σ, isingWeight E (Jt t) (ht t) σ * D σ * spinProd A σ) :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [heq]; field_simp [hZpos]
  have hlin_sum : ∀ (J' : Sym2 V → ℝ) (h' : V → ℝ) (g : (V → Bool) → ℝ),
      isingExpect E J' h' (fun σ => D σ * g σ) =
        (∑ e ∈ E, (J₂ e - J₁ e) * isingExpect E J' h' (fun σ => edgeSpin σ e * g σ)) +
        (∑ v : V, (h₂ v - h₁ v) * isingExpect E J' h' (fun σ => isingSpin (σ v) * g σ)) := by
    intro J' h' g
    unfold isingExpect
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div, ← Finset.sum_div, ← add_div]
    congr 1
    dsimp only [D]
    simp only [mul_add, add_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_add_distrib]
    congr 1 <;>
      (rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  have hmono : MonotoneOn φ (Set.Icc (0 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact fun t _ => (hderiv_φ t).continuousAt.continuousWithinAt
    · exact fun t _ => (hderiv_φ t).differentiableAt.differentiableWithinAt
    · intro t ht_mem
      have ht0 : 0 ≤ t := (interior_subset ht_mem).1
      have ht1 : t ≤ 1 := (interior_subset ht_mem).2
      rw [(hderiv_φ t).deriv]
      have hJt_nn : ∀ e ∈ E, 0 ≤ Jt t e := fun e he => by dsimp [Jt]; nlinarith [hJ₁ e he, hJ e he]
      have hht_nn : ∀ v : V, 0 ≤ ht t v := fun v => by dsimp [ht]; nlinarith [hh₁ v, hh v]
      have h1 := hlin_sum (Jt t) (ht t) (spinProd A)
      have h2 := hlin_sum (Jt t) (ht t) (fun _ => 1)
      simp_rw [mul_one] at h2
      rw [h1, h2, add_mul, Finset.sum_mul, Finset.sum_mul]
      have hrew :
          ((∑ e ∈ E, (J₂ e - J₁ e) * isingExpect E (Jt t) (ht t) (fun σ => edgeSpin σ e * spinProd A σ)) +
           (∑ v : V, (h₂ v - h₁ v) * isingExpect E (Jt t) (ht t) (fun σ => isingSpin (σ v) * spinProd A σ))) -
          ((∑ e ∈ E, (J₂ e - J₁ e) * isingExpect E (Jt t) (ht t) (fun σ => edgeSpin σ e) *
              isingExpect E (Jt t) (ht t) (spinProd A)) +
           (∑ v : V, (h₂ v - h₁ v) * isingExpect E (Jt t) (ht t) (fun σ => isingSpin (σ v)) *
              isingExpect E (Jt t) (ht t) (spinProd A))) =
          (∑ e ∈ E, (J₂ e - J₁ e) *
            (isingExpect E (Jt t) (ht t) (fun σ => edgeSpin σ e * spinProd A σ) -
             isingExpect E (Jt t) (ht t) (fun σ => edgeSpin σ e) *
               isingExpect E (Jt t) (ht t) (spinProd A))) +
          (∑ v : V, (h₂ v - h₁ v) *
            (isingExpect E (Jt t) (ht t) (fun σ => isingSpin (σ v) * spinProd A σ) -
             isingExpect E (Jt t) (ht t) (fun σ => isingSpin (σ v)) *
               isingExpect E (Jt t) (ht t) (spinProd A))) := by
        simp_rw [mul_sub, mul_assoc, Finset.sum_sub_distrib]; ring
      rw [hrew]
      refine add_nonneg (Finset.sum_nonneg fun e he => mul_nonneg (sub_nonneg.mpr (hJ e he)) ?_)
        (Finset.sum_nonneg fun v _ => mul_nonneg (sub_nonneg.mpr (hh v)) ?_)
      · induction e using Sym2.ind with
        | _ u w =>
          by_cases huw : u = w
          · subst huw
            have he1 : ∀ σ : V → Bool, edgeSpin σ s(u, u) = 1 := fun σ => by
              rw [edgeSpin_mk, isingSpin_mul_self]
            have hc1 : isingExpect E (Jt t) (ht t) (fun _ => (1 : ℝ)) = 1 := by
              unfold isingExpect
              simp only [mul_one]
              exact div_self (isingZ_pos E (Jt t) (ht t)).ne'
            simp_rw [he1, one_mul, hc1, one_mul, sub_self]; exact le_rfl
          · have he2 : ∀ σ : V → Bool, edgeSpin σ s(u, w) = spinProd {u, w} σ := fun σ => by
              rw [edgeSpin_eq_spinProd, ite_eq_right_iff.mpr (fun h => (huw h).elim)]
            simp_rw [he2]
            exact sub_nonneg.mpr (ising_griffiths_second E (Jt t) (ht t) hJt_nn hht_nn {u, w} A)
      · have hv1 : ∀ σ : V → Bool, isingSpin (σ v) = spinProd {v} σ := fun σ => by simp [spinProd]
        simp_rw [hv1]
        exact sub_nonneg.mpr (ising_griffiths_second E (Jt t) (ht t) hJt_nn hht_nn {v} A)
  simpa [φ, Jt, ht] using hmono (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) zero_le_one

section PlanarGeneralCov

private abbrev S1Id : Type := AddCircle (2 * Real.pi)

local instance fact_two_pi_pos_id : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private def cCos (z : S1Id) : ℝ := Real.cos_periodic.lift z
private def cSin (z : S1Id) : ℝ := Real.sin_periodic.lift z

@[simp] private lemma cCos_coe (x : ℝ) : cCos (x : S1Id) = Real.cos x := rfl
@[simp] private lemma cSin_coe (x : ℝ) : cSin (x : S1Id) = Real.sin x := rfl

private lemma cont_cCos : Continuous cCos := Real.continuous_cos.quotient_liftOn' _
private lemma cont_cSin : Continuous cSin := Real.continuous_sin.quotient_liftOn' _

private lemma cCos_neg (z : S1Id) : cCos (-z) = cCos z := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [← QuotientAddGroup.mk_neg, cCos_coe, cCos_coe, Real.cos_neg]

private lemma abs_cCos_le_one (z : S1Id) : |cCos z| ≤ 1 := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z; exact Real.abs_cos_le_one x

private lemma abs_cSin_le_one (z : S1Id) : |cSin z| ≤ 1 := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z; exact Real.abs_sin_le_one x

private lemma cCos_sub_add_cCos_add (a b : S1Id) :
    cCos (a - b) + cCos (a + b) = 2 * cCos a * cCos b := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective b
  rw [← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_add,
    cCos_coe, cCos_coe, cCos_coe, cCos_coe, Real.cos_sub, Real.cos_add]; ring

private lemma cCos_sub_sub_cCos_add (a b : S1Id) :
    cCos (a - b) - cCos (a + b) = 2 * cSin a * cSin b := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective b
  rw [← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_add,
    cCos_coe, cCos_coe, cSin_coe, cSin_coe, Real.cos_sub, Real.cos_add]; ring

instance circleAngleLaw_isProb_id : IsProbabilityMeasure circleAngleLaw := by
  refine ⟨?_⟩
  rw [circleAngleLaw, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
    smul_eq_mul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
      ENNReal.ofReal_ne_top]

instance angleProdMeasure_isProb_id (W : Type*) [Fintype W] :
    IsProbabilityMeasure (angleProdMeasure W) := by
  unfold angleProdMeasure; infer_instance

private def torusMeasId (W : Type*) [Fintype W] : Measure (W → S1Id) :=
  Measure.pi (fun _ : W => AddCircle.haarAddCircle (T := 2 * Real.pi))

private instance torusMeasId_isProb (W : Type*) [Fintype W] :
    IsProbabilityMeasure (torusMeasId W) := by
  unfold torusMeasId; infer_instance

private lemma mp_toTorusId (W : Type*) [Fintype W] :
    MeasurePreserving (fun (θ : W → ℝ) (v : W) => (θ v : S1Id))
      (angleProdMeasure W) (torusMeasId W) := by
  refine measurePreserving_pi _ _ fun _ => ⟨AddCircle.measurable_mk', ?_⟩
  rw [circleAngleLaw, Measure.map_smul _ AddCircle.measurable_mk'.aemeasurable,
    Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi)).symm]
  have hmk := (AddCircle.measurePreserving_mk (2 * Real.pi) 0).map_eq
  rw [zero_add] at hmk
  rw [hmk, AddCircle.volume_eq_smul_haarAddCircle, smul_smul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne' ENNReal.ofReal_ne_top,
    one_smul]

private lemma int_toTorusId {W : Type*} [Fintype W] {f : (W → S1Id) → ℝ} (hf : Continuous f) :
    ∫ θ, f (fun v => (θ v : S1Id)) ∂(angleProdMeasure W) = ∫ z, f z ∂(torusMeasId W) := by
  have hmp := mp_toTorusId W
  have hmap := integral_map (μ := angleProdMeasure W) hmp.measurable.aemeasurable
    (f := f) (by rw [hmp.map_eq]; exact hf.aestronglyMeasurable)
  rw [hmp.map_eq] at hmap; exact hmap.symm

private lemma mp_rot1dId :
    MeasurePreserving (fun p : S1Id × S1Id => (p.1 - p.2, p.1 + p.2))
      ((AddCircle.haarAddCircle (T := 2 * Real.pi)).prod
        (AddCircle.haarAddCircle (T := 2 * Real.pi)))
      ((AddCircle.haarAddCircle (T := 2 * Real.pi)).prod
        (AddCircle.haarAddCircle (T := 2 * Real.pi))) := by
  let σ : Measure S1Id := AddCircle.haarAddCircle (T := 2 * Real.pi)
  let μ : Measure (S1Id × S1Id) := σ.prod σ
  let rot : S1Id × S1Id → S1Id × S1Id := fun p => (p.1 - p.2, p.1 + p.2)
  have hrot_meas : Measurable rot :=
    ((continuous_fst.sub continuous_snd).prodMk (continuous_fst.add continuous_snd)).measurable
  have hrot_surj : Function.Surjective rot := by
    rintro ⟨a, b⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective b
    refine ⟨((((x + y) / 2 : ℝ) : S1Id), (((y - x) / 2 : ℝ) : S1Id)), Prod.ext ?_ ?_⟩
    · dsimp [rot]; rw [← QuotientAddGroup.mk_sub]; congr 1; ring
    · dsimp [rot]; rw [← QuotientAddGroup.mk_add]; congr 1; ring
  have hinv : Measure.IsAddLeftInvariant (μ.map rot) := by
    refine ⟨fun g => ?_⟩
    obtain ⟨x, rfl⟩ := hrot_surj g
    have hm1 : Measurable (rot x + ·) := (continuous_const.add continuous_id).measurable
    have hm2 : Measurable (x + ·) := (continuous_const.add continuous_id).measurable
    rw [Measure.map_map hm1 hrot_meas]
    have hcomp : (rot x + ·) ∘ rot = rot ∘ (x + ·) := by
      funext y; refine Prod.ext ?_ ?_ <;> dsimp [rot] <;> abel
    rw [hcomp, ← Measure.map_map hrot_meas hm2, map_add_left_eq_self μ x]
  refine ⟨hrot_meas, ?_⟩
  change μ.map rot = μ
  have h_smul := Measure.isAddInvariant_eq_smul_of_compactSpace (μ.map rot) μ
  have h_univ := congrArg (fun ν : Measure (S1Id × S1Id) => ν Set.univ) h_smul
  rw [measure_univ, Measure.coe_nnreal_smul_apply, measure_univ, mul_one] at h_univ
  rw [h_smul, ← Measure.coe_nnreal_smul, ← h_univ, one_smul]

private lemma int_twoReplicaId {W : Type*} [Fintype W]
    {K : (W → S1Id) × (W → S1Id) → ℝ} (hK : Continuous K) :
    ∫ p, K p ∂((torusMeasId W).prod (torusMeasId W)) =
      ∫ p, K (p.1 - p.2, p.1 + p.2) ∂((torusMeasId W).prod (torusMeasId W)) := by
  let σ : Measure S1Id := AddCircle.haarAddCircle (T := 2 * Real.pi)
  let rot1 : S1Id × S1Id → S1Id × S1Id := fun p => (p.1 - p.2, p.1 + p.2)
  have hE : MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow S1Id S1Id W)
      (Measure.pi fun _ : W => σ.prod σ) ((torusMeasId W).prod (torusMeasId W)) :=
    measurePreserving_arrowProdEquivProdArrow S1Id S1Id W (fun _ => σ) (fun _ => σ)
  have hPi : MeasurePreserving (fun (f : W → S1Id × S1Id) (v : W) => rot1 (f v))
      (Measure.pi fun _ : W => σ.prod σ) (Measure.pi fun _ : W => σ.prod σ) :=
    measurePreserving_pi _ _ (fun _ => mp_rot1dId)
  have hmp : MeasurePreserving (fun p : (W → S1Id) × (W → S1Id) => (p.1 - p.2, p.1 + p.2))
      ((torusMeasId W).prod (torusMeasId W)) ((torusMeasId W).prod (torusMeasId W)) := by
    have hcomp : ((MeasurableEquiv.arrowProdEquivProdArrow S1Id S1Id W : (W → S1Id × S1Id) → _) ∘
        (fun (f : W → S1Id × S1Id) (v : W) => rot1 (f v)) ∘
        (MeasurableEquiv.arrowProdEquivProdArrow S1Id S1Id W).symm) =
        fun p : (W → S1Id) × (W → S1Id) => (p.1 - p.2, p.1 + p.2) := by
      funext p; exact Prod.ext (funext fun _ => rfl) (funext fun _ => rfl)
    rw [← hcomp]; exact (hE.comp hPi).comp hE.symm
  have hmap := integral_map (μ := (torusMeasId W).prod (torusMeasId W))
    hmp.measurable.aemeasurable (f := K) (by rw [hmp.map_eq]; exact hK.aestronglyMeasurable)
  rw [hmp.map_eq] at hmap; exact hmap

private def tEdgeCos {W : Type*} (z : W → S1Id) : Sym2 W → ℝ :=
  Sym2.lift ⟨fun u v => cCos (z u - z v), fun u v => by dsimp; rw [← cCos_neg, neg_sub]⟩

private lemma cont_tEdgeCos {W : Type*} (e : Sym2 W) :
    Continuous (fun z : W → S1Id => tEdgeCos z e) :=
  Sym2.ind (fun u w => cont_cCos.comp ((continuous_apply u).sub (continuous_apply w))) e

private lemma abs_tEdgeCos_le_one {W : Type*} (z : W → S1Id) (e : Sym2 W) :
    |tEdgeCos z e| ≤ 1 :=
  Sym2.ind (fun u w => abs_cCos_le_one (z u - z w)) e

private def tEnergy {V : Type*} [Fintype V] (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (h α : V → ℝ) (z : V → S1Id) : ℝ :=
  (∑ e ∈ E, J e * tEdgeCos z e) + ∑ v : V, h v * cCos (z v - (α v : S1Id))

private lemma cont_tEnergy {V : Type*} [Fintype V] (E : Finset (Sym2 V))
    (J : Sym2 V → ℝ) (h α : V → ℝ) : Continuous (tEnergy E J h α) :=
  (continuous_finsetSum E fun e _ => continuous_const.mul (cont_tEdgeCos e)).add
    (continuous_finsetSum Finset.univ fun v _ =>
      continuous_const.mul (cont_cCos.comp ((continuous_apply v).sub continuous_const)))

private lemma tEnergy_coe {V : Type*} [Fintype V] (E : Finset (Sym2 V))
    (J : Sym2 V → ℝ) (h α : V → ℝ) (θ : V → ℝ) :
    tEnergy E J h α (fun v => (θ v : S1Id)) = planarEnergy E J h α θ := by
  unfold tEnergy planarEnergy
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun e _ => ?_) (Finset.sum_congr rfl fun v _ => ?_)
  · refine Sym2.ind (fun u w => ?_) e
    change J s(u, w) * cCos ((θ u : S1Id) - (θ w : S1Id)) = J s(u, w) * Real.cos (θ u - θ w)
    rw [← QuotientAddGroup.mk_sub, cCos_coe]
  · change h v * cCos ((θ v : S1Id) - (α v : S1Id)) = h v * Real.cos (θ v - α v)
    rw [← QuotientAddGroup.mk_sub, cCos_coe]

/-- Strict positivity of `planarZ E J h α` for arbitrary `J, h, α`. -/
theorem planarZ_pos_all {V : Type*} [Fintype V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h α : V → ℝ) :
    0 < planarZ E J h α := by
  unfold planarZ
  let fT : (V → S1Id) → ℝ := fun z => Real.exp (tEnergy E J h α z)
  have hfT : Continuous fT := Real.continuous_exp.comp (cont_tEnergy E J h α)
  have hfun : (fun θ : V → ℝ => Real.exp (planarEnergy E J h α θ)) =
      fun θ => fT (fun v => (θ v : S1Id)) := by
    funext θ; dsimp [fT]; rw [tEnergy_coe]
  rw [hfun, int_toTorusId hfT]
  exact integral_exp_pos (hfT.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

/-- General Planar Ginibre II for arbitrary integer charge profiles `k₁, k₂ : V → ℤ`:
`⟨cos(k₁ · θ)⟩ ⟨cos(k₂ · θ)⟩ ≤ ⟨cos(k₁ · θ) cos(k₂ · θ)⟩` when `J ≥ 0, h ≥ 0, α = 0`. -/
theorem planar_charge_cov_nonneg {V : Type*} [Fintype V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (hh : ∀ v : V, 0 ≤ h v) (k₁ k₂ : V → ℤ) :
    planarExpect E J h 0 (fun θ => Real.cos (∑ v : V, (k₁ v : ℝ) * θ v)) *
      planarExpect E J h 0 (fun θ => Real.cos (∑ v : V, (k₂ v : ℝ) * θ v)) ≤
    planarExpect E J h 0
      (fun θ => Real.cos (∑ v : V, (k₁ v : ℝ) * θ v) * Real.cos (∑ v : V, (k₂ v : ℝ) * θ v)) := by
  let μT : Measure (V → S1Id) := torusMeasId V
  let ν : Measure ((V → S1Id) × (V → S1Id)) := μT.prod μT
  let e₀ : (V → S1Id) → ℝ := fun z => Real.exp (tEnergy E J h 0 z)
  let S₁ : (V → S1Id) → S1Id := fun z => ∑ v : V, k₁ v • z v
  let S₂ : (V → S1Id) → S1Id := fun z => ∑ v : V, k₂ v • z v
  let a : (V → S1Id) → ℝ := fun z => cCos (S₁ z)
  let b : (V → S1Id) → ℝ := fun z => cCos (S₂ z)
  have he₀_cont : Continuous e₀ := Real.continuous_exp.comp (cont_tEnergy E J h 0)
  have hS₁_cont : Continuous S₁ :=
    continuous_finsetSum Finset.univ fun v _ => (continuous_zsmul (k₁ v)).comp (continuous_apply v)
  have hS₂_cont : Continuous S₂ :=
    continuous_finsetSum Finset.univ fun v _ => (continuous_zsmul (k₂ v)).comp (continuous_apply v)
  have ha_cont : Continuous a := cont_cCos.comp hS₁_cont
  have hb_cont : Continuous b := cont_cCos.comp hS₂_cont
  have hcoe_sum : ∀ (k : V → ℤ) (θ : V → ℝ),
      ((∑ v : V, (k v : ℝ) * θ v : ℝ) : S1Id) = ∑ v : V, k v • (θ v : S1Id) := by
    intro k θ
    let φ : ℝ →+ S1Id := QuotientAddGroup.mk' _
    change φ (∑ v : V, (k v : ℝ) * θ v) = ∑ v : V, k v • φ (θ v)
    rw [map_sum]; refine Finset.sum_congr rfl fun v _ => by rw [← zsmul_eq_mul, map_zsmul]
  have hZ_pos : 0 < planarZ E J h 0 := planarZ_pos_all E J h 0
  have hZ_eq : planarZ E J h 0 = ∫ z, e₀ z ∂μT := by
    unfold planarZ
    have hf : (fun θ : V → ℝ => Real.exp (planarEnergy E J h 0 θ)) =
        fun θ => e₀ (fun v => (θ v : S1Id)) := by funext θ; dsimp [e₀]; rw [tEnergy_coe]
    rw [hf]; exact int_toTorusId he₀_cont
  have hIa : (∫ θ, Real.exp (planarEnergy E J h 0 θ) *
      Real.cos (∑ v : V, (k₁ v : ℝ) * θ v) ∂(angleProdMeasure V)) = ∫ z, e₀ z * a z ∂μT := by
    have hf : (fun θ : V → ℝ => Real.exp (planarEnergy E J h 0 θ) *
        Real.cos (∑ v : V, (k₁ v : ℝ) * θ v)) =
        fun θ => (fun z => e₀ z * a z) (fun v => (θ v : S1Id)) := by
      funext θ; dsimp [e₀, a, S₁]; rw [tEnergy_coe, ← hcoe_sum, cCos_coe]
    rw [hf]; exact int_toTorusId (he₀_cont.mul ha_cont)
  have hIb : (∫ θ, Real.exp (planarEnergy E J h 0 θ) *
      Real.cos (∑ v : V, (k₂ v : ℝ) * θ v) ∂(angleProdMeasure V)) = ∫ z, e₀ z * b z ∂μT := by
    have hf : (fun θ : V → ℝ => Real.exp (planarEnergy E J h 0 θ) *
        Real.cos (∑ v : V, (k₂ v : ℝ) * θ v)) =
        fun θ => (fun z => e₀ z * b z) (fun v => (θ v : S1Id)) := by
      funext θ; dsimp [e₀, b, S₂]; rw [tEnergy_coe, ← hcoe_sum, cCos_coe]
    rw [hf]; exact int_toTorusId (he₀_cont.mul hb_cont)
  have hIab : (∫ θ, Real.exp (planarEnergy E J h 0 θ) *
      (Real.cos (∑ v : V, (k₁ v : ℝ) * θ v) * Real.cos (∑ v : V, (k₂ v : ℝ) * θ v))
      ∂(angleProdMeasure V)) = ∫ z, e₀ z * (a z * b z) ∂μT := by
    have hf : (fun θ : V → ℝ => Real.exp (planarEnergy E J h 0 θ) *
        (Real.cos (∑ v : V, (k₁ v : ℝ) * θ v) * Real.cos (∑ v : V, (k₂ v : ℝ) * θ v))) =
        fun θ => (fun z => e₀ z * (a z * b z)) (fun v => (θ v : S1Id)) := by
      funext θ; dsimp [e₀, a, b, S₁, S₂]; rw [tEnergy_coe, ← hcoe_sum, ← hcoe_sum, cCos_coe, cCos_coe]
    rw [hf]; exact int_toTorusId (he₀_cont.mul (ha_cont.mul hb_cont))
  let c : ↥E ⊕ V → ℝ
    | Sum.inl e => 2 * J e.1
    | Sum.inr v => 2 * h v
  let g : ↥E ⊕ V → (V → S1Id) → ℝ
    | Sum.inl e => fun z => tEdgeCos z e.1
    | Sum.inr v => fun z => cCos (z v)
  have hc_nn : ∀ i : ↥E ⊕ V, 0 ≤ c i := fun i => by
    cases i with
    | inl e => exact mul_nonneg zero_le_two (hJ e.1 e.2)
    | inr v => exact mul_nonneg zero_le_two (hh v)
  have hg_cont : ∀ i : ↥E ⊕ V, Continuous (g i) := fun i => by
    cases i with
    | inl e => exact cont_tEdgeCos e.1
    | inr v => exact cont_cCos.comp (continuous_apply v)
  have hg_le : ∀ (i : ↥E ⊕ V) (z : V → S1Id), |g i z| ≤ 1 := fun i z => by
    cases i with
    | inl e => exact abs_tEdgeCos_le_one z e.1
    | inr v => exact abs_cCos_le_one (z v)
  have hE_sum : ∀ z w : V → S1Id,
      tEnergy E J h 0 (z - w) + tEnergy E J h 0 (z + w) =
        ∑ i : ↥E ⊕ V, c i * g i z * g i w := by
    intro z w
    unfold tEnergy
    rw [Fintype.sum_sum_type]
    dsimp [c, g]
    rw [Finset.sum_attach E (fun e => 2 * J e * tEdgeCos z e * tEdgeCos w e), add_add_add_comm]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      refine Sym2.ind (fun u v => ?_) e
      change J s(u, v) * cCos ((z u - w u) - (z v - w v)) +
        J s(u, v) * cCos ((z u + w u) - (z v + w v)) =
        2 * J s(u, v) * cCos (z u - z v) * cCos (w u - w v)
      have h1 : (z u - w u) - (z v - w v) = (z u - z v) - (w u - w v) := by abel
      have h2 : (z u + w u) - (z v + w v) = (z u - z v) + (w u - w v) := by abel
      rw [h1, h2]
      have hid := cCos_sub_add_cCos_add (z u - z v) (w u - w v)
      linarith [congrArg (J s(u, v) * ·) hid]
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      change h v * cCos ((z v - w v) - (0 : S1Id)) + h v * cCos ((z v + w v) - (0 : S1Id)) =
        2 * h v * cCos (z v) * cCos (w v)
      rw [sub_zero, sub_zero]
      have hid := cCos_sub_add_cCos_add (z v) (w v)
      linarith [congrArg (h v * ·) hid]
  let F : (V → S1Id) → ℝ := fun z => cSin (S₁ z) * cSin (S₂ z)
  have hF_cont : Continuous F := (cont_cSin.comp hS₁_cont).mul (cont_cSin.comp hS₂_cont)
  have hF_le : ∀ z : V → S1Id, |F z| ≤ 1 := fun z => by
    dsimp [F]; rw [abs_mul]
    calc |cSin (S₁ z)| * |cSin (S₂ z)| ≤ 1 * 1 :=
          mul_le_mul (abs_cSin_le_one _) (abs_cSin_le_one _) (abs_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  have hker_nn : 0 ≤ ∫ p : (V → S1Id) × (V → S1Id),
      Real.exp (∑ i : ↥E ⊕ V, c i * g i p.1 * g i p.2) * (F p.1 * F p.2) ∂ν := by
    let X : (V → S1Id) × (V → S1Id) → ℝ := fun p => ∑ i : ↥E ⊕ V, c i * g i p.1 * g i p.2
    let B : ℝ := ∑ i : ↥E ⊕ V, c i
    have hB_nn : 0 ≤ B := Finset.sum_nonneg fun i _ => hc_nn i
    have hX_cont : Continuous X :=
      continuous_finsetSum Finset.univ fun i _ =>
        (continuous_const.mul ((hg_cont i).comp continuous_fst)).mul ((hg_cont i).comp continuous_snd)
    have hX_le : ∀ p, |X p| ≤ B := fun p => by
      calc |∑ i : ↥E ⊕ V, c i * g i p.1 * g i p.2|
          ≤ ∑ i : ↥E ⊕ V, |c i * g i p.1 * g i p.2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : ↥E ⊕ V, c i := Finset.sum_le_sum fun i _ => by
            rw [abs_mul, abs_mul, abs_of_nonneg (hc_nn i)]
            have h1 : c i * |g i p.1| ≤ c i * 1 := mul_le_mul_of_nonneg_left (hg_le i p.1) (hc_nn i)
            have h2 : (c i * |g i p.1|) * |g i p.2| ≤ (c i * 1) * 1 :=
              mul_le_mul h1 (hg_le i p.2) (abs_nonneg _) (by linarith [hc_nn i])
            linarith
    let Fn : ℕ → (V → S1Id) × (V → S1Id) → ℝ :=
      fun m p => (X p ^ m / (Nat.factorial m : ℝ)) * (F p.1 * F p.2)
    have hFn_cont : ∀ m : ℕ, Continuous (Fn m) := fun m =>
      ((hX_cont.pow m).div_const _).mul ((hF_cont.comp continuous_fst).mul (hF_cont.comp continuous_snd))
    have hFn_bound : ∀ (m : ℕ) p, ‖Fn m p‖ ≤ B ^ m / (Nat.factorial m : ℝ) := fun m p => by
      dsimp only [Fn]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.factorial m)), abs_mul]
      have hdiv : |X p| ^ m / (Nat.factorial m : ℝ) ≤ B ^ m / (Nat.factorial m : ℝ) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hX_le p) m) (Nat.cast_nonneg _)
      have hFF : |F p.1| * |F p.2| ≤ 1 := by
        calc |F p.1| * |F p.2| ≤ 1 * 1 := mul_le_mul (hF_le _) (hF_le _) (abs_nonneg _) zero_le_one
          _ = 1 := mul_one 1
      calc (|X p| ^ m / (Nat.factorial m : ℝ)) * (|F p.1| * |F p.2|)
          ≤ (B ^ m / (Nat.factorial m : ℝ)) * 1 :=
            mul_le_mul hdiv hFF (mul_nonneg (abs_nonneg _) (abs_nonneg _))
              (div_nonneg (pow_nonneg hB_nn m) (Nat.cast_nonneg _))
        _ = B ^ m / (Nat.factorial m : ℝ) := mul_one _
    have hFn_hasSum : ∀ p, HasSum (fun m : ℕ => Fn m p) (Real.exp (X p) * (F p.1 * F p.2)) := fun p => by
      rw [Real.exp_eq_exp_ℝ]
      exact (NormedSpace.expSeries_div_hasSum_exp (X p)).mul_right (F p.1 * F p.2)
    have hFn_int_nn : ∀ m : ℕ, 0 ≤ ∫ p, Fn m p ∂ν := fun m => by
      let term : (Fin m → ↥E ⊕ V) → (V → S1Id) × (V → S1Id) → ℝ := fun f p =>
        ((∏ r : Fin m, c (f r) * g (f r) p.1 * g (f r) p.2) / (Nat.factorial m : ℝ)) * (F p.1 * F p.2)
      have hFn_eq : Fn m = fun p => ∑ f : Fin m → ↥E ⊕ V, term f p := by
        funext p; dsimp only [Fn, X, term]; rw [Fintype.sum_pow, Finset.sum_div, Finset.sum_mul]
      rw [hFn_eq]
      dsimp only
      rw [integral_finsetSum (s := (Finset.univ : Finset (Fin m → ↥E ⊕ V))) (f := term)
        (fun f _ => (((continuous_finsetProd Finset.univ fun r _ =>
          (continuous_const.mul ((hg_cont (f r)).comp continuous_fst)).mul
            ((hg_cont (f r)).comp continuous_snd)).div_const _).mul
          ((hF_cont.comp continuous_fst).mul (hF_cont.comp continuous_snd))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))]
      refine Finset.sum_nonneg fun f _ => ?_
      let Cf : ℝ := (∏ r : Fin m, c (f r)) / (Nat.factorial m : ℝ)
      let Gf : (V → S1Id) → ℝ := fun z => (∏ r : Fin m, g (f r) z) * F z
      have hterm : term f = fun p => Cf * (Gf p.1 * Gf p.2) := by
        funext p; dsimp only [term, Cf, Gf]; rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]; ring
      rw [hterm, integral_const_mul, integral_prod_mul]
      exact mul_nonneg (div_nonneg (Finset.prod_nonneg fun r _ => hc_nn (f r)) (Nat.cast_nonneg _))
        (mul_self_nonneg _)
    have h_int_hasSum : HasSum (fun m : ℕ => ∫ p, Fn m p ∂ν)
        (∫ p, Real.exp (X p) * (F p.1 * F p.2) ∂ν) :=
      hasSum_integral_of_dominated_convergence (fun m _ => B ^ m / (Nat.factorial m : ℝ))
        (fun m => (hFn_cont m).aestronglyMeasurable)
        (fun m => Eventually.of_forall (hFn_bound m))
        (Eventually.of_forall fun _ => (NormedSpace.expSeries_div_hasSum_exp B).summable)
        (integrable_const _) (Eventually.of_forall hFn_hasSum)
    rw [← h_int_hasSum.tsum_eq]
    exact tsum_nonneg hFn_int_nn
  let K : (V → S1Id) × (V → S1Id) → ℝ := fun p =>
    Real.exp (tEnergy E J h 0 p.1 + tEnergy E J h 0 p.2) * ((a p.2 - a p.1) * (b p.2 - b p.1))
  have hK_cont : Continuous K :=
    (Real.continuous_exp.comp (((cont_tEnergy E J h 0).comp continuous_fst).add
      ((cont_tEnergy E J h 0).comp continuous_snd))).mul
      (((ha_cont.comp continuous_snd).sub (ha_cont.comp continuous_fst)).mul
        ((hb_cont.comp continuous_snd).sub (hb_cont.comp continuous_fst)))
  have hab_id : ∀ z w : V → S1Id, (a (z + w) - a (z - w)) * (b (z + w) - b (z - w)) = 4 * (F z * F w) := by
    intro z w
    have h1a : S₁ (z + w) = S₁ z + S₁ w := by
      dsimp [S₁]; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => smul_add _ _ _
    have h1s : S₁ (z - w) = S₁ z - S₁ w := by
      dsimp [S₁]; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => smul_sub _ _ _
    have h2a : S₂ (z + w) = S₂ z + S₂ w := by
      dsimp [S₂]; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => smul_add _ _ _
    have h2s : S₂ (z - w) = S₂ z - S₂ w := by
      dsimp [S₂]; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => smul_sub _ _ _
    have ha_d : a (z + w) - a (z - w) = -(2 * cSin (S₁ z) * cSin (S₁ w)) := by
      dsimp [a]; rw [h1a, h1s]; linarith [cCos_sub_sub_cCos_add (S₁ z) (S₁ w)]
    have hb_d : b (z + w) - b (z - w) = -(2 * cSin (S₂ z) * cSin (S₂ w)) := by
      dsimp [b]; rw [h2a, h2s]; linarith [cCos_sub_sub_cCos_add (S₂ z) (S₂ w)]
    rw [ha_d, hb_d]; dsimp [F]; ring
  have hK_rot : (fun p : (V → S1Id) × (V → S1Id) => K (p.1 - p.2, p.1 + p.2)) =
      fun p => 4 * (Real.exp (∑ i : ↥E ⊕ V, c i * g i p.1 * g i p.2) * (F p.1 * F p.2)) := by
    funext p; dsimp [K]; rw [hE_sum, hab_id]; ring
  let f1 : (V → S1Id) × (V → S1Id) → ℝ := fun p => (e₀ p.1 * (a p.1 * b p.1)) * e₀ p.2
  let f2 : (V → S1Id) × (V → S1Id) → ℝ := fun p => e₀ p.1 * (e₀ p.2 * (a p.2 * b p.2))
  let f3 : (V → S1Id) × (V → S1Id) → ℝ := fun p => (e₀ p.1 * a p.1) * (e₀ p.2 * b p.2)
  let f4 : (V → S1Id) × (V → S1Id) → ℝ := fun p => (e₀ p.1 * b p.1) * (e₀ p.2 * a p.2)
  have hf1 : Integrable f1 ν := (((he₀_cont.mul (ha_cont.mul hb_cont)).comp continuous_fst).mul
    (he₀_cont.comp continuous_snd)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf2 : Integrable f2 ν := ((he₀_cont.comp continuous_fst).mul
    ((he₀_cont.mul (ha_cont.mul hb_cont)).comp continuous_snd)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hf3 : Integrable f3 ν := (((he₀_cont.mul ha_cont).comp continuous_fst).mul
    ((he₀_cont.mul hb_cont).comp continuous_snd)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hf4 : Integrable f4 ν := (((he₀_cont.mul hb_cont).comp continuous_fst).mul
    ((he₀_cont.mul ha_cont).comp continuous_snd)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hK_eq : K = fun p => (f1 p + f2 p) - (f3 p + f4 p) := by
    funext p; dsimp [K, f1, f2, f3, f4, e₀]; rw [Real.exp_add]; ring
  have hK_int : ∫ p, K p ∂ν =
      2 * ((∫ z, e₀ z * (a z * b z) ∂μT) * (∫ z, e₀ z ∂μT) -
        (∫ z, e₀ z * a z ∂μT) * (∫ z, e₀ z * b z ∂μT)) := by
    rw [hK_eq]
    dsimp only
    rw [integral_sub (f := fun p => f1 p + f2 p) (g := fun p => f3 p + f4 p) (hf1.add hf2) (hf3.add hf4),
      integral_add (f := f1) (g := f2) hf1 hf2, integral_add (f := f3) (g := f4) hf3 hf4]
    dsimp [f1, f2, f3, f4, ν]
    rw [integral_prod_mul (μ := μT) (ν := μT) (fun z => e₀ z * (a z * b z)) e₀,
      integral_prod_mul (μ := μT) (ν := μT) e₀ (fun z => e₀ z * (a z * b z)),
      integral_prod_mul (μ := μT) (ν := μT) (fun z => e₀ z * a z) (fun z => e₀ z * b z),
      integral_prod_mul (μ := μT) (ν := μT) (fun z => e₀ z * b z) (fun z => e₀ z * a z)]
    ring
  have h_nn : 0 ≤ 2 * ((∫ z, e₀ z * (a z * b z) ∂μT) * (∫ z, e₀ z ∂μT) -
      (∫ z, e₀ z * a z ∂μT) * (∫ z, e₀ z * b z ∂μT)) := by
    rw [← hK_int, int_twoReplicaId hK_cont, hK_rot, integral_const_mul]
    exact mul_nonneg (by norm_num) hker_nn
  unfold planarExpect
  rw [hIa, hIb, hIab, hZ_eq]
  have hZ_pos' : 0 < ∫ z, e₀ z ∂μT := hZ_eq ▸ hZ_pos
  have hZ2_pos : 0 < 2 * ((∫ z, e₀ z ∂μT) * (∫ z, e₀ z ∂μT)) :=
    mul_pos two_pos (mul_pos hZ_pos' hZ_pos')
  refine le_of_mul_le_mul_right ?_ hZ2_pos
  have h1 : (((∫ z, e₀ z * a z ∂μT) / (∫ z, e₀ z ∂μT)) *
      ((∫ z, e₀ z * b z ∂μT) / (∫ z, e₀ z ∂μT))) * (2 * ((∫ z, e₀ z ∂μT) * (∫ z, e₀ z ∂μT))) =
      2 * ((∫ z, e₀ z * a z ∂μT) * (∫ z, e₀ z * b z ∂μT)) := by
    field_simp [hZ_pos'.ne']
  have h2 : ((∫ z, e₀ z * (a z * b z) ∂μT) / (∫ z, e₀ z ∂μT)) *
      (2 * ((∫ z, e₀ z ∂μT) * (∫ z, e₀ z ∂μT))) =
      2 * ((∫ z, e₀ z * (a z * b z) ∂μT) * (∫ z, e₀ z ∂μT)) := by
    field_simp [hZ_pos'.ne']
  linarith

/-- Raising nonnegative couplings `J` and nonnegative fields `h` increases every aligned planar
cosine moment `⟨cos(k · θ)⟩_{J, h, 0}`. -/
theorem planar_cos_mono_coupling_field {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J₁ J₂ : Sym2 V → ℝ) (h₁ h₂ : V → ℝ)
    (hJ₁ : ∀ e ∈ E, 0 ≤ J₁ e) (hJ : ∀ e ∈ E, J₁ e ≤ J₂ e)
    (hh₁ : ∀ v : V, 0 ≤ h₁ v) (hh : ∀ v : V, h₁ v ≤ h₂ v) (k : V → ℤ) :
    planarExpect E J₁ h₁ 0 (fun θ => Real.cos (∑ v : V, (k v : ℝ) * θ v)) ≤
      planarExpect E J₂ h₂ 0 (fun θ => Real.cos (∑ v : V, (k v : ℝ) * θ v)) := by
  let Jt : ℝ → Sym2 V → ℝ := fun t e => (1 - t) * J₁ e + t * J₂ e
  let ht : ℝ → V → ℝ := fun t v => (1 - t) * h₁ v + t * h₂ v
  let obs : (V → ℝ) → ℝ := fun θ => Real.cos (∑ v : V, (k v : ℝ) * θ v)
  let D : (V → ℝ) → ℝ := fun θ =>
    (∑ e ∈ E, (J₂ e - J₁ e) * edgeCos θ e) + ∑ v : V, (h₂ v - h₁ v) * Real.cos (θ v)
  have hobs_cont : Continuous obs :=
    Real.continuous_cos.comp (continuous_finsetSum _ fun v _ =>
      continuous_const.mul (continuous_apply v))
  have hD_cont : Continuous D :=
    (continuous_finsetSum E fun e _ => continuous_const.mul
      (Sym2.ind (fun u w => Real.continuous_cos.comp ((continuous_apply u).sub (continuous_apply w))) e)).add
    (continuous_finsetSum Finset.univ fun v _ =>
      continuous_const.mul (Real.continuous_cos.comp (continuous_apply v)))
  let B_E : ℝ := (∑ e ∈ E, (|J₁ e| + |J₂ e|)) + ∑ v : V, (|h₁ v| + |h₂ v|)
  let B_D : ℝ := (∑ e ∈ E, |J₂ e - J₁ e|) + ∑ v : V, |h₂ v - h₁ v|
  have hE_cont : ∀ t : ℝ, Continuous (planarEnergy E (Jt t) (ht t) 0) := fun _ =>
    (continuous_finsetSum E fun e _ => continuous_const.mul
      (Sym2.ind (fun u w => Real.continuous_cos.comp ((continuous_apply u).sub (continuous_apply w))) e)).add
    (continuous_finsetSum Finset.univ fun v _ =>
      continuous_const.mul (Real.continuous_cos.comp ((continuous_apply v).sub continuous_const)))
  have hE_bd : ∀ t ∈ Set.Icc (-1 : ℝ) 2, ∀ θ : V → ℝ,
      |planarEnergy E (Jt t) (ht t) 0 θ| ≤ 3 * B_E := by
    intro t ht_mem θ
    unfold planarEnergy
    have ht1 : |1 - t| ≤ 3 := by rw [abs_le]; constructor <;> linarith [ht_mem.1, ht_mem.2]
    have ht2 : |t| ≤ 3 := by rw [abs_le]; constructor <;> linarith [ht_mem.1, ht_mem.2]
    calc |(∑ e ∈ E, Jt t e * edgeCos θ e) + ∑ v : V, ht t v * Real.cos (θ v - 0)|
        ≤ (∑ e ∈ E, |Jt t e * edgeCos θ e|) + ∑ v : V, |ht t v * Real.cos (θ v - 0)| :=
          le_trans (abs_add_le _ _) (add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _))
      _ ≤ (∑ e ∈ E, 3 * (|J₁ e| + |J₂ e|)) + ∑ v : V, 3 * (|h₁ v| + |h₂ v|) := by
          refine add_le_add (Finset.sum_le_sum fun e _ => ?_) (Finset.sum_le_sum fun v _ => ?_)
          · rw [abs_mul]
            have hcos : |edgeCos θ e| ≤ 1 := Sym2.ind (fun _ _ => Real.abs_cos_le_one _) e
            have hJt : |Jt t e| ≤ 3 * (|J₁ e| + |J₂ e|) := by
              dsimp [Jt]
              calc |(1 - t) * J₁ e + t * J₂ e| ≤ |1 - t| * |J₁ e| + |t| * |J₂ e| := by
                    simpa [abs_mul] using abs_add_le ((1 - t) * J₁ e) (t * J₂ e)
                _ ≤ 3 * |J₁ e| + 3 * |J₂ e| := add_le_add
                    (mul_le_mul_of_nonneg_right ht1 (abs_nonneg _))
                    (mul_le_mul_of_nonneg_right ht2 (abs_nonneg _))
                _ = 3 * (|J₁ e| + |J₂ e|) := by ring
            calc |Jt t e| * |edgeCos θ e| ≤ (3 * (|J₁ e| + |J₂ e|)) * 1 :=
                  mul_le_mul hJt hcos (abs_nonneg _) (by positivity)
              _ = 3 * (|J₁ e| + |J₂ e|) := mul_one _
          · rw [abs_mul]
            have hht : |ht t v| ≤ 3 * (|h₁ v| + |h₂ v|) := by
              dsimp [ht]
              calc |(1 - t) * h₁ v + t * h₂ v| ≤ |1 - t| * |h₁ v| + |t| * |h₂ v| := by
                    simpa [abs_mul] using abs_add_le ((1 - t) * h₁ v) (t * h₂ v)
                _ ≤ 3 * |h₁ v| + 3 * |h₂ v| := add_le_add
                    (mul_le_mul_of_nonneg_right ht1 (abs_nonneg _))
                    (mul_le_mul_of_nonneg_right ht2 (abs_nonneg _))
                _ = 3 * (|h₁ v| + |h₂ v|) := by ring
            calc |ht t v| * |Real.cos (θ v - 0)| ≤ (3 * (|h₁ v| + |h₂ v|)) * 1 :=
                  mul_le_mul hht (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
              _ = 3 * (|h₁ v| + |h₂ v|) := mul_one _
      _ = 3 * B_E := by dsimp [B_E]; rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
  have hD_bd : ∀ θ : V → ℝ, |D θ| ≤ B_D := fun θ => by
    dsimp [D, B_D]
    calc |(∑ e ∈ E, (J₂ e - J₁ e) * edgeCos θ e) + ∑ v : V, (h₂ v - h₁ v) * Real.cos (θ v)|
        ≤ (∑ e ∈ E, |(J₂ e - J₁ e) * edgeCos θ e|) + ∑ v : V, |(h₂ v - h₁ v) * Real.cos (θ v)| :=
          le_trans (abs_add_le _ _) (add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _))
      _ ≤ (∑ e ∈ E, |J₂ e - J₁ e|) + ∑ v : V, |h₂ v - h₁ v| := by
          refine add_le_add (Finset.sum_le_sum fun e _ => ?_) (Finset.sum_le_sum fun v _ => ?_)
          · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _)
              (Sym2.ind (fun _ _ => Real.abs_cos_le_one _) e)
          · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hderiv_int : ∀ (φ : (V → ℝ) → ℝ), Continuous φ → (∀ θ, |φ θ| ≤ 1) →
      ∀ t₀ ∈ Set.Ioo (-1 : ℝ) 2,
        HasDerivAt (fun t => ∫ θ, Real.exp (planarEnergy E (Jt t) (ht t) 0 θ) * φ θ ∂(angleProdMeasure V))
          (∫ θ, Real.exp (planarEnergy E (Jt t₀) (ht t₀) 0 θ) * (D θ * φ θ) ∂(angleProdMeasure V)) t₀ := by
    intro φ hφ_cont hφ_bd t₀ ht₀
    let F : ℝ → (V → ℝ) → ℝ := fun t θ => Real.exp (planarEnergy E (Jt t) (ht t) 0 θ) * φ θ
    let F' : ℝ → (V → ℝ) → ℝ := fun t θ => Real.exp (planarEnergy E (Jt t) (ht t) 0 θ) * (D θ * φ θ)
    have hF_cont : ∀ t, Continuous (F t) := fun t => (Real.continuous_exp.comp (hE_cont t)).mul hφ_cont
    have hF'_cont : Continuous (F' t₀) :=
      (Real.continuous_exp.comp (hE_cont t₀)).mul (hD_cont.mul hφ_cont)
    have hIcc : Set.Icc (-1 : ℝ) 2 ∈ nhds t₀ := Icc_mem_nhds ht₀.1 ht₀.2
    have hF_int : Integrable (F t₀) (angleProdMeasure V) :=
      Integrable.of_bound (hF_cont t₀).aestronglyMeasurable
        (Real.exp (3 * B_E)) (Eventually.of_forall fun θ => by
          change ‖F t₀ θ‖ ≤ Real.exp (3 * B_E)
          rw [Real.norm_eq_abs]
          dsimp only [F]
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          have h1 : Real.exp (planarEnergy E (Jt t₀) (ht t₀) 0 θ) ≤ Real.exp (3 * B_E) :=
            Real.exp_le_exp.mpr ((le_abs_self _).trans (hE_bd t₀ ⟨ht₀.1.le, ht₀.2.le⟩ θ))
          calc Real.exp (planarEnergy E (Jt t₀) (ht t₀) 0 θ) * |φ θ|
              ≤ Real.exp (3 * B_E) * 1 := mul_le_mul h1 (hφ_bd θ) (abs_nonneg _) (Real.exp_pos _).le
            _ = Real.exp (3 * B_E) := mul_one _)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') hIcc
      (Eventually.of_forall fun t => (hF_cont t).aestronglyMeasurable)
      hF_int hF'_cont.aestronglyMeasurable
      (Eventually.of_forall fun θ t ht_m => ?_)
      (integrable_const (Real.exp (3 * B_E) * B_D))
      (Eventually.of_forall fun θ t _ => ?_)).2
    · rw [Real.norm_eq_abs]; dsimp only [F']
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 : Real.exp (planarEnergy E (Jt t) (ht t) 0 θ) ≤ Real.exp (3 * B_E) :=
        Real.exp_le_exp.mpr ((le_abs_self _).trans (hE_bd t ht_m θ))
      have h2 : |D θ| * |φ θ| ≤ B_D :=
        le_trans (mul_le_of_le_one_right (abs_nonneg _) (hφ_bd θ)) (hD_bd θ)
      exact mul_le_mul h1 h2 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.exp_pos _).le
    · have hEd : HasDerivAt (fun s => planarEnergy E (Jt s) (ht s) 0 θ) (D θ) t := by
        unfold planarEnergy
        have h1 : HasDerivAt (fun s => ∑ e ∈ E, Jt s e * edgeCos θ e)
            (∑ e ∈ E, (J₂ e - J₁ e) * edgeCos θ e) t := by
          refine HasDerivAt.fun_sum fun e _ => ?_
          have hlin : HasDerivAt (fun s => (1 - s) * J₁ e + s * J₂ e) (J₂ e - J₁ e) t := by
            have ha1 : HasDerivAt (fun s : ℝ => (1 - s) * J₁ e) (-J₁ e) t := by
              simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const (J₁ e)
            have ha2 : HasDerivAt (fun s : ℝ => s * J₂ e) (J₂ e) t := by
              simpa using (hasDerivAt_id t).mul_const (J₂ e)
            convert ha1.add ha2 using 1; ring
          exact hlin.mul_const (edgeCos θ e)
        have h2 : HasDerivAt (fun s => ∑ v : V, ht s v * Real.cos (θ v - 0))
            (∑ v : V, (h₂ v - h₁ v) * Real.cos (θ v)) t := by
          refine HasDerivAt.fun_sum fun v _ => ?_
          have hlin : HasDerivAt (fun s => (1 - s) * h₁ v + s * h₂ v) (h₂ v - h₁ v) t := by
            have ha1 : HasDerivAt (fun s : ℝ => (1 - s) * h₁ v) (-h₁ v) t := by
              simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const (h₁ v)
            have ha2 : HasDerivAt (fun s : ℝ => s * h₂ v) (h₂ v) t := by
              simpa using (hasDerivAt_id t).mul_const (h₂ v)
            convert ha1.add ha2 using 1; ring
          simpa [sub_zero] using hlin.mul_const (Real.cos (θ v - 0))
        exact h1.add h2
      simpa [F, F', mul_assoc] using hEd.exp.mul_const (φ θ)
  let Φ : ℝ → ℝ := fun t => planarExpect E (Jt t) (ht t) 0 obs
  have hderiv_Φ : ∀ t₀ ∈ Set.Ioo (-1 : ℝ) 2,
      HasDerivAt Φ
        (planarExpect E (Jt t₀) (ht t₀) 0 (fun θ => D θ * obs θ) -
          planarExpect E (Jt t₀) (ht t₀) 0 D * planarExpect E (Jt t₀) (ht t₀) 0 obs) t₀ := by
    intro t₀ ht₀
    have hN := hderiv_int obs hobs_cont (fun _ => Real.abs_cos_le_one _) t₀ ht₀
    have hZ := hderiv_int (fun _ => 1) continuous_const (fun _ => by norm_num) t₀ ht₀
    simp only [mul_one] at hZ
    have hZ_ne : planarZ E (Jt t₀) (ht t₀) 0 ≠ 0 := (planarZ_pos_all E (Jt t₀) (ht t₀) 0).ne'
    refine (hN.div hZ hZ_ne).congr_deriv ?_
    unfold planarExpect planarZ at *
    field_simp [hZ_ne]
  have hlin_sum : ∀ (t : ℝ) (_ : t ∈ Set.Icc (-1 : ℝ) 2) (g : (V → ℝ) → ℝ),
      Continuous g → (∀ θ, |g θ| ≤ 1) →
      planarExpect E (Jt t) (ht t) 0 (fun θ => D θ * g θ) =
        (∑ e ∈ E, (J₂ e - J₁ e) * planarExpect E (Jt t) (ht t) 0 (fun θ => edgeCos θ e * g θ)) +
        (∑ v : V, (h₂ v - h₁ v) * planarExpect E (Jt t) (ht t) 0 (fun θ => Real.cos (θ v) * g θ)) := by
    intro t ht_mem g hg_cont hg_bd
    unfold planarExpect
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div, ← Finset.sum_div, ← add_div]
    congr 1
    let w : (V → ℝ) → ℝ := fun θ => Real.exp (planarEnergy E (Jt t) (ht t) 0 θ)
    have hint_e : ∀ e ∈ E, Integrable (fun θ => (J₂ e - J₁ e) * (w θ * (edgeCos θ e * g θ)))
        (angleProdMeasure V) := fun e _ =>
      (Integrable.of_bound
        ((Real.continuous_exp.comp (hE_cont t)).mul
          ((show Continuous (fun θ : V → ℝ => edgeCos θ e) from
            Sym2.ind (fun u u' => Real.continuous_cos.comp ((continuous_apply u).sub (continuous_apply u'))) e).mul
            hg_cont)).aestronglyMeasurable
        (Real.exp (3 * B_E)) (Eventually.of_forall fun θ => by
          change ‖w θ * (edgeCos θ e * g θ)‖ ≤ Real.exp (3 * B_E)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
          have h1 : Real.exp (planarEnergy E (Jt t) (ht t) 0 θ) ≤ Real.exp (3 * B_E) :=
            Real.exp_le_exp.mpr ((le_abs_self _).trans (hE_bd t ht_mem θ))
          have h2 : |edgeCos θ e| * |g θ| ≤ 1 := by
            calc |edgeCos θ e| * |g θ| ≤ 1 * 1 := mul_le_mul
                  (Sym2.ind (fun _ _ => Real.abs_cos_le_one _) e) (hg_bd θ) (abs_nonneg _) zero_le_one
              _ = 1 := mul_one 1
          calc Real.exp (planarEnergy E (Jt t) (ht t) 0 θ) * (|edgeCos θ e| * |g θ|)
              ≤ Real.exp (3 * B_E) * 1 :=
                mul_le_mul h1 h2 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.exp_pos _).le
            _ = Real.exp (3 * B_E) := mul_one _)).const_mul _
    have hint_v : ∀ v ∈ (Finset.univ : Finset V),
        Integrable (fun θ => (h₂ v - h₁ v) * (w θ * (Real.cos (θ v) * g θ)))
          (angleProdMeasure V) := fun v _ =>
      (Integrable.of_bound
        ((Real.continuous_exp.comp (hE_cont t)).mul
          ((Real.continuous_cos.comp (continuous_apply v)).mul hg_cont)).aestronglyMeasurable
        (Real.exp (3 * B_E)) (Eventually.of_forall fun θ => by
          change ‖w θ * (Real.cos (θ v) * g θ)‖ ≤ Real.exp (3 * B_E)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
          have h1 : Real.exp (planarEnergy E (Jt t) (ht t) 0 θ) ≤ Real.exp (3 * B_E) :=
            Real.exp_le_exp.mpr ((le_abs_self _).trans (hE_bd t ht_mem θ))
          have h2 : |Real.cos (θ v)| * |g θ| ≤ 1 := by
            calc |Real.cos (θ v)| * |g θ| ≤ 1 * 1 :=
                  mul_le_mul (Real.abs_cos_le_one _) (hg_bd θ) (abs_nonneg _) zero_le_one
              _ = 1 := mul_one 1
          calc Real.exp (planarEnergy E (Jt t) (ht t) 0 θ) * (|Real.cos (θ v)| * |g θ|)
              ≤ Real.exp (3 * B_E) * 1 :=
                mul_le_mul h1 h2 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.exp_pos _).le
            _ = Real.exp (3 * B_E) := mul_one _)).const_mul _
    have hrew : (fun θ => w θ * (D θ * g θ)) =
        fun θ => (∑ e ∈ E, (J₂ e - J₁ e) * (w θ * (edgeCos θ e * g θ))) +
                 (∑ v : V, (h₂ v - h₁ v) * (w θ * (Real.cos (θ v) * g θ))) := by
      funext θ; simp only [D, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring
    change ∫ θ, w θ * (D θ * g θ) ∂(angleProdMeasure V) = _
    rw [hrew, integral_add (integrable_finsetSum _ hint_e) (integrable_finsetSum _ hint_v),
      integral_finsetSum _ hint_e, integral_finsetSum _ hint_v]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ => integral_const_mul _ _
  have hmono : MonotoneOn Φ (Set.Icc (0 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact fun t ht => (hderiv_Φ t ⟨by linarith [ht.1], by linarith [ht.2]⟩).continuousAt.continuousWithinAt
    · exact fun t ht =>
        (hderiv_Φ t ⟨by linarith [(interior_subset ht).1], by linarith [(interior_subset ht).2]⟩).differentiableAt.differentiableWithinAt
    · intro t ht_int
      have ht0 : 0 ≤ t := (interior_subset ht_int).1
      have ht1 : t ≤ 1 := (interior_subset ht_int).2
      have htIoo : t ∈ Set.Ioo (-1 : ℝ) 2 := ⟨by linarith, by linarith⟩
      have htIcc : t ∈ Set.Icc (-1 : ℝ) 2 := ⟨htIoo.1.le, htIoo.2.le⟩
      rw [(hderiv_Φ t htIoo).deriv]
      have hJt_nn : ∀ e ∈ E, 0 ≤ Jt t e := fun e he => by dsimp [Jt]; nlinarith [hJ₁ e he, hJ e he]
      have hht_nn : ∀ v : V, 0 ≤ ht t v := fun v => by dsimp [ht]; nlinarith [hh₁ v, hh v]
      have h1 := hlin_sum t htIcc obs hobs_cont (fun _ => Real.abs_cos_le_one _)
      have h2 := hlin_sum t htIcc (fun _ => 1) continuous_const (fun _ => by norm_num)
      simp_rw [mul_one] at h2
      rw [h1, h2, add_mul, Finset.sum_mul, Finset.sum_mul]
      have hrew :
          ((∑ e ∈ E, (J₂ e - J₁ e) * planarExpect E (Jt t) (ht t) 0 (fun θ => edgeCos θ e * obs θ)) +
           (∑ v : V, (h₂ v - h₁ v) * planarExpect E (Jt t) (ht t) 0 (fun θ => Real.cos (θ v) * obs θ))) -
          ((∑ e ∈ E, (J₂ e - J₁ e) * planarExpect E (Jt t) (ht t) 0 (fun θ => edgeCos θ e) *
              planarExpect E (Jt t) (ht t) 0 obs) +
           (∑ v : V, (h₂ v - h₁ v) * planarExpect E (Jt t) (ht t) 0 (fun θ => Real.cos (θ v)) *
              planarExpect E (Jt t) (ht t) 0 obs)) =
          (∑ e ∈ E, (J₂ e - J₁ e) *
            (planarExpect E (Jt t) (ht t) 0 (fun θ => edgeCos θ e * obs θ) -
             planarExpect E (Jt t) (ht t) 0 (fun θ => edgeCos θ e) * planarExpect E (Jt t) (ht t) 0 obs)) +
          (∑ v : V, (h₂ v - h₁ v) *
            (planarExpect E (Jt t) (ht t) 0 (fun θ => Real.cos (θ v) * obs θ) -
             planarExpect E (Jt t) (ht t) 0 (fun θ => Real.cos (θ v)) * planarExpect E (Jt t) (ht t) 0 obs)) := by
        simp_rw [mul_sub, mul_assoc, Finset.sum_sub_distrib]; ring
      rw [hrew]
      refine add_nonneg (Finset.sum_nonneg fun e he => mul_nonneg (sub_nonneg.mpr (hJ e he)) ?_)
        (Finset.sum_nonneg fun v _ => mul_nonneg (sub_nonneg.mpr (hh v)) ?_)
      · refine Sym2.ind (fun u w => ?_) e
        let ke : V → ℤ := fun x => (if x = u then 1 else 0) - (if x = w then 1 else 0)
        have heq_e : (fun θ : V → ℝ => edgeCos θ s(u, w)) =
            fun θ => Real.cos (∑ x : V, (ke x : ℝ) * θ x) := by
          funext θ; simp only [edgeCos, Sym2.lift_mk]; congr 1
          calc θ u - θ w
              = (∑ x : V, if x = u then θ x else 0) - (∑ x : V, if x = w then θ x else 0) := by simp
            _ = ∑ x : V, (ke x : ℝ) * θ x := by
                rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun x _ => ?_
                dsimp [ke]; split_ifs <;> push_cast <;> ring
        have heq_eo : (fun θ : V → ℝ => edgeCos θ s(u, w) * obs θ) =
            fun θ => Real.cos (∑ x : V, (ke x : ℝ) * θ x) * obs θ := by
          funext θ; exact congrArg (· * obs θ) (congrFun heq_e θ)
        rw [heq_e, heq_eo]
        exact sub_nonneg.mpr (planar_charge_cov_nonneg E (Jt t) (ht t) hJt_nn hht_nn ke k)
      · let kv : V → ℤ := Pi.single v 1
        have heq_v : (fun θ : V → ℝ => Real.cos (θ v)) =
            fun θ => Real.cos (∑ x : V, (kv x : ℝ) * θ x) := by
          funext θ; congr 1
          rw [Finset.sum_eq_single v]
          · simp [kv]
          · intro x _ hxv; simp [kv, Pi.single_eq_of_ne hxv]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have heq_vo : (fun θ : V → ℝ => Real.cos (θ v) * obs θ) =
            fun θ => Real.cos (∑ x : V, (kv x : ℝ) * θ x) * obs θ := by
          funext θ; exact congrArg (· * obs θ) (congrFun heq_v θ)
        rw [heq_v, heq_vo]
        exact sub_nonneg.mpr (planar_charge_cov_nonneg E (Jt t) (ht t) hJt_nn hht_nn kv k)
  simpa [Φ, Jt, ht] using hmono (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) zero_le_one

end PlanarGeneralCov

/-! ### 4. Continuous FKG & Monotone Likelihood Ratio on `(0, 1)^V` -/

/-- The open unit hypercube `(0, 1)^V`. -/
def OpenCube (V : Type*) : Set (V → ℝ) :=
  {x | ∀ v : V, 0 < x v ∧ x v < 1}

lemma measurableSet_openCube (V : Type*) [Fintype V] : MeasurableSet (OpenCube V) := by
  have heq : OpenCube V = ⋂ v : V, ({x : V → ℝ | 0 < x v} ∩ {x : V → ℝ | x v < 1}) := by
    ext x; simp [OpenCube]
  rw [heq]
  exact MeasurableSet.iInter fun v =>
    (measurableSet_lt measurable_const (measurable_pi_apply v)).inter
      (measurableSet_lt (measurable_pi_apply v) measurable_const)

lemma ae_openCube {V : Type*} [Fintype V] (π : V → Measure ℝ) [∀ v, IsProbabilityMeasure (π v)]
    (hπ : ∀ v, ∀ᵐ t ∂(π v), t ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᵐ x ∂(Measure.pi π), x ∈ OpenCube V := by
  change ∀ᵐ x ∂(Measure.pi π), ∀ v : V, 0 < x v ∧ x v < 1
  rw [ae_all_iff]
  intro v
  have hmp : MeasurePreserving (Function.eval v) (Measure.pi π) (π v) :=
    measurePreserving_eval π v
  exact hmp.quasiMeasurePreserving.ae (hπ v)

/-- Normalized probability measure `(∫ W dμ)⁻¹ • μ.withDensity (ENNReal.ofReal ∘ W)`. -/
def densityProbMeasure {α : Type*} [MeasurableSpace α] (μ : Measure α) (W : α → ℝ) : Measure α :=
  (ENNReal.ofReal (∫ x, W x ∂μ))⁻¹ • μ.withDensity (fun x => ENNReal.ofReal (W x))

lemma densityProbMeasure_isProb {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (W : α → ℝ) (_hW_meas : Measurable W) (hW_int : Integrable W μ)
    (hW_nn : 0 ≤ᵐ[μ] W) (hZ_pos : 0 < ∫ x, W x ∂μ) :
    IsProbabilityMeasure (densityProbMeasure μ W) := by
  refine ⟨?_⟩
  unfold densityProbMeasure
  rw [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hW_int hW_nn, smul_eq_mul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hZ_pos).ne' ENNReal.ofReal_ne_top]

lemma integral_densityProbMeasure {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (W : α → ℝ) (hW_meas : Measurable W) (hW_nn : 0 ≤ᵐ[μ] W) (hZ_pos : 0 < ∫ x, W x ∂μ)
    (f : α → ℝ) :
    ∫ x, f x ∂(densityProbMeasure μ W) = (∫ x, W x * f x ∂μ) / (∫ x, W x ∂μ) := by
  unfold densityProbMeasure
  rw [integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul hW_meas.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hZ_pos.le, div_eq_inv_mul]
  congr 1
  refine integral_congr_ae (hW_nn.mono fun x hx => ?_)
  simp [ENNReal.toReal_ofReal hx]

/-- Pairwise coordinate log-supermodularity on `(0, 1)^V`. -/
def IsLogSupermodOnCube {V : Type*} [DecidableEq V] (W : (V → ℝ) → ℝ) : Prop :=
  (∀ x ∈ OpenCube V, 0 < W x) ∧
  ∀ (i : V) {x y : V → ℝ}, x ∈ OpenCube V → y ∈ OpenCube V → x ≤ y →
    ∀ {a b : ℝ}, a ∈ Set.Ioo (0 : ℝ) 1 → b ∈ Set.Ioo (0 : ℝ) 1 → a ≤ b →
      W (Function.update x i b) * W (Function.update y i a) ≤
        W (Function.update y i b) * W (Function.update x i a)

lemma IsLogSupermodOnCube.mul {V : Type*} [DecidableEq V] {W₁ W₂ : (V → ℝ) → ℝ}
    (h₁ : IsLogSupermodOnCube W₁) (h₂ : IsLogSupermodOnCube W₂) :
    IsLogSupermodOnCube (fun x => W₁ x * W₂ x) := by
  refine ⟨fun x hx => mul_pos (h₁.1 x hx) (h₂.1 x hx),
    fun i {x y} hx hy hxy {a b} ha hb hab => ?_⟩
  have h1 := h₁.2 i hx hy hxy ha hb hab
  have h2 := h₂.2 i hx hy hxy ha hb hab
  have hp1 : 0 ≤ W₁ (Function.update x i b) * W₁ (Function.update y i a) :=
    mul_nonneg (h₁.1 _ (fun v => by by_cases hv : v = i <;> [simpa [hv] using hb; simpa [hv] using hx v])).le
      (h₁.1 _ (fun v => by by_cases hv : v = i <;> [simpa [hv] using ha; simpa [hv] using hy v])).le
  have hp2 : 0 ≤ W₂ (Function.update y i b) * W₂ (Function.update x i a) :=
    mul_nonneg (h₂.1 _ (fun v => by by_cases hv : v = i <;> [simpa [hv] using hb; simpa [hv] using hy v])).le
      (h₂.1 _ (fun v => by by_cases hv : v = i <;> [simpa [hv] using ha; simpa [hv] using hx v])).le
  calc (W₁ (Function.update x i b) * W₂ (Function.update x i b)) *
        (W₁ (Function.update y i a) * W₂ (Function.update y i a))
      = (W₁ (Function.update x i b) * W₁ (Function.update y i a)) *
        (W₂ (Function.update x i b) * W₂ (Function.update y i a)) := by ring
    _ ≤ (W₁ (Function.update y i b) * W₁ (Function.update x i a)) *
        (W₂ (Function.update y i b) * W₂ (Function.update x i a)) :=
        mul_le_mul h1 h2 (mul_nonneg
          (h₂.1 _ (fun v => by by_cases hv : v = i <;> [simpa [hv] using hb; simpa [hv] using hx v])).le
          (h₂.1 _ (fun v => by by_cases hv : v = i <;> [simpa [hv] using ha; simpa [hv] using hy v])).le)
          (hp1.trans h1)
    _ = (W₁ (Function.update y i b) * W₂ (Function.update y i b)) *
        (W₁ (Function.update x i a) * W₂ (Function.update x i a)) := by ring

/-- One-dimensional Chebyshev correlation inequality on `ℝ`. -/
lemma chebyshev_1d (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {S : Set ℝ} (hS : ∀ᵐ t ∂ν, t ∈ S)
    (f g : ℝ → ℝ) (hf_m : Measurable f) (hg_m : Measurable g)
    (Bf Bg : ℝ) (hf_bd : ∀ t ∈ S, |f t| ≤ Bf) (hg_bd : ∀ t ∈ S, |g t| ≤ Bg)
    (hf_mono : MonotoneOn f S) (hg_mono : MonotoneOn g S) :
    (∫ t, f t ∂ν) * (∫ t, g t ∂ν) ≤ ∫ t, f t * g t ∂ν := by
  have hBf : 0 ≤ᵐ[ν] fun _ => Bf := hS.mono fun t ht => (abs_nonneg _).trans (hf_bd t ht)
  have hf_int : Integrable f ν := Integrable.of_bound hf_m.aestronglyMeasurable Bf
    (hS.mono fun t ht => by rw [Real.norm_eq_abs]; exact hf_bd t ht)
  have hg_int : Integrable g ν := Integrable.of_bound hg_m.aestronglyMeasurable Bg
    (hS.mono fun t ht => by rw [Real.norm_eq_abs]; exact hg_bd t ht)
  have hfg_int : Integrable (fun t => f t * g t) ν :=
    Integrable.of_bound (hf_m.mul hg_m).aestronglyMeasurable (|Bf| * |Bg|)
      (hS.mono fun t ht => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul ((hf_bd t ht).trans (le_abs_self _))
          ((hg_bd t ht).trans (le_abs_self _)) (abs_nonneg _) (abs_nonneg _))
  let μ2 := ν.prod ν
  have hS2 : ∀ᵐ p : ℝ × ℝ ∂μ2, p.1 ∈ S ∧ p.2 ∈ S := by
    have h1 : ∀ᵐ p : ℝ × ℝ ∂μ2, p.1 ∈ S :=
      (MeasureTheory.measurePreserving_fst (μ := ν) (ν := ν)).quasiMeasurePreserving.ae hS
    have h2 : ∀ᵐ p : ℝ × ℝ ∂μ2, p.2 ∈ S :=
      (MeasureTheory.measurePreserving_snd (μ := ν) (ν := ν)).quasiMeasurePreserving.ae hS
    exact h1.and h2
  have hpt : 0 ≤ᵐ[μ2] fun p : ℝ × ℝ => (f p.1 - f p.2) * (g p.1 - g p.2) := by
    filter_upwards [hS2] with ⟨a, b⟩ ⟨ha, hb⟩
    rcases le_total a b with hab | hba
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (hf_mono ha hb hab)) (sub_nonpos.mpr (hg_mono ha hb hab))
    · exact mul_nonneg
        (sub_nonneg.mpr (hf_mono hb ha hba)) (sub_nonneg.mpr (hg_mono hb ha hba))
  let q1 : ℝ × ℝ → ℝ := fun p => (f p.1 * g p.1) * (1 : ℝ)
  let q2 : ℝ × ℝ → ℝ := fun p => (1 : ℝ) * (f p.2 * g p.2)
  let q3 : ℝ × ℝ → ℝ := fun p => f p.1 * g p.2
  let q4 : ℝ × ℝ → ℝ := fun p => g p.1 * f p.2
  have hB2 : ∀ {a b : ℝ}, a ∈ S → b ∈ S → |f a| * |g b| ≤ |Bf| * |Bg| := fun ha hb =>
    mul_le_mul ((hf_bd _ ha).trans (le_abs_self _)) ((hg_bd _ hb).trans (le_abs_self _))
      (abs_nonneg _) (abs_nonneg _)
  have hi1 : Integrable q1 μ2 := Integrable.of_bound
    (((hf_m.mul hg_m).comp measurable_fst).mul measurable_const).aestronglyMeasurable (|Bf| * |Bg|)
    (hS2.mono fun p hp => by rw [Real.norm_eq_abs]; dsimp only [q1]; rw [mul_one, abs_mul]; exact hB2 hp.1 hp.1)
  have hi2 : Integrable q2 μ2 := Integrable.of_bound
    (measurable_const.mul ((hf_m.mul hg_m).comp measurable_snd)).aestronglyMeasurable (|Bf| * |Bg|)
    (hS2.mono fun p hp => by rw [Real.norm_eq_abs]; dsimp only [q2]; rw [one_mul, abs_mul]; exact hB2 hp.2 hp.2)
  have hi3 : Integrable q3 μ2 := Integrable.of_bound
    ((hf_m.comp measurable_fst).mul (hg_m.comp measurable_snd)).aestronglyMeasurable (|Bf| * |Bg|)
    (hS2.mono fun p hp => by rw [Real.norm_eq_abs]; dsimp only [q3]; rw [abs_mul]; exact hB2 hp.1 hp.2)
  have hi4 : Integrable q4 μ2 := Integrable.of_bound
    ((hg_m.comp measurable_fst).mul (hf_m.comp measurable_snd)).aestronglyMeasurable (|Bf| * |Bg|)
    (hS2.mono fun p hp => by rw [Real.norm_eq_abs]; dsimp only [q4]; rw [abs_mul, mul_comm]; exact hB2 hp.2 hp.1)
  have hexp : (fun p : ℝ × ℝ => (f p.1 - f p.2) * (g p.1 - g p.2)) =
      fun p => (q1 p + q2 p) - (q3 p + q4 p) := by
    funext p; dsimp [q1, q2, q3, q4]; ring
  have hnn := integral_nonneg_of_ae hpt
  rw [hexp] at hnn
  rw [integral_sub (f := fun p => q1 p + q2 p) (g := fun p => q3 p + q4 p) (hi1.add hi2) (hi3.add hi4),
    integral_add (f := q1) (g := q2) hi1 hi2, integral_add (f := q3) (g := q4) hi3 hi4] at hnn
  dsimp only [μ2, q1, q2, q3, q4] at hnn
  rw [integral_prod_mul (fun a => f a * g a) (fun _ => (1 : ℝ)),
    integral_prod_mul (fun _ => (1 : ℝ)) (fun b => f b * g b),
    integral_prod_mul f g, integral_prod_mul g f] at hnn
  simp only [integral_const, probReal_univ, one_smul, mul_one, one_mul] at hnn
  linarith

private lemma ratio_monotone_of_step {m : ℕ} {W : (Fin (m + 1) → ℝ) → ℝ}
    (hW : IsLogSupermodOnCube W)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Ioo (0 : ℝ) 1) (ht₂ : t₂ ∈ Set.Ioo (0 : ℝ) 1) (ht : t₁ ≤ t₂)
    {y₁ y₂ : Fin m → ℝ} (hy₁ : y₁ ∈ OpenCube (Fin m)) (hy₂ : y₂ ∈ OpenCube (Fin m)) (hy : y₁ ≤ y₂) :
    let e0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    W (e0.symm (t₂, y₁)) * W (e0.symm (t₁, y₂)) ≤
      W (e0.symm (t₂, y₂)) * W (e0.symm (t₁, y₁)) := by
  intro e0
  -- Telescope from `y₁` to `y₂` along `k = 0, 1, ..., m`
  let interp : ℕ → Fin m → ℝ := fun k j => if j.1 < k then y₂ j else y₁ j
  have hinterp_mem : ∀ k, interp k ∈ OpenCube (Fin m) := fun k j => by
    dsimp only [interp]; split_ifs <;> [exact hy₂ j; exact hy₁ j]
  have hinterp_0 : interp 0 = y₁ := by ext j; simp [interp]
  have hinterp_m : interp m = y₂ := by ext j; simp [interp, j.2]
  suffices hk : ∀ k : ℕ, k ≤ m →
      W (e0.symm (t₂, y₁)) * W (e0.symm (t₁, interp k)) ≤
        W (e0.symm (t₂, interp k)) * W (e0.symm (t₁, y₁)) by
    simpa [hinterp_m] using hk m le_rfl
  intro k
  induction k with
  | zero => intro _; simp [hinterp_0, mul_comm]
  | succ k ih =>
    intro hkm
    have hk_lt : k < m := Nat.lt_of_succ_le hkm
    have hprev := ih (Nat.le_of_lt hk_lt)
    let j0 : Fin m := ⟨k, hk_lt⟩
    let xL : Fin (m + 1) → ℝ := e0.symm (t₁, interp k)
    let xR : Fin (m + 1) → ℝ := e0.symm (t₁, interp (k + 1))
    have hxL : xL ∈ OpenCube (Fin (m + 1)) := by
      intro i; refine Fin.cases ?_ (fun j => ?_) i
      · simpa [xL, e0] using ht₁
      · simpa [xL, e0] using hinterp_mem k j
    have hxR : xR ∈ OpenCube (Fin (m + 1)) := by
      intro i; refine Fin.cases ?_ (fun j => ?_) i
      · simpa [xR, e0] using ht₁
      · simpa [xR, e0] using hinterp_mem (k + 1) j
    have hxLR : xL ≤ xR := by
      intro i; refine Fin.cases ?_ (fun j => ?_) i
      · simp [xL, xR, e0]
      · have hj1 : xL j.succ = interp k j := by simp [xL, e0]
        have hj2 : xR j.succ = interp (k + 1) j := by simp [xR, e0]
        rw [hj1, hj2]; dsimp only [interp]
        by_cases h1 : j.1 < k
        · have h2 : j.1 < k + 1 := Nat.lt_succ_of_lt h1; simp [h1, h2]
        · by_cases h2 : j.1 < k + 1
          · simp [h1, h2, hy j]
          · simp [h1, h2]
    have hupd : ∀ (t : ℝ) (y : Fin m → ℝ),
        Function.update (e0.symm (t₁, y)) 0 t = e0.symm (t, y) := by
      intro t y; ext i; refine Fin.cases ?_ (fun j => ?_) i
      · simp [e0]
      · simp [e0]
    have hstep := hW.2 0 hxL hxR hxLR ht₁ ht₂ ht
    simp only [xL, xR, hupd] at hstep
    have hpos_mid : 0 < W (e0.symm (t₂, interp k)) := hW.1 _ (by
      intro i; refine Fin.cases (by simpa [e0] using ht₂) (fun j => by simpa [e0] using hinterp_mem k j) i)
    have hpos_t1 : 0 < W (e0.symm (t₁, interp (k + 1))) := hW.1 _ hxR
    have hmul : (W (e0.symm (t₂, y₁)) * W (e0.symm (t₁, interp k))) *
        (W (e0.symm (t₂, interp k)) * W (e0.symm (t₁, interp (k + 1)))) ≤
        (W (e0.symm (t₂, interp k)) * W (e0.symm (t₁, y₁))) *
        (W (e0.symm (t₂, interp (k + 1))) * W (e0.symm (t₁, interp k))) := by
      have hstep' : W (e0.symm (t₂, interp k)) * W (e0.symm (t₁, interp (k + 1))) ≤
          W (e0.symm (t₂, interp (k + 1))) * W (e0.symm (t₁, interp k)) := hstep
      exact mul_le_mul hprev hstep'
        (mul_nonneg hpos_mid.le hpos_t1.le)
        (mul_nonneg hpos_mid.le (hW.1 _ (by
          intro i; refine Fin.cases (by simpa [e0] using ht₁) (fun j => by simpa [e0] using hy₁ j) i)).le)
    have hpos_cancel : 0 < W (e0.symm (t₁, interp k)) * W (e0.symm (t₂, interp k)) :=
      mul_pos (hW.1 _ hxL) hpos_mid
    refine le_of_mul_le_mul_right ?_ hpos_cancel
    linarith

/-- Positive association (FKG inequality) on `(0, 1)^m` for smooth/bounded log-supermodular densities. -/
theorem fkg_fin :
    ∀ (m : ℕ) (π : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (π i)],
      (∀ i, ∀ᵐ t ∂(π i), t ∈ Set.Ioo (0 : ℝ) 1) →
      ∀ (W : (Fin m → ℝ) → ℝ), Measurable W → (∀ x, 0 ≤ W x) →
        ∀ (c C : ℝ), 0 < c → (∀ x ∈ OpenCube (Fin m), c ≤ W x ∧ W x ≤ C) →
          IsLogSupermodOnCube W →
          ∀ (f g : (Fin m → ℝ) → ℝ), Measurable f → Measurable g →
            ∀ (Bf Bg : ℝ), (∀ x ∈ OpenCube (Fin m), |f x| ≤ Bf) →
              (∀ x ∈ OpenCube (Fin m), |g x| ≤ Bg) →
              MonotoneOn f (OpenCube (Fin m)) → MonotoneOn g (OpenCube (Fin m)) →
              let μW := densityProbMeasure (Measure.pi π) W
              (∫ x, f x ∂μW) * (∫ x, g x ∂μW) ≤ ∫ x, f x * g x ∂μW
  | 0, π, hprob, hπ, W, hW_m, hW_nn, c, C, hc, hW_bd, _, f, g, _, _, _, _, _, _, _, _ => by
    intro μW
    let x0 : Fin 0 → ℝ := Fin.elim0
    have hsub : ∀ x : Fin 0 → ℝ, x = x0 := fun x => Subsingleton.elim x x0
    have hx0_mem : x0 ∈ OpenCube (Fin 0) := fun i => Fin.elim0 i
    have hW_int : Integrable W (Measure.pi π) :=
      Integrable.of_bound hW_m.aestronglyMeasurable C
        (Eventually.of_forall fun x => by
          rw [hsub x, Real.norm_eq_abs, abs_of_nonneg (hW_nn x0)]
          exact (hW_bd x0 hx0_mem).2)
    have hZ_pos : 0 < ∫ x, W x ∂(Measure.pi π) := by
      have heq : (fun x : Fin 0 → ℝ => W x) = fun _ => W x0 := funext fun x => congrArg W (hsub x)
      rw [heq, integral_const, probReal_univ, one_smul]
      exact lt_of_lt_of_le hc (hW_bd x0 hx0_mem).1
    have : IsProbabilityMeasure μW :=
      densityProbMeasure_isProb (Measure.pi π) W hW_m hW_int (Eventually.of_forall hW_nn) hZ_pos
    have hf_c : ∀ x, f x = f x0 := fun x => congrArg f (hsub x)
    have hg_c : ∀ x, g x = g x0 := fun x => congrArg g (hsub x)
    simp_rw [hf_c, hg_c]
    simp
  | m + 1, π, hprob, hπ, W, hW_m, hW_nn, c, C, hc, hW_bd, hW_lsm, f, g, hf_m, hg_m, Bf, Bg,
      hf_bd, hg_bd, hf_mono, hg_mono => by
    intro μW
    let e0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    let π' : Fin m → Measure ℝ := fun j => π j.succ
    let piMeas : Measure (Fin m → ℝ) := Measure.pi π'
    have hπ' : ∀ j, ∀ᵐ t ∂(π' j), t ∈ Set.Ioo (0 : ℝ) 1 := fun j => hπ j.succ
    have hae_m : ∀ᵐ y ∂piMeas, y ∈ OpenCube (Fin m) := ae_openCube π' hπ'
    have hae_m1 : ∀ᵐ x ∂(Measure.pi π), x ∈ OpenCube (Fin (m + 1)) := ae_openCube π hπ
    have hC_pos : 0 < C := by
      let x_half : Fin (m + 1) → ℝ := fun _ => 1 / 2
      have hmem : x_half ∈ OpenCube (Fin (m + 1)) := fun _ => by norm_num [x_half]
      exact lt_of_lt_of_le hc ((hW_bd x_half hmem).1.trans (hW_bd x_half hmem).2)
    have hBf_nn : 0 ≤ Bf := by
      let x_half : Fin (m + 1) → ℝ := fun _ => 1 / 2
      exact (abs_nonneg _).trans (hf_bd x_half (fun _ => by norm_num [x_half]))
    have hBg_nn : 0 ≤ Bg := by
      let x_half : Fin (m + 1) → ℝ := fun _ => 1 / 2
      exact (abs_nonneg _).trans (hg_bd x_half (fun _ => by norm_num [x_half]))
    have hmp0 : MeasurePreserving e0 (Measure.pi π) ((π 0).prod piMeas) :=
      measurePreserving_piFinSuccAbove π 0
    let Wt : ℝ → (Fin m → ℝ) → ℝ := fun t y => W (e0.symm (t, y))
    let Z : ℝ → ℝ := fun t => ∫ y, Wt t y ∂piMeas
    let μt : ℝ → Measure (Fin m → ℝ) := fun t => densityProbMeasure piMeas (Wt t)
    have he0_mem : ∀ {t : ℝ} {y : Fin m → ℝ},
        t ∈ Set.Ioo (0 : ℝ) 1 → y ∈ OpenCube (Fin m) → e0.symm (t, y) ∈ OpenCube (Fin (m + 1)) := by
      intro t y ht hy i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [e0] using ht
      · simpa [e0] using hy j
    have hWt_m : ∀ t, Measurable (Wt t) := fun t =>
      hW_m.comp (e0.symm.measurable.comp (measurable_const.prodMk measurable_id))
    have hWt_int : ∀ t ∈ Set.Ioo (0 : ℝ) 1, Integrable (Wt t) piMeas := fun t ht =>
      Integrable.of_bound (hWt_m t).aestronglyMeasurable C
        (hae_m.mono fun y hy => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hW_nn _)]
          exact (hW_bd _ (he0_mem ht hy)).2)
    have hZ_bounds : ∀ t ∈ Set.Ioo (0 : ℝ) 1, c ≤ Z t ∧ Z t ≤ C := by
      intro t ht
      constructor
      · calc c = ∫ _y, c ∂piMeas := by simp
          _ ≤ Z t := integral_mono_ae (integrable_const c) (hWt_int t ht)
              (hae_m.mono fun y hy => (hW_bd _ (he0_mem ht hy)).1)
      · calc Z t ≤ ∫ _y, C ∂piMeas := integral_mono_ae (hWt_int t ht) (integrable_const C)
              (hae_m.mono fun y hy => (hW_bd _ (he0_mem ht hy)).2)
          _ = C := by simp
    have hZ_m : Measurable Z :=
      (hW_m.comp e0.symm.measurable).stronglyMeasurable.integral_prod_right'.measurable
    have hZ_nn : 0 ≤ᵐ[π 0] Z :=
      Eventually.of_forall fun t => integral_nonneg fun y => hW_nn _
    have hZ_int : Integrable Z (π 0) :=
      Integrable.of_bound hZ_m.aestronglyMeasurable C
        ((hπ 0).mono fun t ht => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hc.le.trans (hZ_bounds t ht).1)]
          exact (hZ_bounds t ht).2)
    have hZ_int_pos : 0 < ∫ t, Z t ∂(π 0) := by
      have hle : c ≤ ∫ t, Z t ∂(π 0) := by
        calc c = ∫ _t, c ∂(π 0) := by simp
          _ ≤ ∫ t, Z t ∂(π 0) := integral_mono_ae (integrable_const c) hZ_int
              ((hπ 0).mono fun t ht => (hZ_bounds t ht).1)
      exact lt_of_lt_of_le hc hle
    have hWt_lsm : ∀ t ∈ Set.Ioo (0 : ℝ) 1, IsLogSupermodOnCube (Wt t) := by
      intro t ht
      refine ⟨fun y hy => hW_lsm.1 _ (he0_mem ht hy),
        fun j {y₁ y₂} hy₁ hy₂ hy {a b} ha hb hab => ?_⟩
      have hle : e0.symm (t, y₁) ≤ e0.symm (t, y₂) := by
        intro i; refine Fin.cases (by simp [e0]) (fun k => by simpa [e0] using hy k) i
      have hupd : ∀ (y : Fin m → ℝ) (s : ℝ),
          Function.update (e0.symm (t, y)) j.succ s = e0.symm (t, Function.update y j s) := by
        intro y s; ext i; refine Fin.cases ?_ (fun k => ?_) i
        · rw [Function.update_of_ne (Fin.succ_ne_zero j).symm]; simp [e0]
        · by_cases hkj : k = j
          · subst hkj; rw [Function.update_self]; simp [e0]
          · have hne : k.succ ≠ j.succ := fun h => hkj (Fin.succ_injective _ h)
            rw [Function.update_of_ne hne]; simp [e0, Function.update_of_ne hkj]
      have hstep := hW_lsm.2 j.succ (he0_mem ht hy₁) (he0_mem ht hy₂) hle ha hb hab
      simpa only [Wt, hupd] using hstep
    -- Slice FKG and MLR between slices `μt t₁` and `μt t₂`
    have hslice_fkg : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        ∀ (f' g' : (Fin m → ℝ) → ℝ), Measurable f' → Measurable g' →
          ∀ (B1 B2 : ℝ), (∀ y ∈ OpenCube (Fin m), |f' y| ≤ B1) →
            (∀ y ∈ OpenCube (Fin m), |g' y| ≤ B2) →
            MonotoneOn f' (OpenCube (Fin m)) → MonotoneOn g' (OpenCube (Fin m)) →
            (∫ y, f' y ∂(μt t)) * (∫ y, g' y ∂(μt t)) ≤ ∫ y, f' y * g' y ∂(μt t) :=
      fun t ht f' g' hf' hg' B1 B2 hB1 hB2 hm1 hm2 =>
        fkg_fin m π' hπ' (Wt t) (hWt_m t) (fun _ => hW_nn _) c C hc
          (fun y hy => hW_bd _ (he0_mem ht hy)) (hWt_lsm t ht) f' g' hf' hg' B1 B2 hB1 hB2 hm1 hm2
    have hslice_mlr : ∀ {t₁ t₂ : ℝ}, t₁ ∈ Set.Ioo (0 : ℝ) 1 → t₂ ∈ Set.Ioo (0 : ℝ) 1 → t₁ ≤ t₂ →
        ∀ (f' : (Fin m → ℝ) → ℝ), Measurable f' → ∀ B1 : ℝ,
          (∀ y ∈ OpenCube (Fin m), |f' y| ≤ B1) → MonotoneOn f' (OpenCube (Fin m)) →
          ∫ y, f' y ∂(μt t₁) ≤ ∫ y, f' y ∂(μt t₂) := by
      intro t₁ t₂ ht₁ ht₂ ht f' hf' B1 hB1 hm1
      let r : (Fin m → ℝ) → ℝ := fun y => if y ∈ OpenCube (Fin m) then Wt t₂ y / Wt t₁ y else 0
      have hr_m : Measurable r :=
        Measurable.ite (measurableSet_openCube (Fin m)) ((hWt_m t₂).div (hWt_m t₁)) measurable_const
      have hr_bd : ∀ y ∈ OpenCube (Fin m), |r y| ≤ C / c := by
        intro y hy
        dsimp only [r]; simp only [hy, ↓reduceIte]
        have h1 := hW_bd _ (he0_mem ht₁ hy)
        have h2 := hW_bd _ (he0_mem ht₂ hy)
        rw [abs_of_nonneg (div_nonneg (hc.le.trans h2.1) (hc.le.trans h1.1))]
        exact div_le_div₀ hC_pos.le h2.2 hc h1.1
      have hr_mono : MonotoneOn r (OpenCube (Fin m)) := by
        intro y₁ hy₁ y₂ hy₂ hy
        dsimp only [r]; simp only [hy₁, hy₂, ↓reduceIte]
        have hp1 : 0 < Wt t₁ y₁ := lt_of_lt_of_le hc (hW_bd _ (he0_mem ht₁ hy₁)).1
        have hp2 : 0 < Wt t₁ y₂ := lt_of_lt_of_le hc (hW_bd _ (he0_mem ht₁ hy₂)).1
        rw [div_le_div_iff₀ hp1 hp2]
        exact ratio_monotone_of_step hW_lsm ht₁ ht₂ ht hy₁ hy₂ hy
      have hcov := hslice_fkg t₁ ht₁ f' r hf' hr_m B1 (C / c) hB1 hr_bd hm1 hr_mono
      have hZ1 : 0 < Z t₁ := lt_of_lt_of_le hc (hZ_bounds t₁ ht₁).1
      have hZ2 : 0 < Z t₂ := lt_of_lt_of_le hc (hZ_bounds t₂ ht₂).1
      have hr_int : ∫ y, r y ∂(μt t₁) = Z t₂ / Z t₁ := by
        rw [integral_densityProbMeasure piMeas (Wt t₁) (hWt_m t₁) (Eventually.of_forall fun _ => hW_nn _) hZ1]
        congr 1
        refine integral_congr_ae (hae_m.mono fun y hy => ?_)
        dsimp only [r]; simp only [hy, ↓reduceIte]
        have hp1 : 0 < Wt t₁ y := lt_of_lt_of_le hc (hW_bd _ (he0_mem ht₁ hy)).1
        exact mul_div_cancel₀ _ hp1.ne'
      have hfr_int : ∫ y, f' y * r y ∂(μt t₁) = (Z t₂ / Z t₁) * ∫ y, f' y ∂(μt t₂) := by
        rw [integral_densityProbMeasure piMeas (Wt t₁) (hWt_m t₁) (Eventually.of_forall fun _ => hW_nn _) hZ1,
          integral_densityProbMeasure piMeas (Wt t₂) (hWt_m t₂) (Eventually.of_forall fun _ => hW_nn _) hZ2]
        have hnum : ∫ y, Wt t₁ y * (f' y * r y) ∂piMeas = ∫ y, Wt t₂ y * f' y ∂piMeas := by
          refine integral_congr_ae (hae_m.mono fun y hy => ?_)
          dsimp only [r]; simp only [hy, ↓reduceIte]
          have hp1 : 0 < Wt t₁ y := lt_of_lt_of_le hc (hW_bd _ (he0_mem ht₁ hy)).1
          calc Wt t₁ y * (f' y * (Wt t₂ y / Wt t₁ y))
              = (Wt t₁ y * (Wt t₂ y / Wt t₁ y)) * f' y := by ring
            _ = Wt t₂ y * f' y := by rw [mul_div_cancel₀ _ hp1.ne']
        change (∫ y, Wt t₁ y * (f' y * r y) ∂piMeas) / Z t₁ =
          (Z t₂ / Z t₁) * ((∫ y, Wt t₂ y * f' y ∂piMeas) / Z t₂)
        rw [hnum]; field_simp [hZ1.ne', hZ2.ne']
      rw [hr_int, hfr_int] at hcov
      refine le_of_mul_le_mul_left ?_ (div_pos hZ2 hZ1)
      linarith
    -- Disintegration identity `∫ H dμW = ∫ t, (∫ y, H(e0.symm (t, y)) d(μt t)) dν₀`
    let ν₀ : Measure ℝ := densityProbMeasure (π 0) Z
    have : IsProbabilityMeasure ν₀ :=
      densityProbMeasure_isProb (π 0) Z hZ_m hZ_int hZ_nn hZ_int_pos
    have hae_ν₀ : ∀ᵐ t ∂ν₀, t ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [ae_iff]
      unfold ν₀ densityProbMeasure
      rw [Measure.smul_apply, smul_eq_mul]
      have h0 : (π 0) {a | a ∉ Set.Ioo (0 : ℝ) 1} = 0 := ae_iff.mp (hπ 0)
      rw [withDensity_absolutelyContinuous (π 0) _ h0, mul_zero]
    have hae_prod : ∀ᵐ p : ℝ × (Fin m → ℝ) ∂((π 0).prod piMeas),
        p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.2 ∈ OpenCube (Fin m) :=
      ((MeasureTheory.measurePreserving_fst (μ := π 0) (ν := piMeas)).quasiMeasurePreserving.ae (hπ 0)).and
        ((MeasureTheory.measurePreserving_snd (μ := π 0) (ν := piMeas)).quasiMeasurePreserving.ae hae_m)
    have hdisint : ∀ (H : (Fin (m + 1) → ℝ) → ℝ) (BH : ℝ),
        Measurable H → (∀ x ∈ OpenCube (Fin (m + 1)), |H x| ≤ BH) →
        ∫ x, H x ∂μW = ∫ t, (∫ y, H (e0.symm (t, y)) ∂(μt t)) ∂ν₀ := by
      intro H BH hH_m hH_bd
      have hZ_tot_eq : ∫ x, W x ∂(Measure.pi π) = ∫ t, Z t ∂(π 0) := by
        have hW_prod_int : Integrable (fun p : ℝ × (Fin m → ℝ) => W (e0.symm p)) ((π 0).prod piMeas) :=
          Integrable.of_bound (hW_m.comp e0.symm.measurable).aestronglyMeasurable C
            (hae_prod.mono fun p hp => by
              rw [Real.norm_eq_abs, abs_of_nonneg (hW_nn _)]
              exact (hW_bd _ (he0_mem hp.1 hp.2)).2)
        have h1 : ∫ x, W x ∂(Measure.pi π) = ∫ p, W (e0.symm p) ∂((π 0).prod piMeas) := by
          rw [← hmp0.map_eq, integral_map e0.measurable.aemeasurable]
          · refine integral_congr_ae (Eventually.of_forall fun x => by simp)
          · rw [hmp0.map_eq]; exact hW_prod_int.aestronglyMeasurable
        rw [h1, integral_prod _ hW_prod_int]
      have hZ_tot_pos : 0 < ∫ x, W x ∂(Measure.pi π) := hZ_tot_eq ▸ hZ_int_pos
      rw [integral_densityProbMeasure (Measure.pi π) W hW_m (Eventually.of_forall hW_nn) hZ_tot_pos,
        integral_densityProbMeasure (π 0) Z hZ_m hZ_nn hZ_int_pos, hZ_tot_eq]
      congr 1
      have hWH_prod_int : Integrable (fun p : ℝ × (Fin m → ℝ) => W (e0.symm p) * H (e0.symm p))
          ((π 0).prod piMeas) :=
        Integrable.of_bound ((hW_m.mul hH_m).comp e0.symm.measurable).aestronglyMeasurable
          (C * |BH|) (hae_prod.mono fun p hp => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW_nn _)]
            exact mul_le_mul (hW_bd _ (he0_mem hp.1 hp.2)).2
              ((hH_bd _ (he0_mem hp.1 hp.2)).trans (le_abs_self _)) (abs_nonneg _) hC_pos.le)
      have h1 : ∫ x, W x * H x ∂(Measure.pi π) =
          ∫ p, W (e0.symm p) * H (e0.symm p) ∂((π 0).prod piMeas) := by
        rw [← hmp0.map_eq, integral_map e0.measurable.aemeasurable]
        · refine integral_congr_ae (Eventually.of_forall fun x => by simp)
        · rw [hmp0.map_eq]; exact hWH_prod_int.aestronglyMeasurable
      rw [h1, integral_prod _ hWH_prod_int]
      refine integral_congr_ae ((hπ 0).mono fun t ht => ?_)
      have hZt : 0 < Z t := lt_of_lt_of_le hc (hZ_bounds t ht).1
      dsimp only
      rw [show μt t = densityProbMeasure piMeas (Wt t) from rfl,
        integral_densityProbMeasure piMeas (Wt t) (hWt_m t) (Eventually.of_forall fun _ => hW_nn _) hZt]
      change ∫ y, W (e0.symm (t, y)) * H (e0.symm (t, y)) ∂piMeas =
        Z t * ((∫ y, W (e0.symm (t, y)) * H (e0.symm (t, y)) ∂piMeas) / Z t)
      rw [mul_div_cancel₀ _ hZt.ne']
    let Fbar : ℝ → ℝ := fun t => ∫ y, f (e0.symm (t, y)) ∂(μt t)
    let Gbar : ℝ → ℝ := fun t => ∫ y, g (e0.symm (t, y)) ∂(μt t)
    have hbar_m : ∀ (H : (Fin (m + 1) → ℝ) → ℝ), Measurable H →
        Measurable (fun t : ℝ => ∫ y, H (e0.symm (t, y)) ∂(μt t)) := by
      intro H hH
      have hnum_m : Measurable (fun t : ℝ => ∫ y, Wt t y * H (e0.symm (t, y)) ∂piMeas) :=
        ((hW_m.mul hH).comp e0.symm.measurable).stronglyMeasurable.integral_prod_right'.measurable
      let fn : ℝ → ℝ := fun t =>
        if 0 < Z t then (∫ y, Wt t y * H (e0.symm (t, y)) ∂piMeas) / Z t else 0
      have hfn_eq : (fun t : ℝ => ∫ y, H (e0.symm (t, y)) ∂(μt t)) = fn := by
        funext t
        dsimp only [fn, μt]
        by_cases hZt : 0 < Z t
        · simp only [hZt, ↓reduceIte]
          exact integral_densityProbMeasure piMeas (Wt t) (hWt_m t) (Eventually.of_forall fun _ => hW_nn _) hZt _
        · simp only [hZt, ↓reduceIte]
          have hZle : Z t ≤ 0 := not_lt.mp hZt
          have hZ0 : ENNReal.ofReal (Z t) = 0 := ENNReal.ofReal_eq_zero.mpr hZle
          unfold densityProbMeasure
          change ∫ y, H (e0.symm (t, y)) ∂((ENNReal.ofReal (Z t))⁻¹ • _) = 0
          rw [hZ0, ENNReal.inv_zero, integral_smul_measure, ENNReal.toReal_top, zero_smul]
      rw [hfn_eq]
      exact Measurable.ite (measurableSet_lt measurable_const hZ_m) (hnum_m.div hZ_m) measurable_const
    have hbar_bd : ∀ (H : (Fin (m + 1) → ℝ) → ℝ) (BH : ℝ),
        0 ≤ BH → Measurable H → (∀ x ∈ OpenCube (Fin (m + 1)), |H x| ≤ BH) →
        ∀ t ∈ Set.Ioo (0 : ℝ) 1, |∫ y, H (e0.symm (t, y)) ∂(μt t)| ≤ BH := by
      intro H BH hBH hH hH_bd t ht
      have hZt : 0 < Z t := lt_of_lt_of_le hc (hZ_bounds t ht).1
      have : IsProbabilityMeasure (μt t) :=
        densityProbMeasure_isProb piMeas (Wt t) (hWt_m t) (hWt_int t ht)
          (Eventually.of_forall fun _ => hW_nn _) hZt
      have hae_μt : ∀ᵐ y ∂(μt t), y ∈ OpenCube (Fin m) := by
        rw [ae_iff]; unfold μt densityProbMeasure
        rw [Measure.smul_apply, smul_eq_mul,
          withDensity_absolutelyContinuous piMeas _ (ae_iff.mp hae_m), mul_zero]
      have hintH : Integrable (fun y => H (e0.symm (t, y))) (μt t) :=
        Integrable.of_bound (hH.comp (e0.symm.measurable.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
          BH (hae_μt.mono fun y hy => by rw [Real.norm_eq_abs]; exact hH_bd _ (he0_mem ht hy))
      calc |∫ y, H (e0.symm (t, y)) ∂(μt t)|
          ≤ ∫ y, |H (e0.symm (t, y))| ∂(μt t) := abs_integral_le_integral_abs
        _ ≤ ∫ _y, BH ∂(μt t) := integral_mono_ae hintH.abs (integrable_const BH)
            (hae_μt.mono fun y hy => hH_bd _ (he0_mem ht hy))
        _ = BH := by simp
    have hbar_mono : ∀ (H : (Fin (m + 1) → ℝ) → ℝ) (BH : ℝ),
        0 ≤ BH → Measurable H → (∀ x ∈ OpenCube (Fin (m + 1)), |H x| ≤ BH) →
        MonotoneOn H (OpenCube (Fin (m + 1))) →
        MonotoneOn (fun t : ℝ => ∫ y, H (e0.symm (t, y)) ∂(μt t)) (Set.Ioo (0 : ℝ) 1) := by
      intro H BH hBH hH hH_bd hH_mono t₁ ht₁ t₂ ht₂ ht
      have hZt₁ : 0 < Z t₁ := lt_of_lt_of_le hc (hZ_bounds t₁ ht₁).1
      have : IsProbabilityMeasure (μt t₁) :=
        densityProbMeasure_isProb piMeas (Wt t₁) (hWt_m t₁) (hWt_int t₁ ht₁)
          (Eventually.of_forall fun _ => hW_nn _) hZt₁
      have hae_μt1 : ∀ᵐ y ∂(μt t₁), y ∈ OpenCube (Fin m) := by
        rw [ae_iff]; unfold μt densityProbMeasure
        rw [Measure.smul_apply, smul_eq_mul,
          withDensity_absolutelyContinuous piMeas _ (ae_iff.mp hae_m), mul_zero]
      have hint1 : Integrable (fun y => H (e0.symm (t₁, y))) (μt t₁) :=
        Integrable.of_bound (hH.comp (e0.symm.measurable.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
          BH (hae_μt1.mono fun y hy => by rw [Real.norm_eq_abs]; exact hH_bd _ (he0_mem ht₁ hy))
      have hint2 : Integrable (fun y => H (e0.symm (t₂, y))) (μt t₁) :=
        Integrable.of_bound (hH.comp (e0.symm.measurable.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
          BH (hae_μt1.mono fun y hy => by rw [Real.norm_eq_abs]; exact hH_bd _ (he0_mem ht₂ hy))
      have hstep1 : ∫ y, H (e0.symm (t₁, y)) ∂(μt t₁) ≤ ∫ y, H (e0.symm (t₂, y)) ∂(μt t₁) :=
        integral_mono_ae hint1 hint2 (hae_μt1.mono fun y hy =>
          hH_mono (he0_mem ht₁ hy) (he0_mem ht₂ hy) (fun i =>
            Fin.cases (by simpa [e0] using ht) (fun _ => by simp [e0]) i))
      have hstep2 : ∫ y, H (e0.symm (t₂, y)) ∂(μt t₁) ≤ ∫ y, H (e0.symm (t₂, y)) ∂(μt t₂) :=
        hslice_mlr ht₁ ht₂ ht (fun y => H (e0.symm (t₂, y)))
          (hH.comp (e0.symm.measurable.comp (measurable_const.prodMk measurable_id)))
          BH (fun y hy => hH_bd _ (he0_mem ht₂ hy))
          (fun y₁ hy₁ y₂ hy₂ hy => hH_mono (he0_mem ht₂ hy₁) (he0_mem ht₂ hy₂)
            (fun i => Fin.cases (by simp [e0]) (fun j => by simpa [e0] using hy j) i))
      exact hstep1.trans hstep2
    rw [hdisint f Bf hf_m hf_bd, hdisint g Bg hg_m hg_bd,
      hdisint (fun x => f x * g x) (Bf * Bg) (hf_m.mul hg_m)
        (fun x hx => by
          rw [abs_mul]; exact mul_le_mul (hf_bd x hx) (hg_bd x hx) (abs_nonneg _) hBf_nn)]
    have h1d := chebyshev_1d ν₀ hae_ν₀ Fbar Gbar (hbar_m f hf_m) (hbar_m g hg_m) Bf Bg
      (hbar_bd f Bf hBf_nn hf_m hf_bd) (hbar_bd g Bg hBg_nn hg_m hg_bd)
      (hbar_mono f Bf hBf_nn hf_m hf_bd hf_mono) (hbar_mono g Bg hBg_nn hg_m hg_bd hg_mono)
    refine h1d.trans ?_
    have hint_FG : Integrable (fun t => Fbar t * Gbar t) ν₀ :=
      Integrable.of_bound ((hbar_m f hf_m).mul (hbar_m g hg_m)).aestronglyMeasurable (Bf * Bg)
        (hae_ν₀.mono fun t ht => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hbar_bd f Bf hBf_nn hf_m hf_bd t ht)
            (hbar_bd g Bg hBg_nn hg_m hg_bd t ht) (abs_nonneg _) hBf_nn)
    have hint_prod : Integrable (fun t => ∫ y, f (e0.symm (t, y)) * g (e0.symm (t, y)) ∂(μt t)) ν₀ :=
      Integrable.of_bound (hbar_m (fun x => f x * g x) (hf_m.mul hg_m)).aestronglyMeasurable (Bf * Bg)
        (hae_ν₀.mono fun t ht => by
          rw [Real.norm_eq_abs]
          exact hbar_bd (fun x => f x * g x) (Bf * Bg) (mul_nonneg hBf_nn hBg_nn) (hf_m.mul hg_m)
            (fun x hx => by rw [abs_mul]; exact mul_le_mul (hf_bd x hx) (hg_bd x hx) (abs_nonneg _) hBf_nn) t ht)
    refine integral_mono_ae hint_FG hint_prod (hae_ν₀.mono fun t ht => ?_)
    exact hslice_fkg t ht (fun y => f (e0.symm (t, y))) (fun y => g (e0.symm (t, y)))
      (hf_m.comp (e0.symm.measurable.comp (measurable_const.prodMk measurable_id)))
      (hg_m.comp (e0.symm.measurable.comp (measurable_const.prodMk measurable_id)))
      Bf Bg (fun y hy => hf_bd _ (he0_mem ht hy)) (fun y hy => hg_bd _ (he0_mem ht hy))
      (fun y₁ hy₁ y₂ hy₂ hy => hf_mono (he0_mem ht hy₁) (he0_mem ht hy₂)
        (fun i => Fin.cases (by simp [e0]) (fun j => by simpa [e0] using hy j) i))
      (fun y₁ hy₁ y₂ hy₂ hy => hg_mono (he0_mem ht hy₁) (he0_mem ht hy₂)
        (fun i => Fin.cases (by simp [e0]) (fun j => by simpa [e0] using hy j) i))

/-- Positive association (FKG inequality) on `(0, 1)^V` for any finite index set `V`. -/
theorem fkg_openCube {V : Type*} [Fintype V] [DecidableEq V]
    (π : V → Measure ℝ) [∀ v, IsProbabilityMeasure (π v)]
    (hπ : ∀ v, ∀ᵐ t ∂(π v), t ∈ Set.Ioo (0 : ℝ) 1)
    (W : (V → ℝ) → ℝ) (hW_m : Measurable W) (hW_nn : ∀ x, 0 ≤ W x)
    (c C : ℝ) (hc : 0 < c) (hW_bd : ∀ x ∈ OpenCube V, c ≤ W x ∧ W x ≤ C)
    (hW_lsm : IsLogSupermodOnCube W)
    (f g : (V → ℝ) → ℝ) (hf_m : Measurable f) (hg_m : Measurable g)
    (Bf Bg : ℝ) (hf_bd : ∀ x ∈ OpenCube V, |f x| ≤ Bf) (hg_bd : ∀ x ∈ OpenCube V, |g x| ≤ Bg)
    (hf_mono : MonotoneOn f (OpenCube V)) (hg_mono : MonotoneOn g (OpenCube V)) :
    let μW := densityProbMeasure (Measure.pi π) W
    (∫ x, f x ∂μW) * (∫ x, g x ∂μW) ≤ ∫ x, f x * g x ∂μW := by
  intro μW
  let m := Fintype.card V
  let e : V ≃ Fin m := Fintype.equivFin V
  let em : (V → ℝ) ≃ᵐ (Fin m → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) e
  let π' : Fin m → Measure ℝ := fun i => π (e.symm i)
  have hπ' : ∀ i, ∀ᵐ t ∂(π' i), t ∈ Set.Ioo (0 : ℝ) 1 := fun i => hπ (e.symm i)
  have hmp : MeasurePreserving em (Measure.pi π) (Measure.pi π') := by
    refine ⟨em.measurable, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply em.measurable (MeasurableSet.univ_pi hs)]
    have hpre : em ⁻¹' Set.univ.pi s = Set.univ.pi (fun v : V => s (e v)) := by
      ext x; simp [em, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
      exact ⟨fun h v => by simpa using h (e v), fun h i => by simpa using h (e.symm i)⟩
    rw [hpre, Measure.pi_pi]
    symm
    refine (Equiv.prod_comp e (fun i : Fin m => π' i (s i))).symm.trans ?_
    refine Fintype.prod_congr _ _ fun v => ?_
    dsimp [π']; rw [e.symm_apply_apply]
  have hem_symm_apply : ∀ (y : Fin m → ℝ) (v : V), em.symm y v = y (e v) := fun y v => by
    change (MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) e).symm y v = y (e v)
    simp [MeasurableEquiv.piCongrLeft]
  have hem_mem : ∀ {y : Fin m → ℝ}, y ∈ OpenCube (Fin m) → em.symm y ∈ OpenCube V :=
    fun hy v => by rw [hem_symm_apply]; exact hy (e v)
  have hem_le : ∀ {y₁ y₂ : Fin m → ℝ}, y₁ ≤ y₂ → em.symm y₁ ≤ em.symm y₂ :=
    fun hy v => by rw [hem_symm_apply, hem_symm_apply]; exact hy (e v)
  let W' : (Fin m → ℝ) → ℝ := W ∘ em.symm
  have hW'_lsm : IsLogSupermodOnCube W' := by
    refine ⟨fun y hy => hW_lsm.1 _ (hem_mem hy),
      fun i {y₁ y₂} hy₁ hy₂ hy {a b} ha hb hab => ?_⟩
    have hupd : ∀ (y : Fin m → ℝ) (s : ℝ),
        em.symm (Function.update y i s) = Function.update (em.symm y) (e.symm i) s := by
      intro y s; ext v
      rw [hem_symm_apply]
      by_cases hv : v = e.symm i
      · subst hv; simp
      · have hne : e v ≠ i := fun h => hv (by rw [← h, e.symm_apply_apply])
        simp [hv, hne, hem_symm_apply]
    dsimp only [W', Function.comp_apply]
    rw [hupd, hupd, hupd, hupd]
    exact hW_lsm.2 (e.symm i) (hem_mem hy₁) (hem_mem hy₂) (hem_le hy) ha hb hab
  have hfkg' := fkg_fin m π' hπ' W' (hW_m.comp em.symm.measurable) (fun _ => hW_nn _)
    c C hc (fun y hy => hW_bd _ (hem_mem hy)) hW'_lsm
    (f ∘ em.symm) (g ∘ em.symm) (hf_m.comp em.symm.measurable) (hg_m.comp em.symm.measurable)
    Bf Bg (fun y hy => hf_bd _ (hem_mem hy)) (fun y hy => hg_bd _ (hem_mem hy))
    (fun _ hy₁ _ hy₂ hy => hf_mono (hem_mem hy₁) (hem_mem hy₂) (hem_le hy))
    (fun _ hy₁ _ hy₂ hy => hg_mono (hem_mem hy₁) (hem_mem hy₂) (hem_le hy))
  have htrans : ∀ (H : (V → ℝ) → ℝ) (BH : ℝ),
      Measurable H → (∀ x ∈ OpenCube V, |H x| ≤ BH) →
      ∫ x, H x ∂μW = ∫ y, H (em.symm y) ∂(densityProbMeasure (Measure.pi π') W') := by
    intro H BH hH hH_bd
    have haeV := ae_openCube π hπ
    have haeM := ae_openCube π' hπ'
    have hC_pos : 0 < C := by
      let xh : V → ℝ := fun _ => 1 / 2
      exact lt_of_lt_of_le hc ((hW_bd xh (fun _ => by norm_num [xh])).1.trans
        (hW_bd xh (fun _ => by norm_num [xh])).2)
    have hZ1 : 0 < ∫ x, W x ∂(Measure.pi π) := by
      have hint : Integrable W (Measure.pi π) :=
        Integrable.of_bound hW_m.aestronglyMeasurable C
          (haeV.mono fun x hx => by rw [Real.norm_eq_abs, abs_of_nonneg (hW_nn _)]; exact (hW_bd x hx).2)
      have hle : c ≤ ∫ x, W x ∂(Measure.pi π) := by
        calc c = ∫ _x, c ∂(Measure.pi π) := by simp
          _ ≤ ∫ x, W x ∂(Measure.pi π) := integral_mono_ae (integrable_const c) hint
              (haeV.mono fun x hx => (hW_bd x hx).1)
      exact lt_of_lt_of_le hc hle
    have hZ_eq : ∫ x, W x ∂(Measure.pi π) = ∫ y, W' y ∂(Measure.pi π') := by
      rw [← hmp.map_eq, integral_map em.measurable.aemeasurable]
      · refine integral_congr_ae (Eventually.of_forall fun x => by simp [W'])
      · rw [hmp.map_eq]
        exact (Integrable.of_bound (hW_m.comp em.symm.measurable).aestronglyMeasurable C
          (haeM.mono fun y hy => by
            dsimp only [Function.comp_apply]
            rw [Real.norm_eq_abs, abs_of_nonneg (hW_nn _)]
            exact (hW_bd _ (hem_mem hy)).2)).aestronglyMeasurable
    have hZ2 : 0 < ∫ y, W' y ∂(Measure.pi π') := hZ_eq ▸ hZ1
    rw [integral_densityProbMeasure (Measure.pi π) W hW_m (Eventually.of_forall hW_nn) hZ1,
      integral_densityProbMeasure (Measure.pi π') W' (hW_m.comp em.symm.measurable)
        (Eventually.of_forall fun _ => hW_nn _) hZ2, ← hZ_eq]
    congr 1
    have hInt' : Integrable (fun y => W' y * H (em.symm y)) (Measure.pi π') :=
      Integrable.of_bound ((hW_m.comp em.symm.measurable).mul (hH.comp em.symm.measurable)).aestronglyMeasurable
        (C * |BH|) (haeM.mono fun y hy => by
          dsimp only [W', Function.comp_apply]
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW_nn _)]
          exact mul_le_mul (hW_bd _ (hem_mem hy)).2
            ((hH_bd _ (hem_mem hy)).trans (le_abs_self _)) (abs_nonneg _) hC_pos.le)
    rw [← hmp.map_eq, integral_map em.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact hInt'.aestronglyMeasurable)]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp [W'])
  have hBf_nn : 0 ≤ |Bf| := abs_nonneg _
  rw [htrans f Bf hf_m hf_bd, htrans g Bg hg_m hg_bd,
    htrans (fun x => f x * g x) (|Bf| * |Bg|) (hf_m.mul hg_m)
      (fun x hx => by
        rw [abs_mul]
        exact mul_le_mul ((hf_bd x hx).trans (le_abs_self _))
          ((hg_bd x hx).trans (le_abs_self _)) (abs_nonneg _) hBf_nn)]
  exact hfkg'

/-- Monotone Likelihood Ratio stochastic domination from FKG:
if `W_P` satisfies FKG on `(0, 1)^V` and `W_Q / W_P` is decreasing (`AntitoneOn`) on `(0, 1)^V`,
then `E_{μ_Q}[f] ≤ E_{μ_P}[f]` for every bounded measurable `MonotoneOn` function `f`. -/
theorem stoch_le_of_antitone_ratio {V : Type*} [Fintype V] [DecidableEq V]
    (π : V → Measure ℝ) [∀ v, IsProbabilityMeasure (π v)]
    (hπ : ∀ v, ∀ᵐ t ∂(π v), t ∈ Set.Ioo (0 : ℝ) 1)
    (W_Q W_P : (V → ℝ) → ℝ) (hWQ_m : Measurable W_Q) (hWP_m : Measurable W_P)
    (hWQ_nn : ∀ x, 0 ≤ W_Q x) (hWP_nn : ∀ x, 0 ≤ W_P x)
    (cQ CQ cP CP : ℝ) (hcQ : 0 < cQ) (hcP : 0 < cP)
    (hWQ_bd : ∀ x ∈ OpenCube V, cQ ≤ W_Q x ∧ W_Q x ≤ CQ)
    (hWP_bd : ∀ x ∈ OpenCube V, cP ≤ W_P x ∧ W_P x ≤ CP)
    (hWP_lsm : IsLogSupermodOnCube W_P)
    (hratio : ∀ x ∈ OpenCube V, ∀ y ∈ OpenCube V, x ≤ y → W_Q y * W_P x ≤ W_Q x * W_P y)
    (f : (V → ℝ) → ℝ) (hf_m : Measurable f) (Bf : ℝ) (hf_bd : ∀ x ∈ OpenCube V, |f x| ≤ Bf)
    (hf_mono : MonotoneOn f (OpenCube V)) :
    ∫ x, f x ∂(densityProbMeasure (Measure.pi π) W_Q) ≤
      ∫ x, f x ∂(densityProbMeasure (Measure.pi π) W_P) := by
  have hae := ae_openCube π hπ
  have hCP_pos : 0 < CP := by
    let xh : V → ℝ := fun _ => 1 / 2
    exact lt_of_lt_of_le hcP ((hWP_bd xh (fun _ => by norm_num [xh])).1.trans
      (hWP_bd xh (fun _ => by norm_num [xh])).2)
  have hCQ_pos : 0 < CQ := by
    let xh : V → ℝ := fun _ => 1 / 2
    exact lt_of_lt_of_le hcQ ((hWQ_bd xh (fun _ => by norm_num [xh])).1.trans
      (hWQ_bd xh (fun _ => by norm_num [xh])).2)
  let nr : (V → ℝ) → ℝ := fun x => if x ∈ OpenCube V then -(W_Q x / W_P x) else 0
  have hnr_m : Measurable nr :=
    Measurable.ite (measurableSet_openCube V) ((hWQ_m.div hWP_m).neg) measurable_const
  have hnr_bd : ∀ x ∈ OpenCube V, |nr x| ≤ CQ / cP := by
    intro x hx; dsimp only [nr]; simp only [hx, ↓reduceIte, abs_neg]
    have hQ := hWQ_bd x hx; have hP := hWP_bd x hx
    rw [abs_of_nonneg (div_nonneg (hcQ.le.trans hQ.1) (hcP.le.trans hP.1))]
    exact div_le_div₀ hCQ_pos.le hQ.2 hcP hP.1
  have hnr_mono : MonotoneOn nr (OpenCube V) := by
    intro x hx y hy hxy; dsimp only [nr]; simp only [hx, hy, ↓reduceIte, neg_le_neg_iff]
    rw [div_le_div_iff₀ (lt_of_lt_of_le hcP (hWP_bd y hy).1) (lt_of_lt_of_le hcP (hWP_bd x hx).1)]
    exact hratio x hx y hy hxy
  have hcov := fkg_openCube π hπ W_P hWP_m hWP_nn cP CP hcP hWP_bd hWP_lsm
    f nr hf_m hnr_m Bf (CQ / cP) hf_bd hnr_bd hf_mono hnr_mono
  have hZQ : 0 < ∫ x, W_Q x ∂(Measure.pi π) := by
    have hI : Integrable W_Q (Measure.pi π) :=
      Integrable.of_bound hWQ_m.aestronglyMeasurable CQ
        (hae.mono fun x hx => by rw [Real.norm_eq_abs, abs_of_nonneg (hWQ_nn _)]; exact (hWQ_bd x hx).2)
    exact lt_of_lt_of_le hcQ (by
      calc cQ = ∫ _x, cQ ∂(Measure.pi π) := by simp
        _ ≤ ∫ x, W_Q x ∂(Measure.pi π) := integral_mono_ae (integrable_const cQ) hI
            (hae.mono fun x hx => (hWQ_bd x hx).1))
  have hZP : 0 < ∫ x, W_P x ∂(Measure.pi π) := by
    have hI : Integrable W_P (Measure.pi π) :=
      Integrable.of_bound hWP_m.aestronglyMeasurable CP
        (hae.mono fun x hx => by rw [Real.norm_eq_abs, abs_of_nonneg (hWP_nn _)]; exact (hWP_bd x hx).2)
    exact lt_of_lt_of_le hcP (by
      calc cP = ∫ _x, cP ∂(Measure.pi π) := by simp
        _ ≤ ∫ x, W_P x ∂(Measure.pi π) := integral_mono_ae (integrable_const cP) hI
            (hae.mono fun x hx => (hWP_bd x hx).1))
  have hnr_int : ∫ x, nr x ∂(densityProbMeasure (Measure.pi π) W_P) =
      -(∫ x, W_Q x ∂(Measure.pi π)) / (∫ x, W_P x ∂(Measure.pi π)) := by
    rw [integral_densityProbMeasure (Measure.pi π) W_P hWP_m (Eventually.of_forall hWP_nn) hZP, neg_div]
    have heq : ∫ x, W_P x * nr x ∂(Measure.pi π) = ∫ x, -W_Q x ∂(Measure.pi π) := by
      refine integral_congr_ae (hae.mono fun x hx => ?_)
      dsimp only [nr]; simp only [hx, ↓reduceIte, mul_neg]
      have hp : 0 < W_P x := lt_of_lt_of_le hcP (hWP_bd x hx).1
      rw [mul_div_cancel₀ _ hp.ne']
    rw [heq, integral_neg, neg_div]
  have hfnr_int : ∫ x, f x * nr x ∂(densityProbMeasure (Measure.pi π) W_P) =
      -((∫ x, W_Q x ∂(Measure.pi π)) / (∫ x, W_P x ∂(Measure.pi π))) *
        ∫ x, f x ∂(densityProbMeasure (Measure.pi π) W_Q) := by
    rw [integral_densityProbMeasure (Measure.pi π) W_P hWP_m (Eventually.of_forall hWP_nn) hZP,
      integral_densityProbMeasure (Measure.pi π) W_Q hWQ_m (Eventually.of_forall hWQ_nn) hZQ]
    have heq : ∫ x, W_P x * (f x * nr x) ∂(Measure.pi π) = ∫ x, -(W_Q x * f x) ∂(Measure.pi π) := by
      refine integral_congr_ae (hae.mono fun x hx => ?_)
      dsimp only [nr]; simp only [hx, ↓reduceIte]
      have hp : 0 < W_P x := lt_of_lt_of_le hcP (hWP_bd x hx).1
      calc W_P x * (f x * -(W_Q x / W_P x)) = -((W_P x * (W_Q x / W_P x)) * f x) := by ring
        _ = -(W_Q x * f x) := by rw [mul_div_cancel₀ _ hp.ne']
    rw [heq, integral_neg]
    field_simp [hZQ.ne', hZP.ne']
  dsimp only at hcov
  rw [hnr_int, hfnr_int] at hcov
  have hratio_pos : 0 < (∫ x, W_Q x ∂(Measure.pi π)) / (∫ x, W_P x ∂(Measure.pi π)) := div_pos hZQ hZP
  have hneg_eq : (∫ x, f x ∂densityProbMeasure (Measure.pi π) W_P) *
      (-(∫ x, W_Q x ∂Measure.pi π) / ∫ x, W_P x ∂Measure.pi π) =
      -((∫ x, W_Q x ∂Measure.pi π) / ∫ x, W_P x ∂Measure.pi π) *
        (∫ x, f x ∂densityProbMeasure (Measure.pi π) W_P) := by ring
  rw [hneg_eq] at hcov
  have hmul_le : ((∫ x, W_Q x ∂Measure.pi π) / ∫ x, W_P x ∂Measure.pi π) *
      (∫ x, f x ∂densityProbMeasure (Measure.pi π) W_Q) ≤
      ((∫ x, W_Q x ∂Measure.pi π) / ∫ x, W_P x ∂Measure.pi π) *
      (∫ x, f x ∂densityProbMeasure (Measure.pi π) W_P) := by linarith
  exact le_of_mul_le_mul_left hmul_le hratio_pos

/-! ### 5. First-Derivative Criteria for `IsLogSupermodOnCube` and `AntitoneOn` Ratio -/

/-- Sufficient 1D log-derivative criterion for `IsLogSupermodOnCube W`:
if along every coordinate `i`, `s ↦ log (W (update x i s))` has derivative `d i (update x i s)` on `(0, 1)`,
and `d i x ≤ d i y` whenever `x ≤ y` on `OpenCube V` with `x i = y i`, then `IsLogSupermodOnCube W`. -/
theorem isLogSupermodOnCube_of_logDeriv_mono {V : Type*} [DecidableEq V]
    (W : (V → ℝ) → ℝ) (d : V → (V → ℝ) → ℝ)
    (hW_pos : ∀ x ∈ OpenCube V, 0 < W x)
    (hderiv : ∀ (i : V) (x : V → ℝ), x ∈ OpenCube V → ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun t => Real.log (W (Function.update x i t)))
        (d i (Function.update x i s)) s)
    (hmono : ∀ (i : V) {x y : V → ℝ}, x ∈ OpenCube V → y ∈ OpenCube V → x ≤ y → x i = y i →
      d i x ≤ d i y) :
    IsLogSupermodOnCube W := by
  refine ⟨hW_pos, fun i {x y} hx hy hxy {a b} ha hb hab => ?_⟩
  let φ : ℝ → ℝ := fun s =>
    Real.log (W (Function.update y i s)) - Real.log (W (Function.update x i s))
  have hφ_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt φ (d i (Function.update y i s) - d i (Function.update x i s)) s :=
    fun s hs => (hderiv i y hy s hs).sub (hderiv i x hx s hs)
  have hIcc_sub : Set.Icc a b ⊆ Set.Ioo (0 : ℝ) 1 := fun s hs =>
    ⟨lt_of_lt_of_le ha.1 hs.1, lt_of_le_of_lt hs.2 hb.2⟩
  have hφ_mono : MonotoneOn φ (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact fun s hs => (hφ_deriv s (hIcc_sub hs)).continuousAt.continuousWithinAt
    · exact fun s hs => (hφ_deriv s (hIcc_sub (interior_subset hs))).differentiableAt.differentiableWithinAt
    · intro s hs
      have hsIoo : s ∈ Set.Ioo (0 : ℝ) 1 := hIcc_sub (interior_subset hs)
      rw [(hφ_deriv s hsIoo).deriv]
      have hx' : Function.update x i s ∈ OpenCube V := fun v => by
        by_cases hv : v = i <;> [simpa [hv] using hsIoo; simpa [hv] using hx v]
      have hy' : Function.update y i s ∈ OpenCube V := fun v => by
        by_cases hv : v = i <;> [simpa [hv] using hsIoo; simpa [hv] using hy v]
      have hxy' : Function.update x i s ≤ Function.update y i s := fun v => by
        by_cases hv : v = i <;> [simp [hv]; simpa [hv] using hxy v]
      exact sub_nonneg.mpr (hmono i hx' hy' hxy' (by simp))
  have hle := hφ_mono (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  dsimp only [φ] at hle
  have hpos_xa : 0 < W (Function.update x i a) := hW_pos _ (fun v => by
    by_cases hv : v = i <;> [simpa [hv] using ha; simpa [hv] using hx v])
  have hpos_xb : 0 < W (Function.update x i b) := hW_pos _ (fun v => by
    by_cases hv : v = i <;> [simpa [hv] using hb; simpa [hv] using hx v])
  have hpos_ya : 0 < W (Function.update y i a) := hW_pos _ (fun v => by
    by_cases hv : v = i <;> [simpa [hv] using ha; simpa [hv] using hy v])
  have hpos_yb : 0 < W (Function.update y i b) := hW_pos _ (fun v => by
    by_cases hv : v = i <;> [simpa [hv] using hb; simpa [hv] using hy v])
  have hlog_le : Real.log (W (Function.update x i b) * W (Function.update y i a)) ≤
      Real.log (W (Function.update y i b) * W (Function.update x i a)) := by
    rw [Real.log_mul hpos_xb.ne' hpos_ya.ne', Real.log_mul hpos_yb.ne' hpos_xa.ne']
    linarith
  exact (Real.log_le_log_iff (mul_pos hpos_xb hpos_ya) (mul_pos hpos_yb hpos_xa)).mp hlog_le

/-- Sufficient 1D log-derivative criterion for `W_Q / W_P` being `AntitoneOn` on `OpenCube V`. -/
theorem antitoneOn_ratio_of_logDeriv_le {V : Type*} [Fintype V] [DecidableEq V]
    (W_Q W_P : (V → ℝ) → ℝ) (d_Q d_P : V → (V → ℝ) → ℝ)
    (hWQ_pos : ∀ x ∈ OpenCube V, 0 < W_Q x)
    (hWP_pos : ∀ x ∈ OpenCube V, 0 < W_P x)
    (hderivQ : ∀ (i : V) (x : V → ℝ), x ∈ OpenCube V → ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun t => Real.log (W_Q (Function.update x i t)))
        (d_Q i (Function.update x i s)) s)
    (hderivP : ∀ (i : V) (x : V → ℝ), x ∈ OpenCube V → ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun t => Real.log (W_P (Function.update x i t)))
        (d_P i (Function.update x i s)) s)
    (hle : ∀ (i : V) (x : V → ℝ), x ∈ OpenCube V → d_Q i x ≤ d_P i x) :
    ∀ x ∈ OpenCube V, ∀ y ∈ OpenCube V, x ≤ y → W_Q y * W_P x ≤ W_Q x * W_P y := by
  intro x hx y hy hxy
  -- Telescope coordinate by coordinate along `e : Fin m ≃ V`
  let m := Fintype.card V
  let e : Fin m ≃ V := (Fintype.equivFin V).symm
  let interp : ℕ → V → ℝ := fun k v => if (e.symm v).1 < k then y v else x v
  have hinterp_mem : ∀ k, interp k ∈ OpenCube V := fun k v => by
    dsimp only [interp]; split_ifs <;> [exact hy v; exact hx v]
  have h0 : interp 0 = x := by ext v; simp [interp]
  have hm : interp m = y := by ext v; simp [interp, (e.symm v).2]
  have h1d : ∀ (i : V) (z : V → ℝ), z ∈ OpenCube V →
      ∀ (a b : ℝ), a ∈ Set.Ioo (0 : ℝ) 1 → b ∈ Set.Ioo (0 : ℝ) 1 → a ≤ b →
        W_Q (Function.update z i b) * W_P (Function.update z i a) ≤
          W_Q (Function.update z i a) * W_P (Function.update z i b) := by
    intro i z hz a b ha hb hab
    let φ : ℝ → ℝ := fun s =>
      Real.log (W_P (Function.update z i s)) - Real.log (W_Q (Function.update z i s))
    have hIcc : Set.Icc a b ⊆ Set.Ioo (0 : ℝ) 1 := fun s hs =>
      ⟨lt_of_lt_of_le ha.1 hs.1, lt_of_le_of_lt hs.2 hb.2⟩
    have hφ_d : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt φ (d_P i (Function.update z i s) - d_Q i (Function.update z i s)) s :=
      fun s hs => (hderivP i z hz s hs).sub (hderivQ i z hz s hs)
    have hφ_mono : MonotoneOn φ (Set.Icc a b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
      · exact fun s hs => (hφ_d s (hIcc hs)).continuousAt.continuousWithinAt
      · exact fun s hs => (hφ_d s (hIcc (interior_subset hs))).differentiableAt.differentiableWithinAt
      · intro s hs
        have hsIoo := hIcc (interior_subset hs)
        rw [(hφ_d s hsIoo).deriv]
        refine sub_nonneg.mpr (hle i _ fun v => ?_)
        by_cases hv : v = i <;> [simpa [hv] using hsIoo; simpa [hv] using hz v]
    have hφ_le := hφ_mono (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
    dsimp only [φ] at hφ_le
    have hQa : 0 < W_Q (Function.update z i a) := hWQ_pos _ (fun v => by
      by_cases hv : v = i <;> [simpa [hv] using ha; simpa [hv] using hz v])
    have hQb : 0 < W_Q (Function.update z i b) := hWQ_pos _ (fun v => by
      by_cases hv : v = i <;> [simpa [hv] using hb; simpa [hv] using hz v])
    have hPa : 0 < W_P (Function.update z i a) := hWP_pos _ (fun v => by
      by_cases hv : v = i <;> [simpa [hv] using ha; simpa [hv] using hz v])
    have hPb : 0 < W_P (Function.update z i b) := hWP_pos _ (fun v => by
      by_cases hv : v = i <;> [simpa [hv] using hb; simpa [hv] using hz v])
    refine (Real.log_le_log_iff (mul_pos hQb hPa) (mul_pos hQa hPb)).mp ?_
    rw [Real.log_mul hQb.ne' hPa.ne', Real.log_mul hQa.ne' hPb.ne']
    linarith
  suffices hk : ∀ k : ℕ, k ≤ m → W_Q (interp k) * W_P x ≤ W_Q x * W_P (interp k) by
    simpa [hm] using hk m le_rfl
  intro k
  induction k with
  | zero => intro _; rw [h0, mul_comm]
  | succ k ih =>
    intro hkm
    have hlt : k < m := Nat.lt_of_succ_le hkm
    have hprev := ih (Nat.le_of_lt hlt)
    let i0 : V := e ⟨k, hlt⟩
    have hupd_a : Function.update (interp k) i0 (x i0) = interp k := by
      ext v; by_cases hv : v = i0
      · subst hv; simp [interp, i0]
      · simp [hv]
    have hupd_b : Function.update (interp k) i0 (y i0) = interp (k + 1) := by
      ext v; by_cases hv : v = i0
      · subst hv; simp [interp, i0]
      · simp only [Function.update_of_ne hv, interp]
        have hne : (e.symm v).1 ≠ k := fun h => hv (by
          have : e.symm v = ⟨k, hlt⟩ := Fin.ext h
          rw [← e.apply_symm_apply v, this])
        by_cases h1 : (e.symm v).1 < k
        · have h2 : (e.symm v).1 < k + 1 := Nat.lt_succ_of_lt h1; simp [h1, h2]
        · have h2 : ¬ ((e.symm v).1 < k + 1) := by omega
          simp [h1, h2]
    have hstep := h1d i0 (interp k) (hinterp_mem k) (x i0) (y i0) (hx i0) (hy i0) (hxy i0)
    rw [hupd_a, hupd_b] at hstep
    have hPk : 0 < W_P (interp k) := hWP_pos _ (hinterp_mem k)
    have hQk : 0 < W_Q (interp k) := hWQ_pos _ (hinterp_mem k)
    have hmul := mul_le_mul hstep hprev
      (mul_nonneg hQk.le (hWP_pos _ hx).le)
      (mul_nonneg hQk.le (hWP_pos _ (hinterp_mem (k + 1))).le)
    refine le_of_mul_le_mul_right ?_ (mul_pos hQk hPk)
    linarith

/-! ### 6. Concrete `IsLogSupermodOnCube` & Log-Derivative Formulas for Ising and Planar Factors -/

/-- Transverse amplitude `√(1 - t^2)`. -/
def sqrtComp (t : ℝ) : ℝ := Real.sqrt (1 - t ^ 2)

/-- Derivative `-t / √(1 - t^2)` of `sqrtComp` on `(0, 1)`. -/
def sqrtCompDeriv (t : ℝ) : ℝ := -t / Real.sqrt (1 - t ^ 2)

lemma hasDerivAt_sqrtComp {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt sqrtComp (sqrtCompDeriv s) s := by
  have hpos : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have hne : Real.sqrt (1 - s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
  have hneg : HasDerivAt (fun t : ℝ => -(t ^ 2)) (-(2 * s)) s := hsq.neg
  have h1 : HasDerivAt (fun t : ℝ => (1 : ℝ) - t ^ 2) (-(2 * s)) s := by
    convert (hasDerivAt_const s (1 : ℝ)).add hneg using 1
    ring
  have h2 : HasDerivAt sqrtComp (-(2 * s) / (2 * Real.sqrt (1 - s ^ 2))) s := h1.sqrt hpos.ne'
  refine h2.congr_deriv ?_
  unfold sqrtCompDeriv; field_simp [hne]

/-- Incident edge factor `(if u = i then g (x w) else 0) + (if w = i then g (x u) else 0)`. -/
def incEdgeFactor {V : Type*} [DecidableEq V] (g : ℝ → ℝ) (i : V) (x : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u w => (if u = i then g (x w) else 0) + (if w = i then g (x u) else 0),
    fun _ _ => by dsimp; ring⟩

lemma hasDerivAt_edgeValProd_inc {V : Type*} [DecidableEq V]
    (g : ℝ → ℝ) (g' : ℝ) (i : V) (x : V → ℝ) (s : ℝ) (hg : HasDerivAt g g' s) (e : Sym2 V) :
    HasDerivAt (fun t => edgeValProd (fun v => g (Function.update x i t v)) e)
      (g' * incEdgeFactor g i (Function.update x i s) e) s := by
  refine Sym2.ind (fun u w => ?_) e
  have hcomp : ∀ v : V, HasDerivAt (fun t => g (Function.update x i t v))
      (if v = i then g' else 0) s := fun v => by
    by_cases hv : v = i
    · subst hv
      have hfn : (fun t => g (Function.update x v t v)) = g := funext fun t => by simp
      rw [hfn]; simp only [↓reduceIte]; exact hg
    · have hfn : (fun t => g (Function.update x i t v)) = fun _ => g (x v) :=
        funext fun t => by simp [Function.update_of_ne hv]
      rw [hfn]; simp only [hv, ↓reduceIte]; exact hasDerivAt_const s (g (x v))
  refine ((hcomp u).mul (hcomp w)).congr_deriv ?_
  simp only [incEdgeFactor, Sym2.lift_mk]
  by_cases hu : u = i <;> by_cases hw : w = i <;> simp [hu, hw] <;> ring

/-- Coordinate derivative of `log (isingZ E (K_e g(x_u) g(x_w)) (h_v g(x_v)))`. -/
theorem hasDerivAt_log_isingZ_factor {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (K : Sym2 V → ℝ) (h : V → ℝ)
    (g g' : ℝ → ℝ) (i : V) (x : V → ℝ) (s : ℝ) (hg : HasDerivAt g (g' s) s) :
    let x' := Function.update x i s
    let Jz : (V → ℝ) → Sym2 V → ℝ := fun z e => K e * edgeValProd (fun v => g (z v)) e
    let hz : (V → ℝ) → V → ℝ := fun z v => h v * g (z v)
    HasDerivAt (fun t => Real.log (isingZ E (Jz (Function.update x i t)) (hz (Function.update x i t))))
      (g' s * ((∑ e ∈ E, K e * incEdgeFactor g i x' e *
          isingExpect E (Jz x') (hz x') (fun σ => edgeSpin σ e)) +
        h i * isingExpect E (Jz x') (hz x') (fun σ => isingSpin (σ i)))) s := by
  intro x' Jz hz
  let Dσ : (V → Bool) → ℝ := fun σ =>
    g' s * ((∑ e ∈ E, K e * incEdgeFactor g i x' e * edgeSpin σ e) + h i * isingSpin (σ i))
  have hE_d : ∀ σ : V → Bool,
      HasDerivAt (fun t => isingEnergy E (Jz (Function.update x i t)) (hz (Function.update x i t)) σ)
        (Dσ σ) s := by
    intro σ; unfold isingEnergy
    have h1 : HasDerivAt (fun t => ∑ e ∈ E, Jz (Function.update x i t) e * edgeSpin σ e)
        (∑ e ∈ E, (K e * (g' s * incEdgeFactor g i x' e)) * edgeSpin σ e) s :=
      HasDerivAt.fun_sum fun e _ =>
        ((hasDerivAt_edgeValProd_inc g (g' s) i x s hg e).const_mul (K e)).mul_const (edgeSpin σ e)
    have h2 : HasDerivAt (fun t => ∑ v : V, hz (Function.update x i t) v * isingSpin (σ v))
        (∑ v : V, (if v = i then h i * g' s else 0) * isingSpin (σ v)) s := by
      refine HasDerivAt.fun_sum fun v _ => ?_
      by_cases hv : v = i
      · subst hv
        have hfn : (fun t => hz (Function.update x v t) v * isingSpin (σ v)) =
            fun t => (h v * g t) * isingSpin (σ v) := funext fun t => by simp [hz]
        rw [hfn]; simp only [↓reduceIte]
        exact (hg.const_mul (h v)).mul_const (isingSpin (σ v))
      · have hfn : (fun t => hz (Function.update x i t) v * isingSpin (σ v)) =
            fun _ => (h v * g (x v)) * isingSpin (σ v) :=
          funext fun t => by simp [hz, Function.update_of_ne hv]
        rw [hfn]; simp only [hv, ↓reduceIte, zero_mul]
        exact hasDerivAt_const s _
    convert h1.add h2 using 1
    dsimp only [Dσ]
    rw [Finset.sum_eq_single i (fun v _ hvi => by simp [hvi]) (fun hi => (hi (Finset.mem_univ i)).elim)]
    simp only [↓reduceIte, mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun _ _ => by ring
    · ring
  have hZ_d : HasDerivAt (fun t => isingZ E (Jz (Function.update x i t)) (hz (Function.update x i t)))
      (∑ σ : V → Bool, isingWeight E (Jz x') (hz x') σ * Dσ σ) s := by
    change HasDerivAt (fun t => ∑ σ : V → Bool,
        Real.exp (isingEnergy E (Jz (Function.update x i t)) (hz (Function.update x i t)) σ))
      (∑ σ : V → Bool, Real.exp (isingEnergy E (Jz x') (hz x') σ) * Dσ σ) s
    exact HasDerivAt.fun_sum fun σ _ => (hE_d σ).exp
  refine (hZ_d.log (isingZ_pos E (Jz x') (hz x')).ne').congr_deriv ?_
  unfold isingExpect
  have hZ_ne : isingZ E (Jz x') (hz x') ≠ 0 := (isingZ_pos E (Jz x') (hz x')).ne'
  change (∑ σ : V → Bool, isingWeight E (Jz x') (hz x') σ * Dσ σ) / isingZ E (Jz x') (hz x') =
    g' s * ((∑ e ∈ E, K e * incEdgeFactor g i x' e *
        ((∑ σ : V → Bool, isingWeight E (Jz x') (hz x') σ * edgeSpin σ e) / isingZ E (Jz x') (hz x'))) +
      h i * ((∑ σ : V → Bool, isingWeight E (Jz x') (hz x') σ * isingSpin (σ i)) / isingZ E (Jz x') (hz x')))
  simp_rw [← mul_div_assoc, ← Finset.sum_div, ← add_div, ← mul_div_assoc]
  congr 1
  dsimp only [Dσ]
  simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm (s := Finset.univ) (t := E)]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun σ _ => by ring
  · exact Finset.sum_congr rfl fun σ _ => by ring

/-- Coordinate derivative of `log (planarZ E (K_e g(x_u) g(x_w)) (h_v g(x_v)) 0)`. -/
theorem hasDerivAt_log_planarZ_factor {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (K : Sym2 V → ℝ) (h : V → ℝ)
    (g g' : ℝ → ℝ) (hg_all : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' s) s)
    (hg_cont : ContinuousOn g (Set.Ioo (0 : ℝ) 1))
    (hg'_cont : ContinuousOn g' (Set.Ioo (0 : ℝ) 1))
    (i : V) (x : V → ℝ) (_hx : x ∈ OpenCube V) (s : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    let x' := Function.update x i s
    let Jz : (V → ℝ) → Sym2 V → ℝ := fun z e => K e * edgeValProd (fun v => g (z v)) e
    let hz : (V → ℝ) → V → ℝ := fun z v => h v * g (z v)
    HasDerivAt (fun t => Real.log (planarZ E (Jz (Function.update x i t)) (hz (Function.update x i t)) 0))
      (g' s * ((∑ e ∈ E, K e * incEdgeFactor g i x' e *
          planarExpect E (Jz x') (hz x') 0 (fun θ => edgeCos θ e)) +
        h i * planarExpect E (Jz x') (hz x') 0 (fun θ => Real.cos (θ i)))) s := by
  intro x' Jz hz
  let a := s / 2
  let b := (s + 1) / 2
  have ha0 : 0 < a := by dsimp [a]; linarith [hs.1]
  have has : a < s := by dsimp [a]; linarith [hs.1]
  have hsb : s < b := by dsimp [b]; linarith [hs.2]
  have hb1 : b < 1 := by dsimp [b]; linarith [hs.2]
  have hIcc_sub : Set.Icc a b ⊆ Set.Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨lt_of_lt_of_le ha0 ht.1, lt_of_le_of_lt ht.2 hb1⟩
  obtain ⟨Mg0, hMg0⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg_cont.mono hIcc_sub)
  obtain ⟨Mg1, hMg1⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg'_cont.mono hIcc_sub)
  have : Nonempty V := ⟨i⟩
  let M0 : ℝ := max (max Mg0 1) (Finset.univ.sup' Finset.univ_nonempty fun v => |g (x v)|)
  let M1 : ℝ := max Mg1 1
  have hM0_pos : 0 < M0 := lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_left _ _))
  have hM1_pos : 0 < M1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hg_bd : ∀ t ∈ Set.Icc a b, ∀ v : V, |g (Function.update x i t v)| ≤ M0 := by
    intro t ht v
    by_cases hv : v = i
    · subst hv; simp only [Function.update_self]
      have h0 := hMg0 t ht; rw [Real.norm_eq_abs] at h0
      exact h0.trans ((le_max_left _ _).trans (le_max_left _ _))
    · simp only [Function.update_of_ne hv]
      exact (Finset.le_sup' (fun w => |g (x w)|) (Finset.mem_univ v)).trans (le_max_right _ _)
  have hg'_bd : ∀ t ∈ Set.Icc a b, |g' t| ≤ M1 := fun t ht => by
    have h0 := hMg1 t ht; rw [Real.norm_eq_abs] at h0; exact h0.trans (le_max_left _ _)
  let F : ℝ → (V → ℝ) → ℝ := fun t θ =>
    Real.exp (planarEnergy E (Jz (Function.update x i t)) (hz (Function.update x i t)) 0 θ)
  let Dt : ℝ → (V → ℝ) → ℝ := fun t θ =>
    g' t * ((∑ e ∈ E, K e * incEdgeFactor g i (Function.update x i t) e * edgeCos θ e) +
      h i * Real.cos (θ i))
  let F' : ℝ → (V → ℝ) → ℝ := fun t θ => F t θ * Dt t θ
  have hE_cont : ∀ t : ℝ, Continuous (planarEnergy E (Jz (Function.update x i t)) (hz (Function.update x i t)) 0) :=
    fun _ => (continuous_finsetSum E fun e _ => continuous_const.mul
      (Sym2.ind (fun u w => Real.continuous_cos.comp ((continuous_apply u).sub (continuous_apply w))) e)).add
      (continuous_finsetSum Finset.univ fun v _ =>
        continuous_const.mul (Real.continuous_cos.comp ((continuous_apply v).sub continuous_const)))
  have hDt_cont : Continuous (Dt s) :=
    continuous_const.mul ((continuous_finsetSum E fun e _ => continuous_const.mul
      (Sym2.ind (fun u w => Real.continuous_cos.comp ((continuous_apply u).sub (continuous_apply w))) e)).add
      (continuous_const.mul (Real.continuous_cos.comp (continuous_apply i))))
  let B_E : ℝ := (∑ e ∈ E, |K e| * (M0 * M0)) + ∑ v : V, |h v| * M0
  let B_D : ℝ := M1 * ((∑ e ∈ E, |K e| * (2 * M0)) + |h i|)
  have hE_le : ∀ t ∈ Set.Icc a b, ∀ θ : V → ℝ,
      |planarEnergy E (Jz (Function.update x i t)) (hz (Function.update x i t)) 0 θ| ≤ B_E := by
    intro t ht θ; unfold planarEnergy
    refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
      rw [abs_mul, abs_mul]
      have hev : |edgeValProd (fun v => g (Function.update x i t v)) e| ≤ M0 * M0 :=
        Sym2.ind (fun u w => by
          simp only [edgeValProd, Sym2.lift_mk, abs_mul]
          exact mul_le_mul (hg_bd t ht u) (hg_bd t ht w) (abs_nonneg _) hM0_pos.le) e
      have hcos : |edgeCos θ e| ≤ 1 := Sym2.ind (fun _ _ => Real.abs_cos_le_one _) e
      exact le_trans (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hcos)
        (mul_le_mul_of_nonneg_left hev (abs_nonneg _))
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
      rw [abs_mul, abs_mul]
      exact le_trans (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.abs_cos_le_one _))
        (mul_le_mul_of_nonneg_left (hg_bd t ht v) (abs_nonneg _))
  have hDt_le : ∀ t ∈ Set.Icc a b, ∀ θ : V → ℝ, |Dt t θ| ≤ B_D := by
    intro t ht θ; dsimp only [Dt, B_D]; rw [abs_mul]
    refine mul_le_mul (hg'_bd t ht) (le_trans (abs_add_le _ _) (add_le_add ?_ ?_)) (abs_nonneg _) hM1_pos.le
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
      rw [abs_mul, abs_mul]
      have hinc : |incEdgeFactor g i (Function.update x i t) e| ≤ 2 * M0 :=
        Sym2.ind (fun u w => by
          simp only [incEdgeFactor, Sym2.lift_mk]
          have h1 : |if u = i then g (Function.update x i t w) else 0| ≤ M0 := by
            split_ifs <;> [exact hg_bd t ht w; simpa using hM0_pos.le]
          have h2 : |if w = i then g (Function.update x i t u) else 0| ≤ M0 := by
            split_ifs <;> [exact hg_bd t ht u; simpa using hM0_pos.le]
          linarith [abs_add_le (if u = i then g (Function.update x i t w) else 0)
            (if w = i then g (Function.update x i t u) else 0)]) e
      exact le_trans (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          (Sym2.ind (fun _ _ => Real.abs_cos_le_one _) e))
        (mul_le_mul_of_nonneg_left hinc (abs_nonneg _))
    · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hF_int : Integrable (F s) (angleProdMeasure V) :=
    Integrable.of_bound (Real.continuous_exp.comp (hE_cont s)).aestronglyMeasurable (Real.exp B_E)
      (Eventually.of_forall fun θ => by
        dsimp only [F]; rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hE_le s ⟨has.le, hsb.le⟩ θ)))
  have hZ_d : HasDerivAt (fun t => planarZ E (Jz (Function.update x i t)) (hz (Function.update x i t)) 0)
      (∫ θ, F' s θ ∂(angleProdMeasure V)) s := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
      (Icc_mem_nhds has hsb)
      (Eventually.of_forall fun t => (Real.continuous_exp.comp (hE_cont t)).aestronglyMeasurable)
      hF_int ((Real.continuous_exp.comp (hE_cont s)).mul hDt_cont).aestronglyMeasurable
      (Eventually.of_forall fun θ t ht => ?_)
      (integrable_const (Real.exp B_E * B_D))
      (Eventually.of_forall fun θ t ht => ?_)).2
    · dsimp only [F', F]; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans (hE_le t ht θ)))
        (hDt_le t ht θ) (abs_nonneg _) (Real.exp_pos _).le
    · have htIoo := hIcc_sub ht
      have hEd : HasDerivAt (fun u => planarEnergy E (Jz (Function.update x i u)) (hz (Function.update x i u)) 0 θ)
          (Dt t θ) t := by
        unfold planarEnergy
        have h1 : HasDerivAt (fun u => ∑ e ∈ E, Jz (Function.update x i u) e * edgeCos θ e)
            (∑ e ∈ E, (K e * (g' t * incEdgeFactor g i (Function.update x i t) e)) * edgeCos θ e) t :=
          HasDerivAt.fun_sum fun e _ =>
            ((hasDerivAt_edgeValProd_inc g (g' t) i x t (hg_all t htIoo) e).const_mul (K e)).mul_const (edgeCos θ e)
        have h2 : HasDerivAt (fun u => ∑ v : V, hz (Function.update x i u) v * Real.cos (θ v - 0))
            (∑ v : V, (if v = i then h i * g' t else 0) * Real.cos (θ v - 0)) t := by
          refine HasDerivAt.fun_sum fun v _ => ?_
          by_cases hv : v = i
          · subst hv
            have hfn : (fun u => hz (Function.update x v u) v * Real.cos (θ v - 0)) =
                fun u => (h v * g u) * Real.cos (θ v - 0) := funext fun u => by simp [hz]
            rw [hfn]; simp only [↓reduceIte]
            exact ((hg_all t htIoo).const_mul (h v)).mul_const (Real.cos (θ v - 0))
          · have hfn : (fun u => hz (Function.update x i u) v * Real.cos (θ v - 0)) =
                fun _ => (h v * g (x v)) * Real.cos (θ v - 0) :=
              funext fun u => by simp [hz, Function.update_of_ne hv]
            rw [hfn]; simp only [hv, ↓reduceIte, zero_mul]
            exact hasDerivAt_const t _
        convert h1.add h2 using 1
        dsimp only [Dt]
        rw [Finset.sum_eq_single i (fun v _ hvi => by simp [hvi]) (fun hi => (hi (Finset.mem_univ i)).elim)]
        simp only [↓reduceIte, sub_zero, mul_add, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun _ _ => by ring
        · ring
      exact hEd.exp
  refine (hZ_d.log (planarZ_pos_all E (Jz x') (hz x') 0).ne').congr_deriv ?_
  unfold planarExpect
  have hint_e : ∀ e ∈ E, Integrable
      (fun θ => K e * incEdgeFactor g i x' e * (F s θ * edgeCos θ e)) (angleProdMeasure V) := fun e _ =>
    (Integrable.of_bound ((Real.continuous_exp.comp (hE_cont s)).mul
      (show Continuous (fun θ : V → ℝ => edgeCos θ e) from
        Sym2.ind (fun u w => Real.continuous_cos.comp ((continuous_apply u).sub (continuous_apply w))) e)).aestronglyMeasurable
      (Real.exp B_E) (Eventually.of_forall fun θ => by
        change ‖F s θ * edgeCos θ e‖ ≤ Real.exp B_E
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact le_trans (mul_le_of_le_one_right (Real.exp_pos _).le
            (Sym2.ind (fun _ _ => Real.abs_cos_le_one _) e))
          (Real.exp_le_exp.mpr ((le_abs_self _).trans (hE_le s ⟨has.le, hsb.le⟩ θ))))).const_mul _
  have hint_i : Integrable (fun θ => h i * (F s θ * Real.cos (θ i))) (angleProdMeasure V) :=
    (Integrable.of_bound ((Real.continuous_exp.comp (hE_cont s)).mul
      (Real.continuous_cos.comp (continuous_apply i))).aestronglyMeasurable
      (Real.exp B_E) (Eventually.of_forall fun θ => by
        change ‖F s θ * Real.cos (θ i)‖ ≤ Real.exp B_E
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact le_trans (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _))
          (Real.exp_le_exp.mpr ((le_abs_self _).trans (hE_le s ⟨has.le, hsb.le⟩ θ))))).const_mul _
  have hF'_eq : F' s = fun θ => g' s *
      ((∑ e ∈ E, K e * incEdgeFactor g i x' e * (F s θ * edgeCos θ e)) +
        h i * (F s θ * Real.cos (θ i))) := by
    funext θ; dsimp only [F', Dt, x']
    simp only [mul_add, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => by ring
    · ring
  rw [hF'_eq, integral_const_mul, mul_div_assoc]
  congr 1
  rw [integral_add (integrable_finsetSum _ hint_e) hint_i, add_div, integral_finsetSum _ hint_e]
  congr 1
  · rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [integral_const_mul, mul_div_assoc]
  · rw [integral_const_mul, mul_div_assoc]

/-- `isingZ E (K_e x_u x_w) (h_v x_v)` is log-supermodular on `OpenCube V` for `K ≥ 0, h ≥ 0`. -/
theorem isLogSupermodOnCube_isingZ_id {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (K : Sym2 V → ℝ) (h : V → ℝ)
    (hK : ∀ e ∈ E, 0 ≤ K e) (hh : ∀ v : V, 0 ≤ h v) :
    IsLogSupermodOnCube
      (fun x : V → ℝ => isingZ E (fun e => K e * edgeValProd x e) (fun v => h v * x v)) := by
  let Jz : (V → ℝ) → Sym2 V → ℝ := fun z e => K e * edgeValProd z e
  let hz : (V → ℝ) → V → ℝ := fun z v => h v * z v
  let d : V → (V → ℝ) → ℝ := fun i z =>
    (1 : ℝ) * ((∑ e ∈ E, K e * incEdgeFactor id i z e *
        isingExpect E (Jz z) (hz z) (fun σ => edgeSpin σ e)) +
      h i * isingExpect E (Jz z) (hz z) (fun σ => isingSpin (σ i)))
  refine isLogSupermodOnCube_of_logDeriv_mono _ d
    (fun x _ => isingZ_pos E (Jz x) (hz x))
    (fun i x _ s _ => hasDerivAt_log_isingZ_factor E K h id (fun _ => 1) i x s (hasDerivAt_id s))
    (fun i {x y} hx hy hxy _ => ?_)
  dsimp only [d]; rw [one_mul, one_mul]
  have hJx : ∀ e ∈ E, 0 ≤ Jz x e := fun e he =>
    mul_nonneg (hK e he) (Sym2.ind (fun u w => mul_nonneg (hx u).1.le (hx w).1.le) e)
  have hJxy : ∀ e ∈ E, Jz x e ≤ Jz y e := fun e he =>
    mul_le_mul_of_nonneg_left
      (Sym2.ind (fun u w => mul_le_mul (hxy u) (hxy w) (hx w).1.le (hy u).1.le) e) (hK e he)
  have hhx : ∀ v, 0 ≤ hz x v := fun v => mul_nonneg (hh v) (hx v).1.le
  have hhxy : ∀ v, hz x v ≤ hz y v := fun v => mul_le_mul_of_nonneg_left (hxy v) (hh v)
  refine add_le_add (Finset.sum_le_sum fun e he => ?_) ?_
  · have hinc0 : 0 ≤ K e * incEdgeFactor id i x e :=
      mul_nonneg (hK e he) (Sym2.ind (fun u w => add_nonneg
        (by split_ifs <;> [exact (hx w).1.le; exact le_rfl])
        (by split_ifs <;> [exact (hx u).1.le; exact le_rfl])) e)
    have hinc_le : K e * incEdgeFactor id i x e ≤ K e * incEdgeFactor id i y e :=
      mul_le_mul_of_nonneg_left (Sym2.ind (fun u w => add_le_add
        (by split_ifs <;> [exact hxy w; exact le_rfl])
        (by split_ifs <;> [exact hxy u; exact le_rfl])) e) (hK e he)
    obtain ⟨A, hA⟩ : ∃ A : Finset V, (fun σ : V → Bool => edgeSpin σ e) = spinProd A := by
      refine Sym2.ind (fun u w => ?_) e
      by_cases huw : u = w
      · subst huw; refine ⟨∅, funext fun σ => ?_⟩; simp [edgeSpin_mk, isingSpin_mul_self, spinProd]
      · refine ⟨{u, w}, funext fun σ => ?_⟩
        rw [edgeSpin_eq_spinProd, ite_eq_right_iff.mpr (fun h0 => (huw h0).elim)]
    rw [hA]
    exact mul_le_mul hinc_le (ising_mono_coupling_field E (Jz x) (Jz y) (hz x) (hz y) hJx hJxy hhx hhxy A)
      (ising_griffiths_first E (Jz x) (hz x) hJx hhx A)
      (hinc0.trans hinc_le)
  · have hsp : (fun σ : V → Bool => isingSpin (σ i)) = spinProd {i} := by ext σ; simp [spinProd]
    rw [hsp]
    exact mul_le_mul_of_nonneg_left
      (ising_mono_coupling_field E (Jz x) (Jz y) (hz x) (hz y) hJx hJxy hhx hhxy {i}) (hh i)

/-- `isingZ E (K_e q_u q_w) (h_v q_v)` (`q_v = √(1 - x_v^2)`) is log-supermodular on `OpenCube V`. -/
theorem isLogSupermodOnCube_isingZ_sqrt {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (K : Sym2 V → ℝ) (h : V → ℝ)
    (hK : ∀ e ∈ E, 0 ≤ K e) (hh : ∀ v : V, 0 ≤ h v) :
    IsLogSupermodOnCube
      (fun x : V → ℝ => isingZ E (fun e => K e * edgeValProd (fun v => sqrtComp (x v)) e)
        (fun v => h v * sqrtComp (x v))) := by
  let Jz : (V → ℝ) → Sym2 V → ℝ := fun z e => K e * edgeValProd (fun v => sqrtComp (z v)) e
  let hz : (V → ℝ) → V → ℝ := fun z v => h v * sqrtComp (z v)
  let d : V → (V → ℝ) → ℝ := fun i z =>
    sqrtCompDeriv (z i) * ((∑ e ∈ E, K e * incEdgeFactor sqrtComp i z e *
        isingExpect E (Jz z) (hz z) (fun σ => edgeSpin σ e)) +
      h i * isingExpect E (Jz z) (hz z) (fun σ => isingSpin (σ i)))
  refine isLogSupermodOnCube_of_logDeriv_mono _ d
    (fun x _ => isingZ_pos E (Jz x) (hz x))
    (fun i x _ s hs => by
      simpa only [d, Function.update_self] using
        hasDerivAt_log_isingZ_factor E K h sqrtComp sqrtCompDeriv i x s (hasDerivAt_sqrtComp hs))
    (fun i {x y} hx hy hxy hxi => ?_)
  dsimp only [d]; rw [← hxi]
  have hderiv_np : sqrtCompDeriv (x i) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith [(hx i).1]) (Real.sqrt_nonneg _)
  have hq_nn : ∀ (z : V → ℝ) (v : V), 0 ≤ sqrtComp (z v) := fun _ _ => Real.sqrt_nonneg _
  have hq_anti : ∀ v : V, sqrtComp (y v) ≤ sqrtComp (x v) := fun v =>
    Real.sqrt_le_sqrt (by nlinarith [(hx v).1, hxy v])
  have hJy : ∀ e ∈ E, 0 ≤ Jz y e := fun e he =>
    mul_nonneg (hK e he) (Sym2.ind (fun u w => mul_nonneg (hq_nn y u) (hq_nn y w)) e)
  have hJyx : ∀ e ∈ E, Jz y e ≤ Jz x e := fun e he =>
    mul_le_mul_of_nonneg_left
      (Sym2.ind (fun u w => mul_le_mul (hq_anti u) (hq_anti w) (hq_nn y w) (hq_nn x u)) e) (hK e he)
  have hhy : ∀ v, 0 ≤ hz y v := fun v => mul_nonneg (hh v) (hq_nn y v)
  have hhyx : ∀ v, hz y v ≤ hz x v := fun v => mul_le_mul_of_nonneg_left (hq_anti v) (hh v)
  refine mul_le_mul_of_nonpos_left (add_le_add (Finset.sum_le_sum fun e he => ?_) ?_) hderiv_np
  · have hinc0 : 0 ≤ K e * incEdgeFactor sqrtComp i y e :=
      mul_nonneg (hK e he) (Sym2.ind (fun u w => add_nonneg
        (by split_ifs <;> [exact hq_nn y w; exact le_rfl])
        (by split_ifs <;> [exact hq_nn y u; exact le_rfl])) e)
    have hinc_le : K e * incEdgeFactor sqrtComp i y e ≤ K e * incEdgeFactor sqrtComp i x e :=
      mul_le_mul_of_nonneg_left (Sym2.ind (fun u w => add_le_add
        (by split_ifs <;> [exact hq_anti w; exact le_rfl])
        (by split_ifs <;> [exact hq_anti u; exact le_rfl])) e) (hK e he)
    obtain ⟨A, hA⟩ : ∃ A : Finset V, (fun σ : V → Bool => edgeSpin σ e) = spinProd A := by
      refine Sym2.ind (fun u w => ?_) e
      by_cases huw : u = w
      · subst huw; refine ⟨∅, funext fun σ => ?_⟩; simp [edgeSpin_mk, isingSpin_mul_self, spinProd]
      · refine ⟨{u, w}, funext fun σ => ?_⟩
        rw [edgeSpin_eq_spinProd, ite_eq_right_iff.mpr (fun h0 => (huw h0).elim)]
    rw [hA]
    exact mul_le_mul hinc_le (ising_mono_coupling_field E (Jz y) (Jz x) (hz y) (hz x) hJy hJyx hhy hhyx A)
      (ising_griffiths_first E (Jz y) (hz y) hJy hhy A) (hinc0.trans hinc_le)
  · have hsp : (fun σ : V → Bool => isingSpin (σ i)) = spinProd {i} := by ext σ; simp [spinProd]
    rw [hsp]
    exact mul_le_mul_of_nonneg_left
      (ising_mono_coupling_field E (Jz y) (Jz x) (hz y) (hz x) hJy hJyx hhy hhyx {i}) (hh i)

/-- `planarZ E (K_e x_u x_w) (h_v x_v) 0` is log-supermodular on `OpenCube V` for `K ≥ 0, h ≥ 0`. -/
theorem isLogSupermodOnCube_planarZ_id {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (K : Sym2 V → ℝ) (h : V → ℝ)
    (hK : ∀ e ∈ E, 0 ≤ K e) (hh : ∀ v : V, 0 ≤ h v) :
    IsLogSupermodOnCube
      (fun x : V → ℝ => planarZ E (fun e => K e * edgeValProd x e) (fun v => h v * x v) 0) := by
  let Jz : (V → ℝ) → Sym2 V → ℝ := fun z e => K e * edgeValProd z e
  let hz : (V → ℝ) → V → ℝ := fun z v => h v * z v
  let d : V → (V → ℝ) → ℝ := fun i z =>
    (1 : ℝ) * ((∑ e ∈ E, K e * incEdgeFactor id i z e *
        planarExpect E (Jz z) (hz z) 0 (fun θ => edgeCos θ e)) +
      h i * planarExpect E (Jz z) (hz z) 0 (fun θ => Real.cos (θ i)))
  refine isLogSupermodOnCube_of_logDeriv_mono _ d
    (fun x _ => planarZ_pos_all E (Jz x) (hz x) 0)
    (fun i x hx s hs => hasDerivAt_log_planarZ_factor E K h id (fun _ => 1)
      (fun t _ => hasDerivAt_id t) continuousOn_id continuousOn_const i x hx s hs)
    (fun i {x y} hx hy hxy _ => ?_)
  dsimp only [d]; rw [one_mul, one_mul]
  have hJx : ∀ e ∈ E, 0 ≤ Jz x e := fun e he =>
    mul_nonneg (hK e he) (Sym2.ind (fun u w => mul_nonneg (hx u).1.le (hx w).1.le) e)
  have hJxy : ∀ e ∈ E, Jz x e ≤ Jz y e := fun e he =>
    mul_le_mul_of_nonneg_left
      (Sym2.ind (fun u w => mul_le_mul (hxy u) (hxy w) (hx w).1.le (hy u).1.le) e) (hK e he)
  have hhx : ∀ v, 0 ≤ hz x v := fun v => mul_nonneg (hh v) (hx v).1.le
  have hhxy : ∀ v, hz x v ≤ hz y v := fun v => mul_le_mul_of_nonneg_left (hxy v) (hh v)
  refine add_le_add (Finset.sum_le_sum fun e he => ?_) ?_
  · have hinc0 : 0 ≤ K e * incEdgeFactor id i x e :=
      mul_nonneg (hK e he) (Sym2.ind (fun u w => add_nonneg
        (by split_ifs <;> [exact (hx w).1.le; exact le_rfl])
        (by split_ifs <;> [exact (hx u).1.le; exact le_rfl])) e)
    have hinc_le : K e * incEdgeFactor id i x e ≤ K e * incEdgeFactor id i y e :=
      mul_le_mul_of_nonneg_left (Sym2.ind (fun u w => add_le_add
        (by split_ifs <;> [exact hxy w; exact le_rfl])
        (by split_ifs <;> [exact hxy u; exact le_rfl])) e) (hK e he)
    obtain ⟨ke, hke⟩ : ∃ ke : V → ℤ,
        (fun θ : V → ℝ => edgeCos θ e) = fun θ => Real.cos (∑ v : V, (ke v : ℝ) * θ v) := by
      refine Sym2.ind (fun u w => ⟨fun v => (if v = u then 1 else 0) - (if v = w then 1 else 0), ?_⟩) e
      funext θ; simp only [edgeCos, Sym2.lift_mk]; congr 1
      calc θ u - θ w
          = (∑ v : V, if v = u then θ v else 0) - (∑ v : V, if v = w then θ v else 0) := by simp
        _ = ∑ v : V, _ := by rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> push_cast <;> ring
    rw [hke]
    exact mul_le_mul hinc_le (planar_cos_mono_coupling_field E (Jz x) (Jz y) (hz x) (hz y) hJx hJxy hhx hhxy ke)
      (planar_cos_mean_nonneg E (Jz x) (hz x) hJx hhx ke) (hinc0.trans hinc_le)
  · have hki : (fun θ : V → ℝ => Real.cos (θ i)) =
        fun θ => Real.cos (∑ v : V, ((if v = i then (1 : ℤ) else 0 : ℤ) : ℝ) * θ v) := by
      funext θ; congr 1; rw [Finset.sum_eq_single i]
      · simp
      · intro v _ hvi; simp [hvi]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    rw [hki]
    exact mul_le_mul_of_nonneg_left
      (planar_cos_mono_coupling_field E (Jz x) (Jz y) (hz x) (hz y) hJx hJxy hhx hhxy
        (fun v => if v = i then 1 else 0)) (hh i)

/-- `planarZ E (K_e q_u q_w) (h_v q_v) 0` (`q_v = √(1 - x_v^2)`) is log-supermodular on `OpenCube V`. -/
theorem isLogSupermodOnCube_planarZ_sqrt {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (K : Sym2 V → ℝ) (h : V → ℝ)
    (hK : ∀ e ∈ E, 0 ≤ K e) (hh : ∀ v : V, 0 ≤ h v) :
    IsLogSupermodOnCube
      (fun x : V → ℝ => planarZ E (fun e => K e * edgeValProd (fun v => sqrtComp (x v)) e)
        (fun v => h v * sqrtComp (x v)) 0) := by
  let Jz : (V → ℝ) → Sym2 V → ℝ := fun z e => K e * edgeValProd (fun v => sqrtComp (z v)) e
  let hz : (V → ℝ) → V → ℝ := fun z v => h v * sqrtComp (z v)
  let d : V → (V → ℝ) → ℝ := fun i z =>
    sqrtCompDeriv (z i) * ((∑ e ∈ E, K e * incEdgeFactor sqrtComp i z e *
        planarExpect E (Jz z) (hz z) 0 (fun θ => edgeCos θ e)) +
      h i * planarExpect E (Jz z) (hz z) 0 (fun θ => Real.cos (θ i)))
  have hcont_g : ContinuousOn sqrtComp (Set.Ioo (0 : ℝ) 1) :=
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).continuousOn
  have hcont_g' : ContinuousOn sqrtCompDeriv (Set.Ioo (0 : ℝ) 1) :=
    continuous_neg.continuousOn.div
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).continuousOn
      (fun s hs => (Real.sqrt_pos.mpr (by nlinarith [hs.1, hs.2])).ne')
  refine isLogSupermodOnCube_of_logDeriv_mono _ d
    (fun x _ => planarZ_pos_all E (Jz x) (hz x) 0)
    (fun i x hx s hs => by
      simpa only [d, Function.update_self] using
        hasDerivAt_log_planarZ_factor E K h sqrtComp sqrtCompDeriv
          (fun _ ht => hasDerivAt_sqrtComp ht) hcont_g hcont_g' i x hx s hs)
    (fun i {x y} hx hy hxy hxi => ?_)
  dsimp only [d]; rw [← hxi]
  have hderiv_np : sqrtCompDeriv (x i) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith [(hx i).1]) (Real.sqrt_nonneg _)
  have hq_nn : ∀ (z : V → ℝ) (v : V), 0 ≤ sqrtComp (z v) := fun _ _ => Real.sqrt_nonneg _
  have hq_anti : ∀ v : V, sqrtComp (y v) ≤ sqrtComp (x v) := fun v =>
    Real.sqrt_le_sqrt (by nlinarith [(hx v).1, hxy v])
  have hJy : ∀ e ∈ E, 0 ≤ Jz y e := fun e he =>
    mul_nonneg (hK e he) (Sym2.ind (fun u w => mul_nonneg (hq_nn y u) (hq_nn y w)) e)
  have hJyx : ∀ e ∈ E, Jz y e ≤ Jz x e := fun e he =>
    mul_le_mul_of_nonneg_left
      (Sym2.ind (fun u w => mul_le_mul (hq_anti u) (hq_anti w) (hq_nn y w) (hq_nn x u)) e) (hK e he)
  have hhy : ∀ v, 0 ≤ hz y v := fun v => mul_nonneg (hh v) (hq_nn y v)
  have hhyx : ∀ v, hz y v ≤ hz x v := fun v => mul_le_mul_of_nonneg_left (hq_anti v) (hh v)
  refine mul_le_mul_of_nonpos_left (add_le_add (Finset.sum_le_sum fun e he => ?_) ?_) hderiv_np
  · have hinc0 : 0 ≤ K e * incEdgeFactor sqrtComp i y e :=
      mul_nonneg (hK e he) (Sym2.ind (fun u w => add_nonneg
        (by split_ifs <;> [exact hq_nn y w; exact le_rfl])
        (by split_ifs <;> [exact hq_nn y u; exact le_rfl])) e)
    have hinc_le : K e * incEdgeFactor sqrtComp i y e ≤ K e * incEdgeFactor sqrtComp i x e :=
      mul_le_mul_of_nonneg_left (Sym2.ind (fun u w => add_le_add
        (by split_ifs <;> [exact hq_anti w; exact le_rfl])
        (by split_ifs <;> [exact hq_anti u; exact le_rfl])) e) (hK e he)
    obtain ⟨ke, hke⟩ : ∃ ke : V → ℤ,
        (fun θ : V → ℝ => edgeCos θ e) = fun θ => Real.cos (∑ v : V, (ke v : ℝ) * θ v) := by
      refine Sym2.ind (fun u w => ⟨fun v => (if v = u then 1 else 0) - (if v = w then 1 else 0), ?_⟩) e
      funext θ; simp only [edgeCos, Sym2.lift_mk]; congr 1
      calc θ u - θ w
          = (∑ v : V, if v = u then θ v else 0) - (∑ v : V, if v = w then θ v else 0) := by simp
        _ = ∑ v : V, _ := by rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> push_cast <;> ring
    rw [hke]
    exact mul_le_mul hinc_le (planar_cos_mono_coupling_field E (Jz y) (Jz x) (hz y) (hz x) hJy hJyx hhy hhyx ke)
      (planar_cos_mean_nonneg E (Jz y) (hz y) hJy hhy ke) (hinc0.trans hinc_le)
  · have hki : (fun θ : V → ℝ => Real.cos (θ i)) =
        fun θ => Real.cos (∑ v : V, ((if v = i then (1 : ℤ) else 0 : ℤ) : ℝ) * θ v) := by
      funext θ; congr 1; rw [Finset.sum_eq_single i]
      · simp
      · intro v _ hvi; simp [hvi]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    rw [hki]
    exact mul_le_mul_of_nonneg_left
      (planar_cos_mono_coupling_field E (Jz y) (Jz x) (hz y) (hz x) hJy hJyx hhy hhyx
        (fun v => if v = i then 1 else 0)) (hh i)

end XYHeisenberg
