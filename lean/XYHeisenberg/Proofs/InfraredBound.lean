-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Defs.Model
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Tactic

@[expose] public section

/-!
# Infrared Bound on Even Finite Tori (Section 2, Equation (2.1))

Direct self-contained proof of the Fröhlich–Simon–Spencer Gaussian domination / infrared bound
on an even discrete torus `T = (ℤ/Lℤ)^d` (`L ≥ 4`, `Even L`, `β > 0`, `n ≥ 1`):

1. **Gaussian domination (`torus_gaussian_domination`)**: for any scalar test function
   `f : TorusSite d L → ℝ` and unit vector `u : Spin n`,
   `β * ⟨(∑_x (u · S_x) * (-Δ_T f)_x)^2⟩_T ≤ ∑_x f_x * (-Δ_T f)_x`.
2. **Fourier infrared bound (`torus_infrared_bound`, Eq. (2.1))**: for every nonzero reciprocal
   momentum `k : Fin d → ZMod L` (`k ≠ 0`),
   `0 ≤ |T|⁻¹ * ⟨|Ŝ(k)|^2⟩_T ≤ n / (β * λ(k))`,
   where `λ(k) = 2 ∑_{j=1}^d (1 - cos(2π k_j / L))`.
-/

noncomputable section

open MeasureTheory Filter Topology Classical Finset BigOperators
open scoped Real

namespace XYHeisenberg

section InfraredDefs

/-- Graph Laplacian `(-Δ_T f)(x) = ∑_{j=1}^d (2 f(x) - f(x + e_j) - f(x - e_j))` on `(ℤ/Lℤ)^d`. -/
def torusNegLaplacian {d L : ℕ} (f : TorusSite d L → ℝ) (x : TorusSite d L) : ℝ :=
  ∑ j : Fin d, (2 * f x - f (x + torusUnitStep j) - f (x - torusUnitStep j))

/-- Reciprocal angle `2π * (k j).val / L` for momentum `k : Fin d → ZMod L`. -/
def torusMomentumAngle {d L : ℕ} (k : TorusSite d L) (j : Fin d) : ℝ :=
  2 * Real.pi * ((k j).val : ℝ) / (L : ℝ)

/-- Discrete Laplacian eigenvalue `λ(k) = 2 ∑_{j=1}^d (1 - cos(2π k_j / L))`. -/
def torusLaplacianEig {d L : ℕ} (k : TorusSite d L) : ℝ :=
  2 * ∑ j : Fin d, (1 - Real.cos (torusMomentumAngle k j))

/-- Unnormalized Fourier mode squared `|Ŝ(k)|^2` summed over the `n` spin coordinates:
`∑_{a : Fin n} ((∑_x cos(k·x) S_x^a)^2 + (∑_x sin(k·x) S_x^a)^2)`. -/
def torusFourierSq {d n L : ℕ} [NeZero L] (k : TorusSite d L) (σ : TorusSite d L → Spin n) : ℝ :=
  ∑ a : Fin n,
    ((∑ x : TorusSite d L,
        Real.cos (∑ j : Fin d, torusMomentumAngle k j * ((x j).val : ℝ)) * (σ x).1 a) ^ 2 +
     (∑ x : TorusSite d L,
        Real.sin (∑ j : Fin d, torusMomentumAngle k j * ((x j).val : ℝ)) * (σ x).1 a) ^ 2)

/-! ### Private Helpers: Spins, Continuity, and Probability Measures -/

@[simp]
private lemma spin_coe_norm {n : ℕ} (s : Spin n) : ‖(s : Vec n)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp s.2

@[fun_prop]
private lemma continuous_spinDot_comp {α : Type*} [TopologicalSpace α] {n : ℕ}
    {f g : α → Spin n} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => spinDot (f x) (g x)) := by
  unfold spinDot
  exact continuous_inner.comp (hf.subtype_val.prodMk hg.subtype_val)

private instance isProbabilityMeasure_uniformSpin (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (uniformSpin n) := by
  have : Nontrivial (Vec n) :=
    Module.nontrivial_of_finrank_pos (R := ℝ)
      (by simp [Vec, Nat.pos_of_ne_zero (NeZero.ne n)])
  constructor
  rw [uniformSpin, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel]
  · exact Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero (volume : Measure (Vec n)))
  · exact measure_ne_top _ _

private lemma integrable_of_continuous_spinPi {ι : Type*} [Fintype ι] {n : ℕ}
    {μ : Measure (ι → Spin n)} [IsFiniteMeasure μ]
    {g : (ι → Spin n) → ℝ} (hg : Continuous g) :
    Integrable g μ :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

@[fun_prop]
private lemma continuous_torusEnergy {d n L : ℕ} [NeZero L] (β : ℝ) :
    Continuous (torusEnergy (d := d) (n := n) (L := L) β) := by
  unfold torusEnergy
  refine continuous_const.mul (continuous_finsetSum _ fun e _ => ?_)
  refine Sym2.ind (fun x y => ?_) e
  simp only [Sym2.lift_mk]
  fun_prop

private instance isProbabilityMeasure_torusSpinLaw (d n L : ℕ) [NeZero L] [NeZero n] (β : ℝ) :
    IsProbabilityMeasure (torusSpinLaw d n L β) := by
  unfold torusSpinLaw
  exact isProbabilityMeasure_tilted (integrable_of_continuous_spinPi (by fun_prop))

private lemma vec_inner_eq_sum {n : ℕ} (v w : Vec n) :
    inner ℝ v w = ∑ i : Fin n, v i * w i := by
  simp [PiLp.inner_apply, mul_comm]

/-! ### Private Helpers: Positive-Definite Exponential Inner-Product Kernel -/

private def expInnerKernel {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (ν : Measure Ω) (β : ℝ) (F₁ : Ω → ℝ) (V₁ : Ω → ι → ℝ) (F₂ : Ω → ℝ) (V₂ : Ω → ι → ℝ) : ℝ :=
  ∫ p : Ω × Ω, F₁ p.1 * F₂ p.2 * Real.exp (β * ∑ i : ι, V₁ p.1 i * V₂ p.2 i) ∂(ν.prod ν)

private def expInnerKernelTrunc {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (ν : Measure Ω) (β : ℝ) (K : ℕ)
    (F₁ : Ω → ℝ) (V₁ : Ω → ι → ℝ) (F₂ : Ω → ℝ) (V₂ : Ω → ι → ℝ) : ℝ :=
  ∫ p : Ω × Ω, F₁ p.1 * F₂ p.2 *
    (∑ k ∈ Finset.range K, (β * ∑ i : ι, V₁ p.1 i * V₂ p.2 i) ^ k / (Nat.factorial k : ℝ))
    ∂(ν.prod ν)

private lemma expInnerKernelTrunc_eq_and_integrable
    {Ω ι : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [Fintype ι] (ν : Measure Ω) [IsProbabilityMeasure ν] (β : ℝ) (K : ℕ)
    (F₁ : Ω → ℝ) (V₁ : Ω → ι → ℝ) (F₂ : Ω → ℝ) (V₂ : Ω → ι → ℝ)
    (hF₁ : Continuous F₁) (hF₂ : Continuous F₂)
    (hV₁ : ∀ i, Continuous (fun ω => V₁ ω i)) (hV₂ : ∀ i, Continuous (fun ω => V₂ ω i)) :
    Integrable
      (fun p : Ω × Ω => F₁ p.1 * F₂ p.2 *
        (∑ k ∈ Finset.range K, (β * ∑ i : ι, V₁ p.1 i * V₂ p.2 i) ^ k / (Nat.factorial k : ℝ)))
      (ν.prod ν) ∧
    expInnerKernelTrunc ν β K F₁ V₁ F₂ V₂ =
      ∑ k ∈ Finset.range K, (β ^ k / (Nat.factorial k : ℝ)) *
        ∑ α ∈ Fintype.piFinset (fun _ : Fin k => (Finset.univ : Finset ι)),
          (∫ ω : Ω, F₁ ω * (∏ r : Fin k, V₁ ω (α r)) ∂ν) *
          (∫ ω : Ω, F₂ ω * (∏ r : Fin k, V₂ ω (α r)) ∂ν) := by
  let s (k : ℕ) : Finset (Fin k → ι) := Fintype.piFinset (fun _ : Fin k => (Finset.univ : Finset ι))
  let g₁ (k : ℕ) (α : Fin k → ι) (ω : Ω) : ℝ := F₁ ω * ∏ r : Fin k, V₁ ω (α r)
  let g₂ (k : ℕ) (α : Fin k → ι) (ω : Ω) : ℝ := F₂ ω * ∏ r : Fin k, V₂ ω (α r)
  have hg₁_int : ∀ k α, Integrable (g₁ k α) ν := fun k α =>
    (hF₁.mul (continuous_finsetProd _ fun r _ => hV₁ (α r))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hg₂_int : ∀ k α, Integrable (g₂ k α) ν := fun k α =>
    (hF₂.mul (continuous_finsetProd _ fun r _ => hV₂ (α r))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hprod_int : ∀ k α, Integrable (fun p : Ω × Ω => g₁ k α p.1 * g₂ k α p.2) (ν.prod ν) :=
    fun k α => (hg₁_int k α).mul_prod (hg₂_int k α)
  have hpoint : ∀ p : Ω × Ω,
      F₁ p.1 * F₂ p.2 *
        (∑ k ∈ Finset.range K, (β * ∑ i : ι, V₁ p.1 i * V₂ p.2 i) ^ k / (Nat.factorial k : ℝ)) =
      ∑ k ∈ Finset.range K, (β ^ k / (Nat.factorial k : ℝ)) *
        ∑ α ∈ s k, g₁ k α p.1 * g₂ k α p.2 := by
    intro p
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, Finset.sum_pow' (Finset.univ : Finset ι) (fun i => V₁ p.1 i * V₂ p.2 i) k]
    have hinner :
        ∑ α ∈ s k, ∏ r : Fin k, (V₁ p.1 (α r) * V₂ p.2 (α r)) =
          ∑ α ∈ s k, (∏ r : Fin k, V₁ p.1 (α r)) * (∏ r : Fin k, V₂ p.2 (α r)) :=
      Finset.sum_congr rfl fun α _ => Finset.prod_mul_distrib
    rw [hinner]
    dsimp only [g₁, g₂]
    have hfactor :
        F₁ p.1 * F₂ p.2 *
            ((β ^ k * ∑ α ∈ s k, (∏ r : Fin k, V₁ p.1 (α r)) * (∏ r : Fin k, V₂ p.2 (α r))) /
              (Nat.factorial k : ℝ)) =
          (β ^ k / (Nat.factorial k : ℝ)) *
            ((F₁ p.1 * F₂ p.2) *
              ∑ α ∈ s k, (∏ r : Fin k, V₁ p.1 (α r)) * (∏ r : Fin k, V₂ p.2 (α r))) := by ring
    rw [hfactor, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun α _ => by ring
  have hint :
      Integrable
        (fun p : Ω × Ω =>
          ∑ k ∈ Finset.range K, (β ^ k / (Nat.factorial k : ℝ)) *
            ∑ α ∈ s k, g₁ k α p.1 * g₂ k α p.2)
        (ν.prod ν) :=
    integrable_finsetSum _ fun k _ =>
      (integrable_finsetSum _ fun α _ => hprod_int k α).const_mul _
  constructor
  · simpa only [hpoint] using hint
  · unfold expInnerKernelTrunc
    simp_rw [hpoint]
    rw [integral_finsetSum _ fun k _ =>
      (integrable_finsetSum _ fun α _ => hprod_int k α).const_mul _]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, integral_finsetSum _ fun α _ => hprod_int k α]
    congr 1
    refine Finset.sum_congr rfl fun α _ => ?_
    exact integral_prod_mul (g₁ k α) (g₂ k α)

private lemma expInnerKernelTrunc_sq_le
    {Ω ι : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [Fintype ι] (ν : Measure Ω) [IsProbabilityMeasure ν] {β : ℝ} (hβ : 0 ≤ β) (K : ℕ)
    (F₁ : Ω → ℝ) (V₁ : Ω → ι → ℝ) (F₂ : Ω → ℝ) (V₂ : Ω → ι → ℝ)
    (hF₁ : Continuous F₁) (hF₂ : Continuous F₂)
    (hV₁ : ∀ i, Continuous (fun ω => V₁ ω i)) (hV₂ : ∀ i, Continuous (fun ω => V₂ ω i)) :
    (expInnerKernelTrunc ν β K F₁ V₁ F₂ V₂) ^ 2 ≤
      expInnerKernelTrunc ν β K F₁ V₁ F₁ V₁ * expInnerKernelTrunc ν β K F₂ V₂ F₂ V₂ := by
  rw [(expInnerKernelTrunc_eq_and_integrable ν β K F₁ V₁ F₂ V₂ hF₁ hF₂ hV₁ hV₂).2,
      (expInnerKernelTrunc_eq_and_integrable ν β K F₁ V₁ F₁ V₁ hF₁ hF₁ hV₁ hV₁).2,
      (expInnerKernelTrunc_eq_and_integrable ν β K F₂ V₂ F₂ V₂ hF₂ hF₂ hV₂ hV₂).2]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.range K) ?_ ?_ ?_
  · intro k _
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by nlinarith)
  · intro k _
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by nlinarith)
  · intro k _
    let s := Fintype.piFinset (fun _ : Fin k => (Finset.univ : Finset ι))
    let a₁ (α : Fin k → ι) := ∫ ω : Ω, F₁ ω * (∏ r : Fin k, V₁ ω (α r)) ∂ν
    let a₂ (α : Fin k → ι) := ∫ ω : Ω, F₂ ω * (∏ r : Fin k, V₂ ω (α r)) ∂ν
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s a₁ a₂
    have hmul := mul_le_mul_of_nonneg_left hcs (sq_nonneg (β ^ k / (Nat.factorial k : ℝ)))
    simpa only [s, a₁, a₂, sq, mul_pow, mul_assoc, mul_left_comm, mul_comm] using hmul

private lemma tendsto_expInnerKernelTrunc
    {Ω ι : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [Fintype ι] (ν : Measure Ω) [IsProbabilityMeasure ν] (β : ℝ)
    (F₁ : Ω → ℝ) (V₁ : Ω → ι → ℝ) (F₂ : Ω → ℝ) (V₂ : Ω → ι → ℝ)
    (hF₁ : Continuous F₁) (hF₂ : Continuous F₂)
    (hV₁ : ∀ i, Continuous (fun ω => V₁ ω i)) (hV₂ : ∀ i, Continuous (fun ω => V₂ ω i)) :
    Tendsto (fun K => expInnerKernelTrunc ν β K F₁ V₁ F₂ V₂) atTop
      (𝓝 (expInnerKernel ν β F₁ V₁ F₂ V₂)) := by
  let P (p : Ω × Ω) : ℝ := F₁ p.1 * F₂ p.2
  let S (p : Ω × Ω) : ℝ := β * ∑ i : ι, V₁ p.1 i * V₂ p.2 i
  have hP_cont : Continuous P := (hF₁.comp continuous_fst).mul (hF₂.comp continuous_snd)
  have hS_cont : Continuous S :=
    continuous_const.mul (continuous_finsetSum _ fun i _ =>
      ((hV₁ i).comp continuous_fst).mul ((hV₂ i).comp continuous_snd))
  obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn hP_cont.continuousOn
  obtain ⟨B₀, hB₀⟩ := isCompact_univ.exists_bound_of_continuousOn hS_cont.continuousOn
  let M : ℝ := max M₀ 0
  let B : ℝ := max B₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hB_nonneg : 0 ≤ B := le_max_right _ _
  have hM : ∀ p : Ω × Ω, ‖P p‖ ≤ M := fun p => (hM₀ p (Set.mem_univ p)).trans (le_max_left _ _)
  have hB : ∀ p : Ω × Ω, ‖S p‖ ≤ B := fun p => (hB₀ p (Set.mem_univ p)).trans (le_max_left _ _)
  refine tendsto_integral_of_dominated_convergence (fun _ : Ω × Ω => M * Real.exp B)
    ?_ (integrable_const _) ?_ ?_
  · intro K
    exact (expInnerKernelTrunc_eq_and_integrable ν β K F₁ V₁ F₂ V₂ hF₁ hF₂ hV₁ hV₂).1.aestronglyMeasurable
  · intro K
    refine Eventually.of_forall fun p => ?_
    change ‖P p * ∑ k ∈ Finset.range K, (S p) ^ k / (Nat.factorial k : ℝ)‖ ≤ M * Real.exp B
    calc ‖P p * ∑ k ∈ Finset.range K, (S p) ^ k / (Nat.factorial k : ℝ)‖
      _ = ‖P p‖ * ‖∑ k ∈ Finset.range K, (S p) ^ k / (Nat.factorial k : ℝ)‖ := norm_mul _ _
      _ ≤ ‖P p‖ * ∑ k ∈ Finset.range K, ‖(S p) ^ k / (Nat.factorial k : ℝ)‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ M * ∑ k ∈ Finset.range K, B ^ k / (Nat.factorial k : ℝ) := by
          gcongr with k _
          · exact hM p
          · rw [norm_div, norm_pow, Real.norm_natCast]
            gcongr
            exact hB p
      _ ≤ M * Real.exp B := by
          gcongr
          exact Real.sum_le_exp_of_nonneg hB_nonneg K
  · refine Eventually.of_forall fun p => ?_
    change Tendsto (fun K => P p * ∑ k ∈ Finset.range K, (S p) ^ k / (Nat.factorial k : ℝ))
      atTop (𝓝 (P p * Real.exp (S p)))
    have hexp : HasSum (fun k : ℕ => (S p) ^ k / (Nat.factorial k : ℝ)) (Real.exp (S p)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (S p)
    exact tendsto_const_nhds.mul hexp.tendsto_sum_nat

private lemma exp_inner_kernel_sq_le
    {Ω ι : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [Fintype ι] (ν : Measure Ω) [IsProbabilityMeasure ν] {β : ℝ} (hβ : 0 ≤ β)
    (F₁ : Ω → ℝ) (V₁ : Ω → ι → ℝ) (F₂ : Ω → ℝ) (V₂ : Ω → ι → ℝ)
    (hF₁ : Continuous F₁) (hF₂ : Continuous F₂)
    (hV₁ : ∀ i, Continuous (fun ω => V₁ ω i)) (hV₂ : ∀ i, Continuous (fun ω => V₂ ω i)) :
    (expInnerKernel ν β F₁ V₁ F₂ V₂) ^ 2 ≤
      expInnerKernel ν β F₁ V₁ F₁ V₁ * expInnerKernel ν β F₂ V₂ F₂ V₂ := by
  have ht₁₂ := tendsto_expInnerKernelTrunc ν β F₁ V₁ F₂ V₂ hF₁ hF₂ hV₁ hV₂
  have ht₁₁ := tendsto_expInnerKernelTrunc ν β F₁ V₁ F₁ V₁ hF₁ hF₁ hV₁ hV₁
  have ht₂₂ := tendsto_expInnerKernelTrunc ν β F₂ V₂ F₂ V₂ hF₂ hF₂ hV₂ hV₂
  exact le_of_tendsto_of_tendsto' (ht₁₂.pow 2) (ht₁₁.mul ht₂₂) fun K =>
    expInnerKernelTrunc_sq_le ν hβ K F₁ V₁ F₂ V₂ hF₁ hF₂ hV₁ hV₂

/-! ### Private Helpers: Torus Edge Bijection and Discrete Integration by Parts -/

private lemma one_ne_zero_zmod {L : ℕ} (hL4 : 4 ≤ L) : (1 : ZMod L) ≠ 0 := by
  intro h
  have h1 : (((1 : ℕ) : ZMod L)).val = (0 : ZMod L).val := by simpa using congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at h1
  omega

private lemma two_ne_zero_zmod {L : ℕ} (hL4 : 4 ≤ L) : ((1 : ZMod L) + 1) ≠ 0 := by
  intro h
  have h2eq : ((2 : ℕ) : ZMod L) = 1 + 1 := by norm_num
  have h2 : (((2 : ℕ) : ZMod L)).val = (0 : ZMod L).val := by rw [h2eq, h]
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at h2
  omega

private def dirEdge {d L : ℕ} (p : TorusSite d L × Fin d) : Sym2 (TorusSite d L) :=
  s(p.1, p.1 + torusUnitStep p.2)

private lemma torusEdges_eq_image (d L : ℕ) [NeZero L] :
    torusEdges d L = (Finset.univ : Finset (TorusSite d L × Fin d)).image dirEdge := by
  ext e
  simp only [torusEdges, torusNeighbors, dirEdge, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨i, rfl | rfl⟩, rfl⟩
    · exact ⟨x, i, rfl⟩
    · refine ⟨x - torusUnitStep i, i, ?_⟩
      rw [sub_add_cancel, Sym2.eq_swap]
  · rintro ⟨x, i, rfl⟩
    exact ⟨x, x + torusUnitStep i, ⟨i, Or.inl rfl⟩, rfl⟩

private lemma dirEdge_injective {d L : ℕ} (hL4 : 4 ≤ L) :
    Function.Injective (dirEdge (d := d) (L := L)) := by
  rintro ⟨x, i⟩ ⟨y, j⟩ h
  simp only [dirEdge, Sym2.eq_iff] at h
  rcases h with ⟨rfl, hxy⟩ | ⟨hxy1, hxy2⟩
  · have hstep : torusUnitStep (L := L) i = torusUnitStep (L := L) j := add_left_cancel hxy
    have hi : torusUnitStep (L := L) i i = torusUnitStep (L := L) j i := congrFun hstep i
    simp only [torusUnitStep, ↓reduceIte] at hi
    by_cases hij : i = j
    · subst hij; rfl
    · simp [hij] at hi
      exact absurd hi (one_ne_zero_zmod hL4)
  · have hsum : y + torusUnitStep j + torusUnitStep i = y := by rw [← hxy1, hxy2]
    have hi := congrFun hsum i
    simp only [Pi.add_apply, torusUnitStep, ↓reduceIte] at hi
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte] at hi
      have h2 : (1 : ZMod L) + 1 = 0 := by
        calc (1 : ZMod L) + 1 = (y i + 1 + 1) - y i := by ring
          _ = y i - y i := by rw [hi]
          _ = 0 := sub_self _
      exact absurd h2 (two_ne_zero_zmod hL4)
    · simp only [hij, ↓reduceIte, add_zero] at hi
      have h1 : (1 : ZMod L) = 0 := by
        calc (1 : ZMod L) = (y i + 1) - y i := by ring
          _ = y i - y i := by rw [hi]
          _ = 0 := sub_self _
      exact absurd h1 (one_ne_zero_zmod hL4)

private lemma sum_torusEdges {d L : ℕ} [NeZero L] (hL4 : 4 ≤ L)
    {α : Type*} [AddCommMonoid α] (F : TorusSite d L → TorusSite d L → α)
    (hF : ∀ x y, F x y = F y x) :
    ∑ e ∈ torusEdges d L, Sym2.lift ⟨F, hF⟩ e =
      ∑ x : TorusSite d L, ∑ j : Fin d, F x (x + torusUnitStep j) := by
  rw [torusEdges_eq_image, Finset.sum_image (fun p _ q _ hpq => dirEdge_injective hL4 hpq),
    Fintype.sum_prod_type]
  simp only [dirEdge, Sym2.lift_mk]

private lemma sum_diff_mul_diff_eq_negLaplacian {d L : ℕ} [NeZero L] (f g : TorusSite d L → ℝ) :
    ∑ x : TorusSite d L, ∑ j : Fin d,
        (f x - f (x + torusUnitStep j)) * (g x - g (x + torusUnitStep j)) =
      ∑ x : TorusSite d L, g x * torusNegLaplacian f x := by
  rw [Finset.sum_comm]
  have h_each : ∀ j : Fin d,
      ∑ x : TorusSite d L, (f x - f (x + torusUnitStep j)) * (g x - g (x + torusUnitStep j)) =
        ∑ x : TorusSite d L, g x * (2 * f x - f (x + torusUnitStep j) - f (x - torusUnitStep j)) := by
    intro j
    have hsplit : ∀ x : TorusSite d L,
        (f x - f (x + torusUnitStep j)) * (g x - g (x + torusUnitStep j)) =
          g x * (f x - f (x + torusUnitStep j)) -
            g (x + torusUnitStep j) * (f x - f (x + torusUnitStep j)) := fun _ => by ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have hshift : ∑ x : TorusSite d L,
          g (x + torusUnitStep j) * (f x - f (x + torusUnitStep j)) =
        ∑ x : TorusSite d L, g x * (f (x - torusUnitStep j) - f x) := by
      rw [← Equiv.sum_comp (Equiv.subRight (torusUnitStep j))]
      simp [Equiv.subRight_apply]
    rw [hshift, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [h_each, torusNegLaplacian, Finset.mul_sum]
  exact Finset.sum_comm

/-! ### Private Helpers: Even-Torus Reflection and Edge Decomposition -/

private def reflectCoord {L : ℕ} (z : ZMod L) : ZMod L := -z - 1

private lemma reflectCoord_involutive {L : ℕ} (z : ZMod L) :
    reflectCoord (reflectCoord z) = z := by
  simp only [reflectCoord]; ring

private lemma val_reflectCoord {L : ℕ} [NeZero L] (z : ZMod L) :
    (reflectCoord z).val = L - 1 - z.val := by
  have hz : z.val < L := z.val_lt
  have hlt : L - 1 - z.val < L := by omega
  have hsum : ((L - 1 - z.val : ℕ) : ZMod L) + z + 1 = 0 := by
    have h1 : ((L - 1 - z.val + z.val + 1 : ℕ) : ZMod L) = (L : ZMod L) := by
      congr 1; omega
    rw [ZMod.natCast_self] at h1
    push_cast at h1
    rwa [ZMod.natCast_zmod_val] at h1
  have heq : reflectCoord z = ((L - 1 - z.val : ℕ) : ZMod L) := by
    unfold reflectCoord
    calc -z - 1 = (-z - 1) + (((L - 1 - z.val : ℕ) : ZMod L) + z + 1) := by
          rw [hsum, add_zero]
      _ = ((L - 1 - z.val : ℕ) : ZMod L) := by ring
  rw [heq, ZMod.val_natCast_of_lt hlt]

private def reflectSite {d L : ℕ} (j₀ : Fin d) (x : TorusSite d L) : TorusSite d L :=
  Function.update x j₀ (reflectCoord (x j₀))

private lemma reflectSite_involutive {d L : ℕ} (j₀ : Fin d) (x : TorusSite d L) :
    reflectSite j₀ (reflectSite j₀ x) = x := by
  ext i
  by_cases hi : i = j₀
  · subst hi; simp [reflectSite, reflectCoord_involutive]
  · simp [reflectSite, Function.update_of_ne hi]

private lemma reflectSite_zero {d L : ℕ} (j₀ : Fin d) :
    reflectSite j₀ (0 : TorusSite d L) = -torusUnitStep j₀ := by
  ext i
  by_cases hi : i = j₀
  · subst hi; simp [reflectSite, reflectCoord, torusUnitStep]
  · simp [reflectSite, Function.update_of_ne hi, torusUnitStep, hi]

private def inHalf {d L : ℕ} (j₀ : Fin d) (x : TorusSite d L) : Prop :=
  (x j₀).val < L / 2

private lemma inHalf_reflectSite_iff {d L : ℕ} [NeZero L] (hL_even : Even L)
    (j₀ : Fin d) (x : TorusSite d L) :
    inHalf j₀ (reflectSite j₀ x) ↔ ¬ inHalf j₀ x := by
  obtain ⟨K, hK⟩ := hL_even
  unfold inHalf reflectSite
  rw [Function.update_self, val_reflectCoord]
  have hx : (x j₀).val < L := (x j₀).val_lt
  omega

private lemma reflectSite_add_unitStep_same {d L : ℕ} (j₀ : Fin d) (x : TorusSite d L) :
    reflectSite j₀ x + torusUnitStep j₀ = reflectSite j₀ (x - torusUnitStep j₀) := by
  ext i
  by_cases hi : i = j₀
  · subst hi
    simp only [Pi.add_apply, Pi.sub_apply, reflectSite, Function.update_self,
      reflectCoord, torusUnitStep, ↓reduceIte]
    ring
  · simp [reflectSite, Function.update_of_ne hi, torusUnitStep, hi]

private lemma reflectSite_add_unitStep_ne {d L : ℕ} {j₀ j : Fin d} (hj : j ≠ j₀)
    (x : TorusSite d L) :
    reflectSite j₀ x + torusUnitStep j = reflectSite j₀ (x + torusUnitStep j) := by
  ext i
  by_cases hi : i = j₀
  · subst hi
    have hne : i ≠ j := hj.symm
    simp [reflectSite, Function.update_self, reflectCoord, torusUnitStep, hne]
  · simp [reflectSite, Function.update_of_ne hi, torusUnitStep]

private lemma add_unitStep_eq_reflectSite_of_half_pred {d L : ℕ} [NeZero L]
    (hL_even : Even L) (hL4 : 4 ≤ L) (j₀ : Fin d) {x : TorusSite d L}
    (hx : (x j₀).val = L / 2 - 1) :
    x + torusUnitStep j₀ = reflectSite j₀ x := by
  obtain ⟨K, hK⟩ := hL_even
  ext i
  by_cases hi : i = j₀
  · subst hi
    simp only [Pi.add_apply, torusUnitStep, ↓reduceIte, reflectSite, Function.update_self]
    apply ZMod.val_injective L
    have hlt1 : (x i).val + 1 < L := by omega
    have hcast : (((x i).val + 1 : ℕ) : ZMod L) = x i + 1 := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [← hcast, ZMod.val_natCast_of_lt hlt1, val_reflectCoord]
    omega
  · simp [reflectSite, Function.update_of_ne hi, torusUnitStep, hi]

private lemma reflectSite_add_unitStep_eq_of_val_zero {d L : ℕ} (j₀ : Fin d)
    {x : TorusSite d L} (hx : (x j₀).val = 0) :
    reflectSite j₀ x + torusUnitStep j₀ = x := by
  have hx0 : x j₀ = 0 := (ZMod.val_eq_zero (x j₀)).mp hx
  ext i
  by_cases hi : i = j₀
  · subst hi
    simp [reflectSite, reflectCoord, torusUnitStep, hx0]
  · simp [reflectSite, Function.update_of_ne hi, torusUnitStep, hi]

private def halfInternalEdges {d L : ℕ} [NeZero L] (j₀ : Fin d) :
    Finset (TorusSite d L × Fin d) :=
  Finset.univ.filter (fun p => inHalf j₀ p.1 ∧ inHalf j₀ (p.1 + torusUnitStep p.2))

private lemma mem_halfInternalEdges {d L : ℕ} [NeZero L] {j₀ : Fin d}
    {p : TorusSite d L × Fin d} (hp : p ∈ halfInternalEdges j₀) :
    inHalf j₀ p.1 ∧ inHalf j₀ (p.1 + torusUnitStep p.2) := by
  unfold halfInternalEdges at hp
  exact (Finset.mem_filter.mp hp).2

private def halfCrossSites {d L : ℕ} [NeZero L] (j₀ : Fin d) : Finset (TorusSite d L) :=
  Finset.univ.filter (fun x => (x j₀).val = 0 ∨ (x j₀).val = L / 2 - 1)

private lemma inHalf_of_mem_halfCrossSites {d L : ℕ} [NeZero L] (hL4 : 4 ≤ L) {j₀ : Fin d}
    {x : TorusSite d L} (hx : x ∈ halfCrossSites j₀) : inHalf j₀ x := by
  unfold halfCrossSites at hx
  have hmem := (Finset.mem_filter.mp hx).2
  unfold inHalf
  omega

private lemma sum_torus_reflect_split {d L : ℕ} [NeZero L] (hL_even : Even L) (hL4 : 4 ≤ L)
    (j₀ : Fin d) {α : Type*} [AddCommMonoid α] (G : TorusSite d L → TorusSite d L → α)
    (hG : ∀ x y, G x y = G y x) :
    ∑ x : TorusSite d L, ∑ j : Fin d, G x (x + torusUnitStep j) =
      (∑ p ∈ halfInternalEdges j₀, G p.1 (p.1 + torusUnitStep p.2)) +
      (∑ p ∈ halfInternalEdges j₀,
        G (reflectSite j₀ p.1) (reflectSite j₀ (p.1 + torusUnitStep p.2))) +
      (∑ x ∈ halfCrossSites j₀, G x (reflectSite j₀ x)) := by
  rw [← Fintype.sum_prod_type (fun p : TorusSite d L × Fin d => G p.1 (p.1 + torusUnitStep p.2))]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : TorusSite d L × Fin d => inHalf j₀ p.1)]
  rw [← Finset.sum_filter_add_sum_filter_not
        (Finset.univ.filter (fun p : TorusSite d L × Fin d => inHalf j₀ p.1))
        (fun p => inHalf j₀ (p.1 + torusUnitStep p.2)),
      ← Finset.sum_filter_add_sum_filter_not
        (Finset.univ.filter (fun p : TorusSite d L × Fin d => ¬ inHalf j₀ p.1))
        (fun p => inHalf j₀ (p.1 + torusUnitStep p.2))]
  simp only [Finset.filter_filter]
  -- 1. First term is `halfInternalEdges j₀` by definition.
  have hS1 : Finset.univ.filter
      (fun p : TorusSite d L × Fin d => inHalf j₀ p.1 ∧ inHalf j₀ (p.1 + torusUnitStep p.2)) =
      halfInternalEdges j₀ := rfl
  -- 2. Second term (`inHalf ∧ ¬ inHalf`) bijects with `(x j₀).val = L / 2 - 1`.
  let C₁ : Finset (TorusSite d L) := Finset.univ.filter (fun x => (x j₀).val = L / 2 - 1)
  have hS3 : ∑ p ∈ Finset.univ.filter
        (fun p : TorusSite d L × Fin d => inHalf j₀ p.1 ∧ ¬ inHalf j₀ (p.1 + torusUnitStep p.2)),
        G p.1 (p.1 + torusUnitStep p.2) =
      ∑ x ∈ C₁, G x (reflectSite j₀ x) := by
    refine Finset.sum_nbij' (fun p => p.1) (fun x => (x, j₀)) ?_ ?_ ?_ ?_ ?_
    · intro (p : TorusSite d L × Fin d) hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨hp1, hp2⟩
      have hpj : p.2 = j₀ := by
        by_contra hj
        have heq : (p.1 + torusUnitStep (L := L) p.2) j₀ = p.1 j₀ := by
          simp [torusUnitStep, Ne.symm hj]
        exact hp2 (by simpa only [inHalf, heq] using hp1)
      rw [hpj] at hp2
      unfold inHalf at hp1 hp2
      simp only [Pi.add_apply, torusUnitStep, ↓reduceIte] at hp2
      have hlt : (p.1 j₀).val + 1 < L := by omega
      have hcast : (((p.1 j₀).val + 1 : ℕ) : ZMod L) = p.1 j₀ + 1 := by
        push_cast; rw [ZMod.natCast_zmod_val]
      rw [← hcast, ZMod.val_natCast_of_lt hlt] at hp2
      simp only [C₁, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro x hx
      have hxval : (x j₀).val = L / 2 - 1 := (Finset.mem_filter.mp hx).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · unfold inHalf; dsimp only; omega
      · unfold inHalf
        simp only [Pi.add_apply, torusUnitStep, ↓reduceIte]
        have hlt : (x j₀).val + 1 < L := by omega
        have hcast : (((x j₀).val + 1 : ℕ) : ZMod L) = x j₀ + 1 := by
          push_cast; rw [ZMod.natCast_zmod_val]
        rw [← hcast, ZMod.val_natCast_of_lt hlt]
        omega
    · intro (p : TorusSite d L × Fin d) hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨hp1, hp2⟩
      have hpj : p.2 = j₀ := by
        by_contra hj
        have heq : (p.1 + torusUnitStep (L := L) p.2) j₀ = p.1 j₀ := by
          simp [torusUnitStep, Ne.symm hj]
        exact hp2 (by simpa only [inHalf, heq] using hp1)
      ext <;> simp [hpj]
    · intro x _; rfl
    · intro (p : TorusSite d L × Fin d) hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨hp1, hp2⟩
      have hpj : p.2 = j₀ := by
        by_contra hj
        have heq : (p.1 + torusUnitStep (L := L) p.2) j₀ = p.1 j₀ := by
          simp [torusUnitStep, Ne.symm hj]
        exact hp2 (by simpa only [inHalf, heq] using hp1)
      rw [hpj] at hp2 ⊢
      unfold inHalf at hp1 hp2
      simp only [Pi.add_apply, torusUnitStep, ↓reduceIte] at hp2
      have hlt : (p.1 j₀).val + 1 < L := by omega
      have hcast : (((p.1 j₀).val + 1 : ℕ) : ZMod L) = p.1 j₀ + 1 := by
        push_cast; rw [ZMod.natCast_zmod_val]
      rw [← hcast, ZMod.val_natCast_of_lt hlt] at hp2
      have hval : (p.1 j₀).val = L / 2 - 1 := by omega
      rw [add_unitStep_eq_reflectSite_of_half_pred hL_even hL4 j₀ hval]
  -- 3. Third term (`¬ inHalf ∧ inHalf`) bijects with `(x j₀).val = 0`.
  let C₀ : Finset (TorusSite d L) := Finset.univ.filter (fun x => (x j₀).val = 0)
  have hS4 : ∑ p ∈ Finset.univ.filter
        (fun p : TorusSite d L × Fin d => ¬ inHalf j₀ p.1 ∧ inHalf j₀ (p.1 + torusUnitStep p.2)),
        G p.1 (p.1 + torusUnitStep p.2) =
      ∑ x ∈ C₀, G x (reflectSite j₀ x) := by
    refine Finset.sum_nbij' (fun p => reflectSite j₀ p.1) (fun x => (reflectSite j₀ x, j₀))
      ?_ ?_ ?_ ?_ ?_
    · intro (p : TorusSite d L × Fin d) hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨hp1, hp2⟩
      have hpj : p.2 = j₀ := by
        by_contra hj
        have heq : (p.1 + torusUnitStep (L := L) p.2) j₀ = p.1 j₀ := by
          simp [torusUnitStep, Ne.symm hj]
        exact hp1 (by simpa only [inHalf, heq] using hp2)
      rw [hpj] at hp2
      unfold inHalf at hp1 hp2
      simp only [Pi.add_apply, torusUnitStep, ↓reduceIte] at hp2
      have hlt_L : (p.1 j₀).val < L := (p.1 j₀).val_lt
      have hnot_lt : ¬ ((p.1 j₀).val + 1 < L) := by
        intro hlt
        have hcast : (((p.1 j₀).val + 1 : ℕ) : ZMod L) = p.1 j₀ + 1 := by
          push_cast; rw [ZMod.natCast_zmod_val]
        rw [← hcast, ZMod.val_natCast_of_lt hlt] at hp2
        omega
      simp only [C₀, Finset.mem_filter, Finset.mem_univ, true_and,
        reflectSite, Function.update_self, val_reflectCoord]
      omega
    · intro x hx
      have hx0 : (x j₀).val = 0 := (Finset.mem_filter.mp hx).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hx_in : inHalf j₀ x := by unfold inHalf; omega
      refine ⟨?_, ?_⟩
      · rw [inHalf_reflectSite_iff hL_even]
        exact not_not.mpr hx_in
      · rwa [reflectSite_add_unitStep_eq_of_val_zero j₀ hx0]
    · intro (p : TorusSite d L × Fin d) hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨hp1, hp2⟩
      have hpj : p.2 = j₀ := by
        by_contra hj
        have heq : (p.1 + torusUnitStep (L := L) p.2) j₀ = p.1 j₀ := by
          simp [torusUnitStep, Ne.symm hj]
        exact hp1 (by simpa only [inHalf, heq] using hp2)
      exact Prod.ext (reflectSite_involutive j₀ p.1) hpj.symm
    · intro x _
      exact reflectSite_involutive j₀ x
    · intro (p : TorusSite d L × Fin d) hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨hp1, hp2⟩
      have hpj : p.2 = j₀ := by
        by_contra hj
        have heq : (p.1 + torusUnitStep (L := L) p.2) j₀ = p.1 j₀ := by
          simp [torusUnitStep, Ne.symm hj]
        exact hp1 (by simpa only [inHalf, heq] using hp2)
      rw [hpj] at hp2 ⊢
      unfold inHalf at hp1 hp2
      simp only [Pi.add_apply, torusUnitStep, ↓reduceIte] at hp2
      have hlt_L : (p.1 j₀).val < L := (p.1 j₀).val_lt
      have hnot_lt : ¬ ((p.1 j₀).val + 1 < L) := by
        intro hlt
        have hcast : (((p.1 j₀).val + 1 : ℕ) : ZMod L) = p.1 j₀ + 1 := by
          push_cast; rw [ZMod.natCast_zmod_val]
        rw [← hcast, ZMod.val_natCast_of_lt hlt] at hp2
        omega
      have hy0 : (reflectSite j₀ p.1 j₀).val = 0 := by
        simp only [reflectSite, Function.update_self, val_reflectCoord]; omega
      have hstep : p.1 + torusUnitStep j₀ = reflectSite j₀ p.1 := by
        have h1 := reflectSite_add_unitStep_eq_of_val_zero j₀ hy0
        rwa [reflectSite_involutive] at h1
      rw [hstep, reflectSite_involutive, hG]
  -- 4. Fourth term (`¬ inHalf ∧ ¬ inHalf`) bijects with `halfInternalEdges j₀`.
  let Φ (p : TorusSite d L × Fin d) : TorusSite d L × Fin d :=
    if p.2 = j₀ then (reflectSite j₀ (p.1 + torusUnitStep j₀), j₀) else (reflectSite j₀ p.1, p.2)
  have hΦ_inv : ∀ p, Φ (Φ p) = p := by
    intro p
    by_cases hpj : p.2 = j₀
    · simp only [Φ, hpj, ↓reduceIte, reflectSite_add_unitStep_same, reflectSite_involutive,
        add_sub_cancel_right]
      ext <;> simp [hpj]
    · simp only [Φ, hpj, ↓reduceIte, reflectSite_involutive, Prod.mk.eta]
  have hS2 : ∑ p ∈ Finset.univ.filter
        (fun p : TorusSite d L × Fin d => ¬ inHalf j₀ p.1 ∧ ¬ inHalf j₀ (p.1 + torusUnitStep p.2)),
        G p.1 (p.1 + torusUnitStep p.2) =
      ∑ p ∈ halfInternalEdges j₀,
        G (reflectSite j₀ p.1) (reflectSite j₀ (p.1 + torusUnitStep p.2)) := by
    refine Finset.sum_nbij' Φ Φ ?_ ?_ (fun p _ => hΦ_inv p) (fun p _ => hΦ_inv p) ?_
    · intro p hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨hp1, hp2⟩
      simp only [halfInternalEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hpj : p.2 = j₀
      · simp only [Φ, hpj, ↓reduceIte, reflectSite_add_unitStep_same, add_sub_cancel_right]
        rw [hpj] at hp2
        rw [inHalf_reflectSite_iff hL_even, inHalf_reflectSite_iff hL_even]
        exact ⟨hp2, hp1⟩
      · simp only [Φ, hpj, ↓reduceIte, reflectSite_add_unitStep_ne hpj]
        rw [inHalf_reflectSite_iff hL_even, inHalf_reflectSite_iff hL_even]
        exact ⟨hp1, hp2⟩
    · intro p hp
      rcases mem_halfInternalEdges hp with ⟨hp1, hp2⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hpj : p.2 = j₀
      · simp only [Φ, hpj, ↓reduceIte, reflectSite_add_unitStep_same, add_sub_cancel_right]
        rw [hpj] at hp2
        rw [inHalf_reflectSite_iff hL_even, inHalf_reflectSite_iff hL_even]
        exact ⟨not_not.mpr hp2, not_not.mpr hp1⟩
      · simp only [Φ, hpj, ↓reduceIte, reflectSite_add_unitStep_ne hpj]
        rw [inHalf_reflectSite_iff hL_even, inHalf_reflectSite_iff hL_even]
        exact ⟨not_not.mpr hp1, not_not.mpr hp2⟩
    · intro p _
      by_cases hpj : p.2 = j₀
      · simp only [Φ, hpj, ↓reduceIte, reflectSite_add_unitStep_same, add_sub_cancel_right,
          reflectSite_involutive]
        rw [← hpj]
        exact hG _ _
      · simp only [Φ, hpj, ↓reduceIte, reflectSite_add_unitStep_ne hpj, reflectSite_involutive]
  -- Combine `C₀` and `C₁` into `halfCrossSites j₀`.
  have hC_disj : Disjoint C₀ C₁ := by
    refine Finset.disjoint_filter.mpr fun x _ h0 h1 => ?_
    omega
  have hC_union : C₀ ∪ C₁ = halfCrossSites j₀ := by
    ext x
    simp [C₀, C₁, halfCrossSites]
  have hCross : ∑ x ∈ C₀, G x (reflectSite j₀ x) + ∑ x ∈ C₁, G x (reflectSite j₀ x) =
      ∑ x ∈ halfCrossSites j₀, G x (reflectSite j₀ x) := by
    rw [← Finset.sum_union hC_disj, hC_union]
  rw [hS1, hS3, hS4, hS2, ← hCross]
  ac_rfl

/-! ### Private Helpers: Reflected Shift Fields, Agreement Count, and `shiftedZ` -/

private def reflectPlus {d n L : ℕ} (j₀ : Fin d) (a : TorusSite d L → Vec n) :
    TorusSite d L → Vec n :=
  fun x => if inHalf j₀ x then a x else a (reflectSite j₀ x)

private def reflectMinus {d n L : ℕ} (j₀ : Fin d) (a : TorusSite d L → Vec n) :
    TorusSite d L → Vec n :=
  fun x => if inHalf j₀ x then a (reflectSite j₀ x) else a x

private def agreeCount {d n L : ℕ} [NeZero L] (a : TorusSite d L → Vec n) : ℕ :=
  ∑ x : TorusSite d L, ∑ j : Fin d, if a x = a (x + torusUnitStep j) then 1 else 0

private lemma agreeCount_le_card {d n L : ℕ} [NeZero L] (a : TorusSite d L → Vec n) :
    agreeCount a ≤ Fintype.card (TorusSite d L) * d := by
  unfold agreeCount
  calc ∑ x : TorusSite d L, ∑ j : Fin d, (if a x = a (x + torusUnitStep j) then 1 else 0)
    _ ≤ ∑ _x : TorusSite d L, ∑ _j : Fin d, 1 := by
        refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => ?_
        split_ifs <;> omega
    _ = Fintype.card (TorusSite d L) * d := by simp

private lemma agreeCount_shift {d n L : ℕ} [NeZero L] (a : TorusSite d L → Vec n)
    (v : TorusSite d L) :
    agreeCount (fun x => a (x + v)) = agreeCount a := by
  unfold agreeCount
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight v)]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
  have h : x + torusUnitStep j + v = x + v + torusUnitStep j := add_right_comm _ _ _
  by_cases hc : a (x + v) = a (x + v + torusUnitStep j) <;> simp [h, hc]

private lemma agree_zero_of_reflect_le {d n L : ℕ} [NeZero L] (hL_even : Even L) (hL4 : 4 ≤ L)
    (j₀ : Fin d) (a : TorusSite d L → Vec n)
    (hplus : agreeCount (reflectPlus j₀ a) ≤ agreeCount a)
    (hminus : agreeCount (reflectMinus j₀ a) ≤ agreeCount a) :
    a 0 = a (-torusUnitStep j₀) := by
  let eqInd (b : TorusSite d L → Vec n) (x y : TorusSite d L) : ℕ :=
    if b x = b y then 1 else 0
  have heqInd_symm : ∀ b x y, eqInd b x y = eqInd b y x := by
    intro b x y
    dsimp only [eqInd]
    by_cases h : b x = b y
    · rw [if_pos h, if_pos h.symm]
    · have h' : b y ≠ b x := fun hyx => h hyx.symm
      rw [if_neg h, if_neg h']
  let Ipos : ℕ := ∑ p ∈ halfInternalEdges (L := L) j₀,
    eqInd a p.1 (p.1 + torusUnitStep (L := L) p.2)
  let Ineg : ℕ := ∑ p ∈ halfInternalEdges (L := L) j₀,
    eqInd a (reflectSite j₀ p.1) (reflectSite j₀ (p.1 + torusUnitStep (L := L) p.2))
  let Ca : ℕ := ∑ x ∈ halfCrossSites (L := L) j₀, eqInd a x (reflectSite j₀ x)
  have ha_split : agreeCount a = Ipos + Ineg + Ca :=
    sum_torus_reflect_split (L := L) hL_even hL4 j₀ (eqInd a) (heqInd_symm a)
  have hplus_split : agreeCount (reflectPlus j₀ a) = Ipos + Ipos + (halfCrossSites (L := L) j₀).card := by
    rw [show agreeCount (reflectPlus j₀ a) = _ from
      sum_torus_reflect_split (L := L) hL_even hL4 j₀ (eqInd (reflectPlus j₀ a))
        (heqInd_symm (reflectPlus j₀ a))]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun p hp => ?_
        rcases mem_halfInternalEdges hp with ⟨hp1, hp2⟩
        simp only [eqInd, reflectPlus, if_pos hp1, if_pos hp2]
      · refine Finset.sum_congr rfl fun p hp => ?_
        rcases mem_halfInternalEdges hp with ⟨hp1, hp2⟩
        have hnp1 : ¬ inHalf j₀ (reflectSite j₀ p.1) :=
          fun h => ((inHalf_reflectSite_iff hL_even j₀ p.1).mp h) hp1
        have hnp2 : ¬ inHalf j₀ (reflectSite j₀ (p.1 + torusUnitStep p.2)) :=
          fun h => ((inHalf_reflectSite_iff hL_even j₀ _).mp h) hp2
        simp only [eqInd, reflectPlus, if_neg hnp1, if_neg hnp2, reflectSite_involutive]
    · calc ∑ x ∈ halfCrossSites j₀, eqInd (reflectPlus j₀ a) x (reflectSite j₀ x)
        _ = ∑ _x ∈ halfCrossSites j₀, 1 := by
            refine Finset.sum_congr rfl fun x hx => ?_
            have hxin : inHalf j₀ x := inHalf_of_mem_halfCrossSites hL4 hx
            have hnx : ¬ inHalf j₀ (reflectSite j₀ x) :=
              fun h => ((inHalf_reflectSite_iff hL_even j₀ x).mp h) hxin
            simp only [eqInd, reflectPlus, if_pos hxin, if_neg hnx, reflectSite_involutive,
              ↓reduceIte]
        _ = (halfCrossSites j₀).card := by simp
  have hminus_split : agreeCount (reflectMinus j₀ a) = Ineg + Ineg + (halfCrossSites (L := L) j₀).card := by
    rw [show agreeCount (reflectMinus j₀ a) = _ from
      sum_torus_reflect_split hL_even hL4 j₀ (eqInd (reflectMinus j₀ a))
        (heqInd_symm (reflectMinus j₀ a))]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun p hp => ?_
        rcases mem_halfInternalEdges hp with ⟨hp1, hp2⟩
        simp only [eqInd, reflectMinus, if_pos hp1, if_pos hp2]
      · refine Finset.sum_congr rfl fun p hp => ?_
        rcases mem_halfInternalEdges hp with ⟨hp1, hp2⟩
        have hnp1 : ¬ inHalf j₀ (reflectSite j₀ p.1) :=
          fun h => ((inHalf_reflectSite_iff hL_even j₀ p.1).mp h) hp1
        have hnp2 : ¬ inHalf j₀ (reflectSite j₀ (p.1 + torusUnitStep p.2)) :=
          fun h => ((inHalf_reflectSite_iff hL_even j₀ _).mp h) hp2
        simp only [eqInd, reflectMinus, if_neg hnp1, if_neg hnp2]
    · calc ∑ x ∈ halfCrossSites j₀, eqInd (reflectMinus j₀ a) x (reflectSite j₀ x)
        _ = ∑ _x ∈ halfCrossSites j₀, 1 := by
            refine Finset.sum_congr rfl fun x hx => ?_
            have hxin : inHalf j₀ x := inHalf_of_mem_halfCrossSites hL4 hx
            have hnx : ¬ inHalf j₀ (reflectSite j₀ x) :=
              fun h => ((inHalf_reflectSite_iff hL_even j₀ x).mp h) hxin
            simp only [eqInd, reflectMinus, if_pos hxin, if_neg hnx, ↓reduceIte]
        _ = (halfCrossSites j₀).card := by simp
  have hcard_le : (halfCrossSites (L := L) j₀).card ≤ Ca := by
    rw [ha_split] at hplus hminus
    rw [hplus_split] at hplus
    rw [hminus_split] at hminus
    omega
  have h0_mem : (0 : TorusSite d L) ∈ halfCrossSites (L := L) j₀ := by
    simp [halfCrossSites, ZMod.val_zero]
  have ha0 : a 0 = a (reflectSite j₀ 0) := by
    by_contra hne
    have hCa_split : Ca = eqInd a 0 (reflectSite j₀ 0) +
        ∑ x ∈ (halfCrossSites (L := L) j₀).erase 0, eqInd a x (reflectSite j₀ x) :=
      (Finset.add_sum_erase _ _ h0_mem).symm
    have hcard_split : (halfCrossSites (L := L) j₀).card =
        1 + ∑ _x ∈ (halfCrossSites (L := L) j₀).erase 0, 1 := by
      have := (Finset.add_sum_erase (halfCrossSites (L := L) j₀) (fun _ => (1 : ℕ)) h0_mem).symm
      simpa using this
    have herase_le : ∑ x ∈ (halfCrossSites (L := L) j₀).erase 0, eqInd a x (reflectSite j₀ x) ≤
        ∑ _x ∈ (halfCrossSites (L := L) j₀).erase 0, 1 := by
      refine Finset.sum_le_sum fun _ _ => ?_
      dsimp only [eqInd]
      split_ifs <;> omega
    have h0_val : eqInd a 0 (reflectSite j₀ 0) = 0 := by simp [eqInd, hne]
    omega
  rwa [reflectSite_zero] at ha0

private def shiftedZ {d n L : ℕ} [NeZero L] (β : ℝ) (a : TorusSite d L → Vec n) : ℝ :=
  ∫ σ, Real.exp (-(β / 2) * ∑ x : TorusSite d L, ∑ j : Fin d,
    ‖((σ x : Vec n) - a x) -
      ((σ (x + torusUnitStep j) : Vec n) - a (x + torusUnitStep j))‖ ^ 2)
    ∂(Measure.pi (fun _ : TorusSite d L => uniformSpin n))

private lemma shiftedZ_nonneg {d n L : ℕ} [NeZero L] (β : ℝ) (a : TorusSite d L → Vec n) :
    0 ≤ shiftedZ β a :=
  integral_nonneg fun _ => Real.exp_nonneg _

private lemma shiftedZ_zero_pos {d n L : ℕ} [NeZero L] [NeZero n] (β : ℝ) :
    0 < shiftedZ (d := d) (n := n) (L := L) β 0 :=
  integral_exp_pos (integrable_of_continuous_spinPi (by fun_prop))

private lemma shiftedZ_sub_const {d n L : ℕ} [NeZero L] (β : ℝ)
    (a : TorusSite d L → Vec n) (c : Vec n) :
    shiftedZ β (fun x => a x - c) = shiftedZ β a := by
  unfold shiftedZ
  congr 1; ext σ; congr 2
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
  congr 2; dsimp only; abel

private lemma shiftedZ_shift {d n L : ℕ} [NeZero L] [NeZero n] (β : ℝ)
    (a : TorusSite d L → Vec n) (v : TorusSite d L) :
    shiftedZ β (fun x => a (x + v)) = shiftedZ β a := by
  unfold shiftedZ
  have hmp := (measurePreserving_piCongrLeft
    (fun _ : TorusSite d L => uniformSpin n) (Equiv.addRight v)).symm
  rw [← hmp.integral_comp']
  congr 1; ext σ; congr 2
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight v)]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
  have happ : ∀ y : TorusSite d L,
      (MeasurableEquiv.piCongrLeft (fun _ : TorusSite d L => Spin n) (Equiv.addRight v)).symm
        σ y = σ (y + v) := fun _ => rfl
  simp only [happ, Equiv.coe_addRight, add_right_comm x (torusUnitStep j) v]

private lemma continuous_shiftedZ {d n L : ℕ} [NeZero L] [NeZero n] {β : ℝ} (hβ : 0 ≤ β) :
    Continuous (shiftedZ (d := d) (n := n) (L := L) β) := by
  unfold shiftedZ
  refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_ (integrable_const _) ?_
  · intro a
    exact (integrable_of_continuous_spinPi (by fun_prop)).aestronglyMeasurable
  · intro a
    refine Eventually.of_forall fun σ => ?_
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hsum : 0 ≤ ∑ x : TorusSite d L, ∑ j : Fin d,
        ‖((σ x : Vec n) - a x) -
          ((σ (x + torusUnitStep j) : Vec n) - a (x + torusUnitStep j))‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact (Real.exp_le_exp.mpr (by nlinarith)).trans_eq Real.exp_zero
  · exact Eventually.of_forall fun σ => by fun_prop

/-! ### Private Helpers: Reflection Positivity Inequality `Z(a)^2 ≤ Z(a_+) Z(a_-)` -/

private def reflectHalfEquiv {d L : ℕ} [NeZero L] (hL_even : Even L) (j₀ : Fin d) :
    {x : TorusSite d L // ¬ inHalf j₀ x} ≃ {x : TorusSite d L // inHalf j₀ x} where
  toFun y := ⟨reflectSite j₀ y.1, (inHalf_reflectSite_iff hL_even j₀ y.1).mpr y.2⟩
  invFun x := ⟨reflectSite j₀ x.1, fun h => ((inHalf_reflectSite_iff hL_even j₀ x.1).mp h) x.2⟩
  left_inv y := Subtype.ext (reflectSite_involutive j₀ y.1)
  right_inv x := Subtype.ext (reflectSite_involutive j₀ x.1)

private def joinHalfMeasurableEquiv {d n L : ℕ} [NeZero L] (hL_even : Even L) (j₀ : Fin d) :
    (({x : TorusSite d L // inHalf j₀ x} → Spin n) ×
     ({x : TorusSite d L // inHalf j₀ x} → Spin n)) ≃ᵐ (TorusSite d L → Spin n) :=
  ((MeasurableEquiv.refl ({x : TorusSite d L // inHalf j₀ x} → Spin n)).prodCongr
    (MeasurableEquiv.piCongrLeft (fun _ : {x : TorusSite d L // inHalf j₀ x} => Spin n)
      (reflectHalfEquiv hL_even j₀)).symm).trans
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : TorusSite d L => Spin n) (inHalf j₀)).symm

private lemma measurePreserving_joinHalfMeasurableEquiv {d n L : ℕ} [NeZero L] [NeZero n]
    (hL_even : Even L) (j₀ : Fin d) :
    MeasurePreserving (joinHalfMeasurableEquiv (n := n) hL_even j₀)
      ((Measure.pi (fun _ : {x : TorusSite d L // inHalf j₀ x} => uniformSpin n)).prod
       (Measure.pi (fun _ : {x : TorusSite d L // inHalf j₀ x} => uniformSpin n)))
      (Measure.pi (fun _ : TorusSite d L => uniformSpin n)) := by
  unfold joinHalfMeasurableEquiv
  exact ((measurePreserving_piEquivPiSubtypeProd
      (fun _ : TorusSite d L => uniformSpin n) (inHalf j₀)).symm).comp
    ((MeasurePreserving.id _).prod
      (measurePreserving_piCongrLeft (fun _ => uniformSpin n)
        (reflectHalfEquiv hL_even j₀)).symm)

private lemma joinHalfMeasurableEquiv_apply_pos {d n L : ℕ} [NeZero L]
    (hL_even : Even L) (j₀ : Fin d)
    (p : ({x : TorusSite d L // inHalf j₀ x} → Spin n) ×
         ({x : TorusSite d L // inHalf j₀ x} → Spin n))
    (x : {x : TorusSite d L // inHalf j₀ x}) :
    joinHalfMeasurableEquiv hL_even j₀ p x.1 = p.1 x := by
  change (if h : inHalf j₀ x.1 then p.1 ⟨x.1, h⟩
    else p.2 (reflectHalfEquiv hL_even j₀ ⟨x.1, h⟩)) = p.1 x
  exact dif_pos x.2

private lemma joinHalfMeasurableEquiv_apply_reflect {d n L : ℕ} [NeZero L]
    (hL_even : Even L) (j₀ : Fin d)
    (p : ({x : TorusSite d L // inHalf j₀ x} → Spin n) ×
         ({x : TorusSite d L // inHalf j₀ x} → Spin n))
    (x : {x : TorusSite d L // inHalf j₀ x}) :
    joinHalfMeasurableEquiv hL_even j₀ p (reflectSite j₀ x.1) = p.2 x := by
  have hnx : ¬ inHalf j₀ (reflectSite j₀ x.1) :=
    fun h => ((inHalf_reflectSite_iff hL_even j₀ x.1).mp h) x.2
  change (if h : inHalf j₀ (reflectSite j₀ x.1) then p.1 ⟨reflectSite j₀ x.1, h⟩
    else p.2 (reflectHalfEquiv hL_even j₀ ⟨reflectSite j₀ x.1, h⟩)) = p.2 x
  rw [dif_neg hnx]
  exact congrArg p.2 (Subtype.ext (reflectSite_involutive j₀ x.1))

private def intSrc {d L : ℕ} [NeZero L] {j₀ : Fin d}
    (e : halfInternalEdges (d := d) (L := L) j₀) : {x : TorusSite d L // inHalf j₀ x} :=
  ⟨e.1.1, (mem_halfInternalEdges e.2).1⟩

private def intDst {d L : ℕ} [NeZero L] {j₀ : Fin d}
    (e : halfInternalEdges (d := d) (L := L) j₀) : {x : TorusSite d L // inHalf j₀ x} :=
  ⟨e.1.1 + torusUnitStep e.1.2, (mem_halfInternalEdges e.2).2⟩

private def crossToHalf {d L : ℕ} [NeZero L] (hL4 : 4 ≤ L) {j₀ : Fin d}
    (q : halfCrossSites (d := d) (L := L) j₀) : {x : TorusSite d L // inHalf j₀ x} :=
  ⟨q.1, inHalf_of_mem_halfCrossSites hL4 q.2⟩

private def halfFactor {d n L : ℕ} [NeZero L] (hL4 : 4 ≤ L) (β : ℝ) (j₀ : Fin d)
    (c : {x : TorusSite d L // inHalf j₀ x} → Vec n)
    (τ : {x : TorusSite d L // inHalf j₀ x} → Spin n) : ℝ :=
  Real.exp (-(β / 2) *
    ((∑ e : halfInternalEdges (d := d) (L := L) j₀,
        ‖((τ (intSrc e) : Vec n) - c (intSrc e)) -
          ((τ (intDst e) : Vec n) - c (intDst e))‖ ^ 2) +
     (∑ q : halfCrossSites (d := d) (L := L) j₀,
        ‖(τ (crossToHalf hL4 q) : Vec n) - c (crossToHalf hL4 q)‖ ^ 2)))

private def halfVec {d n L : ℕ} [NeZero L] (hL4 : 4 ≤ L) (j₀ : Fin d)
    (c : {x : TorusSite d L // inHalf j₀ x} → Vec n)
    (τ : {x : TorusSite d L // inHalf j₀ x} → Spin n)
    (idx : halfCrossSites (d := d) (L := L) j₀ × Fin n) : ℝ :=
  ((τ (crossToHalf hL4 idx.1) : Vec n) - c (crossToHalf hL4 idx.1)) idx.2

private lemma shiftedZ_eq_expInnerKernel {d n L : ℕ} [NeZero L] [NeZero n]
    (hL_even : Even L) (hL4 : 4 ≤ L) (β : ℝ) (j₀ : Fin d)
    (a' : TorusSite d L → Vec n) :
    shiftedZ β a' =
      expInnerKernel
        (Measure.pi (fun _ : {x : TorusSite d L // inHalf j₀ x} => uniformSpin n))
        β
        (halfFactor hL4 β j₀ (fun x => a' x.1))
        (halfVec hL4 j₀ (fun x => a' x.1))
        (halfFactor hL4 β j₀ (fun x => a' (reflectSite j₀ x.1)))
        (halfVec hL4 j₀ (fun x => a' (reflectSite j₀ x.1))) := by
  unfold shiftedZ expInnerKernel
  rw [← (measurePreserving_joinHalfMeasurableEquiv (n := n) hL_even j₀).integral_comp']
  congr 1; ext p
  let σ := joinHalfMeasurableEquiv hL_even j₀ p
  let c₁ : {x : TorusSite d L // inHalf j₀ x} → Vec n := fun x => a' x.1
  let c₂ : {x : TorusSite d L // inHalf j₀ x} → Vec n := fun x => a' (reflectSite j₀ x.1)
  have hsplit := sum_torus_reflect_split hL_even hL4 j₀
    (fun x y => ‖((σ x : Vec n) - a' x) - ((σ y : Vec n) - a' y)‖ ^ 2)
    (fun x y => by rw [norm_sub_rev])
  change Real.exp (-(β / 2) * ∑ x : TorusSite d L, ∑ j : Fin d,
      ‖((σ x : Vec n) - a' x) -
        ((σ (x + torusUnitStep j) : Vec n) - a' (x + torusUnitStep j))‖ ^ 2) =
    halfFactor hL4 β j₀ c₁ p.1 * halfFactor hL4 β j₀ c₂ p.2 *
      Real.exp (β * ∑ idx : halfCrossSites j₀ × Fin n,
        halfVec hL4 j₀ c₁ p.1 idx * halfVec hL4 j₀ c₂ p.2 idx)
  rw [hsplit, ← Finset.sum_coe_sort (halfInternalEdges j₀),
      ← Finset.sum_coe_sort (halfInternalEdges j₀),
      ← Finset.sum_coe_sort (halfCrossSites j₀)]
  have h1 : ∑ e : halfInternalEdges j₀,
        ‖((σ e.1.1 : Vec n) - a' e.1.1) -
          ((σ (e.1.1 + torusUnitStep e.1.2) : Vec n) - a' (e.1.1 + torusUnitStep e.1.2))‖ ^ 2 =
      ∑ e : halfInternalEdges j₀,
        ‖((p.1 (intSrc e) : Vec n) - c₁ (intSrc e)) -
          ((p.1 (intDst e) : Vec n) - c₁ (intDst e))‖ ^ 2 := by
    refine Finset.sum_congr rfl fun e _ => ?_
    have hs : σ (intSrc e).1 = p.1 (intSrc e) := joinHalfMeasurableEquiv_apply_pos hL_even j₀ p _
    have hd : σ (intDst e).1 = p.1 (intDst e) := joinHalfMeasurableEquiv_apply_pos hL_even j₀ p _
    dsimp only [intSrc, intDst, c₁] at hs hd ⊢
    rw [hs, hd]
  have h2 : ∑ e : halfInternalEdges j₀,
        ‖((σ (reflectSite j₀ e.1.1) : Vec n) - a' (reflectSite j₀ e.1.1)) -
          ((σ (reflectSite j₀ (e.1.1 + torusUnitStep e.1.2)) : Vec n) -
            a' (reflectSite j₀ (e.1.1 + torusUnitStep e.1.2)))‖ ^ 2 =
      ∑ e : halfInternalEdges j₀,
        ‖((p.2 (intSrc e) : Vec n) - c₂ (intSrc e)) -
          ((p.2 (intDst e) : Vec n) - c₂ (intDst e))‖ ^ 2 := by
    refine Finset.sum_congr rfl fun e _ => ?_
    have hs : σ (reflectSite j₀ (intSrc e).1) = p.2 (intSrc e) :=
      joinHalfMeasurableEquiv_apply_reflect hL_even j₀ p _
    have hd : σ (reflectSite j₀ (intDst e).1) = p.2 (intDst e) :=
      joinHalfMeasurableEquiv_apply_reflect hL_even j₀ p _
    dsimp only [intSrc, intDst, c₂] at hs hd ⊢
    rw [hs, hd]
  have h3 : ∑ q : halfCrossSites j₀,
        ‖((σ q.1 : Vec n) - a' q.1) -
          ((σ (reflectSite j₀ q.1) : Vec n) - a' (reflectSite j₀ q.1))‖ ^ 2 =
      (∑ q : halfCrossSites j₀,
        ‖(p.1 (crossToHalf hL4 q) : Vec n) - c₁ (crossToHalf hL4 q)‖ ^ 2) -
      2 * (∑ idx : halfCrossSites j₀ × Fin n,
        halfVec hL4 j₀ c₁ p.1 idx * halfVec hL4 j₀ c₂ p.2 idx) +
      (∑ q : halfCrossSites j₀,
        ‖(p.2 (crossToHalf hL4 q) : Vec n) - c₂ (crossToHalf hL4 q)‖ ^ 2) := by
    have hq : ∀ q : halfCrossSites j₀,
        ‖((σ q.1 : Vec n) - a' q.1) -
          ((σ (reflectSite j₀ q.1) : Vec n) - a' (reflectSite j₀ q.1))‖ ^ 2 =
        ‖(p.1 (crossToHalf hL4 q) : Vec n) - c₁ (crossToHalf hL4 q)‖ ^ 2 -
          2 * (∑ i : Fin n, halfVec hL4 j₀ c₁ p.1 (q, i) * halfVec hL4 j₀ c₂ p.2 (q, i)) +
          ‖(p.2 (crossToHalf hL4 q) : Vec n) - c₂ (crossToHalf hL4 q)‖ ^ 2 := by
      intro q
      have hpos : σ (crossToHalf hL4 q).1 = p.1 (crossToHalf hL4 q) :=
        joinHalfMeasurableEquiv_apply_pos hL_even j₀ p _
      have href : σ (reflectSite j₀ (crossToHalf hL4 q).1) = p.2 (crossToHalf hL4 q) :=
        joinHalfMeasurableEquiv_apply_reflect hL_even j₀ p _
      dsimp only [crossToHalf, c₁, c₂, halfVec] at hpos href ⊢
      rw [hpos, href, norm_sub_sq_real, vec_inner_eq_sum]
    simp_rw [hq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Fintype.sum_prod_type]
  rw [h1, h2, h3]
  unfold halfFactor
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

private lemma shiftedZ_sq_le_reflect {d n L : ℕ} [NeZero L] [NeZero n]
    (hL_even : Even L) (hL4 : 4 ≤ L) {β : ℝ} (hβ : 0 ≤ β) (j₀ : Fin d)
    (a : TorusSite d L → Vec n) :
    (shiftedZ β a) ^ 2 ≤ shiftedZ β (reflectPlus j₀ a) * shiftedZ β (reflectMinus j₀ a) := by
  let bpos : {x : TorusSite d L // inHalf j₀ x} → Vec n := fun x => a x.1
  let bneg : {x : TorusSite d L // inHalf j₀ x} → Vec n := fun x => a (reflectSite j₀ x.1)
  have hplus₁ : (fun x : {x : TorusSite d L // inHalf j₀ x} => reflectPlus j₀ a x.1) = bpos := by
    ext x; simp [reflectPlus, if_pos x.2, bpos]
  have hplus₂ : (fun x : {x : TorusSite d L // inHalf j₀ x} =>
      reflectPlus j₀ a (reflectSite j₀ x.1)) = bpos := by
    ext x
    have hnx : ¬ inHalf j₀ (reflectSite j₀ x.1) :=
      fun h => ((inHalf_reflectSite_iff hL_even j₀ x.1).mp h) x.2
    simp [reflectPlus, if_neg hnx, reflectSite_involutive, bpos]
  have hminus₁ : (fun x : {x : TorusSite d L // inHalf j₀ x} => reflectMinus j₀ a x.1) = bneg := by
    ext x; simp [reflectMinus, if_pos x.2, bneg]
  have hminus₂ : (fun x : {x : TorusSite d L // inHalf j₀ x} =>
      reflectMinus j₀ a (reflectSite j₀ x.1)) = bneg := by
    ext x
    have hnx : ¬ inHalf j₀ (reflectSite j₀ x.1) :=
      fun h => ((inHalf_reflectSite_iff hL_even j₀ x.1).mp h) x.2
    simp [reflectMinus, if_neg hnx, bneg]
  rw [shiftedZ_eq_expInnerKernel hL_even hL4 β j₀ a,
      shiftedZ_eq_expInnerKernel hL_even hL4 β j₀ (reflectPlus j₀ a),
      shiftedZ_eq_expInnerKernel hL_even hL4 β j₀ (reflectMinus j₀ a),
      hplus₁, hplus₂, hminus₁, hminus₂]
  refine exp_inner_kernel_sq_le _ hβ
    (halfFactor hL4 β j₀ bpos) (halfVec hL4 j₀ bpos)
    (halfFactor hL4 β j₀ bneg) (halfVec hL4 j₀ bneg) ?_ ?_ ?_ ?_
  · unfold halfFactor; fun_prop
  · unfold halfFactor; fun_prop
  · intro idx; unfold halfVec; fun_prop
  · intro idx; unfold halfVec; fun_prop

/-! ### Private Helpers: Coercivity, Compactness, and Global Maximum at `a = 0` -/

private lemma norm_add_nsmul_step_sub_le {d n L : ℕ}
    (a : TorusSite d L → Vec n) {C : ℝ}
    (hstep : ∀ (y : TorusSite d L) (j : Fin d), ‖a y - a (y + torusUnitStep j)‖ ≤ C)
    (y : TorusSite d L) (j : Fin d) :
    ∀ m : ℕ, ‖a (y + m • torusUnitStep j) - a y‖ ≤ (m : ℝ) * C
  | 0 => by simp
  | m + 1 => by
    have h1 : y + (m + 1) • torusUnitStep j = (y + m • torusUnitStep j) + torusUnitStep j := by
      rw [add_nsmul, one_nsmul, ← add_assoc]
    rw [h1]
    have htri : ‖a ((y + m • torusUnitStep j) + torusUnitStep j) - a y‖ ≤
        ‖a ((y + m • torusUnitStep j) + torusUnitStep j) - a (y + m • torusUnitStep j)‖ +
          ‖a (y + m • torusUnitStep j) - a y‖ := by
      have hsub : a ((y + m • torusUnitStep j) + torusUnitStep j) - a y =
          (a ((y + m • torusUnitStep j) + torusUnitStep j) - a (y + m • torusUnitStep j)) +
            (a (y + m • torusUnitStep j) - a y) := by abel
      rw [hsub]
      exact norm_add_le _ _
    calc ‖a ((y + m • torusUnitStep j) + torusUnitStep j) - a y‖
      _ ≤ ‖a ((y + m • torusUnitStep j) + torusUnitStep j) - a (y + m • torusUnitStep j)‖ +
          ‖a (y + m • torusUnitStep j) - a y‖ := htri
      _ ≤ C + (m : ℝ) * C := by
          gcongr
          · rw [norm_sub_rev]; exact hstep _ _
          · exact norm_add_nsmul_step_sub_le a hstep y j m
      _ = ((m + 1 : ℕ) : ℝ) * C := by push_cast; ring

private lemma update_eq_add_val_nsmul {d L : ℕ} [NeZero L]
    (y : TorusSite d L) (j : Fin d) (z : ZMod L) :
    Function.update y j z = y + (z - y j).val • torusUnitStep j := by
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, torusUnitStep]
  by_cases hij : i = j
  · subst hij
    simp [Function.update_self, nsmul_eq_mul, ZMod.natCast_zmod_val]
  · simp [Function.update_of_ne hij, hij]

private def prefixSite {d L : ℕ} (x : TorusSite d L) (k : ℕ) : TorusSite d L :=
  fun i => if i.1 < k then x i else 0

private lemma norm_sub_zero_le_of_step_le {d n L : ℕ} [NeZero L]
    (a : TorusSite d L → Vec n) {C : ℝ} (hC : 0 ≤ C)
    (hstep : ∀ (y : TorusSite d L) (j : Fin d), ‖a y - a (y + torusUnitStep j)‖ ≤ C)
    (x : TorusSite d L) :
    ‖a x - a 0‖ ≤ (d : ℝ) * (L : ℝ) * C := by
  have hupd : ∀ (y : TorusSite d L) (j : Fin d) (z : ZMod L),
      ‖a (Function.update y j z) - a y‖ ≤ (L : ℝ) * C := by
    intro y j z
    rw [update_eq_add_val_nsmul]
    calc ‖a (y + (z - y j).val • torusUnitStep j) - a y‖
      _ ≤ ((z - y j).val : ℝ) * C := norm_add_nsmul_step_sub_le a hstep y j _
      _ ≤ (L : ℝ) * C := by
          gcongr
          exact_mod_cast (z - y j).val_lt.le
  have hpref : ∀ k : ℕ, k ≤ d → ‖a (prefixSite x k) - a 0‖ ≤ (k : ℝ) * ((L : ℝ) * C) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : prefixSite x 0 = 0 := by ext i; simp [prefixSite]
      simp [h0]
    | succ k ih =>
      intro hk1
      have hk : k < d := Nat.lt_of_succ_le hk1
      have hsucc : prefixSite x (k + 1) =
          Function.update (prefixSite x k) ⟨k, hk⟩ (x ⟨k, hk⟩) := by
        ext i
        by_cases hi : i = ⟨k, hk⟩
        · subst hi; simp [prefixSite]
        · have hne : i.1 ≠ k := fun h => hi (Fin.ext h)
          have hiff : (i.1 < k + 1) ↔ (i.1 < k) := by omega
          simp [prefixSite, Function.update_of_ne hi, hiff]
      rw [hsucc]
      have htri : ‖a (Function.update (prefixSite x k) ⟨k, hk⟩ (x ⟨k, hk⟩)) - a 0‖ ≤
          ‖a (Function.update (prefixSite x k) ⟨k, hk⟩ (x ⟨k, hk⟩)) - a (prefixSite x k)‖ +
            ‖a (prefixSite x k) - a 0‖ := by
        simpa only [sub_add_sub_cancel] using
          norm_add_le
            (a (Function.update (prefixSite x k) ⟨k, hk⟩ (x ⟨k, hk⟩)) - a (prefixSite x k))
            (a (prefixSite x k) - a 0)
      calc ‖a (Function.update (prefixSite x k) ⟨k, hk⟩ (x ⟨k, hk⟩)) - a 0‖
        _ ≤ (L : ℝ) * C + (k : ℝ) * ((L : ℝ) * C) :=
            htri.trans (add_le_add (hupd _ _ _) (ih hk.le))
        _ = ((k + 1 : ℕ) : ℝ) * ((L : ℝ) * C) := by push_cast; ring
  have hd_eq : prefixSite x d = x := by ext i; simp [prefixSite, i.2]
  simpa only [hd_eq, mul_assoc] using hpref d le_rfl

private lemma exists_global_max_shiftedZ {d n L : ℕ} [NeZero L] [NeZero n]
    {β : ℝ} (hβ : 0 < β) :
    ∃ a₀ : TorusSite d L → Vec n, ∀ b : TorusSite d L → Vec n, shiftedZ β b ≤ shiftedZ β a₀ := by
  let z₀ : ℝ := shiftedZ (d := d) (n := n) (L := L) β 0
  have hz₀ : 0 < z₀ := shiftedZ_zero_pos β
  let C : ℝ := 3 + 4 / (β * z₀)
  have hC_gt3 : 3 < C := by
    dsimp only [C]
    linarith [div_pos (by norm_num : (0 : ℝ) < 4) (mul_pos hβ hz₀)]
  let R : ℝ := (d : ℝ) * (L : ℝ) * C
  have hR_nonneg : 0 ≤ R := by dsimp only [R]; positivity
  let K : Set (TorusSite d L → Vec n) :=
    Set.pi Set.univ (fun _ : TorusSite d L => Metric.closedBall (0 : Vec n) R)
  have hK_comp : IsCompact K := isCompact_univ_pi fun _ => isCompact_closedBall 0 R
  have h0_mem : (0 : TorusSite d L → Vec n) ∈ K := by
    intro x _; simp [Metric.mem_closedBall, hR_nonneg]
  obtain ⟨a₀, _, ha₀_max⟩ :=
    hK_comp.exists_isMaxOn ⟨0, h0_mem⟩ (continuous_shiftedZ hβ.le).continuousOn
  refine ⟨a₀, fun b => ?_⟩
  let b' : TorusSite d L → Vec n := fun x => b x - b 0
  have hb'_eq : shiftedZ β b' = shiftedZ β b := shiftedZ_sub_const β b (b 0)
  rw [← hb'_eq]
  by_cases hb'_mem : b' ∈ K
  · exact isMaxOn_iff.mp ha₀_max b' hb'_mem
  · have hnot_step : ¬ ∀ (y : TorusSite d L) (j : Fin d),
        ‖b' y - b' (y + torusUnitStep j)‖ ≤ C := by
      intro hstep
      apply hb'_mem
      intro x _
      rw [Metric.mem_closedBall, dist_zero_right]
      have h0 : b' 0 = 0 := sub_self (b 0)
      simpa only [h0, sub_zero] using norm_sub_zero_le_of_step_le b' (by linarith) hstep x
    push_neg at hnot_step
    rcases hnot_step with ⟨y₀, j₀, hyj⟩
    have hpoint : ∀ σ : TorusSite d L → Spin n,
        Real.exp (-(β / 2) * ∑ x : TorusSite d L, ∑ j : Fin d,
          ‖((σ x : Vec n) - b' x) -
            ((σ (x + torusUnitStep j) : Vec n) - b' (x + torusUnitStep j))‖ ^ 2) ≤
        Real.exp (-(2 / z₀)) := by
      intro σ
      let u : Vec n := (σ y₀ : Vec n) - (σ (y₀ + torusUnitStep j₀) : Vec n)
      let w : Vec n := b' y₀ - b' (y₀ + torusUnitStep j₀)
      have hu : ‖u‖ ≤ 2 := by
        calc ‖(σ y₀ : Vec n) - (σ (y₀ + torusUnitStep j₀) : Vec n)‖
          _ ≤ ‖(σ y₀ : Vec n)‖ + ‖(σ (y₀ + torusUnitStep j₀) : Vec n)‖ := norm_sub_le _ _
          _ = 2 := by rw [spin_coe_norm, spin_coe_norm]; norm_num
      have hdiff : ((σ y₀ : Vec n) - b' y₀) -
          ((σ (y₀ + torusUnitStep j₀) : Vec n) - b' (y₀ + torusUnitStep j₀)) = u - w := by
        dsimp only [u, w]; abel
      have hw_tri : ‖w‖ ≤ ‖u‖ + ‖u - w‖ := by
        simpa only [sub_sub_cancel] using norm_sub_le u (u - w)
      have hC2_le : C - 2 ≤ ‖u - w‖ := by linarith
      have hsq : (C - 2) ^ 2 ≤
          ‖((σ y₀ : Vec n) - b' y₀) -
            ((σ (y₀ + torusUnitStep j₀) : Vec n) - b' (y₀ + torusUnitStep j₀))‖ ^ 2 := by
        rw [hdiff]
        nlinarith [norm_nonneg (u - w)]
      have hsum_ge : (C - 2) ^ 2 ≤ ∑ x : TorusSite d L, ∑ j : Fin d,
          ‖((σ x : Vec n) - b' x) -
            ((σ (x + torusUnitStep j) : Vec n) - b' (x + torusUnitStep j))‖ ^ 2 := by
        refine hsq.trans ?_
        have hinner :
            ‖((σ y₀ : Vec n) - b' y₀) -
              ((σ (y₀ + torusUnitStep j₀) : Vec n) - b' (y₀ + torusUnitStep j₀))‖ ^ 2 ≤
            ∑ j : Fin d,
              ‖((σ y₀ : Vec n) - b' y₀) -
                ((σ (y₀ + torusUnitStep j) : Vec n) - b' (y₀ + torusUnitStep j))‖ ^ 2 :=
          Finset.single_le_sum (f := fun j : Fin d =>
              ‖((σ y₀ : Vec n) - b' y₀) -
                ((σ (y₀ + torusUnitStep j) : Vec n) - b' (y₀ + torusUnitStep j))‖ ^ 2)
            (fun j _ => sq_nonneg _) (Finset.mem_univ j₀)
        exact hinner.trans (Finset.single_le_sum
          (f := fun x : TorusSite d L => ∑ j : Fin d,
            ‖((σ x : Vec n) - b' x) -
              ((σ (x + torusUnitStep j) : Vec n) - b' (x + torusUnitStep j))‖ ^ 2)
          (fun x _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ y₀))
      have hA : 4 / (β * z₀) ≤ (C - 2) ^ 2 := by
        have hEq : C - 2 = 1 + 4 / (β * z₀) := by dsimp only [C]; ring
        rw [hEq]
        have hpos : 0 ≤ 4 / (β * z₀) := by positivity
        nlinarith [sq_nonneg (4 / (β * z₀))]
      have hβA : 2 / z₀ ≤ (β / 2) * (C - 2) ^ 2 := by
        have hcancel : (β / 2) * (4 / (β * z₀)) = 2 / z₀ := by
          rw [div_eq_mul_inv 4, mul_inv]
          calc (β / 2) * (4 * (β⁻¹ * z₀⁻¹)) = (β * β⁻¹) * (2 * z₀⁻¹) := by ring
            _ = 1 * (2 * z₀⁻¹) := by rw [mul_inv_cancel₀ hβ.ne']
            _ = 2 / z₀ := by rw [one_mul, ← div_eq_mul_inv]
        calc 2 / z₀ = (β / 2) * (4 / (β * z₀)) := hcancel.symm
          _ ≤ (β / 2) * (C - 2) ^ 2 := mul_le_mul_of_nonneg_left hA (by positivity)
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hint_le : shiftedZ β b' ≤ Real.exp (-(2 / z₀)) := by
      unfold shiftedZ
      let μ₀ : Measure (TorusSite d L → Spin n) := Measure.pi (fun _ : TorusSite d L => uniformSpin n)
      have hmono := integral_mono (μ := μ₀)
        (integrable_of_continuous_spinPi (by fun_prop)) (integrable_const _) hpoint
      simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using hmono
    have hexp_lt : Real.exp (-(2 / z₀)) < z₀ := by
      have hquad := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ 2 / z₀)
      have h1 : 1 + 2 / z₀ ≤ Real.exp (2 / z₀) := by nlinarith [sq_nonneg (2 / z₀)]
      have hprod1 : Real.exp (-(2 / z₀)) * Real.exp (2 / z₀) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hprod2 : z₀ + 2 ≤ z₀ * Real.exp (2 / z₀) := by
        calc z₀ + 2 = z₀ * (1 + 2 / z₀) := by
              rw [mul_add, mul_one, mul_div_cancel₀ 2 hz₀.ne']
          _ ≤ z₀ * Real.exp (2 / z₀) := mul_le_mul_of_nonneg_left h1 hz₀.le
      have hmul_lt : Real.exp (-(2 / z₀)) * Real.exp (2 / z₀) < z₀ * Real.exp (2 / z₀) := by
        linarith
      exact lt_of_mul_lt_mul_right hmul_lt (Real.exp_nonneg (2 / z₀))
    have hz₀_le_a₀ : z₀ ≤ shiftedZ β a₀ := isMaxOn_iff.mp ha₀_max 0 h0_mem
    linarith

private lemma shiftedZ_le_zero {d n L : ℕ} [NeZero L] [NeZero n]
    (hL_even : Even L) (hL4 : 4 ≤ L) {β : ℝ} (hβ : 0 < β)
    (a : TorusSite d L → Vec n) :
    shiftedZ β a ≤ shiftedZ β (0 : TorusSite d L → Vec n) := by
  obtain ⟨a₀, ha₀⟩ := exists_global_max_shiftedZ (d := d) (n := n) (L := L) hβ
  let S : Finset ℕ :=
    (Finset.range (Fintype.card (TorusSite d L) * d + 1)).filter
      (fun m => ∃ b : TorusSite d L → Vec n,
        (∀ c : TorusSite d L → Vec n, shiftedZ β c ≤ shiftedZ β b) ∧ agreeCount b = m)
  have ha₀_S : agreeCount a₀ ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (agreeCount_le_card a₀), a₀, ha₀, rfl⟩
  have hS_ne : S.Nonempty := ⟨agreeCount a₀, ha₀_S⟩
  have hmax_mem : S.max' hS_ne ∈ S := Finset.max'_mem S hS_ne
  rcases (Finset.mem_filter.mp hmax_mem).2 with ⟨amax, hamax_Z, hamax_ag⟩
  have hmax_ag : ∀ b : TorusSite d L → Vec n,
      (∀ c : TorusSite d L → Vec n, shiftedZ β c ≤ shiftedZ β b) →
      agreeCount b ≤ agreeCount amax := by
    intro b hb
    rw [hamax_ag]
    refine S.le_max' (agreeCount b) ?_
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (agreeCount_le_card b), b, hb, rfl⟩
  have hconst_step : ∀ (x : TorusSite d L) (j₀ : Fin d),
      amax (x + torusUnitStep j₀) = amax x := by
    intro x j₀
    let v : TorusSite d L := x + torusUnitStep j₀
    let av : TorusSite d L → Vec n := fun y => amax (y + v)
    have hav_Z_eq : shiftedZ β av = shiftedZ β amax := shiftedZ_shift β amax v
    have hav_max : ∀ c : TorusSite d L → Vec n, shiftedZ β c ≤ shiftedZ β av :=
      fun c => by rw [hav_Z_eq]; exact hamax_Z c
    have hav_pos : 0 < shiftedZ β av := (shiftedZ_zero_pos β).trans_le (hav_max 0)
    have hsq := shiftedZ_sq_le_reflect hL_even hL4 hβ.le j₀ av
    have hp_le : shiftedZ β (reflectPlus j₀ av) ≤ shiftedZ β av := hav_max _
    have hm_le : shiftedZ β (reflectMinus j₀ av) ≤ shiftedZ β av := hav_max _
    have hp_nn : 0 ≤ shiftedZ β (reflectPlus j₀ av) := shiftedZ_nonneg β _
    have hm_nn : 0 ≤ shiftedZ β (reflectMinus j₀ av) := shiftedZ_nonneg β _
    have hp_eq : shiftedZ β (reflectPlus j₀ av) = shiftedZ β av := by nlinarith
    have hm_eq : shiftedZ β (reflectMinus j₀ av) = shiftedZ β av := by nlinarith
    have hp_max : ∀ c : TorusSite d L → Vec n, shiftedZ β c ≤ shiftedZ β (reflectPlus j₀ av) :=
      fun c => by rw [hp_eq]; exact hav_max c
    have hm_max : ∀ c : TorusSite d L → Vec n, shiftedZ β c ≤ shiftedZ β (reflectMinus j₀ av) :=
      fun c => by rw [hm_eq]; exact hav_max c
    have hav_ag : agreeCount av = agreeCount amax := agreeCount_shift amax v
    have hp_ag : agreeCount (reflectPlus j₀ av) ≤ agreeCount av := by
      rw [hav_ag]; exact hmax_ag _ hp_max
    have hm_ag : agreeCount (reflectMinus j₀ av) ≤ agreeCount av := by
      rw [hav_ag]; exact hmax_ag _ hm_max
    have h0 := agree_zero_of_reflect_le hL_even hL4 j₀ av hp_ag hm_ag
    have h0_lhs : av 0 = amax (x + torusUnitStep j₀) := by simp [av, v]
    have h0_rhs : av (-torusUnitStep j₀) = amax x := by
      dsimp only [av, v]
      congr 1
      abel
    rwa [h0_lhs, h0_rhs] at h0
  have hamax_eq_zero : shiftedZ β amax = shiftedZ β (0 : TorusSite d L → Vec n) := by
    unfold shiftedZ
    congr 1; ext σ; congr 2
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
    congr 2
    simp only [hconst_step x j, Pi.zero_apply, sub_zero]
    abel
  exact (hamax_Z a).trans_eq hamax_eq_zero

/-! ### Private Helpers: Second-Order Expansion and Gaussian Domination -/

private lemma one_add_sq_div_two_le_avg_exp (y : ℝ) :
    1 + y ^ 2 / 2 ≤ (Real.exp y + Real.exp (-y)) / 2 := by
  rw [← Real.cosh_eq]
  have h := sum_le_hasSum (Finset.range 2)
    (fun k _ => by rw [pow_mul]; positivity) (Real.hasSum_cosh y)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  norm_num at h
  linarith

private lemma shiftedZ_line_eq {d n L : ℕ} [NeZero L] [NeZero n] (hL4 : 4 ≤ L)
    (β : ℝ) (u : Spin n) (f : TorusSite d L → ℝ) (t : ℝ) :
    shiftedZ β (fun x => (t * f x) • (u : Vec n)) =
      Real.exp (-(β * ((Fintype.card (TorusSite d L) : ℝ) * (d : ℝ))) -
          (t ^ 2 * β / 2) * (∑ x : TorusSite d L, f x * torusNegLaplacian f x)) *
        ∫ σ, Real.exp (torusEnergy β σ +
          t * β * (∑ x : TorusSite d L, spinDot u (σ x) * torusNegLaplacian f x))
          ∂(Measure.pi (fun _ : TorusSite d L => uniformSpin n)) := by
  unfold shiftedZ
  rw [← integral_const_mul]
  congr 1; ext σ
  rw [← Real.exp_add]
  congr 1
  have hedge : ∀ (x : TorusSite d L) (j : Fin d),
      ‖((σ x : Vec n) - (t * f x) • (u : Vec n)) -
        ((σ (x + torusUnitStep j) : Vec n) - (t * f (x + torusUnitStep j)) • (u : Vec n))‖ ^ 2 =
      2 - 2 * spinDot (σ x) (σ (x + torusUnitStep j)) -
        2 * t * ((f x - f (x + torusUnitStep j)) *
          (spinDot u (σ x) - spinDot u (σ (x + torusUnitStep j)))) +
        t ^ 2 * (f x - f (x + torusUnitStep j)) ^ 2 := by
    intro x j
    have hvec : ((σ x : Vec n) - (t * f x) • (u : Vec n)) -
        ((σ (x + torusUnitStep j) : Vec n) - (t * f (x + torusUnitStep j)) • (u : Vec n)) =
        ((σ x : Vec n) - (σ (x + torusUnitStep j) : Vec n)) -
          (t * (f x - f (x + torusUnitStep j))) • (u : Vec n) := by
      rw [mul_sub, sub_smul]; abel
    rw [hvec, norm_sub_sq_real, norm_sub_sq_real, spin_coe_norm (σ x),
      spin_coe_norm (σ (x + torusUnitStep j)), real_inner_smul_right, inner_sub_left,
      real_inner_comm (u : Vec n) (σ x : Vec n),
      real_inner_comm (u : Vec n) (σ (x + torusUnitStep j) : Vec n),
      norm_smul, spin_coe_norm u, mul_one, Real.norm_eq_abs, sq_abs]
    dsimp only [spinDot]
    ring
  simp_rw [hedge, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hconst : ∑ _x : TorusSite d L, ∑ _j : Fin d, (2 : ℝ) =
      2 * ((Fintype.card (TorusSite d L) : ℝ) * (d : ℝ)) := by
    simp; ring
  have henergy : torusEnergy β σ =
      β * ∑ x : TorusSite d L, ∑ j : Fin d, spinDot (σ x) (σ (x + torusUnitStep j)) := by
    unfold torusEnergy
    rw [sum_torusEdges hL4 (fun x y => spinDot (σ x) (σ y)) (fun x y => spinDot_symm _ _)]
  have hibp_X := sum_diff_mul_diff_eq_negLaplacian f (fun x => spinDot u (σ x))
  have hibp_Q : ∑ x : TorusSite d L, ∑ j : Fin d, (f x - f (x + torusUnitStep j)) ^ 2 =
      ∑ x : TorusSite d L, f x * torusNegLaplacian f x := by
    simpa only [sq] using sum_diff_mul_diff_eq_negLaplacian f f
  rw [hconst, henergy, hibp_X, hibp_Q]
  ring

private lemma integral_exp_torusSpinLaw_le {d n L : ℕ} [NeZero L] [NeZero n]
    (hL_even : Even L) (hL4 : 4 ≤ L) {β : ℝ} (hβ : 0 < β)
    (u : Spin n) (f : TorusSite d L → ℝ) (t : ℝ) :
    ∫ σ, Real.exp (t * β * (∑ x : TorusSite d L, spinDot u (σ x) * torusNegLaplacian f x))
        ∂(torusSpinLaw d n L β) ≤
      Real.exp ((t ^ 2 * β / 2) * (∑ x : TorusSite d L, f x * torusNegLaplacian f x)) := by
  let μ₀ := Measure.pi (fun _ : TorusSite d L => uniformSpin n)
  let X (σ : TorusSite d L → Spin n) : ℝ :=
    ∑ x : TorusSite d L, spinDot u (σ x) * torusNegLaplacian f x
  let Q : ℝ := ∑ x : TorusSite d L, f x * torusNegLaplacian f x
  let C₀ : ℝ := β * ((Fintype.card (TorusSite d L) : ℝ) * (d : ℝ))
  have hle := shiftedZ_le_zero hL_even hL4 hβ (fun x => (t * f x) • (u : Vec n))
  have h0 : (fun x : TorusSite d L => ((0 : ℝ) * f x) • (u : Vec n)) = 0 := by
    ext x; simp
  have ht_eq := shiftedZ_line_eq hL4 β u f t
  have h0_eq := shiftedZ_line_eq hL4 β u f 0
  rw [h0] at h0_eq
  rw [ht_eq, h0_eq] at hle
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div,
    sub_zero, add_zero] at hle
  change Real.exp (-C₀ - (t ^ 2 * β / 2) * Q) *
      (∫ σ, Real.exp (torusEnergy β σ + t * β * X σ) ∂μ₀) ≤
    Real.exp (-C₀) * (∫ σ, Real.exp (torusEnergy β σ) ∂μ₀) at hle
  have hZ₀_pos : 0 < ∫ σ, Real.exp (torusEnergy β σ) ∂μ₀ :=
    integral_exp_pos (integrable_of_continuous_spinPi (by fun_prop))
  unfold torusSpinLaw
  rw [integral_exp_tilted (torusEnergy β) (fun σ => t * β * X σ)]
  change (∫ σ, Real.exp (torusEnergy β σ + t * β * X σ) ∂μ₀) /
      (∫ σ, Real.exp (torusEnergy β σ) ∂μ₀) ≤
    Real.exp ((t ^ 2 * β / 2) * Q)
  rw [div_le_iff₀ hZ₀_pos]
  have hexp_split : Real.exp (-C₀) =
      Real.exp (-C₀ - (t ^ 2 * β / 2) * Q) * Real.exp ((t ^ 2 * β / 2) * Q) := by
    rw [← Real.exp_add]; ring_nf
  rw [hexp_split, mul_assoc] at hle
  exact le_of_mul_le_mul_left hle (Real.exp_pos _)

/-- **Gaussian domination inequality on an even torus `(ℤ/Lℤ)^d`** (Section 2):
for `Even L`, `4 ≤ L`, `0 < β`, `n ≥ 1`, any scalar `f : TorusSite d L → ℝ` and unit `u : Spin n`,
`β * ∫ σ, (∑_x (u · σ_x) * (-Δ_T f)_x)^2 ∂(torusSpinLaw d n L β) ≤ ∑_x f_x * (-Δ_T f)_x`. -/
theorem torus_gaussian_domination (d n L : ℕ) [NeZero L] [NeZero n]
    (hL_even : Even L) (hL4 : 4 ≤ L) (β : ℝ) (hβ : 0 < β)
    (u : Spin n) (f : TorusSite d L → ℝ) :
    β * ∫ σ, (∑ x : TorusSite d L, spinDot u (σ x) * torusNegLaplacian f x) ^ 2
        ∂(torusSpinLaw d n L β) ≤
      ∑ x : TorusSite d L, f x * torusNegLaplacian f x := by
  set ν := torusSpinLaw d n L β
  let X (σ : TorusSite d L → Spin n) : ℝ :=
    ∑ x : TorusSite d L, spinDot u (σ x) * torusNegLaplacian f x
  set Q : ℝ := ∑ x : TorusSite d L, f x * torusNegLaplacian f x
  change β * ∫ σ, (X σ) ^ 2 ∂ν ≤ Q
  have hslope_bound : ∀ᶠ s : ℝ in 𝓝[>] 0,
      β ^ 2 * (∫ σ, (X σ) ^ 2 ∂ν) ≤ s⁻¹ * (Real.exp (s * (β * Q)) - 1) := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    let t : ℝ := Real.sqrt (2 * s)
    have ht_sq : t ^ 2 / 2 = s := by
      dsimp only [t]
      rw [Real.sq_sqrt (by positivity)]
      ring
    have hpos_t : ∫ σ, Real.exp (t * β * X σ) ∂ν ≤ Real.exp ((t ^ 2 * β / 2) * Q) :=
      integral_exp_torusSpinLaw_le hL_even hL4 hβ u f t
    have hneg_t : ∫ σ, Real.exp ((-t) * β * X σ) ∂ν ≤ Real.exp (((-t) ^ 2 * β / 2) * Q) :=
      integral_exp_torusSpinLaw_le hL_even hL4 hβ u f (-t)
    rw [neg_sq] at hneg_t
    have hpoint : ∀ σ : TorusSite d L → Spin n,
        1 + s * (β ^ 2 * (X σ) ^ 2) ≤
          (Real.exp (t * β * X σ) + Real.exp ((-t) * β * X σ)) / 2 := by
      intro σ
      have h1 := one_add_sq_div_two_le_avg_exp (t * β * X σ)
      have hlhs : 1 + (t * β * X σ) ^ 2 / 2 = 1 + s * (β ^ 2 * (X σ) ^ 2) := by
        calc 1 + (t * β * X σ) ^ 2 / 2 = 1 + (t ^ 2 / 2) * (β ^ 2 * (X σ) ^ 2) := by ring
          _ = 1 + s * (β ^ 2 * (X σ) ^ 2) := by rw [ht_sq]
      have hrhs : -(t * β * X σ) = (-t) * β * X σ := by ring
      rwa [hlhs, hrhs] at h1
    have hint_lhs : ∫ σ, (1 + s * (β ^ 2 * (X σ) ^ 2)) ∂ν =
        1 + s * (β ^ 2 * ∫ σ, (X σ) ^ 2 ∂ν) := by
      rw [integral_add (integrable_const (μ := ν) (1 : ℝ))
            (integrable_of_continuous_spinPi (by dsimp only [X]; fun_prop)),
          integral_const, probReal_univ, smul_eq_mul, one_mul,
          integral_const_mul, integral_const_mul]
    have hint_rhs : ∫ σ, ((Real.exp (t * β * X σ) + Real.exp ((-t) * β * X σ)) / 2) ∂ν ≤
        Real.exp (s * (β * Q)) := by
      have hdiv : (fun σ => (Real.exp (t * β * X σ) + Real.exp ((-t) * β * X σ)) / 2) =
          fun σ => (2 : ℝ)⁻¹ * (Real.exp (t * β * X σ) + Real.exp ((-t) * β * X σ)) := by
        ext σ; ring
      rw [hdiv, integral_const_mul,
          integral_add (integrable_of_continuous_spinPi (by dsimp only [X]; fun_prop))
            (integrable_of_continuous_spinPi (by dsimp only [X]; fun_prop))]
      have heq : (t ^ 2 * β / 2) * Q = s * (β * Q) := by
        calc (t ^ 2 * β / 2) * Q = (t ^ 2 / 2) * (β * Q) := by ring
          _ = s * (β * Q) := by rw [ht_sq]
      rw [heq] at hpos_t hneg_t
      linarith
    have hmono := integral_mono
      (integrable_of_continuous_spinPi (μ := ν) (by dsimp only [X]; fun_prop))
      (integrable_of_continuous_spinPi (μ := ν) (by dsimp only [X]; fun_prop)) hpoint
    rw [hint_lhs] at hmono
    have combined : 1 + s * (β ^ 2 * ∫ σ, (X σ) ^ 2 ∂ν) ≤ Real.exp (s * (β * Q)) :=
      hmono.trans hint_rhs
    calc β ^ 2 * ∫ σ, (X σ) ^ 2 ∂ν
      _ = s⁻¹ * (s * (β ^ 2 * ∫ σ, (X σ) ^ 2 ∂ν)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
      _ ≤ s⁻¹ * (Real.exp (s * (β * Q)) - 1) := by
          gcongr; linarith
  have hderiv : HasDerivAt (fun s : ℝ => Real.exp (s * (β * Q))) (β * Q) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (β * Q)).exp
  have htend : Tendsto (fun s : ℝ => s⁻¹ * (Real.exp (s * (β * Q)) - 1))
      (𝓝[>] 0) (𝓝 (β * Q)) := by
    simpa only [zero_add, zero_mul, Real.exp_zero, smul_eq_mul] using
      hderiv.tendsto_slope_zero_right
  have hβ2 : β ^ 2 * (∫ σ, (X σ) ^ 2 ∂ν) ≤ β * Q := ge_of_tendsto htend hslope_bound
  have hmul : β * (β * ∫ σ, (X σ) ^ 2 ∂ν) ≤ β * Q := by
    simpa only [sq, mul_assoc] using hβ2
  exact le_of_mul_le_mul_left hmul hβ

/-! ### Private Helpers: Fourier Eigenfunctions and Equation (2.1) -/

private def basisSpin {n : ℕ} (a : Fin n) : Spin n :=
  ⟨EuclideanSpace.single a (1 : ℝ), by simp⟩

private lemma spinDot_basisSpin {n : ℕ} (a : Fin n) (s : Spin n) :
    spinDot (basisSpin a) s = s.1 a := by
  simp [spinDot, basisSpin, EuclideanSpace.inner_single_left]

private lemma torusLaplacianEig_pos {d L : ℕ} [NeZero L]
    {k : TorusSite d L} (hk : k ≠ 0) :
    0 < torusLaplacianEig k := by
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin d, k j₀ ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hk (funext hall)
  have hval_ne : (k j₀).val ≠ 0 := fun h => hj₀ ((ZMod.val_eq_zero (k j₀)).mp h)
  have hval_pos : 0 < ((k j₀).val : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hval_ne)
  have hval_lt : ((k j₀).val : ℝ) < (L : ℝ) := Nat.cast_lt.mpr (k j₀).val_lt
  have hL_pos : 0 < (L : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne L))
  have hθ_pos : 0 < torusMomentumAngle k j₀ := by
    unfold torusMomentumAngle
    positivity
  have hθ_lt : torusMomentumAngle k j₀ < 2 * Real.pi := by
    unfold torusMomentumAngle
    rw [div_lt_iff₀ hL_pos]
    nlinarith [Real.pi_pos]
  have hcos_ne : Real.cos (torusMomentumAngle k j₀) ≠ 1 := by
    intro hcos
    rw [Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) hθ_lt] at hcos
    exact hθ_pos.ne' hcos
  have hcos_lt : Real.cos (torusMomentumAngle k j₀) < 1 :=
    lt_of_le_of_ne (Real.cos_le_one _) hcos_ne
  have hterm_pos : 0 < 1 - Real.cos (torusMomentumAngle k j₀) := sub_pos.mpr hcos_lt
  have hsum_pos : 0 < ∑ j : Fin d, (1 - Real.cos (torusMomentumAngle k j)) :=
    lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum
        (fun j _ => sub_nonneg.mpr (Real.cos_le_one _))
        (Finset.mem_univ j₀))
  unfold torusLaplacianEig
  linarith

private def torusPhase {d L : ℕ} (k x : TorusSite d L) : ℝ :=
  ∑ j : Fin d, torusMomentumAngle k j * ((x j).val : ℝ)

private lemma torusPhase_add_unitStep {d L : ℕ} [NeZero L]
    (k x : TorusSite d L) (j₀ : Fin d) :
    ∃ m : ℤ,
      torusPhase k (x + torusUnitStep j₀) =
        (torusPhase k x + torusMomentumAngle k j₀) + (m : ℝ) * (2 * Real.pi) := by
  have hdiff : torusPhase k (x + torusUnitStep j₀) - torusPhase k x =
      torusMomentumAngle k j₀ * ((((x j₀ + 1).val : ℝ)) - ((x j₀).val : ℝ)) := by
    unfold torusPhase
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j₀]
    · simp [torusUnitStep, mul_sub]
    · intro j _ hj
      simp [torusUnitStep, hj]
    · intro hj
      exact absurd (Finset.mem_univ j₀) hj
  let z : ZMod L := x j₀
  have hz : z.val < L := z.val_lt
  have hcast : ((z.val + 1 : ℕ) : ZMod L) = z + 1 := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hz) with hlt | heq
  · refine ⟨0, ?_⟩
    have hv : (z + 1).val = z.val + 1 := by rw [← hcast, ZMod.val_natCast_of_lt hlt]
    have hsub : torusPhase k (x + torusUnitStep j₀) - torusPhase k x = torusMomentumAngle k j₀ := by
      rw [hdiff]
      change torusMomentumAngle k j₀ * (((z + 1).val : ℝ) - (z.val : ℝ)) = _
      rw [hv]; push_cast; ring
    simp only [Int.cast_zero, zero_mul, add_zero]
    linarith
  · refine ⟨-((k j₀).val : ℤ), ?_⟩
    have hv : (z + 1).val = 0 := by
      rw [← hcast, show z.val + 1 = L from heq, ZMod.natCast_self, ZMod.val_zero]
    have hL : (L : ℝ) = (z.val : ℝ) + 1 := by exact_mod_cast heq.symm
    have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
    have hsub : torusPhase k (x + torusUnitStep j₀) - torusPhase k x =
        torusMomentumAngle k j₀ - ((k j₀).val : ℝ) * (2 * Real.pi) := by
      rw [hdiff]
      change torusMomentumAngle k j₀ * (((z + 1).val : ℝ) - (z.val : ℝ)) = _
      rw [hv, Nat.cast_zero]
      have hz_eq : (0 : ℝ) - (z.val : ℝ) = 1 - (L : ℝ) := by linarith
      rw [hz_eq, mul_sub, mul_one]
      have hmulL : torusMomentumAngle k j₀ * (L : ℝ) = ((k j₀).val : ℝ) * (2 * Real.pi) := by
        unfold torusMomentumAngle
        rw [div_mul_cancel₀ _ hLne]
        ring
      rw [hmulL]
    simp only [Int.cast_neg, Int.cast_natCast, neg_mul]
    linarith

private lemma torusPhase_sub_unitStep {d L : ℕ} [NeZero L]
    (k x : TorusSite d L) (j₀ : Fin d) :
    ∃ m : ℤ,
      torusPhase k (x - torusUnitStep j₀) =
        (torusPhase k x - torusMomentumAngle k j₀) + (m : ℝ) * (2 * Real.pi) := by
  obtain ⟨m, hm⟩ := torusPhase_add_unitStep k (x - torusUnitStep j₀) j₀
  rw [sub_add_cancel] at hm
  refine ⟨-m, ?_⟩
  simp only [Int.cast_neg, neg_mul]
  linarith

private lemma torusNegLaplacian_cos {d L : ℕ} [NeZero L] (k x : TorusSite d L) :
    torusNegLaplacian (fun y => Real.cos (torusPhase k y)) x =
      torusLaplacianEig k * Real.cos (torusPhase k x) := by
  have hterm : ∀ j : Fin d,
      2 * Real.cos (torusPhase k x) -
        Real.cos (torusPhase k (x + torusUnitStep j)) -
        Real.cos (torusPhase k (x - torusUnitStep j)) =
      2 * (1 - Real.cos (torusMomentumAngle k j)) * Real.cos (torusPhase k x) := by
    intro j
    obtain ⟨m₁, hm₁⟩ := torusPhase_add_unitStep k x j
    obtain ⟨m₂, hm₂⟩ := torusPhase_sub_unitStep k x j
    rw [hm₁, hm₂, Real.cos_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi,
      Real.cos_add, Real.cos_sub]
    ring
  unfold torusNegLaplacian torusLaplacianEig
  simp_rw [hterm]
  rw [← Finset.sum_mul, ← Finset.mul_sum]

private lemma torusNegLaplacian_sin {d L : ℕ} [NeZero L] (k x : TorusSite d L) :
    torusNegLaplacian (fun y => Real.sin (torusPhase k y)) x =
      torusLaplacianEig k * Real.sin (torusPhase k x) := by
  have hterm : ∀ j : Fin d,
      2 * Real.sin (torusPhase k x) -
        Real.sin (torusPhase k (x + torusUnitStep j)) -
        Real.sin (torusPhase k (x - torusUnitStep j)) =
      2 * (1 - Real.cos (torusMomentumAngle k j)) * Real.sin (torusPhase k x) := by
    intro j
    obtain ⟨m₁, hm₁⟩ := torusPhase_add_unitStep k x j
    obtain ⟨m₂, hm₂⟩ := torusPhase_sub_unitStep k x j
    rw [hm₁, hm₂, Real.sin_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
      Real.sin_add, Real.sin_sub]
    ring
  unfold torusNegLaplacian torusLaplacianEig
  simp_rw [hterm]
  rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- **Equation (2.1) (Infrared Bound on Even Finite Tori)**:
For `Even L`, `4 ≤ L`, `0 < β`, `n ≥ 1`, and any nonzero momentum `k : TorusSite d L` (`k ≠ 0`),
`0 ≤ (L^d)⁻¹ * ∫ σ, |Ŝ(k)|^2 ∂(torusSpinLaw d n L β) ≤ n / (β * λ(k))`. -/
theorem torus_infrared_bound (d n L : ℕ) [NeZero L] [NeZero n]
    (hL_even : Even L) (hL4 : 4 ≤ L) (β : ℝ) (hβ : 0 < β)
    (k : TorusSite d L) (hk : k ≠ 0) :
    0 ≤ ((Fintype.card (TorusSite d L) : ℝ)⁻¹ *
          ∫ σ, torusFourierSq k σ ∂(torusSpinLaw d n L β)) ∧
    ((Fintype.card (TorusSite d L) : ℝ)⁻¹ *
          ∫ σ, torusFourierSq k σ ∂(torusSpinLaw d n L β)) ≤
      (n : ℝ) / (β * torusLaplacianEig k) := by
  let ν := torusSpinLaw d n L β
  constructor
  · refine mul_nonneg (by positivity) (integral_nonneg fun σ => ?_)
    unfold torusFourierSq
    exact Finset.sum_nonneg fun _ _ => by positivity
  · let lam : ℝ := torusLaplacianEig k
    have hlam : 0 < lam := torusLaplacianEig_pos hk
    let fcos (x : TorusSite d L) : ℝ := Real.cos (torusPhase k x)
    let fsin (x : TorusSite d L) : ℝ := Real.sin (torusPhase k x)
    let g (a : Fin n) (σ : TorusSite d L → Spin n) : ℝ :=
      (∑ x : TorusSite d L, fcos x * (σ x).1 a) ^ 2 +
        (∑ x : TorusSite d L, fsin x * (σ x).1 a) ^ 2
    have hcoord : ∀ a : Fin n,
        β * lam ^ 2 * (∫ σ, g a σ ∂ν) ≤ lam * (Fintype.card (TorusSite d L) : ℝ) := by
      intro a
      have hdom_cos :
          β * ∫ σ, (∑ x : TorusSite d L, spinDot (basisSpin a) (σ x) * torusNegLaplacian fcos x) ^ 2
              ∂ν ≤
            ∑ x : TorusSite d L, fcos x * torusNegLaplacian fcos x :=
        torus_gaussian_domination d n L hL_even hL4 β hβ (basisSpin a) fcos
      have hdom_sin :
          β * ∫ σ, (∑ x : TorusSite d L, spinDot (basisSpin a) (σ x) * torusNegLaplacian fsin x) ^ 2
              ∂ν ≤
            ∑ x : TorusSite d L, fsin x * torusNegLaplacian fsin x :=
        torus_gaussian_domination d n L hL_even hL4 β hβ (basisSpin a) fsin
      have hlhs_cos :
          (fun σ : TorusSite d L → Spin n =>
            (∑ x : TorusSite d L, spinDot (basisSpin a) (σ x) * torusNegLaplacian fcos x) ^ 2) =
          fun σ => lam ^ 2 * (∑ x : TorusSite d L, fcos x * (σ x).1 a) ^ 2 := by
        ext σ
        have hsum : ∑ x : TorusSite d L, spinDot (basisSpin a) (σ x) * torusNegLaplacian fcos x =
            lam * ∑ x : TorusSite d L, fcos x * (σ x).1 a := by
          dsimp only [fcos]
          simp_rw [spinDot_basisSpin, torusNegLaplacian_cos]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          dsimp only [lam]; ring
        rw [hsum, mul_pow]
      have hlhs_sin :
          (fun σ : TorusSite d L → Spin n =>
            (∑ x : TorusSite d L, spinDot (basisSpin a) (σ x) * torusNegLaplacian fsin x) ^ 2) =
          fun σ => lam ^ 2 * (∑ x : TorusSite d L, fsin x * (σ x).1 a) ^ 2 := by
        ext σ
        have hsum : ∑ x : TorusSite d L, spinDot (basisSpin a) (σ x) * torusNegLaplacian fsin x =
            lam * ∑ x : TorusSite d L, fsin x * (σ x).1 a := by
          dsimp only [fsin]
          simp_rw [spinDot_basisSpin, torusNegLaplacian_sin]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          dsimp only [lam]; ring
        rw [hsum, mul_pow]
      have hrhs_cos : ∑ x : TorusSite d L, fcos x * torusNegLaplacian fcos x =
          lam * ∑ x : TorusSite d L, fcos x ^ 2 := by
        dsimp only [fcos]
        simp_rw [torusNegLaplacian_cos]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only [lam]; ring
      have hrhs_sin : ∑ x : TorusSite d L, fsin x * torusNegLaplacian fsin x =
          lam * ∑ x : TorusSite d L, fsin x ^ 2 := by
        dsimp only [fsin]
        simp_rw [torusNegLaplacian_sin]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only [lam]; ring
      rw [hlhs_cos, hrhs_cos, integral_const_mul, ← mul_assoc] at hdom_cos
      rw [hlhs_sin, hrhs_sin, integral_const_mul, ← mul_assoc] at hdom_sin
      have hint_g : ∫ σ, g a σ ∂ν =
          (∫ σ, (∑ x : TorusSite d L, fcos x * (σ x).1 a) ^ 2 ∂ν) +
            (∫ σ, (∑ x : TorusSite d L, fsin x * (σ x).1 a) ^ 2 ∂ν) :=
        integral_add (integrable_of_continuous_spinPi (by dsimp only [fcos]; fun_prop))
          (integrable_of_continuous_spinPi (by dsimp only [fsin]; fun_prop))
      have hpyth : ∑ x : TorusSite d L, fcos x ^ 2 + ∑ x : TorusSite d L, fsin x ^ 2 =
          (Fintype.card (TorusSite d L) : ℝ) := by
        rw [← Finset.sum_add_distrib]
        simp_rw [fcos, fsin, Real.cos_sq_add_sin_sq]
        simp
      rw [hint_g, mul_add]
      calc β * lam ^ 2 * (∫ σ, (∑ x : TorusSite d L, fcos x * (σ x).1 a) ^ 2 ∂ν) +
            β * lam ^ 2 * (∫ σ, (∑ x : TorusSite d L, fsin x * (σ x).1 a) ^ 2 ∂ν)
        _ ≤ lam * ∑ x : TorusSite d L, fcos x ^ 2 + lam * ∑ x : TorusSite d L, fsin x ^ 2 :=
            add_le_add hdom_cos hdom_sin
        _ = lam * (∑ x : TorusSite d L, fcos x ^ 2 + ∑ x : TorusSite d L, fsin x ^ 2) := by ring
        _ = lam * (Fintype.card (TorusSite d L) : ℝ) := by rw [hpyth]
    have hsum_a := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun a _ => hcoord a)
    rw [← Finset.mul_sum,
        ← integral_finsetSum _
            (fun a _ => integrable_of_continuous_spinPi (by dsimp only [g, fcos, fsin]; fun_prop))]
      at hsum_a
    have hg_eq : (fun σ => ∑ a : Fin n, g a σ) = torusFourierSq k := by
      ext σ; rfl
    rw [hg_eq] at hsum_a
    have hrhs_sum : ∑ _a : Fin n, lam * (Fintype.card (TorusSite d L) : ℝ) =
        (n : ℝ) * (lam * (Fintype.card (TorusSite d L) : ℝ)) := by simp
    rw [hrhs_sum] at hsum_a
    have hcard_pos : 0 < (Fintype.card (TorusSite d L) : ℝ) := by
      have : Nonempty (ZMod L) := ⟨0⟩
      have : Nonempty (TorusSite d L) := ⟨fun _ => 0⟩
      exact Nat.cast_pos.mpr Fintype.card_pos
    rw [le_div_iff₀ (mul_pos hβ hlam)]
    have hcancel :
        ((Fintype.card (TorusSite d L) : ℝ)⁻¹ * ∫ σ, torusFourierSq k σ ∂ν) * (β * lam) =
          ((Fintype.card (TorusSite d L) : ℝ)⁻¹ * lam⁻¹) *
            (β * lam ^ 2 * ∫ σ, torusFourierSq k σ ∂ν) := by
      have hlam_ne : lam ≠ 0 := hlam.ne'
      calc ((Fintype.card (TorusSite d L) : ℝ)⁻¹ * ∫ σ, torusFourierSq k σ ∂ν) * (β * lam)
        _ = (lam⁻¹ * lam) *
              (((Fintype.card (TorusSite d L) : ℝ)⁻¹ * ∫ σ, torusFourierSq k σ ∂ν) * (β * lam)) := by
            rw [inv_mul_cancel₀ hlam_ne, one_mul]
        _ = ((Fintype.card (TorusSite d L) : ℝ)⁻¹ * lam⁻¹) *
              (β * lam ^ 2 * ∫ σ, torusFourierSq k σ ∂ν) := by ring
    rw [hcancel]
    calc ((Fintype.card (TorusSite d L) : ℝ)⁻¹ * lam⁻¹) *
          (β * lam ^ 2 * ∫ σ, torusFourierSq k σ ∂ν)
      _ ≤ ((Fintype.card (TorusSite d L) : ℝ)⁻¹ * lam⁻¹) *
          ((n : ℝ) * (lam * (Fintype.card (TorusSite d L) : ℝ))) := by
          gcongr
      _ = ((n : ℝ) * (lam⁻¹ * lam)) *
          ((Fintype.card (TorusSite d L) : ℝ)⁻¹ * (Fintype.card (TorusSite d L) : ℝ)) := by ring
      _ = (n : ℝ) := by
          rw [inv_mul_cancel₀ hlam.ne', inv_mul_cancel₀ hcard_pos.ne', mul_one, mul_one]

end InfraredDefs

end XYHeisenberg
