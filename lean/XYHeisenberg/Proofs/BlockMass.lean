-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Defs.Later
public import XYHeisenberg.Proofs.Interfaces
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Tactic

@[expose] public section

/-!
# Section 12: Two-Point Nonnegativity and Box Mass Bound (`twoPoint_box_mass`)

Proves Section 12 lines 1997–2011 (`BoxMassBound (twoPoint μ)`) for the critical and subcritical
stationary zero-field Gibbs state (`0 < β ≤ β_c`, `d ≥ 3`, `n ∈ {2, 3}`):
1. Coordinate expansion of the Boltzmann weight on even finite tori gives `0 ≤ twoPoint` on each
   approximating periodic measure, and hence `0 ≤ twoPoint μ`.
2. Combining stationary uniqueness (Theorem 5.1) and Lemma 2.2 identifies `μ` as a local limit of
   even periodic measures at `β` whose zero-frequency atom tends to `0` by vanishing block second
   moment.
3. Splitting the discrete Fourier sum on `box (2 * R)` at frequency `1 / (4 * R + 1)` bounds low
   frequencies via the `C / |t|^2` infrared estimate and `|A|^2`, and high frequencies via discrete
   Parseval, giving `∑_{u, v ∈ box (2 * R)} G(v - u) ≤ C₁ (4 * R + 1)^{d + 2}`.
4. Counting pairs of each displacement `z ∈ box R` inside `box (2 * R)` yields
   `∑_{z ∈ box R} G(z) ≤ C R^2` for all `R ≥ 1`.
-/

noncomputable section

open MeasureTheory Filter Topology Classical
open scoped ENNReal NNReal BigOperators Pointwise BoundedContinuousFunction

namespace XYHeisenberg

namespace BlockMassAux

/-! ### Part 1: Coordinate expansion on finite tori for `0 ≤ twoPoint` -/

private def flipCoordLinearMap {n : ℕ} (c₀ : Fin n) : Vec n →ₗ[ℝ] Vec n where
  toFun v := WithLp.toLp 2 (fun c : Fin n => if c = c₀ then -v c else v c)
  map_add' x y := by
    ext c; dsimp; split_ifs <;> ring
  map_smul' r x := by
    ext c; dsimp; split_ifs <;> ring

private lemma flipCoordLinearMap_involutive {n : ℕ} (c₀ : Fin n) :
    Function.Involutive (flipCoordLinearMap c₀) := by
  intro v
  ext c
  dsimp [flipCoordLinearMap]
  split_ifs <;> ring

private def flipCoordIso {n : ℕ} (c₀ : Fin n) : Vec n ≃ₗᵢ[ℝ] Vec n :=
  { LinearEquiv.ofInvolutive (flipCoordLinearMap c₀) (flipCoordLinearMap_involutive c₀) with
    norm_map' := fun v => by
      have hsq : ‖flipCoordLinearMap c₀ v‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
        refine Finset.sum_congr rfl fun c _ => ?_
        dsimp [flipCoordLinearMap]
        split_ifs <;> ring
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

private lemma flipCoordIso_apply {n : ℕ} (c₀ c : Fin n) (v : Vec n) :
    (flipCoordIso c₀ v) c = if c = c₀ then -v c else v c := rfl

private lemma integral_uniformSpin_coord_monomial_nonneg {n : ℕ} [NeZero n] (m : Fin n → ℕ) :
    0 ≤ ∫ s : Spin n, (∏ c : Fin n, (s.1 c) ^ (m c)) ∂(uniformSpin n) := by
  by_cases hodd : ∃ c₀ : Fin n, Odd (m c₀)
  · rcases hodd with ⟨c₀, hc₀⟩
    have hmap : (uniformSpin n).map (rotateSpin (flipCoordIso c₀)) = uniformSpin n :=
      uniformSpin_map_rotateSpin (flipCoordIso c₀)
    have hcont : Continuous (fun s : Spin n => ∏ c : Fin n, (s.1 c) ^ (m c)) :=
      continuous_finsetProd _ fun c _ =>
        ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) c).comp continuous_subtype_val).pow (m c)
    have hpt : ∀ s : Spin n,
        (∏ c : Fin n, ((rotateSpin (flipCoordIso c₀) s).1 c) ^ (m c)) =
          -(∏ c : Fin n, (s.1 c) ^ (m c)) := by
      intro s
      rw [← Finset.mul_prod_erase Finset.univ
            (fun c => ((rotateSpin (flipCoordIso c₀) s).1 c) ^ (m c)) (Finset.mem_univ c₀),
          ← Finset.mul_prod_erase Finset.univ (fun c => (s.1 c) ^ (m c))
            (Finset.mem_univ c₀)]
      have hc0_apply : (rotateSpin (flipCoordIso c₀) s).1 c₀ = -(s.1 c₀) := by
        change (flipCoordIso c₀ s.1) c₀ = -(s.1 c₀)
        rw [flipCoordIso_apply]
        simp
      have head : ((rotateSpin (flipCoordIso c₀) s).1 c₀) ^ (m c₀) = -((s.1 c₀) ^ (m c₀)) := by
        rw [hc0_apply]
        exact hc₀.neg_pow (s.1 c₀)
      have hrest :
          ∏ c ∈ Finset.univ.erase c₀, ((rotateSpin (flipCoordIso c₀) s).1 c) ^ (m c) =
            ∏ c ∈ Finset.univ.erase c₀, (s.1 c) ^ (m c) := by
        refine Finset.prod_congr rfl fun c hc => ?_
        have hne : c ≠ c₀ := Finset.ne_of_mem_erase hc
        have hc_apply : (rotateSpin (flipCoordIso c₀) s).1 c = s.1 c := by
          change (flipCoordIso c₀ s.1) c = s.1 c
          rw [flipCoordIso_apply]
          simp [hne]
        rw [hc_apply]
      rw [head, hrest, neg_mul]
    have heq :
        ∫ s : Spin n, (∏ c : Fin n, (s.1 c) ^ (m c)) ∂(uniformSpin n) =
          -(∫ s : Spin n, (∏ c : Fin n, (s.1 c) ^ (m c)) ∂(uniformSpin n)) := by
      conv_lhs => rw [← hmap]
      rw [integral_map (measurable_rotateSpin (flipCoordIso c₀)).aemeasurable
        hcont.aestronglyMeasurable]
      simp_rw [hpt]
      exact integral_neg _
    linarith
  · refine integral_nonneg fun s => Finset.prod_nonneg fun c _ => ?_
    rcases Nat.even_or_odd (m c) with hev | ho
    · rcases hev with ⟨r, hr⟩
      rw [hr, pow_add]
      exact mul_self_nonneg _
    · exact (hodd ⟨c, ho⟩).elim

private def spinCoordMonomial {V : Type*} [Fintype V] {n : ℕ}
    (M : V → Fin n → ℕ) (σ : V → Spin n) : ℝ :=
  ∏ v : V, ∏ c : Fin n, ((σ v).1 c) ^ (M v c)

private lemma continuous_spinCoordMonomial {V : Type*} [Fintype V] {n : ℕ}
    (M : V → Fin n → ℕ) :
    Continuous (spinCoordMonomial M) :=
  continuous_finsetProd _ fun v _ =>
    continuous_finsetProd _ fun c _ =>
      ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) c).comp
        (continuous_subtype_val.comp (continuous_apply v))).pow (M v c)

private lemma spinCoordMonomial_zero {V : Type*} [Fintype V] {n : ℕ} (σ : V → Spin n) :
    spinCoordMonomial (0 : V → Fin n → ℕ) σ = 1 := by
  simp [spinCoordMonomial]

private lemma spinCoordMonomial_add {V : Type*} [Fintype V] {n : ℕ}
    (M₁ M₂ : V → Fin n → ℕ) (σ : V → Spin n) :
    spinCoordMonomial M₁ σ * spinCoordMonomial M₂ σ = spinCoordMonomial (M₁ + M₂) σ := by
  unfold spinCoordMonomial
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ => ?_
  change ((σ v).1 c) ^ (M₁ v c) * ((σ v).1 c) ^ (M₂ v c) = ((σ v).1 c) ^ (M₁ v c + M₂ v c)
  rw [← pow_add]

private lemma spinCoordMonomial_finset_prod {α V : Type*} [Fintype V] {n : ℕ}
    (s : Finset α) (E : α → V → Fin n → ℕ) (σ : V → Spin n) :
    ∏ i ∈ s, spinCoordMonomial (E i) σ = spinCoordMonomial (∑ i ∈ s, E i) σ := by
  induction s using Finset.induction_on with
  | empty =>
    simp [spinCoordMonomial_zero]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, spinCoordMonomial_add, Finset.sum_insert ha]

private def singleCoordExp {V : Type*} [DecidableEq V] {n : ℕ}
    (u : V) (a : Fin n) : V → Fin n → ℕ :=
  fun v c => if v = u ∧ c = a then 1 else 0

private lemma spinCoordMonomial_singleCoordExp {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (u : V) (a : Fin n) (σ : V → Spin n) :
    spinCoordMonomial (singleCoordExp u a) σ = (σ u).1 a := by
  unfold spinCoordMonomial singleCoordExp
  rw [Finset.prod_eq_single u]
  · rw [Finset.prod_eq_single a]
    · simp
    · intro c _ hca
      simp [hca]
    · intro h
      exact (h (Finset.mem_univ a)).elim
  · intro v _ hvu
    refine Finset.prod_eq_one fun c _ => ?_
    simp [hvu]
  · intro h
    exact (h (Finset.mem_univ u)).elim

private def edgeCoordExp {V : Type*} [DecidableEq V] {n : ℕ}
    (e : Sym2 V) (a : Fin n) : V → Fin n → ℕ :=
  Sym2.lift ⟨fun u w => singleCoordExp u a + singleCoordExp w a, fun _ _ => add_comm _ _⟩ e

private lemma spinCoordMonomial_edgeCoordExp {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (e : Sym2 V) (a : Fin n) (σ : V → Spin n) :
    spinCoordMonomial (edgeCoordExp e a) σ =
      Sym2.lift ⟨fun u w => (σ u).1 a * (σ w).1 a, fun _ _ => mul_comm _ _⟩ e := by
  refine Sym2.ind (fun u w => ?_) e
  change spinCoordMonomial (singleCoordExp u a + singleCoordExp w a) σ = (σ u).1 a * (σ w).1 a
  rw [← spinCoordMonomial_add, spinCoordMonomial_singleCoordExp, spinCoordMonomial_singleCoordExp]

private lemma integral_spinCoordMonomial_nonneg {V : Type*} [Fintype V] {n : ℕ} [NeZero n]
    (M : V → Fin n → ℕ) :
    0 ≤ ∫ σ : V → Spin n, spinCoordMonomial M σ ∂(Measure.pi fun _ : V => uniformSpin n) := by
  unfold spinCoordMonomial
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun (v : V) (s : Spin n) => ∏ c : Fin n, (s.1 c) ^ (M v c))]
  exact Finset.prod_nonneg fun v _ => integral_uniformSpin_coord_monomial_nonneg (M v)

private lemma integral_spinCoordMonomial_mul_exp_torusEnergy_nonneg
    {d n L : ℕ} [NeZero L] [NeZero n] {β : ℝ} (hβ : 0 ≤ β)
    (M₀ : TorusSite d L → Fin n → ℕ) :
    0 ≤ ∫ σ : TorusSite d L → Spin n,
      spinCoordMonomial M₀ σ * Real.exp (torusEnergy β σ)
        ∂(Measure.pi fun _ : TorusSite d L => uniformSpin n) := by
  let V := TorusSite d L
  let ν₀ : Measure (V → Spin n) := Measure.pi fun _ : V => uniformSpin n
  let ι := ↥(torusEdges d L) × Fin n
  let E (p : ι) : V → Fin n → ℕ := edgeCoordExp p.1.1 p.2
  have henergy_eq : ∀ σ : V → Spin n,
      torusEnergy β σ = β * ∑ p : ι, spinCoordMonomial (E p) σ := by
    intro σ
    unfold torusEnergy
    congr 1
    rw [Fintype.sum_prod_type]
    dsimp only [E]
    rw [Finset.univ_eq_attach,
      Finset.sum_attach (torusEdges d L)
        (fun e => ∑ a : Fin n, spinCoordMonomial (edgeCoordExp e a) σ)]
    refine Finset.sum_congr rfl fun e _ => ?_
    refine Sym2.ind (fun u w => ?_) e
    simp only [Sym2.lift_mk, spinDot, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [spinCoordMonomial_edgeCoordExp]
    simp [mul_comm]
  let T (K : ℕ) : ℝ :=
    ∫ σ : V → Spin n,
      spinCoordMonomial M₀ σ *
        (∑ k ∈ Finset.range K, (torusEnergy β σ) ^ k / (Nat.factorial k : ℝ)) ∂ν₀
  have hT_nonneg : ∀ K : ℕ, 0 ≤ T K := by
    intro K
    let s (k : ℕ) : Finset (Fin k → ι) :=
      Fintype.piFinset (fun _ : Fin k => (Finset.univ : Finset ι))
    have hpt : ∀ σ : V → Spin n,
        spinCoordMonomial M₀ σ *
            (∑ k ∈ Finset.range K, (torusEnergy β σ) ^ k / (Nat.factorial k : ℝ)) =
          ∑ k ∈ Finset.range K, (β ^ k / (Nat.factorial k : ℝ)) *
            ∑ α ∈ s k,
              spinCoordMonomial (M₀ + ∑ r : Fin k, E (α r)) σ := by
      intro σ
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [henergy_eq σ, mul_pow,
        Finset.sum_pow' (Finset.univ : Finset ι) (fun p => spinCoordMonomial (E p) σ) k]
      have hfactor :
          spinCoordMonomial M₀ σ *
              ((β ^ k * ∑ α ∈ s k, ∏ r : Fin k, spinCoordMonomial (E (α r)) σ) /
                (Nat.factorial k : ℝ)) =
            (β ^ k / (Nat.factorial k : ℝ)) *
              (spinCoordMonomial M₀ σ *
                ∑ α ∈ s k, ∏ r : Fin k, spinCoordMonomial (E (α r)) σ) := by
        ring
      rw [hfactor, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [spinCoordMonomial_finset_prod, spinCoordMonomial_add]
    dsimp [T]
    simp_rw [hpt]
    have hint_mono : ∀ N : V → Fin n → ℕ, Integrable (spinCoordMonomial N) ν₀ := fun N =>
      (continuous_spinCoordMonomial N).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_finsetSum _ fun k _ =>
      (integrable_finsetSum _ fun α _ => hint_mono _).const_mul _]
    refine Finset.sum_nonneg fun k _ => ?_
    rw [integral_const_mul, integral_finsetSum _ fun α _ => hint_mono _]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun α _ => integral_spinCoordMonomial_nonneg _)
  have hT_tendsto :
      Tendsto T atTop
        (𝓝 (∫ σ : V → Spin n, spinCoordMonomial M₀ σ * Real.exp (torusEnergy β σ) ∂ν₀)) := by
    have hM₀_cont : Continuous (spinCoordMonomial M₀) := continuous_spinCoordMonomial M₀
    have hE_cont : Continuous (torusEnergy (d := d) (n := n) (L := L) β) :=
      continuous_torusEnergy β
    obtain ⟨A₀, hA₀⟩ := isCompact_univ.exists_bound_of_continuousOn hM₀_cont.continuousOn
    obtain ⟨B₀, hB₀⟩ := isCompact_univ.exists_bound_of_continuousOn hE_cont.continuousOn
    let A : ℝ := max A₀ 0
    let B : ℝ := max B₀ 0
    have hB_nn : 0 ≤ B := le_max_right _ _
    have hA : ∀ σ : V → Spin n, ‖spinCoordMonomial M₀ σ‖ ≤ A := fun σ =>
      (hA₀ σ (Set.mem_univ σ)).trans (le_max_left _ _)
    have hB : ∀ σ : V → Spin n, ‖torusEnergy β σ‖ ≤ B := fun σ =>
      (hB₀ σ (Set.mem_univ σ)).trans (le_max_left _ _)
    refine tendsto_integral_of_dominated_convergence (fun _ : V → Spin n => A * Real.exp B)
      ?_ (integrable_const _) ?_ ?_
    · intro K
      exact (hM₀_cont.mul (continuous_finsetSum _ fun k _ =>
        (hE_cont.pow k).div_const _)).aestronglyMeasurable
    · intro K
      refine Eventually.of_forall fun σ => ?_
      calc ‖spinCoordMonomial M₀ σ *
              ∑ k ∈ Finset.range K, (torusEnergy β σ) ^ k / (Nat.factorial k : ℝ)‖
          = ‖spinCoordMonomial M₀ σ‖ *
              ‖∑ k ∈ Finset.range K, (torusEnergy β σ) ^ k / (Nat.factorial k : ℝ)‖ :=
            norm_mul _ _
        _ ≤ ‖spinCoordMonomial M₀ σ‖ *
              ∑ k ∈ Finset.range K, ‖(torusEnergy β σ) ^ k / (Nat.factorial k : ℝ)‖ := by
            gcongr; exact norm_sum_le _ _
        _ ≤ A * ∑ k ∈ Finset.range K, B ^ k / (Nat.factorial k : ℝ) := by
            gcongr with k _
            · exact hA σ
            · rw [norm_div, norm_pow, Real.norm_natCast]
              gcongr
              exact hB σ
        _ ≤ A * Real.exp B := by
            gcongr
            exact Real.sum_le_exp_of_nonneg hB_nn K
    · refine Eventually.of_forall fun σ => ?_
      have hexp :
          HasSum (fun k : ℕ => (torusEnergy β σ) ^ k / (Nat.factorial k : ℝ))
            (Real.exp (torusEnergy β σ)) := by
        rw [Real.exp_eq_exp_ℝ]
        exact NormedSpace.expSeries_div_hasSum_exp (torusEnergy β σ)
      exact tendsto_const_nhds.mul hexp.tendsto_sum_nat
  exact ge_of_tendsto' hT_tendsto hT_nonneg

lemma twoPoint_periodicMeasure_nonneg
    (d n L : ℕ) [NeZero L] [NeZero n] {β : ℝ} (hβ : 0 ≤ β) (x : Site d) :
    0 ≤ twoPoint (periodicMeasure d n L β) x := by
  let V := TorusSite d L
  let ν₀ : Measure (V → Spin n) := Measure.pi fun _ : V => uniformSpin n
  let P := torusSpinLaw d n L β
  have hmeas_tc : AEMeasurable (torusToConfig (d := d) (n := n) (L := L)) P :=
    (measurable_pi_iff.mpr fun y => measurable_pi_apply (fun i => (y i : ZMod L))).aemeasurable
  let xbar : V := fun j => (x j : ZMod L)
  have hcont_c : Continuous (fun ω : Config d n => spinDot (ω 0) (ω x)) :=
    continuous_spinDot.comp
      ((continuous_apply (0 : Site d) : Continuous fun ω : Config d n => ω 0).prodMk
        (continuous_apply x))
  have htwo_torus :
      twoPoint (periodicMeasure d n L β) x = ∫ σ, spinDot (σ 0) (σ xbar) ∂P := by
    unfold twoPoint periodicMeasure
    rw [integral_map hmeas_tc hcont_c.aestronglyMeasurable]
    congr 1
    ext σ
    dsimp [torusToConfig, xbar]
    have h0 : (fun _ : Fin d => ((0 : ℤ) : ZMod L)) = 0 := by ext i; simp
    rw [h0]
  rw [htwo_torus]
  unfold P torusSpinLaw
  rw [integral_tilted (torusEnergy β)]
  simp_rw [smul_eq_mul, div_eq_mul_inv]
  have hZ_pos : 0 < ∫ τ : V → Spin n, Real.exp (torusEnergy β τ) ∂ν₀ :=
    integral_exp_pos ((Real.continuous_exp.comp (continuous_torusEnergy β)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  have hpull_Z :
      (∫ σ : V → Spin n,
          (Real.exp (torusEnergy β σ) * (∫ τ : V → Spin n, Real.exp (torusEnergy β τ) ∂ν₀)⁻¹) *
            spinDot (σ 0) (σ xbar) ∂ν₀) =
        (∫ τ : V → Spin n, Real.exp (torusEnergy β τ) ∂ν₀)⁻¹ *
          ∫ σ : V → Spin n, spinDot (σ 0) (σ xbar) * Real.exp (torusEnergy β σ) ∂ν₀ := by
    have hrew : ∀ σ : V → Spin n,
        (Real.exp (torusEnergy β σ) * (∫ τ : V → Spin n, Real.exp (torusEnergy β τ) ∂ν₀)⁻¹) *
            spinDot (σ 0) (σ xbar) =
          (∫ τ : V → Spin n, Real.exp (torusEnergy β τ) ∂ν₀)⁻¹ *
            (spinDot (σ 0) (σ xbar) * Real.exp (torusEnergy β σ)) := fun _ => by ring
    simp_rw [hrew]
    exact integral_const_mul _ _
  rw [hpull_Z]
  refine mul_nonneg (inv_nonneg.mpr hZ_pos.le) ?_
  have hdot_sum : ∀ σ : V → Spin n,
      spinDot (σ 0) (σ xbar) * Real.exp (torusEnergy β σ) =
        ∑ a : Fin n,
          spinCoordMonomial (singleCoordExp (0 : V) a + singleCoordExp xbar a) σ *
            Real.exp (torusEnergy β σ) := by
    intro σ
    unfold spinDot
    rw [PiLp.inner_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← spinCoordMonomial_add, spinCoordMonomial_singleCoordExp, spinCoordMonomial_singleCoordExp]
    simp [mul_comm]
  simp_rw [hdot_sum]
  rw [integral_finsetSum (Finset.univ : Finset (Fin n))
    (f := fun (a : Fin n) (σ : V → Spin n) =>
      spinCoordMonomial (singleCoordExp (0 : V) a + singleCoordExp xbar a) σ *
        Real.exp (torusEnergy β σ))
    (fun a _ =>
      ((continuous_spinCoordMonomial _).mul
        (Real.continuous_exp.comp (continuous_torusEnergy β))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))]
  exact Finset.sum_nonneg fun a _ =>
    integral_spinCoordMonomial_mul_exp_torusEnergy_nonneg hβ _

/-! ### Part 2: Section 2 torus Fourier analysis, voxels, and small-frequency bounds -/

private lemma spin_inner_self {n : ℕ} (u : Spin n) : inner ℝ u.1 u.1 = 1 := by
  rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp u.2, one_pow]

private lemma tilted_map_eq_self {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hfm : Measurable f) {T : α → α}
    (hT : MeasurePreserving T μ μ) (hf : ∀ x, f (T x) = f x) :
    (μ.tilted f).map T = μ.tilted f := by
  ext s hs
  rw [Measure.map_apply hT.measurable hs, tilted_apply' μ f (hT.measurable hs),
    tilted_apply' μ f hs]
  set Z := ∫ x, Real.exp (f x) ∂μ
  have hind : ∫⁻ a in T ⁻¹' s, ENNReal.ofReal (Real.exp (f a) / Z) ∂μ =
      ∫⁻ a, (s.indicator (fun y => ENNReal.ofReal (Real.exp (f y) / Z))) (T a) ∂μ := by
    rw [← lintegral_indicator (hT.measurable hs)]
    congr 1
    ext a
    by_cases ha : T a ∈ s
    · simp [Set.mem_preimage, ha, hf a]
    · simp [Set.mem_preimage, ha]
  have hmeas_g : Measurable (s.indicator (fun y => ENNReal.ofReal (Real.exp (f y) / Z))) :=
    (((Real.continuous_exp.measurable.comp hfm).div_const Z).ennreal_ofReal).indicator hs
  rw [hind, ← lintegral_map hmeas_g hT.measurable, hT.map_eq, lintegral_indicator hs]

private lemma mem_box_iff_linfNorm {d : ℕ} {R : ℕ} {x : Site d} :
    x ∈ box (d := d) R ↔ linfNorm x ≤ R := by
  simp only [box, linfNorm, Fintype.mem_piFinset, Finset.mem_Icc, Finset.sup_le_iff,
    Finset.mem_univ, forall_true_left]
  refine forall_congr' fun _ => ?_
  omega

private lemma card_box_eq {d : ℕ} (R : ℕ) :
    (box (d := d) R).card = (2 * R + 1) ^ d := by
  unfold box
  rw [Fintype.card_piFinset]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  omega

private lemma one_sub_cos_ge_sq_div_32 {t : ℝ} (ht : |t| ≤ Real.pi) :
    (1 / 32 : ℝ) * t ^ 2 ≤ 1 - Real.cos t := by
  suffices haux : ∀ u : ℝ, 0 ≤ u → u ≤ Real.pi → (1 / 32 : ℝ) * u ^ 2 ≤ 1 - Real.cos u by
    have h1 := haux |t| (abs_nonneg t) ht
    rcases le_total 0 t with ht0 | ht0
    · rwa [abs_of_nonneg ht0] at h1
    · rw [abs_of_nonpos ht0, neg_sq, Real.cos_neg] at h1
      exact h1
  intro u hu0 hupi
  by_cases hu3 : u ≤ Real.pi / 3
  · rcases eq_or_lt_of_le hu0 with rfl | hupos
    · simp
    · have hcos_half : ∀ y ∈ Set.Icc (0 : ℝ) (Real.pi / 3), (1 / 2 : ℝ) ≤ Real.cos y := by
        intro y hy
        rw [← Real.cos_pi_div_three]
        exact Real.antitoneOn_cos
          ⟨hy.1, hy.2.trans (by linarith [Real.pi_pos])⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          hy.2
      have hsin_lb : ∀ y ∈ Set.Icc (0 : ℝ) (Real.pi / 3), (1 / 16 : ℝ) * y ≤ Real.sin y := by
        intro y hy
        rcases eq_or_lt_of_le hy.1 with rfl | hypos
        · simp
        · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hypos
            (fun z _ => Real.continuous_sin.continuousAt.continuousWithinAt)
            (fun z _ => Real.hasDerivAt_sin z)
          rw [Real.sin_zero, sub_zero, sub_zero] at hslope
          have hsin_eq : Real.sin y = Real.cos c * y := ((eq_div_iff hypos.ne').mp hslope).symm
          have hc_mem : c ∈ Set.Icc (0 : ℝ) (Real.pi / 3) := ⟨hc.1.le, hc.2.le.trans hy.2⟩
          nlinarith [hcos_half c hc_mem]
      let g : ℝ → ℝ := fun z => 1 - Real.cos z - (1 / 32 : ℝ) * z ^ 2
      let g' : ℝ → ℝ := fun z => Real.sin z - (1 / 16 : ℝ) * z
      have hg_deriv : ∀ z : ℝ, HasDerivAt g (g' z) z := by
        intro z
        have hd1 : HasDerivAt (fun w : ℝ => 1 - Real.cos w) (Real.sin z) z := by
          convert (hasDerivAt_const z (1 : ℝ)).sub (Real.hasDerivAt_cos z) using 1
          ring
        have hd2 : HasDerivAt (fun w : ℝ => (1 / 32 : ℝ) * w ^ 2) ((1 / 16 : ℝ) * z) z := by
          convert (hasDerivAt_pow 2 z).const_mul (1 / 32 : ℝ) using 1
          ring
        exact hd1.sub hd2
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hupos
        (fun z _ => (hg_deriv z).continuousAt.continuousWithinAt)
        (fun z _ => hg_deriv z)
      have hg0 : g 0 = 0 := by simp [g]
      rw [hg0, sub_zero, sub_zero] at hslope
      have hgu : g u = g' c * u := ((eq_div_iff hupos.ne').mp hslope).symm
      have hc_mem : c ∈ Set.Icc (0 : ℝ) (Real.pi / 3) := ⟨hc.1.le, hc.2.le.trans hu3⟩
      have hgc_nonneg : 0 ≤ g' c := by
        dsimp [g']
        linarith [hsin_lb c hc_mem]
      have hgu_nonneg : 0 ≤ g u := by
        rw [hgu]
        exact mul_nonneg hgc_nonneg hupos.le
      dsimp [g] at hgu_nonneg
      linarith
  · have hu3' : Real.pi / 3 < u := lt_of_not_ge hu3
    have hcos_le : Real.cos u ≤ 1 / 2 := by
      rw [← Real.cos_pi_div_three]
      exact Real.antitoneOn_cos
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨hu0, hupi⟩
        hu3'.le
    have hu4 : u ≤ 4 := hupi.trans Real.pi_le_four
    have hsq16 : u ^ 2 ≤ 16 := by nlinarith
    linarith

private def centeredRatio (L : ℕ) (r : ZMod L) : ℝ :=
  if 2 * r.val < L then (r.val : ℝ) / (L : ℝ) else ((r.val : ℝ) - (L : ℝ)) / (L : ℝ)

private lemma abs_centeredRatio_le_half {L : ℕ} [NeZero L] (r : ZMod L) :
    |centeredRatio L r| ≤ 1 / 2 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hr_lt : (r.val : ℝ) < (L : ℝ) := by exact_mod_cast ZMod.val_lt r
  have hr_nn : (0 : ℝ) ≤ (r.val : ℝ) := Nat.cast_nonneg _
  unfold centeredRatio
  split_ifs with h
  · have h2 : 2 * (r.val : ℝ) < (L : ℝ) := by exact_mod_cast h
    rw [abs_of_nonneg (div_nonneg hr_nn hL_pos.le), div_le_div_iff₀ hL_pos (by norm_num)]
    linarith
  · have h' : L ≤ 2 * r.val := Nat.le_of_not_lt h
    have h2 : (L : ℝ) ≤ 2 * (r.val : ℝ) := by exact_mod_cast h'
    have hneg : ((r.val : ℝ) - (L : ℝ)) / (L : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hL_pos.le
    rw [abs_of_nonpos hneg, ← neg_div, div_le_div_iff₀ hL_pos (by norm_num)]
    linarith

private lemma one_div_le_abs_centeredRatio {L : ℕ} [NeZero L] {r : ZMod L} (hr : r ≠ 0) :
    1 / (L : ℝ) ≤ |centeredRatio L r| := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hr_val_ne : r.val ≠ 0 := by
    intro h0
    apply hr
    exact ZMod.val_injective L (by simpa using h0)
  have hr_ge1 : (1 : ℝ) ≤ (r.val : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr_val_ne
  have hr_le : (r.val : ℝ) ≤ (L : ℝ) - 1 := by
    have hlt : r.val + 1 ≤ L := ZMod.val_lt r
    have hcast : ((r.val + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hlt
    push_cast at hcast
    linarith
  unfold centeredRatio
  split_ifs with h
  · rw [abs_of_nonneg (div_nonneg (by linarith) hL_pos.le)]
    exact div_le_div_of_nonneg_right hr_ge1 hL_pos.le
  · have hneg : ((r.val : ℝ) - (L : ℝ)) / (L : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hL_pos.le
    rw [abs_of_nonpos hneg, ← neg_div, neg_sub]
    exact div_le_div_of_nonneg_right (by linarith) hL_pos.le

private lemma cos_two_pi_centeredRatio_mul_int {L : ℕ} [NeZero L] (r : ZMod L) (z : ℤ) :
    Real.cos (2 * Real.pi * centeredRatio L r * (z : ℝ)) =
      Real.cos ((2 * Real.pi * (r.val : ℝ) / (L : ℝ)) * (z : ℝ)) := by
  have hL_ne : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  unfold centeredRatio
  split_ifs
  · ring_nf
  · have harg : 2 * Real.pi * (((r.val : ℝ) - (L : ℝ)) / (L : ℝ)) * (z : ℝ) =
        (2 * Real.pi * (r.val : ℝ) / (L : ℝ)) * (z : ℝ) + ((-z : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      field_simp [hL_ne]
      ring
    rw [harg, Real.cos_add_int_mul_two_pi]

private lemma sum_centeredRatio_sq_le_torusLaplacianEig {d L : ℕ} [NeZero L]
    (q : TorusSite d L) :
    ∑ j : Fin d, (centeredRatio L (q j)) ^ 2 ≤ torusLaplacianEig q := by
  unfold torusLaplacianEig
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hcos : Real.cos (torusMomentumAngle q j) =
      Real.cos (2 * Real.pi * centeredRatio L (q j)) := by
    have h1 := cos_two_pi_centeredRatio_mul_int (q j) 1
    simpa [torusMomentumAngle] using h1.symm
  rw [hcos]
  have habs : |2 * Real.pi * centeredRatio L (q j)| ≤ Real.pi := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    nlinarith [abs_centeredRatio_le_half (q j), Real.pi_pos]
  have hlb := one_sub_cos_ge_sq_div_32 habs
  have hpi2 : (4 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
  have hcr_nn : 0 ≤ (centeredRatio L (q j)) ^ 2 := sq_nonneg _
  nlinarith

private def torusCenteredVec {d L : ℕ} (q : TorusSite d L) : Vec d :=
  WithLp.toLp 2 (fun j : Fin d => centeredRatio L (q j))

private def voxel {d L : ℕ} (q : TorusSite d L) : Set (Vec d) :=
  WithLp.ofLp ⁻¹'
    Set.pi Set.univ (fun j : Fin d =>
      Set.Ico (centeredRatio L (q j) - 1 / (2 * (L : ℝ)))
              (centeredRatio L (q j) + 1 / (2 * (L : ℝ))))

private lemma measurableSet_voxel {d L : ℕ} (q : TorusSite d L) :
    MeasurableSet (voxel q) :=
  (MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage
    (PiLp.volume_preserving_ofLp (Fin d)).measurable

private lemma volume_voxel {d L : ℕ} [NeZero L] (q : TorusSite d L) :
    (volume : Measure (Vec d)) (voxel q) = ENNReal.ofReal (((L : ℝ) ^ d)⁻¹) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  unfold voxel
  rw [(PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet, volume_pi_pi]
  have hdiff : ∀ j : Fin d,
      (centeredRatio L (q j) + 1 / (2 * (L : ℝ))) -
        (centeredRatio L (q j) - 1 / (2 * (L : ℝ))) = (L : ℝ)⁻¹ := by
    intro j
    field_simp [hL_pos.ne']
    ring
  simp_rw [Real.volume_Ico, hdiff]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (inv_nonneg.mpr hL_pos.le) d, inv_pow]

private lemma centeredRatio_sep {L : ℕ} [NeZero L] {r₁ r₂ : ZMod L} (hne : r₁ ≠ r₂) :
    1 / (L : ℝ) ≤ |centeredRatio L r₁ - centeredRatio L r₂| := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  let k (r : ZMod L) : ℤ := if 2 * r.val < L then (r.val : ℤ) else (r.val : ℤ) - (L : ℤ)
  have hk_eq : ∀ r : ZMod L, centeredRatio L r = (k r : ℝ) / (L : ℝ) := by
    intro r
    unfold centeredRatio
    dsimp [k]
    split_ifs <;> push_cast <;> rfl
  have hk_ne : k r₁ ≠ k r₂ := by
    intro hkeq
    apply hne
    apply ZMod.val_injective L
    have hlt1 := ZMod.val_lt r₁
    have hlt2 := ZMod.val_lt r₂
    dsimp [k] at hkeq
    split_ifs at hkeq <;> omega
  have hk_abs : (1 : ℝ) ≤ |(k r₁ : ℝ) - (k r₂ : ℝ)| := by
    rcases lt_or_gt_of_ne hk_ne with hlt | hgt
    · have h1 : (1 : ℤ) ≤ k r₂ - k r₁ := by omega
      have h2 : (1 : ℝ) ≤ (k r₂ : ℝ) - (k r₁ : ℝ) := by exact_mod_cast h1
      rw [abs_of_nonpos (by linarith)]; linarith
    · have h1 : (1 : ℤ) ≤ k r₁ - k r₂ := by omega
      have h2 : (1 : ℝ) ≤ (k r₁ : ℝ) - (k r₂ : ℝ) := by exact_mod_cast h1
      rw [abs_of_nonneg (by linarith)]; linarith
  rw [hk_eq r₁, hk_eq r₂, ← sub_div, abs_div, abs_of_pos hL_pos]
  exact div_le_div_of_nonneg_right hk_abs hL_pos.le

private lemma voxel_disjoint {d L : ℕ} [NeZero L] :
    Pairwise (fun q₁ q₂ : TorusSite d L => Disjoint (voxel q₁) (voxel q₂)) := by
  intro q₁ q₂ hne
  rw [Set.disjoint_left]
  intro θ h1 h2
  have hex : ∃ j : Fin d, q₁ j ≠ q₂ j := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  rcases hex with ⟨j, hj⟩
  have h1j := h1 j trivial
  have h2j := h2 j trivial
  have hsep := centeredRatio_sep hj
  rcases le_total (centeredRatio L (q₁ j)) (centeredRatio L (q₂ j)) with hle | hge
  · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hsep
    have hhalf : 1 / (2 * (L : ℝ)) + 1 / (2 * (L : ℝ)) = 1 / (L : ℝ) := by ring
    linarith [h1j.2, h2j.1]
  · rw [abs_of_nonneg (sub_nonneg.mpr hge)] at hsep
    have hhalf : 1 / (2 * (L : ℝ)) + 1 / (2 * (L : ℝ)) = 1 / (L : ℝ) := by ring
    linarith [h2j.2, h1j.1]

private lemma voxel_inv_eig_le {d L : ℕ} [NeZero L] (hL4 : 4 ≤ L)
    {q : TorusSite d L} (hq : q ≠ 0) {θ : Vec d} (hθ : θ ∈ voxel q) :
    0 < ‖θ‖ ∧ (torusLaplacianEig q)⁻¹ ≤ ((d : ℝ) + 2) / ‖θ‖ ^ 2 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hex : ∃ j₀ : Fin d, q j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hq (funext hall)
  rcases hex with ⟨j₀, hj₀⟩
  have hcr_lb : 1 / (L : ℝ) ≤ |centeredRatio L (q j₀)| :=
    one_div_le_abs_centeredRatio hj₀
  have hj₀_mem := hθ j₀ trivial
  have hθ_j₀_pos : 1 / (2 * (L : ℝ)) ≤ |θ j₀| := by
    rcases le_total 0 (centeredRatio L (q j₀)) with hnn | hnp
    · rw [abs_of_nonneg hnn] at hcr_lb
      have hpos : 1 / (2 * (L : ℝ)) ≤ θ j₀ := by
        have hhalf : 1 / (L : ℝ) - 1 / (2 * (L : ℝ)) = 1 / (2 * (L : ℝ)) := by ring
        linarith [hj₀_mem.1]
      exact hpos.trans (le_abs_self _)
    · rw [abs_of_nonpos hnp] at hcr_lb
      have hneg : θ j₀ ≤ -(1 / (2 * (L : ℝ))) := by
        have hhalf : -(1 / (L : ℝ)) + 1 / (2 * (L : ℝ)) = -(1 / (2 * (L : ℝ))) := by ring
        linarith [hj₀_mem.2]
      have : 1 / (2 * (L : ℝ)) ≤ -θ j₀ := by linarith
      exact this.trans (neg_le_abs _)
  have hθ_norm_pos : 0 < ‖θ‖ := by
    have hsq_pos : 0 < ‖θ‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hterm : 0 < (θ j₀) ^ 2 := by
        have : (0 : ℝ) < 1 / (2 * (L : ℝ)) := by positivity
        have habs_pos : 0 < |θ j₀| := this.trans_le hθ_j₀_pos
        nlinarith [sq_abs (θ j₀)]
      exact lt_of_lt_of_le hterm
        (Finset.single_le_sum (fun i _ => sq_nonneg (θ i)) (Finset.mem_univ j₀))
    by_contra hle
    have h0 : ‖θ‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg θ)
    simp [h0] at hsq_pos
  refine ⟨hθ_norm_pos, ?_⟩
  have hsum_cr_pos : 1 / (L : ℝ) ^ 2 ≤ ∑ j : Fin d, (centeredRatio L (q j)) ^ 2 := by
    have h1 : (1 / (L : ℝ)) ^ 2 ≤ (centeredRatio L (q j₀)) ^ 2 := by
      rw [← sq_abs (centeredRatio L (q j₀))]
      nlinarith [hcr_lb, (by positivity : (0 : ℝ) ≤ 1 / (L : ℝ))]
    have h2 : 1 / (L : ℝ) ^ 2 = (1 / (L : ℝ)) ^ 2 := by ring
    rw [h2]
    exact h1.trans (Finset.single_le_sum (f := fun j : Fin d => (centeredRatio L (q j)) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j₀))
  have hnorm_sq_le : ‖θ‖ ^ 2 ≤ ((d : ℝ) + 2) * torusLaplacianEig q := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hcoord : ∀ j : Fin d,
        (θ j) ^ 2 ≤ 2 * (centeredRatio L (q j)) ^ 2 + 1 / (2 * (L : ℝ) ^ 2) := by
      intro j
      have hj := hθ j trivial
      have hdiff : |θ j - centeredRatio L (q j)| ≤ 1 / (2 * (L : ℝ)) := by
        rw [abs_le]
        constructor <;> linarith [hj.1, hj.2]
      have hdiff_sq : (θ j - centeredRatio L (q j)) ^ 2 ≤ (1 / (2 * (L : ℝ))) ^ 2 := by
        rw [← sq_abs (θ j - centeredRatio L (q j))]
        nlinarith [hdiff, abs_nonneg (θ j - centeredRatio L (q j))]
      have hident : (θ j) ^ 2 ≤ 2 * (centeredRatio L (q j)) ^ 2 +
          2 * (θ j - centeredRatio L (q j)) ^ 2 := by
        nlinarith [sq_nonneg (centeredRatio L (q j) - (θ j - centeredRatio L (q j)))]
      calc
        (θ j) ^ 2 ≤ 2 * (centeredRatio L (q j)) ^ 2 +
            2 * (1 / (2 * (L : ℝ))) ^ 2 := by linarith
        _ = 2 * (centeredRatio L (q j)) ^ 2 + 1 / (2 * (L : ℝ) ^ 2) := by ring
    calc
      ∑ j : Fin d, (θ j) ^ 2
          ≤ ∑ j : Fin d, (2 * (centeredRatio L (q j)) ^ 2 + 1 / (2 * (L : ℝ) ^ 2)) :=
            Finset.sum_le_sum fun j _ => hcoord j
      _ = 2 * (∑ j : Fin d, (centeredRatio L (q j)) ^ 2) +
            (d : ℝ) * (1 / (2 * (L : ℝ) ^ 2)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            simp
      _ ≤ 2 * (∑ j : Fin d, (centeredRatio L (q j)) ^ 2) +
            (d : ℝ) * (∑ j : Fin d, (centeredRatio L (q j)) ^ 2) := by
            have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
            have hhalf : 1 / (2 * (L : ℝ) ^ 2) ≤ 1 / (L : ℝ) ^ 2 := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [sq_pos_of_pos hL_pos]
            nlinarith [mul_le_mul_of_nonneg_left (hhalf.trans hsum_cr_pos) hd_nn]
      _ = ((d : ℝ) + 2) * ∑ j : Fin d, (centeredRatio L (q j)) ^ 2 := by ring
      _ ≤ ((d : ℝ) + 2) * torusLaplacianEig q :=
            mul_le_mul_of_nonneg_left (sum_centeredRatio_sq_le_torusLaplacianEig q) (by positivity)
  have heig_pos : 0 < torusLaplacianEig q := by
    have : 0 < ∑ j : Fin d, (centeredRatio L (q j)) ^ 2 :=
      lt_of_lt_of_le (by positivity) hsum_cr_pos
    exact lt_of_lt_of_le this (sum_centeredRatio_sq_le_torusLaplacianEig q)
  rw [inv_eq_one_div, div_le_div_iff₀ heig_pos (sq_pos_of_pos hθ_norm_pos)]
  linarith

private lemma inv_norm_sq_integrableOn_ball {d : ℕ} (hd : 3 ≤ d) (R : ℝ) :
    IntegrableOn (fun θ : Vec d => ((d : ℝ) + 2) / ‖θ‖ ^ 2)
      (Metric.ball (0 : Vec d) R) volume := by
  have hfin : Module.finrank ℝ (Vec d) = d := finrank_euclideanSpace_fin
  have hd1 : 1 ≤ Module.finrank ℝ (Vec d) := by omega
  have hα : (2 : ℝ) < (Module.finrank ℝ (Vec d) : ℝ) := by
    rw [hfin]
    exact_mod_cast (show 2 < d by omega)
  have hmeas : AEStronglyMeasurable (fun θ : Vec d => ((d : ℝ) + 2) / ‖θ‖ ^ 2) volume :=
    (measurable_const.div (continuous_norm.measurable.pow_const 2)).aestronglyMeasurable
  refine integrableOn_ball_of_norm_le_rpow hd1 (C := (d : ℝ) + 2) (α := 2) hα ?_ hmeas
  have h0_null : ∀ᵐ (θ : Vec d) ∂(volume.restrict (Metric.ball (0 : Vec d) R)), θ ≠ 0 := by
    have : Nontrivial (Vec d) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by omega : 0 < Module.finrank ℝ (Vec d))
    rw [ae_iff, Measure.restrict_apply' measurableSet_ball]
    have hsub : {θ : Vec d | ¬θ ≠ 0} ∩ Metric.ball (0 : Vec d) R ⊆ ({0} : Set (Vec d)) := by
      intro θ hθ
      simpa using hθ.1
    exact measure_mono_null hsub (measure_singleton (0 : Vec d))
  filter_upwards [h0_null] with θ hθ
  have hpos : 0 < ‖θ‖ := norm_pos_iff.mpr hθ
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (norm_nonneg θ), Real.rpow_two,
    div_eq_mul_inv]

private lemma cos_torusMomentumAngle_sum_int {d L : ℕ} [NeZero L]
    (q : TorusSite d L) (a : Fin d → ℤ) :
    Real.cos (∑ j : Fin d, torusMomentumAngle q j * (((a j : ZMod L).val : ℝ))) =
      Real.cos (∑ j : Fin d, torusMomentumAngle q j * (a j : ℝ)) := by
  have hL_ne : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have hterm : ∀ j : Fin d, ∃ k : ℤ,
      torusMomentumAngle q j * (((a j : ZMod L).val : ℝ)) =
        torusMomentumAngle q j * (a j : ℝ) + (k : ℝ) * (2 * Real.pi) := by
    intro j
    have hcast : ((((a j : ZMod L).val : ℕ) : ℤ) : ZMod L) = (a j : ZMod L) := by
      rw [Int.cast_natCast, ZMod.natCast_val, ZMod.cast_id]
    have hdvd : (L : ℤ) ∣ a j - (((a j : ZMod L).val : ℕ) : ℤ) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ L).mp hcast
    rcases hdvd with ⟨m, hm⟩
    refine ⟨-((q j).val : ℤ) * m, ?_⟩
    have hm_real : (((a j : ZMod L).val : ℝ)) = (a j : ℝ) - (L : ℝ) * (m : ℝ) := by
      have h1 : (((a j : ZMod L).val : ℕ) : ℤ) = a j - (L : ℤ) * m := by linarith
      exact_mod_cast h1
    unfold torusMomentumAngle
    rw [hm_real]
    push_cast
    field_simp [hL_ne]
    ring
  choose ks hks using hterm
  simp_rw [fun j => hks j, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hint_sum : ∑ j : Fin d, (ks j : ℝ) = ((∑ j : Fin d, ks j : ℤ) : ℝ) := by push_cast; rfl
  rw [hint_sum, Real.cos_add_int_mul_two_pi]

private lemma sum_cos_torusMomentum {d L : ℕ} [NeZero L] (w : TorusSite d L) :
    ∑ q : TorusSite d L,
        Real.cos (∑ j : Fin d, torusMomentumAngle q j * ((w j).val : ℝ)) =
      if w = 0 then ((L : ℝ) ^ d) else 0 := by
  have hL_ne : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have hcexp :
      ∑ q : TorusSite d L,
          Complex.exp (↑(∑ j : Fin d, torusMomentumAngle q j * ((w j).val : ℝ)) * Complex.I) =
        if w = 0 then ((L : ℂ) ^ d) else 0 := by
    have hprod_term : ∀ q : TorusSite d L,
        Complex.exp (↑(∑ j : Fin d, torusMomentumAngle q j * ((w j).val : ℝ)) * Complex.I) =
          ∏ j : Fin d,
            (Complex.exp (↑(2 * Real.pi * ((w j).val : ℝ) / (L : ℝ)) * Complex.I)) ^ (q j).val := by
      intro q
      rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← Complex.exp_nat_mul]
      unfold torusMomentumAngle
      push_cast
      ring_nf
    simp_rw [hprod_term]
    have hpi : (Finset.univ : Finset (TorusSite d L)) =
        Fintype.piFinset (fun _ : Fin d => (Finset.univ : Finset (ZMod L))) := by
      ext q; simp
    rw [hpi, ← Finset.prod_univ_sum (t := fun _ : Fin d => (Finset.univ : Finset (ZMod L)))
      (f := fun j (s : ZMod L) =>
        (Complex.exp (↑(2 * Real.pi * ((w j).val : ℝ) / (L : ℝ)) * Complex.I)) ^ s.val)]
    have h1d : ∀ r : ZMod L,
        ∑ s : ZMod L,
            (Complex.exp (↑(2 * Real.pi * (r.val : ℝ) / (L : ℝ)) * Complex.I)) ^ s.val =
          if r = 0 then (L : ℂ) else 0 := by
      intro r
      set ζ : ℂ := Complex.exp (↑(2 * Real.pi * (r.val : ℝ) / (L : ℝ)) * Complex.I)
      have hrange : ∑ s : ZMod L, ζ ^ s.val = ∑ k ∈ Finset.range L, ζ ^ k := by
        rcases L with _ | m
        · exact (NeZero.ne 0 rfl).elim
        · exact Fin.sum_univ_eq_sum_range (fun k => ζ ^ k) (m + 1)
      rw [hrange]
      by_cases hr0 : r = 0
      · subst hr0
        have hζ1 : ζ = 1 := by simp [ζ]
        simp [hζ1]
      · simp only [hr0, ↓reduceIte]
        have hr_val_pos : 0 < r.val := by
          by_contra h0
          have hv0 : r.val = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h0)
          exact hr0 (ZMod.val_injective L (by simpa using hv0))
        have hr_lt : r.val < L := ZMod.val_lt r
        have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
        have hζ_ne1 : ζ ≠ 1 := by
          intro h1
          rw [Complex.exp_eq_one_iff] at h1
          rcases h1 with ⟨k, hk⟩
          have hk_im : (↑k * (2 * ↑Real.pi * Complex.I)).im = (k : ℝ) * (2 * Real.pi) := by
            have : (↑k : ℂ) * (2 * ↑Real.pi * Complex.I) =
                ↑((k : ℝ) * (2 * Real.pi)) * Complex.I := by push_cast; ring
            rw [this, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im]
            ring
          have him := congrArg Complex.im hk
          rw [hk_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im] at him
          have him2 : (k : ℝ) * (2 * Real.pi) = ((r.val : ℝ) / (L : ℝ)) * (2 * Real.pi) := by
            rw [← him]; ring
          have hkr : (k : ℝ) = (r.val : ℝ) / (L : ℝ) :=
            mul_right_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) him2
          have h0_lt : (0 : ℝ) < (k : ℝ) := by
            rw [hkr]; exact div_pos (by exact_mod_cast hr_val_pos) hL_pos
          have hlt_1 : (k : ℝ) < 1 := by
            rw [hkr, div_lt_one hL_pos]; exact_mod_cast hr_lt
          have hk0 : (0 : ℤ) < k := by exact_mod_cast h0_lt
          have hk1 : k < (1 : ℤ) := by exact_mod_cast hlt_1
          omega
        rw [geom_sum_eq hζ_ne1 L]
        have hζL : ζ ^ L = 1 := by
          dsimp [ζ]
          rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
          refine ⟨(r.val : ℤ), ?_⟩
          have hcancel : (L : ℝ) * (2 * Real.pi * (r.val : ℝ) / (L : ℝ)) =
              (r.val : ℝ) * (2 * Real.pi) := by
            field_simp [hL_ne]
          have h1 : (L : ℂ) * (↑(2 * Real.pi * (r.val : ℝ) / (L : ℝ)) * Complex.I) =
              ↑((L : ℝ) * (2 * Real.pi * (r.val : ℝ) / (L : ℝ))) * Complex.I := by
            push_cast; ring
          rw [h1, hcancel]
          push_cast
          ring
        rw [hζL, sub_self, zero_div]
    simp_rw [fun j => h1d (w j)]
    by_cases hw0 : w = 0
    · subst hw0
      simp
    · simp only [hw0, ↓reduceIte]
      have hex : ∃ j₀ : Fin d, w j₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hw0 (funext hall)
      rcases hex with ⟨j₀, hj₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
  have hre := congrArg Complex.re hcexp
  simp only [Complex.re_sum, Complex.exp_ofReal_mul_I_re] at hre
  rw [hre]
  split_ifs
  · have hc : ((L : ℂ) ^ d) = ↑((L : ℝ) ^ d) := by push_cast; rfl
    rw [hc, Complex.ofReal_re]
  · simp

private lemma torusFourierSq_eq_double_sum {d n L : ℕ} [NeZero L]
    (q : TorusSite d L) (σ : TorusSite d L → Spin n) :
    torusFourierSq q σ =
      ∑ y : TorusSite d L, ∑ z : TorusSite d L,
        Real.cos (∑ j : Fin d, torusMomentumAngle q j * (((z - y) j).val : ℝ)) *
          spinDot (σ y) (σ z) := by
  unfold torusFourierSq
  have hsq : ∀ a : Fin n,
      (∑ x : TorusSite d L,
          Real.cos (∑ j : Fin d, torusMomentumAngle q j * ((x j).val : ℝ)) * (σ x).1 a) ^ 2 +
        (∑ x : TorusSite d L,
          Real.sin (∑ j : Fin d, torusMomentumAngle q j * ((x j).val : ℝ)) * (σ x).1 a) ^ 2 =
      ∑ y : TorusSite d L, ∑ z : TorusSite d L,
        Real.cos (∑ j : Fin d, torusMomentumAngle q j * (((z - y) j).val : ℝ)) *
          ((σ y).1 a * (σ z).1 a) := by
    intro a
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    have hcos_sub :
        Real.cos (∑ j : Fin d, torusMomentumAngle q j * (((z - y) j).val : ℝ)) =
          Real.cos ((∑ j : Fin d, torusMomentumAngle q j * ((z j).val : ℝ)) -
            (∑ j : Fin d, torusMomentumAngle q j * ((y j).val : ℝ))) := by
      have h3 : (∑ j : Fin d, torusMomentumAngle q j * (((z - y) j).val : ℝ)) =
          ∑ j : Fin d, torusMomentumAngle q j *
            ((((((z j).val : ℤ) - ((y j).val : ℤ) : ℤ) : ZMod L).val : ℝ)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj : ((((z j).val : ℤ) - ((y j).val : ℤ) : ℤ) : ZMod L) = (z - y) j := by
          simp only [Pi.sub_apply, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
        rw [hj]
      rw [h3, cos_torusMomentumAngle_sum_int, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun _ _ => by push_cast; ring
    rw [hcos_sub, Real.cos_sub]
    ring
  simp_rw [hsq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  unfold spinDot
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun _ _ => ?_
  simp [mul_comm]

private lemma pointwise_wiener_khinchin {d n L : ℕ} [NeZero L]
    (w : TorusSite d L) (σ : TorusSite d L → Spin n) :
    (((L : ℝ) ^ d) ^ 2)⁻¹ *
        ∑ q : TorusSite d L,
          Real.cos (∑ j : Fin d, torusMomentumAngle q j * ((w j).val : ℝ)) *
            torusFourierSq q σ =
      ((L : ℝ) ^ d)⁻¹ * ∑ y : TorusSite d L, spinDot (σ y) (σ (y + w)) := by
  have hL_ne : (L : ℝ) ^ d ≠ 0 := pow_ne_zero d (by exact_mod_cast NeZero.ne L)
  simp_rw [torusFourierSq_eq_double_sum]
  have hpush :
      ∑ q : TorusSite d L,
          Real.cos (∑ j : Fin d, torusMomentumAngle q j * ((w j).val : ℝ)) *
            ∑ y : TorusSite d L, ∑ z : TorusSite d L,
              Real.cos (∑ j : Fin d, torusMomentumAngle q j * (((z - y) j).val : ℝ)) *
                spinDot (σ y) (σ z) =
        ∑ q : TorusSite d L, ∑ y : TorusSite d L, ∑ z : TorusSite d L,
          Real.cos (∑ j : Fin d, torusMomentumAngle q j * ((w j).val : ℝ)) *
            (Real.cos (∑ j : Fin d, torusMomentumAngle q j * (((z - y) j).val : ℝ)) *
              spinDot (σ y) (σ z)) := by
    refine Finset.sum_congr rfl fun q _ => ?_
    simp_rw [Finset.mul_sum]
  have hswap :
      ∑ q : TorusSite d L, ∑ y : TorusSite d L, ∑ z : TorusSite d L,
          Real.cos (∑ j : Fin d, torusMomentumAngle q j * ((w j).val : ℝ)) *
            (Real.cos (∑ j : Fin d, torusMomentumAngle q j * (((z - y) j).val : ℝ)) *
              spinDot (σ y) (σ z)) =
        ∑ y : TorusSite d L, ∑ z : TorusSite d L,
          (∑ q : TorusSite d L,
            Real.cos (∑ j : Fin d, torusMomentumAngle q j * ((w j).val : ℝ)) *
              Real.cos (∑ j : Fin d, torusMomentumAngle q j * (((z - y) j).val : ℝ))) *
            spinDot (σ y) (σ z) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
  rw [hpush, hswap]
  have hprod_cos : ∀ (y z q : TorusSite d L),
      Real.cos (∑ j : Fin d, torusMomentumAngle q j * ((w j).val : ℝ)) *
        Real.cos (∑ j : Fin d, torusMomentumAngle q j * (((z - y) j).val : ℝ)) =
      (1 / 2 : ℝ) *
        (Real.cos (∑ j : Fin d, torusMomentumAngle q j * (((z - y - w) j).val : ℝ)) +
         Real.cos (∑ j : Fin d, torusMomentumAngle q j * (((z - y + w) j).val : ℝ))) := by
    intro y z q
    have hminus :
        Real.cos (∑ j : Fin d, torusMomentumAngle q j * (((z - y - w) j).val : ℝ)) =
          Real.cos ((∑ j : Fin d, torusMomentumAngle q j * (((z - y) j).val : ℝ)) -
            (∑ j : Fin d, torusMomentumAngle q j * ((w j).val : ℝ))) := by
      have heq : (∑ j : Fin d, torusMomentumAngle q j * (((z - y - w) j).val : ℝ)) =
          ∑ j : Fin d, torusMomentumAngle q j *
            ((((((z - y) j).val : ℤ) - ((w j).val : ℤ) : ℤ) : ZMod L).val : ℝ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj : (((((z - y) j).val : ℤ) - ((w j).val : ℤ) : ℤ) : ZMod L) = (z - y - w) j := by
          simp only [Pi.sub_apply, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
        rw [hj]
      rw [heq, cos_torusMomentumAngle_sum_int, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun _ _ => by push_cast; ring
    have hplus :
        Real.cos (∑ j : Fin d, torusMomentumAngle q j * (((z - y + w) j).val : ℝ)) =
          Real.cos ((∑ j : Fin d, torusMomentumAngle q j * (((z - y) j).val : ℝ)) +
            (∑ j : Fin d, torusMomentumAngle q j * ((w j).val : ℝ))) := by
      have heq : (∑ j : Fin d, torusMomentumAngle q j * (((z - y + w) j).val : ℝ)) =
          ∑ j : Fin d, torusMomentumAngle q j *
            ((((((z - y) j).val : ℤ) + ((w j).val : ℤ) : ℤ) : ZMod L).val : ℝ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj : (((((z - y) j).val : ℤ) + ((w j).val : ℤ) : ℤ) : ZMod L) = (z - y + w) j := by
          simp only [Pi.add_apply, Pi.sub_apply, Int.cast_add, Int.cast_natCast,
            ZMod.natCast_zmod_val]
        rw [hj]
      rw [heq, cos_torusMomentumAngle_sum_int, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun _ _ => by push_cast; ring
    rw [hminus, hplus, Real.cos_sub, Real.cos_add]
    ring
  simp_rw [hprod_cos, ← Finset.mul_sum, Finset.sum_add_distrib, sum_cos_torusMomentum]
  have hinner : ∀ y : TorusSite d L,
      ∑ z : TorusSite d L,
          ((1 / 2 : ℝ) *
            ((if z - y - w = 0 then (L : ℝ) ^ d else 0) +
             (if z - y + w = 0 then (L : ℝ) ^ d else 0))) *
          spinDot (σ y) (σ z) =
        (1 / 2 : ℝ) * ((L : ℝ) ^ d) *
          (spinDot (σ y) (σ (y + w)) + spinDot (σ y) (σ (y - w))) := by
    intro y
    have hcond1 : ∀ z : TorusSite d L, (z - y - w = 0) ↔ (z = y + w) := fun z => by
      constructor <;> intro h
      · calc z = (z - y - w) + (y + w) := by abel
             _ = y + w := by rw [h, zero_add]
      · subst h; abel
    have hcond2 : ∀ z : TorusSite d L, (z - y + w = 0) ↔ (z = y - w) := fun z => by
      constructor <;> intro h
      · calc z = (z - y + w) + (y - w) := by abel
             _ = y - w := by rw [h, zero_add]
      · subst h; abel
    simp_rw [hcond1, hcond2]
    have hsplit : ∀ z : TorusSite d L,
        ((1 / 2 : ℝ) *
          ((if z = y + w then (L : ℝ) ^ d else 0) +
           (if z = y - w then (L : ℝ) ^ d else 0))) * spinDot (σ y) (σ z) =
        (if z = y + w then (1 / 2 : ℝ) * ((L : ℝ) ^ d) * spinDot (σ y) (σ z) else 0) +
        (if z = y - w then (1 / 2 : ℝ) * ((L : ℝ) ^ d) * spinDot (σ y) (σ z) else 0) := by
      intro z
      split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  simp_rw [hinner, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hshift_sum :
      ∑ y : TorusSite d L, spinDot (σ y) (σ (y - w)) =
        ∑ y : TorusSite d L, spinDot (σ y) (σ (y + w)) := by
    refine Fintype.sum_equiv (Equiv.subRight w) _ _ fun y => ?_
    simp only [Equiv.subRight_apply, sub_add_cancel, spinDot_symm]
  rw [hshift_sum]
  field_simp [hL_ne]
  ring

private lemma card_torusSite (d L : ℕ) [NeZero L] :
    (Fintype.card (TorusSite d L) : ℝ) = (L : ℝ) ^ d := by
  have hc : Fintype.card (TorusSite d L) = L ^ d := by
    simp [TorusSite, ZMod.card]
  exact_mod_cast hc

private lemma torusFourierSq_nonneg {d n L : ℕ} [NeZero L]
    (q : TorusSite d L) (σ : TorusSite d L → Spin n) :
    0 ≤ torusFourierSq q σ :=
  Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

private lemma continuous_torusFourierSq {d n L : ℕ} [NeZero L] (q : TorusSite d L) :
    Continuous (torusFourierSq (d := d) (n := n) (L := L) q) := by
  unfold torusFourierSq
  refine continuous_finsetSum _ fun a _ => ?_
  refine ((continuous_finsetSum _ fun x _ => ?_).pow 2).add
    ((continuous_finsetSum _ fun x _ => ?_).pow 2)
  · exact continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) a).comp
      (continuous_subtype_val.comp (continuous_apply x)))
  · exact continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) a).comp
      (continuous_subtype_val.comp (continuous_apply x)))

private def shiftTorus {d n L : ℕ} (z : TorusSite d L)
    (σ : TorusSite d L → Spin n) : TorusSite d L → Spin n :=
  fun x => σ (x + z)

private lemma torusSpinLaw_map_shift {d n L : ℕ} [NeZero L] [NeZero n]
    (β : ℝ) (z : TorusSite d L) :
    (torusSpinLaw d n L β).map (shiftTorus z) = torusSpinLaw d n L β := by
  unfold torusSpinLaw
  refine tilted_map_eq_self (continuous_torusEnergy β).measurable ?_ ?_
  · have heq : (shiftTorus (n := n) z) =
        MeasurableEquiv.piCongrLeft (fun _ : TorusSite d L => Spin n) (Equiv.addRight z).symm := by
      ext σ x
      rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, cast_eq]
      rfl
    rw [heq]
    exact measurePreserving_piCongrLeft (fun _ : TorusSite d L => uniformSpin n)
      (Equiv.addRight z).symm
  · intro σ
    unfold torusEnergy
    congr 1
    have hinj : Function.Injective (Sym2.map (fun x : TorusSite d L => x + z)) :=
      Sym2.map.injective (add_left_injective z)
    have himg : (torusEdges d L).image (Sym2.map (fun x : TorusSite d L => x + z)) =
        torusEdges d L := by
      refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_image_of_injective _ hinj])
      intro e he
      rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
      simp only [torusEdges, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_image, torusNeighbors, Finset.mem_insert, Finset.mem_singleton] at he₀ ⊢
      rcases he₀ with ⟨x, y, ⟨i, rfl | rfl⟩, rfl⟩
      · refine ⟨x + z, (x + z) + torusUnitStep i, ⟨i, Or.inl rfl⟩, ?_⟩
        have : x + torusUnitStep i + z = (x + z) + torusUnitStep i := by abel
        simp [this]
      · refine ⟨x + z, (x + z) - torusUnitStep i, ⟨i, Or.inr rfl⟩, ?_⟩
        have : x - torusUnitStep i + z = (x + z) - torusUnitStep i := by abel
        simp [this]
    conv_rhs => rw [← himg]
    rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
    refine Finset.sum_congr rfl fun e _ => ?_
    refine Sym2.ind (fun _ _ => rfl) e

private def siteToVec {d : ℕ} (x : Site d) : Vec d :=
  WithLp.toLp 2 (fun j : Fin d => (x j : ℝ))

private lemma periodicMeasure_isStationary (d n L : ℕ) [NeZero L] [NeZero n] (β : ℝ) :
    IsStationary (periodicMeasure d n L β) := by
  intro z
  unfold periodicMeasure
  have hmeas_tc : Measurable (torusToConfig (d := d) (n := n) (L := L)) :=
    measurable_pi_iff.mpr fun x => measurable_pi_apply (fun i => (x i : ZMod L))
  have hmeas_sh : Measurable (shiftSite (d := d) (n := n) z) :=
    measurable_pi_iff.mpr fun x => measurable_pi_apply (x + z)
  let zbar : TorusSite d L := fun i => (z i : ZMod L)
  have hmeas_st : Measurable (shiftTorus (n := n) zbar) :=
    measurable_pi_iff.mpr fun y => measurable_pi_apply (y + zbar)
  have hcomm : shiftSite z ∘ torusToConfig (d := d) (n := n) (L := L) =
      torusToConfig ∘ shiftTorus zbar := by
    funext σ x
    dsimp [shiftSite, torusToConfig, shiftTorus, zbar]
    congr 1
    ext i
    simp [Int.cast_add]
  rw [Measure.map_map hmeas_sh hmeas_tc, hcomm, ← Measure.map_map hmeas_tc hmeas_st,
    torusSpinLaw_map_shift β zbar]

private lemma cos_torusMomentumAngle_eq_cos_centeredVec {d L : ℕ} [NeZero L]
    (q : TorusSite d L) (x : Site d) :
    Real.cos (∑ j : Fin d, torusMomentumAngle q j * (((x j : ZMod L).val : ℝ))) =
      Real.cos (2 * Real.pi * inner ℝ (torusCenteredVec q) (siteToVec x)) := by
  rw [cos_torusMomentumAngle_sum_int q x]
  have hinner : 2 * Real.pi * inner ℝ (torusCenteredVec q) (siteToVec x) =
      ∑ j : Fin d, 2 * Real.pi * centeredRatio L (q j) * (x j : ℝ) := by
    rw [PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [torusCenteredVec, siteToVec]
    simp [mul_assoc, mul_comm, mul_left_comm]
  rw [hinner]
  have hdiff : ∃ K : ℤ,
      (∑ j : Fin d, 2 * Real.pi * centeredRatio L (q j) * (x j : ℝ)) =
        (∑ j : Fin d, torusMomentumAngle q j * (x j : ℝ)) + (K : ℝ) * (2 * Real.pi) := by
    have hL_ne0 : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
    have hj : ∀ j : Fin d, ∃ kj : ℤ,
        2 * Real.pi * centeredRatio L (q j) * (x j : ℝ) =
          torusMomentumAngle q j * (x j : ℝ) + (kj : ℝ) * (2 * Real.pi) := by
      intro j
      unfold centeredRatio torusMomentumAngle
      split_ifs
      · exact ⟨0, by push_cast; ring⟩
      · refine ⟨-x j, ?_⟩
        push_cast
        field_simp [hL_ne0]
        ring
    choose ks hks using hj
    refine ⟨∑ j : Fin d, ks j, ?_⟩
    simp_rw [fun j => hks j, Finset.sum_add_distrib, ← Finset.sum_mul]
    push_cast
    rfl
  rcases hdiff with ⟨K, hK⟩
  rw [hK, Real.cos_add_int_mul_two_pi]

private lemma periodicMeasure_twoPoint_eq_fourier (d n L : ℕ) [NeZero L] [NeZero n]
    (β : ℝ) (x : Site d) :
    twoPoint (periodicMeasure d n L β) x =
      ((L : ℝ) ^ d)⁻¹ *
        ∑ q : TorusSite d L,
          Real.cos (2 * Real.pi * inner ℝ (torusCenteredVec q) (siteToVec x)) *
            (((L : ℝ) ^ d)⁻¹ * ∫ σ, torusFourierSq q σ ∂(torusSpinLaw d n L β)) := by
  let P := torusSpinLaw d n L β
  have hL_ne : (L : ℝ) ^ d ≠ 0 := pow_ne_zero d (by exact_mod_cast NeZero.ne L)
  have hmeas_tc : AEMeasurable (torusToConfig (d := d) (n := n) (L := L)) P :=
    (measurable_pi_iff.mpr fun y => measurable_pi_apply (fun i => (y i : ZMod L))).aemeasurable
  let xbar : TorusSite d L := fun j => (x j : ZMod L)
  have hcont_c : Continuous (fun ω : Config d n => spinDot (ω 0) (ω x)) :=
    continuous_spinDot.comp
      ((continuous_apply (0 : Site d) : Continuous fun ω : Config d n => ω 0).prodMk
        (continuous_apply x))
  have hcont_t : ∀ a b : TorusSite d L,
      Continuous (fun σ : TorusSite d L → Spin n => spinDot (σ a) (σ b)) := fun a b =>
    continuous_spinDot.comp
      ((continuous_apply a : Continuous fun σ : TorusSite d L → Spin n => σ a).prodMk
        (continuous_apply b))
  have htwo_torus :
      twoPoint (periodicMeasure d n L β) x = ∫ σ, spinDot (σ 0) (σ xbar) ∂P := by
    unfold twoPoint periodicMeasure
    rw [integral_map hmeas_tc hcont_c.aestronglyMeasurable]
    congr 1
    ext σ
    dsimp [torusToConfig, xbar]
    have h0 : (fun _ : Fin d => ((0 : ℤ) : ZMod L)) = 0 := by ext i; simp
    rw [h0]
  have hshift_eq : ∀ y : TorusSite d L,
      ∫ σ, spinDot (σ 0) (σ xbar) ∂P = ∫ σ, spinDot (σ y) (σ (y + xbar)) ∂P := by
    intro y
    have hmp := torusSpinLaw_map_shift (n := n) β y
    have hmeas_st : AEMeasurable (shiftTorus (n := n) y) P :=
      (measurable_pi_iff.mpr fun z => measurable_pi_apply (z + y)).aemeasurable
    calc ∫ σ, spinDot (σ 0) (σ xbar) ∂P
        = ∫ τ, spinDot (τ 0) (τ xbar) ∂(P.map (shiftTorus y)) := by rw [hmp]
      _ = ∫ σ, spinDot (σ (0 + y)) (σ (xbar + y)) ∂P :=
          integral_map hmeas_st (hcont_t 0 xbar).aestronglyMeasurable
      _ = ∫ σ, spinDot (σ y) (σ (y + xbar)) ∂P := by simp [add_comm]
  have havg :
      ∫ σ, spinDot (σ 0) (σ xbar) ∂P =
        ∫ σ, (((L : ℝ) ^ d)⁻¹ * ∑ y : TorusSite d L, spinDot (σ y) (σ (y + xbar))) ∂P := by
    rw [integral_const_mul, integral_finsetSum _ fun y _ =>
      (hcont_t y (y + xbar)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)]
    simp_rw [← hshift_eq]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_torusSite,
      inv_mul_cancel_left₀ hL_ne]
  rw [htwo_torus, havg]
  have hwk : (fun σ : TorusSite d L → Spin n =>
      ((L : ℝ) ^ d)⁻¹ * ∑ y : TorusSite d L, spinDot (σ y) (σ (y + xbar))) =
      fun σ => (((L : ℝ) ^ d) ^ 2)⁻¹ *
        ∑ q : TorusSite d L,
          Real.cos (∑ j : Fin d, torusMomentumAngle q j * ((xbar j).val : ℝ)) *
            torusFourierSq q σ := funext fun σ => (pointwise_wiener_khinchin xbar σ).symm
  rw [hwk]
  rw [integral_const_mul, integral_finsetSum _ fun q _ =>
    ((continuous_torusFourierSq q).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _]
  simp_rw [integral_const_mul]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  dsimp [xbar]
  rw [cos_torusMomentumAngle_eq_cos_centeredVec q x]
  ring

private def boxKernel {d : ℕ} (R : ℕ) (θ : Vec d) : ℝ :=
  (((box (d := d) R).card : ℝ)⁻¹ *
    ∑ x ∈ box (d := d) R, Real.cos (2 * Real.pi * inner ℝ θ (siteToVec x))) ^ 2 +
  (((box (d := d) R).card : ℝ)⁻¹ *
    ∑ x ∈ box (d := d) R, Real.sin (2 * Real.pi * inner ℝ θ (siteToVec x))) ^ 2

private lemma boxKernel_eq_double_cos {d : ℕ} (R : ℕ) (θ : Vec d) :
    boxKernel R θ =
      (((box (d := d) R).card : ℝ) ^ 2)⁻¹ *
        ∑ x ∈ box (d := d) R, ∑ y ∈ box (d := d) R,
          Real.cos (2 * Real.pi * inner ℝ θ (siteToVec (y - x))) := by
  unfold boxKernel
  have hsub : ∀ x y : Site d,
      2 * Real.pi * inner ℝ θ (siteToVec (y - x)) =
        (2 * Real.pi * inner ℝ θ (siteToVec y)) -
          (2 * Real.pi * inner ℝ θ (siteToVec x)) := by
    intro x y
    have hsv : siteToVec (y - x) = siteToVec y - siteToVec x := by
      ext j
      simp [siteToVec]
    rw [hsv, inner_sub_right]
    ring
  have hsum_cos :
      (∑ x ∈ box (d := d) R, ∑ y ∈ box (d := d) R,
        (Real.cos (2 * Real.pi * inner ℝ θ (siteToVec y)) *
          Real.cos (2 * Real.pi * inner ℝ θ (siteToVec x)) +
         Real.sin (2 * Real.pi * inner ℝ θ (siteToVec y)) *
          Real.sin (2 * Real.pi * inner ℝ θ (siteToVec x)))) =
      (∑ x ∈ box (d := d) R, Real.cos (2 * Real.pi * inner ℝ θ (siteToVec x))) ^ 2 +
      (∑ x ∈ box (d := d) R, Real.sin (2 * Real.pi * inner ℝ θ (siteToVec x))) ^ 2 := by
    simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sq]
  simp_rw [hsub, Real.cos_sub]
  rw [hsum_cos]
  ring

private lemma boxKernel_bounds {d : ℕ} (R : ℕ) (θ : Vec d) :
    0 ≤ boxKernel R θ ∧ boxKernel R θ ≤ 1 := by
  refine ⟨add_nonneg (sq_nonneg _) (sq_nonneg _), ?_⟩
  rw [boxKernel_eq_double_cos]
  have hcard_pos : (0 : ℝ) < ((box (d := d) R).card : ℝ) := by
    rw [card_box_eq]; positivity
  calc
    (((box (d := d) R).card : ℝ) ^ 2)⁻¹ *
        ∑ x ∈ box (d := d) R, ∑ y ∈ box (d := d) R,
          Real.cos (2 * Real.pi * inner ℝ θ (siteToVec (y - x)))
        ≤ (((box (d := d) R).card : ℝ) ^ 2)⁻¹ *
            ∑ _x ∈ box (d := d) R, ∑ _y ∈ box (d := d) R, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Real.cos_le_one _)
            (by positivity)
    _ = 1 := by
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
          field_simp [hcard_pos.ne']

/-! ### Part 3: Low/high frequency splitting and torus box-pair sum bound -/

private lemma integral_inv_norm_sq_ball_eq {d : ℕ} {r : ℝ} (hr : 0 < r) :
    ∫ θ in Metric.ball (0 : Vec d) r, ((d : ℝ) + 2) / ‖θ‖ ^ 2 ∂volume =
      r ^ d * (r ^ 2)⁻¹ *
        ∫ η in Metric.ball (0 : Vec d) 1, ((d : ℝ) + 2) / ‖η‖ ^ 2 ∂volume := by
  let f (θ : Vec d) : ℝ := ((d : ℝ) + 2) / ‖θ‖ ^ 2
  have hball : r • Metric.ball (0 : Vec d) 1 = Metric.ball (0 : Vec d) r := by
    ext y
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne', Metric.mem_ball, Metric.mem_ball,
      dist_zero_right, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr), inv_mul_lt_iff₀ hr, mul_one]
  have hcomp := (volume : Measure (Vec d)).setIntegral_comp_smul_of_pos f
    (Metric.ball (0 : Vec d) 1) hr
  rw [finrank_euclideanSpace_fin, hball, smul_eq_mul] at hcomp
  have hf_smul : ∀ η : Vec d, f (r • η) = (r ^ 2)⁻¹ * f η := by
    intro η
    dsimp [f]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow]
    by_cases h0 : ‖η‖ = 0
    · simp [h0]
    · field_simp [hr.ne', h0]
  simp_rw [hf_smul] at hcomp
  rw [integral_const_mul] at hcomp
  have hrd_ne : r ^ d ≠ 0 := pow_ne_zero d hr.ne'
  calc ∫ θ in Metric.ball (0 : Vec d) r, f θ ∂volume
      = r ^ d * ((r ^ d)⁻¹ * ∫ θ in Metric.ball (0 : Vec d) r, f θ ∂volume) := by
          rw [← mul_assoc, mul_inv_cancel₀ hrd_ne, one_mul]
    _ = r ^ d * ((r ^ 2)⁻¹ * ∫ η in Metric.ball (0 : Vec d) 1, f η ∂volume) := by
          rw [← hcomp]
    _ = r ^ d * (r ^ 2)⁻¹ * ∫ η in Metric.ball (0 : Vec d) 1, f η ∂volume := by ring

private lemma voxel_subset_low_ball {d L : ℕ} [NeZero L] (hd : 3 ≤ d)
    {l : ℝ} (hl : 0 < l) (hL_large : 2 * (d : ℝ) * l ≤ (L : ℝ))
    {q : TorusSite d L} (hq_low : ‖torusCenteredVec q‖ < 1 / l) :
    voxel q ⊆ Metric.ball (0 : Vec d) (2 / l) := by
  intro θ hθ
  rw [Metric.mem_ball, dist_zero_right]
  have hL_pos : (0 : ℝ) < (L : ℝ) := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    linarith [mul_pos (mul_pos zero_lt_two hd_pos) hl]
  have hdiff_sq : ‖θ - torusCenteredVec q‖ ^ 2 ≤ (1 / l) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hcoord : ∀ j : Fin d,
        ((θ - torusCenteredVec q) j) ^ 2 ≤ 1 / (4 * (L : ℝ) ^ 2) := by
      intro j
      have hj := hθ j trivial
      have habs : |θ j - centeredRatio L (q j)| ≤ 1 / (2 * (L : ℝ)) := by
        rw [abs_le]
        constructor <;> linarith [hj.1, hj.2]
      have hsq : (θ j - centeredRatio L (q j)) ^ 2 ≤ (1 / (2 * (L : ℝ))) ^ 2 := by
        rw [← sq_abs (θ j - centeredRatio L (q j))]
        nlinarith [habs, abs_nonneg (θ j - centeredRatio L (q j))]
      change (θ j - centeredRatio L (q j)) ^ 2 ≤ _
      calc (θ j - centeredRatio L (q j)) ^ 2
          ≤ (1 / (2 * (L : ℝ))) ^ 2 := hsq
        _ = 1 / (4 * (L : ℝ) ^ 2) := by ring
    calc ∑ j : Fin d, ((θ - torusCenteredVec q) j) ^ 2
        ≤ ∑ _j : Fin d, (1 / (4 * (L : ℝ) ^ 2)) := Finset.sum_le_sum fun j _ => hcoord j
      _ = (d : ℝ) / (4 * (L : ℝ) ^ 2) := by
          simp [div_eq_mul_inv]
      _ ≤ 1 / l ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
          have hL2 : (2 * (d : ℝ) * l) ^ 2 ≤ (L : ℝ) ^ 2 := by
            nlinarith [mul_pos (mul_pos zero_lt_two (by positivity : (0 : ℝ) < (d : ℝ))) hl]
          nlinarith [sq_nonneg l]
      _ = (1 / l) ^ 2 := by ring
  have hdiff_le : ‖θ - torusCenteredVec q‖ ≤ 1 / l := by
    nlinarith [norm_nonneg (θ - torusCenteredVec q), (by positivity : (0 : ℝ) < 1 / l)]
  have htri : ‖θ‖ ≤ ‖torusCenteredVec q‖ + ‖θ - torusCenteredVec q‖ := by
    simpa using norm_add_le (torusCenteredVec q) (θ - torusCenteredVec q)
  have htwo_div : 1 / l + 1 / l = 2 / l := by ring
  linarith

private lemma sum_boxKernel_torusSite {d M L : ℕ} [NeZero L] (hML : 2 * M < L) :
    ((L : ℝ) ^ d)⁻¹ *
        ∑ q : TorusSite d L,
          (((box (d := d) M).card : ℝ) ^ 2 * boxKernel M (torusCenteredVec q)) =
      ((box (d := d) M).card : ℝ) := by
  have hL_ne : (L : ℝ) ^ d ≠ 0 := pow_ne_zero d (by exact_mod_cast NeZero.ne L)
  have hcard_pos : (0 : ℝ) < ((box (d := d) M).card : ℝ) := by
    rw [card_box_eq]; positivity
  have hFA_eq : ∀ q : TorusSite d L,
      ((box (d := d) M).card : ℝ) ^ 2 * boxKernel M (torusCenteredVec q) =
        ∑ x ∈ box (d := d) M, ∑ y ∈ box (d := d) M,
          Real.cos (∑ j : Fin d, torusMomentumAngle q j * ((((y - x) j : ZMod L).val : ℝ))) := by
    intro q
    rw [boxKernel_eq_double_cos,
      mul_inv_cancel_left₀ (pow_ne_zero 2 hcard_pos.ne')]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    exact (cos_torusMomentumAngle_eq_cos_centeredVec q (y - x)).symm
  simp_rw [hFA_eq]
  have hswap :
      (∑ q : TorusSite d L, ∑ x ∈ box (d := d) M, ∑ y ∈ box (d := d) M,
          Real.cos (∑ j : Fin d, torusMomentumAngle q j * ((((y - x) j : ZMod L).val : ℝ)))) =
        ∑ x ∈ box (d := d) M, ∑ y ∈ box (d := d) M, ∑ q : TorusSite d L,
          Real.cos (∑ j : Fin d, torusMomentumAngle q j * ((((y - x) j : ZMod L).val : ℝ))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
  rw [hswap]
  have hpair : ∀ x ∈ box (d := d) M, ∀ y ∈ box (d := d) M,
      ∑ q : TorusSite d L,
          Real.cos (∑ j : Fin d, torusMomentumAngle q j * ((((y - x) j : ZMod L).val : ℝ))) =
        if y = x then (L : ℝ) ^ d else 0 := by
    intro x hx y hy
    let w : TorusSite d L := fun j => ((y - x) j : ZMod L)
    change ∑ q : TorusSite d L,
        Real.cos (∑ j : Fin d, torusMomentumAngle q j * ((w j).val : ℝ)) = _
    rw [sum_cos_torusMomentum w]
    have hw_iff : w = 0 ↔ y = x := by
      constructor
      · intro hw0
        ext j
        have hj0 : ((y j - x j : ℤ) : ZMod L) = 0 := congrFun hw0 j
        have hdvd : (L : ℤ) ∣ (y j - x j) :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd (y j - x j) L).mp hj0
        rcases hdvd with ⟨k, hk⟩
        have hxj : (x j).natAbs ≤ M :=
          (Finset.le_sup (f := fun i : Fin d => (x i).natAbs) (Finset.mem_univ j)).trans
            (mem_box_iff_linfNorm.mp hx)
        have hyj : (y j).natAbs ≤ M :=
          (Finset.le_sup (f := fun i : Fin d => (y i).natAbs) (Finset.mem_univ j)).trans
            (mem_box_iff_linfNorm.mp hy)
        have habs_lt : (y j - x j).natAbs < L := by omega
        have habs_eq : (y j - x j).natAbs = L * k.natAbs := by
          rw [hk, Int.natAbs_mul, Int.natAbs_natCast]
        rcases eq_or_ne k 0 with rfl | hk0
        · simp at hk; omega
        · have hk1 : 1 ≤ k.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hk0)
          nlinarith
      · rintro rfl
        ext j
        simp [w]
    simp [hw_iff]
  have hsum_x : ∀ x ∈ box (d := d) M,
      ∑ y ∈ box (d := d) M,
          (∑ q : TorusSite d L,
            Real.cos (∑ j : Fin d, torusMomentumAngle q j * ((((y - x) j : ZMod L).val : ℝ)))) =
        (L : ℝ) ^ d := by
    intro x hx
    rw [Finset.sum_congr rfl fun y hy => hpair x hx y hy]
    simp [hx]
  rw [Finset.sum_congr rfl hsum_x, Finset.sum_const, nsmul_eq_mul]
  field_simp [hL_ne]

private lemma stationary_block_sq_eq {d n : ℕ} (K : ℕ)
    (η : Measure (Config d n)) [IsProbabilityMeasure η] (hstat : IsStationary η) :
    ∫ ω, ‖((box (d := d) K).card : ℝ)⁻¹ • ∑ x ∈ box (d := d) K, (ω x : Vec n)‖ ^ 2 ∂η =
      (((box (d := d) K).card : ℝ) ^ 2)⁻¹ *
        ∑ x ∈ box (d := d) K, ∑ y ∈ box (d := d) K, twoPoint η (y - x) := by
  have hcont_pair : ∀ a b : Site d,
      Continuous (fun ω : Config d n => spinDot (ω a) (ω b)) := fun a b =>
    continuous_spinDot.comp
      ((continuous_apply a : Continuous fun ω : Config d n => ω a).prodMk (continuous_apply b))
  have hpt_sq : ∀ ω : Config d n,
      ‖((box (d := d) K).card : ℝ)⁻¹ • ∑ x ∈ box (d := d) K, (ω x : Vec n)‖ ^ 2 =
        (((box (d := d) K).card : ℝ) ^ 2)⁻¹ *
          ∑ x ∈ box (d := d) K, ∑ y ∈ box (d := d) K, spinDot (ω x) (ω y) := by
    intro ω
    rw [← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right, sum_inner]
    simp_rw [inner_sum]
    change ((box (d := d) K).card : ℝ)⁻¹ * (((box (d := d) K).card : ℝ)⁻¹ *
        ∑ x ∈ box (d := d) K, ∑ y ∈ box (d := d) K, spinDot (ω x) (ω y)) = _
    ring
  simp_rw [hpt_sq]
  rw [integral_const_mul, integral_finsetSum _ fun x _ =>
    (continuous_finsetSum _ fun y _ => hcont_pair x y).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)]
  have hstat_pair : ∀ x y : Site d,
      ∫ ω, spinDot (ω x) (ω y) ∂η = twoPoint η (y - x) := by
    intro x y
    unfold twoPoint
    have hcont_sh : Continuous (shiftSite (d := d) (n := n) x) :=
      continuous_pi fun z => continuous_apply (z + x)
    calc ∫ ω, spinDot (ω x) (ω y) ∂η
        = ∫ ω, spinDot (ω (0 + x)) (ω ((y - x) + x)) ∂η := by
          simp [zero_add, sub_add_cancel]
      _ = ∫ ω', spinDot (ω' 0) (ω' (y - x)) ∂(η.map (shiftSite x)) :=
          (integral_map hcont_sh.aemeasurable
            (hcont_pair 0 (y - x)).aestronglyMeasurable).symm
      _ = ∫ ω', spinDot (ω' 0) (ω' (y - x)) ∂η := by rw [hstat x]
  have hinner_sum : ∀ x ∈ box (d := d) K,
      ∫ ω, (∑ y ∈ box (d := d) K, spinDot (ω x) (ω y)) ∂η =
        ∑ y ∈ box (d := d) K, twoPoint η (y - x) := by
    intro x _
    rw [integral_finsetSum _ fun y _ =>
      (hcont_pair x y).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)]
    exact Finset.sum_congr rfl fun y _ => hstat_pair x y
  rw [Finset.sum_congr rfl hinner_sum]

private lemma periodicMeasure_box_pair_sum_eq_fourier {d n L : ℕ} [NeZero L] [NeZero n]
    (β : ℝ) (M : ℕ) :
    ∑ x ∈ box (d := d) M, ∑ y ∈ box (d := d) M,
        twoPoint (periodicMeasure d n L β) (y - x) =
      ((L : ℝ) ^ d)⁻¹ *
        ∑ q : TorusSite d L,
          (((box (d := d) M).card : ℝ) ^ 2 * boxKernel M (torusCenteredVec q)) *
            (((L : ℝ) ^ d)⁻¹ * ∫ σ, torusFourierSq q σ ∂(torusSpinLaw d n L β)) := by
  have hcard_pos : (0 : ℝ) < ((box (d := d) M).card : ℝ) := by
    rw [card_box_eq]; positivity
  simp_rw [periodicMeasure_twoPoint_eq_fourier d n L β, ← Finset.mul_sum]
  congr 1
  have hswap :
      (∑ x ∈ box (d := d) M, ∑ y ∈ box (d := d) M, ∑ q : TorusSite d L,
          Real.cos (2 * Real.pi * inner ℝ (torusCenteredVec q) (siteToVec (y - x))) *
            (((L : ℝ) ^ d)⁻¹ * ∫ σ, torusFourierSq q σ ∂(torusSpinLaw d n L β))) =
        ∑ q : TorusSite d L,
          (∑ x ∈ box (d := d) M, ∑ y ∈ box (d := d) M,
            Real.cos (2 * Real.pi * inner ℝ (torusCenteredVec q) (siteToVec (y - x)))) *
            (((L : ℝ) ^ d)⁻¹ * ∫ σ, torusFourierSq q σ ∂(torusSpinLaw d n L β)) := by
    rw [Finset.sum_comm]
    calc (∑ y ∈ box (d := d) M, ∑ x ∈ box (d := d) M, ∑ q : TorusSite d L,
            Real.cos (2 * Real.pi * inner ℝ (torusCenteredVec q) (siteToVec (y - x))) *
              (((L : ℝ) ^ d)⁻¹ * ∫ σ, torusFourierSq q σ ∂(torusSpinLaw d n L β)))
        = ∑ x ∈ box (d := d) M, ∑ q : TorusSite d L, ∑ y ∈ box (d := d) M,
            Real.cos (2 * Real.pi * inner ℝ (torusCenteredVec q) (siteToVec (y - x))) *
              (((L : ℝ) ^ d)⁻¹ * ∫ σ, torusFourierSq q σ ∂(torusSpinLaw d n L β)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ q : TorusSite d L, ∑ x ∈ box (d := d) M, ∑ y ∈ box (d := d) M,
            Real.cos (2 * Real.pi * inner ℝ (torusCenteredVec q) (siteToVec (y - x))) *
              (((L : ℝ) ^ d)⁻¹ * ∫ σ, torusFourierSq q σ ∂(torusSpinLaw d n L β)) :=
          Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun q _ => ?_
          simp_rw [← Finset.sum_mul]
  rw [hswap]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [boxKernel_eq_double_cos, mul_inv_cancel_left₀ (pow_ne_zero 2 hcard_pos.ne')]

private lemma torus_zeroMode_le_block_sq {d n L : ℕ} [NeZero L] [NeZero n]
    (β : ℝ) (K : ℕ) :
    ((((L : ℝ) ^ d) ^ 2)⁻¹ * ∫ σ, torusFourierSq 0 σ ∂(torusSpinLaw d n L β)) ≤
      ∫ ω, ‖((box (d := d) K).card : ℝ)⁻¹ • ∑ x ∈ box (d := d) K, (ω x : Vec n)‖ ^ 2
        ∂(periodicMeasure d n L β) := by
  have hcard_pos : (0 : ℝ) < ((box (d := d) K).card : ℝ) := by
    rw [card_box_eq]; positivity
  rw [stationary_block_sq_eq K (periodicMeasure d n L β) (periodicMeasure_isStationary d n L β),
    periodicMeasure_box_pair_sum_eq_fourier β K]
  let cMode (q : TorusSite d L) : ℝ :=
    ((L : ℝ) ^ d)⁻¹ * ∫ σ, torusFourierSq q σ ∂(torusSpinLaw d n L β)
  have hcMode_nn : ∀ q : TorusSite d L, 0 ≤ cMode q := fun q =>
    mul_nonneg (by positivity) (integral_nonneg fun σ => torusFourierSq_nonneg q σ)
  have h0vec : torusCenteredVec (0 : TorusSite d L) = 0 := by
    ext j; simp [torusCenteredVec, centeredRatio]
  have hK0 : boxKernel K (torusCenteredVec (0 : TorusSite d L)) = 1 := by
    rw [h0vec, boxKernel_eq_double_cos]
    simp only [inner_zero_left, mul_zero, Real.cos_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    field_simp [hcard_pos.ne']
  have hle_sum :
      (((box (d := d) K).card : ℝ) ^ 2 * boxKernel K (torusCenteredVec (0 : TorusSite d L))) *
          cMode 0 ≤
        ∑ q : TorusSite d L,
          (((box (d := d) K).card : ℝ) ^ 2 * boxKernel K (torusCenteredVec q)) * cMode q :=
    Finset.single_le_sum
      (fun q _ => mul_nonneg (mul_nonneg (sq_nonneg _) (boxKernel_bounds K _).1) (hcMode_nn q))
      (Finset.mem_univ (0 : TorusSite d L))
  rw [hK0, mul_one] at hle_sum
  have hmul := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hle_sum (by positivity : (0 : ℝ) ≤ ((L : ℝ) ^ d)⁻¹))
    (by positivity : (0 : ℝ) ≤ (((box (d := d) K).card : ℝ) ^ 2)⁻¹)
  refine le_trans ?_ hmul
  dsimp [cMode]
  field_simp [hcard_pos.ne', (pow_ne_zero d (by exact_mod_cast NeZero.ne L) : (L : ℝ) ^ d ≠ 0)]
  exact le_rfl

private lemma torus_box_pair_sum_le {d n L M : ℕ} [NeZero L] [NeZero n]
    (hd : 3 ≤ d) (hL_even : Even L) (hL4 : 4 ≤ L) {β : ℝ} (hβ : 0 < β)
    (hML : 2 * M < L) (hL_large : 2 * (d : ℝ) * (2 * (M : ℝ) + 1) ≤ (L : ℝ)) :
    let l : ℝ := 2 * (M : ℝ) + 1
    let I₁ : ℝ := ∫ η in Metric.ball (0 : Vec d) 1, ((d : ℝ) + 2) / ‖η‖ ^ 2 ∂volume
    let a₀ : ℝ := (((L : ℝ) ^ d) ^ 2)⁻¹ * ∫ σ, torusFourierSq 0 σ ∂(torusSpinLaw d n L β)
    ∑ x ∈ box (d := d) M, ∑ y ∈ box (d := d) M, twoPoint (periodicMeasure d n L β) (y - x) ≤
      ((box (d := d) M).card : ℝ) ^ 2 * a₀ +
        ((n : ℝ) / β) * ((2 : ℝ) ^ d * (1 / 4 : ℝ) * I₁ + 1) * l ^ (d + 2) := by
  intro l I₁ a₀
  have hl_pos : 0 < l := by dsimp [l]; positivity
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hcard_l : ((box (d := d) M).card : ℝ) = l ^ d := by
    rw [card_box_eq]
    dsimp [l]
    push_cast
    rfl
  let FA (q : TorusSite d L) : ℝ :=
    ((box (d := d) M).card : ℝ) ^ 2 * boxKernel M (torusCenteredVec q)
  let cMode (q : TorusSite d L) : ℝ :=
    ((L : ℝ) ^ d)⁻¹ * ∫ σ, torusFourierSq q σ ∂(torusSpinLaw d n L β)
  have hFA_nn : ∀ q : TorusSite d L, 0 ≤ FA q := fun q =>
    mul_nonneg (sq_nonneg _) (boxKernel_bounds M _).1
  have hFA_le : ∀ q : TorusSite d L, FA q ≤ (l ^ d) ^ 2 := fun q => by
    dsimp [FA]
    rw [hcard_l]
    exact mul_le_of_le_one_right (sq_nonneg _) (boxKernel_bounds M _).2
  have hcMode_nn : ∀ q : TorusSite d L, 0 ≤ cMode q := fun q =>
    mul_nonneg (by positivity) (integral_nonneg fun σ => torusFourierSq_nonneg q σ)
  have hcMode_ir : ∀ q : TorusSite d L, q ≠ 0 →
      cMode q ≤ ((n : ℝ) / β) * (torusLaplacianEig q)⁻¹ := by
    intro q hq
    have hir := (torus_infrared_bound d n L hL_even hL4 β hβ q hq).2
    rw [card_torusSite d L] at hir
    calc cMode q
        ≤ (n : ℝ) / (β * torusLaplacianEig q) := hir
      _ = ((n : ℝ) / β) * (torusLaplacianEig q)⁻¹ := by ring
  rw [periodicMeasure_box_pair_sum_eq_fourier β M]
  change ((L : ℝ) ^ d)⁻¹ * ∑ q : TorusSite d L, FA q * cMode q ≤ _
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : TorusSite d L)), mul_add]
  have h0_term : ((L : ℝ) ^ d)⁻¹ * (FA 0 * cMode 0) = ((box (d := d) M).card : ℝ) ^ 2 * a₀ := by
    have h0vec : torusCenteredVec (0 : TorusSite d L) = 0 := by
      ext j; simp [torusCenteredVec, centeredRatio]
    have hcard_pos : (0 : ℝ) < ((box (d := d) M).card : ℝ) := by rw [hcard_l]; positivity
    have hK0 : boxKernel M (torusCenteredVec (0 : TorusSite d L)) = 1 := by
      rw [h0vec, boxKernel_eq_double_cos]
      simp only [inner_zero_left, mul_zero, Real.cos_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      field_simp [hcard_pos.ne']
    dsimp [FA, cMode, a₀]
    rw [hK0, mul_one]
    ring
  rw [h0_term]
  let S := Finset.univ.erase (0 : TorusSite d L)
  let Q_low := S.filter (fun q => ‖torusCenteredVec q‖ < 1 / l)
  let Q_high := S.filter (fun q => ¬(‖torusCenteredVec q‖ < 1 / l))
  have hsplit : ∑ q ∈ S, FA q * cMode q =
      (∑ q ∈ Q_low, FA q * cMode q) + (∑ q ∈ Q_high, FA q * cMode q) :=
    (Finset.sum_filter_add_sum_filter_not S (fun q => ‖torusCenteredVec q‖ < 1 / l) _).symm
  change ((box (d := d) M).card : ℝ) ^ 2 * a₀ + ((L : ℝ) ^ d)⁻¹ * ∑ q ∈ S, FA q * cMode q ≤ _
  rw [hsplit, mul_add]
  -- Bound on Q_low
  have hlow_bound :
      ((L : ℝ) ^ d)⁻¹ * ∑ q ∈ Q_low, FA q * cMode q ≤
        ((n : ℝ) / β) * ((2 : ℝ) ^ d * (1 / 4 : ℝ) * I₁) * l ^ (d + 2) := by
    have hterm_low : ∀ q ∈ Q_low,
        FA q * cMode q ≤ (l ^ d) ^ 2 * (((n : ℝ) / β) * (torusLaplacianEig q)⁻¹) := by
      intro q hq
      have hqS : q ∈ S := (Finset.mem_filter.mp hq).1
      have hq0 : q ≠ 0 := Finset.ne_of_mem_erase hqS
      have hir_q := hcMode_ir q hq0
      exact mul_le_mul (hFA_le q) hir_q (hcMode_nn q) (sq_nonneg _)
    have hsum1 :
        ((L : ℝ) ^ d)⁻¹ * ∑ q ∈ Q_low, FA q * cMode q ≤
          (l ^ d) ^ 2 * ((n : ℝ) / β) *
            ∑ q ∈ Q_low, ((L : ℝ) ^ d)⁻¹ * (torusLaplacianEig q)⁻¹ := by
      calc ((L : ℝ) ^ d)⁻¹ * ∑ q ∈ Q_low, FA q * cMode q
          ≤ ((L : ℝ) ^ d)⁻¹ *
              ∑ q ∈ Q_low, (l ^ d) ^ 2 * (((n : ℝ) / β) * (torusLaplacianEig q)⁻¹) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_low) (by positivity)
        _ = (l ^ d) ^ 2 * ((n : ℝ) / β) *
              ∑ q ∈ Q_low, ((L : ℝ) ^ d)⁻¹ * (torusLaplacianEig q)⁻¹ := by
            simp_rw [← Finset.mul_sum]
            ring
    let B_low := Metric.ball (0 : Vec d) (2 / l)
    have hintB_low := inv_norm_sq_integrableOn_ball hd (2 / l)
    have hvox_sub : ∀ q ∈ Q_low, voxel q ⊆ B_low := by
      intro q hq
      exact voxel_subset_low_ball hd hl_pos hL_large (Finset.mem_filter.mp hq).2
    have hsum_eig :
        ∑ q ∈ Q_low, ((L : ℝ) ^ d)⁻¹ * (torusLaplacianEig q)⁻¹ ≤
          ∫ θ in B_low, ((d : ℝ) + 2) / ‖θ‖ ^ 2 ∂volume := by
      have hq_vox : ∀ q ∈ Q_low,
          ((L : ℝ) ^ d)⁻¹ * (torusLaplacianEig q)⁻¹ ≤
            ∫ θ in voxel q, ((d : ℝ) + 2) / ‖θ‖ ^ 2 ∂volume := by
        intro q hq
        have hq0 : q ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_filter.mp hq).1
        have hconst : ((L : ℝ) ^ d)⁻¹ * (torusLaplacianEig q)⁻¹ =
            ∫ _θ in voxel q, (torusLaplacianEig q)⁻¹ ∂volume := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, volume_voxel q,
            ENNReal.toReal_ofReal (by positivity)]
        rw [hconst]
        have hfin_v : (volume : Measure (Vec d)) (voxel q) ≠ ∞ := by
          rw [volume_voxel q]; exact ENNReal.ofReal_ne_top
        exact setIntegral_mono_on (integrableOn_const hfin_v)
          (hintB_low.mono_set (hvox_sub q hq)) (measurableSet_voxel q)
          (fun θ hθ => (voxel_inv_eig_le hL4 hq0 hθ).2)
      calc ∑ q ∈ Q_low, ((L : ℝ) ^ d)⁻¹ * (torusLaplacianEig q)⁻¹
          ≤ ∑ q ∈ Q_low, ∫ θ in voxel q, ((d : ℝ) + 2) / ‖θ‖ ^ 2 ∂volume :=
            Finset.sum_le_sum hq_vox
        _ = ∫ θ in (⋃ q ∈ Q_low, voxel q), ((d : ℝ) + 2) / ‖θ‖ ^ 2 ∂volume := by
            refine (integral_biUnion_finset Q_low (fun q _ => measurableSet_voxel q)
              (fun q₁ _ q₂ _ hne => voxel_disjoint hne)
              (fun q hq => hintB_low.mono_set (hvox_sub q hq))).symm
        _ ≤ ∫ θ in B_low, ((d : ℝ) + 2) / ‖θ‖ ^ 2 ∂volume := by
            refine setIntegral_mono_set hintB_low (ae_of_all _ fun _ => by positivity) ?_
            exact Filter.Eventually.of_forall (Set.iUnion₂_subset hvox_sub)
    have hscale := integral_inv_norm_sq_ball_eq (d := d) (by positivity : (0 : ℝ) < 2 / l)
    change ∫ θ in B_low, ((d : ℝ) + 2) / ‖θ‖ ^ 2 ∂volume =
      (2 / l) ^ d * ((2 / l) ^ 2)⁻¹ * I₁ at hscale
    refine hsum1.trans ?_
    refine (mul_le_mul_of_nonneg_left hsum_eig (by positivity)).trans ?_
    rw [hscale, div_pow, pow_add l d 2]
    have hld_ne : l ^ d ≠ 0 := pow_ne_zero d hl_pos.ne'
    have halg :
        (l ^ d) ^ 2 * ((n : ℝ) / β) * (((2 : ℝ) ^ d / l ^ d) * ((2 / l) ^ 2)⁻¹ * I₁) =
          ((n : ℝ) / β) * ((2 : ℝ) ^ d * (1 / 4 : ℝ) * I₁) * (l ^ d * l ^ 2) := by
      field_simp [hl_pos.ne', hld_ne]
      ring
    exact le_of_eq halg
  -- Bound on Q_high
  have hhigh_bound :
      ((L : ℝ) ^ d)⁻¹ * ∑ q ∈ Q_high, FA q * cMode q ≤
        ((n : ℝ) / β) * l ^ (d + 2) := by
    have hterm_high : ∀ q ∈ Q_high, FA q * cMode q ≤ FA q * (((n : ℝ) / β) * l ^ 2) := by
      intro q hq
      have hqS : q ∈ S := (Finset.mem_filter.mp hq).1
      have hq0 : q ≠ 0 := Finset.ne_of_mem_erase hqS
      have hge : 1 / l ≤ ‖torusCenteredVec q‖ := not_lt.mp (Finset.mem_filter.mp hq).2
      have hsq_ge : (1 / l) ^ 2 ≤ torusLaplacianEig q := by
        calc (1 / l) ^ 2
            ≤ ‖torusCenteredVec q‖ ^ 2 := by
              nlinarith [norm_nonneg (torusCenteredVec q), (by positivity : (0 : ℝ) < 1 / l)]
          _ = ∑ j : Fin d, (centeredRatio L (q j)) ^ 2 := by
              rw [EuclideanSpace.real_norm_sq_eq]
              rfl
          _ ≤ torusLaplacianEig q := sum_centeredRatio_sq_le_torusLaplacianEig q
      have heig_pos : 0 < torusLaplacianEig q := lt_of_lt_of_le (by positivity) hsq_ge
      have heig_inv : (torusLaplacianEig q)⁻¹ ≤ l ^ 2 := by
        rw [inv_eq_one_div, one_div_pow, div_le_iff₀ heig_pos, ← div_le_iff₀' (sq_pos_of_pos hl_pos)] at *
        linarith [div_le_one_of_le₀ hsq_ge heig_pos.le,
          (show (1 : ℝ) / l ^ 2 ≤ torusLaplacianEig q by simpa [one_div_pow] using hsq_ge)]
      exact mul_le_mul_of_nonneg_left
        ((hcMode_ir q hq0).trans (mul_le_mul_of_nonneg_left heig_inv (by positivity)))
        (hFA_nn q)
    calc ((L : ℝ) ^ d)⁻¹ * ∑ q ∈ Q_high, FA q * cMode q
        ≤ ((L : ℝ) ^ d)⁻¹ * ∑ q ∈ Q_high, FA q * (((n : ℝ) / β) * l ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_high) (by positivity)
      _ = (((n : ℝ) / β) * l ^ 2) * (((L : ℝ) ^ d)⁻¹ * ∑ q ∈ Q_high, FA q) := by
          rw [← Finset.sum_mul]
          ring
      _ ≤ (((n : ℝ) / β) * l ^ 2) * (((L : ℝ) ^ d)⁻¹ * ∑ q : TorusSite d L, FA q) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg hFA_nn) (by positivity))
            (by positivity)
      _ = (((n : ℝ) / β) * l ^ 2) * ((box (d := d) M).card : ℝ) := by
          dsimp [FA]
          rw [sum_boxKernel_torusSite hML]
      _ = ((n : ℝ) / β) * l ^ (d + 2) := by
          rw [hcard_l, pow_add l d 2]
          ring
  linarith

private lemma tendsto_zeroMode_of_twoPoint_lim {d n : ℕ} [NeZero n]
    {Ls : ℕ → ℕ} (hL_pos : ∀ j, NeZero (Ls j)) (β : ℝ)
    {μ : Measure (Config d n)} [IsProbabilityMeasure μ] (hμ_stat : IsStationary μ)
    (hμ_van : VanishingBlockSecondMoment μ)
    (htwo_lim : ∀ z : Site d,
      Tendsto (fun j : ℕ =>
        let _ := hL_pos j
        twoPoint (periodicMeasure d n (Ls j) β) z)
        atTop (nhds (twoPoint μ z))) :
    Tendsto
      (fun j : ℕ =>
        let _ := hL_pos j
        ((((Ls j : ℝ) ^ d) ^ 2)⁻¹ *
          ∫ σ, torusFourierSq 0 σ ∂(torusSpinLaw d n (Ls j) β)))
      atTop (nhds 0) := by
  let a₀_seq (j : ℕ) : ℝ :=
    let _ := hL_pos j
    ((((Ls j : ℝ) ^ d) ^ 2)⁻¹ *
      ∫ σ, torusFourierSq 0 σ ∂(torusSpinLaw d n (Ls j) β))
  have ha₀_nn : ∀ j : ℕ, 0 ≤ a₀_seq j := by
    intro j
    let _ := hL_pos j
    exact mul_nonneg (by positivity)
      (integral_nonneg fun σ => torusFourierSq_nonneg 0 σ)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hevK : ∀ᶠ K : ℕ in atTop,
      ∫ ω, ‖((box (d := d) K).card : ℝ)⁻¹ • ∑ x ∈ box (d := d) K, (ω x : Vec n)‖ ^ 2 ∂μ <
        ε / 2 :=
    hμ_van.eventually (gt_mem_nhds (half_pos hε))
  rcases hevK.exists with ⟨K, hK⟩
  have hK_conv :
      Tendsto (fun j : ℕ =>
        let _ := hL_pos j
        ∫ ω, ‖((box (d := d) K).card : ℝ)⁻¹ • ∑ x ∈ box (d := d) K, (ω x : Vec n)‖ ^ 2
          ∂(periodicMeasure d n (Ls j) β))
        atTop
        (nhds (∫ ω, ‖((box (d := d) K).card : ℝ)⁻¹ • ∑ x ∈ box (d := d) K, (ω x : Vec n)‖ ^ 2
          ∂μ)) := by
    have hsum_lim :
        Tendsto (fun j : ℕ =>
          let _ := hL_pos j
          (((box (d := d) K).card : ℝ) ^ 2)⁻¹ *
            ∑ x ∈ box (d := d) K, ∑ y ∈ box (d := d) K,
              twoPoint (periodicMeasure d n (Ls j) β) (y - x))
          atTop
          (nhds ((((box (d := d) K).card : ℝ) ^ 2)⁻¹ *
            ∑ x ∈ box (d := d) K, ∑ y ∈ box (d := d) K, twoPoint μ (y - x))) :=
      (tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ => htwo_lim (y - x)).const_mul _
    rw [← stationary_block_sq_eq K μ hμ_stat] at hsum_lim
    refine hsum_lim.congr fun j => ?_
    have _ := hL_pos j
    exact (stationary_block_sq_eq K (periodicMeasure d n (Ls j) β)
      (periodicMeasure_isStationary d n (Ls j) β)).symm
  have hevj : ∀ᶠ j : ℕ in atTop,
      (let _ := hL_pos j
       ∫ ω, ‖((box (d := d) K).card : ℝ)⁻¹ • ∑ x ∈ box (d := d) K, (ω x : Vec n)‖ ^ 2
         ∂(periodicMeasure d n (Ls j) β)) < ε :=
    hK_conv.eventually (gt_mem_nhds (by linarith))
  filter_upwards [hevj] with j hj
  let _ := hL_pos j
  have hle := torus_zeroMode_le_block_sq (d := d) (n := n) (L := Ls j) β K
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha₀_nn j)]
  exact lt_of_le_of_lt hle hj

private lemma box_sum_le_of_box2R_pair_sum {d : ℕ} {G : Site d → ℝ}
    (hG_nn : ∀ x : Site d, 0 ≤ G x) {C₁ : ℝ} (hC₁_nn : 0 ≤ C₁) {R : ℕ} (hR : 1 ≤ R)
    (hbox2R : ∑ x ∈ box (d := d) (2 * R), ∑ y ∈ box (d := d) (2 * R), G (y - x) ≤
      C₁ * (2 * ((2 * R : ℕ) : ℝ) + 1) ^ (d + 2)) :
    ∑ z ∈ box (d := d) R, G z ≤ (25 * (2 : ℝ) ^ d * C₁) * (R : ℝ) ^ 2 := by
  let M : ℕ := 2 * R
  let l : ℝ := 2 * (M : ℝ) + 1
  let Φ : Site d × Site d → Site d × Site d := fun p => (p.2, p.2 + p.1)
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨z₁, x₁⟩ ⟨z₂, x₂⟩ h
    simp only [Φ, Prod.mk.injEq] at h
    rcases h with ⟨rfl, hsum⟩
    exact Prod.ext (add_left_cancel hsum) rfl
  have hΦ_sub :
      ((box (d := d) R) ×ˢ (box (d := d) R)).image Φ ⊆
        (box (d := d) M) ×ˢ (box (d := d) M) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨⟨z, x⟩, hzx, rfl⟩
    rcases Finset.mem_product.mp hzx with ⟨hz, hx⟩
    dsimp only [Φ] at hz hx ⊢
    rw [mem_box_iff_linfNorm] at hz hx
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · rw [mem_box_iff_linfNorm]
      exact hx.trans (by dsimp [M]; omega)
    · rw [mem_box_iff_linfNorm]
      unfold linfNorm
      refine Finset.sup_le fun i _ => ?_
      have hzi : (z i).natAbs ≤ R :=
        (Finset.le_sup (f := fun k : Fin d => (z k).natAbs) (Finset.mem_univ i)).trans hz
      have hxi : (x i).natAbs ≤ R :=
        (Finset.le_sup (f := fun k : Fin d => (x k).natAbs) (Finset.mem_univ i)).trans hx
      have hadd : (x i + z i).natAbs ≤ (x i).natAbs + (z i).natAbs := Int.natAbs_add_le _ _
      simp only [Pi.add_apply, M]
      omega
  have hcount :
      ((box (d := d) R).card : ℝ) * ∑ z ∈ box (d := d) R, G z ≤
        ∑ x ∈ box (d := d) M, ∑ y ∈ box (d := d) M, G (y - x) := by
    calc ((box (d := d) R).card : ℝ) * ∑ z ∈ box (d := d) R, G z
        = ∑ z ∈ box (d := d) R, ∑ _x ∈ box (d := d) R, G z := by
            simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      _ = ∑ p ∈ (box (d := d) R) ×ˢ (box (d := d) R), G ((Φ p).2 - (Φ p).1) := by
            rw [Finset.sum_product]
            refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => ?_
            simp [Φ]
      _ = ∑ q ∈ ((box (d := d) R) ×ˢ (box (d := d) R)).image Φ, G (q.2 - q.1) :=
            (Finset.sum_image (f := fun q : Site d × Site d => G (q.2 - q.1))
              (fun _ _ _ _ h => hΦ_inj h)).symm
      _ ≤ ∑ q ∈ (box (d := d) M) ×ˢ (box (d := d) M), G (q.2 - q.1) :=
            Finset.sum_le_sum_of_subset_of_nonneg hΦ_sub fun q _ _ => hG_nn (q.2 - q.1)
      _ = ∑ x ∈ box (d := d) M, ∑ y ∈ box (d := d) M, G (y - x) :=
            Finset.sum_product _ _ _
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hl_eq : l = 4 * (R : ℝ) + 1 := by
    dsimp [l, M]
    push_cast
    ring
  have hcardR_eq : ((box (d := d) R).card : ℝ) = (2 * (R : ℝ) + 1) ^ d := by
    rw [card_box_eq]
    push_cast
    rfl
  have hcardR_pos : (0 : ℝ) < ((box (d := d) R).card : ℝ) := by
    rw [hcardR_eq]; positivity
  have hpow_d : l ^ d ≤ (2 : ℝ) ^ d * ((box (d := d) R).card : ℝ) := by
    rw [hcardR_eq, ← mul_pow, hl_eq]
    refine pow_le_pow_left₀ (by positivity) ?_ d
    linarith
  have hpow_2 : l ^ 2 ≤ 25 * (R : ℝ) ^ 2 := by
    rw [hl_eq]
    nlinarith
  have hpow_d2 :
      l ^ (d + 2) ≤ (25 * (2 : ℝ) ^ d * (R : ℝ) ^ 2) * ((box (d := d) R).card : ℝ) := by
    rw [pow_add l d 2]
    calc l ^ d * l ^ 2
        ≤ ((2 : ℝ) ^ d * ((box (d := d) R).card : ℝ)) * (25 * (R : ℝ) ^ 2) :=
          mul_le_mul hpow_d hpow_2 (sq_nonneg _) (by positivity)
      _ = (25 * (2 : ℝ) ^ d * (R : ℝ) ^ 2) * ((box (d := d) R).card : ℝ) := by ring
  have hprod_le :
      ((box (d := d) R).card : ℝ) * ∑ z ∈ box (d := d) R, G z ≤
        ((25 * (2 : ℝ) ^ d * C₁) * (R : ℝ) ^ 2) * ((box (d := d) R).card : ℝ) := by
    calc ((box (d := d) R).card : ℝ) * ∑ z ∈ box (d := d) R, G z
        ≤ C₁ * l ^ (d + 2) := hcount.trans hbox2R
      _ ≤ C₁ * ((25 * (2 : ℝ) ^ d * (R : ℝ) ^ 2) * ((box (d := d) R).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow_d2 hC₁_nn
      _ = ((25 * (2 : ℝ) ^ d * C₁) * (R : ℝ) ^ 2) * ((box (d := d) R).card : ℝ) := by ring
  rw [mul_comm ((box (d := d) R).card : ℝ)] at hprod_le
  exact le_of_mul_le_mul_right hprod_le hcardR_pos

end BlockMassAux

/-- **Section 12 (`twoPoint_box_mass`, Eq. (12.3))**:
For `d ≥ 3`, `n ∈ {2, 3}`, `0 < β ≤ β_c`, and any stationary zero-field Gibbs state `μ` at `β`,
the two-point function `G = twoPoint μ` satisfies `0 ≤ G x` for all `x` and
`∑_{z ∈ box R} G z ≤ C R^2` for all `R ≥ 1`. -/
theorem twoPoint_box_mass
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (u : Spin n)
    (β : ℝ) (hβ : 0 < β) (hc : β ≤ betaC d n u)
    (μ : Measure (Config d n)) (hg : IsZeroFieldGibbsState β μ) (hs : IsStationary μ) :
    BoxMassBound (twoPoint μ) := by
  have : NeZero d := ⟨by omega⟩
  have : NeZero n := ⟨by rcases hn with rfl | rfl <;> omega⟩
  have : IsProbabilityMeasure μ := hg.1
  -- 1. Identify μ with the unique stationary zero-field Gibbs state and obtain vanishing block moment
  obtain ⟨ρ, hρ_prob, hρ_stat, hρ_per, hρ_van, _⟩ :=
    (lemma_2_2_from_below d n hd hn u).2.2 β hβ hc
  have : IsProbabilityMeasure ρ := hρ_prob
  have huniq := (theorem_5_1_stationary_uniqueness d n hd hn β hβ ρ hρ_stat hρ_per hρ_van).2.2
  have hμ_eq_ρ : μ = ρ := huniq μ hg hs
  have hμ_van : VanishingBlockSecondMoment μ := hμ_eq_ρ ▸ hρ_van
  -- 2. Extract a locally convergent subsequence of even periodic measures at fixed β
  let Lseq : ℕ → ℕ := fun m => 2 * (m + 2)
  have hL_pos : ∀ m : ℕ, NeZero (Lseq m) := fun m => ⟨by dsimp [Lseq]; omega⟩
  have hL4 : ∀ m : ℕ, 4 ≤ Lseq m := fun m => by dsimp [Lseq]; omega
  have hL_even : ∀ m : ℕ, Even (Lseq m) := fun m => ⟨m + 2, by dsimp [Lseq]; ring⟩
  have hL_tendsto : Tendsto Lseq atTop atTop :=
    tendsto_atTop_mono (f := fun m : ℕ => m) (fun m => by dsimp [Lseq]; omega) tendsto_id
  let ν_prob : ℕ → ProbabilityMeasure (Config d n) := fun m =>
    let _ := hL_pos m
    ⟨periodicMeasure d n (Lseq m) β, inferInstance⟩
  obtain ⟨μ_lim, φ, hφ_mono, hν_conv⟩ := CompactSpace.tendsto_subseq ν_prob
  let μ₀ : Measure (Config d n) := (μ_lim : Measure (Config d n))
  have : IsProbabilityMeasure μ₀ := inferInstance
  have hμ₀_local :
      LocalConverges (fun j => @periodicMeasure d n (Lseq (φ j)) (hL_pos (φ j)) β) μ₀ := by
    intro Λ f hf
    let F_bdd : Config d n →ᵇ ℝ :=
      BoundedContinuousFunction.mkOfCompact
        ⟨fun ω : Config d n => f (fun x : ↥Λ => ω x),
          hf.comp (continuous_pi fun x => continuous_apply x.1)⟩
    exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν_conv F_bdd
  have hμ₀_per : IsPeriodicLimit d n β μ₀ :=
    ⟨fun j => Lseq (φ j), fun _ => β, fun j => hL_pos (φ j),
      fun j => (by dsimp only; have := hL4 (φ j); omega),
      fun _ => hβ.le,
      hL_tendsto.comp hφ_mono.tendsto_atTop,
      tendsto_const_nhds,
      hμ₀_local⟩
  have hμ₀_stat : IsStationary μ₀ := by
    intro z
    have hcont_sh : Continuous (shiftSite (d := d) (n := n) z) :=
      continuous_pi fun x => continuous_apply (x + z)
    have : IsProbabilityMeasure (μ₀.map (shiftSite z)) :=
      ⟨by rw [Measure.map_apply hcont_sh.measurable MeasurableSet.univ, Set.preimage_univ,
        measure_univ]⟩
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    let f_sh : Config d n →ᵇ ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨fun ω => f (shiftSite z ω), f.continuous.comp hcont_sh⟩
    have hlim1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν_conv f_sh
    have hlim2 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν_conv f
    have heq_seq : ∀ j : ℕ,
        ∫ ω, f_sh ω ∂((ν_prob (φ j) : Measure (Config d n))) =
          ∫ ω, f ω ∂((ν_prob (φ j) : Measure (Config d n))) := by
      intro j
      dsimp [ν_prob, f_sh]
      have _ := hL_pos (φ j)
      have hst := BlockMassAux.periodicMeasure_isStationary d n (Lseq (φ j)) β z
      have := (integral_map hcont_sh.aemeasurable f.continuous.aestronglyMeasurable
        (μ := periodicMeasure d n (Lseq (φ j)) β)).symm
      rwa [hst] at this
    have hlim1' : Tendsto
        (fun j : ℕ => ∫ ω, f ω ∂((ν_prob (φ j) : Measure (Config d n))))
        atTop (nhds (∫ ω, f_sh ω ∂μ₀)) := hlim1.congr heq_seq
    rw [integral_map hcont_sh.aemeasurable f.continuous.aestronglyMeasurable]
    exact tendsto_nhds_unique hlim1' hlim2
  have hμ₀_gibbs : IsZeroFieldGibbsState β μ₀ :=
    (isPeriodicLimit_isGibbs_and_isOnInvariant d n β μ₀ hμ₀_per).1
  have hμ₀_eq : μ₀ = μ := (huniq μ₀ hμ₀_gibbs hμ₀_stat).trans hμ_eq_ρ.symm
  have hμ_local :
      LocalConverges (fun j => @periodicMeasure d n (Lseq (φ j)) (hL_pos (φ j)) β) μ :=
    hμ₀_eq ▸ hμ₀_local
  have htwo_lim : ∀ z : Site d,
      Tendsto (fun j : ℕ =>
        let _ := hL_pos (φ j)
        twoPoint (periodicMeasure d n (Lseq (φ j)) β) z)
        atTop (nhds (twoPoint μ z)) := by
    intro z
    let Λ : Finset (Site d) := {0, z}
    let x0 : ↥Λ := ⟨0, by simp [Λ]⟩
    let xz : ↥Λ := ⟨z, by simp [Λ]⟩
    let f : (↥Λ → Spin n) → ℝ := fun σ => spinDot (σ x0) (σ xz)
    have hf : Continuous f :=
      continuous_spinDot.comp
        ((continuous_apply (A := fun _ : ↥Λ => Spin n) x0).prodMk
         (continuous_apply (A := fun _ : ↥Λ => Spin n) xz))
    exact hμ_local Λ f hf
  -- 3. Nonnegativity of twoPoint μ via coordinate expansion on the approximating tori
  have hG_nonneg : ∀ x : Site d, 0 ≤ twoPoint μ x := fun x =>
    ge_of_tendsto' (htwo_lim x) fun j => by
      have _ := hL_pos (φ j)
      exact BlockMassAux.twoPoint_periodicMeasure_nonneg d n (Lseq (φ j)) hβ.le x
  -- 4. Vanishing torus zero-mode along φ from VanishingBlockSecondMoment μ
  have ha₀_tendsto :=
    BlockMassAux.tendsto_zeroMode_of_twoPoint_lim (fun j => hL_pos (φ j)) β hs hμ_van htwo_lim
  -- 5. Uniform quadratic box mass bound for R ≥ 1
  let I₁ : ℝ := ∫ η in Metric.ball (0 : Vec d) 1, ((d : ℝ) + 2) / ‖η‖ ^ 2 ∂volume
  have hI₁_nn : 0 ≤ I₁ := setIntegral_nonneg measurableSet_ball fun _ _ => by positivity
  let C₁ : ℝ := ((n : ℝ) / β) * ((2 : ℝ) ^ d * (1 / 4 : ℝ) * I₁ + 1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by rcases hn with rfl | rfl <;> omega)
  have hC₁_pos : 0 < C₁ := mul_pos (div_pos hn_pos hβ) (by positivity)
  let C : ℝ := 25 * (2 : ℝ) ^ d * C₁
  have hC_pos : 0 < C := by positivity
  refine ⟨hG_nonneg, C, hC_pos, fun R hR => ?_⟩
  let M : ℕ := 2 * R
  let l : ℝ := 2 * (M : ℝ) + 1
  have hpair_lim :
      Tendsto (fun j : ℕ =>
        let _ := hL_pos (φ j)
        ∑ x ∈ box (d := d) M, ∑ y ∈ box (d := d) M,
          twoPoint (periodicMeasure d n (Lseq (φ j)) β) (y - x))
        atTop
        (nhds (∑ x ∈ box (d := d) M, ∑ y ∈ box (d := d) M, twoPoint μ (y - x))) :=
    tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ => htwo_lim (y - x)
  have hrhs_lim :
      Tendsto (fun j : ℕ =>
        let _ := hL_pos (φ j)
        ((box (d := d) M).card : ℝ) ^ 2 *
          ((((Lseq (φ j) : ℝ) ^ d) ^ 2)⁻¹ *
            ∫ σ, torusFourierSq 0 σ ∂(torusSpinLaw d n (Lseq (φ j)) β)) +
          C₁ * l ^ (d + 2))
        atTop (nhds (C₁ * l ^ (d + 2))) := by
    simpa using (ha₀_tendsto.const_mul (((box (d := d) M).card : ℝ) ^ 2)).add tendsto_const_nhds
  have hL_ev : ∀ᶠ j : ℕ in atTop,
      2 * M < Lseq (φ j) ∧ 2 * (d : ℝ) * l ≤ (Lseq (φ j) : ℝ) := by
    have hLφ_top : Tendsto (fun j : ℕ => Lseq (φ j)) atTop atTop :=
      hL_tendsto.comp hφ_mono.tendsto_atTop
    have h1 : ∀ᶠ j : ℕ in atTop, 2 * M + 1 ≤ Lseq (φ j) := hLφ_top.eventually_ge_atTop _
    have h2 : ∀ᶠ j : ℕ in atTop, Nat.ceil (2 * (d : ℝ) * l) ≤ Lseq (φ j) :=
      hLφ_top.eventually_ge_atTop _
    filter_upwards [h1, h2] with j hj1 hj2
    refine ⟨by omega, (Nat.le_ceil _).trans (by exact_mod_cast hj2)⟩
  have hbox2R_sum :
      ∑ x ∈ box (d := d) M, ∑ y ∈ box (d := d) M, twoPoint μ (y - x) ≤ C₁ * l ^ (d + 2) := by
    refine le_of_tendsto_of_tendsto hpair_lim hrhs_lim ?_
    filter_upwards [hL_ev] with j ⟨hML, hL_large⟩
    have _ := hL_pos (φ j)
    exact BlockMassAux.torus_box_pair_sum_le hd (hL_even (φ j)) (hL4 (φ j)) hβ hML hL_large
  exact BlockMassAux.box_sum_le_of_box2R_pair_sum hG_nonneg hC₁_pos.le hR hbox2R_sum

end XYHeisenberg
