-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Defs.Model
public import XYHeisenberg.Proofs.Witness
public import XYHeisenberg.Proofs.FiniteIsing
public import XYHeisenberg.Proofs.InfraredBound
public import XYHeisenberg.Proofs.PressureMag
public import XYHeisenberg.Proofs.ErgodicDecomp
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Tactic

@[expose] public section

/-!
# Section 2: Critical State with Vanishing Block Second Moment (Lemma 2.2)

Combines `PressureMag` (Lemma 2.1), `InfraredBound` (Eq. (2.1)), Dobrushin/small-`β` uniqueness,
and the Riemann–Lebesgue lemma to prove **Lemma 2.2 (`lem:frombelow`)**:
1. `0 < β_c < ∞` (both `∃ β ≥ 0, 0 < m(β)` and `0 < β_c`).
2. For every `0 < β ≤ β_c`, there exists a stationary probability measure `μ` on `Config d n`
   that is a periodic limit at `β`, has vanishing block second moment, and satisfies
   `lim_{|x| → ∞} twoPoint μ x = 0` (along `Filter.cofinite`).
-/

noncomputable section

open MeasureTheory Filter Topology Classical
open scoped ENNReal NNReal BigOperators FourierTransform BoundedContinuousFunction

namespace XYHeisenberg

section Section2

/-! ### Orthogonal reflections, hyperbolic tangent contraction, and tilted symmetries -/

private lemma spin_inner_self {n : ℕ} (u : Spin n) : inner ℝ u.1 u.1 = 1 := by
  rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp u.2, one_pow]

private def reflectLinearMap {n : ℕ} (u : Spin n) : Vec n →ₗ[ℝ] Vec n where
  toFun v := v - (2 * inner ℝ u.1 v) • u.1
  map_add' x y := by
    rw [inner_add_right, mul_add, add_smul]
    abel
  map_smul' c x := by
    rw [real_inner_smul_right, RingHom.id_apply, smul_sub, smul_smul]
    congr 2
    ring

private lemma reflectLinearMap_involutive {n : ℕ} (u : Spin n) :
    Function.Involutive (reflectLinearMap u) := by
  intro v
  have hu := spin_inner_self u
  change (v - (2 * inner ℝ u.1 v) • u.1) -
      (2 * inner ℝ u.1 (v - (2 * inner ℝ u.1 v) • u.1)) • u.1 = v
  have hcoeff : 2 * inner ℝ u.1 (v - (2 * inner ℝ u.1 v) • u.1) = -(2 * inner ℝ u.1 v) := by
    rw [inner_sub_right, real_inner_smul_right, hu]
    ring
  rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]

private def reflectVec {n : ℕ} (u : Spin n) : Vec n ≃ₗᵢ[ℝ] Vec n :=
  { LinearEquiv.ofInvolutive (reflectLinearMap u) (reflectLinearMap_involutive u) with
    norm_map' := fun v => by
      have hu := spin_inner_self u
      have hsq : ‖v - (2 * inner ℝ u.1 v) • u.1‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
          real_inner_smul_right, real_inner_comm v u.1, hu]
        ring
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

private lemma reflectVec_apply {n : ℕ} (u : Spin n) (v : Vec n) :
    reflectVec u v = v - (2 * inner ℝ u.1 v) • u.1 := rfl

private lemma ortho_inner_map {n : ℕ} (R : Vec n ≃ₗᵢ[ℝ] Vec n) (x y : Vec n) :
    inner ℝ (R x) (R y) = inner ℝ x y := by
  have h1 : ‖R x + R y‖ ^ 2 = ‖x + y‖ ^ 2 := by
    rw [← map_add, R.norm_map]
  have h2 : ‖R x - R y‖ ^ 2 = ‖x - y‖ ^ 2 := by
    rw [← map_sub, R.norm_map]
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, real_inner_comm (R y) (R x), real_inner_comm y x] at h1 h2
  rw [← real_inner_comm (R x) (R y), ← real_inner_comm x y]
  linarith

private lemma spinDot_rotateSpin {n : ℕ} (R : Vec n ≃ₗᵢ[ℝ] Vec n) (s t : Spin n) :
    spinDot (rotateSpin R s) (rotateSpin R t) = spinDot s t :=
  ortho_inner_map R s.1 t.1

private lemma exists_ortho_map_spin {n : ℕ} (u w : Spin n) :
    ∃ R : Vec n ≃ₗᵢ[ℝ] Vec n, R u.1 = w.1 := by
  by_cases h : u.1 = w.1
  · exact ⟨LinearIsometryEquiv.refl ℝ (Vec n), h⟩
  · have hd : u.1 - w.1 ≠ 0 := sub_ne_zero.mpr h
    have hr : 0 < ‖u.1 - w.1‖ := norm_pos_iff.mpr hd
    let v : Spin n := ⟨‖u.1 - w.1‖⁻¹ • (u.1 - w.1), by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ hr.ne']⟩
    refine ⟨reflectVec v, ?_⟩
    have hu := spin_inner_self u
    have hw := spin_inner_self w
    have hnorm_sq : ‖u.1 - w.1‖ ^ 2 = 2 * inner ℝ (u.1 - w.1) u.1 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        inner_sub_left, hu, hw, real_inner_comm u.1 w.1]
      ring
    rw [reflectVec_apply]
    have hscalar : (2 * inner ℝ v.1 u.1) * ‖u.1 - w.1‖⁻¹ = 1 := by
      dsimp [v]
      rw [real_inner_smul_left]
      have hne : ‖u.1 - w.1‖ ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
      calc
        (2 * (‖u.1 - w.1‖⁻¹ * inner ℝ (u.1 - w.1) u.1)) * ‖u.1 - w.1‖⁻¹
            = (2 * inner ℝ (u.1 - w.1) u.1) / ‖u.1 - w.1‖ ^ 2 := by ring
        _ = ‖u.1 - w.1‖ ^ 2 / ‖u.1 - w.1‖ ^ 2 := by rw [hnorm_sq]
        _ = 1 := div_self hne
    dsimp [v]
    rw [smul_smul, hscalar, one_smul, sub_sub_cancel]

private def condReflect {n : ℕ} (u : Spin n) (b : Bool) (s : Spin n) : Spin n :=
  if b then s else rotateSpin (reflectVec u) s

private lemma condReflect_measurePreserving {n : ℕ} [NeZero n] (u : Spin n) (b : Bool) :
    MeasurePreserving (condReflect u b) (uniformSpin n) (uniformSpin n) := by
  cases b
  · exact ⟨measurable_rotateSpin (reflectVec u), uniformSpin_map_rotateSpin (reflectVec u)⟩
  · exact MeasurePreserving.id (uniformSpin n)

private lemma spinDot_u_condReflect {n : ℕ} (u : Spin n) (b : Bool) (s : Spin n) :
    spinDot u (condReflect u b s) = isingSpin b * spinDot u s := by
  cases b
  · simp only [condReflect, Bool.false_eq_true, ↓reduceIte, isingSpin, spinDot, rotateSpin,
      reflectVec_apply, inner_sub_right, real_inner_smul_right, spin_inner_self u]
    ring
  · simp [condReflect, isingSpin]

private lemma spinDot_condReflect {n : ℕ} (u : Spin n) (b₁ b₂ : Bool) (s t : Spin n) :
    spinDot (condReflect u b₁ s) (condReflect u b₂ t) =
      (spinDot s t - spinDot u s * spinDot u t) +
        (isingSpin b₁ * isingSpin b₂) * (spinDot u s * spinDot u t) := by
  have hu := spin_inner_self u
  cases b₁ <;> cases b₂
  · simp only [condReflect, Bool.false_eq_true, ↓reduceIte, isingSpin, spinDot, rotateSpin,
      reflectVec_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm s.1 u.1, hu]
    ring
  · simp only [condReflect, Bool.false_eq_true, ↓reduceIte, isingSpin, spinDot, rotateSpin,
      reflectVec_apply, inner_sub_left, real_inner_smul_left]
    ring
  · simp only [condReflect, Bool.false_eq_true, ↓reduceIte, isingSpin, spinDot, rotateSpin,
      reflectVec_apply, inner_sub_right, real_inner_smul_right, real_inner_comm s.1 u.1]
    ring
  · simp only [condReflect, ↓reduceIte, isingSpin]
    ring

private lemma hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have hfun : Real.tanh = fun y : ℝ => Real.sinh y / Real.cosh y :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [hfun]
  have hd := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  refine hd.congr_deriv ?_
  have hsq := Real.cosh_sq_sub_sinh_sq x
  have hc : Real.cosh x ^ 2 ≠ 0 := pow_ne_zero 2 (Real.cosh_pos x).ne'
  field_simp [hc]
  linarith

private lemma tanh_sub_bounds {a b : ℝ} (hab : a ≤ b) :
    0 ≤ Real.tanh b - Real.tanh a ∧ Real.tanh b - Real.tanh a ≤ b - a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope Real.tanh (fun x => 1 / Real.cosh x ^ 2) hlt
      (fun x _ => (hasDerivAt_tanh x).continuousAt.continuousWithinAt)
      (fun x _ => hasDerivAt_tanh x)
    have hpos : 0 < b - a := sub_pos.mpr hlt
    have hc1 : 1 ≤ Real.cosh c ^ 2 := by nlinarith [Real.one_le_cosh c]
    have hd0 : 0 ≤ 1 / Real.cosh c ^ 2 := by positivity
    have hd1 : 1 / Real.cosh c ^ 2 ≤ 1 := div_le_one_of_le₀ hc1 (by positivity)
    have heq : Real.tanh b - Real.tanh a = (1 / Real.cosh c ^ 2) * (b - a) :=
      ((eq_div_iff hpos.ne').mp hc).symm
    rw [heq]
    exact ⟨mul_nonneg hd0 hpos.le, mul_le_of_le_one_left hpos.le hd1⟩

private lemma abs_tanh_sub_le (a b : ℝ) : |Real.tanh a - Real.tanh b| ≤ |a - b| := by
  rcases le_total a b with hab | hba
  · obtain ⟨h0, h1⟩ := tanh_sub_bounds hab
    rw [abs_sub_comm, abs_of_nonneg h0, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact h1
  · obtain ⟨h0, h1⟩ := tanh_sub_bounds hba
    rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr hba)]
    exact h1

private lemma abs_cos_sub_le (a b : ℝ) : |Real.cos a - Real.cos b| ≤ |a - b| := by
  suffices haux : ∀ x y : ℝ, x ≤ y → |Real.cos y - Real.cos x| ≤ y - x by
    rcases le_total a b with hab | hba
    · rw [abs_sub_comm, abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]
      exact haux a b hab
    · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
      exact haux b a hba
  intro x y hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  · obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope Real.cos (fun z => -Real.sin z) hlt
      (fun z _ => Real.continuous_cos.continuousAt.continuousWithinAt)
      (fun z _ => Real.hasDerivAt_cos z)
    have hpos : 0 < y - x := sub_pos.mpr hlt
    have heq : Real.cos y - Real.cos x = (-Real.sin c) * (y - x) :=
      ((eq_div_iff hpos.ne').mp hc).symm
    rw [heq, abs_mul, abs_neg, abs_of_pos hpos]
    exact mul_le_of_le_one_left hpos.le (Real.abs_sin_le_one c)

private lemma exp_div_exp_add_exp_neg (t : ℝ) :
    Real.exp t / (Real.exp t + Real.exp (-t)) = (1 + Real.tanh t) / 2 := by
  rw [Real.tanh_eq]
  have hpos : (0 : ℝ) < Real.exp t + Real.exp (-t) :=
    add_pos (Real.exp_pos t) (Real.exp_pos (-t))
  field_simp [hpos.ne']
  ring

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

/-! ### Part 1: Small-`β` absence of spontaneous magnetization -/

private lemma not_mem_nnNeighbors_self {d : ℕ} (x : Site d) : x ∉ nnNeighbors x := by
  intro hx
  simp only [nnNeighbors, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with ⟨i, h1 | h2⟩
  · have hi := congrArg (fun z : Site d => z i) h1
    simp [unitStep] at hi
  · have hi := congrArg (fun z : Site d => z i) h2
    simp [unitStep] at hi
    omega

private lemma mem_nnNeighbors_symm {d : ℕ} {x y : Site d} :
    y ∈ nnNeighbors x ↔ x ∈ nnNeighbors y := by
  simp only [nnNeighbors, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl | rfl⟩
    · exact ⟨i, Or.inr (add_sub_cancel_right x (unitStep i)).symm⟩
    · exact ⟨i, Or.inl (sub_add_cancel x (unitStep i)).symm⟩
  · rintro ⟨i, rfl | rfl⟩
    · exact ⟨i, Or.inr (add_sub_cancel_right y (unitStep i)).symm⟩
    · exact ⟨i, Or.inl (sub_add_cancel y (unitStep i)).symm⟩

private lemma card_nnNeighbors_le {d : ℕ} (x : Site d) : (nnNeighbors x).card ≤ 2 * d := by
  unfold nnNeighbors
  calc
    ((Finset.univ : Finset (Fin d)).biUnion
        (fun i => {x + unitStep i, x - unitStep i})).card
        ≤ ∑ i : Fin d, ({x + unitStep i, x - unitStep i} : Finset (Site d)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin d, 2 := Finset.sum_le_sum fun _ _ => Finset.card_le_two
    _ = 2 * d := by simp [mul_comm]

private lemma mem_box_iff_linfNorm {d : ℕ} {R : ℕ} {x : Site d} :
    x ∈ box (d := d) R ↔ linfNorm x ≤ R := by
  simp only [box, linfNorm, Fintype.mem_piFinset, Finset.mem_Icc, Finset.sup_le_iff,
    Finset.mem_univ, forall_true_left]
  refine forall_congr' fun _ => ?_
  omega

private lemma zero_mem_box {d : ℕ} (R : ℕ) : (0 : Site d) ∈ box (d := d) R := by
  rw [mem_box_iff_linfNorm]
  simp [linfNorm]

private lemma linfNorm_zero {d : ℕ} : linfNorm (0 : Site d) = 0 := by
  simp [linfNorm]

private lemma linfNorm_neighbor_le {d : ℕ} {x y : Site d} (hy : y ∈ nnNeighbors x) :
    linfNorm y ≤ linfNorm x + 1 := by
  simp only [nnNeighbors, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton] at hy
  rw [linfNorm, Finset.sup_le_iff]
  intro j _
  have hxj : (x j).natAbs ≤ linfNorm x :=
    Finset.le_sup (f := fun k : Fin d => (x k).natAbs) (Finset.mem_univ j)
  rcases hy with ⟨i, rfl | rfl⟩
  · dsimp [unitStep]
    split_ifs <;> omega
  · dsimp [unitStep]
    split_ifs <;> omega

private lemma touchingEdges_filter_mem {d : ℕ} {Λ : Finset (Site d)} (v : ↥Λ) :
    (touchingEdges Λ).filter (fun e => v.1 ∈ e) = (nnNeighbors v.1).image (fun y => s(v.1, y)) := by
  ext e
  simp only [touchingEdges, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨⟨x, _, y, hynn, rfl⟩, hv⟩
    rw [Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact ⟨y, hynn, rfl⟩
    · exact ⟨x, mem_nnNeighbors_symm.mp hynn, Sym2.eq_swap⟩
  · rintro ⟨y, hynn, rfl⟩
    exact ⟨⟨v.1, v.2, y, hynn, rfl⟩, by simp⟩

private lemma injOn_sym2_mk_nnNeighbors {d : ℕ} (x : Site d) :
    Set.InjOn (fun y : Site d => s(x, y)) (nnNeighbors x) := by
  intro y₁ hy₁ y₂ _ h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨-, h12⟩ | ⟨-, h21⟩
  · exact h12
  · have hy1' : y₁ ∈ nnNeighbors x := Finset.mem_coe.mp hy₁
    rw [h21] at hy1'
    exact (not_mem_nnNeighbors_self x hy1').elim

private def extBool {d : ℕ} (Λ : Finset (Site d)) (b : ↥Λ → Bool) (x : Site d) : Bool :=
  if hx : x ∈ Λ then b ⟨x, hx⟩ else true

private def flipSpins {d n : ℕ} (u : Spin n) {Λ : Finset (Site d)}
    (b : ↥Λ → Bool) (σ : ↥Λ → Spin n) : ↥Λ → Spin n :=
  fun v => condReflect u (b v) (σ v)

private lemma flipSpins_measurePreserving {d n : ℕ} [NeZero n] (u : Spin n)
    {Λ : Finset (Site d)} (b : ↥Λ → Bool) :
    MeasurePreserving (flipSpins u b) (refMeasure Λ n) (refMeasure Λ n) := by
  unfold refMeasure flipSpins
  exact measurePreserving_pi _ _ (fun v => condReflect_measurePreserving u (b v))

private lemma glue_flipSpins {d n : ℕ} (u : Spin n) (Λ : Finset (Site d))
    (b : ↥Λ → Bool) (σ : ↥Λ → Spin n) (ω : Config d n) (x : Site d) :
    glue Λ (flipSpins u b σ) ω x = condReflect u (extBool Λ b x) (glue Λ σ ω x) := by
  by_cases hx : x ∈ Λ <;> simp [glue, flipSpins, extBool, condReflect, hx]

private def baseEnergy {d n : ℕ} (β : ℝ) (u : Spin n) (Λ : Finset (Site d))
    (η₀ : Config d n) : ℝ :=
  β * ∑ e ∈ touchingEdges Λ,
    Sym2.lift ⟨fun x y => spinDot (η₀ x) (η₀ y) - spinDot u (η₀ x) * spinDot u (η₀ y),
      fun x y => by dsimp; rw [spinDot_symm (η₀ x) (η₀ y), mul_comm]⟩ e

private def signEnergy {d n : ℕ} (β : ℝ) (u : Spin n) (Λ : Finset (Site d))
    (η₀ : Config d n) (b : ↥Λ → Bool) : ℝ :=
  β * ∑ e ∈ touchingEdges Λ,
    Sym2.lift ⟨fun x y =>
        (isingSpin (extBool Λ b x) * isingSpin (extBool Λ b y)) *
          (spinDot u (η₀ x) * spinDot u (η₀ y)),
      fun _ _ => by ring⟩ e

private lemma edgeEnergy_flipSpins {d n : ℕ} (β : ℝ) (u : Spin n) (Λ : Finset (Site d))
    (b : ↥Λ → Bool) (σ : ↥Λ → Spin n) (ω : Config d n) :
    edgeEnergy β Λ (glue Λ (flipSpins u b σ) ω) =
      baseEnergy β u Λ (glue Λ σ ω) + signEnergy β u Λ (glue Λ σ ω) b := by
  unfold edgeEnergy baseEnergy signEnergy
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  refine Sym2.ind (fun x y => ?_) e
  simp only [Sym2.lift_mk, glue_flipSpins, spinDot_condReflect]

private def restEnergy {d n : ℕ} (β : ℝ) (u : Spin n) (Λ : Finset (Site d))
    (η₀ : Config d n) (b : ↥Λ → Bool) (v : ↥Λ) : ℝ :=
  β * ∑ e ∈ (touchingEdges Λ).filter (fun e => v.1 ∉ e),
    Sym2.lift ⟨fun x y =>
        (isingSpin (extBool Λ b x) * isingSpin (extBool Λ b y)) *
          (spinDot u (η₀ x) * spinDot u (η₀ y)),
      fun _ _ => by ring⟩ e

private def localField {d n : ℕ} (β : ℝ) (u : Spin n) (Λ : Finset (Site d))
    (η₀ : Config d n) (b : ↥Λ → Bool) (v : ↥Λ) : ℝ :=
  β * spinDot u (η₀ v.1) *
    ∑ y ∈ nnNeighbors v.1, isingSpin (extBool Λ b y) * spinDot u (η₀ y)

private lemma extBool_update_of_ne {d : ℕ} {Λ : Finset (Site d)} (b : ↥Λ → Bool)
    (v : ↥Λ) (b' : Bool) {y : Site d} (hy : y ≠ v.1) :
    extBool Λ (Function.update b v b') y = extBool Λ b y := by
  by_cases hyΛ : y ∈ Λ
  · have hne : (⟨y, hyΛ⟩ : ↥Λ) ≠ v := fun h => hy (congrArg Subtype.val h)
    simp [extBool, hyΛ, Function.update_of_ne hne]
  · simp [extBool, hyΛ]

private lemma localField_update_self {d n : ℕ} (β : ℝ) (u : Spin n) (Λ : Finset (Site d))
    (η₀ : Config d n) (b : ↥Λ → Bool) (v : ↥Λ) (b' : Bool) :
    localField β u Λ η₀ (Function.update b v b') v = localField β u Λ η₀ b v := by
  unfold localField
  congr 1
  refine Finset.sum_congr rfl fun y hy => ?_
  have hne : y ≠ v.1 := fun h => not_mem_nnNeighbors_self v.1 (h ▸ hy)
  rw [extBool_update_of_ne b v b' hne]

private lemma signEnergy_update {d n : ℕ} (β : ℝ) (u : Spin n) (Λ : Finset (Site d))
    (η₀ : Config d n) (b : ↥Λ → Bool) (v : ↥Λ) (b' : Bool) :
    signEnergy β u Λ η₀ (Function.update b v b') =
      restEnergy β u Λ η₀ b v + isingSpin b' * localField β u Λ η₀ b v := by
  unfold signEnergy restEnergy localField
  rw [← Finset.sum_filter_add_sum_filter_not (touchingEdges Λ) (fun e => v.1 ∈ e)]
  have hrest :
      ∑ e ∈ (touchingEdges Λ).filter (fun e => v.1 ∉ e),
          Sym2.lift ⟨fun x y =>
              (isingSpin (extBool Λ (Function.update b v b') x) *
                isingSpin (extBool Λ (Function.update b v b') y)) *
                (spinDot u (η₀ x) * spinDot u (η₀ y)),
            fun _ _ => by ring⟩ e =
        ∑ e ∈ (touchingEdges Λ).filter (fun e => v.1 ∉ e),
          Sym2.lift ⟨fun x y =>
              (isingSpin (extBool Λ b x) * isingSpin (extBool Λ b y)) *
                (spinDot u (η₀ x) * spinDot u (η₀ y)),
            fun _ _ => by ring⟩ e := by
    refine Finset.sum_congr rfl fun e he => ?_
    have hvnot : v.1 ∉ e := (Finset.mem_filter.mp he).2
    refine Sym2.ind (fun x y hnot => ?_) e hvnot
    have hx : x ≠ v.1 := fun h => hnot (by simp [h])
    have hy : y ≠ v.1 := fun h => hnot (by simp [h])
    simp [extBool_update_of_ne b v b' hx, extBool_update_of_ne b v b' hy]
  have hhit :
      ∑ e ∈ (touchingEdges Λ).filter (fun e => v.1 ∈ e),
          Sym2.lift ⟨fun x y =>
              (isingSpin (extBool Λ (Function.update b v b') x) *
                isingSpin (extBool Λ (Function.update b v b') y)) *
                (spinDot u (η₀ x) * spinDot u (η₀ y)),
            fun _ _ => by ring⟩ e =
        isingSpin b' * spinDot u (η₀ v.1) *
          ∑ y ∈ nnNeighbors v.1, isingSpin (extBool Λ b y) * spinDot u (η₀ y) := by
    rw [touchingEdges_filter_mem v, Finset.sum_image (injOn_sym2_mk_nnNeighbors v.1),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hne : y ≠ v.1 := fun h => not_mem_nnNeighbors_self v.1 (h ▸ hy)
    have hvext : extBool Λ (Function.update b v b') v.1 = b' := by
      simp [extBool, v.2]
    simp only [Sym2.lift_mk, hvext, extBool_update_of_ne b v b' hne]
    ring
  rw [hrest, hhit]
  ring

private def bernoulliCoupling (p q : ℝ) : Bool × Bool → ℝ
  | (true, true) => min p q
  | (true, false) => max (p - q) 0
  | (false, true) => max (q - p) 0
  | (false, false) => 1 - max p q

private lemma bernoulliCoupling_nonneg {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (pair : Bool × Bool) :
    0 ≤ bernoulliCoupling p q pair := by
  rcases pair with ⟨_ | _, _ | _⟩
  · dsimp [bernoulliCoupling]
    linarith [max_le hp1 hq1]
  · exact le_max_right _ _
  · exact le_max_right _ _
  · exact le_min hp0 hq0

private lemma bernoulliCoupling_sum_snd (p q : ℝ) (b₁ : Bool) :
    ∑ b₂ : Bool, bernoulliCoupling p q (b₁, b₂) = if b₁ then p else 1 - p := by
  rw [Fintype.sum_bool]
  cases b₁
  · dsimp [bernoulliCoupling]
    rcases le_total p q with hpq | hqp
    · rw [max_eq_left (sub_nonneg.mpr hpq), max_eq_right hpq]; ring
    · rw [max_eq_right (sub_nonpos.mpr hqp), max_eq_left hqp]; ring
  · dsimp [bernoulliCoupling]
    rcases le_total p q with hpq | hqp
    · rw [min_eq_left hpq, max_eq_right (sub_nonpos.mpr hpq)]; ring
    · rw [min_eq_right hqp, max_eq_left (sub_nonneg.mpr hqp)]; ring

private lemma bernoulliCoupling_sum_fst (p q : ℝ) (b₂ : Bool) :
    ∑ b₁ : Bool, bernoulliCoupling p q (b₁, b₂) = if b₂ then q else 1 - q := by
  rw [Fintype.sum_bool]
  cases b₂
  · dsimp [bernoulliCoupling]
    rcases le_total p q with hpq | hqp
    · rw [max_eq_right (sub_nonpos.mpr hpq), max_eq_right hpq]; ring
    · rw [max_eq_left (sub_nonneg.mpr hqp), max_eq_left hqp]; ring
  · dsimp [bernoulliCoupling]
    rcases le_total p q with hpq | hqp
    · rw [min_eq_left hpq, max_eq_left (sub_nonneg.mpr hpq)]; ring
    · rw [min_eq_right hqp, max_eq_right (sub_nonpos.mpr hqp)]; ring

private lemma bernoulliCoupling_sum_all (p q : ℝ) :
    ∑ b₁ : Bool, ∑ b₂ : Bool, bernoulliCoupling p q (b₁, b₂) = 1 := by
  simp_rw [bernoulliCoupling_sum_snd]
  rw [Fintype.sum_bool]
  simp

private lemma bernoulliCoupling_disagree (p q : ℝ) :
    ∑ b₁ : Bool, ∑ b₂ : Bool,
        bernoulliCoupling p q (b₁, b₂) * (if b₁ = b₂ then (0 : ℝ) else 1) =
      |p - q| := by
  simp only [Fintype.sum_bool]
  dsimp [bernoulliCoupling]
  rcases le_total p q with hpq | hqp
  · rw [max_eq_right (sub_nonpos.mpr hpq), max_eq_left (sub_nonneg.mpr hpq),
      abs_of_nonpos (sub_nonpos.mpr hpq)]
    ring
  · rw [max_eq_left (sub_nonneg.mpr hqp), max_eq_right (sub_nonpos.mpr hqp),
      abs_of_nonneg (sub_nonneg.mpr hqp)]
    ring

private def updateSwapEquiv {V : Type*} [DecidableEq V] (v : V) :
    ((V → Bool) × Bool) ≃ ((V → Bool) × Bool) where
  toFun p := (Function.update p.1 v p.2, p.1 v)
  invFun p := (Function.update p.1 v p.2, p.1 v)
  left_inv := fun ⟨σ, b⟩ => Prod.ext (funext fun w => by
    by_cases hw : w = v
    · subst hw; simp
    · simp [hw]) (Function.update_self v b σ)
  right_inv := fun ⟨σ, b⟩ => Prod.ext (funext fun w => by
    by_cases hw : w = v
    · subst hw; simp
    · simp [hw]) (Function.update_self v b σ)

private def signZ {d n : ℕ} (β : ℝ) (u : Spin n) (Λ : Finset (Site d)) (η₀ : Config d n) : ℝ :=
  ∑ b : ↥Λ → Bool, Real.exp (signEnergy β u Λ η₀ b)

private lemma signZ_pos {d n : ℕ} (β : ℝ) (u : Spin n) (Λ : Finset (Site d)) (η₀ : Config d n) :
    0 < signZ β u Λ η₀ :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

private def pPlus {d n : ℕ} (β : ℝ) (u : Spin n) (Λ : Finset (Site d)) (η₀ : Config d n)
    (b : ↥Λ → Bool) : ℝ :=
  Real.exp (signEnergy β u Λ η₀ b) / signZ β u Λ η₀

private def pMinus {d n : ℕ} (β : ℝ) (u : Spin n) (Λ : Finset (Site d)) (η₀ : Config d n)
    (τ : ↥Λ → Bool) : ℝ :=
  pPlus β u Λ η₀ (fun w => !τ w)

private def qPlus {d n : ℕ} (β : ℝ) (u : Spin n) (Λ : Finset (Site d)) (η₀ : Config d n)
    (b : ↥Λ → Bool) (v : ↥Λ) : ℝ :=
  (1 + Real.tanh (localField β u Λ η₀ b v)) / 2

private def qMinus {d n : ℕ} (β : ℝ) (u : Spin n) (Λ : Finset (Site d)) (η₀ : Config d n)
    (τ : ↥Λ → Bool) (v : ↥Λ) : ℝ :=
  (1 + Real.tanh (-localField β u Λ η₀ (fun w => !τ w) v)) / 2

private lemma qPlus_bounds {d n : ℕ} (β : ℝ) (u : Spin n) (Λ : Finset (Site d))
    (η₀ : Config d n) (b : ↥Λ → Bool) (v : ↥Λ) :
    0 ≤ qPlus β u Λ η₀ b v ∧ qPlus β u Λ η₀ b v ≤ 1 := by
  unfold qPlus
  have h := abs_lt.mp (Real.abs_tanh_lt_one (localField β u Λ η₀ b v))
  constructor <;> linarith

private lemma qMinus_bounds {d n : ℕ} (β : ℝ) (u : Spin n) (Λ : Finset (Site d))
    (η₀ : Config d n) (τ : ↥Λ → Bool) (v : ↥Λ) :
    0 ≤ qMinus β u Λ η₀ τ v ∧ qMinus β u Λ η₀ τ v ≤ 1 := by
  unfold qMinus
  have h := abs_lt.mp (Real.abs_tanh_lt_one (-localField β u Λ η₀ (fun w => !τ w) v))
  constructor <;> linarith

private lemma pPlus_stationary_site {d n : ℕ} (β : ℝ) (u : Spin n) (Λ : Finset (Site d))
    (η₀ : Config d n) (v : ↥Λ) (σ : ↥Λ → Bool) :
    ∑ old : Bool,
        pPlus β u Λ η₀ (Function.update σ v old) *
          (if σ v then qPlus β u Λ η₀ (Function.update σ v old) v
           else 1 - qPlus β u Λ η₀ (Function.update σ v old) v) =
      pPlus β u Λ η₀ σ := by
  have hq : ∀ old : Bool, qPlus β u Λ η₀ (Function.update σ v old) v = qPlus β u Λ η₀ σ v := by
    intro old
    simp [qPlus, localField_update_self]
  simp_rw [hq, ← Finset.sum_mul, Fintype.sum_bool]
  unfold pPlus
  rw [signEnergy_update, signEnergy_update]
  set R := restEnergy β u Λ η₀ σ v
  set F := localField β u Λ η₀ σ v
  set Z := signZ β u Λ η₀
  have hZ : Z ≠ 0 := (signZ_pos β u Λ η₀).ne'
  have hexp_pos : (0 : ℝ) < Real.exp F + Real.exp (-F) :=
    add_pos (Real.exp_pos F) (Real.exp_pos (-F))
  have hq_eq : qPlus β u Λ η₀ σ v = Real.exp F / (Real.exp F + Real.exp (-F)) := by
    unfold qPlus
    exact (exp_div_exp_add_exp_neg F).symm
  have hself : Function.update σ v (σ v) = σ := Function.update_eq_self v σ
  conv_rhs => rw [← hself, signEnergy_update]
  cases hσv : σ v
  · simp only [Bool.false_eq_true, ↓reduceIte, isingSpin, one_mul, neg_one_mul, hq_eq]
    rw [Real.exp_add, Real.exp_add]
    field_simp [hZ, hexp_pos.ne']
    ring
  · simp only [Bool.false_eq_true, ↓reduceIte, isingSpin, one_mul, neg_one_mul, hq_eq]
    rw [Real.exp_add, Real.exp_add]
    field_simp [hZ, hexp_pos.ne']

private lemma pMinus_stationary_site {d n : ℕ} (β : ℝ) (u : Spin n) (Λ : Finset (Site d))
    (η₀ : Config d n) (v : ↥Λ) (τ : ↥Λ → Bool) :
    ∑ old : Bool,
        pMinus β u Λ η₀ (Function.update τ v old) *
          (if τ v then qMinus β u Λ η₀ (Function.update τ v old) v
           else 1 - qMinus β u Λ η₀ (Function.update τ v old) v) =
      pMinus β u Λ η₀ τ := by
  have hnot_upd : ∀ old : Bool,
      (fun w => !(Function.update τ v old w)) = Function.update (fun w => !τ w) v (!old) := by
    intro old
    ext w
    by_cases hw : w = v
    · subst hw; simp
    · simp [hw]
  have hq_rel : ∀ σ' : ↥Λ → Bool,
      qMinus β u Λ η₀ σ' v = 1 - qPlus β u Λ η₀ (fun w => !σ' w) v := by
    intro σ'
    unfold qMinus qPlus
    rw [Real.tanh_neg]
    ring
  simp_rw [hq_rel, pMinus, hnot_upd]
  rw [Fintype.sum_bool]
  have hbase := pPlus_stationary_site β u Λ η₀ v (fun w => !τ w)
  rw [Fintype.sum_bool] at hbase
  cases hτv : τ v <;> simp only [hτv, Bool.not_true, Bool.not_false, ↓reduceIte,
    Bool.false_eq_true] at hbase ⊢ <;> linarith

private def stepCoupled {d n : ℕ} (β : ℝ) (u : Spin n) (Λ : Finset (Site d)) (η₀ : Config d n)
    (v : ↥Λ) (Q : (↥Λ → Bool) × (↥Λ → Bool) → ℝ) :
    (↥Λ → Bool) × (↥Λ → Bool) → ℝ :=
  fun ⟨σ, τ⟩ =>
    ∑ old₁ : Bool, ∑ old₂ : Bool,
      Q (Function.update σ v old₁, Function.update τ v old₂) *
        bernoulliCoupling
          (qPlus β u Λ η₀ (Function.update σ v old₁) v)
          (qMinus β u Λ η₀ (Function.update τ v old₂) v)
          (σ v, τ v)

private def IsValidCoupling {d n : ℕ} (β : ℝ) (u : Spin n) (Λ : Finset (Site d))
    (η₀ : Config d n) (Q : (↥Λ → Bool) × (↥Λ → Bool) → ℝ) : Prop :=
  (∀ p, 0 ≤ Q p) ∧
  (∀ σ, ∑ τ, Q (σ, τ) = pPlus β u Λ η₀ σ) ∧
  (∀ τ, ∑ σ, Q (σ, τ) = pMinus β u Λ η₀ τ)

private lemma isValidCoupling_init {d n : ℕ} (β : ℝ) (u : Spin n) (Λ : Finset (Site d))
    (η₀ : Config d n) :
    IsValidCoupling β u Λ η₀
      (fun p => pPlus β u Λ η₀ p.1 * pMinus β u Λ η₀ p.2) := by
  have hsum_plus : ∑ b : ↥Λ → Bool, pPlus β u Λ η₀ b = 1 := by
    unfold pPlus
    rw [← Finset.sum_div]
    exact div_self (signZ_pos β u Λ η₀).ne'
  let hnot_equiv : (↥Λ → Bool) ≃ (↥Λ → Bool) :=
    { toFun := fun b w => !b w
      invFun := fun b w => !b w
      left_inv := fun b => funext fun w => Bool.not_not (b w)
      right_inv := fun b => funext fun w => Bool.not_not (b w) }
  have hsum_minus : ∑ τ : ↥Λ → Bool, pMinus β u Λ η₀ τ = 1 := by
    unfold pMinus
    exact (Fintype.sum_equiv hnot_equiv _ (pPlus β u Λ η₀) (fun _ => rfl)).trans hsum_plus
  refine ⟨fun ⟨_, _⟩ => mul_nonneg ?_ ?_, fun σ => ?_, fun τ => ?_⟩
  · exact div_nonneg (Real.exp_pos _).le (signZ_pos β u Λ η₀).le
  · exact div_nonneg (Real.exp_pos _).le (signZ_pos β u Λ η₀).le
  · dsimp only; rw [← Finset.mul_sum, hsum_minus, mul_one]
  · dsimp only; rw [← Finset.sum_mul, hsum_plus, one_mul]

private lemma isValidCoupling_step {d n : ℕ} (β : ℝ) (u : Spin n) (Λ : Finset (Site d))
    (η₀ : Config d n) (v : ↥Λ) {Q : (↥Λ → Bool) × (↥Λ → Bool) → ℝ}
    (hQ : IsValidCoupling β u Λ η₀ Q) :
    IsValidCoupling β u Λ η₀ (stepCoupled β u Λ η₀ v Q) := by
  rcases hQ with ⟨hQ0, hQ1, hQ2⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨σ, τ⟩
    unfold stepCoupled
    refine Finset.sum_nonneg fun old₁ _ => Finset.sum_nonneg fun old₂ _ => mul_nonneg (hQ0 _) ?_
    obtain ⟨hp0, hp1⟩ := qPlus_bounds β u Λ η₀ (Function.update σ v old₁) v
    obtain ⟨hq0, hq1⟩ := qMinus_bounds β u Λ η₀ (Function.update τ v old₂) v
    exact bernoulliCoupling_nonneg hp0 hp1 hq0 hq1 (σ v, τ v)
  · intro σ
    unfold stepCoupled
    rw [Finset.sum_comm]
    calc
      ∑ old₁ : Bool, ∑ τ : ↥Λ → Bool, ∑ old₂ : Bool,
          Q (Function.update σ v old₁, Function.update τ v old₂) *
            bernoulliCoupling
              (qPlus β u Λ η₀ (Function.update σ v old₁) v)
              (qMinus β u Λ η₀ (Function.update τ v old₂) v) (σ v, τ v)
          = ∑ old₁ : Bool,
              ∑ p : (↥Λ → Bool) × Bool,
                Q (Function.update σ v old₁, p.1) *
                  bernoulliCoupling
                    (qPlus β u Λ η₀ (Function.update σ v old₁) v)
                    (qMinus β u Λ η₀ p.1 v) (σ v, p.2) := by
            refine Finset.sum_congr rfl fun old₁ _ => ?_
            rw [← Fintype.sum_prod_type']
            exact Fintype.sum_equiv (updateSwapEquiv v) _ _ (fun ⟨_, _⟩ => rfl)
      _ = ∑ old₁ : Bool,
            pPlus β u Λ η₀ (Function.update σ v old₁) *
              (if σ v then qPlus β u Λ η₀ (Function.update σ v old₁) v
               else 1 - qPlus β u Λ η₀ (Function.update σ v old₁) v) := by
            refine Finset.sum_congr rfl fun old₁ _ => ?_
            rw [Fintype.sum_prod_type]
            simp_rw [← Finset.mul_sum, bernoulliCoupling_sum_snd, ← Finset.sum_mul, hQ1]
      _ = pPlus β u Λ η₀ σ := pPlus_stationary_site β u Λ η₀ v σ
  · intro τ
    unfold stepCoupled
    calc
      ∑ σ : ↥Λ → Bool, ∑ old₁ : Bool, ∑ old₂ : Bool,
          Q (Function.update σ v old₁, Function.update τ v old₂) *
            bernoulliCoupling
              (qPlus β u Λ η₀ (Function.update σ v old₁) v)
              (qMinus β u Λ η₀ (Function.update τ v old₂) v) (σ v, τ v)
          = ∑ old₂ : Bool, ∑ σ : ↥Λ → Bool, ∑ old₁ : Bool,
              Q (Function.update σ v old₁, Function.update τ v old₂) *
                bernoulliCoupling
                  (qPlus β u Λ η₀ (Function.update σ v old₁) v)
                  (qMinus β u Λ η₀ (Function.update τ v old₂) v) (σ v, τ v) := by
            trans (∑ σ : ↥Λ → Bool, ∑ old₂ : Bool, ∑ old₁ : Bool,
              Q (Function.update σ v old₁, Function.update τ v old₂) *
                bernoulliCoupling
                  (qPlus β u Λ η₀ (Function.update σ v old₁) v)
                  (qMinus β u Λ η₀ (Function.update τ v old₂) v) (σ v, τ v))
            · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            · exact Finset.sum_comm
      _ = ∑ old₂ : Bool,
            ∑ p : (↥Λ → Bool) × Bool,
              Q (p.1, Function.update τ v old₂) *
                bernoulliCoupling
                  (qPlus β u Λ η₀ p.1 v)
                  (qMinus β u Λ η₀ (Function.update τ v old₂) v) (p.2, τ v) := by
            refine Finset.sum_congr rfl fun old₂ _ => ?_
            rw [← Fintype.sum_prod_type']
            exact Fintype.sum_equiv (updateSwapEquiv v) _ _ (fun ⟨_, _⟩ => rfl)
      _ = ∑ old₂ : Bool,
            pMinus β u Λ η₀ (Function.update τ v old₂) *
              (if τ v then qMinus β u Λ η₀ (Function.update τ v old₂) v
               else 1 - qMinus β u Λ η₀ (Function.update τ v old₂) v) := by
            refine Finset.sum_congr rfl fun old₂ _ => ?_
            rw [Fintype.sum_prod_type]
            simp_rw [← Finset.mul_sum, bernoulliCoupling_sum_fst, ← Finset.sum_mul, hQ2]
      _ = pMinus β u Λ η₀ τ := pMinus_stationary_site β u Λ η₀ v τ

private def disagree {V : Type*} [Fintype V] [DecidableEq V]
    (Q : (V → Bool) × (V → Bool) → ℝ) (w : V) : ℝ :=
  ∑ p : (V → Bool) × (V → Bool), Q p * (if p.1 w = p.2 w then (0 : ℝ) else 1)

private def extDisagree {d : ℕ} (Λ : Finset (Site d))
    (Q : (↥Λ → Bool) × (↥Λ → Bool) → ℝ) (x : Site d) : ℝ :=
  if hx : x ∈ Λ then disagree Q ⟨x, hx⟩ else 1

private lemma disagree_le_one {d n : ℕ} (β : ℝ) (u : Spin n) (Λ : Finset (Site d))
    (η₀ : Config d n) {Q : (↥Λ → Bool) × (↥Λ → Bool) → ℝ}
    (hQ : IsValidCoupling β u Λ η₀ Q) (w : ↥Λ) :
    disagree Q w ≤ 1 := by
  rcases hQ with ⟨hQ0, hQ1, -⟩
  unfold disagree
  calc
    ∑ p : (↥Λ → Bool) × (↥Λ → Bool), Q p * (if p.1 w = p.2 w then (0 : ℝ) else 1)
        ≤ ∑ p : (↥Λ → Bool) × (↥Λ → Bool), Q p := by
          refine Finset.sum_le_sum fun p _ => ?_
          split_ifs
          · simp [hQ0 p]
          · simp
    _ = ∑ σ : ↥Λ → Bool, ∑ τ : ↥Λ → Bool, Q (σ, τ) := Fintype.sum_prod_type _
    _ = ∑ σ : ↥Λ → Bool, pPlus β u Λ η₀ σ := Finset.sum_congr rfl fun σ _ => hQ1 σ
    _ = 1 := by
          unfold pPlus
          rw [← Finset.sum_div]
          exact div_self (signZ_pos β u Λ η₀).ne'

private lemma stepCoupled_disagree_eq {d n : ℕ} (β : ℝ) (u : Spin n) (Λ : Finset (Site d))
    (η₀ : Config d n) (v w : ↥Λ) (Q : (↥Λ → Bool) × (↥Λ → Bool) → ℝ) :
    disagree (stepCoupled β u Λ η₀ v Q) w =
      ∑ σ' : ↥Λ → Bool, ∑ τ' : ↥Λ → Bool,
        Q (σ', τ') *
          ∑ new₁ : Bool, ∑ new₂ : Bool,
            bernoulliCoupling (qPlus β u Λ η₀ σ' v) (qMinus β u Λ η₀ τ' v) (new₁, new₂) *
              (if Function.update σ' v new₁ w = Function.update τ' v new₂ w
               then (0 : ℝ) else 1) := by
  unfold disagree stepCoupled
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul]
  calc
    ∑ σ : ↥Λ → Bool, ∑ τ : ↥Λ → Bool, ∑ old₁ : Bool, ∑ old₂ : Bool,
        Q (Function.update σ v old₁, Function.update τ v old₂) *
          bernoulliCoupling
            (qPlus β u Λ η₀ (Function.update σ v old₁) v)
            (qMinus β u Λ η₀ (Function.update τ v old₂) v) (σ v, τ v) *
          (if σ w = τ w then (0 : ℝ) else 1)
        = ∑ σ : ↥Λ → Bool, ∑ old₁ : Bool, ∑ τ : ↥Λ → Bool, ∑ old₂ : Bool,
            Q (Function.update σ v old₁, Function.update τ v old₂) *
              (bernoulliCoupling
                (qPlus β u Λ η₀ (Function.update σ v old₁) v)
                (qMinus β u Λ η₀ (Function.update τ v old₂) v) (σ v, τ v) *
                (if σ w = τ w then (0 : ℝ) else 1)) := by
          refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
    _ = ∑ p₁ : (↥Λ → Bool) × Bool, ∑ p₂ : (↥Λ → Bool) × Bool,
          Q (p₁.1, p₂.1) *
            (bernoulliCoupling
              (qPlus β u Λ η₀ p₁.1 v) (qMinus β u Λ η₀ p₂.1 v) (p₁.2, p₂.2) *
              (if Function.update p₁.1 v p₁.2 w = Function.update p₂.1 v p₂.2 w
               then (0 : ℝ) else 1)) := by
          rw [← Fintype.sum_prod_type']
          refine (Fintype.sum_equiv (updateSwapEquiv v) _ _ fun ⟨σ, old₁⟩ => ?_).trans rfl
          rw [← Fintype.sum_prod_type']
          exact Fintype.sum_equiv (updateSwapEquiv v) _ _ fun ⟨τ, old₂⟩ => by
            have h1 : Function.update (Function.update σ v old₁) v (σ v) = σ := by
              ext z; by_cases hz : z = v <;> simp [hz]
            have h2 : Function.update (Function.update τ v old₂) v (τ v) = τ := by
              ext z; by_cases hz : z = v <;> simp [hz]
            simp only [updateSwapEquiv, Equiv.coe_fn_mk, h1, h2]
    _ = _ := by
          simp_rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ => ?_
          simp_rw [Finset.mul_sum]

private lemma stepCoupled_disagree_of_ne {d n : ℕ} (β : ℝ) (u : Spin n) (Λ : Finset (Site d))
    (η₀ : Config d n) (v w : ↥Λ) (hw : w ≠ v) (Q : (↥Λ → Bool) × (↥Λ → Bool) → ℝ) :
    disagree (stepCoupled β u Λ η₀ v Q) w = disagree Q w := by
  rw [stepCoupled_disagree_eq]
  unfold disagree
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  simp only [Function.update_of_ne hw, ← Finset.sum_mul, bernoulliCoupling_sum_all, one_mul]

private lemma abs_qPlus_sub_qMinus_le {d n : ℕ} {β : ℝ} (hβ0 : 0 ≤ β) (u : Spin n)
    (Λ : Finset (Site d)) (η₀ : Config d n) (σ τ : ↥Λ → Bool) (v : ↥Λ) :
    |qPlus β u Λ η₀ σ v - qMinus β u Λ η₀ τ v| ≤
      β * ∑ y ∈ nnNeighbors v.1,
        (if hy : y ∈ Λ then (if σ ⟨y, hy⟩ = τ ⟨y, hy⟩ then (0 : ℝ) else 1) else 1) := by
  have hdiff : qPlus β u Λ η₀ σ v - qMinus β u Λ η₀ τ v =
      (Real.tanh (localField β u Λ η₀ σ v) -
        Real.tanh (-localField β u Λ η₀ (fun w => !τ w) v)) / 2 := by
    unfold qPlus qMinus; ring
  rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have htanh := abs_tanh_sub_le (localField β u Λ η₀ σ v) (-localField β u Λ η₀ (fun w => !τ w) v)
  rw [sub_neg_eq_add] at htanh
  refine (div_le_div_of_nonneg_right htanh (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  have hfield : localField β u Λ η₀ σ v + localField β u Λ η₀ (fun w => !τ w) v =
      β * spinDot u (η₀ v.1) *
        ∑ y ∈ nnNeighbors v.1,
          (isingSpin (extBool Λ σ y) + isingSpin (extBool Λ (fun w => !τ w) y)) *
            spinDot u (η₀ y) := by
    unfold localField
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hfield, abs_mul, abs_mul, abs_of_nonneg hβ0]
  have hv_le : |spinDot u (η₀ v.1)| ≤ 1 := abs_spinDot_le_one u (η₀ v.1)
  have hsum_le :
      |∑ y ∈ nnNeighbors v.1,
          (isingSpin (extBool Λ σ y) + isingSpin (extBool Λ (fun w => !τ w) y)) *
            spinDot u (η₀ y)| ≤
        ∑ y ∈ nnNeighbors v.1,
          2 * (if hy : y ∈ Λ then (if σ ⟨y, hy⟩ = τ ⟨y, hy⟩ then (0 : ℝ) else 1) else 1) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [abs_mul]
    have hy_le : |spinDot u (η₀ y)| ≤ 1 := abs_spinDot_le_one u (η₀ y)
    have hspin :
        |isingSpin (extBool Λ σ y) + isingSpin (extBool Λ (fun w => !τ w) y)| =
          2 * (if hy : y ∈ Λ then (if σ ⟨y, hy⟩ = τ ⟨y, hy⟩ then (0 : ℝ) else 1) else 1) := by
      by_cases hy : y ∈ Λ
      · simp only [extBool, hy, ↓reduceDIte]
        cases σ ⟨y, hy⟩ <;> cases τ ⟨y, hy⟩ <;> norm_num [isingSpin]
      · simp only [extBool, hy, ↓reduceDIte]
        norm_num [isingSpin]
    rw [hspin]
    exact mul_le_of_le_one_right (by split_ifs <;> positivity) hy_le
  have hmul :
      β * |spinDot u (η₀ v.1)| *
          |∑ y ∈ nnNeighbors v.1,
              (isingSpin (extBool Λ σ y) + isingSpin (extBool Λ (fun w => !τ w) y)) *
                spinDot u (η₀ y)| ≤
        β * 1 *
          ∑ y ∈ nnNeighbors v.1,
            2 * (if hy : y ∈ Λ then (if σ ⟨y, hy⟩ = τ ⟨y, hy⟩ then (0 : ℝ) else 1) else 1) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hv_le hβ0) hsum_le (abs_nonneg _)
      (mul_nonneg hβ0 zero_le_one)
  rw [← Finset.mul_sum] at hmul
  linarith

private lemma stepCoupled_disagree_self_le {d n : ℕ} {β : ℝ} (hβ0 : 0 ≤ β) (u : Spin n)
    (Λ : Finset (Site d)) (η₀ : Config d n) (v : ↥Λ)
    {Q : (↥Λ → Bool) × (↥Λ → Bool) → ℝ} (hQ : IsValidCoupling β u Λ η₀ Q) :
    disagree (stepCoupled β u Λ η₀ v Q) v ≤
      β * ∑ y ∈ nnNeighbors v.1, extDisagree Λ Q y := by
  rw [stepCoupled_disagree_eq]
  simp only [Function.update_self, bernoulliCoupling_disagree]
  rcases hQ with ⟨hQ0, hQ1, -⟩
  have hsumQ2 : ∑ σ' : ↥Λ → Bool, ∑ τ' : ↥Λ → Bool, Q (σ', τ') = 1 := by
    simp_rw [hQ1]
    unfold pPlus
    rw [← Finset.sum_div]
    exact div_self (signZ_pos β u Λ η₀).ne'
  let ind (y : Site d) (σ' τ' : ↥Λ → Bool) : ℝ :=
    if hy : y ∈ Λ then (if σ' ⟨y, hy⟩ = τ' ⟨y, hy⟩ then (0 : ℝ) else 1) else 1
  have hstep1 :
      ∑ σ' : ↥Λ → Bool, ∑ τ' : ↥Λ → Bool,
          Q (σ', τ') * |qPlus β u Λ η₀ σ' v - qMinus β u Λ η₀ τ' v| ≤
        ∑ σ' : ↥Λ → Bool, ∑ τ' : ↥Λ → Bool,
          Q (σ', τ') * (β * ∑ y ∈ nnNeighbors v.1, ind y σ' τ') :=
    Finset.sum_le_sum fun σ' _ => Finset.sum_le_sum fun τ' _ =>
      mul_le_mul_of_nonneg_left (abs_qPlus_sub_qMinus_le hβ0 u Λ η₀ σ' τ' v) (hQ0 (σ', τ'))
  have hstep2 :
      ∑ σ' : ↥Λ → Bool, ∑ τ' : ↥Λ → Bool,
          Q (σ', τ') * (β * ∑ y ∈ nnNeighbors v.1, ind y σ' τ') =
        β * ∑ y ∈ nnNeighbors v.1,
          ∑ σ' : ↥Λ → Bool, ∑ τ' : ↥Λ → Bool, Q (σ', τ') * ind y σ' τ' := by
    have ha :
        ∑ σ' : ↥Λ → Bool, ∑ τ' : ↥Λ → Bool,
            Q (σ', τ') * (β * ∑ y ∈ nnNeighbors v.1, ind y σ' τ') =
          β * ∑ σ' : ↥Λ → Bool, ∑ τ' : ↥Λ → Bool, ∑ y ∈ nnNeighbors v.1,
            Q (σ', τ') * ind y σ' τ' := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ' _ => ?_
      rw [← mul_assoc, mul_comm (Q (σ', τ')) β, mul_assoc, Finset.mul_sum]
    rw [ha]
    congr 1
    trans (∑ σ' : ↥Λ → Bool, ∑ y ∈ nnNeighbors v.1, ∑ τ' : ↥Λ → Bool, Q (σ', τ') * ind y σ' τ')
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    · exact Finset.sum_comm
  have hstep3 :
      ∀ y ∈ nnNeighbors v.1,
        ∑ σ' : ↥Λ → Bool, ∑ τ' : ↥Λ → Bool, Q (σ', τ') * ind y σ' τ' = extDisagree Λ Q y := by
    intro y _
    by_cases hy : y ∈ Λ
    · simp only [ind, extDisagree, hy, ↓reduceDIte, disagree]
      exact (Fintype.sum_prod_type
        (fun p : (↥Λ → Bool) × (↥Λ → Bool) =>
          Q p * (if p.1 ⟨y, hy⟩ = p.2 ⟨y, hy⟩ then (0 : ℝ) else 1))).symm
    · simp only [ind, extDisagree, hy, ↓reduceDIte, mul_one]
      exact hsumQ2
  calc
    ∑ σ' : ↥Λ → Bool, ∑ τ' : ↥Λ → Bool,
        Q (σ', τ') * |qPlus β u Λ η₀ σ' v - qMinus β u Λ η₀ τ' v|
        ≤ β * ∑ y ∈ nnNeighbors v.1,
            ∑ σ' : ↥Λ → Bool, ∑ τ' : ↥Λ → Bool, Q (σ', τ') * ind y σ' τ' :=
          hstep1.trans_eq hstep2
    _ = β * ∑ y ∈ nnNeighbors v.1, extDisagree Λ Q y := by
          rw [Finset.sum_congr rfl hstep3]

private lemma pow_anti_of_nonneg_of_le_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {a b : ℕ} (hab : a ≤ b) : r ^ b ≤ r ^ a := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
      rw [pow_succ]
      exact (mul_le_of_le_one_right (pow_nonneg hr0 m) hr1).trans ih

private def boxDepth {d : ℕ} (R : ℕ) (x : Site d) : ℕ :=
  (R + 1) - linfNorm x

private def depthBound (d : ℕ) (β : ℝ) (R k : ℕ) (x : Site d) : ℝ :=
  (2 * (d : ℝ) * β) ^ (min k (boxDepth R x))

private lemma depthBound_succ_le {d : ℕ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : 2 * (d : ℝ) * β ≤ 1)
    (R k : ℕ) (x : Site d) :
    depthBound d β R (k + 1) x ≤ depthBound d β R k x := by
  apply pow_anti_of_nonneg_of_le_one (by positivity) hβ1
  omega

private lemma depthBound_step_neighbor {d : ℕ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : 2 * (d : ℝ) * β ≤ 1)
    (R k : ℕ) (v : ↥(box (d := d) R)) :
    β * ∑ y ∈ nnNeighbors v.1, depthBound d β R k y ≤ depthBound d β R (k + 1) v.1 := by
  have hv : linfNorm v.1 ≤ R := mem_box_iff_linfNorm.mp v.2
  have hdepth_pos : 1 ≤ boxDepth R v.1 := by unfold boxDepth; omega
  set m := min (k + 1) (boxDepth R v.1)
  have hm_pos : 1 ≤ m := by omega
  have hny : ∀ y ∈ nnNeighbors v.1, depthBound d β R k y ≤ (2 * (d : ℝ) * β) ^ (m - 1) := by
    intro y hy
    have hlinf := linfNorm_neighbor_le hy
    apply pow_anti_of_nonneg_of_le_one (by positivity) hβ1
    have hm_eq : m = min (k + 1) (R + 1 - linfNorm v.1) := rfl
    dsimp only [boxDepth]
    omega
  have hr0 : 0 ≤ (2 * (d : ℝ) * β) ^ (m - 1) := pow_nonneg (by positivity) _
  have hcard : ((nnNeighbors v.1).card : ℝ) ≤ 2 * (d : ℝ) := by
    exact_mod_cast card_nnNeighbors_le v.1
  calc
    β * ∑ y ∈ nnNeighbors v.1, depthBound d β R k y
        ≤ β * ∑ _y ∈ nnNeighbors v.1, (2 * (d : ℝ) * β) ^ (m - 1) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hny) hβ0
    _ = β * (((nnNeighbors v.1).card : ℝ) * (2 * (d : ℝ) * β) ^ (m - 1)) := by simp
    _ ≤ β * ((2 * (d : ℝ)) * (2 * (d : ℝ) * β) ^ (m - 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hr0) hβ0
    _ = (2 * (d : ℝ) * β) * (2 * (d : ℝ) * β) ^ (m - 1) := by ring
    _ = (2 * (d : ℝ) * β) ^ m := by
          conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    _ = depthBound d β R (k + 1) v.1 := rfl

private lemma foldl_stepCoupled_bound {d n : ℕ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : 2 * (d : ℝ) * β ≤ 1)
    (u : Spin n) (R k : ℕ) (η₀ : Config d n) :
    ∀ (L : List ↥(box (d := d) R))
      (Q : (↥(box (d := d) R) → Bool) × (↥(box (d := d) R) → Bool) → ℝ),
      IsValidCoupling β u (box (d := d) R) η₀ Q →
      (∀ x : Site d, extDisagree (box (d := d) R) Q x ≤ depthBound d β R k x) →
      let Q' := L.foldl (fun acc v => stepCoupled β u (box (d := d) R) η₀ v acc) Q
      IsValidCoupling β u (box (d := d) R) η₀ Q' ∧
      (∀ x : Site d, extDisagree (box (d := d) R) Q' x ≤ depthBound d β R k x) ∧
      (∀ w : ↥(box (d := d) R),
        w ∈ L → disagree Q' w ≤ depthBound d β R (k + 1) w.1) := by
  intro L
  induction L with
  | nil =>
      intro Q hQ hbound
      exact ⟨hQ, hbound, fun _ hw => False.elim (List.not_mem_nil hw)⟩
  | cons v vs ih =>
      intro Q hQ hbound
      set Q₁ := stepCoupled β u (box (d := d) R) η₀ v Q
      have hQ₁ : IsValidCoupling β u (box (d := d) R) η₀ Q₁ :=
        isValidCoupling_step β u (box (d := d) R) η₀ v hQ
      have hv_next : disagree Q₁ v ≤ depthBound d β R (k + 1) v.1 := by
        refine (stepCoupled_disagree_self_le hβ0 u (box (d := d) R) η₀ v hQ).trans ?_
        refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hbound y) hβ0).trans ?_
        exact depthBound_step_neighbor hβ0 hβ1 R k v
      have hbound₁ : ∀ x : Site d, extDisagree (box (d := d) R) Q₁ x ≤ depthBound d β R k x := by
        intro x
        by_cases hx : x ∈ box (d := d) R
        · simp only [extDisagree, hx, ↓reduceDIte]
          by_cases hxv : (⟨x, hx⟩ : ↥(box (d := d) R)) = v
          · have hxv' : x = v.1 := congrArg Subtype.val hxv
            rw [hxv, hxv']
            exact hv_next.trans (depthBound_succ_le hβ0 hβ1 R k v.1)
          · rw [stepCoupled_disagree_of_ne β u (box (d := d) R) η₀ v ⟨x, hx⟩ hxv Q]
            simpa [extDisagree, hx] using hbound x
        · simpa [extDisagree, hx] using hbound x
      obtain ⟨hQ', hbound', hmem'⟩ := ih Q₁ hQ₁ hbound₁
      refine ⟨hQ', hbound', fun w hw => ?_⟩
      rcases List.mem_cons.mp hw with rfl | hw_vs
      · by_cases h_in_vs : w ∈ vs
        · exact hmem' w h_in_vs
        · have hpres : ∀ (M : List ↥(box (d := d) R))
              (P : (↥(box (d := d) R) → Bool) × (↥(box (d := d) R) → Bool) → ℝ),
              w ∉ M →
              disagree (M.foldl (fun acc z => stepCoupled β u (box (d := d) R) η₀ z acc) P) w =
                disagree P w := by
            intro M
            induction M with
            | nil => intro _ _; rfl
            | cons z zs ihM =>
                intro P hnot
                have hzw : w ≠ z := fun h => hnot (List.mem_cons.mpr (Or.inl h))
                have hnot_zs : w ∉ zs := fun h => hnot (List.mem_cons.mpr (Or.inr h))
                dsimp [List.foldl]
                rw [ihM _ hnot_zs, stepCoupled_disagree_of_ne β u (box (d := d) R) η₀ z w hzw P]
          dsimp [List.foldl]
          rw [hpres vs Q₁ h_in_vs]
          exact hv_next
      · exact hmem' w hw_vs

private lemma sign_expect_zero_le_pow {d n : ℕ} {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : 2 * (d : ℝ) * β ≤ 1) (u : Spin n) (R : ℕ) (η₀ : Config d n) :
    |∑ b : ↥(box (d := d) R) → Bool,
        pPlus β u (box (d := d) R) η₀ b *
          isingSpin (b ⟨0, zero_mem_box R⟩)| ≤
      (2 * (d : ℝ) * β) ^ (R + 1) := by
  let Λ := box (d := d) R
  let sweep (Q : (↥Λ → Bool) × (↥Λ → Bool) → ℝ) :=
    (Finset.univ : Finset ↥Λ).toList.foldl
      (fun acc v => stepCoupled β u Λ η₀ v acc) Q
  let Q₀ : (↥Λ → Bool) × (↥Λ → Bool) → ℝ :=
    fun p => pPlus β u Λ η₀ p.1 * pMinus β u Λ η₀ p.2
  have hstep : ∀ k : ℕ,
      IsValidCoupling β u Λ η₀ (sweep^[k] Q₀) ∧
      ∀ x : Site d, extDisagree Λ (sweep^[k] Q₀) x ≤ depthBound d β R k x := by
    intro k
    induction k with
    | zero =>
        have hvalid0 := isValidCoupling_init β u Λ η₀
        refine ⟨hvalid0, fun x => ?_⟩
        have hd0 : depthBound d β R 0 x = 1 := by simp [depthBound]
        rw [hd0]
        by_cases hx : x ∈ Λ
        · simp only [extDisagree, hx, ↓reduceDIte]
          exact disagree_le_one β u Λ η₀ hvalid0 ⟨x, hx⟩
        · simp [extDisagree, hx]
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        obtain ⟨hvk, hbk⟩ := ih
        obtain ⟨hv', -, hmem'⟩ := foldl_stepCoupled_bound hβ0 hβ1 u R k η₀
          (Finset.univ : Finset ↥Λ).toList (sweep^[k] Q₀) hvk hbk
        refine ⟨hv', fun x => ?_⟩
        by_cases hx : x ∈ Λ
        · simp only [extDisagree, hx, ↓reduceDIte]
          exact hmem' ⟨x, hx⟩ (Finset.mem_toList.mpr (Finset.mem_univ _))
        · have hnot : ¬ (linfNorm x ≤ R) := fun h => hx (mem_box_iff_linfNorm.mpr h)
          have hdepth0 : boxDepth R x = 0 := by unfold boxDepth; omega
          simp [extDisagree, hx, depthBound, hdepth0]
  obtain ⟨⟨hQpos, hQ1, hQ2⟩, hQbound⟩ := hstep (R + 1)
  set Q := sweep^[R + 1] Q₀
  let v₀ : ↥Λ := ⟨0, zero_mem_box R⟩
  have hminus_neg :
      ∑ τ : ↥Λ → Bool, pMinus β u Λ η₀ τ * isingSpin (τ v₀) =
        -∑ b : ↥Λ → Bool, pPlus β u Λ η₀ b * isingSpin (b v₀) := by
    let hnot_equiv : (↥Λ → Bool) ≃ (↥Λ → Bool) :=
      { toFun := fun b w => !b w
        invFun := fun b w => !b w
        left_inv := fun b => funext fun w => Bool.not_not (b w)
        right_inv := fun b => funext fun w => Bool.not_not (b w) }
    unfold pMinus
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv hnot_equiv _ _ fun τ => ?_
    have hnot : isingSpin (!τ v₀) = -isingSpin (τ v₀) := isingSpin_not (τ v₀)
    dsimp [hnot_equiv]
    rw [hnot]
    ring
  have hdiff_eq :
      2 * (∑ b : ↥Λ → Bool, pPlus β u Λ η₀ b * isingSpin (b v₀)) =
        ∑ p : (↥Λ → Bool) × (↥Λ → Bool),
          Q p * (isingSpin (p.1 v₀) - isingSpin (p.2 v₀)) := by
    rw [Fintype.sum_prod_type]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hs1 : ∑ σ : ↥Λ → Bool, (∑ τ : ↥Λ → Bool, Q (σ, τ)) * isingSpin (σ v₀) =
        ∑ σ : ↥Λ → Bool, pPlus β u Λ η₀ σ * isingSpin (σ v₀) :=
      Finset.sum_congr rfl fun σ _ => by rw [hQ1 σ]
    have hs2 : ∑ σ : ↥Λ → Bool, ∑ τ : ↥Λ → Bool, Q (σ, τ) * isingSpin (τ v₀) =
        ∑ τ : ↥Λ → Bool, pMinus β u Λ η₀ τ * isingSpin (τ v₀) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [← Finset.sum_mul, hQ2 τ]
    linarith [hs1, hs2, hminus_neg]
  have habs_le :
      |2 * (∑ b : ↥Λ → Bool, pPlus β u Λ η₀ b * isingSpin (b v₀))| ≤
        2 * disagree Q v₀ := by
    rw [hdiff_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    unfold disagree
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [abs_mul, abs_of_nonneg (hQpos p)]
    have hspin :
        |isingSpin (p.1 v₀) - isingSpin (p.2 v₀)| =
          2 * (if p.1 v₀ = p.2 v₀ then (0 : ℝ) else 1) := by
      cases p.1 v₀ <;> cases p.2 v₀ <;> norm_num [isingSpin]
    rw [hspin]
    ring_nf
    exact le_rfl
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at habs_le
  have hd_zero : disagree Q v₀ ≤ (2 * (d : ℝ) * β) ^ (R + 1) := by
    have h0 := hQbound (0 : Site d)
    simpa [Λ, extDisagree, zero_mem_box R, v₀, depthBound, boxDepth, linfNorm_zero] using h0
  linarith

private lemma continuous_signEnergy {d n : ℕ} (β : ℝ) (u : Spin n) (Λ : Finset (Site d))
    (ω : Config d n) (b : ↥Λ → Bool) :
    Continuous (fun σ : ↥Λ → Spin n => signEnergy β u Λ (glue Λ σ ω) b) := by
  unfold signEnergy
  refine continuous_const.mul (continuous_finset_sum _ fun e _ => ?_)
  refine Sym2.ind (fun x y => ?_) e
  have hgx : Continuous (fun σ : ↥Λ → Spin n => (glue Λ σ ω) x) :=
    (continuous_apply x).comp (continuous_glue Λ ω)
  have hgy : Continuous (fun σ : ↥Λ → Spin n => (glue Λ σ ω) y) :=
    (continuous_apply y).comp (continuous_glue Λ ω)
  exact continuous_const.mul
    ((continuous_spinDot.comp ((continuous_const (y := u)).prodMk hgx)).mul
      (continuous_spinDot.comp ((continuous_const (y := u)).prodMk hgy)))

set_option maxHeartbeats 400000 in
private lemma interior_spinDot_zero_le_pow {d n : ℕ} [NeZero n] {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : 2 * (d : ℝ) * β ≤ 1) (u : Spin n) (R : ℕ) (ω : Config d n) :
    |∫ σ, spinDot u (σ ⟨0, zero_mem_box R⟩)
        ∂(zeroFieldGibbsInterior β (box (d := d) R) ω)| ≤
      (2 * (d : ℝ) * β) ^ (R + 1) := by
  let Λ := box (d := d) R
  let v₀ : ↥Λ := ⟨0, zero_mem_box R⟩
  let μ₀ := refMeasure Λ n
  have hcontE : Continuous (fun σ : ↥Λ → Spin n => Real.exp (edgeEnergy β Λ (glue Λ σ ω))) :=
    Real.continuous_exp.comp (continuous_edgeEnergy_glue β Λ ω)
  have hintE : Integrable (fun σ : ↥Λ → Spin n => Real.exp (edgeEnergy β Λ (glue Λ σ ω))) μ₀ :=
    hcontE.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcontF : Continuous (fun σ : ↥Λ → Spin n => spinDot u (σ v₀)) :=
    continuous_spinDot.comp (continuous_const.prodMk (continuous_apply v₀))
  set Z := ∫ σ, Real.exp (edgeEnergy β Λ (glue Λ σ ω)) ∂μ₀
  have hZ_pos : 0 < Z := integral_exp_pos hintE
  have htilted :
      ∫ σ, spinDot u (σ v₀) ∂(zeroFieldGibbsInterior β Λ ω) =
        (∫ σ, Real.exp (edgeEnergy β Λ (glue Λ σ ω)) * spinDot u (σ v₀) ∂μ₀) / Z := by
    unfold zeroFieldGibbsInterior
    rw [integral_tilted]
    simp_rw [smul_eq_mul, div_mul_eq_mul_div]
    exact integral_div Z _
  let Ncard : ℝ := (Fintype.card (↥Λ → Bool) : ℝ)
  have hN_pos : 0 < Ncard := by
    dsimp [Ncard]
    exact_mod_cast Fintype.card_pos (α := ↥Λ → Bool)
  have hcont_flip : ∀ b : ↥Λ → Bool, Continuous (flipSpins u b) := by
    intro b
    refine continuous_pi fun v => ?_
    dsimp [flipSpins, condReflect]
    split_ifs
    · exact continuous_apply v
    · exact (continuous_rotateSpin _).comp (continuous_apply v)
  have hZ_avg :
      Ncard * Z =
        ∫ σ, Real.exp (baseEnergy β u Λ (glue Λ σ ω)) *
          signZ β u Λ (glue Λ σ ω) ∂μ₀ := by
    have h1 : ∀ b : ↥Λ → Bool,
        Z = ∫ σ, Real.exp (edgeEnergy β Λ (glue Λ (flipSpins u b σ) ω)) ∂μ₀ := by
      intro b
      have hmp := flipSpins_measurePreserving (Λ := Λ) u b
      calc Z = ∫ σ, Real.exp (edgeEnergy β Λ (glue Λ σ ω)) ∂(μ₀.map (flipSpins u b)) := by
              rw [hmp.map_eq]
        _ = ∫ σ, Real.exp (edgeEnergy β Λ (glue Λ (flipSpins u b σ) ω)) ∂μ₀ :=
              integral_map hmp.measurable.aemeasurable hcontE.aestronglyMeasurable
    have hsum :
        ∑ b : ↥Λ → Bool,
            ∫ σ, Real.exp (edgeEnergy β Λ (glue Λ (flipSpins u b σ) ω)) ∂μ₀ =
          Ncard * Z := by
      rw [Finset.sum_congr rfl fun b _ => (h1 b).symm]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hint_b : ∀ b : ↥Λ → Bool,
        Integrable (fun σ => Real.exp (edgeEnergy β Λ (glue Λ (flipSpins u b σ) ω))) μ₀ := fun b =>
      (hcontE.comp (hcont_flip b)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← hsum, ← integral_finset_sum _ (fun b _ => hint_b b)]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    dsimp only
    unfold signZ
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [edgeEnergy_flipSpins, Real.exp_add]
  have hnum_avg :
      Ncard * (∫ σ, Real.exp (edgeEnergy β Λ (glue Λ σ ω)) * spinDot u (σ v₀) ∂μ₀) =
        ∫ σ, Real.exp (baseEnergy β u Λ (glue Λ σ ω)) * spinDot u (σ v₀) *
          (signZ β u Λ (glue Λ σ ω) *
            ∑ b : ↥Λ → Bool,
              pPlus β u Λ (glue Λ σ ω) b * isingSpin (b v₀)) ∂μ₀ := by
    have h1 : ∀ b : ↥Λ → Bool,
        (∫ σ, Real.exp (edgeEnergy β Λ (glue Λ σ ω)) * spinDot u (σ v₀) ∂μ₀) =
          ∫ σ, Real.exp (edgeEnergy β Λ (glue Λ (flipSpins u b σ) ω)) *
            spinDot u (flipSpins u b σ v₀) ∂μ₀ := by
      intro b
      have hmp := flipSpins_measurePreserving (Λ := Λ) u b
      calc (∫ σ, Real.exp (edgeEnergy β Λ (glue Λ σ ω)) * spinDot u (σ v₀) ∂μ₀)
          = ∫ σ, Real.exp (edgeEnergy β Λ (glue Λ σ ω)) * spinDot u (σ v₀)
              ∂(μ₀.map (flipSpins u b)) := by rw [hmp.map_eq]
        _ = ∫ σ, Real.exp (edgeEnergy β Λ (glue Λ (flipSpins u b σ) ω)) *
              spinDot u (flipSpins u b σ v₀) ∂μ₀ :=
            integral_map hmp.measurable.aemeasurable (hcontE.mul hcontF).aestronglyMeasurable
    have hsum :
        ∑ b : ↥Λ → Bool,
            ∫ σ, Real.exp (edgeEnergy β Λ (glue Λ (flipSpins u b σ) ω)) *
              spinDot u (flipSpins u b σ v₀) ∂μ₀ =
          Ncard * (∫ σ, Real.exp (edgeEnergy β Λ (glue Λ σ ω)) * spinDot u (σ v₀) ∂μ₀) := by
      rw [Finset.sum_congr rfl fun b _ => (h1 b).symm]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hint_b : ∀ b : ↥Λ → Bool,
        Integrable (fun σ => Real.exp (edgeEnergy β Λ (glue Λ (flipSpins u b σ) ω)) *
          spinDot u (flipSpins u b σ v₀)) μ₀ := fun b =>
      ((hcontE.mul hcontF).comp (hcont_flip b)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← hsum, ← integral_finset_sum _ (fun b _ => hint_b b)]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    dsimp only
    have hp_id : ∀ b : ↥Λ → Bool,
        Real.exp (signEnergy β u Λ (glue Λ σ ω) b) =
          signZ β u Λ (glue Λ σ ω) * pPlus β u Λ (glue Λ σ ω) b := by
      intro b
      unfold pPlus
      exact (mul_div_cancel₀ _ (signZ_pos β u Λ (glue Λ σ ω)).ne').symm
    simp_rw [edgeEnergy_flipSpins, Real.exp_add, flipSpins, spinDot_u_condReflect, hp_id]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => by ring
  have hcont_base : Continuous (fun σ : ↥Λ → Spin n => baseEnergy β u Λ (glue Λ σ ω)) := by
    unfold baseEnergy
    refine continuous_const.mul (continuous_finset_sum _ fun e _ => ?_)
    refine Sym2.ind (fun x y => ?_) e
    have hgx : Continuous (fun σ : ↥Λ → Spin n => (glue Λ σ ω) x) :=
      (continuous_apply x).comp (continuous_glue Λ ω)
    have hgy : Continuous (fun σ : ↥Λ → Spin n => (glue Λ σ ω) y) :=
      (continuous_apply y).comp (continuous_glue Λ ω)
    exact (continuous_spinDot.comp (hgx.prodMk hgy)).sub
      ((continuous_spinDot.comp ((continuous_const (y := u)).prodMk hgx)).mul
        (continuous_spinDot.comp ((continuous_const (y := u)).prodMk hgy)))
  have hcont_signZ : Continuous (fun σ : ↥Λ → Spin n => signZ β u Λ (glue Λ σ ω)) :=
    continuous_finset_sum _ fun b _ => Real.continuous_exp.comp (continuous_signEnergy β u Λ ω b)
  have hint_W : Integrable (fun σ : ↥Λ → Spin n =>
      (Real.exp (baseEnergy β u Λ (glue Λ σ ω)) * signZ β u Λ (glue Λ σ ω)) *
        (2 * (d : ℝ) * β) ^ (R + 1)) μ₀ :=
    (((Real.continuous_exp.comp hcont_base).mul hcont_signZ).mul
      continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hbound_num :
      |Ncard * (∫ σ, Real.exp (edgeEnergy β Λ (glue Λ σ ω)) * spinDot u (σ v₀) ∂μ₀)| ≤
        (Ncard * Z) * (2 * (d : ℝ) * β) ^ (R + 1) := by
    rw [hnum_avg, hZ_avg, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_mul_const]
    refine integral_mono_ae (by
      refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
      refine Continuous.norm ?_
      refine ((Real.continuous_exp.comp hcont_base).mul hcontF).mul ?_
      refine hcont_signZ.mul (continuous_finset_sum _ fun b _ => ?_)
      unfold pPlus
      exact ((Real.continuous_exp.comp (continuous_signEnergy β u Λ ω b)).div
        hcont_signZ fun _ => (signZ_pos _ _ _ _).ne').mul continuous_const)
      hint_W (ae_of_all _ fun σ => ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_pos (Real.exp_pos _), abs_of_pos (signZ_pos β u Λ (glue Λ σ ω))]
    have hdot : |spinDot u (σ v₀)| ≤ 1 := abs_spinDot_le_one u (σ v₀)
    have hsign := sign_expect_zero_le_pow hβ0 hβ1 u R (glue Λ σ ω)
    have hposW : 0 ≤ Real.exp (baseEnergy β u Λ (glue Λ σ ω)) * signZ β u Λ (glue Λ σ ω) :=
      mul_nonneg (Real.exp_pos _).le (signZ_pos _ _ _ _).le
    calc
      Real.exp (baseEnergy β u Λ (glue Λ σ ω)) * |spinDot u (σ v₀)| *
          (signZ β u Λ (glue Λ σ ω) *
            |∑ b : ↥Λ → Bool, pPlus β u Λ (glue Λ σ ω) b * isingSpin (b v₀)|)
          = (Real.exp (baseEnergy β u Λ (glue Λ σ ω)) * signZ β u Λ (glue Λ σ ω)) *
              (|spinDot u (σ v₀)| *
                |∑ b : ↥Λ → Bool, pPlus β u Λ (glue Λ σ ω) b * isingSpin (b v₀)|) := by ring
      _ ≤ (Real.exp (baseEnergy β u Λ (glue Λ σ ω)) * signZ β u Λ (glue Λ σ ω)) *
            (1 * (2 * (d : ℝ) * β) ^ (R + 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hdot hsign (abs_nonneg _) zero_le_one) hposW
      _ = (Real.exp (baseEnergy β u Λ (glue Λ σ ω)) * signZ β u Λ (glue Λ σ ω)) *
            (2 * (d : ℝ) * β) ^ (R + 1) := by ring
  rw [htilted, abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos]
  rw [abs_mul, abs_of_pos hN_pos] at hbound_num
  nlinarith

private lemma continuous_glue_uncurry {d n : ℕ} (Λ : Finset (Site d)) :
    Continuous (fun p : Config d n × (↥Λ → Spin n) => glue Λ p.2 p.1) := by
  refine continuous_pi fun x => ?_
  by_cases hx : x ∈ Λ
  · simp only [glue, hx, ↓reduceDIte]
    exact (continuous_apply (⟨x, hx⟩ : ↥Λ)).comp continuous_snd
  · simp only [glue, hx, ↓reduceDIte]
    exact (continuous_apply x).comp continuous_fst

private lemma continuous_edgeEnergy_uncurry {d n : ℕ} (β : ℝ) (Λ : Finset (Site d)) :
    Continuous (fun p : Config d n × (↥Λ → Spin n) => edgeEnergy β Λ (glue Λ p.2 p.1)) := by
  unfold edgeEnergy
  refine continuous_const.mul (continuous_finset_sum _ fun e _ => ?_)
  refine Sym2.ind (fun x y => ?_) e
  exact continuous_spinDot.comp
    (((continuous_apply x).comp (continuous_glue_uncurry Λ)).prodMk
      ((continuous_apply y).comp (continuous_glue_uncurry Λ)))

private lemma measurable_zeroFieldGibbsKernel_apply {d n : ℕ} [NeZero n]
    (β : ℝ) (Λ : Finset (Site d)) {A : Set (Config d n)} (hA : MeasurableSet A) :
    Measurable (fun ω : Config d n => zeroFieldGibbsKernel β Λ ω A) := by
  let μ₀ := refMeasure Λ n
  have hcont_exp : Continuous (fun p : Config d n × (↥Λ → Spin n) =>
      Real.exp (edgeEnergy β Λ (glue Λ p.2 p.1))) :=
    Real.continuous_exp.comp (continuous_edgeEnergy_uncurry β Λ)
  have hZ_meas : Measurable (fun ω : Config d n =>
      ∫ σ, Real.exp (edgeEnergy β Λ (glue Λ σ ω)) ∂μ₀) := by
    have h_eq : (fun ω : Config d n => ∫ σ, Real.exp (edgeEnergy β Λ (glue Λ σ ω)) ∂μ₀) =
        fun ω => (∫⁻ σ, ENNReal.ofReal (Real.exp (edgeEnergy β Λ (glue Λ σ ω))) ∂μ₀).toReal := by
      ext ω
      have hint : Integrable (fun σ => Real.exp (edgeEnergy β Λ (glue Λ σ ω))) μ₀ :=
        (Real.continuous_exp.comp (continuous_edgeEnergy_glue β Λ ω)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (Real.exp_pos _).le),
        ENNReal.toReal_ofReal (integral_exp_pos hint).le]
    rw [h_eq]
    exact (hcont_exp.measurable.ennreal_ofReal.lintegral_prod_right').ennreal_toReal
  have h_apply : (fun ω : Config d n => zeroFieldGibbsKernel β Λ ω A) =
      fun ω => ∫⁻ σ,
        (A.indicator (fun _ => (1 : ℝ≥0∞)) (glue Λ σ ω)) *
          ENNReal.ofReal (Real.exp (edgeEnergy β Λ (glue Λ σ ω)) /
            ∫ σ', Real.exp (edgeEnergy β Λ (glue Λ σ' ω)) ∂μ₀) ∂μ₀ := by
    ext ω
    unfold zeroFieldGibbsKernel zeroFieldGibbsInterior
    rw [Measure.map_apply (continuous_glue Λ ω).measurable hA,
      tilted_apply' μ₀ _ ((continuous_glue Λ ω).measurable hA),
      ← lintegral_indicator ((continuous_glue Λ ω).measurable hA)]
    congr 1
    ext σ
    by_cases hmem : glue Λ σ ω ∈ A <;> simp [Set.mem_preimage, hmem]
  rw [h_apply]
  refine Measurable.lintegral_prod_right'
    (f := fun p : Config d n × (↥Λ → Spin n) =>
      A.indicator (fun _ => (1 : ℝ≥0∞)) (glue Λ p.2 p.1) *
        ENNReal.ofReal (Real.exp (edgeEnergy β Λ (glue Λ p.2 p.1)) /
          ∫ σ', Real.exp (edgeEnergy β Λ (glue Λ σ' p.1)) ∂μ₀)) ?_
  have hm1 : Measurable (fun p : Config d n × (↥Λ → Spin n) =>
      A.indicator (fun _ => (1 : ℝ≥0∞)) (glue Λ p.2 p.1)) :=
    (measurable_const.indicator hA).comp (continuous_glue_uncurry Λ).measurable
  have hm2 : Measurable (fun p : Config d n × (↥Λ → Spin n) =>
      ENNReal.ofReal (Real.exp (edgeEnergy β Λ (glue Λ p.2 p.1)) /
        ∫ σ', Real.exp (edgeEnergy β Λ (glue Λ σ' p.1)) ∂μ₀)) :=
    (hcont_exp.measurable.div (hZ_meas.comp measurable_fst)).ennreal_ofReal
  exact hm1.mul hm2

private lemma gibbs_lintegral_eq {d n : ℕ} [NeZero n] (β : ℝ) (Λ : Finset (Site d))
    {η : Measure (Config d n)} (hgibbs : IsZeroFieldGibbsState β η)
    {g : Config d n → ℝ≥0∞} (hg : Measurable g) :
    (Measurable fun ω => ∫⁻ ω', g ω' ∂(zeroFieldGibbsKernel β Λ ω)) ∧
    ∫⁻ ω, g ω ∂η = ∫⁻ ω, (∫⁻ ω', g ω' ∂(zeroFieldGibbsKernel β Λ ω)) ∂η := by
  refine Measurable.ennreal_induction
    (motive := fun f =>
      (Measurable fun ω => ∫⁻ ω', f ω' ∂(zeroFieldGibbsKernel β Λ ω)) ∧
      ∫⁻ ω, f ω ∂η = ∫⁻ ω, (∫⁻ ω', f ω' ∂(zeroFieldGibbsKernel β Λ ω)) ∂η)
    ?_ ?_ ?_ hg
  · intro c s hs
    have hinner : (fun ω => ∫⁻ ω', s.indicator (fun _ => c) ω' ∂(zeroFieldGibbsKernel β Λ ω)) =
        fun ω => c * zeroFieldGibbsKernel β Λ ω s := by
      ext ω
      exact lintegral_indicator_const hs c
    rw [hinner]
    have hm := measurable_zeroFieldGibbsKernel_apply β Λ hs
    refine ⟨hm.const_mul c, ?_⟩
    rw [lintegral_indicator_const hs c, hgibbs.2 Λ s hs, lintegral_const_mul c hm]
  · intro f₁ f₂ _ hf₁ _ ⟨hm₁, hi₁⟩ ⟨hm₂, hi₂⟩
    have hadd : (fun ω => ∫⁻ ω', (f₁ + f₂) ω' ∂(zeroFieldGibbsKernel β Λ ω)) =
        fun ω => (∫⁻ ω', f₁ ω' ∂(zeroFieldGibbsKernel β Λ ω)) +
          (∫⁻ ω', f₂ ω' ∂(zeroFieldGibbsKernel β Λ ω)) := by
      ext ω
      exact lintegral_add_left hf₁ f₂
    rw [hadd]
    refine ⟨hm₁.add hm₂, ?_⟩
    simp only [Pi.add_apply]
    rw [lintegral_add_left hf₁ f₂, hi₁, hi₂, lintegral_add_left hm₁]
  · intro f hf hmono ih
    have hsup : (fun ω => ∫⁻ ω', (⨆ k, f k ω') ∂(zeroFieldGibbsKernel β Λ ω)) =
        fun ω => ⨆ k, ∫⁻ ω', f k ω' ∂(zeroFieldGibbsKernel β Λ ω) := by
      ext ω
      exact lintegral_iSup hf hmono
    rw [hsup]
    refine ⟨Measurable.iSup fun k => (ih k).1, ?_⟩
    rw [lintegral_iSup hf hmono, lintegral_iSup (fun k => (ih k).1)]
    · congr 1; ext k; exact (ih k).2
    · intro i j hij ω
      exact lintegral_mono fun ω' => hmono hij ω'

private lemma integral_spinDot_zero_eq_gibbs {d n : ℕ} [NeZero n] (β : ℝ) (R : ℕ) (u : Spin n)
    {η : Measure (Config d n)} (hgibbs : IsZeroFieldGibbsState β η) :
    ∫ ω, spinDot u (ω 0) ∂η =
      ∫ ω, (∫ σ, spinDot u (σ ⟨0, zero_mem_box R⟩)
        ∂(zeroFieldGibbsInterior β (box (d := d) R) ω)) ∂η := by
  haveI : IsProbabilityMeasure η := hgibbs.1
  let Λ := box (d := d) R
  let f : Config d n → ℝ := fun ω => 1 + spinDot u (ω 0)
  have hdot_cont : Continuous (fun ω : Config d n => spinDot u (ω 0)) :=
    continuous_spinDot.comp ((continuous_const (y := u)).prodMk (continuous_apply 0))
  have hf_cont : Continuous f := continuous_const.add hdot_cont
  have hf_nonneg : ∀ ω, 0 ≤ f ω := fun ω => by
    dsimp [f]
    linarith [abs_le.mp (abs_spinDot_le_one u (ω 0))]
  obtain ⟨hm_g, hl_eq⟩ := gibbs_lintegral_eq β Λ hgibbs hf_cont.measurable.ennreal_ofReal
  have hint_η : Integrable f η :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hl_lhs : ∫⁻ ω, ENNReal.ofReal (f ω) ∂η = ENNReal.ofReal (∫ ω, f ω ∂η) :=
    (ofReal_integral_eq_lintegral_ofReal hint_η (ae_of_all _ hf_nonneg)).symm
  have hinner_eq : ∀ ω : Config d n,
      ∫⁻ ω', ENNReal.ofReal (f ω') ∂(zeroFieldGibbsKernel β Λ ω) =
        ENNReal.ofReal (∫ ω', f ω' ∂(zeroFieldGibbsKernel β Λ ω)) := by
    intro ω
    have hint_K : Integrable f (zeroFieldGibbsKernel β Λ ω) :=
      hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact (ofReal_integral_eq_lintegral_ofReal hint_K (ae_of_all _ hf_nonneg)).symm
  let F : Config d n → ℝ := fun ω => ∫ ω', f ω' ∂(zeroFieldGibbsKernel β Λ ω)
  have hF_nonneg : ∀ ω, 0 ≤ F ω := fun _ => integral_nonneg hf_nonneg
  have hF_le : ∀ ω, F ω ≤ 2 := fun ω => by
    have hle2 : ∀ ω', f ω' ≤ 2 := fun ω' => by
      dsimp [f]; linarith [abs_le.mp (abs_spinDot_le_one u (ω' 0))]
    calc
      F ω ≤ ∫ _ω', (2 : ℝ) ∂(zeroFieldGibbsKernel β Λ ω) :=
        integral_mono (hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (integrable_const 2) hle2
      _ = 2 := by simp
  have hF_meas : Measurable F := by
    have hto : F = fun ω => (∫⁻ ω', ENNReal.ofReal (f ω') ∂(zeroFieldGibbsKernel β Λ ω)).toReal := by
      ext ω
      rw [hinner_eq ω, ENNReal.toReal_ofReal (hF_nonneg ω)]
    rw [hto]
    exact hm_g.ennreal_toReal
  have hint_F : Integrable F η :=
    Integrable.mono' (integrable_const (2 : ℝ)) hF_meas.aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (hF_nonneg ω)]; exact hF_le ω)
  have hl_rhs :
      ∫⁻ ω, (∫⁻ ω', ENNReal.ofReal (f ω') ∂(zeroFieldGibbsKernel β Λ ω)) ∂η =
        ENNReal.ofReal (∫ ω, F ω ∂η) := by
    simp_rw [hinner_eq]
    exact (ofReal_integral_eq_lintegral_ofReal hint_F (ae_of_all _ hF_nonneg)).symm
  rw [hl_lhs, hl_rhs] at hl_eq
  have hreal_eq : ∫ ω, f ω ∂η = ∫ ω, F ω ∂η :=
    (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hf_nonneg) (integral_nonneg hF_nonneg)).mp hl_eq
  have hint_dot : Integrable (fun ω : Config d n => spinDot u (ω 0)) η :=
    hdot_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlhs_split : ∫ ω, f ω ∂η = 1 + ∫ ω, spinDot u (ω 0) ∂η := by
    dsimp [f]
    rw [integral_add (integrable_const 1) hint_dot, integral_const]
    simp
  have hF_split : ∀ ω,
      F ω = 1 + ∫ σ, spinDot u (σ ⟨0, zero_mem_box R⟩) ∂(zeroFieldGibbsInterior β Λ ω) := by
    intro ω
    dsimp [F, f]
    have hint_Kdot : Integrable (fun ω' : Config d n => spinDot u (ω' 0))
        (zeroFieldGibbsKernel β Λ ω) :=
      hdot_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_add (integrable_const 1) hint_Kdot, integral_const]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, add_right_inj]
    unfold zeroFieldGibbsKernel
    rw [integral_map (continuous_glue Λ ω).aemeasurable hdot_cont.aestronglyMeasurable]
    simp [Λ, glue, zero_mem_box R]
  have hint_inner_dot : Integrable
      (fun ω => ∫ σ, spinDot u (σ ⟨0, zero_mem_box R⟩) ∂(zeroFieldGibbsInterior β Λ ω)) η := by
    have heq : (fun ω => ∫ σ, spinDot u (σ ⟨0, zero_mem_box R⟩) ∂(zeroFieldGibbsInterior β Λ ω)) =
        fun ω => F ω - 1 := funext fun ω => by linarith [hF_split ω]
    rw [heq]
    exact hint_F.sub (integrable_const 1)
  have hrhs_split :
      ∫ ω, F ω ∂η =
        1 + ∫ ω, (∫ σ, spinDot u (σ ⟨0, zero_mem_box R⟩) ∂(zeroFieldGibbsInterior β Λ ω)) ∂η := by
    simp_rw [hF_split]
    rw [integral_add (integrable_const 1) hint_inner_dot, integral_const]
    simp
  linarith [hreal_eq, hlhs_split, hrhs_split]

/-- Small-`β` absence of magnetization: when `0 ≤ β` and `2 * d * β < 1`, every zero-field
Gibbs state has zero mean spin along every unit direction `u`, hence `spontaneousMag d n β u = 0`. -/
theorem small_beta_zero_mag (d n : ℕ) [NeZero d] [NeZero n]
    (β : ℝ) (hβ0 : 0 ≤ β) (hβsmall : 2 * (d : ℝ) * β < 1) (u : Spin n) :
    spontaneousMag d n β u = 0 := by
  have hnonneg : 0 ≤ spontaneousMag d n β u := spontaneousMag_nonneg d n β hβ0 u
  obtain ⟨-, ⟨η, hgibbs, -, hmax⟩⟩ := lemma_2_1_spontaneousMag_max d n β hβ0 u
  haveI : IsProbabilityMeasure η := hgibbs.1
  have hle_pow : ∀ R : ℕ, spontaneousMag d n β u ≤ (2 * (d : ℝ) * β) ^ (R + 1) := by
    intro R
    rw [← hmax, integral_spinDot_zero_eq_gibbs β R u hgibbs]
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    have hb := norm_integral_le_of_norm_le_const (μ := η)
      (C := (2 * (d : ℝ) * β) ^ (R + 1)) (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]
        exact interior_spinDot_zero_le_pow hβ0 hβsmall.le u R ω)
    simpa using hb
  have htend : Tendsto (fun R : ℕ => (2 * (d : ℝ) * β) ^ (R + 1)) atTop (nhds 0) := by
    have hr : |2 * (d : ℝ) * β| < 1 := by
      rw [abs_of_nonneg (by positivity)]
      exact hβsmall
    exact (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr).comp (tendsto_add_atTop_nat 1)
  have hle0 : spontaneousMag d n β u ≤ 0 := ge_of_tendsto' htend hle_pow
  linarith

/-! ### Part 2: Torus Fourier analysis, uniform infrared integrability, and large-`β` ordering -/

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
  · push_neg at hu3
    have hcos_le : Real.cos u ≤ 1 / 2 := by
      rw [← Real.cos_pi_div_three]
      exact Real.antitoneOn_cos
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨hu0, hupi⟩
        hu3.le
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
  · push_neg at h
    have h2 : (L : ℝ) ≤ 2 * (r.val : ℝ) := by exact_mod_cast h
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
    push_neg at hall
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

private lemma voxel_coord_le_five_eighths {d L : ℕ} [NeZero L] (hL4 : 4 ≤ L)
    (q : TorusSite d L) {θ : Vec d} (hθ : θ ∈ voxel q) (j : Fin d) :
    |θ j| ≤ 5 / 8 := by
  have hj := hθ j trivial
  have hcr := abs_le.mp (abs_centeredRatio_le_half (q j))
  have hL_cast : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL4
  have hstep : 1 / (2 * (L : ℝ)) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  rw [abs_le]
  constructor <;> linarith [hj.1, hj.2, hcr.1, hcr.2]

private lemma voxel_inv_eig_le {d L : ℕ} [NeZero L] (hL4 : 4 ≤ L)
    {q : TorusSite d L} (hq : q ≠ 0) {θ : Vec d} (hθ : θ ∈ voxel q) :
    0 < ‖θ‖ ∧ (torusLaplacianEig q)⁻¹ ≤ ((d : ℝ) + 2) / ‖θ‖ ^ 2 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hex : ∃ j₀ : Fin d, q j₀ ≠ 0 := by
    by_contra hall
    push_neg at hall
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
    haveI : Nontrivial (Vec d) :=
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

private lemma voxel_subset_ball {d L : ℕ} [NeZero L] (hL4 : 4 ≤ L)
    (q : TorusSite d L) :
    voxel q ⊆ Metric.ball (0 : Vec d) ((d : ℝ) + 2) := by
  intro θ hθ
  rw [Metric.mem_ball, dist_zero_right]
  have hsq : ‖θ‖ ^ 2 < ((d : ℝ) + 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have h1 : ∑ j : Fin d, (θ j) ^ 2 ≤ ∑ _j : Fin d, (1 : ℝ) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hj := voxel_coord_le_five_eighths hL4 q hθ j
      rw [← sq_abs (θ j)]
      nlinarith [abs_nonneg (θ j)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    nlinarith
  nlinarith [norm_nonneg θ]

private lemma sum_inv_torusLaplacianEig_le {d L : ℕ} (hd : 3 ≤ d) [NeZero L] (hL4 : 4 ≤ L) :
    ((L : ℝ) ^ d)⁻¹ *
        ∑ q ∈ (Finset.univ.erase (0 : TorusSite d L)), (torusLaplacianEig q)⁻¹ ≤
      ∫ θ in Metric.ball (0 : Vec d) ((d : ℝ) + 2), ((d : ℝ) + 2) / ‖θ‖ ^ 2 ∂volume := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  let S := Finset.univ.erase (0 : TorusSite d L)
  let B := Metric.ball (0 : Vec d) ((d : ℝ) + 2)
  have hintB := inv_norm_sq_integrableOn_ball hd ((d : ℝ) + 2)
  rw [Finset.mul_sum]
  have hterm : ∀ q ∈ S,
      ((L : ℝ) ^ d)⁻¹ * (torusLaplacianEig q)⁻¹ ≤
        ∫ θ in voxel q, ((d : ℝ) + 2) / ‖θ‖ ^ 2 ∂volume := by
    intro q hq
    have hq0 : q ≠ 0 := Finset.ne_of_mem_erase hq
    have hvol : ((L : ℝ) ^ d)⁻¹ = ((volume : Measure (Vec d)) (voxel q)).toReal := by
      rw [volume_voxel q, ENNReal.toReal_ofReal (by positivity)]
    have hconst : ((L : ℝ) ^ d)⁻¹ * (torusLaplacianEig q)⁻¹ =
        ∫ _θ in voxel q, (torusLaplacianEig q)⁻¹ ∂volume := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, ← hvol]
    rw [hconst]
    have hint_v : IntegrableOn (fun θ : Vec d => ((d : ℝ) + 2) / ‖θ‖ ^ 2) (voxel q) volume :=
      hintB.mono_set (voxel_subset_ball hL4 q)
    have hfin_v : (volume : Measure (Vec d)) (voxel q) ≠ ∞ := by
      rw [volume_voxel q]; exact ENNReal.ofReal_ne_top
    refine setIntegral_mono_on (integrableOn_const hfin_v) hint_v (measurableSet_voxel q) ?_
    intro θ hθ
    exact (voxel_inv_eig_le hL4 hq0 hθ).2
  calc
    ∑ q ∈ S, ((L : ℝ) ^ d)⁻¹ * (torusLaplacianEig q)⁻¹
        ≤ ∑ q ∈ S, ∫ θ in voxel q, ((d : ℝ) + 2) / ‖θ‖ ^ 2 ∂volume :=
          Finset.sum_le_sum hterm
    _ = ∫ θ in (⋃ q ∈ S, voxel q), ((d : ℝ) + 2) / ‖θ‖ ^ 2 ∂volume := by
          refine (integral_biUnion_finset S (fun q _ => measurableSet_voxel q) ?_ ?_).symm
          · intro q₁ _ q₂ _ hne
            exact voxel_disjoint hne
          · intro q _
            exact hintB.mono_set (voxel_subset_ball hL4 q)
    _ ≤ ∫ θ in B, ((d : ℝ) + 2) / ‖θ‖ ^ 2 ∂volume := by
          refine setIntegral_mono_set hintB (ae_of_all _ fun _ => by positivity) ?_
          exact Filter.Eventually.of_forall (Set.iUnion₂_subset fun q _ => voxel_subset_ball hL4 q)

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
        by_contra hall; push_neg at hall; exact hw0 (funext hall)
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

private lemma torus_parseval_total {d n L : ℕ} [NeZero L] (σ : TorusSite d L → Spin n) :
    (((L : ℝ) ^ d) ^ 2)⁻¹ * ∑ q : TorusSite d L, torusFourierSq q σ = 1 := by
  have hL_ne : (L : ℝ) ^ d ≠ 0 := pow_ne_zero d (by exact_mod_cast NeZero.ne L)
  have h0 := pointwise_wiener_khinchin (0 : TorusSite d L) σ
  have hzero_val : ∀ j : Fin d, (((0 : TorusSite d L) j).val : ℝ) = 0 := fun _ => by simp
  simp_rw [hzero_val, mul_zero, Finset.sum_const_zero, Real.cos_zero, one_mul, add_zero] at h0
  rw [h0]
  have hself : ∀ y : TorusSite d L, spinDot (σ y) (σ y) = 1 := fun y => spin_inner_self (σ y)
  simp_rw [hself]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, card_torusSite,
    inv_mul_cancel₀ hL_ne]

private lemma torusFourierSq_nonneg {d n L : ℕ} [NeZero L]
    (q : TorusSite d L) (σ : TorusSite d L → Spin n) :
    0 ≤ torusFourierSq q σ :=
  Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

private lemma continuous_torusFourierSq {d n L : ℕ} [NeZero L] (q : TorusSite d L) :
    Continuous (torusFourierSq (d := d) (n := n) (L := L) q) := by
  unfold torusFourierSq
  refine continuous_finset_sum _ fun a _ => ?_
  refine ((continuous_finset_sum _ fun x _ => ?_).pow 2).add
    ((continuous_finset_sum _ fun x _ => ?_).pow 2)
  · exact continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) a).comp
      (continuous_subtype_val.comp (continuous_apply x)))
  · exact continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) a).comp
      (continuous_subtype_val.comp (continuous_apply x)))

private lemma torusSpinLaw_map_rotate {d n L : ℕ} [NeZero L] [NeZero n]
    (β : ℝ) (R : Vec n ≃ₗᵢ[ℝ] Vec n) :
    (torusSpinLaw d n L β).map (fun (σ : TorusSite d L → Spin n) x => rotateSpin R (σ x)) =
      torusSpinLaw d n L β := by
  unfold torusSpinLaw
  refine tilted_map_eq_self (continuous_torusEnergy β).measurable ?_ ?_
  · exact measurePreserving_pi _ _ (fun _ => ⟨measurable_rotateSpin R, uniformSpin_map_rotateSpin R⟩)
  · intro σ
    unfold torusEnergy
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    refine Sym2.ind (fun x y => ?_) e
    exact spinDot_rotateSpin R (σ x) (σ y)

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

/-! ### Torus-to-box partition function comparison and variational slope bound -/

private def torusZ (d n L : ℕ) [NeZero L] (β h : ℝ) (u : Spin n) : ℝ :=
  ∫ σ, Real.exp (torusEnergy β σ + h * ∑ x : TorusSite d L, spinDot u (σ x))
    ∂(Measure.pi (fun _ : TorusSite d L => uniformSpin n))

private def embedTorus {d : ℕ} (m : ℕ) (q : TorusSite d (2 * m)) : Site d :=
  fun i => ((q i).val : ℤ) - (m : ℤ)

private lemma embedTorus_mem_box {d m : ℕ} [NeZero (2 * m)] (q : TorusSite d (2 * m)) :
    embedTorus m q ∈ box (d := d) m := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, embedTorus]
  intro i
  have hlt := ZMod.val_lt (q i)
  omega

private lemma embedTorus_injective {d m : ℕ} [NeZero (2 * m)] :
    Function.Injective (embedTorus (d := d) m) := by
  intro q₁ q₂ h
  ext i
  have hi := congrArg (fun x : Site d => x i) h
  dsimp [embedTorus] at hi
  apply ZMod.val_injective (2 * m)
  omega

private def projTorus {d n m : ℕ} [NeZero (2 * m)]
    (σ : ↥(box (d := d) m) → Spin n) : TorusSite d (2 * m) → Spin n :=
  fun q => σ ⟨embedTorus m q, embedTorus_mem_box q⟩

private lemma projTorus_measurePreserving {d n m : ℕ} [NeZero n] [NeZero (2 * m)] :
    MeasurePreserving (projTorus (d := d) (n := n) (m := m))
      (refMeasure (box (d := d) m) n)
      (Measure.pi (fun _ : TorusSite d (2 * m) => uniformSpin n)) := by
  let Λ := box (d := d) m
  let Λ₀ : Finset (Site d) := (Finset.univ : Finset (TorusSite d (2 * m))).image (embedTorus m)
  let toSub : TorusSite d (2 * m) → { v : ↥Λ // v.1 ∈ Λ₀ } :=
    fun q => ⟨⟨embedTorus m q, embedTorus_mem_box q⟩,
      Finset.mem_image_of_mem _ (Finset.mem_univ q)⟩
  have hbij : Function.Bijective toSub := by
    refine ⟨fun q₁ q₂ h => ?_, fun ⟨⟨x, hx⟩, hx₀⟩ => ?_⟩
    · exact embedTorus_injective (congrArg (fun w => w.1.1) h)
    · rcases Finset.mem_image.mp hx₀ with ⟨q, -, rfl⟩
      exact ⟨q, rfl⟩
  let e_sub : TorusSite d (2 * m) ≃ { v : ↥Λ // v.1 ∈ Λ₀ } := Equiv.ofBijective toSub hbij
  have he_apply : ∀ q : TorusSite d (2 * m),
      (e_sub q).1 = ⟨embedTorus m q, embedTorus_mem_box q⟩ := fun _ => rfl
  have mp1 := measurePreserving_piEquivPiSubtypeProd
    (fun _ : ↥Λ => uniformSpin n) (fun v : ↥Λ => v.1 ∈ Λ₀)
  have mp2 : MeasurePreserving
      (Prod.fst : ({ v : ↥Λ // v.1 ∈ Λ₀ } → Spin n) × ({ v : ↥Λ // ¬v.1 ∈ Λ₀ } → Spin n) →
        ({ v : ↥Λ // v.1 ∈ Λ₀ } → Spin n))
      ((Measure.pi fun _ : { v : ↥Λ // v.1 ∈ Λ₀ } => uniformSpin n).prod
        (Measure.pi fun _ : { v : ↥Λ // ¬v.1 ∈ Λ₀ } => uniformSpin n))
      (Measure.pi fun _ : { v : ↥Λ // v.1 ∈ Λ₀ } => uniformSpin n) :=
    ⟨measurable_fst, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  have mp3 := measurePreserving_piCongrLeft
    (fun _ : TorusSite d (2 * m) => uniformSpin n) e_sub.symm
  have hcomp := mp3.comp (mp2.comp mp1)
  have hfun : ((MeasurableEquiv.piCongrLeft (fun _ : TorusSite d (2 * m) => Spin n) e_sub.symm) ∘
      Prod.fst ∘
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ↥Λ => Spin n) (fun v : ↥Λ => v.1 ∈ Λ₀))) =
      projTorus (d := d) (n := n) (m := m) := by
    funext σ q
    dsimp [Function.comp]
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, cast_eq,
      Equiv.symm_symm]
    change σ (e_sub q).1 = σ ⟨embedTorus m q, embedTorus_mem_box q⟩
    rw [he_apply]
  rwa [hfun] at hcomp

private lemma card_box_eq {d : ℕ} (R : ℕ) :
    (box (d := d) R).card = (2 * R + 1) ^ d := by
  unfold box
  rw [Fintype.card_piFinset]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  omega

set_option maxHeartbeats 600000 in
private lemma log_freePartition_sub_log_torusZ_le {d n m : ℕ} [NeZero n] (hm2 : 2 ≤ m)
    {β : ℝ} (hβ0 : 0 ≤ β) (h : ℝ) (u : Spin n) :
    haveI : NeZero (2 * m) := ⟨by omega⟩
    |Real.log (freePartition d n β h u m) - Real.log (torusZ d n (2 * m) β h u)| ≤
      (4 * (d : ℝ) * β + |h|) *
        (((box (d := d) m).card : ℝ) - ((box (d := d) (m - 2)).card : ℝ)) := by
  haveI : NeZero (2 * m) := ⟨by omega⟩
  let Λ := box (d := d) m
  let Λ_in := box (d := d) (m - 2)
  let Λ₀ : Finset (Site d) := (Finset.univ : Finset (TorusSite d (2 * m))).image (embedTorus m)
  have hsub_in : Λ_in ⊆ Λ₀ := by
    intro x hx
    simp only [Λ_in, box, Fintype.mem_piFinset, Finset.mem_Icc] at hx
    rw [Finset.mem_image]
    let q : TorusSite d (2 * m) := fun i => (((x i + (m : ℤ)).toNat : ℕ) : ZMod (2 * m))
    refine ⟨q, Finset.mem_univ q, ?_⟩
    ext i
    have hi := hx i
    have hnn : 0 ≤ x i + (m : ℤ) := by omega
    have hlt : (x i + (m : ℤ)).toNat < 2 * m := by omega
    dsimp [embedTorus, q]
    rw [ZMod.val_natCast_of_lt hlt]
    omega
  have hsub_0 : Λ₀ ⊆ Λ := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨q, -, rfl⟩
    exact embedTorus_mem_box q
  let D : ℕ := Λ.card - Λ_in.card
  have hcard_diff : (D : ℝ) = (Λ.card : ℝ) - (Λ_in.card : ℝ) := by
    dsimp [D]
    rw [Nat.cast_sub (Finset.card_le_card (hsub_in.trans hsub_0))]
  have hcard_sdiff0 : (Λ \ Λ₀).card ≤ D := by
    dsimp [D]
    rw [← Finset.card_sdiff_of_subset (hsub_in.trans hsub_0)]
    exact Finset.card_le_card (Finset.sdiff_subset_sdiff Finset.Subset.rfl hsub_in)
  let err : ℝ := (4 * (d : ℝ) * β + |h|) * (D : ℝ)
  have herr_bound : ∀ σ : ↥Λ → Spin n,
      |freeHamiltonian β h u Λ σ -
          (torusEnergy β (projTorus σ) +
            h * ∑ q : TorusSite d (2 * m), spinDot u (projTorus σ q))| ≤ err := by
    intro σ
    -- Field difference
    have hfield_diff :
        |h * ∑ v : ↥Λ, spinDot u (σ v) -
            h * ∑ q : TorusSite d (2 * m), spinDot u (projTorus σ q)| ≤ |h| * (D : ℝ) := by
      have hsum1 : ∑ v : ↥Λ, spinDot u (σ v) =
          ∑ x ∈ Λ, (if hx : x ∈ Λ then spinDot u (σ ⟨x, hx⟩) else 0) := by
        rw [← Finset.sum_attach Λ]
        refine Finset.sum_congr rfl fun v _ => by simp [v.2]
      have hsum2 : ∑ q : TorusSite d (2 * m), spinDot u (projTorus σ q) =
          ∑ x ∈ Λ₀, (if hx : x ∈ Λ then spinDot u (σ ⟨x, hx⟩) else 0) := by
        dsimp [Λ₀]
        rw [Finset.sum_image (fun _ _ _ _ heq => embedTorus_injective heq)]
        refine Finset.sum_congr rfl fun q _ => by simp [Λ, projTorus, embedTorus_mem_box q]
      rw [← mul_sub, hsum1, hsum2, ← Finset.sum_sdiff hsub_0, add_sub_cancel_right, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg h)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        ∑ x ∈ Λ \ Λ₀, |if hx : x ∈ Λ then spinDot u (σ ⟨x, hx⟩) else 0|
            ≤ ∑ _x ∈ Λ \ Λ₀, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
              split_ifs with hx
              · exact abs_spinDot_le_one u (σ ⟨x, hx⟩)
              · simp
        _ = ((Λ \ Λ₀).card : ℝ) := by simp
        _ ≤ (D : ℝ) := by exact_mod_cast hcard_sdiff0
    -- Edge difference
    let isGoodT : Sym2 (TorusSite d (2 * m)) → Prop :=
      Sym2.lift ⟨fun q₁ q₂ => embedTorus m q₂ ∈ nnNeighbors (embedTorus m q₁),
        fun _ _ => propext mem_nnNeighbors_symm⟩
    let E_T_good := (torusEdges d (2 * m)).filter isGoodT
    let E_T_bad := (torusEdges d (2 * m)).filter (fun e => ¬isGoodT e)
    let E_B_good := (internalEdges Λ).filter (fun e => ∀ x ∈ e, x ∈ Λ₀)
    let E_B_bad := (internalEdges Λ).filter (fun e => ¬∀ x ∈ e, x ∈ Λ₀)
    have hmap_inj : Function.Injective (Sym2.map (embedTorus (d := d) m)) :=
      Sym2.map.injective embedTorus_injective
    have hmap_good : E_T_good.image (Sym2.map (embedTorus m)) = E_B_good := by
      ext e'
      simp only [E_T_good, E_B_good, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨e, ⟨_, hgood⟩, rfl⟩
        refine Sym2.ind (fun q₁ q₂ hnn => ?_) e hgood
        dsimp [isGoodT] at hnn
        refine ⟨?_, ?_⟩
        · simp only [internalEdges, touchingEdges, Finset.mem_filter, Finset.mem_biUnion,
            Finset.mem_image]
          refine ⟨⟨embedTorus m q₁, embedTorus_mem_box q₁, embedTorus m q₂, hnn, rfl⟩, ?_⟩
          intro z hz
          rw [Sym2.map_mk, Sym2.mem_iff] at hz
          rcases hz with rfl | rfl <;> exact embedTorus_mem_box _
        · intro z hz
          rw [Sym2.map_mk, Sym2.mem_iff] at hz
          rcases hz with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · rintro ⟨he_int, hall0⟩
        simp only [internalEdges, touchingEdges, Finset.mem_filter, Finset.mem_biUnion,
          Finset.mem_image] at he_int
        rcases he_int with ⟨⟨x₁, _, x₂, hnn, rfl⟩, _⟩
        have hx₁0 : x₁ ∈ Λ₀ := hall0 x₁ (by simp)
        have hx₂0 : x₂ ∈ Λ₀ := hall0 x₂ (by simp)
        rcases Finset.mem_image.mp hx₁0 with ⟨q₁, -, rfl⟩
        rcases Finset.mem_image.mp hx₂0 with ⟨q₂, -, rfl⟩
        refine ⟨s(q₁, q₂), ⟨?_, hnn⟩, rfl⟩
        simp only [torusEdges, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
        refine ⟨q₁, q₂, ?_, rfl⟩
        simp only [nnNeighbors, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton] at hnn
        simp only [torusNeighbors, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        have hcast_emb : ∀ (q : TorusSite d (2 * m)) (j : Fin d),
            ((embedTorus m q j : ℤ) : ZMod (2 * m)) = q j - (m : ZMod (2 * m)) := by
          intro q j
          simp [embedTorus, ZMod.natCast_zmod_val]
        rcases hnn with ⟨i₀, hplus | hminus⟩
        · refine ⟨i₀, Or.inl ?_⟩
          ext j
          have hj := congrArg (fun z : Site d => ((z j : ℤ) : ZMod (2 * m))) hplus
          simp only [Pi.add_apply, Int.cast_add, hcast_emb] at hj
          have hstep : ((unitStep i₀ j : ℤ) : ZMod (2 * m)) =
              torusUnitStep (L := 2 * m) i₀ j := by
            dsimp [unitStep, torusUnitStep]; split_ifs <;> simp
          rw [hstep] at hj
          calc q₂ j = (q₂ j - (m : ZMod (2 * m))) + (m : ZMod (2 * m)) := (sub_add_cancel _ _).symm
            _ = (q₁ j - (m : ZMod (2 * m)) + torusUnitStep (L := 2 * m) i₀ j) + (m : ZMod (2 * m)) := by rw [hj]
            _ = (q₁ + torusUnitStep (L := 2 * m) i₀) j := by simp only [Pi.add_apply]; abel
        · refine ⟨i₀, Or.inr ?_⟩
          ext j
          have hj := congrArg (fun z : Site d => ((z j : ℤ) : ZMod (2 * m))) hminus
          simp only [Pi.sub_apply, Int.cast_sub, hcast_emb] at hj
          have hstep : ((unitStep i₀ j : ℤ) : ZMod (2 * m)) =
              torusUnitStep (L := 2 * m) i₀ j := by
            dsimp [unitStep, torusUnitStep]; split_ifs <;> simp
          rw [hstep] at hj
          calc q₂ j = (q₂ j - (m : ZMod (2 * m))) + (m : ZMod (2 * m)) := (sub_add_cancel _ _).symm
            _ = (q₁ j - (m : ZMod (2 * m)) - torusUnitStep (L := 2 * m) i₀ j) + (m : ZMod (2 * m)) := by rw [hj]
            _ = (q₁ - torusUnitStep (L := 2 * m) i₀) j := by simp only [Pi.sub_apply]; abel
    have hgood_sum_eq :
        ∑ e ∈ E_B_good, Sym2.lift ⟨freeEdgeDot Λ σ, freeEdgeDot_symm Λ σ⟩ e =
          ∑ e ∈ E_T_good,
            Sym2.lift ⟨fun x y => spinDot (projTorus σ x) (projTorus σ y),
              fun _ _ => spinDot_symm _ _⟩ e := by
      rw [← hmap_good, Finset.sum_image (fun _ _ _ _ h => hmap_inj h)]
      refine Finset.sum_congr rfl fun e _ => ?_
      refine Sym2.ind (fun q₁ q₂ => ?_) e
      simp [Λ, freeEdgeDot, projTorus, embedTorus_mem_box q₁, embedTorus_mem_box q₂]
    -- Bound E_T_bad.card
    have hcard_T_bad : E_T_bad.card ≤ 2 * d * D := by
      let badQ := (Finset.univ : Finset (TorusSite d (2 * m))).filter
        (fun q => embedTorus m q ∉ Λ_in)
      have hsub_bad : E_T_bad ⊆
          badQ.biUnion (fun q => (torusNeighbors q).image (fun q' => s(q, q'))) := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heT, hnot_good⟩
        simp only [torusEdges, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_image] at heT
        rcases heT with ⟨q₁, q₂, hq₂_nn, rfl⟩
        dsimp [isGoodT] at hnot_good
        have hq₁_out : embedTorus m q₁ ∉ Λ_in := by
          intro hq₁_in
          apply hnot_good
          simp only [Λ_in, box, Fintype.mem_piFinset, Finset.mem_Icc, embedTorus] at hq₁_in
          simp only [torusNeighbors, Finset.mem_biUnion, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton] at hq₂_nn
          simp only [nnNeighbors, Finset.mem_biUnion, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton]
          rcases hq₂_nn with ⟨i₀, rfl | rfl⟩
          · refine ⟨i₀, Or.inl ?_⟩
            have hi₀_bounds := hq₁_in i₀
            have hval_lt : (q₁ i₀).val + 1 < 2 * m := by omega
            ext j
            dsimp [embedTorus, torusUnitStep, unitStep]
            by_cases hj : j = i₀
            · subst hj
              simp only [↓reduceIte]
              have hadd_val : (q₁ j + 1).val = (q₁ j).val + 1 := by
                have hc : (((q₁ j).val + 1 : ℕ) : ZMod (2 * m)) = q₁ j + 1 := by
                  rw [Nat.cast_add, ZMod.natCast_val, ZMod.cast_id, Nat.cast_one]
                rw [← hc, ZMod.val_natCast_of_lt hval_lt]
              rw [hadd_val]
              omega
            · simp [hj]
          · refine ⟨i₀, Or.inr ?_⟩
            have hi₀_bounds := hq₁_in i₀
            have hval_pos : 1 ≤ (q₁ i₀).val := by omega
            have hlt_sub : (q₁ i₀).val - 1 < 2 * m := by
              have := ZMod.val_lt (q₁ i₀); omega
            ext j
            dsimp [embedTorus, torusUnitStep, unitStep]
            by_cases hj : j = i₀
            · subst hj
              simp only [↓reduceIte]
              have hsub_val : (q₁ j - 1).val = (q₁ j).val - 1 := by
                have hc : (((q₁ j).val - 1 : ℕ) : ZMod (2 * m)) = q₁ j - 1 := by
                  have h1 : ((q₁ j).val - 1) + 1 = (q₁ j).val := by omega
                  have hc1 : ((((q₁ j).val - 1) + 1 : ℕ) : ZMod (2 * m)) = q₁ j := by
                    rw [h1, ZMod.natCast_val, ZMod.cast_id]
                  rw [Nat.cast_add, Nat.cast_one] at hc1
                  calc (((q₁ j).val - 1 : ℕ) : ZMod (2 * m))
                      = ((((q₁ j).val - 1 : ℕ) : ZMod (2 * m)) + 1) - 1 := by abel
                    _ = q₁ j - 1 := by rw [hc1]
                rw [← hc, ZMod.val_natCast_of_lt hlt_sub]
              rw [hsub_val]
              omega
            · simp [hj]
        refine Finset.mem_biUnion.mpr ⟨q₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq₁_out⟩, ?_⟩
        exact Finset.mem_image_of_mem _ hq₂_nn
      have hbadQ_card : badQ.card ≤ D := by
        have himg_sub : badQ.image (embedTorus m) ⊆ Λ \ Λ_in := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
          exact Finset.mem_sdiff.mpr ⟨embedTorus_mem_box q, (Finset.mem_filter.mp hq).2⟩
        rw [← Finset.card_image_of_injective badQ embedTorus_injective]
        calc (badQ.image (embedTorus m)).card
            ≤ (Λ \ Λ_in).card := Finset.card_le_card himg_sub
          _ = D := Finset.card_sdiff_of_subset (hsub_in.trans hsub_0)
      have htn_card : ∀ q : TorusSite d (2 * m), (torusNeighbors q).card ≤ 2 * d := by
        intro q
        unfold torusNeighbors
        calc
          ((Finset.univ : Finset (Fin d)).biUnion _).card
              ≤ ∑ _i : Fin d, 2 :=
                Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_le_two)
          _ = 2 * d := by simp [mul_comm]
      calc E_T_bad.card
          ≤ (badQ.biUnion (fun q => (torusNeighbors q).image (fun q' => s(q, q')))).card :=
            Finset.card_le_card hsub_bad
        _ ≤ ∑ q ∈ badQ, ((torusNeighbors q).image (fun q' => s(q, q'))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _q ∈ badQ, (2 * d) :=
            Finset.sum_le_sum fun q _ => Finset.card_image_le.trans (htn_card q)
        _ = 2 * d * badQ.card := by simp [mul_comm]
        _ ≤ 2 * d * D := Nat.mul_le_mul_left (2 * d) hbadQ_card
    -- Bound E_B_bad.card
    have hcard_B_bad : E_B_bad.card ≤ 2 * d * D := by
      have hsub_bad : E_B_bad ⊆
          (Λ \ Λ₀).biUnion (fun x => (nnNeighbors x).image (fun y => s(x, y))) := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨he_int, hnot_all⟩
        push_neg at hnot_all
        rcases hnot_all with ⟨z, hze, hz_not0⟩
        simp only [internalEdges, touchingEdges, Finset.mem_filter, Finset.mem_biUnion,
          Finset.mem_image] at he_int
        rcases he_int with ⟨⟨x₁, hx₁, x₂, hnn, rfl⟩, hallΛ⟩
        have hzΛ : z ∈ Λ := hallΛ z hze
        rw [Sym2.mem_iff] at hze
        rcases hze with rfl | rfl
        · exact Finset.mem_biUnion.mpr
            ⟨z, Finset.mem_sdiff.mpr ⟨hzΛ, hz_not0⟩, Finset.mem_image_of_mem _ hnn⟩
        · refine Finset.mem_biUnion.mpr ⟨z, Finset.mem_sdiff.mpr ⟨hzΛ, hz_not0⟩, ?_⟩
          rw [Sym2.eq_swap]
          exact Finset.mem_image_of_mem _ (mem_nnNeighbors_symm.mp hnn)
      calc E_B_bad.card
          ≤ ((Λ \ Λ₀).biUnion (fun x => (nnNeighbors x).image (fun y => s(x, y)))).card :=
            Finset.card_le_card hsub_bad
        _ ≤ ∑ x ∈ Λ \ Λ₀, ((nnNeighbors x).image (fun y => s(x, y))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ Λ \ Λ₀, (2 * d) :=
            Finset.sum_le_sum fun x _ => Finset.card_image_le.trans (card_nnNeighbors_le x)
        _ = 2 * d * (Λ \ Λ₀).card := by simp [mul_comm]
        _ ≤ 2 * d * D := Nat.mul_le_mul_left (2 * d) hcard_sdiff0
    have hedge_diff :
        |β * ∑ e ∈ internalEdges Λ, Sym2.lift ⟨freeEdgeDot Λ σ, freeEdgeDot_symm Λ σ⟩ e -
            torusEnergy β (projTorus σ)| ≤ 4 * (d : ℝ) * β * (D : ℝ) := by
      unfold torusEnergy
      rw [← mul_sub,
        ← Finset.sum_filter_add_sum_filter_not (internalEdges Λ) (fun e => ∀ x ∈ e, x ∈ Λ₀),
        ← Finset.sum_filter_add_sum_filter_not (torusEdges d (2 * m)) isGoodT]
      change |β * ((∑ e ∈ E_B_good, _) + (∑ e ∈ E_B_bad, _) -
          ((∑ e ∈ E_T_good, _) + (∑ e ∈ E_T_bad, _)))| ≤ _
      rw [hgood_sum_eq]
      have hcancel : ∀ a b c : ℝ, (a + b) - (a + c) = b - c := fun _ _ _ => by ring
      rw [hcancel, abs_mul, abs_of_nonneg hβ0]
      have hb1 : |∑ e ∈ E_B_bad, Sym2.lift ⟨freeEdgeDot Λ σ, freeEdgeDot_symm Λ σ⟩ e| ≤
          2 * (d : ℝ) * (D : ℝ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc
          ∑ e ∈ E_B_bad, |Sym2.lift ⟨freeEdgeDot Λ σ, freeEdgeDot_symm Λ σ⟩ e|
              ≤ ∑ _e ∈ E_B_bad, (1 : ℝ) := Finset.sum_le_sum fun e _ => by
                refine Sym2.ind (fun x y => ?_) e
                dsimp [freeEdgeDot]
                split_ifs
                · exact abs_spinDot_le_one _ _
                · simp
                · simp
          _ = (E_B_bad.card : ℝ) := by simp
          _ ≤ 2 * (d : ℝ) * (D : ℝ) := by exact_mod_cast hcard_B_bad
      have hb2 : |∑ e ∈ E_T_bad,
          Sym2.lift ⟨fun x y => spinDot (projTorus σ x) (projTorus σ y),
            fun _ _ => spinDot_symm _ _⟩ e| ≤ 2 * (d : ℝ) * (D : ℝ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc
          ∑ e ∈ E_T_bad,
              |Sym2.lift ⟨fun x y => spinDot (projTorus σ x) (projTorus σ y),
                fun _ _ => spinDot_symm _ _⟩ e|
              ≤ ∑ _e ∈ E_T_bad, (1 : ℝ) := Finset.sum_le_sum fun e _ => by
                refine Sym2.ind (fun x y => ?_) e
                exact abs_spinDot_le_one _ _
          _ = (E_T_bad.card : ℝ) := by simp
          _ ≤ 2 * (d : ℝ) * (D : ℝ) := by exact_mod_cast hcard_T_bad
      have htri : |(∑ e ∈ E_B_bad, Sym2.lift ⟨freeEdgeDot Λ σ, freeEdgeDot_symm Λ σ⟩ e) -
          (∑ e ∈ E_T_bad,
            Sym2.lift ⟨fun x y => spinDot (projTorus σ x) (projTorus σ y),
              fun _ _ => spinDot_symm _ _⟩ e)| ≤
          4 * (d : ℝ) * (D : ℝ) := by
        linarith [abs_sub (∑ e ∈ E_B_bad, Sym2.lift ⟨freeEdgeDot Λ σ, freeEdgeDot_symm Λ σ⟩ e)
          (∑ e ∈ E_T_bad,
            Sym2.lift ⟨fun x y => spinDot (projTorus σ x) (projTorus σ y),
              fun _ _ => spinDot_symm _ _⟩ e),
          hb1, hb2]
      nlinarith
    unfold freeHamiltonian
    have hsplit :
        (β * ∑ e ∈ internalEdges Λ, Sym2.lift ⟨freeEdgeDot Λ σ, freeEdgeDot_symm Λ σ⟩ e +
          h * ∑ x : ↥Λ, spinDot u (σ x)) -
          (torusEnergy β (projTorus σ) +
            h * ∑ q : TorusSite d (2 * m), spinDot u (projTorus σ q)) =
        (β * ∑ e ∈ internalEdges Λ, Sym2.lift ⟨freeEdgeDot Λ σ, freeEdgeDot_symm Λ σ⟩ e -
          torusEnergy β (projTorus σ)) +
        (h * ∑ x : ↥Λ, spinDot u (σ x) -
          h * ∑ q : TorusSite d (2 * m), spinDot u (projTorus σ q)) := by ring
    rw [hsplit]
    calc |(β * ∑ e ∈ internalEdges Λ, Sym2.lift ⟨freeEdgeDot Λ σ, freeEdgeDot_symm Λ σ⟩ e -
            torusEnergy β (projTorus σ)) +
          (h * ∑ x : ↥Λ, spinDot u (σ x) -
            h * ∑ q : TorusSite d (2 * m), spinDot u (projTorus σ q))|
        ≤ |β * ∑ e ∈ internalEdges Λ, Sym2.lift ⟨freeEdgeDot Λ σ, freeEdgeDot_symm Λ σ⟩ e -
            torusEnergy β (projTorus σ)| +
          |h * ∑ x : ↥Λ, spinDot u (σ x) -
            h * ∑ q : TorusSite d (2 * m), spinDot u (projTorus σ q)| := abs_add_le _ _
      _ ≤ 4 * (d : ℝ) * β * (D : ℝ) + |h| * (D : ℝ) := add_le_add hedge_diff hfield_diff
      _ = err := by dsimp [err]; ring
  -- Integrate exponential bounds
  have hcont_free : Continuous (fun σ : ↥Λ → Spin n => Real.exp (freeHamiltonian β h u Λ σ)) := by
    refine Real.continuous_exp.comp ?_
    unfold freeHamiltonian
    refine (continuous_const.mul (continuous_finset_sum _ fun e _ => ?_)).add
      (continuous_const.mul (continuous_finset_sum _ fun v _ =>
        continuous_spinDot.comp (continuous_const.prodMk (continuous_apply v))))
    refine Sym2.ind (fun x y => ?_) e
    dsimp [freeEdgeDot]
    split_ifs with hx hy
    · have hcx : Continuous (fun σ : ↥Λ → Spin n => σ ⟨x, hx⟩) :=
        continuous_apply (⟨x, hx⟩ : ↥Λ)
      have hcy : Continuous (fun σ : ↥Λ → Spin n => σ ⟨y, hy⟩) :=
        continuous_apply (⟨y, hy⟩ : ↥Λ)
      exact continuous_spinDot.comp (hcx.prodMk hcy)
    · exact continuous_const
    · exact continuous_const
  have hcont_torus : Continuous (fun τ : TorusSite d (2 * m) → Spin n =>
      Real.exp (torusEnergy β τ + h * ∑ q : TorusSite d (2 * m), spinDot u (τ q))) :=
    Real.continuous_exp.comp ((continuous_torusEnergy β).add
      (continuous_const.mul (continuous_finset_sum _ fun q _ =>
        continuous_spinDot.comp (continuous_const.prodMk (continuous_apply q)))))
  have hcont_proj : Continuous (projTorus (d := d) (n := n) (m := m)) :=
    continuous_pi fun q => continuous_apply (⟨embedTorus m q, embedTorus_mem_box q⟩ : ↥Λ)
  have hZ_torus_eq :
      torusZ d n (2 * m) β h u =
        ∫ σ : ↥Λ → Spin n,
          Real.exp (torusEnergy β (projTorus σ) +
            h * ∑ q : TorusSite d (2 * m), spinDot u (projTorus σ q)) ∂(refMeasure Λ n) := by
    unfold torusZ
    rw [← projTorus_measurePreserving.map_eq,
      integral_map projTorus_measurePreserving.measurable.aemeasurable
        hcont_torus.aestronglyMeasurable]
  have hZ_free_pos : 0 < freePartition d n β h u m :=
    integral_exp_pos (hcont_free.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hZ_torus_pos : 0 < torusZ d n (2 * m) β h u :=
    integral_exp_pos (hcont_torus.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hupper : freePartition d n β h u m ≤ Real.exp err * torusZ d n (2 * m) β h u := by
    unfold freePartition
    rw [hZ_torus_eq, ← integral_const_mul]
    refine integral_mono
      (hcont_free.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((continuous_const.mul (hcont_torus.comp hcont_proj)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) fun σ => ?_
    dsimp
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (herr_bound σ)).2])
  have hlower : Real.exp (-err) * torusZ d n (2 * m) β h u ≤ freePartition d n β h u m := by
    unfold freePartition
    rw [hZ_torus_eq, ← integral_const_mul]
    refine integral_mono
      ((continuous_const.mul (hcont_torus.comp hcont_proj)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (hcont_free.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) fun σ => ?_
    dsimp
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (herr_bound σ)).1])
  have hlog_up : Real.log (freePartition d n β h u m) ≤ err + Real.log (torusZ d n (2 * m) β h u) := by
    calc Real.log (freePartition d n β h u m)
        ≤ Real.log (Real.exp err * torusZ d n (2 * m) β h u) :=
          Real.log_le_log hZ_free_pos hupper
      _ = err + Real.log (torusZ d n (2 * m) β h u) := by
          rw [Real.log_mul (Real.exp_pos err).ne' hZ_torus_pos.ne', Real.log_exp]
  have hlog_low :
      -err + Real.log (torusZ d n (2 * m) β h u) ≤ Real.log (freePartition d n β h u m) := by
    calc -err + Real.log (torusZ d n (2 * m) β h u)
        = Real.log (Real.exp (-err) * torusZ d n (2 * m) β h u) := by
          rw [Real.log_mul (Real.exp_pos (-err)).ne' hZ_torus_pos.ne', Real.log_exp]
      _ ≤ Real.log (freePartition d n β h u m) :=
          Real.log_le_log (mul_pos (Real.exp_pos _) hZ_torus_pos) hlower
  rw [← hcard_diff, abs_le]
  constructor <;> linarith

private def torusZeroMode (d n : ℕ) [NeZero n] (β : ℝ) (k : ℕ) : ℝ :=
  haveI : NeZero (2 * (k + 2)) := ⟨by omega⟩
  (((2 * (k + 2) : ℝ) ^ d) ^ 2)⁻¹ *
    ∫ σ, torusFourierSq 0 σ ∂(torusSpinLaw d n (2 * (k + 2)) β)

private lemma torusZ_ratio_lb_of_zeroMode {d n L : ℕ} [NeZero n] [NeZero L]
    (β : ℝ) (u : Spin n) {c : ℝ} (hc_pos : 0 < c)
    (hM2 : c ≤ (((L : ℝ) ^ d) ^ 2)⁻¹ *
      ∫ σ, torusFourierSq 0 σ ∂(torusSpinLaw d n L β))
    {h : ℝ} (hh_pos : 0 < h) :
    ((c / (2 * (n : ℝ))) / 2) * Real.exp (h * ((L : ℝ) ^ d) * (c / (2 * (n : ℝ)))) ≤
      torusZ d n L β h u / torusZ d n L β 0 u := by
  let P := torusSpinLaw d n L β
  set N : ℝ := (L : ℝ) ^ d
  have hN_pos : 0 < N := pow_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)) d
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  let mVec (σ : TorusSite d L → Spin n) : Vec n :=
    N⁻¹ • ∑ x : TorusSite d L, (σ x : Vec n)
  have hmVec_cont : Continuous mVec :=
    Continuous.const_smul (continuous_finset_sum _ fun x _ =>
      continuous_subtype_val.comp (continuous_apply x)) N⁻¹
  have hmVec_le_one : ∀ σ, ‖mVec σ‖ ≤ 1 := by
    intro σ
    dsimp [mVec]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le)]
    calc N⁻¹ * ‖∑ x : TorusSite d L, (σ x : Vec n)‖
        ≤ N⁻¹ * ∑ x : TorusSite d L, ‖(σ x : Vec n)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hN_pos.le)
      _ = N⁻¹ * N := by
          simp_rw [mem_sphere_zero_iff_norm.mp (σ _).2]
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, card_torusSite]
      _ = 1 := inv_mul_cancel₀ hN_pos.ne'
  have hfour0_eq : ∀ σ, (N ^ 2)⁻¹ * torusFourierSq 0 σ = ‖mVec σ‖ ^ 2 := by
    intro σ
    unfold torusFourierSq
    have h0ang : ∀ j : Fin d, torusMomentumAngle (0 : TorusSite d L) j = 0 := fun _ => by
      simp [torusMomentumAngle]
    simp_rw [h0ang, zero_mul, Finset.sum_const_zero, Real.cos_zero, Real.sin_zero,
      one_mul, zero_mul, Finset.sum_const_zero, zero_pow two_ne_zero, add_zero]
    rw [EuclideanSpace.real_norm_sq_eq]
    dsimp [mVec]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
    ring
  have hnorm_lb : c ≤ ∫ σ, ‖mVec σ‖ ∂P := by
    calc c ≤ (N ^ 2)⁻¹ * ∫ σ, torusFourierSq 0 σ ∂P := hM2
      _ = ∫ σ, (N ^ 2)⁻¹ * torusFourierSq 0 σ ∂P := (integral_const_mul _ _).symm
      _ = ∫ σ, ‖mVec σ‖ ^ 2 ∂P := by simp_rw [hfour0_eq]
      _ ≤ ∫ σ, ‖mVec σ‖ ∂P := by
          refine integral_mono
            ((hmVec_cont.norm.pow 2).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            (hmVec_cont.norm.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)) fun σ => ?_
          have h0 := norm_nonneg (mVec σ)
          have h1 := hmVec_le_one σ
          nlinarith
  -- Relate ‖mVec σ‖ to |inner ℝ u.1 (mVec σ)| via O(n) symmetry
  have hcoord_eq : ∀ a : Fin n,
      ∫ σ, |(mVec σ) a| ∂P = ∫ σ, |inner ℝ u.1 (mVec σ)| ∂P := by
    intro a
    let ea : Spin n := ⟨EuclideanSpace.single a (1 : ℝ), by
      rw [mem_sphere_zero_iff_norm]
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
        (by rw [EuclideanSpace.real_norm_sq_eq]; simp [PiLp.single_apply])⟩
    obtain ⟨R, hRu⟩ := exists_ortho_map_spin u ea
    let rotCfg : (TorusSite d L → Spin n) → (TorusSite d L → Spin n) :=
      fun σ x => rotateSpin R.symm (σ x)
    have hmp : P.map rotCfg = P := torusSpinLaw_map_rotate β R.symm
    have hmeas_rot : AEMeasurable rotCfg P :=
      (continuous_pi fun x => (continuous_rotateSpin R.symm).comp (continuous_apply x)).aemeasurable
    have hcont_f : Continuous (fun σ : TorusSite d L → Spin n => |inner ℝ u.1 (mVec σ)|) :=
      (continuous_const.inner hmVec_cont).abs
    calc
      ∫ σ, |(mVec σ) a| ∂P
          = ∫ σ, |inner ℝ u.1 (mVec (rotCfg σ))| ∂P := by
            refine integral_congr_ae (ae_of_all _ fun σ => ?_)
            dsimp only
            have hm_rot : mVec (rotCfg σ) = R.symm (mVec σ) := by
              dsimp [mVec, rotCfg, rotateSpin]
              rw [map_smul, map_sum]
            have hinner_ea : inner ℝ ea.1 (mVec σ) = (mVec σ) a := by
              dsimp [ea]
              rw [PiLp.inner_apply]
              simp [PiLp.single_apply]
            rw [hm_rot, ← ortho_inner_map R u.1 (R.symm (mVec σ)), hRu, R.apply_symm_apply,
              hinner_ea]
      _ = ∫ τ, |inner ℝ u.1 (mVec τ)| ∂(P.map rotCfg) :=
            (integral_map hmeas_rot hcont_f.aestronglyMeasurable).symm
      _ = ∫ τ, |inner ℝ u.1 (mVec τ)| ∂P := by rw [hmp]
  let X (σ : TorusSite d L → Spin n) : ℝ := N⁻¹ * ∑ x : TorusSite d L, spinDot u (σ x)
  have hX_eq : ∀ σ, X σ = inner ℝ u.1 (mVec σ) := by
    intro σ
    dsimp [X, mVec, spinDot]
    rw [real_inner_smul_right, inner_sum]
  have hX_cont : Continuous X := by
    rw [funext hX_eq]
    exact continuous_const.inner hmVec_cont
  have hX_le_one : ∀ σ, |X σ| ≤ 1 := by
    intro σ
    rw [hX_eq σ]
    calc |inner ℝ u.1 (mVec σ)|
        ≤ ‖u.1‖ * ‖mVec σ‖ := abs_real_inner_le_norm u.1 (mVec σ)
      _ = 1 * ‖mVec σ‖ := by rw [mem_sphere_zero_iff_norm.mp u.2]
      _ ≤ 1 := by linarith [hmVec_le_one σ]
  have hX_lb : c / (n : ℝ) ≤ ∫ σ, |X σ| ∂P := by
    have hnorm_le_l1 : ∀ v : Vec n, ‖v‖ ≤ ∑ a : Fin n, |v a| := by
      intro v
      have hsq : ‖v‖ ^ 2 ≤ (∑ a : Fin n, |v a|) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        have h1 : ∑ a : Fin n, (v a) ^ 2 = ∑ a : Fin n, |v a| ^ 2 :=
          Finset.sum_congr rfl fun a _ => (sq_abs (v a)).symm
        rw [h1]
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun a _ => abs_nonneg (v a)
      have hsum_nn : 0 ≤ ∑ a : Fin n, |v a| := Finset.sum_nonneg fun a _ => abs_nonneg (v a)
      nlinarith [norm_nonneg v]
    have hsum_int :
        c ≤ (n : ℝ) * ∫ σ, |X σ| ∂P := by
      calc c ≤ ∫ σ, ‖mVec σ‖ ∂P := hnorm_lb
        _ ≤ ∫ σ, (∑ a : Fin n, |(mVec σ) a|) ∂P :=
            integral_mono
              (hmVec_cont.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
              ((continuous_finset_sum _ fun a _ =>
                ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) a).comp hmVec_cont).abs).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
              fun σ => hnorm_le_l1 (mVec σ)
        _ = ∑ a : Fin n, ∫ σ, |(mVec σ) a| ∂P :=
            integral_finset_sum _ fun a _ =>
              (((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) a).comp hmVec_cont).abs).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)
        _ = ∑ _a : Fin n, ∫ σ, |X σ| ∂P :=
            Finset.sum_congr rfl fun a _ => by rw [hcoord_eq a]; simp_rw [← hX_eq]
        _ = (n : ℝ) * ∫ σ, |X σ| ∂P := by simp
    rwa [div_le_iff₀ hn_pos, mul_comm]
  -- Reverse Markov and antipodal symmetry
  set δ : ℝ := c / (2 * (n : ℝ))
  have hδ_pos : 0 < δ := by positivity
  let A : Set (TorusSite d L → Spin n) := {σ | δ ≤ |X σ|}
  have hA_meas : MeasurableSet A := isClosed_le continuous_const hX_cont.abs |>.measurableSet
  have hPA_lb : δ ≤ (P A).toReal := by
    have hpt : ∀ σ, |X σ| ≤ δ + A.indicator (fun _ => (1 : ℝ)) σ := by
      intro σ
      by_cases hmem : σ ∈ A
      · simp only [hmem, Set.indicator_of_mem]
        linarith [hX_le_one σ, hδ_pos]
      · simp only [hmem, not_false_eq_true, Set.indicator_of_notMem, add_zero]
        have hlt : |X σ| < δ := not_le.mp hmem
        exact hlt.le
    have hint_ind : Integrable (A.indicator (fun _ => (1 : ℝ))) P :=
      (integrable_const (1 : ℝ)).indicator hA_meas
    have hint_bound : ∫ σ, |X σ| ∂P ≤ δ + (P A).toReal := by
      calc ∫ σ, |X σ| ∂P
          ≤ ∫ σ, (δ + A.indicator (fun _ => (1 : ℝ)) σ) ∂P :=
            integral_mono
              (hX_cont.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
              ((integrable_const δ).add hint_ind) hpt
        _ = δ + (P A).toReal := by
            rw [integral_add (integrable_const δ) hint_ind, integral_const,
              integral_indicator_const _ hA_meas]
            simp [measureReal_def]
    have h2δ : 2 * δ = c / (n : ℝ) := by dsimp [δ]; ring
    linarith
  -- Antipodal symmetry R = -id
  let Rneg : Vec n ≃ₗᵢ[ℝ] Vec n := LinearIsometryEquiv.neg ℝ
  let negCfg : (TorusSite d L → Spin n) → (TorusSite d L → Spin n) :=
    fun σ x => rotateSpin Rneg (σ x)
  have hP_neg : P.map negCfg = P := torusSpinLaw_map_rotate β Rneg
  have hmeas_neg : AEMeasurable negCfg P :=
    (continuous_pi fun x => (continuous_rotateSpin Rneg).comp (continuous_apply x)).aemeasurable
  let S (σ : TorusSite d L → Spin n) : ℝ := ∑ x : TorusSite d L, spinDot u (σ x)
  have hS_cont : Continuous S :=
    continuous_finset_sum _ fun x _ =>
      continuous_spinDot.comp (continuous_const.prodMk (continuous_apply x))
  have hS_neg : ∀ σ, S (negCfg σ) = -S σ := by
    intro σ
    dsimp [S, negCfg, rotateSpin, Rneg, spinDot]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => inner_neg_right u.1 (σ x).1
  have hS_eq_NX : ∀ σ, S σ = N * X σ := by
    intro σ
    dsimp [X, S]
    rw [← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul]
  have hint_neg :
      ∫ σ, Real.exp (h * S σ) ∂P = ∫ σ, Real.exp (-h * S σ) ∂P := by
    calc ∫ σ, Real.exp (h * S σ) ∂P
        = ∫ τ, Real.exp (h * S τ) ∂(P.map negCfg) := by rw [hP_neg]
      _ = ∫ σ, Real.exp (h * S (negCfg σ)) ∂P :=
          integral_map hmeas_neg (Real.continuous_exp.comp (continuous_const.mul hS_cont)).aestronglyMeasurable
      _ = ∫ σ, Real.exp (-h * S σ) ∂P := by
          refine integral_congr_ae (ae_of_all _ fun σ => ?_)
          dsimp only
          rw [hS_neg σ]
          ring_nf
  have hexp_cosh_lb :
      (δ / 2) * Real.exp (h * N * δ) ≤ ∫ σ, Real.exp (h * S σ) ∂P := by
    have hhalf_sum :
        ∫ σ, Real.exp (h * S σ) ∂P =
          ∫ σ, ((Real.exp (h * S σ) + Real.exp (-h * S σ)) / 2) ∂P := by
      have h1 : Integrable (fun σ => Real.exp (h * S σ)) P :=
        (Real.continuous_exp.comp (continuous_const.mul hS_cont)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have h2 : Integrable (fun σ => Real.exp (-h * S σ)) P :=
        (Real.continuous_exp.comp (continuous_const.mul hS_cont)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      simp_rw [div_eq_mul_inv]
      rw [integral_mul_const, integral_add h1 h2, ← hint_neg]
      ring
    rw [hhalf_sum]
    have hpt : ∀ σ,
        A.indicator (fun _ => (1 / 2 : ℝ) * Real.exp (h * N * δ)) σ ≤
          (Real.exp (h * S σ) + Real.exp (-h * S σ)) / 2 := by
      intro σ
      by_cases hmem : σ ∈ A
      · simp only [hmem, Set.indicator_of_mem]
        have habs_eq : Real.exp (h * S σ) + Real.exp (-h * S σ) =
            Real.exp (h * N * |X σ|) + Real.exp (-(h * N * |X σ|)) := by
          rw [hS_eq_NX σ]
          rcases le_total 0 (X σ) with hx0 | hx0
          · rw [abs_of_nonneg hx0]; ring_nf
          · rw [abs_of_nonpos hx0]; ring_nf
        rw [habs_eq]
        have hexp_mono : Real.exp (h * N * δ) ≤ Real.exp (h * N * |X σ|) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmem (by positivity))
        have hpos2 : 0 ≤ Real.exp (-(h * N * |X σ|)) := (Real.exp_pos _).le
        linarith
      · simp only [hmem, not_false_eq_true, Set.indicator_of_notMem]
        positivity
    calc (δ / 2) * Real.exp (h * N * δ)
        = (1 / 2 : ℝ) * Real.exp (h * N * δ) * δ := by ring
      _ ≤ (1 / 2 : ℝ) * Real.exp (h * N * δ) * (P A).toReal :=
          mul_le_mul_of_nonneg_left hPA_lb (by positivity)
      _ = ∫ σ, A.indicator (fun _ => (1 / 2 : ℝ) * Real.exp (h * N * δ)) σ ∂P := by
          rw [integral_indicator_const _ hA_meas]
          simp only [measureReal_def, smul_eq_mul]
          ring
      _ ≤ ∫ σ, ((Real.exp (h * S σ) + Real.exp (-h * S σ)) / 2) ∂P :=
          integral_mono
            ((integrable_const _).indicator hA_meas)
            ((((Real.continuous_exp.comp (continuous_const.mul hS_cont)).add
              (Real.continuous_exp.comp (continuous_const.mul hS_cont)))).div_const 2
              |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            hpt
  have htilted_ratio :
      ∫ σ, Real.exp (h * S σ) ∂P = torusZ d n L β h u / torusZ d n L β 0 u := by
    dsimp [P, torusSpinLaw, torusZ, S]
    rw [integral_exp_tilted]
    simp [Pi.add_apply]
  rwa [← htilted_ratio]

private lemma tendsto_box_boundary_ratio (d : ℕ) :
    Tendsto (fun m : ℕ =>
      (((box (d := d) m).card : ℝ) - ((box (d := d) (m - 2)).card : ℝ)) /
        ((box (d := d) m).card : ℝ)) atTop (nhds 0) := by
  have h1d : Tendsto (fun m : ℕ => (2 * (m : ℝ) - 3) / (2 * (m : ℝ) + 1)) atTop (nhds 1) := by
    have hinv : Tendsto (fun m : ℕ => 4 / (2 * (m : ℝ) + 1)) atTop (nhds 0) := by
      have hlin : Tendsto (fun m : ℕ => (2 : ℝ) * (m : ℝ) + 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds
      simpa using tendsto_const_nhds.div_atTop hlin
    have heq : (fun m : ℕ => (2 * (m : ℝ) - 3) / (2 * (m : ℝ) + 1)) =
        fun m : ℕ => 1 - 4 / (2 * (m : ℝ) + 1) := by
      ext m
      have hpos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
      field_simp [hpos.ne']
      ring
    rw [heq]
    simpa using tendsto_const_nhds.sub hinv
  have hpow : Tendsto (fun m : ℕ => (1 : ℝ) - ((2 * (m : ℝ) - 3) / (2 * (m : ℝ) + 1)) ^ d)
      atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (h1d.pow d)
  refine hpow.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with (m : ℕ) hm
  simp only [card_box_eq]
  have hm_sub : ((2 * (m - 2) + 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 3 := by
    have hnat : 2 * (m - 2) + 1 + 3 = 2 * m := by omega
    have hcast : ((2 * (m - 2) + 1 + 3 : ℕ) : ℝ) = ((2 * m : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast ⊢
    linarith
  have hpos : (0 : ℝ) < (2 * (m : ℝ) + 1) ^ d := pow_pos (by positivity) d
  rw [Nat.cast_pow, Nat.cast_pow, hm_sub]
  push_cast
  rw [div_pow, sub_div, div_self hpos.ne']

private lemma tendsto_torus_box_ratio (d : ℕ) :
    Tendsto (fun m : ℕ => ((2 * (m : ℝ)) ^ d) / ((box (d := d) m).card : ℝ))
      atTop (nhds 1) := by
  have h1d : Tendsto (fun m : ℕ => (2 * (m : ℝ)) / (2 * (m : ℝ) + 1)) atTop (nhds 1) := by
    have hinv : Tendsto (fun m : ℕ => 1 / (2 * (m : ℝ) + 1)) atTop (nhds 0) := by
      have hlin : Tendsto (fun m : ℕ => (2 : ℝ) * (m : ℝ) + 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hlin
    have heq : (fun m : ℕ => (2 * (m : ℝ)) / (2 * (m : ℝ) + 1)) =
        fun m : ℕ => 1 - 1 / (2 * (m : ℝ) + 1) := by
      ext m
      have hpos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
      field_simp [hpos.ne']
      ring
    rw [heq]
    simpa using tendsto_const_nhds.sub hinv
  have hpow : Tendsto (fun m : ℕ => ((2 * (m : ℝ)) / (2 * (m : ℝ) + 1)) ^ d)
      atTop (nhds 1) := by
    simpa using h1d.pow d
  refine hpow.congr' (Eventually.of_forall fun m => ?_)
  simp only [card_box_eq]
  push_cast
  rw [div_pow]

private lemma torus_zeroMode_le_spontaneousMag (d n : ℕ) [NeZero d] [NeZero n]
    {β : ℝ} (hβ0 : 0 ≤ β) (u : Spin n) {c : ℝ} (hc_pos : 0 < c)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hM2 : ∀ j : ℕ, c ≤ torusZeroMode d n β (φ j)) :
    c / (2 * (n : ℝ)) ≤ spontaneousMag d n β u := by
  set δ : ℝ := c / (2 * (n : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hδ_pos : 0 < δ := by positivity
  have h_pressure_lb : ∀ h : ℝ, 0 < h →
      h * δ ≤ pressure d n β h u - pressure d n β 0 u := by
    intro h hh_pos
    let ms : ℕ → ℕ := fun j => φ j + 2
    have hms_mono : StrictMono ms := fun i j hij => Nat.add_lt_add_right (hφ hij) 2
    have hms_atTop : Tendsto ms atTop atTop := hms_mono.tendsto_atTop
    have hp_h := (pressure_tendsto d n β h hβ0 u).comp hms_atTop
    have hp_0 := (pressure_tendsto d n β 0 hβ0 u).comp hms_atTop
    have hp_diff := hp_h.sub hp_0
    have herr_h_lim :
        Tendsto (fun j : ℕ =>
          (4 * (d : ℝ) * β + |h| + 4 * (d : ℝ) * β + |(0 : ℝ)|) *
            ((((box (d := d) (ms j)).card : ℝ) - ((box (d := d) (ms j - 2)).card : ℝ)) /
              ((box (d := d) (ms j)).card : ℝ))) atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul ((tendsto_box_boundary_ratio d).comp hms_atTop)
    have hbox_inv_lim :
        Tendsto (fun j : ℕ => ((box (d := d) (ms j)).card : ℝ)⁻¹ * Real.log (δ / 2))
          atTop (nhds 0) := by
      have hcard_top : Tendsto (fun m : ℕ => ((box (d := d) m).card : ℝ)) atTop atTop := by
        have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
        refine tendsto_atTop_mono (f := fun m : ℕ => (2 * (m : ℝ) + 1)) (fun m => ?_)
          ((tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds)
        rw [card_box_eq]
        push_cast
        exact le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (NeZero.ne d)
      have h1 : Tendsto (fun j : ℕ => Real.log (δ / 2) / ((box (d := d) (ms j)).card : ℝ))
          atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (hcard_top.comp hms_atTop)
      simpa [div_eq_inv_mul] using h1
    have hmain_lim :
        Tendsto (fun j : ℕ =>
          ((box (d := d) (ms j)).card : ℝ)⁻¹ * Real.log (δ / 2) +
            (h * δ) * (((2 * (ms j : ℝ)) ^ d) / ((box (d := d) (ms j)).card : ℝ)) -
            (4 * (d : ℝ) * β + |h| + 4 * (d : ℝ) * β + |(0 : ℝ)|) *
              ((((box (d := d) (ms j)).card : ℝ) - ((box (d := d) (ms j - 2)).card : ℝ)) /
                ((box (d := d) (ms j)).card : ℝ)))
          atTop (nhds (h * δ)) := by
      have h1 := hbox_inv_lim.add
        ((tendsto_const_nhds (x := h * δ)).mul ((tendsto_torus_box_ratio d).comp hms_atTop))
      have h2 := h1.sub herr_h_lim
      simpa using h2
    refine le_of_tendsto_of_tendsto hmain_lim hp_diff (Eventually.of_forall fun j => ?_)
    dsimp [Function.comp]
    have hm2 : 2 ≤ ms j := by dsimp [ms]; omega
    haveI : NeZero (2 * ms j) := ⟨by omega⟩
    have hZ_tor_h_pos : 0 < torusZ d n (2 * ms j) β h u := by
      unfold torusZ
      exact integral_exp_pos ((Real.continuous_exp.comp ((continuous_torusEnergy β).add
        (continuous_const.mul (continuous_finset_sum _ fun q _ =>
          continuous_spinDot.comp (continuous_const.prodMk (continuous_apply q)))))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    have hZ_tor_0_pos : 0 < torusZ d n (2 * ms j) β 0 u := by
      unfold torusZ
      exact integral_exp_pos ((Real.continuous_exp.comp ((continuous_torusEnergy β).add
        (continuous_const.mul (continuous_finset_sum _ fun q _ =>
          continuous_spinDot.comp (continuous_const.prodMk (continuous_apply q)))))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    have hM2j : c ≤ ((((2 * ms j : ℕ) : ℝ) ^ d) ^ 2)⁻¹ *
        ∫ σ, torusFourierSq 0 σ ∂(torusSpinLaw d n (2 * ms j) β) := by
      have h0 := hM2 j
      unfold torusZeroMode at h0
      have hcast : ((2 * ms j : ℕ) : ℝ) = 2 * ((φ j : ℝ) + 2) := by
        dsimp [ms]; push_cast; ring
      simpa [ms, hcast] using h0
    have hratio := torusZ_ratio_lb_of_zeroMode β u hc_pos hM2j hh_pos
    have hlog_torus :
        Real.log (δ / 2) + h * ((2 * (ms j : ℝ)) ^ d) * δ ≤
          Real.log (torusZ d n (2 * ms j) β h u) - Real.log (torusZ d n (2 * ms j) β 0 u) := by
      have hlog_le := Real.log_le_log (by positivity) hratio
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
        Real.log_div hZ_tor_h_pos.ne' hZ_tor_0_pos.ne'] at hlog_le
      have hcastL : ((2 * ms j : ℕ) : ℝ) = 2 * (ms j : ℝ) := by push_cast; rfl
      rwa [hcastL] at hlog_le
    have hcomp_h :
        -((4 * (d : ℝ) * β + |h|) *
          (((box (d := d) (ms j)).card : ℝ) - ((box (d := d) (ms j - 2)).card : ℝ))) ≤
        Real.log (freePartition d n β h u (ms j)) - Real.log (torusZ d n (2 * ms j) β h u) :=
      (abs_le.mp (log_freePartition_sub_log_torusZ_le (d := d) hm2 hβ0 h u)).1
    have hcomp_0 :
        Real.log (freePartition d n β 0 u (ms j)) - Real.log (torusZ d n (2 * ms j) β 0 u) ≤
        (4 * (d : ℝ) * β + |(0 : ℝ)|) *
          (((box (d := d) (ms j)).card : ℝ) - ((box (d := d) (ms j - 2)).card : ℝ)) :=
      (abs_le.mp (log_freePartition_sub_log_torusZ_le (d := d) hm2 hβ0 0 u)).2
    have hcard_pos : (0 : ℝ) < ((box (d := d) (ms j)).card : ℝ) := by
      rw [card_box_eq]; positivity
    have hcomb :
        Real.log (δ / 2) + h * ((2 * (ms j : ℝ)) ^ d) * δ -
            (4 * (d : ℝ) * β + |h| + 4 * (d : ℝ) * β + |(0 : ℝ)|) *
              (((box (d := d) (ms j)).card : ℝ) - ((box (d := d) (ms j - 2)).card : ℝ)) ≤
          Real.log (freePartition d n β h u (ms j)) -
            Real.log (freePartition d n β 0 u (ms j)) := by
      have h1 : Real.log (torusZ d n (2 * ms j) β h u) -
          (4 * (d : ℝ) * β + |h|) *
            (((box (d := d) (ms j)).card : ℝ) - ((box (d := d) (ms j - 2)).card : ℝ)) ≤
          Real.log (freePartition d n β h u (ms j)) := by linarith [hcomp_h]
      have h2 : Real.log (freePartition d n β 0 u (ms j)) ≤
          Real.log (torusZ d n (2 * ms j) β 0 u) +
            (4 * (d : ℝ) * β + |(0 : ℝ)|) *
              (((box (d := d) (ms j)).card : ℝ) - ((box (d := d) (ms j - 2)).card : ℝ)) := by
        linarith [hcomp_0]
      have h3 := sub_le_sub h1 h2
      have hrew :
          (Real.log (torusZ d n (2 * ms j) β h u) -
            (4 * (d : ℝ) * β + |h|) *
              (((box (d := d) (ms j)).card : ℝ) - ((box (d := d) (ms j - 2)).card : ℝ))) -
          (Real.log (torusZ d n (2 * ms j) β 0 u) +
            (4 * (d : ℝ) * β + |(0 : ℝ)|) *
              (((box (d := d) (ms j)).card : ℝ) - ((box (d := d) (ms j - 2)).card : ℝ))) =
          (Real.log (torusZ d n (2 * ms j) β h u) - Real.log (torusZ d n (2 * ms j) β 0 u)) -
            (4 * (d : ℝ) * β + |h| + 4 * (d : ℝ) * β + |(0 : ℝ)|) *
              (((box (d := d) (ms j)).card : ℝ) - ((box (d := d) (ms j - 2)).card : ℝ)) := by
        ring
      exact (sub_le_sub_right hlog_torus _).trans (hrew ▸ h3)
    have hmul_inv := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hcard_pos.le)
    have hlhs_eq :
        ((box (d := d) (ms j)).card : ℝ)⁻¹ *
          (Real.log (δ / 2) + h * ((2 * (ms j : ℝ)) ^ d) * δ -
            (4 * (d : ℝ) * β + |h| + 4 * (d : ℝ) * β + |(0 : ℝ)|) *
              (((box (d := d) (ms j)).card : ℝ) - ((box (d := d) (ms j - 2)).card : ℝ))) =
        ((box (d := d) (ms j)).card : ℝ)⁻¹ * Real.log (δ / 2) +
          (h * δ) * (((2 * (ms j : ℝ)) ^ d) / ((box (d := d) (ms j)).card : ℝ)) -
          (4 * (d : ℝ) * β + |h| + 4 * (d : ℝ) * β + |(0 : ℝ)|) *
            ((((box (d := d) (ms j)).card : ℝ) - ((box (d := d) (ms j - 2)).card : ℝ)) /
              ((box (d := d) (ms j)).card : ℝ)) := by
      field_simp [hcard_pos.ne']
    have hrhs_eq :
        ((box (d := d) (ms j)).card : ℝ)⁻¹ *
          (Real.log (freePartition d n β h u (ms j)) -
            Real.log (freePartition d n β 0 u (ms j))) =
        ((box (d := d) (ms j)).card : ℝ)⁻¹ * Real.log (freePartition d n β h u (ms j)) -
          ((box (d := d) (ms j)).card : ℝ)⁻¹ * Real.log (freePartition d n β 0 u (ms j)) := by
      ring
    rwa [hlhs_eq, hrhs_eq] at hmul_inv
  -- Deduce spontaneousMag ≥ δ from convexity of pressure
  obtain ⟨hconv, -⟩ := pressure_convex_even d n β hβ0 u
  unfold spontaneousMag
  rw [← derivWithin_Ioi_eq_Ici,
    hconv.rightDeriv_eq_sInf_slope_of_mem_interior (by simp : (0 : ℝ) ∈ interior Set.univ)]
  refine le_csInf ?_ ?_
  · exact ⟨slope (fun h => pressure d n β h u) 0 1, ⟨1, ⟨trivial, zero_lt_one⟩, rfl⟩⟩
  · rintro _ ⟨h, ⟨-, hh_pos⟩, rfl⟩
    rw [slope_def_field, sub_zero, le_div_iff₀ hh_pos, mul_comm]
    exact h_pressure_lb h hh_pos

/-- Large-`β` phase transition (`d ≥ 3`): by the infrared bound (Eq. (2.1)), for sufficiently
large `β > 0`, the continuous spectral mass is strictly less than `1`, forcing a positive
zero-momentum atom and hence a stationary zero-field Gibbs state with strictly positive mean
spin along `u`. -/
theorem large_beta_pos_mag (d n : ℕ) (hd : 3 ≤ d) [NeZero n] (u : Spin n) :
    ∃ β : ℝ, 0 ≤ β ∧ 0 < spontaneousMag d n β u := by
  haveI : NeZero d := ⟨by omega⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  set I_d : ℝ := ∫ θ in Metric.ball (0 : Vec d) ((d : ℝ) + 2),
    ((d : ℝ) + 2) / ‖θ‖ ^ 2 ∂volume
  have hI_nonneg : 0 ≤ I_d :=
    setIntegral_nonneg measurableSet_ball fun _ _ => by positivity
  let β : ℝ := max 1 (2 * (n : ℝ) * I_d + 1)
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨β, hβ_pos.le, ?_⟩
  have hM2_half : ∀ k : ℕ, (1 / 2 : ℝ) ≤ torusZeroMode d n β k := by
    intro k
    let L : ℕ := 2 * (k + 2)
    haveI : NeZero L := ⟨by omega⟩
    have hL_even : Even L := ⟨k + 2, by dsimp [L]; ring⟩
    have hL4 : 4 ≤ L := by dsimp [L]; omega
    let P := torusSpinLaw d n L β
    have hparseval :
        1 = torusZeroMode d n β k +
          ((L : ℝ) ^ d)⁻¹ *
            ∑ q ∈ Finset.univ.erase (0 : TorusSite d L),
              ((Fintype.card (TorusSite d L) : ℝ)⁻¹ * ∫ σ, torusFourierSq q σ ∂P) := by
      have hint_q : ∀ q : TorusSite d L, Integrable (torusFourierSq q) P := fun q =>
        (continuous_torusFourierSq q).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have htot :
          ∫ σ, ((((L : ℝ) ^ d) ^ 2)⁻¹ * ∑ q : TorusSite d L, torusFourierSq q σ) ∂P = 1 := by
        simp_rw [torus_parseval_total]
        simp
      rw [integral_const_mul, integral_finset_sum _ (fun q _ => hint_q q)] at htot
      conv_lhs => rw [← htot]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : TorusSite d L))]
      unfold torusZeroMode
      have hcastL : ((2 * (k + 2) : ℝ) ^ d) = (L : ℝ) ^ d := by dsimp [L]; push_cast; rfl
      rw [hcastL, card_torusSite d L, mul_add, ← Finset.mul_sum, ← mul_assoc]
      congr 1
      ring
    have hir_sum :
        ((L : ℝ) ^ d)⁻¹ *
            ∑ q ∈ Finset.univ.erase (0 : TorusSite d L),
              ((Fintype.card (TorusSite d L) : ℝ)⁻¹ * ∫ σ, torusFourierSq q σ ∂P) ≤
          ((n : ℝ) / β) * I_d := by
      calc
        ((L : ℝ) ^ d)⁻¹ *
            ∑ q ∈ Finset.univ.erase (0 : TorusSite d L),
              ((Fintype.card (TorusSite d L) : ℝ)⁻¹ * ∫ σ, torusFourierSq q σ ∂P)
            ≤ ((L : ℝ) ^ d)⁻¹ *
                ∑ q ∈ Finset.univ.erase (0 : TorusSite d L),
                  (n : ℝ) / (β * torusLaplacianEig q) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q hq => ?_) (by positivity)
              exact (torus_infrared_bound d n L hL_even hL4 β hβ_pos q
                (Finset.ne_of_mem_erase hq)).2
        _ = ((n : ℝ) / β) *
              (((L : ℝ) ^ d)⁻¹ *
                ∑ q ∈ Finset.univ.erase (0 : TorusSite d L), (torusLaplacianEig q)⁻¹) := by
              have hfactor : ∀ q : TorusSite d L,
                  (n : ℝ) / (β * torusLaplacianEig q) =
                    ((n : ℝ) / β) * (torusLaplacianEig q)⁻¹ := fun _ => by ring
              simp_rw [hfactor, ← Finset.mul_sum]
              ring
        _ ≤ ((n : ℝ) / β) * I_d :=
              mul_le_mul_of_nonneg_left (sum_inv_torusLaplacianEig_le hd hL4) (by positivity)
    have hβ_large : 2 * (n : ℝ) * I_d < β := by
      have : 2 * (n : ℝ) * I_d + 1 ≤ β := le_max_right _ _
      linarith
    have hhalf_ir : ((n : ℝ) / β) * I_d ≤ 1 / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hβ_pos (by norm_num)]
      linarith
    linarith
  have hmag_lb := torus_zeroMode_le_spontaneousMag d n hβ_pos.le u
    (by norm_num : (0 : ℝ) < 1 / 2) strictMono_id hM2_half
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) / (2 * (n : ℝ)) := by positivity
  linarith

private lemma torus_zeroMode_tendsto_zero (d n : ℕ) [NeZero d] [NeZero n]
    {β : ℝ} (hβ0 : 0 ≤ β) (u : Spin n) (hmag0 : spontaneousMag d n β u = 0) :
    Tendsto (torusZeroMode d n β) atTop (nhds 0) := by
  have hnn : ∀ k : ℕ, 0 ≤ torusZeroMode d n β k := by
    intro k
    unfold torusZeroMode
    haveI : NeZero (2 * (k + 2)) := ⟨by omega⟩
    exact mul_nonneg (by positivity) (integral_nonneg fun σ => torusFourierSq_nonneg 0 σ)
  by_contra hnot
  rw [Metric.tendsto_nhds] at hnot
  push_neg at hnot
  rcases hnot with ⟨ε, hε_pos, hfreq⟩
  have hfreq' : ∃ᶠ (k : ℕ) in atTop, ε ≤ torusZeroMode d n β k := by
    refine hfreq.mono fun k hk => ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn k)] at hk
    exact hk
  obtain ⟨φ, hφ_mono, hφ_ge⟩ := extraction_of_frequently_atTop hfreq'
  have hlb := torus_zeroMode_le_spontaneousMag d n hβ0 u hε_pos hφ_mono hφ_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hpos : 0 < ε / (2 * (n : ℝ)) := by positivity
  linarith

/-! ### Part 3: Subcritical and critical periodic limits via spectral density and Riemann–Lebesgue -/

private def siteToVec {d : ℕ} (x : Site d) : Vec d :=
  WithLp.toLp 2 (fun j : Fin d => (x j : ℝ))

private lemma tendsto_siteToVec_cofinite {d : ℕ} :
    Tendsto (siteToVec (d := d)) cofinite (cocompact (Vec d)) := by
  refine tendsto_cocompact_of_tendsto_dist_comp_atTop (0 : Vec d) ?_
  rw [tendsto_atTop]
  intro b
  let R : ℕ := Nat.ceil (max 0 b)
  have hfin : ((box (d := d) R : Set (Site d))).Finite := (box (d := d) R).finite_toSet
  filter_upwards [hfin.compl_mem_cofinite] with x hx
  have hnot : ¬ (linfNorm x ≤ R) := fun h => hx (mem_box_iff_linfNorm.mpr h)
  push_neg at hnot
  have hex : ∃ j : Fin d, R < (x j).natAbs := by
    by_contra hall
    push_neg at hall
    exact not_le_of_gt hnot (Finset.sup_le fun j _ => hall j)
  rcases hex with ⟨j, hj⟩
  rw [dist_zero_right]
  have hbR : b ≤ (R : ℝ) := (le_max_right 0 b).trans (Nat.le_ceil _)
  have hR_lt : (R : ℝ) < |(x j : ℝ)| := by
    have h1 : (R : ℤ) < |x j| := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hj
    exact_mod_cast h1
  have hj_le_norm : |(x j : ℝ)| ≤ ‖siteToVec x‖ := by
    have hsq : |(x j : ℝ)| ^ 2 ≤ ‖siteToVec x‖ ^ 2 := by
      rw [sq_abs, EuclideanSpace.real_norm_sq_eq]
      exact Finset.single_le_sum (fun i _ => sq_nonneg ((siteToVec x) i)) (Finset.mem_univ j)
    nlinarith [norm_nonneg (siteToVec x), abs_nonneg (x j : ℝ)]
  linarith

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
    rw [integral_const_mul, integral_finset_sum _ fun y _ =>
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
  rw [integral_const_mul, integral_finset_sum _ fun q _ =>
    ((continuous_torusFourierSq q).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _]
  simp_rw [integral_const_mul]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hcos_eq :
      Real.cos (∑ j : Fin d, torusMomentumAngle q j * ((xbar j).val : ℝ)) =
        Real.cos (2 * Real.pi * inner ℝ (torusCenteredVec q) (siteToVec x)) := by
    dsimp [xbar]
    rw [cos_torusMomentumAngle_sum_int q x]
    have hinner : 2 * Real.pi * inner ℝ (torusCenteredVec q) (siteToVec x) =
        ∑ j : Fin d, 2 * Real.pi * centeredRatio L (q j) * (x j : ℝ) := by
      rw [PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [torusCenteredVec, siteToVec]
      simp [mul_assoc, mul_comm, mul_left_comm]
    rw [hinner]
    -- Compare coordinatewise via cos_two_pi_centeredRatio_mul_int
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
  rw [hcos_eq]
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

private lemma tendsto_boxKernel_zero {d : ℕ} {θ : Vec d}
    (hcube : ∀ j : Fin d, |θ j| ≤ 5 / 8) (hne : θ ≠ 0) :
    Tendsto (fun R : ℕ => boxKernel R θ) atTop (nhds 0) := by
  let D1 (R : ℕ) (α : ℝ) : ℂ :=
    (((2 * (R : ℝ) + 1)⁻¹ : ℝ) : ℂ) *
      ∑ m ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
        Complex.exp (↑(2 * Real.pi * α * (m : ℝ)) * Complex.I)
  have hD1_le_one : ∀ (R : ℕ) (α : ℝ), ‖D1 R α‖ ≤ 1 := by
    intro R α
    dsimp [D1]
    have hpos : (0 : ℝ) < 2 * (R : ℝ) + 1 := by positivity
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    calc (2 * (R : ℝ) + 1)⁻¹ *
          ‖∑ m ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
            Complex.exp (↑(2 * Real.pi * α * (m : ℝ)) * Complex.I)‖
        ≤ (2 * (R : ℝ) + 1)⁻¹ *
            ∑ m ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
              ‖Complex.exp (↑(2 * Real.pi * α * (m : ℝ)) * Complex.I)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hpos.le)
      _ = (2 * (R : ℝ) + 1)⁻¹ * (2 * (R : ℝ) + 1) := by
          simp_rw [Complex.norm_exp_ofReal_mul_I]
          rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
          have hcard : (((R : ℤ) + 1 - -(R : ℤ)).toNat : ℝ) = 2 * (R : ℝ) + 1 := by
            have hnat : ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 := by omega
            rw [hnat]; push_cast; ring
          rw [hcard]
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  have hK_eq_prod : ∀ R : ℕ,
      boxKernel R θ = (∏ i : Fin d, ‖D1 R (θ i)‖) ^ 2 := by
    intro R
    let Z : ℂ := ((((box (d := d) R).card : ℝ)⁻¹ : ℝ) : ℂ) *
      ∑ x ∈ box (d := d) R, Complex.exp (↑(2 * Real.pi * inner ℝ θ (siteToVec x)) * Complex.I)
    have hZ_norm : boxKernel R θ = ‖Z‖ ^ 2 := by
      have hre : Z.re = ((box (d := d) R).card : ℝ)⁻¹ *
          ∑ x ∈ box (d := d) R, Real.cos (2 * Real.pi * inner ℝ θ (siteToVec x)) := by
        dsimp [Z]
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.re_sum]
        simp_rw [Complex.exp_ofReal_mul_I_re]
      have him : Z.im = ((box (d := d) R).card : ℝ)⁻¹ *
          ∑ x ∈ box (d := d) R, Real.sin (2 * Real.pi * inner ℝ θ (siteToVec x)) := by
        dsimp [Z]
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.im_sum]
        simp_rw [Complex.exp_ofReal_mul_I_im]
      unfold boxKernel
      rw [← hre, ← him]
      linarith [Complex.sq_norm_sub_sq_re Z]
    have hZ_prod : Z = ∏ i : Fin d, D1 R (θ i) := by
      dsimp [Z, D1]
      rw [Finset.prod_mul_distrib]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hcard_inv : ((((box (d := d) R).card : ℝ)⁻¹ : ℝ) : ℂ) =
          ((((2 * (R : ℝ) + 1)⁻¹ : ℝ) : ℂ)) ^ d := by
        rw [← Complex.ofReal_pow, card_box_eq, Nat.cast_pow, ← inv_pow]
        push_cast
        rfl
      rw [hcard_inv]
      congr 1
      unfold box
      rw [Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Complex.exp_sum]
      congr 1
      rw [PiLp.inner_apply, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [siteToVec]
      simp only [conj_trivial]
      push_cast
      ring
    rw [hZ_norm, hZ_prod, norm_prod]
  have hex : ∃ j₀ : Fin d, θ j₀ ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hne
    ext j
    exact hall j
  rcases hex with ⟨j₀, hj₀⟩
  set α := θ j₀
  set ζ : ℂ := Complex.exp (↑(2 * Real.pi * α) * Complex.I)
  have hζ_ne1 : ζ ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨k, hk⟩
    have him := congrArg Complex.im hk
    have hk_im : (↑k * (2 * ↑Real.pi * Complex.I)).im = (k : ℝ) * (2 * Real.pi) := by
      have : (↑k : ℂ) * (2 * ↑Real.pi * Complex.I) =
          ↑((k : ℝ) * (2 * Real.pi)) * Complex.I := by push_cast; ring
      rw [this, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, hk_im] at him
    have hαk : α = (k : ℝ) :=
      mul_right_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) (by linarith)
    by_cases hk0 : k = 0
    · apply hj₀; rw [hαk, hk0]; simp
    · have hk_abs : (1 : ℝ) ≤ |(k : ℝ)| := by
        rcases lt_or_gt_of_ne hk0 with hlt | hgt
        · have h1 : (1 : ℤ) ≤ -k := by omega
          have h2 : (1 : ℝ) ≤ -(k : ℝ) := by exact_mod_cast h1
          exact h2.trans (neg_le_abs _)
        · have h1 : (1 : ℤ) ≤ k := by omega
          have h2 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1
          exact h2.trans (le_abs_self _)
      have h58 : |α| ≤ 5 / 8 := hcube j₀
      rw [hαk] at h58
      linarith
  have hζ_sub_pos : 0 < ‖ζ - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hζ_ne1)
  have hD1_j₀_le : ∀ R : ℕ, ‖D1 R α‖ ≤ 2 / ((2 * (R : ℝ) + 1) * ‖ζ - 1‖) := by
    intro R
    have himg : (Finset.range (2 * R + 1)).image (fun t : ℕ => (t : ℤ) - (R : ℤ)) =
        Finset.Icc (-(R : ℤ)) (R : ℤ) := by
      ext m
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
      constructor
      · rintro ⟨t, ht, rfl⟩; omega
      · intro hm
        refine ⟨(m + (R : ℤ)).toNat, ?_, ?_⟩ <;> omega
    have hinj : Function.Injective (fun t : ℕ => (t : ℤ) - (R : ℤ)) := fun t₁ t₂ h => by
      dsimp only at h; omega
    have hsum_geom :
        ∑ m ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
            Complex.exp (↑(2 * Real.pi * α * (m : ℝ)) * Complex.I) =
          Complex.exp (↑(-2 * Real.pi * α * (R : ℝ)) * Complex.I) *
            ((ζ ^ (2 * R + 1) - 1) / (ζ - 1)) := by
      rw [← himg, Finset.sum_image (fun _ _ _ _ h => hinj h), ← geom_sum_eq hζ_ne1 (2 * R + 1),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      dsimp [ζ]
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    dsimp [D1]
    rw [hsum_geom, norm_mul, norm_mul, norm_div, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hposR : (0 : ℝ) < 2 * (R : ℝ) + 1 := by positivity
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hposR.le)]
    have hnum_le : ‖ζ ^ (2 * R + 1) - 1‖ ≤ 2 := by
      have hζ1 : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I (2 * Real.pi * α)
      calc ‖ζ ^ (2 * R + 1) - 1‖
          ≤ ‖ζ ^ (2 * R + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_pow, hζ1, one_pow, norm_one]; norm_num
    calc (2 * (R : ℝ) + 1)⁻¹ * (‖ζ ^ (2 * R + 1) - 1‖ / ‖ζ - 1‖)
        ≤ (2 * (R : ℝ) + 1)⁻¹ * (2 / ‖ζ - 1‖) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hnum_le hζ_sub_pos.le) (inv_nonneg.mpr hposR.le)
      _ = 2 / ((2 * (R : ℝ) + 1) * ‖ζ - 1‖) := by
          field_simp [hposR.ne', hζ_sub_pos.ne']
  have hK_upper : ∀ R : ℕ,
      boxKernel R θ ≤ (2 / ((2 * (R : ℝ) + 1) * ‖ζ - 1‖)) ^ 2 := by
    intro R
    rw [hK_eq_prod R, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    have hrest_le : ∏ i ∈ Finset.univ.erase j₀, ‖D1 R (θ i)‖ ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hD1_le_one R (θ i))
    have hprod_le :
        ‖D1 R α‖ * (∏ i ∈ Finset.univ.erase j₀, ‖D1 R (θ i)‖) ≤
          2 / ((2 * (R : ℝ) + 1) * ‖ζ - 1‖) := by
      calc ‖D1 R α‖ * (∏ i ∈ Finset.univ.erase j₀, ‖D1 R (θ i)‖)
          ≤ ‖D1 R α‖ * 1 := mul_le_mul_of_nonneg_left hrest_le (norm_nonneg _)
        _ = ‖D1 R α‖ := mul_one _
        _ ≤ 2 / ((2 * (R : ℝ) + 1) * ‖ζ - 1‖) := hD1_j₀_le R
    have hprod_nn : 0 ≤ ‖D1 R α‖ * (∏ i ∈ Finset.univ.erase j₀, ‖D1 R (θ i)‖) :=
      mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    nlinarith
  have hupper_tendsto :
      Tendsto (fun R : ℕ => (2 / ((2 * (R : ℝ) + 1) * ‖ζ - 1‖)) ^ 2) atTop (nhds 0) := by
    have hlin : Tendsto (fun R : ℕ => (2 * (R : ℝ) + 1) * ‖ζ - 1‖) atTop atTop :=
      ((tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_add
        tendsto_const_nhds).atTop_mul_const hζ_sub_pos
    have hdiv : Tendsto (fun R : ℕ => 2 / ((2 * (R : ℝ) + 1) * ‖ζ - 1‖)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hlin
    simpa using hdiv.pow 2
  exact squeeze_zero (fun R => (boxKernel_bounds R θ).1) hK_upper hupper_tendsto

private lemma exists_critical_or_subcritical_state
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (u : Spin n)
    (β : ℝ) (hβ_pos : 0 < β) (hβ_le : β ≤ betaC d n u) :
    ∃ μ : Measure (Config d n),
      IsProbabilityMeasure μ ∧
      IsStationary μ ∧
      IsPeriodicLimit d n β μ ∧
      VanishingBlockSecondMoment μ ∧
      Tendsto (fun x : Site d => twoPoint μ x) cofinite (nhds 0) := by
  haveI : NeZero d := ⟨by omega⟩
  haveI : NeZero n := ⟨by rcases hn with rfl | rfl <;> omega⟩
  -- 1. Construct β_m ↑ β with m(β_m) = 0 and diverging even L_m with vanishing zero-mode
  let βseq : ℕ → ℝ := fun m => (1 - 1 / ((m : ℝ) + 2)) * β
  have hβseq_half : ∀ m : ℕ, β / 2 ≤ βseq m := by
    intro m
    dsimp [βseq]
    have hm2 : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hinv : 1 / ((m : ℝ) + 2) ≤ 1 / 2 :=
      div_le_div_of_nonneg_left zero_le_one zero_lt_two hm2
    nlinarith
  have hβseq_pos : ∀ m : ℕ, 0 < βseq m := fun m => lt_of_lt_of_le (half_pos hβ_pos) (hβseq_half m)
  have hβseq_lt : ∀ m : ℕ, βseq m < β := by
    intro m
    dsimp [βseq]
    have hpos_inv : 0 < 1 / ((m : ℝ) + 2) := by positivity
    nlinarith
  have hβseq_tendsto : Tendsto βseq atTop (nhds β) := by
    have hinv : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 2)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [βseq] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul_const β
  have hlarge := large_beta_pos_mag d n hd u
  have hmag_zero : ∀ m : ℕ, spontaneousMag d n (βseq m) u = 0 := by
    intro m
    have hnn := spontaneousMag_nonneg d n (βseq m) (hβseq_pos m).le u
    by_contra hne0
    have hpos_m : 0 < spontaneousMag d n (βseq m) u := lt_of_le_of_ne hnn (Ne.symm hne0)
    have hcsinf : betaC d n u ≤ βseq m := by
      unfold betaC
      refine csInf_le ⟨0, fun _ hb => hb.1⟩ ⟨(hβseq_pos m).le, hpos_m⟩
    linarith [hβseq_lt m]
  have hex_k : ∀ m : ℕ, ∃ k : ℕ,
      m ≤ k ∧ torusZeroMode d n (βseq m) k < 1 / ((m : ℝ) + 1) := by
    intro m
    have ht0 := torus_zeroMode_tendsto_zero d n (hβseq_pos m).le u (hmag_zero m)
    have hev : ∀ᶠ (k : ℕ) in atTop, torusZeroMode d n (βseq m) k < 1 / ((m : ℝ) + 1) :=
      ht0.eventually (gt_mem_nhds (by positivity))
    rcases (hev.and (eventually_ge_atTop m)).exists with ⟨k, hk1, hk2⟩
    exact ⟨k, hk2, hk1⟩
  choose kseq hkseq_ge hkseq_small using hex_k
  let Lseq : ℕ → ℕ := fun m => 2 * (kseq m + 2)
  have hL_pos : ∀ m : ℕ, NeZero (Lseq m) := fun m => ⟨by dsimp [Lseq]; omega⟩
  have hL4 : ∀ m : ℕ, 4 ≤ Lseq m := fun m => by dsimp [Lseq]; omega
  have hL_even : ∀ m : ℕ, Even (Lseq m) := fun m => ⟨kseq m + 2, by dsimp [Lseq]; ring⟩
  have hL_tendsto : Tendsto Lseq atTop atTop :=
    tendsto_atTop_mono (f := fun m : ℕ => m) (fun m => by have := hkseq_ge m; dsimp [Lseq]; omega)
      tendsto_id
  let c0_seq : ℕ → ℝ := fun m => torusZeroMode d n (βseq m) (kseq m)
  have hc0_nn : ∀ m : ℕ, 0 ≤ c0_seq m := by
    intro m
    dsimp [c0_seq, torusZeroMode]
    letI := hL_pos m
    exact mul_nonneg (by positivity) (integral_nonneg fun σ => torusFourierSq_nonneg 0 σ)
  have hc0_tendsto : Tendsto c0_seq atTop (nhds 0) :=
    squeeze_zero hc0_nn (fun m => (hkseq_small m).le)
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  -- 2. Define periodic spin probability measures and padded spectral probability measures
  let μ_prob : ℕ → ProbabilityMeasure (Config d n) := fun m =>
    letI := hL_pos m
    ⟨periodicMeasure d n (Lseq m) (βseq m), inferInstance⟩
  let cMode (m : ℕ) : TorusSite d (Lseq m) → ℝ := fun q =>
    letI := hL_pos m
    (((Lseq m : ℝ) ^ d)⁻¹) * ∫ σ, torusFourierSq q σ ∂(torusSpinLaw d n (Lseq m) (βseq m))
  have hcMode_nn : ∀ (m : ℕ) (q : TorusSite d (Lseq m)), 0 ≤ cMode m q := by
    intro m q
    letI := hL_pos m
    dsimp [cMode]
    exact mul_nonneg (by positivity) (integral_nonneg fun σ => torusFourierSq_nonneg q σ)
  have hcMode_sum : ∀ m : ℕ,
      (((Lseq m : ℝ) ^ d)⁻¹) * ∑ q : TorusSite d (Lseq m), cMode m q = 1 := by
    intro m
    letI := hL_pos m
    have hp := periodicMeasure_twoPoint_eq_fourier d n (Lseq m) (βseq m) 0
    have h0vec : siteToVec (0 : Site d) = 0 := by ext j; simp [siteToVec]
    have htwo0 : twoPoint (periodicMeasure d n (Lseq m) (βseq m)) 0 = 1 := by
      unfold twoPoint
      have hself : ∀ ω : Config d n, spinDot (ω 0) (ω 0) = 1 := fun ω => spin_inner_self (ω 0)
      simp_rw [hself]
      simp
    rw [htwo0, h0vec] at hp
    simpa [cMode] using hp.symm
  let f_spec (m : ℕ) (θ : Vec d) : ℝ :=
    ∑ q ∈ Finset.univ.erase (0 : TorusSite d (Lseq m)),
      (voxel q).indicator (fun _ => cMode m q) θ
  let S_cube : Set (Vec d) := {θ : Vec d | ∀ j : Fin d, |θ j| ≤ 5 / 8}
  have hS_closed : IsClosed S_cube := by
    have h_eq : S_cube = ⋂ j : Fin d, {θ : Vec d | |θ j| ≤ 5 / 8} := by
      ext θ; simp [S_cube]
    rw [h_eq]
    exact isClosed_iInter fun j =>
      isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).abs continuous_const
  let G_env (θ : Vec d) : ℝ :=
    if θ ∈ S_cube ∧ θ ≠ 0 then
      ((n : ℝ) * ((d : ℝ) + 2)) / ((β / 2) * ‖θ‖ ^ 2)
    else 0
  have hG_nonneg : ∀ θ : Vec d, 0 ≤ G_env θ := by
    intro θ
    dsimp [G_env]
    split_ifs <;> positivity
  have hG_meas : Measurable G_env := by
    have hcond : MeasurableSet {θ : Vec d | θ ∈ S_cube ∧ θ ≠ 0} :=
      hS_closed.measurableSet.inter (isClosed_singleton.measurableSet.compl)
    have h_eq : G_env = {θ : Vec d | θ ∈ S_cube ∧ θ ≠ 0}.indicator
        (fun θ : Vec d => ((n : ℝ) * ((d : ℝ) + 2)) / ((β / 2) * ‖θ‖ ^ 2)) := by
      ext θ; by_cases h : θ ∈ S_cube ∧ θ ≠ 0 <;> simp [G_env, h]
    rw [h_eq]
    exact (measurable_const.div
      (measurable_const.mul (continuous_norm.measurable.pow_const 2))).indicator hcond
  have hG_int : Integrable G_env volume := by
    let B := Metric.ball (0 : Vec d) ((d : ℝ) + 2)
    have hS_sub_B : S_cube ⊆ B := by
      intro θ hθ
      rw [Metric.mem_ball, dist_zero_right]
      have hsq : ‖θ‖ ^ 2 < ((d : ℝ) + 2) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        have h1 : ∑ j : Fin d, (θ j) ^ 2 ≤ ∑ _j : Fin d, (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hj := hθ j
          rw [← sq_abs (θ j)]; nlinarith [abs_nonneg (θ j)]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one] at h1
        have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
        nlinarith
      nlinarith [norm_nonneg θ]
    have hintB := (inv_norm_sq_integrableOn_ball hd ((d : ℝ) + 2)).const_mul
      ((n : ℝ) / (β / 2))
    have hintB_ind : Integrable
        (B.indicator (fun θ : Vec d => ((n : ℝ) / (β / 2)) * (((d : ℝ) + 2) / ‖θ‖ ^ 2)))
        volume := (integrable_indicator_iff measurableSet_ball).mpr hintB
    refine Integrable.mono' hintB_ind hG_meas.aestronglyMeasurable (ae_of_all _ fun θ => ?_)
    rw [Real.norm_of_nonneg (hG_nonneg θ)]
    by_cases h : θ ∈ S_cube ∧ θ ≠ 0
    · have hB : θ ∈ B := hS_sub_B h.1
      dsimp only [G_env]
      rw [if_pos h, Set.indicator_of_mem hB]
      ring_nf
      exact le_rfl
    · simp only [G_env, h, ↓reduceIte]
      by_cases hB : θ ∈ B
      · simp only [hB, Set.indicator_of_mem]; positivity
      · simp [hB]
  have hf_bounds : ∀ (m : ℕ) (θ : Vec d), 0 ≤ f_spec m θ ∧ f_spec m θ ≤ G_env θ := by
    intro m θ
    letI := hL_pos m
    refine ⟨Finset.sum_nonneg fun q _ => Set.indicator_nonneg (fun _ _ => hcMode_nn m q) θ, ?_⟩
    by_cases hex : ∃ q ∈ Finset.univ.erase (0 : TorusSite d (Lseq m)), θ ∈ voxel q
    · rcases hex with ⟨q₀, hq₀_mem, hθ_q₀⟩
      have hq₀_ne : q₀ ≠ 0 := Finset.ne_of_mem_erase hq₀_mem
      have hsingle : f_spec m θ = cMode m q₀ := by
        dsimp [f_spec]
        rw [Finset.sum_eq_single q₀]
        · simp [hθ_q₀]
        · intro q _ hne
          have hnot : θ ∉ voxel q := Set.disjoint_left.mp (voxel_disjoint hne.symm) hθ_q₀
          simp [hnot]
        · intro hnot; exact (hnot hq₀_mem).elim
      rw [hsingle]
      have hS_mem : θ ∈ S_cube := fun j => voxel_coord_le_five_eighths (hL4 m) q₀ hθ_q₀ j
      obtain ⟨hθ_pos, heig_inv⟩ := voxel_inv_eig_le (hL4 m) hq₀_ne hθ_q₀
      have hθ_ne : θ ≠ 0 := fun h0 => by simp [h0] at hθ_pos
      have hir := (torus_infrared_bound d n (Lseq m) (hL_even m) (hL4 m)
        (βseq m) (hβseq_pos m) q₀ hq₀_ne).2
      rw [card_torusSite d (Lseq m)] at hir
      have heig_pos : 0 < torusLaplacianEig q₀ := by
        by_contra hle
        have hcr0 : ∑ j : Fin d, (centeredRatio (Lseq m) (q₀ j)) ^ 2 ≤ 0 :=
          (sum_centeredRatio_sq_le_torusLaplacianEig q₀).trans (not_lt.mp hle)
        have hexj : ∃ j : Fin d, q₀ j ≠ 0 := by
          by_contra hall; push_neg at hall; exact hq₀_ne (funext hall)
        rcases hexj with ⟨j, hj⟩
        have h1 := one_div_le_abs_centeredRatio hj
        have hpos1 : (0 : ℝ) < 1 / (Lseq m : ℝ) := by
          have : 0 < Lseq m := by dsimp [Lseq]; omega
          positivity
        have hpos_j : 0 < (centeredRatio (Lseq m) (q₀ j)) ^ 2 := by
          rw [← sq_abs]; nlinarith [hpos1.trans_le h1]
        have := lt_of_lt_of_le hpos_j
          (Finset.single_le_sum (f := fun i : Fin d => (centeredRatio (Lseq m) (q₀ i)) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
        linarith
      dsimp [G_env]
      rw [if_pos ⟨hS_mem, hθ_ne⟩]
      calc cMode m q₀
          ≤ (n : ℝ) / (βseq m * torusLaplacianEig q₀) := hir
        _ ≤ (n : ℝ) / ((β / 2) * torusLaplacianEig q₀) := by
            refine div_le_div_of_nonneg_left (Nat.cast_nonneg n)
              (mul_pos (half_pos hβ_pos) heig_pos)
              (mul_le_mul_of_nonneg_right (hβseq_half m) heig_pos.le)
        _ = ((n : ℝ) / (β / 2)) * (torusLaplacianEig q₀)⁻¹ := by ring
        _ ≤ ((n : ℝ) / (β / 2)) * (((d : ℝ) + 2) / ‖θ‖ ^ 2) :=
            mul_le_mul_of_nonneg_left heig_inv (by positivity)
        _ = ((n : ℝ) * ((d : ℝ) + 2)) / ((β / 2) * ‖θ‖ ^ 2) := by ring
    · push_neg at hex
      have h0 : f_spec m θ = 0 := by
        dsimp [f_spec]
        exact Finset.sum_eq_zero fun q hq => Set.indicator_of_notMem (hex q hq) _
      rw [h0]
      exact hG_nonneg θ
  have hf_meas : ∀ m : ℕ, Measurable (f_spec m) := fun m =>
    Finset.measurable_sum _ fun q _ => measurable_const.indicator (measurableSet_voxel q)
  have hf_int : ∀ m : ℕ, Integrable (f_spec m) volume := fun m =>
    Integrable.mono' hG_int (hf_meas m).aestronglyMeasurable
      (ae_of_all _ fun θ => by
        rw [Real.norm_of_nonneg (hf_bounds m θ).1]; exact (hf_bounds m θ).2)
  have hf_integral_eq : ∀ m : ℕ,
      ∫ θ, f_spec m θ ∂volume =
        (((Lseq m : ℝ) ^ d)⁻¹) *
          ∑ q ∈ Finset.univ.erase (0 : TorusSite d (Lseq m)), cMode m q := by
    intro m
    letI := hL_pos m
    dsimp [f_spec]
    have hint_each : ∀ q ∈ Finset.univ.erase (0 : TorusSite d (Lseq m)),
        Integrable ((voxel q).indicator (fun _ => cMode m q)) volume := by
      intro q _
      refine (integrable_indicator_iff (measurableSet_voxel q)).mpr (integrableOn_const ?_)
      rw [volume_voxel q]; exact ENNReal.ofReal_ne_top
    rw [integral_finset_sum _ hint_each, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [integral_indicator_const _ (measurableSet_voxel q), measureReal_def,
      volume_voxel q, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  have hf_mass_le_one : ∀ m : ℕ, ∫ θ, f_spec m θ ∂volume ≤ 1 := by
    intro m
    rw [hf_integral_eq m, ← hcMode_sum m]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Finset.sum_le_univ_sum_of_nonneg fun q => hcMode_nn m q
  -- Auxiliary padding box B_aux = [2, 3]^d and continuous cutoff χ
  let B_aux : Set (Vec d) :=
    WithLp.ofLp ⁻¹' Set.pi Set.univ (fun _ : Fin d => Set.Icc (2 : ℝ) (3 : ℝ))
  have hB_aux_meas : MeasurableSet B_aux :=
    (MeasurableSet.univ_pi fun _ => measurableSet_Icc).preimage
      (PiLp.volume_preserving_ofLp (Fin d)).measurable
  have hB_aux_vol : (volume : Measure (Vec d)) B_aux = 1 := by
    dsimp [B_aux]
    rw [(PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
    simp_rw [Real.volume_Icc]
    norm_num
  let χ (θ : Vec d) : ℝ := ∏ j : Fin d, max 0 (min 1 (2 - |θ j|))
  have hχ_cont : Continuous χ :=
    continuous_finset_prod _ fun j _ =>
      continuous_const.max (continuous_const.min
        (continuous_const.sub (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).abs))
  have hχ_bounds : ∀ θ : Vec d, 0 ≤ χ θ ∧ χ θ ≤ 1 := by
    intro θ
    refine ⟨Finset.prod_nonneg fun j _ => le_max_left _ _, ?_⟩
    refine Finset.prod_le_one₀ (fun j _ => le_max_left _ _) fun j _ => ?_
    exact max_le zero_le_one (min_le_left _ _)
  have hχ_one_on_S : ∀ θ ∈ S_cube, χ θ = 1 := by
    intro θ hθ
    dsimp [χ]
    refine Finset.prod_eq_one fun j _ => ?_
    have hj : |θ j| ≤ 5 / 8 := hθ j
    have hmin : min (1 : ℝ) (2 - |θ j|) = 1 := min_eq_left (by linarith)
    rw [hmin]
    exact max_eq_right zero_le_one
  have hχ_zero_on_B : ∀ θ ∈ B_aux, χ θ = 0 := by
    intro θ hθ
    let j₀ : Fin d := ⟨0, by omega⟩
    have hj₀ : (2 : ℝ) ≤ θ j₀ ∧ θ j₀ ≤ 3 := hθ j₀ trivial
    have habs : (2 : ℝ) ≤ |θ j₀| := hj₀.1.trans (le_abs_self _)
    dsimp [χ]
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    have hmin : min (1 : ℝ) (2 - |θ j₀|) = 2 - |θ j₀| := min_eq_right (by linarith)
    rw [hmin]
    exact max_eq_left (by linarith)
  let f_pad (m : ℕ) (θ : Vec d) : ℝ :=
    f_spec m θ + (1 - ∫ u, f_spec m u ∂volume) * B_aux.indicator (fun _ => (1 : ℝ)) θ
  let G_pad (θ : Vec d) : ℝ := G_env θ + B_aux.indicator (fun _ => (1 : ℝ)) θ
  have hf_pad_meas : ∀ m : ℕ, Measurable (f_pad m) := fun m =>
    (hf_meas m).add (measurable_const.mul (measurable_const.indicator hB_aux_meas))
  have hf_pad_nn : ∀ (m : ℕ) (θ : Vec d), 0 ≤ f_pad m θ := by
    intro m θ
    refine add_nonneg (hf_bounds m θ).1 (mul_nonneg ?_ (Set.indicator_nonneg (fun _ _ => zero_le_one) θ))
    linarith [hf_mass_le_one m]
  have hf_pad_le_G : ∀ (m : ℕ) (θ : Vec d), f_pad m θ ≤ G_pad θ := by
    intro m θ
    dsimp [f_pad, G_pad]
    have hmass_nn : 0 ≤ ∫ u, f_spec m u ∂volume := integral_nonneg fun u => (hf_bounds m u).1
    have hind_nn : 0 ≤ B_aux.indicator (fun _ => (1 : ℝ)) θ :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) θ
    have h1 : (1 - ∫ u, f_spec m u ∂volume) * B_aux.indicator (fun _ => (1 : ℝ)) θ ≤
        1 * B_aux.indicator (fun _ => (1 : ℝ)) θ :=
      mul_le_mul_of_nonneg_right (by linarith) hind_nn
    linarith [(hf_bounds m θ).2]
  have hB_ind_int : Integrable (B_aux.indicator (fun _ => (1 : ℝ))) volume :=
    (integrable_indicator_iff hB_aux_meas).mpr (integrableOn_const (by rw [hB_aux_vol]; simp))
  have hG_pad_int : Integrable G_pad volume := hG_int.add hB_ind_int
  have hf_pad_int : ∀ m : ℕ, Integrable (f_pad m) volume := fun m =>
    (hf_int m).add (hB_ind_int.const_mul _)
  have hf_pad_mass_one : ∀ m : ℕ, ∫ θ, f_pad m θ ∂volume = 1 := by
    intro m
    dsimp [f_pad]
    rw [integral_add (hf_int m) (hB_ind_int.const_mul _), integral_const_mul,
      integral_indicator_const _ hB_aux_meas, measureReal_def, hB_aux_vol,
      ENNReal.toReal_one, smul_eq_mul, mul_one]
    ring
  have hχ_mul_f_pad : ∀ (m : ℕ) (θ : Vec d), χ θ * f_pad m θ = f_spec m θ := by
    intro m θ
    dsimp [f_pad]
    rw [mul_add]
    have h2 : χ θ * ((1 - ∫ u, f_spec m u ∂volume) * B_aux.indicator (fun _ => (1 : ℝ)) θ) = 0 := by
      by_cases hB : θ ∈ B_aux
      · rw [hχ_zero_on_B θ hB, zero_mul]
      · simp [hB]
    have h1 : χ θ * f_spec m θ = f_spec m θ := by
      by_cases hS : θ ∈ S_cube
      · rw [hχ_one_on_S θ hS, one_mul]
      · have hf0 : f_spec m θ = 0 := by
          have hle := (hf_bounds m θ).2
          have hG0 : G_env θ = 0 := by simp [G_env, hS]
          linarith [(hf_bounds m θ).1]
        rw [hf0, mul_zero]
    rw [h1, h2, add_zero]
  let ρ_meas (m : ℕ) : Measure (Vec d) :=
    volume.withDensity (fun θ => ENNReal.ofReal (f_pad m θ))
  have hρ_isProb : ∀ m : ℕ, IsProbabilityMeasure (ρ_meas m) := by
    intro m
    refine ⟨?_⟩
    dsimp [ρ_meas]
    rw [withDensity_apply' _ Set.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hf_pad_int m) (ae_of_all _ (hf_pad_nn m)),
      hf_pad_mass_one m, ENNReal.ofReal_one]
  let K_ball : Set (Vec d) := Metric.closedBall (0 : Vec d) (3 * (d : ℝ))
  have hρ_compl_zero : ∀ m : ℕ, ρ_meas m K_ballᶜ = 0 := by
    intro m
    dsimp [ρ_meas]
    rw [withDensity_apply _ Metric.isClosed_closedBall.measurableSet.compl]
    suffices hzero : ∀ θ ∈ K_ballᶜ, ENNReal.ofReal (f_pad m θ) = 0 by
      exact (setLIntegral_eq_zero_iff Metric.isClosed_closedBall.measurableSet.compl
        ((hf_pad_meas m).ennreal_ofReal)).mpr (ae_of_all _ hzero)
    intro θ hθ_out
    have hnot_coord3 : ¬(∀ j : Fin d, |θ j| ≤ 3) := by
      intro hall3
      apply hθ_out
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖θ‖ ^ 2 ≤ (3 * (d : ℝ)) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        have h1 : ∑ j : Fin d, (θ j) ^ 2 ≤ ∑ _j : Fin d, (9 : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← sq_abs (θ j)]; nlinarith [hall3 j, abs_nonneg (θ j)]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
        nlinarith
      have h3d : (0 : ℝ) ≤ 3 * (d : ℝ) := by positivity
      nlinarith [norm_nonneg θ]
    have hnot_S : θ ∉ S_cube := fun hS => hnot_coord3 fun j => (hS j).trans (by norm_num)
    have hnot_B : θ ∉ B_aux := fun hB => hnot_coord3 fun j => by
      have hj := hB j trivial
      rw [abs_of_nonneg (by linarith [hj.1])]
      exact hj.2
    have hf0 : f_spec m θ = 0 := by
      have hG0 : G_env θ = 0 := by simp [G_env, hnot_S]
      linarith [(hf_bounds m θ).1, (hf_bounds m θ).2]
    simp [f_pad, hf0, hnot_B]
  let ρ_prob : ℕ → ProbabilityMeasure (Vec d) := fun m => ⟨ρ_meas m, hρ_isProb m⟩
  -- 3. Extract simultaneous convergent subsequence ψ = φ₁ ∘ φ₂
  obtain ⟨μ_lim, φ₁, hφ₁_mono, hμ_conv₁⟩ := CompactSpace.tendsto_subseq μ_prob
  have hS_tight_compact :
      IsCompact {p : ProbabilityMeasure (Vec d) | ∀ _ : ℕ, p K_ballᶜ ≤ (0 : ℝ≥0)} :=
    isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
      (u := fun _ => (0 : ℝ≥0)) (K := fun _ => K_ball) tendsto_const_nhds
      (fun _ => isCompact_closedBall (0 : Vec d) (3 * (d : ℝ)))
      (Or.inr monotone_const)
  have hρ_in_tight : ∀ k : ℕ,
      ρ_prob (φ₁ k) ∈ {p : ProbabilityMeasure (Vec d) | ∀ _ : ℕ, p K_ballᶜ ≤ (0 : ℝ≥0)} := by
    intro k _
    rw [← ENNReal.coe_le_coe, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    dsimp [ρ_prob]
    rw [hρ_compl_zero (φ₁ k)]
  obtain ⟨ρ_lim, -, φ₂, hφ₂_mono, hρ_conv⟩ :=
    hS_tight_compact.tendsto_subseq (x := fun k => ρ_prob (φ₁ k)) hρ_in_tight
  let ψ : ℕ → ℕ := φ₁ ∘ φ₂
  have hψ_mono : StrictMono ψ := hφ₁_mono.comp hφ₂_mono
  have hμ_conv : Tendsto (μ_prob ∘ ψ) atTop (nhds μ_lim) :=
    hμ_conv₁.comp hφ₂_mono.tendsto_atTop
  let μ : Measure (Config d n) := (μ_lim : Measure (Config d n))
  let ρ : Measure (Vec d) := (ρ_lim : Measure (Vec d))
  -- 4. Verify IsProbabilityMeasure, IsPeriodicLimit, and IsStationary for μ
  have hμ_isProb : IsProbabilityMeasure μ := inferInstance
  have hμ_local :
      LocalConverges
        (fun j => @periodicMeasure d n (Lseq (ψ j)) (hL_pos (ψ j)) (βseq (ψ j))) μ := by
    intro Λ f hf
    let F_bdd : Config d n →ᵇ ℝ :=
      BoundedContinuousFunction.mkOfCompact
        ⟨fun ω : Config d n => f (fun x : ↥Λ => ω x),
          hf.comp (continuous_pi fun x => continuous_apply x.1)⟩
    exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ_conv F_bdd
  have hμ_periodic : IsPeriodicLimit d n β μ := by
    refine ⟨fun j => Lseq (ψ j), fun j => βseq (ψ j), fun j => hL_pos (ψ j),
      fun j => (by dsimp only; have := hL4 (ψ j); omega),
      fun j => (hβseq_pos (ψ j)).le,
      hL_tendsto.comp hψ_mono.tendsto_atTop,
      hβseq_tendsto.comp hψ_mono.tendsto_atTop,
      hμ_local⟩
  have hμ_stat : IsStationary μ := by
    intro z
    have hcont_sh : Continuous (shiftSite (d := d) (n := n) z) :=
      continuous_pi fun x => continuous_apply (x + z)
    haveI : IsProbabilityMeasure (μ.map (shiftSite z)) :=
      ⟨by rw [Measure.map_apply hcont_sh.measurable MeasurableSet.univ, Set.preimage_univ,
        measure_univ]⟩
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    let f_sh : Config d n →ᵇ ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨fun ω => f (shiftSite z ω), f.continuous.comp hcont_sh⟩
    have hlim1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ_conv f_sh
    have hlim2 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ_conv f
    have heq_seq : ∀ j : ℕ,
        ∫ ω, f_sh ω ∂((μ_prob (ψ j) : Measure (Config d n))) =
          ∫ ω, f ω ∂((μ_prob (ψ j) : Measure (Config d n))) := by
      intro j
      dsimp [μ_prob, f_sh]
      letI := hL_pos (ψ j)
      have hst := periodicMeasure_isStationary d n (Lseq (ψ j)) (βseq (ψ j)) z
      have := (integral_map hcont_sh.aemeasurable f.continuous.aestronglyMeasurable
        (μ := periodicMeasure d n (Lseq (ψ j)) (βseq (ψ j)))).symm
      rwa [hst] at this
    have hlim1' : Tendsto
        (fun j : ℕ => ∫ ω, f ω ∂((μ_prob (ψ j) : Measure (Config d n))))
        atTop (nhds (∫ ω, f_sh ω ∂μ)) := hlim1.congr heq_seq
    have hint_eq : ∫ ω, f_sh ω ∂μ = ∫ ω, f ω ∂μ := tendsto_nhds_unique hlim1' hlim2
    rw [integral_map hcont_sh.aemeasurable f.continuous.aestronglyMeasurable]
    exact hint_eq
  -- 5. Construct L¹ spectral density g from ν = ρ.withDensity (ofReal ∘ χ)
  let μ_Gpad : Measure (Vec d) := volume.withDensity (fun θ => ENNReal.ofReal (G_pad θ))
  have hGpad_nn : ∀ θ : Vec d, 0 ≤ G_pad θ := fun θ =>
    add_nonneg (hG_nonneg θ) (Set.indicator_nonneg (fun _ _ => zero_le_one) θ)
  haveI : IsFiniteMeasure μ_Gpad := by
    refine ⟨?_⟩
    dsimp [μ_Gpad]
    rw [withDensity_apply' _ Set.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hG_pad_int (ae_of_all _ hGpad_nn)]
    exact ENNReal.ofReal_lt_top
  have hρ_le_Gpad : ∀ A : Set (Vec d), MeasurableSet A → ρ A ≤ μ_Gpad A := by
    have hclosed : ∀ F : Set (Vec d), IsClosed F → ρ F ≤ μ_Gpad F := by
      intro F hF
      have ht_ρ := HasOuterApproxClosed.tendsto_lintegral_apprSeq hF ρ
      have ht_G := HasOuterApproxClosed.tendsto_lintegral_apprSeq hF μ_Gpad
      refine le_of_tendsto_of_tendsto ht_ρ ht_G (Eventually.of_forall fun r => ?_)
      let φ_r : Vec d →ᵇ ℝ≥0 := hF.apprSeq r
      have hconv_r := ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hρ_conv φ_r
      refine le_of_tendsto' hconv_r fun j => ?_
      have hmono_meas : (ρ_meas (ψ j)) ≤ μ_Gpad :=
        withDensity_mono (ae_of_all _ fun θ => ENNReal.ofReal_le_ofReal (hf_pad_le_G (ψ j) θ))
      exact lintegral_mono' hmono_meas le_rfl
    intro A hA
    rw [hA.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top ρ A)]
    exact iSup_le fun F => iSup_le fun hFA => iSup_le fun hFc =>
      (hclosed F hFc).trans (measure_mono hFA)
  let ν : Measure (Vec d) := ρ.withDensity (fun θ => ENNReal.ofReal (χ θ))
  have hν_le_ρ : ∀ s : Set (Vec d), MeasurableSet s → ν s ≤ ρ s := by
    intro s hs
    dsimp [ν]
    rw [withDensity_apply _ hs]
    calc ∫⁻ θ in s, ENNReal.ofReal (χ θ) ∂ρ
        ≤ ∫⁻ _θ in s, (1 : ℝ≥0∞) ∂ρ :=
          lintegral_mono fun θ => by
            rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hχ_bounds θ).2
      _ = ρ s := by simp
  haveI : IsFiniteMeasure ν := by
    refine ⟨lt_of_le_of_lt (hν_le_ρ Set.univ MeasurableSet.univ) (measure_lt_top ρ Set.univ)⟩
  have hν_ac : ν ≪ volume := by
    intro s hs0
    let t := toMeasurable volume s
    have ht_meas : MeasurableSet t := measurableSet_toMeasurable volume s
    have ht0 : volume t = 0 := by rwa [measure_toMeasurable]
    have hμG_t : μ_Gpad t = 0 := by
      dsimp [μ_Gpad]
      rw [withDensity_apply _ ht_meas, Measure.restrict_eq_zero.mpr ht0, lintegral_zero_measure]
    have hν_t : ν t ≤ 0 :=
      (hν_le_ρ t ht_meas).trans ((hρ_le_Gpad t ht_meas).trans (le_of_eq hμG_t))
    exact measure_mono_null (subset_toMeasurable volume s) (le_antisymm hν_t zero_le)
  have hν_rn : volume.withDensity (ν.rnDeriv volume) = ν :=
    Measure.withDensity_rnDeriv_eq ν volume hν_ac
  let g_dens (θ : Vec d) : ℝ := (ν.rnDeriv volume θ).toReal
  have hg_nn : ∀ θ : Vec d, 0 ≤ g_dens θ := fun _ => ENNReal.toReal_nonneg
  have hg_int : Integrable g_dens volume := by
    have h := Measure.integrableOn_toReal_rnDeriv (μ := ν) (ν := (volume : Measure (Vec d)))
      (s := Set.univ) (measure_ne_top ν Set.univ)
    rwa [integrableOn_univ] at h
  have hν_compl_S : ν S_cubeᶜ = 0 := by
    let U₁ := S_cubeᶜ \ B_aux
    let U₂ := S_cubeᶜ ∩ B_aux
    have hU₁_meas : MeasurableSet U₁ := hS_closed.measurableSet.compl.diff hB_aux_meas
    have hU₂_meas : MeasurableSet U₂ := hS_closed.measurableSet.compl.inter hB_aux_meas
    have hU₁_zero : ν U₁ = 0 := by
      have hGpad_U₁ : μ_Gpad U₁ = 0 := by
        dsimp [μ_Gpad]
        rw [withDensity_apply _ hU₁_meas]
        refine (setLIntegral_eq_zero_iff hU₁_meas
          ((hG_meas.add (measurable_const.indicator hB_aux_meas)).ennreal_ofReal)).mpr ?_
        filter_upwards with θ hθ
        rcases hθ with ⟨hnotS, hnotB⟩
        rw [Set.mem_compl_iff] at hnotS
        simp [G_pad, G_env, hnotS, hnotB]
      exact le_antisymm
        ((hν_le_ρ U₁ hU₁_meas).trans ((hρ_le_Gpad U₁ hU₁_meas).trans (le_of_eq hGpad_U₁)))
        zero_le
    have hU₂_zero : ν U₂ = 0 := by
      dsimp [ν]
      rw [withDensity_apply _ hU₂_meas]
      refine (setLIntegral_eq_zero_iff hU₂_meas hχ_cont.measurable.ennreal_ofReal).mpr ?_
      filter_upwards with θ hθ
      rw [hχ_zero_on_B θ hθ.2, ENNReal.ofReal_zero]
    have hunion : S_cubeᶜ ⊆ U₁ ∪ U₂ := fun θ hθ => by
      by_cases hB : θ ∈ B_aux
      · exact Or.inr ⟨hθ, hB⟩
      · exact Or.inl ⟨hθ, hB⟩
    exact le_antisymm
      ((measure_mono hunion).trans ((measure_union_le U₁ U₂).trans (by simp [hU₁_zero, hU₂_zero])))
      zero_le
  have hg_zero_outside_S : ∀ᵐ (θ : Vec d) ∂volume, θ ∉ S_cube → g_dens θ = 0 := by
    have hrn_zero : ∫⁻ θ in S_cubeᶜ, ν.rnDeriv volume θ ∂volume = 0 := by
      rw [← withDensity_apply _ hS_closed.measurableSet.compl, hν_rn, hν_compl_S]
    have hae := (setLIntegral_eq_zero_iff hS_closed.measurableSet.compl
      (Measure.measurable_rnDeriv ν volume)).mp hrn_zero
    filter_upwards [hae] with θ hθ hnotS
    dsimp [g_dens]
    rw [hθ hnotS, ENNReal.toReal_zero]
  -- 6. Spectral convergence for bounded continuous test functions and twoPoint identity
  have hspec_tendsto : ∀ (Φ : Vec d → ℝ), Continuous Φ → (∀ θ, |Φ θ| ≤ 1) →
      Tendsto (fun j : ℕ => ∫ θ, Φ θ * f_spec (ψ j) θ ∂volume) atTop
        (nhds (∫ θ, Φ θ * g_dens θ ∂volume)) := by
    intro Φ hΦ_cont hΦ_le1
    let Ψ : Vec d →ᵇ ℝ :=
      BoundedContinuousFunction.mkOfBound ⟨fun θ => Φ θ * χ θ, hΦ_cont.mul hχ_cont⟩ 2 (fun x y => by
        dsimp only [ContinuousMap.coe_mk]
        rw [Real.dist_eq]
        have hx : |Φ x * χ x| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg (hχ_bounds x).1]
          exact mul_le_one₀ (hΦ_le1 x) (hχ_bounds x).1 (hχ_bounds x).2
        have hy : |Φ y * χ y| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg (hχ_bounds y).1]
          exact mul_le_one₀ (hΦ_le1 y) (hχ_bounds y).1 (hχ_bounds y).2
        linarith [abs_sub (Φ x * χ x) (Φ y * χ y)])
    have hconv_Ψ := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hρ_conv Ψ
    have hseq_eq : ∀ j : ℕ,
        ∫ θ, Ψ θ ∂((ρ_prob (ψ j) : Measure (Vec d))) = ∫ θ, Φ θ * f_spec (ψ j) θ ∂volume := by
      intro j
      dsimp [ρ_prob, ρ_meas, Ψ]
      rw [integral_withDensity_eq_integral_toReal_smul
        ((hf_pad_meas (ψ j)).ennreal_ofReal) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun θ => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hf_pad_nn (ψ j) θ), smul_eq_mul]
      calc f_pad (ψ j) θ * (Φ θ * χ θ) = Φ θ * (χ θ * f_pad (ψ j) θ) := by ring
        _ = Φ θ * f_spec (ψ j) θ := by rw [hχ_mul_f_pad]
    have hlim_eq : ∫ θ, Ψ θ ∂ρ = ∫ θ, Φ θ * g_dens θ ∂volume := by
      have h1 : ∫ θ, Φ θ ∂ν = ∫ θ, Ψ θ ∂ρ := by
        dsimp [ν, Ψ]
        rw [integral_withDensity_eq_integral_toReal_smul
          hχ_cont.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (ae_of_all _ fun θ => ?_)
        dsimp only
        rw [ENNReal.toReal_ofReal (hχ_bounds θ).1, smul_eq_mul, mul_comm]
      have h2 : ∫ θ, Φ θ ∂ν = ∫ θ, Φ θ * g_dens θ ∂volume := by
        conv_lhs => rw [← hν_rn]
        rw [integral_withDensity_eq_integral_toReal_smul
          (Measure.measurable_rnDeriv ν volume) (Measure.rnDeriv_lt_top ν volume)]
        refine integral_congr_ae (ae_of_all _ fun θ => ?_)
        dsimp [g_dens]
        rw [mul_comm]
      rw [← h1, h2]
    have hconv_Ψ' : Tendsto (fun j : ℕ => ∫ θ, Φ θ * f_spec (ψ j) θ ∂volume) atTop
        (nhds (∫ θ, Ψ θ ∂ρ)) := hconv_Ψ.congr fun j => hseq_eq j
    rwa [hlim_eq] at hconv_Ψ'
  have htwoPoint_eq : ∀ x : Site d,
      twoPoint μ x = ∫ θ, Real.cos (2 * Real.pi * inner ℝ θ (siteToVec x)) * g_dens θ ∂volume := by
    intro x
    let Φ_x (θ : Vec d) : ℝ := Real.cos (2 * Real.pi * inner ℝ θ (siteToVec x))
    have hΦ_cont : Continuous Φ_x :=
      Real.continuous_cos.comp (continuous_const.mul (continuous_id.inner continuous_const))
    have hΦ_le1 : ∀ θ, |Φ_x θ| ≤ 1 := fun _ => Real.abs_cos_le_one _
    --LHS limit: twoPoint (μ_prob (ψ j)) x → twoPoint μ x
    let F_two : Config d n →ᵇ ℝ :=
      BoundedContinuousFunction.mkOfCompact
        ⟨fun ω : Config d n => spinDot (ω 0) (ω x),
          continuous_spinDot.comp
            ((continuous_apply (0 : Site d) : Continuous fun ω : Config d n => ω 0).prodMk
              (continuous_apply x))⟩
    have hlhs_lim :
        Tendsto (fun j : ℕ =>
          letI := hL_pos (ψ j)
          twoPoint (periodicMeasure d n (Lseq (ψ j)) (βseq (ψ j))) x)
          atTop (nhds (twoPoint μ x)) :=
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ_conv F_two
    -- Voxel discretization error → 0
    let Cx : ℝ := Real.pi * ∑ i : Fin d, |(x i : ℝ)|
    have hvox_err : ∀ m : ℕ,
        letI := hL_pos m
        |(((Lseq m : ℝ) ^ d)⁻¹) *
            ∑ q ∈ Finset.univ.erase (0 : TorusSite d (Lseq m)),
              Φ_x (torusCenteredVec q) * cMode m q -
          ∫ θ, Φ_x θ * f_spec m θ ∂volume| ≤ Cx / (Lseq m : ℝ) := by
      intro m
      letI := hL_pos m
      have hL_posR : (0 : ℝ) < (Lseq m : ℝ) := by
        exact_mod_cast (show 0 < Lseq m by have := hL4 m; omega)
      let Sm := Finset.univ.erase (0 : TorusSite d (Lseq m))
      have hint_vox : ∀ q ∈ Sm,
          Integrable ((voxel q).indicator (fun θ => Φ_x θ * cMode m q)) volume := by
        intro q _
        refine (integrable_indicator_iff (measurableSet_voxel q)).mpr ?_
        have hfin : (volume : Measure (Vec d)) (voxel q) ≠ ∞ := by
          rw [volume_voxel q]; exact ENNReal.ofReal_ne_top
        exact Integrable.mono' (integrableOn_const (C := |cMode m q|) hfin)
          (hΦ_cont.mul continuous_const).aestronglyMeasurable.restrict
          (ae_of_all _ fun θ => by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_of_le_one_left (abs_nonneg _) (hΦ_le1 θ))
      have hint_sum :
          ∫ θ, Φ_x θ * f_spec m θ ∂volume =
            ∑ q ∈ Sm, ∫ θ in voxel q, Φ_x θ * cMode m q ∂volume := by
        have hfun : (fun θ => Φ_x θ * f_spec m θ) =
            fun θ => ∑ q ∈ Sm, (voxel q).indicator (fun u => Φ_x u * cMode m q) θ := by
          ext θ
          dsimp [f_spec, Sm]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          by_cases hθ : θ ∈ voxel q <;> simp [hθ]
        rw [hfun, integral_finset_sum _ hint_vox]
        refine Finset.sum_congr rfl fun q _ => integral_indicator (measurableSet_voxel q)
      have hdisc_sum :
          (((Lseq m : ℝ) ^ d)⁻¹) * ∑ q ∈ Sm, Φ_x (torusCenteredVec q) * cMode m q =
            ∑ q ∈ Sm, ∫ _θ in voxel q, Φ_x (torusCenteredVec q) * cMode m q ∂volume := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [setIntegral_const, smul_eq_mul, measureReal_def, volume_voxel q,
          ENNReal.toReal_ofReal (by positivity)]
      rw [hint_sum, hdisc_sum, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hq_bound : ∀ q ∈ Sm,
          |(∫ _θ in voxel q, Φ_x (torusCenteredVec q) * cMode m q ∂volume) -
              (∫ θ in voxel q, Φ_x θ * cMode m q ∂volume)| ≤
            (Cx / (Lseq m : ℝ)) * (((Lseq m : ℝ) ^ d)⁻¹ * cMode m q) := by
        intro q hq
        have hfin : (volume : Measure (Vec d)) (voxel q) ≠ ∞ := by
          rw [volume_voxel q]; exact ENNReal.ofReal_ne_top
        haveI : IsFiniteMeasure (volume.restrict (voxel q)) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact hfin.lt_top⟩
        rw [← integral_sub (integrableOn_const hfin)
          ((integrable_indicator_iff (measurableSet_voxel q)).mp (hint_vox q hq)),
          ← Real.norm_eq_abs]
        refine (norm_integral_le_of_norm_le_const (C := (Cx / (Lseq m : ℝ)) * cMode m q) ?_).trans ?_
        · refine (ae_restrict_iff' (measurableSet_voxel q)).mpr (ae_of_all _ fun θ hθ => ?_)
          rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (hcMode_nn m q)]
          refine mul_le_mul_of_nonneg_right ?_ (hcMode_nn m q)
          refine (abs_cos_sub_le _ _).trans ?_
          rw [← mul_sub, ← inner_sub_left, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
          rw [PiLp.inner_apply]
          calc 2 * Real.pi * |∑ i : Fin d, inner ℝ ((torusCenteredVec q - θ) i) ((siteToVec x) i)|
              ≤ 2 * Real.pi * ∑ i : Fin d, |((torusCenteredVec q) i - θ i) * (x i : ℝ)| := by
                refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
                  (by positivity)
                refine Finset.sum_le_sum fun i _ => ?_
                dsimp [siteToVec]
                simp [mul_comm]
            _ ≤ 2 * Real.pi * ∑ i : Fin d, (1 / (2 * (Lseq m : ℝ))) * |(x i : ℝ)| := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
                rw [abs_mul]
                refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
                have hi := hθ i trivial
                dsimp [torusCenteredVec]
                rw [abs_le]
                constructor <;> linarith [hi.1, hi.2]
            _ = Cx / (Lseq m : ℝ) := by
                dsimp [Cx]
                rw [← Finset.mul_sum]
                field_simp [hL_posR.ne']
        · rw [measureReal_def, Measure.restrict_apply_univ, volume_voxel q,
            ENNReal.toReal_ofReal (by positivity)]
          ring_nf
          exact le_rfl
      calc
        ∑ q ∈ Sm,
            |(∫ _θ in voxel q, Φ_x (torusCenteredVec q) * cMode m q ∂volume) -
              (∫ θ in voxel q, Φ_x θ * cMode m q ∂volume)|
            ≤ ∑ q ∈ Sm, (Cx / (Lseq m : ℝ)) * (((Lseq m : ℝ) ^ d)⁻¹ * cMode m q) :=
              Finset.sum_le_sum hq_bound
        _ = (Cx / (Lseq m : ℝ)) * (((Lseq m : ℝ) ^ d)⁻¹ * ∑ q ∈ Sm, cMode m q) := by
              rw [← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ (Cx / (Lseq m : ℝ)) * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ (by dsimp [Cx]; positivity)
              rw [← hcMode_sum m]
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact Finset.sum_le_univ_sum_of_nonneg fun q => hcMode_nn m q
        _ = Cx / (Lseq m : ℝ) := mul_one _
    -- Combine zero mode + nonzero sum = twoPoint on sequence ψ j
    have hseq_split : ∀ j : ℕ,
        (letI := hL_pos (ψ j)
         twoPoint (periodicMeasure d n (Lseq (ψ j)) (βseq (ψ j))) x) =
        c0_seq (ψ j) +
          ((((Lseq (ψ j) : ℝ) ^ d)⁻¹) *
            ∑ q ∈ Finset.univ.erase (0 : TorusSite d (Lseq (ψ j))),
              Φ_x (torusCenteredVec q) * cMode (ψ j) q -
            ∫ θ, Φ_x θ * f_spec (ψ j) θ ∂volume) +
          ∫ θ, Φ_x θ * f_spec (ψ j) θ ∂volume := by
      intro j
      letI := hL_pos (ψ j)
      rw [periodicMeasure_twoPoint_eq_fourier d n (Lseq (ψ j)) (βseq (ψ j)) x,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : TorusSite d (Lseq (ψ j)))),
        mul_add]
      have h0vec : torusCenteredVec (0 : TorusSite d (Lseq (ψ j))) = 0 := by
        ext i; simp [torusCenteredVec, centeredRatio]
      have hΦ0 : Φ_x (torusCenteredVec (0 : TorusSite d (Lseq (ψ j)))) = 1 := by
        dsimp [Φ_x]; rw [h0vec, inner_zero_left, mul_zero, Real.cos_zero]
      have hc0_eq : (((Lseq (ψ j) : ℝ) ^ d)⁻¹) * cMode (ψ j) 0 = c0_seq (ψ j) := by
        dsimp [cMode, c0_seq, torusZeroMode, Lseq]
        push_cast
        ring
      dsimp only [Φ_x] at hΦ0
      rw [hΦ0, one_mul]
      change (((Lseq (ψ j) : ℝ) ^ d)⁻¹) * cMode (ψ j) 0 +
          (((Lseq (ψ j) : ℝ) ^ d)⁻¹) *
            ∑ q ∈ Finset.univ.erase 0, Φ_x (torusCenteredVec q) * cMode (ψ j) q = _
      rw [hc0_eq]
      ring
    have herr_tendsto :
        Tendsto (fun j : ℕ =>
          (((Lseq (ψ j) : ℝ) ^ d)⁻¹) *
            ∑ q ∈ Finset.univ.erase (0 : TorusSite d (Lseq (ψ j))),
              Φ_x (torusCenteredVec q) * cMode (ψ j) q -
          ∫ θ, Φ_x θ * f_spec (ψ j) θ ∂volume) atTop (nhds 0) := by
      have hbound_lim : Tendsto (fun j : ℕ => Cx / (Lseq (ψ j) : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp (hL_tendsto.comp hψ_mono.tendsto_atTop))
      exact squeeze_zero_norm (fun j => by
        rw [Real.norm_eq_abs]; exact hvox_err (ψ j)) hbound_lim
    have hrhs_lim :
        Tendsto (fun j : ℕ =>
          c0_seq (ψ j) +
            ((((Lseq (ψ j) : ℝ) ^ d)⁻¹) *
              ∑ q ∈ Finset.univ.erase (0 : TorusSite d (Lseq (ψ j))),
                Φ_x (torusCenteredVec q) * cMode (ψ j) q -
              ∫ θ, Φ_x θ * f_spec (ψ j) θ ∂volume) +
            ∫ θ, Φ_x θ * f_spec (ψ j) θ ∂volume)
          atTop (nhds (∫ θ, Φ_x θ * g_dens θ ∂volume)) := by
      have h1 := (hc0_tendsto.comp hψ_mono.tendsto_atTop).add herr_tendsto
      simpa using h1.add (hspec_tendsto Φ_x hΦ_cont hΦ_le1)
    simp_rw [hseq_split] at hlhs_lim
    exact tendsto_nhds_unique hlhs_lim hrhs_lim
  -- 7. Riemann–Lebesgue: twoPoint μ x → 0 along Filter.cofinite
  have htwo_cofinite : Tendsto (fun x : Site d => twoPoint μ x) cofinite (nhds 0) := by
    have hrl := (tendsto_integral_exp_inner_smul_cocompact
      (fun θ : Vec d => (g_dens θ : ℂ))).comp (tendsto_siteToVec_cofinite (d := d))
    have hre_lim : Tendsto (fun x : Site d =>
        Complex.re (∫ θ : Vec d, 𝐞 (-inner ℝ θ (siteToVec x)) • (g_dens θ : ℂ) ∂volume))
        cofinite (nhds 0) := by
      simpa only [Complex.zero_re, Function.comp_def] using
        (Complex.continuous_re.tendsto 0).comp hrl
    refine hre_lim.congr fun x => ?_
    have hint_c : Integrable
        (fun θ : Vec d => 𝐞 (-inner ℝ θ (siteToVec x)) • (g_dens θ : ℂ)) volume := by
      have hcont_char : Continuous (fun θ : Vec d => 𝐞 (-inner ℝ θ (siteToVec x))) :=
        Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg
      have hint_gc : Integrable (fun θ : Vec d => (g_dens θ : ℂ)) volume :=
        Complex.ofRealCLM.integrable_comp hg_int
      refine Integrable.mono' hg_int
        (hcont_char.aestronglyMeasurable.smul hint_gc.aestronglyMeasurable)
        (ae_of_all _ fun θ => ?_)
      rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, norm_mul,
        Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (hg_nn θ)]
    change RCLike.re (∫ θ : Vec d, 𝐞 (-inner ℝ θ (siteToVec x)) • (g_dens θ : ℂ) ∂volume) =
      twoPoint μ x
    rw [← integral_re hint_c, htwoPoint_eq x]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    change (𝐞 (-inner ℝ θ (siteToVec x)) • (g_dens θ : ℂ)).re = _
    rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, Complex.mul_re,
      Complex.exp_ofReal_mul_I_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have hneg_arg : 2 * Real.pi * -inner ℝ θ (siteToVec x) =
        -(2 * Real.pi * inner ℝ θ (siteToVec x)) := by ring
    rw [hneg_arg, Real.cos_neg]
  -- 8. VanishingBlockSecondMoment μ via dominated convergence on boxKernel R θ * g_dens θ
  have hvanish_block : VanishingBlockSecondMoment μ := by
    unfold VanishingBlockSecondMoment
    have hcont_pair : ∀ a b : Site d,
        Continuous (fun ω : Config d n => spinDot (ω a) (ω b)) := fun a b =>
      continuous_spinDot.comp
        ((continuous_apply a : Continuous fun ω : Config d n => ω a).prodMk (continuous_apply b))
    have hblock_eq : ∀ R : ℕ,
        ∫ ω, ‖((box (d := d) R).card : ℝ)⁻¹ • ∑ x ∈ box (d := d) R, (ω x : Vec n)‖ ^ 2 ∂μ =
          ∫ θ, boxKernel R θ * g_dens θ ∂volume := by
      intro R
      have hpt_sq : ∀ ω : Config d n,
          ‖((box (d := d) R).card : ℝ)⁻¹ • ∑ x ∈ box (d := d) R, (ω x : Vec n)‖ ^ 2 =
            (((box (d := d) R).card : ℝ) ^ 2)⁻¹ *
              ∑ x ∈ box (d := d) R, ∑ y ∈ box (d := d) R, spinDot (ω x) (ω y) := by
        intro ω
        rw [← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right,
          sum_inner]
        simp_rw [inner_sum]
        change ((box (d := d) R).card : ℝ)⁻¹ * (((box (d := d) R).card : ℝ)⁻¹ *
            ∑ x ∈ box (d := d) R, ∑ y ∈ box (d := d) R, spinDot (ω x) (ω y)) = _
        ring
      simp_rw [hpt_sq]
      rw [integral_const_mul, integral_finset_sum _ fun x _ =>
        (continuous_finset_sum _ fun y _ => hcont_pair x y).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)]
      have hstat_pair : ∀ x y : Site d,
          ∫ ω, spinDot (ω x) (ω y) ∂μ = twoPoint μ (y - x) := by
        intro x y
        unfold twoPoint
        have hcont_sh : Continuous (shiftSite (d := d) (n := n) x) :=
          continuous_pi fun z => continuous_apply (z + x)
        calc ∫ ω, spinDot (ω x) (ω y) ∂μ
            = ∫ ω, spinDot (ω (0 + x)) (ω ((y - x) + x)) ∂μ := by
              simp [zero_add, sub_add_cancel]
          _ = ∫ ω', spinDot (ω' 0) (ω' (y - x)) ∂(μ.map (shiftSite x)) :=
              (integral_map hcont_sh.aemeasurable
                (hcont_pair 0 (y - x)).aestronglyMeasurable).symm
          _ = ∫ ω', spinDot (ω' 0) (ω' (y - x)) ∂μ := by rw [hμ_stat x]
      have hinner_sum : ∀ x ∈ box (d := d) R,
          ∫ ω, (∑ y ∈ box (d := d) R, spinDot (ω x) (ω y)) ∂μ =
            ∑ y ∈ box (d := d) R, twoPoint μ (y - x) := by
        intro x _
        rw [integral_finset_sum _ fun y _ =>
          (hcont_pair x y).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)]
        exact Finset.sum_congr rfl fun y _ => hstat_pair x y
      rw [Finset.sum_congr rfl hinner_sum]
      simp_rw [htwoPoint_eq]
      have hint_cos : ∀ z : Site d,
          Integrable (fun θ : Vec d =>
            Real.cos (2 * Real.pi * inner ℝ θ (siteToVec z)) * g_dens θ) volume := by
        intro z
        have hcont_c : Continuous (fun θ : Vec d =>
            Real.cos (2 * Real.pi * inner ℝ θ (siteToVec z))) :=
          Real.continuous_cos.comp (continuous_const.mul (continuous_id.inner continuous_const))
        refine Integrable.mono' hg_int
          (hcont_c.aestronglyMeasurable.mul hg_int.aestronglyMeasurable)
          (ae_of_all _ fun θ => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nn θ)]
        exact mul_le_of_le_one_left (hg_nn θ) (Real.abs_cos_le_one _)
      have hpull :
          (((box (d := d) R).card : ℝ) ^ 2)⁻¹ *
              ∑ x ∈ box (d := d) R, ∑ y ∈ box (d := d) R,
                ∫ θ, Real.cos (2 * Real.pi * inner ℝ θ (siteToVec (y - x))) * g_dens θ ∂volume =
            ∫ θ, ((((box (d := d) R).card : ℝ) ^ 2)⁻¹ *
              ∑ x ∈ box (d := d) R, ∑ y ∈ box (d := d) R,
                Real.cos (2 * Real.pi * inner ℝ θ (siteToVec (y - x)))) * g_dens θ ∂volume := by
        have h1 : ∀ x ∈ box (d := d) R,
            ∑ y ∈ box (d := d) R,
                ∫ θ, Real.cos (2 * Real.pi * inner ℝ θ (siteToVec (y - x))) * g_dens θ ∂volume =
              ∫ θ, (∑ y ∈ box (d := d) R,
                Real.cos (2 * Real.pi * inner ℝ θ (siteToVec (y - x))) * g_dens θ) ∂volume :=
          fun x _ => (integral_finset_sum _ fun y _ => hint_cos (y - x)).symm
        rw [Finset.sum_congr rfl h1,
          ← integral_finset_sum _ fun x _ => integrable_finset_sum _ fun y _ => hint_cos (y - x),
          ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun θ => ?_)
        dsimp only
        simp_rw [← Finset.sum_mul]
        ring
      rw [hpull]
      refine integral_congr_ae (ae_of_all _ fun θ => ?_)
      dsimp only
      rw [← boxKernel_eq_double_cos]
    simp_rw [hblock_eq]
    have hK_cont : ∀ R : ℕ, Continuous (boxKernel (d := d) R) := by
      intro R
      unfold boxKernel
      refine ((continuous_const.mul (continuous_finset_sum _ fun x _ =>
          Real.continuous_cos.comp (continuous_const.mul (continuous_id.inner continuous_const)))).pow 2).add
        ((continuous_const.mul (continuous_finset_sum _ fun x _ =>
          Real.continuous_sin.comp (continuous_const.mul (continuous_id.inner continuous_const)))).pow 2)
    have h0_ae : ∀ᵐ (θ : Vec d) ∂volume, θ ≠ 0 := by
      haveI : Nontrivial (Vec d) :=
        Module.nontrivial_of_finrank_pos (R := ℝ)
          (by rw [finrank_euclideanSpace_fin]; omega)
      rw [ae_iff]
      have hsub : {θ : Vec d | ¬θ ≠ 0} = ({0} : Set (Vec d)) := by ext θ; simp
      rw [hsub]
      exact measure_singleton (0 : Vec d)
    have hlim_ae : ∀ᵐ (θ : Vec d) ∂volume,
        Tendsto (fun R : ℕ => boxKernel R θ * g_dens θ) atTop (nhds 0) := by
      filter_upwards [hg_zero_outside_S, h0_ae] with θ hg_out hne0
      by_cases hS : θ ∈ S_cube
      · simpa using (tendsto_boxKernel_zero hS hne0).mul_const (g_dens θ)
      · simp [hg_out hS]
    have hdom := tendsto_integral_of_dominated_convergence
      (F := fun R (θ : Vec d) => boxKernel R θ * g_dens θ)
      (f := fun _ => (0 : ℝ))
      g_dens
      (fun R => (hK_cont R).aestronglyMeasurable.mul hg_int.aestronglyMeasurable)
      hg_int
      (fun R => ae_of_all _ fun θ => by
        rw [Real.norm_of_nonneg (mul_nonneg (boxKernel_bounds R θ).1 (hg_nn θ))]
        exact mul_le_of_le_one_left (hg_nn θ) (boxKernel_bounds R θ).2)
      hlim_ae
    simpa using hdom
  exact ⟨μ, hμ_isProb, hμ_stat, hμ_periodic, hvanish_block, htwo_cofinite⟩

/-- **Lemma 2.2 (`lem:frombelow`)**:
For `d ≥ 3`, `n ∈ {2, 3}`, and any unit `u : Spin n`:
1. `0 < β_c < ∞` (witnessed by `∃ β ≥ 0, 0 < m(β)` and `0 < β_c`).
2. For every `0 < β ≤ β_c`, there exists a stationary probability measure `μ` on `Config d n`
   satisfying `IsPeriodicLimit d n β μ`, `VanishingBlockSecondMoment μ`, and
   `Tendsto (fun x : Site d => twoPoint μ x) cofinite (nhds 0)`. -/
theorem lemma_2_2_from_below
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (u : Spin n) :
    let βc := betaC d n u
    (∃ β : ℝ, 0 ≤ β ∧ 0 < spontaneousMag d n β u) ∧
    0 < βc ∧
    ∀ β : ℝ, 0 < β → β ≤ βc →
      ∃ μ : Measure (Config d n),
        IsProbabilityMeasure μ ∧
        IsStationary μ ∧
        IsPeriodicLimit d n β μ ∧
        VanishingBlockSecondMoment μ ∧
        Tendsto (fun x : Site d => twoPoint μ x) cofinite (nhds 0) := by
  haveI : NeZero d := ⟨by omega⟩
  haveI : NeZero n := ⟨by rcases hn with rfl | rfl <;> omega⟩
  dsimp only
  have hlarge : ∃ β : ℝ, 0 ≤ β ∧ 0 < spontaneousMag d n β u :=
    large_beta_pos_mag d n hd u
  refine ⟨hlarge, ?_, ?_⟩
  · unfold betaC
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hlow_pos : (0 : ℝ) < 1 / (4 * (d : ℝ)) := by positivity
    refine lt_of_lt_of_le hlow_pos (le_csInf ?_ ?_)
    · rcases hlarge with ⟨β, hβ0, hβm⟩
      exact ⟨β, hβ0, hβm⟩
    · rintro β ⟨hβ0, hβm⟩
      by_contra hlt
      push_neg at hlt
      have hsmall : 2 * (d : ℝ) * β < 1 := by
        have h1 : 2 * (d : ℝ) * β < 2 * (d : ℝ) * (1 / (4 * (d : ℝ))) :=
          mul_lt_mul_of_pos_left hlt (by positivity)
        have h2 : 2 * (d : ℝ) * (1 / (4 * (d : ℝ))) = (1 : ℝ) / 2 := by
          field_simp [ne_of_gt hd_pos]
          ring
        linarith
      have hzero := small_beta_zero_mag d n β hβ0 hsmall u
      linarith
  · intro β hβ_pos hβ_le
    exact exists_critical_or_subcritical_state d n hd hn u β hβ_pos hβ_le

end Section2

end XYHeisenberg
