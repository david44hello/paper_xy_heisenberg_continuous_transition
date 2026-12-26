-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Data.Sym.Sym2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

/-!
# Planar Ginibre / Cosine Correlation Inequalities (Sections 3 and 7)

On a finite vertex set `V` with angle variables `θ : V → ℝ` integrated against the normalized
uniform measure on `[0, 2π]^V`, we prove via the two-replica Haar change of variables
`θ = φ + ψ`, `θ' = φ - ψ`:

1. **Planar Ginibre I (`planar_cos_mean_nonneg`)**: for nonnegative couplings `J_e ≥ 0`,
   `0 ≤ ⟨cos(k · θ)⟩_{J, 0}`.
2. **Planar Ginibre II (`planar_cos_cov_nonneg`)**: for nonnegative couplings `J_e ≥ 0`,
   `⟨cos(θ_e)⟩ ⟨cos(θ_f)⟩ ≤ ⟨cos(θ_e) cos(θ_f)⟩`.
3. **Planar Boundary-Angle Comparison (Section 7)**: for any prescribed exterior boundary
   angles `α`, integer charges `k : V → ℤ`, and phase shift `t : ℝ`,
   `|⟨cos(k · θ + t)⟩_{J, α}| ≤ ⟨cos(k · θ)⟩_{J, 0}`.
-/

noncomputable section

open MeasureTheory Classical Finset BigOperators
open scoped Real

namespace XYHeisenberg

section PlanarDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Normalized uniform measure on `[0, 2π]`. -/
def circleAngleLaw : Measure ℝ :=
  (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))

/-- Product uniform angle measure on `[0, 2π]^V`. -/
def angleProdMeasure (V : Type*) [Fintype V] : Measure (V → ℝ) :=
  Measure.pi (fun _ : V => circleAngleLaw)

/-- Unoriented edge cosine `cos(θ_u - θ_v)` on `e = s(u, v)`. -/
def edgeCos (θ : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v => Real.cos (θ u - θ v), fun u v => by
    dsimp; rw [← Real.cos_neg, neg_sub]⟩

/-- Planar XY energy with internal couplings `J` and boundary fields `h_v cos(θ_v - α_v)`. -/
def planarEnergy (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h α : V → ℝ) (θ : V → ℝ) : ℝ :=
  (∑ e ∈ E, J e * edgeCos θ e) + ∑ v : V, h v * Real.cos (θ v - α v)

/-- Partition function for planar angle spins. -/
def planarZ (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h α : V → ℝ) : ℝ :=
  ∫ θ, Real.exp (planarEnergy E J h α θ) ∂(angleProdMeasure V)

/-- Expectation in the finite-volume planar XY model. -/
def planarExpect (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h α : V → ℝ) (f : (V → ℝ) → ℝ) : ℝ :=
  (∫ θ, Real.exp (planarEnergy E J h α θ) * f θ ∂(angleProdMeasure V)) / planarZ E J h α

private abbrev S1 : Type := AddCircle (2 * Real.pi)

local instance fact_two_pi_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private def circleCos (z : S1) : ℝ :=
  Real.cos_periodic.lift z

private def circleSin (z : S1) : ℝ :=
  Real.sin_periodic.lift z

@[simp]
private lemma circleCos_coe (x : ℝ) : circleCos (x : S1) = Real.cos x := rfl

@[simp]
private lemma circleSin_coe (x : ℝ) : circleSin (x : S1) = Real.sin x := rfl

private lemma continuous_circleCos : Continuous circleCos :=
  Real.continuous_cos.quotient_liftOn' _

private lemma continuous_circleSin : Continuous circleSin :=
  Real.continuous_sin.quotient_liftOn' _

private lemma circleCos_neg (z : S1) : circleCos (-z) = circleCos z := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [← QuotientAddGroup.mk_neg, circleCos_coe, circleCos_coe, Real.cos_neg]

private lemma abs_circleCos_le_one (z : S1) : |circleCos z| ≤ 1 := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  exact Real.abs_cos_le_one x

private lemma abs_circleSin_le_one (z : S1) : |circleSin z| ≤ 1 := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  exact Real.abs_sin_le_one x

private lemma circleCos_sub_add_circleCos_add (a b : S1) :
    circleCos (a - b) + circleCos (a + b) = 2 * circleCos a * circleCos b := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective b
  rw [← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_add,
    circleCos_coe, circleCos_coe, circleCos_coe, circleCos_coe,
    Real.cos_sub, Real.cos_add]
  ring

private lemma circleCos_sub_sub_circleCos_add (a b : S1) :
    circleCos (a - b) - circleCos (a + b) = 2 * circleSin a * circleSin b := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective b
  rw [← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_add,
    circleCos_coe, circleCos_coe, circleSin_coe, circleSin_coe,
    Real.cos_sub, Real.cos_add]
  ring

private lemma coe_sum_zsmul {W : Type*} [Fintype W] (k : W → ℤ) (θ : W → ℝ) :
    ((∑ v : W, (k v : ℝ) * θ v : ℝ) : S1) = ∑ v : W, k v • (θ v : S1) := by
  let φ : ℝ →+ S1 := QuotientAddGroup.mk' _
  change φ (∑ v : W, (k v : ℝ) * θ v) = ∑ v : W, k v • φ (θ v)
  rw [map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← zsmul_eq_mul, map_zsmul]

local instance circleAngleLaw_isProb : IsProbabilityMeasure circleAngleLaw := by
  refine ⟨?_⟩
  rw [circleAngleLaw, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
    smul_eq_mul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
      ENNReal.ofReal_ne_top]

local instance angleProdMeasure_isProb (W : Type*) [Fintype W] :
    IsProbabilityMeasure (angleProdMeasure W) := by
  unfold angleProdMeasure
  infer_instance

private lemma measurePreserving_mk_circleAngleLaw :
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

private def torusMeasure (W : Type*) [Fintype W] : Measure (W → S1) :=
  Measure.pi (fun _ : W => AddCircle.haarAddCircle (T := 2 * Real.pi))

private instance torusMeasure_isProb (W : Type*) [Fintype W] :
    IsProbabilityMeasure (torusMeasure W) := by
  unfold torusMeasure
  infer_instance

private def toTorus {W : Type*} (θ : W → ℝ) : W → S1 :=
  fun v => (θ v : S1)

private lemma measurePreserving_toTorus (W : Type*) [Fintype W] :
    MeasurePreserving (toTorus (W := W)) (angleProdMeasure W) (torusMeasure W) :=
  measurePreserving_pi (fun _ : W => circleAngleLaw)
    (fun _ : W => AddCircle.haarAddCircle (T := 2 * Real.pi))
    (fun _ : W => measurePreserving_mk_circleAngleLaw)

private lemma integral_toTorus {W : Type*} [Fintype W] {f : (W → S1) → ℝ} (hf : Continuous f) :
    ∫ θ, f (toTorus θ) ∂(angleProdMeasure W) = ∫ z, f z ∂(torusMeasure W) := by
  have hmp := measurePreserving_toTorus W
  have hmap := integral_map (μ := angleProdMeasure W) hmp.measurable.aemeasurable
    (f := f) (by rw [hmp.map_eq]; exact hf.aestronglyMeasurable)
  rw [hmp.map_eq] at hmap
  exact hmap.symm

private lemma continuous_integrable_torus {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private def rot1d (p : S1 × S1) : S1 × S1 :=
  (p.1 - p.2, p.1 + p.2)

private lemma measurePreserving_rot1d :
    MeasurePreserving rot1d
      ((AddCircle.haarAddCircle (T := 2 * Real.pi)).prod
        (AddCircle.haarAddCircle (T := 2 * Real.pi)))
      ((AddCircle.haarAddCircle (T := 2 * Real.pi)).prod
        (AddCircle.haarAddCircle (T := 2 * Real.pi))) := by
  let σ : Measure S1 := AddCircle.haarAddCircle (T := 2 * Real.pi)
  let μ : Measure (S1 × S1) := σ.prod σ
  have hrot_cont : Continuous rot1d :=
    (continuous_fst.sub continuous_snd).prodMk (continuous_fst.add continuous_snd)
  have hrot_meas : Measurable rot1d := hrot_cont.measurable
  have hrot_surj : Function.Surjective rot1d := by
    rintro ⟨a, b⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective b
    refine ⟨((((x + y) / 2 : ℝ) : S1), (((y - x) / 2 : ℝ) : S1)), ?_⟩
    refine Prod.ext ?_ ?_
    · dsimp [rot1d]; rw [← QuotientAddGroup.mk_sub]; congr 1; ring
    · dsimp [rot1d]; rw [← QuotientAddGroup.mk_add]; congr 1; ring
  have hrot_add : ∀ p q : S1 × S1, rot1d (p + q) = rot1d p + rot1d q := by
    intro p q
    refine Prod.ext ?_ ?_ <;> dsimp [rot1d] <;> abel
  have hinv : Measure.IsAddLeftInvariant (μ.map rot1d) := by
    refine ⟨fun g => ?_⟩
    obtain ⟨x, rfl⟩ := hrot_surj g
    have hm1 : Measurable (rot1d x + ·) := (continuous_const.add continuous_id).measurable
    have hm2 : Measurable (x + ·) := (continuous_const.add continuous_id).measurable
    rw [Measure.map_map hm1 hrot_meas]
    have hcomp : (rot1d x + ·) ∘ rot1d = rot1d ∘ (x + ·) := by
      funext y
      simp only [Function.comp_apply, hrot_add]
    rw [hcomp, ← Measure.map_map hrot_meas hm2, map_add_left_eq_self μ x]
  refine ⟨hrot_meas, ?_⟩
  change μ.map rot1d = μ
  have h_smul := Measure.isAddInvariant_eq_smul_of_compactSpace (μ.map rot1d) μ
  have h_univ : (μ.map rot1d) Set.univ =
      (Measure.addHaarScalarFactor (μ.map rot1d) μ • μ) Set.univ :=
    congrArg (fun ν : Measure (S1 × S1) => ν Set.univ) h_smul
  rw [measure_univ, Measure.coe_nnreal_smul_apply, measure_univ, mul_one] at h_univ
  rw [h_smul, ← Measure.coe_nnreal_smul, ← h_univ, one_smul]

private lemma measurePreserving_twoReplica (W : Type*) [Fintype W] :
    MeasurePreserving (fun p : (W → S1) × (W → S1) => (p.1 - p.2, p.1 + p.2))
      ((torusMeasure W).prod (torusMeasure W))
      ((torusMeasure W).prod (torusMeasure W)) := by
  let σ : Measure S1 := AddCircle.haarAddCircle (T := 2 * Real.pi)
  have hE : MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow S1 S1 W)
      (Measure.pi fun _ : W => σ.prod σ) ((torusMeasure W).prod (torusMeasure W)) :=
    measurePreserving_arrowProdEquivProdArrow S1 S1 W (fun _ => σ) (fun _ => σ)
  have hPi : MeasurePreserving (fun (f : W → S1 × S1) (v : W) => rot1d (f v))
      (Measure.pi fun _ : W => σ.prod σ) (Measure.pi fun _ : W => σ.prod σ) :=
    measurePreserving_pi _ _ (fun _ => measurePreserving_rot1d)
  have hcomp : ((MeasurableEquiv.arrowProdEquivProdArrow S1 S1 W : (W → S1 × S1) → _) ∘
      (fun (f : W → S1 × S1) (v : W) => rot1d (f v)) ∘
      (MeasurableEquiv.arrowProdEquivProdArrow S1 S1 W).symm) =
      fun p : (W → S1) × (W → S1) => (p.1 - p.2, p.1 + p.2) := by
    funext p
    exact Prod.ext (funext fun _ => rfl) (funext fun _ => rfl)
  rw [← hcomp]
  exact (hE.comp hPi).comp hE.symm

private lemma integral_twoReplica {W : Type*} [Fintype W]
    {K : (W → S1) × (W → S1) → ℝ} (hK : Continuous K) :
    ∫ p, K p ∂((torusMeasure W).prod (torusMeasure W)) =
      ∫ p, K (p.1 - p.2, p.1 + p.2) ∂((torusMeasure W).prod (torusMeasure W)) := by
  have hmp := measurePreserving_twoReplica W
  have hmap := integral_map (μ := (torusMeasure W).prod (torusMeasure W))
    hmp.measurable.aemeasurable (f := K) (by rw [hmp.map_eq]; exact hK.aestronglyMeasurable)
  rw [hmp.map_eq] at hmap
  exact hmap

private def torusEdgeCos {W : Type*} (z : W → S1) : Sym2 W → ℝ :=
  Sym2.lift ⟨fun u v => circleCos (z u - z v), fun u v => by
    dsimp; rw [← circleCos_neg, neg_sub]⟩

private lemma continuous_torusEdgeCos {W : Type*} (e : Sym2 W) :
    Continuous (fun z : W → S1 => torusEdgeCos z e) := by
  refine Sym2.ind (fun u v => ?_) e
  exact continuous_circleCos.comp ((continuous_apply u).sub (continuous_apply v))

private lemma abs_torusEdgeCos_le_one {W : Type*} (z : W → S1) (e : Sym2 W) :
    |torusEdgeCos z e| ≤ 1 := by
  refine Sym2.ind (fun u v => ?_) e
  exact abs_circleCos_le_one (z u - z v)

private lemma torusEdgeCos_toTorus {W : Type*} (θ : W → ℝ) (e : Sym2 W) :
    torusEdgeCos (toTorus θ) e = edgeCos θ e := by
  refine Sym2.ind (fun u v => ?_) e
  change circleCos ((θ u : S1) - (θ v : S1)) = Real.cos (θ u - θ v)
  rw [← QuotientAddGroup.mk_sub, circleCos_coe]

private lemma torusEdgeCos_sub_add_torusEdgeCos_add {W : Type*} (z w : W → S1) (e : Sym2 W) :
    torusEdgeCos (z - w) e + torusEdgeCos (z + w) e = 2 * torusEdgeCos z e * torusEdgeCos w e := by
  refine Sym2.ind (fun u v => ?_) e
  change circleCos ((z u - w u) - (z v - w v)) + circleCos ((z u + w u) - (z v + w v)) =
    2 * circleCos (z u - z v) * circleCos (w u - w v)
  have h1 : (z u - w u) - (z v - w v) = (z u - z v) - (w u - w v) := by abel
  have h2 : (z u + w u) - (z v + w v) = (z u - z v) + (w u - w v) := by abel
  rw [h1, h2]
  exact circleCos_sub_add_circleCos_add (z u - z v) (w u - w v)

private def torusEnergy (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h α : V → ℝ) (z : V → S1) : ℝ :=
  (∑ e ∈ E, J e * torusEdgeCos z e) + ∑ v : V, h v * circleCos (z v - (α v : S1))

omit [DecidableEq V] in
private lemma continuous_torusEnergy (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h α : V → ℝ) :
    Continuous (torusEnergy E J h α) := by
  refine (continuous_finsetSum E fun e _ =>
    continuous_const.mul (continuous_torusEdgeCos e)).add ?_
  refine continuous_finsetSum Finset.univ fun v _ => continuous_const.mul ?_
  exact continuous_circleCos.comp ((continuous_apply v).sub continuous_const)

omit [DecidableEq V] in
private lemma torusEnergy_toTorus (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h α : V → ℝ)
    (θ : V → ℝ) :
    torusEnergy E J h α (toTorus θ) = planarEnergy E J h α θ := by
  unfold torusEnergy planarEnergy
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [torusEdgeCos_toTorus]
  · refine Finset.sum_congr rfl fun v _ => ?_
    change h v * circleCos ((θ v : S1) - (α v : S1)) = h v * Real.cos (θ v - α v)
    rw [← QuotientAddGroup.mk_sub, circleCos_coe]

omit [DecidableEq V] in
private lemma planarZ_eq_torus (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h α : V → ℝ) :
    planarZ E J h α = ∫ z, Real.exp (torusEnergy E J h α z) ∂(torusMeasure V) := by
  unfold planarZ
  have hfun : (fun θ : V → ℝ => Real.exp (planarEnergy E J h α θ)) =
      fun θ => (fun z => Real.exp (torusEnergy E J h α z)) (toTorus θ) := by
    funext θ
    dsimp only
    rw [torusEnergy_toTorus]
  rw [hfun]
  exact integral_toTorus (Real.continuous_exp.comp (continuous_torusEnergy E J h α))

omit [DecidableEq V] in
private lemma planarZ_pos (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h α : V → ℝ) :
    0 < planarZ E J h α := by
  rw [planarZ_eq_torus]
  exact integral_exp_pos
    (continuous_integrable_torus (Real.continuous_exp.comp (continuous_torusEnergy E J h α)))

private def energyBasisCoupling (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ) :
    ↥E ⊕ V → ℝ
  | Sum.inl e => 2 * J e.1
  | Sum.inr v => 2 * h v

private def energyBasisFun (E : Finset (Sym2 V)) (α : V → ℝ) :
    ↥E ⊕ V → (V → S1) → ℝ
  | Sum.inl e => fun z => torusEdgeCos z e.1
  | Sum.inr v => fun z => circleCos (z v - ((α v / 2 : ℝ) : S1))

omit [Fintype V] [DecidableEq V] in
private lemma energyBasisCoupling_nonneg (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (hh : ∀ v, 0 ≤ h v) (i : ↥E ⊕ V) :
    0 ≤ energyBasisCoupling E J h i := by
  cases i with
  | inl e => exact mul_nonneg zero_le_two (hJ e.1 e.2)
  | inr v => exact mul_nonneg zero_le_two (hh v)

omit [Fintype V] [DecidableEq V] in
private lemma continuous_energyBasisFun (E : Finset (Sym2 V)) (α : V → ℝ) (i : ↥E ⊕ V) :
    Continuous (energyBasisFun E α i) := by
  cases i with
  | inl e => exact continuous_torusEdgeCos e.1
  | inr v => exact continuous_circleCos.comp ((continuous_apply v).sub continuous_const)

omit [Fintype V] [DecidableEq V] in
private lemma abs_energyBasisFun_le_one (E : Finset (Sym2 V)) (α : V → ℝ)
    (i : ↥E ⊕ V) (z : V → S1) :
    |energyBasisFun E α i z| ≤ 1 := by
  cases i with
  | inl e => exact abs_torusEdgeCos_le_one z e.1
  | inr v => exact abs_circleCos_le_one _

omit [DecidableEq V] in
private lemma torusEnergy_sub_add_torusEnergy_add
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h α : V → ℝ) (z w : V → S1) :
    torusEnergy E J h 0 (z - w) + torusEnergy E J h α (z + w) =
      ∑ i : ↥E ⊕ V,
        energyBasisCoupling E J h i * energyBasisFun E α i z * energyBasisFun E α i w := by
  unfold torusEnergy
  rw [Fintype.sum_sum_type]
  dsimp [energyBasisCoupling, energyBasisFun]
  rw [Finset.sum_attach E (fun e => 2 * J e * torusEdgeCos z e * torusEdgeCos w e)]
  have h_edges :
      (∑ e ∈ E, J e * torusEdgeCos (z - w) e) + (∑ e ∈ E, J e * torusEdgeCos (z + w) e) =
        ∑ e ∈ E, 2 * J e * torusEdgeCos z e * torusEdgeCos w e := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    have he := torusEdgeCos_sub_add_torusEdgeCos_add z w e
    calc J e * torusEdgeCos (z - w) e + J e * torusEdgeCos (z + w) e
      _ = J e * (torusEdgeCos (z - w) e + torusEdgeCos (z + w) e) := by ring
      _ = J e * (2 * torusEdgeCos z e * torusEdgeCos w e) := by rw [he]
      _ = 2 * J e * torusEdgeCos z e * torusEdgeCos w e := by ring
  have h_verts :
      (∑ v : V, h v * circleCos ((z - w) v - ((0 : V → ℝ) v : S1))) +
          (∑ v : V, h v * circleCos ((z + w) v - (α v : S1))) =
        ∑ v : V, 2 * h v * circleCos (z v - ((α v / 2 : ℝ) : S1)) *
          circleCos (w v - ((α v / 2 : ℝ) : S1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    let c : S1 := ((α v / 2 : ℝ) : S1)
    have hc2 : (α v : S1) = c + c := by
      dsimp [c]
      rw [← QuotientAddGroup.mk_add, add_halves]
    have h0 : ((0 : V → ℝ) v : S1) = 0 := rfl
    have ha : (z - w) v - ((0 : V → ℝ) v : S1) = (z v - c) - (w v - c) := by
      rw [h0]
      change (z v - w v) - 0 = (z v - c) - (w v - c)
      abel
    have hb : (z + w) v - (α v : S1) = (z v - c) + (w v - c) := by
      rw [hc2]
      change (z v + w v) - (c + c) = (z v - c) + (w v - c)
      abel
    rw [ha, hb]
    have hv := circleCos_sub_add_circleCos_add (z v - c) (w v - c)
    calc h v * circleCos ((z v - c) - (w v - c)) + h v * circleCos ((z v - c) + (w v - c))
      _ = h v * (circleCos ((z v - c) - (w v - c)) + circleCos ((z v - c) + (w v - c))) := by ring
      _ = h v * (2 * circleCos (z v - c) * circleCos (w v - c)) := by rw [hv]
      _ = 2 * h v * circleCos (z v - c) * circleCos (w v - c) := by ring
  rw [add_add_add_comm, h_edges]
  exact congrArg (_ + ·) h_verts

omit [DecidableEq V] in
private lemma exp_bilinear_kernel_nonneg {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    (g : ι → (V → S1) → ℝ) (hg_cont : ∀ i, Continuous (g i)) (hg_le : ∀ i z, |g i z| ≤ 1)
    (F : (V → S1) → ℝ) (hF_cont : Continuous F) (hF_le : ∀ z, |F z| ≤ 1) :
    0 ≤ ∫ p : (V → S1) × (V → S1),
      Real.exp (∑ i : ι, c i * g i p.1 * g i p.2) * (F p.1 * F p.2)
        ∂((torusMeasure V).prod (torusMeasure V)) := by
  let μT : Measure (V → S1) := torusMeasure V
  let ν : Measure ((V → S1) × (V → S1)) := μT.prod μT
  let X : (V → S1) × (V → S1) → ℝ := fun p => ∑ i : ι, c i * g i p.1 * g i p.2
  let B : ℝ := ∑ i : ι, c i
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun i _ => hc i
  have hX_cont : Continuous X :=
    continuous_finsetSum Finset.univ fun i _ =>
      (continuous_const.mul ((hg_cont i).comp continuous_fst)).mul
        ((hg_cont i).comp continuous_snd)
  have hX_le : ∀ p, |X p| ≤ B := by
    intro p
    calc |∑ i : ι, c i * g i p.1 * g i p.2|
      _ ≤ ∑ i : ι, |c i * g i p.1 * g i p.2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ι, c i := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (hc i)]
        have h1 : c i * |g i p.1| ≤ c i * 1 := mul_le_mul_of_nonneg_left (hg_le i p.1) (hc i)
        have h2 : (c i * |g i p.1|) * |g i p.2| ≤ (c i * 1) * 1 :=
          mul_le_mul h1 (hg_le i p.2) (abs_nonneg _) (by linarith [hc i])
        linarith
  have hFF_le : ∀ p : (V → S1) × (V → S1), |F p.1 * F p.2| ≤ 1 := by
    intro p
    rw [abs_mul]
    calc |F p.1| * |F p.2|
      _ ≤ 1 * 1 := mul_le_mul (hF_le p.1) (hF_le p.2) (abs_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  let Fn : ℕ → (V → S1) × (V → S1) → ℝ :=
    fun n p => (X p ^ n / (Nat.factorial n : ℝ)) * (F p.1 * F p.2)
  have hFn_cont : ∀ n : ℕ, Continuous (Fn n) := fun n =>
    ((hX_cont.pow n).div_const _).mul
      ((hF_cont.comp continuous_fst).mul (hF_cont.comp continuous_snd))
  have hFn_bound : ∀ n : ℕ, ∀ p, ‖Fn n p‖ ≤ B ^ n / (Nat.factorial n : ℝ) := by
    intro n p
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.factorial n))]
    have hpow : |X p| ^ n ≤ B ^ n := pow_le_pow_left₀ (abs_nonneg _) (hX_le p) n
    have hdiv : |X p| ^ n / (Nat.factorial n : ℝ) ≤ B ^ n / (Nat.factorial n : ℝ) :=
      div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _)
    calc (|X p| ^ n / (Nat.factorial n : ℝ)) * |F p.1 * F p.2|
      _ ≤ (B ^ n / (Nat.factorial n : ℝ)) * 1 :=
        mul_le_mul hdiv (hFF_le p) (abs_nonneg _)
          (div_nonneg (pow_nonneg hB_nonneg n) (Nat.cast_nonneg _))
      _ = B ^ n / (Nat.factorial n : ℝ) := mul_one _
  have hFn_hasSum : ∀ p, HasSum (fun n : ℕ => Fn n p) (Real.exp (X p) * (F p.1 * F p.2)) := by
    intro p
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (X p)).mul_right (F p.1 * F p.2)
  have hFn_int_nonneg : ∀ n : ℕ, 0 ≤ ∫ p, Fn n p ∂ν := by
    intro n
    dsimp only [Fn, X]
    simp_rw [Fintype.sum_pow, Finset.sum_div, Finset.sum_mul]
    rw [integral_finsetSum (s := (Finset.univ : Finset (Fin n → ι)))
      (f := fun (f : Fin n → ι) (p : (V → S1) × (V → S1)) =>
        (∏ r : Fin n, c (f r) * g (f r) p.1 * g (f r) p.2) / (Nat.factorial n : ℝ) *
          (F p.1 * F p.2))
      (fun f _ => continuous_integrable_torus
        (((continuous_finsetProd Finset.univ fun r _ =>
          (continuous_const.mul ((hg_cont (f r)).comp continuous_fst)).mul
            ((hg_cont (f r)).comp continuous_snd)).div_const _).mul
          ((hF_cont.comp continuous_fst).mul (hF_cont.comp continuous_snd))))]
    refine Finset.sum_nonneg fun f _ => ?_
    let Cf : ℝ := (∏ r : Fin n, c (f r)) / (Nat.factorial n : ℝ)
    let Gf : (V → S1) → ℝ := fun z => (∏ r : Fin n, g (f r) z) * F z
    have hterm : (fun p : (V → S1) × (V → S1) =>
        ((∏ r : Fin n, (c (f r) * g (f r) p.1 * g (f r) p.2)) / (Nat.factorial n : ℝ)) *
          (F p.1 * F p.2)) = fun p => Cf * (Gf p.1 * Gf p.2) := by
      funext p
      dsimp only [Cf, Gf]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      ring
    rw [hterm, integral_const_mul, integral_prod_mul]
    exact mul_nonneg
      (div_nonneg (Finset.prod_nonneg fun r _ => hc (f r)) (Nat.cast_nonneg _))
      (mul_self_nonneg _)
  have h_int_hasSum : HasSum (fun n : ℕ => ∫ p, Fn n p ∂ν)
      (∫ p, Real.exp (X p) * (F p.1 * F p.2) ∂ν) :=
    hasSum_integral_of_dominated_convergence
      (fun n _ => B ^ n / (Nat.factorial n : ℝ))
      (fun n => (hFn_cont n).aestronglyMeasurable)
      (fun n => Filter.Eventually.of_forall (hFn_bound n))
      (Filter.Eventually.of_forall fun _ => (NormedSpace.expSeries_div_hasSum_exp B).summable)
      (integrable_const _)
      (Filter.Eventually.of_forall hFn_hasSum)
  rw [← h_int_hasSum.tsum_eq]
  exact tsum_nonneg hFn_int_nonneg

omit [DecidableEq V] in
private lemma planar_fourier_boundary_le_aligned_one_side
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h α : V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (hh : ∀ v, 0 ≤ h v) (k : V → ℤ) (t : ℝ) :
    planarExpect E J h α (fun θ => Real.cos ((∑ v : V, (k v : ℝ) * θ v) + t)) ≤
      planarExpect E J h 0 (fun θ => Real.cos (∑ v : V, (k v : ℝ) * θ v)) := by
  let μT : Measure (V → S1) := torusMeasure V
  let ν : Measure ((V → S1) × (V → S1)) := μT.prod μT
  let e₀ : (V → S1) → ℝ := fun z => Real.exp (torusEnergy E J h 0 z)
  let eα : (V → S1) → ℝ := fun z => Real.exp (torusEnergy E J h α z)
  let obs₀ : (V → S1) → ℝ := fun z => circleCos (∑ v : V, k v • z v)
  let obsα : (V → S1) → ℝ := fun z => circleCos ((∑ v : V, k v • z v) + (t : S1))
  have he₀_cont : Continuous e₀ := Real.continuous_exp.comp (continuous_torusEnergy E J h 0)
  have heα_cont : Continuous eα := Real.continuous_exp.comp (continuous_torusEnergy E J h α)
  have hS_cont : Continuous (fun z : V → S1 => ∑ v : V, k v • z v) :=
    continuous_finsetSum Finset.univ fun v _ => (continuous_zsmul (k v)).comp (continuous_apply v)
  have hobs₀_cont : Continuous obs₀ := continuous_circleCos.comp hS_cont
  have hobsα_cont : Continuous obsα := continuous_circleCos.comp (hS_cont.add continuous_const)
  have hZ₀_eq : planarZ E J h 0 = ∫ z, e₀ z ∂μT := planarZ_eq_torus E J h 0
  have hZα_eq : planarZ E J h α = ∫ z, eα z ∂μT := planarZ_eq_torus E J h α
  have hB_eq : (∫ θ, Real.exp (planarEnergy E J h 0 θ) *
      Real.cos (∑ v : V, (k v : ℝ) * θ v) ∂(angleProdMeasure V)) =
      ∫ z, e₀ z * obs₀ z ∂μT := by
    have hfun : (fun θ : V → ℝ => Real.exp (planarEnergy E J h 0 θ) *
        Real.cos (∑ v : V, (k v : ℝ) * θ v)) =
        fun θ => (fun z => e₀ z * obs₀ z) (toTorus θ) := by
      funext θ
      dsimp [e₀, obs₀, toTorus]
      rw [torusEnergy_toTorus, ← coe_sum_zsmul, circleCos_coe]
    rw [hfun]
    exact integral_toTorus (he₀_cont.mul hobs₀_cont)
  have hA_eq : (∫ θ, Real.exp (planarEnergy E J h α θ) *
      Real.cos ((∑ v : V, (k v : ℝ) * θ v) + t) ∂(angleProdMeasure V)) =
      ∫ z, eα z * obsα z ∂μT := by
    have hfun : (fun θ : V → ℝ => Real.exp (planarEnergy E J h α θ) *
        Real.cos ((∑ v : V, (k v : ℝ) * θ v) + t)) =
        fun θ => (fun z => eα z * obsα z) (toTorus θ) := by
      funext θ
      dsimp [eα, obsα, toTorus]
      rw [torusEnergy_toTorus, ← coe_sum_zsmul, ← QuotientAddGroup.mk_add, circleCos_coe]
    rw [hfun]
    exact integral_toTorus (heα_cont.mul hobsα_cont)
  let K : (V → S1) × (V → S1) → ℝ := fun p =>
    Real.exp (torusEnergy E J h 0 p.1 + torusEnergy E J h α p.2) * (obs₀ p.1 - obsα p.2)
  have h_diff : (∫ z, e₀ z * obs₀ z ∂μT) * (∫ w, eα w ∂μT) -
      (∫ z, e₀ z ∂μT) * (∫ w, eα w * obsα w ∂μT) = ∫ p, K p ∂ν := by
    rw [← integral_prod_mul (fun z => e₀ z * obs₀ z) eα,
      ← integral_prod_mul e₀ (fun w => eα w * obsα w)]
    have hi1 : Integrable (fun p : (V → S1) × (V → S1) => (e₀ p.1 * obs₀ p.1) * eα p.2) ν :=
      continuous_integrable_torus (((he₀_cont.mul hobs₀_cont).comp continuous_fst).mul
        (heα_cont.comp continuous_snd))
    have hi2 : Integrable (fun p : (V → S1) × (V → S1) => e₀ p.1 * (eα p.2 * obsα p.2)) ν :=
      continuous_integrable_torus ((he₀_cont.comp continuous_fst).mul
        ((heα_cont.mul hobsα_cont).comp continuous_snd))
    rw [← integral_sub hi1 hi2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp [K, e₀, eα]
    rw [Real.exp_add]
    ring
  have hK_cont : Continuous K :=
    (Real.continuous_exp.comp (((continuous_torusEnergy E J h 0).comp continuous_fst).add
      ((continuous_torusEnergy E J h α).comp continuous_snd))).mul
      ((hobs₀_cont.comp continuous_fst).sub (hobsα_cont.comp continuous_snd))
  let F : (V → S1) → ℝ := fun z => circleSin ((∑ v : V, k v • z v) + ((t / 2 : ℝ) : S1))
  have hF_cont : Continuous F := continuous_circleSin.comp (hS_cont.add continuous_const)
  have hobs_id : ∀ z w : V → S1, obs₀ (z - w) - obsα (z + w) = 2 * F z * F w := by
    intro z w
    let S : (V → S1) → S1 := fun u => ∑ v : V, k v • u v
    let c : S1 := ((t / 2 : ℝ) : S1)
    have hc2 : (t : S1) = c + c := by
      dsimp [c]
      rw [← QuotientAddGroup.mk_add, add_halves]
    have hS_sub : S (z - w) = S z - S w := by
      dsimp only [S]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      exact smul_sub (k v) (z v) (w v)
    have hS_add : S (z + w) = S z + S w := by
      dsimp only [S]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      exact smul_add (k v) (z v) (w v)
    change circleCos (S (z - w)) - circleCos (S (z + w) + (t : S1)) =
      2 * circleSin (S z + c) * circleSin (S w + c)
    have ha : S (z - w) = (S z + c) - (S w + c) := by rw [hS_sub]; abel
    have hb : S (z + w) + (t : S1) = (S z + c) + (S w + c) := by rw [hS_add, hc2]; abel
    rw [ha, hb]
    exact circleCos_sub_sub_circleCos_add (S z + c) (S w + c)
  have hK_rot : (fun p : (V → S1) × (V → S1) => K (p.1 - p.2, p.1 + p.2)) =
      fun p => 2 * (Real.exp (∑ i : ↥E ⊕ V,
        energyBasisCoupling E J h i * energyBasisFun E α i p.1 * energyBasisFun E α i p.2) *
          (F p.1 * F p.2)) := by
    funext p
    dsimp [K]
    rw [torusEnergy_sub_add_torusEnergy_add, hobs_id]
    ring
  have h_nonneg : 0 ≤ (∫ z, e₀ z * obs₀ z ∂μT) * (∫ w, eα w ∂μT) -
      (∫ z, e₀ z ∂μT) * (∫ w, eα w * obsα w ∂μT) := by
    rw [h_diff, integral_twoReplica hK_cont, hK_rot, integral_const_mul]
    exact mul_nonneg zero_le_two
      (exp_bilinear_kernel_nonneg
        (energyBasisCoupling E J h) (energyBasisCoupling_nonneg E J h hJ hh)
        (energyBasisFun E α) (continuous_energyBasisFun E α) (abs_energyBasisFun_le_one E α)
        F hF_cont (fun _ => abs_circleSin_le_one _))
  have hZ₀_pos : 0 < planarZ E J h 0 := planarZ_pos E J h 0
  have hZα_pos : 0 < planarZ E J h α := planarZ_pos E J h α
  unfold planarExpect
  have h1 : ((∫ θ, Real.exp (planarEnergy E J h α θ) *
      Real.cos ((∑ v : V, (k v : ℝ) * θ v) + t) ∂(angleProdMeasure V)) / planarZ E J h α) *
      (planarZ E J h α * planarZ E J h 0) =
      (∫ z, e₀ z ∂μT) * (∫ w, eα w * obsα w ∂μT) := by
    rw [← mul_assoc, div_mul_cancel₀ _ hZα_pos.ne', hA_eq, hZ₀_eq, mul_comm]
  have h2 : ((∫ θ, Real.exp (planarEnergy E J h 0 θ) *
      Real.cos (∑ v : V, (k v : ℝ) * θ v) ∂(angleProdMeasure V)) / planarZ E J h 0) *
      (planarZ E J h α * planarZ E J h 0) =
      (∫ z, e₀ z * obs₀ z ∂μT) * (∫ w, eα w ∂μT) := by
    rw [mul_comm (planarZ E J h α) (planarZ E J h 0), ← mul_assoc,
      div_mul_cancel₀ _ hZ₀_pos.ne', hB_eq, hZα_eq]
  refine le_of_mul_le_mul_right ?_ (mul_pos hZα_pos hZ₀_pos)
  linarith

omit [DecidableEq V] in
private lemma planar_fourier_boundary_le_aligned_aux
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h α : V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (hh : ∀ v, 0 ≤ h v) (k : V → ℤ) (t : ℝ) :
    |planarExpect E J h α (fun θ => Real.cos ((∑ v : V, (k v : ℝ) * θ v) + t))| ≤
      planarExpect E J h 0 (fun θ => Real.cos (∑ v : V, (k v : ℝ) * θ v)) := by
  refine abs_le'.mpr ⟨planar_fourier_boundary_le_aligned_one_side E J h α hJ hh k t, ?_⟩
  have hshift : planarExpect E J h α
      (fun θ => Real.cos ((∑ v : V, (k v : ℝ) * θ v) + (t + Real.pi))) =
      -planarExpect E J h α (fun θ => Real.cos ((∑ v : V, (k v : ℝ) * θ v) + t)) := by
    unfold planarExpect
    have hfun : (fun θ : V → ℝ => Real.exp (planarEnergy E J h α θ) *
        Real.cos ((∑ v : V, (k v : ℝ) * θ v) + (t + Real.pi))) =
        fun θ => -(Real.exp (planarEnergy E J h α θ) *
          Real.cos ((∑ v : V, (k v : ℝ) * θ v) + t)) := by
      funext θ
      rw [← add_assoc, Real.cos_add_pi, mul_neg]
    rw [hfun, integral_neg, neg_div]
  rw [← hshift]
  exact planar_fourier_boundary_le_aligned_one_side E J h α hJ hh k (t + Real.pi)

/-- **Planar Ginibre I**: with aligned zero boundary (`α = 0`), `J ≥ 0`, `h ≥ 0`,
every cosine charge expectation `⟨cos(∑ v, k v * θ v)⟩` is nonnegative. -/
theorem planar_cos_mean_nonneg (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (hh : ∀ v, 0 ≤ h v) (k : V → ℤ) :
    0 ≤ planarExpect E J h 0 (fun θ => Real.cos (∑ v : V, (k v : ℝ) * θ v)) :=
  (abs_nonneg _).trans (planar_fourier_boundary_le_aligned_aux E J h 0 hJ hh k 0)

/-- **Planar Ginibre II (edge covariance, Lemma 3.3)**: with `J ≥ 0`, `h ≥ 0`, aligned boundary
`α = 0`, any two edge cosines (or charge cosines) are nonnegatively correlated. -/
theorem planar_cos_cov_nonneg (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (hh : ∀ v, 0 ≤ h v) (e f : Sym2 V) :
    planarExpect E J h 0 (fun θ => edgeCos θ e) * planarExpect E J h 0 (fun θ => edgeCos θ f) ≤
      planarExpect E J h 0 (fun θ => edgeCos θ e * edgeCos θ f) := by
  refine Sym2.inductionOn₂ e f fun u₁ u₂ v₁ v₂ => ?_
  let μT : Measure (V → S1) := torusMeasure V
  let ν : Measure ((V → S1) × (V → S1)) := μT.prod μT
  let e₀ : (V → S1) → ℝ := fun z => Real.exp (torusEnergy E J h 0 z)
  let a : (V → S1) → ℝ := fun z => torusEdgeCos z s(u₁, u₂)
  let b : (V → S1) → ℝ := fun z => torusEdgeCos z s(v₁, v₂)
  have he₀_cont : Continuous e₀ := Real.continuous_exp.comp (continuous_torusEnergy E J h 0)
  have ha_cont : Continuous a := continuous_torusEdgeCos s(u₁, u₂)
  have hb_cont : Continuous b := continuous_torusEdgeCos s(v₁, v₂)
  have hZ_pos : 0 < planarZ E J h 0 := planarZ_pos E J h 0
  have hZ_eq : planarZ E J h 0 = ∫ z, e₀ z ∂μT := planarZ_eq_torus E J h 0
  have hIe_eq : (∫ θ, Real.exp (planarEnergy E J h 0 θ) *
      edgeCos θ s(u₁, u₂) ∂(angleProdMeasure V)) = ∫ z, e₀ z * a z ∂μT := by
    have hfun : (fun θ : V → ℝ => Real.exp (planarEnergy E J h 0 θ) * edgeCos θ s(u₁, u₂)) =
        fun θ => (fun z => e₀ z * a z) (toTorus θ) := by
      funext θ
      dsimp [e₀, a]
      rw [torusEnergy_toTorus, torusEdgeCos_toTorus]
    rw [hfun]
    exact integral_toTorus (he₀_cont.mul ha_cont)
  have hIf_eq : (∫ θ, Real.exp (planarEnergy E J h 0 θ) *
      edgeCos θ s(v₁, v₂) ∂(angleProdMeasure V)) = ∫ z, e₀ z * b z ∂μT := by
    have hfun : (fun θ : V → ℝ => Real.exp (planarEnergy E J h 0 θ) * edgeCos θ s(v₁, v₂)) =
        fun θ => (fun z => e₀ z * b z) (toTorus θ) := by
      funext θ
      dsimp [e₀, b]
      rw [torusEnergy_toTorus, torusEdgeCos_toTorus]
    rw [hfun]
    exact integral_toTorus (he₀_cont.mul hb_cont)
  have hIef_eq : (∫ θ, Real.exp (planarEnergy E J h 0 θ) *
      (edgeCos θ s(u₁, u₂) * edgeCos θ s(v₁, v₂)) ∂(angleProdMeasure V)) =
      ∫ z, e₀ z * (a z * b z) ∂μT := by
    have hfun : (fun θ : V → ℝ => Real.exp (planarEnergy E J h 0 θ) *
        (edgeCos θ s(u₁, u₂) * edgeCos θ s(v₁, v₂))) =
        fun θ => (fun z => e₀ z * (a z * b z)) (toTorus θ) := by
      funext θ
      dsimp [e₀, a, b]
      rw [torusEnergy_toTorus, torusEdgeCos_toTorus, torusEdgeCos_toTorus]
    rw [hfun]
    exact integral_toTorus (he₀_cont.mul (ha_cont.mul hb_cont))
  let f1 : (V → S1) × (V → S1) → ℝ := fun p => (e₀ p.1 * (a p.1 * b p.1)) * e₀ p.2
  let f2 : (V → S1) × (V → S1) → ℝ := fun p => e₀ p.1 * (e₀ p.2 * (a p.2 * b p.2))
  let f3 : (V → S1) × (V → S1) → ℝ := fun p => (e₀ p.1 * a p.1) * (e₀ p.2 * b p.2)
  let f4 : (V → S1) × (V → S1) → ℝ := fun p => (e₀ p.1 * b p.1) * (e₀ p.2 * a p.2)
  have hf1 : Integrable f1 ν := continuous_integrable_torus
    (((he₀_cont.mul (ha_cont.mul hb_cont)).comp continuous_fst).mul (he₀_cont.comp continuous_snd))
  have hf2 : Integrable f2 ν := continuous_integrable_torus
    ((he₀_cont.comp continuous_fst).mul ((he₀_cont.mul (ha_cont.mul hb_cont)).comp continuous_snd))
  have hf3 : Integrable f3 ν := continuous_integrable_torus
    (((he₀_cont.mul ha_cont).comp continuous_fst).mul ((he₀_cont.mul hb_cont).comp continuous_snd))
  have hf4 : Integrable f4 ν := continuous_integrable_torus
    (((he₀_cont.mul hb_cont).comp continuous_fst).mul ((he₀_cont.mul ha_cont).comp continuous_snd))
  let K : (V → S1) × (V → S1) → ℝ := fun p =>
    Real.exp (torusEnergy E J h 0 p.1 + torusEnergy E J h 0 p.2) *
      ((a p.2 - a p.1) * (b p.2 - b p.1))
  have hK_eq : K = fun p => (f1 p + f2 p) - (f3 p + f4 p) := by
    funext p
    dsimp [K, f1, f2, f3, f4, e₀]
    rw [Real.exp_add]
    ring
  have hK_int_eq : ∫ p, K p ∂ν =
      2 * ((∫ z, e₀ z * (a z * b z) ∂μT) * (∫ z, e₀ z ∂μT) -
        (∫ z, e₀ z * a z ∂μT) * (∫ z, e₀ z * b z ∂μT)) := by
    rw [hK_eq]
    dsimp only
    have hf12 : Integrable (fun p => f1 p + f2 p) ν := hf1.add hf2
    have hf34 : Integrable (fun p => f3 p + f4 p) ν := hf3.add hf4
    rw [integral_sub hf12 hf34,
      integral_add hf1 hf2, integral_add hf3 hf4]
    dsimp [f1, f2, f3, f4, ν]
    have h1 := integral_prod_mul (μ := μT) (ν := μT) (fun z => e₀ z * (a z * b z)) e₀
    have h2 := integral_prod_mul (μ := μT) (ν := μT) e₀ (fun z => e₀ z * (a z * b z))
    have h3 := integral_prod_mul (μ := μT) (ν := μT) (fun z => e₀ z * a z) (fun z => e₀ z * b z)
    have h4 := integral_prod_mul (μ := μT) (ν := μT) (fun z => e₀ z * b z) (fun z => e₀ z * a z)
    rw [h1, h2, h3, h4]
    ring
  have hK_cont : Continuous K :=
    (Real.continuous_exp.comp (((continuous_torusEnergy E J h 0).comp continuous_fst).add
      ((continuous_torusEnergy E J h 0).comp continuous_snd))).mul
      (((ha_cont.comp continuous_snd).sub (ha_cont.comp continuous_fst)).mul
        ((hb_cont.comp continuous_snd).sub (hb_cont.comp continuous_fst)))
  let F : (V → S1) → ℝ := fun z => circleSin (z u₁ - z u₂) * circleSin (z v₁ - z v₂)
  have hF_cont : Continuous F :=
    (continuous_circleSin.comp ((continuous_apply u₁).sub (continuous_apply u₂))).mul
      (continuous_circleSin.comp ((continuous_apply v₁).sub (continuous_apply v₂)))
  have hF_le : ∀ z : V → S1, |F z| ≤ 1 := by
    intro z
    dsimp [F]
    rw [abs_mul]
    calc |circleSin (z u₁ - z u₂)| * |circleSin (z v₁ - z v₂)|
      _ ≤ 1 * 1 := mul_le_mul (abs_circleSin_le_one _) (abs_circleSin_le_one _)
          (abs_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  have hab_id : ∀ z w : V → S1,
      (a (z + w) - a (z - w)) * (b (z + w) - b (z - w)) = 4 * (F z * F w) := by
    intro z w
    have ha_diff : a (z + w) - a (z - w) =
        -(2 * circleSin (z u₁ - z u₂) * circleSin (w u₁ - w u₂)) := by
      change circleCos ((z u₁ + w u₁) - (z u₂ + w u₂)) -
        circleCos ((z u₁ - w u₁) - (z u₂ - w u₂)) = _
      have h1 : (z u₁ + w u₁) - (z u₂ + w u₂) = (z u₁ - z u₂) + (w u₁ - w u₂) := by abel
      have h2 : (z u₁ - w u₁) - (z u₂ - w u₂) = (z u₁ - z u₂) - (w u₁ - w u₂) := by abel
      rw [h1, h2]
      linarith [circleCos_sub_sub_circleCos_add (z u₁ - z u₂) (w u₁ - w u₂)]
    have hb_diff : b (z + w) - b (z - w) =
        -(2 * circleSin (z v₁ - z v₂) * circleSin (w v₁ - w v₂)) := by
      change circleCos ((z v₁ + w v₁) - (z v₂ + w v₂)) -
        circleCos ((z v₁ - w v₁) - (z v₂ - w v₂)) = _
      have h1 : (z v₁ + w v₁) - (z v₂ + w v₂) = (z v₁ - z v₂) + (w v₁ - w v₂) := by abel
      have h2 : (z v₁ - w v₁) - (z v₂ - w v₂) = (z v₁ - z v₂) - (w v₁ - w v₂) := by abel
      rw [h1, h2]
      linarith [circleCos_sub_sub_circleCos_add (z v₁ - z v₂) (w v₁ - w v₂)]
    rw [ha_diff, hb_diff]
    dsimp [F]
    ring
  have hK_rot : (fun p : (V → S1) × (V → S1) => K (p.1 - p.2, p.1 + p.2)) =
      fun p => 4 * (Real.exp (∑ i : ↥E ⊕ V,
        energyBasisCoupling E J h i * energyBasisFun E 0 i p.1 * energyBasisFun E 0 i p.2) *
          (F p.1 * F p.2)) := by
    funext p
    dsimp [K]
    rw [torusEnergy_sub_add_torusEnergy_add, hab_id]
    ring
  have h_nonneg : 0 ≤ 2 * ((∫ z, e₀ z * (a z * b z) ∂μT) * (∫ z, e₀ z ∂μT) -
      (∫ z, e₀ z * a z ∂μT) * (∫ z, e₀ z * b z ∂μT)) := by
    rw [← hK_int_eq, integral_twoReplica hK_cont, hK_rot, integral_const_mul]
    exact mul_nonneg (by norm_num)
      (exp_bilinear_kernel_nonneg
        (energyBasisCoupling E J h) (energyBasisCoupling_nonneg E J h hJ hh)
        (energyBasisFun E 0) (continuous_energyBasisFun E 0) (abs_energyBasisFun_le_one E 0)
        F hF_cont hF_le)
  unfold planarExpect
  let Z := planarZ E J h 0
  let Ie := ∫ θ, Real.exp (planarEnergy E J h 0 θ) * edgeCos θ s(u₁, u₂) ∂(angleProdMeasure V)
  let If := ∫ θ, Real.exp (planarEnergy E J h 0 θ) * edgeCos θ s(v₁, v₂) ∂(angleProdMeasure V)
  let Ief := ∫ θ, Real.exp (planarEnergy E J h 0 θ) *
    (edgeCos θ s(u₁, u₂) * edgeCos θ s(v₁, v₂)) ∂(angleProdMeasure V)
  change (Ie / Z) * (If / Z) ≤ Ief / Z
  have h1 : ((Ie / Z) * (If / Z)) * (2 * (Z * Z)) =
      2 * ((∫ z, e₀ z * a z ∂μT) * (∫ z, e₀ z * b z ∂μT)) := by
    have ha : (Ie / Z) * Z = Ie := div_mul_cancel₀ Ie hZ_pos.ne'
    have hb : (If / Z) * Z = If := div_mul_cancel₀ If hZ_pos.ne'
    calc ((Ie / Z) * (If / Z)) * (2 * (Z * Z))
      _ = 2 * (((Ie / Z) * Z) * ((If / Z) * Z)) := by ring
      _ = 2 * (Ie * If) := by rw [ha, hb]
      _ = 2 * ((∫ z, e₀ z * a z ∂μT) * (∫ z, e₀ z * b z ∂μT)) := by
          dsimp only [Ie, If]; rw [hIe_eq, hIf_eq]
  have h2 : (Ief / Z) * (2 * (Z * Z)) =
      2 * ((∫ z, e₀ z * (a z * b z) ∂μT) * (∫ z, e₀ z ∂μT)) := by
    have hc : (Ief / Z) * Z = Ief := div_mul_cancel₀ Ief hZ_pos.ne'
    calc (Ief / Z) * (2 * (Z * Z))
      _ = 2 * (((Ief / Z) * Z) * Z) := by ring
      _ = 2 * (Ief * Z) := by rw [hc]
      _ = 2 * ((∫ z, e₀ z * (a z * b z) ∂μT) * (∫ z, e₀ z ∂μT)) := by
          dsimp only [Ief, Z]; rw [hIef_eq, hZ_eq]
  have hZ2_pos : 0 < 2 * (Z * Z) := mul_pos two_pos (mul_pos hZ_pos hZ_pos)
  refine le_of_mul_le_mul_right ?_ hZ2_pos
  linarith

/-- **Planar Fourier Boundary Comparison (Section 7)**: for arbitrary boundary angles `α`,
`J ≥ 0`, `h ≥ 0`, integer charges `k : V → ℤ`, and phase shift `t : ℝ`,
`|⟨cos(k · θ + t)⟩_{J, h, α}| ≤ ⟨cos(k · θ)⟩_{J, h, 0}`. -/
theorem planar_fourier_boundary_le_aligned (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h α : V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (hh : ∀ v, 0 ≤ h v) (k : V → ℤ) (t : ℝ) :
    |planarExpect E J h α (fun θ => Real.cos ((∑ v : V, (k v : ℝ) * θ v) + t))| ≤
      planarExpect E J h 0 (fun θ => Real.cos (∑ v : V, (k v : ℝ) * θ v)) :=
  planar_fourier_boundary_le_aligned_aux E J h α hJ hh k t

end PlanarDefs

end XYHeisenberg
