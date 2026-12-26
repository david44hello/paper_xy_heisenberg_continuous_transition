-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Defs.Model
public import XYHeisenberg.Proofs.Witness
public import Mathlib.Probability.Kernel.Condexp
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Analysis.InnerProductSpace.MeanErgodic
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic

@[expose] public section

/-!
# Ergodic Decomposition of Stationary Zero-Field Gibbs States (Section 5)

For the countable lattice translation action `shiftSite : Site d → Config d n → Config d n` on the
compact metrizable (hence `StandardBorelSpace`) configuration space `Config d n = Site d → Spin n`,
we construct the regular conditional probability kernel `κ` given the translation-invariant
`σ`-algebra and prove that for every stationary zero-field Gibbs state `μ` at `β`:

1. `μ A = ∫⁻ ω, κ ω A ∂μ` for every measurable `A`.
2. For `μ`-a.e. `ω`, `κ ω` is a stationary, translation-ergodic zero-field Gibbs state at `β`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Classical
open scoped ENNReal MeasureTheory ProbabilityTheory symmDiff

namespace XYHeisenberg

section ErgodicDecomposition

/-- A probability measure on `Config d n` is translation-ergodic if it is stationary and every
strictly shift-invariant measurable set has measure `0` or `1`. -/
def IsErgodicShift {d n : ℕ} (μ : Measure (Config d n)) : Prop :=
  IsProbabilityMeasure μ ∧
  IsStationary μ ∧
  ∀ A : Set (Config d n), MeasurableSet A →
    (∀ z : Site d, shiftSite z ⁻¹' A = A) → μ A = 0 ∨ μ Aᶜ = 0

/-! ### Countable generating `π`-system on countably generated measurable spaces -/

private lemma isPiSystem_iUnion_countablePartition {α : Type*} [MeasurableSpace α]
    [MeasurableSpace.CountablyGenerated α] :
    IsPiSystem (⋃ k : ℕ, MeasurableSpace.countablePartition α k) := by
  rintro u hu v hv ⟨x, hxu, hxv⟩
  obtain ⟨m, hum⟩ := Set.mem_iUnion.mp hu
  obtain ⟨n, hvn⟩ := Set.mem_iUnion.mp hv
  have hmono : Monotone fun k =>
      MeasurableSpace.generateFrom (MeasurableSpace.countablePartition α k) :=
    monotone_nat_of_le_succ (MeasurableSpace.generateFrom_countablePartition_le_succ α)
  rcases le_total m n with hmn | hnm
  · have hu_meas : MeasurableSet[MeasurableSpace.generateFrom
        (MeasurableSpace.countablePartition α n)] u :=
      hmono hmn u (MeasurableSpace.measurableSet_generateFrom hum)
    obtain ⟨S, hS_sub, hu_eq⟩ :=
      (MeasurableSpace.measurableSet_generateFrom_countablePartition_iff n u).mp hu_meas
    have hxu' : x ∈ ⋃₀ (S : Set (Set α)) := hu_eq ▸ hxu
    obtain ⟨w, hwS, hxw⟩ := Set.mem_sUnion.mp hxu'
    have hwv : w = v := by
      by_contra hne
      exact Set.disjoint_left.mp
        (MeasurableSpace.disjoint_countablePartition (hS_sub hwS) hvn hne) hxw hxv
    have hvu : v ⊆ u := by
      rw [hu_eq, ← hwv]
      exact Set.subset_sUnion_of_mem hwS
    rw [Set.inter_eq_right.mpr hvu]
    exact Set.mem_iUnion.mpr ⟨n, hvn⟩
  · have hv_meas : MeasurableSet[MeasurableSpace.generateFrom
        (MeasurableSpace.countablePartition α m)] v :=
      hmono hnm v (MeasurableSpace.measurableSet_generateFrom hvn)
    obtain ⟨S, hS_sub, hv_eq⟩ :=
      (MeasurableSpace.measurableSet_generateFrom_countablePartition_iff m v).mp hv_meas
    have hxv' : x ∈ ⋃₀ (S : Set (Set α)) := hv_eq ▸ hxv
    obtain ⟨w, hwS, hxw⟩ := Set.mem_sUnion.mp hxv'
    have hwu : w = u := by
      by_contra hne
      exact Set.disjoint_left.mp
        (MeasurableSpace.disjoint_countablePartition (hS_sub hwS) hum hne) hxw hxu
    have huv : u ⊆ v := by
      rw [hv_eq, ← hwu]
      exact Set.subset_sUnion_of_mem hwS
    rw [Set.inter_eq_left.mpr huv]
    exact Set.mem_iUnion.mpr ⟨m, hum⟩

private lemma measure_ext_of_countablePartition {α : Type*} [MeasurableSpace α]
    [MeasurableSpace.CountablyGenerated α] {ν₁ ν₂ : Measure α} [IsFiniteMeasure ν₁]
    (huniv : ν₁ Set.univ = ν₂ Set.univ)
    (hpart : ∀ k : ℕ, ∀ u ∈ MeasurableSpace.countablePartition α k, ν₁ u = ν₂ u) :
    ν₁ = ν₂ := by
  refine ext_of_generate_finite (⋃ k : ℕ, MeasurableSpace.countablePartition α k)
    (MeasurableSpace.generateFrom_iUnion_countablePartition α).symm
    isPiSystem_iUnion_countablePartition ?_ huniv
  intro u hu
  obtain ⟨k, huk⟩ := Set.mem_iUnion.mp hu
  exact hpart k u huk

/-! ### Step 1: Almost-shift-invariant `σ`-algebra and conditional expectation kernel -/

private lemma measurable_shiftSite {d n : ℕ} (z : Site d) :
    Measurable (shiftSite (d := d) (n := n) z) :=
  measurable_pi_iff.mpr fun x => measurable_pi_apply (x + z)

private lemma shiftSite_zero {d n : ℕ} :
    shiftSite (d := d) (n := n) 0 = id := by
  funext ω x
  simp [shiftSite]

private lemma shiftSite_add {d n : ℕ} (z₁ z₂ : Site d) (ω : Config d n) :
    shiftSite z₁ (shiftSite z₂ ω) = shiftSite (z₁ + z₂) ω := by
  funext x
  simp [shiftSite, add_assoc]

private lemma shiftSite_comp {d n : ℕ} (z₁ z₂ : Site d) :
    (shiftSite (n := n) z₁) ∘ (shiftSite z₂) = shiftSite (z₁ + z₂) := by
  funext ω
  exact shiftSite_add z₁ z₂ ω

private lemma measurePreserving_shiftSite {d n : ℕ} {μ : Measure (Config d n)}
    (hstat : IsStationary μ) (z : Site d) :
    MeasurePreserving (shiftSite z) μ μ :=
  ⟨measurable_shiftSite z, hstat z⟩

private def aeInvShift {d n : ℕ} (μ : Measure (Config d n)) : MeasurableSpace (Config d n) where
  MeasurableSet' s := MeasurableSet s ∧ ∀ z : Site d, shiftSite z ⁻¹' s =ᵐ[μ] s
  measurableSet_empty := ⟨MeasurableSet.empty, fun _ => Filter.EventuallyEq.rfl⟩
  measurableSet_compl s hs :=
    ⟨hs.1.compl, fun z => by
      rw [Set.preimage_compl]
      exact ae_eq_set_compl_compl.mpr (hs.2 z)⟩
  measurableSet_iUnion f hf :=
    ⟨MeasurableSet.iUnion fun i => (hf i).1, fun z => by
      rw [Set.preimage_iUnion]
      exact Filter.EventuallyEqSet.countable_iUnion fun i => (hf i).2 z⟩

private lemma aeInvShift_le {d n : ℕ} (μ : Measure (Config d n)) :
    aeInvShift μ ≤ (inferInstance : MeasurableSpace (Config d n)) :=
  fun _ hs => hs.1

private def ergodicKernel {d n : ℕ} (μ : Measure (Config d n)) [IsFiniteMeasure μ] :
    Kernel (Config d n) (Config d n) :=
  Kernel.comap (condExpKernel μ (aeInvShift μ)) id (measurable_id'' (aeInvShift_le μ))

private instance ergodicKernel_isMarkovKernel {d n : ℕ} (μ : Measure (Config d n))
    [IsFiniteMeasure μ] : IsMarkovKernel (ergodicKernel μ) := by
  unfold ergodicKernel
  infer_instance

private lemma ergodicKernel_apply {d n : ℕ} (μ : Measure (Config d n)) [IsFiniteMeasure μ]
    (ω : Config d n) :
    ergodicKernel μ ω = condExpKernel μ (aeInvShift μ) ω := by
  simp [ergodicKernel, Kernel.comap_apply]

private lemma measure_eq_lintegral_ergodicKernel {d n : ℕ} (μ : Measure (Config d n))
    [IsFiniteMeasure μ] {A : Set (Config d n)} (hA : MeasurableSet A) :
    μ A = ∫⁻ ω, ergodicKernel μ ω A ∂μ := by
  have hcomp :
      condExpKernel μ (aeInvShift μ) ∘ₘ μ.trim (aeInvShift_le μ) = μ :=
    condExpKernel_comp_trim (aeInvShift_le μ)
  calc
    μ A = (condExpKernel μ (aeInvShift μ) ∘ₘ μ.trim (aeInvShift_le μ)) A := by rw [hcomp]
    _ = ∫⁻ ω, condExpKernel μ (aeInvShift μ) ω A ∂(μ.trim (aeInvShift_le μ)) :=
        Measure.bind_apply hA (condExpKernel μ (aeInvShift μ)).aemeasurable
    _ = ∫⁻ ω, condExpKernel μ (aeInvShift μ) ω A ∂μ :=
        lintegral_trim (aeInvShift_le μ) (measurable_condExpKernel hA)
    _ = ∫⁻ ω, ergodicKernel μ ω A ∂μ := by
        simp_rw [ergodicKernel_apply]

private lemma integral_eq_integral_ergodicKernel {d n : ℕ} (μ : Measure (Config d n))
    [IsFiniteMeasure μ] {f : Config d n → ℝ} (hf : Integrable f μ) :
    ∫ ω, f ω ∂μ = ∫ ω, (∫ ω', f ω' ∂(ergodicKernel μ ω)) ∂μ := by
  have hce := condExp_ae_eq_integral_condExpKernel (aeInvShift_le μ) hf
  rw [← integral_condExp (aeInvShift_le μ), integral_congr_ae hce]
  simp_rw [ergodicKernel_apply]

private lemma condExp_ae_eq_condExp_of_forall_setIntegral_eq {Ω : Type*}
    {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (hm : m ≤ mΩ)
    {μ : Measure Ω} [IsFiniteMeasure μ] {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (heq : ∀ s : Set Ω, MeasurableSet[m] s → ∫ x in s, f x ∂μ = ∫ x in s, g x ∂μ) :
    μ[f | m] =ᵐ[μ] μ[g | m] := by
  apply ae_eq_condExp_of_forall_setIntegral_eq hm hg
  · intro _ _ _
    exact (integrable_condExp (μ := μ) (m := m) (f := f)).integrableOn
  · intro s hs _
    rw [setIntegral_condExp hm hf hs, heq s hs]
  · exact stronglyMeasurable_condExp.aestronglyMeasurable

private lemma setIntegral_indicator_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {s t : Set Ω} (ht : MeasurableSet t) :
    ∫ ω in s, t.indicator (fun _ => (1 : ℝ)) ω ∂μ = μ.real (t ∩ s) := by
  rw [integral_indicator ht, setIntegral_const, smul_eq_mul, mul_one,
    measureReal_restrict_apply ht]

/-! ### Step 2: Almost every fibre `ergodicKernel μ ω` is stationary -/

private lemma ae_ergodicKernel_preimage_shiftSite {d n : ℕ} {μ : Measure (Config d n)}
    [IsProbabilityMeasure μ] (hstat : IsStationary μ)
    (z : Site d) {G : Set (Config d n)} (hG : MeasurableSet G) :
    ∀ᵐ (ω : Config d n) ∂μ,
      ergodicKernel μ ω (shiftSite z ⁻¹' G) = ergodicKernel μ ω G := by
  have hm := aeInvShift_le μ
  have hG' : MeasurableSet (shiftSite z ⁻¹' G) := measurable_shiftSite z hG
  have hce_eq : μ⟦shiftSite z ⁻¹' G | aeInvShift μ⟧ =ᵐ[μ] μ⟦G | aeInvShift μ⟧ := by
    refine condExp_ae_eq_condExp_of_forall_setIntegral_eq hm
      ((integrable_const (1 : ℝ)).indicator hG')
      ((integrable_const (1 : ℝ)).indicator hG) ?_
    intro s hs
    rw [setIntegral_indicator_one μ hG', setIntegral_indicator_one μ hG]
    have hae : shiftSite z ⁻¹' G ∩ s =ᵐ[μ] shiftSite z ⁻¹' (G ∩ s) := by
      change shiftSite z ⁻¹' G ∩ s =ᵐ[μ] shiftSite z ⁻¹' G ∩ shiftSite z ⁻¹' s
      exact ae_eq_set_inter Filter.EventuallyEq.rfl (hs.2 z).symm
    simp only [measureReal_def]
    rw [measure_congr hae, ← Measure.map_apply (measurable_shiftSite z) (hG.inter hs.1), hstat z]
  have h1 : (fun ω => (condExpKernel μ (aeInvShift μ) ω).real (shiftSite z ⁻¹' G)) =ᵐ[μ]
      μ⟦shiftSite z ⁻¹' G | aeInvShift μ⟧ :=
    condExpKernel_ae_eq_condExp hm hG'
  have h2 : (fun ω => (condExpKernel μ (aeInvShift μ) ω).real G) =ᵐ[μ]
      μ⟦G | aeInvShift μ⟧ :=
    condExpKernel_ae_eq_condExp hm hG
  filter_upwards [h1.trans (hce_eq.trans h2.symm)] with ω hω
  rw [← ergodicKernel_apply] at hω
  simp only [measureReal_def] at hω
  rwa [ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)] at hω

private lemma ae_isStationary_ergodicKernel {d n : ℕ} {μ : Measure (Config d n)}
    [IsProbabilityMeasure μ] (hstat : IsStationary μ) :
    ∀ᵐ (ω : Config d n) ∂μ, IsStationary (ergodicKernel μ ω) := by
  have hall : ∀ᵐ (ω : Config d n) ∂μ, ∀ (z : Site d) (k : ℕ),
      ∀ G ∈ MeasurableSpace.countablePartition (Config d n) k,
        ergodicKernel μ ω (shiftSite z ⁻¹' G) = ergodicKernel μ ω G := by
    rw [ae_all_iff]
    intro z
    rw [ae_all_iff]
    intro k
    rw [ae_ball_iff (MeasurableSpace.finite_countablePartition (Config d n) k).countable]
    intro G hG
    exact ae_ergodicKernel_preimage_shiftSite hstat z
      (MeasurableSpace.measurableSet_countablePartition k hG)
  filter_upwards [hall] with ω hω z
  refine (measure_ext_of_countablePartition ?_ ?_).symm
  · rw [Measure.map_apply (measurable_shiftSite z) MeasurableSet.univ, Set.preimage_univ]
  · intro k G hG
    rw [Measure.map_apply (measurable_shiftSite z)
      (MeasurableSpace.measurableSet_countablePartition k hG)]
    exact (hω z k G hG).symm

/-! ### Step 3: `ℤ^d` Mean Ergodic Theorem on `L²(μ)` -/

private lemma compMeasurePreserving_congr_fun {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f₁ f₂ : Ω → Ω} (h : f₁ = f₂)
    (hf₁ : MeasurePreserving f₁ μ μ) (hf₂ : MeasurePreserving f₂ μ μ)
    (v : Lp ℝ 2 μ) :
    Lp.compMeasurePreserving f₁ hf₁ v = Lp.compMeasurePreserving f₂ hf₂ v := by
  subst h
  rfl

private def shiftL2 {d n : ℕ} {μ : Measure (Config d n)} (hstat : IsStationary μ)
    (z : Site d) : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℝ (shiftSite z) (measurePreserving_shiftSite hstat z)

private lemma shiftL2_apply {d n : ℕ} {μ : Measure (Config d n)} (hstat : IsStationary μ)
    (z : Site d) (v : Lp ℝ 2 μ) :
    shiftL2 hstat z v =
      Lp.compMeasurePreserving (shiftSite z) (measurePreserving_shiftSite hstat z) v :=
  rfl

private lemma shiftL2_coeFn {d n : ℕ} {μ : Measure (Config d n)} (hstat : IsStationary μ)
    (z : Site d) (v : Lp ℝ 2 μ) :
    (shiftL2 hstat z v : Config d n → ℝ) =ᵐ[μ] (v : Config d n → ℝ) ∘ shiftSite z :=
  Lp.coeFn_compMeasurePreserving v (measurePreserving_shiftSite hstat z)

private lemma shiftL2_zero {d n : ℕ} {μ : Measure (Config d n)} (hstat : IsStationary μ)
    (v : Lp ℝ 2 μ) :
    shiftL2 hstat 0 v = v := by
  rw [shiftL2_apply,
    compMeasurePreserving_congr_fun shiftSite_zero _ (MeasurePreserving.id μ),
    Lp.compMeasurePreserving_id_apply]

private lemma shiftL2_add {d n : ℕ} {μ : Measure (Config d n)} (hstat : IsStationary μ)
    (z₁ z₂ : Site d) (v : Lp ℝ 2 μ) :
    shiftL2 hstat z₁ (shiftL2 hstat z₂ v) = shiftL2 hstat (z₁ + z₂) v := by
  rw [shiftL2_apply, shiftL2_apply, ← Lp.compMeasurePreserving_comp_apply, shiftL2_apply]
  refine compMeasurePreserving_congr_fun ?_ _ _ v
  rw [shiftSite_comp, add_comm]

private lemma shiftL2_iterate {d n : ℕ} {μ : Measure (Config d n)} (hstat : IsStationary μ)
    (z : Site d) (k : ℕ) (v : Lp ℝ 2 μ) :
    (⇑(shiftL2 hstat z))^[k] v = shiftL2 hstat ((k : ℤ) • z) v := by
  induction k with
  | zero =>
    simp [shiftL2_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, shiftL2_add]
    congr 2
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring

private lemma shiftL2_eq_self_of_unitStep {d n : ℕ} {μ : Measure (Config d n)}
    (hstat : IsStationary μ) {v : Lp ℝ 2 μ}
    (hunit : ∀ i : Fin d, shiftL2 hstat (unitStep i) v = v) (z : Site d) :
    shiftL2 hstat z v = v := by
  have h1d : ∀ (i : Fin d) (m : ℤ), shiftL2 hstat (m • unitStep i) v = v := by
    intro i m
    cases m with
    | ofNat k =>
      change shiftL2 hstat ((k : ℤ) • unitStep i) v = v
      rw [← shiftL2_iterate]
      exact Function.IsFixedPt.iterate (hunit i) k
    | negSucc k =>
      have hpos : shiftL2 hstat (((k + 1 : ℕ) : ℤ) • unitStep i) v = v := by
        rw [← shiftL2_iterate]
        exact Function.IsFixedPt.iterate (hunit i) (k + 1)
      have hzero : Int.negSucc k + ((k + 1 : ℕ) : ℤ) = 0 := by omega
      calc
        shiftL2 hstat (Int.negSucc k • unitStep i) v
            = shiftL2 hstat (Int.negSucc k • unitStep i)
                (shiftL2 hstat (((k + 1 : ℕ) : ℤ) • unitStep i) v) := by rw [hpos]
        _ = shiftL2 hstat (Int.negSucc k • unitStep i + ((k + 1 : ℕ) : ℤ) • unitStep i) v :=
              shiftL2_add hstat _ _ v
        _ = v := by
              rw [← add_smul, hzero, zero_smul, shiftL2_zero]
  have hsum : ∀ S : Finset (Fin d), shiftL2 hstat (∑ i ∈ S, z i • unitStep i) v = v := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp [shiftL2_zero]
    | @insert i S hiS ih =>
      rw [Finset.sum_insert hiS, ← shiftL2_add, ih, h1d i (z i)]
  have hz_eq : (∑ i : Fin d, z i • unitStep i) = z := by
    ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [unitStep]
    · intro i _ hij
      simp [unitStep, Ne.symm hij]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [← hz_eq]
  exact hsum Finset.univ

private lemma mem_lpMeas_aeInvShift_iff {d n : ℕ} {μ : Measure (Config d n)}
    (hstat : IsStationary μ) (v : Lp ℝ 2 μ) :
    v ∈ lpMeas ℝ ℝ (aeInvShift μ) 2 μ ↔ ∀ z : Site d, shiftL2 hstat z v = v := by
  rw [mem_lpMeas_iff_aestronglyMeasurable]
  constructor
  · intro hvm z
    let g : Config d n → ℝ := hvm.mk v
    have hg_meas : @Measurable (Config d n) ℝ (aeInvShift μ) _ g :=
      hvm.stronglyMeasurable_mk.measurable
    have hvg : (v : Config d n → ℝ) =ᵐ[μ] g := hvm.ae_eq_mk
    have hrat : ∀ᵐ (ω : Config d n) ∂μ, ∀ q : ℚ,
        g (shiftSite z ω) < (q : ℝ) ↔ g ω < (q : ℝ) := by
      rw [ae_all_iff]
      intro q
      have hSq : MeasurableSet[aeInvShift μ] (g ⁻¹' Set.Iio (q : ℝ)) :=
        hg_meas measurableSet_Iio
      filter_upwards [hSq.2 z] with ω hω
      change (g (shiftSite z ω) < (q : ℝ)) = (g ω < (q : ℝ)) at hω
      rw [hω]
    have hgz : g ∘ shiftSite z =ᵐ[μ] g := by
      filter_upwards [hrat] with ω hω
      simp only [Function.comp_apply]
      refine le_antisymm (le_of_not_gt fun hlt => ?_) (le_of_not_gt fun hlt => ?_)
      · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
        exact lt_asymm hq2 ((hω q).mpr hq1)
      · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
        exact lt_asymm hq2 ((hω q).mp hq1)
    apply Lp.ext
    calc
      (shiftL2 hstat z v : Config d n → ℝ)
          =ᵐ[μ] (v : Config d n → ℝ) ∘ shiftSite z := shiftL2_coeFn hstat z v
      _ =ᵐ[μ] g ∘ shiftSite z :=
          (measurePreserving_shiftSite hstat z).quasiMeasurePreserving.ae_eq_comp hvg
      _ =ᵐ[μ] g := hgz
      _ =ᵐ[μ] (v : Config d n → ℝ) := hvg.symm
  · intro hfix
    have hvm : AEStronglyMeasurable (v : Config d n → ℝ) μ := Lp.aestronglyMeasurable v
    let g : Config d n → ℝ := hvm.mk v
    have hg_meas : Measurable g := hvm.stronglyMeasurable_mk.measurable
    have hvg : (v : Config d n → ℝ) =ᵐ[μ] g := hvm.ae_eq_mk
    have hgz : ∀ z : Site d, g ∘ shiftSite z =ᵐ[μ] g := by
      intro z
      calc
        g ∘ shiftSite z =ᵐ[μ] (v : Config d n → ℝ) ∘ shiftSite z :=
            (measurePreserving_shiftSite hstat z).quasiMeasurePreserving.ae_eq_comp hvg.symm
        _ =ᵐ[μ] (shiftL2 hstat z v : Config d n → ℝ) := (shiftL2_coeFn hstat z v).symm
        _ =ᵐ[μ] (v : Config d n → ℝ) := by rw [hfix z]
        _ =ᵐ[μ] g := hvg
    have hgI : @Measurable (Config d n) ℝ (aeInvShift μ) _ g := by
      intro B hB
      refine ⟨hg_meas hB, fun z => ?_⟩
      filter_upwards [hgz z] with ω hω
      simp only [Function.comp_apply] at hω
      change (g (shiftSite z ω) ∈ B) = (g ω ∈ B)
      rw [hω]
    exact ⟨g, hgI.stronglyMeasurable, hvg⟩

private abbrev coordFixedSubmodule {d n : ℕ} {μ : Measure (Config d n)}
    (hstat : IsStationary μ) (i : Fin d) : Submodule ℝ (Lp ℝ 2 μ) :=
  ((shiftL2 hstat (unitStep i)).toContinuousLinearMap).eqLocus (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)

private lemma mem_coordFixedSubmodule_iff {d n : ℕ} {μ : Measure (Config d n)}
    {hstat : IsStationary μ} {i : Fin d} {v : Lp ℝ 2 μ} :
    v ∈ coordFixedSubmodule hstat i ↔ shiftL2 hstat (unitStep i) v = v :=
  Iff.rfl

private lemma shiftL2_starProjection_coordFixed {d n : ℕ} {μ : Measure (Config d n)}
    (hstat : IsStationary μ) (i : Fin d) (z : Site d) (v : Lp ℝ 2 μ) :
    shiftL2 hstat z ((coordFixedSubmodule hstat i).starProjection v) =
      (coordFixedSubmodule hstat i).starProjection (shiftL2 hstat z v) := by
  symm
  refine (coordFixedSubmodule hstat i).eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · rw [mem_coordFixedSubmodule_iff, shiftL2_add, add_comm, ← shiftL2_add]
    have hmem : (coordFixedSubmodule hstat i).starProjection v ∈ coordFixedSubmodule hstat i :=
      (coordFixedSubmodule hstat i).starProjection_apply_mem v
    rw [mem_coordFixedSubmodule_iff.mp hmem]
  · intro w hw
    have hw' : shiftL2 hstat (-z) w ∈ coordFixedSubmodule hstat i := by
      rw [mem_coordFixedSubmodule_iff, shiftL2_add, add_comm, ← shiftL2_add,
        mem_coordFixedSubmodule_iff.mp hw]
    have hw_eq : shiftL2 hstat z (shiftL2 hstat (-z) w) = w := by
      rw [shiftL2_add, add_neg_cancel, shiftL2_zero]
    rw [← hw_eq, ← (shiftL2 hstat z).map_sub, (shiftL2 hstat z).inner_map_map]
    exact (coordFixedSubmodule hstat i).starProjection_inner_eq_zero v _ hw'

private lemma norm_birkhoffAverage_shiftL2_le {d n : ℕ} {μ : Measure (Config d n)}
    (hstat : IsStationary μ) (z : Site d) (N : ℕ) (v : Lp ℝ 2 μ) :
    ‖birkhoffAverage ℝ (shiftL2 hstat z).toContinuousLinearMap _root_.id N v‖ ≤ ‖v‖ := by
  by_cases hN : N = 0
  · subst hN
    simp [norm_nonneg v]
  · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    simp only [birkhoffAverage, birkhoffSum, id_eq]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le)]
    have hsum_le :
        ‖∑ k ∈ Finset.range N, ((shiftL2 hstat z).toContinuousLinearMap)^[k] v‖ ≤
          (N : ℝ) * ‖v‖ := by
      calc
        ‖∑ k ∈ Finset.range N, ((shiftL2 hstat z).toContinuousLinearMap)^[k] v‖
            ≤ ∑ k ∈ Finset.range N, ‖((shiftL2 hstat z).toContinuousLinearMap)^[k] v‖ :=
              norm_sum_le _ _
        _ = ∑ _k ∈ Finset.range N, ‖v‖ := by
              refine Finset.sum_congr rfl fun k _ => ?_
              change ‖(⇑(shiftL2 hstat z))^[k] v‖ = ‖v‖
              rw [shiftL2_iterate]
              exact (shiftL2 hstat ((k : ℤ) • z)).norm_map v
        _ = (N : ℝ) * ‖v‖ := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc
      (N : ℝ)⁻¹ * ‖∑ k ∈ Finset.range N, ((shiftL2 hstat z).toContinuousLinearMap)^[k] v‖
          ≤ (N : ℝ)⁻¹ * ((N : ℝ) * ‖v‖) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hN_pos.le)
      _ = ‖v‖ := inv_mul_cancel_left₀ hN_pos.ne' ‖v‖

private lemma birkhoffAverage_shiftL2_sub {d n : ℕ} {μ : Measure (Config d n)}
    (hstat : IsStationary μ) (z : Site d) (N : ℕ) (u v : Lp ℝ 2 μ) :
    birkhoffAverage ℝ (shiftL2 hstat z).toContinuousLinearMap _root_.id N (u - v) =
      birkhoffAverage ℝ (shiftL2 hstat z).toContinuousLinearMap _root_.id N u -
        birkhoffAverage ℝ (shiftL2 hstat z).toContinuousLinearMap _root_.id N v := by
  simp only [birkhoffAverage, birkhoffSum, id_eq]
  have hsub : ∀ k : ℕ,
      ((shiftL2 hstat z).toContinuousLinearMap)^[k] (u - v) =
        ((shiftL2 hstat z).toContinuousLinearMap)^[k] u -
          ((shiftL2 hstat z).toContinuousLinearMap)^[k] v := by
    intro k
    change (⇑(shiftL2 hstat z))^[k] (u - v) =
      (⇑(shiftL2 hstat z))^[k] u - (⇑(shiftL2 hstat z))^[k] v
    simp only [shiftL2_iterate, map_sub]
  simp_rw [hsub, Finset.sum_sub_distrib, smul_sub]

private lemma tendsto_birkhoffAverage_shiftL2_comp {d n : ℕ} {μ : Measure (Config d n)}
    (hstat : IsStationary μ) (i : Fin d) {seq : ℕ → Lp ℝ 2 μ} {y : Lp ℝ 2 μ}
    (hseq : Tendsto seq atTop (𝓝 y)) :
    Tendsto (fun N =>
      birkhoffAverage ℝ (shiftL2 hstat (unitStep i)).toContinuousLinearMap _root_.id N (seq N))
      atTop (𝓝 ((coordFixedSubmodule hstat i).starProjection y)) := by
  let f : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := (shiftL2 hstat (unitStep i)).toContinuousLinearMap
  have hf_norm : ‖f‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound f zero_le_one fun v => by
      rw [one_mul]
      exact ((shiftL2 hstat (unitStep i)).norm_map v).le
  have hy_lim : Tendsto (fun N => birkhoffAverage ℝ f _root_.id N y) atTop
      (𝓝 ((coordFixedSubmodule hstat i).starProjection y)) :=
    f.tendsto_birkhoffAverage_orthogonalProjection hf_norm y
  change Tendsto (fun N => birkhoffAverage ℝ f _root_.id N (seq N)) atTop
    (𝓝 ((coordFixedSubmodule hstat i).starProjection y))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hzero : Tendsto (fun N =>
      ‖seq N - y‖ + ‖birkhoffAverage ℝ f _root_.id N y -
        (coordFixedSubmodule hstat i).starProjection y‖) atTop (𝓝 0) := by
    rw [← add_zero (0 : ℝ)]
    exact (tendsto_iff_norm_sub_tendsto_zero.mp hseq).add
      (tendsto_iff_norm_sub_tendsto_zero.mp hy_lim)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hzero
  have hsplit :
      birkhoffAverage ℝ f _root_.id N (seq N) -
          (coordFixedSubmodule hstat i).starProjection y =
        birkhoffAverage ℝ f _root_.id N (seq N - y) +
          (birkhoffAverage ℝ f _root_.id N y -
            (coordFixedSubmodule hstat i).starProjection y) := by
    dsimp only [f]
    rw [birkhoffAverage_shiftL2_sub, sub_add_sub_cancel]
  rw [hsplit]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_birkhoffAverage_shiftL2_le hstat (unitStep i) N (seq N - y)) le_rfl)

private def partialBox (d N r : ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun i : Fin d => if i.1 < r then Finset.range N else {0}

private def partialBoxAvgL2 {d n : ℕ} {μ : Measure (Config d n)}
    (hstat : IsStationary μ) (r N : ℕ) (x : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  ((N : ℝ) ^ r)⁻¹ • ∑ k ∈ partialBox d N r, shiftL2 hstat (fun i => (k i : ℤ)) x

private def partialProj {d n : ℕ} {μ : Measure (Config d n)} (hstat : IsStationary μ) :
    ∀ r : ℕ, r ≤ d → Lp ℝ 2 μ → Lp ℝ 2 μ
  | 0, _, x => x
  | r + 1, hr, x =>
      (coordFixedSubmodule hstat ⟨r, Nat.lt_of_succ_le hr⟩).starProjection
        (partialProj hstat r (Nat.le_of_succ_le hr) x)

private lemma partialBox_zero (d N : ℕ) :
    partialBox d N 0 = ({0} : Finset (Fin d → ℕ)) := by
  ext k
  simp only [partialBox, Fintype.mem_piFinset, Nat.not_lt_zero, if_false, Finset.mem_singleton]
  exact ⟨fun h => funext h, fun h i => by rw [h]; rfl⟩

private lemma partialBoxAvgL2_zero {d n : ℕ} {μ : Measure (Config d n)}
    (hstat : IsStationary μ) (N : ℕ) (x : Lp ℝ 2 μ) :
    partialBoxAvgL2 hstat 0 N x = x := by
  rw [partialBoxAvgL2, partialBox_zero, pow_zero, inv_one, one_smul, Finset.sum_singleton]
  have h0 : (fun i : Fin d => ((0 : Fin d → ℕ) i : ℤ)) = 0 := rfl
  rw [h0, shiftL2_zero]

private lemma partialBoxAvgL2_succ {d n : ℕ} {μ : Measure (Config d n)}
    (hstat : IsStationary μ) {r : ℕ} (hr : r + 1 ≤ d) (N : ℕ) (x : Lp ℝ 2 μ) :
    partialBoxAvgL2 hstat (r + 1) N x =
      birkhoffAverage ℝ
        (shiftL2 hstat (unitStep ⟨r, Nat.lt_of_succ_le hr⟩)).toContinuousLinearMap
        _root_.id N (partialBoxAvgL2 hstat r N x) := by
  set ir : Fin d := ⟨r, Nat.lt_of_succ_le hr⟩
  simp only [birkhoffAverage, birkhoffSum, id_eq, partialBoxAvgL2]
  have hiter : ∀ m : ℕ,
      ((shiftL2 hstat (unitStep ir)).toContinuousLinearMap)^[m]
        (((N : ℝ) ^ r)⁻¹ • ∑ k₀ ∈ partialBox d N r, shiftL2 hstat (fun i => (k₀ i : ℤ)) x) =
      ((N : ℝ) ^ r)⁻¹ • ∑ k₀ ∈ partialBox d N r,
        shiftL2 hstat ((m : ℤ) • unitStep ir + fun i => (k₀ i : ℤ)) x := by
    intro m
    change (⇑(shiftL2 hstat (unitStep ir)))^[m] _ = _
    rw [shiftL2_iterate, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun k₀ _ => ?_
    rw [shiftL2_add]
  simp_rw [hiter]
  rw [← Finset.smul_sum, smul_smul, ← mul_inv_rev, ← pow_succ]
  congr 1
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij'
    (fun p : ℕ × (Fin d → ℕ) => Function.update p.2 ir p.1)
    (fun k : Fin d → ℕ => (k ir, Function.update k ir 0))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hm, hk₀⟩
    rw [partialBox, Fintype.mem_piFinset] at hk₀ ⊢
    intro j
    by_cases hj : j = ir
    · subst hj
      have hir : ir.1 < r + 1 := Nat.lt_succ_self r
      rw [Function.update_self, if_pos hir]
      exact hm
    · have hlt : (j.1 < r + 1) ↔ (j.1 < r) :=
        Nat.lt_succ_iff_lt_or_eq.trans (or_iff_left fun h => hj (Fin.ext h))
      rw [Function.update_of_ne hj]
      have hkj := hk₀ j
      by_cases h1 : j.1 < r
      · rw [if_pos (hlt.mpr h1)]
        rwa [if_pos h1] at hkj
      · rw [if_neg (mt hlt.mp h1)]
        rwa [if_neg h1] at hkj
  · intro k hk
    rw [partialBox, Fintype.mem_piFinset] at hk
    rw [Finset.mem_product]
    refine ⟨?_, ?_⟩
    · have hir : ir.1 < r + 1 := Nat.lt_succ_self r
      have hkir := hk ir
      rwa [if_pos hir] at hkir
    · rw [partialBox, Fintype.mem_piFinset]
      intro j
      by_cases hj : j = ir
      · subst hj
        have hir_not : ¬ ir.1 < r := Nat.lt_irrefl r
        dsimp only
        rw [Function.update_self, if_neg hir_not]
        exact Finset.mem_singleton_self 0
      · have hlt : (j.1 < r + 1) ↔ (j.1 < r) :=
          Nat.lt_succ_iff_lt_or_eq.trans (or_iff_left fun h => hj (Fin.ext h))
        dsimp only
        rw [Function.update_of_ne hj]
        have hkj := hk j
        by_cases h1 : j.1 < r
        · rw [if_pos h1]
          rwa [if_pos (hlt.mpr h1)] at hkj
        · rw [if_neg h1]
          rwa [if_neg (mt hlt.mp h1)] at hkj
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨_, hk₀⟩
    rw [partialBox, Fintype.mem_piFinset] at hk₀
    have hk₀_ir : p.2 ir = 0 := by
      have h := hk₀ ir
      have hir_not : ¬ ir.1 < r := Nat.lt_irrefl r
      rw [if_neg hir_not] at h
      exact Finset.mem_singleton.mp h
    refine Prod.ext (Function.update_self ir p.1 p.2) (funext fun j => ?_)
    dsimp only
    by_cases hj : j = ir
    · subst hj
      rw [Function.update_self, hk₀_ir]
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]
  · intro k _
    funext j
    dsimp only
    by_cases hj : j = ir
    · subst hj
      exact Function.update_self ir (k ir) (Function.update k ir 0)
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨_, hk₀⟩
    rw [partialBox, Fintype.mem_piFinset] at hk₀
    have hk₀_ir : p.2 ir = 0 := by
      have h := hk₀ ir
      have hir_not : ¬ ir.1 < r := Nat.lt_irrefl r
      rw [if_neg hir_not] at h
      exact Finset.mem_singleton.mp h
    congr 2
    funext j
    by_cases hj : j = ir
    · subst hj
      simp [unitStep, hk₀_ir]
    · rw [Function.update_of_ne hj]
      simp [unitStep, hj]

private lemma partialProj_fixed {d n : ℕ} {μ : Measure (Config d n)}
    (hstat : IsStationary μ) (r : ℕ) (hr : r ≤ d) (x : Lp ℝ 2 μ)
    (j : Fin d) (hj : j.1 < r) :
    shiftL2 hstat (unitStep j) (partialProj hstat r hr x) = partialProj hstat r hr x := by
  induction r with
  | zero =>
    exact absurd hj (Nat.not_lt_zero _)
  | succ r ih =>
    simp only [partialProj]
    let ir : Fin d := ⟨r, Nat.lt_of_succ_le hr⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
    · rw [shiftL2_starProjection_coordFixed, ih (Nat.le_of_succ_le hr) hlt]
    · have hjir : j = ir := Fin.ext heq
      rw [hjir]
      exact mem_coordFixedSubmodule_iff.mp
        ((coordFixedSubmodule hstat ir).starProjection_apply_mem _)

private lemma partialProj_orthog {d n : ℕ} {μ : Measure (Config d n)}
    (hstat : IsStationary μ) (r : ℕ) (hr : r ≤ d) (x w : Lp ℝ 2 μ)
    (hw : w ∈ lpMeas ℝ ℝ (aeInvShift μ) 2 μ) :
    inner ℝ (x - partialProj hstat r hr x) w = 0 := by
  induction r with
  | zero =>
    simp [partialProj]
  | succ r ih =>
    simp only [partialProj]
    let ir : Fin d := ⟨r, Nat.lt_of_succ_le hr⟩
    let y := partialProj hstat r (Nat.le_of_succ_le hr) x
    change inner ℝ (x - (coordFixedSubmodule hstat ir).starProjection y) w = 0
    have hsplit :
        x - (coordFixedSubmodule hstat ir).starProjection y =
          (x - y) + (y - (coordFixedSubmodule hstat ir).starProjection y) := by
      abel
    have hw_ir : w ∈ coordFixedSubmodule hstat ir :=
      mem_coordFixedSubmodule_iff.mpr ((mem_lpMeas_aeInvShift_iff hstat w).mp hw (unitStep ir))
    rw [hsplit, inner_add_left, ih (Nat.le_of_succ_le hr),
      (coordFixedSubmodule hstat ir).starProjection_inner_eq_zero y w hw_ir, add_zero]

private lemma partialProj_all_eq_condExpL2 {d n : ℕ} {μ : Measure (Config d n)}
    [IsFiniteMeasure μ] (hstat : IsStationary μ) (x : Lp ℝ 2 μ) :
    partialProj hstat d le_rfl x =
      (condExpL2 ℝ ℝ (aeInvShift_le μ) x : Lp ℝ 2 μ) := by
  haveI : Fact (aeInvShift μ ≤ (inferInstance : MeasurableSpace (Config d n))) :=
    ⟨aeInvShift_le μ⟩
  have hmem : partialProj hstat d le_rfl x ∈ lpMeas ℝ ℝ (aeInvShift μ) 2 μ := by
    rw [mem_lpMeas_aeInvShift_iff hstat]
    exact shiftL2_eq_self_of_unitStep hstat fun j => partialProj_fixed hstat d le_rfl x j j.2
  symm
  unfold condExpL2
  rw [Submodule.coe_orthogonalProjectionOnto_apply]
  exact (lpMeas ℝ ℝ (aeInvShift μ) 2 μ).eq_starProjection_of_mem_of_inner_eq_zero hmem
    (fun w hw => partialProj_orthog hstat d le_rfl x w hw)

private lemma tendsto_partialBoxAvgL2 {d n : ℕ} {μ : Measure (Config d n)}
    (hstat : IsStationary μ) (r : ℕ) (hr : r ≤ d) (x : Lp ℝ 2 μ) :
    Tendsto (fun N => partialBoxAvgL2 hstat r N x) atTop (𝓝 (partialProj hstat r hr x)) := by
  induction r with
  | zero =>
    simp only [partialBoxAvgL2_zero, partialProj]
    exact tendsto_const_nhds
  | succ r ih =>
    simp only [partialBoxAvgL2_succ hstat hr, partialProj]
    exact tendsto_birkhoffAverage_shiftL2_comp hstat ⟨r, Nat.lt_of_succ_le hr⟩
      (ih (Nat.le_of_succ_le hr))

private lemma partialBox_all (d N : ℕ) :
    partialBox d N d = Fintype.piFinset (fun _ : Fin d => Finset.range N) := by
  unfold partialBox
  congr 1
  funext i
  exact if_pos i.2

private lemma tendsto_boxAvgL2 {d n : ℕ} {μ : Measure (Config d n)}
    [IsFiniteMeasure μ] (hstat : IsStationary μ) (x : Lp ℝ 2 μ) :
    Tendsto (fun N : ℕ =>
      ((N : ℝ) ^ d)⁻¹ •
        ∑ k ∈ Fintype.piFinset (fun _ : Fin d => Finset.range N),
          shiftL2 hstat (fun i => (k i : ℤ)) x)
      atTop (𝓝 (condExpL2 ℝ ℝ (aeInvShift_le μ) x : Lp ℝ 2 μ)) := by
  have h := tendsto_partialBoxAvgL2 hstat d le_rfl x
  simp only [partialBoxAvgL2, partialBox_all, partialProj_all_eq_condExpL2] at h
  exact h

/-! ### Step 4: Almost every fibre `ergodicKernel μ ω` is translation-ergodic -/

private def natBox (d N : ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun _ : Fin d => Finset.range N

private def boxAvgFun {d n : ℕ} (G : Set (Config d n)) (N : ℕ) (ω : Config d n) : ℝ :=
  ((N : ℝ) ^ d)⁻¹ *
    ∑ k ∈ natBox d N, G.indicator (fun _ => (1 : ℝ)) (shiftSite (fun i => (k i : ℤ)) ω)

private lemma measurable_boxAvgFun {d n : ℕ} {G : Set (Config d n)} (hG : MeasurableSet G)
    (N : ℕ) : Measurable (boxAvgFun G N) := by
  unfold boxAvgFun
  refine measurable_const.mul ((natBox d N).measurable_sum fun _ _ => ?_)
  exact (measurable_const.indicator hG).comp (measurable_shiftSite _)

private lemma boxAvgFun_nonneg {d n : ℕ} (G : Set (Config d n)) (N : ℕ) (ω : Config d n) :
    0 ≤ boxAvgFun G N ω := by
  unfold boxAvgFun
  refine mul_nonneg (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg N) d)) ?_
  refine Finset.sum_nonneg fun k _ => ?_
  by_cases hk : shiftSite (fun i => (k i : ℤ)) ω ∈ G <;> simp [hk]

private lemma boxAvgFun_le_one {d n : ℕ} [NeZero d]
    (G : Set (Config d n)) (N : ℕ) (ω : Config d n) :
    boxAvgFun G N ω ≤ 1 := by
  unfold boxAvgFun
  by_cases hN : N = 0
  · subst hN
    rw [Nat.cast_zero, zero_pow (NeZero.ne d), inv_zero, zero_mul]
    exact zero_le_one
  · have hN_ne : ((N : ℝ) ^ d) ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr hN)
    have hsum :
        ∑ k ∈ natBox d N,
            G.indicator (fun _ => (1 : ℝ)) (shiftSite (fun i => (k i : ℤ)) ω) ≤
          (N : ℝ) ^ d := by
      calc
        ∑ k ∈ natBox d N,
            G.indicator (fun _ => (1 : ℝ)) (shiftSite (fun i => (k i : ℤ)) ω)
            ≤ ∑ _k ∈ natBox d N, (1 : ℝ) := by
              refine Finset.sum_le_sum fun k _ => ?_
              by_cases hk : shiftSite (fun i => (k i : ℤ)) ω ∈ G <;> simp [hk]
        _ = (N : ℝ) ^ d := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one, natBox,
                Fintype.card_piFinset_const, Finset.card_range, Nat.cast_pow]
    calc
      ((N : ℝ) ^ d)⁻¹ *
          ∑ k ∈ natBox d N,
            G.indicator (fun _ => (1 : ℝ)) (shiftSite (fun i => (k i : ℤ)) ω)
          ≤ ((N : ℝ) ^ d)⁻¹ * ((N : ℝ) ^ d) :=
            mul_le_mul_of_nonneg_left hsum
              (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg N) d))
      _ = 1 := inv_mul_cancel₀ hN_ne

private lemma memLp_boxAvgFun {d n : ℕ} [NeZero d] (ν : Measure (Config d n))
    [IsFiniteMeasure ν] {G : Set (Config d n)} (hG : MeasurableSet G) (N : ℕ) :
    MemLp (boxAvgFun G N) 2 ν :=
  MemLp.of_bound (measurable_boxAvgFun hG N).stronglyMeasurable.aestronglyMeasurable 1
    (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (boxAvgFun_nonneg G N ω)]
      exact boxAvgFun_le_one G N ω)

private lemma integrable_boxAvgFun {d n : ℕ} [NeZero d] (ν : Measure (Config d n))
    [IsFiniteMeasure ν] {G : Set (Config d n)} (hG : MeasurableSet G) (N : ℕ) :
    Integrable (boxAvgFun G N) ν :=
  Integrable.of_bound (measurable_boxAvgFun hG N).stronglyMeasurable.aestronglyMeasurable 1
    (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (boxAvgFun_nonneg G N ω)]
      exact boxAvgFun_le_one G N ω)

private lemma toLp_boxAvgFun {d n : ℕ} [NeZero d] {μ : Measure (Config d n)}
    [IsFiniteMeasure μ] (hstat : IsStationary μ)
    {G : Set (Config d n)} (hG : MeasurableSet G) (N : ℕ) :
    (memLp_boxAvgFun μ hG N).toLp (boxAvgFun G N) =
      ((N : ℝ) ^ d)⁻¹ •
        ∑ k ∈ natBox d N,
          shiftL2 hstat (fun i => (k i : ℤ))
            (indicatorConstLp 2 hG (measure_ne_top μ G) (1 : ℝ)) := by
  apply Lp.ext
  have h1 : (((memLp_boxAvgFun μ hG N).toLp (boxAvgFun G N) : Lp ℝ 2 μ) : Config d n → ℝ)
      =ᵐ[μ] boxAvgFun G N :=
    MemLp.coeFn_toLp _
  have hsum :
      ((∑ k ∈ natBox d N,
          shiftL2 hstat (fun i => (k i : ℤ))
            (indicatorConstLp 2 hG (measure_ne_top μ G) (1 : ℝ)) : Lp ℝ 2 μ) :
        Config d n → ℝ) =ᵐ[μ]
      fun ω => ∑ k ∈ natBox d N,
        G.indicator (fun _ => (1 : ℝ)) (shiftSite (fun i => (k i : ℤ)) ω) := by
    refine (Lp.coeFn_fun_finsetSum (natBox d N) _).trans ?_
    have hall : ∀ k ∈ natBox d N,
        ((shiftL2 hstat (fun i => (k i : ℤ))
            (indicatorConstLp 2 hG (measure_ne_top μ G) (1 : ℝ)) : Lp ℝ 2 μ) :
          Config d n → ℝ) =ᵐ[μ]
        fun ω => G.indicator (fun _ => (1 : ℝ)) (shiftSite (fun i => (k i : ℤ)) ω) := by
      intro k _
      exact (shiftL2_coeFn hstat _ _).trans
        ((measurePreserving_shiftSite hstat _).quasiMeasurePreserving.ae_eq_comp
          indicatorConstLp_coeFn)
    have hae_finset : ∀ᵐ (ω : Config d n) ∂μ, ∀ k ∈ natBox d N,
        (shiftL2 hstat (fun i => (k i : ℤ))
          (indicatorConstLp 2 hG (measure_ne_top μ G) (1 : ℝ)) : Config d n → ℝ) ω =
        G.indicator (fun _ => (1 : ℝ)) (shiftSite (fun i => (k i : ℤ)) ω) :=
      (eventually_all_finset (natBox d N)).mpr hall
    filter_upwards [hae_finset] with ω hω
    exact Finset.sum_congr rfl fun k hk => hω k hk
  have h2 :
      ((((N : ℝ) ^ d)⁻¹ •
        ∑ k ∈ natBox d N,
          shiftL2 hstat (fun i => (k i : ℤ))
            (indicatorConstLp 2 hG (measure_ne_top μ G) (1 : ℝ)) : Lp ℝ 2 μ) :
        Config d n → ℝ) =ᵐ[μ] boxAvgFun G N := by
    filter_upwards [Lp.coeFn_smul (((N : ℝ) ^ d)⁻¹)
      (∑ k ∈ natBox d N,
        shiftL2 hstat (fun i => (k i : ℤ))
          (indicatorConstLp 2 hG (measure_ne_top μ G) (1 : ℝ))), hsum] with ω hsmul hω
    rw [hsmul, Pi.smul_apply, smul_eq_mul, hω]
    rfl
  exact h1.trans h2.symm

private lemma tendsto_boxAvgFun_L2_sq {d n : ℕ} [NeZero d]
    {μ : Measure (Config d n)} [IsProbabilityMeasure μ] (hstat : IsStationary μ)
    {G : Set (Config d n)} (hG : MeasurableSet G) :
    Tendsto (fun N => ∫ ω, (boxAvgFun G N ω - (ergodicKernel μ ω).real G) ^ 2 ∂μ)
      atTop (𝓝 0) := by
  let h : Config d n → ℝ := fun ω => (ergodicKernel μ ω).real G
  have hh_meas : Measurable h := ((ergodicKernel μ).measurable_coe hG).ennreal_toReal
  have hh_memLp : MemLp h 2 μ :=
    MemLp.of_bound hh_meas.stronglyMeasurable.aestronglyMeasurable 1
      (ae_of_all _ fun _ => by
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact measureReal_le_one)
  have hce_eq :
      (condExpL2 ℝ ℝ (aeInvShift_le μ)
        (indicatorConstLp 2 hG (measure_ne_top μ G) (1 : ℝ)) : Lp ℝ 2 μ) =
        hh_memLp.toLp h := by
    apply Lp.ext
    have h1 :
        ((condExpL2 ℝ ℝ (aeInvShift_le μ)
          (indicatorConstLp 2 hG (measure_ne_top μ G) (1 : ℝ)) : Lp ℝ 2 μ) :
          Config d n → ℝ) =ᵐ[μ] μ⟦G | aeInvShift μ⟧ := by
      unfold indicatorConstLp
      exact (memLp_indicator_const 2 hG.nullMeasurableSet (1 : ℝ)
        (Or.inr (measure_ne_top μ G))).condExpL2_ae_eq_condExp (aeInvShift_le μ)
    have h2 : (fun ω => (condExpKernel μ (aeInvShift μ) ω).real G) =ᵐ[μ]
        μ⟦G | aeInvShift μ⟧ :=
      condExpKernel_ae_eq_condExp (aeInvShift_le μ) hG
    have h2' : h =ᵐ[μ] μ⟦G | aeInvShift μ⟧ := by
      filter_upwards [h2] with ω hω
      change (ergodicKernel μ ω).real G = _
      rwa [ergodicKernel_apply]
    exact h1.trans (h2'.symm.trans (MemLp.coeFn_toLp hh_memLp).symm)
  have hLp_lim :
      Tendsto (fun N => (memLp_boxAvgFun μ hG N).toLp (boxAvgFun G N))
        atTop (𝓝 (hh_memLp.toLp h)) := by
    have hbox_lim := tendsto_boxAvgL2 hstat
      (indicatorConstLp 2 hG (measure_ne_top μ G) (1 : ℝ))
    rw [hce_eq] at hbox_lim
    convert hbox_lim using 1
    funext N
    exact toLp_boxAvgFun hstat hG N
  have hnorm_lim :
      Tendsto (fun N =>
        ‖(memLp_boxAvgFun μ hG N).toLp (boxAvgFun G N) - hh_memLp.toLp h‖ ^ 2)
        atTop (𝓝 0) := by
    have h0 := (tendsto_iff_norm_sub_tendsto_zero.mp hLp_lim).pow 2
    rwa [zero_pow two_ne_zero] at h0
  convert hnorm_lim using 1
  funext N
  let diffLp : Lp ℝ 2 μ :=
    (memLp_boxAvgFun μ hG N).toLp (boxAvgFun G N) - hh_memLp.toLp h
  change ∫ ω, (boxAvgFun G N ω - h ω) ^ 2 ∂μ = ‖diffLp‖ ^ 2
  rw [← real_inner_self_eq_norm_sq diffLp, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub ((memLp_boxAvgFun μ hG N).toLp (boxAvgFun G N))
      (hh_memLp.toLp h),
    MemLp.coeFn_toLp (memLp_boxAvgFun μ hG N),
    MemLp.coeFn_toLp hh_memLp] with ω hsub hbox hh_ae
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  change (boxAvgFun G N ω - h ω) ^ 2 = (diffLp ω) ^ 2
  dsimp only [diffLp]
  rw [hsub, Pi.sub_apply, hbox, hh_ae]

private lemma ae_ergodicKernel_real_eq_self {d n : ℕ} {μ : Measure (Config d n)}
    [IsProbabilityMeasure μ] {G : Set (Config d n)} (hG : MeasurableSet G) :
    ∀ᵐ (ω : Config d n) ∂μ, ∀ᵐ (ω' : Config d n) ∂(ergodicKernel μ ω),
      (ergodicKernel μ ω').real G = (ergodicKernel μ ω).real G := by
  let h : Config d n → ℝ := fun ω => (ergodicKernel μ ω).real G
  have hh_eq : h = fun ω => (condExpKernel μ (aeInvShift μ) ω).real G := by
    funext ω
    dsimp only [h]
    rw [ergodicKernel_apply]
  have hh_sm_I : StronglyMeasurable[aeInvShift μ] h := by
    rw [hh_eq]
    exact (measurable_condExpKernel hG).ennreal_toReal.stronglyMeasurable
  have hh_sq_sm_I : StronglyMeasurable[aeInvShift μ] (fun ω => h ω ^ 2) :=
    (continuous_pow 2).comp_stronglyMeasurable hh_sm_I
  have hh_meas : Measurable h := ((ergodicKernel μ).measurable_coe hG).ennreal_toReal
  have hh_nn : ∀ ω, 0 ≤ h ω := fun _ => measureReal_nonneg
  have hh_le : ∀ ω, h ω ≤ 1 := fun _ => measureReal_le_one
  have hh_int : ∀ ν : Measure (Config d n), [IsFiniteMeasure ν] → Integrable h ν :=
    fun ν _ => Integrable.of_bound hh_meas.stronglyMeasurable.aestronglyMeasurable 1
      (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (hh_nn ω)]
        exact hh_le ω)
  have hh_sq_int : ∀ ν : Measure (Config d n), [IsFiniteMeasure ν] →
      Integrable (fun ω => h ω ^ 2) ν :=
    fun ν _ => Integrable.of_bound
      ((continuous_pow 2).measurable.comp hh_meas).stronglyMeasurable.aestronglyMeasurable 1
      (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [hh_nn ω, hh_le ω])
  have hce1 : ∀ᵐ (ω : Config d n) ∂μ, ∫ ω', h ω' ∂(ergodicKernel μ ω) = h ω := by
    have hae := (condExp_ae_eq_integral_condExpKernel (aeInvShift_le μ) (hh_int μ)).symm
    rw [condExp_of_stronglyMeasurable (aeInvShift_le μ) hh_sm_I (hh_int μ)] at hae
    filter_upwards [hae] with ω hω
    rwa [ergodicKernel_apply]
  have hce2 : ∀ᵐ (ω : Config d n) ∂μ, ∫ ω', h ω' ^ 2 ∂(ergodicKernel μ ω) = h ω ^ 2 := by
    have hae := (condExp_ae_eq_integral_condExpKernel (aeInvShift_le μ) (hh_sq_int μ)).symm
    rw [condExp_of_stronglyMeasurable (aeInvShift_le μ) hh_sq_sm_I (hh_sq_int μ)] at hae
    filter_upwards [hae] with ω hω
    rwa [ergodicKernel_apply]
  filter_upwards [hce1, hce2] with ω hω1 hω2
  let ν : Measure (Config d n) := ergodicKernel μ ω
  haveI : IsProbabilityMeasure ν := inferInstance
  have hdiff_int : Integrable (fun ω' => (h ω' - h ω) ^ 2) ν := by
    have hexpand : (fun ω' => (h ω' - h ω) ^ 2) =
        fun ω' => (h ω' ^ 2 - (2 * h ω) * h ω') + h ω ^ 2 := by
      funext ω'
      ring
    rw [hexpand]
    exact ((hh_sq_int ν).sub ((hh_int ν).const_mul (2 * h ω))).add (integrable_const (h ω ^ 2))
  have hint_zero : ∫ ω', (h ω' - h ω) ^ 2 ∂ν = 0 := by
    have hexpand : (fun ω' => (h ω' - h ω) ^ 2) =
        fun ω' => (h ω' ^ 2 - (2 * h ω) * h ω') + h ω ^ 2 := by
      funext ω'
      ring
    have hmul_int : Integrable (fun ω' => (2 * h ω) * h ω') ν :=
      (hh_int ν).const_mul (2 * h ω)
    have hsub_int : Integrable (fun ω' => h ω' ^ 2 - (2 * h ω) * h ω') ν :=
      (hh_sq_int ν).sub hmul_int
    rw [hexpand,
      integral_add hsub_int (integrable_const (h ω ^ 2)),
      integral_sub (hh_sq_int ν) hmul_int,
      integral_const_mul, integral_const, probReal_univ, one_smul]
    change (∫ ω', h ω' ^ 2 ∂(ergodicKernel μ ω) -
      (2 * h ω) * ∫ ω', h ω' ∂(ergodicKernel μ ω)) + h ω ^ 2 = 0
    rw [hω1, hω2]
    ring
  have hae_zero : (fun ω' => (h ω' - h ω) ^ 2) =ᵐ[ν] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hdiff_int).mp hint_zero
  filter_upwards [hae_zero] with ω' hω'
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hω')

private lemma exists_subseq_ae_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ϕ : ℕ → Ω → ℝ}
    (hϕ_int : ∀ N, Integrable (ϕ N) μ) (hϕ_nn : ∀ N ω, 0 ≤ ϕ N ω)
    (hϕ_lim : Tendsto (fun N => ∫ ω, ϕ N ω ∂μ) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, (∀ m, 1 ≤ ns m) ∧
      ∀ᵐ (ω : Ω) ∂μ, Tendsto (fun m => ϕ (ns m) ω) atTop (𝓝 0) := by
  have heLp : ∀ N, eLpNorm (ϕ N - (0 : Ω → ℝ)) 1 μ = ENNReal.ofReal (∫ ω, ϕ N ω ∂μ) := by
    intro N
    rw [sub_zero, eLpNorm_one_eq_lintegral_enorm (hϕ_int N).aestronglyMeasurable,
      ofReal_integral_eq_lintegral_ofReal (hϕ_int N) (ae_of_all _ (hϕ_nn N))]
    exact lintegral_congr fun ω => Real.enorm_eq_ofReal (hϕ_nn N ω)
  have heLp_lim : Tendsto (fun N => eLpNorm (ϕ N - (0 : Ω → ℝ)) 1 μ) atTop (𝓝 0) := by
    simp_rw [heLp]
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp hϕ_lim
  have htm : TendstoInMeasure μ ϕ atTop (0 : Ω → ℝ) :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero heLp_lim
  obtain ⟨ms, hms_mono, hms_ae⟩ := htm.exists_seq_tendsto_ae
  refine ⟨fun m => ms (m + 1),
    fun m => (Nat.le_add_left 1 m).trans (hms_mono.id_le (m + 1)), ?_⟩
  filter_upwards [hms_ae] with ω hω
  exact hω.comp (tendsto_add_atTop_nat 1)

private lemma exists_subseq_ae_boxAvgFun_sq_tendsto_zero {d n : ℕ} [NeZero d]
    {μ : Measure (Config d n)} [IsProbabilityMeasure μ] (hstat : IsStationary μ)
    {G : Set (Config d n)} (hG : MeasurableSet G) :
    ∃ ns : ℕ → ℕ, (∀ m, 1 ≤ ns m) ∧
      ∀ᵐ (ω : Config d n) ∂μ,
        Tendsto (fun m => ∫ ω', (boxAvgFun G (ns m) ω' - (ergodicKernel μ ω).real G) ^ 2
          ∂(ergodicKernel μ ω)) atTop (𝓝 0) := by
  let h : Config d n → ℝ := fun ω => (ergodicKernel μ ω).real G
  have hh_meas : Measurable h := ((ergodicKernel μ).measurable_coe hG).ennreal_toReal
  have hg_int : ∀ N : ℕ, Integrable (fun ω' => (boxAvgFun G N ω' - h ω') ^ 2) μ := by
    intro N
    have hg_meas : Measurable (fun ω' => (boxAvgFun G N ω' - h ω') ^ 2) :=
      (continuous_pow 2).measurable.comp ((measurable_boxAvgFun hG N).sub hh_meas)
    refine Integrable.of_bound hg_meas.stronglyMeasurable.aestronglyMeasurable 4
      (ae_of_all _ fun ω' => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hb0 : 0 ≤ boxAvgFun G N ω' := boxAvgFun_nonneg G N ω'
    have hb1 : boxAvgFun G N ω' ≤ 1 := boxAvgFun_le_one G N ω'
    have hh0 : 0 ≤ h ω' := measureReal_nonneg
    have hh1 : h ω' ≤ 1 := measureReal_le_one
    nlinarith
  let ϕ : ℕ → Config d n → ℝ := fun N ω =>
    ∫ ω', (boxAvgFun G N ω' - h ω') ^ 2 ∂(ergodicKernel μ ω)
  have hϕ_int : ∀ N : ℕ, Integrable (ϕ N) μ := by
    intro N
    have hint : Integrable
        (fun ω => ∫ ω', (boxAvgFun G N ω' - h ω') ^ 2 ∂(condExpKernel μ (aeInvShift μ) ω)) μ :=
      (hg_int N).integral_condExpKernel
    convert hint using 1
    funext ω
    dsimp only [ϕ]
    rw [ergodicKernel_apply]
  have hϕ_nn : ∀ (N : ℕ) (ω : Config d n), 0 ≤ ϕ N ω :=
    fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hϕ_lim : Tendsto (fun N => ∫ ω, ϕ N ω ∂μ) atTop (𝓝 0) := by
    have hlim := tendsto_boxAvgFun_L2_sq hstat hG
    convert hlim using 1
    funext N
    exact (integral_eq_integral_ergodicKernel μ (hg_int N)).symm
  obtain ⟨ns, hns_pos, hns_ae⟩ := exists_subseq_ae_tendsto_zero hϕ_int hϕ_nn hϕ_lim
  refine ⟨ns, hns_pos, ?_⟩
  filter_upwards [hns_ae, ae_ergodicKernel_real_eq_self hG] with ω hω_lim hω_self
  have hcongr : ∀ m : ℕ,
      ∫ ω', (boxAvgFun G (ns m) ω' - (ergodicKernel μ ω).real G) ^ 2 ∂(ergodicKernel μ ω) =
        ϕ (ns m) ω := by
    intro m
    dsimp only [ϕ, h]
    refine integral_congr_ae ?_
    filter_upwards [hω_self] with ω' hω'
    rw [hω']
  simp_rw [hcongr]
  exact hω_lim

private lemma setIntegral_boxAvgFun_of_invariant {d n : ℕ} {ν : Measure (Config d n)}
    [IsProbabilityMeasure ν] (hν_stat : IsStationary ν)
    {G s : Set (Config d n)} (hG : MeasurableSet G) (hs : MeasurableSet s)
    (hs_inv : ∀ z : Site d, shiftSite z ⁻¹' s = s)
    {N : ℕ} (hN : 1 ≤ N) :
    ∫ ω' in s, boxAvgFun G N ω' ∂ν = ν.real (G ∩ s) := by
  unfold boxAvgFun
  rw [integral_const_mul, integral_finsetSum]
  · have hterm : ∀ k ∈ natBox d N,
        ∫ ω' in s, G.indicator (fun _ => (1 : ℝ)) (shiftSite (fun i => (k i : ℤ)) ω') ∂ν =
          ν.real (G ∩ s) := by
      intro k _
      let z : Site d := fun i => (k i : ℤ)
      change ∫ ω' in s, G.indicator (fun _ => (1 : ℝ)) (shiftSite z ω') ∂ν = ν.real (G ∩ s)
      have hind : (fun ω' : Config d n => G.indicator (fun _ => (1 : ℝ)) (shiftSite z ω')) =
          (shiftSite z ⁻¹' G).indicator (fun _ => (1 : ℝ)) := by
        funext ω'
        by_cases h : shiftSite z ω' ∈ G <;> simp [Set.indicator, h]
      rw [hind, setIntegral_indicator_one ν (measurable_shiftSite z hG)]
      have hinter : shiftSite z ⁻¹' G ∩ s = shiftSite z ⁻¹' (G ∩ s) := by
        conv_lhs => rw [← hs_inv z]
        rfl
      rw [hinter, measureReal_def,
        ← Measure.map_apply (measurable_shiftSite z) (hG.inter hs),
        hν_stat z, ← measureReal_def]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, natBox,
      Fintype.card_piFinset_const, Finset.card_range, Nat.cast_pow,
      inv_mul_cancel_left₀ (pow_ne_zero d (Nat.cast_ne_zero.mpr (by omega)))]
  · intro k _
    refine Integrable.of_bound
      (((measurable_const.indicator hG).comp
        (measurable_shiftSite _)).stronglyMeasurable.aestronglyMeasurable)
      1 (ae_of_all _ fun ω' => ?_)
    by_cases h : shiftSite (fun i => (k i : ℤ)) ω' ∈ G <;> simp [h]

private lemma measureReal_inter_eq_mul_of_boxAvg_tendsto {d n : ℕ} [NeZero d]
    {ν : Measure (Config d n)} [IsProbabilityMeasure ν] (hν_stat : IsStationary ν)
    {G s : Set (Config d n)} (hG : MeasurableSet G) (hs : MeasurableSet s)
    (hs_inv : ∀ z : Site d, shiftSite z ⁻¹' s = s)
    {ns : ℕ → ℕ} (hns_pos : ∀ m, 1 ≤ ns m)
    (hlim : Tendsto (fun m => ∫ ω', (boxAvgFun G (ns m) ω' - ν.real G) ^ 2 ∂ν)
      atTop (𝓝 0)) :
    ν.real (G ∩ s) = ν.real s * ν.real G := by
  suffices hall : ∀ ε : ℝ, 0 < ε → |ν.real (G ∩ s) - ν.real s * ν.real G| ≤ 2 * ε by
    have h0 : |ν.real (G ∩ s) - ν.real s * ν.real G| ≤ 0 := by
      by_contra hpos
      push_neg at hpos
      have hhalf := hall (|ν.real (G ∩ s) - ν.real s * ν.real G| / 4) (by linarith)
      linarith
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)
  intro ε hε
  have h4pos : 0 < 4 * ε ^ 2 := by positivity
  have h4ε : 0 < 4 * ε := by positivity
  obtain ⟨m, hm⟩ := (Metric.tendsto_nhds.mp hlim (4 * ε ^ 2) h4pos).exists
  have hsq_nn : 0 ≤ ∫ ω', (boxAvgFun G (ns m) ω' - ν.real G) ^ 2 ∂ν :=
    integral_nonneg fun _ => sq_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsq_nn] at hm
  let diff : Config d n → ℝ := fun ω' => boxAvgFun G (ns m) ω' - ν.real G
  have hdiff_int : Integrable diff ν :=
    (integrable_boxAvgFun ν hG (ns m)).sub (integrable_const (ν.real G))
  have hdiff_sq_int : Integrable (fun ω' => diff ω' ^ 2) ν := by
    have hmeas : Measurable (fun ω' => diff ω' ^ 2) :=
      (continuous_pow 2).measurable.comp ((measurable_boxAvgFun hG (ns m)).sub measurable_const)
    refine Integrable.of_bound hmeas.stronglyMeasurable.aestronglyMeasurable 4
      (ae_of_all _ fun ω' => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hb0 : 0 ≤ boxAvgFun G (ns m) ω' := boxAvgFun_nonneg G (ns m) ω'
    have hb1 : boxAvgFun G (ns m) ω' ≤ 1 := boxAvgFun_le_one G (ns m) ω'
    have hg0 : 0 ≤ ν.real G := measureReal_nonneg
    have hg1 : ν.real G ≤ 1 := measureReal_le_one
    dsimp only [diff]
    nlinarith
  have hId1 : ν.real (G ∩ s) = ∫ ω' in s, boxAvgFun G (ns m) ω' ∂ν :=
    (setIntegral_boxAvgFun_of_invariant hν_stat hG hs hs_inv (hns_pos m)).symm
  have hId2 : ν.real s * ν.real G = ∫ _ω' in s, ν.real G ∂ν := by
    rw [setIntegral_const, smul_eq_mul]
  have hpt : ∀ ω' : Config d n, ‖diff ω'‖ ≤ ε + (4 * ε)⁻¹ * (diff ω' ^ 2) := by
    intro ω'
    rw [← mul_le_mul_iff_left₀ h4ε]
    have hrhs : (ε + (4 * ε)⁻¹ * (diff ω' ^ 2)) * (4 * ε) = 4 * ε ^ 2 + diff ω' ^ 2 := by
      calc
        (ε + (4 * ε)⁻¹ * (diff ω' ^ 2)) * (4 * ε)
            = 4 * ε ^ 2 + diff ω' ^ 2 * ((4 * ε)⁻¹ * (4 * ε)) := by ring
        _ = 4 * ε ^ 2 + diff ω' ^ 2 := by rw [inv_mul_cancel₀ h4ε.ne', mul_one]
    rw [hrhs]
    have hnorm_sq : ‖diff ω'‖ ^ 2 = diff ω' ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (‖diff ω'‖ - 2 * ε)]
  calc
    |ν.real (G ∩ s) - ν.real s * ν.real G|
        = ‖∫ ω' in s, diff ω' ∂ν‖ := by
          rw [hId1, hId2, ← integral_sub
            (integrable_boxAvgFun ν hG (ns m)).integrableOn
            (integrable_const (ν.real G)).integrableOn, Real.norm_eq_abs]
    _ ≤ ∫ ω' in s, ‖diff ω'‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ ω', ‖diff ω'‖ ∂ν :=
          setIntegral_le_integral hdiff_int.norm (ae_of_all _ fun _ => norm_nonneg _)
    _ ≤ ∫ ω', (ε + (4 * ε)⁻¹ * (diff ω' ^ 2)) ∂ν :=
          integral_mono hdiff_int.norm
            ((integrable_const ε).add (hdiff_sq_int.const_mul ((4 * ε)⁻¹))) hpt
    _ = ε + (4 * ε)⁻¹ * ∫ ω', diff ω' ^ 2 ∂ν := by
          rw [integral_add (integrable_const ε) (hdiff_sq_int.const_mul ((4 * ε)⁻¹)),
            integral_const, smul_eq_mul, integral_const_mul]
          have huniv : ν.real Set.univ = 1 := by simp [measureReal_def]
          rw [huniv, one_mul]
    _ ≤ ε + (4 * ε)⁻¹ * (4 * ε ^ 2) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hm.le (inv_nonneg.mpr h4ε.le))
    _ = 2 * ε := by
          calc
            ε + (4 * ε)⁻¹ * (4 * ε ^ 2)
                = ε + ((4 * ε)⁻¹ * (4 * ε)) * ε := by ring
            _ = 2 * ε := by
                rw [inv_mul_cancel₀ h4ε.ne']
                ring

private lemma ae_isErgodicShift_ergodicKernel
    {d n : ℕ} [NeZero d] {μ : Measure (Config d n)}
    [IsProbabilityMeasure μ] (hstat : IsStationary μ) :
    ∀ᵐ (ω : Config d n) ∂μ, IsErgodicShift (ergodicKernel μ ω) := by
  have hall : ∀ᵐ (ω : Config d n) ∂μ, ∀ (k : ℕ),
      ∀ G ∈ MeasurableSpace.countablePartition (Config d n) k,
        ∃ ns : ℕ → ℕ, (∀ m, 1 ≤ ns m) ∧
          Tendsto (fun m =>
            ∫ ω', (boxAvgFun G (ns m) ω' - (ergodicKernel μ ω).real G) ^ 2
              ∂(ergodicKernel μ ω)) atTop (𝓝 0) := by
    rw [ae_all_iff]
    intro k
    rw [ae_ball_iff (MeasurableSpace.finite_countablePartition (Config d n) k).countable]
    intro G hG
    obtain ⟨ns, hns_pos, hns_ae⟩ := exists_subseq_ae_boxAvgFun_sq_tendsto_zero hstat
      (MeasurableSpace.measurableSet_countablePartition k hG)
    filter_upwards [hns_ae] with ω hω
    exact ⟨ns, hns_pos, hω⟩
  filter_upwards [ae_isStationary_ergodicKernel hstat, hall] with ω hω_stat hω_erg
  refine ⟨inferInstance, hω_stat, fun s hs hs_inv => ?_⟩
  let ν : Measure (Config d n) := ergodicKernel μ ω
  haveI : IsProbabilityMeasure ν := inferInstance
  have hrestrict_eq : ν.restrict s = ν s • ν := by
    refine measure_ext_of_countablePartition ?_ ?_
    · simp [Measure.restrict_apply MeasurableSet.univ, Measure.smul_apply]
    · intro k G hG
      have hG_meas : MeasurableSet G := MeasurableSpace.measurableSet_countablePartition k hG
      obtain ⟨ns, hns_pos, hlim⟩ := hω_erg k G hG
      have hreal : ν.real (G ∩ s) = ν.real s * ν.real G :=
        measureReal_inter_eq_mul_of_boxAvg_tendsto hω_stat hG_meas hs hs_inv hns_pos hlim
      rw [Measure.restrict_apply hG_meas, Measure.smul_apply, smul_eq_mul,
        ← ofReal_measureReal (measure_ne_top ν (G ∩ s)), hreal,
        ENNReal.ofReal_mul measureReal_nonneg,
        ofReal_measureReal (measure_ne_top ν s),
        ofReal_measureReal (measure_ne_top ν G)]
  have hc := congrArg (fun m : Measure (Config d n) => m sᶜ) hrestrict_eq
  simp only [Measure.restrict_apply hs.compl, Set.compl_inter_self, measure_empty,
    Measure.smul_apply, smul_eq_mul] at hc
  exact mul_eq_zero.mp hc.symm

/-! ### Step 5: Almost every fibre `ergodicKernel μ ω` is a zero-field Gibbs state at `β` -/

private lemma continuous_glue_uncurry {d n : ℕ} (Λ : Finset (Site d)) :
    Continuous (fun p : (Λ → Spin n) × Config d n => glue Λ p.1 p.2) := by
  refine continuous_pi fun x => ?_
  by_cases hx : x ∈ Λ
  · simp only [glue, hx, dite_true]
    exact (continuous_apply (⟨x, hx⟩ : Λ)).comp continuous_fst
  · simp only [glue, hx, dite_false]
    exact (continuous_apply x).comp continuous_snd

private lemma continuous_edgeEnergy {d n : ℕ} (β : ℝ) (Λ : Finset (Site d)) :
    Continuous (edgeEnergy (d := d) (n := n) β Λ) := by
  unfold edgeEnergy
  refine continuous_const.mul (continuous_finsetSum _ fun e _ => ?_)
  refine Sym2.ind (fun x y => ?_) e
  change Continuous (fun η : Config d n => spinDot (η x) (η y))
  have hpair : Continuous (fun η : Config d n => (η x, η y)) :=
    (continuous_apply x).prodMk (continuous_apply y)
  exact (continuous_spinDot (n := n)).comp hpair

private lemma measurable_zeroFieldGibbsKernel_apply {d n : ℕ} [NeZero n]
    (β : ℝ) (Λ : Finset (Site d)) {A : Set (Config d n)} (hA : MeasurableSet A) :
    Measurable (fun ω : Config d n => zeroFieldGibbsKernel β Λ ω A) := by
  have hglue_cont : Continuous (fun p : (Λ → Spin n) × Config d n => glue Λ p.1 p.2) :=
    continuous_glue_uncurry Λ
  have hexp_cont : Continuous
      (fun p : (Λ → Spin n) × Config d n => Real.exp (edgeEnergy β Λ (glue Λ p.1 p.2))) :=
    Real.continuous_exp.comp ((continuous_edgeEnergy β Λ).comp hglue_cont)
  have hZ_sm : StronglyMeasurable
      (fun ω : Config d n => ∫ τ, Real.exp (edgeEnergy β Λ (glue Λ τ ω)) ∂(refMeasure Λ n)) :=
    hexp_cont.measurable.stronglyMeasurable.integral_prod_left'
  have hF_meas : Measurable (fun p : (Λ → Spin n) × Config d n =>
      ((fun q : (Λ → Spin n) × Config d n => glue Λ q.1 q.2) ⁻¹' A).indicator
        (fun q => ENNReal.ofReal (Real.exp (edgeEnergy β Λ (glue Λ q.1 q.2)) /
          ∫ τ, Real.exp (edgeEnergy β Λ (glue Λ τ q.2)) ∂(refMeasure Λ n))) p) := by
    refine Measurable.indicator ?_ (hglue_cont.measurable hA)
    exact (hexp_cont.measurable.div (hZ_sm.measurable.comp measurable_snd)).ennreal_ofReal
  have hlin : Measurable (fun ω : Config d n =>
      ∫⁻ σ, ((fun q : (Λ → Spin n) × Config d n => glue Λ q.1 q.2) ⁻¹' A).indicator
        (fun q => ENNReal.ofReal (Real.exp (edgeEnergy β Λ (glue Λ q.1 q.2)) /
          ∫ τ, Real.exp (edgeEnergy β Λ (glue Λ τ q.2)) ∂(refMeasure Λ n))) (σ, ω)
        ∂(refMeasure Λ n)) :=
    hF_meas.lintegral_prod_left'
  convert hlin using 1
  funext ω
  rw [zeroFieldGibbsKernel, Measure.map_apply (continuous_glue Λ ω).measurable hA,
    zeroFieldGibbsInterior, tilted_apply (refMeasure Λ n),
    ← lintegral_indicator ((continuous_glue Λ ω).measurable hA)]
  refine lintegral_congr fun σ => ?_
  by_cases hσ : glue Λ σ ω ∈ A <;> simp [Set.indicator, hσ]

private def gibbsMarkovKernel (n : ℕ) [NeZero n] {d : ℕ} (β : ℝ) (Λ : Finset (Site d)) :
    Kernel (Config d n) (Config d n) where
  toFun := zeroFieldGibbsKernel β Λ
  measurable' := Measure.measurable_of_measurable_coe _ fun _ hA =>
    measurable_zeroFieldGibbsKernel_apply β Λ hA

private instance gibbsMarkovKernel_isMarkovKernel (n : ℕ) [NeZero n] {d : ℕ}
    (β : ℝ) (Λ : Finset (Site d)) :
    IsMarkovKernel (gibbsMarkovKernel n β Λ) :=
  ⟨fun ω => by
    change IsProbabilityMeasure (zeroFieldGibbsKernel β Λ ω)
    infer_instance⟩

private lemma abs_setIntegral_sub_le_measureReal_symmDiff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {s t : Set Ω}
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    {φ : Ω → ℝ} (hφ_int : Integrable φ μ)
    (hφ_nn : ∀ ω, 0 ≤ φ ω) (hφ_le : ∀ ω, φ ω ≤ 1) :
    |∫ ω in s, φ ω ∂μ - ∫ ω in t, φ ω ∂μ| ≤ μ.real (s ∆ t) := by
  rw [← integral_indicator hs, ← integral_indicator ht,
    ← integral_sub (hφ_int.indicator hs) (hφ_int.indicator ht), ← Real.norm_eq_abs]
  have hdiff_norm_int : Integrable (fun ω => ‖s.indicator φ ω - t.indicator φ ω‖) μ :=
    ((hφ_int.indicator hs).sub (hφ_int.indicator ht)).norm
  calc
    ‖∫ ω, (s.indicator φ ω - t.indicator φ ω) ∂μ‖
        ≤ ∫ ω, ‖s.indicator φ ω - t.indicator φ ω‖ ∂μ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ ω, (s ∆ t).indicator (fun _ => (1 : ℝ)) ω ∂μ := by
          refine integral_mono hdiff_norm_int
            ((integrable_const (1 : ℝ)).indicator (hs.symmDiff ht)) fun ω => ?_
          by_cases hωs : ω ∈ s <;> by_cases hωt : ω ∈ t
          · have hnot : ω ∉ s ∆ t := by simp [Set.mem_symmDiff, hωs, hωt]
            rw [Set.indicator_of_mem hωs, Set.indicator_of_mem hωt,
              Set.indicator_of_notMem hnot, sub_self, norm_zero]
          · have hmem : ω ∈ s ∆ t := by simp [Set.mem_symmDiff, hωs, hωt]
            rw [Set.indicator_of_mem hωs, Set.indicator_of_notMem hωt, sub_zero,
              Set.indicator_of_mem hmem, Real.norm_of_nonneg (hφ_nn ω)]
            exact hφ_le ω
          · have hmem : ω ∈ s ∆ t := by simp [Set.mem_symmDiff, hωs, hωt]
            rw [Set.indicator_of_notMem hωs, Set.indicator_of_mem hωt, zero_sub,
              norm_neg, Set.indicator_of_mem hmem, Real.norm_of_nonneg (hφ_nn ω)]
            exact hφ_le ω
          · have hnot : ω ∉ s ∆ t := by simp [Set.mem_symmDiff, hωs, hωt]
            rw [Set.indicator_of_notMem hωs, Set.indicator_of_notMem hωt,
              Set.indicator_of_notMem hnot, sub_self, norm_zero]
    _ = μ.real (s ∆ t) := by
          rw [← setIntegral_univ, setIntegral_indicator_one μ (hs.symmDiff ht), Set.inter_univ]

private lemma setIntegral_zeroFieldGibbsKernel_real_eq {d n : ℕ} [NeZero d] [NeZero n]
    (β : ℝ) {μ : Measure (Config d n)}
    (hgibbs : IsZeroFieldGibbsState β μ) (hstat : IsStationary μ)
    (Λ : Finset (Site d)) {A : Set (Config d n)} (hA : MeasurableSet A)
    {s : Set (Config d n)} (hs : MeasurableSet[aeInvShift μ] s) :
    ∫ ω in s, (zeroFieldGibbsKernel β Λ ω).real A ∂μ =
      ∫ ω in s, A.indicator (fun _ => (1 : ℝ)) ω ∂μ := by
  haveI : IsProbabilityMeasure μ := hgibbs.1
  let f : Config d n → ℝ := fun ω => (zeroFieldGibbsKernel β Λ ω).real A
  let g : Config d n → ℝ := A.indicator (fun _ => (1 : ℝ))
  have hf_meas : Measurable f := (measurable_zeroFieldGibbsKernel_apply β Λ hA).ennreal_toReal
  have hf_nn : ∀ ω, 0 ≤ f ω := fun _ => measureReal_nonneg
  have hf_le : ∀ ω, f ω ≤ 1 := fun _ => measureReal_le_one
  have hf_int : Integrable f μ :=
    Integrable.of_bound hf_meas.stronglyMeasurable.aestronglyMeasurable 1
      (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (hf_nn ω)]
        exact hf_le ω)
  have hg_nn : ∀ ω, 0 ≤ g ω := fun ω => by
    by_cases hω : ω ∈ A <;> simp [g, hω]
  have hg_le : ∀ ω, g ω ≤ 1 := fun ω => by
    by_cases hω : ω ∈ A <;> simp [g, hω]
  have hg_int : Integrable g μ := (integrable_const (1 : ℝ)).indicator hA
  suffices h_all_eps : ∀ ε : ℝ, 0 < ε →
      |∫ ω in s, f ω ∂μ - ∫ ω in s, g ω ∂μ| ≤ 2 * ε by
    have h0 : |∫ ω in s, f ω ∂μ - ∫ ω in s, g ω ∂μ| ≤ 0 := by
      by_contra hpos
      push_neg at hpos
      have hhalf := h_all_eps (|∫ ω in s, f ω ∂μ - ∫ ω in s, g ω ∂μ| / 4) (by linarith)
      linarith
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)
  intro ε hε
  have hdense := Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite μ
    (isSetAlgebra_measurableCylinders (α := fun _ : Site d => Spin n))
    generateFrom_measurableCylinders.symm
  obtain ⟨C, hC_mem, hμC⟩ := hdense.approx s hs.1 (measure_ne_top μ s) ε hε
  obtain ⟨Δ, B, hB, rfl⟩ := (mem_measurableCylinders C).mp hC_mem
  let i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  let M : ℕ := Λ.sup (fun y => (y i₀).natAbs) + Δ.sup (fun x => (x i₀).natAbs) + 1
  let z : Site d := fun _ => (M : ℤ)
  have hz_disj : ∀ x ∈ Δ, x + z ∉ Λ := by
    intro x hx hxΛ
    have hx_le : (x i₀).natAbs ≤ Δ.sup (fun u => (u i₀).natAbs) :=
      Finset.le_sup (f := fun u : Site d => (u i₀).natAbs) hx
    have hy_le : ((x + z) i₀).natAbs ≤ Λ.sup (fun v => (v i₀).natAbs) :=
      Finset.le_sup (f := fun v : Site d => (v i₀).natAbs) hxΛ
    have hcoord : (x + z) i₀ = x i₀ + (M : ℤ) := rfl
    have hx_neg : -((x i₀).natAbs : ℤ) ≤ x i₀ := by
      cases x i₀ <;> simp [Int.natAbs] <;> omega
    have hy_pos : (x + z) i₀ ≤ (((x + z) i₀).natAbs : ℤ) := by
      cases (x + z) i₀ <;> simp [Int.natAbs] <;> omega
    omega
  let C' : Set (Config d n) := shiftSite z ⁻¹' cylinder Δ B
  have hC'_meas : MeasurableSet C' := measurable_shiftSite z hB.cylinder
  have hC'_glue : ∀ (ω : Config d n) (σ : Λ → Spin n), glue Λ σ ω ∈ C' ↔ ω ∈ C' := by
    intro ω σ
    simp only [C', Set.mem_preimage, mem_cylinder]
    have hrestr : Δ.restrict (shiftSite z (glue Λ σ ω)) = Δ.restrict (shiftSite z ω) := by
      funext ⟨x, hx⟩
      simp only [Finset.restrict_def, shiftSite, glue, dif_neg (hz_disj x hx)]
    rw [hrestr]
  have hkern_inter : ∀ ω : Config d n,
      zeroFieldGibbsKernel β Λ ω (A ∩ C') =
        C'.indicator (fun ω' => zeroFieldGibbsKernel β Λ ω' A) ω := by
    intro ω
    rw [zeroFieldGibbsKernel, Measure.map_apply (continuous_glue Λ ω).measurable (hA.inter hC'_meas)]
    by_cases hω : ω ∈ C'
    · have hpre : (fun σ : Λ → Spin n => glue Λ σ ω) ⁻¹' (A ∩ C') =
          (fun σ : Λ → Spin n => glue Λ σ ω) ⁻¹' A := by
        ext σ
        simp [hC'_glue ω σ, hω]
      rw [hpre, Set.indicator_of_mem hω, zeroFieldGibbsKernel,
        Measure.map_apply (continuous_glue Λ ω).measurable hA]
    · have hpre : (fun σ : Λ → Spin n => glue Λ σ ω) ⁻¹' (A ∩ C') = ∅ := by
        ext σ
        simp [hC'_glue ω σ, hω]
      rw [hpre, measure_empty, Set.indicator_of_notMem hω]
  have hC'_dlr_ennreal : μ (A ∩ C') = ∫⁻ ω in C', zeroFieldGibbsKernel β Λ ω A ∂μ := by
    rw [hgibbs.2 Λ (A ∩ C') (hA.inter hC'_meas), ← lintegral_indicator hC'_meas]
    exact lintegral_congr hkern_inter
  have hC'_dlr : ∫ ω in C', f ω ∂μ = ∫ ω in C', g ω ∂μ := by
    dsimp only [f, g]
    rw [setIntegral_indicator_one μ hA, measureReal_def, hC'_dlr_ennreal]
    simp_rw [measureReal_def]
    exact integral_toReal
      (measurable_zeroFieldGibbsKernel_apply β Λ hA).aemeasurable
      (ae_of_all _ fun _ => measure_lt_top _ _)
  have hμC' : μ (s ∆ C') < ENNReal.ofReal ε := by
    have hae : s ∆ C' =ᵐ[μ] shiftSite z ⁻¹' (s ∆ cylinder Δ B) := by
      rw [Set.preimage_symmDiff]
      exact ae_eq_set_symmDiff (hs.2 z).symm Filter.EventuallyEq.rfl
    rw [measure_congr hae, ← Measure.map_apply (measurable_shiftSite z)
      (hs.1.symmDiff hB.cylinder), hstat z]
    exact hμC
  have hrealC' : μ.real (s ∆ C') ≤ ε := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal hε.le hμC'.le
  have hbf := abs_setIntegral_sub_le_measureReal_symmDiff μ hs.1 hC'_meas hf_int hf_nn hf_le
  have hbg := abs_setIntegral_sub_le_measureReal_symmDiff μ hs.1 hC'_meas hg_int hg_nn hg_le
  calc
    |∫ ω in s, f ω ∂μ - ∫ ω in s, g ω ∂μ|
        = |(∫ ω in s, f ω ∂μ - ∫ ω in C', f ω ∂μ) +
            (∫ ω in C', g ω ∂μ - ∫ ω in s, g ω ∂μ)| := by
          rw [hC'_dlr]
          ring_nf
    _ ≤ |∫ ω in s, f ω ∂μ - ∫ ω in C', f ω ∂μ| +
          |∫ ω in s, g ω ∂μ - ∫ ω in C', g ω ∂μ| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_sub_comm (∫ ω in C', g ω ∂μ) (∫ ω in s, g ω ∂μ)]
    _ ≤ μ.real (s ∆ C') + μ.real (s ∆ C') := add_le_add hbf hbg
    _ ≤ ε + ε := add_le_add hrealC' hrealC'
    _ = 2 * ε := by ring

private lemma ae_ergodicKernel_eq_gibbsMarkovKernel_comp_apply
    {d n : ℕ} [NeZero d] [NeZero n] (β : ℝ) {μ : Measure (Config d n)} [IsProbabilityMeasure μ]
    (hgibbs : IsZeroFieldGibbsState β μ) (hstat : IsStationary μ)
    (Λ : Finset (Site d)) {G : Set (Config d n)} (hG : MeasurableSet G) :
    ∀ᵐ (ω : Config d n) ∂μ,
      ergodicKernel μ ω G = (gibbsMarkovKernel n β Λ ∘ₘ ergodicKernel μ ω) G := by
  let f : Config d n → ℝ := fun ω => (zeroFieldGibbsKernel β Λ ω).real G
  have hf_meas : Measurable f := (measurable_zeroFieldGibbsKernel_apply β Λ hG).ennreal_toReal
  have hf_int : ∀ ν : Measure (Config d n), [IsFiniteMeasure ν] → Integrable f ν :=
    fun ν _ => Integrable.of_bound hf_meas.stronglyMeasurable.aestronglyMeasurable 1
      (ae_of_all _ fun _ => by
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact measureReal_le_one)
  have hce_eq : μ[f | aeInvShift μ] =ᵐ[μ] μ⟦G | aeInvShift μ⟧ :=
    condExp_ae_eq_condExp_of_forall_setIntegral_eq (aeInvShift_le μ)
      (hf_int μ) ((integrable_const (1 : ℝ)).indicator hG)
      (fun _ hs => setIntegral_zeroFieldGibbsKernel_real_eq β hgibbs hstat Λ hG hs)
  have hce_f : μ[f | aeInvShift μ] =ᵐ[μ]
      fun ω => ∫ ω', f ω' ∂(condExpKernel μ (aeInvShift μ) ω) :=
    condExp_ae_eq_integral_condExpKernel (aeInvShift_le μ) (hf_int μ)
  have hce_G : (fun ω => (condExpKernel μ (aeInvShift μ) ω).real G) =ᵐ[μ]
      μ⟦G | aeInvShift μ⟧ :=
    condExpKernel_ae_eq_condExp (aeInvShift_le μ) hG
  filter_upwards [hce_f.symm.trans (hce_eq.trans hce_G.symm)] with ω hω
  rw [← ergodicKernel_apply] at hω
  have hofReal := congrArg ENNReal.ofReal hω.symm
  rw [ofReal_measureReal (measure_ne_top _ _)] at hofReal
  rw [hofReal, ofReal_integral_eq_lintegral_ofReal (hf_int (ergodicKernel μ ω))
    (ae_of_all _ fun _ => measureReal_nonneg)]
  dsimp only [f]
  refine (lintegral_congr fun ω' => ofReal_measureReal (measure_ne_top _ _)).trans ?_
  rw [Measure.bind_apply hG (gibbsMarkovKernel n β Λ).aemeasurable]
  rfl

private lemma ae_isZeroFieldGibbsState_ergodicKernel
    {d n : ℕ} [NeZero d] [NeZero n] (β : ℝ) {μ : Measure (Config d n)} [IsProbabilityMeasure μ]
    (hgibbs : IsZeroFieldGibbsState β μ) (hstat : IsStationary μ) :
    ∀ᵐ (ω : Config d n) ∂μ, IsZeroFieldGibbsState β (ergodicKernel μ ω) := by
  have hall : ∀ᵐ (ω : Config d n) ∂μ, ∀ (Λ : Finset (Site d)) (k : ℕ),
      ∀ G ∈ MeasurableSpace.countablePartition (Config d n) k,
        ergodicKernel μ ω G = (gibbsMarkovKernel n β Λ ∘ₘ ergodicKernel μ ω) G := by
    rw [ae_all_iff]
    intro Λ
    rw [ae_all_iff]
    intro k
    rw [ae_ball_iff (MeasurableSpace.finite_countablePartition (Config d n) k).countable]
    intro G hG
    exact ae_ergodicKernel_eq_gibbsMarkovKernel_comp_apply β hgibbs hstat Λ
      (MeasurableSpace.measurableSet_countablePartition k hG)
  filter_upwards [hall] with ω hω
  refine ⟨inferInstance, fun Λ A hA => ?_⟩
  have heq : ergodicKernel μ ω = gibbsMarkovKernel n β Λ ∘ₘ ergodicKernel μ ω := by
    refine measure_ext_of_countablePartition ?_ (hω Λ)
    simp
  conv_lhs => rw [heq]
  rw [Measure.bind_apply hA (gibbsMarkovKernel n β Λ).aemeasurable]
  rfl

/-- **Section 5 — Measurable Ergodic Decomposition for Stationary Gibbs States**:
For every `d ≥ 1`, `n ≥ 1`, `β : ℝ`, and stationary zero-field Gibbs state `μ` at `β`, there
exists a Markov kernel `κ : Kernel (Config d n) (Config d n)` disintegrating `μ` whose fibres
`κ ω` are `μ`-almost surely stationary, translation-ergodic zero-field Gibbs states at `β`. -/
theorem exists_ergodic_gibbs_decomposition
    (d n : ℕ) [NeZero d] [NeZero n] (β : ℝ)
    (μ : Measure (Config d n))
    (hgibbs : IsZeroFieldGibbsState β μ)
    (hstat : IsStationary μ) :
    ∃ κ : Kernel (Config d n) (Config d n),
      IsMarkovKernel κ ∧
      (∀ A : Set (Config d n), MeasurableSet A → μ A = ∫⁻ ω, κ ω A ∂μ) ∧
      (∀ f : Config d n → ℝ, Continuous f →
        ∫ ω, f ω ∂μ = ∫ ω, (∫ ω', f ω' ∂(κ ω)) ∂μ) ∧
      ∀ᵐ ω ∂μ,
        IsZeroFieldGibbsState β (κ ω) ∧
        IsStationary (κ ω) ∧
        IsErgodicShift (κ ω) := by
  haveI : IsProbabilityMeasure μ := hgibbs.1
  refine ⟨ergodicKernel μ, inferInstance, ?_, ?_, ?_⟩
  · intro A hA
    exact measure_eq_lintegral_ergodicKernel μ hA
  · intro f hf
    exact integral_eq_integral_ergodicKernel μ
      (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f))
  · filter_upwards [ae_isZeroFieldGibbsState_ergodicKernel β hgibbs hstat,
      ae_isErgodicShift_ergodicKernel hstat] with ω hω_gibbs hω_erg
    exact ⟨hω_gibbs, hω_erg.2.1, hω_erg⟩

end ErgodicDecomposition

end XYHeisenberg
