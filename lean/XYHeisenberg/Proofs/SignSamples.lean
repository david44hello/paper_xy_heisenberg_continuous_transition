-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Defs.Later
public import XYHeisenberg.Proofs.SampleBrackets
import all XYHeisenberg.Proofs.Sec4EmbeddedIsing

/-! Common-quantile sequential sampling of the embedded Ising sign kernels:
exact pushforward law, joint measurability, translation covariance between
`box` and `shiftedBox`, monotone subset comparison brackets, almost-sure
closing of the brackets and tie exclusion under `HasUniqueSignGibbs`, and
finite-data stabilization under converging amplitudes and exhausting volumes. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Classical
open scoped ENNReal

namespace XYHeisenberg.Sampling

variable {d : ℕ}

/-- Unnormalized Boltzmann weight on `SignConfig d` for the embedded Ising model in finite
volume `D` with amplitude field `r` and exterior sign configuration `τ`. -/
def signWeight (β : ℝ) (r : Site d → ℝ) (D : Finset (Site d)) (τ σ : SignConfig d) : ℝ :=
  Real.exp (∑ e ∈ touchingEdges D,
    embeddedCoupling β r e * edgeSpin (glueSign D (D.restrict σ) τ) e)

/-- Common-quantile sequential sign sampler for `signGibbsKernel β r D τ`, glued to `τ`
outside `D`. -/
def signSample (β : ℝ) (r : Site d → ℝ) (D : Finset (Site d)) (τ : SignConfig d)
    (q : Site d → ℝ) : SignConfig d :=
  glueSign D (D.restrict (CodingFKG.cubeSignSample D (signWeight β r D τ) q)) τ

lemma signWeight_pos (β : ℝ) (r : Site d → ℝ) (D : Finset (Site d)) (τ σ : SignConfig d) :
    0 < signWeight β r D τ σ :=
  Real.exp_pos _

lemma signWeight_congr_on (β : ℝ) (r : Site d → ℝ) (D : Finset (Site d)) (τ : SignConfig d)
    {σ₁ σ₂ : SignConfig d} (h : ∀ z ∈ D, σ₁ z = σ₂ z) :
    signWeight β r D τ σ₁ = signWeight β r D τ σ₂ := by
  unfold signWeight
  have hrest : D.restrict σ₁ = D.restrict σ₂ := by
    ext ⟨z, hz⟩
    exact h z hz
  rw [hrest]

lemma signWeight_congr_boundary (β : ℝ) (r : Site d → ℝ) (D : Finset (Site d))
    {τ₁ τ₂ : SignConfig d} (h : ∀ z ∈ exteriorSites D, τ₁ z = τ₂ z) (σ : SignConfig d) :
    signWeight β r D τ₁ σ = signWeight β r D τ₂ σ := by
  unfold signWeight
  congr 1
  refine Finset.sum_congr rfl fun e he => ?_
  congr 1
  simp only [touchingEdges, Finset.mem_biUnion, Finset.mem_image] at he
  rcases he with ⟨u, hu, v, hv, rfl⟩
  simp only [edgeSpin_mk, glueSign, Finset.restrict, hu, ↓reduceDIte]
  congr 1
  by_cases hvD : v ∈ D
  · simp [hvD]
  · simp only [hvD, ↓reduceDIte]
    rw [h v (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨u, hu, hv⟩, hvD⟩)]

lemma signSample_apply_of_mem (β : ℝ) (r : Site d → ℝ) (D : Finset (Site d))
    (τ : SignConfig d) (q : Site d → ℝ) {x : Site d} (hx : x ∈ D) :
    signSample β r D τ q x = CodingFKG.cubeSignSample D (signWeight β r D τ) q x := by
  simp [signSample, glueSign, hx]

lemma signSample_apply_of_notMem (β : ℝ) (r : Site d → ℝ) (D : Finset (Site d))
    (τ : SignConfig d) (q : Site d → ℝ) {x : Site d} (hx : x ∉ D) :
    signSample β r D τ q x = τ x := by
  simp [signSample, glueSign, hx]

lemma continuous_signWeight_amp_boundary (β : ℝ) (D : Finset (Site d)) (σ : SignConfig d) :
    Continuous (fun p : (Site d → ℝ) × SignConfig d => signWeight β p.1 D p.2 σ) := by
  unfold signWeight
  refine Real.continuous_exp.comp (continuous_finsetSum _ fun e _ => ?_)
  induction e using Sym2.ind with
  | _ u v =>
    simp only [embeddedCoupling, Sym2.lift_mk, edgeSpin_mk]
    have hcoup : Continuous (fun p : (Site d → ℝ) × SignConfig d => β * p.1 u * p.1 v) :=
      (continuous_const.mul ((continuous_apply u).comp continuous_fst)).mul
        ((continuous_apply v).comp continuous_fst)
    have hspin : ∀ z : Site d,
        Continuous (fun p : (Site d → ℝ) × SignConfig d =>
          isingSpin (glueSign D (D.restrict σ) p.2 z)) := by
      intro z
      by_cases hz : z ∈ D
      · simp only [glueSign, hz, ↓reduceDIte]
        exact continuous_const
      · simp only [glueSign, hz, ↓reduceDIte]
        exact (continuous_of_discreteTopology (f := isingSpin)).comp
          ((continuous_apply z).comp continuous_snd)
    exact hcoup.mul ((hspin u).mul (hspin v))

lemma continuous_signWeight_amp (β : ℝ) (D : Finset (Site d)) (τ σ : SignConfig d) :
    Continuous (fun r : Site d → ℝ => signWeight β r D τ σ) :=
  (continuous_signWeight_amp_boundary β D σ).comp (continuous_id.prodMk continuous_const)

private lemma mcomp {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {u : β → γ} {v : α → β} (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun a => u (v a)) :=
  hu.comp hv

theorem measurable_signSample_full (β : ℝ) (D : Finset (Site d)) :
    Measurable (fun p : ((Site d → ℝ) × SignConfig d) × (Site d → ℝ) =>
      signSample β p.1.1 D p.1.2 p.2) := by
  have hcube : Measurable (fun p : ((Site d → ℝ) × SignConfig d) × (Site d → ℝ) =>
      CodingFKG.cubeSignSample D (signWeight β p.1.1 D p.1.2) p.2) :=
    CodingFKG.measurable_cubeSignSample_param D
      (W := fun θ : (Site d → ℝ) × SignConfig d => signWeight β θ.1 D θ.2)
      (fun σ => (continuous_signWeight_amp_boundary β D σ).measurable)
  refine measurable_pi_iff.mpr fun x => ?_
  by_cases hx : x ∈ D
  · simp only [signSample, glueSign, Finset.restrict, hx, ↓reduceDIte]
    exact mcomp (measurable_pi_apply x) hcube
  · simp only [signSample, glueSign, hx, ↓reduceDIte]
    exact mcomp (measurable_pi_apply x) (mcomp measurable_snd measurable_fst)

theorem measurable_signSample_comp {α : Type*} [MeasurableSpace α]
    (β : ℝ) (D : Finset (Site d)) {r : α → Site d → ℝ} {τ : α → SignConfig d}
    {q : α → Site d → ℝ} (hr : Measurable r) (hτ : Measurable τ) (hq : Measurable q) :
    Measurable (fun a => signSample β (r a) D (τ a) (q a)) :=
  @mcomp α (((Site d → ℝ) × SignConfig d) × (Site d → ℝ)) (SignConfig d) _ _ _
    (fun p => signSample β p.1.1 D p.1.2 p.2) (fun a => ((r a, τ a), q a))
    (measurable_signSample_full β D) ((hr.prodMk hτ).prodMk hq)

theorem measurable_signSample_uncurry (β : ℝ) (D : Finset (Site d)) (τ : SignConfig d) :
    Measurable (fun p : (Site d → ℝ) × (Site d → ℝ) => signSample β p.1 D τ p.2) :=
  measurable_signSample_comp β D measurable_fst measurable_const measurable_snd

theorem measurable_signSample (β : ℝ) (r : Site d → ℝ) (D : Finset (Site d)) (τ : SignConfig d) :
    Measurable (signSample β r D τ) :=
  measurable_signSample_comp β D measurable_const measurable_const measurable_id

theorem measurable_signSample_amp (β : ℝ) (D : Finset (Site d)) (τ : SignConfig d)
    (q : Site d → ℝ) :
    Measurable (fun r : Site d → ℝ => signSample β r D τ q) :=
  measurable_signSample_comp β D measurable_id measurable_const measurable_const

/-- Exact expectation formula for `signSample β r D τ` under `CodingFKG.iidQuantiles d`. -/
theorem integral_signSample (β : ℝ) (r : Site d → ℝ) (D : Finset (Site d)) (τ : SignConfig d)
    (F : SignConfig d → ℝ) :
    ∫ q, F (signSample β r D τ q) ∂(CodingFKG.iidQuantiles d) =
      ∫ σ, F σ ∂(signGibbsKernel β r D τ) := by
  let Φ : (Site d → Bool) → ℝ := fun σ => F (glueSign D (D.restrict σ) τ)
  change ∫ q, Φ (CodingFKG.cubeSignSample D (signWeight β r D τ) q) ∂(CodingFKG.iidQuantiles d) = _
  rw [CodingFKG.integral_cubeSignSample D (signWeight_pos β r D τ) Φ]
  have hm : ∀ z : Site d, z ∈ D ↔ z ∈ CodingFKG.sortedSites D :=
    fun _ => CodingFKG.mem_sortedSites.symm
  rw [CodingFKG.sumListBool_eq_sum_finset (CodingFKG.sortedSites D)
      (CodingFKG.sortedSites_nodup D) D hm,
    CodingFKG.sumListBool_eq_sum_finset (CodingFKG.sortedSites D)
      (CodingFKG.sortedSites_nodup D) D hm]
  have hrest : ∀ σ : D → Bool,
      D.restrict (fun z => if hz : z ∈ D then σ ⟨z, hz⟩ else false) = σ := by
    intro σ
    ext ⟨z, hz⟩
    simp [Finset.restrict, hz]
  rw [integral_signGibbsKernel_eq_isingExpect]
  unfold isingExpect isingZ
  congr 1
  · refine Finset.sum_congr rfl fun σ _ => ?_
    dsimp only [Φ, signWeight]
    rw [hrest σ, sum_touchingEdges_eq_isingEnergy]
    rfl
  · refine Finset.sum_congr rfl fun σ _ => ?_
    dsimp only [signWeight]
    rw [hrest σ, sum_touchingEdges_eq_isingEnergy]
    rfl

/-- The exact pushforward law of `signSample β r D τ` under `CodingFKG.iidQuantiles d`
is `signGibbsKernel β r D τ`. -/
theorem map_signSample (β : ℝ) (r : Site d → ℝ) (D : Finset (Site d)) (τ : SignConfig d) :
    (CodingFKG.iidQuantiles d).map (signSample β r D τ) = signGibbsKernel β r D τ := by
  have hm : Measurable (signSample β r D τ) := measurable_signSample β r D τ
  have : IsProbabilityMeasure ((CodingFKG.iidQuantiles d).map (signSample β r D τ)) :=
    idIsProb_map hm
  ext A hA
  have hne₁ : ((CodingFKG.iidQuantiles d).map (signSample β r D τ)) A ≠ ⊤ := measure_ne_top _ A
  have hne₂ : signGibbsKernel β r D τ A ≠ ⊤ := measure_ne_top _ A
  rw [← ENNReal.toReal_eq_toReal_iff' hne₁ hne₂]
  let ind : SignConfig d → ℝ := A.indicator (fun _ => 1)
  have hind₁ : (((CodingFKG.iidQuantiles d).map (signSample β r D τ)) A).toReal =
      ∫ q, ind (signSample β r D τ q) ∂(CodingFKG.iidQuantiles d) := by
    rw [Measure.map_apply hm hA]
    change ((CodingFKG.iidQuantiles d).real (signSample β r D τ ⁻¹' A)) = _
    have hpre : (fun q => ind (signSample β r D τ q)) =
        (signSample β r D τ ⁻¹' A).indicator (fun _ => (1 : ℝ)) := rfl
    rw [hpre, integral_indicator_const _ (hA.preimage hm), smul_eq_mul, mul_one]
  have hind₂ : (signGibbsKernel β r D τ A).toReal =
      ∫ σ, ind σ ∂(signGibbsKernel β r D τ) := by
    change (signGibbsKernel β r D τ).real A = _
    rw [← mul_one ((signGibbsKernel β r D τ).real A), ← smul_eq_mul,
      ← integral_indicator_const (1 : ℝ) hA]
  rw [hind₁, hind₂, integral_signSample]

/-! ### Translation Covariance between `box` and `shiftedBox` -/

private lemma box_add_iff (z y : Site d) (R : ℕ) :
    y + z ∈ shiftedBox z R ↔ y ∈ box R := by
  rw [CodingSweep.mem_shiftedBox_iff_linfNorm, add_sub_cancel_right,
    CodingSweep.mem_box_iff_linfNorm]

private lemma shiftedBox_zero (R : ℕ) : shiftedBox (0 : Site d) R = box R := by
  ext y
  rw [CodingSweep.mem_shiftedBox_iff_linfNorm, sub_zero, CodingSweep.mem_box_iff_linfNorm]

private lemma touchingEdges_shiftedBox (z : Site d) (R : ℕ) :
    touchingEdges (shiftedBox z R) = (touchingEdges (box R)).image (Sym2.map (· + z)) := by
  ext e
  simp only [touchingEdges, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    have hx' : x - z ∈ box R :=
      CodingSweep.mem_box_iff_linfNorm.mpr (CodingSweep.mem_shiftedBox_iff_linfNorm.mp hx)
    have hxz : x - z + z = x := sub_add_cancel x z
    rw [← hxz, CodingSweep.nnNeighbors_add_right, Finset.mem_image] at hy
    rcases hy with ⟨w, hw, rfl⟩
    refine ⟨s(x - z, w), ⟨x - z, hx', w, hw, rfl⟩, ?_⟩
    simp [Sym2.map_mk, hxz]
  · rintro ⟨e', ⟨u, hu, v, hv, rfl⟩, rfl⟩
    refine ⟨u + z, (box_add_iff z u R).mpr hu, v + z, ?_, by simp [Sym2.map_mk]⟩
    rw [CodingSweep.nnNeighbors_add_right]
    exact Finset.mem_image_of_mem _ hv

theorem signWeight_shiftedBox (β : ℝ) (r : Site d → ℝ) (z : Site d) (R : ℕ)
    (τ σ : SignConfig d) :
    signWeight β r (shiftedBox z R) τ σ =
      signWeight β (CodingFKG.shiftField z r) (box R) (CodingFKG.shiftBoolField z τ)
        (CodingFKG.shiftBoolField z σ) := by
  unfold signWeight
  congr 1
  rw [touchingEdges_shiftedBox z R,
    Finset.sum_image (fun _ _ _ _ h => Sym2.map.injective (fun _ _ h' => add_right_cancel h') h)]
  refine Finset.sum_congr rfl fun e _ => ?_
  induction e using Sym2.ind with
  | _ u v =>
    have hgl : ∀ w : Site d,
        glueSign (shiftedBox z R) ((shiftedBox z R).restrict σ) τ (w + z) =
          glueSign (box R) ((box R).restrict (CodingFKG.shiftBoolField z σ))
            (CodingFKG.shiftBoolField z τ) w := by
      intro w
      by_cases hw : w ∈ box R
      · have hw' : w + z ∈ shiftedBox z R := (box_add_iff z w R).mpr hw
        simp [glueSign, CodingFKG.shiftBoolField, hw, hw']
      · have hw' : w + z ∉ shiftedBox z R := mt (box_add_iff z w R).mp hw
        simp [glueSign, CodingFKG.shiftBoolField, hw, hw']
    simp only [Sym2.map_mk, embeddedCoupling, Sym2.lift_mk, edgeSpin_mk,
      CodingFKG.shiftField, hgl]

/-- Translation covariance of `signSample` between `shiftedBox z R` and `box R`. -/
theorem signSample_shiftedBox (β : ℝ) (r : Site d → ℝ) (z : Site d) (R : ℕ)
    (τ : SignConfig d) (q : Site d → ℝ) :
    CodingFKG.shiftBoolField z (signSample β r (shiftedBox z R) τ q) =
      signSample β (CodingFKG.shiftField z r) (box R) (CodingFKG.shiftBoolField z τ)
        (CodingFKG.shiftField z q) := by
  have hcube := CodingFKG.cubeSignSample_shiftedBox (0 : Site d) z R
    (signWeight β r (shiftedBox z R) τ) q
  rw [zero_add, shiftedBox_zero] at hcube
  have hw_shift : (fun σ => signWeight β r (shiftedBox z R) τ (CodingFKG.shiftBoolField (-z) σ)) =
      signWeight β (CodingFKG.shiftField z r) (box R) (CodingFKG.shiftBoolField z τ) := by
    funext σ
    rw [signWeight_shiftedBox]
    have hcancel : CodingFKG.shiftBoolField z (CodingFKG.shiftBoolField (-z) σ) = σ := by
      funext w
      simp [CodingFKG.shiftBoolField, add_neg_cancel_right]
    rw [hcancel]
  rw [hw_shift] at hcube
  funext y
  change signSample β r (shiftedBox z R) τ q (y + z) = _
  by_cases hy : y ∈ box R
  · have hy' : y + z ∈ shiftedBox z R := (box_add_iff z y R).mpr hy
    rw [signSample_apply_of_mem _ _ _ _ _ hy', signSample_apply_of_mem _ _ _ _ _ hy, hcube]
    simp [CodingFKG.shiftBoolField, add_neg_cancel_right]
  · have hy' : y + z ∉ shiftedBox z R := mt (box_add_iff z y R).mp hy
    rw [signSample_apply_of_notMem _ _ _ _ _ hy', signSample_apply_of_notMem _ _ _ _ _ hy]
    rfl

theorem signSample_shiftedBox_eq (β : ℝ) (r : Site d → ℝ) (z : Site d) (R : ℕ)
    (τ : SignConfig d) (q : Site d → ℝ) :
    signSample β r (shiftedBox z R) τ q =
      CodingFKG.shiftBoolField (-z)
        (signSample β (CodingFKG.shiftField z r) (box R) (CodingFKG.shiftBoolField z τ)
          (CodingFKG.shiftField z q)) := by
  rw [← signSample_shiftedBox]
  funext y
  simp [CodingFKG.shiftBoolField, neg_add_cancel_right]

theorem signSample_shiftedBox_apply (β : ℝ) (r : Site d → ℝ) (z : Site d) (R : ℕ)
    (τ : SignConfig d) (q : Site d → ℝ) (y : Site d) :
    signSample β r (shiftedBox z R) τ q (y + z) =
      signSample β (CodingFKG.shiftField z r) (box R) (CodingFKG.shiftBoolField z τ)
        (CodingFKG.shiftField z q) y :=
  congrFun (signSample_shiftedBox β r z R τ q) y

/-! ### Subset Monotone Comparison Brackets (`D ⊆ L`) -/

private lemma embeddedCoupling_nonneg {β : ℝ} (hβ : 0 ≤ β) {r : Site d → ℝ}
    (hr : ∀ y, 0 ≤ r y) (e : Sym2 (Site d)) :
    0 ≤ embeddedCoupling β r e := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [embeddedCoupling, Sym2.lift_mk]
    exact mul_nonneg (mul_nonneg hβ (hr u)) (hr v)

lemma logSupermodBoolOn_signWeight {β : ℝ} (hβ : 0 ≤ β) {r : Site d → ℝ}
    (hr : ∀ y, 0 ≤ r y) (D : Finset (Site d)) (τ σ₀ : SignConfig d) :
    CodingFKG.LogSupermodBoolOn D (signWeight β r D τ) σ₀ := by
  intro σ _ a ha b hb hab
  unfold signWeight
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [← mul_add, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (embeddedCoupling_nonneg hβ hr e)
  let g : Bool → Bool → SignConfig d := fun ba bb =>
    glueSign D (D.restrict (Function.update (Function.update σ a ba) b bb)) τ
  have hg_a : ∀ ba bb, g ba bb a = ba := fun ba bb => by
    simp [g, glueSign, Finset.restrict, ha, hab]
  have hg_b : ∀ ba bb, g ba bb b = bb := fun ba bb => by
    simp [g, glueSign, Finset.restrict, hb]
  have hg_other : ∀ {z : Site d}, z ≠ a → z ≠ b →
      ∀ ba bb, g ba bb z = glueSign D (D.restrict σ) τ z := by
    intro z hza hzb ba bb
    by_cases hz : z ∈ D <;> simp [g, glueSign, Finset.restrict, hz, hza, hzb]
  have hsf : isingSpin false = -1 := rfl
  have hst : isingSpin true = 1 := rfl
  change edgeSpin (g false true) e + edgeSpin (g true false) e ≤
    edgeSpin (g false false) e + edgeSpin (g true true) e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [edgeSpin_mk]
    by_cases hua : u = a
    · rw [hua]
      by_cases hva : v = a
      · rw [hva]; simp only [hg_a, hsf, hst]; norm_num
      · by_cases hvb : v = b
        · rw [hvb]; simp only [hg_a, hg_b, hsf, hst]; norm_num
        · simp only [hg_a, hg_other hva hvb, hsf, hst]; linarith
    · by_cases hub : u = b
      · rw [hub]
        by_cases hva : v = a
        · rw [hva]; simp only [hg_b, hg_a, hsf, hst]; norm_num
        · by_cases hvb : v = b
          · rw [hvb]; simp only [hg_b, hsf, hst]; norm_num
          · simp only [hg_b, hg_other hva hvb, hsf, hst]; linarith
      · by_cases hva : v = a
        · rw [hva]; simp only [hg_other hua hub, hg_a, hsf, hst]; linarith
        · by_cases hvb : v = b
          · rw [hvb]; simp only [hg_other hua hub, hg_b, hsf, hst]; linarith
          · simp only [hg_other hua hub, hg_other hva hvb]; linarith

private def signEnergy (β : ℝ) (r : Site d → ℝ) (Λ : Finset (Site d))
    (τ σ : SignConfig d) : ℝ :=
  ∑ e ∈ touchingEdges Λ, embeddedCoupling β r e * edgeSpin (glueSign Λ (Λ.restrict σ) τ) e

private lemma signEnergy_update_true_sub_false (β : ℝ) (r : Site d → ℝ)
    (Λ : Finset (Site d)) (τ σ : SignConfig d) {i : Site d} (hi : i ∈ Λ) :
    signEnergy β r Λ τ (Function.update σ i true) -
      signEnergy β r Λ τ (Function.update σ i false) =
    ∑ y ∈ nnNeighbors i, 2 * (β * r i * r y) * isingSpin (if y ∈ Λ then σ y else τ y) := by
  unfold signEnergy
  rw [← Finset.sum_sub_distrib,
    ← Finset.sum_filter_add_sum_filter_not (touchingEdges Λ) (fun e => i ∈ e)]
  have hnot : ∑ e ∈ (touchingEdges Λ).filter (fun e => ¬ i ∈ e),
      (embeddedCoupling β r e *
          edgeSpin (glueSign Λ (Λ.restrict (Function.update σ i true)) τ) e -
        embeddedCoupling β r e *
          edgeSpin (glueSign Λ (Λ.restrict (Function.update σ i false)) τ) e) = 0 := by
    refine Finset.sum_eq_zero fun e he => ?_
    have hni : ¬ i ∈ e := (Finset.mem_filter.mp he).2
    induction e using Sym2.ind with
    | _ u v =>
      have hui : u ≠ i := fun h => hni (h ▸ Sym2.mem_mk_left u v)
      have hvi : v ≠ i := fun h => hni (h ▸ Sym2.mem_mk_right u v)
      have hgu : ∀ b, glueSign Λ (Λ.restrict (Function.update σ i b)) τ u =
          glueSign Λ (Λ.restrict σ) τ u := fun b => by
        by_cases hu : u ∈ Λ <;> simp [glueSign, Finset.restrict, hu, hui]
      have hgv : ∀ b, glueSign Λ (Λ.restrict (Function.update σ i b)) τ v =
          glueSign Λ (Λ.restrict σ) τ v := fun b => by
        by_cases hv : v ∈ Λ <;> simp [glueSign, Finset.restrict, hv, hvi]
      simp [edgeSpin_mk, hgu, hgv]
  rw [hnot, add_zero]
  have hfilt : (touchingEdges Λ).filter (fun e => i ∈ e) =
      (nnNeighbors i).image (fun y => s(i, y)) := by
    ext e
    simp only [Finset.mem_filter, touchingEdges, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨⟨a, _, b, hb, rfl⟩, himem⟩
      rw [Sym2.mem_iff] at himem
      rcases himem with rfl | rfl
      · exact ⟨b, hb, rfl⟩
      · exact ⟨a, CodingSweep.mem_nnNeighbors_symm.mp hb, Sym2.eq_swap⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨i, hi, y, hy, rfl⟩, Sym2.mem_mk_left i y⟩
  rw [hfilt, Finset.sum_image]
  · refine Finset.sum_congr rfl fun y hy => ?_
    have hyi : y ≠ i := CodingSweep.ne_of_mem_nnNeighbors hy
    have hgi : ∀ b, glueSign Λ (Λ.restrict (Function.update σ i b)) τ i = b := fun b => by
      simp [glueSign, Finset.restrict, hi]
    have hgy : ∀ b, glueSign Λ (Λ.restrict (Function.update σ i b)) τ y =
        (if y ∈ Λ then σ y else τ y) := fun b => by
      by_cases hyΛ : y ∈ Λ <;> simp [glueSign, Finset.restrict, hyΛ, hyi]
    have hsf : isingSpin false = -1 := rfl
    have hst : isingSpin true = 1 := rfl
    simp only [embeddedCoupling, Sym2.lift_mk, edgeSpin_mk, hgi, hgy, hsf, hst]
    ring
  · intro y₁ _ y₂ hy₂ hEq
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exact (CodingSweep.ne_of_mem_nnNeighbors hy₂ h.symm).elim

/-- Lower subset comparison: for nonnegative `r`, `β > 0`, `D ⊆ L`, `x ∈ D`, and arbitrary
boundary `τ`, `signSample` on `D` with all-`false` boundary is at most `signSample` on `L`
with boundary `τ` at `x`, for the same `r` and `q`. -/
theorem signSample_ge_false_of_subset
    {β : ℝ} (hβ : 0 < β) {r : Site d → ℝ} (hr : ∀ y, 0 ≤ r y)
    {D L : Finset (Site d)} (hDL : D ⊆ L) {x : Site d} (hx : x ∈ D)
    (τ : SignConfig d) (q : Site d → ℝ) :
    signSample β r D (fun _ => false) q x ≤ signSample β r L τ q x := by
  rw [signSample_apply_of_mem _ _ _ _ _ hx, signSample_apply_of_mem _ _ _ _ _ (hDL hx)]
  refine CodingFKG.cubeSignSample_ge_of_subset_ratio hDL
    (signWeight_pos β r D (fun _ => false)) (signWeight_pos β r L τ)
    (fun _ _ h => signWeight_congr_on β r D (fun _ => false) h)
    (logSupermodBoolOn_signWeight hβ.le hr D (fun _ => false))
    (fun σ i hi => ?_) q hx
  unfold signWeight
  change Real.exp (signEnergy β r D (fun _ => false) (Function.update σ i true)) *
      Real.exp (signEnergy β r L τ (Function.update σ i false)) ≤
    Real.exp (signEnergy β r D (fun _ => false) (Function.update σ i false)) *
      Real.exp (signEnergy β r L τ (Function.update σ i true))
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  suffices hdiff :
      signEnergy β r D (fun _ => false) (Function.update σ i true) -
        signEnergy β r D (fun _ => false) (Function.update σ i false) ≤
      signEnergy β r L τ (Function.update σ i true) -
        signEnergy β r L τ (Function.update σ i false) by linarith
  rw [signEnergy_update_true_sub_false β r D (fun _ => false) σ hi,
    signEnergy_update_true_sub_false β r L τ σ (hDL hi)]
  refine Finset.sum_le_sum fun y _ => ?_
  have hcoeff : 0 ≤ 2 * (β * r i * r y) :=
    mul_nonneg zero_le_two (mul_nonneg (mul_nonneg hβ.le (hr i)) (hr y))
  refine mul_le_mul_of_nonneg_left ?_ hcoeff
  by_cases hyD : y ∈ D
  · simp [hyD, hDL hyD]
  · simp only [hyD, ↓reduceIte]
    cases (if y ∈ L then σ y else τ y) <;> norm_num [isingSpin]

/-- Upper subset comparison: for nonnegative `r`, `β > 0`, `D ⊆ L`, `x ∈ D`, and arbitrary
boundary `τ`, `signSample` on `L` with boundary `τ` is at most `signSample` on `D` with
all-`true` boundary at `x`, for the same `r` and `q`. -/
theorem signSample_le_true_of_subset
    {β : ℝ} (hβ : 0 < β) {r : Site d → ℝ} (hr : ∀ y, 0 ≤ r y)
    {D L : Finset (Site d)} (hDL : D ⊆ L) {x : Site d} (hx : x ∈ D)
    (τ : SignConfig d) (q : Site d → ℝ) :
    signSample β r L τ q x ≤ signSample β r D (fun _ => true) q x := by
  rw [signSample_apply_of_mem _ _ _ _ _ (hDL hx), signSample_apply_of_mem _ _ _ _ _ hx]
  refine CodingFKG.cubeSignSample_le_of_subset_ratio hDL
    (signWeight_pos β r D (fun _ => true)) (signWeight_pos β r L τ)
    (fun _ _ h => signWeight_congr_on β r D (fun _ => true) h)
    (logSupermodBoolOn_signWeight hβ.le hr D (fun _ => true))
    (fun σ i hi => ?_) q hx
  unfold signWeight
  change Real.exp (signEnergy β r L τ (Function.update σ i true)) *
      Real.exp (signEnergy β r D (fun _ => true) (Function.update σ i false)) ≤
    Real.exp (signEnergy β r L τ (Function.update σ i false)) *
      Real.exp (signEnergy β r D (fun _ => true) (Function.update σ i true))
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  suffices hdiff :
      signEnergy β r L τ (Function.update σ i true) -
        signEnergy β r L τ (Function.update σ i false) ≤
      signEnergy β r D (fun _ => true) (Function.update σ i true) -
        signEnergy β r D (fun _ => true) (Function.update σ i false) by linarith
  rw [signEnergy_update_true_sub_false β r L τ σ (hDL hi),
    signEnergy_update_true_sub_false β r D (fun _ => true) σ hi]
  refine Finset.sum_le_sum fun y _ => ?_
  have hcoeff : 0 ≤ 2 * (β * r i * r y) :=
    mul_nonneg zero_le_two (mul_nonneg (mul_nonneg hβ.le (hr i)) (hr y))
  refine mul_le_mul_of_nonneg_left ?_ hcoeff
  by_cases hyD : y ∈ D
  · simp [hyD, hDL hyD]
  · simp only [hyD, ↓reduceIte]
    cases (if y ∈ L then σ y else τ y) <;> norm_num [isingSpin]

/-- Combined subset comparison brackets: for nonnegative `r`, `β > 0`, `D ⊆ L`, `x ∈ D`, and
arbitrary `τ`, `signSample` on `L` at `x` lies between the all-`false` and all-`true`
`signSample`s on `D`. -/
theorem signSample_mem_bounds_of_subset
    {β : ℝ} (hβ : 0 < β) {r : Site d → ℝ} (hr : ∀ y, 0 ≤ r y)
    {D L : Finset (Site d)} (hDL : D ⊆ L) {x : Site d} (hx : x ∈ D)
    (τ : SignConfig d) (q : Site d → ℝ) :
    signSample β r D (fun _ => false) q x ≤ signSample β r L τ q x ∧
      signSample β r L τ q x ≤ signSample β r D (fun _ => true) q x :=
  ⟨signSample_ge_false_of_subset hβ hr hDL hx τ q,
    signSample_le_true_of_subset hβ hr hDL hx τ q⟩

/-! ### Closing the Sign Brackets and Tie Exclusion under `HasUniqueSignGibbs` -/

theorem monotone_signSample_box_false
    {β : ℝ} (hβ : 0 < β) {r : Site d → ℝ} (hr : ∀ y, 0 ≤ r y)
    (q : Site d → ℝ) (x : Site d) :
    Monotone (fun R : ℕ => signSample β r (box R) (fun _ => false) q x) := by
  intro R₁ R₂ hR
  dsimp only
  have hsub : box (d := d) R₁ ⊆ box R₂ := fun y hy =>
    CodingSweep.mem_box_iff_linfNorm.mpr
      ((CodingSweep.mem_box_iff_linfNorm.mp hy).trans hR)
  by_cases hx₁ : x ∈ box R₁
  · exact signSample_ge_false_of_subset hβ hr hsub hx₁ (fun _ => false) q
  · rw [signSample_apply_of_notMem _ _ _ _ _ hx₁]
    exact Bool.false_le _

theorem antitone_signSample_box_true
    {β : ℝ} (hβ : 0 < β) {r : Site d → ℝ} (hr : ∀ y, 0 ≤ r y)
    (q : Site d → ℝ) (x : Site d) :
    Antitone (fun R : ℕ => signSample β r (box R) (fun _ => true) q x) := by
  intro R₁ R₂ hR
  dsimp only
  have hsub : box (d := d) R₁ ⊆ box R₂ := fun y hy =>
    CodingSweep.mem_box_iff_linfNorm.mpr
      ((CodingSweep.mem_box_iff_linfNorm.mp hy).trans hR)
  by_cases hx₁ : x ∈ box R₁
  · exact signSample_le_true_of_subset hβ hr hsub hx₁ (fun _ => true) q
  · rw [signSample_apply_of_notMem _ _ _ _ _ hx₁]
    exact Bool.le_true _

theorem signSample_box_false_le_true
    {β : ℝ} (hβ : 0 < β) {r : Site d → ℝ} (hr : ∀ y, 0 ≤ r y)
    (q : Site d → ℝ) (x : Site d) (R : ℕ) :
    signSample β r (box R) (fun _ => false) q x ≤
      signSample β r (box R) (fun _ => true) q x := by
  by_cases hx : x ∈ box R
  · exact signSample_ge_false_of_subset hβ hr Finset.Subset.rfl hx (fun _ => true) q
  · rw [signSample_apply_of_notMem _ _ _ _ _ hx, signSample_apply_of_notMem _ _ _ _ _ hx]
    exact Bool.false_le true

/-- Almost surely under `CodingFKG.iidQuantiles d`, there is no tie in `cubeSignSample` for
`signWeight β r D τ`, simultaneously over all finite sets `D` and all exterior boundaries `τ`. -/
theorem ae_noSignTie_signWeight (β : ℝ) (r : Site d → ℝ) :
    ∀ᵐ q ∂(CodingFKG.iidQuantiles d),
      ∀ (D : Finset (Site d)) (τ : SignConfig d),
        CodingFKG.NoSignTie (CodingFKG.sortedSites D) (signWeight β r D τ) q (fun _ => false) := by
  let extB (D : Finset (Site d)) (τ₀ : exteriorSites D → Bool) : SignConfig d :=
    fun z => if hz : z ∈ exteriorSites D then τ₀ ⟨z, hz⟩ else false
  have hae : ∀ᵐ q ∂(CodingFKG.iidQuantiles d),
      ∀ (D : Finset (Site d)) (τ₀ : exteriorSites D → Bool),
        CodingFKG.NoSignTie (CodingFKG.sortedSites D) (signWeight β r D (extB D τ₀)) q
          (fun _ => false) :=
    ae_all_iff.mpr fun D => ae_all_iff.mpr fun τ₀ =>
      CodingFKG.ae_noSignTie (CodingFKG.sortedSites D) (signWeight β r D (extB D τ₀))
        (fun _ => false)
  filter_upwards [hae] with q hq D τ
  have hw : signWeight β r D τ = signWeight β r D (extB D ((exteriorSites D).restrict τ)) := by
    funext σ
    exact signWeight_congr_boundary β r D (fun z hz => by simp [extB, Finset.restrict, hz]) σ
  rw [hw]
  exact hq D ((exteriorSites D).restrict τ)

private def boolTo01 (b : Bool) : ℝ := if b then 1 else 0

private lemma boolTo01_mono : Monotone boolTo01 := by
  intro a b hab
  cases a <;> cases b
  · norm_num [boolTo01]
  · norm_num [boolTo01]
  · exact absurd hab (by decide)
  · norm_num [boolTo01]

private lemma boolTo01_mem_Icc (b : Bool) : 0 ≤ boolTo01 b ∧ boolTo01 b ≤ 1 := by
  cases b <;> norm_num [boolTo01]

private lemma boolTo01_sub_eq_half_isingSpin (a b : Bool) :
    boolTo01 b - boolTo01 a = (1 / 2 : ℝ) * (isingSpin b - isingSpin a) := by
  cases a <;> cases b <;> norm_num [boolTo01, isingSpin]

private lemma integral_isingSpin_signSample_true (β : ℝ) (r : Site d → ℝ) (R : ℕ) (x : Site d) :
    ∫ q, isingSpin (signSample β r (box R) (fun _ => true) q x) ∂(CodingFKG.iidQuantiles d) =
      plusMagBox β r R x := by
  rw [integral_signSample β r (box R) (fun _ => true) (fun σ => isingSpin (σ x))]
  unfold plusMagBox spinProdPlusBox plusKernelBox signProd
  simp

private lemma integral_isingSpin_signSample_false (β : ℝ) (r : Site d → ℝ) (R : ℕ) (x : Site d) :
    ∫ q, isingSpin (signSample β r (box R) (fun _ => false) q x) ∂(CodingFKG.iidQuantiles d) =
      -plusMagBox β r R x := by
  rw [integral_signSample β r (box R) (fun _ => false) (fun σ => isingSpin (σ x))]
  have hflip_true : flipSign (d := d) (fun _ => true) = (fun _ => false) := rfl
  rw [← hflip_true, ← signGibbsKernel_map_flipSign β r (box R) (fun _ => true)]
  have hm_spin : Measurable (fun σ : SignConfig d => isingSpin (σ x)) :=
    mcomp (measurable_of_finite isingSpin) (measurable_pi_apply x)
  rw [integral_map measurable_flipSign.aemeasurable hm_spin.aestronglyMeasurable]
  simp only [flipSign, isingSpin_not, integral_neg]
  unfold plusMagBox spinProdPlusBox plusKernelBox signProd
  simp

/-- If `HasUniqueSignGibbs β r` holds for `β > 0` and nonnegative `r`, then for almost every
quantile field `q` and every site `x`, the all-`false` and all-`true` bounding sign samples on
`box R` agree at `x` (and stabilize to a single Boolean value) for all sufficiently large `R`. -/
theorem ae_signSample_bounds_stabilize
    {β : ℝ} (hβ : 0 < β) {r : Site d → ℝ} (hr : ∀ y, 0 ≤ r y)
    (huniq : HasUniqueSignGibbs β r) :
    ∀ᵐ q ∂(CodingFKG.iidQuantiles d),
      ∀ x : Site d, ∃ b : Bool, ∀ᶠ R : ℕ in atTop,
        signSample β r (box R) (fun _ => false) q x = b ∧
          signSample β r (box R) (fun _ => true) q x = b := by
  have hmag0 : ∀ x : Site d, plusMagLim β r x = 0 :=
    (hasUniqueSignGibbs_iff_plusMag_eq_zero β hβ r hr).mp huniq
  refine ae_all_iff.mpr fun x => ?_
  let lo : ℕ → (Site d → ℝ) → ℝ :=
    fun R q => boolTo01 (signSample β r (box R) (fun _ => false) q x)
  let hi : ℕ → (Site d → ℝ) → ℝ :=
    fun R q => boolTo01 (signSample β r (box R) (fun _ => true) q x)
  have hm_lo : ∀ R, Measurable (lo R) := fun R =>
    mcomp (measurable_of_finite boolTo01)
      (mcomp (measurable_pi_apply x) (measurable_signSample β r (box R) (fun _ => false)))
  have hm_hi : ∀ R, Measurable (hi R) := fun R =>
    mcomp (measurable_of_finite boolTo01)
      (mcomp (measurable_pi_apply x) (measurable_signSample β r (box R) (fun _ => true)))
  have hgap_eq : ∀ R : ℕ,
      (∫ q, hi R q - lo R q ∂(CodingFKG.iidQuantiles d)) = plusMagBox β r R x := by
    intro R
    have hpt : (fun q => hi R q - lo R q) =
        fun q => (1 / 2 : ℝ) *
          (isingSpin (signSample β r (box R) (fun _ => true) q x) -
            isingSpin (signSample β r (box R) (fun _ => false) q x)) := by
      funext q
      exact boolTo01_sub_eq_half_isingSpin _ _
    have hint_spin : ∀ τ : SignConfig d,
        Integrable (fun q => isingSpin (signSample β r (box R) τ q x))
          (CodingFKG.iidQuantiles d) := by
      intro τ
      have hm : Measurable (fun q => isingSpin (signSample β r (box R) τ q x)) :=
        mcomp (measurable_of_finite isingSpin)
          (mcomp (measurable_pi_apply x) (measurable_signSample β r (box R) τ))
      refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun q => ?_)
      rw [Real.norm_eq_abs]
      cases signSample β r (box R) τ q x <;> norm_num [isingSpin]
    rw [hpt, integral_const_mul,
      integral_sub (hint_spin (fun _ => true)) (hint_spin (fun _ => false)),
      integral_isingSpin_signSample_true, integral_isingSpin_signSample_false]
    ring
  have hgap : Tendsto (fun R => ∫ q, hi R q - lo R q ∂(CodingFKG.iidQuantiles d))
      atTop (𝓝 0) := by
    simp_rw [hgap_eq]
    have ht : Tendsto (fun R => plusMagBox β r R x) atTop (𝓝 (plusMagLim β r x)) :=
      tendsto_spinProdPlusBox hβ.le hr {x}
    rwa [hmag0 x] at ht
  have hclose := close_brackets lo hi hm_lo hm_hi
    (fun q => boolTo01_mono.comp (monotone_signSample_box_false hβ hr q x))
    (fun q => boolTo01_mono.comp_antitone (antitone_signSample_box_true hβ hr q x))
    (fun R q => ⟨(boolTo01_mem_Icc _).1,
      boolTo01_mono (signSample_box_false_le_true hβ hr q x R), (boolTo01_mem_Icc _).2⟩)
    hgap
  filter_upwards [hclose] with q ⟨a, hL, hU⟩
  have hsub0 : Tendsto (fun R => hi R q - lo R q) atTop (𝓝 0) := by
    simpa using hU.sub hL
  obtain ⟨R₀, hlt⟩ := ((tendsto_order.mp hsub0).2 (1 / 2) (by norm_num)).exists
  have heq₀ : signSample β r (box R₀) (fun _ => false) q x =
      signSample β r (box R₀) (fun _ => true) q x := by
    have hle := signSample_box_false_le_true hβ hr q x R₀
    dsimp only [hi, lo] at hlt
    cases hf : signSample β r (box R₀) (fun _ => false) q x <;>
      cases ht : signSample β r (box R₀) (fun _ => true) q x
    · rfl
    · rw [hf, ht] at hlt; norm_num [boolTo01] at hlt
    · rw [hf, ht] at hle; nomatch hle
    · rfl
  refine ⟨signSample β r (box R₀) (fun _ => true) q x, ?_⟩
  filter_upwards [eventually_ge_atTop R₀] with R hR
  have h1 : signSample β r (box R₀) (fun _ => false) q x ≤
      signSample β r (box R) (fun _ => false) q x :=
    monotone_signSample_box_false hβ hr q x hR
  have h2 := signSample_box_false_le_true hβ hr q x R
  have h3 : signSample β r (box R) (fun _ => true) q x ≤
      signSample β r (box R₀) (fun _ => true) q x :=
    antitone_signSample_box_true hβ hr q x hR
  rw [heq₀] at h1
  exact ⟨le_antisymm (h2.trans h3) h1, le_antisymm h3 (h1.trans h2)⟩

/-- If `HasUniqueSignGibbs β r` holds for `β > 0` and nonnegative `r`, then for almost every `q`:
1. For all `x`, both bounding signs (`fun _ => false` and `fun _ => true`) on `box R` agree at `x`
   for all sufficiently large `R`.
2. There is no tie in any fixed box `box R` (and indeed in any finite set `D`) for any exterior
   boundary `τ`. -/
theorem ae_signSample_bounds_agree_and_noSignTie
    {β : ℝ} (hβ : 0 < β) {r : Site d → ℝ} (hr : ∀ y, 0 ≤ r y)
    (huniq : HasUniqueSignGibbs β r) :
    ∀ᵐ q ∂(CodingFKG.iidQuantiles d),
      (∀ x : Site d, ∀ᶠ R : ℕ in atTop,
        signSample β r (box R) (fun _ => false) q x =
          signSample β r (box R) (fun _ => true) q x) ∧
      (∀ (R : ℕ) (τ : SignConfig d),
        CodingFKG.NoSignTie (CodingFKG.sortedSites (box R)) (signWeight β r (box R) τ) q
          (fun _ => false)) := by
  filter_upwards [ae_signSample_bounds_stabilize hβ hr huniq, ae_noSignTie_signWeight β r]
    with q hstab hnt
  refine ⟨fun x => ?_, fun R τ => hnt (box R) τ⟩
  rcases hstab x with ⟨b, hb⟩
  exact hb.mono fun R hR => hR.1.trans hR.2.symm

/-! ### Finite-Data Stabilization under Converging Amplitudes and Exhausting Boxes -/

/-- Local constancy of `cubeSignSample` for `signWeight` on a fixed finite set `D` when `rs → r`
and `qs` eventually agrees with `q` on `D`, under `NoSignTie`. -/
theorem eventually_cubeSignSample_signWeight_eq
    (β : ℝ) (D : Finset (Site d)) (τ : SignConfig d)
    {r : Site d → ℝ} {rs : ℕ → Site d → ℝ} (hr : Tendsto rs atTop (𝓝 r))
    {q : Site d → ℝ} {qs : ℕ → Site d → ℝ} (hq : ∀ y ∈ D, ∀ᶠ j in atTop, qs j y = q y)
    (hnt : CodingFKG.NoSignTie (CodingFKG.sortedSites D) (signWeight β r D τ) q
      (fun _ => false)) :
    ∀ᶠ j in atTop,
      CodingFKG.cubeSignSample D (signWeight β (rs j) D τ) (qs j) =
        CodingFKG.cubeSignSample D (signWeight β r D τ) q := by
  have hs := CodingFKG.eventually_seqListBool_eq_of_noSignTie (CodingFKG.sortedSites D)
    (W := fun r' => signWeight β r' D τ)
    (fun σ => (continuous_signWeight_amp β D τ σ).continuousAt)
    (signWeight_pos β r D τ) q (fun _ => false) hnt
  have hD : ∀ᶠ j in atTop, ∀ y ∈ D, qs j y = q y :=
    (eventually_all_finset D).mpr hq
  filter_upwards [hr.eventually hs, hD] with j hj hdj
  exact hj (qs j) fun y hy => hdj y (CodingFKG.mem_sortedSites.mp hy)

/-- Local constancy of `signSample` on a fixed finite set `D` when `rs → r` and `qs` eventually
agrees with `q` on `D`, under `NoSignTie`. -/
theorem eventually_signSample_eq_of_noSignTie
    (β : ℝ) (D : Finset (Site d)) (τ : SignConfig d)
    {r : Site d → ℝ} {rs : ℕ → Site d → ℝ} (hr : Tendsto rs atTop (𝓝 r))
    {q : Site d → ℝ} {qs : ℕ → Site d → ℝ} (hq : ∀ y ∈ D, ∀ᶠ j in atTop, qs j y = q y)
    (hnt : CodingFKG.NoSignTie (CodingFKG.sortedSites D) (signWeight β r D τ) q
      (fun _ => false)) :
    ∀ᶠ j in atTop, signSample β (rs j) D τ (qs j) = signSample β r D τ q := by
  filter_upwards [eventually_cubeSignSample_signWeight_eq β D τ hr hq hnt] with j hj
  unfold signSample
  rw [hj]

/-- Direct channel specialization of fixed-volume `signSample` local constancy via
`Sampling.Agrees.sign`. -/
theorem Agrees.signSample {l : SiteLabels d} {a : ℕ → SiteLabels d}
    (h : Agrees l a) (i : ℕ) (β : ℝ) (D : Finset (Site d)) (τ : SignConfig d)
    {r : Site d → ℝ} {rs : ℕ → Site d → ℝ} (hr : Tendsto rs atTop (𝓝 r))
    (hnt : CodingFKG.NoSignTie (CodingFKG.sortedSites D) (signWeight β r D τ)
      (fun x => l x i) (fun _ => false)) :
    ∀ᶠ k in atTop,
      Sampling.signSample β (rs k) D τ (fun x => a k x i) =
        Sampling.signSample β r D τ (fun x => l x i) := by
  have hc := h.sign i D (W := fun r' => signWeight β r' D τ) hr
    (fun σ => (continuous_signWeight_amp β D τ σ).continuousAt)
    (signWeight_pos β r D τ) hnt
  filter_upwards [hc] with k hk
  unfold Sampling.signSample
  rw [hk]

/-- Stabilization of `signSample β (rs j) (Λs j) (τs j) (qs j) x` along any sequence of
nonnegative amplitude fields `rs → r`, quantile fields `qs` eventually agreeing with `q` at each
site, finite volumes `Λs` exhausting all boxes, and arbitrary exterior boundaries `τs`, provided
the lower and upper bounding signs on `box R` at `(r, q, x)` agree for large `R` and have no
ties on `box R`. -/
theorem stabilize_signSample
    {β : ℝ} (hβ : 0 < β)
    {r : Site d → ℝ} {rs : ℕ → Site d → ℝ}
    (hrs : ∀ j y, 0 ≤ rs j y) (hr : Tendsto rs atTop (𝓝 r))
    {q : Site d → ℝ} {qs : ℕ → Site d → ℝ} (hq : ∀ y : Site d, ∀ᶠ j in atTop, qs j y = q y)
    {Λs : ℕ → Finset (Site d)} (hΛ : ∀ R : ℕ, ∀ᶠ j in atTop, box R ⊆ Λs j)
    (τs : ℕ → SignConfig d) (x : Site d)
    (hagree : ∀ᶠ R : ℕ in atTop,
      signSample β r (box R) (fun _ => false) q x =
        signSample β r (box R) (fun _ => true) q x)
    (hnt_false : ∀ R : ℕ, CodingFKG.NoSignTie (CodingFKG.sortedSites (box R))
      (signWeight β r (box R) (fun _ => false)) q (fun _ => false))
    (hnt_true : ∀ R : ℕ, CodingFKG.NoSignTie (CodingFKG.sortedSites (box R))
      (signWeight β r (box R) (fun _ => true)) q (fun _ => false)) :
    ∃ b : Bool,
      (∀ᶠ R : ℕ in atTop,
        signSample β r (box R) (fun _ => false) q x = b ∧
          signSample β r (box R) (fun _ => true) q x = b) ∧
      (∀ᶠ j : ℕ in atTop, signSample β (rs j) (Λs j) (τs j) (qs j) x = b) := by
  have hr_nn : ∀ y, 0 ≤ r y := fun y =>
    ge_of_tendsto (((continuous_apply y).tendsto r).comp hr)
      (Eventually.of_forall fun j => hrs j y)
  obtain ⟨R₀, heq₀, hR₀_ge⟩ := (hagree.and (eventually_ge_atTop (linfNorm x))).exists
  have hxR₀ : x ∈ box R₀ := CodingSweep.mem_box_iff_linfNorm.mpr hR₀_ge
  let b : Bool := signSample β r (box R₀) (fun _ => true) q x
  refine ⟨b, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop R₀] with R hR
    have h1 : signSample β r (box R₀) (fun _ => false) q x ≤
        signSample β r (box R) (fun _ => false) q x :=
      monotone_signSample_box_false hβ hr_nn q x hR
    have h2 := signSample_box_false_le_true hβ hr_nn q x R
    have h3 : signSample β r (box R) (fun _ => true) q x ≤
        signSample β r (box R₀) (fun _ => true) q x :=
      antitone_signSample_box_true hβ hr_nn q x hR
    rw [heq₀] at h1
    exact ⟨le_antisymm (h2.trans h3) h1, le_antisymm h3 (h1.trans h2)⟩
  · have hlo := eventually_signSample_eq_of_noSignTie β (box R₀) (fun _ => false) hr
      (fun y _ => hq y) (hnt_false R₀)
    have hhi := eventually_signSample_eq_of_noSignTie β (box R₀) (fun _ => true) hr
      (fun y _ => hq y) (hnt_true R₀)
    filter_upwards [hlo, hhi, hΛ R₀] with j hj_lo hj_hi hsub
    have hge := signSample_ge_false_of_subset hβ (hrs j) hsub hxR₀ (τs j) (qs j)
    have hle := signSample_le_true_of_subset hβ (hrs j) hsub hxR₀ (τs j) (qs j)
    rw [hj_lo, heq₀] at hge
    rw [hj_hi] at hle
    exact le_antisymm hle hge

lemma eventually_box_subset_box {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) (R : ℕ) :
    ∀ᶠ j in atTop, box (d := d) R ⊆ box (L j) := by
  filter_upwards [hL.eventually (eventually_ge_atTop R)] with j hj y hy
  exact CodingSweep.mem_box_iff_linfNorm.mpr
    ((CodingSweep.mem_box_iff_linfNorm.mp hy).trans hj)

lemma eventually_box_subset_shiftedBox {L : ℕ → ℕ} (hL : Tendsto L atTop atTop)
    (x : Site d) (R : ℕ) :
    ∀ᶠ j in atTop, box (d := d) R ⊆ shiftedBox x (L j) := by
  filter_upwards [hL.eventually (eventually_ge_atTop (R + linfNorm x))] with j hj y hy
  rw [CodingSweep.mem_shiftedBox_iff_linfNorm, sub_eq_add_neg]
  have hyR : linfNorm y ≤ R := CodingSweep.mem_box_iff_linfNorm.mp hy
  exact (CodingSweep.linfNorm_add_le y (-x)).trans
    ((Nat.add_le_add hyR (CodingSweep.linfNorm_neg x).le).trans hj)

/-- Shifted-box stabilization matching `SampleLimit.Stable`: sampling at site `0` in `box (L j)`
with inputs shifted by `x` stabilizes to the same Boolean limit as unshifted sampling at `x`. -/
theorem stabilize_signSample_shifted
    {β : ℝ} (hβ : 0 < β)
    {r : Site d → ℝ} {rs : ℕ → Site d → ℝ}
    (hrs : ∀ j y, 0 ≤ rs j y) (hr : Tendsto rs atTop (𝓝 r))
    {q : Site d → ℝ} {qs : ℕ → Site d → ℝ} (hq : ∀ y : Site d, ∀ᶠ j in atTop, qs j y = q y)
    {L : ℕ → ℕ} (hL : Tendsto L atTop atTop)
    (τs : ℕ → SignConfig d) (x : Site d)
    (hagree : ∀ᶠ R : ℕ in atTop,
      signSample β r (box R) (fun _ => false) q x =
        signSample β r (box R) (fun _ => true) q x)
    (hnt_false : ∀ R : ℕ, CodingFKG.NoSignTie (CodingFKG.sortedSites (box R))
      (signWeight β r (box R) (fun _ => false)) q (fun _ => false))
    (hnt_true : ∀ R : ℕ, CodingFKG.NoSignTie (CodingFKG.sortedSites (box R))
      (signWeight β r (box R) (fun _ => true)) q (fun _ => false)) :
    ∃ b : Bool,
      (∀ᶠ R : ℕ in atTop,
        signSample β r (box R) (fun _ => false) q x = b ∧
          signSample β r (box R) (fun _ => true) q x = b) ∧
      (∀ᶠ j : ℕ in atTop,
        signSample β (CodingFKG.shiftField x (rs j)) (box (L j)) (τs j)
          (CodingFKG.shiftField x (qs j)) 0 = b) := by
  obtain ⟨b, hb_box, hb_shift⟩ := stabilize_signSample hβ hrs hr hq
    (eventually_box_subset_shiftedBox hL x)
    (fun j => CodingFKG.shiftBoolField (-x) (τs j)) x hagree hnt_false hnt_true
  refine ⟨b, hb_box, ?_⟩
  filter_upwards [hb_shift] with j hj
  have hcov := signSample_shiftedBox_apply β (rs j) x (L j)
    (CodingFKG.shiftBoolField (-x) (τs j)) (qs j) 0
  have hcancel : CodingFKG.shiftBoolField x (CodingFKG.shiftBoolField (-x) (τs j)) = τs j := by
    funext w
    simp [CodingFKG.shiftBoolField, add_neg_cancel_right]
  rw [zero_add, hcancel] at hcov
  rwa [← hcov]

/-- Almost-sure stabilization under `HasUniqueSignGibbs β r`: on a single full-measure set of
quantiles `q` under `CodingFKG.iidQuantiles d`, for every site `x` there is a limiting sign `b`
to which both bounding boxes stabilize and to which `signSample` stabilizes along any converging
nonnegative amplitudes `rs → r`, sitewise eventually agreeing quantiles `qs`, exhausting volumes
`Λs`, and arbitrary boundaries `τs`. -/
theorem ae_stabilize_signSample
    {β : ℝ} (hβ : 0 < β) {r : Site d → ℝ} (hr : ∀ y, 0 ≤ r y)
    (huniq : HasUniqueSignGibbs β r) :
    ∀ᵐ q ∂(CodingFKG.iidQuantiles d), ∀ x : Site d, ∃ b : Bool,
      (∀ᶠ R : ℕ in atTop,
        signSample β r (box R) (fun _ => false) q x = b ∧
          signSample β r (box R) (fun _ => true) q x = b) ∧
      (∀ (rs : ℕ → Site d → ℝ), (∀ j y, 0 ≤ rs j y) → Tendsto rs atTop (𝓝 r) →
        ∀ (qs : ℕ → Site d → ℝ), (∀ y, ∀ᶠ j in atTop, qs j y = q y) →
        ∀ (Λs : ℕ → Finset (Site d)), (∀ R, ∀ᶠ j in atTop, box R ⊆ Λs j) →
        ∀ (τs : ℕ → SignConfig d),
          ∀ᶠ j in atTop, signSample β (rs j) (Λs j) (τs j) (qs j) x = b) := by
  filter_upwards [ae_signSample_bounds_agree_and_noSignTie hβ hr huniq] with q ⟨hagree, hnt⟩ x
  obtain ⟨b, hb_box, _⟩ := stabilize_signSample hβ (rs := fun _ => r) (fun _ => hr)
    tendsto_const_nhds (q := q) (qs := fun _ => q) (fun _ => Eventually.of_forall fun _ => rfl)
    (eventually_box_subset_box tendsto_id)
    (fun _ => fun _ => true) x (hagree x) (fun R => hnt R (fun _ => false))
    (fun R => hnt R (fun _ => true))
  refine ⟨b, hb_box, fun rs hrs hrs_tend qs hqs Λs hΛs τs => ?_⟩
  obtain ⟨b', hb'_box, hb'_ev⟩ := stabilize_signSample hβ hrs hrs_tend hqs hΛs τs x
    (hagree x) (fun R => hnt R (fun _ => false)) (fun R => hnt R (fun _ => true))
  obtain ⟨R, hR1, hR2⟩ := (hb_box.and hb'_box).exists
  have hbb' : b = b' := hR1.1.symm.trans hR2.1
  rwa [hbb']

/-- Almost-sure unshifted and `x`-shifted box stabilization under `HasUniqueSignGibbs β r`,
matching both convergence clauses of `XYHeisenberg.Sampling.Stable`. -/
theorem ae_stabilize_signSample_box_and_shift
    {β : ℝ} (hβ : 0 < β) {r : Site d → ℝ} (hr : ∀ y, 0 ≤ r y)
    (huniq : HasUniqueSignGibbs β r) :
    ∀ᵐ q ∂(CodingFKG.iidQuantiles d), ∀ x : Site d, ∃ b : Bool,
      (∀ᶠ R : ℕ in atTop,
        signSample β r (box R) (fun _ => false) q x = b ∧
          signSample β r (box R) (fun _ => true) q x = b) ∧
      (∀ (rs : ℕ → Site d → ℝ), (∀ j y, 0 ≤ rs j y) → Tendsto rs atTop (𝓝 r) →
        ∀ (qs : ℕ → Site d → ℝ), (∀ y, ∀ᶠ j in atTop, qs j y = q y) →
        ∀ (L : ℕ → ℕ), Tendsto L atTop atTop →
        ∀ (τs : ℕ → SignConfig d),
          (∀ᶠ j in atTop, signSample β (rs j) (box (L j)) (τs j) (qs j) x = b) ∧
          (∀ᶠ j in atTop,
            signSample β (CodingFKG.shiftField x (rs j)) (box (L j)) (τs j)
              (CodingFKG.shiftField x (qs j)) 0 = b)) := by
  filter_upwards [ae_stabilize_signSample hβ hr huniq] with q hq x
  rcases hq x with ⟨b, hb_box, hstab⟩
  refine ⟨b, hb_box, fun rs hrs hrs_tend qs hqs L hL τs => ⟨?_, ?_⟩⟩
  · exact hstab rs hrs hrs_tend qs hqs (fun j => box (L j)) (eventually_box_subset_box hL) τs
  · have hsh := hstab rs hrs hrs_tend qs hqs (fun j => shiftedBox x (L j))
      (eventually_box_subset_shiftedBox hL x) (fun j => CodingFKG.shiftBoolField (-x) (τs j))
    filter_upwards [hsh] with j hj
    have hcov := signSample_shiftedBox_apply β (rs j) x (L j)
      (CodingFKG.shiftBoolField (-x) (τs j)) (qs j) 0
    have hcancel : CodingFKG.shiftBoolField x (CodingFKG.shiftBoolField (-x) (τs j)) = τs j := by
      funext w
      simp [CodingFKG.shiftBoolField, add_neg_cancel_right]
    rw [zero_add, hcancel] at hcov
    rwa [← hcov]

end XYHeisenberg.Sampling
