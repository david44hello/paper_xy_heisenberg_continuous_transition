-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Paper.Sections8to10
public import XYHeisenberg.Proofs.SampleBrackets

/-! Mean bound needed for the second amplitude of the sampler.
The angular harmonic is weighted by the squared transverse length,
so the argument never divides by a possibly zero amplitude. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Classical
open scoped ENNReal
namespace XYHeisenberg.Sampling
variable {d n : ℕ}

open Axial

variable {D : Finset (Site d)} {β : ℝ} {μ : Measure (Config d 3)}

def tone (i : D) : D → ℤ := fun j => if j = i then 2 else 0
def secondGap (β : ℝ) (i : D) (q : D → ℝ) : ℝ :=
  clamp01 (q i)^2 * response β (tone i) q

lemma gap_cont (β : ℝ) (i : D) : Continuous (secondGap β i) :=
  ((continuous_clamp01.comp (continuous_apply i)).pow 2).mul (continuous_response β _)

lemma gap_mono (hβ : 0 ≤ β) (i : D) : Monotone (secondGap β i) := by
  intro q r h
  exact mul_le_mul (pow_le_pow_left₀ (clamp01_nonneg _) (monotone_clamp01 (h i)) 2)
    (response_mono hβ _ h) (response_nonneg hβ _ _) (sq_nonneg _)

lemma gap_nn (hβ : 0 ≤ β) (i : D) (q : D → ℝ) : 0 ≤ secondGap β i q :=
  mul_nonneg (sq_nonneg _) (response_nonneg hβ _ _)

def harmonic (i : D) (s : D → Spin 3) : ℝ := (lateral i s * lateral i s).re

lemma harmonic_cont (i : D) : Continuous (harmonic i) :=
  Complex.continuous_re.comp ((lateral_cont i).mul (lateral_cont i))

lemma gap_aligned (hβ : 0 ≤ β) (i : D) (r : D → ℝ) (b : D → Bool) :
    secondGap β i (lengths r) = plane β (aligned d) r b (harmonic i) := by
  refine (plane_eq hβ r b (tone i) ((clamp01 (lengths r i))^2) ?_).symm
  intro θ
  have he : phase (tone i) θ = θ i + θ i := by simp [phase,tone,two_mul]
  rw [harmonic, lateral_polar, he, clamp_length]
  have hh : (lengths r i : ℂ) * cis (θ i) * ((lengths r i : ℂ) * cis (θ i)) =
      ((lengths r i ^ 2 : ℝ) : ℂ) * cis (θ i + θ i) := by
    rw [cis_add,Complex.ofReal_pow]; ring
  rw [hh,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,cis_re]

lemma ref_order (H : Reference β μ) : TransverseBound β μ (idBasisSpin 0) := by
  obtain ⟨u,hu⟩ := H.hc
  have hr := id_stationary_regular d 3 H.hd (Or.inr rfl) u β H.hβ hu μ H.gibbs H.stat (idBasisSpin 0)
  exact FKProof.transverseBound_of_approximation d 3 (Or.inr rfl) β H.hβ μ H.gibbs _
    (Window.constant H.gibbs (FKDensity.regular_no_coexistence H.hβ H.gibbs _ hr))

lemma gap_upper (H : Reference β μ) (i : D) (hc : IsLatticeCube D) :
    ev μ (secondGap β i ∘ qField) ≤ ev (zeroFieldGibbsKernel β D (aligned d)) (harmonic i) :=
  (profile_order (ref_order H) hc (gap_cont β i) (gap_mono H.hβ.le i)).trans
    (from_profile (harmonic_cont i) (gap_cont β i) (gap_aligned H.hβ.le i))

lemma gap_limit (H : Reference β μ) (x : Site d) (L : ℕ → Finset (Site d))
    (hx : ∀ j, x ∈ L j) (hc : ∀ j, IsLatticeCube (L j))
    (hex : ∀ R, ∀ᶠ j in atTop, box R ⊆ L j) :
    Tendsto (fun j => ev μ (secondGap β (⟨x,hx j⟩ : L j) ∘ qField)) atTop (𝓝 0) := by
  let D : Finset (Site d) := {x}
  let i : D := ⟨x,Finset.mem_singleton_self _⟩
  obtain ⟨u,hu⟩ := H.hc
  have hf := (theorem_7_1_caps d 3 H.hd (Or.inr rfl) u β H.hβ hu μ H.gibbs H.stat).2 0
    le_rfl (by positivity)
  have he : ev μ (harmonic i) = 0 :=
    ((mode_lateral i).mul (mode_lateral i)).ref_zero H (by norm_num)
  have ht : Tendsto (fun j => ev (zeroFieldGibbsKernel β (L j) (aligned d)) (harmonic i))
      atTop (𝓝 0) := by
    rw [← he]
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨R,hR⟩ := hf D (harmonic i) (harmonic_cont i) ε hε
    filter_upwards [hex R] with j hj
    rw [Real.dist_eq]
    exact hR _ (hc j) hj (aligned d) ⟨idBasisSpin 1,fun _ _ => by
      rw [Real.cos_zero,aligned,spinDot_self]⟩
  exact squeeze_zero (fun j => integral_nonneg fun _ => gap_nn H.hβ.le _ _)
    (fun j => gap_upper H (⟨x,hx j⟩ : L j) (hc j)) ht


def outsidePin (β : ℝ) (D : Finset (Site d)) (q : Site d → ℝ) (i : D) :=
  β * (∑ y ∈ nnNeighbors i.1 \ D, clamp01 (q y)) * clamp01 (q i.1)

def actualGap (β : ℝ) (i : D) (q : Site d → ℝ) :=
  clamp01 (q i.1)^2 * planarExpect (internalEdgesSub D) (bond β (D.restrict q))
    (outsidePin β D q) 0 (fun θ => Real.cos (2 * θ i))

lemma actual_bounds (hβ : 0 ≤ β) (i : D) (q : Site d → ℝ) :
    0 ≤ actualGap β i q ∧ actualGap β i q ≤ secondGap β i (D.restrict q) := by
  have hn (j : D) : 0 ≤ outsidePin β D q j :=
    mul_nonneg (mul_nonneg hβ (Finset.sum_nonneg fun y _ => clamp01_nonneg _)) (clamp01_nonneg _)
  have ht (j : D) : outsidePin β D q j ≤ pin β (D.restrict q) j := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hβ) (clamp01_nonneg _)
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using
      (Finset.sum_le_sum (s := nnNeighbors j.1 \ D)
        (f := fun y => clamp01 (q y)) (g := fun _ => (1:ℝ)) (fun _ _ => clamp01_le_one _))
  have he : (fun θ : D → ℝ => Real.cos (2 * θ i)) =
      fun θ => Real.cos (∑ j : D, (tone i j : ℝ) * θ j) := by
    funext θ; simp [tone]
  unfold actualGap
  rw [he]
  constructor
  · exact mul_nonneg (sq_nonneg _) (planar_cos_mean_nonneg _ _ _
      (fun e _ => bond_nonneg hβ (D.restrict q) e) hn (tone i))
  · exact mul_le_mul_of_nonneg_left (planar_cos_mono_coupling_field _ _ _ _ _
      (fun e _ => bond_nonneg hβ (D.restrict q) e) (fun _ _ => le_rfl) hn ht (tone i))
      (sq_nonneg _)

def transverse (s : Config d 3) (x : Site d) :=
  Real.sqrt (1 - ((s x : Vec 3) 0)^2)


lemma gap_measurable (β : ℝ) (i : D) : Measurable (actualGap β i) := by
  let E := internalEdgesSub D
  let F := fun p : (Site d → ℝ) × (D → ℝ) => Real.exp
    (planarEnergy E (bond β (D.restrict p.1)) (outsidePin β D p.1) 0 p.2)
  have hm (j : D) : Continuous (fun q : Site d → ℝ => outsidePin β D q j) :=
    (continuous_const.mul (continuous_finsetSum _ (fun y _ =>
      continuous_clamp01.comp (continuous_apply y)))).mul
      (continuous_clamp01.comp (continuous_apply j.1))
  have hr : Continuous (D.restrict : (Site d → ℝ) → (D → ℝ)) :=
    continuous_pi fun j => continuous_apply j.1
  have hF : Continuous F := by
    refine Real.continuous_exp.comp (Continuous.add ?_ ?_)
    · exact continuous_finsetSum _ fun e _ =>
        ((continuous_bond β e).comp (hr.comp continuous_fst)).mul
          ((CapsProof.continuous_edgeCos e).comp continuous_snd)
    · exact continuous_finsetSum _ fun j _ =>
        ((hm j).comp continuous_fst).mul (Real.continuous_cos.comp
          (((continuous_apply j).comp continuous_snd).sub continuous_const))
  have hG : Continuous (fun p : (Site d → ℝ) × (D → ℝ) => F p * Real.cos (2 * p.2 i)) :=
    hF.mul (Real.continuous_cos.comp (continuous_const.mul ((continuous_apply i).comp continuous_snd)))
  unfold actualGap planarExpect planarZ
  exact ((continuous_clamp01.comp (continuous_apply i.1)).pow 2).measurable.mul
    ((hG.stronglyMeasurable.integral_prod_right'.measurable).div
      (hF.stronglyMeasurable.integral_prod_right'.measurable))

lemma gap_integrable (hβ : 0 ≤ β) (i : D) (μ : Measure (Config d 3)) [IsProbabilityMeasure μ] :
    Integrable (fun s => actualGap β i (transverse s)) μ := by
  have hc : Continuous (transverse (d := d)) := by
    apply continuous_pi
    intro x
    unfold transverse
    simp_rw [← spinDot_idBasisSpin (0 : Fin 3)]
    exact Real.continuous_sqrt.comp
      (continuous_const.sub ((continuous_spinDot.comp
        (continuous_const.prodMk (continuous_apply x))).pow 2))
  have hu := CapsProof.integrable_cylinder D ((gap_cont β i).comp continuous_q) μ
  refine hu.mono' ((gap_measurable β i).comp hc.measurable).aestronglyMeasurable
    (Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (actual_bounds hβ i (transverse s)).1]
  exact (actual_bounds hβ i (transverse s)).2

theorem actual_gap_limit (H : Reference β μ) (x : Site d) (L : ℕ → Finset (Site d))
    (hx : ∀ j, x ∈ L j) (hc : ∀ j, IsLatticeCube (L j))
    (hex : ∀ R, ∀ᶠ j in atTop, box R ⊆ L j) :
    Tendsto (fun j => ∫ s, actualGap β (⟨x,hx j⟩ : L j) (transverse s) ∂μ) atTop (𝓝 0) := by
  have : IsProbabilityMeasure μ := H.gibbs.1
  refine squeeze_zero (fun j => integral_nonneg fun s =>
    (actual_bounds H.hβ.le _ (transverse s)).1) ?_ (gap_limit H x L hx hc hex)
  intro j
  let i : L j := ⟨x,hx j⟩
  have hi := CapsProof.integrable_cylinder (L j) ((gap_cont β i).comp continuous_q) μ
  exact integral_mono (gap_integrable H.hβ.le i μ) hi
    fun s => (actual_bounds H.hβ.le i (transverse s)).2

end XYHeisenberg.Sampling
