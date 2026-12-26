-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.Modes

/-! In a nonzero angular mode, every bounded test of the signed longitudinal
field has zero correlation with either transverse component. -/

@[expose] public section
noncomputable section
open MeasureTheory Classical Filter Topology
open scoped ENNReal
namespace XYHeisenberg.Axial

variable {d : ℕ} {β : ℝ} {D : Finset (Site d)}

variable {Z : (D → Spin 3) → ℂ} {m : ℤ} {μ η : Measure (Config d 3)}

def longitudinal (s : D → Spin 3) (i : D) : ℝ := (s i : Vec 3) 0

lemma longitudinal_cont : Continuous (longitudinal (D := D)) :=
  continuous_pi fun i => coordinate_cont i 0

lemma longitude_polar (r : D → ℝ) (b : D → Bool) (θ : D → ℝ) :
    longitudinal (polar r b θ) = fun i => isingSpin (b i) * clamp01 (r i) := rfl

lemma Mode.envelope (hz : Mode Z m) (hβ : 0 ≤ β)
    (L : Finset (Site d)) (h : D ⊆ L) :
    ∃ P, Envelope β ((fun s => (Z s).re) ∘ crop h) ((fun s => (Z s).re) ∘ crop h) P := by
  obtain ⟨k,P,hp,hm,hn,hform⟩ := hz.form L h
  refine ⟨fun q => P q * response β k q,hp.mul (continuous_response β k),
    fun a b hab => mul_le_mul (hm hab) (response_mono hβ k hab)
      (response_nonneg hβ k a) (hn b),?_,?_⟩
  · intro ω r b
    refine (le_abs_self _).trans ?_
    have ht := plane_bound hβ ω r b (f := (fun s => (Z s).re) ∘ crop h) k (P (lengths r)) 0
      (fun θ => by simp only [Function.comp_apply,hform,Complex.mul_re,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,sub_zero,cis_re,add_zero])
    rwa [abs_of_nonneg (hn _)] at ht
  · intro r b
    exact (plane_eq hβ r b k (P (lengths r)) (fun θ => by
      simp only [Function.comp_apply,hform,Complex.mul_re,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,sub_zero,cis_re])).symm

lemma Mode.shift_envelope (hz : Mode Z m) (hβ : 0 ≤ β)
    (L : Finset (Site d)) (h : D ⊆ L) (G : (D → ℝ) → ℝ) (hb : ∀ p, |G p| ≤ 1)
    (t : ℝ) (f : ℂ → ℝ)
    (hf : ∀ a x : ℝ, f ((a : ℂ) * cis x) = a * Real.cos (x+t)) :
    ∃ P, Envelope β ((fun s => G (longitudinal s) * f (Z s)) ∘ crop h)
      ((fun s => (Z s).re) ∘ crop h) P := by
  obtain ⟨k,P,hp,hm,hn,hform⟩ := hz.form L h
  refine ⟨fun q => P q * response β k q,hp.mul (continuous_response β k),
    fun a b hab => mul_le_mul (hm hab) (response_mono hβ k hab)
      (response_nonneg hβ k a) (hn b),?_,?_⟩
  · intro ω r b
    let Y := crop h (fun i => isingSpin (b i) * clamp01 (r i))
    have hc (θ : L → ℝ) : longitudinal (crop h (polar r b θ)) = Y := rfl
    refine (le_abs_self _).trans ((plane_bound hβ ω r b k (G Y * P (lengths r)) t ?_).trans ?_)
    · intro θ
      simp only [Function.comp_apply,hc,hform,hf,mul_assoc]
    · rw [abs_mul,abs_of_nonneg (hn _)]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (hn _) (hb _)) (response_nonneg hβ _ _)
  · intro r b
    exact (plane_eq hβ r b k (P (lengths r)) (fun θ => by
      simp only [Function.comp_apply,hform,Complex.mul_re,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,sub_zero,cis_re])).symm

lemma Mode.ref_zero (hz : Mode Z m) (H : Reference β μ) (hm : m ≠ 0) :
    ev μ (fun s => (Z s).re) = 0 := by
  let t := Real.pi / (m:ℝ)
  have ht : (m:ℝ)*t = Real.pi := mul_div_cancel₀ _ (by exact_mod_cast hm)
  have hcis : cis ((m:ℝ)*t) = -1 := by rw [ht]; simp [cis]
  let F := fun s : Config d 3 => (Z (D.restrict s)).re
  have hc : Continuous F := Complex.continuous_re.comp
    (hz.cont.comp (continuous_pi fun i => continuous_apply i.1))
  have he : ∫ s, F s ∂μ = ∫ s, -F s ∂μ := by
    conv_lhs => rw [← H.symm (turn t)]
    rw [integral_map (idContinuous_rotateConfig _).measurable.aemeasurable hc.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    change (Z (rotate t (D.restrict s))).re = -(Z (D.restrict s)).re
    rw [hz.equiv,hcis,neg_one_mul,Complex.neg_re]
  rw [integral_neg] at he
  change ∫ s, F s ∂μ = 0
  linarith


lemma Mode.weight_zero (hz : Mode Z m) (H : Reference β μ) (hm : m ≠ 0)
    (hη : IsZeroFieldGibbsState β η) (hT : TransverseBound β η (idBasisSpin 0))
    (G : (D → ℝ) → ℝ) (hc : Continuous G) (hb : ∀ p, |G p| ≤ 1)
    (t : ℝ) (f : ℂ → ℝ) (hf : Continuous f)
    (he : ∀ a x : ℝ, f ((a : ℂ) * cis x) = a * Real.cos (x+t)) :
    ev η (fun s => G (longitudinal s) * f (Z s)) = 0 := by
  have hle (A : (D → ℝ) → ℝ) (ha : Continuous A) (hab : ∀ p, |A p| ≤ 1) :
      ev η (fun s => A (longitudinal s) * f (Z s)) ≤ 0 := by
    refine (compare H hη hT ((ha.comp longitudinal_cont).mul (hf.comp hz.cont))
      (Complex.continuous_re.comp hz.cont) ?_).trans_eq (hz.ref_zero H hm)
    exact fun L h => hz.shift_envelope H.hβ.le L h A hab t f he
  have hn := hle (fun p => -G p) hc.neg (fun p => by rw [abs_neg]; exact hb _)
  refine le_antisymm (hle G hc hb) ?_
  unfold ev at hn ⊢
  simp only [neg_mul,integral_neg,neg_nonpos] at hn
  exact hn

lemma Mode.parts_zero (hz : Mode Z m) (H : Reference β μ) (hm : m ≠ 0)
    (hη : IsZeroFieldGibbsState β η) (hT : TransverseBound β η (idBasisSpin 0))
    (G : (D → ℝ) → ℝ) (hc : Continuous G) (hb : ∀ p, |G p| ≤ 1) :
    ev η (fun s => G (longitudinal s) * (Z s).re) = 0 ∧
      ev η (fun s => G (longitudinal s) * (Z s).im) = 0 := by
  constructor
  · exact hz.weight_zero H hm hη hT G hc hb 0 Complex.re Complex.continuous_re
      (fun a x => by rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,cis_re,
        zero_mul,sub_zero,add_zero])
  · exact hz.weight_zero H hm hη hT G hc hb (-(Real.pi/2)) Complex.im Complex.continuous_im
      (fun a x => by rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,cis_im,
        zero_mul,add_zero,← sub_eq_add_neg,Real.cos_sub_pi_div_two])

lemma Mode.parts_rotate (hz : Mode Z m) (H : Reference β μ)
    (hη : IsZeroFieldGibbsState β η) (hT : TransverseBound β η (idBasisSpin 0))
    (G : (D → ℝ) → ℝ) (hc : Continuous G) (hb : ∀ p, |G p| ≤ 1) (t : ℝ) :
    ev (η.map (rotateConfig (turn t))) (fun s => G (longitudinal s) * (Z s).re) =
      ev η (fun s => G (longitudinal s) * (Z s).re) ∧
    ev (η.map (rotateConfig (turn t))) (fun s => G (longitudinal s) * (Z s).im) =
      ev η (fun s => G (longitudinal s) * (Z s).im) := by
  have : IsProbabilityMeasure η := hη.1
  let f := fun s => G (longitudinal s) * (Z s).re
  let g := fun s => G (longitudinal s) * (Z s).im
  have hf : Continuous f := (hc.comp longitudinal_cont).mul (Complex.continuous_re.comp hz.cont)
  have hg : Continuous g := (hc.comp longitudinal_cont).mul (Complex.continuous_im.comp hz.cont)
  have eqn (a : (D → Spin 3) → ℝ) (ha : Continuous a) :
      ev (η.map (rotateConfig (turn t))) a = ev η (a ∘ rotate t) :=
    integral_map (idContinuous_rotateConfig _).measurable.aemeasurable
      (ha.comp (show Continuous (D.restrict : Config d 3 → (D → Spin 3)) from
        continuous_pi fun i => continuous_apply i.1)).aestronglyMeasurable
  have hv (s : D → Spin 3) : longitudinal (rotate t s) = longitudinal s := funext fun i => turn_zero t (s i)
  change ev _ f = ev η f ∧ ev _ g = ev η g
  rw [eqn f hf,eqn g hg]
  by_cases hm : m = 0
  · subst m
    simp only [Function.comp_def,f,g,hv,hz.equiv,Int.cast_zero,zero_mul,cis_zero,one_mul]
    exact ⟨trivial,trivial⟩
  let c := cis ((m:ℝ)*t)
  have he₁ : f ∘ rotate t = fun s => c.re * f s - c.im * g s := by
    funext s
    simp only [Function.comp_def,f,g,hv,hz.equiv,Complex.mul_re,c]
    ring
  have he₂ : g ∘ rotate t = fun s => c.re * g s + c.im * f s := by
    funext s
    simp only [Function.comp_def,f,g,hv,hz.equiv,Complex.mul_im,c]
    ring
  have hi := CapsProof.integrable_cylinder D hf η
  have hj := CapsProof.integrable_cylinder D hg η
  obtain ⟨he₃,he₄⟩ : ev η f = 0 ∧ ev η g = 0 := hz.parts_zero H hm hη hT G hc hb
  rw [he₁,he₂]
  unfold ev at he₃ he₄ ⊢
  rw [integral_sub (hi.const_mul _) (hj.const_mul _),integral_add (hj.const_mul _) (hi.const_mul _)]
  simp only [integral_const_mul,he₃,he₄,mul_zero,add_zero,sub_zero,and_self]

end XYHeisenberg.Axial
