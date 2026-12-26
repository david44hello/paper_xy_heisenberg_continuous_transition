-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.ModeBounds

/-! Rotation invariance of the three-component spin law at a single
admissible axis, by density of the longitudinal and angular tests. -/

@[expose] public section
noncomputable section
open MeasureTheory Classical Filter Topology
open scoped ENNReal
namespace XYHeisenberg.Axial

variable {d : ℕ} {β : ℝ} {D : Finset (Site d)}

variable {μ η : Measure (Config d 3)}

def tests (D : Finset (Site d)) : Set C(D → Spin 3, ℝ) :=
  {f | ∃ (G : (D → ℝ) → ℝ) (Z : (D → Spin 3) → ℂ) (m : ℤ),
    Continuous G ∧ (∀ x, |G x| ≤ 1) ∧ Mode Z m ∧
      ((∀ s, f s = G (longitudinal s) * (Z s).re) ∨
       (∀ s, f s = G (longitudinal s) * (Z s).im))}

lemma one_mem : (1 : C(D → Spin 3, ℝ)) ∈ tests D :=
  ⟨fun _ => 1,fun _ => 1,0,continuous_const,fun _ => abs_one.le,mode_one,.inl (by simp)⟩

lemma factor_mem {Z : (D → Spin 3) → ℂ} {m : ℤ} (hz : Mode Z m)
    {P : (D → ℝ) → ℝ} (hc : Continuous P) (hb : ∀ x, |P x| ≤ 1) :
    (⟨fun s => P (longitudinal s) * (Z s).re,
        (hc.comp longitudinal_cont).mul (Complex.continuous_re.comp hz.cont)⟩ :
        C(D → Spin 3, ℝ)) ∈ Submodule.span ℝ (tests D) ∧
    (⟨fun s => P (longitudinal s) * (Z s).im,
        (hc.comp longitudinal_cont).mul (Complex.continuous_im.comp hz.cont)⟩ :
        C(D → Spin 3, ℝ)) ∈ Submodule.span ℝ (tests D) :=
  ⟨Submodule.subset_span ⟨P,Z,m,hc,hb,hz,Or.inl (fun _ => rfl)⟩,
    Submodule.subset_span ⟨P,Z,m,hc,hb,hz,Or.inr (fun _ => rfl)⟩⟩

lemma closed_mul (f : C(D → Spin 3, ℝ)) (hf : f ∈ tests D)
    (g : C(D → Spin 3, ℝ)) (hg : g ∈ tests D) :
    f * g ∈ Submodule.span ℝ (tests D) := by
  obtain ⟨A,Z,m,ha,hA,hz,hf⟩ := hf
  obtain ⟨B,W,n,hb,hB,hw,hg⟩ := hg
  let S := Submodule.span ℝ (tests D)
  let P := fun x => A x * B x
  have hc : Continuous P := ha.mul hb
  have hp : ∀ x, |P x| ≤ 1 := fun x => by
    unfold P
    rw [abs_mul]
    exact (mul_le_mul (hA x) (hB x) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  obtain ⟨hr₁,hi₁⟩ := factor_mem (hz.mul hw) hc hp
  obtain ⟨hr₂,hi₂⟩ := factor_mem (hz.mul hw.conj) hc hp
  rcases hf with hf|hf <;> rcases hg with hg|hg
  · convert S.smul_mem ((2:ℝ)⁻¹) (S.add_mem hr₁ hr₂) using 1
    ext s
    simp [hf,hg,P]
    <;> ring
  · convert S.smul_mem ((2:ℝ)⁻¹) (S.sub_mem hi₁ hi₂) using 1
    ext s
    simp [hf,hg,P]
    <;> ring
  · convert S.smul_mem ((2:ℝ)⁻¹) (S.add_mem hi₁ hi₂) using 1
    ext s
    simp [hf,hg,P]
    <;> ring
  · convert S.smul_mem ((2:ℝ)⁻¹) (S.sub_mem hr₂ hr₁) using 1
    ext s
    simp [hf,hg,P]
    <;> ring

lemma coordinate_mem (i : D) (j : Fin 3) :
    (⟨fun s => (s i : Vec 3) j,coordinate_cont i j⟩ : C(D → Spin 3, ℝ)) ∈ tests D := by
  fin_cases j
  · let G := fun p : D → ℝ => max (-1) (min 1 (p i))
    have hc : Continuous G := continuous_const.max (continuous_const.min (continuous_apply i))
    have hb (p) : |G p| ≤ 1 :=
      abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    refine ⟨G,_,_,hc,hb,mode_one,.inl ?_⟩
    intro s
    have hs := abs_spinDot_le_one (idBasisSpin 0) (s i)
    rw [spinDot_idBasisSpin] at hs
    change (s i : Vec 3) 0 = max (-1) (min 1 ((s i : Vec 3) 0)) * (1:ℂ).re
    rw [min_eq_right (abs_le.mp hs).2,max_eq_right (abs_le.mp hs).1,Complex.one_re,mul_one]
  · refine ⟨fun _ => 1,_,_,continuous_const,fun _ => abs_one.le,mode_lateral i,.inl ?_⟩
    intro s; rw [one_mul,lateral_re]; rfl
  · refine ⟨fun _ => 1,_,_,continuous_const,fun _ => abs_one.le,mode_lateral i,.inr ?_⟩
    intro s; rw [one_mul,lateral_im]; rfl

lemma separates {s t : D → Spin 3} (hne : s ≠ t) : ∃ f ∈ tests D, f s ≠ f t := by
  by_contra! h
  apply hne
  funext i
  apply Subtype.ext
  ext j
  exact h _ (coordinate_mem i j)

theorem rotation_invariant (H : Reference β μ) (hη : IsZeroFieldGibbsState β η)
    (hT : TransverseBound β η (idBasisSpin 0)) (t : ℝ) :
    η.map (rotateConfig (turn t)) = η := by
  let ν := η.map (rotateConfig (turn t))
  have : IsProbabilityMeasure η := hη.1
  have : IsProbabilityMeasure ν := idIsProb_map (idContinuous_rotateConfig (turn t)).measurable
  change ν = η
  apply measure_eq_of_forall_cylinder_integral_eq
  intro D f hf
  have hc : Continuous (D.restrict : Config d 3 → (D → Spin 3)) :=
    continuous_pi fun i => continuous_apply i.1
  have : IsProbabilityMeasure (ν.map D.restrict) := idIsProb_map hc.measurable
  have : IsProbabilityMeasure (η.map D.restrict) := idIsProb_map hc.measurable
  rw [← integral_map hc.measurable.aemeasurable hf.aestronglyMeasurable,
    ← integral_map hc.measurable.aemeasurable hf.aestronglyMeasurable]
  refine integral_eq_of_span_separatesPoints _ _ (tests D) (Submodule.subset_span one_mem)
    closed_mul (fun _ _ => separates) ?_ f hf
  intro g hg
  rw [integral_map hc.measurable.aemeasurable g.continuous.aestronglyMeasurable,
    integral_map hc.measurable.aemeasurable g.continuous.aestronglyMeasurable]
  obtain ⟨G,Z,m,hG,hb,hz,ht⟩ := hg
  have hj := hz.parts_rotate H hη hT G hG hb t
  rcases ht with he|he
  · simp_rw [he]; exact hj.1
  · simp_rw [he]; exact hj.2

end XYHeisenberg.Axial
