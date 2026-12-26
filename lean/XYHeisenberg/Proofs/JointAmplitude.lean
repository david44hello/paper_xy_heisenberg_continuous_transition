-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.LengthLaw
public import XYHeisenberg.Proofs.Products

/-! Recover the joint amplitudes from mixed tests of the lengths and the
squared second coordinates. Individual field laws alone would not suffice. -/

@[expose] public section
noncomputable section
open MeasureTheory Classical Filter Topology
open scoped ENNReal
namespace XYHeisenberg.Axial

variable {d : ℕ} {β : ℝ} {D : Finset (Site d)}

variable {μ η : Measure (Config d 3)}

def power (xs : List D) (p : D → ℝ) := (xs.map (fun i => (p i)^2)).prod

lemma continuous_power (xs : List D) : Continuous (power xs) := by
  induction xs with
  | nil => exact continuous_const
  | cons i xs ih => exact ((continuous_apply i).pow 2).mul ih

lemma power_abs (xs : List D) (s : D → Spin 3) :
    power xs (fun i => |projection (idBasisSpin 1) s i|) = word (xs++xs) s := by
  rw [word_append]
  induction xs with
  | nil => simp [power,word]
  | cons i xs ih =>
    change |spinDot (idBasisSpin 1) (s i)| ^ 2 * power xs _ =
      ((s i : Vec 3) 1 * word xs s) * ((s i : Vec 3) 1 * word xs s)
    rw [ih,sq_abs,spinDot_idBasisSpin]
    ring

theorem mixed_products (H : Reference β μ) (hη : IsZeroFieldGibbsState β η)
    (ht : TransverseBound β η (idBasisSpin 0)) (hi : Isotropic η) (he : SameLengths η μ)
    (xs : List D) (W : (D → ℝ) → ℝ) (hw : Continuous W) (hn : ∀ p, W p ∈ Set.Icc 0 1) :
    ev η (fun s => W (qField s) * word (xs++xs) s) =
      ev μ (fun s => W (qField s) * word (xs++xs) s) := by
  have ha := word_admits H.hβ.le (xs++xs)
  apply saturation H hη ht he ha.1 ha.2 _ W hw hn
  have h := common_absolute H hi he (continuous_power xs) (idBasisSpin 1)
  simpa only [mean,ev,Function.comp_apply,power_abs] using! h

abbrev I := Set.Icc (0:ℝ) 1
abbrev Joint (D : Finset (Site d)) := (D → I) × (D → I)

def monomials (D : Finset (Site d)) : Submonoid C(Joint D,ℝ) where
  carrier := {f | ∃ (W : (D → ℝ) → ℝ) (xs : List D), Continuous W ∧
    (∀ p, W p ∈ Set.Icc 0 1) ∧
    ∀ s, f s = W (fun i => (s.1 i).1) * (xs.map (fun i => (s.2 i).1)).prod}
  one_mem' := ⟨fun _ => 1, [], continuous_const, fun _ => ⟨zero_le_one,le_rfl⟩, by simp⟩
  mul_mem' := by
    rintro f g ⟨W,xs,hw,hn,hf⟩ ⟨V,ys,hv,hp,hg⟩
    refine ⟨fun p => W p * V p,xs++ys,hw.mul hv,fun p => ⟨mul_nonneg (hn p).1 (hp p).1,
      (mul_le_of_le_one_right (hn p).1 (hp p).2).trans (hn p).2⟩,?_⟩
    intro s
    simp only [ContinuousMap.mul_apply,hf,hg,List.map_append,List.prod_append]
    ring

lemma joint_separates (x y : Joint D) (h : x ≠ y) :
    ∃ f ∈ monomials D, f x ≠ f y := by
  by_contra! he
  apply h
  apply Prod.ext
  · funext i
    apply Subtype.ext
    let f : C(Joint D,ℝ) := ⟨fun s => (s.1 i).1,continuous_subtype_val.comp
      ((continuous_apply i).comp continuous_fst)⟩
    apply he f
    refine ⟨fun p => clamp01 (p i),[],continuous_clamp01.comp (continuous_apply i),
      fun _ => ⟨clamp01_nonneg _,clamp01_le_one _⟩,?_⟩
    intro s
    simp only [List.map_nil,List.prod_nil,mul_one]
    exact (clamp01_eq_of_mem (s.1 i).2.1 (s.1 i).2.2).symm
  · funext i
    apply Subtype.ext
    let f : C(Joint D,ℝ) := ⟨fun s => (s.2 i).1,continuous_subtype_val.comp
      ((continuous_apply i).comp continuous_snd)⟩
    apply he f
    exact ⟨fun _ => 1,[i],continuous_const,fun _ => ⟨zero_le_one,le_rfl⟩,by simp [f]⟩


def joint (s : D → Spin 3) : Joint D :=
  (fun i => ⟨qField s i,length_range s i⟩,
   fun i => ⟨((s i : Vec 3) 1)^2, sq_nonneg _,by
     nlinarith [idSpin3_norm_sq (s i),sq_nonneg ((s i : Vec 3) 0),sq_nonneg ((s i : Vec 3) 2)]⟩)

lemma continuous_joint : Continuous (joint (D := D)) := by
  apply Continuous.prodMk
  · exact continuous_pi fun i => Continuous.subtype_mk
      ((continuous_apply i).comp continuous_q) _
  · exact continuous_pi fun i => Continuous.subtype_mk ((coordinate_cont i 1).pow 2) _

lemma prod_joint (xs : List D) (s : D → Spin 3) :
    (xs.map (fun i => ((joint s).2 i).1)).prod = word (xs++xs) s := by
  rw [← power_abs]
  simp only [joint, power,projection,spinDot_idBasisSpin,sq_abs]

theorem joint_law (H : Reference β μ) (hη : IsZeroFieldGibbsState β η)
    (ht : TransverseBound β η (idBasisSpin 0)) (hi : Isotropic η) (he : SameLengths η μ)
    (F : Joint D → ℝ) (hf : Continuous F) :
    ev η (F ∘ joint) = ev μ (F ∘ joint) := by
  have : IsProbabilityMeasure μ := H.gibbs.1
  have : IsProbabilityMeasure η := hη.1
  let J : Config d 3 → Joint D := fun s => joint (D.restrict s)
  have hc : Continuous J := continuous_joint.comp (continuous_pi fun i => continuous_apply i.1)
  have : IsProbabilityMeasure (η.map J) := idIsProb_map hc.measurable
  have : IsProbabilityMeasure (μ.map J) := idIsProb_map hc.measurable
  change (∫ s, F (J s) ∂η) = ∫ s, F (J s) ∂μ
  rw [← integral_map hc.measurable.aemeasurable hf.aestronglyMeasurable,
      ← integral_map hc.measurable.aemeasurable hf.aestronglyMeasurable]
  refine integral_eq_of_submonoid_separatesPoints _ _ (monomials D) joint_separates ?_ F hf
  rintro f ⟨W,xs,hw,hn,hf'⟩
  rw [integral_map hc.measurable.aemeasurable f.continuous.aestronglyMeasurable,
      integral_map hc.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  have hx (s : Config d 3) : f (J s) =
      W (qField (D.restrict s)) * word (xs++xs) (D.restrict s) := by
    rw [hf']
    unfold J
    rw [prod_joint]
    rfl
  simp_rw [hx]
  exact mixed_products H hη ht hi he xs W hw hn

def restore (p : Joint D) (i : D) (j : Fin 3) : ℝ :=
  if j = 0 then sqrtComp (p.1 i).1 else
    if j = 1 then Real.sqrt (p.2 i).1 else Real.sqrt ((p.1 i).1^2 - (p.2 i).1)

lemma continuous_restore : Continuous (restore (D := D)) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have h₁ : Continuous (fun p : Joint D => (p.1 i).1) :=
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst)
  have h₂ : Continuous (fun p : Joint D => (p.2 i).1) :=
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
  unfold restore sqrtComp
  split_ifs
  · exact Real.continuous_sqrt.comp (continuous_const.sub (h₁.pow 2))
  · exact Real.continuous_sqrt.comp h₂
  · exact Real.continuous_sqrt.comp ((h₁.pow 2).sub h₂)

lemma restore_joint (s : D → Spin 3) (i : D) (j : Fin 3) :
    restore (joint s) i j = |(s i : Vec 3) j| := by
  fin_cases j
  · exact abs_first s i
  · exact Real.sqrt_sq_eq_abs _
  · change Real.sqrt ((qField s i)^2 - ((s i : Vec 3) 1)^2) = |(s i : Vec 3) 2|
    have hx : (qField s i)^2 - ((s i : Vec 3) 1)^2 = ((s i : Vec 3) 2)^2 := by
      linarith [q_square s i,idSpin3_norm_sq (s i)]
    rw [hx, Real.sqrt_sq_eq_abs]

theorem amplitudes (H : Reference β μ) (hη : IsZeroFieldGibbsState β η)
    (ht : TransverseBound β η (idBasisSpin 0)) (hi : Isotropic η) :
    η.map absCoordField = μ.map absCoordField := by
  have : IsProbabilityMeasure μ := H.gibbs.1
  have : IsProbabilityMeasure η := hη.1
  apply absCoord_measure_eq_of_cylinder
  intro D F hf
  have he := common_lengths H hη ht hi
  have hx (s : Config d 3) : restore (joint (D.restrict s)) = fun i : D => absCoordField s i.1 :=
    funext fun i => funext fun j => restore_joint (D.restrict s) i j
  simpa only [ev,Function.comp_apply,hx] using
    joint_law H hη ht hi he (F ∘ restore) (hf.comp continuous_restore)

end XYHeisenberg.Axial
