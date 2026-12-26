-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Defs.Later
public import XYHeisenberg.Proofs.Interfaces
import XYHeisenberg.Proofs.Inheritance
import all XYHeisenberg.Proofs.JointTail
import all XYHeisenberg.Proofs.FKTools
import all XYHeisenberg.Proofs.Sec3AmplitudeOrder
import all XYHeisenberg.Proofs.Sec4EmbeddedIsing
import all XYHeisenberg.Proofs.StrictInteraction
import all XYHeisenberg.Proofs.PlanarGinibre
import all XYHeisenberg.Proofs.FiniteIsing
import Mathlib.Analysis.Calculus.ParametricIntegral
public import XYHeisenberg.Proofs.WindowLimit
import all XYHeisenberg.Proofs.WindowPin
import all XYHeisenberg.Proofs.WindowOrder

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Classical Finset BigOperators
open scoped ENNReal BoundedContinuousFunction

namespace XYHeisenberg

namespace FKProof
/-! ## Part 4: Concrete Amplitude Models (`n = 2, 3`), Derivative Comparison, and Target Deduction -/

section ConcreteAmplitudeModelsAndTarget

private lemma integral_uniformBool_fk (f : Bool → ℝ) :
    ∫ b, f b ∂uniformBool = (2 : ℝ)⁻¹ * (f true + f false) := by
  rw [integral_fintype Integrable.of_finite]
  have hb : ∀ b : Bool, uniformBool.real {b} = (2 : ℝ)⁻¹ := fun b => by
    rw [Measure.real, uniformBool_singleton, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  simp only [Fintype.sum_bool, hb, smul_eq_mul]
  ring

private def ampProj (n : ℕ) [NeZero n] (s : Spin n) : I01 :=
  ⟨|(s : Vec n) 0|, ⟨abs_nonneg _, by rw [← spinDot_e0Spin]; exact abs_spinDot_le_one _ _⟩⟩

private lemma continuous_ampProj (n : ℕ) [NeZero n] : Continuous (ampProj n) := by
  refine Continuous.subtype_mk ?_ _
  have h : (fun s : Spin n => |(s : Vec n) 0|) = fun s => |spinDot (e0Spin n) s| := by
    ext s; rw [spinDot_e0Spin]
  rw [h]
  exact continuous_abs.comp (continuous_spinDot.comp (continuous_const.prodMk continuous_id))

private def ampPrior (n : ℕ) [NeZero n] : Measure I01 :=
  (uniformSpin n).map (ampProj n)

private instance ampPrior_isProbabilityMeasure (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (ampPrior n) :=
  isProb_map_far (continuous_ampProj n).measurable

private def ampPriorPi (V : Type*) [Fintype V] (n : ℕ) [NeZero n] : Measure (V → I01) :=
  Measure.pi (fun _ : V => ampPrior n)

private instance ampPriorPi_isProbabilityMeasure (V : Type*) [Fintype V] (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (ampPriorPi V n) := by
  unfold ampPriorPi; infer_instance

private def mkSpin2 (r : I01) (b₁ b₂ : Bool) : Spin 2 :=
  ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm
    (fun i => if i.val = 0 then isingSpin b₁ * (r : ℝ)
              else isingSpin b₂ * Real.sqrt (1 - (r : ℝ) ^ 2)), by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm
        (fun i : Fin 2 => if i.val = 0 then isingSpin b₁ * (r : ℝ)
                          else isingSpin b₂ * Real.sqrt (1 - (r : ℝ) ^ 2))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      change (isingSpin b₁ * (r : ℝ)) ^ 2 +
        (isingSpin b₂ * Real.sqrt (1 - (r : ℝ) ^ 2)) ^ 2 = 1
      rw [mul_pow, mul_pow, isingSpin_sq, isingSpin_sq, one_mul, one_mul,
        Real.sq_sqrt (one_sub_i01_sq_nonneg r)]
      ring
    nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin 2) ℝ).symm
      (fun i : Fin 2 => if i.val = 0 then isingSpin b₁ * (r : ℝ)
                        else isingSpin b₂ * Real.sqrt (1 - (r : ℝ) ^ 2)))]⟩

private lemma continuous_mkSpin2 :
    Continuous (fun p : I01 × (Bool × Bool) => mkSpin2 p.1 p.2.1 p.2.2) := by
  have hising : Continuous isingSpin := continuous_of_discreteTopology
  refine Continuous.subtype_mk ?_ _
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  by_cases hi : i.val = 0
  · simp only [hi, ↓reduceIte]
    exact (hising.comp (continuous_fst.comp continuous_snd)).mul
      (continuous_subtype_val.comp continuous_fst)
  · simp only [hi, ↓reduceIte]
    exact (hising.comp (continuous_snd.comp continuous_snd)).mul
      (Real.continuous_sqrt.comp (continuous_const.sub
        ((continuous_subtype_val.comp continuous_fst).pow 2)))

private def mkSpin3 (r : I01) (b : Bool) (θ : ℝ) : Spin 3 :=
  ⟨(EuclideanSpace.equiv (Fin 3) ℝ).symm
    (fun i => if i.val = 0 then isingSpin b * (r : ℝ)
              else if i.val = 1 then Real.sqrt (1 - (r : ℝ) ^ 2) * Real.cos θ
              else Real.sqrt (1 - (r : ℝ) ^ 2) * Real.sin θ), by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(EuclideanSpace.equiv (Fin 3) ℝ).symm
        (fun i : Fin 3 => if i.val = 0 then isingSpin b * (r : ℝ)
                          else if i.val = 1 then Real.sqrt (1 - (r : ℝ) ^ 2) * Real.cos θ
                          else Real.sqrt (1 - (r : ℝ) ^ 2) * Real.sin θ)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      change (isingSpin b * (r : ℝ)) ^ 2 +
        (Real.sqrt (1 - (r : ℝ) ^ 2) * Real.cos θ) ^ 2 +
        (Real.sqrt (1 - (r : ℝ) ^ 2) * Real.sin θ) ^ 2 = 1
      rw [mul_pow, mul_pow, mul_pow, isingSpin_sq, one_mul,
        Real.sq_sqrt (one_sub_i01_sq_nonneg r)]
      calc (r : ℝ) ^ 2 + (1 - (r : ℝ) ^ 2) * Real.cos θ ^ 2 + (1 - (r : ℝ) ^ 2) * Real.sin θ ^ 2
          = (r : ℝ) ^ 2 + (1 - (r : ℝ) ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = 1 := by rw [Real.cos_sq_add_sin_sq]; ring
    nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin 3) ℝ).symm
      (fun i : Fin 3 => if i.val = 0 then isingSpin b * (r : ℝ)
                        else if i.val = 1 then Real.sqrt (1 - (r : ℝ) ^ 2) * Real.cos θ
                        else Real.sqrt (1 - (r : ℝ) ^ 2) * Real.sin θ))]⟩

private lemma continuous_mkSpin3 :
    Continuous (fun p : I01 × (Bool × ℝ) => mkSpin3 p.1 p.2.1 p.2.2) := by
  have hising : Continuous isingSpin := continuous_of_discreteTopology
  have hr : Continuous (fun p : I01 × (Bool × ℝ) => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hb : Continuous (fun p : I01 × (Bool × ℝ) => p.2.1) :=
    continuous_fst.comp continuous_snd
  have hθ : Continuous (fun p : I01 × (Bool × ℝ) => p.2.2) :=
    continuous_snd.comp continuous_snd
  have hq : Continuous (fun p : I01 × (Bool × ℝ) => Real.sqrt (1 - (p.1 : ℝ) ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_const.sub (hr.pow 2))
  refine Continuous.subtype_mk ?_ _
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  by_cases hi0 : i.val = 0
  · simp only [hi0, ↓reduceIte]; exact (hising.comp hb).mul hr
  · by_cases hi1 : i.val = 1
    · simp only [hi1, ↓reduceIte]; exact hq.mul (Real.continuous_cos.comp hθ)
    · simp only [hi0, hi1, ↓reduceIte]; exact hq.mul (Real.continuous_sin.comp hθ)

private def flip2Fun (b₁ b₂ : Bool) (v : Vec 2) : Vec 2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    (fun i => (if i.val = 0 then isingSpin b₁ else isingSpin b₂) * v i)

private def flip2Iso (b₁ b₂ : Bool) : Vec 2 ≃ₗᵢ[ℝ] Vec 2 where
  toFun := flip2Fun b₁ b₂
  invFun := flip2Fun b₁ b₂
  map_add' x y := by
    ext i; fin_cases i
    · change isingSpin b₁ * (x 0 + y 0) = isingSpin b₁ * x 0 + isingSpin b₁ * y 0; ring
    · change isingSpin b₂ * (x 1 + y 1) = isingSpin b₂ * x 1 + isingSpin b₂ * y 1; ring
  map_smul' c x := by
    ext i; fin_cases i
    · change isingSpin b₁ * (c * x 0) = c * (isingSpin b₁ * x 0); ring
    · change isingSpin b₂ * (c * x 1) = c * (isingSpin b₂ * x 1); ring
  left_inv x := by
    ext i; fin_cases i
    · change isingSpin b₁ * (isingSpin b₁ * x 0) = x 0
      rw [← mul_assoc, isingSpin_mul_self, one_mul]
    · change isingSpin b₂ * (isingSpin b₂ * x 1) = x 1
      rw [← mul_assoc, isingSpin_mul_self, one_mul]
  right_inv x := by
    ext i; fin_cases i
    · change isingSpin b₁ * (isingSpin b₁ * x 0) = x 0
      rw [← mul_assoc, isingSpin_mul_self, one_mul]
    · change isingSpin b₂ * (isingSpin b₂ * x 1) = x 1
      rw [← mul_assoc, isingSpin_mul_self, one_mul]
  norm_map' x := by
    change ‖flip2Fun b₁ b₂ x‖ = ‖x‖
    have hsq : ‖flip2Fun b₁ b₂ x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      change (isingSpin b₁ * x 0) ^ 2 + (isingSpin b₂ * x 1) ^ 2 = x 0 ^ 2 + x 1 ^ 2
      rw [mul_pow, mul_pow, isingSpin_sq, isingSpin_sq, one_mul, one_mul]
    nlinarith [norm_nonneg (flip2Fun b₁ b₂ x), norm_nonneg x]

private lemma sum_bool_isingSpin_mul {α : Type*} [AddCommMonoid α] (x : ℝ) (f : ℝ → α) :
    (∑ b : Bool, f (isingSpin b * x)) = ∑ b : Bool, f (isingSpin b * |x|) := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
  · rw [abs_of_neg (not_le.mp hx)]
    simp only [Fintype.sum_bool, isingSpin, ↓reduceIte, Bool.false_eq_true, mul_neg,
      one_mul, neg_one_mul, neg_neg]
    exact add_comm _ _

private lemma uniformSpin_two_eq_map :
    uniformSpin 2 =
      ((ampPrior 2).prod (uniformBool.prod uniformBool)).map
        (fun p => mkSpin2 p.1 p.2.1 p.2.2) := by
  have : IsProbabilityMeasure
      (((ampPrior 2).prod (uniformBool.prod uniformBool)).map
        (fun p => mkSpin2 p.1 p.2.1 p.2.2)) :=
    isProb_map_far continuous_mkSpin2.measurable
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  rw [integral_map continuous_mkSpin2.measurable.aemeasurable g.continuous.aestronglyMeasurable]
  have hint_p : Integrable (fun p : I01 × (Bool × Bool) => g (mkSpin2 p.1 p.2.1 p.2.2))
      ((ampPrior 2).prod (uniformBool.prod uniformBool)) :=
    (g.continuous.comp continuous_mkSpin2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_prod _ hint_p]
  have hinner : ∀ r : I01,
      ∫ bb : Bool × Bool, g (mkSpin2 r bb.1 bb.2) ∂(uniformBool.prod uniformBool) =
        (4 : ℝ)⁻¹ * ∑ b₁ : Bool, ∑ b₂ : Bool, g (mkSpin2 r b₁ b₂) := by
    intro r
    rw [integral_prod _ Integrable.of_finite]
    simp_rw [integral_uniformBool_fk]
    simp only [Fintype.sum_bool]
    ring
  simp_rw [hinner]
  unfold ampPrior
  have hcont_sum : Continuous (fun r : I01 =>
      (4 : ℝ)⁻¹ * ∑ b₁ : Bool, ∑ b₂ : Bool, g (mkSpin2 r b₁ b₂)) :=
    continuous_const.mul (continuous_finsetSum _ fun b₁ _ =>
      continuous_finsetSum _ fun b₂ _ =>
        g.continuous.comp (continuous_mkSpin2.comp
          (continuous_id.prodMk (continuous_const.prodMk continuous_const))))
  rw [integral_map (continuous_ampProj 2).measurable.aemeasurable hcont_sum.aestronglyMeasurable]
  have hpt : ∀ s : Spin 2,
      (∑ b₁ : Bool, ∑ b₂ : Bool, g (mkSpin2 (ampProj 2 s) b₁ b₂)) =
        ∑ b₁ : Bool, ∑ b₂ : Bool, g (rotateSpin (flip2Iso b₁ b₂) s) := by
    intro s
    have hnorm : ((s : Vec 2) 0) ^ 2 + ((s : Vec 2) 1) ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq (s : Vec 2)
      rw [mem_sphere_zero_iff_norm.mp s.2, one_pow, Fin.sum_univ_two] at h
      simpa [Real.norm_eq_abs, sq_abs] using h.symm
    have hq : Real.sqrt (1 - |(s : Vec 2) 0| ^ 2) = |(s : Vec 2) 1| := by
      rw [sq_abs, show 1 - ((s : Vec 2) 0) ^ 2 = ((s : Vec 2) 1) ^ 2 by linarith,
        Real.sqrt_sq_eq_abs]
    let mkVec (x₀ x₁ : ℝ) (hx : x₀ ^ 2 + x₁ ^ 2 = 1) : Spin 2 :=
      ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i => if i.val = 0 then x₀ else x₁), by
        rw [mem_sphere_zero_iff_norm]
        have hsq : ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm
            (fun i : Fin 2 => if i.val = 0 then x₀ else x₁)‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simpa [Real.norm_eq_abs, sq_abs] using hx
        nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin 2) ℝ).symm
          (fun i : Fin 2 => if i.val = 0 then x₀ else x₁))]⟩
    let F : ℝ → ℝ → ℝ := fun x₀ x₁ =>
      if hx : x₀ ^ 2 + x₁ ^ 2 = 1 then g (mkVec x₀ x₁ hx) else 0
    have hL : ∀ b₁ b₂ : Bool,
        g (mkSpin2 (ampProj 2 s) b₁ b₂) =
          F (isingSpin b₁ * |(s : Vec 2) 0|) (isingSpin b₂ * |(s : Vec 2) 1|) := by
      intro b₁ b₂
      have hx : (isingSpin b₁ * |(s : Vec 2) 0|) ^ 2 + (isingSpin b₂ * |(s : Vec 2) 1|) ^ 2 = 1 := by
        rw [mul_pow, mul_pow, isingSpin_sq, isingSpin_sq, one_mul, one_mul, sq_abs, sq_abs, hnorm]
      simp only [F, hx, ↓reduceDIte]
      refine congrArg g (Subtype.ext ?_)
      ext i; fin_cases i
      · rfl
      · change isingSpin b₂ * Real.sqrt (1 - |(s : Vec 2) 0| ^ 2) = isingSpin b₂ * |(s : Vec 2) 1|
        rw [hq]
    have hR : ∀ b₁ b₂ : Bool,
        g (rotateSpin (flip2Iso b₁ b₂) s) =
          F (isingSpin b₁ * (s : Vec 2) 0) (isingSpin b₂ * (s : Vec 2) 1) := by
      intro b₁ b₂
      have hx : (isingSpin b₁ * (s : Vec 2) 0) ^ 2 + (isingSpin b₂ * (s : Vec 2) 1) ^ 2 = 1 := by
        rw [mul_pow, mul_pow, isingSpin_sq, isingSpin_sq, one_mul, one_mul, hnorm]
      simp only [F, hx, ↓reduceDIte]
      refine congrArg g (Subtype.ext ?_)
      ext i; fin_cases i <;> rfl
    simp_rw [hL, hR]
    calc ∑ b₁ : Bool, ∑ b₂ : Bool,
            F (isingSpin b₁ * |(s : Vec 2) 0|) (isingSpin b₂ * |(s : Vec 2) 1|)
        = ∑ b₁ : Bool, ∑ b₂ : Bool,
            F (isingSpin b₁ * |(s : Vec 2) 0|) (isingSpin b₂ * (s : Vec 2) 1) := by
          refine Finset.sum_congr rfl fun b₁ _ => ?_
          exact (sum_bool_isingSpin_mul ((s : Vec 2) 1)
            (fun y => F (isingSpin b₁ * |(s : Vec 2) 0|) y)).symm
      _ = ∑ b₁ : Bool, ∑ b₂ : Bool,
            F (isingSpin b₁ * (s : Vec 2) 0) (isingSpin b₂ * (s : Vec 2) 1) :=
          (sum_bool_isingSpin_mul ((s : Vec 2) 0)
            (fun x => ∑ b₂ : Bool, F x (isingSpin b₂ * (s : Vec 2) 1))).symm
  simp_rw [hpt]
  rw [integral_const_mul]
  have hint_rot : ∀ b₁ b₂ : Bool,
      Integrable (fun s : Spin 2 => g (rotateSpin (flip2Iso b₁ b₂) s)) (uniformSpin 2) :=
    fun b₁ b₂ => (g.continuous.comp (continuous_rotateSpin _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hinv_term : ∀ b₁ b₂ : Bool,
      ∫ s, g (rotateSpin (flip2Iso b₁ b₂) s) ∂(uniformSpin 2) = ∫ s, g s ∂(uniformSpin 2) := by
    intro b₁ b₂
    have hm := integral_map (μ := uniformSpin 2) (φ := rotateSpin (flip2Iso b₁ b₂))
      (measurable_rotateSpin _).aemeasurable (f := g) g.continuous.aestronglyMeasurable
    rw [uniformSpin_map_rotateSpin] at hm
    exact hm.symm
  rw [integral_finsetSum _ (fun b₁ _ => integrable_finsetSum _ fun b₂ _ => hint_rot b₁ b₂)]
  have hrow : ∀ b₁ : Bool,
      ∫ s, (∑ b₂ : Bool, g (rotateSpin (flip2Iso b₁ b₂) s)) ∂(uniformSpin 2) =
        2 * ∫ s, g s ∂(uniformSpin 2) := by
    intro b₁
    rw [integral_finsetSum _ (fun b₂ _ => hint_rot b₁ b₂)]
    simp only [Fintype.sum_bool, hinv_term]
    ring
  simp_rw [hrow]
  simp only [Fintype.sum_bool]
  ring

private def rot3Fun (b : Bool) (φ : ℝ) (v : Vec 3) : Vec 3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm
    (fun i => if i.val = 0 then isingSpin b * v 0
              else if i.val = 1 then v 1 * Real.cos φ - v 2 * Real.sin φ
              else v 1 * Real.sin φ + v 2 * Real.cos φ)

private def rot3InvFun (b : Bool) (φ : ℝ) (v : Vec 3) : Vec 3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm
    (fun i => if i.val = 0 then isingSpin b * v 0
              else if i.val = 1 then v 1 * Real.cos φ + v 2 * Real.sin φ
              else -v 1 * Real.sin φ + v 2 * Real.cos φ)

private def rot3Iso (b : Bool) (φ : ℝ) : Vec 3 ≃ₗᵢ[ℝ] Vec 3 where
  toFun := rot3Fun b φ
  invFun := rot3InvFun b φ
  map_add' x y := by
    ext i; fin_cases i
    · change isingSpin b * (x 0 + y 0) = isingSpin b * x 0 + isingSpin b * y 0; ring
    · change (x 1 + y 1) * Real.cos φ - (x 2 + y 2) * Real.sin φ =
        (x 1 * Real.cos φ - x 2 * Real.sin φ) + (y 1 * Real.cos φ - y 2 * Real.sin φ); ring
    · change (x 1 + y 1) * Real.sin φ + (x 2 + y 2) * Real.cos φ =
        (x 1 * Real.sin φ + x 2 * Real.cos φ) + (y 1 * Real.sin φ + y 2 * Real.cos φ); ring
  map_smul' c x := by
    ext i; fin_cases i
    · change isingSpin b * (c * x 0) = c * (isingSpin b * x 0); ring
    · change (c * x 1) * Real.cos φ - (c * x 2) * Real.sin φ =
        c * (x 1 * Real.cos φ - x 2 * Real.sin φ); ring
    · change (c * x 1) * Real.sin φ + (c * x 2) * Real.cos φ =
        c * (x 1 * Real.sin φ + x 2 * Real.cos φ); ring
  left_inv x := by
    have hsc := Real.cos_sq_add_sin_sq φ
    ext i; fin_cases i
    · change isingSpin b * (isingSpin b * x 0) = x 0
      rw [← mul_assoc, isingSpin_mul_self, one_mul]
    · change (x 1 * Real.cos φ - x 2 * Real.sin φ) * Real.cos φ +
        (x 1 * Real.sin φ + x 2 * Real.cos φ) * Real.sin φ = x 1
      calc _ = x 1 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
        _ = x 1 := by rw [hsc, mul_one]
    · change -(x 1 * Real.cos φ - x 2 * Real.sin φ) * Real.sin φ +
        (x 1 * Real.sin φ + x 2 * Real.cos φ) * Real.cos φ = x 2
      calc _ = x 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
        _ = x 2 := by rw [hsc, mul_one]
  right_inv x := by
    have hsc := Real.cos_sq_add_sin_sq φ
    ext i; fin_cases i
    · change isingSpin b * (isingSpin b * x 0) = x 0
      rw [← mul_assoc, isingSpin_mul_self, one_mul]
    · change (x 1 * Real.cos φ + x 2 * Real.sin φ) * Real.cos φ -
        (-x 1 * Real.sin φ + x 2 * Real.cos φ) * Real.sin φ = x 1
      calc _ = x 1 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
        _ = x 1 := by rw [hsc, mul_one]
    · change (x 1 * Real.cos φ + x 2 * Real.sin φ) * Real.sin φ +
        (-x 1 * Real.sin φ + x 2 * Real.cos φ) * Real.cos φ = x 2
      calc _ = x 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
        _ = x 2 := by rw [hsc, mul_one]
  norm_map' x := by
    change ‖rot3Fun b φ x‖ = ‖x‖
    have hsc := Real.cos_sq_add_sin_sq φ
    have hsq : ‖rot3Fun b φ x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      change (isingSpin b * x 0) ^ 2 + (x 1 * Real.cos φ - x 2 * Real.sin φ) ^ 2 +
        (x 1 * Real.sin φ + x 2 * Real.cos φ) ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
      rw [mul_pow, isingSpin_sq, one_mul]
      calc x 0 ^ 2 + (x 1 * Real.cos φ - x 2 * Real.sin φ) ^ 2 +
            (x 1 * Real.sin φ + x 2 * Real.cos φ) ^ 2
          = x 0 ^ 2 + (x 1 ^ 2 + x 2 ^ 2) * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
        _ = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by rw [hsc]; ring
    nlinarith [norm_nonneg (rot3Fun b φ x), norm_nonneg x]

private lemma exists_polar_two (x y : ℝ) :
    ∃ α : ℝ, x = Real.sqrt (x ^ 2 + y ^ 2) * Real.cos α ∧
             y = Real.sqrt (x ^ 2 + y ^ 2) * Real.sin α := by
  set ρ := Real.sqrt (x ^ 2 + y ^ 2)
  by_cases hρ : ρ = 0
  · have hx0 : x = 0 := by
      have h0 : x ^ 2 + y ^ 2 ≤ 0 := Real.sqrt_eq_zero'.mp hρ
      nlinarith [sq_nonneg x, sq_nonneg y]
    have hy0 : y = 0 := by
      have h0 : x ^ 2 + y ^ 2 ≤ 0 := Real.sqrt_eq_zero'.mp hρ
      nlinarith [sq_nonneg x, sq_nonneg y]
    exact ⟨0, by simp [hx0, hρ], by simp [hy0, hρ]⟩
  · have hρ_sq : ρ ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
    set u : ℝ := x / ρ
    set v : ℝ := y / ρ
    have huv : u ^ 2 + v ^ 2 = 1 := by dsimp [u, v]; field_simp [hρ]; linarith
    have hu_le : |u| ≤ 1 := by
      have h1 : |u| ^ 2 ≤ 1 ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg v]
      exact (abs_le_of_sq_le_sq' h1 zero_le_one).2
    let θ₀ : ℝ := Real.arccos u
    have hcos : Real.cos θ₀ = u := Real.cos_arccos (abs_le.mp hu_le).1 (abs_le.mp hu_le).2
    have hsin_sq : Real.sin θ₀ ^ 2 = v ^ 2 := by
      have := Real.cos_sq_add_sin_sq θ₀; rw [hcos] at this; linarith
    have hsin_nn : 0 ≤ Real.sin θ₀ :=
      Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg u) (Real.arccos_le_pi u)
    by_cases hv : 0 ≤ v
    · have hsin : Real.sin θ₀ = v := by
        have h1 : |Real.sin θ₀| = |v| := by
          rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs, hsin_sq]
        rwa [abs_of_nonneg hsin_nn, abs_of_nonneg hv] at h1
      refine ⟨θ₀, ?_, ?_⟩
      · rw [hcos]; dsimp [u]; exact (mul_div_cancel₀ x hρ).symm
      · rw [hsin]; dsimp [v]; exact (mul_div_cancel₀ y hρ).symm
    · have hsin : Real.sin (-θ₀) = v := by
        rw [Real.sin_neg]
        have h1 : |Real.sin θ₀| = |v| := by
          rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs, hsin_sq]
        rw [abs_of_nonneg hsin_nn, abs_of_neg (not_le.mp hv)] at h1
        linarith
      refine ⟨-θ₀, ?_, ?_⟩
      · rw [Real.cos_neg, hcos]; dsimp [u]; exact (mul_div_cancel₀ x hρ).symm
      · rw [hsin]; dsimp [v]; exact (mul_div_cancel₀ y hρ).symm

private lemma uniformSpin_three_eq_map :
    uniformSpin 3 =
      ((ampPrior 3).prod (uniformBool.prod circleAngleLaw)).map
        (fun p => mkSpin3 p.1 p.2.1 p.2.2) := by
  have : IsProbabilityMeasure
      (((ampPrior 3).prod (uniformBool.prod circleAngleLaw)).map
        (fun p => mkSpin3 p.1 p.2.1 p.2.2)) :=
    isProb_map_far continuous_mkSpin3.measurable
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  rw [integral_map continuous_mkSpin3.measurable.aemeasurable g.continuous.aestronglyMeasurable]
  have hbound_g : ∀ (r : I01) (b : Bool) (φ : ℝ), ‖g (mkSpin3 r b φ)‖ ≤ ‖g‖ :=
    fun r b φ => g.norm_coe_le_norm _
  have hint_p : Integrable (fun p : I01 × (Bool × ℝ) => g (mkSpin3 p.1 p.2.1 p.2.2))
      ((ampPrior 3).prod (uniformBool.prod circleAngleLaw)) :=
    Integrable.of_bound (g.continuous.comp continuous_mkSpin3).aestronglyMeasurable ‖g‖
      (Eventually.of_forall fun p => hbound_g p.1 p.2.1 p.2.2)
  rw [integral_prod _ hint_p]
  have hinner : ∀ r : I01,
      ∫ bφ : Bool × ℝ, g (mkSpin3 r bφ.1 bφ.2) ∂(uniformBool.prod circleAngleLaw) =
        (2 : ℝ)⁻¹ * ((∫ φ, g (mkSpin3 r true φ) ∂circleAngleLaw) +
          (∫ φ, g (mkSpin3 r false φ) ∂circleAngleLaw)) := by
    intro r
    have hint_r : Integrable (fun bφ : Bool × ℝ => g (mkSpin3 r bφ.1 bφ.2))
        (uniformBool.prod circleAngleLaw) :=
      Integrable.of_bound
        (g.continuous.comp (continuous_mkSpin3.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
        ‖g‖ (Eventually.of_forall fun bφ => hbound_g r bφ.1 bφ.2)
    rw [integral_prod _ hint_r, integral_uniformBool_fk]
  simp_rw [hinner]
  unfold ampPrior
  have hmeas_b : ∀ b : Bool, AEStronglyMeasurable
      (fun r : I01 => ∫ φ, g (mkSpin3 r b φ) ∂circleAngleLaw)
      ((uniformSpin 3).map (ampProj 3)) := fun b =>
    ((g.continuous.comp (continuous_mkSpin3.comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))).stronglyMeasurable.integral_prod_right').aestronglyMeasurable
  have hm_amp := integral_map (μ := uniformSpin 3) (φ := ampProj 3)
    (continuous_ampProj 3).measurable.aemeasurable
    (f := fun r : I01 => (2 : ℝ)⁻¹ *
      ((∫ φ, g (mkSpin3 r true φ) ∂circleAngleLaw) + (∫ φ, g (mkSpin3 r false φ) ∂circleAngleLaw)))
    (((hmeas_b true).add (hmeas_b false)).const_mul _)
  rw [hm_amp]
  have hrot_cont : ∀ b : Bool, Continuous (fun p : Spin 3 × ℝ => rotateSpin (rot3Iso b p.2) p.1) := by
    intro b
    refine Continuous.subtype_mk ?_ _
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    have hv0 : Continuous (fun p : Spin 3 × ℝ => (p.1 : Vec 3) 0) := by
      have : (fun p : Spin 3 × ℝ => (p.1 : Vec 3) 0) = fun p => spinDot (stdSpin 0) p.1 := by
        ext p; rw [spinDot_stdSpin]
      rw [this]; exact continuous_spinDot.comp (continuous_const.prodMk continuous_fst)
    have hv1 : Continuous (fun p : Spin 3 × ℝ => (p.1 : Vec 3) 1) := by
      have : (fun p : Spin 3 × ℝ => (p.1 : Vec 3) 1) = fun p => spinDot (stdSpin 1) p.1 := by
        ext p; rw [spinDot_stdSpin]
      rw [this]; exact continuous_spinDot.comp (continuous_const.prodMk continuous_fst)
    have hv2 : Continuous (fun p : Spin 3 × ℝ => (p.1 : Vec 3) 2) := by
      have : (fun p : Spin 3 × ℝ => (p.1 : Vec 3) 2) = fun p => spinDot (stdSpin 2) p.1 := by
        ext p; rw [spinDot_stdSpin]
      rw [this]; exact continuous_spinDot.comp (continuous_const.prodMk continuous_fst)
    dsimp [rot3Iso, rot3Fun]
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceIte]; exact continuous_const.mul hv0
    · by_cases hi1 : i.val = 1
      · simp only [hi1, ↓reduceIte]
        exact (hv1.mul (Real.continuous_cos.comp continuous_snd)).sub
          (hv2.mul (Real.continuous_sin.comp continuous_snd))
      · simp only [hi0, hi1, ↓reduceIte]
        exact (hv1.mul (Real.continuous_sin.comp continuous_snd)).add
          (hv2.mul (Real.continuous_cos.comp continuous_snd))
  have hpt : ∀ s : Spin 3,
      (∫ φ, g (mkSpin3 (ampProj 3 s) true φ) ∂circleAngleLaw) +
          (∫ φ, g (mkSpin3 (ampProj 3 s) false φ) ∂circleAngleLaw) =
        (∫ φ, g (rotateSpin (rot3Iso true φ) s) ∂circleAngleLaw) +
          (∫ φ, g (rotateSpin (rot3Iso false φ) s) ∂circleAngleLaw) := by
    intro s
    have hnorm : ((s : Vec 3) 0) ^ 2 + ((s : Vec 3) 1) ^ 2 + ((s : Vec 3) 2) ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq (s : Vec 3)
      rw [mem_sphere_zero_iff_norm.mp s.2, one_pow, Fin.sum_univ_three] at h
      simpa [Real.norm_eq_abs, sq_abs] using h.symm
    obtain ⟨θ₀, hx1, hx2⟩ := exists_polar_two ((s : Vec 3) 1) ((s : Vec 3) 2)
    have hq_eq : Real.sqrt (((s : Vec 3) 1) ^ 2 + ((s : Vec 3) 2) ^ 2) =
        Real.sqrt (1 - ((s : Vec 3) 0) ^ 2) := by congr 1; linarith
    rw [hq_eq] at hx1 hx2
    let mkCyl (x₀ φ : ℝ) (hx : x₀ ^ 2 = ((s : Vec 3) 0) ^ 2) : Spin 3 :=
      ⟨(EuclideanSpace.equiv (Fin 3) ℝ).symm
        (fun i => if i.val = 0 then x₀
                  else if i.val = 1 then Real.sqrt (1 - ((s : Vec 3) 0) ^ 2) * Real.cos φ
                  else Real.sqrt (1 - ((s : Vec 3) 0) ^ 2) * Real.sin φ), by
        rw [mem_sphere_zero_iff_norm]
        have hsq : ‖(EuclideanSpace.equiv (Fin 3) ℝ).symm
            (fun i : Fin 3 => if i.val = 0 then x₀
                              else if i.val = 1 then Real.sqrt (1 - ((s : Vec 3) 0) ^ 2) * Real.cos φ
                              else Real.sqrt (1 - ((s : Vec 3) 0) ^ 2) * Real.sin φ)‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          simp only [Real.norm_eq_abs, sq_abs]
          change x₀ ^ 2 + (Real.sqrt (1 - ((s : Vec 3) 0) ^ 2) * Real.cos φ) ^ 2 +
            (Real.sqrt (1 - ((s : Vec 3) 0) ^ 2) * Real.sin φ) ^ 2 = 1
          have h01 : 0 ≤ 1 - ((s : Vec 3) 0) ^ 2 := by
            linarith [sq_nonneg ((s : Vec 3) 1), sq_nonneg ((s : Vec 3) 2)]
          rw [mul_pow, mul_pow, Real.sq_sqrt h01, hx]
          calc ((s : Vec 3) 0) ^ 2 + (1 - ((s : Vec 3) 0) ^ 2) * Real.cos φ ^ 2 +
                (1 - ((s : Vec 3) 0) ^ 2) * Real.sin φ ^ 2
              = ((s : Vec 3) 0) ^ 2 + (1 - ((s : Vec 3) 0) ^ 2) * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
            _ = 1 := by rw [Real.cos_sq_add_sin_sq]; ring
        nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin 3) ℝ).symm
          (fun i : Fin 3 => if i.val = 0 then x₀
                            else if i.val = 1 then Real.sqrt (1 - ((s : Vec 3) 0) ^ 2) * Real.cos φ
                            else Real.sqrt (1 - ((s : Vec 3) 0) ^ 2) * Real.sin φ))]⟩
    have hshift_eq : ∀ (x₀ : ℝ) (hx : x₀ ^ 2 = ((s : Vec 3) 0) ^ 2),
        ∫ φ, g (mkCyl x₀ (φ + θ₀) hx) ∂circleAngleLaw =
          ∫ φ, g (mkCyl x₀ φ hx) ∂circleAngleLaw := by
      intro x₀ hx
      have hcont_c : Continuous (fun φ : ℝ => g (mkCyl x₀ φ hx)) := by
        refine g.continuous.comp (Continuous.subtype_mk ?_ _)
        refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
        by_cases hi0 : i.val = 0
        · simp only [hi0, ↓reduceIte]; exact continuous_const
        · by_cases hi1 : i.val = 1
          · simp only [hi1, ↓reduceIte]; exact continuous_const.mul Real.continuous_cos
          · simp only [hi0, hi1, ↓reduceIte]; exact continuous_const.mul Real.continuous_sin
      have hper_c : Function.Periodic (fun φ : ℝ => g (mkCyl x₀ φ hx)) (2 * Real.pi) := by
        intro φ
        refine congrArg g (Subtype.ext ?_)
        ext i; fin_cases i
        · rfl
        · change Real.sqrt _ * Real.cos (φ + 2 * Real.pi) = Real.sqrt _ * Real.cos φ
          rw [Real.cos_add_two_pi]
        · change Real.sqrt _ * Real.sin (φ + 2 * Real.pi) = Real.sqrt _ * Real.sin φ
          rw [Real.sin_add_two_pi]
      exact integral_circleAngleLaw_add_right hcont_c hper_c θ₀
    have hrot_eq : ∀ (b : Bool) (φ : ℝ),
        rotateSpin (rot3Iso b φ) s =
          mkCyl (isingSpin b * (s : Vec 3) 0) (φ + θ₀)
            (by rw [mul_pow, isingSpin_sq, one_mul]) := by
      intro b φ
      apply Subtype.ext; ext i; fin_cases i
      · rfl
      · change (s : Vec 3) 1 * Real.cos φ - (s : Vec 3) 2 * Real.sin φ =
          Real.sqrt (1 - ((s : Vec 3) 0) ^ 2) * Real.cos (φ + θ₀)
        rw [hx1, hx2, Real.cos_add]; ring
      · change (s : Vec 3) 1 * Real.sin φ + (s : Vec 3) 2 * Real.cos φ =
          Real.sqrt (1 - ((s : Vec 3) 0) ^ 2) * Real.sin (φ + θ₀)
        rw [hx1, hx2, Real.sin_add]; ring
    have hmk_eq : ∀ (b : Bool) (φ : ℝ),
        mkSpin3 (ampProj 3 s) b φ =
          mkCyl (isingSpin b * |(s : Vec 3) 0|) φ
            (by rw [mul_pow, isingSpin_sq, one_mul, sq_abs]) := by
      intro b φ
      apply Subtype.ext; ext i; fin_cases i
      · rfl
      · change Real.sqrt (1 - |(s : Vec 3) 0| ^ 2) * Real.cos φ =
          Real.sqrt (1 - ((s : Vec 3) 0) ^ 2) * Real.cos φ
        rw [sq_abs]
      · change Real.sqrt (1 - |(s : Vec 3) 0| ^ 2) * Real.sin φ =
          Real.sqrt (1 - ((s : Vec 3) 0) ^ 2) * Real.sin φ
        rw [sq_abs]
    simp_rw [hrot_eq, hshift_eq, hmk_eq]
    by_cases hs0 : 0 ≤ (s : Vec 3) 0
    · simp only [abs_of_nonneg hs0]
    · have hneg : |(s : Vec 3) 0| = -(s : Vec 3) 0 := abs_of_neg (not_le.mp hs0)
      have h1 : isingSpin true * |(s : Vec 3) 0| = isingSpin false * (s : Vec 3) 0 := by
        rw [hneg]; simp [isingSpin]
      have h2 : isingSpin false * |(s : Vec 3) 0| = isingSpin true * (s : Vec 3) 0 := by
        rw [hneg]; simp [isingSpin]
      have heq1 :
          (∫ φ, g (mkCyl (isingSpin true * |(s : Vec 3) 0|) φ
            (by rw [mul_pow, isingSpin_sq, one_mul, sq_abs])) ∂circleAngleLaw) =
          (∫ φ, g (mkCyl (isingSpin false * (s : Vec 3) 0) φ
            (by rw [mul_pow, isingSpin_sq, one_mul])) ∂circleAngleLaw) := by
        congr 1; funext φ; refine congrArg g (Subtype.ext ?_); ext i; fin_cases i <;> simp [h1]
      have heq2 :
          (∫ φ, g (mkCyl (isingSpin false * |(s : Vec 3) 0|) φ
            (by rw [mul_pow, isingSpin_sq, one_mul, sq_abs])) ∂circleAngleLaw) =
          (∫ φ, g (mkCyl (isingSpin true * (s : Vec 3) 0) φ
            (by rw [mul_pow, isingSpin_sq, one_mul])) ∂circleAngleLaw) := by
        congr 1; funext φ; refine congrArg g (Subtype.ext ?_); ext i; fin_cases i <;> simp [h2]
      rw [heq1, heq2, add_comm]
  simp_rw [hpt]
  rw [integral_const_mul]
  have hint_rot_s : ∀ b : Bool,
      Integrable (fun s : Spin 3 => ∫ φ, g (rotateSpin (rot3Iso b φ) s) ∂circleAngleLaw)
        (uniformSpin 3) := by
    intro b
    have hint_prod : Integrable (fun p : Spin 3 × ℝ => g (rotateSpin (rot3Iso b p.2) p.1))
        ((uniformSpin 3).prod circleAngleLaw) :=
      Integrable.of_bound (g.continuous.comp (hrot_cont b)).aestronglyMeasurable ‖g‖
        (Eventually.of_forall fun p => g.norm_coe_le_norm _)
    exact hint_prod.integral_prod_left
  rw [integral_add (hint_rot_s true) (hint_rot_s false)]
  have hterm_b : ∀ b : Bool,
      ∫ s, (∫ φ, g (rotateSpin (rot3Iso b φ) s) ∂circleAngleLaw) ∂(uniformSpin 3) =
        ∫ s, g s ∂(uniformSpin 3) := by
    intro b
    have hint_prod : Integrable (fun p : Spin 3 × ℝ => g (rotateSpin (rot3Iso b p.2) p.1))
        ((uniformSpin 3).prod circleAngleLaw) :=
      Integrable.of_bound (g.continuous.comp (hrot_cont b)).aestronglyMeasurable ‖g‖
        (Eventually.of_forall fun p => g.norm_coe_le_norm _)
    rw [← integral_prod _ hint_prod, integral_prod_symm _ hint_prod]
    have hφ_eq : ∀ φ : ℝ,
        ∫ s, g (rotateSpin (rot3Iso b φ) s) ∂(uniformSpin 3) = ∫ s, g s ∂(uniformSpin 3) := by
      intro φ
      have hm := integral_map (μ := uniformSpin 3) (φ := rotateSpin (rot3Iso b φ))
        (measurable_rotateSpin _).aemeasurable (f := g) g.continuous.aestronglyMeasurable
      rw [uniformSpin_map_rotateSpin] at hm
      exact hm.symm
    simp_rw [hφ_eq, integral_const, probReal_univ, one_smul]
  rw [hterm_b true, hterm_b false]
  ring

private lemma prod_map_right_fk {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {g : β → γ} (hg : Measurable g) :
    μ.prod (ν.map g) = (μ.prod ν).map (Prod.map id g) := by
  have : IsProbabilityMeasure (ν.map g) := isProb_map_far hg
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [Measure.map_apply (measurable_id.prodMap hg) (hs.prod ht)]
  have hpre : Prod.map id g ⁻¹' (s ×ˢ t) = s ×ˢ (g ⁻¹' t) := by ext ⟨a, b⟩; simp
  rw [hpre, Measure.prod_prod, Measure.map_apply hg ht]

private lemma refMeasure_two_eq_map {d : ℕ} (Λ : Finset (Site d)) :
    refMeasure Λ 2 =
      ((ampPriorPi Λ 2).prod ((uniformBoolPi Λ).prod (uniformBoolPi Λ))).map
        (fun p (x : Λ) => mkSpin2 (p.1 x) (p.2.1 x) (p.2.2 x)) := by
  let e1 := MeasurableEquiv.arrowProdEquivProdArrow I01 (Bool × Bool) Λ
  let e2 := MeasurableEquiv.arrowProdEquivProdArrow Bool Bool Λ
  let F2 : (Λ → I01 × (Bool × Bool)) → (Λ → Spin 2) :=
    fun f (x : Λ) => mkSpin2 (f x).1 (f x).2.1 (f x).2.2
  have hF2m : Measurable F2 :=
    measurable_pi_iff.mpr fun x => continuous_mkSpin2.measurable.comp (measurable_pi_apply x)
  have hmp1 := measurePreserving_arrowProdEquivProdArrow I01 (Bool × Bool) Λ
    (fun _ => ampPrior 2) (fun _ => uniformBool.prod uniformBool)
  have hmp2 := measurePreserving_arrowProdEquivProdArrow Bool Bool Λ
    (fun _ => uniformBool) (fun _ => uniformBool)
  have hpi : refMeasure Λ 2 =
      (Measure.pi fun _ : Λ => (ampPrior 2).prod (uniformBool.prod uniformBool)).map F2 := by
    unfold refMeasure F2
    conv_lhs => simp only [uniformSpin_two_eq_map]
    exact (Measure.pi_map_pi (fun _ => continuous_mkSpin2.measurable.aemeasurable)).symm
  rw [hpi, ← hmp1.symm.map_eq, ← hmp2.symm.map_eq]
  have hprod_map :
      (Measure.pi fun _ : Λ => ampPrior 2).prod
        (((Measure.pi fun _ : Λ => uniformBool).prod
          (Measure.pi fun _ : Λ => uniformBool)).map e2.symm) =
      ((ampPriorPi Λ 2).prod ((uniformBoolPi Λ).prod (uniformBoolPi Λ))).map
        (Prod.map id e2.symm) :=
    prod_map_right_fk (ampPriorPi Λ 2) ((uniformBoolPi Λ).prod (uniformBoolPi Λ)) e2.symm.measurable
  rw [hprod_map,
    Measure.map_map hF2m e1.symm.measurable,
    Measure.map_map (hF2m.comp e1.symm.measurable) (measurable_id.prodMap e2.symm.measurable)]
  rfl

private lemma refMeasure_three_eq_map {d : ℕ} (Λ : Finset (Site d)) :
    refMeasure Λ 3 =
      ((ampPriorPi Λ 3).prod ((uniformBoolPi Λ).prod (angleProdMeasure Λ))).map
        (fun p (x : Λ) => mkSpin3 (p.1 x) (p.2.1 x) (p.2.2 x)) := by
  let e1 := MeasurableEquiv.arrowProdEquivProdArrow I01 (Bool × ℝ) Λ
  let e2 := MeasurableEquiv.arrowProdEquivProdArrow Bool ℝ Λ
  let F3 : (Λ → I01 × (Bool × ℝ)) → (Λ → Spin 3) :=
    fun f (x : Λ) => mkSpin3 (f x).1 (f x).2.1 (f x).2.2
  have hF3m : Measurable F3 :=
    measurable_pi_iff.mpr fun x => continuous_mkSpin3.measurable.comp (measurable_pi_apply x)
  have hmp1 := measurePreserving_arrowProdEquivProdArrow I01 (Bool × ℝ) Λ
    (fun _ => ampPrior 3) (fun _ => uniformBool.prod circleAngleLaw)
  have hmp2 := measurePreserving_arrowProdEquivProdArrow Bool ℝ Λ
    (fun _ => uniformBool) (fun _ => circleAngleLaw)
  have hpi : refMeasure Λ 3 =
      (Measure.pi fun _ : Λ => (ampPrior 3).prod (uniformBool.prod circleAngleLaw)).map F3 := by
    unfold refMeasure F3
    conv_lhs => simp only [uniformSpin_three_eq_map]
    exact (Measure.pi_map_pi (fun _ => continuous_mkSpin3.measurable.aemeasurable)).symm
  rw [hpi, ← hmp1.symm.map_eq, ← hmp2.symm.map_eq]
  have hprod_map :
      (Measure.pi fun _ : Λ => ampPrior 3).prod
        (((Measure.pi fun _ : Λ => uniformBool).prod
          (Measure.pi fun _ : Λ => circleAngleLaw)).map e2.symm) =
      ((ampPriorPi Λ 3).prod ((uniformBoolPi Λ).prod (angleProdMeasure Λ))).map
        (Prod.map id e2.symm) :=
    prod_map_right_fk (ampPriorPi Λ 3) ((uniformBoolPi Λ).prod (angleProdMeasure Λ)) e2.symm.measurable
  rw [hprod_map,
    Measure.map_map hF3m e1.symm.measurable,
    Measure.map_map (hF3m.comp e1.symm.measurable) (measurable_id.prodMap e2.symm.measurable)]
  rfl

/-! ### Concrete `PinnedModel` Instances for `n = 2` and `n = 3` -/

private def clampI01 (t : ℝ) : I01 := ⟨idClamp t, idClamp_mem_Icc t⟩

@[simp] private lemma clampI01_coe (r : I01) : clampI01 (r : ℝ) = r :=
  Subtype.ext (idClamp_eq_of_mem r.2.1 r.2.2)

private lemma clampI01_val_of_mem {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (clampI01 t : ℝ) = t := idClamp_eq_of_mem h0 h1

private lemma uniformBool_map_xor (b₀ : Bool) :
    uniformBool.map (fun c => xor b₀ c) = uniformBool := by
  have hm : Measurable (fun c : Bool => xor b₀ c) := continuous_of_discreteTopology.measurable
  ext s hs
  rw [Measure.map_apply hm hs,
    ← setLIntegral_one, ← lintegral_indicator (hm hs), lintegral_uniformBool,
    ← setLIntegral_one, ← lintegral_indicator hs, lintegral_uniformBool]
  cases b₀ <;> simp [Set.indicator, add_comm]

private lemma uniformBoolPi_map_xor {V : Type*} [Fintype V] (b : V → Bool) :
    (uniformBoolPi V).map (fun σ x => xor (b x) (σ x)) = uniformBoolPi V := by
  unfold uniformBoolPi
  have h1 := Measure.pi_map_pi (μ := fun _ : V => uniformBool)
    (f := fun x : V => fun c : Bool => xor (b x) c)
    (fun _ => continuous_of_discreteTopology.measurable.aemeasurable)
  simpa only [uniformBool_map_xor] using h1

private lemma isingSpin_xor (b c : Bool) :
    isingSpin (xor b c) = xorSpin b * isingSpin c := by
  cases b <;> cases c <;> norm_num [isingSpin, xorSpin]

private lemma measurable_xor_pi {V : Type*} (b : V → Bool) :
    Measurable (fun σ : V → Bool => fun x : V => xor (b x) (σ x)) :=
  measurable_pi_iff.mpr fun x => by
    have hm : Measurable (fun c : Bool => xor (b x) c) :=
      continuous_of_discreteTopology.measurable
    exact hm.comp (measurable_pi_apply x)

private lemma integral_uniformBoolPi_fk {V : Type*} [Fintype V] [DecidableEq V]
    (f : (V → Bool) → ℝ) :
    ∫ σ : V → Bool, f σ ∂(uniformBoolPi V) =
      ((2 : ℝ) ^ Fintype.card V)⁻¹ * ∑ σ : V → Bool, f σ := by
  rw [integral_uniformBoolPi]
  congr 1
  exact Finset.sum_congr (by congr 1; exact Subsingleton.elim _ _) (fun _ _ => rfl)

private abbrev pinnedModel2 (d : ℕ) (D : Finset (Site d)) : PinnedModel d 2 D where
  Aux := (D → Bool) × (D → Bool)
  instMeas := inferInstance
  auxMeas := (uniformBoolPi D).prod (uniformBoolPi D)
  instProb := inferInstance
  mkSpin := fun r a x => mkSpin2 (clampI01 (r x)) (a.1 x) (a.2 x)
  meas_mkSpin_at := fun _ =>
    (continuous_pi fun x => continuous_mkSpin2.comp
      (continuous_const.prodMk (((continuous_apply x).comp continuous_fst).prodMk
        ((continuous_apply x).comp continuous_snd)))).measurable
  amp_mkSpin := fun r a x => by
    rw [spinDot_e0Spin]
    change |isingSpin (a.1 x) * idClamp (r x)| = idClamp (r x)
    rw [abs_mul, show |isingSpin (a.1 x)| = 1 by cases a.1 x <;> norm_num [isingSpin],
      one_mul, abs_of_nonneg (idClamp_mem_Icc (r x)).1]
  flipAux := fun b a => (fun x => xor (b x) (a.1 x), a.2)
  meas_flipAux := fun b =>
    ((measurable_xor_pi b).comp measurable_fst).prodMk measurable_snd
  map_flipAux := fun b => by
    have h1 := map_prod_map_eq (uniformBoolPi D) (uniformBoolPi D)
      (measurable_xor_pi b) measurable_id
    change ((uniformBoolPi D).prod (uniformBoolPi D)).map
      (Prod.map (fun σ x => xor (b x) (σ x)) id) = _
    rw [← h1, uniformBoolPi_map_xor b, Measure.map_id]
  mkSpin_flipAux := fun b r a x => by
    apply Subtype.ext; ext k; rw [flipSpinBool_apply]; fin_cases k
    · change isingSpin (xor (b x) (a.1 x)) * idClamp (r x) =
        xorSpin (b x) * (isingSpin (a.1 x) * idClamp (r x))
      rw [isingSpin_xor, mul_assoc]
    · rfl

private abbrev pinnedModel3 (d : ℕ) (D : Finset (Site d)) : PinnedModel d 3 D where
  Aux := (D → Bool) × (D → ℝ)
  instMeas := inferInstance
  auxMeas := (uniformBoolPi D).prod (angleProdMeasure D)
  instProb := inferInstance
  mkSpin := fun r a x => mkSpin3 (clampI01 (r x)) (a.1 x) (a.2 x)
  meas_mkSpin_at := fun _ =>
    (continuous_pi fun x => continuous_mkSpin3.comp
      (continuous_const.prodMk (((continuous_apply x).comp continuous_fst).prodMk
        ((continuous_apply x).comp continuous_snd)))).measurable
  amp_mkSpin := fun r a x => by
    rw [spinDot_e0Spin]
    change |isingSpin (a.1 x) * idClamp (r x)| = idClamp (r x)
    rw [abs_mul, show |isingSpin (a.1 x)| = 1 by cases a.1 x <;> norm_num [isingSpin],
      one_mul, abs_of_nonneg (idClamp_mem_Icc (r x)).1]
  flipAux := fun b a => (fun x => xor (b x) (a.1 x), a.2)
  meas_flipAux := fun b =>
    ((measurable_xor_pi b).comp measurable_fst).prodMk measurable_snd
  map_flipAux := fun b => by
    have h1 := map_prod_map_eq (uniformBoolPi D) (angleProdMeasure D)
      (measurable_xor_pi b) measurable_id
    change ((uniformBoolPi D).prod (angleProdMeasure D)).map
      (Prod.map (fun σ x => xor (b x) (σ x)) id) = _
    rw [← h1, uniformBoolPi_map_xor b, Measure.map_id]
  mkSpin_flipAux := fun b r a x => by
    apply Subtype.ext; ext k; rw [flipSpinBool_apply]; fin_cases k
    · change isingSpin (xor (b x) (a.1 x)) * idClamp (r x) =
        xorSpin (b x) * (isingSpin (a.1 x) * idClamp (r x))
      rw [isingSpin_xor, mul_assoc]
    · rfl
    · rfl

/-! ### Boundary Field Vectors, Interior Spin Energy Split, and `q`-Test Representations -/

private lemma inner_stdSpin {n : ℕ} (a : Fin n) (w : Vec n) :
    inner ℝ ((stdSpin a : Spin n) : Vec n) w = w a := by
  unfold stdSpin
  rw [PiLp.inner_apply, Finset.sum_eq_single a]
  · simp
  · intro i _ hia; simp [hia]
  · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma nnNeighbors_symm {d : ℕ} (x y : Site d) :
    y ∈ nnNeighbors x ↔ x ∈ nnNeighbors y := by
  rw [mem_nnNeighbors_iff_stepNeighbor, mem_nnNeighbors_iff_stepNeighbor]
  exact ⟨StepNeighbor.symm, StepNeighbor.symm⟩

private def bdryFieldVec {d n : ℕ} (β : ℝ) (Λ : Finset (Site d)) (b : Config d n) (x : Λ) : Vec n :=
  β • ∑ j ∈ nnNeighbors x.1 \ Λ, (b j : Vec n)

private def extDeg {d : ℕ} (Λ : Finset (Site d)) (x : Λ) : ℝ :=
  ((nnNeighbors x.1 \ Λ).card : ℝ)

private lemma extDeg_nonneg {d : ℕ} (Λ : Finset (Site d)) (x : Λ) : 0 ≤ extDeg Λ x :=
  Nat.cast_nonneg _

private def interiorEnergyVec {d n : ℕ} (β : ℝ) (Λ : Finset (Site d))
    (B : Λ → Vec n) (σ : Λ → Spin n) : ℝ :=
  (β * ∑ e ∈ internalEdgesSub Λ,
    Sym2.lift ⟨fun u v : Λ => spinDot (σ u) (σ v), fun _ _ => spinDot_symm _ _⟩ e) +
  ∑ x : Λ, inner ℝ (σ x : Vec n) (B x)

private lemma continuous_interiorEnergyVec {d n : ℕ} (β : ℝ) (Λ : Finset (Site d)) (B : Λ → Vec n) :
    Continuous (interiorEnergyVec β Λ B) := by
  unfold interiorEnergyVec
  refine (continuous_const.mul (continuous_finsetSum _ fun e _ => ?_)).add
    (continuous_finsetSum _ fun x _ => ?_)
  · refine Sym2.ind (fun u v => ?_) e
    have hu : Continuous (fun σ : Λ → Spin n => σ u) := continuous_apply u
    have hv : Continuous (fun σ : Λ → Spin n => σ v) := continuous_apply v
    exact continuous_spinDot.comp (hu.prodMk hv)
  · exact Continuous.inner (continuous_subtype_val.comp (continuous_apply x)) continuous_const

private lemma edgeEnergy_glue_split {d n : ℕ} (β : ℝ) (Λ : Finset (Site d))
    (b : Config d n) (σ : Λ → Spin n) :
    edgeEnergy β Λ (glue Λ σ b) = interiorEnergyVec β Λ (bdryFieldVec β Λ b) σ := by
  let term : Config d n → Sym2 (Site d) → ℝ := fun ω e =>
    Sym2.lift ⟨fun x y => spinDot (ω x) (ω y), fun _ _ => spinDot_symm _ _⟩ e
  unfold edgeEnergy interiorEnergyVec
  rw [← Finset.sum_filter_add_sum_filter_not (touchingEdges Λ) (fun e => ∀ v ∈ e, v ∈ Λ),
    mul_add]
  change β * (∑ e ∈ internalEdges Λ, term (glue Λ σ b) e) +
      β * (∑ e ∈ boundaryEdges Λ, term (glue Λ σ b) e) = _
  refine congrArg₂ (· + ·) ?_ ?_
  · congr 1
    symm
    refine Finset.sum_bij (fun (e : Sym2 Λ) _ => Sym2.map Subtype.val e) ?_ ?_ ?_ ?_
    · intro e he
      unfold internalEdgesSub at he
      rcases Finset.mem_image.mp he with ⟨⟨u, v⟩, hp, rfl⟩
      simpa using (Finset.mem_filter.mp hp).2
    · intro e₁ _ e₂ _ h
      exact Sym2.map.injective Subtype.val_injective h
    · intro e he
      refine Sym2.ind (fun x y => ?_) e he
      intro hxy
      have hall := (Finset.mem_filter.mp hxy).2
      have hx : x ∈ Λ := hall x (Sym2.mem_mk_left x y)
      have hy : y ∈ Λ := hall y (Sym2.mem_mk_right x y)
      refine ⟨s(⟨x, hx⟩, ⟨y, hy⟩), ?_, by simp⟩
      unfold internalEdgesSub
      refine Finset.mem_image.mpr ⟨(⟨x, hx⟩, ⟨y, hy⟩), ?_, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩, hxy⟩
    · intro e _
      refine Sym2.ind (fun u v => ?_) e
      simp [term, glue, u.2, v.2]
  · have hbij : (∑ e ∈ boundaryEdges Λ, term (glue Λ σ b) e) =
        ∑ ij ∈ Λ.sigma (fun i => nnNeighbors i \ Λ),
          spinDot (glue Λ σ b ij.1) (b ij.2) := by
      symm
      refine Finset.sum_bij (fun ij _ => s(ij.1, ij.2)) ?_ ?_ ?_ ?_
      · intro ij hij
        rcases Finset.mem_sigma.mp hij with ⟨hi, hj⟩
        rcases Finset.mem_sdiff.mp hj with ⟨hjn, hjnotΛ⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
          ⟨ij.1, hi, Finset.mem_image.mpr ⟨ij.2, hjn, rfl⟩⟩, ?_⟩
        intro hall
        exact hjnotΛ (hall ij.2 (Sym2.mem_mk_right _ _))
      · intro ij₁ hij₁ ij₂ hij₂ heq
        rcases Finset.mem_sigma.mp hij₁ with ⟨hi₁, _⟩
        rcases Finset.mem_sigma.mp hij₂ with ⟨_, hj₂⟩
        have hj₂not : ij₂.2 ∉ Λ := (Finset.mem_sdiff.mp hj₂).2
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact Sigma.ext h1 (heq_of_eq h2)
        · exfalso; exact hj₂not (h1 ▸ hi₁)
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨het, hnotall⟩
        rcases Finset.mem_biUnion.mp het with ⟨i, hi, himg⟩
        rcases Finset.mem_image.mp himg with ⟨j, hjn, rfl⟩
        have hjnot : j ∉ Λ := by
          intro hjΛ
          apply hnotall
          intro v hv
          rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
        exact ⟨⟨i, j⟩, Finset.mem_sigma.mpr ⟨hi, Finset.mem_sdiff.mpr ⟨hjn, hjnot⟩⟩, rfl⟩
      · intro ij hij
        rcases Finset.mem_sigma.mp hij with ⟨hi, hj⟩
        have hjnot : ij.2 ∉ Λ := (Finset.mem_sdiff.mp hj).2
        simp [term, glue, hi, hjnot]
    rw [hbij, Finset.sum_sigma, Finset.mul_sum, ← Finset.sum_attach Λ]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold bdryFieldVec
    rw [inner_smul_right, inner_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [glue, x.2, spinDot]

private lemma tilted_refMeasure_integral_eq {d n : ℕ} [NeZero n] (Λ : Finset (Site d))
    (E g : (Λ → Spin n) → ℝ) (hE : Continuous E) (_hg : Continuous g) :
    ∫ σ, g σ ∂((refMeasure Λ n).tilted E) =
      (∫ σ, Real.exp (E σ) * g σ ∂(refMeasure Λ n)) /
        (∫ σ, Real.exp (E σ) ∂(refMeasure Λ n)) := by
  rw [Measure.tilted, integral_withDensity_eq_integral_toReal_smul]
  · have hnn : ∀ σ : Λ → Spin n,
        0 ≤ Real.exp (E σ) / ∫ σ' : Λ → Spin n, Real.exp (E σ') ∂(refMeasure Λ n) :=
      fun _ => div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (Real.exp_pos _).le)
    simp_rw [fun σ => ENNReal.toReal_ofReal (hnn σ), smul_eq_mul,
      div_mul_eq_mul_div, integral_div]
  · exact ((Real.continuous_exp.comp hE).measurable.div_const _).ennreal_ofReal
  · exact Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

private lemma zeroFieldGibbsKernel_restrict_integral_eq {d n : ℕ} [NeZero n] (β : ℝ)
    {D Λ : Finset (Site d)} (hDΛ : D ⊆ Λ) (b : Config d n)
    (g : (D → Spin n) → ℝ) (hg : Continuous g) :
    ∫ ω, g (D.restrict ω) ∂zeroFieldGibbsKernel β Λ b =
      (∫ σ : Λ → Spin n,
        Real.exp (interiorEnergyVec β Λ (bdryFieldVec β Λ b) σ) *
          g (fun x : D => σ ⟨x.1, hDΛ x.2⟩) ∂(refMeasure Λ n)) /
      (∫ σ : Λ → Spin n,
        Real.exp (interiorEnergyVec β Λ (bdryFieldVec β Λ b) σ) ∂(refMeasure Λ n)) := by
  have hcont_f : Continuous (fun ω : Config d n => g (D.restrict ω)) :=
    hg.comp (continuous_pi fun x => continuous_apply x.1)
  unfold zeroFieldGibbsKernel zeroFieldGibbsInterior
  rw [integral_map (continuous_glue Λ b).measurable.aemeasurable hcont_f.aestronglyMeasurable,
    tilted_refMeasure_integral_eq Λ _ (fun σ => g (D.restrict (glue Λ σ b)))
      (continuous_edgeEnergy_glue β Λ b) (hcont_f.comp (continuous_glue Λ b))]
  have hrest : ∀ σ : Λ → Spin n,
      D.restrict (glue Λ σ b) = fun x : D => σ ⟨x.1, hDΛ x.2⟩ := fun σ => by
    ext x; simp [Finset.restrict, glue, hDΛ x.2]
  simp_rw [edgeEnergy_glue_split, hrest]

private lemma bdryFieldVec_apply {d n : ℕ} (β : ℝ) (Λ : Finset (Site d))
    (b : Config d n) (x : Λ) (a : Fin n) :
    bdryFieldVec β Λ b x a = β * ∑ j ∈ nnNeighbors x.1 \ Λ, (b j : Vec n) a := by
  rw [← inner_stdSpin a]
  unfold bdryFieldVec
  rw [inner_smul_right, inner_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => inner_stdSpin a (b j : Vec n)

private lemma bdryFieldVec_meas {d n : ℕ} (β : ℝ) (Λ : Finset (Site d)) (x : Λ) (a : Fin n) :
    Measurable (fun b : Config d n => bdryFieldVec β Λ b x a) := by
  have hfn : (fun b : Config d n => bdryFieldVec β Λ b x a) =
      fun b => β * ∑ j ∈ nnNeighbors x.1 \ Λ, spinDot (stdSpin a) (b j) := by
    ext b; rw [bdryFieldVec_apply]; congr 1
    exact Finset.sum_congr rfl fun j _ => (spinDot_stdSpin a (b j)).symm
  rw [hfn]
  exact measurable_const.mul (Finset.measurable_sum _ fun j _ =>
    continuous_spinDot.measurable.comp (measurable_const.prodMk (measurable_pi_apply j)))

private lemma abs_bdryFieldVec_apply_le {d n : ℕ} (β : ℝ) (Λ : Finset (Site d))
    (b : Config d n) (x : Λ) (a : Fin n) :
    |bdryFieldVec β Λ b x a| ≤ |β| * extDeg Λ x := by
  rw [bdryFieldVec_apply, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc |∑ j ∈ nnNeighbors x.1 \ Λ, (b j : Vec n) a|
      ≤ ∑ j ∈ nnNeighbors x.1 \ Λ, |(b j : Vec n) a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ nnNeighbors x.1 \ Λ, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
        rw [← spinDot_stdSpin]; exact abs_spinDot_le_one _ _
    _ = extDeg Λ x := by simp [extDeg]

private lemma bdryFieldVec_const_stdSpin {d n : ℕ} (β : ℝ) (Λ : Finset (Site d))
    (a₁ a : Fin n) (x : Λ) :
    bdryFieldVec β Λ (fun _ => stdSpin a₁) x a =
      if a = a₁ then β * extDeg Λ x else 0 := by
  rw [bdryFieldVec_apply]
  have hcoord : ((stdSpin a₁ : Spin n) : Vec n) a = if a = a₁ then 1 else 0 := by
    unfold stdSpin; simp [PiLp.single_apply, eq_comm]
  rw [hcoord]
  by_cases ha : a = a₁ <;> simp [ha, extDeg]

private lemma norm_bdryFieldVec_le {d n : ℕ} {β : ℝ} (hβ : 0 ≤ β) (Λ : Finset (Site d))
    (b : Config d n) (x : Λ) :
    ‖bdryFieldVec β Λ b x‖ ≤ β * extDeg Λ x := by
  unfold bdryFieldVec extDeg
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hβ]
  refine mul_le_mul_of_nonneg_left ?_ hβ
  calc ‖∑ j ∈ nnNeighbors x.1 \ Λ, (b j : Vec n)‖
      ≤ ∑ j ∈ nnNeighbors x.1 \ Λ, ‖(b j : Vec n)‖ := norm_sum_le _ _
    _ = ∑ _j ∈ nnNeighbors x.1 \ Λ, (1 : ℝ) :=
        Finset.sum_congr rfl fun j _ => mem_sphere_zero_iff_norm.mp (b j).2
    _ = ((nnNeighbors x.1 \ Λ).card : ℝ) := by simp

private def ampWeight2 {d : ℕ} (Λ : Finset (Site d)) (β : ℝ) (b₀ b₁ : Λ → ℝ) (r : Λ → I01) : ℝ :=
  isingZ (internalEdgesSub Λ) (fun e => β * edgeValProd (coePi r) e)
      (fun x => b₀ x * coePi r x) *
    isingZ (internalEdgesSub Λ) (fun e => β * edgeValProd (fun y => qFun (coePi r y)) e)
      (fun x => b₁ x * qFun (coePi r x))

private def ampWeight3 {d : ℕ} (Λ : Finset (Site d)) (β : ℝ) (b₀ b_perp α : Λ → ℝ) (r : Λ → I01) : ℝ :=
  isingZ (internalEdgesSub Λ) (fun e => β * edgeValProd (coePi r) e)
      (fun x => b₀ x * coePi r x) *
    planarZ (internalEdgesSub Λ) (fun e => β * edgeValProd (fun y => qFun (coePi r y)) e)
      (fun x => b_perp x * qFun (coePi r x)) α

private lemma ampWeight2_aligned_eq {d : ℕ} (Λ : Finset (Site d)) (β : ℝ) (c : Λ → ℝ) (r : Λ → I01) :
    ampWeight2 Λ β 0 c r = Real.exp (alignedRefLogZ2 (internalEdgesSub Λ) β c (coePi r)) := by
  unfold ampWeight2 alignedRefLogZ2
  simp only [Pi.zero_apply, zero_mul]
  have h0 : (fun _ : Λ => (0 : ℝ)) = 0 := rfl
  rw [h0, Real.exp_add, Real.exp_log (isingZ_pos _ _ _), Real.exp_log (isingZ_pos _ _ _)]

private lemma ampWeight3_aligned_eq {d : ℕ} (Λ : Finset (Site d)) (β : ℝ) (c : Λ → ℝ) (r : Λ → I01) :
    ampWeight3 Λ β 0 c 0 r = Real.exp (alignedRefLogZ3 (internalEdgesSub Λ) β c (coePi r)) := by
  unfold ampWeight3 alignedRefLogZ3
  simp only [Pi.zero_apply, zero_mul]
  have h0 : (fun _ : Λ => (0 : ℝ)) = 0 := rfl
  rw [h0, Real.exp_add, Real.exp_log (isingZ_pos _ _ _), Real.exp_log (planarZ_full_pos _ _ _ _)]

private lemma interiorEnergyVec_mkSpin2_eq {d : ℕ} (β : ℝ) (Λ : Finset (Site d))
    (B : Λ → Vec 2) (r : Λ → I01) (σ₁ σ₂ : Λ → Bool) :
    interiorEnergyVec β Λ B (fun x => mkSpin2 (r x) (σ₁ x) (σ₂ x)) =
      isingEnergy (internalEdgesSub Λ) (fun e => β * edgeValProd (coePi r) e)
        (fun x => B x 0 * coePi r x) σ₁ +
      isingEnergy (internalEdgesSub Λ) (fun e => β * edgeValProd (fun y => qFun (coePi r y)) e)
        (fun x => B x 1 * qFun (coePi r x)) σ₂ := by
  unfold interiorEnergyVec isingEnergy
  have hedge : β * (∑ e ∈ internalEdgesSub Λ,
      Sym2.lift ⟨fun u v : Λ => spinDot (mkSpin2 (r u) (σ₁ u) (σ₂ u)) (mkSpin2 (r v) (σ₁ v) (σ₂ v)),
        fun _ _ => spinDot_symm _ _⟩ e) =
      (∑ e ∈ internalEdgesSub Λ, (β * edgeValProd (coePi r) e) * edgeSpin σ₁ e) +
      (∑ e ∈ internalEdgesSub Λ,
        (β * edgeValProd (fun y => qFun (coePi r y)) e) * edgeSpin σ₂ e) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    refine Sym2.ind (fun u v => ?_) e
    simp only [Sym2.lift_mk, spinDot_two, edgeValProd, edgeSpin_mk]
    change β * ((isingSpin (σ₁ u) * coePi r u) * (isingSpin (σ₁ v) * coePi r v) +
        (isingSpin (σ₂ u) * qFun (coePi r u)) * (isingSpin (σ₂ v) * qFun (coePi r v))) =
      (β * (coePi r u * coePi r v)) * (isingSpin (σ₁ u) * isingSpin (σ₁ v)) +
      (β * (qFun (coePi r u) * qFun (coePi r v))) * (isingSpin (σ₂ u) * isingSpin (σ₂ v))
    ring
  have hsite : (∑ x : Λ, inner ℝ (mkSpin2 (r x) (σ₁ x) (σ₂ x) : Vec 2) (B x)) =
      (∑ x : Λ, (B x 0 * coePi r x) * isingSpin (σ₁ x)) +
      (∑ x : Λ, (B x 1 * qFun (coePi r x)) * isingSpin (σ₂ x)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    change inner ℝ (isingSpin (σ₁ x) * coePi r x) (B x 0) +
        inner ℝ (isingSpin (σ₂ x) * qFun (coePi r x)) (B x 1) =
      (B x 0 * coePi r x) * isingSpin (σ₁ x) +
      (B x 1 * qFun (coePi r x)) * isingSpin (σ₂ x)
    simp only [real_inner_eq_mul]; ring
  rw [hedge, hsite]; ring

private lemma interiorEnergyVec_mkSpin3_raw {d : ℕ} (β : ℝ) (Λ : Finset (Site d))
    (B : Λ → Vec 3) (r : Λ → I01) (σ₁ : Λ → Bool) (θ : Λ → ℝ) :
    interiorEnergyVec β Λ B (fun x => mkSpin3 (r x) (σ₁ x) (θ x)) =
      isingEnergy (internalEdgesSub Λ) (fun e => β * edgeValProd (coePi r) e)
        (fun x => B x 0 * coePi r x) σ₁ +
      ((∑ e ∈ internalEdgesSub Λ,
          (β * edgeValProd (fun y => qFun (coePi r y)) e) * edgeCos θ e) +
        ∑ x : Λ, qFun (coePi r x) *
          (B x 1 * Real.cos (θ x) + B x 2 * Real.sin (θ x))) := by
  unfold interiorEnergyVec isingEnergy
  have hedge : β * (∑ e ∈ internalEdgesSub Λ,
      Sym2.lift ⟨fun u v : Λ => spinDot (mkSpin3 (r u) (σ₁ u) (θ u)) (mkSpin3 (r v) (σ₁ v) (θ v)),
        fun _ _ => spinDot_symm _ _⟩ e) =
      (∑ e ∈ internalEdgesSub Λ, (β * edgeValProd (coePi r) e) * edgeSpin σ₁ e) +
      (∑ e ∈ internalEdgesSub Λ,
        (β * edgeValProd (fun y => qFun (coePi r y)) e) * edgeCos θ e) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    refine Sym2.ind (fun u v => ?_) e
    simp only [Sym2.lift_mk, spinDot_three, edgeValProd, edgeSpin_mk, edgeCos]
    change β * ((isingSpin (σ₁ u) * coePi r u) * (isingSpin (σ₁ v) * coePi r v) +
        (qFun (coePi r u) * Real.cos (θ u)) * (qFun (coePi r v) * Real.cos (θ v)) +
        (qFun (coePi r u) * Real.sin (θ u)) * (qFun (coePi r v) * Real.sin (θ v))) =
      (β * (coePi r u * coePi r v)) * (isingSpin (σ₁ u) * isingSpin (σ₁ v)) +
      (β * (qFun (coePi r u) * qFun (coePi r v))) * Real.cos (θ u - θ v)
    rw [Real.cos_sub]; ring
  have hsite : (∑ x : Λ, inner ℝ (mkSpin3 (r x) (σ₁ x) (θ x) : Vec 3) (B x)) =
      (∑ x : Λ, (B x 0 * coePi r x) * isingSpin (σ₁ x)) +
      (∑ x : Λ, qFun (coePi r x) * (B x 1 * Real.cos (θ x) + B x 2 * Real.sin (θ x))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change inner ℝ (isingSpin (σ₁ x) * coePi r x) (B x 0) +
        inner ℝ (qFun (coePi r x) * Real.cos (θ x)) (B x 1) +
        inner ℝ (qFun (coePi r x) * Real.sin (θ x)) (B x 2) = _
    simp only [real_inner_eq_mul]; ring
  rw [hedge, hsite]; ring

private lemma interior_integral_two_eq {d : ℕ} (β : ℝ) (Λ : Finset (Site d))
    (B : Λ → Vec 2) (G : (Λ → ℝ) → ℝ) (hG : Continuous G) :
    ∫ σ : Λ → Spin 2, Real.exp (interiorEnergyVec β Λ B σ) *
      G (fun x : Λ => qFun ((σ x : Vec 2) 0)) ∂(refMeasure Λ 2) =
    (((2 : ℝ) ^ Fintype.card Λ)⁻¹ * ((2 : ℝ) ^ Fintype.card Λ)⁻¹) *
      ∫ r : Λ → I01, ampWeight2 Λ β (fun x => B x 0) (fun x => B x 1) r *
        G (fun x : Λ => qFun (coePi r x)) ∂(ampPriorPi Λ 2) := by
  let Phi2 : (Λ → I01) × ((Λ → Bool) × (Λ → Bool)) → (Λ → Spin 2) :=
    fun p x => mkSpin2 (p.1 x) (p.2.1 x) (p.2.2 x)
  have hPhi2_cont : Continuous Phi2 := by
    have hp1 : Continuous (fun p : (Λ → I01) × ((Λ → Bool) × (Λ → Bool)) => p.1) :=
      continuous_fst
    have hp21 : Continuous (fun p : (Λ → I01) × ((Λ → Bool) × (Λ → Bool)) => p.2.1) :=
      continuous_fst.comp continuous_snd
    have hp22 : Continuous (fun p : (Λ → I01) × ((Λ → Bool) × (Λ → Bool)) => p.2.2) :=
      continuous_snd.comp continuous_snd
    exact continuous_pi fun x => continuous_mkSpin2.comp
      (((continuous_apply x).comp hp1).prodMk
        (((continuous_apply x).comp hp21).prodMk ((continuous_apply x).comp hp22)))
  let Ψ : (Λ → Spin 2) → ℝ := fun σ =>
    Real.exp (interiorEnergyVec β Λ B σ) * G (fun x : Λ => qFun ((σ x : Vec 2) 0))
  have hΨ_cont : Continuous Ψ := by
    refine (Real.continuous_exp.comp (continuous_interiorEnergyVec β Λ B)).mul
      (hG.comp (continuous_pi fun x => Real.continuous_sqrt.comp (continuous_const.sub ?_)))
    simp_rw [← spinDot_stdSpin 0]
    exact (continuous_spinDot.comp (continuous_const.prodMk (continuous_apply x))).pow 2
  rw [refMeasure_two_eq_map Λ,
    integral_map hPhi2_cont.measurable.aemeasurable
      (by rw [← refMeasure_two_eq_map Λ]; exact hΨ_cont.aestronglyMeasurable)]
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hΨ_cont.continuousOn
  have hint_all : Integrable (fun p => Ψ (Phi2 p))
      ((ampPriorPi Λ 2).prod ((uniformBoolPi Λ).prod (uniformBoolPi Λ))) :=
    Integrable.of_bound (hΨ_cont.comp hPhi2_cont).aestronglyMeasurable C
      (Eventually.of_forall fun p => hC (Phi2 p) (Set.mem_univ _))
  rw [integral_prod _ hint_all]
  let cBool : ℝ := ((2 : ℝ) ^ Fintype.card Λ)⁻¹ * ((2 : ℝ) ^ Fintype.card Λ)⁻¹
  have hslice : ∀ r : Λ → I01,
      ∫ bb : (Λ → Bool) × (Λ → Bool), Ψ (Phi2 (r, bb)) ∂((uniformBoolPi Λ).prod (uniformBoolPi Λ)) =
        cBool * (ampWeight2 Λ β (fun x => B x 0) (fun x => B x 1) r *
          G (fun x : Λ => qFun (coePi r x))) := by
    intro r
    rw [integral_prod _ Integrable.of_finite]
    simp_rw [integral_uniformBoolPi_fk]
    have hpt : ∀ (σ₁ σ₂ : Λ → Bool),
        Ψ (Phi2 (r, (σ₁, σ₂))) =
          isingWeight (internalEdgesSub Λ) (fun e => β * edgeValProd (coePi r) e)
            (fun x => B x 0 * coePi r x) σ₁ *
          isingWeight (internalEdgesSub Λ) (fun e => β * edgeValProd (fun y => qFun (coePi r y)) e)
            (fun x => B x 1 * qFun (coePi r x)) σ₂ *
          G (fun x : Λ => qFun (coePi r x)) := by
      intro σ₁ σ₂
      have hG_eq : (fun x : Λ => qFun ((Phi2 (r, (σ₁, σ₂)) x : Vec 2) 0)) =
          fun x : Λ => qFun (coePi r x) := by
        ext x
        change Real.sqrt (1 - (isingSpin (σ₁ x) * (r x : ℝ)) ^ 2) = Real.sqrt (1 - (coePi r x) ^ 2)
        rw [mul_pow, isingSpin_sq, one_mul]; rfl
      dsimp [Ψ, Phi2]
      rw [hG_eq, interiorEnergyVec_mkSpin2_eq, Real.exp_add]
      rfl
    simp_rw [hpt]
    unfold ampWeight2 isingZ
    dsimp only [cBool]
    have hsum2 : ∀ σ₁ : Λ → Bool,
        (∑ σ₂ : Λ → Bool,
          isingWeight (internalEdgesSub Λ) (fun e => β * edgeValProd (coePi r) e)
            (fun x => B x 0 * coePi r x) σ₁ *
          isingWeight (internalEdgesSub Λ) (fun e => β * edgeValProd (fun y => qFun (coePi r y)) e)
            (fun x => B x 1 * qFun (coePi r x)) σ₂ *
          G (fun x : Λ => qFun (coePi r x))) =
        isingWeight (internalEdgesSub Λ) (fun e => β * edgeValProd (coePi r) e)
          (fun x => B x 0 * coePi r x) σ₁ *
        (∑ σ₂ : Λ → Bool,
          isingWeight (internalEdgesSub Λ) (fun e => β * edgeValProd (fun y => qFun (coePi r y)) e)
            (fun x => B x 1 * qFun (coePi r x)) σ₂) *
        G (fun x : Λ => qFun (coePi r x)) := fun σ₁ => by
      rw [Finset.mul_sum, Finset.sum_mul]
    simp_rw [hsum2]
    rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul]
    ring
  simp_rw [hslice]
  exact integral_const_mul cBool _

private lemma interior_ratio_two_eq {d : ℕ} (β : ℝ) (Λ : Finset (Site d))
    (B : Λ → Vec 2) (G : (Λ → ℝ) → ℝ) (hG : Continuous G) :
    (∫ σ : Λ → Spin 2, Real.exp (interiorEnergyVec β Λ B σ) *
      G (fun x : Λ => qFun ((σ x : Vec 2) 0)) ∂(refMeasure Λ 2)) /
    (∫ σ : Λ → Spin 2, Real.exp (interiorEnergyVec β Λ B σ) ∂(refMeasure Λ 2)) =
    (∫ r : Λ → I01, ampWeight2 Λ β (fun x => B x 0) (fun x => B x 1) r *
      G (fun x : Λ => qFun (coePi r x)) ∂(ampPriorPi Λ 2)) /
    (∫ r : Λ → I01, ampWeight2 Λ β (fun x => B x 0) (fun x => B x 1) r ∂(ampPriorPi Λ 2)) := by
  have hN := interior_integral_two_eq β Λ B G hG
  have hD := interior_integral_two_eq β Λ B (fun _ => 1) continuous_const
  simp only [mul_one] at hD
  have hc : (((2 : ℝ) ^ Fintype.card Λ)⁻¹ * ((2 : ℝ) ^ Fintype.card Λ)⁻¹) ≠ 0 := by positivity
  rw [hN, hD, mul_div_mul_left _ _ hc]

private lemma interior_integral_three_eq {d : ℕ} (β : ℝ) (Λ : Finset (Site d))
    (B : Λ → Vec 3) (b₀ b_perp α : Λ → ℝ)
    (hB0 : ∀ x, B x 0 = b₀ x)
    (hB1 : ∀ x, B x 1 = b_perp x * Real.cos (α x))
    (hB2 : ∀ x, B x 2 = b_perp x * Real.sin (α x))
    (G : (Λ → ℝ) → ℝ) (hG : Continuous G) :
    ∫ σ : Λ → Spin 3, Real.exp (interiorEnergyVec β Λ B σ) *
      G (fun x : Λ => qFun ((σ x : Vec 3) 0)) ∂(refMeasure Λ 3) =
    ((2 : ℝ) ^ Fintype.card Λ)⁻¹ *
      ∫ r : Λ → I01, ampWeight3 Λ β b₀ b_perp α r *
        G (fun x : Λ => qFun (coePi r x)) ∂(ampPriorPi Λ 3) := by
  let Phi3 : (Λ → I01) × ((Λ → Bool) × (Λ → ℝ)) → (Λ → Spin 3) :=
    fun p x => mkSpin3 (p.1 x) (p.2.1 x) (p.2.2 x)
  have hPhi3_cont : Continuous Phi3 := by
    have hp1 : Continuous (fun p : (Λ → I01) × ((Λ → Bool) × (Λ → ℝ)) => p.1) :=
      continuous_fst
    have hp21 : Continuous (fun p : (Λ → I01) × ((Λ → Bool) × (Λ → ℝ)) => p.2.1) :=
      continuous_fst.comp continuous_snd
    have hp22 : Continuous (fun p : (Λ → I01) × ((Λ → Bool) × (Λ → ℝ)) => p.2.2) :=
      continuous_snd.comp continuous_snd
    exact continuous_pi fun x => continuous_mkSpin3.comp
      (((continuous_apply x).comp hp1).prodMk
        (((continuous_apply x).comp hp21).prodMk ((continuous_apply x).comp hp22)))
  let Ψ : (Λ → Spin 3) → ℝ := fun σ =>
    Real.exp (interiorEnergyVec β Λ B σ) * G (fun x : Λ => qFun ((σ x : Vec 3) 0))
  have hΨ_cont : Continuous Ψ := by
    refine (Real.continuous_exp.comp (continuous_interiorEnergyVec β Λ B)).mul
      (hG.comp (continuous_pi fun x => Real.continuous_sqrt.comp (continuous_const.sub ?_)))
    simp_rw [← spinDot_stdSpin 0]
    exact (continuous_spinDot.comp (continuous_const.prodMk (continuous_apply x))).pow 2
  rw [refMeasure_three_eq_map Λ,
    integral_map hPhi3_cont.measurable.aemeasurable
      (by rw [← refMeasure_three_eq_map Λ]; exact hΨ_cont.aestronglyMeasurable)]
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hΨ_cont.continuousOn
  have hint_all : Integrable (fun p => Ψ (Phi3 p))
      ((ampPriorPi Λ 3).prod ((uniformBoolPi Λ).prod (angleProdMeasure Λ))) :=
    Integrable.of_bound (hΨ_cont.comp hPhi3_cont).aestronglyMeasurable C
      (Eventually.of_forall fun p => hC (Phi3 p) (Set.mem_univ _))
  rw [integral_prod _ hint_all]
  let cBool : ℝ := ((2 : ℝ) ^ Fintype.card Λ)⁻¹
  have hslice : ∀ r : Λ → I01,
      ∫ bθ : (Λ → Bool) × (Λ → ℝ), Ψ (Phi3 (r, bθ)) ∂((uniformBoolPi Λ).prod (angleProdMeasure Λ)) =
        cBool * (ampWeight3 Λ β b₀ b_perp α r *
          G (fun x : Λ => qFun (coePi r x))) := by
    intro r
    have hint_r : Integrable (fun bθ : (Λ → Bool) × (Λ → ℝ) => Ψ (Phi3 (r, bθ)))
        ((uniformBoolPi Λ).prod (angleProdMeasure Λ)) :=
      Integrable.of_bound
        (hΨ_cont.comp (hPhi3_cont.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
        C (Eventually.of_forall fun bθ => hC (Phi3 (r, bθ)) (Set.mem_univ _))
    rw [integral_prod _ hint_r, integral_uniformBoolPi_fk]
    have hpt : ∀ (σ₁ : Λ → Bool) (θ : Λ → ℝ),
        Ψ (Phi3 (r, (σ₁, θ))) =
          (isingWeight (internalEdgesSub Λ) (fun e => β * edgeValProd (coePi r) e)
            (fun x => b₀ x * coePi r x) σ₁ *
          G (fun x : Λ => qFun (coePi r x))) *
          Real.exp (planarEnergy (internalEdgesSub Λ)
            (fun e => β * edgeValProd (fun y => qFun (coePi r y)) e)
            (fun x => b_perp x * qFun (coePi r x)) α θ) := by
      intro σ₁ θ
      have hG_eq : (fun x : Λ => qFun ((Phi3 (r, (σ₁, θ)) x : Vec 3) 0)) =
          fun x : Λ => qFun (coePi r x) := by
        ext x
        change Real.sqrt (1 - (isingSpin (σ₁ x) * (r x : ℝ)) ^ 2) = Real.sqrt (1 - (coePi r x) ^ 2)
        rw [mul_pow, isingSpin_sq, one_mul]; rfl
      have hE_eq : interiorEnergyVec β Λ B (Phi3 (r, (σ₁, θ))) =
          isingEnergy (internalEdgesSub Λ) (fun e => β * edgeValProd (coePi r) e)
            (fun x => b₀ x * coePi r x) σ₁ +
          planarEnergy (internalEdgesSub Λ)
            (fun e => β * edgeValProd (fun y => qFun (coePi r y)) e)
            (fun x => b_perp x * qFun (coePi r x)) α θ := by
        dsimp [Phi3]
        rw [interiorEnergyVec_mkSpin3_raw]
        simp_rw [hB0]
        congr 1; unfold planarEnergy; congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hB1 x, hB2 x, Real.cos_sub]; ring
      dsimp [Ψ]
      rw [hG_eq, hE_eq, Real.exp_add]
      change (isingWeight _ _ _ σ₁ * Real.exp (planarEnergy _ _ _ _ θ)) * _ = _
      ring
    simp_rw [hpt, integral_const_mul]
    unfold ampWeight3 isingZ planarZ
    dsimp only [cBool]
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    ring
  simp_rw [hslice]
  exact integral_const_mul cBool _

private lemma interior_ratio_three_eq {d : ℕ} (β : ℝ) (Λ : Finset (Site d))
    (B : Λ → Vec 3) (b₀ b_perp α : Λ → ℝ)
    (hB0 : ∀ x, B x 0 = b₀ x)
    (hB1 : ∀ x, B x 1 = b_perp x * Real.cos (α x))
    (hB2 : ∀ x, B x 2 = b_perp x * Real.sin (α x))
    (G : (Λ → ℝ) → ℝ) (hG : Continuous G) :
    (∫ σ : Λ → Spin 3, Real.exp (interiorEnergyVec β Λ B σ) *
      G (fun x : Λ => qFun ((σ x : Vec 3) 0)) ∂(refMeasure Λ 3)) /
    (∫ σ : Λ → Spin 3, Real.exp (interiorEnergyVec β Λ B σ) ∂(refMeasure Λ 3)) =
    (∫ r : Λ → I01, ampWeight3 Λ β b₀ b_perp α r *
      G (fun x : Λ => qFun (coePi r x)) ∂(ampPriorPi Λ 3)) /
    (∫ r : Λ → I01, ampWeight3 Λ β b₀ b_perp α r ∂(ampPriorPi Λ 3)) := by
  have hN := interior_integral_three_eq β Λ B b₀ b_perp α hB0 hB1 hB2 G hG
  have hD := interior_integral_three_eq β Λ B b₀ b_perp α hB0 hB1 hB2 (fun _ => 1) continuous_const
  simp only [mul_one] at hD
  have hc : ((2 : ℝ) ^ Fintype.card Λ)⁻¹ ≠ 0 := by positivity
  rw [hN, hD, mul_div_mul_left _ _ hc]

private lemma zeroFieldGibbsKernel_q_expect_two {d : ℕ} (β : ℝ) (D : Finset (Site d))
    (f : (D → ℝ) → ℝ) (hf : Continuous f) :
    let WP := fun r : D → I01 =>
      Real.exp (alignedRefLogZ2 (internalEdgesSub D) β (fun x => β * extDeg D x) (coePi r))
    ∫ ω, f (fun x : D => Real.sqrt (1 - (spinDot (e0Spin 2) (ω x.1)) ^ 2))
        ∂zeroFieldGibbsKernel β D (fun _ => stdSpin 1) =
      (∫ r : D → I01, WP r * f (fun x => qFun (coePi r x)) ∂(ampPriorPi D 2)) /
        (∫ r : D → I01, WP r ∂(ampPriorPi D 2)) := by
  intro WP
  let g : (D → Spin 2) → ℝ := fun σ => f (fun x : D => qFun ((σ x : Vec 2) 0))
  have hg : Continuous g := by
    refine hf.comp (continuous_pi fun x => Real.continuous_sqrt.comp (continuous_const.sub ?_))
    simp_rw [← spinDot_stdSpin 0]
    exact (continuous_spinDot.comp (continuous_const.prodMk (continuous_apply x))).pow 2
  have hlhs : (∫ ω, f (fun x : D => Real.sqrt (1 - (spinDot (e0Spin 2) (ω x.1)) ^ 2))
      ∂zeroFieldGibbsKernel β D (fun _ => stdSpin 1)) =
      ∫ ω, g (D.restrict ω) ∂zeroFieldGibbsKernel β D (fun _ => stdSpin 1) := by
    congr 1; funext ω; dsimp [g, qFun, Finset.restrict]; simp_rw [spinDot_e0Spin]
  rw [hlhs, zeroFieldGibbsKernel_restrict_integral_eq β Finset.Subset.rfl _ g hg]
  have hid : ∀ σ : D → Spin 2, (fun x : D => σ ⟨x.1, x.2⟩) = σ := fun _ => rfl
  simp_rw [hid]
  rw [interior_ratio_two_eq β D (bdryFieldVec β D (fun _ => stdSpin 1)) f hf]
  have hB0 : (fun x : D => bdryFieldVec β D (fun _ => stdSpin (1 : Fin 2)) x 0) = 0 := by
    ext x; rw [bdryFieldVec_const_stdSpin]; simp
  have hB1 : (fun x : D => bdryFieldVec β D (fun _ => stdSpin (1 : Fin 2)) x 1) =
      fun x => β * extDeg D x := by
    ext x; rw [bdryFieldVec_const_stdSpin]; simp
  rw [hB0, hB1]
  simp_rw [ampWeight2_aligned_eq]; rfl

private lemma zeroFieldGibbsKernel_q_expect_three {d : ℕ} (β : ℝ) (D : Finset (Site d))
    (f : (D → ℝ) → ℝ) (hf : Continuous f) :
    let WP := fun r : D → I01 =>
      Real.exp (alignedRefLogZ3 (internalEdgesSub D) β (fun x => β * extDeg D x) (coePi r))
    ∫ ω, f (fun x : D => Real.sqrt (1 - (spinDot (e0Spin 3) (ω x.1)) ^ 2))
        ∂zeroFieldGibbsKernel β D (fun _ => stdSpin 1) =
      (∫ r : D → I01, WP r * f (fun x => qFun (coePi r x)) ∂(ampPriorPi D 3)) /
        (∫ r : D → I01, WP r ∂(ampPriorPi D 3)) := by
  intro WP
  let g : (D → Spin 3) → ℝ := fun σ => f (fun x : D => qFun ((σ x : Vec 3) 0))
  have hg : Continuous g := by
    refine hf.comp (continuous_pi fun x => Real.continuous_sqrt.comp (continuous_const.sub ?_))
    simp_rw [← spinDot_stdSpin 0]
    exact (continuous_spinDot.comp (continuous_const.prodMk (continuous_apply x))).pow 2
  have hlhs : (∫ ω, f (fun x : D => Real.sqrt (1 - (spinDot (e0Spin 3) (ω x.1)) ^ 2))
      ∂zeroFieldGibbsKernel β D (fun _ => stdSpin 1)) =
      ∫ ω, g (D.restrict ω) ∂zeroFieldGibbsKernel β D (fun _ => stdSpin 1) := by
    congr 1; funext ω; dsimp [g, qFun, Finset.restrict]; simp_rw [spinDot_e0Spin]
  rw [hlhs, zeroFieldGibbsKernel_restrict_integral_eq β Finset.Subset.rfl _ g hg]
  have hid : ∀ σ : D → Spin 3, (fun x : D => σ ⟨x.1, x.2⟩) = σ := fun _ => rfl
  simp_rw [hid]
  rw [interior_ratio_three_eq β D (bdryFieldVec β D (fun _ => stdSpin 1))
    0 (fun x => β * extDeg D x) 0
    (fun x => by rw [bdryFieldVec_const_stdSpin]; simp)
    (fun x => by rw [bdryFieldVec_const_stdSpin]; simp)
    (fun x => by rw [bdryFieldVec_const_stdSpin]; simp)
    f hf]
  simp_rw [ampWeight3_aligned_eq]; rfl

private lemma continuous_pinnedDensity_coePi {d n : ℕ} [NeZero n] {D : Finset (Site d)}
    (M : PinnedModel d n D)
    (hcont_mk : ∀ a : M.Aux, Continuous (fun r : D → I01 => M.mkSpin (coePi r) a))
    (β : ℝ) (η : Measure (Config d n)) [IsProbabilityMeasure η] :
    Continuous (fun r : D → I01 => pinnedDensity M β η (coePi r)) := by
  let BD := |β| * ((touchingEdges D).card : ℝ)
  unfold pinnedDensity
  refine continuous_of_dominated
    (F := fun (r : D → I01) (p : Config d n × M.Aux) => pinnedKernelWeight M β (coePi r) p)
    (fun r => (measurable_pinnedKernelWeight M β (coePi r)).aestronglyMeasurable)
    (fun r => Eventually.of_forall fun p => by
      have hb := pinnedKernelWeight_bounds M β (coePi r) p
      rw [Real.norm_eq_abs, abs_of_nonneg ((Real.exp_pos _).le.trans hb.1)]
      exact hb.2)
    (integrable_const (Real.exp (2 * BD)))
    (Eventually.of_forall fun p => ?_)
  unfold pinnedKernelWeight
  refine continuous_const.mul (Real.continuous_exp.comp ((continuous_edgeEnergy β D).comp ?_))
  refine continuous_pi fun z => ?_
  unfold pinnedPhi glue
  by_cases hz : z ∈ D
  · simp only [hz, ↓reduceDIte]
    exact (continuous_apply (⟨z, hz⟩ : D)).comp (hcont_mk p.2)
  · simp only [hz, ↓reduceDIte]
    exact continuous_const

private lemma gibbsState_q_expect_raw {d n : ℕ} [NeZero n] {D : Finset (Site d)}
    (M : PinnedModel d n D)
    (hΦ_m : Measurable (fun p : (D → I01) × M.Aux => M.mkSpin (coePi p.1) p.2))
    (href : refMeasure D n =
      ((ampPriorPi D n).prod M.auxMeas).map (fun p : (D → I01) × M.Aux => M.mkSpin (coePi p.1) p.2))
    (β : ℝ) {η : Measure (Config d n)} (hG : IsZeroFieldGibbsState β η)
    (f : (D → ℝ) → ℝ) (hf : Continuous f) :
    ∫ ω, f (fun x : D => Real.sqrt (1 - (spinDot (e0Spin n) (ω x.1)) ^ 2)) ∂η =
      ∫ r : D → I01, pinnedDensity M β η (coePi r) * f (fun x => qFun (coePi r x))
        ∂(ampPriorPi D n) := by
  have : IsProbabilityMeasure η := hG.1
  let BD := |β| * ((touchingEdges D).card : ℝ)
  let Hq : Config d n → ℝ :=
    fun ω => f (fun x : D => Real.sqrt (1 - (spinDot (e0Spin n) (ω x.1)) ^ 2))
  have hHq_cont : Continuous Hq :=
    hf.comp (continuous_pi fun x => Real.continuous_sqrt.comp (continuous_const.sub
      ((continuous_spinDot.comp (continuous_const.prodMk (continuous_apply x.1))).pow 2)))
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hHq_cont.continuousOn
  have hHq_bd : ∀ ω, |Hq ω| ≤ |C| := fun ω => by
    have h1 : |Hq ω| ≤ C := by simpa [Real.norm_eq_abs] using hC ω (Set.mem_univ ω)
    exact h1.trans (le_abs_self C)
  let F_test : (D → I01) → ℝ := fun r => f (fun x => qFun (coePi r x))
  have hF_cont : Continuous F_test :=
    hf.comp (continuous_pi fun x => Real.continuous_sqrt.comp (continuous_const.sub
      (((continuous_apply x).comp continuous_coePi).pow 2)))
  obtain ⟨CF, hCF⟩ := isCompact_univ.exists_bound_of_continuousOn hF_cont.continuousOn
  have hF_bd' : ∀ r : D → I01, |F_test r| ≤ |CF| := fun r => by
    have h1 : |F_test r| ≤ CF := by simpa [Real.norm_eq_abs] using hCF r (Set.mem_univ r)
    exact h1.trans (le_abs_self CF)
  rw [isZeroFieldGibbsState_integral_bounded hG D Hq hHq_cont.measurable |C| hHq_bd]
  have hslice_ext : ∀ ω_ext : Config d n,
      (partZ β D ω_ext)⁻¹ * (∫ σ : D → Spin n,
        Real.exp (edgeEnergy β D (glue D σ ω_ext)) * Hq (glue D σ ω_ext) ∂(refMeasure D n)) =
      ∫ r : D → I01,
        (∫ a : M.Aux, pinnedKernelWeight M β (coePi r) (ω_ext, a) ∂M.auxMeas) * F_test r
        ∂(ampPriorPi D n) := by
    intro ω_ext
    have hσ_cont : Continuous (fun σ : D → Spin n =>
        Real.exp (edgeEnergy β D (glue D σ ω_ext)) * Hq (glue D σ ω_ext)) :=
      (Real.continuous_exp.comp (continuous_edgeEnergy_glue β D ω_ext)).mul
        (hHq_cont.comp (continuous_glue D ω_ext))
    rw [href, integral_map hΦ_m.aemeasurable
      (by rw [← href]; exact hσ_cont.aestronglyMeasurable), ← integral_const_mul]
    have hHq_mk : ∀ p : (D → I01) × M.Aux,
        Hq (glue D (M.mkSpin (coePi p.1) p.2) ω_ext) = F_test p.1 := by
      intro p
      dsimp [Hq, F_test, qFun]
      congr 1; funext x
      simp only [glue, x.2, ↓reduceDIte]
      have hsq : (spinDot (e0Spin n) (M.mkSpin (coePi p.1) p.2 x)) ^ 2 = (coePi p.1 x) ^ 2 := by
        rw [← sq_abs, M.amp_mkSpin]; dsimp only [coePi]
        rw [idClamp_eq_of_mem (p.1 x).2.1 (p.1 x).2.2]
      rw [hsq]
    have hrew : (fun p : (D → I01) × M.Aux =>
        (partZ β D ω_ext)⁻¹ *
          (Real.exp (edgeEnergy β D (glue D (M.mkSpin (coePi p.1) p.2) ω_ext)) *
            Hq (glue D (M.mkSpin (coePi p.1) p.2) ω_ext))) =
        fun p => pinnedKernelWeight M β (coePi p.1) (ω_ext, p.2) * F_test p.1 := by
      funext p; rw [hHq_mk p, ← mul_assoc]; rfl
    rw [hrew]
    have hp_m : Measurable (fun p : (D → I01) × M.Aux =>
        pinnedKernelWeight M β (coePi p.1) (ω_ext, p.2) * F_test p.1) := by
      have hg_m : Measurable (fun p : (D → I01) × M.Aux =>
          glue D (M.mkSpin (coePi p.1) p.2) ω_ext) := by
        refine measurable_pi_iff.mpr fun z => ?_
        by_cases hz : z ∈ D
        · simp only [glue, hz, ↓reduceDIte]
          exact (measurable_pi_apply (⟨z, hz⟩ : D)).comp hΦ_m
        · simp only [glue, hz, ↓reduceDIte]
          exact measurable_const
      exact ((Real.continuous_exp.measurable.comp
        ((continuous_edgeEnergy β D).measurable.comp hg_m)).const_mul (partZ β D ω_ext)⁻¹).mul
        (hF_cont.measurable.comp measurable_fst)
    have hp_int : Integrable (fun p : (D → I01) × M.Aux =>
        pinnedKernelWeight M β (coePi p.1) (ω_ext, p.2) * F_test p.1)
        ((ampPriorPi D n).prod M.auxMeas) :=
      Integrable.of_bound hp_m.aestronglyMeasurable (Real.exp (2 * BD) * |CF|)
        (Eventually.of_forall fun p => by
          have hb := pinnedKernelWeight_bounds M β (coePi p.1) (ω_ext, p.2)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((Real.exp_pos _).le.trans hb.1)]
          exact mul_le_mul hb.2 (hF_bd' p.1) (abs_nonneg _) (Real.exp_pos _).le)
    rw [integral_prod _ hp_int]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    exact integral_mul_const (F_test r) _
  simp_rw [hslice_ext]
  have hK3_m : Measurable (fun t : (Config d n × (D → I01)) × M.Aux =>
      pinnedKernelWeight M β (coePi t.1.2) (t.1.1, t.2)) := by
    have hg3_m : Measurable (fun t : (Config d n × (D → I01)) × M.Aux =>
        glue D (M.mkSpin (coePi t.1.2) t.2) t.1.1) := by
      refine measurable_pi_iff.mpr fun z => ?_
      by_cases hz : z ∈ D
      · simp only [glue, hz, ↓reduceDIte]
        exact (measurable_pi_apply (⟨z, hz⟩ : D)).comp
          (hΦ_m.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      · simp only [glue, hz, ↓reduceDIte]
        exact (measurable_pi_apply z).comp (measurable_fst.comp measurable_fst)
    exact (((measurable_partZ β D).inv.comp (measurable_fst.comp measurable_fst))).mul
      (Real.continuous_exp.measurable.comp ((continuous_edgeEnergy β D).measurable.comp hg3_m))
  have hG_inner_m : Measurable (fun q : Config d n × (D → I01) =>
      (∫ a : M.Aux, pinnedKernelWeight M β (coePi q.2) (q.1, a) ∂M.auxMeas) * F_test q.2) :=
    (hK3_m.stronglyMeasurable.integral_prod_right'.measurable).mul
      (hF_cont.measurable.comp measurable_snd)
  have hG_inner_int : Integrable (fun q : Config d n × (D → I01) =>
      (∫ a : M.Aux, pinnedKernelWeight M β (coePi q.2) (q.1, a) ∂M.auxMeas) * F_test q.2)
      (η.prod (ampPriorPi D n)) :=
    Integrable.of_bound hG_inner_m.aestronglyMeasurable (Real.exp (2 * BD) * |CF|)
      (Eventually.of_forall fun q => by
        rw [Real.norm_eq_abs, abs_mul]
        have ha_int : Integrable (fun a : M.Aux => pinnedKernelWeight M β (coePi q.2) (q.1, a))
            M.auxMeas :=
          Integrable.of_bound
            (hK3_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
            (Real.exp (2 * BD))
            (Eventually.of_forall fun a => by
              have hb := pinnedKernelWeight_bounds M β (coePi q.2) (q.1, a)
              rw [Real.norm_eq_abs, abs_of_nonneg ((Real.exp_pos _).le.trans hb.1)]
              exact hb.2)
        have ha_nn : 0 ≤ ∫ a : M.Aux, pinnedKernelWeight M β (coePi q.2) (q.1, a) ∂M.auxMeas :=
          integral_nonneg fun a =>
            (Real.exp_pos _).le.trans (pinnedKernelWeight_bounds M β (coePi q.2) (q.1, a)).1
        have ha_ub : ∫ a : M.Aux, pinnedKernelWeight M β (coePi q.2) (q.1, a) ∂M.auxMeas ≤
            Real.exp (2 * BD) := by
          calc _ ≤ ∫ _a : M.Aux, Real.exp (2 * BD) ∂M.auxMeas :=
                integral_mono ha_int (integrable_const _)
                  fun a => (pinnedKernelWeight_bounds M β (coePi q.2) (q.1, a)).2
            _ = Real.exp (2 * BD) := by simp
        rw [abs_of_nonneg ha_nn]
        exact mul_le_mul ha_ub (hF_bd' q.2) (abs_nonneg _) (Real.exp_pos _).le)
  rw [← integral_prod _ hG_inner_int, integral_prod_symm _ hG_inner_int]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  dsimp only
  rw [integral_mul_const]
  congr 1
  have hr_int : Integrable (pinnedKernelWeight M β (coePi r)) (η.prod M.auxMeas) :=
    Integrable.of_bound (measurable_pinnedKernelWeight M β (coePi r)).aestronglyMeasurable
      (Real.exp (2 * BD))
      (Eventually.of_forall fun p => by
        have hb := pinnedKernelWeight_bounds M β (coePi r) p
        rw [Real.norm_eq_abs, abs_of_nonneg ((Real.exp_pos _).le.trans hb.1)]
        exact hb.2)
  exact (integral_prod _ hr_int).symm

private lemma gibbsState_q_expect_ratio {d n : ℕ} [NeZero n] {D : Finset (Site d)}
    (M : PinnedModel d n D)
    (hΦ_m : Measurable (fun p : (D → I01) × M.Aux => M.mkSpin (coePi p.1) p.2))
    (href : refMeasure D n =
      ((ampPriorPi D n).prod M.auxMeas).map (fun p : (D → I01) × M.Aux => M.mkSpin (coePi p.1) p.2))
    (β : ℝ) {η : Measure (Config d n)} (hG : IsZeroFieldGibbsState β η)
    (f : (D → ℝ) → ℝ) (hf : Continuous f) :
    ∫ ω, f (fun x : D => Real.sqrt (1 - (spinDot (e0Spin n) (ω x.1)) ^ 2)) ∂η =
      (∫ r : D → I01, pinnedDensity M β η (coePi r) * f (fun x => qFun (coePi r x))
        ∂(ampPriorPi D n)) /
      (∫ r : D → I01, pinnedDensity M β η (coePi r) ∂(ampPriorPi D n)) := by
  have : IsProbabilityMeasure η := hG.1
  have h1 := gibbsState_q_expect_raw M hΦ_m href β hG f hf
  have h0 := gibbsState_q_expect_raw M hΦ_m href β hG (fun _ => (1 : ℝ)) continuous_const
  simp only [mul_one, integral_const, probReal_univ, one_smul] at h0
  rw [h1, ← h0, div_one]

/-! ### Longitudinal Sum Bijection and FK Free-Correlation Comparison on `D` -/

private lemma not_mem_nnNeighbors_self {d : ℕ} (x : Site d) : x ∉ nnNeighbors x := by
  intro hx
  exact ((mem_nnNeighbors_iff_stepNeighbor x x).mp hx).ne rfl

private lemma mem_internalEdgesSub_iff_nnNeighbors {d : ℕ} {D : Finset (Site d)} (u v : D) :
    s(u, v) ∈ internalEdgesSub D ↔ v.1 ∈ nnNeighbors u.1 := by
  constructor
  · intro he
    unfold internalEdgesSub at he
    rcases Finset.mem_image.mp he with ⟨⟨a, b⟩, hp, hab⟩
    have hint := (Finset.mem_filter.mp hp).2
    have hmap : Sym2.map Subtype.val (s(a, b) : Sym2 D) = Sym2.map Subtype.val s(u, v) :=
      congrArg (Sym2.map Subtype.val) hab
    simp only [Sym2.map_mk] at hmap
    rw [hmap] at hint
    rcases (Finset.mem_filter.mp hint).1 |> Finset.mem_biUnion.mp with ⟨x, _, himg⟩
    rcases Finset.mem_image.mp himg with ⟨y, hxy, heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hxy
    · exact (nnNeighbors_symm v.1 u.1).mp hxy
  · intro hv
    exact StepNeighbor.mem_internalEdgesSub u v ((mem_nnNeighbors_iff_stepNeighbor u.1 v.1).mp hv)

private lemma sum_internalEdgesSub_edgeProdD1_id {d : ℕ} (D : Finset (Site d))
    (r : D → ℝ) (i : D) (φ : Sym2 D → ℝ) :
    ∑ e ∈ internalEdgesSub D, edgeProdD1 id (fun _ => (1 : ℝ)) i r e * φ e =
      ∑ y ∈ nnNeighbors i.1,
        if hy : y ∈ D then r ⟨y, hy⟩ * φ s(i, ⟨y, hy⟩) else 0 := by
  have hlhs : ∑ e ∈ internalEdgesSub D, edgeProdD1 id (fun _ => (1 : ℝ)) i r e * φ e =
      ∑ e ∈ (internalEdgesSub D).filter (fun e => i ∈ e),
        edgeProdD1 id (fun _ => (1 : ℝ)) i r e * φ e := by
    rw [← Finset.sum_filter_add_sum_filter_not (internalEdgesSub D) (fun e => i ∈ e)]
    have h0 : ∑ e ∈ (internalEdgesSub D).filter (fun e => ¬ i ∈ e),
        edgeProdD1 id (fun _ => (1 : ℝ)) i r e * φ e = 0 := by
      refine Finset.sum_eq_zero fun e he => ?_
      have hni := (Finset.mem_filter.mp he).2
      refine Sym2.ind (fun u v => ?_) e hni
      intro hni'
      have hui : u ≠ i := fun h => hni' (h ▸ Sym2.mem_mk_left u v)
      have hvi : v ≠ i := fun h => hni' (h ▸ Sym2.mem_mk_right u v)
      simp [edgeProdD1, hui, hvi]
    rw [h0, add_zero]
  have hrhs : (∑ y ∈ nnNeighbors i.1,
        if hy : y ∈ D then r ⟨y, hy⟩ * φ s(i, ⟨y, hy⟩) else 0) =
      ∑ y ∈ (nnNeighbors i.1).filter (· ∈ D),
        (if hy : y ∈ D then r ⟨y, hy⟩ * φ s(i, ⟨y, hy⟩) else 0) := by
    rw [← Finset.sum_filter_add_sum_filter_not (nnNeighbors i.1) (· ∈ D)]
    have h0 : ∑ y ∈ (nnNeighbors i.1).filter (fun y => ¬ y ∈ D),
        (if hy : y ∈ D then r ⟨y, hy⟩ * φ s(i, ⟨y, hy⟩) else 0) = 0 :=
      Finset.sum_eq_zero fun y hy => by simp [(Finset.mem_filter.mp hy).2]
    rw [h0, add_zero]
  rw [hlhs, hrhs]
  symm
  refine Finset.sum_bij
    (fun y hy => s(i, ⟨y, (Finset.mem_filter.mp hy).2⟩))
    (fun y hy => ?_)
    (fun y₁ hy₁ y₂ hy₂ heq => ?_)
    (fun e he => ?_)
    (fun y hy => ?_)
  · rcases Finset.mem_filter.mp hy with ⟨hyn, hyD⟩
    exact Finset.mem_filter.mpr
      ⟨(mem_internalEdgesSub_iff_nnNeighbors i ⟨y, hyD⟩).mpr hyn, Sym2.mem_mk_left _ _⟩
  · rcases Finset.mem_filter.mp hy₁ with ⟨hyn₁, hyD₁⟩
    have hne₁ : (⟨y₁, hyD₁⟩ : D) ≠ i := fun h =>
      not_mem_nnNeighbors_self i.1 (congrArg Subtype.val h ▸ hyn₁)
    rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact congrArg Subtype.val h2
    · exact (hne₁ h2).elim
  · rcases Finset.mem_filter.mp he with ⟨heE, hie⟩
    refine Sym2.ind (fun u v => ?_) e heE hie
    intro huv hiuv
    rcases Sym2.mem_iff.mp hiuv with rfl | rfl
    · exact ⟨v.1, Finset.mem_filter.mpr
        ⟨(mem_internalEdgesSub_iff_nnNeighbors i v).mp huv, v.2⟩, rfl⟩
    · rw [Sym2.eq_swap] at huv
      exact ⟨u.1, Finset.mem_filter.mpr
        ⟨(mem_internalEdgesSub_iff_nnNeighbors i u).mp huv, u.2⟩, Sym2.eq_swap⟩
  · rcases Finset.mem_filter.mp hy with ⟨hyn, hyD⟩
    have hne : (⟨y, hyD⟩ : D) ≠ i := fun h =>
      not_mem_nnNeighbors_self i.1 (congrArg Subtype.val h ▸ hyn)
    simp [hyD, edgeProdD1, hne]

private lemma isingExpect_sub_eq_of_finset_eq {d : ℕ} {S₁ S₂ : Finset (Site d)} (hS : S₁ = S₂)
    (β : ℝ) (r_ω : Site d → ℝ) (x y : Site d) (hx₁ : x ∈ S₁) (hy₁ : y ∈ S₁) :
    isingExpect (internalEdgesSub S₁) (JSub β r_ω S₁) 0
      (fun σ => isingSpin (σ ⟨x, hx₁⟩) * isingSpin (σ ⟨y, hy₁⟩)) =
    isingExpect (internalEdgesSub S₂) (JSub β r_ω S₂) 0
      (fun σ => isingSpin (σ ⟨x, hS ▸ hx₁⟩) * isingSpin (σ ⟨y, hS ▸ hy₁⟩)) := by
  subst hS; rfl

private lemma pinnedMeasure_ae_ampField_on_D {d n : ℕ} [NeZero n] {D : Finset (Site d)}
    (M : PinnedModel d n D) (β : ℝ) (η : Measure (Config d n)) [IsProbabilityMeasure η]
    (r : D → ℝ) (hr : ∀ x : D, 0 < r x ∧ r x < 1) :
    ∀ᵐ ω' ∂(pinnedMeasure M β η r), ∀ x : D, ampField (e0Spin n) ω' x.1 = r x := by
  refine ae_all_iff.mpr fun x => ?_
  have hset_m : MeasurableSet {ω' : Config d n | ampField (e0Spin n) ω' x.1 = r x} :=
    measurableSet_eq_fun
      (continuous_abs.measurable.comp
        (continuous_spinDot.measurable.comp (measurable_const.prodMk (measurable_pi_apply x.1))))
      measurable_const
  have hcompl_m : MeasurableSet {ω' : Config d n | ¬ ampField (e0Spin n) ω' x.1 = r x} :=
    hset_m.compl
  rw [ae_iff]
  unfold pinnedMeasure
  rw [Measure.map_apply (measurable_pinnedPhi M r) hcompl_m]
  have hempty : pinnedPhi M r ⁻¹' {ω' : Config d n | ¬ ampField (e0Spin n) ω' x.1 = r x} = ∅ := by
    ext p
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false, not_not, pinnedPhi, ampField, glue, x.2, ↓reduceDIte, M.amp_mkSpin]
    exact idClamp_eq_of_mem (hr x).1.le (hr x).2.le
  rw [hempty, measure_empty]

private lemma pinnedMeasure_long_sum_ge_ref {d n : ℕ} [NeZero n] {D : Finset (Site d)}
    (M : PinnedModel d n D) (β : ℝ) (hβ : 0 < β)
    {η : Measure (Config d n)} (hG : IsZeroFieldGibbsState β η)
    (hcoex : Window.Approximable β η (e0Spin n))
    (r : D → ℝ) (hr : ∀ x : D, 0 < r x ∧ r x < 1) (i : D) :
    (∑ e ∈ internalEdgesSub D,
      isingExpect (internalEdgesSub D) (fun e' => β * edgeValProd r e') 0
        (fun σ => edgeSpin σ e) *
      (β * edgeProdD1 id (fun _ => (1 : ℝ)) i r e)) ≤
    β * ∑ y ∈ nnNeighbors i.1,
      ∫ ω', (spinDot (e0Spin n) (ω' i.1) / r i) * spinDot (e0Spin n) (ω' y)
        ∂(pinnedMeasure M β η r) := by
  have : IsProbabilityMeasure η := hG.1
  have : IsProbabilityMeasure (pinnedMeasure M β η r) :=
    isProbabilityMeasure_pinnedMeasure M β η r
  let E := internalEdgesSub D
  have hlhs : (∑ e ∈ E,
      isingExpect E (fun e' => β * edgeValProd r e') 0 (fun σ => edgeSpin σ e) *
        (β * edgeProdD1 id (fun _ => (1 : ℝ)) i r e)) =
      β * ∑ y ∈ nnNeighbors i.1,
        if hy : y ∈ D then
          r ⟨y, hy⟩ * isingExpect E (fun e' => β * edgeValProd r e') 0
            (fun σ => edgeSpin σ s(i, ⟨y, hy⟩))
        else 0 := by
    have hcomm : (∑ e ∈ E,
        isingExpect E (fun e' => β * edgeValProd r e') 0 (fun σ => edgeSpin σ e) *
          (β * edgeProdD1 id (fun _ => (1 : ℝ)) i r e)) =
        ∑ e ∈ E, edgeProdD1 id (fun _ => (1 : ℝ)) i r e *
          (β * isingExpect E (fun e' => β * edgeValProd r e') 0 (fun σ => edgeSpin σ e)) :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hcomm, sum_internalEdgesSub_edgeProdD1_id, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ D
    · simp only [hy, ↓reduceDIte]; ring
    · simp only [hy, ↓reduceDIte, mul_zero]
  rw [hlhs]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) hβ.le
  let Δ : Finset (Site d) := insert y D
  let hiΔ : i.1 ∈ Δ := Finset.mem_insert_of_mem i.2
  let hyΔ : y ∈ Δ := Finset.mem_insert_self y D
  have hcorr := pinnedMeasure_long_corr_ge_free M β hβ hG hcoex r hr i y
  dsimp only at hcorr
  let f₁ : Config d n → ℝ := fun ω' => (spinDot (e0Spin n) (ω' i.1) / r i) * spinDot (e0Spin n) (ω' y)
  let f₂ : Config d n → ℝ := fun ω' =>
    ampField (e0Spin n) ω' y *
      isingExpect (internalEdgesSub Δ) (JSub β (ampField (e0Spin n) ω') Δ) 0
        (fun σ => isingSpin (σ ⟨i.1, hiΔ⟩) * isingSpin (σ ⟨y, hyΔ⟩))
  have hd_m : ∀ z : Site d, Measurable (fun ω' : Config d n => spinDot (e0Spin n) (ω' z)) :=
    fun z => continuous_spinDot.measurable.comp (measurable_const.prodMk (measurable_pi_apply z))
  have hf₁_int : Integrable f₁ (pinnedMeasure M β η r) :=
    Integrable.of_bound (((hd_m i.1).div_const (r i)).mul (hd_m y)).aestronglyMeasurable
      (r i)⁻¹
      (Eventually.of_forall fun ω' => by
        rw [Real.norm_eq_abs]; dsimp [f₁]; rw [abs_mul, abs_div, abs_of_pos (hr i).1]
        calc |spinDot (e0Spin n) (ω' i.1)| / r i * |spinDot (e0Spin n) (ω' y)|
            ≤ (1 / r i) * 1 := mul_le_mul
              (div_le_div_of_nonneg_right (abs_spinDot_le_one _ _) (hr i).1.le)
              (abs_spinDot_le_one _ _) (abs_nonneg _) (div_nonneg zero_le_one (hr i).1.le)
          _ = (r i)⁻¹ := by ring)
  have hf₂_m : Measurable f₂ := by
    refine (continuous_abs.measurable.comp (hd_m y)).mul ?_
    unfold isingExpect isingZ isingWeight isingEnergy
    have hE_m : ∀ σ : Δ → Bool, Measurable (fun ω' : Config d n =>
        ∑ e ∈ internalEdgesSub Δ, JSub β (ampField (e0Spin n) ω') Δ e * edgeSpin σ e +
          ∑ v : Δ, (0 : Δ → ℝ) v * isingSpin (σ v)) := fun σ =>
      (Finset.measurable_sum _ fun e _ => Sym2.ind (fun u v =>
        (((measurable_const.mul (continuous_abs.measurable.comp (hd_m u.1))).mul
          (continuous_abs.measurable.comp (hd_m v.1))).mul measurable_const)) e).add
        measurable_const
    exact (Finset.measurable_sum _ fun σ _ =>
      (Real.continuous_exp.measurable.comp (hE_m σ)).mul measurable_const).div
      (Finset.measurable_sum _ fun σ _ => Real.continuous_exp.measurable.comp (hE_m σ))
  have hf₂_int : Integrable f₂ (pinnedMeasure M β η r) :=
    Integrable.of_bound hf₂_m.aestronglyMeasurable 1
      (Eventually.of_forall fun ω' => by
        rw [Real.norm_eq_abs]; dsimp [f₂]; rw [abs_mul]
        have h1 : |ampField (e0Spin n) ω' y| ≤ 1 := by
          unfold ampField; rw [abs_of_nonneg (abs_nonneg _)]; exact abs_spinDot_le_one _ _
        have h2 : |isingExpect (internalEdgesSub Δ) (JSub β (ampField (e0Spin n) ω') Δ) 0
            (fun σ => isingSpin (σ ⟨i.1, hiΔ⟩) * isingSpin (σ ⟨y, hyΔ⟩))| ≤ 1 := by
          unfold isingExpect
          rw [abs_div, abs_of_pos (isingZ_pos _ _ _), div_le_iff₀ (isingZ_pos _ _ _), one_mul]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
          rw [abs_mul, abs_of_pos (isingWeight_pos _ _ _ _)]
          have hsp : |isingSpin (σ ⟨i.1, hiΔ⟩) * isingSpin (σ ⟨y, hyΔ⟩)| ≤ 1 := by
            cases σ ⟨i.1, hiΔ⟩ <;> cases σ ⟨y, hyΔ⟩ <;> norm_num [isingSpin]
          exact mul_le_of_le_one_right (isingWeight_pos _ _ _ _).le hsp
        calc |ampField (e0Spin n) ω' y| * _ ≤ 1 * 1 :=
              mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
          _ = 1 := mul_one 1)
  have hle_f : ∫ ω', f₂ ω' ∂(pinnedMeasure M β η r) ≤ ∫ ω', f₁ ω' ∂(pinnedMeasure M β η r) := by
    have hsub := integral_sub hf₁_int hf₂_int
    change 0 ≤ ∫ ω', (f₁ ω' - f₂ ω') ∂(pinnedMeasure M β η r) at hcorr
    linarith
  refine le_trans ?_ hle_f
  by_cases hy : y ∈ D
  · simp only [hy, ↓reduceDIte]
    have hae := pinnedMeasure_ae_ampField_on_D M β η r hr
    have heq_ae : f₂ =ᵐ[pinnedMeasure M β η r] fun _ =>
        r ⟨y, hy⟩ * isingExpect E (fun e' => β * edgeValProd r e') 0
          (fun σ => edgeSpin σ s(i, ⟨y, hy⟩)) := by
      filter_upwards [hae] with ω' hD
      dsimp [f₂]
      rw [hD ⟨y, hy⟩]
      congr 1
      have hΔ : Δ = D := Finset.insert_eq_of_mem hy
      rw [isingExpect_sub_eq_of_finset_eq hΔ β (ampField (e0Spin n) ω') i.1 y hiΔ hyΔ]
      have hJ_eq : JSub β (ampField (e0Spin n) ω') D = fun e' : Sym2 D => β * edgeValProd r e' := by
        ext e'; refine Sym2.ind (fun u v => ?_) e'
        simp only [JSub, embeddedCoupling, Sym2.map_mk, Sym2.lift_mk, edgeValProd, hD u, hD v]
        ring
      rw [hJ_eq]
      rfl
    rw [integral_congr_ae heq_ae, integral_const, probReal_univ, one_smul]
  · simp only [hy, ↓reduceDIte]
    refine integral_nonneg fun ω' => mul_nonneg (abs_nonneg _) ?_
    have hJ_nn : ∀ e ∈ internalEdgesSub Δ, 0 ≤ JSub β (ampField (e0Spin n) ω') Δ e := fun e _ =>
      Sym2.ind (fun u v => mul_nonneg (mul_nonneg hβ.le (abs_nonneg _)) (abs_nonneg _)) e
    exact ising_edgeSpin_mean_nonneg (internalEdgesSub Δ) _ hJ_nn s(⟨i.1, hiΔ⟩, ⟨y, hyΔ⟩)

private lemma elong_deriv_eq_neighbor_sum {d n : ℕ} [NeZero n] (D : Finset (Site d))
    (β : ℝ) (r : D → ℝ) (hr : ∀ x : D, 0 < r x ∧ r x < 1) (i : D)
    (ω_ext : Config d n) (τ : D → Bool) (ω' : Config d n)
    (h_in : ∀ x : D, spinDot (e0Spin n) (ω' x.1) = isingSpin (τ x) * r x)
    (h_out : ∀ y ∉ D, ω' y = ω_ext y) :
    ((∑ e ∈ internalEdgesSub D,
        (β * edgeProdD1 id (fun _ => (1 : ℝ)) i r e) * edgeSpin τ e) +
      bdryFieldVec β D ω_ext i 0 * isingSpin (τ i)) =
    β * ∑ y ∈ nnNeighbors i.1,
      (spinDot (e0Spin n) (ω' i.1) / r i) * spinDot (e0Spin n) (ω' y) := by
  have hi_div : spinDot (e0Spin n) (ω' i.1) / r i = isingSpin (τ i) := by
    rw [h_in i, mul_div_cancel_right₀ _ (hr i).1.ne']
  have h1 : (∑ e ∈ internalEdgesSub D,
      (β * edgeProdD1 id (fun _ => (1 : ℝ)) i r e) * edgeSpin τ e) =
      ∑ y ∈ nnNeighbors i.1,
        if hy : y ∈ D then
          β * ((spinDot (e0Spin n) (ω' i.1) / r i) * spinDot (e0Spin n) (ω' y))
        else 0 := by
    have hcomm : (∑ e ∈ internalEdgesSub D,
        (β * edgeProdD1 id (fun _ => (1 : ℝ)) i r e) * edgeSpin τ e) =
        ∑ e ∈ internalEdgesSub D, edgeProdD1 id (fun _ => (1 : ℝ)) i r e * (β * edgeSpin τ e) :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hcomm, sum_internalEdgesSub_edgeProdD1_id]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ D
    · simp only [hy, ↓reduceDIte, edgeSpin_mk, hi_div, h_in ⟨y, hy⟩]; ring
    · simp only [hy, ↓reduceDIte]
  have h2 : bdryFieldVec β D ω_ext i 0 * isingSpin (τ i) =
      ∑ y ∈ nnNeighbors i.1,
        if hy : y ∈ D then 0
        else β * ((spinDot (e0Spin n) (ω' i.1) / r i) * spinDot (e0Spin n) (ω' y)) := by
    rw [bdryFieldVec_apply, mul_comm (β * _) _, Finset.mul_sum, Finset.mul_sum]
    have hsdiff : nnNeighbors i.1 \ D = (nnNeighbors i.1).filter (fun y => ¬ y ∈ D) := by
      ext y; simp [Finset.mem_sdiff]
    rw [hsdiff, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ D
    · simp [hy]
    · simp only [hy, not_false_eq_true, ↓reduceIte, ↓reduceDIte, hi_div, ← h_out y hy,
        ← spinDot_e0Spin]
      ring
  rw [h1, h2, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : y ∈ D <;> simp [hy]

end ConcreteAmplitudeModelsAndTarget
end FKProof
end XYHeisenberg
