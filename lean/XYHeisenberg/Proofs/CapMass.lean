-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.Caps
import all XYHeisenberg.Proofs.PressureMag

/-! Uniform cost of requiring every spin in a pair to lie in a cap. -/

noncomputable section
open MeasureTheory Classical
open scoped ENNReal
namespace XYHeisenberg.Surgery

variable {d n : ℕ} {β : ℝ}

@[expose] public def positiveCap (v : Spin n) : Set (Spin n) := {s | 1/2 < spinDot v s}

private lemma cap_open (v : Spin n) : IsOpen (positiveCap v) :=
  isOpen_lt continuous_const (continuous_spinDot.comp (continuous_const.prodMk continuous_id))

private lemma cap_eq [NeZero n] (v u : Spin n) : uniformSpin n (positiveCap v) = uniformSpin n (positiveCap u) := by
  let R := CapsProof.householderSpinIso v u
  have hu : rotateSpin R v = u := CapsProof.rotateSpin_householderSpinIso v u
  have he : rotateSpin R ⁻¹' positiveCap u = positiveCap v := by
    ext t
    have hi : spinDot u (rotateSpin R t) = spinDot v t := by
      rw [← hu]
      exact R.inner_map_map v.1 t.1
    change (1/2 < spinDot u (rotateSpin R t)) ↔ _
    rw [hi]
    rfl
  rw [← he,← Measure.map_apply (measurable_rotateSpin R) (cap_open u).measurableSet,
    uniformSpin_map_rotateSpin]

private lemma energy_le (hβ : 0 < β) (D : Finset (Site d)) (h : D.card ≤ 2)
    (ω : Config d n) : |edgeEnergy β D ω| ≤ β * (4*d) := by
  rw [edgeEnergy,abs_mul,abs_of_pos hβ]
  apply mul_le_mul_of_nonneg_left _ hβ.le
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hc : (touchingEdges D).card ≤ 4*d := (touchingEdges_card_le D).trans
    ((Nat.mul_le_mul_left _ h).trans_eq (by ring))
  refine le_trans (b := ∑ _ ∈ touchingEdges D, (1:ℝ)) ?_ ?_
  · refine Finset.sum_le_sum fun e _ => ?_
    induction e using Sym2.inductionOn with
    | _ a b => exact abs_spinDot_le_one _ _
  · simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast hc

private lemma tilt_lower {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (f : X → ℝ) (C : ℝ) (hf : ∀ x, |f x| ≤ C)
    (hint : Integrable (fun x => Real.exp (f x)) μ) (U : Set X) :
    ENNReal.ofReal (Real.exp (-C) / Real.exp C) * μ U ≤ μ.tilted f U := by
  have hz : (∫ x, Real.exp (f x) ∂μ) ≤ Real.exp C := by
    have h := integral_mono hint (integrable_const (Real.exp C)) (fun x =>
      Real.exp_le_exp.mpr ((le_abs_self (f x)).trans (hf x)))
    simpa using h
  rw [tilted_apply,← setLIntegral_const]
  refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
  exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (neg_le_of_abs_le (hf x)))
    (integral_exp_pos hint) hz

@[expose] public def capProduct (D : Finset (Site d)) (v : Spin n) : Set (D → Spin n) :=
  Set.univ.pi fun _ => positiveCap v

/-- The lower bound is uniform over all pairs, axes and exterior configurations. -/
public theorem pair_mass (d n : ℕ) [NeZero n] (hβ : 0 < β) :
    ∃ c : ℝ, 0 < c ∧ ∀ (D : Finset (Site d)), D.card ≤ 2 → ∀ (v : Spin n) (ω : Config d n),
      ENNReal.ofReal c ≤ zeroFieldGibbsInterior β D ω (capProduct D v) := by
  let u : Spin n := CapsProof.stdSpin 0
  have hu : u ∈ positiveCap u := by
    change 1/2 < spinDot u u
    rw [spinDot,real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp u.2,one_pow]
    norm_num
  let p := (uniformSpin n).real (positiveCap u)
  have hp : 0 < p := ENNReal.toReal_pos
    (CapsProof.uniformSpin_open_pos (cap_open u) ⟨u,hu⟩).ne' (measure_ne_top _ _)
  have hp1 : p ≤ 1 := measureReal_le_one
  let C : ℝ := β * (4*d)
  refine ⟨(Real.exp (-C) / Real.exp C) * p^2,by positivity,?_⟩
  intro D hD v ω
  have hint : Integrable (fun σ => Real.exp (edgeEnergy β D (glue D σ ω))) (refMeasure D n) :=
    (Real.continuous_exp.comp (continuous_edgeEnergy_glue β D ω)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine le_trans ?_ (tilt_lower _ C (fun σ => energy_le hβ D hD (glue D σ ω)) hint (capProduct D v))
  rw [ENNReal.ofReal_mul (by positivity),capProduct,refMeasure,Measure.pi_pi,
    Finset.prod_const,Finset.card_univ,Fintype.card_coe,cap_eq v u]
  apply mul_le_mul_right
  have hpow := ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one hp.le hp1 hD)
  rw [ENNReal.ofReal_pow hp.le, ENNReal.ofReal_pow hp.le, show ENNReal.ofReal p = uniformSpin n (positiveCap u) from
    ofReal_measureReal] at hpow
  rw [ENNReal.ofReal_pow hp.le, show ENNReal.ofReal p = uniformSpin n (positiveCap u) from
    ofReal_measureReal]
  exact hpow

end XYHeisenberg.Surgery
