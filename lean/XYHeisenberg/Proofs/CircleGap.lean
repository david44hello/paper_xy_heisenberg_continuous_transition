-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.CircleDensity

/-! The difference of the two squared amplitude means equals the
weighted second harmonic in the conditional angular problem. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Classical
open scoped ENNReal
namespace XYHeisenberg.Sampling
variable {d n : ℕ}

open Axial
variable {D : Finset (Site d)}

def boundedField (D : Finset (Site d)) (q : Site d → ℝ) (i : D) := clamp01 (q i.1)
def outside (β : ℝ) (D : Finset (Site d)) (q : Site d → ℝ) (i : D) :=
  β * ∑ y ∈ nnNeighbors i.1 \ D, clamp01 (q y)

lemma bounded_cont (D : Finset (Site d)) : Continuous (boundedField D) :=
  continuous_pi fun i => continuous_clamp01.comp (continuous_apply i.1)
lemma outside_cont (β : ℝ) (D : Finset (Site d)) : Continuous (outside β D) :=
  continuous_pi fun i => continuous_const.mul
    (continuous_finsetSum _ fun y _ => continuous_clamp01.comp (continuous_apply y))

def angularDensity (β : ℝ) (D : Finset (Site d)) (up : Bool) (q : Site d → ℝ) :=
  density β (boundedField D q) (outside β D q) up

lemma angularDensity_cont (β : ℝ) (D : Finset (Site d)) (up : Bool) (q : Site d → ℝ) :
    Continuous (angularDensity β D up q) :=
  density_cont β up continuous_const continuous_const continuous_id

def angularWeight (β : ℝ) (D : Finset (Site d)) (up : Bool) (q t : Site d → ℝ) :=
  angularDensity β D up q (D.restrict t)

lemma angularWeight_cont (β : ℝ) (D : Finset (Site d)) (up : Bool) :
    Continuous (Function.uncurry (angularWeight β D up)) :=
  density_cont β up ((bounded_cont D).comp continuous_fst)
    ((outside_cont β D).comp continuous_fst)
    (continuous_pi fun i => (continuous_apply i.1).comp continuous_snd)

def angularDraw (β : ℝ) (D : Finset (Site d)) (up : Bool) (q u : Site d → ℝ) :=
  CodingFKG.cubeSeqSample D (angularWeight β D up q) u

def angularSquare (β : ℝ) (D : Finset (Site d)) (up : Bool) (q u : Site d → ℝ) (x : Site d) :=
  (clamp01 (q x) * phi2Clamp (angularDraw β D up q u x))^2

lemma square_cont (β : ℝ) (D : Finset (Site d)) (up : Bool) (x : Site d) :
    Continuous (fun p : (Site d → ℝ) × (Site d → ℝ) => angularSquare β D up p.1 p.2 x) :=
  (((continuous_clamp01.comp (continuous_apply (A := fun _ : Site d => ℝ) x)).comp continuous_fst).mul
    (continuous_phi2Clamp.comp ((continuous_apply x).comp
      (CodingFKG.continuous_cubeSeqSample_param D (angularWeight_cont β D up)
        (fun _ _ => density_pos ..))))).pow 2

lemma square_bounds (β : ℝ) (D : Finset (Site d)) (up : Bool) (q u : Site d → ℝ) (x : Site d) :
    0 ≤ angularSquare β D up q u x ∧ angularSquare β D up q u x ≤ 1 := by
  refine ⟨sq_nonneg _,?_⟩
  have hp := phi2Clamp_mem_Icc (angularDraw β D up q u x)
  exact pow_le_one₀ (mul_nonneg (clamp01_nonneg _) hp.1)
    (mul_le_one₀ (clamp01_le_one _) hp.1 hp.2)

def circleW (β : ℝ) (D : Finset (Site d)) (up : Bool) (q : Site d → ℝ) (s : D → Spin 2) :=
  Real.exp (circleEnergy β (boundedField D q) (outside β D q) up s)

lemma circleW_cont (β : ℝ) (D : Finset (Site d)) (up : Bool) (q : Site d → ℝ) :
    Continuous (circleW β D up q) := Real.continuous_exp.comp (circleEnergy_cont ..)

lemma mean_square (β : ℝ) (i : D) (up : Bool) (q : Site d → ℝ) :
    (∫ u, angularSquare β D up q u i.1 ∂CodingFKG.iidQuantiles d) =
    clamp01 (q i.1)^2 * ((∫ s, circleW β D up q s * cartesian s i 0 ^ 2 ∂refMeasure D 2) /
      (∫ s, circleW β D up q s ∂refMeasure D 2)) := by
  let g := fun t : D → ℝ => phi2Clamp (t i) ^ 2
  have hg : Continuous g := (continuous_phi2Clamp.comp (continuous_apply i)).pow 2
  have hm := integrated_circle β (boundedField D q) (outside β D q) up
    ((cartesian_cont i 0).pow 2) g (fun t v w => by
      change (isingSpin (v i) * phi2Clamp (t i))^2 = _
      rw [mul_pow, isingSpin_sq, one_mul])
  have hz := integrated_circle β (boundedField D q) (outside β D q) up
    (continuous_const (y := (1 : ℝ))) (fun _ => 1) (fun _ _ _ => rfl)
  simp only [mul_one] at hz
  simp only [Pi.pow_apply] at hm
  have hb : boolMass D ^ 2 ≠ 0 := by unfold boolMass; positivity
  unfold circleW
  rw [hm, hz, mul_div_mul_left _ _ hb]
  change (∫ u, (clamp01 (q i.1) * phi2Clamp (draw D (angularDensity β D up q) u i))^2
    ∂CodingFKG.iidQuantiles d) = _
  simp_rw [mul_pow, integral_const_mul]
  exact congrArg (clamp01 (q i.1)^2 * ·)
    (draw_law (angularDensity_cont β D up q) (fun _ => density_pos ..) hg)

def axisSwap (s : D → Spin 2) : D → Spin 2 := fun i => rotateSpin (idSwapCoordIso 0 1) (s i)

lemma swap_zero (s : D → Spin 2) (i : D) : cartesian (axisSwap s) i 0 = cartesian s i 1 := by
  change (s i : Vec 2) (Equiv.swap (0 : Fin 2) 1 0) = _
  rw [Equiv.swap_apply_left]; rfl

lemma swap_one (s : D → Spin 2) (i : D) : cartesian (axisSwap s) i 1 = cartesian s i 0 := by
  change (s i : Vec 2) (Equiv.swap (0 : Fin 2) 1 1) = _
  rw [Equiv.swap_apply_right]; rfl

lemma swap_circleW (β : ℝ) (q : Site d → ℝ) (s : D → Spin 2) :
    circleW β D false q (axisSwap s) = circleW β D true q s := by
  unfold circleW circleEnergy
  simp only [Bool.false_eq_true, ↓reduceIte, swap_one, swap_zero, add_comm
    (edgeValProd (fun i => cartesian s i 1) _) (edgeValProd (fun i => cartesian s i 0) _)]

lemma swap_law {f : (D → Spin 2) → ℝ} (hf : Continuous f) :
    ∫ s, f s ∂refMeasure D 2 = ∫ s, f (axisSwap s) ∂refMeasure D 2 := by
  have hm : Measurable (axisSwap (D := D)) := measurable_pi_iff.mpr fun i =>
    (measurable_rotateSpin _).comp (measurable_pi_apply i)
  have he : (refMeasure D 2).map axisSwap = refMeasure D 2 :=
    idRefMeasure_map_rotate D (idSwapCoordIso 0 1)
  exact (congrArg (fun μ => ∫ s, f s ∂μ) he.symm).trans
    (integral_map hm.aemeasurable hf.aestronglyMeasurable)

def asCircle (θ : D → ℝ) (i : D) := idCircleSpin (θ i)

lemma asCircle_weight (β : ℝ) (q : Site d → ℝ) (θ : D → ℝ) :
    circleW β D true q (asCircle θ) =
      Real.exp (planarEnergy (internalEdgesSub D) (bond β (D.restrict q))
        (outsidePin β D q) 0 θ) := by
  unfold circleW circleEnergy planarEnergy
  congr 2
  · refine Finset.sum_congr rfl fun e _ => Sym2.ind (fun i j => ?_) e
    have he := spinDot_idCircleSpin (θ i) (θ j)
    rw [idSpinDot_two] at he
    exact congrArg (β * (boundedField D q i * boundedField D q j) * ·) he
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.zero_apply, sub_zero]
    rfl

lemma asCircle_law {f : (D → Spin 2) → ℝ} (hf : Continuous f) :
    ∫ s, f s ∂refMeasure D 2 = ∫ θ, f (asCircle θ) ∂angleProdMeasure D := by
  have hm : Measurable (asCircle (D := D)) := measurable_pi_iff.mpr fun i =>
    continuous_idCircleSpin.measurable.comp (measurable_pi_apply i)
  rw [refMeasure_two_eq_map_angle]
  exact integral_map hm.aemeasurable hf.aestronglyMeasurable

lemma square_integrable (β : ℝ) (D : Finset (Site d)) (up : Bool) (q : Site d → ℝ) (x : Site d) :
    Integrable (fun u => angularSquare β D up q u x) (CodingFKG.iidQuantiles d) := by
  refine Integrable.of_bound ((square_cont β D up x).comp
    ((continuous_const (y := q)).prodMk continuous_id)).aestronglyMeasurable 1 ?_
  refine Eventually.of_forall fun u => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (square_bounds ..).1]
  exact (square_bounds ..).2

theorem conditional_gap (β : ℝ) (i : D) (q : Site d → ℝ) :
    (∫ u, angularSquare β D true q u i.1 - angularSquare β D false q u i.1
      ∂CodingFKG.iidQuantiles d) = actualGap β i q := by
  have h₀ := circleW_cont β D false q
  have h₁ := circleW_cont β D true q
  rw [integral_sub (square_integrable ..) (square_integrable ..),
    mean_square β i true, mean_square β i false,
    swap_law (f := fun s => circleW β D false q s * cartesian s i 0 ^ 2) (h₀.mul ((cartesian_cont i 0).pow 2)), swap_law h₀]
  simp only [swap_circleW, swap_zero]
  rw [← mul_sub, ← sub_div, ← integral_sub
    (CapsProof.continuous_integrable_compact (f := fun s => circleW β D true q s * cartesian s i 0 ^ 2) (h₁.mul ((cartesian_cont i 0).pow 2)))
    (CapsProof.continuous_integrable_compact (f := fun s => circleW β D true q s * cartesian s i 1 ^ 2) (h₁.mul ((cartesian_cont i 1).pow 2))),
    asCircle_law (f := fun s => circleW β D true q s * cartesian s i 0 ^ 2 -
      circleW β D true q s * cartesian s i 1 ^ 2) ((h₁.mul ((cartesian_cont i 0).pow 2)).sub
      (h₁.mul ((cartesian_cont i 1).pow 2))), asCircle_law h₁]
  simp only [asCircle_weight, ← mul_sub]
  have he (θ : D → ℝ) : cartesian (asCircle θ) i 0 ^ 2 - cartesian (asCircle θ) i 1 ^ 2 =
      Real.cos (2 * θ i) := by
    change Real.cos (θ i)^2 - Real.sin (θ i)^2 = _
    rw [two_mul,Real.cos_add]; ring
  simp only [he]
  rfl

end XYHeisenberg.Sampling
