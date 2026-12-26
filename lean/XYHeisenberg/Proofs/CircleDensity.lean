-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.FlatLaw

/-! At fixed transverse lengths the two Cartesian sign systems are independent.
We retain both normalizations to identify the quadrupole expectation exactly. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Classical
open scoped ENNReal
namespace XYHeisenberg.Sampling
variable {d n : ℕ}

open Axial
variable {D : Finset (Site d)}

def componentZ (β : ℝ) (a b : D → ℝ) : ℝ :=
  isingZ (internalEdgesSub D) (fun e => β * edgeValProd a e) (fun i => b i * a i)

def componentW (β : ℝ) (a b : D → ℝ) : (D → Bool) → ℝ :=
  isingWeight (internalEdgesSub D) (fun e => β * edgeValProd a e) (fun i => b i * a i)

lemma componentZ_pos (β : ℝ) (a b : D → ℝ) : 0 < componentZ β a b :=
  isingZ_pos _ _ _

lemma componentZ_cont {X : Type*} [TopologicalSpace X] (β : ℝ) {a b : X → D → ℝ}
    (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => componentZ β (a x) (b x)) := by
  refine CapsProof.continuous_isingZ _ (fun x e => β * edgeValProd (a x) e)
    (fun x i => b x i * a x i) ?_ ?_
  · intro e _
    induction e using Sym2.inductionOn with
    | _ i j => exact continuous_const.mul (((continuous_apply i).comp ha).mul
        ((continuous_apply j).comp ha))
  · exact fun i => ((continuous_apply i).comp hb).mul ((continuous_apply i).comp ha)

def major (q t : D → ℝ) (i : D) := q i * phi2Clamp (t i)
def minor (q t : D → ℝ) (i : D) := q i * sqrtComp (phi2Clamp (t i))

def density (β : ℝ) (q b : D → ℝ) (up : Bool) (t : D → ℝ) :=
  componentZ β (major q t) (if up then b else 0) *
  componentZ β (minor q t) (if up then 0 else b)

lemma density_pos (β : ℝ) (q b : D → ℝ) (up : Bool) (t : D → ℝ) :
    0 < density β q b up t := mul_pos (componentZ_pos ..) (componentZ_pos ..)

lemma density_cont {X : Type*} [TopologicalSpace X] (β : ℝ) (up : Bool)
    {q b t : X → D → ℝ} (hq : Continuous q) (hb : Continuous b) (ht : Continuous t) :
    Continuous (fun x => density β (q x) (b x) up (t x)) := by
  have h₁ : Continuous (fun x => major (q x) (t x)) :=
    continuous_pi fun i => ((continuous_apply i).comp hq).mul
      (continuous_phi2Clamp.comp ((continuous_apply i).comp ht))
  have h₂ : Continuous (fun x => minor (q x) (t x)) :=
    continuous_pi fun i => ((continuous_apply i).comp hq).mul
      (Real.continuous_sqrt.comp (continuous_const.sub
        ((continuous_phi2Clamp.comp ((continuous_apply i).comp ht)).pow 2)))
  cases up
  · exact (componentZ_cont β h₁ continuous_const).mul (componentZ_cont β h₂ hb)
  · exact (componentZ_cont β h₁ hb).mul (componentZ_cont β h₂ continuous_const)

def cartesian (s : D → Spin 2) (i : D) (a : Fin 2) : ℝ := (s i : Vec 2) a

lemma cartesian_cont (i : D) (a : Fin 2) :
    Continuous (fun s : D → Spin 2 => cartesian s i a) := by
  simp_rw [cartesian, ← spinDot_idBasisSpin a]
  exact continuous_spinDot.comp (continuous_const.prodMk (continuous_apply i))

def circleEnergy (β : ℝ) (q b : D → ℝ) (up : Bool) (s : D → Spin 2) :=
  (∑ e ∈ internalEdgesSub D, β * edgeValProd q e *
    (edgeValProd (fun i => cartesian s i 0) e + edgeValProd (fun i => cartesian s i 1) e)) +
  ∑ i, b i * q i * cartesian s i (if up then 0 else 1)

lemma circleEnergy_cont (β : ℝ) (q b : D → ℝ) (up : Bool) :
    Continuous (circleEnergy β q b up) := by
  refine Continuous.add (continuous_finsetSum _ fun e _ => ?_)
    (continuous_finsetSum _ fun i _ => continuous_const.mul (cartesian_cont i _))
  induction e using Sym2.inductionOn with
  | _ i j => exact continuous_const.mul (((cartesian_cont i 0).mul (cartesian_cont j 0)).add
      ((cartesian_cont i 1).mul (cartesian_cont j 1)))

def quadrants (t : D → ℝ) (v w : D → Bool) (i : D) :=
  idCircleSpinFromQuad (t i) (v i) (w i)

lemma circle_split (β : ℝ) (q b : D → ℝ) (up : Bool) (t : D → ℝ) (v w : D → Bool) :
    Real.exp (circleEnergy β q b up (quadrants t v w)) =
    componentW β (major q t) (if up then b else 0) v *
    componentW β (minor q t) (if up then 0 else b) w := by
  unfold componentW isingWeight
  rw [← Real.exp_add]
  congr 1
  unfold circleEnergy isingEnergy
  rw [add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have h₀ (i : D) : cartesian (quadrants t v w) i 0 = isingSpin (v i) * phi2Clamp (t i) := rfl
  have h₁ (i : D) : cartesian (quadrants t v w) i 1 =
      isingSpin (w i) * sqrtComp (phi2Clamp (t i)) := rfl
  congr 1
  · refine Finset.sum_congr rfl fun e _ => Sym2.ind (fun i j => ?_) e
    simp only [edgeValProd, edgeSpin, Sym2.lift_mk, major, minor, h₀, h₁]
    ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    cases up <;> simp [major, minor, h₀, h₁] <;> ring

abbrev boolMass (D : Finset (Site d)) := ((2 : ℝ) ^ Fintype.card D)⁻¹

lemma integrated_circle (β : ℝ) (q b : D → ℝ) (up : Bool)
    {f : (D → Spin 2) → ℝ} (hf : Continuous f) (g : (D → ℝ) → ℝ)
    (h : ∀ t v w, f (quadrants t v w) = g t) :
    (∫ s, Real.exp (circleEnergy β q b up s) * f s ∂refMeasure D 2) =
      boolMass D ^ 2 * (∫ t, density β q b up t * g t ∂flat D) := by
  let ν := (idUniformBoolPi D).prod (idUniformBoolPi D)
  let F := fun s => Real.exp (circleEnergy β q b up s) * f s
  let Q := fun p : (D → ℝ) × (D → Bool) × (D → Bool) => quadrants p.1 p.2.1 p.2.2
  have hc : Continuous F := (Real.continuous_exp.comp (circleEnergy_cont ..)).mul hf
  have hm : Measurable Q := measurable_pi_iff.mpr fun i =>
    by
      let H := fun p : (D → ℝ) × (D → Bool) × (D → Bool) => ((p.1 i, p.2.1 i), p.2.2 i)
      have hH : Measurable H :=
        (((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))).prodMk
            ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
      exact continuous_idCircleSpinFromQuad.measurable.comp hH
  have he : refMeasure D 2 = ((flat D).prod ν).map Q := refMeasure_two_eq_map_quad_pi D
  have hi : Integrable F (refMeasure D 2) := CapsProof.continuous_integrable_compact hc
  rw [he] at hi
  change (∫ s, F s ∂refMeasure D 2) = _
  rw [he, integral_map hm.aemeasurable hc.aestronglyMeasurable,
    integral_prod (fun x => F (Q x)) (hi.comp_measurable hm), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only [F,Q,ν]
  simp_rw [circle_split, h, integral_mul_const]
  unfold componentW
  rw [integral_prod_mul, integral_idUniformBoolPi_isingWeight,
    integral_idUniformBoolPi_isingWeight]
  unfold boolMass density componentZ
  ring

end XYHeisenberg.Sampling
