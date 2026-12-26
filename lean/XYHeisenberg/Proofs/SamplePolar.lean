-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.SampleDensity

/-! Quadrant coordinates for both finite-box boundary choices. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Classical
open scoped ENNReal
namespace XYHeisenberg.Sampling
variable {d n : ℕ}

variable {D : Finset (Site d)}

def assemble2 (p : Data2 D) := quadrants p.1 p.2.1 p.2.2

def assemble3 (p : Data3 D) (i : D) :=
  idSphereSpinFromSpin2 (p.1 i) (p.2.2.1 i)
    (idCircleSpinFromQuad (p.2.1 i) (p.2.2.2.1 i) (p.2.2.2.2 i))

lemma assemble2_cont (D : Finset (Site d)) : Continuous (assemble2 (D := D)) := by
  apply continuous_pi
  intro i
  let H := fun p : Data2 D => ((p.1 i,p.2.1 i),p.2.2 i)
  have hH : Continuous H := by unfold H; fun_prop
  exact continuous_idCircleSpinFromQuad.comp hH

lemma assemble3_cont (D : Finset (Site d)) : Continuous (assemble3 (D := D)) := by
  apply continuous_pi
  intro i
  let H := fun p : Data3 D => ((p.2.1 i,p.2.2.2.1 i),p.2.2.2.2 i)
  let G := fun p : Data3 D => (p.1 i,p.2.2.1 i)
  have hH : Continuous H := by unfold H; fun_prop
  have hG : Continuous G := by unfold G; fun_prop
  exact continuous_idSphereSpinFromSpin2.comp (hG.prodMk (continuous_idCircleSpinFromQuad.comp hH))

lemma prior_two {f : (D → Spin 2) → ℝ} (hf : Continuous f) :
    ∫ σ, f σ ∂refMeasure D 2 = prior2 D (fun p => f (assemble2 p)) := by
  have hi := CapsProof.continuous_integrable_compact (μ := refMeasure D 2) hf
  have hm := (assemble2_cont D).measurable
  have he : refMeasure D 2 =
      ((flat D).prod ((idUniformBoolPi D).prod (idUniformBoolPi D))).map assemble2 :=
    refMeasure_two_eq_map_quad_pi D
  rw [he] at hi
  rw [he, integral_map hm.aemeasurable hf.aestronglyMeasurable,
    integral_prod (fun p => f (assemble2 p)) (hi.comp_measurable hm)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  exact integral_prod _ Integrable.of_finite

set_option synthInstance.maxSize 512 in
lemma prior_three {f : (D → Spin 3) → ℝ} (hf : Continuous f) :
    ∫ σ, f σ ∂refMeasure D 3 = prior3 D (fun p => f (assemble3 p)) := by
  let Q := fun p : ((D → ℝ) × (D → ℝ)) × Signs3 D => assemble3 (p.1.1,p.1.2,p.2)
  let ν := (idUniformBoolPi D).prod ((idUniformBoolPi D).prod (idUniformBoolPi D))
  have hm : Measurable Q := (assemble3_cont D).measurable.comp
    (show Measurable (fun p : ((D → ℝ) × (D → ℝ)) × Signs3 D => (p.1.1,p.1.2,p.2)) by fun_prop)
  have he : refMeasure D 3 = (((flat D).prod (flat D)).prod ν).map Q :=
    refMeasure_three_eq_map_quad_pi D
  have hi := CapsProof.continuous_integrable_compact (μ := refMeasure D 3) hf
  rw [he] at hi
  have hj : Integrable (fun p => f (Q p)) (((flat D).prod (flat D)).prod ν) := hi.comp_measurable hm
  rw [he,integral_map hm.aemeasurable hf.aestronglyMeasurable,
    integral_prod _ hj, integral_prod _ hj.integral_prod_left]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only [ν]
  rw [integral_prod _ Integrable.of_finite]
  refine integral_congr_ae (Eventually.of_forall fun b => ?_)
  exact integral_prod _ Integrable.of_finite

def polarWall (n : ℕ) [NeZero n] (up : Bool) : Spin n :=
  idBasisSpin (if up then 0 else 1)

lemma wall_self (β : ℝ) (D : Finset (Site d)) (a : Fin n) :
    bdryCoordField β D (fun _ => idBasisSpin a) a = wall β D true := by
  ext i
  rw [bdryCoordField_idBasisSpin_self]
  simp [wall,pins]

lemma wall_diff (β : ℝ) (D : Finset (Site d)) {a b : Fin n} (h : a ≠ b) :
    bdryCoordField β D (fun _ => idBasisSpin b) a = 0 :=
  funext (bdryCoordField_idBasisSpin_ne β D h)

lemma wall_pair (β : ℝ) (D : Finset (Site d)) [NeZero n] (h : (0 : Fin n) ≠ 1) (up : Bool) :
    bdryCoordField β D (fun _ => polarWall n up) 0 = wall β D up ∧
    bdryCoordField β D (fun _ => polarWall n up) 1 = wall β D (!up) := by
  cases up
  · exact ⟨wall_diff β D h,wall_self β D (1 : Fin n)⟩
  · exact ⟨wall_self β D (0 : Fin n),wall_diff β D h.symm⟩

lemma energy_two (β : ℝ) (D : Finset (Site d)) (up : Bool) (p : Data2 D) :
    Real.exp (edgeEnergy β D (glue D (assemble2 p) (fun _ => polarWall 2 up))) =
    weight2 β D up p := by
  have he := edgeEnergy_two_quad_eq β D (fun _ => polarWall 2 up) 0 p.1 p.2.1 p.2.2
  obtain ⟨h₀,h₁⟩ := wall_pair β D (by decide : (0 : Fin 2) ≠ 1) up
  simp only [Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero,h₀,h₁] at he
  unfold assemble2 quadrants
  rw [he,Real.exp_add]
  have hm : major 1 p.1 = fun i => phi2Clamp (p.1 i) := by ext; simp [major]
  have hn : minor 1 p.1 = fun i => sqrtComp (phi2Clamp (p.1 i)) := by ext; simp [minor]
  rw [weight2,hm,hn]; rfl

lemma energy_three (β : ℝ) (D : Finset (Site d)) (up : Bool) (p : Data3 D) :
    Real.exp (edgeEnergy β D (glue D (assemble3 p) (fun _ => polarWall 3 up))) =
    weight3 β D up p := by
  obtain ⟨h₀,h₁⟩ := wall_pair β D (by decide : (0 : Fin 3) ≠ 1) up
  have h₂ : bdryCoordField β D (fun _ => polarWall 3 up) 2 = 0 := by
    cases up
    · exact wall_diff β D (by decide : (2 : Fin 3) ≠ 1)
    · exact wall_diff β D (by decide : (2 : Fin 3) ≠ 0)
  unfold assemble3
  rw [edgeEnergy_three_quad_eq,h₀,h₁,h₂,Real.exp_add,Real.exp_add]
  rfl

end XYHeisenberg.Sampling
