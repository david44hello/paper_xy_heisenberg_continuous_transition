-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.SamplePolar
public import XYHeisenberg.Proofs.SampleJoint

/-! The nested sampling rule gives the exact finite-volume Gibbs law. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Classical
open scoped ENNReal
namespace XYHeisenberg.Sampling
variable {d n : ℕ}

variable {D : Finset (Site d)}

lemma kernel_test [NeZero n] {X : Type} [TopologicalSpace X]
    (β : ℝ) (D : Finset (Site d)) (v : Spin n)
    {P R : Average X} {w : X → ℝ} {z : ℝ} (h : Average.Law P R w z)
    (hr : R (fun _ => 1) = 1)
    (A : X → D → Spin n) (ha : Continuous A)
    (hp : ∀ f : (D → Spin n) → ℝ, Continuous f →
       (∫ σ, f σ ∂refMeasure D n) = P (fun p => f (A p)))
    (he : ∀ p, Real.exp (edgeEnergy β D (glue D (A p) (fun _ => v))) = w p)
    (f : (D → Spin n) → ℝ) (hf : Continuous f) :
    R (fun p => f (A p)) =
      ∫ s, f (D.restrict s) ∂zeroFieldGibbsKernel β D (fun _ => v) := by
  let E := fun σ => edgeEnergy β D (glue D σ (fun _ => v))
  have hE : Continuous E := continuous_edgeEnergy_glue β D _
  have hc : Continuous (fun s : Config d n => f (D.restrict s)) :=
    hf.comp (continuous_pi fun i => continuous_apply i.1)
  rw [zeroFieldGibbsKernel, integral_map (continuous_glue D _).measurable.aemeasurable
    hc.aestronglyMeasurable]
  have hres (σ : D → Spin n) : D.restrict (glue D σ (fun _ => v)) = σ := by
    ext i; simp [Finset.restrict,glue,i.2]
  simp_rw [hres]
  rw [zeroFieldGibbsInterior, CapsProof.tilted_refMeasure_integral_eq D E f hE hf,
    hp (fun σ => Real.exp (E σ) * f σ) ((Real.continuous_exp.comp hE).mul hf),
    hp (fun σ => Real.exp (E σ)) (Real.continuous_exp.comp hE)]
  have hz := h.test (fun _ => 1) continuous_const
  simp only [mul_one,hr] at hz
  unfold E
  simp_rw [he]
  rw [hz, h.test (fun p => f (A p)) (hf.comp ha),mul_div_cancel_left₀ _ h.pos.ne']

theorem two_kernel (β : ℝ) (D : Finset (Site d)) (up : Bool)
    (f : (D → Spin 2) → ℝ) (hf : Continuous f) :
    law2 β D up (fun p => f (assemble2 p)) =
      ∫ s, f (D.restrict s) ∂zeroFieldGibbsKernel β D (fun _ => polarWall 2 up) := by
  refine kernel_test β D (polarWall 2 up) (sample_two β D up) ?_
    assemble2 (assemble2_cont D) (fun _ h => prior_two h) (energy_two β D up) f hf
  simp [law2,Average.next,signedAvg,weightedDraw,Average.push,randoms,Average.ofMeasure]

theorem three_kernel (β : ℝ) (D : Finset (Site d)) (up : Bool)
    (f : (D → Spin 3) → ℝ) (hf : Continuous f) :
    law3 β D up (fun p => f (assemble3 p)) =
      ∫ s, f (D.restrict s) ∂zeroFieldGibbsKernel β D (fun _ => polarWall 3 up) := by
  refine kernel_test β D (polarWall 3 up) (sample_three β D up) ?_
    assemble3 (assemble3_cont D) (fun _ h => prior_three h) (energy_three β D up) f hf
  simp [law3,Average.next,signedAvg,weightedDraw,Average.push,randoms,Average.ofMeasure]

end XYHeisenberg.Sampling
