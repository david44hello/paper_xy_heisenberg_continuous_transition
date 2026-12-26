-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.ProjectionMoments

/-! Equality of length laws by stochastic order and equal second moments. -/

@[expose] public section
noncomputable section
open MeasureTheory Classical Filter Topology
open scoped ENNReal
namespace XYHeisenberg.Axial

variable {d : ℕ} {β : ℝ} {D : Finset (Site d)}

variable {μ η : Measure (Config d 3)}

def lengthsAt (D : Finset (Site d)) (s : Config d 3) := qField (D.restrict s)

lemma length_range (s : D → Spin 3) (i : D) :
    qField s i ∈ Set.Icc (0:ℝ) 1 :=
  ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))⟩

lemma q_square (s : D → Spin 3) (i : D) : (qField s i)^2 = 1 - ((s i : Vec 3) 0)^2 := by
  apply Real.sq_sqrt
  nlinarith [idSpin3_norm_sq (s i),sq_nonneg ((s i : Vec 3) 1),sq_nonneg ((s i : Vec 3) 2)]

lemma lengthsAt_cont (D : Finset (Site d)) : Continuous (lengthsAt D) :=
  continuous_q.comp (continuous_pi fun i => continuous_apply i.1)

lemma lengthsAt_ae (ν : Measure (Config d 3)) (D : Finset (Site d)) :
    ∀ᵐ q ∂ν.map (lengthsAt D), ∀ i, 0 ≤ q i ∧ q i ≤ 1 := by
  have hm : MeasurableSet {q : D → ℝ | ∀ i, 0 ≤ q i ∧ q i ≤ 1} := by
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun i => measurableSet_Icc.preimage (measurable_pi_apply i)
  apply (ae_map_iff (lengthsAt_cont D).measurable.aemeasurable hm).mpr
  exact Eventually.of_forall fun s i => length_range _ _

lemma second_length [IsProbabilityMeasure η] (he : Isotropic η) (i : D) :
    ∫ q, (q i)^2 ∂η.map (lengthsAt D) = 1 - 1/3 := by
  rw [integral_map (f := fun q : D → ℝ => (q i)^2) (lengthsAt_cont D).measurable.aemeasurable
    ((continuous_apply i).pow 2).aestronglyMeasurable]
  have hc : Continuous (fun s : Config d 3 => ((s i.1 : Vec 3) 0)^2) :=
    ((coordinate_cont i 0).comp (show Continuous (D.restrict : Config d 3 → (D → Spin 3))
      from continuous_pi fun j => continuous_apply j.1)).pow 2
  have h (s : Config d 3) : (lengthsAt D s i)^2 = 1 - ((s i.1 : Vec 3) 0)^2 := q_square _ _
  simp_rw [h]
  rw [integral_sub (integrable_const _) (hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)),he.second_moment i.1]
  simp

theorem common_lengths (H : Reference β μ) (hη : IsZeroFieldGibbsState β η)
    (hT : TransverseBound β η (idBasisSpin 0)) (hi : Isotropic η) : SameLengths η μ := by
  have : IsProbabilityMeasure η := hη.1
  have : IsProbabilityMeasure μ := H.gibbs.1
  obtain ⟨u,hu⟩ := H.hc
  intro D P hP
  have hc := lengthsAt_cont D
  have : IsProbabilityMeasure (η.map (lengthsAt D)) := idIsProb_map hc.measurable
  have : IsProbabilityMeasure (μ.map (lengthsAt D)) := idIsProb_map hc.measurable
  change (∫ s, P (lengthsAt D s) ∂η) = ∫ s, P (lengthsAt D s) ∂μ
  rw [← integral_map hc.measurable.aemeasurable hP.aestronglyMeasurable,
    ← integral_map hc.measurable.aemeasurable hP.aestronglyMeasurable]
  refine integral_eq_of_stoch_le_of_sq_eq _ _ (lengthsAt_ae η D) (lengthsAt_ae μ D) ?_
    (fun i => (second_length hi i).trans (second_length H.isotropic i).symm) P hP
  intro f hf hm
  rw [integral_map hc.measurable.aemeasurable hf.aestronglyMeasurable,
      integral_map hc.measurable.aemeasurable hf.aestronglyMeasurable]
  have h := transverse_q_stoch_le d 3 H.hd (Or.inr rfl) u β H.hβ hu μ H.gibbs H.stat
    η (idBasisSpin 0) hT D hf hm
  simpa only [lengthsAt,qField,Finset.restrict,ampField,sqrtComp,sq_abs,spinDot_idBasisSpin] using! h

lemma abs_first (s : D → Spin 3) (i : D) :
    sqrtComp (qField s i) = |(s i : Vec 3) 0| := by
  unfold sqrtComp
  rw [q_square,sub_sub_cancel,Real.sqrt_sq_eq_abs]

lemma abs_mean (ν : Measure (Config d 3)) (f : (D → ℝ) → ℝ) :
    mean ν (fun p => f (fun i => |p i|)) (idBasisSpin 0) =
      ev ν ((fun q : D → ℝ => f (fun i => sqrtComp (q i))) ∘ qField) := by
  unfold mean ev
  simp only [Function.comp_apply,projection,spinDot_idBasisSpin,abs_first]

theorem common_absolute (H : Reference β μ) (hi : Isotropic η) (he : SameLengths η μ)
    {f : (D → ℝ) → ℝ} (hf : Continuous f) (a : Spin 3) :
    mean η (fun p => f (fun i => |p i|)) a = mean μ (fun p => f (fun i => |p i|)) a := by
  have hc : Continuous (fun p : D → ℝ => f (fun i => |p i|)) :=
    hf.comp (continuous_pi fun i => (continuous_apply i).abs)
  rw [hi D _ hc a (idBasisSpin 0), H.isotropic D _ hc a (idBasisSpin 0),
    abs_mean,abs_mean]
  exact he D _ (hf.comp (continuous_pi fun i => Real.continuous_sqrt.comp
    (continuous_const.sub ((continuous_apply i).pow 2))))

end XYHeisenberg.Axial
