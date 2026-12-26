-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.FiniteTransfer
import all XYHeisenberg.Proofs.FKTools

/-! Conditional law of the spins in a finite set and the labels of a finite
bond family, with the remaining spins and labels fixed. -/

noncomputable section
open MeasureTheory Classical
open scoped ENNReal
namespace XYHeisenberg.Surgery

variable {d n : ℕ} {β : ℝ}

private lemma draw_meas (β : ℝ) (v : Spin n) (B : Finset (LatticeBond d))
    {A : Set (FKSample d n)} (hA : MeasurableSet A) :
    Measurable (fun p : Config d n × BondLabels d => draw β v B p.2 A p.1) := by
  have : IsProbabilityMeasure (iidBondLabels d) := LabelLaw.bond_probability d
  let F := fun p : (Config d n × BondLabels d) × BondLabels d =>
    (p.1.1, refresh B p.1.2 p.2)
  have hF : Measurable F := (measurable_fst.comp measurable_fst).prodMk
    ((refresh_meas B).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  exact measurable_measure_prodMk_left (ν := iidBondLabels d)
    (hF ((LabelLaw.measurable_sample β v) hA))

private lemma label_integral (β : ℝ) (v : Spin n) (B : Finset (LatticeBond d))
    {A : Set (FKSample d n)} (hA : MeasurableSet A) (ω : Config d n) :
    iidBondLabels d {r | (ω,fkBonds β v ω r) ∈ A} =
      ∫⁻ l, draw β v B l A ω ∂iidBondLabels d := by
  have : IsProbabilityMeasure (iidBondLabels d) := LabelLaw.bond_probability d
  have hm : MeasurableSet {r : BondLabels d | (ω,fkBonds β v ω r) ∈ A} :=
    measurable_prodMk_left ((LabelLaw.measurable_sample β v) hA)
  conv_lhs => rw [← refresh_law B]
  rw [Measure.map_apply (refresh_meas B) hm, Measure.prod_apply ((refresh_meas B) hm)]
  rfl

/-- Disintegration uses the DLR identity only for the original spin law.
The two label fields are independent of that law and of one another. -/
public theorem resample_formula [NeZero n] {η : Measure (Config d n)}
    (hη : IsZeroFieldGibbsState β η) (v : Spin n)
    (B : Finset (LatticeBond d)) (D : Finset (Site d))
    {A : Set (FKSample d n)} (hA : MeasurableSet A) :
    fkLaw β η v A =
      ∫⁻ l, ∫⁻ ω, ∫⁻ σ, draw β v B l A (glue D σ ω)
        ∂zeroFieldGibbsInterior β D ω ∂η ∂iidBondLabels d := by
  have : IsProbabilityMeasure η := hη.1
  have : IsProbabilityMeasure (iidBondLabels d) := LabelLaw.bond_probability d
  have hm := draw_meas β v B hA
  have hk : Measurable (zeroFieldGibbsKernel (n := n) β D) := measurable_zeroFieldGibbsKernel β D
  have hbind : η = η.bind (zeroFieldGibbsKernel β D) := by
    ext E hE
    rw [Measure.bind_apply hE hk.aemeasurable]
    exact hη.2 D E hE
  rw [fkLaw,Measure.map_apply (LabelLaw.measurable_sample β v) hA,
    Measure.prod_apply ((LabelLaw.measurable_sample β v) hA)]
  trans ∫⁻ ω, ∫⁻ l, draw β v B l A ω ∂iidBondLabels d ∂η
  · exact lintegral_congr fun ω => label_integral β v B hA ω
  rw [lintegral_lintegral_swap (f := fun ω l => draw β v B l A ω) hm.aemeasurable]
  refine lintegral_congr fun l => ?_
  have hml : Measurable (draw β v B l A) := hm.comp measurable_prodMk_right
  conv_lhs => rw [hbind]
  rw [Measure.lintegral_bind hk.aemeasurable hml.aemeasurable]
  refine lintegral_congr fun ω => ?_
  exact lintegral_map hml (continuous_glue D ω).measurable

end XYHeisenberg.Surgery
