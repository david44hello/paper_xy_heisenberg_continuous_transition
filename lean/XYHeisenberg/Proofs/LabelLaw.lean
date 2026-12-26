-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Defs.Later
public import Mathlib.InformationTheory.KullbackLeibler.Basic

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Classical InformationTheory
open scoped ENNReal

namespace XYHeisenberg

variable {d n : ℕ}

namespace LabelLaw

private instance unitProbability :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  constructor
  rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

theorem bond_probability (d : ℕ) : IsProbabilityMeasure (iidBondLabels d) := by
  unfold iidBondLabels
  infer_instance

theorem site_probability (d : ℕ) : IsProbabilityMeasure (iidSiteLabels d) := by
  unfold iidSiteLabels
  infer_instance

/-- Every finite set of edge labels has the product uniform distribution. -/
theorem bond_marginal (D : Finset (LatticeBond d)) :
    (iidBondLabels d).map D.restrict =
      Measure.pi (fun _ : D => volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  Measure.infinitePi_map_restrict _

theorem site_marginal (D : Finset (Site d)) :
    (iidSiteLabels d).map D.restrict =
      Measure.pi (fun _ : D => Measure.infinitePi
        (fun _ : ℕ => volume.restrict (Set.Icc (0 : ℝ) 1))) :=
  Measure.infinitePi_map_restrict _

theorem measurable_sample (β : ℝ) (u : Spin n) :
    Measurable (fun p : Config d n × BondLabels d => (p.1, fkBonds β u p.1 p.2)) := by
  apply measurable_fst.prodMk
  apply measurable_pi_iff.mpr
  intro e
  let a := fun p : Config d n × BondLabels d => spinDot u (p.1 e.1)
  let b := fun p : Config d n × BondLabels d => spinDot u (p.1 (e.1 + unitStep e.2))
  have hm (x : Site d) : Measurable (fun p : Config d n × BondLabels d =>
      spinDot u (p.1 x)) :=
    continuous_spinDot.measurable.comp
      (measurable_const.prodMk ((measurable_pi_apply x).comp measurable_fst))
  have ha : Measurable a := hm _
  have hb : Measurable b := hm _
  let good := fun p : Config d n × BondLabels d => 0 < a p * b p ∧
    p.2 e < 1 - Real.exp (-2 * β * |a p| * |b p|)
  have hgood : MeasurableSet {p | good p} :=
    (measurableSet_lt measurable_const (ha.mul hb)).inter
      (measurableSet_lt ((measurable_pi_apply e).comp measurable_snd)
        (measurable_const.sub (((measurable_const.mul (continuous_abs.measurable.comp ha)).mul (continuous_abs.measurable.comp hb)).exp)))
  have hid : (fun p : Config d n × BondLabels d => fkBonds β u p.1 p.2 e) =
      (fun p => if good p then true else false) := by
    funext p
    change decide (good p) = _
    by_cases h : good p <;> simp [h]
  rw [hid]
  exact Measurable.ite hgood measurable_const measurable_const

theorem fk_probability (β : ℝ) (η : Measure (Config d n)) [IsProbabilityMeasure η] (u : Spin n) :
    IsProbabilityMeasure (fkLaw β η u) := by
  have : IsProbabilityMeasure (iidBondLabels d) := bond_probability d
  constructor
  rw [fkLaw, Measure.map_apply (measurable_sample β u) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

theorem fk_spin_marginal (β : ℝ) (η : Measure (Config d n)) [IsProbabilityMeasure η] (u : Spin n) :
    (fkLaw β η u).map Prod.fst = η := by
  have : IsProbabilityMeasure (iidBondLabels d) := bond_probability d
  rw [fkLaw, Measure.map_map measurable_fst (measurable_sample β u)]
  change (η.prod (iidBondLabels d)).map Prod.fst = η
  rw [Measure.map_fst_prod, measure_univ, one_smul]

end LabelLaw

/-- Bound and nonemptiness for the supremum in the patch definition. -/
theorem patchTV_range (D : Finset (Site d)) (η μ : Measure (Config d n))
    [IsProbabilityMeasure η] [IsProbabilityMeasure μ] : patchTV D η μ ∈ Set.Icc (0 : ℝ) 1 := by
  have h : Measurable (D.restrict : Config d n → (D → Spin n)) :=
    measurable_pi_iff.mpr fun x => measurable_pi_apply x.1
  have : IsProbabilityMeasure (η.map D.restrict) := by
    constructor
    rw [Measure.map_apply h MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have : IsProbabilityMeasure (μ.map D.restrict) := by
    constructor
    rw [Measure.map_apply h MeasurableSet.univ, Set.preimage_univ, measure_univ]
  let S := {r : ℝ | ∃ A : Set (D → Spin n), MeasurableSet A ∧
    r = |(η.map D.restrict).real A - (μ.map D.restrict).real A|}
  have hn : (0 : ℝ) ∈ S := ⟨∅, MeasurableSet.empty, by simp⟩
  have hb : ∀ r ∈ S, r ≤ 1 := by
    rintro _ ⟨A, _, rfl⟩
    exact abs_sub_le_iff.mpr
      ⟨(sub_le_self _ measureReal_nonneg).trans measureReal_le_one,
       (sub_le_self _ measureReal_nonneg).trans measureReal_le_one⟩
  exact ⟨le_csSup ⟨1, hb⟩ hn, csSup_le ⟨0, hn⟩ hb⟩

end XYHeisenberg
