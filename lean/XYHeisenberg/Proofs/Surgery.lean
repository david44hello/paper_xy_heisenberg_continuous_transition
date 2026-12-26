-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.LocalLaw
public import XYHeisenberg.Proofs.CapMass

/-! One-step local extension, followed by induction over the displacement. -/

noncomputable section
open MeasureTheory Classical
open scoped ENNReal
namespace XYHeisenberg.Surgery

variable {d n : ℕ} {β : ℝ}

private lemma compare_on_set {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (f g : X → ℝ≥0∞)
    {U : Set X} (hm : MeasurableSet U)
    {c C : ℝ} (hc : 0 < c) (hU : ENNReal.ofReal c ≤ μ U)
    {K : ℕ} (hK : C ≤ c * K)
    (h : ∀ x y, y ∈ U → f x ≤ ENNReal.ofReal C * g y) :
    (∫⁻ x, f x ∂μ) ≤ K * ∫⁻ y, g y ∂μ := by
  have ht (x : X) : f x ≤ K * ∫⁻ y, g y ∂μ := by
    apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top).mp
    have hle := ENNReal.ofReal_le_ofReal hK
    rw [ENNReal.ofReal_mul hc.le,ENNReal.ofReal_natCast] at hle
    calc
      _ = f x * ENNReal.ofReal c := mul_comm _ _
      _ ≤ f x * μ U := mul_le_mul_right hU _
      _ = ∫⁻ _ in U, f x ∂μ := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ y in U, ENNReal.ofReal C * g y ∂μ := setLIntegral_mono' hm (h x)
      _ = ENNReal.ofReal C * ∫⁻ y in U, g y ∂μ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ (ENNReal.ofReal c * K) * ∫⁻ y, g y ∂μ := by
        apply mul_le_mul' hle
        simpa using (lintegral_mono_set (μ := μ) (f := g) (Set.subset_univ U))
      _ = _ := mul_assoc _ _ _
  have hu := lintegral_mono (μ := μ) (f := f) (g := fun _ => (K:ℝ≥0∞) * ∫⁻ y, g y ∂μ) ht
  simpa using hu

private lemma cap_meas {D : Finset (Site d)} (v : Spin n) :
    MeasurableSet (capProduct D v) :=
  MeasurableSet.univ_pi fun _ => measurableSet_lt measurable_const
    (continuous_spinDot.measurable.comp (measurable_const.prodMk measurable_id))

public theorem extension (d n : ℕ) [NeZero n] (hβ : 0 < β) :
    ∃ K : ℕ, ∀ η : Measure (Config d n), IsZeroFieldGibbsState β η →
      ∀ v : Spin n, Extension (fkLaw β η v) v K := by
  obtain ⟨c,hc,hcap⟩ := pair_mass d n hβ
  obtain ⟨K,hK⟩ := exists_nat_gt (charge d β / c)
  have hk : charge d β ≤ c * K := by
    rw [mul_comm]; exact (div_lt_iff₀ hc).mp hK |>.le
  refine ⟨K+1,?_⟩
  intro η hη v
  have : IsProbabilityMeasure η := hη.1
  apply extension_of_finite η v K
  intro M x w y hw
  let D : Finset (Site d) := {x,w}
  obtain ⟨B,hB,hcard⟩ := covering x w
  rw [resample_formula hη v B D (finiteCase_meas v M x w y),
      resample_formula hη v B D (event_meas v (M+2*d) w y),
      ← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_mono fun l => ?_
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_mono fun ω => ?_
  refine compare_on_set _ _ (cap_meas v) hc (hcap D Finset.card_le_two v ω) hk ?_
  intro σ τ hτ
  have hp (i : Site d) (hi : i ∈ D) : 1/2 < spinDot v (glue D τ ω i) := by
    rw [glue,dite_eq_left hi]
    exact hτ ⟨i,hi⟩ (Set.mem_univ _)
  apply draw_comparison hβ v M hw B hB hcard l _ _ (hp x (by simp [D])) (hp w (by simp [D]))
  intro i hix hiw
  simp [glue,D,hix,hiw]

/-- At inverse temperature zero almost all label arrays close every bond.
There are then no pairs to count. -/
public lemma extension_zero (d n : ℕ) :
    ∃ K : ℕ, ∀ η : Measure (Config d n), IsZeroFieldGibbsState 0 η →
      ∀ v : Spin n, Extension (fkLaw 0 η v) v K := by
  refine ⟨0,?_⟩
  intro η hη v M x w y _
  have : IsProbabilityMeasure η := hη.1
  have : IsProbabilityMeasure (iidBondLabels d) := LabelLaw.bond_probability d
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0:ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ,Real.volume_Icc,sub_zero,ENNReal.ofReal_one]⟩
  have ha (e : LatticeBond d) : ∀ᵐ l ∂iidBondLabels d, 0 ≤ l e := by
    have he : ∀ᵐ t ∂(iidBondLabels d).map (fun l => l e), 0 ≤ t := by
      rw [iidBondLabels, Measure.infinitePi_map_eval]
      exact (ae_restrict_mem measurableSet_Icc).mono fun _ ht => ht.1
    exact ae_of_ae_map (measurable_pi_apply e).aemeasurable he
  have hz : fkLaw 0 η v (event v M x y) = 0 := by
    rw [fkLaw, Measure.map_apply (LabelLaw.measurable_sample 0 v) (event_meas v M x y),
      measure_eq_zero_iff_ae_notMem]
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_all_iff.mpr ha)] with p hp
    intro hc
    have hclosed (e : LatticeBond d) : fkBonds 0 v p.1 p.2 e = false := by
      simp [fkBonds,not_lt.mpr (hp e)]
    have hn (i j : Site d) : ¬ (openBondGraph (fkBonds 0 v p.1 p.2)).Adj i j := by
      rintro (⟨a,_,h⟩|⟨a,_,h⟩) <;> simp [hclosed] at h
    have hi : InInfiniteCluster (fkBonds 0 v p.1 p.2) x := hc.1.1
    apply hi
    refine (Set.finite_singleton x).subset ?_
    rintro z ⟨path⟩
    cases path with
    | nil => exact Set.mem_singleton _
    | cons h _ => exact (hn _ _ h).elim
  rw [hz]
  exact bot_le

end XYHeisenberg.Surgery

namespace XYHeisenberg
open Filter

/-- Lemma 10.1. For XY or Heisenberg, d ≥ 3, β ≥ 0 and integer R ≥ 1, count ordered pairs
of sites at ℓ¹ distance at most R in positive and negative infinite clusters, respectively.
The expectation restricted to at most M contacts is at most C(d,n,β,R) (M+1), uniformly over
zero-field Gibbs states, axes and integers M ≥ 0. Almost surely on the finite-contact
event there are finitely many such pairs and separation holds at infinity for all R. -/
public theorem lemma_10_1_separation
    (d n : ℕ) (_hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (β : ℝ) (hβ : 0 ≤ β) :
    (∀ R : ℕ, 1 ≤ R → ∃ C : ℝ, 0 < C ∧ ∀ η : Measure (Config d n), IsZeroFieldGibbsState β η →
      ∀ (u : Spin n) (M : ℕ),
        (∫⁻ p in {p | (contacts u p).encard ≤ M},
          (({xy : Site d × Site d | oppositePair u p xy.1 xy.2 ∧
            l1Dist xy.1 xy.2 ≤ R}.encard : ℕ∞) : ℝ≥0∞) ∂fkLaw β η u) ≤
          ENNReal.ofReal C * (M + 1)) ∧
    (∀ η : Measure (Config d n), IsZeroFieldGibbsState β η → ∀ u : Spin n,
      ∀ᵐ p ∂fkLaw β η u, (contacts u p).Finite → ∀ R : ℕ, 1 ≤ R →
        {xy : Site d × Site d | oppositePair u p xy.1 xy.2 ∧ l1Dist xy.1 xy.2 ≤ R}.Finite ∧
        ∀ᶠ L : ℕ in atTop, ∀ x ∉ box L, ∀ y ∉ box L,
          oppositePair u p x y → R < l1Dist x y) := by
  have : NeZero n := ⟨by rcases hn with rfl | rfl <;> omega⟩
  apply Surgery.separation_of_extension
  rcases hβ.eq_or_lt with h | h
  · subst β; exact Surgery.extension_zero d n
  · exact Surgery.extension d n h

end XYHeisenberg
