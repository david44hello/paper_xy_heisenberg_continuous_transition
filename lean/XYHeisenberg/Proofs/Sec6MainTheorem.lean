-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Defs.Model
public import XYHeisenberg.Proofs.Witness
public import XYHeisenberg.Proofs.PressureMag
public import XYHeisenberg.Proofs.Sec2PressureAndIR
public import XYHeisenberg.Proofs.Sec5StationaryUniqueness
public import Mathlib.Tactic

@[expose] public section

/-!
# Section 6: Conclusion of the Continuity Argument (Theorem 1.1)

Assembles `Witness` (the `β = 0` case), `PressureMag` (Lemma 2.1), `Sec2PressureAndIR`
(Lemma 2.2), and `Sec5StationaryUniqueness` (Theorem 5.1) into a complete
assembly proof of **Theorem 1.1 (`thm:main`)**.
-/

noncomputable section

open MeasureTheory Filter Topology Classical
open scoped ENNReal

namespace XYHeisenberg

section Section6

/-- Any `O(n)`-invariant probability measure on `Config d n` has zero mean spin along every
unit vector `u : Spin n`. -/
lemma integral_spinDot_eq_zero_of_isOnInvariant {d n : ℕ}
    (μ : Measure (Config d n)) [IsProbabilityMeasure μ]
    (hOn : IsOnInvariant μ) (u : Spin n) :
    ∫ ω, spinDot u (ω 0) ∂μ = 0 := by
  let R : Vec n ≃ₗᵢ[ℝ] Vec n :=
    { toLinearEquiv := LinearEquiv.neg ℝ
      norm_map' := norm_neg }
  have hinv : μ.map (rotateConfig R) = μ := hOn R
  have hmeas_rot : Measurable (rotateConfig (d := d) R) :=
    measurable_pi_iff.mpr fun x => (measurable_rotateSpin R).comp (measurable_pi_apply x)
  have hcont_dot : Continuous (fun ω : Config d n => spinDot u (ω 0)) :=
    Continuous.inner continuous_const (continuous_subtype_val.comp (continuous_apply 0))
  have h1 : ∫ ω, spinDot u (ω 0) ∂μ = ∫ ω, -(spinDot u (ω 0)) ∂μ := by
    conv_lhs => rw [← hinv]
    rw [integral_map hmeas_rot.aemeasurable hcont_dot.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    change inner ℝ (u : Vec n) (-(ω 0 : Vec n)) = -inner ℝ (u : Vec n) (ω 0 : Vec n)
    exact inner_neg_right _ _
  rw [integral_neg] at h1
  linarith

/-- At `β = 0`, `infiniteRefMeasure d n` is the unique zero-field Gibbs state (even without
stationarity). -/
theorem unique_zeroFieldGibbsState_zero (d n : ℕ) [NeZero n]
    (ν : Measure (Config d n)) (hν : IsZeroFieldGibbsState 0 ν) :
    ν = infiniteRefMeasure d n := by
  have : IsProbabilityMeasure ν := hν.1
  unfold infiniteRefMeasure
  apply Measure.eq_infinitePi
  intro Λ t ht
  have hA : MeasurableSet ((Λ : Set (Site d)).pi t) :=
    MeasurableSet.pi Λ.countable_toSet fun x _ => ht x
  rw [hν.2 Λ _ hA]
  have hker : ∀ ω : Config d n,
      zeroFieldGibbsKernel 0 Λ ω ((Λ : Set (Site d)).pi t) =
        ∏ x ∈ Λ, uniformSpin n (t x) := by
    intro ω
    unfold zeroFieldGibbsKernel
    rw [zeroFieldGibbsInterior_zero]
    have hmeas_glue : Measurable (fun σ : Λ → Spin n => glue Λ σ ω) :=
      (continuous_glue Λ ω).measurable
    rw [Measure.map_apply hmeas_glue hA]
    have hpre : (fun σ : Λ → Spin n => glue Λ σ ω) ⁻¹' ((Λ : Set (Site d)).pi t) =
        Set.univ.pi (fun x : Λ => t x.1) := by
      ext σ
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_univ, true_implies, glue]
      constructor
      · intro h x; simpa [x.2] using h x.1 x.2
      · intro h x hx; simpa [hx] using h ⟨x, hx⟩
    rw [hpre]
    unfold refMeasure
    rw [Measure.pi_pi]
    exact Finset.prod_coe_sort Λ (fun x => uniformSpin n (t x))
  simp_rw [hker]
  rw [lintegral_const, measure_univ, mul_one]

/-- **Theorem 1.1 (`thm:main`) — Complete Section 6 Assembly**:
Proves all assertions of Theorem 1.1 directly from `Witness`, `PressureMag` (Lemma 2.1),
`Sec2PressureAndIR` (Lemma 2.2), and `Sec5StationaryUniqueness` (Theorem 5.1). -/
theorem theorem_1_1_continuous_transition_proof
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (u : Spin n) :
    let βc := betaC d n u
    (∃ β : ℝ, 0 ≤ β ∧ 0 < spontaneousMag d n β u) ∧
    0 < βc ∧
    spontaneousMag d n βc u = 0 ∧
    Tendsto (fun β => spontaneousMag d n β u) (nhds βc) (nhds 0) ∧
    ∀ β : ℝ, 0 ≤ β → β ≤ βc →
      ∃ μ : Measure (Config d n),
        IsZeroFieldGibbsState β μ ∧
        IsStationary μ ∧
        IsOnInvariant μ ∧
        (∀ ν : Measure (Config d n),
          IsZeroFieldGibbsState β ν → IsStationary ν → ν = μ) ∧
        Tendsto (fun x : Site d => twoPoint μ x) cofinite (nhds 0) := by
  have : NeZero d := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  dsimp only
  obtain ⟨hpos_ex, hβc_pos, hfrom_below⟩ := lemma_2_2_from_below d n hd hn u
  -- Uniqueness, O(n)-invariance, and decay for every `0 ≤ β ≤ β_c`
  have huniq_all : ∀ β : ℝ, 0 ≤ β → β ≤ betaC d n u →
      ∃ μ : Measure (Config d n),
        IsZeroFieldGibbsState β μ ∧
        IsStationary μ ∧
        IsOnInvariant μ ∧
        (∀ ν : Measure (Config d n),
          IsZeroFieldGibbsState β ν → IsStationary ν → ν = μ) ∧
        Tendsto (fun x : Site d => twoPoint μ x) cofinite (nhds 0) := by
    intro β hβ0 hβle
    rcases eq_or_lt_of_le hβ0 with rfl | hβpos
    · -- `β = 0`: `infiniteRefMeasure d n`
      refine ⟨infiniteRefMeasure d n,
        infiniteRefMeasure_isZeroFieldGibbsState d n,
        infiniteRefMeasure_isStationary d n,
        infiniteRefMeasure_isOnInvariant d n,
        fun ν hν _ => unique_zeroFieldGibbsState_zero d n ν hν,
        ?_⟩
      have hev : ∀ᶠ (x : Site d) in cofinite, twoPoint (infiniteRefMeasure d n) x = 0 := by
        have hfin : ({x : Site d | ¬ x ≠ 0}).Finite := by
          simp
        filter_upwards [Filter.eventually_cofinite.mpr hfin] with x hx
        exact integral_spinDot_infiniteRefMeasure_ne (Ne.symm hx)
      exact tendsto_const_nhds.congr' (hev.mono fun x hx => hx.symm)
    · -- `0 < β ≤ β_c`: Lemma 2.2 + Theorem 5.1
      obtain ⟨μ, hμProb, hμStat, hμPer, hμVan, hμDecay⟩ := hfrom_below β hβpos hβle
      obtain ⟨hμG, hμOn, hμUniq⟩ :=
        theorem_5_1_stationary_uniqueness_proof d n hd hn β hβpos μ hμStat hμPer hμVan
      exact ⟨μ, hμG, hμStat, hμOn, hμUniq, hμDecay⟩
  -- For `β = β_c`, uniqueness + O(n)-invariance + Lemma 2.1 force `m(β_c) = 0`
  have hm_zero : spontaneousMag d n (betaC d n u) u = 0 := by
    obtain ⟨μ, hμG, hμStat, hμOn, hμUniq, _⟩ := huniq_all (betaC d n u) hβc_pos.le le_rfl
    have : IsProbabilityMeasure μ := hμG.1
    obtain ⟨_, η, hηG, hηStat, hηeq⟩ := lemma_2_1_spontaneousMag_max d n (betaC d n u) hβc_pos.le u
    have hημ : η = μ := hμUniq η hηG hηStat
    rw [← hηeq, hημ]
    exact integral_spinDot_eq_zero_of_isOnInvariant μ hμOn u
  -- Continuity `lim_{β → β_c} m(β) = 0` from USC + nonnegativity + `m(β_c) = 0` + `0 < β_c`
  have hm_cont : Tendsto (fun β => spontaneousMag d n β u) (nhds (betaC d n u)) (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have husc := lemma_2_1_spontaneousMag_usc d n u (betaC d n u) hβc_pos.le ε (by linarith)
    have hmem_Ici : Set.Ici (0 : ℝ) ∈ nhds (betaC d n u) :=
      Filter.mem_of_superset (Ioi_mem_nhds hβc_pos) (fun x hx => hx.le)
    have husc_nhds : ∀ᶠ (β : ℝ) in nhds (betaC d n u), spontaneousMag d n β u < ε := by
      rw [eventually_nhdsWithin_iff] at husc
      filter_upwards [husc, hmem_Ici] with β hβ1 hβ2
      exact hβ1 hβ2
    filter_upwards [husc_nhds, hmem_Ici] with β hlt hβ0
    have hnn : 0 ≤ spontaneousMag d n β u := spontaneousMag_nonneg d n β hβ0 u
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    exact hlt
  exact ⟨hpos_ex, hβc_pos, hm_zero, hm_cont, huniq_all⟩

end Section6

end XYHeisenberg
