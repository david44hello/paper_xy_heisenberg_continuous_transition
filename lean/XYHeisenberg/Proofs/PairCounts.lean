-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.LabelLaw
public import Mathlib.MeasureTheory.Measure.Count
import all XYHeisenberg.Proofs.StationaryCluster

/-! Section 10. Counts of nearby pairs at infinity, and passage from estimates
at individual radii to a single almost-sure separation statement. -/

noncomputable section
open MeasureTheory Filter Classical
open scoped ENNReal ENat

namespace XYHeisenberg.Surgery
variable {d n : ℕ}

@[expose] public def pairs (v : Spin n) (R : ℕ) (p : FKSample d n) : Set (Site d × Site d) :=
  {xy | oppositePair v p xy.1 xy.2 ∧ l1Dist xy.1 xy.2 ≤ R}

@[expose] public def cut (v : Spin n) (M : ℕ) : Set (FKSample d n) :=
  {p | (contacts v p).encard ≤ M}

@[expose] public def expectation (ρ : Measure (FKSample d n)) (v : Spin n) (R M : ℕ) : ℝ≥0∞ :=
  ∫⁻ p in cut v M, ((pairs v R p).encard : ℝ≥0∞) ∂ρ

private lemma pair_meas (v : Spin n) (x y : Site d) :
    MeasurableSet {p : FKSample d n | oppositePair v p x y} := by
  have h (z : Site d) : Measurable (fun p : FKSample d n => spinDot v (p.1 z)) :=
    continuous_spinDot.measurable.comp
      (measurable_const.prodMk ((measurable_pi_apply z).comp measurable_fst))
  have hi (z : Site d) : MeasurableSet {p : FKSample d n | InInfiniteCluster p.2 z} :=
    (measurableSet_inInfiniteCluster z).preimage measurable_snd
  exact (hi x).inter ((measurableSet_lt measurable_const (h x)).inter
    ((hi y).inter (measurableSet_lt (h y) measurable_const)))

private lemma count_eq (A : FKSample d n → Set (Site d × Site d)) (p : FKSample d n) :
    ((A p).encard : ℝ≥0∞) =
      ∑' xy : Site d × Site d, {q | xy ∈ A q}.indicator (fun _ => (1 : ℝ≥0∞)) p := by
  have hm : MeasurableSet (A p) := (Set.to_countable _).measurableSet
  rw [← Measure.count_apply hm, ← setLIntegral_one,
    ← lintegral_indicator hm, lintegral_count]
  exact tsum_congr fun xy => by simp [Set.indicator]

private lemma count_meas (A : FKSample d n → Set (Site d × Site d))
    (ha : ∀ xy, MeasurableSet {p | xy ∈ A p}) :
    Measurable (fun p => ((A p).encard : ℝ≥0∞)) := by
  simp_rw [count_eq]
  exact Measurable.tsum fun xy => measurable_const.indicator (ha xy)

public lemma pairs_meas (v : Spin n) (R : ℕ) (x y : Site d) :
    MeasurableSet {p : FKSample d n | (x,y) ∈ pairs v R p} := by
  by_cases h : l1Dist x y ≤ R
  · simpa only [pairs, Set.mem_ofPred_eq, h, and_true] using pair_meas v x y
  · simp [pairs,h]

public lemma cut_meas (v : Spin n) (M : ℕ) : MeasurableSet (cut (d := d) v M) := by
  have hm : Measurable (fun p : FKSample d n => ((contacts v p).encard : ℝ≥0∞)) := by
    apply count_meas
    rintro ⟨x,y⟩
    by_cases h : IsNeighbor x y
    · simpa only [contacts,Set.mem_ofPred_eq,h,and_true] using pair_meas v x y
    · simp [contacts,h]
  simpa only [cut,ENat.toENNReal_le_natCast] using
    (measurableSet_le hm (measurable_const (a := (M : ℝ≥0∞))))

public lemma expected_pairs (ρ : Measure (FKSample d n)) (v : Spin n) (R M : ℕ) :
    expectation ρ v R M = ∑' x : Site d, ∑' y : Site d,
      ρ ({p | (x,y) ∈ pairs v R p} ∩ cut v M) := by
  unfold expectation
  simp_rw [count_eq (pairs v R)]
  let F (xy : Site d × Site d) (p : FKSample d n) :=
    {q | xy ∈ pairs v R q}.indicator (fun _ => (1 : ℝ≥0∞)) p
  have hF (xy : Site d × Site d) : Measurable (F xy) :=
    measurable_const.indicator (pairs_meas v R xy.1 xy.2)
  have he (xy : Site d × Site d) :
      (∫⁻ p in cut v M, F xy p ∂ρ) = ρ ({p | xy ∈ pairs v R p} ∩ cut v M) := by
    rcases xy with ⟨x,y⟩
    unfold F
    rw [lintegral_indicator (pairs_meas v R x y), setLIntegral_one,
      Measure.restrict_apply' (cut_meas v M)]
  change (∫⁻ p in cut v M, ∑' xy, F xy p ∂ρ) = _
  rw [lintegral_tsum (fun xy => (hF xy).aemeasurable)]
  simp_rw [he]
  exact ENNReal.tsum_prod (f := fun x y => ρ ({p | (x,y) ∈ pairs v R p} ∩ cut v M))

private lemma eventual_distance {v : Spin n} {p : FKSample d n} {R : ℕ}
    (hf : (pairs v R p).Finite) :
    ∀ᶠ L : ℕ in atTop, ∀ x ∉ box L, ∀ y ∉ box L,
      oppositePair v p x y → R < l1Dist x y := by
  let T := hf.toFinset
  filter_upwards [eventually_ge_atTop (T.sup (fun xy => linfNorm xy.1))] with L hL
  intro x hx y _ hxy
  by_contra! h
  have ht : (x,y) ∈ T := hf.mem_toFinset.mpr ⟨hxy,h⟩
  have hnorm : linfNorm x ≤ L :=
    (Finset.le_sup (f := fun xy => linfNorm xy.1) ht).trans hL
  apply hx
  simp only [box,Fintype.mem_piFinset,Finset.mem_Icc]
  intro i
  have hi := Finset.le_sup (s := Finset.univ) (f := fun j => (x j).natAbs) (Finset.mem_univ i)
  change (x i).natAbs ≤ linfNorm x at hi
  omega

/-- Countably many radii and cutoffs share a single full-measure event. -/
public theorem simultaneous (ρ : Measure (FKSample d n)) (v : Spin n)
    (hb : ∀ R : ℕ, 1 ≤ R → ∀ M : ℕ, expectation ρ v R M ≠ ∞) :
    ∀ᵐ p ∂ρ, (contacts v p).Finite → ∀ R : ℕ, 1 ≤ R →
      (pairs v R p).Finite ∧
      ∀ᶠ L : ℕ in atTop, ∀ x ∉ box L, ∀ y ∉ box L, oppositePair v p x y → R < l1Dist x y := by
  have h (r m : ℕ) : ∀ᵐ p ∂ρ, p ∈ cut v m → (pairs v (r+1) p).Finite := by
    have hm : Measurable (fun p : FKSample d n => ((pairs v (r+1) p).encard : ℝ≥0∞)) :=
      count_meas _ (fun xy => pairs_meas v (r+1) xy.1 xy.2)
    apply (ae_restrict_iff' (cut_meas v m)).mp
    filter_upwards [ae_lt_top hm (hb (r+1) (by omega) m)] with p hp
    by_contra hinf
    rw [Set.Infinite.encard_eq hinf, ENat.toENNReal_top] at hp
    exact lt_irrefl _ hp
  filter_upwards [ae_all_iff.mpr (fun r => ae_all_iff.mpr (h r))] with p hp
  intro hfin R hR
  obtain ⟨m,hm⟩ := hfin.exists_encard_eq_coe
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : R ≠ 0)
  have hf := hp r m hm.le
  exact ⟨hf,eventual_distance hf⟩

end XYHeisenberg.Surgery
