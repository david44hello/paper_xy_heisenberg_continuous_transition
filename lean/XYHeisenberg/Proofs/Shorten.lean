-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.PairCounts

@[expose] public section

noncomputable section

open MeasureTheory Filter Classical
open scoped ENNReal ENat

namespace XYHeisenberg.Surgery

variable {d n : ℕ}

/-- Count pairs of a fixed displacement. No translation invariance is needed. -/
def event (v : Spin n) (M : ℕ) (x y : Site d) : Set (FKSample d n) :=
  {p | oppositePair v p x y} ∩ cut v M

def along (ρ : Measure (FKSample d n)) (v : Spin n) (M : ℕ) (z : Site d) : ℝ≥0∞ :=
  ∑' x, ρ (event v M x (x+z))

/-- Local comparison needed for the induction. When w is already in the negative
infinite color there is a contact at x,w. Otherwise extend the positive color
from x to w, at the cost of at most 2d additional contacts. -/
def Extension (ρ : Measure (FKSample d n)) (v : Spin n) (K : ℕ) : Prop :=
  ∀ (M : ℕ) (x w y : Site d), IsNeighbor x w →
    ρ (event v M x y) ≤ ρ (event v M x w) + K * ρ (event v (M + 2*d) w y)

def length (z : Site d) : ℕ := ∑ i, (z i).natAbs

lemma distance (x z : Site d) : l1Dist x (x+z) = length z := by
  unfold l1Dist length
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]
  omega

private lemma eq_of_len_zero {z : Site d} (h : length z = 0) : z = 0 := by
  funext i
  have hle : (z i).natAbs ≤ length z := Finset.single_le_sum
    (f := fun j => (z j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  change z i = 0
  omega

private lemma smaller {z : Site d} (hz : z ≠ 0) :
    ∃ e, length e = 1 ∧ length (z-e) + 1 = length z := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
  change z i ≠ 0 at hi
  let e : Site d := fun j => if j = i then (if z i < 0 then -1 else 1) else 0
  have hs : ∀ j : Fin d, ((z-e) j).natAbs + (e j).natAbs = (z j).natAbs := by
    intro j
    by_cases h : j = i
    · subst j
      by_cases hneg : z i < 0
      · change ((z i) - e i).natAbs + (e i).natAbs = _
        rw [show e i = -1 by simp [e,hneg]]
        omega
      · change ((z i) - e i).natAbs + (e i).natAbs = _
        rw [show e i = 1 by simp [e,hneg]]
        omega
    · simp [e,h]
  have he : length e = 1 := by
    unfold length
    rw [Finset.sum_eq_single i]
    · simp only [e,ite_eq_left rfl]; split <;> rfl
    · intro j _ h; simp [e,h]
    · simp
  exact ⟨e,he,by rw [← he]; unfold length; rw [← Finset.sum_add_distrib]; exact
    Finset.sum_congr rfl fun j _ => hs j⟩

lemma sum_displacements (ρ : Measure (FKSample d n)) (v : Spin n) (R M : ℕ) :
    expectation ρ v R M = ∑' z : Site d, if length z ≤ R then along ρ v M z else 0 := by
  rw [expected_pairs]
  have he (x : Site d) :
      (∑' y, ρ ({p | (x,y) ∈ pairs v R p} ∩ cut v M)) =
      ∑' z : Site d, if length z ≤ R then ρ (event v M x (x+z)) else 0 := by
    rw [← (Equiv.addLeft x).tsum_eq
      (fun y => ρ ({p | (x,y) ∈ pairs v R p} ∩ cut v M))]
    refine tsum_congr fun z => ?_
    change ρ ({p | (x,x+z) ∈ pairs v R p} ∩ cut v M) = _
    by_cases hz : length z ≤ R <;> simp [pairs, distance, hz, event]
  simp_rw [he]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun z => ?_
  by_cases hz : length z ≤ R <;> simp [hz,along]

lemma contacts_bound (ρ : Measure (FKSample d n)) [IsProbabilityMeasure ρ]
    (v : Spin n) (M : ℕ) : expectation ρ v 1 M ≤ M := by
  have hsub (p : FKSample d n) : pairs v 1 p ⊆ contacts v p := by
    rintro ⟨x,y⟩ ⟨hxy,hd⟩
    change l1Dist x y ≤ 1 at hd
    refine ⟨hxy, ?_⟩
    change l1Dist x y = 1
    by_contra h
    have he : length (y-x) = 0 := by
      rw [← distance x, add_sub_cancel]
      omega
    have hx := sub_eq_zero.mp (eq_of_len_zero he)
    subst y
    exact (lt_asymm hxy.2.1 hxy.2.2.2)
  unfold expectation
  calc
    _ ≤ ∫⁻ _ in cut v M, (M : ℝ≥0∞) ∂ρ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (cut_meas v M)] with p hp
      exact ENat.toENNReal_le_natCast.mpr ((Set.encard_le_encard (hsub p)).trans hp)
    _ ≤ _ := by
      rw [setLIntegral_const]
      exact mul_le_of_le_one_right' prob_le_one

lemma neighbor_bound (ρ : Measure (FKSample d n)) [IsProbabilityMeasure ρ]
    (v : Spin n) (M : ℕ) {e : Site d} (he : length e = 1) :
    along ρ v M e ≤ M := by
  have h := contacts_bound ρ v M
  rw [sum_displacements] at h
  exact (show along ρ v M e ≤ ∑' z : Site d, if length z ≤ 1 then along ρ v M z else 0 from
    by simpa only [he, le_refl, ite_true] using
      ENNReal.le_tsum (f := fun z : Site d => if length z ≤ 1 then along ρ v M z else 0) e).trans h

lemma along_step {ρ : Measure (FKSample d n)} [IsProbabilityMeasure ρ]
    {v : Spin n} {K : ℕ} (h : Extension ρ v K) (M : ℕ)
    (z e : Site d) (he : length e = 1) :
    along ρ v M z ≤ M + K * along ρ v (M + 2*d) (z-e) := by
  have heq : (∑' x : Site d, ρ (event v (M+2*d) (x+e) (x+z))) =
      along ρ v (M+2*d) (z-e) := by
    unfold along
    rw [← (Equiv.addRight e).tsum_eq (fun x => ρ (event v (M+2*d) x (x+(z-e))))]
    refine tsum_congr fun x => ?_
    change _ = ρ (event v (M+2*d) (x+e) (x+e+(z-e)))
    rw [show x+e+(z-e) = x+z by abel]
  have hsum := ENNReal.tsum_le_tsum
    (fun x : Site d => h M x (x+e) (x+z) ((distance x e).trans he))
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, heq] at hsum
  exact hsum.trans (add_le_add (neighbor_bound ρ v M he) le_rfl)

def scale (d K : ℕ) : ℕ → ℕ
  | 0 => 1
  | R+1 => 1 + K * scale d K R * (2*d + 1)

lemma scale_pos (d K R : ℕ) : 0 < scale d K R := by
  cases R <;> rw [scale] <;> omega

lemma along_bound {ρ : Measure (FKSample d n)} [IsProbabilityMeasure ρ]
    {v : Spin n} {K : ℕ} (h : Extension ρ v K) (R M : ℕ)
    (z : Site d) (hz : length z ≤ R) :
    along ρ v M z ≤ (scale d K R : ℝ≥0∞) * (M + 1) := by
  have hzero (m : ℕ) : along ρ v m 0 = 0 := by
    have hempty (x : Site d) : event (d := d) v m x x = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro p ⟨hp,_⟩
      exact lt_asymm hp.2.1 hp.2.2.2
    simp [along,hempty]
  by_cases he : z = 0
  · rw [he,hzero]; exact bot_le
  induction R generalizing z M with
  | zero => exact (he (eq_of_len_zero (Nat.eq_zero_of_le_zero hz))).elim
  | succ R ih =>
    obtain ⟨e,he',hs⟩ := smaller he
    refine (along_step h M z e he').trans ?_
    have hred : along ρ v (M+2*d) (z-e) ≤
        (scale d K R : ℝ≥0∞) * ((M+2*d : ℕ)+1 : ℝ≥0∞) := by
      by_cases hze : z-e = 0
      · rw [hze,hzero]; exact bot_le
      · exact ih (M+2*d) (z-e) (by omega) hze
    refine (add_le_add le_rfl (mul_le_mul_right hred (K : ℝ≥0∞))).trans ?_
    have hn : M + K * (scale d K R * (M + 2*d + 1)) ≤ scale d K (R+1) * (M+1) := by
      rw [scale]
      nlinarith [Nat.zero_le (K * scale d K R * (2*d) * M)]
    exact_mod_cast hn

lemma expectation_bound {ρ : Measure (FKSample d n)} [IsProbabilityMeasure ρ]
    {v : Spin n} {K : ℕ} (h : Extension ρ v K) (R M : ℕ) :
    expectation ρ v R M ≤ ((box (d := d) R).card : ℝ≥0∞) *
      (scale d K R * (M + 1)) := by
  rw [sum_displacements]
  have hzero (z : Site d) (hz : z ∉ box R) :
      (if length z ≤ R then along ρ v M z else 0) = 0 := by
    refine ite_eq_right ?_
    intro he
    apply hz
    simp only [box,Fintype.mem_piFinset,Finset.mem_Icc]
    intro i
    have hi : (z i).natAbs ≤ length z :=
      Finset.single_le_sum (f := fun j => (z j).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    omega
  rw [tsum_eq_sum hzero]
  calc
    _ ≤ ∑ _z ∈ box (d := d) R, (scale d K R : ℝ≥0∞) * (M+1) := by
      apply Finset.sum_le_sum
      intro z _
      split
      · exact along_bound h R M z ‹_›
      · exact bot_le
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

theorem separation_of_extension (d n : ℕ) (β : ℝ)
    (h : ∃ K : ℕ, ∀ η : Measure (Config d n), IsZeroFieldGibbsState β η →
      ∀ v : Spin n, Extension (fkLaw β η v) v K) :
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
  obtain ⟨K,hK⟩ := h
  have bound (R M : ℕ) (η : Measure (Config d n)) (hg : IsZeroFieldGibbsState β η)
      (u : Spin n) :
      expectation (fkLaw β η u) u R M ≤
        ((box (d := d) R).card : ℝ≥0∞) * (scale d K R * (M + 1)) := by
    have : IsProbabilityMeasure η := hg.1
    have : IsProbabilityMeasure (fkLaw β η u) := LabelLaw.fk_probability β η u
    exact expectation_bound (hK η hg u) R M
  constructor
  · intro R _
    have hpos : 0 < (box (d := d) R).card :=
      Finset.card_pos.mpr ⟨0,by simp [box]⟩
    have hc := scale_pos d K R
    refine ⟨((box (d := d) R).card : ℝ) * (scale d K R : ℝ), by positivity, ?_⟩
    intro η hg u M
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast, mul_assoc]
    exact bound R M η hg u
  · intro η hg u
    exact simultaneous _ _ (fun R _ M => ne_top_of_le_ne_top (by finiteness) (bound R M η hg u))

end XYHeisenberg.Surgery
