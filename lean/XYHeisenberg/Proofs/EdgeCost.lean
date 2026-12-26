-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.Leaf

/-! The edge probabilities in the contact surgery, Section 10. -/

@[expose] public section
noncomputable section
open Classical

namespace XYHeisenberg.Surgery

variable {d n : ℕ} {β : ℝ}

/-- Probability of a single bond value at projections a,b. -/
def coin (β a b : ℝ) (openEdge : Bool) : ℝ :=
  let t := Real.exp (-2 * β * max 0 (a*b))
  if openEdge then 1 - t else t

def factor (β : ℝ) : ℝ := 2 + Real.exp (2 * β) + (1 - Real.exp (-(β/2)))⁻¹

lemma open_lower_pos (hβ : 0 < β) : 0 < 1 - Real.exp (-(β/2)) := by
  rw [sub_pos, Real.exp_lt_one_iff]
  linarith

lemma factor_ge (hβ : 0 < β) :
    2 ≤ factor β ∧ Real.exp (2*β) ≤ factor β ∧ (1 - Real.exp (-(β/2)))⁻¹ ≤ factor β := by
  have hp := inv_pos.mpr (open_lower_pos hβ)
  have he := Real.exp_pos (2*β)
  unfold factor
  constructor
  · linarith
  · constructor <;> linarith

lemma coin_range (hβ : 0 < β) (a b : ℝ) (q : Bool) :
    0 ≤ coin β a b q ∧ coin β a b q ≤ 1 := by
  have hp := Real.exp_pos (-2 * β * max 0 (a*b))
  have he : Real.exp (-2 * β * max 0 (a*b)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_max_left _ _)
  cases q <;> simp only [coin, Bool.false_eq_true, ↓reduceIte] <;> constructor <;> linarith

lemma coin_comm (β a b : ℝ) (q : Bool) : coin β a b q = coin β b a q := by
  unfold coin
  rw [mul_comm a b]

private lemma force_closed (hβ : 0 < β) (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    1 ≤ factor β * coin β a b false := by
  have hu : max 0 (a*b) ≤ 1 := by
    have h := mul_le_mul ha hb (abs_nonneg _) (by norm_num)
    rw [← abs_mul,one_mul] at h
    exact max_le (by norm_num) ((le_abs_self _).trans h)
  have he : Real.exp (-2*β) ≤ coin β a b false := by
    change _ ≤ Real.exp _
    apply Real.exp_le_exp.mpr
    nlinarith
  calc
    (1 : ℝ) = Real.exp (2*β) * Real.exp (-2*β) := by
      rw [← Real.exp_add,show 2*β + -2*β = 0 by ring, Real.exp_zero]
    _ ≤ _ := mul_le_mul (factor_ge hβ).2.1 he (Real.exp_pos _).le
      (by linarith [(factor_ge hβ).1])

private lemma force_open (hβ : 0 < β) {a b : ℝ} (ha : 1/2 < a) (hb : 1/2 < b) :
    1 ≤ factor β * coin β a b true := by
  have hp := open_lower_pos hβ
  have hu : 1/4 ≤ max 0 (a*b) :=
    le_trans (by nlinarith : (1:ℝ)/4 ≤ a*b) (le_max_right _ _)
  have h : 1 - Real.exp (-(β/2)) ≤ coin β a b true := by
    change _ ≤ 1 - Real.exp _
    exact sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith)) _
  exact (inv_mul_cancel₀ hp.ne').symm.le.trans
    (mul_le_mul (factor_ge hβ).2.2 h hp.le (by linarith [(factor_ge hβ).1]))

/-- A retained open edge requires only a factor two, even for arbitrarily
small exterior amplitude. Compare 1−t² with 2(1−t) for t = exp(−β b). -/
private lemma retain_open (hβ : 0 < β) {a a' : ℝ}
    (ha : 0 < a) (ha1 : |a| ≤ 1) (ha' : 1/2 < a') (b : ℝ) :
    coin β a b true ≤ factor β * coin β a' b true := by
  have h2 := (factor_ge hβ).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 (coin_range hβ a' b true).1)
  by_cases hb : b ≤ 0
  · have hz : coin β a b true = 0 := by
      simp [coin,max_eq_left (mul_nonpos_of_nonneg_of_nonpos ha.le hb)]
    rw [hz]
    exact mul_nonneg (by norm_num) (coin_range hβ _ _ _).1
  have hb' := lt_of_not_ge hb
  have hle : max 0 (a*b) ≤ 2 * max 0 (a'*b) := by
    rw [max_eq_right (mul_pos ha hb').le,
      max_eq_right (mul_pos (by linarith : 0 < a') hb').le]
    nlinarith [(abs_le.mp ha1).2]
  let t := Real.exp (-2 * β * max 0 (a'*b))
  have ht : t^2 ≤ Real.exp (-2 * β * max 0 (a*b)) := by
    unfold t
    rw [pow_two,← Real.exp_add,Real.exp_le_exp]
    nlinarith
  change 1 - Real.exp (-2 * β * max 0 (a*b)) ≤ 2 * (1 - t)
  nlinarith [sq_nonneg (1-t)]

def patternWeight (β : ℝ) (v : Spin n) (ω : Config d n)
    (B : Finset (LatticeBond d)) (q : B → Bool) : ℝ :=
  ∏ e : B, coin β (spinDot v (ω e.1.1)) (spinDot v (ω (second e))) (q e)

private lemma keep_one (hβ : 0 < β) {a a' b : ℝ}
    (ha : 0 < a) (ha1 : |a| ≤ 1) (ha' : 1/2 < a') (ha'1 : |a'| ≤ 1) (hb : |b| ≤ 1)
    (q : Bool) : coin β a b q ≤ factor β * coin β a' b q := by
  cases q
  · exact (coin_range hβ _ _ _).2.trans (force_closed hβ _ _ ha'1 hb)
  · exact retain_open hβ ha ha1 ha' b

lemma edge_cost (hβ : 0 < β) (v : Spin n) (x w : Site d) (ω ω' : Config d n)
    (hx : 0 < spinDot v (ω x)) (hx' : 1/2 < spinDot v (ω' x))
    (hw' : 1/2 < spinDot v (ω' w))
    (he : ∀ j, j ≠ x → j ≠ w → ω' j = ω j)
    (e : LatticeBond d) (q : BondConfig d) :
    coin β (spinDot v (ω e.1)) (spinDot v (ω (second e))) (q e) ≤
      factor β * coin β (spinDot v (ω' e.1)) (spinDot v (ω' (second e)))
        (attachLeaf x w q e) := by
  have hne : e.1 ≠ second e := by
    intro h
    have h0 := congrFun h e.2
    simp [second,unitStep] at h0
  by_cases h1 : e.1 = w
  · refine (coin_range hβ _ _ _).2.trans ?_
    by_cases h : second e = x
    · simp only [attachLeaf,h1,h,↓reduceIte,decide_true]
      exact force_open hβ hw' hx'
    · simp only [attachLeaf,h1,h,↓reduceIte,decide_false]
      exact force_closed hβ _ _ (abs_spinDot_le_one _ _) (abs_spinDot_le_one _ _)
  by_cases h2 : second e = w
  · refine (coin_range hβ _ _ _).2.trans ?_
    by_cases h : e.1 = x
    · have hxw : x ≠ w := h ▸ h1
      simp only [attachLeaf,h,hxw,h2,↓reduceIte,decide_true]
      exact force_open hβ hx' hw'
    · simp only [attachLeaf,h1,h2,h,↓reduceIte,decide_false]
      exact force_closed hβ _ _ (abs_spinDot_le_one _ _) (abs_spinDot_le_one _ _)
  rw [attachLeaf,ite_eq_right h1,ite_eq_right h2]
  by_cases h : e.1 = x
  · have hj : second e ≠ x := h ▸ hne.symm
    rw [he _ hj h2,h]
    exact keep_one hβ hx (abs_spinDot_le_one _ _) hx' (abs_spinDot_le_one _ _)
      (abs_spinDot_le_one _ _) _
  rw [he _ h h1]
  by_cases hj : second e = x
  · rw [hj, coin_comm, coin_comm β _ (spinDot v (ω' x))]
    exact keep_one hβ hx (abs_spinDot_le_one _ _) hx' (abs_spinDot_le_one _ _)
      (abs_spinDot_le_one _ _) _
  rw [he _ hj h2]
  exact le_mul_of_one_le_left (coin_range hβ _ _ _).1 (by linarith [(factor_ge hβ).1])

theorem pattern_cost (hβ : 0 < β) (v : Spin n) (x w : Site d) (ω ω' : Config d n)
    (hx : 0 < spinDot v (ω x)) (hx' : 1/2 < spinDot v (ω' x))
    (hw' : 1/2 < spinDot v (ω' w))
    (he : ∀ j, j ≠ x → j ≠ w → ω' j = ω j)
    (B : Finset (LatticeBond d)) (q : BondConfig d) :
    patternWeight β v ω B (B.restrict q) ≤
      factor β ^ B.card * patternWeight β v ω' B (B.restrict (attachLeaf x w q)) := by
  have h := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun e : B => fun _ => (coin_range hβ (spinDot v (ω e.1.1))
      (spinDot v (ω (second e))) (q e)).1)
    (fun e _ => edge_cost hβ v x w ω ω' hx hx' hw' he e q)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe] at h
  exact h

end XYHeisenberg.Surgery
