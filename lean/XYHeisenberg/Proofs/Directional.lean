-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.Interfaces
public import Mathlib.InformationTheory.KullbackLeibler.Basic

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Classical InformationTheory
open scoped ENNReal

namespace XYHeisenberg

variable {d n : ℕ}

/-! Section 12. Scalar form of the normal-difference estimates.
All constants below are uniform in the dimension of the quadratic form. -/

namespace NormalDirection

def delta : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, a => a
  | k+1, a => fun m => delta k a m - delta k a (m+1)

lemma delta_add_order (a : ℕ → ℝ) (k l : ℕ) :
    delta (k+l) a = delta k (delta l a) := by
  induction k with
  | zero => simp [delta]
  | succ k ih => funext m; simp only [Nat.succ_add, delta, ih]

lemma delta_sub (a b : ℕ → ℝ) (k m : ℕ) :
    delta k (fun t => a t - b t) m = delta k a m - delta k b m := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih => simp only [delta, ih]; ring

lemma delta_mul (c : ℝ) (a : ℕ → ℝ) (k m : ℕ) :
    delta k (fun t => c * a t) m = c * delta k a m := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih => simp only [delta, ih, mul_sub]

lemma delta_bound {a : ℕ → ℝ} {B : ℝ} (hb : ∀ m, |a m| ≤ B) (k m : ℕ) :
    |delta k a m| ≤ 2 ^ k * B := by
  induction k generalizing m with
  | zero => simpa [delta] using hb m
  | succ k ih =>
    rw [delta, pow_succ]
    exact (abs_sub _ _).trans ((add_le_add (ih m) (ih (m+1))).trans_eq (by ring))

lemma first_nonneg {a : ℕ → ℝ} {B : ℝ} (hb : ∀ m, |a m| ≤ B)
    (hconv : ∀ m, 0 ≤ delta 2 a m) (m : ℕ) : 0 ≤ a m - a (m+1) := by
  by_contra! h
  let r := a (m+1) - a m
  have hr : 0 < r := by unfold r; linarith
  have hinc : ∀ s : ℕ, r ≤ a (m+s+1) - a (m+s) := by
    intro s
    induction s with
    | zero => simp [r]
    | succ s ih =>
      have h0 := hconv (m+s)
      simp only [delta] at h0
      change r ≤ a (m+s+1+1) - a (m+s+1)
      linarith
  have hlow : ∀ s : ℕ, a m + s * r ≤ a (m+s) := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      change a m + (↑(s+1 : ℕ) : ℝ) * r ≤ a (m+s+1)
      rw [Nat.cast_add, Nat.cast_one]
      linarith [hinc s]
  obtain ⟨s, hs⟩ := exists_nat_gt ((B - a m) / r)
  have ht := (div_lt_iff₀ hr).mp hs
  linarith [(abs_le.mp (hb (m+s))).2, hlow s]

lemma delta_nonneg {a : ℕ → ℝ} {B : ℝ} (hb : ∀ m, |a m| ≤ B)
    (heven : ∀ l m, 0 ≤ delta (2*l) a m) (k m : ℕ) : 0 ≤ delta k a m := by
  rcases Nat.even_or_odd k with h | h
  · obtain ⟨l, rfl⟩ := h
    rw [← two_mul]
    exact heven l m
  · obtain ⟨l, rfl⟩ := h
    change 0 ≤ delta (2*l) a m - delta (2*l) a (m+1)
    apply first_nonneg (delta_bound hb (2*l))
    intro t
    rw [← delta_add_order, show 2 + 2*l = 2*(l+1) by omega]
    exact heven _ _

def coeff : ℕ → ℝ
  | 0 => 1
  | k+1 => 2 ^ (k+1) * coeff k

lemma coeff_pos (k : ℕ) : 0 < coeff k := by
  induction k with
  | zero => simp [coeff]
  | succ k ih => rw [coeff]; positivity

lemma decreasing {a : ℕ → ℝ} (hn : ∀ k m, 0 ≤ delta k a m) (k : ℕ) :
    Antitone (delta k a) :=
  antitone_nat_of_succ_le fun m => sub_nonneg.mp (hn (k+1) m)

lemma sum_lower {a : ℕ → ℝ} (hn : ∀ k m, 0 ≤ delta k a m) (k r s : ℕ) :
    (s : ℝ) * delta (k+1) a (r+s) ≤ delta k a r - delta k a (r+s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h := decreasing hn (k+1) (Nat.le_succ (r+s))
    have hh := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) s)
    change (↑(s+1 : ℕ) : ℝ) * delta (k+1) a (r+s+1) ≤ delta k a r - delta k a (r+s+1)
    rw [Nat.cast_add, Nat.cast_one]
    change delta (k+1) a (r+s+1) ≤ _ at h
    change (s : ℝ) * delta (k+1) a (r+s+1) ≤ _ at hh
    have hstep : delta (k+1) a (r+s) = delta k a (r+s) - delta k a (r+s+1) := rfl
    linarith

lemma half_step {a : ℕ → ℝ} (hn : ∀ k m, 0 ≤ delta k a m) (k m : ℕ) :
    (m + 1 : ℝ) * delta (k+1) a m ≤ 2 * delta k a (m/2) := by
  let r := m/2
  let s := m-r
  have hrs : r+s=m := by unfold s r; omega
  have hm : (m : ℝ) + 1 ≤ 2 * ((s : ℝ) + 1) := by
    exact_mod_cast (show m + 1 ≤ 2 * (s+1) by unfold s r; omega)
  have h := sum_lower hn k r s
  rw [hrs] at h
  have hrest : delta (k+1) a m ≤ delta k a m :=
    sub_le_self _ (hn k (m+1))
  change _ ≤ 2 * delta k a r
  linarith [mul_le_mul_of_nonneg_right hm (hn (k+1) m)]

/-- A bounded sequence whose even alternating differences are nonnegative
has the same property at every order, with a power bound from its first value. -/
theorem scalar_estimate {a : ℕ → ℝ} {B : ℝ} (hb : ∀ m, |a m| ≤ B)
    (heven : ∀ l m, 0 ≤ delta (2*l) a m) (k m : ℕ) :
    |delta k a m| * (m + 1 : ℝ)^k ≤ coeff k * a 0 := by
  have hn := delta_nonneg hb heven
  rw [abs_of_nonneg (hn k m)]
  induction k generalizing m with
  | zero =>
    rw [pow_zero, coeff, one_mul, mul_one]
    exact decreasing hn 0 (Nat.zero_le m)
  | succ k ih =>
    have he : (m : ℝ) + 1 ≤ 2 * (((m/2 : ℕ) : ℝ) + 1) := by
      exact_mod_cast (show m + 1 ≤ 2 * (m/2 + 1) by omega)
    have hmul := mul_le_mul (half_step hn k m) (pow_le_pow_left₀ (by positivity) he k)
      (by positivity) (mul_nonneg (by norm_num) (hn k (m/2)))
    rw [pow_succ, coeff, pow_succ]
    rw [mul_pow] at hmul
    linarith only [hmul, mul_le_mul_of_nonneg_left (ih (m/2))
      (show (0 : ℝ) ≤ 2 * 2^k by positivity)]

private lemma dot_add (x y h : Site d) :
    latticeDot (x + y) h = latticeDot x h + latticeDot y h := by
  simp [latticeDot, add_mul, Finset.sum_add_distrib]

private lemma dot_sub (x y h : Site d) :
    latticeDot (x - y) h = latticeDot x h - latticeDot y h := by
  simp [latticeDot, sub_mul, Finset.sum_sub_distrib]

private lemma dot_nsmul (s : ℕ) (x h : Site d) :
    latticeDot (s • x) h = (s : ℤ) * latticeDot x h := by
  simp [latticeDot, Finset.mul_sum, mul_assoc]

private lemma normal_info {h : Site d} (hn : ReflectionNormal h) :
    (latticeDot h h = 1 ∨ latticeDot h h = 2) ∧ ∃ i, (h i).natAbs = 1 := by
  have hs : ∀ (a : ℤ) (i : Fin d) (z : Site d),
      latticeDot (a • unitStep i) z = a * z i := by
    intro a i z
    simp [latticeDot, unitStep]
  rcases hn with ⟨i, rfl | rfl⟩ | ⟨i,j,hij,s,t,h₁,h₂,rfl⟩
  · exact ⟨Or.inl (by simp [latticeDot,unitStep]),i,by simp [unitStep]⟩
  · exact ⟨Or.inl (by simp [latticeDot,unitStep]),i,by simp [unitStep]⟩
  · refine ⟨Or.inr ?_,i,by simp [unitStep,hij,h₁]⟩
    rw [dot_add, hs, hs]
    have es : s = -1 ∨ s = 1 := by omega
    have et : t = -1 ∨ t = 1 := by omega
    rcases es with rfl | rfl <;> rcases et with rfl | rfl <;>
      norm_num [unitStep,hij, Ne.symm hij]

private lemma reflect_step {h : Site d} (hn : ReflectionNormal h) (x : Site d) :
    reflectedSite h (x+h) = reflectedSite h x - h := by
  have he : 2 * latticeDot (x+h) h / latticeDot h h =
      2 * latticeDot x h / latticeDot h h + 2 := by
    rw [dot_add]
    rcases (normal_info hn).1 with ht | ht <;> rw [ht] <;> omega
  unfold reflectedSite
  rw [he, add_smul, two_smul]
  abel

def quad (G : Site d → ℝ) (h : Site d) {N : ℕ}
    (y : Fin N → Site d) (c : Fin N → ℝ) (m : ℕ) : ℝ :=
  ∑ i, ∑ j, c i * c j * G (y j - reflectedSite h (y i) + m • h)

lemma double_quad (G : Site d → ℝ) {h : Site d} (hn : ReflectionNormal h)
    {N : ℕ} (y : Fin N → Site d) (c : Fin N → ℝ) :
    delta 2 (quad G h y c) =
      quad G h (Fin.append y (fun i => y i + h)) (Fin.append c (fun i => -c i)) := by
  funext m
  have h1 (i j : Fin N) :
      y j + h - reflectedSite h (y i) + m • h =
        y j - reflectedSite h (y i) + (m+1) • h := by rw [succ_nsmul]; abel
  have h2 (i j : Fin N) :
      y j - (reflectedSite h (y i) - h) + m • h =
        y j - reflectedSite h (y i) + (m+1) • h := by rw [succ_nsmul]; abel
  have h3 (i j : Fin N) :
      y j + h - (reflectedSite h (y i) - h) + m • h =
        y j - reflectedSite h (y i) + (m+1+1) • h := by rw [succ_nsmul, succ_nsmul]; abel
  simp only [delta, quad, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    reflect_step hn, h1, h2, h3, neg_mul, mul_neg, Finset.sum_neg_distrib,
    Finset.sum_add_distrib]
  ring

lemma even_nonneg {G : Site d → ℝ} (hrp : ReflectionBound G)
    {h : Site d} (hn : ReflectionNormal h) {N : ℕ} (y : Fin N → Site d)
    (hy : ∀ i, 0 ≤ latticeDot (y i) h) (c : Fin N → ℝ) (l m : ℕ) :
    0 ≤ delta (2*l) (quad G h y c) m := by
  induction l generalizing N with
  | zero => simpa only [mul_zero, delta, quad] using hrp h hn m N y hy c
  | succ l ih =>
    rw [Nat.mul_succ, delta_add_order, double_quad G hn y c]
    apply ih
    intro i
    cases i using Fin.addCases with
    | left j => simpa only [Fin.append_left] using hy j
    | right j =>
      rw [Fin.append_right, dot_add]
      have := hy j
      rcases (normal_info hn).1 with hl | hl <;> omega

lemma quad_bounded {G : Site d → ℝ} (hb : ∀ x, |G x| ≤ 1)
    (h : Site d) {N : ℕ} (y : Fin N → Site d) (c : Fin N → ℝ) (m : ℕ) :
    |quad G h y c m| ≤ ∑ i, ∑ j, |c i * c j| := by
  unfold quad
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hb _)

lemma polar_bound {G : Site d → ℝ} (hb : ∀ x, |G x| ≤ 1)
    (hs : ReflectionSymmetry G) (hrp : ReflectionBound G)
    {h : Site d} (hn : ReflectionNormal h) (a b : Site d)
    (ha : 0 ≤ latticeDot a h) (hb' : 0 ≤ latticeDot b h)
    {M : ℝ} (h₁ : |G (a - reflectedSite h a)| ≤ M)
    (h₂ : |G (b - reflectedSite h b)| ≤ M) (k m : ℕ) :
    |delta k (fun s => G (b - reflectedSite h a + s • h)) m| * (m + 1 : ℝ)^k ≤
      coeff k * M := by
  let y : Fin 2 → Site d := ![a,b]
  let pos := quad G h y ![(1 : ℝ),1]
  let neg := quad G h y ![(1 : ℝ),-1]
  let f := fun s : ℕ => G (b - reflectedSite h a + s • h)
  have hy : ∀ i, 0 ≤ latticeDot (y i) h := by
    intro i
    fin_cases i
    · exact ha
    · exact hb'
  have heq : (fun t => pos t - neg t) = (fun t => 4 * f t) := by
    funext t
    have sym := hs h hn t a b
    simp [pos, neg, quad, y, f, Fin.sum_univ_two] at sym ⊢
    linarith only [sym]
  have hsum : pos 0 + neg 0 = 2 * (G (a - reflectedSite h a) + G (b - reflectedSite h b)) := by
    simp [pos, neg, quad, y, Fin.sum_univ_two]
    ring
  have mp := scalar_estimate (quad_bounded hb h y ![(1 : ℝ),1])
    (even_nonneg hrp hn y hy _) k m
  have mn := scalar_estimate (quad_bounded hb h y ![(1 : ℝ),-1])
    (even_nonneg hrp hn y hy _) k m
  change |delta k pos m| * _ ≤ coeff k * pos 0 at mp
  change |delta k neg m| * _ ≤ coeff k * neg 0 at mn
  have hx : 4 * |delta k f m| ≤ |delta k pos m| + |delta k neg m| := by
    have h := abs_sub (delta k pos m) (delta k neg m)
    rw [← delta_sub, heq, delta_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h
    exact h
  have hu : pos 0 + neg 0 ≤ 4 * M := by
    linarith [le_trans (le_abs_self _) h₁, le_trans (le_abs_self _) h₂]
  change |delta k f m| * _ ≤ _
  linarith only [mp, mn, mul_le_mul_of_nonneg_left hu (coeff_pos k).le,
    mul_le_mul_of_nonneg_right hx (by positivity : (0 : ℝ) ≤ (m+1 : ℝ)^k)]

private lemma delta_translate (G : Site d → ℝ) (h x : Site d) (k m : ℕ) :
    delta k (fun t => G (x + t • h)) m = (-1:ℝ)^k * normalDiff h k G (x + m • h) := by
  induction k generalizing m with
  | zero => simp [delta, normalDiff]
  | succ k ih =>
    simp only [delta, ih, normalDiff, succ_nsmul, ← add_assoc, pow_succ]
    ring

private lemma reflect_multiple {h : Site d} (hn : ReflectionNormal h) (p : ℕ) :
    reflectedSite h (p • h) = -(p • h) := by
  induction p with
  | zero => simp [reflectedSite, latticeDot]
  | succ p ih => rw [succ_nsmul, reflect_step hn, ih]; abel

private lemma diagonal_large {h : Site d} (hn : ReflectionNormal h) (p : ℕ)
    (y : Site d) (hy : (p : ℤ) * latticeDot h h ≤ latticeDot y h) :
    2 * p ≤ linfNorm (y - reflectedSite h y) := by
  let q := 2 * latticeDot y h / latticeDot h h
  have hq : 2 * (p : ℤ) ≤ q := by
    unfold q
    rcases (normal_info hn).1 with ht | ht
    · rw [ht] at hy ⊢
      simp only [mul_one, Int.ediv_one] at hy ⊢
      omega
    · rw [ht] at hy ⊢
      rw [Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
      omega
  obtain ⟨i, hi⟩ := (normal_info hn).2
  have hdiag : y - reflectedSite h y = q • h := sub_sub_cancel y _
  rw [hdiag]
  have hx : ((q • h) i).natAbs ≤ linfNorm (q • h) :=
    Finset.le_sup (f := fun j => ((q • h) j).natAbs) (Finset.mem_univ i)
  have he : (q • h) i = q * h i := by simp
  rw [he, Int.natAbs_mul, hi, mul_one] at hx
  omega

theorem normal_estimates (G : Site d → ℝ)
    (hb : ∀ z, |G z| ≤ 1) (hs : ReflectionSymmetry G) (hrp : ReflectionBound G) :
    NormalEstimates G := by
  intro k
  have hck := coeff_pos k
  refine ⟨coeff k * 32^k, by positivity, ?_⟩
  intro R hr x h hn hx M _ hM
  let p := R / 32
  let a := p • h
  let b := x - (2*p) • h
  have hp : 32*p ≤ R ∧ R < 32*(p+1) := by unfold p; omega
  have hrad : R ≤ 32*(2*p) := by omega
  have ha : (p : ℤ) * latticeDot h h ≤ latticeDot a h := by
    rw [show a = p • h from rfl, dot_nsmul]
  have hb' : (p : ℤ) * latticeDot h h ≤ latticeDot b h := by
    unfold b
    rw [dot_sub, dot_nsmul]
    rcases (normal_info hn).1 with ht | ht <;> rw [ht] <;> omega
  have h0 : 0 ≤ (p : ℤ) * latticeDot h h := by
    rcases (normal_info hn).1 with ht | ht <;> rw [ht] <;> omega
  have hdiag (y : Site d) (hy : (p : ℤ) * latticeDot h h ≤ latticeDot y h) :
      |G (y - reflectedSite h y)| ≤ M :=
    hM _ (hrad.trans (Nat.mul_le_mul_left 32 (diagonal_large hn p y hy)))
  have hmain := polar_bound hb hs hrp hn a b (h0.trans ha) (h0.trans hb')
    (hdiag a ha) (hdiag b hb') k p
  have hid : b - reflectedSite h a + p • h = x := by
    unfold b a
    rw [reflect_multiple hn, two_mul, add_smul]
    abel
  rw [delta_translate, hid, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at hmain
  have hR : (R : ℝ) ≤ 32 * ((p : ℝ)+1) := by exact_mod_cast hp.2.le
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hR k)
    (abs_nonneg _)).trans ?_
  rw [mul_pow]
  linarith only [mul_le_mul_of_nonneg_left hmain (show (0 : ℝ) ≤ 32^k by positivity)]

end NormalDirection
end XYHeisenberg
