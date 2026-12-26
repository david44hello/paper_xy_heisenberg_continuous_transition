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

/-! A real-variable alternative to the cutoff and Parseval argument in Section 12.
On a forward-invariant region, bound mixed differences at successively finer
dyadic scales. The error in doubling a word of length m has order m+1.
Above order d*k a letter occurs at least k+1 times, so pure estimates suffice.
-/

namespace Mixed

abbrev Word (d : ℕ) := List (Fin d)

def diff (v : Fin d → Site d) (s : ℕ) : Word d → (Site d → ℝ) → Site d → ℝ
  | [], f => f
  | i :: w, f => fun x => diff v s w f (x + s • v i) - diff v s w f x

variable {v : Fin d → Site d} {s : ℕ} {f : Site d → ℝ} {P : Site d → Prop}

def Forward (v : Fin d → Site d) (P : Site d → Prop) : Prop :=
  ∀ x, P x → ∀ i t, P (x + (t : ℕ) • v i)

lemma commute (v : Fin d → Site d) (s : ℕ) (w : Word d)
    (f : Site d → ℝ) (a x : Site d) :
    diff v s w (fun z => f (z + a) - f z) x = diff v s w f (x + a) - diff v s w f x := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    simp only [diff, ih]
    rw [add_right_comm x (s • v i) a]
    ring

lemma perm {w u : Word d} (h : w.Perm u) : diff v s w f = diff v s u f := by
  induction h with
  | nil => rfl
  | cons i h ih => funext x; simp only [diff, ih]
  | swap a b w =>
    funext x
    simp only [diff]
    rw [add_right_comm x (s • v b) (s • v a)]
    ring
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

lemma append (v : Fin d → Site d) (s : ℕ) (w u : Word d) (f : Site d → ℝ) :
    diff v s (w ++ u) f = diff v s w (diff v s u f) := by
  induction w with
  | nil => rfl
  | cons i w ih => funext x; simp only [List.cons_append, diff, ih]

lemma crude (hp : Forward v P) (w : Word d) {B : ℝ}
    (hb : ∀ x, P x → |f x| ≤ B) (x : Site d) (hx : P x) :
    |diff v s w f x| ≤ 2 ^ w.length * B := by
  induction w generalizing x with
  | nil => simpa [diff] using hb x hx
  | cons i w ih =>
    simp only [diff, List.length_cons, pow_succ]
    exact (abs_sub _ _).trans
      ((add_le_add (ih _ (hp x hx i s)) (ih x hx)).trans_eq (by ring))

/-- A doubling error with an undoubled suffix u. The suffix lets the induction
move the leading letter from the doubled word to the input function. -/
lemma doubling (hp : Forward v P) (w u : Word d) {E : ℝ} (he : 0 ≤ E)
    (hb : ∀ a : Word d, a.length = w.length + u.length + 1 →
      ∀ x, P x → |diff v s a f x| ≤ E) (x : Site d) (hx : P x) :
    |2 ^ w.length * diff v s w (diff v s u f) x -
      diff v (2 * s) w (diff v s u f) x| ≤
      (w.length : ℝ) * 2 ^ w.length * E := by
  induction w generalizing u x with
  | nil => simp [diff]
  | cons i w ih =>
    let a := s • v i
    have ha := hp x hx i s
    have hi := ih (i :: u) (fun b h => hb b (by simp only [List.length_cons] at *; omega))
    let g := diff v s u f
    let t := fun z => 2 ^ w.length * diff v s w (diff v s (i :: u) f) z -
      diff v (2 * s) w (diff v s (i :: u) f) z
    have hb' := hb (w ++ i :: i :: u) (by simp; omega) x hx
    have hstep : (2 * s) • v i = a + a := by simp [two_mul, add_smul, a]
    have hid :
        2 ^ (i :: w).length * diff v s (i :: w) g x -
          diff v (2 * s) (i :: w) g x =
        (t (x + a) + t x) - 2 ^ w.length * diff v s (w ++ i :: i :: u) f x := by
      rw [append, show diff v s w (diff v s (i :: i :: u) f) x =
          diff v s w (diff v s (i :: u) f) (x + a) -
          diff v s w (diff v s (i :: u) f) x from
        commute v s w (diff v s (i :: u) f) a x]
      simp only [t, g, List.length_cons, pow_succ, diff, commute, hstep, a, ← add_assoc]
      ring
    rw [show diff v s u f = g from rfl, hid]
    have hlast : |2 ^ w.length * diff v s (w ++ i :: i :: u) f x| ≤ 2 ^ w.length * E := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ w.length)]
      exact mul_le_mul_of_nonneg_left hb' (by positivity)
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add (hi _ ha) (hi _ hx))) hlast).trans ?_)
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, pow_succ]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 2 ^ w.length by positivity) he]

lemma pure_stride (hp : Forward v P) (i : Fin d) (k : ℕ) {C : ℝ}
    (hb : ∀ x, P x → |normalDiff (v i) k f x| ≤ C) (x : Site d) (hx : P x) :
    |diff v s (List.replicate k i) f x| ≤ (s : ℝ) ^ k * C := by
  induction k generalizing f x with
  | zero => simpa [diff, normalDiff] using hb x hx
  | succ k ih =>
    let g := fun z => f (z + v i) - f z
    have id' : ∀ (r : ℕ) (y : Site d), normalDiff (v i) r g y =
        normalDiff (v i) r f (y + v i) - normalDiff (v i) r f y := by
      intro r
      induction r with
      | zero => intro y; rfl
      | succ r hr => intro y; simp only [normalDiff, hr]
    have hg : ∀ z, P z → |normalDiff (v i) k g z| ≤ C :=
      fun z hz => by rw [id']; exact hb z hz
    let F := diff v s (List.replicate k i) f
    have h1 : ∀ y, P y → |F (y + v i) - F y| ≤ (s : ℝ)^k * C := by
      intro y hy
      rw [show F (y + v i) - F y = diff v s (List.replicate k i) g y from
        (commute v s _ f (v i) y).symm]
      exact ih hg y hy
    have hsum : ∀ r : ℕ, |F (x + r • v i) - F x| ≤ r * ((s : ℝ)^k * C) := by
      intro r
      induction r with
      | zero => simp
      | succ r hr =>
        rw [succ_nsmul, ← add_assoc, Nat.cast_succ]
        exact (abs_sub_le _ (F (x + r • v i)) _).trans
          ((add_le_add (h1 _ (hp x hx i r)) hr).trans_eq (by ring))
    rw [List.replicate_succ, diff, pow_succ]
    exact (hsum s).trans_eq (by ring)

lemma long_word (w : Word d) (k : ℕ) (hl : d * k < w.length) :
    ∃ i : Fin d, ∃ a : Word d, w.Perm (a ++ List.replicate (k+1) i) := by
  have total : ∑ i : Fin d, w.count i = w.length := by
    clear hl
    induction w with
    | nil => simp
    | cons j w ih =>
      simp only [List.count_cons, beq_iff_eq, Finset.sum_add_distrib, ih, List.length_cons]
      simp
  have hex : ∃ i : Fin d, k < w.count i := by
    by_contra! hall
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hall i)
    simp only [total, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
    omega
  obtain ⟨i, hi⟩ := hex
  let u := List.replicate (k+1) i
  refine ⟨i, w.diff u, List.perm_iff_count.mpr ?_⟩
  intro j
  rw [List.count_append, List.count_diff]
  change w.count j = w.count j - u.count j + u.count j
  apply (Nat.sub_add_cancel _).symm
  by_cases h : i = j
  · subst j; simpa [u] using hi
  · simp [u, List.count_replicate, h]

def Interpolation (d k m : ℕ) (a : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (v : Fin d → Site d) (P : Site d → Prop), Forward v P →
    ∀ (f : Site d → ℝ) (B R : ℝ), 0 ≤ B → 0 < R →
    (∀ x, P x → |f x| ≤ B) →
    (∀ i x, P x → |normalDiff (v i) (k+1) f x| * R ^ (k+1) ≤ B) →
    ∀ (j s : ℕ), 0 < s → (2 : ℝ) ^ j * s ≤ R →
    ∀ w : Word d, w.length = m → ∀ x, P x →
      |diff v s w f x| ≤ C * B * a j

def rate (k : ℕ) : ℝ := 3 / (4 * 2 ^ k)

private lemma rate_pos (k : ℕ) : 0 < rate k := by unfold rate; positivity

private lemma top_order (d k m : ℕ) (hl : d * k < m) :
    Interpolation d k m (fun j => rate k ^ j) := by
  refine ⟨2 ^ m, by positivity, ?_⟩
  intro v P hp f B R hb hr _ htop j s hs hscale w hw x hx
  obtain ⟨i, u, hu⟩ := long_word w k (hw.symm ▸ hl)
  have hlen : u.length ≤ m := by
    have h := hu.length_eq
    simp only [List.length_append, List.length_replicate] at h
    omega
  have hrate : ((2 : ℝ) ^ (k+1))⁻¹ ≤ rate k := by
    unfold rate
    rw [pow_succ]
    field_simp
    norm_num
  have hbound : (s : ℝ) ^ (k+1) * (B / R ^ (k+1)) ≤ B * rate k ^ j := by
    have hs' : (s : ℝ) / R ≤ ((2 : ℝ) ^ j)⁻¹ := by
      rw [div_le_iff₀ hr, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      rwa [mul_comm]
    calc
      _ = B * ((s : ℝ) / R) ^ (k+1) := by rw [div_pow]; ring
      _ ≤ B * (((2 : ℝ) ^ j)⁻¹) ^ (k+1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs' _) hb
      _ = B * (((2 : ℝ) ^ (k+1))⁻¹) ^ j := by rw [inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm j]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrate _) hb
  have hsmall : ∀ y, P y →
      |diff v s (List.replicate (k+1) i) f y| ≤ B * rate k ^ j := by
    intro y hy
    apply le_trans _ hbound
    exact pure_stride hp i _ (fun z hz => (le_div_iff₀ (by positivity)).2 (htop i z hz)) y hy
  rw [perm hu, append, mul_assoc]
  exact (crude hp u hsmall x hx).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) hlen) (mul_nonneg hb (pow_nonneg (rate_pos k).le _)))

private lemma down_step (d k m : ℕ) (a : ℕ → ℝ) (ha : a 0 = 1)
    (hgap : ∀ j, a j + (rate k) ^ j / 4 ≤ 2 ^ m * a (j+1))
    (hh : Interpolation d k (m+1) (fun j => rate k ^ j)) :
    Interpolation d k m a := by
  obtain ⟨D, hd, hD⟩ := hh
  let C : ℝ := 2 ^ m + 4 * m * 2 ^ m * D
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C, hc, ?_⟩
  intro v P hp f B R hb hr h0 htop j
  induction j with
  | zero =>
    intro s _ _ w hw x hx
    rw [ha, mul_one]
    exact (crude hp w h0 x hx).trans (mul_le_mul_of_nonneg_right
      (by unfold C; rw [hw]; exact le_add_of_nonneg_right (by positivity)) hb)
  | succ j ih =>
    intro s hs hscale w hw x hx
    have hbig : (2 : ℝ) ^ j * ((2 * s : ℕ) : ℝ) ≤ R := by
      push_cast
      rwa [← mul_assoc, ← pow_succ]
    have hlarge := ih (2*s) (by omega) hbig w hw x hx
    have hpos := rate_pos k
    have herr := doubling (s := s) (f := f) hp w [] (E := D * B * rate k ^ (j+1))
      (by positivity) (fun b h => hD v P hp f B R hb hr h0 htop (j+1) s hs hscale b
        (by simpa [hw] using h)) x hx
    simp only [diff, hw] at herr
    have hbound := (abs_sub_le (2 ^ m * diff v s w f x) (diff v (2*s) w f x) 0)
    rw [sub_zero, sub_zero, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2^m)] at hbound
    apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < 2^m)
    refine hbound.trans ((add_le_add herr hlarge).trans ?_)
    have hr1 : rate k ≤ 1 := by
      unfold rate
      rw [div_le_iff₀ (by positivity)]
      linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k)]
    have aux : (m : ℝ) * 2 ^ m * D * rate k ≤ C / 4 := by
      have hl := mul_le_of_le_one_right (by positivity : (0 : ℝ) ≤ m * 2^m * D) hr1
      unfold C
      linarith [show (0 : ℝ) < 2^m by positivity]
    have h1 := mul_le_mul_of_nonneg_right aux (show 0 ≤ B * rate k ^ j by positivity)
    have h2 := mul_le_mul_of_nonneg_left (hgap j) (show 0 ≤ C * B by positivity)
    rw [pow_succ]
    linarith only [h1, h2]

private lemma high_orders (d k m : ℕ) (hm : k < m) :
    Interpolation d k m (fun j => rate k ^ j) := by
  by_cases h : d * k < m
  · exact top_order d k m h
  apply down_step d k m _ (pow_zero _)
  · intro j
    have hx : (3 : ℝ) / 2 ≤ 2 ^ m * rate k := by
      calc
        _ = 2 ^ (k+1) * rate k := by unfold rate; rw [pow_succ]; field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hm) (rate_pos k).le
    rw [pow_succ]
    have hp : 0 ≤ rate k ^ j := pow_nonneg (rate_pos k).le _
    linarith [mul_le_mul_of_nonneg_right hx hp]
  · exact high_orders d k (m + 1) (by omega)
termination_by d * k + 1 - m
decreasing_by omega

theorem interpolate (d k : ℕ) :
    Interpolation d k k (fun j => 2 * ((2 : ℝ)^k)⁻¹ ^ j - rate k ^ j) := by
  apply down_step d k k _ (by norm_num) _ (high_orders d k (k+1) (by omega))
  intro j
  have h : (2 : ℝ)^k * rate k = 3/4 := by unfold rate; field_simp
  have hi : (2 : ℝ)^k * (2^k : ℝ)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  rw [pow_succ, pow_succ]
  linarith only [congrArg (fun a => (rate k ^ j) * a) h,
    congrArg (fun a => (((2 : ℝ)^k)⁻¹ ^ j) * a) hi]

theorem scaled_bound (d k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (v : Fin d → Site d) (P : Site d → Prop), Forward v P →
    ∀ (f : Site d → ℝ) (B : ℝ) (R : ℕ), 0 ≤ B → 0 < R →
    (∀ x, P x → |f x| ≤ B) →
    (∀ i x, P x → |normalDiff (v i) (k+1) f x| * (R : ℝ) ^ (k+1) ≤ B) →
    ∀ w : Word d, w.length = k → ∀ x, P x →
      |diff v 1 w f x| * (1 + (R : ℝ)) ^ k ≤ C * B := by
  obtain ⟨C, hc, hC⟩ := interpolate d k
  refine ⟨2 * C * 2^k, by positivity, ?_⟩
  intro v P hp f B R hb hr h0 htop w hw x hx
  let j := Nat.log 2 R
  have hj : (2 : ℝ)^j * ((1 : ℕ) : ℝ) ≤ (R : ℝ) := by
    simp only [Nat.cast_one, mul_one]
    exact_mod_cast Nat.pow_log_le_self 2 hr.ne'
  have hu : 1 + (R : ℝ) ≤ (2 : ℝ) ^ (j+1) := by
    have hh : 1 + R ≤ 2 ^ (j+1) := by
      rw [Nat.add_comm]
      exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) R
    exact_mod_cast hh
  have hmain := hC v P hp f B R hb (by positivity) h0 htop j 1 (by decide) hj w hw x hx
  have hnext : |diff v 1 w f x| ≤ C * B * (2 * ((2 : ℝ)^k)⁻¹ ^ j) :=
    hmain.trans (mul_le_mul_of_nonneg_left
      (sub_le_self _ (pow_nonneg (rate_pos k).le _)) (by positivity))
  refine (mul_le_mul hnext (pow_le_pow_left₀ (by positivity) hu k)
    (by positivity) (by positivity)).trans_eq ?_
  rw [inv_pow, pow_succ, mul_pow, ← pow_mul, ← pow_mul, mul_comm k j]
  field_simp

/-! For each x choose a signed coordinate of maximal magnitude. Use the
corresponding axial normal together with diagonals pointing towards x.
Their mutual inner products are nonnegative and at most two. -/

private lemma dot_add (x y h : Site d) :
    latticeDot (x + y) h = latticeDot x h + latticeDot y h := by
  simp [latticeDot, add_mul, Finset.sum_add_distrib]

private lemma dot_sub (x y h : Site d) :
    latticeDot (x - y) h = latticeDot x h - latticeDot y h := by
  simp [latticeDot, sub_mul, Finset.sum_sub_distrib]

private lemma dot_smul (s : ℕ) (x h : Site d) :
    latticeDot (s • x) h = (s : ℤ) * latticeDot x h := by
  simp [latticeDot, Finset.mul_sum, mul_assoc]

private lemma dot_symm (x y : Site d) : latticeDot x y = latticeDot y x := by
  simp [latticeDot, mul_comm]

private def signed (x : Site d) (i : Fin d) : Site d :=
  if x i < 0 then -unitStep i else unitStep i

private lemma dot_signed (x : Site d) (i : Fin d) :
    latticeDot x (signed x i) = ((x i).natAbs : ℤ) := by
  have h : latticeDot x (unitStep i) = x i := by simp [latticeDot, unitStep]
  unfold signed
  split
  · have he : latticeDot x (-unitStep i) = -latticeDot x (unitStep i) := by
      simp [latticeDot, Finset.sum_neg_distrib]
    rw [he, h]; omega
  · rw [h]; omega

private lemma signed_dot (x : Site d) (i j : Fin d) :
    latticeDot (signed x i) (signed x j) = if i = j then 1 else 0 := by
  have ht : ∀ y : Site d, latticeDot y (unitStep j) = y j := by
    intro y; simp [latticeDot, unitStep]
  have hn : ∀ y : Site d, latticeDot y (-unitStep j) = -y j := by
    intro y; simpa [latticeDot, Finset.sum_neg_distrib] using congrArg Neg.neg (ht y)
  unfold signed
  by_cases hij : i = j
  · subst i
    split <;> simp [ht, hn, unitStep]
  · rw [ite_eq_right hij]
    split <;> split <;> simp [ht, hn, unitStep, Ne.symm hij]

def Allowed (v : Fin d → Site d) (a : Site d) : Prop := a = 0 ∨ ∃ i, a = v i

def Room (v : Fin d → Site d) (R k : ℕ) (x : Site d) : Prop :=
  ∀ i, (R : ℤ) + 4 * (k : ℤ) ≤ 2 * latticeDot x (v i)

theorem frame (hd : 3 ≤ d) (x : Site d) :
    ∃ (p : Fin d) (v : Fin d → Site d),
      (∀ i, ReflectionNormal (v i)) ∧
      (∀ i j, 0 ≤ latticeDot (v i) (v j) ∧ latticeDot (v i) (v j) ≤ 2) ∧
      (∀ i, ∃ a b, Allowed v a ∧ Allowed v b ∧ unitStep i = a - b) ∧
      (∀ i, (linfNorm x : ℤ) ≤ latticeDot x (v i)) ∧
      (∀ y, latticeDot y (v p) ≤ (linfNorm y : ℤ)) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  obtain ⟨p, _, hmax⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin d))
    Finset.univ_nonempty (fun i => (x i).natAbs)
  let v := fun i => if i = p then signed x p else signed x p + signed x i
  have hvp : v p = signed x p := by simp [v]
  refine ⟨p, v, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i = p
    · subst i
      rw [hvp]
      refine Or.inl ⟨p, ?_⟩
      unfold signed
      split <;> simp
    · refine Or.inr ⟨p, i, Ne.symm hi, if x p < 0 then -1 else 1,
        if x i < 0 then -1 else 1, ?_, ?_, ?_⟩
      · split <;> decide
      · split <;> decide
      · simp only [v, ite_eq_right hi, signed]
        split <;> split <;> simp
  · intro i j
    have right_add : ∀ a b c : Site d, latticeDot a (b+c) =
        latticeDot a b + latticeDot a c := by
      intro a b c
      rw [dot_symm, dot_add, dot_symm b, dot_symm c]
    simp only [v]
    split_ifs with hi hj <;>
      simp only [dot_add, right_add, signed_dot] <;>
      split_ifs <;> omega
  · intro i
    let b : Site d := if i = p then 0 else v p
    have hb : Allowed v b := by
      unfold b Allowed
      split
      · exact Or.inl rfl
      · exact Or.inr ⟨p, rfl⟩
    have he : v i - b = signed x i := by
      by_cases hi : i = p
      · simp [b, hi, hvp]
      · simp [b, hi, v]
    have hi : Allowed v (v i) := Or.inr ⟨i, rfl⟩
    unfold signed at he
    split at he
    · exact ⟨b, v i, hb, hi, by rw [← neg_sub, he, neg_neg]⟩
    · exact ⟨v i, b, hi, hb, he.symm⟩
  · intro i
    have hpx : (linfNorm x : ℤ) = (x p).natAbs := by rw [linfNorm, hmax]
    rw [hpx]
    by_cases hi : i = p
    · simp [hi, hvp, dot_signed]
    · rw [show v i = _ from ite_eq_right hi, dot_symm, dot_add, dot_symm (signed x p),
        dot_symm (signed x i), dot_signed, dot_signed]
      omega
  · intro y
    have hle : (y p).natAbs ≤ linfNorm y :=
      Finset.le_sup (f := fun i => (y i).natAbs) (Finset.mem_univ p)
    have h : latticeDot y (unitStep p) = y p := by simp [latticeDot, unitStep]
    have h' : latticeDot y (-unitStep p) = -y p := by
      simpa [latticeDot, Finset.sum_neg_distrib] using congrArg Neg.neg h
    rw [hvp]
    unfold signed
    split <;> omega

lemma coord_commute (w : Word d) (f : Site d → ℝ) (a x : Site d) :
    coordDiff w (fun z => f (z + a) - f z) x =
      coordDiff w f (x + a) - coordDiff w f x := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    simp only [coordDiff, ih]
    rw [add_right_comm x (unitStep i) a]
    ring

lemma coords (hv : ∀ i j, 0 ≤ latticeDot (v i) (v j) ∧ latticeDot (v i) (v j) ≤ 2)
    (hrepr : ∀ i, ∃ a b, Allowed v a ∧ Allowed v b ∧ unitStep i = a - b)
    (R k : ℕ) (M : ℝ) (hm : 0 ≤ M)
    (hb : ∀ w : Word d, w.length = k → ∀ y, Room v R 0 y → |diff v 1 w f y| ≤ M)
    (α w : Word d) (hw : α.length + w.length = k)
    (x : Site d) (hx : Room v R α.length x) :
    |coordDiff α (diff v 1 w f) x| ≤ 2 ^ α.length * M := by
  induction α generalizing x w with
  | nil =>
    simpa [coordDiff] using hb w (by simpa using hw) x hx
  | cons i α ih =>
    obtain ⟨a, b, ha, hb', hi⟩ := hrepr i
    have hroom : Room v R α.length (x-b) := by
      intro j
      have h := hx j
      have hstep : latticeDot b (v j) ≤ 2 := by
        rcases hb' with rfl | ⟨l, rfl⟩
        · simp [latticeDot]
        · exact (hv l j).2
      rw [dot_sub]
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at h
      omega
    let g := coordDiff α (diff v 1 w f)
    have hterm : ∀ c : Site d, Allowed v c →
        |g (x-b+c) - g (x-b)| ≤ 2 ^ α.length * M := by
      intro c h
      rcases h with rfl | ⟨j, rfl⟩
      · simp only [add_zero, sub_self, abs_zero]
        positivity
      · have hrec := ih (j :: w) (by simp only [List.length_cons] at hw ⊢; omega) _ hroom
        simpa only [diff, one_smul, coord_commute, g] using hrec
    rw [coordDiff, List.length_cons, pow_succ]
    change |g (x + unitStep i) - g x| ≤ _
    rw [show x + unitStep i = x - b + a by rw [hi]; abel]
    have sub : g (x-b+a) - g x = (g (x-b+a) - g (x-b)) - (g (x-b+b) - g (x-b)) := by
      rw [sub_add_cancel]; ring
    rw [sub]
    exact (abs_sub _ _).trans
      ((add_le_add (hterm a ha) (hterm b hb')).trans_eq (by ring))

lemma room_forward (hv : ∀ i j, 0 ≤ latticeDot (v i) (v j) ∧ latticeDot (v i) (v j) ≤ 2)
    (R : ℕ) : Forward v (Room v R 0) := by
  intro x hx i s j
  have h := hx j
  rw [dot_add, dot_smul]
  linarith [mul_nonneg (Int.natCast_nonneg s) (hv i j).1]

lemma tail {G : Site d → ℝ} {D : ℝ}
    (hg : ∀ x, |G x| * (1 + (linfNorm x : ℝ)) ^ (d - 2) ≤ D)
    (R : ℕ) (z : Site d) (hz : R ≤ 32 * linfNorm z) :
    |G z| ≤ D * 32 ^ (d - 2) / (1 + (R : ℝ)) ^ (d - 2) := by
  have hle : 1 + (R : ℝ) ≤ (1 + (linfNorm z : ℝ)) * 32 := by
    have h : (R : ℝ) ≤ 32 * (linfNorm z : ℝ) := by exact_mod_cast hz
    linarith
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle _)
    (abs_nonneg _)).trans ?_
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hg z) (by positivity)

lemma small_scale {G : Site d → ℝ} {D : ℝ}
    (hg : ∀ x, |G x| * (1 + (linfNorm x : ℝ)) ^ (d - 2) ≤ D)
    (α : Word d) (x : Site d) : |coordDiff α G x| ≤ 2 ^ α.length * D := by
  have hu : ∀ y, |G y| ≤ D := fun y =>
    (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (by simp))).trans (hg y)
  induction α generalizing x with
  | nil => simpa [coordDiff] using hu x
  | cons i α ih =>
    rw [coordDiff, List.length_cons, pow_succ]
    exact (abs_sub _ _).trans
      ((add_le_add (ih (x + unitStep i)) (ih x)).trans_eq (by ring))

/-- All mixed unit differences from the pure normal estimates and the radial
bound. Only order k+1 is needed from the normal estimates for a word of length k. -/
theorem decay_of_normal_and_radial (hd : 3 ≤ d) (G : Site d → ℝ)
    (hn : NormalEstimates G) (hr : RadialBound G) : PointwiseDecay G := by
  obtain ⟨D, hd0, hD⟩ := hr
  intro α
  let k := α.length
  obtain ⟨C, hc, hC⟩ := scaled_bound d k
  obtain ⟨A, ha, hA⟩ := hn (k+1)
  let L : ℕ := 64 + 4*k
  let base := 2 ^ k * D * (1 + (L : ℝ)) ^ (d - 2 + k)
  let large := 2 ^ k * (C * ((1+A) * (D * 32 ^ (d - 2))))
  refine ⟨max base large, lt_max_of_lt_left (by unfold base; positivity), ?_⟩
  intro x
  let R := linfNorm x
  by_cases hsize : R < L
  · apply le_max_of_le_left
    exact mul_le_mul (small_scale hD α x)
      (pow_le_pow_left₀ (by positivity)
        (add_le_add_right (by exact_mod_cast hsize.le) _) _)
      (by positivity) (by positivity)
  apply le_max_of_le_right
  have h64 : 64 ≤ R := by unfold L at hsize; omega
  have h4 : 4 * k ≤ R := by unfold L at hsize; omega
  obtain ⟨p,v,hv,hdot,hrepr,hx,hp⟩ := frame hd x
  let M : ℝ := D * 32 ^ (d - 2) / (1 + (R : ℝ)) ^ (d - 2)
  have hm : 0 ≤ M := by unfold M; positivity
  have ht : ∀ z, R ≤ 32 * linfNorm z → |G z| ≤ M := tail hD R
  let B := (1 + A) * M
  have hb : 0 ≤ B := by unfold B; positivity
  have h0 : ∀ y, Room v R 0 y → |G y| ≤ B := by
    intro y hy
    have h := hy p
    have h' := hp y
    exact (ht y (by omega)).trans (le_mul_of_one_le_left hm (by linarith))
  have htop : ∀ i y, Room v R 0 y →
      |normalDiff (v i) (k + 1) G y| * (R : ℝ) ^ (k + 1) ≤ B := by
    intro i y hy
    have h := hy i
    exact (hA R h64 y (v i) (hv i) (by omega) M hm ht).trans
      (mul_le_mul_of_nonneg_right (by linarith : A ≤ 1 + A) hm)
  have hmix := hC v (Room v R 0) (room_forward hdot R) G B R hb (by omega) h0 htop
  have hx' : Room v R α.length x := by
    intro i
    have h : (R : ℤ) ≤ latticeDot x (v i) := hx i
    change (R : ℤ) + 4 * (k : ℤ) ≤ _
    omega
  have hcoords := coords (f := G) hdot hrepr R k (C * B / (1 + (R : ℝ)) ^ k)
    (by positivity) (fun w hw y hy => (le_div_iff₀ (by positivity)).2 (hmix w hw y hy))
    α [] rfl x hx'
  change |coordDiff α G x| * (1 + (R : ℝ)) ^ (d - 2 + k) ≤ large
  refine (mul_le_mul_of_nonneg_right hcoords (by positivity : 0 ≤
    (1 + (R : ℝ)) ^ (d - 2 + k))).trans_eq ?_
  change 2 ^ k * (C * B / (1 + (R : ℝ)) ^ k) * (1 + (R : ℝ)) ^ (d - 2 + k) = large
  unfold B M large
  rw [pow_add]
  field_simp

end Mixed
end XYHeisenberg
