-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.FiniteIsing
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-!
# Finite-Volume Random-Current Switching Identities (Section 4, Equations (4.2)-(4.4))

On a finite graph `(V, E)` with positive couplings `J : E → ℝ` (`J e > 0`) and nonnegative
boundary fields `h : V → ℝ` (represented via edges to a ghost vertex `none : Option V`),
we define the finite-volume random-current weights `w(n) = ∏_e J_e^{n_e} / n_e!` and prove:

1. **Current expansion**: `g^b(x, y) = Z^b_{x,y} / Z^b_∅` for free (`b = 0`) and plus (`b = +`).
2. **Switching identity (4.2)**: `P(x ↔ y) = g^0(x, y) * g^+(x, y) ≤ g^0(x, y)` (connections
   omitting the ghost vertex).
3. **Switching difference (4.3) and path-removal bound (4.4)**:
   `0 ≤ g^+(x, y) - g^0(x, y) ≤ C(J, x, y) * P(x ↔ ∂_in Λ)` for any simple internal path
   connecting `x` to `y`.
4. **Opening-edge domination**: opening any finite set `F` of internal edges satisfies
   `P(O_F⁻¹ A) ≥ (2^{-|F|} * ∏_{e ∈ F} min 1 (J_e^2 / 2)) * P(A)`.
-/

noncomputable section

open Classical Finset BigOperators

namespace XYHeisenberg

section RandomCurrentDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Parity of degree of a current `n : Sym2 V → ℕ` at vertex `v` over edge set `E`. -/
def currentDegree (E : Finset (Sym2 V)) (n : Sym2 V → ℕ) (v : V) : ℕ :=
  ∑ e ∈ E, if v ∈ e then n e else 0

/-- Source set `∂n = {v : V | Odd (currentDegree E n v)}`. -/
def currentSources (E : Finset (Sym2 V)) (n : Sym2 V → ℕ) : Finset V :=
  Finset.univ.filter (fun v => Odd (currentDegree E n v))

/-- Weight `w(n) = ∏_{e ∈ E} J(e)^{n(e)} / n(e)!` of a current `n` on `E`. -/
def currentWeight (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (n : Sym2 V → ℕ) : ℝ :=
  ∏ e ∈ E, J e ^ n e / (Nat.factorial (n e) : ℝ)

/-- Support of a current restricted to `E`: edges `e ∈ E` with `n e > 0`. -/
def occupiedEdges (E : Finset (Sym2 V)) (n : Sym2 V → ℕ) : Finset (Sym2 V) :=
  E.filter (fun e => 0 < n e)

/-- Simple graph on `V` formed by a set `U` of edges. -/
def edgeSetGraph (U : Finset (Sym2 V)) : SimpleGraph V where
  Adj u v := u ≠ v ∧ s(u, v) ∈ U
  symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Ghost-extended vertex type `Option V`: `some v` is an internal site, `none` is the ghost. -/
abbrev GhostV (V : Type*) := Option V

/-- Lift internal edges `E` to `Option V` and add ghost edges `s(none, some v)` for `v` with
`h v > 0`. -/
def ghostEdges (E : Finset (Sym2 V)) (h : V → ℝ) : Finset (Sym2 (GhostV V)) :=
  E.image (Sym2.map Option.some) ∪
    (Finset.univ.filter (fun v : V => 0 < h v)).image (fun v => s(none, some v))

/-- Coupling on `ghostEdges E h`: `J e` on lifted internal edges, `h v` on ghost edges. -/
def ghostCoupling (J : Sym2 V → ℝ) (h : V → ℝ) : Sym2 (GhostV V) → ℝ :=
  Sym2.lift
    ⟨fun a b =>
      match a, b with
      | some u, some v => J s(u, v)
      | none, some v => h v
      | some v, none => h v
      | none, none => 0,
     fun a b => by
      cases a <;> cases b <;> simp [Sym2.eq_swap]⟩

/-- Internal occupied-edge union `U(n₁, n₂) ⊆ E` of a free current `n₁` on `E` and a plus current
`n₂` on `ghostEdges E h`. -/
def unionInternalOccupied (E : Finset (Sym2 V))
    (n₁ : Sym2 V → ℕ) (n₂ : Sym2 (GhostV V) → ℕ) : Finset (Sym2 V) :=
  E.filter (fun e => 0 < n₁ e ∨ 0 < n₂ (Sym2.map Option.some e))

/-- Normalized two-current expectation of an observable `F : Finset (Sym2 V) → ℝ` of the
internal occupied-edge set `U(n₁, n₂)`, where `n₁` is sourceless on `(V, E, J)` and `n₂` is
sourceless on `(GhostV V, ghostEdges E h, ghostCoupling J h)`. -/
def doubleCurrentExpect (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (F : Finset (Sym2 V) → ℝ) : ℝ :=
  (∑' (p : {n₁ : Sym2 V → ℕ // (∀ e ∉ E, n₁ e = 0) ∧ currentSources E n₁ = ∅} ×
           {n₂ : Sym2 (GhostV V) → ℕ // (∀ e ∉ ghostEdges E h, n₂ e = 0) ∧
             currentSources (ghostEdges E h) n₂ = ∅}),
    currentWeight E J p.1.1 *
      currentWeight (ghostEdges E h) (ghostCoupling J h) p.2.1 *
      F (unionInternalOccupied E p.1.1 p.2.1)) /
  (∑' (p : {n₁ : Sym2 V → ℕ // (∀ e ∉ E, n₁ e = 0) ∧ currentSources E n₁ = ∅} ×
           {n₂ : Sym2 (GhostV V) → ℕ // (∀ e ∉ ghostEdges E h, n₂ e = 0) ∧
             currentSources (ghostEdges E h) n₂ = ∅}),
    currentWeight E J p.1.1 *
      currentWeight (ghostEdges E h) (ghostCoupling J h) p.2.1)

/-- Free finite-volume two-point function `g^0(x, y)`. -/
def freeTwoPoint (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (x y : V) : ℝ :=
  isingExpect E J 0 (fun σ => isingSpin (σ x) * isingSpin (σ y))

/-- Plus-boundary finite-volume two-point function `g^+(x, y)` (with boundary field `h ≥ 0`). -/
def plusTwoPoint (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ) (x y : V) : ℝ :=
  isingExpect E J h (fun σ => isingSpin (σ x) * isingSpin (σ y))

/-! ### Part 1: Exponential Power Series and Infinite-Sum Helpers -/

private lemma pow_div_fact_tail_bound {a : ℝ} (ha : 0 ≤ a) :
    let M : ℕ := Nat.ceil a + 1
    ∀ m : ℕ,
      a ^ (2 * M + m) / ((2 * M + m).factorial : ℝ) ≤
        (1 / 2 : ℝ) ^ m * (a ^ (2 * M) / ((2 * M).factorial : ℝ)) := by
  intro M m
  have hM : a ≤ (M : ℝ) := by
    have h1 : a ≤ (Nat.ceil a : ℝ) := Nat.le_ceil a
    have h2 : (Nat.ceil a : ℝ) ≤ (M : ℝ) := by
      dsimp only [M]
      exact_mod_cast Nat.le_succ (Nat.ceil a)
    linarith
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : 2 * M + (m + 1) = (2 * M + m) + 1 := by omega
    rw [hstep, pow_succ', Nat.factorial_succ, Nat.cast_mul]
    have hpos : (0 : ℝ) < ((2 * M + m + 1 : ℕ) : ℝ) := by positivity
    have hden : (2 * M : ℝ) ≤ ((2 * M + m + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * M ≤ 2 * M + m + 1)
    have hratio : a / ((2 * M + m + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hpos]
      linarith
    have hterm_nonneg : 0 ≤ a ^ (2 * M + m) / ((2 * M + m).factorial : ℝ) := by positivity
    have heq :
        a * a ^ (2 * M + m) / (((2 * M + m + 1 : ℕ) : ℝ) * ((2 * M + m).factorial : ℝ)) =
        (a / ((2 * M + m + 1 : ℕ) : ℝ)) * (a ^ (2 * M + m) / ((2 * M + m).factorial : ℝ)) := by
      ring
    rw [heq, pow_succ']
    calc
      (a / ((2 * M + m + 1 : ℕ) : ℝ)) * (a ^ (2 * M + m) / ((2 * M + m).factorial : ℝ))
          ≤ (1 / 2 : ℝ) * (a ^ (2 * M + m) / ((2 * M + m).factorial : ℝ)) :=
            mul_le_mul_of_nonneg_right hratio hterm_nonneg
      _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ m * (a ^ (2 * M) / ((2 * M).factorial : ℝ))) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m * (a ^ (2 * M) / ((2 * M).factorial : ℝ)) := by ring

private lemma summable_pow_div_factorial_nonneg {a : ℝ} (ha : 0 ≤ a) :
    Summable (fun n : ℕ => a ^ n / (n.factorial : ℝ)) := by
  let M : ℕ := Nat.ceil a + 1
  rw [← summable_nat_add_iff (2 * M)]
  have hgeom : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ m * (a ^ (2 * M) / ((2 * M).factorial : ℝ))) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_right _
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) hgeom
  have hcomm : m + 2 * M = 2 * M + m := by omega
  rw [hcomm]
  exact pow_div_fact_tail_bound ha m

private lemma tendsto_pow_div_factorial_zero {a : ℝ} (ha : 0 ≤ a) :
    Filter.Tendsto (fun n : ℕ => a ^ n / (n.factorial : ℝ)) Filter.atTop (nhds 0) := by
  let M : ℕ := Nat.ceil a + 1
  rw [← Filter.tendsto_add_atTop_iff_nat (2 * M)]
  have htop : Filter.Tendsto
      (fun m : ℕ => (1 / 2 : ℝ) ^ m * (a ^ (2 * M) / ((2 * M).factorial : ℝ)))
      Filter.atTop (nhds 0) := by
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_const
      (a ^ (2 * M) / ((2 * M).factorial : ℝ))
    simpa using h0
  refine squeeze_zero (fun m => by positivity) (fun m => ?_) htop
  have hcomm : m + 2 * M = 2 * M + m := by omega
  rw [hcomm]
  exact pow_div_fact_tail_bound ha m

private lemma summable_norm_pow_div_factorial (x : ℝ) :
    Summable (fun n : ℕ => ‖x ^ n / (n.factorial : ℝ)‖) := by
  have hEq : (fun n : ℕ => ‖x ^ n / (n.factorial : ℝ)‖) =
      fun n : ℕ => |x| ^ n / (n.factorial : ℝ) := by
    funext n
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (n.factorial : ℝ))]
  rw [hEq]
  exact summable_pow_div_factorial_nonneg (abs_nonneg x)

private def expPartialSum (N : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, t ^ k / (k.factorial : ℝ)

private lemma expPartialSum_zero (N : ℕ) : expPartialSum (N + 1) 0 = 1 := by
  induction N with
  | zero => simp [expPartialSum]
  | succ N ih =>
    simp only [expPartialSum, Finset.sum_range_succ] at ih ⊢
    rw [ih, zero_pow (Nat.succ_ne_zero N), zero_div, add_zero]

private lemma sym2_map_mk {α β : Type*} (f : α → β) (a b : α) :
    Sym2.map f s(a, b) = s(f a, f b) := rfl

private lemma hasDerivAt_pow_real (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => s ^ n) ((n : ℝ) * t ^ (n - 1)) t := by
  induction n with
  | zero =>
    simpa using hasDerivAt_const t (1 : ℝ)
  | succ n ih =>
    have hmul := ih.fun_mul (hasDerivAt_id t)
    have hfun : (fun s : ℝ => s ^ (n + 1)) = fun s : ℝ => s ^ n * s := by
      funext s; exact pow_succ s n
    have hder : (n : ℝ) * t ^ (n - 1) * t + t ^ n * 1 = ((n + 1 : ℕ) : ℝ) * t ^ n := by
      cases n with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]; ring
    simp only [Nat.add_sub_cancel]
    rw [hfun, ← hder]
    exact hmul

private lemma hasDerivAt_expPartialSum (N : ℕ) (t : ℝ) :
    HasDerivAt (expPartialSum (N + 1)) (expPartialSum N t) t := by
  induction N with
  | zero =>
    have hfun : expPartialSum 1 = fun _ => (1 : ℝ) := by
      funext s; simp [expPartialSum]
    rw [hfun]
    simpa [expPartialSum] using hasDerivAt_const t (1 : ℝ)
  | succ N ih =>
    have hfun : expPartialSum (N + 2) =
        expPartialSum (N + 1) + fun s => s ^ (N + 1) / ((N + 1).factorial : ℝ) := by
      funext s
      simp only [Pi.add_apply, expPartialSum, Finset.sum_range_succ]
    have hterm : HasDerivAt (fun s : ℝ => s ^ (N + 1) / ((N + 1).factorial : ℝ))
        (t ^ N / (N.factorial : ℝ)) t := by
      have h1 : HasDerivAt (fun s : ℝ => s ^ (N + 1)) (((N + 1 : ℕ) : ℝ) * t ^ N) t :=
        hasDerivAt_pow_real (N + 1) t
      have h2 := h1.div_const ((N + 1).factorial : ℝ)
      have hcoef : ((N + 1 : ℕ) : ℝ) * t ^ N / ((N + 1).factorial : ℝ) =
          t ^ N / (N.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        have hnz : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp
      rwa [hcoef] at h2
    have hval : expPartialSum (N + 1) t = expPartialSum N t + t ^ N / (N.factorial : ℝ) := by
      simp only [expPartialSum, Finset.sum_range_succ]
    rw [hfun, hval]
    exact ih.add hterm

private lemma hasDerivAt_exp_neg_mul_partialSum (N : ℕ) (t : ℝ) :
    HasDerivAt (fun s => Real.exp (-s) * expPartialSum (N + 1) s)
      (-Real.exp (-t) * (t ^ N / (N.factorial : ℝ))) t := by
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
    have h1 : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).neg
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
      (Real.hasDerivAt_exp (-t)).comp t h1
    convert h2 using 1
    ring
  have hmul := hexp.mul (hasDerivAt_expPartialSum N t)
  convert hmul using 1
  simp only [expPartialSum, Finset.sum_range_succ]
  ring

private lemma abs_sub_le_of_hasDerivAt {f f' : ℝ → ℝ} {a b C : ℝ}
    (hab : a ≤ b) (hC : 0 ≤ C)
    (hf : ∀ s, HasDerivAt f (f' s) s)
    (hb : ∀ s, a ≤ s → s ≤ b → |f' s| ≤ C) :
    |f b - f a| ≤ C * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  suffices hε : ∀ ε : ℝ, 0 < ε → |f b - f a| ≤ (C + ε) * (b - a) by
    by_contra hgt
    push_neg at hgt
    have hpos : 0 < b - a := sub_pos.mpr hlt
    let ε : ℝ := (|f b - f a| - C * (b - a)) / (2 * (b - a))
    have hεpos : 0 < ε := by
      dsimp only [ε]
      exact div_pos (sub_pos.mpr hgt) (by positivity)
    have hle := hε ε hεpos
    have hcalc : (C + ε) * (b - a) = C * (b - a) + (|f b - f a| - C * (b - a)) / 2 := by
      dsimp only [ε]
      have hne : b - a ≠ 0 := ne_of_gt hpos
      field_simp
    linarith
  intro ε hε
  let K : ℝ := C + ε
  have hK0 : 0 ≤ K := by dsimp only [K]; linarith
  let S : Set ℝ := {t | a ≤ t ∧ t ≤ b ∧ ∀ u, a ≤ u → u ≤ t → |f u - f a| ≤ K * (u - a)}
  have haS : a ∈ S := by
    refine ⟨le_rfl, hab, fun u hau hua => ?_⟩
    have hua' : u = a := le_antisymm hua hau
    subst hua'
    simp
  have hS_ne : S.Nonempty := ⟨a, haS⟩
  have hS_bdd : BddAbove S := ⟨b, fun t ht => ht.2.1⟩
  let c : ℝ := sSup S
  have hac : a ≤ c := le_csSup hS_bdd haS
  have hcb : c ≤ b := csSup_le hS_ne fun t ht => ht.2.1
  have hc_bound : |f c - f a| ≤ K * (c - a) := by
    rcases eq_or_lt_of_le hac with heq | hltc
    · rw [← heq]; simp
    by_contra hgt
    push_neg at hgt
    let η : ℝ := |f c - f a| - K * (c - a)
    have hη : 0 < η := sub_pos.mpr hgt
    have hcont : ContinuousAt f c := (hf c).continuousAt
    obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hcont η hη
    obtain ⟨t, htS, hct⟩ := exists_lt_of_lt_csSup hS_ne (by linarith : c - δ < c)
    have htc : t ≤ c := le_csSup hS_bdd htS
    have hdist : dist t c < δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr htc)]
      linarith
    have hftc : |f t - f c| < η := by
      have h1 := hδ hdist
      rwa [Real.dist_eq] at h1
    have hfta : |f t - f a| ≤ K * (t - a) := htS.2.2 t htS.1 le_rfl
    have htri : |f c - f a| ≤ |f c - f t| + |f t - f a| := abs_sub_le (f c) (f t) (f a)
    have hsym : |f c - f t| = |f t - f c| := abs_sub_comm (f c) (f t)
    have hKtc : K * (t - a) ≤ K * (c - a) := mul_le_mul_of_nonneg_left (by linarith) hK0
    linarith
  have hcS : c ∈ S := by
    refine ⟨hac, hcb, fun u hau huc => ?_⟩
    rcases eq_or_lt_of_le huc with rfl | hltuc
    · exact hc_bound
    · obtain ⟨t, htS, hut⟩ := exists_lt_of_lt_csSup hS_ne hltuc
      exact htS.2.2 u hau (le_of_lt hut)
  have hcb_eq : c = b := by
    by_contra hne
    have hcltb : c < b := lt_of_le_of_ne hcb hne
    have htend := hasDerivAt_iff_tendsto.mp (hf c)
    obtain ⟨δ, hδpos, hδ⟩ := Metric.tendsto_nhds_nhds.mp htend ε hε
    let t₀ : ℝ := min b (c + δ / 2)
    have hct₀ : c < t₀ := lt_min hcltb (by linarith)
    have ht₀b : t₀ ≤ b := min_le_left _ _
    have ht₀S : t₀ ∈ S := by
      refine ⟨le_trans hac (le_of_lt hct₀), ht₀b, fun u hau hut₀ => ?_⟩
      by_cases huc : u ≤ c
      · exact hcS.2.2 u hau huc
      · push_neg at huc
        have hudist : dist u c < δ := by
          have hu_le : u ≤ c + δ / 2 := le_trans hut₀ (min_le_right _ _)
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr huc)]
          linarith
        have hsmall := hδ hudist
        rw [Real.dist_eq, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul] at hsmall
        have hupos : 0 < u - c := sub_pos.mpr huc
        have habs_uc : |u - c| = u - c := abs_of_pos hupos
        rw [habs_uc] at hsmall
        have hnonneg : 0 ≤ (u - c)⁻¹ * |f u - f c - (u - c) * f' c| := by positivity
        rw [abs_of_nonneg hnonneg] at hsmall
        have hdiff_le : |f u - f c - (u - c) * f' c| ≤ ε * (u - c) := by
          have h1 : (u - c) * ((u - c)⁻¹ * |f u - f c - (u - c) * f' c|) ≤ (u - c) * ε :=
            mul_le_mul_of_nonneg_left (le_of_lt hsmall) (le_of_lt hupos)
          have h2 : (u - c) * ((u - c)⁻¹ * |f u - f c - (u - c) * f' c|) =
              |f u - f c - (u - c) * f' c| := by
            rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hupos), one_mul]
          linarith
        have hfc' : |f' c| ≤ C := hb c hac hcb
        have h1 := abs_le.mp hdiff_le
        have h2 := abs_le.mp hfc'
        have hfuc : |f u - f c| ≤ K * (u - c) := by
          rw [abs_le]
          dsimp only [K]
          constructor <;> nlinarith
        have htri2 : |f u - f a| ≤ |f u - f c| + |f c - f a| := abs_sub_le (f u) (f c) (f a)
        linarith
    have hle : t₀ ≤ c := le_csSup hS_bdd ht₀S
    linarith
  rw [← hcb_eq]
  exact hc_bound

private lemma abs_exp_neg_mul_partialSum_sub_one (N : ℕ) (x : ℝ) :
    |Real.exp (-x) * expPartialSum (N + 1) x - 1| ≤
      Real.exp |x| * |x| * (|x| ^ N / (N.factorial : ℝ)) := by
  let f : ℝ → ℝ := fun s => Real.exp (-s) * expPartialSum (N + 1) s
  let f' : ℝ → ℝ := fun s => -Real.exp (-s) * (s ^ N / (N.factorial : ℝ))
  have hf_deriv : ∀ s, HasDerivAt f (f' s) s := hasDerivAt_exp_neg_mul_partialSum N
  have hf0 : f 0 = 1 := by simp [f, expPartialSum_zero]
  let C : ℝ := Real.exp |x| * (|x| ^ N / (N.factorial : ℝ))
  have hC0 : 0 ≤ C := by dsimp only [C]; positivity
  have hf'_bound : ∀ s, |s| ≤ |x| → |f' s| ≤ C := by
    intro s hs
    have h1 : |f' s| = Real.exp (-s) * (|s| ^ N / (N.factorial : ℝ)) := by
      simp only [f', abs_mul, abs_neg, abs_div, abs_pow, abs_of_pos (Real.exp_pos (-s)),
        abs_of_pos (by positivity : (0 : ℝ) < (N.factorial : ℝ))]
    rw [h1]
    have hexp_le : Real.exp (-s) ≤ Real.exp |x| := by
      apply Real.exp_le_exp.mpr
      have := (abs_le.mp hs).1
      linarith
    have hpow_le : |s| ^ N / (N.factorial : ℝ) ≤ |x| ^ N / (N.factorial : ℝ) := by gcongr
    exact mul_le_mul hexp_le hpow_le (by positivity) (le_of_lt (Real.exp_pos _))
  rcases le_total x 0 with hx | hx
  · have hle := abs_sub_le_of_hasDerivAt hx hC0 hf_deriv fun s _ hs2 => by
      apply hf'_bound s
      rw [abs_of_nonpos hx, abs_of_nonpos hs2]
      linarith
    rw [hf0, abs_sub_comm] at hle
    have habs : 0 - x = |x| := by rw [abs_of_nonpos hx]; ring
    rw [habs] at hle
    change |f x - 1| ≤ _
    calc
      |f x - 1| ≤ C * |x| := hle
      _ = Real.exp |x| * |x| * (|x| ^ N / (N.factorial : ℝ)) := by dsimp only [C]; ring
  · have hle := abs_sub_le_of_hasDerivAt hx hC0 hf_deriv fun s hs1 hs2 => by
      apply hf'_bound s
      rw [abs_of_nonneg hx, abs_of_nonneg hs1]
      exact hs2
    rw [hf0] at hle
    have habs : x - 0 = |x| := by rw [abs_of_nonneg hx]; ring
    rw [habs] at hle
    change |f x - 1| ≤ _
    calc
      |f x - 1| ≤ C * |x| := hle
      _ = Real.exp |x| * |x| * (|x| ^ N / (N.factorial : ℝ)) := by dsimp only [C]; ring

private lemma tsum_pow_div_factorial (x : ℝ) :
    (∑' n : ℕ, x ^ n / (n.factorial : ℝ)) = Real.exp x := by
  have hs : Summable (fun n : ℕ => x ^ n / (n.factorial : ℝ)) :=
    (summable_norm_pow_div_factorial x).of_norm
  have h1 : Filter.Tendsto (fun N : ℕ => expPartialSum N x) Filter.atTop
      (nhds (∑' n : ℕ, x ^ n / (n.factorial : ℝ))) := hs.hasSum.tendsto_sum_nat
  have h2 : Filter.Tendsto (fun N : ℕ => expPartialSum N x) Filter.atTop (nhds (Real.exp x)) := by
    rw [← Filter.tendsto_add_atTop_iff_nat 1]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp_rw [Real.norm_eq_abs]
    have htop : Filter.Tendsto
        (fun N : ℕ => (Real.exp x * (Real.exp |x| * |x|)) * (|x| ^ N / (N.factorial : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_div_factorial_zero (abs_nonneg x)).const_mul
        (Real.exp x * (Real.exp |x| * |x|))
    refine squeeze_zero (fun _ => abs_nonneg _) (fun N => ?_) htop
    have hexp_inv : Real.exp x * Real.exp (-x) = 1 := by simp [← Real.exp_add]
    have hrew : expPartialSum (N + 1) x - Real.exp x =
        Real.exp x * (Real.exp (-x) * expPartialSum (N + 1) x - 1) := by
      linear_combination -expPartialSum (N + 1) x * hexp_inv
    rw [hrew, abs_mul, abs_of_pos (Real.exp_pos x)]
    have hb := abs_exp_neg_mul_partialSum_sub_one N x
    calc
      Real.exp x * |Real.exp (-x) * expPartialSum (N + 1) x - 1|
          ≤ Real.exp x * (Real.exp |x| * |x| * (|x| ^ N / (N.factorial : ℝ))) :=
            mul_le_mul_of_nonneg_left hb (le_of_lt (Real.exp_pos x))
      _ = (Real.exp x * (Real.exp |x| * |x|)) * (|x| ^ N / (N.factorial : ℝ)) := by ring
  exact tendsto_nhds_unique h1 h2

private lemma summable_prod_mul_nonneg {β γ : Type*} {f : β → ℝ} {g : γ → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ y, 0 ≤ g y) (hf : Summable f) (hg : Summable g) :
    Summable (fun p : β × γ => f p.1 * g p.2) := by
  refine summable_of_sum_le (c := (∑' x, f x) * (∑' y, g y))
    (fun p => mul_nonneg (hf0 p.1) (hg0 p.2)) (fun s => ?_)
  have hsub : s ⊆ s.image Prod.fst ×ˢ s.image Prod.snd := fun p hp =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  calc
    ∑ p ∈ s, f p.1 * g p.2
        ≤ ∑ p ∈ s.image Prod.fst ×ˢ s.image Prod.snd, f p.1 * g p.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => mul_nonneg (hf0 p.1) (hg0 p.2)
    _ = (∑ x ∈ s.image Prod.fst, f x) * (∑ y ∈ s.image Prod.snd, g y) := by
          rw [Finset.sum_product]
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ (∑' x, f x) * (∑' y, g y) :=
          mul_le_mul
            (hf.sum_le_tsum _ fun x _ => hf0 x)
            (hg.sum_le_tsum _ fun y _ => hg0 y)
            (Finset.sum_nonneg fun y _ => hg0 y)
            (tsum_nonneg hf0)

private lemma summable_prod_mul_norm {β γ : Type*} {f : β → ℝ} {g : γ → ℝ}
    (hf : Summable (fun x => ‖f x‖)) (hg : Summable (fun y => ‖g y‖)) :
    Summable (fun p : β × γ => ‖f p.1 * g p.2‖) := by
  have hEq : (fun p : β × γ => ‖f p.1 * g p.2‖) = fun p => ‖f p.1‖ * ‖g p.2‖ := by
    funext p; exact norm_mul _ _
  rw [hEq]
  exact summable_prod_mul_nonneg (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hf hg

private lemma tsum_prod_mul {β γ : Type*} {f : β → ℝ} {g : γ → ℝ}
    (hf : Summable (fun x => ‖f x‖)) (hg : Summable (fun y => ‖g y‖)) :
    (∑' x, f x) * (∑' y, g y) = ∑' p : β × γ, f p.1 * g p.2 := by
  have hfg : Summable (fun p : β × γ => f p.1 * g p.2) :=
    (summable_prod_mul_norm hf hg).of_norm
  have hsig : Summable (fun p : (_ : β) × γ => f p.1 * g p.2) :=
    (Equiv.sigmaEquivProd β γ).summable_iff.mpr hfg
  have hg' : Summable g := hg.of_norm
  calc
    (∑' x, f x) * (∑' y, g y)
        = ∑' x : β, f x * (∑' y : γ, g y) := (tsum_mul_right).symm
    _ = ∑' x : β, ∑' y : γ, f x * g y := by simp_rw [tsum_mul_left]
    _ = ∑' p : (_ : β) × γ, f p.1 * g p.2 := (hsig.tsum_sigma' fun x => hg'.mul_left (f x)).symm
    _ = ∑' p : β × γ, f p.1 * g p.2 := (Equiv.sigmaEquivProd β γ).tsum_eq (fun p => f p.1 * g p.2)

private lemma tsum_finset_sum {ι α : Type*} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Summable (f i)) :
    (∑ i ∈ s, ∑' x : α, f i x) = ∑' x : α, ∑ i ∈ s, f i x := by
  have hhas : HasSum (fun x : α => ∑ i ∈ s, f i x) (∑ i ∈ s, ∑' x : α, f i x) := by
    induction s using Finset.induction_on with
    | empty => simpa using hasSum_zero
    | insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a t)).hasSum.add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  exact hhas.tsum_eq.symm

private lemma summable_of_fintype {ι : Type*} [Fintype ι] (f : ι → ℝ) : Summable f :=
  (hasSum_fintype f).summable

private lemma tsum_subtype_if {α : Type*} (p : α → Prop) [DecidablePred p] (f : α → ℝ) :
    (∑' x : α, if p x then f x else 0) = ∑' x : {x : α // p x}, f x.1 := by
  have h := tsum_subtype ({x : α | p x} : Set α) f
  have h1 : (∑' x : α, ({x : α | p x} : Set α).indicator f x) =
      ∑' x : α, if p x then f x else 0 := by
    congr 1
    funext x
    by_cases hx : p x <;> simp [Set.indicator, hx]
  exact h1.symm.trans h.symm

private lemma tsum_comp_le_tsum_of_inj {α β : Type*} {ι : α → β} (hι : Function.Injective ι)
    {H : β → ℝ} (hH0 : ∀ b, 0 ≤ H b) (hH : Summable H) :
    (∑' a : α, H (ι a)) ≤ ∑' b : β, H b := by
  let e : α ≃ Set.range ι := Equiv.ofInjective ι hι
  have h1 : (∑' a : α, H (ι a)) = ∑' b : Set.range ι, H b.1 :=
    e.tsum_eq (fun b : Set.range ι => H b.1)
  rw [h1, tsum_subtype (Set.range ι) H]
  have hle : ∀ b : β, (Set.range ι).indicator H b ≤ H b := fun b => by
    by_cases hb : b ∈ Set.range ι
    · simp [Set.indicator_of_mem hb]
    · simp [Set.indicator_of_notMem hb, hH0 b]
  have hind : Summable ((Set.range ι).indicator H) :=
    Summable.of_nonneg_of_le
      (fun b => by by_cases hb : b ∈ Set.range ι <;> simp [Set.indicator, hb, hH0 b])
      hle hH
  exact hind.tsum_le_tsum hle hH

private lemma summable_norm_finset_prod {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℕ → ℝ) (hf : ∀ e ∈ s, Summable (fun k => ‖f e k‖)) :
    Summable (fun n : ↥s → ℕ => ‖∏ e : ↥s, f e.1 (n e)‖) := by
  induction s using Finset.induction_on with
  | empty =>
    haveI : Unique (↥(∅ : Finset α) → ℕ) :=
      ⟨⟨fun e => False.elim (Finset.notMem_empty e.1 e.2)⟩,
       fun _ => funext fun e => False.elim (Finset.notMem_empty e.1 e.2)⟩
    exact summable_of_fintype _
  | insert a t ha ih =>
    let phi : (↥(insert a t) → ℕ) → ℕ × (↥t → ℕ) :=
      fun n => (n ⟨a, Finset.mem_insert_self a t⟩,
        fun e => n ⟨e.1, Finset.mem_insert_of_mem e.2⟩)
    have hphi_inj : Function.Injective phi := by
      intro n₁ n₂ h
      funext ⟨x, hx⟩
      by_cases hxa : x = a
      · subst hxa
        exact congrArg Prod.fst h
      · have hxt : x ∈ t := (Finset.mem_insert.mp hx).resolve_left hxa
        exact congrFun (congrArg Prod.snd h) ⟨x, hxt⟩
    have hprod : ∀ n : ↥(insert a t) → ℕ,
        (∏ e : ↥(insert a t), f e.1 (n e)) =
          f a (phi n).1 * ∏ e : ↥t, f e.1 ((phi n).2 e) := by
      intro n
      let g : α → ℝ := fun x => if hx : x ∈ insert a t then f x (n ⟨x, hx⟩) else 0
      have h1 : (∏ e : ↥(insert a t), f e.1 (n e)) = ∏ x ∈ insert a t, g x := by
        rw [Finset.univ_eq_attach, ← Finset.prod_attach (insert a t) g]
        exact Finset.prod_congr rfl fun e _ => by simp only [g, e.2, ↓reduceDIte]
      have h2 : (∏ e : ↥t, f e.1 ((phi n).2 e)) = ∏ x ∈ t, g x := by
        rw [Finset.univ_eq_attach, ← Finset.prod_attach t g]
        exact Finset.prod_congr rfl fun e _ => by
          have hx : e.1 ∈ insert a t := Finset.mem_insert_of_mem e.2
          simp only [g, hx, ↓reduceDIte]
          rfl
      rw [h1, h2, Finset.prod_insert ha]
      simp [g, phi]
    have hfa : Summable (fun k => ‖f a k‖) := hf a (Finset.mem_insert_self a t)
    have hft : Summable (fun m : ↥t → ℕ => ‖∏ e : ↥t, f e.1 (m e)‖) :=
      ih fun e he => hf e (Finset.mem_insert_of_mem he)
    have hmul : Summable (fun p : ℕ × (↥t → ℕ) => ‖f a p.1 * ∏ e : ↥t, f e.1 (p.2 e)‖) :=
      summable_prod_mul_norm (f := f a) (g := fun m : ↥t → ℕ => ∏ e : ↥t, f e.1 (m e)) hfa hft
    have hcomp := hmul.comp_injective hphi_inj
    exact hcomp.congr fun n => congrArg norm (hprod n).symm

private lemma tsum_finset_prod {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℕ → ℝ) (hf : ∀ e ∈ s, Summable (fun k => ‖f e k‖)) :
    (∏ e ∈ s, ∑' k : ℕ, f e k) = ∑' n : ↥s → ℕ, ∏ e : ↥s, f e.1 (n e) := by
  induction s using Finset.induction_on with
  | empty =>
    haveI : Unique (↥(∅ : Finset α) → ℕ) :=
      ⟨⟨fun e => False.elim (Finset.notMem_empty e.1 e.2)⟩,
       fun _ => funext fun e => False.elim (Finset.notMem_empty e.1 e.2)⟩
    simp [tsum_fintype, Finset.univ_unique]
  | insert a t ha ih =>
    let eEquiv : (↥(insert a t) → ℕ) ≃ ℕ × (↥t → ℕ) :=
      { toFun := fun n => (n ⟨a, Finset.mem_insert_self a t⟩,
          fun e => n ⟨e.1, Finset.mem_insert_of_mem e.2⟩)
        invFun := fun p ⟨x, hx⟩ =>
          if h : x = a then p.1
          else p.2 ⟨x, (Finset.mem_insert.mp hx).resolve_left h⟩
        left_inv := fun n => by
          funext ⟨x, hx⟩
          by_cases h : x = a
          · subst h; simp
          · simp [h]
        right_inv := fun ⟨k, m⟩ => by
          refine Prod.ext (by simp) (funext fun ⟨x, hx⟩ => ?_)
          have hne : x ≠ a := fun hxa => ha (hxa ▸ hx)
          simp [hne] }
    have hprod : ∀ n : ↥(insert a t) → ℕ,
        (∏ e : ↥(insert a t), f e.1 (n e)) =
          f a (eEquiv n).1 * ∏ e : ↥t, f e.1 ((eEquiv n).2 e) := by
      intro n
      let g : α → ℝ := fun x => if hx : x ∈ insert a t then f x (n ⟨x, hx⟩) else 0
      have h1 : (∏ e : ↥(insert a t), f e.1 (n e)) = ∏ x ∈ insert a t, g x := by
        rw [Finset.univ_eq_attach, ← Finset.prod_attach (insert a t) g]
        exact Finset.prod_congr rfl fun e _ => by simp only [g, e.2, ↓reduceDIte]
      have h2 : (∏ e : ↥t, f e.1 ((eEquiv n).2 e)) = ∏ x ∈ t, g x := by
        rw [Finset.univ_eq_attach, ← Finset.prod_attach t g]
        exact Finset.prod_congr rfl fun e _ => by
          have hx : e.1 ∈ insert a t := Finset.mem_insert_of_mem e.2
          simp only [g, hx, ↓reduceDIte]
          rfl
      rw [h1, h2, Finset.prod_insert ha]
      simp [g, eEquiv]
    have hfa : Summable (fun k => ‖f a k‖) := hf a (Finset.mem_insert_self a t)
    have hft : Summable (fun m : ↥t → ℕ => ‖∏ e : ↥t, f e.1 (m e)‖) :=
      summable_norm_finset_prod t f fun e he => hf e (Finset.mem_insert_of_mem he)
    rw [Finset.prod_insert ha, ih fun e he => hf e (Finset.mem_insert_of_mem he),
      tsum_prod_mul hfa hft]
    rw [← eEquiv.tsum_eq (fun p : ℕ × (↥t → ℕ) => f a p.1 * ∏ e : ↥t, f e.1 (p.2 e))]
    congr 1
    funext n
    exact (hprod n).symm

/-! ### Part 2: Supported/Source Currents, Summability, and Random-Current Expansion -/

private abbrev SupportedCurrent {W : Type*} (F : Finset (Sym2 W)) :=
  {n : Sym2 W → ℕ // ∀ e ∉ F, n e = 0}

private abbrev SourceCurrent {W : Type*} [Fintype W] [DecidableEq W]
    (F : Finset (Sym2 W)) (A : Finset W) :=
  {n : Sym2 W → ℕ // (∀ e ∉ F, n e = 0) ∧ currentSources F n = A}

private def supportedCurrentEquiv {W : Type*} [DecidableEq W] (F : Finset (Sym2 W)) :
    SupportedCurrent F ≃ (F → ℕ) where
  toFun n e := n.1 e.1
  invFun f := ⟨fun e => if h : e ∈ F then f ⟨e, h⟩ else 0, fun e he => dif_neg he⟩
  left_inv n := by
    ext e
    by_cases h : e ∈ F
    · simp [h]
    · simp [h, n.2 e h]
  right_inv f := by
    ext ⟨e, he⟩
    simp [he]

private def currentZ {W : Type*} [Fintype W] [DecidableEq W]
    (F : Finset (Sym2 W)) (K : Sym2 W → ℝ) (A : Finset W) : ℝ :=
  ∑' n : SourceCurrent F A, currentWeight F K n.1

private lemma currentWeight_nonneg {W : Type*}
    (F : Finset (Sym2 W)) (K : Sym2 W → ℝ) (hK : ∀ e ∈ F, 0 ≤ K e) (n : Sym2 W → ℕ) :
    0 ≤ currentWeight F K n :=
  Finset.prod_nonneg fun e he => div_nonneg (pow_nonneg (hK e he) _) (by positivity)

private lemma currentWeight_eq_prod_subtype {W : Type*} [DecidableEq W]
    (F : Finset (Sym2 W)) (K : Sym2 W → ℝ) (n : Sym2 W → ℕ) :
    currentWeight F K n = ∏ e : F, K e.1 ^ n e.1 / (Nat.factorial (n e.1) : ℝ) := by
  unfold currentWeight
  rw [Finset.univ_eq_attach,
    Finset.prod_attach F (fun e => K e ^ n e / (Nat.factorial (n e) : ℝ))]

private lemma summable_norm_currentWeight {W : Type*} [DecidableEq W]
    (F : Finset (Sym2 W)) (K : Sym2 W → ℝ) :
    Summable (fun n : SupportedCurrent F => ‖currentWeight F K n.1‖) := by
  have h1 : Summable (fun f : F → ℕ => ‖∏ e : F, K e.1 ^ f e / (Nat.factorial (f e) : ℝ)‖) :=
    summable_norm_finset_prod F (fun e k => K e ^ k / (k.factorial : ℝ))
      (fun e _ => summable_norm_pow_div_factorial (K e))
  have h2 := (supportedCurrentEquiv F).summable_iff.mpr h1
  convert h2 using 1
  funext n
  exact congrArg norm (currentWeight_eq_prod_subtype F K n.1)

private lemma summable_currentWeight {W : Type*} [DecidableEq W]
    (F : Finset (Sym2 W)) (K : Sym2 W → ℝ) :
    Summable (fun n : SupportedCurrent F => currentWeight F K n.1) :=
  (summable_norm_currentWeight F K).of_norm

private lemma summable_norm_sourceCurrent {W : Type*} [Fintype W] [DecidableEq W]
    (F : Finset (Sym2 W)) (K : Sym2 W → ℝ) (A : Finset W) :
    Summable (fun n : SourceCurrent F A => ‖currentWeight F K n.1‖) := by
  let inj : SourceCurrent F A → SupportedCurrent F := fun n => ⟨n.1, n.2.1⟩
  have hinj : Function.Injective inj := fun a b h =>
    Subtype.ext (congrArg (fun x : SupportedCurrent F => x.1) h)
  exact ((summable_norm_currentWeight F K).comp_injective hinj).congr fun _ => rfl

private lemma summable_sourceCurrent {W : Type*} [Fintype W] [DecidableEq W]
    (F : Finset (Sym2 W)) (K : Sym2 W → ℝ) (A : Finset W) :
    Summable (fun n : SourceCurrent F A => currentWeight F K n.1) :=
  (summable_norm_sourceCurrent F K A).of_norm

private lemma currentZ_empty_pos {W : Type*} [Fintype W] [DecidableEq W]
    (F : Finset (Sym2 W)) (K : Sym2 W → ℝ) (hK : ∀ e ∈ F, 0 ≤ K e) :
    0 < currentZ F K ∅ := by
  let n₀ : SourceCurrent F ∅ :=
    ⟨0, ⟨fun _ _ => rfl, by
      ext v
      simp [currentSources, currentDegree]⟩⟩
  have hw0 : currentWeight F K n₀.1 = 1 := by
    simp [currentWeight, n₀]
  have hle : currentWeight F K n₀.1 ≤ currentZ F K ∅ :=
    (summable_sourceCurrent F K ∅).le_tsum n₀ fun n _ => currentWeight_nonneg F K hK n.1
  linarith

private lemma abs_isingSpin (b : Bool) : |isingSpin b| = 1 := by
  cases b <;> simp [isingSpin]

private lemma abs_edgeSpin {W : Type*} (σ : W → Bool) (e : Sym2 W) : |edgeSpin σ e| = 1 := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [edgeSpin_mk, abs_mul, abs_isingSpin, abs_isingSpin, mul_one]

private lemma abs_spinProd {W : Type*} (A : Finset W) (σ : W → Bool) : |spinProd A σ| = 1 := by
  unfold spinProd
  induction A using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, abs_mul, abs_isingSpin, ih, mul_one]

private lemma edgeSpin_pow_eq_prod {W : Type*} [Fintype W] [DecidableEq W]
    (e : Sym2 W) (he : ¬ e.IsDiag) (σ : W → Bool) (m : ℕ) :
    edgeSpin σ e ^ m = ∏ w : W, isingSpin (σ w) ^ (if w ∈ e then m else 0) := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := by simpa using he
    rw [edgeSpin_mk, mul_pow]
    have h1 : ∀ w : W, isingSpin (σ w) ^ (if w ∈ s(u, v) then m else 0) =
        if w ∈ ({u, v} : Finset W) then isingSpin (σ w) ^ m else 1 := by
      intro w
      by_cases hw : w ∈ s(u, v)
      · have hw' : w ∈ ({u, v} : Finset W) := by simpa [Sym2.mem_iff] using hw
        simp [hw, hw']
      · have hw' : w ∉ ({u, v} : Finset W) := by simpa [Sym2.mem_iff] using hw
        simp [hw, hw']
    simp_rw [h1]
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_pair huv]

private lemma prod_edgeSpin_pow_mul_spinProd {W : Type*} [Fintype W] [DecidableEq W]
    (F : Finset (Sym2 W)) (hF : ∀ e ∈ F, ¬ e.IsDiag) (n : Sym2 W → ℕ)
    (A : Finset W) (σ : W → Bool) :
    (∏ e ∈ F, edgeSpin σ e ^ n e) * spinProd A σ =
      ∏ w : W, isingSpin (σ w) ^ (currentDegree F n w + if w ∈ A then 1 else 0) := by
  have h1 : (∏ e ∈ F, edgeSpin σ e ^ n e) =
      ∏ w : W, isingSpin (σ w) ^ currentDegree F n w := by
    calc
      (∏ e ∈ F, edgeSpin σ e ^ n e)
          = ∏ e ∈ F, ∏ w : W, isingSpin (σ w) ^ (if w ∈ e then n e else 0) :=
            Finset.prod_congr rfl fun e he => edgeSpin_pow_eq_prod e (hF e he) σ (n e)
      _ = ∏ w : W, ∏ e ∈ F, isingSpin (σ w) ^ (if w ∈ e then n e else 0) := Finset.prod_comm
      _ = ∏ w : W, isingSpin (σ w) ^ currentDegree F n w := by
            refine Finset.prod_congr rfl fun w _ => ?_
            rw [Finset.prod_pow_eq_pow_sum]
            rfl
  have h2 : spinProd A σ = ∏ w : W, isingSpin (σ w) ^ (if w ∈ A then 1 else 0) := by
    unfold spinProd
    symm
    calc
      (∏ w : W, isingSpin (σ w) ^ (if w ∈ A then 1 else 0))
          = ∏ w ∈ Finset.univ, if w ∈ A then isingSpin (σ w) else 1 :=
            Finset.prod_congr rfl fun w _ => by split_ifs <;> simp
      _ = ∏ w ∈ Finset.univ ∩ A, isingSpin (σ w) :=
            Finset.prod_ite_mem Finset.univ A (fun w => isingSpin (σ w))
      _ = ∏ w ∈ A, isingSpin (σ w) := by rw [Finset.univ_inter]
  rw [h1, h2, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => by rw [← pow_add]

private lemma sum_prod_isingSpin_pow_eq {W : Type*} [Fintype W] (m : W → ℕ) :
    (∑ σ : W → Bool, ∏ w : W, isingSpin (σ w) ^ m w) =
      if ∀ w : W, Even (m w) then (2 : ℝ) ^ Fintype.card W else 0 := by
  rw [← Fintype.prod_sum (fun w b => isingSpin b ^ m w)]
  have hsite : ∀ w : W, (∑ b : Bool, isingSpin b ^ m w) = if Even (m w) then (2 : ℝ) else 0 := by
    intro w
    rw [Fintype.sum_bool]
    simp only [isingSpin, ↓reduceIte, Bool.false_eq_true, one_pow]
    by_cases h : Even (m w)
    · rw [if_pos h, h.neg_one_pow]; ring
    · rw [if_neg h, (Nat.not_even_iff_odd.mp h).neg_one_pow]; ring
  simp_rw [hsite]
  by_cases h : ∀ w : W, Even (m w)
  · rw [if_pos h]
    calc
      (∏ w : W, if Even (m w) then (2 : ℝ) else 0) = ∏ _w : W, (2 : ℝ) :=
        Finset.prod_congr rfl fun w _ => if_pos (h w)
      _ = (2 : ℝ) ^ Fintype.card W := by rw [Finset.prod_const, Finset.card_univ]
  · rw [if_neg h]
    push_neg at h
    obtain ⟨w₀, hw₀⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ w₀) (if_neg hw₀)

private lemma even_degree_add_iff {W : Type*} [Fintype W] [DecidableEq W]
    (F : Finset (Sym2 W)) (n : Sym2 W → ℕ) (A : Finset W) :
    (∀ w : W, Even (currentDegree F n w + if w ∈ A then 1 else 0)) ↔ currentSources F n = A := by
  rw [Finset.ext_iff]
  refine forall_congr' fun w => ?_
  simp only [currentSources, Finset.mem_filter, Finset.mem_univ, true_and, Nat.even_iff, Nat.odd_iff]
  by_cases hw : w ∈ A <;> simp [hw] <;> omega

private lemma ising_current_expansion {W : Type*} [Fintype W] [DecidableEq W]
    (F : Finset (Sym2 W)) (K : Sym2 W → ℝ) (hF : ∀ e ∈ F, ¬ e.IsDiag) (A : Finset W) :
    (∑ σ : W → Bool, isingWeight F K 0 σ * spinProd A σ) =
      (2 : ℝ) ^ Fintype.card W * currentZ F K A := by
  have hweight : ∀ σ : W → Bool,
      isingWeight F K 0 σ =
        ∑' n : SupportedCurrent F,
          currentWeight F K n.1 * (∏ e ∈ F, edgeSpin σ e ^ n.1 e) := by
    intro σ
    have hE0 : isingEnergy F K 0 σ = ∑ e ∈ F, K e * edgeSpin σ e := by
      simp [isingEnergy]
    rw [isingWeight, hE0, Real.exp_sum]
    have hexp : ∀ e ∈ F, Real.exp (K e * edgeSpin σ e) =
        ∑' k : ℕ, (K e * edgeSpin σ e) ^ k / (k.factorial : ℝ) :=
      fun e _ => (tsum_pow_div_factorial _).symm
    rw [Finset.prod_congr rfl hexp]
    rw [tsum_finset_prod F (fun e k => (K e * edgeSpin σ e) ^ k / (k.factorial : ℝ))
      (fun e _ => summable_norm_pow_div_factorial _)]
    rw [← (supportedCurrentEquiv F).tsum_eq]
    congr 1
    funext n
    simp only [supportedCurrentEquiv, Equiv.coe_fn_mk]
    rw [currentWeight_eq_prod_subtype]
    have hprod_att : (∏ e ∈ F, edgeSpin σ e ^ n.1 e) = ∏ e : F, edgeSpin σ e.1 ^ n.1 e.1 := by
      rw [Finset.univ_eq_attach, Finset.prod_attach F (fun e => edgeSpin σ e ^ n.1 e)]
    rw [hprod_att, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [mul_pow]
    ring
  have hterm : ∀ σ : W → Bool,
      isingWeight F K 0 σ * spinProd A σ =
        ∑' n : SupportedCurrent F,
          currentWeight F K n.1 * ((∏ e ∈ F, edgeSpin σ e ^ n.1 e) * spinProd A σ) := by
    intro σ
    rw [hweight σ, ← tsum_mul_right]
    congr 1
    funext n
    ring
  have hsumm : ∀ σ : W → Bool,
      Summable (fun n : SupportedCurrent F =>
        currentWeight F K n.1 * ((∏ e ∈ F, edgeSpin σ e ^ n.1 e) * spinProd A σ)) := by
    intro σ
    refine Summable.of_norm ?_
    have hnorm : (fun n : SupportedCurrent F =>
        ‖currentWeight F K n.1 * ((∏ e ∈ F, edgeSpin σ e ^ n.1 e) * spinProd A σ)‖) =
        fun n : SupportedCurrent F => ‖currentWeight F K n.1‖ := by
      funext n
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_spinProd, mul_one]
      have hprod_abs : |∏ e ∈ F, edgeSpin σ e ^ n.1 e| = 1 := by
        rw [Finset.abs_prod]
        exact Finset.prod_eq_one fun e _ => by rw [abs_pow, abs_edgeSpin, one_pow]
      rw [hprod_abs, mul_one]
    rw [hnorm]
    exact summable_norm_currentWeight F K
  simp_rw [hterm]
  rw [tsum_finset_sum Finset.univ _ (fun σ _ => hsumm σ)]
  have hinner : ∀ n : SupportedCurrent F,
      (∑ σ : W → Bool, currentWeight F K n.1 * ((∏ e ∈ F, edgeSpin σ e ^ n.1 e) * spinProd A σ)) =
      (2 : ℝ) ^ Fintype.card W * (if currentSources F n.1 = A then currentWeight F K n.1 else 0) := by
    intro n
    rw [← Finset.mul_sum]
    simp_rw [prod_edgeSpin_pow_mul_spinProd F hF n.1 A]
    have hsp := sum_prod_isingSpin_pow_eq (fun w => currentDegree F n.1 w + if w ∈ A then 1 else 0)
    have hsp_eq : (∑ x : W → Bool, ∏ w : W, isingSpin (x w) ^ (currentDegree F n.1 w + if w ∈ A then 1 else 0)) =
        if ∀ w : W, Even (currentDegree F n.1 w + if w ∈ A then 1 else 0) then (2 : ℝ) ^ Fintype.card W else 0 := by
      rw [← hsp]
      refine Finset.sum_congr (by ext x; simp) fun σ _ => ?_
      refine Finset.prod_congr rfl fun w _ => ?_
      by_cases hw : w ∈ A <;> simp [hw]
    rw [hsp_eq]
    by_cases hsrc : currentSources F n.1 = A
    · have hev : ∀ w : W, Even (currentDegree F n.1 w + if w ∈ A then 1 else 0) :=
        (even_degree_add_iff F n.1 A).mpr hsrc
      rw [if_pos hev, if_pos hsrc, mul_comm]
    · have hnev : ¬ ∀ w : W, Even (currentDegree F n.1 w + if w ∈ A then 1 else 0) :=
        fun hev => hsrc ((even_degree_add_iff F n.1 A).mp hev)
      rw [if_neg hnev, if_neg hsrc, mul_zero, mul_zero]
  simp_rw [hinner]
  rw [tsum_mul_left,
    tsum_subtype_if (fun n : SupportedCurrent F => currentSources F n.1 = A)
      (fun n => currentWeight F K n.1)]
  congr 1
  let eSub : {n : SupportedCurrent F // currentSources F n.1 = A} ≃ SourceCurrent F A :=
    { toFun := fun n => ⟨n.1.1, ⟨n.1.2, n.2⟩⟩
      invFun := fun n => ⟨⟨n.1, n.2.1⟩, n.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact eSub.tsum_eq (fun n : SourceCurrent F A => currentWeight F K n.1)

/-! ### Part 3: Ghost Graph Properties and Two-Point Function Identities -/

private def ghostBoundary (h : V → ℝ) : Finset V :=
  Finset.univ.filter (fun v : V => 0 < h v)

private lemma sym2_map_some_injective :
    Function.Injective (Sym2.map (Option.some : V → GhostV V)) := by
  intro e₁ e₂ h
  induction e₁ using Sym2.ind with
  | _ a b =>
    induction e₂ using Sym2.ind with
    | _ c d =>
      simp only [sym2_map_mk, Sym2.eq_iff, Option.some.injEq] at h ⊢
      exact h

private lemma ghost_edge_injective :
    Function.Injective (fun v : V => (s(none, some v) : Sym2 (GhostV V))) := by
  intro u v h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨_, huv⟩ | ⟨habs, _⟩
  · exact Option.some.inj huv
  · exact nomatch habs

private lemma ghostEdges_disjoint (E : Finset (Sym2 V)) (h : V → ℝ) :
    Disjoint (E.image (Sym2.map Option.some))
      ((ghostBoundary h).image (fun v => s(none, some v))) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  obtain ⟨e₀, _, rfl⟩ := Finset.mem_image.mp he1
  obtain ⟨v, _, hv⟩ := Finset.mem_image.mp he2
  induction e₀ using Sym2.ind with
  | _ a b =>
    simp only [sym2_map_mk, Sym2.eq_iff] at hv
    rcases hv with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact nomatch h1

private lemma ghostEdges_loopless (E : Finset (Sym2 V)) (h : V → ℝ)
    (hE : ∀ e ∈ E, ¬ e.IsDiag) :
    ∀ e ∈ ghostEdges E h, ¬ e.IsDiag := by
  intro e he
  rcases Finset.mem_union.mp he with he1 | he2
  · obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he1
    have hdiag := hE e₀ he₀
    induction e₀ using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by simpa using hdiag
      simpa using hab
  · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp he2
    simp

private lemma ghostCoupling_map_some (J : Sym2 V → ℝ) (h : V → ℝ) (e : Sym2 V) :
    ghostCoupling J h (Sym2.map Option.some e) = J e := by
  induction e using Sym2.ind with
  | _ u v => simp [ghostCoupling]

private lemma ghostCoupling_ghost (J : Sym2 V → ℝ) (h : V → ℝ) (v : V) :
    ghostCoupling J h s(none, some v) = h v := by
  simp [ghostCoupling]

private lemma ghostCoupling_pos (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (hJ : ∀ e ∈ E, 0 < J e) :
    ∀ e ∈ ghostEdges E h, 0 < ghostCoupling J h e := by
  intro e he
  rcases Finset.mem_union.mp he with he1 | he2
  · obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he1
    rw [ghostCoupling_map_some]
    exact hJ e₀ he₀
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he2
    rw [ghostCoupling_ghost]
    exact (Finset.mem_filter.mp hv).2

private def extendSpin (b : Bool) (σ : V → Bool) : GhostV V → Bool
  | none => b
  | some v => σ v

private lemma edgeSpin_not {W : Type*} (τ : W → Bool) (e : Sym2 W) :
    edgeSpin (fun w => !(τ w)) e = edgeSpin τ e := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [edgeSpin_mk, edgeSpin_mk, isingSpin_not, isingSpin_not, neg_mul_neg]

private lemma isingEnergy_ghost_true (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (hh : ∀ v, 0 ≤ h v) (σ : V → Bool) :
    isingEnergy (ghostEdges E h) (ghostCoupling J h) 0 (extendSpin true σ) =
      isingEnergy E J h σ := by
  simp only [isingEnergy, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  change (∑ e ∈ E.image (Sym2.map Option.some) ∪
      (ghostBoundary h).image (fun v => s(none, some v)),
      ghostCoupling J h e * edgeSpin (extendSpin true σ) e) = _
  rw [Finset.sum_union (ghostEdges_disjoint E h)]
  congr 1
  · rw [Finset.sum_image (fun a _ b _ hab => sym2_map_some_injective hab)]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [ghostCoupling_map_some]
    congr 1
    induction e using Sym2.ind with
    | _ u v => simp [edgeSpin_mk, extendSpin]
  · rw [Finset.sum_image (fun a _ b _ hab => ghost_edge_injective hab)]
    have hsum : (∑ v ∈ ghostBoundary h, ghostCoupling J h s(none, some v) *
        edgeSpin (extendSpin true σ) s(none, some v)) =
        ∑ v ∈ ghostBoundary h, h v * isingSpin (σ v) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [ghostCoupling_ghost, edgeSpin_mk]
      cases hσ : σ v <;> simp [extendSpin, isingSpin, hσ]
    rw [hsum]
    refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
    have hle : h v ≤ 0 := by
      simp only [ghostBoundary, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hv
      exact hv
    have h0 : h v = 0 := le_antisymm hle (hh v)
    simp [h0]

private lemma sum_ghost_isingWeight_eq_two_mul
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ) (hh : ∀ v, 0 ≤ h v)
    (f : (GhostV V → Bool) → ℝ) (hf_even : ∀ τ, f (fun w => !(τ w)) = f τ) :
    (∑ τ : GhostV V → Bool,
      isingWeight (ghostEdges E h) (ghostCoupling J h) 0 τ * f τ) =
    2 * ∑ σ : V → Bool, isingWeight E J h σ * f (extendSpin true σ) := by
  let eSpin : (GhostV V → Bool) ≃ Bool × (V → Bool) :=
    { toFun := fun τ => (τ none, fun v => τ (some v))
      invFun := fun p => extendSpin p.1 p.2
      left_inv := fun τ => funext fun w => by rcases w with _ | v <;> rfl
      right_inv := fun ⟨b, σ⟩ => Prod.ext rfl (funext fun _ => rfl) }
  rw [Fintype.sum_equiv eSpin _ (fun p =>
      isingWeight (ghostEdges E h) (ghostCoupling J h) 0 (extendSpin p.1 p.2) *
        f (extendSpin p.1 p.2)) (fun τ => by
      have hτ : extendSpin (eSpin τ).1 (eSpin τ).2 = τ := eSpin.left_inv τ
      rw [hτ])]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  have htrue : (∑ σ : V → Bool,
      isingWeight (ghostEdges E h) (ghostCoupling J h) 0 (extendSpin true σ) *
        f (extendSpin true σ)) =
      ∑ σ : V → Bool, isingWeight E J h σ * f (extendSpin true σ) := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [isingWeight, isingEnergy_ghost_true E J h hh σ, ← isingWeight]
  let flipAll : (V → Bool) ≃ (V → Bool) :=
    { toFun := fun σ v => !(σ v)
      invFun := fun σ v => !(σ v)
      left_inv := fun σ => funext fun v => Bool.not_not (σ v)
      right_inv := fun σ => funext fun v => Bool.not_not (σ v) }
  have hfalse : (∑ σ : V → Bool,
      isingWeight (ghostEdges E h) (ghostCoupling J h) 0 (extendSpin false σ) *
        f (extendSpin false σ)) =
      ∑ σ : V → Bool, isingWeight E J h σ * f (extendSpin true σ) := by
    rw [Fintype.sum_equiv flipAll _ (fun σ =>
        isingWeight E J h σ * f (extendSpin true σ))]
    intro σ
    have hext : extendSpin false σ = fun w => !(extendSpin true (flipAll σ) w) := by
      funext w
      rcases w with _ | v
      · rfl
      · simp [extendSpin, flipAll]
    rw [hext, hf_even]
    have hw : isingWeight (ghostEdges E h) (ghostCoupling J h) 0
        (fun w => !(extendSpin true (flipAll σ) w)) =
        isingWeight E J h (flipAll σ) := by
      simp only [isingWeight, isingEnergy, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      have hsame : (∑ e ∈ ghostEdges E h, ghostCoupling J h e *
          edgeSpin (fun w => !(extendSpin true (flipAll σ) w)) e) =
          isingEnergy (ghostEdges E h) (ghostCoupling J h) 0 (extendSpin true (flipAll σ)) := by
        simp only [isingEnergy, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
        exact Finset.sum_congr rfl fun e _ => by rw [edgeSpin_not]
      rw [hsame, isingEnergy_ghost_true E J h hh (flipAll σ)]
      rfl
    rw [hw]
  rw [htrue, hfalse, two_mul]

private lemma spinProd_symmDiff_pair {W : Type*} [DecidableEq W] (x y : W) (σ : W → Bool) :
    spinProd (symmDiff {x} {y}) σ = isingSpin (σ x) * isingSpin (σ y) := by
  rw [← spinProd_mul]
  simp [spinProd]

private lemma freeTwoPoint_eq_currentZ_div (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (x y : V) :
    freeTwoPoint E J x y = currentZ E J (symmDiff {x} {y}) / currentZ E J ∅ := by
  unfold freeTwoPoint isingExpect isingZ
  have hnum : (∑ σ : V → Bool, isingWeight E J 0 σ * (isingSpin (σ x) * isingSpin (σ y))) =
      (2 : ℝ) ^ Fintype.card V * currentZ E J (symmDiff {x} {y}) := by
    simp_rw [← spinProd_symmDiff_pair x y]
    exact ising_current_expansion E J hE (symmDiff {x} {y})
  have hden : (∑ σ : V → Bool, isingWeight E J 0 σ) =
      (2 : ℝ) ^ Fintype.card V * currentZ E J ∅ := by
    have h1 := ising_current_expansion E J hE ∅
    simpa [spinProd] using h1
  rw [hnum, hden]
  have h2ne : ((2 : ℝ) ^ Fintype.card V) ≠ 0 := by positivity
  exact mul_div_mul_left _ _ h2ne

private lemma plusTwoPoint_eq_currentZ_div (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hh : ∀ v, 0 ≤ h v) (x y : V) :
    plusTwoPoint E J h x y =
      currentZ (ghostEdges E h) (ghostCoupling J h) (symmDiff {some x} {some y}) /
      currentZ (ghostEdges E h) (ghostCoupling J h) ∅ := by
  have hEg := ghostEdges_loopless E h hE
  have hnum1 := ising_current_expansion (ghostEdges E h) (ghostCoupling J h) hEg
    (symmDiff {some x} {some y})
  have hnum2 := sum_ghost_isingWeight_eq_two_mul E J h hh
    (spinProd (symmDiff {some x} {some y})) (fun τ => by
      rw [spinProd_symmDiff_pair, spinProd_symmDiff_pair, isingSpin_not, isingSpin_not, neg_mul_neg])
  have hden1 := ising_current_expansion (ghostEdges E h) (ghostCoupling J h) hEg ∅
  have hden2 := sum_ghost_isingWeight_eq_two_mul E J h hh
    (spinProd ∅) (fun _ => by simp [spinProd])
  have hnum_eq : 2 * (∑ σ : V → Bool, isingWeight E J h σ * (isingSpin (σ x) * isingSpin (σ y))) =
      (2 : ℝ) ^ Fintype.card (GhostV V) *
        currentZ (ghostEdges E h) (ghostCoupling J h) (symmDiff {some x} {some y}) := by
    have hsp : ∀ σ : V → Bool,
        spinProd (symmDiff {some x} {some y}) (extendSpin true σ) =
          isingSpin (σ x) * isingSpin (σ y) := by
      intro σ
      rw [spinProd_symmDiff_pair]
      rfl
    simp_rw [hsp] at hnum2
    linarith
  have hden_eq : 2 * isingZ E J h =
      (2 : ℝ) ^ Fintype.card (GhostV V) * currentZ (ghostEdges E h) (ghostCoupling J h) ∅ := by
    simp only [spinProd, Finset.prod_empty, mul_one] at hden1 hden2
    unfold isingZ
    linarith
  unfold plusTwoPoint isingExpect
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have hpow : ((2 : ℝ) ^ Fintype.card (GhostV V)) ≠ 0 := by positivity
  rw [← mul_div_mul_left _ _ h2, hnum_eq, hden_eq, mul_div_mul_left _ _ hpow]

private lemma doubleCurrent_denom_eq (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ) :
    (∑' p : SourceCurrent E ∅ × SourceCurrent (ghostEdges E h) ∅,
      currentWeight E J p.1.1 * currentWeight (ghostEdges E h) (ghostCoupling J h) p.2.1) =
    currentZ E J ∅ * currentZ (ghostEdges E h) (ghostCoupling J h) ∅ :=
  (tsum_prod_mul (summable_norm_sourceCurrent E J ∅)
    (summable_norm_sourceCurrent (ghostEdges E h) (ghostCoupling J h) ∅)).symm

private lemma doubleCurrent_denom_pos (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (hJ : ∀ e ∈ E, 0 < J e) :
    0 < currentZ E J ∅ * currentZ (ghostEdges E h) (ghostCoupling J h) ∅ :=
  mul_pos
    (currentZ_empty_pos E J fun e he => le_of_lt (hJ e he))
    (currentZ_empty_pos (ghostEdges E h) (ghostCoupling J h)
      fun e he => le_of_lt (ghostCoupling_pos E J h hJ e he))

private lemma freeTwoPoint_nonneg (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (x y : V) :
    0 ≤ freeTwoPoint E J x y := by
  have hspin : (fun σ : V → Bool => isingSpin (σ x) * isingSpin (σ y)) =
      spinProd (symmDiff {x} {y}) :=
    funext fun σ => (spinProd_symmDiff_pair x y σ).symm
  unfold freeTwoPoint
  rw [hspin]
  exact ising_griffiths_first E J 0 hJ (fun _ => le_refl 0) (symmDiff {x} {y})

private lemma plusTwoPoint_le_one (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ) (x y : V) :
    plusTwoPoint E J h x y ≤ 1 := by
  unfold plusTwoPoint isingExpect
  rw [div_le_one (isingZ_pos E J h)]
  unfold isingZ
  refine Finset.sum_le_sum fun σ _ => ?_
  have hw : 0 ≤ isingWeight E J h σ := le_of_lt (isingWeight_pos E J h σ)
  have hspin : isingSpin (σ x) * isingSpin (σ y) ≤ 1 := by
    cases σ x <;> cases σ y <;> simp [isingSpin] <;> norm_num
  nlinarith

private lemma freeTwoPoint_self (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (x : V) :
    freeTwoPoint E J x x = 1 := by
  unfold freeTwoPoint isingExpect isingZ
  simp_rw [isingSpin_mul_self, mul_one]
  exact div_self (ne_of_gt (isingZ_pos E J 0))

private lemma plusTwoPoint_self (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ) (x : V) :
    plusTwoPoint E J h x x = 1 := by
  unfold plusTwoPoint isingExpect isingZ
  simp_rw [isingSpin_mul_self, mul_one]
  exact div_self (ne_of_gt (isingZ_pos E J h))

/-! ### Part 4: Parity, Graph Connectivity, and Handshaking Lemmas -/

private lemma sum_mod_two_congr {ι : Type*} (s : Finset ι) (f g : ι → ℕ)
    (h : ∀ i ∈ s, f i % 2 = g i % 2) :
    (∑ i ∈ s, f i) % 2 = (∑ i ∈ s, g i) % 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.add_mod, Nat.add_mod,
      h a (Finset.mem_insert_self a t), ih fun i hi => h i (Finset.mem_insert_of_mem hi)]
    omega

private lemma sum_mod_two_eq_card_filter_odd {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ s, f i) % 2 = (s.filter (fun i => Odd (f i))).card % 2 := by
  have h1 : (s.filter (fun i => Odd (f i))).card = ∑ i ∈ s, if Odd (f i) then 1 else 0 := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [h1]
  refine sum_mod_two_congr s f (fun i => if Odd (f i) then 1 else 0) fun i _ => ?_
  by_cases hi : Odd (f i)
  · rw [if_pos hi, Nat.odd_iff.mp hi]
  · rw [if_neg hi]
    have hev : Even (f i) := Nat.not_odd_iff_even.mp hi
    rw [Nat.even_iff.mp hev]

private lemma edgeSetGraph_reachable_mono {W : Type*} {U₁ U₂ : Finset (Sym2 W)}
    (hU : U₁ ⊆ U₂) {x y : W} (hconn : (edgeSetGraph U₁).Reachable x y) :
    (edgeSetGraph U₂).Reachable x y := by
  obtain ⟨p⟩ := hconn
  induction p with
  | nil => exact ⟨SimpleGraph.Walk.nil⟩
  | cons hadj _ ih =>
    obtain ⟨q⟩ := ih
    exact ⟨SimpleGraph.Walk.cons ⟨hadj.1, hU hadj.2⟩ q⟩

private lemma exists_simple_path_edges {W : Type*} [Fintype W] [DecidableEq W]
    {U : Finset (Sym2 W)} {x y : W} (hconn : (edgeSetGraph U).Reachable x y) :
    ∃ γ : Finset (Sym2 W), γ ⊆ U ∧ (∀ e ∈ γ, ¬ e.IsDiag) ∧
      currentSources γ (fun _ => 1) = symmDiff {x} {y} := by
  obtain ⟨p⟩ := hconn
  induction p with
  | nil =>
    refine ⟨∅, Finset.empty_subset _, by simp, ?_⟩
    ext v
    simp [currentSources, currentDegree, Finset.mem_symmDiff]
  | @cons u z y hadj q ih =>
    obtain ⟨γ', hγ'U, hγ'diag, hγ'src⟩ := ih
    refine ⟨symmDiff {s(u, z)} γ', ?_, ?_, ?_⟩
    · intro e he
      rw [Finset.mem_symmDiff] at he
      rcases he with ⟨he1, _⟩ | ⟨he2, _⟩
      · rw [Finset.mem_singleton.mp he1]
        exact hadj.2
      · exact hγ'U he2
    · intro e he
      rw [Finset.mem_symmDiff] at he
      rcases he with ⟨he1, _⟩ | ⟨he2, _⟩
      · rw [Finset.mem_singleton.mp he1]
        simpa using hadj.1
      · exact hγ'diag e he2
    · ext v
      simp only [currentSources, Finset.mem_filter, Finset.mem_univ, true_and, Nat.odd_iff]
      have hdeg_mod : currentDegree (symmDiff {s(u, z)} γ') (fun _ => 1) v % 2 =
          ((if v ∈ s(u, z) then 1 else 0) + currentDegree γ' (fun _ => 1) v) % 2 := by
        by_cases he : s(u, z) ∈ γ'
        · have hsd : symmDiff {s(u, z)} γ' = γ'.erase s(u, z) := by
            ext e
            simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
            by_cases h1 : e = s(u, z)
            · subst h1; simp [he]
            · simp [h1]
          rw [hsd]
          have hadd : currentDegree γ' (fun _ => 1) v =
              (if v ∈ s(u, z) then 1 else 0) +
                currentDegree (γ'.erase s(u, z)) (fun _ => 1) v := by
            unfold currentDegree
            exact (Finset.add_sum_erase γ' (fun e => if v ∈ e then 1 else 0) he).symm
          omega
        · have hsd : symmDiff {s(u, z)} γ' = insert s(u, z) γ' := by
            ext e
            simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
            by_cases h1 : e = s(u, z)
            · subst h1; simp [he]
            · simp [h1]
          rw [hsd]
          unfold currentDegree
          rw [Finset.sum_insert he]
      have hv_edge : v ∈ s(u, z) ↔ v ∈ symmDiff ({u} : Finset W) {z} := by
        simp only [Sym2.mem_iff, Finset.mem_symmDiff, Finset.mem_singleton]
        have huz : u ≠ z := hadj.1
        constructor
        · rintro (rfl | rfl)
          · exact Or.inl ⟨rfl, huz⟩
          · exact Or.inr ⟨rfl, huz.symm⟩
        · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
          · exact Or.inl rfl
          · exact Or.inr rfl
      have hv_ih : currentDegree γ' (fun _ => 1) v % 2 = 1 ↔ v ∈ symmDiff ({z} : Finset W) {y} := by
        have hmem := Finset.ext_iff.mp hγ'src v
        simpa [currentSources, Nat.odd_iff] using hmem
      have hv_sd : v ∈ symmDiff ({u} : Finset W) {y} ↔
          ((v ∈ symmDiff ({u} : Finset W) {z}) ↔ ¬ (v ∈ symmDiff ({z} : Finset W) {y})) := by
        simp only [Finset.mem_symmDiff, Finset.mem_singleton]
        tauto
      rw [hdeg_mod, hv_sd, ← hv_edge, ← hv_ih]
      by_cases hve : v ∈ s(u, z) <;> simp [hve] <;> omega

private lemma reachable_of_currentSources_eq_symmDiff {W : Type*} [Fintype W] [DecidableEq W]
    (F : Finset (Sym2 W)) (hF : ∀ e ∈ F, ¬ e.IsDiag) (n : Sym2 W → ℕ) (x y : W)
    (hsrc : currentSources F n = symmDiff {x} {y}) :
    (edgeSetGraph (occupiedEdges F n)).Reachable x y := by
  by_cases hxy : x = y
  · subst hxy; exact ⟨SimpleGraph.Walk.nil⟩
  let G := edgeSetGraph (occupiedEdges F n)
  let C : Finset W := Finset.univ.filter (fun v => G.Reachable x v)
  have hxC : x ∈ C := by
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨SimpleGraph.Walk.nil⟩
  by_contra hy_not
  have hyC : y ∉ C := by
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hy_not
  have hsum_even : (∑ v ∈ C, currentDegree F n v) % 2 = 0 := by
    have hswap : (∑ v ∈ C, currentDegree F n v) =
        ∑ e ∈ F, (∑ v ∈ C, if v ∈ e then 1 else 0) * n e := by
      unfold currentDegree
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
    rw [hswap]
    have hzero : (∑ e ∈ F, (∑ v ∈ C, if v ∈ e then 1 else 0) * n e) % 2 =
        (∑ _e ∈ F, (0 : ℕ)) % 2 := by
      refine sum_mod_two_congr F _ (fun _ => 0) fun e he => ?_
      by_cases hne : n e = 0
      · simp [hne]
      · have hpos : 0 < n e := Nat.pos_of_ne_zero hne
        have heocc : e ∈ occupiedEdges F n := Finset.mem_filter.mpr ⟨he, hpos⟩
        have hdiag := hF e he
        induction e using Sym2.ind with
        | _ u w =>
          have huw : u ≠ w := by simpa using hdiag
          have hadj : G.Adj u w := ⟨huw, heocc⟩
          have hiff : u ∈ C ↔ w ∈ C := by
            simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨p⟩; exact ⟨p.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)⟩
            · rintro ⟨p⟩; exact ⟨p.append (SimpleGraph.Walk.cons hadj.symm SimpleGraph.Walk.nil)⟩
          have hcard : (∑ v ∈ C, if v ∈ s(u, w) then 1 else 0) = if u ∈ C then 2 else 0 := by
            have h1 : ∀ v : W, (if v ∈ s(u, w) then (1 : ℕ) else 0) =
                (if v = u then 1 else 0) + (if v = w then 1 else 0) := by
              intro v
              simp only [Sym2.mem_iff]
              by_cases hvu : v = u
              · subst hvu; simp [huw]
              · by_cases hvw : v = w
                · subst hvw; simp [huw.symm]
                · simp [hvu, hvw]
            simp_rw [h1]
            rw [Finset.sum_add_distrib]
            simp only [Finset.sum_ite_eq', hiff]
            split_ifs <;> omega
          rw [hcard]
          split_ifs <;> omega
    simpa using hzero
  have hfilt : C.filter (fun v => Odd (currentDegree F n v)) = {x} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_singleton]
    have hmem : Odd (currentDegree F n v) ↔ v ∈ symmDiff ({x} : Finset W) {y} := by
      have hm := Finset.ext_iff.mp hsrc v
      simpa [currentSources] using hm
    rw [hmem, Finset.mem_symmDiff]
    simp only [Finset.mem_singleton]
    constructor
    · rintro ⟨hvC, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
      · rfl
      · exact absurd hvC hyC
    · rintro rfl
      exact ⟨hxC, Or.inl ⟨rfl, hxy⟩⟩
  have hodd := sum_mod_two_eq_card_filter_odd C (currentDegree F n)
  rw [hsum_even, hfilt, Finset.card_singleton] at hodd
  omega

private lemma ghost_walk_hits_boundary_or_internal (E : Finset (Sym2 V)) (h : V → ℝ)
    (n₁ : Sym2 V → ℕ) (n₂ : Sym2 (GhostV V) → ℕ) {u : V} {w : GhostV V}
    (p : (edgeSetGraph (occupiedEdges (ghostEdges E h) n₂)).Walk (some u) w) :
    (∃ b : V, 0 < h b ∧ (edgeSetGraph (unionInternalOccupied E n₁ n₂)).Reachable u b) ∨
    (∃ z : V, w = some z ∧ (edgeSetGraph (unionInternalOccupied E n₁ n₂)).Reachable u z) := by
  generalize ha : (some u : GhostV V) = a at p
  induction p generalizing u with
  | nil =>
    right
    exact ⟨u, ha.symm, ⟨SimpleGraph.Walk.nil⟩⟩
  | @cons a v w hadj q ih =>
    subst ha
    rcases v with _ | u'
    · left
      have he_mem : s(some u, none) ∈ occupiedEdges (ghostEdges E h) n₂ := hadj.2
      have he_ghost : s(none, some u) ∈ ghostEdges E h := by
        simpa [Sym2.eq_swap] using (Finset.mem_filter.mp he_mem).1
      rcases Finset.mem_union.mp he_ghost with h1 | h2
      · exfalso
        obtain ⟨e₀, _, he₀⟩ := Finset.mem_image.mp h1
        induction e₀ using Sym2.ind with
        | _ a₁ a₂ =>
          simp only [sym2_map_mk, Sym2.eq_iff] at he₀
          simp at he₀
      · obtain ⟨b, hb, hbeq⟩ := Finset.mem_image.mp h2
        have hbu : b = u := ghost_edge_injective hbeq
        subst hbu
        exact ⟨b, (Finset.mem_filter.mp hb).2, ⟨SimpleGraph.Walk.nil⟩⟩
    · have huu' : u ≠ u' := fun heq => hadj.1 (congrArg Option.some heq)
      have he_occ := Finset.mem_filter.mp hadj.2
      have he_mem : s(u, u') ∈ E := by
        rcases Finset.mem_union.mp he_occ.1 with h1 | h2
        · obtain ⟨e₀, he₀, hmap⟩ := Finset.mem_image.mp h1
          have hEq : e₀ = s(u, u') := sym2_map_some_injective (by simpa [sym2_map_mk] using hmap)
          rwa [← hEq]
        · exfalso
          obtain ⟨b, _, hbeq⟩ := Finset.mem_image.mp h2
          rw [Sym2.eq_iff] at hbeq
          rcases hbeq with ⟨hc, _⟩ | ⟨hc, _⟩ <;> exact nomatch hc
      have he_U : s(u, u') ∈ unionInternalOccupied E n₁ n₂ := by
        refine Finset.mem_filter.mpr ⟨he_mem, Or.inr ?_⟩
        simpa [sym2_map_mk] using he_occ.2
      have hadj_U : (edgeSetGraph (unionInternalOccupied E n₁ n₂)).Adj u u' := ⟨huu', he_U⟩
      rcases ih rfl with ⟨b, hb, ⟨r⟩⟩ | ⟨z, hw, ⟨r⟩⟩
      · left; exact ⟨b, hb, ⟨SimpleGraph.Walk.cons hadj_U r⟩⟩
      · right; exact ⟨z, hw, ⟨SimpleGraph.Walk.cons hadj_U r⟩⟩

private lemma exists_boundary_reachable_of_ghost_path (E : Finset (Sym2 V)) (h : V → ℝ)
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (n₁ : Sym2 V → ℕ) (n₂ : Sym2 (GhostV V) → ℕ) (x y : V)
    (hsrc : currentSources (ghostEdges E h) n₂ = symmDiff {some x} {some y})
    (hnot : ¬ (edgeSetGraph (unionInternalOccupied E n₁ n₂)).Reachable x y) :
    ∃ b : V, 0 < h b ∧ (edgeSetGraph (unionInternalOccupied E n₁ n₂)).Reachable x b := by
  have hreach := reachable_of_currentSources_eq_symmDiff
    (ghostEdges E h) (ghostEdges_loopless E h hE) n₂ (some x) (some y) hsrc
  obtain ⟨p⟩ := hreach
  rcases ghost_walk_hits_boundary_or_internal E h n₁ n₂ p with hleft | ⟨z, hz, hxz⟩
  · exact hleft
  · have hzy : y = z := Option.some.inj hz
    subst hzy
    exact absurd hxz hnot

/-! ### Part 5: Box Decomposition and Parallel-Copy Switching Involution -/

private abbrev BoxKey (E : Finset (Sym2 V)) (h : V → ℝ) :=
  (E → ℕ) × (ghostBoundary h → ℕ)

private abbrev BoxFiber (E : Finset (Sym2 V)) (k : E → ℕ) :=
  {m : E → ℕ // ∀ e : E, m e ≤ k e}

private def boxFiberEquivFin (E : Finset (Sym2 V)) (k : E → ℕ) :
    BoxFiber E k ≃ ((e : E) → Fin (k e + 1)) where
  toFun m e := ⟨m.1 e, Nat.lt_succ_of_le (m.2 e)⟩
  invFun f := ⟨fun e => (f e).1, fun e => Nat.le_of_lt_succ (f e).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance instFintypeBoxFiber (E : Finset (Sym2 V)) (k : E → ℕ) :
    Fintype (BoxFiber E k) :=
  Fintype.ofEquiv ((e : E) → Fin (k e + 1)) (boxFiberEquivFin E k).symm

private def n₁OfBoxVal (E : Finset (Sym2 V)) (m : E → ℕ) (e : Sym2 V) : ℕ :=
  if he : e ∈ E then m ⟨e, he⟩ else 0

private def n₂OfBoxVal (E : Finset (Sym2 V)) (h : V → ℝ)
    (k : E → ℕ) (g : ghostBoundary h → ℕ) (m : E → ℕ) : Sym2 (GhostV V) → ℕ :=
  Sym2.lift
    ⟨fun a b =>
      match a, b with
      | some u, some v =>
          if he : s(u, v) ∈ E then k ⟨s(u, v), he⟩ - m ⟨s(u, v), he⟩ else 0
      | none, some v =>
          if hv : v ∈ ghostBoundary h then g ⟨v, hv⟩ else 0
      | some v, none =>
          if hv : v ∈ ghostBoundary h then g ⟨v, hv⟩ else 0
      | none, none => 0,
     fun a b => by
      rcases a with _ | a <;> rcases b with _ | b
      · rfl
      · rfl
      · rfl
      · dsimp only
        generalize h1 : s(a, b) = e₁
        generalize h2 : s(b, a) = e₂
        have heq : e₁ = e₂ := by rw [← h1, ← h2, Sym2.eq_swap]
        subst heq
        rfl⟩

private lemma n₂OfBoxVal_map_some (E : Finset (Sym2 V)) (h : V → ℝ)
    (k : E → ℕ) (g : ghostBoundary h → ℕ) (m : E → ℕ) (e : Sym2 V) :
    n₂OfBoxVal E h k g m (Sym2.map Option.some e) =
      if he : e ∈ E then k ⟨e, he⟩ - m ⟨e, he⟩ else 0 := by
  induction e using Sym2.ind with
  | _ u v => simp [n₂OfBoxVal]

private lemma n₂OfBoxVal_ghost (E : Finset (Sym2 V)) (h : V → ℝ)
    (k : E → ℕ) (g : ghostBoundary h → ℕ) (m : E → ℕ) (v : V) :
    n₂OfBoxVal E h k g m s(none, some v) =
      if hv : v ∈ ghostBoundary h then g ⟨v, hv⟩ else 0 := by
  simp [n₂OfBoxVal]

private lemma n₂OfBoxVal_support (E : Finset (Sym2 V)) (h : V → ℝ)
    (k : E → ℕ) (g : ghostBoundary h → ℕ) (m : E → ℕ) :
    ∀ e ∉ ghostEdges E h, n₂OfBoxVal E h k g m e = 0 := by
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    rcases a with _ | a <;> rcases b with _ | b
    · simp [n₂OfBoxVal]
    · simp only [n₂OfBoxVal, Sym2.lift_mk]
      rw [dif_neg]
      intro hv
      exact he (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv))
    · simp only [n₂OfBoxVal, Sym2.lift_mk]
      rw [dif_neg]
      intro hv
      have hmem : s(some a, none) ∈ ghostEdges E h := by
        rw [Sym2.eq_swap]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv)
      exact he hmem
    · simp only [n₂OfBoxVal, Sym2.lift_mk]
      rw [dif_neg]
      intro hmem
      have hmap : s(some a, some b) = Sym2.map Option.some s(a, b) := rfl
      rw [hmap] at he
      exact he (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hmem))

private def boxOccupied (E : Finset (Sym2 V)) (k : E → ℕ) : Finset (Sym2 V) :=
  E.filter (fun e => if he : e ∈ E then 0 < k ⟨e, he⟩ else False)

private lemma unionInternalOccupied_ofBox (E : Finset (Sym2 V)) (h : V → ℝ)
    (k : E → ℕ) (g : ghostBoundary h → ℕ) (m : BoxFiber E k) :
    unionInternalOccupied E (n₁OfBoxVal E m.1) (n₂OfBoxVal E h k g m.1) = boxOccupied E k := by
  ext e
  simp only [unionInternalOccupied, boxOccupied, Finset.mem_filter]
  constructor
  · rintro ⟨he, hpos⟩
    refine ⟨he, ?_⟩
    rw [dif_pos he]
    rw [n₁OfBoxVal, dif_pos he, n₂OfBoxVal_map_some, dif_pos he] at hpos
    have hm := m.2 ⟨e, he⟩
    omega
  · rintro ⟨he, hpos⟩
    refine ⟨he, ?_⟩
    rw [dif_pos he] at hpos
    rw [n₁OfBoxVal, dif_pos he, n₂OfBoxVal_map_some, dif_pos he]
    have hm := m.2 ⟨e, he⟩
    omega

private lemma sigma_box_ext {α β : Type*} {P : α → β → Prop}
    {a₁ a₂ : α} {b₁ : {b // P a₁ b}} {b₂ : {b // P a₂ b}}
    (ha : a₁ = a₂) (hb : b₁.1 = b₂.1) :
    (⟨a₁, b₁⟩ : Σ a, {b // P a b}) = ⟨a₂, b₂⟩ := by
  subst ha
  congr 1
  exact Subtype.ext hb

private def boxEquiv (E : Finset (Sym2 V)) (h : V → ℝ) :
    (SupportedCurrent E × SupportedCurrent (ghostEdges E h)) ≃
      Σ p : BoxKey E h, BoxFiber E p.1 where
  toFun p :=
    ⟨(fun e => p.1.1 e.1 + p.2.1 (Sym2.map Option.some e.1),
      fun v => p.2.1 s(none, some v.1)),
     ⟨fun e => p.1.1 e.1, fun _ => Nat.le_add_right _ _⟩⟩
  invFun s :=
    (⟨n₁OfBoxVal E s.2.1, fun e he => dif_neg he⟩,
     ⟨n₂OfBoxVal E h s.1.1 s.1.2 s.2.1, n₂OfBoxVal_support E h s.1.1 s.1.2 s.2.1⟩)
  left_inv p := by
    refine Prod.ext (Subtype.ext (funext fun e => ?_)) (Subtype.ext (funext fun e => ?_))
    · by_cases he : e ∈ E
      · simp [n₁OfBoxVal, he]
      · simp [n₁OfBoxVal, he, p.1.2 e he]
    · induction e using Sym2.ind with
      | _ a b =>
        rcases a with _ | a <;> rcases b with _ | b
        · have hnot : (s(none, none) : Sym2 (GhostV V)) ∉ ghostEdges E h := by
            intro hmem
            rcases Finset.mem_union.mp hmem with h1 | h2
            · obtain ⟨e₀, _, he₀⟩ := Finset.mem_image.mp h1
              induction e₀ using Sym2.ind with
              | _ u v =>
                simp only [sym2_map_mk, Sym2.eq_iff] at he₀
                simp at he₀
            · obtain ⟨v, _, hv⟩ := Finset.mem_image.mp h2
              rw [Sym2.eq_iff] at hv
              simp at hv
          simp [n₂OfBoxVal, p.2.2 _ hnot]
        · by_cases hv : b ∈ ghostBoundary h
          · simp [n₂OfBoxVal, hv]
          · have hnot : (s(none, some b) : Sym2 (GhostV V)) ∉ ghostEdges E h := by
              intro hmem
              rcases Finset.mem_union.mp hmem with h1 | h2
              · obtain ⟨e₀, _, he₀⟩ := Finset.mem_image.mp h1
                induction e₀ using Sym2.ind with
                | _ u v =>
                  simp only [sym2_map_mk, Sym2.eq_iff] at he₀
                  simp at he₀
              · obtain ⟨v, hv', hveq⟩ := Finset.mem_image.mp h2
                exact hv (ghost_edge_injective hveq ▸ hv')
            simp [n₂OfBoxVal, hv, p.2.2 _ hnot]
        · by_cases hv : a ∈ ghostBoundary h
          · rw [Sym2.eq_swap]
            simp [n₂OfBoxVal, hv]
          · have hnot : (s(some a, none) : Sym2 (GhostV V)) ∉ ghostEdges E h := by
              rw [Sym2.eq_swap]
              intro hmem
              rcases Finset.mem_union.mp hmem with h1 | h2
              · obtain ⟨e₀, _, he₀⟩ := Finset.mem_image.mp h1
                induction e₀ using Sym2.ind with
                | _ u v =>
                  simp only [sym2_map_mk, Sym2.eq_iff] at he₀
                  simp at he₀
              · obtain ⟨v, hv', hveq⟩ := Finset.mem_image.mp h2
                exact hv (ghost_edge_injective hveq ▸ hv')
            simp [n₂OfBoxVal, hv, p.2.2 _ hnot]
        · by_cases he : s(a, b) ∈ E
          · simp only [n₂OfBoxVal, Sym2.lift_mk, dif_pos he]
            exact Nat.add_sub_cancel_left _ _
          · have hnot : (s(some a, some b) : Sym2 (GhostV V)) ∉ ghostEdges E h := by
              intro hmem
              rcases Finset.mem_union.mp hmem with h1 | h2
              · obtain ⟨e₀, he₀, heq⟩ := Finset.mem_image.mp h1
                have hEq : e₀ = s(a, b) :=
                  sym2_map_some_injective (by simpa [sym2_map_mk] using heq)
                exact he (hEq ▸ he₀)
              · obtain ⟨v, _, hv⟩ := Finset.mem_image.mp h2
                rw [Sym2.eq_iff] at hv
                rcases hv with ⟨hc, _⟩ | ⟨hc, _⟩ <;> exact nomatch hc
            simp [n₂OfBoxVal, he, p.2.2 _ hnot]
  right_inv s := by
    rcases s with ⟨⟨k, g⟩, m⟩
    refine sigma_box_ext (P := fun (p : BoxKey E h) (m : E → ℕ) => ∀ e : E, m e ≤ p.1 e)
      (Prod.ext (funext fun e => ?_) (funext fun v => ?_)) (funext fun e => ?_)
    · dsimp only
      rw [n₁OfBoxVal, dif_pos e.2, n₂OfBoxVal_map_some, dif_pos e.2]
      exact Nat.add_sub_of_le (m.2 e)
    · dsimp only
      rw [n₂OfBoxVal_ghost, dif_pos v.2]
    · dsimp only
      rw [n₁OfBoxVal, dif_pos e.2]

private def boxWeight (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (k : E → ℕ) (g : ghostBoundary h → ℕ) : ℝ :=
  (∏ e : E, J e.1 ^ k e / ((k e).factorial : ℝ)) *
    (∏ v : ghostBoundary h, h v.1 ^ g v / ((g v).factorial : ℝ))

private lemma pow_div_fact_mul_sub (a : ℝ) {r n : ℕ} (hr : r ≤ n) :
    (a ^ r / (r.factorial : ℝ)) * (a ^ (n - r) / ((n - r).factorial : ℝ)) =
      (a ^ n / (n.factorial : ℝ)) * (Nat.choose n r : ℝ) := by
  have h1 : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have h2 : ((n - r).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - r))
  have h3 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hch : (Nat.choose n r : ℝ) * (r.factorial : ℝ) * ((n - r).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hr
  have hpow : a ^ r * a ^ (n - r) = a ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hr]
  field_simp
  rw [← hch, ← hpow]
  ring

private lemma weight_ofBox_eq (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (k : E → ℕ) (g : ghostBoundary h → ℕ) (m : BoxFiber E k) :
    currentWeight E J (n₁OfBoxVal E m.1) *
      currentWeight (ghostEdges E h) (ghostCoupling J h) (n₂OfBoxVal E h k g m.1) =
    boxWeight E J h k g * ∏ e : E, (Nat.choose (k e) (m.1 e) : ℝ) := by
  have hw1 : currentWeight E J (n₁OfBoxVal E m.1) =
      ∏ e : E, J e.1 ^ m.1 e / ((m.1 e).factorial : ℝ) := by
    rw [currentWeight_eq_prod_subtype]
    exact Finset.prod_congr rfl fun e _ => by simp [n₁OfBoxVal, e.2]
  have hw2 : currentWeight (ghostEdges E h) (ghostCoupling J h) (n₂OfBoxVal E h k g m.1) =
      (∏ e : E, J e.1 ^ (k e - m.1 e) / ((k e - m.1 e).factorial : ℝ)) *
      (∏ v : ghostBoundary h, h v.1 ^ g v / ((g v).factorial : ℝ)) := by
    unfold currentWeight
    change (∏ e ∈ E.image (Sym2.map Option.some) ∪
        (ghostBoundary h).image (fun v => s(none, some v)), _) = _
    rw [Finset.prod_union (ghostEdges_disjoint E h)]
    congr 1
    · rw [Finset.prod_image (fun a _ b _ hab => sym2_map_some_injective hab)]
      rw [Finset.univ_eq_attach, ← Finset.prod_attach E
        (fun e => ghostCoupling J h (Sym2.map Option.some e) ^
          n₂OfBoxVal E h k g m.1 (Sym2.map Option.some e) /
          ((n₂OfBoxVal E h k g m.1 (Sym2.map Option.some e)).factorial : ℝ))]
      refine Finset.prod_congr rfl fun e _ => ?_
      rw [ghostCoupling_map_some, n₂OfBoxVal_map_some, dif_pos e.2]
    · rw [Finset.prod_image (fun a _ b _ hab => ghost_edge_injective hab)]
      rw [Finset.univ_eq_attach, ← Finset.prod_attach (ghostBoundary h)
        (fun v => ghostCoupling J h s(none, some v) ^
          n₂OfBoxVal E h k g m.1 s(none, some v) /
          ((n₂OfBoxVal E h k g m.1 s(none, some v)).factorial : ℝ))]
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [ghostCoupling_ghost, n₂OfBoxVal_ghost, dif_pos v.2]
  rw [hw1, hw2, ← mul_assoc, ← Finset.prod_mul_distrib]
  have hcomb : (∏ e : E, (J e.1 ^ m.1 e / ((m.1 e).factorial : ℝ)) *
        (J e.1 ^ (k e - m.1 e) / ((k e - m.1 e).factorial : ℝ))) =
      (∏ e : E, J e.1 ^ k e / ((k e).factorial : ℝ)) *
        (∏ e : E, (Nat.choose (k e) (m.1 e) : ℝ)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun e _ => pow_div_fact_mul_sub (J e.1) (m.2 e)
  rw [hcomb]
  unfold boxWeight
  ring

private abbrev Coloring (E : Finset (Sym2 V)) (k : E → ℕ) :=
  (e : E) → Fin (k e) → Bool

private def colCount (E : Finset (Sym2 V)) (k : E → ℕ) (col : Coloring E k) : BoxFiber E k :=
  ⟨fun e => (Finset.univ.filter (fun i : Fin (k e) => col e i = true)).card,
   fun e => by simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin (k e) => col e i = true))⟩

private lemma card_bool_fun_card_true (n r : ℕ) :
    Fintype.card {f : Fin n → Bool // (Finset.univ.filter (fun i => f i = true)).card = r} =
      Nat.choose n r := by
  let e : {f : Fin n → Bool // (Finset.univ.filter (fun i => f i = true)).card = r} ≃
      ↥(Finset.powersetCard r (Finset.univ : Finset (Fin n))) :=
    { toFun := fun f =>
        ⟨Finset.univ.filter (fun i => f.1 i = true),
         Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, f.2⟩⟩
      invFun := fun s =>
        ⟨fun i => if i ∈ s.1 then true else false, by
          have hEq : Finset.univ.filter (fun i : Fin n => (if i ∈ s.1 then true else false) = true) = s.1 := by
            ext i; simp
          rw [hEq]
          exact (Finset.mem_powersetCard.mp s.2).2⟩
      left_inv := fun f => by
        refine Subtype.ext (funext fun i => ?_)
        cases hf : f.1 i <;> simp [hf]
      right_inv := fun s => by
        refine Subtype.ext (Finset.ext fun i => ?_)
        simp }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

private lemma card_filter_colCount (E : Finset (Sym2 V)) (k : E → ℕ) (m : BoxFiber E k) :
    (Finset.univ.filter (fun col : Coloring E k => colCount E k col = m)).card =
      ∏ e : E, Nat.choose (k e) (m.1 e) := by
  let e : {col : Coloring E k // colCount E k col = m} ≃
      ((e : E) → {f : Fin (k e) → Bool // (Finset.univ.filter (fun i => f i = true)).card = m.1 e}) :=
    { toFun := fun col e => ⟨col.1 e, congrFun (congrArg Subtype.val col.2) e⟩
      invFun := fun F => ⟨fun e => (F e).1, Subtype.ext (funext fun e => (F e).2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_subtype (fun col : Coloring E k => colCount E k col = m),
    Fintype.card_congr e, Fintype.card_pi]
  refine Finset.prod_congr rfl fun idx _ => card_bool_fun_card_true (k idx) (m.1 idx)

private lemma sum_boxFiber_choose_eq_sum_coloring (E : Finset (Sym2 V)) (k : E → ℕ)
    (P : BoxFiber E k → Prop) [DecidablePred P] :
    (∑ m : BoxFiber E k, if P m then (∏ e : E, (Nat.choose (k e) (m.1 e) : ℝ)) else 0) =
      ∑ col : Coloring E k, if P (colCount E k col) then (1 : ℝ) else 0 := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := colCount E k) (f := fun col => if P (colCount E k col) then (1 : ℝ) else 0)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hinner : (∑ col ∈ Finset.univ.filter (fun col => colCount E k col = m),
        if P (colCount E k col) then (1 : ℝ) else 0) =
      ∑ _col ∈ Finset.univ.filter (fun col => colCount E k col = m),
        if P m then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun col hcol => by rw [(Finset.mem_filter.mp hcol).2]
  rw [hinner, Finset.sum_const, nsmul_eq_mul, card_filter_colCount, Nat.cast_prod]
  split_ifs <;> simp

private def flipCol (E : Finset (Sym2 V)) (k : E → ℕ) (γ : Finset (Sym2 V))
    (col : Coloring E k) : Coloring E k :=
  fun e i => if e.1 ∈ γ then (if i.1 = 0 then !(col e i) else col e i) else col e i

private lemma flipCol_involutive (E : Finset (Sym2 V)) (k : E → ℕ) (γ : Finset (Sym2 V)) :
    Function.Involutive (flipCol E k γ) := by
  intro col
  funext e i
  unfold flipCol
  by_cases h1 : e.1 ∈ γ
  · by_cases h2 : i.1 = 0
    · simp [h1, h2]
    · simp [h1, h2]
  · simp [h1]

private lemma card_filter_toggle {n : ℕ} (f : Fin n → Bool) (i₀ : Fin n) :
    let f' : Fin n → Bool := fun i => if i = i₀ then !(f i) else f i
    (Finset.univ.filter (fun i => f' i = true)).card =
        (Finset.univ.filter (fun i => f i = true)).card + 1 ∨
    (Finset.univ.filter (fun i => f i = true)).card =
        (Finset.univ.filter (fun i => f' i = true)).card + 1 := by
  intro f'
  cases hf : f i₀
  · left
    have hEq : Finset.univ.filter (fun i => f' i = true) =
        insert i₀ (Finset.univ.filter (fun i => f i = true)) := by
      ext i
      by_cases hi : i = i₀
      · subst hi; simp [f', hf]
      · simp [f', hi]
    have hnot : i₀ ∉ Finset.univ.filter (fun i => f i = true) := by simp [hf]
    rw [hEq, Finset.card_eq_sum_ones, Finset.sum_insert hnot, ← Finset.card_eq_sum_ones]
    omega
  · right
    have hEq : Finset.univ.filter (fun i => f i = true) =
        insert i₀ (Finset.univ.filter (fun i => f' i = true)) := by
      ext i
      by_cases hi : i = i₀
      · subst hi; simp [f', hf]
      · simp [f', hi]
    have hnot : i₀ ∉ Finset.univ.filter (fun i => f' i = true) := by simp [f', hf]
    rw [hEq, Finset.card_eq_sum_ones, Finset.sum_insert hnot, ← Finset.card_eq_sum_ones]
    omega

private lemma colCount_flipCol_rel (E : Finset (Sym2 V)) (k : E → ℕ) (γ : Finset (Sym2 V))
    (hγ : γ ⊆ boxOccupied E k) (col : Coloring E k) (e : E) :
    if e.1 ∈ γ then
      ((colCount E k (flipCol E k γ col)).1 e + (colCount E k col).1 e) % 2 = 1 ∧
      ((k e - (colCount E k (flipCol E k γ col)).1 e) + (k e - (colCount E k col).1 e)) % 2 = 1
    else
      (colCount E k (flipCol E k γ col)).1 e = (colCount E k col).1 e := by
  by_cases he : e.1 ∈ γ
  · rw [if_pos he]
    have hocc := hγ he
    have hk : 0 < k e := by
      have hm := (Finset.mem_filter.mp hocc).2
      rw [dif_pos e.2] at hm
      exact hm
    let i₀ : Fin (k e) := ⟨0, hk⟩
    have hfun : flipCol E k γ col e = fun i => if i = i₀ then !(col e i) else col e i := by
      funext i
      simp only [flipCol, if_pos he]
      have hiff : i.1 = 0 ↔ i = i₀ := by
        constructor
        · intro h0; exact Fin.ext h0
        · intro hi; rw [hi]
      by_cases h0 : i.1 = 0
      · rw [if_pos h0, if_pos (hiff.mp h0)]
      · rw [if_neg h0, if_neg (fun hi => h0 (hiff.mpr hi))]
    have hrel := card_filter_toggle (col e) i₀
    dsimp only at hrel
    dsimp only [colCount]
    rw [hfun]
    dsimp only
    set c1 := (Finset.univ.filter (fun i : Fin (k e) => (if i = i₀ then !(col e i) else col e i) = true)).card
    set c2 := (Finset.univ.filter (fun i : Fin (k e) => col e i = true)).card
    have hb1 : c1 ≤ k e := by
      simpa [c1] using Finset.card_le_univ
        (Finset.univ.filter (fun i : Fin (k e) => (if i = i₀ then !(col e i) else col e i) = true))
    have hb2 : c2 ≤ k e := by
      simpa [c2] using Finset.card_le_univ (Finset.univ.filter (fun i : Fin (k e) => col e i = true))
    rcases hrel with h1 | h2 <;> exact ⟨by omega, by omega⟩
  · rw [if_neg he]
    dsimp only [colCount, flipCol]
    congr 1
    ext i
    simp [he]

private lemma currentSources_toggle_on_path {W : Type*} [Fintype W] [DecidableEq W]
    (F : Finset (Sym2 W)) (γ : Finset (Sym2 W)) (hγF : γ ⊆ F)
    (n n' : Sym2 W → ℕ)
    (hpar : ∀ e ∈ F, (n' e + n e) % 2 = if e ∈ γ then 1 else 0) :
    currentSources F n' = symmDiff (currentSources F n) (currentSources γ (fun _ => 1)) := by
  ext v
  simp only [currentSources, Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and,
    Nat.odd_iff]
  have hsum : (currentDegree F n' v + currentDegree F n v) % 2 =
      currentDegree γ (fun _ => 1) v % 2 := by
    unfold currentDegree
    rw [← Finset.sum_add_distrib]
    have h1 : (∑ e ∈ F, ((if v ∈ e then n' e else 0) + (if v ∈ e then n e else 0))) % 2 =
        (∑ e ∈ F, if e ∈ γ then (if v ∈ e then 1 else 0) else 0) % 2 := by
      refine sum_mod_two_congr F _ _ fun e he => ?_
      have hp := hpar e he
      by_cases hve : v ∈ e <;> by_cases hge : e ∈ γ <;> simp [hve, hge] at hp ⊢ <;> omega
    rw [h1, Finset.sum_ite_mem F γ (fun e => if v ∈ e then 1 else 0),
      Finset.inter_eq_right.mpr hγF]
  omega

private lemma currentSources_ghost_lifted_path (E : Finset (Sym2 V)) (h : V → ℝ)
    (γ : Finset (Sym2 V)) (x y : V)
    (hγsrc : currentSources γ (fun _ => 1) = symmDiff {x} {y}) :
    currentSources (γ.image (Sym2.map Option.some)) (fun _ => 1) =
      symmDiff {some x} {some y} := by
  ext w
  simp only [currentSources, Finset.mem_filter, Finset.mem_univ, true_and, Nat.odd_iff]
  unfold currentDegree
  rw [Finset.sum_image (fun a _ b _ hab => sym2_map_some_injective hab)]
  rcases w with _ | v
  · have hzero : (∑ e ∈ γ, if (none : GhostV V) ∈ Sym2.map Option.some e then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun e _ => ?_
      have hnot : (none : GhostV V) ∉ Sym2.map Option.some e := by
        induction e using Sym2.ind with
        | _ a b => simp [Sym2.mem_iff]
      simp [hnot]
    rw [hzero]
    simp [Finset.mem_symmDiff]
  · have hsame : (∑ e ∈ γ, if (some v : GhostV V) ∈ Sym2.map Option.some e then 1 else 0) =
        currentDegree γ (fun _ => 1) v := by
      unfold currentDegree
      refine Finset.sum_congr rfl fun e _ => ?_
      have hiff : (some v : GhostV V) ∈ Sym2.map Option.some e ↔ v ∈ e := by
        induction e using Sym2.ind with
        | _ a b => simp [Sym2.mem_iff]
      by_cases hv : v ∈ e
      · rw [if_pos (hiff.mpr hv), if_pos hv]
      · rw [if_neg (fun h' => hv (hiff.mp h')), if_neg hv]
    rw [hsame]
    have hm := Finset.ext_iff.mp hγsrc v
    simp only [currentSources, Finset.mem_filter, Finset.mem_univ, true_and, Nat.odd_iff,
      Finset.mem_symmDiff, Finset.mem_singleton] at hm ⊢
    simpa [Option.some.injEq] using hm

private lemma finset_symmDiff_cancel_right {α : Type*} [DecidableEq α] (A B : Finset α) :
    symmDiff (symmDiff A B) B = A := by
  ext x
  simp only [Finset.mem_symmDiff]
  tauto

private lemma box_switch_coloring (E : Finset (Sym2 V)) (h : V → ℝ)
    (k : E → ℕ) (g : ghostBoundary h → ℕ) (x y : V)
    (hconn : (edgeSetGraph (boxOccupied E k)).Reachable x y)
    (A₁ : Finset V) (A₂ : Finset (GhostV V)) :
    (∑ m : BoxFiber E k,
      if currentSources E (n₁OfBoxVal E m.1) = A₁ ∧
         currentSources (ghostEdges E h) (n₂OfBoxVal E h k g m.1) = A₂
      then (∏ e : E, (Nat.choose (k e) (m.1 e) : ℝ)) else 0) =
    (∑ m : BoxFiber E k,
      if currentSources E (n₁OfBoxVal E m.1) = symmDiff A₁ (symmDiff {x} {y}) ∧
         currentSources (ghostEdges E h) (n₂OfBoxVal E h k g m.1) =
           symmDiff A₂ (symmDiff {some x} {some y})
      then (∏ e : E, (Nat.choose (k e) (m.1 e) : ℝ)) else 0) := by
  rw [sum_boxFiber_choose_eq_sum_coloring E k (fun m =>
        currentSources E (n₁OfBoxVal E m.1) = A₁ ∧
        currentSources (ghostEdges E h) (n₂OfBoxVal E h k g m.1) = A₂),
      sum_boxFiber_choose_eq_sum_coloring E k (fun m =>
        currentSources E (n₁OfBoxVal E m.1) = symmDiff A₁ (symmDiff {x} {y}) ∧
        currentSources (ghostEdges E h) (n₂OfBoxVal E h k g m.1) =
          symmDiff A₂ (symmDiff {some x} {some y}))]
  obtain ⟨γ, hγocc, _, hγsrc⟩ := exists_simple_path_edges hconn
  have hγE : γ ⊆ E := Finset.Subset.trans hγocc (Finset.filter_subset _ _)
  let flipEquiv : Coloring E k ≃ Coloring E k :=
    { toFun := flipCol E k γ
      invFun := flipCol E k γ
      left_inv := flipCol_involutive E k γ
      right_inv := flipCol_involutive E k γ }
  refine Fintype.sum_equiv flipEquiv _ _ fun col => ?_
  have hsrc1 : currentSources E (n₁OfBoxVal E (colCount E k (flipCol E k γ col)).1) =
      symmDiff (currentSources E (n₁OfBoxVal E (colCount E k col).1)) (symmDiff {x} {y}) := by
    rw [← hγsrc]
    refine currentSources_toggle_on_path E γ hγE _ _ fun e he => ?_
    have hrel := colCount_flipCol_rel E k γ hγocc col ⟨e, he⟩
    simp only [n₁OfBoxVal, dif_pos he]
    by_cases hge : e ∈ γ
    · rw [if_pos hge] at hrel ⊢
      exact hrel.1
    · rw [if_neg hge] at hrel ⊢
      rw [hrel]
      omega
  have hsrc2 : currentSources (ghostEdges E h) (n₂OfBoxVal E h k g (colCount E k (flipCol E k γ col)).1) =
      symmDiff (currentSources (ghostEdges E h) (n₂OfBoxVal E h k g (colCount E k col).1))
        (symmDiff {some x} {some y}) := by
    rw [← currentSources_ghost_lifted_path E h γ x y hγsrc]
    have hγg : γ.image (Sym2.map Option.some) ⊆ ghostEdges E h :=
      Finset.Subset.trans (Finset.image_subset_image hγE) Finset.subset_union_left
    refine currentSources_toggle_on_path (ghostEdges E h) (γ.image (Sym2.map Option.some)) hγg _ _ fun e he => ?_
    rcases Finset.mem_union.mp he with he1 | he2
    · obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he1
      have hrel := colCount_flipCol_rel E k γ hγocc col ⟨e₀, he₀⟩
      rw [n₂OfBoxVal_map_some, n₂OfBoxVal_map_some, dif_pos he₀, dif_pos he₀]
      have hmem_iff : Sym2.map Option.some e₀ ∈ γ.image (Sym2.map Option.some) ↔ e₀ ∈ γ :=
        ⟨fun hm => by
          obtain ⟨e₁, he₁, heq⟩ := Finset.mem_image.mp hm
          rwa [sym2_map_some_injective heq] at he₁,
         fun hm => Finset.mem_image_of_mem _ hm⟩
      by_cases hge : e₀ ∈ γ
      · rw [if_pos hge] at hrel
        rw [if_pos (hmem_iff.mpr hge)]
        exact hrel.2
      · rw [if_neg hge] at hrel
        rw [if_neg (fun hm => hge (hmem_iff.mp hm)), hrel]
        omega
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he2
      have hnot : (s(none, some v) : Sym2 (GhostV V)) ∉ γ.image (Sym2.map Option.some) :=
        fun hm => Finset.disjoint_left.mp (ghostEdges_disjoint E h)
          (Finset.image_subset_image hγE hm) (Finset.mem_image_of_mem _ hv)
      rw [n₂OfBoxVal_ghost, n₂OfBoxVal_ghost]
      simp only [show v ∈ ghostBoundary h from hv, ↓reduceDIte, hnot, ↓reduceIte]
      omega
  have hiff :
      (currentSources E (n₁OfBoxVal E (colCount E k col).1) = A₁ ∧
       currentSources (ghostEdges E h) (n₂OfBoxVal E h k g (colCount E k col).1) = A₂) ↔
      (currentSources E (n₁OfBoxVal E (colCount E k (flipCol E k γ col)).1) =
         symmDiff A₁ (symmDiff {x} {y}) ∧
       currentSources (ghostEdges E h) (n₂OfBoxVal E h k g (colCount E k (flipCol E k γ col)).1) =
         symmDiff A₂ (symmDiff {some x} {some y})) := by
    rw [hsrc1, hsrc2]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by rw [h1], by rw [h2]⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by
        have h1' := congrArg (fun S => symmDiff S (symmDiff {x} {y})) h1
        simpa [finset_symmDiff_cancel_right] using h1',
       by
        have h2' := congrArg (fun S => symmDiff S (symmDiff {some x} {some y})) h2
        simpa [finset_symmDiff_cancel_right] using h2'⟩
  change (if currentSources E (n₁OfBoxVal E (colCount E k col).1) = A₁ ∧
        currentSources (ghostEdges E h) (n₂OfBoxVal E h k g (colCount E k col).1) = A₂
      then (1 : ℝ) else 0) =
    (if currentSources E (n₁OfBoxVal E (colCount E k (flipCol E k γ col)).1) =
        symmDiff A₁ (symmDiff {x} {y}) ∧
        currentSources (ghostEdges E h) (n₂OfBoxVal E h k g (colCount E k (flipCol E k γ col)).1) =
        symmDiff A₂ (symmDiff {some x} {some y})
      then 1 else 0)
  by_cases hP :
      currentSources E (n₁OfBoxVal E (colCount E k col).1) = A₁ ∧
      currentSources (ghostEdges E h) (n₂OfBoxVal E h k g (colCount E k col).1) = A₂
  · simp [hP, hiff.mp hP]
  · simp [hP, mt hiff.mpr hP]

private def switchTerm (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (x y : V) (A₁ : Finset V) (A₂ : Finset (GhostV V))
    (p : SupportedCurrent E × SupportedCurrent (ghostEdges E h)) : ℝ :=
  if currentSources E p.1.1 = A₁ ∧ currentSources (ghostEdges E h) p.2.1 = A₂ then
    currentWeight E J p.1.1 *
      currentWeight (ghostEdges E h) (ghostCoupling J h) p.2.1 *
      (if (edgeSetGraph (unionInternalOccupied E p.1.1 p.2.1)).Reachable x y then 1 else 0)
  else 0

private lemma summable_switchTerm (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (hJ : ∀ e ∈ E, 0 < J e) (x y : V) (A₁ : Finset V) (A₂ : Finset (GhostV V)) :
    Summable (switchTerm E J h x y A₁ A₂) := by
  let f₁ : SupportedCurrent E → ℝ := fun n => currentWeight E J n.1
  let f₂ : SupportedCurrent (ghostEdges E h) → ℝ :=
    fun n => currentWeight (ghostEdges E h) (ghostCoupling J h) n.1
  have hf₁0 : ∀ n, 0 ≤ f₁ n := fun n =>
    currentWeight_nonneg E J (fun e he => le_of_lt (hJ e he)) n.1
  have hf₂0 : ∀ n, 0 ≤ f₂ n := fun n =>
    currentWeight_nonneg (ghostEdges E h) (ghostCoupling J h)
      (fun e he => le_of_lt (ghostCoupling_pos E J h hJ e he)) n.1
  have hw_sum : Summable (fun p : SupportedCurrent E × SupportedCurrent (ghostEdges E h) =>
      f₁ p.1 * f₂ p.2) :=
    summable_prod_mul_nonneg hf₁0 hf₂0
      (summable_currentWeight E J)
      (summable_currentWeight (ghostEdges E h) (ghostCoupling J h))
  refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) hw_sum
  · have h1 := hf₁0 p.1
    have h2 := hf₂0 p.2
    unfold switchTerm
    by_cases hc : currentSources E p.1.1 = A₁ ∧ currentSources (ghostEdges E h) p.2.1 = A₂
    · simp only [hc, ↓reduceIte]
      by_cases hr : (edgeSetGraph (unionInternalOccupied E p.1.1 p.2.1)).Reachable x y
      · simp only [hr, ↓reduceIte, mul_one]; exact mul_nonneg h1 h2
      · simp only [hr, ↓reduceIte, mul_zero]; exact le_rfl
    · simp only [hc, ↓reduceIte]; exact le_rfl
  · have h1 := hf₁0 p.1
    have h2 := hf₂0 p.2
    unfold switchTerm
    by_cases hc : currentSources E p.1.1 = A₁ ∧ currentSources (ghostEdges E h) p.2.1 = A₂
    · simp only [hc, ↓reduceIte]
      by_cases hr : (edgeSetGraph (unionInternalOccupied E p.1.1 p.2.1)).Reachable x y
      · simp only [hr, ↓reduceIte, mul_one]; exact le_rfl
      · simp only [hr, ↓reduceIte, mul_zero]; exact mul_nonneg h1 h2
    · simp only [hc, ↓reduceIte]; exact mul_nonneg h1 h2

private lemma tsum_sourceCurrent_eq_tsum_switchTerm (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (h : V → ℝ) (x y : V) (A₁ : Finset V) (A₂ : Finset (GhostV V)) :
    (∑' p : SourceCurrent E A₁ × SourceCurrent (ghostEdges E h) A₂,
      currentWeight E J p.1.1 *
        currentWeight (ghostEdges E h) (ghostCoupling J h) p.2.1 *
        (if (edgeSetGraph (unionInternalOccupied E p.1.1 p.2.1)).Reachable x y then 1 else 0)) =
    ∑' p : SupportedCurrent E × SupportedCurrent (ghostEdges E h),
      switchTerm E J h x y A₁ A₂ p := by
  unfold switchTerm
  rw [tsum_subtype_if
    (fun p : SupportedCurrent E × SupportedCurrent (ghostEdges E h) =>
      currentSources E p.1.1 = A₁ ∧ currentSources (ghostEdges E h) p.2.1 = A₂)
    (fun p => currentWeight E J p.1.1 *
      currentWeight (ghostEdges E h) (ghostCoupling J h) p.2.1 *
      (if (edgeSetGraph (unionInternalOccupied E p.1.1 p.2.1)).Reachable x y then 1 else 0))]
  let e : (SourceCurrent E A₁ × SourceCurrent (ghostEdges E h) A₂) ≃
      {p : SupportedCurrent E × SupportedCurrent (ghostEdges E h) //
        currentSources E p.1.1 = A₁ ∧ currentSources (ghostEdges E h) p.2.1 = A₂} :=
    { toFun := fun p => ⟨(⟨p.1.1, p.1.2.1⟩, ⟨p.2.1, p.2.2.1⟩), ⟨p.1.2.2, p.2.2.2⟩⟩
      invFun := fun p => (⟨p.1.1.1, ⟨p.1.1.2, p.2.1⟩⟩, ⟨p.1.2.1, ⟨p.1.2.2, p.2.2⟩⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact e.tsum_eq (fun p : {p : SupportedCurrent E × SupportedCurrent (ghostEdges E h) //
      currentSources E p.1.1 = A₁ ∧ currentSources (ghostEdges E h) p.2.1 = A₂} =>
    currentWeight E J p.1.1.1 *
      currentWeight (ghostEdges E h) (ghostCoupling J h) p.1.2.1 *
      (if (edgeSetGraph (unionInternalOccupied E p.1.1.1 p.1.2.1)).Reachable x y then 1 else 0))

private lemma doubleCurrent_switching (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (hJ : ∀ e ∈ E, 0 < J e) (x y : V) (A₁ : Finset V) (A₂ : Finset (GhostV V)) :
    (∑' p : SourceCurrent E A₁ × SourceCurrent (ghostEdges E h) A₂,
      currentWeight E J p.1.1 *
        currentWeight (ghostEdges E h) (ghostCoupling J h) p.2.1 *
        (if (edgeSetGraph (unionInternalOccupied E p.1.1 p.2.1)).Reachable x y then 1 else 0)) =
    (∑' p : SourceCurrent E (symmDiff A₁ (symmDiff {x} {y})) ×
            SourceCurrent (ghostEdges E h) (symmDiff A₂ (symmDiff {some x} {some y})),
      currentWeight E J p.1.1 *
        currentWeight (ghostEdges E h) (ghostCoupling J h) p.2.1 *
        (if (edgeSetGraph (unionInternalOccupied E p.1.1 p.2.1)).Reachable x y then 1 else 0)) := by
  rw [tsum_sourceCurrent_eq_tsum_switchTerm, tsum_sourceCurrent_eq_tsum_switchTerm]
  let A₁' := symmDiff A₁ (symmDiff {x} {y})
  let A₂' := symmDiff A₂ (symmDiff {some x} {some y})
  have hsumL : Summable (fun s : (Σ p : BoxKey E h, BoxFiber E p.1) =>
      switchTerm E J h x y A₁ A₂ ((boxEquiv E h).symm s)) :=
    (summable_switchTerm E J h hJ x y A₁ A₂).comp_injective (boxEquiv E h).symm.injective
  have hsumR : Summable (fun s : (Σ p : BoxKey E h, BoxFiber E p.1) =>
      switchTerm E J h x y A₁' A₂' ((boxEquiv E h).symm s)) :=
    (summable_switchTerm E J h hJ x y A₁' A₂').comp_injective (boxEquiv E h).symm.injective
  have heqL := (boxEquiv E h).symm.tsum_eq (switchTerm E J h x y A₁ A₂)
  have heqR := (boxEquiv E h).symm.tsum_eq (switchTerm E J h x y A₁' A₂')
  rw [← heqL, ← heqR]
  rw [hsumL.tsum_sigma' (fun _ => summable_of_fintype _),
      hsumR.tsum_sigma' (fun _ => summable_of_fintype _)]
  congr 1
  funext ⟨k, g⟩
  rw [tsum_fintype, tsum_fintype]
  have hfac : ∀ (B₁ : Finset V) (B₂ : Finset (GhostV V)),
      (∑ m : BoxFiber E k, switchTerm E J h x y B₁ B₂ ((boxEquiv E h).symm ⟨(k, g), m⟩)) =
      (boxWeight E J h k g * (if (edgeSetGraph (boxOccupied E k)).Reachable x y then 1 else 0)) *
      (∑ m : BoxFiber E k,
        if currentSources E (n₁OfBoxVal E m.1) = B₁ ∧
           currentSources (ghostEdges E h) (n₂OfBoxVal E h k g m.1) = B₂
        then (∏ e : E, (Nat.choose (k e) (m.1 e) : ℝ)) else 0) := by
    intro B₁ B₂
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    change switchTerm E J h x y B₁ B₂
        (⟨n₁OfBoxVal E m.1, _⟩, ⟨n₂OfBoxVal E h k g m.1, _⟩) = _
    unfold switchTerm
    dsimp only
    rw [unionInternalOccupied_ofBox E h k g m, weight_ofBox_eq E J h k g m]
    by_cases hcond :
        currentSources E (n₁OfBoxVal E m.1) = B₁ ∧
        currentSources (ghostEdges E h) (n₂OfBoxVal E h k g m.1) = B₂
    · rw [if_pos hcond, if_pos hcond]
      ring
    · rw [if_neg hcond, if_neg hcond, mul_zero]
  rw [hfac A₁ A₂, hfac A₁' A₂']
  by_cases hconn : (edgeSetGraph (boxOccupied E k)).Reachable x y
  · rw [box_switch_coloring E h k g x y hconn A₁ A₂]
  · simp [hconn]

private lemma summable_double_sourceCurrent (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (A₁ : Finset V) (A₂ : Finset (GhostV V)) :
    Summable (fun p : SourceCurrent E A₁ × SourceCurrent (ghostEdges E h) A₂ =>
      currentWeight E J p.1.1 * currentWeight (ghostEdges E h) (ghostCoupling J h) p.2.1) :=
  (summable_prod_mul_norm
    (summable_norm_sourceCurrent E J A₁)
    (summable_norm_sourceCurrent (ghostEdges E h) (ghostCoupling J h) A₂)).of_norm

private lemma summable_double_sourceCurrent_ind (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (hJ : ∀ e ∈ E, 0 < J e) (A₁ : Finset V) (A₂ : Finset (GhostV V))
    (P : SourceCurrent E A₁ × SourceCurrent (ghostEdges E h) A₂ → Prop) :
    Summable (fun p : SourceCurrent E A₁ × SourceCurrent (ghostEdges E h) A₂ =>
      currentWeight E J p.1.1 * currentWeight (ghostEdges E h) (ghostCoupling J h) p.2.1 *
        (if P p then 1 else 0)) := by
  refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_)
    (summable_double_sourceCurrent E J h A₁ A₂)
  · have h1 := currentWeight_nonneg E J (fun e he => le_of_lt (hJ e he)) p.1.1
    have h2 := currentWeight_nonneg (ghostEdges E h) (ghostCoupling J h)
      (fun e he => le_of_lt (ghostCoupling_pos E J h hJ e he)) p.2.1
    split_ifs <;> positivity
  · have h1 := currentWeight_nonneg E J (fun e he => le_of_lt (hJ e he)) p.1.1
    have h2 := currentWeight_nonneg (ghostEdges E h) (ghostCoupling J h)
      (fun e he => le_of_lt (ghostCoupling_pos E J h hJ e he)) p.2.1
    split_ifs <;> nlinarith

private lemma tsum_sourceCurrent_congr {W₁ W₂ : Type*} [Fintype W₁] [DecidableEq W₁]
    [Fintype W₂] [DecidableEq W₂]
    (F₁ : Finset (Sym2 W₁)) (F₂ : Finset (Sym2 W₂))
    {A₁ A₁' : Finset W₁} {A₂ A₂' : Finset W₂} (h₁ : A₁ = A₁') (h₂ : A₂ = A₂')
    (f : (Sym2 W₁ → ℕ) → (Sym2 W₂ → ℕ) → ℝ) :
    (∑' p : SourceCurrent F₁ A₁ × SourceCurrent F₂ A₂, f p.1.1 p.2.1) =
    (∑' p : SourceCurrent F₁ A₁' × SourceCurrent F₂ A₂', f p.1.1 p.2.1) := by
  subst h₁; subst h₂; rfl

private lemma plusTwoPoint_sub_freeTwoPoint_eq (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hJ : ∀ e ∈ E, 0 < J e) (hh : ∀ v, 0 ≤ h v) (x y : V) :
    plusTwoPoint E J h x y - freeTwoPoint E J x y =
      (∑' p : SourceCurrent E ∅ × SourceCurrent (ghostEdges E h) (symmDiff {some x} {some y}),
        currentWeight E J p.1.1 *
          currentWeight (ghostEdges E h) (ghostCoupling J h) p.2.1 *
          (if ¬ (edgeSetGraph (unionInternalOccupied E p.1.1 p.2.1)).Reachable x y then 1 else 0)) /
      (currentZ E J ∅ * currentZ (ghostEdges E h) (ghostCoupling J h) ∅) := by
  rw [plusTwoPoint_eq_currentZ_div E J h hE hh x y, freeTwoPoint_eq_currentZ_div E J hE x y]
  have hZ0 : 0 < currentZ E J ∅ := currentZ_empty_pos E J (fun e he => le_of_lt (hJ e he))
  have hZp : 0 < currentZ (ghostEdges E h) (ghostCoupling J h) ∅ :=
    currentZ_empty_pos (ghostEdges E h) (ghostCoupling J h)
      (fun e he => le_of_lt (ghostCoupling_pos E J h hJ e he))
  have hdiff :
      currentZ (ghostEdges E h) (ghostCoupling J h) (symmDiff {some x} {some y}) /
        currentZ (ghostEdges E h) (ghostCoupling J h) ∅ -
      currentZ E J (symmDiff {x} {y}) / currentZ E J ∅ =
      (currentZ E J ∅ * currentZ (ghostEdges E h) (ghostCoupling J h) (symmDiff {some x} {some y}) -
       currentZ E J (symmDiff {x} {y}) * currentZ (ghostEdges E h) (ghostCoupling J h) ∅) /
      (currentZ E J ∅ * currentZ (ghostEdges E h) (ghostCoupling J h) ∅) := by
    have hZ0ne : currentZ E J ∅ ≠ 0 := ne_of_gt hZ0
    have hZpne : currentZ (ghostEdges E h) (ghostCoupling J h) ∅ ≠ 0 := ne_of_gt hZp
    field_simp
  rw [hdiff]
  congr 1
  have hsw := doubleCurrent_switching E J h hJ x y (symmDiff {x} {y}) ∅
  have hsd1 : symmDiff (symmDiff ({x} : Finset V) {y}) (symmDiff {x} {y}) = ∅ := by
    ext v; simp [Finset.mem_symmDiff]
  have hsd2 : symmDiff (∅ : Finset (GhostV V)) (symmDiff {some x} {some y}) =
      symmDiff {some x} {some y} := by
    ext w; simp [Finset.mem_symmDiff]
  have hLHS : (∑' p : SourceCurrent E (symmDiff {x} {y}) × SourceCurrent (ghostEdges E h) ∅,
        currentWeight E J p.1.1 *
          currentWeight (ghostEdges E h) (ghostCoupling J h) p.2.1 *
          (if (edgeSetGraph (unionInternalOccupied E p.1.1 p.2.1)).Reachable x y then 1 else 0)) =
      currentZ E J (symmDiff {x} {y}) * currentZ (ghostEdges E h) (ghostCoupling J h) ∅ := by
    have hall : ∀ p : SourceCurrent E (symmDiff {x} {y}) × SourceCurrent (ghostEdges E h) ∅,
        (edgeSetGraph (unionInternalOccupied E p.1.1 p.2.1)).Reachable x y := fun p =>
      edgeSetGraph_reachable_mono
        (fun e he => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1, Or.inl (Finset.mem_filter.mp he).2⟩)
        (reachable_of_currentSources_eq_symmDiff E hE p.1.1 x y p.1.2.2)
    have hrew : (fun p : SourceCurrent E (symmDiff {x} {y}) × SourceCurrent (ghostEdges E h) ∅ =>
          currentWeight E J p.1.1 *
            currentWeight (ghostEdges E h) (ghostCoupling J h) p.2.1 *
            (if (edgeSetGraph (unionInternalOccupied E p.1.1 p.2.1)).Reachable x y then 1 else 0)) =
        fun p => currentWeight E J p.1.1 *
          currentWeight (ghostEdges E h) (ghostCoupling J h) p.2.1 := by
      funext p
      rw [if_pos (hall p), mul_one]
    rw [hrew]
    exact (tsum_prod_mul
      (summable_norm_sourceCurrent E J (symmDiff {x} {y}))
      (summable_norm_sourceCurrent (ghostEdges E h) (ghostCoupling J h) ∅)).symm
  rw [hLHS] at hsw
  have hsw' : currentZ E J (symmDiff {x} {y}) * currentZ (ghostEdges E h) (ghostCoupling J h) ∅ =
      ∑' p : SourceCurrent E ∅ × SourceCurrent (ghostEdges E h) (symmDiff {some x} {some y}),
        currentWeight E J p.1.1 *
          currentWeight (ghostEdges E h) (ghostCoupling J h) p.2.1 *
          (if (edgeSetGraph (unionInternalOccupied E p.1.1 p.2.1)).Reachable x y then 1 else 0) :=
    hsw.trans (tsum_sourceCurrent_congr E (ghostEdges E h) hsd1 hsd2
      (fun n₁ n₂ => currentWeight E J n₁ * currentWeight (ghostEdges E h) (ghostCoupling J h) n₂ *
        (if (edgeSetGraph (unionInternalOccupied E n₁ n₂)).Reachable x y then 1 else 0)))
  have htot : currentZ E J ∅ *
        currentZ (ghostEdges E h) (ghostCoupling J h) (symmDiff {some x} {some y}) =
      ∑' p : SourceCurrent E ∅ × SourceCurrent (ghostEdges E h) (symmDiff {some x} {some y}),
        currentWeight E J p.1.1 * currentWeight (ghostEdges E h) (ghostCoupling J h) p.2.1 :=
    tsum_prod_mul
      (summable_norm_sourceCurrent E J ∅)
      (summable_norm_sourceCurrent (ghostEdges E h) (ghostCoupling J h)
        (symmDiff {some x} {some y}))
  have hs1 := summable_double_sourceCurrent_ind E J h hJ ∅ (symmDiff {some x} {some y})
    (fun p => (edgeSetGraph (unionInternalOccupied E p.1.1 p.2.1)).Reachable x y)
  have hs2 := summable_double_sourceCurrent_ind E J h hJ ∅ (symmDiff {some x} {some y})
    (fun p => ¬ (edgeSetGraph (unionInternalOccupied E p.1.1 p.2.1)).Reachable x y)
  have hadd : (∑' p : SourceCurrent E ∅ × SourceCurrent (ghostEdges E h) (symmDiff {some x} {some y}),
        currentWeight E J p.1.1 * currentWeight (ghostEdges E h) (ghostCoupling J h) p.2.1 *
          (if (edgeSetGraph (unionInternalOccupied E p.1.1 p.2.1)).Reachable x y then 1 else 0)) +
      (∑' p : SourceCurrent E ∅ × SourceCurrent (ghostEdges E h) (symmDiff {some x} {some y}),
        currentWeight E J p.1.1 * currentWeight (ghostEdges E h) (ghostCoupling J h) p.2.1 *
          (if ¬ (edgeSetGraph (unionInternalOccupied E p.1.1 p.2.1)).Reachable x y then 1 else 0)) =
      ∑' p : SourceCurrent E ∅ × SourceCurrent (ghostEdges E h) (symmDiff {some x} {some y}),
        currentWeight E J p.1.1 * currentWeight (ghostEdges E h) (ghostCoupling J h) p.2.1 := by
    have hadd_sum := (hs1.tsum_add hs2).symm
    have hEq1 : (∑' p : SourceCurrent E ∅ × SourceCurrent (ghostEdges E h) (symmDiff {some x} {some y}),
          currentWeight E J p.1.1 * currentWeight (ghostEdges E h) (ghostCoupling J h) p.2.1 *
            (if (edgeSetGraph (unionInternalOccupied E p.1.1 p.2.1)).Reachable x y then 1 else 0)) +
        (∑' p : SourceCurrent E ∅ × SourceCurrent (ghostEdges E h) (symmDiff {some x} {some y}),
          currentWeight E J p.1.1 * currentWeight (ghostEdges E h) (ghostCoupling J h) p.2.1 *
            (if ¬ (edgeSetGraph (unionInternalOccupied E p.1.1 p.2.1)).Reachable x y then 1 else 0)) =
        ∑' p : SourceCurrent E ∅ × SourceCurrent (ghostEdges E h) (symmDiff {some x} {some y}),
          (currentWeight E J p.1.1 * currentWeight (ghostEdges E h) (ghostCoupling J h) p.2.1 *
            (if (edgeSetGraph (unionInternalOccupied E p.1.1 p.2.1)).Reachable x y then 1 else 0) +
           currentWeight E J p.1.1 * currentWeight (ghostEdges E h) (ghostCoupling J h) p.2.1 *
            (if ¬ (edgeSetGraph (unionInternalOccupied E p.1.1 p.2.1)).Reachable x y then 1 else 0)) := by
      convert hadd_sum
    rw [hEq1]
    congr 1
    funext p
    by_cases hc : (edgeSetGraph (unionInternalOccupied E p.1.1 p.2.1)).Reachable x y
    · simp [hc]
    · simp [hc]
  linarith

/-! ### Part 6: Path-Removal Helpers (Equation (4.4)) -/

private def shiftNat (m : ℕ) : ℕ :=
  if m = 0 then 1 else if m = 1 then 2 else m - 1

private def shiftPre (r : ℕ) (b : Bool) : ℕ :=
  if b then (if r = 1 then 0 else if r = 2 then 1 else r + 1) else r + 1

private def shiftTag (m : ℕ) : Bool :=
  if m ≤ 1 then true else false

private lemma shiftPre_shiftNat_shiftTag (m : ℕ) :
    shiftPre (shiftNat m) (shiftTag m) = m := by
  rcases m with _ | _ | m <;> simp [shiftPre, shiftNat, shiftTag]

private lemma shiftNat_pos (m : ℕ) : 0 < shiftNat m := by
  rcases m with _ | _ | m <;> simp [shiftNat]

private lemma shiftNat_add_mod_two (m : ℕ) : (shiftNat m + m) % 2 = 1 := by
  rcases m with _ | _ | m <;> simp [shiftNat] <;> omega

private lemma min_half_two_div_pos {a : ℝ} (ha : 0 < a) :
    0 < min (a / 2) (2 / a) :=
  lt_min (by positivity) (by positivity)

private lemma min_half_two_div_le_one {a : ℝ} (ha : 0 < a) :
    min (a / 2) (2 / a) ≤ 1 := by
  by_cases h : a ≤ 2
  · exact le_trans (min_le_left _ _) (by linarith)
  · push_neg at h
    refine le_trans (min_le_right _ _) ?_
    rw [div_le_one ha]
    linarith

private lemma one_le_two_div_min {a : ℝ} (ha : 0 < a) :
    1 ≤ 2 / min (a / 2) (2 / a) := by
  have hpos := min_half_two_div_pos ha
  have hle := min_half_two_div_le_one ha
  rw [one_le_div hpos]
  linarith

private lemma shiftNat_weight_bound {a : ℝ} (ha : 0 < a) (m : ℕ) :
    a ^ m / (m.factorial : ℝ) ≤
      (1 / min (a / 2) (2 / a)) * (a ^ (shiftNat m) / ((shiftNat m).factorial : ℝ)) := by
  have hpos := min_half_two_div_pos ha
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀' hpos]
  rcases m with _ | _ | k
  · simp only [shiftNat, ↓reduceIte, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      pow_one, Nat.factorial_one, mul_one]
    exact le_trans (min_le_left _ _) (by linarith)
  · simp only [shiftNat, Nat.zero_add, one_ne_zero, ↓reduceIte, pow_one, Nat.factorial_one,
      Nat.cast_one, div_one, Nat.factorial_two, Nat.cast_ofNat]
    have h1 : min (a / 2) (2 / a) * a ≤ (a / 2) * a :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (le_of_lt ha)
    linarith [show (a / 2) * a = a ^ 2 / 2 by ring]
  · have hsh : shiftNat (k + 2) = k + 1 := by simp [shiftNat]
    rw [hsh, pow_succ', Nat.factorial_succ, Nat.cast_mul]
    have hstep : a * a ^ (k + 1) / (((k + 2 : ℕ) : ℝ) * ((k + 1).factorial : ℝ)) =
        (a / ((k + 2 : ℕ) : ℝ)) * (a ^ (k + 1) / ((k + 1).factorial : ℝ)) := by ring
    rw [hstep, ← mul_assoc]
    have hcoef : min (a / 2) (2 / a) * (a / ((k + 2 : ℕ) : ℝ)) ≤ 1 := by
      have h1 : min (a / 2) (2 / a) * (a / ((k + 2 : ℕ) : ℝ)) ≤
          (2 / a) * (a / ((k + 2 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      have h2 : (2 / a) * (a / ((k + 2 : ℕ) : ℝ)) = 2 / ((k + 2 : ℕ) : ℝ) := by
        have hane : a ≠ 0 := ne_of_gt ha
        field_simp
      have h3 : (2 : ℝ) / ((k + 2 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity : (0 : ℝ) < ((k + 2 : ℕ) : ℝ))]
        exact_mod_cast (by omega : 2 ≤ k + 2)
      linarith
    have hterm : 0 ≤ a ^ (k + 1) / ((k + 1).factorial : ℝ) := by positivity
    nlinarith

private lemma prod_le_prod_of_subset_one_le {α : Type*} [DecidableEq α]
    {s t : Finset α} (hst : s ⊆ t) (f : α → ℝ) (hf : ∀ x ∈ t, 1 ≤ f x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  rw [← Finset.prod_sdiff hst]
  have hone : ∀ u : Finset α, (∀ x ∈ u, 1 ≤ f x) → 1 ≤ ∏ x ∈ u, f x := by
    intro u
    induction u using Finset.induction_on with
    | empty => intro _; simp
    | insert a u ha ih =>
      intro hs'
      rw [Finset.prod_insert ha]
      have ha1 := hs' a (Finset.mem_insert_self a u)
      have hu1 := ih fun x hx => hs' x (Finset.mem_insert_of_mem hx)
      nlinarith
  have h1 : 1 ≤ ∏ x ∈ t \ s, f x := hone (t \ s) fun x hx => hf x (Finset.sdiff_subset hx)
  have h0 : 0 ≤ ∏ x ∈ s, f x :=
    Finset.prod_nonneg fun x hx => le_trans zero_le_one (hf x (hst hx))
  nlinarith

private def phiVal (γ : Finset (Sym2 V)) (n₂ : Sym2 (GhostV V) → ℕ)
    (e : Sym2 (GhostV V)) : ℕ :=
  if e ∈ γ.image (Sym2.map Option.some) then shiftNat (n₂ e) else n₂ e

private lemma phiVal_support (E : Finset (Sym2 V)) (h : V → ℝ) (γ : Finset (Sym2 V))
    (hγE : γ ⊆ E) (n₂ : Sym2 (GhostV V) → ℕ) (hsupp : ∀ e ∉ ghostEdges E h, n₂ e = 0) :
    ∀ e ∉ ghostEdges E h, phiVal γ n₂ e = 0 := by
  intro e he
  have hnot : e ∉ γ.image (Sym2.map Option.some) :=
    fun hm => he (Finset.mem_union_left _ (Finset.image_subset_image hγE hm))
  simp [phiVal, hnot, hsupp e he]

private lemma phiVal_sources (E : Finset (Sym2 V)) (h : V → ℝ) (γ : Finset (Sym2 V))
    (hγE : γ ⊆ E) (x y : V) (hγsrc : currentSources γ (fun _ => 1) = symmDiff {x} {y})
    (n₂ : Sym2 (GhostV V) → ℕ)
    (hsrc : currentSources (ghostEdges E h) n₂ = symmDiff {some x} {some y}) :
    currentSources (ghostEdges E h) (phiVal γ n₂) = ∅ := by
  have hγg : γ.image (Sym2.map Option.some) ⊆ ghostEdges E h :=
    Finset.Subset.trans (Finset.image_subset_image hγE) Finset.subset_union_left
  have htog := currentSources_toggle_on_path (ghostEdges E h) (γ.image (Sym2.map Option.some))
    hγg n₂ (phiVal γ n₂) (fun e _ => by
      unfold phiVal
      by_cases hm : e ∈ γ.image (Sym2.map Option.some)
      · rw [if_pos hm, if_pos hm]
        exact shiftNat_add_mod_two (n₂ e)
      · rw [if_neg hm, if_neg hm]
        omega)
  rw [htog, hsrc, currentSources_ghost_lifted_path E h γ x y hγsrc]
  ext w
  simp [Finset.mem_symmDiff]

private lemma unionInternalOccupied_subset_phiVal (E : Finset (Sym2 V)) (γ : Finset (Sym2 V))
    (n₁ : Sym2 V → ℕ) (n₂ : Sym2 (GhostV V) → ℕ) :
    unionInternalOccupied E n₁ n₂ ⊆ unionInternalOccupied E n₁ (phiVal γ n₂) := by
  intro e he
  obtain ⟨heE, hpos⟩ := Finset.mem_filter.mp he
  refine Finset.mem_filter.mpr ⟨heE, ?_⟩
  rcases hpos with h1 | h2
  · exact Or.inl h1
  · right
    unfold phiVal
    split_ifs
    · exact shiftNat_pos _
    · exact h2

private lemma finset_prod_le_prod_nonneg {α : Type*} [DecidableEq α]
    (s : Finset α) (f g : α → ℝ)
    (hf0 : ∀ a ∈ s, 0 ≤ f a) (hfg : ∀ a ∈ s, f a ≤ g a) :
    (∏ a ∈ s, f a) ≤ ∏ a ∈ s, g a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf0 a (Finset.mem_insert_self a t)
    have hfga := hfg a (Finset.mem_insert_self a t)
    have hft0 : 0 ≤ ∏ x ∈ t, f x := Finset.prod_nonneg fun x hx => hf0 x (Finset.mem_insert_of_mem hx)
    have hih := ih (fun x hx => hf0 x (Finset.mem_insert_of_mem hx))
      (fun x hx => hfg x (Finset.mem_insert_of_mem hx))
    exact mul_le_mul hfga hih hft0 (le_trans hfa hfga)

private lemma currentWeight_le_phiVal (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (hJ : ∀ e ∈ E, 0 < J e) (γ : Finset (Sym2 V)) (hγE : γ ⊆ E) (n₂ : Sym2 (GhostV V) → ℕ) :
    currentWeight (ghostEdges E h) (ghostCoupling J h) n₂ ≤
      (∏ e ∈ γ, (1 / min (J e / 2) (2 / J e))) *
        currentWeight (ghostEdges E h) (ghostCoupling J h) (phiVal γ n₂) := by
  have hγg : γ.image (Sym2.map Option.some) ⊆ ghostEdges E h :=
    Finset.Subset.trans (Finset.image_subset_image hγE) Finset.subset_union_left
  have hprod_fac : (∏ e ∈ γ, (1 / min (J e / 2) (2 / J e))) =
      ∏ e ∈ ghostEdges E h,
        if e ∈ γ.image (Sym2.map Option.some) then
          1 / min (ghostCoupling J h e / 2) (2 / ghostCoupling J h e)
        else 1 := by
    rw [Finset.prod_ite_mem (ghostEdges E h) (γ.image (Sym2.map Option.some))
        (fun e => 1 / min (ghostCoupling J h e / 2) (2 / ghostCoupling J h e)),
      Finset.inter_eq_right.mpr hγg,
      Finset.prod_image (fun a _ b _ hab => sym2_map_some_injective hab)]
    refine Finset.prod_congr rfl fun e _ => by rw [ghostCoupling_map_some]
  rw [hprod_fac]
  unfold currentWeight
  rw [← Finset.prod_mul_distrib]
  refine finset_prod_le_prod_nonneg (ghostEdges E h) _ _ (fun e he => ?_) (fun e he => ?_)
  · exact div_nonneg (pow_nonneg (le_of_lt (ghostCoupling_pos E J h hJ e he)) _) (by positivity)
  · unfold phiVal
    by_cases hm : e ∈ γ.image (Sym2.map Option.some)
    · rw [if_pos hm, if_pos hm]
      exact shiftNat_weight_bound (ghostCoupling_pos E J h hJ e he) (n₂ e)
    · rw [if_neg hm, if_neg hm, one_mul]

/-! ### Part 7: Opening-Edge Helpers -/

private def openNat (m : ℕ) : ℕ :=
  if m = 0 then 2 else m

private def openTag (m : ℕ) : Bool :=
  if m = 0 then true else false

private def openPre (r : ℕ) (b : Bool) : ℕ :=
  if b then 0 else r

private lemma openPre_openNat_openTag (m : ℕ) :
    openPre (openNat m) (openTag m) = m := by
  rcases m with _ | m <;> simp [openPre, openNat, openTag]

private def psiVal (F : Finset (Sym2 V)) (n₂ : Sym2 (GhostV V) → ℕ)
    (e : Sym2 (GhostV V)) : ℕ :=
  if e ∈ F.image (Sym2.map Option.some) then openNat (n₂ e) else n₂ e

private lemma psiVal_support (E : Finset (Sym2 V)) (h : V → ℝ) (F : Finset (Sym2 V))
    (hF : F ⊆ E) (n₂ : Sym2 (GhostV V) → ℕ) (hsupp : ∀ e ∉ ghostEdges E h, n₂ e = 0) :
    ∀ e ∉ ghostEdges E h, psiVal F n₂ e = 0 := by
  intro e he
  have hnot : e ∉ F.image (Sym2.map Option.some) :=
    fun hm => he (Finset.mem_union_left _ (Finset.image_subset_image hF hm))
  simp [psiVal, hnot, hsupp e he]

private lemma psiVal_sources (E : Finset (Sym2 V)) (h : V → ℝ) (F : Finset (Sym2 V))
    (n₂ : Sym2 (GhostV V) → ℕ) :
    currentSources (ghostEdges E h) (psiVal F n₂) = currentSources (ghostEdges E h) n₂ := by
  ext w
  simp only [currentSources, Finset.mem_filter, Finset.mem_univ, true_and, Nat.odd_iff]
  have hmod : currentDegree (ghostEdges E h) (psiVal F n₂) w % 2 =
      currentDegree (ghostEdges E h) n₂ w % 2 := by
    unfold currentDegree
    refine sum_mod_two_congr (ghostEdges E h) _ _ fun e _ => ?_
    by_cases hw : w ∈ e
    · rw [if_pos hw, if_pos hw]
      unfold psiVal openNat
      split_ifs <;> omega
    · rw [if_neg hw, if_neg hw]
  rw [hmod]

private lemma unionInternalOccupied_psiVal (E : Finset (Sym2 V)) (F : Finset (Sym2 V))
    (hF : F ⊆ E) (n₁ : Sym2 V → ℕ) (n₂ : Sym2 (GhostV V) → ℕ) :
    unionInternalOccupied E n₁ (psiVal F n₂) = unionInternalOccupied E n₁ n₂ ∪ F := by
  ext e
  simp only [unionInternalOccupied, Finset.mem_union, Finset.mem_filter]
  have hmem_iff : Sym2.map Option.some e ∈ F.image (Sym2.map Option.some) ↔ e ∈ F :=
    ⟨fun hm => by
      obtain ⟨e₀, he₀, heq⟩ := Finset.mem_image.mp hm
      rwa [sym2_map_some_injective heq] at he₀,
     fun hm => Finset.mem_image_of_mem _ hm⟩
  by_cases heF : e ∈ F
  · have hpos : 0 < psiVal F n₂ (Sym2.map Option.some e) := by
      unfold psiVal openNat
      rw [if_pos (hmem_iff.mpr heF)]
      split_ifs <;> omega
    simp [heF, hF heF, hpos]
  · have hsame : psiVal F n₂ (Sym2.map Option.some e) = n₂ (Sym2.map Option.some e) := by
      unfold psiVal
      rw [if_neg (fun hm => heF (hmem_iff.mp hm))]
    simp [heF, hsame]

private lemma currentWeight_le_psiVal (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (hJ : ∀ e ∈ E, 0 < J e) (F : Finset (Sym2 V)) (hF : F ⊆ E) (n₂ : Sym2 (GhostV V) → ℕ) :
    (∏ e ∈ F, min (1 : ℝ) (J e ^ 2 / 2)) *
      currentWeight (ghostEdges E h) (ghostCoupling J h) n₂ ≤
    currentWeight (ghostEdges E h) (ghostCoupling J h) (psiVal F n₂) := by
  have hFg : F.image (Sym2.map Option.some) ⊆ ghostEdges E h :=
    Finset.Subset.trans (Finset.image_subset_image hF) Finset.subset_union_left
  have hfac : (∏ e ∈ F, min (1 : ℝ) (J e ^ 2 / 2)) =
      ∏ e ∈ ghostEdges E h,
        if e ∈ F.image (Sym2.map Option.some) then
          min (1 : ℝ) (ghostCoupling J h e ^ 2 / 2)
        else 1 := by
    rw [Finset.prod_ite_mem (ghostEdges E h) (F.image (Sym2.map Option.some))
        (fun e => min (1 : ℝ) (ghostCoupling J h e ^ 2 / 2)),
      Finset.inter_eq_right.mpr hFg,
      Finset.prod_image (fun a _ b _ hab => sym2_map_some_injective hab)]
    refine Finset.prod_congr rfl fun e _ => by rw [ghostCoupling_map_some]
  rw [hfac]
  unfold currentWeight
  rw [← Finset.prod_mul_distrib]
  refine finset_prod_le_prod_nonneg (ghostEdges E h) _ _ (fun e he => ?_) (fun e he => ?_)
  · have hK := ghostCoupling_pos E J h hJ e he
    have h1 : 0 ≤ (if e ∈ F.image (Sym2.map Option.some) then
        min (1 : ℝ) (ghostCoupling J h e ^ 2 / 2) else 1) := by
      split_ifs
      · exact le_min zero_le_one (by positivity)
      · exact zero_le_one
    exact mul_nonneg h1 (div_nonneg (pow_nonneg (le_of_lt hK) _) (by positivity))
  · have hK := ghostCoupling_pos E J h hJ e he
    unfold psiVal openNat
    by_cases hm : e ∈ F.image (Sym2.map Option.some)
    · rw [if_pos hm, if_pos hm]
      by_cases hz : n₂ e = 0
      · rw [if_pos hz, hz]
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
          Nat.factorial_two, Nat.cast_ofNat]
        exact min_le_right _ _
      · rw [if_neg hz]
        have hw0 : 0 ≤ ghostCoupling J h e ^ n₂ e / ((n₂ e).factorial : ℝ) := by positivity
        calc
          min (1 : ℝ) (ghostCoupling J h e ^ 2 / 2) *
              (ghostCoupling J h e ^ n₂ e / ((n₂ e).factorial : ℝ))
              ≤ 1 * (ghostCoupling J h e ^ n₂ e / ((n₂ e).factorial : ℝ)) :=
                mul_le_mul_of_nonneg_right (min_le_left _ _) hw0
          _ = ghostCoupling J h e ^ n₂ e / ((n₂ e).factorial : ℝ) := one_mul _
    · rw [if_neg hm, if_neg hm, one_mul]

/-! ### Main Theorems (Equations (4.2)–(4.4) and Opening-Edge Domination) -/

/-- **Equation (4.2) (Switching identity)**:
For positive couplings `J > 0` on `E` (loopless) and `h ≥ 0`, the probability under the
double-current union law that `x` and `y` are connected by internal occupied edges equals
`g^0(x, y) * g^+(x, y)` and is at most `g^0(x, y)`. -/
theorem doubleCurrent_switch_conn (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hJ : ∀ e ∈ E, 0 < J e) (hh : ∀ v, 0 ≤ h v) (x y : V) :
    doubleCurrentExpect E J h (fun U => if (edgeSetGraph U).Reachable x y then 1 else 0) =
      freeTwoPoint E J x y * plusTwoPoint E J h x y ∧
    doubleCurrentExpect E J h (fun U => if (edgeSetGraph U).Reachable x y then 1 else 0) ≤
      freeTwoPoint E J x y := by
  have heq :
      doubleCurrentExpect E J h (fun U => if (edgeSetGraph U).Reachable x y then 1 else 0) =
        freeTwoPoint E J x y * plusTwoPoint E J h x y := by
    unfold doubleCurrentExpect
    rw [doubleCurrent_denom_eq E J h]
    have hsw := doubleCurrent_switching E J h hJ x y ∅ ∅
    have hsd1 : symmDiff (∅ : Finset V) (symmDiff {x} {y}) = symmDiff {x} {y} := by
      ext v; simp [Finset.mem_symmDiff]
    have hsd2 : symmDiff (∅ : Finset (GhostV V)) (symmDiff {some x} {some y}) =
        symmDiff {some x} {some y} := by
      ext w; simp [Finset.mem_symmDiff]
    have hsw' :
        (∑' p : SourceCurrent E ∅ × SourceCurrent (ghostEdges E h) ∅,
          currentWeight E J p.1.1 *
            currentWeight (ghostEdges E h) (ghostCoupling J h) p.2.1 *
            (if (edgeSetGraph (unionInternalOccupied E p.1.1 p.2.1)).Reachable x y then 1 else 0)) =
        ∑' p : SourceCurrent E (symmDiff {x} {y}) ×
               SourceCurrent (ghostEdges E h) (symmDiff {some x} {some y}),
          currentWeight E J p.1.1 *
            currentWeight (ghostEdges E h) (ghostCoupling J h) p.2.1 *
            (if (edgeSetGraph (unionInternalOccupied E p.1.1 p.2.1)).Reachable x y then 1 else 0) :=
      hsw.trans (tsum_sourceCurrent_congr E (ghostEdges E h) hsd1 hsd2
        (fun n₁ n₂ => currentWeight E J n₁ * currentWeight (ghostEdges E h) (ghostCoupling J h) n₂ *
          (if (edgeSetGraph (unionInternalOccupied E n₁ n₂)).Reachable x y then 1 else 0)))
    have hRHS :
        (∑' p : SourceCurrent E (symmDiff {x} {y}) ×
                SourceCurrent (ghostEdges E h) (symmDiff {some x} {some y}),
          currentWeight E J p.1.1 *
            currentWeight (ghostEdges E h) (ghostCoupling J h) p.2.1 *
            (if (edgeSetGraph (unionInternalOccupied E p.1.1 p.2.1)).Reachable x y then 1 else 0)) =
        currentZ E J (symmDiff {x} {y}) *
          currentZ (ghostEdges E h) (ghostCoupling J h) (symmDiff {some x} {some y}) := by
      have hall : ∀ p : SourceCurrent E (symmDiff {x} {y}) ×
            SourceCurrent (ghostEdges E h) (symmDiff {some x} {some y}),
          (edgeSetGraph (unionInternalOccupied E p.1.1 p.2.1)).Reachable x y := fun p =>
        edgeSetGraph_reachable_mono
          (fun e he => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1, Or.inl (Finset.mem_filter.mp he).2⟩)
          (reachable_of_currentSources_eq_symmDiff E hE p.1.1 x y p.1.2.2)
      have hrew : (fun p : SourceCurrent E (symmDiff {x} {y}) ×
              SourceCurrent (ghostEdges E h) (symmDiff {some x} {some y}) =>
            currentWeight E J p.1.1 *
              currentWeight (ghostEdges E h) (ghostCoupling J h) p.2.1 *
              (if (edgeSetGraph (unionInternalOccupied E p.1.1 p.2.1)).Reachable x y then 1 else 0)) =
          fun p => currentWeight E J p.1.1 *
            currentWeight (ghostEdges E h) (ghostCoupling J h) p.2.1 := by
        funext p
        rw [if_pos (hall p), mul_one]
      rw [hrew]
      exact (tsum_prod_mul
        (summable_norm_sourceCurrent E J (symmDiff {x} {y}))
        (summable_norm_sourceCurrent (ghostEdges E h) (ghostCoupling J h)
          (symmDiff {some x} {some y}))).symm
    rw [hsw', hRHS, freeTwoPoint_eq_currentZ_div E J hE x y,
      plusTwoPoint_eq_currentZ_div E J h hE hh x y, div_mul_div_comm]
  refine ⟨heq, ?_⟩
  rw [heq]
  have hfree0 := freeTwoPoint_nonneg E J (fun e he => le_of_lt (hJ e he)) x y
  have hplus1 := plusTwoPoint_le_one E J h x y
  nlinarith

/-- **Equations (4.3)–(4.4) (Path-removal bound)**:
If `x` and `y` are joined by a simple path of edges `P ⊆ E`, then
`0 ≤ g^+(x, y) - g^0(x, y) ≤ C * P(x ↔ ∂_h)`, where `∂_h = {v | 0 < h v}` is the boundary
coupled to the ghost and `C = ∏_{e ∈ P} (2 / min (J e / 2) (2 / J e))` depends only on the
couplings along `P` (independent of the rest of `E` and `h`). -/
theorem doubleCurrent_path_removal_bound (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hJ : ∀ e ∈ E, 0 < J e) (hh : ∀ v, 0 ≤ h v)
    (x y : V) (P : Finset (Sym2 V)) (hP_sub : P ⊆ E)
    (hP_conn : (edgeSetGraph P).Reachable x y) :
    0 ≤ plusTwoPoint E J h x y - freeTwoPoint E J x y ∧
    plusTwoPoint E J h x y - freeTwoPoint E J x y ≤
      (∏ e ∈ P, (2 / min (J e / 2) (2 / J e))) *
        doubleCurrentExpect E J h
          (fun U => if ∃ b : V, 0 < h b ∧ (edgeSetGraph U).Reachable x b then 1 else 0) := by
  have hDpos := doubleCurrent_denom_pos E J h hJ
  have hdiff_eq := plusTwoPoint_sub_freeTwoPoint_eq E J h hE hJ hh x y
  have hnonneg : 0 ≤ plusTwoPoint E J h x y - freeTwoPoint E J x y := by
    rw [hdiff_eq]
    refine div_nonneg (tsum_nonneg fun p => ?_) (le_of_lt hDpos)
    have h1 := currentWeight_nonneg E J (fun e he => le_of_lt (hJ e he)) p.1.1
    have h2 := currentWeight_nonneg (ghostEdges E h) (ghostCoupling J h)
      (fun e he => le_of_lt (ghostCoupling_pos E J h hJ e he)) p.2.1
    split_ifs <;> positivity
  refine ⟨hnonneg, ?_⟩
  by_cases hxy : x = y
  · subst hxy
    rw [plusTwoPoint_self, freeTwoPoint_self, sub_self]
    have hC0 : 0 ≤ ∏ e ∈ P, (2 / min (J e / 2) (2 / J e)) :=
      Finset.prod_nonneg fun e he => le_trans zero_le_one (one_le_two_div_min (hJ e (hP_sub he)))
    have hE0 : 0 ≤ doubleCurrentExpect E J h
        (fun U => if ∃ b : V, 0 < h b ∧ (edgeSetGraph U).Reachable x b then 1 else 0) := by
      unfold doubleCurrentExpect
      rw [doubleCurrent_denom_eq E J h]
      refine div_nonneg (tsum_nonneg fun p => ?_) (le_of_lt hDpos)
      have h1 := currentWeight_nonneg E J (fun e he => le_of_lt (hJ e he)) p.1.1
      have h2 := currentWeight_nonneg (ghostEdges E h) (ghostCoupling J h)
        (fun e he => le_of_lt (ghostCoupling_pos E J h hJ e he)) p.2.1
      dsimp only
      split_ifs <;> positivity
    exact mul_nonneg hC0 hE0
  · obtain ⟨γ, hγP, _, hγsrc⟩ := exists_simple_path_edges hP_conn
    have hγE : γ ⊆ E := Finset.Subset.trans hγP hP_sub
    let Cγ : ℝ := ∏ e ∈ γ, (1 / min (J e / 2) (2 / J e))
    have hCγ0 : 0 ≤ Cγ :=
      Finset.prod_nonneg fun e he => div_nonneg zero_le_one (le_of_lt (min_half_two_div_pos (hJ e (hγE he))))
    let Phi : SourceCurrent (ghostEdges E h) (symmDiff {some x} {some y}) →
        SourceCurrent (ghostEdges E h) ∅ := fun n₂ =>
      ⟨phiVal γ n₂.1,
       ⟨phiVal_support E h γ hγE n₂.1 n₂.2.1,
        phiVal_sources E h γ hγE x y hγsrc n₂.1 n₂.2.2⟩⟩
    let ι : (SourceCurrent E ∅ × SourceCurrent (ghostEdges E h) (symmDiff {some x} {some y})) →
        (SourceCurrent E ∅ × SourceCurrent (ghostEdges E h) ∅) × (γ → Bool) := fun p =>
      ((p.1, Phi p.2), fun e => shiftTag (p.2.1 (Sym2.map Option.some e.1)))
    have hι_inj : Function.Injective ι := by
      intro p₁ p₂ hEq
      have h1 : p₁.1 = p₂.1 := congrArg (fun z => z.1.1) hEq
      have hphi : ∀ e, phiVal γ p₁.2.1 e = phiVal γ p₂.2.1 e :=
        congrFun (congrArg (fun z => z.1.2.1) hEq)
      have htag : ∀ e : γ, shiftTag (p₁.2.1 (Sym2.map Option.some e.1)) =
          shiftTag (p₂.2.1 (Sym2.map Option.some e.1)) :=
        congrFun (congrArg Prod.snd hEq)
      refine Prod.ext h1 (Subtype.ext (funext fun e => ?_))
      by_cases hm : e ∈ γ.image (Sym2.map Option.some)
      · obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp hm
        have hs := hphi (Sym2.map Option.some e₀)
        simp only [phiVal, if_pos hm] at hs
        have ht := htag ⟨e₀, he₀⟩
        calc
          p₁.2.1 (Sym2.map Option.some e₀)
              = shiftPre (shiftNat (p₁.2.1 (Sym2.map Option.some e₀)))
                  (shiftTag (p₁.2.1 (Sym2.map Option.some e₀))) :=
                (shiftPre_shiftNat_shiftTag _).symm
          _ = shiftPre (shiftNat (p₂.2.1 (Sym2.map Option.some e₀)))
                  (shiftTag (p₂.2.1 (Sym2.map Option.some e₀))) := by rw [hs, ht]
          _ = p₂.2.1 (Sym2.map Option.some e₀) := shiftPre_shiftNat_shiftTag _
      · have hs := hphi e
        simp only [phiVal, if_neg hm] at hs
        exact hs
    let f : SourceCurrent E ∅ × SourceCurrent (ghostEdges E h) (symmDiff {some x} {some y}) → ℝ :=
      fun p => currentWeight E J p.1.1 *
        currentWeight (ghostEdges E h) (ghostCoupling J h) p.2.1 *
        (if ¬ (edgeSetGraph (unionInternalOccupied E p.1.1 p.2.1)).Reachable x y then 1 else 0)
    let g : SourceCurrent E ∅ × SourceCurrent (ghostEdges E h) ∅ → ℝ :=
      fun q => currentWeight E J q.1.1 *
        currentWeight (ghostEdges E h) (ghostCoupling J h) q.2.1 *
        (if ∃ b : V, 0 < h b ∧ (edgeSetGraph (unionInternalOccupied E q.1.1 q.2.1)).Reachable x b
          then 1 else 0)
    let H : (SourceCurrent E ∅ × SourceCurrent (ghostEdges E h) ∅) × (γ → Bool) → ℝ :=
      fun z => Cγ * g z.1
    have hg0 : ∀ q, 0 ≤ g q := fun q => by
      have h1 := currentWeight_nonneg E J (fun e he => le_of_lt (hJ e he)) q.1.1
      have h2 := currentWeight_nonneg (ghostEdges E h) (ghostCoupling J h)
        (fun e he => le_of_lt (ghostCoupling_pos E J h hJ e he)) q.2.1
      dsimp only [g]
      split_ifs <;> positivity
    have hg_sum : Summable g := by
      convert summable_double_sourceCurrent_ind E J h hJ ∅ ∅
        (fun q => ∃ b : V, 0 < h b ∧ (edgeSetGraph (unionInternalOccupied E q.1.1 q.2.1)).Reachable x b)
    have hH0 : ∀ z, 0 ≤ H z := fun z => mul_nonneg hCγ0 (hg0 z.1)
    have hH_sum : Summable H := by
      have h1 : Summable (fun q => Cγ * g q) := hg_sum.mul_left Cγ
      have h2 : Summable (fun _ : γ → Bool => (1 : ℝ)) := summable_of_fintype _
      have h3 := summable_prod_mul_nonneg (fun q => mul_nonneg hCγ0 (hg0 q)) (fun _ => zero_le_one) h1 h2
      simpa only [H, mul_one] using h3
    have hf_le : ∀ p, f p ≤ H (ι p) := by
      intro p
      dsimp only [f, H, g, ι, Phi]
      by_cases hnot : ¬ (edgeSetGraph (unionInternalOccupied E p.1.1 p.2.1)).Reachable x y
      · rw [if_pos hnot, mul_one]
        obtain ⟨b, hb, hxb⟩ := exists_boundary_reachable_of_ghost_path E h hE p.1.1 p.2.1 x y
          p.2.2.2 hnot
        have hxb' : ∃ b : V, 0 < h b ∧
            (edgeSetGraph (unionInternalOccupied E p.1.1 (phiVal γ p.2.1))).Reachable x b :=
          ⟨b, hb, edgeSetGraph_reachable_mono (unionInternalOccupied_subset_phiVal E γ p.1.1 p.2.1) hxb⟩
        rw [if_pos hxb', mul_one]
        have hw1 := currentWeight_nonneg E J (fun e he => le_of_lt (hJ e he)) p.1.1
        have hw2 := currentWeight_le_phiVal E J h hJ γ hγE p.2.1
        calc
          currentWeight E J p.1.1 * currentWeight (ghostEdges E h) (ghostCoupling J h) p.2.1
              ≤ currentWeight E J p.1.1 *
                  (Cγ * currentWeight (ghostEdges E h) (ghostCoupling J h) (phiVal γ p.2.1)) :=
                mul_le_mul_of_nonneg_left hw2 hw1
          _ = Cγ * (currentWeight E J p.1.1 *
                currentWeight (ghostEdges E h) (ghostCoupling J h) (phiVal γ p.2.1)) := by ring
      · rw [if_neg hnot, mul_zero]
        exact hH0 (ι p)
    have hf_sum : Summable f := by
      convert summable_double_sourceCurrent_ind E J h hJ ∅ (symmDiff {some x} {some y})
        (fun p => ¬ (edgeSetGraph (unionInternalOccupied E p.1.1 p.2.1)).Reachable x y)
    have htsum_le : (∑' p, f p) ≤ ∑' z, H z :=
      le_trans (hf_sum.tsum_le_tsum hf_le (hH_sum.comp_injective hι_inj))
        (tsum_comp_le_tsum_of_inj hι_inj hH0 hH_sum)
    have hH_eval : (∑' z, H z) = (∏ e ∈ γ, (2 / min (J e / 2) (2 / J e))) * (∑' q, g q) := by
      have h1 : Summable (fun q => ‖Cγ * g q‖) := by
        have hEq : (fun q => ‖Cγ * g q‖) = fun q => Cγ * g q :=
          funext fun q => by rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hCγ0 (hg0 q))]
        rw [hEq]
        exact hg_sum.mul_left Cγ
      have h2 : Summable (fun _ : γ → Bool => ‖(1 : ℝ)‖) := summable_of_fintype _
      have hpm := tsum_prod_mul h1 h2
      have hrew : (∑' z, H z) = (∑' q, Cγ * g q) * (∑' _ : γ → Bool, (1 : ℝ)) := by
        simpa only [H, mul_one] using hpm.symm
      have hcard : (∑' _ : γ → Bool, (1 : ℝ)) = (2 : ℝ) ^ γ.card := by
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_one, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Nat.cast_pow, Nat.cast_ofNat]
      rw [hrew, tsum_mul_left, hcard]
      have hC_comb : Cγ * (2 : ℝ) ^ γ.card = ∏ e ∈ γ, (2 / min (J e / 2) (2 / J e)) := by
        dsimp only [Cγ]
        rw [mul_comm, ← Finset.prod_const, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun e _ => by ring
      calc
        Cγ * (∑' q, g q) * (2 : ℝ) ^ γ.card = (Cγ * (2 : ℝ) ^ γ.card) * (∑' q, g q) := by ring
        _ = (∏ e ∈ γ, (2 / min (J e / 2) (2 / J e))) * (∑' q, g q) := by rw [hC_comb]
    have hC_le : (∏ e ∈ γ, (2 / min (J e / 2) (2 / J e))) ≤
        ∏ e ∈ P, (2 / min (J e / 2) (2 / J e)) :=
      prod_le_prod_of_subset_one_le hγP _ fun e he => one_le_two_div_min (hJ e (hP_sub he))
    have hnum_le : (∑' p, f p) ≤ (∏ e ∈ P, (2 / min (J e / 2) (2 / J e))) * (∑' q, g q) := by
      calc
        (∑' p, f p) ≤ (∏ e ∈ γ, (2 / min (J e / 2) (2 / J e))) * (∑' q, g q) := by
          rwa [← hH_eval]
        _ ≤ (∏ e ∈ P, (2 / min (J e / 2) (2 / J e))) * (∑' q, g q) :=
          mul_le_mul_of_nonneg_right hC_le (tsum_nonneg hg0)
    rw [hdiff_eq]
    unfold doubleCurrentExpect
    rw [doubleCurrent_denom_eq E J h, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hnum_le (le_of_lt hDpos)

/-- **Opening-edge domination (Section 4)**:
For any subset `F ⊆ E` and any event `A : Finset (Sym2 V) → Prop`, the double-current probability
of `{U | A (U ∪ F)}` is bounded above by `(2^|F| / ∏_{e ∈ F} min 1 (J e ^ 2 / 2))` times
the probability of `{U | A U}`. -/
theorem doubleCurrent_open_edges_dom (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hJ : ∀ e ∈ E, 0 < J e) (hh : ∀ v, 0 ≤ h v)
    (F : Finset (Sym2 V)) (hF : F ⊆ E) (A : Finset (Sym2 V) → Prop) :
    (∏ e ∈ F, min (1 : ℝ) (J e ^ 2 / 2)) *
      doubleCurrentExpect E J h (fun U => if A (U ∪ F) then 1 else 0) ≤
    (2 : ℝ) ^ F.card *
      doubleCurrentExpect E J h (fun U => if A U then 1 else 0) := by
  have _ := hE
  have _ := hh
  have hDpos := doubleCurrent_denom_pos E J h hJ
  unfold doubleCurrentExpect
  rw [doubleCurrent_denom_eq E J h, ← mul_div_assoc, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (le_of_lt hDpos)
  let cF : ℝ := ∏ e ∈ F, min (1 : ℝ) (J e ^ 2 / 2)
  have hcF0 : 0 ≤ cF :=
    Finset.prod_nonneg fun e he => le_min zero_le_one (by have := hJ e (hF he); positivity)
  let Psi : SourceCurrent (ghostEdges E h) ∅ → SourceCurrent (ghostEdges E h) ∅ := fun n₂ =>
    ⟨psiVal F n₂.1,
     ⟨psiVal_support E h F hF n₂.1 n₂.2.1,
      by rw [psiVal_sources E h F n₂.1, n₂.2.2]⟩⟩
  let ι : (SourceCurrent E ∅ × SourceCurrent (ghostEdges E h) ∅) →
      (SourceCurrent E ∅ × SourceCurrent (ghostEdges E h) ∅) × (F → Bool) := fun p =>
    ((p.1, Psi p.2), fun e => openTag (p.2.1 (Sym2.map Option.some e.1)))
  have hι_inj : Function.Injective ι := by
    intro p₁ p₂ hEq
    have h1 : p₁.1 = p₂.1 := congrArg (fun z => z.1.1) hEq
    have hpsi : ∀ e, psiVal F p₁.2.1 e = psiVal F p₂.2.1 e :=
      congrFun (congrArg (fun z => z.1.2.1) hEq)
    have htag : ∀ e : F, openTag (p₁.2.1 (Sym2.map Option.some e.1)) =
        openTag (p₂.2.1 (Sym2.map Option.some e.1)) :=
      congrFun (congrArg Prod.snd hEq)
    refine Prod.ext h1 (Subtype.ext (funext fun e => ?_))
    by_cases hm : e ∈ F.image (Sym2.map Option.some)
    · obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp hm
      have hs := hpsi (Sym2.map Option.some e₀)
      simp only [psiVal, if_pos hm] at hs
      have ht := htag ⟨e₀, he₀⟩
      calc
        p₁.2.1 (Sym2.map Option.some e₀)
            = openPre (openNat (p₁.2.1 (Sym2.map Option.some e₀)))
                (openTag (p₁.2.1 (Sym2.map Option.some e₀))) :=
              (openPre_openNat_openTag _).symm
        _ = openPre (openNat (p₂.2.1 (Sym2.map Option.some e₀)))
                (openTag (p₂.2.1 (Sym2.map Option.some e₀))) := by rw [hs, ht]
        _ = p₂.2.1 (Sym2.map Option.some e₀) := openPre_openNat_openTag _
    · have hs := hpsi e
      simp only [psiVal, if_neg hm] at hs
      exact hs
  let f : SourceCurrent E ∅ × SourceCurrent (ghostEdges E h) ∅ → ℝ :=
    fun p => currentWeight E J p.1.1 *
      currentWeight (ghostEdges E h) (ghostCoupling J h) p.2.1 *
      (if A (unionInternalOccupied E p.1.1 p.2.1 ∪ F) then 1 else 0)
  let g : SourceCurrent E ∅ × SourceCurrent (ghostEdges E h) ∅ → ℝ :=
    fun q => currentWeight E J q.1.1 *
      currentWeight (ghostEdges E h) (ghostCoupling J h) q.2.1 *
      (if A (unionInternalOccupied E q.1.1 q.2.1) then 1 else 0)
  let H : (SourceCurrent E ∅ × SourceCurrent (ghostEdges E h) ∅) × (F → Bool) → ℝ :=
    fun z => g z.1
  have hg0 : ∀ q, 0 ≤ g q := fun q => by
    have h1 := currentWeight_nonneg E J (fun e he => le_of_lt (hJ e he)) q.1.1
    have h2 := currentWeight_nonneg (ghostEdges E h) (ghostCoupling J h)
      (fun e he => le_of_lt (ghostCoupling_pos E J h hJ e he)) q.2.1
    dsimp only [g]
    split_ifs <;> positivity
  have hf_sum : Summable f :=
    summable_double_sourceCurrent_ind E J h hJ ∅ ∅
      (fun p => A (unionInternalOccupied E p.1.1 p.2.1 ∪ F))
  have hg_sum : Summable g :=
    summable_double_sourceCurrent_ind E J h hJ ∅ ∅
      (fun q => A (unionInternalOccupied E q.1.1 q.2.1))
  have hH_sum : Summable H := by
    have h1 := summable_prod_mul_nonneg hg0 (fun _ : F → Bool => zero_le_one) hg_sum (summable_of_fintype _)
    simpa only [H, mul_one] using h1
  have hle : ∀ p, cF * f p ≤ H (ι p) := by
    intro p
    dsimp only [f, H, g, ι, Psi]
    rw [unionInternalOccupied_psiVal E F hF p.1.1 p.2.1]
    by_cases hA : A (unionInternalOccupied E p.1.1 p.2.1 ∪ F)
    · simp only [hA, ↓reduceIte, mul_one]
      have hw1 := currentWeight_nonneg E J (fun e he => le_of_lt (hJ e he)) p.1.1
      have hw2 := currentWeight_le_psiVal E J h hJ F hF p.2.1
      calc
        cF * (currentWeight E J p.1.1 *
            currentWeight (ghostEdges E h) (ghostCoupling J h) p.2.1)
            = currentWeight E J p.1.1 *
                (cF * currentWeight (ghostEdges E h) (ghostCoupling J h) p.2.1) := by ring
        _ ≤ currentWeight E J p.1.1 *
              currentWeight (ghostEdges E h) (ghostCoupling J h) (psiVal F p.2.1) :=
              mul_le_mul_of_nonneg_left hw2 hw1
    · simp only [hA, ↓reduceIte, mul_zero, le_rfl]
  have hH_eval : (∑' z, H z) = (2 : ℝ) ^ F.card * (∑' q, g q) := by
    have h1 : Summable (fun q => ‖g q‖) := by
      have hEq : (fun q => ‖g q‖) = g := funext fun q => by rw [Real.norm_eq_abs, abs_of_nonneg (hg0 q)]
      rw [hEq]
      exact hg_sum
    have h2 : Summable (fun _ : F → Bool => ‖(1 : ℝ)‖) := summable_of_fintype _
    have hpm := tsum_prod_mul h1 h2
    have hrew : (∑' z, H z) = (∑' q, g q) * (∑' _ : F → Bool, (1 : ℝ)) := by
      simpa only [H, mul_one] using hpm.symm
    have hcard : (∑' _ : F → Bool, (1 : ℝ)) = (2 : ℝ) ^ F.card := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Nat.cast_pow, Nat.cast_ofNat]
    rw [hrew, hcard, mul_comm]
  change cF * (∑' p, f p) ≤ (2 : ℝ) ^ F.card * (∑' q, g q)
  rw [← tsum_mul_left, ← hH_eval]
  exact le_trans
    ((hf_sum.mul_left cF).tsum_le_tsum hle (hH_sum.comp_injective hι_inj))
    (tsum_comp_le_tsum_of_inj hι_inj (fun z => hg0 z.1) hH_sum)

end RandomCurrentDefs

end XYHeisenberg
