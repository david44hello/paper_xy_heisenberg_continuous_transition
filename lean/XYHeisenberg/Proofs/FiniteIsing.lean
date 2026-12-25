-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Tactic

@[expose] public section

/-!
# Finite-Volume Ferromagnetic Ising Correlation Inequalities

Self-contained proofs on any finite vertex type `V` with unordered edges `E : Finset (Sym2 V)`,
nonnegative couplings `J : Sym2 V → ℝ`, and external fields `h : V → ℝ`:

1. **Griffiths' First Inequality (`ising_griffiths_first`)**: for `J ≥ 0`, `h ≥ 0`, every spin
   product has nonnegative expectation `0 ≤ ⟨σ_A⟩`.
2. **Griffiths' Second Inequality (`ising_griffiths_second`)**: for `J ≥ 0`, `h ≥ 0`,
   `⟨σ_A⟩ ⟨σ_B⟩ ≤ ⟨σ_A σ_B⟩`, proved via the two-replica overlap variable `b_v = (σ_v == σ'_v)`.
3. **Monotonicity in couplings and external fields**: raising nonnegative
   couplings or nonnegative fields increases `⟨σ_A⟩`.
4. **Doubled-Sign Comparison (`ising_doubled_sign_comparison`)**: for arbitrary signed fields `h`
   and `J ≥ 0`, `|⟨σ_B⟩_h| ≤ ⟨σ_B⟩_{|h|}` (Section 7).
-/

noncomputable section

open Classical Finset BigOperators

namespace XYHeisenberg

section FiniteIsingDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Spin value `±1` associated to a Boolean sign. -/
def isingSpin (b : Bool) : ℝ :=
  if b then 1 else -1

lemma isingSpin_sq (b : Bool) : isingSpin b ^ 2 = 1 := by
  cases b <;> norm_num [isingSpin]

lemma isingSpin_mul_self (b : Bool) : isingSpin b * isingSpin b = 1 := by
  cases b <;> norm_num [isingSpin]

lemma isingSpin_not (b : Bool) : isingSpin (!b) = -isingSpin b := by
  cases b <;> norm_num [isingSpin]

/-- Product of spins over a finite set `A`. -/
def spinProd (A : Finset V) (σ : V → Bool) : ℝ :=
  ∏ v ∈ A, isingSpin (σ v)

omit [Fintype V] in
lemma spinProd_mul (A B : Finset V) (σ : V → Bool) :
    spinProd A σ * spinProd B σ = spinProd (symmDiff A B) σ := by
  unfold spinProd
  have hdisj : Disjoint (A \ B) (B \ A) := disjoint_sdiff_sdiff
  rw [symmDiff_def, sup_eq_union, prod_union hdisj]
  have hA : ∏ v ∈ A, isingSpin (σ v) =
      (∏ v ∈ A \ B, isingSpin (σ v)) * (∏ v ∈ A ∩ B, isingSpin (σ v)) := by
    rw [← Finset.prod_union (disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
  have hB : ∏ v ∈ B, isingSpin (σ v) =
      (∏ v ∈ B \ A, isingSpin (σ v)) * (∏ v ∈ B ∩ A, isingSpin (σ v)) := by
    rw [← Finset.prod_union (disjoint_sdiff_inter B A), Finset.sdiff_union_inter]
  rw [hA, hB, inter_comm B A]
  have hsq : (∏ v ∈ A ∩ B, isingSpin (σ v)) * (∏ v ∈ A ∩ B, isingSpin (σ v)) = 1 := by
    rw [← prod_mul_distrib]
    exact prod_eq_one fun v _ => isingSpin_mul_self (σ v)
  calc (∏ v ∈ A \ B, isingSpin (σ v)) * (∏ v ∈ A ∩ B, isingSpin (σ v)) *
        ((∏ v ∈ B \ A, isingSpin (σ v)) * (∏ v ∈ A ∩ B, isingSpin (σ v)))
      = (∏ v ∈ A \ B, isingSpin (σ v)) * (∏ v ∈ B \ A, isingSpin (σ v)) *
        ((∏ v ∈ A ∩ B, isingSpin (σ v)) * (∏ v ∈ A ∩ B, isingSpin (σ v))) := by ring
    _ = (∏ v ∈ A \ B, isingSpin (σ v)) * (∏ v ∈ B \ A, isingSpin (σ v)) := by rw [hsq, mul_one]

/-- Edge spin product `σ_u σ_v` on an unordered pair `e = s(u, v)`. -/
def edgeSpin (σ : V → Bool) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v => isingSpin (σ u) * isingSpin (σ v), fun _ _ => mul_comm _ _⟩

omit [Fintype V] [DecidableEq V] in
lemma edgeSpin_mk (σ : V → Bool) (u v : V) :
    edgeSpin σ s(u, v) = isingSpin (σ u) * isingSpin (σ v) := rfl

omit [Fintype V] in
lemma edgeSpin_eq_spinProd (σ : V → Bool) (u v : V) :
    edgeSpin σ s(u, v) = if u = v then 1 else spinProd {u, v} σ := by
  by_cases huv : u = v
  · subst huv; simp [edgeSpin, isingSpin_mul_self]
  · simp [edgeSpin, spinProd, huv]

/-- Finite-volume Ising energy `∑_{e ∈ E} J_e σ_e + ∑_v h_v σ_v`. -/
def isingEnergy (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ) (σ : V → Bool) : ℝ :=
  (∑ e ∈ E, J e * edgeSpin σ e) + ∑ v : V, h v * isingSpin (σ v)

/-- Unnormalized Boltzmann weight `exp(H(σ))`. -/
def isingWeight (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ) (σ : V → Bool) : ℝ :=
  Real.exp (isingEnergy E J h σ)

/-- Partition function `Z = ∑_σ exp(H(σ))`. -/
def isingZ (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ) : ℝ :=
  ∑ σ : V → Bool, isingWeight E J h σ

omit [DecidableEq V] in
lemma isingWeight_pos (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ) (σ : V → Bool) :
    0 < isingWeight E J h σ :=
  Real.exp_pos _

lemma isingZ_pos (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ) :
    0 < isingZ E J h :=
  Finset.sum_pos (fun σ _ => isingWeight_pos E J h σ) Finset.univ_nonempty

/-- Expectation `⟨f⟩_{E, J, h}` in the finite-volume Ising model. -/
def isingExpect (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ) (f : (V → Bool) → ℝ) : ℝ :=
  (∑ σ : V → Bool, isingWeight E J h σ * f σ) / isingZ E J h

end FiniteIsingDefs

section GriffithsFirst

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For any exponent function `m : V → ℕ`, the sum over all spin configurations of
`∏ v, (isingSpin (σ v))^(m v)` is nonnegative (it equals `2^|V|` if all `m v` are even, else `0`). -/
lemma sum_prod_isingSpin_pow_nonneg (m : V → ℕ) :
    0 ≤ ∑ σ : V → Bool, ∏ v : V, isingSpin (σ v) ^ m v := by
  have hfac :
      (∑ σ : V → Bool, ∏ v : V, isingSpin (σ v) ^ m v) =
        ∏ v : V, ∑ b : Bool, isingSpin b ^ m v :=
    (Fintype.prod_sum (fun v b => isingSpin b ^ m v)).symm
  rw [hfac]
  refine Finset.prod_nonneg fun v _ => ?_
  have hsum : (∑ b : Bool, isingSpin b ^ m v) = (1 : ℝ) ^ m v + (-1 : ℝ) ^ m v := by
    simp [isingSpin]
  rw [hsum, one_pow]
  rcases Nat.even_or_odd (m v) with he | ho
  · rw [he.neg_one_pow]; norm_num
  · rw [ho.neg_one_pow]; norm_num

/-- A finite product of `exp(a_i * f_i σ)` summed against a spin monomial `∏ v, σ_v^{m_v}` is
nonnegative whenever all `a_i ≥ 0` and every `f_i` is a spin monomial. -/
lemma sum_exp_mul_spinMonomial_nonneg
    {ι : Type*} (s : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i)
    (M : ι → V → ℕ) (m₀ : V → ℕ) :
    0 ≤ ∑ σ : V → Bool,
      Real.exp (∑ i ∈ s, a i * ∏ v : V, isingSpin (σ v) ^ M i v) *
        ∏ v : V, isingSpin (σ v) ^ m₀ v := by
  induction s using Finset.induction_on generalizing m₀ with
  | empty =>
    simp only [Finset.sum_empty, Real.exp_zero, one_mul]
    exact sum_prod_isingSpin_pow_nonneg m₀
  | @insert i₀ s hi₀ ih =>
    have ha₀ : 0 ≤ a i₀ := ha i₀ (Finset.mem_insert_self i₀ s)
    have has : ∀ i ∈ s, 0 ≤ a i := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    -- Expand `exp(a i₀ * F(σ)) = ∑' k, (a i₀)^k / k! * F(σ)^k`
    have hterm : ∀ σ : V → Bool,
        HasSum
          (fun k : ℕ =>
            ((a i₀) ^ k / (Nat.factorial k : ℝ)) *
              (Real.exp (∑ i ∈ s, a i * ∏ v : V, isingSpin (σ v) ^ M i v) *
                ∏ v : V, isingSpin (σ v) ^ (m₀ v + k * M i₀ v)))
          (Real.exp (∑ i ∈ insert i₀ s, a i * ∏ v : V, isingSpin (σ v) ^ M i v) *
            ∏ v : V, isingSpin (σ v) ^ m₀ v) := by
      intro σ
      rw [Finset.sum_insert hi₀, Real.exp_add, mul_assoc]
      have hexp : HasSum
          (fun k : ℕ => (a i₀ * ∏ v : V, isingSpin (σ v) ^ M i₀ v) ^ k / (Nat.factorial k : ℝ))
          (Real.exp (a i₀ * ∏ v : V, isingSpin (σ v) ^ M i₀ v)) := by
        rw [Real.exp_eq_exp_ℝ]
        simpa [div_eq_inv_mul, smul_eq_mul] using
          NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (a i₀ * ∏ v : V, isingSpin (σ v) ^ M i₀ v)
      have hmul := hexp.mul_right
        (Real.exp (∑ i ∈ s, a i * ∏ v : V, isingSpin (σ v) ^ M i v) *
          ∏ v : V, isingSpin (σ v) ^ m₀ v)
      refine hmul.congr_fun fun k => ?_
      have hpow : (∏ v : V, isingSpin (σ v) ^ M i₀ v) ^ k *
          (∏ v : V, isingSpin (σ v) ^ m₀ v) =
          ∏ v : V, isingSpin (σ v) ^ (m₀ v + k * M i₀ v) := by
        rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun v _ => ?_
        rw [← pow_mul, mul_comm (M i₀ v) k, ← pow_add, add_comm]
      rw [← hpow, mul_pow]
      ring
    have hsum_all := hasSum_sum (fun σ (_ : σ ∈ (Finset.univ : Finset (V → Bool))) => hterm σ)
    rw [← hsum_all.tsum_eq]
    refine tsum_nonneg fun k => ?_
    simp_rw [← Finset.mul_sum]
    exact mul_nonneg (div_nonneg (pow_nonneg ha₀ k) (Nat.cast_nonneg _))
      (ih has (fun v => m₀ v + k * M i₀ v))

/-- Unnormalized Griffiths I: `0 ≤ ∑ σ, isingWeight E J h σ * spinProd A σ`. -/
lemma sum_isingWeight_mul_spinProd_nonneg (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (hh : ∀ v : V, 0 ≤ h v) (A : Finset V) :
    0 ≤ ∑ σ : V → Bool, isingWeight E J h σ * spinProd A σ := by
  let ι := Sym2 V ⊕ V
  let s : Finset ι := E.map Function.Embedding.inl ∪ Finset.univ.map Function.Embedding.inr
  let a : ι → ℝ := Sum.elim J h
  let edgeExp : Sym2 V → V → ℕ :=
    Sym2.lift ⟨fun u v w => (if w = u then 1 else 0) + (if w = v then 1 else 0),
      fun u v => by funext w; dsimp; omega⟩
  let M : ι → V → ℕ := Sum.elim edgeExp (fun u w => if w = u then 1 else 0)
  let m₀ : V → ℕ := fun w => if w ∈ A then 1 else 0
  have ha : ∀ i ∈ s, 0 ≤ a i := by
    intro i hi
    rcases Finset.mem_union.mp hi with h1 | h2
    · rcases Finset.mem_map.mp h1 with ⟨e, he, rfl⟩
      exact hJ e he
    · rcases Finset.mem_map.mp h2 with ⟨v, _, rfl⟩
      exact hh v
  have hmono_A : ∀ σ : V → Bool, spinProd A σ = ∏ v : V, isingSpin (σ v) ^ m₀ v := by
    intro σ
    unfold spinProd
    rw [← Finset.prod_subset (Finset.subset_univ A)]
    · refine Finset.prod_congr rfl fun v hv => ?_
      simp [m₀, hv]
    · intro v _ hv; simp [m₀, hv]
  have hedge_mono : ∀ (e : Sym2 V) (σ : V → Bool),
      edgeSpin σ e = ∏ w : V, isingSpin (σ w) ^ edgeExp e w := by
    intro e σ
    induction e using Sym2.ind with
    | _ u v =>
      change isingSpin (σ u) * isingSpin (σ v) =
        ∏ w : V, isingSpin (σ w) ^ ((if w = u then 1 else 0) + (if w = v then 1 else 0))
      simp_rw [pow_add]
      rw [Finset.prod_mul_distrib]
      have hu : (∏ w : V, isingSpin (σ w) ^ (if w = u then 1 else 0)) = isingSpin (σ u) := by
        rw [Finset.prod_eq_single u]
        · simp
        · intro w _ hwu; simp [hwu]
        · intro h; exact absurd (Finset.mem_univ u) h
      have hv : (∏ w : V, isingSpin (σ w) ^ (if w = v then 1 else 0)) = isingSpin (σ v) := by
        rw [Finset.prod_eq_single v]
        · simp
        · intro w _ hwv; simp [hwv]
        · intro h; exact absurd (Finset.mem_univ v) h
      rw [hu, hv]
  have hsite_mono : ∀ (v : V) (σ : V → Bool),
      isingSpin (σ v) = ∏ w : V, isingSpin (σ w) ^ (if w = v then 1 else 0) := by
    intro v σ
    rw [Finset.prod_eq_single v]
    · simp
    · intro w _ hwv; simp [hwv]
    · intro h; exact absurd (Finset.mem_univ v) h
  have henergy : ∀ σ : V → Bool,
      isingEnergy E J h σ = ∑ i ∈ s, a i * ∏ w : V, isingSpin (σ w) ^ M i w := by
    intro σ
    unfold isingEnergy
    have hdisj : Disjoint (E.map Function.Embedding.inl) ((Finset.univ : Finset V).map Function.Embedding.inr) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_map.mp hx1 with ⟨e, _, rfl⟩
      rcases Finset.mem_map.mp hx2 with ⟨v, _, h⟩
      exact Sum.inl_ne_inr h.symm
    rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
    congr 1
    · refine Finset.sum_congr rfl fun e _ => ?_
      simp [a, M, hedge_mono]
    · refine Finset.sum_congr rfl fun v _ => ?_
      change h v * isingSpin (σ v) = h v * ∏ w : V, isingSpin (σ w) ^ (if w = v then 1 else 0)
      rw [← hsite_mono v σ]
  have hgoal := sum_exp_mul_spinMonomial_nonneg s a ha M m₀
  refine hgoal.trans_eq ?_
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [isingWeight, henergy σ, hmono_A σ]

/-- **Griffiths' First Inequality**: for `J ≥ 0` and `h ≥ 0`, every spin product has nonnegative
expectation. -/
theorem ising_griffiths_first (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (hh : ∀ v : V, 0 ≤ h v) (A : Finset V) :
    0 ≤ isingExpect E J h (spinProd A) :=
  div_nonneg (sum_isingWeight_mul_spinProd_nonneg E J h hJ hh A) (isingZ_pos E J h).le

end GriffithsFirst

section GriffithsSecondAndComparison

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Flip spins of `σ` at sites where `b v = false`. -/
def flipByOverlap (b σ : V → Bool) : V → Bool :=
  fun v => if b v then σ v else !σ v

omit [Fintype V] [DecidableEq V] in
lemma flipByOverlap_spin (b σ : V → Bool) (v : V) :
    isingSpin (flipByOverlap b σ v) = isingSpin (b v) * isingSpin (σ v) := by
  unfold flipByOverlap isingSpin
  cases b v <;> cases σ v <;> norm_num

omit [Fintype V] [DecidableEq V] in
lemma spinProd_flipByOverlap (A : Finset V) (b σ : V → Bool) :
    spinProd A (flipByOverlap b σ) = spinProd A b * spinProd A σ := by
  unfold spinProd
  simp_rw [flipByOverlap_spin, Finset.prod_mul_distrib]

omit [Fintype V] [DecidableEq V] in
lemma edgeSpin_flipByOverlap (b σ : V → Bool) (e : Sym2 V) :
    edgeSpin (flipByOverlap b σ) e = edgeSpin b e * edgeSpin σ e := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [edgeSpin_mk, flipByOverlap_spin]
    ring

/-- The overlap reindexing `(σ, σ') ↦ (σ, fun v => σ v == σ' v)` is a bijection. -/
def overlapEquiv : ((V → Bool) × (V → Bool)) ≃ ((V → Bool) × (V → Bool)) where
  toFun p := (p.1, fun v => (p.1 v == p.2 v))
  invFun p := (p.1, flipByOverlap p.2 p.1)
  left_inv := fun ⟨σ, σ'⟩ => by
    ext v
    · rfl
    · simp only [flipByOverlap]
      cases h1 : σ v <;> cases h2 : σ' v <;> simp
  right_inv := fun ⟨σ, b⟩ => by
    ext v
    · rfl
    · simp only [flipByOverlap]
      cases h1 : σ v <;> cases h2 : b v <;> simp

/-- **Griffiths' Second Inequality**: for `J ≥ 0` and `h ≥ 0`, spin products are nonnegatively
correlated: `⟨σ_A⟩ ⟨σ_B⟩ ≤ ⟨σ_A σ_B⟩`. -/
theorem ising_griffiths_second (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (hh : ∀ v : V, 0 ≤ h v) (A B : Finset V) :
    isingExpect E J h (spinProd A) * isingExpect E J h (spinProd B) ≤
      isingExpect E J h (fun σ => spinProd A σ * spinProd B σ) := by
  have hZ : 0 < isingZ E J h := isingZ_pos E J h
  have hZ2 : 0 < isingZ E J h ^ 2 := sq_pos_of_pos hZ
  -- Rewrite as `0 ≤ 2 * Z^2 * Cov = ∑ σ, ∑ σ', w(σ) w(σ') (σ_A - σ'_A) (σ_B - σ'_B)`
  suffices hcov : 0 ≤ ∑ p : (V → Bool) × (V → Bool),
      isingWeight E J h p.1 * isingWeight E J h p.2 *
        ((spinProd A p.1 - spinProd A p.2) * (spinProd B p.1 - spinProd B p.2)) by
    have hexpand :
        (∑ p : (V → Bool) × (V → Bool),
          isingWeight E J h p.1 * isingWeight E J h p.2 *
            ((spinProd A p.1 - spinProd A p.2) * (spinProd B p.1 - spinProd B p.2))) =
        2 * (isingZ E J h * (∑ σ, isingWeight E J h σ * (spinProd A σ * spinProd B σ)) -
          (∑ σ, isingWeight E J h σ * spinProd A σ) *
          (∑ σ, isingWeight E J h σ * spinProd B σ)) := by
      rw [Fintype.sum_prod_type]
      have hterm : ∀ σ σ' : V → Bool,
          isingWeight E J h σ * isingWeight E J h σ' *
            ((spinProd A σ - spinProd A σ') * (spinProd B σ - spinProd B σ')) =
          (isingWeight E J h σ * (spinProd A σ * spinProd B σ)) * isingWeight E J h σ' +
          isingWeight E J h σ * (isingWeight E J h σ' * (spinProd A σ' * spinProd B σ')) -
          (isingWeight E J h σ * spinProd A σ) * (isingWeight E J h σ' * spinProd B σ') -
          (isingWeight E J h σ * spinProd B σ) * (isingWeight E J h σ' * spinProd A σ') := by
        intro σ σ'; ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul]
      unfold isingZ
      ring
    rw [hexpand] at hcov
    have hnum :
        (∑ σ, isingWeight E J h σ * spinProd A σ) *
          (∑ σ, isingWeight E J h σ * spinProd B σ) ≤
        isingZ E J h * (∑ σ, isingWeight E J h σ * (spinProd A σ * spinProd B σ)) := by linarith
    unfold isingExpect
    rw [div_mul_div_comm, ← sq, div_le_div_iff₀ hZ2 hZ]
    nlinarith
  -- Change variables `(σ, σ') = overlapEquiv.symm (σ, b)`
  rw [← Equiv.sum_comp overlapEquiv.symm]
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_nonneg fun b _ => ?_
  -- For fixed `b`, the couplings are `J_b e = (1 + edgeSpin b e) * J e ≥ 0`, fields `h_b v = (1 + isingSpin (b v)) * h v ≥ 0`
  let Jb : Sym2 V → ℝ := fun e => (1 + edgeSpin b e) * J e
  let hb : V → ℝ := fun v => (1 + isingSpin (b v)) * h v
  have hJb : ∀ e ∈ E, 0 ≤ Jb e := fun e he => by
    have h1 : 0 ≤ 1 + edgeSpin b e := by
      induction e using Sym2.ind with
      | _ u v =>
        simp only [edgeSpin_mk]
        cases b u <;> cases b v <;> norm_num [isingSpin]
    exact mul_nonneg h1 (hJ e he)
  have hhb : ∀ v : V, 0 ≤ hb v := fun v => by
    have h1 : 0 ≤ 1 + isingSpin (b v) := by cases b v <;> norm_num [isingSpin]
    exact mul_nonneg h1 (hh v)
  have hfactor : ∀ σ : V → Bool,
      isingWeight E J h σ * isingWeight E J h (flipByOverlap b σ) = isingWeight E Jb hb σ := by
    intro σ
    unfold isingWeight isingEnergy
    rw [← Real.exp_add]
    congr 1
    simp_rw [edgeSpin_flipByOverlap, flipByOverlap_spin]
    have h1 : (∑ e ∈ E, J e * edgeSpin σ e) + (∑ e ∈ E, J e * (edgeSpin b e * edgeSpin σ e)) =
        ∑ e ∈ E, Jb e * edgeSpin σ e := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => by simp only [Jb]; ring
    have h2 : (∑ v : V, h v * isingSpin (σ v)) +
        (∑ v : V, h v * (isingSpin (b v) * isingSpin (σ v))) =
        ∑ v : V, hb v * isingSpin (σ v) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => by simp only [hb]; ring
    linarith
  have hdiff : ∀ σ : V → Bool,
      (spinProd A σ - spinProd A (flipByOverlap b σ)) *
        (spinProd B σ - spinProd B (flipByOverlap b σ)) =
      ((1 - spinProd A b) * (1 - spinProd B b)) * spinProd (symmDiff A B) σ := by
    intro σ
    rw [spinProd_flipByOverlap, spinProd_flipByOverlap, ← spinProd_mul]
    ring
  have hcoeff : 0 ≤ (1 - spinProd A b) * (1 - spinProd B b) := by
    have hle : ∀ S : Finset V, spinProd S b ≤ 1 := fun S => by
      unfold spinProd
      have : ∀ x : V, |isingSpin (b x)| = 1 := fun x => by cases b x <;> norm_num [isingSpin]
      have habs : |∏ v ∈ S, isingSpin (b v)| = 1 := by
        rw [Finset.abs_prod]
        exact Finset.prod_eq_one fun v _ => this v
      exact (le_abs_self _).trans_eq habs
    exact mul_nonneg (sub_nonneg.mpr (hle A)) (sub_nonneg.mpr (hle B))
  have hrew :
      (∑ σ : V → Bool,
        isingWeight E J h (overlapEquiv.symm (σ, b)).1 *
          isingWeight E J h (overlapEquiv.symm (σ, b)).2 *
          ((spinProd A (overlapEquiv.symm (σ, b)).1 -
            spinProd A (overlapEquiv.symm (σ, b)).2) *
           (spinProd B (overlapEquiv.symm (σ, b)).1 -
            spinProd B (overlapEquiv.symm (σ, b)).2))) =
      ((1 - spinProd A b) * (1 - spinProd B b)) *
        ∑ σ : V → Bool, isingWeight E Jb hb σ * spinProd (symmDiff A B) σ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    change isingWeight E J h σ * isingWeight E J h (flipByOverlap b σ) *
      ((spinProd A σ - spinProd A (flipByOverlap b σ)) *
        (spinProd B σ - spinProd B (flipByOverlap b σ))) = _
    rw [hfactor σ, hdiff σ]
    ring
  rw [hrew]
  exact mul_nonneg hcoeff (sum_isingWeight_mul_spinProd_nonneg E Jb hb hJb hhb (symmDiff A B))

/-- **Doubled-Sign Comparison (Section 7)**: for arbitrary signed fields `h : V → ℝ` and `J ≥ 0`,
`|⟨σ_B⟩_h| ≤ ⟨σ_B⟩_{|h|}`. -/
theorem ising_doubled_sign_comparison (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (B : Finset V) :
    |isingExpect E J h (spinProd B)| ≤ isingExpect E J (fun v => |h v|) (spinProd B) := by
  have hZ_h : 0 < isingZ E J h := isingZ_pos E J h
  have hZ_abs : 0 < isingZ E J (fun v => |h v|) := isingZ_pos E J _
  -- Show both `⟨σ_B⟩_{|h|} - ⟨σ_B⟩_h ≥ 0` and `⟨σ_B⟩_{|h|} + ⟨σ_B⟩_h ≥ 0`
  have hboth : ∀ s : ℝ, s = 1 ∨ s = -1 →
      0 ≤ ∑ p : (V → Bool) × (V → Bool),
        isingWeight E J (fun v => |h v|) p.1 * isingWeight E J h p.2 *
          (spinProd B p.1 + s * spinProd B p.2) := by
    intro s hs
    rw [← Equiv.sum_comp overlapEquiv.symm]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_nonneg fun b _ => ?_
    let Jb : Sym2 V → ℝ := fun e => (1 + edgeSpin b e) * J e
    let hb : V → ℝ := fun v => |h v| + isingSpin (b v) * h v
    have hJb : ∀ e ∈ E, 0 ≤ Jb e := fun e he => by
      have h1 : 0 ≤ 1 + edgeSpin b e := by
        induction e using Sym2.ind with
        | _ u v =>
          simp only [edgeSpin_mk]
          cases b u <;> cases b v <;> norm_num [isingSpin]
      exact mul_nonneg h1 (hJ e he)
    have hhb : ∀ v : V, 0 ≤ hb v := fun v => by
      cases hbv : b v
      · simp only [hb, isingSpin, hbv, Bool.false_eq_true, ↓reduceIte, neg_one_mul]
        linarith [le_abs_self (h v)]
      · simp only [hb, isingSpin, hbv, ↓reduceIte, one_mul]
        linarith [neg_le_abs (h v)]
    have hfactor : ∀ σ : V → Bool,
        isingWeight E J (fun v => |h v|) σ * isingWeight E J h (flipByOverlap b σ) =
          isingWeight E Jb hb σ := by
      intro σ
      unfold isingWeight isingEnergy
      rw [← Real.exp_add]
      congr 1
      simp_rw [edgeSpin_flipByOverlap, flipByOverlap_spin]
      have h1 : (∑ e ∈ E, J e * edgeSpin σ e) + (∑ e ∈ E, J e * (edgeSpin b e * edgeSpin σ e)) =
          ∑ e ∈ E, Jb e * edgeSpin σ e := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => by simp only [Jb]; ring
      have h2 : (∑ v : V, |h v| * isingSpin (σ v)) +
          (∑ v : V, h v * (isingSpin (b v) * isingSpin (σ v))) =
          ∑ v : V, hb v * isingSpin (σ v) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => by simp only [hb]; ring
      linarith
    have hcoeff : 0 ≤ 1 + s * spinProd B b := by
      have habs : |spinProd B b| = 1 := by
        unfold spinProd
        rw [Finset.abs_prod]
        exact Finset.prod_eq_one fun v _ => by cases b v <;> norm_num [isingSpin]
      rcases hs with rfl | rfl
      · linarith [neg_le_of_abs_le habs.le]
      · linarith [le_of_abs_le habs.le]
    have hrew :
        (∑ σ : V → Bool,
          isingWeight E J (fun v => |h v|) (overlapEquiv.symm (σ, b)).1 *
            isingWeight E J h (overlapEquiv.symm (σ, b)).2 *
            (spinProd B (overlapEquiv.symm (σ, b)).1 +
              s * spinProd B (overlapEquiv.symm (σ, b)).2)) =
        (1 + s * spinProd B b) * ∑ σ : V → Bool, isingWeight E Jb hb σ * spinProd B σ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      change isingWeight E J (fun v => |h v|) σ * isingWeight E J h (flipByOverlap b σ) *
        (spinProd B σ + s * spinProd B (flipByOverlap b σ)) = _
      rw [hfactor σ, spinProd_flipByOverlap]
      ring
    rw [hrew]
    exact mul_nonneg hcoeff (sum_isingWeight_mul_spinProd_nonneg E Jb hb hJb hhb B)
  have hident : ∀ s : ℝ,
      (∑ p : (V → Bool) × (V → Bool),
        isingWeight E J (fun v => |h v|) p.1 * isingWeight E J h p.2 *
          (spinProd B p.1 + s * spinProd B p.2)) =
      (∑ σ, isingWeight E J (fun v => |h v|) σ * spinProd B σ) * isingZ E J h +
        s * (isingZ E J (fun v => |h v|) * (∑ σ, isingWeight E J h σ * spinProd B σ)) := by
    intro s
    rw [Fintype.sum_prod_type]
    have hterm : ∀ σ σ' : V → Bool,
        isingWeight E J (fun v => |h v|) σ * isingWeight E J h σ' *
          (spinProd B σ + s * spinProd B σ') =
        (isingWeight E J (fun v => |h v|) σ * spinProd B σ) * isingWeight E J h σ' +
        s * (isingWeight E J (fun v => |h v|) σ * (isingWeight E J h σ' * spinProd B σ')) := by
      intro σ σ'; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    unfold isingZ
    ring
  have hplus := hboth 1 (Or.inl rfl)
  have hminus := hboth (-1) (Or.inr rfl)
  rw [hident 1] at hplus
  rw [hident (-1)] at hminus
  rw [abs_le]
  unfold isingExpect
  constructor
  · rw [← neg_div, div_le_div_iff₀ hZ_abs hZ_h]
    linarith
  · rw [div_le_div_iff₀ hZ_h hZ_abs]
    linarith

end GriffithsSecondAndComparison

end XYHeisenberg
