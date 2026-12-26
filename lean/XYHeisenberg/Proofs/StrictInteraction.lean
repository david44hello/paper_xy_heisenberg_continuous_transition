-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Defs.Model
public import XYHeisenberg.Proofs.FiniteIsing
public import XYHeisenberg.Proofs.PlanarGinibre
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.List.Chain
public import Mathlib.Tactic

@[expose] public section

/-!
# Strict Amplitude Interaction and Supermodularity (Lemma 3.3 & Section 5 `n = 3` Step)

For any finite set `Λ : Finset (Site d)` and inhomogeneous nonnegative edge couplings
`K : Sym2 (Site d) → ℝ` (`0 ≤ K e ≤ K_max`), consider the effective amplitude log-partition
function on `(0, 1)^Λ`:
`H_Λ(K, n, r) = log Z_1((K_e r_i r_j)_{e ∈ E_Λ}) + log Z_{n-1}((K_e q_i q_j)_{e ∈ E_Λ})`,
where `q_i = √(1 - r_i^2)`, `Z_1` is the finite Ising partition function (`isingZ`), and
`Z_2` is the finite planar XY partition function (`planarZ`).

We prove Lemma 3.3:
1. All off-diagonal mixed partial derivatives `∂_i ∂_j H_Λ(r)` (`i ≠ j`) are nonnegative on `(0, 1)^Λ`.
2. For every `z : Site d` with `z ≠ 0` (`d ≥ 2`), there is a finite lattice cycle `C_z`
   containing `0` and `z` (depending only on `d, z`) and a positive constant
   `c(d, z, a, K_min, K_max) > 0` (independent of `Λ` and all amplitudes outside `i + C_z`)
   such that whenever `i + C_z ⊆ Λ`, `K ≥ K_min > 0` on edges of `i + C_z`, `K ≤ K_max` on all
   edges, and `r_x ≥ a > 0` on `i + C_z`, we have `∂_i ∂_{i+z} H_Λ(r) ≥ c`.
3. Integrating the mixed partial derivatives yields the supermodularity lower bound:
   for any `R, T : Λ → ℝ` in `(0, 1)^Λ` with `L = min R T`, `A = max (R - T) 0`,
   `B = max (T - R) 0`,
   `H_Λ(R ∨ T) + H_Λ(R ∧ T) - H_Λ(R) - H_Λ(T)` is nonnegative and bounded below by
   `c * ∑_{i : i+C_z ⊆ Λ, min_{x ∈ i+C_z} L_x ≥ a} A_i * B_{i+z}`.

Stating this for inhomogeneous `K` covers both Proposition 3.1 (`K ≡ β`, `n ∈ {2, 3}`) and the
Heisenberg (`n = 3`) conditional transverse step in Section 5 (`K_{xy} = β q_x q_y`, `n = 2`).
-/

noncomputable section

open Classical Finset BigOperators

namespace XYHeisenberg

section StrictInteractionDefs

/-- Internal unordered edges of `Λ`, viewed as pairs in `Sym2 Λ`. -/
def internalEdgesSub {d : ℕ} (Λ : Finset (Site d)) : Finset (Sym2 Λ) :=
  (Λ.attach ×ˢ Λ.attach).filter (fun p => s(p.1.1, p.2.1) ∈ internalEdges Λ)
    |>.image (fun p => s(p.1, p.2))

/-- Product `f x * f y` on an unordered pair `s(x, y) : Sym2 V`. -/
def edgeValProd {V : Type*} (f : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun x y => f x * f y, fun _ _ => mul_comm _ _⟩

/-- Effective amplitude log-partition function `H_Λ(K, n, r)` on `Λ → ℝ` with inhomogeneous
edge strengths `K : Sym2 (Site d) → ℝ` (`n = 2` uses two Ising factors; `n = 3` uses one Ising
factor and one planar XY factor). -/
def ampFreeLogZ {d : ℕ} (n : ℕ) (Λ : Finset (Site d))
    (K : Sym2 (Site d) → ℝ) (r : Λ → ℝ) : ℝ :=
  let E := internalEdgesSub Λ
  let Ksub : Sym2 Λ → ℝ := fun e => K (Sym2.map Subtype.val e)
  let J₁ : Sym2 Λ → ℝ := fun e => Ksub e * edgeValProd r e
  let J₂ : Sym2 Λ → ℝ := fun e => Ksub e * edgeValProd (fun x => Real.sqrt (1 - (r x) ^ 2)) e
  Real.log (isingZ E J₁ 0) +
    if n = 2 then Real.log (isingZ E J₂ 0) else Real.log (planarZ E J₂ 0 0)

/-- Coordinate update `Function.update r i s` for partial differentiation. -/
def partialDerivAt {V : Type*} [DecidableEq V] (F : (V → ℝ) → ℝ) (i : V) (r : V → ℝ) : ℝ :=
  deriv (fun s : ℝ => F (Function.update r i s)) (r i)

/-- Mixed second partial derivative `∂_i ∂_j F(r)`. -/
def mixedPartialDerivAt {V : Type*} [DecidableEq V] (F : (V → ℝ) → ℝ) (i j : V) (r : V → ℝ) : ℝ :=
  partialDerivAt (partialDerivAt F j) i r

/-! ### Private Helpers: Edge Product Derivatives and `q(t) = √(1 - t^2)` -/

private def edgeProdD1 {V : Type*} [DecidableEq V] (g g' : ℝ → ℝ) (j : V) (r : V → ℝ) :
    Sym2 V → ℝ :=
  Sym2.lift
    ⟨fun u v =>
      (if u = j then g' (r j) else 0) * g (r v) + g (r u) * (if v = j then g' (r j) else 0),
     fun _ _ => by dsimp; ring⟩

private def edgeProdD2 {V : Type*} [DecidableEq V] (g' : ℝ → ℝ) (i j : V) (r : V → ℝ) :
    Sym2 V → ℝ :=
  Sym2.lift
    ⟨fun u v =>
      (if u = j then g' (r j) else 0) * (if v = i then g' (r i) else 0) +
        (if u = i then g' (r i) else 0) * (if v = j then g' (r j) else 0),
     fun _ _ => by dsimp; ring⟩

private lemma hasDerivAt_update_comp {V : Type*} [DecidableEq V]
    (g : ℝ → ℝ) (g' : ℝ) (j u : V) (r : V → ℝ) (s₀ : ℝ) (hg : HasDerivAt g g' s₀) :
    HasDerivAt (fun s : ℝ => g (Function.update r j s u)) (if u = j then g' else 0) s₀ := by
  by_cases huj : u = j
  · subst huj
    simp only [↓reduceIte, Function.update_self]
    exact hg
  · simp only [huj, ↓reduceIte, Function.update_of_ne huj]
    exact hasDerivAt_const s₀ (g (r u))

private lemma hasDerivAt_edgeValProd {V : Type*} [DecidableEq V]
    (g g' : ℝ → ℝ) (j : V) (r : V → ℝ) (s₀ : ℝ) (hg : HasDerivAt g (g' s₀) s₀) (e : Sym2 V) :
    HasDerivAt (fun s : ℝ => edgeValProd (fun x => g (Function.update r j s x)) e)
      (edgeProdD1 g g' j (Function.update r j s₀) e) s₀ := by
  refine Sym2.ind (fun u v => ?_) e
  simp only [edgeValProd, edgeProdD1, Sym2.lift_mk, Function.update_self]
  exact (hasDerivAt_update_comp g (g' s₀) j u r s₀ hg).fun_mul
    (hasDerivAt_update_comp g (g' s₀) j v r s₀ hg)

private lemma hasDerivAt_edgeProdD1 {V : Type*} [DecidableEq V]
    (g g' : ℝ → ℝ) (i j : V) (hij : i ≠ j) (r : V → ℝ) (s₀ : ℝ)
    (hg : HasDerivAt g (g' s₀) s₀) (e : Sym2 V) :
    HasDerivAt (fun s : ℝ => edgeProdD1 g g' j (Function.update r i s) e)
      (edgeProdD2 g' i j (Function.update r i s₀) e) s₀ := by
  refine Sym2.ind (fun u v => ?_) e
  simp only [edgeProdD1, edgeProdD2, Sym2.lift_mk, Function.update_of_ne hij.symm,
    Function.update_self]
  exact ((hasDerivAt_update_comp g (g' s₀) i v r s₀ hg).const_mul
      (if u = j then g' (r j) else 0)).fun_add
    ((hasDerivAt_update_comp g (g' s₀) i u r s₀ hg).mul_const
      (if v = j then g' (r j) else 0))

private lemma edgeValProd_nonneg {V : Type*} (f : V → ℝ) (hf : ∀ x, 0 ≤ f x) (e : Sym2 V) :
    0 ≤ edgeValProd f e := by
  refine Sym2.ind (fun u v => ?_) e
  exact mul_nonneg (hf u) (hf v)

private lemma edgeValProd_abs_le {V : Type*} (f : V → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ x, |f x| ≤ M) (e : Sym2 V) :
    |edgeValProd f e| ≤ M * M := by
  refine Sym2.ind (fun u v => ?_) e
  simp only [edgeValProd, Sym2.lift_mk, abs_mul]
  exact mul_le_mul (hf u) (hf v) (abs_nonneg _) hM

private lemma edgeProdD1_nonneg {V : Type*} [DecidableEq V] (g g' : ℝ → ℝ) (j : V) (r : V → ℝ)
    (hg : ∀ x, 0 ≤ g (r x)) (hg' : 0 ≤ g' (r j)) (e : Sym2 V) :
    0 ≤ edgeProdD1 g g' j r e := by
  refine Sym2.ind (fun u v => ?_) e
  simp only [edgeProdD1, Sym2.lift_mk]
  refine add_nonneg (mul_nonneg ?_ (hg v)) (mul_nonneg (hg u) ?_)
  · split_ifs <;> [exact hg'; exact le_rfl]
  · split_ifs <;> [exact hg'; exact le_rfl]

private lemma edgeProdD1_nonpos {V : Type*} [DecidableEq V] (g g' : ℝ → ℝ) (j : V) (r : V → ℝ)
    (hg : ∀ x, 0 ≤ g (r x)) (hg' : g' (r j) ≤ 0) (e : Sym2 V) :
    edgeProdD1 g g' j r e ≤ 0 := by
  refine Sym2.ind (fun u v => ?_) e
  simp only [edgeProdD1, Sym2.lift_mk]
  refine add_nonpos (mul_nonpos_of_nonpos_of_nonneg ?_ (hg v))
    (mul_nonpos_of_nonneg_of_nonpos (hg u) ?_)
  · split_ifs <;> [exact hg'; exact le_rfl]
  · split_ifs <;> [exact hg'; exact le_rfl]

private lemma edgeProdD1_abs_le {V : Type*} [DecidableEq V] (g g' : ℝ → ℝ) (j : V) (r : V → ℝ)
    (M₀ M₁ : ℝ) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hg : ∀ x, |g (r x)| ≤ M₀) (hg' : |g' (r j)| ≤ M₁) (e : Sym2 V) :
    |edgeProdD1 g g' j r e| ≤ 2 * (M₀ * M₁) := by
  refine Sym2.ind (fun u v => ?_) e
  simp only [edgeProdD1, Sym2.lift_mk]
  have h1 : |(if u = j then g' (r j) else 0) * g (r v)| ≤ M₁ * M₀ := by
    rw [abs_mul]
    refine mul_le_mul ?_ (hg v) (abs_nonneg _) hM₁
    split_ifs
    · exact hg'
    · simpa using hM₁
  have h2 : |g (r u) * (if v = j then g' (r j) else 0)| ≤ M₀ * M₁ := by
    rw [abs_mul]
    refine mul_le_mul (hg u) ?_ (abs_nonneg _) hM₀
    split_ifs
    · exact hg'
    · simpa using hM₁
  calc |(if u = j then g' (r j) else 0) * g (r v) + g (r u) * (if v = j then g' (r j) else 0)|
      ≤ |(if u = j then g' (r j) else 0) * g (r v)| +
          |g (r u) * (if v = j then g' (r j) else 0)| := abs_add_le _ _
    _ ≤ M₁ * M₀ + M₀ * M₁ := add_le_add h1 h2
    _ = 2 * (M₀ * M₁) := by ring

private lemma edgeProdD2_nonneg {V : Type*} [DecidableEq V] (g' : ℝ → ℝ) (i j : V) (r : V → ℝ)
    (hprod : 0 ≤ g' (r j) * g' (r i)) (e : Sym2 V) :
    0 ≤ edgeProdD2 g' i j r e := by
  refine Sym2.ind (fun u v => ?_) e
  simp only [edgeProdD2, Sym2.lift_mk]
  refine add_nonneg ?_ ?_
  · split_ifs <;> first | exact hprod | simp
  · split_ifs <;> linarith

private def qFun (t : ℝ) : ℝ := Real.sqrt (1 - t ^ 2)

private def qDeriv (t : ℝ) : ℝ := -t / Real.sqrt (1 - t ^ 2)

private lemma hasDerivAt_qFun (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
    HasDerivAt qFun (qDeriv s) s := by
  have hpos : 0 < 1 - s ^ 2 := by nlinarith
  have hsqrt_ne : Real.sqrt (1 - s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := by
    simpa using hasDerivAt_pow 2 s
  have h1 : HasDerivAt (fun t : ℝ => (1 : ℝ) - t ^ 2) (-(2 * s)) s := by
    simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub hsq
  have h2 : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2))
      (-(2 * s) / (2 * Real.sqrt (1 - s ^ 2))) s := h1.sqrt hpos.ne'
  have hd : -(2 * s) / (2 * Real.sqrt (1 - s ^ 2)) = qDeriv s := by
    unfold qDeriv
    field_simp [hsqrt_ne]
  rw [hd] at h2
  exact h2

private lemma qFun_abs_le_one (t : ℝ) (_ht0 : 0 < t) (_ht1 : t < 1) : |qFun t| ≤ 1 := by
  unfold qFun
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  calc Real.sqrt (1 - t ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith)
    _ = 1 := Real.sqrt_one

private lemma qDeriv_nonpos (t : ℝ) (ht0 : 0 < t) : qDeriv t ≤ 0 := by
  unfold qDeriv
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _)

private lemma qDeriv_abs_le_on_Icc {a b t : ℝ} (ha : 0 < a) (hb : b < 1) (ht : t ∈ Set.Icc a b) :
    |qDeriv t| ≤ 1 / Real.sqrt (1 - b ^ 2) := by
  have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
  have ht1 : t < 1 := lt_of_le_of_lt ht.2 hb
  have hb0 : 0 < b := lt_of_lt_of_le ht0 ht.2
  have hb_pos : 0 < 1 - b ^ 2 := by nlinarith
  unfold qDeriv
  rw [abs_div, abs_neg, abs_of_pos ht0, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div₀ zero_le_one ht1.le (Real.sqrt_pos.mpr hb_pos)
    (Real.sqrt_le_sqrt (by nlinarith [ht.2]))

/-! ### Private Helpers: Ising and Planar Log-Partition Derivatives -/

private lemma exists_spinProd_eq_edgeSpin {V : Type*} [DecidableEq V] (e : Sym2 V) :
    ∃ A : Finset V, ∀ σ : V → Bool, edgeSpin σ e = spinProd A σ := by
  refine Sym2.ind (fun u v => ?_) e
  by_cases huv : u = v
  · subst huv
    refine ⟨∅, fun σ => ?_⟩
    rw [edgeSpin_eq_spinProd]
    simp [spinProd]
  · refine ⟨{u, v}, fun σ => ?_⟩
    rw [edgeSpin_eq_spinProd, ite_eq_right_iff.mpr (fun h => absurd h huv)]

private lemma ising_edgeSpin_mean_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hJ : ∀ e ∈ E, 0 ≤ J e) (e : Sym2 V) :
    0 ≤ isingExpect E J 0 (fun σ => edgeSpin σ e) := by
  obtain ⟨A, hA⟩ := exists_spinProd_eq_edgeSpin e
  have heq : (fun σ : V → Bool => edgeSpin σ e) = spinProd A := funext hA
  rw [heq]
  exact ising_griffiths_first E J 0 hJ (fun _ => le_rfl) A

private lemma ising_edgeSpin_cov_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hJ : ∀ e ∈ E, 0 ≤ J e) (e f : Sym2 V) :
    0 ≤ isingExpect E J 0 (fun σ => edgeSpin σ e * edgeSpin σ f) -
          isingExpect E J 0 (fun σ => edgeSpin σ e) *
            isingExpect E J 0 (fun σ => edgeSpin σ f) := by
  obtain ⟨A, hA⟩ := exists_spinProd_eq_edgeSpin e
  obtain ⟨B, hB⟩ := exists_spinProd_eq_edgeSpin f
  have heqA : (fun σ : V → Bool => edgeSpin σ e) = spinProd A := funext hA
  have heqB : (fun σ : V → Bool => edgeSpin σ f) = spinProd B := funext hB
  have heqAB : (fun σ : V → Bool => edgeSpin σ e * edgeSpin σ f) =
      (fun σ : V → Bool => spinProd A σ * spinProd B σ) := by
    ext σ
    rw [hA σ, hB σ]
  rw [heqA, heqB, heqAB]
  exact sub_nonneg.mpr (ising_griffiths_second E J 0 hJ (fun _ => le_rfl) A B)

private lemma hasDerivAt_ising_weightedSum {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : ℝ → Sym2 V → ℝ) (J' : Sym2 V → ℝ)
    (φ : (V → Bool) → ℝ) (s₀ : ℝ)
    (hJ : ∀ e ∈ E, HasDerivAt (fun s => J s e) (J' e) s₀) :
    HasDerivAt (fun s => ∑ σ : V → Bool, isingWeight E (J s) 0 σ * φ σ)
      (∑ e ∈ E, (∑ σ : V → Bool, isingWeight E (J s₀) 0 σ * (φ σ * edgeSpin σ e)) * J' e) s₀ := by
  have hterm : ∀ σ : V → Bool,
      HasDerivAt (fun s => isingWeight E (J s) 0 σ * φ σ)
        (isingWeight E (J s₀) 0 σ * (∑ e ∈ E, J' e * edgeSpin σ e) * φ σ) s₀ := by
    intro σ
    have hE : HasDerivAt (fun s => isingEnergy E (J s) 0 σ)
        (∑ e ∈ E, J' e * edgeSpin σ e) s₀ := by
      have hsum : HasDerivAt (fun s => ∑ e ∈ E, J s e * edgeSpin σ e)
          (∑ e ∈ E, J' e * edgeSpin σ e) s₀ :=
        HasDerivAt.fun_sum (fun e he => (hJ e he).mul_const (edgeSpin σ e))
      have hE_eq : (fun s => isingEnergy E (J s) 0 σ) =
          (fun s => ∑ e ∈ E, J s e * edgeSpin σ e) := by
        ext s; simp [isingEnergy]
      rw [hE_eq]
      exact hsum
    exact hE.exp.mul_const (φ σ)
  convert HasDerivAt.fun_sum (u := (Finset.univ : Finset (V → Bool)))
    (fun σ _ => hterm σ) using 1
  calc ∑ e ∈ E, (∑ σ : V → Bool, isingWeight E (J s₀) 0 σ * (φ σ * edgeSpin σ e)) * J' e
      = ∑ e ∈ E, ∑ σ : V → Bool, isingWeight E (J s₀) 0 σ * (J' e * edgeSpin σ e) * φ σ := by
          refine Finset.sum_congr rfl (fun e _ => ?_)
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun σ _ => by ring)
    _ = ∑ σ : V → Bool, ∑ e ∈ E, isingWeight E (J s₀) 0 σ * (J' e * edgeSpin σ e) * φ σ :=
          Finset.sum_comm
    _ = ∑ σ : V → Bool, isingWeight E (J s₀) 0 σ * (∑ e ∈ E, J' e * edgeSpin σ e) * φ σ := by
          refine Finset.sum_congr rfl (fun σ _ => ?_)
          rw [Finset.mul_sum, Finset.sum_mul]

private lemma hasDerivAt_log_isingZ {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : ℝ → Sym2 V → ℝ) (J' : Sym2 V → ℝ) (s₀ : ℝ)
    (hJ : ∀ e ∈ E, HasDerivAt (fun s => J s e) (J' e) s₀) :
    HasDerivAt (fun s => Real.log (isingZ E (J s) 0))
      (∑ e ∈ E, isingExpect E (J s₀) 0 (fun σ => edgeSpin σ e) * J' e) s₀ := by
  have hZ : HasDerivAt (fun s => isingZ E (J s) 0)
      (∑ e ∈ E, (∑ σ : V → Bool, isingWeight E (J s₀) 0 σ * edgeSpin σ e) * J' e) s₀ := by
    convert hasDerivAt_ising_weightedSum E J J' (fun _ => 1) s₀ hJ using 1
    · ext s
      simp [isingZ]
    · refine Finset.sum_congr rfl (fun e _ => ?_)
      simp
  convert hZ.log (isingZ_pos E (J s₀) 0).ne' using 1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  simp only [isingExpect, mul_div_right_comm]

private lemma hasDerivAt_isingExpect {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : ℝ → Sym2 V → ℝ) (J' : Sym2 V → ℝ)
    (φ : (V → Bool) → ℝ) (s₀ : ℝ)
    (hJ : ∀ e ∈ E, HasDerivAt (fun s => J s e) (J' e) s₀) :
    HasDerivAt (fun s => isingExpect E (J s) 0 φ)
      (∑ e ∈ E,
        (isingExpect E (J s₀) 0 (fun σ => φ σ * edgeSpin σ e) -
          isingExpect E (J s₀) 0 φ * isingExpect E (J s₀) 0 (fun σ => edgeSpin σ e)) *
        J' e) s₀ := by
  have hN := hasDerivAt_ising_weightedSum E J J' φ s₀ hJ
  have hD : HasDerivAt (fun s => isingZ E (J s) 0)
      (∑ e ∈ E, (∑ σ : V → Bool, isingWeight E (J s₀) 0 σ * edgeSpin σ e) * J' e) s₀ := by
    convert hasDerivAt_ising_weightedSum E J J' (fun _ => 1) s₀ hJ using 1
    · ext s; simp [isingZ]
    · refine Finset.sum_congr rfl (fun e _ => by simp)
  have hZ_ne : isingZ E (J s₀) 0 ≠ 0 := (isingZ_pos E (J s₀) 0).ne'
  convert hN.fun_div hD hZ_ne using 1
  · ext s; rfl
  · set Z := isingZ E (J s₀) 0
    set N₀ := ∑ σ : V → Bool, isingWeight E (J s₀) 0 σ * φ σ
    calc ∑ e ∈ E,
            (isingExpect E (J s₀) 0 (fun σ => φ σ * edgeSpin σ e) -
              isingExpect E (J s₀) 0 φ * isingExpect E (J s₀) 0 (fun σ => edgeSpin σ e)) * J' e
        = (∑ e ∈ E,
            ((∑ σ : V → Bool, isingWeight E (J s₀) 0 σ * (φ σ * edgeSpin σ e)) * J' e * Z -
              N₀ * ((∑ σ : V → Bool, isingWeight E (J s₀) 0 σ * edgeSpin σ e) * J' e))) / Z ^ 2 := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl (fun e _ => ?_)
            simp only [isingExpect]
            change (_ / Z - (N₀ / Z) * (_ / Z)) * J' e = _ / Z ^ 2
            field_simp [hZ_ne]
      _ = ((∑ e ∈ E, (∑ σ : V → Bool, isingWeight E (J s₀) 0 σ * (φ σ * edgeSpin σ e)) * J' e) * Z -
            N₀ * (∑ e ∈ E, (∑ σ : V → Bool, isingWeight E (J s₀) 0 σ * edgeSpin σ e) * J' e)) /
          Z ^ 2 := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]

private lemma isProbabilityMeasure_circleAngleLaw :
    MeasureTheory.IsProbabilityMeasure circleAngleLaw := by
  constructor
  simp only [circleAngleLaw, MeasureTheory.Measure.smul_apply,
    MeasureTheory.Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, smul_eq_mul]
  exact ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne' ENNReal.ofReal_ne_top

private lemma isProbabilityMeasure_angleProdMeasure (V : Type*) [Fintype V] :
    MeasureTheory.IsProbabilityMeasure (angleProdMeasure V) := by
  have : MeasureTheory.IsProbabilityMeasure circleAngleLaw :=
    isProbabilityMeasure_circleAngleLaw
  unfold angleProdMeasure
  infer_instance

private lemma continuous_edgeCos {V : Type*} (e : Sym2 V) :
    Continuous (fun θ : V → ℝ => edgeCos θ e) := by
  refine Sym2.ind (fun u v => ?_) e
  simp only [edgeCos, Sym2.lift_mk]
  exact Real.continuous_cos.comp ((continuous_apply u).sub (continuous_apply v))

private lemma abs_edgeCos_le_one {V : Type*} (θ : V → ℝ) (e : Sym2 V) :
    |edgeCos θ e| ≤ 1 := by
  refine Sym2.ind (fun u v => ?_) e
  simp only [edgeCos, Sym2.lift_mk]
  exact Real.abs_cos_le_one (θ u - θ v)

private lemma continuous_planarEnergy_zero {V : Type*} [Fintype V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) :
    Continuous (fun θ : V → ℝ => planarEnergy E J 0 0 θ) := by
  have h1 : Continuous (fun θ : V → ℝ => ∑ e ∈ E, J e * edgeCos θ e) :=
    continuous_finsetSum E (fun e _ => continuous_const.mul (continuous_edgeCos e))
  have h2 : Continuous (fun θ : V → ℝ => ∑ v : V, (0 : ℝ) * Real.cos (θ v - 0)) := by
    simp only [zero_mul, Finset.sum_const_zero]
    exact continuous_const
  exact h1.add h2

private lemma abs_planarEnergy_zero_le {V : Type*} [Fintype V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (θ : V → ℝ) :
    |planarEnergy E J 0 0 θ| ≤ ∑ e ∈ E, |J e| := by
  have h0 : planarEnergy E J 0 0 θ = ∑ e ∈ E, J e * edgeCos θ e := by
    simp [planarEnergy]
  rw [h0]
  calc |∑ e ∈ E, J e * edgeCos θ e|
      ≤ ∑ e ∈ E, |J e * edgeCos θ e| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e ∈ E, |J e| := by
        refine Finset.sum_le_sum (fun e _ => ?_)
        rw [abs_mul]
        calc |J e| * |edgeCos θ e| ≤ |J e| * 1 :=
              mul_le_mul_of_nonneg_left (abs_edgeCos_le_one θ e) (abs_nonneg _)
          _ = |J e| := mul_one _

private lemma integrable_angleProd_of_bounded {V : Type*} [Fintype V]
    (f : (V → ℝ) → ℝ) (C : ℝ) (hf_cont : Continuous f) (hf_bound : ∀ θ, |f θ| ≤ C) :
    MeasureTheory.Integrable f (angleProdMeasure V) := by
  have : MeasureTheory.IsProbabilityMeasure (angleProdMeasure V) :=
    isProbabilityMeasure_angleProdMeasure V
  exact MeasureTheory.Integrable.of_bound hf_cont.aestronglyMeasurable C
    (Filter.Eventually.of_forall (fun θ => by rw [Real.norm_eq_abs]; exact hf_bound θ))

private lemma planarZ_pos {V : Type*} [Fintype V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) :
    0 < planarZ E J 0 0 := by
  have : MeasureTheory.IsProbabilityMeasure (angleProdMeasure V) :=
    isProbabilityMeasure_angleProdMeasure V
  set B := ∑ e ∈ E, |J e|
  have hpos : 0 < Real.exp (-B) := Real.exp_pos (-B)
  have hint : MeasureTheory.Integrable
      (fun θ : V → ℝ => Real.exp (planarEnergy E J 0 0 θ)) (angleProdMeasure V) := by
    refine integrable_angleProd_of_bounded _ (Real.exp B)
      (Real.continuous_exp.comp (continuous_planarEnergy_zero E J)) (fun θ => ?_)
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_planarEnergy_zero_le E J θ))
  have hle : (∫ _ : V → ℝ, Real.exp (-B) ∂(angleProdMeasure V)) ≤ planarZ E J 0 0 := by
    refine MeasureTheory.integral_mono (MeasureTheory.integrable_const _) hint (fun θ => ?_)
    exact Real.exp_le_exp.mpr (neg_le_of_abs_le (abs_planarEnergy_zero_le E J θ))
  rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul] at hle
  exact lt_of_lt_of_le hpos hle

private lemma planar_edgeCos_mean_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hJ : ∀ e ∈ E, 0 ≤ J e) (e : Sym2 V) :
    0 ≤ planarExpect E J 0 0 (fun θ => edgeCos θ e) := by
  refine Sym2.ind (fun u v => ?_) e
  let k : V → ℤ := fun w => (if w = u then 1 else 0) - (if w = v then 1 else 0)
  have hk := planar_cos_mean_nonneg E J 0 hJ (fun _ => le_rfl) k
  convert hk using 2
  ext θ
  simp only [edgeCos, Sym2.lift_mk]
  congr 1
  calc θ u - θ v
      = (∑ w : V, if w = u then θ w else 0) - (∑ w : V, if w = v then θ w else 0) := by
          simp
    _ = ∑ w : V, ((k w : ℝ) * θ w) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun w _ => ?_)
          dsimp [k]
          split_ifs <;> push_cast <;> ring

private lemma hasDerivAt_planar_weightedIntegral {V : Type*} [Fintype V]
    (E : Finset (Sym2 V)) (J J' : ℝ → Sym2 V → ℝ)
    (φ : (V → ℝ) → ℝ) (Mφ : ℝ) (hMφ : 0 ≤ Mφ)
    (hφ_cont : Continuous φ) (hφ_bound : ∀ θ, |φ θ| ≤ Mφ)
    (a b s₀ : ℝ) (ha : a < s₀) (hb : s₀ < b)
    (M₁ M₂ : Sym2 V → ℝ)
    (hJ_deriv : ∀ s ∈ Set.Icc a b, ∀ e ∈ E, HasDerivAt (fun y => J y e) (J' s e) s)
    (hJ_bound : ∀ s ∈ Set.Icc a b, ∀ e ∈ E, |J s e| ≤ M₁ e)
    (hJ'_bound : ∀ s ∈ Set.Icc a b, ∀ e ∈ E, |J' s e| ≤ M₂ e) :
    HasDerivAt
      (fun s => ∫ θ, Real.exp (planarEnergy E (J s) 0 0 θ) * φ θ ∂(angleProdMeasure V))
      (∑ e ∈ E,
        (∫ θ, Real.exp (planarEnergy E (J s₀) 0 0 θ) * (φ θ * edgeCos θ e)
          ∂(angleProdMeasure V)) * J' s₀ e) s₀ := by
  have : MeasureTheory.IsProbabilityMeasure (angleProdMeasure V) :=
    isProbabilityMeasure_angleProdMeasure V
  let F (s : ℝ) (θ : V → ℝ) : ℝ := Real.exp (planarEnergy E (J s) 0 0 θ) * φ θ
  let F' (s : ℝ) (θ : V → ℝ) : ℝ :=
    Real.exp (planarEnergy E (J s) 0 0 θ) * (∑ e ∈ E, J' s e * edgeCos θ e) * φ θ
  let B : ℝ := Real.exp (∑ e ∈ E, M₁ e) * (∑ e ∈ E, M₂ e) * Mφ
  have hs₀_mem : s₀ ∈ Set.Icc a b := ⟨ha.le, hb.le⟩
  have hM₂_nonneg : ∀ e ∈ E, 0 ≤ M₂ e := fun e he =>
    le_trans (abs_nonneg _) (hJ'_bound s₀ hs₀_mem e he)
  have hF_cont : ∀ s : ℝ, Continuous (F s) := fun s =>
    (Real.continuous_exp.comp (continuous_planarEnergy_zero E (J s))).mul hφ_cont
  have hF'_cont : Continuous (F' s₀) :=
    ((Real.continuous_exp.comp (continuous_planarEnergy_zero E (J s₀))).mul
      (continuous_finsetSum E (fun e _ => continuous_const.mul (continuous_edgeCos e)))).mul
      hφ_cont
  have hF_meas : ∀ᶠ (s : ℝ) in nhds s₀,
      MeasureTheory.AEStronglyMeasurable (F s) (angleProdMeasure V) :=
    Filter.Eventually.of_forall (fun s => (hF_cont s).aestronglyMeasurable)
  have hF_int : MeasureTheory.Integrable (F s₀) (angleProdMeasure V) := by
    refine integrable_angleProd_of_bounded (F s₀)
      (Real.exp (∑ e ∈ E, |J s₀ e|) * Mφ) (hF_cont s₀) (fun θ => ?_)
    dsimp [F]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul
      (Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_planarEnergy_zero_le E (J s₀) θ)))
      (hφ_bound θ) (abs_nonneg _) (Real.exp_pos _).le
  have h_bound : ∀ᵐ θ ∂(angleProdMeasure V), ∀ s ∈ Set.Icc a b, ‖F' s θ‖ ≤ B := by
    refine Filter.Eventually.of_forall (fun θ s hs => ?_)
    rw [Real.norm_eq_abs]
    dsimp [F', B]
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (planarEnergy E (J s) 0 0 θ) ≤ Real.exp (∑ e ∈ E, M₁ e) := by
      refine Real.exp_le_exp.mpr ?_
      calc planarEnergy E (J s) 0 0 θ
          ≤ |planarEnergy E (J s) 0 0 θ| := le_abs_self _
        _ ≤ ∑ e ∈ E, |J s e| := abs_planarEnergy_zero_le E (J s) θ
        _ ≤ ∑ e ∈ E, M₁ e := Finset.sum_le_sum (fun e he => hJ_bound s hs e he)
    have hsum : |∑ e ∈ E, J' s e * edgeCos θ e| ≤ ∑ e ∈ E, M₂ e := by
      calc |∑ e ∈ E, J' s e * edgeCos θ e|
          ≤ ∑ e ∈ E, |J' s e * edgeCos θ e| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ e ∈ E, M₂ e := by
            refine Finset.sum_le_sum (fun e he => ?_)
            rw [abs_mul]
            calc |J' s e| * |edgeCos θ e| ≤ M₂ e * 1 :=
                  mul_le_mul (hJ'_bound s hs e he) (abs_edgeCos_le_one θ e)
                    (abs_nonneg _) (hM₂_nonneg e he)
              _ = M₂ e := mul_one _
    refine mul_le_mul ?_ (hφ_bound θ) (abs_nonneg _)
      (mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg hM₂_nonneg))
    exact mul_le_mul hexp hsum (abs_nonneg _) (Real.exp_pos _).le
  have h_diff : ∀ᵐ θ ∂(angleProdMeasure V), ∀ s ∈ Set.Icc a b,
      HasDerivAt (fun y => F y θ) (F' s θ) s := by
    refine Filter.Eventually.of_forall (fun θ s hs => ?_)
    have hE : HasDerivAt (fun y => planarEnergy E (J y) 0 0 θ)
        (∑ e ∈ E, J' s e * edgeCos θ e) s := by
      have hsum : HasDerivAt (fun y => ∑ e ∈ E, J y e * edgeCos θ e)
          (∑ e ∈ E, J' s e * edgeCos θ e) s :=
        HasDerivAt.fun_sum (fun e he => (hJ_deriv s hs e he).mul_const (edgeCos θ e))
      have hE_eq : (fun y => planarEnergy E (J y) 0 0 θ) =
          (fun y => ∑ e ∈ E, J y e * edgeCos θ e) := by
        ext y; simp [planarEnergy]
      rw [hE_eq]
      exact hsum
    exact hE.exp.mul_const (φ θ)
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Icc_mem_nhds ha hb) hF_meas hF_int hF'_cont.aestronglyMeasurable
    h_bound (MeasureTheory.integrable_const B) h_diff).2
  convert key using 1
  have hrew : (∫ θ, F' s₀ θ ∂(angleProdMeasure V)) =
      ∫ θ, ∑ e ∈ E, (Real.exp (planarEnergy E (J s₀) 0 0 θ) * (φ θ * edgeCos θ e)) * J' s₀ e
        ∂(angleProdMeasure V) := by
    congr 1
    ext θ
    dsimp [F']
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun e _ => by ring)
  rw [hrew, MeasureTheory.integral_finsetSum]
  · refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [MeasureTheory.integral_mul_const]
  · intro e _
    refine integrable_angleProd_of_bounded _
      (Real.exp (∑ e' ∈ E, |J s₀ e'|) * Mφ * |J' s₀ e|)
      (((Real.continuous_exp.comp (continuous_planarEnergy_zero E (J s₀))).mul
        (hφ_cont.mul (continuous_edgeCos e))).mul continuous_const)
      (fun θ => ?_)
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hcos_le : |φ θ| * |edgeCos θ e| ≤ Mφ := by
      calc |φ θ| * |edgeCos θ e| ≤ Mφ * 1 :=
            mul_le_mul (hφ_bound θ) (abs_edgeCos_le_one θ e) (abs_nonneg _) hMφ
        _ = Mφ := mul_one _
    exact mul_le_mul
      (Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_planarEnergy_zero_le E (J s₀) θ)))
      hcos_le (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.exp_pos _).le

private lemma hasDerivAt_log_planarZ {V : Type*} [Fintype V]
    (E : Finset (Sym2 V)) (J J' : ℝ → Sym2 V → ℝ)
    (a b s₀ : ℝ) (ha : a < s₀) (hb : s₀ < b)
    (M₁ M₂ : Sym2 V → ℝ)
    (hJ_deriv : ∀ s ∈ Set.Icc a b, ∀ e ∈ E, HasDerivAt (fun y => J y e) (J' s e) s)
    (hJ_bound : ∀ s ∈ Set.Icc a b, ∀ e ∈ E, |J s e| ≤ M₁ e)
    (hJ'_bound : ∀ s ∈ Set.Icc a b, ∀ e ∈ E, |J' s e| ≤ M₂ e) :
    HasDerivAt (fun s => Real.log (planarZ E (J s) 0 0))
      (∑ e ∈ E, planarExpect E (J s₀) 0 0 (fun θ => edgeCos θ e) * J' s₀ e) s₀ := by
  have hZ : HasDerivAt (fun s => planarZ E (J s) 0 0)
      (∑ e ∈ E,
        (∫ θ, Real.exp (planarEnergy E (J s₀) 0 0 θ) * edgeCos θ e
          ∂(angleProdMeasure V)) * J' s₀ e) s₀ := by
    convert hasDerivAt_planar_weightedIntegral E J J' (fun _ => 1) 1 zero_le_one
      continuous_const (fun _ => by norm_num) a b s₀ ha hb M₁ M₂
      hJ_deriv hJ_bound hJ'_bound using 1
    · ext s; simp [planarZ]
    · refine Finset.sum_congr rfl (fun e _ => by simp)
  convert hZ.log (planarZ_pos E (J s₀)).ne' using 1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  simp only [planarExpect, mul_div_right_comm]

private lemma hasDerivAt_planarExpect_edgeCos {V : Type*} [Fintype V]
    (E : Finset (Sym2 V)) (J J' : ℝ → Sym2 V → ℝ) (e₀ : Sym2 V)
    (a b s₀ : ℝ) (ha : a < s₀) (hb : s₀ < b)
    (M₁ M₂ : Sym2 V → ℝ)
    (hJ_deriv : ∀ s ∈ Set.Icc a b, ∀ e ∈ E, HasDerivAt (fun y => J y e) (J' s e) s)
    (hJ_bound : ∀ s ∈ Set.Icc a b, ∀ e ∈ E, |J s e| ≤ M₁ e)
    (hJ'_bound : ∀ s ∈ Set.Icc a b, ∀ e ∈ E, |J' s e| ≤ M₂ e) :
    HasDerivAt (fun s => planarExpect E (J s) 0 0 (fun θ => edgeCos θ e₀))
      (∑ e ∈ E,
        (planarExpect E (J s₀) 0 0 (fun θ => edgeCos θ e₀ * edgeCos θ e) -
          planarExpect E (J s₀) 0 0 (fun θ => edgeCos θ e₀) *
            planarExpect E (J s₀) 0 0 (fun θ => edgeCos θ e)) * J' s₀ e) s₀ := by
  have hN := hasDerivAt_planar_weightedIntegral E J J' (fun θ => edgeCos θ e₀) 1 zero_le_one
    (continuous_edgeCos e₀) (fun θ => abs_edgeCos_le_one θ e₀)
    a b s₀ ha hb M₁ M₂ hJ_deriv hJ_bound hJ'_bound
  have hD : HasDerivAt (fun s => planarZ E (J s) 0 0)
      (∑ e ∈ E,
        (∫ θ, Real.exp (planarEnergy E (J s₀) 0 0 θ) * edgeCos θ e
          ∂(angleProdMeasure V)) * J' s₀ e) s₀ := by
    convert hasDerivAt_planar_weightedIntegral E J J' (fun _ => 1) 1 zero_le_one
      continuous_const (fun _ => by norm_num) a b s₀ ha hb M₁ M₂
      hJ_deriv hJ_bound hJ'_bound using 1
    · ext s; simp [planarZ]
    · refine Finset.sum_congr rfl (fun e _ => by simp)
  have hZ_ne : planarZ E (J s₀) 0 0 ≠ 0 := (planarZ_pos E (J s₀)).ne'
  convert hN.fun_div hD hZ_ne using 1
  · ext s; rfl
  · set Z := planarZ E (J s₀) 0 0
    set N₀ := ∫ θ, Real.exp (planarEnergy E (J s₀) 0 0 θ) * edgeCos θ e₀ ∂(angleProdMeasure V)
    calc ∑ e ∈ E,
            (planarExpect E (J s₀) 0 0 (fun θ => edgeCos θ e₀ * edgeCos θ e) -
              planarExpect E (J s₀) 0 0 (fun θ => edgeCos θ e₀) *
                planarExpect E (J s₀) 0 0 (fun θ => edgeCos θ e)) * J' s₀ e
        = (∑ e ∈ E,
            ((∫ θ, Real.exp (planarEnergy E (J s₀) 0 0 θ) * (edgeCos θ e₀ * edgeCos θ e)
                ∂(angleProdMeasure V)) * J' s₀ e * Z -
              N₀ * ((∫ θ, Real.exp (planarEnergy E (J s₀) 0 0 θ) * edgeCos θ e
                ∂(angleProdMeasure V)) * J' s₀ e))) / Z ^ 2 := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl (fun e _ => ?_)
            simp only [planarExpect]
            change (_ / Z - (N₀ / Z) * (_ / Z)) * J' s₀ e = _ / Z ^ 2
            field_simp [hZ_ne]
      _ = ((∑ e ∈ E,
              (∫ θ, Real.exp (planarEnergy E (J s₀) 0 0 θ) * (edgeCos θ e₀ * edgeCos θ e)
                ∂(angleProdMeasure V)) * J' s₀ e) * Z -
            N₀ * (∑ e ∈ E,
              (∫ θ, Real.exp (planarEnergy E (J s₀) 0 0 θ) * edgeCos θ e
                ∂(angleProdMeasure V)) * J' s₀ e)) / Z ^ 2 := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]

/-! ### Private Helpers: Coordinate Partial & Mixed Partial Formulas on `(0, 1)^V` -/

private lemma update_mem_Ioo {V : Type*} [DecidableEq V]
    {r : V → ℝ} (hr : ∀ x : V, 0 < r x ∧ r x < 1) (j : V) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ x : V, 0 < Function.update r j s x ∧ Function.update r j s x < 1 := by
  intro x
  by_cases hxj : x = j
  · subst hxj
    simpa using hs
  · simpa [Function.update_of_ne hxj] using hr x

private lemma hasDerivAt_isingFactor_coord {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (Ksub : Sym2 V → ℝ) (g g' : ℝ → ℝ)
    (hg : ∀ s : ℝ, 0 < s → s < 1 → HasDerivAt g (g' s) s)
    (r : V → ℝ) (hr : ∀ x : V, 0 < r x ∧ r x < 1) (j : V) :
    HasDerivAt
      (fun s : ℝ =>
        Real.log (isingZ E (fun e => Ksub e *
          edgeValProd (fun x => g (Function.update r j s x)) e) 0))
      (∑ e ∈ E,
        isingExpect E (fun e' => Ksub e' * edgeValProd (fun x => g (r x)) e') 0
          (fun σ => edgeSpin σ e) *
        (Ksub e * edgeProdD1 g g' j r e)) (r j) := by
  have h1 := hasDerivAt_log_isingZ E
    (fun s e => Ksub e * edgeValProd (fun x => g (Function.update r j s x)) e)
    (fun e => Ksub e * edgeProdD1 g g' j r e) (r j) (fun e _ => by
      have hd := hasDerivAt_edgeValProd g g' j r (r j) (hg (r j) (hr j).1 (hr j).2) e
      rw [Function.update_eq_self] at hd
      exact hd.const_mul (Ksub e))
  simpa only [Function.update_eq_self] using h1

private lemma hasDerivAt_isingFactor_mixed {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (Ksub : Sym2 V → ℝ) (g g' : ℝ → ℝ)
    (hg : ∀ s : ℝ, 0 < s → s < 1 → HasDerivAt g (g' s) s)
    (r : V → ℝ) (hr : ∀ x : V, 0 < r x ∧ r x < 1) (i j : V) (hij : i ≠ j) :
    let Jg : (V → ℝ) → Sym2 V → ℝ := fun r' e => Ksub e * edgeValProd (fun x => g (r' x)) e
    HasDerivAt
      (fun s : ℝ =>
        partialDerivAt (fun r' => Real.log (isingZ E (Jg r') 0)) j (Function.update r i s))
      ((∑ e ∈ E, isingExpect E (Jg r) 0 (fun σ => edgeSpin σ e) *
          (Ksub e * edgeProdD2 g' i j r e)) +
        ∑ e₂ ∈ E, ∑ e₁ ∈ E,
          (isingExpect E (Jg r) 0 (fun σ => edgeSpin σ e₂ * edgeSpin σ e₁) -
            isingExpect E (Jg r) 0 (fun σ => edgeSpin σ e₂) *
              isingExpect E (Jg r) 0 (fun σ => edgeSpin σ e₁)) *
          (Ksub e₁ * edgeProdD1 g g' i r e₁) *
          (Ksub e₂ * edgeProdD1 g g' j r e₂)) (r i) := by
  intro Jg
  let G (r' : V → ℝ) : ℝ :=
    ∑ e₂ ∈ E, isingExpect E (Jg r') 0 (fun σ => edgeSpin σ e₂) *
      (Ksub e₂ * edgeProdD1 g g' j r' e₂)
  have hev : (fun s : ℝ => partialDerivAt (fun r' => Real.log (isingZ E (Jg r') 0)) j
      (Function.update r i s)) =ᶠ[nhds (r i)]
      (fun s : ℝ => G (Function.update r i s)) := by
    refine Filter.eventually_of_mem (Ioo_mem_nhds (hr i).1 (hr i).2) (fun s hs => ?_)
    exact (hasDerivAt_isingFactor_coord E Ksub g g' hg
      (Function.update r i s) (update_mem_Ioo hr i hs) j).deriv
  have hG_deriv : HasDerivAt (fun s : ℝ => G (Function.update r i s))
      ((∑ e ∈ E, isingExpect E (Jg r) 0 (fun σ => edgeSpin σ e) *
          (Ksub e * edgeProdD2 g' i j r e)) +
        ∑ e₂ ∈ E, ∑ e₁ ∈ E,
          (isingExpect E (Jg r) 0 (fun σ => edgeSpin σ e₂ * edgeSpin σ e₁) -
            isingExpect E (Jg r) 0 (fun σ => edgeSpin σ e₂) *
              isingExpect E (Jg r) 0 (fun σ => edgeSpin σ e₁)) *
          (Ksub e₁ * edgeProdD1 g g' i r e₁) *
          (Ksub e₂ * edgeProdD1 g g' j r e₂)) (r i) := by
    have hterm : ∀ e₂ ∈ E, HasDerivAt
        (fun s : ℝ =>
          isingExpect E (Jg (Function.update r i s)) 0 (fun σ => edgeSpin σ e₂) *
            (Ksub e₂ * edgeProdD1 g g' j (Function.update r i s) e₂))
        ((∑ e₁ ∈ E,
            (isingExpect E (Jg r) 0 (fun σ => edgeSpin σ e₂ * edgeSpin σ e₁) -
              isingExpect E (Jg r) 0 (fun σ => edgeSpin σ e₂) *
                isingExpect E (Jg r) 0 (fun σ => edgeSpin σ e₁)) *
            (Ksub e₁ * edgeProdD1 g g' i r e₁)) *
          (Ksub e₂ * edgeProdD1 g g' j r e₂) +
          isingExpect E (Jg r) 0 (fun σ => edgeSpin σ e₂) *
            (Ksub e₂ * edgeProdD2 g' i j r e₂)) (r i) := by
      intro e₂ _
      have hexp : HasDerivAt
          (fun s : ℝ => isingExpect E (Jg (Function.update r i s)) 0 (fun σ => edgeSpin σ e₂))
          (∑ e₁ ∈ E,
            (isingExpect E (Jg r) 0 (fun σ => edgeSpin σ e₂ * edgeSpin σ e₁) -
              isingExpect E (Jg r) 0 (fun σ => edgeSpin σ e₂) *
                isingExpect E (Jg r) 0 (fun σ => edgeSpin σ e₁)) *
            (Ksub e₁ * edgeProdD1 g g' i r e₁)) (r i) := by
        have h1 := hasDerivAt_isingExpect E (fun s => Jg (Function.update r i s))
          (fun e₁ => Ksub e₁ * edgeProdD1 g g' i r e₁) (fun σ => edgeSpin σ e₂) (r i)
          (fun e₁ _ => by
            have hd := hasDerivAt_edgeValProd g g' i r (r i) (hg (r i) (hr i).1 (hr i).2) e₁
            rw [Function.update_eq_self] at hd
            exact hd.const_mul (Ksub e₁))
        simpa only [Function.update_eq_self] using h1
      have hd1 : HasDerivAt
          (fun s : ℝ => Ksub e₂ * edgeProdD1 g g' j (Function.update r i s) e₂)
          (Ksub e₂ * edgeProdD2 g' i j r e₂) (r i) := by
        have hd := hasDerivAt_edgeProdD1 g g' i j hij r (r i) (hg (r i) (hr i).1 (hr i).2) e₂
        rw [Function.update_eq_self] at hd
        exact hd.const_mul (Ksub e₂)
      have hmul := hexp.fun_mul hd1
      simpa only [Function.update_eq_self] using hmul
    convert HasDerivAt.fun_sum hterm using 1
    rw [Finset.sum_add_distrib, add_comm]
    congr 1
    refine Finset.sum_congr rfl (fun e₂ _ => ?_)
    rw [Finset.sum_mul]
  exact hG_deriv.congr_of_eventuallyEq hev

private lemma hasDerivAt_planarFactor_J2_coord {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (Ksub : Sym2 V → ℝ)
    (r : V → ℝ) (hr : ∀ x : V, 0 < r x ∧ r x < 1) (j : V) :
    HasDerivAt
      (fun s : ℝ =>
        Real.log (planarZ E (fun e => Ksub e *
          edgeValProd (fun x => qFun (Function.update r j s x)) e) 0 0))
      (∑ e ∈ E,
        planarExpect E (fun e' => Ksub e' * edgeValProd (fun x => qFun (r x)) e') 0 0
          (fun θ => edgeCos θ e) *
        (Ksub e * edgeProdD1 qFun qDeriv j r e)) (r j) := by
  let a := r j / 2
  let b := (r j + 1) / 2
  have ha0 : 0 < a := by dsimp [a]; linarith [(hr j).1]
  have har : a < r j := by dsimp [a]; linarith [(hr j).1]
  have hrb : r j < b := by dsimp [b]; linarith [(hr j).2]
  have hb1 : b < 1 := by dsimp [b]; linarith [(hr j).2]
  have hb_sq : 0 < 1 - b ^ 2 := by nlinarith
  let Mq : ℝ := 1 / Real.sqrt (1 - b ^ 2)
  have hMq : 0 ≤ Mq := div_nonneg zero_le_one (Real.sqrt_nonneg _)
  have h1 := hasDerivAt_log_planarZ E
    (fun s e => Ksub e * edgeValProd (fun x => qFun (Function.update r j s x)) e)
    (fun s e => Ksub e * edgeProdD1 qFun qDeriv j (Function.update r j s) e)
    a b (r j) har hrb
    (fun e => |Ksub e|)
    (fun e => |Ksub e| * (2 * (1 * Mq)))
    (fun s hs e _ => by
      have hs0 : 0 < s := lt_of_lt_of_le ha0 hs.1
      have hs1 : s < 1 := lt_of_le_of_lt hs.2 hb1
      exact (hasDerivAt_edgeValProd qFun qDeriv j r s (hasDerivAt_qFun s hs0 hs1) e).const_mul
        (Ksub e))
    (fun s hs e _ => by
      have hs0 : 0 < s := lt_of_lt_of_le ha0 hs.1
      have hs1 : s < 1 := lt_of_le_of_lt hs.2 hb1
      have hr' := update_mem_Ioo hr j ⟨hs0, hs1⟩
      rw [abs_mul]
      calc |Ksub e| * |edgeValProd (fun x => qFun (Function.update r j s x)) e|
          ≤ |Ksub e| * (1 * 1) := mul_le_mul_of_nonneg_left
              (edgeValProd_abs_le _ 1 zero_le_one
                (fun x => qFun_abs_le_one _ (hr' x).1 (hr' x).2) e) (abs_nonneg _)
        _ = |Ksub e| := by ring)
    (fun s hs e _ => by
      have hs0 : 0 < s := lt_of_lt_of_le ha0 hs.1
      have hs1 : s < 1 := lt_of_le_of_lt hs.2 hb1
      have hr' := update_mem_Ioo hr j ⟨hs0, hs1⟩
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine edgeProdD1_abs_le qFun qDeriv j (Function.update r j s) 1 Mq zero_le_one hMq
        (fun x => qFun_abs_le_one _ (hr' x).1 (hr' x).2) ?_ e
      simpa only [Function.update_self] using qDeriv_abs_le_on_Icc ha0 hb1 hs)
  simpa only [Function.update_eq_self] using h1

private lemma hasDerivAt_planarFactor_J2_mixed {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (Ksub : Sym2 V → ℝ)
    (r : V → ℝ) (hr : ∀ x : V, 0 < r x ∧ r x < 1) (i j : V) (hij : i ≠ j) :
    let J₂ : (V → ℝ) → Sym2 V → ℝ := fun r' e => Ksub e * edgeValProd (fun x => qFun (r' x)) e
    HasDerivAt
      (fun s : ℝ =>
        partialDerivAt (fun r' => Real.log (planarZ E (J₂ r') 0 0)) j (Function.update r i s))
      ((∑ e ∈ E, planarExpect E (J₂ r) 0 0 (fun θ => edgeCos θ e) *
          (Ksub e * edgeProdD2 qDeriv i j r e)) +
        ∑ e₂ ∈ E, ∑ e₁ ∈ E,
          (planarExpect E (J₂ r) 0 0 (fun θ => edgeCos θ e₂ * edgeCos θ e₁) -
            planarExpect E (J₂ r) 0 0 (fun θ => edgeCos θ e₂) *
              planarExpect E (J₂ r) 0 0 (fun θ => edgeCos θ e₁)) *
          (Ksub e₁ * edgeProdD1 qFun qDeriv i r e₁) *
          (Ksub e₂ * edgeProdD1 qFun qDeriv j r e₂)) (r i) := by
  intro J₂
  let G (r' : V → ℝ) : ℝ :=
    ∑ e₂ ∈ E, planarExpect E (J₂ r') 0 0 (fun θ => edgeCos θ e₂) *
      (Ksub e₂ * edgeProdD1 qFun qDeriv j r' e₂)
  have hev : (fun s : ℝ => partialDerivAt (fun r' => Real.log (planarZ E (J₂ r') 0 0)) j
      (Function.update r i s)) =ᶠ[nhds (r i)]
      (fun s : ℝ => G (Function.update r i s)) := by
    refine Filter.eventually_of_mem (Ioo_mem_nhds (hr i).1 (hr i).2) (fun s hs => ?_)
    exact (hasDerivAt_planarFactor_J2_coord E Ksub
      (Function.update r i s) (update_mem_Ioo hr i hs) j).deriv
  let a := r i / 2
  let b := (r i + 1) / 2
  have ha0 : 0 < a := by dsimp [a]; linarith [(hr i).1]
  have har : a < r i := by dsimp [a]; linarith [(hr i).1]
  have hrb : r i < b := by dsimp [b]; linarith [(hr i).2]
  have hb1 : b < 1 := by dsimp [b]; linarith [(hr i).2]
  let Mq : ℝ := 1 / Real.sqrt (1 - b ^ 2)
  have hMq : 0 ≤ Mq := div_nonneg zero_le_one (Real.sqrt_nonneg _)
  have hG_deriv : HasDerivAt (fun s : ℝ => G (Function.update r i s))
      ((∑ e ∈ E, planarExpect E (J₂ r) 0 0 (fun θ => edgeCos θ e) *
          (Ksub e * edgeProdD2 qDeriv i j r e)) +
        ∑ e₂ ∈ E, ∑ e₁ ∈ E,
          (planarExpect E (J₂ r) 0 0 (fun θ => edgeCos θ e₂ * edgeCos θ e₁) -
            planarExpect E (J₂ r) 0 0 (fun θ => edgeCos θ e₂) *
              planarExpect E (J₂ r) 0 0 (fun θ => edgeCos θ e₁)) *
          (Ksub e₁ * edgeProdD1 qFun qDeriv i r e₁) *
          (Ksub e₂ * edgeProdD1 qFun qDeriv j r e₂)) (r i) := by
    have hterm : ∀ e₂ ∈ E, HasDerivAt
        (fun s : ℝ =>
          planarExpect E (J₂ (Function.update r i s)) 0 0 (fun θ => edgeCos θ e₂) *
            (Ksub e₂ * edgeProdD1 qFun qDeriv j (Function.update r i s) e₂))
        ((∑ e₁ ∈ E,
            (planarExpect E (J₂ r) 0 0 (fun θ => edgeCos θ e₂ * edgeCos θ e₁) -
              planarExpect E (J₂ r) 0 0 (fun θ => edgeCos θ e₂) *
                planarExpect E (J₂ r) 0 0 (fun θ => edgeCos θ e₁)) *
            (Ksub e₁ * edgeProdD1 qFun qDeriv i r e₁)) *
          (Ksub e₂ * edgeProdD1 qFun qDeriv j r e₂) +
          planarExpect E (J₂ r) 0 0 (fun θ => edgeCos θ e₂) *
            (Ksub e₂ * edgeProdD2 qDeriv i j r e₂)) (r i) := by
      intro e₂ _
      have hexp : HasDerivAt
          (fun s : ℝ => planarExpect E (J₂ (Function.update r i s)) 0 0 (fun θ => edgeCos θ e₂))
          (∑ e₁ ∈ E,
            (planarExpect E (J₂ r) 0 0 (fun θ => edgeCos θ e₂ * edgeCos θ e₁) -
              planarExpect E (J₂ r) 0 0 (fun θ => edgeCos θ e₂) *
                planarExpect E (J₂ r) 0 0 (fun θ => edgeCos θ e₁)) *
            (Ksub e₁ * edgeProdD1 qFun qDeriv i r e₁)) (r i) := by
        have h1 := hasDerivAt_planarExpect_edgeCos E
          (fun s => J₂ (Function.update r i s))
          (fun s e₁ => Ksub e₁ * edgeProdD1 qFun qDeriv i (Function.update r i s) e₁)
          e₂ a b (r i) har hrb
          (fun e₁ => |Ksub e₁|)
          (fun e₁ => |Ksub e₁| * (2 * (1 * Mq)))
          (fun s hs e₁ _ => by
            have hs0 : 0 < s := lt_of_lt_of_le ha0 hs.1
            have hs1 : s < 1 := lt_of_le_of_lt hs.2 hb1
            exact (hasDerivAt_edgeValProd qFun qDeriv i r s
              (hasDerivAt_qFun s hs0 hs1) e₁).const_mul (Ksub e₁))
          (fun s hs e₁ _ => by
            have hs0 : 0 < s := lt_of_lt_of_le ha0 hs.1
            have hs1 : s < 1 := lt_of_le_of_lt hs.2 hb1
            have hr' := update_mem_Ioo hr i ⟨hs0, hs1⟩
            rw [abs_mul]
            calc |Ksub e₁| * |edgeValProd (fun x => qFun (Function.update r i s x)) e₁|
                ≤ |Ksub e₁| * (1 * 1) := mul_le_mul_of_nonneg_left
                    (edgeValProd_abs_le _ 1 zero_le_one
                      (fun x => qFun_abs_le_one _ (hr' x).1 (hr' x).2) e₁) (abs_nonneg _)
              _ = |Ksub e₁| := by ring)
          (fun s hs e₁ _ => by
            have hs0 : 0 < s := lt_of_lt_of_le ha0 hs.1
            have hs1 : s < 1 := lt_of_le_of_lt hs.2 hb1
            have hr' := update_mem_Ioo hr i ⟨hs0, hs1⟩
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            refine edgeProdD1_abs_le qFun qDeriv i (Function.update r i s) 1 Mq zero_le_one hMq
              (fun x => qFun_abs_le_one _ (hr' x).1 (hr' x).2) ?_ e₁
            simpa only [Function.update_self] using qDeriv_abs_le_on_Icc ha0 hb1 hs)
        simpa only [Function.update_eq_self] using h1
      have hd1 : HasDerivAt
          (fun s : ℝ => Ksub e₂ * edgeProdD1 qFun qDeriv j (Function.update r i s) e₂)
          (Ksub e₂ * edgeProdD2 qDeriv i j r e₂) (r i) := by
        have hd := hasDerivAt_edgeProdD1 qFun qDeriv i j hij r (r i)
          (hasDerivAt_qFun (r i) (hr i).1 (hr i).2) e₂
        rw [Function.update_eq_self] at hd
        exact hd.const_mul (Ksub e₂)
      have hmul := hexp.fun_mul hd1
      simpa only [Function.update_eq_self] using hmul
    convert HasDerivAt.fun_sum hterm using 1
    rw [Finset.sum_add_distrib, add_comm]
    congr 1
    refine Finset.sum_congr rfl (fun e₂ _ => ?_)
    rw [Finset.sum_mul]
  exact hG_deriv.congr_of_eventuallyEq hev

private lemma hasDerivAt_mixedPartial_add {V : Type*} [DecidableEq V]
    (F₁ F₂ : (V → ℝ) → ℝ)
    (h1_coord : ∀ r' : V → ℝ, (∀ x, 0 < r' x ∧ r' x < 1) → ∀ k : V,
      DifferentiableAt ℝ (fun s => F₁ (Function.update r' k s)) (r' k))
    (h2_coord : ∀ r' : V → ℝ, (∀ x, 0 < r' x ∧ r' x < 1) → ∀ k : V,
      DifferentiableAt ℝ (fun s => F₂ (Function.update r' k s)) (r' k))
    (r : V → ℝ) (hr : ∀ x : V, 0 < r x ∧ r x < 1) (i j : V)
    (h1_mix : DifferentiableAt ℝ (fun s => partialDerivAt F₁ j (Function.update r i s)) (r i))
    (h2_mix : DifferentiableAt ℝ (fun s => partialDerivAt F₂ j (Function.update r i s)) (r i)) :
    HasDerivAt
      (fun s => partialDerivAt (fun r' => F₁ r' + F₂ r') j (Function.update r i s))
      (mixedPartialDerivAt F₁ i j r + mixedPartialDerivAt F₂ i j r) (r i) := by
  have hev : (fun s => partialDerivAt (fun r' => F₁ r' + F₂ r') j (Function.update r i s))
      =ᶠ[nhds (r i)]
      (fun s => partialDerivAt F₁ j (Function.update r i s) +
        partialDerivAt F₂ j (Function.update r i s)) := by
    refine Filter.eventually_of_mem (Ioo_mem_nhds (hr i).1 (hr i).2) (fun s hs => ?_)
    have hr' := update_mem_Ioo hr i hs
    exact (((h1_coord _ hr' j).hasDerivAt).fun_add ((h2_coord _ hr' j).hasDerivAt)).deriv
  exact (h1_mix.hasDerivAt.fun_add h2_mix.hasDerivAt).congr_of_eventuallyEq hev

private lemma mixedPartial_ising_J1_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (Ksub : Sym2 V → ℝ) (hK : ∀ e, 0 ≤ Ksub e)
    (r : V → ℝ) (hr : ∀ x : V, 0 < r x ∧ r x < 1) (i j : V) (hij : i ≠ j) :
    0 ≤ mixedPartialDerivAt
          (fun r' : V → ℝ => Real.log (isingZ E (fun e => Ksub e * edgeValProd r' e) 0))
          i j r := by
  have hd := hasDerivAt_isingFactor_mixed E Ksub id (fun _ => (1 : ℝ))
    (fun s _ _ => hasDerivAt_id s) r hr i j hij
  have hEq : mixedPartialDerivAt
      (fun r' : V → ℝ => Real.log (isingZ E (fun e => Ksub e * edgeValProd r' e) 0)) i j r =
      _ := hd.deriv
  rw [hEq]
  have hJ_nonneg : ∀ e ∈ E, 0 ≤ Ksub e * edgeValProd (fun x => id (r x)) e := fun e _ =>
    mul_nonneg (hK e) (edgeValProd_nonneg r (fun x => (hr x).1.le) e)
  refine add_nonneg (Finset.sum_nonneg (fun e he => ?_))
    (Finset.sum_nonneg (fun e₂ he₂ => Finset.sum_nonneg (fun e₁ he₁ => ?_)))
  · exact mul_nonneg (ising_edgeSpin_mean_nonneg E _ hJ_nonneg e)
      (mul_nonneg (hK e) (edgeProdD2_nonneg (fun _ => (1 : ℝ)) i j r (by norm_num) e))
  · refine mul_nonneg (mul_nonneg (ising_edgeSpin_cov_nonneg E _ hJ_nonneg e₂ e₁) ?_) ?_
    · exact mul_nonneg (hK e₁)
        (edgeProdD1_nonneg id (fun _ => (1 : ℝ)) i r (fun x => (hr x).1.le) zero_le_one e₁)
    · exact mul_nonneg (hK e₂)
        (edgeProdD1_nonneg id (fun _ => (1 : ℝ)) j r (fun x => (hr x).1.le) zero_le_one e₂)

private lemma mixedPartial_ising_J2_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (Ksub : Sym2 V → ℝ) (hK : ∀ e, 0 ≤ Ksub e)
    (r : V → ℝ) (hr : ∀ x : V, 0 < r x ∧ r x < 1) (i j : V) (hij : i ≠ j) :
    0 ≤ mixedPartialDerivAt
          (fun r' : V → ℝ => Real.log (isingZ E
            (fun e => Ksub e * edgeValProd (fun x => qFun (r' x)) e) 0))
          i j r := by
  have hd := hasDerivAt_isingFactor_mixed E Ksub qFun qDeriv
    hasDerivAt_qFun r hr i j hij
  dsimp only at hd
  change 0 ≤ deriv _ (r i)
  rw [hd.deriv]
  have hJ_nonneg : ∀ e ∈ E, 0 ≤ Ksub e * edgeValProd (fun x => qFun (r x)) e := fun e _ =>
    mul_nonneg (hK e) (edgeValProd_nonneg _ (fun _ => Real.sqrt_nonneg _) e)
  refine add_nonneg (Finset.sum_nonneg (fun e _ => ?_))
    (Finset.sum_nonneg (fun e₂ _ => Finset.sum_nonneg (fun e₁ _ => ?_)))
  · refine mul_nonneg (ising_edgeSpin_mean_nonneg E _ hJ_nonneg e) (mul_nonneg (hK e) ?_)
    exact edgeProdD2_nonneg qDeriv i j r
      (mul_nonneg_of_nonpos_of_nonpos (qDeriv_nonpos _ (hr j).1) (qDeriv_nonpos _ (hr i).1)) e
  · rw [mul_assoc]
    refine mul_nonneg (ising_edgeSpin_cov_nonneg E _ hJ_nonneg e₂ e₁) ?_
    refine mul_nonneg_of_nonpos_of_nonpos ?_ ?_
    · exact mul_nonpos_of_nonneg_of_nonpos (hK e₁)
        (edgeProdD1_nonpos qFun qDeriv i r (fun _ => Real.sqrt_nonneg _)
          (qDeriv_nonpos _ (hr i).1) e₁)
    · exact mul_nonpos_of_nonneg_of_nonpos (hK e₂)
        (edgeProdD1_nonpos qFun qDeriv j r (fun _ => Real.sqrt_nonneg _)
          (qDeriv_nonpos _ (hr j).1) e₂)

private lemma mixedPartial_planar_J2_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (Ksub : Sym2 V → ℝ) (hK : ∀ e, 0 ≤ Ksub e)
    (r : V → ℝ) (hr : ∀ x : V, 0 < r x ∧ r x < 1) (i j : V) (hij : i ≠ j) :
    0 ≤ mixedPartialDerivAt
          (fun r' : V → ℝ => Real.log (planarZ E
            (fun e => Ksub e * edgeValProd (fun x => qFun (r' x)) e) 0 0))
          i j r := by
  have hd := hasDerivAt_planarFactor_J2_mixed E Ksub r hr i j hij
  dsimp only at hd
  change 0 ≤ deriv _ (r i)
  rw [hd.deriv]
  have hJ_nonneg : ∀ e ∈ E, 0 ≤ Ksub e * edgeValProd (fun x => qFun (r x)) e := fun e _ =>
    mul_nonneg (hK e) (edgeValProd_nonneg _ (fun _ => Real.sqrt_nonneg _) e)
  refine add_nonneg (Finset.sum_nonneg (fun e _ => ?_))
    (Finset.sum_nonneg (fun e₂ _ => Finset.sum_nonneg (fun e₁ _ => ?_)))
  · refine mul_nonneg (planar_edgeCos_mean_nonneg E _ hJ_nonneg e) (mul_nonneg (hK e) ?_)
    exact edgeProdD2_nonneg qDeriv i j r
      (mul_nonneg_of_nonpos_of_nonpos (qDeriv_nonpos _ (hr j).1) (qDeriv_nonpos _ (hr i).1)) e
  · rw [mul_assoc]
    have hcov := sub_nonneg.mpr (planar_cos_cov_nonneg E _ 0 hJ_nonneg (fun _ => le_rfl) e₂ e₁)
    refine mul_nonneg hcov ?_
    refine mul_nonneg_of_nonpos_of_nonpos ?_ ?_
    · exact mul_nonpos_of_nonneg_of_nonpos (hK e₁)
        (edgeProdD1_nonpos qFun qDeriv i r (fun _ => Real.sqrt_nonneg _)
          (qDeriv_nonpos _ (hr i).1) e₁)
    · exact mul_nonpos_of_nonneg_of_nonpos (hK e₂)
        (edgeProdD1_nonpos qFun qDeriv j r (fun _ => Real.sqrt_nonneg _)
          (qDeriv_nonpos _ (hr j).1) e₂)

private lemma differentiableAt_ampFreeLogZ_coord {d : ℕ} (n : ℕ)
    (Λ : Finset (Site d)) (K : Sym2 (Site d) → ℝ)
    (r : Λ → ℝ) (hr : ∀ x : Λ, 0 < r x ∧ r x < 1) (j : Λ) :
    DifferentiableAt ℝ (fun s => ampFreeLogZ n Λ K (Function.update r j s)) (r j) := by
  let E := internalEdgesSub Λ
  let Ksub : Sym2 Λ → ℝ := fun e => K (Sym2.map Subtype.val e)
  have h1 := (hasDerivAt_isingFactor_coord E Ksub id (fun _ => (1 : ℝ))
    (fun s _ _ => hasDerivAt_id s) r hr j).differentiableAt
  by_cases hn2 : n = 2
  · have h2 := (hasDerivAt_isingFactor_coord E Ksub qFun qDeriv
      hasDerivAt_qFun r hr j).differentiableAt
    have heq : (fun s => ampFreeLogZ n Λ K (Function.update r j s)) =
        (fun s =>
          Real.log (isingZ E (fun e => Ksub e * edgeValProd (Function.update r j s) e) 0) +
            Real.log (isingZ E (fun e => Ksub e *
              edgeValProd (fun x => qFun (Function.update r j s x)) e) 0)) := by
      ext s
      simp [ampFreeLogZ, hn2, E, Ksub, qFun]
    rw [heq]
    exact (h1.hasDerivAt.fun_add h2.hasDerivAt).differentiableAt
  · have h2 := (hasDerivAt_planarFactor_J2_coord E Ksub r hr j).differentiableAt
    have heq : (fun s => ampFreeLogZ n Λ K (Function.update r j s)) =
        (fun s =>
          Real.log (isingZ E (fun e => Ksub e * edgeValProd (Function.update r j s) e) 0) +
            Real.log (planarZ E (fun e => Ksub e *
              edgeValProd (fun x => qFun (Function.update r j s x)) e) 0 0)) := by
      ext s
      simp [ampFreeLogZ, hn2, E, Ksub, qFun]
    rw [heq]
    exact (h1.hasDerivAt.fun_add h2.hasDerivAt).differentiableAt

private lemma hasDerivAt_ampFreeLogZ_split {d : ℕ} (n : ℕ)
    (Λ : Finset (Site d)) (K : Sym2 (Site d) → ℝ)
    (r : Λ → ℝ) (hr : ∀ x : Λ, 0 < r x ∧ r x < 1) (i j : Λ) (hij : i ≠ j) :
    let E := internalEdgesSub Λ
    let Ksub : Sym2 Λ → ℝ := fun e => K (Sym2.map Subtype.val e)
    let F₁ : (Λ → ℝ) → ℝ :=
      fun r' => Real.log (isingZ E (fun e => Ksub e * edgeValProd r' e) 0)
    let F₂ : (Λ → ℝ) → ℝ :=
      if n = 2 then
        fun r' => Real.log (isingZ E
          (fun e => Ksub e * edgeValProd (fun x => qFun (r' x)) e) 0)
      else
        fun r' => Real.log (planarZ E
          (fun e => Ksub e * edgeValProd (fun x => qFun (r' x)) e) 0 0)
    HasDerivAt
      (fun s => partialDerivAt (ampFreeLogZ n Λ K) j (Function.update r i s))
      (mixedPartialDerivAt F₁ i j r + mixedPartialDerivAt F₂ i j r) (r i) := by
  intro E Ksub F₁ F₂
  have hamp : ampFreeLogZ n Λ K = fun r' => F₁ r' + F₂ r' := by
    ext r'
    by_cases hn2 : n = 2 <;> simp [ampFreeLogZ, F₁, F₂, E, Ksub, qFun, hn2]
  rw [hamp]
  refine hasDerivAt_mixedPartial_add F₁ F₂
    (fun r' hr' k => (hasDerivAt_isingFactor_coord E Ksub id (fun _ => (1 : ℝ))
      (fun s _ _ => hasDerivAt_id s) r' hr' k).differentiableAt)
    (fun r' hr' k => ?_) r hr i j
    (hasDerivAt_isingFactor_mixed E Ksub id (fun _ => (1 : ℝ))
      (fun s _ _ => hasDerivAt_id s) r hr i j hij).differentiableAt
    ?_
  · by_cases hn2 : n = 2
    · simp only [F₂, hn2, ↓reduceIte]
      exact (hasDerivAt_isingFactor_coord E Ksub qFun qDeriv
        hasDerivAt_qFun r' hr' k).differentiableAt
    · simp only [F₂, hn2, ↓reduceIte]
      exact (hasDerivAt_planarFactor_J2_coord E Ksub r' hr' k).differentiableAt
  · by_cases hn2 : n = 2
    · simp only [F₂, hn2, ↓reduceIte]
      exact (hasDerivAt_isingFactor_mixed E Ksub qFun qDeriv
        hasDerivAt_qFun r hr i j hij).differentiableAt
    · simp only [F₂, hn2, ↓reduceIte]
      exact (hasDerivAt_planarFactor_J2_mixed E Ksub r hr i j hij).differentiableAt

/-- **Lemma 3.3 (Part 1 — Nonnegativity of mixed derivatives)**:
For `n ∈ {2, 3}`, nonnegative couplings `K ≥ 0`, and any `r : Λ → ℝ` in `(0, 1)^Λ`, every
off-diagonal mixed partial derivative `∂_i ∂_j H_Λ(K, n, r)` (`i ≠ j`) is nonnegative. -/
theorem strictInteraction_mixedDeriv_nonneg {d : ℕ} (n : ℕ) (hn : n = 2 ∨ n = 3)
    (Λ : Finset (Site d)) (K : Sym2 (Site d) → ℝ) (hK : ∀ e, 0 ≤ K e)
    (r : Λ → ℝ) (hr : ∀ x : Λ, 0 < r x ∧ r x < 1)
    (i j : Λ) (hij : i ≠ j) :
    0 ≤ mixedPartialDerivAt (ampFreeLogZ n Λ K) i j r := by
  let E := internalEdgesSub Λ
  let Ksub : Sym2 Λ → ℝ := fun e => K (Sym2.map Subtype.val e)
  have hKsub : ∀ e, 0 ≤ Ksub e := fun e => hK _
  have hsplit := (hasDerivAt_ampFreeLogZ_split n Λ K r hr i j hij).deriv
  change 0 ≤ deriv (fun s => partialDerivAt (ampFreeLogZ n Λ K) j (Function.update r i s)) (r i)
  rw [hsplit]
  refine add_nonneg (mixedPartial_ising_J1_nonneg E Ksub hKsub r hr i j hij) ?_
  rcases hn with rfl | rfl
  · simp only [↓reduceIte]
    exact mixedPartial_ising_J2_nonneg E Ksub hKsub r hr i j hij
  · have h32 : (3 : ℕ) ≠ 2 := by decide
    simp only [h32, ↓reduceIte]
    exact mixedPartial_planar_J2_nonneg E Ksub hKsub r hr i j hij

/-! ### Private Helpers: Lattice Step Relation, Degree Bound, and Disjoint Cycle Paths -/

private def StepNeighbor {d : ℕ} (x y : Site d) : Prop :=
  ∃ c : Fin d, y = x + unitStep c ∨ y = x - unitStep c

private lemma StepNeighbor.symm {d : ℕ} {x y : Site d} (h : StepNeighbor x y) :
    StepNeighbor y x := by
  rcases h with ⟨c, rfl | rfl⟩
  · exact ⟨c, Or.inr (add_sub_cancel_right x (unitStep c)).symm⟩
  · exact ⟨c, Or.inl (sub_add_cancel x (unitStep c)).symm⟩

private lemma StepNeighbor.ne {d : ℕ} {x y : Site d} (h : StepNeighbor x y) : x ≠ y := by
  rcases h with ⟨c, rfl | rfl⟩ <;> intro hxy
  · have hc := congr_fun hxy c
    simp [unitStep] at hc
  · have hc := congr_fun hxy c
    simp [unitStep] at hc
    omega

private lemma StepNeighbor.add_left {d : ℕ} (i : Site d) {x y : Site d} (h : StepNeighbor x y) :
    StepNeighbor (i + x) (i + y) := by
  rcases h with ⟨c, rfl | rfl⟩
  · exact ⟨c, Or.inl (by abel)⟩
  · exact ⟨c, Or.inr (by abel)⟩

private lemma mem_nnNeighbors_iff_stepNeighbor {d : ℕ} (x y : Site d) :
    y ∈ nnNeighbors x ↔ StepNeighbor x y := by
  simp only [nnNeighbors, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton, StepNeighbor]

private lemma StepNeighbor.mem_internalEdges {d : ℕ} {S : Finset (Site d)} {x y : Site d}
    (hx : x ∈ S) (hy : y ∈ S) (h : StepNeighbor x y) :
    s(x, y) ∈ internalEdges S := by
  simp only [internalEdges, Finset.mem_filter, touchingEdges, Finset.mem_biUnion,
    Finset.mem_image]
  refine ⟨⟨x, hx, y, (mem_nnNeighbors_iff_stepNeighbor x y).mpr h, rfl⟩, ?_⟩
  intro v hv
  rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption

private lemma StepNeighbor.mem_internalEdgesSub {d : ℕ} {Λ : Finset (Site d)} (x y : Λ)
    (h : StepNeighbor x.1 y.1) :
    s(x, y) ∈ internalEdgesSub Λ := by
  simp only [internalEdgesSub, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_attach, true_and, Prod.exists]
  exact ⟨x, y, StepNeighbor.mem_internalEdges x.2 y.2 h, rfl⟩

private lemma card_incident_internalEdgesSub_le {d : ℕ} (Λ : Finset (Site d)) (w : Λ) :
    ((internalEdgesSub Λ).filter (fun g => w ∈ g)).card ≤ 2 * d := by
  let T : Finset (Sym2 (Site d)) := (nnNeighbors w.1).image (fun y => s(w.1, y))
  have hmaps : Set.MapsTo (Sym2.map Subtype.val)
      (((internalEdgesSub Λ).filter (fun g => w ∈ g)) : Set (Sym2 Λ)) (T : Set (Sym2 (Site d))) := by
    intro g hg
    simp only [Finset.mem_coe, Finset.mem_filter] at hg
    rcases hg with ⟨hgE, hwg⟩
    simp only [internalEdgesSub, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Finset.mem_attach, true_and, Prod.exists] at hgE
    rcases hgE with ⟨a, b, hab, rfl⟩
    simp only [internalEdges, Finset.mem_filter, touchingEdges, Finset.mem_biUnion,
      Finset.mem_image] at hab
    rcases hab.1 with ⟨x, _, y, hxy, heq⟩
    have hstep_xy : StepNeighbor x y := (mem_nnNeighbors_iff_stepNeighbor x y).mp hxy
    have hstep_ab : StepNeighbor a.1 b.1 := by
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hstep_xy
      · exact hstep_xy.symm
    simp only [T, Finset.mem_coe, Finset.mem_image]
    rcases Sym2.mem_iff.mp hwg with rfl | rfl
    · refine ⟨b.1, (mem_nnNeighbors_iff_stepNeighbor w.1 b.1).mpr hstep_ab, ?_⟩
      simp
    · refine ⟨a.1, (mem_nnNeighbors_iff_stepNeighbor w.1 a.1).mpr hstep_ab.symm, ?_⟩
      simp [Sym2.eq_swap]
  have hinj : (((internalEdgesSub Λ).filter (fun g => w ∈ g)) : Set (Sym2 Λ)).InjOn
      (Sym2.map Subtype.val) :=
    (Sym2.map.injective Subtype.val_injective).injOn
  calc ((internalEdgesSub Λ).filter (fun g => w ∈ g)).card
      ≤ T.card := Finset.card_le_card_of_injOn (Sym2.map Subtype.val) hmaps hinj
    _ ≤ (nnNeighbors w.1).card := Finset.card_image_le
    _ ≤ ∑ i : Fin d, ({w.1 + unitStep i, w.1 - unitStep i} : Finset (Site d)).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin d, 2 := Finset.sum_le_sum (fun _ _ => Finset.card_le_two)
    _ = 2 * d := by simp [mul_comm]

private def intSteps : ℕ → ℤ → ℤ → List ℤ
  | 0, a, _ => [a]
  | m + 1, a, step => a :: intSteps m (a + step) step

private lemma intSteps_ne_nil (m : ℕ) (a step : ℤ) : intSteps m a step ≠ [] := by
  cases m <;> simp [intSteps]

private lemma intSteps_head (m : ℕ) (a step : ℤ) :
    (intSteps m a step).head (intSteps_ne_nil m a step) = a := by
  cases m <;> rfl

private lemma intSteps_getLast (m : ℕ) (a step : ℤ) :
    (intSteps m a step).getLast (intSteps_ne_nil m a step) = a + (m : ℤ) * step := by
  induction m generalizing a with
  | zero => simp [intSteps]
  | succ m ih =>
    have hne := intSteps_ne_nil m (a + step) step
    change (a :: intSteps m (a + step) step).getLast _ = _
    rw [List.getLast_cons hne, ih (a + step)]
    push_cast
    ring

private lemma intSteps_bounds_pos (m : ℕ) (a : ℤ) {t : ℤ} (ht : t ∈ intSteps m a 1) :
    a ≤ t ∧ t ≤ a + (m : ℤ) := by
  induction m generalizing a with
  | zero =>
    simp only [intSteps, List.mem_singleton] at ht
    subst ht
    omega
  | succ m ih =>
    simp only [intSteps, List.mem_cons] at ht
    rcases ht with rfl | ht
    · omega
    · have h := ih (a + 1) ht
      omega

private lemma intSteps_bounds_neg (m : ℕ) (a : ℤ) {t : ℤ} (ht : t ∈ intSteps m a (-1)) :
    a - (m : ℤ) ≤ t ∧ t ≤ a := by
  induction m generalizing a with
  | zero =>
    simp only [intSteps, List.mem_singleton] at ht
    subst ht
    omega
  | succ m ih =>
    simp only [intSteps, List.mem_cons] at ht
    rcases ht with rfl | ht
    · omega
    · have h := ih (a + -1) ht
      omega

private lemma intSteps_nodup_pos (m : ℕ) (a : ℤ) : (intSteps m a 1).Nodup := by
  induction m generalizing a with
  | zero => exact List.nodup_singleton a
  | succ m ih =>
    simp only [intSteps, List.nodup_cons]
    refine ⟨fun h => ?_, ih (a + 1)⟩
    have hb := (intSteps_bounds_pos m (a + 1) h).1
    omega

private lemma intSteps_nodup_neg (m : ℕ) (a : ℤ) : (intSteps m a (-1)).Nodup := by
  induction m generalizing a with
  | zero => exact List.nodup_singleton a
  | succ m ih =>
    simp only [intSteps, List.nodup_cons]
    refine ⟨fun h => ?_, ih (a + -1)⟩
    have hb := (intSteps_bounds_neg m (a + -1) h).2
    omega

private lemma intSteps_isChain (m : ℕ) (a step : ℤ) :
    List.IsChain (fun t₁ t₂ => t₂ = t₁ + step) (intSteps m a step) := by
  induction m generalizing a with
  | zero => exact List.isChain_singleton a
  | succ m ih =>
    simp only [intSteps]
    refine List.IsChain.cons_of_ne_nil (intSteps_ne_nil m (a + step) step) (ih (a + step)) ?_
    rw [intSteps_head]

private def intPath (a b : ℤ) : List ℤ :=
  if a ≤ b then intSteps (b - a).toNat a 1
  else intSteps (a - b).toNat a (-1)

private lemma intPath_ne_nil (a b : ℤ) : intPath a b ≠ [] := by
  unfold intPath
  split_ifs <;> apply intSteps_ne_nil

private lemma intPath_head (a b : ℤ) : (intPath a b).head (intPath_ne_nil a b) = a := by
  unfold intPath
  split_ifs <;> apply intSteps_head

private lemma intPath_getLast (a b : ℤ) : (intPath a b).getLast (intPath_ne_nil a b) = b := by
  unfold intPath
  split_ifs with hab
  · rw [intSteps_getLast]
    omega
  · rw [intSteps_getLast]
    omega

private lemma intPath_nodup (a b : ℤ) : (intPath a b).Nodup := by
  unfold intPath
  split_ifs
  · exact intSteps_nodup_pos _ _
  · exact intSteps_nodup_neg _ _

private lemma intPath_bounds (a b : ℤ) {t : ℤ} (ht : t ∈ intPath a b) :
    min a b ≤ t ∧ t ≤ max a b := by
  unfold intPath at ht
  split_ifs at ht with hab
  · have h := intSteps_bounds_pos _ _ ht
    omega
  · have h := intSteps_bounds_neg _ _ ht
    omega

private lemma intPath_isChain (a b : ℤ) :
    List.IsChain (fun t₁ t₂ => t₂ = t₁ + 1 ∨ t₂ = t₁ - 1) (intPath a b) := by
  unfold intPath
  split_ifs
  · exact (intSteps_isChain _ a 1).imp (fun _ _ h => Or.inl h)
  · exact (intSteps_isChain _ a (-1)).imp (fun _ _ h => Or.inr (by omega))

private def coordSeg {d : ℕ} (cur : Site d) (c : Fin d) (b : ℤ) : List (Site d) :=
  (intPath (cur c) b).map (fun t => Function.update cur c t)

private lemma list_head_map {α β : Type*} (f : α → β) (l : List α) (hl : l ≠ []) :
    (l.map f).head (List.map_eq_nil_iff.not.mpr hl) = f (l.head hl) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons _ _ => rfl

private lemma list_getLast_map {α β : Type*} (f : α → β) (l : List α) (hl : l ≠ []) :
    (l.map f).getLast (List.map_eq_nil_iff.not.mpr hl) = f (l.getLast hl) := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a as ih =>
    cases as with
    | nil => rfl
    | cons b bs =>
      have hne : b :: bs ≠ [] := List.cons_ne_nil b bs
      change (f a :: (b :: bs).map f).getLast _ = _
      rw [List.getLast_cons (List.map_eq_nil_iff.not.mpr hne), List.getLast_cons hne]
      exact ih hne

private lemma coordSeg_ne_nil {d : ℕ} (cur : Site d) (c : Fin d) (b : ℤ) :
    coordSeg cur c b ≠ [] :=
  List.map_eq_nil_iff.not.mpr (intPath_ne_nil (cur c) b)

private lemma coordSeg_head {d : ℕ} (cur : Site d) (c : Fin d) (b : ℤ) :
    (coordSeg cur c b).head (coordSeg_ne_nil cur c b) = cur := by
  unfold coordSeg
  rw [list_head_map _ _ (intPath_ne_nil (cur c) b), intPath_head, Function.update_eq_self]

private lemma coordSeg_getLast {d : ℕ} (cur : Site d) (c : Fin d) (b : ℤ) :
    (coordSeg cur c b).getLast (coordSeg_ne_nil cur c b) = Function.update cur c b := by
  unfold coordSeg
  rw [list_getLast_map _ _ (intPath_ne_nil (cur c) b), intPath_getLast]

private lemma coordSeg_nodup {d : ℕ} (cur : Site d) (c : Fin d) (b : ℤ) :
    (coordSeg cur c b).Nodup := by
  refine (intPath_nodup (cur c) b).map (fun t₁ t₂ h => ?_)
  have hc := congr_fun h c
  simpa using hc

private lemma coordSeg_isChain {d : ℕ} (cur : Site d) (c : Fin d) (b : ℤ) :
    List.IsChain StepNeighbor (coordSeg cur c b) := by
  refine List.isChain_map_of_isChain (fun t => Function.update cur c t) (fun t₁ t₂ h => ?_)
    (intPath_isChain (cur c) b)
  rcases h with rfl | rfl
  · refine ⟨c, Or.inl ?_⟩
    ext r
    by_cases hrc : r = c
    · subst hrc; simp [unitStep]
    · simp [unitStep, hrc]
  · refine ⟨c, Or.inr ?_⟩
    ext r
    by_cases hrc : r = c
    · subst hrc; simp [unitStep]
    · simp [unitStep, hrc]

private def walkCoords {d : ℕ} : List (Fin d) → Site d → Site d → List (Site d)
  | [], cur, _ => [cur]
  | c :: cs, cur, target =>
      (coordSeg cur c (target c)).dropLast ++
        walkCoords cs (Function.update cur c (target c)) target

private lemma walkCoords_ne_nil {d : ℕ} (cs : List (Fin d)) (cur target : Site d) :
    walkCoords cs cur target ≠ [] := by
  induction cs generalizing cur with
  | nil => simp [walkCoords]
  | cons c cs ih =>
    simp only [walkCoords, ne_eq, List.append_eq_nil_iff, not_and]
    intro _
    exact ih (Function.update cur c (target c))

private lemma walkCoords_head {d : ℕ} (cs : List (Fin d)) (cur target : Site d) :
    (walkCoords cs cur target).head (walkCoords_ne_nil cs cur target) = cur := by
  induction cs generalizing cur with
  | nil => rfl
  | cons c cs ih =>
    have hne := coordSeg_ne_nil cur c (target c)
    have hh := coordSeg_head cur c (target c)
    have hl := coordSeg_getLast cur c (target c)
    cases hseg : coordSeg cur c (target c) with
    | nil => exact absurd hseg hne
    | cons a as =>
      have ha : a = cur := by
        rw [← hh]
        simp [hseg]
      cases as with
      | nil =>
        have hlast : a = Function.update cur c (target c) := by
          rw [← hl]
          simp [hseg]
        have hupd : Function.update cur c (target c) = cur := hlast.symm.trans ha
        simp only [walkCoords, hseg, List.dropLast_singleton, List.nil_append]
        exact (ih (Function.update cur c (target c))).trans hupd
      | cons b bs =>
        simp only [walkCoords, hseg, List.dropLast_cons_of_ne_nil (List.cons_ne_nil b bs),
          List.cons_append, List.head_cons]
        exact ha

private lemma walkCoords_getLast {d : ℕ} (cs : List (Fin d)) (cur target : Site d)
    (hcover : ∀ r : Fin d, r ∉ cs → cur r = target r) :
    (walkCoords cs cur target).getLast (walkCoords_ne_nil cs cur target) = target := by
  induction cs generalizing cur with
  | nil =>
    simp only [walkCoords, List.getLast_singleton]
    ext r
    exact hcover r (by simp)
  | cons c cs ih =>
    simp only [walkCoords]
    rw [List.getLast_append_of_right_ne_nil _ _ (walkCoords_ne_nil cs _ target)]
    refine ih (Function.update cur c (target c)) (fun r hr => ?_)
    by_cases hrc : r = c
    · subst hrc; simp
    · rw [Function.update_of_ne hrc]
      exact hcover r (by simp [hrc, hr])

private lemma walkCoords_coord_of_not_mem {d : ℕ} (cs : List (Fin d)) (cur target : Site d)
    {r : Fin d} (hr : r ∉ cs) {w : Site d} (hw : w ∈ walkCoords cs cur target) :
    w r = cur r := by
  induction cs generalizing cur with
  | nil =>
    simp only [walkCoords, List.mem_singleton] at hw
    rw [hw]
  | cons c cs ih =>
    simp only [List.mem_cons, not_or] at hr
    simp only [walkCoords, List.mem_append] at hw
    rcases hw with hw | hw
    · have hw' := List.mem_of_mem_dropLast hw
      simp only [coordSeg, List.mem_map] at hw'
      rcases hw' with ⟨t, _, rfl⟩
      exact Function.update_of_ne hr.1 t cur
    · rw [ih (Function.update cur c (target c)) hr.2 hw, Function.update_of_ne hr.1]

private lemma walkCoords_coord_mem_intPath {d : ℕ} (cs : List (Fin d)) (cur target : Site d)
    (hcs : cs.Nodup) {w : Site d} (hw : w ∈ walkCoords cs cur target) (r : Fin d) :
    w r ∈ intPath (cur r) (target r) := by
  induction cs generalizing cur with
  | nil =>
    simp only [walkCoords, List.mem_singleton] at hw
    rw [hw]
    simpa only [intPath_head] using List.head_mem (intPath_ne_nil (cur r) (target r))
  | cons c cs ih =>
    rcases List.nodup_cons.mp hcs with ⟨hc_not_mem, hcs'⟩
    simp only [walkCoords, List.mem_append] at hw
    rcases hw with hw | hw
    · have hw' := List.mem_of_mem_dropLast hw
      simp only [coordSeg, List.mem_map] at hw'
      rcases hw' with ⟨t, ht, rfl⟩
      by_cases hrc : r = c
      · subst hrc
        simpa using ht
      · rw [Function.update_of_ne hrc]
        simpa only [intPath_head] using List.head_mem (intPath_ne_nil (cur r) (target r))
    · by_cases hrc : r = c
      · subst hrc
        rw [walkCoords_coord_of_not_mem cs _ target hc_not_mem hw, Function.update_self]
        simpa only [intPath_getLast] using List.getLast_mem (intPath_ne_nil (cur r) (target r))
      · have h := ih (Function.update cur c (target c)) hcs' hw
        simpa [Function.update_of_ne hrc] using h

private lemma walkCoords_nodup {d : ℕ} (cs : List (Fin d)) (cur target : Site d)
    (hcs : cs.Nodup) :
    (walkCoords cs cur target).Nodup := by
  induction cs generalizing cur with
  | nil => exact List.nodup_singleton cur
  | cons c cs ih =>
    rcases List.nodup_cons.mp hcs with ⟨hc_not_mem, hcs'⟩
    set S := coordSeg cur c (target c)
    set next := Function.update cur c (target c)
    have hS_eq : S.dropLast ++ [next] = S := by
      dsimp only [S, next]
      rw [← coordSeg_getLast cur c (target c)]
      exact List.dropLast_append_getLast (coordSeg_ne_nil cur c (target c))
    have hS_nodup : (S.dropLast ++ [next]).Nodup := by
      rw [hS_eq]
      exact coordSeg_nodup cur c (target c)
    rcases List.nodup_append'.mp hS_nodup with ⟨hdrop_nodup, _, hdrop_disj⟩
    refine List.nodup_append'.mpr ⟨hdrop_nodup, ih next hcs', ?_⟩
    intro w hw1 hw2
    have hwc_eq : w c = target c := by
      rw [walkCoords_coord_of_not_mem cs next target hc_not_mem hw2]
      simp [next]
    have hw_in_S : w ∈ S := List.mem_of_mem_dropLast hw1
    simp only [S, coordSeg, List.mem_map] at hw_in_S
    rcases hw_in_S with ⟨t, _, rfl⟩
    simp only [Function.update_self] at hwc_eq
    subst hwc_eq
    exact hdrop_disj hw1 (List.mem_singleton_self next)

private lemma walkCoords_isChain {d : ℕ} (cs : List (Fin d)) (cur target : Site d) :
    List.IsChain StepNeighbor (walkCoords cs cur target) := by
  induction cs generalizing cur with
  | nil => exact List.isChain_singleton cur
  | cons c cs ih =>
    simp only [walkCoords]
    set next := Function.update cur c (target c)
    set R := walkCoords cs next target
    have hR_ne : R ≠ [] := walkCoords_ne_nil cs next target
    have hR_eq : R = next :: R.tail := by
      rw [← walkCoords_head cs next target]
      exact (List.cons_head_tail hR_ne).symm
    rw [hR_eq, List.isChain_split]
    have hdrop : (coordSeg cur c (target c)).dropLast ++ [next] = coordSeg cur c (target c) := by
      dsimp only [next]
      rw [← coordSeg_getLast cur c (target c)]
      exact List.dropLast_append_getLast (coordSeg_ne_nil cur c (target c))
    rw [hdrop, ← hR_eq]
    exact ⟨coordSeg_isChain cur c (target c), ih next⟩

private lemma exists_cycle_paths (d : ℕ) (hd : 2 ≤ d) (z : Site d) (hz : z ≠ 0) :
    ∃ (P₁ M : List (Site d)) (hP₁ : P₁ ≠ []) (hM : M ≠ []),
      P₁.head hP₁ = 0 ∧
      P₁.getLast hP₁ = z ∧
      P₁.Nodup ∧
      M.Nodup ∧
      List.IsChain StepNeighbor P₁ ∧
      List.IsChain StepNeighbor M ∧
      StepNeighbor 0 (M.head hM) ∧
      StepNeighbor (M.getLast hM) z ∧
      (∀ x ∈ P₁, x ∉ M) := by
  have hp_ex : ∃ p : Fin d, z p ≠ 0 := by
    by_contra h
    push_neg at h
    exact hz (funext h)
  obtain ⟨p, hp⟩ := hp_ex
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hq_ex : ∃ q : Fin d, q ≠ p := by
    by_cases hp0 : i0 = p
    · refine ⟨i1, ?_⟩
      rw [← hp0]
      intro h01
      have hv := congr_arg Fin.val h01
      dsimp [i0, i1] at hv
      omega
    · exact ⟨i0, hp0⟩
  obtain ⟨q, hqp⟩ := hq_ex
  let others : List (Fin d) := ((Finset.univ.erase p).erase q).toList
  have hp_not_others : p ∉ others := by
    simp [others, Finset.mem_toList, Finset.mem_erase, hqp.symm]
  have hq_not_others : q ∉ others := by
    simp [others, Finset.mem_toList]
  have hothers_nodup : others.Nodup := Finset.nodup_toList _
  by_cases hzq : z q = 0
  · let cs := p :: others
    have hcs_nodup : cs.Nodup := List.nodup_cons.mpr ⟨hp_not_others, hothers_nodup⟩
    have hq_not_cs : q ∉ cs := by simp [cs, hqp, hq_not_others]
    have hcs_cover : ∀ c : Fin d, c ∉ cs → c = q := by
      intro c hc
      by_contra hcq
      apply hc
      by_cases hcp : c = p
      · simp [cs, hcp]
      · simp [cs, others, Finset.mem_toList, Finset.mem_erase, hcp, hcq]
    let P₁ := walkCoords cs 0 z
    let u : Site d := unitStep q
    let v : Site d := z + unitStep q
    let M := walkCoords cs u v
    have hP₁ : P₁ ≠ [] := walkCoords_ne_nil cs 0 z
    have hM : M ≠ [] := walkCoords_ne_nil cs u v
    refine ⟨P₁, M, hP₁, hM, walkCoords_head cs 0 z,
      walkCoords_getLast cs 0 z (fun c hc => by rw [hcs_cover c hc, Pi.zero_apply, hzq]),
      walkCoords_nodup cs 0 z hcs_nodup,
      walkCoords_nodup cs u v hcs_nodup,
      walkCoords_isChain cs 0 z,
      walkCoords_isChain cs u v, ?_, ?_, ?_⟩
    · rw [walkCoords_head]
      exact ⟨q, Or.inl (zero_add (unitStep q)).symm⟩
    · rw [walkCoords_getLast cs u v (fun c hc => by
        rw [hcs_cover c hc]
        simp [u, v, hzq])]
      exact ⟨q, Or.inr (add_sub_cancel_right z (unitStep q)).symm⟩
    · intro w hw1 hw2
      have h1 : w q = 0 := walkCoords_coord_of_not_mem cs 0 z hq_not_cs hw1
      have h2 : w q = 1 := by
        rw [walkCoords_coord_of_not_mem cs u v hq_not_cs hw2]
        simp [u, unitStep]
      omega
  · let cs₁ := p :: (others ++ [q])
    let cs₂ := q :: (others ++ [p])
    have hcs₁_nodup : cs₁.Nodup := by
      refine List.nodup_cons.mpr ⟨?_, ?_⟩
      · simp [hp_not_others, hqp.symm]
      · exact List.nodup_append'.mpr ⟨hothers_nodup, List.nodup_singleton q,
          by simp [hq_not_others]⟩
    have hcs₂_nodup : cs₂.Nodup := by
      refine List.nodup_cons.mpr ⟨?_, ?_⟩
      · simp [hq_not_others, hqp]
      · exact List.nodup_append'.mpr ⟨hothers_nodup, List.nodup_singleton p,
          by simp [hp_not_others]⟩
    have hcs₁_all : ∀ c : Fin d, c ∈ cs₁ := by
      intro c
      by_cases hcp : c = p
      · simp [cs₁, hcp]
      · by_cases hcq : c = q
        · simp [cs₁, hcq]
        · simp [cs₁, others, Finset.mem_toList, Finset.mem_erase, hcp, hcq]
    have hcs₂_all : ∀ c : Fin d, c ∈ cs₂ := by
      intro c
      by_cases hcp : c = p
      · simp [cs₂, hcp]
      · by_cases hcq : c = q
        · simp [cs₂, hcq]
        · simp [cs₂, others, Finset.mem_toList, Finset.mem_erase, hcp, hcq]
    let u : Site d := if 0 < z q then (0 : Site d) + unitStep q else (0 : Site d) - unitStep q
    let v : Site d := if 0 < z p then z - unitStep p else z + unitStep p
    let P₁ := walkCoords cs₁ 0 z
    let M := walkCoords cs₂ u v
    have hP₁ : P₁ ≠ [] := walkCoords_ne_nil cs₁ 0 z
    have hM : M ≠ [] := walkCoords_ne_nil cs₂ u v
    refine ⟨P₁, M, hP₁, hM, walkCoords_head cs₁ 0 z,
      walkCoords_getLast cs₁ 0 z (fun c hc => absurd (hcs₁_all c) hc),
      walkCoords_nodup cs₁ 0 z hcs₁_nodup,
      walkCoords_nodup cs₂ u v hcs₂_nodup,
      walkCoords_isChain cs₁ 0 z,
      walkCoords_isChain cs₂ u v, ?_, ?_, ?_⟩
    · rw [walkCoords_head]
      refine ⟨q, ?_⟩
      dsimp [u]
      split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    · rw [walkCoords_getLast cs₂ u v (fun c hc => absurd (hcs₂_all c) hc)]
      refine ⟨p, ?_⟩
      dsimp [v]
      split_ifs
      · exact Or.inl (sub_add_cancel z (unitStep p)).symm
      · exact Or.inr (add_sub_cancel_right z (unitStep p)).symm
    · intro w hw1 hw2
      have hwP : w q = 0 ∨ w p = z p := by
        simp only [P₁, cs₁, walkCoords, List.mem_append] at hw1
        rcases hw1 with hw1 | hw1
        · left
          have hw1' := List.mem_of_mem_dropLast hw1
          simp only [coordSeg, List.mem_map] at hw1'
          rcases hw1' with ⟨t, _, rfl⟩
          simp [Function.update_of_ne hqp]
        · right
          have hp_not : p ∉ others ++ [q] := by simp [hp_not_others, hqp.symm]
          rw [walkCoords_coord_of_not_mem (others ++ [q]) _ z hp_not hw1]
          simp
      have hwM_q : w q ≠ 0 := by
        have hmem := walkCoords_coord_mem_intPath cs₂ u v hcs₂_nodup hw2 q
        have hbounds := intPath_bounds (u q) (v q) hmem
        have hvq : v q = z q := by dsimp [v]; split_ifs <;> simp [unitStep, hqp]
        rw [hvq] at hbounds
        dsimp [u] at hbounds
        split_ifs at hbounds with hpos
        · simp only [Pi.add_apply, Pi.zero_apply, zero_add, unitStep, ↓reduceIte] at hbounds
          omega
        · simp only [Pi.sub_apply, Pi.zero_apply, zero_sub, unitStep, ↓reduceIte] at hbounds
          omega
      have hwM_p : w p ≠ z p := by
        have hmem := walkCoords_coord_mem_intPath cs₂ u v hcs₂_nodup hw2 p
        have hbounds := intPath_bounds (u p) (v p) hmem
        have hup : u p = 0 := by dsimp [u]; split_ifs <;> simp [unitStep, hqp.symm]
        rw [hup] at hbounds
        dsimp [v] at hbounds
        split_ifs at hbounds with hpos
        · simp only [Pi.sub_apply, unitStep, ↓reduceIte] at hbounds
          omega
        · simp only [Pi.add_apply, unitStep, ↓reduceIte] at hbounds
          omega
      rcases hwP with h0q | hpz
      · exact hwM_q h0q
      · exact hwM_p hpz

/-! ### Private Helpers: Ising Monotonicity, Leaf Peeling, Spin Prescription & Overlap Bound -/

private lemma isingExpect_mono_J {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J₁ J₂ : Sym2 V → ℝ)
    (hJ₁ : ∀ e ∈ E, 0 ≤ J₁ e) (hJ_le : ∀ e ∈ E, J₁ e ≤ J₂ e) (A : Finset V) :
    isingExpect E J₁ 0 (spinProd A) ≤ isingExpect E J₂ 0 (spinProd A) := by
  let Jt (t : ℝ) (e : Sym2 V) : ℝ := (1 - t) * J₁ e + t * J₂ e
  let f (t : ℝ) : ℝ := isingExpect E (Jt t) 0 (spinProd A)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f
      (∑ e ∈ E,
        (isingExpect E (Jt t) 0 (fun σ => spinProd A σ * edgeSpin σ e) -
          isingExpect E (Jt t) 0 (spinProd A) *
            isingExpect E (Jt t) 0 (fun σ => edgeSpin σ e)) *
        (J₂ e - J₁ e)) t := by
    intro t
    refine hasDerivAt_isingExpect E Jt (fun e => J₂ e - J₁ e) (spinProd A) t (fun e _ => ?_)
    have h1 : HasDerivAt (fun s => (1 - s) * J₁ e) (-J₁ e) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const (J₁ e)
    have h2 : HasDerivAt (fun s => s * J₂ e) (J₂ e) t := by
      simpa using (hasDerivAt_id t).mul_const (J₂ e)
    have h3 : HasDerivAt (fun s => (1 - s) * J₁ e + s * J₂ e) (-J₁ e + J₂ e) t := h1.add h2
    have hd : -J₁ e + J₂ e = J₂ e - J₁ e := by ring
    rw [hd] at h3
    exact h3
  have hf_diff : Differentiable ℝ f := fun t => (hf_deriv t).differentiableAt
  have hmono : MonotoneOn f (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hf_diff.continuous.continuousOn
      hf_diff.differentiableOn ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hf_deriv t).deriv]
    have hJt_nonneg : ∀ e ∈ E, 0 ≤ Jt t e := by
      intro e he
      have h1 : 0 ≤ 1 - t := by linarith [ht.2]
      have h2 : 0 ≤ t := by linarith [ht.1]
      have hJ2e : 0 ≤ J₂ e := le_trans (hJ₁ e he) (hJ_le e he)
      exact add_nonneg (mul_nonneg h1 (hJ₁ e he)) (mul_nonneg h2 hJ2e)
    refine Finset.sum_nonneg (fun e he => ?_)
    refine mul_nonneg ?_ (sub_nonneg.mpr (hJ_le e he))
    obtain ⟨B, hB⟩ := exists_spinProd_eq_edgeSpin e
    have hcov := ising_griffiths_second E (Jt t) 0 hJt_nonneg (fun _ => le_rfl) A B
    have heq1 : (fun σ : V → Bool => edgeSpin σ e) = spinProd B := funext hB
    have heq2 : (fun σ : V → Bool => spinProd A σ * edgeSpin σ e) =
        (fun σ : V → Bool => spinProd A σ * spinProd B σ) := by
      ext σ; rw [hB σ]
    rw [heq1, heq2]
    exact sub_nonneg.mpr hcov
  have h01 : f 0 ≤ f 1 := hmono (by simp) (by simp) zero_le_one
  have hf0 : f 0 = isingExpect E J₁ 0 (spinProd A) := by
    dsimp [f]; congr 1; ext e; simp [Jt]
  have hf1 : f 1 = isingExpect E J₂ 0 (spinProd A) := by
    dsimp [f]; congr 1; ext e; simp [Jt]
  linarith

private def flipAt {V : Type*} [DecidableEq V] (w : V) (σ : V → Bool) : V → Bool :=
  Function.update σ w (!σ w)

private lemma flipAt_involutive {V : Type*} [DecidableEq V] (w : V) :
    Function.Involutive (flipAt (V := V) w) := by
  intro σ
  ext v
  by_cases hvw : v = w
  · subst hvw; simp [flipAt]
  · simp [flipAt, Function.update_of_ne hvw]

private def flipAtEquiv {V : Type*} [DecidableEq V] (w : V) : (V → Bool) ≃ (V → Bool) where
  toFun := flipAt w
  invFun := flipAt w
  left_inv := flipAt_involutive w
  right_inv := flipAt_involutive w

private lemma edgeSpin_update_of_not_mem {V : Type*} [DecidableEq V]
    (σ : V → Bool) (w : V) (b : Bool) {g : Sym2 V} (hw : w ∉ g) :
    edgeSpin (Function.update σ w b) g = edgeSpin σ g := by
  revert hw
  refine Sym2.ind (fun u v hw' => ?_) g
  have hu : u ≠ w := fun h => hw' (Sym2.mem_iff.mpr (Or.inl h.symm))
  have hv : v ≠ w := fun h => hw' (Sym2.mem_iff.mpr (Or.inr h.symm))
  simp [edgeSpin_mk, Function.update_of_ne hu, Function.update_of_ne hv]

private lemma abs_edgeSpin_le_one {V : Type*} (σ : V → Bool) (g : Sym2 V) :
    |edgeSpin σ g| ≤ 1 := by
  refine Sym2.ind (fun u v => ?_) g
  rw [edgeSpin_mk, abs_mul]
  have h1 : |isingSpin (σ u)| = 1 := by cases σ u <;> simp [isingSpin]
  have h2 : |isingSpin (σ v)| = 1 := by cases σ v <;> simp [isingSpin]
  rw [h1, h2, mul_one]

private lemma edgeSpin_eq_one_or_neg_one {V : Type*} (σ : V → Bool) (g : Sym2 V) :
    edgeSpin σ g = 1 ∨ edgeSpin σ g = -1 := by
  refine Sym2.ind (fun u v => ?_) g
  rw [edgeSpin_mk]
  cases σ u <;> cases σ v <;> simp [isingSpin]

private lemma leaf_peel_ratio {V : Type*} [Fintype V] [DecidableEq V]
    (x y : V) (hxy : x ≠ y) (c₀ : ℝ) (H_rest F_rest : (V → Bool) → ℝ)
    (hH : ∀ (σ : V → Bool) (b : Bool), H_rest (Function.update σ x b) = H_rest σ)
    (hF : ∀ (σ : V → Bool) (b : Bool), F_rest (Function.update σ x b) = F_rest σ) :
    (∑ σ : V → Bool,
        Real.exp (H_rest σ + c₀ * (isingSpin (σ x) * isingSpin (σ y))) *
          (F_rest σ * (isingSpin (σ x) * isingSpin (σ y)))) /
      (∑ σ : V → Bool, Real.exp (H_rest σ + c₀ * (isingSpin (σ x) * isingSpin (σ y)))) =
    ((Real.exp c₀ - Real.exp (-c₀)) / (Real.exp c₀ + Real.exp (-c₀))) *
      ((∑ σ : V → Bool, Real.exp (H_rest σ) * F_rest σ) /
        (∑ σ : V → Bool, Real.exp (H_rest σ))) := by
  let Φ₁ (σ : V → Bool) : ℝ := Real.exp (H_rest σ + c₀ * (isingSpin (σ x) * isingSpin (σ y)))
  let Φ₂ (σ : V → Bool) : ℝ := Φ₁ σ * (F_rest σ * (isingSpin (σ x) * isingSpin (σ y)))
  have hflip_spin : ∀ σ : V → Bool,
      isingSpin (flipAt x σ x) * isingSpin (flipAt x σ y) =
        -(isingSpin (σ x) * isingSpin (σ y)) := by
    intro σ
    simp only [flipAt, Function.update_self, Function.update_of_ne hxy.symm, isingSpin_not,
      neg_mul]
  have hsum1_pt : ∀ σ : V → Bool,
      Φ₁ σ + Φ₁ (flipAt x σ) = (Real.exp c₀ + Real.exp (-c₀)) * Real.exp (H_rest σ) := by
    intro σ
    have hH' : H_rest (flipAt x σ) = H_rest σ := hH σ (!σ x)
    dsimp [Φ₁]
    rw [hH', hflip_spin σ, Real.exp_add, Real.exp_add]
    have hs : isingSpin (σ x) * isingSpin (σ y) = 1 ∨ isingSpin (σ x) * isingSpin (σ y) = -1 := by
      cases σ x <;> cases σ y <;> simp [isingSpin]
    rcases hs with hs | hs <;> rw [hs]
    · simp only [mul_one, mul_neg]
      ring
    · simp only [mul_neg, mul_one, neg_neg]
      ring
  have hsum2_pt : ∀ σ : V → Bool,
      Φ₂ σ + Φ₂ (flipAt x σ) =
        (Real.exp c₀ - Real.exp (-c₀)) * (Real.exp (H_rest σ) * F_rest σ) := by
    intro σ
    have hH' : H_rest (flipAt x σ) = H_rest σ := hH σ (!σ x)
    have hF' : F_rest (flipAt x σ) = F_rest σ := hF σ (!σ x)
    dsimp [Φ₂, Φ₁]
    rw [hH', hF', hflip_spin σ, Real.exp_add, Real.exp_add]
    have hs : isingSpin (σ x) * isingSpin (σ y) = 1 ∨ isingSpin (σ x) * isingSpin (σ y) = -1 := by
      cases σ x <;> cases σ y <;> simp [isingSpin]
    rcases hs with hs | hs <;> rw [hs]
    · simp only [mul_one, mul_neg]
      ring
    · simp only [mul_neg, mul_one, neg_neg]
      ring
  have hinv1 : (∑ σ : V → Bool, Φ₁ (flipAt x σ)) = ∑ σ : V → Bool, Φ₁ σ :=
    Equiv.sum_comp (flipAtEquiv x) Φ₁
  have hinv2 : (∑ σ : V → Bool, Φ₂ (flipAt x σ)) = ∑ σ : V → Bool, Φ₂ σ :=
    Equiv.sum_comp (flipAtEquiv x) Φ₂
  set N₁ := ∑ σ : V → Bool, Φ₁ σ
  set N₂ := ∑ σ : V → Bool, Φ₂ σ
  set D₁ := ∑ σ : V → Bool, Real.exp (H_rest σ)
  set D₂ := ∑ σ : V → Bool, Real.exp (H_rest σ) * F_rest σ
  set Cplus := Real.exp c₀ + Real.exp (-c₀)
  set Cminus := Real.exp c₀ - Real.exp (-c₀)
  have hN₁ : N₁ = (Cplus / 2) * D₁ := by
    have h2 : 2 * N₁ = Cplus * D₁ := by
      calc 2 * N₁ = N₁ + ∑ σ : V → Bool, Φ₁ (flipAt x σ) := by rw [hinv1]; ring
        _ = ∑ σ : V → Bool, (Φ₁ σ + Φ₁ (flipAt x σ)) := (Finset.sum_add_distrib).symm
        _ = ∑ σ : V → Bool, Cplus * Real.exp (H_rest σ) :=
              Finset.sum_congr rfl (fun σ _ => hsum1_pt σ)
        _ = Cplus * D₁ := (Finset.mul_sum _ _ _).symm
    linarith
  have hN₂ : N₂ = (Cminus / 2) * D₂ := by
    have h2 : 2 * N₂ = Cminus * D₂ := by
      calc 2 * N₂ = N₂ + ∑ σ : V → Bool, Φ₂ (flipAt x σ) := by rw [hinv2]; ring
        _ = ∑ σ : V → Bool, (Φ₂ σ + Φ₂ (flipAt x σ)) := (Finset.sum_add_distrib).symm
        _ = ∑ σ : V → Bool, Cminus * (Real.exp (H_rest σ) * F_rest σ) :=
              Finset.sum_congr rfl (fun σ _ => hsum2_pt σ)
        _ = Cminus * D₂ := (Finset.mul_sum _ _ _).symm
    linarith
  have hCplus_ne : Cplus ≠ 0 := (add_pos (Real.exp_pos c₀) (Real.exp_pos (-c₀))).ne'
  have hD₁_ne : D₁ ≠ 0 :=
    (Finset.sum_pos (fun σ _ => Real.exp_pos (H_rest σ)) Finset.univ_nonempty).ne'
  change N₂ / N₁ = (Cminus / Cplus) * (D₂ / D₁)
  rw [hN₁, hN₂]
  field_simp [hCplus_ne, hD₁_ne]

private def listEdges {V : Type*} [DecidableEq V] : List V → Finset (Sym2 V)
  | [] => ∅
  | [_] => ∅
  | x :: y :: rest => insert s(x, y) (listEdges (y :: rest))

private lemma mem_of_mem_listEdges {V : Type*} [DecidableEq V]
    {g : Sym2 V} {L : List V} (hg : g ∈ listEdges L) : ∀ z ∈ g, z ∈ L := by
  induction L with
  | nil => simp [listEdges] at hg
  | cons x xs ih =>
    cases xs with
    | nil => simp [listEdges] at hg
    | cons y rest =>
      simp only [listEdges, Finset.mem_insert] at hg
      rcases hg with rfl | hg
      · intro z hz
        rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp
      · intro z hz
        exact List.mem_cons_of_mem x (ih hg z hz)

private lemma listEdges_subset_of_isChain {d : ℕ} {Λ : Finset (Site d)}
    {L : List Λ} (hchain : List.IsChain (fun a b : Λ => StepNeighbor a.1 b.1) L) :
    listEdges L ⊆ internalEdgesSub Λ := by
  induction L with
  | nil => simp [listEdges]
  | cons x xs ih =>
    cases xs with
    | nil => simp [listEdges]
    | cons y rest =>
      rw [List.isChain_cons_cons] at hchain
      simp only [listEdges, Finset.insert_subset_iff]
      exact ⟨StepNeighbor.mem_internalEdgesSub x y hchain.1, ih hchain.2⟩

private lemma path_peel_expect {V : Type*} [Fintype V] [DecidableEq V]
    (c₀ : ℝ) (S₀ : Finset (Sym2 V)) (F₀ : (V → Bool) → ℝ)
    (L : List V) (hL : L ≠ []) (hnodup : L.Nodup)
    (hS₀ : ∀ z ∈ L, ∀ g ∈ S₀, z ∉ g)
    (hF₀ : ∀ z ∈ L, ∀ (σ : V → Bool) (b : Bool), F₀ (Function.update σ z b) = F₀ σ) :
    let th := (Real.exp c₀ - Real.exp (-c₀)) / (Real.exp c₀ + Real.exp (-c₀))
    (∑ σ : V → Bool,
        Real.exp (∑ g ∈ listEdges L ∪ S₀, c₀ * edgeSpin σ g) *
          ((isingSpin (σ (L.head hL)) * isingSpin (σ (L.getLast hL))) * F₀ σ)) /
      (∑ σ : V → Bool, Real.exp (∑ g ∈ listEdges L ∪ S₀, c₀ * edgeSpin σ g)) =
    th ^ (L.length - 1) *
      ((∑ σ : V → Bool, Real.exp (∑ g ∈ S₀, c₀ * edgeSpin σ g) * F₀ σ) /
        (∑ σ : V → Bool, Real.exp (∑ g ∈ S₀, c₀ * edgeSpin σ g))) := by
  intro th
  induction L with
  | nil => exact absurd rfl hL
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [listEdges, Finset.empty_union, List.head_cons, List.getLast_singleton,
        isingSpin_mul_self, one_mul, List.length_singleton, Nat.sub_self, pow_zero]
    | cons y rest =>
      let L' := y :: rest
      have hL' : L' ≠ [] := List.cons_ne_nil y rest
      rcases List.nodup_cons.mp hnodup with ⟨hx_not_mem, hnodup'⟩
      have hxy : x ≠ y := fun h => hx_not_mem (h ▸ List.mem_cons_self)
      have hx_not_edge : ∀ g ∈ listEdges L' ∪ S₀, x ∉ g := by
        intro g hg hxg
        rcases Finset.mem_union.mp hg with hg | hg
        · exact hx_not_mem (mem_of_mem_listEdges hg x hxg)
        · exact hS₀ x List.mem_cons_self g hg hxg
      have hxy_not_in : s(x, y) ∉ listEdges L' ∪ S₀ := by
        intro hmem
        exact hx_not_edge s(x, y) hmem (Sym2.mem_iff.mpr (Or.inl rfl))
      let H_rest (σ : V → Bool) : ℝ := ∑ g ∈ listEdges L' ∪ S₀, c₀ * edgeSpin σ g
      let F_rest (σ : V → Bool) : ℝ :=
        (isingSpin (σ y) * isingSpin (σ (L'.getLast hL'))) * F₀ σ
      have hH_inv : ∀ (σ : V → Bool) (b : Bool), H_rest (Function.update σ x b) = H_rest σ := by
        intro σ b
        refine Finset.sum_congr rfl (fun g hg => ?_)
        rw [edgeSpin_update_of_not_mem σ x b (hx_not_edge g hg)]
      have hF_inv : ∀ (σ : V → Bool) (b : Bool), F_rest (Function.update σ x b) = F_rest σ := by
        intro σ b
        have hlast_ne : L'.getLast hL' ≠ x :=
          fun h => hx_not_mem (h ▸ List.getLast_mem hL')
        dsimp [F_rest]
        rw [Function.update_of_ne hxy.symm, Function.update_of_ne hlast_ne,
          hF₀ x List.mem_cons_self σ b]
      have hnum_eq :
          (∑ σ : V → Bool,
            Real.exp (∑ g ∈ listEdges (x :: L') ∪ S₀, c₀ * edgeSpin σ g) *
              ((isingSpin (σ ((x :: L').head hL)) * isingSpin (σ ((x :: L').getLast hL))) *
                F₀ σ)) =
          ∑ σ : V → Bool,
            Real.exp (H_rest σ + c₀ * (isingSpin (σ x) * isingSpin (σ y))) *
              (F_rest σ * (isingSpin (σ x) * isingSpin (σ y))) := by
        refine Finset.sum_congr rfl (fun σ _ => ?_)
        have hexp_eq :
            (∑ g ∈ listEdges (x :: L') ∪ S₀, c₀ * edgeSpin σ g) =
              H_rest σ + c₀ * (isingSpin (σ x) * isingSpin (σ y)) := by
          change (∑ g ∈ insert s(x, y) (listEdges L') ∪ S₀, c₀ * edgeSpin σ g) = _
          rw [Finset.insert_union, Finset.sum_insert hxy_not_in, edgeSpin_mk, add_comm]
        have hobs_eq :
            (isingSpin (σ ((x :: L').head hL)) * isingSpin (σ ((x :: L').getLast hL))) * F₀ σ =
              F_rest σ * (isingSpin (σ x) * isingSpin (σ y)) := by
          simp only [List.head_cons, List.getLast_cons hL', F_rest]
          calc (isingSpin (σ x) * isingSpin (σ (L'.getLast hL'))) * F₀ σ
              = (isingSpin (σ x) * isingSpin (σ (L'.getLast hL'))) * F₀ σ *
                  (isingSpin (σ y) * isingSpin (σ y)) := by rw [isingSpin_mul_self, mul_one]
            _ = ((isingSpin (σ y) * isingSpin (σ (L'.getLast hL'))) * F₀ σ) *
                  (isingSpin (σ x) * isingSpin (σ y)) := by ring
        rw [hexp_eq, hobs_eq]
      have hden_eq :
          (∑ σ : V → Bool, Real.exp (∑ g ∈ listEdges (x :: L') ∪ S₀, c₀ * edgeSpin σ g)) =
          ∑ σ : V → Bool, Real.exp (H_rest σ + c₀ * (isingSpin (σ x) * isingSpin (σ y))) := by
        refine Finset.sum_congr rfl (fun σ _ => ?_)
        change Real.exp (∑ g ∈ insert s(x, y) (listEdges L') ∪ S₀, c₀ * edgeSpin σ g) = _
        rw [Finset.insert_union, Finset.sum_insert hxy_not_in, edgeSpin_mk, add_comm]
      rw [hnum_eq, hden_eq, leaf_peel_ratio x y hxy c₀ H_rest F_rest hH_inv hF_inv]
      have ih_val := ih hL' hnodup'
        (fun z hz => hS₀ z (List.mem_cons_of_mem x hz))
        (fun z hz => hF₀ z (List.mem_cons_of_mem x hz))
      simp only [List.head_cons] at ih_val
      dsimp only [H_rest, F_rest, L']
      rw [ih_val]
      have hlen : (x :: y :: rest).length - 1 = ((y :: rest).length - 1) + 1 := by simp
      rw [hlen, pow_add, pow_one]
      ring

private lemma ising_prescribed_spins_lower_bound {d : ℕ}
    (Λ : Finset (Site d)) (J : Sym2 Λ → ℝ) (K_max : ℝ) (hK_max : 0 ≤ K_max)
    (hJ_upper : ∀ g ∈ internalEdgesSub Λ, |J g| ≤ K_max)
    (τ : Λ → Bool) (W : Finset Λ) :
    isingZ (internalEdgesSub Λ) J 0 ≤
      (2 * Real.exp (4 * (d : ℝ) * K_max)) ^ W.card *
        ∑ σ ∈ Finset.univ.filter (fun σ : Λ → Bool => ∀ w ∈ W, σ w = τ w),
          isingWeight (internalEdgesSub Λ) J 0 σ := by
  let E := internalEdgesSub Λ
  let M_deg := 2 * Real.exp (4 * (d : ℝ) * K_max)
  have hM_nonneg : 0 ≤ M_deg := by dsimp [M_deg]; positivity
  refine Finset.induction_on W ?_ ?_
  · simp [isingZ]
  · intro w₀ W₀ hw₀ ih
    let S₀ := Finset.univ.filter (fun σ : Λ → Bool => ∀ w ∈ W₀, σ w = τ w)
    let S_yes := Finset.univ.filter (fun σ : Λ → Bool => ∀ w ∈ insert w₀ W₀, σ w = τ w)
    let S_no := Finset.univ.filter
      (fun σ : Λ → Bool => (∀ w ∈ W₀, σ w = τ w) ∧ σ w₀ = !τ w₀)
    have hsplit : S₀ = S_yes ∪ S_no := by
      ext σ
      simp only [S₀, S_yes, S_no, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.forall_mem_insert]
      constructor
      · intro h
        cases h1 : σ w₀ <;> cases h2 : τ w₀ <;> simp_all
      · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> exact h
    have hdisj : Disjoint S_yes S_no := by
      rw [Finset.disjoint_left]
      intro σ hyes hno
      simp only [S_yes, S_no, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.forall_mem_insert] at hyes hno
      have hcontra : τ w₀ = !τ w₀ := hyes.1.symm.trans hno.2
      cases τ w₀ <;> simp at hcontra
    have himg : S_no = S_yes.image (flipAt w₀) := by
      ext σ'
      simp only [S_no, S_yes, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.forall_mem_insert]
      constructor
      · rintro ⟨hW₀, hw₀_eq⟩
        refine ⟨flipAt w₀ σ', ⟨?_, ?_⟩, flipAt_involutive w₀ σ'⟩
        · simp [flipAt, hw₀_eq]
        · intro w hw
          have hne : w ≠ w₀ := fun h => hw₀ (h ▸ hw)
          simp [flipAt, Function.update_of_ne hne, hW₀ w hw]
      · rintro ⟨σ, ⟨h1, h2⟩, rfl⟩
        refine ⟨fun w hw => ?_, ?_⟩
        · have hne : w ≠ w₀ := fun h => hw₀ (h ▸ hw)
          simp [flipAt, Function.update_of_ne hne, h2 w hw]
        · simp [flipAt, h1]
    have hflip_weight : ∀ σ : Λ → Bool,
        isingWeight E J 0 (flipAt w₀ σ) ≤
          Real.exp (4 * (d : ℝ) * K_max) * isingWeight E J 0 σ := by
      intro σ
      have henergy : isingEnergy E J 0 (flipAt w₀ σ) - isingEnergy E J 0 σ ≤
          4 * (d : ℝ) * K_max := by
        have hdiff : isingEnergy E J 0 (flipAt w₀ σ) - isingEnergy E J 0 σ =
            ∑ g ∈ E.filter (fun g => w₀ ∈ g),
              J g * (edgeSpin (flipAt w₀ σ) g - edgeSpin σ g) := by
          simp only [isingEnergy, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
            ← Finset.sum_sub_distrib, ← mul_sub]
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl (fun g _ => ?_)
          split_ifs with hmem
          · rfl
          · dsimp only [flipAt]
            rw [edgeSpin_update_of_not_mem σ w₀ (!σ w₀) hmem, sub_self, mul_zero]
        rw [hdiff]
        calc ∑ g ∈ E.filter (fun g => w₀ ∈ g), J g * (edgeSpin (flipAt w₀ σ) g - edgeSpin σ g)
            ≤ ∑ g ∈ E.filter (fun g => w₀ ∈ g),
                |J g * (edgeSpin (flipAt w₀ σ) g - edgeSpin σ g)| :=
              Finset.sum_le_sum (fun g _ => le_abs_self _)
          _ ≤ ∑ _g ∈ E.filter (fun g => w₀ ∈ g), (2 * K_max) := by
              refine Finset.sum_le_sum (fun g hg => ?_)
              have hgE : g ∈ E := (Finset.mem_filter.mp hg).1
              rw [abs_mul]
              have hspin_diff : |edgeSpin (flipAt w₀ σ) g - edgeSpin σ g| ≤ 2 := by
                calc |edgeSpin (flipAt w₀ σ) g - edgeSpin σ g|
                    ≤ |edgeSpin (flipAt w₀ σ) g| + |-edgeSpin σ g| := by
                        rw [sub_eq_add_neg]; exact abs_add_le _ _
                  _ = |edgeSpin (flipAt w₀ σ) g| + |edgeSpin σ g| := by rw [abs_neg]
                  _ ≤ 1 + 1 := add_le_add (abs_edgeSpin_le_one _ g) (abs_edgeSpin_le_one _ g)
                  _ = 2 := by norm_num
              calc |J g| * |edgeSpin (flipAt w₀ σ) g - edgeSpin σ g|
                  ≤ K_max * 2 := mul_le_mul (hJ_upper g hgE) hspin_diff (abs_nonneg _) hK_max
                _ = 2 * K_max := mul_comm _ _
          _ = ((E.filter (fun g => w₀ ∈ g)).card : ℝ) * (2 * K_max) := by
              simp
          _ ≤ ((2 * d : ℕ) : ℝ) * (2 * K_max) := by
              refine mul_le_mul_of_nonneg_right ?_ (by linarith)
              exact Nat.cast_le.mpr (card_incident_internalEdgesSub_le Λ w₀)
          _ = 4 * (d : ℝ) * K_max := by push_cast; ring
      dsimp [isingWeight]
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hstep : (∑ σ ∈ S₀, isingWeight E J 0 σ) ≤
        M_deg * (∑ σ ∈ S_yes, isingWeight E J 0 σ) := by
      rw [hsplit, Finset.sum_union hdisj, himg,
        Finset.sum_image (fun _ _ _ _ h => (flipAt_involutive w₀).injective h)]
      have hno_le : (∑ σ ∈ S_yes, isingWeight E J 0 (flipAt w₀ σ)) ≤
          Real.exp (4 * (d : ℝ) * K_max) * (∑ σ ∈ S_yes, isingWeight E J 0 σ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun σ _ => hflip_weight σ)
      have hexp_ge_one : 1 ≤ Real.exp (4 * (d : ℝ) * K_max) := by
        simpa using Real.exp_le_exp.mpr (by positivity : (0 : ℝ) ≤ 4 * (d : ℝ) * K_max)
      have hyes_nonneg : 0 ≤ ∑ σ ∈ S_yes, isingWeight E J 0 σ :=
        Finset.sum_nonneg (fun σ _ => (isingWeight_pos E J 0 σ).le)
      dsimp [M_deg]
      nlinarith
    calc isingZ E J 0
        ≤ M_deg ^ W₀.card * ∑ σ ∈ S₀, isingWeight E J 0 σ := ih
      _ ≤ M_deg ^ W₀.card * (M_deg * ∑ σ ∈ S_yes, isingWeight E J 0 σ) :=
          mul_le_mul_of_nonneg_left hstep (pow_nonneg hM_nonneg _)
      _ = M_deg ^ (insert w₀ W₀).card * ∑ σ ∈ S_yes, isingWeight E J 0 σ := by
          rw [Finset.card_insert_of_notMem hw₀, pow_add, pow_one]
          ring

private lemma isingWeight_mul_flipByOverlap {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (b σ : V → Bool) :
    isingWeight E J 0 σ * isingWeight E J 0 (flipByOverlap b σ) =
      isingWeight E (fun g => (1 + edgeSpin b g) * J g) 0 σ := by
  simp only [isingWeight, ← Real.exp_add, isingEnergy, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun g _ => ?_)
  rw [edgeSpin_flipByOverlap]
  ring

private lemma ising_cov_overlap_eq {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (e₁ e₂ : Sym2 V) :
    2 * (isingZ E J 0) ^ 2 *
      (isingExpect E J 0 (fun σ => edgeSpin σ e₂ * edgeSpin σ e₁) -
        isingExpect E J 0 (fun σ => edgeSpin σ e₂) *
          isingExpect E J 0 (fun σ => edgeSpin σ e₁)) =
    ∑ b : V → Bool, (1 - edgeSpin b e₂) * (1 - edgeSpin b e₁) *
      (∑ σ : V → Bool,
        isingWeight E (fun g => (1 + edgeSpin b g) * J g) 0 σ *
          (edgeSpin σ e₂ * edgeSpin σ e₁)) := by
  set Z := isingZ E J 0
  have hZ_ne : Z ≠ 0 := (isingZ_pos E J 0).ne'
  let w := isingWeight E J 0
  have h1 : Z ^ 2 * isingExpect E J 0 (fun σ => edgeSpin σ e₂ * edgeSpin σ e₁) =
      ∑ σ : V → Bool, ∑ σ' : V → Bool, w σ * w σ' * (edgeSpin σ e₂ * edgeSpin σ e₁) := by
    have hexp : Z ^ 2 * isingExpect E J 0 (fun σ => edgeSpin σ e₂ * edgeSpin σ e₁) =
        (∑ σ' : V → Bool, w σ') * (∑ σ : V → Bool, w σ * (edgeSpin σ e₂ * edgeSpin σ e₁)) := by
      simp only [isingExpect]
      dsimp only [w]
      change Z ^ 2 * (_ / Z) = Z * _
      field_simp [hZ_ne]
    rw [hexp, Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun σ' _ => by ring))
  have h1' : Z ^ 2 * isingExpect E J 0 (fun σ => edgeSpin σ e₂ * edgeSpin σ e₁) =
      ∑ σ : V → Bool, ∑ σ' : V → Bool, w σ * w σ' * (edgeSpin σ' e₂ * edgeSpin σ' e₁) := by
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun σ' _ => by ring))
  have h2 : Z ^ 2 * (isingExpect E J 0 (fun σ => edgeSpin σ e₂) *
      isingExpect E J 0 (fun σ => edgeSpin σ e₁)) =
      ∑ σ : V → Bool, ∑ σ' : V → Bool, w σ * w σ' * (edgeSpin σ e₂ * edgeSpin σ' e₁) := by
    have hexp : Z ^ 2 * (isingExpect E J 0 (fun σ => edgeSpin σ e₂) *
        isingExpect E J 0 (fun σ => edgeSpin σ e₁)) =
        (∑ σ : V → Bool, w σ * edgeSpin σ e₂) * (∑ σ' : V → Bool, w σ' * edgeSpin σ' e₁) := by
      simp only [isingExpect]
      dsimp only [w]
      change Z ^ 2 * ((_ / Z) * (_ / Z)) = _
      field_simp [hZ_ne]
    rw [hexp, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun σ' _ => by ring))
  have h2' : Z ^ 2 * (isingExpect E J 0 (fun σ => edgeSpin σ e₂) *
      isingExpect E J 0 (fun σ => edgeSpin σ e₁)) =
      ∑ σ : V → Bool, ∑ σ' : V → Bool, w σ * w σ' * (edgeSpin σ' e₂ * edgeSpin σ e₁) := by
    rw [h2, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun σ' _ => by ring))
  have hpair : 2 * Z ^ 2 *
      (isingExpect E J 0 (fun σ => edgeSpin σ e₂ * edgeSpin σ e₁) -
        isingExpect E J 0 (fun σ => edgeSpin σ e₂) *
          isingExpect E J 0 (fun σ => edgeSpin σ e₁)) =
      ∑ p : (V → Bool) × (V → Bool),
        w p.1 * w p.2 * (edgeSpin p.1 e₂ - edgeSpin p.2 e₂) *
          (edgeSpin p.1 e₁ - edgeSpin p.2 e₁) := by
    have hlhs : 2 * Z ^ 2 *
        (isingExpect E J 0 (fun σ => edgeSpin σ e₂ * edgeSpin σ e₁) -
          isingExpect E J 0 (fun σ => edgeSpin σ e₂) *
            isingExpect E J 0 (fun σ => edgeSpin σ e₁)) =
        (Z ^ 2 * isingExpect E J 0 (fun σ => edgeSpin σ e₂ * edgeSpin σ e₁) +
          Z ^ 2 * isingExpect E J 0 (fun σ => edgeSpin σ e₂ * edgeSpin σ e₁)) -
        (Z ^ 2 * (isingExpect E J 0 (fun σ => edgeSpin σ e₂) *
            isingExpect E J 0 (fun σ => edgeSpin σ e₁)) +
          Z ^ 2 * (isingExpect E J 0 (fun σ => edgeSpin σ e₂) *
            isingExpect E J 0 (fun σ => edgeSpin σ e₁))) := by ring
    rw [hlhs]
    nth_rw 1 [h1]
    rw [h1']
    nth_rw 1 [h2]
    rw [h2', Fintype.sum_prod_type]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun σ' _ => by ring))
  rw [hpair, ← Equiv.sum_comp overlapEquiv.symm, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  simp only [overlapEquiv, Equiv.coe_fn_symm_mk]
  dsimp [w]
  rw [isingWeight_mul_flipByOverlap E J b σ, edgeSpin_flipByOverlap, edgeSpin_flipByOverlap]
  ring

private def liftToSub {d : ℕ} (Λ : Finset (Site d)) (i : Site d) :
    (L : List (Site d)) → (∀ x ∈ L, i + x ∈ Λ) → List Λ
  | [], _ => []
  | x :: xs, h =>
      ⟨i + x, h x List.mem_cons_self⟩ ::
        liftToSub Λ i xs (fun y hy => h y (List.mem_cons_of_mem x hy))

private lemma liftToSub_map_val {d : ℕ} (Λ : Finset (Site d)) (i : Site d)
    (L : List (Site d)) (h : ∀ x ∈ L, i + x ∈ Λ) :
    (liftToSub Λ i L h).map Subtype.val = L.map (fun x => i + x) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [liftToSub, List.map_cons]
    rw [ih]

private lemma liftToSub_length {d : ℕ} (Λ : Finset (Site d)) (i : Site d)
    (L : List (Site d)) (h : ∀ x ∈ L, i + x ∈ Λ) :
    (liftToSub Λ i L h).length = L.length := by
  have hm := congr_arg List.length (liftToSub_map_val Λ i L h)
  simpa using hm

private lemma liftToSub_ne_nil {d : ℕ} (Λ : Finset (Site d)) (i : Site d)
    {L : List (Site d)} (hL : L ≠ []) (h : ∀ x ∈ L, i + x ∈ Λ) :
    liftToSub Λ i L h ≠ [] := by
  cases L with
  | nil => exact absurd rfl hL
  | cons _ _ => simp [liftToSub]

private lemma liftToSub_head_val {d : ℕ} (Λ : Finset (Site d)) (i : Site d)
    {L : List (Site d)} (hL : L ≠ []) (h : ∀ x ∈ L, i + x ∈ Λ) :
    ((liftToSub Λ i L h).head (liftToSub_ne_nil Λ i hL h)).1 = i + L.head hL := by
  cases L with
  | nil => exact absurd rfl hL
  | cons _ _ => rfl

private lemma liftToSub_getLast_val {d : ℕ} (Λ : Finset (Site d)) (i : Site d)
    {L : List (Site d)} (hL : L ≠ []) (h : ∀ x ∈ L, i + x ∈ Λ) :
    ((liftToSub Λ i L h).getLast (liftToSub_ne_nil Λ i hL h)).1 = i + L.getLast hL := by
  rw [← list_getLast_map Subtype.val (liftToSub Λ i L h) (liftToSub_ne_nil Λ i hL h)]
  have hm := liftToSub_map_val Λ i L h
  have hlast : ((liftToSub Λ i L h).map Subtype.val).getLast
      (List.map_eq_nil_iff.not.mpr (liftToSub_ne_nil Λ i hL h)) =
      (L.map (fun x => i + x)).getLast (List.map_eq_nil_iff.not.mpr hL) := by
    congr 1
  rw [hlast, list_getLast_map _ _ hL]

private lemma liftToSub_nodup {d : ℕ} (Λ : Finset (Site d)) (i : Site d)
    {L : List (Site d)} (hL : L.Nodup) (h : ∀ x ∈ L, i + x ∈ Λ) :
    (liftToSub Λ i L h).Nodup := by
  refine List.Nodup.of_map Subtype.val ?_
  rw [liftToSub_map_val]
  exact hL.map (add_right_injective i)

private lemma liftToSub_isChain {d : ℕ} (Λ : Finset (Site d)) (i : Site d)
    {L : List (Site d)} (hchain : List.IsChain StepNeighbor L) (h : ∀ x ∈ L, i + x ∈ Λ) :
    List.IsChain (fun a b : Λ => StepNeighbor a.1 b.1) (liftToSub Λ i L h) := by
  rw [← List.isChain_map Subtype.val, liftToSub_map_val]
  exact List.isChain_map_of_isChain (fun x => i + x)
    (fun _ _ hxy => StepNeighbor.add_left i hxy) hchain

/-- **Lemma 3.3 (Part 2 — Strict lower bound on a finite lattice cycle `C_z`)**:
For `d ≥ 2`, `n ∈ {2, 3}`, `z ≠ 0`, `0 < a < 1`, `0 < K_min ≤ K_max`, there exist a finite set
`C_z : Finset (Site d)` containing `0` and `z` (depending only on `d, z`) and a constant `c > 0`
(depending only on `d, z, a, K_min, K_max`, independent of `Λ` and amplitudes outside `i + C_z`)
such that whenever `i + C_z ⊆ Λ`, `K ≤ K_max` everywhere, `K_min ≤ K` on internal edges of
`i + C_z`, and `r_x ∈ (0, 1)` everywhere with `a ≤ r_x` on `i + C_z`,
`c ≤ ∂_i ∂_{i+z} H_Λ(K, n, r)`. -/
theorem strictInteraction_mixedDeriv_pos_on_cycle
    (d n : ℕ) (hd : 2 ≤ d) (hn : n = 2 ∨ n = 3)
    (z : Site d) (hz : z ≠ 0) :
    ∃ (C_z : Finset (Site d)) (h0 : (0 : Site d) ∈ C_z) (hzC : z ∈ C_z),
    ∀ (a K_min K_max : ℝ), 0 < a → a < 1 → 0 < K_min → K_min ≤ K_max →
      ∃ c : ℝ, 0 < c ∧
      ∀ (Λ : Finset (Site d)) (K : Sym2 (Site d) → ℝ)
        (hK_nonneg : ∀ e, 0 ≤ K e) (hK_upper : ∀ e, K e ≤ K_max)
        (i : Site d) (hiC : ∀ x ∈ C_z, i + x ∈ Λ)
        (hK_cycle : ∀ e ∈ internalEdges (C_z.image (fun x => i + x)), K_min ≤ K e)
        (r : Λ → ℝ) (hr : ∀ x : Λ, 0 < r x ∧ r x < 1)
        (hr_cycle : ∀ (x : Site d) (hx : x ∈ C_z), a ≤ r ⟨i + x, hiC x hx⟩),
        c ≤ mixedPartialDerivAt (ampFreeLogZ n Λ K)
              ⟨i, by simpa using hiC 0 h0⟩
              ⟨i + z, hiC z hzC⟩ r := by
  obtain ⟨P₁, M, hP₁, hM, hP₁_head, hP₁_last, hP₁_nodup, hM_nodup,
    hP₁_chain, hM_chain, h0_u, hv_z, h_disj⟩ := exists_cycle_paths d hd z hz
  let C_z : Finset (Site d) := P₁.toFinset ∪ M.toFinset
  have h0 : (0 : Site d) ∈ C_z := by
    refine Finset.mem_union_left _ (List.mem_toFinset.mpr ?_)
    rw [← hP₁_head]
    exact List.head_mem hP₁
  have hzC : z ∈ C_z := by
    refine Finset.mem_union_left _ (List.mem_toFinset.mpr ?_)
    rw [← hP₁_last]
    exact List.getLast_mem hP₁
  refine ⟨C_z, h0, hzC, ?_⟩
  intro a K_min K_max ha0 _ hK_min hK_le
  have hK_max_pos : 0 < K_max := lt_of_lt_of_le hK_min hK_le
  let c₀ : ℝ := 2 * K_min * a ^ 2
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  let th : ℝ := (Real.exp c₀ - Real.exp (-c₀)) / (Real.exp c₀ + Real.exp (-c₀))
  have hth_pos : 0 < th := by
    dsimp [th]
    refine div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))) ?_
    positivity
  let m_len : ℕ := (P₁.length - 1) + (M.length - 1)
  let M_deg : ℝ := 2 * Real.exp (4 * (d : ℝ) * K_max)
  have hM_deg_ge_one : 1 ≤ M_deg := by
    have h1 : 1 ≤ Real.exp (4 * (d : ℝ) * K_max) := by
      simpa using Real.exp_le_exp.mpr (by positivity : (0 : ℝ) ≤ 4 * (d : ℝ) * K_max)
    dsimp [M_deg]
    linarith
  have hM_deg_pos : 0 < M_deg := lt_of_lt_of_le zero_lt_one hM_deg_ge_one
  let c : ℝ := (2 * th ^ m_len / ((M_deg ^ C_z.card) ^ 2)) * (K_min * a) ^ 2
  have hc_pos : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc_pos, ?_⟩
  intro Λ K hK_nonneg hK_upper i hiC hK_cycle r hr hr_cycle
  let E := internalEdgesSub Λ
  let Ksub : Sym2 Λ → ℝ := fun e => K (Sym2.map Subtype.val e)
  have hKsub_nonneg : ∀ e, 0 ≤ Ksub e := fun e => hK_nonneg _
  let J₁ : Sym2 Λ → ℝ := fun e => Ksub e * edgeValProd r e
  have hJ₁_nonneg : ∀ e ∈ E, 0 ≤ J₁ e := fun e _ =>
    mul_nonneg (hKsub_nonneg e) (edgeValProd_nonneg r (fun x => (hr x).1.le) e)
  have hJ₁_upper : ∀ e ∈ E, |J₁ e| ≤ K_max := by
    intro e _
    dsimp [J₁]
    rw [abs_mul, abs_of_nonneg (hKsub_nonneg e)]
    calc Ksub e * |edgeValProd r e|
        ≤ K_max * (1 * 1) := by
            refine mul_le_mul (hK_upper _)
              (edgeValProd_abs_le r 1 zero_le_one
                (fun x => by rw [abs_of_pos (hr x).1]; exact (hr x).2.le) e)
              (abs_nonneg _) hK_max_pos.le
      _ = K_max := by ring
  let i₀ : Λ := ⟨i, by simpa using hiC 0 h0⟩
  let j₀ : Λ := ⟨i + z, hiC z hzC⟩
  have hi₀j₀ : i₀ ≠ j₀ := by
    intro hij
    have hv := congr_arg Subtype.val hij
    dsimp [i₀, j₀] at hv
    have h1 : i + z = i + 0 := by simpa using hv.symm
    exact hz (add_left_cancel h1)
  -- Step 1: Reduce from ampFreeLogZ to the J₁ Ising log-partition function
  have hsplit := (hasDerivAt_ampFreeLogZ_split n Λ K r hr i₀ j₀ hi₀j₀).deriv
  have hF₂_nonneg : 0 ≤ mixedPartialDerivAt
      (if n = 2 then
        fun r' : Λ → ℝ => Real.log (isingZ E
          (fun e => Ksub e * edgeValProd (fun x => qFun (r' x)) e) 0)
      else
        fun r' : Λ → ℝ => Real.log (planarZ E
          (fun e => Ksub e * edgeValProd (fun x => qFun (r' x)) e) 0 0))
      i₀ j₀ r := by
    rcases hn with rfl | rfl
    · simp only [↓reduceIte]
      exact mixedPartial_ising_J2_nonneg E Ksub hKsub_nonneg r hr i₀ j₀ hi₀j₀
    · have h32 : (3 : ℕ) ≠ 2 := by decide
      simp only [h32, ↓reduceIte]
      exact mixedPartial_planar_J2_nonneg E Ksub hKsub_nonneg r hr i₀ j₀ hi₀j₀
  have hF₁_formula := (hasDerivAt_isingFactor_mixed E Ksub id (fun _ => (1 : ℝ))
    (fun s _ _ => hasDerivAt_id s) r hr i₀ j₀ hi₀j₀).deriv
  -- Step 2: Lift P₁ and M to Λ
  have hP₁_in : ∀ x ∈ P₁, i + x ∈ Λ := fun x hx =>
    hiC x (Finset.mem_union_left _ (List.mem_toFinset.mpr hx))
  have hM_in : ∀ x ∈ M, i + x ∈ Λ := fun x hx =>
    hiC x (Finset.mem_union_right _ (List.mem_toFinset.mpr hx))
  let L₁ : List Λ := liftToSub Λ i P₁ hP₁_in
  let L₂ : List Λ := liftToSub Λ i M hM_in
  have hL₁ : L₁ ≠ [] := liftToSub_ne_nil Λ i hP₁ hP₁_in
  have hL₂ : L₂ ≠ [] := liftToSub_ne_nil Λ i hM hM_in
  have hL₁_nodup : L₁.Nodup := liftToSub_nodup Λ i hP₁_nodup hP₁_in
  have hL₂_nodup : L₂.Nodup := liftToSub_nodup Λ i hM_nodup hM_in
  have hL₁_chain : List.IsChain (fun a b : Λ => StepNeighbor a.1 b.1) L₁ :=
    liftToSub_isChain Λ i hP₁_chain hP₁_in
  have hL₂_chain : List.IsChain (fun a b : Λ => StepNeighbor a.1 b.1) L₂ :=
    liftToSub_isChain Λ i hM_chain hM_in
  have hL₁_head : L₁.head hL₁ = i₀ := by
    apply Subtype.ext
    rw [liftToSub_head_val Λ i hP₁ hP₁_in, hP₁_head, add_zero]
  have hL₁_last : L₁.getLast hL₁ = j₀ := by
    apply Subtype.ext
    rw [liftToSub_getLast_val Λ i hP₁ hP₁_in, hP₁_last]
  have hL_disj : ∀ w ∈ L₁, w ∉ L₂ := by
    intro w hw1 hw2
    have hm1 : w.1 ∈ L₁.map Subtype.val := List.mem_map_of_mem hw1
    have hm2 : w.1 ∈ L₂.map Subtype.val := List.mem_map_of_mem hw2
    rw [liftToSub_map_val] at hm1 hm2
    simp only [List.mem_map] at hm1 hm2
    rcases hm1 with ⟨x₁, hx₁, h1⟩
    rcases hm2 with ⟨x₂, hx₂, h2⟩
    have hx_eq : x₁ = x₂ := add_left_cancel (h1.trans h2.symm)
    exact h_disj x₁ hx₁ (hx_eq ▸ hx₂)
  have hL₁_in_Cz : ∀ w ∈ L₁, ∃ x ∈ C_z, w.1 = i + x := by
    intro w hw
    have hm : w.1 ∈ L₁.map Subtype.val := List.mem_map_of_mem hw
    rw [liftToSub_map_val, List.mem_map] at hm
    rcases hm with ⟨x, hx, hval⟩
    exact ⟨x, Finset.mem_union_left _ (List.mem_toFinset.mpr hx), hval.symm⟩
  have hL₂_in_Cz : ∀ w ∈ L₂, ∃ x ∈ C_z, w.1 = i + x := by
    intro w hw
    have hm : w.1 ∈ L₂.map Subtype.val := List.mem_map_of_mem hw
    rw [liftToSub_map_val, List.mem_map] at hm
    rcases hm with ⟨x, hx, hval⟩
    exact ⟨x, Finset.mem_union_right _ (List.mem_toFinset.mpr hx), hval.symm⟩
  have hr_on_Cz : ∀ w : Λ, (∃ x ∈ C_z, w.1 = i + x) → a ≤ r w := by
    rintro w ⟨x, hx, hval⟩
    have hw_eq : w = ⟨i + x, hiC x hx⟩ := Subtype.ext hval
    rw [hw_eq]
    exact hr_cycle x hx
  have hK_on_Cz : ∀ w₁ w₂ : Λ, (∃ x ∈ C_z, w₁.1 = i + x) → (∃ x ∈ C_z, w₂.1 = i + x) →
      StepNeighbor w₁.1 w₂.1 → K_min ≤ Ksub s(w₁, w₂) := by
    rintro w₁ w₂ ⟨x₁, hx₁, hv₁⟩ ⟨x₂, hx₂, hv₂⟩ hstep
    change K_min ≤ K s(w₁.1, w₂.1)
    refine hK_cycle _ (StepNeighbor.mem_internalEdges ?_ ?_ hstep)
    · rw [hv₁]; exact Finset.mem_image_of_mem _ hx₁
    · rw [hv₂]; exact Finset.mem_image_of_mem _ hx₂
  let u₀ : Λ := L₂.head hL₂
  let v₀ : Λ := L₂.getLast hL₂
  let e₁ : Sym2 Λ := s(i₀, u₀)
  let e₂ : Sym2 Λ := s(v₀, j₀)
  have hstep_e₁ : StepNeighbor i₀.1 u₀.1 := by
    dsimp [i₀, u₀, L₂]
    rw [liftToSub_head_val Λ i hM hM_in]
    simpa using StepNeighbor.add_left i h0_u
  have hstep_e₂ : StepNeighbor v₀.1 j₀.1 := by
    dsimp [j₀, v₀, L₂]
    rw [liftToSub_getLast_val Λ i hM hM_in]
    exact StepNeighbor.add_left i hv_z
  have he₁_mem : e₁ ∈ E := StepNeighbor.mem_internalEdgesSub i₀ u₀ hstep_e₁
  have he₂_mem : e₂ ∈ E := StepNeighbor.mem_internalEdgesSub v₀ j₀ hstep_e₂
  -- Step 3: Derivative lower bounds on e₁ and e₂
  have hD1_e₁ : K_min * a ≤ Ksub e₁ * edgeProdD1 id (fun _ => (1 : ℝ)) i₀ r e₁ := by
    have hu₀_ne : u₀ ≠ i₀ := fun h => hstep_e₁.ne (congr_arg Subtype.val h.symm)
    have hd_eq : edgeProdD1 id (fun _ => (1 : ℝ)) i₀ r e₁ = r u₀ := by
      simp [e₁, edgeProdD1, hu₀_ne]
    rw [hd_eq]
    exact mul_le_mul
      (hK_on_Cz i₀ u₀ ⟨0, h0, by simp [i₀]⟩ (hL₂_in_Cz u₀ (List.head_mem hL₂)) hstep_e₁)
      (hr_on_Cz u₀ (hL₂_in_Cz u₀ (List.head_mem hL₂)))
      ha0.le (hKsub_nonneg e₁)
  have hD1_e₂ : K_min * a ≤ Ksub e₂ * edgeProdD1 id (fun _ => (1 : ℝ)) j₀ r e₂ := by
    have hv₀_ne : v₀ ≠ j₀ := fun h => hstep_e₂.ne (congr_arg Subtype.val h)
    have hd_eq : edgeProdD1 id (fun _ => (1 : ℝ)) j₀ r e₂ = r v₀ := by
      simp [e₂, edgeProdD1, hv₀_ne]
    rw [hd_eq]
    exact mul_le_mul
      (hK_on_Cz v₀ j₀ (hL₂_in_Cz v₀ (List.getLast_mem hL₂)) ⟨z, hzC, rfl⟩ hstep_e₂)
      (hr_on_Cz v₀ (hL₂_in_Cz v₀ (List.getLast_mem hL₂)))
      ha0.le (hKsub_nonneg e₂)
  -- Step 4: Overlap lower bound on Cov(e₂, e₁)
  let Z := isingZ E J₁ 0
  have hZ_pos : 0 < Z := isingZ_pos E J₁ 0
  let Cov := isingExpect E J₁ 0 (fun σ => edgeSpin σ e₂ * edgeSpin σ e₁) -
    isingExpect E J₁ 0 (fun σ => edgeSpin σ e₂) *
      isingExpect E J₁ 0 (fun σ => edgeSpin σ e₁)
  obtain ⟨Ae₂, hAe₂⟩ := exists_spinProd_eq_edgeSpin e₂
  obtain ⟨Ae₁, hAe₁⟩ := exists_spinProd_eq_edgeSpin e₁
  let A_ef : Finset Λ := symmDiff Ae₂ Ae₁
  have hA_ef : ∀ σ : Λ → Bool, edgeSpin σ e₂ * edgeSpin σ e₁ = spinProd A_ef σ := by
    intro σ
    rw [hAe₂ σ, hAe₁ σ, spinProd_mul]
  let J_b (b : Λ → Bool) (g : Sym2 Λ) : ℝ := (1 + edgeSpin b g) * J₁ g
  have hJb_nonneg : ∀ (b : Λ → Bool) (g : Sym2 Λ), g ∈ E → 0 ≤ J_b b g := by
    intro b g hg
    refine mul_nonneg ?_ (hJ₁_nonneg g hg)
    rcases edgeSpin_eq_one_or_neg_one b g with h1 | h1 <;> linarith
  let B_good : Finset (Λ → Bool) :=
    Finset.univ.filter (fun b : Λ → Bool => (∀ w ∈ L₁, b w = true) ∧ (∀ w ∈ L₂, b w = false))
  let S_edges : Finset (Sym2 Λ) := listEdges L₁ ∪ listEdges L₂
  have hS_sub : S_edges ⊆ E :=
    Finset.union_subset (listEdges_subset_of_isChain hL₁_chain)
      (listEdges_subset_of_isChain hL₂_chain)
  let J_path (g : Sym2 Λ) : ℝ := if g ∈ S_edges then c₀ else 0
  have hJ_path_nonneg : ∀ g ∈ E, 0 ≤ J_path g := by
    intro g _
    dsimp [J_path]
    split_ifs <;> [exact hc₀_pos.le; exact le_rfl]
  have hlistEdges_J_bound : ∀ {L : List Λ},
      List.IsChain (fun a b : Λ => StepNeighbor a.1 b.1) L →
      (∀ w ∈ L, ∃ x ∈ C_z, w.1 = i + x) →
      ∀ (b : Λ → Bool) (val : Bool), (∀ w ∈ L, b w = val) →
      ∀ g ∈ listEdges L, c₀ ≤ J_b b g := by
    intro L
    induction L with
    | nil => simp [listEdges]
    | cons x xs ih =>
      cases xs with
      | nil => simp [listEdges]
      | cons y rest =>
        intro hch hin b val hb g hg
        rw [List.isChain_cons_cons] at hch
        simp only [listEdges, Finset.mem_insert] at hg
        rcases hg with rfl | hg
        · have hbx : b x = val := hb x List.mem_cons_self
          have hby : b y = val := hb y (List.mem_cons_of_mem x List.mem_cons_self)
          have hspin_b : edgeSpin b s(x, y) = 1 := by
            rw [edgeSpin_mk, hbx, hby, isingSpin_mul_self]
          have hK_xy : K_min ≤ Ksub s(x, y) :=
            hK_on_Cz x y (hin x List.mem_cons_self)
              (hin y (List.mem_cons_of_mem x List.mem_cons_self)) hch.1
          have hrx : a ≤ r x := hr_on_Cz x (hin x List.mem_cons_self)
          have hry : a ≤ r y :=
            hr_on_Cz y (hin y (List.mem_cons_of_mem x List.mem_cons_self))
          have hr_prod : a ^ 2 ≤ edgeValProd r s(x, y) := by
            simp only [edgeValProd, Sym2.lift_mk, sq]
            exact mul_le_mul hrx hry ha0.le (hr x).1.le
          have hJ1_xy : K_min * a ^ 2 ≤ J₁ s(x, y) :=
            mul_le_mul hK_xy hr_prod (by positivity) (hKsub_nonneg _)
          dsimp [J_b, c₀]
          rw [hspin_b]
          linarith
        · exact ih hch.2 (fun w hw => hin w (List.mem_cons_of_mem x hw)) b val
            (fun w hw => hb w (List.mem_cons_of_mem x hw)) g hg
  have hpath_expect : isingExpect E J_path 0 (spinProd A_ef) = th ^ m_len := by
    have henergy_eq : ∀ σ : Λ → Bool,
        isingEnergy E J_path 0 σ = ∑ g ∈ S_edges, c₀ * edgeSpin σ g := by
      intro σ
      simp only [isingEnergy, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, J_path,
        ite_mul, ← Finset.sum_filter]
      have hfilt : E.filter (fun g => g ∈ S_edges) = S_edges :=
        Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hS_sub)
      rw [hfilt]
    have hobs_eq : ∀ σ : Λ → Bool,
        spinProd A_ef σ =
          (isingSpin (σ (L₁.head hL₁)) * isingSpin (σ (L₁.getLast hL₁))) *
            (isingSpin (σ (L₂.head hL₂)) * isingSpin (σ (L₂.getLast hL₂))) := by
      intro σ
      rw [← hA_ef σ, hL₁_head, hL₁_last]
      dsimp [e₁, e₂, u₀, v₀]
      rw [edgeSpin_mk, edgeSpin_mk]
      ring
    have hexp_unfold : isingExpect E J_path 0 (spinProd A_ef) =
        (∑ σ : Λ → Bool,
          Real.exp (∑ g ∈ listEdges L₁ ∪ listEdges L₂, c₀ * edgeSpin σ g) *
            ((isingSpin (σ (L₁.head hL₁)) * isingSpin (σ (L₁.getLast hL₁))) *
              (isingSpin (σ (L₂.head hL₂)) * isingSpin (σ (L₂.getLast hL₂))))) /
        (∑ σ : Λ → Bool,
          Real.exp (∑ g ∈ listEdges L₁ ∪ listEdges L₂, c₀ * edgeSpin σ g)) := by
      simp only [isingExpect, isingZ, isingWeight, henergy_eq, hobs_eq, S_edges]
    rw [hexp_unfold]
    have hpeel1 := path_peel_expect c₀ (listEdges L₂)
      (fun σ => isingSpin (σ (L₂.head hL₂)) * isingSpin (σ (L₂.getLast hL₂)))
      L₁ hL₁ hL₁_nodup
      (fun w hw g hg hwg => hL_disj w hw (mem_of_mem_listEdges hg w hwg))
      (fun w hw σ b => by
        have h1 : L₂.head hL₂ ≠ w := fun h => hL_disj w hw (h ▸ List.head_mem hL₂)
        have h2 : L₂.getLast hL₂ ≠ w := fun h => hL_disj w hw (h ▸ List.getLast_mem hL₂)
        rw [Function.update_of_ne h1, Function.update_of_ne h2])
    dsimp only at hpeel1
    rw [hpeel1]
    have hpeel2 := path_peel_expect c₀ ∅ (fun _ => (1 : ℝ)) L₂ hL₂ hL₂_nodup
      (fun _ _ _ hg => by simp at hg)
      (fun _ _ _ _ => rfl)
    dsimp only at hpeel2
    have hpeel2' :
        (∑ σ : Λ → Bool,
          Real.exp (∑ g ∈ listEdges L₂, c₀ * edgeSpin σ g) *
            (isingSpin (σ (L₂.head hL₂)) * isingSpin (σ (L₂.getLast hL₂)))) /
        (∑ σ : Λ → Bool, Real.exp (∑ g ∈ listEdges L₂, c₀ * edgeSpin σ g)) =
        th ^ (L₂.length - 1) := by
      have hnonempty : (0 : ℝ) < ∑ _σ : Λ → Bool, Real.exp 0 :=
        Finset.sum_pos (fun _ _ => Real.exp_pos 0) Finset.univ_nonempty
      simpa [div_self hnonempty.ne'] using hpeel2
    rw [hpeel2', ← pow_add, liftToSub_length, liftToSub_length]
  have hcov_overlap : 4 * th ^ m_len * (∑ b ∈ B_good, isingZ E (J_b b) 0) ≤
      2 * Z ^ 2 * Cov := by
    dsimp [Cov, Z]
    rw [ising_cov_overlap_eq E J₁ e₁ e₂]
    have hb_term_nonneg : ∀ b : Λ → Bool,
        0 ≤ (1 - edgeSpin b e₂) * (1 - edgeSpin b e₁) *
          (∑ σ : Λ → Bool, isingWeight E (J_b b) 0 σ * (edgeSpin σ e₂ * edgeSpin σ e₁)) := by
      intro b
      have h1 : 0 ≤ 1 - edgeSpin b e₂ := by
        rcases edgeSpin_eq_one_or_neg_one b e₂ with h | h <;> linarith
      have h2 : 0 ≤ 1 - edgeSpin b e₁ := by
        rcases edgeSpin_eq_one_or_neg_one b e₁ with h | h <;> linarith
      have h3 : 0 ≤ ∑ σ : Λ → Bool,
          isingWeight E (J_b b) 0 σ * (edgeSpin σ e₂ * edgeSpin σ e₁) := by
        simp_rw [hA_ef]
        exact sum_isingWeight_mul_spinProd_nonneg E (J_b b) 0 (hJb_nonneg b) (fun _ => le_rfl) A_ef
      exact mul_nonneg (mul_nonneg h1 h2) h3
    have hsub : (∑ b ∈ B_good, (1 - edgeSpin b e₂) * (1 - edgeSpin b e₁) *
        (∑ σ : Λ → Bool, isingWeight E (J_b b) 0 σ * (edgeSpin σ e₂ * edgeSpin σ e₁))) ≤
        ∑ b : Λ → Bool, (1 - edgeSpin b e₂) * (1 - edgeSpin b e₁) *
          (∑ σ : Λ → Bool, isingWeight E (J_b b) 0 σ * (edgeSpin σ e₂ * edgeSpin σ e₁)) :=
      Finset.sum_le_univ_sum_of_nonneg hb_term_nonneg
    refine le_trans ?_ hsub
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun b hb => ?_)
    simp only [B_good, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    have hbi₀ : b i₀ = true := hb.1 i₀ (hL₁_head ▸ List.head_mem hL₁)
    have hbj₀ : b j₀ = true := hb.1 j₀ (hL₁_last ▸ List.getLast_mem hL₁)
    have hbu₀ : b u₀ = false := hb.2 u₀ (List.head_mem hL₂)
    have hbv₀ : b v₀ = false := hb.2 v₀ (List.getLast_mem hL₂)
    have hbe₁ : 1 - edgeSpin b e₁ = 2 := by
      simp [e₁, edgeSpin_mk, hbi₀, hbu₀, isingSpin]; norm_num
    have hbe₂ : 1 - edgeSpin b e₂ = 2 := by
      simp [e₂, edgeSpin_mk, hbv₀, hbj₀, isingSpin]; norm_num
    rw [hbe₁, hbe₂]
    have hJb_ge_path : ∀ g ∈ E, J_path g ≤ J_b b g := by
      intro g hg
      dsimp [J_path]
      split_ifs with hgS
      · rcases Finset.mem_union.mp hgS with hg1 | hg2
        · exact hlistEdges_J_bound hL₁_chain hL₁_in_Cz b true hb.1 g hg1
        · exact hlistEdges_J_bound hL₂_chain hL₂_in_Cz b false hb.2 g hg2
      · exact hJb_nonneg b g hg
    have hmono := isingExpect_mono_J E J_path (J_b b) hJ_path_nonneg hJb_ge_path A_ef
    rw [hpath_expect] at hmono
    have hZ_b_pos : 0 < isingZ E (J_b b) 0 := isingZ_pos E (J_b b) 0
    have hsum_ge : th ^ m_len * isingZ E (J_b b) 0 ≤
        ∑ σ : Λ → Bool, isingWeight E (J_b b) 0 σ * (edgeSpin σ e₂ * edgeSpin σ e₁) := by
      simp_rw [hA_ef]
      exact (le_div_iff₀ hZ_b_pos).mp hmono
    linarith
  -- Step 5: Lower bound ∑_{b ∈ B_good} isingZ E (J_b b) 0 via two prescribed single replicas
  let W : Finset Λ := L₁.toFinset ∪ L₂.toFinset
  have hW_card : W.card ≤ C_z.card := by
    let f_back (w : Λ) : Site d := w.1 - i
    have hmaps : Set.MapsTo f_back (W : Set Λ) (C_z : Set (Site d)) := by
      intro w hw
      simp only [W, Finset.mem_coe, Finset.mem_union, List.mem_toFinset] at hw
      rcases hw with hw | hw
      · rcases hL₁_in_Cz w hw with ⟨x, hx, hval⟩
        dsimp [f_back]
        rw [hval, add_sub_cancel_left]
        exact hx
      · rcases hL₂_in_Cz w hw with ⟨x, hx, hval⟩
        dsimp [f_back]
        rw [hval, add_sub_cancel_left]
        exact hx
    have hinj : (W : Set Λ).InjOn f_back := fun w₁ _ w₂ _ h =>
      Subtype.ext (sub_left_inj.mp h)
    exact Finset.card_le_card_of_injOn f_back hmaps hinj
  let τ₁ : Λ → Bool := fun _ => true
  let τ₂ : Λ → Bool := fun w => decide (w ∈ L₁)
  let S₁ : Finset (Λ → Bool) := Finset.univ.filter (fun σ => ∀ w ∈ W, σ w = τ₁ w)
  let S₂ : Finset (Λ → Bool) := Finset.univ.filter (fun σ' => ∀ w ∈ W, σ' w = τ₂ w)
  have hB_good_sum : (∑ σ ∈ S₁, isingWeight E J₁ 0 σ) * (∑ σ' ∈ S₂, isingWeight E J₁ 0 σ') ≤
      ∑ b ∈ B_good, isingZ E (J_b b) 0 := by
    have hprod_sum : (∑ b ∈ B_good, isingZ E (J_b b) 0) =
        ∑ q ∈ (Finset.univ : Finset (Λ → Bool)) ×ˢ B_good,
          isingWeight E J₁ 0 q.1 * isingWeight E J₁ 0 (flipByOverlap q.2 q.1) := by
      rw [Finset.sum_product_right]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      simp only [isingZ]
      refine Finset.sum_congr rfl (fun σ _ => (isingWeight_mul_flipByOverlap E J₁ b σ).symm)
    have himg_sub : (S₁ ×ˢ S₂).image overlapEquiv ⊆
        (Finset.univ : Finset (Λ → Bool)) ×ˢ B_good := by
      intro q hq
      simp only [Finset.mem_image, Finset.mem_product, Prod.exists] at hq
      rcases hq with ⟨σ, σ', ⟨hσ, hσ'⟩, rfl⟩
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hσ hσ'
      simp only [Finset.mem_product, Finset.mem_univ, true_and, B_good, Finset.mem_filter]
      refine ⟨fun w hw => ?_, fun w hw => ?_⟩
      · have hwW : w ∈ W := Finset.mem_union_left _ (List.mem_toFinset.mpr hw)
        have h1 := hσ w hwW
        have h2 := hσ' w hwW
        simp [overlapEquiv, τ₁, τ₂, hw] at h1 h2 ⊢
        simp [h1, h2]
      · have hwW : w ∈ W := Finset.mem_union_right _ (List.mem_toFinset.mpr hw)
        have hw_not_L₁ : w ∉ L₁ := fun h => hL_disj w h hw
        have h1 := hσ w hwW
        have h2 := hσ' w hwW
        simp [overlapEquiv, τ₁, τ₂, hw_not_L₁] at h1 h2 ⊢
        simp [h1, h2]
    rw [hprod_sum]
    calc (∑ σ ∈ S₁, isingWeight E J₁ 0 σ) * (∑ σ' ∈ S₂, isingWeight E J₁ 0 σ')
        = ∑ p ∈ S₁ ×ˢ S₂, isingWeight E J₁ 0 p.1 * isingWeight E J₁ 0 p.2 := by
            rw [Finset.sum_mul_sum, Finset.sum_product]
      _ = ∑ q ∈ (S₁ ×ˢ S₂).image overlapEquiv,
            isingWeight E J₁ 0 q.1 * isingWeight E J₁ 0 (flipByOverlap q.2 q.1) := by
            rw [Finset.sum_image (fun _ _ _ _ h => overlapEquiv.injective h)]
            refine Finset.sum_congr rfl (fun p _ => ?_)
            have hinv : flipByOverlap (overlapEquiv p).2 (overlapEquiv p).1 = p.2 :=
              congr_arg Prod.snd (overlapEquiv.symm_apply_apply p)
            rw [hinv]
            rfl
      _ ≤ ∑ q ∈ (Finset.univ : Finset (Λ → Bool)) ×ˢ B_good,
            isingWeight E J₁ 0 q.1 * isingWeight E J₁ 0 (flipByOverlap q.2 q.1) :=
            Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun q _ _ =>
              mul_nonneg (isingWeight_pos E J₁ 0 q.1).le (isingWeight_pos E J₁ 0 _).le)
  have hS₁_lb : Z ≤ M_deg ^ C_z.card * ∑ σ ∈ S₁, isingWeight E J₁ 0 σ := by
    calc Z ≤ M_deg ^ W.card * ∑ σ ∈ S₁, isingWeight E J₁ 0 σ :=
            ising_prescribed_spins_lower_bound Λ J₁ K_max hK_max_pos.le hJ₁_upper τ₁ W
      _ ≤ M_deg ^ C_z.card * ∑ σ ∈ S₁, isingWeight E J₁ 0 σ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM_deg_ge_one hW_card)
              (Finset.sum_nonneg (fun σ _ => (isingWeight_pos E J₁ 0 σ).le))
  have hS₂_lb : Z ≤ M_deg ^ C_z.card * ∑ σ' ∈ S₂, isingWeight E J₁ 0 σ' := by
    calc Z ≤ M_deg ^ W.card * ∑ σ' ∈ S₂, isingWeight E J₁ 0 σ' :=
            ising_prescribed_spins_lower_bound Λ J₁ K_max hK_max_pos.le hJ₁_upper τ₂ W
      _ ≤ M_deg ^ C_z.card * ∑ σ' ∈ S₂, isingWeight E J₁ 0 σ' :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM_deg_ge_one hW_card)
              (Finset.sum_nonneg (fun σ' _ => (isingWeight_pos E J₁ 0 σ').le))
  have hZ2_lb : Z ^ 2 ≤ (M_deg ^ C_z.card) ^ 2 * ∑ b ∈ B_good, isingZ E (J_b b) 0 := by
    calc Z ^ 2 = Z * Z := sq Z
      _ ≤ (M_deg ^ C_z.card * ∑ σ ∈ S₁, isingWeight E J₁ 0 σ) *
            (M_deg ^ C_z.card * ∑ σ' ∈ S₂, isingWeight E J₁ 0 σ') :=
          mul_le_mul hS₁_lb hS₂_lb hZ_pos.le
            (mul_nonneg (by positivity)
              (Finset.sum_nonneg (fun σ _ => (isingWeight_pos E J₁ 0 σ).le)))
      _ = (M_deg ^ C_z.card) ^ 2 *
            ((∑ σ ∈ S₁, isingWeight E J₁ 0 σ) * (∑ σ' ∈ S₂, isingWeight E J₁ 0 σ')) := by ring
      _ ≤ (M_deg ^ C_z.card) ^ 2 * ∑ b ∈ B_good, isingZ E (J_b b) 0 :=
          mul_le_mul_of_nonneg_left hB_good_sum (by positivity)
  have hCov_lb : 2 * th ^ m_len / ((M_deg ^ C_z.card) ^ 2) ≤ Cov := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (M_deg ^ C_z.card) ^ 2)]
    have hmul : 2 * th ^ m_len * Z ^ 2 ≤ Cov * (M_deg ^ C_z.card) ^ 2 * Z ^ 2 := by
      calc 2 * th ^ m_len * Z ^ 2
          ≤ 2 * th ^ m_len * ((M_deg ^ C_z.card) ^ 2 * ∑ b ∈ B_good, isingZ E (J_b b) 0) :=
            mul_le_mul_of_nonneg_left hZ2_lb (by positivity)
        _ = ((M_deg ^ C_z.card) ^ 2 / 2) *
              (4 * th ^ m_len * ∑ b ∈ B_good, isingZ E (J_b b) 0) := by ring
        _ ≤ ((M_deg ^ C_z.card) ^ 2 / 2) * (2 * Z ^ 2 * Cov) :=
            mul_le_mul_of_nonneg_left hcov_overlap (by positivity)
        _ = Cov * (M_deg ^ C_z.card) ^ 2 * Z ^ 2 := by ring
    exact le_of_mul_le_mul_right hmul (pow_pos hZ_pos 2)
  -- Step 6: Assemble the single (e₂, e₁) term in mixedPartialDerivAt
  have hsingle : c ≤
      Cov * (Ksub e₁ * edgeProdD1 id (fun _ => (1 : ℝ)) i₀ r e₁) *
        (Ksub e₂ * edgeProdD1 id (fun _ => (1 : ℝ)) j₀ r e₂) := by
    have hprod_D1 : (K_min * a) ^ 2 ≤
        (Ksub e₁ * edgeProdD1 id (fun _ => (1 : ℝ)) i₀ r e₁) *
          (Ksub e₂ * edgeProdD1 id (fun _ => (1 : ℝ)) j₀ r e₂) := by
      rw [sq]
      exact mul_le_mul hD1_e₁ hD1_e₂ (by positivity)
        (le_trans (by positivity) hD1_e₁)
    have hCov_nonneg : 0 ≤ Cov := le_trans (by positivity) hCov_lb
    calc c = (2 * th ^ m_len / ((M_deg ^ C_z.card) ^ 2)) * (K_min * a) ^ 2 := rfl
      _ ≤ Cov * ((Ksub e₁ * edgeProdD1 id (fun _ => (1 : ℝ)) i₀ r e₁) *
            (Ksub e₂ * edgeProdD1 id (fun _ => (1 : ℝ)) j₀ r e₂)) :=
          mul_le_mul hCov_lb hprod_D1 (by positivity) hCov_nonneg
      _ = Cov * (Ksub e₁ * edgeProdD1 id (fun _ => (1 : ℝ)) i₀ r e₁) *
            (Ksub e₂ * edgeProdD1 id (fun _ => (1 : ℝ)) j₀ r e₂) := by ring
  have hF₁_lb : c ≤ mixedPartialDerivAt
      (fun r' : Λ → ℝ => Real.log (isingZ E (fun e => Ksub e * edgeValProd r' e) 0)) i₀ j₀ r := by
    change c ≤ deriv _ (r i₀)
    dsimp only [id] at hF₁_formula
    rw [hF₁_formula]
    have hfirst_nonneg : 0 ≤ ∑ e ∈ E,
        isingExpect E J₁ 0 (fun σ => edgeSpin σ e) *
          (Ksub e * edgeProdD2 (fun _ => (1 : ℝ)) i₀ j₀ r e) :=
      Finset.sum_nonneg (fun e _ =>
        mul_nonneg (ising_edgeSpin_mean_nonneg E J₁ hJ₁_nonneg e)
          (mul_nonneg (hKsub_nonneg e)
            (edgeProdD2_nonneg (fun _ => (1 : ℝ)) i₀ j₀ r (by norm_num) e)))
    have hterm_nonneg : ∀ e₂' ∈ E, ∀ e₁' ∈ E,
        0 ≤ (isingExpect E J₁ 0 (fun σ => edgeSpin σ e₂' * edgeSpin σ e₁') -
              isingExpect E J₁ 0 (fun σ => edgeSpin σ e₂') *
                isingExpect E J₁ 0 (fun σ => edgeSpin σ e₁')) *
            (Ksub e₁' * edgeProdD1 id (fun _ => (1 : ℝ)) i₀ r e₁') *
            (Ksub e₂' * edgeProdD1 id (fun _ => (1 : ℝ)) j₀ r e₂') := by
      intro e₂' _ e₁' _
      refine mul_nonneg (mul_nonneg (ising_edgeSpin_cov_nonneg E J₁ hJ₁_nonneg e₂' e₁') ?_) ?_
      · exact mul_nonneg (hKsub_nonneg e₁')
          (edgeProdD1_nonneg id (fun _ => (1 : ℝ)) i₀ r (fun x => (hr x).1.le) zero_le_one e₁')
      · exact mul_nonneg (hKsub_nonneg e₂')
          (edgeProdD1_nonneg id (fun _ => (1 : ℝ)) j₀ r (fun x => (hr x).1.le) zero_le_one e₂')
    have hdouble_lb : Cov * (Ksub e₁ * edgeProdD1 id (fun _ => (1 : ℝ)) i₀ r e₁) *
        (Ksub e₂ * edgeProdD1 id (fun _ => (1 : ℝ)) j₀ r e₂) ≤
        ∑ e₂' ∈ E, ∑ e₁' ∈ E,
          (isingExpect E J₁ 0 (fun σ => edgeSpin σ e₂' * edgeSpin σ e₁') -
            isingExpect E J₁ 0 (fun σ => edgeSpin σ e₂') *
              isingExpect E J₁ 0 (fun σ => edgeSpin σ e₁')) *
          (Ksub e₁' * edgeProdD1 id (fun _ => (1 : ℝ)) i₀ r e₁') *
          (Ksub e₂' * edgeProdD1 id (fun _ => (1 : ℝ)) j₀ r e₂') := by
      calc Cov * (Ksub e₁ * edgeProdD1 id (fun _ => (1 : ℝ)) i₀ r e₁) *
              (Ksub e₂ * edgeProdD1 id (fun _ => (1 : ℝ)) j₀ r e₂)
          ≤ ∑ e₁' ∈ E,
              (isingExpect E J₁ 0 (fun σ => edgeSpin σ e₂ * edgeSpin σ e₁') -
                isingExpect E J₁ 0 (fun σ => edgeSpin σ e₂) *
                  isingExpect E J₁ 0 (fun σ => edgeSpin σ e₁')) *
              (Ksub e₁' * edgeProdD1 id (fun _ => (1 : ℝ)) i₀ r e₁') *
              (Ksub e₂ * edgeProdD1 id (fun _ => (1 : ℝ)) j₀ r e₂) :=
            Finset.single_le_sum (fun e₁' he₁' => hterm_nonneg e₂ he₂_mem e₁' he₁') he₁_mem
        _ ≤ ∑ e₂' ∈ E, ∑ e₁' ∈ E,
              (isingExpect E J₁ 0 (fun σ => edgeSpin σ e₂' * edgeSpin σ e₁') -
                isingExpect E J₁ 0 (fun σ => edgeSpin σ e₂') *
                  isingExpect E J₁ 0 (fun σ => edgeSpin σ e₁')) *
              (Ksub e₁' * edgeProdD1 id (fun _ => (1 : ℝ)) i₀ r e₁') *
              (Ksub e₂' * edgeProdD1 id (fun _ => (1 : ℝ)) j₀ r e₂') :=
            Finset.single_le_sum
              (fun e₂' he₂' => Finset.sum_nonneg (fun e₁' he₁' => hterm_nonneg e₂' he₂' e₁' he₁'))
              he₂_mem
    have hJ₁_eq : (fun e => Ksub e * edgeValProd (fun x => r x) e) = J₁ := rfl
    rw [hJ₁_eq]
    linarith
  change c ≤ deriv (fun s => partialDerivAt (ampFreeLogZ n Λ K) j₀ (Function.update r i₀ s)) (r i₀)
  rw [hsplit]
  linarith

/-! ### Private Helpers: Telescoping Grid & Double 1D Mean Value Theorem (Part 3) -/

private lemma sum_range_telescope (f : ℕ → ℝ) (m : ℕ) :
    (∑ k ∈ Finset.range m, (f (k + 1) - f k)) = f m - f 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma rect_double_mvt {d : ℕ} (n : ℕ) (Λ : Finset (Site d)) (K : Sym2 (Site d) → ℝ)
    (Rmin Rmax r₀ : Λ → ℝ)
    (hRmin : ∀ w : Λ, 0 < Rmin w) (hRmax : ∀ w : Λ, Rmax w < 1)
    (hr₀ : ∀ w : Λ, Rmin w ≤ r₀ w ∧ r₀ w ≤ Rmax w)
    (i j : Λ) (hij : i ≠ j) (ai bj : ℝ) (hai : 0 < ai) (hbj : 0 < bj)
    (hai_ub : r₀ i + ai ≤ Rmax i) (hbj_ub : r₀ j + bj ≤ Rmax j) :
    ∃ r₂ : Λ → ℝ,
      (∀ w : Λ, Rmin w ≤ r₂ w ∧ r₂ w ≤ Rmax w) ∧
      ampFreeLogZ n Λ K (Function.update (Function.update r₀ i (r₀ i + ai)) j (r₀ j + bj)) -
        ampFreeLogZ n Λ K (Function.update r₀ j (r₀ j + bj)) -
        (ampFreeLogZ n Λ K (Function.update r₀ i (r₀ i + ai)) - ampFreeLogZ n Λ K r₀) =
        ai * bj * mixedPartialDerivAt (ampFreeLogZ n Λ K) i j r₂ := by
  let F := ampFreeLogZ n Λ K
  let rA := Function.update r₀ i (r₀ i + ai)
  have hrA_bounds : ∀ w : Λ, Rmin w ≤ rA w ∧ rA w ≤ Rmax w := by
    intro w
    by_cases hwi : w = i
    · subst hwi
      simp only [rA, Function.update_self]
      exact ⟨by linarith [(hr₀ w).1], hai_ub⟩
    · simpa [rA, Function.update_of_ne hwi] using hr₀ w
  have hin_open : ∀ r' : Λ → ℝ, (∀ w : Λ, Rmin w ≤ r' w ∧ r' w ≤ Rmax w) →
      ∀ w : Λ, 0 < r' w ∧ r' w < 1 := fun r' hr' w =>
    ⟨lt_of_lt_of_le (hRmin w) (hr' w).1, lt_of_le_of_lt (hr' w).2 (hRmax w)⟩
  let ψ (t : ℝ) : ℝ := F (Function.update rA j t) - F (Function.update r₀ j t)
  let ψ' (t : ℝ) : ℝ :=
    partialDerivAt F j (Function.update rA j t) - partialDerivAt F j (Function.update r₀ j t)
  have hψ_deriv : ∀ t ∈ Set.Icc (r₀ j) (r₀ j + bj), HasDerivAt ψ (ψ' t) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le (hRmin j) (le_trans (hr₀ j).1 ht.1)
    have ht1 : t < 1 := lt_of_le_of_lt (le_trans ht.2 hbj_ub) (hRmax j)
    have hd1 : HasDerivAt (fun u => F (Function.update rA j u))
        (partialDerivAt F j (Function.update rA j t)) t := by
      have hd := (differentiableAt_ampFreeLogZ_coord n Λ K (Function.update rA j t)
        (update_mem_Ioo (hin_open rA hrA_bounds) j ⟨ht0, ht1⟩) j).hasDerivAt
      simpa only [partialDerivAt, Function.update_idem, Function.update_self] using hd
    have hd0 : HasDerivAt (fun u => F (Function.update r₀ j u))
        (partialDerivAt F j (Function.update r₀ j t)) t := by
      have hd := (differentiableAt_ampFreeLogZ_coord n Λ K (Function.update r₀ j t)
        (update_mem_Ioo (hin_open r₀ hr₀) j ⟨ht0, ht1⟩) j).hasDerivAt
      simpa only [partialDerivAt, Function.update_idem, Function.update_self] using hd
    exact hd1.fun_sub hd0
  have hψ_cont : ContinuousOn ψ (Set.Icc (r₀ j) (r₀ j + bj)) := fun t ht =>
    (hψ_deriv t ht).continuousAt.continuousWithinAt
  obtain ⟨t_star, ht_star, hslope_t⟩ := exists_hasDerivAt_eq_slope ψ ψ' (by linarith : r₀ j < r₀ j + bj)
    hψ_cont (fun t ht => hψ_deriv t ⟨ht.1.le, ht.2.le⟩)
  let r₁ := Function.update r₀ j t_star
  have hr₁_bounds : ∀ w : Λ, Rmin w ≤ r₁ w ∧ r₁ w ≤ Rmax w := by
    intro w
    by_cases hwj : w = j
    · subst hwj
      simp only [r₁, Function.update_self]
      exact ⟨le_trans (hr₀ w).1 ht_star.1.le, le_trans ht_star.2.le hbj_ub⟩
    · simpa [r₁, Function.update_of_ne hwj] using hr₀ w
  have hr₁_i : r₁ i = r₀ i := Function.update_of_ne hij t_star r₀
  have hupdate_comm : Function.update rA j t_star = Function.update r₁ i (r₁ i + ai) := by
    rw [hr₁_i]
    exact Function.update_comm hij (r₀ i + ai) t_star r₀
  let η (s : ℝ) : ℝ := partialDerivAt F j (Function.update r₁ i s)
  let η' (s : ℝ) : ℝ := mixedPartialDerivAt F i j (Function.update r₁ i s)
  have hη_deriv : ∀ s ∈ Set.Icc (r₁ i) (r₁ i + ai), HasDerivAt η (η' s) s := by
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le (hRmin i) (le_trans (hr₁_bounds i).1 hs.1)
    have hs1 : s < 1 := by
      rw [hr₁_i] at hs
      exact lt_of_le_of_lt (le_trans hs.2 hai_ub) (hRmax i)
    have hd := (hasDerivAt_ampFreeLogZ_split n Λ K (Function.update r₁ i s)
      (update_mem_Ioo (hin_open r₁ hr₁_bounds) i ⟨hs0, hs1⟩) i j hij).differentiableAt.hasDerivAt
    simpa only [η, η', mixedPartialDerivAt, partialDerivAt, Function.update_idem,
      Function.update_self] using hd
  have hη_cont : ContinuousOn η (Set.Icc (r₁ i) (r₁ i + ai)) := fun s hs =>
    (hη_deriv s hs).continuousAt.continuousWithinAt
  obtain ⟨s_star, hs_star, hslope_s⟩ := exists_hasDerivAt_eq_slope η η'
    (by linarith : r₁ i < r₁ i + ai) hη_cont (fun s hs => hη_deriv s ⟨hs.1.le, hs.2.le⟩)
  let r₂ := Function.update r₁ i s_star
  refine ⟨r₂, ?_, ?_⟩
  · intro w
    by_cases hwi : w = i
    · subst hwi
      simp only [r₂, Function.update_self]
      refine ⟨le_trans (hr₁_bounds w).1 hs_star.1.le, ?_⟩
      have hub : s_star < r₀ w + ai := by rw [← hr₁_i]; exact hs_star.2
      exact le_trans hub.le hai_ub
    · simpa [r₂, Function.update_of_ne hwi] using hr₁_bounds w
  · have hψ_diff : ψ (r₀ j + bj) - ψ (r₀ j) =
        F (Function.update (Function.update r₀ i (r₀ i + ai)) j (r₀ j + bj)) -
          F (Function.update r₀ j (r₀ j + bj)) -
          (F (Function.update r₀ i (r₀ i + ai)) - F r₀) := by
      dsimp [ψ, rA]
      have hrAj : Function.update r₀ i (r₀ i + ai) j = r₀ j :=
        Function.update_of_ne hij.symm (r₀ i + ai) r₀
      have h1 : Function.update (Function.update r₀ i (r₀ i + ai)) j (r₀ j) =
          Function.update r₀ i (r₀ i + ai) := by
        rw [← hrAj, Function.update_eq_self]
      have h0 : Function.update r₀ j (r₀ j) = r₀ := Function.update_eq_self j r₀
      rw [h1, h0]
    have hη_diff : η (r₁ i + ai) - η (r₁ i) = ψ' t_star := by
      dsimp [η, ψ', r₁]
      rw [hupdate_comm, Function.update_eq_self i r₁]
    have ht_eq : ψ (r₀ j + bj) - ψ (r₀ j) = bj * ψ' t_star := by
      have hbj_ne : (r₀ j + bj) - r₀ j ≠ 0 := by linarith
      have h := (eq_div_iff hbj_ne).mp hslope_t
      linarith
    have hs_eq : η (r₁ i + ai) - η (r₁ i) = ai * η' s_star := by
      have hai_ne : (r₁ i + ai) - r₁ i ≠ 0 := by linarith
      have h := (eq_div_iff hai_ne).mp hslope_s
      linarith
    rw [← hψ_diff, ht_eq, ← hη_diff, hs_eq]
    dsimp [η', r₂]
    ring

/-- **Integrated Supermodularity Lower Bound (Section 3 & Section 5 `S28`)**:
For `d ≥ 2`, `n ∈ {2, 3}`, `z ≠ 0`, `C_z` and `c > 0` as above, and any `R, T : Λ → ℝ` in
`(0, 1)^Λ`, the supermodularity increment
`H_Λ(R ∨ T) + H_Λ(R ∧ T) - H_Λ(R) - H_Λ(T)` is bounded below by `c` times the sum of
`(R_i - T_i)_+ * (T_{i+z} - R_{i+z})_+` over all `i` with `i + C_z ⊆ Λ`, `K ≥ K_min` on
`i + C_z`, and `min(R_x, T_x) ≥ a` on `i + C_z`. -/
theorem strictInteraction_supermod_lower_bound
    (d n : ℕ) (hd : 2 ≤ d) (hn : n = 2 ∨ n = 3)
    (z : Site d) (hz : z ≠ 0) :
    ∃ (C_z : Finset (Site d)) (h0 : (0 : Site d) ∈ C_z) (hzC : z ∈ C_z),
    ∀ (a K_min K_max : ℝ), 0 < a → a < 1 → 0 < K_min → K_min ≤ K_max →
      ∃ c : ℝ, 0 < c ∧
      ∀ (Λ : Finset (Site d)) (K : Sym2 (Site d) → ℝ)
        (hK_nonneg : ∀ e, 0 ≤ K e) (hK_upper : ∀ e, K e ≤ K_max)
        (R T : Λ → ℝ)
        (hR : ∀ x : Λ, 0 < R x ∧ R x < 1)
        (hT : ∀ x : Λ, 0 < T x ∧ T x < 1),
        let Rmax : Λ → ℝ := fun x => max (R x) (T x)
        let Rmin : Λ → ℝ := fun x => min (R x) (T x)
        c * (∑ i ∈ Λ,
          if hgood : ∃ (hiC : ∀ x ∈ C_z, i + x ∈ Λ),
                     (∀ e ∈ internalEdges (C_z.image (fun x => i + x)), K_min ≤ K e) ∧
                     (∀ (x : Site d) (hx : x ∈ C_z), a ≤ Rmin ⟨i + x, hiC x hx⟩)
          then max (R ⟨i, by simpa using hgood.choose 0 h0⟩ -
                    T ⟨i, by simpa using hgood.choose 0 h0⟩) 0 *
               max (T ⟨i + z, hgood.choose z hzC⟩ -
                    R ⟨i + z, hgood.choose z hzC⟩) 0
          else 0) ≤
          ampFreeLogZ n Λ K Rmax + ampFreeLogZ n Λ K Rmin -
            ampFreeLogZ n Λ K R - ampFreeLogZ n Λ K T := by
  obtain ⟨C_z, h0, hzC, hcycle⟩ := strictInteraction_mixedDeriv_pos_on_cycle d n hd hn z hz
  refine ⟨C_z, h0, hzC, ?_⟩
  intro a K_min K_max ha0 ha1 hK_min hK_le
  obtain ⟨c, hc_pos, hc_bound⟩ := hcycle a K_min K_max ha0 ha1 hK_min hK_le
  refine ⟨c, hc_pos, ?_⟩
  intro Λ K hK_nonneg hK_upper R T hR hT Rmax Rmin
  let F := ampFreeLogZ n Λ K
  let A (x : Λ) : ℝ := max (R x - T x) 0
  let B (x : Λ) : ℝ := max (T x - R x) 0
  have hA_nonneg : ∀ x : Λ, 0 ≤ A x := fun _ => le_max_right _ _
  have hB_nonneg : ∀ x : Λ, 0 ≤ B x := fun _ => le_max_right _ _
  have hRmin_pos : ∀ x : Λ, 0 < Rmin x := fun x => lt_min (hR x).1 (hT x).1
  have hRmax_lt : ∀ x : Λ, Rmax x < 1 := fun x => max_lt (hR x).2 (hT x).2
  have hRmin_add_A : ∀ x : Λ, Rmin x + A x = R x := by
    intro x; simp only [Rmin, A, min_def, max_def]; split_ifs <;> linarith
  have hRmin_add_B : ∀ x : Λ, Rmin x + B x = T x := by
    intro x; simp only [Rmin, B, min_def, max_def]; split_ifs <;> linarith
  have hRmin_add_AB : ∀ x : Λ, Rmin x + A x + B x = Rmax x := by
    intro x; simp only [Rmin, Rmax, A, B, min_def, max_def]; split_ifs <;> linarith
  have hAB_disj : ∀ x : Λ, A x = 0 ∨ B x = 0 := by
    intro x
    by_cases hle : R x ≤ T x
    · left; exact max_eq_right (by linarith)
    · right; exact max_eq_right (by linarith)
  let N := Fintype.card Λ
  let idx : Λ ≃ Fin N := Fintype.equivFin Λ
  let q (k l : ℕ) (w : Λ) : ℝ :=
    Rmin w + (if (idx w).val < k then A w else 0) + (if (idx w).val < l then B w else 0)
  have hq_bounds : ∀ (k l : ℕ) (w : Λ), Rmin w ≤ q k l w ∧ q k l w ≤ Rmax w := by
    intro k l w
    have h1 : 0 ≤ (if (idx w).val < k then A w else 0) := by
      split_ifs <;> [exact hA_nonneg w; exact le_rfl]
    have h2 : 0 ≤ (if (idx w).val < l then B w else 0) := by
      split_ifs <;> [exact hB_nonneg w; exact le_rfl]
    have h3 : (if (idx w).val < k then A w else 0) ≤ A w := by
      split_ifs <;> [exact le_rfl; exact hA_nonneg w]
    have h4 : (if (idx w).val < l then B w else 0) ≤ B w := by
      split_ifs <;> [exact le_rfl; exact hB_nonneg w]
    dsimp [q]
    exact ⟨by linarith, by linarith [hRmin_add_AB w]⟩
  have hq00 : q 0 0 = Rmin := by ext w; simp [q]
  have hqN0 : q N 0 = R := by ext w; simp [q, (idx w).isLt, hRmin_add_A w]
  have hq0N : q 0 N = T := by ext w; simp [q, (idx w).isLt, hRmin_add_B w]
  have hqNN : q N N = Rmax := by ext w; simp [q, (idx w).isLt, hRmin_add_AB w]
  let Δ_nat (k l : ℕ) : ℝ :=
    F (q (k + 1) (l + 1)) - F (q (k + 1) l) - (F (q k (l + 1)) - F (q k l))
  let Δ (x y : Λ) : ℝ := Δ_nat (idx x).val (idx y).val
  have htelescope : (∑ x : Λ, ∑ y : Λ, Δ x y) = F Rmax + F Rmin - F R - F T := by
    have hreindex : (∑ x : Λ, ∑ y : Λ, Δ x y) =
        ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N, Δ_nat k l := by
      calc ∑ x : Λ, ∑ y : Λ, Δ x y
          = ∑ x : Λ, ∑ l ∈ Finset.range N, Δ_nat (idx x).val l := by
              refine Finset.sum_congr rfl (fun x _ => ?_)
              rw [Equiv.sum_comp idx (fun b : Fin N => Δ_nat (idx x).val b.val),
                Fin.sum_univ_eq_sum_range]
        _ = ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N, Δ_nat k l := by
              rw [Equiv.sum_comp idx (fun a : Fin N => ∑ l ∈ Finset.range N, Δ_nat a.val l),
                Fin.sum_univ_eq_sum_range (fun k => ∑ l ∈ Finset.range N, Δ_nat k l) N]
    rw [hreindex]
    have hinner : ∀ k : ℕ, (∑ l ∈ Finset.range N, Δ_nat k l) =
        (F (q (k + 1) N) - F (q (k + 1) 0)) - (F (q k N) - F (q k 0)) := by
      intro k
      have heq : (∑ l ∈ Finset.range N, Δ_nat k l) =
          ∑ l ∈ Finset.range N,
            ((F (q (k + 1) (l + 1)) - F (q k (l + 1))) - (F (q (k + 1) l) - F (q k l))) :=
        Finset.sum_congr rfl (fun l _ => by dsimp [Δ_nat]; ring)
      rw [heq, sum_range_telescope (fun l => F (q (k + 1) l) - F (q k l)) N]
      ring
    simp_rw [hinner]
    rw [sum_range_telescope (fun k => F (q k N) - F (q k 0)) N, hq00, hqN0, hq0N, hqNN]
    ring
  have hΔ_mvt : ∀ x y : Λ,
      (x = y → Δ x y = 0) ∧
      (x ≠ y → ∃ r₂ : Λ → ℝ,
        (∀ w : Λ, Rmin w ≤ r₂ w ∧ r₂ w ≤ Rmax w) ∧
        Δ x y = A x * B y * mixedPartialDerivAt F x y r₂) := by
    intro x y
    let k := (idx x).val
    let l := (idx y).val
    have hA_zero : A x = 0 → Δ x y = 0 := by
      intro hAx
      have hqk : ∀ m : ℕ, q (k + 1) m = q k m := by
        intro m
        ext w
        by_cases hwx : w = x
        · subst hwx; simp [q, hAx]
        · have hne : (idx w).val ≠ k := Fin.val_injective.ne (idx.injective.ne hwx)
          have hiff : ((idx w).val < k + 1) ↔ ((idx w).val < k) := by omega
          simp [q, hiff]
      dsimp [Δ, Δ_nat]
      rw [hqk (l + 1), hqk l]
      ring
    have hB_zero : B y = 0 → Δ x y = 0 := by
      intro hBy
      have hql : ∀ m : ℕ, q m (l + 1) = q m l := by
        intro m
        ext w
        by_cases hwy : w = y
        · subst hwy; simp [q, hBy]
        · have hne : (idx w).val ≠ l := Fin.val_injective.ne (idx.injective.ne hwy)
          have hiff : ((idx w).val < l + 1) ↔ ((idx w).val < l) := by omega
          simp [q, hiff]
      dsimp [Δ, Δ_nat]
      rw [hql (k + 1), hql k]
      ring
    refine ⟨?_, ?_⟩
    · rintro rfl
      rcases hAB_disj x with hAx | hBx
      · exact hA_zero hAx
      · exact hB_zero hBx
    · intro hxy
      by_cases hAx0 : A x = 0
      · refine ⟨Rmin, fun w => ⟨le_rfl, (hq_bounds 0 0 w).2.trans_eq' (congr_fun hq00 w)⟩, ?_⟩
        rw [hA_zero hAx0, hAx0, zero_mul, zero_mul]
      · by_cases hBy0 : B y = 0
        · refine ⟨Rmin, fun w => ⟨le_rfl, (hq_bounds 0 0 w).2.trans_eq' (congr_fun hq00 w)⟩, ?_⟩
          rw [hB_zero hBy0, hBy0, mul_zero, zero_mul]
        · have hAx_pos : 0 < A x := lt_of_le_of_ne (hA_nonneg x) (Ne.symm hAx0)
          have hBy_pos : 0 < B y := lt_of_le_of_ne (hB_nonneg y) (Ne.symm hBy0)
          have hBx0 : B x = 0 := (hAB_disj x).resolve_left hAx0
          have hAy0 : A y = 0 := (hAB_disj y).resolve_right hBy0
          let r₀ := q k l
          have hr₀_x : r₀ x = Rmin x := by dsimp [r₀, q, k]; simp [hBx0]
          have hr₀_y : r₀ y = Rmin y := by dsimp [r₀, q, l]; simp [hAy0]
          have hq_k1_l : q (k + 1) l = Function.update r₀ x (r₀ x + A x) := by
            ext w
            by_cases hwx : w = x
            · subst hwx
              rw [Function.update_self, hr₀_x]
              dsimp [q, k]
              simp [hBx0]
            · rw [Function.update_of_ne hwx]
              have hne : (idx w).val ≠ k := Fin.val_injective.ne (idx.injective.ne hwx)
              have hiff : ((idx w).val < k + 1) ↔ ((idx w).val < k) := by omega
              dsimp [r₀, q]
              simp [hiff]
          have hq_k_l1 : q k (l + 1) = Function.update r₀ y (r₀ y + B y) := by
            ext w
            by_cases hwy : w = y
            · subst hwy
              rw [Function.update_self, hr₀_y]
              dsimp [q, l]
              simp [hAy0]
            · rw [Function.update_of_ne hwy]
              have hne : (idx w).val ≠ l := Fin.val_injective.ne (idx.injective.ne hwy)
              have hiff : ((idx w).val < l + 1) ↔ ((idx w).val < l) := by omega
              dsimp [r₀, q]
              simp [hiff]
          have hq_k1_l1 : q (k + 1) (l + 1) =
              Function.update (Function.update r₀ x (r₀ x + A x)) y (r₀ y + B y) := by
            ext w
            by_cases hwy : w = y
            · subst hwy
              rw [Function.update_self, hr₀_y]
              dsimp [q, l]
              simp [hAy0]
            · rw [Function.update_of_ne hwy, ← hq_k1_l]
              have hne : (idx w).val ≠ l := Fin.val_injective.ne (idx.injective.ne hwy)
              have hiff : ((idx w).val < l + 1) ↔ ((idx w).val < l) := by omega
              dsimp [q]
              simp [hiff]
          have hai_ub : r₀ x + A x ≤ Rmax x := by
            rw [hr₀_x, hRmin_add_A x]
            exact le_max_left _ _
          have hbj_ub : r₀ y + B y ≤ Rmax y := by
            rw [hr₀_y, hRmin_add_B y]
            exact le_max_right _ _
          obtain ⟨r₂, hr₂_bounds, hmvt⟩ := rect_double_mvt n Λ K Rmin Rmax r₀
            hRmin_pos hRmax_lt (hq_bounds k l) x y hxy (A x) (B y) hAx_pos hBy_pos
            hai_ub hbj_ub
          refine ⟨r₂, hr₂_bounds, ?_⟩
          dsimp [Δ, Δ_nat]
          rw [hq_k1_l1, hq_k_l1, hq_k1_l]
          change F (Function.update (Function.update r₀ x (r₀ x + A x)) y (r₀ y + B y)) -
              F (Function.update r₀ x (r₀ x + A x)) -
              (F (Function.update r₀ y (r₀ y + B y)) - F r₀) =
            A x * B y * mixedPartialDerivAt F x y r₂
          linarith [hmvt]
  have hΔ_nonneg : ∀ x y : Λ, 0 ≤ Δ x y := by
    intro x y
    by_cases hxy : x = y
    · rw [(hΔ_mvt x y).1 hxy]
    · obtain ⟨r₂, hr₂_bounds, hEq⟩ := (hΔ_mvt x y).2 hxy
      rw [hEq]
      refine mul_nonneg (mul_nonneg (hA_nonneg x) (hB_nonneg y)) ?_
      exact strictInteraction_mixedDeriv_nonneg n hn Λ K hK_nonneg r₂
        (fun w => ⟨lt_of_lt_of_le (hRmin_pos w) (hr₂_bounds w).1,
          lt_of_le_of_lt (hr₂_bounds w).2 (hRmax_lt w)⟩) x y hxy
  rw [← htelescope, ← Finset.sum_coe_sort Λ, Finset.mul_sum]
  refine Finset.sum_le_sum (fun x _ => ?_)
  split_ifs with hgood
  · let hiC := hgood.choose
    have hK_cyc := hgood.choose_spec.1
    have hr_cyc := hgood.choose_spec.2
    let y : Λ := ⟨x.1 + z, hiC z hzC⟩
    have hx_eq : (⟨x.1, by simpa using hiC 0 h0⟩ : Λ) = x := Subtype.ext rfl
    have hxy : x ≠ y := by
      intro h
      have hv := congr_arg Subtype.val h
      dsimp [y] at hv
      have h1 : x.1 + z = x.1 + 0 := by simpa using hv.symm
      exact hz (add_left_cancel h1)
    obtain ⟨r₂, hr₂_bounds, hEq⟩ := (hΔ_mvt x y).2 hxy
    have hr₂_open : ∀ w : Λ, 0 < r₂ w ∧ r₂ w < 1 := fun w =>
      ⟨lt_of_lt_of_le (hRmin_pos w) (hr₂_bounds w).1,
        lt_of_le_of_lt (hr₂_bounds w).2 (hRmax_lt w)⟩
    have hr₂_cyc : ∀ (w : Site d) (hw : w ∈ C_z), a ≤ r₂ ⟨x.1 + w, hiC w hw⟩ := fun w hw =>
      le_trans (hr_cyc w hw) (hr₂_bounds ⟨x.1 + w, hiC w hw⟩).1
    have hderiv_lb := hc_bound Λ K hK_nonneg hK_upper x.1 hiC hK_cyc r₂ hr₂_open hr₂_cyc
    rw [hx_eq] at hderiv_lb ⊢
    calc c * (A x * B y)
        = A x * B y * c := by ring
      _ ≤ A x * B y * mixedPartialDerivAt F x y r₂ :=
          mul_le_mul_of_nonneg_left hderiv_lb (mul_nonneg (hA_nonneg x) (hB_nonneg y))
      _ = Δ x y := hEq.symm
      _ ≤ ∑ y' : Λ, Δ x y' :=
          Finset.single_le_sum (fun y' _ => hΔ_nonneg x y') (Finset.mem_univ y)
  · rw [mul_zero]
    exact Finset.sum_nonneg (fun y' _ => hΔ_nonneg x y')

end StrictInteractionDefs

end XYHeisenberg
