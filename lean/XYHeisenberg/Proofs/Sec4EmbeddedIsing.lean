-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Defs.Model
public import XYHeisenberg.Proofs.FiniteIsing
public import XYHeisenberg.Proofs.RandomCurrentSwitch
public import XYHeisenberg.Proofs.StationaryCluster
public import XYHeisenberg.Proofs.Sec3AmplitudeOrder
public import Mathlib.Tactic

@[expose] public section

/-!
# Section 4: The Embedded Ising Sign Models (Proposition 4.1)

For a fixed amplitude environment `r : Site d → ℝ` (`0 ≤ r x`) and inverse temperature `β > 0`,
the embedded Ising specification on `SignConfig d = Site d → Bool` has couplings
`J_{xy}(r) = β * r x * r y` on nearest-neighbor edges `x ~ y`.

Combining `FiniteIsing`, `RandomCurrentSwitch` (Eqs. (4.2)–(4.4)), and `StationaryCluster`
(`S24`), we prove **Proposition 4.1 (`prop:signs`)**:
1. Given a stationary periodic limit `μ` at `β > 0` with `VanishingBlockSecondMoment μ`, for
   `μ`-almost every amplitude environment `r = ampField u ω`, the embedded Ising specification
   with couplings `β r_x r_y` has a unique zero-field Gibbs measure (equivalently, vanishing
   plus magnetization `m_r^+(x) = 0` at every site `x`).
2. The unique-sign-Gibbs property is downward closed under coordinatewise order on `r`.
3. Consequently, if a zero-field Gibbs state `η` at `β` has its amplitude law along `v`
   coupled coordinatewise below a law supported on unique-sign-Gibbs environments, then `η`
   is invariant under reflection across `v^⊥` and its conditional sign law given amplitudes
   (and transverse directions) is uniquely determined by the amplitude field.
-/

noncomputable section

open MeasureTheory Filter Topology Classical
open scoped ENNReal

namespace XYHeisenberg

section EmbeddedIsing

/-- Infinite-volume Ising sign configuration `σ : ℤ^d → Bool`. -/
abbrev SignConfig (d : ℕ) := Site d → Bool

/-- Glue interior signs `σ : Λ → Bool` to exterior signs `τ : SignConfig d`. -/
def glueSign {d : ℕ} (Λ : Finset (Site d)) (σ : Λ → Bool) (τ : SignConfig d) : SignConfig d :=
  fun x => if hx : x ∈ Λ then σ ⟨x, hx⟩ else τ x

/-- Embedded Ising edge coupling `β * r x * r y` on an unordered edge `s(x, y)`. -/
def embeddedCoupling {d : ℕ} (β : ℝ) (r : Site d → ℝ) : Sym2 (Site d) → ℝ :=
  Sym2.lift ⟨fun x y => β * r x * r y, fun x y => by ring⟩

/-- Finite-volume embedded Ising Gibbs kernel on `SignConfig d` in volume `Λ` with exterior
signs `τ` and fixed amplitude environment `r`. -/
def signGibbsKernel {d : ℕ} (β : ℝ) (r : Site d → ℝ) (Λ : Finset (Site d))
    (τ : SignConfig d) : Measure (SignConfig d) :=
  let w : (Λ → Bool) → ℝ := fun σ =>
    Real.exp (∑ e ∈ touchingEdges Λ,
      embeddedCoupling β r e * edgeSpin (glueSign Λ σ τ) e)
  let Z : ℝ := ∑ σ : Λ → Bool, w σ
  ∑ σ : Λ → Bool, ENNReal.ofReal (w σ / Z) • Measure.dirac (glueSign Λ σ τ)

/-- Zero-field DLR Gibbs state for the embedded Ising specification with environment `r`. -/
def IsSignGibbsState {d : ℕ} (β : ℝ) (r : Site d → ℝ) (ρ : Measure (SignConfig d)) : Prop :=
  IsProbabilityMeasure ρ ∧
    ∀ (Λ : Finset (Site d)) (A : Set (SignConfig d)), MeasurableSet A →
      ρ A = ∫⁻ τ, signGibbsKernel β r Λ τ A ∂ρ

/-- An amplitude environment `r` has a unique embedded Ising Gibbs measure at inverse
temperature `β`. -/
def HasUniqueSignGibbs {d : ℕ} (β : ℝ) (r : Site d → ℝ) : Prop :=
  ∃! ρ : Measure (SignConfig d), IsSignGibbsState β r ρ

/-! ### Section 1: Lattice and Graph Helpers -/

private lemma mem_box_iff {d : ℕ} {x : Site d} {L : ℕ} :
    x ∈ box (d := d) L ↔ linfNorm x ≤ L := by
  simp only [box, linfNorm, Fintype.mem_piFinset, Finset.mem_Icc, Finset.sup_le_iff,
    Finset.mem_univ, true_implies]
  constructor
  · intro h i
    have hi := h i
    omega
  · intro h i
    have hi := h i
    omega

private lemma box_mono {d : ℕ} {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) :
    box (d := d) L₁ ⊆ box (d := d) L₂ := by
  intro x hx
  exact mem_box_iff.mpr ((mem_box_iff.mp hx).trans h)

private lemma zero_mem_box {d : ℕ} (L : ℕ) : (0 : Site d) ∈ box (d := d) L := by
  rw [mem_box_iff]
  simp [linfNorm]

private lemma box_card_pos {d : ℕ} (L : ℕ) : 0 < (box (d := d) L).card :=
  Finset.card_pos.mpr ⟨0, zero_mem_box L⟩

private lemma mem_shiftedBox_iff {d : ℕ} {x z : Site d} {L : ℕ} :
    z ∈ shiftedBox x L ↔ linfNorm (z - x) ≤ L := by
  simp only [shiftedBox, Finset.mem_image, mem_box_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [add_sub_cancel_left] using hy
  · intro h
    exact ⟨z - x, h, add_sub_cancel x z⟩

private lemma linfNorm_add_le {d : ℕ} (x y : Site d) :
    linfNorm (x + y) ≤ linfNorm x + linfNorm y := by
  simp only [linfNorm, Finset.sup_le_iff, Finset.mem_univ, true_implies]
  intro i
  calc
    (x i + y i).natAbs ≤ (x i).natAbs + (y i).natAbs := Int.natAbs_add_le (x i) (y i)
    _ ≤ Finset.univ.sup (fun j => (x j).natAbs) + Finset.univ.sup (fun j => (y j).natAbs) :=
      Nat.add_le_add (Finset.le_sup (f := fun j => (x j).natAbs) (Finset.mem_univ i)) (Finset.le_sup (f := fun j => (y j).natAbs) (Finset.mem_univ i))

private lemma linfNorm_neg {d : ℕ} (x : Site d) : linfNorm (-x) = linfNorm x := by
  simp [linfNorm]

private lemma linfNorm_sub_le {d : ℕ} (x y : Site d) :
    linfNorm (x - y) ≤ linfNorm x + linfNorm y := by
  rw [sub_eq_add_neg]
  simpa [linfNorm_neg] using linfNorm_add_le x (-y)

private lemma mem_nnNeighbors_iff {d : ℕ} {x y : Site d} :
    y ∈ nnNeighbors x ↔ ∃ i : Fin d, y = x + unitStep i ∨ y = x - unitStep i := by
  simp [nnNeighbors]

private lemma mem_nnNeighbors_comm {d : ℕ} {x y : Site d} :
    y ∈ nnNeighbors x ↔ x ∈ nnNeighbors y := by
  rw [mem_nnNeighbors_iff, mem_nnNeighbors_iff]
  constructor <;> rintro ⟨i, rfl | rfl⟩
  · exact ⟨i, Or.inr (by simp [add_sub_cancel_right])⟩
  · exact ⟨i, Or.inl (by simp [sub_add_cancel])⟩
  · exact ⟨i, Or.inr (by simp [add_sub_cancel_right])⟩
  · exact ⟨i, Or.inl (by simp [sub_add_cancel])⟩

private lemma ne_of_mem_nnNeighbors {d : ℕ} {x y : Site d} (h : y ∈ nnNeighbors x) : y ≠ x := by
  rcases mem_nnNeighbors_iff.mp h with ⟨i, rfl | rfl⟩ <;>
  · intro heq
    have hi := congrFun heq i
    simp [unitStep] at hi

private lemma linfNorm_unitStep_le {d : ℕ} (i : Fin d) : linfNorm (unitStep i) ≤ 1 := by
  simp only [linfNorm, Finset.sup_le_iff, Finset.mem_univ, true_implies]
  intro j
  by_cases hj : j = i <;> simp [unitStep, hj]

private lemma linfNorm_sub_le_one_of_mem_nnNeighbors {d : ℕ} {x y : Site d}
    (h : y ∈ nnNeighbors x) : linfNorm (y - x) ≤ 1 := by
  rcases mem_nnNeighbors_iff.mp h with ⟨i, rfl | rfl⟩
  · simpa [add_sub_cancel_left] using linfNorm_unitStep_le i
  · simpa [sub_sub_cancel_left, linfNorm_neg] using linfNorm_unitStep_le i

private lemma not_isDiag_of_mem_touchingEdges {d : ℕ} {Λ : Finset (Site d)}
    {e : Sym2 (Site d)} (he : e ∈ touchingEdges Λ) : ¬ e.IsDiag := by
  simp only [touchingEdges, Finset.mem_biUnion, Finset.mem_image] at he
  rcases he with ⟨x, _, y, hy, rfl⟩
  rw [Sym2.mk_isDiag_iff]
  exact (ne_of_mem_nnNeighbors hy).symm

private lemma mem_internalEdgesSub_iff {d : ℕ} {Λ : Finset (Site d)} {e : Sym2 Λ} :
    e ∈ internalEdgesSub Λ ↔ Sym2.map Subtype.val e ∈ internalEdges Λ := by
  induction e using Sym2.ind with
  | _ x y =>
    simp only [internalEdgesSub, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Finset.mem_attach, true_and, Sym2.map_mk]
    constructor
    · rintro ⟨⟨a, b⟩, hab, hEq⟩
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hab
      · rwa [Sym2.eq_swap]
    · intro h
      exact ⟨(x, y), h, rfl⟩

private lemma not_isDiag_of_mem_internalEdgesSub {d : ℕ} {Λ : Finset (Site d)}
    {e : Sym2 Λ} (he : e ∈ internalEdgesSub Λ) : ¬ e.IsDiag := by
  have h1 : Sym2.map Subtype.val e ∈ internalEdges Λ := mem_internalEdgesSub_iff.mp he
  have h2 : Sym2.map Subtype.val e ∈ touchingEdges Λ := (Finset.mem_filter.mp h1).1
  have h3 := not_isDiag_of_mem_touchingEdges h2
  induction e using Sym2.ind with
  | _ x y =>
    intro hd
    apply h3
    rw [Sym2.mk_isDiag_iff] at hd
    rw [Sym2.map_mk, Sym2.mk_isDiag_iff, hd]

private lemma image_internalEdgesSub {d : ℕ} (Λ : Finset (Site d)) :
    (internalEdgesSub Λ).image (Sym2.map Subtype.val) = internalEdges Λ := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨e', he', hEq⟩
      rw [← hEq]
      exact mem_internalEdgesSub_iff.mp he'
    · intro he
      have hmem : ∀ v ∈ s(x, y), v ∈ Λ := (Finset.mem_filter.mp he).2
      have hx : x ∈ Λ := hmem x (Sym2.mem_mk_left x y)
      have hy : y ∈ Λ := hmem y (Sym2.mem_mk_right x y)
      refine ⟨s(⟨x, hx⟩, ⟨y, hy⟩), ?_, by simp⟩
      rw [mem_internalEdgesSub_iff]
      simpa using he

private lemma touchingEdges_subset_of_subset {d : ℕ} {Λ Λ' : Finset (Site d)} (h : Λ ⊆ Λ') :
    touchingEdges Λ ⊆ touchingEdges Λ' := by
  intro e he
  simp only [touchingEdges, Finset.mem_biUnion, Finset.mem_image] at he ⊢
  rcases he with ⟨x, hx, y, hy, rfl⟩
  exact ⟨x, h hx, y, hy, rfl⟩

private lemma mem_internalEdges_iff_nn {d : ℕ} {Λ : Finset (Site d)} {x y : Site d} :
    s(x, y) ∈ internalEdges Λ ↔ x ∈ Λ ∧ y ∈ Λ ∧ y ∈ nnNeighbors x := by
  simp only [internalEdges, touchingEdges, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨⟨a, _, b, hb, hEq⟩, hAll⟩
    have hx : x ∈ Λ := hAll x (Sym2.mem_mk_left x y)
    have hy : y ∈ Λ := hAll y (Sym2.mem_mk_right x y)
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hx, hy, hb⟩
    · exact ⟨hx, hy, mem_nnNeighbors_comm.mp hb⟩
  · rintro ⟨hx, hy, hnn⟩
    refine ⟨⟨x, hx, y, hnn, rfl⟩, fun v hv => ?_⟩
    rw [Sym2.mem_iff] at hv
    rcases hv with rfl | rfl <;> assumption

private lemma exists_lattice_path_aux {d : ℕ} :
    ∀ (k : ℕ) (x y : Site d), l1Dist x y = k →
      ∃ P : Finset (Sym2 (Site d)),
        (∀ e ∈ P, e ∈ internalEdges (box (max (linfNorm x) (linfNorm y)))) ∧
        (edgeSetGraph P).Reachable x y := by
  intro k
  induction k with
  | zero =>
    intro x y hdist
    have hxy : x = y := by
      ext i
      have h0 : ∑ j : Fin d, (x j - y j).natAbs = 0 := hdist
      have hi : (x i - y i).natAbs = 0 :=
        (Finset.sum_eq_zero_iff.mp h0) i (Finset.mem_univ i)
      omega
    subst hxy
    exact ⟨∅, by simp, SimpleGraph.Reachable.refl x⟩
  | succ k ih =>
    intro x y hdist
    have hne : ∃ i : Fin d, x i ≠ y i := by
      by_contra h
      push_neg at h
      have h0 : l1Dist x y = 0 := by
        simp [l1Dist, h]
      omega
    rcases hne with ⟨i, hi⟩
    let step : ℤ := if x i < y i then 1 else -1
    let x' : Site d := fun j => if j = i then x i + step else x j
    have hx'nn : x' ∈ nnNeighbors x := by
      rw [mem_nnNeighbors_iff]
      refine ⟨i, ?_⟩
      by_cases hlt : x i < y i
      · left; ext j; by_cases hj : j = i <;> simp [x', step, unitStep, hlt, hj]
      · right; ext j; by_cases hj : j = i <;> simp [x', step, unitStep, hlt, hj, sub_eq_add_neg]
    have hx'norm : linfNorm x' ≤ max (linfNorm x) (linfNorm y) := by
      simp only [linfNorm, Finset.sup_le_iff, Finset.mem_univ, true_implies]
      intro j
      by_cases hj : j = i
      · subst hj
        have hxi : (x j).natAbs ≤ max (linfNorm x) (linfNorm y) :=
          le_trans (Finset.le_sup (f := fun m => (x m).natAbs) (Finset.mem_univ j)) (le_max_left _ _)
        have hyi : (y j).natAbs ≤ max (linfNorm x) (linfNorm y) :=
          le_trans (Finset.le_sup (f := fun m => (y m).natAbs) (Finset.mem_univ j)) (le_max_right _ _)
        dsimp only [linfNorm] at hxi hyi
        dsimp [x', step]
        split_ifs <;> omega
      · simp only [x', hj, ↓reduceIte]
        exact le_trans (Finset.le_sup (f := fun m => (x m).natAbs) (Finset.mem_univ j))
          (le_max_left _ _)
    have hdist' : l1Dist x' y = k := by
      have hsum : l1Dist x y = (x i - y i).natAbs + ∑ j ∈ Finset.univ.erase i, (x j - y j).natAbs := by
        unfold l1Dist
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hsum' : l1Dist x' y = (x' i - y i).natAbs + ∑ j ∈ Finset.univ.erase i, (x j - y j).natAbs := by
        unfold l1Dist
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [x', hji]
      have hstep : (x' i - y i).natAbs + 1 = (x i - y i).natAbs := by
        dsimp [x', step]
        split_ifs <;> omega
      omega
    rcases ih x' y hdist' with ⟨P', hP'in, hP'reach⟩
    have hmax_le : max (linfNorm x') (linfNorm y) ≤ max (linfNorm x) (linfNorm y) :=
      max_le hx'norm (le_max_right _ _)
    refine ⟨insert s(x, x') P', ?_, ?_⟩
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | he'
      · rw [mem_internalEdges_iff_nn]
        exact ⟨mem_box_iff.mpr (le_max_left _ _), mem_box_iff.mpr hx'norm, hx'nn⟩
      · have hmem := hP'in e he'
        induction e using Sym2.ind with
        | _ a b =>
          rw [mem_internalEdges_iff_nn] at hmem ⊢
          exact ⟨box_mono hmax_le hmem.1, box_mono hmax_le hmem.2.1, hmem.2.2⟩
    · have hadj : (edgeSetGraph (insert s(x, x') P')).Adj x x' :=
        ⟨(ne_of_mem_nnNeighbors hx'nn).symm, Finset.mem_insert_self _ _⟩
      have hmono : edgeSetGraph P' ≤ edgeSetGraph (insert s(x, x') P') := by
        intro u v huv
        exact ⟨huv.1, Finset.mem_insert_of_mem huv.2⟩
      exact hadj.reachable.trans (hP'reach.mono hmono)

/-! ### Section 2: Finite Ising Monotonicity and Glauber Monotone Coupling -/

private lemma isingExpect_linear_comb {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (a b : ℝ) (f g : (V → Bool) → ℝ) :
    isingExpect E J h (fun σ => a * f σ + b * g σ) =
      a * isingExpect E J h f + b * isingExpect E J h g := by
  unfold isingExpect
  have hnum :
      ∑ σ : V → Bool, isingWeight E J h σ * (a * f σ + b * g σ) =
        a * (∑ σ : V → Bool, isingWeight E J h σ * f σ) +
        b * (∑ σ : V → Bool, isingWeight E J h σ * g σ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => by ring
  rw [hnum, add_div, mul_div_assoc, mul_div_assoc]

private lemma isingExpect_const {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ) (c : ℝ) :
    isingExpect E J h (fun _ => c) = c := by
  unfold isingExpect
  rw [← Finset.sum_mul]
  exact mul_div_cancel_left₀ c (isingZ_pos E J h).ne'

private lemma isingExpect_sum {V ι : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (s : Finset ι) (f : ι → (V → Bool) → ℝ) :
    isingExpect E J h (fun σ => ∑ i ∈ s, f i σ) = ∑ i ∈ s, isingExpect E J h (f i) := by
  unfold isingExpect
  rw [← Finset.sum_div]
  congr 1
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

private lemma isingExpect_mono_fn {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    {f g : (V → Bool) → ℝ} (hfg : ∀ σ, f σ ≤ g σ) :
    isingExpect E J h f ≤ isingExpect E J h g := by
  unfold isingExpect
  apply div_le_div_of_nonneg_right _ (isingZ_pos E J h).le
  refine Finset.sum_le_sum fun σ _ => ?_
  exact mul_le_mul_of_nonneg_left (hfg σ) (isingWeight_pos E J h σ).le

private lemma abs_isingExpect_le {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (f : (V → Bool) → ℝ) (M : ℝ) (hf : ∀ σ, |f σ| ≤ M) :
    |isingExpect E J h f| ≤ M := by
  have h1 : isingExpect E J h f ≤ M := by
    calc isingExpect E J h f ≤ isingExpect E J h (fun _ => M) :=
          isingExpect_mono_fn E J h (fun σ => le_trans (le_abs_self _) (hf σ))
      _ = M := isingExpect_const E J h M
  have h2 : -M ≤ isingExpect E J h f := by
    calc -M = isingExpect E J h (fun _ => -M) := (isingExpect_const E J h (-M)).symm
      _ ≤ isingExpect E J h f :=
          isingExpect_mono_fn E J h (fun σ => neg_le_of_abs_le (hf σ))
  exact abs_le.mpr ⟨h2, h1⟩

private lemma isingExpect_cov_edgeSpin_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (hh : ∀ v : V, 0 ≤ h v) (e : Sym2 V) (A : Finset V) :
    0 ≤ isingExpect E J h (fun σ => edgeSpin σ e * spinProd A σ) -
      isingExpect E J h (fun σ => edgeSpin σ e) * isingExpect E J h (spinProd A) := by
  induction e using Sym2.ind with
  | _ u v =>
    by_cases huv : u = v
    · subst huv
      have h1 : ∀ σ : V → Bool, edgeSpin σ s(u, u) = 1 := fun σ => by
        rw [edgeSpin_mk, isingSpin_mul_self]
      simp_rw [h1, one_mul]
      rw [isingExpect_const, one_mul, sub_self]
    · have h1 : ∀ σ : V → Bool, edgeSpin σ s(u, v) = spinProd {u, v} σ := fun σ => by
        rw [edgeSpin_eq_spinProd, if_neg huv]
      simp_rw [h1]
      exact sub_nonneg.mpr (ising_griffiths_second E J h hJ hh {u, v} A)

private lemma isingExpect_cov_site_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (hh : ∀ v : V, 0 ≤ h v) (v : V) (A : Finset V) :
    0 ≤ isingExpect E J h (fun σ => isingSpin (σ v) * spinProd A σ) -
      isingExpect E J h (fun σ => isingSpin (σ v)) * isingExpect E J h (spinProd A) := by
  have h1 : ∀ σ : V → Bool, isingSpin (σ v) = spinProd {v} σ := fun σ => by simp [spinProd]
  simp_rw [h1]
  exact sub_nonneg.mpr (ising_griffiths_second E J h hJ hh {v} A)

/-- Griffiths II monotonicity: raising nonnegative couplings and/or nonnegative fields
increases every spin-product expectation `⟨σ_A⟩`. -/
private theorem isingExpect_mono_coupling_field {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J₁ J₂ : Sym2 V → ℝ) (h₁ h₂ : V → ℝ)
    (hJ₁ : ∀ e ∈ E, 0 ≤ J₁ e) (hJ : ∀ e ∈ E, J₁ e ≤ J₂ e)
    (hh₁ : ∀ v : V, 0 ≤ h₁ v) (hh : ∀ v : V, h₁ v ≤ h₂ v) (A : Finset V) :
    isingExpect E J₁ h₁ (spinProd A) ≤ isingExpect E J₂ h₂ (spinProd A) := by
  let Jt : ℝ → Sym2 V → ℝ := fun t e => (1 - t) * J₁ e + t * J₂ e
  let ht : ℝ → V → ℝ := fun t v => (1 - t) * h₁ v + t * h₂ v
  let D : (V → Bool) → ℝ := fun σ =>
    (∑ e ∈ E, (J₂ e - J₁ e) * edgeSpin σ e) + ∑ v : V, (h₂ v - h₁ v) * isingSpin (σ v)
  let N : ℝ → ℝ := fun t => ∑ σ : V → Bool, isingWeight E (Jt t) (ht t) σ * spinProd A σ
  let Z : ℝ → ℝ := fun t => isingZ E (Jt t) (ht t)
  let φ : ℝ → ℝ := fun t => isingExpect E (Jt t) (ht t) (spinProd A)
  have hderiv_H : ∀ (t : ℝ) (σ : V → Bool),
      HasDerivAt (fun s => isingEnergy E (Jt s) (ht s) σ) (D σ) t := by
    intro t σ
    unfold isingEnergy
    have hE' : HasDerivAt (fun s => ∑ e ∈ E, Jt s e * edgeSpin σ e)
        (∑ e ∈ E, (J₂ e - J₁ e) * edgeSpin σ e) t := by
      have hterm : ∀ e ∈ E, HasDerivAt (fun s => Jt s e * edgeSpin σ e)
          ((J₂ e - J₁ e) * edgeSpin σ e) t := by
        intro e _
        have hlin : HasDerivAt (fun s => (1 - s) * J₁ e + s * J₂ e) (J₂ e - J₁ e) t := by
          have h1 : HasDerivAt (fun s : ℝ => (1 - s) * J₁ e) (-J₁ e) t := by
            simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const (J₁ e)
          have h2 : HasDerivAt (fun s : ℝ => s * J₂ e) (J₂ e) t := by
            simpa using (hasDerivAt_id t).mul_const (J₂ e)
          convert h1.add h2 using 1; ring
        exact hlin.mul_const (edgeSpin σ e)
      simpa using HasDerivAt.fun_sum hterm
    have hV' : HasDerivAt (fun s => ∑ v : V, ht s v * isingSpin (σ v))
        (∑ v : V, (h₂ v - h₁ v) * isingSpin (σ v)) t := by
      have hterm : ∀ v ∈ (Finset.univ : Finset V), HasDerivAt (fun s => ht s v * isingSpin (σ v))
          ((h₂ v - h₁ v) * isingSpin (σ v)) t := by
        intro v _
        have hlin : HasDerivAt (fun s => (1 - s) * h₁ v + s * h₂ v) (h₂ v - h₁ v) t := by
          have h1 : HasDerivAt (fun s : ℝ => (1 - s) * h₁ v) (-h₁ v) t := by
            simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const (h₁ v)
          have h2 : HasDerivAt (fun s : ℝ => s * h₂ v) (h₂ v) t := by
            simpa using (hasDerivAt_id t).mul_const (h₂ v)
          convert h1.add h2 using 1; ring
        exact hlin.mul_const (isingSpin (σ v))
      simpa using HasDerivAt.fun_sum hterm
    exact hE'.add hV'
  have hderiv_N : ∀ t : ℝ, HasDerivAt N
      (∑ σ : V → Bool, isingWeight E (Jt t) (ht t) σ * D σ * spinProd A σ) t := by
    intro t
    have hterm : ∀ σ ∈ (Finset.univ : Finset (V → Bool)),
        HasDerivAt (fun s => isingWeight E (Jt s) (ht s) σ * spinProd A σ)
          (isingWeight E (Jt t) (ht t) σ * D σ * spinProd A σ) t := by
      intro σ _
      exact ((hderiv_H t σ).exp).mul_const (spinProd A σ)
    simpa [N] using HasDerivAt.fun_sum hterm
  have hderiv_Z : ∀ t : ℝ, HasDerivAt Z
      (∑ σ : V → Bool, isingWeight E (Jt t) (ht t) σ * D σ) t := by
    intro t
    have hterm : ∀ σ ∈ (Finset.univ : Finset (V → Bool)),
        HasDerivAt (fun s => isingWeight E (Jt s) (ht s) σ)
          (isingWeight E (Jt t) (ht t) σ * D σ) t := by
      intro σ _
      exact (hderiv_H t σ).exp
    simpa [Z, isingZ] using HasDerivAt.fun_sum hterm
  have hderiv_φ : ∀ t : ℝ, HasDerivAt φ
      (isingExpect E (Jt t) (ht t) (fun σ => D σ * spinProd A σ) -
        isingExpect E (Jt t) (ht t) D * isingExpect E (Jt t) (ht t) (spinProd A)) t := by
    intro t
    have hZpos : Z t ≠ 0 := (isingZ_pos E (Jt t) (ht t)).ne'
    have hq := (hderiv_N t).div (hderiv_Z t) hZpos
    have hφ_eq : φ = fun s => N s / Z s := rfl
    rw [hφ_eq]
    refine hq.congr_deriv ?_
    unfold isingExpect
    change ((∑ σ, isingWeight E (Jt t) (ht t) σ * D σ * spinProd A σ) * Z t -
        N t * ∑ σ, isingWeight E (Jt t) (ht t) σ * D σ) / (Z t) ^ 2 =
      (∑ σ, isingWeight E (Jt t) (ht t) σ * (D σ * spinProd A σ)) / Z t -
        ((∑ σ, isingWeight E (Jt t) (ht t) σ * D σ) / Z t) * (N t / Z t)
    have heq : (∑ σ, isingWeight E (Jt t) (ht t) σ * (D σ * spinProd A σ)) =
        (∑ σ, isingWeight E (Jt t) (ht t) σ * D σ * spinProd A σ) :=
      Finset.sum_congr rfl fun σ _ => by ring
    rw [heq]
    field_simp [hZpos]
  have hmono : MonotoneOn φ (Set.Icc (0 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact fun t _ => (hderiv_φ t).continuousAt.continuousWithinAt
    · exact fun t _ => (hderiv_φ t).differentiableAt.differentiableWithinAt
    · intro t ht_mem
      have ht0 : 0 ≤ t := (interior_subset ht_mem).1
      have ht1 : t ≤ 1 := (interior_subset ht_mem).2
      rw [(hderiv_φ t).deriv]
      have hJt_nn : ∀ e ∈ E, 0 ≤ Jt t e := fun e he => by
        dsimp [Jt]
        nlinarith [hJ₁ e he, hJ e he]
      have hht_nn : ∀ v : V, 0 ≤ ht t v := fun v => by
        dsimp [ht]
        nlinarith [hh₁ v, hh v]
      have hsplit :
          isingExpect E (Jt t) (ht t) (fun σ => D σ * spinProd A σ) -
            isingExpect E (Jt t) (ht t) D * isingExpect E (Jt t) (ht t) (spinProd A) =
          (∑ e ∈ E, (J₂ e - J₁ e) *
            (isingExpect E (Jt t) (ht t) (fun σ => edgeSpin σ e * spinProd A σ) -
             isingExpect E (Jt t) (ht t) (fun σ => edgeSpin σ e) *
               isingExpect E (Jt t) (ht t) (spinProd A))) +
          (∑ v : V, (h₂ v - h₁ v) *
            (isingExpect E (Jt t) (ht t) (fun σ => isingSpin (σ v) * spinProd A σ) -
             isingExpect E (Jt t) (ht t) (fun σ => isingSpin (σ v)) *
               isingExpect E (Jt t) (ht t) (spinProd A))) := by
        have hD_prod :
            isingExpect E (Jt t) (ht t) (fun σ => D σ * spinProd A σ) =
            (∑ e ∈ E, (J₂ e - J₁ e) *
              isingExpect E (Jt t) (ht t) (fun σ => edgeSpin σ e * spinProd A σ)) +
            (∑ v : V, (h₂ v - h₁ v) *
              isingExpect E (Jt t) (ht t) (fun σ => isingSpin (σ v) * spinProd A σ)) := by
          have hfn : (fun σ => D σ * spinProd A σ) =
              fun σ => 1 * (∑ e ∈ E, (J₂ e - J₁ e) * (edgeSpin σ e * spinProd A σ)) +
                       1 * (∑ v : V, (h₂ v - h₁ v) * (isingSpin (σ v) * spinProd A σ)) := by
            ext σ; simp only [D, one_mul, add_mul, Finset.sum_mul, mul_assoc]
          rw [hfn, isingExpect_linear_comb, one_mul, one_mul, isingExpect_sum, isingExpect_sum]
          congr 1
          · refine Finset.sum_congr rfl fun e _ => ?_
            have := isingExpect_linear_comb E (Jt t) (ht t) (J₂ e - J₁ e) 0
              (fun σ => edgeSpin σ e * spinProd A σ) (fun _ => 0)
            simpa using this
          · refine Finset.sum_congr rfl fun v _ => ?_
            have := isingExpect_linear_comb E (Jt t) (ht t) (h₂ v - h₁ v) 0
              (fun σ => isingSpin (σ v) * spinProd A σ) (fun _ => 0)
            simpa using this
        have hD_exp :
            isingExpect E (Jt t) (ht t) D =
            (∑ e ∈ E, (J₂ e - J₁ e) * isingExpect E (Jt t) (ht t) (fun σ => edgeSpin σ e)) +
            (∑ v : V, (h₂ v - h₁ v) * isingExpect E (Jt t) (ht t) (fun σ => isingSpin (σ v))) := by
          have hfn : D = fun σ => 1 * (∑ e ∈ E, (J₂ e - J₁ e) * edgeSpin σ e) +
                                  1 * (∑ v : V, (h₂ v - h₁ v) * isingSpin (σ v)) := by
            ext σ; simp [D]
          rw [hfn, isingExpect_linear_comb, one_mul, one_mul, isingExpect_sum, isingExpect_sum]
          congr 1
          · refine Finset.sum_congr rfl fun e _ => ?_
            have := isingExpect_linear_comb E (Jt t) (ht t) (J₂ e - J₁ e) 0
              (fun σ => edgeSpin σ e) (fun _ => 0)
            simpa using this
          · refine Finset.sum_congr rfl fun v _ => ?_
            have := isingExpect_linear_comb E (Jt t) (ht t) (h₂ v - h₁ v) 0
              (fun σ => isingSpin (σ v)) (fun _ => 0)
            simpa using this
        rw [hD_prod, hD_exp, add_mul, Finset.sum_mul, Finset.sum_mul]
        simp_rw [mul_sub, mul_assoc, Finset.sum_sub_distrib]
        ring
      rw [hsplit]
      refine add_nonneg (Finset.sum_nonneg fun e he => ?_) (Finset.sum_nonneg fun v _ => ?_)
      · exact mul_nonneg (sub_nonneg.mpr (hJ e he))
          (isingExpect_cov_edgeSpin_nonneg E (Jt t) (ht t) hJt_nn hht_nn e A)
      · exact mul_nonneg (sub_nonneg.mpr (hh v))
          (isingExpect_cov_site_nonneg E (Jt t) (ht t) hJt_nn hht_nn v A)
  have h01 := hmono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  have hφ0 : φ 0 = isingExpect E J₁ h₁ (spinProd A) := by
    simp [φ, Jt, ht]
  have hφ1 : φ 1 = isingExpect E J₂ h₂ (spinProd A) := by
    simp [φ, Jt, ht]
  rwa [hφ0, hφ1] at h01

/-! #### Glauber Dynamics Monotone Coupling on `V → Bool` -/

private def glauberProb {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ) (v : V) (σ : V → Bool) : ℝ :=
  isingWeight E J h (Function.update σ v true) /
    (isingWeight E J h (Function.update σ v true) +
     isingWeight E J h (Function.update σ v false))

private lemma glauberProb_pos {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ) (v : V) (σ : V → Bool) :
    0 < glauberProb E J h v σ := by
  unfold glauberProb
  exact div_pos (isingWeight_pos _ _ _ _) (add_pos (isingWeight_pos _ _ _ _) (isingWeight_pos _ _ _ _))

private lemma glauberProb_lt_one {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ) (v : V) (σ : V → Bool) :
    glauberProb E J h v σ < 1 := by
  unfold glauberProb
  rw [div_lt_one (add_pos (isingWeight_pos _ _ _ _) (isingWeight_pos _ _ _ _))]
  linarith [isingWeight_pos E J h (Function.update σ v false)]

private lemma isingSpin_mono_bool {a b : Bool} (h : a ≤ b) : isingSpin a ≤ isingSpin b := by
  cases a <;> cases b <;> first | exact absurd h (by decide) | (simp [isingSpin]; try norm_num)

private lemma glauberProb_mono {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h₁ h₂ : V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (hh : ∀ v, h₁ v ≤ h₂ v)
    (v : V) {a b : V → Bool} (hab : ∀ u, a u ≤ b u) :
    glauberProb E J h₁ v a ≤ glauberProb E J h₂ v b := by
  unfold glauberProb
  have hd1 : 0 < isingWeight E J h₁ (Function.update a v true) +
      isingWeight E J h₁ (Function.update a v false) :=
    add_pos (isingWeight_pos _ _ _ _) (isingWeight_pos _ _ _ _)
  have hd2 : 0 < isingWeight E J h₂ (Function.update b v true) +
      isingWeight E J h₂ (Function.update b v false) :=
    add_pos (isingWeight_pos _ _ _ _) (isingWeight_pos _ _ _ _)
  rw [div_le_div_iff₀ hd1 hd2]
  suffices hmul :
      isingWeight E J h₁ (Function.update a v true) *
        isingWeight E J h₂ (Function.update b v false) ≤
      isingWeight E J h₂ (Function.update b v true) *
        isingWeight E J h₁ (Function.update a v false) by linarith
  unfold isingWeight
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  suffices hdiff :
      isingEnergy E J h₁ (Function.update a v true) -
        isingEnergy E J h₁ (Function.update a v false) ≤
      isingEnergy E J h₂ (Function.update b v true) -
        isingEnergy E J h₂ (Function.update b v false) by linarith
  have hcalc : ∀ (h : V → ℝ) (σ : V → Bool),
      isingEnergy E J h (Function.update σ v true) -
        isingEnergy E J h (Function.update σ v false) =
      (∑ e ∈ E, J e * (edgeSpin (Function.update σ v true) e -
        edgeSpin (Function.update σ v false) e)) + 2 * h v := by
    intro h σ
    unfold isingEnergy
    have hV : (∑ u : V, h u * isingSpin (Function.update σ v true u)) -
        (∑ u : V, h u * isingSpin (Function.update σ v false u)) = 2 * h v := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single v]
      · simp [isingSpin]; ring
      · intro u _ huv
        simp [Function.update_of_ne huv]
      · intro hv; exact (hv (Finset.mem_univ v)).elim
    have hE : (∑ e ∈ E, J e * edgeSpin (Function.update σ v true) e) -
        (∑ e ∈ E, J e * edgeSpin (Function.update σ v false) e) =
        ∑ e ∈ E, J e * (edgeSpin (Function.update σ v true) e -
          edgeSpin (Function.update σ v false) e) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun e _ => by ring
    linarith
  rw [hcalc h₁ a, hcalc h₂ b]
  refine add_le_add (Finset.sum_le_sum fun e he => ?_) (by linarith [hh v])
  apply mul_le_mul_of_nonneg_left _ (hJ e he)
  induction e using Sym2.ind with
  | _ x y =>
    simp only [edgeSpin_mk]
    by_cases hx : x = v <;> by_cases hy : y = v
    · subst hx hy; simp [isingSpin]
    · subst hx
      have hle := hab y
      cases ha : a y <;> cases hb : b y <;>
        first | (rw [ha, hb] at hle; exact absurd hle (by decide))
              | (simp [Function.update_self, Function.update_of_ne hy, ha, hb, isingSpin]; try norm_num)
    · subst hy
      have hle := hab x
      cases ha : a x <;> cases hb : b x <;>
        first | (rw [ha, hb] at hle; exact absurd hle (by decide))
              | (simp [Function.update_self, Function.update_of_ne hx, ha, hb, isingSpin]; try norm_num)
    · simp [Function.update_of_ne hx, Function.update_of_ne hy]

private def glauberStep {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (q : (V → Bool) → ℝ) (σ : V → Bool) : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * ∑ v : V, ∑ τ : V → Bool,
    q τ * (glauberProb E J h v τ * (if Function.update τ v true = σ then 1 else 0) +
      (1 - glauberProb E J h v τ) * (if Function.update τ v false = σ then 1 else 0))

private lemma glauberProb_update_eq {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (v : V) (σ : V → Bool) (b : Bool) :
    glauberProb E J h v (Function.update σ v b) = glauberProb E J h v σ := by
  simp [glauberProb]

private lemma glauber_unique_stationary {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (q : (V → Bool) → ℝ) (hq_stat : glauberStep E J h q = q) (hq_sum : ∑ σ, q σ = 1) :
    ∀ σ, q σ = isingWeight E J h σ / isingZ E J h := by
  let p : (V → Bool) → ℝ := fun σ => isingWeight E J h σ / isingZ E J h
  have hp_pos : ∀ σ, 0 < p σ := fun σ => div_pos (isingWeight_pos E J h σ) (isingZ_pos E J h)
  have hp_sum : ∑ σ, p σ = 1 := by
    simp only [p, ← Finset.sum_div]
    exact div_self (isingZ_pos E J h).ne'
  let f : (V → Bool) → ℝ := fun σ => q σ / p σ
  have hharm : ∀ σ : V → Bool,
      f σ = (Fintype.card V : ℝ)⁻¹ * ∑ v : V,
        (glauberProb E J h v σ * f (Function.update σ v true) +
         (1 - glauberProb E J h v σ) * f (Function.update σ v false)) := by
    intro σ
    have hqσ : q σ = glauberStep E J h q σ := (congrFun hq_stat σ).symm
    have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hinner : ∀ v : V,
        (∑ τ : V → Bool,
          q τ * (glauberProb E J h v τ * (if Function.update τ v true = σ then 1 else 0) +
            (1 - glauberProb E J h v τ) * (if Function.update τ v false = σ then 1 else 0))) =
        p σ * (glauberProb E J h v σ * f (Function.update σ v true) +
          (1 - glauberProb E J h v σ) * f (Function.update σ v false)) := by
      intro v
      let τT := Function.update σ v true
      let τF := Function.update σ v false
      have hne : τT ≠ τF := by
        intro heq
        have := congrFun heq v
        simp [τT, τF] at this
      have hsupp : ∀ τ : V → Bool, τ ∉ ({τT, τF} : Finset (V → Bool)) →
          q τ * (glauberProb E J h v τ * (if Function.update τ v true = σ then 1 else 0) +
            (1 - glauberProb E J h v τ) * (if Function.update τ v false = σ then 1 else 0)) = 0 := by
        intro τ hτ
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hτ
        have h1 : Function.update τ v true ≠ σ := by
          intro hEq
          cases hτv : τ v
          · apply hτ.2
            ext u; by_cases hu : u = v
            · subst hu; simp [τF, hτv]
            · have := congrFun hEq u; simpa [τF, Function.update_of_ne hu] using this
          · apply hτ.1
            ext u; by_cases hu : u = v
            · subst hu; simp [τT, hτv]
            · have := congrFun hEq u; simpa [τT, Function.update_of_ne hu] using this
        have h2 : Function.update τ v false ≠ σ := by
          intro hEq
          cases hτv : τ v
          · apply hτ.2
            ext u; by_cases hu : u = v
            · subst hu; simp [τF, hτv]
            · have := congrFun hEq u; simpa [τF, Function.update_of_ne hu] using this
          · apply hτ.1
            ext u; by_cases hu : u = v
            · subst hu; simp [τT, hτv]
            · have := congrFun hEq u; simpa [τT, Function.update_of_ne hu] using this
        simp [h1, h2]
      rw [← Finset.sum_subset (Finset.subset_univ ({τT, τF} : Finset _)) (fun τ _ hτ => hsupp τ hτ)]
      rw [Finset.sum_pair hne]
      have hupdT : Function.update τT v true = τT := by simp [τT]
      have hupdTF : Function.update τT v false = τF := by simp [τT, τF]
      have hupdFT : Function.update τF v true = τT := by simp [τT, τF]
      have hupdF : Function.update τF v false = τF := by simp [τF]
      have hqT : glauberProb E J h v τT = glauberProb E J h v σ := glauberProb_update_eq E J h v σ true
      have hqF : glauberProb E J h v τF = glauberProb E J h v σ := glauberProb_update_eq E J h v σ false
      have hZ : isingZ E J h ≠ 0 := (isingZ_pos E J h).ne'
      have hden : isingWeight E J h τT + isingWeight E J h τF ≠ 0 :=
        (add_pos (isingWeight_pos _ _ _ _) (isingWeight_pos _ _ _ _)).ne'
      have hfT : q τT = f τT * p τT := (div_mul_cancel₀ (q τT) (hp_pos τT).ne').symm
      have hfF : q τF = f τF * p τF := (div_mul_cancel₀ (q τF) (hp_pos τF).ne').symm
      cases hσv : σ v
      · have hσF : τF = σ := by ext u; by_cases hu : u = v <;> simp [τF, hu, hσv]
        have hσT : τT ≠ σ := by rw [← hσF]; exact hne
        rw [hupdT, hupdTF, hupdFT, hupdF, hqT, hqF, if_neg hσT, if_pos hσF, hfT, hfF]
        simp only [mul_zero, zero_add, mul_one, glauberProb, p]
        change (f τT * (isingWeight E J h τT / isingZ E J h) *
            (1 - isingWeight E J h τT / (isingWeight E J h τT + isingWeight E J h τF)) +
          f τF * (isingWeight E J h τF / isingZ E J h) *
            (1 - isingWeight E J h τT / (isingWeight E J h τT + isingWeight E J h τF))) =
          isingWeight E J h σ / isingZ E J h *
            (isingWeight E J h τT / (isingWeight E J h τT + isingWeight E J h τF) * f τT +
             (1 - isingWeight E J h τT / (isingWeight E J h τT + isingWeight E J h τF)) * f τF)
        rw [hσF] at hden ⊢
        field_simp [hZ, hden]
        ring
      · have hσT : τT = σ := by ext u; by_cases hu : u = v <;> simp [τT, hu, hσv]
        have hσF : τF ≠ σ := by rw [← hσT]; exact hne.symm
        rw [hupdT, hupdTF, hupdFT, hupdF, hqT, hqF, if_pos hσT, if_neg hσF, hfT, hfF]
        simp only [mul_zero, add_zero, mul_one, glauberProb, p]
        change (f τT * (isingWeight E J h τT / isingZ E J h) *
            (isingWeight E J h τT / (isingWeight E J h τT + isingWeight E J h τF)) +
          f τF * (isingWeight E J h τF / isingZ E J h) *
            (isingWeight E J h τT / (isingWeight E J h τT + isingWeight E J h τF))) =
          isingWeight E J h σ / isingZ E J h *
            (isingWeight E J h τT / (isingWeight E J h τT + isingWeight E J h τF) * f τT +
             (1 - isingWeight E J h τT / (isingWeight E J h τT + isingWeight E J h τF)) * f τF)
        rw [hσT] at hden ⊢
        field_simp [hZ, hden]
        ring
    have hqσ' : q σ = p σ * ((Fintype.card V : ℝ)⁻¹ * ∑ v : V,
        (glauberProb E J h v σ * f (Function.update σ v true) +
         (1 - glauberProb E J h v σ) * f (Function.update σ v false))) := by
      rw [hqσ, glauberStep]
      simp_rw [hinner, ← Finset.mul_sum]
      ring
    dsimp [f]
    rw [hqσ', mul_div_cancel_left₀ _ (hp_pos σ).ne']
  -- Maximum principle on the hypercube
  obtain ⟨σ₀, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (V → Bool)) f Finset.univ_nonempty
  have hmax_all : ∀ σ, f σ ≤ f σ₀ := fun σ => hmax σ (Finset.mem_univ σ)
  have hstep_max : ∀ σ : V → Bool, f σ = f σ₀ →
      ∀ (v : V) (b : Bool), f (Function.update σ v b) = f σ₀ := by
    intro σ hσ v b
    have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hsum_eq : ∑ u : V, (f σ₀ - (glauberProb E J h u σ * f (Function.update σ u true) +
        (1 - glauberProb E J h u σ) * f (Function.update σ u false))) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have h1 := hharm σ
      rw [hσ] at h1
      have h2 := congrArg (fun x => (Fintype.card V : ℝ) * x) h1
      simp only [mul_inv_cancel_left₀ hVpos.ne'] at h2
      linarith
    have hterm_nn : ∀ u ∈ (Finset.univ : Finset V),
        0 ≤ f σ₀ - (glauberProb E J h u σ * f (Function.update σ u true) +
          (1 - glauberProb E J h u σ) * f (Function.update σ u false)) := by
      intro u _
      have hq0 := (glauberProb_pos E J h u σ).le
      have hq1 : 0 ≤ 1 - glauberProb E J h u σ := sub_nonneg.mpr (glauberProb_lt_one E J h u σ).le
      nlinarith [hmax_all (Function.update σ u true), hmax_all (Function.update σ u false)]
    have hv0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_eq v (Finset.mem_univ v)
    have hqpos := glauberProb_pos E J h v σ
    have hq1pos : 0 < 1 - glauberProb E J h v σ := sub_pos.mpr (glauberProb_lt_one E J h v σ)
    have ht_le := hmax_all (Function.update σ v true)
    have hf_le := hmax_all (Function.update σ v false)
    cases b <;> nlinarith
  have hconst : ∀ (k : ℕ) (σ : V → Bool),
      (Finset.univ.filter (fun v : V => σ v ≠ σ₀ v)).card = k → f σ = f σ₀ := by
    intro k
    induction k with
    | zero =>
      intro σ hk
      have hσ : σ = σ₀ := by
        ext v
        by_contra hv
        have : v ∈ Finset.univ.filter (fun u : V => σ u ≠ σ₀ u) := by simp [hv]
        have hpos : 0 < (Finset.univ.filter (fun u : V => σ u ≠ σ₀ u)).card :=
          Finset.card_pos.mpr ⟨v, this⟩
        omega
      rw [hσ]
    | succ k ih =>
      intro σ hk
      have hne : (Finset.univ.filter (fun v : V => σ v ≠ σ₀ v)).Nonempty :=
        Finset.card_pos.mp (by omega)
      rcases hne with ⟨v, hv⟩
      have hv_ne : σ v ≠ σ₀ v := (Finset.mem_filter.mp hv).2
      let σ' := Function.update σ v (σ₀ v)
      have hset : Finset.univ.filter (fun u : V => σ' u ≠ σ₀ u) =
          (Finset.univ.filter (fun u : V => σ u ≠ σ₀ u)).erase v := by
        ext u
        by_cases huv : u = v
        · subst huv; simp [σ']
        · simp [σ', Function.update_of_ne huv, huv]
      have hk' : (Finset.univ.filter (fun u : V => σ' u ≠ σ₀ u)).card = k := by
        rw [hset, Finset.card_erase_of_mem hv]; omega
      have hσ' : f σ' = f σ₀ := ih σ' hk'
      have hrec : σ = Function.update σ' v (σ v) := by
        ext u; by_cases huv : u = v <;> simp [σ', huv]
      rw [hrec]
      exact hstep_max σ' hσ' v (σ v)
  have hf_eq : ∀ σ, f σ = f σ₀ := fun σ => hconst _ σ rfl
  have hq_eq : ∀ σ, q σ = f σ₀ * p σ := fun σ => by
    have := hf_eq σ
    dsimp [f] at this
    exact (div_eq_iff (hp_pos σ).ne').mp this
  have hf0 : f σ₀ = 1 := by
    have : (1 : ℝ) = f σ₀ * 1 := by
      calc (1 : ℝ) = ∑ σ, q σ := hq_sum.symm
        _ = ∑ σ, f σ₀ * p σ := Finset.sum_congr rfl fun σ _ => hq_eq σ
        _ = f σ₀ * ∑ σ, p σ := (Finset.mul_sum _ _ _).symm
        _ = f σ₀ * 1 := by rw [hp_sum]
    linarith
  intro σ
  rw [hq_eq σ, hf0, one_mul]

private abbrev OrderedPair (V : Type*) :=
  {p : (V → Bool) × (V → Bool) // ∀ v, p.1 v ≤ p.2 v}

private lemma ising_monotone_coupling {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h₁ h₂ : V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (hh : ∀ v, h₁ v ≤ h₂ v) :
    ∃ π : OrderedPair V → ℝ,
      (∀ p, 0 ≤ π p) ∧
      (∀ a : V → Bool, ∑ p : OrderedPair V, (if p.1.1 = a then π p else 0) =
        isingWeight E J h₁ a / isingZ E J h₁) ∧
      (∀ b : V → Bool, ∑ p : OrderedPair V, (if p.1.2 = b then π p else 0) =
        isingWeight E J h₂ b / isingZ E J h₂) := by
  by_cases hV : IsEmpty V
  · let σ₀ : V → Bool := fun v => isEmptyElim v
    let p₀ : OrderedPair V := ⟨(σ₀, σ₀), fun v => isEmptyElim v⟩
    refine ⟨fun _ => 1, fun _ => zero_le_one, ?_, ?_⟩
    · intro a
      have ha : a = σ₀ := funext fun v => isEmptyElim v
      have huniq : ∀ p : OrderedPair V, p = p₀ := fun p =>
        Subtype.ext (Prod.ext (funext fun v => isEmptyElim v) (funext fun v => isEmptyElim v))
      have hcard : ∀ σ : V → Bool, σ = a := fun σ => funext fun v => isEmptyElim v
      rw [Finset.sum_eq_single p₀]
      · simp only [p₀, ha, ↓reduceIte]
        have hZ1 : isingZ E J h₁ = isingWeight E J h₁ σ₀ := by
          unfold isingZ
          rw [Finset.sum_eq_single σ₀ (fun σ _ hσ => (hσ (ha ▸ hcard σ)).elim)
            (fun h => (h (Finset.mem_univ σ₀)).elim)]
        rw [hZ1, div_self (isingWeight_pos E J h₁ σ₀).ne']
      · intro p _ hp; exact (hp (huniq p)).elim
      · intro h; exact (h (Finset.mem_univ p₀)).elim
    · intro b
      have hb : b = σ₀ := funext fun v => isEmptyElim v
      have huniq : ∀ p : OrderedPair V, p = p₀ := fun p =>
        Subtype.ext (Prod.ext (funext fun v => isEmptyElim v) (funext fun v => isEmptyElim v))
      have hcard : ∀ σ : V → Bool, σ = b := fun σ => funext fun v => isEmptyElim v
      rw [Finset.sum_eq_single p₀]
      · simp only [p₀, hb, ↓reduceIte]
        have hZ2 : isingZ E J h₂ = isingWeight E J h₂ σ₀ := by
          unfold isingZ
          rw [Finset.sum_eq_single σ₀ (fun σ _ hσ => (hσ (hb ▸ hcard σ)).elim)
            (fun h => (h (Finset.mem_univ σ₀)).elim)]
        rw [hZ2, div_self (isingWeight_pos E J h₂ σ₀).ne']
      · intro p _ hp; exact (hp (huniq p)).elim
      · intro h; exact (h (Finset.mem_univ p₀)).elim
  · rw [not_isEmpty_iff] at hV
    have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    let upTT : OrderedPair V → V → OrderedPair V := fun p v =>
      ⟨(Function.update p.1.1 v true, Function.update p.1.2 v true), fun u => by
        by_cases hu : u = v <;> simp [hu, p.2 u]⟩
    let upFT : OrderedPair V → V → OrderedPair V := fun p v =>
      ⟨(Function.update p.1.1 v false, Function.update p.1.2 v true), fun u => by
        by_cases hu : u = v <;> simp [hu, p.2 u]⟩
    let upFF : OrderedPair V → V → OrderedPair V := fun p v =>
      ⟨(Function.update p.1.1 v false, Function.update p.1.2 v false), fun u => by
        by_cases hu : u = v <;> simp [hu, p.2 u]⟩
    let T : (OrderedPair V → ℝ) → (OrderedPair V → ℝ) := fun μ p' =>
      (Fintype.card V : ℝ)⁻¹ * ∑ v : V, ∑ p : OrderedPair V,
        μ p * (glauberProb E J h₁ v p.1.1 * (if upTT p v = p' then 1 else 0) +
          (glauberProb E J h₂ v p.1.2 - glauberProb E J h₁ v p.1.1) *
            (if upFT p v = p' then 1 else 0) +
          (1 - glauberProb E J h₂ v p.1.2) * (if upFF p v = p' then 1 else 0))
    have hT_nonneg : ∀ μ, (∀ p, 0 ≤ μ p) → ∀ p', 0 ≤ T μ p' := by
      intro μ hμ p'
      refine mul_nonneg (inv_nonneg.mpr hVpos.le) (Finset.sum_nonneg fun v _ =>
        Finset.sum_nonneg fun p _ => mul_nonneg (hμ p) ?_)
      have hq1 := (glauberProb_pos E J h₁ v p.1.1).le
      have hq12 := glauberProb_mono E J h₁ h₂ hJ hh v p.2
      have hq2 := (glauberProb_lt_one E J h₂ v p.1.2).le
      refine add_nonneg (add_nonneg ?_ ?_) ?_
      · split_ifs <;> linarith
      · split_ifs <;> linarith
      · split_ifs <;> linarith
    have hT_sum : ∀ μ, ∑ p', T μ p' = ∑ p, μ p := by
      intro μ
      dsimp only [T]
      rw [← Finset.mul_sum, Finset.sum_comm]
      have h1 : ∀ v : V, ∑ p', ∑ p : OrderedPair V,
          μ p * (glauberProb E J h₁ v p.1.1 * (if upTT p v = p' then 1 else 0) +
            (glauberProb E J h₂ v p.1.2 - glauberProb E J h₁ v p.1.1) *
              (if upFT p v = p' then 1 else 0) +
            (1 - glauberProb E J h₂ v p.1.2) * (if upFF p v = p' then 1 else 0)) =
          ∑ p : OrderedPair V, μ p := by
        intro v
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.mul_sum]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
        ring
      simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ hVpos.ne', one_mul]
    have hT_add : ∀ μ ν, T (fun p => μ p + ν p) = fun p' => T μ p' + T ν p' := by
      intro μ ν; ext p'
      simp only [T, add_mul, Finset.sum_add_distrib, mul_add]
      ring
    have hT_smul : ∀ (c : ℝ) μ, T (fun p => c * μ p) = fun p' => c * T μ p' := by
      intro c μ; ext p'
      simp only [T, mul_assoc, ← Finset.mul_sum]
      ring
    have hT_cont : Continuous T := by
      refine continuous_pi fun p' => ?_
      refine continuous_const.mul (continuous_finset_sum _ fun v _ =>
        continuous_finset_sum _ fun p _ => (continuous_apply p).mul continuous_const)
    let p₀ : OrderedPair V := ⟨(fun _ => false, fun _ => true), fun _ => by simp⟩
    let μ₀ : OrderedPair V → ℝ := fun p => if p = p₀ then 1 else 0
    let seq : ℕ → (OrderedPair V → ℝ) := fun k => T^[k] μ₀
    have hseq_prob : ∀ k, (∀ p, 0 ≤ seq k p) ∧ ∑ p, seq k p = 1 := by
      intro k
      induction k with
      | zero =>
        refine ⟨fun p => by dsimp [seq, μ₀]; split_ifs <;> norm_num, ?_⟩
        simp [seq, μ₀]
      | succ k ih =>
        have hstep : seq (k + 1) = T (seq k) := Function.iterate_succ_apply' T k μ₀
        rw [hstep]
        exact ⟨hT_nonneg (seq k) ih.1, by rw [hT_sum, ih.2]⟩
    let cesaro : ℕ → (OrderedPair V → ℝ) := fun N p =>
      ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (N + 1), seq k p
    let S : Set (OrderedPair V → ℝ) :=
      {μ | (∀ p, 0 ≤ μ p) ∧ (∀ p, μ p ≤ 1) ∧ ∑ p, μ p = 1}
    have hS_compact : IsCompact S := by
      have hbox : IsCompact (Set.univ.pi (fun _ : OrderedPair V => Set.Icc (0 : ℝ) 1)) :=
        isCompact_univ_pi (fun _ => isCompact_Icc)
      have hclosed : IsClosed {μ : OrderedPair V → ℝ | ∑ p, μ p = 1} :=
        isClosed_eq (continuous_finset_sum _ fun p _ => continuous_apply p) continuous_const
      have hEq : S = (Set.univ.pi (fun _ : OrderedPair V => Set.Icc (0 : ℝ) 1)) ∩
          {μ : OrderedPair V → ℝ | ∑ p, μ p = 1} := by
        ext μ
        simp only [S, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies,
          Set.mem_setOf_eq]
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨fun p => ⟨h1 p, h2 p⟩, h3⟩,
               fun ⟨h12, h3⟩ => ⟨fun p => (h12 p).1, fun p => (h12 p).2, h3⟩⟩
      rw [hEq]
      exact hbox.inter_right hclosed
    have hces_mem : ∀ N, cesaro N ∈ S := by
      intro N
      have hNpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
      have hnn : ∀ p, 0 ≤ cesaro N p := fun p =>
        mul_nonneg (inv_nonneg.mpr hNpos.le) (Finset.sum_nonneg fun k _ => (hseq_prob k).1 p)
      have hsum : ∑ p, cesaro N p = 1 := by
        simp only [cesaro, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        simp_rw [(hseq_prob _).2, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        exact inv_mul_cancel₀ hNpos.ne'
      have hle1 : ∀ p, cesaro N p ≤ 1 := fun p => by
        rw [← hsum]
        exact Finset.single_le_sum (fun q _ => hnn q) (Finset.mem_univ p)
      exact ⟨hnn, hle1, hsum⟩
    rcases hS_compact.tendsto_subseq hces_mem with ⟨π, hπS, φ, hφ_mono, hφ_lim⟩
    have hT_ces : ∀ N p', T (cesaro N) p' - cesaro N p' =
        ((N + 1 : ℕ) : ℝ)⁻¹ * (seq (N + 1) p' - μ₀ p') := by
      intro N p'
      have hTsum : ∀ (m : ℕ), T (fun p => ∑ k ∈ Finset.range m, seq k p) =
          fun p' => ∑ k ∈ Finset.range m, T (seq k) p' := by
        intro m
        induction m with
        | zero =>
          ext q; simp [T]
        | succ m ihm =>
          have h1 : (fun p => ∑ k ∈ Finset.range (m + 1), seq k p) =
              fun p => (∑ k ∈ Finset.range m, seq k p) + seq m p := by
            ext p; rw [Finset.sum_range_succ]
          rw [h1, hT_add, ihm]
          ext q; rw [Finset.sum_range_succ]
      have hTc : T (cesaro N) p' =
          ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (N + 1), seq (k + 1) p' := by
        have h1 : cesaro N = fun p => ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (N + 1), seq k p := rfl
        rw [h1, hT_smul, hTsum]
        dsimp only
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        exact congrFun (Function.iterate_succ_apply' T k μ₀).symm p'
      rw [hTc]
      dsimp only [cesaro]
      rw [← mul_sub]
      congr 1
      have htele : ∀ m, (∑ k ∈ Finset.range m, seq (k + 1) p') - (∑ k ∈ Finset.range m, seq k p') =
          seq m p' - seq 0 p' := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ]; linarith
      exact htele (N + 1)
    have hTπ : T π = π := by
      have hlim1 : Tendsto (fun m => T (cesaro (φ m)) - cesaro (φ m)) atTop (nhds (T π - π)) :=
        (hT_cont.continuousAt.tendsto.comp hφ_lim).sub hφ_lim
      have hlim2 : Tendsto (fun m => T (cesaro (φ m)) - cesaro (φ m)) atTop (nhds 0) := by
        rw [tendsto_pi_nhds]
        intro p'
        have hbd : ∀ m, ‖T (cesaro (φ m)) p' - cesaro (φ m) p'‖ ≤ ((φ m + 1 : ℕ) : ℝ)⁻¹ * 2 := by
          intro m
          rw [hT_ces (φ m) p', Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
          have h1 := (hseq_prob (φ m + 1)).1 p'
          have h2 : seq (φ m + 1) p' ≤ 1 := by
            rw [← (hseq_prob (φ m + 1)).2]
            exact Finset.single_le_sum (fun q _ => (hseq_prob (φ m + 1)).1 q) (Finset.mem_univ p')
          have h3 : 0 ≤ μ₀ p' := by dsimp [μ₀]; split_ifs <;> norm_num
          have h4 : μ₀ p' ≤ 1 := by dsimp [μ₀]; split_ifs <;> norm_num
          rw [abs_le]; constructor <;> linarith
        have hzero : Tendsto (fun m => ((φ m + 1 : ℕ) : ℝ)⁻¹ * 2) atTop (nhds 0) := by
          have hφ_inf : Tendsto (fun m => ((φ m + 1 : ℕ) : ℝ)) atTop atTop :=
            (tendsto_natCast_atTop_atTop.comp
              ((tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop))
          simpa using (tendsto_inv_atTop_zero.comp hφ_inf).mul_const (2 : ℝ)
        exact squeeze_zero_norm hbd hzero
      exact sub_eq_zero.mp (tendsto_nhds_unique hlim1 hlim2)
    let marg1 : (V → Bool) → ℝ := fun a => ∑ p : OrderedPair V, if p.1.1 = a then π p else 0
    let marg2 : (V → Bool) → ℝ := fun b => ∑ p : OrderedPair V, if p.1.2 = b then π p else 0
    have hmarg1_sum : ∑ a, marg1 a = 1 := by
      simp only [marg1]
      rw [Finset.sum_comm]
      simp [hπS.2.2]
    have hmarg2_sum : ∑ b, marg2 b = 1 := by
      simp only [marg2]
      rw [Finset.sum_comm]
      simp [hπS.2.2]
    have hmarg1_stat : glauberStep E J h₁ marg1 = marg1 := by
      ext a
      have h1 : marg1 a = ∑ p' : OrderedPair V, if p'.1.1 = a then T π p' else 0 := by
        simp only [marg1, hTπ]
      rw [h1]
      dsimp only [T]
      have hswap :
          (∑ p' : OrderedPair V, if p'.1.1 = a then
            (Fintype.card V : ℝ)⁻¹ * ∑ v : V, ∑ p : OrderedPair V,
              π p * (glauberProb E J h₁ v p.1.1 * (if upTT p v = p' then 1 else 0) +
                (glauberProb E J h₂ v p.1.2 - glauberProb E J h₁ v p.1.1) *
                  (if upFT p v = p' then 1 else 0) +
                (1 - glauberProb E J h₂ v p.1.2) * (if upFF p v = p' then 1 else 0))
            else 0) =
          glauberStep E J h₁ marg1 a := by
        have hstep1 :
            (∑ p' : OrderedPair V, if p'.1.1 = a then
              (Fintype.card V : ℝ)⁻¹ * ∑ v : V, ∑ p : OrderedPair V,
                π p * (glauberProb E J h₁ v p.1.1 * (if upTT p v = p' then 1 else 0) +
                  (glauberProb E J h₂ v p.1.2 - glauberProb E J h₁ v p.1.1) *
                    (if upFT p v = p' then 1 else 0) +
                  (1 - glauberProb E J h₂ v p.1.2) * (if upFF p v = p' then 1 else 0))
              else 0) =
            (Fintype.card V : ℝ)⁻¹ * ∑ v : V, ∑ p : OrderedPair V,
              π p * (glauberProb E J h₁ v p.1.1 * (if Function.update p.1.1 v true = a then 1 else 0) +
                (1 - glauberProb E J h₁ v p.1.1) * (if Function.update p.1.1 v false = a then 1 else 0)) := by
          have hmove : ∀ p' : OrderedPair V,
              (if p'.1.1 = a then (Fintype.card V : ℝ)⁻¹ * ∑ v : V, ∑ p : OrderedPair V,
                π p * (glauberProb E J h₁ v p.1.1 * (if upTT p v = p' then 1 else 0) +
                  (glauberProb E J h₂ v p.1.2 - glauberProb E J h₁ v p.1.1) *
                    (if upFT p v = p' then 1 else 0) +
                  (1 - glauberProb E J h₂ v p.1.2) * (if upFF p v = p' then 1 else 0))
              else 0) =
              (Fintype.card V : ℝ)⁻¹ * ∑ v : V, ∑ p : OrderedPair V,
                π p * (glauberProb E J h₁ v p.1.1 *
                    (if p'.1.1 = a then (if upTT p v = p' then 1 else 0) else 0) +
                  (glauberProb E J h₂ v p.1.2 - glauberProb E J h₁ v p.1.1) *
                    (if p'.1.1 = a then (if upFT p v = p' then 1 else 0) else 0) +
                  (1 - glauberProb E J h₂ v p.1.2) *
                    (if p'.1.1 = a then (if upFF p v = p' then 1 else 0) else 0)) := by
            intro p'; split_ifs <;> simp
          simp_rw [hmove, ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.mul_sum]
          congr 1
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          have hsum_ite : ∀ q : OrderedPair V,
              (∑ p' : OrderedPair V, if p'.1.1 = a then (if q = p' then (1 : ℝ) else 0) else 0) =
              if q.1.1 = a then 1 else 0 := by
            intro q
            rw [Finset.sum_eq_single q]
            · simp
            · intro p' _ hp'; split_ifs with h1 h2
              · exact (hp' h2.symm).elim
              · rfl
              · rfl
            · intro hq; exact (hq (Finset.mem_univ q)).elim
          rw [hsum_ite (upTT p v), hsum_ite (upFT p v), hsum_ite (upFF p v)]
          dsimp [upTT, upFT, upFF]
          ring
        rw [hstep1]
        unfold glauberStep
        congr 1
        refine Finset.sum_congr rfl fun v _ => ?_
        have hgroup :
            (∑ τ : V → Bool, marg1 τ * (glauberProb E J h₁ v τ *
                (if Function.update τ v true = a then 1 else 0) +
              (1 - glauberProb E J h₁ v τ) *
                (if Function.update τ v false = a then 1 else 0))) =
            ∑ p : OrderedPair V, π p * (glauberProb E J h₁ v p.1.1 *
                (if Function.update p.1.1 v true = a then 1 else 0) +
              (1 - glauberProb E J h₁ v p.1.1) *
                (if Function.update p.1.1 v false = a then 1 else 0)) := by
          simp only [marg1, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_eq_single p.1.1]
          · simp
          · intro τ _ hτ; simp [hτ.symm]
          · intro h; exact (h (Finset.mem_univ _)).elim
        exact hgroup.symm
      exact hswap.symm
    have hmarg2_stat : glauberStep E J h₂ marg2 = marg2 := by
      ext b
      have h1 : marg2 b = ∑ p' : OrderedPair V, if p'.1.2 = b then T π p' else 0 := by
        simp only [marg2, hTπ]
      rw [h1]
      have hstep1 :
          (∑ p' : OrderedPair V, if p'.1.2 = b then T π p' else 0) =
          (Fintype.card V : ℝ)⁻¹ * ∑ v : V, ∑ p : OrderedPair V,
            π p * (glauberProb E J h₂ v p.1.2 * (if Function.update p.1.2 v true = b then 1 else 0) +
              (1 - glauberProb E J h₂ v p.1.2) * (if Function.update p.1.2 v false = b then 1 else 0)) := by
        have hmove : ∀ p' : OrderedPair V,
            (if p'.1.2 = b then T π p' else 0) =
            (Fintype.card V : ℝ)⁻¹ * ∑ v : V, ∑ p : OrderedPair V,
              π p * (glauberProb E J h₁ v p.1.1 *
                  (if p'.1.2 = b then (if upTT p v = p' then 1 else 0) else 0) +
                (glauberProb E J h₂ v p.1.2 - glauberProb E J h₁ v p.1.1) *
                  (if p'.1.2 = b then (if upFT p v = p' then 1 else 0) else 0) +
                (1 - glauberProb E J h₂ v p.1.2) *
                  (if p'.1.2 = b then (if upFF p v = p' then 1 else 0) else 0)) := by
          intro p'; dsimp only [T]; split_ifs <;> simp
        simp_rw [hmove, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.mul_sum]
        congr 1
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        have hsum_ite : ∀ q : OrderedPair V,
            (∑ p' : OrderedPair V, if p'.1.2 = b then (if q = p' then (1 : ℝ) else 0) else 0) =
            if q.1.2 = b then 1 else 0 := by
          intro q
          rw [Finset.sum_eq_single q]
          · simp
          · intro p' _ hp'; split_ifs with h1 h2
            · exact (hp' h2.symm).elim
            · rfl
            · rfl
          · intro hq; exact (hq (Finset.mem_univ q)).elim
        rw [hsum_ite (upTT p v), hsum_ite (upFT p v), hsum_ite (upFF p v)]
        dsimp [upTT, upFT, upFF]
        ring
      rw [hstep1]
      unfold glauberStep
      congr 1
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [marg2, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single p.1.2]
      · simp
      · intro τ _ hτ; simp [hτ.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    exact ⟨π, hπS.1, glauber_unique_stationary E J h₁ marg1 hmarg1_stat hmarg1_sum,
      glauber_unique_stationary E J h₂ marg2 hmarg2_stat hmarg2_sum⟩

private lemma isingExpect_sub_abs_le_of_le_field {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h₁ h₂ : V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (hh : ∀ v, h₁ v ≤ h₂ v)
    (S : Finset V) (f : (V → Bool) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hf_bd : ∀ σ, |f σ| ≤ M)
    (hf_dep : ∀ σ₁ σ₂, (∀ v ∈ S, σ₁ v = σ₂ v) → f σ₁ = f σ₂) :
    |isingExpect E J h₂ f - isingExpect E J h₁ f| ≤
      M * ∑ v ∈ S, (isingExpect E J h₂ (fun σ => isingSpin (σ v)) -
        isingExpect E J h₁ (fun σ => isingSpin (σ v))) := by
  rcases ising_monotone_coupling E J h₁ h₂ hJ hh with ⟨π, hπ_nn, hπ1, hπ2⟩
  have hexp1 : ∀ g : (V → Bool) → ℝ, isingExpect E J h₁ g = ∑ p : OrderedPair V, π p * g p.1.1 := by
    intro g
    unfold isingExpect
    rw [Finset.sum_div]
    calc
      ∑ a : V → Bool, isingWeight E J h₁ a * g a / isingZ E J h₁
          = ∑ a : V → Bool, (isingWeight E J h₁ a / isingZ E J h₁) * g a :=
            Finset.sum_congr rfl fun a _ => by ring
      _ = ∑ a : V → Bool, (∑ p : OrderedPair V, if p.1.1 = a then π p else 0) * g a :=
            Finset.sum_congr rfl fun a _ => by rw [hπ1 a]
      _ = ∑ p : OrderedPair V, π p * g p.1.1 := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_eq_single p.1.1]
            · simp
            · intro a _ ha; simp [ha.symm]
            · intro h; exact (h (Finset.mem_univ _)).elim
  have hexp2 : ∀ g : (V → Bool) → ℝ, isingExpect E J h₂ g = ∑ p : OrderedPair V, π p * g p.1.2 := by
    intro g
    unfold isingExpect
    rw [Finset.sum_div]
    calc
      ∑ b : V → Bool, isingWeight E J h₂ b * g b / isingZ E J h₂
          = ∑ b : V → Bool, (isingWeight E J h₂ b / isingZ E J h₂) * g b :=
            Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ b : V → Bool, (∑ p : OrderedPair V, if p.1.2 = b then π p else 0) * g b :=
            Finset.sum_congr rfl fun b _ => by rw [hπ2 b]
      _ = ∑ p : OrderedPair V, π p * g p.1.2 := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_eq_single p.1.2]
            · simp
            · intro b _ hb; simp [hb.symm]
            · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hexp2 f, hexp1 f, ← Finset.sum_sub_distrib]
  have hpoint : ∀ p : OrderedPair V,
      |f p.1.2 - f p.1.1| ≤ M * ∑ v ∈ S, (isingSpin (p.1.2 v) - isingSpin (p.1.1 v)) := by
    intro p
    by_cases heq : ∀ v ∈ S, p.1.1 v = p.1.2 v
    · rw [hf_dep p.1.2 p.1.1 (fun v hv => (heq v hv).symm), sub_self, abs_zero]
      exact mul_nonneg hM (Finset.sum_nonneg fun v _ =>
        sub_nonneg.mpr (isingSpin_mono_bool (p.2 v)))
    · push_neg at heq
      rcases heq with ⟨v₀, hv₀S, hv₀ne⟩
      have hterm_nn : ∀ v ∈ S, 0 ≤ isingSpin (p.1.2 v) - isingSpin (p.1.1 v) := fun v _ =>
        sub_nonneg.mpr (isingSpin_mono_bool (p.2 v))
      have hv₀_val : isingSpin (p.1.2 v₀) - isingSpin (p.1.1 v₀) = 2 := by
        have hle := p.2 v₀
        cases h1 : p.1.1 v₀ <;> cases h2 : p.1.2 v₀
        · exact (hv₀ne (h1.trans h2.symm)).elim
        · simp [isingSpin]; norm_num
        · rw [h1, h2] at hle; exact absurd hle (by decide)
        · exact (hv₀ne (h1.trans h2.symm)).elim
      have hsum_ge : 2 ≤ ∑ v ∈ S, (isingSpin (p.1.2 v) - isingSpin (p.1.1 v)) := by
        rw [← hv₀_val]
        exact Finset.single_le_sum hterm_nn hv₀S
      calc |f p.1.2 - f p.1.1| ≤ |f p.1.2| + |f p.1.1| := abs_sub _ _
        _ ≤ M + M := add_le_add (hf_bd _) (hf_bd _)
        _ = M * 2 := by ring
        _ ≤ M * ∑ v ∈ S, (isingSpin (p.1.2 v) - isingSpin (p.1.1 v)) :=
            mul_le_mul_of_nonneg_left hsum_ge hM
  calc
    |∑ p : OrderedPair V, (π p * f p.1.2 - π p * f p.1.1)|
        ≤ ∑ p : OrderedPair V, |π p * (f p.1.2 - f p.1.1)| := by
          have hrew : (fun p : OrderedPair V => π p * f p.1.2 - π p * f p.1.1) =
              fun p => π p * (f p.1.2 - f p.1.1) := funext fun p => by ring
          rw [hrew]
          exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ p : OrderedPair V, π p * |f p.1.2 - f p.1.1| := by
          refine Finset.sum_congr rfl fun p _ => by rw [abs_mul, abs_of_nonneg (hπ_nn p)]
    _ ≤ ∑ p : OrderedPair V, π p * (M * ∑ v ∈ S, (isingSpin (p.1.2 v) - isingSpin (p.1.1 v))) :=
          Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hpoint p) (hπ_nn p)
    _ = M * ∑ v ∈ S, (∑ p : OrderedPair V, π p * isingSpin (p.1.2 v) -
          ∑ p : OrderedPair V, π p * isingSpin (p.1.1 v)) := by
          simp_rw [← mul_assoc, mul_comm _ M, mul_assoc, ← Finset.mul_sum]
          congr 1
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => by
            simp_rw [mul_sub, Finset.sum_sub_distrib]
    _ = M * ∑ v ∈ S, (isingExpect E J h₂ (fun σ => isingSpin (σ v)) -
          isingExpect E J h₁ (fun σ => isingSpin (σ v))) := by
          congr 1; refine Finset.sum_congr rfl fun v _ => by rw [hexp2, hexp1]

private lemma isingExpect_flip_field {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ) (f : (V → Bool) → ℝ) :
    isingExpect E J (-h) f = isingExpect E J h (fun σ => f (fun v => !σ v)) := by
  let flip : (V → Bool) ≃ (V → Bool) :=
    { toFun := fun σ v => !σ v
      invFun := fun σ v => !σ v
      left_inv := fun σ => by ext v; simp
      right_inv := fun σ => by ext v; simp }
  have hH : ∀ σ, isingEnergy E J (-h) (flip σ) = isingEnergy E J h σ := by
    intro σ
    unfold isingEnergy
    congr 1
    · refine Finset.sum_congr rfl fun e _ => ?_
      induction e using Sym2.ind with
      | _ u v => simp [edgeSpin_mk, flip, isingSpin_not]
    · refine Finset.sum_congr rfl fun v _ => ?_
      simp [flip, isingSpin_not]
  have hW : ∀ σ, isingWeight E J (-h) (flip σ) = isingWeight E J h σ := fun σ => by
    simp [isingWeight, hH]
  have hZ : isingZ E J (-h) = isingZ E J h := by
    unfold isingZ
    rw [← Equiv.sum_comp flip]
    exact Finset.sum_congr rfl fun σ _ => hW σ
  unfold isingExpect
  rw [hZ, ← Equiv.sum_comp flip]
  congr 1
  exact Finset.sum_congr rfl fun σ _ => by rw [hW σ]; rfl

/-! ### Section 3: Relating `signGibbsKernel` to `isingExpect` and Finite-Volume DLR -/

private def JΛ {d : ℕ} (β : ℝ) (r : Site d → ℝ) (Λ : Finset (Site d)) : Sym2 Λ → ℝ :=
  fun e => embeddedCoupling β r (Sym2.map Subtype.val e)

private def boundaryField {d : ℕ} (β : ℝ) (r : Site d → ℝ) (Λ : Finset (Site d))
    (τ : SignConfig d) (x : Λ) : ℝ :=
  ∑ y ∈ (nnNeighbors x.1).filter (· ∉ Λ), β * r x.1 * r y * isingSpin (τ y)

private def plusField {d : ℕ} (β : ℝ) (r : Site d → ℝ) (Λ : Finset (Site d)) (x : Λ) : ℝ :=
  ∑ y ∈ (nnNeighbors x.1).filter (· ∉ Λ), β * r x.1 * r y

private lemma boundaryField_true {d : ℕ} (β : ℝ) (r : Site d → ℝ) (Λ : Finset (Site d)) :
    boundaryField β r Λ (fun _ => true) = plusField β r Λ := by
  ext x; simp [boundaryField, plusField, isingSpin]

private lemma boundaryField_false {d : ℕ} (β : ℝ) (r : Site d → ℝ) (Λ : Finset (Site d)) :
    boundaryField β r Λ (fun _ => false) = -plusField β r Λ := by
  ext x
  simp [boundaryField, plusField, isingSpin, ← Finset.sum_neg_distrib]

private lemma JΛ_nonneg {d : ℕ} {β : ℝ} {r : Site d → ℝ} (hβ : 0 ≤ β) (hr : ∀ x, 0 ≤ r x)
    (Λ : Finset (Site d)) (e : Sym2 Λ) : 0 ≤ JΛ β r Λ e := by
  induction e using Sym2.ind with
  | _ x y =>
    simp only [JΛ, Sym2.map_mk, embeddedCoupling, Sym2.lift_mk]
    exact mul_nonneg (mul_nonneg hβ (hr x.1)) (hr y.1)

private lemma JΛ_pos {d : ℕ} {β : ℝ} {r : Site d → ℝ} (hβ : 0 < β) (hr : ∀ x, 0 < r x)
    (Λ : Finset (Site d)) (e : Sym2 Λ) : 0 < JΛ β r Λ e := by
  induction e using Sym2.ind with
  | _ x y =>
    simp only [JΛ, Sym2.map_mk, embeddedCoupling, Sym2.lift_mk]
    exact mul_pos (mul_pos hβ (hr x.1)) (hr y.1)

private lemma plusField_nonneg {d : ℕ} {β : ℝ} {r : Site d → ℝ} (hβ : 0 ≤ β) (hr : ∀ x, 0 ≤ r x)
    (Λ : Finset (Site d)) (x : Λ) : 0 ≤ plusField β r Λ x := by
  refine Finset.sum_nonneg fun y _ => mul_nonneg (mul_nonneg hβ (hr x.1)) (hr y)

private lemma abs_boundaryField_le_plusField {d : ℕ} {β : ℝ} {r : Site d → ℝ}
    (hβ : 0 ≤ β) (hr : ∀ x, 0 ≤ r x) (Λ : Finset (Site d)) (τ : SignConfig d) (x : Λ) :
    |boundaryField β r Λ τ x| ≤ plusField β r Λ x := by
  calc
    |boundaryField β r Λ τ x|
        ≤ ∑ y ∈ (nnNeighbors x.1).filter (· ∉ Λ), |β * r x.1 * r y * isingSpin (τ y)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = plusField β r Λ x := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg hβ (hr x.1)) (hr y))]
          cases τ y <;> simp [isingSpin]

private lemma boundaryField_le_plusField {d : ℕ} {β : ℝ} {r : Site d → ℝ}
    (hβ : 0 ≤ β) (hr : ∀ x, 0 ≤ r x) (Λ : Finset (Site d)) (τ : SignConfig d) (x : Λ) :
    boundaryField β r Λ τ x ≤ plusField β r Λ x :=
  le_trans (le_abs_self _) (abs_boundaryField_le_plusField hβ hr Λ τ x)

private lemma neg_plusField_le_boundaryField {d : ℕ} {β : ℝ} {r : Site d → ℝ}
    (hβ : 0 ≤ β) (hr : ∀ x, 0 ≤ r x) (Λ : Finset (Site d)) (τ : SignConfig d) (x : Λ) :
    -plusField β r Λ x ≤ boundaryField β r Λ τ x :=
  neg_le_of_abs_le (abs_boundaryField_le_plusField hβ hr Λ τ x)

private lemma boundaryEdges_eq_biUnion {d : ℕ} (Λ : Finset (Site d)) :
    boundaryEdges Λ = Λ.attach.biUnion
      (fun x => ((nnNeighbors x.1).filter (· ∉ Λ)).image (fun y => s(x.1, y))) := by
  ext e
  simp only [boundaryEdges, touchingEdges, Finset.mem_filter, Finset.mem_biUnion,
    Finset.mem_image, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨⟨x, hx, y, hy, rfl⟩, hnot⟩
    have hy_out : y ∉ Λ := by
      intro hy_in
      apply hnot
      intro v hv
      rw [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl <;> assumption
    exact ⟨⟨x, hx⟩, y, ⟨hy, hy_out⟩, rfl⟩
  · rintro ⟨⟨x, hx⟩, y, ⟨hy, hy_out⟩, rfl⟩
    refine ⟨⟨x, hx, y, hy, rfl⟩, ?_⟩
    intro hAll
    exact hy_out (hAll y (Sym2.mem_mk_right x y))

private lemma sum_touchingEdges_eq_isingEnergy {d : ℕ} (β : ℝ) (r : Site d → ℝ)
    (Λ : Finset (Site d)) (σ : Λ → Bool) (τ : SignConfig d) :
    (∑ e ∈ touchingEdges Λ, embeddedCoupling β r e * edgeSpin (glueSign Λ σ τ) e) =
      isingEnergy (internalEdgesSub Λ) (JΛ β r Λ) (boundaryField β r Λ τ) σ := by
  have hsplit : (∑ e ∈ touchingEdges Λ, embeddedCoupling β r e * edgeSpin (glueSign Λ σ τ) e) =
      (∑ e ∈ internalEdges Λ, embeddedCoupling β r e * edgeSpin (glueSign Λ σ τ) e) +
      (∑ e ∈ boundaryEdges Λ, embeddedCoupling β r e * edgeSpin (glueSign Λ σ τ) e) := by
    unfold internalEdges boundaryEdges
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  unfold isingEnergy
  congr 1
  · rw [← image_internalEdgesSub Λ, Finset.sum_image]
    · refine Finset.sum_congr rfl fun e _ => ?_
      induction e using Sym2.ind with
      | _ x y =>
        simp [JΛ, edgeSpin_mk, glueSign, x.2, y.2]
    · intro e₁ _ e₂ _ hEq
      exact Sym2.map.injective Subtype.val_injective hEq
  · rw [boundaryEdges_eq_biUnion Λ, Finset.sum_biUnion]
    · rw [← Finset.univ_eq_attach]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_image]
      · simp only [boundaryField, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y hy => ?_
        have hy_out : y ∉ Λ := (Finset.mem_filter.mp hy).2
        simp only [embeddedCoupling, Sym2.lift_mk, edgeSpin_mk, glueSign, x.2, hy_out,
          ↓reduceDIte]
        ring
      · intro y₁ hy₁ y₂ hy₂ hEq
        have hy₂_out : y₂ ∉ Λ := (Finset.mem_filter.mp hy₂).2
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · exact (hy₂_out (h ▸ x.2)).elim
    · intro x₁ _ x₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      simp only [Finset.mem_image, Finset.mem_filter] at he₁ he₂
      rcases he₁ with ⟨y₁, ⟨_, hy₁_out⟩, rfl⟩
      rcases he₂ with ⟨y₂, ⟨_, hy₂_out⟩, hEq⟩
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨hx, _⟩ | ⟨hx, _⟩
      · exact hne (Subtype.ext hx.symm)
      · exact hy₁_out (hx ▸ x₂.2)

private lemma signGibbsKernel_apply {d : ℕ} (β : ℝ) (r : Site d → ℝ)
    (Λ : Finset (Site d)) (τ : SignConfig d) (A : Set (SignConfig d)) :
    signGibbsKernel β r Λ τ A =
      ∑ σ : Λ → Bool,
        ENNReal.ofReal (isingWeight (internalEdgesSub Λ) (JΛ β r Λ) (boundaryField β r Λ τ) σ /
          isingZ (internalEdgesSub Λ) (JΛ β r Λ) (boundaryField β r Λ τ)) *
        Measure.dirac (glueSign Λ σ τ) A := by
  unfold signGibbsKernel
  simp_rw [sum_touchingEdges_eq_isingEnergy]
  simp only [Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  rfl

private instance signGibbsKernel_isProbabilityMeasure {d : ℕ} (β : ℝ) (r : Site d → ℝ)
    (Λ : Finset (Site d)) (τ : SignConfig d) :
    IsProbabilityMeasure (signGibbsKernel β r Λ τ) := by
  refine ⟨?_⟩
  rw [signGibbsKernel_apply]
  simp only [measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun σ _ => div_nonneg (isingWeight_pos _ _ _ _).le
    (isingZ_pos _ _ _).le)]
  rw [← Finset.sum_div]
  change ENNReal.ofReal (isingZ _ _ _ / isingZ _ _ _) = 1
  rw [div_self (isingZ_pos _ _ _).ne', ENNReal.ofReal_one]

private lemma integral_signGibbsKernel_eq_isingExpect {d : ℕ} (β : ℝ) (r : Site d → ℝ)
    (Λ : Finset (Site d)) (τ : SignConfig d) (F : SignConfig d → ℝ) :
    ∫ η, F η ∂(signGibbsKernel β r Λ τ) =
      isingExpect (internalEdgesSub Λ) (JΛ β r Λ) (boundaryField β r Λ τ)
        (fun σ => F (glueSign Λ σ τ)) := by
  unfold signGibbsKernel
  simp_rw [sum_touchingEdges_eq_isingEnergy]
  change ∫ η, F η ∂(∑ σ : Λ → Bool,
      ENNReal.ofReal (isingWeight (internalEdgesSub Λ) (JΛ β r Λ) (boundaryField β r Λ τ) σ /
        isingZ (internalEdgesSub Λ) (JΛ β r Λ) (boundaryField β r Λ τ)) •
        Measure.dirac (glueSign Λ σ τ)) = _
  have hint : ∀ σ ∈ (Finset.univ : Finset (Λ → Bool)),
      Integrable F
        (ENNReal.ofReal (isingWeight (internalEdgesSub Λ) (JΛ β r Λ) (boundaryField β r Λ τ) σ /
          isingZ (internalEdgesSub Λ) (JΛ β r Λ) (boundaryField β r Λ τ)) •
          Measure.dirac (glueSign Λ σ τ)) := fun σ _ =>
    (integrable_dirac (a := glueSign Λ σ τ) (f := F) (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_finset_sum_measure hint]
  unfold isingExpect
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (div_nonneg (isingWeight_pos _ _ _ _).le
    (isingZ_pos _ _ _).le), integral_dirac, smul_eq_mul]
  ring

private lemma signGibbsKernel_comp_of_subset {d : ℕ} (β : ℝ) (r : Site d → ℝ)
    {Λ Λ' : Finset (Site d)} (hΛ : Λ ⊆ Λ') (τ₀ : SignConfig d) (F : SignConfig d → ℝ) :
    ∫ τ, (∫ η, F η ∂(signGibbsKernel β r Λ τ)) ∂(signGibbsKernel β r Λ' τ₀) =
      ∫ η, F η ∂(signGibbsKernel β r Λ' τ₀) := by
  rw [integral_signGibbsKernel_eq_isingExpect, integral_signGibbsKernel_eq_isingExpect]
  simp_rw [integral_signGibbsKernel_eq_isingExpect]
  -- Reindex `Λ' → Bool` via `(Λ → Bool) × (↥(Λ' \ Λ) → Bool)`
  let split : (Λ' → Bool) ≃ (Λ → Bool) × (↥(Λ' \ Λ) → Bool) :=
    { toFun := fun σ' => (fun x => σ' ⟨x.1, hΛ x.2⟩, fun y => σ' ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩)
      invFun := fun p x => if hx : x.1 ∈ Λ then p.1 ⟨x.1, hx⟩ else p.2 ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩
      left_inv := fun σ' => by ext x; by_cases hx : x.1 ∈ Λ <;> simp [hx]
      right_inv := fun ⟨σ₁, σ₂⟩ => by
        ext x
        · simp [x.2]
        · have hx : x.1 ∉ Λ := (Finset.mem_sdiff.mp x.2).2
          simp [hx] }
  let w' : (Λ' → Bool) → ℝ := fun σ' =>
    Real.exp (∑ e ∈ touchingEdges Λ', embeddedCoupling β r e * edgeSpin (glueSign Λ' σ' τ₀) e)
  let Z' : ℝ := ∑ σ' : Λ' → Bool, w' σ'
  have hw'_eq : ∀ σ', isingWeight (internalEdgesSub Λ') (JΛ β r Λ') (boundaryField β r Λ' τ₀) σ' = w' σ' :=
    fun σ' => by simp [w', isingWeight, sum_touchingEdges_eq_isingEnergy]
  have hZ'_eq : isingZ (internalEdgesSub Λ') (JΛ β r Λ') (boundaryField β r Λ' τ₀) = Z' := by
    simp [Z', isingZ, hw'_eq]
  have hZ'_pos : 0 < Z' := hZ'_eq ▸ isingZ_pos _ _ _
  let wIn : (↥(Λ' \ Λ) → Bool) → (Λ → Bool) → ℝ := fun σ₂ σ₁ =>
    Real.exp (∑ e ∈ touchingEdges Λ,
      embeddedCoupling β r e * edgeSpin (glueSign Λ' (split.symm (σ₁, σ₂)) τ₀) e)
  let wOut : (↥(Λ' \ Λ) → Bool) → ℝ := fun σ₂ =>
    Real.exp (∑ e ∈ touchingEdges Λ' \ touchingEdges Λ,
      embeddedCoupling β r e * edgeSpin (glueSign Λ' (split.symm (fun _ => false, σ₂)) τ₀) e)
  have hfact : ∀ σ₁ σ₂, w' (split.symm (σ₁, σ₂)) = wIn σ₂ σ₁ * wOut σ₂ := by
    intro σ₁ σ₂
    dsimp only [w', wIn, wOut]
    rw [← Real.exp_add]
    congr 1
    rw [← Finset.sum_sdiff (touchingEdges_subset_of_subset hΛ), add_comm]
    congr 1
    refine Finset.sum_congr rfl fun e he => ?_
    have hnot : e ∉ touchingEdges Λ := (Finset.mem_sdiff.mp he).2
    have htouch : e ∈ touchingEdges Λ' := (Finset.mem_sdiff.mp he).1
    congr 1
    induction e using Sym2.ind with
    | _ a b =>
      have hnn : b ∈ nnNeighbors a := by
        simp only [touchingEdges, Finset.mem_biUnion, Finset.mem_image] at htouch
        rcases htouch with ⟨u, _, v, hv, hEq⟩
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hv
        · exact mem_nnNeighbors_comm.mp hv
      have ha : a ∉ Λ := by
        intro ha_in
        apply hnot
        simp only [touchingEdges, Finset.mem_biUnion, Finset.mem_image]
        exact ⟨a, ha_in, b, hnn, rfl⟩
      have hb : b ∉ Λ := by
        intro hb_in
        apply hnot
        simp only [touchingEdges, Finset.mem_biUnion, Finset.mem_image]
        exact ⟨b, hb_in, a, mem_nnNeighbors_comm.mp hnn, Sym2.eq_swap⟩
      simp [edgeSpin_mk, glueSign, split, ha, hb]
  have hglue_eq : ∀ σ₁ σ₁' σ₂,
      glueSign Λ σ₁' (glueSign Λ' (split.symm (σ₁, σ₂)) τ₀) =
        glueSign Λ' (split.symm (σ₁', σ₂)) τ₀ := by
    intro σ₁ σ₁' σ₂
    ext x
    by_cases hxΛ : x ∈ Λ
    · simp [glueSign, split, hxΛ, hΛ hxΛ]
    · by_cases hxΛ' : x ∈ Λ' <;> simp [glueSign, split, hxΛ, hxΛ']
  have hwIn_eq : ∀ σ₁ σ₁' σ₂,
      isingWeight (internalEdgesSub Λ) (JΛ β r Λ)
        (boundaryField β r Λ (glueSign Λ' (split.symm (σ₁, σ₂)) τ₀)) σ₁' = wIn σ₂ σ₁' := by
    intro σ₁ σ₁' σ₂
    simp only [isingWeight, wIn, ← sum_touchingEdges_eq_isingEnergy, hglue_eq]
  unfold isingExpect
  simp_rw [hw'_eq, hZ'_eq]
  congr 1
  rw [← Equiv.sum_comp split.symm, ← Equiv.sum_comp split.symm, Fintype.sum_prod_type_right,
    Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun σ₂ _ => ?_
  have hZin_pos : 0 < ∑ σ₁ : Λ → Bool, wIn σ₂ σ₁ :=
    Finset.sum_pos (fun σ₁ _ => Real.exp_pos _) Finset.univ_nonempty
  have hinner : ∀ σ₁ : Λ → Bool,
      (∑ σ₁' : Λ → Bool,
        isingWeight (internalEdgesSub Λ) (JΛ β r Λ)
          (boundaryField β r Λ (glueSign Λ' (split.symm (σ₁, σ₂)) τ₀)) σ₁' *
          F (glueSign Λ σ₁' (glueSign Λ' (split.symm (σ₁, σ₂)) τ₀))) /
        isingZ (internalEdgesSub Λ) (JΛ β r Λ)
          (boundaryField β r Λ (glueSign Λ' (split.symm (σ₁, σ₂)) τ₀)) =
      (∑ σ₁' : Λ → Bool, wIn σ₂ σ₁' * F (glueSign Λ' (split.symm (σ₁', σ₂)) τ₀)) /
        (∑ σ₁' : Λ → Bool, wIn σ₂ σ₁') := by
    intro σ₁
    unfold isingZ
    simp_rw [hwIn_eq σ₁ _ σ₂, hglue_eq σ₁ _ σ₂]
  simp_rw [hinner, hfact, mul_assoc, ← Finset.sum_mul]
  rw [mul_comm (wOut σ₂), ← mul_assoc, mul_div_cancel₀ _ hZin_pos.ne', Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ₁' _ => by ring

private def signProd {d : ℕ} (A : Finset (Site d)) (σ : SignConfig d) : ℝ :=
  ∏ x ∈ A, isingSpin (σ x)

private def flipSign {d : ℕ} (σ : SignConfig d) : SignConfig d :=
  fun x => !σ x

private lemma measurable_flipSign {d : ℕ} : Measurable (flipSign (d := d)) :=
  measurable_pi_iff.mpr fun x => (measurable_of_finite (fun b : Bool => !b)).comp (measurable_pi_apply x)

private lemma signGibbsKernel_map_flipSign {d : ℕ} (β : ℝ) (r : Site d → ℝ)
    (Λ : Finset (Site d)) (τ : SignConfig d) :
    (signGibbsKernel β r Λ τ).map flipSign = signGibbsKernel β r Λ (flipSign τ) := by
  ext A hA
  rw [Measure.map_apply measurable_flipSign hA, signGibbsKernel_apply, signGibbsKernel_apply]
  let flipΛ : (Λ → Bool) ≃ (Λ → Bool) :=
    { toFun := fun σ x => !σ x
      invFun := fun σ x => !σ x
      left_inv := fun σ => by ext x; simp
      right_inv := fun σ => by ext x; simp }
  rw [← Equiv.sum_comp flipΛ]
  have hbf : boundaryField β r Λ (flipSign τ) = -boundaryField β r Λ τ := by
    ext x
    simp [boundaryField, flipSign, isingSpin_not, ← Finset.sum_neg_distrib]
  have hW : ∀ σ : Λ → Bool,
      isingWeight (internalEdgesSub Λ) (JΛ β r Λ) (boundaryField β r Λ τ) (flipΛ σ) =
        isingWeight (internalEdgesSub Λ) (JΛ β r Λ) (boundaryField β r Λ (flipSign τ)) σ := by
    intro σ
    rw [hbf]
    unfold isingWeight isingEnergy
    congr 1; congr 1
    · refine Finset.sum_congr rfl fun e _ => ?_
      induction e using Sym2.ind with
      | _ u v => simp [edgeSpin_mk, flipΛ, isingSpin_not]
    · refine Finset.sum_congr rfl fun v _ => ?_
      simp [flipΛ, isingSpin_not]
  have hZ : isingZ (internalEdgesSub Λ) (JΛ β r Λ) (boundaryField β r Λ τ) =
      isingZ (internalEdgesSub Λ) (JΛ β r Λ) (boundaryField β r Λ (flipSign τ)) := by
    unfold isingZ
    rw [← Equiv.sum_comp flipΛ]
    exact Finset.sum_congr rfl fun σ _ => hW σ
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [hW σ, hZ]
  congr 1
  have hgl : flipSign (glueSign Λ (flipΛ σ) τ) = glueSign Λ σ (flipSign τ) := by
    ext x; by_cases hx : x ∈ Λ <;> simp [flipSign, glueSign, flipΛ, hx]
  rw [Measure.dirac_apply' _ (hA.preimage measurable_flipSign), Measure.dirac_apply' _ hA]
  simp only [Set.indicator_apply, Set.mem_preimage, hgl, Pi.one_apply]

private lemma flipSign_preserves_isSignGibbsState {d : ℕ} {β : ℝ} {r : Site d → ℝ}
    {ρ : Measure (SignConfig d)} (hρ : IsSignGibbsState β r ρ) :
    IsSignGibbsState β r (ρ.map flipSign) := by
  haveI : IsProbabilityMeasure ρ := hρ.1
  refine ⟨⟨by rw [Measure.map_apply measurable_flipSign MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩, fun Λ A hA => ?_⟩
  rw [Measure.map_apply measurable_flipSign hA, hρ.2 Λ _ (hA.preimage measurable_flipSign)]
  rw [lintegral_map _ measurable_flipSign]
  · refine lintegral_congr fun τ => ?_
    rw [← Measure.map_apply measurable_flipSign hA, signGibbsKernel_map_flipSign]
  · have hmeas : Measurable (fun τ : SignConfig d => signGibbsKernel β r Λ τ A) := by
      simp_rw [signGibbsKernel_apply]
      refine Finset.measurable_sum _ fun σ _ => Measurable.mul ?_ ?_
      · refine ENNReal.measurable_ofReal.comp (Measurable.div ?_ ?_)
        · refine Real.continuous_exp.measurable.comp ?_
          unfold isingEnergy
          refine Measurable.add measurable_const (Finset.measurable_sum _ fun x _ => ?_)
          refine Measurable.mul ?_ measurable_const
          refine Finset.measurable_sum _ fun y _ =>
            measurable_const.mul ((measurable_of_finite isingSpin).comp (measurable_pi_apply y))
        · refine Finset.measurable_sum _ fun σ' _ => Real.continuous_exp.measurable.comp ?_
          unfold isingEnergy
          refine Measurable.add measurable_const (Finset.measurable_sum _ fun x _ => ?_)
          refine Measurable.mul ?_ measurable_const
          refine Finset.measurable_sum _ fun y _ =>
            measurable_const.mul ((measurable_of_finite isingSpin).comp (measurable_pi_apply y))
      · have hglue_meas : Measurable (fun τ : SignConfig d => glueSign Λ σ τ) :=
          measurable_pi_iff.mpr fun x => by
            by_cases hx : x ∈ Λ
            · simp only [glueSign, hx, ↓reduceDIte]; exact measurable_const
            · simp only [glueSign, hx, ↓reduceDIte]; exact measurable_pi_apply x
        simp_rw [Measure.dirac_apply' _ hA]
        exact (measurable_const.indicator hA).comp hglue_meas
    exact hmeas

/-! ### Section 4: Cantor Space Measure Extension and Uniqueness (`ι → Bool`) -/

private def IsFinCyl {ι : Type*} (A : Set (ι → Bool)) : Prop :=
  ∃ (S : Finset ι) (P : Set (S → Bool)), A = (fun ω (i : S) => ω i) ⁻¹' P

private lemma isFinCyl_empty {ι : Type*} : IsFinCyl (∅ : Set (ι → Bool)) :=
  ⟨∅, ∅, by ext ω; simp⟩

private lemma isFinCyl_univ {ι : Type*} : IsFinCyl (Set.univ : Set (ι → Bool)) :=
  ⟨∅, Set.univ, by ext ω; simp⟩

private lemma isFinCyl_compl {ι : Type*} {A : Set (ι → Bool)} (hA : IsFinCyl A) :
    IsFinCyl Aᶜ := by
  rcases hA with ⟨S, P, rfl⟩
  exact ⟨S, Pᶜ, rfl⟩

private lemma isFinCyl_union {ι : Type*} {A B : Set (ι → Bool)}
    (hA : IsFinCyl A) (hB : IsFinCyl B) : IsFinCyl (A ∪ B) := by
  rcases hA with ⟨S₁, P₁, rfl⟩
  rcases hB with ⟨S₂, P₂, rfl⟩
  refine ⟨S₁ ∪ S₂,
    {s | (fun i : S₁ => s ⟨i.1, Finset.mem_union_left S₂ i.2⟩) ∈ P₁ ∨
         (fun i : S₂ => s ⟨i.1, Finset.mem_union_right S₁ i.2⟩) ∈ P₂}, ?_⟩
  ext ω; simp

private lemma isFinCyl_inter {ι : Type*} {A B : Set (ι → Bool)}
    (hA : IsFinCyl A) (hB : IsFinCyl B) : IsFinCyl (A ∩ B) := by
  rcases hA with ⟨S₁, P₁, rfl⟩
  rcases hB with ⟨S₂, P₂, rfl⟩
  refine ⟨S₁ ∪ S₂,
    {s | (fun i : S₁ => s ⟨i.1, Finset.mem_union_left S₂ i.2⟩) ∈ P₁ ∧
         (fun i : S₂ => s ⟨i.1, Finset.mem_union_right S₁ i.2⟩) ∈ P₂}, ?_⟩
  ext ω; simp

private lemma isFinCyl_sdiff {ι : Type*} {A B : Set (ι → Bool)}
    (hA : IsFinCyl A) (hB : IsFinCyl B) : IsFinCyl (A \ B) :=
  isFinCyl_inter hA (isFinCyl_compl hB)

private lemma isFinCyl_coord {ι : Type*} (i : ι) (s : Set Bool) :
    IsFinCyl ((fun ω : ι → Bool => ω i) ⁻¹' s) :=
  ⟨{i}, {p | p ⟨i, Finset.mem_singleton_self i⟩ ∈ s}, by ext ω; simp⟩

private lemma isFinCyl_isOpen {ι : Type*} {A : Set (ι → Bool)} (hA : IsFinCyl A) : IsOpen A := by
  rcases hA with ⟨S, P, rfl⟩
  have hcont : Continuous (fun ω : ι → Bool => fun i : S => ω i.1) :=
    continuous_pi fun i => continuous_apply i.1
  exact (isOpen_discrete P).preimage hcont

private lemma isFinCyl_isClosed {ι : Type*} {A : Set (ι → Bool)} (hA : IsFinCyl A) : IsClosed A := by
  rw [← isOpen_compl_iff]
  exact isFinCyl_isOpen (isFinCyl_compl hA)

private lemma isFinCyl_isCompact {ι : Type*} {A : Set (ι → Bool)} (hA : IsFinCyl A) :
    IsCompact A :=
  (isFinCyl_isClosed hA).isCompact

private lemma isFinCyl_measurableSet {ι : Type*} {A : Set (ι → Bool)} (hA : IsFinCyl A) :
    MeasurableSet A := by
  rcases hA with ⟨S, P, rfl⟩
  have hmeas : Measurable (fun ω : ι → Bool => fun i : S => ω i.1) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply i.1
  exact (MeasurableSet.of_discrete (s := P)).preimage hmeas

private lemma measurableSpace_pi_eq_generateFrom_isFinCyl {ι : Type*} :
    (MeasurableSpace.pi : MeasurableSpace (ι → Bool)) =
      MeasurableSpace.generateFrom {A : Set (ι → Bool) | IsFinCyl A} := by
  apply le_antisymm
  · refine iSup_le fun i => ?_
    rintro _ ⟨s, -, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom (isFinCyl_coord i s)
  · exact MeasurableSpace.generateFrom_le fun A hA => isFinCyl_measurableSet hA

private lemma isPiSystem_isFinCyl {ι : Type*} :
    IsPiSystem {A : Set (ι → Bool) | IsFinCyl A} :=
  fun _ hA _ hB _ => isFinCyl_inter hA hB

private lemma measure_ext_cantor {ι : Type*} {μ₁ μ₂ : Measure (ι → Bool)}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (h : ∀ A : Set (ι → Bool), IsFinCyl A → μ₁ A = μ₂ A) : μ₁ = μ₂ := by
  ext A hA
  have huniv : μ₁ Set.univ = μ₂ Set.univ := h Set.univ isFinCyl_univ
  refine MeasurableSpace.induction_on_inter
    measurableSpace_pi_eq_generateFrom_isFinCyl isPiSystem_isFinCyl
    (by simp) (fun t ht => h t ht) ?_ ?_ A hA
  · intro t ht hEq
    rw [measure_compl ht (measure_ne_top μ₁ _), measure_compl ht (measure_ne_top μ₂ _),
      huniv, hEq]
  · intro f hdisj hf hEq
    rw [measure_iUnion hdisj hf, measure_iUnion hdisj hf]
    congr 1; ext i; exact hEq i

private lemma cantor_outerMeasure_eq {ι : Type*} (L : Set (ι → Bool) → ℝ≥0∞)
    (hL_empty : L ∅ = 0)
    (hL_add : ∀ A B, IsFinCyl A → IsFinCyl B → Disjoint A B → L (A ∪ B) = L A + L B) :
    let m : Set (ι → Bool) → ℝ≥0∞ := fun A => if IsFinCyl A then L A else ∞
    have hm_empty : m ∅ = 0 := by simp [m, isFinCyl_empty, hL_empty]
    let M : OuterMeasure (ι → Bool) := OuterMeasure.ofFunction m hm_empty
    (∀ A, IsFinCyl A → M A = L A) ∧
    (MeasurableSpace.pi ≤ M.caratheodory) := by
  intro m hm_empty M
  have hL_mono : ∀ A B, IsFinCyl A → IsFinCyl B → A ⊆ B → L A ≤ L B := by
    intro A B hA hB hAB
    have hEq : B = A ∪ (B \ A) := (Set.union_diff_cancel hAB).symm
    rw [hEq, hL_add A (B \ A) hA (isFinCyl_sdiff hB hA) disjoint_sdiff_self_right]
    exact le_self_add
  have hL_fin_subadd : ∀ (F : Finset ℕ) (B : ℕ → Set (ι → Bool)),
      (∀ n ∈ F, IsFinCyl (B n)) →
      IsFinCyl (⋃ n ∈ F, B n) ∧ L (⋃ n ∈ F, B n) ≤ ∑ n ∈ F, L (B n) := by
    intro F B hB
    induction F using Finset.induction_on with
    | empty =>
      simp [isFinCyl_empty, hL_empty]
    | insert a s ha ih =>
      have hBa : IsFinCyl (B a) := hB a (Finset.mem_insert_self a s)
      have hs := ih (fun n hn => hB n (Finset.mem_insert_of_mem hn))
      have hEq : (⋃ n ∈ insert a s, B n) = B a ∪ (⋃ n ∈ s, B n) := by
        ext x; simp
      rw [hEq, Finset.sum_insert ha]
      refine ⟨isFinCyl_union hBa hs.1, ?_⟩
      have hdisj_union : B a ∪ (⋃ n ∈ s, B n) = B a ∪ ((⋃ n ∈ s, B n) \ B a) := by
        ext x; by_cases h : x ∈ B a <;> simp [h]
      rw [hdisj_union, hL_add _ _ hBa (isFinCyl_sdiff hs.1 hBa) disjoint_sdiff_self_right]
      exact add_le_add le_rfl
        ((hL_mono _ _ (isFinCyl_sdiff hs.1 hBa) hs.1 Set.diff_subset).trans hs.2)
  have hM_eq : ∀ A, IsFinCyl A → M A = L A := by
    intro A hA
    apply le_antisymm
    · rw [OuterMeasure.ofFunction_apply]
      refine iInf_le_of_le (fun n => if n = 0 then A else ∅) ?_
      refine iInf_le_of_le (fun x hx => Set.mem_iUnion.mpr ⟨0, by simpa using hx⟩) ?_
      rw [tsum_eq_single 0]
      · simp [m, hA]
      · intro n hn; simp [hn, hm_empty]
    · dsimp only [M]; rw [OuterMeasure.ofFunction_eq_iInf_mem m hm_empty (P := IsFinCyl) (fun s hs => if_neg hs)]
      refine le_iInf fun t => le_iInf fun ht => le_iInf fun hcov => ?_
      rcases (isFinCyl_isCompact hA).elim_finite_subcover t (fun n => isFinCyl_isOpen (ht n)) hcov
        with ⟨F, hF⟩
      have hfin := hL_fin_subadd F t (fun n _ => ht n)
      calc L A ≤ L (⋃ n ∈ F, t n) := hL_mono A _ hA hfin.1 hF
        _ ≤ ∑ n ∈ F, L (t n) := hfin.2
        _ = ∑ n ∈ F, m (t n) := Finset.sum_congr rfl fun n _ => by simp [m, ht n]
        _ ≤ ∑' n, m (t n) := ENNReal.sum_le_tsum F
  have hcar : ∀ A, IsFinCyl A → M.IsCaratheodory A := by
    intro A hA
    rw [OuterMeasure.isCaratheodory_iff_le']
    intro E
    conv_rhs => dsimp only [M]; rw [OuterMeasure.ofFunction_eq_iInf_mem m hm_empty (P := IsFinCyl) (fun s hs => if_neg hs)]
    refine le_iInf fun t => le_iInf fun ht => le_iInf fun hcov => ?_
    have h1 : M (E ∩ A) ≤ ∑' n, L (t n ∩ A) := by
      rw [OuterMeasure.ofFunction_apply]
      refine iInf_le_of_le (fun n => t n ∩ A) ?_
      refine iInf_le_of_le ?_ ?_
      · intro x ⟨hxE, hxA⟩
        rcases Set.mem_iUnion.mp (hcov hxE) with ⟨n, hn⟩
        exact Set.mem_iUnion.mpr ⟨n, hn, hxA⟩
      · refine ENNReal.tsum_le_tsum fun n => ?_
        simp [m, isFinCyl_inter (ht n) hA]
    have h2 : M (E \ A) ≤ ∑' n, L (t n \ A) := by
      rw [OuterMeasure.ofFunction_apply]
      refine iInf_le_of_le (fun n => t n \ A) ?_
      refine iInf_le_of_le ?_ ?_
      · intro x ⟨hxE, hxA⟩
        rcases Set.mem_iUnion.mp (hcov hxE) with ⟨n, hn⟩
        exact Set.mem_iUnion.mpr ⟨n, hn, hxA⟩
      · refine ENNReal.tsum_le_tsum fun n => ?_
        simp [m, isFinCyl_sdiff (ht n) hA]
    calc M (E ∩ A) + M (E \ A)
        ≤ (∑' n, L (t n ∩ A)) + (∑' n, L (t n \ A)) := add_le_add h1 h2
      _ = ∑' n, (L (t n ∩ A) + L (t n \ A)) := (ENNReal.tsum_add).symm
      _ = ∑' n, m (t n) := by
          congr 1; ext n
          rw [← hL_add _ _ (isFinCyl_inter (ht n) hA) (isFinCyl_sdiff (ht n) hA)
            (disjoint_sdiff_self_right.mono_left Set.inter_subset_right)]
          rw [Set.inter_union_diff]
          simp [m, ht n]
  refine ⟨hM_eq, ?_⟩
  refine iSup_le fun i => ?_
  rintro _ ⟨s, -, rfl⟩
  exact hcar _ (isFinCyl_coord i s)

private lemma exists_cantor_measure {ι : Type*}
    (μs : ℕ → Measure (ι → Bool)) [∀ k, IsProbabilityMeasure (μs k)]
    (hlim : ∀ A : Set (ι → Bool), IsFinCyl A → ∃ l : ℝ≥0∞, Tendsto (fun k => μs k A) atTop (nhds l)) :
    ∃ μ : Measure (ι → Bool), IsProbabilityMeasure μ ∧
      ∀ A : Set (ι → Bool), IsFinCyl A → Tendsto (fun k => μs k A) atTop (nhds (μ A)) := by
  let L : Set (ι → Bool) → ℝ≥0∞ := fun A =>
    if h : IsFinCyl A then (hlim A h).choose else 0
  have hL_tend : ∀ A (hA : IsFinCyl A), Tendsto (fun k => μs k A) atTop (nhds (L A)) := by
    intro A hA; simp only [L, dif_pos hA]; exact (hlim A hA).choose_spec
  have hL_empty : L ∅ = 0 := by
    have h1 := hL_tend ∅ isFinCyl_empty
    have h2 : Tendsto (fun k => μs k ∅) atTop (nhds 0) := by simp
    exact tendsto_nhds_unique h1 h2
  have hL_univ : L Set.univ = 1 := by
    have h1 := hL_tend Set.univ isFinCyl_univ
    have h2 : Tendsto (fun k => μs k Set.univ) atTop (nhds 1) := by simp
    exact tendsto_nhds_unique h1 h2
  have hL_add : ∀ A B, IsFinCyl A → IsFinCyl B → Disjoint A B → L (A ∪ B) = L A + L B := by
    intro A B hA hB hdisj
    have h1 := hL_tend (A ∪ B) (isFinCyl_union hA hB)
    have h2 : Tendsto (fun k => μs k (A ∪ B)) atTop (nhds (L A + L B)) := by
      have hEq : (fun k => μs k (A ∪ B)) = fun k => μs k A + μs k B := by
        ext k; exact measure_union hdisj (isFinCyl_measurableSet hB)
      rw [hEq]
      exact (hL_tend A hA).add (hL_tend B hB)
    exact tendsto_nhds_unique h1 h2
  have hOM := cantor_outerMeasure_eq L hL_empty hL_add
  let m : Set (ι → Bool) → ℝ≥0∞ := fun A => if IsFinCyl A then L A else ∞
  have hm_empty : m ∅ = 0 := by simp [m, isFinCyl_empty, hL_empty]
  let M : OuterMeasure (ι → Bool) := OuterMeasure.ofFunction m hm_empty
  let μ : Measure (ι → Bool) := M.toMeasure hOM.2
  have hμ_cyl : ∀ A, IsFinCyl A → μ A = L A := fun A hA => by
    rw [toMeasure_apply M hOM.2 (isFinCyl_measurableSet hA)]
    exact hOM.1 A hA
  refine ⟨μ, ⟨by rw [hμ_cyl Set.univ isFinCyl_univ, hL_univ]⟩, fun A hA => ?_⟩
  rw [hμ_cyl A hA]
  exact hL_tend A hA

private lemma measure_le_of_le_isFinCyl {ι : Type*} {ν₁ ν₂ : Measure (ι → Bool)}
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (hle : ∀ A : Set (ι → Bool), IsFinCyl A → ν₁ A ≤ ν₂ A) :
    ∀ N : Set (ι → Bool), MeasurableSet N → ν₁ N ≤ ν₂ N := by
  have hOM := cantor_outerMeasure_eq (fun A => ν₂ A) (by simp)
    (fun A B _ hB hdisj => measure_union hdisj (isFinCyl_measurableSet hB))
  let m : Set (ι → Bool) → ℝ≥0∞ := fun A => if IsFinCyl A then ν₂ A else ∞
  have hm_empty : m ∅ = 0 := by simp [m, isFinCyl_empty]
  let M : OuterMeasure (ι → Bool) := OuterMeasure.ofFunction m hm_empty
  let μ₂ : Measure (ι → Bool) := M.toMeasure hOM.2
  have hμ₂_fin : IsFiniteMeasure μ₂ := ⟨by
    rw [toMeasure_apply M hOM.2 MeasurableSet.univ, hOM.1 Set.univ isFinCyl_univ]
    exact measure_lt_top ν₂ Set.univ⟩
  have hμ₂_eq : μ₂ = ν₂ := measure_ext_cantor fun A hA => by
    rw [toMeasure_apply M hOM.2 (isFinCyl_measurableSet hA)]
    exact hOM.1 A hA
  intro N hN
  rw [← hμ₂_eq, toMeasure_apply M hOM.2 hN]
  dsimp only [M]; rw [OuterMeasure.ofFunction_eq_iInf_mem m hm_empty (P := IsFinCyl) (fun s hs => if_neg hs)]
  refine le_iInf fun t => le_iInf fun ht => le_iInf fun hcov => ?_
  calc ν₁ N ≤ ν₁ (⋃ n, t n) := measure_mono hcov
    _ ≤ ∑' n, ν₁ (t n) := measure_iUnion_le t
    _ ≤ ∑' n, ν₂ (t n) := ENNReal.tsum_le_tsum fun n => hle (t n) (ht n)
    _ = ∑' n, m (t n) := by congr 1; ext n; simp [m, ht n]

private def IsConfigCyl {d n : ℕ} (A : Set (Config d n)) : Prop :=
  ∃ (Λ : Finset (Site d)) (U : Set (Λ → Spin n)),
    MeasurableSet U ∧ A = (fun ω (x : Λ) => ω x.1) ⁻¹' U

private lemma measure_ext_config {d n : ℕ} {η₁ η₂ : Measure (Config d n)}
    [IsProbabilityMeasure η₁] [IsProbabilityMeasure η₂]
    (h : ∀ (Λ : Finset (Site d)) (U : Set (Λ → Spin n)), MeasurableSet U →
      η₁ ((fun ω (x : Λ) => ω x.1) ⁻¹' U) = η₂ ((fun ω (x : Λ) => ω x.1) ⁻¹' U)) :
    η₁ = η₂ := by
  let C : Set (Set (Config d n)) := {A | IsConfigCyl A}
  have hgen : (MeasurableSpace.pi : MeasurableSpace (Config d n)) =
      MeasurableSpace.generateFrom C := by
    apply le_antisymm
    · refine iSup_le fun x => ?_
      rintro _ ⟨s, hs, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom ⟨{x},
        (fun σ : ({x} : Finset (Site d)) → Spin n => σ ⟨x, Finset.mem_singleton_self x⟩) ⁻¹' s,
        hs.preimage (measurable_pi_apply _), by ext ω; simp⟩
    · refine MeasurableSpace.generateFrom_le fun A hA => ?_
      rcases hA with ⟨Λ, U, hU, rfl⟩
      exact hU.preimage (measurable_pi_iff.mpr fun x => measurable_pi_apply x.1)
  have hpi : IsPiSystem C := by
    rintro _ ⟨Λ₁, U₁, hU₁, rfl⟩ _ ⟨Λ₂, U₂, hU₂, rfl⟩ _
    let p₁ : (↥(Λ₁ ∪ Λ₂) → Spin n) → (Λ₁ → Spin n) :=
      fun σ x => σ ⟨x.1, Finset.mem_union_left Λ₂ x.2⟩
    let p₂ : (↥(Λ₁ ∪ Λ₂) → Spin n) → (Λ₂ → Spin n) :=
      fun σ x => σ ⟨x.1, Finset.mem_union_right Λ₁ x.2⟩
    have hp₁ : Measurable p₁ := measurable_pi_iff.mpr fun x => measurable_pi_apply _
    have hp₂ : Measurable p₂ := measurable_pi_iff.mpr fun x => measurable_pi_apply _
    refine ⟨Λ₁ ∪ Λ₂, p₁ ⁻¹' U₁ ∩ p₂ ⁻¹' U₂, (hU₁.preimage hp₁).inter (hU₂.preimage hp₂), ?_⟩
    ext ω; simp [p₁, p₂]
  ext A hA
  refine MeasurableSpace.induction_on_inter hgen hpi (by simp)
    (fun t ht => by rcases ht with ⟨Λ, U, hU, rfl⟩; exact h Λ U hU) ?_ ?_ A hA
  · intro t ht hEq
    rw [measure_compl ht (measure_ne_top η₁ _), measure_compl ht (measure_ne_top η₂ _),
      measure_univ, measure_univ, hEq]
  · intro f hdisj hf hEq
    rw [measure_iUnion hdisj hf, measure_iUnion hdisj hf]
    congr 1; ext i; exact hEq i

/-! ### Section 5: Plus/Free Finite-Volume Limits, `μ^+_r`, and Uniqueness Characterization -/

private def plusKernelBox {d : ℕ} (β : ℝ) (r : Site d → ℝ) (L : ℕ) : Measure (SignConfig d) :=
  signGibbsKernel β r (box (d := d) L) (fun _ => true)

private instance plusKernelBox_isProbabilityMeasure {d : ℕ} (β : ℝ) (r : Site d → ℝ) (L : ℕ) :
    IsProbabilityMeasure (plusKernelBox β r L) :=
  signGibbsKernel_isProbabilityMeasure β r (box (d := d) L) (fun _ => true)

private def spinProdPlusBox {d : ℕ} (β : ℝ) (r : Site d → ℝ) (L : ℕ) (A : Finset (Site d)) : ℝ :=
  ∫ σ, signProd A σ ∂(plusKernelBox β r L)

private def spinProdFreeBox {d : ℕ} (β : ℝ) (r : Site d → ℝ) (L : ℕ) (A : Finset (Site d)) : ℝ :=
  if hA : A ⊆ box (d := d) L then
    isingExpect (internalEdgesSub (box (d := d) L)) (JΛ β r (box (d := d) L)) 0
      (spinProd (A.attach.image (fun x => ⟨x.1, hA x.2⟩)))
  else 0

private def plusMagBox {d : ℕ} (β : ℝ) (r : Site d → ℝ) (L : ℕ) (x : Site d) : ℝ :=
  spinProdPlusBox β r L {x}

private def freeTwoPointBox {d : ℕ} (β : ℝ) (r : Site d → ℝ) (L : ℕ) (x y : Site d) : ℝ :=
  if hx : x ∈ box (d := d) L then
    if hy : y ∈ box (d := d) L then
      freeTwoPoint (internalEdgesSub (box (d := d) L)) (JΛ β r (box (d := d) L))
        ⟨x, hx⟩ ⟨y, hy⟩
    else 0
  else 0

private def plusTwoPointBox {d : ℕ} (β : ℝ) (r : Site d → ℝ) (L : ℕ) (x y : Site d) : ℝ :=
  if hx : x ∈ box (d := d) L then
    if hy : y ∈ box (d := d) L then
      plusTwoPoint (internalEdgesSub (box (d := d) L)) (JΛ β r (box (d := d) L))
        (plusField β r (box (d := d) L)) ⟨x, hx⟩ ⟨y, hy⟩
    else 0
  else 0

private lemma signProd_glue_of_subset {d : ℕ} {A Λ : Finset (Site d)} (hA : A ⊆ Λ)
    (σ : Λ → Bool) (τ : SignConfig d) :
    signProd A (glueSign Λ σ τ) =
      spinProd (A.attach.image (fun x => (⟨x.1, hA x.2⟩ : Λ))) σ := by
  unfold signProd spinProd
  rw [Finset.prod_image]
  · rw [← Finset.prod_attach A]
    refine Finset.prod_congr rfl fun x _ => ?_
    simp [glueSign, hA x.2]
  · intro x _ y _ hEq
    exact Subtype.ext (by simpa using congrArg Subtype.val hEq)

private lemma spinProdPlusBox_eq_isingExpect {d : ℕ} (β : ℝ) (r : Site d → ℝ)
    {L : ℕ} {A : Finset (Site d)} (hA : A ⊆ box (d := d) L) :
    spinProdPlusBox β r L A =
      isingExpect (internalEdgesSub (box (d := d) L)) (JΛ β r (box (d := d) L))
        (plusField β r (box (d := d) L))
        (spinProd (A.attach.image (fun x => ⟨x.1, hA x.2⟩))) := by
  unfold spinProdPlusBox plusKernelBox
  rw [integral_signGibbsKernel_eq_isingExpect, boundaryField_true]
  congr 1; ext σ
  exact signProd_glue_of_subset hA σ _

private lemma spinProdPlusBox_nonneg {d : ℕ} {β : ℝ} {r : Site d → ℝ}
    (hβ : 0 ≤ β) (hr : ∀ x, 0 ≤ r x) {L : ℕ} {A : Finset (Site d)}
    (hA : A ⊆ box (d := d) L) : 0 ≤ spinProdPlusBox β r L A := by
  rw [spinProdPlusBox_eq_isingExpect β r hA]
  exact ising_griffiths_first _ _ _ (fun e _ => JΛ_nonneg hβ hr _ e) (plusField_nonneg hβ hr _) _

private lemma spinProdPlusBox_le_one {d : ℕ} (β : ℝ) (r : Site d → ℝ) (L : ℕ)
    (A : Finset (Site d)) : spinProdPlusBox β r L A ≤ 1 := by
  unfold spinProdPlusBox plusKernelBox
  rw [integral_signGibbsKernel_eq_isingExpect]
  refine le_trans (le_abs_self _) (abs_isingExpect_le _ _ _ _ 1 fun σ => ?_)
  have h1 : ∀ η, |signProd A η| = 1 := fun η => by
    unfold signProd
    rw [Finset.abs_prod]
    exact Finset.prod_eq_one fun x _ => by cases η x <;> simp [isingSpin]
  rw [h1]

private lemma spinProdPlus_antitone_subset {d : ℕ} {β : ℝ} {r : Site d → ℝ}
    (hβ : 0 ≤ β) (hr : ∀ x, 0 ≤ r x) {A Λ Λ' : Finset (Site d)}
    (hA : A ⊆ Λ) (hΛ : Λ ⊆ Λ') :
    ∫ σ, signProd A σ ∂(signGibbsKernel β r Λ' (fun _ => true)) ≤
      ∫ σ, signProd A σ ∂(signGibbsKernel β r Λ (fun _ => true)) := by
  rw [← signGibbsKernel_comp_of_subset β r hΛ (fun _ => true) (signProd A)]
  have hbound : ∀ τ : SignConfig d,
      ∫ η, signProd A η ∂(signGibbsKernel β r Λ τ) ≤
        ∫ η, signProd A η ∂(signGibbsKernel β r Λ (fun _ => true)) := by
    intro τ
    rw [integral_signGibbsKernel_eq_isingExpect, integral_signGibbsKernel_eq_isingExpect,
      boundaryField_true]
    simp_rw [signProd_glue_of_subset hA]
    calc
      isingExpect (internalEdgesSub Λ) (JΛ β r Λ) (boundaryField β r Λ τ) _
          ≤ |isingExpect (internalEdgesSub Λ) (JΛ β r Λ) (boundaryField β r Λ τ) _| :=
            le_abs_self _
      _ ≤ isingExpect (internalEdgesSub Λ) (JΛ β r Λ) (fun x => |boundaryField β r Λ τ x|) _ :=
            ising_doubled_sign_comparison _ _ _ (fun e _ => JΛ_nonneg hβ hr _ e) _
      _ ≤ isingExpect (internalEdgesSub Λ) (JΛ β r Λ) (plusField β r Λ) _ :=
            isingExpect_mono_coupling_field _ _ _ _ _
              (fun e _ => JΛ_nonneg hβ hr _ e) (fun _ _ => le_rfl)
              (fun x => abs_nonneg _) (abs_boundaryField_le_plusField hβ hr Λ τ) _
  rw [integral_signGibbsKernel_eq_isingExpect]
  calc
    isingExpect (internalEdgesSub Λ') (JΛ β r Λ') (boundaryField β r Λ' (fun _ => true))
        (fun σ => ∫ η, signProd A η ∂(signGibbsKernel β r Λ (glueSign Λ' σ (fun _ => true))))
        ≤ isingExpect (internalEdgesSub Λ') (JΛ β r Λ') (boundaryField β r Λ' (fun _ => true))
          (fun _ => ∫ η, signProd A η ∂(signGibbsKernel β r Λ (fun _ => true))) :=
          isingExpect_mono_fn _ _ _ (fun σ => hbound _)
    _ = ∫ η, signProd A η ∂(signGibbsKernel β r Λ (fun _ => true)) := isingExpect_const _ _ _ _

private lemma spinProdPlusBox_antitone {d : ℕ} {β : ℝ} {r : Site d → ℝ}
    (hβ : 0 ≤ β) (hr : ∀ x, 0 ≤ r x) {A : Finset (Site d)} {L₁ L₂ : ℕ}
    (hA : A ⊆ box (d := d) L₁) (hL : L₁ ≤ L₂) :
    spinProdPlusBox β r L₂ A ≤ spinProdPlusBox β r L₁ A :=
  spinProdPlus_antitone_subset hβ hr hA (box_mono hL)

private lemma isingExpect_free_mono_subset {d : ℕ} {β : ℝ} {r : Site d → ℝ}
    (hβ : 0 ≤ β) (hr : ∀ x, 0 ≤ r x) {A Λ Λ' : Finset (Site d)}
    (hA : A ⊆ Λ) (hΛ : Λ ⊆ Λ') :
    isingExpect (internalEdgesSub Λ) (JΛ β r Λ) 0
        (spinProd (A.attach.image (fun x => ⟨x.1, hA x.2⟩))) ≤
      isingExpect (internalEdgesSub Λ') (JΛ β r Λ') 0
        (spinProd (A.attach.image (fun x => ⟨x.1, hΛ (hA x.2)⟩))) := by
  let Jsub : Sym2 Λ' → ℝ := fun e =>
    if Sym2.map Subtype.val e ∈ internalEdges Λ then JΛ β r Λ' e else 0
  have hmono :
      isingExpect (internalEdgesSub Λ') Jsub 0
          (spinProd (A.attach.image (fun x => ⟨x.1, hΛ (hA x.2)⟩))) ≤
        isingExpect (internalEdgesSub Λ') (JΛ β r Λ') 0
          (spinProd (A.attach.image (fun x => ⟨x.1, hΛ (hA x.2)⟩))) := by
    refine isingExpect_mono_coupling_field _ Jsub (JΛ β r Λ') 0 0
      (fun e _ => by dsimp [Jsub]; split_ifs; exact JΛ_nonneg hβ hr _ e; exact le_rfl)
      (fun e _ => by dsimp [Jsub]; split_ifs; exact le_rfl; exact JΛ_nonneg hβ hr _ e)
      (fun _ => le_rfl) (fun _ => le_rfl) _
  refine le_trans ?_ hmono
  -- Factor out `Λ' \ Λ`
  let split : (Λ' → Bool) ≃ (Λ → Bool) × (↥(Λ' \ Λ) → Bool) :=
    { toFun := fun σ' => (fun x => σ' ⟨x.1, hΛ x.2⟩, fun y => σ' ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩)
      invFun := fun p x => if hx : x.1 ∈ Λ then p.1 ⟨x.1, hx⟩ else p.2 ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩
      left_inv := fun σ' => by ext x; by_cases hx : x.1 ∈ Λ <;> simp [hx]
      right_inv := fun ⟨σ₁, σ₂⟩ => by
        ext x
        · simp [x.2]
        · have hx : x.1 ∉ Λ := (Finset.mem_sdiff.mp x.2).2
          simp [hx] }
  have hH : ∀ σ₁ σ₂,
      isingEnergy (internalEdgesSub Λ') Jsub 0 (split.symm (σ₁, σ₂)) =
        isingEnergy (internalEdgesSub Λ) (JΛ β r Λ) 0 σ₁ := by
    intro σ₁ σ₂
    simp only [isingEnergy, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    rw [← Finset.sum_filter_add_sum_filter_not (internalEdgesSub Λ')
      (fun e => Sym2.map Subtype.val e ∈ internalEdges Λ)]
    have hzero : ∑ e ∈ (internalEdgesSub Λ').filter (fun e => ¬ Sym2.map Subtype.val e ∈ internalEdges Λ),
        Jsub e * edgeSpin (split.symm (σ₁, σ₂)) e = 0 :=
      Finset.sum_eq_zero fun e he => by simp [Jsub, (Finset.mem_filter.mp he).2]
    rw [hzero, add_zero]
    let incl : Λ → Λ' := fun x => ⟨x.1, hΛ x.2⟩
    have hinj : Function.Injective (Sym2.map incl) :=
      Sym2.map.injective (fun _ _ h => Subtype.ext (by simpa [incl] using congrArg Subtype.val h))
    have himg : (internalEdgesSub Λ).image (Sym2.map incl) =
        (internalEdgesSub Λ').filter (fun e => Sym2.map Subtype.val e ∈ internalEdges Λ) := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [Finset.mem_image, Finset.mem_filter, mem_internalEdgesSub_iff, Sym2.map_mk]
        constructor
        · rintro ⟨e', he', hEq⟩
          induction e' using Sym2.ind with
          | _ a b =>
            simp only [Sym2.map_mk] at hEq
            have h1 : s(x.1, y.1) = s(a.1, b.1) := by
              have := congrArg (Sym2.map Subtype.val) hEq
              simpa [incl] using this.symm
            rw [h1]
            have hab := mem_internalEdges_iff_nn.mp he'
            exact ⟨mem_internalEdges_iff_nn.mpr ⟨hΛ hab.1, hΛ hab.2.1, hab.2.2⟩, he'⟩
        · rintro ⟨_, hxy⟩
          have hab := mem_internalEdges_iff_nn.mp hxy
          refine ⟨s(⟨x.1, hab.1⟩, ⟨y.1, hab.2.1⟩), ?_, ?_⟩
          · simpa [Sym2.map_mk] using hxy
          · simp [incl]
    rw [← himg, Finset.sum_image (fun _ _ _ _ h => hinj h)]
    refine Finset.sum_congr rfl fun e he => ?_
    induction e using Sym2.ind with
    | _ a b =>
      have hmem : s(a.1, b.1) ∈ internalEdges Λ := by
        simpa using mem_internalEdgesSub_iff.mp he
      simp [Jsub, JΛ, incl, hmem, edgeSpin_mk, split, a.2, b.2]
  have hP : ∀ σ₁ σ₂,
      spinProd (A.attach.image (fun x => (⟨x.1, hΛ (hA x.2)⟩ : Λ'))) (split.symm (σ₁, σ₂)) =
        spinProd (A.attach.image (fun x => (⟨x.1, hA x.2⟩ : Λ))) σ₁ := by
    intro σ₁ σ₂
    unfold spinProd
    rw [Finset.prod_image (g := fun x : A => (⟨x.1, hΛ (hA x.2)⟩ : Λ'))
        (fun x _ y _ h => Subtype.ext (by simpa using congrArg Subtype.val h)),
      Finset.prod_image (g := fun x : A => (⟨x.1, hA x.2⟩ : Λ))
        (fun x _ y _ h => Subtype.ext (by simpa using congrArg Subtype.val h))]
    refine Finset.prod_congr rfl fun x _ => by simp [split, hA x.2]
  have hcard_pos : (0 : ℝ) < (Fintype.card (↥(Λ' \ Λ) → Bool) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  unfold isingExpect isingZ isingWeight
  rw [← Equiv.sum_comp split.symm, ← Equiv.sum_comp split.symm,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [hH, hP, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  rw [mul_div_mul_left _ _ hcard_pos.ne']

private lemma spinProdFreeBox_mono {d : ℕ} {β : ℝ} {r : Site d → ℝ}
    (hβ : 0 ≤ β) (hr : ∀ x, 0 ≤ r x) {A : Finset (Site d)} {L₁ L₂ : ℕ}
    (hA : A ⊆ box (d := d) L₁) (hL : L₁ ≤ L₂) :
    spinProdFreeBox β r L₁ A ≤ spinProdFreeBox β r L₂ A := by
  have hA2 : A ⊆ box (d := d) L₂ := hA.trans (box_mono hL)
  simp only [spinProdFreeBox, dif_pos hA, dif_pos hA2]
  exact isingExpect_free_mono_subset hβ hr hA (box_mono hL)

private def minBoxRadius {d : ℕ} (A : Finset (Site d)) : ℕ :=
  A.sup linfNorm

private lemma subset_box_minBoxRadius {d : ℕ} (A : Finset (Site d)) :
    A ⊆ box (d := d) (minBoxRadius A) := by
  intro x hx
  exact mem_box_iff.mpr (Finset.le_sup (f := linfNorm) hx)

private def spinProdPlusLim {d : ℕ} (β : ℝ) (r : Site d → ℝ) (A : Finset (Site d)) : ℝ :=
  ⨅ L : ℕ, spinProdPlusBox β r (L + minBoxRadius A) A

private def spinProdFreeLim {d : ℕ} (β : ℝ) (r : Site d → ℝ) (A : Finset (Site d)) : ℝ :=
  ⨆ L : ℕ, spinProdFreeBox β r (L + minBoxRadius A) A

private def plusMagLim {d : ℕ} (β : ℝ) (r : Site d → ℝ) (x : Site d) : ℝ :=
  spinProdPlusLim β r {x}

private def freeTwoPointLim {d : ℕ} (β : ℝ) (r : Site d → ℝ) (x y : Site d) : ℝ :=
  if x = y then 1 else spinProdFreeLim β r {x, y}

private def plusTwoPointLim {d : ℕ} (β : ℝ) (r : Site d → ℝ) (x y : Site d) : ℝ :=
  if x = y then 1 else spinProdPlusLim β r {x, y}

private lemma tendsto_spinProdPlusBox {d : ℕ} {β : ℝ} {r : Site d → ℝ}
    (hβ : 0 ≤ β) (hr : ∀ x, 0 ≤ r x) (A : Finset (Site d)) :
    Tendsto (fun L => spinProdPlusBox β r L A) atTop (nhds (spinProdPlusLim β r A)) := by
  let R := minBoxRadius A
  have hanti : Antitone (fun k : ℕ => spinProdPlusBox β r (k + R) A) := fun k₁ k₂ hk =>
    spinProdPlusBox_antitone hβ hr
      ((subset_box_minBoxRadius A).trans (box_mono (Nat.le_add_left R k₁)))
      (Nat.add_le_add_right hk R)
  have hbdd : BddBelow (Set.range (fun k : ℕ => spinProdPlusBox β r (k + R) A)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact spinProdPlusBox_nonneg hβ hr
      ((subset_box_minBoxRadius A).trans (box_mono (Nat.le_add_left R k)))
  have hshift := tendsto_atTop_ciInf hanti hbdd
  exact (tendsto_add_atTop_iff_nat R).mp hshift

private lemma tendsto_spinProdFreeBox {d : ℕ} {β : ℝ} {r : Site d → ℝ}
    (hβ : 0 ≤ β) (hr : ∀ x, 0 ≤ r x) (A : Finset (Site d)) :
    Tendsto (fun L => spinProdFreeBox β r L A) atTop (nhds (spinProdFreeLim β r A)) := by
  let R := minBoxRadius A
  have hmono : Monotone (fun k : ℕ => spinProdFreeBox β r (k + R) A) := fun k₁ k₂ hk =>
    spinProdFreeBox_mono hβ hr
      ((subset_box_minBoxRadius A).trans (box_mono (Nat.le_add_left R k₁)))
      (Nat.add_le_add_right hk R)
  have hbdd : BddAbove (Set.range (fun k : ℕ => spinProdFreeBox β r (k + R) A)) :=
    ⟨1, by
      rintro _ ⟨k, rfl⟩
      have hAk : A ⊆ box (d := d) (k + R) :=
        (subset_box_minBoxRadius A).trans (box_mono (Nat.le_add_left R k))
      simp only [spinProdFreeBox, dif_pos hAk]
      exact le_trans (le_abs_self _) (abs_isingExpect_le _ _ _ _ 1 fun σ => by
        unfold spinProd; rw [Finset.abs_prod]
        exact le_of_eq (Finset.prod_eq_one fun x _ => by cases σ x <;> simp [isingSpin]))⟩
  have hshift := tendsto_atTop_ciSup hmono hbdd
  exact (tendsto_add_atTop_iff_nat R).mp hshift

private lemma spinProdPlusLim_nonneg {d : ℕ} {β : ℝ} {r : Site d → ℝ}
    (hβ : 0 ≤ β) (hr : ∀ x, 0 ≤ r x) (A : Finset (Site d)) :
    0 ≤ spinProdPlusLim β r A := by
  refine ge_of_tendsto (tendsto_spinProdPlusBox hβ hr A) ?_
  filter_upwards [Filter.eventually_ge_atTop (minBoxRadius A)] with (L : ℕ) hL
  exact spinProdPlusBox_nonneg hβ hr ((subset_box_minBoxRadius A).trans (box_mono hL))

private lemma spinProdFreeLim_nonneg {d : ℕ} {β : ℝ} {r : Site d → ℝ}
    (hβ : 0 ≤ β) (hr : ∀ x, 0 ≤ r x) (A : Finset (Site d)) :
    0 ≤ spinProdFreeLim β r A := by
  refine ge_of_tendsto (tendsto_spinProdFreeBox hβ hr A) ?_
  filter_upwards [Filter.eventually_ge_atTop (minBoxRadius A)] with (L : ℕ) hL
  have hAL : A ⊆ box (d := d) L := (subset_box_minBoxRadius A).trans (box_mono hL)
  simp only [spinProdFreeBox, dif_pos hAL]
  exact ising_griffiths_first _ _ _ (fun e _ => JΛ_nonneg hβ hr _ e) (fun _ => le_rfl) _

private lemma tendsto_freeTwoPointBox {d : ℕ} {β : ℝ} {r : Site d → ℝ}
    (hβ : 0 ≤ β) (hr : ∀ x, 0 ≤ r x) (x y : Site d) :
    Tendsto (fun L => freeTwoPointBox β r L x y) atTop (nhds (freeTwoPointLim β r x y)) := by
  by_cases hxy : x = y
  · subst hxy
    simp only [freeTwoPointLim, ↓reduceIte]
    refine tendsto_atTop_of_eventually_const (i₀ := linfNorm x) fun L hL => ?_
    have hx : x ∈ box (d := d) L := mem_box_iff.mpr hL
    simp only [freeTwoPointBox, dif_pos hx, freeTwoPoint]
    have h1 : ∀ σ : box (d := d) L → Bool, isingSpin (σ ⟨x, hx⟩) * isingSpin (σ ⟨x, hx⟩) = 1 :=
      fun σ => isingSpin_mul_self _
    simp_rw [h1]
    exact isingExpect_const _ _ _ 1
  · simp only [freeTwoPointLim, if_neg hxy]
    refine (tendsto_spinProdFreeBox hβ hr {x, y}).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (minBoxRadius ({x, y} : Finset (Site d)))] with (L : ℕ) hL
    have hsub : ({x, y} : Finset (Site d)) ⊆ box (d := d) L :=
      (subset_box_minBoxRadius _).trans (box_mono hL)
    have hx : x ∈ box (d := d) L := hsub (Finset.mem_insert_self x {y})
    have hy : y ∈ box (d := d) L := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    simp only [spinProdFreeBox, dif_pos hsub, freeTwoPointBox, dif_pos hx, dif_pos hy, freeTwoPoint]
    congr 1; ext σ
    have hne : (⟨x, hx⟩ : box (d := d) L) ≠ ⟨y, hy⟩ := fun h => hxy (congrArg Subtype.val h)
    have himg : ({x, y} : Finset (Site d)).attach.image (fun z => (⟨z.1, hsub z.2⟩ : box (d := d) L)) =
        {⟨x, hx⟩, ⟨y, hy⟩} := by
      ext z; simp [Subtype.ext_iff]; tauto
    rw [himg, spinProd, Finset.prod_pair hne]

private lemma tendsto_plusTwoPointBox {d : ℕ} {β : ℝ} {r : Site d → ℝ}
    (hβ : 0 ≤ β) (hr : ∀ x, 0 ≤ r x) (x y : Site d) :
    Tendsto (fun L => plusTwoPointBox β r L x y) atTop (nhds (plusTwoPointLim β r x y)) := by
  by_cases hxy : x = y
  · subst hxy
    simp only [plusTwoPointLim, ↓reduceIte]
    refine tendsto_atTop_of_eventually_const (i₀ := linfNorm x) fun L hL => ?_
    have hx : x ∈ box (d := d) L := mem_box_iff.mpr hL
    simp only [plusTwoPointBox, dif_pos hx, plusTwoPoint]
    have h1 : ∀ σ : box (d := d) L → Bool, isingSpin (σ ⟨x, hx⟩) * isingSpin (σ ⟨x, hx⟩) = 1 :=
      fun σ => isingSpin_mul_self _
    simp_rw [h1]
    exact isingExpect_const _ _ _ 1
  · simp only [plusTwoPointLim, if_neg hxy]
    refine (tendsto_spinProdPlusBox hβ hr {x, y}).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (minBoxRadius ({x, y} : Finset (Site d)))] with (L : ℕ) hL
    have hsub : ({x, y} : Finset (Site d)) ⊆ box (d := d) L :=
      (subset_box_minBoxRadius _).trans (box_mono hL)
    have hx : x ∈ box (d := d) L := hsub (Finset.mem_insert_self x {y})
    have hy : y ∈ box (d := d) L := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    rw [spinProdPlusBox_eq_isingExpect β r hsub]
    simp only [plusTwoPointBox, dif_pos hx, dif_pos hy, plusTwoPoint]
    congr 1; ext σ
    have hne : (⟨x, hx⟩ : box (d := d) L) ≠ ⟨y, hy⟩ := fun h => hxy (congrArg Subtype.val h)
    have himg : ({x, y} : Finset (Site d)).attach.image (fun z => (⟨z.1, hsub z.2⟩ : box (d := d) L)) =
        {⟨x, hx⟩, ⟨y, hy⟩} := by
      ext z; simp [Subtype.ext_iff]; tauto
    rw [himg, spinProd, Finset.prod_pair hne]

private lemma indicator_elemCyl_eq_walsh {d : ℕ} (S : Finset (Site d)) (s : S → Bool)
    (σ : SignConfig d) :
    (if ∀ x : S, σ x.1 = s x then (1 : ℝ) else 0) =
      (2 : ℝ)⁻¹ ^ S.card * ∑ A ∈ S.powerset,
        signProd A (fun x => if hx : x ∈ S then s ⟨x, hx⟩ else true) *
          signProd A σ := by
  let s' : SignConfig d := fun x => if hx : x ∈ S then s ⟨x, hx⟩ else true
  have h1 : (if ∀ x : S, σ x.1 = s x then (1 : ℝ) else 0) =
      ∏ x ∈ S, ((1 + isingSpin (s' x) * isingSpin (σ x)) / 2) := by
    by_cases hall : ∀ x : S, σ x.1 = s x
    · rw [if_pos hall]
      symm
      refine Finset.prod_eq_one fun x hx => ?_
      have hx' : σ x = s' x := by simp [s', hx, hall ⟨x, hx⟩]
      rw [hx', isingSpin_mul_self]; norm_num
    · rw [if_neg hall]
      push_neg at hall
      rcases hall with ⟨⟨x₀, hx₀⟩, hne⟩
      symm
      refine Finset.prod_eq_zero hx₀ ?_
      have hx' : σ x₀ ≠ s' x₀ := by simpa [s', hx₀] using hne
      cases h1 : σ x₀ <;> cases h2 : s' x₀ <;> simp [h1, h2, isingSpin] at hx' ⊢
  rw [h1]
  have h2 : (∏ x ∈ S, ((1 + isingSpin (s' x) * isingSpin (σ x)) / 2)) =
      (2 : ℝ)⁻¹ ^ S.card * ∏ x ∈ S, (1 + isingSpin (s' x) * isingSpin (σ x)) := by
    simp_rw [div_eq_inv_mul, Finset.prod_mul_distrib, Finset.prod_const]
  rw [h2, Finset.prod_one_add]
  congr 1
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.prod_mul_distrib]
  rfl

private lemma exists_plusSignGibbsState {d : ℕ} (β : ℝ) (hβ : 0 ≤ β)
    (r : Site d → ℝ) (hr : ∀ x, 0 ≤ r x) :
    ∃ μ : Measure (SignConfig d), IsSignGibbsState β r μ ∧
      (∀ A : Set (SignConfig d), IsFinCyl A →
        Tendsto (fun L => plusKernelBox β r L A) atTop (nhds (μ A))) ∧
      (∀ x : Site d, ∫ σ, isingSpin (σ x) ∂μ = plusMagLim β r x) := by
  have hlim_cyl : ∀ A : Set (SignConfig d), IsFinCyl A →
      ∃ l : ℝ≥0∞, Tendsto (fun L => plusKernelBox β r L A) atTop (nhds l) := by
    rintro A ⟨S, P, rfl⟩
    let elemCyl : (S → Bool) → Set (SignConfig d) := fun s => {σ | ∀ x : S, σ x.1 = s x}
    have hdisj : Set.PairwiseDisjoint (Finset.univ.filter (fun s : S → Bool => s ∈ P) : Set (S → Bool))
        elemCyl := by
      intro s₁ _ s₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro σ h1 h2
      apply hne; ext x; exact (h1 x).symm.trans (h2 x)
    have hEq : ((fun ω (i : S) => ω i.1) ⁻¹' P) =
        ⋃ s ∈ Finset.univ.filter (fun s : S → Bool => s ∈ P), elemCyl s := by
      ext σ
      simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        elemCyl, Set.mem_setOf_eq]
      exact ⟨fun h => ⟨fun i => σ i.1, h, fun _ => rfl⟩,
             fun ⟨s, hs, hEq⟩ => by
               have hfn : (fun i : S => σ i.1) = s := funext hEq
               rwa [hfn]⟩
    have helem : ∀ s : S → Bool, ∃ l : ℝ,
        Tendsto (fun L => (plusKernelBox β r L (elemCyl s)).toReal) atTop (nhds l) := by
      intro s
      let s' : SignConfig d := fun x => if hx : x ∈ S then s ⟨x, hx⟩ else true
      have hprob_eq : ∀ L, (plusKernelBox β r L (elemCyl s)).toReal =
          (2 : ℝ)⁻¹ ^ S.card * ∑ A ∈ S.powerset, signProd A s' * spinProdPlusBox β r L A := by
        intro L
        have hmeas : MeasurableSet (elemCyl s) :=
          isFinCyl_measurableSet ⟨S, {s}, by ext σ; simp [elemCyl, funext_iff]⟩
        have h1 : (plusKernelBox β r L (elemCyl s)).toReal =
            ∫ σ, (if ∀ x : S, σ x.1 = s x then (1 : ℝ) else 0) ∂(plusKernelBox β r L) := by
          have hfn : (fun σ : SignConfig d => if ∀ x : S, σ x.1 = s x then (1 : ℝ) else 0) =
              (elemCyl s).indicator (fun _ => (1 : ℝ)) := by
            ext σ; simp [elemCyl, Set.indicator_apply]
          rw [hfn, integral_indicator_const _ hmeas, smul_eq_mul, mul_one, Measure.real]
        rw [h1]
        have hwalsh : ∀ σ : SignConfig d,
            (if ∀ x : S, σ x.1 = s x then (1 : ℝ) else 0) =
              (2 : ℝ)⁻¹ ^ S.card * ∑ A ∈ S.powerset, signProd A s' * signProd A σ :=
          fun σ => indicator_elemCyl_eq_walsh S s σ
        simp_rw [hwalsh]
        rw [integral_const_mul]
        congr 1
        rw [integral_finset_sum]
        · refine Finset.sum_congr rfl fun A _ => by rw [integral_const_mul]; rfl
        · intro A _
          have hcont : Continuous (fun σ : SignConfig d => signProd A s' * signProd A σ) :=
            continuous_const.mul (continuous_finset_prod A fun x _ =>
              (continuous_of_discreteTopology (f := isingSpin)).comp (continuous_apply x))
          exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      refine ⟨(2 : ℝ)⁻¹ ^ S.card * ∑ A ∈ S.powerset, signProd A s' * spinProdPlusLim β r A, ?_⟩
      simp_rw [hprob_eq]
      refine tendsto_const_nhds.mul (tendsto_finset_sum S.powerset fun A _ => ?_)
      exact tendsto_const_nhds.mul (tendsto_spinProdPlusBox hβ hr A)
    have hsum_tend : ∃ l : ℝ≥0∞, Tendsto (fun L =>
        ∑ s ∈ Finset.univ.filter (fun s : S → Bool => s ∈ P), plusKernelBox β r L (elemCyl s))
        atTop (nhds l) := by
      refine ⟨∑ s ∈ Finset.univ.filter (fun s : S → Bool => s ∈ P),
        ENNReal.ofReal (helem s).choose, ?_⟩
      refine tendsto_finset_sum _ fun s _ => ?_
      have hspec := (helem s).choose_spec
      have h2 := (ENNReal.continuous_ofReal.tendsto _).comp hspec
      refine h2.congr fun L => ?_
      exact ENNReal.ofReal_toReal (measure_ne_top _ _)
    rcases hsum_tend with ⟨l, hl⟩
    refine ⟨l, hl.congr fun L => ?_⟩
    rw [hEq, measure_biUnion_finset hdisj (fun s _ =>
      isFinCyl_measurableSet ⟨S, {s}, by ext σ; simp [elemCyl, funext_iff]⟩)]
  rcases exists_cantor_measure (plusKernelBox β r) hlim_cyl with ⟨μ, hμ_prob, hμ_tend⟩
  have hμ_int_cyl : ∀ (S : Finset (Site d)) (f : (S → Bool) → ℝ),
      Tendsto (fun L => ∫ σ, f (fun x : S => σ x.1) ∂(plusKernelBox β r L))
        atTop (nhds (∫ σ, f (fun x : S => σ x.1) ∂μ)) := by
    intro S f
    let elemCyl : (S → Bool) → Set (SignConfig d) := fun s => {σ | ∀ x : S, σ x.1 = s x}
    have hmeas_elem : ∀ s : S → Bool, MeasurableSet (elemCyl s) := fun s =>
      isFinCyl_measurableSet ⟨S, {s}, by ext σ; simp [elemCyl, funext_iff]⟩
    have hdecomp : ∀ σ : SignConfig d,
        f (fun x : S => σ x.1) =
          ∑ s : S → Bool, (elemCyl s).indicator (fun _ => f s) σ := by
      intro σ
      rw [Finset.sum_eq_single (fun x : S => σ x.1)]
      · simp [elemCyl]
      · intro s _ hs
        have hnot : σ ∉ elemCyl s := fun h => hs (funext fun x => (h x).symm)
        simp [Set.indicator_of_notMem hnot]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hint_eq : ∀ (ν : Measure (SignConfig d)) [IsProbabilityMeasure ν],
        ∫ σ, f (fun x : S => σ x.1) ∂ν =
          ∑ s : S → Bool, (ν (elemCyl s)).toReal * f s := by
      intro ν _
      simp_rw [hdecomp]
      rw [integral_finset_sum]
      · refine Finset.sum_congr rfl fun s _ => ?_
        rw [integral_indicator_const _ (hmeas_elem s), smul_eq_mul, Measure.real]
      · intro s _
        exact (integrable_const (f s)).indicator (hmeas_elem s)
    simp_rw [hint_eq]
    refine tendsto_finset_sum Finset.univ fun s _ => ?_
    have hcyl : IsFinCyl (elemCyl s) := ⟨S, {s}, by ext σ; simp [elemCyl, funext_iff]⟩
    have htop : μ (elemCyl s) ≠ ∞ := measure_ne_top μ _
    exact ((ENNReal.continuousAt_toReal htop).tendsto.comp (hμ_tend _ hcyl)).mul_const (f s)
  have hμ_gibbs : IsSignGibbsState β r μ := by
    refine ⟨hμ_prob, ?_⟩
    intro Λ A hA
    -- Both `μ` and `A ↦ ∫⁻ τ, signGibbsKernel β r Λ τ A ∂μ` are probability measures on `SignConfig d`
    have hker_meas : ∀ B : Set (SignConfig d), MeasurableSet B →
        Measurable (fun τ : SignConfig d => signGibbsKernel β r Λ τ B) := by
      intro B hB
      simp_rw [signGibbsKernel_apply]
      refine Finset.measurable_sum _ fun σ _ => Measurable.mul ?_ ?_
      · refine ENNReal.measurable_ofReal.comp (Measurable.div ?_ ?_)
        · refine Real.continuous_exp.measurable.comp ?_
          unfold isingEnergy
          refine Measurable.add measurable_const (Finset.measurable_sum _ fun x _ => ?_)
          refine Measurable.mul ?_ measurable_const
          refine Finset.measurable_sum _ fun y _ =>
            measurable_const.mul ((measurable_of_finite isingSpin).comp (measurable_pi_apply y))
        · refine Finset.measurable_sum _ fun σ' _ => Real.continuous_exp.measurable.comp ?_
          unfold isingEnergy
          refine Measurable.add measurable_const (Finset.measurable_sum _ fun x _ => ?_)
          refine Measurable.mul ?_ measurable_const
          refine Finset.measurable_sum _ fun y _ =>
            measurable_const.mul ((measurable_of_finite isingSpin).comp (measurable_pi_apply y))
      · have hglue_meas : Measurable (fun τ : SignConfig d => glueSign Λ σ τ) :=
          measurable_pi_iff.mpr fun x => by
            by_cases hx : x ∈ Λ
            · simp only [glueSign, hx, ↓reduceDIte]; exact measurable_const
            · simp only [glueSign, hx, ↓reduceDIte]; exact measurable_pi_apply x
        simp_rw [Measure.dirac_apply' _ hB]
        exact (measurable_const.indicator hB).comp hglue_meas
    let ν : Measure (SignConfig d) :=
      Measure.ofMeasurable (fun B _ => ∫⁻ τ, signGibbsKernel β r Λ τ B ∂μ)
        (by simp)
        (fun f hf hdisj => by
          simp_rw [measure_iUnion hdisj hf]
          exact lintegral_tsum fun n => (hker_meas _ (hf n)).aemeasurable)
    have hν_apply : ∀ B, MeasurableSet B → ν B = ∫⁻ τ, signGibbsKernel β r Λ τ B ∂μ :=
      fun B hB => Measure.ofMeasurable_apply B hB
    haveI : IsProbabilityMeasure ν := ⟨by rw [hν_apply Set.univ MeasurableSet.univ]; simp⟩
    suffices hEq : μ = ν by
      calc μ A = ν A := congrFun (congrArg DFunLike.coe hEq) A
        _ = ∫⁻ τ, signGibbsKernel β r Λ τ A ∂μ := hν_apply A hA
    refine measure_ext_cantor fun B hB => ?_
    rcases hB with ⟨S₀, P₀, rfl⟩
    let S : Finset (Site d) := S₀ ∪ Λ ∪ Λ.biUnion nnNeighbors
    let f : (S → Bool) → ℝ := fun s =>
      (signGibbsKernel β r Λ (fun x => if hx : x ∈ S then s ⟨x, hx⟩ else true)
        ((fun ω (i : S₀) => ω i.1) ⁻¹' P₀)).toReal
    have hf_eq : ∀ τ : SignConfig d,
        f (fun x : S => τ x.1) =
          (signGibbsKernel β r Λ τ ((fun ω (i : S₀) => ω i.1) ⁻¹' P₀)).toReal := by
      intro τ
      let τ' : SignConfig d := fun x => if hx : x ∈ S then τ x else true
      have hbf : boundaryField β r Λ τ' = boundaryField β r Λ τ := by
        ext x
        refine Finset.sum_congr rfl fun y hy => ?_
        have hyS : y ∈ S := by
          simp only [S, Finset.mem_union, Finset.mem_biUnion]
          exact Or.inr ⟨x.1, x.2, (Finset.mem_filter.mp hy).1⟩
        simp [τ', hyS]
      have hdir : ∀ σ : Λ → Bool,
          Measure.dirac (glueSign Λ σ τ') ((fun ω (i : S₀) => ω i.1) ⁻¹' P₀) =
          Measure.dirac (glueSign Λ σ τ) ((fun ω (i : S₀) => ω i.1) ⁻¹' P₀) := by
        intro σ
        have hBmeas := isFinCyl_measurableSet ⟨S₀, P₀, rfl⟩
        rw [Measure.dirac_apply' _ hBmeas, Measure.dirac_apply' _ hBmeas]
        have hagree : (fun i : S₀ => glueSign Λ σ τ' i.1) = (fun i : S₀ => glueSign Λ σ τ i.1) := by
          ext i
          have hiS : i.1 ∈ S := by
            simp only [S, Finset.mem_union]; exact Or.inl (Or.inl i.2)
          by_cases hiΛ : i.1 ∈ Λ <;> simp [glueSign, hiΛ, τ', hiS]
        simp only [Set.indicator_apply, Set.mem_preimage, hagree, Pi.one_apply]
      dsimp only [f]
      congr 1
      rw [signGibbsKernel_apply, signGibbsKernel_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [hbf, hdir σ]
    have hBmeas := isFinCyl_measurableSet ⟨S₀, P₀, rfl⟩
    have hlim1 : Tendsto (fun L => (plusKernelBox β r L ((fun ω (i : S₀) => ω i.1) ⁻¹' P₀)).toReal)
        atTop (nhds (μ ((fun ω (i : S₀) => ω i.1) ⁻¹' P₀)).toReal) :=
      (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp (hμ_tend _ ⟨S₀, P₀, rfl⟩)
    have hlim2 : Tendsto (fun L => ∫ τ, f (fun x : S => τ x.1) ∂(plusKernelBox β r L))
        atTop (nhds (∫ τ, f (fun x : S => τ x.1) ∂μ)) := hμ_int_cyl S f
    have hagree_ev : ∀ᶠ (L : ℕ) in atTop,
        (plusKernelBox β r L ((fun ω (i : S₀) => ω i.1) ⁻¹' P₀)).toReal =
          ∫ τ, f (fun x : S => τ x.1) ∂(plusKernelBox β r L) := by
      filter_upwards [Filter.eventually_ge_atTop (minBoxRadius Λ)] with (L : ℕ) hL
      have hΛsub : Λ ⊆ box (d := d) L := (subset_box_minBoxRadius Λ).trans (box_mono hL)
      let ind : SignConfig d → ℝ := ((fun ω (i : S₀) => ω i.1) ⁻¹' P₀).indicator (fun _ => 1)
      have h1 : (plusKernelBox β r L ((fun ω (i : S₀) => ω i.1) ⁻¹' P₀)).toReal =
          ∫ η, ind η ∂(plusKernelBox β r L) := by
        rw [integral_indicator_const _ hBmeas, smul_eq_mul, mul_one, Measure.real]
      have h2 : ∀ τ, f (fun x : S => τ x.1) = ∫ η, ind η ∂(signGibbsKernel β r Λ τ) := fun τ => by
        rw [hf_eq τ, integral_indicator_const _ hBmeas, smul_eq_mul, mul_one, Measure.real]
      simp_rw [h1, h2]
      exact (signGibbsKernel_comp_of_subset β r hΛsub (fun _ => true) ind).symm
    have hEq_real : (μ ((fun ω (i : S₀) => ω i.1) ⁻¹' P₀)).toReal =
        ∫ τ, f (fun x : S => τ x.1) ∂μ :=
      tendsto_nhds_unique (hlim1.congr' hagree_ev) hlim2
    rw [hν_apply _ hBmeas]
    have hlint : (∫⁻ τ, signGibbsKernel β r Λ τ ((fun ω (i : S₀) => ω i.1) ⁻¹' P₀) ∂μ).toReal =
        ∫ τ, f (fun x : S => τ x.1) ∂μ := by
      simp_rw [hf_eq]
      rw [integral_toReal (hker_meas _ hBmeas).aemeasurable
        (Filter.Eventually.of_forall fun τ => measure_lt_top _ _)]
    have hne1 : μ ((fun ω (i : S₀) => ω i.1) ⁻¹' P₀) ≠ ∞ := measure_ne_top _ _
    have hne2 : (∫⁻ τ, signGibbsKernel β r Λ τ ((fun ω (i : S₀) => ω i.1) ⁻¹' P₀) ∂μ) ≠ ∞ := by
      rw [← hν_apply _ hBmeas]; exact measure_ne_top ν _
    exact (ENNReal.toReal_eq_toReal_iff' hne1 hne2).mp (hEq_real.trans hlint.symm)
  refine ⟨μ, hμ_gibbs, hμ_tend, fun x => ?_⟩
  have h1 := hμ_int_cyl {x} (fun s => isingSpin (s ⟨x, Finset.mem_singleton_self x⟩))
  have h2 : Tendsto (fun L => plusMagBox β r L x) atTop (nhds (plusMagLim β r x)) :=
    tendsto_spinProdPlusBox hβ hr {x}
  have heq : (fun L => plusMagBox β r L x) =
      fun L => ∫ σ, isingSpin (σ x) ∂(plusKernelBox β r L) := by
    ext L; simp [plusMagBox, spinProdPlusBox, signProd]
  rw [heq] at h2
  exact tendsto_nhds_unique h1 h2

private lemma isSignGibbsState_integral_eq {d : ℕ} {β : ℝ} {r : Site d → ℝ}
    {ρ : Measure (SignConfig d)} (hρ : IsSignGibbsState β r ρ)
    (Λ : Finset (Site d)) (f : SignConfig d → ℝ) (hf_meas : Measurable f)
    (M : ℝ) (hf_bd : ∀ σ, |f σ| ≤ M) :
    ∫ σ, f σ ∂ρ = ∫ τ, (∫ η, f η ∂(signGibbsKernel β r Λ τ)) ∂ρ := by
  haveI : IsProbabilityMeasure ρ := hρ.1
  have hker_meas : ∀ B : Set (SignConfig d), MeasurableSet B →
      Measurable (fun τ : SignConfig d => signGibbsKernel β r Λ τ B) := by
    intro B hB
    simp_rw [signGibbsKernel_apply]
    refine Finset.measurable_sum _ fun σ _ => Measurable.mul ?_ ?_
    · refine ENNReal.measurable_ofReal.comp (Measurable.div ?_ ?_)
      · refine Real.continuous_exp.measurable.comp ?_
        unfold isingEnergy
        refine Measurable.add measurable_const (Finset.measurable_sum _ fun x _ => ?_)
        refine Measurable.mul ?_ measurable_const
        refine Finset.measurable_sum _ fun y _ =>
          measurable_const.mul ((measurable_of_finite isingSpin).comp (measurable_pi_apply y))
      · refine Finset.measurable_sum _ fun σ' _ => Real.continuous_exp.measurable.comp ?_
        unfold isingEnergy
        refine Measurable.add measurable_const (Finset.measurable_sum _ fun x _ => ?_)
        refine Measurable.mul ?_ measurable_const
        refine Finset.measurable_sum _ fun y _ =>
          measurable_const.mul ((measurable_of_finite isingSpin).comp (measurable_pi_apply y))
    · have hglue_meas : Measurable (fun τ : SignConfig d => glueSign Λ σ τ) :=
        measurable_pi_iff.mpr fun x => by
          by_cases hx : x ∈ Λ
          · simp only [glueSign, hx, ↓reduceDIte]; exact measurable_const
          · simp only [glueSign, hx, ↓reduceDIte]; exact measurable_pi_apply x
      simp_rw [Measure.dirac_apply' _ hB]
      exact (measurable_const.indicator hB).comp hglue_meas
  -- Prove for indicators of measurable sets, then for nonnegative measurable bounded functions?
  -- Even simpler: prove only for `f = Set.indicator A (fun _ => 1)` when needed, OR note we only
  -- apply this to cylinder functions (which are finite linear combinations of indicators)!
  -- Actually, proving it for `Set.indicator A (fun _ => c)` is 4 lines, and every cylinder function
  -- is a finite sum of such indicators!
  -- Wait: here we can prove it directly for ANY bounded measurable `f` via `SimpleFunc` or `lintegral`!
  have hnonneg : ∀ g : SignConfig d → ℝ≥0∞, Measurable g →
      ∫⁻ σ, g σ ∂ρ = ∫⁻ τ, (∫⁻ η, g η ∂(signGibbsKernel β r Λ τ)) ∂ρ := by
    intro g hg
    refine Measurable.ennreal_induction (motive := fun g =>
      ∫⁻ σ, g σ ∂ρ = ∫⁻ τ, (∫⁻ η, g η ∂(signGibbsKernel β r Λ τ)) ∂ρ) ?_ ?_ ?_ hg
    · intro c s hs
      simp_rw [lintegral_indicator_const hs]
      rw [hρ.2 Λ s hs, lintegral_const_mul _ (hker_meas s hs)]
    · intro f₁ f₂ _ hf₁ hf₂ h1 h2
      have hker_int : ∀ h : SignConfig d → ℝ≥0∞, Measurable h →
          Measurable (fun τ => ∫⁻ η, h η ∂(signGibbsKernel β r Λ τ)) := by
        intro h hh
        refine Measurable.ennreal_induction (motive := fun h =>
          Measurable (fun τ => ∫⁻ η, h η ∂(signGibbsKernel β r Λ τ))) ?_ ?_ ?_ hh
        · intro c s hs
          simp_rw [lintegral_indicator_const hs]
          exact (hker_meas s hs).const_mul c
        · intro a b _ ha hb hma hmb
          simp_rw [Pi.add_apply, lintegral_add_left ha]
          exact hma.add hmb
        · intro a ha hmono hma
          simp_rw [lintegral_iSup ha hmono]
          exact Measurable.iSup hma
      simp_rw [Pi.add_apply, lintegral_add_left hf₁]
      rw [h1, h2, ← lintegral_add_left (hker_int f₁ hf₁)]
    · intro fn hfn hmono ih
      have hmono' : Monotone (fun n τ => ∫⁻ η, fn n η ∂(signGibbsKernel β r Λ τ)) :=
        fun n m hnm τ => lintegral_mono (hmono hnm)
      have hker_int : ∀ n, Measurable (fun τ => ∫⁻ η, fn n η ∂(signGibbsKernel β r Λ τ)) := by
        intro n
        refine Measurable.ennreal_induction (motive := fun h =>
          Measurable (fun τ => ∫⁻ η, h η ∂(signGibbsKernel β r Λ τ))) ?_ ?_ ?_ (hfn n)
        · intro c s hs
          simp_rw [lintegral_indicator_const hs]
          exact (hker_meas s hs).const_mul c
        · intro a b _ ha hb hma hmb
          simp_rw [Pi.add_apply, lintegral_add_left ha]
          exact hma.add hmb
        · intro a ha hm hma
          simp_rw [lintegral_iSup ha hm]
          exact Measurable.iSup hma
      simp_rw [lintegral_iSup hfn hmono]
      rw [lintegral_iSup hker_int hmono']
      congr 1; ext n; exact ih n
  have hM : 0 ≤ M := le_trans (abs_nonneg (f (fun _ => true))) (hf_bd _)
  let g : SignConfig d → ℝ := fun σ => f σ + M
  have hg_nn : ∀ σ, 0 ≤ g σ := fun σ => by
    have := neg_le_of_abs_le (hf_bd σ); dsimp [g]; linarith
  have hg_le : ∀ σ, g σ ≤ 2 * M := fun σ => by
    have := le_trans (le_abs_self (f σ)) (hf_bd σ); dsimp [g]; linarith
  have hg_meas : Measurable g := hf_meas.add measurable_const
  have h1 := hnonneg (fun σ => ENNReal.ofReal (g σ)) (ENNReal.measurable_ofReal.comp hg_meas)
  have h1_lhs : (∫⁻ σ, ENNReal.ofReal (g σ) ∂ρ).toReal = ∫ σ, g σ ∂ρ :=
    (integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hg_nn)
      hg_meas.aestronglyMeasurable).symm
  have hker_g : ∀ τ, ∫⁻ η, ENNReal.ofReal (g η) ∂(signGibbsKernel β r Λ τ) =
      ENNReal.ofReal (∫ η, g η ∂(signGibbsKernel β r Λ τ)) := fun τ => by
    rw [ofReal_integral_eq_lintegral_ofReal _ (Filter.Eventually.of_forall hg_nn)]
    exact Integrable.of_bound hg_meas.aestronglyMeasurable (2 * M)
      (Filter.Eventually.of_forall fun η => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn η)]; exact hg_le η)
  simp_rw [hker_g] at h1
  have hint_g_ker : Integrable (fun τ => ∫ η, g η ∂(signGibbsKernel β r Λ τ)) ρ := by
    have hmeas_g_ker : Measurable (fun τ => ∫ η, g η ∂(signGibbsKernel β r Λ τ)) := by
      have h1' : (fun τ => ∫ η, g η ∂(signGibbsKernel β r Λ τ)) =
          fun τ => (∫⁻ η, ENNReal.ofReal (g η) ∂(signGibbsKernel β r Λ τ)).toReal := by
        ext τ
        rw [hker_g τ, ENNReal.toReal_ofReal]
        exact integral_nonneg hg_nn
      rw [h1']
      refine ENNReal.measurable_toReal.comp ?_
      refine Measurable.ennreal_induction (motive := fun h =>
        Measurable (fun τ => ∫⁻ η, h η ∂(signGibbsKernel β r Λ τ))) ?_ ?_ ?_
        (ENNReal.measurable_ofReal.comp hg_meas)
      · intro c s hs; simp_rw [lintegral_indicator_const hs]; exact (hker_meas s hs).const_mul c
      · intro a b _ ha hb hma hmb; simp_rw [Pi.add_apply, lintegral_add_left ha]; exact hma.add hmb
      · intro a ha hm hma; simp_rw [lintegral_iSup ha hm]; exact Measurable.iSup hma
    refine Integrable.of_bound hmeas_g_ker.aestronglyMeasurable (2 * M)
      (Filter.Eventually.of_forall fun τ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg hg_nn)]
    calc ∫ η, g η ∂(signGibbsKernel β r Λ τ) ≤ ∫ _, 2 * M ∂(signGibbsKernel β r Λ τ) :=
          integral_mono (Integrable.of_bound hg_meas.aestronglyMeasurable (2 * M)
            (Filter.Eventually.of_forall fun η => by
              rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn η)]; exact hg_le η))
            (integrable_const _) hg_le
      _ = 2 * M := by simp
  have h1_rhs : (∫⁻ τ, ENNReal.ofReal (∫ η, g η ∂(signGibbsKernel β r Λ τ)) ∂ρ).toReal =
      ∫ τ, (∫ η, g η ∂(signGibbsKernel β r Λ τ)) ∂ρ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_g_ker
      (Filter.Eventually.of_forall fun τ => integral_nonneg hg_nn)]
    rw [ENNReal.toReal_ofReal (integral_nonneg fun τ => integral_nonneg hg_nn)]
  have hg_eq : ∫ σ, g σ ∂ρ = ∫ τ, (∫ η, g η ∂(signGibbsKernel β r Λ τ)) ∂ρ := by
    rw [← h1_lhs, h1, h1_rhs]
  have hf_int : Integrable f ρ :=
    Integrable.of_bound hf_meas.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun σ => by simpa [Real.norm_eq_abs] using hf_bd σ)
  have hf_int_ker : ∀ τ, Integrable f (signGibbsKernel β r Λ τ) := fun τ =>
    Integrable.of_bound hf_meas.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun σ => by simpa [Real.norm_eq_abs] using hf_bd σ)
  have hshift1 : ∫ σ, g σ ∂ρ = (∫ σ, f σ ∂ρ) + M := by
    simpa [g] using integral_add hf_int (integrable_const M)
  have hshift2 : ∀ τ, ∫ η, g η ∂(signGibbsKernel β r Λ τ) =
      (∫ η, f η ∂(signGibbsKernel β r Λ τ)) + M := fun τ => by
    simpa [g] using integral_add (hf_int_ker τ) (integrable_const M)
  simp_rw [hshift2] at hg_eq
  rw [hshift1, integral_add (by
    have : (fun τ => ∫ η, f η ∂(signGibbsKernel β r Λ τ)) =
        fun τ => (∫ η, g η ∂(signGibbsKernel β r Λ τ)) - M := by
      ext τ; linarith [hshift2 τ]
    rw [this]; exact hint_g_ker.sub (integrable_const M)) (integrable_const M)] at hg_eq
  simp only [integral_const, probReal_univ, one_smul] at hg_eq
  linarith

private lemma hasUniqueSignGibbs_iff_plusMag_eq_zero {d : ℕ} (β : ℝ) (hβ : 0 < β)
    (r : Site d → ℝ) (hr : ∀ x, 0 ≤ r x) :
    HasUniqueSignGibbs β r ↔ ∀ x : Site d, plusMagLim β r x = 0 := by
  rcases exists_plusSignGibbsState β hβ.le r hr with ⟨μp, hμp_gibbs, hμp_tend, hμp_mag⟩
  haveI : IsProbabilityMeasure μp := hμp_gibbs.1
  constructor
  · rintro ⟨ρ, _, huniq⟩ x
    have h1 : μp = ρ := huniq μp hμp_gibbs
    have h2 : μp.map flipSign = ρ := huniq (μp.map flipSign) (flipSign_preserves_isSignGibbsState hμp_gibbs)
    have hflip : μp.map flipSign = μp := h2.trans h1.symm
    have hneg : ∫ σ, isingSpin (σ x) ∂μp = -(∫ σ, isingSpin (σ x) ∂μp) := by
      calc ∫ σ, isingSpin (σ x) ∂μp
          = ∫ σ, isingSpin (σ x) ∂(μp.map flipSign) := by rw [hflip]
        _ = ∫ σ, isingSpin (flipSign σ x) ∂μp := by
            rw [integral_map measurable_flipSign.aemeasurable]
            exact ((measurable_of_finite isingSpin).comp (measurable_pi_apply x)).aestronglyMeasurable
        _ = ∫ σ, -(isingSpin (σ x)) ∂μp := by simp [flipSign, isingSpin_not]
        _ = -(∫ σ, isingSpin (σ x) ∂μp) := integral_neg _
    linarith [hμp_mag x]
  · intro hmag
    refine ⟨μp, hμp_gibbs, fun ρ hρ => ?_⟩
    haveI : IsProbabilityMeasure ρ := hρ.1
    refine measure_ext_cantor fun A hA => ?_
    rcases hA with ⟨S, P, rfl⟩
    let B : Set (SignConfig d) := (fun ω (i : S) => ω i.1) ⁻¹' P
    have hBmeas : MeasurableSet B := isFinCyl_measurableSet ⟨S, P, rfl⟩
    let ind : SignConfig d → ℝ := B.indicator (fun _ => 1)
    have hind_meas : Measurable ind := measurable_const.indicator hBmeas
    have hind_bd : ∀ σ, |ind σ| ≤ 1 := fun σ => by
      dsimp only [ind]; rw [Set.indicator_apply]; split_ifs <;> norm_num
    have hdiff_le : ∀ L, S ⊆ box (d := d) L →
        |(ρ B).toReal - (plusKernelBox β r L B).toReal| ≤ 2 * ∑ x ∈ S, plusMagBox β r L x := by
      intro L hSL
      have hρB : (ρ B).toReal = ∫ σ, ind σ ∂ρ := by
        rw [integral_indicator_const _ hBmeas, smul_eq_mul, mul_one, Measure.real]
      have hpB : (plusKernelBox β r L B).toReal = ∫ σ, ind σ ∂(plusKernelBox β r L) := by
        rw [integral_indicator_const _ hBmeas, smul_eq_mul, mul_one, Measure.real]
      rw [hρB, hpB, isSignGibbsState_integral_eq hρ (box L) ind hind_meas 1 hind_bd]
      have hpoint : ∀ τ : SignConfig d,
          |(∫ η, ind η ∂(signGibbsKernel β r (box L) τ)) -
            (∫ η, ind η ∂(plusKernelBox β r L))| ≤ 2 * ∑ x ∈ S, plusMagBox β r L x := by
        intro τ
        unfold plusKernelBox
        rw [integral_signGibbsKernel_eq_isingExpect, integral_signGibbsKernel_eq_isingExpect,
          boundaryField_true]
        let Ssub : Finset (box (d := d) L) := S.attach.image (fun x => ⟨x.1, hSL x.2⟩)
        have hstep := isingExpect_sub_abs_le_of_le_field
          (internalEdgesSub (box L)) (JΛ β r (box L))
          (boundaryField β r (box L) τ) (plusField β r (box L))
          (fun e _ => JΛ_nonneg hβ.le hr _ e)
          (boundaryField_le_plusField hβ.le hr (box L) τ)
          Ssub (fun σ => ind (glueSign (box L) σ (fun _ => true))) 1 zero_le_one
          (fun σ => hind_bd _)
          (fun σ₁ σ₂ heq => by
            have hEq' : (fun i : S => glueSign (box L) σ₁ (fun _ => true) i.1) =
                (fun i : S => glueSign (box L) σ₂ (fun _ => true) i.1) := by
              ext i
              simp only [glueSign, hSL i.2, ↓reduceDIte]
              exact heq ⟨i.1, hSL i.2⟩ (Finset.mem_image.mpr ⟨i, Finset.mem_attach _ _, rfl⟩)
            simp only [ind, B, Set.indicator_apply, Set.mem_preimage, hEq'])
        have hind_eq : (fun σ => ind (glueSign (box L) σ τ)) =
            (fun σ => ind (glueSign (box L) σ (fun _ => true))) := by
          ext σ
          have hEq' : (fun i : S => glueSign (box L) σ τ i.1) =
              (fun i : S => glueSign (box L) σ (fun _ => true) i.1) := by
            ext i; simp [glueSign, hSL i.2]
          simp only [ind, B, Set.indicator_apply, Set.mem_preimage, hEq']
        rw [hind_eq, abs_sub_comm]
        refine le_trans hstep ?_
        rw [one_mul, Finset.mul_sum,
          Finset.sum_image (g := fun x : S => (⟨x.1, hSL x.2⟩ : box (d := d) L))
            (fun _ _ _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h)),
          ← Finset.sum_attach S]
        refine Finset.sum_le_sum fun x _ => ?_
        have hxL : ({x.1} : Finset (Site d)) ⊆ box (d := d) L :=
          Finset.singleton_subset_iff.mpr (hSL x.2)
        have hm_eq : isingExpect (internalEdgesSub (box L)) (JΛ β r (box L))
            (plusField β r (box L)) (fun σ => isingSpin (σ ⟨x.1, hSL x.2⟩)) = plusMagBox β r L x.1 := by
          unfold plusMagBox
          rw [spinProdPlusBox_eq_isingExpect β r hxL]
          congr 1; ext σ
          unfold spinProd
          have himg : ({x.1} : Finset (Site d)).attach.image (fun z => (⟨z.1, hxL z.2⟩ : box (d := d) L)) =
              {⟨x.1, hSL x.2⟩} := by
            ext z; simp [Subtype.ext_iff]; tauto
          rw [himg, Finset.prod_singleton]
        have hlow : -plusMagBox β r L x.1 ≤
            isingExpect (internalEdgesSub (box L)) (JΛ β r (box L))
              (boundaryField β r (box L) τ) (fun σ => isingSpin (σ ⟨x.1, hSL x.2⟩)) := by
          have hcomp := ising_doubled_sign_comparison (internalEdgesSub (box L)) (JΛ β r (box L))
            (boundaryField β r (box L) τ) (fun e _ => JΛ_nonneg hβ.le hr _ e) {⟨x.1, hSL x.2⟩}
          have hmono := isingExpect_mono_coupling_field (internalEdgesSub (box L))
            (JΛ β r (box L)) (JΛ β r (box L))
            (fun v => |boundaryField β r (box L) τ v|) (plusField β r (box L))
            (fun e _ => JΛ_nonneg hβ.le hr _ e) (fun _ _ => le_rfl)
            (fun _ => abs_nonneg _) (abs_boundaryField_le_plusField hβ.le hr (box L) τ)
            {⟨x.1, hSL x.2⟩}
          have hsp : (spinProd ({⟨x.1, hSL x.2⟩} : Finset (box (d := d) L))) =
              fun σ => isingSpin (σ ⟨x.1, hSL x.2⟩) := by ext σ; simp [spinProd]
          rw [hsp] at hcomp hmono
          rw [hm_eq] at hmono
          exact neg_le_of_abs_le (le_trans hcomp hmono)
        rw [hm_eq]; linarith
      have hint_ker : Integrable (fun τ => ∫ η, ind η ∂(signGibbsKernel β r (box L) τ)) ρ := by
        have hmeas_fn : Measurable (fun τ => ∫ η, ind η ∂(signGibbsKernel β r (box L) τ)) := by
          simp_rw [integral_signGibbsKernel_eq_isingExpect]
          unfold isingExpect isingZ isingWeight
          refine Measurable.div (Finset.measurable_sum _ fun σ _ => Measurable.mul ?_ ?_)
            (Finset.measurable_sum _ fun σ _ => ?_)
          · refine Real.continuous_exp.measurable.comp ?_
            unfold isingEnergy
            refine Measurable.add measurable_const (Finset.measurable_sum _ fun x _ =>
              (Finset.measurable_sum _ fun y _ =>
                measurable_const.mul ((measurable_of_finite isingSpin).comp (measurable_pi_apply y))).mul
                measurable_const)
          · exact hind_meas.comp (measurable_pi_iff.mpr fun x => by
              by_cases hx : x ∈ box (d := d) L
              · simp only [glueSign, hx, ↓reduceDIte]; exact measurable_const
              · simp only [glueSign, hx, ↓reduceDIte]; exact measurable_pi_apply x)
          · refine Real.continuous_exp.measurable.comp ?_
            unfold isingEnergy
            refine Measurable.add measurable_const (Finset.measurable_sum _ fun x _ =>
              (Finset.measurable_sum _ fun y _ =>
                measurable_const.mul ((measurable_of_finite isingSpin).comp (measurable_pi_apply y))).mul
                measurable_const)
        refine Integrable.of_bound hmeas_fn.aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun τ => ?_)
        rw [integral_signGibbsKernel_eq_isingExpect, Real.norm_eq_abs]
        exact abs_isingExpect_le _ _ _ _ 1 (fun _ => hind_bd _)
      calc
        |(∫ τ, (∫ η, ind η ∂(signGibbsKernel β r (box L) τ)) ∂ρ) -
            (∫ η, ind η ∂(plusKernelBox β r L))|
            = |∫ τ, ((∫ η, ind η ∂(signGibbsKernel β r (box L) τ)) -
                (∫ η, ind η ∂(plusKernelBox β r L))) ∂ρ| := by
              rw [integral_sub hint_ker (integrable_const _), integral_const, probReal_univ, one_smul]
        _ ≤ ∫ τ, |(∫ η, ind η ∂(signGibbsKernel β r (box L) τ)) -
                (∫ η, ind η ∂(plusKernelBox β r L))| ∂ρ := abs_integral_le_integral_abs
        _ ≤ ∫ _, (2 * ∑ x ∈ S, plusMagBox β r L x) ∂ρ :=
              integral_mono (hint_ker.sub (integrable_const _)).abs (integrable_const _) hpoint
        _ = 2 * ∑ x ∈ S, plusMagBox β r L x := by simp
    have hlim_lhs : Tendsto (fun L => |(ρ B).toReal - (plusKernelBox β r L B).toReal|)
        atTop (nhds |(ρ B).toReal - (μp B).toReal|) := by
      have h1 := (ENNReal.continuousAt_toReal (measure_ne_top μp B)).tendsto.comp
        (hμp_tend B ⟨S, P, rfl⟩)
      exact (tendsto_const_nhds.sub h1).abs
    have hlim_rhs : Tendsto (fun L => 2 * ∑ x ∈ S, plusMagBox β r L x) atTop (nhds 0) := by
      have h1 : Tendsto (fun L => 2 * ∑ x ∈ S, plusMagBox β r L x)
          atTop (nhds (2 * ∑ x ∈ S, plusMagLim β r x)) :=
        tendsto_const_nhds.mul (tendsto_finset_sum S fun x _ => tendsto_spinProdPlusBox hβ.le hr {x})
      simpa [hmag] using h1
    have hle0 : |(ρ B).toReal - (μp B).toReal| ≤ 0 := by
      refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
      filter_upwards [Filter.eventually_ge_atTop (minBoxRadius S)] with (L : ℕ) hL
      exact hdiff_le L ((subset_box_minBoxRadius S).trans (box_mono hL))
    have hEq_real : (ρ B).toReal = (μp B).toReal := sub_eq_zero.mp (abs_nonpos_iff.mp hle0)
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ρ B) (measure_ne_top μp B)).mp hEq_real

private lemma continuous_plusMagBox {d : ℕ} (β : ℝ) (L : ℕ) (x : Site d) (hx : x ∈ box (d := d) L) :
    Continuous (fun r : Site d → ℝ => plusMagBox β r L x) := by
  have hxL : ({x} : Finset (Site d)) ⊆ box (d := d) L := Finset.singleton_subset_iff.mpr hx
  have heq : (fun r : Site d → ℝ => plusMagBox β r L x) =
      fun r => isingExpect (internalEdgesSub (box L)) (JΛ β r (box L))
        (plusField β r (box L)) (spinProd (({x} : Finset (Site d)).attach.image (fun z => ⟨z.1, hxL z.2⟩))) := by
    ext r; exact spinProdPlusBox_eq_isingExpect β r hxL
  rw [heq]
  unfold isingExpect isingZ isingWeight
  have hcont_H : ∀ σ : box (d := d) L → Bool,
      Continuous (fun r : Site d → ℝ =>
        isingEnergy (internalEdgesSub (box L)) (JΛ β r (box L)) (plusField β r (box L)) σ) := by
    intro σ
    unfold isingEnergy
    refine Continuous.add (continuous_finset_sum _ fun e _ => ?_)
      (continuous_finset_sum _ fun v _ => ?_)
    · refine Continuous.mul ?_ continuous_const
      induction e using Sym2.ind with
      | _ a b =>
        simp only [JΛ, Sym2.map_mk, embeddedCoupling, Sym2.lift_mk]
        exact (continuous_const.mul (continuous_apply a.1)).mul (continuous_apply b.1)
    · refine Continuous.mul ?_ continuous_const
      unfold plusField
      exact continuous_finset_sum _ fun y _ =>
        (continuous_const.mul (continuous_apply v.1)).mul (continuous_apply y)
  refine Continuous.div
    (continuous_finset_sum _ fun σ _ => (Real.continuous_exp.comp (hcont_H σ)).mul continuous_const)
    (continuous_finset_sum _ fun σ _ => Real.continuous_exp.comp (hcont_H σ))
    (fun r => (isingZ_pos _ _ _).ne')

/-- On nonnegative environments, `HasUniqueSignGibbs β r` is characterized by vanishing of the
measurable plus-boundary magnetization `m_r^+(x) = 0` at every site `x : Site d`, hence is a
measurable set of environments. -/
theorem measurableSet_hasUniqueSignGibbs {d : ℕ} (β : ℝ) (hβ : 0 < β) :
    MeasurableSet {r : Site d → ℝ | (∀ x, 0 ≤ r x) ∧ HasUniqueSignGibbs β r} := by
  have hEq : {r : Site d → ℝ | (∀ x, 0 ≤ r x) ∧ HasUniqueSignGibbs β r} =
      (⋂ x : Site d, {r : Site d → ℝ | 0 ≤ r x}) ∩
      (⋂ x : Site d, {r : Site d → ℝ |
        (⨅ L : ℕ, ENNReal.ofReal (plusMagBox β r (L + linfNorm x) x)) = 0}) := by
    ext r
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨hr, huniq⟩
      refine ⟨hr, fun x => ?_⟩
      have hzero : plusMagLim β r x = 0 := (hasUniqueSignGibbs_iff_plusMag_eq_zero β hβ r hr).mp huniq x
      have htend : Tendsto (fun L : ℕ => ENNReal.ofReal (plusMagBox β r (L + linfNorm x) x))
          atTop (nhds 0) := by
        have h1 : Tendsto (fun L : ℕ => plusMagBox β r (L + linfNorm x) x) atTop (nhds 0) := by
          rw [← hzero]
          exact (tendsto_spinProdPlusBox hβ.le hr {x}).comp (tendsto_add_atTop_nat (linfNorm x))
        have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp h1
        simpa [Function.comp_def] using h2
      have hanti : Antitone (fun L : ℕ => ENNReal.ofReal (plusMagBox β r (L + linfNorm x) x)) :=
        fun L₁ L₂ hL => ENNReal.ofReal_le_ofReal (spinProdPlusBox_antitone hβ.le hr
          (Finset.singleton_subset_iff.mpr (mem_box_iff.mpr (Nat.le_add_left _ _)))
          (Nat.add_le_add_right hL _))
      exact tendsto_nhds_unique (tendsto_atTop_iInf hanti) htend
    · rintro ⟨hr, hinf⟩
      refine ⟨hr, (hasUniqueSignGibbs_iff_plusMag_eq_zero β hβ r hr).mpr fun x => ?_⟩
      have hanti : Antitone (fun L : ℕ => ENNReal.ofReal (plusMagBox β r (L + linfNorm x) x)) :=
        fun L₁ L₂ hL => ENNReal.ofReal_le_ofReal (spinProdPlusBox_antitone hβ.le hr
          (Finset.singleton_subset_iff.mpr (mem_box_iff.mpr (Nat.le_add_left _ _)))
          (Nat.add_le_add_right hL _))
      have htend1 : Tendsto (fun L : ℕ => ENNReal.ofReal (plusMagBox β r (L + linfNorm x) x))
          atTop (nhds 0) := by
        rw [← hinf x]
        exact tendsto_atTop_iInf hanti
      have htend2 : Tendsto (fun L : ℕ => ENNReal.ofReal (plusMagBox β r (L + linfNorm x) x))
          atTop (nhds (ENNReal.ofReal (plusMagLim β r x))) :=
        (ENNReal.continuous_ofReal.tendsto _).comp
          ((tendsto_spinProdPlusBox hβ.le hr {x}).comp (tendsto_add_atTop_nat (linfNorm x)))
      have heq0 : ENNReal.ofReal (plusMagLim β r x) = 0 := tendsto_nhds_unique htend2 htend1
      have hle0 : plusMagLim β r x ≤ 0 := ENNReal.ofReal_eq_zero.mp heq0
      exact le_antisymm hle0 (spinProdPlusLim_nonneg hβ.le hr {x})
  rw [hEq]
  refine MeasurableSet.inter (MeasurableSet.iInter fun x => ?_) (MeasurableSet.iInter fun x => ?_)
  · exact measurableSet_Ici.preimage (measurable_pi_apply x)
  · have hm : Measurable (fun r : Site d → ℝ =>
        ⨅ L : ℕ, ENNReal.ofReal (plusMagBox β r (L + linfNorm x) x)) :=
      Measurable.iInf fun L => ENNReal.measurable_ofReal.comp
        (continuous_plusMagBox β (L + linfNorm x) x (mem_box_iff.mpr (Nat.le_add_left _ _))).measurable
    exact (measurableSet_singleton (0 : ℝ≥0∞)).preimage hm

/-- Reflection of `Vec n` across the hyperplane `v^⊥` (`x ↦ x - 2 (v · x) v`). -/
def reflectAcross {n : ℕ} (v : Spin n) : Vec n ≃ₗᵢ[ℝ] Vec n where
  toLinearEquiv :=
    { toFun := fun x => x - (2 * inner ℝ (v : Vec n) x) • (v : Vec n)
      invFun := fun x => x - (2 * inner ℝ (v : Vec n) x) • (v : Vec n)
      map_add' := fun x y => by
        rw [inner_add_right, mul_add, add_smul]
        abel
      map_smul' := fun c x => by
        rw [real_inner_smul_right, RingHom.id_apply]
        have h : (2 * (c * inner ℝ (v : Vec n) x)) • (v : Vec n) =
            c • ((2 * inner ℝ (v : Vec n) x) • (v : Vec n)) := by
          rw [smul_smul]; ring_nf
        rw [h, smul_sub]
      left_inv := fun x => by
        dsimp only
        have hv : inner ℝ (v : Vec n) (v : Vec n) = 1 := by
          rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp v.2, one_pow]
        rw [inner_sub_right, real_inner_smul_right, hv, mul_one]
        have : 2 * (inner ℝ (v : Vec n) x - 2 * inner ℝ (v : Vec n) x) =
            -(2 * inner ℝ (v : Vec n) x) := by ring
        rw [this, neg_smul, sub_neg_eq_add, sub_add_cancel]
      right_inv := fun x => by
        dsimp only
        have hv : inner ℝ (v : Vec n) (v : Vec n) = 1 := by
          rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp v.2, one_pow]
        rw [inner_sub_right, real_inner_smul_right, hv, mul_one]
        have : 2 * (inner ℝ (v : Vec n) x - 2 * inner ℝ (v : Vec n) x) =
            -(2 * inner ℝ (v : Vec n) x) := by ring
        rw [this, neg_smul, sub_neg_eq_add, sub_add_cancel] }
  norm_map' := fun x => by
    change ‖x - (2 * inner ℝ (v : Vec n) x) • (v : Vec n)‖ = ‖x‖
    have hv : inner ℝ (v : Vec n) (v : Vec n) = 1 := by
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp v.2, one_pow]
    have hsq : ‖x - (2 * inner ℝ (v : Vec n) x) • (v : Vec n)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      rw [inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_left, hv, real_inner_comm x (v : Vec n)]
      ring
    nlinarith [norm_nonneg (x - (2 * inner ℝ (v : Vec n) x) • (v : Vec n)), norm_nonneg x]

/-! ### Section 6: Spin Decomposition, Reflection, Sign-Averaging, and Free Two-Point Bound -/

private def spinSign {n : ℕ} (v : Spin n) (s : Spin n) : Bool :=
  decide (0 ≤ spinDot v s)

private def signField {d n : ℕ} (v : Spin n) (ω : Config d n) : SignConfig d :=
  fun x => spinSign v (ω x)

private def posSpin {n : ℕ} (v : Spin n) (s : Spin n) : Spin n :=
  if 0 ≤ spinDot v s then s else rotateSpin (reflectAcross v) s

private def setSign {n : ℕ} (v : Spin n) (b : Bool) (s : Spin n) : Spin n :=
  if b then posSpin v s else rotateSpin (reflectAcross v) (posSpin v s)

private def setSignOn {d n : ℕ} (Λ : Finset (Site d)) (v : Spin n) (σ : Λ → Bool)
    (ω : Config d n) : Config d n :=
  fun x => if hx : x ∈ Λ then setSign v (σ ⟨x, hx⟩) (ω x) else ω x

private lemma spinDot_reflectAcross_right {n : ℕ} (v s : Spin n) :
    spinDot v (rotateSpin (reflectAcross v) s) = -spinDot v s := by
  have hv : inner ℝ (v : Vec n) (v : Vec n) = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp v.2, one_pow]
  change inner ℝ (v : Vec n) ((s : Vec n) - (2 * inner ℝ (v : Vec n) (s : Vec n)) • (v : Vec n)) =
    -inner ℝ (v : Vec n) (s : Vec n)
  rw [inner_sub_right, real_inner_smul_right, hv]
  ring

private lemma rotateSpin_reflectAcross_invol {n : ℕ} (v s : Spin n) :
    rotateSpin (reflectAcross v) (rotateSpin (reflectAcross v) s) = s := by
  apply Subtype.ext
  exact (reflectAcross v).left_inv s.1

private lemma spinDot_setSign_v {n : ℕ} (v : Spin n) (b : Bool) (s : Spin n) :
    spinDot v (setSign v b s) = isingSpin b * |spinDot v s| := by
  have hpos : spinDot v (posSpin v s) = |spinDot v s| := by
    unfold posSpin
    split_ifs with h
    · exact (abs_of_nonneg h).symm
    · rw [spinDot_reflectAcross_right, abs_of_neg (lt_of_not_ge h)]
  unfold setSign
  cases b
  · simp [isingSpin, spinDot_reflectAcross_right, hpos]
  · simp [isingSpin, hpos]

private lemma abs_spinDot_setSign {n : ℕ} (v : Spin n) (b : Bool) (s : Spin n) :
    |spinDot v (setSign v b s)| = |spinDot v s| := by
  rw [spinDot_setSign_v, abs_mul]
  cases b <;> simp [isingSpin]

private lemma setSign_spinSign {n : ℕ} (v s : Spin n) :
    setSign v (spinSign v s) s = s := by
  unfold setSign spinSign posSpin
  by_cases h : 0 ≤ spinDot v s
  · simp [h]
  · simp [h, rotateSpin_reflectAcross_invol]

private lemma setSign_not {n : ℕ} (v : Spin n) (b : Bool) (s : Spin n) :
    setSign v (!b) s = rotateSpin (reflectAcross v) (setSign v b s) := by
  cases b <;> simp [setSign, rotateSpin_reflectAcross_invol]

private lemma setSign_setSign {n : ℕ} (v : Spin n) (b₁ b₂ : Bool) (s : Spin n) :
    setSign v b₁ (setSign v b₂ s) = setSign v b₁ s := by
  have hpos_id : posSpin v (rotateSpin (reflectAcross v) s) = posSpin v s := by
    unfold posSpin
    rw [spinDot_reflectAcross_right, rotateSpin_reflectAcross_invol]
    by_cases h0 : spinDot v s = 0
    · have hfix : rotateSpin (reflectAcross v) s = s := by
        apply Subtype.ext
        change (s : Vec n) - (2 * inner ℝ (v : Vec n) (s : Vec n)) • (v : Vec n) = s.1
        change inner ℝ (v : Vec n) (s : Vec n) = 0 at h0
        simp [h0]
      simp [h0, hfix]
    · by_cases hpos : 0 ≤ spinDot v s
      · have hneg : ¬ 0 ≤ -spinDot v s := by
          have : 0 < spinDot v s := lt_of_le_of_ne hpos (Ne.symm h0)
          linarith
        simp [hpos, hneg]
      · have hneg : 0 ≤ -spinDot v s := by linarith
        simp [hpos, hneg]
  have hpos_pos : posSpin v (posSpin v s) = posSpin v s := by
    unfold posSpin
    by_cases h : 0 ≤ spinDot v s
    · simp [h]
    · simp [h, spinDot_reflectAcross_right, le_of_lt (neg_pos.mpr (lt_of_not_ge h))]
  unfold setSign
  have hpos_id' : ∀ t : Spin n, posSpin v (rotateSpin (reflectAcross v) t) = posSpin v t := by
    intro t
    unfold posSpin
    rw [spinDot_reflectAcross_right, rotateSpin_reflectAcross_invol]
    by_cases h0 : spinDot v t = 0
    · have hfix : rotateSpin (reflectAcross v) t = t := by
        apply Subtype.ext
        change (t : Vec n) - (2 * inner ℝ (v : Vec n) (t : Vec n)) • (v : Vec n) = t.1
        change inner ℝ (v : Vec n) (t : Vec n) = 0 at h0
        simp [h0]
      simp [h0, hfix]
    · by_cases hpos : 0 ≤ spinDot v t
      · have hneg : ¬ 0 ≤ -spinDot v t := by
          have : 0 < spinDot v t := lt_of_le_of_ne hpos (Ne.symm h0)
          linarith
        simp [hpos, hneg]
      · have hneg : 0 ≤ -spinDot v t := by linarith
        simp [hpos, hneg]
  cases b₂
  · cases b₁ <;> simp only [Bool.false_eq_true, ↓reduceIte, hpos_id', hpos_pos]
  · simp only [↓reduceIte, hpos_pos]

private lemma spinDot_setSign_decomp {n : ℕ} (v : Spin n) (b₁ b₂ : Bool) (s₁ s₂ : Spin n) :
    spinDot (setSign v b₁ s₁) (setSign v b₂ s₂) =
      isingSpin b₁ * isingSpin b₂ * |spinDot v s₁| * |spinDot v s₂| +
        inner ℝ ((s₁ : Vec n) - (spinDot v s₁) • (v : Vec n))
                ((s₂ : Vec n) - (spinDot v s₂) • (v : Vec n)) := by
  have hv : inner ℝ (v : Vec n) (v : Vec n) = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp v.2, one_pow]
  have hvec : ∀ (b : Bool) (s : Spin n),
      (setSign v b s : Vec n) =
        (isingSpin b * |spinDot v s|) • (v : Vec n) + ((s : Vec n) - (spinDot v s) • (v : Vec n)) := by
    intro b s
    have hpos : (posSpin v s : Vec n) =
        (|spinDot v s|) • (v : Vec n) + ((s : Vec n) - (spinDot v s) • (v : Vec n)) := by
      unfold posSpin
      split_ifs with h
      · rw [abs_of_nonneg h]; abel
      · rw [abs_of_neg (lt_of_not_ge h)]
        change (s : Vec n) - (2 * inner ℝ (v : Vec n) (s : Vec n)) • (v : Vec n) =
          (-spinDot v s) • (v : Vec n) + ((s : Vec n) - (spinDot v s) • (v : Vec n))
        change (s : Vec n) - (2 * spinDot v s) • (v : Vec n) = _
        have : (2 * spinDot v s) • (v : Vec n) = (spinDot v s) • (v : Vec n) + (spinDot v s) • (v : Vec n) := by
          rw [← add_smul]; ring_nf
        rw [this, neg_smul]; abel
    unfold setSign
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, isingSpin, neg_one_mul]
      change (posSpin v s : Vec n) - (2 * spinDot v (posSpin v s)) • (v : Vec n) = _
      have hdot : spinDot v (posSpin v s) = |spinDot v s| := by
        simpa [setSign, isingSpin] using spinDot_setSign_v v true s
      rw [hdot, hpos]
      have : (2 * |spinDot v s|) • (v : Vec n) = |spinDot v s| • (v : Vec n) + |spinDot v s| • (v : Vec n) := by
        rw [← add_smul]; ring_nf
      rw [this, neg_smul]; abel
    · simp only [↓reduceIte, isingSpin, one_mul, hpos]
  have horth : ∀ s : Spin n, inner ℝ (v : Vec n) ((s : Vec n) - (spinDot v s) • (v : Vec n)) = 0 := by
    intro s
    rw [inner_sub_right, real_inner_smul_right, hv, mul_one]
    change spinDot v s - spinDot v s = 0
    ring
  have h_comm : inner ℝ ((s₁ : Vec n) - spinDot v s₁ • (v : Vec n)) (v : Vec n) = 0 := by
    rw [real_inner_comm]; exact horth s₁
  unfold spinDot
  rw [hvec b₁ s₁, hvec b₂ s₂, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    hv, horth s₂, h_comm]
  unfold spinDot
  ring

private lemma measurable_setSign {n : ℕ} (v : Spin n) (b : Bool) :
    Measurable (setSign v b) := by
  have hcont_dot : Continuous (fun s : Spin n => spinDot v s) :=
    continuous_spinDot.comp (continuous_const.prodMk continuous_id)
  have hmeas_pos : Measurable (posSpin v) := by
    unfold posSpin
    exact Measurable.ite (measurableSet_Ici.preimage hcont_dot.measurable)
      measurable_id (measurable_rotateSpin (reflectAcross v))
  unfold setSign
  cases b
  · exact (measurable_rotateSpin (reflectAcross v)).comp hmeas_pos
  · exact hmeas_pos

private lemma measurable_setSignOn {d n : ℕ} (Λ : Finset (Site d)) (v : Spin n) (σ : Λ → Bool) :
    Measurable (setSignOn Λ v σ) := by
  refine measurable_pi_iff.mpr fun x => ?_
  by_cases hx : x ∈ Λ
  · simp only [setSignOn, dif_pos hx]
    exact (measurable_setSign v (σ ⟨x, hx⟩)).comp (measurable_pi_apply x)
  · simp only [setSignOn, dif_neg hx]
    exact measurable_pi_apply x

private lemma pi_uniformSpin_map_coord {ι : Type*} [Fintype ι] {n : ℕ} [NeZero n]
    (f : ι → Spin n → Spin n) (hf_meas : ∀ i, Measurable (f i))
    (hf_pres : ∀ i, (uniformSpin n).map (f i) = uniformSpin n) :
    (Measure.pi (fun _ : ι => uniformSpin n)).map (fun s i => f i (s i)) =
      Measure.pi (fun _ : ι => uniformSpin n) := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  have hmeas_all : Measurable (fun s : ι → Spin n => fun i => f i (s i)) :=
    measurable_pi_iff.mpr fun i => (hf_meas i).comp (measurable_pi_apply i)
  rw [Measure.map_apply hmeas_all (MeasurableSet.univ_pi hs)]
  have hpre : (fun x i => f i (x i)) ⁻¹' Set.univ.pi s = Set.univ.pi (fun i => f i ⁻¹' s i) := by
    ext x; simp
  rw [hpre, Measure.pi_pi]
  congr 1; ext i
  rw [← Measure.map_apply (hf_meas i) (hs i), hf_pres i]

private lemma integral_tilted_real {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f g : α → ℝ) (hf : Integrable (fun x => Real.exp (f x)) μ) :
    ∫ x, g x ∂(μ.tilted f) = (∫ x, Real.exp (f x) ∂μ)⁻¹ * ∫ x, Real.exp (f x) * g x ∂μ := by
  rw [Measure.tilted, integral_withDensity_eq_integral_toReal_smul₀]
  · have hnn : ∀ x, 0 ≤ Real.exp (f x) / ∫ y, Real.exp (f y) ∂μ :=
      fun _ => div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (Real.exp_pos _).le)
    simp_rw [fun x => ENNReal.toReal_ofReal (hnn x), smul_eq_mul, div_eq_inv_mul,
      mul_comm _ (Real.exp _), mul_assoc]
    rw [← integral_const_mul]
    congr 1; ext x; ring
  · exact (hf.div_const _).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  · exact Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

private lemma integral_pi_uniformSpin_sign_avg' {ι : Type*} [Fintype ι] {n : ℕ} [NeZero n]
    (v : Spin n) (G : (ι → Spin n) → ℝ)
    (hG : Integrable G (Measure.pi (fun _ : ι => uniformSpin n))) :
    ∫ s, G s ∂(Measure.pi (fun _ : ι => uniformSpin n)) =
      ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
        ∫ s, (∑ σ : ι → Bool, G (fun i => setSign v (σ i) (s i)))
          ∂(Measure.pi (fun _ : ι => uniformSpin n)) := by
  let μ₀ := Measure.pi (fun _ : ι => uniformSpin n)
  let flip : (ι → Bool) → (ι → Spin n) → (ι → Spin n) :=
    fun ε s i => if ε i then s i else rotateSpin (reflectAcross v) (s i)
  have hmeas_flip : ∀ ε : ι → Bool, Measurable (flip ε) := fun ε =>
    measurable_pi_iff.mpr fun i => by
      cases hε : ε i
      · simp only [flip, hε, Bool.false_eq_true, ↓reduceIte]
        exact (measurable_rotateSpin _).comp (measurable_pi_apply i)
      · simp only [flip, hε, ↓reduceIte]; exact measurable_pi_apply i
  have hpres : ∀ ε : ι → Bool, MeasurePreserving (flip ε) μ₀ μ₀ := fun ε =>
    ⟨hmeas_flip ε, pi_uniformSpin_map_coord
      (fun i s => if ε i then s else rotateSpin (reflectAcross v) s)
      (fun i => by cases ε i; exact measurable_rotateSpin _; exact measurable_id)
      (fun i => by cases ε i; exact uniformSpin_map_rotateSpin _; exact Measure.map_id)⟩
  have hflip_int : ∀ ε : ι → Bool, ∫ s, G (flip ε s) ∂μ₀ = ∫ s, G s ∂μ₀ := fun ε => by
    rw [← integral_map (hmeas_flip ε).aemeasurable ((hpres ε).map_eq.symm ▸ hG.aestronglyMeasurable),
      (hpres ε).map_eq]
  have hflip_integrable : ∀ ε : ι → Bool, Integrable (fun s => G (flip ε s)) μ₀ := fun ε =>
    (hpres ε).integrable_comp_of_integrable hG
  have hsum_eq : ∀ s : ι → Spin n,
      (∑ ε : ι → Bool, G (flip ε s)) = ∑ σ : ι → Bool, G (fun i => setSign v (σ i) (s i)) := by
    intro s
    let e : (ι → Bool) ≃ (ι → Bool) :=
      { toFun := fun ε i => if ε i then spinSign v (s i) else !spinSign v (s i)
        invFun := fun σ i => (σ i == spinSign v (s i))
        left_inv := fun ε => by ext i; cases h1 : ε i <;> cases h2 : spinSign v (s i) <;> simp [h1, h2]
        right_inv := fun σ => by ext i; cases h1 : σ i <;> cases h2 : spinSign v (s i) <;> simp [h1, h2] }
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun ε _ => ?_
    congr 1; funext i
    change (if (if ε i then spinSign v (s i) else !spinSign v (s i)) then s i else rotateSpin (reflectAcross v) (s i)) =
      setSign v (ε i) (s i)
    cases h1 : ε i <;> cases h2 : spinSign v (s i)
    · simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte]
      have := setSign_spinSign v (s i); rw [h2] at this; exact this.symm
    · simp only [Bool.false_eq_true, Bool.not_true, ↓reduceIte]
      have := setSign_spinSign v (s i); rw [h2] at this
      have hn := setSign_not v true (s i); simp only [Bool.not_true] at hn
      rw [hn, this]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have := setSign_spinSign v (s i); rw [h2] at this
      have hn := setSign_not v false (s i); simp only [Bool.not_false] at hn
      rw [hn, this]
    · simp only [↓reduceIte]
      have := setSign_spinSign v (s i); rw [h2] at this; exact this.symm
  have hcard : (Fintype.card (ι → Bool) : ℝ) = (2 : ℝ) ^ Fintype.card ι := by
    simp [Fintype.card_fun]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
  calc ∫ s, G s ∂μ₀
      = ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ _ε : ι → Bool, ∫ s, G s ∂μ₀ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, inv_mul_cancel_left₀ hpos.ne']
    _ = ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ ε : ι → Bool, ∫ s, G (flip ε s) ∂μ₀ := by
        congr 1; exact Finset.sum_congr rfl fun ε _ => (hflip_int ε).symm
    _ = ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∫ s, (∑ ε : ι → Bool, G (flip ε s)) ∂μ₀ := by
        congr 1; exact (integral_finset_sum _ fun ε _ => hflip_integrable ε).symm
    _ = ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∫ s, (∑ σ : ι → Bool, G (fun i => setSign v (σ i) (s i))) ∂μ₀ := by
        congr 1; exact integral_congr_ae (Filter.Eventually.of_forall hsum_eq)

private lemma edgeEnergy_setSignOn {d n : ℕ} (β : ℝ) (Λ : Finset (Site d)) (v : Spin n)
    (σ : Λ → Bool) (ω : Config d n) :
    edgeEnergy β Λ (setSignOn Λ v σ ω) =
      (∑ e ∈ touchingEdges Λ, embeddedCoupling β (ampField v ω) e *
        edgeSpin (glueSign Λ σ (signField v ω)) e) +
      β * ∑ e ∈ touchingEdges Λ,
        Sym2.lift ⟨fun x y =>
          inner ℝ ((ω x : Vec n) - (spinDot v (ω x)) • (v : Vec n))
                  ((ω y : Vec n) - (spinDot v (ω y)) • (v : Vec n)),
          fun _ _ => real_inner_comm _ _⟩ e := by
  unfold edgeEnergy
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Sym2.lift_mk, embeddedCoupling, edgeSpin_mk, ampField]
    have hpt : ∀ z : Site d,
        setSignOn Λ v σ ω z = setSign v (glueSign Λ σ (signField v ω) z) (ω z) := fun z => by
      by_cases hz : z ∈ Λ
      · simp [setSignOn, glueSign, hz]
      · simp [setSignOn, glueSign, hz, signField, setSign_spinSign]
    rw [hpt x, hpt y, spinDot_setSign_decomp]
    ring

private def unitBasisSpin {n : ℕ} (i : Fin n) (c : ℝ) (hc : |c| = 1) : Spin n :=
  ⟨WithLp.toLp 2 (Pi.single (M := fun _ : Fin n => ℝ) i c), by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    have hsum : (∑ j : Fin n, ‖(WithLp.toLp 2 (Pi.single (M := fun _ : Fin n => ℝ) i c)).ofLp j‖ ^ 2) = 1 := by
      rw [Finset.sum_eq_single i]
      · simp [PiLp.toLp_apply, Pi.single_eq_same, Real.norm_eq_abs, hc]
      · intro j _ hj; simp [PiLp.toLp_apply, Pi.single_eq_of_ne hj]
      · intro h; exact (h (Finset.mem_univ i)).elim
    rw [hsum, Real.sqrt_one]⟩

private lemma isZeroFieldGibbsState_integral_eq {d n : ℕ} [NeZero n] {β : ℝ}
    {η : Measure (Config d n)} (hG : IsZeroFieldGibbsState β η)
    (Λ : Finset (Site d)) (F : Config d n → ℝ) (hF_meas : Measurable F)
    (M : ℝ) (hF_bd : ∀ ω, |F ω| ≤ M) :
    ∫ ω, F ω ∂η = ∫ ω, (∫ ω', F ω' ∂(zeroFieldGibbsKernel β Λ ω)) ∂η := by
  haveI : IsProbabilityMeasure η := hG.1
  have hker_meas : ∀ B : Set (Config d n), MeasurableSet B →
      Measurable (fun ω : Config d n => zeroFieldGibbsKernel β Λ ω B) := by
    intro B hB
    -- `zeroFieldGibbsKernel β Λ ω B = (∫ σ, exp(H(σ,ω)) * 1_B(glue σ ω)) / (∫ σ, exp(H(σ,ω)))`
    have hcont_H : Continuous (fun p : Config d n × (Λ → Spin n) =>
        edgeEnergy β Λ (glue Λ p.2 p.1)) := by
      unfold edgeEnergy
      refine continuous_const.mul (continuous_finset_sum _ fun e _ => ?_)
      induction e using Sym2.ind with
      | _ x y =>
        simp only [Sym2.lift_mk]
        have hcoord : ∀ z : Site d, Continuous (fun p : Config d n × (Λ → Spin n) => glue Λ p.2 p.1 z) := by
          intro z
          by_cases hz : z ∈ Λ
          · simp only [glue, dif_pos hz]
            exact (continuous_apply (⟨z, hz⟩ : Λ)).comp continuous_snd
          · simp only [glue, dif_neg hz]
            exact (continuous_apply z).comp continuous_fst
        exact continuous_spinDot.comp ((hcoord x).prodMk (hcoord y))
    have hmeas_glue : Measurable (fun p : Config d n × (Λ → Spin n) => glue Λ p.2 p.1) :=
      measurable_pi_iff.mpr fun z => by
        by_cases hz : z ∈ Λ
        · simp only [glue, dif_pos hz]
          exact (measurable_pi_apply (⟨z, hz⟩ : Λ)).comp measurable_snd
        · simp only [glue, dif_neg hz]
          exact (measurable_pi_apply z).comp measurable_fst
    have hEq : (fun ω : Config d n => zeroFieldGibbsKernel β Λ ω B) =
        fun ω => (∫⁻ σ, ENNReal.ofReal (Real.exp (edgeEnergy β Λ (glue Λ σ ω))) ∂(refMeasure Λ n))⁻¹ *
          ∫⁻ σ, B.indicator (fun _ => 1) (glue Λ σ ω) *
            ENNReal.ofReal (Real.exp (edgeEnergy β Λ (glue Λ σ ω))) ∂(refMeasure Λ n) := by
      ext ω
      unfold zeroFieldGibbsKernel zeroFieldGibbsInterior Measure.tilted
      rw [Measure.map_apply (continuous_glue Λ ω).measurable hB,
        withDensity_apply _ (hB.preimage (continuous_glue Λ ω).measurable),
        ← lintegral_indicator (hB.preimage (continuous_glue Λ ω).measurable)]
      have hint_exp : Integrable (fun σ => Real.exp (edgeEnergy β Λ (glue Λ σ ω))) (refMeasure Λ n) :=
        (Real.continuous_exp.comp (continuous_edgeEnergy_glue β Λ ω)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hZ_eq : ENNReal.ofReal (∫ σ, Real.exp (edgeEnergy β Λ (glue Λ σ ω)) ∂(refMeasure Λ n)) =
          ∫⁻ σ, ENNReal.ofReal (Real.exp (edgeEnergy β Λ (glue Λ σ ω))) ∂(refMeasure Λ n) :=
        ofReal_integral_eq_lintegral_ofReal hint_exp (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
      have hZ_pos : 0 < ∫ σ, Real.exp (edgeEnergy β Λ (glue Λ σ ω)) ∂(refMeasure Λ n) := by
        haveI : Nonempty (Spin n) := ⟨unitBasisSpin ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ 1 (by norm_num)⟩
        obtain ⟨σ₀, -, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
          (Real.continuous_exp.comp (continuous_edgeEnergy_glue β Λ ω)).continuousOn
        calc 0 < Real.exp (edgeEnergy β Λ (glue Λ σ₀ ω)) := Real.exp_pos _
          _ = ∫ _σ, Real.exp (edgeEnergy β Λ (glue Λ σ₀ ω)) ∂(refMeasure Λ n) := by simp
          _ ≤ _ := integral_mono (integrable_const _) hint_exp (fun σ => hmin (Set.mem_univ σ))
      rw [← hZ_eq, ← lintegral_const_mul']
      · refine lintegral_congr fun σ => ?_
        by_cases hmem : glue Λ σ ω ∈ B
        · simp only [Set.indicator_of_mem, Set.mem_preimage, hmem, one_mul]
          rw [ENNReal.ofReal_div_of_pos hZ_pos, div_eq_mul_inv, mul_comm]
        · simp [Set.indicator_of_notMem, hmem]
      · exact ENNReal.inv_ne_top.mpr (by rw [ENNReal.ofReal_ne_zero_iff]; exact hZ_pos)
    rw [hEq]
    refine Measurable.mul ?_ ?_
    · exact (Measurable.lintegral_prod_right'
        (f := fun p : Config d n × (Λ → Spin n) => ENNReal.ofReal (Real.exp (edgeEnergy β Λ (glue Λ p.2 p.1))))
        (ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp hcont_H).measurable)).inv
    · exact Measurable.lintegral_prod_right'
        (f := fun p : Config d n × (Λ → Spin n) =>
          B.indicator (fun _ => 1) (glue Λ p.2 p.1) *
            ENNReal.ofReal (Real.exp (edgeEnergy β Λ (glue Λ p.2 p.1))))
        (((measurable_const.indicator hB).comp hmeas_glue).mul
          (ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp hcont_H).measurable))
  have hnonneg : ∀ g : Config d n → ℝ≥0∞, Measurable g →
      ∫⁻ ω, g ω ∂η = ∫⁻ ω, (∫⁻ ω', g ω' ∂(zeroFieldGibbsKernel β Λ ω)) ∂η := by
    intro g hg
    have hker_int : ∀ h : Config d n → ℝ≥0∞, Measurable h →
        Measurable (fun ω => ∫⁻ ω', h ω' ∂(zeroFieldGibbsKernel β Λ ω)) := by
      intro h hh
      refine Measurable.ennreal_induction (motive := fun h =>
        Measurable (fun ω => ∫⁻ ω', h ω' ∂(zeroFieldGibbsKernel β Λ ω))) ?_ ?_ ?_ hh
      · intro c s hs; simp_rw [lintegral_indicator_const hs]; exact (hker_meas s hs).const_mul c
      · intro a b _ ha hb hma hmb; simp_rw [Pi.add_apply, lintegral_add_left ha]; exact hma.add hmb
      · intro a ha hm hma; simp_rw [lintegral_iSup ha hm]; exact Measurable.iSup hma
    refine Measurable.ennreal_induction (motive := fun g =>
      ∫⁻ ω, g ω ∂η = ∫⁻ ω, (∫⁻ ω', g ω' ∂(zeroFieldGibbsKernel β Λ ω)) ∂η) ?_ ?_ ?_ hg
    · intro c s hs
      simp_rw [lintegral_indicator_const hs]
      rw [hG.2 Λ s hs, lintegral_const_mul _ (hker_meas s hs)]
    · intro f₁ f₂ _ hf₁ hf₂ h1 h2
      simp_rw [Pi.add_apply, lintegral_add_left hf₁]
      rw [h1, h2, ← lintegral_add_left (hker_int f₁ hf₁)]
    · intro fn hfn hmono ih
      have hmono' : Monotone (fun k ω => ∫⁻ ω', fn k ω' ∂(zeroFieldGibbsKernel β Λ ω)) :=
        fun k₁ k₂ hk ω => lintegral_mono (hmono hk)
      simp_rw [lintegral_iSup hfn hmono]
      rw [lintegral_iSup (fun k => hker_int (fn k) (hfn k)) hmono']
      congr 1; ext k; exact ih k
  have hM : 0 ≤ M := le_trans (abs_nonneg (F (fun _ => ⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ 1, by simp⟩))) (hF_bd _)
  let g : Config d n → ℝ := fun ω => F ω + M
  have hg_nn : ∀ ω, 0 ≤ g ω := fun ω => by have := neg_le_of_abs_le (hF_bd ω); dsimp [g]; linarith
  have hg_le : ∀ ω, g ω ≤ 2 * M := fun ω => by have := le_trans (le_abs_self (F ω)) (hF_bd ω); dsimp [g]; linarith
  have hg_meas : Measurable g := hF_meas.add measurable_const
  have h1 := hnonneg (fun ω => ENNReal.ofReal (g ω)) (ENNReal.measurable_ofReal.comp hg_meas)
  have h1_lhs : (∫⁻ ω, ENNReal.ofReal (g ω) ∂η).toReal = ∫ ω, g ω ∂η :=
    (integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hg_nn)
      hg_meas.aestronglyMeasurable).symm
  have hker_g : ∀ ω, ∫⁻ ω', ENNReal.ofReal (g ω') ∂(zeroFieldGibbsKernel β Λ ω) =
      ENNReal.ofReal (∫ ω', g ω' ∂(zeroFieldGibbsKernel β Λ ω)) := fun ω => by
    rw [ofReal_integral_eq_lintegral_ofReal _ (Filter.Eventually.of_forall hg_nn)]
    exact Integrable.of_bound hg_meas.aestronglyMeasurable (2 * M)
      (Filter.Eventually.of_forall fun ω' => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn ω')]; exact hg_le ω')
  simp_rw [hker_g] at h1
  have hmeas_g_ker : Measurable (fun ω => ∫ ω', g ω' ∂(zeroFieldGibbsKernel β Λ ω)) := by
    have hEq' : (fun ω => ∫ ω', g ω' ∂(zeroFieldGibbsKernel β Λ ω)) =
        fun ω => (∫⁻ ω', ENNReal.ofReal (g ω') ∂(zeroFieldGibbsKernel β Λ ω)).toReal := by
      ext ω; rw [hker_g ω, ENNReal.toReal_ofReal (integral_nonneg hg_nn)]
    rw [hEq']
    refine ENNReal.measurable_toReal.comp ?_
    refine Measurable.ennreal_induction (motive := fun h =>
      Measurable (fun ω => ∫⁻ ω', h ω' ∂(zeroFieldGibbsKernel β Λ ω))) ?_ ?_ ?_
      (ENNReal.measurable_ofReal.comp hg_meas)
    · intro c s hs; simp_rw [lintegral_indicator_const hs]; exact (hker_meas s hs).const_mul c
    · intro a b _ ha hb hma hmb; simp_rw [Pi.add_apply, lintegral_add_left ha]; exact hma.add hmb
    · intro a ha hm hma; simp_rw [lintegral_iSup ha hm]; exact Measurable.iSup hma
  have hint_g_ker : Integrable (fun ω => ∫ ω', g ω' ∂(zeroFieldGibbsKernel β Λ ω)) η := by
    refine Integrable.of_bound hmeas_g_ker.aestronglyMeasurable (2 * M)
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg hg_nn)]
    calc ∫ ω', g ω' ∂(zeroFieldGibbsKernel β Λ ω) ≤ ∫ _, 2 * M ∂(zeroFieldGibbsKernel β Λ ω) :=
          integral_mono (Integrable.of_bound hg_meas.aestronglyMeasurable (2 * M)
            (Filter.Eventually.of_forall fun ω' => by
              rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn ω')]; exact hg_le ω'))
            (integrable_const _) hg_le
      _ = 2 * M := by simp
  have h1_rhs : (∫⁻ ω, ENNReal.ofReal (∫ ω', g ω' ∂(zeroFieldGibbsKernel β Λ ω)) ∂η).toReal =
      ∫ ω, (∫ ω', g ω' ∂(zeroFieldGibbsKernel β Λ ω)) ∂η := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_g_ker
      (Filter.Eventually.of_forall fun ω => integral_nonneg hg_nn)]
    rw [ENNReal.toReal_ofReal (integral_nonneg fun ω => integral_nonneg hg_nn)]
  have hg_eq : ∫ ω, g ω ∂η = ∫ ω, (∫ ω', g ω' ∂(zeroFieldGibbsKernel β Λ ω)) ∂η := by
    rw [← h1_lhs, h1, h1_rhs]
  have hF_int : Integrable F η :=
    Integrable.of_bound hF_meas.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hF_bd ω)
  have hF_int_ker : ∀ ω, Integrable F (zeroFieldGibbsKernel β Λ ω) := fun ω =>
    Integrable.of_bound hF_meas.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun ω' => by simpa [Real.norm_eq_abs] using hF_bd ω')
  have hshift1 : ∫ ω, g ω ∂η = (∫ ω, F ω ∂η) + M := by
    simpa [g] using integral_add hF_int (integrable_const M)
  have hshift2 : ∀ ω, ∫ ω', g ω' ∂(zeroFieldGibbsKernel β Λ ω) =
      (∫ ω', F ω' ∂(zeroFieldGibbsKernel β Λ ω)) + M := fun ω => by
    simpa [g] using integral_add (hF_int_ker ω) (integrable_const M)
  simp_rw [hshift2] at hg_eq
  rw [hshift1, integral_add (by
    have : (fun ω => ∫ ω', F ω' ∂(zeroFieldGibbsKernel β Λ ω)) =
        fun ω => (∫ ω', g ω' ∂(zeroFieldGibbsKernel β Λ ω)) - M := by
      ext ω; linarith [hshift2 ω]
    rw [this]; exact hint_g_ker.sub (integrable_const M)) (integrable_const M)] at hg_eq
  simp only [integral_const, probReal_univ, one_smul] at hg_eq
  linarith

set_option maxHeartbeats 1200000 in
private lemma zeroFieldGibbs_sign_average {d n : ℕ} [NeZero n] (β : ℝ)
    (η : Measure (Config d n)) (hG : IsZeroFieldGibbsState β η)
    (v : Spin n) (Λ : Finset (Site d)) (F : Config d n → ℝ) (hF_meas : Measurable F)
    (M : ℝ) (hF_bd : ∀ ω, |F ω| ≤ M) :
    ∫ ω, F ω ∂η =
      ∫ ω, (∫ σ, F (setSignOn Λ v (fun x : Λ => σ x.1) ω)
        ∂(signGibbsKernel β (ampField v ω) Λ (signField v ω))) ∂η := by
  let avg : Config d n → ℝ := fun ω =>
    ∫ σ, F (setSignOn Λ v (fun x : Λ => σ x.1) ω)
      ∂(signGibbsKernel β (ampField v ω) Λ (signField v ω))
  have havg_bd : ∀ ω, |avg ω| ≤ M := fun ω => by
    dsimp only [avg]
    rw [integral_signGibbsKernel_eq_isingExpect]
    exact abs_isingExpect_le _ _ _ _ M (fun σ => hF_bd _)
  have havg_meas : Measurable avg := by
    have hEq : avg = fun ω =>
        isingExpect (internalEdgesSub Λ) (JΛ β (ampField v ω) Λ)
          (boundaryField β (ampField v ω) Λ (signField v ω))
          (fun σ => F (setSignOn Λ v σ ω)) := by
      ext ω
      dsimp only [avg]
      rw [integral_signGibbsKernel_eq_isingExpect]
      congr 1; ext σ; congr 1; ext x
      by_cases hx : x ∈ Λ <;> simp [setSignOn, glueSign, hx]
    rw [hEq]
    unfold isingExpect isingZ isingWeight
    have hmeas_amp : ∀ x : Site d, Measurable (fun ω : Config d n => ampField v ω x) := fun x =>
      continuous_abs.measurable.comp
        ((continuous_spinDot.comp (continuous_const.prodMk (continuous_apply x))).measurable)
    have hmeas_sgn : ∀ x : Site d, Measurable (fun ω : Config d n => isingSpin (signField v ω x)) := by
      intro x
      have h1 : (fun ω : Config d n => isingSpin (signField v ω x)) =
          fun ω => if 0 ≤ spinDot v (ω x) then (1 : ℝ) else -1 := by
        ext ω; simp [signField, spinSign, isingSpin]
      rw [h1]
      exact Measurable.ite
        (measurableSet_Ici.preimage
          (continuous_spinDot.comp (continuous_const.prodMk (continuous_apply x))).measurable)
        measurable_const measurable_const
    have hmeas_H : ∀ σ : Λ → Bool, Measurable (fun ω : Config d n =>
        isingEnergy (internalEdgesSub Λ) (JΛ β (ampField v ω) Λ)
          (boundaryField β (ampField v ω) Λ (signField v ω)) σ) := by
      intro σ
      unfold isingEnergy
      refine Measurable.add (Finset.measurable_sum _ fun e _ => Measurable.mul ?_ measurable_const)
        (Finset.measurable_sum _ fun x _ => Measurable.mul ?_ measurable_const)
      · induction e using Sym2.ind with
        | _ a b =>
          simp only [JΛ, Sym2.map_mk, embeddedCoupling, Sym2.lift_mk]
          exact (measurable_const.mul (hmeas_amp a.1)).mul (hmeas_amp b.1)
      · unfold boundaryField
        exact Finset.measurable_sum _ fun y _ =>
          ((measurable_const.mul (hmeas_amp x.1)).mul (hmeas_amp y)).mul (hmeas_sgn y)
    refine Measurable.div
      (Finset.measurable_sum _ fun σ _ =>
        (Real.continuous_exp.measurable.comp (hmeas_H σ)).mul
          (hF_meas.comp (measurable_setSignOn Λ v σ)))
      (Finset.measurable_sum _ fun σ _ => Real.continuous_exp.measurable.comp (hmeas_H σ))
  rw [isZeroFieldGibbsState_integral_eq hG Λ F hF_meas M hF_bd,
    isZeroFieldGibbsState_integral_eq hG Λ avg havg_meas M havg_bd]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  -- Pointwise equality on `zeroFieldGibbsKernel β Λ ω`
  unfold zeroFieldGibbsKernel zeroFieldGibbsInterior
  have hcont_exp : Continuous (fun σ : Λ → Spin n => Real.exp (edgeEnergy β Λ (glue Λ σ ω))) :=
    Real.continuous_exp.comp (continuous_edgeEnergy_glue β Λ ω)
  have hint_exp : Integrable (fun σ : Λ → Spin n => Real.exp (edgeEnergy β Λ (glue Λ σ ω)))
      (refMeasure Λ n) :=
    hcont_exp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hF_aesm : AEStronglyMeasurable F
      (((refMeasure Λ n).tilted (fun σ => edgeEnergy β Λ (glue Λ σ ω))).map (fun σ => glue Λ σ ω)) :=
    hF_meas.aestronglyMeasurable
  have havg_aesm : AEStronglyMeasurable avg
      (((refMeasure Λ n).tilted (fun σ => edgeEnergy β Λ (glue Λ σ ω))).map (fun σ => glue Λ σ ω)) :=
    havg_meas.aestronglyMeasurable
  dsimp only
  rw [integral_map (continuous_glue Λ ω).measurable.aemeasurable hF_aesm,
    integral_map (continuous_glue Λ ω).measurable.aemeasurable havg_aesm,
    integral_tilted_real _ _ _ hint_exp, integral_tilted_real _ _ _ hint_exp]
  congr 1
  haveI : Nonempty (Spin n) := ⟨v⟩
  have hbd_exp : ∃ C : ℝ, ∀ σ : Λ → Spin n, ‖Real.exp (edgeEnergy β Λ (glue Λ σ ω))‖ ≤ C := by
    obtain ⟨σ₀, -, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont_exp.continuousOn
    exact ⟨Real.exp (edgeEnergy β Λ (glue Λ σ₀ ω)), fun σ => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hmax (Set.mem_univ σ)⟩
  rcases hbd_exp with ⟨C, hC⟩
  have hM : 0 ≤ M := le_trans (abs_nonneg (F ω)) (hF_bd ω)
  have hint1 : Integrable (fun σ : Λ → Spin n =>
      Real.exp (edgeEnergy β Λ (glue Λ σ ω)) * F (glue Λ σ ω)) (refMeasure Λ n) :=
    Integrable.of_bound (hcont_exp.measurable.mul (hF_meas.comp (continuous_glue Λ ω).measurable)).aestronglyMeasurable
      (C * M) (Filter.Eventually.of_forall fun σ => by
        rw [norm_mul, Real.norm_eq_abs (F _)]
        exact mul_le_mul (hC σ) (hF_bd _) (abs_nonneg _) (le_trans (norm_nonneg _) (hC σ)))
  have hint2 : Integrable (fun σ : Λ → Spin n =>
      Real.exp (edgeEnergy β Λ (glue Λ σ ω)) * avg (glue Λ σ ω)) (refMeasure Λ n) :=
    Integrable.of_bound (hcont_exp.measurable.mul (havg_meas.comp (continuous_glue Λ ω).measurable)).aestronglyMeasurable
      (C * M) (Filter.Eventually.of_forall fun σ => by
        rw [norm_mul, Real.norm_eq_abs (avg _)]
        exact mul_le_mul (hC σ) (havg_bd _) (abs_nonneg _) (le_trans (norm_nonneg _) (hC σ)))
  unfold refMeasure at hint1 hint2 ⊢
  rw [integral_pi_uniformSpin_sign_avg' v _ hint1, integral_pi_uniformSpin_sign_avg' v _ hint2]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  let η₀ : Config d n := glue Λ s ω
  have hglue_set : ∀ σ : Λ → Bool,
      glue Λ (fun i => setSign v (σ i) (s i)) ω = setSignOn Λ v σ η₀ := fun σ => by
    ext x; by_cases hx : x ∈ Λ <;> simp [glue, setSignOn, η₀, hx]
  simp_rw [hglue_set]
  let C_tr : ℝ := β * ∑ e ∈ touchingEdges Λ,
    Sym2.lift ⟨fun x y =>
      inner ℝ ((η₀ x : Vec n) - (spinDot v (η₀ x)) • (v : Vec n))
              ((η₀ y : Vec n) - (spinDot v (η₀ y)) • (v : Vec n)),
      fun _ _ => real_inner_comm _ _⟩ e
  let E := internalEdgesSub Λ
  let J := JΛ β (ampField v η₀) Λ
  let h := boundaryField β (ampField v η₀) Λ (signField v η₀)
  have hwt : ∀ σ : Λ → Bool,
      Real.exp (edgeEnergy β Λ (setSignOn Λ v σ η₀)) = Real.exp C_tr * isingWeight E J h σ := by
    intro σ
    rw [edgeEnergy_setSignOn, sum_touchingEdges_eq_isingEnergy, Real.exp_add, mul_comm]
    rfl
  have havg_eq : ∀ σ : Λ → Bool,
      avg (setSignOn Λ v σ η₀) = isingExpect E J h (fun σ' => F (setSignOn Λ v σ' η₀)) := by
    intro σ
    dsimp only [avg]
    rw [integral_signGibbsKernel_eq_isingExpect]
    have hamp : ampField v (setSignOn Λ v σ η₀) = ampField v η₀ := by
      ext x; by_cases hx : x ∈ Λ
      · simp [ampField, setSignOn, hx, abs_spinDot_setSign]
      · simp [ampField, setSignOn, hx]
    have hbf : boundaryField β (ampField v η₀) Λ (signField v (setSignOn Λ v σ η₀)) = h := by
      ext x; refine Finset.sum_congr rfl fun y hy => ?_
      have hy_out : y ∉ Λ := (Finset.mem_filter.mp hy).2
      simp [signField, setSignOn, hy_out]
    have hset : ∀ σ' : Λ → Bool,
        setSignOn Λ v (fun x : Λ => glueSign Λ σ' (signField v (setSignOn Λ v σ η₀)) x.1)
          (setSignOn Λ v σ η₀) = setSignOn Λ v σ' η₀ := by
      intro σ'; ext x
      by_cases hx : x ∈ Λ
      · simp [setSignOn, glueSign, hx, setSign_setSign]
      · simp [setSignOn, hx]
    simp_rw [hamp, hbf, hset]; rfl
  simp_rw [hwt, havg_eq]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  unfold isingExpect
  have hZ_eq : ∀ (inst : Fintype (Λ → Bool)),
      (@Finset.univ (Λ → Bool) inst).sum (fun σ => isingWeight E J h σ) = isingZ E J h :=
    fun _ => Finset.sum_congr (by ext x; simp) fun _ _ => rfl
  rw [hZ_eq, mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ (isingZ_pos E J h).ne', Finset.mul_sum]
  refine Finset.sum_congr (by ext x; simp) fun σ _ => by ring

/-! #### Hyperplane Measure Zero on `S^{n-1}` (`n = 2 ∨ n = 3`) and Almost-Everywhere Positive Amplitudes -/

private def rot01 {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) : Vec n ≃ₗᵢ[ℝ] Vec n where
  toLinearEquiv :=
    { toFun := fun x => WithLp.toLp 2 (fun i : Fin n =>
        if i.1 = 0 then Real.cos θ * x ⟨0, by omega⟩ - Real.sin θ * x ⟨1, by omega⟩
        else if i.1 = 1 then Real.sin θ * x ⟨0, by omega⟩ + Real.cos θ * x ⟨1, by omega⟩
        else x i)
      invFun := fun x => WithLp.toLp 2 (fun i : Fin n =>
        if i.1 = 0 then Real.cos θ * x ⟨0, by omega⟩ + Real.sin θ * x ⟨1, by omega⟩
        else if i.1 = 1 then -Real.sin θ * x ⟨0, by omega⟩ + Real.cos θ * x ⟨1, by omega⟩
        else x i)
      map_add' := fun x y => by
        ext i; simp only [PiLp.toLp_apply, PiLp.add_apply]
        split_ifs <;> ring
      map_smul' := fun c x => by
        ext i; simp only [PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring
      left_inv := fun x => by
        ext i; simp only [PiLp.toLp_apply]
        have hc := Real.cos_sq_add_sin_sq θ
        by_cases h0 : i.1 = 0
        · have hi : i = ⟨0, by omega⟩ := Fin.ext h0
          rw [hi]; simp; linear_combination x.ofLp ⟨0, by omega⟩ * hc
        · by_cases h1 : i.1 = 1
          · have hi : i = ⟨1, by omega⟩ := Fin.ext h1
            rw [hi]; simp; linear_combination x.ofLp ⟨1, by omega⟩ * hc
          · simp [h0, h1]
      right_inv := fun x => by
        ext i; simp only [PiLp.toLp_apply]
        have hc := Real.cos_sq_add_sin_sq θ
        by_cases h0 : i.1 = 0
        · have hi : i = ⟨0, by omega⟩ := Fin.ext h0
          rw [hi]; simp; linear_combination x.ofLp ⟨0, by omega⟩ * hc
        · by_cases h1 : i.1 = 1
          · have hi : i = ⟨1, by omega⟩ := Fin.ext h1
            rw [hi]; simp; linear_combination x.ofLp ⟨1, by omega⟩ * hc
          · simp [h0, h1] }
  norm_map' := fun x => by
    let y : Vec n := WithLp.toLp 2 (fun i : Fin n =>
      if i.1 = 0 then Real.cos θ * x ⟨0, by omega⟩ - Real.sin θ * x ⟨1, by omega⟩
      else if i.1 = 1 then Real.sin θ * x ⟨0, by omega⟩ + Real.cos θ * x ⟨1, by omega⟩
      else x i)
    change ‖y‖ = ‖x‖
    have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      let i0 : Fin n := ⟨0, by omega⟩
      let i1 : Fin n := ⟨1, by omega⟩
      have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
      have hsplit : ∀ f : Fin n → ℝ, ∑ i : Fin n, f i =
          f i0 + f i1 + ∑ i ∈ (Finset.univ.erase i0).erase i1, f i := fun f => by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩)]
        ring
      rw [hsplit, hsplit]
      have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i1, ‖y.ofLp i‖ ^ 2 =
          ∑ i ∈ (Finset.univ.erase i0).erase i1, ‖x.ofLp i‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
        have hi0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        have hv0 : i.1 ≠ 0 := fun h => hi0 (Fin.ext h)
        have hv1 : i.1 ≠ 1 := fun h => hi1 (Fin.ext h)
        simp [y, hv0, hv1]
      rw [hrest]
      simp only [y, PiLp.toLp_apply, i0, i1, Real.norm_eq_abs, sq_abs, ↓reduceIte, one_ne_zero]
      have hc := Real.cos_sq_add_sin_sq θ
      nlinarith
    nlinarith [norm_nonneg y, norm_nonneg x]

private lemma exists_isometry_spin_eq {n : ℕ} (u v : Spin n) :
    ∃ R : Vec n ≃ₗᵢ[ℝ] Vec n, rotateSpin R u = v := by
  by_cases huv : u = v
  · subst huv
    exact ⟨LinearIsometryEquiv.refl ℝ (Vec n), by apply Subtype.ext; rfl⟩
  · have hne : (u : Vec n) - (v : Vec n) ≠ 0 := sub_ne_zero.mpr (fun h => huv (Subtype.ext h))
    have hnorm_pos : 0 < ‖(u : Vec n) - (v : Vec n)‖ := norm_pos_iff.mpr hne
    let w : Spin n := ⟨‖(u : Vec n) - (v : Vec n)‖⁻¹ • ((u : Vec n) - (v : Vec n)), by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne']⟩
    refine ⟨reflectAcross w, ?_⟩
    apply Subtype.ext
    change (u : Vec n) - (2 * inner ℝ (w : Vec n) (u : Vec n)) • (w : Vec n) = (v : Vec n)
    have hu1 : inner ℝ (u : Vec n) (u : Vec n) = 1 := by
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp u.2, one_pow]
    have hv1 : inner ℝ (v : Vec n) (v : Vec n) = 1 := by
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp v.2, one_pow]
    have hsq : ‖(u : Vec n) - (v : Vec n)‖ ^ 2 = 2 * (1 - inner ℝ (v : Vec n) (u : Vec n)) := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        hu1, hv1, real_inner_comm (u : Vec n) (v : Vec n)]
      ring
    have hcoeff : 2 * inner ℝ (w : Vec n) (u : Vec n) * ‖(u : Vec n) - (v : Vec n)‖⁻¹ = 1 := by
      dsimp only [w]
      rw [real_inner_smul_left, inner_sub_left, hu1]
      have hne2 : ‖(u : Vec n) - (v : Vec n)‖ ^ 2 ≠ 0 := pow_ne_zero 2 hnorm_pos.ne'
      calc 2 * (‖(u : Vec n) - (v : Vec n)‖⁻¹ * (1 - inner ℝ (v : Vec n) (u : Vec n))) *
            ‖(u : Vec n) - (v : Vec n)‖⁻¹
          = (2 * (1 - inner ℝ (v : Vec n) (u : Vec n))) / ‖(u : Vec n) - (v : Vec n)‖ ^ 2 := by
            field_simp [hnorm_pos.ne']
        _ = 1 := by rw [← hsq, div_self hne2]
    dsimp only [w]
    rw [smul_smul, hcoeff, one_smul, sub_sub_cancel]

private lemma uniformSpin_singleton_zero {n : ℕ} [NeZero n] (hn : 2 ≤ n) (p : Spin n) :
    uniformSpin n {p} = 0 := by
  let e0 : Spin n := unitBasisSpin ⟨0, by omega⟩ 1 (by norm_num)
  have hsame : ∀ q : Spin n, uniformSpin n {q} = uniformSpin n {e0} := by
    intro q
    rcases exists_isometry_spin_eq q e0 with ⟨R, hR⟩
    calc uniformSpin n {q}
        = uniformSpin n ((rotateSpin R) ⁻¹' {e0}) := by
          apply congrArg (uniformSpin n)
          ext s
          simp only [Set.mem_preimage, Set.mem_singleton_iff]
          constructor
          · rintro rfl; exact hR
          · intro h
            have h1 : R s.1 = R q.1 := congrArg Subtype.val (h.trans hR.symm)
            exact Subtype.ext (R.injective h1)
      _ = ((uniformSpin n).map (rotateSpin R)) {e0} :=
          (Measure.map_apply (measurable_rotateSpin R) (measurableSet_singleton _)).symm
      _ = uniformSpin n {e0} := by rw [uniformSpin_map_rotateSpin R]
  rw [hsame p]
  let pts : ℕ → Spin n := fun k => rotateSpin (rot01 hn (1 / (k + 2 : ℝ))) e0
  have hinj : Function.Injective pts := by
    intro j k hjk
    have h0 := congrArg (fun s : Spin n => (s : Vec n) ⟨0, by omega⟩) hjk
    have h1 : Real.cos (1 / (j + 2 : ℝ)) = Real.cos (1 / (k + 2 : ℝ)) := by
      have h01 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by intro h; have := congrArg Fin.val h; simp at this
      have h0' : Real.cos (1 / (j + 2 : ℝ)) * (e0 : Vec n) ⟨0, by omega⟩ - Real.sin (1 / (j + 2 : ℝ)) * (e0 : Vec n) ⟨1, by omega⟩ =
        Real.cos (1 / (k + 2 : ℝ)) * (e0 : Vec n) ⟨0, by omega⟩ - Real.sin (1 / (k + 2 : ℝ)) * (e0 : Vec n) ⟨1, by omega⟩ := by
        simpa [pts, rotateSpin, rot01, PiLp.toLp_apply] using h0
      have he00 : (e0 : Vec n) ⟨0, by omega⟩ = 1 := by simp [e0, unitBasisSpin, PiLp.toLp_apply, Pi.single_eq_same]
      have he01 : (e0 : Vec n) ⟨1, by omega⟩ = 0 := by simp [e0, unitBasisSpin, PiLp.toLp_apply, Pi.single_eq_of_ne h01]
      rw [he00, he01] at h0'; linarith
    have hj_mem : (1 / (j + 2 : ℝ)) ∈ Set.Icc (0 : ℝ) Real.pi := by
      constructor
      · positivity
      · have hpi : (1 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
        have hle : (1 : ℝ) / (j + 2 : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        linarith
    have hk_mem : (1 / (k + 2 : ℝ)) ∈ Set.Icc (0 : ℝ) Real.pi := by
      constructor
      · positivity
      · have hpi : (1 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
        have hle : (1 : ℝ) / (k + 2 : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        linarith
    have heq := Real.injOn_cos hj_mem hk_mem h1
    have hcast : (j : ℝ) = (k : ℝ) := by
      have hpos1 : (0 : ℝ) < j + 2 := by positivity
      have hpos2 : (0 : ℝ) < k + 2 := by positivity
      field_simp [hpos1.ne', hpos2.ne'] at heq
      linarith
    exact Nat.cast_injective hcast
  have hdisj : Pairwise (Function.onFun Disjoint fun k : ℕ => ({pts k} : Set (Spin n))) := by
    intro j k hjk
    simp [Function.onFun, Set.disjoint_singleton, hinj.ne hjk]
  have hsum_le : (∑' k : ℕ, uniformSpin n {e0}) ≤ 1 := by
    calc (∑' k : ℕ, uniformSpin n {e0})
        = ∑' k : ℕ, uniformSpin n {pts k} := by congr 1; ext k; exact (hsame (pts k)).symm
      _ = uniformSpin n (⋃ k : ℕ, {pts k}) := (measure_iUnion hdisj (fun _ => measurableSet_singleton _)).symm
      _ ≤ uniformSpin n Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  by_contra hne0
  have htop : (∑' _ : ℕ, uniformSpin n {e0}) = ∞ := ENNReal.tsum_const_eq_top_of_ne_zero hne0
  rw [htop] at hsum_le
  exact absurd hsum_le (by simp)

private lemma uniformSpin_hyperplane_zero {n : ℕ} [NeZero n] (hn : n = 2 ∨ n = 3) (u : Spin n) :
    uniformSpin n {s : Spin n | spinDot u s = 0} = 0 := by
  have hn2 : 2 ≤ n := by omega
  let e0 : Spin n := unitBasisSpin ⟨0, by omega⟩ 1 (by norm_num)
  rcases exists_isometry_spin_eq u e0 with ⟨Ru, hRu⟩
  have hred : uniformSpin n {s : Spin n | spinDot u s = 0} =
      uniformSpin n {s : Spin n | (s : Vec n) ⟨0, by omega⟩ = 0} := by
    have hcoord0 : Continuous (fun s : Spin n => (s : Vec n) ⟨0, by omega⟩) :=
      (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) ⟨0, by omega⟩).comp continuous_subtype_val
    have hms : MeasurableSet {s : Spin n | (s : Vec n) ⟨0, by omega⟩ = 0} :=
      (measurableSet_singleton (0 : ℝ)).preimage hcoord0.measurable
    calc uniformSpin n {s : Spin n | spinDot u s = 0}
        = uniformSpin n ((rotateSpin Ru) ⁻¹' {s : Spin n | (s : Vec n) ⟨0, by omega⟩ = 0}) := by
          congr 1; ext s
          simp only [Set.mem_setOf_eq, Set.mem_preimage]
          have hdot : (rotateSpin Ru s : Vec n) ⟨0, by omega⟩ = spinDot u s := by
            have h1 : spinDot e0 (rotateSpin Ru s) = (rotateSpin Ru s : Vec n) ⟨0, by omega⟩ := by
              unfold spinDot e0 unitBasisSpin
              rw [PiLp.inner_apply, Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)]
              · simp [PiLp.toLp_apply, Pi.single_eq_same]
              · intro j _ hj
                simp only [PiLp.toLp_apply, RCLike.inner_apply, conj_trivial]
                rw [Pi.single_eq_of_ne hj, mul_zero]
              · intro h; exact (h (Finset.mem_univ _)).elim
            rw [← h1, ← hRu]
            exact Ru.inner_map_map u.1 s.1
          rw [hdot]
      _ = ((uniformSpin n).map (rotateSpin Ru)) {s : Spin n | (s : Vec n) ⟨0, by omega⟩ = 0} :=
          (Measure.map_apply (measurable_rotateSpin Ru) hms).symm
      _ = uniformSpin n {s : Spin n | (s : Vec n) ⟨0, by omega⟩ = 0} := by
          rw [uniformSpin_map_rotateSpin Ru]
  rw [hred]
  let Z : Set (Spin n) := {s : Spin n | (s : Vec n) ⟨0, by omega⟩ = 0 ∧ (s : Vec n) ⟨1, by omega⟩ = 0}
  have hZ_zero : uniformSpin n Z = 0 := by
    rcases hn with rfl | rfl
    · have hZ_empty : Z = ∅ := by
        ext s; simp only [Z, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h0, h1⟩
        have h0' : (s : Vec 2) 0 = 0 := h0
        have h1' : (s : Vec 2) 1 = 0 := h1
        have hsq : ‖(s : Vec 2)‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp s.2, one_pow]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
        simp [h0', h1'] at hsq
      rw [hZ_empty, measure_empty]
    · let ppos : Spin 3 := unitBasisSpin (2 : Fin 3) 1 (by norm_num)
      let pneg : Spin 3 := unitBasisSpin (2 : Fin 3) (-1) (by norm_num)
      have hZ_sub : Z ⊆ ({ppos} ∪ {pneg} : Set (Spin 3)) := by
        intro s ⟨h0, h1⟩
        have h0' : (s : Vec 3) 0 = 0 := h0
        have h1' : (s : Vec 3) 1 = 0 := h1
        have hsq : ‖(s : Vec 3)‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp s.2, one_pow]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hsq
        simp only [h0', h1', norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add,
          Real.norm_eq_abs, sq_abs] at hsq
        have h2 : (s : Vec 3) 2 = 1 ∨ (s : Vec 3) 2 = -1 := sq_eq_one_iff.mp hsq
        rcases h2 with h2 | h2
        · left; apply Subtype.ext; ext i
          fin_cases i <;> simp [ppos, unitBasisSpin, PiLp.toLp_apply, Pi.single_apply, h0', h1', h2]
        · right; apply Subtype.ext; ext i
          fin_cases i <;> simp [pneg, unitBasisSpin, PiLp.toLp_apply, Pi.single_apply, h0', h1', h2]
      refine le_antisymm ?_ (bot_le : 0 ≤ uniformSpin 3 Z)
      calc uniformSpin 3 Z ≤ uniformSpin 3 ({ppos} ∪ {pneg}) := measure_mono hZ_sub
        _ ≤ uniformSpin 3 {ppos} + uniformSpin 3 {pneg} := measure_union_le _ _
        _ = 0 := by rw [uniformSpin_singleton_zero (by omega), uniformSpin_singleton_zero (by omega), add_zero]
  let θ : ℕ → ℝ := fun k => 1 / (k + 2 : ℝ)
  let Sk : ℕ → Set (Spin n) := fun k =>
    {s : Spin n | Real.cos (θ k) * (s : Vec n) ⟨0, by omega⟩ -
                  Real.sin (θ k) * (s : Vec n) ⟨1, by omega⟩ = 0}
  have hcoord0 : Continuous (fun s : Spin n => (s : Vec n) ⟨0, by omega⟩) :=
    (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) ⟨0, by omega⟩).comp continuous_subtype_val
  have hcoord1 : Continuous (fun s : Spin n => (s : Vec n) ⟨1, by omega⟩) :=
    (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) ⟨1, by omega⟩).comp continuous_subtype_val
  have hSk_meas : ∀ k, MeasurableSet (Sk k) := fun k =>
    (measurableSet_singleton (0 : ℝ)).preimage
      (((continuous_const.mul hcoord0).sub (continuous_const.mul hcoord1)).measurable)
  have hZ_meas : MeasurableSet Z :=
    ((measurableSet_singleton (0 : ℝ)).preimage hcoord0.measurable).inter
    ((measurableSet_singleton (0 : ℝ)).preimage hcoord1.measurable)
  have hSk_eq : ∀ k, uniformSpin n (Sk k) = uniformSpin n {s : Spin n | (s : Vec n) ⟨0, by omega⟩ = 0} := by
    intro k
    have hms0 : MeasurableSet {s : Spin n | (s : Vec n) ⟨0, by omega⟩ = 0} :=
      (measurableSet_singleton (0 : ℝ)).preimage hcoord0.measurable
    calc uniformSpin n (Sk k)
        = uniformSpin n ((rotateSpin (rot01 hn2 (θ k))) ⁻¹' {s : Spin n | (s : Vec n) ⟨0, by omega⟩ = 0}) := by
          apply congrArg (uniformSpin n)
          ext s
          simp [Sk, rotateSpin, rot01, PiLp.toLp_apply]
      _ = ((uniformSpin n).map (rotateSpin (rot01 hn2 (θ k)))) {s : Spin n | (s : Vec n) ⟨0, by omega⟩ = 0} :=
          (Measure.map_apply (measurable_rotateSpin _) hms0).symm
      _ = uniformSpin n {s : Spin n | (s : Vec n) ⟨0, by omega⟩ = 0} := by
          rw [uniformSpin_map_rotateSpin (rot01 hn2 (θ k))]
  have hSk_diff_eq : ∀ k, uniformSpin n (Sk k \ Z) =
      uniformSpin n {s : Spin n | (s : Vec n) ⟨0, by omega⟩ = 0} := fun k => by
    rw [measure_diff_null hZ_zero, hSk_eq k]
  have hdisj : Pairwise (Function.onFun Disjoint fun k : ℕ => Sk k \ Z) := by
    intro j k hjk
    rw [Function.onFun, Set.disjoint_left]
    rintro s ⟨hj, hnotZ⟩ ⟨hk, _⟩
    apply hnotZ
    have hdet : Real.sin (θ k - θ j) ≠ 0 := by
      have hne : θ k ≠ θ j := by
        intro hEq
        have hpos1 : (0 : ℝ) < k + 2 := by positivity
        have hpos2 : (0 : ℝ) < j + 2 := by positivity
        dsimp [θ] at hEq
        field_simp [hpos1.ne', hpos2.ne'] at hEq
        exact hjk (Nat.cast_injective (show (j : ℝ) = (k : ℝ) by linarith))
      have habs : |θ k - θ j| < Real.pi := by
        have h1 : 0 < θ k := by dsimp [θ]; positivity
        have h2 : 0 < θ j := by dsimp [θ]; positivity
        have h3 : θ k ≤ 1 := by dsimp [θ]; rw [div_le_one (by positivity)]; linarith
        have h4 : θ j ≤ 1 := by dsimp [θ]; rw [div_le_one (by positivity)]; linarith
        have hpi : (1 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
        rw [abs_lt]; constructor <;> linarith
      rcases lt_or_gt_of_ne (sub_ne_zero.mpr hne) with hlt | hgt
      · have hpos : 0 < -(θ k - θ j) := by linarith
        have hlt_pi : -(θ k - θ j) < Real.pi := by rw [abs_lt] at habs; linarith
        have hsin : 0 < Real.sin (-(θ k - θ j)) := Real.sin_pos_of_pos_of_lt_pi hpos hlt_pi
        rw [Real.sin_neg] at hsin; linarith
      · have hlt_pi : θ k - θ j < Real.pi := by rw [abs_lt] at habs; linarith
        exact (Real.sin_pos_of_pos_of_lt_pi hgt hlt_pi).ne'
    have hx : Real.sin (θ k - θ j) * (s : Vec n) ⟨0, by omega⟩ = 0 := by
      rw [Real.sin_sub]
      have hj' : Real.cos (θ j) * (s : Vec n) ⟨0, by omega⟩ - Real.sin (θ j) * (s : Vec n) ⟨1, by omega⟩ = 0 := hj
      have hk' : Real.cos (θ k) * (s : Vec n) ⟨0, by omega⟩ - Real.sin (θ k) * (s : Vec n) ⟨1, by omega⟩ = 0 := hk
      linear_combination Real.sin (θ k) * hj' - Real.sin (θ j) * hk'
    have hy : Real.sin (θ k - θ j) * (s : Vec n) ⟨1, by omega⟩ = 0 := by
      rw [Real.sin_sub]
      have hj' : Real.cos (θ j) * (s : Vec n) ⟨0, by omega⟩ - Real.sin (θ j) * (s : Vec n) ⟨1, by omega⟩ = 0 := hj
      have hk' : Real.cos (θ k) * (s : Vec n) ⟨0, by omega⟩ - Real.sin (θ k) * (s : Vec n) ⟨1, by omega⟩ = 0 := hk
      linear_combination Real.cos (θ k) * hj' - Real.cos (θ j) * hk'
    exact ⟨(mul_eq_zero.mp hx).resolve_left hdet, (mul_eq_zero.mp hy).resolve_left hdet⟩
  have hsum_le : (∑' _ : ℕ, uniformSpin n {s : Spin n | (s : Vec n) ⟨0, by omega⟩ = 0}) ≤ 1 := by
    calc (∑' _ : ℕ, uniformSpin n {s : Spin n | (s : Vec n) ⟨0, by omega⟩ = 0})
        = ∑' k : ℕ, uniformSpin n (Sk k \ Z) := by
          congr 1; ext k; rw [measure_diff_null hZ_zero, hSk_eq k]
      _ = uniformSpin n (⋃ k : ℕ, Sk k \ Z) :=
          (measure_iUnion hdisj fun k => (hSk_meas k).diff hZ_meas).symm
      _ ≤ uniformSpin n Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  by_contra hne0
  have htop : (∑' _ : ℕ, uniformSpin n {s : Spin n | (s : Vec n) ⟨0, by omega⟩ = 0}) = ∞ :=
    ENNReal.tsum_const_eq_top_of_ne_zero hne0
  rw [htop] at hsum_le
  exact absurd hsum_le (by simp)

private lemma measurePreserving_joinSite {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n]
    (x₀ : ι) :
    MeasurePreserving
      (fun p : Spin n × ({z : ι // z ≠ x₀} → Spin n) =>
        fun z : ι => if h : z = x₀ then p.1 else p.2 ⟨z, h⟩)
      ((uniformSpin n).prod (Measure.pi (fun _ : {z : ι // z ≠ x₀} => uniformSpin n)))
      (Measure.pi (fun _ : ι => uniformSpin n)) := by
  let join : Spin n × ({z : ι // z ≠ x₀} → Spin n) → (ι → Spin n) :=
    fun p z => if h : z = x₀ then p.1 else p.2 ⟨z, h⟩
  have hmeas : Measurable join :=
    measurable_pi_iff.mpr fun z => by
      by_cases h : z = x₀
      · simp only [join, dif_pos h]; exact measurable_fst
      · simp only [join, dif_neg h]; exact (measurable_pi_apply (⟨z, h⟩ : {z : ι // z ≠ x₀})).comp measurable_snd
  refine ⟨hmeas, ?_⟩
  symm
  refine Measure.pi_eq fun A hA => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hA)]
  have hpre : join ⁻¹' Set.univ.pi A =
      A x₀ ×ˢ Set.univ.pi (fun z : {z : ι // z ≠ x₀} => A z.1) := by
    ext ⟨a, r⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod, join]
    constructor
    · intro h
      refine ⟨by simpa using h x₀, fun z => by simpa [z.2] using h z.1⟩
    · rintro ⟨ha, hr⟩ z
      by_cases h : z = x₀
      · subst h; simpa using ha
      · simpa [h] using hr ⟨z, h⟩
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  exact (Fintype.prod_eq_mul_prod_subtype_ne (fun z => uniformSpin n (A z)) x₀).symm

private lemma ae_ampField_pos_of_periodicLimit
    (d n : ℕ) (hn : n = 2 ∨ n = 3) (β : ℝ) (hβ : 0 < β)
    (μ : Measure (Config d n)) [IsProbabilityMeasure μ]
    (hper : IsPeriodicLimit d n β μ) (u : Spin n) :
    ∀ᵐ ω ∂μ, ∀ x : Site d, 0 < ampField u ω x := by
  haveI : NeZero n := ⟨by omega⟩
  rw [ae_all_iff]
  intro x
  rcases hper with ⟨L, βs, hL_pos, _, hβs_nn, _, hβs_tend, hloc⟩
  -- For any `ε > 0`, bound `μ.real {ω | ampField u ω x = 0}` using continuous tent function
  have hbound_eps : ∀ ε : ℝ, 0 < ε →
      (μ {ω | ampField u ω x = 0}).toReal ≤
        Real.exp (4 * (d : ℝ) * (β + 1)) *
          ∫ s : Spin n, max 0 (1 - |spinDot u s| / ε) ∂(uniformSpin n) := by
    intro ε hε
    let φ : Spin n → ℝ := fun s => max 0 (1 - |spinDot u s| / ε)
    have hφ_cont : Continuous φ :=
      continuous_const.max (continuous_const.sub
        ((continuous_abs.comp (continuous_spinDot.comp (continuous_const.prodMk continuous_id))).div_const ε))
    have hφ_nn : ∀ s, 0 ≤ φ s := fun s => le_max_left _ _
    have hφ_le1 : ∀ s, φ s ≤ 1 := fun s => max_le zero_le_one (by
      have : 0 ≤ |spinDot u s| / ε := div_nonneg (abs_nonneg _) hε.le
      linarith)
    have hloc_x := hloc {x} (fun σ => φ (σ ⟨x, Finset.mem_singleton_self x⟩))
      (hφ_cont.comp (continuous_apply _))
    have htorus_bd : ∀ᶠ (k : ℕ) in atTop,
        ∫ ω, φ (ω x) ∂(@periodicMeasure d n (L k) (hL_pos k) (βs k)) ≤
          Real.exp (4 * (d : ℝ) * (β + 1)) * ∫ s : Spin n, φ s ∂(uniformSpin n) := by
      have hβ_ev : ∀ᶠ (k : ℕ) in atTop, βs k ≤ β + 1 :=
        hβs_tend.eventually (ge_mem_nhds (by linarith))
      filter_upwards [hβ_ev] with (k : ℕ) hβk
      letI : NeZero (L k) := hL_pos k
      let T := TorusSite d (L k)
      let x₀ : T := fun i => (x i : ZMod (L k))
      have hmeas_tc : Measurable (torusToConfig (d := d) (n := n) (L := L k)) :=
        measurable_pi_iff.mpr fun z => measurable_pi_apply _
      unfold periodicMeasure torusSpinLaw
      have hφx : AEStronglyMeasurable (fun ω : Config d n => φ (ω x))
          (((Measure.pi fun _ : T => uniformSpin n).tilted (torusEnergy (βs k))).map torusToConfig) :=
        (hφ_cont.comp (continuous_apply x)).aestronglyMeasurable
      rw [integral_map hmeas_tc.aemeasurable hφx]
      have hcont_exp : Continuous (fun σ : T → Spin n => Real.exp (torusEnergy (βs k) σ)) :=
        Real.continuous_exp.comp (continuous_torusEnergy (βs k))
      have hint_exp : Integrable (fun σ : T → Spin n => Real.exp (torusEnergy (βs k) σ))
          (Measure.pi (fun _ : T => uniformSpin n)) :=
        hcont_exp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [integral_tilted_real _ _ _ hint_exp]
      -- Split `torusEnergy (βs k)` into edges touching `x₀` and edges not touching `x₀`
      let Etouch := (torusEdges d (L k)).filter (fun e => x₀ ∈ e)
      let Erest := (torusEdges d (L k)).filter (fun e => x₀ ∉ e)
      have hEtouch_card : Etouch.card ≤ 2 * d := by
        have hsub : Etouch ⊆ (torusNeighbors x₀).image (fun y => s(x₀, y)) := by
          intro e he
          have he1 := (Finset.mem_filter.mp he).1
          have he2 := (Finset.mem_filter.mp he).2
          simp only [torusEdges, Finset.mem_biUnion, Finset.mem_image] at he1
          rcases he1 with ⟨a, _, b, hb, rfl⟩
          rw [Sym2.mem_iff] at he2
          rcases he2 with rfl | rfl
          · exact Finset.mem_image.mpr ⟨b, hb, rfl⟩
          · refine Finset.mem_image.mpr ⟨a, ?_, Sym2.eq_swap⟩
            simp only [torusNeighbors, Finset.mem_biUnion, Finset.mem_insert,
              Finset.mem_singleton] at hb ⊢
            rcases hb with ⟨i, _, hEq | hEq⟩
            · exact ⟨i, Finset.mem_univ i, Or.inr (by rw [hEq, add_sub_cancel_right])⟩
            · exact ⟨i, Finset.mem_univ i, Or.inl (by rw [hEq, sub_add_cancel])⟩
        calc Etouch.card ≤ ((torusNeighbors x₀).image (fun y => s(x₀, y))).card := Finset.card_le_card hsub
          _ ≤ (torusNeighbors x₀).card := Finset.card_image_le
          _ ≤ ∑ _i : Fin d, ({x₀ + torusUnitStep _i, x₀ - torusUnitStep _i} : Finset T).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _i : Fin d, 2 := Finset.sum_le_sum fun i _ => Finset.card_le_two
          _ = 2 * d := by simp [mul_comm]
      let H_touch : (T → Spin n) → ℝ := fun σ =>
        βs k * ∑ e ∈ Etouch, Sym2.lift ⟨fun a b => spinDot (σ a) (σ b), fun _ _ => spinDot_symm _ _⟩ e
      let H_rest : (T → Spin n) → ℝ := fun σ =>
        βs k * ∑ e ∈ Erest, Sym2.lift ⟨fun a b => spinDot (σ a) (σ b), fun _ _ => spinDot_symm _ _⟩ e
      have hH_split : ∀ σ, torusEnergy (βs k) σ = H_touch σ + H_rest σ := fun σ => by
        unfold torusEnergy H_touch H_rest
        rw [← mul_add, ← Finset.sum_filter_add_sum_filter_not (torusEdges d (L k)) (fun e => x₀ ∈ e)]
      have hH_touch_bd : ∀ σ, |H_touch σ| ≤ 2 * (d : ℝ) * (β + 1) := fun σ => by
        dsimp only [H_touch]
        rw [abs_mul, abs_of_nonneg (hβs_nn k)]
        calc βs k * |∑ e ∈ Etouch, Sym2.lift ⟨fun a b => spinDot (σ a) (σ b), fun _ _ => spinDot_symm _ _⟩ e|
            ≤ βs k * ∑ e ∈ Etouch, |Sym2.lift ⟨fun a b => spinDot (σ a) (σ b), fun _ _ => spinDot_symm _ _⟩ e| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (hβs_nn k)
          _ ≤ βs k * ∑ _e ∈ Etouch, (1 : ℝ) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => ?_) (hβs_nn k)
              induction e using Sym2.ind with
              | _ a b => simpa using abs_spinDot_le_one (σ a) (σ b)
          _ = βs k * (Etouch.card : ℝ) := by simp
          _ ≤ (β + 1) * (2 * (d : ℝ)) := by
              have hc : (Etouch.card : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hEtouch_card
              exact mul_le_mul hβk hc (Nat.cast_nonneg _) (by linarith)
          _ = 2 * (d : ℝ) * (β + 1) := by ring
      let B : ℝ := 2 * (d : ℝ) * (β + 1)
      have hnum : ∫ σ, Real.exp (torusEnergy (βs k) σ) * φ (σ x₀) ∂(Measure.pi (fun _ : T => uniformSpin n)) ≤
          Real.exp B * (∫ s, φ s ∂(uniformSpin n)) *
            ∫ σ, Real.exp (H_rest σ) ∂(Measure.pi (fun _ : T => uniformSpin n)) := by
        let μrest := Measure.pi (fun _ : {z : T // z ≠ x₀} => uniformSpin n)
        let mp := measurePreserving_joinSite (n := n) x₀
        let join : Spin n × ({z : T // z ≠ x₀} → Spin n) → (T → Spin n) :=
          fun p z => if h : z = x₀ then p.1 else p.2 ⟨z, h⟩
        have hHrest_indep : ∀ (a : Spin n) (r : {z : T // z ≠ x₀} → Spin n),
            H_rest (join (a, r)) = H_rest (join (u, r)) := by
          intro a r
          dsimp only [H_rest]; congr 1
          refine Finset.sum_congr rfl fun e he => ?_
          have hnot : x₀ ∉ e := (Finset.mem_filter.mp he).2
          induction e using Sym2.ind with
          | _ p q =>
            have hp : p ≠ x₀ := fun h => hnot (h ▸ Sym2.mem_mk_left p q)
            have hq : q ≠ x₀ := fun h => hnot (h ▸ Sym2.mem_mk_right p q)
            simp [join, hp, hq]
        have hcont_Hrest : Continuous H_rest := by
          refine continuous_const.mul (continuous_finset_sum _ fun e _ => ?_)
          induction e using Sym2.ind with
          | _ p q =>
            exact continuous_spinDot.comp
              (Continuous.prodMk (continuous_apply (A := fun _ : T => Spin n) p)
                (continuous_apply (A := fun _ : T => Spin n) q))
        have hstep1 : ∫ σ, Real.exp (torusEnergy (βs k) σ) * φ (σ x₀) ∂(Measure.pi (fun _ : T => uniformSpin n)) ≤
            ∫ σ, Real.exp B * Real.exp (H_rest σ) * φ (σ x₀) ∂(Measure.pi (fun _ : T => uniformSpin n)) := by
          refine integral_mono
            ((hcont_exp.mul (hφ_cont.comp (continuous_apply x₀))).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            (((continuous_const.mul (Real.continuous_exp.comp hcont_Hrest)).mul
              (hφ_cont.comp (continuous_apply x₀))).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            fun σ => ?_
          rw [hH_split σ, Real.exp_add]
          have hle : Real.exp (H_touch σ) ≤ Real.exp B :=
            Real.exp_le_exp.mpr (le_trans (le_abs_self _) (hH_touch_bd σ))
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le) (hφ_nn _)
        refine le_trans hstep1 ?_
        have hcont_g1 : Continuous (fun σ : T → Spin n => Real.exp B * Real.exp (H_rest σ) * φ (σ x₀)) :=
          (continuous_const.mul (Real.continuous_exp.comp hcont_Hrest)).mul (hφ_cont.comp (continuous_apply x₀))
        have hmp1 : ∫ σ, Real.exp B * Real.exp (H_rest σ) * φ (σ x₀) ∂(Measure.pi (fun _ : T => uniformSpin n)) =
            ∫ p, Real.exp B * Real.exp (H_rest (join p)) * φ (join p x₀) ∂((uniformSpin n).prod μrest) := by
          conv_lhs => rw [← mp.map_eq]
          exact integral_map mp.measurable.aemeasurable (mp.map_eq.symm ▸ hcont_g1.aestronglyMeasurable)
        rw [hmp1]
        have hjoin_eq : (fun p : Spin n × ({z : T // z ≠ x₀} → Spin n) =>
            Real.exp B * Real.exp (H_rest (join p)) * φ (join p x₀)) =
            fun p => (Real.exp B * φ p.1) * Real.exp (H_rest (join (u, p.2))) := by
          ext ⟨a, r⟩; simp only [join, ↓reduceDIte, hHrest_indep a r]; ring
        rw [hjoin_eq, integral_prod_mul (f := fun a : Spin n => Real.exp B * φ a)
          (g := fun r => Real.exp (H_rest (join (u, r)))), integral_const_mul]
        have hrest_eq : ∫ r, Real.exp (H_rest (join (u, r))) ∂μrest =
            ∫ σ, Real.exp (H_rest σ) ∂(Measure.pi (fun _ : T => uniformSpin n)) := by
          have hmp2 : ∫ σ, Real.exp (H_rest σ) ∂(Measure.pi (fun _ : T => uniformSpin n)) =
              ∫ p, Real.exp (H_rest (join p)) ∂((uniformSpin n).prod μrest) := by
            conv_lhs => rw [← mp.map_eq]
            exact integral_map mp.measurable.aemeasurable
              (mp.map_eq.symm ▸ (Real.continuous_exp.comp hcont_Hrest).aestronglyMeasurable)
          rw [hmp2]
          have hEq' : (fun p : Spin n × ({z : T // z ≠ x₀} → Spin n) => Real.exp (H_rest (join p))) =
              fun p => (1 : ℝ) * Real.exp (H_rest (join (u, p.2))) := by
            ext ⟨a, r⟩; rw [one_mul, hHrest_indep a r]
          rw [hEq', integral_prod_mul (f := fun _ : Spin n => (1 : ℝ))
            (g := fun r => Real.exp (H_rest (join (u, r))))]
          simp
        rw [hrest_eq]
      have hcont_Hrest' : Continuous H_rest := by
        refine continuous_const.mul (continuous_finset_sum _ fun e _ => ?_)
        induction e using Sym2.ind with
        | _ p q =>
          exact continuous_spinDot.comp
            (Continuous.prodMk (continuous_apply (A := fun _ : T => Spin n) p)
              (continuous_apply (A := fun _ : T => Spin n) q))
      have hden : Real.exp (-B) * ∫ σ, Real.exp (H_rest σ) ∂(Measure.pi (fun _ : T => uniformSpin n)) ≤
          ∫ σ, Real.exp (torusEnergy (βs k) σ) ∂(Measure.pi (fun _ : T => uniformSpin n)) := by
        rw [← integral_const_mul]
        refine integral_mono
          ((continuous_const.mul (Real.continuous_exp.comp hcont_Hrest')).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          hint_exp fun σ => ?_
        rw [hH_split σ, Real.exp_add]
        have hge : Real.exp (-B) ≤ Real.exp (H_touch σ) :=
          Real.exp_le_exp.mpr (neg_le_of_abs_le (hH_touch_bd σ))
        exact mul_le_mul_of_nonneg_right hge (Real.exp_pos _).le
      have hrest_pos : 0 < ∫ σ, Real.exp (H_rest σ) ∂(Measure.pi (fun _ : T => uniformSpin n)) := by
        haveI : Nonempty (Spin n) := ⟨u⟩
        have hcont_Hrest : Continuous (fun σ : T → Spin n => Real.exp (H_rest σ)) :=
          Real.continuous_exp.comp hcont_Hrest'
        obtain ⟨σ₀, -, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont_Hrest.continuousOn
        have h1 : Real.exp (H_rest σ₀) ≤ ∫ σ, Real.exp (H_rest σ) ∂(Measure.pi (fun _ : T => uniformSpin n)) := by
          calc Real.exp (H_rest σ₀) = ∫ _σ, Real.exp (H_rest σ₀) ∂(Measure.pi (fun _ : T => uniformSpin n)) := by simp
            _ ≤ _ := integral_mono (integrable_const _)
              (hcont_Hrest.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
              (fun σ => hmin (Set.mem_univ σ))
        exact lt_of_lt_of_le (Real.exp_pos _) h1
      have hZ_pos : 0 < ∫ σ, Real.exp (torusEnergy (βs k) σ) ∂(Measure.pi (fun _ : T => uniformSpin n)) :=
        lt_of_lt_of_le (mul_pos (Real.exp_pos _) hrest_pos) hden
      have h2B : Real.exp B / Real.exp (-B) = Real.exp (4 * (d : ℝ) * (β + 1)) := by
        rw [← Real.exp_sub]; congr 1; dsimp [B]; ring
      have hnum' : (∫ σ, Real.exp (torusEnergy (βs k) σ) * φ (torusToConfig σ x)
          ∂(Measure.pi (fun _ : T => uniformSpin n))) ≤
          Real.exp B * (∫ s, φ s ∂(uniformSpin n)) *
            ∫ σ, Real.exp (H_rest σ) ∂(Measure.pi (fun _ : T => uniformSpin n)) := hnum
      rw [inv_mul_eq_div, div_le_iff₀ hZ_pos]
      calc ∫ σ, Real.exp (torusEnergy (βs k) σ) * φ (torusToConfig σ x)
              ∂(Measure.pi (fun _ : T => uniformSpin n))
          ≤ Real.exp B * (∫ s, φ s ∂(uniformSpin n)) *
              ∫ σ, Real.exp (H_rest σ) ∂(Measure.pi (fun _ : T => uniformSpin n)) := hnum'
        _ = (Real.exp (4 * (d : ℝ) * (β + 1)) * ∫ s, φ s ∂(uniformSpin n)) *
              (Real.exp (-B) * ∫ σ, Real.exp (H_rest σ) ∂(Measure.pi (fun _ : T => uniformSpin n))) := by
            rw [← h2B]; field_simp [(Real.exp_pos (-B)).ne']
        _ ≤ (Real.exp (4 * (d : ℝ) * (β + 1)) * ∫ s, φ s ∂(uniformSpin n)) *
              ∫ σ, Real.exp (torusEnergy (βs k) σ) ∂(Measure.pi (fun _ : T => uniformSpin n)) :=
            mul_le_mul_of_nonneg_left hden (mul_nonneg (Real.exp_pos _).le (integral_nonneg hφ_nn))
    have hlim_le : ∫ ω, φ (ω x) ∂μ ≤
        Real.exp (4 * (d : ℝ) * (β + 1)) * ∫ s : Spin n, φ s ∂(uniformSpin n) :=
      le_of_tendsto hloc_x htorus_bd
    have hmeas0 : MeasurableSet {ω : Config d n | ampField u ω x = 0} :=
      (measurableSet_singleton (0 : ℝ)).preimage
        (continuous_abs.comp (continuous_spinDot.comp (continuous_const.prodMk (continuous_apply x)))).measurable
    have hind_le : (μ {ω | ampField u ω x = 0}).toReal ≤ ∫ ω, φ (ω x) ∂μ := by
      have h1 : (μ {ω | ampField u ω x = 0}).toReal =
          ∫ ω, ({ω : Config d n | ampField u ω x = 0}).indicator (fun _ => (1 : ℝ)) ω ∂μ := by
        rw [integral_indicator_const _ hmeas0, smul_eq_mul, mul_one, Measure.real]
      rw [h1]
      refine integral_mono ((integrable_const (1 : ℝ)).indicator hmeas0)
        (Integrable.of_bound (hφ_cont.comp (continuous_apply x)).measurable.aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nn _)]; exact hφ_le1 _)) fun ω => ?_
      by_cases h0 : ampField u ω x = 0
      · have hmem : ω ∈ {ω : Config d n | ampField u ω x = 0} := h0
        rw [Set.indicator_of_mem hmem]
        dsimp only [φ]
        simp only [ampField] at h0
        rw [h0]; simp
      · have hnot : ω ∉ {ω : Config d n | ampField u ω x = 0} := h0
        rw [Set.indicator_of_notMem hnot]
        exact hφ_nn _
    exact le_trans hind_le hlim_le
  -- Send `ε = 1 / (m + 1) → 0` via Dominated Convergence
  have hzero_lim : Tendsto (fun m : ℕ =>
      Real.exp (4 * (d : ℝ) * (β + 1)) *
        ∫ s : Spin n, max 0 (1 - |spinDot u s| / (1 / (m + 1 : ℝ))) ∂(uniformSpin n))
      atTop (nhds 0) := by
    suffices h1 : Tendsto (fun m : ℕ =>
        ∫ s : Spin n, max 0 (1 - |spinDot u s| / (1 / (m + 1 : ℝ))) ∂(uniformSpin n))
        atTop (nhds 0) by
      simpa using h1.const_mul (Real.exp (4 * (d : ℝ) * (β + 1)))
    have hae_zero : ∀ᵐ s ∂(uniformSpin n), spinDot u s ≠ 0 := by
      rw [ae_iff]; simpa using uniformSpin_hyperplane_zero hn u
    have hpt : ∀ᵐ s ∂(uniformSpin n),
        Tendsto (fun m : ℕ => max (0 : ℝ) (1 - |spinDot u s| / (1 / (m + 1 : ℝ)))) atTop (nhds 0) := by
      filter_upwards [hae_zero] with s hs
      have hpos : 0 < |spinDot u s| := abs_pos.mpr hs
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (|spinDot u s|⁻¹)) fun m hm => ?_
      have hm' : |spinDot u s|⁻¹ ≤ (m : ℝ) := Nat.ceil_le.mp hm
      have hle : 1 - |spinDot u s| / (1 / (m + 1 : ℝ)) ≤ 0 := by
        rw [one_div, div_inv_eq_mul]
        have : 1 ≤ |spinDot u s| * (m + 1 : ℝ) := by
          have h1 : 1 = |spinDot u s| * |spinDot u s|⁻¹ := (mul_inv_cancel₀ hpos.ne').symm
          rw [h1]
          exact mul_le_mul_of_nonneg_left (by linarith) hpos.le
        linarith
      exact max_eq_left hle
    have hdom := tendsto_integral_of_dominated_convergence (fun _ : Spin n => (1 : ℝ))
      (fun m => (continuous_const.max (continuous_const.sub
        ((continuous_abs.comp (continuous_spinDot.comp (continuous_const.prodMk continuous_id))).div_const
          (1 / (m + 1 : ℝ))))).aestronglyMeasurable)
      (integrable_const 1)
      (fun m => Filter.Eventually.of_forall fun s => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
        refine max_le zero_le_one ?_
        have hnn : 0 ≤ |spinDot u s| / (1 / (m + 1 : ℝ)) := by positivity
        change 1 - |spinDot u s| / (1 / (m + 1 : ℝ)) ≤ 1
        linarith)
      hpt
    simpa using hdom
  have hle0 : (μ {ω | ampField u ω x = 0}).toReal ≤ 0 :=
    ge_of_tendsto' hzero_lim (fun m => hbound_eps (1 / (m + 1 : ℝ)) (by positivity))
  have hmeas0 : μ {ω | ampField u ω x = 0} = 0 := by
    have h0 : (μ {ω | ampField u ω x = 0}).toReal = 0 := le_antisymm hle0 ENNReal.toReal_nonneg
    exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top μ _)
  rw [ae_iff]
  have hsub : {ω : Config d n | ¬ 0 < ampField u ω x} = {ω : Config d n | ampField u ω x = 0} := by
    ext ω; simp only [Set.mem_setOf_eq, ampField]
    exact ⟨fun h => le_antisymm (not_lt.mp h) (abs_nonneg _), fun h => by linarith⟩
  rw [hsub]
  exact hmeas0

set_option maxHeartbeats 600000 in
private lemma freeTwoPointBox_integral_le_spinDot
    (d n : ℕ) [NeZero n] (β : ℝ) (hβ : 0 < β)
    (μ : Measure (Config d n)) [IsProbabilityMeasure μ]
    (hper : IsPeriodicLimit d n β μ) (u : Spin n) (R : ℕ) (x y : Site d)
    (hx : x ∈ box (d := d) R) (hy : y ∈ box (d := d) R) :
    ∫ ω, ampField u ω x * ampField u ω y * freeTwoPointBox β (ampField u ω) R x y ∂μ ≤
      ∫ ω, spinDot u (ω x) * spinDot u (ω y) ∂μ := by
  rcases hper with ⟨L, βs, hL_pos, _, hβs_nn, hL_tend, hβs_tend, hloc⟩
  let Φ : ℝ × (box (d := d) R → Spin n) → ℝ := fun p =>
    |spinDot u (p.2 ⟨x, hx⟩)| * |spinDot u (p.2 ⟨y, hy⟩)| *
      freeTwoPoint (internalEdgesSub (box R))
        (JΛ p.1 (fun z => if hz : z ∈ box (d := d) R then |spinDot u (p.2 ⟨z, hz⟩)| else 0) (box R))
        ⟨x, hx⟩ ⟨y, hy⟩
  have hΦ_eq : ∀ (β' : ℝ) (ω : Config d n),
      Φ (β', fun z : box (d := d) R => ω z.1) =
        ampField u ω x * ampField u ω y * freeTwoPointBox β' (ampField u ω) R x y := by
    intro β' ω
    simp only [Φ, freeTwoPointBox, dif_pos hx, dif_pos hy, ampField]
    congr 1; unfold freeTwoPoint isingExpect isingZ isingWeight isingEnergy
    have hJeq : ∀ e ∈ internalEdgesSub (box R),
        JΛ β' (fun z => if hz : z ∈ box (d := d) R then |spinDot u (ω z)| else 0) (box R) e =
        JΛ β' (fun z => |spinDot u (ω z)|) (box R) e := by
      intro e _
      induction e using Sym2.ind with
      | _ a b => simp [JΛ, embeddedCoupling, a.2, b.2]
    have hsum : ∀ σ : box (d := d) R → Bool,
        (∑ e ∈ internalEdgesSub (box R),
          JΛ β' (fun z => if hz : z ∈ box (d := d) R then |spinDot u (ω z)| else 0) (box R) e *
            edgeSpin σ e) =
        (∑ e ∈ internalEdgesSub (box R),
          JΛ β' (fun z => |spinDot u (ω z)|) (box R) e * edgeSpin σ e) := fun σ =>
      Finset.sum_congr rfl fun e he => by rw [hJeq e he]
    simp_rw [hsum]
    rfl
  have hΦ_cont : Continuous Φ := by
    unfold Φ freeTwoPoint isingExpect isingZ isingWeight isingEnergy
    have hcont_H : ∀ σ : box (d := d) R → Bool, Continuous (fun p : ℝ × (box (d := d) R → Spin n) =>
        (∑ e ∈ internalEdgesSub (box R),
          JΛ p.1 (fun z => if hz : z ∈ box (d := d) R then |spinDot u (p.2 ⟨z, hz⟩)| else 0) (box R) e *
            edgeSpin σ e) + ∑ v : box (d := d) R, (0 : ℝ) * isingSpin (σ v)) := by
      intro σ
      refine Continuous.add (continuous_finset_sum _ fun e _ => Continuous.mul ?_ continuous_const)
        continuous_const
      induction e using Sym2.ind with
      | _ a b =>
        simp only [JΛ, Sym2.map_mk, embeddedCoupling, Sym2.lift_mk, a.2, b.2, ↓reduceDIte]
        exact (continuous_fst.mul
          (continuous_abs.comp (continuous_spinDot.comp
            (continuous_const.prodMk ((continuous_apply a).comp continuous_snd))))).mul
          (continuous_abs.comp (continuous_spinDot.comp
            (continuous_const.prodMk ((continuous_apply b).comp continuous_snd))))
    refine Continuous.mul
      ((continuous_abs.comp (continuous_spinDot.comp
        (continuous_const.prodMk ((continuous_apply (⟨x, hx⟩ : box (d := d) R)).comp continuous_snd)))).mul
       (continuous_abs.comp (continuous_spinDot.comp
        (continuous_const.prodMk ((continuous_apply (⟨y, hy⟩ : box (d := d) R)).comp continuous_snd)))))
      (Continuous.div
        (continuous_finset_sum _ fun σ _ => (Real.continuous_exp.comp (hcont_H σ)).mul continuous_const)
        (continuous_finset_sum _ fun σ _ => Real.continuous_exp.comp (hcont_H σ))
        (fun p => (isingZ_pos _ _ _).ne'))
  -- Step 1: Torus inequality for all `k` with `2 * R + 3 ≤ L k`
  have htorus_le : ∀ᶠ (k : ℕ) in atTop,
      ∫ ω, Φ (βs k, fun z : box (d := d) R => ω z.1)
          ∂(@periodicMeasure d n (L k) (hL_pos k) (βs k)) ≤
        ∫ ω, spinDot u (ω x) * spinDot u (ω y)
          ∂(@periodicMeasure d n (L k) (hL_pos k) (βs k)) := by
    filter_upwards [hL_tend.eventually (Filter.eventually_ge_atTop (2 * R + 3))] with (k : ℕ) hLk
    letI : NeZero (L k) := hL_pos k
    let T := TorusSite d (L k)
    let proj : Site d → T := fun z i => (z i : ZMod (L k))
    have hproj_inj : Set.InjOn proj (box (d := d) R : Set (Site d)) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, mem_box_iff] at ha hb
      ext i
      have hai : (a i).natAbs ≤ R := le_trans (Finset.le_sup (f := fun j => (a j).natAbs) (Finset.mem_univ i)) ha
      have hbi : (b i).natAbs ≤ R := le_trans (Finset.le_sup (f := fun j => (b j).natAbs) (Finset.mem_univ i)) hb
      have hmod : ((a i - b i : ℤ) : ZMod (L k)) = 0 := by
        have := congrFun hab i
        dsimp [proj] at this
        simp [this]
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hmod
      rcases hmod with ⟨m, hm⟩
      have habs : (a i - b i).natAbs ≤ 2 * R := by omega
      have hm0 : m = 0 := by
        by_contra hmne
        have h1 : L k ≤ (L k : ℤ).natAbs * m.natAbs := by
          have : 1 ≤ m.natAbs := Int.natAbs_pos.mpr hmne
          simpa using Nat.mul_le_mul_left (L k) this
        have h2 : (a i - b i).natAbs = (L k : ℤ).natAbs * m.natAbs := by
          rw [hm, Int.natAbs_mul]
        omega
      rw [hm0, mul_zero] at hm
      omega
    have hmeas_tc : Measurable (torusToConfig (d := d) (n := n) (L := L k)) :=
      measurable_pi_iff.mpr fun z => measurable_pi_apply _
    unfold periodicMeasure torusSpinLaw
    have hcont_lhs : Continuous (fun ω : Config d n => Φ (βs k, fun z : box (d := d) R => ω z.1)) :=
      hΦ_cont.comp (continuous_const.prodMk (continuous_pi fun z => continuous_apply z.1))
    have hcont_rhs : Continuous (fun ω : Config d n => spinDot u (ω x) * spinDot u (ω y)) :=
      (continuous_spinDot.comp (continuous_const.prodMk (continuous_apply x))).mul
      (continuous_spinDot.comp (continuous_const.prodMk (continuous_apply y)))
    rw [integral_map hmeas_tc.aemeasurable hcont_lhs.aestronglyMeasurable,
      integral_map hmeas_tc.aemeasurable hcont_rhs.aestronglyMeasurable]
    have hcont_exp : Continuous (fun σ : T → Spin n => Real.exp (torusEnergy (βs k) σ)) :=
      Real.continuous_exp.comp (continuous_torusEnergy (βs k))
    have hint_exp : Integrable (fun σ : T → Spin n => Real.exp (torusEnergy (βs k) σ))
        (Measure.pi (fun _ : T => uniformSpin n)) :=
      hcont_exp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_tilted_real _ _ _ hint_exp, integral_tilted_real _ _ _ hint_exp]
    haveI : Nonempty (Spin n) := ⟨u⟩
    have hZ_pos : 0 < ∫ σ : T → Spin n, Real.exp (torusEnergy (βs k) σ)
        ∂(Measure.pi (fun _ : T => uniformSpin n)) := by
      obtain ⟨σ₀, -, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont_exp.continuousOn
      have h1 : Real.exp (torusEnergy (βs k) σ₀) ≤
          ∫ σ : T → Spin n, Real.exp (torusEnergy (βs k) σ) ∂(Measure.pi (fun _ : T => uniformSpin n)) := by
        calc Real.exp (torusEnergy (βs k) σ₀) =
              ∫ _σ : T → Spin n, Real.exp (torusEnergy (βs k) σ₀) ∂(Measure.pi (fun _ : T => uniformSpin n)) := by simp
          _ ≤ _ := integral_mono (integrable_const _) hint_exp (fun σ => hmin (Set.mem_univ σ))
      exact lt_of_lt_of_le (Real.exp_pos _) h1
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hZ_pos.le)
    let μ₀ := Measure.pi (fun _ : T => uniformSpin n)
    have hint_l : Integrable (fun s : T → Spin n =>
        Real.exp (torusEnergy (βs k) s) * Φ (βs k, fun z : box (d := d) R => torusToConfig s z.1)) μ₀ :=
      (hcont_exp.mul (hcont_lhs.comp (continuous_pi fun z => continuous_apply (proj z)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_r : Integrable (fun s : T → Spin n =>
        Real.exp (torusEnergy (βs k) s) * (spinDot u (torusToConfig s x) * spinDot u (torusToConfig s y))) μ₀ :=
      (hcont_exp.mul ((continuous_spinDot.comp (continuous_const.prodMk (continuous_apply (proj x)))).mul
        (continuous_spinDot.comp (continuous_const.prodMk (continuous_apply (proj y)))))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_pi_uniformSpin_sign_avg' u _ hint_l, integral_pi_uniformSpin_sign_avg' u _ hint_r]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine integral_mono ?_ ?_ fun s => ?_
    · refine integrable_finset_sum _ fun σ _ => ?_
      have hmeas_set : Measurable (fun s : T → Spin n => fun i : T => setSign u (σ i) (s i)) :=
        measurable_pi_iff.mpr fun i => (measurable_setSign u (σ i)).comp (measurable_pi_apply i)
      have hcont_l : Continuous (fun s' : T → Spin n =>
          Real.exp (torusEnergy (βs k) s') * Φ (βs k, fun z : box (d := d) R => torusToConfig s' z.1)) :=
        hcont_exp.mul (hcont_lhs.comp (continuous_pi fun z => continuous_apply (proj z)))
      obtain ⟨s₀, -, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont_l.abs.continuousOn
      exact Integrable.of_bound (hcont_l.measurable.comp hmeas_set).aestronglyMeasurable
        |Real.exp (torusEnergy (βs k) s₀) * Φ (βs k, fun z : box (d := d) R => torusToConfig s₀ z.1)|
        (Filter.Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact hmax (Set.mem_univ _))
    · refine integrable_finset_sum _ fun σ _ => ?_
      have hmeas_set : Measurable (fun s : T → Spin n => fun i : T => setSign u (σ i) (s i)) :=
        measurable_pi_iff.mpr fun i => (measurable_setSign u (σ i)).comp (measurable_pi_apply i)
      have hcont_r : Continuous (fun s' : T → Spin n =>
          Real.exp (torusEnergy (βs k) s') * (spinDot u (torusToConfig s' x) * spinDot u (torusToConfig s' y))) :=
        hcont_exp.mul ((continuous_spinDot.comp (continuous_const.prodMk (continuous_apply (proj x)))).mul
          (continuous_spinDot.comp (continuous_const.prodMk (continuous_apply (proj y)))))
      obtain ⟨s₀, -, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont_r.abs.continuousOn
      exact Integrable.of_bound (hcont_r.measurable.comp hmeas_set).aestronglyMeasurable
        |Real.exp (torusEnergy (βs k) s₀) * (spinDot u (torusToConfig s₀ x) * spinDot u (torusToConfig s₀ y))|
        (Filter.Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact hmax (Set.mem_univ _))
    -- Pointwise at fixed torus spin configuration `s`: Griffiths II on the torus!
    let J_tor : Sym2 T → ℝ :=
      Sym2.lift ⟨fun a b => βs k * |spinDot u (s a)| * |spinDot u (s b)|, fun _ _ => by ring⟩
    let C_tr : ℝ := βs k * ∑ e ∈ torusEdges d (L k),
      Sym2.lift ⟨fun a b =>
        inner ℝ ((s a : Vec n) - (spinDot u (s a)) • (u : Vec n))
                ((s b : Vec n) - (spinDot u (s b)) • (u : Vec n)),
        fun _ _ => real_inner_comm _ _⟩ e
    have hEt : ∀ σ : T → Bool,
        Real.exp (torusEnergy (βs k) (fun z => setSign u (σ z) (s z))) =
          Real.exp C_tr * isingWeight (torusEdges d (L k)) J_tor 0 σ := by
      intro σ
      unfold isingWeight isingEnergy
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      rw [← Real.exp_add]
      congr 1
      unfold torusEnergy
      dsimp only [C_tr]
      rw [Finset.mul_sum, Finset.mul_sum, add_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Sym2.lift_mk, J_tor, edgeSpin_mk, spinDot_setSign_decomp]
        ring
    have hΦ_inv : ∀ σ : T → Bool,
        Φ (βs k, fun z : box (d := d) R => setSign u (σ (proj z.1)) (s (proj z.1))) =
          |spinDot u (s (proj x))| * |spinDot u (s (proj y))| *
            freeTwoPointBox (βs k) (ampField u (torusToConfig s)) R x y := by
      intro σ
      have h1 := hΦ_eq (βs k) (torusToConfig (fun z => setSign u (σ z) (s z)))
      have hamp : ampField u (torusToConfig (fun z => setSign u (σ z) (s z))) =
          ampField u (torusToConfig s) := by
        ext z; simp [ampField, torusToConfig, abs_spinDot_setSign]
      simpa [torusToConfig, hamp, ampField, abs_spinDot_setSign, proj] using h1
    have hΦ_inv' : ∀ σ : T → Bool,
        Φ (βs k, fun z : box (d := d) R => torusToConfig (fun i => setSign u (σ i) (s i)) z.1) =
          |spinDot u (s (proj x))| * |spinDot u (s (proj y))| *
            freeTwoPointBox (βs k) (ampField u (torusToConfig s)) R x y := fun σ => hΦ_inv σ
    have hL_rew : ∀ (inst : Fintype (T → Bool)),
        (@Finset.univ (T → Bool) inst).sum (fun σ =>
          Real.exp (torusEnergy (βs k) fun i => setSign u (σ i) (s i)) *
            Φ (βs k, fun z => torusToConfig (fun i => setSign u (σ i) (s i)) ↑z)) =
        ∑ σ : T → Bool,
          Real.exp C_tr * isingWeight (torusEdges d (L k)) J_tor 0 σ *
            (|spinDot u (s (proj x))| * |spinDot u (s (proj y))| *
              freeTwoPointBox (βs k) (ampField u (torusToConfig s)) R x y) :=
      fun _ => Finset.sum_congr (by ext σ; simp) fun σ _ => by rw [hEt σ, hΦ_inv' σ]
    have hR_rew : ∀ (inst : Fintype (T → Bool)),
        (@Finset.univ (T → Bool) inst).sum (fun σ =>
          Real.exp (torusEnergy (βs k) fun i => setSign u (σ i) (s i)) *
            (spinDot u (torusToConfig (fun i => setSign u (σ i) (s i)) x) *
              spinDot u (torusToConfig (fun i => setSign u (σ i) (s i)) y))) =
        ∑ σ : T → Bool,
          Real.exp C_tr * isingWeight (torusEdges d (L k)) J_tor 0 σ *
            (isingSpin (σ (proj x)) * |spinDot u (s (proj x))| *
              (isingSpin (σ (proj y)) * |spinDot u (s (proj y))|)) :=
      fun _ => Finset.sum_congr (by ext σ; simp) fun σ _ => by
        rw [hEt σ]
        change Real.exp C_tr * isingWeight (torusEdges d (L k)) J_tor 0 σ *
            (spinDot u (setSign u (σ (proj x)) (s (proj x))) *
              spinDot u (setSign u (σ (proj y)) (s (proj y)))) = _
        rw [spinDot_setSign_v, spinDot_setSign_v]
    refine le_trans (le_of_eq (hL_rew _)) (le_trans ?_ (le_of_eq (hR_rew _).symm))
    have hZ_tor_pos : 0 < isingZ (torusEdges d (L k)) J_tor 0 := isingZ_pos _ _ _
    have hlhs_eq : ∀ (inst : Fintype (T → Bool)),
        (@Finset.univ (T → Bool) inst).sum (fun σ =>
          Real.exp C_tr * isingWeight (torusEdges d (L k)) J_tor 0 σ *
            (|spinDot u (s (proj x))| * |spinDot u (s (proj y))| *
              freeTwoPointBox (βs k) (ampField u (torusToConfig s)) R x y)) =
        Real.exp C_tr * isingZ (torusEdges d (L k)) J_tor 0 *
          (|spinDot u (s (proj x))| * |spinDot u (s (proj y))| *
            freeTwoPointBox (βs k) (ampField u (torusToConfig s)) R x y) := by
      intro inst
      have hZ_tor_eq : (@Finset.univ (T → Bool) inst).sum (fun σ => isingWeight (torusEdges d (L k)) J_tor 0 σ) =
          isingZ (torusEdges d (L k)) J_tor 0 :=
        Finset.sum_congr (by ext σ; simp) fun _ _ => rfl
      rw [← Finset.sum_mul, ← Finset.mul_sum, hZ_tor_eq]
    have hrhs_eq : ∀ (inst : Fintype (T → Bool)),
        (@Finset.univ (T → Bool) inst).sum (fun σ =>
          Real.exp C_tr * isingWeight (torusEdges d (L k)) J_tor 0 σ *
            (isingSpin (σ (proj x)) * |spinDot u (s (proj x))| *
              (isingSpin (σ (proj y)) * |spinDot u (s (proj y))|))) =
        Real.exp C_tr * isingZ (torusEdges d (L k)) J_tor 0 *
          (|spinDot u (s (proj x))| * |spinDot u (s (proj y))| *
            isingExpect (torusEdges d (L k)) J_tor 0
              (fun σ => isingSpin (σ (proj x)) * isingSpin (σ (proj y)))) := by
      intro inst
      unfold isingExpect
      rw [mul_assoc, ← mul_assoc (isingZ _ _ _), mul_comm (isingZ _ _ _), mul_assoc,
        mul_div_cancel₀ _ hZ_tor_pos.ne', Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr (by ext σ; simp) fun σ _ => by ring
    rw [hlhs_eq, hrhs_eq]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
      (mul_nonneg (Real.exp_pos _).le hZ_tor_pos.le)
    -- Now compare `freeTwoPointBox (βs k) ... R x y` with `isingExpect (torusEdges d (L k)) J_tor 0`
    by_cases hxy : x = y
    · subst hxy
      simp only [freeTwoPointBox, dif_pos hx, freeTwoPoint]
      have h1 : ∀ σ : box (d := d) R → Bool, isingSpin (σ ⟨x, hx⟩) * isingSpin (σ ⟨x, hx⟩) = 1 :=
        fun _ => isingSpin_mul_self _
      have h2 : ∀ σ : T → Bool, isingSpin (σ (proj x)) * isingSpin (σ (proj x)) = 1 :=
        fun _ => isingSpin_mul_self _
      simp_rw [h1, h2]
      rw [isingExpect_const, isingExpect_const]
    · have hpxy : proj x ≠ proj y := fun h => hxy (hproj_inj hx hy h)
      let emb : box (d := d) R → T := fun z => proj z.1
      have hemb_inj : Function.Injective emb := fun a b h => Subtype.ext (hproj_inj a.2 b.2 h)
      let E_emb : Finset (Sym2 T) := (internalEdgesSub (box R)).image (Sym2.map emb)
      have hE_sub : E_emb ⊆ torusEdges d (L k) := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
        induction e' using Sym2.ind with
        | _ a b =>
          have hab := mem_internalEdges_iff_nn.mp (mem_internalEdgesSub_iff.mp he')
          rcases mem_nnNeighbors_iff.mp hab.2.2 with ⟨i, hstep | hstep⟩
          · simp only [torusEdges, Finset.mem_biUnion, Finset.mem_image, Sym2.map_mk]
            refine ⟨emb a, Finset.mem_univ _, emb b, ?_, rfl⟩
            simp only [torusNeighbors, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
            refine ⟨i, Finset.mem_univ i, Or.inl ?_⟩
            ext j; dsimp [emb, proj, torusUnitStep]; rw [hstep]
            by_cases hj : j = i <;> simp [unitStep, hj]
          · simp only [torusEdges, Finset.mem_biUnion, Finset.mem_image, Sym2.map_mk]
            refine ⟨emb a, Finset.mem_univ _, emb b, ?_, rfl⟩
            simp only [torusNeighbors, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
            refine ⟨i, Finset.mem_univ i, Or.inr ?_⟩
            ext j; dsimp [emb, proj, torusUnitStep]; rw [hstep]
            by_cases hj : j = i <;> simp [unitStep, hj]
      let J_sub : Sym2 T → ℝ := fun e => if e ∈ E_emb then J_tor e else 0
      have hJ_tor_nn : ∀ e, 0 ≤ J_tor e := fun e => by
        induction e using Sym2.ind with
        | _ a b => simp only [J_tor, Sym2.lift_mk]; exact mul_nonneg (mul_nonneg (hβs_nn k) (abs_nonneg _)) (abs_nonneg _)
      have hgrif : isingExpect (torusEdges d (L k)) J_sub 0 (spinProd {proj x, proj y}) ≤
          isingExpect (torusEdges d (L k)) J_tor 0 (spinProd {proj x, proj y}) :=
        isingExpect_mono_coupling_field (torusEdges d (L k)) J_sub J_tor 0 0
          (fun e _ => by dsimp [J_sub]; split_ifs; exact hJ_tor_nn e; exact le_rfl)
          (fun e _ => by dsimp [J_sub]; split_ifs; exact le_rfl; exact hJ_tor_nn e)
          (fun _ => le_rfl) (fun _ => le_rfl) {proj x, proj y}
      have hsp_tor : spinProd ({proj x, proj y} : Finset T) =
          fun σ => isingSpin (σ (proj x)) * isingSpin (σ (proj y)) := by
        ext σ; simp [spinProd, Finset.prod_pair hpxy]
      rw [hsp_tor] at hgrif
      refine le_trans ?_ hgrif
      -- Factor out torus sites outside `Finset.univ.image emb`
      let S_img : Finset T := Finset.univ.image emb
      let invEmb : S_img → box (d := d) R := fun t => (Finset.mem_image.mp t.2).choose
      have hinvEmb_spec : ∀ t : S_img, emb (invEmb t) = t.1 :=
        fun t => (Finset.mem_image.mp t.2).choose_spec.2
      have hinvEmb_emb : ∀ z : box (d := d) R, invEmb ⟨emb z, Finset.mem_image_of_mem emb (Finset.mem_univ z)⟩ = z :=
        fun z => hemb_inj (hinvEmb_spec _)
      let split : (T → Bool) ≃ (box (d := d) R → Bool) × (↥(Finset.univ \ S_img) → Bool) :=
        { toFun := fun σ => (fun z => σ (emb z), fun w => σ w.1)
          invFun := fun p t => if ht : t ∈ S_img then p.1 (invEmb ⟨t, ht⟩)
            else p.2 ⟨t, Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, ht⟩⟩
          left_inv := fun σ => by
            ext t; by_cases ht : t ∈ S_img
            · simp [ht, hinvEmb_spec]
            · simp [ht]
          right_inv := fun ⟨σ₁, σ₂⟩ => by
            ext z
            · have hz : emb z ∈ S_img := Finset.mem_image_of_mem emb (Finset.mem_univ z)
              simp [hz, hinvEmb_emb]
            · have hz : z.1 ∉ S_img := (Finset.mem_sdiff.mp z.2).2
              simp [hz] }
      have hH_split : ∀ σ₁ σ₂,
          isingEnergy (torusEdges d (L k)) J_sub 0 (split.symm (σ₁, σ₂)) =
            isingEnergy (internalEdgesSub (box R)) (JΛ (βs k) (ampField u (torusToConfig s)) (box R)) 0 σ₁ := by
        intro σ₁ σ₂
        simp only [isingEnergy, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
        rw [← Finset.sum_subset hE_sub (fun e _ he => by simp [J_sub, he])]
        rw [Finset.sum_image (fun _ _ _ _ h => Sym2.map.injective hemb_inj h)]
        refine Finset.sum_congr rfl fun e he => ?_
        have hmem : Sym2.map emb e ∈ E_emb := Finset.mem_image_of_mem _ he
        simp only [J_sub, if_pos hmem]
        induction e using Sym2.ind with
        | _ a b =>
          have ha : emb a ∈ S_img := Finset.mem_image_of_mem emb (Finset.mem_univ a)
          have hb : emb b ∈ S_img := Finset.mem_image_of_mem emb (Finset.mem_univ b)
          simp [J_tor, JΛ, embeddedCoupling, ampField, torusToConfig, edgeSpin_mk, split,
            ha, hb, hinvEmb_emb, emb, proj]
      have hP_split : ∀ σ₁ σ₂,
          isingSpin (split.symm (σ₁, σ₂) (proj x)) * isingSpin (split.symm (σ₁, σ₂) (proj y)) =
            isingSpin (σ₁ ⟨x, hx⟩) * isingSpin (σ₁ ⟨y, hy⟩) := by
        intro σ₁ σ₂
        have hx' : proj x = emb ⟨x, hx⟩ := rfl
        have hy' : proj y = emb ⟨y, hy⟩ := rfl
        have hxm : emb ⟨x, hx⟩ ∈ S_img := Finset.mem_image_of_mem emb (Finset.mem_univ _)
        have hym : emb ⟨y, hy⟩ ∈ S_img := Finset.mem_image_of_mem emb (Finset.mem_univ _)
        simp [hx', hy', split, hxm, hym, hinvEmb_emb]
      have hcard_pos : (0 : ℝ) < (Fintype.card (↥(Finset.univ \ S_img) → Bool) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      simp only [freeTwoPointBox, dif_pos hx, dif_pos hy, freeTwoPoint]
      unfold isingExpect isingZ isingWeight
      rw [← Equiv.sum_comp split.symm, ← Equiv.sum_comp split.symm,
        Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [hH_split, hP_split, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      rw [mul_div_mul_left _ _ hcard_pos.ne']
  -- Step 2: Pass to `k → ∞` using uniform continuity of `Φ` on `[β-1, β+1] × (box R → Spin n)`
  have hlim_lhs : Tendsto (fun k =>
      ∫ ω, Φ (βs k, fun z : box (d := d) R => ω z.1) ∂(@periodicMeasure d n (L k) (hL_pos k) (βs k)))
      atTop (nhds (∫ ω, Φ (β, fun z : box (d := d) R => ω z.1) ∂μ)) := by
    have hloc_β := hloc (box R) (fun σ => Φ (β, σ))
      (hΦ_cont.comp (continuous_const.prodMk continuous_id))
    rw [Metric.tendsto_atTop] at hloc_β ⊢
    intro ε hε
    let K : Set (ℝ × (box (d := d) R → Spin n)) := Set.Icc (β - 1) (β + 1) ×ˢ Set.univ
    have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_univ
    have huc := hK_comp.uniformContinuousOn_of_continuous hΦ_cont.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    rcases huc (ε / 2) (half_pos hε) with ⟨δ, hδ, hδ_prop⟩
    rcases Metric.tendsto_atTop.mp hβs_tend (min 1 δ) (lt_min zero_lt_one hδ) with ⟨N₁, hN₁⟩
    rcases hloc_β (ε / 2) (half_pos hε) with ⟨N₂, hN₂⟩
    refine ⟨max N₁ N₂, fun k hk => ?_⟩
    letI : NeZero (L k) := hL_pos k
    have hk1 := hN₁ k (le_of_max_le_left hk)
    have hk2 := hN₂ k (le_of_max_le_right hk)
    have hdist_β : dist (βs k) β < min 1 δ := hk1
    have hmem_k : ∀ σ : box (d := d) R → Spin n, (βs k, σ) ∈ K := fun σ => by
      refine ⟨?_, Set.mem_univ σ⟩
      rw [Real.dist_eq, abs_lt] at hdist_β
      constructor <;> linarith [min_le_left (1 : ℝ) δ]
    have hmem_β : ∀ σ : box (d := d) R → Spin n, (β, σ) ∈ K := fun σ =>
      ⟨⟨by linarith, by linarith⟩, Set.mem_univ σ⟩
    have hpoint : ∀ ω : Config d n,
        |Φ (βs k, fun z : box (d := d) R => ω z.1) - Φ (β, fun z : box (d := d) R => ω z.1)| ≤ ε / 2 := by
      intro ω
      have hdk : dist (βs k, fun z : box (d := d) R => ω z.1) (β, fun z : box (d := d) R => ω z.1) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact lt_of_lt_of_le hdist_β (min_le_right 1 δ)
      exact (hδ_prop _ (hmem_k _) _ (hmem_β _) hdk).le
    have hint_k1 : Integrable (fun ω => Φ (βs k, fun z : box (d := d) R => ω z.1))
        (periodicMeasure d n (L k) (βs k)) :=
      (hΦ_cont.comp (continuous_const.prodMk (continuous_pi fun z => continuous_apply z.1))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_k2 : Integrable (fun ω => Φ (β, fun z : box (d := d) R => ω z.1))
        (periodicMeasure d n (L k) (βs k)) :=
      (hΦ_cont.comp (continuous_const.prodMk (continuous_pi fun z => continuous_apply z.1))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hdiff1 : dist
        (∫ ω, Φ (βs k, fun z : box (d := d) R => ω z.1) ∂(periodicMeasure d n (L k) (βs k)))
        (∫ ω, Φ (β, fun z : box (d := d) R => ω z.1) ∂(periodicMeasure d n (L k) (βs k))) ≤ ε / 2 := by
      rw [Real.dist_eq, ← integral_sub hint_k1 hint_k2]
      calc |∫ ω, (Φ (βs k, _) - Φ (β, _)) ∂(periodicMeasure d n (L k) (βs k))|
          ≤ ∫ ω, |Φ (βs k, _) - Φ (β, _)| ∂(periodicMeasure d n (L k) (βs k)) := abs_integral_le_integral_abs
        _ ≤ ∫ _ω, ε / 2 ∂(periodicMeasure d n (L k) (βs k)) :=
            integral_mono (hint_k1.sub hint_k2).abs (integrable_const _) hpoint
        _ = ε / 2 := by simp
    exact lt_of_le_of_lt (dist_triangle _ _ _) (by linarith)
  have hlim_rhs : Tendsto (fun k =>
      ∫ ω, spinDot u (ω x) * spinDot u (ω y) ∂(@periodicMeasure d n (L k) (hL_pos k) (βs k)))
      atTop (nhds (∫ ω, spinDot u (ω x) * spinDot u (ω y) ∂μ)) := by
    have hcont_xy : Continuous (fun σ : box (d := d) R → Spin n =>
        spinDot u (σ ⟨x, hx⟩) * spinDot u (σ ⟨y, hy⟩)) :=
      (continuous_spinDot.comp (continuous_const.prodMk (continuous_apply (⟨x, hx⟩ : box (d := d) R)))).mul
       (continuous_spinDot.comp (continuous_const.prodMk (continuous_apply (⟨y, hy⟩ : box (d := d) R))))
    exact hloc (box R) (fun σ => spinDot u (σ ⟨x, hx⟩) * spinDot u (σ ⟨y, hy⟩)) hcont_xy
  have hres := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs htorus_le
  simpa [hΦ_eq β] using hres

private lemma freeTwoPointLim_integral_le_spinDot
    (d n : ℕ) [NeZero n] (β : ℝ) (hβ : 0 < β)
    (μ : Measure (Config d n)) [IsProbabilityMeasure μ]
    (hper : IsPeriodicLimit d n β μ) (u : Spin n) (x y : Site d) :
    ∫ ω, ampField u ω x * ampField u ω y * freeTwoPointLim β (ampField u ω) x y ∂μ ≤
      ∫ ω, spinDot u (ω x) * spinDot u (ω y) ∂μ := by
  have hcont_box : ∀ R : ℕ, Continuous (fun ω : Config d n =>
      ampField u ω x * ampField u ω y * freeTwoPointBox β (ampField u ω) R x y) := by
    intro R
    by_cases hx : x ∈ box (d := d) R <;> by_cases hy : y ∈ box (d := d) R
    · simp only [freeTwoPointBox, dif_pos hx, dif_pos hy]
      unfold freeTwoPoint isingExpect isingZ isingWeight isingEnergy
      have hcont_H : ∀ σ : box (d := d) R → Bool, Continuous (fun ω : Config d n =>
          (∑ e ∈ internalEdgesSub (box R), JΛ β (ampField u ω) (box R) e * edgeSpin σ e) +
            ∑ v : box (d := d) R, (0 : ℝ) * isingSpin (σ v)) := by
        intro σ
        refine Continuous.add (continuous_finset_sum _ fun e _ => Continuous.mul ?_ continuous_const)
          continuous_const
        induction e using Sym2.ind with
        | _ a b =>
          simp only [JΛ, Sym2.map_mk, embeddedCoupling, Sym2.lift_mk, ampField]
          exact (continuous_const.mul
            (continuous_abs.comp (continuous_spinDot.comp (continuous_const.prodMk (continuous_apply a.1))))).mul
            (continuous_abs.comp (continuous_spinDot.comp (continuous_const.prodMk (continuous_apply b.1))))
      refine Continuous.mul
        ((continuous_abs.comp (continuous_spinDot.comp (continuous_const.prodMk (continuous_apply x)))).mul
         (continuous_abs.comp (continuous_spinDot.comp (continuous_const.prodMk (continuous_apply y)))))
        (Continuous.div
          (continuous_finset_sum _ fun σ _ => (Real.continuous_exp.comp (hcont_H σ)).mul continuous_const)
          (continuous_finset_sum _ fun σ _ => Real.continuous_exp.comp (hcont_H σ))
          (fun ω => (isingZ_pos _ _ _).ne'))
    all_goals simp [freeTwoPointBox, hx, hy, continuous_const]
  have hpt : ∀ ω : Config d n, Tendsto (fun R : ℕ =>
      ampField u ω x * ampField u ω y * freeTwoPointBox β (ampField u ω) R x y)
      atTop (nhds (ampField u ω x * ampField u ω y * freeTwoPointLim β (ampField u ω) x y)) :=
    fun ω => tendsto_const_nhds.mul (tendsto_freeTwoPointBox hβ.le (fun z => abs_nonneg _) x y)
  have hdom := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ : Config d n => (1 : ℝ))
    (fun R => (hcont_box R).aestronglyMeasurable)
    (integrable_const (1 : ℝ))
    (fun R => Filter.Eventually.of_forall fun ω => by
      simp only [ampField]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (abs_nonneg _), abs_of_nonneg (abs_nonneg _)]
      have h1 : |spinDot u (ω x)| ≤ 1 := abs_spinDot_le_one _ _
      have h2 : |spinDot u (ω y)| ≤ 1 := abs_spinDot_le_one _ _
      have h3 : |freeTwoPointBox β (ampField u ω) R x y| ≤ 1 := by
        unfold freeTwoPointBox
        split_ifs with hx hy
        · unfold freeTwoPoint
          exact abs_isingExpect_le _ _ _ _ 1 fun σ => by
            cases σ ⟨x, hx⟩ <;> cases σ ⟨y, hy⟩ <;> simp [isingSpin]
        · norm_num
        · norm_num
      have h12 : |spinDot u (ω x)| * |spinDot u (ω y)| ≤ 1 := by nlinarith [abs_nonneg (spinDot u (ω x)), abs_nonneg (spinDot u (ω y))]
      exact mul_le_one₀ h12 (abs_nonneg _) h3)
    (Filter.Eventually.of_forall hpt)
  refine le_of_tendsto hdom ?_
  filter_upwards [Filter.eventually_ge_atTop (max (linfNorm x) (linfNorm y))] with (R : ℕ) hR
  exact freeTwoPointBox_integral_le_spinDot d n β hβ μ hper u R x y
    (mem_box_iff.mpr (le_trans (le_max_left _ _) hR))
    (mem_box_iff.mpr (le_trans (le_max_right _ _) hR))

set_option maxHeartbeats 600000 in
private lemma vanishing_freeTwoPoint_avg
    (d n : ℕ) [NeZero n] (β : ℝ) (hβ : 0 < β)
    (μ : Measure (Config d n)) [IsProbabilityMeasure μ]
    (hper : IsPeriodicLimit d n β μ) (hvan : VanishingBlockSecondMoment μ) (u : Spin n) :
    Tendsto (fun L : ℕ =>
        ((box (d := d) L).card : ℝ)⁻¹ ^ 2 *
          ∑ x ∈ box (d := d) L, ∑ y ∈ box (d := d) L,
            ∫ ω, ampField u ω x * ampField u ω y * freeTwoPointLim β (ampField u ω) x y ∂μ)
      atTop (nhds 0) := by
  refine squeeze_zero (fun L => ?_) (fun L => ?_) hvan
  · refine mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_)
    refine integral_nonneg fun ω => mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ?_
    unfold freeTwoPointLim
    split_ifs
    · exact zero_le_one
    · exact spinProdFreeLim_nonneg hβ.le (fun _ => abs_nonneg _) {x, y}
  · calc
      ((box (d := d) L).card : ℝ)⁻¹ ^ 2 *
          ∑ x ∈ box (d := d) L, ∑ y ∈ box (d := d) L,
            ∫ ω, ampField u ω x * ampField u ω y * freeTwoPointLim β (ampField u ω) x y ∂μ
          ≤ ((box (d := d) L).card : ℝ)⁻¹ ^ 2 *
              ∑ x ∈ box (d := d) L, ∑ y ∈ box (d := d) L,
                ∫ ω, spinDot u (ω x) * spinDot u (ω y) ∂μ :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
                freeTwoPointLim_integral_le_spinDot d n β hβ μ hper u x y)
              (sq_nonneg _)
      _ = ∫ ω, (((box (d := d) L).card : ℝ)⁻¹ ^ 2 *
            ∑ x ∈ box (d := d) L, ∑ y ∈ box (d := d) L, spinDot u (ω x) * spinDot u (ω y)) ∂μ := by
            have hint_xy : ∀ x y : Site d, Integrable (fun ω : Config d n => spinDot u (ω x) * spinDot u (ω y)) μ :=
              fun x y =>
                Integrable.of_bound
                  (((continuous_spinDot.comp (continuous_const.prodMk (continuous_apply x))).mul
                    (continuous_spinDot.comp (continuous_const.prodMk (continuous_apply y)))).aestronglyMeasurable)
                  1 (Filter.Eventually.of_forall fun ω => by
                    rw [Real.norm_eq_abs, abs_mul]
                    exact mul_le_one₀ (abs_spinDot_le_one _ _) (abs_nonneg _) (abs_spinDot_le_one _ _))
            rw [integral_const_mul]
            congr 1
            rw [integral_finset_sum _ (fun x _ => integrable_finset_sum _ fun y _ => hint_xy x y)]
            refine Finset.sum_congr rfl fun x _ => (integral_finset_sum _ fun y _ => hint_xy x y).symm
      _ ≤ ∫ ω, ‖((box (d := d) L).card : ℝ)⁻¹ • ∑ x ∈ box (d := d) L, (ω x : Vec n)‖ ^ 2 ∂μ := by
            have hint_xy : ∀ x y : Site d, Integrable (fun ω : Config d n => spinDot u (ω x) * spinDot u (ω y)) μ :=
              fun x y =>
                Integrable.of_bound
                  (((continuous_spinDot.comp (continuous_const.prodMk (continuous_apply x))).mul
                    (continuous_spinDot.comp (continuous_const.prodMk (continuous_apply y)))).aestronglyMeasurable)
                  1 (Filter.Eventually.of_forall fun ω => by
                    rw [Real.norm_eq_abs, abs_mul]
                    exact mul_le_one₀ (abs_spinDot_le_one _ _) (abs_nonneg _) (abs_spinDot_le_one _ _))
            have hint_lhs : Integrable (fun ω : Config d n =>
                ((box (d := d) L).card : ℝ)⁻¹ ^ 2 *
                  ∑ x ∈ box (d := d) L, ∑ y ∈ box (d := d) L, spinDot u (ω x) * spinDot u (ω y)) μ :=
              (integrable_finset_sum _ fun x _ => integrable_finset_sum _ fun y _ => hint_xy x y).const_mul _
            have hint_rhs : Integrable (fun ω : Config d n =>
                ‖((box (d := d) L).card : ℝ)⁻¹ • ∑ x ∈ box (d := d) L, (ω x : Vec n)‖ ^ 2) μ := by
              have hmeas_s : Measurable (fun ω : Config d n => ∑ x ∈ box (d := d) L, (ω x : Vec n)) :=
                Finset.measurable_sum _ fun x _ =>
                  continuous_subtype_val.measurable.comp (measurable_pi_apply x)
              have hmeas_r : Measurable (fun ω : Config d n =>
                  ‖((box (d := d) L).card : ℝ)⁻¹ • ∑ x ∈ box (d := d) L, (ω x : Vec n)‖ ^ 2) :=
                ((hmeas_s.const_smul (((box (d := d) L).card : ℝ)⁻¹)).norm).pow_const 2
              refine Integrable.of_bound hmeas_r.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => ?_)
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
              have h1 : ‖((box (d := d) L).card : ℝ)⁻¹ • ∑ x ∈ box (d := d) L, (ω x : Vec n)‖ ≤ 1 := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
                calc ((box (d := d) L).card : ℝ)⁻¹ * ‖∑ x ∈ box (d := d) L, (ω x : Vec n)‖
                    ≤ ((box (d := d) L).card : ℝ)⁻¹ * ∑ x ∈ box (d := d) L, ‖(ω x : Vec n)‖ :=
                      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))
                  _ = ((box (d := d) L).card : ℝ)⁻¹ * (box (d := d) L).card := by
                      congr 1; simp [mem_sphere_zero_iff_norm.mp (ω _).2]
                  _ ≤ 1 := inv_mul_le_one
              nlinarith [norm_nonneg (((box (d := d) L).card : ℝ)⁻¹ • ∑ x ∈ box (d := d) L, (ω x : Vec n))]
            refine integral_mono hint_lhs hint_rhs fun ω => ?_
            have hsq : (((box (d := d) L).card : ℝ)⁻¹ ^ 2 *
                ∑ x ∈ box (d := d) L, ∑ y ∈ box (d := d) L, spinDot u (ω x) * spinDot u (ω y)) =
                (inner ℝ (u : Vec n) (((box (d := d) L).card : ℝ)⁻¹ • ∑ x ∈ box (d := d) L, (ω x : Vec n))) ^ 2 := by
              rw [real_inner_smul_right, inner_sum, mul_pow]
              congr 1
              rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum]
              rfl
            rw [hsq]
            have hcs := abs_real_inner_le_norm (u : Vec n)
              (((box (d := d) L).card : ℝ)⁻¹ • ∑ x ∈ box (d := d) L, (ω x : Vec n))
            rw [mem_sphere_zero_iff_norm.mp u.2, one_mul] at hcs
            have hsq_abs : (inner ℝ (u : Vec n) (((box (d := d) L).card : ℝ)⁻¹ • ∑ x ∈ box (d := d) L, (ω x : Vec n))) ^ 2 =
                |inner ℝ (u : Vec n) (((box (d := d) L).card : ℝ)⁻¹ • ∑ x ∈ box (d := d) L, (ω x : Vec n))| ^ 2 :=
              (sq_abs _).symm
            rw [hsq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hcs 2

/-! ### Section 7: Double-Current Limit Law `P_r`, Stationary Union `P̄`, and Elimination of Order -/

private lemma hasSum_exp_div_factorial (x : ℝ) :
    HasSum (fun k : ℕ => x ^ k / (Nat.factorial k : ℝ)) (Real.exp x) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x
  simpa [Real.exp_eq_exp_ℝ] using h

private lemma hasSum_currentWeight_all {α : Type*} [DecidableEq α]
    (E : Finset α) (f : α → ℝ) :
    HasSum (fun n : {n : α → ℕ // ∀ e ∉ E, n e = 0} =>
        ∏ e ∈ E, f e ^ (n.1 e) / (Nat.factorial (n.1 e) : ℝ))
      (∏ e ∈ E, Real.exp (f e)) ∧
    Summable (fun n : {n : α → ℕ // ∀ e ∉ E, n e = 0} =>
        ‖∏ e ∈ E, f e ^ (n.1 e) / (Nat.factorial (n.1 e) : ℝ)‖) := by
  induction E using Finset.induction_on with
  | empty =>
    have huniq : Unique {n : α → ℕ // ∀ e ∉ (∅ : Finset α), n e = 0} :=
      { default := ⟨0, fun _ _ => rfl⟩
        uniq := fun n => Subtype.ext (funext fun e => n.2 e (Finset.notMem_empty e)) }
    refine ⟨?_, ?_⟩
    · simp only [Finset.prod_empty]
      exact hasSum_unique _
    · exact Summable.of_finite
  | @insert a s ha ih =>
    let equiv : {n : α → ℕ // ∀ e ∉ insert a s, n e = 0} ≃
        ℕ × {m : α → ℕ // ∀ e ∉ s, m e = 0} :=
      { toFun := fun n => (n.1 a, ⟨Function.update n.1 a 0, fun e he => by
          by_cases hea : e = a
          · subst hea; simp
          · rw [Function.update_of_ne hea]
            exact n.2 e (by simp [hea, he])⟩)
        invFun := fun p => ⟨Function.update p.2.1 a p.1, fun e he => by
          simp only [Finset.mem_insert, not_or] at he
          rw [Function.update_of_ne he.1]
          exact p.2.2 e he.2⟩
        left_inv := fun n => by
          apply Subtype.ext; ext e
          by_cases hea : e = a
          · subst hea; simp
          · simp [Function.update_of_ne hea]
        right_inv := fun ⟨k, m⟩ => by
          refine Prod.ext (by simp) (Subtype.ext ?_)
          ext e
          by_cases hea : e = a
          · subst hea; simp [m.2 e ha]
          · simp [Function.update_of_ne hea] }
    have h1 := hasSum_exp_div_factorial (f a)
    have h1_abs := hasSum_exp_div_factorial |f a|
    have h1_norm : Summable (fun k : ℕ => ‖f a ^ k / (Nat.factorial k : ℝ)‖) := by
      refine h1_abs.summable.congr fun k => ?_
      rw [Real.norm_eq_abs, abs_div, abs_pow]
      rw [abs_of_nonneg (a := (Nat.factorial k : ℝ)) (Nat.cast_nonneg _)]
    have hterm : ∀ n : {n : α → ℕ // ∀ e ∉ insert a s, n e = 0},
        (∏ e ∈ insert a s, f e ^ (n.1 e) / (Nat.factorial (n.1 e) : ℝ)) =
          (f a ^ (equiv n).1 / (Nat.factorial (equiv n).1 : ℝ)) *
          (∏ e ∈ s, f e ^ ((equiv n).2.1 e) / (Nat.factorial ((equiv n).2.1 e) : ℝ)) := by
      intro n
      rw [Finset.prod_insert ha]
      congr 1
      refine Finset.prod_congr rfl fun e he => ?_
      have hea : e ≠ a := fun h => ha (h ▸ he)
      simp [equiv, Function.update_of_ne hea]
    have hprod_norm : Summable (fun p : ℕ × {m : α → ℕ // ∀ e ∉ s, m e = 0} =>
        ‖(f a ^ p.1 / (Nat.factorial p.1 : ℝ)) *
          (∏ e ∈ s, f e ^ (p.2.1 e) / (Nat.factorial (p.2.1 e) : ℝ))‖) := by
      have hsm := (h1_norm.mul_of_nonneg ih.2 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
      exact hsm.congr fun p => (norm_mul _ _).symm
    have hprod_sum : HasSum (fun p : ℕ × {m : α → ℕ // ∀ e ∉ s, m e = 0} =>
        (f a ^ p.1 / (Nat.factorial p.1 : ℝ)) *
          (∏ e ∈ s, f e ^ (p.2.1 e) / (Nat.factorial (p.2.1 e) : ℝ)))
        (Real.exp (f a) * ∏ e ∈ s, Real.exp (f e)) := by
      have hts := tsum_mul_tsum_of_summable_norm h1_norm ih.2
      rw [h1.tsum_eq, ih.1.tsum_eq] at hts
      have hs : Summable (fun p : ℕ × {m : α → ℕ // ∀ e ∉ s, m e = 0} =>
          (f a ^ p.1 / (Nat.factorial p.1 : ℝ)) *
            (∏ e ∈ s, f e ^ (p.2.1 e) / (Nat.factorial (p.2.1 e) : ℝ))) :=
        hprod_norm.of_norm
      rw [hts]
      exact hs.hasSum
    rw [Finset.prod_insert ha]
    refine ⟨?_, ?_⟩
    · have hcomp := equiv.hasSum_iff.mpr hprod_sum
      exact hcomp.congr_fun fun n => by dsimp only [Function.comp_def]; exact hterm n
    · have hcomp := hprod_norm.comp_injective equiv.injective
      exact hcomp.congr fun n => by dsimp only [Function.comp_def]; rw [hterm n]

private lemma prod_edgeSpin_pow_eq {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) (n : Sym2 V → ℕ) (σ : V → Bool) :
    (∏ e ∈ E, edgeSpin σ e ^ n e) = ∏ v : V, isingSpin (σ v) ^ currentDegree E n v := by
  induction E using Finset.induction_on with
  | empty =>
    simp [currentDegree]
  | @insert e s he ih =>
    rw [Finset.prod_insert he, ih (fun e' he' => hE e' (Finset.mem_insert_of_mem he'))]
    have hnd := hE e (Finset.mem_insert_self e s)
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by rwa [Sym2.mk_isDiag_iff] at hnd
      rw [edgeSpin_mk, mul_pow]
      have hdeg : ∀ w : V, currentDegree (insert s(u, v) s) n w =
          (if w ∈ s(u, v) then n s(u, v) else 0) + currentDegree s n w := fun w => by
        unfold currentDegree; rw [Finset.sum_insert he]
      simp_rw [hdeg, pow_add, Finset.prod_mul_distrib]
      congr 1
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u),
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
      have hrest : ∏ w ∈ (Finset.univ.erase u).erase v,
          isingSpin (σ w) ^ (if w ∈ s(u, v) then n s(u, v) else 0) = 1 := by
        refine Finset.prod_eq_one fun w hw => ?_
        have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
        have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
        have hnot : w ∉ s(u, v) := by simp [Sym2.mem_iff, hwu, hwv]
        simp [hnot]
      rw [hrest, mul_one]
      simp [Sym2.mem_mk_left, Sym2.mem_mk_right]

private lemma sum_prod_isingSpin_pow_eq {V : Type*} [Fintype V] [DecidableEq V] (m : V → ℕ) :
    (∑ σ : V → Bool, ∏ v : V, isingSpin (σ v) ^ m v) =
      if ∀ v : V, Even (m v) then (2 : ℝ) ^ Fintype.card V else 0 := by
  have h1 : (∑ σ : V → Bool, ∏ v : V, isingSpin (σ v) ^ m v) =
      ∏ v : V, (isingSpin true ^ m v + isingSpin false ^ m v) := by
    have h2 : (∏ v : V, ∑ b : Bool, isingSpin b ^ m v) = ∑ σ : V → Bool, ∏ v : V, isingSpin (σ v) ^ m v :=
      Fintype.prod_sum (fun v b => isingSpin b ^ m v)
    rw [← h2]
    refine Finset.prod_congr rfl fun v _ => by simp
  rw [h1]
  by_cases hall : ∀ v : V, Even (m v)
  · rw [if_pos hall]
    calc ∏ v : V, (isingSpin true ^ m v + isingSpin false ^ m v)
        = ∏ _v : V, (2 : ℝ) := Finset.prod_congr rfl fun v _ => by
            simp only [isingSpin, ↓reduceIte, Bool.false_eq_true, one_pow, (hall v).neg_one_pow]
            norm_num
      _ = (2 : ℝ) ^ Fintype.card V := by simp
  · rw [if_neg hall]
    push_neg at hall
    rcases hall with ⟨v₀, hv₀⟩
    refine Finset.prod_eq_zero (Finset.mem_univ v₀) ?_
    have hodd : Odd (m v₀) := Nat.not_even_iff_odd.mp hv₀
    simp only [isingSpin, ↓reduceIte, Bool.false_eq_true, one_pow, hodd.neg_one_pow]
    norm_num

private lemma tsum_sourceless_currentWeight {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hJ : ∀ e ∈ E, 0 ≤ J e) :
    Summable (fun n : {n : Sym2 V → ℕ // (∀ e ∉ E, n e = 0) ∧ currentSources E n = ∅} =>
        ‖currentWeight E J n.1‖) ∧
    (∑' n : {n : Sym2 V → ℕ // (∀ e ∉ E, n e = 0) ∧ currentSources E n = ∅},
        currentWeight E J n.1) =
      isingZ E J 0 / (2 : ℝ) ^ Fintype.card V := by
  let AllN := {n : Sym2 V → ℕ // ∀ e ∉ E, n e = 0}
  let SrcN := {n : Sym2 V → ℕ // (∀ e ∉ E, n e = 0) ∧ currentSources E n = ∅}
  have hall_sum := hasSum_currentWeight_all E J
  have hsrc_norm : Summable (fun n : SrcN => ‖currentWeight E J n.1‖) := by
    let emb : SrcN → AllN := fun n => ⟨n.1, n.2.1⟩
    have hinj : Function.Injective emb := fun a b h =>
      Subtype.ext (by exact congrArg (fun x : AllN => x.1) h)
    have hcomp := hall_sum.2.comp_injective hinj
    exact hcomp.congr fun n => rfl
  refine ⟨hsrc_norm, ?_⟩
  -- Expand `isingZ E J 0` using `hasSum_currentWeight_all` for each `σ`
  have hσ_sum : ∀ σ : V → Bool,
      HasSum (fun n : AllN => currentWeight E J n.1 * ∏ v : V, isingSpin (σ v) ^ currentDegree E n.1 v)
        (isingWeight E J 0 σ) := by
    intro σ
    have h1 := (hasSum_currentWeight_all E (fun e => J e * edgeSpin σ e)).1
    have hprod : (∏ e ∈ E, Real.exp (J e * edgeSpin σ e)) = isingWeight E J 0 σ := by
      unfold isingWeight isingEnergy
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      rw [Real.exp_sum]
    rw [hprod] at h1
    refine h1.congr_fun fun n => ?_
    unfold currentWeight
    rw [← prod_edgeSpin_pow_eq E hE n.1 σ, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => by rw [mul_pow, mul_div_right_comm]
  have hZ_sum : HasSum (fun n : AllN =>
      currentWeight E J n.1 * ∑ σ : V → Bool, ∏ v : V, isingSpin (σ v) ^ currentDegree E n.1 v)
      (isingZ E J 0) := by
    have h1 := hasSum_sum (s := (Finset.univ : Finset (V → Bool))) (fun σ _ => hσ_sum σ)
    refine h1.congr_fun fun n => by rw [Finset.mul_sum]
  have hZ_div : HasSum (fun n : AllN =>
      if currentSources E n.1 = ∅ then currentWeight E J n.1 else 0)
      (isingZ E J 0 / (2 : ℝ) ^ Fintype.card V) := by
    have h1 := hZ_sum.div_const ((2 : ℝ) ^ Fintype.card V)
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card V := by positivity
    refine h1.congr_fun fun n => ?_
    rw [sum_prod_isingSpin_pow_eq]
    have hiff : (∀ v : V, Even (currentDegree E n.1 v)) ↔ currentSources E n.1 = ∅ := by
      simp only [currentSources, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies,
        Nat.not_odd_iff_even]
    by_cases hc : currentSources E n.1 = ∅
    · rw [if_pos hc, if_pos (hiff.mpr hc), mul_div_cancel_right₀ _ h2pos.ne']
    · rw [if_neg hc, if_neg (mt hiff.mp hc), mul_zero, zero_div]
  rw [← hZ_div.tsum_eq]
  -- Compare `tsum` over `SrcN` with `tsum` over `AllN` of `if currentSources = ∅`
  let f : AllN → ℝ := fun n => if currentSources E n.1 = ∅ then currentWeight E J n.1 else 0
  let p : AllN → Prop := fun n => currentSources E n.1 = ∅
  let e : SrcN ≃ Subtype p :=
    { toFun := fun n => ⟨⟨n.1, n.2.1⟩, n.2.2⟩
      invFun := fun m => ⟨m.1.1, m.1.2, m.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hts : (∑' n : SrcN, currentWeight E J n.1) = ∑' m : Subtype p, f m.1 := by
    rw [← Equiv.tsum_eq e]
    congr 1; ext n; simp [e, f, n.2.2]
  rw [hts]
  exact tsum_subtype_eq_of_support_subset (fun n hn => by
    by_contra hp
    have hnp : ¬ currentSources E n.1 = ∅ := hp
    exact hn (by simp [f, hnp]))

private lemma ghostEdges_not_isDiag {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (h : V → ℝ) (hE : ∀ e ∈ E, ¬ e.IsDiag) :
    ∀ e ∈ ghostEdges E h, ¬ e.IsDiag := by
  intro e he
  simp only [ghostEdges, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and] at he
  rcases he with ⟨e', he', rfl⟩ | ⟨v, _, rfl⟩
  · induction e' using Sym2.ind with
    | _ u v =>
      intro hd
      apply hE s(u, v) he'
      rw [Sym2.map_mk, Sym2.mk_isDiag_iff] at hd
      rw [Sym2.mk_isDiag_iff]
      exact Option.some_injective V hd
  · rw [Sym2.mk_isDiag_iff]; exact (Option.some_ne_none v).symm

private lemma ghostCoupling_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (hh : ∀ v, 0 ≤ h v) :
    ∀ e ∈ ghostEdges E h, 0 ≤ ghostCoupling J h e := by
  intro e he
  simp only [ghostEdges, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and] at he
  rcases he with ⟨e', he', rfl⟩ | ⟨v, _, rfl⟩
  · induction e' using Sym2.ind with
    | _ u v => simpa [ghostCoupling] using hJ s(u, v) he'
  · simpa [ghostCoupling] using hh v

private lemma isingZ_ghostEdges_eq {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ) (hh : ∀ v, 0 ≤ h v) :
    isingZ (ghostEdges E h) (ghostCoupling J h) 0 = 2 * isingZ E J h := by
  let split : (GhostV V → Bool) ≃ Bool × (V → Bool) :=
    { toFun := fun σ => (σ none, fun v => σ (some v))
      invFun := fun p x => match x with | none => p.1 | some v => p.2 v
      left_inv := fun σ => by ext x; cases x <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hdisj : Disjoint (E.image (Sym2.map Option.some))
      ((Finset.univ.filter (fun v : V => 0 < h v)).image (fun v => s(none, some v))) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rcases Finset.mem_image.mp h1 with ⟨e', _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨v, _, hEq⟩
    induction e' using Sym2.ind with
    | _ a b =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at hEq
      rcases hEq with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  have hH : ∀ (b : Bool) (σ : V → Bool),
      isingEnergy (ghostEdges E h) (ghostCoupling J h) 0 (split.symm (b, σ)) =
        isingEnergy E J (if b then h else -h) σ := by
    intro b σ
    simp only [isingEnergy, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    unfold ghostEdges
    rw [Finset.sum_union hdisj,
      Finset.sum_image (fun _ _ _ _ heq => Sym2.map.injective (Option.some_injective V) heq),
      Finset.sum_image (fun v₁ _ v₂ _ heq => by
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h⟩ | ⟨h, _⟩
        · exact Option.some_injective V h
        · cases h)]
    congr 1
    · refine Finset.sum_congr rfl fun e _ => ?_
      induction e using Sym2.ind with
      | _ u v => simp [ghostCoupling, edgeSpin_mk, split]
    · rw [← Finset.sum_subset (Finset.filter_subset (fun v : V => 0 < h v) Finset.univ)]
      · refine Finset.sum_congr rfl fun v _ => ?_
        cases b <;> simp [ghostCoupling, edgeSpin_mk, split, isingSpin]
      · intro v _ hv
        have h0 : h v = 0 := le_antisymm (not_lt.mp (by simpa using hv)) (hh v)
        cases b <;> simp [h0]
  unfold isingZ
  rw [← Equiv.sum_comp split.symm, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, isingWeight, hH, ↓reduceIte, Bool.false_eq_true]
  have hneg : isingZ E J (-h) = isingZ E J h := by
    let flip : (V → Bool) ≃ (V → Bool) :=
      { toFun := fun σ v => !σ v
        invFun := fun σ v => !σ v
        left_inv := fun σ => by ext v; simp
        right_inv := fun σ => by ext v; simp }
    unfold isingZ
    rw [← Equiv.sum_comp flip]
    refine Finset.sum_congr rfl fun σ _ => ?_
    unfold isingWeight isingEnergy
    congr 1; congr 1
    · refine Finset.sum_congr rfl fun e _ => ?_
      induction e using Sym2.ind with
      | _ u v => simp [edgeSpin_mk, flip, isingSpin_not]
    · refine Finset.sum_congr rfl fun v _ => by simp [flip, isingSpin_not]
  change isingZ E J h + isingZ E J (-h) = 2 * isingZ E J h
  rw [hneg]; ring

private lemma doubleCurrent_vac_eq_isingZ_ratio {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hJ : ∀ e ∈ E, 0 < J e) (hh : ∀ v, 0 ≤ h v)
    (F : Finset (Sym2 V)) (hF : F ⊆ E) :
    doubleCurrentExpect E J h (fun U => if Disjoint U F then 1 else 0) =
      (isingZ (E \ F) J 0 / isingZ E J 0) * (isingZ (E \ F) J h / isingZ E J h) := by
  have hJ_nn : ∀ e ∈ E, 0 ≤ J e := fun e he => (hJ e he).le
  have hE_sdiff : ∀ e ∈ E \ F, ¬ e.IsDiag := fun e he => hE e (Finset.mem_sdiff.mp he).1
  have hJ_sdiff : ∀ e ∈ E \ F, 0 ≤ J e := fun e he => hJ_nn e (Finset.mem_sdiff.mp he).1
  have hS1 := tsum_sourceless_currentWeight E J hE hJ_nn
  have hS2 := tsum_sourceless_currentWeight (ghostEdges E h) (ghostCoupling J h)
    (ghostEdges_not_isDiag E h hE) (ghostCoupling_nonneg E J h hJ_nn hh)
  have hS1' := tsum_sourceless_currentWeight (E \ F) J hE_sdiff hJ_sdiff
  have hS2' := tsum_sourceless_currentWeight (ghostEdges (E \ F) h) (ghostCoupling J h)
    (ghostEdges_not_isDiag (E \ F) h hE_sdiff) (ghostCoupling_nonneg (E \ F) J h hJ_sdiff hh)
  have hcard_opt : (2 : ℝ) ^ Fintype.card (GhostV V) = 2 * (2 : ℝ) ^ Fintype.card V := by
    rw [Fintype.card_option, pow_succ, mul_comm]
  have hghost_val : (∑' n₂ : {n : Sym2 (GhostV V) → ℕ // (∀ e ∉ ghostEdges E h, n e = 0) ∧
      currentSources (ghostEdges E h) n = ∅},
      currentWeight (ghostEdges E h) (ghostCoupling J h) n₂.1) =
      isingZ E J h / (2 : ℝ) ^ Fintype.card V := by
    rw [hS2.2, isingZ_ghostEdges_eq E J h hh, hcard_opt, mul_div_mul_left _ _ two_ne_zero]
  have hghost_val' : (∑' n₂ : {n : Sym2 (GhostV V) → ℕ // (∀ e ∉ ghostEdges (E \ F) h, n e = 0) ∧
      currentSources (ghostEdges (E \ F) h) n = ∅},
      currentWeight (ghostEdges (E \ F) h) (ghostCoupling J h) n₂.1) =
      isingZ (E \ F) J h / (2 : ℝ) ^ Fintype.card V := by
    rw [hS2'.2, isingZ_ghostEdges_eq (E \ F) J h hh, hcard_opt, mul_div_mul_left _ _ two_ne_zero]
  have hden : (∑' (p : {n₁ : Sym2 V → ℕ // (∀ e ∉ E, n₁ e = 0) ∧ currentSources E n₁ = ∅} ×
      {n₂ : Sym2 (GhostV V) → ℕ // (∀ e ∉ ghostEdges E h, n₂ e = 0) ∧
        currentSources (ghostEdges E h) n₂ = ∅}),
      currentWeight E J p.1.1 * currentWeight (ghostEdges E h) (ghostCoupling J h) p.2.1) =
      (isingZ E J 0 / (2 : ℝ) ^ Fintype.card V) * (isingZ E J h / (2 : ℝ) ^ Fintype.card V) := by
    rw [← tsum_mul_tsum_of_summable_norm hS1.1 hS2.1, hS1.2, hghost_val]
  have hnum : (∑' (p : {n₁ : Sym2 V → ℕ // (∀ e ∉ E, n₁ e = 0) ∧ currentSources E n₁ = ∅} ×
      {n₂ : Sym2 (GhostV V) → ℕ // (∀ e ∉ ghostEdges E h, n₂ e = 0) ∧
        currentSources (ghostEdges E h) n₂ = ∅}),
      currentWeight E J p.1.1 * currentWeight (ghostEdges E h) (ghostCoupling J h) p.2.1 *
        (if Disjoint (unionInternalOccupied E p.1.1 p.2.1) F then 1 else 0)) =
      (isingZ (E \ F) J 0 / (2 : ℝ) ^ Fintype.card V) *
        (isingZ (E \ F) J h / (2 : ℝ) ^ Fintype.card V) := by
    let P1 := {n₁ : Sym2 V → ℕ // (∀ e ∉ E, n₁ e = 0) ∧ currentSources E n₁ = ∅}
    let P2 := {n₂ : Sym2 (GhostV V) → ℕ // (∀ e ∉ ghostEdges E h, n₂ e = 0) ∧
      currentSources (ghostEdges E h) n₂ = ∅}
    let Q1 := {n₁ : Sym2 V → ℕ // (∀ e ∉ E \ F, n₁ e = 0) ∧ currentSources (E \ F) n₁ = ∅}
    let Q2 := {n₂ : Sym2 (GhostV V) → ℕ // (∀ e ∉ ghostEdges (E \ F) h, n₂ e = 0) ∧
      currentSources (ghostEdges (E \ F) h) n₂ = ∅}
    have hdisj_iff : ∀ (n₁ : P1) (n₂ : P2),
        Disjoint (unionInternalOccupied E n₁.1 n₂.1) F ↔
          (∀ e ∈ F, n₁.1 e = 0) ∧ (∀ e ∈ F, n₂.1 (Sym2.map Option.some e) = 0) := by
      intro n₁ n₂
      simp only [Finset.disjoint_left, unionInternalOccupied, Finset.mem_filter, not_and]
      constructor
      · intro hd
        refine ⟨fun e he => ?_, fun e he => ?_⟩
        · by_contra hne
          exact hd (⟨hF he, Or.inl (Nat.pos_of_ne_zero hne)⟩) he
        · by_contra hne
          exact hd (⟨hF he, Or.inr (Nat.pos_of_ne_zero hne)⟩) he
      · rintro ⟨h1, h2⟩ e ⟨_, hpos | hpos⟩ heF
        · exact (hpos.ne' (h1 e heF))
        · exact (hpos.ne' (h2 e heF))
    have hghost_sdiff : ghostEdges (E \ F) h = ghostEdges E h \ F.image (Sym2.map Option.some) := by
      ext e
      simp only [ghostEdges, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨e', ⟨he'E, he'F⟩, rfl⟩ | ⟨v, hv, rfl⟩)
        · refine ⟨Or.inl ⟨e', he'E, rfl⟩, ?_⟩
          rintro ⟨e'', he''F, hEq⟩
          exact he'F ((Sym2.map.injective (Option.some_injective V) hEq) ▸ he''F)
        · refine ⟨Or.inr ⟨v, hv, rfl⟩, ?_⟩
          rintro ⟨e'', _, hEq⟩
          induction e'' using Sym2.ind with
          | _ a b =>
            simp only [Sym2.map_mk, Sym2.eq_iff] at hEq
            rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · cases h1
            · cases h2
      · rintro ⟨⟨e', he'E, rfl⟩ | ⟨v, hv, rfl⟩, hnot⟩
        · left
          refine ⟨e', ⟨he'E, fun he'F => hnot ⟨e', he'F, rfl⟩⟩, rfl⟩
        · exact Or.inr ⟨v, hv, rfl⟩
    let pred : P1 × P2 → Prop := fun p => Disjoint (unionInternalOccupied E p.1.1 p.2.1) F
    let emb : Q1 × Q2 ≃ Subtype pred :=
      { toFun := fun q =>
          have h1_zero : ∀ e ∉ E, q.1.1 e = 0 := fun e he => q.1.2.1 e (fun h => he (Finset.mem_sdiff.mp h).1)
          have h1_deg : ∀ v, currentDegree E q.1.1 v = currentDegree (E \ F) q.1.1 v := fun v => by
            unfold currentDegree
            symm
            refine Finset.sum_subset Finset.sdiff_subset fun e _ he => ?_
            simp [q.1.2.1 e he]
          have h1_src : currentSources E q.1.1 = ∅ := by
            simp only [currentSources, h1_deg]; exact q.1.2.2
          have h2_zero : ∀ e ∉ ghostEdges E h, q.2.1 e = 0 := fun e he =>
            q.2.2.1 e (by rw [hghost_sdiff]; intro h'; exact he (Finset.mem_sdiff.mp h').1)
          have h2_deg : ∀ v, currentDegree (ghostEdges E h) q.2.1 v =
              currentDegree (ghostEdges (E \ F) h) q.2.1 v := fun v => by
            unfold currentDegree
            symm
            refine Finset.sum_subset (by rw [hghost_sdiff]; exact Finset.sdiff_subset) fun e _ he => ?_
            simp [q.2.2.1 e he]
          have h2_src : currentSources (ghostEdges E h) q.2.1 = ∅ := by
            simp only [currentSources, h2_deg]; exact q.2.2.2
          ⟨(⟨q.1.1, h1_zero, h1_src⟩, ⟨q.2.1, h2_zero, h2_src⟩), by
            change Disjoint (unionInternalOccupied E q.1.1 q.2.1) F
            rw [hdisj_iff ⟨q.1.1, h1_zero, h1_src⟩ ⟨q.2.1, h2_zero, h2_src⟩]
            refine ⟨fun e heF => q.1.2.1 e (by simp [heF]), fun e heF => q.2.2.1 _ ?_⟩
            rw [hghost_sdiff]; simp [Finset.mem_image_of_mem _ heF]⟩
        invFun := fun p =>
          have hpair := (hdisj_iff p.1.1 p.1.2).mp p.2
          have h1_zero : ∀ e ∉ E \ F, p.1.1.1 e = 0 := fun e he => by
            by_cases heE : e ∈ E
            · exact hpair.1 e (by by_contra h; exact he (Finset.mem_sdiff.mpr ⟨heE, h⟩))
            · exact p.1.1.2.1 e heE
          have h1_deg : ∀ v, currentDegree (E \ F) p.1.1.1 v = currentDegree E p.1.1.1 v := fun v => by
            unfold currentDegree
            refine Finset.sum_subset Finset.sdiff_subset fun e _ he => ?_
            simp [h1_zero e he]
          have h1_src : currentSources (E \ F) p.1.1.1 = ∅ := by
            simp only [currentSources, h1_deg]; exact p.1.1.2.2
          have h2_zero : ∀ e ∉ ghostEdges (E \ F) h, p.1.2.1 e = 0 := fun e he => by
            rw [hghost_sdiff] at he
            by_cases heG : e ∈ ghostEdges E h
            · have heF : e ∈ F.image (Sym2.map Option.some) := by
                by_contra h; exact he (Finset.mem_sdiff.mpr ⟨heG, h⟩)
              rcases Finset.mem_image.mp heF with ⟨e', he'F, rfl⟩
              exact hpair.2 e' he'F
            · exact p.1.2.2.1 e heG
          have h2_deg : ∀ v, currentDegree (ghostEdges (E \ F) h) p.1.2.1 v =
              currentDegree (ghostEdges E h) p.1.2.1 v := fun v => by
            unfold currentDegree
            refine Finset.sum_subset (by rw [hghost_sdiff]; exact Finset.sdiff_subset) fun e _ he => ?_
            simp [h2_zero e he]
          have h2_src : currentSources (ghostEdges (E \ F) h) p.1.2.1 = ∅ := by
            simp only [currentSources, h2_deg]; exact p.1.2.2.2
          (⟨p.1.1.1, h1_zero, h1_src⟩, ⟨p.1.2.1, h2_zero, h2_src⟩)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    have hsupp := tsum_subtype_eq_of_support_subset (s := {p : P1 × P2 | pred p})
      (f := fun p : P1 × P2 => currentWeight E J p.1.1 *
        currentWeight (ghostEdges E h) (ghostCoupling J h) p.2.1 *
        (if pred p then 1 else 0))
      (fun p hp => by
        by_contra hnot
        have hnp : ¬ pred p := hnot
        exact hp (by simp [hnp]))
    rw [← hsupp]
    change (∑' x : Subtype pred, currentWeight E J x.1.1.1 *
        currentWeight (ghostEdges E h) (ghostCoupling J h) x.1.2.1 *
        (if pred x.1 then 1 else 0)) = _
    rw [← Equiv.tsum_eq emb]
    have hterm_eq : ∀ q : Q1 × Q2,
        currentWeight E J (emb q).1.1.1 *
          currentWeight (ghostEdges E h) (ghostCoupling J h) (emb q).1.2.1 *
          (if pred (emb q).1 then 1 else 0) =
        currentWeight (E \ F) J q.1.1 *
          currentWeight (ghostEdges (E \ F) h) (ghostCoupling J h) q.2.1 := by
      intro q
      rw [if_pos (emb q).2, mul_one]
      have hw1 : currentWeight E J q.1.1 = currentWeight (E \ F) J q.1.1 := by
        unfold currentWeight
        symm
        refine Finset.prod_subset Finset.sdiff_subset fun e _ he => ?_
        simp [q.1.2.1 e he]
      have hw2 : currentWeight (ghostEdges E h) (ghostCoupling J h) q.2.1 =
          currentWeight (ghostEdges (E \ F) h) (ghostCoupling J h) q.2.1 := by
        unfold currentWeight
        symm
        refine Finset.prod_subset (by rw [hghost_sdiff]; exact Finset.sdiff_subset) fun e _ he => ?_
        simp [q.2.2.1 e he]
      exact congrArg₂ (· * ·) hw1 hw2
    simp_rw [hterm_eq]
    rw [← tsum_mul_tsum_of_summable_norm hS1'.1 hS2'.1, hS1'.2, hghost_val']
  unfold doubleCurrentExpect
  rw [hnum, hden]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card V := by positivity
  have hZ0 : isingZ E J 0 ≠ 0 := (isingZ_pos E J 0).ne'
  have hZh : isingZ E J h ≠ 0 := (isingZ_pos E J h).ne'
  field_simp [h2pos.ne', hZ0, hZh]

private lemma isingZ_sdiff_div_eq_expect {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ) (F : Finset (Sym2 V)) (hF : F ⊆ E) :
    isingZ (E \ F) J h / isingZ E J h =
      isingExpect E J h (fun σ => ∏ e ∈ F, (Real.cosh (J e) - Real.sinh (J e) * edgeSpin σ e)) := by
  unfold isingExpect isingZ isingWeight
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hexp_prod : (∏ e ∈ F, (Real.cosh (J e) - Real.sinh (J e) * edgeSpin σ e)) =
      Real.exp (- ∑ e ∈ F, J e * edgeSpin σ e) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun e _ => ?_
    induction e using Sym2.ind with
    | _ u v =>
      rw [edgeSpin_mk]
      cases σ u <;> cases σ v <;> simp [isingSpin, Real.cosh_eq, Real.sinh_eq] <;> ring
  dsimp only
  rw [hexp_prod, ← Real.exp_add]
  congr 1
  unfold isingEnergy
  have hs := Finset.sum_sdiff hF (f := fun e => J e * edgeSpin σ e)
  linarith

private lemma prod_edgeSpin_eq_spinProd {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset (Sym2 V)) (hS : ∀ e ∈ S, ¬ e.IsDiag) :
    ∃ A : Finset V, ∀ σ : V → Bool, (∏ e ∈ S, edgeSpin σ e) = spinProd A σ := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, fun _ => by simp [spinProd]⟩
  | @insert e s he ih =>
    rcases ih (fun e' he' => hS e' (Finset.mem_insert_of_mem he')) with ⟨A, hA⟩
    have hnd := hS e (Finset.mem_insert_self e s)
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by rwa [Sym2.mk_isDiag_iff] at hnd
      refine ⟨symmDiff {u, v} A, fun σ => ?_⟩
      rw [Finset.prod_insert he, hA σ, edgeSpin_eq_spinProd, if_neg huv, spinProd_mul]

private def bondEdge {d : ℕ} (b : LatticeBond d) : Sym2 (Site d) :=
  s(b.1, b.1 + unitStep b.2)

private lemma bondEdge_injective {d : ℕ} : Function.Injective (bondEdge (d := d)) := by
  intro ⟨x₁, i₁⟩ ⟨x₂, i₂⟩ h
  simp only [bondEdge, Sym2.eq_iff] at h
  rcases h with ⟨hx, hstep⟩ | ⟨h1, h2⟩
  · subst hx
    have hu : unitStep i₁ = unitStep i₂ := add_left_cancel hstep
    have hi : i₁ = i₂ := by
      by_contra hne
      have := congrFun hu i₁
      simp [unitStep, hne] at this
    subst hi; rfl
  · exfalso
    have hadd : x₁ = x₁ + unitStep i₁ + unitStep i₂ := by
      calc x₁ = x₂ + unitStep i₂ := h1
        _ = x₁ + unitStep i₁ + unitStep i₂ := by rw [← h2]
    have hi := congrFun hadd i₁
    by_cases heq : i₁ = i₂
    · subst heq; simp [unitStep] at hi; omega
    · simp [unitStep, heq] at hi

private def toBondConfig {d : ℕ} (L : ℕ) (U : Finset (Sym2 (box (d := d) L))) : BondConfig d :=
  fun b => decide (bondEdge b ∈ U.image (Sym2.map Subtype.val))

private def doubleCurrentMeasureBox {d : ℕ} (β : ℝ) (r : Site d → ℝ) (L : ℕ) :
    Measure (BondConfig d) :=
  let E := internalEdgesSub (box (d := d) L)
  let J := JΛ β r (box (d := d) L)
  let h := plusField β r (box (d := d) L)
  ∑ U ∈ E.powerset,
    ENNReal.ofReal (doubleCurrentExpect E J h (fun U' => if U' = U then 1 else 0)) •
      Measure.dirac (toBondConfig L U)

private lemma doubleCurrentExpect_linear_sum {V ι : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hJ : ∀ e ∈ E, 0 < J e) (hh : ∀ v, 0 ≤ h v)
    (s : Finset ι) (F : ι → Finset (Sym2 V) → ℝ) :
    doubleCurrentExpect E J h (fun U => ∑ i ∈ s, F i U) =
      ∑ i ∈ s, doubleCurrentExpect E J h (F i) := by
  have hJ_nn : ∀ e ∈ E, 0 ≤ J e := fun e he => (hJ e he).le
  have hS1 := tsum_sourceless_currentWeight E J hE hJ_nn
  have hS2 := tsum_sourceless_currentWeight (ghostEdges E h) (ghostCoupling J h)
    (ghostEdges_not_isDiag E h hE) (ghostCoupling_nonneg E J h hJ_nn hh)
  have hprod_sum : Summable (fun p :
      {n₁ : Sym2 V → ℕ // (∀ e ∉ E, n₁ e = 0) ∧ currentSources E n₁ = ∅} ×
      {n₂ : Sym2 (GhostV V) → ℕ // (∀ e ∉ ghostEdges E h, n₂ e = 0) ∧
        currentSources (ghostEdges E h) n₂ = ∅} =>
      currentWeight E J p.1.1 * currentWeight (ghostEdges E h) (ghostCoupling J h) p.2.1) := by
    have hnorm := (hS1.1.mul_of_nonneg hS2.1 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
    exact (hnorm.congr fun p => (norm_mul _ _).symm).of_norm
  have hF_sum : ∀ i ∈ s, Summable (fun p :
      {n₁ : Sym2 V → ℕ // (∀ e ∉ E, n₁ e = 0) ∧ currentSources E n₁ = ∅} ×
      {n₂ : Sym2 (GhostV V) → ℕ // (∀ e ∉ ghostEdges E h, n₂ e = 0) ∧
        currentSources (ghostEdges E h) n₂ = ∅} =>
      currentWeight E J p.1.1 * currentWeight (ghostEdges E h) (ghostCoupling J h) p.2.1 *
        F i (unionInternalOccupied E p.1.1 p.2.1)) := by
    intro i _
    obtain ⟨M, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ U ∈ E.powerset, |F i U| ≤ M := by
      refine ⟨∑ U ∈ E.powerset, |F i U|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun U hU =>
        Finset.single_le_sum (f := fun U' => |F i U'|) (fun _ _ => abs_nonneg _) hU⟩
    refine Summable.of_norm_bounded (hprod_sum.mul_right M) fun p => ?_
    have hU : unionInternalOccupied E p.1.1 p.2.1 ∈ E.powerset :=
      Finset.mem_powerset.mpr (Finset.filter_subset _ E)
    have hw1 : 0 ≤ currentWeight E J p.1.1 := Finset.prod_nonneg fun e he =>
      div_nonneg (pow_nonneg (hJ_nn e he) _) (Nat.cast_nonneg _)
    have hw2 : 0 ≤ currentWeight (ghostEdges E h) (ghostCoupling J h) p.2.1 :=
      Finset.prod_nonneg fun e he =>
        div_nonneg (pow_nonneg (ghostCoupling_nonneg E J h hJ_nn hh e he) _) (Nat.cast_nonneg _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hw1 hw2)]
    exact mul_le_mul_of_nonneg_left (hM.2 _ hU) (mul_nonneg hw1 hw2)
  unfold doubleCurrentExpect
  rw [← Finset.sum_div]
  congr 1
  simp_rw [Finset.mul_sum]
  exact Summable.tsum_finsetSum hF_sum

private lemma doubleCurrentExpect_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hJ : ∀ e ∈ E, 0 < J e) (hh : ∀ v, 0 ≤ h v)
    (F : Finset (Sym2 V) → ℝ) (hF : ∀ U, 0 ≤ F U) :
    0 ≤ doubleCurrentExpect E J h F := by
  have hJ_nn : ∀ e ∈ E, 0 ≤ J e := fun e he => (hJ e he).le
  have hS1 := tsum_sourceless_currentWeight E J hE hJ_nn
  have hS2 := tsum_sourceless_currentWeight (ghostEdges E h) (ghostCoupling J h)
    (ghostEdges_not_isDiag E h hE) (ghostCoupling_nonneg E J h hJ_nn hh)
  unfold doubleCurrentExpect
  refine div_nonneg (tsum_nonneg fun p => ?_) (tsum_nonneg fun p => ?_)
  · have hw1 : 0 ≤ currentWeight E J p.1.1 := Finset.prod_nonneg fun e he =>
      div_nonneg (pow_nonneg (hJ_nn e he) _) (Nat.cast_nonneg _)
    have hw2 : 0 ≤ currentWeight (ghostEdges E h) (ghostCoupling J h) p.2.1 :=
      Finset.prod_nonneg fun e he =>
        div_nonneg (pow_nonneg (ghostCoupling_nonneg E J h hJ_nn hh e he) _) (Nat.cast_nonneg _)
    exact mul_nonneg (mul_nonneg hw1 hw2) (hF _)
  · have hw1 : 0 ≤ currentWeight E J p.1.1 := Finset.prod_nonneg fun e he =>
      div_nonneg (pow_nonneg (hJ_nn e he) _) (Nat.cast_nonneg _)
    have hw2 : 0 ≤ currentWeight (ghostEdges E h) (ghostCoupling J h) p.2.1 :=
      Finset.prod_nonneg fun e he =>
        div_nonneg (pow_nonneg (ghostCoupling_nonneg E J h hJ_nn hh e he) _) (Nat.cast_nonneg _)
    exact mul_nonneg hw1 hw2

private lemma doubleCurrentMeasureBox_apply_real {d : ℕ} {β : ℝ} {r : Site d → ℝ}
    (hβ : 0 < β) (hr : ∀ x, 0 < r x) (L : ℕ) (A : Set (BondConfig d)) (hA : MeasurableSet A) :
    (doubleCurrentMeasureBox β r L A).toReal =
      doubleCurrentExpect (internalEdgesSub (box L)) (JΛ β r (box L)) (plusField β r (box L))
        (fun U => if toBondConfig L U ∈ A then 1 else 0) := by
  let E := internalEdgesSub (box (d := d) L)
  let J := JΛ β r (box (d := d) L)
  let h := plusField β r (box (d := d) L)
  have hE : ∀ e ∈ E, ¬ e.IsDiag := fun e he => not_isDiag_of_mem_internalEdgesSub he
  have hJ : ∀ e ∈ E, 0 < J e := fun e _ => JΛ_pos hβ hr _ e
  have hh : ∀ v, 0 ≤ h v := plusField_nonneg hβ.le (fun x => (hr x).le) _
  have hnn : ∀ U ∈ E.powerset, 0 ≤ doubleCurrentExpect E J h (fun U' => if U' = U then 1 else 0) :=
    fun U _ => doubleCurrentExpect_nonneg E J h hE hJ hh _ (fun _ => by split_ifs <;> norm_num)
  unfold doubleCurrentMeasureBox
  simp only [Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hA]
  have hfin : ∀ U ∈ E.powerset,
      ENNReal.ofReal (doubleCurrentExpect E J h (fun U' => if U' = U then 1 else 0)) *
        A.indicator 1 (toBondConfig L U) ≠ ∞ := fun U _ =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by
      by_cases hmem : toBondConfig L U ∈ A <;> simp [hmem])
  rw [ENNReal.toReal_sum hfin]
  have hterm : ∀ U ∈ E.powerset,
      (ENNReal.ofReal (doubleCurrentExpect E J h (fun U' => if U' = U then 1 else 0)) *
        A.indicator 1 (toBondConfig L U)).toReal =
      doubleCurrentExpect E J h (fun U' => if U' = U then (if toBondConfig L U ∈ A then 1 else 0) else 0) := by
    intro U hU
    by_cases hmem : toBondConfig L U ∈ A
    · simp only [Set.indicator_of_mem hmem, Pi.one_apply, mul_one,
        ENNReal.toReal_ofReal (hnn U hU), if_pos hmem]
    · simp only [Set.indicator_of_notMem hmem, mul_zero, ENNReal.toReal_zero, if_neg hmem,
        ite_self]
      unfold doubleCurrentExpect; simp
  rw [Finset.sum_congr rfl hterm, ← doubleCurrentExpect_linear_sum E J h hE hJ hh]
  unfold doubleCurrentExpect
  congr 1
  refine tsum_congr fun p => ?_
  congr 1
  have hU : unionInternalOccupied E p.1.1 p.2.1 ∈ E.powerset :=
    Finset.mem_powerset.mpr (Finset.filter_subset _ E)
  dsimp only
  rw [Finset.sum_eq_single (unionInternalOccupied E p.1.1 p.2.1)]
  · simp; rfl
  · intro U _ hne; simp [hne.symm]
  · intro hnot; exact (hnot hU).elim

private lemma doubleCurrentMeasureBox_isProbabilityMeasure {d : ℕ} {β : ℝ} {r : Site d → ℝ}
    (hβ : 0 < β) (hr : ∀ x, 0 < r x) (L : ℕ) :
    IsProbabilityMeasure (doubleCurrentMeasureBox β r L) := by
  let E := internalEdgesSub (box (d := d) L)
  let J := JΛ β r (box (d := d) L)
  let h := plusField β r (box (d := d) L)
  have hE : ∀ e ∈ E, ¬ e.IsDiag := fun e he => not_isDiag_of_mem_internalEdgesSub he
  have hJ : ∀ e ∈ E, 0 < J e := fun e _ => JΛ_pos hβ hr _ e
  have hh : ∀ v, 0 ≤ h v := plusField_nonneg hβ.le (fun x => (hr x).le) _
  have hreal : (doubleCurrentMeasureBox β r L Set.univ).toReal = 1 := by
    rw [doubleCurrentMeasureBox_apply_real hβ hr L Set.univ MeasurableSet.univ]
    have h1 := doubleCurrent_vac_eq_isingZ_ratio E J h hE hJ hh ∅ (Finset.empty_subset E)
    simp only [Finset.disjoint_empty_right, ↓reduceIte, Finset.sdiff_empty,
      div_self (isingZ_pos E J 0).ne', div_self (isingZ_pos E J h).ne', mul_one] at h1
    simpa using h1
  have hne_top : doubleCurrentMeasureBox β r L Set.univ ≠ ∞ := by
    unfold doubleCurrentMeasureBox
    simp only [Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    exact ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top
  refine ⟨?_⟩
  rw [← ENNReal.ofReal_toReal hne_top, hreal, ENNReal.ofReal_one]

set_option maxHeartbeats 600000 in
private lemma spinProd_shift_lim {d : ℕ} (β : ℝ) (hβ : 0 ≤ β) (r : Site d → ℝ) (hr : ∀ x, 0 ≤ r x)
    (z : Site d) (A : Finset (Site d)) :
    spinProdFreeLim β (shiftAmp z r) A = spinProdFreeLim β r (A.image (· + z)) ∧
    spinProdPlusLim β (shiftAmp z r) A = spinProdPlusLim β r (A.image (· + z)) := by
  -- Box sandwich: `box (L - |z|) ⊆ shiftedBox z L ⊆ box (L + |z|)`
  have hshift_free : ∀ (L : ℕ) (hAL : A ⊆ box (d := d) L),
      spinProdFreeBox β (shiftAmp z r) L A =
        isingExpect (internalEdgesSub (shiftedBox z L)) (JΛ β r (shiftedBox z L)) 0
          (spinProd ((A.image (· + z)).attach.image fun x => ⟨x.1, by
            rcases Finset.mem_image.mp x.2 with ⟨a, ha, hEq⟩
            exact Finset.mem_image.mpr ⟨a, hAL ha, (add_comm z a).trans hEq⟩⟩)) := by
    intro L hAL
    simp only [spinProdFreeBox, dif_pos hAL]
    let tr : box (d := d) L ≃ shiftedBox z L :=
      { toFun := fun x => ⟨z + x.1, Finset.mem_image_of_mem _ x.2⟩
        invFun := fun y => ⟨y.1 - z, by
          rcases Finset.mem_image.mp y.2 with ⟨a, ha, hEq⟩
          have : y.1 - z = a := by rw [← hEq, add_sub_cancel_left]
          rwa [this]⟩
        left_inv := fun x => Subtype.ext (add_sub_cancel_left z x.1)
        right_inv := fun y => Subtype.ext (add_sub_cancel z y.1) }
    let reidx : (box (d := d) L → Bool) ≃ (shiftedBox z L → Bool) :=
      Equiv.arrowCongr tr (Equiv.refl Bool)
    have hE_img : (internalEdgesSub (box L)).image (Sym2.map tr) = internalEdgesSub (shiftedBox z L) := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Finset.mem_image, mem_internalEdgesSub_iff, Sym2.map_mk, mem_internalEdges_iff_nn]
        constructor
        · rintro ⟨e', he', hEq⟩
          induction e' using Sym2.ind with
          | _ u v =>
            simp only [Sym2.map_mk, Sym2.eq_iff] at hEq
            have hnn : v.1 ∈ nnNeighbors u.1 := (mem_internalEdges_iff_nn.mp he').2.2
            have hnn_tr : (z + v.1) ∈ nnNeighbors (z + u.1) := by
              rw [mem_nnNeighbors_iff] at hnn ⊢
              rcases hnn with ⟨i, h | h⟩
              · exact ⟨i, Or.inl (by rw [h]; abel)⟩
              · exact ⟨i, Or.inr (by rw [h]; abel)⟩
            rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have ha' : a.1 = z + u.1 := congrArg Subtype.val h1.symm
              have hb' : b.1 = z + v.1 := congrArg Subtype.val h2.symm
              exact ⟨a.2, b.2, ha' ▸ hb' ▸ hnn_tr⟩
            · have ha' : a.1 = z + v.1 := congrArg Subtype.val h2.symm
              have hb' : b.1 = z + u.1 := congrArg Subtype.val h1.symm
              exact ⟨a.2, b.2, ha' ▸ hb' ▸ mem_nnNeighbors_comm.mp hnn_tr⟩
        · rintro ⟨_, _, hnn⟩
          refine ⟨s(tr.symm a, tr.symm b), ?_, by simp⟩
          rw [Sym2.map_mk, mem_internalEdges_iff_nn]
          refine ⟨(tr.symm a).2, (tr.symm b).2, ?_⟩
          rw [mem_nnNeighbors_iff] at hnn ⊢
          rcases hnn with ⟨i, h | h⟩
          · exact ⟨i, Or.inl (by dsimp [tr]; rw [h]; abel)⟩
          · exact ⟨i, Or.inr (by dsimp [tr]; rw [h]; abel)⟩
    have hH : ∀ σ : box (d := d) L → Bool,
        isingEnergy (internalEdgesSub (shiftedBox z L)) (JΛ β r (shiftedBox z L)) 0 (reidx σ) =
          isingEnergy (internalEdgesSub (box L)) (JΛ β (shiftAmp z r) (box L)) 0 σ := by
      intro σ
      simp only [isingEnergy, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      rw [← hE_img, Finset.sum_image (fun _ _ _ _ h => Sym2.map.injective tr.injective h)]
      refine Finset.sum_congr rfl fun e _ => ?_
      induction e using Sym2.ind with
      | _ u v =>
        simp [JΛ, embeddedCoupling, shiftAmp, edgeSpin_mk, reidx, tr, add_comm z]
    have hP : ∀ σ : box (d := d) L → Bool,
        spinProd ((A.image (· + z)).attach.image fun x => (⟨x.1, by
          rcases Finset.mem_image.mp x.2 with ⟨a, ha, hEq⟩
          exact Finset.mem_image.mpr ⟨a, hAL ha, (add_comm z a).trans hEq⟩⟩ : shiftedBox z L)) (reidx σ) =
        spinProd (A.attach.image fun x => (⟨x.1, hAL x.2⟩ : box (d := d) L)) σ := by
      intro σ
      unfold spinProd
      rw [Finset.prod_image (g := fun x : A.image (· + z) => (⟨x.1, by
            rcases Finset.mem_image.mp x.2 with ⟨a, ha, hEq⟩
            exact Finset.mem_image.mpr ⟨a, hAL ha, (add_comm z a).trans hEq⟩⟩ : shiftedBox z L))
          (fun _ _ _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h)),
        Finset.prod_image (g := fun x : A => (⟨x.1, hAL x.2⟩ : box (d := d) L))
          (fun _ _ _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))]
      have hrew1 : ∀ x : A.image (· + z),
          isingSpin (reidx σ ⟨x.1, by
            rcases Finset.mem_image.mp x.2 with ⟨a, ha, hEq⟩
            exact Finset.mem_image.mpr ⟨a, hAL ha, (add_comm z a).trans hEq⟩⟩) =
          isingSpin (if hx : x.1 ∈ shiftedBox z L then reidx σ ⟨x.1, hx⟩ else false) :=
        fun x => by
          have hx : x.1 ∈ shiftedBox z L := by
            rcases Finset.mem_image.mp x.2 with ⟨a, ha, hEq⟩
            exact Finset.mem_image.mpr ⟨a, hAL ha, (add_comm z a).trans hEq⟩
          simp [hx]
      have hrew2 : ∀ x : A,
          isingSpin (σ ⟨x.1, hAL x.2⟩) =
          isingSpin (if hx : x.1 ∈ box (d := d) L then σ ⟨x.1, hx⟩ else false) :=
        fun x => by simp [hAL x.2]
      calc (∏ x ∈ (A.image (· + z)).attach, isingSpin (reidx σ ⟨x.1, _⟩))
          = ∏ x ∈ (A.image (· + z)).attach, isingSpin (if hx : x.1 ∈ shiftedBox z L then reidx σ ⟨x.1, hx⟩ else false) :=
            Finset.prod_congr rfl fun x _ => hrew1 x
        _ = ∏ x ∈ A.image (· + z), isingSpin (if hx : x ∈ shiftedBox z L then reidx σ ⟨x, hx⟩ else false) :=
            Finset.prod_attach (A.image (· + z)) (fun x => isingSpin (if hx : x ∈ shiftedBox z L then reidx σ ⟨x, hx⟩ else false))
        _ = ∏ a ∈ A, isingSpin (if hx : a + z ∈ shiftedBox z L then reidx σ ⟨a + z, hx⟩ else false) :=
            Finset.prod_image (fun _ _ _ _ h => add_right_cancel h)
        _ = ∏ a ∈ A, isingSpin (if hx : a ∈ box (d := d) L then σ ⟨a, hx⟩ else false) := by
            refine Finset.prod_congr rfl fun a ha => ?_
            have hx1 : a + z ∈ shiftedBox z L := Finset.mem_image.mpr ⟨a, hAL ha, add_comm z a⟩
            have h1 : tr.symm ⟨a + z, hx1⟩ = ⟨a, hAL ha⟩ := by apply Subtype.ext; dsimp [tr]; abel
            simp [hx1, hAL ha, reidx, h1]
        _ = ∏ x ∈ A.attach, isingSpin (if hx : x.1 ∈ box (d := d) L then σ ⟨x.1, hx⟩ else false) :=
            (Finset.prod_attach A _).symm
        _ = ∏ x ∈ A.attach, isingSpin (σ ⟨x.1, hAL x.2⟩) :=
            Finset.prod_congr rfl fun x _ => (hrew2 x).symm
    unfold isingExpect isingZ isingWeight
    rw [← Equiv.sum_comp reidx, ← Equiv.sum_comp reidx]
    simp_rw [hH, hP]
  have hshift_plus : ∀ L : ℕ, A ⊆ box (d := d) L →
      spinProdPlusBox β (shiftAmp z r) L A =
        ∫ σ, signProd (A.image (· + z)) σ ∂(signGibbsKernel β r (shiftedBox z L) (fun _ => true)) := by
    intro L hAL
    have hAz : A.image (· + z) ⊆ shiftedBox z L := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩
      exact Finset.mem_image.mpr ⟨a, hAL ha, add_comm z a⟩
    rw [spinProdPlusBox_eq_isingExpect β (shiftAmp z r) hAL,
      integral_signGibbsKernel_eq_isingExpect, boundaryField_true]
    simp_rw [signProd_glue_of_subset hAz]
    let tr : box (d := d) L ≃ shiftedBox z L :=
      { toFun := fun x => ⟨z + x.1, Finset.mem_image_of_mem _ x.2⟩
        invFun := fun y => ⟨y.1 - z, by
          rcases Finset.mem_image.mp y.2 with ⟨a, ha, hEq⟩
          have : y.1 - z = a := by rw [← hEq, add_sub_cancel_left]
          rwa [this]⟩
        left_inv := fun x => Subtype.ext (add_sub_cancel_left z x.1)
        right_inv := fun y => Subtype.ext (add_sub_cancel z y.1) }
    let reidx : (box (d := d) L → Bool) ≃ (shiftedBox z L → Bool) :=
      Equiv.arrowCongr tr (Equiv.refl Bool)
    have hE_img : (internalEdgesSub (box L)).image (Sym2.map tr) = internalEdgesSub (shiftedBox z L) := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Finset.mem_image, mem_internalEdgesSub_iff, Sym2.map_mk, mem_internalEdges_iff_nn]
        constructor
        · rintro ⟨e', he', hEq⟩
          induction e' using Sym2.ind with
          | _ u v =>
            simp only [Sym2.map_mk, Sym2.eq_iff] at hEq
            have hnn : v.1 ∈ nnNeighbors u.1 := (mem_internalEdges_iff_nn.mp he').2.2
            have hnn_tr : (z + v.1) ∈ nnNeighbors (z + u.1) := by
              rw [mem_nnNeighbors_iff] at hnn ⊢
              rcases hnn with ⟨i, h | h⟩
              · exact ⟨i, Or.inl (by rw [h]; abel)⟩
              · exact ⟨i, Or.inr (by rw [h]; abel)⟩
            rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have ha' : a.1 = z + u.1 := congrArg Subtype.val h1.symm
              have hb' : b.1 = z + v.1 := congrArg Subtype.val h2.symm
              exact ⟨a.2, b.2, ha' ▸ hb' ▸ hnn_tr⟩
            · have ha' : a.1 = z + v.1 := congrArg Subtype.val h2.symm
              have hb' : b.1 = z + u.1 := congrArg Subtype.val h1.symm
              exact ⟨a.2, b.2, ha' ▸ hb' ▸ mem_nnNeighbors_comm.mp hnn_tr⟩
        · rintro ⟨_, _, hnn⟩
          refine ⟨s(tr.symm a, tr.symm b), ?_, by simp⟩
          rw [Sym2.map_mk, mem_internalEdges_iff_nn]
          refine ⟨(tr.symm a).2, (tr.symm b).2, ?_⟩
          rw [mem_nnNeighbors_iff] at hnn ⊢
          rcases hnn with ⟨i, h | h⟩
          · exact ⟨i, Or.inl (by dsimp [tr]; rw [h]; abel)⟩
          · exact ⟨i, Or.inr (by dsimp [tr]; rw [h]; abel)⟩
    have hpf : ∀ x : box (d := d) L,
        plusField β r (shiftedBox z L) (tr x) = plusField β (shiftAmp z r) (box L) x := by
      intro x
      unfold plusField
      have himg : ((nnNeighbors x.1).filter (· ∉ box (d := d) L)).image (fun y => z + y) =
          (nnNeighbors (z + x.1)).filter (· ∉ shiftedBox z L) := by
        ext w
        simp only [Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨y, ⟨hy_nn, hy_out⟩, rfl⟩
          refine ⟨?_, ?_⟩
          · rw [mem_nnNeighbors_iff] at hy_nn ⊢
            rcases hy_nn with ⟨i, rfl | rfl⟩
            · exact ⟨i, Or.inl (by abel)⟩
            · exact ⟨i, Or.inr (by abel)⟩
          · intro hmem
            rcases Finset.mem_image.mp hmem with ⟨a, ha, hEq⟩
            exact hy_out (add_left_cancel hEq ▸ ha)
        · rintro ⟨hw_nn, hw_out⟩
          refine ⟨w - z, ⟨?_, ?_⟩, add_sub_cancel z w⟩
          · rw [mem_nnNeighbors_iff] at hw_nn ⊢
            rcases hw_nn with ⟨i, h | h⟩
            · exact ⟨i, Or.inl (by rw [h]; abel)⟩
            · exact ⟨i, Or.inr (by rw [h]; abel)⟩
          · intro hmem
            exact hw_out (Finset.mem_image.mpr ⟨w - z, hmem, add_sub_cancel z w⟩)
      have hval : (tr x).1 = z + x.1 := rfl
      rw [hval, ← himg, Finset.sum_image (fun _ _ _ _ h => add_left_cancel h)]
      refine Finset.sum_congr rfl fun y _ => by simp [shiftAmp, add_comm z]
    have hH : ∀ σ : box (d := d) L → Bool,
        isingEnergy (internalEdgesSub (shiftedBox z L)) (JΛ β r (shiftedBox z L))
          (plusField β r (shiftedBox z L)) (reidx σ) =
        isingEnergy (internalEdgesSub (box L)) (JΛ β (shiftAmp z r) (box L))
          (plusField β (shiftAmp z r) (box L)) σ := by
      intro σ
      unfold isingEnergy
      congr 1
      · rw [← hE_img, Finset.sum_image (fun _ _ _ _ h => Sym2.map.injective tr.injective h)]
        refine Finset.sum_congr rfl fun e _ => ?_
        induction e using Sym2.ind with
        | _ u v => simp [JΛ, embeddedCoupling, shiftAmp, edgeSpin_mk, reidx, tr, add_comm z]
      · rw [← Equiv.sum_comp tr]
        refine Finset.sum_congr rfl fun x _ => by simp [hpf, reidx]
    have hP : ∀ σ : box (d := d) L → Bool,
        spinProd ((A.image (· + z)).attach.image fun x => (⟨x.1, hAz x.2⟩ : shiftedBox z L)) (reidx σ) =
        spinProd (A.attach.image fun x => (⟨x.1, hAL x.2⟩ : box (d := d) L)) σ := by
      intro σ
      unfold spinProd
      rw [Finset.prod_image (g := fun x : A.image (· + z) => (⟨x.1, hAz x.2⟩ : shiftedBox z L))
          (fun _ _ _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h)),
        Finset.prod_image (g := fun x : A => (⟨x.1, hAL x.2⟩ : box (d := d) L))
          (fun _ _ _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))]
      have hrew1 : ∀ x : A.image (· + z),
          isingSpin (reidx σ ⟨x.1, hAz x.2⟩) =
          isingSpin (if hx : x.1 ∈ shiftedBox z L then reidx σ ⟨x.1, hx⟩ else false) :=
        fun x => by simp [hAz x.2]
      have hrew2 : ∀ x : A,
          isingSpin (σ ⟨x.1, hAL x.2⟩) =
          isingSpin (if hx : x.1 ∈ box (d := d) L then σ ⟨x.1, hx⟩ else false) :=
        fun x => by simp [hAL x.2]
      calc (∏ x ∈ (A.image (· + z)).attach, isingSpin (reidx σ ⟨x.1, hAz x.2⟩))
          = ∏ x ∈ (A.image (· + z)).attach, isingSpin (if hx : x.1 ∈ shiftedBox z L then reidx σ ⟨x.1, hx⟩ else false) :=
            Finset.prod_congr rfl fun x _ => hrew1 x
        _ = ∏ x ∈ A.image (· + z), isingSpin (if hx : x ∈ shiftedBox z L then reidx σ ⟨x, hx⟩ else false) :=
            Finset.prod_attach (A.image (· + z)) (fun x => isingSpin (if hx : x ∈ shiftedBox z L then reidx σ ⟨x, hx⟩ else false))
        _ = ∏ a ∈ A, isingSpin (if hx : a + z ∈ shiftedBox z L then reidx σ ⟨a + z, hx⟩ else false) :=
            Finset.prod_image (fun _ _ _ _ h => add_right_cancel h)
        _ = ∏ a ∈ A, isingSpin (if hx : a ∈ box (d := d) L then σ ⟨a, hx⟩ else false) := by
            refine Finset.prod_congr rfl fun a ha => ?_
            have hx1 : a + z ∈ shiftedBox z L := hAz (Finset.mem_image_of_mem _ ha)
            have h1 : tr.symm ⟨a + z, hx1⟩ = ⟨a, hAL ha⟩ := by apply Subtype.ext; dsimp [tr]; abel
            simp [hx1, hAL ha, reidx, h1]
        _ = ∏ x ∈ A.attach, isingSpin (if hx : x.1 ∈ box (d := d) L then σ ⟨x.1, hx⟩ else false) :=
            (Finset.prod_attach A _).symm
        _ = ∏ x ∈ A.attach, isingSpin (σ ⟨x.1, hAL x.2⟩) :=
            Finset.prod_congr rfl fun x _ => (hrew2 x).symm
    unfold isingExpect isingZ isingWeight
    rw [← Equiv.sum_comp reidx, ← Equiv.sum_comp reidx]
    simp_rw [hH, hP]
  let kz := linfNorm z
  let R0 := max (minBoxRadius A) (minBoxRadius (A.image (· + z))) + kz
  have hsand : ∀ L : ℕ, kz ≤ L →
      box (d := d) (L - kz) ⊆ shiftedBox z L ∧ shiftedBox z L ⊆ box (d := d) (L + kz) := by
    intro L hL
    constructor
    · intro w hw
      rw [mem_shiftedBox_iff]
      have h1 := mem_box_iff.mp hw
      have h2 := linfNorm_sub_le w z
      omega
    · intro w hw
      rw [mem_box_iff]
      have h1 := mem_shiftedBox_iff.mp hw
      have h2 : linfNorm w = linfNorm ((w - z) + z) := by simp [sub_add_cancel]
      rw [h2]
      exact (linfNorm_add_le (w - z) z).trans (Nat.add_le_add_right h1 kz)
  constructor
  · have hlim1 : Tendsto (fun L => spinProdFreeBox β (shiftAmp z r) L A) atTop (nhds (spinProdFreeLim β (shiftAmp z r) A)) :=
      tendsto_spinProdFreeBox hβ (fun x => hr (x + z)) A
    have hlim_lo : Tendsto (fun L => spinProdFreeBox β r (L - kz) (A.image (· + z)))
        atTop (nhds (spinProdFreeLim β r (A.image (· + z)))) :=
      (tendsto_spinProdFreeBox hβ hr (A.image (· + z))).comp (tendsto_sub_atTop_nat kz)
    have hlim_hi : Tendsto (fun L => spinProdFreeBox β r (L + kz) (A.image (· + z)))
        atTop (nhds (spinProdFreeLim β r (A.image (· + z)))) :=
      (tendsto_spinProdFreeBox hβ hr (A.image (· + z))).comp (tendsto_add_atTop_nat kz)
    have hle1 : spinProdFreeLim β r (A.image (· + z)) ≤ spinProdFreeLim β (shiftAmp z r) A := by
      refine le_of_tendsto_of_tendsto hlim_lo hlim1 ?_
      filter_upwards [Filter.eventually_ge_atTop R0] with (L : ℕ) hL
      have hAz_lo : A.image (· + z) ⊆ box (d := d) (L - kz) :=
        (subset_box_minBoxRadius _).trans (box_mono (by omega))
      have hAL : A ⊆ box (d := d) L := (subset_box_minBoxRadius A).trans (box_mono (by omega))
      rw [hshift_free L hAL]
      simp only [spinProdFreeBox, dif_pos hAz_lo]
      exact isingExpect_free_mono_subset hβ hr hAz_lo (hsand L (by omega)).1
    have hle2 : spinProdFreeLim β (shiftAmp z r) A ≤ spinProdFreeLim β r (A.image (· + z)) := by
      refine le_of_tendsto_of_tendsto hlim1 hlim_hi ?_
      filter_upwards [Filter.eventually_ge_atTop R0] with (L : ℕ) hL
      have hAL : A ⊆ box (d := d) L := (subset_box_minBoxRadius A).trans (box_mono (by omega))
      have hAz_sh : A.image (· + z) ⊆ shiftedBox z L := by
        intro y hy; rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩
        exact Finset.mem_image.mpr ⟨a, hAL ha, add_comm z a⟩
      have hAz_hi : A.image (· + z) ⊆ box (d := d) (L + kz) := hAz_sh.trans (hsand L (by omega)).2
      rw [hshift_free L hAL]
      simp only [spinProdFreeBox, dif_pos hAz_hi]
      exact isingExpect_free_mono_subset hβ hr hAz_sh (hsand L (by omega)).2
    exact le_antisymm hle2 hle1
  · have hlim1 : Tendsto (fun L => spinProdPlusBox β (shiftAmp z r) L A) atTop (nhds (spinProdPlusLim β (shiftAmp z r) A)) :=
      tendsto_spinProdPlusBox hβ (fun x => hr (x + z)) A
    have hlim_lo : Tendsto (fun L => spinProdPlusBox β r (L - kz) (A.image (· + z)))
        atTop (nhds (spinProdPlusLim β r (A.image (· + z)))) :=
      (tendsto_spinProdPlusBox hβ hr (A.image (· + z))).comp (tendsto_sub_atTop_nat kz)
    have hlim_hi : Tendsto (fun L => spinProdPlusBox β r (L + kz) (A.image (· + z)))
        atTop (nhds (spinProdPlusLim β r (A.image (· + z)))) :=
      (tendsto_spinProdPlusBox hβ hr (A.image (· + z))).comp (tendsto_add_atTop_nat kz)
    have hle1 : spinProdPlusLim β r (A.image (· + z)) ≤ spinProdPlusLim β (shiftAmp z r) A := by
      refine le_of_tendsto_of_tendsto hlim_hi hlim1 ?_
      filter_upwards [Filter.eventually_ge_atTop R0] with (L : ℕ) hL
      have hAL : A ⊆ box (d := d) L := (subset_box_minBoxRadius A).trans (box_mono (by omega))
      have hAz_sh : A.image (· + z) ⊆ shiftedBox z L := by
        intro y hy; rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩
        exact Finset.mem_image.mpr ⟨a, hAL ha, add_comm z a⟩
      rw [hshift_plus L hAL]
      exact spinProdPlus_antitone_subset hβ hr hAz_sh (hsand L (by omega)).2
    have hle2 : spinProdPlusLim β (shiftAmp z r) A ≤ spinProdPlusLim β r (A.image (· + z)) := by
      refine le_of_tendsto_of_tendsto hlim1 hlim_lo ?_
      filter_upwards [Filter.eventually_ge_atTop R0] with (L : ℕ) hL
      have hAL : A ⊆ box (d := d) L := (subset_box_minBoxRadius A).trans (box_mono (by omega))
      have hAz_lo : A.image (· + z) ⊆ box (d := d) (L - kz) :=
        (subset_box_minBoxRadius _).trans (box_mono (by omega))
      rw [hshift_plus L hAL]
      exact spinProdPlus_antitone_subset hβ hr hAz_lo (hsand L (by omega)).1
    exact le_antisymm hle2 hle1

private local instance {α : Type*} [DecidableEq α] : Std.Commutative (symmDiff : Finset α → Finset α → Finset α) :=
  ⟨symmDiff_comm⟩

private local instance {α : Type*} [DecidableEq α] : Std.Associative (symmDiff : Finset α → Finset α → Finset α) :=
  ⟨symmDiff_assoc⟩

private def vacLim {d : ℕ} (β : ℝ) (r : Site d → ℝ) (F : Finset (LatticeBond d)) : ℝ :=
  let cF (S : Finset (LatticeBond d)) : ℝ :=
    (∏ b ∈ F \ S, Real.cosh (embeddedCoupling β r (bondEdge b))) *
    (∏ b ∈ S, (-Real.sinh (embeddedCoupling β r (bondEdge b))))
  let vertA (S : Finset (LatticeBond d)) : Finset (Site d) :=
    S.fold symmDiff ∅ (fun b => {b.1, b.1 + unitStep b.2})
  (∑ S ∈ F.powerset, cF S * spinProdFreeLim β r (vertA S)) *
  (∑ S ∈ F.powerset, cF S * spinProdPlusLim β r (vertA S))

private lemma prod_bondEdge_eq_signProd {d : ℕ} (S : Finset (LatticeBond d)) (σ : SignConfig d) :
    (∏ b ∈ S, edgeSpin σ (bondEdge b)) =
      signProd (S.fold symmDiff ∅ (fun b => {b.1, b.1 + unitStep b.2})) σ := by
  induction S using Finset.induction_on with
  | empty => simp [signProd]
  | @insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.fold_insert hb, ih]
    have hne : b.1 ≠ b.1 + unitStep b.2 := by
      intro h; have := congrFun h b.2; simp [unitStep] at this
    have hb_eq : edgeSpin σ (bondEdge b) = signProd {b.1, b.1 + unitStep b.2} σ := by
      simp [bondEdge, edgeSpin_mk, signProd, Finset.prod_pair hne]
    rw [hb_eq]
    -- `signProd A σ * signProd B σ = signProd (symmDiff A B) σ`
    have hmul : ∀ A B : Finset (Site d), signProd A σ * signProd B σ = signProd (symmDiff A B) σ := by
      intro A B
      let U := A ∪ B
      have hA : A ⊆ U := Finset.subset_union_left
      have hB : B ⊆ U := Finset.subset_union_right
      have hAB : symmDiff A B ⊆ U := by
        intro x hx; rw [Finset.mem_symmDiff] at hx
        rcases hx with ⟨h, _⟩ | ⟨h, _⟩
        · exact hA h
        · exact hB h
      have h1 : signProd A σ = spinProd (A.attach.image fun x => (⟨x.1, hA x.2⟩ : ↥U)) (fun x => σ x.1) := by
        unfold signProd spinProd
        rw [Finset.prod_image (g := fun x : ↥A => (⟨x.1, hA x.2⟩ : ↥U))
          (fun _ _ _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h)), ← Finset.prod_attach A]
      have h2 : signProd B σ = spinProd (B.attach.image fun x => (⟨x.1, hB x.2⟩ : ↥U)) (fun x => σ x.1) := by
        unfold signProd spinProd
        rw [Finset.prod_image (g := fun x : ↥B => (⟨x.1, hB x.2⟩ : ↥U))
          (fun _ _ _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h)), ← Finset.prod_attach B]
      have h3 : signProd (symmDiff A B) σ =
          spinProd ((symmDiff A B).attach.image fun x => (⟨x.1, hAB x.2⟩ : ↥U)) (fun x => σ x.1) := by
        unfold signProd spinProd
        rw [Finset.prod_image (g := fun x : ↥(symmDiff A B) => (⟨x.1, hAB x.2⟩ : ↥U))
          (fun _ _ _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h)), ← Finset.prod_attach _]
      rw [h1, h2, h3, spinProd_mul]
      congr 1
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro (⟨⟨a, ha, hax⟩, hnot⟩ | ⟨⟨b, hb, hbx⟩, hnot⟩)
        · refine ⟨x.1, Or.inl ⟨?_, ?_⟩, rfl⟩
          · exact (congrArg Subtype.val hax) ▸ ha
          · intro hxB; exact hnot ⟨x.1, hxB, rfl⟩
        · refine ⟨x.1, Or.inr ⟨?_, ?_⟩, rfl⟩
          · exact (congrArg Subtype.val hbx) ▸ hb
          · intro hxA; exact hnot ⟨x.1, hxA, rfl⟩
      · rintro ⟨a, ha, hax⟩
        have hEq : a = x.1 := congrArg Subtype.val hax
        subst hEq
        rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; refine ⟨⟨x.1, h1, rfl⟩, ?_⟩
          rintro ⟨b, hb, hbx⟩; exact h2 ((congrArg Subtype.val hbx) ▸ hb)
        · right; refine ⟨⟨x.1, h1, rfl⟩, ?_⟩
          rintro ⟨b, hb, hbx⟩; exact h2 ((congrArg Subtype.val hbx) ▸ hb)
    exact hmul _ _

private lemma tendsto_doubleCurrent_vac {d : ℕ} (β : ℝ) (hβ : 0 < β)
    (r : Site d → ℝ) (hr : ∀ x, 0 < r x) (F : Finset (LatticeBond d)) :
    Tendsto (fun L => (doubleCurrentMeasureBox β r L {ω_b | ∀ b ∈ F, ω_b b = false}).toReal)
      atTop (nhds (vacLim β r F)) := by
  let R₀ : ℕ := F.sup (fun b => max (linfNorm b.1) (linfNorm (b.1 + unitStep b.2)))
  have hF_in : ∀ L ≥ R₀, ∀ b ∈ F, b.1 ∈ box (d := d) L ∧ b.1 + unitStep b.2 ∈ box (d := d) L := by
    intro L hL b hb
    have hle : max (linfNorm b.1) (linfNorm (b.1 + unitStep b.2)) ≤ L :=
      le_trans (Finset.le_sup (f := fun b => max (linfNorm b.1) (linfNorm (b.1 + unitStep b.2))) hb) hL
    exact ⟨mem_box_iff.mpr (le_trans (le_max_left _ _) hle),
      mem_box_iff.mpr (le_trans (le_max_right _ _) hle)⟩
  let cF (S : Finset (LatticeBond d)) : ℝ :=
    (∏ b ∈ F \ S, Real.cosh (embeddedCoupling β r (bondEdge b))) *
    (∏ b ∈ S, (-Real.sinh (embeddedCoupling β r (bondEdge b))))
  let vertA (S : Finset (LatticeBond d)) : Finset (Site d) :=
    S.fold symmDiff ∅ (fun b => {b.1, b.1 + unitStep b.2})
  have hvert_sub : ∀ S ∈ F.powerset, ∀ L ≥ R₀, vertA S ⊆ box (d := d) L := by
    intro S hSF L hL
    induction S using Finset.induction_on with
    | empty => simp [vertA]
    | @insert b s hb ih =>
      have hsub := Finset.mem_powerset.mp hSF
      have hbs : b ∈ F := hsub (Finset.mem_insert_self b s)
      have hsF : s ∈ F.powerset := Finset.mem_powerset.mpr fun x hx => hsub (Finset.mem_insert_of_mem hx)
      have h1 := hF_in L hL b hbs
      have h2 := ih hsF
      intro x hx
      dsimp only [vertA] at hx
      rw [Finset.fold_insert hb, Finset.mem_symmDiff] at hx
      rcases hx with ⟨hx', _⟩ | ⟨hx', _⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
        rcases hx' with rfl | rfl
        · exact h1.1
        · exact h1.2
      · exact h2 hx'
  have hev : ∀ᶠ (L : ℕ) in atTop,
      (doubleCurrentMeasureBox β r L {ω_b | ∀ b ∈ F, ω_b b = false}).toReal =
        (∑ S ∈ F.powerset, cF S * spinProdFreeBox β r L (vertA S)) *
        (∑ S ∈ F.powerset, cF S * spinProdPlusBox β r L (vertA S)) := by
    filter_upwards [Filter.eventually_ge_atTop R₀] with (L : ℕ) hL
    have hmeas : MeasurableSet {ω_b : BondConfig d | ∀ b ∈ F, ω_b b = false} :=
      isFinCyl_measurableSet ⟨F, {s | ∀ b : F, s b = false}, by ext ω_b; simp⟩
    rw [doubleCurrentMeasureBox_apply_real hβ hr L _ hmeas]
    let E := internalEdgesSub (box (d := d) L)
    let J := JΛ β r (box (d := d) L)
    let h := plusField β r (box (d := d) L)
    let Fsub : Finset (Sym2 (box (d := d) L)) :=
      F.attach.image fun b =>
        s(⟨b.1.1, (hF_in L hL b.1 b.2).1⟩, ⟨b.1.1 + unitStep b.1.2, (hF_in L hL b.1 b.2).2⟩)
    have hFsub_sub : Fsub ⊆ E := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨b, _, rfl⟩
      rw [mem_internalEdgesSub_iff, Sym2.map_mk, mem_internalEdges_iff_nn]
      refine ⟨(hF_in L hL b.1 b.2).1, (hF_in L hL b.1 b.2).2, ?_⟩
      rw [mem_nnNeighbors_iff]; exact ⟨b.1.2, Or.inl rfl⟩
    have hcond : ∀ U : Finset (Sym2 (box (d := d) L)),
        (∀ b ∈ F, toBondConfig L U b = false) ↔ Disjoint U Fsub := by
      intro U
      simp only [toBondConfig, decide_eq_false_iff_not, Finset.mem_image, not_exists, not_and,
        Finset.disjoint_right]
      constructor
      · intro h0 e heF heU
        rcases Finset.mem_image.mp heF with ⟨b, _, rfl⟩
        exact h0 b.1 b.2 s(⟨b.1.1, _⟩, ⟨b.1.1 + unitStep b.1.2, _⟩) heU rfl
      · intro hd b hb e heU hEq
        have heF : e ∈ Fsub := by
          refine Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_attach _ _, ?_⟩
          exact Sym2.map.injective Subtype.val_injective (by simpa [bondEdge] using hEq.symm)
        exact hd heF heU
    trans (doubleCurrentExpect E J h (fun U => if Disjoint U Fsub then 1 else 0))
    · unfold doubleCurrentExpect
      congr 1
      refine tsum_congr fun p => ?_
      congr 1
      dsimp only
      by_cases hU : ∀ b ∈ F, toBondConfig L (unionInternalOccupied E p.1.1 p.2.1) b = false
      · have hmem : toBondConfig L (unionInternalOccupied (internalEdgesSub (box L)) p.1.1 p.2.1) ∈
            {ω_b : BondConfig d | ∀ b ∈ F, ω_b b = false} := hU
        rw [if_pos hmem, if_pos ((hcond _).mp hU)]
      · have hnot : toBondConfig L (unionInternalOccupied (internalEdgesSub (box L)) p.1.1 p.2.1) ∉
            {ω_b : BondConfig d | ∀ b ∈ F, ω_b b = false} := hU
        rw [if_neg hnot, if_neg (mt (hcond _).mpr hU)]
    rw [
      doubleCurrent_vac_eq_isingZ_ratio E J h
        (fun e he => not_isDiag_of_mem_internalEdgesSub he)
        (fun e _ => JΛ_pos hβ hr _ e)
        (plusField_nonneg hβ.le (fun x => (hr x).le) _) Fsub hFsub_sub,
      isingZ_sdiff_div_eq_expect E J 0 Fsub hFsub_sub,
      isingZ_sdiff_div_eq_expect E J h Fsub hFsub_sub]
    have hexpand : ∀ (hf : box (d := d) L → ℝ),
        isingExpect E J hf (fun σ => ∏ e ∈ Fsub, (Real.cosh (J e) - Real.sinh (J e) * edgeSpin σ e)) =
        ∑ S ∈ F.powerset, cF S * isingExpect E J hf
          (fun σ => signProd (vertA S) (glueSign (box L) σ (fun _ => true))) := by
      -- Better: prove via pointwise identity for every `σ`
      intro hf
      have hpt : ∀ σ : box (d := d) L → Bool,
          (∏ e ∈ Fsub, (Real.cosh (J e) - Real.sinh (J e) * edgeSpin σ e)) =
            ∑ S ∈ F.powerset, cF S * signProd (vertA S) (glueSign (box L) σ (fun _ => true)) := by
        intro σ
        have himg_prod : (∏ e ∈ Fsub, (Real.cosh (J e) - Real.sinh (J e) * edgeSpin σ e)) =
            ∏ b ∈ F, ((-Real.sinh (embeddedCoupling β r (bondEdge b))) *
                edgeSpin (glueSign (box L) σ (fun _ => true)) (bondEdge b) +
              Real.cosh (embeddedCoupling β r (bondEdge b))) := by
          rw [Finset.prod_image]
          · rw [← Finset.prod_attach F]
            refine Finset.prod_congr rfl fun b _ => ?_
            simp only [J, JΛ, Sym2.map_mk, bondEdge, edgeSpin_mk, glueSign,
              (hF_in L hL b.1 b.2).1, (hF_in L hL b.1 b.2).2, ↓reduceDIte]
            ring
          · intro b₁ _ b₂ _ hEq
            have := congrArg (Sym2.map Subtype.val) hEq
            simp only [Sym2.map_mk] at this
            exact Subtype.ext (bondEdge_injective this)
        rw [himg_prod, Finset.prod_add]
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [Finset.prod_mul_distrib, prod_bondEdge_eq_signProd S]
        dsimp only [cF, vertA]
        ring
      simp_rw [hpt, isingExpect_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hlin := isingExpect_linear_comb E J hf (cF S) 0
        (fun σ => signProd (vertA S) (glueSign (box L) σ (fun _ => true))) (fun _ => 0)
      simp only [zero_mul, add_zero] at hlin
      exact hlin
    congr 1
    · rw [hexpand 0]
      refine Finset.sum_congr rfl fun S hS => ?_
      simp only [spinProdFreeBox, dif_pos (hvert_sub S hS L hL)]
      congr 1; congr 1; ext σ
      exact signProd_glue_of_subset (hvert_sub S hS L hL) σ _
    · rw [hexpand h]
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [spinProdPlusBox_eq_isingExpect β r (hvert_sub S hS L hL)]
      congr 1; congr 1; ext σ
      exact signProd_glue_of_subset (hvert_sub S hS L hL) σ _
  refine Tendsto.congr' (hev.mono fun _ h => h.symm) ?_
  unfold vacLim
  refine Tendsto.mul
    (tendsto_finset_sum F.powerset fun S _ =>
      tendsto_const_nhds.mul (tendsto_spinProdFreeBox hβ.le (fun x => (hr x).le) _))
    (tendsto_finset_sum F.powerset fun S _ =>
      tendsto_const_nhds.mul (tendsto_spinProdPlusBox hβ.le (fun x => (hr x).le) _))

private lemma vacLim_shift {d : ℕ} (β : ℝ) (hβ : 0 ≤ β) (r : Site d → ℝ) (hr : ∀ x, 0 ≤ r x)
    (z : Site d) (F : Finset (LatticeBond d)) :
    vacLim β (shiftAmp z r) F = vacLim β r (F.image (fun b => (b.1 + z, b.2))) := by
  let shiftB : LatticeBond d → LatticeBond d := fun b => (b.1 + z, b.2)
  have hinj : Function.Injective shiftB := fun ⟨x₁, i₁⟩ ⟨x₂, i₂⟩ h => by
    simp only [shiftB, Prod.mk.injEq] at h
    exact Prod.ext (add_right_cancel h.1) h.2
  have hpow : (F.image shiftB).powerset = F.powerset.image (Finset.image shiftB) := by
    ext T
    simp only [Finset.mem_powerset, Finset.mem_image]
    constructor
    · intro hT
      refine ⟨F.filter (fun b => shiftB b ∈ T), Finset.filter_subset _ _, ?_⟩
      ext y; simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨b, ⟨_, hbT⟩, rfl⟩; exact hbT
      · intro hyT
        rcases Finset.mem_image.mp (hT hyT) with ⟨b, hbF, rfl⟩
        exact ⟨b, ⟨hbF, hyT⟩, rfl⟩
    · rintro ⟨S, hSF, rfl⟩
      exact Finset.image_subset_image hSF
  have hcoup : ∀ b : LatticeBond d,
      embeddedCoupling β (shiftAmp z r) (bondEdge b) =
        embeddedCoupling β r (bondEdge (shiftB b)) := fun b => by
    simp [embeddedCoupling, bondEdge, shiftAmp, shiftB, add_right_comm]
  have hvert : ∀ S : Finset (LatticeBond d),
      (S.image shiftB).fold symmDiff ∅ (fun b : LatticeBond d => ({b.1, b.1 + unitStep b.2} : Finset (Site d))) =
        (S.fold symmDiff ∅ (fun b : LatticeBond d => ({b.1, b.1 + unitStep b.2} : Finset (Site d)))).image (· + z) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert b s hb ih =>
      have hnot : shiftB b ∉ s.image shiftB := by
        intro h; rcases Finset.mem_image.mp h with ⟨b', hb', hEq⟩
        exact hb (hinj hEq ▸ hb')
      rw [Finset.image_insert, Finset.fold_insert hnot, Finset.fold_insert hb, ih]
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton,
        shiftB]
      constructor
      · rintro (⟨h1 | h1, hnot2⟩ | ⟨⟨y, hy, rfl⟩, hnot1⟩)
        · refine ⟨b.1, Or.inl ⟨Or.inl rfl, fun h => hnot2 ⟨b.1, h, h1.symm⟩⟩, h1.symm⟩
        · refine ⟨b.1 + unitStep b.2, Or.inl ⟨Or.inr rfl, fun h => hnot2 ⟨b.1 + unitStep b.2, h, ?_⟩⟩, ?_⟩
          · rw [h1]; abel
          · rw [h1]; abel
        · refine ⟨y, Or.inr ⟨hy, ?_⟩, rfl⟩
          rintro (rfl | rfl)
          · exact hnot1 (Or.inl rfl)
          · exact hnot1 (Or.inr (by abel))
      · rintro ⟨y, (⟨rfl | rfl, hnot2⟩ | ⟨hy, hnot1⟩), rfl⟩
        · left; refine ⟨Or.inl rfl, ?_⟩
          rintro ⟨w, hw, hEq⟩; exact hnot2 (add_right_cancel hEq ▸ hw)
        · left; refine ⟨Or.inr (by abel), ?_⟩
          rintro ⟨w, hw, hEq⟩; exact hnot2 (add_right_cancel hEq ▸ hw)
        · right; refine ⟨⟨y, hy, rfl⟩, ?_⟩
          rintro (h1 | h1)
          · exact hnot1 (Or.inl (add_right_cancel h1))
          · exact hnot1 (Or.inr (add_right_cancel (by rw [h1]; abel)))
  unfold vacLim
  dsimp only
  rw [hpow, Finset.sum_image (fun S₁ _ S₂ _ h => by
    ext b; constructor <;> intro hb
    · have : shiftB b ∈ S₂.image shiftB := h ▸ Finset.mem_image_of_mem shiftB hb
      rcases Finset.mem_image.mp this with ⟨b', hb', hEq⟩; exact hinj hEq ▸ hb'
    · have : shiftB b ∈ S₁.image shiftB := h.symm ▸ Finset.mem_image_of_mem shiftB hb
      rcases Finset.mem_image.mp this with ⟨b', hb', hEq⟩; exact hinj hEq ▸ hb'),
    Finset.sum_image (fun S₁ _ S₂ _ h => by
      ext b; constructor <;> intro hb
      · have : shiftB b ∈ S₂.image shiftB := h ▸ Finset.mem_image_of_mem shiftB hb
        rcases Finset.mem_image.mp this with ⟨b', hb', hEq⟩; exact hinj hEq ▸ hb'
      · have : shiftB b ∈ S₁.image shiftB := h.symm ▸ Finset.mem_image_of_mem shiftB hb
        rcases Finset.mem_image.mp this with ⟨b', hb', hEq⟩; exact hinj hEq ▸ hb')]
  have hc_eq : ∀ S ∈ F.powerset,
      (∏ b ∈ F \ S, Real.cosh (embeddedCoupling β (shiftAmp z r) (bondEdge b))) *
        (∏ b ∈ S, -Real.sinh (embeddedCoupling β (shiftAmp z r) (bondEdge b))) =
      (∏ b ∈ F.image shiftB \ S.image shiftB, Real.cosh (embeddedCoupling β r (bondEdge b))) *
        (∏ b ∈ S.image shiftB, -Real.sinh (embeddedCoupling β r (bondEdge b))) := by
    intro S _
    have hsdiff : F.image shiftB \ S.image shiftB = (F \ S).image shiftB := by
      ext y; simp only [Finset.mem_sdiff, Finset.mem_image]
      constructor
      · rintro ⟨⟨b, hbF, rfl⟩, hnot⟩
        exact ⟨b, ⟨hbF, fun hbS => hnot ⟨b, hbS, rfl⟩⟩, rfl⟩
      · rintro ⟨b, ⟨hbF, hbS⟩, rfl⟩
        refine ⟨⟨b, hbF, rfl⟩, ?_⟩
        rintro ⟨b', hb'S, hEq⟩; exact hbS (hinj hEq ▸ hb'S)
    rw [hsdiff, Finset.prod_image (fun _ _ _ _ h => hinj h),
      Finset.prod_image (fun _ _ _ _ h => hinj h)]
    simp_rw [hcoup]
  congr 1
  · refine Finset.sum_congr rfl fun S hS => ?_
    rw [hc_eq S hS, hvert S, (spinProd_shift_lim β hβ r hr z _).1]
  · refine Finset.sum_congr rfl fun S hS => ?_
    rw [hc_eq S hS, hvert S, (spinProd_shift_lim β hβ r hr z _).2]

private lemma exists_doubleCurrentLimit {d : ℕ} (β : ℝ) (hβ : 0 < β)
    (r : Site d → ℝ) (hr : ∀ x, 0 < r x) :
    ∃ P : Measure (BondConfig d), IsProbabilityMeasure P ∧
      ∀ A : Set (BondConfig d), IsFinCyl A →
        Tendsto (fun L => doubleCurrentMeasureBox β r L A) atTop (nhds (P A)) := by
  haveI : ∀ L, IsProbabilityMeasure (doubleCurrentMeasureBox β r L) :=
    fun L => doubleCurrentMeasureBox_isProbabilityMeasure hβ hr L
  refine exists_cantor_measure (doubleCurrentMeasureBox β r) ?_
  rintro A ⟨S, Q, rfl⟩
  let elemCyl : (S → Bool) → Set (BondConfig d) := fun s => {ω_b | ∀ b : S, ω_b b.1 = s b}
  have helem_tend : ∀ s : S → Bool, ∃ l : ℝ,
      Tendsto (fun L => (doubleCurrentMeasureBox β r L (elemCyl s)).toReal) atTop (nhds l) := by
    intro s
    let S0 : Finset (LatticeBond d) := S.filter (fun b => if hb : b ∈ S then s ⟨b, hb⟩ = false else false)
    let S1 : Finset (LatticeBond d) := S.filter (fun b => if hb : b ∈ S then s ⟨b, hb⟩ = true else false)
    have hdisj : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]
      intro b h0 h1
      simp only [S0, S1, Finset.mem_filter] at h0 h1
      have h0' : s ⟨b, h0.1⟩ = false := by simpa [h0.1] using h0.2
      have h1' : s ⟨b, h0.1⟩ = true := by simpa [h0.1] using h1.2
      rw [h0'] at h1'; exact Bool.false_ne_true h1'
    have hIE : ∀ ω_b : BondConfig d,
        (if ∀ b : S, ω_b b.1 = s b then (1 : ℝ) else 0) =
          ∑ T ∈ S1.powerset, (-1 : ℝ) ^ T.card *
            (if ∀ b ∈ S0 ∪ T, ω_b b = false then (1 : ℝ) else 0) := by
      intro ω_b
      have h1 : (if ∀ b : S, ω_b b.1 = s b then (1 : ℝ) else 0) =
          (if ∀ b ∈ S0, ω_b b = false then (1 : ℝ) else 0) *
          ∏ b ∈ S1, (1 + (-1 : ℝ) * (if ω_b b = false then 1 else 0)) := by
        by_cases h0 : ∀ b ∈ S0, ω_b b = false
        · rw [if_pos h0, one_mul]
          by_cases h1' : ∀ b ∈ S1, ω_b b = true
          · have hall : ∀ b : S, ω_b b.1 = s b := fun b => by
              cases hs : s b
              · exact h0 b.1 (by simp [S0, b.2, hs])
              · exact h1' b.1 (by simp [S1, b.2, hs])
            rw [if_pos hall]
            symm; refine Finset.prod_eq_one fun b hb => by simp [h1' b hb]
          · have hnot : ¬ ∀ b : S, ω_b b.1 = s b := by
              intro hall; apply h1'; intro b hb
              have hbS : b ∈ S := (Finset.mem_filter.mp hb).1
              have hsb : s ⟨b, hbS⟩ = true := by simpa [S1, hbS] using (Finset.mem_filter.mp hb).2
              rw [hall ⟨b, hbS⟩, hsb]
            rw [if_neg hnot]
            push_neg at h1'
            rcases h1' with ⟨b₀, hb₀, hne⟩
            have hf : ω_b b₀ = false := by cases h : ω_b b₀ <;> simp [h] at hne ⊢
            symm; refine Finset.prod_eq_zero hb₀ (by simp [hf])
        · have hnot : ¬ ∀ b : S, ω_b b.1 = s b := by
            intro hall; apply h0; intro b hb
            have hbS : b ∈ S := (Finset.mem_filter.mp hb).1
            have hsb : s ⟨b, hbS⟩ = false := by simpa [S0, hbS] using (Finset.mem_filter.mp hb).2
            rw [hall ⟨b, hbS⟩, hsb]
          rw [if_neg h0, if_neg hnot, zero_mul]
      rw [h1, Finset.prod_one_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const]
      have hprod_ind : (∏ b ∈ T, (if ω_b b = false then (1 : ℝ) else 0)) =
          if ∀ b ∈ T, ω_b b = false then 1 else 0 := by
        by_cases hT : ∀ b ∈ T, ω_b b = false
        · rw [if_pos hT]; exact Finset.prod_eq_one fun b hb => by simp [hT b hb]
        · rw [if_neg hT]; push_neg at hT; rcases hT with ⟨b₀, hb₀, hne⟩
          exact Finset.prod_eq_zero hb₀ (by simp [hne])
      rw [hprod_ind]
      by_cases h0 : ∀ b ∈ S0, ω_b b = false <;> by_cases hT : ∀ b ∈ T, ω_b b = false
      · have hU : ∀ b ∈ S0 ∪ T, ω_b b = false := by
          intro b hb; rcases Finset.mem_union.mp hb with h | h; exact h0 b h; exact hT b h
        rw [if_pos h0, if_pos hT, if_pos hU]; ring
      · have hU : ¬ ∀ b ∈ S0 ∪ T, ω_b b = false := fun h => hT fun b hb => h b (Finset.mem_union_right _ hb)
        rw [if_pos h0, if_neg hT, if_neg hU]; ring
      · have hU : ¬ ∀ b ∈ S0 ∪ T, ω_b b = false := fun h => h0 fun b hb => h b (Finset.mem_union_left _ hb)
        rw [if_neg h0, if_pos hT, if_neg hU]; ring
      · have hU : ¬ ∀ b ∈ S0 ∪ T, ω_b b = false := fun h => h0 fun b hb => h b (Finset.mem_union_left _ hb)
        rw [if_neg h0, if_neg hT, if_neg hU]; ring
    have hprob_eq : ∀ L, (doubleCurrentMeasureBox β r L (elemCyl s)).toReal =
        ∑ T ∈ S1.powerset, (-1 : ℝ) ^ T.card *
          (doubleCurrentMeasureBox β r L {ω_b | ∀ b ∈ S0 ∪ T, ω_b b = false}).toReal := by
      intro L
      have hmeas_e : MeasurableSet (elemCyl s) :=
        isFinCyl_measurableSet ⟨S, {s}, by ext ω_b; simp [elemCyl, funext_iff]⟩
      have h1 : (doubleCurrentMeasureBox β r L (elemCyl s)).toReal =
          ∫ ω_b, (if ∀ b : S, ω_b b.1 = s b then (1 : ℝ) else 0) ∂(doubleCurrentMeasureBox β r L) := by
        have hfn : (fun ω_b : BondConfig d => if ∀ b : S, ω_b b.1 = s b then (1 : ℝ) else 0) =
            (elemCyl s).indicator (fun _ => 1) := by ext ω_b; simp [elemCyl, Set.indicator_apply]
        rw [hfn, integral_indicator_const _ hmeas_e, smul_eq_mul, mul_one, Measure.real]
      rw [h1]
      simp_rw [hIE]
      rw [integral_finset_sum]
      · refine Finset.sum_congr rfl fun T _ => ?_
        rw [integral_const_mul]
        congr 1
        have hmeas_v : MeasurableSet {ω_b : BondConfig d | ∀ b ∈ S0 ∪ T, ω_b b = false} :=
          isFinCyl_measurableSet ⟨S0 ∪ T, {s' | ∀ b : ↥(S0 ∪ T), s' b = false}, by ext ω_b; simp⟩
        have hfn : (fun ω_b : BondConfig d => if ∀ b ∈ S0 ∪ T, ω_b b = false then (1 : ℝ) else 0) =
            ({ω_b : BondConfig d | ∀ b ∈ S0 ∪ T, ω_b b = false}).indicator (fun _ => 1) := by
          ext ω_b; simp [Set.indicator_apply]
        rw [hfn, integral_indicator_const _ hmeas_v, smul_eq_mul, mul_one, Measure.real]
      · intro T _
        have hmeas_v : MeasurableSet {ω_b : BondConfig d | ∀ b ∈ S0 ∪ T, ω_b b = false} :=
          isFinCyl_measurableSet ⟨S0 ∪ T, {s' | ∀ b : ↥(S0 ∪ T), s' b = false}, by ext ω_b; simp⟩
        have hfn : (fun ω_b : BondConfig d => (-1 : ℝ) ^ T.card *
            if ∀ b ∈ S0 ∪ T, ω_b b = false then (1 : ℝ) else 0) =
            ({ω_b : BondConfig d | ∀ b ∈ S0 ∪ T, ω_b b = false}).indicator (fun _ => (-1 : ℝ) ^ T.card) := by
          ext ω_b; by_cases h : ∀ b ∈ S0 ∪ T, ω_b b = false
          · have hmem : ω_b ∈ {ω_b : BondConfig d | ∀ b ∈ S0 ∪ T, ω_b b = false} := h
            rw [if_pos h, Set.indicator_of_mem hmem]; ring
          · have hnot : ω_b ∉ {ω_b : BondConfig d | ∀ b ∈ S0 ∪ T, ω_b b = false} := h
            rw [if_neg h, Set.indicator_of_notMem hnot]; ring
        rw [hfn]
        exact (integrable_const _).indicator hmeas_v
    refine ⟨∑ T ∈ S1.powerset, (-1 : ℝ) ^ T.card * vacLim β r (S0 ∪ T), ?_⟩
    simp_rw [hprob_eq]
    exact tendsto_finset_sum _ fun T _ => tendsto_const_nhds.mul (tendsto_doubleCurrent_vac β hβ r hr (S0 ∪ T))
  have hdisj : Set.PairwiseDisjoint (Finset.univ.filter (fun s : S → Bool => s ∈ Q) : Set (S → Bool))
      elemCyl := by
    intro s₁ _ s₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω_b h1 h2; apply hne; ext b; exact (h1 b).symm.trans (h2 b)
  have hEq : ((fun ω (i : S) => ω i.1) ⁻¹' Q) =
      ⋃ s ∈ Finset.univ.filter (fun s : S → Bool => s ∈ Q), elemCyl s := by
    ext ω_b
    simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      elemCyl, Set.mem_setOf_eq]
    exact ⟨fun h => ⟨fun i => ω_b i.1, h, fun _ => rfl⟩,
           fun ⟨s, hs, hEq⟩ => by have hfn : (fun i : S => ω_b i.1) = s := funext hEq; rwa [hfn]⟩
  refine ⟨∑ s ∈ Finset.univ.filter (fun s : S → Bool => s ∈ Q),
    ENNReal.ofReal (helem_tend s).choose, ?_⟩
  have htend_sum : Tendsto (fun L =>
      ∑ s ∈ Finset.univ.filter (fun s : S → Bool => s ∈ Q), doubleCurrentMeasureBox β r L (elemCyl s))
      atTop (nhds (∑ s ∈ Finset.univ.filter (fun s : S → Bool => s ∈ Q),
        ENNReal.ofReal (helem_tend s).choose)) := by
    refine tendsto_finset_sum _ fun s _ => ?_
    exact ((ENNReal.continuous_ofReal.tendsto _).comp (helem_tend s).choose_spec).congr fun L =>
      ENNReal.ofReal_toReal (measure_ne_top _ _)
  refine htend_sum.congr fun L => ?_
  rw [hEq, measure_biUnion_finset hdisj (fun s _ =>
    isFinCyl_measurableSet ⟨S, {s}, by ext ω_b; simp [elemCyl, funext_iff]⟩)]

private def doubleCurrentLimit {d : ℕ} (β : ℝ) (hβ : 0 < β) (r : Site d → ℝ) :
    Measure (BondConfig d) :=
  if hr : ∀ x, 0 < r x then (exists_doubleCurrentLimit β hβ r hr).choose
  else Measure.dirac (fun _ => false)

private instance doubleCurrentLimit_isProbabilityMeasure {d : ℕ} (β : ℝ) (hβ : 0 < β)
    (r : Site d → ℝ) : IsProbabilityMeasure (doubleCurrentLimit β hβ r) := by
  unfold doubleCurrentLimit
  split_ifs with hr
  · exact (exists_doubleCurrentLimit β hβ r hr).choose_spec.1
  · infer_instance

private lemma doubleCurrentLimit_tendsto_isFinCyl {d : ℕ} (β : ℝ) (hβ : 0 < β)
    (r : Site d → ℝ) (hr : ∀ x, 0 < r x) (A : Set (BondConfig d)) (hA : IsFinCyl A) :
    Tendsto (fun L => doubleCurrentMeasureBox β r L A) atTop
      (nhds (doubleCurrentLimit β hβ r A)) := by
  simp only [doubleCurrentLimit, dif_pos hr]
  exact (exists_doubleCurrentLimit β hβ r hr).choose_spec.2 A hA

private lemma doubleCurrentLimit_vac_eq {d : ℕ} (β : ℝ) (hβ : 0 < β)
    (r : Site d → ℝ) (hr : ∀ x, 0 < r x) (F : Finset (LatticeBond d)) :
    (doubleCurrentLimit β hβ r {ω_b | ∀ b ∈ F, ω_b b = false}).toReal = vacLim β r F := by
  have hcyl : IsFinCyl {ω_b : BondConfig d | ∀ b ∈ F, ω_b b = false} :=
    ⟨F, {s | ∀ b : F, s b = false}, by ext ω_b; simp⟩
  have h1 := (ENNReal.continuousAt_toReal (measure_ne_top (doubleCurrentLimit β hβ r) _)).tendsto.comp
    (doubleCurrentLimit_tendsto_isFinCyl β hβ r hr _ hcyl)
  exact tendsto_nhds_unique h1 (tendsto_doubleCurrent_vac β hβ r hr F)

private lemma doubleCurrentLimit_shift {d : ℕ} (β : ℝ) (hβ : 0 < β)
    (r : Site d → ℝ) (hr : ∀ x, 0 < r x) (z : Site d) :
    (doubleCurrentLimit β hβ r).map (shiftBond z) = doubleCurrentLimit β hβ (shiftAmp z r) := by
  have hmeas_sh : Measurable (shiftBond (d := d) z) :=
    measurable_pi_iff.mpr fun b => measurable_pi_apply (b.1 + z, b.2)
  haveI : IsProbabilityMeasure ((doubleCurrentLimit β hβ r).map (shiftBond z)) :=
    ⟨by rw [Measure.map_apply hmeas_sh MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hr_sh : ∀ x, 0 < shiftAmp z r x := fun x => hr (x + z)
  refine measure_ext_cantor fun A hA => ?_
  rcases hA with ⟨S, Q, rfl⟩
  let elemCyl : (S → Bool) → Set (BondConfig d) := fun s => {ω_b | ∀ b : S, ω_b b.1 = s b}
  have hdisj : Set.PairwiseDisjoint (Finset.univ.filter (fun s : S → Bool => s ∈ Q) : Set (S → Bool))
      elemCyl := by
    intro s₁ _ s₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω_b h1 h2; apply hne; ext b; exact (h1 b).symm.trans (h2 b)
  have hEq : ((fun ω (i : S) => ω i.1) ⁻¹' Q) =
      ⋃ s ∈ Finset.univ.filter (fun s : S → Bool => s ∈ Q), elemCyl s := by
    ext ω_b
    simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      elemCyl, Set.mem_setOf_eq]
    exact ⟨fun h => ⟨fun i => ω_b i.1, h, fun _ => rfl⟩,
           fun ⟨s, hs, hEq⟩ => by have hfn : (fun i : S => ω_b i.1) = s := funext hEq; rwa [hfn]⟩
  rw [hEq,
    measure_biUnion_finset hdisj (fun s _ =>
      isFinCyl_measurableSet ⟨S, {s}, by ext ω_b; simp [elemCyl, funext_iff]⟩),
    measure_biUnion_finset hdisj (fun s _ =>
      isFinCyl_measurableSet ⟨S, {s}, by ext ω_b; simp [elemCyl, funext_iff]⟩)]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hmeas_e : MeasurableSet (elemCyl s) :=
    isFinCyl_measurableSet ⟨S, {s}, by ext ω_b; simp [elemCyl, funext_iff]⟩
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp ?_
  -- Both equal the same inclusion-exclusion of `vacLim`!
  let S0 : Finset (LatticeBond d) := S.filter (fun b => if hb : b ∈ S then s ⟨b, hb⟩ = false else false)
  let S1 : Finset (LatticeBond d) := S.filter (fun b => if hb : b ∈ S then s ⟨b, hb⟩ = true else false)
  have hIE_meas : ∀ (P : Measure (BondConfig d)) [IsProbabilityMeasure P],
      (P (elemCyl s)).toReal =
        ∑ T ∈ S1.powerset, (-1 : ℝ) ^ T.card * (P {ω_b | ∀ b ∈ S0 ∪ T, ω_b b = false}).toReal := by
    intro P _
    have h1 : (P (elemCyl s)).toReal =
        ∫ ω_b, (if ∀ b : S, ω_b b.1 = s b then (1 : ℝ) else 0) ∂P := by
      have hfn : (fun ω_b : BondConfig d => if ∀ b : S, ω_b b.1 = s b then (1 : ℝ) else 0) =
          (elemCyl s).indicator (fun _ => 1) := by ext ω_b; simp [elemCyl, Set.indicator_apply]
      rw [hfn, integral_indicator_const _ hmeas_e, smul_eq_mul, mul_one, Measure.real]
    rw [h1]
    have hIE : ∀ ω_b : BondConfig d,
        (if ∀ b : S, ω_b b.1 = s b then (1 : ℝ) else 0) =
          ∑ T ∈ S1.powerset, (-1 : ℝ) ^ T.card *
            (if ∀ b ∈ S0 ∪ T, ω_b b = false then (1 : ℝ) else 0) := by
      intro ω_b
      have h1' : (if ∀ b : S, ω_b b.1 = s b then (1 : ℝ) else 0) =
          (if ∀ b ∈ S0, ω_b b = false then (1 : ℝ) else 0) *
          ∏ b ∈ S1, (1 + (-1 : ℝ) * (if ω_b b = false then 1 else 0)) := by
        by_cases h0 : ∀ b ∈ S0, ω_b b = false
        · rw [if_pos h0, one_mul]
          by_cases h1'' : ∀ b ∈ S1, ω_b b = true
          · have hall : ∀ b : S, ω_b b.1 = s b := fun b => by
              cases hs : s b
              · exact h0 b.1 (by simp [S0, b.2, hs])
              · exact h1'' b.1 (by simp [S1, b.2, hs])
            rw [if_pos hall]
            symm; refine Finset.prod_eq_one fun b hb => by simp [h1'' b hb]
          · have hnot : ¬ ∀ b : S, ω_b b.1 = s b := by
              intro hall; apply h1''; intro b hb
              have hbS : b ∈ S := (Finset.mem_filter.mp hb).1
              have hsb : s ⟨b, hbS⟩ = true := by simpa [S1, hbS] using (Finset.mem_filter.mp hb).2
              rw [hall ⟨b, hbS⟩, hsb]
            rw [if_neg hnot]
            push_neg at h1''; rcases h1'' with ⟨b₀, hb₀, hne⟩
            have hf : ω_b b₀ = false := by cases h : ω_b b₀ <;> simp [h] at hne ⊢
            symm; refine Finset.prod_eq_zero hb₀ (by simp [hf])
        · have hnot : ¬ ∀ b : S, ω_b b.1 = s b := by
            intro hall; apply h0; intro b hb
            have hbS : b ∈ S := (Finset.mem_filter.mp hb).1
            have hsb : s ⟨b, hbS⟩ = false := by simpa [S0, hbS] using (Finset.mem_filter.mp hb).2
            rw [hall ⟨b, hbS⟩, hsb]
          rw [if_neg h0, if_neg hnot, zero_mul]
      rw [h1', Finset.prod_one_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const]
      have hprod_ind : (∏ b ∈ T, (if ω_b b = false then (1 : ℝ) else 0)) =
          if ∀ b ∈ T, ω_b b = false then 1 else 0 := by
        by_cases hT : ∀ b ∈ T, ω_b b = false
        · rw [if_pos hT]; exact Finset.prod_eq_one fun b hb => by simp [hT b hb]
        · rw [if_neg hT]; push_neg at hT; rcases hT with ⟨b₀, hb₀, hne⟩
          exact Finset.prod_eq_zero hb₀ (by simp [hne])
      rw [hprod_ind]
      by_cases h0 : ∀ b ∈ S0, ω_b b = false <;> by_cases hT : ∀ b ∈ T, ω_b b = false
      · have hU : ∀ b ∈ S0 ∪ T, ω_b b = false := by
          intro b hb; rcases Finset.mem_union.mp hb with h | h; exact h0 b h; exact hT b h
        rw [if_pos h0, if_pos hT, if_pos hU]; ring
      · have hU : ¬ ∀ b ∈ S0 ∪ T, ω_b b = false := fun h => hT fun b hb => h b (Finset.mem_union_right _ hb)
        rw [if_pos h0, if_neg hT, if_neg hU]; ring
      · have hU : ¬ ∀ b ∈ S0 ∪ T, ω_b b = false := fun h => h0 fun b hb => h b (Finset.mem_union_left _ hb)
        rw [if_neg h0, if_pos hT, if_neg hU]; ring
      · have hU : ¬ ∀ b ∈ S0 ∪ T, ω_b b = false := fun h => h0 fun b hb => h b (Finset.mem_union_left _ hb)
        rw [if_neg h0, if_neg hT, if_neg hU]; ring
    simp_rw [hIE]
    rw [integral_finset_sum]
    · refine Finset.sum_congr rfl fun T _ => ?_
      rw [integral_const_mul]
      congr 1
      have hmeas_v : MeasurableSet {ω_b : BondConfig d | ∀ b ∈ S0 ∪ T, ω_b b = false} :=
        isFinCyl_measurableSet ⟨S0 ∪ T, {s' | ∀ b : ↥(S0 ∪ T), s' b = false}, by ext ω_b; simp⟩
      have hfn : (fun ω_b : BondConfig d => if ∀ b ∈ S0 ∪ T, ω_b b = false then (1 : ℝ) else 0) =
          ({ω_b : BondConfig d | ∀ b ∈ S0 ∪ T, ω_b b = false}).indicator (fun _ => 1) := by
        ext ω_b; simp [Set.indicator_apply]
      rw [hfn, integral_indicator_const _ hmeas_v, smul_eq_mul, mul_one, Measure.real]
    · intro T _
      have hmeas_v : MeasurableSet {ω_b : BondConfig d | ∀ b ∈ S0 ∪ T, ω_b b = false} :=
        isFinCyl_measurableSet ⟨S0 ∪ T, {s' | ∀ b : ↥(S0 ∪ T), s' b = false}, by ext ω_b; simp⟩
      have hfn : (fun ω_b : BondConfig d => (-1 : ℝ) ^ T.card *
          if ∀ b ∈ S0 ∪ T, ω_b b = false then (1 : ℝ) else 0) =
          ({ω_b : BondConfig d | ∀ b ∈ S0 ∪ T, ω_b b = false}).indicator (fun _ => (-1 : ℝ) ^ T.card) := by
        ext ω_b; by_cases h : ∀ b ∈ S0 ∪ T, ω_b b = false
        · have hmem : ω_b ∈ {ω_b : BondConfig d | ∀ b ∈ S0 ∪ T, ω_b b = false} := h
          rw [if_pos h, Set.indicator_of_mem hmem]; ring
        · have hnot : ω_b ∉ {ω_b : BondConfig d | ∀ b ∈ S0 ∪ T, ω_b b = false} := h
          rw [if_neg h, Set.indicator_of_notMem hnot]; ring
      rw [hfn]
      exact (integrable_const _).indicator hmeas_v
  rw [hIE_meas ((doubleCurrentLimit β hβ r).map (shiftBond z)),
    hIE_meas (doubleCurrentLimit β hβ (shiftAmp z r))]
  refine Finset.sum_congr rfl fun T _ => ?_
  congr 1
  have hmeas_v : MeasurableSet {ω_b : BondConfig d | ∀ b ∈ S0 ∪ T, ω_b b = false} :=
    isFinCyl_measurableSet ⟨S0 ∪ T, {s' | ∀ b : ↥(S0 ∪ T), s' b = false}, by ext ω_b; simp⟩
  rw [Measure.map_apply hmeas_sh hmeas_v]
  have hpre : shiftBond z ⁻¹' {ω_b | ∀ b ∈ S0 ∪ T, ω_b b = false} =
      {ω_b | ∀ b ∈ (S0 ∪ T).image (fun b => (b.1 + z, b.2)), ω_b b = false} := by
    ext ω_b
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Finset.mem_image, shiftBond]
    constructor
    · rintro h _ ⟨b, hb, rfl⟩; exact h b hb
    · intro h b hb; exact h (b.1 + z, b.2) ⟨b, hb, rfl⟩
  rw [hpre, doubleCurrentLimit_vac_eq β hβ r hr _, doubleCurrentLimit_vac_eq β hβ (shiftAmp z r) hr_sh _,
    vacLim_shift β hβ.le r (fun x => (hr x).le) z (S0 ∪ T)]

private lemma measurable_ciSup_nat_bd {α : Type*} [MeasurableSpace α]
    (f : ℕ → α → ℝ) (hf : ∀ n, Measurable (f n))
    (hbdd : ∀ x, BddAbove (Set.range fun n => f n x)) :
    Measurable (fun x => ⨆ n, f n x) := by
  refine measurable_of_Ioi fun a => ?_
  have hEq : (fun x => ⨆ n, f n x) ⁻¹' Set.Ioi a = ⋃ n : ℕ, (f n) ⁻¹' Set.Ioi a := by
    ext x; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, lt_ciSup_iff (hbdd x)]
  rw [hEq]
  exact MeasurableSet.iUnion fun n => measurableSet_Ioi.preimage (hf n)

private lemma measurable_ciInf_nat_bd {α : Type*} [MeasurableSpace α]
    (f : ℕ → α → ℝ) (hf : ∀ n, Measurable (f n))
    (hbdd : ∀ x, BddBelow (Set.range fun n => f n x)) :
    Measurable (fun x => ⨅ n, f n x) := by
  refine measurable_of_Iio fun a => ?_
  have hEq : (fun x => ⨅ n, f n x) ⁻¹' Set.Iio a = ⋃ n : ℕ, (f n) ⁻¹' Set.Iio a := by
    ext x; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion, ciInf_lt_iff (hbdd x)]
  rw [hEq]
  exact MeasurableSet.iUnion fun n => measurableSet_Iio.preimage (hf n)

private lemma measurable_doubleCurrentLimit {d : ℕ} (β : ℝ) (hβ : 0 < β)
    (B : Set (BondConfig d)) (hB : MeasurableSet B) :
    Measurable (fun r : Site d → ℝ => doubleCurrentLimit β hβ r B) := by
  have hpos_meas : MeasurableSet {r : Site d → ℝ | ∀ x : Site d, 0 < r x} := by
    have hEq : {r : Site d → ℝ | ∀ x : Site d, 0 < r x} = ⋂ x : Site d, {r : Site d → ℝ | 0 < r x} := by
      ext r; simp
    rw [hEq]
    exact MeasurableSet.iInter fun x => measurableSet_Ioi.preimage (measurable_pi_apply x)
  have hmeas_vac : ∀ F : Finset (LatticeBond d),
      Measurable (fun r : Site d → ℝ => vacLim β r F) := by
    intro F
    have hmeas_sp_free : ∀ A : Finset (Site d),
        Measurable (fun r : Site d → ℝ => spinProdFreeLim β r A) := by
      intro A
      -- `spinProdFreeLim β r A = ⨆ L, spinProdFreeBox β r (L + minBoxRadius A) A`
      have hcont_box : ∀ L : ℕ, Continuous (fun r : Site d → ℝ =>
          spinProdFreeBox β r (L + minBoxRadius A) A) := by
        intro L
        have hsub : A ⊆ box (d := d) (L + minBoxRadius A) :=
          (subset_box_minBoxRadius A).trans (box_mono (Nat.le_add_left _ _))
        simp only [spinProdFreeBox, dif_pos hsub]
        unfold isingExpect isingZ isingWeight
        have hcont_H : ∀ σ : box (d := d) (L + minBoxRadius A) → Bool,
            Continuous (fun r : Site d → ℝ =>
              isingEnergy (internalEdgesSub (box (L + minBoxRadius A)))
                (JΛ β r (box (L + minBoxRadius A))) 0 σ) := by
          intro σ
          unfold isingEnergy
          refine Continuous.add (continuous_finset_sum _ fun e _ => Continuous.mul ?_ continuous_const)
            continuous_const
          induction e using Sym2.ind with
          | _ a b =>
            simp only [JΛ, Sym2.map_mk, embeddedCoupling, Sym2.lift_mk]
            exact (continuous_const.mul (continuous_apply a.1)).mul (continuous_apply b.1)
        exact Continuous.div
          (continuous_finset_sum _ fun σ _ => (Real.continuous_exp.comp (hcont_H σ)).mul continuous_const)
          (continuous_finset_sum _ fun σ _ => Real.continuous_exp.comp (hcont_H σ))
          (fun r => (isingZ_pos _ _ _).ne')
      refine measurable_ciSup_nat_bd (fun L r => spinProdFreeBox β r (L + minBoxRadius A) A)
        (fun L => (hcont_box L).measurable) fun r => ⟨1, ?_⟩
      rintro _ ⟨L, rfl⟩
      have hsub : A ⊆ box (d := d) (L + minBoxRadius A) :=
        (subset_box_minBoxRadius A).trans (box_mono (Nat.le_add_left _ _))
      simp only [spinProdFreeBox, dif_pos hsub]
      exact le_trans (le_abs_self _) (abs_isingExpect_le _ _ _ _ 1 fun σ => by
        unfold spinProd; rw [Finset.abs_prod]
        exact le_of_eq (Finset.prod_eq_one fun x _ => by cases σ x <;> simp [isingSpin]))
    have hmeas_sp_plus : ∀ A : Finset (Site d),
        Measurable (fun r : Site d → ℝ => spinProdPlusLim β r A) := by
      intro A
      have hcont_box : ∀ L : ℕ, Continuous (fun r : Site d → ℝ =>
          spinProdPlusBox β r (L + minBoxRadius A) A) := by
        intro L
        have hsub : A ⊆ box (d := d) (L + minBoxRadius A) :=
          (subset_box_minBoxRadius A).trans (box_mono (Nat.le_add_left _ _))
        have heq : (fun r : Site d → ℝ => spinProdPlusBox β r (L + minBoxRadius A) A) =
            fun r => isingExpect (internalEdgesSub (box (L + minBoxRadius A)))
              (JΛ β r (box (L + minBoxRadius A))) (plusField β r (box (L + minBoxRadius A)))
              (spinProd (A.attach.image (fun x => ⟨x.1, hsub x.2⟩))) := by
          ext r; exact spinProdPlusBox_eq_isingExpect β r hsub
        rw [heq]
        unfold isingExpect isingZ isingWeight
        have hcont_H : ∀ σ : box (d := d) (L + minBoxRadius A) → Bool,
            Continuous (fun r : Site d → ℝ =>
              isingEnergy (internalEdgesSub (box (L + minBoxRadius A)))
                (JΛ β r (box (L + minBoxRadius A))) (plusField β r (box (L + minBoxRadius A))) σ) := by
          intro σ
          unfold isingEnergy
          refine Continuous.add (continuous_finset_sum _ fun e _ => Continuous.mul ?_ continuous_const)
            (continuous_finset_sum _ fun x _ => Continuous.mul ?_ continuous_const)
          · induction e using Sym2.ind with
            | _ a b =>
              simp only [JΛ, Sym2.map_mk, embeddedCoupling, Sym2.lift_mk]
              exact (continuous_const.mul (continuous_apply a.1)).mul (continuous_apply b.1)
          · unfold plusField
            exact continuous_finset_sum _ fun y _ =>
              (continuous_const.mul (continuous_apply x.1)).mul (continuous_apply y)
        exact Continuous.div
          (continuous_finset_sum _ fun σ _ => (Real.continuous_exp.comp (hcont_H σ)).mul continuous_const)
          (continuous_finset_sum _ fun σ _ => Real.continuous_exp.comp (hcont_H σ))
          (fun r => (isingZ_pos _ _ _).ne')
      refine measurable_ciInf_nat_bd (fun L r => spinProdPlusBox β r (L + minBoxRadius A) A)
        (fun L => (hcont_box L).measurable) fun r => ⟨-1, ?_⟩
      rintro _ ⟨L, rfl⟩
      dsimp only
      have hsub : A ⊆ box (d := d) (L + minBoxRadius A) :=
        (subset_box_minBoxRadius A).trans (box_mono (Nat.le_add_left _ _))
      rw [spinProdPlusBox_eq_isingExpect β r hsub]
      exact neg_le_of_abs_le (abs_isingExpect_le _ _ _ _ 1 fun σ => by
        unfold spinProd; rw [Finset.abs_prod]
        exact le_of_eq (Finset.prod_eq_one fun x _ => by cases σ x <;> simp [isingSpin]))
    unfold vacLim
    have hcont_c : ∀ b : LatticeBond d,
        Continuous (fun r : Site d → ℝ => embeddedCoupling β r (bondEdge b)) := fun b => by
      simp only [embeddedCoupling, bondEdge, Sym2.lift_mk]
      exact (continuous_const.mul (continuous_apply b.1)).mul (continuous_apply (b.1 + unitStep b.2))
    refine Measurable.mul
      (Finset.measurable_sum _ fun S _ => Measurable.mul
        (Measurable.mul
          (Finset.measurable_prod _ fun b _ => (Real.continuous_cosh.comp (hcont_c b)).measurable)
          (Finset.measurable_prod _ fun b _ => (Real.continuous_sinh.comp (hcont_c b)).neg.measurable))
        (hmeas_sp_free _))
      (Finset.measurable_sum _ fun S _ => Measurable.mul
        (Measurable.mul
          (Finset.measurable_prod _ fun b _ => (Real.continuous_cosh.comp (hcont_c b)).measurable)
          (Finset.measurable_prod _ fun b _ => (Real.continuous_sinh.comp (hcont_c b)).neg.measurable))
        (hmeas_sp_plus _))
  refine MeasurableSpace.induction_on_inter
    measurableSpace_pi_eq_generateFrom_isFinCyl isPiSystem_isFinCyl
    (by simp) ?_ ?_ ?_ B hB
  · rintro A ⟨S, Q, rfl⟩
    let elemCyl : (S → Bool) → Set (BondConfig d) := fun s => {ω_b | ∀ b : S, ω_b b.1 = s b}
    have hdisj : Set.PairwiseDisjoint (Finset.univ.filter (fun s : S → Bool => s ∈ Q) : Set (S → Bool))
        elemCyl := by
      intro s₁ _ s₂ _ hne; rw [Function.onFun, Set.disjoint_left]
      intro ω_b h1 h2; apply hne; ext b; exact (h1 b).symm.trans (h2 b)
    have hEq : ((fun ω (i : S) => ω i.1) ⁻¹' Q) =
        ⋃ s ∈ Finset.univ.filter (fun s : S → Bool => s ∈ Q), elemCyl s := by
      ext ω_b
      simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        elemCyl, Set.mem_setOf_eq]
      exact ⟨fun h => ⟨fun i => ω_b i.1, h, fun _ => rfl⟩,
             fun ⟨s, hs, hEq⟩ => by have hfn : (fun i : S => ω_b i.1) = s := funext hEq; rwa [hfn]⟩
    simp_rw [hEq, measure_biUnion_finset hdisj (fun s _ =>
      isFinCyl_measurableSet ⟨S, {s}, by ext ω_b; simp [elemCyl, funext_iff]⟩)]
    refine Finset.measurable_sum _ fun s _ => ?_
    let S0 : Finset (LatticeBond d) := S.filter (fun b => if hb : b ∈ S then s ⟨b, hb⟩ = false else false)
    let S1 : Finset (LatticeBond d) := S.filter (fun b => if hb : b ∈ S then s ⟨b, hb⟩ = true else false)
    have hval : (fun r : Site d → ℝ => doubleCurrentLimit β hβ r (elemCyl s)) =
        fun r => if ∀ x, 0 < r x then
          ENNReal.ofReal (∑ T ∈ S1.powerset, (-1 : ℝ) ^ T.card * vacLim β r (S0 ∪ T))
        else Measure.dirac (fun _ => false) (elemCyl s) := by
      ext r
      by_cases hr : ∀ x, 0 < r x
      · rw [if_pos hr]
        have hmeas_e : MeasurableSet (elemCyl s) :=
          isFinCyl_measurableSet ⟨S, {s}, by ext ω_b; simp [elemCyl, funext_iff]⟩
        have hreal : (doubleCurrentLimit β hβ r (elemCyl s)).toReal =
            ∑ T ∈ S1.powerset, (-1 : ℝ) ^ T.card * vacLim β r (S0 ∪ T) := by
          have h1 : (doubleCurrentLimit β hβ r (elemCyl s)).toReal =
              ∫ ω_b, (if ∀ b : S, ω_b b.1 = s b then (1 : ℝ) else 0) ∂(doubleCurrentLimit β hβ r) := by
            have hfn : (fun ω_b : BondConfig d => if ∀ b : S, ω_b b.1 = s b then (1 : ℝ) else 0) =
                (elemCyl s).indicator (fun _ => 1) := by ext ω_b; simp [elemCyl, Set.indicator_apply]
            rw [hfn, integral_indicator_const _ hmeas_e, smul_eq_mul, mul_one, Measure.real]
          rw [h1]
          have hIE : ∀ ω_b : BondConfig d,
              (if ∀ b : S, ω_b b.1 = s b then (1 : ℝ) else 0) =
                ∑ T ∈ S1.powerset, (-1 : ℝ) ^ T.card *
                  (if ∀ b ∈ S0 ∪ T, ω_b b = false then (1 : ℝ) else 0) := by
            intro ω_b
            have h1' : (if ∀ b : S, ω_b b.1 = s b then (1 : ℝ) else 0) =
                (if ∀ b ∈ S0, ω_b b = false then (1 : ℝ) else 0) *
                ∏ b ∈ S1, (1 + (-1 : ℝ) * (if ω_b b = false then 1 else 0)) := by
              by_cases h0 : ∀ b ∈ S0, ω_b b = false
              · rw [if_pos h0, one_mul]
                by_cases h1'' : ∀ b ∈ S1, ω_b b = true
                · have hall : ∀ b : S, ω_b b.1 = s b := fun b => by
                    cases hs : s b
                    · exact h0 b.1 (by simp [S0, b.2, hs])
                    · exact h1'' b.1 (by simp [S1, b.2, hs])
                  rw [if_pos hall]; symm; exact Finset.prod_eq_one fun b hb => by simp [h1'' b hb]
                · have hnot : ¬ ∀ b : S, ω_b b.1 = s b := by
                    intro hall; apply h1''; intro b hb
                    have hbS : b ∈ S := (Finset.mem_filter.mp hb).1
                    have hsb : s ⟨b, hbS⟩ = true := by simpa [S1, hbS] using (Finset.mem_filter.mp hb).2
                    rw [hall ⟨b, hbS⟩, hsb]
                  rw [if_neg hnot]; push_neg at h1''; rcases h1'' with ⟨b₀, hb₀, hne⟩
                  have hf : ω_b b₀ = false := by cases h : ω_b b₀ <;> simp [h] at hne ⊢
                  symm; exact Finset.prod_eq_zero hb₀ (by simp [hf])
              · have hnot : ¬ ∀ b : S, ω_b b.1 = s b := by
                  intro hall; apply h0; intro b hb
                  have hbS : b ∈ S := (Finset.mem_filter.mp hb).1
                  have hsb : s ⟨b, hbS⟩ = false := by simpa [S0, hbS] using (Finset.mem_filter.mp hb).2
                  rw [hall ⟨b, hbS⟩, hsb]
                rw [if_neg h0, if_neg hnot, zero_mul]
            rw [h1', Finset.prod_one_add, Finset.mul_sum]
            refine Finset.sum_congr rfl fun T _ => ?_
            rw [Finset.prod_mul_distrib, Finset.prod_const]
            have hprod_ind : (∏ b ∈ T, (if ω_b b = false then (1 : ℝ) else 0)) =
                if ∀ b ∈ T, ω_b b = false then 1 else 0 := by
              by_cases hT : ∀ b ∈ T, ω_b b = false
              · rw [if_pos hT]; exact Finset.prod_eq_one fun b hb => by simp [hT b hb]
              · rw [if_neg hT]; push_neg at hT; rcases hT with ⟨b₀, hb₀, hne⟩
                exact Finset.prod_eq_zero hb₀ (by simp [hne])
            rw [hprod_ind]
            by_cases h0 : ∀ b ∈ S0, ω_b b = false <;> by_cases hT : ∀ b ∈ T, ω_b b = false
            · have hU : ∀ b ∈ S0 ∪ T, ω_b b = false := by
                intro b hb; rcases Finset.mem_union.mp hb with h | h; exact h0 b h; exact hT b h
              rw [if_pos h0, if_pos hT, if_pos hU]; ring
            · have hU : ¬ ∀ b ∈ S0 ∪ T, ω_b b = false := fun h => hT fun b hb => h b (Finset.mem_union_right _ hb)
              rw [if_pos h0, if_neg hT, if_neg hU]; ring
            · have hU : ¬ ∀ b ∈ S0 ∪ T, ω_b b = false := fun h => h0 fun b hb => h b (Finset.mem_union_left _ hb)
              rw [if_neg h0, if_pos hT, if_neg hU]; ring
            · have hU : ¬ ∀ b ∈ S0 ∪ T, ω_b b = false := fun h => h0 fun b hb => h b (Finset.mem_union_left _ hb)
              rw [if_neg h0, if_neg hT, if_neg hU]; ring
          simp_rw [hIE]
          rw [integral_finset_sum]
          · refine Finset.sum_congr rfl fun T _ => ?_
            rw [integral_const_mul, ← doubleCurrentLimit_vac_eq β hβ r hr (S0 ∪ T)]
            congr 1
            have hmeas_v : MeasurableSet {ω_b : BondConfig d | ∀ b ∈ S0 ∪ T, ω_b b = false} :=
              isFinCyl_measurableSet ⟨S0 ∪ T, {s' | ∀ b : ↥(S0 ∪ T), s' b = false}, by ext ω_b; simp⟩
            have hfn : (fun ω_b : BondConfig d => if ∀ b ∈ S0 ∪ T, ω_b b = false then (1 : ℝ) else 0) =
                ({ω_b : BondConfig d | ∀ b ∈ S0 ∪ T, ω_b b = false}).indicator (fun _ => 1) := by
              ext ω_b; simp [Set.indicator_apply]
            rw [hfn, integral_indicator_const _ hmeas_v, smul_eq_mul, mul_one, Measure.real]
          · intro T _
            have hmeas_v : MeasurableSet {ω_b : BondConfig d | ∀ b ∈ S0 ∪ T, ω_b b = false} :=
              isFinCyl_measurableSet ⟨S0 ∪ T, {s' | ∀ b : ↥(S0 ∪ T), s' b = false}, by ext ω_b; simp⟩
            have hfn : (fun ω_b : BondConfig d => (-1 : ℝ) ^ T.card *
                if ∀ b ∈ S0 ∪ T, ω_b b = false then (1 : ℝ) else 0) =
                ({ω_b : BondConfig d | ∀ b ∈ S0 ∪ T, ω_b b = false}).indicator (fun _ => (-1 : ℝ) ^ T.card) := by
              ext ω_b; by_cases h : ∀ b ∈ S0 ∪ T, ω_b b = false
              · have hmem : ω_b ∈ {ω_b : BondConfig d | ∀ b ∈ S0 ∪ T, ω_b b = false} := h
                rw [if_pos h, Set.indicator_of_mem hmem]; ring
              · have hnot : ω_b ∉ {ω_b : BondConfig d | ∀ b ∈ S0 ∪ T, ω_b b = false} := h
                rw [if_neg h, Set.indicator_of_notMem hnot]; ring
            rw [hfn]; exact (integrable_const _).indicator hmeas_v
        rw [← hreal, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      · simp [doubleCurrentLimit, hr]
    rw [hval]
    exact Measurable.ite hpos_meas
      (ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ fun T _ =>
        measurable_const.mul (hmeas_vac (S0 ∪ T))))
      measurable_const
  · intro t ht hm
    have hEq : (fun r : Site d → ℝ => doubleCurrentLimit β hβ r tᶜ) =
        fun r => 1 - doubleCurrentLimit β hβ r t := by
      ext r; rw [measure_compl ht (measure_ne_top _ _), measure_univ]
    rw [hEq]
    exact measurable_const.sub hm
  · intro f hdisj hf hm
    have hEq : (fun r : Site d → ℝ => doubleCurrentLimit β hβ r (⋃ i, f i)) =
        fun r => ∑' i, doubleCurrentLimit β hβ r (f i) := by
      ext r; exact measure_iUnion hdisj hf
    rw [hEq]
    exact Measurable.ennreal_tsum hm

private lemma doubleCurrentLimit_open_dom {d : ℕ} (β : ℝ) (hβ : 0 < β)
    (r : Site d → ℝ) (hr : ∀ x, 0 < r x) (F : Finset (LatticeBond d)) :
    let c := (∏ b ∈ F, min (1 : ℝ) ((embeddedCoupling β r (bondEdge b)) ^ 2 / 2)) / (2 : ℝ) ^ F.card
    0 < c ∧ ∀ N : Set (BondConfig d), MeasurableSet N →
      ENNReal.ofReal c * doubleCurrentLimit β hβ r (openBonds F ⁻¹' N) ≤
        doubleCurrentLimit β hβ r N := by
  let c : ℝ := (∏ b ∈ F, min (1 : ℝ) ((embeddedCoupling β r (bondEdge b)) ^ 2 / 2)) / (2 : ℝ) ^ F.card
  have hc_pos : 0 < c := by
    refine div_pos (Finset.prod_pos fun b _ => lt_min zero_lt_one ?_) (by positivity)
    have hJ : 0 < embeddedCoupling β r (bondEdge b) := by
      simp only [embeddedCoupling, bondEdge, Sym2.lift_mk]
      exact mul_pos (mul_pos hβ (hr b.1)) (hr (b.1 + unitStep b.2))
    positivity
  refine ⟨hc_pos, ?_⟩
  have hmeas_open : Measurable (openBonds F) :=
    measurable_pi_iff.mpr fun b => by
      by_cases hb : b ∈ F
      · simp [openBonds, hb]
      · simp [openBonds, hb]; exact measurable_pi_apply b
  let ν₁ : Measure (BondConfig d) := ENNReal.ofReal c • (doubleCurrentLimit β hβ r).map (openBonds F)
  haveI : IsFiniteMeasure ν₁ := ⟨by
    simp only [ν₁, Measure.smul_apply, smul_eq_mul, Measure.map_apply hmeas_open MeasurableSet.univ,
      Set.preimage_univ, measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top⟩
  have hle_cyl : ∀ A : Set (BondConfig d), IsFinCyl A → ν₁ A ≤ doubleCurrentLimit β hβ r A := by
    intro A hA
    have hA_meas := isFinCyl_measurableSet hA
    have hopen_cyl : IsFinCyl (openBonds F ⁻¹' A) := by
      rcases hA with ⟨S, Q, rfl⟩
      refine ⟨S, {s | (fun b : S => if b.1 ∈ F then true else s b) ∈ Q}, ?_⟩
      ext ω_b; simp [openBonds]
    rw [show ν₁ A = ENNReal.ofReal c * doubleCurrentLimit β hβ r (openBonds F ⁻¹' A) by
      simp [ν₁, Measure.map_apply hmeas_open hA_meas]]
    have hlim_lhs : Tendsto (fun L =>
        ENNReal.ofReal c * doubleCurrentMeasureBox β r L (openBonds F ⁻¹' A))
        atTop (nhds (ENNReal.ofReal c * doubleCurrentLimit β hβ r (openBonds F ⁻¹' A))) :=
      ENNReal.Tendsto.const_mul (doubleCurrentLimit_tendsto_isFinCyl β hβ r hr _ hopen_cyl)
        (Or.inr ENNReal.ofReal_ne_top)
    have hlim_rhs := doubleCurrentLimit_tendsto_isFinCyl β hβ r hr A hA
    refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
    let R₀ : ℕ := F.sup (fun b => max (linfNorm b.1) (linfNorm (b.1 + unitStep b.2)))
    filter_upwards [Filter.eventually_ge_atTop R₀] with (L : ℕ) hL
    have hF_in : ∀ b ∈ F, b.1 ∈ box (d := d) L ∧ b.1 + unitStep b.2 ∈ box (d := d) L := fun b hb => by
      have hle : max (linfNorm b.1) (linfNorm (b.1 + unitStep b.2)) ≤ L :=
        le_trans (Finset.le_sup (f := fun b => max (linfNorm b.1) (linfNorm (b.1 + unitStep b.2))) hb) hL
      exact ⟨mem_box_iff.mpr (le_trans (le_max_left _ _) hle),
        mem_box_iff.mpr (le_trans (le_max_right _ _) hle)⟩
    let E := internalEdgesSub (box (d := d) L)
    let J := JΛ β r (box (d := d) L)
    let h := plusField β r (box (d := d) L)
    let Fsub : Finset (Sym2 (box (d := d) L)) :=
      F.attach.image fun b =>
        s(⟨b.1.1, (hF_in b.1 b.2).1⟩, ⟨b.1.1 + unitStep b.1.2, (hF_in b.1 b.2).2⟩)
    have hFsub_sub : Fsub ⊆ E := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨b, _, rfl⟩
      rw [mem_internalEdgesSub_iff, Sym2.map_mk, mem_internalEdges_iff_nn]
      exact ⟨(hF_in b.1 b.2).1, (hF_in b.1 b.2).2, mem_nnNeighbors_iff.mpr ⟨b.1.2, Or.inl rfl⟩⟩
    have hFsub_card : Fsub.card = F.card := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_attach
      · intro b₁ b₂ hEq
        have := congrArg (Sym2.map Subtype.val) hEq
        simp only [Sym2.map_mk] at this
        exact Subtype.ext (bondEdge_injective this)
    have hprod_eq : (∏ e ∈ Fsub, min (1 : ℝ) (J e ^ 2 / 2)) =
        ∏ b ∈ F, min (1 : ℝ) ((embeddedCoupling β r (bondEdge b)) ^ 2 / 2) := by
      rw [Finset.prod_image]
      · rw [← Finset.prod_attach F]
        refine Finset.prod_congr rfl fun b _ => by simp [J, JΛ, bondEdge]
      · intro b₁ _ b₂ _ hEq
        have := congrArg (Sym2.map Subtype.val) hEq
        simp only [Sym2.map_mk] at this
        exact Subtype.ext (bondEdge_injective this)
    have htoBond_union : ∀ U : Finset (Sym2 (box (d := d) L)),
        toBondConfig L (U ∪ Fsub) = openBonds F (toBondConfig L U) := by
      intro U; ext b
      by_cases hb : b ∈ F
      · simp only [openBonds, if_pos hb, toBondConfig, decide_eq_true_eq, Finset.mem_image]
        refine ⟨s(⟨b.1, (hF_in b hb).1⟩, ⟨b.1 + unitStep b.2, (hF_in b hb).2⟩),
          Finset.mem_union_right U (Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_attach _ _, rfl⟩), rfl⟩
      · simp only [openBonds, if_neg hb, toBondConfig]
        congr 1; apply propext
        simp only [Finset.mem_image, Finset.mem_union]
        constructor
        · rintro ⟨e, heU | heF, hEq⟩
          · exact ⟨e, heU, hEq⟩
          · rcases Finset.mem_image.mp heF with ⟨b', _, rfl⟩
            have hbEq : b' = ⟨b, by
              have h1 := bondEdge_injective (by simpa [bondEdge] using hEq)
              exact h1 ▸ b'.2⟩ := Subtype.ext (bondEdge_injective (by simpa [bondEdge] using hEq))
            exact (hb (by
              have h1 := bondEdge_injective (by simpa [bondEdge] using hEq)
              exact h1 ▸ b'.2)).elim
        · rintro ⟨e, heU, hEq⟩; exact ⟨e, Or.inl heU, hEq⟩
    have hdom := doubleCurrent_open_edges_dom E J h
      (fun e he => not_isDiag_of_mem_internalEdgesSub he)
      (fun e _ => JΛ_pos hβ hr _ e)
      (plusField_nonneg hβ.le (fun x => (hr x).le) _)
      Fsub hFsub_sub (fun U => toBondConfig L U ∈ A)
    simp_rw [htoBond_union] at hdom
    rw [hprod_eq, hFsub_card] at hdom
    haveI : IsProbabilityMeasure (doubleCurrentMeasureBox β r L) :=
      doubleCurrentMeasureBox_isProbabilityMeasure hβ hr L
    have hreal_le : c * (doubleCurrentMeasureBox β r L (openBonds F ⁻¹' A)).toReal ≤
        (doubleCurrentMeasureBox β r L A).toReal := by
      rw [doubleCurrentMeasureBox_apply_real hβ hr L _ (isFinCyl_measurableSet hopen_cyl),
        doubleCurrentMeasureBox_apply_real hβ hr L _ hA_meas]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ F.card := by positivity
      dsimp only [c]
      rw [div_mul_eq_mul_div, div_le_iff₀ h2pos, mul_comm _ ((2 : ℝ) ^ F.card)]
      simpa [Set.mem_preimage] using hdom
    rw [← ENNReal.ofReal_toReal (measure_ne_top (doubleCurrentMeasureBox β r L) _),
      ← ENNReal.ofReal_toReal (measure_ne_top (doubleCurrentMeasureBox β r L) A),
      ← ENNReal.ofReal_mul hc_pos.le]
    exact ENNReal.ofReal_le_ofReal hreal_le
  intro N hN
  have h1 := measure_le_of_le_isFinCyl hle_cyl N hN
  simpa [ν₁, Measure.map_apply hmeas_open hN] using h1

private def openBondGraphInBox {d : ℕ} (Λ : Finset (Site d)) (ω_b : BondConfig d) :
    SimpleGraph (Site d) where
  Adj u v := u ∈ Λ ∧ v ∈ Λ ∧ (openBondGraph ω_b).Adj u v
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun u h => (openBondGraph ω_b).loopless.irrefl u h.2.2⟩

private lemma openBondGraph_toBondConfig_adj {d : ℕ} (L : ℕ)
    (U : Finset (Sym2 (box (d := d) L))) (hU : U ⊆ internalEdgesSub (box (d := d) L))
    (u v : Site d) :
    (openBondGraph (toBondConfig L U)).Adj u v ↔
      ∃ (hu : u ∈ box (d := d) L) (hv : v ∈ box (d := d) L),
        (edgeSetGraph U).Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  constructor
  · rintro (⟨i, rfl, hopen⟩ | ⟨i, rfl, hopen⟩)
    · simp only [toBondConfig, decide_eq_true_eq, Finset.mem_image] at hopen
      rcases hopen with ⟨e, heU, hEq⟩
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Sym2.map_mk, bondEdge, Sym2.eq_iff] at hEq
        have hne : u ≠ u + unitStep i := by
          intro h; have := congrFun h i; simp [unitStep] at this
        rcases hEq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have hu : u ∈ box (d := d) L := ha ▸ a.2
          have hv : u + unitStep i ∈ box (d := d) L := hb ▸ b.2
          refine ⟨hu, hv, fun h => hne (congrArg Subtype.val h), ?_⟩
          have ha_sub : (⟨u, hu⟩ : box (d := d) L) = a := Subtype.ext ha.symm
          have hb_sub : (⟨u + unitStep i, hv⟩ : box (d := d) L) = b := Subtype.ext hb.symm
          rwa [ha_sub, hb_sub]
        · have hu : u ∈ box (d := d) L := hb ▸ b.2
          have hv : u + unitStep i ∈ box (d := d) L := ha ▸ a.2
          refine ⟨hu, hv, fun h => hne (congrArg Subtype.val h), ?_⟩
          have hb_sub : (⟨u, hu⟩ : box (d := d) L) = b := Subtype.ext hb.symm
          have ha_sub : (⟨u + unitStep i, hv⟩ : box (d := d) L) = a := Subtype.ext ha.symm
          rw [hb_sub, ha_sub, Sym2.eq_swap]; exact heU
    · simp only [toBondConfig, decide_eq_true_eq, Finset.mem_image] at hopen
      rcases hopen with ⟨e, heU, hEq⟩
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Sym2.map_mk, bondEdge, Sym2.eq_iff] at hEq
        have hne : v + unitStep i ≠ v := by
          intro h; have := congrFun h i; simp [unitStep] at this
        rcases hEq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have hv : v ∈ box (d := d) L := ha ▸ a.2
          have hu : v + unitStep i ∈ box (d := d) L := hb ▸ b.2
          refine ⟨hu, hv, fun h => hne (congrArg Subtype.val h), ?_⟩
          have ha_sub : (⟨v, hv⟩ : box (d := d) L) = a := Subtype.ext ha.symm
          have hb_sub : (⟨v + unitStep i, hu⟩ : box (d := d) L) = b := Subtype.ext hb.symm
          rw [hb_sub, ha_sub, Sym2.eq_swap]; exact heU
        · have hv : v ∈ box (d := d) L := hb ▸ b.2
          have hu : v + unitStep i ∈ box (d := d) L := ha ▸ a.2
          refine ⟨hu, hv, fun h => hne (congrArg Subtype.val h), ?_⟩
          have hb_sub : (⟨v, hv⟩ : box (d := d) L) = b := Subtype.ext hb.symm
          have ha_sub : (⟨v + unitStep i, hu⟩ : box (d := d) L) = a := Subtype.ext ha.symm
          rwa [ha_sub, hb_sub]
  · rintro ⟨hu, hv, hne, hmem⟩
    have hnn := (mem_internalEdges_iff_nn.mp (mem_internalEdgesSub_iff.mp (hU hmem))).2.2
    rcases mem_nnNeighbors_iff.mp hnn with ⟨i, hstep | hstep⟩
    · have hstep' : v = u + unitStep i := hstep
      left
      refine ⟨i, hstep', ?_⟩
      simp only [toBondConfig, decide_eq_true_eq, Finset.mem_image]
      refine ⟨s(⟨u, hu⟩, ⟨v, hv⟩), hmem, ?_⟩
      simp [Sym2.map_mk, bondEdge, hstep']
    · have hstep' : v = u - unitStep i := hstep
      have huv' : u = v + unitStep i := by rw [hstep']; abel
      right
      refine ⟨i, huv', ?_⟩
      simp only [toBondConfig, decide_eq_true_eq, Finset.mem_image]
      refine ⟨s(⟨u, hu⟩, ⟨v, hv⟩), hmem, ?_⟩
      simp only [Sym2.map_mk, bondEdge, Sym2.eq_iff]
      right; exact ⟨huv', trivial⟩

private lemma openBondGraph_toBondConfig_reachable {d : ℕ} (L : ℕ)
    (U : Finset (Sym2 (box (d := d) L))) (hU : U ⊆ internalEdgesSub (box (d := d) L))
    (x y : box (d := d) L) :
    (openBondGraph (toBondConfig L U)).Reachable x.1 y.1 ↔ (edgeSetGraph U).Reachable x y := by
  constructor
  · rintro ⟨p⟩
    have hwalk : ∀ (a b : Site d) (q : (openBondGraph (toBondConfig L U)).Walk a b)
        (ha : a ∈ box (d := d) L) (hb : b ∈ box (d := d) L),
        (edgeSetGraph U).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b q
      induction q with
      | nil => intro ha hb; exact SimpleGraph.Reachable.refl _
      | @cons a c b hadj q' ih =>
        intro ha hb
        rcases (openBondGraph_toBondConfig_adj L U hU a c).mp hadj with ⟨ha', hc', hEdge⟩
        exact hEdge.reachable.trans (ih hc' hb)
    exact hwalk x.1 y.1 p x.2 y.2
  · rintro ⟨p⟩
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a c b hadj _ ih =>
      have hadj' : (openBondGraph (toBondConfig L U)).Adj a.1 c.1 :=
        (openBondGraph_toBondConfig_adj L U hU a.1 c.1).mpr ⟨a.2, c.2, hadj⟩
      exact hadj'.reachable.trans ih

private lemma doubleCurrentLimit_conn_le_free {d : ℕ} (β : ℝ) (hβ : 0 < β)
    (r : Site d → ℝ) (hr : ∀ x, 0 < r x) (x y : Site d) :
    (doubleCurrentLimit β hβ r {ω_b | (openBondGraph ω_b).Reachable x y}).toReal ≤
      freeTwoPointLim β r x y := by
  let ConnM : ℕ → Set (BondConfig d) := fun M =>
    {ω_b | (openBondGraphInBox (box (d := d) M) ω_b).Reachable x y}
  have hConn_cyl : ∀ M, IsFinCyl (ConnM M) := by
    intro M
    let S : Finset (LatticeBond d) := box (d := d) M ×ˢ Finset.univ
    refine ⟨S, {s | (openBondGraphInBox (box (d := d) M)
      (fun b => if hb : b ∈ S then s ⟨b, hb⟩ else false)).Reachable x y}, ?_⟩
    ext ω_b
    simp only [Set.mem_preimage, Set.mem_setOf_eq, ConnM]
    have hgr : openBondGraphInBox (box (d := d) M)
        (fun b => if hb : b ∈ S then ω_b b else false) =
        openBondGraphInBox (box (d := d) M) ω_b := by
      ext u v
      simp only [openBondGraphInBox, openBondGraph, S, Finset.mem_product, Finset.mem_univ,
        and_true]
      constructor
      · rintro ⟨hu, hv, ⟨i, rfl, h1⟩ | ⟨i, rfl, h1⟩⟩
        · exact ⟨hu, hv, Or.inl ⟨i, rfl, by simpa [hu] using h1⟩⟩
        · exact ⟨hu, hv, Or.inr ⟨i, rfl, by simpa [hv] using h1⟩⟩
      · rintro ⟨hu, hv, ⟨i, rfl, h1⟩ | ⟨i, rfl, h1⟩⟩
        · exact ⟨hu, hv, Or.inl ⟨i, rfl, by simpa [hu] using h1⟩⟩
        · exact ⟨hu, hv, Or.inr ⟨i, rfl, by simpa [hv] using h1⟩⟩
    rw [hgr]
  have hConn_mono : Monotone ConnM := by
    intro M₁ M₂ hM ω_b hreach
    have hle : openBondGraphInBox (box (d := d) M₁) ω_b ≤ openBondGraphInBox (box (d := d) M₂) ω_b :=
      fun u v huv => ⟨box_mono hM huv.1, box_mono hM huv.2.1, huv.2.2⟩
    exact hreach.mono hle
  have hConn_union : {ω_b : BondConfig d | (openBondGraph ω_b).Reachable x y} = ⋃ M : ℕ, ConnM M := by
    ext ω_b
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, ConnM]
    constructor
    · rintro ⟨p⟩
      let M : ℕ := p.support.toFinset.sup linfNorm
      refine ⟨M, ⟨?_⟩⟩
      have hsub : ∀ {a b : Site d} (q : (openBondGraph ω_b).Walk a b),
          (∀ v ∈ q.support, linfNorm v ≤ M) → (openBondGraphInBox (box (d := d) M) ω_b).Walk a b := by
        intro a b q
        induction q with
        | nil => intro _; exact SimpleGraph.Walk.nil
        | @cons a c b hadj q' ih =>
          intro hsupp
          have ha : a ∈ box (d := d) M := mem_box_iff.mpr (hsupp a (by simp))
          have hc : c ∈ box (d := d) M := mem_box_iff.mpr (hsupp c (by simp))
          exact SimpleGraph.Walk.cons ⟨ha, hc, hadj⟩ (ih fun v hv => hsupp v (by simp [hv]))
      exact hsub p (fun v hv => Finset.le_sup (f := linfNorm) (List.mem_toFinset.mpr hv))
    · rintro ⟨M, hreach⟩
      have hle : openBondGraphInBox (box (d := d) M) ω_b ≤ openBondGraph ω_b := fun _ _ huv => huv.2.2
      exact hreach.mono hle
  have hM_le : ∀ M, (doubleCurrentLimit β hβ r (ConnM M)).toReal ≤ freeTwoPointLim β r x y := by
    intro M
    have hlim_lhs : Tendsto (fun L => (doubleCurrentMeasureBox β r L (ConnM M)).toReal) atTop
        (nhds (doubleCurrentLimit β hβ r (ConnM M)).toReal) :=
      (ENNReal.continuousAt_toReal
        (measure_ne_top (doubleCurrentLimit β hβ r) (ConnM M))).tendsto.comp
        (doubleCurrentLimit_tendsto_isFinCyl β hβ r hr (ConnM M) (hConn_cyl M))
    have hlim_rhs := tendsto_freeTwoPointBox hβ.le (fun z => (hr z).le) x y
    refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
    filter_upwards [Filter.eventually_ge_atTop (max M (max (linfNorm x) (linfNorm y)))] with (L : ℕ) hL
    have hx : x ∈ box (d := d) L := mem_box_iff.mpr (le_trans (le_trans (le_max_left _ _) (le_max_right M _)) hL)
    have hy : y ∈ box (d := d) L := mem_box_iff.mpr (le_trans (le_trans (le_max_right _ _) (le_max_right M _)) hL)
    rw [doubleCurrentMeasureBox_apply_real hβ hr L _ (isFinCyl_measurableSet (hConn_cyl M))]
    simp only [freeTwoPointBox, dif_pos hx, dif_pos hy]
    let E := internalEdgesSub (box (d := d) L)
    let J := JΛ β r (box (d := d) L)
    let h := plusField β r (box (d := d) L)
    have hsw := (doubleCurrent_switch_conn E J h
      (fun e he => not_isDiag_of_mem_internalEdgesSub he)
      (fun e _ => JΛ_pos hβ hr _ e)
      (plusField_nonneg hβ.le (fun z => (hr z).le) _) ⟨x, hx⟩ ⟨y, hy⟩).2
    refine le_trans ?_ hsw
    -- Monotonicity of `doubleCurrentExpect`: `ConnM M ⊆ {connected in box L}`
    have hmono_dc : doubleCurrentExpect E J h (fun U => if toBondConfig L U ∈ ConnM M then 1 else 0) ≤
        doubleCurrentExpect E J h (fun U => if (edgeSetGraph U).Reachable ⟨x, hx⟩ ⟨y, hy⟩ then 1 else 0) := by
      have hdiff_nn := doubleCurrentExpect_nonneg E J h
        (fun e he => not_isDiag_of_mem_internalEdgesSub he)
        (fun e _ => JΛ_pos hβ hr _ e)
        (plusField_nonneg hβ.le (fun z => (hr z).le) _)
        (fun U => if U ⊆ E then
          (if (edgeSetGraph U).Reachable ⟨x, hx⟩ ⟨y, hy⟩ then (1 : ℝ) else 0) -
          (if toBondConfig L U ∈ ConnM M then 1 else 0) else 0)
        (fun U => by
          by_cases hUE : U ⊆ E
          · rw [if_pos hUE]
            by_cases hreach : (edgeSetGraph U).Reachable ⟨x, hx⟩ ⟨y, hy⟩
            · rw [if_pos hreach]; split_ifs <;> norm_num
            · rw [if_neg hreach]
              by_cases hconn : toBondConfig L U ∈ ConnM M
              · exfalso; apply hreach
                have hle : openBondGraphInBox (box (d := d) M) (toBondConfig L U) ≤ openBondGraph (toBondConfig L U) :=
                  fun _ _ huv => huv.2.2
                have hconn' : (openBondGraphInBox (box (d := d) M) (toBondConfig L U)).Reachable x y := hconn
                have h1 : (openBondGraph (toBondConfig L U)).Reachable x y := hconn'.mono hle
                exact (openBondGraph_toBondConfig_reachable L U hUE ⟨x, hx⟩ ⟨y, hy⟩).mp h1
              · rw [if_neg hconn]; norm_num
          · rw [if_neg hUE])
      have hEq_sub : doubleCurrentExpect E J h (fun U => if U ⊆ E then
            (if (edgeSetGraph U).Reachable ⟨x, hx⟩ ⟨y, hy⟩ then (1 : ℝ) else 0) -
            (if toBondConfig L U ∈ ConnM M then 1 else 0) else 0) =
          doubleCurrentExpect E J h (fun U => if (edgeSetGraph U).Reachable ⟨x, hx⟩ ⟨y, hy⟩ then 1 else 0) -
          doubleCurrentExpect E J h (fun U => if toBondConfig L U ∈ ConnM M then 1 else 0) := by
        have hsum_lin := doubleCurrentExpect_linear_sum E J h
          (fun e he => not_isDiag_of_mem_internalEdgesSub he)
          (fun e _ => JΛ_pos hβ hr _ e)
          (plusField_nonneg hβ.le (fun z => (hr z).le) _)
          ({0, 1} : Finset ℕ)
          (fun i U => if i = 0 then (if (edgeSetGraph U).Reachable ⟨x, hx⟩ ⟨y, hy⟩ then 1 else 0)
            else -(if toBondConfig L U ∈ ConnM M then 1 else 0))
        simp only [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1), ↓reduceIte, one_ne_zero] at hsum_lin
        have hneg : doubleCurrentExpect E J h (fun U => -(if toBondConfig L U ∈ ConnM M then (1 : ℝ) else 0)) =
            -doubleCurrentExpect E J h (fun U => if toBondConfig L U ∈ ConnM M then 1 else 0) := by
          unfold doubleCurrentExpect; simp only [mul_neg, tsum_neg, neg_div]
        rw [hneg] at hsum_lin
        have hcongr : doubleCurrentExpect E J h (fun U => if U ⊆ E then
              (if (edgeSetGraph U).Reachable ⟨x, hx⟩ ⟨y, hy⟩ then (1 : ℝ) else 0) -
              (if toBondConfig L U ∈ ConnM M then 1 else 0) else 0) =
            doubleCurrentExpect E J h (fun U =>
              (if (edgeSetGraph U).Reachable ⟨x, hx⟩ ⟨y, hy⟩ then (1 : ℝ) else 0) +
              -(if toBondConfig L U ∈ ConnM M then 1 else 0)) := by
          unfold doubleCurrentExpect; congr 1; refine tsum_congr fun p => ?_
          have hsub : unionInternalOccupied E p.1.1 p.2.1 ⊆ E := Finset.filter_subset _ E
          simp [hsub, sub_eq_add_neg]
        rw [hcongr, hsum_lin]; ring
      linarith
    exact hmono_dc
  rw [hConn_union, hConn_mono.measure_iUnion]
  have hsup_le : (⨆ M : ℕ, doubleCurrentLimit β hβ r (ConnM M)) ≤
      ENNReal.ofReal (freeTwoPointLim β r x y) := by
    refine iSup_le fun M => ?_
    rw [← ENNReal.ofReal_toReal (measure_ne_top (doubleCurrentLimit β hβ r) (ConnM M))]
    exact ENNReal.ofReal_le_ofReal (hM_le M)
  have hnn : 0 ≤ freeTwoPointLim β r x y := by
    unfold freeTwoPointLim
    split_ifs
    · exact zero_le_one
    · exact spinProdFreeLim_nonneg hβ.le (fun z => (hr z).le) {x, y}
  calc (⨆ M : ℕ, doubleCurrentLimit β hβ r (ConnM M)).toReal
      ≤ (ENNReal.ofReal (freeTwoPointLim β r x y)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup_le
    _ = freeTwoPointLim β r x y := ENNReal.toReal_ofReal hnn

private def armEvent {d : ℕ} (x : Site d) (l : ℕ) : Set (BondConfig d) :=
  {ω_b | ∃ z : Site d, linfNorm (z - x) = l ∧
    (openBondGraphInBox (shiftedBox x l) ω_b).Reachable x z}

private lemma walk_first_exit {d : ℕ} (ω_b : BondConfig d) (x : Site d) (l : ℕ) :
    ∀ {u z : Site d}, (openBondGraph ω_b).Walk u z →
      linfNorm (u - x) ≤ l → l ≤ linfNorm (z - x) →
      ∃ w : Site d, linfNorm (w - x) = l ∧
        (openBondGraphInBox (shiftedBox x l) ω_b).Reachable u w := by
  intro u z p
  induction p with
  | @nil a =>
    intro hu hz
    exact ⟨a, le_antisymm hu hz, SimpleGraph.Reachable.refl a⟩
  | @cons u v z hadj p' ih =>
    intro hu hz
    by_cases heq : linfNorm (u - x) = l
    · exact ⟨u, heq, SimpleGraph.Reachable.refl u⟩
    · have hlt : linfNorm (u - x) < l := lt_of_le_of_ne hu heq
      have hv_nn : v ∈ nnNeighbors u := by
        rcases hadj with ⟨i, rfl, _⟩ | ⟨i, rfl, _⟩
        · exact mem_nnNeighbors_iff.mpr ⟨i, Or.inl rfl⟩
        · exact mem_nnNeighbors_iff.mpr ⟨i, Or.inr (by abel)⟩
      have hv_le : linfNorm (v - x) ≤ l := by
        have h1 : v - x = (v - u) + (u - x) := by abel
        rw [h1]
        have h2 := linfNorm_add_le (v - u) (u - x)
        have h3 := linfNorm_sub_le_one_of_mem_nnNeighbors hv_nn
        omega
      rcases ih hv_le hz with ⟨w, hw_norm, hw_reach⟩
      have hadj_box : (openBondGraphInBox (shiftedBox x l) ω_b).Adj u v :=
        ⟨mem_shiftedBox_iff.mpr hu, mem_shiftedBox_iff.mpr hv_le, hadj⟩
      exact ⟨w, hw_norm, hadj_box.reachable.trans hw_reach⟩

private lemma armEvent_isFinCyl {d : ℕ} (x : Site d) (l : ℕ) : IsFinCyl (armEvent x l) := by
  let S : Finset (LatticeBond d) := shiftedBox x l ×ˢ Finset.univ
  refine ⟨S, {s | ∃ z : Site d, linfNorm (z - x) = l ∧
    (openBondGraphInBox (shiftedBox x l)
      (fun b => if hb : b ∈ S then s ⟨b, hb⟩ else false)).Reachable x z}, ?_⟩
  ext ω_b
  simp only [Set.mem_preimage, Set.mem_setOf_eq, armEvent]
  have hgr : openBondGraphInBox (shiftedBox x l)
      (fun b => if hb : b ∈ S then ω_b b else false) =
      openBondGraphInBox (shiftedBox x l) ω_b := by
    ext u v
    simp only [openBondGraphInBox, openBondGraph, S, Finset.mem_product, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨hu, hv, ⟨i, rfl, h1⟩ | ⟨i, rfl, h1⟩⟩
      · exact ⟨hu, hv, Or.inl ⟨i, rfl, by simpa [hu] using h1⟩⟩
      · exact ⟨hu, hv, Or.inr ⟨i, rfl, by simpa [hv] using h1⟩⟩
    · rintro ⟨hu, hv, ⟨i, rfl, h1⟩ | ⟨i, rfl, h1⟩⟩
      · exact ⟨hu, hv, Or.inl ⟨i, rfl, by simpa [hu] using h1⟩⟩
      · exact ⟨hu, hv, Or.inr ⟨i, rfl, by simpa [hv] using h1⟩⟩
  rw [hgr]

private lemma armEvent_antitone {d : ℕ} (x : Site d) : Antitone (armEvent x) := by
  intro l₁ l₂ hl ω_b ⟨z, hz_norm, hreach⟩
  have hle : openBondGraphInBox (shiftedBox x l₂) ω_b ≤ openBondGraph ω_b := fun _ _ huv => huv.2.2
  rcases hreach.mono hle with ⟨p⟩
  have hx0 : linfNorm (x - x) ≤ l₁ := by simp [linfNorm]
  exact walk_first_exit ω_b x l₁ p hx0 (hz_norm ▸ hl)

private lemma inInfiniteCluster_eq_iInter_armEvent {d : ℕ} (x : Site d) :
    {ω_b : BondConfig d | InInfiniteCluster ω_b x} = ⋂ l : ℕ, armEvent x l := by
  ext ω_b
  simp only [Set.mem_setOf_eq, Set.mem_iInter, InInfiniteCluster, openCluster]
  constructor
  · intro hinf l
    have hnot_sub : ¬ {y : Site d | (openBondGraph ω_b).Reachable x y} ⊆ (shiftedBox x l : Set (Site d)) :=
      fun hsub => hinf ((shiftedBox x l).finite_toSet.subset hsub)
    rw [Set.not_subset] at hnot_sub
    rcases hnot_sub with ⟨z, ⟨p⟩, hz_out⟩
    have hz_gt : l < linfNorm (z - x) := by
      by_contra hle
      exact hz_out (Finset.mem_coe.mpr (mem_shiftedBox_iff.mpr (not_lt.mp hle)))
    have hx0 : linfNorm (x - x) ≤ l := by simp [linfNorm]
    exact walk_first_exit ω_b x l p hx0 hz_gt.le
  · intro hall hfin
    let S := hfin.toFinset
    let M : ℕ := S.sup (fun z => linfNorm (z - x))
    rcases hall (M + 1) with ⟨z, hz_norm, hreach⟩
    have hle : openBondGraphInBox (shiftedBox x (M + 1)) ω_b ≤ openBondGraph ω_b := fun _ _ huv => huv.2.2
    have hz_mem : z ∈ S := hfin.mem_toFinset.mpr (hreach.mono hle)
    have hle : linfNorm (z - x) ≤ M := Finset.le_sup (f := fun w => linfNorm (w - x)) hz_mem
    omega

private lemma plusTwoPointLim_eq_free_of_no_inf_cluster {d : ℕ} (β : ℝ) (hβ : 0 < β)
    (r : Site d → ℝ) (hr : ∀ x, 0 < r x) (x y : Site d)
    (hno : doubleCurrentLimit β hβ r {ω_b | InInfiniteCluster ω_b x} = 0) :
    plusTwoPointLim β r x y = freeTwoPointLim β r x y := by
  rcases exists_lattice_path_aux (l1Dist x y) x y rfl with ⟨P_site, hP_in, hP_reach⟩
  let R₀ := max (linfNorm x) (linfNorm y)
  let C : ℝ := ∏ e ∈ P_site, (2 / min (embeddedCoupling β r e / 2) (2 / embeddedCoupling β r e))
  have hC_nn : 0 ≤ C := Finset.prod_nonneg fun e _ => by
    have hJ : 0 < embeddedCoupling β r e := by
      induction e using Sym2.ind with
      | _ a b => simp only [embeddedCoupling, Sym2.lift_mk]; exact mul_pos (mul_pos hβ (hr a)) (hr b)
    exact div_nonneg (by norm_num) (le_min (by positivity) (by positivity))
  -- For every fixed `l : ℕ`, `plusTwoPointLim - freeTwoPointLim ≤ C * P_r(armEvent x l)`
  have hbound_l : ∀ l : ℕ,
      0 ≤ plusTwoPointLim β r x y - freeTwoPointLim β r x y ∧
      plusTwoPointLim β r x y - freeTwoPointLim β r x y ≤
        C * (doubleCurrentLimit β hβ r (armEvent x l)).toReal := by
    intro l
    have hlim_diff := (tendsto_plusTwoPointBox hβ.le (fun z => (hr z).le) x y).sub
      (tendsto_freeTwoPointBox hβ.le (fun z => (hr z).le) x y)
    have hlim_arm := (tendsto_const_nhds (x := C)).mul
      ((ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp
        (doubleCurrentLimit_tendsto_isFinCyl β hβ r hr (armEvent x l) (armEvent_isFinCyl x l)))
    have hev : ∀ᶠ (L : ℕ) in atTop,
        0 ≤ plusTwoPointBox β r L x y - freeTwoPointBox β r L x y ∧
        plusTwoPointBox β r L x y - freeTwoPointBox β r L x y ≤
          C * (doubleCurrentMeasureBox β r L (armEvent x l)).toReal := by
      filter_upwards [Filter.eventually_ge_atTop (max R₀ (linfNorm x + l + 1))] with (L : ℕ) hL
      have hR0L : R₀ ≤ L := le_trans (le_max_left _ _) hL
      have hx : x ∈ box (d := d) L := mem_box_iff.mpr (le_trans (le_max_left _ _) hR0L)
      have hy : y ∈ box (d := d) L := mem_box_iff.mpr (le_trans (le_max_right _ _) hR0L)
      let E := internalEdgesSub (box (d := d) L)
      let J := JΛ β r (box (d := d) L)
      let h := plusField β r (box (d := d) L)
      let Psub : Finset (Sym2 (box (d := d) L)) :=
        E.filter (fun e => Sym2.map Subtype.val e ∈ P_site)
      have hPsub_sub : Psub ⊆ E := Finset.filter_subset _ E
      have hPsub_img : Psub.image (Sym2.map Subtype.val) = P_site := by
        ext e
        simp only [Psub, Finset.mem_image, Finset.mem_filter, mem_internalEdgesSub_iff]
        constructor
        · rintro ⟨e', ⟨_, h2⟩, rfl⟩; exact h2
        · intro heP
          have he_int : e ∈ internalEdges (box (d := d) L) := by
            have h1 := hP_in e heP
            induction e using Sym2.ind with
            | _ a b =>
              rw [mem_internalEdges_iff_nn] at h1 ⊢
              exact ⟨box_mono hR0L h1.1, box_mono hR0L h1.2.1, h1.2.2⟩
          induction e using Sym2.ind with
          | _ a b =>
            have hab := mem_internalEdges_iff_nn.mp he_int
            refine ⟨s(⟨a, hab.1⟩, ⟨b, hab.2.1⟩), ⟨mem_internalEdgesSub_iff.mpr he_int, heP⟩, rfl⟩
      have hPsub_reach : (edgeSetGraph Psub).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
        rcases hP_reach with ⟨p⟩
        have hwalk : ∀ {a b : Site d} (q : (edgeSetGraph P_site).Walk a b)
            (ha : a ∈ box (d := d) L) (hb : b ∈ box (d := d) L),
            (edgeSetGraph Psub).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
          intro a b q
          induction q with
          | nil => intro _ _; exact SimpleGraph.Reachable.refl _
          | @cons a c b hadj q' ih =>
            intro ha hb
            have hc_in : c ∈ box (d := d) L := by
              have h1 := hP_in s(a, c) hadj.2
              exact box_mono hR0L (mem_internalEdges_iff_nn.mp h1).2.1
            have hadj' : (edgeSetGraph Psub).Adj ⟨a, ha⟩ ⟨c, hc_in⟩ := by
              refine ⟨fun hEq => hadj.1 (congrArg Subtype.val hEq), ?_⟩
              simp only [Psub, Finset.mem_filter, Sym2.map_mk]
              have h1 := mem_internalEdges_iff_nn.mp (hP_in s(a, c) hadj.2)
              exact ⟨mem_internalEdgesSub_iff.mpr (mem_internalEdges_iff_nn.mpr ⟨ha, hc_in, h1.2.2⟩), hadj.2⟩
            exact hadj'.reachable.trans (ih hc_in hb)
        exact hwalk p hx hy
      have hC_eq : (∏ e ∈ Psub, (2 / min (J e / 2) (2 / J e))) = C := by
        dsimp only [C]
        rw [← hPsub_img, Finset.prod_image (fun _ _ _ _ hEq => Sym2.map.injective Subtype.val_injective hEq)]
        rfl
      have hpr := doubleCurrent_path_removal_bound E J h
        (fun e he => not_isDiag_of_mem_internalEdgesSub he)
        (fun e _ => JΛ_pos hβ hr _ e)
        (plusField_nonneg hβ.le (fun z => (hr z).le) _)
        ⟨x, hx⟩ ⟨y, hy⟩ Psub hPsub_sub hPsub_reach
      rw [hC_eq] at hpr
      simp only [plusTwoPointBox, freeTwoPointBox, dif_pos hx, dif_pos hy]
      refine ⟨hpr.1, le_trans hpr.2 ?_⟩
      rw [doubleCurrentMeasureBox_apply_real hβ hr L _ (isFinCyl_measurableSet (armEvent_isFinCyl x l))]
      refine mul_le_mul_of_nonneg_left ?_ hC_nn
      -- Compare `{∃ b, 0 < h b ∧ Reachable x b}` with `{toBondConfig L U ∈ armEvent x l}`
      have hdiff_nn := doubleCurrentExpect_nonneg E J h
        (fun e he => not_isDiag_of_mem_internalEdgesSub he)
        (fun e _ => JΛ_pos hβ hr _ e)
        (plusField_nonneg hβ.le (fun z => (hr z).le) _)
        (fun U => if U ⊆ E then
          (if toBondConfig L U ∈ armEvent x l then (1 : ℝ) else 0) -
          (if ∃ b : box (d := d) L, 0 < h b ∧ (edgeSetGraph U).Reachable ⟨x, hx⟩ b then 1 else 0)
          else 0)
        (fun U => by
          by_cases hUE : U ⊆ E
          · rw [if_pos hUE]
            by_cases harm : toBondConfig L U ∈ armEvent x l
            · rw [if_pos harm]; split_ifs <;> norm_num
            · rw [if_neg harm]
              by_cases hbdy : ∃ b : box (d := d) L, 0 < h b ∧ (edgeSetGraph U).Reachable ⟨x, hx⟩ b
              · exfalso; apply harm
                rcases hbdy with ⟨b, hb_pos, hreach⟩
                have hb_norm : linfNorm b.1 = L := by
                  have hne : ((nnNeighbors b.1).filter (· ∉ box (d := d) L)).Nonempty := by
                    by_contra hempty
                    rw [Finset.not_nonempty_iff_eq_empty] at hempty
                    simp [h, plusField, hempty] at hb_pos
                  rcases hne with ⟨w, hw⟩
                  have hw_nn : w ∈ nnNeighbors b.1 := (Finset.mem_filter.mp hw).1
                  have hw_out : w ∉ box (d := d) L := (Finset.mem_filter.mp hw).2
                  have hw_gt : L < linfNorm w := not_le.mp (mt mem_box_iff.mpr hw_out)
                  have h1 : linfNorm w ≤ linfNorm (w - b.1) + linfNorm b.1 := by
                    have : w = (w - b.1) + b.1 := by abel
                    conv_lhs => rw [this]
                    exact linfNorm_add_le _ _
                  have h2 := linfNorm_sub_le_one_of_mem_nnNeighbors hw_nn
                  have h3 := mem_box_iff.mp b.2
                  omega
                have hdist : l ≤ linfNorm (b.1 - x) := by
                  have h1 : linfNorm b.1 ≤ linfNorm (b.1 - x) + linfNorm x := by
                    have : b.1 = (b.1 - x) + x := by abel
                    conv_lhs => rw [this]
                    exact linfNorm_add_le _ _
                  have h2 : linfNorm x + l + 1 ≤ L := le_trans (le_max_right R₀ _) hL
                  omega
                rcases (openBondGraph_toBondConfig_reachable L U hUE ⟨x, hx⟩ b).mpr hreach with ⟨p⟩
                exact walk_first_exit (toBondConfig L U) x l p (by simp [linfNorm]) hdist
              · rw [if_neg hbdy]; norm_num
          · rw [if_neg hUE])
      have hEq_sub : doubleCurrentExpect E J h (fun U => if U ⊆ E then
            (if toBondConfig L U ∈ armEvent x l then (1 : ℝ) else 0) -
            (if ∃ b : box (d := d) L, 0 < h b ∧ (edgeSetGraph U).Reachable ⟨x, hx⟩ b then 1 else 0)
            else 0) =
          doubleCurrentExpect E J h (fun U => if toBondConfig L U ∈ armEvent x l then 1 else 0) -
          doubleCurrentExpect E J h (fun U => if ∃ b : box (d := d) L, 0 < h b ∧
            (edgeSetGraph U).Reachable ⟨x, hx⟩ b then 1 else 0) := by
        have hsum_lin := doubleCurrentExpect_linear_sum E J h
          (fun e he => not_isDiag_of_mem_internalEdgesSub he)
          (fun e _ => JΛ_pos hβ hr _ e)
          (plusField_nonneg hβ.le (fun z => (hr z).le) _)
          ({0, 1} : Finset ℕ)
          (fun i U => if i = 0 then (if toBondConfig L U ∈ armEvent x l then 1 else 0)
            else -(if ∃ b : box (d := d) L, 0 < h b ∧ (edgeSetGraph U).Reachable ⟨x, hx⟩ b then 1 else 0))
        simp only [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1), ↓reduceIte, one_ne_zero] at hsum_lin
        have hneg : doubleCurrentExpect E J h (fun U =>
            -(if ∃ b : box (d := d) L, 0 < h b ∧ (edgeSetGraph U).Reachable ⟨x, hx⟩ b then (1 : ℝ) else 0)) =
            -doubleCurrentExpect E J h (fun U =>
              if ∃ b : box (d := d) L, 0 < h b ∧ (edgeSetGraph U).Reachable ⟨x, hx⟩ b then 1 else 0) := by
          unfold doubleCurrentExpect; simp only [mul_neg, tsum_neg, neg_div]
        rw [hneg] at hsum_lin
        have hcongr : doubleCurrentExpect E J h (fun U => if U ⊆ E then
              (if toBondConfig L U ∈ armEvent x l then (1 : ℝ) else 0) -
              (if ∃ b : box (d := d) L, 0 < h b ∧ (edgeSetGraph U).Reachable ⟨x, hx⟩ b then 1 else 0)
              else 0) =
            doubleCurrentExpect E J h (fun U =>
              (if toBondConfig L U ∈ armEvent x l then (1 : ℝ) else 0) +
              -(if ∃ b : box (d := d) L, 0 < h b ∧ (edgeSetGraph U).Reachable ⟨x, hx⟩ b then 1 else 0)) := by
          unfold doubleCurrentExpect; congr 1; refine tsum_congr fun p => ?_
          have hsub : unionInternalOccupied E p.1.1 p.2.1 ⊆ E := Finset.filter_subset _ E
          simp [hsub, sub_eq_add_neg]
        rw [hcongr, hsum_lin]; ring
      linarith
    exact ⟨ge_of_tendsto hlim_diff (hev.mono fun _ h => h.1),
      le_of_tendsto_of_tendsto hlim_diff hlim_arm (hev.mono fun _ h => h.2)⟩
  -- Let `l → ∞`: `P_r(armEvent x l) → P_r(InInfiniteCluster · x) = 0`
  have htend_arm : Tendsto (fun l : ℕ => doubleCurrentLimit β hβ r (armEvent x l))
      atTop (nhds 0) := by
    rw [← hno, inInfiniteCluster_eq_iInter_armEvent x]
    exact tendsto_measure_iInter_atTop
      (fun l => (isFinCyl_measurableSet (armEvent_isFinCyl x l)).nullMeasurableSet)
      (armEvent_antitone x) ⟨0, measure_ne_top _ _⟩
  have htend_rhs : Tendsto (fun l : ℕ => C * (doubleCurrentLimit β hβ r (armEvent x l)).toReal)
      atTop (nhds 0) := by
    have h1 := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).tendsto.comp htend_arm
    simpa using h1.const_mul C
  have hle0 : plusTwoPointLim β r x y - freeTwoPointLim β r x y ≤ 0 :=
    ge_of_tendsto' htend_rhs (fun l => (hbound_l l).2)
  linarith [(hbound_l 0).1]

private lemma plusMagLim_mul_le_plusTwoPointLim {d : ℕ} (β : ℝ) (hβ : 0 ≤ β)
    (r : Site d → ℝ) (hr : ∀ x, 0 ≤ r x) (x y : Site d) :
    plusMagLim β r x * plusMagLim β r y ≤ plusTwoPointLim β r x y := by
  have hlim_lhs := (tendsto_spinProdPlusBox hβ hr {x}).mul (tendsto_spinProdPlusBox hβ hr {y})
  have hlim_rhs := tendsto_plusTwoPointBox hβ hr x y
  refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
  filter_upwards [Filter.eventually_ge_atTop (max (linfNorm x) (linfNorm y))] with (L : ℕ) hL
  have hx : x ∈ box (d := d) L := mem_box_iff.mpr (le_trans (le_max_left _ _) hL)
  have hy : y ∈ box (d := d) L := mem_box_iff.mpr (le_trans (le_max_right _ _) hL)
  have hxS : ({x} : Finset (Site d)) ⊆ box (d := d) L := Finset.singleton_subset_iff.mpr hx
  have hyS : ({y} : Finset (Site d)) ⊆ box (d := d) L := Finset.singleton_subset_iff.mpr hy
  rw [spinProdPlusBox_eq_isingExpect β r hxS, spinProdPlusBox_eq_isingExpect β r hyS]
  simp only [plusTwoPointBox, dif_pos hx, dif_pos hy, plusTwoPoint]
  have h1 : spinProd (({x} : Finset (Site d)).attach.image fun z => (⟨z.1, hxS z.2⟩ : box (d := d) L)) =
      spinProd {⟨x, hx⟩} := by
    apply congrArg spinProd
    ext z; simp only [Finset.mem_image, Finset.mem_attach, true_and, Finset.mem_singleton, Subtype.exists, Subtype.ext_iff]
    exact ⟨fun ⟨a, ha, hEq⟩ => ha ▸ hEq.symm, fun h => ⟨x, rfl, h.symm⟩⟩
  have h2 : spinProd (({y} : Finset (Site d)).attach.image fun z => (⟨z.1, hyS z.2⟩ : box (d := d) L)) =
      spinProd {⟨y, hy⟩} := by
    apply congrArg spinProd
    ext z; simp only [Finset.mem_image, Finset.mem_attach, true_and, Finset.mem_singleton, Subtype.exists, Subtype.ext_iff]
    exact ⟨fun ⟨a, ha, hEq⟩ => ha ▸ hEq.symm, fun h => ⟨y, rfl, h.symm⟩⟩
  rw [h1, h2]
  have hgrif := ising_griffiths_second (internalEdgesSub (box L)) (JΛ β r (box L))
    (plusField β r (box L)) (fun e _ => JΛ_nonneg hβ hr _ e) (plusField_nonneg hβ hr _)
    {⟨x, hx⟩} {⟨y, hy⟩}
  simpa [spinProd] using hgrif

private lemma sq_integral_le_integral_sq {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (f : α → ℝ)
    (hf : Integrable f μ) (hf2 : Integrable (fun x => (f x) ^ 2) μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, (f x) ^ 2 ∂μ := by
  let m := ∫ x, f x ∂μ
  have hnn : 0 ≤ ∫ x, (f x - m) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have hexp : (fun x => (f x - m) ^ 2) = fun x => (f x) ^ 2 - 2 * m * f x + m ^ 2 := by
    ext x; ring
  have hsub_int : Integrable (fun x => (f x) ^ 2 - 2 * m * f x) μ := hf2.sub (hf.const_mul (2 * m))
  rw [hexp, integral_add hsub_int (integrable_const (m ^ 2)),
    integral_sub hf2 (hf.const_mul (2 * m)), integral_const_mul, integral_const,
    probReal_univ, one_smul] at hnn
  dsimp only [m] at hnn ⊢
  nlinarith

/-- **Proposition 4.1 (`prop:signs`) — Part 1 (Zero-magnetization environments under `μ`)**:
If `μ` is a stationary periodic limit at `β > 0` with `VanishingBlockSecondMoment μ`, then for
every unit vector `u : Spin n`, `μ`-almost every configuration `ω` has
`HasUniqueSignGibbs β (ampField u ω)`. -/
theorem prop_4_1_ae_unique_sign_gibbs
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (β : ℝ) (hβ : 0 < β)
    (μ : Measure (Config d n)) [IsProbabilityMeasure μ]
    (hstat : IsStationary μ)
    (hper : IsPeriodicLimit d n β μ)
    (hvan : VanishingBlockSecondMoment μ)
    (u : Spin n) :
    ∀ᵐ ω ∂μ, HasUniqueSignGibbs β (ampField u ω) := by
  haveI : NeZero n := ⟨by omega⟩
  have hae_pos : ∀ᵐ ω ∂μ, ∀ x : Site d, 0 < ampField u ω x :=
    ae_ampField_pos_of_periodicLimit d n hn β hβ μ hper u
  have hmeas_amp : Measurable (ampField (d := d) u) :=
    measurable_pi_iff.mpr fun x =>
      (continuous_abs.comp (continuous_spinDot.comp (continuous_const.prodMk (continuous_apply x)))).measurable
  -- Construct the stationary union measure `Pbar` on `BondConfig d`
  let Pbar : Measure (BondConfig d) :=
    Measure.ofMeasurable (fun B _ => ∫⁻ ω, doubleCurrentLimit β hβ (ampField u ω) B ∂μ)
      (by simp)
      (fun f hf hdisj => by
        simp_rw [measure_iUnion hdisj hf]
        exact lintegral_tsum fun k =>
          ((measurable_doubleCurrentLimit β hβ _ (hf k)).comp hmeas_amp).aemeasurable)
  have hPbar_apply : ∀ B, MeasurableSet B →
      Pbar B = ∫⁻ ω, doubleCurrentLimit β hβ (ampField u ω) B ∂μ :=
    fun B hB => Measure.ofMeasurable_apply B hB
  haveI : IsProbabilityMeasure Pbar := ⟨by rw [hPbar_apply Set.univ MeasurableSet.univ]; simp⟩
  have hPbar_stat : ∀ z : Site d, Pbar.map (shiftBond z) = Pbar := by
    intro z
    have hmeas_sh : Measurable (shiftBond (d := d) z) :=
      measurable_pi_iff.mpr fun b => measurable_pi_apply (b.1 + z, b.2)
    have hmeas_sz : Measurable (shiftSite (d := d) (n := n) z) :=
      measurable_pi_iff.mpr fun x => measurable_pi_apply (x + z)
    ext B hB
    rw [Measure.map_apply hmeas_sh hB, hPbar_apply _ (hB.preimage hmeas_sh), hPbar_apply B hB]
    have hshift_ae : ∀ᵐ ω ∂μ,
        doubleCurrentLimit β hβ (ampField u ω) (shiftBond z ⁻¹' B) =
          doubleCurrentLimit β hβ (ampField u (shiftSite z ω)) B := by
      filter_upwards [hae_pos] with ω hω
      rw [← Measure.map_apply hmeas_sh hB, doubleCurrentLimit_shift β hβ (ampField u ω) hω z]
      rfl
    have hmB : Measurable (fun ω : Config d n => doubleCurrentLimit β hβ (ampField u ω) B) :=
      (measurable_doubleCurrentLimit β hβ B hB).comp hmeas_amp
    rw [lintegral_congr_ae hshift_ae, ← lintegral_map hmB hmeas_sz, hstat z]
  have hPbar_open : ∀ (F : Finset (LatticeBond d)) (N : Set (BondConfig d)),
      MeasurableSet N → Pbar N = 0 → Pbar (openBonds F ⁻¹' N) = 0 := by
    intro F N hN hN0
    have hmeas_open : Measurable (openBonds F) :=
      measurable_pi_iff.mpr fun b => by
        by_cases hb : b ∈ F
        · simp [openBonds, hb]
        · simp [openBonds, hb]; exact measurable_pi_apply b
    rw [hPbar_apply N hN] at hN0
    have hae_zero : ∀ᵐ ω ∂μ, doubleCurrentLimit β hβ (ampField u ω) N = 0 :=
      (lintegral_eq_zero_iff ((measurable_doubleCurrentLimit β hβ N hN).comp hmeas_amp)).mp hN0
    rw [hPbar_apply _ (hN.preimage hmeas_open)]
    refine (lintegral_eq_zero_iff
      ((measurable_doubleCurrentLimit β hβ _ (hN.preimage hmeas_open)).comp hmeas_amp)).mpr ?_
    filter_upwards [hae_pos, hae_zero] with ω hω h0
    rcases doubleCurrentLimit_open_dom β hβ (ampField u ω) hω F with ⟨hc_pos, hdom⟩
    have hle := hdom N hN
    rw [h0, nonpos_iff_eq_zero] at hle
    exact (mul_eq_zero.mp hle).resolve_left (ENNReal.ofReal_pos.mpr hc_pos).ne'
  have hatmost1 : ∀ᵐ ω_b ∂Pbar, AtMostOneInfiniteCluster ω_b :=
    stationary_atMostOneInfiniteCluster d (by omega) Pbar hPbar_stat hPbar_open
  -- Measurability of `{AtMostOneInfiniteCluster}` via countable intersection over pairs `x, y`
  have hmeas_inf : ∀ x : Site d, MeasurableSet {ω_b : BondConfig d | InInfiniteCluster ω_b x} :=
    fun x => by
      rw [inInfiniteCluster_eq_iInter_armEvent x]
      exact MeasurableSet.iInter fun l => isFinCyl_measurableSet (armEvent_isFinCyl x l)
  have hmeas_conn : ∀ x y : Site d,
      MeasurableSet {ω_b : BondConfig d | (openBondGraph ω_b).Reachable x y} := by
    intro x y
    have hEq : {ω_b : BondConfig d | (openBondGraph ω_b).Reachable x y} =
        ⋃ M : ℕ, {ω_b | (openBondGraphInBox (box (d := d) M) ω_b).Reachable x y} := by
      ext ω_b; simp only [Set.mem_setOf_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨p⟩
        let M := p.support.toFinset.sup linfNorm
        refine ⟨M, ⟨?_⟩⟩
        have hsub : ∀ {a b : Site d} (q : (openBondGraph ω_b).Walk a b),
            (∀ v ∈ q.support, linfNorm v ≤ M) → (openBondGraphInBox (box (d := d) M) ω_b).Walk a b := by
          intro a b q; induction q with
          | nil => intro _; exact SimpleGraph.Walk.nil
          | @cons a c b hadj q' ih =>
            intro hsupp
            exact SimpleGraph.Walk.cons
              ⟨mem_box_iff.mpr (hsupp a (by simp)), mem_box_iff.mpr (hsupp c (by simp)), hadj⟩
              (ih fun v hv => hsupp v (by simp [hv]))
        exact hsub p (fun v hv => Finset.le_sup (f := linfNorm) (List.mem_toFinset.mpr hv))
      · rintro ⟨M, hreach⟩
        have hle : openBondGraphInBox (box (d := d) M) ω_b ≤ openBondGraph ω_b := fun _ _ huv => huv.2.2
        exact hreach.mono hle
    rw [hEq]
    refine MeasurableSet.iUnion fun M => isFinCyl_measurableSet ?_
    let S : Finset (LatticeBond d) := box (d := d) M ×ˢ Finset.univ
    refine ⟨S, {s | (openBondGraphInBox (box (d := d) M)
      (fun b => if hb : b ∈ S then s ⟨b, hb⟩ else false)).Reachable x y}, ?_⟩
    ext ω_b; simp only [Set.mem_preimage, Set.mem_setOf_eq]
    have hgr : openBondGraphInBox (box (d := d) M) (fun b => if hb : b ∈ S then ω_b b else false) =
        openBondGraphInBox (box (d := d) M) ω_b := by
      ext u v
      simp only [openBondGraphInBox, openBondGraph, S, Finset.mem_product, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨hu, hv, ⟨i, rfl, h1⟩ | ⟨i, rfl, h1⟩⟩
        · exact ⟨hu, hv, Or.inl ⟨i, rfl, by simpa [hu] using h1⟩⟩
        · exact ⟨hu, hv, Or.inr ⟨i, rfl, by simpa [hv] using h1⟩⟩
      · rintro ⟨hu, hv, ⟨i, rfl, h1⟩ | ⟨i, rfl, h1⟩⟩
        · exact ⟨hu, hv, Or.inl ⟨i, rfl, by simpa [hu] using h1⟩⟩
        · exact ⟨hu, hv, Or.inr ⟨i, rfl, by simpa [hv] using h1⟩⟩
    rw [hgr]
  have hmeas_atmost1 : MeasurableSet {ω_b : BondConfig d | AtMostOneInfiniteCluster ω_b} := by
    have hEq : {ω_b : BondConfig d | AtMostOneInfiniteCluster ω_b} =
        ⋂ x : Site d, ⋂ y : Site d,
          ({ω_b | InInfiniteCluster ω_b x}ᶜ ∪ {ω_b | InInfiniteCluster ω_b y}ᶜ ∪
            {ω_b | (openBondGraph ω_b).Reachable x y}) := by
      ext ω_b; simp [AtMostOneInfiniteCluster, imp_iff_not_or, or_assoc]
    rw [hEq]
    exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun y =>
      ((hmeas_inf x).compl.union (hmeas_inf y).compl).union (hmeas_conn x y)
  have hae_atmost1_fiber : ∀ᵐ ω ∂μ, ∀ᵐ ω_b ∂(doubleCurrentLimit β hβ (ampField u ω)),
      AtMostOneInfiniteCluster ω_b := by
    have h0 : Pbar {ω_b | AtMostOneInfiniteCluster ω_b}ᶜ = 0 := ae_iff.mp hatmost1
    rw [hPbar_apply _ hmeas_atmost1.compl] at h0
    have hae := (lintegral_eq_zero_iff
      ((measurable_doubleCurrentLimit β hβ _ hmeas_atmost1.compl).comp hmeas_amp)).mp h0
    filter_upwards [hae] with ω hω
    exact ae_iff.mpr hω
  -- Step 1: Show `θ(ω, 0) = P_{r(ω)}(InInfiniteCluster · 0) = 0` a.s.
  let θ : Config d n → Site d → ℝ := fun ω x =>
    (doubleCurrentLimit β hβ (ampField u ω) {ω_b | InInfiniteCluster ω_b x}).toReal
  have hθ_meas : ∀ x : Site d, Measurable (fun ω => θ ω x) := fun x =>
    ENNReal.measurable_toReal.comp ((measurable_doubleCurrentLimit β hβ _ (hmeas_inf x)).comp hmeas_amp)
  have hθ_bd : ∀ ω x, 0 ≤ θ ω x ∧ θ ω x ≤ 1 := fun ω x =>
    ⟨ENNReal.toReal_nonneg, by
      calc (doubleCurrentLimit β hβ (ampField u ω) {ω_b | InInfiniteCluster ω_b x}).toReal
          ≤ (doubleCurrentLimit β hβ (ampField u ω) Set.univ).toReal :=
            ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
        _ = 1 := by simp⟩
  have hθ_shift_ae : ∀ z : Site d, ∀ᵐ ω ∂μ, θ (shiftSite z ω) 0 = θ ω z := by
    intro z
    filter_upwards [hae_pos] with ω hω
    dsimp only [θ]
    have hmeas_sh : Measurable (shiftBond (d := d) z) :=
      measurable_pi_iff.mpr fun b => measurable_pi_apply (b.1 + z, b.2)
    change (doubleCurrentLimit β hβ (shiftAmp z (ampField u ω)) _).toReal = _
    rw [← doubleCurrentLimit_shift β hβ (ampField u ω) hω z,
      Measure.map_apply hmeas_sh (hmeas_inf 0)]
    congr 2
    ext ω_b
    simp only [Set.mem_preimage, Set.mem_setOf_eq, InInfiniteCluster, openCluster]
    have hreach : ∀ y : Site d,
        (openBondGraph (shiftBond z ω_b)).Reachable 0 y ↔ (openBondGraph ω_b).Reachable z (y + z) := by
      intro y
      have hadj : ∀ a b : Site d,
          (openBondGraph (shiftBond z ω_b)).Adj a b ↔ (openBondGraph ω_b).Adj (a + z) (b + z) := by
        intro a b
        simp only [openBondGraph, shiftBond]
        constructor
        · rintro (⟨i, rfl, h1⟩ | ⟨i, rfl, h1⟩)
          · exact Or.inl ⟨i, by abel, h1⟩
          · exact Or.inr ⟨i, by abel, h1⟩
        · rintro (⟨i, hEq, h1⟩ | ⟨i, hEq, h1⟩)
          · exact Or.inl ⟨i, by
              have : b + z = (a + unitStep i) + z := by rw [hEq]; abel
              exact add_right_cancel this, h1⟩
          · exact Or.inr ⟨i, by
              have : a + z = (b + unitStep i) + z := by rw [hEq]; abel
              exact add_right_cancel this, h1⟩
      constructor
      · rintro ⟨p⟩
        have h1 : ∀ {a b : Site d}, (openBondGraph (shiftBond z ω_b)).Walk a b →
            (openBondGraph ω_b).Reachable (a + z) (b + z) := by
          intro a b q; induction q with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons a c b hq _ ih => exact ((hadj a c).mp hq).reachable.trans ih
        simpa using h1 p
      · rintro ⟨p⟩
        have h1 : ∀ {a b : Site d}, (openBondGraph ω_b).Walk a b →
            (openBondGraph (shiftBond z ω_b)).Reachable (a - z) (b - z) := by
          intro a b q; induction q with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons a c b hq _ ih =>
            have hq' : (openBondGraph (shiftBond z ω_b)).Adj (a - z) (c - z) :=
              (hadj (a - z) (c - z)).mpr (by simpa [sub_add_cancel] using hq)
            exact hq'.reachable.trans ih
        simpa [sub_self, add_sub_cancel_right] using h1 p
    have himg : (fun y : Site d => y + z) '' {y | (openBondGraph (shiftBond z ω_b)).Reachable 0 y} =
        {y | (openBondGraph ω_b).Reachable z y} := by
      ext w; simp only [Set.mem_image, Set.mem_setOf_eq]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact (hreach y).mp hy
      · intro hw; exact ⟨w - z, (hreach (w - z)).mpr (by simpa [sub_add_cancel] using hw), sub_add_cancel w z⟩
    rw [← himg]
    exact (Set.infinite_image_iff (Function.Injective.injOn (fun _ _ h => add_right_cancel h))).symm
  have hθ_int_eq : ∀ z : Site d,
      ∫ ω, ampField u ω z * θ ω z ∂μ = ∫ ω, ampField u ω 0 * θ ω 0 ∂μ := by
    intro z
    have hmeas_sz : Measurable (shiftSite (d := d) (n := n) z) :=
      measurable_pi_iff.mpr fun x => measurable_pi_apply (x + z)
    have hint_f : AEStronglyMeasurable (fun ω => ampField u ω 0 * θ ω 0) μ :=
      ((measurable_pi_apply 0).comp hmeas_amp).mul (hθ_meas 0) |>.aestronglyMeasurable
    calc ∫ ω, ampField u ω z * θ ω z ∂μ
        = ∫ ω, ampField u (shiftSite z ω) 0 * θ (shiftSite z ω) 0 ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [hθ_shift_ae z] with ω hω
          rw [hω]; simp [ampField, shiftSite]
      _ = ∫ ω, ampField u ω 0 * θ ω 0 ∂(μ.map (shiftSite z)) :=
          (integral_map hmeas_sz.aemeasurable (hstat z ▸ hint_f)).symm
      _ = ∫ ω, ampField u ω 0 * θ ω 0 ∂μ := by rw [hstat z]
  have hθ0_sq_le : ∀ L : ℕ,
      (∫ ω, ampField u ω 0 * θ ω 0 ∂μ) ^ 2 ≤
        ((box (d := d) L).card : ℝ)⁻¹ ^ 2 *
          ∑ x ∈ box (d := d) L, ∑ y ∈ box (d := d) L,
            ∫ ω, ampField u ω x * ampField u ω y * freeTwoPointLim β (ampField u ω) x y ∂μ := by
    intro L
    let cL : ℝ := ((box (d := d) L).card : ℝ)⁻¹
    have hcard_pos : (0 : ℝ) < (box (d := d) L).card := Nat.cast_pos.mpr (box_card_pos L)
    let avgL : Config d n → ℝ := fun ω => cL * ∑ x ∈ box (d := d) L, ampField u ω x * θ ω x
    have havgL_int : Integrable avgL μ := by
      refine Integrable.const_mul (integrable_finset_sum _ fun x _ => ?_) cL
      exact Integrable.of_bound
        (((measurable_pi_apply x).comp hmeas_amp).mul (hθ_meas x)).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω => by
          simp only [ampField]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (abs_nonneg _), abs_of_nonneg (hθ_bd ω x).1]
          exact mul_le_one₀ (abs_spinDot_le_one _ _) (hθ_bd ω x).1 (hθ_bd ω x).2)
    have havgL_eq : ∫ ω, ampField u ω 0 * θ ω 0 ∂μ = ∫ ω, avgL ω ∂μ := by
      dsimp only [avgL]
      rw [integral_const_mul, integral_finset_sum]
      · simp_rw [hθ_int_eq, Finset.sum_const, nsmul_eq_mul]
        dsimp only [cL]; rw [← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul]
      · intro x _
        exact Integrable.of_bound
          (((measurable_pi_apply x).comp hmeas_amp).mul (hθ_meas x)).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun ω => by
            simp only [ampField]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (abs_nonneg _), abs_of_nonneg (hθ_bd ω x).1]
            exact mul_le_one₀ (abs_spinDot_le_one _ _) (hθ_bd ω x).1 (hθ_bd ω x).2)
    have havgL_sq_int : Integrable (fun ω => (avgL ω) ^ 2) μ := by
      refine Integrable.of_bound (havgL_int.aestronglyMeasurable.pow 2) 1
        (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : |avgL ω| ≤ 1 := by
        dsimp only [avgL]
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hcard_pos.le)]
        calc cL * |∑ x ∈ box (d := d) L, ampField u ω x * θ ω x|
            ≤ cL * ∑ x ∈ box (d := d) L, |ampField u ω x * θ ω x| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hcard_pos.le)
          _ ≤ cL * ∑ _x ∈ box (d := d) L, (1 : ℝ) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (inv_nonneg.mpr hcard_pos.le)
              simp only [ampField]; rw [abs_mul, abs_of_nonneg (abs_nonneg _), abs_of_nonneg (hθ_bd ω x).1]
              exact mul_le_one₀ (abs_spinDot_le_one _ _) (hθ_bd ω x).1 (hθ_bd ω x).2
          _ = 1 := by simp [cL, inv_mul_cancel₀ hcard_pos.ne']
      nlinarith [sq_abs (avgL ω), abs_nonneg (avgL ω)]
    rw [havgL_eq]
    refine le_trans (sq_integral_le_integral_sq μ avgL havgL_int havgL_sq_int) ?_
    -- Pointwise a.e. bound: `(avgL ω)^2 ≤ cL^2 * ∑ x, ∑ y, r_x r_y * freeTwoPointLim`
    have hpoint : ∀ᵐ ω ∂μ, (avgL ω) ^ 2 ≤
        cL ^ 2 * ∑ x ∈ box (d := d) L, ∑ y ∈ box (d := d) L,
          ampField u ω x * ampField u ω y * freeTwoPointLim β (ampField u ω) x y := by
      filter_upwards [hae_pos, hae_atmost1_fiber] with ω hω hat1
      let P := doubleCurrentLimit β hβ (ampField u ω)
      let I : Site d → BondConfig d → ℝ := fun x ω_b =>
        ({ω_b | InInfiniteCluster ω_b x}).indicator (fun _ => 1) ω_b
      let S : BondConfig d → ℝ := fun ω_b => cL * ∑ x ∈ box (d := d) L, ampField u ω x * I x ω_b
      have hS_int : Integrable S P :=
        Integrable.const_mul (integrable_finset_sum _ fun x _ =>
          ((integrable_const (1 : ℝ)).indicator (hmeas_inf x)).const_mul _) cL
      have hS_sq_int : Integrable (fun ω_b => (S ω_b) ^ 2) P := by
        refine Integrable.of_bound (hS_int.aestronglyMeasurable.pow 2) 1
          (Filter.Eventually.of_forall fun ω_b => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h1 : |S ω_b| ≤ 1 := by
          dsimp only [S]
          rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hcard_pos.le)]
          calc cL * |∑ x ∈ box (d := d) L, ampField u ω x * I x ω_b|
              ≤ cL * ∑ x ∈ box (d := d) L, |ampField u ω x * I x ω_b| :=
                mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hcard_pos.le)
            _ ≤ cL * ∑ _x ∈ box (d := d) L, (1 : ℝ) := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (inv_nonneg.mpr hcard_pos.le)
                simp only [ampField]; rw [abs_mul, abs_of_nonneg (abs_nonneg _)]
                have hI : |I x ω_b| ≤ 1 := by
                  dsimp only [I]; rw [Set.indicator_apply]; split_ifs <;> norm_num
                exact mul_le_one₀ (abs_spinDot_le_one _ _) (abs_nonneg _) hI
            _ = 1 := by simp [cL, inv_mul_cancel₀ hcard_pos.ne']
        nlinarith [sq_abs (S ω_b), abs_nonneg (S ω_b)]
      have havg_eq_int : avgL ω = ∫ ω_b, S ω_b ∂P := by
        dsimp only [avgL, S]
        rw [integral_const_mul, integral_finset_sum]
        · congr 1; refine Finset.sum_congr rfl fun x _ => ?_
          rw [integral_const_mul]; congr 1
          dsimp only [I, θ]
          rw [integral_indicator_const _ (hmeas_inf x), smul_eq_mul, mul_one, Measure.real]
        · intro x _; exact ((integrable_const (1 : ℝ)).indicator (hmeas_inf x)).const_mul _
      rw [havg_eq_int]
      refine le_trans (sq_integral_le_integral_sq P S hS_int hS_sq_int) ?_
      have hS_sq : ∀ ω_b, (S ω_b) ^ 2 = cL ^ 2 * ∑ x ∈ box (d := d) L, ∑ y ∈ box (d := d) L,
          ampField u ω x * ampField u ω y * (I x ω_b * I y ω_b) := fun ω_b => by
        dsimp only [S]
        rw [mul_pow, pow_two (∑ x ∈ box (d := d) L, ampField u ω x * I x ω_b), Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      simp_rw [hS_sq]
      rw [integral_const_mul, integral_finset_sum]
      · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (sq_nonneg _)
        rw [integral_finset_sum]
        · refine Finset.sum_le_sum fun y _ => ?_
          rw [integral_const_mul]
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          have hle_conn : ∫ ω_b, I x ω_b * I y ω_b ∂P ≤
              (P {ω_b | (openBondGraph ω_b).Reachable x y}).toReal := by
            have h1 : (P {ω_b | (openBondGraph ω_b).Reachable x y}).toReal =
                ∫ ω_b, ({ω_b | (openBondGraph ω_b).Reachable x y}).indicator (fun _ => (1 : ℝ)) ω_b ∂P := by
              rw [integral_indicator_const _ (hmeas_conn x y), smul_eq_mul, mul_one, Measure.real]
            rw [h1]
            refine integral_mono_ae
              (Integrable.of_bound
                ((((measurable_const.indicator (hmeas_inf x)).mul
                  (measurable_const.indicator (hmeas_inf y)))).aestronglyMeasurable) 1
                (Filter.Eventually.of_forall fun ω_b => by
                  dsimp only [I]; rw [Set.indicator_apply, Set.indicator_apply]; split_ifs <;> norm_num))
              ((integrable_const (1 : ℝ)).indicator (hmeas_conn x y)) ?_
            filter_upwards [hat1] with ω_b h1'
            by_cases hxI : InInfiniteCluster ω_b x <;> by_cases hyI : InInfiniteCluster ω_b y
            · have hrc := h1' x y hxI hyI
              simp [I, hxI, hyI, hrc]
            all_goals simp [I, hxI, hyI, Set.indicator_apply]; split_ifs <;> norm_num
          exact le_trans hle_conn (doubleCurrentLimit_conn_le_free β hβ (ampField u ω) hω x y)
        · intro y _
          exact (Integrable.of_bound
            ((measurable_const.indicator (hmeas_inf x)).mul (measurable_const.indicator (hmeas_inf y))).aestronglyMeasurable
            1 (Filter.Eventually.of_forall fun ω_b => by
              rw [Pi.mul_apply, Set.indicator_apply, Set.indicator_apply]; split_ifs <;> norm_num)).const_mul _
      · intro x _
        exact integrable_finset_sum _ fun y _ =>
          (Integrable.of_bound
            ((measurable_const.indicator (hmeas_inf x)).mul (measurable_const.indicator (hmeas_inf y))).aestronglyMeasurable
            1 (Filter.Eventually.of_forall fun ω_b => by
              rw [Pi.mul_apply, Set.indicator_apply, Set.indicator_apply]; split_ifs <;> norm_num)).const_mul _
    have hrhs_int : ∀ x y : Site d,
        Integrable (fun ω => ampField u ω x * ampField u ω y * freeTwoPointLim β (ampField u ω) x y) μ := by
      intro x y
      have hmeas_f2 : Measurable (fun ω => freeTwoPointLim β (ampField u ω) x y) := by
        unfold freeTwoPointLim
        split_ifs
        · exact measurable_const
        · unfold spinProdFreeLim
          refine measurable_ciSup_nat_bd
            (fun k ω => spinProdFreeBox β (ampField u ω) (k + minBoxRadius {x, y}) {x, y})
            (fun k => ?_) (fun ω => ⟨1, ?_⟩)
          have hsub : ({x, y} : Finset (Site d)) ⊆ box (d := d) (k + minBoxRadius {x, y}) :=
            (subset_box_minBoxRadius _).trans (box_mono (Nat.le_add_left _ _))
          simp only [spinProdFreeBox, dif_pos hsub]
          unfold isingExpect isingZ isingWeight
          have hmeas_H : ∀ σ : box (d := d) (k + minBoxRadius {x, y}) → Bool,
              Measurable (fun ω : Config d n =>
                isingEnergy (internalEdgesSub (box (k + minBoxRadius {x, y})))
                  (JΛ β (ampField u ω) (box (k + minBoxRadius {x, y}))) 0 σ) := by
            intro σ; unfold isingEnergy
            refine Measurable.add (Finset.measurable_sum _ fun e _ => Measurable.mul ?_ measurable_const)
              measurable_const
            induction e using Sym2.ind with
            | _ a b =>
              simp only [JΛ, Sym2.map_mk, embeddedCoupling, Sym2.lift_mk]
              exact (measurable_const.mul ((measurable_pi_apply a.1).comp hmeas_amp)).mul
                ((measurable_pi_apply b.1).comp hmeas_amp)
          · exact Measurable.div
              (Finset.measurable_sum _ fun σ _ =>
                (Real.continuous_exp.measurable.comp (hmeas_H σ)).mul measurable_const)
              (Finset.measurable_sum _ fun σ _ => Real.continuous_exp.measurable.comp (hmeas_H σ))
          · rintro _ ⟨k, rfl⟩
            have hsub : ({x, y} : Finset (Site d)) ⊆ box (d := d) (k + minBoxRadius {x, y}) :=
              (subset_box_minBoxRadius _).trans (box_mono (Nat.le_add_left _ _))
            simp only [spinProdFreeBox, dif_pos hsub]
            exact le_trans (le_abs_self _) (abs_isingExpect_le _ _ _ _ 1 fun σ => by
              unfold spinProd; rw [Finset.abs_prod]
              exact le_of_eq (Finset.prod_eq_one fun z _ => by cases σ z <;> simp [isingSpin]))
      refine Integrable.of_bound
        ((((measurable_pi_apply x).comp hmeas_amp).mul ((measurable_pi_apply y).comp hmeas_amp)).mul hmeas_f2).aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun ω => by
          simp only [ampField]
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (abs_nonneg _), abs_of_nonneg (abs_nonneg _)]
          have h12 : |spinDot u (ω x)| * |spinDot u (ω y)| ≤ 1 := by
            have := abs_spinDot_le_one u (ω x); have := abs_spinDot_le_one u (ω y)
            nlinarith [abs_nonneg (spinDot u (ω x)), abs_nonneg (spinDot u (ω y))]
          have h3 : |freeTwoPointLim β (ampField u ω) x y| ≤ 1 := by
            have hnn : 0 ≤ freeTwoPointLim β (ampField u ω) x y := by
              unfold freeTwoPointLim; split_ifs
              · exact zero_le_one
              · exact spinProdFreeLim_nonneg hβ.le (fun _ => abs_nonneg _) _
            have hle1 : freeTwoPointLim β (ampField u ω) x y ≤ 1 := by
              refine le_of_tendsto (tendsto_freeTwoPointBox hβ.le (fun _ => abs_nonneg _) x y)
                (Filter.Eventually.of_forall fun R => ?_)
              unfold freeTwoPointBox; split_ifs with hx hy
              · exact le_trans (le_abs_self _) (abs_isingExpect_le _ _ _ _ 1 fun σ => by
                  cases σ ⟨x, hx⟩ <;> cases σ ⟨y, hy⟩ <;> simp [isingSpin])
              · exact zero_le_one
              · exact zero_le_one
            rw [abs_of_nonneg hnn]; exact hle1
          exact mul_le_one₀ h12 (abs_nonneg _) h3)
    calc ∫ ω, (avgL ω) ^ 2 ∂μ
        ≤ ∫ ω, cL ^ 2 * ∑ x ∈ box (d := d) L, ∑ y ∈ box (d := d) L,
            ampField u ω x * ampField u ω y * freeTwoPointLim β (ampField u ω) x y ∂μ :=
          integral_mono_ae havgL_sq_int
            (Integrable.const_mul (integrable_finset_sum _ fun x _ =>
              integrable_finset_sum _ fun y _ => hrhs_int x y) _) hpoint
      _ = cL ^ 2 * ∑ x ∈ box (d := d) L, ∑ y ∈ box (d := d) L,
            ∫ ω, ampField u ω x * ampField u ω y * freeTwoPointLim β (ampField u ω) x y ∂μ := by
          rw [integral_const_mul, integral_finset_sum _ fun x _ => integrable_finset_sum _ fun y _ => hrhs_int x y]
          congr 1; refine Finset.sum_congr rfl fun x _ => integral_finset_sum _ fun y _ => hrhs_int x y
  have hθ0_int_zero : ∫ ω, ampField u ω 0 * θ ω 0 ∂μ = 0 := by
    have hsq0 : (∫ ω, ampField u ω 0 * θ ω 0 ∂μ) ^ 2 ≤ 0 :=
      ge_of_tendsto' (vanishing_freeTwoPoint_avg d n β hβ μ hper hvan u) hθ0_sq_le
    nlinarith [sq_nonneg (∫ ω, ampField u ω 0 * θ ω 0 ∂μ)]
  have hae_θ0_zero : ∀ᵐ ω ∂μ, θ ω 0 = 0 := by
    have hint_prod : Integrable (fun ω => ampField u ω 0 * θ ω 0) μ :=
      Integrable.of_bound
        (((measurable_pi_apply 0).comp hmeas_amp).mul (hθ_meas 0)).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω => by
          simp only [ampField]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (abs_nonneg _), abs_of_nonneg (hθ_bd ω 0).1]
          exact mul_le_one₀ (abs_spinDot_le_one _ _) (hθ_bd ω 0).1 (hθ_bd ω 0).2)
    have hae_prod0 : ∀ᵐ ω ∂μ, ampField u ω 0 * θ ω 0 = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun ω => mul_nonneg (abs_nonneg _) (hθ_bd ω 0).1) hint_prod).mp
        hθ0_int_zero
    filter_upwards [hae_pos, hae_prod0] with ω hω h0
    exact (mul_eq_zero.mp h0).resolve_left (hω 0).ne'
  have hae_θ_all_zero : ∀ᵐ ω ∂μ, ∀ x : Site d,
      doubleCurrentLimit β hβ (ampField u ω) {ω_b | InInfiniteCluster ω_b x} = 0 := by
    rw [ae_all_iff]
    intro x
    have hmeas_sx : Measurable (shiftSite (d := d) (n := n) x) :=
      measurable_pi_iff.mpr fun z => measurable_pi_apply (z + x)
    have hae_sh : ∀ᵐ ω ∂μ, θ (shiftSite x ω) 0 = 0 := by
      have h1 : ∀ᵐ ω ∂(μ.map (shiftSite x)), θ ω 0 = 0 := by rw [hstat x]; exact hae_θ0_zero
      exact ae_of_ae_map hmeas_sx.aemeasurable h1
    filter_upwards [hae_sh, hθ_shift_ae x] with ω h1 h2
    have h0 : (doubleCurrentLimit β hβ (ampField u ω) {ω_b | InInfiniteCluster ω_b x}).toReal = 0 := by
      simpa [θ, h2] using h1
    exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top _ _)
  -- Step 2: Deduce `plusMagLim β (ampField u ω) x * plusMagLim β (ampField u ω) y ≤ freeTwoPointLim` a.s.
  have hae_mag_prod : ∀ᵐ ω ∂μ, ∀ x y : Site d,
      plusMagLim β (ampField u ω) x * plusMagLim β (ampField u ω) y ≤
        freeTwoPointLim β (ampField u ω) x y := by
    filter_upwards [hae_pos, hae_θ_all_zero] with ω hω hno x y
    calc plusMagLim β (ampField u ω) x * plusMagLim β (ampField u ω) y
        ≤ plusTwoPointLim β (ampField u ω) x y :=
          plusMagLim_mul_le_plusTwoPointLim β hβ.le (ampField u ω) (fun z => (hω z).le) x y
      _ = freeTwoPointLim β (ampField u ω) x y :=
          plusTwoPointLim_eq_free_of_no_inf_cluster β hβ (ampField u ω) hω x y (hno x)
  -- Step 3: Repeat Cauchy-Schwarz for `m(ω, x) = plusMagLim β (ampField u ω) x`
  let m : Config d n → Site d → ℝ := fun ω x => plusMagLim β (ampField u ω) x
  have hm_meas : ∀ x : Site d, Measurable (fun ω => m ω x) := fun x => by
    unfold m plusMagLim spinProdPlusLim
    refine measurable_ciInf_nat_bd
      (fun L ω => spinProdPlusBox β (ampField u ω) (L + minBoxRadius {x}) {x})
      (fun L => (continuous_plusMagBox β (L + minBoxRadius {x}) x
        ((subset_box_minBoxRadius {x}).trans (box_mono (Nat.le_add_left _ _))
          (Finset.mem_singleton_self x))).measurable.comp hmeas_amp)
      (fun ω => ⟨-1, ?_⟩)
    rintro _ ⟨L, rfl⟩
    dsimp only
    have hsub : ({x} : Finset (Site d)) ⊆ box (d := d) (L + minBoxRadius {x}) :=
      (subset_box_minBoxRadius _).trans (box_mono (Nat.le_add_left _ _))
    rw [spinProdPlusBox_eq_isingExpect β (ampField u ω) hsub]
    exact neg_le_of_abs_le (abs_isingExpect_le _ _ _ _ 1 fun σ => by
      unfold spinProd; rw [Finset.abs_prod]
      exact le_of_eq (Finset.prod_eq_one fun z _ => by cases σ z <;> simp [isingSpin]))
  have hm_bd : ∀ ω x, 0 ≤ m ω x ∧ m ω x ≤ 1 := fun ω x =>
    ⟨spinProdPlusLim_nonneg hβ.le (fun _ => abs_nonneg _) {x},
      le_of_tendsto (tendsto_spinProdPlusBox hβ.le (fun _ => abs_nonneg _) {x})
        (Filter.Eventually.of_forall fun L => spinProdPlusBox_le_one _ _ _ _)⟩
  have hm_shift : ∀ (z : Site d) (ω : Config d n), m (shiftSite z ω) 0 = m ω z := by
    intro z ω
    dsimp only [m, plusMagLim]
    have h1 := (spinProd_shift_lim β hβ.le (ampField u ω) (fun _ => abs_nonneg _) z {0}).2
    have hamp : shiftAmp z (ampField u ω) = ampField u (shiftSite z ω) := rfl
    rw [hamp] at h1
    simpa using h1
  have hm_int_eq : ∀ z : Site d,
      ∫ ω, ampField u ω z * m ω z ∂μ = ∫ ω, ampField u ω 0 * m ω 0 ∂μ := by
    intro z
    have hmeas_sz : Measurable (shiftSite (d := d) (n := n) z) :=
      measurable_pi_iff.mpr fun x => measurable_pi_apply (x + z)
    have hint_f : AEStronglyMeasurable (fun ω => ampField u ω 0 * m ω 0) μ :=
      (((measurable_pi_apply 0).comp hmeas_amp).mul (hm_meas 0)).aestronglyMeasurable
    calc ∫ ω, ampField u ω z * m ω z ∂μ
        = ∫ ω, ampField u (shiftSite z ω) 0 * m (shiftSite z ω) 0 ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
          dsimp only
          rw [hm_shift z ω]; simp [ampField, shiftSite]
      _ = ∫ ω, ampField u ω 0 * m ω 0 ∂(μ.map (shiftSite z)) :=
          (integral_map hmeas_sz.aemeasurable (hstat z ▸ hint_f)).symm
      _ = ∫ ω, ampField u ω 0 * m ω 0 ∂μ := by rw [hstat z]
  have hm0_sq_le : ∀ L : ℕ,
      (∫ ω, ampField u ω 0 * m ω 0 ∂μ) ^ 2 ≤
        ((box (d := d) L).card : ℝ)⁻¹ ^ 2 *
          ∑ x ∈ box (d := d) L, ∑ y ∈ box (d := d) L,
            ∫ ω, ampField u ω x * ampField u ω y * freeTwoPointLim β (ampField u ω) x y ∂μ := by
    intro L
    let cL : ℝ := ((box (d := d) L).card : ℝ)⁻¹
    have hcard_pos : (0 : ℝ) < (box (d := d) L).card := Nat.cast_pos.mpr (box_card_pos L)
    let avgM : Config d n → ℝ := fun ω => cL * ∑ x ∈ box (d := d) L, ampField u ω x * m ω x
    have havgM_int : Integrable avgM μ :=
      Integrable.const_mul (integrable_finset_sum _ fun x _ =>
        Integrable.of_bound (((measurable_pi_apply x).comp hmeas_amp).mul (hm_meas x)).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun ω => by
            simp only [Pi.mul_apply, Function.comp_def, ampField]
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (abs_nonneg _), abs_of_nonneg (hm_bd ω x).1]
            exact mul_le_one₀ (abs_spinDot_le_one _ _) (hm_bd ω x).1 (hm_bd ω x).2)) cL
    have havgM_sq_int : Integrable (fun ω => (avgM ω) ^ 2) μ := by
      refine Integrable.of_bound (havgM_int.aestronglyMeasurable.pow 2) 1
        (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : |avgM ω| ≤ 1 := by
        dsimp only [avgM]
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hcard_pos.le)]
        calc cL * |∑ x ∈ box (d := d) L, ampField u ω x * m ω x|
            ≤ cL * ∑ x ∈ box (d := d) L, |ampField u ω x * m ω x| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hcard_pos.le)
          _ ≤ cL * ∑ _x ∈ box (d := d) L, (1 : ℝ) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (inv_nonneg.mpr hcard_pos.le)
              simp only [ampField]; rw [abs_mul, abs_of_nonneg (abs_nonneg _), abs_of_nonneg (hm_bd ω x).1]
              exact mul_le_one₀ (abs_spinDot_le_one _ _) (hm_bd ω x).1 (hm_bd ω x).2
          _ = 1 := by simp [cL, inv_mul_cancel₀ hcard_pos.ne']
      nlinarith [sq_abs (avgM ω), abs_nonneg (avgM ω)]
    have havgM_eq : ∫ ω, ampField u ω 0 * m ω 0 ∂μ = ∫ ω, avgM ω ∂μ := by
      dsimp only [avgM]
      rw [integral_const_mul, integral_finset_sum]
      · simp_rw [hm_int_eq, Finset.sum_const, nsmul_eq_mul]
        dsimp only [cL]; rw [← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul]
      · intro x _
        exact Integrable.of_bound (((measurable_pi_apply x).comp hmeas_amp).mul (hm_meas x)).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun ω => by
            simp only [ampField]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (abs_nonneg _), abs_of_nonneg (hm_bd ω x).1]
            exact mul_le_one₀ (abs_spinDot_le_one _ _) (hm_bd ω x).1 (hm_bd ω x).2)
    have hrhs_int : ∀ x y : Site d,
        Integrable (fun ω => ampField u ω x * ampField u ω y * freeTwoPointLim β (ampField u ω) x y) μ := by
      intro x y
      have hmeas_f2 : Measurable (fun ω => freeTwoPointLim β (ampField u ω) x y) := by
        unfold freeTwoPointLim; split_ifs
        · exact measurable_const
        · unfold spinProdFreeLim
          refine measurable_ciSup_nat_bd
            (fun k ω => spinProdFreeBox β (ampField u ω) (k + minBoxRadius {x, y}) {x, y})
            (fun k => ?_) (fun ω => ⟨1, ?_⟩)
          have hsub : ({x, y} : Finset (Site d)) ⊆ box (d := d) (k + minBoxRadius {x, y}) :=
            (subset_box_minBoxRadius _).trans (box_mono (Nat.le_add_left _ _))
          simp only [spinProdFreeBox, dif_pos hsub]
          unfold isingExpect isingZ isingWeight
          have hmeas_H : ∀ σ : box (d := d) (k + minBoxRadius {x, y}) → Bool,
              Measurable (fun ω : Config d n =>
                isingEnergy (internalEdgesSub (box (k + minBoxRadius {x, y})))
                  (JΛ β (ampField u ω) (box (k + minBoxRadius {x, y}))) 0 σ) := by
            intro σ; unfold isingEnergy
            refine Measurable.add (Finset.measurable_sum _ fun e _ => Measurable.mul ?_ measurable_const)
              measurable_const
            induction e using Sym2.ind with
            | _ a b =>
              simp only [JΛ, Sym2.map_mk, embeddedCoupling, Sym2.lift_mk]
              exact (measurable_const.mul ((measurable_pi_apply a.1).comp hmeas_amp)).mul
                ((measurable_pi_apply b.1).comp hmeas_amp)
          · exact Measurable.div
              (Finset.measurable_sum _ fun σ _ =>
                (Real.continuous_exp.measurable.comp (hmeas_H σ)).mul measurable_const)
              (Finset.measurable_sum _ fun σ _ => Real.continuous_exp.measurable.comp (hmeas_H σ))
          · rintro _ ⟨k, rfl⟩
            have hsub : ({x, y} : Finset (Site d)) ⊆ box (d := d) (k + minBoxRadius {x, y}) :=
              (subset_box_minBoxRadius _).trans (box_mono (Nat.le_add_left _ _))
            simp only [spinProdFreeBox, dif_pos hsub]
            exact le_trans (le_abs_self _) (abs_isingExpect_le _ _ _ _ 1 fun σ => by
              unfold spinProd; rw [Finset.abs_prod]
              exact le_of_eq (Finset.prod_eq_one fun z _ => by cases σ z <;> simp [isingSpin]))
      refine Integrable.of_bound
        ((((measurable_pi_apply x).comp hmeas_amp).mul ((measurable_pi_apply y).comp hmeas_amp)).mul hmeas_f2).aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun ω => by
          simp only [ampField]
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (abs_nonneg _), abs_of_nonneg (abs_nonneg _)]
          have h12 : |spinDot u (ω x)| * |spinDot u (ω y)| ≤ 1 := by
            have := abs_spinDot_le_one u (ω x); have := abs_spinDot_le_one u (ω y)
            nlinarith [abs_nonneg (spinDot u (ω x)), abs_nonneg (spinDot u (ω y))]
          have h3 : |freeTwoPointLim β (ampField u ω) x y| ≤ 1 := by
            have hnn : 0 ≤ freeTwoPointLim β (ampField u ω) x y := by
              unfold freeTwoPointLim; split_ifs
              · exact zero_le_one
              · exact spinProdFreeLim_nonneg hβ.le (fun _ => abs_nonneg _) _
            have hle1 : freeTwoPointLim β (ampField u ω) x y ≤ 1 := by
              refine le_of_tendsto (tendsto_freeTwoPointBox hβ.le (fun _ => abs_nonneg _) x y)
                (Filter.Eventually.of_forall fun R => ?_)
              unfold freeTwoPointBox; split_ifs with hx hy
              · exact le_trans (le_abs_self _) (abs_isingExpect_le _ _ _ _ 1 fun σ => by
                  cases σ ⟨x, hx⟩ <;> cases σ ⟨y, hy⟩ <;> simp [isingSpin])
              · exact zero_le_one
              · exact zero_le_one
            rw [abs_of_nonneg hnn]; exact hle1
          exact mul_le_one₀ h12 (abs_nonneg _) h3)
    rw [havgM_eq]
    refine le_trans (sq_integral_le_integral_sq μ avgM havgM_int havgM_sq_int) ?_
    calc ∫ ω, (avgM ω) ^ 2 ∂μ
        ≤ ∫ ω, cL ^ 2 * ∑ x ∈ box (d := d) L, ∑ y ∈ box (d := d) L,
            ampField u ω x * ampField u ω y * freeTwoPointLim β (ampField u ω) x y ∂μ := by
          refine integral_mono_ae havgM_sq_int
            (Integrable.const_mul (integrable_finset_sum _ fun x _ =>
              integrable_finset_sum _ fun y _ => hrhs_int x y) _) ?_
          filter_upwards [hae_mag_prod] with ω hω
          have hexp : (avgM ω) ^ 2 = cL ^ 2 * ∑ x ∈ box (d := d) L, ∑ y ∈ box (d := d) L,
              ampField u ω x * ampField u ω y * (m ω x * m ω y) := by
            dsimp only [avgM]
            rw [mul_pow, pow_two (∑ x ∈ box (d := d) L, ampField u ω x * m ω x), Finset.sum_mul]
            congr 1; refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
          rw [hexp]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
            Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hω x y)
              (mul_nonneg (abs_nonneg _) (abs_nonneg _))) (sq_nonneg _)
      _ = cL ^ 2 * ∑ x ∈ box (d := d) L, ∑ y ∈ box (d := d) L,
            ∫ ω, ampField u ω x * ampField u ω y * freeTwoPointLim β (ampField u ω) x y ∂μ := by
          rw [integral_const_mul, integral_finset_sum _ fun x _ => integrable_finset_sum _ fun y _ => hrhs_int x y]
          congr 1; refine Finset.sum_congr rfl fun x _ => integral_finset_sum _ fun y _ => hrhs_int x y
  have hm0_int_zero : ∫ ω, ampField u ω 0 * m ω 0 ∂μ = 0 := by
    have hsq0 : (∫ ω, ampField u ω 0 * m ω 0 ∂μ) ^ 2 ≤ 0 :=
      ge_of_tendsto' (vanishing_freeTwoPoint_avg d n β hβ μ hper hvan u) hm0_sq_le
    nlinarith [sq_nonneg (∫ ω, ampField u ω 0 * m ω 0 ∂μ)]
  have hae_m0_zero : ∀ᵐ ω ∂μ, m ω 0 = 0 := by
    have hint_prod : Integrable (fun ω => ampField u ω 0 * m ω 0) μ :=
      Integrable.of_bound (((measurable_pi_apply 0).comp hmeas_amp).mul (hm_meas 0)).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω => by
          simp only [ampField]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (abs_nonneg _), abs_of_nonneg (hm_bd ω 0).1]
          exact mul_le_one₀ (abs_spinDot_le_one _ _) (hm_bd ω 0).1 (hm_bd ω 0).2)
    have hae_prod0 : ∀ᵐ ω ∂μ, ampField u ω 0 * m ω 0 = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun ω => mul_nonneg (abs_nonneg _) (hm_bd ω 0).1) hint_prod).mp
        hm0_int_zero
    filter_upwards [hae_pos, hae_prod0] with ω hω h0
    exact (mul_eq_zero.mp h0).resolve_left (hω 0).ne'
  have hae_m_all_zero : ∀ᵐ ω ∂μ, ∀ x : Site d, plusMagLim β (ampField u ω) x = 0 := by
    rw [ae_all_iff]
    intro x
    have hmeas_sx : Measurable (shiftSite (d := d) (n := n) x) :=
      measurable_pi_iff.mpr fun z => measurable_pi_apply (z + x)
    have hae_sh : ∀ᵐ ω ∂μ, m (shiftSite x ω) 0 = 0 := by
      have h1 : ∀ᵐ ω ∂(μ.map (shiftSite x)), m ω 0 = 0 := by rw [hstat x]; exact hae_m0_zero
      exact ae_of_ae_map hmeas_sx.aemeasurable h1
    filter_upwards [hae_sh] with ω h1
    simpa [hm_shift x ω, m] using h1
  filter_upwards [hae_m_all_zero] with ω hω
  exact (hasUniqueSignGibbs_iff_plusMag_eq_zero β hβ (ampField u ω) (fun _ => abs_nonneg _)).mpr hω

/-- **Proposition 4.1 — Part 2 (Downward monotonicity in the amplitude environment)**:
If `0 ≤ r' x ≤ r x` for all `x` and `HasUniqueSignGibbs β r`, then `HasUniqueSignGibbs β r'`. -/
theorem hasUniqueSignGibbs_mono {d : ℕ} (β : ℝ) (hβ : 0 < β)
    {r r' : Site d → ℝ} (hr' : ∀ x, 0 ≤ r' x) (hle : ∀ x, r' x ≤ r x)
    (huniq : HasUniqueSignGibbs β r) :
    HasUniqueSignGibbs β r' := by
  have hr : ∀ x, 0 ≤ r x := fun x => le_trans (hr' x) (hle x)
  have hmag_r : ∀ x, plusMagLim β r x = 0 :=
    (hasUniqueSignGibbs_iff_plusMag_eq_zero β hβ r hr).mp huniq
  rw [hasUniqueSignGibbs_iff_plusMag_eq_zero β hβ r' hr']
  intro x
  have hle_lim : plusMagLim β r' x ≤ plusMagLim β r x := by
    refine le_of_tendsto_of_tendsto (tendsto_spinProdPlusBox hβ.le hr' {x})
      (tendsto_spinProdPlusBox hβ.le hr {x}) ?_
    filter_upwards [Filter.eventually_ge_atTop (linfNorm x)] with (L : ℕ) hL
    have hxS : ({x} : Finset (Site d)) ⊆ box (d := d) L :=
      Finset.singleton_subset_iff.mpr (mem_box_iff.mpr hL)
    rw [spinProdPlusBox_eq_isingExpect β r' hxS, spinProdPlusBox_eq_isingExpect β r hxS]
    refine isingExpect_mono_coupling_field _ _ _ _ _
      (fun e _ => JΛ_nonneg hβ.le hr' _ e)
      (fun e _ => by
        induction e using Sym2.ind with
        | _ a b =>
          simp only [JΛ, Sym2.map_mk, embeddedCoupling, Sym2.lift_mk]
          have h1 : 0 ≤ β * r' a.1 := mul_nonneg hβ.le (hr' a.1)
          have h2 : β * r' a.1 ≤ β * r a.1 := mul_le_mul_of_nonneg_left (hle a.1) hβ.le
          exact mul_le_mul h2 (hle b.1) (hr' b.1) (mul_nonneg hβ.le (hr a.1)))
      (plusField_nonneg hβ.le hr' _)
      (fun v => Finset.sum_le_sum fun y _ => by
        have h2 : β * r' v.1 ≤ β * r v.1 := mul_le_mul_of_nonneg_left (hle v.1) hβ.le
        exact mul_le_mul h2 (hle y) (hr' y) (mul_nonneg hβ.le (hr v.1)))
      _
  exact le_antisymm (hle_lim.trans (le_of_eq (hmag_r x))) (spinProdPlusLim_nonneg hβ.le hr' {x})

/-- **Proposition 4.1 — Part 3 (Hyperplane reflection invariance from unique sign Gibbs)**:
If `η` is a zero-field Gibbs state at `β > 0` such that `HasUniqueSignGibbs β (ampField v ω)`
for `η`-a.e. `ω`, then `η` is invariant under reflection across `v^⊥`. -/
theorem reflection_invariant_of_ae_unique_sign_gibbs
    {d n : ℕ} [NeZero n] (β : ℝ) (hβ : 0 < β)
    (η : Measure (Config d n)) (hG : IsZeroFieldGibbsState β η)
    (v : Spin n) (huniq : ∀ᵐ ω ∂η, HasUniqueSignGibbs β (ampField v ω)) :
    η.map (rotateConfig (reflectAcross v)) = η := by
  haveI : IsProbabilityMeasure η := hG.1
  have hmeas_rot : Measurable (rotateConfig (d := d) (reflectAcross v)) :=
    measurable_pi_iff.mpr fun x => (measurable_rotateSpin (reflectAcross v)).comp (measurable_pi_apply x)
  haveI : IsProbabilityMeasure (η.map (rotateConfig (reflectAcross v))) :=
    ⟨by rw [Measure.map_apply hmeas_rot MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine measure_ext_config fun Λ₀ U hU => ?_
  let A : Set (Config d n) := (fun ω (x : Λ₀) => ω x.1) ⁻¹' U
  have hA_meas : MeasurableSet A :=
    hU.preimage (measurable_pi_iff.mpr fun x => measurable_pi_apply x.1)
  let F : Config d n → ℝ := A.indicator (fun _ => 1)
  have hF_meas : Measurable F := measurable_const.indicator hA_meas
  have hF_bd : ∀ ω, |F ω| ≤ 1 := fun ω => by dsimp only [F]; rw [Set.indicator_apply]; split_ifs <;> norm_num
  let F' : Config d n → ℝ := fun ω => F (rotateConfig (reflectAcross v) ω)
  have hF'_meas : Measurable F' := hF_meas.comp hmeas_rot
  have hF'_bd : ∀ ω, |F' ω| ≤ 1 := fun ω => hF_bd _
  suffices hEq_int : ∫ ω, F' ω ∂η = ∫ ω, F ω ∂η by
    have h1 : (η.map (rotateConfig (reflectAcross v)) A).toReal = ∫ ω, F' ω ∂η := by
      rw [Measure.map_apply hmeas_rot hA_meas]
      have hfn : F' = (rotateConfig (reflectAcross v) ⁻¹' A).indicator (fun _ => 1) := by
        ext ω; by_cases h : rotateConfig (reflectAcross v) ω ∈ A <;> simp [F', F, h]
      rw [hfn, integral_indicator_const _ (hA_meas.preimage hmeas_rot), smul_eq_mul, mul_one, Measure.real]
    have h2 : (η A).toReal = ∫ ω, F ω ∂η := by
      rw [integral_indicator_const _ hA_meas, smul_eq_mul, mul_one, Measure.real]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (h1.trans (hEq_int.trans h2.symm))
  have hdiff_le : ∀ L : ℕ, Λ₀ ⊆ box (d := d) L →
      |∫ ω, F' ω ∂η - ∫ ω, F ω ∂η| ≤
        4 * ∑ x ∈ Λ₀, ∫ ω, plusMagBox β (ampField v ω) L x ∂η := by
    intro L hΛ₀
    let Λ := box (d := d) L
    rw [zeroFieldGibbs_sign_average β η hG v Λ F hF_meas 1 hF_bd,
      zeroFieldGibbs_sign_average β η hG v Λ F' hF'_meas 1 hF'_bd]
    let g1 : Config d n → ℝ := fun ω =>
      ∫ σ, F' (setSignOn Λ v (fun x : Λ => σ x.1) ω)
        ∂(signGibbsKernel β (ampField v ω) Λ (signField v ω))
    let g2 : Config d n → ℝ := fun ω =>
      ∫ σ, F (setSignOn Λ v (fun x : Λ => σ x.1) ω)
        ∂(signGibbsKernel β (ampField v ω) Λ (signField v ω))
    have hpoint : ∀ ω : Config d n, |g1 ω - g2 ω| ≤ 4 * ∑ x ∈ Λ₀, plusMagBox β (ampField v ω) L x := by
      intro ω
      let r := ampField v ω
      have hr : ∀ x, 0 ≤ r x := fun _ => abs_nonneg _
      let f_ω : (Λ → Bool) → ℝ := fun σ => F (setSignOn Λ v σ ω)
      have hf_dep : ∀ σ₁ σ₂ : Λ → Bool,
          (∀ x ∈ Λ₀.attach.image (fun z => (⟨z.1, hΛ₀ z.2⟩ : Λ)), σ₁ x = σ₂ x) →
          f_ω σ₁ = f_ω σ₂ := by
        intro σ₁ σ₂ heq
        have hEq' : (fun x : Λ₀ => setSignOn Λ v σ₁ ω x.1) = (fun x : Λ₀ => setSignOn Λ v σ₂ ω x.1) := by
          funext x
          have hxΛ : x.1 ∈ Λ := hΛ₀ x.2
          simp only [setSignOn, dif_pos hxΛ]
          rw [heq ⟨x.1, hxΛ⟩ (Finset.mem_image.mpr ⟨x, Finset.mem_attach _ _, rfl⟩)]
        simp only [f_ω, F, A, Set.indicator_apply, Set.mem_preimage, hEq']
      have hg2_eq : g2 ω = isingExpect (internalEdgesSub Λ) (JΛ β r Λ) (boundaryField β r Λ (signField v ω)) f_ω := by
        dsimp only [g2]; rw [integral_signGibbsKernel_eq_isingExpect]
        congr 1; ext σ; dsimp only [f_ω]; congr 1; ext x
        by_cases hx : x ∈ Λ <;> simp [setSignOn, glueSign, hx]
      have hg1_eq : g1 ω = isingExpect (internalEdgesSub Λ) (JΛ β r Λ)
          (-boundaryField β r Λ (signField v ω)) f_ω := by
        dsimp only [g1]; rw [integral_signGibbsKernel_eq_isingExpect, isingExpect_flip_field]
        congr 1; ext σ
        have hEq' : (fun x : Λ₀ => rotateConfig (reflectAcross v)
              (setSignOn Λ v (fun z : Λ => glueSign Λ σ (signField v ω) z.1) ω) x.1) =
            (fun x : Λ₀ => setSignOn Λ v (fun w => !σ w) ω x.1) := by
          funext x
          have hxΛ : x.1 ∈ Λ := hΛ₀ x.2
          simp only [rotateConfig, setSignOn, glueSign, dif_pos hxΛ,
            setSign_not, rotateSpin_reflectAcross_invol]
        simp only [F', f_ω, F, A, Set.indicator_apply, Set.mem_preimage, hEq']
      let Iplus : ℝ := isingExpect (internalEdgesSub Λ) (JΛ β r Λ) (plusField β r Λ) f_ω
      have hbound_tau : ∀ τ : SignConfig d,
          |Iplus - isingExpect (internalEdgesSub Λ) (JΛ β r Λ) (boundaryField β r Λ τ) f_ω| ≤
            2 * ∑ x ∈ Λ₀, plusMagBox β r L x := by
        intro τ
        have hstep := isingExpect_sub_abs_le_of_le_field (internalEdgesSub Λ) (JΛ β r Λ)
          (boundaryField β r Λ τ) (plusField β r Λ)
          (fun e _ => JΛ_nonneg hβ.le hr _ e)
          (boundaryField_le_plusField hβ.le hr Λ τ)
          (Λ₀.attach.image fun z => ⟨z.1, hΛ₀ z.2⟩) f_ω 1 zero_le_one
          (fun σ => hF_bd _) hf_dep
        refine le_trans hstep ?_
        rw [one_mul, Finset.mul_sum,
          Finset.sum_image (g := fun z : ↥Λ₀ => (⟨z.1, hΛ₀ z.2⟩ : Λ))
            (fun _ _ _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h)),
          ← Finset.sum_attach Λ₀]
        refine Finset.sum_le_sum fun x _ => ?_
        have hxS : ({x.1} : Finset (Site d)) ⊆ box (d := d) L := Finset.singleton_subset_iff.mpr (hΛ₀ x.2)
        have hm_eq : isingExpect (internalEdgesSub Λ) (JΛ β r Λ) (plusField β r Λ)
            (fun σ => isingSpin (σ ⟨x.1, hΛ₀ x.2⟩)) = plusMagBox β r L x.1 := by
          unfold plusMagBox; rw [spinProdPlusBox_eq_isingExpect β r hxS]
          congr 1; ext σ; unfold spinProd
          have himg : ({x.1} : Finset (Site d)).attach.image (fun z => (⟨z.1, hxS z.2⟩ : box (d := d) L)) =
              {⟨x.1, hΛ₀ x.2⟩} := by
            ext z; simp only [Finset.mem_image, Finset.mem_attach, true_and, Finset.mem_singleton, Subtype.exists, Subtype.ext_iff]
            exact ⟨fun ⟨a, ha, hEq⟩ => ha ▸ hEq.symm, fun h => ⟨x.1, rfl, h.symm⟩⟩
          rw [himg, Finset.prod_singleton]
        have hlow : -plusMagBox β r L x.1 ≤
            isingExpect (internalEdgesSub Λ) (JΛ β r Λ) (boundaryField β r Λ τ)
              (fun σ => isingSpin (σ ⟨x.1, hΛ₀ x.2⟩)) := by
          have hcomp := ising_doubled_sign_comparison (internalEdgesSub Λ) (JΛ β r Λ)
            (boundaryField β r Λ τ) (fun e _ => JΛ_nonneg hβ.le hr _ e) {⟨x.1, hΛ₀ x.2⟩}
          have hmono := isingExpect_mono_coupling_field (internalEdgesSub Λ) (JΛ β r Λ) (JΛ β r Λ)
            (fun w => |boundaryField β r Λ τ w|) (plusField β r Λ)
            (fun e _ => JΛ_nonneg hβ.le hr _ e) (fun _ _ => le_rfl)
            (fun _ => abs_nonneg _) (abs_boundaryField_le_plusField hβ.le hr Λ τ) {⟨x.1, hΛ₀ x.2⟩}
          have hsp : spinProd ({⟨x.1, hΛ₀ x.2⟩} : Finset Λ) = fun σ => isingSpin (σ ⟨x.1, hΛ₀ x.2⟩) := by
            ext σ; simp [spinProd]
          rw [hsp] at hcomp hmono
          rw [hm_eq] at hmono
          exact neg_le_of_abs_le (le_trans hcomp hmono)
        rw [hm_eq]; linarith
      have hbf_flip : -boundaryField β r Λ (signField v ω) =
          boundaryField β r Λ (flipSign (signField v ω)) := by
        ext x; simp [boundaryField, flipSign, isingSpin_not, ← Finset.sum_neg_distrib]
      rw [hg1_eq, hg2_eq, hbf_flip]
      have h1 := hbound_tau (flipSign (signField v ω))
      have h2 := hbound_tau (signField v ω)
      calc |isingExpect (internalEdgesSub Λ) (JΛ β r Λ) (boundaryField β r Λ (flipSign (signField v ω))) f_ω -
              isingExpect (internalEdgesSub Λ) (JΛ β r Λ) (boundaryField β r Λ (signField v ω)) f_ω|
          ≤ |Iplus - isingExpect (internalEdgesSub Λ) (JΛ β r Λ)
              (boundaryField β r Λ (flipSign (signField v ω))) f_ω| +
            |Iplus - isingExpect (internalEdgesSub Λ) (JΛ β r Λ)
              (boundaryField β r Λ (signField v ω)) f_ω| := by
            rw [abs_sub_comm Iplus]
            exact abs_sub_le _ Iplus _
        _ ≤ 4 * ∑ x ∈ Λ₀, plusMagBox β r L x := by linarith
    -- Integrate the pointwise bound
    have hmeas_amp : Measurable (ampField (d := d) v) :=
      measurable_pi_iff.mpr fun x =>
        (continuous_abs.comp (continuous_spinDot.comp (continuous_const.prodMk (continuous_apply x)))).measurable
    have hint_mag : ∀ x ∈ Λ₀, Integrable (fun ω => plusMagBox β (ampField v ω) L x) η := fun x hx =>
      Integrable.of_bound
        ((continuous_plusMagBox β L x (hΛ₀ hx)).measurable.comp hmeas_amp).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω => by
          dsimp only [Function.comp_def, plusMagBox]; rw [Real.norm_eq_abs, abs_of_nonneg (spinProdPlusBox_nonneg hβ.le (r := ampField v ω) (fun _ => abs_nonneg _)
            (Finset.singleton_subset_iff.mpr (hΛ₀ hx)))]
          exact spinProdPlusBox_le_one _ _ _ _)
    have hg_int : ∀ (G : Config d n → ℝ), Measurable G → (∀ ω, |G ω| ≤ 1) →
        Integrable (fun ω => ∫ σ, G (setSignOn Λ v (fun x : Λ => σ x.1) ω)
          ∂(signGibbsKernel β (ampField v ω) Λ (signField v ω))) η := by
      intro G hG_meas hG_bd
      have hEq : (fun ω => ∫ σ, G (setSignOn Λ v (fun x : Λ => σ x.1) ω)
          ∂(signGibbsKernel β (ampField v ω) Λ (signField v ω))) =
          fun ω => isingExpect (internalEdgesSub Λ) (JΛ β (ampField v ω) Λ)
            (boundaryField β (ampField v ω) Λ (signField v ω)) (fun σ => G (setSignOn Λ v σ ω)) := by
        ext ω; rw [integral_signGibbsKernel_eq_isingExpect]
        congr 1; ext σ; congr 1; ext x; by_cases hx : x ∈ Λ <;> simp [setSignOn, glueSign, hx]
      rw [hEq]
      have hmeas_sgn : ∀ x : Site d, Measurable (fun ω : Config d n => isingSpin (signField v ω x)) := by
        intro x
        have h1 : (fun ω : Config d n => isingSpin (signField v ω x)) =
            fun ω => if 0 ≤ spinDot v (ω x) then (1 : ℝ) else -1 := by
          ext ω; simp [signField, spinSign, isingSpin]
        rw [h1]
        exact Measurable.ite
          (measurableSet_Ici.preimage
            (continuous_spinDot.comp (continuous_const.prodMk (continuous_apply x))).measurable)
          measurable_const measurable_const
      have hmeas_H : ∀ σ : Λ → Bool, Measurable (fun ω : Config d n =>
          isingEnergy (internalEdgesSub Λ) (JΛ β (ampField v ω) Λ)
            (boundaryField β (ampField v ω) Λ (signField v ω)) σ) := by
        intro σ; unfold isingEnergy
        refine Measurable.add (Finset.measurable_sum _ fun e _ => Measurable.mul ?_ measurable_const)
          (Finset.measurable_sum _ fun x _ => Measurable.mul ?_ measurable_const)
        · induction e using Sym2.ind with
          | _ a b =>
            simp only [JΛ, Sym2.map_mk, embeddedCoupling, Sym2.lift_mk]
            exact (measurable_const.mul ((measurable_pi_apply a.1).comp hmeas_amp)).mul
              ((measurable_pi_apply b.1).comp hmeas_amp)
        · unfold boundaryField
          exact Finset.measurable_sum _ fun y _ =>
            ((measurable_const.mul ((measurable_pi_apply x.1).comp hmeas_amp)).mul
              ((measurable_pi_apply y).comp hmeas_amp)).mul (hmeas_sgn y)
      have hmeas_exp : Measurable (fun ω => isingExpect (internalEdgesSub Λ) (JΛ β (ampField v ω) Λ)
          (boundaryField β (ampField v ω) Λ (signField v ω)) (fun σ => G (setSignOn Λ v σ ω))) := by
        unfold isingExpect isingZ isingWeight
        exact Measurable.div
          (Finset.measurable_sum _ fun σ _ =>
            (Real.continuous_exp.measurable.comp (hmeas_H σ)).mul
              (hG_meas.comp (measurable_setSignOn Λ v σ)))
          (Finset.measurable_sum _ fun σ _ => Real.continuous_exp.measurable.comp (hmeas_H σ))
      exact Integrable.of_bound hmeas_exp.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs]; exact abs_isingExpect_le _ _ _ _ 1 (fun _ => hG_bd _))
    have hg1_int : Integrable g1 η := hg_int F' hF'_meas hF'_bd
    have hg2_int : Integrable g2 η := hg_int F hF_meas hF_bd
    calc |(∫ ω, g1 ω ∂η) - (∫ ω, g2 ω ∂η)|
        = |∫ ω, (g1 ω - g2 ω) ∂η| := by rw [integral_sub hg1_int hg2_int]
      _ ≤ ∫ ω, |g1 ω - g2 ω| ∂η := abs_integral_le_integral_abs
      _ ≤ ∫ ω, 4 * ∑ x ∈ Λ₀, plusMagBox β (ampField v ω) L x ∂η :=
          integral_mono (hg1_int.sub hg2_int).abs
            (Integrable.const_mul (integrable_finset_sum Λ₀ hint_mag) 4) hpoint
      _ = 4 * ∑ x ∈ Λ₀, ∫ ω, plusMagBox β (ampField v ω) L x ∂η := by
          rw [integral_const_mul, integral_finset_sum Λ₀ hint_mag]
  -- Pass `L → ∞` via Dominated Convergence
  have hmeas_amp : Measurable (ampField (d := d) v) :=
    measurable_pi_iff.mpr fun x =>
      (continuous_abs.comp (continuous_spinDot.comp (continuous_const.prodMk (continuous_apply x)))).measurable
  have hlim_rhs : Tendsto (fun L : ℕ =>
      4 * ∑ x ∈ Λ₀, ∫ ω, plusMagBox β (ampField v ω) (L + minBoxRadius Λ₀) x ∂η) atTop (nhds 0) := by
    suffices h1 : ∀ x ∈ Λ₀, Tendsto (fun L : ℕ =>
        ∫ ω, plusMagBox β (ampField v ω) (L + minBoxRadius Λ₀) x ∂η) atTop (nhds 0) by
      simpa using (tendsto_finset_sum Λ₀ h1).const_mul (4 : ℝ)
    intro x hx
    have hpt : ∀ᵐ ω ∂η, Tendsto (fun L : ℕ => plusMagBox β (ampField v ω) (L + minBoxRadius Λ₀) x)
        atTop (nhds 0) := by
      filter_upwards [huniq] with ω hω
      have h0 := (hasUniqueSignGibbs_iff_plusMag_eq_zero β hβ (ampField v ω) (fun _ => abs_nonneg _)).mp hω x
      rw [← h0]
      exact (tendsto_spinProdPlusBox hβ.le (fun _ => abs_nonneg _) {x}).comp
        (tendsto_add_atTop_nat (minBoxRadius Λ₀))
    have hdom := tendsto_integral_of_dominated_convergence (fun _ : Config d n => (1 : ℝ))
      (fun L => ((continuous_plusMagBox β (L + minBoxRadius Λ₀) x
        ((subset_box_minBoxRadius Λ₀).trans (box_mono (Nat.le_add_left _ _)) hx)).measurable.comp
          hmeas_amp).aestronglyMeasurable)
      (integrable_const 1)
      (fun L => Filter.Eventually.of_forall fun ω => by
        dsimp only [Function.comp_def, plusMagBox]; rw [Real.norm_eq_abs, abs_of_nonneg (spinProdPlusBox_nonneg hβ.le (r := ampField v ω) (fun _ => abs_nonneg _)
          (Finset.singleton_subset_iff.mpr ((subset_box_minBoxRadius Λ₀).trans
            (box_mono (Nat.le_add_left _ _)) hx)))]
        exact spinProdPlusBox_le_one _ _ _ _)
      hpt
    simpa using hdom
  have hle0 : |∫ ω, F' ω ∂η - ∫ ω, F ω ∂η| ≤ 0 :=
    ge_of_tendsto' hlim_rhs fun L =>
      hdiff_le (L + minBoxRadius Λ₀) ((subset_box_minBoxRadius Λ₀).trans (box_mono (Nat.le_add_left _ _)))
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)

/-! ### Section 8: Spin Law Reconstruction (`spin_law_eq_of_absCoord_eq_and_unique_signs`) -/

private def basisSpin {n : ℕ} (a : Fin n) : Spin n :=
  unitBasisSpin a 1 (by norm_num)

private lemma spinDot_basisSpin {n : ℕ} (a : Fin n) (s : Spin n) :
    spinDot (basisSpin a) s = (s : Vec n) a := by
  unfold spinDot basisSpin unitBasisSpin
  rw [PiLp.inner_apply, Finset.sum_eq_single a]
  · simp [PiLp.toLp_apply, Pi.single_eq_same]
  · intro j _ hj
    simp only [PiLp.toLp_apply, RCLike.inner_apply, conj_trivial]
    rw [Pi.single_eq_of_ne hj, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma ampField_basisSpin {d n : ℕ} (a : Fin n) (ω : Config d n) :
    ampField (basisSpin a) ω = fun x => |((ω x : Spin n) : Vec n) a| := by
  ext x; simp [ampField, spinDot_basisSpin]

private lemma setSign_basisSpin_apply {n : ℕ} (a : Fin n) (b : Bool) (s : Spin n) (c : Fin n) :
    (setSign (basisSpin a) b s : Vec n) c =
      if c = a then isingSpin b * |(s : Vec n) a| else (s : Vec n) c := by
  have href : ∀ (s' : Spin n) (c : Fin n),
      (rotateSpin (reflectAcross (basisSpin a)) s' : Vec n) c =
        if c = a then -((s' : Vec n) a) else (s' : Vec n) c := by
    intro s' c
    change ((s' : Vec n) - (2 * inner ℝ (basisSpin a : Vec n) (s' : Vec n)) • (basisSpin a : Vec n)) c = _
    have hdot : inner ℝ (basisSpin a : Vec n) (s' : Vec n) = (s' : Vec n) a := spinDot_basisSpin a s'
    rw [hdot, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    by_cases hca : c = a
    · subst hca; simp [basisSpin, unitBasisSpin, PiLp.toLp_apply, Pi.single_eq_same]; ring
    · simp [basisSpin, unitBasisSpin, PiLp.toLp_apply, Pi.single_eq_of_ne hca, hca]
  have hpos : ∀ c : Fin n, (posSpin (basisSpin a) s : Vec n) c =
      if c = a then |(s : Vec n) a| else (s : Vec n) c := by
    intro c
    unfold posSpin
    rw [spinDot_basisSpin]
    by_cases h0 : 0 ≤ (s : Vec n) a <;> by_cases hca : c = a
    · subst hca; simp only [if_pos h0, ↓reduceIte]; exact (abs_of_nonneg h0).symm
    · simp only [if_pos h0, if_neg hca]
    · subst hca; simp only [if_neg h0, ↓reduceIte]; rw [href s c, if_pos rfl, abs_of_neg (lt_of_not_ge h0)]
    · simp only [if_neg h0, if_neg hca]; rw [href s c, if_neg hca]
  unfold setSign
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, href, hpos, isingSpin]
    by_cases hca : c = a <;> simp [hca]
  · simp only [↓reduceIte, hpos, isingSpin, one_mul]

private lemma absCoordField_setSignOn_basisSpin {d n : ℕ} (Λ : Finset (Site d))
    (a : Fin n) (σ : Λ → Bool) (ω : Config d n) :
    absCoordField (setSignOn Λ (basisSpin a) σ ω) = absCoordField ω := by
  ext x c
  unfold absCoordField
  by_cases hx : x ∈ Λ
  · simp only [setSignOn, dif_pos hx, setSign_basisSpin_apply]
    by_cases hca : c = a
    · subst hca; simp only [↓reduceIte, abs_mul]
      cases σ ⟨x, hx⟩ <;> simp [isingSpin]
    · simp [hca]
  · simp [setSignOn, hx]

private def applyFirstSigns {d n : ℕ} (Λ : Finset (Site d)) :
    ∀ {k : ℕ} (_ : k ≤ n), (Fin k → Λ → Bool) → Config d n → Config d n
  | 0, _, _, ω => ω
  | k + 1, hk, σs, ω =>
      setSignOn Λ (basisSpin ⟨k, hk⟩) (σs ⟨k, Nat.lt_succ_self k⟩)
        (applyFirstSigns Λ (Nat.le_of_succ_le hk) (fun i => σs i.castSucc) ω)

private lemma measurable_applyFirstSigns {d n : ℕ} (Λ : Finset (Site d)) :
    ∀ {k : ℕ} (hk : k ≤ n) (σs : Fin k → Λ → Bool),
      Measurable (applyFirstSigns Λ hk σs)
  | 0, _, _ => measurable_id
  | k + 1, hk, σs =>
      (measurable_setSignOn Λ (basisSpin ⟨k, hk⟩) (σs ⟨k, Nat.lt_succ_self k⟩)).comp
        (measurable_applyFirstSigns Λ (Nat.le_of_succ_le hk) (fun i => σs i.castSucc))

private lemma applyFirstSigns_coord {d n : ℕ} (Λ : Finset (Site d)) :
    ∀ {k : ℕ} (hk : k ≤ n) (σs : Fin k → Λ → Bool) (ω : Config d n)
      (x : Site d) (hx : x ∈ Λ) (c : Fin n),
      ((applyFirstSigns Λ hk σs ω x : Spin n) : Vec n) c =
        if hc : c.1 < k then isingSpin (σs ⟨c.1, hc⟩ ⟨x, hx⟩) * |((ω x : Spin n) : Vec n) c|
        else ((ω x : Spin n) : Vec n) c
  | 0, _, _, _, _, _, _ => by simp [applyFirstSigns]
  | k + 1, hk, σs, ω, x, hx, c => by
    simp only [applyFirstSigns, setSignOn, dif_pos hx, setSign_basisSpin_apply]
    have ih := applyFirstSigns_coord Λ (Nat.le_of_succ_le hk) (fun i => σs i.castSucc) ω x hx c
    by_cases hca : c = ⟨k, hk⟩
    · subst hca
      have hnot : ¬ (k < k) := lt_irrefl k
      have hlt : k < k + 1 := Nat.lt_succ_self k
      simp only [↓reduceIte, dif_pos hlt]
      rw [ih, dif_neg hnot]
    · have hne : c.1 ≠ k := fun h => hca (Fin.ext h)
      simp only [if_neg hca, ih]
      by_cases hck : c.1 < k
      · have hck1 : c.1 < k + 1 := Nat.lt_succ_of_lt hck
        simp [hck, hck1]
      · have hck1 : ¬ (c.1 < k + 1) := by omega
        simp [hck, hck1]

private lemma applyFirstSigns_setSignOn_comm {d n : ℕ} (Λ : Finset (Site d))
    {k : ℕ} (hk : k < n) (σs : Fin k → Λ → Bool) (σ : Λ → Bool) (ω : Config d n) :
    applyFirstSigns Λ (Nat.le_of_lt hk) σs (setSignOn Λ (basisSpin ⟨k, hk⟩) σ ω) =
      applyFirstSigns Λ hk (Fin.snoc σs σ) ω := by
  funext x
  by_cases hx : x ∈ Λ
  · apply Subtype.ext; ext c
    rw [applyFirstSigns_coord Λ (Nat.le_of_lt hk) σs _ x hx c,
      applyFirstSigns_coord Λ hk (Fin.snoc σs σ) ω x hx c]
    simp only [setSignOn, dif_pos hx, setSign_basisSpin_apply]
    by_cases hck : c.1 < k
    · have hck1 : c.1 < k + 1 := Nat.lt_succ_of_lt hck
      have hne : c ≠ ⟨k, hk⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      simp only [dif_pos hck, dif_pos hck1, if_neg hne]
      have hsnoc : Fin.snoc (α := fun _ => Λ → Bool) σs σ ⟨c.1, hck1⟩ = σs ⟨c.1, hck⟩ := by
        simpa using Fin.snoc_castSucc (α := fun _ => Λ → Bool) σ σs ⟨c.1, hck⟩
      rw [hsnoc]
    · by_cases hce : c.1 = k
      · have hca : c = ⟨k, hk⟩ := Fin.ext hce
        subst hca
        simp only [dif_neg hck, dif_pos (Nat.lt_succ_self k), ↓reduceIte]
        have hsnoc : Fin.snoc (α := fun _ => Λ → Bool) σs σ ⟨k, Nat.lt_succ_self k⟩ = σ :=
          Fin.snoc_last (α := fun _ => Λ → Bool) σ σs
        rw [hsnoc]
      · have hck1 : ¬ (c.1 < k + 1) := by omega
        have hne : c ≠ ⟨k, hk⟩ := fun h => hce (congrArg Fin.val h)
        simp [hck, hck1, hne]
  · have hout : ∀ {m : ℕ} (hm : m ≤ n) (τs : Fin m → Λ → Bool) (η : Config d n),
        applyFirstSigns Λ hm τs η x = η x := by
      intro m
      induction m with
      | zero => intro _ _ _; rfl
      | succ m ihm =>
        intro hm τs η
        simp only [applyFirstSigns, setSignOn, dif_neg hx]
        exact ihm (Nat.le_of_succ_le hm) _ η
    rw [hout, hout]
    simp [setSignOn, hx]

set_option maxHeartbeats 800000 in
/-- **Section 5 — Reconstructing the full spin law from joint absolute coordinates**:
If two zero-field Gibbs states `η₁, η₂` at `β > 0` have identical joint absolute coordinate
laws `η₁.map absCoordField = η₂.map absCoordField`, and for every coordinate basis vector `e_a`
both states satisfy `HasUniqueSignGibbs β (ampField e_a ω)` almost surely, then `η₁ = η₂`. -/
theorem spin_law_eq_of_absCoord_eq_and_unique_signs
    (d n : ℕ) [NeZero n] (β : ℝ) (hβ : 0 < β)
    (η₁ η₂ : Measure (Config d n))
    (hG₁ : IsZeroFieldGibbsState β η₁) (hG₂ : IsZeroFieldGibbsState β η₂)
    (habs : η₁.map absCoordField = η₂.map absCoordField)
    (huniq₁ : ∀ a : Fin n,
      ∀ᵐ ω ∂η₁, HasUniqueSignGibbs β (fun x => |((ω x : Spin n) : Vec n) a|))
    (huniq₂ : ∀ a : Fin n,
      ∀ᵐ ω ∂η₂, HasUniqueSignGibbs β (fun x => |((ω x : Spin n) : Vec n) a|)) :
    η₁ = η₂ := by
  haveI : IsProbabilityMeasure η₁ := hG₁.1
  haveI : IsProbabilityMeasure η₂ := hG₂.1
  refine measure_ext_config fun Λ₀ U hU => ?_
  let A : Set (Config d n) := (fun ω (x : Λ₀) => ω x.1) ⁻¹' U
  have hA_meas : MeasurableSet A :=
    hU.preimage (measurable_pi_iff.mpr fun x => measurable_pi_apply x.1)
  let F : Config d n → ℝ := A.indicator (fun _ => 1)
  have hF_meas : Measurable F := measurable_const.indicator hA_meas
  have hF_bd : ∀ ω, |F ω| ≤ 1 := fun ω => by dsimp only [F]; rw [Set.indicator_apply]; split_ifs <;> norm_num
  suffices hEq_int : ∫ ω, F ω ∂η₁ = ∫ ω, F ω ∂η₂ by
    have h1 : (η₁ A).toReal = ∫ ω, F ω ∂η₁ := by
      rw [integral_indicator_const _ hA_meas, smul_eq_mul, mul_one, Measure.real]
    have h2 : (η₂ A).toReal = ∫ ω, F ω ∂η₂ := by
      rw [integral_indicator_const _ hA_meas, smul_eq_mul, mul_one, Measure.real]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (h1.trans (hEq_int.trans h2.symm))
  have hmeas_abs : Measurable (absCoordField (d := d) (n := n)) :=
    measurable_pi_iff.mpr fun x => measurable_pi_iff.mpr fun a =>
      continuous_abs.measurable.comp
        (((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) a).comp
          (continuous_subtype_val.comp (continuous_apply x))).measurable)
  -- For any box `L` containing `Λ₀`, compare `∫ F dη₁` and `∫ F dη₂` via `Φ_L ∘ absCoordField`
  have hdiff_le : ∀ L : ℕ, Λ₀ ⊆ box (d := d) L →
      |∫ ω, F ω ∂η₁ - ∫ ω, F ω ∂η₂| ≤
        2 * ∑ a : Fin n, ∑ x ∈ Λ₀,
          ((∫ ω, plusMagBox β (ampField (basisSpin a) ω) L x ∂η₁) +
           (∫ ω, plusMagBox β (ampField (basisSpin a) ω) L x ∂η₂)) := by
    intro L hΛ₀
    let Λ := box (d := d) L
    let wPlus : (Site d → ℝ) → (Λ → Bool) → ℝ := fun r σ =>
      isingWeight (internalEdgesSub Λ) (JΛ β r Λ) (plusField β r Λ) σ /
        isingZ (internalEdgesSub Λ) (JΛ β r Λ) (plusField β r Λ)
    have hwPlus_nn : ∀ r σ, 0 ≤ wPlus r σ := fun r σ =>
      div_nonneg (isingWeight_pos _ _ _ _).le (isingZ_pos _ _ _).le
    have hwPlus_sum : ∀ r, ∑ σ : Λ → Bool, wPlus r σ = 1 := fun r => by
      simp only [wPlus, ← Finset.sum_div]; exact div_self (isingZ_pos _ _ _).ne'
    have hwPlus_cont : ∀ σ : Λ → Bool, Continuous (fun r : Site d → ℝ => wPlus r σ) := by
      intro σ
      unfold wPlus isingZ isingWeight
      have hcont_H : ∀ τ : Λ → Bool, Continuous (fun r : Site d → ℝ =>
          isingEnergy (internalEdgesSub Λ) (JΛ β r Λ) (plusField β r Λ) τ) := by
        intro τ; unfold isingEnergy
        refine Continuous.add (continuous_finset_sum _ fun e _ => Continuous.mul ?_ continuous_const)
          (continuous_finset_sum _ fun x _ => Continuous.mul ?_ continuous_const)
        · induction e using Sym2.ind with
          | _ a b =>
            simp only [JΛ, Sym2.map_mk, embeddedCoupling, Sym2.lift_mk]
            exact (continuous_const.mul (continuous_apply a.1)).mul (continuous_apply b.1)
        · unfold plusField
          exact continuous_finset_sum _ fun y _ =>
            (continuous_const.mul (continuous_apply x.1)).mul (continuous_apply y)
      exact (Real.continuous_exp.comp (hcont_H σ)).div
        (continuous_finset_sum _ fun τ _ => Real.continuous_exp.comp (hcont_H τ))
        (fun r => (isingZ_pos _ _ _).ne')
    let Fk : ∀ (k : ℕ) (_ : k ≤ n), Config d n → ℝ := fun k hk ω =>
      ∑ σs : Fin k → Λ → Bool,
        (∏ i : Fin k, wPlus (ampField (basisSpin ⟨i.1, lt_of_lt_of_le i.2 hk⟩) ω) (σs i)) *
        F (applyFirstSigns Λ hk σs ω)
    have hFk_bd : ∀ k (hk : k ≤ n) ω, |Fk k hk ω| ≤ 1 := by
      intro k hk ω
      dsimp only [Fk]
      calc |∑ σs : Fin k → Λ → Bool,
              (∏ i : Fin k, wPlus (ampField (basisSpin ⟨i.1, lt_of_lt_of_le i.2 hk⟩) ω) (σs i)) *
              F (applyFirstSigns Λ hk σs ω)|
          ≤ ∑ σs : Fin k → Λ → Bool,
              |(∏ i : Fin k, wPlus (ampField (basisSpin ⟨i.1, lt_of_lt_of_le i.2 hk⟩) ω) (σs i)) *
              F (applyFirstSigns Λ hk σs ω)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ σs : Fin k → Λ → Bool,
              ∏ i : Fin k, wPlus (ampField (basisSpin ⟨i.1, lt_of_lt_of_le i.2 hk⟩) ω) (σs i) := by
            refine Finset.sum_le_sum fun σs _ => ?_
            have hnn : 0 ≤ ∏ i : Fin k, wPlus (ampField (basisSpin ⟨i.1, lt_of_lt_of_le i.2 hk⟩) ω) (σs i) :=
              Finset.prod_nonneg fun i _ => hwPlus_nn _ _
            rw [abs_mul, abs_of_nonneg hnn]
            exact mul_le_of_le_one_right hnn (hF_bd _)
        _ = ∏ i : Fin k, ∑ σ : Λ → Bool,
              wPlus (ampField (basisSpin ⟨i.1, lt_of_lt_of_le i.2 hk⟩) ω) σ :=
            (Fintype.prod_sum _).symm
        _ = 1 := Finset.prod_eq_one fun i _ => hwPlus_sum _
    have hFk_meas : ∀ k (hk : k ≤ n), Measurable (Fk k hk) := by
      intro k hk
      refine Finset.measurable_sum _ fun σs _ => Measurable.mul ?_ ?_
      · refine Finset.measurable_prod _ fun i _ => (hwPlus_cont (σs i)).measurable.comp ?_
        exact measurable_pi_iff.mpr fun x =>
          (continuous_abs.comp (continuous_spinDot.comp
            (continuous_const.prodMk (continuous_apply x)))).measurable
      · exact hF_meas.comp (measurable_applyFirstSigns Λ hk σs)
    -- Step bound for any zero-field Gibbs state `η`
    have hstep_gibbs : ∀ (η : Measure (Config d n)) (hG : IsZeroFieldGibbsState β η)
        (k : ℕ) (hk : k < n),
        haveI : IsProbabilityMeasure η := hG.1
        |∫ ω, Fk k (Nat.le_of_lt hk) ω ∂η - ∫ ω, Fk (k + 1) hk ω ∂η| ≤
          2 * ∑ x ∈ Λ₀, ∫ ω, plusMagBox β (ampField (basisSpin ⟨k, hk⟩) ω) L x ∂η := by
      intro η hG k hk
      haveI : IsProbabilityMeasure η := hG.1
      let a : Fin n := ⟨k, hk⟩
      let v := basisSpin a
      rw [zeroFieldGibbs_sign_average β η hG v Λ (Fk k (Nat.le_of_lt hk))
        (hFk_meas k (Nat.le_of_lt hk)) 1 (hFk_bd k (Nat.le_of_lt hk))]
      have hFk_next : ∀ ω : Config d n,
          Fk (k + 1) hk ω =
            isingExpect (internalEdgesSub Λ) (JΛ β (ampField v ω) Λ) (plusField β (ampField v ω) Λ)
              (fun σ => Fk k (Nat.le_of_lt hk) (setSignOn Λ v σ ω)) := by
        intro ω
        dsimp only [Fk]
        let split : (Fin (k + 1) → Λ → Bool) ≃ (Fin k → Λ → Bool) × (Λ → Bool) :=
          { toFun := fun σs => (fun i => σs i.castSucc, σs (Fin.last k))
            invFun := fun p => Fin.snoc p.1 p.2
            left_inv := fun σs => by
              funext i; refine Fin.lastCases ?_ (fun j => ?_) i
              · exact Fin.snoc_last _ _
              · exact Fin.snoc_castSucc _ _ j
            right_inv := fun ⟨σs, σ⟩ => Prod.ext
              (funext fun j => Fin.snoc_castSucc (α := fun _ => Λ → Bool) σ σs j)
              (Fin.snoc_last (α := fun _ => Λ → Bool) σ σs) }
        rw [← Equiv.sum_comp split.symm, Fintype.sum_prod_type_right]
        unfold isingExpect
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [mul_div_right_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σs _ => ?_
        have hamp_inv : ∀ i : Fin k,
            ampField (basisSpin ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt hk)⟩) (setSignOn Λ v σ ω) =
            ampField (basisSpin ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt hk)⟩) ω := fun i => by
          ext x
          have h1 := congrFun (congrFun (absCoordField_setSignOn_basisSpin Λ a σ ω) x)
            ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt hk)⟩
          simpa [ampField_basisSpin, absCoordField] using h1
        simp_rw [hamp_inv]
        have hcomm : applyFirstSigns Λ (Nat.le_of_lt hk) σs (setSignOn Λ v σ ω) =
            applyFirstSigns Λ hk (Fin.snoc σs σ) ω :=
          applyFirstSigns_setSignOn_comm Λ hk σs σ ω
        rw [hcomm]
        have hprod_snoc :
            (∏ i : Fin (k + 1), wPlus (ampField (basisSpin ⟨i.1, lt_of_lt_of_le i.2 hk⟩) ω)
              (Fin.snoc (α := fun _ => Λ → Bool) σs σ i)) =
            wPlus (ampField v ω) σ *
              ∏ i : Fin k, wPlus (ampField (basisSpin ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt hk)⟩) ω)
                (σs i) := by
          rw [Fin.prod_univ_castSucc, mul_comm]
          congr 1
          · change wPlus (ampField (basisSpin ⟨k, hk⟩) ω) (Fin.snoc (α := fun _ => Λ → Bool) σs σ (Fin.last k)) = _
            rw [Fin.snoc_last (α := fun _ => Λ → Bool)]
          · refine Finset.prod_congr rfl fun i _ => by
              rw [Fin.snoc_castSucc (α := fun _ => Λ → Bool)]; rfl
        rw [show split.symm (σs, σ) = Fin.snoc σs σ from rfl, hprod_snoc]
        dsimp only [wPlus]; ring
      have hpoint : ∀ ω : Config d n,
          |(∫ σ, Fk k (Nat.le_of_lt hk) (setSignOn Λ v (fun x : Λ => σ x.1) ω)
              ∂(signGibbsKernel β (ampField v ω) Λ (signField v ω))) - Fk (k + 1) hk ω| ≤
            2 * ∑ x ∈ Λ₀, plusMagBox β (ampField v ω) L x := by
        intro ω
        rw [integral_signGibbsKernel_eq_isingExpect, hFk_next ω, abs_sub_comm]
        have hglue : (fun σ => Fk k (Nat.le_of_lt hk)
            (setSignOn Λ v (fun x : Λ => glueSign Λ σ (signField v ω) x.1) ω)) =
            fun σ => Fk k (Nat.le_of_lt hk) (setSignOn Λ v σ ω) := by
          funext σ; apply congrArg (Fk k (Nat.le_of_lt hk))
          funext x; by_cases hx : x ∈ Λ <;> simp [setSignOn, glueSign, hx]
        rw [hglue]
        let r := ampField v ω
        have hr : ∀ x, 0 ≤ r x := fun _ => abs_nonneg _
        have hdep : ∀ σ₁ σ₂ : Λ → Bool,
            (∀ x ∈ Λ₀.attach.image (fun z => (⟨z.1, hΛ₀ z.2⟩ : Λ)), σ₁ x = σ₂ x) →
            Fk k (Nat.le_of_lt hk) (setSignOn Λ v σ₁ ω) = Fk k (Nat.le_of_lt hk) (setSignOn Λ v σ₂ ω) := by
          intro σ₁ σ₂ heq
          dsimp only [Fk]
          refine Finset.sum_congr rfl fun σs _ => ?_
          have hamp_eq : ∀ i : Fin k,
              ampField (basisSpin ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt hk)⟩) (setSignOn Λ v σ₁ ω) =
              ampField (basisSpin ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt hk)⟩) (setSignOn Λ v σ₂ ω) := fun i => by
            ext x
            have h1 := congrFun (congrFun (absCoordField_setSignOn_basisSpin Λ a σ₁ ω) x)
              ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt hk)⟩
            have h2 := congrFun (congrFun (absCoordField_setSignOn_basisSpin Λ a σ₂ ω) x)
              ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt hk)⟩
            simpa [ampField_basisSpin, absCoordField] using h1.trans h2.symm
          have hF_eq : F (applyFirstSigns Λ (Nat.le_of_lt hk) σs (setSignOn Λ v σ₁ ω)) =
              F (applyFirstSigns Λ (Nat.le_of_lt hk) σs (setSignOn Λ v σ₂ ω)) := by
            have hEq' : (fun x : Λ₀ => applyFirstSigns Λ (Nat.le_of_lt hk) σs (setSignOn Λ v σ₁ ω) x.1) =
                (fun x : Λ₀ => applyFirstSigns Λ (Nat.le_of_lt hk) σs (setSignOn Λ v σ₂ ω) x.1) := by
              funext x; apply Subtype.ext; ext c
              have hxΛ : x.1 ∈ Λ := hΛ₀ x.2
              rw [applyFirstSigns_coord Λ (Nat.le_of_lt hk) σs _ x.1 hxΛ c,
                applyFirstSigns_coord Λ (Nat.le_of_lt hk) σs _ x.1 hxΛ c]
              have hσeq : σ₁ ⟨x.1, hxΛ⟩ = σ₂ ⟨x.1, hxΛ⟩ :=
                heq ⟨x.1, hxΛ⟩ (Finset.mem_image.mpr ⟨x, Finset.mem_attach _ _, rfl⟩)
              simp [setSignOn, hxΛ, hσeq]
            simp only [F, A, Set.indicator_apply, Set.mem_preimage, hEq']
          simp_rw [hamp_eq, hF_eq]
        have hstep := isingExpect_sub_abs_le_of_le_field (internalEdgesSub Λ) (JΛ β r Λ)
          (boundaryField β r Λ (signField v ω)) (plusField β r Λ)
          (fun e _ => JΛ_nonneg hβ.le hr _ e)
          (boundaryField_le_plusField hβ.le hr Λ (signField v ω))
          (Λ₀.attach.image fun z => ⟨z.1, hΛ₀ z.2⟩)
          (fun σ => Fk k (Nat.le_of_lt hk) (setSignOn Λ v σ ω)) 1 zero_le_one
          (fun σ => hFk_bd k (Nat.le_of_lt hk) _) hdep
        refine le_trans hstep ?_
        rw [one_mul, Finset.mul_sum,
          Finset.sum_image (g := fun z : ↥Λ₀ => (⟨z.1, hΛ₀ z.2⟩ : Λ))
            (fun _ _ _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h)),
          ← Finset.sum_attach Λ₀]
        refine Finset.sum_le_sum fun x _ => ?_
        have hxS : ({x.1} : Finset (Site d)) ⊆ box (d := d) L := Finset.singleton_subset_iff.mpr (hΛ₀ x.2)
        have hm_eq : isingExpect (internalEdgesSub Λ) (JΛ β r Λ) (plusField β r Λ)
            (fun σ => isingSpin (σ ⟨x.1, hΛ₀ x.2⟩)) = plusMagBox β r L x.1 := by
          unfold plusMagBox; rw [spinProdPlusBox_eq_isingExpect β r hxS]
          congr 1; ext σ; unfold spinProd
          have himg : ({x.1} : Finset (Site d)).attach.image (fun z => (⟨z.1, hxS z.2⟩ : box (d := d) L)) =
              {⟨x.1, hΛ₀ x.2⟩} := by
            ext z; simp only [Finset.mem_image, Finset.mem_attach, true_and, Finset.mem_singleton, Subtype.exists, Subtype.ext_iff]
            exact ⟨fun ⟨a, ha, hEq⟩ => ha ▸ hEq.symm, fun h => ⟨x.1, rfl, h.symm⟩⟩
          rw [himg, Finset.prod_singleton]
        have hlow : -plusMagBox β r L x.1 ≤
            isingExpect (internalEdgesSub Λ) (JΛ β r Λ) (boundaryField β r Λ (signField v ω))
              (fun σ => isingSpin (σ ⟨x.1, hΛ₀ x.2⟩)) := by
          have hcomp := ising_doubled_sign_comparison (internalEdgesSub Λ) (JΛ β r Λ)
            (boundaryField β r Λ (signField v ω)) (fun e _ => JΛ_nonneg hβ.le hr _ e) {⟨x.1, hΛ₀ x.2⟩}
          have hmono := isingExpect_mono_coupling_field (internalEdgesSub Λ) (JΛ β r Λ) (JΛ β r Λ)
            (fun w => |boundaryField β r Λ (signField v ω) w|) (plusField β r Λ)
            (fun e _ => JΛ_nonneg hβ.le hr _ e) (fun _ _ => le_rfl)
            (fun _ => abs_nonneg _) (abs_boundaryField_le_plusField hβ.le hr Λ (signField v ω))
            {⟨x.1, hΛ₀ x.2⟩}
          have hsp : spinProd ({⟨x.1, hΛ₀ x.2⟩} : Finset Λ) = fun σ => isingSpin (σ ⟨x.1, hΛ₀ x.2⟩) := by
            ext σ; simp [spinProd]
          rw [hsp] at hcomp hmono
          rw [hm_eq] at hmono
          exact neg_le_of_abs_le (le_trans hcomp hmono)
        rw [hm_eq]; linarith
      have hmeas_amp : Measurable (ampField (d := d) v) :=
        measurable_pi_iff.mpr fun x =>
          (continuous_abs.comp (continuous_spinDot.comp (continuous_const.prodMk (continuous_apply x)))).measurable
      have hint_mag : ∀ x ∈ Λ₀, Integrable (fun ω => plusMagBox β (ampField v ω) L x) η := fun x hx =>
        Integrable.of_bound
          ((continuous_plusMagBox β L x (hΛ₀ hx)).measurable.comp hmeas_amp).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun ω => by
            dsimp only [Function.comp_def, plusMagBox]; rw [Real.norm_eq_abs, abs_of_nonneg (spinProdPlusBox_nonneg hβ.le (r := ampField v ω) (fun _ => abs_nonneg _)
              (Finset.singleton_subset_iff.mpr (hΛ₀ hx)))]
            exact spinProdPlusBox_le_one _ _ _ _)
      have hint1 : Integrable (fun ω => ∫ σ, Fk k (Nat.le_of_lt hk) (setSignOn Λ v (fun x : Λ => σ x.1) ω)
          ∂(signGibbsKernel β (ampField v ω) Λ (signField v ω))) η := by
        have hEq : (fun ω => ∫ σ, Fk k (Nat.le_of_lt hk) (setSignOn Λ v (fun x : Λ => σ x.1) ω)
            ∂(signGibbsKernel β (ampField v ω) Λ (signField v ω))) =
            fun ω => isingExpect (internalEdgesSub Λ) (JΛ β (ampField v ω) Λ)
              (boundaryField β (ampField v ω) Λ (signField v ω))
              (fun σ => Fk k (Nat.le_of_lt hk) (setSignOn Λ v σ ω)) := by
          ext ω; rw [integral_signGibbsKernel_eq_isingExpect]
          apply congrArg (isingExpect _ _ _)
          funext σ; apply congrArg (Fk k (Nat.le_of_lt hk))
          funext x; by_cases hx : x ∈ Λ <;> simp [setSignOn, glueSign, hx]
        rw [hEq]
        have hmeas_sgn : ∀ x : Site d, Measurable (fun ω : Config d n => isingSpin (signField v ω x)) := by
          intro x
          have h1 : (fun ω : Config d n => isingSpin (signField v ω x)) =
              fun ω => if 0 ≤ spinDot v (ω x) then (1 : ℝ) else -1 := by
            ext ω; simp [signField, spinSign, isingSpin]
          rw [h1]
          exact Measurable.ite
            (measurableSet_Ici.preimage
              (continuous_spinDot.comp (continuous_const.prodMk (continuous_apply x))).measurable)
            measurable_const measurable_const
        have hmeas_H : ∀ σ : Λ → Bool, Measurable (fun ω : Config d n =>
            isingEnergy (internalEdgesSub Λ) (JΛ β (ampField v ω) Λ)
              (boundaryField β (ampField v ω) Λ (signField v ω)) σ) := by
          intro σ; unfold isingEnergy
          refine Measurable.add (Finset.measurable_sum _ fun e _ => Measurable.mul ?_ measurable_const)
            (Finset.measurable_sum _ fun x _ => Measurable.mul ?_ measurable_const)
          · induction e using Sym2.ind with
            | _ a b =>
              simp only [JΛ, Sym2.map_mk, embeddedCoupling, Sym2.lift_mk]
              exact (measurable_const.mul ((measurable_pi_apply a.1).comp hmeas_amp)).mul
                ((measurable_pi_apply b.1).comp hmeas_amp)
          · unfold boundaryField
            exact Finset.measurable_sum _ fun y _ =>
              ((measurable_const.mul ((measurable_pi_apply x.1).comp hmeas_amp)).mul
                ((measurable_pi_apply y).comp hmeas_amp)).mul (hmeas_sgn y)
        have hmeas_exp : Measurable (fun ω => isingExpect (internalEdgesSub Λ) (JΛ β (ampField v ω) Λ)
            (boundaryField β (ampField v ω) Λ (signField v ω))
            (fun σ => Fk k (Nat.le_of_lt hk) (setSignOn Λ v σ ω))) := by
          unfold isingExpect isingZ isingWeight
          exact Measurable.div
            (Finset.measurable_sum _ fun σ _ =>
              (Real.continuous_exp.measurable.comp (hmeas_H σ)).mul
                ((hFk_meas k (Nat.le_of_lt hk)).comp (measurable_setSignOn Λ v σ)))
            (Finset.measurable_sum _ fun σ _ => Real.continuous_exp.measurable.comp (hmeas_H σ))
        exact Integrable.of_bound hmeas_exp.aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs]; exact abs_isingExpect_le _ _ _ _ 1 (fun _ => hFk_bd k (Nat.le_of_lt hk) _))
      have hint2 : Integrable (Fk (k + 1) hk) η :=
        Integrable.of_bound (hFk_meas (k + 1) hk).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hFk_bd (k + 1) hk ω)
      calc |(∫ ω, (∫ σ, Fk k (Nat.le_of_lt hk) (setSignOn Λ v (fun x : Λ => σ x.1) ω)
              ∂(signGibbsKernel β (ampField v ω) Λ (signField v ω))) ∂η) -
              (∫ ω, Fk (k + 1) hk ω ∂η)|
          = |∫ ω, ((∫ σ, Fk k (Nat.le_of_lt hk) (setSignOn Λ v (fun x : Λ => σ x.1) ω)
              ∂(signGibbsKernel β (ampField v ω) Λ (signField v ω))) - Fk (k + 1) hk ω) ∂η| := by
            rw [integral_sub hint1 hint2]
        _ ≤ ∫ ω, |(∫ σ, Fk k (Nat.le_of_lt hk) (setSignOn Λ v (fun x : Λ => σ x.1) ω)
              ∂(signGibbsKernel β (ampField v ω) Λ (signField v ω))) - Fk (k + 1) hk ω| ∂η :=
            abs_integral_le_integral_abs
        _ ≤ ∫ ω, 2 * ∑ x ∈ Λ₀, plusMagBox β (ampField v ω) L x ∂η :=
            integral_mono (hint1.sub hint2).abs
              (Integrable.const_mul (integrable_finset_sum Λ₀ hint_mag) 2) hpoint
        _ = 2 * ∑ x ∈ Λ₀, ∫ ω, plusMagBox β (ampField v ω) L x ∂η := by
            rw [integral_const_mul, integral_finset_sum Λ₀ hint_mag]
    -- Telescope from `0` to `n`
    have htelescope : ∀ (η : Measure (Config d n)) (hG : IsZeroFieldGibbsState β η),
        |∫ ω, F ω ∂η - ∫ ω, Fk n le_rfl ω ∂η| ≤
          2 * ∑ a : Fin n, ∑ x ∈ Λ₀, ∫ ω, plusMagBox β (ampField (basisSpin a) ω) L x ∂η := by
      intro η hG
      haveI : IsProbabilityMeasure η := hG.1
      have htele : ∀ (m : ℕ) (hm : m ≤ n),
          |∫ ω, Fk 0 (Nat.zero_le n) ω ∂η - ∫ ω, Fk m hm ω ∂η| ≤
            2 * ∑ i : Fin m, ∑ x ∈ Λ₀,
              ∫ ω, plusMagBox β (ampField (basisSpin ⟨i.1, lt_of_lt_of_le i.2 hm⟩) ω) L x ∂η := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ihm =>
          intro hm
          have h1 := ihm (Nat.le_of_succ_le hm)
          have h2 := hstep_gibbs η hG m hm
          have hsum_succ :
              (∑ i : Fin (m + 1), ∑ x ∈ Λ₀,
                ∫ ω, plusMagBox β (ampField (basisSpin ⟨i.1, lt_of_lt_of_le i.2 hm⟩) ω) L x ∂η) =
              (∑ i : Fin m, ∑ x ∈ Λ₀,
                ∫ ω, plusMagBox β (ampField (basisSpin ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hm)⟩) ω) L x ∂η) +
              (∑ x ∈ Λ₀, ∫ ω, plusMagBox β (ampField (basisSpin ⟨m, hm⟩) ω) L x ∂η) := by
            rw [Fin.sum_univ_castSucc]; rfl
          rw [hsum_succ, mul_add]
          exact le_trans (abs_sub_le _ (∫ ω, Fk m (Nat.le_of_succ_le hm) ω ∂η) _) (add_le_add h1 h2)
      have h0 : Fk 0 (Nat.zero_le n) = F := by
        ext ω; simp [Fk, applyFirstSigns]
      simpa [h0] using htele n le_rfl
    -- Show `Fk n le_rfl ω = Φ_L (absCoordField ω)` for a measurable `Φ_L`!
    let dummySpin : Spin n := basisSpin ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
    let mkSpin : (Fin n → ℝ) → (Fin n → Bool) → Spin n := fun abs sgn =>
      let vec : Vec n := (EuclideanSpace.equiv (Fin n) ℝ).symm (fun a => isingSpin (sgn a) * abs a)
      if h : ‖vec‖ = 1 then ⟨vec, mem_sphere_zero_iff_norm.mpr h⟩ else dummySpin
    have hmkSpin_meas : ∀ sgn : Fin n → Bool, Measurable (fun abs : Fin n → ℝ => mkSpin abs sgn) := by
      intro sgn
      have hvec_cont : Continuous (fun abs : Fin n → ℝ =>
          (EuclideanSpace.equiv (Fin n) ℝ).symm (fun a => isingSpin (sgn a) * abs a)) :=
        (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp
          (continuous_pi fun a => continuous_const.mul (continuous_apply a))
      have hset_meas : MeasurableSet {abs : Fin n → ℝ |
          ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (fun a => isingSpin (sgn a) * abs a)‖ = 1} :=
        (measurableSet_singleton (1 : ℝ)).preimage (hvec_cont.norm.measurable)
      dsimp only [mkSpin]
      -- Construct measurability via `Subtype.mk`
      let g : (Fin n → ℝ) → Spin n := fun abs =>
        if h : ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (fun a => isingSpin (sgn a) * abs a)‖ = 1
        then (⟨(EuclideanSpace.equiv (Fin n) ℝ).symm (fun a => isingSpin (sgn a) * abs a),
          mem_sphere_zero_iff_norm.mpr h⟩ : Spin n)
        else dummySpin
      have hval : Measurable (fun abs : Fin n → ℝ => (g abs : Vec n)) := by
        have hEq : (fun abs : Fin n → ℝ => (g abs : Vec n)) =
          fun abs => if ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (fun a => isingSpin (sgn a) * abs a)‖ = 1
            then (EuclideanSpace.equiv (Fin n) ℝ).symm (fun a => isingSpin (sgn a) * abs a)
            else (dummySpin : Vec n) := by
          funext abs; dsimp only [g]; split_ifs <;> rfl
        rw [hEq]
        exact Measurable.ite hset_meas hvec_cont.measurable measurable_const
      exact hval.subtype_mk (h := fun abs => (g abs).2)
    let Φ_L : (Site d → Fin n → ℝ) → ℝ := fun abs =>
      ∑ σs : Fin n → Λ → Bool,
        (∏ a : Fin n, wPlus (fun x => abs x a) (σs a)) *
        U.indicator (fun _ => (1 : ℝ)) (fun x : Λ₀ => mkSpin (abs x.1) (fun a => σs a ⟨x.1, hΛ₀ x.2⟩))
    have hΦ_meas : Measurable Φ_L := by
      refine Finset.measurable_sum _ fun σs _ => Measurable.mul ?_ ?_
      · refine Finset.measurable_prod _ fun a _ => (hwPlus_cont (σs a)).measurable.comp ?_
        exact measurable_pi_iff.mpr fun x => (measurable_pi_apply a).comp (measurable_pi_apply x)
      · exact (measurable_const.indicator hU).comp
          (measurable_pi_iff.mpr fun x => (hmkSpin_meas _).comp (measurable_pi_apply x.1))
    have hFn_eq : ∀ ω : Config d n, Fk n le_rfl ω = Φ_L (absCoordField ω) := by
      intro ω
      dsimp only [Fk, Φ_L]
      refine Finset.sum_congr rfl fun σs _ => ?_
      congr 1
      · refine Finset.prod_congr rfl fun a _ => ?_
        congr 1; exact ampField_basisSpin a ω
      · have hEq_sp : (fun x : Λ₀ => applyFirstSigns Λ le_rfl σs ω x.1) =
            (fun x : Λ₀ => mkSpin (absCoordField ω x.1) (fun a => σs a ⟨x.1, hΛ₀ x.2⟩)) := by
          funext x
          have hnorm1 : ‖(EuclideanSpace.equiv (Fin n) ℝ).symm
              (fun a => isingSpin (σs a ⟨x.1, hΛ₀ x.2⟩) * absCoordField ω x.1 a)‖ = 1 := by
            have hsq : ‖(EuclideanSpace.equiv (Fin n) ℝ).symm
                (fun a => isingSpin (σs a ⟨x.1, hΛ₀ x.2⟩) * absCoordField ω x.1 a)‖ ^ 2 =
                ‖(ω x.1 : Vec n)‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
              refine Finset.sum_congr rfl fun a _ => ?_
              change ‖isingSpin (σs a ⟨x.1, hΛ₀ x.2⟩) * absCoordField ω x.1 a‖ ^ 2 = ‖(ω x.1 : Vec n).ofLp a‖ ^ 2
              simp only [absCoordField, Real.norm_eq_abs, abs_mul, abs_abs]
              cases σs a ⟨x.1, hΛ₀ x.2⟩ <;> simp [isingSpin]
            rw [mem_sphere_zero_iff_norm.mp (ω x.1).2, one_pow] at hsq
            nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin n) ℝ).symm
              (fun a => isingSpin (σs a ⟨x.1, hΛ₀ x.2⟩) * absCoordField ω x.1 a))]
          apply Subtype.ext; ext a
          rw [applyFirstSigns_coord Λ le_rfl σs ω x.1 (hΛ₀ x.2) a, dif_pos a.2]
          dsimp only [mkSpin]
          rw [dif_pos hnorm1]
          rfl
        simp only [F, A, Set.indicator_apply, Set.mem_preimage, hEq_sp]
    have hΦ_eq_int : ∫ ω, Fk n le_rfl ω ∂η₁ = ∫ ω, Fk n le_rfl ω ∂η₂ := by
      simp_rw [hFn_eq]
      rw [← integral_map hmeas_abs.aemeasurable hΦ_meas.aestronglyMeasurable,
        habs,
        integral_map hmeas_abs.aemeasurable hΦ_meas.aestronglyMeasurable]
    have h1 := htelescope η₁ hG₁
    have h2 := htelescope η₂ hG₂
    calc |∫ ω, F ω ∂η₁ - ∫ ω, F ω ∂η₂|
        ≤ |∫ ω, F ω ∂η₁ - ∫ ω, Fk n le_rfl ω ∂η₁| +
          |∫ ω, Fk n le_rfl ω ∂η₂ - ∫ ω, F ω ∂η₂| := by
          rw [← hΦ_eq_int]; exact abs_sub_le _ _ _
      _ = |∫ ω, F ω ∂η₁ - ∫ ω, Fk n le_rfl ω ∂η₁| +
          |∫ ω, F ω ∂η₂ - ∫ ω, Fk n le_rfl ω ∂η₂| := by congr 1; exact abs_sub_comm _ _
      _ ≤ 2 * (∑ a : Fin n, ∑ x ∈ Λ₀, ∫ ω, plusMagBox β (ampField (basisSpin a) ω) L x ∂η₁) +
          2 * (∑ a : Fin n, ∑ x ∈ Λ₀, ∫ ω, plusMagBox β (ampField (basisSpin a) ω) L x ∂η₂) :=
          add_le_add h1 h2
      _ = 2 * ∑ a : Fin n, ∑ x ∈ Λ₀,
            ((∫ ω, plusMagBox β (ampField (basisSpin a) ω) L x ∂η₁) +
             (∫ ω, plusMagBox β (ampField (basisSpin a) ω) L x ∂η₂)) := by
          simp_rw [Finset.sum_add_distrib, mul_add]
  -- Pass `L → ∞` via Dominated Convergence
  have hlim_rhs : Tendsto (fun L : ℕ =>
      2 * ∑ a : Fin n, ∑ x ∈ Λ₀,
        ((∫ ω, plusMagBox β (ampField (basisSpin a) ω) (L + minBoxRadius Λ₀) x ∂η₁) +
         (∫ ω, plusMagBox β (ampField (basisSpin a) ω) (L + minBoxRadius Λ₀) x ∂η₂)))
      atTop (nhds 0) := by
    have hconv : ∀ (η : Measure (Config d n)) [IsProbabilityMeasure η] (a : Fin n)
        (huniq : ∀ᵐ ω ∂η, HasUniqueSignGibbs β (fun x => |((ω x : Spin n) : Vec n) a|))
        (x : Site d) (hx : x ∈ Λ₀),
        Tendsto (fun L : ℕ => ∫ ω, plusMagBox β (ampField (basisSpin a) ω) (L + minBoxRadius Λ₀) x ∂η)
          atTop (nhds 0) := by
      intro η _ a huniq x hx
      have hmeas_a : Measurable (ampField (d := d) (basisSpin a)) :=
        measurable_pi_iff.mpr fun z =>
          (continuous_abs.comp (continuous_spinDot.comp (continuous_const.prodMk (continuous_apply z)))).measurable
      have hpt : ∀ᵐ ω ∂η, Tendsto (fun L : ℕ =>
          plusMagBox β (ampField (basisSpin a) ω) (L + minBoxRadius Λ₀) x) atTop (nhds 0) := by
        filter_upwards [huniq] with ω hω
        rw [← ampField_basisSpin a ω] at hω
        have h0 := (hasUniqueSignGibbs_iff_plusMag_eq_zero β hβ (ampField (basisSpin a) ω)
          (fun _ => abs_nonneg _)).mp hω x
        rw [← h0]
        exact (tendsto_spinProdPlusBox hβ.le (fun _ => abs_nonneg _) {x}).comp
          (tendsto_add_atTop_nat (minBoxRadius Λ₀))
      have hdom := tendsto_integral_of_dominated_convergence (fun _ : Config d n => (1 : ℝ))
        (fun L => ((continuous_plusMagBox β (L + minBoxRadius Λ₀) x
          ((subset_box_minBoxRadius Λ₀).trans (box_mono (Nat.le_add_left _ _)) hx)).measurable.comp
            hmeas_a).aestronglyMeasurable)
        (integrable_const 1)
        (fun L => Filter.Eventually.of_forall fun ω => by
          dsimp only [Function.comp_def, plusMagBox]; rw [Real.norm_eq_abs, abs_of_nonneg (spinProdPlusBox_nonneg hβ.le (r := ampField (basisSpin a) ω) (fun _ => abs_nonneg _)
            (Finset.singleton_subset_iff.mpr ((subset_box_minBoxRadius Λ₀).trans
              (box_mono (Nat.le_add_left _ _)) hx)))]
          exact spinProdPlusBox_le_one _ _ _ _)
        hpt
      simpa using hdom
    have hsum : Tendsto (fun L : ℕ =>
        ∑ a : Fin n, ∑ x ∈ Λ₀,
          ((∫ ω, plusMagBox β (ampField (basisSpin a) ω) (L + minBoxRadius Λ₀) x ∂η₁) +
           (∫ ω, plusMagBox β (ampField (basisSpin a) ω) (L + minBoxRadius Λ₀) x ∂η₂)))
        atTop (nhds 0) := by
      simpa using tendsto_finset_sum Finset.univ fun a _ =>
        tendsto_finset_sum Λ₀ fun x hx =>
          (hconv η₁ a (huniq₁ a) x hx).add (hconv η₂ a (huniq₂ a) x hx)
    simpa using hsum.const_mul (2 : ℝ)
  have hle0 : |∫ ω, F ω ∂η₁ - ∫ ω, F ω ∂η₂| ≤ 0 :=
    ge_of_tendsto' hlim_rhs fun L =>
      hdiff_le (L + minBoxRadius Λ₀) ((subset_box_minBoxRadius Λ₀).trans (box_mono (Nat.le_add_left _ _)))
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)

end EmbeddedIsing

end XYHeisenberg
