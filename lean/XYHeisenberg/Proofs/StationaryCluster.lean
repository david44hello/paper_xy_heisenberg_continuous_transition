-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Defs.Model
public import XYHeisenberg.Proofs.Trifurcation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.Logic.Encodable.Pi

@[expose] public section

/-!
# Uniqueness of the Infinite Cluster for Stationary Opening-Only Edge Laws (Section 4)

Given ANY translation-invariant (not necessarily ergodic) probability measure `P` on nearest-neighbor
bond configurations of `ℤ^d` (`d ≥ 2`) such that opening any finite set of edges `F` preserves
`P`-null sets (opening any finite edge set preserves `P`-null sets), we prove that `P`-almost surely there is
at most one infinite open cluster.

This implements the argument of Section 4 ("The stationary union") without assuming ergodicity or
closing-edge finite energy, building directly on `XYHeisenberg.trifurcation_card_le_boundary`.
-/

noncomputable section

open MeasureTheory Filter Topology Classical
open scoped ENNReal

namespace XYHeisenberg

section BondPercolation

/-- Nearest-neighbor bonds of `ℤ^d` indexed by `(x, i)` representing `{x, x + e_i}`. -/
abbrev LatticeBond (d : ℕ) := Site d × Fin d

/-- Bond configuration `ω : LatticeBond d → Bool` (`true` = open, `false` = closed). -/
abbrev BondConfig (d : ℕ) := LatticeBond d → Bool

/-- Translation of a bond configuration by `z ∈ ℤ^d`. -/
def shiftBond {d : ℕ} (z : Site d) (ω : BondConfig d) : BondConfig d :=
  fun b => ω (b.1 + z, b.2)

/-- Open all bonds in a finite set `F`. -/
def openBonds {d : ℕ} (F : Finset (LatticeBond d)) (ω : BondConfig d) : BondConfig d :=
  fun b => if b ∈ F then true else ω b

/-- Simple graph on `Site d` determined by the open bonds of `ω`. -/
def openBondGraph {d : ℕ} (ω : BondConfig d) : SimpleGraph (Site d) where
  Adj u v :=
    (∃ i : Fin d, v = u + unitStep i ∧ ω (u, i) = true) ∨
    (∃ i : Fin d, u = v + unitStep i ∧ ω (v, i) = true)
  symm := ⟨fun _ _ h => by rcases h with h1 | h2; exact Or.inr h1; exact Or.inl h2⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨i, hi, _⟩ | ⟨i, hi, _⟩
    · have h0 := congrFun hi i; simp [unitStep] at h0
    · have h0 := congrFun hi i; simp [unitStep] at h0⟩

/-- The open cluster (connected component) of site `x` in `ω`. -/
def openCluster {d : ℕ} (ω : BondConfig d) (x : Site d) : Set (Site d) :=
  {y : Site d | (openBondGraph ω).Reachable x y}

/-- `x` lies in an infinite open cluster of `ω`. -/
def InInfiniteCluster {d : ℕ} (ω : BondConfig d) (x : Site d) : Prop :=
  (openCluster ω x).Infinite

/-- `ω` has at most one infinite open cluster. -/
def AtMostOneInfiniteCluster {d : ℕ} (ω : BondConfig d) : Prop :=
  ∀ x y : Site d, InInfiniteCluster ω x → InInfiniteCluster ω y →
    (openBondGraph ω).Reachable x y

section PrivateHelpers

open scoped symmDiff

private instance instCountableSite (d : ℕ) : Countable (Site d) := inferInstance

private lemma mem_box_iff {d L : ℕ} {x : Site d} :
    x ∈ box (d := d) L ↔ ∀ i : Fin d, -(L : ℤ) ≤ x i ∧ x i ≤ (L : ℤ) := by
  simp [box, Fintype.mem_piFinset, Finset.mem_Icc]

private lemma zero_mem_box {d : ℕ} (L : ℕ) : (0 : Site d) ∈ box (d := d) L := by
  rw [mem_box_iff]
  intro i
  simp

private lemma box_nonempty {d : ℕ} (L : ℕ) : (box (d := d) L).Nonempty :=
  ⟨0, zero_mem_box L⟩

private lemma mem_box_iff_linfNorm_le {d L : ℕ} {x : Site d} :
    x ∈ box (d := d) L ↔ linfNorm x ≤ L := by
  rw [mem_box_iff, linfNorm, Finset.sup_le_iff]
  constructor
  · intro h i _
    have hi := h i
    obtain h1 | h1 := Int.natAbs_eq (x i) <;> omega
  · intro h i
    have hi := h i (Finset.mem_univ i)
    obtain h1 | h1 := Int.natAbs_eq (x i) <;> omega

private lemma box_mono {d L₁ L₂ : ℕ} (h : L₁ ≤ L₂) : box (d := d) L₁ ⊆ box (d := d) L₂ := by
  intro x hx
  rw [mem_box_iff_linfNorm_le] at hx ⊢
  exact hx.trans h

private lemma card_box {d : ℕ} (L : ℕ) : (box (d := d) L).card = (2 * L + 1) ^ d := by
  rw [box, Fintype.card_piFinset_const, Int.card_Icc]
  congr 1
  omega

private lemma shiftedBox_zero {d : ℕ} (r : ℕ) :
    shiftedBox (0 : Site d) r = box (d := d) r := by
  ext y
  simp [shiftedBox]

private lemma mem_shiftedBox_iff {d : ℕ} {z : Site d} {r : ℕ} {y : Site d} :
    y ∈ shiftedBox z r ↔ y - z ∈ box (d := d) r := by
  simp only [shiftedBox, Finset.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have h : (z + u) - z = u := by abel
    rwa [h]
  · intro h
    exact ⟨y - z, h, by abel⟩

private lemma add_mem_shiftedBox_iff {d : ℕ} {z : Site d} {r : ℕ} {u : Site d} :
    u + z ∈ shiftedBox z r ↔ u ∈ box (d := d) r := by
  rw [mem_shiftedBox_iff]
  have h : (u + z) - z = u := by abel
  rw [h]

private lemma shiftedBox_nonempty {d : ℕ} (z : Site d) (r : ℕ) :
    (shiftedBox z r).Nonempty := by
  refine ⟨z, ?_⟩
  rw [mem_shiftedBox_iff, sub_self]
  exact zero_mem_box r

private lemma adj_mem_nnNeighbors {d : ℕ} {ω : BondConfig d} {u v : Site d}
    (h : (openBondGraph ω).Adj u v) : v ∈ nnNeighbors u := by
  simp only [nnNeighbors, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  rcases h with ⟨i, rfl, _⟩ | ⟨i, rfl, _⟩
  · exact ⟨i, Or.inl rfl⟩
  · exact ⟨i, Or.inr (by abel)⟩

private lemma adj_mem_box_succ {d L : ℕ} {ω : BondConfig d} {u v : Site d}
    (hu : u ∈ box (d := d) L) (hadj : (openBondGraph ω).Adj u v) :
    v ∈ box (d := d) (L + 1) := by
  rw [mem_box_iff] at hu ⊢
  intro j
  have hj := hu j
  rcases hadj with ⟨i, rfl, _⟩ | ⟨i, h, _⟩
  · simp only [Pi.add_apply, unitStep, Nat.cast_add, Nat.cast_one]
    split_ifs <;> omega
  · have hv : v j = u j - unitStep i j := by
      have h' := congrFun h j
      simp only [Pi.add_apply] at h'
      omega
    rw [hv]
    simp only [unitStep, Nat.cast_add, Nat.cast_one]
    split_ifs <;> omega

private lemma infinite_site_iff {d : ℕ} {S : Set (Site d)} :
    S.Infinite ↔ ∀ L : ℕ, ∃ y : Site d, y ∈ S ∧ y ∉ box (d := d) L := by
  constructor
  · intro hS L
    rcases (hS.sdiff (box (d := d) L).finite_toSet).nonempty with ⟨y, hyS, hy_out⟩
    exact ⟨y, hyS, hy_out⟩
  · intro h hfin
    let L := hfin.toFinset.sup linfNorm
    rcases h L with ⟨y, hyS, hy_out⟩
    apply hy_out
    rw [mem_box_iff_linfNorm_le]
    exact Finset.le_sup (f := linfNorm) ((Set.Finite.mem_toFinset hfin).mpr hyS)

private lemma infinite_preimage_addRight {d : ℕ} (z : Site d) (S : Set (Site d)) :
    ((fun y : Site d => y + z) ⁻¹' S).Infinite ↔ S.Infinite := by
  have himg : (fun w : Site d => w - z) '' S = (fun y : Site d => y + z) ⁻¹' S := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have h : (w - z) + z = w := by abel
      rwa [h]
    · intro hy
      exact ⟨y + z, hy, by abel⟩
  rw [← himg]
  refine Set.infinite_image_iff ?_
  intro w₁ _ w₂ _ h
  dsimp only at h
  calc w₁ = (w₁ - z) + z := by abel
    _ = (w₂ - z) + z := by rw [h]
    _ = w₂ := by abel

/-! ### Translation Covariance -/

private lemma openBondGraph_shiftBond_adj {d : ℕ} (z : Site d) (ω : BondConfig d)
    (u v : Site d) :
    (openBondGraph (shiftBond z ω)).Adj u v ↔ (openBondGraph ω).Adj (u + z) (v + z) := by
  have hadd : ∀ a b : Site d, ∀ i : Fin d, b = a + unitStep i ↔ b + z = (a + z) + unitStep i := by
    intro a b i
    constructor
    · intro h; rw [h]; abel
    · intro h
      calc b = (b + z) - z := by abel
        _ = ((a + z) + unitStep i) - z := by rw [h]
        _ = a + unitStep i := by abel
  change ((∃ i : Fin d, v = u + unitStep i ∧ ω (u + z, i) = true) ∨
      (∃ i : Fin d, u = v + unitStep i ∧ ω (v + z, i) = true)) ↔
    ((∃ i : Fin d, v + z = (u + z) + unitStep i ∧ ω (u + z, i) = true) ∨
      (∃ i : Fin d, u + z = (v + z) + unitStep i ∧ ω (v + z, i) = true))
  constructor
  · rintro (⟨i, h1, h2⟩ | ⟨i, h1, h2⟩)
    · exact Or.inl ⟨i, (hadd u v i).mp h1, h2⟩
    · exact Or.inr ⟨i, (hadd v u i).mp h1, h2⟩
  · rintro (⟨i, h1, h2⟩ | ⟨i, h1, h2⟩)
    · exact Or.inl ⟨i, (hadd u v i).mpr h1, h2⟩
    · exact Or.inr ⟨i, (hadd v u i).mpr h1, h2⟩

private lemma openBondGraph_shiftBond_reachable {d : ℕ} (z : Site d) (ω : BondConfig d)
    (u v : Site d) :
    (openBondGraph (shiftBond z ω)).Reachable u v ↔
      (openBondGraph ω).Reachable (u + z) (v + z) := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact .rfl
    | @cons a b c hadj _ ih =>
      exact (((openBondGraph_shiftBond_adj z ω a b).mp hadj).reachable).trans ih
  · intro hr
    have hbwd : ∀ {a b : Site d}, (openBondGraph ω).Reachable a b →
        (openBondGraph (shiftBond z ω)).Reachable (a - z) (b - z) := by
      intro a b ⟨p⟩
      induction p with
      | nil => exact .rfl
      | @cons x w y hadj _ ih =>
        have hadj' : (openBondGraph ω).Adj ((x - z) + z) ((w - z) + z) := by
          have hx : (x - z) + z = x := by abel
          have hw : (w - z) + z = w := by abel
          rwa [hx, hw]
        exact (((openBondGraph_shiftBond_adj z ω _ _).mpr hadj').reachable).trans ih
    have h1 := hbwd hr
    have hu : (u + z) - z = u := by abel
    have hv : (v + z) - z = v := by abel
    rwa [hu, hv] at h1

private lemma restrictSet_shiftBond_reachable {d : ℕ} (z : Site d) (r : ℕ) (ω : BondConfig d)
    (u v : Site d) :
    (restrictSet (openBondGraph (shiftBond z ω)) (box (d := d) r)).Reachable u v ↔
      (restrictSet (openBondGraph ω) (shiftedBox z r)).Reachable (u + z) (v + z) := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact .rfl
    | @cons a b c hadj _ ih =>
      have hadj' : (restrictSet (openBondGraph ω) (shiftedBox z r)).Adj (a + z) (b + z) :=
        ⟨add_mem_shiftedBox_iff.mpr hadj.1, add_mem_shiftedBox_iff.mpr hadj.2.1,
          (openBondGraph_shiftBond_adj z ω a b).mp hadj.2.2⟩
      exact hadj'.reachable.trans ih
  · intro hr
    have hbwd : ∀ {a b : Site d},
        (restrictSet (openBondGraph ω) (shiftedBox z r)).Reachable a b →
        (restrictSet (openBondGraph (shiftBond z ω)) (box (d := d) r)).Reachable (a - z) (b - z) := by
      intro a b ⟨p⟩
      induction p with
      | nil => exact .rfl
      | @cons x w y hadj _ ih =>
        have hx : (x - z) + z = x := by abel
        have hw : (w - z) + z = w := by abel
        have hadj_G : (openBondGraph ω).Adj ((x - z) + z) ((w - z) + z) := by
          rw [hx, hw]; exact hadj.2.2
        have hadj' : (restrictSet (openBondGraph (shiftBond z ω)) (box (d := d) r)).Adj
            (x - z) (w - z) :=
          ⟨mem_shiftedBox_iff.mp hadj.1, mem_shiftedBox_iff.mp hadj.2.1,
            (openBondGraph_shiftBond_adj z ω _ _).mpr hadj_G⟩
        exact hadj'.reachable.trans ih
    have h1 := hbwd hr
    have hu : (u + z) - z = u := by abel
    have hv : (v + z) - z = v := by abel
    rwa [hu, hv] at h1

private lemma deleteSet_shiftBond_reachable {d : ℕ} (z : Site d) (r : ℕ) (ω : BondConfig d)
    (u v : Site d) :
    (deleteSet (openBondGraph (shiftBond z ω)) (box (d := d) r)).Reachable u v ↔
      (deleteSet (openBondGraph ω) (shiftedBox z r)).Reachable (u + z) (v + z) := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact .rfl
    | @cons a b c hadj _ ih =>
      have hadj' : (deleteSet (openBondGraph ω) (shiftedBox z r)).Adj (a + z) (b + z) :=
        ⟨fun h => hadj.1 (add_mem_shiftedBox_iff.mp h),
          fun h => hadj.2.1 (add_mem_shiftedBox_iff.mp h),
          (openBondGraph_shiftBond_adj z ω a b).mp hadj.2.2⟩
      exact hadj'.reachable.trans ih
  · intro hr
    have hbwd : ∀ {a b : Site d},
        (deleteSet (openBondGraph ω) (shiftedBox z r)).Reachable a b →
        (deleteSet (openBondGraph (shiftBond z ω)) (box (d := d) r)).Reachable (a - z) (b - z) := by
      intro a b ⟨p⟩
      induction p with
      | nil => exact .rfl
      | @cons x w y hadj _ ih =>
        have hx : (x - z) + z = x := by abel
        have hw : (w - z) + z = w := by abel
        have hadj_G : (openBondGraph ω).Adj ((x - z) + z) ((w - z) + z) := by
          rw [hx, hw]; exact hadj.2.2
        have hadj' : (deleteSet (openBondGraph (shiftBond z ω)) (box (d := d) r)).Adj
            (x - z) (w - z) :=
          ⟨fun h => hadj.1 (mem_shiftedBox_iff.mpr h),
            fun h => hadj.2.1 (mem_shiftedBox_iff.mpr h),
            (openBondGraph_shiftBond_adj z ω _ _).mpr hadj_G⟩
        exact hadj'.reachable.trans ih
    have h1 := hbwd hr
    have hu : (u + z) - z = u := by abel
    have hv : (v + z) - z = v := by abel
    rwa [hu, hv] at h1

private lemma inInfiniteCluster_shiftBond {d : ℕ} (z : Site d) (ω : BondConfig d) (x : Site d) :
    InInfiniteCluster (shiftBond z ω) x ↔ InInfiniteCluster ω (x + z) := by
  unfold InInfiniteCluster openCluster
  have hpre : {y : Site d | (openBondGraph (shiftBond z ω)).Reachable x y} =
      (fun y : Site d => y + z) ⁻¹' {y : Site d | (openBondGraph ω).Reachable (x + z) y} := by
    ext y
    exact openBondGraph_shiftBond_reachable z ω x y
  rw [hpre, infinite_preimage_addRight]

/-! ### Opening Internal Bonds of a Box -/

private def internalBonds {d : ℕ} (Λ : Finset (Site d)) : Finset (LatticeBond d) :=
  (Λ ×ˢ (Finset.univ : Finset (Fin d))).filter (fun b => b.1 + unitStep b.2 ∈ Λ)

private lemma mem_internalBonds {d : ℕ} {Λ : Finset (Site d)} {b : LatticeBond d} :
    b ∈ internalBonds Λ ↔ b.1 ∈ Λ ∧ b.1 + unitStep b.2 ∈ Λ := by
  simp [internalBonds]

private lemma openBondGraph_mono_openBonds {d : ℕ} (F : Finset (LatticeBond d))
    (ω : BondConfig d) :
    openBondGraph ω ≤ openBondGraph (openBonds F ω) := by
  intro u v hadj
  rcases hadj with ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩
  · exact Or.inl ⟨i, h1, by simp [openBonds, h2]⟩
  · exact Or.inr ⟨i, h1, by simp [openBonds, h2]⟩

private lemma adj_of_openBonds_internalBonds_notMem {d : ℕ} {Λ : Finset (Site d)}
    {ω : BondConfig d} {u v : Site d} (h : u ∉ Λ ∨ v ∉ Λ)
    (hadj : (openBondGraph (openBonds (internalBonds Λ) ω)).Adj u v) :
    (openBondGraph ω).Adj u v := by
  rcases hadj with ⟨i, hv, hω⟩ | ⟨i, hu, hω⟩
  · have hnot : (u, i) ∉ internalBonds Λ := by
      rw [mem_internalBonds]
      rintro ⟨huΛ, hvΛ⟩
      rw [← hv] at hvΛ
      rcases h with h1 | h2
      · exact h1 huΛ
      · exact h2 hvΛ
    simp only [openBonds, hnot, ↓reduceIte] at hω
    exact Or.inl ⟨i, hv, hω⟩
  · have hnot : (v, i) ∉ internalBonds Λ := by
      rw [mem_internalBonds]
      rintro ⟨hvΛ, huΛ⟩
      rw [← hu] at huΛ
      rcases h with h1 | h2
      · exact h1 huΛ
      · exact h2 hvΛ
    simp only [openBonds, hnot, ↓reduceIte] at hω
    exact Or.inr ⟨i, hu, hω⟩

private lemma deleteSet_openBonds_internalBonds {d : ℕ} (Λ : Finset (Site d))
    (ω : BondConfig d) :
    deleteSet (openBondGraph (openBonds (internalBonds Λ) ω)) Λ =
      deleteSet (openBondGraph ω) Λ := by
  ext u v
  simp only [deleteSet]
  constructor
  · rintro ⟨hu, hv, hadj⟩
    exact ⟨hu, hv, adj_of_openBonds_internalBonds_notMem (Or.inl hu) hadj⟩
  · rintro ⟨hu, hv, hadj⟩
    exact ⟨hu, hv, openBondGraph_mono_openBonds _ _ hadj⟩

private lemma isConnectedBlock_openBonds_box {d : ℕ} (r : ℕ) (ω : BondConfig d) :
    IsConnectedBlock
      (openBondGraph (openBonds (internalBonds (box (d := d) r)) ω))
      (box (d := d) r) := by
  let G' := restrictSet
    (openBondGraph (openBonds (internalBonds (box (d := d) r)) ω))
    (box (d := d) r)
  have hzero : ∀ n : ℕ, ∀ u ∈ box (d := d) r,
      (∑ j : Fin d, (u j).natAbs) = n → G'.Reachable 0 u := by
    intro n
    induction n with
    | zero =>
      intro u _ hn
      have hu0 : u = 0 := by
        ext j
        have hj : (u j).natAbs = 0 :=
          (Finset.sum_eq_zero_iff.mp hn) j (Finset.mem_univ j)
        exact Int.natAbs_eq_zero.mp hj
      rw [hu0]
    | succ n ih =>
      intro u hu hn
      have hex : ∃ i : Fin d, u i ≠ 0 := by
        by_contra! hall
        have h0 : (∑ j : Fin d, (u j).natAbs) = 0 := by
          simp [hall]
        omega
      rcases hex with ⟨i, hui⟩
      by_cases hpos : 0 < u i
      · let u' : Site d := u - unitStep i
        have hu'_mem : u' ∈ box (d := d) r := by
          rw [mem_box_iff] at hu ⊢
          intro j
          have hj := hu j
          simp only [u', Pi.sub_apply, unitStep]
          split_ifs with hji
          · subst hji; omega
          · omega
        have hsum' : (∑ j : Fin d, (u' j).natAbs) = n := by
          have h1 := Finset.add_sum_erase Finset.univ (fun j => (u' j).natAbs) (Finset.mem_univ i)
          have h2 := Finset.add_sum_erase Finset.univ (fun j => (u j).natAbs) (Finset.mem_univ i)
          have herase : ∑ j ∈ Finset.univ.erase i, (u' j).natAbs =
              ∑ j ∈ Finset.univ.erase i, (u j).natAbs := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hne : j ≠ i := Finset.ne_of_mem_erase hj
            simp [u', unitStep, hne]
          have hi_abs : (u' i).natAbs + 1 = (u i).natAbs := by
            have hu'i : u' i = u i - 1 := by simp [u', unitStep]
            rw [hu'i]
            obtain ha | ha := Int.natAbs_eq (u i) <;>
              obtain hb | hb := Int.natAbs_eq (u i - 1) <;> omega
          omega
        have hbond : (u', i) ∈ internalBonds (box (d := d) r) := by
          rw [mem_internalBonds]
          refine ⟨hu'_mem, ?_⟩
          have heq : u' + unitStep i = u := by dsimp [u']; abel
          rwa [heq]
        have hadj : G'.Adj u' u := by
          refine ⟨hu'_mem, hu, Or.inl ⟨i, by dsimp [u']; abel, ?_⟩⟩
          simp [openBonds, hbond]
        exact (ih u' hu'_mem hsum').trans hadj.reachable
      · have hneg : u i < 0 := by omega
        let u' : Site d := u + unitStep i
        have hu'_mem : u' ∈ box (d := d) r := by
          rw [mem_box_iff] at hu ⊢
          intro j
          have hj := hu j
          simp only [u', Pi.add_apply, unitStep]
          split_ifs with hji
          · subst hji; omega
          · omega
        have hsum' : (∑ j : Fin d, (u' j).natAbs) = n := by
          have h1 := Finset.add_sum_erase Finset.univ (fun j => (u' j).natAbs) (Finset.mem_univ i)
          have h2 := Finset.add_sum_erase Finset.univ (fun j => (u j).natAbs) (Finset.mem_univ i)
          have herase : ∑ j ∈ Finset.univ.erase i, (u' j).natAbs =
              ∑ j ∈ Finset.univ.erase i, (u j).natAbs := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hne : j ≠ i := Finset.ne_of_mem_erase hj
            simp [u', unitStep, hne]
          have hi_abs : (u' i).natAbs + 1 = (u i).natAbs := by
            have hu'i : u' i = u i + 1 := by simp [u', unitStep]
            rw [hu'i]
            obtain ha | ha := Int.natAbs_eq (u i) <;>
              obtain hb | hb := Int.natAbs_eq (u i + 1) <;> omega
          omega
        have hbond : (u, i) ∈ internalBonds (box (d := d) r) := by
          rw [mem_internalBonds]
          exact ⟨hu, hu'_mem⟩
        have hadj : G'.Adj u' u := by
          refine ⟨hu'_mem, hu, Or.inr ⟨i, rfl, ?_⟩⟩
          simp [openBonds, hbond]
        exact (ih u' hu'_mem hsum').trans hadj.reachable
  refine ⟨box_nonempty r, fun u hu v hv => ?_⟩
  exact (hzero _ u hu rfl).symm.trans (hzero _ v hv rfl)

private lemma walk_exit_reachable {V : Type*} {G : SimpleGraph V} {A : Finset V} {x y : V}
    (p : G.Walk x y) (hy : y ∉ A) :
    (∃ u ∈ A, ∃ w ∉ A, G.Reachable x u ∧ G.Adj u w ∧ (deleteSet G A).Reachable w y) ∨
      (deleteSet G A).Reachable x y := by
  induction p with
  | nil =>
    exact Or.inr .rfl
  | @cons x z y hadj _ ih =>
    rcases ih hy with ⟨u, hu, w, hw, hzu, hadj_uw, hwy⟩ | hzy
    · exact Or.inl ⟨u, hu, w, hw, hadj.reachable.trans hzu, hadj_uw, hwy⟩
    · have hz : z ∉ A := not_mem_of_deleteSet_reachable hzy hy
      by_cases hx : x ∈ A
      · exact Or.inl ⟨x, hx, z, hz, .rfl, hadj, hzy⟩
      · have hadj_del : (deleteSet G A).Adj x z := ⟨hx, hz, hadj⟩
        exact Or.inr (hadj_del.reachable.trans hzy)

private lemma exists_infinite_deleteSet_branch {d : ℕ} {ω : BondConfig d}
    {A : Finset (Site d)} {x : Site d} (hx : x ∈ A) (hinf : InInfiniteCluster ω x) :
    ∃ u ∈ A, ∃ w ∉ A,
      (openBondGraph ω).Reachable x u ∧
      (openBondGraph ω).Adj u w ∧
      {y : Site d | (deleteSet (openBondGraph ω) A).Reachable w y}.Infinite := by
  classical
  let Next : Finset (Site d) :=
    (A.biUnion nnNeighbors).filter (fun w =>
      w ∉ A ∧ ∃ u ∈ A, (openBondGraph ω).Reachable x u ∧ (openBondGraph ω).Adj u w)
  have hsub : openCluster ω x ⊆
      (A : Set (Site d)) ∪
        ⋃ w ∈ Next, {y : Site d | (deleteSet (openBondGraph ω) A).Reachable w y} := by
    intro y hy
    by_cases hyA : y ∈ A
    · exact Or.inl hyA
    · rcases hy with ⟨p⟩
      rcases walk_exit_reachable p hyA with ⟨u, hu, w, hw, hxu, hadj, hwy⟩ | hxy
      · refine Or.inr (Set.mem_iUnion₂.mpr ⟨w, ?_, hwy⟩)
        refine Finset.mem_filter.mpr ⟨?_, hw, u, hu, hxu, hadj⟩
        exact Finset.mem_biUnion.mpr ⟨u, hu, adj_mem_nnNeighbors hadj⟩
      · exact False.elim ((not_mem_of_deleteSet_reachable hxy hyA) hx)
  have hex : ∃ w ∈ Next,
      {y : Site d | (deleteSet (openBondGraph ω) A).Reachable w y}.Infinite := by
    by_contra! hfin_all
    have hfin_union : ((A : Set (Site d)) ∪
        ⋃ w ∈ Next, {y : Site d | (deleteSet (openBondGraph ω) A).Reachable w y}).Finite :=
      A.finite_toSet.union (Next.finite_toSet.biUnion fun w hw => hfin_all w hw)
    exact hinf (hfin_union.subset hsub)
  rcases hex with ⟨w, hwNext, hw_inf⟩
  rcases Finset.mem_filter.mp hwNext with ⟨_, hwA, u, huA, hxu, hadj⟩
  exact ⟨u, huA, w, hwA, hxu, hadj, hw_inf⟩

/-! ### Measurability of Percolation Events -/

private lemma measurable_shiftBond {d : ℕ} (z : Site d) :
    Measurable (shiftBond z) := by
  rw [measurable_pi_iff]
  intro b
  exact measurable_pi_apply (b.1 + z, b.2)

private lemma measurableSet_and {α : Type*} [MeasurableSpace α] {P Q : α → Prop}
    (hP : MeasurableSet {x | P x}) (hQ : MeasurableSet {x | Q x}) :
    MeasurableSet {x | P x ∧ Q x} :=
  hP.inter hQ

private lemma measurableSet_not {α : Type*} [MeasurableSpace α] {P : α → Prop}
    (hP : MeasurableSet {x | P x}) :
    MeasurableSet {x | ¬ P x} :=
  hP.compl

private lemma measurableSet_imp {α : Type*} [MeasurableSpace α] {P Q : α → Prop}
    (hP : MeasurableSet {x | P x}) (hQ : MeasurableSet {x | Q x}) :
    MeasurableSet {x | P x → Q x} := by
  convert hP.compl.union hQ using 1
  ext x
  simp [imp_iff_not_or]

private lemma measurableSet_exists {α ι : Type*} [MeasurableSpace α] [Countable ι]
    {P : ι → α → Prop} (hP : ∀ i, MeasurableSet {x | P i x}) :
    MeasurableSet {x | ∃ i, P i x} := by
  convert MeasurableSet.iUnion hP using 1
  ext x
  simp

private lemma measurableSet_forall {α ι : Type*} [MeasurableSpace α] [Countable ι]
    {P : ι → α → Prop} (hP : ∀ i, MeasurableSet {x | P i x}) :
    MeasurableSet {x | ∀ i, P i x} := by
  convert MeasurableSet.iInter hP using 1
  ext x
  simp

private lemma measurableSet_openBondGraph_adj {d : ℕ} (u v : Site d) :
    MeasurableSet {ω : BondConfig d | (openBondGraph ω).Adj u v} := by
  have hsingle : ∀ b : LatticeBond d, MeasurableSet {ω : BondConfig d | ω b = true} :=
    fun b => (measurableSet_singleton true).preimage (measurable_pi_apply b)
  have h1 : MeasurableSet {ω : BondConfig d |
      ∃ i : Fin d, v = u + unitStep i ∧ ω (u, i) = true} :=
    measurableSet_exists fun i =>
      measurableSet_and (MeasurableSet.const _) (hsingle (u, i))
  have h2 : MeasurableSet {ω : BondConfig d |
      ∃ i : Fin d, u = v + unitStep i ∧ ω (v, i) = true} :=
    measurableSet_exists fun i =>
      measurableSet_and (MeasurableSet.const _) (hsingle (v, i))
  exact h1.union h2

private def HasWalkLen {V : Type*} (G : SimpleGraph V) : ℕ → V → V → Prop
  | 0, x, y => x = y
  | n + 1, x, y => ∃ z : V, G.Adj x z ∧ HasWalkLen G n z y

private lemma reachable_iff_exists_hasWalkLen {V : Type*} (G : SimpleGraph V) (x y : V) :
    G.Reachable x y ↔ ∃ n : ℕ, HasWalkLen G n x y := by
  constructor
  · rintro ⟨p⟩
    refine ⟨p.length, ?_⟩
    induction p with
    | nil => rfl
    | @cons a b c hadj _ ih => exact ⟨b, hadj, ih⟩
  · rintro ⟨n, hn⟩
    revert x
    induction n with
    | zero =>
      intro x hx
      rw [show x = y from hx]
    | succ n ih =>
      intro x ⟨z, hadj, hzy⟩
      exact hadj.reachable.trans (ih z hzy)

private lemma measurableSet_hasWalkLen {d : ℕ}
    (H : BondConfig d → SimpleGraph (Site d))
    (hAdj : ∀ u v : Site d, MeasurableSet {ω : BondConfig d | (H ω).Adj u v}) :
    ∀ (n : ℕ) (x y : Site d), MeasurableSet {ω : BondConfig d | HasWalkLen (H ω) n x y}
  | 0, x, y => MeasurableSet.const (x = y)
  | n + 1, x, y =>
    measurableSet_exists fun z =>
      measurableSet_and (hAdj x z) (measurableSet_hasWalkLen H hAdj n z y)

private lemma measurableSet_reachable_of_adj {d : ℕ}
    (H : BondConfig d → SimpleGraph (Site d))
    (hAdj : ∀ u v : Site d, MeasurableSet {ω : BondConfig d | (H ω).Adj u v})
    (x y : Site d) :
    MeasurableSet {ω : BondConfig d | (H ω).Reachable x y} := by
  have h_eq : {ω : BondConfig d | (H ω).Reachable x y} =
      {ω : BondConfig d | ∃ n : ℕ, HasWalkLen (H ω) n x y} := by
    ext ω
    exact reachable_iff_exists_hasWalkLen (H ω) x y
  rw [h_eq]
  exact measurableSet_exists fun n => measurableSet_hasWalkLen H hAdj n x y

private lemma measurableSet_infinite_reachable_of_adj {d : ℕ}
    (H : BondConfig d → SimpleGraph (Site d))
    (hAdj : ∀ u v : Site d, MeasurableSet {ω : BondConfig d | (H ω).Adj u v})
    (x : Site d) :
    MeasurableSet {ω : BondConfig d | {y : Site d | (H ω).Reachable x y}.Infinite} := by
  have h_eq : {ω : BondConfig d | {y : Site d | (H ω).Reachable x y}.Infinite} =
      {ω : BondConfig d | ∀ L : ℕ, ∃ y : Site d,
        (H ω).Reachable x y ∧ y ∉ box (d := d) L} := by
    ext ω
    exact infinite_site_iff
  rw [h_eq]
  exact measurableSet_forall fun L =>
    measurableSet_exists fun y =>
      measurableSet_and
        (measurableSet_reachable_of_adj H hAdj x y)
        (MeasurableSet.const (y ∉ box (d := d) L))

private lemma measurableSet_deleteSet_adj {d : ℕ} (Λ : Finset (Site d)) (u v : Site d) :
    MeasurableSet {ω : BondConfig d | (deleteSet (openBondGraph ω) Λ).Adj u v} :=
  measurableSet_and (MeasurableSet.const _)
    (measurableSet_and (MeasurableSet.const _) (measurableSet_openBondGraph_adj u v))

private lemma measurableSet_restrictSet_adj {d : ℕ} (Λ : Finset (Site d)) (u v : Site d) :
    MeasurableSet {ω : BondConfig d | (restrictSet (openBondGraph ω) Λ).Adj u v} :=
  measurableSet_and (MeasurableSet.const _)
    (measurableSet_and (MeasurableSet.const _) (measurableSet_openBondGraph_adj u v))

private lemma measurableSet_inInfiniteCluster {d : ℕ} (x : Site d) :
    MeasurableSet {ω : BondConfig d | InInfiniteCluster ω x} :=
  measurableSet_infinite_reachable_of_adj openBondGraph measurableSet_openBondGraph_adj x

private lemma measurableSet_openBondGraph_reachable {d : ℕ} (x y : Site d) :
    MeasurableSet {ω : BondConfig d | (openBondGraph ω).Reachable x y} :=
  measurableSet_reachable_of_adj openBondGraph measurableSet_openBondGraph_adj x y

/-! ### Step 1: Almost-Sure Opening Invariance of Stationary Events -/

private lemma ae_openBonds_mem_iff {d : ℕ} (hd : 1 ≤ d)
    (P : Measure (BondConfig d)) [IsProbabilityMeasure P]
    (hstat : ∀ z : Site d, P.map (shiftBond z) = P)
    (hopen : ∀ (F : Finset (LatticeBond d)) (N : Set (BondConfig d)),
      MeasurableSet N → P N = 0 → P (openBonds F ⁻¹' N) = 0)
    (F : Finset (LatticeBond d))
    (A : Set (BondConfig d)) (hA : MeasurableSet A)
    (hA_inv : ∀ z : Site d, shiftBond z ⁻¹' A = A) :
    ∀ᵐ ω ∂P, (openBonds F ω ∈ A ↔ ω ∈ A) := by
  let q : ℝ≥0∞ := ENNReal.ofReal (1 / 2 : ℝ)
  have hq_lt_one : q < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
  have hcyl : ∀ j : ℕ, ∃ (C : Set (BondConfig d)) (S : Finset (LatticeBond d)),
      MeasurableSet C ∧ P (C ∆ A) < q ^ j ∧
      ∀ ω₁ ω₂ : BondConfig d, (∀ b ∈ S, ω₁ b = ω₂ b) → (ω₁ ∈ C ↔ ω₂ ∈ C) := by
    intro j
    have hε : (0 : ℝ≥0∞) < q ^ j := by
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ j := by positivity
      rw [← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2) j]
      exact ENNReal.ofReal_pos.mpr hpos
    have hcover : ∃ D : Set (Set (BondConfig d)),
        D.Countable ∧ D ⊆ measurableCylinders (fun _ : LatticeBond d => Bool) ∧
        P (⋃₀ D)ᶜ = 0 :=
      ⟨{Set.univ}, Set.countable_singleton _,
        Set.singleton_subset_iff.mpr (univ_mem_measurableCylinders _), by simp⟩
    rcases exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := P)
        (isSetRing_measurableCylinders (α := fun _ : LatticeBond d => Bool))
        hcover
        (generateFrom_measurableCylinders (α := fun _ : LatticeBond d => Bool)).symm
        hA hε with ⟨t, htC, ht_lt⟩
    rcases (mem_measurableCylinders t).mp htC with ⟨S, B, hBm, rfl⟩
    refine ⟨cylinder S B, S, hBm.cylinder, ht_lt, ?_⟩
    intro ω₁ ω₂ hEq
    have hres : S.restrict ω₁ = S.restrict ω₂ := by
      ext ⟨b, hb⟩
      exact hEq b hb
    simp only [mem_cylinder, hres]
  choose C S hCm hC_lt hC_dep using hcyl
  let Bad : ℕ → Finset (Site d) :=
    fun j => (F ×ˢ S j).image (fun p => p.1.1 - p.2.1)
  let R : ℕ → ℕ := fun j => (Bad j).card * (j + 1)
  let Q : ℕ → Finset (Site d) := fun j => box (d := d) (R j)
  let f : ℕ → BondConfig d → ℝ := fun j => (C j).indicator (fun _ => (1 : ℝ))
  let g : BondConfig d → ℝ := A.indicator (fun _ => (1 : ℝ))
  let a : ℕ → BondConfig d → ℝ :=
    fun j ω => ((Q j).card : ℝ)⁻¹ * ∑ z ∈ Q j, f j (shiftBond z ω)
  have hf_meas : ∀ j : ℕ, Measurable (f j) :=
    fun j => measurable_const.indicator (hCm j)
  have hg_meas : Measurable g := measurable_const.indicator hA
  have ha_meas : ∀ j : ℕ, Measurable (a j) := fun j =>
    measurable_const.mul
      (Finset.measurable_sum (Q j) fun z _ => (hf_meas j).comp (measurable_shiftBond z))
  let e : ℕ → BondConfig d → ℝ≥0∞ := fun j ω => ENNReal.ofReal |a j ω - g ω|
  have he_meas : ∀ j : ℕ, Measurable (e j) :=
    fun j => (continuous_abs.measurable.comp ((ha_meas j).sub hg_meas)).ennreal_ofReal
  have hfg_ind : ∀ (j : ℕ) (η : BondConfig d),
      ENNReal.ofReal |f j η - g η| = (C j ∆ A).indicator (fun _ => (1 : ℝ≥0∞)) η := by
    intro j η
    by_cases h1 : η ∈ C j <;> by_cases h2 : η ∈ A <;>
      simp [f, g, Set.mem_symmDiff, h1, h2]
  have hg_shift : ∀ (z : Site d) (ω : BondConfig d), g (shiftBond z ω) = g ω := by
    intro z ω
    have hmem : shiftBond z ω ∈ A ↔ ω ∈ A := by
      change ω ∈ shiftBond z ⁻¹' A ↔ ω ∈ A
      rw [hA_inv z]
    by_cases hωA : ω ∈ A
    · simp [g, hωA, hmem.mpr hωA]
    · have hnot : shiftBond z ω ∉ A := fun h => hωA (hmem.mp h)
      simp [g, hωA, hnot]
  have he_int : ∀ j : ℕ, ∫⁻ ω, e j ω ∂P ≤ q ^ j := by
    intro j
    have hn_pos : 0 < (Q j).card := by
      rw [card_box]
      positivity
    have hnR_pos : (0 : ℝ) < ((Q j).card : ℝ) := Nat.cast_pos.mpr hn_pos
    have hpoint : ∀ ω : BondConfig d,
        e j ω ≤ ENNReal.ofReal (((Q j).card : ℝ)⁻¹) *
          ∑ z ∈ Q j, (shiftBond z ⁻¹' (C j ∆ A)).indicator (1 : BondConfig d → ℝ≥0∞) ω := by
      intro ω
      have hdiff_eq : a j ω - g ω =
          ((Q j).card : ℝ)⁻¹ * ∑ z ∈ Q j, (f j (shiftBond z ω) - g (shiftBond z ω)) := by
        have hsum_g : ∑ z ∈ Q j, g (shiftBond z ω) = ((Q j).card : ℝ) * g ω := by
          simp [hg_shift]
        dsimp only [a]
        rw [Finset.sum_sub_distrib, hsum_g, mul_sub, ← mul_assoc,
          inv_mul_cancel₀ hnR_pos.ne', one_mul]
      have habs_le : |a j ω - g ω| ≤
          ((Q j).card : ℝ)⁻¹ * ∑ z ∈ Q j, |f j (shiftBond z ω) - g (shiftBond z ω)| := by
        rw [hdiff_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr hnR_pos.le)]
        exact mul_le_mul_of_nonneg_left
          (Finset.abs_sum_le_sum_abs _ (Q j))
          (inv_nonneg.mpr hnR_pos.le)
      calc e j ω
        _ ≤ ENNReal.ofReal (((Q j).card : ℝ)⁻¹ *
              ∑ z ∈ Q j, |f j (shiftBond z ω) - g (shiftBond z ω)|) :=
            ENNReal.ofReal_le_ofReal habs_le
        _ = ENNReal.ofReal (((Q j).card : ℝ)⁻¹) *
              ∑ z ∈ Q j, ENNReal.ofReal |f j (shiftBond z ω) - g (shiftBond z ω)| := by
            rw [ENNReal.ofReal_mul (inv_nonneg.mpr hnR_pos.le),
              ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
        _ = ENNReal.ofReal (((Q j).card : ℝ)⁻¹) *
              ∑ z ∈ Q j, (shiftBond z ⁻¹' (C j ∆ A)).indicator (1 : BondConfig d → ℝ≥0∞) ω := by
            congr 1
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [hfg_ind j (shiftBond z ω)]
            by_cases hz : shiftBond z ω ∈ C j ∆ A
            · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (Set.mem_preimage.mpr hz)]; rfl
            · rw [Set.indicator_of_notMem hz,
                Set.indicator_of_notMem (show ω ∉ shiftBond z ⁻¹' (C j ∆ A) from hz)]
    have hDz_meas : ∀ z : Site d, MeasurableSet (shiftBond z ⁻¹' (C j ∆ A)) :=
      fun z => ((hCm j).symmDiff hA).preimage (measurable_shiftBond z)
    calc ∫⁻ ω, e j ω ∂P
      _ ≤ ∫⁻ ω, ENNReal.ofReal (((Q j).card : ℝ)⁻¹) *
            ∑ z ∈ Q j, (shiftBond z ⁻¹' (C j ∆ A)).indicator (1 : BondConfig d → ℝ≥0∞) ω ∂P :=
          lintegral_mono hpoint
      _ = ENNReal.ofReal (((Q j).card : ℝ)⁻¹) *
            ∑ z ∈ Q j, ∫⁻ ω, (shiftBond z ⁻¹' (C j ∆ A)).indicator (1 : BondConfig d → ℝ≥0∞) ω ∂P := by
          rw [lintegral_const_mul _ (Finset.measurable_sum (Q j) fun z _ =>
            measurable_one.indicator (hDz_meas z)),
            lintegral_finsetSum (Q j) (fun z _ => measurable_one.indicator (hDz_meas z))]
      _ = ENNReal.ofReal (((Q j).card : ℝ)⁻¹) * (((Q j).card : ℝ≥0∞) * P (C j ∆ A)) := by
          congr 1
          have hterm : ∀ z ∈ Q j,
              ∫⁻ ω, (shiftBond z ⁻¹' (C j ∆ A)).indicator (1 : BondConfig d → ℝ≥0∞) ω ∂P =
              P (C j ∆ A) := by
            intro z _
            rw [lintegral_indicator_one (hDz_meas z),
              ← Measure.map_apply (measurable_shiftBond z) ((hCm j).symmDiff hA),
              hstat z]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      _ = P (C j ∆ A) := by
          rw [← mul_assoc]
          have hcancel : ENNReal.ofReal (((Q j).card : ℝ)⁻¹) * ((Q j).card : ℝ≥0∞) = 1 := by
            rw [← ENNReal.ofReal_natCast (Q j).card,
              ← ENNReal.ofReal_mul (inv_nonneg.mpr hnR_pos.le),
              inv_mul_cancel₀ hnR_pos.ne', ENNReal.ofReal_one]
          rw [hcancel, one_mul]
      _ ≤ q ^ j := (hC_lt j).le
  have hsum_lt_top : ∫⁻ ω, (∑' j : ℕ, e j ω) ∂P < ⊤ := by
    rw [lintegral_tsum (fun j => (he_meas j).aemeasurable)]
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum he_int) ?_
    exact tsum_geometric_lt_top.mpr hq_lt_one
  have hae_fin : ∀ᵐ ω ∂P, (∑' j : ℕ, e j ω) < ⊤ :=
    ae_lt_top (Measurable.tsum he_meas) hsum_lt_top.ne
  let N : Set (BondConfig d) :=
    {ω | ¬ Tendsto (fun j => |a j ω - g ω|) atTop (nhds (0 : ℝ))}
  have hN_meas : MeasurableSet N :=
    (measurableSet_tendsto (nhds (0 : ℝ))
      (fun j => continuous_abs.measurable.comp ((ha_meas j).sub hg_meas))).compl
  have hae_not_N : ∀ᵐ ω ∂P, ω ∉ N := by
    filter_upwards [hae_fin] with ω hω
    simp only [N, Set.mem_ofPred_eq, Classical.not_not]
    have ht0 : Tendsto (fun j => e j ω) atTop (nhds 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
    have htR : Tendsto ((ENNReal.toReal) ∘ (fun j => e j ω)) atTop (nhds (0 : ℝ≥0∞).toReal) :=
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht0
    simpa only [Function.comp_def, e, ENNReal.toReal_zero,
      ENNReal.toReal_ofReal (abs_nonneg _)] using htR
  have hPN : P N = 0 := by
    have h0 := ae_iff.mp hae_not_N
    convert h0 using 2
    ext ω
    simp
  have hPFN : P (openBonds F ⁻¹' N) = 0 := hopen F N hN_meas hPN
  have hae_FN : ∀ᵐ ω ∂P, openBonds F ω ∉ N := by
    rw [ae_iff]
    convert hPFN using 2
    ext ω
    simp
  have hpert : ∀ (ω : BondConfig d) (j : ℕ),
      |a j (openBonds F ω) - a j ω| ≤ 1 / ((j : ℝ) + 1) := by
    intro ω j
    have hn_pos : 0 < (Q j).card := by
      rw [card_box]
      positivity
    have hnR_pos : (0 : ℝ) < ((Q j).card : ℝ) := Nat.cast_pos.mpr hn_pos
    have hterm : ∀ z ∈ Q j,
        |f j (shiftBond z (openBonds F ω)) - f j (shiftBond z ω)| ≤
          if z ∈ Bad j then (1 : ℝ) else 0 := by
      intro z _
      by_cases hz : z ∈ Bad j
      · simp only [hz, ↓reduceIte, f, Set.indicator]
        split_ifs <;> norm_num
      · simp only [hz, ↓reduceIte]
        have heq_C : shiftBond z (openBonds F ω) ∈ C j ↔ shiftBond z ω ∈ C j := by
          refine hC_dep j _ _ fun b hb => ?_
          have hnotF : (b.1 + z, b.2) ∉ F := by
            intro hbF
            apply hz
            refine Finset.mem_image.mpr ⟨((b.1 + z, b.2), b), Finset.mem_product.mpr ⟨hbF, hb⟩, ?_⟩
            dsimp
            abel
          simp [shiftBond, openBonds, hnotF]
        have heq_f : f j (shiftBond z (openBonds F ω)) = f j (shiftBond z ω) := by
          by_cases hmem : shiftBond z ω ∈ C j
          · simp [f, hmem, heq_C.mpr hmem]
          · have hnot : shiftBond z (openBonds F ω) ∉ C j := fun h => hmem (heq_C.mp h)
            simp [f, hmem, hnot]
        rw [heq_f, sub_self, abs_zero]
    have hsum_le : ∑ z ∈ Q j, |f j (shiftBond z (openBonds F ω)) - f j (shiftBond z ω)| ≤
        ((Bad j).card : ℝ) := by
      calc ∑ z ∈ Q j, |f j (shiftBond z (openBonds F ω)) - f j (shiftBond z ω)|
        _ ≤ ∑ z ∈ Q j, (if z ∈ Bad j then (1 : ℝ) else 0) :=
            Finset.sum_le_sum hterm
        _ = (((Q j).filter (fun z => z ∈ Bad j)).card : ℝ) := by
            rw [Finset.sum_boole]
        _ ≤ ((Bad j).card : ℝ) := by
            exact Nat.cast_le.mpr (Finset.card_le_card (fun z hz => (Finset.mem_filter.mp hz).2))
    have hdiff_a : a j (openBonds F ω) - a j ω =
        ((Q j).card : ℝ)⁻¹ *
          ∑ z ∈ Q j, (f j (shiftBond z (openBonds F ω)) - f j (shiftBond z ω)) := by
      dsimp only [a]
      rw [← mul_sub, Finset.sum_sub_distrib]
    have hQ_ge : (Bad j).card * (j + 1) ≤ (Q j).card := by
      calc (Bad j).card * (j + 1)
        _ = R j := rfl
        _ ≤ 2 * R j + 1 := by omega
        _ = (2 * R j + 1) ^ 1 := (pow_one _).symm
        _ ≤ (2 * R j + 1) ^ d := Nat.pow_le_pow_right (by omega) hd
        _ = (Q j).card := (card_box (R j)).symm
    calc |a j (openBonds F ω) - a j ω|
      _ ≤ ((Q j).card : ℝ)⁻¹ *
            ∑ z ∈ Q j, |f j (shiftBond z (openBonds F ω)) - f j (shiftBond z ω)| := by
          rw [hdiff_a, abs_mul, abs_of_nonneg (inv_nonneg.mpr hnR_pos.le)]
          exact mul_le_mul_of_nonneg_left
            (Finset.abs_sum_le_sum_abs _ (Q j))
            (inv_nonneg.mpr hnR_pos.le)
      _ ≤ ((Q j).card : ℝ)⁻¹ * ((Bad j).card : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hnR_pos.le)
      _ = ((Bad j).card : ℝ) / ((Q j).card : ℝ) := by ring
      _ ≤ 1 / ((j : ℝ) + 1) := by
          rw [div_le_div_iff₀ hnR_pos (by positivity)]
          have hcast : ((Bad j).card : ℝ) * ((j : ℝ) + 1) ≤ ((Q j).card : ℝ) := by
            exact_mod_cast hQ_ge
          linarith
  filter_upwards [hae_not_N, hae_FN] with ω hω1 hω2
  simp only [N, Set.mem_setOf_eq, Classical.not_not] at hω1 hω2
  have hlim : Tendsto
      (fun j : ℕ => |a j (openBonds F ω) - g (openBonds F ω)| +
        (1 / ((j : ℝ) + 1) + |a j ω - g ω|))
      atTop (nhds 0) := by
    simpa using hω2.add ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).add hω1)
  have hbound : ∀ j : ℕ, |g (openBonds F ω) - g ω| ≤
      |a j (openBonds F ω) - g (openBonds F ω)| + (1 / ((j : ℝ) + 1) + |a j ω - g ω|) := by
    intro j
    have htri : |g (openBonds F ω) - g ω| ≤
        |a j (openBonds F ω) - g (openBonds F ω)| +
          (|a j (openBonds F ω) - a j ω| + |a j ω - g ω|) := by
      have hsplit : g (openBonds F ω) - g ω =
          -(a j (openBonds F ω) - g (openBonds F ω)) +
            ((a j (openBonds F ω) - a j ω) + (a j ω - g ω)) := by ring
      rw [hsplit]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
      exact add_le_add le_rfl (abs_add_le _ _)
    linarith [htri, hpert ω j]
  have hle_zero : |g (openBonds F ω) - g ω| ≤ 0 := ge_of_tendsto' hlim hbound
  have heq_g : g (openBonds F ω) = g ω :=
    sub_eq_zero.mp (abs_nonpos_iff.mp hle_zero)
  by_cases h1 : openBonds F ω ∈ A <;> by_cases h2 : ω ∈ A <;>
    simp [g, h1, h2] at heq_g ⊢

/-! ### Events of `≥ 2`, `≥ 3`, and `= 2` Infinite Clusters -/

private def AtLeastTwo (d : ℕ) : Set (BondConfig d) :=
  {ω | ∃ x₁ x₂ : Site d,
    InInfiniteCluster ω x₁ ∧ InInfiniteCluster ω x₂ ∧
    ¬ (openBondGraph ω).Reachable x₁ x₂}

private def AtLeastThree (d : ℕ) : Set (BondConfig d) :=
  {ω | ∃ x₁ x₂ x₃ : Site d,
    InInfiniteCluster ω x₁ ∧ InInfiniteCluster ω x₂ ∧ InInfiniteCluster ω x₃ ∧
    ¬ (openBondGraph ω).Reachable x₁ x₂ ∧
    ¬ (openBondGraph ω).Reachable x₁ x₃ ∧
    ¬ (openBondGraph ω).Reachable x₂ x₃}

private def ExactlyTwo (d : ℕ) : Set (BondConfig d) :=
  AtLeastTwo d \ AtLeastThree d

private lemma measurableSet_atLeastTwo (d : ℕ) : MeasurableSet (AtLeastTwo d) :=
  measurableSet_exists fun x₁ =>
    measurableSet_exists fun x₂ =>
      measurableSet_and (measurableSet_inInfiniteCluster x₁)
        (measurableSet_and (measurableSet_inInfiniteCluster x₂)
          (measurableSet_not (measurableSet_openBondGraph_reachable x₁ x₂)))

private lemma measurableSet_atLeastThree (d : ℕ) : MeasurableSet (AtLeastThree d) :=
  measurableSet_exists fun x₁ =>
    measurableSet_exists fun x₂ =>
      measurableSet_exists fun x₃ =>
        measurableSet_and (measurableSet_inInfiniteCluster x₁)
          (measurableSet_and (measurableSet_inInfiniteCluster x₂)
            (measurableSet_and (measurableSet_inInfiniteCluster x₃)
              (measurableSet_and (measurableSet_not (measurableSet_openBondGraph_reachable x₁ x₂))
                (measurableSet_and (measurableSet_not (measurableSet_openBondGraph_reachable x₁ x₃))
                  (measurableSet_not (measurableSet_openBondGraph_reachable x₂ x₃))))))

private lemma measurableSet_exactlyTwo (d : ℕ) : MeasurableSet (ExactlyTwo d) :=
  (measurableSet_atLeastTwo d).diff (measurableSet_atLeastThree d)

private lemma preimage_shiftBond_atLeastTwo {d : ℕ} (z : Site d) :
    shiftBond z ⁻¹' AtLeastTwo d = AtLeastTwo d := by
  ext ω
  simp only [Set.mem_preimage, AtLeastTwo, Set.mem_setOf_eq]
  constructor
  · rintro ⟨x₁, x₂, h1, h2, h12⟩
    exact ⟨x₁ + z, x₂ + z,
      (inInfiniteCluster_shiftBond z ω x₁).mp h1,
      (inInfiniteCluster_shiftBond z ω x₂).mp h2,
      fun hr => h12 ((openBondGraph_shiftBond_reachable z ω x₁ x₂).mpr hr)⟩
  · rintro ⟨x₁, x₂, h1, h2, h12⟩
    refine ⟨x₁ - z, x₂ - z, ?_, ?_, ?_⟩
    · rw [inInfiniteCluster_shiftBond]
      have hx : (x₁ - z) + z = x₁ := by abel
      rwa [hx]
    · rw [inInfiniteCluster_shiftBond]
      have hx : (x₂ - z) + z = x₂ := by abel
      rwa [hx]
    · intro hr
      apply h12
      have hr' := (openBondGraph_shiftBond_reachable z ω (x₁ - z) (x₂ - z)).mp hr
      have hx₁ : (x₁ - z) + z = x₁ := by abel
      have hx₂ : (x₂ - z) + z = x₂ := by abel
      rwa [hx₁, hx₂] at hr'

private lemma preimage_shiftBond_atLeastThree {d : ℕ} (z : Site d) :
    shiftBond z ⁻¹' AtLeastThree d = AtLeastThree d := by
  ext ω
  simp only [Set.mem_preimage, AtLeastThree, Set.mem_setOf_eq]
  constructor
  · rintro ⟨x₁, x₂, x₃, h1, h2, h3, h12, h13, h23⟩
    exact ⟨x₁ + z, x₂ + z, x₃ + z,
      (inInfiniteCluster_shiftBond z ω x₁).mp h1,
      (inInfiniteCluster_shiftBond z ω x₂).mp h2,
      (inInfiniteCluster_shiftBond z ω x₃).mp h3,
      fun hr => h12 ((openBondGraph_shiftBond_reachable z ω x₁ x₂).mpr hr),
      fun hr => h13 ((openBondGraph_shiftBond_reachable z ω x₁ x₃).mpr hr),
      fun hr => h23 ((openBondGraph_shiftBond_reachable z ω x₂ x₃).mpr hr)⟩
  · rintro ⟨x₁, x₂, x₃, h1, h2, h3, h12, h13, h23⟩
    have hx₁ : (x₁ - z) + z = x₁ := by abel
    have hx₂ : (x₂ - z) + z = x₂ := by abel
    have hx₃ : (x₃ - z) + z = x₃ := by abel
    refine ⟨x₁ - z, x₂ - z, x₃ - z, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [inInfiniteCluster_shiftBond, hx₁]; exact h1
    · rw [inInfiniteCluster_shiftBond, hx₂]; exact h2
    · rw [inInfiniteCluster_shiftBond, hx₃]; exact h3
    · intro hr
      have hr' := (openBondGraph_shiftBond_reachable z ω (x₁ - z) (x₂ - z)).mp hr
      rw [hx₁, hx₂] at hr'; exact h12 hr'
    · intro hr
      have hr' := (openBondGraph_shiftBond_reachable z ω (x₁ - z) (x₃ - z)).mp hr
      rw [hx₁, hx₃] at hr'; exact h13 hr'
    · intro hr
      have hr' := (openBondGraph_shiftBond_reachable z ω (x₂ - z) (x₃ - z)).mp hr
      rw [hx₂, hx₃] at hr'; exact h23 hr'

private lemma preimage_shiftBond_exactlyTwo {d : ℕ} (z : Site d) :
    shiftBond z ⁻¹' ExactlyTwo d = ExactlyTwo d := by
  simp only [ExactlyTwo, Set.preimage_diff,
    preimage_shiftBond_atLeastTwo, preimage_shiftBond_atLeastThree]

/-! ### Step 2: Exclude Exactly Two Infinite Clusters -/

private lemma reachable_of_openBonds_internalBonds_disjoint {d : ℕ} {Λ : Finset (Site d)}
    {ω : BondConfig d} {y v : Site d}
    (hdisj : ∀ u ∈ Λ, ¬ (openBondGraph (openBonds (internalBonds Λ) ω)).Reachable y u)
    (hr : (openBondGraph (openBonds (internalBonds Λ) ω)).Reachable y v) :
    (openBondGraph ω).Reachable y v := by
  rcases hr with ⟨p⟩
  revert hdisj
  induction p with
  | nil =>
    intro _
    exact .rfl
  | @cons a b c hadj _ ih =>
    intro hdisj
    have ha_not : a ∉ Λ := fun ha => hdisj a ha .rfl
    have hadj_ω : (openBondGraph ω).Adj a b :=
      adj_of_openBonds_internalBonds_notMem (Or.inl ha_not) hadj
    exact hadj_ω.reachable.trans (ih fun u hu hbu => hdisj u hu (hadj.reachable.trans hbu))

private lemma measure_exactlyTwo_eq_zero {d : ℕ} (hd : 1 ≤ d)
    (P : Measure (BondConfig d)) [IsProbabilityMeasure P]
    (hstat : ∀ z : Site d, P.map (shiftBond z) = P)
    (hopen : ∀ (F : Finset (LatticeBond d)) (N : Set (BondConfig d)),
      MeasurableSet N → P N = 0 → P (openBonds F ⁻¹' N) = 0) :
    P (ExactlyTwo d) = 0 := by
  let M : ℕ → Set (BondConfig d) := fun r =>
    {ω | ω ∈ ExactlyTwo d ∧
      ∃ x₁ ∈ box (d := d) r, ∃ x₂ ∈ box (d := d) r,
        InInfiniteCluster ω x₁ ∧ InInfiniteCluster ω x₂ ∧
        ¬ (openBondGraph ω).Reachable x₁ x₂}
  have hcover : ExactlyTwo d ⊆ ⋃ r : ℕ, M r := by
    intro ω hω
    rcases hω.1 with ⟨x₁, x₂, h1, h2, h12⟩
    let r := max (linfNorm x₁) (linfNorm x₂)
    refine Set.mem_iUnion.mpr ⟨r, hω, x₁, ?_, x₂, ?_, h1, h2, h12⟩
    · rw [mem_box_iff_linfNorm_le]; exact le_max_left _ _
    · rw [mem_box_iff_linfNorm_le]; exact le_max_right _ _
  have hMr_zero : ∀ r : ℕ, P (M r) = 0 := by
    intro r
    let F := internalBonds (box (d := d) r)
    have hae := ae_openBonds_mem_iff hd P hstat hopen F
      (ExactlyTwo d) (measurableSet_exactlyTwo d) preimage_shiftBond_exactlyTwo
    have hdisj_ae : M r ⊆ {ω | ¬ (openBonds F ω ∈ ExactlyTwo d ↔ ω ∈ ExactlyTwo d)} := by
      intro ω ⟨hωE, x₁, hx₁, x₂, hx₂, hinf₁, hinf₂, hnot₁₂⟩
      let ω' := openBonds F ω
      have hbox_conn : ∀ u ∈ box (d := d) r, ∀ v ∈ box (d := d) r,
          (openBondGraph ω').Reachable u v := by
        intro u hu v hv
        exact ((isConnectedBlock_openBonds_box r ω).2 u hu v hv).mono
          (restrictSet_le _ _)
      have hall_x₁ : ∀ y : Site d, InInfiniteCluster ω' y →
          (openBondGraph ω').Reachable x₁ y := by
        intro y hy'
        by_cases hhit : ∃ u ∈ box (d := d) r, (openBondGraph ω').Reachable y u
        · rcases hhit with ⟨u, hu, hyu⟩
          exact (hbox_conn x₁ hx₁ u hu).trans hyu.symm
        · push_neg at hhit
          have hsub : openCluster ω' y ⊆ openCluster ω y :=
            fun v hv => reachable_of_openBonds_internalBonds_disjoint hhit hv
          have hy_ω : InInfiniteCluster ω y := hy'.mono hsub
          have hor : (openBondGraph ω).Reachable x₁ y ∨ (openBondGraph ω).Reachable x₂ y := by
            by_contra! hneither
            exact hωE.2 ⟨x₁, x₂, y, hinf₁, hinf₂, hy_ω, hnot₁₂, hneither.1, hneither.2⟩
          rcases hor with h1y | h2y
          · exact h1y.mono (openBondGraph_mono_openBonds F ω)
          · exact (hbox_conn x₁ hx₁ x₂ hx₂).trans (h2y.mono (openBondGraph_mono_openBonds F ω))
      have hnot_A2 : ω' ∉ AtLeastTwo d := by
        rintro ⟨y₁, y₂, hy₁, hy₂, hny⟩
        exact hny ((hall_x₁ y₁ hy₁).symm.trans (hall_x₁ y₂ hy₂))
      have hnot_E2 : ω' ∉ ExactlyTwo d := fun h => hnot_A2 h.1
      intro hiff
      exact hnot_E2 (hiff.mpr hωE)
    exact measure_mono_null hdisj_ae (ae_iff.mp hae)
  exact measure_mono_null hcover (measure_iUnion_null hMr_zero)

/-! ### Step 3: Exclude Three or More Infinite Clusters via Trifurcation Counting -/

private def Trif {d : ℕ} (r : ℕ) (z : Site d) : Set (BondConfig d) :=
  {ω | IsConnectedBlock (openBondGraph ω) (shiftedBox z r) ∧
    ∃ w₁ w₂ w₃ : Site d,
      w₁ ∉ shiftedBox z r ∧ w₂ ∉ shiftedBox z r ∧ w₃ ∉ shiftedBox z r ∧
      (∃ u ∈ shiftedBox z r, (openBondGraph ω).Adj u w₁) ∧
      (∃ u ∈ shiftedBox z r, (openBondGraph ω).Adj u w₂) ∧
      (∃ u ∈ shiftedBox z r, (openBondGraph ω).Adj u w₃) ∧
      {y : Site d | (deleteSet (openBondGraph ω) (shiftedBox z r)).Reachable w₁ y}.Infinite ∧
      {y : Site d | (deleteSet (openBondGraph ω) (shiftedBox z r)).Reachable w₂ y}.Infinite ∧
      {y : Site d | (deleteSet (openBondGraph ω) (shiftedBox z r)).Reachable w₃ y}.Infinite ∧
      ¬ (deleteSet (openBondGraph ω) (shiftedBox z r)).Reachable w₁ w₂ ∧
      ¬ (deleteSet (openBondGraph ω) (shiftedBox z r)).Reachable w₁ w₃ ∧
      ¬ (deleteSet (openBondGraph ω) (shiftedBox z r)).Reachable w₂ w₃}

private lemma measurableSet_trif {d : ℕ} (r : ℕ) (z : Site d) :
    MeasurableSet (Trif r z) := by
  let Λ := shiftedBox z r
  have hconn : MeasurableSet {ω : BondConfig d | IsConnectedBlock (openBondGraph ω) Λ} :=
    measurableSet_and (MeasurableSet.const Λ.Nonempty)
      (measurableSet_forall fun u =>
        measurableSet_imp (MeasurableSet.const (u ∈ Λ))
          (measurableSet_forall fun v =>
            measurableSet_imp (MeasurableSet.const (v ∈ Λ))
              (measurableSet_reachable_of_adj
                (fun ω => restrictSet (openBondGraph ω) Λ)
                (measurableSet_restrictSet_adj Λ) u v)))
  have hadjΛ : ∀ w : Site d,
      MeasurableSet {ω : BondConfig d | ∃ u ∈ Λ, (openBondGraph ω).Adj u w} :=
    fun w => measurableSet_exists fun u =>
      measurableSet_and (MeasurableSet.const (u ∈ Λ)) (measurableSet_openBondGraph_adj u w)
  have hinfΛ : ∀ w : Site d,
      MeasurableSet {ω : BondConfig d |
        {y : Site d | (deleteSet (openBondGraph ω) Λ).Reachable w y}.Infinite} :=
    fun w => measurableSet_infinite_reachable_of_adj
      (fun ω => deleteSet (openBondGraph ω) Λ) (measurableSet_deleteSet_adj Λ) w
  have hdel_reach : ∀ w₁ w₂ : Site d,
      MeasurableSet {ω : BondConfig d | (deleteSet (openBondGraph ω) Λ).Reachable w₁ w₂} :=
    fun w₁ w₂ => measurableSet_reachable_of_adj
      (fun ω => deleteSet (openBondGraph ω) Λ) (measurableSet_deleteSet_adj Λ) w₁ w₂
  exact measurableSet_and hconn
    (measurableSet_exists fun w₁ =>
      measurableSet_exists fun w₂ =>
        measurableSet_exists fun w₃ =>
          measurableSet_and (MeasurableSet.const (w₁ ∉ Λ))
            (measurableSet_and (MeasurableSet.const (w₂ ∉ Λ))
              (measurableSet_and (MeasurableSet.const (w₃ ∉ Λ))
                (measurableSet_and (hadjΛ w₁)
                  (measurableSet_and (hadjΛ w₂)
                    (measurableSet_and (hadjΛ w₃)
                      (measurableSet_and (hinfΛ w₁)
                        (measurableSet_and (hinfΛ w₂)
                          (measurableSet_and (hinfΛ w₃)
                            (measurableSet_and (measurableSet_not (hdel_reach w₁ w₂))
                              (measurableSet_and (measurableSet_not (hdel_reach w₁ w₃))
                                (measurableSet_not (hdel_reach w₂ w₃)))))))))))))

private lemma preimage_shiftBond_trif_zero {d : ℕ} (r : ℕ) (z : Site d) :
    shiftBond z ⁻¹' Trif r (0 : Site d) = Trif r z := by
  ext ω
  simp only [Set.mem_preimage, Trif, Set.mem_setOf_eq, shiftedBox_zero]
  have hconn_iff : IsConnectedBlock (openBondGraph (shiftBond z ω)) (box (d := d) r) ↔
      IsConnectedBlock (openBondGraph ω) (shiftedBox z r) := by
    constructor
    · intro ⟨_, h⟩
      refine ⟨shiftedBox_nonempty z r, fun u hu v hv => ?_⟩
      have hu' : u - z ∈ box (d := d) r := mem_shiftedBox_iff.mp hu
      have hv' : v - z ∈ box (d := d) r := mem_shiftedBox_iff.mp hv
      have hr := (restrictSet_shiftBond_reachable z r ω (u - z) (v - z)).mp (h _ hu' _ hv')
      have h1 : (u - z) + z = u := by abel
      have h2 : (v - z) + z = v := by abel
      rwa [h1, h2] at hr
    · intro ⟨_, h⟩
      refine ⟨box_nonempty r, fun u hu v hv => ?_⟩
      exact (restrictSet_shiftBond_reachable z r ω u v).mpr
        (h (u + z) (add_mem_shiftedBox_iff.mpr hu) (v + z) (add_mem_shiftedBox_iff.mpr hv))
  have hinf_iff : ∀ w : Site d,
      {y : Site d | (deleteSet (openBondGraph (shiftBond z ω)) (box (d := d) r)).Reachable w y}.Infinite ↔
      {y : Site d | (deleteSet (openBondGraph ω) (shiftedBox z r)).Reachable (w + z) y}.Infinite := by
    intro w
    have hpre : {y : Site d |
        (deleteSet (openBondGraph (shiftBond z ω)) (box (d := d) r)).Reachable w y} =
        (fun y : Site d => y + z) ⁻¹'
          {y : Site d | (deleteSet (openBondGraph ω) (shiftedBox z r)).Reachable (w + z) y} := by
      ext y
      exact deleteSet_shiftBond_reachable z r ω w y
    rw [hpre, infinite_preimage_addRight]
  constructor
  · rintro ⟨hconn, w₁, w₂, w₃, hw₁, hw₂, hw₃, ⟨u₁, hu₁, hadj₁⟩, ⟨u₂, hu₂, hadj₂⟩,
        ⟨u₃, hu₃, hadj₃⟩, hinf₁, hinf₂, hinf₃, h12, h13, h23⟩
    refine ⟨hconn_iff.mp hconn, w₁ + z, w₂ + z, w₃ + z,
      fun h => hw₁ (add_mem_shiftedBox_iff.mp h),
      fun h => hw₂ (add_mem_shiftedBox_iff.mp h),
      fun h => hw₃ (add_mem_shiftedBox_iff.mp h),
      ⟨u₁ + z, add_mem_shiftedBox_iff.mpr hu₁, (openBondGraph_shiftBond_adj z ω _ _).mp hadj₁⟩,
      ⟨u₂ + z, add_mem_shiftedBox_iff.mpr hu₂, (openBondGraph_shiftBond_adj z ω _ _).mp hadj₂⟩,
      ⟨u₃ + z, add_mem_shiftedBox_iff.mpr hu₃, (openBondGraph_shiftBond_adj z ω _ _).mp hadj₃⟩,
      (hinf_iff w₁).mp hinf₁,
      (hinf_iff w₂).mp hinf₂,
      (hinf_iff w₃).mp hinf₃,
      fun hr => h12 ((deleteSet_shiftBond_reachable z r ω w₁ w₂).mpr hr),
      fun hr => h13 ((deleteSet_shiftBond_reachable z r ω w₁ w₃).mpr hr),
      fun hr => h23 ((deleteSet_shiftBond_reachable z r ω w₂ w₃).mpr hr)⟩
  · rintro ⟨hconn, w₁, w₂, w₃, hw₁, hw₂, hw₃, ⟨u₁, hu₁, hadj₁⟩, ⟨u₂, hu₂, hadj₂⟩,
        ⟨u₃, hu₃, hadj₃⟩, hinf₁, hinf₂, hinf₃, h12, h13, h23⟩
    have hzw₁ : (w₁ - z) + z = w₁ := by abel
    have hzw₂ : (w₂ - z) + z = w₂ := by abel
    have hzw₃ : (w₃ - z) + z = w₃ := by abel
    have hzu₁ : (u₁ - z) + z = u₁ := by abel
    have hzu₂ : (u₂ - z) + z = u₂ := by abel
    have hzu₃ : (u₃ - z) + z = u₃ := by abel
    refine ⟨hconn_iff.mpr hconn, w₁ - z, w₂ - z, w₃ - z,
      fun h => hw₁ (mem_shiftedBox_iff.mpr h),
      fun h => hw₂ (mem_shiftedBox_iff.mpr h),
      fun h => hw₃ (mem_shiftedBox_iff.mpr h),
      ⟨u₁ - z, mem_shiftedBox_iff.mp hu₁,
        (openBondGraph_shiftBond_adj z ω _ _).mpr (by rwa [hzu₁, hzw₁])⟩,
      ⟨u₂ - z, mem_shiftedBox_iff.mp hu₂,
        (openBondGraph_shiftBond_adj z ω _ _).mpr (by rwa [hzu₂, hzw₂])⟩,
      ⟨u₃ - z, mem_shiftedBox_iff.mp hu₃,
        (openBondGraph_shiftBond_adj z ω _ _).mpr (by rwa [hzu₃, hzw₃])⟩,
      (hinf_iff (w₁ - z)).mpr (by rwa [hzw₁]),
      (hinf_iff (w₂ - z)).mpr (by rwa [hzw₂]),
      (hinf_iff (w₃ - z)).mpr (by rwa [hzw₃]),
      fun hr => h12 (by
        have hr' := (deleteSet_shiftBond_reachable z r ω (w₁ - z) (w₂ - z)).mp hr
        rwa [hzw₁, hzw₂] at hr'),
      fun hr => h13 (by
        have hr' := (deleteSet_shiftBond_reachable z r ω (w₁ - z) (w₃ - z)).mp hr
        rwa [hzw₁, hzw₃] at hr'),
      fun hr => h23 (by
        have hr' := (deleteSet_shiftBond_reachable z r ω (w₂ - z) (w₃ - z)).mp hr
        rwa [hzw₂, hzw₃] at hr')⟩

private def boxGraph {d : ℕ} (L : ℕ) (ω : BondConfig d) : SimpleGraph ↥(box (d := d) L) where
  Adj u v := (openBondGraph ω).Adj u.1 v.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => (openBondGraph ω).ne_of_adj h rfl⟩

private lemma walk_hit_boundary_aux {d L_in : ℕ} {Λ : Finset (Site d)} {ω : BondConfig d}
    {w y : Site d} (p : (deleteSet (openBondGraph ω) Λ).Walk w y)
    (hw_box : w ∈ box (d := d) (L_in + 1)) (hy_out : y ∉ box (d := d) L_in) :
    ∃ x : ↥(box (d := d) (L_in + 1)),
      x.1 ∉ box (d := d) L_in ∧
      (boxGraph (L_in + 1) ω).Reachable ⟨w, hw_box⟩ x ∧
      (deleteSet (openBondGraph ω) Λ).Reachable w x.1 := by
  induction p with
  | nil =>
    exact ⟨⟨_, hw_box⟩, hy_out, .rfl, .rfl⟩
  | @cons a z b hadj _ ih =>
    by_cases ha_in : a ∈ box (d := d) L_in
    · have hz_box : z ∈ box (d := d) (L_in + 1) := adj_mem_box_succ ha_in hadj.2.2
      rcases ih hz_box hy_out with ⟨x, hx_out, hGx, hdelx⟩
      have hadj_box : (boxGraph (L_in + 1) ω).Adj ⟨a, hw_box⟩ ⟨z, hz_box⟩ := hadj.2.2
      exact ⟨x, hx_out, hadj_box.reachable.trans hGx, hadj.reachable.trans hdelx⟩
    · exact ⟨⟨a, hw_box⟩, ha_in, .rfl, .rfl⟩

private lemma real_pow_sub_pow_le {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    ∀ d : ℕ, a ^ d - b ^ d ≤ (d : ℝ) * (a - b) * a ^ (d - 1)
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
    have ih : a ^ (k + 1) - b ^ (k + 1) ≤ ((k + 1 : ℕ) : ℝ) * (a - b) * a ^ k :=
      real_pow_sub_pow_le hb hba (k + 1)
    change a ^ (k + 2) - b ^ (k + 2) ≤ ((k + 2 : ℕ) : ℝ) * (a - b) * a ^ (k + 1)
    have ha : 0 ≤ a := hb.trans hba
    have hpow_le : b ^ (k + 1) ≤ a ^ (k + 1) := pow_le_pow_left₀ hb hba (k + 1)
    have hsplit : a ^ (k + 2) - b ^ (k + 2) =
        (a - b) * a ^ (k + 1) + b * (a ^ (k + 1) - b ^ (k + 1)) := by ring
    have hmul1 : b * (a ^ (k + 1) - b ^ (k + 1)) ≤ a * (a ^ (k + 1) - b ^ (k + 1)) :=
      mul_le_mul_of_nonneg_right hba (sub_nonneg.mpr hpow_le)
    have hmul2 : a * (a ^ (k + 1) - b ^ (k + 1)) ≤
        a * (((k + 1 : ℕ) : ℝ) * (a - b) * a ^ k) :=
      mul_le_mul_of_nonneg_left ih ha
    calc a ^ (k + 2) - b ^ (k + 2)
      _ = (a - b) * a ^ (k + 1) + b * (a ^ (k + 1) - b ^ (k + 1)) := hsplit
      _ ≤ (a - b) * a ^ (k + 1) + a * (((k + 1 : ℕ) : ℝ) * (a - b) * a ^ k) := by
          linarith [hmul1, hmul2]
      _ = ((k + 2 : ℕ) : ℝ) * (a - b) * a ^ (k + 1) := by
          push_cast
          ring

private lemma measure_trif_zero_eq_zero {d : ℕ} (hd : 2 ≤ d)
    (P : Measure (BondConfig d)) [IsProbabilityMeasure P]
    (hstat : ∀ z : Site d, P.map (shiftBond z) = P)
    (r : ℕ) :
    P (Trif (d := d) r 0) = 0 := by
  by_contra hP_ne
  have htrif_stat : ∀ z : Site d, P (Trif r z) = P (Trif r 0) := by
    intro z
    rw [← preimage_shiftBond_trif_zero r z,
      ← Measure.map_apply (measurable_shiftBond z) (measurableSet_trif r 0),
      hstat z]
  let p₀ : ℝ := (P (Trif (d := d) r 0)).toReal
  have hp₀_pos : 0 < p₀ := ENNReal.toReal_pos hP_ne (measure_ne_top P _)
  let center : Site d → Site d := fun c i => ((2 * (r : ℤ) + 1) * c i)
  have hdisj_shifted : ∀ {c₁ c₂ : Site d}, c₁ ≠ c₂ →
      Disjoint (shiftedBox (center c₁) r) (shiftedBox (center c₂) r) := by
    intro c₁ c₂ hne
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    rcases Function.ne_iff.mp hne with ⟨i, hi⟩
    have h1 := (mem_box_iff.mp (mem_shiftedBox_iff.mp hy₁)) i
    have h2 := (mem_box_iff.mp (mem_shiftedBox_iff.mp hy₂)) i
    simp only [Pi.sub_apply, center] at h1 h2
    have hgap : c₁ i + 1 ≤ c₂ i ∨ c₂ i + 1 ≤ c₁ i := by omega
    rcases hgap with hle | hle
    · have hm : (2 * (r : ℤ) + 1) * (c₁ i + 1) ≤ (2 * (r : ℤ) + 1) * c₂ i :=
        mul_le_mul_of_nonneg_left hle (by positivity)
      linarith
    · have hm : (2 * (r : ℤ) + 1) * (c₂ i + 1) ≤ (2 * (r : ℤ) + 1) * c₁ i :=
        mul_le_mul_of_nonneg_left hle (by positivity)
      linarith
  have hbound_K : ∀ K : ℕ,
      ((2 * (K : ℝ) + 1) * p₀) ≤ 2 * (d : ℝ) * (2 * (r : ℝ) + 3) ^ (d - 1) := by
    intro K
    let L_in : ℕ := (2 * r + 1) * K + r
    let B : Finset ↥(box (d := d) (L_in + 1)) :=
      Finset.univ.filter (fun x => x.1 ∉ box (d := d) L_in)
    have hsub_Lin : ∀ c ∈ box (d := d) K,
        shiftedBox (center c) r ⊆ box (d := d) L_in := by
      intro c hc y hy
      rw [mem_box_iff] at hc ⊢
      have hy' := mem_box_iff.mp (mem_shiftedBox_iff.mp hy)
      intro i
      have hci := hc i
      have hyi := hy' i
      simp only [Pi.sub_apply, center] at hyi
      have hm1 : -((2 * (r : ℤ) + 1) * (K : ℤ)) ≤ (2 * (r : ℤ) + 1) * c i := by
        nlinarith [hci.1]
      have hm2 : (2 * (r : ℤ) + 1) * c i ≤ (2 * (r : ℤ) + 1) * (K : ℤ) := by
        nlinarith [hci.2]
      have hLcast : (L_in : ℤ) = (2 * (r : ℤ) + 1) * (K : ℤ) + (r : ℤ) := by
        simp [L_in]
      rw [hLcast]
      omega
    let blockOf : Site d → Finset ↥(box (d := d) (L_in + 1)) :=
      fun c => Finset.univ.filter (fun x => x.1 ∈ shiftedBox (center c) r)
    have hcenter_mem : ∀ c ∈ box (d := d) K,
        center c ∈ shiftedBox (center c) r ∧ center c ∈ box (d := d) (L_in + 1) := by
      intro c hc
      have hsh : center c ∈ shiftedBox (center c) r := by
        rw [mem_shiftedBox_iff, sub_self]
        exact zero_mem_box r
      exact ⟨hsh, box_mono (Nat.le_succ L_in) (hsub_Lin c hc hsh)⟩
    have hinj_block : Set.InjOn blockOf (box (d := d) K : Set (Site d)) := by
      intro c₁ hc₁ c₂ hc₂ hEq
      by_contra hne
      have ⟨hsh₁, hbox₁⟩ := hcenter_mem c₁ hc₁
      have hx₁ : (⟨center c₁, hbox₁⟩ : ↥(box (d := d) (L_in + 1))) ∈ blockOf c₁ := by
        simp [blockOf, hsh₁]
      rw [hEq] at hx₁
      have hsh₂ : center c₁ ∈ shiftedBox (center c₂) r := (Finset.mem_filter.mp hx₁).2
      exact Finset.disjoint_left.mp (hdisj_shifted hne) hsh₁ hsh₂
    let active : BondConfig d → Finset (Site d) :=
      fun ω => (box (d := d) K).filter (fun c => ω ∈ Trif r (center c))
    have hcard_le : ∀ ω : BondConfig d, (active ω).card ≤ B.card := by
      intro ω
      let S : Finset (Finset ↥(box (d := d) (L_in + 1))) := (active ω).image blockOf
      have hScard : S.card = (active ω).card :=
        Finset.card_image_of_injOn
          (hinj_block.mono (fun c hc => (Finset.mem_filter.mp hc).1))
      rw [← hScard]
      refine trifurcation_card_le_boundary (boxGraph (L_in + 1) ω) B S ?_ ?_ ?_ ?_
      · intro b hb
        rcases Finset.mem_image.mp hb with ⟨c, hc_act, rfl⟩
        rcases Finset.mem_filter.mp hc_act with ⟨hcK, hω_trif⟩
        have ⟨hsh_c, hbox_c⟩ := hcenter_mem c hcK
        refine ⟨⟨⟨center c, hbox_c⟩, by simp [blockOf, hsh_c]⟩, ?_⟩
        intro u hu v hv
        have hu_sh : u.1 ∈ shiftedBox (center c) r := (Finset.mem_filter.mp hu).2
        have hv_sh : v.1 ∈ shiftedBox (center c) r := (Finset.mem_filter.mp hv).2
        have hr_sh := hω_trif.1.2 u.1 hu_sh v.1 hv_sh
        have hlift : ∀ {x y : Site d}
            (p : (restrictSet (openBondGraph ω) (shiftedBox (center c) r)).Walk x y)
            (hx : x ∈ box (d := d) (L_in + 1)) (hy : y ∈ box (d := d) (L_in + 1)),
            (restrictSet (boxGraph (L_in + 1) ω) (blockOf c)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
          intro x y p
          induction p with
          | nil =>
            intro hx hy
            exact .rfl
          | @cons a z y' hadj _ ih =>
            intro ha hy'
            have hz : z ∈ box (d := d) (L_in + 1) :=
              box_mono (Nat.le_succ L_in) (hsub_Lin c hcK hadj.2.1)
            have hadj_b : (restrictSet (boxGraph (L_in + 1) ω) (blockOf c)).Adj
                ⟨a, ha⟩ ⟨z, hz⟩ :=
              ⟨by simp [blockOf, hadj.1], by simp [blockOf, hadj.2.1], hadj.2.2⟩
            exact hadj_b.reachable.trans (ih hz hy')
        rcases hr_sh with ⟨p⟩
        exact hlift p u.2 v.2
      · intro b hb
        rcases Finset.mem_image.mp hb with ⟨c, hc_act, rfl⟩
        have hcK : c ∈ box (d := d) K := (Finset.mem_filter.mp hc_act).1
        rw [Finset.disjoint_left]
        intro x hx_b hx_B
        have hx_in : x.1 ∈ box (d := d) L_in :=
          hsub_Lin c hcK (Finset.mem_filter.mp hx_b).2
        exact (Finset.mem_filter.mp hx_B).2 hx_in
      · intro b₁ hb₁ b₂ hb₂ hne
        rcases Finset.mem_image.mp hb₁ with ⟨c₁, _, rfl⟩
        rcases Finset.mem_image.mp hb₂ with ⟨c₂, _, rfl⟩
        have hc_ne : c₁ ≠ c₂ := fun h => hne (congrArg blockOf h)
        dsimp only [Function.onFun, id]
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        exact Finset.disjoint_left.mp (hdisj_shifted hc_ne)
          (Finset.mem_filter.mp hx₁).2 (Finset.mem_filter.mp hx₂).2
      · intro b hb
        rcases Finset.mem_image.mp hb with ⟨c, hc_act, rfl⟩
        rcases Finset.mem_filter.mp hc_act with ⟨hcK, hω_trif⟩
        let Λ := shiftedBox (center c) r
        have hΛ_in : Λ ⊆ box (d := d) L_in := hsub_Lin c hcK
        rcases hω_trif.2 with
          ⟨w₁, w₂, w₃, hw₁, hw₂, hw₃,
            ⟨u₁, hu₁, hadj₁⟩, ⟨u₂, hu₂, hadj₂⟩, ⟨u₃, hu₃, hadj₃⟩,
            hinf₁, hinf₂, hinf₃, hno12, hno13, hno23⟩
        have hhit : ∀ {u w : Site d}, u ∈ Λ → w ∉ Λ → (openBondGraph ω).Adj u w →
            {y : Site d | (deleteSet (openBondGraph ω) Λ).Reachable w y}.Infinite →
            ∃ x ∈ B,
              (∃ u' ∈ blockOf c, (boxGraph (L_in + 1) ω).Reachable u' x) ∧
              (deleteSet (openBondGraph ω) Λ).Reachable w x.1 := by
          intro u w hu hw hadj hinf
          have hu_in : u ∈ box (d := d) L_in := hΛ_in hu
          have hu_box : u ∈ box (d := d) (L_in + 1) := box_mono (Nat.le_succ L_in) hu_in
          have hw_box : w ∈ box (d := d) (L_in + 1) := adj_mem_box_succ hu_in hadj
          rcases (infinite_site_iff.mp hinf) L_in with ⟨y, ⟨p⟩, hy_out⟩
          rcases walk_hit_boundary_aux p hw_box hy_out with ⟨x, hx_out, hwx, hdel_wx⟩
          have hxB : x ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx_out⟩
          have hub : (⟨u, hu_box⟩ : ↥(box (d := d) (L_in + 1))) ∈ blockOf c :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
          have hadj_uw : (boxGraph (L_in + 1) ω).Adj ⟨u, hu_box⟩ ⟨w, hw_box⟩ := hadj
          exact ⟨x, hxB, ⟨⟨u, hu_box⟩, hub, hadj_uw.reachable.trans hwx⟩, hdel_wx⟩
        rcases hhit hu₁ hw₁ hadj₁ hinf₁ with ⟨x₁, hx₁B, hreach₁, hdel₁⟩
        rcases hhit hu₂ hw₂ hadj₂ hinf₂ with ⟨x₂, hx₂B, hreach₂, hdel₂⟩
        rcases hhit hu₃ hw₃ hadj₃ hinf₃ with ⟨x₃, hx₃B, hreach₃, hdel₃⟩
        have hdel_lift : ∀ {x y : ↥(box (d := d) (L_in + 1))},
            (deleteSet (boxGraph (L_in + 1) ω) (blockOf c)).Reachable x y →
            (deleteSet (openBondGraph ω) Λ).Reachable x.1 y.1 := by
          intro x y ⟨p⟩
          induction p with
          | nil => exact .rfl
          | @cons a z y' hadj _ ih =>
            have ha_not : a.1 ∉ Λ := fun h => hadj.1 (by simp [blockOf, Λ, h])
            have hz_not : z.1 ∉ Λ := fun h => hadj.2.1 (by simp [blockOf, Λ, h])
            have hadj' : (deleteSet (openBondGraph ω) Λ).Adj a.1 z.1 :=
              ⟨ha_not, hz_not, hadj.2.2⟩
            exact hadj'.reachable.trans ih
        refine ⟨x₁, hx₁B, x₂, hx₂B, x₃, hx₃B, hreach₁, hreach₂, hreach₃, ?_, ?_, ?_⟩
        · intro hr
          exact hno12 (hdel₁.trans ((hdel_lift hr).trans hdel₂.symm))
        · intro hr
          exact hno13 (hdel₁.trans ((hdel_lift hr).trans hdel₃.symm))
        · intro hr
          exact hno23 (hdel₂.trans ((hdel_lift hr).trans hdel₃.symm))
    have hlint : (((2 * K + 1) ^ d : ℕ) : ℝ≥0∞) * P (Trif (d := d) r 0) ≤ (B.card : ℝ≥0∞) := by
      have hpoint : ∀ ω : BondConfig d,
          ∑ c ∈ box (d := d) K,
            (Trif r (center c)).indicator (1 : BondConfig d → ℝ≥0∞) ω ≤
          (B.card : ℝ≥0∞) := by
        intro ω
        have hsum_eq : ∑ c ∈ box (d := d) K,
            (Trif r (center c)).indicator (1 : BondConfig d → ℝ≥0∞) ω =
            ((active ω).card : ℝ≥0∞) := by
          have hite : ∑ c ∈ box (d := d) K,
              (Trif r (center c)).indicator (1 : BondConfig d → ℝ≥0∞) ω =
              ∑ c ∈ box (d := d) K, if ω ∈ Trif r (center c) then (1 : ℝ≥0∞) else 0 := by
            refine Finset.sum_congr rfl fun c _ => ?_
            by_cases hc : ω ∈ Trif r (center c) <;> simp [hc]
          rw [hite]
          simp [active, Finset.sum_ite]
        rw [hsum_eq]
        exact Nat.cast_le.mpr (hcard_le ω)
      calc (((2 * K + 1) ^ d : ℕ) : ℝ≥0∞) * P (Trif (d := d) r 0)
        _ = ((box (d := d) K).card : ℝ≥0∞) * P (Trif (d := d) r 0) := by
            rw [card_box]
        _ = ∑ c ∈ box (d := d) K, P (Trif r (center c)) := by
            simp [htrif_stat, Finset.sum_const, nsmul_eq_mul]
        _ = ∑ c ∈ box (d := d) K,
              ∫⁻ ω, (Trif r (center c)).indicator (1 : BondConfig d → ℝ≥0∞) ω ∂P := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [lintegral_indicator_one (measurableSet_trif r (center c))]
        _ = ∫⁻ ω, ∑ c ∈ box (d := d) K,
              (Trif r (center c)).indicator (1 : BondConfig d → ℝ≥0∞) ω ∂P := by
            rw [lintegral_finsetSum (box (d := d) K)
              (fun c _ => measurable_one.indicator (measurableSet_trif r (center c)))]
        _ ≤ ∫⁻ _, (B.card : ℝ≥0∞) ∂P := lintegral_mono hpoint
        _ = (B.card : ℝ≥0∞) := by simp
    have hreal_le : ((2 * (K : ℝ) + 1) ^ d) * p₀ ≤ (B.card : ℝ) := by
      have hto := ENNReal.toReal_mono (ENNReal.natCast_ne_top B.card) hlint
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at hto
      convert hto using 2
      push_cast
      rfl
    have hB_card : B.card = (2 * L_in + 3) ^ d - (2 * L_in + 1) ^ d := by
      have hmap : B.map (Function.Embedding.subtype _) =
          box (d := d) (L_in + 1) \ box (d := d) L_in := by
        ext y
        simp only [B, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coe_subtype, Finset.mem_sdiff]
        constructor
        · rintro ⟨⟨y', hy'⟩, hout, rfl⟩
          exact ⟨hy', hout⟩
        · rintro ⟨hy1, hy2⟩
          exact ⟨⟨y, hy1⟩, hy2, rfl⟩
      rw [← Finset.card_map (Function.Embedding.subtype _), hmap,
        Finset.card_sdiff_of_subset (box_mono (Nat.le_succ L_in)),
        card_box (L_in + 1), card_box L_in]
      have h1 : 2 * (L_in + 1) + 1 = 2 * L_in + 3 := by omega
      rw [h1]
    have hB_real : (B.card : ℝ) ≤
        (2 * (d : ℝ) * (2 * (r : ℝ) + 3) ^ (d - 1)) * (2 * (K : ℝ) + 1) ^ (d - 1) := by
      have hnat_le : (2 * L_in + 1) ^ d ≤ (2 * L_in + 3) ^ d :=
        Nat.pow_le_pow_left (by omega) d
      have hcast_B : (B.card : ℝ) =
          (2 * (L_in : ℝ) + 3) ^ d - (2 * (L_in : ℝ) + 1) ^ d := by
        rw [hB_card, Nat.cast_sub hnat_le]
        push_cast
        rfl
      rw [hcast_B]
      have hpow_diff := real_pow_sub_pow_le
        (a := 2 * (L_in : ℝ) + 3) (b := 2 * (L_in : ℝ) + 1)
        (by positivity) (by linarith) d
      have hsub2 : (2 * (L_in : ℝ) + 3) - (2 * (L_in : ℝ) + 1) = 2 := by ring
      rw [hsub2] at hpow_diff
      have hLin_le : 2 * (L_in : ℝ) + 3 ≤ (2 * (r : ℝ) + 3) * (2 * (K : ℝ) + 1) := by
        have hLin_cast : (L_in : ℝ) = (2 * (r : ℝ) + 1) * (K : ℝ) + (r : ℝ) := by
          dsimp [L_in]; push_cast; ring
        rw [hLin_cast]
        have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
        nlinarith
      have hpow_mono : (2 * (L_in : ℝ) + 3) ^ (d - 1) ≤
          ((2 * (r : ℝ) + 3) * (2 * (K : ℝ) + 1)) ^ (d - 1) :=
        pow_le_pow_left₀ (by positivity) hLin_le (d - 1)
      calc (2 * (L_in : ℝ) + 3) ^ d - (2 * (L_in : ℝ) + 1) ^ d
        _ ≤ (d : ℝ) * 2 * (2 * (L_in : ℝ) + 3) ^ (d - 1) := hpow_diff
        _ ≤ (d : ℝ) * 2 * ((2 * (r : ℝ) + 3) * (2 * (K : ℝ) + 1)) ^ (d - 1) :=
            mul_le_mul_of_nonneg_left hpow_mono (by positivity)
        _ = (2 * (d : ℝ) * (2 * (r : ℝ) + 3) ^ (d - 1)) * (2 * (K : ℝ) + 1) ^ (d - 1) := by
            rw [mul_pow]
            ring
    have hd_split : (2 * (K : ℝ) + 1) ^ d =
        (2 * (K : ℝ) + 1) * (2 * (K : ℝ) + 1) ^ (d - 1) := by
      have hd_eq : d = (d - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ d)).symm
      conv_lhs => rw [hd_eq, pow_succ']
    have hmul_le : ((2 * (K : ℝ) + 1) * p₀) * (2 * (K : ℝ) + 1) ^ (d - 1) ≤
        (2 * (d : ℝ) * (2 * (r : ℝ) + 3) ^ (d - 1)) * (2 * (K : ℝ) + 1) ^ (d - 1) := by
      calc ((2 * (K : ℝ) + 1) * p₀) * (2 * (K : ℝ) + 1) ^ (d - 1)
        _ = ((2 * (K : ℝ) + 1) ^ d) * p₀ := by rw [hd_split]; ring
        _ ≤ (B.card : ℝ) := hreal_le
        _ ≤ (2 * (d : ℝ) * (2 * (r : ℝ) + 3) ^ (d - 1)) * (2 * (K : ℝ) + 1) ^ (d - 1) := hB_real
    have hfactor_pos : (0 : ℝ) < (2 * (K : ℝ) + 1) ^ (d - 1) := by positivity
    exact le_of_mul_le_mul_right hmul_le hfactor_pos
  let C_bound : ℝ := 2 * (d : ℝ) * (2 * (r : ℝ) + 3) ^ (d - 1)
  rcases exists_nat_gt (C_bound / p₀) with ⟨K, hK⟩
  have hgt : C_bound < (K : ℝ) * p₀ := (div_lt_iff₀ hp₀_pos).mp hK
  have hK_le : (2 * (K : ℝ) + 1) * p₀ ≤ C_bound := hbound_K K
  have hK_nonneg : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  nlinarith

private lemma measure_atLeastThree_eq_zero {d : ℕ} (hd : 2 ≤ d)
    (P : Measure (BondConfig d)) [IsProbabilityMeasure P]
    (hstat : ∀ z : Site d, P.map (shiftBond z) = P)
    (hopen : ∀ (F : Finset (LatticeBond d)) (N : Set (BondConfig d)),
      MeasurableSet N → P N = 0 → P (openBonds F ⁻¹' N) = 0) :
    P (AtLeastThree d) = 0 := by
  let T : ℕ → Set (BondConfig d) := fun r =>
    {ω | ∃ x₁ ∈ box (d := d) r, ∃ x₂ ∈ box (d := d) r, ∃ x₃ ∈ box (d := d) r,
      InInfiniteCluster ω x₁ ∧ InInfiniteCluster ω x₂ ∧ InInfiniteCluster ω x₃ ∧
      ¬ (openBondGraph ω).Reachable x₁ x₂ ∧
      ¬ (openBondGraph ω).Reachable x₁ x₃ ∧
      ¬ (openBondGraph ω).Reachable x₂ x₃}
  have hcover : AtLeastThree d ⊆ ⋃ r : ℕ, T r := by
    intro ω ⟨x₁, x₂, x₃, h1, h2, h3, h12, h13, h23⟩
    let r := max (linfNorm x₁) (max (linfNorm x₂) (linfNorm x₃))
    refine Set.mem_iUnion.mpr ⟨r, x₁, ?_, x₂, ?_, x₃, ?_, h1, h2, h3, h12, h13, h23⟩
    · rw [mem_box_iff_linfNorm_le]; exact le_max_left _ _
    · rw [mem_box_iff_linfNorm_le]; exact (le_max_left _ _).trans (le_max_right _ _)
    · rw [mem_box_iff_linfNorm_le]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hTr_zero : ∀ r : ℕ, P (T r) = 0 := by
    intro r
    let F := internalBonds (box (d := d) r)
    have hsub : T r ⊆ openBonds F ⁻¹' Trif (d := d) r 0 := by
      intro ω ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, hinf₁, hinf₂, hinf₃, hno12, hno13, hno23⟩
      simp only [Set.mem_preimage, Trif, Set.mem_setOf_eq, shiftedBox_zero]
      rcases exists_infinite_deleteSet_branch hx₁ hinf₁ with
        ⟨u₁, hu₁, w₁, hw₁, hxu₁, hadj₁, hwinf₁⟩
      rcases exists_infinite_deleteSet_branch hx₂ hinf₂ with
        ⟨u₂, hu₂, w₂, hw₂, hxu₂, hadj₂, hwinf₂⟩
      rcases exists_infinite_deleteSet_branch hx₃ hinf₃ with
        ⟨u₃, hu₃, w₃, hw₃, hxu₃, hadj₃, hwinf₃⟩
      have hxw₁ : (openBondGraph ω).Reachable x₁ w₁ := hxu₁.trans hadj₁.reachable
      have hxw₂ : (openBondGraph ω).Reachable x₂ w₂ := hxu₂.trans hadj₂.reachable
      have hxw₃ : (openBondGraph ω).Reachable x₃ w₃ := hxu₃.trans hadj₃.reachable
      have hdel_eq := deleteSet_openBonds_internalBonds (box (d := d) r) ω
      refine ⟨isConnectedBlock_openBonds_box r ω, w₁, w₂, w₃, hw₁, hw₂, hw₃,
        ⟨u₁, hu₁, openBondGraph_mono_openBonds F ω hadj₁⟩,
        ⟨u₂, hu₂, openBondGraph_mono_openBonds F ω hadj₂⟩,
        ⟨u₃, hu₃, openBondGraph_mono_openBonds F ω hadj₃⟩,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rwa [hdel_eq]
      · rwa [hdel_eq]
      · rwa [hdel_eq]
      · rw [hdel_eq]
        intro hr
        exact hno12 (hxw₁.trans ((hr.mono (deleteSet_le _ _)).trans hxw₂.symm))
      · rw [hdel_eq]
        intro hr
        exact hno13 (hxw₁.trans ((hr.mono (deleteSet_le _ _)).trans hxw₃.symm))
      · rw [hdel_eq]
        intro hr
        exact hno23 (hxw₂.trans ((hr.mono (deleteSet_le _ _)).trans hxw₃.symm))
    have hP0 : P (Trif (d := d) r 0) = 0 := measure_trif_zero_eq_zero hd P hstat r
    have hPF0 : P (openBonds F ⁻¹' Trif (d := d) r 0) = 0 :=
      hopen F (Trif (d := d) r 0) (measurableSet_trif r 0) hP0
    exact measure_mono_null hsub hPF0
  exact measure_mono_null hcover (measure_iUnion_null hTr_zero)

end PrivateHelpers

/-- **Section 4 (`S24`) — Stationary Unique Infinite Cluster**:
Let `d ≥ 2` and let `P` be a translation-invariant probability measure on `BondConfig d`
(not necessarily ergodic) such that opening any finite set of bonds preserves `P`-null sets.
Then `P`-almost surely there is at most one infinite open cluster. -/
theorem stationary_atMostOneInfiniteCluster
    (d : ℕ) (hd : 2 ≤ d)
    (P : Measure (BondConfig d)) [IsProbabilityMeasure P]
    (hstat : ∀ z : Site d, P.map (shiftBond z) = P)
    (hopen : ∀ (F : Finset (LatticeBond d)) (N : Set (BondConfig d)),
      MeasurableSet N → P N = 0 → P (openBonds F ⁻¹' N) = 0) :
    ∀ᵐ ω ∂P, AtMostOneInfiniteCluster ω := by
  rw [ae_iff]
  have hsub : {ω : BondConfig d | ¬ AtMostOneInfiniteCluster ω} ⊆
      ExactlyTwo d ∪ AtLeastThree d := by
    intro ω hnot
    unfold AtMostOneInfiniteCluster at hnot
    push_neg at hnot
    rcases hnot with ⟨x, y, hx, hy, hxy⟩
    have h2 : ω ∈ AtLeastTwo d := ⟨x, y, hx, hy, hxy⟩
    by_cases h3 : ω ∈ AtLeastThree d
    · exact Or.inr h3
    · exact Or.inl ⟨h2, h3⟩
  have hE2 : P (ExactlyTwo d) = 0 :=
    measure_exactlyTwo_eq_zero (by omega : 1 ≤ d) P hstat hopen
  have hA3 : P (AtLeastThree d) = 0 :=
    measure_atLeastThree_eq_zero hd P hstat hopen
  exact measure_mono_null hsub (measure_union_null hE2 hA3)

end BondPercolation

end XYHeisenberg
