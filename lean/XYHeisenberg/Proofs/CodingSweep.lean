-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Defs.Later
public import XYHeisenberg.Proofs.CodingFKG
public import XYHeisenberg.Proofs.CodingSpinLaw

@[expose] public section

/-!
# Stage 4 Exact Final Sweep: Greedy `(2d + 1)`-Coloring and Single-Site Gibbs Rejection Sampling

Proves `finitaryCoding_of_approxCoding`, upgrading any approximate finitary coding of a
zero-field Gibbs state `μ` (`IsZeroFieldGibbsState β μ`, `β > 0`, `n ∈ {2, 3}`) to an exact
`FinitaryCoding μ`:
1. Finite-horizon greedy `(2d + 1)`-coloring `siteColor` from i.i.d. site priorities, with
   measurability, shift equivariance, properness, finite-box locality, and full measure of
   `GoodPrio` via the `(2d)^M / (M + 1)!` descending-chain bound.
2. Independent channel splitting on `Measure.infinitePi` and `iidSiteLabels d`.
3. Single-site Gibbs rejection sampler `rejectSample`, proving exact single-site pushforward
   `zeroFieldGibbsKernel β {x} ω`, strict acceptance/no-tie full measure, and color-by-color
   DLR measure preservation of `μ`.
4. Induction over the `2d + 1` color classes converting approximate local spin determination
   into exact finite-box determination on a measurable set `E` of measure `1`.
-/

noncomputable section

open MeasureTheory Filter Topology Classical Set Finset
open scoped ENNReal BigOperators

namespace XYHeisenberg

namespace CodingSweep

open CodingFKG CodingSpinLaw

/-! ### Part 1: Lattice Neighbor and Shifted-Box Helpers -/

lemma mem_box_iff_linfNorm {d : ℕ} {x : Site d} {L : ℕ} :
    x ∈ box (d := d) L ↔ linfNorm x ≤ L := by
  simp only [box, linfNorm, Fintype.mem_piFinset, Finset.mem_Icc, Finset.sup_le_iff,
    Finset.mem_univ, true_implies]
  exact ⟨fun h i => by have hi := h i; omega, fun h i => by have hi := h i; omega⟩

lemma mem_shiftedBox_iff_linfNorm {d : ℕ} {x z : Site d} {L : ℕ} :
    z ∈ shiftedBox x L ↔ linfNorm (z - x) ≤ L := by
  simp only [shiftedBox, Finset.mem_image, mem_box_iff_linfNorm]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [add_sub_cancel_left] using hy
  · intro h
    exact ⟨z - x, h, add_sub_cancel x z⟩

lemma self_mem_shiftedBox {d : ℕ} (x : Site d) (L : ℕ) : x ∈ shiftedBox x L := by
  rw [mem_shiftedBox_iff_linfNorm]
  simp [linfNorm]

lemma shiftedBox_mono {d : ℕ} (x : Site d) {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) :
    shiftedBox x L₁ ⊆ shiftedBox x L₂ :=
  fun _ hz => mem_shiftedBox_iff_linfNorm.mpr ((mem_shiftedBox_iff_linfNorm.mp hz).trans h)

lemma linfNorm_add_le {d : ℕ} (x y : Site d) :
    linfNorm (x + y) ≤ linfNorm x + linfNorm y := by
  simp only [linfNorm, Finset.sup_le_iff, Finset.mem_univ, true_implies]
  intro i
  calc (x i + y i).natAbs ≤ (x i).natAbs + (y i).natAbs := Int.natAbs_add_le (x i) (y i)
    _ ≤ Finset.univ.sup (fun j => (x j).natAbs) + Finset.univ.sup (fun j => (y j).natAbs) :=
        Nat.add_le_add (Finset.le_sup (f := fun j => (x j).natAbs) (Finset.mem_univ i))
          (Finset.le_sup (f := fun j => (y j).natAbs) (Finset.mem_univ i))

lemma linfNorm_neg {d : ℕ} (x : Site d) : linfNorm (-x) = linfNorm x := by
  simp [linfNorm]

lemma mem_nnNeighbors_iff {d : ℕ} {x y : Site d} :
    y ∈ nnNeighbors x ↔ ∃ i : Fin d, y = x + unitStep i ∨ y = x - unitStep i := by
  simp [nnNeighbors]

lemma mem_nnNeighbors_symm {d : ℕ} {x y : Site d} :
    y ∈ nnNeighbors x ↔ x ∈ nnNeighbors y := by
  rw [mem_nnNeighbors_iff, mem_nnNeighbors_iff]
  constructor <;> rintro ⟨i, rfl | rfl⟩
  · exact ⟨i, Or.inr (by simp [add_sub_cancel_right])⟩
  · exact ⟨i, Or.inl (by simp [sub_add_cancel])⟩
  · exact ⟨i, Or.inr (by simp [add_sub_cancel_right])⟩
  · exact ⟨i, Or.inl (by simp [sub_add_cancel])⟩

lemma ne_of_mem_nnNeighbors {d : ℕ} {x y : Site d} (h : y ∈ nnNeighbors x) : y ≠ x := by
  rcases mem_nnNeighbors_iff.mp h with ⟨i, rfl | rfl⟩ <;>
  · intro heq
    have hi := congrFun heq i
    simp [unitStep] at hi

lemma notMem_nnNeighbors_self {d : ℕ} (x : Site d) : x ∉ nnNeighbors x :=
  fun h => ne_of_mem_nnNeighbors h rfl

lemma linfNorm_unitStep_le {d : ℕ} (i : Fin d) : linfNorm (unitStep i) ≤ 1 := by
  simp only [linfNorm, Finset.sup_le_iff, Finset.mem_univ, true_implies]
  intro j
  by_cases hj : j = i <;> simp [unitStep, hj]

lemma linfNorm_sub_le_one_of_mem_nnNeighbors {d : ℕ} {x y : Site d}
    (h : y ∈ nnNeighbors x) : linfNorm (y - x) ≤ 1 := by
  rcases mem_nnNeighbors_iff.mp h with ⟨i, rfl | rfl⟩
  · simpa [add_sub_cancel_left] using linfNorm_unitStep_le i
  · have hsub : x - unitStep i - x = -unitStep i := by abel
    rw [hsub, linfNorm_neg]
    exact linfNorm_unitStep_le i

lemma shiftedBox_subset_of_mem_nnNeighbors {d : ℕ} {x y : Site d}
    (hy : y ∈ nnNeighbors x) (R : ℕ) :
    shiftedBox y R ⊆ shiftedBox x (R + 1) := by
  intro w hw
  rw [mem_shiftedBox_iff_linfNorm] at hw ⊢
  have hEq : w - x = (w - y) + (y - x) := by abel
  rw [hEq]
  exact (linfNorm_add_le _ _).trans (Nat.add_le_add hw (linfNorm_sub_le_one_of_mem_nnNeighbors hy))

lemma nnNeighbors_subset_shiftedBox_one {d : ℕ} (x : Site d) :
    nnNeighbors x ⊆ shiftedBox x 1 := by
  intro y hy
  exact shiftedBox_subset_of_mem_nnNeighbors hy 0 (self_mem_shiftedBox y 0)

lemma nnNeighbors_add_right {d : ℕ} (x z : Site d) :
    nnNeighbors (x + z) = (nnNeighbors x).image (· + z) := by
  ext y
  simp only [Finset.mem_image, mem_nnNeighbors_iff]
  constructor
  · rintro ⟨i, rfl | rfl⟩
    · exact ⟨x + unitStep i, ⟨i, Or.inl rfl⟩, by abel⟩
    · exact ⟨x - unitStep i, ⟨i, Or.inr rfl⟩, by abel⟩
  · rintro ⟨w, ⟨i, rfl | rfl⟩, rfl⟩
    · exact ⟨i, Or.inl (by abel)⟩
    · exact ⟨i, Or.inr (by abel)⟩

lemma card_nnNeighbors_le {d : ℕ} (x : Site d) :
    (nnNeighbors x).card ≤ 2 * d := by
  unfold nnNeighbors
  calc ((Finset.univ : Finset (Fin d)).biUnion
          (fun i => ({x + unitStep i, x - unitStep i} : Finset (Site d)))).card
      ≤ ∑ i : Fin d, ({x + unitStep i, x - unitStep i} : Finset (Site d)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin d, 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact (Finset.card_insert_le _ _).trans (by simp)
    _ = 2 * d := by simp [mul_comm]

/-! ### Part 2: Finite-Horizon Greedy `(2d + 1)`-Coloring and Full Measure of `GoodPrio` -/

private lemma measurable_to_nat {α : Type*} [MeasurableSpace α] {f : α → ℕ}
    (h : ∀ m : ℕ, MeasurableSet {a | f a = m}) : Measurable f := by
  intro s _
  have hs : f ⁻¹' s = ⋃ m ∈ s, {a | f a = m} := by
    ext a; simp
  rw [hs]
  exact MeasurableSet.biUnion (Set.to_countable s) (fun m _ => h m)

/-- Smallest color in `{0, ..., 2d}` absent from `used` (defaults to `0`). -/
def firstAvailColor (d : ℕ) (used : Finset ℕ) : ℕ :=
  if h : (Finset.range (2 * d + 1) \ used).Nonempty then
    (Finset.range (2 * d + 1) \ used).min' h
  else 0

lemma firstAvailColor_lt (d : ℕ) (used : Finset ℕ) :
    firstAvailColor d used < 2 * d + 1 := by
  unfold firstAvailColor
  split_ifs with h
  · exact Finset.mem_range.mp (Finset.sdiff_subset (Finset.min'_mem _ h))
  · omega

lemma firstAvailColor_notMem {d : ℕ} {used : Finset ℕ} (hcard : used.card ≤ 2 * d) :
    firstAvailColor d used ∉ used := by
  have hne : (Finset.range (2 * d + 1) \ used).Nonempty := by
    apply Finset.card_pos.mp
    have hle : (Finset.range (2 * d + 1)).card - used.card ≤
        (Finset.range (2 * d + 1) \ used).card := Finset.le_card_sdiff used _
    rw [Finset.card_range] at hle
    omega
  unfold firstAvailColor
  rw [dif_pos hne]
  exact (Finset.mem_sdiff.mp (Finset.min'_mem _ hne)).2

/-- Depth-`k` greedy `(2d + 1)`-coloring from priority field `p`. -/
def colorAux {d : ℕ} (p : Site d → ℝ) : ℕ → Site d → ℕ
  | 0, _ => 0
  | k + 1, x =>
      firstAvailColor d
        (((nnNeighbors x).filter (fun y => p y < p x)).image (colorAux p k))

lemma colorAux_lt {d : ℕ} (p : Site d → ℝ) (k : ℕ) (x : Site d) :
    colorAux p k x < 2 * d + 1 := by
  cases k with
  | zero => simp [colorAux]
  | succ k => exact firstAvailColor_lt d _

lemma measurable_colorAux {d : ℕ} :
    ∀ (k : ℕ) (x : Site d), Measurable (fun p : Site d → ℝ => colorAux p k x)
  | 0, _ => measurable_const
  | k + 1, x => by
      refine measurable_to_nat fun m => ?_
      let state (p : Site d → ℝ) : nnNeighbors x → Bool × ℕ :=
        fun y => (decide (p y.1 < p x), colorAux p k y.1)
      let evalState (τ : nnNeighbors x → Bool × ℕ) : ℕ :=
        firstAvailColor d
          (((nnNeighbors x).attach.filter (fun y => (τ y).1 = true)).image (fun y => (τ y).2))
      have heq : ∀ p : Site d → ℝ, colorAux p (k + 1) x = evalState (state p) := by
        intro p
        dsimp only [colorAux, evalState, state]
        congr 1
        ext c
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
          decide_eq_true_eq, Subtype.exists]
        exact ⟨fun ⟨y, ⟨hy, hlt⟩, hc⟩ => ⟨y, hy, hlt, hc⟩,
          fun ⟨y, hy, hlt, hc⟩ => ⟨y, ⟨hy, hlt⟩, hc⟩⟩
      have hstate_meas : ∀ τ : nnNeighbors x → Bool × ℕ, MeasurableSet {p | state p = τ} := by
        intro τ
        have hdecomp : {p : Site d → ℝ | state p = τ} =
            ⋂ y : nnNeighbors x,
              ({p | decide (p y.1 < p x) = (τ y).1} ∩ {p | colorAux p k y.1 = (τ y).2}) := by
          ext p
          simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_inter_iff, funext_iff, Prod.ext_iff]
          exact ⟨fun h y => h y, fun h y => h y⟩
        rw [hdecomp]
        refine MeasurableSet.iInter fun y => MeasurableSet.inter ?_ ?_
        · have hlt_m : MeasurableSet {p : Site d → ℝ | p y.1 < p x} :=
            measurableSet_lt (measurable_pi_apply y.1) (measurable_pi_apply x)
          cases hb : (τ y).1
          · convert hlt_m.compl using 1; ext p; simp [hb]
          · convert hlt_m using 1; ext p; simp [hb]
        · exact measurable_colorAux k y.1 (measurableSet_singleton (τ y).2)
      have hpre : {p : Site d → ℝ | colorAux p (k + 1) x = m} =
          ⋃ τ ∈ {τ : nnNeighbors x → Bool × ℕ | evalState τ = m}, {p | state p = τ} := by
        ext p; simp [heq]
      rw [hpre]
      exact MeasurableSet.biUnion (Set.to_countable _) (fun τ _ => hstate_meas τ)

lemma colorAux_congr {d : ℕ} {p p' : Site d → ℝ} :
    ∀ (k : ℕ) (x : Site d), (∀ y ∈ shiftedBox x k, p' y = p y) →
      colorAux p' k x = colorAux p k x
  | 0, _, _ => rfl
  | k + 1, x, h => by
      have hx : p' x = p x := h x (self_mem_shiftedBox x (k + 1))
      dsimp only [colorAux]
      congr 1
      have hfilt : (nnNeighbors x).filter (fun y => p' y < p' x) =
          (nnNeighbors x).filter (fun y => p y < p x) := by
        refine Finset.filter_congr fun y hy => ?_
        have hy' : p' y = p y :=
          h y (shiftedBox_mono x (Nat.succ_le_succ (Nat.zero_le k))
            (nnNeighbors_subset_shiftedBox_one x hy))
        rw [hy', hx]
      rw [hfilt]
      refine Finset.image_congr fun y hy => ?_
      have hy_nb : y ∈ nnNeighbors x := (Finset.mem_filter.mp hy).1
      exact colorAux_congr k y (fun w hw => h w (shiftedBox_subset_of_mem_nnNeighbors hy_nb k hw))

lemma colorAux_shift {d : ℕ} (p : Site d → ℝ) (z : Site d) :
    ∀ (k : ℕ) (x : Site d), colorAux (fun y => p (y + z)) k x = colorAux p k (x + z)
  | 0, _ => rfl
  | k + 1, x => by
      dsimp only [colorAux]
      congr 1
      rw [nnNeighbors_add_right x z]
      ext c
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨y, ⟨hy, hlt⟩, rfl⟩
        exact ⟨y + z, ⟨⟨y, hy, rfl⟩, hlt⟩, (colorAux_shift p z k y).symm⟩
      · rintro ⟨w, ⟨⟨y, hy, rfl⟩, hlt⟩, rfl⟩
        exact ⟨y, ⟨hy, hlt⟩, colorAux_shift p z k y⟩

/-- Existence of a strictly descending priority chain of `k` edges starting at `x`. -/
def HasDescChain {d : ℕ} (p : Site d → ℝ) : ℕ → Site d → Prop
  | 0, _ => True
  | k + 1, x => ∃ y ∈ nnNeighbors x, p y < p x ∧ HasDescChain p k y

lemma measurableSet_hasDescChain {d : ℕ} :
    ∀ (k : ℕ) (x : Site d), MeasurableSet {p : Site d → ℝ | HasDescChain p k x}
  | 0, _ => by simp [HasDescChain]
  | k + 1, x => by
      have hEq : {p : Site d → ℝ | HasDescChain p (k + 1) x} =
          ⋃ y ∈ nnNeighbors x, ({p | p y < p x} ∩ {p | HasDescChain p k y}) := by
        ext p
        simp only [HasDescChain, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
      rw [hEq]
      refine Finset.measurableSet_biUnion _ fun y _ => MeasurableSet.inter ?_ ?_
      · exact measurableSet_lt (measurable_pi_apply y) (measurable_pi_apply x)
      · exact measurableSet_hasDescChain k y

lemma hasDescChain_iff_of_congr {d : ℕ} {p p' : Site d → ℝ} :
    ∀ (k : ℕ) (x : Site d), (∀ y ∈ shiftedBox x k, p' y = p y) →
      (HasDescChain p' k x ↔ HasDescChain p k x)
  | 0, _, _ => Iff.rfl
  | k + 1, x, h => by
      have hx : p' x = p x := h x (self_mem_shiftedBox x (k + 1))
      dsimp only [HasDescChain]
      refine exists_congr fun y => and_congr_right fun hy => ?_
      have hy' : p' y = p y :=
        h y (shiftedBox_mono x (Nat.succ_le_succ (Nat.zero_le k))
          (nnNeighbors_subset_shiftedBox_one x hy))
      rw [hy', hx]
      exact and_congr_right fun _ =>
        hasDescChain_iff_of_congr k y (fun w hw =>
          h w (shiftedBox_subset_of_mem_nnNeighbors hy k hw))

lemma hasDescChain_shift {d : ℕ} (p : Site d → ℝ) (z : Site d) :
    ∀ (k : ℕ) (x : Site d), HasDescChain (fun y => p (y + z)) k x ↔ HasDescChain p k (x + z)
  | 0, _ => Iff.rfl
  | k + 1, x => by
      dsimp only [HasDescChain]
      rw [nnNeighbors_add_right x z]
      constructor
      · rintro ⟨y, hy, hlt, hch⟩
        exact ⟨y + z, Finset.mem_image_of_mem _ hy, hlt, (hasDescChain_shift p z k y).mp hch⟩
      · rintro ⟨w, hw, hlt, hch⟩
        rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
        exact ⟨y, hy, hlt, (hasDescChain_shift p z k y).mpr hch⟩

lemma colorAux_step_of_not_hasDescChain {d : ℕ} {p : Site d → ℝ} :
    ∀ (M : ℕ) (x : Site d), ¬ HasDescChain p M x →
      ∀ k ≥ M, colorAux p (k + 1) x = colorAux p M x
  | 0, _, h, _, _ => False.elim (h trivial)
  | M + 1, x, h, k, hk => by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hk' : M ≤ k' := by omega
      dsimp only [colorAux]
      congr 1
      refine Finset.image_congr fun y hy => ?_
      rcases Finset.mem_filter.mp hy with ⟨hy_nb, hlt⟩
      have hny : ¬ HasDescChain p M y := fun hcy => h ⟨y, hy_nb, hlt, hcy⟩
      exact colorAux_step_of_not_hasDescChain M y hny k' hk'

lemma colorAux_stabilizes {d : ℕ} {p : Site d → ℝ} {M : ℕ} {x : Site d}
    (h : ¬ HasDescChain p M x) {k : ℕ} (hk : M ≤ k) :
    colorAux p k x = colorAux p M x := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k' hk' _ => exact colorAux_step_of_not_hasDescChain M x h k' hk'

/-- First horizon `M` at which no descending chain of length `M` starts at `x` (`0` if none). -/
def stopDepth {d : ℕ} (p : Site d → ℝ) (x : Site d) : ℕ :=
  if h : ∃ M : ℕ, ¬ HasDescChain p M x then Nat.find h else 0

/-- Greedy `(2d + 1)`-coloring of `ℤ^d` induced by priority field `p`. -/
def siteColor {d : ℕ} (p : Site d → ℝ) (x : Site d) : ℕ :=
  colorAux p (stopDepth p x) x

lemma siteColor_lt {d : ℕ} (p : Site d → ℝ) (x : Site d) :
    siteColor p x < 2 * d + 1 :=
  colorAux_lt p (stopDepth p x) x

lemma measurable_stopDepth {d : ℕ} (x : Site d) :
    Measurable (fun p : Site d → ℝ => stopDepth p x) := by
  refine measurable_to_nat fun m => ?_
  cases m with
  | zero =>
      have hEq : {p : Site d → ℝ | stopDepth p x = 0} =
          ⋂ M : ℕ, {p | HasDescChain p M x} := by
        ext p
        simp only [Set.mem_setOf_eq, Set.mem_iInter, stopDepth]
        split_ifs with h
        · constructor
          · intro h0
            have hspec := Nat.find_spec h
            rw [h0] at hspec
            exact False.elim (hspec trivial)
          · intro hall
            rcases h with ⟨M, hM⟩
            exact False.elim (hM (hall M))
        · simp only [true_iff]
          intro M; by_contra hM; exact h ⟨M, hM⟩
      rw [hEq]
      exact MeasurableSet.iInter fun M => measurableSet_hasDescChain M x
  | succ m =>
      have hEq : {p : Site d → ℝ | stopDepth p x = m + 1} =
          {p | HasDescChain p (m + 1) x}ᶜ ∩
            ⋂ j ∈ Finset.range (m + 1), {p | HasDescChain p j x} := by
        ext p
        simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iInter,
          Finset.mem_range, stopDepth]
        constructor
        · intro hm
          by_cases h : ∃ M : ℕ, ¬ HasDescChain p M x
          · rw [dif_pos h, Nat.find_eq_iff] at hm
            exact ⟨hm.1, fun j hj => Decidable.not_not.mp (hm.2 j hj)⟩
          · rw [dif_neg h] at hm
            omega
        · rintro ⟨hnot, hprev⟩
          have hex : ∃ M : ℕ, ¬ HasDescChain p M x := ⟨m + 1, hnot⟩
          rw [dif_pos hex, Nat.find_eq_iff]
          exact ⟨hnot, fun j hj => not_not.mpr (hprev j hj)⟩
      rw [hEq]
      exact (measurableSet_hasDescChain (m + 1) x).compl.inter
        (Finset.measurableSet_biInter _ fun j _ => measurableSet_hasDescChain j x)

lemma measurable_siteColor {d : ℕ} (x : Site d) :
    Measurable (fun p : Site d → ℝ => siteColor p x) := by
  refine measurable_to_nat fun c => ?_
  have hEq : {p : Site d → ℝ | siteColor p x = c} =
      ⋃ m : ℕ, ({p | stopDepth p x = m} ∩ {p | colorAux p m x = c}) := by
    ext p; simp [siteColor]
  rw [hEq]
  refine MeasurableSet.iUnion fun m => MeasurableSet.inter ?_ ?_
  · exact measurable_stopDepth x (measurableSet_singleton m)
  · exact measurable_colorAux m x (measurableSet_singleton c)

lemma siteColor_eq_colorAux_of_not_hasDescChain {d : ℕ} {p : Site d → ℝ} {M : ℕ} {x : Site d}
    (hM : ¬ HasDescChain p M x) {k : ℕ} (hk : M ≤ k) :
    siteColor p x = colorAux p k x := by
  have hex : ∃ m : ℕ, ¬ HasDescChain p m x := ⟨M, hM⟩
  have hstop : stopDepth p x = Nat.find hex := dif_pos hex
  have hspec : ¬ HasDescChain p (Nat.find hex) x := Nat.find_spec hex
  have hle : Nat.find hex ≤ M := Nat.find_min' hex hM
  unfold siteColor
  rw [hstop]
  exact (colorAux_stabilizes hspec (hle.trans hk)).symm

lemma siteColor_congr_of_not_hasDescChain {d : ℕ} {p p' : Site d → ℝ} {M : ℕ} {x : Site d}
    (hM : ¬ HasDescChain p M x) (h : ∀ y ∈ shiftedBox x M, p' y = p y) :
    siteColor p' x = siteColor p x := by
  have hM' : ¬ HasDescChain p' M x := fun hc => hM ((hasDescChain_iff_of_congr M x h).mp hc)
  rw [siteColor_eq_colorAux_of_not_hasDescChain hM' le_rfl,
    siteColor_eq_colorAux_of_not_hasDescChain hM le_rfl]
  exact colorAux_congr M x h

lemma siteColor_shift {d : ℕ} (p : Site d → ℝ) (z x : Site d) :
    siteColor (fun y => p (y + z)) x = siteColor p (x + z) := by
  have hstop : stopDepth (fun y => p (y + z)) x = stopDepth p (x + z) := by
    unfold stopDepth
    have heq_pred : (fun M => ¬ HasDescChain (fun y => p (y + z)) M x) =
        (fun M => ¬ HasDescChain p M (x + z)) := by
      funext M; exact propext (not_congr (hasDescChain_shift p z M x))
    simp_rw [heq_pred]
  unfold siteColor
  rw [hstop, colorAux_shift]

/-- Full-measure regularity condition on the greedy-coloring priority field `p`. -/
def GoodPrio {d : ℕ} (p : Site d → ℝ) : Prop :=
  (∀ x : Site d, ∀ y ∈ nnNeighbors x, p x ≠ p y) ∧
    (∀ x : Site d, ∃ M : ℕ, ¬ HasDescChain p M x)

lemma measurableSet_goodPrio {d : ℕ} :
    MeasurableSet {p : Site d → ℝ | GoodPrio p} := by
  have hEq : {p : Site d → ℝ | GoodPrio p} =
      (⋂ x : Site d, ⋂ y ∈ nnNeighbors x, {p | p x = p y}ᶜ) ∩
        (⋂ x : Site d, ⋃ M : ℕ, {p | HasDescChain p M x}ᶜ) := by
    ext p; simp [GoodPrio]
  rw [hEq]
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iInter fun x => Finset.measurableSet_biInter _ fun y _ => ?_
    exact (measurableSet_eq_fun (measurable_pi_apply x) (measurable_pi_apply y)).compl
  · exact MeasurableSet.iInter fun x =>
      MeasurableSet.iUnion fun M => (measurableSet_hasDescChain M x).compl

lemma siteColor_proper {d : ℕ} {p : Site d → ℝ} (hp : GoodPrio p)
    {x y : Site d} (hy : y ∈ nnNeighbors x) :
    siteColor p x ≠ siteColor p y := by
  have hne_p : p x ≠ p y := hp.1 x y hy
  obtain ⟨Mx, hMx⟩ := hp.2 x
  obtain ⟨My, hMy⟩ := hp.2 y
  let K := max Mx My
  have hlemma : ∀ (a b : Site d) (Ma Mb : ℕ),
      b ∈ nnNeighbors a → p b < p a → ¬ HasDescChain p Ma a → ¬ HasDescChain p Mb b →
      siteColor p a ≠ siteColor p b := by
    intro a b Ma Mb hab hlt hMa hMb
    let m := max Ma Mb
    have ha_eq : siteColor p a = colorAux p (m + 1) a :=
      siteColor_eq_colorAux_of_not_hasDescChain hMa ((le_max_left Ma Mb).trans (Nat.le_succ m))
    have hb_eq : siteColor p b = colorAux p m b :=
      siteColor_eq_colorAux_of_not_hasDescChain hMb (le_max_right Ma Mb)
    rw [ha_eq, hb_eq]
    dsimp only [colorAux]
    let used := ((nnNeighbors a).filter (fun z => p z < p a)).image (colorAux p m)
    have hcard : used.card ≤ 2 * d :=
      Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (card_nnNeighbors_le a))
    have hnot : firstAvailColor d used ∉ used := firstAvailColor_notMem hcard
    have hmem : colorAux p m b ∈ used :=
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hab, hlt⟩)
    intro hEq
    exact hnot (hEq ▸ hmem)
  rcases lt_trichotomy (p y) (p x) with hlt | hEq | hgt
  · exact hlemma x y Mx My hy hlt hMx hMy
  · exact False.elim (hne_p hEq.symm)
  · exact (hlemma y x My Mx (mem_nnNeighbors_symm.mp hy) hgt hMy hMx).symm

/-- Two distinct coordinates of `iidQuantiles d` are a.s. unequal. -/
private lemma iidQuantiles_eq_zero_of_ne {d : ℕ} {x y : Site d} (hxy : x ≠ y) :
    iidQuantiles d {p | p x = p y} = 0 := by
  have hout_x : iidQuantiles d {p | p x ∉ Set.Icc (0 : ℝ) 1} = 0 := by
    have hm : MeasurableSet ((Set.Icc (0 : ℝ) 1)ᶜ) := measurableSet_Icc.compl
    have hpre : {p : Site d → ℝ | p x ∉ Set.Icc (0 : ℝ) 1} =
        (fun p : Site d → ℝ => p x) ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply x) hm]
    have heval : (iidQuantiles d).map (fun p : Site d → ℝ => p x) = u01 :=
      Measure.infinitePi_map_eval (fun _ : Site d => u01) x
    rw [heval, u01, Measure.restrict_apply hm, Set.compl_inter_self, measure_empty]
  suffices hin : iidQuantiles d {p : Site d → ℝ | p x ∈ Set.Icc (0 : ℝ) 1 ∧ p x = p y} = 0 by
    refine measure_mono_null (s := {p : Site d → ℝ | p x = p y})
      (t := {p : Site d → ℝ | p x ∉ Set.Icc (0 : ℝ) 1} ∪
        {p : Site d → ℝ | p x ∈ Set.Icc (0 : ℝ) 1 ∧ p x = p y}) ?_
      (measure_union_null hout_x hin)
    intro p hp
    by_cases hx : p x ∈ Set.Icc (0 : ℝ) 1
    · exact Or.inr ⟨hx, hp⟩
    · exact Or.inl hx
  have hbound : ∀ N : ℕ, 1 ≤ N →
      iidQuantiles d {p | p x ∈ Set.Icc (0 : ℝ) 1 ∧ p x = p y} ≤ ((N : ℝ≥0∞))⁻¹ := by
    intro N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    let J (j : ℕ) : Set ℝ := Set.Icc ((j : ℝ) / (N : ℝ)) (((j : ℝ) + 1) / (N : ℝ))
    have hcov : {p : Site d → ℝ | p x ∈ Set.Icc (0 : ℝ) 1 ∧ p x = p y} ⊆
        ⋃ j ∈ Finset.range N, Set.pi ({x, y} : Finset (Site d)) (fun _ => J j) := by
      rintro p ⟨⟨hx0, hx1⟩, hEq⟩
      simp only [Set.mem_iUnion, Finset.mem_range]
      by_cases h1 : p x = 1
      · refine ⟨N - 1, by omega, ?_⟩
        intro z hz
        have hzv : p z = 1 := by
          rcases Finset.mem_insert.mp hz with rfl | hzy
          · exact h1
          · rw [Finset.mem_singleton.mp hzy, ← hEq, h1]
        have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel hN
        simp only [J, Set.mem_Icc, hzv, hcast, div_self hN_pos.ne', le_rfl, and_true]
        rw [div_le_one hN_pos]; linarith
      · let j := ⌊p x * (N : ℝ)⌋₊
        have hj_lt : j < N := by
          have hlt1 : p x < 1 := lt_of_le_of_ne hx1 h1
          have hmul : p x * (N : ℝ) < (N : ℝ) := by nlinarith
          exact (Nat.floor_lt (mul_nonneg hx0 hN_pos.le)).mpr hmul
        refine ⟨j, hj_lt, ?_⟩
        intro z hz
        have hzv : p z = p x := by
          rcases Finset.mem_insert.mp hz with rfl | hzy
          · rfl
          · rw [Finset.mem_singleton.mp hzy, ← hEq]
        simp only [J, Set.mem_Icc, hzv]
        have hfl_le : (j : ℝ) ≤ p x * (N : ℝ) := Nat.floor_le (mul_nonneg hx0 hN_pos.le)
        have hfl_lt : p x * (N : ℝ) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
        exact ⟨(div_le_iff₀ hN_pos).mpr hfl_le, ((le_div_iff₀ hN_pos).mpr hfl_lt.le)⟩
    calc iidQuantiles d {p | p x ∈ Set.Icc (0 : ℝ) 1 ∧ p x = p y}
        ≤ iidQuantiles d (⋃ j ∈ Finset.range N,
            Set.pi ({x, y} : Finset (Site d)) (fun _ => J j)) := measure_mono hcov
      _ ≤ ∑ j ∈ Finset.range N,
            iidQuantiles d (Set.pi ({x, y} : Finset (Site d)) (fun _ => J j)) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _j ∈ Finset.range N, ((N : ℝ≥0∞))⁻¹ * ((N : ℝ≥0∞))⁻¹ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [iidQuantiles, Measure.infinitePi_pi _ (fun _ _ => measurableSet_Icc),
            Finset.prod_pair hxy]
          have hu : u01 (J j) ≤ ((N : ℝ≥0∞))⁻¹ := by
            calc u01 (J j) = volume (J j ∩ Set.Icc (0 : ℝ) 1) := Measure.restrict_apply measurableSet_Icc
              _ ≤ volume (J j) := measure_mono Set.inter_subset_left
              _ = ENNReal.ofReal (((j : ℝ) + 1) / (N : ℝ) - (j : ℝ) / (N : ℝ)) := Real.volume_Icc
              _ = ((N : ℝ≥0∞))⁻¹ := by
                  have hd : ((j : ℝ) + 1) / (N : ℝ) - (j : ℝ) / (N : ℝ) = ((N : ℝ))⁻¹ := by ring
                  rw [hd, ENNReal.ofReal_inv_of_pos hN_pos, ENNReal.ofReal_natCast]
          exact mul_le_mul' hu hu
      _ = ((N : ℝ≥0∞))⁻¹ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
            ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top N),
            one_mul]
  by_contra hne
  have hpos : 0 < (iidQuantiles d {p | p x ∈ Set.Icc (0 : ℝ) 1 ∧ p x = p y}).toReal :=
    ENNReal.toReal_pos hne (measure_ne_top _ _)
  obtain ⟨N, hN_gt⟩ := exists_nat_gt ((iidQuantiles d {p | p x ∈ Set.Icc (0 : ℝ) 1 ∧ p x = p y}).toReal)⁻¹
  have hN1 : 1 ≤ N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    rw [hN0, Nat.cast_zero] at hN_gt
    linarith [inv_pos.mpr hpos]
  have hle := ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (by omega)))
    (hbound N hN1)
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast] at hle
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlt : ((N : ℝ))⁻¹ < (iidQuantiles d {p | p x ∈ Set.Icc (0 : ℝ) 1 ∧ p x = p y}).toReal :=
    (inv_lt_comm₀ hpos hN_pos).mp hN_gt
  linarith

/-- All nearest-neighbor lattice walks of `k` edges (`k + 1` vertices) starting at `x`. -/
private def pathsFrom {d : ℕ} : ℕ → Site d → Finset (List (Site d))
  | 0, x => {[x]}
  | k + 1, x => (nnNeighbors x).biUnion (fun y => (pathsFrom k y).image (fun l => x :: l))

private lemma card_pathsFrom_le {d : ℕ} :
    ∀ (k : ℕ) (x : Site d), (pathsFrom k x).card ≤ (2 * d) ^ k
  | 0, _ => by simp [pathsFrom]
  | k + 1, x => by
      unfold pathsFrom
      calc ((nnNeighbors x).biUnion (fun y => (pathsFrom k y).image (fun l => x :: l))).card
          ≤ ∑ y ∈ nnNeighbors x, ((pathsFrom k y).image (fun l => x :: l)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _y ∈ nnNeighbors x, (2 * d) ^ k := by
            refine Finset.sum_le_sum fun y _ => ?_
            exact Finset.card_image_le.trans (card_pathsFrom_le k y)
        _ = (nnNeighbors x).card * (2 * d) ^ k := by simp
        _ ≤ (2 * d) * (2 * d) ^ k := Nat.mul_le_mul_right _ (card_nnNeighbors_le x)
        _ = (2 * d) ^ (k + 1) := by ring

private lemma head_and_len_of_mem_pathsFrom {d : ℕ} :
    ∀ {k : ℕ} {x : Site d} {l : List (Site d)},
      l ∈ pathsFrom k x → l.length = k + 1 ∧ ∃ rest, l = x :: rest
  | 0, x, l, hl => by
      rw [pathsFrom, Finset.mem_singleton] at hl
      subst hl; exact ⟨rfl, [], rfl⟩
  | k + 1, x, l, hl => by
      simp only [pathsFrom, Finset.mem_biUnion, Finset.mem_image] at hl
      rcases hl with ⟨y, _, l', hl', rfl⟩
      exact ⟨by simp [(head_and_len_of_mem_pathsFrom hl').1], l', rfl⟩

/-- Strict priority decrease along a list of sites. -/
private def IsStrictlyDesc {d : ℕ} (p : Site d → ℝ) : List (Site d) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => p b < p a ∧ IsStrictlyDesc p (b :: rest)

private lemma hasDescChain_iff_exists_path {d : ℕ} (p : Site d → ℝ) :
    ∀ (k : ℕ) (x : Site d), HasDescChain p k x ↔ ∃ l ∈ pathsFrom k x, IsStrictlyDesc p l
  | 0, x => by simp [HasDescChain, pathsFrom, IsStrictlyDesc]
  | k + 1, x => by
      dsimp only [HasDescChain]
      constructor
      · rintro ⟨y, hy, hlt, hch⟩
        obtain ⟨l, hl, hdesc⟩ := (hasDescChain_iff_exists_path p k y).mp hch
        obtain ⟨_, rest, rfl⟩ := head_and_len_of_mem_pathsFrom hl
        refine ⟨x :: y :: rest, ?_, ⟨hlt, hdesc⟩⟩
        simp only [pathsFrom, Finset.mem_biUnion, Finset.mem_image]
        exact ⟨y, hy, y :: rest, hl, rfl⟩
      · rintro ⟨l, hl, hdesc⟩
        simp only [pathsFrom, Finset.mem_biUnion, Finset.mem_image] at hl
        rcases hl with ⟨y, hy, l', hl', rfl⟩
        obtain ⟨_, rest, rfl⟩ := head_and_len_of_mem_pathsFrom hl'
        rcases hdesc with ⟨hlt, hdesc'⟩
        exact ⟨y, hy, hlt, (hasDescChain_iff_exists_path p k y).mpr ⟨y :: rest, hl', hdesc'⟩⟩

private lemma lt_of_mem_tail_isStrictlyDesc {d : ℕ} {p : Site d → ℝ} :
    ∀ {a : Site d} {rest : List (Site d)},
      IsStrictlyDesc p (a :: rest) → ∀ z ∈ rest, p z < p a
  | _, [], _, _, hz => False.elim (List.not_mem_nil hz)
  | a, b :: rest, ⟨hba, hrest⟩, z, hz => by
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hba
      · exact lt_trans (lt_of_mem_tail_isStrictlyDesc hrest z hz') hba

private lemma nodup_of_isStrictlyDesc {d : ℕ} {p : Site d → ℝ} :
    ∀ {l : List (Site d)}, IsStrictlyDesc p l → l.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | a :: b :: rest, h => by
      refine List.nodup_cons.mpr ⟨fun ha => ?_, nodup_of_isStrictlyDesc h.2⟩
      exact lt_irrefl (p a) (lt_of_mem_tail_isStrictlyDesc h a ha)

private lemma get_strictAnti_of_isStrictlyDesc {d : ℕ} {p : Site d → ℝ} :
    ∀ {l : List (Site d)}, IsStrictlyDesc p l →
      ∀ (i j : Fin l.length), i < j → p (l.get j) < p (l.get i)
  | [], _, i, _, _ => Fin.elim0 i
  | [_], _, ⟨0, _⟩, ⟨0, _⟩, hij => False.elim (lt_irrefl _ hij)
  | a :: b :: rest, h, ⟨0, _⟩, ⟨j + 1, hj⟩, _ =>
      lt_of_mem_tail_isStrictlyDesc h _ (List.get_mem (b :: rest) ⟨j, Nat.lt_of_succ_lt_succ hj⟩)
  | a :: b :: rest, h, ⟨i + 1, hi⟩, ⟨j + 1, hj⟩, hij =>
      get_strictAnti_of_isStrictlyDesc h.2 ⟨i, Nat.lt_of_succ_lt_succ hi⟩
        ⟨j, Nat.lt_of_succ_lt_succ hj⟩ (Nat.lt_of_succ_lt_succ hij)

private lemma iidQuantiles_map_injective {d m : ℕ} {v : Fin m → Site d}
    (hv : Function.Injective v) :
    (iidQuantiles d).map (fun p : Site d → ℝ => fun i : Fin m => p (v i)) =
      Measure.infinitePi (fun _ : Fin m => u01) := by
  have hm_ev : Measurable (fun p : Site d → ℝ => fun i : Fin m => p (v i)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (v i)
  refine Measure.eq_infinitePi (fun _ : Fin m => u01) fun s t ht => ?_
  rw [Measure.map_apply hm_ev (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  let t' : Site d → Set ℝ := fun z =>
    if h : ∃ i ∈ s, v i = z then t h.choose else Set.univ
  have ht'_eq : ∀ i ∈ s, t' (v i) = t i := by
    intro i hi
    have hex : ∃ j ∈ s, v j = v i := ⟨i, hi, rfl⟩
    have hch : hex.choose = i := hv hex.choose_spec.2
    simp only [t', dif_pos hex, hch]
  have hpre : (fun p : Site d → ℝ => fun i : Fin m => p (v i)) ⁻¹' Set.pi (s : Set (Fin m)) t =
      Set.pi ((s.image v : Finset (Site d)) : Set (Site d)) t' := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro hp z ⟨i, hi, rfl⟩
      rw [ht'_eq i hi]
      exact hp i hi
    · intro hp i hi
      have h1 := hp (v i) ⟨i, hi, rfl⟩
      rwa [ht'_eq i hi] at h1
  have ht'_meas : ∀ z ∈ s.image v, MeasurableSet (t' z) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
    rw [ht'_eq i hi]
    exact ht i
  rw [hpre, iidQuantiles, Measure.infinitePi_pi _ ht'_meas,
    Finset.prod_image (fun a _ b _ hab => hv hab)]
  exact Finset.prod_congr rfl fun i hi => by rw [ht'_eq i hi]

private lemma simplex_measure_le_inv_factorial (m : ℕ) :
    let μFin := Measure.infinitePi (fun _ : Fin m => u01)
    μFin {f : Fin m → ℝ | ∀ i j : Fin m, i < j → f j < f i} ≤
      ((Nat.factorial m : ℝ≥0∞))⁻¹ := by
  intro μFin
  let S (σ : Equiv.Perm (Fin m)) : Set (Fin m → ℝ) :=
    {f : Fin m → ℝ | ∀ i j : Fin m, i < j → f (σ j) < f (σ i)}
  have hS_meas : ∀ σ, MeasurableSet (S σ) := by
    intro σ
    have hEq : S σ = ⋂ i : Fin m, ⋂ j : Fin m,
        if i < j then {f : Fin m → ℝ | f (σ j) < f (σ i)} else Set.univ := by
      ext f
      simp only [S, Set.mem_setOf_eq, Set.mem_iInter]
      constructor
      · intro h i j
        by_cases hij : i < j
        · rw [if_pos hij]; exact h i j hij
        · rw [if_neg hij]; trivial
      · intro h i j hij; have h' := h i j; rwa [if_pos hij] at h'
    rw [hEq]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    split_ifs
    · exact measurableSet_lt (measurable_pi_apply (σ j)) (measurable_pi_apply (σ i))
    · exact MeasurableSet.univ
  have hS_disj : Pairwise (fun σ₁ σ₂ => Disjoint (S σ₁) (S σ₂)) := by
    intro σ₁ σ₂ hne
    rw [Set.disjoint_left]
    intro f hf₁ hf₂
    apply hne
    suffices h_eq : ∀ n : ℕ, ∀ k : Fin m, k.val = n → σ₁ k = σ₂ k by
      exact Equiv.ext fun k => h_eq k.val k rfl
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro k hk
        by_contra hk_ne
        have hlt1 : k < σ₂.symm (σ₁ k) := by
          rcases lt_trichotomy k (σ₂.symm (σ₁ k)) with hlt | hEq | hgt
          · exact hlt
          · exact False.elim (hk_ne (by simpa using congrArg σ₂ hEq.symm))
          · have hprev := ih (σ₂.symm (σ₁ k)).val (by rw [← hk]; exact hgt) (σ₂.symm (σ₁ k)) rfl
            simp only [Equiv.apply_symm_apply] at hprev
            exact False.elim (ne_of_gt hgt (σ₁.injective hprev.symm))
        have hlt2 : k < σ₁.symm (σ₂ k) := by
          rcases lt_trichotomy k (σ₁.symm (σ₂ k)) with hlt | hEq | hgt
          · exact hlt
          · exact False.elim (hk_ne (by simpa using congrArg σ₁ hEq))
          · have hprev := ih (σ₁.symm (σ₂ k)).val (by rw [← hk]; exact hgt) (σ₁.symm (σ₂ k)) rfl
            simp only [Equiv.apply_symm_apply] at hprev
            exact False.elim (ne_of_gt hgt (σ₂.injective hprev))
        have hf_lt1 : f (σ₁ k) < f (σ₂ k) := by
          have h := hf₂ k (σ₂.symm (σ₁ k)) hlt1
          simpa using h
        have hf_lt2 : f (σ₂ k) < f (σ₁ k) := by
          have h := hf₁ k (σ₁.symm (σ₂ k)) hlt2
          simpa using h
        exact lt_asymm hf_lt1 hf_lt2
  have hS_eq : ∀ σ : Equiv.Perm (Fin m), μFin (S σ) = μFin (S 1) := by
    intro σ
    let cg := MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) σ.symm
    have hmap : μFin.map cg = μFin :=
      Measure.infinitePi_map_piCongrLeft (fun _ : Fin m => u01) σ.symm
    have hpre : cg ⁻¹' (S 1) = S σ := by
      ext f
      simp [cg, S, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
    rw [← hpre, ← Measure.map_apply cg.measurable (hS_meas 1), hmap]
  have hsum : (Nat.factorial m : ℝ≥0∞) * μFin (S 1) ≤ 1 := by
    have hcard : (Finset.univ : Finset (Equiv.Perm (Fin m))).card = Nat.factorial m := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    calc (Nat.factorial m : ℝ≥0∞) * μFin (S 1)
        = ∑ _σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))), μFin (S 1) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ = ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))), μFin (S σ) :=
            Finset.sum_congr rfl fun σ _ => (hS_eq σ).symm
      _ = μFin (⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))), S σ) :=
            (measure_biUnion_finset (fun a _ b _ hab => hS_disj hab) (fun σ _ => hS_meas σ)).symm
      _ ≤ μFin Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  have hfac_ne0 : (Nat.factorial m : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hfac_netop : (Nat.factorial m : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc μFin (S 1) = ((Nat.factorial m : ℝ≥0∞))⁻¹ * ((Nat.factorial m : ℝ≥0∞) * μFin (S 1)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hfac_ne0 hfac_netop, one_mul]
    _ ≤ ((Nat.factorial m : ℝ≥0∞))⁻¹ * 1 := by gcongr
    _ = ((Nat.factorial m : ℝ≥0∞))⁻¹ := mul_one _

private lemma iidQuantiles_hasDescChain_le {d : ℕ} (M : ℕ) (x : Site d) :
    iidQuantiles d {p | HasDescChain p M x} ≤
      ((2 * d : ℝ≥0∞) ^ M) * ((Nat.factorial (M + 1) : ℝ≥0∞))⁻¹ := by
  have hsub : {p : Site d → ℝ | HasDescChain p M x} ⊆
      ⋃ l ∈ (pathsFrom M x).filter List.Nodup, {p | IsStrictlyDesc p l} := by
    intro p hp
    obtain ⟨l, hl, hdesc⟩ := (hasDescChain_iff_exists_path p M x).mp hp
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hl, nodup_of_isStrictlyDesc hdesc⟩) hdesc
  calc iidQuantiles d {p | HasDescChain p M x}
      ≤ iidQuantiles d (⋃ l ∈ (pathsFrom M x).filter List.Nodup, {p | IsStrictlyDesc p l}) :=
        measure_mono hsub
    _ ≤ ∑ l ∈ (pathsFrom M x).filter List.Nodup, iidQuantiles d {p | IsStrictlyDesc p l} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _l ∈ (pathsFrom M x).filter List.Nodup, ((Nat.factorial (M + 1) : ℝ≥0∞))⁻¹ := by
        refine Finset.sum_le_sum fun l hl => ?_
        rcases Finset.mem_filter.mp hl with ⟨hl_path, hl_nodup⟩
        have hlen : l.length = M + 1 := (head_and_len_of_mem_pathsFrom hl_path).1
        let v : Fin (M + 1) → Site d := fun i => l.get (i.cast hlen.symm)
        have hv : Function.Injective v := fun i j hij =>
          Fin.cast_injective hlen.symm ((List.nodup_iff_injective_get.mp hl_nodup) hij)
        let S1 : Set (Fin (M + 1) → ℝ) :=
          {f : Fin (M + 1) → ℝ | ∀ i j : Fin (M + 1), i < j → f j < f i}
        have hS1_meas : MeasurableSet S1 := by
          have hEq : S1 = ⋂ i : Fin (M + 1), ⋂ j : Fin (M + 1),
              if i < j then {f : Fin (M + 1) → ℝ | f j < f i} else Set.univ := by
            ext f; simp only [S1, Set.mem_setOf_eq, Set.mem_iInter]
            refine ⟨fun h i j => ?_, fun h i j hij => by have h' := h i j; rwa [if_pos hij] at h'⟩
            by_cases hij : i < j
            · rw [if_pos hij]; exact h i j hij
            · rw [if_neg hij]; trivial
          rw [hEq]
          refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
          split_ifs
          · exact measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)
          · exact MeasurableSet.univ
        have hm_ev : Measurable (fun p : Site d → ℝ => fun i : Fin (M + 1) => p (v i)) :=
          measurable_pi_iff.mpr fun i => measurable_pi_apply (v i)
        have hinc : {p : Site d → ℝ | IsStrictlyDesc p l} ⊆
            (fun p : Site d → ℝ => fun i : Fin (M + 1) => p (v i)) ⁻¹' S1 := by
          intro p hp i j hij
          exact get_strictAnti_of_isStrictlyDesc hp (i.cast hlen.symm) (j.cast hlen.symm) hij
        calc iidQuantiles d {p | IsStrictlyDesc p l}
            ≤ iidQuantiles d ((fun p : Site d → ℝ => fun i : Fin (M + 1) => p (v i)) ⁻¹' S1) :=
              measure_mono hinc
          _ = ((iidQuantiles d).map (fun p : Site d → ℝ => fun i : Fin (M + 1) => p (v i))) S1 :=
              (Measure.map_apply hm_ev hS1_meas).symm
          _ = (Measure.infinitePi (fun _ : Fin (M + 1) => u01)) S1 := by
              rw [iidQuantiles_map_injective hv]
          _ ≤ ((Nat.factorial (M + 1) : ℝ≥0∞))⁻¹ := simplex_measure_le_inv_factorial (M + 1)
    _ ≤ ((2 * d : ℝ≥0∞) ^ M) * ((Nat.factorial (M + 1) : ℝ≥0∞))⁻¹ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hc : (((pathsFrom M x).filter List.Nodup).card : ℝ≥0∞) ≤ (2 * d : ℝ≥0∞) ^ M := by
          have hnat : ((pathsFrom M x).filter List.Nodup).card ≤ (2 * d) ^ M :=
            (Finset.card_filter_le _ _).trans (card_pathsFrom_le M x)
          exact_mod_cast hnat
        gcongr

private lemma pow_div_succ_factorial_small (C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ((C : ℝ) ^ M) / (Nat.factorial (M + 1) : ℝ) ≤ ε := by
  let K : ℕ := 2 * C + 1
  let a (m : ℕ) : ℝ := ((C : ℝ) ^ m) / (Nat.factorial m : ℝ)
  have ha_nonneg : ∀ m, 0 ≤ a m := fun m => by positivity
  have ha_step : ∀ j : ℕ, a (K + j) ≤ a K * ((1 / 2 : ℝ) ^ j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
        have hrec : a (K + j + 1) = a (K + j) * ((C : ℝ) / ((K + j + 1 : ℕ) : ℝ)) := by
          dsimp only [a]
          rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
          ring
        have hhalf : (C : ℝ) / ((K + j + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
          have hpos : (0 : ℝ) < ((K + j + 1 : ℕ) : ℝ) := by positivity
          rw [div_le_iff₀ hpos]
          have hK : 2 * (C : ℝ) ≤ ((K + j + 1 : ℕ) : ℝ) := by
            have hnat : 2 * C ≤ K + j + 1 := by omega
            exact_mod_cast hnat
          linarith
        change a (K + j + 1) ≤ a K * (1 / 2 : ℝ) ^ (j + 1)
        rw [hrec, pow_succ]
        calc a (K + j) * ((C : ℝ) / ((K + j + 1 : ℕ) : ℝ))
            ≤ (a K * (1 / 2 : ℝ) ^ j) * (1 / 2) :=
              mul_le_mul ih hhalf (by positivity) (by positivity)
          _ = a K * ((1 / 2 : ℝ) ^ j * (1 / 2)) := by ring
  have h2pow : ∀ j : ℕ, (j : ℝ) + 1 ≤ (2 : ℝ) ^ j := by
    intro j
    have hnat : j + 1 ≤ 2 ^ j := Nat.succ_le_of_lt Nat.lt_two_pow_self
    exact_mod_cast hnat
  obtain ⟨j, hj⟩ := exists_nat_gt (a K / ε)
  refine ⟨K + j, ?_⟩
  have hle_a : ((C : ℝ) ^ (K + j)) / (Nat.factorial (K + j + 1) : ℝ) ≤ a (K + j) := by
    dsimp only [a]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact_mod_cast Nat.factorial_le (Nat.le_succ (K + j))
  have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hpow_le : (1 / 2 : ℝ) ^ j ≤ 1 / ((j : ℝ) + 1) := by
    rw [one_div_pow, one_div, one_div]
    exact inv_anti₀ hj_pos (h2pow j)
  calc ((C : ℝ) ^ (K + j)) / (Nat.factorial (K + j + 1) : ℝ)
      ≤ a (K + j) := hle_a
    _ ≤ a K * (1 / 2 : ℝ) ^ j := ha_step j
    _ ≤ a K * (1 / ((j : ℝ) + 1)) := mul_le_mul_of_nonneg_left hpow_le (ha_nonneg K)
    _ ≤ ε := by
        rw [mul_one_div, div_le_iff₀ hj_pos]
        have h1 : a K < (j : ℝ) * ε := (div_lt_iff₀ hε).mp hj
        linarith

theorem iidQuantiles_goodPrio (d : ℕ) :
    iidQuantiles d {p | GoodPrio p} = 1 := by
  suffices hcompl : iidQuantiles d ({p : Site d → ℝ | GoodPrio p}ᶜ) = 0 by
    exact prob_compl_eq_zero_iff measurableSet_goodPrio |>.mp hcompl
  have hsub : ({p : Site d → ℝ | GoodPrio p}ᶜ) ⊆
      (⋃ x : Site d, ⋃ y ∈ nnNeighbors x, {p | p x = p y}) ∪
        (⋃ x : Site d, ⋂ M : ℕ, {p | HasDescChain p M x}) := by
    intro p hp
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, GoodPrio, not_and_or] at hp
    rcases hp with h1 | h2
    · push_neg at h1
      rcases h1 with ⟨x, y, hy, heq⟩
      exact Or.inl (Set.mem_iUnion.mpr ⟨x, Set.mem_biUnion hy heq⟩)
    · push_neg at h2
      rcases h2 with ⟨x, hall⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨x, Set.mem_iInter.mpr hall⟩)
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · refine measure_iUnion_null fun x => (measure_biUnion_null_iff (nnNeighbors x).countable_toSet).mpr ?_
    intro y hy
    exact iidQuantiles_eq_zero_of_ne (ne_of_mem_nnNeighbors hy).symm
  · refine measure_iUnion_null fun x => ?_
    by_contra hne
    have hpos : 0 < (iidQuantiles d (⋂ M : ℕ, {p | HasDescChain p M x})).toReal :=
      ENNReal.toReal_pos hne (measure_ne_top _ _)
    obtain ⟨M, hM⟩ := pow_div_succ_factorial_small (2 * d) (half_pos hpos)
    have h1 : iidQuantiles d (⋂ m : ℕ, {p | HasDescChain p m x}) ≤
        ((2 * d : ℝ≥0∞) ^ M) * ((Nat.factorial (M + 1) : ℝ≥0∞))⁻¹ :=
      (measure_mono (Set.iInter_subset _ M)).trans (iidQuantiles_hasDescChain_le M x)
    have hnt : ((2 * d : ℝ≥0∞) ^ M) * ((Nat.factorial (M + 1) : ℝ≥0∞))⁻¹ ≠ ⊤ :=
      ENNReal.mul_ne_top
        (ENNReal.pow_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top d)))
        (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
    have htr := ENNReal.toReal_mono hnt h1
    have hval : (((2 * d : ℝ≥0∞) ^ M) * ((Nat.factorial (M + 1) : ℝ≥0∞))⁻¹).toReal =
        (((2 * d : ℕ) : ℝ) ^ M) / (Nat.factorial (M + 1) : ℝ) := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast, div_eq_mul_inv]
      push_cast; ring
    rw [hval] at htr
    linarith

/-! ### Part 3: Independent Channel Splitting on `Measure.infinitePi` and `iidSiteLabels d` -/

private lemma mcomp {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {u : β → γ} {v : α → β} (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun a => u (v a)) :=
  hu.comp hv

private lemma map_prodMap {α₁ β₁ α₂ β₂ : Type*} [MeasurableSpace α₁] [MeasurableSpace β₁]
    [MeasurableSpace α₂] [MeasurableSpace β₂] (μ : Measure α₁) (ν : Measure β₁)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : α₁ → α₂} {g : β₁ → β₂}
    (hf : Measurable f) (hg : Measurable g) :
    (μ.prod ν).map (Prod.map f g) = (μ.map f).prod (ν.map g) :=
  (prod_map_prod μ ν hf hg).symm

instance instIsProbIidSiteLabels (d : ℕ) : IsProbabilityMeasure (iidSiteLabels d) := by
  change IsProbabilityMeasure
    (Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => u01)
  infer_instance

instance instIsProbIidQuantiles (d : ℕ) : IsProbabilityMeasure (iidQuantiles d) := by
  unfold iidQuantiles; infer_instance

private lemma measure_prodAssoc {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) (τ : Measure γ)
    [SFinite μ] [SFinite ν] [SFinite τ] :
    ((μ.prod ν).prod τ).map (fun q : (α × β) × γ => (q.1.1, (q.1.2, q.2))) =
      μ.prod (ν.prod τ) :=
  Measure.prodAssoc_prod

private lemma measure_prodAssoc_symm {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) (τ : Measure γ)
    [SFinite μ] [SFinite ν] [SFinite τ] :
    (μ.prod (ν.prod τ)).map (fun q : α × (β × γ) => ((q.1, q.2.1), q.2.2)) =
      (μ.prod ν).prod τ := by
  change (μ.prod (ν.prod τ)).map MeasurableEquiv.prodAssoc.symm = (μ.prod ν).prod τ
  rw [← Measure.prodAssoc_prod (μ := μ) (ν := ν) (τ := τ),
    Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable MeasurableEquiv.prodAssoc.measurable,
    MeasurableEquiv.symm_comp_self, Measure.map_id]

/-- Split `(ι → X)` along an index equivalence `e : ι₁ ⊕ ι₂ ≃ ι`. -/
def splitPi {ι₁ ι₂ ι X : Type*} (e : ι₁ ⊕ ι₂ ≃ ι) (f : ι → X) : (ι₁ → X) × (ι₂ → X) :=
  (fun i₁ => f (e (Sum.inl i₁)), fun i₂ => f (e (Sum.inr i₂)))

/-- Inverse of `splitPi e`. -/
def mergePi {ι₁ ι₂ ι X : Type*} (e : ι₁ ⊕ ι₂ ≃ ι) (p : (ι₁ → X) × (ι₂ → X)) : ι → X :=
  fun i => match e.symm i with
    | Sum.inl i₁ => p.1 i₁
    | Sum.inr i₂ => p.2 i₂

lemma measurable_splitPi {ι₁ ι₂ ι X : Type*} [MeasurableSpace X] (e : ι₁ ⊕ ι₂ ≃ ι) :
    Measurable (splitPi (X := X) e) :=
  (measurable_pi_iff.mpr fun i₁ => measurable_pi_apply (e (Sum.inl i₁))).prodMk
    (measurable_pi_iff.mpr fun i₂ => measurable_pi_apply (e (Sum.inr i₂)))

lemma measurable_mergePi {ι₁ ι₂ ι X : Type*} [MeasurableSpace X] (e : ι₁ ⊕ ι₂ ≃ ι) :
    Measurable (mergePi (X := X) e) := by
  refine measurable_pi_iff.mpr fun i => ?_
  dsimp only [mergePi]
  cases e.symm i with
  | inl i₁ => exact (measurable_pi_apply i₁).comp measurable_fst
  | inr i₂ => exact (measurable_pi_apply i₂).comp measurable_snd

lemma splitPi_comp_mergePi {ι₁ ι₂ ι X : Type*} (e : ι₁ ⊕ ι₂ ≃ ι) :
    (splitPi (X := X) e) ∘ (mergePi (X := X) e) = id := by
  funext ⟨f₁, f₂⟩
  ext i₁ <;> simp [splitPi, mergePi]

theorem infinitePi_map_splitPi {ι₁ ι₂ ι X : Type*} [MeasurableSpace X]
    (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)] (e : ι₁ ⊕ ι₂ ≃ ι) :
    (Measure.infinitePi μ).map (splitPi e) =
      (Measure.infinitePi (fun i₁ => μ (e (Sum.inl i₁)))).prod
        (Measure.infinitePi (fun i₂ => μ (e (Sum.inr i₂)))) := by
  let ν₁ := Measure.infinitePi (fun i₁ => μ (e (Sum.inl i₁)))
  let ν₂ := Measure.infinitePi (fun i₂ => μ (e (Sum.inr i₂)))
  suffices hmerge : (ν₁.prod ν₂).map (mergePi e) = Measure.infinitePi μ by
    rw [← hmerge, Measure.map_map (measurable_splitPi e) (measurable_mergePi e),
      splitPi_comp_mergePi, Measure.map_id]
  refine Measure.eq_infinitePi μ fun s t ht => ?_
  classical
  rw [Measure.map_apply (measurable_mergePi e)
    (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  let s₁ : Finset ι₁ :=
    (s.image e.symm).biUnion (fun u => match u with | Sum.inl i₁ => {i₁} | Sum.inr _ => ∅)
  let s₂ : Finset ι₂ :=
    (s.image e.symm).biUnion (fun u => match u with | Sum.inl _ => ∅ | Sum.inr i₂ => {i₂})
  have hs₁ : ∀ i₁, i₁ ∈ s₁ ↔ e (Sum.inl i₁) ∈ s := by
    intro i₁
    simp only [s₁, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨u, ⟨i, hi, rfl⟩, hu⟩
      cases h : e.symm i with
      | inl j₁ =>
          rw [h, Finset.mem_singleton] at hu; subst hu
          have hie : e (Sum.inl i₁) = i := by rw [← h, e.apply_symm_apply]
          rwa [hie]
      | inr _ => rw [h] at hu; simp at hu
    · intro hi
      exact ⟨Sum.inl i₁, ⟨e (Sum.inl i₁), hi, e.symm_apply_apply _⟩, Finset.mem_singleton_self _⟩
  have hs₂ : ∀ i₂, i₂ ∈ s₂ ↔ e (Sum.inr i₂) ∈ s := by
    intro i₂
    simp only [s₂, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨u, ⟨i, hi, rfl⟩, hu⟩
      cases h : e.symm i with
      | inl _ => rw [h] at hu; simp at hu
      | inr j₂ =>
          rw [h, Finset.mem_singleton] at hu; subst hu
          have hie : e (Sum.inr i₂) = i := by rw [← h, e.apply_symm_apply]
          rwa [hie]
    · intro hi
      exact ⟨Sum.inr i₂, ⟨e (Sum.inr i₂), hi, e.symm_apply_apply _⟩, Finset.mem_singleton_self _⟩
  have hpre : (mergePi e) ⁻¹' Set.pi (s : Set ι) t =
      (Set.pi (s₁ : Set ι₁) (fun i₁ => t (e (Sum.inl i₁)))) ×ˢ
        (Set.pi (s₂ : Set ι₂) (fun i₂ => t (e (Sum.inr i₂)))) := by
    ext ⟨f₁, f₂⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, hs₁, hs₂]
    constructor
    · intro hp
      refine ⟨fun i₁ hi₁ => ?_, fun i₂ hi₂ => ?_⟩
      · have h := hp (e (Sum.inl i₁)) hi₁; simpa [mergePi] using h
      · have h := hp (e (Sum.inr i₂)) hi₂; simpa [mergePi] using h
    · rintro ⟨h1, h2⟩ i hi
      unfold mergePi
      cases h : e.symm i with
      | inl i₁ =>
          have hie : e (Sum.inl i₁) = i := by rw [← h, e.apply_symm_apply]
          have hi' : e (Sum.inl i₁) ∈ s := by rwa [hie]
          rw [← hie]; exact h1 i₁ hi'
      | inr i₂ =>
          have hie : e (Sum.inr i₂) = i := by rw [← h, e.apply_symm_apply]
          have hi' : e (Sum.inr i₂) ∈ s := by rwa [hie]
          rw [← hie]; exact h2 i₂ hi'
  rw [hpre, Measure.prod_prod,
    Measure.infinitePi_pi _ (fun i₁ _ => ht _),
    Measure.infinitePi_pi _ (fun i₂ _ => ht _)]
  have hs_union : s = s₁.image (fun i₁ => e (Sum.inl i₁)) ∪
      s₂.image (fun i₂ => e (Sum.inr i₂)) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_image, hs₁, hs₂]
    constructor
    · intro hi
      cases h : e.symm i with
      | inl i₁ =>
          have hie : e (Sum.inl i₁) = i := by rw [← h, e.apply_symm_apply]
          exact Or.inl ⟨i₁, hie.symm ▸ hi, hie⟩
      | inr i₂ =>
          have hie : e (Sum.inr i₂) = i := by rw [← h, e.apply_symm_apply]
          exact Or.inr ⟨i₂, hie.symm ▸ hi, hie⟩
    · rintro (⟨i₁, hi₁, rfl⟩ | ⟨i₂, hi₂, rfl⟩) <;> assumption
  have hdisj : Disjoint (s₁.image (fun i₁ => e (Sum.inl i₁)))
      (s₂.image (fun i₂ => e (Sum.inr i₂))) := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    rcases Finset.mem_image.mp hi₁ with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.mp hi₂ with ⟨i₂, _, hEq⟩
    exact Sum.inl_ne_inr (e.injective hEq.symm)
  conv_rhs => rw [hs_union]
  rw [Finset.prod_union hdisj,
    Finset.prod_image (fun a _ b _ h => Sum.inl_injective (e.injective h)),
    Finset.prod_image (fun a _ b _ h => Sum.inr_injective (e.injective h))]

/-- General index-splitting of `Site d → ℕ → ℝ` (`iidSiteLabels d`) along any `e : α ⊕ β ≃ ℕ`. -/
lemma iidSiteLabels_map_splitNat {d : ℕ} {α β : Type*} (e : α ⊕ β ≃ ℕ) :
    (iidSiteLabels d).map
        (fun l : SiteLabels d => (fun x a => l x (e (Sum.inl a)), fun x b => l x (e (Sum.inr b)))) =
      (Measure.infinitePi (fun _ : Site d => Measure.infinitePi (fun _ : α => u01))).prod
        (Measure.infinitePi (fun _ : Site d => Measure.infinitePi (fun _ : β => u01))) := by
  let eSite : (Site d × α) ⊕ (Site d × β) ≃ Site d × ℕ :=
    { toFun := fun u => match u with
        | Sum.inl (x, a) => (x, e (Sum.inl a))
        | Sum.inr (x, b) => (x, e (Sum.inr b))
      invFun := fun p => match e.symm p.2 with
        | Sum.inl a => Sum.inl (p.1, a)
        | Sum.inr b => Sum.inr (p.1, b)
      left_inv := fun u => by cases u with | inl p => simp | inr p => simp
      right_inv := fun ⟨x, m⟩ => by
        dsimp only
        cases h : e.symm m with
        | inl a => simp [← h]
        | inr b => simp [← h] }
  have hcur_symm : (iidSiteLabels d).map (MeasurableEquiv.curry (Site d) ℕ ℝ).symm =
      Measure.infinitePi (fun _ : Site d × ℕ => u01) :=
    Measure.infinitePi_map_curry_symm (fun _ : Site d => fun _ : ℕ => u01)
  have hcur_α : (Measure.infinitePi (fun _ : Site d × α => u01)).map
      (MeasurableEquiv.curry (Site d) α ℝ) =
      Measure.infinitePi (fun _ : Site d => Measure.infinitePi (fun _ : α => u01)) :=
    Measure.infinitePi_map_curry (fun _ : Site d => fun _ : α => u01)
  have hcur_β : (Measure.infinitePi (fun _ : Site d × β => u01)).map
      (MeasurableEquiv.curry (Site d) β ℝ) =
      Measure.infinitePi (fun _ : Site d => Measure.infinitePi (fun _ : β => u01)) :=
    Measure.infinitePi_map_curry (fun _ : Site d => fun _ : β => u01)
  have hcomp : (fun l : SiteLabels d =>
        (fun x a => l x (e (Sum.inl a)), fun x b => l x (e (Sum.inr b)))) =
      (Prod.map (MeasurableEquiv.curry (Site d) α ℝ) (MeasurableEquiv.curry (Site d) β ℝ)) ∘
        (splitPi eSite) ∘ (MeasurableEquiv.curry (Site d) ℕ ℝ).symm := by
    funext l; rfl
  have hm1 : Measurable (Prod.map (MeasurableEquiv.curry (Site d) α ℝ)
      (MeasurableEquiv.curry (Site d) β ℝ)) :=
    (MeasurableEquiv.curry (Site d) α ℝ).measurable.prodMap
      (MeasurableEquiv.curry (Site d) β ℝ).measurable
  have hm2 : Measurable (splitPi (X := ℝ) eSite) := measurable_splitPi eSite
  have hm3 : Measurable (MeasurableEquiv.curry (Site d) ℕ ℝ).symm :=
    (MeasurableEquiv.curry (Site d) ℕ ℝ).symm.measurable
  rw [hcomp, ← Measure.map_map hm1 (hm2.comp hm3), ← Measure.map_map hm2 hm3, hcur_symm,
    infinitePi_map_splitPi (fun _ : Site d × ℕ => u01) eSite,
    map_prodMap _ _ (MeasurableEquiv.curry (Site d) α ℝ).measurable
      (MeasurableEquiv.curry (Site d) β ℝ).measurable,
    hcur_α, hcur_β]

/-- Even-index sub-array of `SiteLabels d`. -/
def evenLabels {d : ℕ} (s : SiteLabels d) : SiteLabels d := fun x m => s x (2 * m)

/-- Odd-index sub-array of `SiteLabels d`. -/
def oddLabels {d : ℕ} (s : SiteLabels d) : SiteLabels d := fun x m => s x (2 * m + 1)

lemma measurable_evenLabels {d : ℕ} : Measurable (@evenLabels d) :=
  measurable_pi_iff.mpr fun x => measurable_pi_iff.mpr fun m =>
    mcomp (measurable_pi_apply (2 * m)) (measurable_pi_apply x)

lemma measurable_oddLabels {d : ℕ} : Measurable (@oddLabels d) :=
  measurable_pi_iff.mpr fun x => measurable_pi_iff.mpr fun m =>
    mcomp (measurable_pi_apply (2 * m + 1)) (measurable_pi_apply x)

lemma map_evenOddLabels (d : ℕ) :
    (iidSiteLabels d).map (fun s => (evenLabels s, oddLabels s)) =
      (iidSiteLabels d).prod (iidSiteLabels d) := by
  let eEO : ℕ ⊕ ℕ ≃ ℕ :=
    { toFun := fun u => match u with | Sum.inl m => 2 * m | Sum.inr m => 2 * m + 1
      invFun := fun k => if k % 2 = 0 then Sum.inl (k / 2) else Sum.inr (k / 2)
      left_inv := fun u => by
        cases u with
        | inl m =>
            dsimp only; have h0 : (2 * m) % 2 = 0 := by omega
            rw [if_pos h0]; congr 1; omega
        | inr m =>
            dsimp only; have h1 : (2 * m + 1) % 2 ≠ 0 := by omega
            rw [if_neg h1]; congr 1; omega
      right_inv := fun k => by
        dsimp only
        by_cases hk : k % 2 = 0 <;> simp [hk] <;> omega }
  exact iidSiteLabels_map_splitNat eEO

/-- Priority field extracted from channel `0` of `s : SiteLabels d`. -/
def prioFromSweep {d : ℕ} (s : SiteLabels d) : Site d → ℝ := fun x => s x 0

/-- Remaining labels after removing channel `0` of `s : SiteLabels d`. -/
def restFromSweep {d : ℕ} (s : SiteLabels d) : SiteLabels d := fun x m => s x (m + 1)

lemma measurable_prioFromSweep {d : ℕ} : Measurable (@prioFromSweep d) :=
  measurable_pi_iff.mpr fun x => mcomp (measurable_pi_apply 0) (measurable_pi_apply x)

lemma measurable_restFromSweep {d : ℕ} : Measurable (@restFromSweep d) :=
  measurable_pi_iff.mpr fun x => measurable_pi_iff.mpr fun m =>
    mcomp (measurable_pi_apply (m + 1)) (measurable_pi_apply x)

lemma map_prioRestFromSweep (d : ℕ) :
    (iidSiteLabels d).map (fun s => (prioFromSweep s, restFromSweep s)) =
      (iidQuantiles d).prod (iidSiteLabels d) := by
  let e0 : Unit ⊕ ℕ ≃ ℕ :=
    { toFun := fun u => match u with | Sum.inl () => 0 | Sum.inr m => m + 1
      invFun := fun k => match k with | 0 => Sum.inl () | m + 1 => Sum.inr m
      left_inv := fun u => by cases u with | inl u => cases u; rfl | inr m => rfl
      right_inv := fun k => by cases k <;> rfl }
  have h1 := iidSiteLabels_map_splitNat (d := d) e0
  let unUnit : (Site d → Unit → ℝ) → (Site d → ℝ) := fun f x => f x ()
  have hm_un : Measurable unUnit :=
    measurable_pi_iff.mpr fun x => mcomp (measurable_pi_apply ()) (measurable_pi_apply x)
  have hun_map : (Measure.infinitePi (fun _ : Site d => Measure.infinitePi (fun _ : Unit => u01))).map
      unUnit = iidQuantiles d := by
    have hEq : unUnit = fun f : Site d → Unit → ℝ => fun x : Site d => f x () := rfl
    rw [hEq, Measure.infinitePi_map_pi (μ := fun _ : Site d => Measure.infinitePi (fun _ : Unit => u01))
      (fun _ => measurable_pi_apply ())]
    simp only [Measure.infinitePi_map_eval]
    rfl
  have hcomp : (fun s : SiteLabels d => (prioFromSweep s, restFromSweep s)) =
      (Prod.map unUnit id) ∘
        (fun l : SiteLabels d => (fun x a => l x (e0 (Sum.inl a)), fun x b => l x (e0 (Sum.inr b)))) :=
    rfl
  have hm_sp : Measurable (fun l : SiteLabels d =>
      (fun x a => l x (e0 (Sum.inl a)), fun x b => l x (e0 (Sum.inr b)))) :=
    (measurable_pi_iff.mpr fun x => measurable_pi_iff.mpr fun a =>
      mcomp (measurable_pi_apply (e0 (Sum.inl a))) (measurable_pi_apply x)).prodMk
      (measurable_pi_iff.mpr fun x => measurable_pi_iff.mpr fun b =>
        mcomp (measurable_pi_apply (e0 (Sum.inr b))) (measurable_pi_apply x))
  rw [hcomp, ← Measure.map_map (hm_un.prodMap measurable_id) hm_sp, h1,
    map_prodMap _ _ hm_un measurable_id, hun_map, Measure.map_id]
  rfl

/-- Law of an i.i.d. rejection-sampling trial stream `ℕ → Spin n × ℝ` at a single site. -/
def trialStreamLaw (n : ℕ) : Measure (ℕ → Spin n × ℝ) :=
  Measure.infinitePi (fun _ : ℕ => (uniformSpin n).prod u01)

/-- Law of independent rejection-sampling trial streams across all sites of `ℤ^d`. -/
def fieldTrialLaw (d n : ℕ) : Measure (Site d → ℕ → Spin n × ℝ) :=
  Measure.infinitePi (fun _ : Site d => trialStreamLaw n)

instance instIsProbTrialStreamLaw (n : ℕ) [IsProbabilityMeasure (uniformSpin n)] :
    IsProbabilityMeasure (trialStreamLaw n) := by
  unfold trialStreamLaw; infer_instance

instance instIsProbFieldTrialLaw (d n : ℕ) [IsProbabilityMeasure (uniformSpin n)] :
    IsProbabilityMeasure (fieldTrialLaw d n) := by
  unfold fieldTrialLaw; infer_instance

/-- Decode a single site's `ℕ → ℝ` label stream into `ℕ → Spin n × ℝ` trials via `samp`. -/
def decodeSiteTrials {n : ℕ} (samp : ℝ × ℝ → Spin n) (f : ℕ → ℝ) : ℕ → Spin n × ℝ :=
  fun t => (samp (f (3 * t), f (3 * t + 1)), f (3 * t + 2))

/-- Decode `SiteLabels d` sitewise into `Site d → ℕ → Spin n × ℝ` trials via `samp`. -/
def decodeTrials {d n : ℕ} (samp : ℝ × ℝ → Spin n) (s : SiteLabels d) :
    Site d → ℕ → Spin n × ℝ :=
  fun x => decodeSiteTrials samp (s x)

lemma measurable_decodeSiteTrials {n : ℕ} {samp : ℝ × ℝ → Spin n} (hsamp : Measurable samp) :
    Measurable (decodeSiteTrials samp) :=
  measurable_pi_iff.mpr fun t =>
    (mcomp hsamp ((measurable_pi_apply (3 * t)).prodMk (measurable_pi_apply (3 * t + 1)))).prodMk
      (measurable_pi_apply (3 * t + 2))

lemma measurable_decodeTrials {d n : ℕ} {samp : ℝ × ℝ → Spin n} (hsamp : Measurable samp) :
    Measurable (decodeTrials (d := d) samp) :=
  measurable_pi_iff.mpr fun x => mcomp (measurable_decodeSiteTrials hsamp) (measurable_pi_apply x)

private lemma map_fin3_triple :
    (Measure.infinitePi (fun _ : Fin 3 => u01)).map
        (fun v : Fin 3 → ℝ => ((v 0, v 1), v 2)) =
      (u01.prod u01).prod u01 := by
  let e12 : Fin 2 ⊕ Unit ≃ Fin 3 :=
    { toFun := fun u => match u with
        | Sum.inl ⟨0, _⟩ => 0
        | Sum.inl ⟨1, _⟩ => 1
        | Sum.inr () => 2
      invFun := fun i => match i with
        | ⟨0, _⟩ => Sum.inl 0
        | ⟨1, _⟩ => Sum.inl 1
        | ⟨2, _⟩ => Sum.inr ()
      left_inv := fun u => by
        cases u with
        | inl j => fin_cases j <;> rfl
        | inr u => cases u; rfl
      right_inv := fun i => by fin_cases i <;> rfl }
  let e01 : Unit ⊕ Unit ≃ Fin 2 :=
    { toFun := fun u => match u with | Sum.inl () => 0 | Sum.inr () => 1
      invFun := fun j => match j with | ⟨0, _⟩ => Sum.inl () | ⟨1, _⟩ => Sum.inr ()
      left_inv := fun u => by cases u with | inl u => cases u; rfl | inr u => cases u; rfl
      right_inv := fun j => by fin_cases j <;> rfl }
  have h1 := infinitePi_map_splitPi (fun _ : Fin 3 => u01) e12
  have h2 := infinitePi_map_splitPi (fun _ : Fin 2 => u01) e01
  let evU : (Unit → ℝ) → ℝ := fun f => f ()
  have hm_evU : Measurable evU := measurable_pi_apply ()
  have hevU : (Measure.infinitePi (fun _ : Unit => u01)).map evU = u01 :=
    Measure.infinitePi_map_eval (fun _ : Unit => u01) ()
  have hpair : (Measure.infinitePi (fun _ : Fin 2 => u01)).map (fun w : Fin 2 → ℝ => (w 0, w 1)) =
      u01.prod u01 := by
    have hc : (fun w : Fin 2 → ℝ => (w 0, w 1)) = (Prod.map evU evU) ∘ (splitPi e01) := rfl
    rw [hc, ← Measure.map_map (hm_evU.prodMap hm_evU) (measurable_splitPi e01), h2,
      map_prodMap _ _ hm_evU hm_evU, hevU]
  have hm_pair : Measurable (fun w : Fin 2 → ℝ => (w 0, w 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hc3 : (fun v : Fin 3 → ℝ => ((v 0, v 1), v 2)) =
      (Prod.map (fun w : Fin 2 → ℝ => (w 0, w 1)) evU) ∘ (splitPi e12) := rfl
  rw [hc3, ← Measure.map_map (hm_pair.prodMap hm_evU) (measurable_splitPi e12), h1,
    map_prodMap _ _ hm_pair hm_evU, hpair, hevU]

lemma map_decodeTrials {d n : ℕ} {samp : ℝ × ℝ → Spin n}
    (hsamp_meas : Measurable samp) (hsamp_map : (u01.prod u01).map samp = uniformSpin n) :
    (iidSiteLabels d).map (decodeTrials samp) = fieldTrialLaw d n := by
  haveI : IsProbabilityMeasure (uniformSpin n) := by
    rw [← hsamp_map]
    exact ⟨by rw [Measure.map_apply hsamp_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  suffices hsite : (Measure.infinitePi (fun _ : ℕ => u01)).map (decodeSiteTrials samp) =
      trialStreamLaw n by
    unfold iidSiteLabels decodeTrials fieldTrialLaw
    change (Measure.infinitePi (fun _ : Site d => Measure.infinitePi (fun _ : ℕ => u01))).map
      (fun s x => decodeSiteTrials samp (s x)) = _
    rw [Measure.infinitePi_map_pi (μ := fun _ : Site d => Measure.infinitePi (fun _ : ℕ => u01))
      (fun _ => measurable_decodeSiteTrials hsamp_meas)]
    simp_rw [hsite]
  let e3 : ℕ × Fin 3 ≃ ℕ :=
    { toFun := fun p => 3 * p.1 + p.2.val
      invFun := fun m => (m / 3, ⟨m % 3, Nat.mod_lt m (by decide)⟩)
      left_inv := fun ⟨t, ⟨j, hj⟩⟩ => by
        ext <;> dsimp only <;> omega
      right_inv := fun m => by dsimp only; omega }
  let cg3 := MeasurableEquiv.piCongrLeft (fun _ : ℕ × Fin 3 => ℝ) e3.symm
  have hcg : (Measure.infinitePi (fun _ : ℕ => u01)).map cg3 =
      Measure.infinitePi (fun _ : ℕ × Fin 3 => u01) :=
    Measure.infinitePi_map_piCongrLeft (fun _ : ℕ × Fin 3 => u01) e3.symm
  have hcur : (Measure.infinitePi (fun _ : ℕ × Fin 3 => u01)).map
      (MeasurableEquiv.curry ℕ (Fin 3) ℝ) =
      Measure.infinitePi (fun _ : ℕ => Measure.infinitePi (fun _ : Fin 3 => u01)) :=
    Measure.infinitePi_map_curry (fun _ : ℕ => fun _ : Fin 3 => u01)
  let step1 : (Fin 3 → ℝ) → Spin n × ℝ := fun v => (samp (v 0, v 1), v 2)
  have hm_step1 : Measurable step1 :=
    (mcomp hsamp_meas ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))).prodMk
      (measurable_pi_apply 2)
  have hstep1_map : (Measure.infinitePi (fun _ : Fin 3 => u01)).map step1 =
      (uniformSpin n).prod u01 := by
    have hc : step1 = (Prod.map samp id) ∘ (fun v : Fin 3 → ℝ => ((v 0, v 1), v 2)) := rfl
    have hm_tr : Measurable (fun v : Fin 3 → ℝ => ((v 0, v 1), v 2)) :=
      ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)).prodMk (measurable_pi_apply 2)
    rw [hc, ← Measure.map_map (hsamp_meas.prodMap measurable_id) hm_tr,
      map_fin3_triple, map_prodMap (u01.prod u01) u01 hsamp_meas measurable_id,
      hsamp_map, Measure.map_id]
  have hcomp : decodeSiteTrials samp =
      (fun g : ℕ → Fin 3 → ℝ => fun t => step1 (g t)) ∘
        (MeasurableEquiv.curry ℕ (Fin 3) ℝ) ∘ cg3 := by
    funext f t
    simp [decodeSiteTrials, step1, cg3, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply, e3]
  have hm_pi : Measurable (fun g : ℕ → Fin 3 → ℝ => fun t => step1 (g t)) :=
    measurable_pi_iff.mpr fun t => mcomp hm_step1 (measurable_pi_apply t)
  have hm_cur : Measurable (MeasurableEquiv.curry ℕ (Fin 3) ℝ) :=
    (MeasurableEquiv.curry ℕ (Fin 3) ℝ).measurable
  have hm_e3 : Measurable cg3 := cg3.measurable
  rw [hcomp, ← Measure.map_map hm_pi (hm_cur.comp hm_e3), ← Measure.map_map hm_cur hm_e3, hcg,
    hcur, Measure.infinitePi_map_pi (μ := fun _ : ℕ => Measure.infinitePi (fun _ : Fin 3 => u01))
      (fun _ => hm_step1)]
  simp_rw [hstep1_map]
  rfl

/-! ### Part 4: Single-Site Gibbs Rejection Sampler and Color-Pass DLR Preservation -/

/-- Single-site interaction energy `β ∑_{y ~ x} s · ω_y`. -/
def singleSiteEnergy {d n : ℕ} (β : ℝ) (x : Site d) (ω : Config d n) (s : Spin n) : ℝ :=
  β * ∑ y ∈ nnNeighbors x, spinDot s (ω y)

/-- Single-site Gibbs rejection acceptance probability `exp(β ∑_{y ~ x} (s · ω_y - 1))`. -/
def acceptProb {d n : ℕ} (β : ℝ) (x : Site d) (ω : Config d n) (s : Spin n) : ℝ :=
  Real.exp (β * ∑ y ∈ nnNeighbors x, (spinDot s (ω y) - 1))

lemma continuous_acceptProb_joint {d n : ℕ} (β : ℝ) (x : Site d) :
    Continuous (fun p : Config d n × Spin n => acceptProb β x p.1 p.2) := by
  unfold acceptProb
  refine Real.continuous_exp.comp (continuous_const.mul ?_)
  refine continuous_finset_sum _ fun y _ => ?_
  exact (continuous_spinDot_pair.comp (continuous_snd.prodMk
    ((continuous_apply y).comp continuous_fst))).sub continuous_const

lemma measurable_acceptProb_comp {α : Type*} [MeasurableSpace α] {d n : ℕ} (β : ℝ) (x : Site d)
    {f : α → Config d n} {g : α → Spin n} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => acceptProb β x (f a) (g a)) :=
  mcomp (u := fun p : Config d n × Spin n => acceptProb β x p.1 p.2)
    (v := fun a => (f a, g a))
    (continuous_acceptProb_joint β x).measurable (hf.prodMk hg)

lemma continuous_acceptProb {d n : ℕ} (β : ℝ) (x : Site d) (ω : Config d n) :
    Continuous (acceptProb β x ω) := by
  unfold acceptProb
  refine Real.continuous_exp.comp (continuous_const.mul ?_)
  refine continuous_finset_sum _ fun y _ => ?_
  exact (continuous_spinDot_pair.comp (continuous_id.prodMk continuous_const)).sub continuous_const

lemma acceptProb_pos {d n : ℕ} (β : ℝ) (x : Site d) (ω : Config d n) (s : Spin n) :
    0 < acceptProb β x ω s :=
  Real.exp_pos _

lemma acceptProb_le_one {d n : ℕ} {β : ℝ} (hβ : 0 ≤ β) (x : Site d) (ω : Config d n)
    (s : Spin n) :
    acceptProb β x ω s ≤ 1 := by
  unfold acceptProb
  rw [Real.exp_le_one_iff]
  refine mul_nonpos_of_nonneg_of_nonpos hβ (Finset.sum_nonpos fun y _ => ?_)
  have h1 := (abs_le.mp (abs_spinDot_le_one s (ω y))).2
  linarith

lemma exp_neg_four_d_beta_le_acceptProb {d n : ℕ} {β : ℝ} (hβ : 0 ≤ β) (x : Site d)
    (ω : Config d n) (s : Spin n) :
    Real.exp (-(4 * (d : ℝ) * β)) ≤ acceptProb β x ω s := by
  unfold acceptProb
  rw [Real.exp_le_exp]
  have hsum : -((2 * (nnNeighbors x).card : ℝ)) ≤ ∑ y ∈ nnNeighbors x, (spinDot s (ω y) - 1) := by
    calc -((2 * (nnNeighbors x).card : ℝ))
        = ∑ _y ∈ nnNeighbors x, (-2 : ℝ) := by simp [mul_comm]
      _ ≤ ∑ y ∈ nnNeighbors x, (spinDot s (ω y) - 1) := by
          refine Finset.sum_le_sum fun y _ => ?_
          have h1 := (abs_le.mp (abs_spinDot_le_one s (ω y))).1
          linarith
  have hcard : ((nnNeighbors x).card : ℝ) ≤ 2 * (d : ℝ) := by
    exact_mod_cast card_nnNeighbors_le x
  nlinarith

lemma acceptProb_eq_const_mul_exp {d n : ℕ} (β : ℝ) (x : Site d) (ω : Config d n) (s : Spin n) :
    acceptProb β x ω s =
      Real.exp (-(β * ((nnNeighbors x).card : ℝ))) * Real.exp (singleSiteEnergy β x ω s) := by
  unfold acceptProb singleSiteEnergy
  rw [← Real.exp_add]
  congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  ring

lemma acceptProb_congr {d n : ℕ} (β : ℝ) (x : Site d) {ω₁ ω₂ : Config d n}
    (h : ∀ y ∈ nnNeighbors x, ω₁ y = ω₂ y) (s : Spin n) :
    acceptProb β x ω₁ s = acceptProb β x ω₂ s := by
  unfold acceptProb
  congr 2
  exact Finset.sum_congr rfl fun y hy => by rw [h y hy]

lemma acceptProb_shift {d n : ℕ} (β : ℝ) (x z : Site d) (ω : Config d n) (s : Spin n) :
    acceptProb β x (shiftSite z ω) s = acceptProb β (x + z) ω s := by
  unfold acceptProb shiftSite
  congr 2
  rw [nnNeighbors_add_right x z, Finset.sum_image (fun a _ b _ hab => add_right_cancel hab)]

/-- Single-site Gibbs rejection sampler on trial stream `τ : ℕ → Spin n × ℝ`. -/
def rejectSample {d n : ℕ} (β : ℝ) (x : Site d) (ω : Config d n)
    (τ : ℕ → Spin n × ℝ) : Spin n :=
  if h : ∃ t : ℕ, (τ t).2 < acceptProb β x ω (τ t).1 then
    (τ (Nat.find h)).1
  else
    ω x

lemma measurable_rejectSample {d n : ℕ} (β : ℝ) (x : Site d) :
    Measurable (fun q : Config d n × (ℕ → Spin n × ℝ) => rejectSample β x q.1 q.2) := by
  let Acc (t : ℕ) : Set (Config d n × (ℕ → Spin n × ℝ)) :=
    {q | (q.2 t).2 < acceptProb β x q.1 (q.2 t).1}
  have hm_s : ∀ t, Measurable (fun q : Config d n × (ℕ → Spin n × ℝ) => (q.2 t).1) := fun t =>
    mcomp measurable_fst (mcomp (measurable_pi_apply t) measurable_snd)
  have hm_u : ∀ t, Measurable (fun q : Config d n × (ℕ → Spin n × ℝ) => (q.2 t).2) := fun t =>
    mcomp measurable_snd (mcomp (measurable_pi_apply t) measurable_snd)
  have hAcc_m : ∀ t, MeasurableSet (Acc t) := fun t =>
    measurableSet_lt (hm_u t) (measurable_acceptProb_comp β x measurable_fst (hm_s t))
  let FirstAt (t : ℕ) : Set (Config d n × (ℕ → Spin n × ℝ)) :=
    Acc t ∩ ⋂ j ∈ Finset.range t, (Acc j)ᶜ
  have hFirst_m : ∀ t, MeasurableSet (FirstAt t) := fun t =>
    (hAcc_m t).inter (Finset.measurableSet_biInter _ fun j _ => (hAcc_m j).compl)
  let NoneAcc : Set (Config d n × (ℕ → Spin n × ℝ)) := ⋂ t : ℕ, (Acc t)ᶜ
  have hNone_m : MeasurableSet NoneAcc := MeasurableSet.iInter fun t => (hAcc_m t).compl
  intro B hB
  have hpre : (fun q : Config d n × (ℕ → Spin n × ℝ) => rejectSample β x q.1 q.2) ⁻¹' B =
      (NoneAcc ∩ {q | q.1 x ∈ B}) ∪ ⋃ t : ℕ, (FirstAt t ∩ {q | (q.2 t).1 ∈ B}) := by
    ext q
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion,
      NoneAcc, FirstAt, Acc, Set.mem_iInter, Set.mem_compl_iff, Set.mem_setOf_eq,
      Finset.mem_range, rejectSample]
    by_cases h : ∃ t : ℕ, (q.2 t).2 < acceptProb β x q.1 (q.2 t).1
    · rw [dif_pos h]
      have hn : ¬ (∀ t : ℕ, ¬ (q.2 t).2 < acceptProb β x q.1 (q.2 t).1) := by
        push_neg; exact h
      simp only [hn, false_and, false_or]
      constructor
      · intro hB'
        exact ⟨Nat.find h, ⟨Nat.find_spec h, fun j hj => Nat.find_min h hj⟩, hB'⟩
      · rintro ⟨t, ⟨ht1, ht2⟩, hBt⟩
        have heq : Nat.find h = t := (Nat.find_eq_iff h).mpr ⟨ht1, ht2⟩
        rwa [heq]
    · rw [dif_neg h]
      have hall : ∀ t : ℕ, ¬ (q.2 t).2 < acceptProb β x q.1 (q.2 t).1 := fun t ht => h ⟨t, ht⟩
      simp only [hall, not_false_eq_true, implies_true, true_and, false_and, exists_false, or_false]
  rw [hpre]
  refine MeasurableSet.union
    (hNone_m.inter ((mcomp (measurable_pi_apply x) measurable_fst) hB)) ?_
  exact MeasurableSet.iUnion fun t => (hFirst_m t).inter (hm_s t hB)

lemma measurable_rejectSample_comp {α : Type*} [MeasurableSpace α] {d n : ℕ} (β : ℝ) (x : Site d)
    {f : α → Config d n} {g : α → ℕ → Spin n × ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => rejectSample β x (f a) (g a)) :=
  mcomp (u := fun q : Config d n × (ℕ → Spin n × ℝ) => rejectSample β x q.1 q.2)
    (v := fun a => (f a, g a))
    (measurable_rejectSample β x) (hf.prodMk hg)

lemma rejectSample_congr_neighbors {d n : ℕ} (β : ℝ) (x : Site d)
    {ω₁ ω₂ : Config d n} (hx : ω₁ x = ω₂ x) (hnb : ∀ y ∈ nnNeighbors x, ω₁ y = ω₂ y)
    (τ : ℕ → Spin n × ℝ) :
    rejectSample β x ω₁ τ = rejectSample β x ω₂ τ := by
  have ha : ∀ s, acceptProb β x ω₁ s = acceptProb β x ω₂ s := acceptProb_congr β x hnb
  unfold rejectSample
  simp_rw [ha, hx]

lemma rejectSample_shift {d n : ℕ} (β : ℝ) (x z : Site d) (ω : Config d n)
    (τ : ℕ → Spin n × ℝ) :
    rejectSample β x (shiftSite z ω) τ = rejectSample β (x + z) ω τ := by
  unfold rejectSample
  simp_rw [acceptProb_shift]
  rfl

private lemma u01_Iio_of_mem_Icc {r : ℝ} (_hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    u01 (Set.Iio r) = ENNReal.ofReal r := by
  rw [u01, Measure.restrict_apply measurableSet_Iio]
  have hEq : Set.Iio r ∩ Set.Icc (0 : ℝ) 1 = Set.Ico 0 r := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
    exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.le.trans hr1⟩⟩
  rw [hEq, Real.volume_Ico, sub_zero]

private lemma one_sub_pow_small {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, (1 - p) ^ N ≤ ε := by
  have h1p : 0 < 1 + p := by linarith
  have hinv : 1 - p ≤ (1 + p)⁻¹ := by
    rw [← one_div, le_div_iff₀ h1p]
    nlinarith
  have hbern : ∀ N : ℕ, 1 + (N : ℝ) * p ≤ (1 + p) ^ N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
        rw [pow_succ, Nat.cast_succ]
        have hm := mul_le_mul_of_nonneg_right ih h1p.le
        nlinarith [sq_nonneg p]
  obtain ⟨N, hN⟩ := exists_nat_gt ((ε⁻¹ - 1) / p)
  refine ⟨N, ?_⟩
  have hNp_pos : 0 < 1 + (N : ℝ) * p := by positivity
  calc (1 - p) ^ N ≤ ((1 + p)⁻¹) ^ N := pow_le_pow_left₀ (by linarith) hinv N
    _ = ((1 + p) ^ N)⁻¹ := inv_pow _ _
    _ ≤ (1 + (N : ℝ) * p)⁻¹ := inv_anti₀ hNp_pos (hbern N)
    _ ≤ ε := by
        rw [inv_le_comm₀ hNp_pos hε]
        have h1 : ε⁻¹ - 1 < (N : ℝ) * p := (div_lt_iff₀ hp0).mp hN
        linarith

/-- Almost-sure acceptance and tie-freeness of `trialStreamLaw n` at fixed `(x, ω)`. -/
lemma trialStreamLaw_accept_and_noTie {d n : ℕ} [IsProbabilityMeasure (uniformSpin n)]
    {β : ℝ} (hβ : 0 ≤ β) (x : Site d) (ω : Config d n) :
    trialStreamLaw n
      {τ | (∃ t : ℕ, (τ t).2 < acceptProb β x ω (τ t).1) ∧
            (∀ t : ℕ, (τ t).2 ≠ acceptProb β x ω (τ t).1)} = 1 := by
  have hm_a : Measurable (acceptProb β x ω) := (continuous_acceptProb β x ω).measurable
  let Acc1 : Set (Spin n × ℝ) := {p | p.2 < acceptProb β x ω p.1}
  have hAcc1_m : MeasurableSet Acc1 :=
    measurableSet_lt measurable_snd (mcomp hm_a measurable_fst)
  let Tie1 : Set (Spin n × ℝ) := {p | p.2 = acceptProb β x ω p.1}
  have hTie1_m : MeasurableSet Tie1 :=
    measurableSet_eq_fun measurable_snd (mcomp hm_a measurable_fst)
  have hTie1_zero : ((uniformSpin n).prod u01) Tie1 = 0 := by
    rw [Measure.prod_apply hTie1_m]
    have hpre : ∀ s : Spin n, Prod.mk s ⁻¹' Tie1 = {acceptProb β x ω s} := fun _ => rfl
    have hslice : ∀ s : Spin n, u01 {acceptProb β x ω s} = 0 := fun s =>
      le_antisymm ((Measure.restrict_apply_le _ _).trans (by rw [Real.volume_singleton])) zero_le'
    simp_rw [hpre, hslice, lintegral_zero]
  have hRej1_le : ((uniformSpin n).prod u01) (Acc1ᶜ) ≤
      ENNReal.ofReal (1 - Real.exp (-(4 * (d : ℝ) * β))) := by
    let p0 : ℝ := Real.exp (-(4 * (d : ℝ) * β))
    have hp0_pos : 0 < p0 := Real.exp_pos _
    have hp0_le1 : p0 ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have h0 : 0 ≤ 4 * (d : ℝ) * β := by positivity
      linarith
    have hAcc1_ge : ENNReal.ofReal p0 ≤ ((uniformSpin n).prod u01) Acc1 := by
      rw [Measure.prod_apply hAcc1_m]
      calc ENNReal.ofReal p0
          = ∫⁻ _s, ENNReal.ofReal p0 ∂(uniformSpin n) := by simp
        _ ≤ ∫⁻ s, u01 (Prod.mk s ⁻¹' Acc1) ∂(uniformSpin n) := by
            refine lintegral_mono fun s => ?_
            have hpre : Prod.mk s ⁻¹' Acc1 = Set.Iio (acceptProb β x ω s) := rfl
            rw [hpre, u01_Iio_of_mem_Icc (acceptProb_pos β x ω s).le (acceptProb_le_one hβ x ω s)]
            exact ENNReal.ofReal_le_ofReal (exp_neg_four_d_beta_le_acceptProb hβ x ω s)
    rw [measure_compl hAcc1_m (measure_ne_top _ _), measure_univ,
      show (1 : ℝ≥0∞) = ENNReal.ofReal 1 from ENNReal.ofReal_one.symm,
      ENNReal.ofReal_sub 1 hp0_pos.le]
    exact tsub_le_tsub_left hAcc1_ge (ENNReal.ofReal 1)
  have hm_good : MeasurableSet
      {τ : ℕ → Spin n × ℝ | (∃ t : ℕ, (τ t).2 < acceptProb β x ω (τ t).1) ∧
        (∀ t : ℕ, (τ t).2 ≠ acceptProb β x ω (τ t).1)} := by
    have hEq : {τ : ℕ → Spin n × ℝ | (∃ t : ℕ, (τ t).2 < acceptProb β x ω (τ t).1) ∧
        (∀ t : ℕ, (τ t).2 ≠ acceptProb β x ω (τ t).1)} =
        (⋃ t : ℕ, (fun τ : ℕ → Spin n × ℝ => τ t) ⁻¹' Acc1) ∩
          (⋂ t : ℕ, ((fun τ : ℕ → Spin n × ℝ => τ t) ⁻¹' Tie1)ᶜ) := by
      ext τ; simp [Acc1, Tie1]
    rw [hEq]
    exact (MeasurableSet.iUnion fun t => measurable_pi_apply t hAcc1_m).inter
      (MeasurableSet.iInter fun t => (measurable_pi_apply t hTie1_m).compl)
  suffices hcompl : trialStreamLaw n
      ({τ : ℕ → Spin n × ℝ | (∃ t : ℕ, (τ t).2 < acceptProb β x ω (τ t).1) ∧
        (∀ t : ℕ, (τ t).2 ≠ acceptProb β x ω (τ t).1)}ᶜ) = 0 by
    exact (prob_compl_eq_zero_iff hm_good).mp hcompl
  have hsub : ({τ : ℕ → Spin n × ℝ | (∃ t : ℕ, (τ t).2 < acceptProb β x ω (τ t).1) ∧
        (∀ t : ℕ, (τ t).2 ≠ acceptProb β x ω (τ t).1)}ᶜ) ⊆
      (⋂ t : ℕ, (fun τ : ℕ → Spin n × ℝ => τ t) ⁻¹' (Acc1ᶜ)) ∪
        (⋃ t : ℕ, (fun τ : ℕ → Spin n × ℝ => τ t) ⁻¹' Tie1) := by
    intro τ hτ
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_and_or] at hτ
    rcases hτ with h1 | h2
    · exact Or.inl (Set.mem_iInter.mpr fun t => fun ha => h1 ⟨t, ha⟩)
    · push_neg at h2
      rcases h2 with ⟨t, ht⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨t, ht⟩)
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · by_contra hne
    have hpos : 0 < (trialStreamLaw n (⋂ t : ℕ, (fun τ : ℕ → Spin n × ℝ => τ t) ⁻¹' (Acc1ᶜ))).toReal :=
      ENNReal.toReal_pos hne (measure_ne_top _ _)
    let p0 : ℝ := Real.exp (-(4 * (d : ℝ) * β))
    have hp0_pos : 0 < p0 := Real.exp_pos _
    have hp0_le1 : p0 ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have h0 : 0 ≤ 4 * (d : ℝ) * β := by positivity
      linarith
    obtain ⟨N, hN⟩ := one_sub_pow_small hp0_pos hp0_le1 (half_pos hpos)
    have hsubN : (⋂ t : ℕ, (fun τ : ℕ → Spin n × ℝ => τ t) ⁻¹' (Acc1ᶜ)) ⊆
        Set.pi (Finset.range N) (fun _ => Acc1ᶜ) := by
      intro τ hτ j _; exact Set.mem_iInter.mp hτ j
    have hmN : trialStreamLaw n (Set.pi (Finset.range N) (fun _ => Acc1ᶜ)) ≤
        (ENNReal.ofReal (1 - p0)) ^ N := by
      rw [trialStreamLaw, Measure.infinitePi_pi _ (fun _ _ => hAcc1_m.compl),
        Finset.prod_const, Finset.card_range]
      exact pow_le_pow_left' hRej1_le N
    have hle := (measure_mono hsubN).trans hmN
    rw [← ENNReal.ofReal_pow (by linarith)] at hle
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [ENNReal.toReal_ofReal (pow_nonneg (by linarith) N)] at htr
    linarith
  · refine measure_iUnion_null fun t => ?_
    rw [← Measure.map_apply (measurable_pi_apply t) hTie1_m,
      show (trialStreamLaw n).map (fun τ : ℕ → Spin n × ℝ => τ t) = (uniformSpin n).prod u01 from
        Measure.infinitePi_map_eval _ t]
    exact hTie1_zero

/-- Exact single-site spin law of `rejectSample`: `(uniformSpin n).tilted (singleSiteEnergy β x ω)`. -/
lemma map_rejectSample_eq_tilted {d n : ℕ} [IsProbabilityMeasure (uniformSpin n)]
    {β : ℝ} (hβ : 0 ≤ β) (x : Site d) (ω : Config d n) :
    (trialStreamLaw n).map (rejectSample β x ω) =
      (uniformSpin n).tilted (singleSiteEnergy β x ω) := by
  have hm_rej : Measurable (rejectSample β x ω) :=
    measurable_rejectSample_comp β x measurable_const measurable_id
  have hcont_a : Continuous (acceptProb β x ω) := continuous_acceptProb β x ω
  have hm_a : Measurable (acceptProb β x ω) := hcont_a.measurable
  let Acc1 : Set (Spin n × ℝ) := {p | p.2 < acceptProb β x ω p.1}
  have hAcc1_m : MeasurableSet Acc1 :=
    measurableSet_lt measurable_snd (mcomp hm_a measurable_fst)
  let q_rej : ℝ≥0∞ := ((uniformSpin n).prod u01) (Acc1ᶜ)
  have hslice_A : ∀ {A : Set (Spin n)}, MeasurableSet A →
      ((uniformSpin n).prod u01) {p : Spin n × ℝ | p.2 < acceptProb β x ω p.1 ∧ p.1 ∈ A} =
        ∫⁻ s in A, ENNReal.ofReal (acceptProb β x ω s) ∂(uniformSpin n) := by
    intro A hA
    have hm_set : MeasurableSet {p : Spin n × ℝ | p.2 < acceptProb β x ω p.1 ∧ p.1 ∈ A} :=
      hAcc1_m.inter (measurable_fst hA)
    rw [Measure.prod_apply hm_set, ← lintegral_indicator hA]
    congr 1; funext s
    by_cases hs : s ∈ A
    · have hpre : Prod.mk s ⁻¹' {p : Spin n × ℝ | p.2 < acceptProb β x ω p.1 ∧ p.1 ∈ A} =
          Set.Iio (acceptProb β x ω s) := by ext u; simp [hs]
      rw [hpre, Set.indicator_of_mem hs,
        u01_Iio_of_mem_Icc (acceptProb_pos β x ω s).le (acceptProb_le_one hβ x ω s)]
    · have hpre : Prod.mk s ⁻¹' {p : Spin n × ℝ | p.2 < acceptProb β x ω p.1 ∧ p.1 ∈ A} = ∅ := by
        ext u; simp [hs]
      rw [hpre, Set.indicator_of_notMem hs, measure_empty]
  have hnone_zero : trialStreamLaw n {τ | ¬ ∃ t : ℕ, (τ t).2 < acceptProb β x ω (τ t).1} = 0 := by
    have hfull := trialStreamLaw_accept_and_noTie hβ x ω
    let GoodT : Set (ℕ → Spin n × ℝ) :=
      {τ | (∃ t : ℕ, (τ t).2 < acceptProb β x ω (τ t).1) ∧
        (∀ t : ℕ, (τ t).2 ≠ acceptProb β x ω (τ t).1)}
    have hm_good : MeasurableSet GoodT := by
      have hTie1_m : MeasurableSet {p : Spin n × ℝ | p.2 = acceptProb β x ω p.1} :=
        measurableSet_eq_fun measurable_snd (mcomp hm_a measurable_fst)
      have hEq : GoodT =
          (⋃ t : ℕ, (fun τ : ℕ → Spin n × ℝ => τ t) ⁻¹' Acc1) ∩
            (⋂ t : ℕ, ((fun τ : ℕ → Spin n × ℝ => τ t) ⁻¹'
              {p : Spin n × ℝ | p.2 = acceptProb β x ω p.1})ᶜ) := by
        ext τ; simp [GoodT, Acc1]
      rw [hEq]
      exact (MeasurableSet.iUnion fun t => measurable_pi_apply t hAcc1_m).inter
        (MeasurableSet.iInter fun t => (measurable_pi_apply t hTie1_m).compl)
    have h0 : trialStreamLaw n (GoodTᶜ) = 0 := (prob_compl_eq_zero_iff hm_good).mpr hfull
    exact measure_mono_null (s := {τ | ¬ ∃ t : ℕ, (τ t).2 < acceptProb β x ω (τ t).1})
      (t := GoodTᶜ) (fun τ hτ hgood => hτ hgood.1) h0
  have hformula : ∀ {A : Set (Spin n)}, MeasurableSet A →
      ((trialStreamLaw n).map (rejectSample β x ω)) A =
        (∑' t : ℕ, q_rej ^ t) *
          ∫⁻ s in A, ENNReal.ofReal (acceptProb β x ω s) ∂(uniformSpin n) := by
    intro A hA
    rw [Measure.map_apply hm_rej hA]
    let E (t : ℕ) : Set (ℕ → Spin n × ℝ) :=
      Set.pi (Finset.range (t + 1)) (fun j =>
        if j = t then {p : Spin n × ℝ | p.2 < acceptProb β x ω p.1 ∧ p.1 ∈ A} else Acc1ᶜ)
    have hE_meas : ∀ t, MeasurableSet (E t) := by
      intro t
      refine MeasurableSet.pi (Finset.range (t + 1)).countable_toSet fun j _ => ?_
      split_ifs
      · exact hAcc1_m.inter (measurable_fst hA)
      · exact hAcc1_m.compl
    have hE_disj : Pairwise (fun t₁ t₂ => Disjoint (E t₁) (E t₂)) := by
      intro t₁ t₂ hne
      rw [Set.disjoint_left]
      intro τ h₁ h₂
      rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
      · have h_acc : τ t₁ ∈ {p : Spin n × ℝ | p.2 < acceptProb β x ω p.1 ∧ p.1 ∈ A} := by
          simpa using h₁ t₁ (Finset.mem_range.mpr (Nat.lt_succ_self t₁))
        have h_rej : τ t₁ ∈ Acc1ᶜ := by
          have := h₂ t₁ (Finset.mem_range.mpr (Nat.lt_succ_of_lt hlt))
          simpa [hlt.ne] using this
        exact h_rej h_acc.1
      · exact hne rfl
      · have h_acc : τ t₂ ∈ {p : Spin n × ℝ | p.2 < acceptProb β x ω p.1 ∧ p.1 ∈ A} := by
          simpa using h₂ t₂ (Finset.mem_range.mpr (Nat.lt_succ_self t₂))
        have h_rej : τ t₂ ∈ Acc1ᶜ := by
          have := h₁ t₂ (Finset.mem_range.mpr (Nat.lt_succ_of_lt hgt))
          simpa [hgt.ne] using this
        exact h_rej h_acc.1
    have hE_val : ∀ t, trialStreamLaw n (E t) =
        q_rej ^ t * ∫⁻ s in A, ENNReal.ofReal (acceptProb β x ω s) ∂(uniformSpin n) := by
      intro t
      rw [trialStreamLaw, Measure.infinitePi_pi _ (fun j _ => by
        split_ifs
        · exact hAcc1_m.inter (measurable_fst hA)
        · exact hAcc1_m.compl)]
      rw [Finset.prod_range_succ]
      have hprod_prev : (∏ j ∈ Finset.range t, ((uniformSpin n).prod u01)
          (if j = t then {p : Spin n × ℝ | p.2 < acceptProb β x ω p.1 ∧ p.1 ∈ A} else Acc1ᶜ)) =
          q_rej ^ t := by
        calc _ = ∏ _j ∈ Finset.range t, q_rej := by
              refine Finset.prod_congr rfl fun j hj => ?_
              rw [if_neg (Finset.mem_range.mp hj).ne]
          _ = q_rej ^ t := by rw [Finset.prod_const, Finset.card_range]
      rw [hprod_prev, if_pos rfl, hslice_A hA]
    have hae : (rejectSample β x ω ⁻¹' A) =ᵐ[trialStreamLaw n] (⋃ t : ℕ, E t) := by
      refine ae_eq_set.mpr ⟨?_, ?_⟩
      · refine measure_mono_null ?_ hnone_zero
        intro τ ⟨hA', hnotU⟩ hex
        apply hnotU
        rw [Set.mem_iUnion]
        refine ⟨Nat.find hex, ?_⟩
        dsimp only [E]
        intro j hj
        rw [Finset.mem_coe, Finset.mem_range] at hj
        simp only [Set.mem_preimage, rejectSample, dif_pos hex] at hA'
        by_cases hjt : j = Nat.find hex
        · subst hjt
          simp only [↓reduceIte, Set.mem_setOf_eq]
          exact ⟨Nat.find_spec hex, hA'⟩
        · simp only [hjt, ↓reduceIte, Set.mem_compl_iff, Acc1, Set.mem_setOf_eq]
          exact Nat.find_min hex (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hjt)
      · have hempty : (⋃ t : ℕ, E t) \ (rejectSample β x ω ⁻¹' A) = ∅ := by
          rw [Set.sdiff_eq_empty]
          intro τ hU
          rcases Set.mem_iUnion.mp hU with ⟨t, ht⟩
          have ht_self := ht t (Finset.mem_range.mpr (Nat.lt_succ_self t))
          simp only [↓reduceIte, Set.mem_setOf_eq] at ht_self
          have hex : ∃ m : ℕ, (τ m).2 < acceptProb β x ω (τ m).1 := ⟨t, ht_self.1⟩
          have hfind : Nat.find hex = t := by
            rw [Nat.find_eq_iff]
            refine ⟨ht_self.1, fun j hj => ?_⟩
            have hj' := ht j (Finset.mem_range.mpr (Nat.lt_succ_of_lt hj))
            simp only [hj.ne, ↓reduceIte] at hj'
            exact hj'
          simp only [Set.mem_preimage, rejectSample, dif_pos hex, hfind]
          exact ht_self.2
        rw [hempty, measure_empty]
    rw [measure_congr hae, measure_iUnion hE_disj hE_meas]
    simp_rw [hE_val, ENNReal.tsum_mul_right]
  have hint_a : Integrable (acceptProb β x ω) (uniformSpin n) := by
    refine Integrable.of_bound hcont_a.aestronglyMeasurable 1 (ae_of_all _ fun s => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (acceptProb_pos β x ω s)]
    exact acceptProb_le_one hβ x ω s
  let Z : ℝ := ∫ s, acceptProb β x ω s ∂(uniformSpin n)
  have hZ_pos : 0 < Z := by
    calc (0 : ℝ) < Real.exp (-(4 * (d : ℝ) * β)) := Real.exp_pos _
      _ = ∫ _s, Real.exp (-(4 * (d : ℝ) * β)) ∂(uniformSpin n) := by simp
      _ ≤ ∫ s, acceptProb β x ω s ∂(uniformSpin n) :=
          integral_mono (integrable_const _) hint_a
            (fun s => exp_neg_four_d_beta_le_acceptProb hβ x ω s)
  have hlint_Z : ∫⁻ s, ENNReal.ofReal (acceptProb β x ω s) ∂(uniformSpin n) =
      ENNReal.ofReal Z := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_a
      (ae_of_all _ fun s => (acceptProb_pos β x ω s).le)]
  have htsum : ∑' t : ℕ, q_rej ^ t = ENNReal.ofReal (Z⁻¹) := by
    have huniv := hformula MeasurableSet.univ
    have hprob : ((trialStreamLaw n).map (rejectSample β x ω)) Set.univ = 1 := by
      rw [Measure.map_apply hm_rej MeasurableSet.univ, Set.preimage_univ, measure_univ]
    rw [hprob, Measure.restrict_univ, hlint_Z] at huniv
    have hZ_ne0 : ENNReal.ofReal Z ≠ 0 := (ENNReal.ofReal_pos.mpr hZ_pos).ne'
    have hZ_netop : ENNReal.ofReal Z ≠ ⊤ := ENNReal.ofReal_ne_top
    calc ∑' t : ℕ, q_rej ^ t
        = ((∑' t : ℕ, q_rej ^ t) * ENNReal.ofReal Z) * (ENNReal.ofReal Z)⁻¹ := by
            rw [mul_assoc, ENNReal.mul_inv_cancel hZ_ne0 hZ_netop, mul_one]
      _ = 1 * (ENNReal.ofReal Z)⁻¹ := by rw [← huniv]
      _ = ENNReal.ofReal (Z⁻¹) := by rw [one_mul, ENNReal.ofReal_inv_of_pos hZ_pos]
  ext A hA
  rw [hformula hA, htsum, Measure.tilted, withDensity_apply _ hA]
  have hratio : ∀ s : Spin n,
      Real.exp (singleSiteEnergy β x ω s) / ∫ s', Real.exp (singleSiteEnergy β x ω s') ∂(uniformSpin n) =
        Z⁻¹ * acceptProb β x ω s := by
    intro s
    let c : ℝ := Real.exp (-(β * ((nnNeighbors x).card : ℝ)))
    have hc_pos : 0 < c := Real.exp_pos _
    have ha_eq : acceptProb β x ω = fun s' => c * Real.exp (singleSiteEnergy β x ω s') := by
      funext s'; exact acceptProb_eq_const_mul_exp β x ω s'
    have hZ_eq : Z = c * ∫ s', Real.exp (singleSiteEnergy β x ω s') ∂(uniformSpin n) := by
      dsimp only [Z]
      rw [ha_eq, integral_const_mul]
    rw [hZ_eq, ha_eq]
    field_simp [hc_pos.ne']
  simp_rw [hratio, ENNReal.ofReal_mul (inv_nonneg.mpr hZ_pos.le)]
  have hm_ofa : Measurable (fun s : Spin n => ENNReal.ofReal (acceptProb β x ω s)) :=
    mcomp ENNReal.measurable_ofReal hm_a
  rw [lintegral_const_mul _ hm_ofa]

/-- Pushing `Function.update ω x (rejectSample β x ω τ)` under `trialStreamLaw n` equals the
single-site zero-field Gibbs kernel `zeroFieldGibbsKernel β {x} ω`. -/
theorem map_rejectSample_eq_gibbsKernel {d n : ℕ} [IsProbabilityMeasure (uniformSpin n)]
    {β : ℝ} (hβ : 0 ≤ β) (x : Site d) (ω : Config d n) :
    (trialStreamLaw n).map (fun τ => Function.update ω x (rejectSample β x ω τ)) =
      zeroFieldGibbsKernel β {x} ω := by
  let xSub : ({x} : Finset (Site d)) := ⟨x, Finset.mem_singleton_self x⟩
  let ins : Spin n → Config d n := Function.update ω x
  have hm_ins : Measurable ins := by
    refine measurable_pi_iff.mpr fun z => ?_
    by_cases hzx : z = x
    · subst hzx
      have heq_id : (fun s : Spin n => ins s z) = id := by
        funext s; simp [ins]
      rw [heq_id]; exact measurable_id
    · have heq_c : (fun s : Spin n => ins s z) = fun _ => ω z := by
        funext s; simp [ins, hzx]
      rw [heq_c]; exact measurable_const
  have hm_rej : Measurable (rejectSample β x ω) :=
    measurable_rejectSample_comp β x measurable_const measurable_id
  have hcomp_lhs : (fun τ => Function.update ω x (rejectSample β x ω τ)) =
      ins ∘ (rejectSample β x ω) := rfl
  rw [hcomp_lhs, ← Measure.map_map hm_ins hm_rej, map_rejectSample_eq_tilted hβ x ω]
  -- Compare `(uniformSpin n).tilted (singleSiteEnergy β x ω)` with `zeroFieldGibbsInterior β {x} ω`
  let mkSub : Spin n → (({x} : Finset (Site d)) → Spin n) := fun s _ => s
  let evSub : (({x} : Finset (Site d)) → Spin n) → Spin n := fun σ => σ xSub
  have hm_mk : Measurable mkSub := measurable_pi_iff.mpr fun _ => measurable_id
  have hm_ev : Measurable evSub := measurable_pi_apply xSub
  have href_map : (uniformSpin n).map mkSub = refMeasure {x} n := by
    symm
    refine Measure.pi_eq fun t ht => ?_
    rw [Measure.map_apply hm_mk (MeasurableSet.univ_pi ht)]
    have hpre : mkSub ⁻¹' Set.univ.pi t = t xSub := by
      ext s
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, mkSub]
      exact ⟨fun h => h xSub, fun h ⟨z, hz⟩ => by
        have hEq : (⟨z, hz⟩ : ({x} : Finset (Site d))) = xSub :=
          Subtype.ext (Finset.mem_singleton.mp hz)
        rwa [hEq]⟩
    have hprod : (∏ i : ({x} : Finset (Site d)), uniformSpin n (t i)) = uniformSpin n (t xSub) := by
      rw [Finset.prod_eq_single xSub]
      · intro b _ hbx
        exact False.elim (hbx (Subtype.ext (Finset.mem_singleton.mp b.2)))
      · intro habs; exact False.elim (habs (Finset.mem_univ xSub))
    rw [hpre, hprod]
  have henergy : ∀ σ : ({x} : Finset (Site d)) → Spin n,
      edgeEnergy β {x} (glue {x} σ ω) = singleSiteEnergy β x ω (σ xSub) := by
    intro σ
    unfold edgeEnergy singleSiteEnergy touchingEdges
    rw [Finset.singleton_biUnion, Finset.sum_image]
    · congr 1
      refine Finset.sum_congr rfl fun y hy => ?_
      have hyx : y ≠ x := ne_of_mem_nnNeighbors hy
      have hgx : glue {x} σ ω x = σ xSub := by
        simp [glue, xSub]
      have hgy : glue {x} σ ω y = ω y := by
        simp [glue, hyx]
      simp [Sym2.lift_mk, hgx, hgy]
    · intro y₁ hy₁ y₂ _ hEq
      rcases Sym2.eq_iff.mp hEq with ⟨_, h12⟩ | ⟨_, hy1x⟩
      · exact h12
      · rw [Finset.mem_coe, hy1x] at hy₁
        exact False.elim (notMem_nnNeighbors_self x hy₁)
  have hglue_mk : ∀ s : Spin n, glue {x} (mkSub s) ω = ins s := by
    intro s; funext z
    by_cases hzx : z = x
    · subst hzx; simp [glue, mkSub, ins]
    · simp [glue, ins, hzx]
  have hglue_all : ∀ σ : ({x} : Finset (Site d)) → Spin n,
      glue {x} σ ω = ins (σ xSub) := by
    intro σ; funext z
    by_cases hzx : z = x
    · subst hzx; simp [glue, ins, xSub]
    · simp [glue, ins, hzx]
  have hm_glue : Measurable (fun σ : ({x} : Finset (Site d)) → Spin n => glue {x} σ ω) := by
    have hEq : (fun σ : ({x} : Finset (Site d)) → Spin n => glue {x} σ ω) = ins ∘ evSub := by
      funext σ; exact hglue_all σ
    rw [hEq]; exact hm_ins.comp hm_ev
  have hm_exp : Measurable (fun s : Spin n => Real.exp (singleSiteEnergy β x ω s)) := by
    refine Continuous.measurable (Real.continuous_exp.comp ?_)
    unfold singleSiteEnergy
    exact continuous_const.mul (continuous_finset_sum _ fun y _ =>
      continuous_spinDot_pair.comp (continuous_id.prodMk continuous_const))
  have hZ_eq : ∫ σ, Real.exp (edgeEnergy β {x} (glue {x} σ ω)) ∂(refMeasure {x} n) =
      ∫ s, Real.exp (singleSiteEnergy β x ω s) ∂(uniformSpin n) := by
    simp_rw [henergy]
    rw [← href_map, integral_map hm_mk.aemeasurable (mcomp hm_exp hm_ev).aestronglyMeasurable]
  ext B hB
  rw [zeroFieldGibbsKernel, Measure.map_apply hm_glue hB,
    Measure.map_apply hm_ins hB, zeroFieldGibbsInterior, Measure.tilted, Measure.tilted,
    withDensity_apply _ (hm_glue hB), withDensity_apply _ (hm_ins hB), hZ_eq]
  simp_rw [henergy]
  rw [← href_map, ← lintegral_indicator (hm_glue hB), ← lintegral_indicator (hm_ins hB),
    lintegral_map _ hm_mk]
  · congr 1; funext s
    have hmem : (mkSub s ∈ (fun σ => glue {x} σ ω) ⁻¹' B) ↔ (s ∈ ins ⁻¹' B) := by
      simp [hglue_mk]
    by_cases hs : s ∈ ins ⁻¹' B
    · rw [Set.indicator_of_mem (hmem.mpr hs), Set.indicator_of_mem hs]
    · rw [Set.indicator_of_notMem (mt hmem.mp hs), Set.indicator_of_notMem hs]
  · refine Measurable.indicator ?_ (hm_glue hB)
    exact mcomp ENNReal.measurable_ofReal ((mcomp hm_exp hm_ev).div_const _)

/-- Simultaneous single-site rejection update on a finite set `U : Finset (Site d)`. -/
def updateFinset {d n : ℕ} (β : ℝ) (U : Finset (Site d)) (ω : Config d n)
    (Τ : Site d → ℕ → Spin n × ℝ) : Config d n :=
  fun x => if x ∈ U then rejectSample β x ω (Τ x) else ω x

lemma measurable_updateFinset {d n : ℕ} (β : ℝ) (U : Finset (Site d)) :
    Measurable (fun q : Config d n × (Site d → ℕ → Spin n × ℝ) => updateFinset β U q.1 q.2) := by
  refine measurable_pi_iff.mpr fun x => ?_
  by_cases hx : x ∈ U
  · simp only [updateFinset, hx, ↓reduceIte]
    exact measurable_rejectSample_comp β x measurable_fst
      (mcomp (measurable_pi_apply x) measurable_snd)
  · simp only [updateFinset, hx, ↓reduceIte]
    exact mcomp (measurable_pi_apply x) measurable_fst

/-- Simultaneous rejection update on any non-adjacent finite set `U` preserves any zero-field
Gibbs state `μ`. -/
lemma map_updateFinset_of_indep {d n : ℕ} [IsProbabilityMeasure (uniformSpin n)]
    {β : ℝ} (hβ : 0 ≤ β) {μ : Measure (Config d n)} (hg : IsZeroFieldGibbsState β μ) :
    ∀ (U : Finset (Site d)), (∀ x ∈ U, ∀ y ∈ U, y ∉ nnNeighbors x) →
      (μ.prod (fieldTrialLaw d n)).map (fun q => updateFinset β U q.1 q.2) = μ := by
  haveI : IsProbabilityMeasure μ := hg.1
  intro U
  induction U using Finset.induction_on with
  | empty =>
      intro _
      have hEq : (fun q : Config d n × (Site d → ℕ → Spin n × ℝ) => updateFinset β ∅ q.1 q.2) =
          Prod.fst := by funext q; ext x; simp [updateFinset]
      rw [hEq, Measure.map_fst_prod, measure_univ, one_smul]
  | @insert x₀ U' hx₀ ih =>
      intro hindep
      have hindep' : ∀ x ∈ U', ∀ y ∈ U', y ∉ nnNeighbors x :=
        fun x hx y hy => hindep x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
      have hih := ih hindep'
      let singleStep : Config d n × (ℕ → Spin n × ℝ) → Config d n :=
        fun p => Function.update p.1 x₀ (rejectSample β x₀ p.1 p.2)
      have hm_single : Measurable singleStep := by
        refine measurable_pi_iff.mpr fun z => ?_
        by_cases hzx : z = x₀
        · subst hzx
          simpa [singleStep] using measurable_rejectSample β z
        · simpa [singleStep, hzx] using mcomp (measurable_pi_apply z) measurable_fst
      have hsingle_law : (μ.prod (trialStreamLaw n)).map singleStep = μ := by
        ext A hA
        rw [Measure.map_apply hm_single hA, Measure.prod_apply (hm_single hA), hg.2 {x₀} A hA]
        refine lintegral_congr fun ω => ?_
        have hslice : Prod.mk ω ⁻¹' (singleStep ⁻¹' A) =
            (fun τ => Function.update ω x₀ (rejectSample β x₀ ω τ)) ⁻¹' A := rfl
        have hm_ω : Measurable (fun τ => Function.update ω x₀ (rejectSample β x₀ ω τ)) :=
          mcomp (u := singleStep) (v := fun τ => (ω, τ)) hm_single
            (measurable_const.prodMk measurable_id)
        rw [hslice, ← Measure.map_apply hm_ω hA, map_rejectSample_eq_gibbsKernel hβ x₀ ω]
      let RestIdx := {y : Site d // y ≠ x₀}
      let eSite : RestIdx ⊕ Unit ≃ Site d :=
        { toFun := fun u => match u with | Sum.inl y => y.1 | Sum.inr () => x₀
          invFun := fun z => if h : z = x₀ then Sum.inr () else Sum.inl ⟨z, h⟩
          left_inv := fun u => by
            cases u with
            | inl y => simp [y.2]
            | inr u => cases u; simp
          right_inv := fun z => by
            dsimp only; by_cases h : z = x₀ <;> simp [h] }
      let restLaw := Measure.infinitePi (fun _ : RestIdx => trialStreamLaw n)
      have hsplit_law : (fieldTrialLaw d n).map (splitPi eSite) =
          restLaw.prod (Measure.infinitePi (fun _ : Unit => trialStreamLaw n)) :=
        infinitePi_map_splitPi (fun _ : Site d => trialStreamLaw n) eSite
      let evU : (Unit → ℕ → Spin n × ℝ) → (ℕ → Spin n × ℝ) := fun f => f ()
      have hm_evU : Measurable evU := measurable_pi_apply ()
      have hevU : (Measure.infinitePi (fun _ : Unit => trialStreamLaw n)).map evU =
          trialStreamLaw n :=
        Measure.infinitePi_map_eval (fun _ : Unit => trialStreamLaw n) ()
      let updRest : Config d n × (RestIdx → ℕ → Spin n × ℝ) → Config d n :=
        fun p x => if hx : x ∈ U' then
          rejectSample β x p.1 (p.2 ⟨x, fun hEq => hx₀ (hEq ▸ hx)⟩)
        else p.1 x
      have hm_updRest : Measurable updRest := by
        refine measurable_pi_iff.mpr fun x => ?_
        by_cases hx : x ∈ U'
        · simp only [updRest, dif_pos hx]
          let idx : RestIdx := ⟨x, fun hEq => hx₀ (hEq ▸ hx)⟩
          exact measurable_rejectSample_comp β x measurable_fst
            (mcomp (measurable_pi_apply idx) measurable_snd)
        · simp only [updRest, dif_neg hx]
          exact mcomp (measurable_pi_apply x) measurable_fst
      have hupdRest_eq : ∀ (ω : Config d n) (Τ : Site d → ℕ → Spin n × ℝ),
          updRest (ω, (splitPi eSite Τ).1) = updateFinset β U' ω Τ := by
        intro ω Τ; funext x
        by_cases hx : x ∈ U'
        · simp [updRest, updateFinset, hx, splitPi, eSite]
        · simp [updRest, updateFinset, hx]
      have hupdRest_law : (μ.prod restLaw).map updRest = μ := by
        have hproj : (fieldTrialLaw d n).map (fun Τ => (splitPi eSite Τ).1) = restLaw := by
          have hc : (fun Τ : Site d → ℕ → Spin n × ℝ => (splitPi eSite Τ).1) =
              Prod.fst ∘ (splitPi (X := ℕ → Spin n × ℝ) eSite) := rfl
          rw [hc, ← Measure.map_map measurable_fst (measurable_splitPi eSite), hsplit_law,
            Measure.map_fst_prod, measure_univ, one_smul]
        have hm_p1 : Measurable (fun Τ : Site d → ℕ → Spin n × ℝ => (splitPi eSite Τ).1) :=
          mcomp measurable_fst (measurable_splitPi eSite)
        rw [← hproj, CodingSpinLaw.prod_map_right μ (fieldTrialLaw d n) hm_p1,
          Measure.map_map hm_updRest (measurable_fst.prodMk (mcomp hm_p1 measurable_snd))]
        have hfn : (updRest ∘ fun p : Config d n × (Site d → ℕ → Spin n × ℝ) =>
            (p.1, (splitPi eSite p.2).1)) = (fun q => updateFinset β U' q.1 q.2) := by
          funext q; exact hupdRest_eq q.1 q.2
        rw [hfn, hih]
      have hpt : ∀ (ω : Config d n) (Τ : Site d → ℕ → Spin n × ℝ),
          updateFinset β (insert x₀ U') ω Τ =
            singleStep (updRest (ω, (splitPi eSite Τ).1), evU (splitPi eSite Τ).2) := by
        intro ω Τ
        rw [hupdRest_eq]
        funext x
        by_cases hxx₀ : x = x₀
        · subst hxx₀
          simp only [updateFinset, Finset.mem_insert_self, ↓reduceIte, singleStep,
            Function.update_self, evU, splitPi, eSite]
          refine rejectSample_congr_neighbors β x ?_ ?_ (Τ x)
          · simp [updateFinset, hx₀]
          · intro y hy
            have hyU' : y ∉ U' := fun hyU =>
              hindep x (Finset.mem_insert_self x U') y (Finset.mem_insert_of_mem hyU) hy
            simp [updateFinset, hyU']
        · simp [updateFinset, singleStep, hxx₀]
      let split2 : (Site d → ℕ → Spin n × ℝ) →
          (RestIdx → ℕ → Spin n × ℝ) × (ℕ → Spin n × ℝ) :=
        (Prod.map id evU) ∘ (splitPi eSite)
      have hm_split2 : Measurable split2 :=
        (measurable_id.prodMap hm_evU).comp (measurable_splitPi eSite)
      have hsplit2_law : (fieldTrialLaw d n).map split2 = restLaw.prod (trialStreamLaw n) := by
        dsimp only [split2]
        rw [← Measure.map_map (measurable_id.prodMap hm_evU)
          (measurable_splitPi eSite), hsplit_law,
          map_prodMap _ _ measurable_id hm_evU, Measure.map_id, hevU]
      let rearr : Config d n × ((RestIdx → ℕ → Spin n × ℝ) × (ℕ → Spin n × ℝ)) →
          (Config d n × (RestIdx → ℕ → Spin n × ℝ)) × (ℕ → Spin n × ℝ) :=
        fun q => ((q.1, q.2.1), q.2.2)
      have hm_rearr : Measurable rearr :=
        (measurable_fst.prodMk (mcomp measurable_fst measurable_snd)).prodMk
          (mcomp measurable_snd measurable_snd)
      have hrearr_law : (μ.prod (restLaw.prod (trialStreamLaw n))).map rearr =
          (μ.prod restLaw).prod (trialStreamLaw n) :=
        measure_prodAssoc_symm μ restLaw (trialStreamLaw n)
      have htotal_fn : (fun q : Config d n × (Site d → ℕ → Spin n × ℝ) =>
          updateFinset β (insert x₀ U') q.1 q.2) =
          singleStep ∘ (Prod.map updRest id) ∘ rearr ∘ (Prod.map id split2) := by
        funext ⟨ω, Τ⟩; exact hpt ω Τ
      have hm_p1 : Measurable (Prod.map (id : Config d n → Config d n) split2) :=
        measurable_id.prodMap hm_split2
      have hm_p2 : Measurable (Prod.map updRest (id : (ℕ → Spin n × ℝ) → (ℕ → Spin n × ℝ))) :=
        hm_updRest.prodMap measurable_id
      rw [htotal_fn,
        ← Measure.map_map hm_single (hm_p2.comp (hm_rearr.comp hm_p1)),
        ← Measure.map_map hm_p2 (hm_rearr.comp hm_p1),
        ← Measure.map_map hm_rearr hm_p1,
        map_prodMap _ _ measurable_id hm_split2, Measure.map_id, hsplit2_law,
        hrearr_law,
        map_prodMap _ _ hm_updRest measurable_id, hupdRest_law, Measure.map_id,
        hsingle_law]

/-- Simultaneous rejection update of an entire color class `{x | col x = c}`. -/
def updateColor {d n : ℕ} (β : ℝ) (col : Site d → ℕ) (c : ℕ)
    (ω : Config d n) (Τ : Site d → ℕ → Spin n × ℝ) : Config d n :=
  fun x => if col x = c then rejectSample β x ω (Τ x) else ω x

lemma measurable_updateColor {d n : ℕ} (β : ℝ) (col : Site d → ℕ) (c : ℕ) :
    Measurable (fun q : Config d n × (Site d → ℕ → Spin n × ℝ) => updateColor β col c q.1 q.2) := by
  refine measurable_pi_iff.mpr fun x => ?_
  by_cases hx : col x = c
  · simp only [updateColor, hx, ↓reduceIte]
    exact measurable_rejectSample_comp β x measurable_fst
      (mcomp (measurable_pi_apply x) measurable_snd)
  · simp only [updateColor, hx, ↓reduceIte]
    exact mcomp (measurable_pi_apply x) measurable_fst

/-- Simultaneous rejection update of a single proper color class preserves `μ`. -/
theorem map_updateColor_of_proper {d n : ℕ} [IsProbabilityMeasure (uniformSpin n)]
    {β : ℝ} (hβ : 0 ≤ β) {μ : Measure (Config d n)} (hg : IsZeroFieldGibbsState β μ)
    {col : Site d → ℕ} (hproper : ∀ x, ∀ y ∈ nnNeighbors x, col x ≠ col y) (c : ℕ) :
    (μ.prod (fieldTrialLaw d n)).map (fun q => updateColor β col c q.1 q.2) = μ := by
  haveI : IsProbabilityMeasure μ := hg.1
  have hm_uc : Measurable (fun q : Config d n × (Site d → ℕ → Spin n × ℝ) =>
      updateColor β col c q.1 q.2) := measurable_updateColor β col c
  haveI : IsProbabilityMeasure ((μ.prod (fieldTrialLaw d n)).map
      (fun q => updateColor β col c q.1 q.2)) :=
    ⟨by rw [Measure.map_apply hm_uc MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine measure_eq_of_forall_cylinder_integral_eq _ μ fun Δ f hf => ?_
  let S : Finset (Site d) := Δ.filter (fun x => col x = c)
  have hindep : ∀ x ∈ S, ∀ y ∈ S, y ∉ nnNeighbors x := by
    intro x hx y hy hnb
    have hcx : col x = c := (Finset.mem_filter.mp hx).2
    have hcy : col y = c := (Finset.mem_filter.mp hy).2
    exact hproper x y hnb (hcx.trans hcy.symm)
  have hS_law : (μ.prod (fieldTrialLaw d n)).map (fun q => updateFinset β S q.1 q.2) = μ :=
    map_updateFinset_of_indep hβ hg S hindep
  have hm_uf : Measurable (fun q : Config d n × (Site d → ℕ → Spin n × ℝ) =>
      updateFinset β S q.1 q.2) := measurable_updateFinset β S
  have hrest_eq : ∀ q : Config d n × (Site d → ℕ → Spin n × ℝ),
      Δ.restrict (updateColor β col c q.1 q.2) = Δ.restrict (updateFinset β S q.1 q.2) := by
    intro q; ext ⟨x, hxΔ⟩
    simp [Finset.restrict, updateColor, updateFinset, S, hxΔ]
  have hcont_f : Continuous (fun ω : Config d n => f (Δ.restrict ω)) :=
    hf.comp (continuous_pi fun x => continuous_apply x.1)
  rw [integral_map hm_uc.aemeasurable hcont_f.aestronglyMeasurable]
  simp_rw [hrest_eq]
  rw [← integral_map hm_uf.aemeasurable hcont_f.aestronglyMeasurable, hS_law]

/-- Joint update `(p, ω, Τ) ↦ (p, updateColor β (siteColor p) c ω Τ)`. -/
def stepJoint {d n : ℕ} (β : ℝ) (c : ℕ)
    (q : ((Site d → ℝ) × Config d n) × (Site d → ℕ → Spin n × ℝ)) :
    (Site d → ℝ) × Config d n :=
  (q.1.1, updateColor β (siteColor q.1.1) c q.1.2 q.2)

lemma measurable_stepJoint {d n : ℕ} (β : ℝ) (c : ℕ) :
    Measurable (stepJoint (d := d) (n := n) β c) := by
  refine (mcomp measurable_fst measurable_fst).prodMk (measurable_pi_iff.mpr fun x => ?_)
  have hm_col : MeasurableSet {q : ((Site d → ℝ) × Config d n) × (Site d → ℕ → Spin n × ℝ) |
      siteColor q.1.1 x = c} :=
    (mcomp (measurable_siteColor x) (mcomp measurable_fst measurable_fst)) (measurableSet_singleton c)
  exact Measurable.ite hm_col
    (measurable_rejectSample_comp β x (mcomp measurable_snd measurable_fst)
      (mcomp (measurable_pi_apply x) measurable_snd))
    (mcomp (measurable_pi_apply x) (mcomp measurable_snd measurable_fst))

lemma map_stepJoint {d n : ℕ} [IsProbabilityMeasure (uniformSpin n)]
    {β : ℝ} (hβ : 0 ≤ β) {μ : Measure (Config d n)} (hg : IsZeroFieldGibbsState β μ) (c : ℕ) :
    (((iidQuantiles d).prod μ).prod (fieldTrialLaw d n)).map (stepJoint β c) =
      (iidQuantiles d).prod μ := by
  haveI : IsProbabilityMeasure μ := hg.1
  let reassoc : ((Site d → ℝ) × Config d n) × (Site d → ℕ → Spin n × ℝ) →
      (Site d → ℝ) × (Config d n × (Site d → ℕ → Spin n × ℝ)) :=
    fun q => (q.1.1, (q.1.2, q.2))
  have hm_rea : Measurable reassoc :=
    (mcomp measurable_fst measurable_fst).prodMk
      ((mcomp measurable_snd measurable_fst).prodMk measurable_snd)
  have hrea_law : (((iidQuantiles d).prod μ).prod (fieldTrialLaw d n)).map reassoc =
      (iidQuantiles d).prod (μ.prod (fieldTrialLaw d n)) :=
    measure_prodAssoc (iidQuantiles d) μ (fieldTrialLaw d n)
  let stepR : (Site d → ℝ) × (Config d n × (Site d → ℕ → Spin n × ℝ)) →
      (Site d → ℝ) × Config d n :=
    fun r => (r.1, updateColor β (siteColor r.1) c r.2.1 r.2.2)
  have hm_stepR : Measurable stepR := by
    refine measurable_fst.prodMk (measurable_pi_iff.mpr fun x => ?_)
    have hm_col : MeasurableSet {r : (Site d → ℝ) × (Config d n × (Site d → ℕ → Spin n × ℝ)) |
        siteColor r.1 x = c} :=
      (mcomp (measurable_siteColor x) measurable_fst) (measurableSet_singleton c)
    exact Measurable.ite hm_col
      (measurable_rejectSample_comp β x (mcomp measurable_fst measurable_snd)
        (mcomp (measurable_pi_apply x) (mcomp measurable_snd measurable_snd)))
      (mcomp (measurable_pi_apply x) (mcomp measurable_fst measurable_snd))
  have hcomp : stepJoint (d := d) (n := n) β c = stepR ∘ reassoc := rfl
  rw [hcomp, ← Measure.map_map hm_stepR hm_rea, hrea_law]
  ext E hE
  rw [Measure.map_apply hm_stepR hE, Measure.prod_apply (hm_stepR hE), Measure.prod_apply hE]
  have hae : ∀ᵐ p ∂(iidQuantiles d), GoodPrio p := by
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff measurableSet_goodPrio).mpr (iidQuantiles_goodPrio d)
  refine lintegral_congr_ae ?_
  filter_upwards [hae] with p hp
  have hslice : Prod.mk p ⁻¹' (stepR ⁻¹' E) =
      (fun q : Config d n × (Site d → ℕ → Spin n × ℝ) =>
        updateColor β (siteColor p) c q.1 q.2) ⁻¹' (Prod.mk p ⁻¹' E) := rfl
  have hm_pE : MeasurableSet (Prod.mk p ⁻¹' E) :=
    (measurable_const.prodMk measurable_id) hE
  rw [hslice, ← Measure.map_apply (measurable_updateColor β (siteColor p) c) hm_pE,
    map_updateColor_of_proper hβ hg (fun x y hy => siteColor_proper hp hy) c]

/-! ### Part 5: Exact Finitary Determination (`finitaryCoding_of_approxCoding`) -/

/-- Approximate finitary coding of `μ`: a measurable shift-equivariant factor of `iidSiteLabels d`
with law `μ` whose single-site outputs are determined to arbitrary precision `ε > 0` by finite
label boxes on a full-measure set `E₀`. -/
def ApproxFinitaryCoding {d n : ℕ} (μ : Measure (Config d n)) : Prop :=
  ∃ F₀ : SiteLabels d → Config d n, Measurable F₀ ∧ (iidSiteLabels d).map F₀ = μ ∧
    (∀ z l, F₀ (fun x => l (x + z)) = shiftSite z (F₀ l)) ∧
    ∃ E₀ : Set (SiteLabels d), MeasurableSet E₀ ∧ iidSiteLabels d E₀ = 1 ∧
      ∀ l ∈ E₀, ∀ x : Site d, ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ l' ∈ E₀,
        (∀ y ∈ shiftedBox x R, l' y = l y) → dist (F₀ l' x) (F₀ l x) < ε

/-- Remaining unused sweep labels before color pass `k`. -/
def remStream {d : ℕ} : ℕ → SiteLabels d → SiteLabels d
  | 0, l => restFromSweep (oddLabels l)
  | k + 1, l => oddLabels (remStream k l)

/-- Raw labels consumed at color pass `k`. -/
def passRawLabels {d : ℕ} (k : ℕ) (l : SiteLabels d) : SiteLabels d :=
  evenLabels (remStream k l)

/-- Greedy-coloring priority field of `l : SiteLabels d`. -/
def prioOf {d : ℕ} (l : SiteLabels d) : Site d → ℝ :=
  prioFromSweep (oddLabels l)

lemma measurable_remStream {d : ℕ} : ∀ k : ℕ, Measurable (@remStream d k)
  | 0 => measurable_restFromSweep.comp measurable_oddLabels
  | k + 1 => measurable_oddLabels.comp (measurable_remStream k)

lemma measurable_passRawLabels {d : ℕ} (k : ℕ) : Measurable (@passRawLabels d k) :=
  measurable_evenLabels.comp (measurable_remStream k)

lemma measurable_prioOf {d : ℕ} : Measurable (@prioOf d) :=
  measurable_prioFromSweep.comp measurable_oddLabels

lemma remStream_congr_site {d : ℕ} {l l' : SiteLabels d} {y : Site d} (hy : l' y = l y) :
    ∀ k : ℕ, remStream k l' y = remStream k l y
  | 0 => by funext m; simp [remStream, restFromSweep, oddLabels, hy]
  | k + 1 => by
      have ih := remStream_congr_site hy k
      funext m; simp [remStream, oddLabels, ih]

lemma passRawLabels_congr_site {d : ℕ} (k : ℕ) {l l' : SiteLabels d} {y : Site d}
    (hy : l' y = l y) :
    passRawLabels k l' y = passRawLabels k l y := by
  have hr := remStream_congr_site hy k
  funext m; simp [passRawLabels, evenLabels, hr]

lemma remStream_shift {d : ℕ} (z : Site d) (l : SiteLabels d) :
    ∀ k : ℕ, remStream k (fun x => l (x + z)) = fun x => remStream k l (x + z)
  | 0 => rfl
  | k + 1 => by
      funext x m
      have ih := congrFun (remStream_shift z l k) x
      simp [remStream, oddLabels, ih]

/-- Configuration after sweeping colors `0, 1, ..., k - 1` starting from `F₀ (evenLabels l)`. -/
def sweepUpTo {d n : ℕ} (β : ℝ) (samp : ℝ × ℝ → Spin n) (F₀ : SiteLabels d → Config d n) :
    ℕ → SiteLabels d → Config d n
  | 0, l => F₀ (evenLabels l)
  | k + 1, l =>
      updateColor β (siteColor (prioOf l)) k (sweepUpTo β samp F₀ k l)
        (decodeTrials samp (passRawLabels k l))

lemma measurable_sweepUpTo {d n : ℕ} (β : ℝ) {samp : ℝ × ℝ → Spin n} (hsamp : Measurable samp)
    {F₀ : SiteLabels d → Config d n} (hF₀ : Measurable F₀) :
    ∀ k : ℕ, Measurable (sweepUpTo β samp F₀ k)
  | 0 => hF₀.comp measurable_evenLabels
  | k + 1 => by
      have hcomp : sweepUpTo β samp F₀ (k + 1) =
          (fun p : (Site d → ℝ) × Config d n => p.2) ∘
            (stepJoint β k) ∘
              (fun l : SiteLabels d =>
                ((prioOf l, sweepUpTo β samp F₀ k l),
                  decodeTrials samp (passRawLabels k l))) := rfl
      rw [hcomp]
      exact measurable_snd.comp ((measurable_stepJoint β k).comp
        ((measurable_prioOf.prodMk (measurable_sweepUpTo β hsamp hF₀ k)).prodMk
          ((measurable_decodeTrials hsamp).comp (measurable_passRawLabels k))))

lemma sweepUpTo_shift {d n : ℕ} (β : ℝ) (samp : ℝ × ℝ → Spin n)
    {F₀ : SiteLabels d → Config d n}
    (hF₀_shift : ∀ z l, F₀ (fun x => l (x + z)) = shiftSite z (F₀ l))
    (z : Site d) (l : SiteLabels d) :
    ∀ k : ℕ, sweepUpTo β samp F₀ k (fun x => l (x + z)) =
      shiftSite z (sweepUpTo β samp F₀ k l)
  | 0 => hF₀_shift z (evenLabels l)
  | k + 1 => by
      have ih := sweepUpTo_shift β samp hF₀_shift z l k
      have hpr : prioOf (fun x => l (x + z)) = fun x => prioOf l (x + z) := rfl
      have hraw : passRawLabels k (fun x => l (x + z)) =
          fun x => passRawLabels k l (x + z) := by
        funext x m
        have hr := congrFun (remStream_shift z l k) x
        simp [passRawLabels, evenLabels, hr]
      funext x
      dsimp only [sweepUpTo, updateColor, shiftSite]
      rw [hpr, siteColor_shift, ih, hraw]
      split_ifs
      · exact rejectSample_shift β x z (sweepUpTo β samp F₀ k l)
          (decodeSiteTrials samp (passRawLabels k l (x + z)))
      · rfl

lemma jointLaw_sweepUpTo {d n : ℕ}
    {β : ℝ} (hβ : 0 ≤ β) {μ : Measure (Config d n)} (hg : IsZeroFieldGibbsState β μ)
    {samp : ℝ × ℝ → Spin n} (hsamp_meas : Measurable samp)
    (hsamp_map : (u01.prod u01).map samp = uniformSpin n)
    {F₀ : SiteLabels d → Config d n} (hF₀_meas : Measurable F₀)
    (hF₀_law : (iidSiteLabels d).map F₀ = μ) :
    ∀ k : ℕ,
      (iidSiteLabels d).map
          (fun l => ((prioOf l, sweepUpTo β samp F₀ k l), remStream k l)) =
        ((iidQuantiles d).prod μ).prod (iidSiteLabels d) := by
  haveI : IsProbabilityMeasure μ := hg.1
  haveI : IsProbabilityMeasure (uniformSpin n) := by
    rw [← hsamp_map]
    exact ⟨by rw [Measure.map_apply hsamp_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  intro k
  induction k with
  | zero =>
      let g1 : SiteLabels d → SiteLabels d × SiteLabels d := fun l => (evenLabels l, oddLabels l)
      have hm_g1 : Measurable g1 := measurable_evenLabels.prodMk measurable_oddLabels
      let g2 : SiteLabels d × SiteLabels d → Config d n × ((Site d → ℝ) × SiteLabels d) :=
        Prod.map F₀ (fun s => (prioFromSweep s, restFromSweep s))
      have hm_pr : Measurable (fun s : SiteLabels d => (prioFromSweep s, restFromSweep s)) :=
        measurable_prioFromSweep.prodMk measurable_restFromSweep
      have hm_g2 : Measurable g2 := hF₀_meas.prodMap hm_pr
      let g3 : Config d n × ((Site d → ℝ) × SiteLabels d) →
          ((Site d → ℝ) × Config d n) × SiteLabels d :=
        fun q => ((q.2.1, q.1), q.2.2)
      have hm_g3 : Measurable g3 :=
        ((mcomp measurable_fst measurable_snd).prodMk measurable_fst).prodMk
          (mcomp measurable_snd measurable_snd)
      have hg3_law : (μ.prod ((iidQuantiles d).prod (iidSiteLabels d))).map g3 =
          ((iidQuantiles d).prod μ).prod (iidSiteLabels d) := by
        let sw1 : Config d n × ((Site d → ℝ) × SiteLabels d) →
            ((Site d → ℝ) × SiteLabels d) × Config d n := Prod.swap
        let sw2 : ((Site d → ℝ) × SiteLabels d) × Config d n →
            (Site d → ℝ) × (SiteLabels d × Config d n) := fun q => (q.1.1, (q.1.2, q.2))
        let sw3 : (Site d → ℝ) × (SiteLabels d × Config d n) →
            (Site d → ℝ) × (Config d n × SiteLabels d) := Prod.map id Prod.swap
        let sw4 : (Site d → ℝ) × (Config d n × SiteLabels d) →
            ((Site d → ℝ) × Config d n) × SiteLabels d := fun q => ((q.1, q.2.1), q.2.2)
        have hc : g3 = sw4 ∘ sw3 ∘ sw2 ∘ sw1 := rfl
        have hm1 : Measurable sw1 := measurable_swap
        have hm2 : Measurable sw2 :=
          (mcomp measurable_fst measurable_fst).prodMk
            ((mcomp measurable_snd measurable_fst).prodMk measurable_snd)
        have hm3 : Measurable sw3 := measurable_id.prodMap measurable_swap
        have hm4 : Measurable sw4 :=
          (measurable_fst.prodMk (mcomp measurable_fst measurable_snd)).prodMk
            (mcomp measurable_snd measurable_snd)
        rw [hc, ← Measure.map_map hm4 (hm3.comp (hm2.comp hm1)),
          ← Measure.map_map hm3 (hm2.comp hm1),
          ← Measure.map_map hm2 hm1, Measure.prod_swap,
          measure_prodAssoc (iidQuantiles d) (iidSiteLabels d) μ,
          map_prodMap _ _ measurable_id measurable_swap,
          Measure.map_id, Measure.prod_swap,
          measure_prodAssoc_symm (iidQuantiles d) μ (iidSiteLabels d)]
      have htot : (fun l : SiteLabels d =>
          ((prioOf l, sweepUpTo β samp F₀ 0 l), remStream 0 l)) = g3 ∘ g2 ∘ g1 := rfl
      rw [htot, ← Measure.map_map hm_g3 (hm_g2.comp hm_g1), ← Measure.map_map hm_g2 hm_g1,
        map_evenOddLabels d, map_prodMap _ _ hF₀_meas hm_pr,
        hF₀_law, map_prioRestFromSweep d, hg3_law]
  | succ k ih =>
      let prevFn : SiteLabels d → ((Site d → ℝ) × Config d n) × SiteLabels d :=
        fun l => ((prioOf l, sweepUpTo β samp F₀ k l), remStream k l)
      have hm_prev : Measurable prevFn :=
        (measurable_prioOf.prodMk (measurable_sweepUpTo β hsamp_meas hF₀_meas k)).prodMk
          (measurable_remStream k)
      let eo : SiteLabels d → (Site d → ℕ → Spin n × ℝ) × SiteLabels d :=
        (Prod.map (decodeTrials samp) id) ∘ (fun s => (evenLabels s, oddLabels s))
      have hm_eo : Measurable eo :=
        ((measurable_decodeTrials hsamp_meas).prodMap measurable_id).comp
          (measurable_evenLabels.prodMk measurable_oddLabels)
      have heo_law : (iidSiteLabels d).map eo = (fieldTrialLaw d n).prod (iidSiteLabels d) := by
        dsimp only [eo]
        rw [← Measure.map_map
          ((measurable_decodeTrials hsamp_meas).prodMap measurable_id)
          (measurable_evenLabels.prodMk measurable_oddLabels),
          map_evenOddLabels d,
          map_prodMap _ _ (measurable_decodeTrials hsamp_meas) measurable_id,
          map_decodeTrials hsamp_meas hsamp_map, Measure.map_id]
      let rea : ((Site d → ℝ) × Config d n) × ((Site d → ℕ → Spin n × ℝ) × SiteLabels d) →
          (((Site d → ℝ) × Config d n) × (Site d → ℕ → Spin n × ℝ)) × SiteLabels d :=
        fun q => ((q.1, q.2.1), q.2.2)
      have hm_rea : Measurable rea :=
        (measurable_fst.prodMk (mcomp measurable_fst measurable_snd)).prodMk
          (mcomp measurable_snd measurable_snd)
      have htot : (fun l : SiteLabels d =>
          ((prioOf l, sweepUpTo β samp F₀ (k + 1) l), remStream (k + 1) l)) =
          (Prod.map (stepJoint β k) id) ∘ rea ∘ (Prod.map id eo) ∘ prevFn := rfl
      have hm_p1 : Measurable (Prod.map (id : (Site d → ℝ) × Config d n → _) eo) :=
        measurable_id.prodMap hm_eo
      have hm_p2 : Measurable (Prod.map (stepJoint (d := d) (n := n) β k)
          (id : SiteLabels d → SiteLabels d)) :=
        (measurable_stepJoint β k).prodMap measurable_id
      rw [htot,
        ← Measure.map_map hm_p2 (hm_rea.comp (hm_p1.comp hm_prev)),
        ← Measure.map_map hm_rea (hm_p1.comp hm_prev),
        ← Measure.map_map hm_p1 hm_prev, ih,
        map_prodMap _ _ measurable_id hm_eo, Measure.map_id, heo_law,
        measure_prodAssoc_symm ((iidQuantiles d).prod μ) (fieldTrialLaw d n) (iidSiteLabels d),
        map_prodMap _ _ (measurable_stepJoint β k) measurable_id,
        map_stepJoint hβ hg k, Measure.map_id]

/-- Main Stage 4 theorem: upgrading any `ApproxFinitaryCoding μ` to exact `FinitaryCoding μ`. -/
theorem finitaryCoding_of_approxCoding
    {d n : ℕ} (hn : n = 2 ∨ n = 3)
    (β : ℝ) (hβ : 0 < β)
    (μ : Measure (Config d n)) (hg : IsZeroFieldGibbsState β μ)
    (happrox : ApproxFinitaryCoding μ) :
    FinitaryCoding μ := by
  haveI : IsProbabilityMeasure μ := hg.1
  obtain ⟨samp, hsamp_meas, hsamp_map⟩ := exists_spinFromUnitPair hn
  haveI : IsProbabilityMeasure (uniformSpin n) := by
    rw [← hsamp_map]
    exact ⟨by rw [Measure.map_apply hsamp_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  obtain ⟨F₀, hF₀_meas, hF₀_law, hF₀_shift, E₀, hE₀_meas, hE₀_prob, hE₀_approx⟩ := happrox
  let F : SiteLabels d → Config d n := sweepUpTo β samp F₀ (2 * d + 1)
  have hF_meas : Measurable F := measurable_sweepUpTo β hsamp_meas hF₀_meas (2 * d + 1)
  have hF_law : (iidSiteLabels d).map F = μ := by
    have hj := jointLaw_sweepUpTo hβ.le hg hsamp_meas hsamp_map hF₀_meas hF₀_law (2 * d + 1)
    have hcomp : F = Prod.snd ∘ Prod.fst ∘
        (fun l => ((prioOf l, sweepUpTo β samp F₀ (2 * d + 1) l), remStream (2 * d + 1) l)) := rfl
    have hm_j : Measurable (fun l : SiteLabels d =>
        ((prioOf l, sweepUpTo β samp F₀ (2 * d + 1) l), remStream (2 * d + 1) l)) :=
      (measurable_prioOf.prodMk hF_meas).prodMk (measurable_remStream (2 * d + 1))
    rw [hcomp, ← Measure.map_map measurable_snd (measurable_fst.comp hm_j),
      ← Measure.map_map measurable_fst hm_j, hj,
      Measure.map_fst_prod, measure_univ, one_smul,
      Measure.map_snd_prod, measure_univ, one_smul]
  have hF_shift : ∀ z l, F (fun x => l (x + z)) = shiftSite z (F l) :=
    fun z l => sweepUpTo_shift β samp hF₀_shift z l (2 * d + 1)
  -- Construct the full-measure domain `E`
  let GoodStage (k : ℕ) (x : Site d) : Set (SiteLabels d) :=
    {l | let ω := sweepUpTo β samp F₀ k l
         let τ := decodeSiteTrials samp (passRawLabels k l x)
         (∃ t : ℕ, (τ t).2 < acceptProb β x ω (τ t).1) ∧
           (∀ t : ℕ, (τ t).2 ≠ acceptProb β x ω (τ t).1)}
  have hGS_meas : ∀ k x, MeasurableSet (GoodStage k x) := by
    intro k x
    have hm_ω : Measurable (sweepUpTo β samp F₀ k) :=
      measurable_sweepUpTo β hsamp_meas hF₀_meas k
    have hm_τ : Measurable (fun l : SiteLabels d => decodeSiteTrials samp (passRawLabels k l x)) :=
      mcomp (measurable_decodeSiteTrials hsamp_meas)
        (mcomp (measurable_pi_apply x) (measurable_passRawLabels k))
    have hm_s : ∀ t, Measurable (fun l : SiteLabels d =>
        (decodeSiteTrials samp (passRawLabels k l x) t).1) := fun t =>
      mcomp measurable_fst (mcomp (measurable_pi_apply t) hm_τ)
    have hm_u : ∀ t, Measurable (fun l : SiteLabels d =>
        (decodeSiteTrials samp (passRawLabels k l x) t).2) := fun t =>
      mcomp measurable_snd (mcomp (measurable_pi_apply t) hm_τ)
    have hEq : GoodStage k x =
        (⋃ t : ℕ, {l | (decodeSiteTrials samp (passRawLabels k l x) t).2 <
            acceptProb β x (sweepUpTo β samp F₀ k l)
              (decodeSiteTrials samp (passRawLabels k l x) t).1}) ∩
          (⋂ t : ℕ, {l | (decodeSiteTrials samp (passRawLabels k l x) t).2 =
            acceptProb β x (sweepUpTo β samp F₀ k l)
              (decodeSiteTrials samp (passRawLabels k l x) t).1}ᶜ) := by
      ext l; simp [GoodStage]
    rw [hEq]
    refine MeasurableSet.inter
      (MeasurableSet.iUnion fun t =>
        measurableSet_lt (hm_u t) (measurable_acceptProb_comp β x hm_ω (hm_s t)))
      (MeasurableSet.iInter fun t =>
        (measurableSet_eq_fun (hm_u t) (measurable_acceptProb_comp β x hm_ω (hm_s t))).compl)
  have hGS_prob : ∀ k x, iidSiteLabels d (GoodStage k x) = 1 := by
    intro k x
    let pairFn : SiteLabels d → Config d n × (ℕ → Spin n × ℝ) :=
      fun l => (sweepUpTo β samp F₀ k l, decodeSiteTrials samp (passRawLabels k l x))
    have hm_pairFn : Measurable pairFn :=
      (measurable_sweepUpTo β hsamp_meas hF₀_meas k).prodMk
        (mcomp (measurable_decodeSiteTrials hsamp_meas)
          (mcomp (measurable_pi_apply x) (measurable_passRawLabels k)))
    have hpair_law : (iidSiteLabels d).map pairFn = μ.prod (trialStreamLaw n) := by
      have hj := jointLaw_sweepUpTo hβ.le hg hsamp_meas hsamp_map hF₀_meas hF₀_law k
      let proj : ((Site d → ℝ) × Config d n) × SiteLabels d → Config d n × (ℕ → Spin n × ℝ) :=
        Prod.map Prod.snd (fun s => decodeSiteTrials samp (evenLabels s x))
      have hm_evx : Measurable (fun s : SiteLabels d => decodeSiteTrials samp (evenLabels s x)) :=
        mcomp (measurable_decodeSiteTrials hsamp_meas)
          (mcomp (measurable_pi_apply x) measurable_evenLabels)
      have hevx_law : (iidSiteLabels d).map
          (fun s : SiteLabels d => decodeSiteTrials samp (evenLabels s x)) = trialStreamLaw n := by
        have hc : (fun s : SiteLabels d => decodeSiteTrials samp (evenLabels s x)) =
            (fun Τ : Site d → ℕ → Spin n × ℝ => Τ x) ∘ (decodeTrials samp) ∘ evenLabels := rfl
        have heven : (iidSiteLabels d).map (@evenLabels d) = iidSiteLabels d := by
          have hc' : (@evenLabels d) = Prod.fst ∘ (fun s => (evenLabels s, oddLabels s)) := rfl
          rw [hc', ← Measure.map_map measurable_fst (measurable_evenLabels.prodMk measurable_oddLabels),
            map_evenOddLabels d, Measure.map_fst_prod, measure_univ, one_smul]
        rw [hc,
          ← Measure.map_map (measurable_pi_apply x)
            ((measurable_decodeTrials hsamp_meas).comp measurable_evenLabels),
          ← Measure.map_map (measurable_decodeTrials hsamp_meas) measurable_evenLabels,
          heven, map_decodeTrials hsamp_meas hsamp_map, fieldTrialLaw, Measure.infinitePi_map_eval]
      have hm_proj : Measurable proj := measurable_snd.prodMap hm_evx
      have hm_j : Measurable (fun l : SiteLabels d =>
          ((prioOf l, sweepUpTo β samp F₀ k l), remStream k l)) :=
        (measurable_prioOf.prodMk (measurable_sweepUpTo β hsamp_meas hF₀_meas k)).prodMk
          (measurable_remStream k)
      have hc : pairFn = proj ∘
          (fun l => ((prioOf l, sweepUpTo β samp F₀ k l), remStream k l)) := rfl
      rw [hc, ← Measure.map_map hm_proj hm_j, hj,
        map_prodMap _ _ measurable_snd hm_evx,
        Measure.map_snd_prod, measure_univ, one_smul, hevx_law]
    let Target : Set (Config d n × (ℕ → Spin n × ℝ)) :=
      {q | (∃ t : ℕ, (q.2 t).2 < acceptProb β x q.1 (q.2 t).1) ∧
            (∀ t : ℕ, (q.2 t).2 ≠ acceptProb β x q.1 (q.2 t).1)}
    have hm_Target : MeasurableSet Target := by
      have hm_s : ∀ t, Measurable (fun q : Config d n × (ℕ → Spin n × ℝ) => (q.2 t).1) := fun t =>
        mcomp measurable_fst (mcomp (measurable_pi_apply t) measurable_snd)
      have hm_u : ∀ t, Measurable (fun q : Config d n × (ℕ → Spin n × ℝ) => (q.2 t).2) := fun t =>
        mcomp measurable_snd (mcomp (measurable_pi_apply t) measurable_snd)
      have hEq : Target =
          (⋃ t : ℕ, {q : Config d n × (ℕ → Spin n × ℝ) |
              (q.2 t).2 < acceptProb β x q.1 (q.2 t).1}) ∩
            (⋂ t : ℕ, {q : Config d n × (ℕ → Spin n × ℝ) |
              (q.2 t).2 = acceptProb β x q.1 (q.2 t).1}ᶜ) := by
        ext q; simp [Target]
      rw [hEq]
      exact (MeasurableSet.iUnion fun t =>
        measurableSet_lt (hm_u t) (measurable_acceptProb_comp β x measurable_fst (hm_s t))).inter
        (MeasurableSet.iInter fun t =>
          (measurableSet_eq_fun (hm_u t)
            (measurable_acceptProb_comp β x measurable_fst (hm_s t))).compl)
    have hpre : GoodStage k x = pairFn ⁻¹' Target := rfl
    rw [hpre, ← Measure.map_apply hm_pairFn hm_Target, hpair_law, Measure.prod_apply hm_Target]
    have hslice : ∀ ω : Config d n, trialStreamLaw n (Prod.mk ω ⁻¹' Target) = 1 :=
      fun ω => trialStreamLaw_accept_and_noTie hβ.le x ω
    simp_rw [hslice, lintegral_const, measure_univ, mul_one]
  let E : Set (SiteLabels d) :=
    (evenLabels ⁻¹' E₀) ∩ (prioOf ⁻¹' {p | GoodPrio p}) ∩
      ⋂ k ∈ Finset.range (2 * d + 1), ⋂ x : Site d, GoodStage k x
  have hE_meas : MeasurableSet E :=
    ((measurable_evenLabels hE₀_meas).inter (measurable_prioOf measurableSet_goodPrio)).inter
      (Finset.measurableSet_biInter _ fun k _ => MeasurableSet.iInter fun x => hGS_meas k x)
  have hE_prob : iidSiteLabels d E = 1 := by
    suffices hcompl : iidSiteLabels d (Eᶜ) = 0 by
      exact (prob_compl_eq_zero_iff hE_meas).mp hcompl
    have heven_law : (iidSiteLabels d).map (@evenLabels d) = iidSiteLabels d := by
      have hc : (@evenLabels d) = Prod.fst ∘ (fun s => (evenLabels s, oddLabels s)) := rfl
      rw [hc, ← Measure.map_map measurable_fst (measurable_evenLabels.prodMk measurable_oddLabels),
        map_evenOddLabels d, Measure.map_fst_prod, measure_univ, one_smul]
    have hprio_law : (iidSiteLabels d).map (@prioOf d) = iidQuantiles d := by
      have hodd : (iidSiteLabels d).map (@oddLabels d) = iidSiteLabels d := by
        have hc : (@oddLabels d) = Prod.snd ∘ (fun s => (evenLabels s, oddLabels s)) := rfl
        rw [hc, ← Measure.map_map measurable_snd (measurable_evenLabels.prodMk measurable_oddLabels),
          map_evenOddLabels d, Measure.map_snd_prod, measure_univ, one_smul]
      have hc : (@prioOf d) = Prod.fst ∘ (fun s => (prioFromSweep s, restFromSweep s)) ∘ oddLabels :=
        rfl
      rw [hc,
        ← Measure.map_map measurable_fst
          ((measurable_prioFromSweep.prodMk measurable_restFromSweep).comp measurable_oddLabels),
        ← Measure.map_map (measurable_prioFromSweep.prodMk measurable_restFromSweep)
          measurable_oddLabels,
        hodd, map_prioRestFromSweep d, Measure.map_fst_prod, measure_univ, one_smul]
    have hsub : Eᶜ ⊆ (evenLabels ⁻¹' (E₀ᶜ)) ∪ (prioOf ⁻¹' ({p | GoodPrio p}ᶜ)) ∪
        ⋃ k ∈ Finset.range (2 * d + 1), ⋃ x : Site d, (GoodStage k x)ᶜ := by
      intro l hl
      simp only [E, Set.compl_inter, Set.compl_iInter, Set.mem_union] at hl
      exact hl
    refine measure_mono_null hsub (measure_union_null (measure_union_null ?_ ?_) ?_)
    · rw [← Measure.map_apply measurable_evenLabels hE₀_meas.compl, heven_law]
      exact (prob_compl_eq_zero_iff hE₀_meas).mpr hE₀_prob
    · rw [← Measure.map_apply measurable_prioOf measurableSet_goodPrio.compl, hprio_law]
      exact (prob_compl_eq_zero_iff measurableSet_goodPrio).mpr (iidQuantiles_goodPrio d)
    · refine (measure_biUnion_null_iff (Finset.range (2 * d + 1)).countable_toSet).mpr fun k _ => ?_
      exact measure_iUnion_null fun x =>
        (prob_compl_eq_zero_iff (hGS_meas k x)).mpr (hGS_prob k x)
  -- Inductive upgrade from approximate determination at `k = 0` to exact determination at `k = 2d + 1`
  have hIH : ∀ k ≤ 2 * d + 1, ∀ l ∈ E, ∀ x : Site d,
      (siteColor (prioOf l) x < k →
        ∃ R : ℕ, ∀ l' ∈ E, (∀ y ∈ shiftedBox x R, l' y = l y) →
          sweepUpTo β samp F₀ k l' x = sweepUpTo β samp F₀ k l x) ∧
      (∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ l' ∈ E, (∀ y ∈ shiftedBox x R, l' y = l y) →
          dist (sweepUpTo β samp F₀ k l' x) (sweepUpTo β samp F₀ k l x) < ε) := by
    intro k
    induction k with
    | zero =>
        intro _ l hl x
        refine ⟨fun hlt => False.elim (Nat.not_lt_zero _ hlt), fun ε hε => ?_⟩
        have hl0 : evenLabels l ∈ E₀ := hl.1.1
        obtain ⟨R, hR⟩ := hE₀_approx (evenLabels l) hl0 x ε hε
        refine ⟨R, fun l' hl' hbox => hR (evenLabels l') hl'.1.1 fun y hy => ?_⟩
        funext m; simp [evenLabels, hbox y hy]
    | succ k ih =>
        intro hk_le l hl x
        have ih_k := ih (Nat.le_of_succ_le hk_le)
        obtain ⟨Mx, hMx⟩ := hl.1.2.2 x
        have hcol_loc : ∀ {l' : SiteLabels d},
            (∀ y ∈ shiftedBox x Mx, l' y = l y) →
            siteColor (prioOf l') x = siteColor (prioOf l) x := by
          intro l' hbox
          exact siteColor_congr_of_not_hasDescChain hMx fun y hy => by
            simp [prioOf, prioFromSweep, oddLabels, hbox y hy]
        have hexact : siteColor (prioOf l) x < k + 1 →
            ∃ R : ℕ, ∀ l' ∈ E, (∀ y ∈ shiftedBox x R, l' y = l y) →
              sweepUpTo β samp F₀ (k + 1) l' x = sweepUpTo β samp F₀ (k + 1) l x := by
          intro hlt
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt_k | heq_k
          · obtain ⟨R₀, hR₀⟩ := (ih_k l hl x).1 hlt_k
            refine ⟨max Mx R₀, fun l' hl' hbox => ?_⟩
            have hcol' : siteColor (prioOf l') x = siteColor (prioOf l) x :=
              hcol_loc (fun y hy => hbox y (shiftedBox_mono x (le_max_left Mx R₀) hy))
            have hne : siteColor (prioOf l) x ≠ k := hlt_k.ne
            have hne' : siteColor (prioOf l') x ≠ k := hcol' ▸ hne
            dsimp only [sweepUpTo, updateColor]
            rw [if_neg hne', if_neg hne]
            exact hR₀ l' hl' (fun y hy => hbox y (shiftedBox_mono x (le_max_right Mx R₀) hy))
          · -- Site `x` has `siteColor (prioOf l) x = k`, so it is resampled at pass `k`!
            have hk_lt : k < 2 * d + 1 := Nat.lt_of_succ_le hk_le
            have hgs : l ∈ GoodStage k x := by
              have hmem := Set.mem_iInter.mp hl.2 k
              have hmem2 := Set.mem_iInter.mp hmem (Finset.mem_range.mpr hk_lt)
              exact Set.mem_iInter.mp hmem2 x
            let ω := sweepUpTo β samp F₀ k l
            let τ := decodeSiteTrials samp (passRawLabels k l x)
            rcases hgs with ⟨hex_t, hnotie⟩
            let t₀ := Nat.find hex_t
            have ht₀_acc : (τ t₀).2 < acceptProb β x ω (τ t₀).1 := Nat.find_spec hex_t
            have ht₀_prev : ∀ j < t₀, acceptProb β x ω (τ j).1 < (τ j).2 := by
              intro j hj
              have hge : acceptProb β x ω (τ j).1 ≤ (τ j).2 := not_lt.mp (Nat.find_min hex_t hj)
              exact lt_of_le_of_ne hge (hnotie j).symm
            -- Minimum strict gap `δ > 0` across trials `0, ..., t₀`
            let gaps : Finset ℝ :=
              (Finset.range (t₀ + 1)).image (fun j => |(τ j).2 - acceptProb β x ω (τ j).1|)
            have hgaps_ne : gaps.Nonempty :=
              ⟨|(τ 0).2 - acceptProb β x ω (τ 0).1|,
                Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.succ_pos t₀))⟩
            let δ : ℝ := gaps.min' hgaps_ne
            have hδ_pos : 0 < δ := by
              rcases Finset.mem_image.mp (Finset.min'_mem gaps hgaps_ne) with ⟨j, _, hEq⟩
              change 0 < gaps.min' hgaps_ne
              rw [← hEq]
              exact abs_pos.mpr (sub_ne_zero.mpr (hnotie j))
            have hδ_le : ∀ j ≤ t₀, δ ≤ |(τ j).2 - acceptProb β x ω (τ j).1| := fun j hj =>
              Finset.min'_le gaps _ (Finset.mem_image_of_mem _
                (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
            -- Lipschitz / continuity tolerance `ε > 0` on `nnNeighbors x` for `acceptProb`
            -- Using `|exp A - exp B| ≤ |A - B|` for `A, B ≤ 0`!
            have hexp_lip : ∀ {a b : ℝ}, a ≤ 0 → b ≤ 0 →
                |Real.exp a - Real.exp b| ≤ |a - b| := by
              intro a b ha hb
              wlog hle : b ≤ a generalizing a b
              · rw [abs_sub_comm, abs_sub_comm a b]
                exact this hb ha (by linarith)
              rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hle)),
                abs_of_nonneg (sub_nonneg.mpr hle)]
              have h1 : Real.exp (b - a) ≥ 1 + (b - a) := by
                have := Real.add_one_le_exp (b - a); linarith
              have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos a).le
              rw [mul_add, mul_one, ← Real.exp_add, add_sub_cancel] at h2
              have hea : Real.exp a ≤ 1 := Real.exp_le_one_iff.mpr ha
              nlinarith
            let ε : ℝ := δ / (2 * β * (2 * (d : ℝ) + 1))
            have hε_pos : 0 < ε := div_pos hδ_pos (by positivity)
            -- Choose radii `R_y` for all `y ∈ nnNeighbors x`
            have hex_Ry : ∀ y : nnNeighbors x, ∃ Ry : ℕ, ∀ l' ∈ E,
                (∀ w ∈ shiftedBox y.1 Ry, l' w = l w) →
                dist (sweepUpTo β samp F₀ k l' y.1) (ω y.1) < ε :=
              fun y => (ih_k l hl y.1).2 ε hε_pos
            choose Ry hRy using hex_Ry
            let Rnb : ℕ := (Finset.univ : Finset (nnNeighbors x)).sup (fun y => Ry y + 1)
            let R : ℕ := max Mx Rnb
            refine ⟨R, fun l' hl' hbox => ?_⟩
            have hcol' : siteColor (prioOf l') x = k :=
              (hcol_loc (fun y hy => hbox y (shiftedBox_mono x (le_max_left Mx Rnb) hy))).trans heq_k
            dsimp only [sweepUpTo, updateColor, decodeTrials]
            rw [if_pos hcol', if_pos heq_k]
            -- Trials at `(k, x)` are identical because `x ∈ shiftedBox x R`
            have hτ_eq : decodeSiteTrials samp (passRawLabels k l' x) = τ := by
              rw [passRawLabels_congr_site k (hbox x (self_mem_shiftedBox x R))]
            rw [hτ_eq]
            -- Neighbor spins of `sweepUpTo k l'` are within `< ε` of `ω`
            let ω' := sweepUpTo β samp F₀ k l'
            have hacc_close : ∀ s : Spin n, |acceptProb β x ω' s - acceptProb β x ω s| < δ := by
              intro s
              have hA_nonpos : β * ∑ y ∈ nnNeighbors x, (spinDot s (ω' y) - 1) ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos hβ.le (Finset.sum_nonpos fun y _ => by
                  linarith [(abs_le.mp (abs_spinDot_le_one s (ω' y))).2])
              have hB_nonpos : β * ∑ y ∈ nnNeighbors x, (spinDot s (ω y) - 1) ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos hβ.le (Finset.sum_nonpos fun y _ => by
                  linarith [(abs_le.mp (abs_spinDot_le_one s (ω y))).2])
              calc |acceptProb β x ω' s - acceptProb β x ω s|
                  ≤ |(β * ∑ y ∈ nnNeighbors x, (spinDot s (ω' y) - 1)) -
                      (β * ∑ y ∈ nnNeighbors x, (spinDot s (ω y) - 1))| :=
                    hexp_lip hA_nonpos hB_nonpos
                _ = β * |∑ y ∈ nnNeighbors x, (spinDot s (ω' y) - spinDot s (ω y))| := by
                    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos hβ]
                    congr 2
                    exact Finset.sum_congr rfl fun y _ => by ring
                _ ≤ β * ∑ y ∈ nnNeighbors x, |spinDot s (ω' y) - spinDot s (ω y)| :=
                    mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hβ.le
                _ ≤ β * ∑ _y ∈ nnNeighbors x, ε := by
                    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y hy => ?_) hβ.le
                    have hy_le : Ry ⟨y, hy⟩ + 1 ≤ R :=
                      (Finset.le_sup (f := fun z : nnNeighbors x => Ry z + 1)
                        (Finset.mem_univ ⟨y, hy⟩)).trans (le_max_right Mx Rnb)
                    have hdist : dist (ω' y) (ω y) < ε :=
                      hRy ⟨y, hy⟩ l' hl' fun w hw =>
                        hbox w (shiftedBox_mono x hy_le
                          (shiftedBox_subset_of_mem_nnNeighbors hy (Ry ⟨y, hy⟩) hw))
                    have hcs : |spinDot s (ω' y) - spinDot s (ω y)| ≤ dist (ω' y) (ω y) := by
                      have hd : spinDot s (ω' y) - spinDot s (ω y) =
                          inner ℝ (s : Vec n) ((ω' y : Vec n) - (ω y : Vec n)) := by
                        unfold spinDot; rw [inner_sub_right]
                      rw [hd]
                      calc |inner ℝ (s : Vec n) ((ω' y : Vec n) - (ω y : Vec n))|
                          ≤ ‖(s : Vec n)‖ * ‖(ω' y : Vec n) - (ω y : Vec n)‖ :=
                            abs_real_inner_le_norm _ _
                        _ = dist (ω' y) (ω y) := by
                            rw [mem_sphere_zero_iff_norm.mp s.2, one_mul]; rfl
                    exact hcs.trans hdist.le
                _ ≤ β * ((2 * (d : ℝ)) * ε) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                    have hc : ((nnNeighbors x).card : ℝ) ≤ 2 * (d : ℝ) := by
                      exact_mod_cast card_nnNeighbors_le x
                    exact mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_right hc hε_pos.le) hβ.le
                _ < δ := by
                    dsimp only [ε]
                    have hden : 0 < 2 * β * (2 * (d : ℝ) + 1) := by positivity
                    have hnum : β * ((2 * (d : ℝ)) * δ) < δ * (2 * β * (2 * (d : ℝ) + 1)) := by
                      nlinarith
                    calc β * ((2 * (d : ℝ)) * (δ / (2 * β * (2 * (d : ℝ) + 1))))
                        = (β * ((2 * (d : ℝ)) * δ)) / (2 * β * (2 * (d : ℝ) + 1)) := by ring
                      _ < δ := (div_lt_iff₀ hden).mpr hnum
            -- Therefore `ω'` accepts at the exact same trial `t₀`!
            have ht₀'_acc : (τ t₀).2 < acceptProb β x ω' (τ t₀).1 := by
              have h1 := hδ_le t₀ le_rfl
              rw [abs_of_neg (sub_neg.mpr ht₀_acc)] at h1
              have h2 := (abs_lt.mp (hacc_close (τ t₀).1)).1
              linarith
            have ht₀'_prev : ∀ j < t₀, ¬ (τ j).2 < acceptProb β x ω' (τ j).1 := by
              intro j hj
              have h1 := hδ_le j hj.le
              rw [abs_of_pos (sub_pos.mpr (ht₀_prev j hj))] at h1
              have h2 := (abs_lt.mp (hacc_close (τ j).1)).2
              linarith
            have hex_t' : ∃ t : ℕ, (τ t).2 < acceptProb β x ω' (τ t).1 := ⟨t₀, ht₀'_acc⟩
            have hfind' : Nat.find hex_t' = t₀ :=
              (Nat.find_eq_iff hex_t').mpr ⟨ht₀'_acc, ht₀'_prev⟩
            unfold rejectSample
            rw [dif_pos hex_t', dif_pos hex_t, hfind']
        refine ⟨hexact, fun ε hε => ?_⟩
        by_cases hlt : siteColor (prioOf l) x < k + 1
        · obtain ⟨R, hR⟩ := hexact hlt
          refine ⟨R, fun l' hl' hbox => ?_⟩
          rw [hR l' hl' hbox, dist_self]
          exact hε
        · obtain ⟨R₀, hR₀⟩ := (ih_k l hl x).2 ε hε
          refine ⟨max Mx R₀, fun l' hl' hbox => ?_⟩
          have hcol' : siteColor (prioOf l') x = siteColor (prioOf l) x :=
            hcol_loc (fun y hy => hbox y (shiftedBox_mono x (le_max_left Mx R₀) hy))
          have hne : siteColor (prioOf l) x ≠ k := fun hEq => hlt (hEq ▸ Nat.lt_succ_self k)
          have hne' : siteColor (prioOf l') x ≠ k := hcol' ▸ hne
          dsimp only [sweepUpTo, updateColor]
          rw [if_neg hne', if_neg hne]
          exact hR₀ l' hl' (fun y hy => hbox y (shiftedBox_mono x (le_max_right Mx R₀) hy))
  refine ⟨F, hF_meas, hF_law, hF_shift, E, hE_meas, hE_prob, fun l hl x => ?_⟩
  exact (hIH (2 * d + 1) le_rfl l hl x).1 (siteColor_lt (prioOf l) x)

end CodingSweep

end XYHeisenberg
