-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Defs.Later
public import XYHeisenberg.Proofs.Interfaces
public import XYHeisenberg.Proofs.Mixed

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Classical

namespace XYHeisenberg

/-!
# Abstract Radial Pointwise Decay Estimate

Proves the radial decay estimate `|G x| * (1 + |x|)^(d - 2) ≤ C` (lines 2013–2035 of the paper)
from global boundedness `|G z| ≤ 1`, nonnegativity and quadratic box-mass growth `BoxMassBound G`,
and first-order normal difference bounds `NormalEstimates G`.

Rather than bounding `G` inside an upper cutoff (which would couple circularly to the tail `M`),
we induct on the lower tail cutoff `R : ℕ`, showing `|G x| * (1 + R)^(d - 2) ≤ D` for all
`x` with `R ≤ linfNorm x`. For `T = linfNorm x ≥ R`, the tail condition `T ≤ 32 * linfNorm z`
implies `⌈R / 32⌉ ≤ linfNorm z`, controlled by the induction hypothesis at `(R + 31) / 32 < R`.
-/

section RadialHelpers

private lemma mem_box_iff_linfNorm {d : ℕ} {R : ℕ} {x : Site d} :
    x ∈ box (d := d) R ↔ linfNorm x ≤ R := by
  simp only [box, linfNorm, Fintype.mem_piFinset, Finset.mem_Icc, Finset.sup_le_iff,
    Finset.mem_univ, forall_true_left]
  refine forall_congr' fun _ => ?_
  omega

private lemma card_box_eq {d : ℕ} (R : ℕ) :
    (box (d := d) R).card = (2 * R + 1) ^ d := by
  unfold box
  rw [Fintype.card_piFinset]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  omega

private lemma linfNorm_add_le {d : ℕ} (x y : Site d) :
    linfNorm (x + y) ≤ linfNorm x + linfNorm y := by
  simp only [linfNorm, Finset.sup_le_iff, Finset.mem_univ, forall_true_left]
  intro i
  have hx : (x i).natAbs ≤ Finset.univ.sup (fun j : Fin d => (x j).natAbs) :=
    Finset.le_sup (f := fun j : Fin d => (x j).natAbs) (Finset.mem_univ i)
  have hy : (y i).natAbs ≤ Finset.univ.sup (fun j : Fin d => (y j).natAbs) :=
    Finset.le_sup (f := fun j : Fin d => (y j).natAbs) (Finset.mem_univ i)
  change (x i + y i).natAbs ≤ _
  omega

private lemma shiftedBox_subset_box {d : ℕ} (x : Site d) (L R : ℕ)
    (h : linfNorm x + L ≤ R) :
    shiftedBox x L ⊆ box (d := d) R := by
  intro z hz
  rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
  rw [mem_box_iff_linfNorm] at hw ⊢
  exact (linfNorm_add_le x w).trans (by omega)

private lemma sum_shiftedBox {d : ℕ} (G : Site d → ℝ) (x : Site d) (L : ℕ) :
    ∑ z ∈ shiftedBox x L, G z = ∑ w ∈ box (d := d) L, G (x + w) := by
  unfold shiftedBox
  exact Finset.sum_image (fun _ _ _ _ h => add_left_cancel h)

private lemma latticeDot_add {d : ℕ} (x y h : Site d) :
    latticeDot (x + y) h = latticeDot x h + latticeDot y h := by
  simp [latticeDot, add_mul, Finset.sum_add_distrib]

private lemma latticeDot_unitStep {d : ℕ} (u : Site d) (i : Fin d) :
    latticeDot u (unitStep i) = u i := by
  simp [latticeDot, unitStep]

private lemma latticeDot_neg_unitStep {d : ℕ} (u : Site d) (i : Fin d) :
    latticeDot u (-unitStep i) = -u i := by
  simp [latticeDot, unitStep, Finset.sum_neg_distrib]

private lemma latticeDot_zsmul_add {d : ℕ} (u : Site d) (s t : ℤ) (i j : Fin d) :
    latticeDot u (s • unitStep i + t • unitStep j) = s * u i + t * u j := by
  have hs : latticeDot u (s • unitStep i) = s * u i := by
    calc ∑ k : Fin d, u k * (s • unitStep i) k
        = ∑ k : Fin d, s * (u k * unitStep i k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Pi.smul_apply, smul_eq_mul]
          ring
      _ = s * latticeDot u (unitStep i) := by rw [latticeDot, Finset.mul_sum]
      _ = s * u i := by rw [latticeDot_unitStep]
  have ht : latticeDot u (t • unitStep j) = t * u j := by
    calc ∑ k : Fin d, u k * (t • unitStep j) k
        = ∑ k : Fin d, t * (u k * unitStep j k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Pi.smul_apply, smul_eq_mul]
          ring
      _ = t * latticeDot u (unitStep j) := by rw [latticeDot, Finset.mul_sum]
      _ = t * u j := by rw [latticeDot_unitStep]
  calc latticeDot u (s • unitStep i + t • unitStep j)
      = ∑ k : Fin d, (u k * (s • unitStep i) k + u k * (t • unitStep j) k) := by
        unfold latticeDot
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Pi.add_apply, mul_add]
    _ = latticeDot u (s • unitStep i) + latticeDot u (t • unitStep j) :=
        Finset.sum_add_distrib
    _ = s * u i + t * u j := by rw [hs, ht]

private lemma latticeDot_ge_neg_two_linfNorm {d : ℕ} {h : Site d}
    (hh : ReflectionNormal h) (u : Site d) :
    -2 * (linfNorm u : ℤ) ≤ latticeDot u h := by
  rcases hh with ⟨i, rfl | rfl⟩ | ⟨i, j, _, s, t, hs, ht, rfl⟩
  · have hi : (u i).natAbs ≤ linfNorm u :=
      Finset.le_sup (f := fun k : Fin d => (u k).natAbs) (Finset.mem_univ i)
    rw [latticeDot_unitStep]
    omega
  · have hi : (u i).natAbs ≤ linfNorm u :=
      Finset.le_sup (f := fun k : Fin d => (u k).natAbs) (Finset.mem_univ i)
    rw [latticeDot_neg_unitStep]
    omega
  · have hi : (u i).natAbs ≤ linfNorm u :=
      Finset.le_sup (f := fun k : Fin d => (u k).natAbs) (Finset.mem_univ i)
    have hj : (u j).natAbs ≤ linfNorm u :=
      Finset.le_sup (f := fun k : Fin d => (u k).natAbs) (Finset.mem_univ j)
    have hs' : s = 1 ∨ s = -1 := by omega
    have ht' : t = 1 ∨ t = -1 := by omega
    rw [latticeDot_zsmul_add]
    rcases hs' with rfl | rfl <;> rcases ht' with rfl | rfl <;> omega

/-- Converts first-order normal difference bounds at scale `T = linfNorm x` into uniform
unit-coordinate difference bounds throughout the `ℓ^∞`-ball of radius `L` around `x`,
using `Mixed.frame` and `Mixed.coords`. -/
private lemma unit_diff_near {d : ℕ} (hd : 3 ≤ d) {G : Site d → ℝ}
    {C₁ : ℝ} (hC₁_pos : 0 < C₁)
    (hC₁ : ∀ (R : ℕ), 64 ≤ R →
      ∀ (x h : Site d), ReflectionNormal h → (R : ℤ) ≤ 2 * latticeDot x h →
      ∀ M : ℝ, 0 ≤ M → (∀ z : Site d, R ≤ 32 * linfNorm z → |G z| ≤ M) →
        |normalDiff h 1 G x| * (R : ℝ) ^ 1 ≤ C₁ * M)
    (x : Site d) {L : ℕ} (h64 : 64 ≤ linfNorm x) (hL : 4 * L + 4 ≤ linfNorm x)
    {M : ℝ} (hM : 0 ≤ M) (htail : ∀ z : Site d, linfNorm x ≤ 32 * linfNorm z → |G z| ≤ M) :
    ∀ (y : Site d) (j : Fin d), linfNorm (y - x) ≤ L →
      |G (y + unitStep j) - G y| ≤ 2 * (C₁ * M / (linfNorm x : ℝ)) := by
  let T := linfNorm x
  have hT_pos : (0 : ℝ) < (T : ℝ) := by
    have : 0 < T := by omega
    positivity
  obtain ⟨_p, v, hv, hdot, hrepr, hx, _hp⟩ := Mixed.frame hd x
  have hb_word : ∀ w : Mixed.Word d, w.length = 1 → ∀ z, Mixed.Room v T 0 z →
      |Mixed.diff v 1 w G z| ≤ C₁ * M / (T : ℝ) := by
    intro w hw z hz
    rcases w with _ | ⟨i, _ | ⟨_, _⟩⟩
    · simp at hw
    · have hroom : (T : ℤ) ≤ 2 * latticeDot z (v i) := by
        have h0 := hz i
        omega
      have hnd := hC₁ T h64 z (v i) (hv i) hroom M hM htail
      rw [pow_one, ← le_div_iff₀ hT_pos] at hnd
      simpa [Mixed.diff, normalDiff] using hnd
    · simp only [List.length_cons] at hw
      omega
  intro y j hy
  have hy_room : Mixed.Room v T 1 y := by
    intro i
    have hxi : (T : ℤ) ≤ latticeDot x (v i) := hx i
    have hyx : -2 * (linfNorm (y - x) : ℤ) ≤ latticeDot (y - x) (v i) :=
      latticeDot_ge_neg_two_linfNorm (hv i) (y - x)
    have hsum : latticeDot y (v i) = latticeDot x (v i) + latticeDot (y - x) (v i) := by
      have hy_eq : y = x + (y - x) := by abel
      conv_lhs => rw [hy_eq]
      exact latticeDot_add x (y - x) (v i)
    omega
  have hc := Mixed.coords (v := v) (f := G) hdot hrepr T 1 (C₁ * M / (T : ℝ))
    (by positivity) hb_word [j] [] rfl y hy_room
  simpa [coordDiff, Mixed.diff] using hc

private def siteL1 {d : ℕ} (w : Site d) : ℕ :=
  ∑ i : Fin d, (w i).natAbs

private lemma siteL1_le {d : ℕ} (w : Site d) :
    siteL1 w ≤ d * linfNorm w := by
  calc ∑ i : Fin d, (w i).natAbs
      ≤ ∑ _i : Fin d, linfNorm w :=
        Finset.sum_le_sum fun i _ =>
          Finset.le_sup (f := fun j : Fin d => (w j).natAbs) (Finset.mem_univ i)
    _ = d * linfNorm w := by simp

/-- Telescoping unit coordinate differences along a monotone lattice path inside `shiftedBox x L`. -/
private lemma telescope_box {d : ℕ} (G : Site d → ℝ) (x : Site d) (L : ℕ)
    {E : ℝ} (hE : 0 ≤ E)
    (hstep : ∀ (y : Site d) (j : Fin d), linfNorm (y - x) ≤ L → |G (y + unitStep j) - G y| ≤ E) :
    ∀ w : Site d, linfNorm w ≤ L → |G (x + w) - G x| ≤ (d : ℝ) * (L : ℝ) * E := by
  have hrec : ∀ (m : ℕ) (w : Site d), siteL1 w = m → linfNorm w ≤ L →
      |G (x + w) - G x| ≤ (m : ℝ) * E := by
    intro m
    induction m with
    | zero =>
      intro w hm _
      have hw0 : w = 0 := by
        ext i
        have hsum := Finset.sum_eq_zero_iff.mp hm i (Finset.mem_univ i)
        change (w i).natAbs = 0 at hsum
        simp only [Pi.zero_apply]
        omega
      subst hw0
      simp
    | succ m ih =>
      intro w hm hwL
      have hex : ∃ j : Fin d, w j ≠ 0 := by
        by_contra! hall
        have hzero : siteL1 w = 0 := by
          unfold siteL1
          exact Finset.sum_eq_zero fun i _ => by simp [hall i]
        omega
      obtain ⟨j, hj⟩ := hex
      have hsign : 0 < w j ∨ w j < 0 := by omega
      rcases hsign with hj_pos | hj_neg
      · let w' : Site d := w - unitStep j
        have hw'L : linfNorm w' ≤ L := by
          simp only [linfNorm, Finset.sup_le_iff, Finset.mem_univ, forall_true_left]
          intro i
          have hwi : (w i).natAbs ≤ L :=
            (Finset.le_sup (f := fun k : Fin d => (w k).natAbs) (Finset.mem_univ i)).trans hwL
          by_cases hij : i = j
          · subst hij
            simp only [w', Pi.sub_apply, unitStep, ↓reduceIte]
            omega
          · simp [w', unitStep, hij, hwi]
        have hw'm : siteL1 w' = m := by
          have h1 := (Finset.add_sum_erase Finset.univ (fun i => (w i).natAbs)
            (Finset.mem_univ j)).symm
          have h2 := (Finset.add_sum_erase Finset.univ (fun i => (w' i).natAbs)
            (Finset.mem_univ j)).symm
          have herase : ∑ i ∈ Finset.univ.erase j, (w' i).natAbs =
              ∑ i ∈ Finset.univ.erase j, (w i).natAbs := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hij : i ≠ j := (Finset.mem_erase.mp hi).1
            simp [w', unitStep, hij]
          have hwj : (w' j).natAbs + 1 = (w j).natAbs := by
            simp only [w', Pi.sub_apply, unitStep, ↓reduceIte]
            omega
          change siteL1 w = _ at h1
          change siteL1 w' = _ at h2
          omega
        have hx_eq : x + w = (x + w') + unitStep j := by
          ext i
          simp only [w', Pi.add_apply, Pi.sub_apply]
          ring
        have h1 : |G (x + w) - G (x + w')| ≤ E := by
          rw [hx_eq]
          exact hstep (x + w') j (by simpa using hw'L)
        have h2 : |G (x + w') - G x| ≤ (m : ℝ) * E := ih w' hw'm hw'L
        refine (abs_sub_le (G (x + w)) (G (x + w')) (G x)).trans ?_
        refine (add_le_add h1 h2).trans_eq ?_
        push_cast
        ring
      · let w' : Site d := w + unitStep j
        have hw'L : linfNorm w' ≤ L := by
          simp only [linfNorm, Finset.sup_le_iff, Finset.mem_univ, forall_true_left]
          intro i
          have hwi : (w i).natAbs ≤ L :=
            (Finset.le_sup (f := fun k : Fin d => (w k).natAbs) (Finset.mem_univ i)).trans hwL
          by_cases hij : i = j
          · subst hij
            simp only [w', Pi.add_apply, unitStep, ↓reduceIte]
            omega
          · simp [w', unitStep, hij, hwi]
        have hw'm : siteL1 w' = m := by
          have h1 := (Finset.add_sum_erase Finset.univ (fun i => (w i).natAbs)
            (Finset.mem_univ j)).symm
          have h2 := (Finset.add_sum_erase Finset.univ (fun i => (w' i).natAbs)
            (Finset.mem_univ j)).symm
          have herase : ∑ i ∈ Finset.univ.erase j, (w' i).natAbs =
              ∑ i ∈ Finset.univ.erase j, (w i).natAbs := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hij : i ≠ j := (Finset.mem_erase.mp hi).1
            simp [w', unitStep, hij]
          have hwj : (w' j).natAbs + 1 = (w j).natAbs := by
            simp only [w', Pi.add_apply, unitStep, ↓reduceIte]
            omega
          change siteL1 w = _ at h1
          change siteL1 w' = _ at h2
          omega
        have hx_eq : x + w' = (x + w) + unitStep j := by
          ext i
          simp only [w', Pi.add_apply]
          ring
        have h1 : |G (x + w) - G (x + w')| ≤ E := by
          rw [abs_sub_comm, hx_eq]
          exact hstep (x + w) j (by simpa using hwL)
        have h2 : |G (x + w') - G x| ≤ (m : ℝ) * E := ih w' hw'm hw'L
        refine (abs_sub_le (G (x + w)) (G (x + w')) (G x)).trans ?_
        refine (add_le_add h1 h2).trans_eq ?_
        push_cast
        ring
  intro w hwL
  have hm_le : siteL1 w ≤ d * L := (siteL1_le w).trans (Nat.mul_le_mul_left d hwL)
  refine (hrec (siteL1 w) w rfl hwL).trans ?_
  have hcast : ((siteL1 w : ℕ) : ℝ) ≤ (d : ℝ) * (L : ℝ) := by exact_mod_cast hm_le
  exact mul_le_mul_of_nonneg_right hcast hE

end RadialHelpers

/-- Abstract radial decay estimate `|G x| * (1 + |x|)^(d - 2) ≤ C` from lines 2013–2035. -/
theorem radial_estimate {d : ℕ} (hd : 3 ≤ d) (G : Site d → ℝ)
    (hb : ∀ z, |G z| ≤ 1) (hm : BoxMassBound G) (hn : NormalEstimates G) :
    RadialBound G := by
  obtain ⟨hG_nonneg, C_m, hCm_pos, hCm⟩ := hm
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := hn 1
  let K : ℕ := max 8 (Nat.ceil (4 * (d : ℝ) * C₁ * 32 ^ (d - 2)))
  have hK8 : 8 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := by omega
  have hK_real_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hK_bound : 4 * (d : ℝ) * C₁ * 32 ^ (d - 2) ≤ (K : ℝ) := by
    have hceil : Nat.ceil (4 * (d : ℝ) * C₁ * 32 ^ (d - 2)) ≤ K := le_max_right 8 _
    exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  let R₀ : ℕ := 64 * K
  let D : ℝ := max ((1 + (R₀ : ℝ)) ^ (d - 2)) (8 * C_m * (K : ℝ) ^ d)
  have hD_pos : 0 < D := lt_max_of_lt_left (by positivity)
  have hD_base : (1 + (R₀ : ℝ)) ^ (d - 2) ≤ D := le_max_left _ _
  have hD_mass : 4 * C_m * (K : ℝ) ^ d ≤ D / 2 := by
    have h8 : 8 * C_m * (K : ℝ) ^ d ≤ D := le_max_right _ _
    linarith
  have hind : ∀ R : ℕ, ∀ x : Site d, R ≤ linfNorm x →
      |G x| * (1 + (R : ℝ)) ^ (d - 2) ≤ D := by
    refine fun R => Nat.strong_induction_on R fun R ih x hxR => ?_
    by_cases hsmall : R < R₀
    · have hR_le : 1 + (R : ℝ) ≤ 1 + (R₀ : ℝ) := by
        have : (R : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hsmall.le
        linarith
      calc |G x| * (1 + (R : ℝ)) ^ (d - 2)
          ≤ 1 * (1 + (R₀ : ℝ)) ^ (d - 2) :=
            mul_le_mul (hb x) (pow_le_pow_left₀ (by positivity) hR_le _)
              (by positivity) (by positivity)
        _ = (1 + (R₀ : ℝ)) ^ (d - 2) := one_mul _
        _ ≤ D := hD_base
    · have hR₀ : R₀ ≤ R := Nat.le_of_not_lt hsmall
      have hR64 : 64 ≤ R := by
        have : 64 * 8 ≤ 64 * K := Nat.mul_le_mul_left 64 hK8
        omega
      let R' : ℕ := (R + 31) / 32
      have hR'_lt : R' < R := by omega
      have hR_le_32R' : R ≤ 32 * R' := by omega
      let M : ℝ := D * 32 ^ (d - 2) / (1 + (R : ℝ)) ^ (d - 2)
      have hM_nonneg : 0 ≤ M := by unfold M; positivity
      let T : ℕ := linfNorm x
      have hT_ge_R₀ : 64 * K ≤ T := hR₀.trans hxR
      have hT64 : 64 ≤ T := hR64.trans hxR
      have hT_real_pos : (0 : ℝ) < (T : ℝ) := by
        have : 0 < T := by omega
        positivity
      have htail : ∀ z : Site d, T ≤ 32 * linfNorm z → |G z| ≤ M := by
        intro z hz
        have hR'_le : R' ≤ linfNorm z := by omega
        have hih := ih R' hR'_lt z hR'_le
        have hscale : 1 + (R : ℝ) ≤ 32 * (1 + (R' : ℝ)) := by
          have : (R : ℝ) ≤ 32 * (R' : ℝ) := by exact_mod_cast hR_le_32R'
          linarith
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (1 + (R : ℝ)) ^ (d - 2))]
        calc |G z| * (1 + (R : ℝ)) ^ (d - 2)
            ≤ |G z| * (32 * (1 + (R' : ℝ))) ^ (d - 2) :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by positivity) hscale _) (abs_nonneg _)
          _ = (|G z| * (1 + (R' : ℝ)) ^ (d - 2)) * 32 ^ (d - 2) := by
              rw [mul_pow]; ring
          _ ≤ D * 32 ^ (d - 2) :=
              mul_le_mul_of_nonneg_right hih (by positivity)
      let L : ℕ := T / K
      have hKL_le : K * L ≤ T := Nat.mul_div_le T K
      have hT_lt_KL1 : T < K * (L + 1) := Nat.lt_mul_div_succ T hK_pos
      have h8L_le : 8 * L ≤ T := (Nat.mul_le_mul_right L hK8).trans hKL_le
      have h64L : 64 ≤ L := by
        have hlt : 64 * K < (L + 1) * K := by
          rw [Nat.mul_comm (L + 1) K]
          exact hT_ge_R₀.trans_lt hT_lt_KL1
        have : 64 < L + 1 := Nat.lt_of_mul_lt_mul_right hlt
        omega
      have hroom_L : 4 * L + 4 ≤ T := by omega
      have hstep := unit_diff_near hd hC₁_pos hC₁ x hT64 hroom_L hM_nonneg htail
      let E : ℝ := 2 * (C₁ * M / (T : ℝ))
      have hE_nonneg : 0 ≤ E := by unfold E; positivity
      have htelescope := telescope_box G x L hE_nonneg hstep
      -- Bound `(d : ℝ) * (L : ℝ) * E * (1 + (R : ℝ))^(d - 2) ≤ D / 2`.
      have htele_scaled :
          (d : ℝ) * (L : ℝ) * E * (1 + (R : ℝ)) ^ (d - 2) ≤ D / 2 := by
        have hKL_real : (K : ℝ) * (L : ℝ) ≤ (T : ℝ) := by exact_mod_cast hKL_le
        have hL_div_T : (L : ℝ) / (T : ℝ) ≤ 1 / (K : ℝ) := by
          rw [div_le_div_iff₀ hT_real_pos hK_real_pos, one_mul, mul_comm]
          exact hKL_real
        have hM_eq : M * (1 + (R : ℝ)) ^ (d - 2) = D * 32 ^ (d - 2) :=
          div_mul_cancel₀ _ (by positivity)
        calc (d : ℝ) * (L : ℝ) * E * (1 + (R : ℝ)) ^ (d - 2)
            = 2 * (d : ℝ) * C₁ * (M * (1 + (R : ℝ)) ^ (d - 2)) * ((L : ℝ) / (T : ℝ)) := by
              unfold E
              ring
          _ = 2 * (d : ℝ) * C₁ * (D * 32 ^ (d - 2)) * ((L : ℝ) / (T : ℝ)) := by
              rw [hM_eq]
          _ ≤ 2 * (d : ℝ) * C₁ * (D * 32 ^ (d - 2)) * (1 / (K : ℝ)) :=
              mul_le_mul_of_nonneg_left hL_div_T (by positivity)
          _ = (4 * (d : ℝ) * C₁ * 32 ^ (d - 2) / (K : ℝ)) * (D / 2) := by
              ring
          _ ≤ 1 * (D / 2) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              rwa [div_le_one hK_real_pos]
          _ = D / 2 := one_mul _
      -- Bound `(∑ w ∈ box L, G (x + w)) * (1 + (R : ℝ))^(d - 2) ≤ (D / 2) * (box L).card`.
      have hmass_scaled :
          (∑ w ∈ box (d := d) L, G (x + w)) * (1 + (R : ℝ)) ^ (d - 2) ≤
            (D / 2) * ((box (d := d) L).card : ℝ) := by
        have hsub : shiftedBox x L ⊆ box (d := d) (2 * T) :=
          shiftedBox_subset_box x L (2 * T) (by change T + L ≤ 2 * T; omega)
        have hsum_le : ∑ w ∈ box (d := d) L, G (x + w) ≤ 4 * C_m * (1 + (T : ℝ)) ^ 2 := by
          calc ∑ w ∈ box (d := d) L, G (x + w)
              = ∑ z ∈ shiftedBox x L, G z := (sum_shiftedBox G x L).symm
            _ ≤ ∑ z ∈ box (d := d) (2 * T), G z :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => hG_nonneg z)
            _ ≤ C_m * ((2 * T : ℕ) : ℝ) ^ 2 := hCm (2 * T) (by omega)
            _ = 4 * C_m * (T : ℝ) ^ 2 := by push_cast; ring
            _ ≤ 4 * C_m * (1 + (T : ℝ)) ^ 2 := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact pow_le_pow_left₀ (by positivity) (by linarith) 2
        have h1T_le : 1 + (T : ℝ) ≤ (K : ℝ) * ((2 * L + 1 : ℕ) : ℝ) := by
          have hnat : 1 + T ≤ K * (2 * L + 1) := by
            have h1 : 1 + T ≤ K * (L + 1) := by omega
            have h2 : K * (L + 1) ≤ K * (2 * L + 1) :=
              Nat.mul_le_mul_left K (by omega)
            exact h1.trans h2
          exact_mod_cast hnat
        have hpow_d : (1 + (T : ℝ)) ^ d ≤ (K : ℝ) ^ d * ((box (d := d) L).card : ℝ) := by
          rw [card_box_eq, Nat.cast_pow, ← mul_pow]
          exact pow_le_pow_left₀ (by positivity) h1T_le d
        have hd_split : (1 + (T : ℝ)) ^ (d - 2) * (1 + (T : ℝ)) ^ 2 = (1 + (T : ℝ)) ^ d := by
          rw [← pow_add, show d - 2 + 2 = d by omega]
        have hRT : (1 + (R : ℝ)) ^ (d - 2) ≤ (1 + (T : ℝ)) ^ (d - 2) := by
          have : (R : ℝ) ≤ (T : ℝ) := by exact_mod_cast hxR
          exact pow_le_pow_left₀ (by positivity) (by linarith) _
        calc (∑ w ∈ box (d := d) L, G (x + w)) * (1 + (R : ℝ)) ^ (d - 2)
            ≤ (4 * C_m * (1 + (T : ℝ)) ^ 2) * (1 + (T : ℝ)) ^ (d - 2) :=
              mul_le_mul hsum_le hRT (by positivity) (by positivity)
          _ = 4 * C_m * ((1 + (T : ℝ)) ^ (d - 2) * (1 + (T : ℝ)) ^ 2) := by ring
          _ = 4 * C_m * (1 + (T : ℝ)) ^ d := by rw [hd_split]
          _ ≤ 4 * C_m * ((K : ℝ) ^ d * ((box (d := d) L).card : ℝ)) :=
              mul_le_mul_of_nonneg_left hpow_d (by positivity)
          _ = (4 * C_m * (K : ℝ) ^ d) * ((box (d := d) L).card : ℝ) := by ring
          _ ≤ (D / 2) * ((box (d := d) L).card : ℝ) :=
              mul_le_mul_of_nonneg_right hD_mass (by positivity)
      -- Average the telescoped bound over `w ∈ box L`.
      have hcard_pos : (0 : ℝ) < ((box (d := d) L).card : ℝ) := by
        rw [card_box_eq]
        positivity
      have havg : ((box (d := d) L).card : ℝ) * (G x * (1 + (R : ℝ)) ^ (d - 2)) ≤
          ((box (d := d) L).card : ℝ) * D := by
        have hpt : ∀ w ∈ box (d := d) L,
            G x * (1 + (R : ℝ)) ^ (d - 2) ≤
              G (x + w) * (1 + (R : ℝ)) ^ (d - 2) + D / 2 := by
          intro w hw
          have hwL : linfNorm w ≤ L := mem_box_iff_linfNorm.mp hw
          have hdiff : G x - G (x + w) ≤ (d : ℝ) * (L : ℝ) * E := by
            have habs := htelescope w hwL
            linarith [(abs_le.mp habs).1]
          have hmul := mul_le_mul_of_nonneg_right hdiff
            (by positivity : (0 : ℝ) ≤ (1 + (R : ℝ)) ^ (d - 2))
          linarith [htele_scaled]
        calc ((box (d := d) L).card : ℝ) * (G x * (1 + (R : ℝ)) ^ (d - 2))
            = ∑ _w ∈ box (d := d) L, (G x * (1 + (R : ℝ)) ^ (d - 2)) := by
                simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ w ∈ box (d := d) L, (G (x + w) * (1 + (R : ℝ)) ^ (d - 2) + D / 2) :=
                Finset.sum_le_sum hpt
          _ = (∑ w ∈ box (d := d) L, G (x + w)) * (1 + (R : ℝ)) ^ (d - 2) +
                ((box (d := d) L).card : ℝ) * (D / 2) := by
                rw [Finset.sum_add_distrib, ← Finset.sum_mul]
                simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (D / 2) * ((box (d := d) L).card : ℝ) +
                ((box (d := d) L).card : ℝ) * (D / 2) :=
                add_le_add hmass_scaled le_rfl
          _ = ((box (d := d) L).card : ℝ) * D := by ring
      rw [abs_of_nonneg (hG_nonneg x)]
      exact le_of_mul_le_mul_left havg hcard_pos
  exact ⟨D, hD_pos, fun x => hind (linfNorm x) x le_rfl⟩

/-- Full `PointwiseDecay G` combining `radial_estimate` with `Mixed.decay_of_normal_and_radial`. -/
theorem decay_of_estimates {d : ℕ} (hd : 3 ≤ d) (G : Site d → ℝ)
    (hb : ∀ z, |G z| ≤ 1) (hm : BoxMassBound G) (hn : NormalEstimates G) :
    PointwiseDecay G :=
  Mixed.decay_of_normal_and_radial hd G hn (radial_estimate hd G hb hm hn)

end XYHeisenberg
