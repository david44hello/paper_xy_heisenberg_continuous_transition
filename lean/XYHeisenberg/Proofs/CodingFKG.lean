-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Defs.Later
public import XYHeisenberg.Proofs.Interfaces
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-!
# Lexicographic Site Ordering, Multivariate FKG/Holley, and Sequential Quantile Couplings

Sequential sampling for Proposition 11.2.
1. Translation-invariant lexicographic total order `siteLe` on `Site d` and canonical sorted
   site lists `sortedSites Λ`, with shift equivariance and subset filtering.
2. 1D inverse-CDF transform `invCDF1D`, joint parameter continuity, and exact `[0, 1]`
   pushforward identity.
3. Continuous list-marginal integration `intList`, multivariate FKG association and Holley
   likelihood-ratio comparison, and sequential quantile sampling `cubeSeqSample` with exact
   pushforward law, shift equivariance, and subset monotone coupling.
-/

noncomputable section

open MeasureTheory Filter Topology Classical Set
open scoped ENNReal BigOperators

namespace XYHeisenberg

namespace CodingFKG

/-! ### Part 1: Translation-Invariant Lexicographic Ordering on `Site d` -/

/-- Explicit strict lexicographic order on `List ℤ`. -/
def listLt : List ℤ → List ℤ → Prop
  | [], _ :: _ => True
  | a :: as, b :: bs => a < b ∨ (a = b ∧ listLt as bs)
  | _, _ => False

instance instDecidableRelListLt : DecidableRel listLt
  | [], [] => isFalse not_false
  | [], _ :: _ => isTrue trivial
  | _ :: _, [] => isFalse not_false
  | a :: as, b :: bs =>
      haveI : Decidable (listLt as bs) := instDecidableRelListLt as bs
      inferInstanceAs (Decidable (a < b ∨ (a = b ∧ listLt as bs)))

private lemma listLt_irrefl : ∀ as : List ℤ, ¬ listLt as as
  | [] => not_false
  | a :: as => by
      simp only [listLt, lt_irrefl, false_or, true_and]
      exact listLt_irrefl as

private lemma listLt_trans : ∀ {as bs cs : List ℤ}, listLt as bs → listLt bs cs → listLt as cs
  | [], _ :: _, _ :: _, _, _ => trivial
  | _ :: _, [], _, h1, _ => False.elim h1
  | _, _ :: _, [], _, h2 => False.elim h2
  | a :: as, b :: bs, c :: cs, h1, h2 => by
      simp only [listLt] at h1 h2 ⊢
      rcases h1 with hab | ⟨rfl, h1'⟩
      · rcases h2 with hbc | ⟨rfl, _⟩
        · exact Or.inl (lt_trans hab hbc)
        · exact Or.inl hab
      · rcases h2 with hbc | ⟨rfl, h2'⟩
        · exact Or.inl hbc
        · exact Or.inr ⟨rfl, listLt_trans h1' h2'⟩

private lemma listLt_total : ∀ as bs : List ℤ, listLt as bs ∨ as = bs ∨ listLt bs as
  | [], [] => Or.inr (Or.inl rfl)
  | [], _ :: _ => Or.inl trivial
  | _ :: _, [] => Or.inr (Or.inr trivial)
  | a :: as, b :: bs => by
      simp only [listLt]
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact Or.inl (Or.inl hab)
      · rcases listLt_total as bs with h1 | rfl | h2
        · exact Or.inl (Or.inr ⟨rfl, h1⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, h2⟩))
      · exact Or.inr (Or.inr (Or.inl hba))

private lemma listLt_zipWith_add :
    ∀ (as bs cs : List ℤ), as.length = cs.length → bs.length = cs.length →
      (listLt (List.zipWith (· + ·) as cs) (List.zipWith (· + ·) bs cs) ↔ listLt as bs)
  | [], [], [], _, _ => by simp [listLt]
  | a :: as, b :: bs, c :: cs, ha, hb => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at ha hb
      simp only [List.zipWith_cons_cons, listLt]
      rw [listLt_zipWith_add as bs cs ha hb]
      constructor <;> rintro (h | ⟨h1, h2⟩)
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, h2⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, h2⟩
  | [], _ :: _, _ :: _, ha, _ => by simp at ha
  | _ :: _, [], _ :: _, _, hb => by simp at hb
  | _ :: _, _ :: _, [], ha, _ => by simp at ha
  | [], _ :: _, [], _, hb => by simp at hb
  | _ :: _, [], [], ha, _ => by simp at ha

/-- Lexicographic weak order on `Site d = Fin d → ℤ`. -/
def siteLe {d : ℕ} (x y : Site d) : Prop :=
  listLt (List.ofFn x) (List.ofFn y) ∨ x = y

/-- Strict lexicographic order on `Site d`. -/
def siteLt {d : ℕ} (x y : Site d) : Prop :=
  listLt (List.ofFn x) (List.ofFn y)

instance instDecidableRelSiteLe {d : ℕ} : DecidableRel (@siteLe d) :=
  fun x y => inferInstanceAs (Decidable (listLt (List.ofFn x) (List.ofFn y) ∨ x = y))

instance instIsTransSiteLe {d : ℕ} : IsTrans (Site d) siteLe :=
  ⟨by
    rintro x y z (hxy | rfl) (hyz | rfl)
    · exact Or.inl (listLt_trans hxy hyz)
    · exact Or.inl hxy
    · exact Or.inl hyz
    · exact Or.inr rfl⟩

instance instAntisymmSiteLe {d : ℕ} : Std.Antisymm (@siteLe d) :=
  ⟨by
    rintro x y (hxy | rfl) (hyx | hEq)
    · exact False.elim (listLt_irrefl _ (listLt_trans hxy hyx))
    · exact hEq.symm
    · rfl
    · rfl⟩

instance instTotalSiteLe {d : ℕ} : Std.Total (@siteLe d) :=
  ⟨fun x y => by
    rcases listLt_total (List.ofFn x) (List.ofFn y) with h1 | hEq | h2
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr (List.ofFn_injective hEq))
    · exact Or.inr (Or.inl h2)⟩

private lemma list_ofFn_add {d : ℕ} (x z : Site d) :
    List.ofFn (x + z) = List.zipWith (· + ·) (List.ofFn x) (List.ofFn z) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2; simp

lemma siteLe_add_right {d : ℕ} (x y z : Site d) :
    siteLe (x + z) (y + z) ↔ siteLe x y := by
  unfold siteLe
  rw [list_ofFn_add x z, list_ofFn_add y z,
    listLt_zipWith_add (List.ofFn x) (List.ofFn y) (List.ofFn z) (by simp) (by simp)]
  exact or_congr_right ⟨fun h => add_right_cancel h, fun h => h ▸ rfl⟩

lemma siteLe_add_left {d : ℕ} (z x y : Site d) :
    siteLe (z + x) (z + y) ↔ siteLe x y := by
  rw [add_comm z x, add_comm z y]
  exact siteLe_add_right x y z

/-- Canonical lexicographically sorted list of sites in `Λ`. -/
def sortedSites {d : ℕ} (Λ : Finset (Site d)) : List (Site d) :=
  Λ.sort siteLe

lemma sortedSites_nodup {d : ℕ} (Λ : Finset (Site d)) : (sortedSites Λ).Nodup :=
  Λ.sort_nodup siteLe

@[simp]
lemma mem_sortedSites {d : ℕ} {Λ : Finset (Site d)} {x : Site d} :
    x ∈ sortedSites Λ ↔ x ∈ Λ :=
  Λ.mem_sort siteLe

@[simp]
lemma length_sortedSites {d : ℕ} (Λ : Finset (Site d)) :
    (sortedSites Λ).length = Λ.card :=
  Λ.length_sort siteLe

lemma sortedSites_image_add_right {d : ℕ} (Λ : Finset (Site d)) (z : Site d) :
    sortedSites (Λ.image (· + z)) = (sortedSites Λ).map (· + z) := by
  let emb : Site d ↪ Site d := ⟨(· + z), fun a b h => add_right_cancel h⟩
  have himg : Λ.image (· + z) = Λ.map emb := (Finset.map_eq_image emb Λ).symm
  rw [himg]
  unfold sortedSites
  exact (Finset.map_sort emb Λ siteLe siteLe
    (fun a _ b _ => (siteLe_add_right a b z).symm)).symm

lemma sortedSites_shiftedBox {d : ℕ} (x : Site d) (L : ℕ) :
    sortedSites (shiftedBox x L) = (sortedSites (box L)).map (· + x) := by
  have hEq : shiftedBox x L = (box L).image (· + x) := by
    unfold shiftedBox
    congr 1; funext y; exact add_comm x y
  rw [hEq, sortedSites_image_add_right]

lemma sortedSites_subset_filter {d : ℕ} {Λ₁ Λ₂ : Finset (Site d)} (h : Λ₁ ⊆ Λ₂) :
    sortedSites Λ₁ = (sortedSites Λ₂).filter (fun x => decide (x ∈ Λ₁)) := by
  set l := (sortedSites Λ₂).filter (fun x => decide (x ∈ Λ₁))
  have hnodup : l.Nodup := (sortedSites_nodup Λ₂).filter _
  have hpair : l.Pairwise siteLe := (Λ₂.pairwise_sort siteLe).filter _
  have hfin : l.toFinset = Λ₁ := by
    ext x
    simp only [l, List.mem_toFinset, List.mem_filter, mem_sortedSites, decide_eq_true_eq]
    exact ⟨fun hx => hx.2, fun hx => ⟨h hx, hx⟩⟩
  rw [← hfin]
  exact (List.toFinset_sort siteLe hnodup).mpr hpair

/-! ### Part 2: 1D Measure `u01`, Parametric Continuity, Chebyshev, and `invCDF1D` -/

/-- Uniform probability measure on `[0, 1]`, matching `Defs/Later.lean`. -/
def u01 : Measure ℝ :=
  volume.restrict (Icc (0 : ℝ) 1)

instance instIsProbU01 : IsProbabilityMeasure u01 := by
  refine ⟨?_⟩
  rw [u01, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

/-- Clamp a real number to `[0, 1]`. -/
def clamp01 (t : ℝ) : ℝ := max 0 (min 1 t)

lemma continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)

lemma monotone_clamp01 : Monotone clamp01 :=
  fun _ _ h => max_le_max_left 0 (min_le_min_left 1 h)

lemma clamp01_mem_Icc (t : ℝ) : clamp01 t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma clamp01_eq_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : clamp01 t = t := by
  simp [clamp01, min_eq_right ht.2, max_eq_right ht.1]

lemma integrable_u01_of_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f u01 := by
  obtain ⟨C, hC⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1).exists_bound_of_continuousOn
    hf.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact hC x hx

lemma integral_u01_eq_intervalIntegral (f : ℝ → ℝ) :
    ∫ s, f s ∂u01 = ∫ s in (0 : ℝ)..1, f s := by
  rw [u01, intervalIntegral.integral_of_le zero_le_one,
    Measure.restrict_congr_set Ioc_ae_eq_Icc]

lemma integral_u01_pos {w : ℝ → ℝ} (hw : Continuous w) (hpos : ∀ s, 0 < w s) :
    0 < ∫ s, w s ∂u01 := by
  obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hw.continuousOn
  have hc : 0 < w s₀ := hpos s₀
  calc (0 : ℝ) < w s₀ := hc
    _ = ∫ _, w s₀ ∂u01 := by simp
    _ ≤ ∫ s, w s ∂u01 := by
        refine integral_mono_ae (integrable_const _) (integrable_u01_of_continuous hw) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        exact hs₀ hx

/-- Parametric integral over `u01` is continuous on ANY topological space `Θ`! -/
lemma continuous_integral_u01 {Θ : Type*} [TopologicalSpace Θ]
    {F : Θ × ℝ → ℝ} (hF : Continuous F) :
    Continuous (fun θ : Θ => ∫ s, F (θ, s) ∂u01) := by
  rw [continuous_iff_continuousAt]
  intro θ₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hε3 : 0 < ε / 3 := by linarith
  -- Cover `Icc 0 1` by open neighborhoods `V s` paired with `U s ∈ 𝓝 θ₀`
  have hcov : ∀ s ∈ Icc (0 : ℝ) 1,
      ∃ U V, IsOpen U ∧ θ₀ ∈ U ∧ IsOpen V ∧ s ∈ V ∧
        ∀ θ ∈ U, ∀ s' ∈ V, |F (θ, s') - F (θ₀, s)| < ε / 3 := by
    intro s _
    have hc := hF.continuousAt (x := (θ₀, s))
    have hev : {p : Θ × ℝ | |F p - F (θ₀, s)| < ε / 3} ∈ 𝓝 (θ₀, s) := by
      have hopen : IsOpen {p : Θ × ℝ | |F p - F (θ₀, s)| < ε / 3} :=
        isOpen_lt (continuous_abs.comp (hF.sub continuous_const)) continuous_const
      exact hopen.mem_nhds (by simp [hε3])
    rcases mem_nhds_prod_iff'.mp hev with ⟨U, V, hU_open, hθU, hV_open, hsV, hsub⟩
    exact ⟨U, V, hU_open, hθU, hV_open, hsV, fun θ hθ s' hs' => hsub (mk_mem_prod hθ hs')⟩
  choose U V hU_open hθU hV_open hsV hbd using hcov
  obtain ⟨t, ht_cov⟩ :=
    isCompact_Icc.elim_finite_subcover (fun s : Icc (0 : ℝ) 1 => V s.1 s.2)
      (fun s => hV_open s.1 s.2)
      (fun s hs => mem_iUnion.mpr ⟨⟨s, hs⟩, hsV s hs⟩)
  let U_all : Set Θ := ⋂ s ∈ t, U s.1 s.2
  have hU_nhds : U_all ∈ 𝓝 θ₀ :=
    (biInter_finset_mem t).mpr fun s _ => (hU_open s.1 s.2).mem_nhds (hθU s.1 s.2)
  filter_upwards [hU_nhds] with θ hθ
  have hpt : ∀ s' ∈ Icc (0 : ℝ) 1, |F (θ, s') - F (θ₀, s')| ≤ 2 * (ε / 3) := by
    intro s' hs'
    rcases mem_iUnion₂.mp (ht_cov hs') with ⟨s, hst, hs'V⟩
    have hθUs : θ ∈ U s.1 s.2 := mem_iInter₂.mp hθ s hst
    have h1 : |F (θ, s') - F (θ₀, s.1)| < ε / 3 := hbd s.1 s.2 θ hθUs s' hs'V
    have h2 : |F (θ₀, s') - F (θ₀, s.1)| < ε / 3 := hbd s.1 s.2 θ₀ (hθU s.1 s.2) s' hs'V
    have htri : |F (θ, s') - F (θ₀, s')| ≤
        |F (θ, s') - F (θ₀, s.1)| + |F (θ₀, s') - F (θ₀, s.1)| := by
      have : F (θ, s') - F (θ₀, s') = (F (θ, s') - F (θ₀, s.1)) - (F (θ₀, s') - F (θ₀, s.1)) := by
        ring
      rw [this]
      exact abs_sub _ _
    linarith
  have hint1 : Integrable (fun s => F (θ, s)) u01 :=
    integrable_u01_of_continuous (hF.comp ((continuous_const (y := θ)).prodMk continuous_id))
  have hint2 : Integrable (fun s => F (θ₀, s)) u01 :=
    integrable_u01_of_continuous (hF.comp ((continuous_const (y := θ₀)).prodMk continuous_id))
  rw [Real.dist_eq, ← integral_sub hint1 hint2]
  calc |∫ s, (F (θ, s) - F (θ₀, s)) ∂u01|
      ≤ ∫ s, |F (θ, s) - F (θ₀, s)| ∂u01 := abs_integral_le_integral_abs
    _ ≤ ∫ _, 2 * (ε / 3) ∂u01 := by
        refine integral_mono_ae (hint1.sub hint2).abs (integrable_const _) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        exact hpt s hs
    _ = 2 * (ε / 3) := by simp
    _ < ε := by linarith

/-- 1D Chebyshev covariance inequality for continuous functions against a nonnegative weight. -/
lemma cov_nonneg_of_monotone_1d {w f g : ℝ → ℝ}
    (hw : Continuous w) (hw_nn : ∀ s, 0 ≤ w s)
    (hf : Continuous f) (hg : Continuous g)
    (hf_mono : MonotoneOn f (Icc 0 1)) (hg_mono : MonotoneOn g (Icc 0 1)) :
    (∫ s, w s * f s ∂u01) * (∫ s, w s * g s ∂u01) ≤
      (∫ s, w s ∂u01) * (∫ s, w s * (f s * g s) ∂u01) := by
  let μ2 := u01.prod u01
  let H : ℝ × ℝ → ℝ := fun p => (w p.1 * w p.2) * ((f p.1 - f p.2) * (g p.1 - g p.2))
  have h1_ae : ∀ᵐ s ∂u01, s ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have hIcc_ae : ∀ᵐ p ∂μ2, p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 :=
    (Measure.quasiMeasurePreserving_fst.ae h1_ae).and
      (Measure.quasiMeasurePreserving_snd.ae h1_ae)
  have hH_nn : 0 ≤ᵐ[μ2] H := by
    filter_upwards [hIcc_ae] with p ⟨hp1, hp2⟩
    dsimp only [H]
    have hw12 : 0 ≤ w p.1 * w p.2 := mul_nonneg (hw_nn p.1) (hw_nn p.2)
    rcases le_total p.1 p.2 with hle | hge
    · exact mul_nonneg hw12 (mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (hf_mono hp1 hp2 hle))
        (sub_nonpos.mpr (hg_mono hp1 hp2 hle)))
    · exact mul_nonneg hw12 (mul_nonneg
        (sub_nonneg.mpr (hf_mono hp2 hp1 hge))
        (sub_nonneg.mpr (hg_mono hp2 hp1 hge)))
  have hInt0 : 0 ≤ ∫ p, H p ∂μ2 := integral_nonneg_of_ae hH_nn
  have hint_w := integrable_u01_of_continuous hw
  have hint_wf := integrable_u01_of_continuous (hw.mul hf)
  have hint_wg := integrable_u01_of_continuous (hw.mul hg)
  have hint_wfg := integrable_u01_of_continuous (hw.mul (hf.mul hg))
  let A₁ : ℝ × ℝ → ℝ := fun p => (w p.1 * (f p.1 * g p.1)) * w p.2
  let A₂ : ℝ × ℝ → ℝ := fun p => w p.1 * (w p.2 * (f p.2 * g p.2))
  let B₁ : ℝ × ℝ → ℝ := fun p => (w p.1 * f p.1) * (w p.2 * g p.2)
  let B₂ : ℝ × ℝ → ℝ := fun p => (w p.1 * g p.1) * (w p.2 * f p.2)
  have h1 : Integrable A₁ μ2 := hint_wfg.mul_prod hint_w
  have h2 : Integrable A₂ μ2 := hint_w.mul_prod hint_wfg
  have h3 : Integrable B₁ μ2 := hint_wf.mul_prod hint_wg
  have h4 : Integrable B₂ μ2 := hint_wg.mul_prod hint_wf
  have hExpand : ∀ p, H p = (A₁ + A₂) p - (B₁ + B₂) p := by
    intro p; dsimp only [Pi.sub_apply, Pi.add_apply, H, A₁, A₂, B₁, B₂]; ring
  have hIntEq : ∫ p, H p ∂μ2 =
      2 * ((∫ s, w s ∂u01) * (∫ s, w s * (f s * g s) ∂u01) -
        (∫ s, w s * f s ∂u01) * (∫ s, w s * g s ∂u01)) := by
    simp_rw [hExpand]
    rw [integral_sub (h1.add h2) (h3.add h4)]
    dsimp only [Pi.add_apply]
    rw [integral_add h1 h2, integral_add h3 h4]
    dsimp only [A₁, A₂, B₁, B₂, μ2]
    rw [integral_prod_mul (fun s => w s * (f s * g s)) w,
      integral_prod_mul w (fun s => w s * (f s * g s)),
      integral_prod_mul (fun s => w s * f s) (fun s => w s * g s),
      integral_prod_mul (fun s => w s * g s) (fun s => w s * f s)]
    ring
  linarith

/-- 1D normalized cumulative distribution function on `[0, 1]` for unnormalized density `w`. -/
def cdf1D (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..clamp01 t, w s) / (∫ s in (0 : ℝ)..1, w s)

lemma cdf1D_zero (w : ℝ → ℝ) : cdf1D w 0 = 0 := by
  simp [cdf1D, clamp01]

lemma cdf1D_one {w : ℝ → ℝ} (hw : Continuous w) (hpos : ∀ s, 0 < w s) : cdf1D w 1 = 1 := by
  have hZ : 0 < ∫ s in (0 : ℝ)..1, w s := by
    rw [← integral_u01_eq_intervalIntegral w]
    exact integral_u01_pos hw hpos
  unfold cdf1D
  rw [clamp01_eq_of_mem ⟨zero_le_one, le_rfl⟩]
  exact div_self hZ.ne'

lemma strictMonoOn_cdf1D {w : ℝ → ℝ} (hw : Continuous w) (hpos : ∀ s, 0 < w s) :
    StrictMonoOn (cdf1D w) (Icc 0 1) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hZ : 0 < ∫ s in (0 : ℝ)..1, w s := by
    rw [← integral_u01_eq_intervalIntegral w]
    exact integral_u01_pos hw hpos
  unfold cdf1D
  rw [clamp01_eq_of_mem ht₁, clamp01_eq_of_mem ht₂, div_lt_div_iff_of_pos_right hZ]
  have hint1 : IntervalIntegrable w volume 0 t₁ := hw.intervalIntegrable 0 t₁
  have hint2 : IntervalIntegrable w volume t₁ t₂ := hw.intervalIntegrable t₁ t₂
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hpos_sub : 0 < ∫ s in t₁..t₂, w s :=
    intervalIntegral.integral_pos hlt hw.continuousOn (fun s _ => (hpos s).le)
      ⟨t₁, left_mem_Icc.mpr hlt.le, hpos t₁⟩
  linarith

private lemma intervalIntegral_zero_to_eq_u01 {w : ℝ → ℝ} (_hw : Continuous w)
    {b : ℝ} (hb : 0 ≤ b) :
    ∫ s in (0 : ℝ)..b, w s = b * ∫ u, w (b * u) ∂u01 := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp
  · rw [integral_u01_eq_intervalIntegral]
    have hcomp := intervalIntegral.integral_comp_mul_left (fun s => w s) (a := (0 : ℝ)) (b := 1)
      hb_pos.ne'
    simp only [smul_eq_mul, mul_zero, mul_one] at hcomp
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hb_pos.ne', one_mul]

lemma continuous_cdf1D_param {Θ : Type*} [TopologicalSpace Θ]
    {W : Θ → ℝ → ℝ} (hW : Continuous (Function.uncurry W)) (hpos : ∀ θ s, 0 < W θ s) :
    Continuous (fun p : Θ × ℝ => cdf1D (W p.1) p.2) := by
  have hnum_eq : (fun p : Θ × ℝ => ∫ s in (0 : ℝ)..clamp01 p.2, W p.1 s) =
      fun p : Θ × ℝ => clamp01 p.2 * ∫ u, W p.1 (clamp01 p.2 * u) ∂u01 := by
    funext p
    exact intervalIntegral_zero_to_eq_u01
      (hW.comp ((continuous_const (y := p.1)).prodMk continuous_id))
      (clamp01_mem_Icc p.2).1
  have hden_eq : (fun p : Θ × ℝ => ∫ s in (0 : ℝ)..1, W p.1 s) =
      fun p : Θ × ℝ => ∫ u, W p.1 u ∂u01 := by
    funext p
    exact (integral_u01_eq_intervalIntegral (W p.1)).symm
  have hnum : Continuous (fun p : Θ × ℝ => ∫ s in (0 : ℝ)..clamp01 p.2, W p.1 s) := by
    rw [hnum_eq]
    refine (continuous_clamp01.comp continuous_snd).mul ?_
    refine continuous_integral_u01 (Θ := Θ × ℝ)
      (F := fun q : (Θ × ℝ) × ℝ => W q.1.1 (clamp01 q.1.2 * q.2)) ?_
    exact hW.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_clamp01.comp (continuous_snd.comp continuous_fst)).mul continuous_snd))
  have hden : Continuous (fun p : Θ × ℝ => ∫ s in (0 : ℝ)..1, W p.1 s) := by
    rw [hden_eq]
    exact continuous_integral_u01 (Θ := Θ × ℝ)
      (F := fun q : (Θ × ℝ) × ℝ => W q.1.1 q.2)
      (hW.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  refine hnum.div hden fun p => ?_
  have hwθ : Continuous (W p.1) :=
    hW.comp ((continuous_const (y := p.1)).prodMk continuous_id)
  have hZ : 0 < ∫ s in (0 : ℝ)..1, W p.1 s := by
    rw [← integral_u01_eq_intervalIntegral (W p.1)]
    exact integral_u01_pos hwθ (hpos p.1)
  exact hZ.ne'

lemma continuous_cdf1D {w : ℝ → ℝ} (hw : Continuous w) (hpos : ∀ s, 0 < w s) :
    Continuous (cdf1D w) := by
  have hW : Continuous (Function.uncurry (fun _ : Unit => w)) := hw.comp continuous_snd
  exact (continuous_cdf1D_param hW (fun _ => hpos)).comp
    ((continuous_const (y := ())).prodMk continuous_id)

/-- 1D quantile (generalized inverse CDF) on `[0, 1]`. -/
def invCDF1D (w : ℝ → ℝ) (q : ℝ) : ℝ :=
  sInf { t ∈ Icc (0 : ℝ) 1 | clamp01 q ≤ cdf1D w t }

lemma invCDF1D_nonempty {w : ℝ → ℝ} (hw : Continuous w) (hpos : ∀ s, 0 < w s) (q : ℝ) :
    ({ t ∈ Icc (0 : ℝ) 1 | clamp01 q ≤ cdf1D w t }).Nonempty :=
  ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [cdf1D_one hw hpos]; exact (clamp01_mem_Icc q).2⟩

lemma invCDF1D_bddBelow (w : ℝ → ℝ) (q : ℝ) :
    BddBelow { t ∈ Icc (0 : ℝ) 1 | clamp01 q ≤ cdf1D w t } :=
  ⟨0, fun _ ht => ht.1.1⟩

lemma invCDF1D_mem_set {w : ℝ → ℝ} (hw : Continuous w) (hpos : ∀ s, 0 < w s) (q : ℝ) :
    invCDF1D w q ∈ { t ∈ Icc (0 : ℝ) 1 | clamp01 q ≤ cdf1D w t } := by
  have hclosed : IsClosed { t ∈ Icc (0 : ℝ) 1 | clamp01 q ≤ cdf1D w t } :=
    isClosed_Icc.inter (isClosed_le continuous_const (continuous_cdf1D hw hpos))
  exact hclosed.csInf_mem (invCDF1D_nonempty hw hpos q) (invCDF1D_bddBelow w q)

lemma invCDF1D_mem_Icc {w : ℝ → ℝ} (hw : Continuous w) (hpos : ∀ s, 0 < w s) (q : ℝ) :
    invCDF1D w q ∈ Icc (0 : ℝ) 1 :=
  (invCDF1D_mem_set hw hpos q).1

lemma invCDF1D_le_iff {w : ℝ → ℝ} (hw : Continuous w) (hpos : ∀ s, 0 < w s)
    (q : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    invCDF1D w q ≤ t ↔ clamp01 q ≤ cdf1D w t := by
  constructor
  · intro hle
    have hmem := invCDF1D_mem_set hw hpos q
    exact hmem.2.trans ((strictMonoOn_cdf1D hw hpos).monotoneOn hmem.1 ht hle)
  · intro hcdf
    exact csInf_le (invCDF1D_bddBelow w q) ⟨ht, hcdf⟩

lemma cdf1D_invCDF1D {w : ℝ → ℝ} (hw : Continuous w) (hpos : ∀ s, 0 < w s) (q : ℝ) :
    cdf1D w (invCDF1D w q) = clamp01 q := by
  have hmem := invCDF1D_mem_set hw hpos q
  refine le_antisymm ?_ hmem.2
  by_contra hnot_le
  have hlt : clamp01 q < cdf1D w (invCDF1D w q) := lt_of_not_ge hnot_le
  have h0 : 0 < invCDF1D w q := by
    by_contra hnot_pos
    have heq0 : invCDF1D w q = 0 := le_antisymm (le_of_not_gt hnot_pos) hmem.1.1
    rw [heq0, cdf1D_zero] at hlt
    linarith [(clamp01_mem_Icc q).1]
  have hcont := (continuous_cdf1D hw hpos).continuousAt (x := invCDF1D w q)
  have hev : ∀ᶠ t in 𝓝 (invCDF1D w q), clamp01 q < cdf1D w t :=
    hcont.eventually (Ioi_mem_nhds hlt)
  rcases Metric.eventually_nhds_iff.mp hev with ⟨ε, hε, hball⟩
  set t' : ℝ := max 0 (invCDF1D w q - ε / 2)
  have ht'_lt : t' < invCDF1D w q := max_lt h0 (by linarith)
  have ht'_Icc : t' ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, ht'_lt.le.trans hmem.1.2⟩
  have hdist : dist t' (invCDF1D w q) < ε := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht'_lt), neg_sub]
    have : invCDF1D w q - ε / 2 ≤ t' := le_max_right _ _
    linarith
  have hq_le : clamp01 q ≤ cdf1D w t' := (hball hdist).le
  have hle' : invCDF1D w q ≤ t' := (invCDF1D_le_iff hw hpos q ht'_Icc).mpr hq_le
  linarith

lemma invCDF1D_mono_cdf {w₁ w₂ : ℝ → ℝ}
    (hw₁ : Continuous w₁) (hp₁ : ∀ s, 0 < w₁ s)
    (hw₂ : Continuous w₂) (hp₂ : ∀ s, 0 < w₂ s)
    (hcdf : ∀ t ∈ Icc (0 : ℝ) 1, cdf1D w₁ t ≤ cdf1D w₂ t) (q : ℝ) :
    invCDF1D w₂ q ≤ invCDF1D w₁ q := by
  have ht₁ := invCDF1D_mem_Icc hw₁ hp₁ q
  rw [invCDF1D_le_iff hw₂ hp₂ q ht₁, ← cdf1D_invCDF1D hw₁ hp₁ q]
  exact hcdf _ ht₁

/-- Joint continuity of `(θ, q) ↦ invCDF1D (W θ) q` on any topological space `Θ`! -/
lemma continuous_invCDF1D_param {Θ : Type*} [TopologicalSpace Θ]
    {W : Θ → ℝ → ℝ} (hW : Continuous (Function.uncurry W)) (hpos : ∀ θ s, 0 < W θ s) :
    Continuous (fun p : Θ × ℝ => invCDF1D (W p.1) p.2) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  let f : Θ × ℝ → ℝ := fun p => invCDF1D (W p.1) p.2
  have hw_of : ∀ θ : Θ, Continuous (W θ) := fun θ =>
    hW.comp ((continuous_const (y := θ)).prodMk continuous_id)
  have hf_mem : ∀ p, f p ∈ Icc (0 : ℝ) 1 := fun p =>
    invCDF1D_mem_Icc (hw_of p.1) (hpos p.1) p.2
  by_contra hnot
  rw [ContinuousAt, Filter.tendsto_iff_forall_eventually_mem] at hnot
  have hex : ∃ U ∈ 𝓝 (f p₀), ∃ᶠ p in 𝓝 p₀, f p ∉ U := by
    by_contra hall
    apply hnot
    intro U hU
    by_contra hnev
    exact hall ⟨U, hU, Filter.not_eventually.mp hnev⟩
  rcases hex with ⟨U, hU_nhds, hfreq⟩
  rcases mem_nhds_iff.mp hU_nhds with ⟨V, hVU, hV_open, hfp₀V⟩
  let K : Set ℝ := Icc (0 : ℝ) 1 \ V
  have hK_compact : IsCompact K := isCompact_Icc.diff hV_open
  let F : Filter ℝ := Filter.map f (𝓝 p₀) ⊓ 𝓟 K
  have hF_ne : F.NeBot := by
    rw [Filter.inf_principal_neBot_iff]
    intro S hS
    rcases (hfreq.and_eventually hS).exists with ⟨p, hpU, hpS⟩
    exact ⟨f p, hpS, hf_mem p, fun hpV => hpU (hVU hpV)⟩
  have hF_le : F ≤ 𝓟 K := inf_le_right
  obtain ⟨t_star, htK, hcluster⟩ := hK_compact hF_le
  let G : (Θ × ℝ) × ℝ → ℝ := fun x => cdf1D (W x.1.1) x.2 - clamp01 x.1.2
  have hG_cont : Continuous G :=
    ((continuous_cdf1D_param hW hpos).comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).sub
      (continuous_clamp01.comp (continuous_snd.comp continuous_fst))
  have hG_zero : ∀ p : Θ × ℝ, G (p, f p) = 0 := by
    intro p
    dsimp only [G, f]
    rw [cdf1D_invCDF1D (hw_of p.1) (hpos p.1) p.2, sub_self]
  have hG_eq0 : G (p₀, t_star) = 0 := by
    by_contra hne0
    have hopen : IsOpen {x : (Θ × ℝ) × ℝ | G x ≠ 0} :=
      isOpen_ne_fun hG_cont continuous_const
    rcases mem_nhds_prod_iff.mp (hopen.mem_nhds hne0) with ⟨A, hA, B, hB, hAB⟩
    have hneB : (Filter.map f (𝓝 p₀) ⊓ 𝓝 t_star).NeBot := by
      have h1 : 𝓝 t_star ⊓ F ≤ Filter.map f (𝓝 p₀) ⊓ 𝓝 t_star :=
        le_inf (inf_le_right.trans inf_le_left) inf_le_left
      exact hcluster.neBot.mono h1
    have hfreq_B : ∃ᶠ p in 𝓝 p₀, f p ∈ B := by
      rw [Filter.Frequently]
      intro hnotB
      have hBc : Bᶜ ∈ Filter.map f (𝓝 p₀) := hnotB
      have hempty : ∅ ∈ Filter.map f (𝓝 p₀) ⊓ 𝓝 t_star := by
        rw [← compl_inter_self B]
        exact Filter.inter_mem_inf hBc hB
      exact hneB.1 (Filter.empty_mem_iff_bot.mp hempty)
    rcases (hfreq_B.and_eventually hA).exists with ⟨p, hfpB, hpA⟩
    exact hAB (mk_mem_prod hpA hfpB) (hG_zero p)
  have hcdf_eq : cdf1D (W p₀.1) t_star = cdf1D (W p₀.1) (f p₀) := by
    have h1 : cdf1D (W p₀.1) t_star = clamp01 p₀.2 := sub_eq_zero.mp hG_eq0
    rw [h1, cdf1D_invCDF1D (hw_of p₀.1) (hpos p₀.1) p₀.2]
  have ht_eq : t_star = f p₀ :=
    (strictMonoOn_cdf1D (hw_of p₀.1) (hpos p₀.1)).injOn htK.1 (hf_mem p₀) hcdf_eq
  exact htK.2 (ht_eq ▸ hfp₀V)

lemma continuous_invCDF1D {w : ℝ → ℝ} (hw : Continuous w) (hpos : ∀ s, 0 < w s) :
    Continuous (invCDF1D w) := by
  have hW : Continuous (Function.uncurry (fun _ : Unit => w)) := hw.comp continuous_snd
  exact (continuous_invCDF1D_param hW (fun _ => hpos)).comp
    ((continuous_const (y := ())).prodMk continuous_id)

/-- Pushforward of `u01` under `invCDF1D w` has density `w / ∫ w` wrt `u01`. -/
lemma map_invCDF1D_eq_withDensity {w : ℝ → ℝ} (hw : Continuous w) (hpos : ∀ s, 0 < w s) :
    u01.map (invCDF1D w) =
      u01.withDensity (fun s => ENNReal.ofReal (w s / ∫ u, w u ∂u01)) := by
  have hinv_cont := continuous_invCDF1D hw hpos
  have hZ : 0 < ∫ u, w u ∂u01 := integral_u01_pos hw hpos
  let μ₁ := u01.map (invCDF1D w)
  let μ₂ := u01.withDensity (fun s => ENNReal.ofReal (w s / ∫ u, w u ∂u01))
  have hμ₁_prob : IsProbabilityMeasure μ₁ :=
    ⟨by rw [Measure.map_apply hinv_cont.measurable MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hμ₂_univ : μ₂ univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hint : Integrable (fun s => w s / ∫ u, w u ∂u01) u01 :=
      (integrable_u01_of_continuous hw).div_const _
    have hnn : 0 ≤ᵐ[u01] fun s => w s / ∫ u, w u ∂u01 :=
      ae_of_all _ fun s => div_nonneg (hpos s).le hZ.le
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_div, div_self hZ.ne',
      ENNReal.ofReal_one]
  have hμ₂_prob : IsProbabilityMeasure μ₂ := ⟨hμ₂_univ⟩
  apply Measure.ext_of_Iic
  intro a
  by_cases ha0 : a < 0
  · have h1 : invCDF1D w ⁻¹' Iic a = ∅ := by
      ext q; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
      linarith [(invCDF1D_mem_Icc hw hpos q).1]
    rw [Measure.map_apply hinv_cont.measurable measurableSet_Iic, h1, measure_empty]
    rw [withDensity_apply _ measurableSet_Iic, u01, Measure.restrict_restrict measurableSet_Iic]
    have h2 : Iic a ∩ Icc (0 : ℝ) 1 = ∅ := by
      ext s; simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, _⟩; linarith
    rw [h2, Measure.restrict_empty, lintegral_zero_measure]
  · have ha0' : 0 ≤ a := le_of_not_gt ha0
    by_cases ha1 : 1 ≤ a
    · have h1 : invCDF1D w ⁻¹' Iic a = univ := by
        ext q; simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
        exact (invCDF1D_mem_Icc hw hpos q).2.trans ha1
      have h2 : μ₂ (Iic a) = μ₂ univ := by
        rw [withDensity_apply _ measurableSet_Iic, withDensity_apply _ MeasurableSet.univ,
          u01, Measure.restrict_restrict measurableSet_Iic, Measure.restrict_univ]
        have hinter : Iic a ∩ Icc (0 : ℝ) 1 = Icc 0 1 :=
          inter_eq_right.mpr fun s hs => hs.2.trans ha1
        rw [hinter]
      rw [Measure.map_apply hinv_cont.measurable measurableSet_Iic, h1, measure_univ, h2, hμ₂_univ]
    · have ha1' : a < 1 := lt_of_not_ge ha1
      have haIcc : a ∈ Icc (0 : ℝ) 1 := ⟨ha0', ha1'.le⟩
      have hcdf_Icc : cdf1D w a ∈ Icc (0 : ℝ) 1 := by
        refine ⟨?_, ?_⟩
        · rw [← cdf1D_zero w]
          exact (strictMonoOn_cdf1D hw hpos).monotoneOn ⟨le_rfl, zero_le_one⟩ haIcc ha0'
        · rw [← cdf1D_one hw hpos]
          exact (strictMonoOn_cdf1D hw hpos).monotoneOn haIcc ⟨zero_le_one, le_rfl⟩ ha1'.le
      rw [Measure.map_apply hinv_cont.measurable measurableSet_Iic, u01,
        Measure.restrict_apply (hinv_cont.measurable measurableSet_Iic)]
      have hpre : invCDF1D w ⁻¹' Iic a ∩ Icc 0 1 = Icc 0 (cdf1D w a) := by
        ext q
        simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Icc]
        rw [invCDF1D_le_iff hw hpos q haIcc]
        constructor
        · rintro ⟨hle, hq0, hq1⟩
          rw [clamp01_eq_of_mem ⟨hq0, hq1⟩] at hle
          exact ⟨hq0, hle⟩
        · rintro ⟨hq0, hle⟩
          have hq1 : q ≤ 1 := hle.trans hcdf_Icc.2
          rw [clamp01_eq_of_mem ⟨hq0, hq1⟩]
          exact ⟨hle, hq0, hq1⟩
      rw [hpre, Real.volume_Icc, sub_zero]
      rw [withDensity_apply _ measurableSet_Iic,
        Measure.restrict_restrict measurableSet_Iic]
      have hinter : Iic a ∩ Icc (0 : ℝ) 1 = Icc 0 a := by
        ext s; simp only [mem_inter_iff, mem_Iic, mem_Icc]
        exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.trans ha1'.le⟩⟩
      rw [hinter]
      have hint : Integrable (fun s => w s / ∫ u, w u ∂u01) (volume.restrict (Icc 0 a)) := by
        obtain ⟨C, hC⟩ := isCompact_Icc (a := (0 : ℝ)) (b := a).exists_bound_of_continuousOn
          (hw.div_const _).continuousOn
        have hfin : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) a)) :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
        refine Integrable.of_bound (hw.div_const _).aestronglyMeasurable C ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        exact hC s hs
      have hnn : 0 ≤ᵐ[volume.restrict (Icc 0 a)] fun s => w s / ∫ u, w u ∂u01 :=
        ae_of_all _ fun s => div_nonneg (hpos s).le hZ.le
      change ENNReal.ofReal (cdf1D w a) =
        ∫⁻ s in Icc 0 a, ENNReal.ofReal (w s / ∫ u, w u ∂u01) ∂volume
      rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
      congr 1
      rw [integral_div, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
        ← intervalIntegral.integral_of_le ha0', cdf1D, clamp01_eq_of_mem haIcc,
        ← integral_u01_eq_intervalIntegral w]

lemma integral_invCDF1D {w g : ℝ → ℝ}
    (hw : Continuous w) (hpos : ∀ s, 0 < w s) (hg : Continuous g) :
    ∫ q, g (invCDF1D w q) ∂u01 =
      (∫ s, w s * g s ∂u01) / (∫ s, w s ∂u01) := by
  have hinv_cont := continuous_invCDF1D hw hpos
  have hZ : 0 < ∫ u, w u ∂u01 := integral_u01_pos hw hpos
  have hmap := map_invCDF1D_eq_withDensity hw hpos
  have hg_int : Integrable g (u01.map (invCDF1D w)) := by
    rw [hmap]
    obtain ⟨Cg, hCg⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1).exists_bound_of_continuousOn
      hg.continuousOn
    have hfin : IsFiniteMeasure (u01.withDensity
        (fun s => ENNReal.ofReal (w s / ∫ u, w u ∂u01))) := by
      rw [← hmap]
      exact Measure.isFiniteMeasure_map _ _
    refine Integrable.of_bound hg.aestronglyMeasurable Cg ?_
    have hae : ∀ᵐ s ∂u01, s ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
    have hae' : ∀ᵐ s ∂(u01.withDensity
        (fun s => ENNReal.ofReal (w s / ∫ u, w u ∂u01))), s ∈ Icc (0 : ℝ) 1 :=
      (withDensity_absolutelyContinuous _ _).ae_le hae
    filter_upwards [hae'] with s hs
    exact hCg s hs
  rw [← integral_map hinv_cont.measurable.aemeasurable hg_int.aestronglyMeasurable, hmap,
    integral_withDensity_eq_integral_toReal_smul]
  · have hrew : ∀ s : ℝ,
        (ENNReal.ofReal (w s / ∫ u, w u ∂u01)).toReal • g s =
          (w s * g s) / ∫ u, w u ∂u01 := by
      intro s
      rw [ENNReal.toReal_ofReal (div_nonneg (hpos s).le hZ.le), smul_eq_mul, div_mul_eq_mul_div]
    simp_rw [hrew]
    rw [integral_div]
  · exact (hw.div_const _).measurable.ennreal_ofReal
  · exact ae_of_all _ fun _ => ENNReal.ofReal_lt_top

/-! ### Part 3: Multivariate `intList`, Continuous FKG/Holley, and `cubeSeqSample` -/

/-- Product uniform measure on `Site d → ℝ`. -/
def iidQuantiles (d : ℕ) : Measure (Site d → ℝ) :=
  Measure.infinitePi (fun _ : Site d => u01)

instance instIsProbIidQuantiles (d : ℕ) : IsProbabilityMeasure (iidQuantiles d) := by
  unfold iidQuantiles
  infer_instance

/-- Shift of a real field on `Site d`. -/
def shiftField {d : ℕ} (z : Site d) (u : Site d → ℝ) : Site d → ℝ :=
  fun x => u (x + z)

lemma continuous_shiftField {d : ℕ} (z : Site d) : Continuous (shiftField (d := d) z) :=
  continuous_pi fun x => continuous_apply (x + z)

lemma shiftField_update {d : ℕ} (z : Site d) (u : Site d → ℝ) (x : Site d) (s : ℝ) :
    shiftField z (Function.update u (x + z) s) = Function.update (shiftField z u) x s := by
  funext y
  unfold shiftField
  by_cases hy : y = x
  · subst hy; simp
  · have hyz : y + z ≠ x + z := fun h => hy (add_right_cancel h)
    simp [hy, hyz]

lemma continuous_update_pair {α : Type*} [DecidableEq α] {X : Type*} [TopologicalSpace X]
    (x : α) : Continuous (fun p : (α → X) × X => Function.update p.1 x p.2) := by
  refine continuous_pi fun y => ?_
  by_cases hy : y = x
  · subst hy; simp only [Function.update_self]; exact continuous_snd
  · simp only [Function.update_of_ne hy]; exact (continuous_apply y).comp continuous_fst

/-- Iterated integration over a list of sites against `u01`. -/
def intList {d : ℕ} : List (Site d) → ((Site d → ℝ) → ℝ) → (Site d → ℝ) → ℝ
  | [], F, u => F u
  | x :: xs, F, u => ∫ s, intList xs F (Function.update u x s) ∂u01

lemma continuous_intList_param {d : ℕ} {Θ : Type*} [TopologicalSpace Θ]
    (xs : List (Site d)) {F : Θ → (Site d → ℝ) → ℝ}
    (hF : Continuous (Function.uncurry F)) :
    Continuous (fun p : Θ × (Site d → ℝ) => intList xs (F p.1) p.2) := by
  induction xs with
  | nil => exact hF
  | cons x xs ih =>
      dsimp only [intList]
      refine continuous_integral_u01 (Θ := Θ × (Site d → ℝ))
        (F := fun q : (Θ × (Site d → ℝ)) × ℝ => intList xs (F q.1.1) (Function.update q.1.2 x q.2)) ?_
      have hsub : Continuous (fun q : (Θ × (Site d → ℝ)) × ℝ =>
          (q.1.1, Function.update q.1.2 x q.2)) :=
        (continuous_fst.comp continuous_fst).prodMk
          ((continuous_update_pair x).comp
            ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
      exact ih.comp hsub

lemma continuous_intList {d : ℕ} (xs : List (Site d)) {F : (Site d → ℝ) → ℝ}
    (hF : Continuous F) : Continuous (intList xs F) := by
  have hFp : Continuous (Function.uncurry (fun _ : Unit => F)) := hF.comp continuous_snd
  exact (continuous_intList_param xs hFp).comp
    ((continuous_const (y := ())).prodMk continuous_id)

lemma intList_pos {d : ℕ} (xs : List (Site d)) {W : (Site d → ℝ) → ℝ}
    (hW : Continuous W) (hpos : ∀ u, 0 < W u) (u : Site d → ℝ) :
    0 < intList xs W u := by
  induction xs generalizing u with
  | nil => exact hpos u
  | cons x xs ih =>
      dsimp only [intList]
      have hcont : Continuous (fun s : ℝ => intList xs W (Function.update u x s)) :=
        (continuous_intList xs hW).comp
          ((continuous_update_pair x).comp ((continuous_const (y := u)).prodMk continuous_id))
      exact integral_u01_pos hcont (fun s => ih (Function.update u x s))

lemma intList_mono {d : ℕ} (xs : List (Site d)) {F₁ F₂ : (Site d → ℝ) → ℝ}
    (hF₁ : Continuous F₁) (hF₂ : Continuous F₂) (u : Site d → ℝ)
    (hle : ∀ v : Site d → ℝ, (∀ y ∉ xs, v y = u y) →
      (∀ y ∈ xs, v y ∈ Icc (0 : ℝ) 1) → F₁ v ≤ F₂ v) :
    intList xs F₁ u ≤ intList xs F₂ u := by
  induction xs generalizing u with
  | nil =>
      exact hle u (fun y _ => rfl) (fun _ h => nomatch h)
  | cons x xs ih =>
      dsimp only [intList]
      have hc₁ : Continuous (fun s : ℝ => intList xs F₁ (Function.update u x s)) :=
        (continuous_intList xs hF₁).comp
          ((continuous_update_pair x).comp ((continuous_const (y := u)).prodMk continuous_id))
      have hc₂ : Continuous (fun s : ℝ => intList xs F₂ (Function.update u x s)) :=
        (continuous_intList xs hF₂).comp
          ((continuous_update_pair x).comp ((continuous_const (y := u)).prodMk continuous_id))
      refine integral_mono_ae (integrable_u01_of_continuous hc₁)
        (integrable_u01_of_continuous hc₂) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      refine ih (Function.update u x s) fun v hv_out hv_in => hle v (fun y hy => ?_) (fun y hy => ?_)
      · have hyx : y ≠ x := fun h => hy (List.mem_cons.mpr (Or.inl h))
        have hyxs : y ∉ xs := fun h => hy (List.mem_cons.mpr (Or.inr h))
        rw [hv_out y hyxs, Function.update_of_ne hyx]
      · by_cases hyxs : y ∈ xs
        · exact hv_in y hyxs
        · rcases List.mem_cons.mp hy with rfl | hmem
          · rw [hv_out y hyxs, Function.update_self]; exact hs
          · exact absurd hmem hyxs

lemma intList_congr {d : ℕ} (xs : List (Site d)) {F₁ F₂ : (Site d → ℝ) → ℝ}
    (_hF₁ : Continuous F₁) (_hF₂ : Continuous F₂) (u₁ u₂ : Site d → ℝ)
    (heq : ∀ v₁ v₂ : Site d → ℝ,
      (∀ y ∉ xs, v₁ y = u₁ y) → (∀ y ∉ xs, v₂ y = u₂ y) →
      (∀ y ∈ xs, v₁ y = v₂ y) → (∀ y ∈ xs, v₁ y ∈ Icc (0 : ℝ) 1) → F₁ v₁ = F₂ v₂) :
    intList xs F₁ u₁ = intList xs F₂ u₂ := by
  induction xs generalizing u₁ u₂ with
  | nil =>
      exact heq u₁ u₂ (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ h => nomatch h) (fun _ h => nomatch h)
  | cons x xs ih =>
      dsimp only [intList]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      refine ih (Function.update u₁ x s) (Function.update u₂ x s)
        fun v₁ v₂ hv₁ hv₂ hsame hin => heq v₁ v₂ (fun y hy => ?_) (fun y hy => ?_)
          (fun y hy => ?_) (fun y hy => ?_)
      · have hyx : y ≠ x := fun h => hy (List.mem_cons.mpr (Or.inl h))
        have hyxs : y ∉ xs := fun h => hy (List.mem_cons.mpr (Or.inr h))
        rw [hv₁ y hyxs, Function.update_of_ne hyx]
      · have hyx : y ≠ x := fun h => hy (List.mem_cons.mpr (Or.inl h))
        have hyxs : y ∉ xs := fun h => hy (List.mem_cons.mpr (Or.inr h))
        rw [hv₂ y hyxs, Function.update_of_ne hyx]
      · by_cases hyxs : y ∈ xs
        · exact hsame y hyxs
        · rcases List.mem_cons.mp hy with rfl | hmem
          · rw [hv₁ y hyxs, hv₂ y hyxs, Function.update_self, Function.update_self]
          · exact absurd hmem hyxs
      · by_cases hyxs : y ∈ xs
        · exact hin y hyxs
        · rcases List.mem_cons.mp hy with rfl | hmem
          · rw [hv₁ y hyxs, Function.update_self]; exact hs
          · exact absurd hmem hyxs

lemma intList_const_mul {d : ℕ} (xs : List (Site d)) (c : ℝ)
    (F : (Site d → ℝ) → ℝ) (u : Site d → ℝ) :
    intList xs (fun v => c * F v) u = c * intList xs F u := by
  induction xs generalizing u with
  | nil => rfl
  | cons x xs ih =>
      dsimp only [intList]
      simp_rw [ih]
      exact integral_const_mul c _

lemma intList_mul_indep {d : ℕ} (xs : List (Site d))
    {W g : (Site d → ℝ) → ℝ} (u : Site d → ℝ)
    (hg : ∀ v : Site d → ℝ, (∀ y ∉ xs, v y = u y) → g v = g u) :
    intList xs (fun v => W v * g v) u = intList xs W u * g u := by
  induction xs generalizing u with
  | nil => rfl
  | cons x xs ih =>
      dsimp only [intList]
      have hstep : ∀ s : ℝ,
          intList xs (fun v => W v * g v) (Function.update u x s) =
            intList xs W (Function.update u x s) * g u := by
        intro s
        have hg_s : g (Function.update u x s) = g u :=
          hg (Function.update u x s) fun y hy =>
            Function.update_of_ne (fun h => hy (List.mem_cons.mpr (Or.inl h))) _ _
        rw [ih (Function.update u x s) (fun v hv => ?_), hg_s]
        rw [hg_s]
        exact hg v fun y hy => by
          have hyx : y ≠ x := fun h => hy (List.mem_cons.mpr (Or.inl h))
          have hyxs : y ∉ xs := fun h => hy (List.mem_cons.mpr (Or.inr h))
          rw [hv y hyxs, Function.update_of_ne hyx]
      simp_rw [hstep]
      exact integral_mul_const (g u) _

lemma intList_append {d : ℕ} (xs ys : List (Site d))
    (F : (Site d → ℝ) → ℝ) (u : Site d → ℝ) :
    intList (xs ++ ys) F u = intList xs (intList ys F) u := by
  induction xs generalizing u with
  | nil => rfl
  | cons x xs ih =>
      dsimp only [List.cons_append, intList]
      simp_rw [ih]

lemma intList_swap {d : ℕ} (x y : Site d) (xs : List (Site d))
    {F : (Site d → ℝ) → ℝ} (hF : Continuous F) (u : Site d → ℝ) :
    intList (x :: y :: xs) F u = intList (y :: x :: xs) F u := by
  by_cases hxy : x = y
  · subst hxy; rfl
  · dsimp only [intList]
    let G := intList xs F
    have hG : Continuous G := continuous_intList xs hF
    let H2 : ℝ → ℝ → ℝ := fun s t => G (Function.update (Function.update u x s) y t)
    have hH_cont : Continuous (Function.uncurry H2) := by
      have h1 : Continuous (fun p : ℝ × ℝ => (Function.update u x p.1, p.2)) :=
        ((continuous_update_pair x).comp ((continuous_const (y := u)).prodMk continuous_fst)).prodMk
          continuous_snd
      exact hG.comp ((continuous_update_pair y).comp h1)
    have hH_int : Integrable (Function.uncurry H2) (u01.prod u01) := by
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1).prod
        (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn hH_cont.continuousOn
      refine Integrable.of_bound hH_cont.aestronglyMeasurable C ?_
      have h1 : ∀ᵐ s ∂u01, s ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
      filter_upwards [(Measure.quasiMeasurePreserving_fst.ae h1).and
        (Measure.quasiMeasurePreserving_snd.ae h1)] with p hp
      exact hC p hp
    have hswap := integral_integral_swap hH_int
    have hcomm : ∀ s t : ℝ,
        Function.update (Function.update u x s) y t =
          Function.update (Function.update u y t) x s :=
      fun s t => Function.update_comm hxy s t u
    simpa only [G, H2, hcomm] using hswap

lemma intList_perm {d : ℕ} {xs ys : List (Site d)} (hp : xs.Perm ys)
    {F : (Site d → ℝ) → ℝ} (hF : Continuous F) (u : Site d → ℝ) :
    intList xs F u = intList ys F u := by
  induction hp generalizing u with
  | nil => rfl
  | cons x _ ih =>
      dsimp only [intList]
      simp_rw [ih]
  | swap x y zs => exact intList_swap y x zs hF u
  | trans _ _ ih₁ ih₂ => exact (ih₁ u).trans (ih₂ u)

lemma intList_shift {d : ℕ} (xs : List (Site d)) (z : Site d)
    (F₁ F₂ : (Site d → ℝ) → ℝ) (hshift : ∀ v, F₂ v = F₁ (shiftField z v))
    (u : Site d → ℝ) :
    intList (xs.map (· + z)) F₂ u = intList xs F₁ (shiftField z u) := by
  induction xs generalizing u with
  | nil => exact hshift u
  | cons x xs ih =>
      simp only [List.map_cons, intList]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      dsimp only
      rw [ih (Function.update u (x + z) s), shiftField_update]

/-! #### Multivariate Continuous FKG & Holley on `intList` -/

/-- `u` takes values in `[0, 1]` on `Λ`. -/
def InUnitBoxOn {d : ℕ} (Λ : Finset (Site d)) (u : Site d → ℝ) : Prop :=
  ∀ x ∈ Λ, u x ∈ Icc (0 : ℝ) 1

/-- Coordinatewise monotonicity on `Λ` around exterior `u₀`. -/
def MonotoneOnSites {d : ℕ} (Λ : Finset (Site d)) (u₀ : Site d → ℝ)
    (f : (Site d → ℝ) → ℝ) : Prop :=
  ∀ u v : Site d → ℝ, (∀ z ∉ Λ, u z = u₀ z) → (∀ z ∉ Λ, v z = u₀ z) →
    InUnitBoxOn Λ u → InUnitBoxOn Λ v → (∀ x ∈ Λ, u x ≤ v x) → f u ≤ f v

/-- Pairwise 2-site log-supermodularity on `Λ` around exterior `u₀`. -/
def LogSupermodOn {d : ℕ} (Λ : Finset (Site d)) (W : (Site d → ℝ) → ℝ) (u₀ : Site d → ℝ) : Prop :=
  ∀ u : Site d → ℝ, (∀ z ∉ Λ, u z = u₀ z) → InUnitBoxOn Λ u →
    ∀ x ∈ Λ, ∀ y ∈ Λ, x ≠ y →
      ∀ s₁ s₂ t₁ t₂ : ℝ, s₁ ∈ Icc (0 : ℝ) 1 → s₂ ∈ Icc (0 : ℝ) 1 →
        t₁ ∈ Icc (0 : ℝ) 1 → t₂ ∈ Icc (0 : ℝ) 1 → s₁ ≤ s₂ → t₁ ≤ t₂ →
        W (Function.update (Function.update u x s₁) y t₂) *
          W (Function.update (Function.update u x s₂) y t₁) ≤
        W (Function.update (Function.update u x s₁) y t₁) *
          W (Function.update (Function.update u x s₂) y t₂)

/-- Single-site likelihood-ratio dominance `W₁ / W₂` decreasing on `Λ` around exterior `u₀`. -/
def RatioAntiOn {d : ℕ} (Λ : Finset (Site d)) (u₀ : Site d → ℝ)
    (W₁ W₂ : (Site d → ℝ) → ℝ) : Prop :=
  ∀ u : Site d → ℝ, (∀ z ∉ Λ, u z = u₀ z) → InUnitBoxOn Λ u →
    ∀ x ∈ Λ, ∀ s₁ s₂ : ℝ, s₁ ∈ Icc (0 : ℝ) 1 → s₂ ∈ Icc (0 : ℝ) 1 → s₁ ≤ s₂ →
      W₁ (Function.update u x s₂) * W₂ (Function.update u x s₁) ≤
        W₁ (Function.update u x s₁) * W₂ (Function.update u x s₂)

private lemma ratioAntiOn_imp_monotone_ratio {d : ℕ} (xs : List (Site d)) (u₀ : Site d → ℝ)
    {W₁ W₂ : (Site d → ℝ) → ℝ} (hp₁ : ∀ u, 0 < W₁ u) (hp₂ : ∀ u, 0 < W₂ u)
    (hratio : RatioAntiOn xs.toFinset u₀ W₁ W₂) :
    MonotoneOnSites xs.toFinset u₀ (fun u => -(W₁ u / W₂ u)) ∧
    MonotoneOnSites xs.toFinset u₀ (fun u => W₂ u / W₁ u) := by
  have hmul_all : ∀ u v : Site d → ℝ,
      (∀ z ∉ xs.toFinset, u z = u₀ z) → (∀ z ∉ xs.toFinset, v z = u₀ z) →
      InUnitBoxOn xs.toFinset u → InUnitBoxOn xs.toFinset v →
      (∀ z ∈ xs.toFinset, u z ≤ v z) → W₁ v * W₂ u ≤ W₁ u * W₂ v := by
    intro u v hu₀ hv₀ hu_box hv_box huv
    have htele : ∀ (ys : List (Site d)),
        (∀ z ∈ ys, z ∈ xs.toFinset) →
        ∀ w : Site d → ℝ, (∀ z ∉ xs.toFinset, w z = u₀ z) →
          InUnitBoxOn xs.toFinset w → (∀ z ∈ ys, w z ≤ v z) →
          let w' := ys.foldr (fun y acc => Function.update acc y (v y)) w
          W₁ w' * W₂ w ≤ W₁ w * W₂ w' := by
      intro ys
      induction ys with
      | nil => intro _ w _ _ _; simp
      | cons y ys ih =>
          intro hys_sub w hw₀ hw_box hw_le
          let w₁ := ys.foldr (fun z acc => Function.update acc z (v z)) w
          have hy_mem : y ∈ xs.toFinset := hys_sub y List.mem_cons_self
          have hys_sub' : ∀ z ∈ ys, z ∈ xs.toFinset :=
            fun z hz => hys_sub z (List.mem_cons_of_mem y hz)
          have hw₁_out : ∀ z ∉ xs.toFinset, w₁ z = u₀ z := by
            have haux : ∀ (as : List (Site d)), (∀ b ∈ as, b ∈ xs.toFinset) →
                ∀ z ∉ xs.toFinset,
                  as.foldr (fun z acc => Function.update acc z (v z)) w z = u₀ z := by
              intro as
              induction as with
              | nil => intro _; exact hw₀
              | cons a as iha =>
                  intro has z hz
                  have hza : z ≠ a := fun h => hz (h ▸ has a List.mem_cons_self)
                  simp only [List.foldr_cons, Function.update_of_ne hza]
                  exact iha (fun b hb => has b (List.mem_cons_of_mem a hb)) z hz
            exact haux ys hys_sub'
          have hw₁_box : InUnitBoxOn xs.toFinset w₁ := by
            have haux : ∀ (as : List (Site d)),
                InUnitBoxOn xs.toFinset (as.foldr (fun z acc => Function.update acc z (v z)) w) := by
              intro as
              induction as with
              | nil => exact hw_box
              | cons a as iha =>
                  intro z hz
                  simp only [List.foldr_cons]
                  by_cases hza : z = a
                  · subst hza; rw [Function.update_self]; exact hv_box z hz
                  · rw [Function.update_of_ne hza]; exact iha z hz
            exact haux ys
          have h1 : W₁ w₁ * W₂ w ≤ W₁ w * W₂ w₁ :=
            ih hys_sub' w hw₀ hw_box (fun z hz => hw_le z (List.mem_cons_of_mem y hz))
          have hw₁_le_vy : w₁ y ≤ v y := by
            have hval : ∀ (as : List (Site d)),
                as.foldr (fun z acc => Function.update acc z (v z)) w y = v y ∨
                as.foldr (fun z acc => Function.update acc z (v z)) w y = w y := by
              intro as
              induction as with
              | nil => exact Or.inr rfl
              | cons a as iha =>
                  simp only [List.foldr_cons]
                  by_cases hya : y = a
                  · subst hya; rw [Function.update_self]; exact Or.inl rfl
                  · rw [Function.update_of_ne hya]; exact iha
            rcases hval ys with hEq | hEq
            · change w₁ y = v y at hEq; rw [hEq]
            · change w₁ y = w y at hEq; rw [hEq]; exact hw_le y List.mem_cons_self
          have h2 : W₁ (Function.update w₁ y (v y)) * W₂ w₁ ≤
              W₁ w₁ * W₂ (Function.update w₁ y (v y)) := by
            have := hratio w₁ hw₁_out hw₁_box y hy_mem (w₁ y) (v y)
              (hw₁_box y hy_mem) (hv_box y hy_mem) hw₁_le_vy
            simpa only [Function.update_eq_self] using this
          dsimp only [List.foldr_cons]
          set w₂ := Function.update w₁ y (v y)
          have hpos₁ : 0 < W₁ w₁ := hp₁ w₁
          have hpos₂ : 0 < W₂ w₁ := hp₂ w₁
          have hm1 : (W₁ w₂ * W₂ w) * (W₁ w₁ * W₂ w₁) =
              (W₁ w₂ * W₂ w₁) * (W₁ w₁ * W₂ w) := by ring
          have hm2 : (W₁ w₂ * W₂ w₁) * (W₁ w₁ * W₂ w) ≤
              (W₁ w₁ * W₂ w₂) * (W₁ w * W₂ w₁) :=
            mul_le_mul h2 h1 (mul_nonneg (hp₁ w₁).le (hp₂ w).le)
              (mul_nonneg (hp₁ w₁).le (hp₂ w₂).le)
          have hm3 : (W₁ w₁ * W₂ w₂) * (W₁ w * W₂ w₁) =
              (W₁ w * W₂ w₂) * (W₁ w₁ * W₂ w₁) := by ring
          exact le_of_mul_le_mul_right (by linarith) (mul_pos hpos₁ hpos₂)
    have hfold_eq : xs.foldr (fun y acc => Function.update acc y (v y)) u = v := by
      funext z
      by_cases hz : z ∈ xs.toFinset
      · have hmem : z ∈ xs := List.mem_toFinset.mp hz
        clear hu₀ hv₀ hu_box hv_box huv htele hratio hz
        induction xs with
        | nil => nomatch hmem
        | cons a as iha =>
            simp only [List.foldr_cons]
            by_cases hza : z = a
            · subst hza; simp
            · rw [Function.update_of_ne hza]
              rcases List.mem_cons.mp hmem with hEq | hmem'
              · exact absurd hEq hza
              · exact iha hmem'
      · have hnot : z ∉ xs := fun h => hz (List.mem_toFinset.mpr h)
        have hconst : xs.foldr (fun y acc => Function.update acc y (v y)) u z = u z := by
          clear hu₀ hv₀ hu_box hv_box huv htele hratio hz
          induction xs with
          | nil => rfl
          | cons a as iha =>
              have hza : z ≠ a := fun h => hnot (List.mem_cons.mpr (Or.inl h))
              have hnas : z ∉ as := fun h => hnot (List.mem_cons.mpr (Or.inr h))
              simp only [List.foldr_cons, Function.update_of_ne hza]
              exact iha hnas
        rw [hconst, hu₀ z hz, hv₀ z hz]
    have hres := htele xs (fun z hz => List.mem_toFinset.mpr hz) u hu₀ hu_box
      (fun z hz => huv z (List.mem_toFinset.mpr hz))
    dsimp only at hres
    rwa [hfold_eq] at hres
  refine ⟨fun u v hu₀ hv₀ hu_box hv_box huv => ?_, fun u v hu₀ hv₀ hu_box hv_box huv => ?_⟩
  · refine neg_le_neg ?_
    rw [div_le_div_iff₀ (hp₂ v) (hp₂ u)]
    exact hmul_all u v hu₀ hv₀ hu_box hv_box huv
  · rw [div_le_div_iff₀ (hp₁ u) (hp₁ v)]
    linarith [hmul_all u v hu₀ hv₀ hu_box hv_box huv]

/-- **Multivariate Continuous FKG Inequality on `intList`**:
Every continuous strictly positive log-supermodular weight `W` on a duplicate-free site list `xs`
is positively associated for continuous coordinatewise monotone observables. -/
theorem fkg_intList {d : ℕ} (xs : List (Site d)) (hnodup : xs.Nodup)
    {W : (Site d → ℝ) → ℝ} (hW : Continuous W) (hpos : ∀ u, 0 < W u)
    (u₀ : Site d → ℝ) (hlsm : LogSupermodOn xs.toFinset W u₀)
    {f g : (Site d → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf_mono : MonotoneOnSites xs.toFinset u₀ f) (hg_mono : MonotoneOnSites xs.toFinset u₀ g) :
    intList xs (fun u => W u * f u) u₀ * intList xs (fun u => W u * g u) u₀ ≤
      intList xs W u₀ * intList xs (fun u => W u * (f u * g u)) u₀ := by
  induction xs generalizing u₀ f g with
  | nil =>
      dsimp only [intList]
      linarith [le_refl (W u₀ * f u₀ * (W u₀ * g u₀))]
  | cons x xs ih =>
      rcases List.nodup_cons.mp hnodup with ⟨hx_not_mem, hnodup_xs⟩
      have hx_not_fin : x ∉ xs.toFinset := fun h => hx_not_mem (List.mem_toFinset.mp h)
      have hlift_out : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → ∀ {u : Site d → ℝ},
          (∀ z ∉ xs.toFinset, u z = Function.update u₀ x s z) →
          InUnitBoxOn xs.toFinset u →
          (∀ z ∉ (x :: xs).toFinset, u z = u₀ z) ∧ InUnitBoxOn (x :: xs).toFinset u := by
        intro s hs u hu_out hu_box
        refine ⟨fun z hz => ?_, fun z hz => ?_⟩
        · have hzx : z ≠ x := fun h => hz (List.mem_toFinset.mpr (List.mem_cons.mpr (Or.inl h)))
          have hzxs : z ∉ xs.toFinset := fun h =>
            hz (List.mem_toFinset.mpr (List.mem_cons.mpr (Or.inr (List.mem_toFinset.mp h))))
          rw [hu_out z hzxs, Function.update_of_ne hzx]
        · by_cases hzx : z = x
          · subst z; rw [hu_out x hx_not_fin, Function.update_self]; exact hs
          · rcases List.mem_cons.mp (List.mem_toFinset.mp hz) with hEq | hz'
            · exact absurd hEq hzx
            · exact hu_box z (List.mem_toFinset.mpr hz')
      have hlsm_s : ∀ s ∈ Icc (0 : ℝ) 1,
          LogSupermodOn xs.toFinset W (Function.update u₀ x s) := by
        intro s hs u hu_out hu_box a ha b hb hab s₁ s₂ t₁ t₂ hs₁ hs₂ ht₁ ht₂ hs₁₂ ht₁₂
        rcases hlift_out hs hu_out hu_box with ⟨hu_out', hu_box'⟩
        exact hlsm u hu_out' hu_box'
          a (List.mem_toFinset.mpr (List.mem_cons_of_mem x (List.mem_toFinset.mp ha)))
          b (List.mem_toFinset.mpr (List.mem_cons_of_mem x (List.mem_toFinset.mp hb)))
          hab s₁ s₂ t₁ t₂ hs₁ hs₂ ht₁ ht₂ hs₁₂ ht₁₂
      have hmono_sub : ∀ {h : (Site d → ℝ) → ℝ},
          MonotoneOnSites (x :: xs).toFinset u₀ h →
          ∀ s ∈ Icc (0 : ℝ) 1, MonotoneOnSites xs.toFinset (Function.update u₀ x s) h := by
        intro h hh s hs u v hu_out hv_out hu_box hv_box huv
        rcases hlift_out hs hu_out hu_box with ⟨hu_out', hu_box'⟩
        rcases hlift_out hs hv_out hv_box with ⟨hv_out', hv_box'⟩
        refine hh u v hu_out' hv_out' hu_box' hv_box' fun z hz => ?_
        by_cases hzx : z = x
        · subst z; rw [hu_out x hx_not_fin, hv_out x hx_not_fin]
        · rcases List.mem_cons.mp (List.mem_toFinset.mp hz) with hEq | hz'
          · exact absurd hEq hzx
          · exact huv z (List.mem_toFinset.mpr hz')
      -- Conditional expectations given coordinate `x = s`
      let w1 : ℝ → ℝ := fun s => intList xs W (Function.update u₀ x s)
      let f1 : ℝ → ℝ := fun s =>
        intList xs (fun u => W u * f u) (Function.update u₀ x s) / w1 s
      let g1 : ℝ → ℝ := fun s =>
        intList xs (fun u => W u * g u) (Function.update u₀ x s) / w1 s
      have hup_cont : Continuous (fun s : ℝ => Function.update u₀ x s) :=
        (continuous_update_pair x).comp ((continuous_const (y := u₀)).prodMk continuous_id)
      have hw1_cont : Continuous w1 := (continuous_intList xs hW).comp hup_cont
      have hw1_pos : ∀ s, 0 < w1 s := fun s => intList_pos xs hW hpos (Function.update u₀ x s)
      have hf1_cont : Continuous f1 :=
        ((continuous_intList xs (hW.mul hf)).comp hup_cont).div hw1_cont
          (fun s => (hw1_pos s).ne')
      have hg1_cont : Continuous g1 :=
        ((continuous_intList xs (hW.mul hg)).comp hup_cont).div hw1_cont
          (fun s => (hw1_pos s).ne')
      -- The conditional mean of a continuous increasing observable increases with s.
      have hcond_mono : ∀ {h : (Site d → ℝ) → ℝ}, Continuous h →
          MonotoneOnSites (x :: xs).toFinset u₀ h →
          MonotoneOn (fun s => intList xs (fun u => W u * h u) (Function.update u₀ x s) / w1 s)
            (Icc 0 1) := by
        intro h hh_cont hh_mono s₁ hs₁ s₂ hs₂ hs₁₂
        let u₁ := Function.update u₀ x s₁
        let u₂ := Function.update u₀ x s₂
        -- Step A: raise `h` at `x` from `s₁` to `s₂` while keeping measure at `s₁`
        let h_s₂ : (Site d → ℝ) → ℝ := fun u => h (Function.update u x s₂)
        have hh_s₂_cont : Continuous h_s₂ :=
          hh_cont.comp ((continuous_update_pair x).comp
            (continuous_id.prodMk (continuous_const (y := s₂))))
        have hstepA : intList xs (fun u => W u * h u) u₁ ≤
            intList xs (fun u => W u * h_s₂ u) u₁ := by
          refine intList_mono xs (hW.mul hh_cont) (hW.mul hh_s₂_cont) u₁ fun v hv_out hv_box => ?_
          refine mul_le_mul_of_nonneg_left ?_ (hpos v).le
          have hv_out_fin : ∀ z ∉ xs.toFinset, v z = u₁ z :=
            fun z hz => hv_out z (fun hm => hz (List.mem_toFinset.mpr hm))
          have hv_box_fin : InUnitBoxOn xs.toFinset v :=
            fun z hz => hv_box z (List.mem_toFinset.mp hz)
          rcases hlift_out hs₁ hv_out_fin hv_box_fin with ⟨hv_out', hv_box'⟩
          have hv2_out' : ∀ z ∉ (x :: xs).toFinset, Function.update v x s₂ z = u₀ z := by
            intro z hz
            have hzx : z ≠ x := fun h => hz (List.mem_toFinset.mpr (List.mem_cons.mpr (Or.inl h)))
            rw [Function.update_of_ne hzx, hv_out' z hz]
          have hv2_box' : InUnitBoxOn (x :: xs).toFinset (Function.update v x s₂) := by
            intro z hz
            by_cases hzx : z = x
            · subst z; rw [Function.update_self]; exact hs₂
            · rw [Function.update_of_ne hzx]; exact hv_box' z hz
          refine hh_mono v (Function.update v x s₂) hv_out' hv2_out' hv_box' hv2_box' fun z hz => ?_
          by_cases hzx : z = x
          · subst z
            rw [hv_out_fin x hx_not_fin]
            dsimp only [u₁]
            rw [Function.update_self, Function.update_self]
            exact hs₁₂
          · rw [Function.update_of_ne hzx]
        -- Step B: raise measure at `x` from `s₁` to `s₂` using IH on `xs` at `u₁`!
        let W_s₂ : (Site d → ℝ) → ℝ := fun u => W (Function.update u x s₂)
        have hW_s₂_cont : Continuous W_s₂ :=
          hW.comp ((continuous_update_pair x).comp
            (continuous_id.prodMk (continuous_const (y := s₂))))
        have hratio_x : RatioAntiOn xs.toFinset u₁ W W_s₂ := by
          intro v hv_out hv_box y hy t₁ t₂ ht₁ ht₂ ht₁₂
          rcases hlift_out hs₁ hv_out hv_box with ⟨hv_out', hv_box'⟩
          have hyx : y ≠ x := fun h => hx_not_fin (h ▸ hy)
          have hl := hlsm v hv_out' hv_box' y
            (List.mem_toFinset.mpr (List.mem_cons_of_mem x (List.mem_toFinset.mp hy)))
            x (List.mem_toFinset.mpr List.mem_cons_self)
            hyx t₁ t₂ s₁ s₂ ht₁ ht₂ hs₁ hs₂ ht₁₂ hs₁₂
          have hvx : v x = s₁ := by
            rw [hv_out x hx_not_fin]; dsimp only [u₁]; exact Function.update_self x s₁ u₀
          have heq1 : Function.update (Function.update v y t₁) x s₁ = Function.update v y t₁ := by
            funext z
            by_cases hzx : z = x
            · subst z; rw [Function.update_self, Function.update_of_ne hyx.symm, hvx]
            · rw [Function.update_of_ne hzx]
          have heq2 : Function.update (Function.update v y t₂) x s₁ = Function.update v y t₂ := by
            funext z
            by_cases hzx : z = x
            · subst z; rw [Function.update_self, Function.update_of_ne hyx.symm, hvx]
            · rw [Function.update_of_ne hzx]
          rw [heq1, heq2] at hl
          dsimp only [W_s₂]
          linarith
        have hmono_ratio : MonotoneOnSites xs.toFinset u₁ (fun u => W_s₂ u / W u) :=
          (ratioAntiOn_imp_monotone_ratio xs u₁ hpos (fun u => hpos _) hratio_x).2
        have hh_s₂_mono : MonotoneOnSites xs.toFinset u₁ h_s₂ := by
          intro v₁ v₂ hv₁_out hv₂_out hv₁_box hv₂_box hv₁₂
          have h1 : ∀ z ∉ xs.toFinset, Function.update v₁ x s₂ z = u₂ z := by
            intro z hz
            by_cases hzx : z = x
            · subst z; simp [u₂]
            · rw [Function.update_of_ne hzx, hv₁_out z hz]
              simp [u₁, u₂, hzx]
          have h2 : ∀ z ∉ xs.toFinset, Function.update v₂ x s₂ z = u₂ z := by
            intro z hz
            by_cases hzx : z = x
            · subst z; simp [u₂]
            · rw [Function.update_of_ne hzx, hv₂_out z hz]
              simp [u₁, u₂, hzx]
          have hb1 : InUnitBoxOn xs.toFinset (Function.update v₁ x s₂) := fun z hz => by
            have hzx : z ≠ x := fun h : z = x => hx_not_fin (h ▸ hz)
            rw [Function.update_of_ne hzx]; exact hv₁_box z hz
          have hb2 : InUnitBoxOn xs.toFinset (Function.update v₂ x s₂) := fun z hz => by
            have hzx : z ≠ x := fun h : z = x => hx_not_fin (h ▸ hz)
            rw [Function.update_of_ne hzx]; exact hv₂_box z hz
          exact hmono_sub hh_mono s₂ hs₂ _ _ h1 h2 hb1 hb2 fun z hz => by
            have hzx : z ≠ x := fun h : z = x => hx_not_fin (h ▸ hz)
            rw [Function.update_of_ne hzx, Function.update_of_ne hzx]
            exact hv₁₂ z hz
        have hdiv_cont : Continuous (fun u => W_s₂ u / W u) :=
          hW_s₂_cont.div hW fun u => (hpos u).ne'
        have hih_ratio := ih hnodup_xs u₁ (hlsm_s s₁ hs₁) hh_s₂_cont
          hdiv_cont hh_s₂_mono hmono_ratio
        have hcancel1 : intList xs (fun u => W u * (W_s₂ u / W u)) u₁ = w1 s₂ := by
          refine intList_congr xs (hW.mul hdiv_cont) hW u₁ u₂
            fun v₁ v₂ hv₁ hv₂ hsame _ => ?_
          dsimp only [Pi.mul_apply]
          rw [mul_div_cancel₀ _ (hpos v₁).ne']
          dsimp only [W_s₂]
          congr 1; funext z
          by_cases hzx : z = x
          · subst z; rw [Function.update_self, hv₂ x hx_not_mem]; simp [u₂]
          · rw [Function.update_of_ne hzx]
            by_cases hz : z ∈ xs
            · exact hsame z hz
            · rw [hv₁ z hz, hv₂ z hz]; simp [u₁, u₂, hzx]
        have hcancel2 : intList xs (fun u => W u * (h_s₂ u * (W_s₂ u / W u))) u₁ =
            intList xs (fun u => W u * h u) u₂ := by
          refine intList_congr xs (hW.mul (hh_s₂_cont.mul hdiv_cont))
            (hW.mul hh_cont) u₁ u₂ fun v₁ v₂ hv₁ hv₂ hsame _ => ?_
          dsimp only [Pi.mul_apply]
          have hmul : W v₁ * (h_s₂ v₁ * (W_s₂ v₁ / W v₁)) = W_s₂ v₁ * h_s₂ v₁ := by
            have := (hpos v₁).ne'; field_simp
          rw [hmul]
          have heq_v : Function.update v₁ x s₂ = v₂ := by
            funext z
            by_cases hzx : z = x
            · subst z; rw [Function.update_self, hv₂ x hx_not_mem]; simp [u₂]
            · rw [Function.update_of_ne hzx]
              by_cases hz : z ∈ xs
              · exact hsame z hz
              · rw [hv₁ z hz, hv₂ z hz]; simp [u₁, u₂, hzx]
          dsimp only [W_s₂, h_s₂]
          rw [heq_v]
        rw [hcancel1, hcancel2] at hih_ratio
        dsimp only
        rw [div_le_div_iff₀ (hw1_pos s₁) (hw1_pos s₂)]
        have hA2 : intList xs (fun u => W u * h u) u₁ * w1 s₂ ≤
            intList xs (fun u => W u * h_s₂ u) u₁ * w1 s₂ :=
          mul_le_mul_of_nonneg_right hstepA (hw1_pos s₂).le
        dsimp only [w1] at hA2 hih_ratio ⊢
        linarith
      -- Combine 1D Chebyshev on `(w1, f1, g1)` with slice IH on `xs`!
      have h1d := cov_nonneg_of_monotone_1d hw1_cont (fun s => (hw1_pos s).le)
        hf1_cont hg1_cont (hcond_mono hf hf_mono) (hcond_mono hg hg_mono)
      have hwf1 : ∀ s : ℝ, w1 s * f1 s =
          intList xs (fun u => W u * f u) (Function.update u₀ x s) :=
        fun s => mul_div_cancel₀ _ (hw1_pos s).ne'
      have hwg1 : ∀ s : ℝ, w1 s * g1 s =
          intList xs (fun u => W u * g u) (Function.update u₀ x s) :=
        fun s => mul_div_cancel₀ _ (hw1_pos s).ne'
      simp_rw [hwf1, hwg1] at h1d
      dsimp only [intList]
      refine h1d.trans (mul_le_mul_of_nonneg_left ?_
        (integral_u01_pos hw1_cont hw1_pos).le)
      have hcL : Continuous (fun s => w1 s * (f1 s * g1 s)) := hw1_cont.mul (hf1_cont.mul hg1_cont)
      have hcR : Continuous (fun s =>
          intList xs (fun u => W u * (f u * g u)) (Function.update u₀ x s)) :=
        (continuous_intList xs (hW.mul (hf.mul hg))).comp hup_cont
      refine integral_mono_ae (integrable_u01_of_continuous hcL)
        (integrable_u01_of_continuous hcR) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hslice := ih hnodup_xs (Function.update u₀ x s) (hlsm_s s hs) hf hg
        (hmono_sub hf_mono s hs) (hmono_sub hg_mono s hs)
      have hwpos := hw1_pos s
      have hident : (w1 s * (f1 s * g1 s)) * w1 s =
          intList xs (fun u => W u * f u) (Function.update u₀ x s) *
            intList xs (fun u => W u * g u) (Function.update u₀ x s) := by
        dsimp only [f1, g1]
        have hne := hwpos.ne'
        field_simp
      have hslice' : (w1 s * (f1 s * g1 s)) * w1 s ≤
          intList xs (fun u => W u * (f u * g u)) (Function.update u₀ x s) * w1 s := by
        dsimp only [w1] at hident ⊢
        linarith
      exact le_of_mul_le_mul_right hslice' hwpos

/-- **Continuous Holley Likelihood-Ratio Comparison on `intList`**:
If `W₁ / W₂` is coordinatewise decreasing on `xs` and EITHER `W₁` or `W₂` is log-supermodular on
`xs`, then expectations of continuous monotone observables under `W₁` are `≤` those under `W₂`. -/
theorem holley_intList {d : ℕ} (xs : List (Site d)) (hnodup : xs.Nodup)
    {W₁ W₂ : (Site d → ℝ) → ℝ} (hW₁ : Continuous W₁) (hW₂ : Continuous W₂)
    (hp₁ : ∀ u, 0 < W₁ u) (hp₂ : ∀ u, 0 < W₂ u)
    (u₀ : Site d → ℝ)
    (hratio : RatioAntiOn xs.toFinset u₀ W₁ W₂)
    (hlsm : LogSupermodOn xs.toFinset W₁ u₀ ∨ LogSupermodOn xs.toFinset W₂ u₀)
    {f : (Site d → ℝ) → ℝ} (hf : Continuous f) (hf_mono : MonotoneOnSites xs.toFinset u₀ f) :
    intList xs (fun u => W₁ u * f u) u₀ / intList xs W₁ u₀ ≤
      intList xs (fun u => W₂ u * f u) u₀ / intList xs W₂ u₀ := by
  have hZ₁ : 0 < intList xs W₁ u₀ := intList_pos xs hW₁ hp₁ u₀
  have hZ₂ : 0 < intList xs W₂ u₀ := intList_pos xs hW₂ hp₂ u₀
  rw [div_le_div_iff₀ hZ₁ hZ₂]
  rcases ratioAntiOn_imp_monotone_ratio xs u₀ hp₁ hp₂ hratio with ⟨hneg_mono, hpos_mono⟩
  rcases hlsm with hlsm₁ | hlsm₂
  · -- Use FKG on `W₁` with `f` and `g = W₂ / W₁`
    have hdiv_c : Continuous (fun u => W₂ u / W₁ u) := hW₂.div hW₁ fun u => (hp₁ u).ne'
    have hfkg := fkg_intList xs hnodup hW₁ hp₁ u₀ hlsm₁ hf hdiv_c hf_mono hpos_mono
    have hc1 : intList xs (fun u => W₁ u * (W₂ u / W₁ u)) u₀ = intList xs W₂ u₀ :=
      intList_congr xs (hW₁.mul hdiv_c) hW₂ u₀ u₀
        fun v₁ v₂ hv₁ hv₂ hsame _ => by
          dsimp only [Pi.mul_apply]
          rw [mul_div_cancel₀ _ (hp₁ v₁).ne']
          congr 1; funext z
          by_cases hz : z ∈ xs
          · exact hsame z hz
          · rw [hv₁ z hz, hv₂ z hz]
    have hc2 : intList xs (fun u => W₁ u * (f u * (W₂ u / W₁ u))) u₀ =
        intList xs (fun u => W₂ u * f u) u₀ :=
      intList_congr xs (hW₁.mul (hf.mul hdiv_c))
        (hW₂.mul hf) u₀ u₀ fun v₁ v₂ hv₁ hv₂ hsame _ => by
          dsimp only [Pi.mul_apply]
          have h1 : W₁ v₁ * (f v₁ * (W₂ v₁ / W₁ v₁)) = W₂ v₁ * f v₁ := by
            have := (hp₁ v₁).ne'; field_simp
          rw [h1]
          have hv_eq : v₁ = v₂ := by
            funext z
            by_cases hz : z ∈ xs
            · exact hsame z hz
            · rw [hv₁ z hz, hv₂ z hz]
          rw [hv_eq]
    rw [hc1, hc2] at hfkg
    linarith
  · -- Use FKG on `W₂` with `f` and `g = -(W₁ / W₂)`
    have hndiv_c : Continuous (fun u => -(W₁ u / W₂ u)) :=
      (hW₁.div hW₂ fun u => (hp₂ u).ne').neg
    have hfkg := fkg_intList xs hnodup hW₂ hp₂ u₀ hlsm₂ hf hndiv_c hf_mono hneg_mono
    have hc1 : intList xs (fun u => W₂ u * -(W₁ u / W₂ u)) u₀ = -(intList xs W₁ u₀) := by
      have hm1 : -(intList xs W₁ u₀) = intList xs (fun v => (-1 : ℝ) * W₁ v) u₀ := by
        rw [intList_const_mul]; ring
      rw [hm1]
      refine intList_congr xs (hW₂.mul hndiv_c)
        (continuous_const.mul hW₁) u₀ u₀ fun v₁ v₂ hv₁ hv₂ hsame _ => ?_
      dsimp only [Pi.mul_apply]
      have h1 : W₂ v₁ * -(W₁ v₁ / W₂ v₁) = (-1 : ℝ) * W₁ v₁ := by
        have := (hp₂ v₁).ne'; field_simp
      rw [h1]
      have hv_eq : v₁ = v₂ := by
        funext z
        by_cases hz : z ∈ xs
        · exact hsame z hz
        · rw [hv₁ z hz, hv₂ z hz]
      rw [hv_eq]
    have hc2 : intList xs (fun u => W₂ u * (f u * -(W₁ u / W₂ u))) u₀ =
        -(intList xs (fun u => W₁ u * f u) u₀) := by
      have hm1 : -(intList xs (fun u => W₁ u * f u) u₀) =
          intList xs (fun v => (-1 : ℝ) * (W₁ v * f v)) u₀ := by
        rw [intList_const_mul]; ring
      rw [hm1]
      refine intList_congr xs (hW₂.mul (hf.mul hndiv_c))
        (continuous_const.mul (hW₁.mul hf)) u₀ u₀ fun v₁ v₂ hv₁ hv₂ hsame _ => ?_
      dsimp only [Pi.mul_apply]
      have h1 : W₂ v₁ * (f v₁ * -(W₁ v₁ / W₂ v₁)) = (-1 : ℝ) * (W₁ v₁ * f v₁) := by
        have := (hp₂ v₁).ne'; field_simp
      rw [h1]
      have hv_eq : v₁ = v₂ := by
        funext z
        by_cases hz : z ∈ xs
        · exact hsame z hz
        · rw [hv₁ z hz, hv₂ z hz]
      rw [hv_eq]
    rw [hc1, hc2] at hfkg
    linarith

/-! #### 1D Monotone Test Expectation to CDF Inequality -/

/-- If `∫ w₁ g / ∫ w₁ ≤ ∫ w₂ g / ∫ w₂` for every continuous monotone `g : ℝ → ℝ`,
then `cdf1D w₂ t ≤ cdf1D w₁ t` for every `t ∈ [0, 1]`. -/
lemma cdf1D_le_of_monotone_expect {w₁ w₂ : ℝ → ℝ}
    (hw₁ : Continuous w₁) (hp₁ : ∀ s, 0 < w₁ s)
    (hw₂ : Continuous w₂) (hp₂ : ∀ s, 0 < w₂ s)
    (hexp : ∀ g : ℝ → ℝ, Continuous g → Monotone g →
      (∫ s, w₁ s * g s ∂u01) / (∫ s, w₁ s ∂u01) ≤
        (∫ s, w₂ s * g s ∂u01) / (∫ s, w₂ s ∂u01)) :
    ∀ t ∈ Icc (0 : ℝ) 1, cdf1D w₂ t ≤ cdf1D w₁ t := by
  intro t ht
  let gseq : ℕ → ℝ → ℝ := fun k s => clamp01 (((k + 1 : ℕ) : ℝ) * (s - t))
  have hg_cont : ∀ k, Continuous (gseq k) := fun k =>
    continuous_clamp01.comp (continuous_const.mul (continuous_id.sub continuous_const))
  have hg_mono : ∀ k, Monotone (gseq k) := fun k a b hab =>
    monotone_clamp01 (mul_le_mul_of_nonneg_left (sub_le_sub_right hab t) (by positivity))
  have hg_lim : ∀ s : ℝ,
      Tendsto (fun k => gseq k s) atTop (𝓝 ((Ioi t).indicator (fun _ => (1 : ℝ)) s)) := by
    intro s
    by_cases hst : t < s
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hst)]
      have hpos : 0 < s - t := sub_pos.mpr hst
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (s - t))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with k hk
      have hge1 : 1 ≤ ((k + 1 : ℕ) : ℝ) * (s - t) := by
        have h1 : 1 / (s - t) ≤ (k : ℝ) := le_trans hN.le (Nat.cast_le.mpr hk)
        have h2 : 1 ≤ (k : ℝ) * (s - t) := (div_le_iff₀ hpos).mp h1
        push_cast; linarith
      dsimp only [gseq, clamp01]
      rw [min_eq_left hge1, max_eq_right zero_le_one]
    · rw [Set.indicator_of_notMem (show s ∉ Ioi t from hst)]
      have hnp : s - t ≤ 0 := sub_nonpos.mpr (le_of_not_gt hst)
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun k => ?_)
      have hle0 : ((k + 1 : ℕ) : ℝ) * (s - t) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hnp
      dsimp only [gseq, clamp01]
      rw [min_eq_right (hle0.trans zero_le_one), max_eq_left hle0]
  have hconv : ∀ {w : ℝ → ℝ}, Continuous w → (∀ s, 0 < w s) →
      Tendsto (fun k => (∫ s, w s * gseq k s ∂u01) / (∫ s, w s ∂u01))
        atTop (𝓝 (1 - cdf1D w t)) := by
    intro w hw hp
    obtain ⟨Cw, hCw⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1).exists_bound_of_continuousOn
      hw.continuousOn
    have hdom : Tendsto (fun k => ∫ s, w s * gseq k s ∂u01) atTop
        (𝓝 (∫ s, w s * (Ioi t).indicator (fun _ => (1 : ℝ)) s ∂u01)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => Cw)
        (fun k => (hw.mul (hg_cont k)).aestronglyMeasurable)
        (integrable_const Cw)
        (fun k => ?_)
        (ae_of_all _ fun s => tendsto_const_nhds.mul (hg_lim s))
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hg01 := clamp01_mem_Icc (((k + 1 : ℕ) : ℝ) * (s - t))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hg01.1]
      have hw_le : |w s| ≤ Cw := by simpa [Real.norm_eq_abs] using hCw s hs
      have hCw_nn : 0 ≤ Cw := (abs_nonneg _).trans hw_le
      calc |w s| * gseq k s ≤ Cw * 1 :=
            mul_le_mul hw_le hg01.2 hg01.1 hCw_nn
        _ = Cw := mul_one Cw
    have htail : (∫ s, w s * (Ioi t).indicator (fun _ => (1 : ℝ)) s ∂u01) / (∫ s, w s ∂u01) =
        1 - cdf1D w t := by
      have hrew : (fun s => w s * (Ioi t).indicator (fun _ => (1 : ℝ)) s) =
          (Ioi t).indicator w := by
        funext s; by_cases hs : s ∈ Ioi t <;> simp [indicator, hs]
      rw [hrew, integral_indicator measurableSet_Ioi]
      -- `∫ s in Ioi t, w s ∂u01 = ∫ s in t..1, w s = ∫ 0..1 - ∫ 0..t`
      have hrest : u01.restrict (Ioi t) = volume.restrict (Ioc t 1) := by
        rw [u01, Measure.restrict_restrict measurableSet_Ioi]
        congr 1; ext s; simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
        exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, ht.1.trans h1.le, h2⟩⟩
      rw [hrest, ← intervalIntegral.integral_of_le ht.2]
      have hZ : 0 < ∫ s, w s ∂u01 := integral_u01_pos hw hp
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hw.intervalIntegrable (μ := volume) 0 t) (hw.intervalIntegrable (μ := volume) t 1)
      rw [integral_u01_eq_intervalIntegral w] at hZ ⊢
      unfold cdf1D
      rw [clamp01_eq_of_mem ht]
      have hsub : ∫ s in t..1, w s = (∫ s in (0 : ℝ)..1, w s) - (∫ s in (0 : ℝ)..t, w s) := by
        linarith
      rw [hsub, sub_div, div_self hZ.ne']
    rw [← htail]
    exact hdom.div_const _
  have hle_lim : 1 - cdf1D w₁ t ≤ 1 - cdf1D w₂ t :=
    le_of_tendsto_of_tendsto (hconv hw₁ hp₁) (hconv hw₂ hp₂)
      (Eventually.of_forall fun k => hexp (gseq k) (hg_cont k) (hg_mono k))
  linarith

/-! #### Sequential Quantile Sampler `seqList` and `cubeSeqSample` -/

/-- Sequential quantile sampler along a site list `xs`. -/
def seqList {d : ℕ} :
    List (Site d) → ((Site d → ℝ) → ℝ) → (Site d → ℝ) → (Site d → ℝ) → (Site d → ℝ)
  | [], _, _, curr => curr
  | x :: xs, W, q, curr =>
      let Wnext := intList xs W
      let val := invCDF1D (fun s => Wnext (Function.update curr x s)) (q x)
      seqList xs W q (Function.update curr x val)

/-- Sequential quantile sampler on a finite cube `Λ` ordered by `sortedSites Λ`. -/
def cubeSeqSample {d : ℕ} (Λ : Finset (Site d)) (W : (Site d → ℝ) → ℝ) (q : Site d → ℝ) :
    Site d → ℝ :=
  seqList (sortedSites Λ) W q (fun _ => 0)

lemma continuous_seqList_param {d : ℕ} {Θ : Type*} [TopologicalSpace Θ]
    (xs : List (Site d)) {W : Θ → (Site d → ℝ) → ℝ}
    (hW : Continuous (Function.uncurry W)) (hpos : ∀ θ u, 0 < W θ u) :
    Continuous (fun p : Θ × (Site d → ℝ) × (Site d → ℝ) =>
      seqList xs (W p.1) p.2.1 p.2.2) := by
  induction xs with
  | nil => exact continuous_snd.comp continuous_snd
  | cons x xs ih =>
      dsimp only [seqList]
      let Wnext : (Θ × (Site d → ℝ)) → ℝ → ℝ :=
        fun tc s => intList xs (W tc.1) (Function.update tc.2 x s)
      have hWnext_cont : Continuous (Function.uncurry Wnext) := by
        have h1 : Continuous (fun p : (Θ × (Site d → ℝ)) × ℝ =>
            (p.1.1, Function.update p.1.2 x p.2)) :=
          (continuous_fst.comp continuous_fst).prodMk
            ((continuous_update_pair x).comp
              ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
        exact (continuous_intList_param xs hW).comp h1
      have hWnext_pos : ∀ tc s, 0 < Wnext tc s := fun tc s =>
        intList_pos xs (hW.comp ((continuous_const (y := tc.1)).prodMk continuous_id))
          (hpos tc.1) _
      have hval : Continuous (fun p : Θ × (Site d → ℝ) × (Site d → ℝ) =>
          invCDF1D (Wnext (p.1, p.2.2)) (p.2.1 x)) :=
        (continuous_invCDF1D_param hWnext_cont hWnext_pos).comp
          ((continuous_fst.prodMk (continuous_snd.comp continuous_snd)).prodMk
            ((continuous_apply x).comp (continuous_fst.comp continuous_snd)))
      have hcurr' : Continuous (fun p : Θ × (Site d → ℝ) × (Site d → ℝ) =>
          Function.update p.2.2 x (invCDF1D (Wnext (p.1, p.2.2)) (p.2.1 x))) :=
        (continuous_update_pair x).comp ((continuous_snd.comp continuous_snd).prodMk hval)
      exact ih.comp (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk hcurr'))

lemma continuous_cubeSeqSample_param {d : ℕ} {Θ : Type*} [TopologicalSpace Θ]
    (Λ : Finset (Site d)) {W : Θ → (Site d → ℝ) → ℝ}
    (hW : Continuous (Function.uncurry W)) (hpos : ∀ θ u, 0 < W θ u) :
    Continuous (fun p : Θ × (Site d → ℝ) => cubeSeqSample Λ (W p.1) p.2) := by
  unfold cubeSeqSample
  exact (continuous_seqList_param (sortedSites Λ) hW hpos).comp
    (continuous_fst.prodMk (continuous_snd.prodMk (continuous_const (y := fun _ => (0 : ℝ)))))

lemma continuous_cubeSeqSample {d : ℕ} (Λ : Finset (Site d))
    {W : (Site d → ℝ) → ℝ} (hW : Continuous W) (hpos : ∀ u, 0 < W u) :
    Continuous (cubeSeqSample Λ W) := by
  have hWp : Continuous (Function.uncurry (fun _ : Unit => W)) := hW.comp continuous_snd
  exact (continuous_cubeSeqSample_param Λ hWp (fun _ => hpos)).comp
    ((continuous_const (y := ())).prodMk continuous_id)

lemma seqList_mem_Icc {d : ℕ} (xs : List (Site d))
    {W : (Site d → ℝ) → ℝ} (hW : Continuous W) (hpos : ∀ u, 0 < W u)
    (q curr : Site d → ℝ) (hcurr : ∀ y, curr y ∈ Icc (0 : ℝ) 1) (y : Site d) :
    seqList xs W q curr y ∈ Icc (0 : ℝ) 1 := by
  induction xs generalizing curr with
  | nil => exact hcurr y
  | cons x xs ih =>
      dsimp only [seqList]
      refine ih _ (fun z => ?_)
      by_cases hzx : z = x
      · subst hzx
        rw [Function.update_self]
        have hw : Continuous (fun s => intList xs W (Function.update curr z s)) :=
          (continuous_intList xs hW).comp
            ((continuous_update_pair z).comp ((continuous_const (y := curr)).prodMk continuous_id))
        exact invCDF1D_mem_Icc hw (fun s => intList_pos xs hW hpos _) (q z)
      · rw [Function.update_of_ne hzx]
        exact hcurr z

lemma cubeSeqSample_mem_Icc {d : ℕ} (Λ : Finset (Site d))
    {W : (Site d → ℝ) → ℝ} (hW : Continuous W) (hpos : ∀ u, 0 < W u)
    (q : Site d → ℝ) (y : Site d) :
    cubeSeqSample Λ W q y ∈ Icc (0 : ℝ) 1 :=
  seqList_mem_Icc (sortedSites Λ) hW hpos q (fun _ => 0)
    (fun _ => ⟨le_rfl, zero_le_one⟩) y

lemma seqList_off {d : ℕ} (xs : List (Site d)) (W : (Site d → ℝ) → ℝ)
    (q curr : Site d → ℝ) {y : Site d} (hy : y ∉ xs) :
    seqList xs W q curr y = curr y := by
  induction xs generalizing curr with
  | nil => rfl
  | cons x xs ih =>
      have hyx : y ≠ x := fun h => hy (List.mem_cons.mpr (Or.inl h))
      have hyxs : y ∉ xs := fun h => hy (List.mem_cons.mpr (Or.inr h))
      dsimp only [seqList]
      rw [ih _ hyxs, Function.update_of_ne hyx]

lemma seqList_congr_quantiles {d : ℕ} (xs : List (Site d)) (W : (Site d → ℝ) → ℝ)
    {q₁ q₂ : Site d → ℝ} (hq : ∀ y ∈ xs, q₁ y = q₂ y) (curr : Site d → ℝ) :
    seqList xs W q₁ curr = seqList xs W q₂ curr := by
  induction xs generalizing curr with
  | nil => rfl
  | cons x xs ih =>
      dsimp only [seqList]
      rw [hq x List.mem_cons_self]
      exact ih (fun y hy => hq y (List.mem_cons_of_mem x hy)) _

lemma cubeSeqSample_congr_quantiles {d : ℕ} (Λ : Finset (Site d)) (W : (Site d → ℝ) → ℝ)
    {q₁ q₂ : Site d → ℝ} (hq : ∀ y ∈ Λ, q₁ y = q₂ y) :
    cubeSeqSample Λ W q₁ = cubeSeqSample Λ W q₂ :=
  seqList_congr_quantiles (sortedSites Λ) W (fun y hy => hq y (mem_sortedSites.mp hy)) _

lemma seqList_shift {d : ℕ} (xs : List (Site d)) (z : Site d)
    (W₁ W₂ : (Site d → ℝ) → ℝ) (hshift : ∀ v, W₂ v = W₁ (shiftField z v))
    (q curr : Site d → ℝ) :
    shiftField z (seqList (xs.map (· + z)) W₂ q curr) =
      seqList xs W₁ (shiftField z q) (shiftField z curr) := by
  induction xs generalizing curr with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, seqList]
      have hw : (fun s => intList (xs.map (· + z)) W₂ (Function.update curr (x + z) s)) =
          (fun s => intList xs W₁ (Function.update (shiftField z curr) x s)) := by
        funext s
        rw [intList_shift xs z W₁ W₂ hshift, shiftField_update]
      rw [hw]
      change shiftField z (seqList (xs.map (· + z)) W₂ q
          (Function.update curr (x + z)
            (invCDF1D (fun s => intList xs W₁ (Function.update (shiftField z curr) x s))
              ((shiftField z q) x)))) = _
      rw [ih, shiftField_update]

lemma cubeSeqSample_shiftedBox {d : ℕ} (z : Site d) (L : ℕ)
    (W₀ Wz : (Site d → ℝ) → ℝ) (hshift : ∀ v, Wz v = W₀ (shiftField z v))
    (q : Site d → ℝ) :
    shiftField z (cubeSeqSample (shiftedBox z L) Wz q) =
      cubeSeqSample (box L) W₀ (shiftField z q) := by
  unfold cubeSeqSample
  rw [sortedSites_shiftedBox z L]
  exact seqList_shift (sortedSites (box L)) z W₀ Wz hshift q (fun _ => 0)

/-! #### Exact Pushforward Law of `seqList` / `cubeSeqSample` under `iidQuantiles d` -/

private lemma iidQuantiles_split_head {d : ℕ} {x : Site d} {S' : Finset (Site d)} (hx : x ∉ S') :
    (iidQuantiles d).map (fun q : Site d → ℝ => (q x, S'.restrict q)) =
      u01.prod (Measure.pi (fun _ : S' => u01)) := by
  let S : Finset (Site d) := insert x S'
  have hmeas_rest : Measurable (S.restrict : (Site d → ℝ) → (S → ℝ)) :=
    measurable_pi_iff.mpr fun y => measurable_pi_apply y.1
  let splitS : (S → ℝ) → ℝ × (S' → ℝ) :=
    fun τ => (τ ⟨x, Finset.mem_insert_self x S'⟩,
      fun y : S' => τ ⟨y.1, Finset.mem_insert_of_mem y.2⟩)
  have hmeas_splitS : Measurable splitS :=
    (measurable_pi_apply _).prodMk (measurable_pi_iff.mpr fun y => measurable_pi_apply _)
  have hcomp : (fun q : Site d → ℝ => (q x, S'.restrict q)) = splitS ∘ S.restrict := rfl
  rw [hcomp, ← Measure.map_map hmeas_splitS hmeas_rest, iidQuantiles,
    Measure.infinitePi_map_restrict]
  symm
  refine Measure.prod_eq fun A B hA hB => ?_
  -- Express via `Measure.pi_eq` on `B`
  let ν₁ : Measure (S' → ℝ) :=
    ((Measure.pi (fun _ : S => u01)).map splitS).restrict (A ×ˢ univ) |>.map Prod.snd
  let ν₂ : Measure (S' → ℝ) := (u01 A) • Measure.pi (fun _ : S' => u01)
  have hν₁_fin : IsFiniteMeasure ν₁ := by
    have : IsProbabilityMeasure ((Measure.pi (fun _ : S => u01)).map splitS) :=
      ⟨by rw [Measure.map_apply hmeas_splitS MeasurableSet.univ, preimage_univ, measure_univ]⟩
    dsimp only [ν₁]
    infer_instance
  have hν_eq : ν₁ = ν₂ := by
    symm
    have hrect : ∀ t : S' → Set ℝ, (∀ y, MeasurableSet (t y)) →
        ν₁ (univ.pi t) = u01 A * ∏ y : S', u01 (t y) := by
      intro t ht
      dsimp only [ν₁]
      rw [Measure.map_apply measurable_snd (MeasurableSet.univ_pi ht),
        Measure.restrict_apply (measurable_snd (MeasurableSet.univ_pi ht))]
      have hinter : Prod.snd ⁻¹' univ.pi t ∩ A ×ˢ univ = A ×ˢ univ.pi t := by
        ext ⟨r, f⟩; simp [and_comm]
      rw [hinter, Measure.map_apply hmeas_splitS (hA.prod (MeasurableSet.univ_pi ht))]
      let sAll : S → Set ℝ := fun z =>
        if hz : z.1 = x then A
        else t ⟨z.1, (Finset.mem_insert.mp z.2).resolve_left hz⟩
      have hsAll : ∀ z : S, MeasurableSet (sAll z) := fun z => by
        dsimp only [sAll]
        split_ifs with hz
        · exact hA
        · exact ht _
      have hpre : splitS ⁻¹' (A ×ˢ univ.pi t) = univ.pi sAll := by
        ext τ
        simp only [splitS, Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ,
          true_implies, sAll]
        constructor
        · rintro ⟨h1, h2⟩ ⟨z, hzS⟩
          by_cases hzx : z = x
          · subst z; simpa using h1
          · simp only [hzx, ↓reduceDIte]; exact h2 ⟨z, (Finset.mem_insert.mp hzS).resolve_left hzx⟩
        · intro h
          refine ⟨?_, fun y => ?_⟩
          · simpa using h ⟨x, Finset.mem_insert_self x S'⟩
          · have hyx : y.1 ≠ x := fun hEq => hx (hEq ▸ y.2)
            have := h ⟨y.1, Finset.mem_insert_of_mem y.2⟩
            simpa [hyx] using this
      rw [hpre, Measure.pi_pi]
      let g : Site d → ℝ≥0∞ := fun z =>
        if z = x then u01 A else if hzS' : z ∈ S' then u01 (t ⟨z, hzS'⟩) else 1
      have h1 : (∏ z : S, u01 (sAll z)) = ∏ z ∈ S, g z := by
        rw [← Finset.prod_coe_sort S g]
        refine Finset.prod_congr rfl fun z _ => ?_
        dsimp only [sAll, g]
        by_cases hzx : z.1 = x
        · simp [hzx]
        · have hzS' : z.1 ∈ S' := (Finset.mem_insert.mp z.2).resolve_left hzx
          simp [hzx, hzS']
      rw [h1]
      dsimp only [S]
      rw [Finset.prod_insert hx]
      congr 1
      · simp [g]
      · rw [← Finset.prod_coe_sort S']
        refine Finset.prod_congr rfl fun y _ => ?_
        have hyx : y.1 ≠ x := fun h => hx (h ▸ y.2)
        simp [g, hyx, y.2]
    rcases eq_or_ne (u01 A) 0 with hA0 | hAne
    · ext E _
      dsimp only [ν₂]
      rw [Measure.smul_apply, hA0, zero_smul]
      have hle : ν₁ E ≤ ν₁ univ := measure_mono (subset_univ E)
      have huniv : ν₁ univ = 0 := by
        have hpi_univ : (univ : Set (S' → ℝ)) = univ.pi (fun _ => univ) := by ext; simp
        rw [hpi_univ, hrect _ (fun _ => MeasurableSet.univ), hA0, zero_mul]
      exact (nonpos_iff_eq_zero.mp (hle.trans_eq huniv)).symm
    · have hAtop : u01 A ≠ ∞ := measure_ne_top u01 A
      have hscaled : (u01 A)⁻¹ • ν₁ = Measure.pi (fun _ : S' => u01) := by
        symm
        refine Measure.pi_eq fun t ht => ?_
        rw [Measure.smul_apply, smul_eq_mul, hrect t ht, ← mul_assoc,
          ENNReal.inv_mul_cancel hAne hAtop, one_mul]
      dsimp only [ν₂]
      rw [← hscaled, smul_smul, ENNReal.mul_inv_cancel hAne hAtop, one_smul]
  have happly := congrArg (fun ν : Measure (S' → ℝ) => ν B) hν_eq
  dsimp only [ν₁, ν₂] at happly
  rw [Measure.map_apply measurable_snd hB, Measure.restrict_apply (measurable_snd hB),
    Measure.smul_apply, smul_eq_mul] at happly
  have hinter : Prod.snd ⁻¹' B ∩ A ×ˢ univ = A ×ˢ B := by ext ⟨r, f⟩; simp [and_comm]
  rw [hinter] at happly
  exact happly

/-- **Exact Rosenblatt Pushforward Theorem for `seqList`**:
For any duplicate-free site list `xs`, continuous strictly positive weight `W`, initial field
`curr`, and continuous observable `f : (Site d → ℝ) → ℝ`, the expectation of
`f (seqList xs W q curr)` over `q ~ iidQuantiles d` equals
`intList xs (W * f) curr / intList xs W curr`! -/
theorem integral_seqList {d : ℕ} (xs : List (Site d)) (hnodup : xs.Nodup)
    {W f : (Site d → ℝ) → ℝ} (hW : Continuous W) (hpos : ∀ u, 0 < W u)
    (hf : Continuous f) (curr : Site d → ℝ) :
    ∫ q, f (seqList xs W q curr) ∂(iidQuantiles d) =
      intList xs (fun u => W u * f u) curr / intList xs W curr := by
  induction xs generalizing curr with
  | nil =>
      dsimp only [seqList, intList]
      rw [integral_const, probReal_univ, one_smul, mul_div_cancel_left₀ _ (hpos curr).ne']
  | cons x xs ih =>
      rcases List.nodup_cons.mp hnodup with ⟨hx_not_mem, hnodup_xs⟩
      let S' : Finset (Site d) := xs.toFinset
      have hx_not_S' : x ∉ S' := fun h => hx_not_mem (List.mem_toFinset.mp h)
      -- Extend `τ : S' → ℝ` to `Site d → ℝ`
      let extS' : (S' → ℝ) → (Site d → ℝ) :=
        fun τ z => if hz : z ∈ S' then τ ⟨z, hz⟩ else 0
      have hcont_extS' : Continuous extS' := by
        refine continuous_pi fun z => ?_
        dsimp only [extS']
        by_cases hz : z ∈ S'
        · simp only [hz, ↓reduceDIte]; exact continuous_apply (⟨z, hz⟩ : S')
        · simp only [hz, ↓reduceDIte]; exact continuous_const
      let Wnext := intList xs W
      have hWnext_cont : Continuous Wnext := continuous_intList xs hW
      let valFn : ℝ → ℝ :=
        fun r => invCDF1D (fun s => Wnext (Function.update curr x s)) r
      have hw_curr_cont : Continuous (fun s => Wnext (Function.update curr x s)) :=
        hWnext_cont.comp
          ((continuous_update_pair x).comp ((continuous_const (y := curr)).prodMk continuous_id))
      have hw_curr_pos : ∀ s, 0 < Wnext (Function.update curr x s) :=
        fun s => intList_pos xs hW hpos _
      have hvalFn_cont : Continuous valFn := continuous_invCDF1D hw_curr_cont hw_curr_pos
      let Φ : ℝ × (S' → ℝ) → ℝ :=
        fun p => f (seqList xs W (extS' p.2) (Function.update curr x (valFn p.1)))
      have hΦ_cont : Continuous Φ := by
        have hWp : Continuous (Function.uncurry (fun _ : Unit => W)) := hW.comp continuous_snd
        have hseq := continuous_seqList_param xs hWp (fun _ => hpos)
        have harg : Continuous (fun p : ℝ × (S' → ℝ) =>
            ((), (extS' p.2, Function.update curr x (valFn p.1)))) :=
          (continuous_const (y := ())).prodMk
            ((hcont_extS'.comp continuous_snd).prodMk
              ((continuous_update_pair x).comp
                ((continuous_const (y := curr)).prodMk (hvalFn_cont.comp continuous_fst))))
        exact hf.comp (hseq.comp harg)
      have hΦ_eq : ∀ q : Site d → ℝ,
          f (seqList (x :: xs) W q curr) = Φ (q x, S'.restrict q) := by
        intro q
        dsimp only [seqList, Φ, Wnext, valFn]
        congr 1
        refine seqList_congr_quantiles xs W (fun y hy => ?_) _
        have hyS' : y ∈ S' := List.mem_toFinset.mpr hy
        simp [extS', hyS', Finset.restrict]
      -- Boundedness of `Φ` via compactness of `[0, 1] × [0, 1]^S'`!
      let K : Set (ℝ × (S' → ℝ)) := Icc 0 1 ×ˢ (univ.pi fun _ : S' => Icc (0 : ℝ) 1)
      have hK_compact : IsCompact K := isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
      -- Even simpler: `Φ_clamped p := Φ (clamp01 p.1, fun y => clamp01 (p.2 y))` agrees on `K`
      -- and its image of `univ` equals `Φ '' K`, so `Φ` is bounded on `K` (which has full measure)!
      obtain ⟨CΦ, hCΦ⟩ := hK_compact.exists_bound_of_continuousOn hΦ_cont.continuousOn
      have hsplit_meas : Measurable (fun q : Site d → ℝ => (q x, S'.restrict q)) :=
        (measurable_pi_apply x).prodMk (measurable_pi_iff.mpr fun y => measurable_pi_apply y.1)
      have hprod_law := iidQuantiles_split_head hx_not_S'
      have hK_ae : ∀ᵐ p ∂(u01.prod (Measure.pi (fun _ : S' => u01))), p ∈ K := by
        have h1 : ∀ᵐ r ∂u01, r ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
        have h2 : ∀ᵐ τ ∂(Measure.pi (fun _ : S' => u01)),
            τ ∈ univ.pi (fun _ : S' => Icc (0 : ℝ) 1) := by
          rw [ae_iff]
          have hcompl : {τ : S' → ℝ | τ ∉ univ.pi (fun _ : S' => Icc (0 : ℝ) 1)} =
              (univ.pi (fun _ : S' => Icc (0 : ℝ) 1))ᶜ := rfl
          rw [hcompl, measure_compl (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
            (measure_ne_top _ _), Measure.pi_pi]
          have hu1 : u01 (Icc 0 1) = 1 := by
            rw [u01, Measure.restrict_apply_self, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
          simp [hu1, measure_univ]
        exact (Measure.quasiMeasurePreserving_fst.ae h1).and
          (Measure.quasiMeasurePreserving_snd.ae h2)
      have hΦ_int : Integrable Φ (u01.prod (Measure.pi (fun _ : S' => u01))) :=
        Integrable.of_bound hΦ_cont.aestronglyMeasurable CΦ
          (hK_ae.mono fun p hp => hCΦ p hp)
      simp_rw [hΦ_eq]
      have hmap_int : ∫ q, Φ (q x, S'.restrict q) ∂(iidQuantiles d) =
          ∫ p, Φ p ∂(u01.prod (Measure.pi (fun _ : S' => u01))) := by
        rw [← hprod_law, integral_map hsplit_meas.aemeasurable]
        rw [hprod_law]
        exact hΦ_int.aestronglyMeasurable
      rw [hmap_int, integral_prod _ hΦ_int]
      -- Inner integral over `τ ~ Measure.pi (fun _ : S' => u01)` equals integral over `iidQuantiles d`!
      have hinner : ∀ r : ℝ,
          ∫ τ, Φ (r, τ) ∂(Measure.pi (fun _ : S' => u01)) =
            intList xs (fun u => W u * f u) (Function.update curr x (valFn r)) /
              Wnext (Function.update curr x (valFn r)) := by
        intro r
        have hrest_S' : (iidQuantiles d).map S'.restrict = Measure.pi (fun _ : S' => u01) :=
          Measure.infinitePi_map_restrict _
        have hmeas_S' : Measurable (S'.restrict : (Site d → ℝ) → (S' → ℝ)) :=
          measurable_pi_iff.mpr fun y => measurable_pi_apply y.1
        have hΦr_cont : Continuous (fun τ : S' → ℝ => Φ (r, τ)) :=
          hΦ_cont.comp ((continuous_const (y := r)).prodMk continuous_id)
        have hΦr_int : Integrable (fun τ : S' → ℝ => Φ (r, τ)) (Measure.pi (fun _ : S' => u01)) := by
          have h2 : ∀ᵐ τ ∂(Measure.pi (fun _ : S' => u01)),
              τ ∈ univ.pi (fun _ : S' => Icc (0 : ℝ) 1) := by
            rw [ae_iff]
            have hcompl : {τ : S' → ℝ | τ ∉ univ.pi (fun _ : S' => Icc (0 : ℝ) 1)} =
                (univ.pi (fun _ : S' => Icc (0 : ℝ) 1))ᶜ := rfl
            rw [hcompl, measure_compl (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
              (measure_ne_top _ _), Measure.pi_pi]
            have hu1 : u01 (Icc 0 1) = 1 := by
              rw [u01, Measure.restrict_apply_self, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
            simp [hu1, measure_univ]
          have hr_cl : (fun τ : S' → ℝ => Φ (r, τ)) = (fun τ : S' → ℝ => Φ (clamp01 r, τ)) := by
            funext τ; dsimp only [Φ, valFn, invCDF1D]
            have : clamp01 (clamp01 r) = clamp01 r := clamp01_eq_of_mem (clamp01_mem_Icc r)
            rw [this]
          rw [hr_cl]
          exact Integrable.of_bound
            (hΦ_cont.comp ((continuous_const (y := clamp01 r)).prodMk continuous_id)).aestronglyMeasurable
            CΦ (h2.mono fun τ hτ => hCΦ (clamp01 r, τ) ⟨clamp01_mem_Icc r, hτ⟩)
        rw [← hrest_S', integral_map hmeas_S'.aemeasurable
          (by rw [hrest_S']; exact hΦr_int.aestronglyMeasurable)]
        have hcongr_q : (fun q : Site d → ℝ => Φ (r, S'.restrict q)) =
            fun q => f (seqList xs W q (Function.update curr x (valFn r))) := by
          funext q
          dsimp only [Φ]
          congr 1
          refine seqList_congr_quantiles xs W (fun y hy => ?_) _
          have hyS' : y ∈ S' := List.mem_toFinset.mpr hy
          simp [extS', hyS', Finset.restrict]
        rw [hcongr_q]
        exact ih hnodup_xs (Function.update curr x (valFn r))
      simp_rw [hinner]
      -- Now apply `integral_invCDF1D` to cancel `Wnext`!
      let G : ℝ → ℝ := fun s =>
        intList xs (fun u => W u * f u) (Function.update curr x s) /
          Wnext (Function.update curr x s)
      have hG_cont : Continuous G :=
        ((continuous_intList xs (hW.mul hf)).comp
          ((continuous_update_pair x).comp ((continuous_const (y := curr)).prodMk continuous_id))).div
          hw_curr_cont (fun s => (hw_curr_pos s).ne')
      change ∫ r, G (valFn r) ∂u01 = _
      rw [integral_invCDF1D hw_curr_cont hw_curr_pos hG_cont]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      dsimp only [G]
      exact mul_div_cancel₀ _ (hw_curr_pos s).ne'

theorem integral_cubeSeqSample {d : ℕ} (Λ : Finset (Site d))
    {W f : (Site d → ℝ) → ℝ} (hW : Continuous W) (hpos : ∀ u, 0 < W u) (hf : Continuous f) :
    ∫ q, f (cubeSeqSample Λ W q) ∂(iidQuantiles d) =
      intList (sortedSites Λ) (fun u => W u * f u) (fun _ => 0) /
        intList (sortedSites Λ) W (fun _ => 0) :=
  integral_seqList (sortedSites Λ) (sortedSites_nodup Λ) hW hpos hf (fun _ => 0)

/-! #### Subset-Ordered Monotone Quantile Coupling (`Λ₁ ⊆ Λ₂`) -/

/-- **Upper Subset Quantile Coupling (`cubeSeqSample Λ₂ W₂ q x ≤ cubeSeqSample Λ₁ W₁ q x`)**:
Suppose `Λ₁ ⊆ Λ₂`, `W₁` is log-supermodular on `Λ₁` (for all exterior values in `[0, 1]`),
and for every `u : Site d → ℝ` in `[0, 1]` on `Λ₂`, every `i ∈ Λ₁`, and `0 ≤ s₁ ≤ s₂ ≤ 1`:
`W₂ (u[i ↦ s₂]) * W₁ (u[i ↦ s₁]) ≤ W₂ (u[i ↦ s₁]) * W₁ (u[i ↦ s₂])` (and `W₁` depends only on `Λ₁`).
Then for EVERY quantile field `q : Site d → ℝ` and EVERY `x ∈ Λ₁`:
`cubeSeqSample Λ₂ W₂ q x ≤ cubeSeqSample Λ₁ W₁ q x`! -/
theorem cubeSeqSample_le_of_subset_ratio {d : ℕ} {Λ₁ Λ₂ : Finset (Site d)} (hsub : Λ₁ ⊆ Λ₂)
    {W₁ W₂ : (Site d → ℝ) → ℝ}
    (hW₁ : Continuous W₁) (hW₂ : Continuous W₂)
    (hp₁ : ∀ u, 0 < W₁ u) (hp₂ : ∀ u, 0 < W₂ u)
    (hdep₁ : ∀ u v : Site d → ℝ, (∀ z ∈ Λ₁, u z = v z) → W₁ u = W₁ v)
    (hlsm₁ : ∀ u₀ : Site d → ℝ, InUnitBoxOn Λ₁ u₀ → LogSupermodOn Λ₁ W₁ u₀)
    (hratio : ∀ u : Site d → ℝ, InUnitBoxOn Λ₂ u →
      ∀ i ∈ Λ₁, ∀ s₁ s₂ : ℝ, s₁ ∈ Icc (0 : ℝ) 1 → s₂ ∈ Icc (0 : ℝ) 1 → s₁ ≤ s₂ →
        W₂ (Function.update u i s₂) * W₁ (Function.update u i s₁) ≤
          W₂ (Function.update u i s₁) * W₁ (Function.update u i s₂))
    (q : Site d → ℝ) :
    ∀ x ∈ Λ₁, cubeSeqSample Λ₂ W₂ q x ≤ cubeSeqSample Λ₁ W₁ q x := by
  unfold cubeSeqSample
  rw [sortedSites_subset_filter hsub]
  -- Induction along `xs₂ : List (Site d)` (a suffix of `sortedSites Λ₂`)
  suffices hstep : ∀ (xs₂ : List (Site d)), xs₂.Nodup →
      (∀ z ∈ xs₂, z ∈ Λ₂) →
      ∀ curr₂ curr₁ : Site d → ℝ,
        (∀ z, curr₂ z ∈ Icc (0 : ℝ) 1) → (∀ z, curr₁ z ∈ Icc (0 : ℝ) 1) →
        (∀ z ∈ Λ₁, z ∉ xs₂ → curr₂ z ≤ curr₁ z) →
        ∀ x ∈ Λ₁,
          seqList xs₂ W₂ q curr₂ x ≤
            seqList (xs₂.filter (fun z => decide (z ∈ Λ₁))) W₁ q curr₁ x by
    exact hstep (sortedSites Λ₂) (sortedSites_nodup Λ₂)
      (fun z hz => mem_sortedSites.mp hz)
      (fun _ => 0) (fun _ => 0)
      (fun _ => ⟨le_rfl, zero_le_one⟩) (fun _ => ⟨le_rfl, zero_le_one⟩)
      (fun _ _ _ => le_rfl)
  intro xs₂
  induction xs₂ with
  | nil =>
      intro _ _ curr₂ curr₁ _ _ hle x hx
      exact hle x hx List.not_mem_nil
  | cons y xs₂ ih =>
      intro hnodup hsub₂ curr₂ curr₁ hc₂ hc₁ hprev
      rcases List.nodup_cons.mp hnodup with ⟨hy_not_xs₂, hnodup_xs₂⟩
      have hsub₂' : ∀ z ∈ xs₂, z ∈ Λ₂ := fun z hz => hsub₂ z (List.mem_cons_of_mem y hz)
      let val₂ := invCDF1D (fun s => intList xs₂ W₂ (Function.update curr₂ y s)) (q y)
      have hw₂_cont : Continuous (fun s => intList xs₂ W₂ (Function.update curr₂ y s)) :=
        (continuous_intList xs₂ hW₂).comp
          ((continuous_update_pair y).comp ((continuous_const (y := curr₂)).prodMk continuous_id))
      have hw₂_pos : ∀ s, 0 < intList xs₂ W₂ (Function.update curr₂ y s) :=
        fun s => intList_pos xs₂ hW₂ hp₂ _
      have hval₂_Icc : val₂ ∈ Icc (0 : ℝ) 1 := invCDF1D_mem_Icc hw₂_cont hw₂_pos (q y)
      have hc₂' : ∀ z, Function.update curr₂ y val₂ z ∈ Icc (0 : ℝ) 1 := fun z => by
        by_cases hzy : z = y
        · subst hzy; rw [Function.update_self]; exact hval₂_Icc
        · rw [Function.update_of_ne hzy]; exact hc₂ z
      by_cases hyΛ₁ : y ∈ Λ₁
      · -- `y ∈ Λ₁`: BOTH samplers step at `y`!
        have hfilt_pos : (y :: xs₂).filter (fun z => decide (z ∈ Λ₁)) =
            y :: xs₂.filter (fun z => decide (z ∈ Λ₁)) := by
          simp [List.filter, decide_eq_true hyΛ₁]
        rw [hfilt_pos]
        dsimp only [seqList]
        let xs₁ := xs₂.filter (fun z => decide (z ∈ Λ₁))
        let cs := xs₂.filter (fun z => !decide (z ∈ Λ₁))
        let val₁ := invCDF1D (fun s => intList xs₁ W₁ (Function.update curr₁ y s)) (q y)
        have hw₁_cont : Continuous (fun s => intList xs₁ W₁ (Function.update curr₁ y s)) :=
          (continuous_intList xs₁ hW₁).comp
            ((continuous_update_pair y).comp ((continuous_const (y := curr₁)).prodMk continuous_id))
        have hw₁_pos : ∀ s, 0 < intList xs₁ W₁ (Function.update curr₁ y s) :=
          fun s => intList_pos xs₁ hW₁ hp₁ _
        have hval₁_Icc : val₁ ∈ Icc (0 : ℝ) 1 := invCDF1D_mem_Icc hw₁_cont hw₁_pos (q y)
        have hc₁' : ∀ z, Function.update curr₁ y val₁ z ∈ Icc (0 : ℝ) 1 := fun z => by
          by_cases hzy : z = y
          · subst hzy; rw [Function.update_self]; exact hval₁_Icc
          · rw [Function.update_of_ne hzy]; exact hc₁ z
        -- Key comparison: `val₂ ≤ val₁`!
        have hval_le : val₂ ≤ val₁ := by
          let w₂ : ℝ → ℝ := fun s => intList xs₂ W₂ (Function.update curr₂ y s)
          let w₁ : ℝ → ℝ := fun s => intList xs₁ W₁ (Function.update curr₁ y s)
          refine invCDF1D_mono_cdf hw₁_cont hw₁_pos hw₂_cont hw₂_pos
            (cdf1D_le_of_monotone_expect hw₂_cont hw₂_pos hw₁_cont hw₁_pos ?_) (q y)
          intro g hg_cont hg_mono
          -- Permute `xs₂` into `cs ++ xs₁`
          have hperm : xs₂.Perm (cs ++ xs₁) :=
            (List.perm_append_comm.trans
              (List.filter_append_perm (fun z => decide (z ∈ Λ₁)) xs₂)).symm
          let V : List (Site d) := y :: xs₁
          have hV_nodup : V.Nodup :=
            List.nodup_cons.mpr ⟨fun h => hy_not_xs₂ (List.mem_of_mem_filter h),
              hnodup_xs₂.filter _⟩
          -- Rewrite `∫ w₁ g` and `∫ w₁` as `intList V (W₁ * fg) curr₁` and `intList V W₁ curr₁`
          let fg : (Site d → ℝ) → ℝ := fun u => g (u y)
          have hfg_cont : Continuous fg := hg_cont.comp (continuous_apply y)
          have hw₁_num : ∫ s, w₁ s * g s ∂u01 = intList V (fun u => W₁ u * fg u) curr₁ := by
            dsimp only [V, intList, w₁, fg]
            refine integral_congr_ae (ae_of_all _ fun s => ?_)
            symm
            have h := intList_mul_indep xs₁ (W := W₁) (g := fun u => g (u y))
              (Function.update curr₁ y s) (fun v hv => by
                have hy_not : y ∉ xs₁ := fun hm => hy_not_xs₂ (List.mem_of_mem_filter hm)
                rw [hv y hy_not])
            simpa only [Function.update_self] using h
          have hw₁_den : ∫ s, w₁ s ∂u01 = intList V W₁ curr₁ := rfl
          -- Rewrite `∫ w₂ g` and `∫ w₂` via `intList cs (intList V ...)`!
          have hw₂_den : ∫ s, w₂ s ∂u01 = intList cs (intList V W₂) curr₂ := by
            have h1 : ∫ s, w₂ s ∂u01 = intList (y :: xs₂) W₂ curr₂ := rfl
            have hp2 : (y :: xs₂).Perm (cs ++ V) := by
              dsimp only [V]
              exact (hperm.cons y).trans List.perm_middle.symm
            rw [h1, intList_perm hp2 hW₂ curr₂, intList_append]
          have hw₂_num : ∫ s, w₂ s * g s ∂u01 =
              intList cs (intList V (fun u => W₂ u * fg u)) curr₂ := by
            have h1 : ∫ s, w₂ s * g s ∂u01 =
                intList (y :: xs₂) (fun u => W₂ u * fg u) curr₂ := by
              dsimp only [intList, w₂, fg]
              refine integral_congr_ae (ae_of_all _ fun s => ?_)
              symm
              have h := intList_mul_indep xs₂ (W := W₂) (g := fun u => g (u y))
                (Function.update curr₂ y s) (fun v hv => by rw [hv y hy_not_xs₂])
              simpa only [Function.update_self] using h
            have hp2 : (y :: xs₂).Perm (cs ++ V) := by
              dsimp only [V]
              exact (hperm.cons y).trans List.perm_middle.symm
            have hperm_eq := intList_perm hp2 (F := fun u => W₂ u * fg u) (hW₂.mul hfg_cont) curr₂
            rw [h1, hperm_eq, intList_append]
          rw [hw₁_num, hw₁_den, hw₂_num, hw₂_den]
          set rhs := intList V (fun u => W₁ u * fg u) curr₁ / intList V W₁ curr₁
          have hZ2_cs : 0 < intList cs (intList V W₂) curr₂ :=
            intList_pos cs (continuous_intList V hW₂) (intList_pos V hW₂ hp₂) curr₂
          rw [div_le_iff₀ hZ2_cs,
            ← intList_const_mul cs rhs (intList V W₂) curr₂]
          refine intList_mono cs
            (continuous_intList V (hW₂.mul hfg_cont))
            (continuous_const.mul (continuous_intList V hW₂)) curr₂
            fun u₂ hu₂_out hu₂_in => ?_
          have hZV2 : 0 < intList V W₂ u₂ := intList_pos V hW₂ hp₂ u₂
          dsimp only [Pi.mul_apply]
          rw [← div_le_iff₀ hZV2]
          let W₁' : (Site d → ℝ) → ℝ :=
            fun v => W₁ (fun z => if z ∈ V.toFinset then v z else curr₁ z)
          have hW₁'_cont : Continuous W₁' := by
            refine hW₁.comp (continuous_pi fun z => ?_)
            by_cases hz : z ∈ V.toFinset
            · simp only [hz, ↓reduceIte]; exact continuous_apply z
            · simp only [hz, ↓reduceIte]; exact continuous_const
          have hp₁' : ∀ v, 0 < W₁' v := fun _ => hp₁ _
          have hW₁'_den : intList V W₁' u₂ = intList V W₁ curr₁ :=
            intList_congr V hW₁'_cont hW₁ u₂ curr₁ fun v₁ v₂ _ hv₂ hsame _ => by
              dsimp only [W₁']
              refine hdep₁ _ _ fun z hz => ?_
              by_cases hzV : z ∈ V.toFinset
              · simp only [hzV, ↓reduceIte]; exact hsame z (List.mem_toFinset.mp hzV)
              · simp only [hzV, ↓reduceIte]; exact (hv₂ z (fun h => hzV (List.mem_toFinset.mpr h))).symm
          have hW₁'_num : intList V (fun v => W₁' v * fg v) u₂ =
              intList V (fun v => W₁ v * fg v) curr₁ :=
            intList_congr V (hW₁'_cont.mul hfg_cont) (hW₁.mul hfg_cont) u₂ curr₁
              fun v₁ v₂ _ hv₂ hsame _ => by
                dsimp only [Pi.mul_apply]
                congr 1
                · dsimp only [W₁']
                  refine hdep₁ _ _ fun z hz => ?_
                  by_cases hzV : z ∈ V.toFinset
                  · simp only [hzV, ↓reduceIte]; exact hsame z (List.mem_toFinset.mp hzV)
                  · simp only [hzV, ↓reduceIte]
                    exact (hv₂ z (fun h => hzV (List.mem_toFinset.mpr h))).symm
                · dsimp only [fg]
                  rw [hsame y List.mem_cons_self]
          rw [← hW₁'_den, ← hW₁'_num]
          have hV_sub_Λ₁ : ∀ z ∈ V.toFinset, z ∈ Λ₁ := by
            intro z hz
            rcases List.mem_cons.mp (List.mem_toFinset.mp hz) with rfl | hz'
            · exact hyΛ₁
            · exact of_decide_eq_true (List.mem_filter.mp hz').2
          have hlsm_V : LogSupermodOn V.toFinset W₁' u₂ := by
            intro v _ hv_box a ha b hb hab s₁ s₂ t₁ t₂ hs₁ hs₂ ht₁ ht₂ hs₁₂ ht₁₂
            let v_base : Site d → ℝ := fun z => if z ∈ V.toFinset then v z else curr₁ z
            have hv_base_box : InUnitBoxOn Λ₁ v_base := fun z _ => by
              dsimp only [v_base]; split_ifs with hz
              · exact hv_box z hz
              · exact hc₁ z
            have hupd : ∀ (s t : ℝ),
                (fun z => if z ∈ V.toFinset then Function.update (Function.update v a s) b t z else curr₁ z) =
                Function.update (Function.update v_base a s) b t := by
              intro s t; funext z
              by_cases hzb : z = b
              · subst hzb; simp [hb]
              · by_cases hza : z = a
                · subst hza; simp [ha, hzb]
                · simp [v_base, hza, hzb]
            dsimp only [W₁']
            rw [hupd s₁ t₂, hupd s₂ t₁, hupd s₁ t₁, hupd s₂ t₂]
            exact hlsm₁ v_base hv_base_box v_base (fun _ _ => rfl) hv_base_box
              a (hV_sub_Λ₁ a ha) b (hV_sub_Λ₁ b hb) hab s₁ s₂ t₁ t₂ hs₁ hs₂ ht₁ ht₂ hs₁₂ ht₁₂
          have hu₂_box : ∀ z, u₂ z ∈ Icc (0 : ℝ) 1 := fun z => by
            by_cases hz : z ∈ cs
            · exact hu₂_in z hz
            · rw [hu₂_out z hz]; exact hc₂ z
          have hu₂_le_curr₁ : ∀ z ∈ Λ₁, z ∉ V.toFinset → u₂ z ≤ curr₁ z := by
            intro z hzΛ₁ hzV
            have hnot_cs : z ∉ cs := fun h => by
              have := (List.mem_filter.mp h).2
              simp [hzΛ₁] at this
            rw [hu₂_out z hnot_cs]
            have hnot_yxs₂ : z ∉ y :: xs₂ := by
              intro hm
              apply hzV
              rw [List.mem_toFinset]
              rcases List.mem_cons.mp hm with rfl | hm'
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem y (List.mem_filter.mpr ⟨hm', decide_eq_true hzΛ₁⟩)
            exact hprev z hzΛ₁ hnot_yxs₂
          have hratio_V : RatioAntiOn V.toFinset u₂ W₂ W₁' := by
            intro v hv_out hv_box i hi s₁ s₂ hs₁ hs₂ hs₁₂
            have hiΛ₁ : i ∈ Λ₁ := hV_sub_Λ₁ i hi
            have hv_all_box : ∀ z, v z ∈ Icc (0 : ℝ) 1 := fun z => by
              by_cases hz : z ∈ V.toFinset
              · exact hv_box z hz
              · rw [hv_out z hz]; exact hu₂_box z
            have hr1 := hratio v (fun z _ => hv_all_box z) i hiΛ₁ s₁ s₂ hs₁ hs₂ hs₁₂
            let A_list : List (Site d) := (Λ₁.filter (fun z => z ∉ V.toFinset)).toList
            have hr2 : W₁ (Function.update v i s₂) * W₁' (Function.update v i s₁) ≤
                W₁ (Function.update v i s₁) * W₁' (Function.update v i s₂) := by
              let Wa : (Site d → ℝ) → ℝ := fun w => W₁ (Function.update w i s₁)
              let Wb : (Site d → ℝ) → ℝ := fun w => W₁ (Function.update w i s₂)
              have hA_ratio : RatioAntiOn A_list.toFinset v Wa Wb := by
                intro w hw_out hw_box j hj t₁ t₂ ht₁ ht₂ ht₁₂
                have hj_mem : j ∈ Λ₁ ∧ j ∉ V.toFinset := by
                  simpa [A_list] using hj
                have hij : j ≠ i := fun h => hj_mem.2 (h ▸ hi)
                have hw_all_box : InUnitBoxOn Λ₁ w := fun z _ => by
                  by_cases hzA : z ∈ A_list.toFinset
                  · exact hw_box z hzA
                  · rw [hw_out z hzA]; exact hv_all_box z
                have hl := hlsm₁ w hw_all_box w (fun _ _ => rfl) hw_all_box
                  j hj_mem.1 i hiΛ₁ hij t₁ t₂ s₁ s₂ ht₁ ht₂ hs₁ hs₂ ht₁₂ hs₁₂
                dsimp only [Wa, Wb]
                linarith
              have hmono := (ratioAntiOn_imp_monotone_ratio A_list v
                (fun _ => hp₁ _) (fun _ => hp₁ _) hA_ratio).2
              let w_hi : Site d → ℝ := fun z => if z ∈ A_list.toFinset then curr₁ z else v z
              have hle_div := hmono v w_hi (fun _ _ => rfl)
                (fun z hz => by simp only [w_hi, hz, ↓reduceIte])
                (fun z _ => hv_all_box z)
                (fun z hz => by simp only [w_hi, hz, ↓reduceIte]; exact hc₁ z)
                (fun z hz => by
                  have hz_mem : z ∈ Λ₁ ∧ z ∉ V.toFinset := by simpa [A_list] using hz
                  simp only [w_hi, hz, ↓reduceIte]
                  rw [hv_out z hz_mem.2]
                  exact hu₂_le_curr₁ z hz_mem.1 hz_mem.2)
              rw [div_le_div_iff₀ (hp₁ _) (hp₁ _)] at hle_div
              have hw_hi_eq : ∀ s : ℝ, W₁ (Function.update w_hi i s) = W₁' (Function.update v i s) := by
                intro s
                dsimp only [W₁']
                refine hdep₁ _ _ fun z hzΛ₁ => ?_
                by_cases hzi : z = i
                · subst hzi; simp [hi]
                · simp only [Function.update_of_ne hzi]
                  by_cases hzV : z ∈ V.toFinset
                  · have hzA : z ∉ A_list.toFinset := by
                      intro hA
                      have hm : z ∈ Λ₁ ∧ z ∉ V.toFinset := by simpa [A_list] using hA
                      exact hm.2 hzV
                    simp only [w_hi, hzV, hzA, ↓reduceIte]
                  · have hzA : z ∈ A_list.toFinset := by
                      rw [List.mem_toFinset, Finset.mem_toList, Finset.mem_filter]
                      exact ⟨hzΛ₁, hzV⟩
                    simp only [w_hi, hzV, hzA, ↓reduceIte]
              rw [hw_hi_eq s₁, hw_hi_eq s₂] at hle_div
              linarith
            have hposA : 0 < W₁ (Function.update v i s₁) * W₁ (Function.update v i s₂) :=
              mul_pos (hp₁ _) (hp₁ _)
            have hm : (W₂ (Function.update v i s₂) * W₁' (Function.update v i s₁)) *
                (W₁ (Function.update v i s₁) * W₁ (Function.update v i s₂)) ≤
                (W₂ (Function.update v i s₁) * W₁' (Function.update v i s₂)) *
                (W₁ (Function.update v i s₁) * W₁ (Function.update v i s₂)) := by
              calc (W₂ (Function.update v i s₂) * W₁' (Function.update v i s₁)) *
                    (W₁ (Function.update v i s₁) * W₁ (Function.update v i s₂))
                  = (W₂ (Function.update v i s₂) * W₁ (Function.update v i s₁)) *
                    (W₁ (Function.update v i s₂) * W₁' (Function.update v i s₁)) := by ring
                _ ≤ (W₂ (Function.update v i s₁) * W₁ (Function.update v i s₂)) *
                    (W₁ (Function.update v i s₁) * W₁' (Function.update v i s₂)) :=
                    mul_le_mul hr1 hr2 (mul_nonneg (hp₁ _).le (hp₁' _).le)
                      (mul_nonneg (hp₂ _).le (hp₁ _).le)
                _ = (W₂ (Function.update v i s₁) * W₁' (Function.update v i s₂)) *
                    (W₁ (Function.update v i s₁) * W₁ (Function.update v i s₂)) := by ring
            exact le_of_mul_le_mul_right hm hposA
          have hfg_mono : MonotoneOnSites V.toFinset u₂ fg :=
            fun v₁ v₂ _ _ _ _ hv => hg_mono (hv y (List.mem_toFinset.mpr List.mem_cons_self))
          exact holley_intList V hV_nodup hW₂ hW₁'_cont hp₂ hp₁' u₂ hratio_V (Or.inr hlsm_V)
            hfg_cont hfg_mono
        exact ih hnodup_xs₂ hsub₂' (Function.update curr₂ y val₂) (Function.update curr₁ y val₁)
          hc₂' hc₁' fun z hzΛ₁ hz_not_xs₂ => by
            by_cases hzy : z = y
            · subst hzy; simp [hval_le]
            · simp only [Function.update_of_ne hzy]
              exact hprev z hzΛ₁ (fun hm => (List.mem_cons.mp hm).elim hzy hz_not_xs₂)
      · -- `y ∉ Λ₁`: only `Λ₂` steps at `y`!
        have hfilt_neg : (y :: xs₂).filter (fun z => decide (z ∈ Λ₁)) =
            xs₂.filter (fun z => decide (z ∈ Λ₁)) := by
          simp [List.filter, decide_eq_false hyΛ₁]
        rw [hfilt_neg]
        dsimp only [seqList]
        exact ih hnodup_xs₂ hsub₂' (Function.update curr₂ y val₂) curr₁ hc₂' hc₁
          fun z hzΛ₁ hz_not_xs₂ => by
            have hzy : z ≠ y := fun h => hyΛ₁ (h ▸ hzΛ₁)
            rw [Function.update_of_ne hzy]
            exact hprev z hzΛ₁ (fun hm => (List.mem_cons.mp hm).elim hzy hz_not_xs₂)

/-- **Lower Subset Quantile Coupling (`cubeSeqSample Λ₁ W₁ q x ≤ cubeSeqSample Λ₂ W₂ q x`)**:
Symmetric version when `W₁` is log-supermodular on `Λ₁` and `W₁ / W₂` is decreasing on `Λ₁`. -/
theorem cubeSeqSample_ge_of_subset_ratio {d : ℕ} {Λ₁ Λ₂ : Finset (Site d)} (hsub : Λ₁ ⊆ Λ₂)
    {W₁ W₂ : (Site d → ℝ) → ℝ}
    (hW₁ : Continuous W₁) (hW₂ : Continuous W₂)
    (hp₁ : ∀ u, 0 < W₁ u) (hp₂ : ∀ u, 0 < W₂ u)
    (hdep₁ : ∀ u v : Site d → ℝ, (∀ z ∈ Λ₁, u z = v z) → W₁ u = W₁ v)
    (hlsm₁ : ∀ u₀ : Site d → ℝ, InUnitBoxOn Λ₁ u₀ → LogSupermodOn Λ₁ W₁ u₀)
    (hratio : ∀ u : Site d → ℝ, InUnitBoxOn Λ₂ u →
      ∀ i ∈ Λ₁, ∀ s₁ s₂ : ℝ, s₁ ∈ Icc (0 : ℝ) 1 → s₂ ∈ Icc (0 : ℝ) 1 → s₁ ≤ s₂ →
        W₁ (Function.update u i s₂) * W₂ (Function.update u i s₁) ≤
          W₁ (Function.update u i s₁) * W₂ (Function.update u i s₂))
    (q : Site d → ℝ) :
    ∀ x ∈ Λ₁, cubeSeqSample Λ₁ W₁ q x ≤ cubeSeqSample Λ₂ W₂ q x := by
  -- Dualize via order-reversing involution `rev u z := 1 - u z`!
  let rev : (Site d → ℝ) → (Site d → ℝ) := fun u z => 1 - u z
  have hrev_cont : Continuous rev := continuous_pi fun z => continuous_const.sub (continuous_apply z)
  have hrev_invol : ∀ u, rev (rev u) = u := fun u => by funext z; dsimp [rev]; ring
  have hrev_upd : ∀ u z s, rev (Function.update u z s) = Function.update (rev u) z (1 - s) := by
    intro u z s; funext w; dsimp [rev]
    by_cases h : w = z
    · subst h; simp
    · simp [h]
  let W₁_rev : (Site d → ℝ) → ℝ := fun u => W₁ (rev u)
  let W₂_rev : (Site d → ℝ) → ℝ := fun u => W₂ (rev u)
  -- Key identity: `invCDF1D (fun s => w (1 - s)) (1 - q) = 1 - invCDF1D w q` for `q ∈ [0, 1]`!
  -- Actually `clamp01 (1 - clamp01 q) = 1 - clamp01 q`, so use `q_rev z := 1 - clamp01 (q z)`!
  let q_rev : Site d → ℝ := fun z => 1 - clamp01 (q z)
  have hinv_rev : ∀ (w : ℝ → ℝ), Continuous w → (∀ s, 0 < w s) → ∀ r : ℝ,
      invCDF1D (fun s => w (1 - s)) (1 - clamp01 r) = 1 - invCDF1D w r := by
    intro w hw hwp r
    have hw' : Continuous (fun s => w (1 - s)) := hw.comp (continuous_const.sub continuous_id)
    have hwp' : ∀ s, 0 < w (1 - s) := fun s => hwp (1 - s)
    set t₀ := invCDF1D w r
    have ht₀ : t₀ ∈ Icc (0 : ℝ) 1 := invCDF1D_mem_Icc hw hwp r
    have h1t₀ : 1 - t₀ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht₀.2], by linarith [ht₀.1]⟩
    have hcdf_flip : ∀ t ∈ Icc (0 : ℝ) 1, cdf1D (fun s => w (1 - s)) (1 - t) = 1 - cdf1D w t := by
      intro t ht
      have h1t : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      unfold cdf1D
      rw [clamp01_eq_of_mem h1t, clamp01_eq_of_mem ht]
      have hsub1 : ∫ s in (0 : ℝ)..(1 - t), w (1 - s) = ∫ u in t..1, w u := by
        have hc := intervalIntegral.integral_comp_sub_left (fun u => w u) (1 : ℝ) (a := 0) (b := 1 - t)
        simp only [sub_zero, sub_sub_cancel] at hc
        exact hc
      have hsub2 : ∫ s in (0 : ℝ)..1, w (1 - s) = ∫ u in (0 : ℝ)..1, w u := by
        have hc := intervalIntegral.integral_comp_sub_left (fun u => w u) (1 : ℝ) (a := 0) (b := 1)
        simp only [sub_zero, sub_self] at hc
        exact hc
      rw [hsub1, hsub2]
      have hZ : 0 < ∫ u in (0 : ℝ)..1, w u := by
        rw [← integral_u01_eq_intervalIntegral w]; exact integral_u01_pos hw hwp
      have hadd : (∫ u in (0 : ℝ)..t, w u) + (∫ u in t..1, w u) = ∫ u in (0 : ℝ)..1, w u :=
        intervalIntegral.integral_add_adjacent_intervals
          (hw.intervalIntegrable (μ := volume) 0 t) (hw.intervalIntegrable (μ := volume) t 1)
      have hdiff : ∫ u in t..1, w u = (∫ u in (0 : ℝ)..1, w u) - (∫ u in (0 : ℝ)..t, w u) := by
        linarith
      rw [hdiff, sub_div, div_self hZ.ne']
    apply (strictMonoOn_cdf1D hw' hwp').injOn
      (invCDF1D_mem_Icc hw' hwp' _) h1t₀
    rw [cdf1D_invCDF1D hw' hwp', hcdf_flip t₀ ht₀, cdf1D_invCDF1D hw hwp,
      clamp01_eq_of_mem ⟨by linarith [(clamp01_mem_Icc r).2], by linarith [(clamp01_mem_Icc r).1]⟩]
  have hint_rev : ∀ (xs : List (Site d)) {W : (Site d → ℝ) → ℝ}, Continuous W →
      ∀ curr : Site d → ℝ,
        intList xs (fun u => W (rev u)) curr = intList xs W (rev curr) := by
    intro xs
    induction xs with
    | nil => intro _ _ _; rfl
    | cons z xs ih =>
        intro W hW curr
        dsimp only [intList]
        have hstep : ∀ s : ℝ,
            intList xs (fun u => W (rev u)) (Function.update curr z s) =
              intList xs W (Function.update (rev curr) z (1 - s)) := by
          intro s
          rw [ih hW (Function.update curr z s), hrev_upd]
        simp_rw [hstep]
        rw [integral_u01_eq_intervalIntegral, integral_u01_eq_intervalIntegral]
        have hc := intervalIntegral.integral_comp_sub_left
          (fun u => intList xs W (Function.update (rev curr) z u)) (1 : ℝ) (a := 0) (b := 1)
        simpa using hc
  have hseq_rev : ∀ (xs : List (Site d)) {W : (Site d → ℝ) → ℝ},
      Continuous W → (∀ u, 0 < W u) → ∀ curr : Site d → ℝ,
        seqList xs (fun u => W (rev u)) q_rev curr = rev (seqList xs W q (rev curr)) := by
    intro xs
    induction xs with
    | nil => intro _ _ _ curr; exact (hrev_invol curr).symm
    | cons z xs ih =>
        intro W hW hpos curr
        dsimp only [seqList]
        have hw_eq : (fun s => intList xs (fun u => W (rev u)) (Function.update curr z s)) =
            fun s => intList xs W (Function.update (rev curr) z (1 - s)) := by
          funext s; rw [hint_rev xs hW, hrev_upd]
        rw [hw_eq]
        have hw_c : Continuous (fun s => intList xs W (Function.update (rev curr) z s)) :=
          (continuous_intList xs hW).comp
            ((continuous_update_pair z).comp
              ((continuous_const (y := rev curr)).prodMk continuous_id))
        have hw_p : ∀ s, 0 < intList xs W (Function.update (rev curr) z s) :=
          fun s => intList_pos xs hW hpos _
        dsimp only [q_rev]
        rw [hinv_rev _ hw_c hw_p (q z), ih hW hpos, hrev_upd, sub_sub_cancel]
  intro x hx
  let W₂_loc : (Site d → ℝ) → ℝ := fun u => W₂ (fun z => if z ∈ Λ₂ then u z else 0)
  have hW₂_loc_cont : Continuous W₂_loc := by
    refine hW₂.comp (continuous_pi fun z => ?_)
    by_cases hz : z ∈ Λ₂
    · simp only [hz, ↓reduceIte]; exact continuous_apply z
    · simp only [hz, ↓reduceIte]; exact continuous_const
  have hseq_loc : ∀ (xs : List (Site d)) {F₁ F₂ : (Site d → ℝ) → ℝ},
      Continuous F₁ → Continuous F₂ →
      ∀ (r c₁ c₂ : Site d → ℝ),
        (∀ u v : Site d → ℝ,
          (∀ z ∉ xs, u z = c₁ z) → (∀ z ∉ xs, v z = c₂ z) →
          (∀ z ∈ xs, u z = v z) → F₁ u = F₂ v) →
        ∀ w ∈ xs, seqList xs F₁ r c₁ w = seqList xs F₂ r c₂ w := by
    intro xs
    induction xs with
    | nil => intro _ _ _ _ _ _ _ _ _ hw; nomatch hw
    | cons z xs ih =>
        intro F₁ F₂ hF₁ hF₂ r c₁ c₂ hEq w hw
        dsimp only [seqList]
        have hw_fn : (fun s => intList xs F₁ (Function.update c₁ z s)) =
            (fun s => intList xs F₂ (Function.update c₂ z s)) := by
          funext s
          refine intList_congr xs hF₁ hF₂ _ _ fun v₁ v₂ hv₁ hv₂ hsame _ =>
            hEq v₁ v₂ (fun a ha => ?_) (fun a ha => ?_) (fun a ha => ?_)
          · have haz : a ≠ z := fun h => ha (List.mem_cons.mpr (Or.inl h))
            have haxs : a ∉ xs := fun h => ha (List.mem_cons.mpr (Or.inr h))
            rw [hv₁ a haxs, Function.update_of_ne haz]
          · have haz : a ≠ z := fun h => ha (List.mem_cons.mpr (Or.inl h))
            have haxs : a ∉ xs := fun h => ha (List.mem_cons.mpr (Or.inr h))
            rw [hv₂ a haxs, Function.update_of_ne haz]
          · by_cases haxs : a ∈ xs
            · exact hsame a haxs
            · rcases List.mem_cons.mp ha with rfl | hm
              · rw [hv₁ a haxs, hv₂ a haxs, Function.update_self, Function.update_self]
              · exact absurd hm haxs
        rw [hw_fn]
        set val := invCDF1D (fun s => intList xs F₂ (Function.update c₂ z s)) (r z)
        by_cases hwxs : w ∈ xs
        · refine ih hF₁ hF₂ r (Function.update c₁ z val) (Function.update c₂ z val)
            (fun v₁ v₂ hv₁ hv₂ hsame => hEq v₁ v₂
              (fun a ha => ?_) (fun a ha => ?_) (fun a ha => ?_)) w hwxs
          · have haz : a ≠ z := fun h => ha (List.mem_cons.mpr (Or.inl h))
            have haxs : a ∉ xs := fun h => ha (List.mem_cons.mpr (Or.inr h))
            rw [hv₁ a haxs, Function.update_of_ne haz]
          · have haz : a ≠ z := fun h => ha (List.mem_cons.mpr (Or.inl h))
            have haxs : a ∉ xs := fun h => ha (List.mem_cons.mpr (Or.inr h))
            rw [hv₂ a haxs, Function.update_of_ne haz]
          · by_cases haxs : a ∈ xs
            · exact hsame a haxs
            · rcases List.mem_cons.mp ha with rfl | hm
              · rw [hv₁ a haxs, hv₂ a haxs, Function.update_self, Function.update_self]
              · exact absurd hm haxs
        · rcases List.mem_cons.mp hw with rfl | hm
          · rw [seqList_off xs F₁ r _ hwxs, seqList_off xs F₂ r _ hwxs,
              Function.update_self, Function.update_self]
          · exact absurd hm hwxs
  let W₂_loc_rev : (Site d → ℝ) → ℝ := fun u => W₂_loc (rev u)
  have h1_eq : cubeSeqSample Λ₁ W₁_rev q_rev x = 1 - cubeSeqSample Λ₁ W₁ q x := by
    unfold cubeSeqSample
    have hc : seqList (sortedSites Λ₁) W₁_rev q_rev (fun _ => 0) x =
        seqList (sortedSites Λ₁) W₁_rev q_rev (rev (fun _ => 0)) x :=
      hseq_loc (sortedSites Λ₁) (hW₁.comp hrev_cont) (hW₁.comp hrev_cont)
        q_rev (fun _ => 0) (rev (fun _ => 0))
        (fun u v _ _ hsame => hdep₁ (rev u) (rev v) fun z hz =>
          congrArg (1 - ·) (hsame z (mem_sortedSites.mpr hz)))
        x (mem_sortedSites.mpr hx)
    rw [hc]
    dsimp only [W₁_rev]
    rw [congrFun (hseq_rev (sortedSites Λ₁) hW₁ hp₁ (rev (fun _ => 0))) x, hrev_invol]
  have h2_loc : cubeSeqSample Λ₂ W₂ q x = cubeSeqSample Λ₂ W₂_loc q x := by
    unfold cubeSeqSample
    exact hseq_loc (sortedSites Λ₂) hW₂ hW₂_loc_cont
      q (fun _ => 0) (fun _ => 0)
      (fun u v hu _ hsame => by
        dsimp only [W₂_loc]
        refine congrArg W₂ (funext fun z => ?_)
        by_cases hz : z ∈ Λ₂
        · simp only [hz, ↓reduceIte]; exact hsame z (mem_sortedSites.mpr hz)
        · simp only [hz, ↓reduceIte]; exact (hu z (fun h => hz (mem_sortedSites.mp h))).symm.symm)
      x (mem_sortedSites.mpr (hsub hx))
  have h2_eq : cubeSeqSample Λ₂ W₂_loc_rev q_rev x = 1 - cubeSeqSample Λ₂ W₂_loc q x := by
    unfold cubeSeqSample
    have hc : seqList (sortedSites Λ₂) W₂_loc_rev q_rev (fun _ => 0) x =
        seqList (sortedSites Λ₂) W₂_loc_rev q_rev (rev (fun _ => 0)) x :=
      hseq_loc (sortedSites Λ₂) (hW₂_loc_cont.comp hrev_cont) (hW₂_loc_cont.comp hrev_cont)
        q_rev (fun _ => 0) (rev (fun _ => 0))
        (fun u v _ _ hsame => by
          dsimp only [W₂_loc_rev, W₂_loc]
          refine congrArg W₂ (funext fun z => ?_)
          by_cases hz : z ∈ Λ₂
          · simp only [hz, ↓reduceIte]
            exact congrArg (1 - ·) (hsame z (mem_sortedSites.mpr hz))
          · simp only [hz, ↓reduceIte])
        x (mem_sortedSites.mpr (hsub hx))
    rw [hc]
    dsimp only [W₂_loc_rev]
    rw [congrFun (hseq_rev (sortedSites Λ₂) hW₂_loc_cont (fun _ => hp₂ _) (rev (fun _ => 0))) x,
      hrev_invol]
  have hle_loc := cubeSeqSample_le_of_subset_ratio hsub
    (W₁ := W₁_rev) (W₂ := W₂_loc_rev)
    (hW₁.comp hrev_cont) (hW₂_loc_cont.comp hrev_cont)
    (fun u => hp₁ (rev u)) (fun _ => hp₂ _)
    (fun u v huv => hdep₁ (rev u) (rev v) fun z hz => congrArg (1 - ·) (huv z hz))
    (fun u₀ hu₀ u hu_out hu_box a ha b hb hab s₁ s₂ t₁ t₂ hs₁ hs₂ ht₁ ht₂ hs₁₂ ht₁₂ => by
      have hrev_box : ∀ {w : Site d → ℝ}, InUnitBoxOn Λ₁ w → InUnitBoxOn Λ₁ (rev w) :=
        fun hw z hz => ⟨by linarith [(hw z hz).2], by linarith [(hw z hz).1]⟩
      have hs1' : 1 - s₂ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs₂.2], by linarith [hs₂.1]⟩
      have hs2' : 1 - s₁ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs₁.2], by linarith [hs₁.1]⟩
      have ht1' : 1 - t₂ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩
      have ht2' : 1 - t₁ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩
      dsimp only [W₁_rev]
      rw [hrev_upd, hrev_upd, hrev_upd, hrev_upd, hrev_upd, hrev_upd, hrev_upd, hrev_upd]
      have hl := hlsm₁ (rev u₀) (hrev_box hu₀) (rev u)
        (fun z hz => congrArg (1 - ·) (hu_out z hz)) (hrev_box hu_box)
        a ha b hb hab (1 - s₂) (1 - s₁) (1 - t₂) (1 - t₁)
        hs1' hs2' ht1' ht2' (by linarith) (by linarith)
      linarith)
    (fun u hu_box i hi s₁ s₂ hs₁ hs₂ hs₁₂ => by
      let u_cl : Site d → ℝ := fun z => if z ∈ Λ₂ then (rev u) z else 0
      have hu_cl_box : InUnitBoxOn Λ₂ u_cl := fun z hz => by
        simp only [u_cl, hz, ↓reduceIte]
        exact ⟨by linarith [(hu_box z hz).2], by linarith [(hu_box z hz).1]⟩
      have hs1' : 1 - s₂ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs₂.2], by linarith [hs₂.1]⟩
      have hs2' : 1 - s₁ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs₁.2], by linarith [hs₁.1]⟩
      have hr := hratio u_cl hu_cl_box i hi (1 - s₂) (1 - s₁) hs1' hs2' (by linarith)
      have h1 : ∀ s : ℝ, W₂_loc_rev (Function.update u i s) =
          W₂ (Function.update u_cl i (1 - s)) := by
        intro s; dsimp only [W₂_loc_rev, W₂_loc]
        congr 1; funext z
        rw [hrev_upd]
        by_cases hzi : z = i
        · subst hzi; simp [hsub hi]
        · simp [u_cl, hzi]
      have h2 : ∀ s : ℝ, W₁_rev (Function.update u i s) =
          W₁ (Function.update u_cl i (1 - s)) := by
        intro s; dsimp only [W₁_rev]
        rw [hrev_upd]
        refine hdep₁ _ _ fun z hz => ?_
        by_cases hzi : z = i
        · subst hzi; simp
        · simp [u_cl, hzi, hsub hz]
      rw [h1 s₂, h1 s₁, h2 s₂, h2 s₁]
      linarith)
    q_rev x hx
  rw [h2_eq, h1_eq, ← h2_loc] at hle_loc
  linarith

/-! ### Part 4: Discrete Boolean FKG/Holley and Sequential Sign Sampler (`cubeSignSample`) -/

/-- Iterated Boolean sum along an ordered site list `xs`. -/
def sumListBool {d : ℕ} : List (Site d) → ((Site d → Bool) → ℝ) → (Site d → Bool) → ℝ
  | [], W, curr => W curr
  | x :: xs, W, curr =>
      sumListBool xs W (Function.update curr x false) +
        sumListBool xs W (Function.update curr x true)

lemma continuous_sumListBool_param {d : ℕ} {Θ : Type*} [TopologicalSpace Θ]
    (xs : List (Site d)) {W : Θ → (Site d → Bool) → ℝ}
    (hW : ∀ σ, Continuous (fun θ => W θ σ)) (curr : Site d → Bool) :
    Continuous (fun θ => sumListBool xs (W θ) curr) := by
  induction xs generalizing curr with
  | nil => exact hW curr
  | cons x xs ih =>
      dsimp only [sumListBool]
      exact (ih (Function.update curr x false)).add (ih (Function.update curr x true))

lemma continuousAt_sumListBool_param {d : ℕ} {Θ : Type*} [TopologicalSpace Θ]
    (xs : List (Site d)) {W : Θ → (Site d → Bool) → ℝ} {θ₀ : Θ}
    (hW : ∀ σ, ContinuousAt (fun θ => W θ σ) θ₀) (curr : Site d → Bool) :
    ContinuousAt (fun θ => sumListBool xs (W θ) curr) θ₀ := by
  induction xs generalizing curr with
  | nil => exact hW curr
  | cons x xs ih =>
      dsimp only [sumListBool]
      exact (ih (Function.update curr x false)).add (ih (Function.update curr x true))

lemma measurable_sumListBool_param {d : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (xs : List (Site d)) {W : Θ → (Site d → Bool) → ℝ}
    (hW : ∀ σ, Measurable (fun θ => W θ σ)) (curr : Site d → Bool) :
    Measurable (fun θ => sumListBool xs (W θ) curr) := by
  induction xs generalizing curr with
  | nil => exact hW curr
  | cons x xs ih =>
      dsimp only [sumListBool]
      exact (ih (Function.update curr x false)).add (ih (Function.update curr x true))

lemma sumListBool_pos {d : ℕ} (xs : List (Site d))
    {W : (Site d → Bool) → ℝ} (hpos : ∀ σ, 0 < W σ) (curr : Site d → Bool) :
    0 < sumListBool xs W curr := by
  induction xs generalizing curr with
  | nil => exact hpos curr
  | cons x xs ih =>
      dsimp only [sumListBool]
      exact add_pos (ih _) (ih _)

lemma sumListBool_mono {d : ℕ} (xs : List (Site d))
    {F₁ F₂ : (Site d → Bool) → ℝ} (curr : Site d → Bool)
    (hle : ∀ σ, (∀ z ∉ xs, σ z = curr z) → F₁ σ ≤ F₂ σ) :
    sumListBool xs F₁ curr ≤ sumListBool xs F₂ curr := by
  induction xs generalizing curr with
  | nil => exact hle curr (fun z _ => rfl)
  | cons x xs ih =>
      dsimp only [sumListBool]
      refine add_le_add (ih _ fun σ hσ => hle σ fun z hz => ?_)
        (ih _ fun σ hσ => hle σ fun z hz => ?_)
      · have hzx : z ≠ x := fun h => hz (List.mem_cons.mpr (Or.inl h))
        have hzxs : z ∉ xs := fun h => hz (List.mem_cons.mpr (Or.inr h))
        rw [hσ z hzxs, Function.update_of_ne hzx]
      · have hzx : z ≠ x := fun h => hz (List.mem_cons.mpr (Or.inl h))
        have hzxs : z ∉ xs := fun h => hz (List.mem_cons.mpr (Or.inr h))
        rw [hσ z hzxs, Function.update_of_ne hzx]

lemma sumListBool_congr {d : ℕ} (xs : List (Site d))
    {F₁ F₂ : (Site d → Bool) → ℝ} (c₁ c₂ : Site d → Bool)
    (heq : ∀ σ₁ σ₂, (∀ z ∉ xs, σ₁ z = c₁ z) → (∀ z ∉ xs, σ₂ z = c₂ z) →
      (∀ z ∈ xs, σ₁ z = σ₂ z) → F₁ σ₁ = F₂ σ₂) :
    sumListBool xs F₁ c₁ = sumListBool xs F₂ c₂ := by
  induction xs generalizing c₁ c₂ with
  | nil => exact heq c₁ c₂ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ h => nomatch h)
  | cons x xs ih =>
      dsimp only [sumListBool]
      have hstep : ∀ b : Bool,
          sumListBool xs F₁ (Function.update c₁ x b) =
            sumListBool xs F₂ (Function.update c₂ x b) := by
        intro b
        refine ih _ _ fun σ₁ σ₂ h1 h2 hsame => heq σ₁ σ₂
          (fun z hz => ?_) (fun z hz => ?_) (fun z hz => ?_)
        · have hzx : z ≠ x := fun h => hz (List.mem_cons.mpr (Or.inl h))
          have hzxs : z ∉ xs := fun h => hz (List.mem_cons.mpr (Or.inr h))
          rw [h1 z hzxs, Function.update_of_ne hzx]
        · have hzx : z ≠ x := fun h => hz (List.mem_cons.mpr (Or.inl h))
          have hzxs : z ∉ xs := fun h => hz (List.mem_cons.mpr (Or.inr h))
          rw [h2 z hzxs, Function.update_of_ne hzx]
        · rcases List.mem_cons.mp hz with hEq | hmem
          · subst z
            by_cases hmem' : x ∈ xs
            · exact hsame x hmem'
            · rw [h1 x hmem', h2 x hmem', Function.update_self, Function.update_self]
          · exact hsame z hmem
      rw [hstep false, hstep true]

lemma sumListBool_const_mul {d : ℕ} (xs : List (Site d)) (c : ℝ)
    (F : (Site d → Bool) → ℝ) (curr : Site d → Bool) :
    sumListBool xs (fun σ => c * F σ) curr = c * sumListBool xs F curr := by
  induction xs generalizing curr with
  | nil => rfl
  | cons x xs ih =>
      dsimp only [sumListBool]
      rw [ih, ih, mul_add]

lemma sumListBool_mul_indep {d : ℕ} (xs : List (Site d))
    {W g : (Site d → Bool) → ℝ} (curr : Site d → Bool)
    (hg : ∀ σ, (∀ z ∉ xs, σ z = curr z) → g σ = g curr) :
    sumListBool xs (fun σ => W σ * g σ) curr = sumListBool xs W curr * g curr := by
  have hc : sumListBool xs (fun σ => W σ * g σ) curr =
      sumListBool xs (fun σ => g curr * W σ) curr :=
    sumListBool_congr xs curr curr fun σ₁ σ₂ h1 _ hsame => by
      have hEq : σ₁ = σ₂ := funext fun z => by
        by_cases hz : z ∈ xs
        · exact hsame z hz
        · rw [h1 z hz, ‹∀ z ∉ xs, σ₂ z = curr z› z hz]
      rw [← hEq, hg σ₁ h1, mul_comm]
  rw [hc, sumListBool_const_mul, mul_comm]

lemma sumListBool_append {d : ℕ} (xs ys : List (Site d))
    (W : (Site d → Bool) → ℝ) (curr : Site d → Bool) :
    sumListBool (xs ++ ys) W curr = sumListBool xs (sumListBool ys W) curr := by
  induction xs generalizing curr with
  | nil => rfl
  | cons x xs ih =>
      dsimp only [List.cons_append, sumListBool]
      rw [ih, ih]

lemma sumListBool_perm {d : ℕ} {xs ys : List (Site d)} (hp : xs.Perm ys)
    (F : (Site d → Bool) → ℝ) (curr : Site d → Bool) :
    sumListBool xs F curr = sumListBool ys F curr := by
  induction hp generalizing curr with
  | nil => rfl
  | cons x _ ih =>
      dsimp only [sumListBool]
      rw [ih, ih]
  | swap x y zs =>
      by_cases hxy : x = y
      · subst hxy; rfl
      · dsimp only [sumListBool]
        have hcomm : ∀ b₁ b₂ : Bool,
            Function.update (Function.update curr y b₁) x b₂ =
              Function.update (Function.update curr x b₂) y b₁ :=
          fun b₁ b₂ => Function.update_comm (Ne.symm hxy) b₁ b₂ curr
        rw [hcomm false false, hcomm false true, hcomm true false, hcomm true true]
        ring
  | trans _ _ ih₁ ih₂ =>
      exact (ih₁ curr).trans (ih₂ curr)

/-- `sumListBool` over a duplicate-free list `xs` representing `S : Finset (Site d)` equals the
finite sum over all configurations `σ : S → Bool`. -/
lemma sumListBool_eq_sum_finset {d : ℕ} (xs : List (Site d)) (hnodup : xs.Nodup)
    (S : Finset (Site d)) (hS : ∀ z, z ∈ S ↔ z ∈ xs)
    (F : (Site d → Bool) → ℝ) (curr : Site d → Bool) :
    sumListBool xs F curr =
      ∑ σ : S → Bool, F (fun z => if hz : z ∈ S then σ ⟨z, hz⟩ else curr z) := by
  induction xs generalizing S curr with
  | nil =>
      have hS_empty : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz =>
        nomatch (hS z).mp hz
      subst hS_empty
      dsimp only [sumListBool]
      have huniv : (Finset.univ : Finset ((∅ : Finset (Site d)) → Bool)) =
          {fun y => nomatch y.2} := by
        ext σ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        funext y; nomatch y.2
      change F curr = ∑ σ ∈ (Finset.univ : Finset ((∅ : Finset (Site d)) → Bool)),
        F (fun z => if hz : z ∈ (∅ : Finset (Site d)) then σ ⟨z, hz⟩ else curr z)
      rw [huniv, Finset.sum_singleton]
      exact congrArg F (funext fun z => by simp)
  | cons x xs ih =>
      rcases List.nodup_cons.mp hnodup with ⟨hx_not_xs, hnodup_xs⟩
      have hxS : x ∈ S := (hS x).mpr List.mem_cons_self
      let S' : Finset (Site d) := S.erase x
      have hS' : ∀ z, z ∈ S' ↔ z ∈ xs := by
        intro z
        rw [Finset.mem_erase, hS z, List.mem_cons]
        exact ⟨fun ⟨hne, h⟩ => h.resolve_left hne,
          fun h => ⟨fun hEq => hx_not_xs (hEq ▸ h), Or.inr h⟩⟩
      dsimp only [sumListBool]
      rw [ih hnodup_xs S' hS' (Function.update curr x false),
        ih hnodup_xs S' hS' (Function.update curr x true)]
      let e : Bool × (S' → Bool) ≃ (S → Bool) :=
        { toFun := fun p y =>
            if hy : y.1 = x then p.1 else p.2 ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩
          invFun := fun σ => (σ ⟨x, hxS⟩, fun y => σ ⟨y.1, Finset.mem_of_mem_erase y.2⟩)
          left_inv := fun ⟨b, τ⟩ => by
            ext
            · simp
            · rename_i y
              have hne : y.1 ≠ x := (Finset.mem_erase.mp y.2).1
              simp [hne]
          right_inv := fun σ => by
            ext y
            by_cases hy : y.1 = x
            · have heq : y = ⟨x, hxS⟩ := Subtype.ext hy
              subst heq; simp
            · simp [hy] }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun τ _ => ?_
        congr 1; funext z
        by_cases hzx : z = x
        · subst hzx
          have hnS' : z ∉ S' := Finset.notMem_erase z S
          simp [e, hxS, hnS']
        · by_cases hzS : z ∈ S
          · have hzS' : z ∈ S' := Finset.mem_erase.mpr ⟨hzx, hzS⟩
            simp [e, hzS, hzS', hzx]
          · have hzS' : z ∉ S' := fun h => hzS (Finset.mem_of_mem_erase h)
            simp [hzS, hzS', hzx]
      · refine Finset.sum_congr rfl fun τ _ => ?_
        congr 1; funext z
        by_cases hzx : z = x
        · subst hzx
          have hnS' : z ∉ S' := Finset.notMem_erase z S
          simp [e, hxS, hnS']
        · by_cases hzS : z ∈ S
          · have hzS' : z ∈ S' := Finset.mem_erase.mpr ⟨hzx, hzS⟩
            simp [e, hzS, hzS', hzx]
          · have hzS' : z ∉ S' := fun h => hzS (Finset.mem_of_mem_erase h)
            simp [hzS, hzS', hzx]

/-- Shift a Boolean field by `z`: `(shiftBoolField z σ) y = σ (y + z)`. -/
def shiftBoolField {d : ℕ} (z : Site d) (σ : Site d → Bool) : Site d → Bool :=
  fun y => σ (y + z)

lemma shiftBoolField_update {d : ℕ} (z : Site d) (σ : Site d → Bool) (x : Site d) (b : Bool) :
    Function.update (shiftBoolField z σ) x b = shiftBoolField z (Function.update σ (x + z) b) := by
  funext y
  by_cases hyx : y = x
  · subst hyx; simp [shiftBoolField]
  · have hyz : y + z ≠ x + z := fun h => hyx (add_right_cancel h)
    simp [shiftBoolField, hyx, hyz]

lemma sumListBool_shift {d : ℕ} (xs : List (Site d)) (z : Site d)
    (W : (Site d → Bool) → ℝ) (curr : Site d → Bool) :
    sumListBool (xs.map (· + z)) W curr =
      sumListBool xs (fun σ => W (shiftBoolField (-z) σ)) (shiftBoolField z curr) := by
  induction xs generalizing curr with
  | nil =>
      simp only [List.map, sumListBool]
      congr 1; funext y; simp [shiftBoolField]
  | cons x xs ih =>
      simp only [List.map, sumListBool]
      rw [ih (Function.update curr (x + z) false), ih (Function.update curr (x + z) true),
        shiftBoolField_update, shiftBoolField_update]

/-! #### Discrete Boolean FKG and Holley Inequalities -/

private lemma foldr_update_of_mem {α β : Type*} [DecidableEq α]
    (zs : List α) (g : α → β) (w : α → β) {z : α} (hz : z ∈ zs) :
    zs.foldr (fun a acc => Function.update acc a (g a)) w z = g z := by
  induction zs with
  | nil => nomatch hz
  | cons a as ih =>
      simp only [List.foldr_cons]
      by_cases hza : z = a
      · subst hza; simp
      · rw [Function.update_of_ne hza]
        exact ih ((List.mem_cons.mp hz).resolve_left hza)

private lemma foldr_update_of_notMem {α β : Type*} [DecidableEq α]
    (zs : List α) (g : α → β) (w : α → β) {z : α} (hz : z ∉ zs) :
    zs.foldr (fun a acc => Function.update acc a (g a)) w z = w z := by
  induction zs with
  | nil => rfl
  | cons a as ih =>
      have hza : z ≠ a := fun h => hz (List.mem_cons.mpr (Or.inl h))
      have hnas : z ∉ as := fun h => hz (List.mem_cons.mpr (Or.inr h))
      simp only [List.foldr_cons, Function.update_of_ne hza]
      exact ih hnas

/-- Coordinatewise monotonicity of `f : (Site d → Bool) → ℝ` on `S`. -/
def MonotoneBoolOn {d : ℕ} (S : Finset (Site d)) (σ₀ : Site d → Bool)
    (f : (Site d → Bool) → ℝ) : Prop :=
  ∀ σ₁ σ₂, (∀ z ∉ S, σ₁ z = σ₀ z) → (∀ z ∉ S, σ₂ z = σ₀ z) →
    (∀ z ∈ S, σ₁ z ≤ σ₂ z) → f σ₁ ≤ f σ₂

/-- Two-site Boolean log-supermodularity of `W` on `S`. -/
def LogSupermodBoolOn {d : ℕ} (S : Finset (Site d))
    (W : (Site d → Bool) → ℝ) (σ₀ : Site d → Bool) : Prop :=
  ∀ σ, (∀ z ∉ S, σ z = σ₀ z) →
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      W (Function.update (Function.update σ a false) b true) *
        W (Function.update (Function.update σ a true) b false) ≤
      W (Function.update (Function.update σ a false) b false) *
        W (Function.update (Function.update σ a true) b true)

/-- Single-site Boolean likelihood-ratio domination `W₁ ≤_lr W₂` on `S`. -/
def RatioAntiBoolOn {d : ℕ} (S : Finset (Site d)) (σ₀ : Site d → Bool)
    (W₁ W₂ : (Site d → Bool) → ℝ) : Prop :=
  ∀ σ, (∀ z ∉ S, σ z = σ₀ z) →
    ∀ i ∈ S,
      W₁ (Function.update σ i true) * W₂ (Function.update σ i false) ≤
        W₁ (Function.update σ i false) * W₂ (Function.update σ i true)

private lemma ratioAntiBoolOn_imp_monotone_ratio {d : ℕ} (xs : List (Site d))
    (σ₀ : Site d → Bool) {W₁ W₂ : (Site d → Bool) → ℝ}
    (hp₁ : ∀ σ, 0 < W₁ σ) (hp₂ : ∀ σ, 0 < W₂ σ)
    (hratio : RatioAntiBoolOn xs.toFinset σ₀ W₁ W₂) :
    MonotoneBoolOn xs.toFinset σ₀ (fun σ => -(W₁ σ / W₂ σ)) ∧
      MonotoneBoolOn xs.toFinset σ₀ (fun σ => W₂ σ / W₁ σ) := by
  have hmul_all : ∀ σ₁ σ₂,
      (∀ z ∉ xs.toFinset, σ₁ z = σ₀ z) → (∀ z ∉ xs.toFinset, σ₂ z = σ₀ z) →
      (∀ z ∈ xs.toFinset, σ₁ z ≤ σ₂ z) →
      W₁ σ₂ * W₂ σ₁ ≤ W₁ σ₁ * W₂ σ₂ := by
    intro σ₁ σ₂ h1 h2 hle
    have htele : ∀ (ys : List (Site d)), (∀ z ∈ ys, z ∈ xs.toFinset) →
        ∀ (w : Site d → Bool), (∀ z ∉ xs.toFinset, w z = σ₀ z) →
        (∀ z ∈ ys, w z ≤ σ₂ z) →
        let w' := ys.foldr (fun y acc => Function.update acc y (σ₂ y)) w
        W₁ w' * W₂ w ≤ W₁ w * W₂ w' := by
      intro ys
      induction ys with
      | nil =>
          intro _ w _ _
          dsimp only [List.foldr_nil]
          linarith [mul_comm (W₁ w) (W₂ w)]
      | cons y ys ih =>
          intro hys_sub w hw₀ hwv
          let w₁ := ys.foldr (fun z acc => Function.update acc z (σ₂ z)) w
          have hy_mem : y ∈ xs.toFinset := hys_sub y List.mem_cons_self
          have hw₁_out : ∀ z ∉ xs.toFinset, w₁ z = σ₀ z := by
            intro z hz
            have hnot_ys : z ∉ ys := fun hm =>
              hz (hys_sub z (List.mem_cons_of_mem y hm))
            dsimp only [w₁]
            rw [foldr_update_of_notMem ys σ₂ w hnot_ys, hw₀ z hz]
          have hstep1 := ih (fun z hz => hys_sub z (List.mem_cons_of_mem y hz))
            w hw₀ (fun z hz => hwv z (List.mem_cons_of_mem y hz))
          dsimp only at hstep1
          change W₁ w₁ * W₂ w ≤ W₁ w * W₂ w₁ at hstep1
          let w₂ := Function.update w₁ y (σ₂ y)
          have hstep2 : W₁ w₂ * W₂ w₁ ≤ W₁ w₁ * W₂ w₂ := by
            by_cases hy_ys : y ∈ ys
            · have hwy : w₁ y = σ₂ y := foldr_update_of_mem ys σ₂ w hy_ys
              have hw₂_eq : w₂ = w₁ := by
                dsimp only [w₂]; rw [← hwy, Function.update_eq_self]
              rw [hw₂_eq]
            · have hwy : w₁ y = w y := foldr_update_of_notMem ys σ₂ w hy_ys
              have hle_y : w₁ y ≤ σ₂ y := by
                rw [hwy]; exact hwv y List.mem_cons_self
              have hupd_self : Function.update w₁ y (w₁ y) = w₁ := Function.update_eq_self y w₁
              cases hw1y : w₁ y <;> cases hs2y : σ₂ y
              · have heq : w₂ = w₁ := by
                  dsimp only [w₂]; rw [hs2y, ← hw1y, hupd_self]
                rw [heq]
              · have hr := hratio w₁ hw₁_out y hy_mem
                have huf : Function.update w₁ y false = w₁ := by rw [← hw1y, hupd_self]
                have hut : Function.update w₁ y true = w₂ := by dsimp only [w₂]; rw [hs2y]
                rw [huf, hut] at hr
                exact hr
              · rw [hw1y, hs2y] at hle_y
                nomatch hle_y
              · have heq : w₂ = w₁ := by
                  dsimp only [w₂]; rw [hs2y, ← hw1y, hupd_self]
                rw [heq]
          have hm1 := mul_le_mul_of_nonneg_right hstep2 (hp₂ w).le
          have hm2 := mul_le_mul_of_nonneg_left hstep1 (hp₂ w₂).le
          have hcomb : (W₁ w₂ * W₂ w) * W₂ w₁ ≤ (W₁ w * W₂ w₂) * W₂ w₁ := by
            nlinarith
          exact le_of_mul_le_mul_right hcomb (hp₂ w₁)
    have hfold_eq : xs.foldr (fun y acc => Function.update acc y (σ₂ y)) σ₁ = σ₂ := by
      funext z
      by_cases hz : z ∈ xs.toFinset
      · exact foldr_update_of_mem xs σ₂ σ₁ (List.mem_toFinset.mp hz)
      · have hnot : z ∉ xs := fun h => hz (List.mem_toFinset.mpr h)
        rw [foldr_update_of_notMem xs σ₂ σ₁ hnot, h1 z hz, h2 z hz]
    have hres := htele xs (fun z hz => List.mem_toFinset.mpr hz) σ₁ h1
      (fun z hz => hle z (List.mem_toFinset.mpr hz))
    dsimp only at hres
    rwa [hfold_eq] at hres
  refine ⟨fun σ₁ σ₂ h1 h2 hle => ?_, fun σ₁ σ₂ h1 h2 hle => ?_⟩
  · refine neg_le_neg ?_
    rw [div_le_div_iff₀ (hp₂ σ₂) (hp₂ σ₁)]
    exact hmul_all σ₁ σ₂ h1 h2 hle
  · rw [div_le_div_iff₀ (hp₁ σ₁) (hp₁ σ₂)]
    linarith [hmul_all σ₁ σ₂ h1 h2 hle]

/-- **Discrete Boolean FKG Inequality on `sumListBool`**. -/
theorem fkg_sumListBool {d : ℕ} (xs : List (Site d)) (hnodup : xs.Nodup)
    {W : (Site d → Bool) → ℝ} (hpos : ∀ σ, 0 < W σ)
    (σ₀ : Site d → Bool) (hlsm : LogSupermodBoolOn xs.toFinset W σ₀)
    {f g : (Site d → Bool) → ℝ}
    (hf_mono : MonotoneBoolOn xs.toFinset σ₀ f) (hg_mono : MonotoneBoolOn xs.toFinset σ₀ g) :
    sumListBool xs (fun σ => W σ * f σ) σ₀ * sumListBool xs (fun σ => W σ * g σ) σ₀ ≤
      sumListBool xs W σ₀ * sumListBool xs (fun σ => W σ * (f σ * g σ)) σ₀ := by
  induction xs generalizing σ₀ f g with
  | nil =>
      dsimp only [sumListBool]
      linarith [le_refl (W σ₀ * f σ₀ * (W σ₀ * g σ₀))]
  | cons x xs ih =>
      rcases List.nodup_cons.mp hnodup with ⟨hx_not_mem, hnodup_xs⟩
      have hx_not_fin : x ∉ xs.toFinset := fun h => hx_not_mem (List.mem_toFinset.mp h)
      have hlift_out : ∀ (b : Bool) {σ : Site d → Bool},
          (∀ z ∉ xs.toFinset, σ z = Function.update σ₀ x b z) →
          ∀ z ∉ (x :: xs).toFinset, σ z = σ₀ z := by
        intro b σ hσ z hz
        have hzx : z ≠ x := fun h => hz (List.mem_toFinset.mpr (List.mem_cons.mpr (Or.inl h)))
        have hzxs : z ∉ xs.toFinset := fun h =>
          hz (List.mem_toFinset.mpr (List.mem_cons.mpr (Or.inr (List.mem_toFinset.mp h))))
        rw [hσ z hzxs, Function.update_of_ne hzx]
      have hlsm_b : ∀ b : Bool, LogSupermodBoolOn xs.toFinset W (Function.update σ₀ x b) := by
        intro b σ hσ u hu v hv huv
        exact hlsm σ (hlift_out b hσ)
          u (List.mem_toFinset.mpr (List.mem_cons_of_mem x (List.mem_toFinset.mp hu)))
          v (List.mem_toFinset.mpr (List.mem_cons_of_mem x (List.mem_toFinset.mp hv)))
          huv
      have hmono_sub : ∀ {h : (Site d → Bool) → ℝ},
          MonotoneBoolOn (x :: xs).toFinset σ₀ h →
          ∀ b : Bool, MonotoneBoolOn xs.toFinset (Function.update σ₀ x b) h := by
        intro h hh b σ₁ σ₂ h1 h2 hle
        refine hh σ₁ σ₂ (hlift_out b h1) (hlift_out b h2) fun z hz => ?_
        by_cases hzx : z = x
        · subst z; rw [h1 x hx_not_fin, h2 x hx_not_fin]
        · rcases List.mem_cons.mp (List.mem_toFinset.mp hz) with hEq | hz'
          · exact absurd hEq hzx
          · exact hle z (List.mem_toFinset.mpr hz')
      let w1 : Bool → ℝ := fun b => sumListBool xs W (Function.update σ₀ x b)
      let f1 : Bool → ℝ := fun b =>
        sumListBool xs (fun σ => W σ * f σ) (Function.update σ₀ x b) / w1 b
      let g1 : Bool → ℝ := fun b =>
        sumListBool xs (fun σ => W σ * g σ) (Function.update σ₀ x b) / w1 b
      have hw1_pos : ∀ b, 0 < w1 b := fun b => sumListBool_pos xs hpos _
      have hcond_mono : ∀ {h : (Site d → Bool) → ℝ},
          MonotoneBoolOn (x :: xs).toFinset σ₀ h →
          sumListBool xs (fun σ => W σ * h σ) (Function.update σ₀ x false) / w1 false ≤
            sumListBool xs (fun σ => W σ * h σ) (Function.update σ₀ x true) / w1 true := by
        intro h hh_mono
        let u₁ := Function.update σ₀ x false
        let u₂ := Function.update σ₀ x true
        let h_t : (Site d → Bool) → ℝ := fun σ => h (Function.update σ x true)
        have hstepA : sumListBool xs (fun σ => W σ * h σ) u₁ ≤
            sumListBool xs (fun σ => W σ * h_t σ) u₁ := by
          refine sumListBool_mono xs u₁ fun σ hσ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (hpos σ).le
          have hσ_fin : ∀ z ∉ xs.toFinset, σ z = u₁ z :=
            fun z hz => hσ z (fun hm => hz (List.mem_toFinset.mpr hm))
          have hσ_out := hlift_out false hσ_fin
          have hσ2_out : ∀ z ∉ (x :: xs).toFinset, Function.update σ x true z = σ₀ z := by
            intro z hz
            have hzx : z ≠ x := fun hEq =>
              hz (List.mem_toFinset.mpr (List.mem_cons.mpr (Or.inl hEq)))
            rw [Function.update_of_ne hzx, hσ_out z hz]
          refine hh_mono σ (Function.update σ x true) hσ_out hσ2_out fun z hz => ?_
          by_cases hzx : z = x
          · subst z; simp [Function.update_self]
          · rw [Function.update_of_ne hzx]
        let W_t : (Site d → Bool) → ℝ := fun σ => W (Function.update σ x true)
        have hratio_x : RatioAntiBoolOn xs.toFinset u₁ W W_t := by
          intro σ hσ y hy
          have hyx : y ≠ x := fun hEq => hx_not_fin (hEq ▸ hy)
          have hl := hlsm σ (hlift_out false hσ) y
            (List.mem_toFinset.mpr (List.mem_cons_of_mem x (List.mem_toFinset.mp hy)))
            x (List.mem_toFinset.mpr List.mem_cons_self) hyx
          have hσx : σ x = false := by
            rw [hσ x hx_not_fin]; dsimp only [u₁]; exact Function.update_self x false σ₀
          have heq1 : Function.update (Function.update σ y false) x false =
              Function.update σ y false := by
            funext z
            by_cases hzx : z = x
            · subst z; rw [Function.update_self, Function.update_of_ne hyx.symm, hσx]
            · rw [Function.update_of_ne hzx]
          have heq2 : Function.update (Function.update σ y true) x false =
              Function.update σ y true := by
            funext z
            by_cases hzx : z = x
            · subst z; rw [Function.update_self, Function.update_of_ne hyx.symm, hσx]
            · rw [Function.update_of_ne hzx]
          rw [heq1, heq2] at hl
          dsimp only [W_t]
          linarith
        have hmono_ratio : MonotoneBoolOn xs.toFinset u₁ (fun σ => W_t σ / W σ) :=
          (ratioAntiBoolOn_imp_monotone_ratio xs u₁ hpos (fun _ => hpos _) hratio_x).2
        have hh_t_mono : MonotoneBoolOn xs.toFinset u₁ h_t := by
          intro σ₁ σ₂ h1 h2 hle
          have hu1 : ∀ z ∉ xs.toFinset, Function.update σ₁ x true z = u₂ z := by
            intro z hz
            by_cases hzx : z = x
            · subst z; simp [u₂]
            · rw [Function.update_of_ne hzx, h1 z hz]; simp [u₁, u₂, hzx]
          have hu2 : ∀ z ∉ xs.toFinset, Function.update σ₂ x true z = u₂ z := by
            intro z hz
            by_cases hzx : z = x
            · subst z; simp [u₂]
            · rw [Function.update_of_ne hzx, h2 z hz]; simp [u₁, u₂, hzx]
          exact hmono_sub hh_mono true _ _ hu1 hu2 fun z hz => by
            have hzx : z ≠ x := fun hEq => hx_not_fin (hEq ▸ hz)
            rw [Function.update_of_ne hzx, Function.update_of_ne hzx]
            exact hle z hz
        have hih_ratio := ih hnodup_xs u₁ (hlsm_b false) hh_t_mono hmono_ratio
        have hcancel1 : sumListBool xs (fun σ => W σ * (W_t σ / W σ)) u₁ = w1 true := by
          refine sumListBool_congr xs u₁ u₂ fun σ₁ σ₂ h1 h2 hsame => ?_
          rw [mul_div_cancel₀ _ (hpos σ₁).ne']
          dsimp only [W_t]
          congr 1; funext z
          by_cases hzx : z = x
          · subst z; rw [Function.update_self, h2 x hx_not_mem]; simp [u₂]
          · rw [Function.update_of_ne hzx]
            by_cases hz : z ∈ xs
            · exact hsame z hz
            · rw [h1 z hz, h2 z hz]; simp [u₁, u₂, hzx]
        have hcancel2 : sumListBool xs (fun σ => W σ * (h_t σ * (W_t σ / W σ))) u₁ =
            sumListBool xs (fun σ => W σ * h σ) u₂ := by
          refine sumListBool_congr xs u₁ u₂ fun σ₁ σ₂ h1 h2 hsame => ?_
          have hmul : W σ₁ * (h_t σ₁ * (W_t σ₁ / W σ₁)) = W_t σ₁ * h_t σ₁ := by
            have := (hpos σ₁).ne'; field_simp
          rw [hmul]
          have heq_σ : Function.update σ₁ x true = σ₂ := by
            funext z
            by_cases hzx : z = x
            · subst z; rw [Function.update_self, h2 x hx_not_mem]; simp [u₂]
            · rw [Function.update_of_ne hzx]
              by_cases hz : z ∈ xs
              · exact hsame z hz
              · rw [h1 z hz, h2 z hz]; simp [u₁, u₂, hzx]
          dsimp only [W_t, h_t]
          rw [heq_σ]
        rw [hcancel1, hcancel2] at hih_ratio
        rw [div_le_div_iff₀ (hw1_pos false) (hw1_pos true)]
        have hA2 := mul_le_mul_of_nonneg_right hstepA (hw1_pos true).le
        dsimp only [w1] at hA2 hih_ratio ⊢
        linarith
      have hfm : f1 false ≤ f1 true := hcond_mono hf_mono
      have hgm : g1 false ≤ g1 true := hcond_mono hg_mono
      have h1d : (w1 false * f1 false + w1 true * f1 true) *
          (w1 false * g1 false + w1 true * g1 true) ≤
          (w1 false + w1 true) *
            (w1 false * (f1 false * g1 false) + w1 true * (f1 true * g1 true)) := by
        have h0 : 0 ≤ w1 false * w1 true * ((f1 true - f1 false) * (g1 true - g1 false)) :=
          mul_nonneg (mul_nonneg (hw1_pos false).le (hw1_pos true).le)
            (mul_nonneg (sub_nonneg.mpr hfm) (sub_nonneg.mpr hgm))
        linarith
      have hwf1 : ∀ b, w1 b * f1 b = sumListBool xs (fun σ => W σ * f σ) (Function.update σ₀ x b) :=
        fun b => mul_div_cancel₀ _ (hw1_pos b).ne'
      have hwg1 : ∀ b, w1 b * g1 b = sumListBool xs (fun σ => W σ * g σ) (Function.update σ₀ x b) :=
        fun b => mul_div_cancel₀ _ (hw1_pos b).ne'
      rw [hwf1 false, hwf1 true, hwg1 false, hwg1 true] at h1d
      dsimp only [sumListBool]
      refine h1d.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_)
        (add_pos (hw1_pos false) (hw1_pos true)).le)
      · have hs := ih hnodup_xs (Function.update σ₀ x false) (hlsm_b false)
          (hmono_sub hf_mono false) (hmono_sub hg_mono false)
        have hwpos := hw1_pos false
        have hident : (w1 false * (f1 false * g1 false)) * w1 false =
            sumListBool xs (fun σ => W σ * f σ) (Function.update σ₀ x false) *
              sumListBool xs (fun σ => W σ * g σ) (Function.update σ₀ x false) := by
          dsimp only [f1, g1]; have := hwpos.ne'; field_simp
        dsimp only [w1] at hident hs hwpos ⊢
        exact le_of_mul_le_mul_right (by linarith) hwpos
      · have hs := ih hnodup_xs (Function.update σ₀ x true) (hlsm_b true)
          (hmono_sub hf_mono true) (hmono_sub hg_mono true)
        have hwpos := hw1_pos true
        have hident : (w1 true * (f1 true * g1 true)) * w1 true =
            sumListBool xs (fun σ => W σ * f σ) (Function.update σ₀ x true) *
              sumListBool xs (fun σ => W σ * g σ) (Function.update σ₀ x true) := by
          dsimp only [f1, g1]; have := hwpos.ne'; field_simp
        dsimp only [w1] at hident hs hwpos ⊢
        exact le_of_mul_le_mul_right (by linarith) hwpos

/-- **Discrete Boolean Holley Inequality on `sumListBool`**. -/
theorem holley_sumListBool {d : ℕ} (xs : List (Site d)) (hnodup : xs.Nodup)
    {W₁ W₂ : (Site d → Bool) → ℝ} (hp₁ : ∀ σ, 0 < W₁ σ) (hp₂ : ∀ σ, 0 < W₂ σ)
    (σ₀ : Site d → Bool)
    (hratio : RatioAntiBoolOn xs.toFinset σ₀ W₁ W₂)
    (hlsm : LogSupermodBoolOn xs.toFinset W₁ σ₀ ∨ LogSupermodBoolOn xs.toFinset W₂ σ₀)
    {f : (Site d → Bool) → ℝ} (hf_mono : MonotoneBoolOn xs.toFinset σ₀ f) :
    sumListBool xs (fun σ => W₁ σ * f σ) σ₀ / sumListBool xs W₁ σ₀ ≤
      sumListBool xs (fun σ => W₂ σ * f σ) σ₀ / sumListBool xs W₂ σ₀ := by
  have hZ₁ : 0 < sumListBool xs W₁ σ₀ := sumListBool_pos xs hp₁ σ₀
  have hZ₂ : 0 < sumListBool xs W₂ σ₀ := sumListBool_pos xs hp₂ σ₀
  rw [div_le_div_iff₀ hZ₁ hZ₂]
  rcases ratioAntiBoolOn_imp_monotone_ratio xs σ₀ hp₁ hp₂ hratio with ⟨hneg_mono, hpos_mono⟩
  rcases hlsm with hlsm₁ | hlsm₂
  · have hfkg := fkg_sumListBool xs hnodup hp₁ σ₀ hlsm₁ hf_mono hpos_mono
    have hc1 : sumListBool xs (fun σ => W₁ σ * (W₂ σ / W₁ σ)) σ₀ = sumListBool xs W₂ σ₀ :=
      sumListBool_congr xs σ₀ σ₀ fun σ₁ σ₂ h1 h2 hsame => by
        rw [mul_div_cancel₀ _ (hp₁ σ₁).ne']
        congr 1; funext z
        by_cases hz : z ∈ xs
        · exact hsame z hz
        · rw [h1 z hz, h2 z hz]
    have hc2 : sumListBool xs (fun σ => W₁ σ * (f σ * (W₂ σ / W₁ σ))) σ₀ =
        sumListBool xs (fun σ => W₂ σ * f σ) σ₀ :=
      sumListBool_congr xs σ₀ σ₀ fun σ₁ σ₂ h1 h2 hsame => by
        have hm : W₁ σ₁ * (f σ₁ * (W₂ σ₁ / W₁ σ₁)) = W₂ σ₁ * f σ₁ := by
          have := (hp₁ σ₁).ne'; field_simp
        rw [hm]
        have hEq : σ₁ = σ₂ := funext fun z => by
          by_cases hz : z ∈ xs
          · exact hsame z hz
          · rw [h1 z hz, h2 z hz]
        rw [hEq]
    rw [hc1, hc2] at hfkg
    linarith
  · have hfkg := fkg_sumListBool xs hnodup hp₂ σ₀ hlsm₂ hf_mono hneg_mono
    have hc1 : sumListBool xs (fun σ => W₂ σ * -(W₁ σ / W₂ σ)) σ₀ = -(sumListBool xs W₁ σ₀) := by
      have hm1 : -(sumListBool xs W₁ σ₀) = sumListBool xs (fun σ => (-1 : ℝ) * W₁ σ) σ₀ := by
        rw [sumListBool_const_mul]; ring
      rw [hm1]
      refine sumListBool_congr xs σ₀ σ₀ fun σ₁ σ₂ h1 h2 hsame => ?_
      have hm : W₂ σ₁ * -(W₁ σ₁ / W₂ σ₁) = (-1 : ℝ) * W₁ σ₁ := by
        have := (hp₂ σ₁).ne'; field_simp
      rw [hm]
      have hEq : σ₁ = σ₂ := funext fun z => by
        by_cases hz : z ∈ xs
        · exact hsame z hz
        · rw [h1 z hz, h2 z hz]
      rw [hEq]
    have hc2 : sumListBool xs (fun σ => W₂ σ * (f σ * -(W₁ σ / W₂ σ))) σ₀ =
        -(sumListBool xs (fun σ => W₁ σ * f σ) σ₀) := by
      have hm1 : -(sumListBool xs (fun σ => W₁ σ * f σ) σ₀) =
          sumListBool xs (fun σ => (-1 : ℝ) * (W₁ σ * f σ)) σ₀ := by
        rw [sumListBool_const_mul]; ring
      rw [hm1]
      refine sumListBool_congr xs σ₀ σ₀ fun σ₁ σ₂ h1 h2 hsame => ?_
      have hm : W₂ σ₁ * (f σ₁ * -(W₁ σ₁ / W₂ σ₁)) = (-1 : ℝ) * (W₁ σ₁ * f σ₁) := by
        have := (hp₂ σ₁).ne'; field_simp
      rw [hm]
      have hEq : σ₁ = σ₂ := funext fun z => by
        by_cases hz : z ∈ xs
        · exact hsame z hz
        · rw [h1 z hz, h2 z hz]
      rw [hEq]
    rw [hc1, hc2] at hfkg
    linarith

/-! #### Sequential Boolean Sign Sampler `seqListBool` and `cubeSignSample` -/

/-- Threshold `P(false) = w false / (w false + w true) ∈ (0, 1)` for a binary spin. -/
def signThresh (w : Bool → ℝ) : ℝ :=
  w false / (w false + w true)

lemma signThresh_mem_Ioo {w : Bool → ℝ} (hf : 0 < w false) (ht : 0 < w true) :
    signThresh w ∈ Ioo (0 : ℝ) 1 := by
  unfold signThresh
  have hsum : 0 < w false + w true := add_pos hf ht
  refine ⟨div_pos hf hsum, (div_lt_one hsum).mpr (by linarith)⟩

/-- Sequential Boolean quantile sampler along a site list `xs`. -/
def seqListBool {d : ℕ} :
    List (Site d) → ((Site d → Bool) → ℝ) → (Site d → ℝ) → (Site d → Bool) → (Site d → Bool)
  | [], _, _, curr => curr
  | x :: xs, W, q, curr =>
      let t := signThresh (fun b => sumListBool xs W (Function.update curr x b))
      seqListBool xs W q (Function.update curr x (decide (t < q x)))

/-- Sequential Boolean quantile sampler on a finite cube `Λ` ordered by `sortedSites Λ`. -/
def cubeSignSample {d : ℕ} (Λ : Finset (Site d)) (W : (Site d → Bool) → ℝ) (q : Site d → ℝ) :
    Site d → Bool :=
  seqListBool (sortedSites Λ) W q (fun _ => false)

lemma measurable_comp_seqListBool_param {d : ℕ} {Θ α : Type*}
    [MeasurableSpace Θ] [MeasurableSpace α]
    (xs : List (Site d)) {W : Θ → (Site d → Bool) → ℝ}
    (hW : ∀ σ, Measurable (fun θ => W θ σ)) (curr : Site d → Bool)
    (Φ : (Site d → Bool) → α) :
    Measurable (fun p : Θ × (Site d → ℝ) => Φ (seqListBool xs (W p.1) p.2 curr)) := by
  induction xs generalizing curr with
  | nil =>
      change Measurable (fun _ : Θ × (Site d → ℝ) => Φ curr)
      exact measurable_const
  | cons x xs ih =>
      have ht_meas : Measurable (fun p : Θ × (Site d → ℝ) =>
          signThresh (fun b => sumListBool xs (W p.1) (Function.update curr x b))) := by
        unfold signThresh
        have h0 : Measurable (fun p : Θ × (Site d → ℝ) =>
            sumListBool xs (W p.1) (Function.update curr x false)) :=
          (measurable_sumListBool_param xs hW (Function.update curr x false)).comp measurable_fst
        have h1 : Measurable (fun p : Θ × (Site d → ℝ) =>
            sumListBool xs (W p.1) (Function.update curr x true)) :=
          (measurable_sumListBool_param xs hW (Function.update curr x true)).comp measurable_fst
        exact h0.div (h0.add h1)
      have hq_meas : Measurable (fun p : Θ × (Site d → ℝ) => p.2 x) :=
        (measurable_pi_apply x).comp measurable_snd
      have hset : MeasurableSet {p : Θ × (Site d → ℝ) |
          signThresh (fun b => sumListBool xs (W p.1) (Function.update curr x b)) < p.2 x} :=
        measurableSet_lt ht_meas hq_meas
      have hrew : (fun p : Θ × (Site d → ℝ) => Φ (seqListBool (x :: xs) (W p.1) p.2 curr)) =
          fun p => if signThresh (fun b => sumListBool xs (W p.1) (Function.update curr x b)) < p.2 x
            then Φ (seqListBool xs (W p.1) p.2 (Function.update curr x true))
            else Φ (seqListBool xs (W p.1) p.2 (Function.update curr x false)) := by
        funext p
        dsimp only [seqListBool]
        by_cases hlt :
            signThresh (fun b => sumListBool xs (W p.1) (Function.update curr x b)) < p.2 x
        · simp [hlt]
        · simp [hlt]
      rw [hrew]
      exact Measurable.ite hset (ih (Function.update curr x true))
        (ih (Function.update curr x false))

lemma measurable_seqListBool_param {d : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (xs : List (Site d)) {W : Θ → (Site d → Bool) → ℝ}
    (hW : ∀ σ, Measurable (fun θ => W θ σ)) (curr : Site d → Bool) :
    Measurable (fun p : Θ × (Site d → ℝ) => seqListBool xs (W p.1) p.2 curr) :=
  measurable_comp_seqListBool_param xs hW curr id

lemma measurable_cubeSignSample_param {d : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (Λ : Finset (Site d)) {W : Θ → (Site d → Bool) → ℝ}
    (hW : ∀ σ, Measurable (fun θ => W θ σ)) :
    Measurable (fun p : Θ × (Site d → ℝ) => cubeSignSample Λ (W p.1) p.2) :=
  measurable_seqListBool_param (sortedSites Λ) hW (fun _ => false)

lemma measurable_cubeSignSample {d : ℕ} (Λ : Finset (Site d)) (W : (Site d → Bool) → ℝ) :
    Measurable (cubeSignSample Λ W) := by
  have hm := measurable_cubeSignSample_param (Θ := Unit) Λ (W := fun _ => W)
    (fun _ => measurable_const)
  exact hm.comp ((measurable_const (a := ())).prodMk measurable_id)

lemma seqListBool_congr_quantiles {d : ℕ} (xs : List (Site d))
    (W : (Site d → Bool) → ℝ) {q₁ q₂ : Site d → ℝ}
    (hq : ∀ y ∈ xs, q₁ y = q₂ y) (curr : Site d → Bool) :
    seqListBool xs W q₁ curr = seqListBool xs W q₂ curr := by
  induction xs generalizing curr with
  | nil => rfl
  | cons x xs ih =>
      dsimp only [seqListBool]
      rw [hq x List.mem_cons_self]
      exact ih (fun y hy => hq y (List.mem_cons_of_mem x hy)) _

lemma seqListBool_shift {d : ℕ} (xs : List (Site d)) (z : Site d)
    (W : (Site d → Bool) → ℝ) (q : Site d → ℝ) (curr : Site d → Bool) :
    seqListBool (xs.map (· + z)) W q curr =
      shiftBoolField (-z) (seqListBool xs (fun σ => W (shiftBoolField (-z) σ))
        (shiftField z q) (shiftBoolField z curr)) := by
  induction xs generalizing curr with
  | nil =>
      funext y; simp [seqListBool, shiftBoolField]
  | cons x xs ih =>
      simp only [List.map, seqListBool]
      have ht_eq :
          signThresh (fun b => sumListBool (xs.map (· + z)) W (Function.update curr (x + z) b)) =
            signThresh (fun b => sumListBool xs (fun σ => W (shiftBoolField (-z) σ))
              (Function.update (shiftBoolField z curr) x b)) := by
        congr 1; funext b
        rw [sumListBool_shift, shiftBoolField_update]
      rw [ht_eq]
      change seqListBool (xs.map (· + z)) W q
          (Function.update curr (x + z) (decide (_ < shiftField z q x))) = _
      rw [ih (Function.update curr (x + z) _), shiftBoolField_update]

lemma cubeSignSample_shiftedBox {d : ℕ} (x z : Site d) (L : ℕ)
    (W : (Site d → Bool) → ℝ) (q : Site d → ℝ) :
    cubeSignSample (shiftedBox (x + z) L) W q =
      shiftBoolField (-z) (cubeSignSample (shiftedBox x L)
        (fun σ => W (shiftBoolField (-z) σ)) (shiftField z q)) := by
  unfold cubeSignSample
  have himg : shiftedBox (x + z) L = (shiftedBox x L).image (· + z) := by
    unfold shiftedBox
    rw [Finset.image_image]
    congr 1; funext y; dsimp; abel
  rw [himg, sortedSites_image_add_right, seqListBool_shift]
  rfl

/-- Exact local stability predicate: quantiles along the realized sequential sign path do not hit
the conditional thresholds. -/
def NoSignTie {d : ℕ} :
    List (Site d) → ((Site d → Bool) → ℝ) → (Site d → ℝ) → (Site d → Bool) → Prop
  | [], _, _, _ => True
  | x :: xs, W, q, curr =>
      let t := signThresh (fun b => sumListBool xs W (Function.update curr x b))
      q x ≠ t ∧ NoSignTie xs W q (Function.update curr x (decide (t < q x)))

/-- For any fixed positive weight `W`, `NoSignTie` holds `iidQuantiles d`-almost surely. -/
lemma ae_noSignTie {d : ℕ} (xs : List (Site d)) (W : (Site d → Bool) → ℝ)
    (curr : Site d → Bool) :
    ∀ᵐ q ∂(iidQuantiles d), NoSignTie xs W q curr := by
  induction xs generalizing curr with
  | nil => exact ae_of_all _ fun _ => trivial
  | cons x xs ih =>
      let t := signThresh (fun b => sumListBool xs W (Function.update curr x b))
      have hnot_eq : ∀ᵐ q ∂(iidQuantiles d), q x ≠ t := by
        have hsplit := iidQuantiles_split_head (S' := (∅ : Finset (Site d)))
          (Finset.notMem_empty x)
        have hsplit_m : Measurable (fun q : Site d → ℝ =>
            (q x, (∅ : Finset (Site d)).restrict q)) :=
          (measurable_pi_apply x).prodMk (measurable_pi_iff.mpr fun y => nomatch y.2)
        have heval : (iidQuantiles d).map (fun q : Site d → ℝ => q x) = u01 := by
          have hcomp : (fun q : Site d → ℝ => q x) =
              Prod.fst ∘ (fun q : Site d → ℝ => (q x, (∅ : Finset (Site d)).restrict q)) := rfl
          rw [hcomp, ← Measure.map_map measurable_fst hsplit_m, hsplit, Measure.map_fst_prod,
            measure_univ, one_smul]
        have h0 : u01 {t} = 0 := by
          rw [u01, Measure.restrict_apply (measurableSet_singleton t)]
          exact nonpos_iff_eq_zero.mp ((measure_mono Set.inter_subset_left).trans_eq
            Real.volume_singleton)
        have hpre : iidQuantiles d ((fun q : Site d → ℝ => q x) ⁻¹' {t}) = 0 := by
          rw [← Measure.map_apply (measurable_pi_apply x) (measurableSet_singleton t), heval, h0]
        rw [ae_iff]
        have hset : {q : Site d → ℝ | ¬ q x ≠ t} = (fun q : Site d → ℝ => q x) ⁻¹' {t} := by
          ext q; simp
        rwa [hset]
      filter_upwards [hnot_eq, ih (Function.update curr x false),
        ih (Function.update curr x true)] with q hne hf ht
      dsimp only [NoSignTie]
      refine ⟨hne, ?_⟩
      cases decide (t < q x)
      · exact hf
      · exact ht

/-- Under `NoSignTie`, `seqListBool` is locally constant in the weight parameter `θ` whenever
the quantiles agree on `xs`. -/
lemma eventually_seqListBool_eq_of_noSignTie {d : ℕ} {Θ : Type*} [TopologicalSpace Θ]
    (xs : List (Site d)) {W : Θ → (Site d → Bool) → ℝ} {θ₀ : Θ}
    (hW_cont : ∀ σ, ContinuousAt (fun θ => W θ σ) θ₀)
    (hW_pos : ∀ σ, 0 < W θ₀ σ)
    (q₀ : Site d → ℝ) (curr : Site d → Bool)
    (hnt : NoSignTie xs (W θ₀) q₀ curr) :
    ∀ᶠ θ in 𝓝 θ₀, ∀ q : Site d → ℝ, (∀ y ∈ xs, q y = q₀ y) →
      seqListBool xs (W θ) q curr = seqListBool xs (W θ₀) q₀ curr := by
  induction xs generalizing curr with
  | nil => exact Eventually.of_forall fun _ _ _ => rfl
  | cons x xs ih =>
      rcases hnt with ⟨hne, hnt_next⟩
      let t : Θ → ℝ := fun θ =>
        signThresh (fun b => sumListBool xs (W θ) (Function.update curr x b))
      have ht_cont : ContinuousAt t θ₀ := by
        unfold t signThresh
        have h0 := continuousAt_sumListBool_param xs hW_cont (Function.update curr x false)
        have h1 := continuousAt_sumListBool_param xs hW_cont (Function.update curr x true)
        have hden : sumListBool xs (W θ₀) (Function.update curr x false) +
            sumListBool xs (W θ₀) (Function.update curr x true) ≠ 0 :=
          (add_pos (sumListBool_pos xs hW_pos _) (sumListBool_pos xs hW_pos _)).ne'
        exact h0.div (h0.add h1) hden
      let b₀ : Bool := decide (t θ₀ < q₀ x)
      have hev_b : ∀ᶠ θ in 𝓝 θ₀, decide (t θ < q₀ x) = b₀ := by
        rcases lt_or_gt_of_ne (Ne.symm hne) with hlt | hgt
        · have hb₀ : b₀ = true := decide_eq_true hlt
          filter_upwards [ht_cont.eventually (eventually_lt_nhds hlt)] with θ hθ
          rw [hb₀]; exact decide_eq_true hθ
        · have hb₀ : b₀ = false := decide_eq_false (not_lt.mpr hgt.le)
          filter_upwards [ht_cont.eventually (eventually_gt_nhds hgt)] with θ hθ
          rw [hb₀]; exact decide_eq_false (not_lt.mpr hθ.le)
      filter_upwards [hev_b, ih (Function.update curr x b₀) hnt_next] with θ hdec hih q hq
      dsimp only [seqListBool]
      rw [hq x List.mem_cons_self]
      change seqListBool xs (W θ) q (Function.update curr x (decide (t θ < q₀ x))) =
        seqListBool xs (W θ₀) q₀ (Function.update curr x b₀)
      rw [hdec]
      exact hih q fun y hy => hq y (List.mem_cons_of_mem x hy)

/-- Exact Rosenblatt / discrete conditional distribution pushforward for `seqListBool`. -/
lemma integral_seqListBool {d : ℕ} (xs : List (Site d)) (hnodup : xs.Nodup)
    {W : (Site d → Bool) → ℝ} (hpos : ∀ σ, 0 < W σ)
    (curr : Site d → Bool) (Φ : (Site d → Bool) → ℝ) :
    ∫ q, Φ (seqListBool xs W q curr) ∂(iidQuantiles d) =
      sumListBool xs (fun σ => W σ * Φ σ) curr / sumListBool xs W curr := by
  have hbdd : ∀ (ys : List (Site d)) (c : Site d → Bool),
      ∃ C : ℝ, ∀ q : Site d → ℝ, |Φ (seqListBool ys W q c)| ≤ C := by
    intro ys
    induction ys with
    | nil => intro c; exact ⟨|Φ c|, fun _ => le_rfl⟩
    | cons y ys ihy =>
        intro c
        obtain ⟨Cf, hCf⟩ := ihy (Function.update c y false)
        obtain ⟨Ct, hCt⟩ := ihy (Function.update c y true)
        refine ⟨max Cf Ct, fun q => ?_⟩
        dsimp only [seqListBool]
        cases decide (_ < q y)
        · exact (hCf q).trans (le_max_left _ _)
        · exact (hCt q).trans (le_max_right _ _)
  induction xs generalizing curr with
  | nil =>
      dsimp only [seqListBool, sumListBool]
      rw [integral_const, probReal_univ, one_smul, mul_div_cancel_left₀ _ (hpos curr).ne']
  | cons x xs ih =>
      rcases List.nodup_cons.mp hnodup with ⟨hx_not_mem, hnodup_xs⟩
      let S' : Finset (Site d) := xs.toFinset
      have hx_not_S' : x ∉ S' := fun h => hx_not_mem (List.mem_toFinset.mp h)
      let extS' : (S' → ℝ) → (Site d → ℝ) :=
        fun τ z => if hz : z ∈ S' then τ ⟨z, hz⟩ else 0
      have hmeas_extS' : Measurable extS' := by
        refine measurable_pi_iff.mpr fun z => ?_
        dsimp only [extS']
        by_cases hz : z ∈ S'
        · simp only [hz, ↓reduceDIte]; exact measurable_pi_apply (⟨z, hz⟩ : S')
        · simp only [hz, ↓reduceDIte]; exact measurable_const
      let wf := sumListBool xs W (Function.update curr x false)
      let wt := sumListBool xs W (Function.update curr x true)
      have hwf : 0 < wf := sumListBool_pos xs hpos _
      have hwt : 0 < wt := sumListBool_pos xs hpos _
      let t := signThresh (fun b => sumListBool xs W (Function.update curr x b))
      have ht_Ioo : t ∈ Ioo (0 : ℝ) 1 := signThresh_mem_Ioo hwf hwt
      let G : ℝ × (S' → ℝ) → ℝ := fun p =>
        Φ (seqListBool xs W (extS' p.2) (Function.update curr x (decide (t < p.1))))
      have hG_meas : Measurable G := by
        have hset : MeasurableSet {p : ℝ × (S' → ℝ) | t < p.1} :=
          measurableSet_lt measurable_const measurable_fst
        have hbr : ∀ b : Bool, Measurable (fun p : ℝ × (S' → ℝ) =>
            Φ (seqListBool xs W (extS' p.2) (Function.update curr x b))) := by
          intro b
          have hm := measurable_comp_seqListBool_param (Θ := Unit) xs (W := fun _ => W)
            (fun _ => measurable_const) (Function.update curr x b) Φ
          exact hm.comp ((measurable_const (a := ())).prodMk (hmeas_extS'.comp measurable_snd))
        have hrew : G = fun p => if t < p.1
            then Φ (seqListBool xs W (extS' p.2) (Function.update curr x true))
            else Φ (seqListBool xs W (extS' p.2) (Function.update curr x false)) := by
          funext p; dsimp only [G]
          by_cases hlt : t < p.1 <;> simp [hlt]
        rw [hrew]
        exact Measurable.ite hset (hbr true) (hbr false)
      obtain ⟨Cf, hCf⟩ := hbdd xs (Function.update curr x false)
      obtain ⟨Ct, hCt⟩ := hbdd xs (Function.update curr x true)
      have hG_int : Integrable G (u01.prod (Measure.pi (fun _ : S' => u01))) :=
        Integrable.of_bound hG_meas.aestronglyMeasurable (max Cf Ct)
          (ae_of_all _ fun p => by
            rw [Real.norm_eq_abs]; dsimp only [G]
            cases decide (t < p.1)
            · exact (hCf _).trans (le_max_left _ _)
            · exact (hCt _).trans (le_max_right _ _))
      have hG_eq : ∀ q : Site d → ℝ,
          Φ (seqListBool (x :: xs) W q curr) = G (q x, S'.restrict q) := by
        intro q
        dsimp only [seqListBool, G, t]
        congr 1
        refine seqListBool_congr_quantiles xs W (fun y hy => ?_) _
        have hyS' : y ∈ S' := List.mem_toFinset.mpr hy
        simp [extS', hyS', Finset.restrict]
      simp_rw [hG_eq]
      have hsplit_meas : Measurable (fun q : Site d → ℝ => (q x, S'.restrict q)) :=
        (measurable_pi_apply x).prodMk (measurable_pi_iff.mpr fun y => measurable_pi_apply y.1)
      have hprod_law := iidQuantiles_split_head hx_not_S'
      have hmap_int : ∫ q, G (q x, S'.restrict q) ∂(iidQuantiles d) =
          ∫ p, G p ∂(u01.prod (Measure.pi (fun _ : S' => u01))) := by
        rw [← hprod_law, integral_map hsplit_meas.aemeasurable]
        rw [hprod_law]
        exact hG_int.aestronglyMeasurable
      rw [hmap_int, integral_prod _ hG_int]
      have hrest_S' : (iidQuantiles d).map S'.restrict = Measure.pi (fun _ : S' => u01) :=
        Measure.infinitePi_map_restrict _
      have hmeas_S' : Measurable (S'.restrict : (Site d → ℝ) → (S' → ℝ)) :=
        measurable_pi_iff.mpr fun y => measurable_pi_apply y.1
      have hbranch : ∀ b : Bool,
          ∫ τ : S' → ℝ, Φ (seqListBool xs W (extS' τ) (Function.update curr x b))
            ∂(Measure.pi (fun _ : S' => u01)) =
          sumListBool xs (fun σ => W σ * Φ σ) (Function.update curr x b) /
            sumListBool xs W (Function.update curr x b) := by
        intro b
        have hbr_m : Measurable (fun τ : S' → ℝ =>
            Φ (seqListBool xs W (extS' τ) (Function.update curr x b))) := by
          have hm := measurable_comp_seqListBool_param (Θ := Unit) xs (W := fun _ => W)
            (fun _ => measurable_const) (Function.update curr x b) Φ
          exact hm.comp ((measurable_const (a := ())).prodMk hmeas_extS')
        obtain ⟨Cb, hCb⟩ := hbdd xs (Function.update curr x b)
        have hbr_int : Integrable (fun τ : S' → ℝ =>
            Φ (seqListBool xs W (extS' τ) (Function.update curr x b)))
            (Measure.pi (fun _ : S' => u01)) :=
          Integrable.of_bound hbr_m.aestronglyMeasurable Cb
            (ae_of_all _ fun τ => by simpa [Real.norm_eq_abs] using hCb (extS' τ))
        rw [← hrest_S', integral_map hmeas_S'.aemeasurable
          (by rw [hrest_S']; exact hbr_int.aestronglyMeasurable)]
        have hcongr_q : (fun q : Site d → ℝ =>
            Φ (seqListBool xs W (extS' (S'.restrict q)) (Function.update curr x b))) =
            fun q => Φ (seqListBool xs W q (Function.update curr x b)) := by
          funext q
          congr 1
          refine seqListBool_congr_quantiles xs W (fun y hy => ?_) _
          have hyS' : y ∈ S' := List.mem_toFinset.mpr hy
          simp [extS', hyS', Finset.restrict]
        rw [hcongr_q]
        exact ih hnodup_xs (Function.update curr x b)
      let ef := sumListBool xs (fun σ => W σ * Φ σ) (Function.update curr x false) / wf
      let et := sumListBool xs (fun σ => W σ * Φ σ) (Function.update curr x true) / wt
      have hinner : ∀ r : ℝ,
          ∫ τ : S' → ℝ, G (r, τ) ∂(Measure.pi (fun _ : S' => u01)) =
            if t < r then et else ef := by
        intro r
        by_cases hlt : t < r
        · simp only [G, hlt, decide_true, ↓reduceIte]; exact hbranch true
        · simp only [G, hlt, decide_false, ↓reduceIte]; exact hbranch false
      simp_rw [hinner]
      have hite_eq : ∀ r : ℝ, (if t < r then et else ef) =
          ef + (Ioi t).indicator (fun _ => et - ef) r := by
        intro r
        by_cases hlt : t < r
        · rw [ite_eq_left_iff.mpr (fun h => absurd hlt h),
            Set.indicator_of_mem (Set.mem_Ioi.mpr hlt)]
          ring
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hlt),
            Set.indicator_of_notMem (show r ∉ Ioi t from hlt)]
          ring
      simp_rw [hite_eq]
      rw [integral_add (integrable_const ef)
        ((integrable_const (et - ef)).indicator measurableSet_Ioi),
        integral_const, probReal_univ, one_smul,
        integral_indicator measurableSet_Ioi, integral_const]
      have hrest_univ : (u01.restrict (Ioi t)).real univ = u01.real (Ioi t) := by
        rw [measureReal_def, Measure.restrict_apply_univ, measureReal_def]
      have hmeas_Ioi : u01.real (Ioi t) = 1 - t := by
        rw [measureReal_def, u01, Measure.restrict_apply measurableSet_Ioi]
        have hinter : Ioi t ∩ Icc (0 : ℝ) 1 = Ioc t 1 := by
          ext r; simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
          exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, ht_Ioo.1.le.trans h1.le, h2⟩⟩
        rw [hinter, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith [ht_Ioo.2])]
      rw [hrest_univ, hmeas_Ioi, smul_eq_mul]
      change ef + (1 - t) * (et - ef) =
        (sumListBool xs (fun σ => W σ * Φ σ) (Function.update curr x false) +
          sumListBool xs (fun σ => W σ * Φ σ) (Function.update curr x true)) / (wf + wt)
      have ht_wf : t = wf / (wf + wt) := rfl
      rw [ht_wf]
      dsimp only [ef, et]
      have hwf_ne := hwf.ne'
      have hwt_ne := hwt.ne'
      have hsum_ne := (add_pos hwf hwt).ne'
      field_simp
      ring

lemma integral_cubeSignSample {d : ℕ} (Λ : Finset (Site d))
    {W : (Site d → Bool) → ℝ} (hpos : ∀ σ, 0 < W σ) (Φ : (Site d → Bool) → ℝ) :
    ∫ q, Φ (cubeSignSample Λ W q) ∂(iidQuantiles d) =
      sumListBool (sortedSites Λ) (fun σ => W σ * Φ σ) (fun _ => false) /
        sumListBool (sortedSites Λ) W (fun _ => false) :=
  integral_seqListBool (sortedSites Λ) (sortedSites_nodup Λ) hpos (fun _ => false) Φ

/-- **Upper Subset Boolean Quantile Coupling (`Λ₁ ⊆ Λ₂`)**:
If `W₂` is likelihood-ratio dominated by `W₁` on `Λ₁` (for all exterior spins in `Λ₂ \ Λ₁`) and
`W₁` is Boolean log-supermodular on `Λ₁`, then `cubeSignSample Λ₂ W₂ q x ≤ cubeSignSample Λ₁ W₁ q x`
for EVERY `q : Site d → ℝ` and `x ∈ Λ₁` (no tie hypothesis needed!). -/
theorem cubeSignSample_le_of_subset_ratio {d : ℕ} {Λ₁ Λ₂ : Finset (Site d)} (hsub : Λ₁ ⊆ Λ₂)
    {W₁ W₂ : (Site d → Bool) → ℝ}
    (hp₁ : ∀ σ, 0 < W₁ σ) (hp₂ : ∀ σ, 0 < W₂ σ)
    (hdep₁ : ∀ σ₁ σ₂, (∀ z ∈ Λ₁, σ₁ z = σ₂ z) → W₁ σ₁ = W₁ σ₂)
    (hlsm₁ : ∀ σ₀, LogSupermodBoolOn Λ₁ W₁ σ₀)
    (hratio : ∀ σ, ∀ i ∈ Λ₁,
      W₂ (Function.update σ i true) * W₁ (Function.update σ i false) ≤
        W₂ (Function.update σ i false) * W₁ (Function.update σ i true))
    (q : Site d → ℝ) {x : Site d} (hx : x ∈ Λ₁) :
    cubeSignSample Λ₂ W₂ q x ≤ cubeSignSample Λ₁ W₁ q x := by
  unfold cubeSignSample
  rw [sortedSites_subset_filter hsub]
  have hmain : ∀ (xs₂ : List (Site d)), xs₂.Nodup → (∀ z ∈ xs₂, z ∈ Λ₂) →
      ∀ (curr₂ curr₁ : Site d → Bool),
      (∀ z ∈ Λ₁, z ∉ xs₂ → curr₂ z ≤ curr₁ z) →
      ∀ x ∈ Λ₁,
        seqListBool xs₂ W₂ q curr₂ x ≤
          seqListBool (xs₂.filter (fun z => decide (z ∈ Λ₁))) W₁ q curr₁ x := by
    intro xs₂
    induction xs₂ with
    | nil =>
        intro _ _ curr₂ curr₁ hprev x hx₁
        exact hprev x hx₁ (fun h => nomatch h)
    | cons y xs₂ ih =>
        intro hnodup hsub₂ curr₂ curr₁ hprev
        rcases List.nodup_cons.mp hnodup with ⟨hy_not_xs₂, hnodup_xs₂⟩
        have hsub₂' : ∀ z ∈ xs₂, z ∈ Λ₂ := fun z hz => hsub₂ z (List.mem_cons_of_mem y hz)
        let t₂ := signThresh (fun b => sumListBool xs₂ W₂ (Function.update curr₂ y b))
        let val₂ := decide (t₂ < q y)
        by_cases hyΛ₁ : y ∈ Λ₁
        · have hfilt : (y :: xs₂).filter (fun z => decide (z ∈ Λ₁)) =
              y :: xs₂.filter (fun z => decide (z ∈ Λ₁)) := by
            simp [List.filter, decide_eq_true hyΛ₁]
          rw [hfilt]
          dsimp only [seqListBool]
          let xs₁ := xs₂.filter (fun z => decide (z ∈ Λ₁))
          let cs := xs₂.filter (fun z => !decide (z ∈ Λ₁))
          let t₁ := signThresh (fun b => sumListBool xs₁ W₁ (Function.update curr₁ y b))
          let val₁ := decide (t₁ < q y)
          have hval_le : val₂ ≤ val₁ := by
            -- Suffices to show `t₁ ≤ t₂`, i.e., `E₁[σ y = true] ≥ E₂[σ y = true]`!
            have hperm : xs₂.Perm (cs ++ xs₁) := by
              simpa [cs, xs₁] using
                (List.filter_append_perm (fun z => !decide (z ∈ Λ₁)) xs₂).symm
            let V : List (Site d) := y :: xs₁
            have hV_nodup : V.Nodup := List.nodup_cons.mpr
              ⟨fun hm => hy_not_xs₂ (List.mem_filter.mp hm).1, hnodup_xs₂.filter _⟩
            let fg : (Site d → Bool) → ℝ := fun σ => if σ y then 1 else 0
            let w₁ : Bool → ℝ := fun b => sumListBool xs₁ W₁ (Function.update curr₁ y b)
            let w₂ : Bool → ℝ := fun b => sumListBool xs₂ W₂ (Function.update curr₂ y b)
            have hw₁_pos : ∀ b, 0 < w₁ b := fun b => sumListBool_pos xs₁ hp₁ _
            have hw₂_pos : ∀ b, 0 < w₂ b := fun b => sumListBool_pos xs₂ hp₂ _
            have hw₁_num : w₁ true = sumListBool V (fun σ => W₁ σ * fg σ) curr₁ := by
              dsimp only [V, sumListBool]
              have h0 : sumListBool xs₁ (fun σ => W₁ σ * fg σ) (Function.update curr₁ y false) = 0 := by
                have hm := sumListBool_mul_indep xs₁ (W := W₁) (g := fg)
                  (Function.update curr₁ y false) fun σ hσ => by
                    dsimp only [fg]
                    rw [hσ y (fun hm => hy_not_xs₂ (List.mem_filter.mp hm).1), Function.update_self]
                rw [hm]; simp [fg]
              have h1 : sumListBool xs₁ (fun σ => W₁ σ * fg σ) (Function.update curr₁ y true) = w₁ true := by
                have hm := sumListBool_mul_indep xs₁ (W := W₁) (g := fg)
                  (Function.update curr₁ y true) fun σ hσ => by
                    dsimp only [fg]
                    rw [hσ y (fun hm => hy_not_xs₂ (List.mem_filter.mp hm).1), Function.update_self]
                rw [hm]; simp [fg, w₁]
              rw [h0, h1, zero_add]
            have hw₁_den : w₁ false + w₁ true = sumListBool V W₁ curr₁ := rfl
            have hw₂_den : w₂ false + w₂ true = sumListBool cs (sumListBool V W₂) curr₂ := by
              have hp2 : (y :: xs₂).Perm (cs ++ V) :=
                (hperm.cons y).trans List.perm_middle.symm
              change sumListBool (y :: xs₂) W₂ curr₂ = _
              rw [sumListBool_perm hp2 W₂ curr₂, sumListBool_append]
            have hw₂_num : w₂ true = sumListBool cs (sumListBool V (fun σ => W₂ σ * fg σ)) curr₂ := by
              have hp2 : (y :: xs₂).Perm (cs ++ V) :=
                (hperm.cons y).trans List.perm_middle.symm
              have h0 : sumListBool xs₂ (fun σ => W₂ σ * fg σ) (Function.update curr₂ y false) = 0 := by
                have hm := sumListBool_mul_indep xs₂ (W := W₂) (g := fg)
                  (Function.update curr₂ y false) fun σ hσ => by
                    dsimp only [fg]; rw [hσ y hy_not_xs₂, Function.update_self]
                rw [hm]; simp [fg]
              have h1 : sumListBool xs₂ (fun σ => W₂ σ * fg σ) (Function.update curr₂ y true) = w₂ true := by
                have hm := sumListBool_mul_indep xs₂ (W := W₂) (g := fg)
                  (Function.update curr₂ y true) fun σ hσ => by
                    dsimp only [fg]; rw [hσ y hy_not_xs₂, Function.update_self]
                rw [hm]; simp [fg, w₂]
              have hsum : w₂ true = sumListBool (y :: xs₂) (fun σ => W₂ σ * fg σ) curr₂ := by
                dsimp only [sumListBool]; rw [h0, h1, zero_add]
              rw [hsum, sumListBool_perm hp2 _ curr₂, sumListBool_append]
            -- Show `w₂ true / (w₂ false + w₂ true) ≤ w₁ true / (w₁ false + w₁ true)`
            have hexp_le : w₂ true / (w₂ false + w₂ true) ≤ w₁ true / (w₁ false + w₁ true) := by
              rw [hw₁_den, hw₁_num, hw₂_den, hw₂_num]
              set rhs := sumListBool V (fun σ => W₁ σ * fg σ) curr₁ / sumListBool V W₁ curr₁
              have hZ2_cs : 0 < sumListBool cs (sumListBool V W₂) curr₂ :=
                sumListBool_pos cs (sumListBool_pos V hp₂) curr₂
              rw [div_le_iff₀ hZ2_cs, ← sumListBool_const_mul cs rhs (sumListBool V W₂) curr₂]
              refine sumListBool_mono cs curr₂ fun σ₂ hσ₂_out => ?_
              have hZV2 : 0 < sumListBool V W₂ σ₂ := sumListBool_pos V hp₂ σ₂
              rw [← div_le_iff₀ hZV2]
              let W₁' : (Site d → Bool) → ℝ :=
                fun σ => W₁ (fun z => if z ∈ V.toFinset then σ z else curr₁ z)
              have hp₁' : ∀ σ, 0 < W₁' σ := fun _ => hp₁ _
              have hW₁'_den : sumListBool V W₁' σ₂ = sumListBool V W₁ curr₁ :=
                sumListBool_congr V σ₂ curr₁ fun τ₁ τ₂ _ h2 hsame => by
                  dsimp only [W₁']
                  congr 1; funext z
                  by_cases hz : z ∈ V.toFinset
                  · simp only [hz, ↓reduceIte]; exact hsame z (List.mem_toFinset.mp hz)
                  · simp only [hz, ↓reduceIte]
                    exact (h2 z (fun hm => hz (List.mem_toFinset.mpr hm))).symm
              have hW₁'_num : sumListBool V (fun σ => W₁' σ * fg σ) σ₂ =
                  sumListBool V (fun σ => W₁ σ * fg σ) curr₁ :=
                sumListBool_congr V σ₂ curr₁ fun τ₁ τ₂ _ h2 hsame => by
                  have hfy : fg τ₁ = fg τ₂ := by
                    dsimp only [fg]
                    rw [hsame y List.mem_cons_self]
                  have hw : W₁' τ₁ = W₁ τ₂ := by
                    dsimp only [W₁']
                    congr 1; funext z
                    by_cases hz : z ∈ V.toFinset
                    · simp only [hz, ↓reduceIte]; exact hsame z (List.mem_toFinset.mp hz)
                    · simp only [hz, ↓reduceIte]
                      exact (h2 z (fun hm => hz (List.mem_toFinset.mpr hm))).symm
                  rw [hw, hfy]
              dsimp only [rhs]
              rw [← hW₁'_den, ← hW₁'_num]
              have hV_sub_Λ₁ : ∀ z ∈ V.toFinset, z ∈ Λ₁ := by
                intro z hz
                rcases List.mem_cons.mp (List.mem_toFinset.mp hz) with rfl | hm
                · exact hyΛ₁
                · exact of_decide_eq_true (List.mem_filter.mp hm).2
              have hlsm_V : LogSupermodBoolOn V.toFinset W₁' σ₂ := by
                intro σ _ a ha b hb hab
                let σ_base : Site d → Bool := fun z => if z ∈ V.toFinset then σ z else curr₁ z
                have hupd2 : ∀ (b₁ b₂ : Bool),
                    (fun z => if z ∈ V.toFinset then
                      Function.update (Function.update σ a b₁) b b₂ z else curr₁ z) =
                    Function.update (Function.update σ_base a b₁) b b₂ := by
                  intro b₁ b₂; funext z
                  by_cases hzb : z = b
                  · subst hzb; simp [hb]
                  · by_cases hza : z = a
                    · subst hza; simp [ha, hzb]
                    · simp [σ_base, hza, hzb]
                dsimp only [W₁']
                rw [hupd2, hupd2, hupd2, hupd2]
                exact hlsm₁ σ_base σ_base (fun _ _ => rfl)
                  a (hV_sub_Λ₁ a ha) b (hV_sub_Λ₁ b hb) hab
              have hratio_V : RatioAntiBoolOn V.toFinset σ₂ W₂ W₁' := by
                intro σ hσ_out i hi
                have hiΛ₁ : i ∈ Λ₁ := hV_sub_Λ₁ i hi
                have h1 : W₂ (Function.update σ i true) * W₁ (Function.update σ i false) ≤
                    W₂ (Function.update σ i false) * W₁ (Function.update σ i true) :=
                  hratio σ i hiΛ₁
                -- Now raise exterior coordinates in `Λ₁ \ V` from `σ` (`= curr₂`) to `curr₁`!
                let σ_ext : Site d → Bool := fun z => if z ∈ V.toFinset then σ z else curr₁ z
                have hle_ext : ∀ z ∈ Λ₁, z ∉ V.toFinset → σ z ≤ curr₁ z := by
                  intro z hz₁ hzV
                  have hzy : z ≠ y := fun hEq =>
                    hzV (List.mem_toFinset.mpr (List.mem_cons.mpr (Or.inl hEq)))
                  have hz_not_xs₁ : z ∉ xs₁ := fun hm =>
                    hzV (List.mem_toFinset.mpr (List.mem_cons.mpr (Or.inr hm)))
                  have hz_not_xs₂ : z ∉ xs₂ := fun hm =>
                    hz_not_xs₁ (List.mem_filter.mpr ⟨hm, decide_eq_true hz₁⟩)
                  have hz_not_cs : z ∉ cs := fun hm => hz_not_xs₂ (List.mem_filter.mp hm).1
                  rw [hσ_out z hzV, hσ₂_out z hz_not_cs]
                  exact hprev z hz₁ fun hm => by
                    rcases List.mem_cons.mp hm with hEq | hm'
                    · exact hzy hEq
                    · exact hz_not_xs₂ hm'
                -- Telescope `Λ₁ \ V` from `σ` to `σ_ext` using `LogSupermodBoolOn Λ₁ W₁`!
                let rem := (sortedSites Λ₁).filter (fun z => !decide (z ∈ V.toFinset))
                have htele : ∀ (zs : List (Site d)),
                    (∀ z ∈ zs, z ∈ Λ₁ ∧ z ∉ V.toFinset) →
                    ∀ (w : Site d → Bool), (∀ z ∈ zs, w z ≤ curr₁ z) →
                    let w' := zs.foldr (fun z acc => Function.update acc z (curr₁ z)) w
                    W₁ (Function.update w i false) * W₁ (Function.update w' i true) ≥
                      W₁ (Function.update w' i false) * W₁ (Function.update w i true) := by
                  intro zs
                  induction zs with
                  | nil =>
                      intro _ w _
                      dsimp only [List.foldr_nil]
                      linarith [mul_comm (W₁ (Function.update w i false))
                        (W₁ (Function.update w i true))]
                  | cons z zs ihz =>
                      intro hzs w hw_le
                      let w₁ := zs.foldr (fun a acc => Function.update acc a (curr₁ a)) w
                      have hstep1 := ihz (fun a ha => hzs a (List.mem_cons_of_mem z ha))
                        w (fun a ha => hw_le a (List.mem_cons_of_mem z ha))
                      dsimp only at hstep1
                      rcases hzs z List.mem_cons_self with ⟨hzΛ₁, hzV⟩
                      have hiz : i ≠ z := fun hEq => hzV (hEq ▸ hi)
                      let w₂ := Function.update w₁ z (curr₁ z)
                      have hstep2 : W₁ (Function.update w₂ i false) * W₁ (Function.update w₁ i true) ≤
                          W₁ (Function.update w₁ i false) * W₁ (Function.update w₂ i true) := by
                        by_cases hmem : z ∈ zs
                        · have hw1z : w₁ z = curr₁ z := foldr_update_of_mem zs curr₁ w hmem
                          have heq : w₂ = w₁ := by
                            dsimp only [w₂]; rw [← hw1z, Function.update_eq_self]
                          rw [heq]
                        · have hw1z : w₁ z = w z := foldr_update_of_notMem zs curr₁ w hmem
                          have hle_z : w₁ z ≤ curr₁ z := by
                            rw [hw1z]; exact hw_le z List.mem_cons_self
                          cases hwz : w₁ z <;> cases hcz : curr₁ z
                          · have heq : w₂ = w₁ := by
                              dsimp only [w₂]; rw [hcz, ← hwz, Function.update_eq_self]
                            rw [heq]
                          · have hl := hlsm₁ w₁ w₁ (fun _ _ => rfl) i hiΛ₁ z hzΛ₁ hiz
                            have hc1 : Function.update (Function.update w₁ i false) z false =
                                Function.update w₁ i false := by
                              rw [Function.update_comm hiz, ← hwz, Function.update_eq_self]
                            have hc2 : Function.update (Function.update w₁ i true) z false =
                                Function.update w₁ i true := by
                              rw [Function.update_comm hiz, ← hwz, Function.update_eq_self]
                            have hc3 : Function.update (Function.update w₁ i false) z true =
                                Function.update w₂ i false := by
                              dsimp only [w₂]; rw [hcz, Function.update_comm hiz]
                            have hc4 : Function.update (Function.update w₁ i true) z true =
                                Function.update w₂ i true := by
                              dsimp only [w₂]; rw [hcz, Function.update_comm hiz]
                            rw [hc1, hc2, hc3, hc4] at hl
                            linarith
                          · rw [hwz, hcz] at hle_z; nomatch hle_z
                          · have heq : w₂ = w₁ := by
                              dsimp only [w₂]; rw [hcz, ← hwz, Function.update_eq_self]
                            rw [heq]
                      change W₁ (Function.update w i false) * W₁ (Function.update w₁ i true) ≥
                        W₁ (Function.update w₁ i false) * W₁ (Function.update w i true) at hstep1
                      have hp_mid2 := hp₁ (Function.update w₁ i true)
                      have hm1 := mul_le_mul_of_nonneg_right hstep2 (hp₁ (Function.update w i true)).le
                      have hm2 := mul_le_mul_of_nonneg_left hstep1.le (hp₁ (Function.update w₂ i true)).le
                      have hcomb : (W₁ (Function.update w₂ i false) * W₁ (Function.update w i true)) *
                          W₁ (Function.update w₁ i true) ≤
                          (W₁ (Function.update w i false) * W₁ (Function.update w₂ i true)) *
                          W₁ (Function.update w₁ i true) := by linarith
                      exact (le_of_mul_le_mul_right hcomb hp_mid2).ge
                have hrem_sub : ∀ z ∈ rem, z ∈ Λ₁ ∧ z ∉ V.toFinset := by
                  intro z hz
                  rcases List.mem_filter.mp hz with ⟨hz1, hz2⟩
                  refine ⟨mem_sortedSites.mp hz1, fun hV => ?_⟩
                  simp [hV] at hz2
                have htr := htele rem hrem_sub σ fun z hz =>
                  hle_ext z (hrem_sub z hz).1 (hrem_sub z hz).2
                dsimp only at htr
                let w_end := rem.foldr (fun z acc => Function.update acc z (curr₁ z)) σ
                change W₁ (Function.update σ i false) * W₁ (Function.update w_end i true) ≥
                  W₁ (Function.update w_end i false) * W₁ (Function.update σ i true) at htr
                have hW1_eq : ∀ b : Bool,
                    W₁' (Function.update σ i b) = W₁ (Function.update w_end i b) := by
                  intro b
                  dsimp only [W₁']
                  refine hdep₁ _ _ fun z hz₁ => ?_
                  by_cases hzi : z = i
                  · subst hzi; simp [hi]
                  · simp only [Function.update_of_ne hzi]
                    by_cases hzV : z ∈ V.toFinset
                    · simp only [hzV, ↓reduceIte]
                      have hnot_rem : z ∉ rem := fun hm => (hrem_sub z hm).2 hzV
                      exact (foldr_update_of_notMem rem curr₁ σ hnot_rem).symm
                    · simp only [hzV, ↓reduceIte]
                      have hmem_rem : z ∈ rem := List.mem_filter.mpr
                        ⟨mem_sortedSites.mpr hz₁, by simp [hzV]⟩
                      exact (foldr_update_of_mem rem curr₁ σ hmem_rem).symm
                rw [hW1_eq false, hW1_eq true]
                have hm1 := mul_le_mul_of_nonneg_right h1 (hp₁ (Function.update w_end i false)).le
                have hm2 := mul_le_mul_of_nonneg_left htr.le (hp₂ (Function.update σ i false)).le
                have hcomb : (W₂ (Function.update σ i true) * W₁ (Function.update w_end i false)) *
                    W₁ (Function.update σ i false) ≤
                    (W₂ (Function.update σ i false) * W₁ (Function.update w_end i true)) *
                    W₁ (Function.update σ i false) := by linarith
                exact le_of_mul_le_mul_right hcomb (hp₁ (Function.update σ i false))
              have hfg_mono : MonotoneBoolOn V.toFinset σ₂ fg := by
                intro τ₁ τ₂ _ _ hle
                dsimp only [fg]
                have hyV : y ∈ V.toFinset := List.mem_toFinset.mpr List.mem_cons_self
                have hly := hle y hyV
                cases h1y : τ₁ y <;> cases h2y : τ₂ y
                · simp
                · norm_num
                · rw [h1y, h2y] at hly; nomatch hly
                · simp
              exact holley_sumListBool V hV_nodup hp₂ hp₁' σ₂ hratio_V (Or.inr hlsm_V) hfg_mono
            have ht_le : t₁ ≤ t₂ := by
              have hs1 : t₁ = 1 - w₁ true / (w₁ false + w₁ true) := by
                change signThresh w₁ = _
                unfold signThresh
                have hne := (add_pos (hw₁_pos false) (hw₁_pos true)).ne'
                field_simp; ring
              have hs2 : t₂ = 1 - w₂ true / (w₂ false + w₂ true) := by
                change signThresh w₂ = _
                unfold signThresh
                have hne := (add_pos (hw₂_pos false) (hw₂_pos true)).ne'
                field_simp; ring
              rw [hs1, hs2]; linarith
            dsimp only [val₂, val₁]
            by_cases h2 : t₂ < q y
            · have h1 : t₁ < q y := lt_of_le_of_lt ht_le h2
              simp [h2, h1]
            · simp [h2]
          exact ih hnodup_xs₂ hsub₂' (Function.update curr₂ y val₂) (Function.update curr₁ y val₁)
            fun z hz₁ hz_not => by
              by_cases hzy : z = y
              · subst hzy; simp [hval_le]
              · simp only [Function.update_of_ne hzy]
                exact hprev z hz₁ fun hm => by
                  rcases List.mem_cons.mp hm with hEq | hm'
                  · exact hzy hEq
                  · exact hz_not hm'
        · have hfilt : (y :: xs₂).filter (fun z => decide (z ∈ Λ₁)) =
              xs₂.filter (fun z => decide (z ∈ Λ₁)) := by
            simp [List.filter, decide_eq_false hyΛ₁]
          rw [hfilt]
          dsimp only [seqListBool]
          exact ih hnodup_xs₂ hsub₂' (Function.update curr₂ y val₂) curr₁
            fun z hz₁ hz_not => by
              have hzy : z ≠ y := fun hEq => hyΛ₁ (hEq ▸ hz₁)
              rw [Function.update_of_ne hzy]
              exact hprev z hz₁ fun hm => by
                rcases List.mem_cons.mp hm with hEq | hm'
                · exact hzy hEq
                · exact hz_not hm'
  exact hmain (sortedSites Λ₂) (sortedSites_nodup Λ₂) (fun z hz => mem_sortedSites.mp hz)
    (fun _ => false) (fun _ => false) (fun _ _ _ => le_rfl) x hx

/-- **Lower Subset Boolean Quantile Coupling (`Λ₁ ⊆ Λ₂`)**:
If `W₁` is likelihood-ratio dominated by `W₂` on `Λ₁` (for all exterior spins in `Λ₂ \ Λ₁`) and
`W₁` is Boolean log-supermodular on `Λ₁`, then `cubeSignSample Λ₁ W₁ q x ≤ cubeSignSample Λ₂ W₂ q x`
for EVERY `q : Site d → ℝ` and `x ∈ Λ₁` (proved via spin-flip duality `σ ↦ !σ`? No—wait:
if we flip `!σ` AND `1 - q`, ties could differ, so let's prove it directly by the exact symmetric
list induction so NO tie hypothesis is needed!). -/
theorem cubeSignSample_ge_of_subset_ratio {d : ℕ} {Λ₁ Λ₂ : Finset (Site d)} (hsub : Λ₁ ⊆ Λ₂)
    {W₁ W₂ : (Site d → Bool) → ℝ}
    (hp₁ : ∀ σ, 0 < W₁ σ) (hp₂ : ∀ σ, 0 < W₂ σ)
    (hdep₁ : ∀ σ₁ σ₂, (∀ z ∈ Λ₁, σ₁ z = σ₂ z) → W₁ σ₁ = W₁ σ₂)
    (hlsm₁ : ∀ σ₀, LogSupermodBoolOn Λ₁ W₁ σ₀)
    (hratio : ∀ σ, ∀ i ∈ Λ₁,
      W₁ (Function.update σ i true) * W₂ (Function.update σ i false) ≤
        W₁ (Function.update σ i false) * W₂ (Function.update σ i true))
    (q : Site d → ℝ) {x : Site d} (hx : x ∈ Λ₁) :
    cubeSignSample Λ₁ W₁ q x ≤ cubeSignSample Λ₂ W₂ q x := by
  unfold cubeSignSample
  rw [sortedSites_subset_filter hsub]
  have hmain : ∀ (xs₂ : List (Site d)), xs₂.Nodup → (∀ z ∈ xs₂, z ∈ Λ₂) →
      ∀ (curr₁ curr₂ : Site d → Bool),
      (∀ z ∈ Λ₁, z ∉ xs₂ → curr₁ z ≤ curr₂ z) →
      ∀ x ∈ Λ₁,
        seqListBool (xs₂.filter (fun z => decide (z ∈ Λ₁))) W₁ q curr₁ x ≤
          seqListBool xs₂ W₂ q curr₂ x := by
    intro xs₂
    induction xs₂ with
    | nil =>
        intro _ _ curr₁ curr₂ hprev x hx₁
        exact hprev x hx₁ (fun h => nomatch h)
    | cons y xs₂ ih =>
        intro hnodup hsub₂ curr₁ curr₂ hprev
        rcases List.nodup_cons.mp hnodup with ⟨hy_not_xs₂, hnodup_xs₂⟩
        have hsub₂' : ∀ z ∈ xs₂, z ∈ Λ₂ := fun z hz => hsub₂ z (List.mem_cons_of_mem y hz)
        let t₂ := signThresh (fun b => sumListBool xs₂ W₂ (Function.update curr₂ y b))
        let val₂ := decide (t₂ < q y)
        by_cases hyΛ₁ : y ∈ Λ₁
        · have hfilt : (y :: xs₂).filter (fun z => decide (z ∈ Λ₁)) =
              y :: xs₂.filter (fun z => decide (z ∈ Λ₁)) := by
            simp [List.filter, decide_eq_true hyΛ₁]
          rw [hfilt]
          dsimp only [seqListBool]
          let xs₁ := xs₂.filter (fun z => decide (z ∈ Λ₁))
          let cs := xs₂.filter (fun z => !decide (z ∈ Λ₁))
          let t₁ := signThresh (fun b => sumListBool xs₁ W₁ (Function.update curr₁ y b))
          let val₁ := decide (t₁ < q y)
          have hval_le : val₁ ≤ val₂ := by
            have hperm : xs₂.Perm (cs ++ xs₁) := by
              simpa [cs, xs₁] using
                (List.filter_append_perm (fun z => !decide (z ∈ Λ₁)) xs₂).symm
            let V : List (Site d) := y :: xs₁
            have hV_nodup : V.Nodup := List.nodup_cons.mpr
              ⟨fun hm => hy_not_xs₂ (List.mem_filter.mp hm).1, hnodup_xs₂.filter _⟩
            let fg : (Site d → Bool) → ℝ := fun σ => if σ y then 1 else 0
            let w₁ : Bool → ℝ := fun b => sumListBool xs₁ W₁ (Function.update curr₁ y b)
            let w₂ : Bool → ℝ := fun b => sumListBool xs₂ W₂ (Function.update curr₂ y b)
            have hw₁_pos : ∀ b, 0 < w₁ b := fun b => sumListBool_pos xs₁ hp₁ _
            have hw₂_pos : ∀ b, 0 < w₂ b := fun b => sumListBool_pos xs₂ hp₂ _
            have hw₁_num : w₁ true = sumListBool V (fun σ => W₁ σ * fg σ) curr₁ := by
              dsimp only [V, sumListBool]
              have h0 : sumListBool xs₁ (fun σ => W₁ σ * fg σ) (Function.update curr₁ y false) = 0 := by
                have hm := sumListBool_mul_indep xs₁ (W := W₁) (g := fg)
                  (Function.update curr₁ y false) fun σ hσ => by
                    dsimp only [fg]
                    rw [hσ y (fun hm => hy_not_xs₂ (List.mem_filter.mp hm).1), Function.update_self]
                rw [hm]; simp [fg]
              have h1 : sumListBool xs₁ (fun σ => W₁ σ * fg σ) (Function.update curr₁ y true) = w₁ true := by
                have hm := sumListBool_mul_indep xs₁ (W := W₁) (g := fg)
                  (Function.update curr₁ y true) fun σ hσ => by
                    dsimp only [fg]
                    rw [hσ y (fun hm => hy_not_xs₂ (List.mem_filter.mp hm).1), Function.update_self]
                rw [hm]; simp [fg, w₁]
              rw [h0, h1, zero_add]
            have hw₁_den : w₁ false + w₁ true = sumListBool V W₁ curr₁ := rfl
            have hw₂_den : w₂ false + w₂ true = sumListBool cs (sumListBool V W₂) curr₂ := by
              have hp2 : (y :: xs₂).Perm (cs ++ V) :=
                (hperm.cons y).trans List.perm_middle.symm
              change sumListBool (y :: xs₂) W₂ curr₂ = _
              rw [sumListBool_perm hp2 W₂ curr₂, sumListBool_append]
            have hw₂_num : w₂ true = sumListBool cs (sumListBool V (fun σ => W₂ σ * fg σ)) curr₂ := by
              have hp2 : (y :: xs₂).Perm (cs ++ V) :=
                (hperm.cons y).trans List.perm_middle.symm
              have h0 : sumListBool xs₂ (fun σ => W₂ σ * fg σ) (Function.update curr₂ y false) = 0 := by
                have hm := sumListBool_mul_indep xs₂ (W := W₂) (g := fg)
                  (Function.update curr₂ y false) fun σ hσ => by
                    dsimp only [fg]; rw [hσ y hy_not_xs₂, Function.update_self]
                rw [hm]; simp [fg]
              have h1 : sumListBool xs₂ (fun σ => W₂ σ * fg σ) (Function.update curr₂ y true) = w₂ true := by
                have hm := sumListBool_mul_indep xs₂ (W := W₂) (g := fg)
                  (Function.update curr₂ y true) fun σ hσ => by
                    dsimp only [fg]; rw [hσ y hy_not_xs₂, Function.update_self]
                rw [hm]; simp [fg, w₂]
              have hsum : w₂ true = sumListBool (y :: xs₂) (fun σ => W₂ σ * fg σ) curr₂ := by
                dsimp only [sumListBool]; rw [h0, h1, zero_add]
              rw [hsum, sumListBool_perm hp2 _ curr₂, sumListBool_append]
            have hexp_le : w₁ true / (w₁ false + w₁ true) ≤ w₂ true / (w₂ false + w₂ true) := by
              rw [hw₁_den, hw₁_num, hw₂_den, hw₂_num]
              set lhs := sumListBool V (fun σ => W₁ σ * fg σ) curr₁ / sumListBool V W₁ curr₁
              have hZ2_cs : 0 < sumListBool cs (sumListBool V W₂) curr₂ :=
                sumListBool_pos cs (sumListBool_pos V hp₂) curr₂
              rw [le_div_iff₀ hZ2_cs, ← sumListBool_const_mul cs lhs (sumListBool V W₂) curr₂]
              refine sumListBool_mono cs curr₂ fun σ₂ hσ₂_out => ?_
              have hZV2 : 0 < sumListBool V W₂ σ₂ := sumListBool_pos V hp₂ σ₂
              rw [← le_div_iff₀ hZV2]
              let W₁' : (Site d → Bool) → ℝ :=
                fun σ => W₁ (fun z => if z ∈ V.toFinset then σ z else curr₁ z)
              have hp₁' : ∀ σ, 0 < W₁' σ := fun _ => hp₁ _
              have hW₁'_den : sumListBool V W₁' σ₂ = sumListBool V W₁ curr₁ :=
                sumListBool_congr V σ₂ curr₁ fun τ₁ τ₂ _ h2 hsame => by
                  dsimp only [W₁']
                  congr 1; funext z
                  by_cases hz : z ∈ V.toFinset
                  · simp only [hz, ↓reduceIte]; exact hsame z (List.mem_toFinset.mp hz)
                  · simp only [hz, ↓reduceIte]
                    exact (h2 z (fun hm => hz (List.mem_toFinset.mpr hm))).symm
              have hW₁'_num : sumListBool V (fun σ => W₁' σ * fg σ) σ₂ =
                  sumListBool V (fun σ => W₁ σ * fg σ) curr₁ :=
                sumListBool_congr V σ₂ curr₁ fun τ₁ τ₂ _ h2 hsame => by
                  have hfy : fg τ₁ = fg τ₂ := by
                    dsimp only [fg]; rw [hsame y List.mem_cons_self]
                  have hw : W₁' τ₁ = W₁ τ₂ := by
                    dsimp only [W₁']
                    congr 1; funext z
                    by_cases hz : z ∈ V.toFinset
                    · simp only [hz, ↓reduceIte]; exact hsame z (List.mem_toFinset.mp hz)
                    · simp only [hz, ↓reduceIte]
                      exact (h2 z (fun hm => hz (List.mem_toFinset.mpr hm))).symm
                  rw [hw, hfy]
              dsimp only [lhs]
              rw [← hW₁'_den, ← hW₁'_num]
              have hV_sub_Λ₁ : ∀ z ∈ V.toFinset, z ∈ Λ₁ := by
                intro z hz
                rcases List.mem_cons.mp (List.mem_toFinset.mp hz) with rfl | hm
                · exact hyΛ₁
                · exact of_decide_eq_true (List.mem_filter.mp hm).2
              have hlsm_V : LogSupermodBoolOn V.toFinset W₁' σ₂ := by
                intro σ _ a ha b hb hab
                let σ_base : Site d → Bool := fun z => if z ∈ V.toFinset then σ z else curr₁ z
                have hupd2 : ∀ (b₁ b₂ : Bool),
                    (fun z => if z ∈ V.toFinset then
                      Function.update (Function.update σ a b₁) b b₂ z else curr₁ z) =
                    Function.update (Function.update σ_base a b₁) b b₂ := by
                  intro b₁ b₂; funext z
                  by_cases hzb : z = b
                  · subst hzb; simp [hb]
                  · by_cases hza : z = a
                    · subst hza; simp [ha, hzb]
                    · simp [σ_base, hza, hzb]
                dsimp only [W₁']
                rw [hupd2, hupd2, hupd2, hupd2]
                exact hlsm₁ σ_base σ_base (fun _ _ => rfl)
                  a (hV_sub_Λ₁ a ha) b (hV_sub_Λ₁ b hb) hab
              have hratio_V : RatioAntiBoolOn V.toFinset σ₂ W₁' W₂ := by
                intro σ hσ_out i hi
                have hiΛ₁ : i ∈ Λ₁ := hV_sub_Λ₁ i hi
                have h1 : W₁ (Function.update σ i true) * W₂ (Function.update σ i false) ≤
                    W₁ (Function.update σ i false) * W₂ (Function.update σ i true) :=
                  hratio σ i hiΛ₁
                have hle_ext : ∀ z ∈ Λ₁, z ∉ V.toFinset → curr₁ z ≤ σ z := by
                  intro z hz₁ hzV
                  have hzy : z ≠ y := fun hEq =>
                    hzV (List.mem_toFinset.mpr (List.mem_cons.mpr (Or.inl hEq)))
                  have hz_not_xs₁ : z ∉ xs₁ := fun hm =>
                    hzV (List.mem_toFinset.mpr (List.mem_cons.mpr (Or.inr hm)))
                  have hz_not_xs₂ : z ∉ xs₂ := fun hm =>
                    hz_not_xs₁ (List.mem_filter.mpr ⟨hm, decide_eq_true hz₁⟩)
                  have hz_not_cs : z ∉ cs := fun hm => hz_not_xs₂ (List.mem_filter.mp hm).1
                  rw [hσ_out z hzV, hσ₂_out z hz_not_cs]
                  exact hprev z hz₁ fun hm => by
                    rcases List.mem_cons.mp hm with hEq | hm'
                    · exact hzy hEq
                    · exact hz_not_xs₂ hm'
                let rem := (sortedSites Λ₁).filter (fun z => !decide (z ∈ V.toFinset))
                let σ_init : Site d → Bool := fun z => if z ∈ V.toFinset then σ z else curr₁ z
                have htele : ∀ (zs : List (Site d)),
                    (∀ z ∈ zs, z ∈ Λ₁ ∧ z ∉ V.toFinset) →
                    ∀ (w : Site d → Bool), (∀ z ∈ zs, w z ≤ σ z) →
                    let w' := zs.foldr (fun z acc => Function.update acc z (σ z)) w
                    W₁ (Function.update w i true) * W₁ (Function.update w' i false) ≤
                      W₁ (Function.update w i false) * W₁ (Function.update w' i true) := by
                  intro zs
                  induction zs with
                  | nil =>
                      intro _ w _
                      dsimp only [List.foldr_nil]
                      linarith [mul_comm (W₁ (Function.update w i true))
                        (W₁ (Function.update w i false))]
                  | cons z zs ihz =>
                      intro hzs w hw_le
                      let w₁ := zs.foldr (fun a acc => Function.update acc a (σ a)) w
                      have hstep1 := ihz (fun a ha => hzs a (List.mem_cons_of_mem z ha))
                        w (fun a ha => hw_le a (List.mem_cons_of_mem z ha))
                      dsimp only at hstep1
                      rcases hzs z List.mem_cons_self with ⟨hzΛ₁, hzV⟩
                      have hiz : i ≠ z := fun hEq => hzV (hEq ▸ hi)
                      let w₂ := Function.update w₁ z (σ z)
                      have hstep2 : W₁ (Function.update w₁ i true) * W₁ (Function.update w₂ i false) ≤
                          W₁ (Function.update w₁ i false) * W₁ (Function.update w₂ i true) := by
                        by_cases hmem : z ∈ zs
                        · have hw1z : w₁ z = σ z := foldr_update_of_mem zs σ w hmem
                          have heq : w₂ = w₁ := by
                            dsimp only [w₂]; rw [← hw1z, Function.update_eq_self]
                          rw [heq]
                          linarith [mul_comm (W₁ (Function.update w₁ i true))
                            (W₁ (Function.update w₁ i false))]
                        · have hw1z : w₁ z = w z := foldr_update_of_notMem zs σ w hmem
                          have hle_z : w₁ z ≤ σ z := by
                            rw [hw1z]; exact hw_le z List.mem_cons_self
                          cases hwz : w₁ z <;> cases hsz : σ z
                          · have heq : w₂ = w₁ := by
                              dsimp only [w₂]; rw [hsz, ← hwz, Function.update_eq_self]
                            rw [heq]
                            linarith [mul_comm (W₁ (Function.update w₁ i true))
                              (W₁ (Function.update w₁ i false))]
                          · have hl := hlsm₁ w₁ w₁ (fun _ _ => rfl) i hiΛ₁ z hzΛ₁ hiz
                            have hc1 : Function.update (Function.update w₁ i false) z false =
                                Function.update w₁ i false := by
                              rw [Function.update_comm hiz, ← hwz, Function.update_eq_self]
                            have hc2 : Function.update (Function.update w₁ i true) z false =
                                Function.update w₁ i true := by
                              rw [Function.update_comm hiz, ← hwz, Function.update_eq_self]
                            have hc3 : Function.update (Function.update w₁ i false) z true =
                                Function.update w₂ i false := by
                              dsimp only [w₂]; rw [hsz, Function.update_comm hiz]
                            have hc4 : Function.update (Function.update w₁ i true) z true =
                                Function.update w₂ i true := by
                              dsimp only [w₂]; rw [hsz, Function.update_comm hiz]
                            rw [hc1, hc2, hc3, hc4] at hl
                            linarith
                          · rw [hwz, hsz] at hle_z; nomatch hle_z
                          · have heq : w₂ = w₁ := by
                              dsimp only [w₂]; rw [hsz, ← hwz, Function.update_eq_self]
                            rw [heq]
                            linarith [mul_comm (W₁ (Function.update w₁ i true))
                              (W₁ (Function.update w₁ i false))]
                      change W₁ (Function.update w i true) * W₁ (Function.update w₁ i false) ≤
                        W₁ (Function.update w i false) * W₁ (Function.update w₁ i true) at hstep1
                      have hm1 := mul_le_mul_of_nonneg_right hstep1 (hp₁ (Function.update w₂ i false)).le
                      have hm2 := mul_le_mul_of_nonneg_left hstep2 (hp₁ (Function.update w i false)).le
                      have hcomb : (W₁ (Function.update w i true) * W₁ (Function.update w₂ i false)) *
                          W₁ (Function.update w₁ i false) ≤
                          (W₁ (Function.update w i false) * W₁ (Function.update w₂ i true)) *
                          W₁ (Function.update w₁ i false) := by nlinarith
                      exact le_of_mul_le_mul_right hcomb (hp₁ (Function.update w₁ i false))
                have hrem_sub : ∀ z ∈ rem, z ∈ Λ₁ ∧ z ∉ V.toFinset := by
                  intro z hz
                  rcases List.mem_filter.mp hz with ⟨hz1, hz2⟩
                  refine ⟨mem_sortedSites.mp hz1, fun hV => ?_⟩
                  simp [hV] at hz2
                have htr := htele rem hrem_sub σ_init fun z hz => by
                  rcases hrem_sub z hz with ⟨hz₁, hzV⟩
                  simp only [σ_init, hzV, ↓reduceIte]
                  exact hle_ext z hz₁ hzV
                dsimp only at htr
                let w_end := rem.foldr (fun z acc => Function.update acc z (σ z)) σ_init
                change W₁ (Function.update σ_init i true) * W₁ (Function.update w_end i false) ≤
                  W₁ (Function.update σ_init i false) * W₁ (Function.update w_end i true) at htr
                have hW1_init : ∀ b : Bool,
                    W₁' (Function.update σ i b) = W₁ (Function.update σ_init i b) := by
                  intro b; dsimp only [W₁']
                  congr 1; funext z
                  by_cases hzi : z = i
                  · subst hzi; simp [hi]
                  · simp [σ_init, hzi]
                have hW1_end : ∀ b : Bool,
                    W₁ (Function.update w_end i b) = W₁ (Function.update σ i b) := by
                  intro b
                  refine hdep₁ _ _ fun z hz₁ => ?_
                  by_cases hzi : z = i
                  · subst hzi; simp
                  · simp only [Function.update_of_ne hzi]
                    by_cases hzV : z ∈ V.toFinset
                    · have hnot_rem : z ∉ rem := fun hm => (hrem_sub z hm).2 hzV
                      dsimp only [w_end]
                      rw [foldr_update_of_notMem rem σ σ_init hnot_rem]
                      simp only [σ_init, hzV, ↓reduceIte]
                    · have hmem_rem : z ∈ rem := List.mem_filter.mpr
                        ⟨mem_sortedSites.mpr hz₁, by simp [hzV]⟩
                      exact foldr_update_of_mem rem σ σ_init hmem_rem
                rw [hW1_init false, hW1_init true]
                rw [hW1_end false, hW1_end true] at htr
                have hm1 := mul_le_mul_of_nonneg_right htr (hp₂ (Function.update σ i false)).le
                have hm2 := mul_le_mul_of_nonneg_left h1 (hp₁ (Function.update σ_init i false)).le
                have hcomb : (W₁ (Function.update σ_init i true) * W₂ (Function.update σ i false)) *
                    W₁ (Function.update σ i false) ≤
                    (W₁ (Function.update σ_init i false) * W₂ (Function.update σ i true)) *
                    W₁ (Function.update σ i false) := by nlinarith
                exact le_of_mul_le_mul_right hcomb (hp₁ (Function.update σ i false))
              have hfg_mono : MonotoneBoolOn V.toFinset σ₂ fg := by
                intro τ₁ τ₂ _ _ hle
                dsimp only [fg]
                have hyV : y ∈ V.toFinset := List.mem_toFinset.mpr List.mem_cons_self
                have hly := hle y hyV
                cases h1y : τ₁ y <;> cases h2y : τ₂ y
                · simp
                · norm_num
                · rw [h1y, h2y] at hly; nomatch hly
                · simp
              exact holley_sumListBool V hV_nodup hp₁' hp₂ σ₂ hratio_V (Or.inl hlsm_V) hfg_mono
            have ht_le : t₂ ≤ t₁ := by
              have hs1 : t₁ = 1 - w₁ true / (w₁ false + w₁ true) := by
                change signThresh w₁ = _
                unfold signThresh
                have hne := (add_pos (hw₁_pos false) (hw₁_pos true)).ne'
                field_simp; ring
              have hs2 : t₂ = 1 - w₂ true / (w₂ false + w₂ true) := by
                change signThresh w₂ = _
                unfold signThresh
                have hne := (add_pos (hw₂_pos false) (hw₂_pos true)).ne'
                field_simp; ring
              rw [hs1, hs2]; linarith
            dsimp only [val₁, val₂]
            by_cases h1 : t₁ < q y
            · have h2 : t₂ < q y := lt_of_le_of_lt ht_le h1
              simp [h1, h2]
            · simp [h1]
          exact ih hnodup_xs₂ hsub₂' (Function.update curr₁ y val₁) (Function.update curr₂ y val₂)
            fun z hz₁ hz_not => by
              by_cases hzy : z = y
              · subst hzy; simp [hval_le]
              · simp only [Function.update_of_ne hzy]
                exact hprev z hz₁ fun hm => by
                  rcases List.mem_cons.mp hm with hEq | hm'
                  · exact hzy hEq
                  · exact hz_not hm'
        · have hfilt : (y :: xs₂).filter (fun z => decide (z ∈ Λ₁)) =
              xs₂.filter (fun z => decide (z ∈ Λ₁)) := by
            simp [List.filter, decide_eq_false hyΛ₁]
          rw [hfilt]
          dsimp only [seqListBool]
          exact ih hnodup_xs₂ hsub₂' curr₁ (Function.update curr₂ y val₂)
            fun z hz₁ hz_not => by
              have hzy : z ≠ y := fun hEq => hyΛ₁ (hEq ▸ hz₁)
              rw [Function.update_of_ne hzy]
              exact hprev z hz₁ fun hm => by
                rcases List.mem_cons.mp hm with hEq | hm'
                · exact hzy hEq
                · exact hz_not hm'
  exact hmain (sortedSites Λ₂) (sortedSites_nodup Λ₂) (fun z hz => mem_sortedSites.mp hz)
    (fun _ => false) (fun _ => false) (fun _ _ _ => le_rfl) x hx

end CodingFKG

end XYHeisenberg
