-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Defs.Later
public import XYHeisenberg.Proofs.Interfaces
import XYHeisenberg.Proofs.Inheritance
import all XYHeisenberg.Proofs.JointTail
import all XYHeisenberg.Proofs.FKTools
import all XYHeisenberg.Proofs.Sec3AmplitudeOrder
import all XYHeisenberg.Proofs.Sec4EmbeddedIsing
import all XYHeisenberg.Proofs.StrictInteraction
import all XYHeisenberg.Proofs.PlanarGinibre
import all XYHeisenberg.Proofs.FiniteIsing
import Mathlib.Analysis.Calculus.ParametricIntegral
public import XYHeisenberg.Proofs.WindowLimit

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Classical Finset BigOperators
open scoped ENNReal BoundedContinuousFunction

namespace XYHeisenberg

namespace FKProof
/-! ## Part 3: Continuous FKG on `[0, 1]^V`, Ghost Identities, and Aligned Reference Supermodularity -/

section ContinuousFKGAndGhostSupermodularity

private abbrev I01 : Type := ↥(Set.Icc (0 : ℝ) 1)

private instance : Nonempty I01 := ⟨⟨0, by norm_num⟩⟩

private lemma i01_nonneg (r : I01) : 0 ≤ (r : ℝ) := r.2.1
private lemma i01_le_one (r : I01) : (r : ℝ) ≤ 1 := r.2.2
private lemma one_sub_i01_sq_nonneg (r : I01) : 0 ≤ 1 - (r : ℝ) ^ 2 := by
  have h0 := r.2.1
  have h1 := r.2.2
  nlinarith

@[simp] private lemma coe_i01_max (a b : I01) : ((a ⊔ b : I01) : ℝ) = max (a : ℝ) (b : ℝ) := rfl
@[simp] private lemma coe_i01_min (a b : I01) : ((a ⊓ b : I01) : ℝ) = min (a : ℝ) (b : ℝ) := rfl

private lemma continuous_integrable_compact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma integral_pos_of_continuous_pos {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {w : X → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x) :
    0 < ∫ x, w x ∂μ := by
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hw_cont.continuousOn
  have hm_pos : 0 < w x₀ := hw_pos x₀
  have hle : ∀ x : X, w x₀ ≤ w x := fun x => hx₀ (Set.mem_univ x)
  calc 0 < w x₀ := hm_pos
    _ = ∫ _x : X, w x₀ ∂μ := by simp
    _ ≤ ∫ x : X, w x ∂μ :=
        integral_mono (integrable_const _) (continuous_integrable_compact hw_cont) hle

private lemma chebyshev_weighted_i01 (ν : Measure I01) [IsProbabilityMeasure ν]
    {w : I01 → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x)
    {f g : I01 → ℝ} (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_mono : Monotone f) (hg_mono : Monotone g) :
    let Z := ∫ x, w x ∂ν
    ((∫ x, w x * f x ∂ν) / Z) * ((∫ x, w x * g x ∂ν) / Z) ≤
      (∫ x, w x * (f x * g x) ∂ν) / Z := by
  intro Z
  have hZ_pos : 0 < Z := integral_pos_of_continuous_pos ν hw_cont hw_pos
  let K : I01 × I01 → ℝ := fun p =>
    w p.1 * w p.2 * ((f p.1 - f p.2) * (g p.1 - g p.2))
  have hK_nn : ∀ p : I01 × I01, 0 ≤ K p := by
    intro ⟨x, y⟩
    refine mul_nonneg (mul_nonneg (hw_pos x).le (hw_pos y).le) ?_
    rcases le_total x y with hxy | hyx
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (hf_mono hxy)) (sub_nonpos.mpr (hg_mono hxy))
    · exact mul_nonneg (sub_nonneg.mpr (hf_mono hyx)) (sub_nonneg.mpr (hg_mono hyx))
  have h0 : 0 ≤ ∫ p, K p ∂(ν.prod ν) := integral_nonneg hK_nn
  let f1 : I01 × I01 → ℝ := fun p => (w p.1 * (f p.1 * g p.1)) * w p.2
  let f2 : I01 × I01 → ℝ := fun p => w p.1 * (w p.2 * (f p.2 * g p.2))
  let f3 : I01 × I01 → ℝ := fun p => (w p.1 * f p.1) * (w p.2 * g p.2)
  let f4 : I01 × I01 → ℝ := fun p => (w p.1 * g p.1) * (w p.2 * f p.2)
  have hf1 : Integrable f1 (ν.prod ν) := continuous_integrable_compact
    (((hw_cont.mul (hf_cont.mul hg_cont)).comp continuous_fst).mul (hw_cont.comp continuous_snd))
  have hf2 : Integrable f2 (ν.prod ν) := continuous_integrable_compact
    ((hw_cont.comp continuous_fst).mul ((hw_cont.mul (hf_cont.mul hg_cont)).comp continuous_snd))
  have hf3 : Integrable f3 (ν.prod ν) := continuous_integrable_compact
    (((hw_cont.mul hf_cont).comp continuous_fst).mul ((hw_cont.mul hg_cont).comp continuous_snd))
  have hf4 : Integrable f4 (ν.prod ν) := continuous_integrable_compact
    (((hw_cont.mul hg_cont).comp continuous_fst).mul ((hw_cont.mul hf_cont).comp continuous_snd))
  have hK_eq : (∫ p, K p ∂(ν.prod ν)) =
      ∫ p, ((f1 p + f2 p) - (f3 p + f4 p)) ∂(ν.prod ν) := by
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp [K, f1, f2, f3, f4]; ring
  rw [hK_eq,
    integral_sub (f := fun p => f1 p + f2 p) (g := fun p => f3 p + f4 p) (hf1.add hf2) (hf3.add hf4),
    integral_add (f := f1) (g := f2) hf1 hf2,
    integral_add (f := f3) (g := f4) hf3 hf4] at h0
  dsimp only [f1, f2, f3, f4] at h0
  rw [integral_prod_mul (fun x => w x * (f x * g x)) w,
    integral_prod_mul w (fun x => w x * (f x * g x)),
    integral_prod_mul (fun x => w x * f x) (fun x => w x * g x),
    integral_prod_mul (fun x => w x * g x) (fun x => w x * f x)] at h0
  have hcross : (∫ x, w x * f x ∂ν) * (∫ x, w x * g x ∂ν) ≤
      (∫ x, w x * (f x * g x) ∂ν) * Z := by
    dsimp [Z]; linarith
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hZ_pos hZ_pos) hZ_pos]
  nlinarith

private lemma fin_cons_continuous {m : ℕ} :
    Continuous (fun p : I01 × (Fin m → I01) => Fin.cons (α := fun _ => I01) p.1 p.2) :=
  continuous_pi fun j =>
    Fin.cases continuous_fst (fun i => (continuous_apply i).comp continuous_snd) j

private lemma fin_cons_mono {m : ℕ} {a b : I01} {x y : Fin m → I01}
    (hab : a ≤ b) (hxy : x ≤ y) :
    (Fin.cons a x : Fin (m + 1) → I01) ≤ Fin.cons b y := by
  intro j
  refine Fin.cases hab (fun i => hxy i) j

private lemma fin_cons_sup {m : ℕ} (a b : I01) (x y : Fin m → I01) :
    (Fin.cons a x : Fin (m + 1) → I01) ⊔ Fin.cons b y = Fin.cons (a ⊔ b) (x ⊔ y) := by
  ext j
  refine Fin.cases rfl (fun _ => rfl) j

private lemma fin_cons_inf {m : ℕ} (a b : I01) (x y : Fin m → I01) :
    (Fin.cons a x : Fin (m + 1) → I01) ⊓ Fin.cons b y = Fin.cons (a ⊓ b) (x ⊓ y) := by
  ext j
  refine Fin.cases rfl (fun _ => rfl) j

private lemma continuous_parametric_integral_compact
    {A B : Type*} [TopologicalSpace A] [CompactSpace A] [FirstCountableTopology A]
    [TopologicalSpace B] [CompactSpace B] [MeasurableSpace B] [OpensMeasurableSpace B]
    (μ : Measure B) [IsFiniteMeasure μ]
    {H : A × B → ℝ} (hH : Continuous H) :
    Continuous (fun a : A => ∫ b, H (a, b) ∂μ) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hH.continuousOn
  exact continuous_of_dominated (F := fun a b => H (a, b))
    (fun a => (hH.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun a => Eventually.of_forall fun b => hC (a, b) (Set.mem_univ _))
    (integrable_const C)
    (Eventually.of_forall fun b => hH.comp (continuous_id.prodMk continuous_const))

private theorem fkg_fin (m : ℕ)
    (ν : Fin m → Measure I01) [∀ i, IsProbabilityMeasure (ν i)]
    (W : (Fin m → I01) → ℝ) (hW_cont : Continuous W) (hW_pos : ∀ x, 0 < W x)
    (hW_super : ∀ x y : Fin m → I01, W x * W y ≤ W (x ⊔ y) * W (x ⊓ y))
    (F G : (Fin m → I01) → ℝ) (hF_cont : Continuous F) (hG_cont : Continuous G)
    (hF_mono : Monotone F) (hG_mono : Monotone G) :
    let μ := Measure.pi ν
    let Z := ∫ x, W x ∂μ
    ((∫ x, W x * F x ∂μ) / Z) * ((∫ x, W x * G x ∂μ) / Z) ≤
      (∫ x, W x * (F x * G x) ∂μ) / Z := by
  induction m with
  | zero =>
    intro μ Z
    let x₀ : Fin 0 → I01 := Fin.elim0
    have hall : ∀ x : Fin 0 → I01, x = x₀ := fun x => Subsingleton.elim x x₀
    have hZ_eq : Z = W x₀ := by
      change ∫ x, W x ∂μ = W x₀
      simp_rw [fun x => congrArg W (hall x), integral_const, probReal_univ, one_smul]
    have hWF : ∫ x, W x * F x ∂μ = W x₀ * F x₀ := by
      simp_rw [fun x => show W x * F x = W x₀ * F x₀ by rw [hall x],
        integral_const, probReal_univ, one_smul]
    have hWG : ∫ x, W x * G x ∂μ = W x₀ * G x₀ := by
      simp_rw [fun x => show W x * G x = W x₀ * G x₀ by rw [hall x],
        integral_const, probReal_univ, one_smul]
    have hWFG : ∫ x, W x * (F x * G x) ∂μ = W x₀ * (F x₀ * G x₀) := by
      simp_rw [fun x => show W x * (F x * G x) = W x₀ * (F x₀ * G x₀) by rw [hall x],
        integral_const, probReal_univ, one_smul]
    have hW0 : W x₀ ≠ 0 := (hW_pos x₀).ne'
    rw [hZ_eq, hWF, hWG, hWFG, mul_div_cancel_left₀ _ hW0, mul_div_cancel_left₀ _ hW0,
      mul_div_cancel_left₀ _ hW0]
  | succ m ih =>
    intro μ Z
    let ν' : Fin m → Measure I01 := fun i => ν i.succ
    let μ' : Measure (Fin m → I01) := Measure.pi ν'
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => I01) 0
    have hmp := measurePreserving_piFinSuccAbove ν 0
    have hν'_eq : (fun j : Fin m => ν (Fin.succAbove 0 j)) = ν' := by funext j; simp [ν']
    rw [hν'_eq] at hmp
    have he_symm_eq : ∀ p : I01 × (Fin m → I01), e.symm p = Fin.cons p.1 p.2 := fun p => by
      ext j
      refine Fin.cases ?_ (fun i => ?_) j <;> simp [e, MeasurableEquiv.piFinSuccAbove]
    have hpush_int : ∀ (H : (Fin (m + 1) → I01) → ℝ), Continuous H →
        ∫ x, H x ∂μ = ∫ a, (∫ x', H (Fin.cons a x') ∂μ') ∂(ν 0) := by
      intro H hH
      have h1 : ∫ x, H x ∂μ = ∫ p, H (e.symm p) ∂((ν 0).prod μ') := by
        rw [← hmp.map_eq, integral_map e.measurable.aemeasurable]
        · exact integral_congr_ae (Eventually.of_forall fun x => by simp)
        · have hce : Continuous e.symm := by
            rw [show (e.symm : I01 × (Fin m → I01) → _) = fun p => Fin.cons p.1 p.2 from
              funext he_symm_eq]
            exact fin_cons_continuous
          exact (hH.comp hce).aestronglyMeasurable
      rw [h1]
      simp_rw [he_symm_eq]
      exact integral_prod _ (continuous_integrable_compact (hH.comp fin_cons_continuous))
    let Z₁ : I01 → ℝ := fun a => ∫ x', W (Fin.cons a x') ∂μ'
    have hZ₁_cont : Continuous Z₁ :=
      continuous_parametric_integral_compact μ' (hW_cont.comp fin_cons_continuous)
    have hZ₁_pos : ∀ a : I01, 0 < Z₁ a := fun a =>
      integral_pos_of_continuous_pos μ'
        (hW_cont.comp (fin_cons_continuous.comp (continuous_const.prodMk continuous_id)))
        (fun x' => hW_pos (Fin.cons a x'))
    have hW_slice_super : ∀ (a : I01) (x' y' : Fin m → I01),
        W (Fin.cons a x') * W (Fin.cons a y') ≤
          W (Fin.cons a (x' ⊔ y')) * W (Fin.cons a (x' ⊓ y')) := by
      intro a x' y'
      have h := hW_super (Fin.cons a x') (Fin.cons a y')
      rwa [fin_cons_sup, fin_cons_inf, sup_idem, inf_idem] at h
    have hcond_mono : ∀ (Φ : (Fin (m + 1) → I01) → ℝ), Continuous Φ → Monotone Φ →
        let EΦ : I01 → ℝ := fun a => (∫ x', W (Fin.cons a x') * Φ (Fin.cons a x') ∂μ') / Z₁ a
        Continuous EΦ ∧ Monotone EΦ := by
      intro Φ hΦ_cont hΦ_mono EΦ
      have hnum_cont : Continuous (fun a : I01 => ∫ x', W (Fin.cons a x') * Φ (Fin.cons a x') ∂μ') :=
        continuous_parametric_integral_compact μ'
          ((hW_cont.mul hΦ_cont).comp fin_cons_continuous)
      refine ⟨hnum_cont.div hZ₁_cont (fun a => (hZ₁_pos a).ne'), ?_⟩
      intro a b hab
      let Wa : (Fin m → I01) → ℝ := fun x' => W (Fin.cons a x')
      let Wb : (Fin m → I01) → ℝ := fun x' => W (Fin.cons b x')
      let R : (Fin m → I01) → ℝ := fun x' => Wb x' / Wa x'
      have hWa_cont : Continuous Wa :=
        hW_cont.comp (fin_cons_continuous.comp (continuous_const.prodMk continuous_id))
      have hWb_cont : Continuous Wb :=
        hW_cont.comp (fin_cons_continuous.comp (continuous_const.prodMk continuous_id))
      have hR_cont : Continuous R := hWb_cont.div hWa_cont (fun x' => (hW_pos _).ne')
      have hR_mono : Monotone R := by
        intro x₁' x₂' hx'
        dsimp [R, Wa, Wb]
        rw [div_le_div_iff₀ (hW_pos _) (hW_pos _)]
        have hsup : Fin.cons (α := fun _ => I01) a x₂' ⊔ Fin.cons (α := fun _ => I01) b x₁' =
            Fin.cons (α := fun _ => I01) b x₂' := by
          rw [fin_cons_sup, sup_eq_right.mpr hab, sup_eq_left.mpr hx']
        have hinf : Fin.cons (α := fun _ => I01) a x₂' ⊓ Fin.cons (α := fun _ => I01) b x₁' =
            Fin.cons (α := fun _ => I01) a x₁' := by
          rw [fin_cons_inf, inf_eq_left.mpr hab, inf_eq_right.mpr hx']
        have h := hW_super (Fin.cons a x₂') (Fin.cons b x₁')
        rw [hsup, hinf] at h
        linarith
      let Φa : (Fin m → I01) → ℝ := fun x' => Φ (Fin.cons a x')
      have hΦa_cont : Continuous Φa :=
        hΦ_cont.comp (fin_cons_continuous.comp (continuous_const.prodMk continuous_id))
      have hΦa_mono : Monotone Φa := fun x₁' x₂' hx' => hΦ_mono (fin_cons_mono le_rfl hx')
      have hih := ih ν' Wa hWa_cont (fun x' => hW_pos _) (hW_slice_super a)
        Φa R hΦa_cont hR_cont hΦa_mono hR_mono
      have hWR : ∀ x', Wa x' * R x' = Wb x' := fun x' =>
        mul_div_cancel₀ _ (hW_pos (Fin.cons a x')).ne'
      have hWΦR : ∀ x', Wa x' * (Φa x' * R x') = Wb x' * Φa x' := fun x' => by
        calc Wa x' * (Φa x' * R x') = (Wa x' * R x') * Φa x' := by ring
          _ = Wb x' * Φa x' := by rw [hWR x']
      dsimp only at hih
      change ((∫ x', Wa x' * Φa x' ∂μ') / Z₁ a) * ((∫ x', Wa x' * R x' ∂μ') / Z₁ a) ≤
        (∫ x', Wa x' * (Φa x' * R x') ∂μ') / Z₁ a at hih
      simp_rw [hWR, hWΦR] at hih
      have hZa_pos : 0 < Z₁ a := hZ₁_pos a
      have hZb_pos : 0 < Z₁ b := hZ₁_pos b
      have hmid : EΦ a ≤ (∫ x', Wb x' * Φa x' ∂μ') / Z₁ b := by
        dsimp [EΦ, Wa, Φa, Wb] at hih ⊢
        have hratio_pos : 0 < Z₁ b / Z₁ a := div_pos hZb_pos hZa_pos
        have h1 : ((∫ x', W (Fin.cons a x') * Φ (Fin.cons a x') ∂μ') / Z₁ a) * (Z₁ b / Z₁ a) ≤
            ((∫ x', W (Fin.cons b x') * Φ (Fin.cons a x') ∂μ') / Z₁ b) * (Z₁ b / Z₁ a) := by
          calc ((∫ x', W (Fin.cons a x') * Φ (Fin.cons a x') ∂μ') / Z₁ a) * (Z₁ b / Z₁ a)
              ≤ (∫ x', W (Fin.cons b x') * Φ (Fin.cons a x') ∂μ') / Z₁ a := hih
            _ = ((∫ x', W (Fin.cons b x') * Φ (Fin.cons a x') ∂μ') / Z₁ b) * (Z₁ b / Z₁ a) := by
                field_simp [hZa_pos.ne', hZb_pos.ne']
        exact le_of_mul_le_mul_right h1 hratio_pos
      refine hmid.trans ?_
      dsimp [EΦ, Wb, Φa]
      refine div_le_div_of_nonneg_right ?_ hZb_pos.le
      refine integral_mono
        (continuous_integrable_compact (hWb_cont.mul hΦa_cont))
        (continuous_integrable_compact (hWb_cont.mul
          (hΦ_cont.comp (fin_cons_continuous.comp (continuous_const.prodMk continuous_id)))))
        fun x' => mul_le_mul_of_nonneg_left
          (hΦ_mono (fin_cons_mono hab le_rfl)) (hW_pos _).le
    let EF : I01 → ℝ := fun a => (∫ x', W (Fin.cons a x') * F (Fin.cons a x') ∂μ') / Z₁ a
    let EG : I01 → ℝ := fun a => (∫ x', W (Fin.cons a x') * G (Fin.cons a x') ∂μ') / Z₁ a
    let EFG : I01 → ℝ := fun a =>
      (∫ x', W (Fin.cons a x') * (F (Fin.cons a x') * G (Fin.cons a x')) ∂μ') / Z₁ a
    obtain ⟨hEF_cont, hEF_mono⟩ := hcond_mono F hF_cont hF_mono
    obtain ⟨hEG_cont, hEG_mono⟩ := hcond_mono G hG_cont hG_mono
    have hZ_eq : Z = ∫ a, Z₁ a ∂(ν 0) := hpush_int W hW_cont
    have hZ_pos : 0 < Z := integral_pos_of_continuous_pos μ hW_cont hW_pos
    have hWF_eq : ∫ x, W x * F x ∂μ = ∫ a, Z₁ a * EF a ∂(ν 0) := by
      rw [hpush_int (fun x => W x * F x) (hW_cont.mul hF_cont)]
      refine integral_congr_ae (Eventually.of_forall fun a => ?_)
      dsimp [EF]; exact (mul_div_cancel₀ _ (hZ₁_pos a).ne').symm
    have hWG_eq : ∫ x, W x * G x ∂μ = ∫ a, Z₁ a * EG a ∂(ν 0) := by
      rw [hpush_int (fun x => W x * G x) (hW_cont.mul hG_cont)]
      refine integral_congr_ae (Eventually.of_forall fun a => ?_)
      dsimp [EG]; exact (mul_div_cancel₀ _ (hZ₁_pos a).ne').symm
    have hWFG_eq : ∫ x, W x * (F x * G x) ∂μ = ∫ a, Z₁ a * EFG a ∂(ν 0) := by
      rw [hpush_int (fun x => W x * (F x * G x)) (hW_cont.mul (hF_cont.mul hG_cont))]
      refine integral_congr_ae (Eventually.of_forall fun a => ?_)
      dsimp [EFG]; exact (mul_div_cancel₀ _ (hZ₁_pos a).ne').symm
    have hslice_le : ∀ a : I01, EF a * EG a ≤ EFG a := fun a =>
      ih ν' (fun x' => W (Fin.cons a x'))
        (hW_cont.comp (fin_cons_continuous.comp (continuous_const.prodMk continuous_id)))
        (fun x' => hW_pos _) (hW_slice_super a)
        (fun x' => F (Fin.cons a x')) (fun x' => G (Fin.cons a x'))
        (hF_cont.comp (fin_cons_continuous.comp (continuous_const.prodMk continuous_id)))
        (hG_cont.comp (fin_cons_continuous.comp (continuous_const.prodMk continuous_id)))
        (fun _ _ h => hF_mono (fin_cons_mono le_rfl h))
        (fun _ _ h => hG_mono (fin_cons_mono le_rfl h))
    have hcheb := chebyshev_weighted_i01 (ν 0) hZ₁_cont hZ₁_pos hEF_cont hEG_cont hEF_mono hEG_mono
    rw [hWF_eq, hWG_eq, hWFG_eq, hZ_eq]
    refine hcheb.trans ?_
    refine div_le_div_of_nonneg_right ?_ (by rw [← hZ_eq]; exact hZ_pos.le)
    have hnum_FG_cont : Continuous (fun a : I01 =>
        ∫ x', W (Fin.cons a x') * (F (Fin.cons a x') * G (Fin.cons a x')) ∂μ') :=
      continuous_parametric_integral_compact μ'
        ((hW_cont.mul (hF_cont.mul hG_cont)).comp fin_cons_continuous)
    have hEFG_cont : Continuous (fun a => Z₁ a * EFG a) :=
      hZ₁_cont.mul (hnum_FG_cont.div hZ₁_cont fun a => (hZ₁_pos a).ne')
    refine integral_mono
      (continuous_integrable_compact (hZ₁_cont.mul (hEF_cont.mul hEG_cont)))
      (continuous_integrable_compact hEFG_cont)
      fun a => mul_le_mul_of_nonneg_left (hslice_le a) (hZ₁_pos a).le

private theorem fkg_pi {V : Type*} [Fintype V]
    (ν : V → Measure I01) [∀ v, IsProbabilityMeasure (ν v)]
    (W : (V → I01) → ℝ) (hW_cont : Continuous W) (hW_pos : ∀ x, 0 < W x)
    (hW_super : ∀ x y : V → I01, W x * W y ≤ W (x ⊔ y) * W (x ⊓ y))
    (F G : (V → I01) → ℝ) (hF_cont : Continuous F) (hG_cont : Continuous G)
    (hF_mono : Monotone F) (hG_mono : Monotone G) :
    let μ := Measure.pi ν
    let Z := ∫ x, W x ∂μ
    ((∫ x, W x * F x ∂μ) / Z) * ((∫ x, W x * G x ∂μ) / Z) ≤
      (∫ x, W x * (F x * G x) ∂μ) / Z := by
  intro μ Z
  let m := Fintype.card V
  let idx : V ≃ Fin m := Fintype.equivFin V
  let eFun : (Fin m → I01) → (V → I01) := fun x v => x (idx v)
  have he_cont : Continuous eFun := continuous_pi fun v => continuous_apply (idx v)
  have he_mono : Monotone eFun := fun x y hxy v => hxy (idx v)
  have he_sup : ∀ x y : Fin m → I01, eFun (x ⊔ y) = eFun x ⊔ eFun y := fun _ _ => rfl
  have he_inf : ∀ x y : Fin m → I01, eFun (x ⊓ y) = eFun x ⊓ eFun y := fun _ _ => rfl
  have hmap_e : (Measure.pi (fun i : Fin m => ν (idx.symm i))).map eFun = μ := by
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply he_cont.measurable (MeasurableSet.univ_pi hs)]
    have hpre : eFun ⁻¹' Set.univ.pi s = Set.univ.pi (fun i : Fin m => s (idx.symm i)) := by
      ext x
      simp only [eFun, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
      exact ⟨fun h i => by simpa using h (idx.symm i), fun h v => by simpa using h (idx v)⟩
    rw [hpre, Measure.pi_pi]
    exact idx.symm.prod_comp (fun v => ν v (s v))
  have hpush : ∀ (H : (V → I01) → ℝ), Continuous H →
      ∫ y, H y ∂μ = ∫ x, H (eFun x) ∂(Measure.pi (fun i : Fin m => ν (idx.symm i))) := by
    intro H hH
    rw [← hmap_e, integral_map he_cont.measurable.aemeasurable
      (by rw [hmap_e]; exact hH.aestronglyMeasurable)]
  rw [hpush (fun y => W y * F y) (hW_cont.mul hF_cont),
    hpush (fun y => W y * G y) (hW_cont.mul hG_cont),
    hpush (fun y => W y * (F y * G y)) (hW_cont.mul (hF_cont.mul hG_cont)),
    show Z = _ from hpush W hW_cont]
  exact fkg_fin m (fun i => ν (idx.symm i))
    (fun x => W (eFun x)) (hW_cont.comp he_cont) (fun x => hW_pos (eFun x))
    (fun x y => by simpa [he_sup, he_inf] using hW_super (eFun x) (eFun y))
    (fun x => F (eFun x)) (fun x => G (eFun x))
    (hF_cont.comp he_cont) (hG_cont.comp he_cont)
    (hF_mono.comp he_mono) (hG_mono.comp he_mono)

private lemma fkg_ratio_antitone_monotone {V : Type*} [Fintype V]
    (ν : V → Measure I01) [∀ v, IsProbabilityMeasure (ν v)]
    (WP WQ : (V → I01) → ℝ)
    (hWP_cont : Continuous WP) (hWP_pos : ∀ x, 0 < WP x)
    (hWP_super : ∀ x y : V → I01, WP x * WP y ≤ WP (x ⊔ y) * WP (x ⊓ y))
    (hWQ_cont : Continuous WQ) (hWQ_pos : ∀ x, 0 < WQ x)
    (hratio_mono : Monotone (fun x => WQ x / WP x))
    (F : (V → I01) → ℝ) (hF_cont : Continuous F) (hF_anti : Antitone F) :
    let μ := Measure.pi ν
    (∫ x, WQ x * F x ∂μ) / (∫ x, WQ x ∂μ) ≤ (∫ x, WP x * F x ∂μ) / (∫ x, WP x ∂μ) := by
  intro μ
  set ZP := ∫ x, WP x ∂μ
  set ZQ := ∫ x, WQ x ∂μ
  have hZP : 0 < ZP := integral_pos_of_continuous_pos μ hWP_cont hWP_pos
  have hZQ : 0 < ZQ := integral_pos_of_continuous_pos μ hWQ_cont hWQ_pos
  let R : (V → I01) → ℝ := fun x => WQ x / WP x
  have hR_cont : Continuous R := hWQ_cont.div hWP_cont (fun x => (hWP_pos x).ne')
  have hnegF_mono : Monotone (fun x => -F x) := fun _ _ h => neg_le_neg (hF_anti h)
  have hfkg := fkg_pi ν WP hWP_cont hWP_pos hWP_super
    (fun x => -F x) R hF_cont.neg hR_cont hnegF_mono hratio_mono
  dsimp only at hfkg
  have h1 : (∫ x, WP x * (-F x) ∂μ) = -(∫ x, WP x * F x ∂μ) := by
    simp_rw [mul_neg]; exact integral_neg _
  have h2 : (∫ x, WP x * R x ∂μ) = ZQ := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    exact mul_div_cancel₀ _ (hWP_pos x).ne'
  have h3 : (∫ x, WP x * (-F x * R x) ∂μ) = -(∫ x, WQ x * F x ∂μ) := by
    have heq : ∀ x, WP x * (-F x * R x) = -(WQ x * F x) := fun x => by
      have := mul_div_cancel₀ (WQ x) (hWP_pos x).ne'
      dsimp [R]
      linarith [show WP x * (-F x * (WQ x / WP x)) = -(WP x * (WQ x / WP x)) * F x by ring,
        congrArg (· * F x) this]
    simp_rw [heq]; exact integral_neg _
  change ((∫ x, WP x * (-F x) ∂μ) / ZP) * ((∫ x, WP x * R x ∂μ) / ZP) ≤
    (∫ x, WP x * (-F x * R x) ∂μ) / ZP at hfkg
  rw [h1, h2, h3] at hfkg
  have hmul : (-(∫ x, WP x * F x ∂μ) / ZP) * (ZQ / ZP) ≤
      (-(∫ x, WQ x * F x ∂μ) / ZQ) * (ZQ / ZP) := by
    calc (-(∫ x, WP x * F x ∂μ) / ZP) * (ZQ / ZP)
        ≤ -(∫ x, WQ x * F x ∂μ) / ZP := hfkg
      _ = (-(∫ x, WQ x * F x ∂μ) / ZQ) * (ZQ / ZP) := by
          field_simp [hZP.ne', hZQ.ne']
  have hle := le_of_mul_le_mul_right hmul (div_pos hZQ hZP)
  rw [neg_div, neg_div] at hle
  linarith

/-! ### Calculus-to-Lattice Monotonicity and Supermodularity Criteria on `V → I01` -/

private def coePi {V : Type*} (x : V → I01) : V → ℝ := fun v => (x v : ℝ)

private lemma continuous_coePi {V : Type*} : Continuous (coePi (V := V)) :=
  continuous_pi fun v => continuous_subtype_val.comp (continuous_apply v)

private def shrinkI01 (m : ℕ) (r : I01) : I01 :=
  let t : ℝ := 1 / ((m : ℝ) + 3)
  ⟨(1 - 2 * t) * (r : ℝ) + t, by
    have ht_pos : 0 < t := by dsimp [t]; positivity
    have ht_lt : 2 * t < 1 := by
      dsimp [t]; rw [mul_one_div, div_lt_one (by positivity)]; linarith
    have hr0 := r.2.1
    have hr1 := r.2.2
    exact ⟨by nlinarith, by nlinarith⟩⟩

private lemma shrinkI01_open (m : ℕ) (r : I01) :
    0 < (shrinkI01 m r : ℝ) ∧ (shrinkI01 m r : ℝ) < 1 := by
  set t : ℝ := 1 / ((m : ℝ) + 3)
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have ht_lt : 2 * t < 1 := by
    dsimp [t]; rw [mul_one_div, div_lt_one (by positivity)]; linarith
  have hr0 := r.2.1
  have hr1 := r.2.2
  change 0 < (1 - 2 * t) * (r : ℝ) + t ∧ (1 - 2 * t) * (r : ℝ) + t < 1
  exact ⟨by nlinarith, by nlinarith⟩

private lemma shrinkI01_mono (m : ℕ) : Monotone (shrinkI01 m) := by
  intro a b hab
  set t : ℝ := 1 / ((m : ℝ) + 3)
  have ht_lt : 2 * t < 1 := by
    dsimp [t]; rw [mul_one_div, div_lt_one (by positivity)]; linarith
  change (1 - 2 * t) * (a : ℝ) + t ≤ (1 - 2 * t) * (b : ℝ) + t
  have hab' : (a : ℝ) ≤ (b : ℝ) := hab
  nlinarith

private lemma shrinkI01_sup (m : ℕ) (a b : I01) :
    shrinkI01 m (a ⊔ b) = shrinkI01 m a ⊔ shrinkI01 m b :=
  (shrinkI01_mono m).map_sup a b

private lemma shrinkI01_inf (m : ℕ) (a b : I01) :
    shrinkI01 m (a ⊓ b) = shrinkI01 m a ⊓ shrinkI01 m b :=
  (shrinkI01_mono m).map_inf a b

private lemma tendsto_shrinkPi {V : Type*} (x : V → I01) :
    Tendsto (fun m : ℕ => fun v : V => shrinkI01 m (x v)) atTop (𝓝 x) := by
  rw [tendsto_pi_nhds]
  intro v
  rw [tendsto_subtype_rng]
  change Tendsto (fun m : ℕ => (1 - 2 * (1 / ((m : ℝ) + 3))) * (x v : ℝ) + 1 / ((m : ℝ) + 3))
    atTop (𝓝 (x v : ℝ))
  have ht0 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 3)) atTop (𝓝 (0 : ℝ)) := by
    have h1 : Tendsto (fun m : ℕ => (m : ℝ) + 3) atTop atTop :=
      Filter.tendsto_atTop_mono (fun m : ℕ => by linarith) tendsto_natCast_atTop_atTop
    exact (tendsto_const_nhds (x := (1 : ℝ))).div_atTop h1
  have hlim :=
    (((tendsto_const_nhds (x := (1 : ℝ))).sub (ht0.const_mul 2)).mul
      (tendsto_const_nhds (x := (x v : ℝ)))).add ht0
  simpa using hlim

private lemma sum_range_telescope_real (f : ℕ → ℝ) (N : ℕ) :
    (∑ k ∈ Finset.range N, (f (k + 1) - f k)) = f N - f 0 := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; ring

private lemma monotone_on_i01_pi_of_deriv_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (L : (V → ℝ) → ℝ)
    (hL_cont : Continuous (fun x : V → I01 => L (coePi x)))
    (hL_deriv : ∀ (r : V → ℝ), (∀ v, 0 < r v ∧ r v < 1) → ∀ i : V,
      ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt (fun s => L (Function.update r i s)) d (r i)) :
    Monotone (fun x : V → I01 => L (coePi x)) := by
  have hopen_mono : ∀ x y : V → ℝ,
      (∀ v, 0 < x v ∧ x v < 1) → (∀ v, 0 < y v ∧ y v < 1) → (∀ v, x v ≤ y v) →
      L x ≤ L y := by
    intro x y hx hy hxy
    let N := Fintype.card V
    let idx : V ≃ Fin N := Fintype.equivFin V
    let q (k : ℕ) (v : V) : ℝ := if (idx v).val < k then y v else x v
    have hq_open : ∀ (k : ℕ) (v : V), 0 < q k v ∧ q k v < 1 := by
      intro k v; dsimp [q]; split_ifs <;> [exact hy v; exact hx v]
    have hq0 : q 0 = x := by ext v; simp [q]
    have hqN : q N = y := by ext v; simp [q, (idx v).isLt]
    have hstep : ∀ k : ℕ, (hk : k < N) → L (q k) ≤ L (q (k + 1)) := by
      intro k hk
      let v₀ : V := idx.symm ⟨k, hk⟩
      have hv₀_idx : (idx v₀).val = k := by simp [v₀]
      have hqk_eq : Function.update (q k) v₀ (x v₀) = q k := by
        ext v
        by_cases hv : v = v₀
        · subst hv; simp [q, hv₀_idx]
        · simp [Function.update_of_ne hv]
      have hqk1_eq : Function.update (q k) v₀ (y v₀) = q (k + 1) := by
        ext v
        by_cases hv : v = v₀
        · subst hv; simp [q, hv₀_idx]
        · rw [Function.update_of_ne hv]
          have hne : (idx v).val ≠ k := fun heq => hv (idx.injective (Fin.ext (heq.trans hv₀_idx.symm)))
          have hiff : ((idx v).val < k + 1) ↔ ((idx v).val < k) := by omega
          simp [q, hiff]
      have hdiff_s : ∀ s ∈ Set.Icc (x v₀) (y v₀),
          ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt (fun u => L (Function.update (q k) v₀ u)) d s := by
        intro s hs
        have hs01 : 0 < s ∧ s < 1 :=
          ⟨lt_of_lt_of_le (hx v₀).1 hs.1, lt_of_le_of_lt hs.2 (hy v₀).2⟩
        have hr_open : ∀ v : V, 0 < Function.update (q k) v₀ s v ∧ Function.update (q k) v₀ s v < 1 := by
          intro v; by_cases hv : v = v₀
          · subst hv; simpa using hs01
          · simpa [Function.update_of_ne hv] using hq_open k v
        obtain ⟨d, hd_nn, hd⟩ := hL_deriv (Function.update (q k) v₀ s) hr_open v₀
        simp only [Function.update_idem, Function.update_self] at hd
        exact ⟨d, hd_nn, hd⟩
      have hmono_1d : MonotoneOn (fun u => L (Function.update (q k) v₀ u)) (Set.Icc (x v₀) (y v₀)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        · intro s hs; obtain ⟨d, _, hd⟩ := hdiff_s s hs; exact hd.continuousAt.continuousWithinAt
        · intro s hs; obtain ⟨d, _, hd⟩ := hdiff_s s (interior_subset hs); exact hd.differentiableAt.differentiableWithinAt
        · intro s hs; obtain ⟨d, hd_nn, hd⟩ := hdiff_s s (interior_subset hs); rw [hd.deriv]; exact hd_nn
      have h1 := hmono_1d (Set.left_mem_Icc.mpr (hxy v₀)) (Set.right_mem_Icc.mpr (hxy v₀)) (hxy v₀)
      dsimp only at h1
      rwa [hqk_eq, hqk1_eq] at h1
    have hsum : 0 ≤ ∑ k ∈ Finset.range N, (L (q (k + 1)) - L (q k)) :=
      Finset.sum_nonneg fun k hk => sub_nonneg.mpr (hstep k (Finset.mem_range.mp hk))
    rw [sum_range_telescope_real (fun k => L (q k)) N, hq0, hqN] at hsum
    linarith
  intro x y hxy
  have hle_m : ∀ m : ℕ,
      L (coePi (fun v => shrinkI01 m (x v))) ≤ L (coePi (fun v => shrinkI01 m (y v))) := by
    intro m
    exact hopen_mono _ _ (fun v => shrinkI01_open m (x v)) (fun v => shrinkI01_open m (y v))
      (fun v => shrinkI01_mono m (hxy v))
  exact le_of_tendsto_of_tendsto
    (hL_cont.tendsto x |>.comp (tendsto_shrinkPi x))
    (hL_cont.tendsto y |>.comp (tendsto_shrinkPi y))
    (Eventually.of_forall hle_m)

private lemma supermodular_exp_on_i01_pi_of_mixedDeriv_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (L : (V → ℝ) → ℝ)
    (hL_cont : Continuous (fun x : V → I01 => L (coePi x)))
    (hL_coord : ∀ (r : V → ℝ), (∀ v, 0 < r v ∧ r v < 1) → ∀ j : V,
      DifferentiableAt ℝ (fun s => L (Function.update r j s)) (r j))
    (hL_mixed_diff : ∀ (r : V → ℝ), (∀ v, 0 < r v ∧ r v < 1) → ∀ i j : V, i ≠ j →
      DifferentiableAt ℝ (fun s => partialDerivAt L j (Function.update r i s)) (r i))
    (hL_mixed_nn : ∀ (r : V → ℝ), (∀ v, 0 < r v ∧ r v < 1) → ∀ i j : V, i ≠ j →
      0 ≤ mixedPartialDerivAt L i j r) :
    ∀ x y : V → I01,
      Real.exp (L (coePi x)) * Real.exp (L (coePi y)) ≤
        Real.exp (L (coePi (x ⊔ y))) * Real.exp (L (coePi (x ⊓ y))) := by
  have hrect : ∀ (Rmin Rmax r₀ : V → ℝ),
      (∀ w, 0 < Rmin w) → (∀ w, Rmax w < 1) →
      (∀ w, Rmin w ≤ r₀ w ∧ r₀ w ≤ Rmax w) →
      ∀ (i j : V), i ≠ j → ∀ (ai bj : ℝ), 0 < ai → 0 < bj →
      r₀ i + ai ≤ Rmax i → r₀ j + bj ≤ Rmax j →
      0 ≤ L (Function.update (Function.update r₀ i (r₀ i + ai)) j (r₀ j + bj)) -
        L (Function.update r₀ j (r₀ j + bj)) -
        (L (Function.update r₀ i (r₀ i + ai)) - L r₀) := by
    intro Rmin Rmax r₀ hRmin hRmax hr₀ i j hij ai bj hai hbj hai_ub hbj_ub
    let rA := Function.update r₀ i (r₀ i + ai)
    have hrA_bounds : ∀ w : V, Rmin w ≤ rA w ∧ rA w ≤ Rmax w := fun w => by
      by_cases hwi : w = i
      · subst hwi; simp only [rA, Function.update_self]; exact ⟨by linarith [(hr₀ w).1], hai_ub⟩
      · simpa [rA, Function.update_of_ne hwi] using hr₀ w
    have hin_open : ∀ r' : V → ℝ, (∀ w, Rmin w ≤ r' w ∧ r' w ≤ Rmax w) →
        ∀ w, 0 < r' w ∧ r' w < 1 := fun r' hr' w =>
      ⟨lt_of_lt_of_le (hRmin w) (hr' w).1, lt_of_le_of_lt (hr' w).2 (hRmax w)⟩
    let ψ (t : ℝ) : ℝ := L (Function.update rA j t) - L (Function.update r₀ j t)
    let ψ' (t : ℝ) : ℝ :=
      partialDerivAt L j (Function.update rA j t) - partialDerivAt L j (Function.update r₀ j t)
    have hupd_open : ∀ {r' : V → ℝ}, (∀ w, 0 < r' w ∧ r' w < 1) → ∀ (k : V) {u : ℝ},
        0 < u → u < 1 → ∀ w, 0 < Function.update r' k u w ∧ Function.update r' k u w < 1 := by
      intro r' hr' k u hu0 hu1 w
      by_cases hwk : w = k
      · subst hwk; simpa using ⟨hu0, hu1⟩
      · simpa [Function.update_of_ne hwk] using hr' w
    have hψ_deriv : ∀ t ∈ Set.Icc (r₀ j) (r₀ j + bj), HasDerivAt ψ (ψ' t) t := by
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le (hRmin j) (le_trans (hr₀ j).1 ht.1)
      have ht1 : t < 1 := lt_of_le_of_lt (le_trans ht.2 hbj_ub) (hRmax j)
      have hd1 : HasDerivAt (fun u => L (Function.update rA j u))
          (partialDerivAt L j (Function.update rA j t)) t := by
        have hd := (hL_coord (Function.update rA j t)
          (hupd_open (hin_open rA hrA_bounds) j ht0 ht1) j).hasDerivAt
        simpa only [partialDerivAt, Function.update_idem, Function.update_self] using hd
      have hd0 : HasDerivAt (fun u => L (Function.update r₀ j u))
          (partialDerivAt L j (Function.update r₀ j t)) t := by
        have hd := (hL_coord (Function.update r₀ j t)
          (hupd_open (hin_open r₀ hr₀) j ht0 ht1) j).hasDerivAt
        simpa only [partialDerivAt, Function.update_idem, Function.update_self] using hd
      exact hd1.fun_sub hd0
    obtain ⟨t_star, ht_star, hslope_t⟩ := exists_hasDerivAt_eq_slope ψ ψ'
      (by linarith : r₀ j < r₀ j + bj)
      (fun t ht => (hψ_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => hψ_deriv t ⟨ht.1.le, ht.2.le⟩)
    let r₁ := Function.update r₀ j t_star
    have hr₁_bounds : ∀ w : V, Rmin w ≤ r₁ w ∧ r₁ w ≤ Rmax w := fun w => by
      by_cases hwj : w = j
      · subst hwj; simp only [r₁, Function.update_self]
        exact ⟨le_trans (hr₀ w).1 ht_star.1.le, le_trans ht_star.2.le hbj_ub⟩
      · simpa [r₁, Function.update_of_ne hwj] using hr₀ w
    have hr₁_i : r₁ i = r₀ i := Function.update_of_ne hij t_star r₀
    have hupdate_comm : Function.update rA j t_star = Function.update r₁ i (r₁ i + ai) := by
      rw [hr₁_i]; exact Function.update_comm hij (r₀ i + ai) t_star r₀
    let η (s : ℝ) : ℝ := partialDerivAt L j (Function.update r₁ i s)
    let η' (s : ℝ) : ℝ := mixedPartialDerivAt L i j (Function.update r₁ i s)
    have hη_deriv : ∀ s ∈ Set.Icc (r₁ i) (r₁ i + ai), HasDerivAt η (η' s) s := by
      intro s hs
      have hs0 : 0 < s := lt_of_lt_of_le (hRmin i) (le_trans (hr₁_bounds i).1 hs.1)
      have hs1 : s < 1 := by
        rw [hr₁_i] at hs; exact lt_of_le_of_lt (le_trans hs.2 hai_ub) (hRmax i)
      have hd := (hL_mixed_diff (Function.update r₁ i s)
        (hupd_open (hin_open r₁ hr₁_bounds) i hs0 hs1) i j hij).hasDerivAt
      simpa only [η, η', mixedPartialDerivAt, partialDerivAt, Function.update_idem,
        Function.update_self] using hd
    obtain ⟨s_star, hs_star, hslope_s⟩ := exists_hasDerivAt_eq_slope η η'
      (by linarith : r₁ i < r₁ i + ai)
      (fun s hs => (hη_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs => hη_deriv s ⟨hs.1.le, hs.2.le⟩)
    let r₂ := Function.update r₁ i s_star
    have hr₂_open : ∀ w : V, 0 < r₂ w ∧ r₂ w < 1 := by
      refine hin_open r₂ fun w => ?_
      by_cases hwi : w = i
      · subst hwi; simp only [r₂, Function.update_self]
        have hub : s_star < r₀ w + ai := by rw [← hr₁_i]; exact hs_star.2
        exact ⟨le_trans (hr₁_bounds w).1 hs_star.1.le, le_trans hub.le hai_ub⟩
      · simpa [r₂, Function.update_of_ne hwi] using hr₁_bounds w
    have hψ_diff : ψ (r₀ j + bj) - ψ (r₀ j) =
        L (Function.update (Function.update r₀ i (r₀ i + ai)) j (r₀ j + bj)) -
          L (Function.update r₀ j (r₀ j + bj)) -
          (L (Function.update r₀ i (r₀ i + ai)) - L r₀) := by
      dsimp [ψ, rA]
      have hrAj : Function.update r₀ i (r₀ i + ai) j = r₀ j :=
        Function.update_of_ne hij.symm (r₀ i + ai) r₀
      have h1 : Function.update (Function.update r₀ i (r₀ i + ai)) j (r₀ j) =
          Function.update r₀ i (r₀ i + ai) := by rw [← hrAj, Function.update_eq_self]
      rw [h1, Function.update_eq_self j r₀]
    have hη_diff : η (r₁ i + ai) - η (r₁ i) = ψ' t_star := by
      dsimp [η, ψ', r₁]; rw [hupdate_comm, Function.update_eq_self i r₁]
    have ht_eq : ψ (r₀ j + bj) - ψ (r₀ j) = bj * ψ' t_star := by
      have h := (eq_div_iff (by linarith : (r₀ j + bj) - r₀ j ≠ 0)).mp hslope_t; linarith
    have hs_eq : η (r₁ i + ai) - η (r₁ i) = ai * η' s_star := by
      have h := (eq_div_iff (by linarith : (r₁ i + ai) - r₁ i ≠ 0)).mp hslope_s; linarith
    have hval : L (Function.update (Function.update r₀ i (r₀ i + ai)) j (r₀ j + bj)) -
        L (Function.update r₀ j (r₀ j + bj)) -
        (L (Function.update r₀ i (r₀ i + ai)) - L r₀) =
        ai * bj * mixedPartialDerivAt L i j r₂ := by
      rw [← hψ_diff, ht_eq, ← hη_diff, hs_eq]; dsimp [η', r₂]; ring
    rw [hval]
    exact mul_nonneg (mul_nonneg hai.le hbj.le) (hL_mixed_nn r₂ hr₂_open i j hij)
  have hopen_super : ∀ R T : V → ℝ,
      (∀ v, 0 < R v ∧ R v < 1) → (∀ v, 0 < T v ∧ T v < 1) →
      L R + L T ≤ L (fun v => max (R v) (T v)) + L (fun v => min (R v) (T v)) := by
    intro R T hR hT
    let Rmax : V → ℝ := fun v => max (R v) (T v)
    let Rmin : V → ℝ := fun v => min (R v) (T v)
    let A (v : V) : ℝ := max (R v - T v) 0
    let B (v : V) : ℝ := max (T v - R v) 0
    have hA_nn : ∀ v, 0 ≤ A v := fun _ => le_max_right _ _
    have hB_nn : ∀ v, 0 ≤ B v := fun _ => le_max_right _ _
    have hRmin_pos : ∀ v, 0 < Rmin v := fun v => lt_min (hR v).1 (hT v).1
    have hRmax_lt : ∀ v, Rmax v < 1 := fun v => max_lt (hR v).2 (hT v).2
    have hRmin_A : ∀ v, Rmin v + A v = R v := fun v => by
      simp only [Rmin, A, min_def, max_def]; split_ifs <;> linarith
    have hRmin_B : ∀ v, Rmin v + B v = T v := fun v => by
      simp only [Rmin, B, min_def, max_def]; split_ifs <;> linarith
    have hRmin_AB : ∀ v, Rmin v + A v + B v = Rmax v := fun v => by
      simp only [Rmin, Rmax, A, B, min_def, max_def]; split_ifs <;> linarith
    have hAB_disj : ∀ v, A v = 0 ∨ B v = 0 := fun v => by
      by_cases hle : R v ≤ T v
      · exact Or.inl (max_eq_right (by linarith))
      · exact Or.inr (max_eq_right (by linarith))
    let N := Fintype.card V
    let idx : V ≃ Fin N := Fintype.equivFin V
    let q (k l : ℕ) (w : V) : ℝ :=
      Rmin w + (if (idx w).val < k then A w else 0) + (if (idx w).val < l then B w else 0)
    have hq_bounds : ∀ (k l : ℕ) (w : V), Rmin w ≤ q k l w ∧ q k l w ≤ Rmax w := by
      intro k l w
      have h1 : 0 ≤ (if (idx w).val < k then A w else 0) := by split_ifs <;> [exact hA_nn w; exact le_rfl]
      have h2 : 0 ≤ (if (idx w).val < l then B w else 0) := by split_ifs <;> [exact hB_nn w; exact le_rfl]
      have h3 : (if (idx w).val < k then A w else 0) ≤ A w := by split_ifs <;> [exact le_rfl; exact hA_nn w]
      have h4 : (if (idx w).val < l then B w else 0) ≤ B w := by split_ifs <;> [exact le_rfl; exact hB_nn w]
      dsimp [q]; exact ⟨by linarith, by linarith [hRmin_AB w]⟩
    have hq00 : q 0 0 = Rmin := by ext w; simp [q]
    have hqN0 : q N 0 = R := by ext w; simp [q, (idx w).isLt, hRmin_A w]
    have hq0N : q 0 N = T := by ext w; simp [q, (idx w).isLt, hRmin_B w]
    have hqNN : q N N = Rmax := by ext w; simp [q, (idx w).isLt, hRmin_AB w]
    let Δ_nat (k l : ℕ) : ℝ :=
      L (q (k + 1) (l + 1)) - L (q (k + 1) l) - (L (q k (l + 1)) - L (q k l))
    have htelescope : (∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N, Δ_nat k l) =
        L Rmax + L Rmin - L R - L T := by
      have hinner : ∀ k : ℕ, (∑ l ∈ Finset.range N, Δ_nat k l) =
          (L (q (k + 1) N) - L (q (k + 1) 0)) - (L (q k N) - L (q k 0)) := by
        intro k
        have heq : (∑ l ∈ Finset.range N, Δ_nat k l) =
            ∑ l ∈ Finset.range N,
              ((L (q (k + 1) (l + 1)) - L (q k (l + 1))) - (L (q (k + 1) l) - L (q k l))) :=
          Finset.sum_congr rfl fun l _ => by dsimp [Δ_nat]; ring
        rw [heq, sum_range_telescope_real (fun l => L (q (k + 1) l) - L (q k l)) N]; ring
      simp_rw [hinner]
      rw [sum_range_telescope_real (fun k => L (q k N) - L (q k 0)) N, hq00, hqN0, hq0N, hqNN]; ring
    have hΔ_nn : ∀ k ∈ Finset.range N, ∀ l ∈ Finset.range N, 0 ≤ Δ_nat k l := by
      intro k hk l hl
      let x : V := idx.symm ⟨k, Finset.mem_range.mp hk⟩
      let y : V := idx.symm ⟨l, Finset.mem_range.mp hl⟩
      have hx_val : (idx x).val = k := by simp [x]
      have hy_val : (idx y).val = l := by simp [y]
      have hA0 : A x = 0 → Δ_nat k l = 0 := by
        intro hAx
        have hqk : ∀ m : ℕ, q (k + 1) m = q k m := fun m => by
          ext w
          by_cases hwx : w = x
          · subst hwx; simp [q, hAx]
          · have hne : (idx w).val ≠ k := fun heq => hwx (idx.injective (Fin.ext (heq.trans hx_val.symm)))
            have hiff : ((idx w).val < k + 1) ↔ ((idx w).val < k) := by omega
            simp [q, hiff]
        dsimp [Δ_nat]; rw [hqk (l + 1), hqk l]; ring
      have hB0 : B y = 0 → Δ_nat k l = 0 := by
        intro hBy
        have hql : ∀ m : ℕ, q m (l + 1) = q m l := fun m => by
          ext w
          by_cases hwy : w = y
          · subst hwy; simp [q, hBy]
          · have hne : (idx w).val ≠ l := fun heq => hwy (idx.injective (Fin.ext (heq.trans hy_val.symm)))
            have hiff : ((idx w).val < l + 1) ↔ ((idx w).val < l) := by omega
            simp [q, hiff]
        dsimp [Δ_nat]; rw [hql (k + 1), hql k]; ring
      by_cases hxy : x = y
      · rcases hAB_disj x with hAx | hBx
        · rw [hA0 hAx]
        · rw [hB0 (hxy ▸ hBx)]
      · by_cases hAx0 : A x = 0
        · rw [hA0 hAx0]
        · by_cases hBy0 : B y = 0
          · rw [hB0 hBy0]
          · have hAx_pos : 0 < A x := lt_of_le_of_ne (hA_nn x) (Ne.symm hAx0)
            have hBy_pos : 0 < B y := lt_of_le_of_ne (hB_nn y) (Ne.symm hBy0)
            have hBx0 : B x = 0 := (hAB_disj x).resolve_left hAx0
            have hAy0 : A y = 0 := (hAB_disj y).resolve_right hBy0
            let r₀ := q k l
            have hr₀_x : r₀ x = Rmin x := by dsimp [r₀, q]; simp [hx_val, hBx0]
            have hr₀_y : r₀ y = Rmin y := by dsimp [r₀, q]; simp [hy_val, hAy0]
            have hq_k1_l : q (k + 1) l = Function.update r₀ x (r₀ x + A x) := by
              ext w; by_cases hwx : w = x
              · subst hwx; rw [Function.update_self, hr₀_x]; dsimp [q]; simp [hx_val, hBx0]
              · rw [Function.update_of_ne hwx]
                have hne : (idx w).val ≠ k := fun heq => hwx (idx.injective (Fin.ext (heq.trans hx_val.symm)))
                have hiff : ((idx w).val < k + 1) ↔ ((idx w).val < k) := by omega
                dsimp [r₀, q]; simp [hiff]
            have hq_k_l1 : q k (l + 1) = Function.update r₀ y (r₀ y + B y) := by
              ext w; by_cases hwy : w = y
              · subst hwy; rw [Function.update_self, hr₀_y]; dsimp [q]; simp [hy_val, hAy0]
              · rw [Function.update_of_ne hwy]
                have hne : (idx w).val ≠ l := fun heq => hwy (idx.injective (Fin.ext (heq.trans hy_val.symm)))
                have hiff : ((idx w).val < l + 1) ↔ ((idx w).val < l) := by omega
                dsimp [r₀, q]; simp [hiff]
            have hq_k1_l1 : q (k + 1) (l + 1) =
                Function.update (Function.update r₀ x (r₀ x + A x)) y (r₀ y + B y) := by
              ext w; by_cases hwy : w = y
              · subst hwy; rw [Function.update_self, hr₀_y]; dsimp [q]; simp [hy_val, hAy0]
              · rw [Function.update_of_ne hwy, ← hq_k1_l]
                have hne : (idx w).val ≠ l := fun heq => hwy (idx.injective (Fin.ext (heq.trans hy_val.symm)))
                have hiff : ((idx w).val < l + 1) ↔ ((idx w).val < l) := by omega
                dsimp [q]; simp [hiff]
            have hai_ub : r₀ x + A x ≤ Rmax x := by rw [hr₀_x, hRmin_A x]; exact le_max_left _ _
            have hbj_ub : r₀ y + B y ≤ Rmax y := by rw [hr₀_y, hRmin_B y]; exact le_max_right _ _
            have h0 := hrect Rmin Rmax r₀ hRmin_pos hRmax_lt (hq_bounds k l)
              x y hxy (A x) (B y) hAx_pos hBy_pos hai_ub hbj_ub
            dsimp [Δ_nat]
            rw [hq_k1_l1, hq_k_l1, hq_k1_l]
            linarith
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N, Δ_nat k l :=
      Finset.sum_nonneg fun k hk => Finset.sum_nonneg fun l hl => hΔ_nn k hk l hl
    rw [htelescope] at hsum_nn
    linarith
  intro x y
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have hle_m : ∀ m : ℕ,
      L (coePi (fun v => shrinkI01 m (x v))) + L (coePi (fun v => shrinkI01 m (y v))) ≤
        L (coePi (fun v => shrinkI01 m ((x ⊔ y) v))) +
          L (coePi (fun v => shrinkI01 m ((x ⊓ y) v))) := by
    intro m
    have h := hopen_super (coePi (fun v => shrinkI01 m (x v))) (coePi (fun v => shrinkI01 m (y v)))
      (fun v => shrinkI01_open m (x v)) (fun v => shrinkI01_open m (y v))
    have hsup : (fun v => max ((shrinkI01 m (x v) : I01) : ℝ) ((shrinkI01 m (y v) : I01) : ℝ)) =
        coePi (fun v => shrinkI01 m ((x ⊔ y) v)) := by
      ext v; change max _ _ = ((shrinkI01 m (x v ⊔ y v) : I01) : ℝ)
      rw [shrinkI01_sup, coe_i01_max]
    have hinf : (fun v => min ((shrinkI01 m (x v) : I01) : ℝ) ((shrinkI01 m (y v) : I01) : ℝ)) =
        coePi (fun v => shrinkI01 m ((x ⊓ y) v)) := by
      ext v; change min _ _ = ((shrinkI01 m (x v ⊓ y v) : I01) : ℝ)
      rw [shrinkI01_inf, coe_i01_min]
    dsimp only [coePi] at h
    rwa [hsup, hinf] at h
  exact le_of_tendsto_of_tendsto
    (((hL_cont.tendsto x).comp (tendsto_shrinkPi x)).add
      ((hL_cont.tendsto y).comp (tendsto_shrinkPi y)))
    (((hL_cont.tendsto (x ⊔ y)).comp (tendsto_shrinkPi (x ⊔ y))).add
      ((hL_cont.tendsto (x ⊓ y)).comp (tendsto_shrinkPi (x ⊓ y))))
    (Eventually.of_forall hle_m)

/-! ### Ghost Graph `(V ⊕ Unit, ghostEdges E, ghostCoupling E J h)` and Field Monotonicity -/

private lemma qFun_nonneg (t : ℝ) : 0 ≤ qFun t := Real.sqrt_nonneg _

private def ghostEdges {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) : Finset (Sym2 (V ⊕ Unit)) :=
  E.image (Sym2.map Sum.inl) ∪ (Finset.univ : Finset V).image (fun v => s(Sum.inl v, Sum.inr ()))

private def ghostCoupling {V : Type*} [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ) : Sym2 (V ⊕ Unit) → ℝ :=
  Sym2.lift
    ⟨fun a b =>
      match a, b with
      | Sum.inl u, Sum.inl v => if s(u, v) ∈ E then J s(u, v) else 0
      | Sum.inl v, Sum.inr () => h v
      | Sum.inr (), Sum.inl v => h v
      | Sum.inr (), Sum.inr () => 0,
     fun a b => by cases a <;> cases b <;> simp [Sym2.eq_swap]⟩

private lemma ghostCoupling_nonneg {V : Type*} [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (hh : ∀ v, 0 ≤ h v) (ep : Sym2 (V ⊕ Unit)) :
    0 ≤ ghostCoupling E J h ep := by
  refine Sym2.ind (fun a b => ?_) ep
  cases a with
  | inl u =>
    cases b with
    | inl v =>
      change 0 ≤ if s(u, v) ∈ E then J s(u, v) else 0
      split_ifs with he
      · exact hJ _ he
      · exact le_rfl
    | inr _ => exact hh u
  | inr _ =>
    cases b with
    | inl v => exact hh v
    | inr _ => exact le_rfl

private lemma ghostEdges_disjoint {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (Sym2 V)) :
    Disjoint (E.image (Sym2.map Sum.inl))
      ((Finset.univ : Finset V).image (fun v => s(Sum.inl v, Sum.inr ()))) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rcases Finset.mem_image.mp hx1 with ⟨e, _, rfl⟩
  rcases Finset.mem_image.mp hx2 with ⟨v, _, hv⟩
  refine Sym2.ind (fun a b => ?_) e hv
  intro hEq
  simp only [Sym2.map_mk, Sym2.eq_iff] at hEq
  rcases hEq with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact Sum.inr_ne_inl h2

private lemma continuous_isingZ {X V : Type*} [TopologicalSpace X] [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : X → Sym2 V → ℝ) (h : X → V → ℝ)
    (hJ : ∀ e ∈ E, Continuous (fun x => J x e)) (hh : ∀ v, Continuous (fun x => h x v)) :
    Continuous (fun x => isingZ E (J x) (h x)) := by
  unfold isingZ isingWeight isingEnergy
  refine continuous_finsetSum _ fun σ _ => Real.continuous_exp.comp ?_
  refine (continuous_finsetSum E fun e he => (hJ e he).mul continuous_const).add ?_
  exact continuous_finsetSum Finset.univ fun v _ => (hh v).mul continuous_const

private lemma hasDerivAt_ising_weightedSum_full {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : ℝ → Sym2 V → ℝ) (J' : Sym2 V → ℝ)
    (h : ℝ → V → ℝ) (h' : V → ℝ) (φ : (V → Bool) → ℝ) (s₀ : ℝ)
    (hJ : ∀ e ∈ E, HasDerivAt (fun s => J s e) (J' e) s₀)
    (hh : ∀ v : V, HasDerivAt (fun s => h s v) (h' v) s₀) :
    HasDerivAt (fun s => ∑ σ : V → Bool, isingWeight E (J s) (h s) σ * φ σ)
      ((∑ e ∈ E, (∑ σ : V → Bool, isingWeight E (J s₀) (h s₀) σ * (φ σ * edgeSpin σ e)) * J' e) +
       (∑ v : V, (∑ σ : V → Bool, isingWeight E (J s₀) (h s₀) σ * (φ σ * isingSpin (σ v))) * h' v))
      s₀ := by
  have hterm : ∀ σ : V → Bool,
      HasDerivAt (fun s => isingWeight E (J s) (h s) σ * φ σ)
        (isingWeight E (J s₀) (h s₀) σ *
          ((∑ e ∈ E, J' e * edgeSpin σ e) + ∑ v : V, h' v * isingSpin (σ v)) * φ σ) s₀ := by
    intro σ
    have hE1 : HasDerivAt (fun s => ∑ e ∈ E, J s e * edgeSpin σ e)
        (∑ e ∈ E, J' e * edgeSpin σ e) s₀ :=
      HasDerivAt.fun_sum fun e he => (hJ e he).mul_const (edgeSpin σ e)
    have hE2 : HasDerivAt (fun s => ∑ v : V, h s v * isingSpin (σ v))
        (∑ v : V, h' v * isingSpin (σ v)) s₀ :=
      HasDerivAt.fun_sum fun v _ => (hh v).mul_const (isingSpin (σ v))
    exact (hE1.fun_add hE2).exp.mul_const (φ σ)
  convert HasDerivAt.fun_sum (u := (Finset.univ : Finset (V → Bool))) (fun σ _ => hterm σ) using 1
  have hL1 : (∑ e ∈ E, (∑ σ : V → Bool, isingWeight E (J s₀) (h s₀) σ * (φ σ * edgeSpin σ e)) * J' e) =
      ∑ σ : V → Bool, isingWeight E (J s₀) (h s₀) σ * (∑ e ∈ E, J' e * edgeSpin σ e) * φ σ := by
    calc _ = ∑ e ∈ E, ∑ σ : V → Bool, isingWeight E (J s₀) (h s₀) σ * (J' e * edgeSpin σ e) * φ σ :=
          Finset.sum_congr rfl fun e _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun σ _ => by ring
      _ = ∑ σ : V → Bool, ∑ e ∈ E, isingWeight E (J s₀) (h s₀) σ * (J' e * edgeSpin σ e) * φ σ :=
          Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun σ _ => by rw [Finset.mul_sum, Finset.sum_mul]
  have hL2 : (∑ v : V, (∑ σ : V → Bool, isingWeight E (J s₀) (h s₀) σ * (φ σ * isingSpin (σ v))) * h' v) =
      ∑ σ : V → Bool, isingWeight E (J s₀) (h s₀) σ * (∑ v : V, h' v * isingSpin (σ v)) * φ σ := by
    calc _ = ∑ v : V, ∑ σ : V → Bool, isingWeight E (J s₀) (h s₀) σ * (h' v * isingSpin (σ v)) * φ σ :=
          Finset.sum_congr rfl fun v _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun σ _ => by ring
      _ = ∑ σ : V → Bool, ∑ v : V, isingWeight E (J s₀) (h s₀) σ * (h' v * isingSpin (σ v)) * φ σ :=
          Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun σ _ => by rw [Finset.mul_sum, Finset.sum_mul]
  rw [hL1, hL2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun σ _ => by ring

private lemma hasDerivAt_log_isingZ_full {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : ℝ → Sym2 V → ℝ) (J' : Sym2 V → ℝ)
    (h : ℝ → V → ℝ) (h' : V → ℝ) (s₀ : ℝ)
    (hJ : ∀ e ∈ E, HasDerivAt (fun s => J s e) (J' e) s₀)
    (hh : ∀ v : V, HasDerivAt (fun s => h s v) (h' v) s₀) :
    HasDerivAt (fun s => Real.log (isingZ E (J s) (h s)))
      ((∑ e ∈ E, isingExpect E (J s₀) (h s₀) (fun σ => edgeSpin σ e) * J' e) +
       (∑ v : V, isingExpect E (J s₀) (h s₀) (fun σ => isingSpin (σ v)) * h' v)) s₀ := by
  have hZ : HasDerivAt (fun s => isingZ E (J s) (h s))
      ((∑ e ∈ E, (∑ σ : V → Bool, isingWeight E (J s₀) (h s₀) σ * edgeSpin σ e) * J' e) +
       (∑ v : V, (∑ σ : V → Bool, isingWeight E (J s₀) (h s₀) σ * isingSpin (σ v)) * h' v)) s₀ := by
    convert hasDerivAt_ising_weightedSum_full E J J' h h' (fun _ => 1) s₀ hJ hh using 1
    · ext s; simp [isingZ]
    · congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by simp
  convert hZ.log (isingZ_pos E (J s₀) (h s₀)).ne' using 1
  rw [add_div, Finset.sum_div, Finset.sum_div]
  congr 1
  · exact Finset.sum_congr rfl fun e _ => by simp only [isingExpect, mul_div_right_comm]
  · exact Finset.sum_congr rfl fun v _ => by simp only [isingExpect, mul_div_right_comm]

private lemma ising_ghost_sum_eq {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (φ : (V → Bool) → ℝ) :
    (∑ sigmap : V ⊕ Unit → Bool,
      isingWeight (ghostEdges E) (ghostCoupling E J h) 0 sigmap *
        φ (fun v => !(sigmap (Sum.inl v) ^^ sigmap (Sum.inr ())))) =
    2 * ∑ σ : V → Bool, isingWeight E J h σ * φ σ := by
  let equivSum : ((V → Bool) × Bool) ≃ (V ⊕ Unit → Bool) :=
    { toFun := fun p => Sum.elim (fun v => if p.2 then p.1 v else !(p.1 v)) (fun _ => p.2)
      invFun := fun sigmap => (fun v => !(sigmap (Sum.inl v) ^^ sigmap (Sum.inr ())), sigmap (Sum.inr ()))
      left_inv := fun ⟨σ, bg⟩ => by
        apply Prod.ext
        · ext v; cases bg <;> cases σ v <;> simp
        · rfl
      right_inv := fun sigmap => by
        ext x
        cases x with
        | inl v =>
          dsimp only [Sum.elim_inl]
          generalize hb : sigmap (Sum.inr ()) = b
          generalize ha : sigmap (Sum.inl v) = a
          cases b <;> cases a <;> rfl
        | inr u => cases u; rfl }
  rw [← Equiv.sum_comp equivSum, Fintype.sum_prod_type_right, Fintype.sum_bool]
  have henergy : ∀ (σ : V → Bool) (bg : Bool),
      isingEnergy (ghostEdges E) (ghostCoupling E J h) 0 (equivSum (σ, bg)) =
        isingEnergy E J h σ := by
    intro σ bg
    unfold isingEnergy ghostEdges
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_union (ghostEdges_disjoint E),
      Finset.sum_image (fun e₁ _ e₂ _ h => Sym2.map.injective Sum.inl_injective h),
      Finset.sum_image (fun v₁ _ v₂ _ h => by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Sum.inl.inj h1
        · exact (Sum.inl_ne_inr h1).elim)]
    congr 1
    · refine Finset.sum_congr rfl fun e he => ?_
      refine Sym2.ind (fun u v => ?_) e he
      intro huv
      simp only [Sym2.map_mk, ghostCoupling, Sym2.lift_mk, huv, ↓reduceIte, edgeSpin_mk]
      congr 1
      dsimp [equivSum]
      cases bg <;> cases σ u <;> cases σ v <;> norm_num [isingSpin]
    · refine Finset.sum_congr rfl fun v _ => ?_
      simp only [ghostCoupling, Sym2.lift_mk, edgeSpin_mk]
      congr 1
      dsimp [equivSum]
      cases bg <;> cases σ v <;> norm_num [isingSpin]
  have hobs : ∀ (σ : V → Bool) (bg : Bool),
      (fun v => !((equivSum (σ, bg)) (Sum.inl v) ^^ (equivSum (σ, bg)) (Sum.inr ()))) = σ := by
    intro σ bg; ext v; dsimp [equivSum]; cases bg <;> cases σ v <;> rfl
  have hterm : ∀ bg : Bool,
      (∑ σ : V → Bool,
        isingWeight (ghostEdges E) (ghostCoupling E J h) 0 (equivSum (σ, bg)) *
          φ (fun v => !((equivSum (σ, bg)) (Sum.inl v) ^^ (equivSum (σ, bg)) (Sum.inr ())))) =
      ∑ σ : V → Bool, isingWeight E J h σ * φ σ := by
    intro bg
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [isingWeight, henergy σ bg, hobs σ bg, ← isingWeight]
  rw [hterm true, hterm false, two_mul]

private lemma isingZ_ghost_eq {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ) :
    isingZ (ghostEdges E) (ghostCoupling E J h) 0 = 2 * isingZ E J h := by
  have h := ising_ghost_sum_eq E J h (fun _ => 1)
  simpa [isingZ] using h

private lemma isingExpect_ghost_edgeSpin {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ) (e : Sym2 V) :
    isingExpect (ghostEdges E) (ghostCoupling E J h) 0
      (fun sigmap => edgeSpin sigmap (Sym2.map Sum.inl e)) =
    isingExpect E J h (fun σ => edgeSpin σ e) := by
  unfold isingExpect
  rw [isingZ_ghost_eq]
  have hnum := ising_ghost_sum_eq E J h (fun σ => edgeSpin σ e)
  have hmatch : ∀ sigmap : V ⊕ Unit → Bool,
      edgeSpin (fun v => !(sigmap (Sum.inl v) ^^ sigmap (Sum.inr ()))) e =
        edgeSpin sigmap (Sym2.map Sum.inl e) := by
    intro sigmap
    refine Sym2.ind (fun u v => ?_) e
    simp only [Sym2.map_mk, edgeSpin_mk]
    cases sigmap (Sum.inr ()) <;> cases sigmap (Sum.inl u) <;> cases sigmap (Sum.inl v) <;> norm_num [isingSpin]
  simp_rw [hmatch] at hnum
  rw [hnum, mul_div_mul_left _ _ two_ne_zero]

private lemma isingExpect_ghost_siteSpin {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ) (v : V) :
    isingExpect (ghostEdges E) (ghostCoupling E J h) 0
      (fun sigmap => edgeSpin sigmap s(Sum.inl v, Sum.inr ())) =
    isingExpect E J h (fun σ => isingSpin (σ v)) := by
  unfold isingExpect
  rw [isingZ_ghost_eq]
  have hnum := ising_ghost_sum_eq E J h (fun σ => isingSpin (σ v))
  have hmatch : ∀ sigmap : V ⊕ Unit → Bool,
      isingSpin (!(sigmap (Sum.inl v) ^^ sigmap (Sum.inr ()))) =
        edgeSpin sigmap s(Sum.inl v, Sum.inr ()) := by
    intro sigmap
    simp only [edgeSpin_mk]
    cases sigmap (Sum.inr ()) <;> cases sigmap (Sum.inl v) <;> norm_num [isingSpin]
  simp_rw [hmatch] at hnum
  rw [hnum, mul_div_mul_left _ _ two_ne_zero]

private lemma isingExpect_zero_edgeSpin_mono_J {W : Type*} [Fintype W] [DecidableEq W]
    (E : Finset (Sym2 W)) (J₁ J₂ : Sym2 W → ℝ)
    (hJ₁ : ∀ e ∈ E, 0 ≤ J₁ e) (hJ : ∀ e ∈ E, J₁ e ≤ J₂ e) (e₀ : Sym2 W) :
    isingExpect E J₁ 0 (fun σ => edgeSpin σ e₀) ≤ isingExpect E J₂ 0 (fun σ => edgeSpin σ e₀) := by
  let Jt : ℝ → Sym2 W → ℝ := fun t e => (1 - t) * J₁ e + t * J₂ e
  let J' : Sym2 W → ℝ := fun e => J₂ e - J₁ e
  have hderiv : ∀ t : ℝ, HasDerivAt
      (fun s => isingExpect E (Jt s) 0 (fun σ => edgeSpin σ e₀))
      (∑ e ∈ E,
        (isingExpect E (Jt t) 0 (fun σ => edgeSpin σ e₀ * edgeSpin σ e) -
          isingExpect E (Jt t) 0 (fun σ => edgeSpin σ e₀) *
            isingExpect E (Jt t) 0 (fun σ => edgeSpin σ e)) * J' e) t := by
    intro t
    refine hasDerivAt_isingExpect E Jt J' _ t fun e _ => ?_
    have h1 : HasDerivAt (fun s : ℝ => (1 - s) * J₁ e) (-J₁ e) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).mul_const (J₁ e)
    have h2 : HasDerivAt (fun s : ℝ => s * J₂ e) (J₂ e) t := by
      simpa using (hasDerivAt_id t).mul_const (J₂ e)
    convert h1.fun_add h2 using 1; dsimp [J']; ring
  have hmono : MonotoneOn (fun s => isingExpect E (Jt s) 0 (fun σ => edgeSpin σ e₀)) (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact fun t _ => (hderiv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht01 := interior_subset ht
      rw [(hderiv t).deriv]
      have hJt_nn : ∀ e ∈ E, 0 ≤ Jt t e := fun e he => by
        dsimp [Jt]; nlinarith [hJ₁ e he, hJ e he, ht01.1, ht01.2]
      refine Finset.sum_nonneg fun e he => mul_nonneg ?_ (sub_nonneg.mpr (hJ e he))
      exact ising_edgeSpin_cov_nonneg E (Jt t) hJt_nn e₀ e
  have h01 := hmono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  have h0 : Jt 0 = J₁ := by ext e; simp [Jt]
  have h1 : Jt 1 = J₂ := by ext e; simp [Jt]
  simpa [h0, h1] using h01

private lemma isingExpect_edgeSpin_mono_field {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h₁ h₂ : V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (hh₁ : ∀ v, 0 ≤ h₁ v) (hh : ∀ v, h₁ v ≤ h₂ v) (e : Sym2 V) :
    isingExpect E J h₁ (fun σ => edgeSpin σ e) ≤ isingExpect E J h₂ (fun σ => edgeSpin σ e) := by
  rw [← isingExpect_ghost_edgeSpin E J h₁ e, ← isingExpect_ghost_edgeSpin E J h₂ e]
  refine isingExpect_zero_edgeSpin_mono_J (ghostEdges E)
    (ghostCoupling E J h₁) (ghostCoupling E J h₂)
    (fun ep _ => ghostCoupling_nonneg E J h₁ hJ hh₁ ep) ?_ _
  intro ep _
  refine Sym2.ind (fun a b => ?_) ep
  cases a with
  | inl u => cases b with | inl _ => exact le_rfl | inr _ => exact hh u
  | inr _ => cases b with | inl v => exact hh v | inr _ => exact le_rfl

private lemma isingExpect_site_mono_field {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h₁ h₂ : V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (hh₁ : ∀ v, 0 ≤ h₁ v) (hh : ∀ v, h₁ v ≤ h₂ v) (v : V) :
    isingExpect E J h₁ (fun σ => isingSpin (σ v)) ≤
      isingExpect E J h₂ (fun σ => isingSpin (σ v)) := by
  rw [← isingExpect_ghost_siteSpin E J h₁ v, ← isingExpect_ghost_siteSpin E J h₂ v]
  refine isingExpect_zero_edgeSpin_mono_J (ghostEdges E)
    (ghostCoupling E J h₁) (ghostCoupling E J h₂)
    (fun ep _ => ghostCoupling_nonneg E J h₁ hJ hh₁ ep) ?_ _
  intro ep _
  refine Sym2.ind (fun a b => ?_) ep
  cases a with
  | inl u => cases b with | inl _ => exact le_rfl | inr _ => exact hh u
  | inr _ => cases b with | inl w => exact hh w | inr _ => exact le_rfl

private lemma isingExpect_edgeSpin_abs_le {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h h_ref : V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (hh : ∀ v, |h v| ≤ h_ref v) (e : Sym2 V) :
    |isingExpect E J h (fun σ => edgeSpin σ e)| ≤
      isingExpect E J h_ref (fun σ => edgeSpin σ e) := by
  obtain ⟨A, hA⟩ := exists_spinProd_eq_edgeSpin e
  have heq : (fun σ : V → Bool => edgeSpin σ e) = spinProd A := funext hA
  rw [heq]
  calc |isingExpect E J h (spinProd A)|
      ≤ isingExpect E J (fun v => |h v|) (spinProd A) :=
        ising_doubled_sign_comparison E J h hJ A
    _ = isingExpect E J (fun v => |h v|) (fun σ => edgeSpin σ e) := by rw [heq]
    _ ≤ isingExpect E J h_ref (fun σ => edgeSpin σ e) :=
        isingExpect_edgeSpin_mono_field E J (fun v => |h v|) h_ref hJ (fun v => abs_nonneg _) hh e
    _ = isingExpect E J h_ref (spinProd A) := by rw [heq]

private lemma isingExpect_site_abs_le {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h h_ref : V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (hh : ∀ v, |h v| ≤ h_ref v) (v : V) :
    |isingExpect E J h (fun σ => isingSpin (σ v))| ≤
      isingExpect E J h_ref (fun σ => isingSpin (σ v)) := by
  have heq : (fun σ : V → Bool => isingSpin (σ v)) = spinProd {v} := by
    ext σ; simp [spinProd]
  rw [heq]
  calc |isingExpect E J h (spinProd {v})|
      ≤ isingExpect E J (fun u => |h u|) (spinProd {v}) :=
        ising_doubled_sign_comparison E J h hJ {v}
    _ = isingExpect E J (fun u => |h u|) (fun σ => isingSpin (σ v)) := by rw [heq]
    _ ≤ isingExpect E J h_ref (fun σ => isingSpin (σ v)) :=
        isingExpect_site_mono_field E J (fun u => |h u|) h_ref hJ (fun u => abs_nonneg _) hh v
    _ = isingExpect E J h_ref (spinProd {v}) := by rw [heq]

private lemma ising_site_mean_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (hh : ∀ v, 0 ≤ h v) (i : V) :
    0 ≤ isingExpect E J h (fun σ => isingSpin (σ i)) := by
  have heq : (fun σ : V → Bool => isingSpin (σ i)) = spinProd {i} := by
    ext σ; simp [spinProd]
  rw [heq]
  exact ising_griffiths_first E J h hJ hh {i}

/-! ### Planar XY Partition Derivatives, Ghost Identities, and Field Monotonicity -/

private lemma continuous_planarEnergy_full {V : Type*} [Fintype V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h α : V → ℝ) :
    Continuous (fun θ : V → ℝ => planarEnergy E J h α θ) := by
  refine (continuous_finsetSum E fun e _ => continuous_const.mul (continuous_edgeCos e)).add ?_
  exact continuous_finsetSum Finset.univ fun v _ =>
    continuous_const.mul (Real.continuous_cos.comp ((continuous_apply v).sub continuous_const))

private lemma abs_planarEnergy_full_le {V : Type*} [Fintype V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h α : V → ℝ) (θ : V → ℝ) :
    |planarEnergy E J h α θ| ≤ (∑ e ∈ E, |J e|) + ∑ v : V, |h v| := by
  unfold planarEnergy
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_edgeCos_le_one θ e)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

private lemma planarZ_full_pos {V : Type*} [Fintype V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h α : V → ℝ) :
    0 < planarZ E J h α := by
  set B := (∑ e ∈ E, |J e|) + ∑ v : V, |h v|
  have hint : Integrable (fun θ : V → ℝ => Real.exp (planarEnergy E J h α θ))
      (angleProdMeasure V) := by
    refine integrable_angleProd_of_bounded _ (Real.exp B)
      (Real.continuous_exp.comp (continuous_planarEnergy_full E J h α)) fun θ => ?_
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_planarEnergy_full_le E J h α θ))
  calc 0 < Real.exp (-B) := Real.exp_pos (-B)
    _ = ∫ _θ : V → ℝ, Real.exp (-B) ∂(angleProdMeasure V) := by simp
    _ ≤ planarZ E J h α := integral_mono (integrable_const _) hint fun θ =>
        Real.exp_le_exp.mpr (neg_le_of_abs_le (abs_planarEnergy_full_le E J h α θ))

private lemma continuous_planarZ {X V : Type*} [TopologicalSpace X] [CompactSpace X]
    [FirstCountableTopology X] [Fintype V]
    (E : Finset (Sym2 V)) (J : X → Sym2 V → ℝ) (h : X → V → ℝ) (α : V → ℝ)
    (hJ : ∀ e ∈ E, Continuous (fun x => J x e)) (hh : ∀ v, Continuous (fun x => h x v)) :
    Continuous (fun x => planarZ E (J x) (h x) α) := by
  let Bfn : X → ℝ := fun x => (∑ e ∈ E, |J x e|) + ∑ v : V, |h x v|
  have hB_cont : Continuous Bfn :=
    (continuous_finsetSum E fun e he => (hJ e he).abs).add
      (continuous_finsetSum Finset.univ fun v _ => (hh v).abs)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hB_cont.continuousOn
  have hB_le : ∀ x : X, Bfn x ≤ M := fun x =>
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM x (Set.mem_univ x))
  unfold planarZ
  refine continuous_of_dominated
    (F := fun x θ => Real.exp (planarEnergy E (J x) (h x) α θ))
    (fun x => (Real.continuous_exp.comp (continuous_planarEnergy_full E (J x) (h x) α)).aestronglyMeasurable)
    (fun x => Eventually.of_forall fun θ => ?_)
    (integrable_const (Real.exp M))
    (Eventually.of_forall fun θ => Real.continuous_exp.comp ?_)
  · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr
      (((le_abs_self _).trans (abs_planarEnergy_full_le E (J x) (h x) α θ)).trans (hB_le x))
  · refine (continuous_finsetSum E fun e he => (hJ e he).mul continuous_const).add ?_
    exact continuous_finsetSum Finset.univ fun v _ => (hh v).mul continuous_const

private lemma hasDerivAt_planar_weightedIntegral_full {V : Type*} [Fintype V]
    (E : Finset (Sym2 V)) (J J' : ℝ → Sym2 V → ℝ) (h h' : ℝ → V → ℝ) (α : V → ℝ)
    (φ : (V → ℝ) → ℝ) (Mφ : ℝ) (_hMφ : 0 ≤ Mφ)
    (hφ_cont : Continuous φ) (hφ_bound : ∀ θ, |φ θ| ≤ Mφ)
    (a b s₀ : ℝ) (ha : a < s₀) (hb : s₀ < b)
    (M₁ M₂ : Sym2 V → ℝ) (N₁ N₂ : V → ℝ)
    (hJ_deriv : ∀ s ∈ Set.Icc a b, ∀ e ∈ E, HasDerivAt (fun y => J y e) (J' s e) s)
    (hh_deriv : ∀ s ∈ Set.Icc a b, ∀ v : V, HasDerivAt (fun y => h y v) (h' s v) s)
    (hJ_bound : ∀ s ∈ Set.Icc a b, ∀ e ∈ E, |J s e| ≤ M₁ e)
    (hJ'_bound : ∀ s ∈ Set.Icc a b, ∀ e ∈ E, |J' s e| ≤ M₂ e)
    (hh_bound : ∀ s ∈ Set.Icc a b, ∀ v : V, |h s v| ≤ N₁ v)
    (hh'_bound : ∀ s ∈ Set.Icc a b, ∀ v : V, |h' s v| ≤ N₂ v) :
    HasDerivAt
      (fun s => ∫ θ, Real.exp (planarEnergy E (J s) (h s) α θ) * φ θ ∂(angleProdMeasure V))
      ((∑ e ∈ E,
        (∫ θ, Real.exp (planarEnergy E (J s₀) (h s₀) α θ) * (φ θ * edgeCos θ e)
          ∂(angleProdMeasure V)) * J' s₀ e) +
       (∑ v : V,
        (∫ θ, Real.exp (planarEnergy E (J s₀) (h s₀) α θ) * (φ θ * Real.cos (θ v - α v))
          ∂(angleProdMeasure V)) * h' s₀ v)) s₀ := by
  let F (s : ℝ) (θ : V → ℝ) : ℝ := Real.exp (planarEnergy E (J s) (h s) α θ) * φ θ
  let F' (s : ℝ) (θ : V → ℝ) : ℝ :=
    Real.exp (planarEnergy E (J s) (h s) α θ) *
      ((∑ e ∈ E, J' s e * edgeCos θ e) + ∑ v : V, h' s v * Real.cos (θ v - α v)) * φ θ
  let B : ℝ := Real.exp ((∑ e ∈ E, M₁ e) + ∑ v : V, N₁ v) *
    ((∑ e ∈ E, M₂ e) + ∑ v : V, N₂ v) * Mφ
  have hs₀_mem : s₀ ∈ Set.Icc a b := ⟨ha.le, hb.le⟩
  have hM₂_nn : ∀ e ∈ E, 0 ≤ M₂ e := fun e he => (abs_nonneg _).trans (hJ'_bound s₀ hs₀_mem e he)
  have hN₂_nn : ∀ v : V, 0 ≤ N₂ v := fun v => (abs_nonneg _).trans (hh'_bound s₀ hs₀_mem v)
  have hF_cont : ∀ s : ℝ, Continuous (F s) := fun s =>
    (Real.continuous_exp.comp (continuous_planarEnergy_full E (J s) (h s) α)).mul hφ_cont
  have hF'_cont : Continuous (F' s₀) :=
    ((Real.continuous_exp.comp (continuous_planarEnergy_full E (J s₀) (h s₀) α)).mul
      ((continuous_finsetSum E fun e _ => continuous_const.mul (continuous_edgeCos e)).add
        (continuous_finsetSum Finset.univ fun v _ =>
          continuous_const.mul (Real.continuous_cos.comp ((continuous_apply v).sub continuous_const))))).mul
      hφ_cont
  let B₀ := (∑ e ∈ E, |J s₀ e|) + ∑ v : V, |h s₀ v|
  have hF_int : Integrable (F s₀) (angleProdMeasure V) := by
    refine integrable_angleProd_of_bounded (F s₀) (Real.exp B₀ * Mφ) (hF_cont s₀) fun θ => ?_
    dsimp [F]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul
      (Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_planarEnergy_full_le E (J s₀) (h s₀) α θ)))
      (hφ_bound θ) (abs_nonneg _) (Real.exp_pos _).le
  have h_bound : ∀ᵐ θ ∂(angleProdMeasure V), ∀ s ∈ Set.Icc a b, ‖F' s θ‖ ≤ B := by
    refine Eventually.of_forall fun θ s hs => ?_
    rw [Real.norm_eq_abs]; dsimp [F', B]
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (planarEnergy E (J s) (h s) α θ) ≤
        Real.exp ((∑ e ∈ E, M₁ e) + ∑ v : V, N₁ v) := by
      refine Real.exp_le_exp.mpr ?_
      calc planarEnergy E (J s) (h s) α θ
          ≤ |planarEnergy E (J s) (h s) α θ| := le_abs_self _
        _ ≤ (∑ e ∈ E, |J s e|) + ∑ v : V, |h s v| := abs_planarEnergy_full_le _ _ _ _ _
        _ ≤ (∑ e ∈ E, M₁ e) + ∑ v : V, N₁ v :=
            add_le_add (Finset.sum_le_sum fun e he => hJ_bound s hs e he)
              (Finset.sum_le_sum fun v _ => hh_bound s hs v)
    have hsum : |(∑ e ∈ E, J' s e * edgeCos θ e) + ∑ v : V, h' s v * Real.cos (θ v - α v)| ≤
        (∑ e ∈ E, M₂ e) + ∑ v : V, N₂ v := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e he => ?_)
        rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (abs_edgeCos_le_one θ e)).trans
          (hJ'_bound s hs e he)
      · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
        rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
          (hh'_bound s hs v)
    refine mul_le_mul (mul_le_mul hexp hsum (abs_nonneg _) (Real.exp_pos _).le)
      (hφ_bound θ) (abs_nonneg _)
      (mul_nonneg (Real.exp_pos _).le
        (add_nonneg (Finset.sum_nonneg hM₂_nn) (Finset.sum_nonneg fun v _ => hN₂_nn v)))
  have h_diff : ∀ᵐ θ ∂(angleProdMeasure V), ∀ s ∈ Set.Icc a b,
      HasDerivAt (fun y => F y θ) (F' s θ) s := by
    refine Eventually.of_forall fun θ s hs => ?_
    have hE1 : HasDerivAt (fun y => ∑ e ∈ E, J y e * edgeCos θ e)
        (∑ e ∈ E, J' s e * edgeCos θ e) s :=
      HasDerivAt.fun_sum fun e he => (hJ_deriv s hs e he).mul_const (edgeCos θ e)
    have hE2 : HasDerivAt (fun y => ∑ v : V, h y v * Real.cos (θ v - α v))
        (∑ v : V, h' s v * Real.cos (θ v - α v)) s :=
      HasDerivAt.fun_sum fun v _ => (hh_deriv s hs v).mul_const (Real.cos (θ v - α v))
    exact (hE1.fun_add hE2).exp.mul_const (φ θ)
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Icc_mem_nhds ha hb) (Eventually.of_forall fun s => (hF_cont s).aestronglyMeasurable)
    hF_int hF'_cont.aestronglyMeasurable h_bound (integrable_const B) h_diff).2
  convert key using 1
  let g1 : Sym2 V → (V → ℝ) → ℝ := fun e θ =>
    (Real.exp (planarEnergy E (J s₀) (h s₀) α θ) * (φ θ * edgeCos θ e)) * J' s₀ e
  let g2 : V → (V → ℝ) → ℝ := fun v θ =>
    (Real.exp (planarEnergy E (J s₀) (h s₀) α θ) * (φ θ * Real.cos (θ v - α v))) * h' s₀ v
  have hg1_int : ∀ e ∈ E, Integrable (g1 e) (angleProdMeasure V) := fun e _ => by
    refine integrable_angleProd_of_bounded (g1 e) (Real.exp B₀ * Mφ * |J' s₀ e|)
      (((Real.continuous_exp.comp (continuous_planarEnergy_full E (J s₀) (h s₀) α)).mul
        (hφ_cont.mul (continuous_edgeCos e))).mul continuous_const) fun θ => ?_
    dsimp [g1]; rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    exact mul_le_mul
      (Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_planarEnergy_full_le E (J s₀) (h s₀) α θ)))
      ((mul_le_of_le_one_right (abs_nonneg _) (abs_edgeCos_le_one θ e)).trans (hφ_bound θ))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.exp_pos _).le
  have hg2_int : ∀ v : V, Integrable (g2 v) (angleProdMeasure V) := fun v => by
    refine integrable_angleProd_of_bounded (g2 v) (Real.exp B₀ * Mφ * |h' s₀ v|)
      (((Real.continuous_exp.comp (continuous_planarEnergy_full E (J s₀) (h s₀) α)).mul
        (hφ_cont.mul (Real.continuous_cos.comp ((continuous_apply v).sub continuous_const)))).mul
        continuous_const) fun θ => ?_
    dsimp [g2]; rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    exact mul_le_mul
      (Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_planarEnergy_full_le E (J s₀) (h s₀) α θ)))
      ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (hφ_bound θ))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.exp_pos _).le
  have hrew : (fun θ => F' s₀ θ) =
      fun θ => (∑ e ∈ E, g1 e θ) + (∑ v : V, g2 v θ) := by
    funext θ; dsimp [F', g1, g2]
    rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hrew, integral_add (integrable_finsetSum E hg1_int)
      (integrable_finsetSum Finset.univ fun v _ => hg2_int v),
    integral_finsetSum E hg1_int,
    integral_finsetSum Finset.univ (fun v _ => hg2_int v)]
  congr 1
  · exact Finset.sum_congr rfl fun e _ => (integral_mul_const _ _).symm
  · exact Finset.sum_congr rfl fun v _ => (integral_mul_const _ _).symm

private lemma hasDerivAt_log_planarZ_full {V : Type*} [Fintype V]
    (E : Finset (Sym2 V)) (J J' : ℝ → Sym2 V → ℝ) (h h' : ℝ → V → ℝ) (α : V → ℝ)
    (a b s₀ : ℝ) (ha : a < s₀) (hb : s₀ < b)
    (M₁ M₂ : Sym2 V → ℝ) (N₁ N₂ : V → ℝ)
    (hJ_deriv : ∀ s ∈ Set.Icc a b, ∀ e ∈ E, HasDerivAt (fun y => J y e) (J' s e) s)
    (hh_deriv : ∀ s ∈ Set.Icc a b, ∀ v : V, HasDerivAt (fun y => h y v) (h' s v) s)
    (hJ_bound : ∀ s ∈ Set.Icc a b, ∀ e ∈ E, |J s e| ≤ M₁ e)
    (hJ'_bound : ∀ s ∈ Set.Icc a b, ∀ e ∈ E, |J' s e| ≤ M₂ e)
    (hh_bound : ∀ s ∈ Set.Icc a b, ∀ v : V, |h s v| ≤ N₁ v)
    (hh'_bound : ∀ s ∈ Set.Icc a b, ∀ v : V, |h' s v| ≤ N₂ v) :
    HasDerivAt (fun s => Real.log (planarZ E (J s) (h s) α))
      ((∑ e ∈ E, planarExpect E (J s₀) (h s₀) α (fun θ => edgeCos θ e) * J' s₀ e) +
       (∑ v : V, planarExpect E (J s₀) (h s₀) α (fun θ => Real.cos (θ v - α v)) * h' s₀ v)) s₀ := by
  have hZ : HasDerivAt (fun s => planarZ E (J s) (h s) α)
      ((∑ e ∈ E,
        (∫ θ, Real.exp (planarEnergy E (J s₀) (h s₀) α θ) * edgeCos θ e
          ∂(angleProdMeasure V)) * J' s₀ e) +
       (∑ v : V,
        (∫ θ, Real.exp (planarEnergy E (J s₀) (h s₀) α θ) * Real.cos (θ v - α v)
          ∂(angleProdMeasure V)) * h' s₀ v)) s₀ := by
    convert hasDerivAt_planar_weightedIntegral_full E J J' h h' α
      (fun _ => 1) 1 zero_le_one continuous_const (fun _ => by norm_num)
      a b s₀ ha hb M₁ M₂ N₁ N₂ hJ_deriv hh_deriv hJ_bound hJ'_bound hh_bound hh'_bound using 1
    · ext s; simp [planarZ]
    · congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by simp
  convert hZ.log (planarZ_full_pos E (J s₀) (h s₀) α).ne' using 1
  rw [add_div, Finset.sum_div, Finset.sum_div]
  congr 1
  · exact Finset.sum_congr rfl fun e _ => by simp only [planarExpect, mul_div_right_comm]
  · exact Finset.sum_congr rfl fun v _ => by simp only [planarExpect, mul_div_right_comm]

/-! #### Planar Ghost Identities via Torus Shift Invariance -/

private abbrev S1 : Type := AddCircle (2 * Real.pi)
private instance fact_two_pi_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private lemma measurePreserving_mk_circleAngleLaw :
    MeasurePreserving ((↑) : ℝ → S1) circleAngleLaw
      (AddCircle.haarAddCircle (T := 2 * Real.pi)) := by
  refine ⟨AddCircle.measurable_mk', ?_⟩
  rw [circleAngleLaw, Measure.map_smul _ AddCircle.measurable_mk'.aemeasurable,
    Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi)).symm]
  have hmk := (AddCircle.measurePreserving_mk (2 * Real.pi) 0).map_eq
  rw [zero_add] at hmk
  rw [hmk, AddCircle.volume_eq_smul_haarAddCircle, smul_smul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne' ENNReal.ofReal_ne_top,
    one_smul]

private lemma integral_circleAngleLaw_add_right {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_per : Function.Periodic f (2 * Real.pi)) (θ₀ : ℝ) :
    ∫ φ, f (φ + θ₀) ∂circleAngleLaw = ∫ φ, f φ ∂circleAngleLaw := by
  let fS : S1 → ℝ := hf_per.lift
  have hfS_cont : Continuous fS := hf_cont.quotient_liftOn' _
  have hmp := measurePreserving_mk_circleAngleLaw
  have h1 : ∫ φ, f φ ∂circleAngleLaw = ∫ z, fS z ∂(AddCircle.haarAddCircle (T := 2 * Real.pi)) := by
    have hmap := integral_map (μ := circleAngleLaw) hmp.measurable.aemeasurable
      (f := fS) (by rw [hmp.map_eq]; exact hfS_cont.aestronglyMeasurable)
    rw [hmp.map_eq] at hmap
    exact hmap.symm
  have h2 : ∫ φ, f (φ + θ₀) ∂circleAngleLaw =
      ∫ z, fS (z + (θ₀ : S1)) ∂(AddCircle.haarAddCircle (T := 2 * Real.pi)) := by
    have hfun : (fun φ : ℝ => f (φ + θ₀)) = fun (φ : ℝ) => fS ((φ : S1) + (θ₀ : S1)) := by
      funext φ; rw [← QuotientAddGroup.mk_add]; rfl
    rw [hfun]
    have hmap := integral_map (μ := circleAngleLaw) hmp.measurable.aemeasurable
      (f := fun z : S1 => fS (z + (θ₀ : S1)))
      (by rw [hmp.map_eq]; exact (hfS_cont.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
    rw [hmp.map_eq] at hmap
    exact hmap.symm
  rw [h1, h2]
  exact integral_add_right_eq_self fS (θ₀ : S1)

private def torusMeasureV (W : Type*) [Fintype W] : Measure (W → S1) :=
  Measure.pi (fun _ : W => AddCircle.haarAddCircle (T := 2 * Real.pi))

private instance torusMeasureV_isProb (W : Type*) [Fintype W] :
    IsProbabilityMeasure (torusMeasureV W) := by
  unfold torusMeasureV; infer_instance

private def toTorusV {W : Type*} (θ : W → ℝ) : W → S1 := fun v => (θ v : S1)

private lemma measurePreserving_toTorusV (W : Type*) [Fintype W] :
    MeasurePreserving (toTorusV (W := W)) (angleProdMeasure W) (torusMeasureV W) :=
  measurePreserving_pi (fun _ : W => circleAngleLaw)
    (fun _ : W => AddCircle.haarAddCircle (T := 2 * Real.pi))
    (fun _ => measurePreserving_mk_circleAngleLaw)

private lemma integral_angleProd_shift {V : Type*} [Fintype V]
    {ΦS : (V → S1) → ℝ} (hΦS : Continuous ΦS) (φ : ℝ) :
    ∫ θ, ΦS (toTorusV (fun v => θ v - φ)) ∂(angleProdMeasure V) =
      ∫ θ, ΦS (toTorusV θ) ∂(angleProdMeasure V) := by
  have hmp := measurePreserving_toTorusV V
  have hR : ∫ θ, ΦS (toTorusV θ) ∂(angleProdMeasure V) = ∫ z, ΦS z ∂(torusMeasureV V) := by
    have hm := integral_map (μ := angleProdMeasure V) hmp.measurable.aemeasurable
      (f := ΦS) (by rw [hmp.map_eq]; exact hΦS.aestronglyMeasurable)
    rw [hmp.map_eq] at hm; exact hm.symm
  let c : S1 := (φ : S1)
  let sh : (V → S1) → (V → S1) := fun z v => z v + (-c)
  have hsh_cont : Continuous sh := continuous_pi fun v => (continuous_apply v).add continuous_const
  have hsh_mp : MeasurePreserving sh (torusMeasureV V) (torusMeasureV V) :=
    measurePreserving_pi _ _ fun _ =>
      ⟨(continuous_id.add continuous_const).measurable, map_add_right_eq_self _ (-c)⟩
  have hfun : (fun θ : V → ℝ => ΦS (toTorusV (fun v => θ v - φ))) =
      fun θ => ΦS (sh (toTorusV θ)) := by funext θ; rfl
  rw [hfun, hR]
  have hm1 := integral_map (μ := angleProdMeasure V) hmp.measurable.aemeasurable
    (f := fun z => ΦS (sh z)) (by rw [hmp.map_eq]; exact (hΦS.comp hsh_cont).aestronglyMeasurable)
  rw [hmp.map_eq] at hm1
  rw [← hm1]
  have hm2 := integral_map (μ := torusMeasureV V) hsh_mp.measurable.aemeasurable
    (f := ΦS) (by rw [hsh_mp.map_eq]; exact hΦS.aestronglyMeasurable)
  rw [hsh_mp.map_eq] at hm2
  exact hm2.symm

private instance : IsProbabilityMeasure circleAngleLaw := isProbabilityMeasure_circleAngleLaw

private lemma angleProdMeasure_sumUnit_eq {V : Type*} [Fintype V] :
    ((angleProdMeasure V).prod circleAngleLaw).map
      (fun p : (V → ℝ) × ℝ => Sum.elim p.1 (fun _ => p.2)) =
    angleProdMeasure (V ⊕ Unit) := by
  let unsplit : (V → ℝ) × ℝ → (V ⊕ Unit → ℝ) := fun p => Sum.elim p.1 (fun _ => p.2)
  have hunsplit_m : Measurable unsplit :=
    measurable_pi_iff.mpr fun x =>
      Sum.casesOn x (fun v => (measurable_pi_apply v).comp measurable_fst) (fun _ => measurable_snd)
  symm
  unfold angleProdMeasure
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hunsplit_m (MeasurableSet.univ_pi hs)]
  have hpre : unsplit ⁻¹' Set.univ.pi s =
      (Set.univ.pi (fun v : V => s (Sum.inl v))) ×ˢ (s (Sum.inr ())) := by
    ext ⟨θ, φ⟩
    simp only [unsplit, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    exact ⟨fun h => ⟨fun v => h (Sum.inl v), h (Sum.inr ())⟩,
      fun ⟨h1, h2⟩ x => Sum.casesOn x h1 (fun u => by cases u; exact h2)⟩
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Fintype.prod_sum_type]
  congr 1
  exact (Fintype.prod_unique (fun a₂ : Unit => circleAngleLaw (s (Sum.inr a₂)))).symm

private lemma planarEnergy_ghost_eq {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ) (θ : V → ℝ) (φ : ℝ) :
    planarEnergy (ghostEdges E) (ghostCoupling E J h) 0 0 (Sum.elim θ (fun _ => φ)) =
      planarEnergy E J h 0 (fun v => θ v - φ) := by
  unfold planarEnergy ghostEdges
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, sub_zero]
  rw [Finset.sum_union (ghostEdges_disjoint E),
    Finset.sum_image (fun e₁ _ e₂ _ h => Sym2.map.injective Sum.inl_injective h),
    Finset.sum_image (fun v₁ _ v₂ _ h => by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Sum.inl.inj h1
      · exact (Sum.inl_ne_inr h1).elim)]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun e he => ?_
    refine Sym2.ind (fun u v => ?_) e he
    intro huv
    simp only [Sym2.map_mk, ghostCoupling, Sym2.lift_mk, huv, ↓reduceIte, edgeCos, Sum.elim_inl]
    congr 2; ring
  · refine Finset.sum_congr rfl fun v _ => ?_
    simp [ghostCoupling, edgeCos]

private lemma planar_ghost_integral_eq {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (psip : (V ⊕ Unit → ℝ) → ℝ) (ψ : (V → ℝ) → ℝ) (ΦS : (V → S1) → ℝ)
    (hpsip_cont : Continuous psip) (hΦS_cont : Continuous ΦS)
    (hψ_match : ∀ (θ : V → ℝ) (φ : ℝ),
      psip (Sum.elim θ (fun _ => φ)) = ψ (fun v => θ v - φ))
    (hΦS_eq : ∀ θ : V → ℝ, Real.exp (planarEnergy E J h 0 θ) * ψ θ = ΦS (toTorusV θ)) :
    (∫ thetap, Real.exp (planarEnergy (ghostEdges E) (ghostCoupling E J h) 0 0 thetap) * psip thetap
      ∂(angleProdMeasure (V ⊕ Unit))) =
    (∫ θ, Real.exp (planarEnergy E J h 0 θ) * ψ θ ∂(angleProdMeasure V)) := by
  let unsplit : (V → ℝ) × ℝ → (V ⊕ Unit → ℝ) := fun p => Sum.elim p.1 (fun _ => p.2)
  have hunsplit_cont : Continuous unsplit :=
    continuous_pi fun x =>
      Sum.casesOn x (fun v => (continuous_apply v).comp continuous_fst) (fun _ => continuous_snd)
  have hint_cont : Continuous (fun thetap =>
      Real.exp (planarEnergy (ghostEdges E) (ghostCoupling E J h) 0 0 thetap) * psip thetap) :=
    (Real.continuous_exp.comp (continuous_planarEnergy_full _ _ 0 0)).mul hpsip_cont
  rw [← angleProdMeasure_sumUnit_eq,
    integral_map hunsplit_cont.measurable.aemeasurable
      (by rw [angleProdMeasure_sumUnit_eq]; exact hint_cont.aestronglyMeasurable)]
  have hprod_int : Integrable
      (fun p : (V → ℝ) × ℝ =>
        Real.exp (planarEnergy (ghostEdges E) (ghostCoupling E J h) 0 0 (unsplit p)) *
          psip (unsplit p))
      ((angleProdMeasure V).prod circleAngleLaw) := by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hΦS_cont.continuousOn
    refine Integrable.of_bound (hint_cont.comp hunsplit_cont).aestronglyMeasurable M
      (Eventually.of_forall fun ⟨θ, φ⟩ => ?_)
    dsimp [unsplit]
    rw [planarEnergy_ghost_eq, hψ_match, hΦS_eq]
    exact hM _ (Set.mem_univ _)
  rw [integral_prod_symm _ hprod_int]
  have hslice : ∀ φ : ℝ,
      ∫ θ, Real.exp (planarEnergy (ghostEdges E) (ghostCoupling E J h) 0 0 (unsplit (θ, φ))) *
        psip (unsplit (θ, φ)) ∂(angleProdMeasure V) =
      ∫ θ, Real.exp (planarEnergy E J h 0 θ) * ψ θ ∂(angleProdMeasure V) := by
    intro φ
    dsimp [unsplit]
    simp_rw [planarEnergy_ghost_eq, hψ_match, hΦS_eq]
    exact integral_angleProd_shift hΦS_cont φ
  simp_rw [hslice, integral_const, probReal_univ, one_smul]

private def circleCosS1 : S1 → ℝ := Real.cos_periodic.lift
private lemma continuous_circleCosS1 : Continuous circleCosS1 := Real.continuous_cos.quotient_liftOn' _
@[simp] private lemma circleCosS1_coe (x : ℝ) : circleCosS1 (x : S1) = Real.cos x := rfl
private lemma circleCosS1_neg (z : S1) : circleCosS1 (-z) = circleCosS1 z := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [← QuotientAddGroup.mk_neg, circleCosS1_coe, circleCosS1_coe, Real.cos_neg]

private def torusEdgeCosV {W : Type*} (z : W → S1) : Sym2 W → ℝ :=
  Sym2.lift ⟨fun u v => circleCosS1 (z u - z v), fun u v => by
    dsimp; rw [← circleCosS1_neg, neg_sub]⟩

private lemma continuous_torusEdgeCosV {W : Type*} (e : Sym2 W) :
    Continuous (fun z : W → S1 => torusEdgeCosV z e) :=
  Sym2.ind (fun u v => continuous_circleCosS1.comp ((continuous_apply u).sub (continuous_apply v))) e

private lemma torusEdgeCosV_toTorusV {W : Type*} (θ : W → ℝ) (e : Sym2 W) :
    torusEdgeCosV (toTorusV θ) e = edgeCos θ e := by
  refine Sym2.ind (fun u v => ?_) e
  change circleCosS1 ((θ u : S1) - (θ v : S1)) = Real.cos (θ u - θ v)
  rw [← QuotientAddGroup.mk_sub, circleCosS1_coe]

private def torusEnergyV {V : Type*} [Fintype V] (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (z : V → S1) : ℝ :=
  (∑ e ∈ E, J e * torusEdgeCosV z e) + ∑ v : V, h v * circleCosS1 (z v)

private lemma continuous_torusEnergyV {V : Type*} [Fintype V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ) :
    Continuous (torusEnergyV E J h) :=
  (continuous_finsetSum E fun e _ => continuous_const.mul (continuous_torusEdgeCosV e)).add
    (continuous_finsetSum Finset.univ fun v _ =>
      continuous_const.mul (continuous_circleCosS1.comp (continuous_apply v)))

private lemma torusEnergyV_toTorusV {V : Type*} [Fintype V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ) (θ : V → ℝ) :
    torusEnergyV E J h (toTorusV θ) = planarEnergy E J h 0 θ := by
  unfold torusEnergyV planarEnergy
  refine congrArg₂ (· + ·) ?_ ?_
  · exact Finset.sum_congr rfl fun e _ => by rw [torusEdgeCosV_toTorusV]
  · exact Finset.sum_congr rfl fun v _ => by simp [toTorusV, sub_zero]

private lemma planarZ_ghost_eq {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ) :
    planarZ (ghostEdges E) (ghostCoupling E J h) 0 0 = planarZ E J h 0 := by
  have h := planar_ghost_integral_eq E J h (fun _ => 1) (fun _ => 1)
    (fun z => Real.exp (torusEnergyV E J h z))
    continuous_const (Real.continuous_exp.comp (continuous_torusEnergyV E J h))
    (fun _ _ => rfl)
    (fun θ => by simp [torusEnergyV_toTorusV])
  simpa [planarZ] using h

private lemma planarExpect_ghost_edgeCos {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ) (e : Sym2 V) :
    planarExpect (ghostEdges E) (ghostCoupling E J h) 0 0
      (fun thetap => edgeCos thetap (Sym2.map Sum.inl e)) =
    planarExpect E J h 0 (fun θ => edgeCos θ e) := by
  unfold planarExpect
  rw [planarZ_ghost_eq]
  congr 1
  exact planar_ghost_integral_eq E J h
    (fun thetap => edgeCos thetap (Sym2.map Sum.inl e))
    (fun θ => edgeCos θ e)
    (fun z => Real.exp (torusEnergyV E J h z) * torusEdgeCosV z e)
    (continuous_edgeCos _)
    ((Real.continuous_exp.comp (continuous_torusEnergyV E J h)).mul (continuous_torusEdgeCosV e))
    (fun θ φ => by
      refine Sym2.ind (fun u v => ?_) e
      simp only [Sym2.map_mk, edgeCos, Sym2.lift_mk, Sum.elim_inl]
      congr 1; ring)
    (fun θ => by rw [torusEnergyV_toTorusV, torusEdgeCosV_toTorusV])

private lemma planarExpect_ghost_siteCos {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ) (v : V) :
    planarExpect (ghostEdges E) (ghostCoupling E J h) 0 0
      (fun thetap => edgeCos thetap s(Sum.inl v, Sum.inr ())) =
    planarExpect E J h 0 (fun θ => Real.cos (θ v)) := by
  unfold planarExpect
  rw [planarZ_ghost_eq]
  congr 1
  exact planar_ghost_integral_eq E J h
    (fun thetap => edgeCos thetap s(Sum.inl v, Sum.inr ()))
    (fun θ => Real.cos (θ v))
    (fun z => Real.exp (torusEnergyV E J h z) * circleCosS1 (z v))
    (continuous_edgeCos _)
    ((Real.continuous_exp.comp (continuous_torusEnergyV E J h)).mul
      (continuous_circleCosS1.comp (continuous_apply v)))
    (fun θ φ => by simp [edgeCos])
    (fun θ => by rw [torusEnergyV_toTorusV]; simp [toTorusV])

private lemma planarExpect_zero_edgeCos_mono_J {W : Type*} [Fintype W] [DecidableEq W]
    (E : Finset (Sym2 W)) (J₁ J₂ : Sym2 W → ℝ)
    (hJ₁ : ∀ e ∈ E, 0 ≤ J₁ e) (hJ : ∀ e ∈ E, J₁ e ≤ J₂ e) (e₀ : Sym2 W) :
    planarExpect E J₁ 0 0 (fun θ => edgeCos θ e₀) ≤
      planarExpect E J₂ 0 0 (fun θ => edgeCos θ e₀) := by
  let Jt : ℝ → Sym2 W → ℝ := fun t e => (1 - t) * J₁ e + t * J₂ e
  let J' : ℝ → Sym2 W → ℝ := fun _ e => J₂ e - J₁ e
  have hderiv : ∀ t : ℝ, HasDerivAt
      (fun s => planarExpect E (Jt s) 0 0 (fun θ => edgeCos θ e₀))
      (∑ e ∈ E,
        (planarExpect E (Jt t) 0 0 (fun θ => edgeCos θ e₀ * edgeCos θ e) -
          planarExpect E (Jt t) 0 0 (fun θ => edgeCos θ e₀) *
            planarExpect E (Jt t) 0 0 (fun θ => edgeCos θ e)) * J' t e) t := by
    intro t
    refine hasDerivAt_planarExpect_edgeCos E Jt J' e₀ (t - 1) (t + 1) t
      (by linarith) (by linarith)
      (fun e => (|t| + 2) * (|J₁ e| + |J₂ e|))
      (fun e => |J₂ e - J₁ e|)
      (fun s _ e _ => ?_) (fun s hs e _ => ?_) (fun _ _ e _ => le_rfl)
    · have h1 : HasDerivAt (fun y : ℝ => (1 - y) * J₁ e) (-J₁ e) s := by
        simpa using ((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)).mul_const (J₁ e)
      have h2 : HasDerivAt (fun y : ℝ => y * J₂ e) (J₂ e) s := by
        simpa using (hasDerivAt_id s).mul_const (J₂ e)
      convert h1.fun_add h2 using 1; dsimp [J']; ring
    · dsimp [Jt]
      have hs_abs : |s| ≤ |t| + 1 := by
        rw [abs_le]; constructor <;> linarith [hs.1, hs.2, le_abs_self t, neg_le_abs t]
      have h1s : |1 - s| ≤ |t| + 2 := by
        rw [abs_le]; constructor <;> linarith [hs.1, hs.2, le_abs_self t, neg_le_abs t]
      calc |(1 - s) * J₁ e + s * J₂ e|
          ≤ |1 - s| * |J₁ e| + |s| * |J₂ e| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ (|t| + 2) * |J₁ e| + (|t| + 2) * |J₂ e| :=
            add_le_add (mul_le_mul_of_nonneg_right h1s (abs_nonneg _))
              (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
        _ = (|t| + 2) * (|J₁ e| + |J₂ e|) := by ring
  have hmono : MonotoneOn (fun s => planarExpect E (Jt s) 0 0 (fun θ => edgeCos θ e₀)) (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact fun t _ => (hderiv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht01 := interior_subset ht
      rw [(hderiv t).deriv]
      have hJt_nn : ∀ e ∈ E, 0 ≤ Jt t e := fun e he => by
        dsimp [Jt]; nlinarith [hJ₁ e he, hJ e he, ht01.1, ht01.2]
      refine Finset.sum_nonneg fun e he => mul_nonneg ?_ (sub_nonneg.mpr (hJ e he))
      exact sub_nonneg.mpr (planar_cos_cov_nonneg E (Jt t) 0 hJt_nn (fun _ => le_rfl) e₀ e)
  have h01 := hmono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  have h0 : Jt 0 = J₁ := by ext e; simp [Jt]
  have h1 : Jt 1 = J₂ := by ext e; simp [Jt]
  simpa [h0, h1] using h01

private lemma planarExpect_edgeCos_mono_field {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h₁ h₂ : V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (hh₁ : ∀ v, 0 ≤ h₁ v) (hh : ∀ v, h₁ v ≤ h₂ v) (e : Sym2 V) :
    planarExpect E J h₁ 0 (fun θ => edgeCos θ e) ≤
      planarExpect E J h₂ 0 (fun θ => edgeCos θ e) := by
  rw [← planarExpect_ghost_edgeCos E J h₁ e, ← planarExpect_ghost_edgeCos E J h₂ e]
  refine planarExpect_zero_edgeCos_mono_J (ghostEdges E)
    (ghostCoupling E J h₁) (ghostCoupling E J h₂)
    (fun ep _ => ghostCoupling_nonneg E J h₁ hJ hh₁ ep) ?_ _
  intro ep _
  refine Sym2.ind (fun a b => ?_) ep
  cases a with
  | inl u => cases b with | inl _ => exact le_rfl | inr _ => exact hh u
  | inr _ => cases b with | inl w => exact hh w | inr _ => exact le_rfl

private lemma planarExpect_cos_mono_field {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h₁ h₂ : V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (hh₁ : ∀ v, 0 ≤ h₁ v) (hh : ∀ v, h₁ v ≤ h₂ v) (v : V) :
    planarExpect E J h₁ 0 (fun θ => Real.cos (θ v)) ≤
      planarExpect E J h₂ 0 (fun θ => Real.cos (θ v)) := by
  rw [← planarExpect_ghost_siteCos E J h₁ v, ← planarExpect_ghost_siteCos E J h₂ v]
  refine planarExpect_zero_edgeCos_mono_J (ghostEdges E)
    (ghostCoupling E J h₁) (ghostCoupling E J h₂)
    (fun ep _ => ghostCoupling_nonneg E J h₁ hJ hh₁ ep) ?_ _
  intro ep _
  refine Sym2.ind (fun a b => ?_) ep
  cases a with
  | inl u => cases b with | inl _ => exact le_rfl | inr _ => exact hh u
  | inr _ => cases b with | inl w => exact hh w | inr _ => exact le_rfl

private lemma planarExpect_edgeCos_abs_le {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h_b h_ref α : V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (hh_b : ∀ v, 0 ≤ h_b v) (hh_le : ∀ v, h_b v ≤ h_ref v) (e : Sym2 V) :
    |planarExpect E J h_b α (fun θ => edgeCos θ e)| ≤
      planarExpect E J h_ref 0 (fun θ => edgeCos θ e) := by
  refine Sym2.ind (fun u w => ?_) e
  let k : V → ℤ := fun v => (if v = u then 1 else 0) - (if v = w then 1 else 0)
  have hcharge : ∀ θ : V → ℝ, ∑ v : V, (k v : ℝ) * θ v = θ u - θ w := by
    intro θ
    calc ∑ v : V, (k v : ℝ) * θ v
        = (∑ v : V, if v = u then θ v else 0) - (∑ v : V, if v = w then θ v else 0) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          dsimp [k]; split_ifs <;> push_cast <;> ring
      _ = θ u - θ w := by simp
  have hf := planar_fourier_boundary_le_aligned E J h_b α hJ hh_b k 0
  have heq1 : (fun θ : V → ℝ => Real.cos ((∑ v : V, (k v : ℝ) * θ v) + 0)) =
      fun θ => edgeCos θ s(u, w) := by ext θ; simp [hcharge, edgeCos]
  have heq0 : (fun θ : V → ℝ => Real.cos (∑ v : V, (k v : ℝ) * θ v)) =
      fun θ => edgeCos θ s(u, w) := by ext θ; simp [hcharge, edgeCos]
  rw [heq1, heq0] at hf
  exact hf.trans (planarExpect_edgeCos_mono_field E J h_b h_ref hJ hh_b hh_le s(u, w))

private lemma planarExpect_siteCos_abs_le {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h_b h_ref α : V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (hh_b : ∀ v, 0 ≤ h_b v) (hh_le : ∀ v, h_b v ≤ h_ref v) (v : V) :
    |planarExpect E J h_b α (fun θ => Real.cos (θ v - α v))| ≤
      planarExpect E J h_ref 0 (fun θ => Real.cos (θ v)) := by
  let k : V → ℤ := fun u => if u = v then 1 else 0
  have hcharge : ∀ θ : V → ℝ, ∑ u : V, (k u : ℝ) * θ u = θ v := by
    intro θ
    calc ∑ u : V, (k u : ℝ) * θ u = ∑ u : V, if u = v then θ u else 0 :=
          Finset.sum_congr rfl fun u _ => by dsimp [k]; split_ifs <;> simp
      _ = θ v := by simp
  have hf := planar_fourier_boundary_le_aligned E J h_b α hJ hh_b k (-α v)
  have heq1 : (fun θ : V → ℝ => Real.cos ((∑ u : V, (k u : ℝ) * θ u) + (-α v))) =
      fun θ => Real.cos (θ v - α v) := by ext θ; rw [hcharge, sub_eq_add_neg]
  have heq0 : (fun θ : V → ℝ => Real.cos (∑ u : V, (k u : ℝ) * θ u)) =
      fun θ => Real.cos (θ v) := by ext θ; rw [hcharge]
  rw [heq1, heq0] at hf
  exact hf.trans (planarExpect_cos_mono_field E J h_b h_ref hJ hh_b hh_le v)

private lemma planar_siteCos_mean_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (hh : ∀ v, 0 ≤ h v) (i : V) :
    0 ≤ planarExpect E J h 0 (fun θ => Real.cos (θ i)) := by
  let k : V → ℤ := fun v => if v = i then 1 else 0
  have hk := planar_cos_mean_nonneg E J h hJ hh k
  convert hk using 2
  ext θ
  congr 1
  calc θ i = ∑ v : V, if v = i then θ v else 0 := by simp
    _ = ∑ v : V, (k v : ℝ) * θ v :=
        Finset.sum_congr rfl fun v _ => by dsimp [k]; split_ifs <;> simp

/-! ### Supermodularity of Aligned Transverse Reference Weights (`n = 2` and `n = 3`) -/

private def alignedRefLogZ2 {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (β : ℝ) (c : V → ℝ) (r : V → ℝ) : ℝ :=
  Real.log (isingZ E (fun e => β * edgeValProd r e) 0) +
    Real.log (isingZ E (fun e => β * edgeValProd (fun v => qFun (r v)) e)
      (fun v => c v * qFun (r v)))

private def alignedRefLogZ3 {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (β : ℝ) (c : V → ℝ) (r : V → ℝ) : ℝ :=
  Real.log (isingZ E (fun e => β * edgeValProd r e) 0) +
    Real.log (planarZ E (fun e => β * edgeValProd (fun v => qFun (r v)) e)
      (fun v => c v * qFun (r v)) 0)

private lemma ghost_q_coupling_eq {V : Type*} [DecidableEq V]
    (E : Finset (Sym2 V)) (β : ℝ) (c : V → ℝ) (r : V → ℝ) :
    let qg := qFun (1 / 2)
    let Kp := ghostCoupling E (fun _ => β) (fun v => c v / qg)
    let rp : V ⊕ Unit → ℝ := Sum.elim r (fun _ => 1 / 2)
    ghostCoupling E (fun e => β * edgeValProd (fun v => qFun (r v)) e)
      (fun v => c v * qFun (r v)) =
    fun ep => Kp ep * edgeValProd (fun w => qFun (rp w)) ep := by
  intro qg Kp rp
  have hqg_pos : 0 < qg := by dsimp [qg, qFun]; exact Real.sqrt_pos.mpr (by norm_num)
  funext ep
  refine Sym2.ind (fun a b => ?_) ep
  cases a with
  | inl u =>
    cases b with
    | inl v =>
      change (if s(u, v) ∈ E then β * (qFun (r u) * qFun (r v)) else 0) =
        (if s(u, v) ∈ E then β else 0) * (qFun (r u) * qFun (r v))
      split_ifs <;> ring
    | inr u' =>
      cases u'
      change c u * qFun (r u) = (c u / qg) * (qFun (r u) * qg)
      field_simp [hqg_pos.ne']
  | inr u' =>
    cases u'
    cases b with
    | inl v =>
      change c v * qFun (r v) = (c v / qg) * (qg * qFun (r v))
      field_simp [hqg_pos.ne']
    | inr v' =>
      cases v'
      change (0 : ℝ) = 0 * (qg * qg)
      ring

private lemma sumElim_update_inl {V : Type*} [DecidableEq V] (r : V → ℝ) (c₀ : ℝ) (i : V) (s : ℝ) :
    Sum.elim (Function.update r i s) (fun _ : Unit => c₀) =
      Function.update (Sum.elim r (fun _ : Unit => c₀)) (Sum.inl i) s := by
  ext w
  cases w with
  | inl v =>
    by_cases hvi : v = i
    · subst hvi; simp
    · simp [Function.update_of_ne hvi, Function.update_of_ne (show Sum.inl v ≠ Sum.inl i from
        fun h => hvi (Sum.inl.inj h))]
  | inr u => simp

private lemma sumElim_half_mem_Ioo {V : Type*} {r : V → ℝ} (hr : ∀ v, 0 < r v ∧ r v < 1) :
    ∀ w : V ⊕ Unit, 0 < Sum.elim r (fun _ : Unit => (1 / 2 : ℝ)) w ∧
      Sum.elim r (fun _ : Unit => (1 / 2 : ℝ)) w < 1 := by
  intro w
  cases w with
  | inl v => exact hr v
  | inr _ => norm_num

private lemma alignedRefWeight2_supermodular {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) {β : ℝ} (hβ : 0 ≤ β) (c : V → ℝ) (hc : ∀ v, 0 ≤ c v) :
    ∀ x y : V → I01,
      Real.exp (alignedRefLogZ2 E β c (coePi x)) *
        Real.exp (alignedRefLogZ2 E β c (coePi y)) ≤
      Real.exp (alignedRefLogZ2 E β c (coePi (x ⊔ y))) *
        Real.exp (alignedRefLogZ2 E β c (coePi (x ⊓ y))) := by
  let qg := qFun (1 / 2)
  have hqg_pos : 0 < qg := by dsimp [qg, qFun]; exact Real.sqrt_pos.mpr (by norm_num)
  let Kp := ghostCoupling E (fun _ => β) (fun v => c v / qg)
  have hKp_nn : ∀ ep, 0 ≤ Kp ep :=
    ghostCoupling_nonneg E (fun _ => β) (fun v => c v / qg) (fun _ _ => hβ)
      (fun v => div_nonneg (hc v) hqg_pos.le)
  let F₁ : (V → ℝ) → ℝ := fun r => Real.log (isingZ E (fun e => β * edgeValProd r e) 0)
  let G₂ : (V ⊕ Unit → ℝ) → ℝ := fun rp =>
    Real.log (isingZ (ghostEdges E) (fun ep => Kp ep * edgeValProd (fun w => qFun (rp w)) ep) 0)
  let F₂ : (V → ℝ) → ℝ := fun r => G₂ (Sum.elim r (fun _ => 1 / 2)) - Real.log 2
  have hL_eq : alignedRefLogZ2 E β c = fun r => F₁ r + F₂ r := by
    ext r
    unfold alignedRefLogZ2 F₁ F₂ G₂
    have hZ := isingZ_ghost_eq E (fun e => β * edgeValProd (fun v => qFun (r v)) e)
      (fun v => c v * qFun (r v))
    rw [ghost_q_coupling_eq E β c r] at hZ
    have hpos := isingZ_pos E (fun e => β * edgeValProd (fun v => qFun (r v)) e)
      (fun v => c v * qFun (r v))
    have hlog : Real.log (2 * isingZ E (fun e => β * edgeValProd (fun v => qFun (r v)) e)
        (fun v => c v * qFun (r v))) =
        Real.log 2 + Real.log (isingZ E (fun e => β * edgeValProd (fun v => qFun (r v)) e)
          (fun v => c v * qFun (r v))) :=
      Real.log_mul two_ne_zero hpos.ne'
    dsimp [qg, Kp] at hZ ⊢
    rw [hZ, hlog]; ring
  have hq_cont : ∀ v : V, Continuous (fun x : V → I01 => qFun (coePi x v)) := fun v =>
    Real.continuous_sqrt.comp (continuous_const.sub (((continuous_apply v).comp continuous_coePi).pow 2))
  have hcont : Continuous (fun x : V → I01 => alignedRefLogZ2 E β c (coePi x)) := by
    unfold alignedRefLogZ2
    refine (Continuous.log (continuous_isingZ E _ _ (fun e _ => ?_) (fun _ => continuous_const))
      (fun x => (isingZ_pos _ _ _).ne')).add
      (Continuous.log (continuous_isingZ E _ _ (fun e _ => ?_) (fun v => continuous_const.mul (hq_cont v)))
        (fun x => (isingZ_pos _ _ _).ne'))
    · refine Sym2.ind (fun u v => ?_) e
      exact continuous_const.mul (((continuous_apply u).comp continuous_coePi).mul
        ((continuous_apply v).comp continuous_coePi))
    · refine Sym2.ind (fun u v => ?_) e
      exact continuous_const.mul ((hq_cont u).mul (hq_cont v))
  have hF₁_coord : ∀ r : V → ℝ, (∀ v, 0 < r v ∧ r v < 1) → ∀ j : V,
      DifferentiableAt ℝ (fun s => F₁ (Function.update r j s)) (r j) := fun r hr j =>
    (hasDerivAt_isingFactor_coord E (fun _ => β) id (fun _ => 1)
      (fun s _ _ => hasDerivAt_id s) r hr j).differentiableAt
  have hF₂_partial : ∀ (r : V → ℝ) (j : V),
      partialDerivAt F₂ j r = partialDerivAt G₂ (Sum.inl j) (Sum.elim r (fun _ => 1 / 2)) := by
    intro r j
    unfold partialDerivAt F₂
    have hfun : (fun s => G₂ (Sum.elim (Function.update r j s) (fun _ => 1 / 2)) - Real.log 2) =
        fun s => G₂ (Function.update (Sum.elim r (fun _ => 1 / 2)) (Sum.inl j) s) - Real.log 2 := by
      ext s; rw [sumElim_update_inl]
    rw [hfun, deriv_sub_const]
    rfl
  have hF₂_coord : ∀ r : V → ℝ, (∀ v, 0 < r v ∧ r v < 1) → ∀ j : V,
      DifferentiableAt ℝ (fun s => F₂ (Function.update r j s)) (r j) := by
    intro r hr j
    have hfun : (fun s => F₂ (Function.update r j s)) =
        fun s => G₂ (Function.update (Sum.elim r (fun _ => 1 / 2)) (Sum.inl j) s) - Real.log 2 := by
      ext s; dsimp [F₂]; rw [sumElim_update_inl]
    rw [hfun]
    exact (hasDerivAt_isingFactor_coord (ghostEdges E) Kp qFun qDeriv hasDerivAt_qFun
      (Sum.elim r (fun _ => 1 / 2)) (sumElim_half_mem_Ioo hr) (Sum.inl j)).differentiableAt.sub_const _
  refine supermodular_exp_on_i01_pi_of_mixedDeriv_nonneg (alignedRefLogZ2 E β c) hcont
    (fun r hr j => by rw [hL_eq]; exact (hF₁_coord r hr j).add (hF₂_coord r hr j))
    (fun r hr i j hij => ?_) (fun r hr i j hij => ?_)
  · rw [hL_eq]
    have hev : (fun s => partialDerivAt (fun r' => F₁ r' + F₂ r') j (Function.update r i s)) =ᶠ[nhds (r i)]
        fun s => partialDerivAt F₁ j (Function.update r i s) +
          partialDerivAt G₂ (Sum.inl j) (Function.update (Sum.elim r (fun _ => 1 / 2)) (Sum.inl i) s) := by
      refine Filter.eventually_of_mem (Ioo_mem_nhds (hr i).1 (hr i).2) fun s hs => ?_
      have hr' := update_mem_Ioo hr i hs
      have hadd := (((hF₁_coord _ hr' j).hasDerivAt).fun_add ((hF₂_coord _ hr' j).hasDerivAt)).deriv
      dsimp only [partialDerivAt]
      rw [hadd]
      change partialDerivAt F₁ j (Function.update r i s) + partialDerivAt F₂ j (Function.update r i s) = _
      rw [hF₂_partial, sumElim_update_inl]
      rfl
    have hd1 := (hasDerivAt_isingFactor_mixed E (fun _ => β) id (fun _ => 1)
      (fun s _ _ => hasDerivAt_id s) r hr i j hij).differentiableAt
    have hd2 := (hasDerivAt_isingFactor_mixed (ghostEdges E) Kp qFun qDeriv hasDerivAt_qFun
      (Sum.elim r (fun _ => 1 / 2)) (sumElim_half_mem_Ioo hr)
      (Sum.inl i) (Sum.inl j) (fun h => hij (Sum.inl.inj h))).differentiableAt
    exact (hd1.add hd2).congr_of_eventuallyEq hev
  · rw [hL_eq]
    have hev : (fun s => partialDerivAt (fun r' => F₁ r' + F₂ r') j (Function.update r i s)) =ᶠ[nhds (r i)]
        fun s => partialDerivAt F₁ j (Function.update r i s) +
          partialDerivAt G₂ (Sum.inl j) (Function.update (Sum.elim r (fun _ => 1 / 2)) (Sum.inl i) s) := by
      refine Filter.eventually_of_mem (Ioo_mem_nhds (hr i).1 (hr i).2) fun s hs => ?_
      have hr' := update_mem_Ioo hr i hs
      have hadd := (((hF₁_coord _ hr' j).hasDerivAt).fun_add ((hF₂_coord _ hr' j).hasDerivAt)).deriv
      dsimp only [partialDerivAt]
      rw [hadd]
      change partialDerivAt F₁ j (Function.update r i s) + partialDerivAt F₂ j (Function.update r i s) = _
      rw [hF₂_partial, sumElim_update_inl]
      rfl
    have hd1 := hasDerivAt_isingFactor_mixed E (fun _ => β) id (fun _ => 1)
      (fun s _ _ => hasDerivAt_id s) r hr i j hij
    have hd2 := hasDerivAt_isingFactor_mixed (ghostEdges E) Kp qFun qDeriv hasDerivAt_qFun
      (Sum.elim r (fun _ => 1 / 2)) (sumElim_half_mem_Ioo hr)
      (Sum.inl i) (Sum.inl j) (fun h => hij (Sum.inl.inj h))
    have hsum_d := ((hd1.differentiableAt.hasDerivAt).fun_add (hd2.differentiableAt.hasDerivAt)).congr_of_eventuallyEq hev
    change 0 ≤ deriv _ (r i)
    rw [hsum_d.deriv]
    exact add_nonneg
      (mixedPartial_ising_J1_nonneg E (fun _ => β) (fun _ => hβ) r hr i j hij)
      (mixedPartial_ising_J2_nonneg (ghostEdges E) Kp hKp_nn
        (Sum.elim r (fun _ => 1 / 2)) (sumElim_half_mem_Ioo hr)
        (Sum.inl i) (Sum.inl j) (fun h => hij (Sum.inl.inj h)))

private lemma alignedRefWeight3_supermodular {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) {β : ℝ} (hβ : 0 ≤ β) (c : V → ℝ) (hc : ∀ v, 0 ≤ c v) :
    ∀ x y : V → I01,
      Real.exp (alignedRefLogZ3 E β c (coePi x)) *
        Real.exp (alignedRefLogZ3 E β c (coePi y)) ≤
      Real.exp (alignedRefLogZ3 E β c (coePi (x ⊔ y))) *
        Real.exp (alignedRefLogZ3 E β c (coePi (x ⊓ y))) := by
  let qg := qFun (1 / 2)
  have hqg_pos : 0 < qg := by dsimp [qg, qFun]; exact Real.sqrt_pos.mpr (by norm_num)
  let Kp := ghostCoupling E (fun _ => β) (fun v => c v / qg)
  have hKp_nn : ∀ ep, 0 ≤ Kp ep :=
    ghostCoupling_nonneg E (fun _ => β) (fun v => c v / qg) (fun _ _ => hβ)
      (fun v => div_nonneg (hc v) hqg_pos.le)
  let F₁ : (V → ℝ) → ℝ := fun r => Real.log (isingZ E (fun e => β * edgeValProd r e) 0)
  let G₂ : (V ⊕ Unit → ℝ) → ℝ := fun rp =>
    Real.log (planarZ (ghostEdges E) (fun ep => Kp ep * edgeValProd (fun w => qFun (rp w)) ep) 0 0)
  let F₂ : (V → ℝ) → ℝ := fun r => G₂ (Sum.elim r (fun _ => 1 / 2))
  have hL_eq : alignedRefLogZ3 E β c = fun r => F₁ r + F₂ r := by
    ext r
    unfold alignedRefLogZ3 F₁ F₂ G₂
    have hZ := planarZ_ghost_eq E (fun e => β * edgeValProd (fun v => qFun (r v)) e)
      (fun v => c v * qFun (r v))
    rw [ghost_q_coupling_eq E β c r] at hZ
    dsimp [qg, Kp] at hZ ⊢
    rw [hZ]
  have hq_cont : ∀ v : V, Continuous (fun x : V → I01 => qFun (coePi x v)) := fun v =>
    Real.continuous_sqrt.comp (continuous_const.sub (((continuous_apply v).comp continuous_coePi).pow 2))
  have hcont : Continuous (fun x : V → I01 => alignedRefLogZ3 E β c (coePi x)) := by
    unfold alignedRefLogZ3
    refine (Continuous.log (continuous_isingZ E _ _ (fun e _ => ?_) (fun _ => continuous_const))
      (fun x => (isingZ_pos _ _ _).ne')).add
      (Continuous.log (continuous_planarZ E _ _ 0 (fun e _ => ?_) (fun v => continuous_const.mul (hq_cont v)))
        (fun x => (planarZ_full_pos _ _ _ _).ne'))
    · refine Sym2.ind (fun u v => ?_) e
      exact continuous_const.mul (((continuous_apply u).comp continuous_coePi).mul
        ((continuous_apply v).comp continuous_coePi))
    · refine Sym2.ind (fun u v => ?_) e
      exact continuous_const.mul ((hq_cont u).mul (hq_cont v))
  have hF₁_coord : ∀ r : V → ℝ, (∀ v, 0 < r v ∧ r v < 1) → ∀ j : V,
      DifferentiableAt ℝ (fun s => F₁ (Function.update r j s)) (r j) := fun r hr j =>
    (hasDerivAt_isingFactor_coord E (fun _ => β) id (fun _ => 1)
      (fun s _ _ => hasDerivAt_id s) r hr j).differentiableAt
  have hF₂_partial : ∀ (r : V → ℝ) (j : V),
      partialDerivAt F₂ j r = partialDerivAt G₂ (Sum.inl j) (Sum.elim r (fun _ => 1 / 2)) := by
    intro r j
    unfold partialDerivAt F₂
    have hfun : (fun s => G₂ (Sum.elim (Function.update r j s) (fun _ => 1 / 2))) =
        fun s => G₂ (Function.update (Sum.elim r (fun _ => 1 / 2)) (Sum.inl j) s) := by
      ext s; rw [sumElim_update_inl]
    rw [hfun]
    rfl
  have hF₂_coord : ∀ r : V → ℝ, (∀ v, 0 < r v ∧ r v < 1) → ∀ j : V,
      DifferentiableAt ℝ (fun s => F₂ (Function.update r j s)) (r j) := by
    intro r hr j
    have hfun : (fun s => F₂ (Function.update r j s)) =
        fun s => G₂ (Function.update (Sum.elim r (fun _ => 1 / 2)) (Sum.inl j) s) := by
      ext s; dsimp [F₂]; rw [sumElim_update_inl]
    rw [hfun]
    exact (hasDerivAt_planarFactor_J2_coord (ghostEdges E) Kp
      (Sum.elim r (fun _ => 1 / 2)) (sumElim_half_mem_Ioo hr) (Sum.inl j)).differentiableAt
  refine supermodular_exp_on_i01_pi_of_mixedDeriv_nonneg (alignedRefLogZ3 E β c) hcont
    (fun r hr j => by rw [hL_eq]; exact (hF₁_coord r hr j).add (hF₂_coord r hr j))
    (fun r hr i j hij => ?_) (fun r hr i j hij => ?_)
  · rw [hL_eq]
    have hev : (fun s => partialDerivAt (fun r' => F₁ r' + F₂ r') j (Function.update r i s)) =ᶠ[nhds (r i)]
        fun s => partialDerivAt F₁ j (Function.update r i s) +
          partialDerivAt G₂ (Sum.inl j) (Function.update (Sum.elim r (fun _ => 1 / 2)) (Sum.inl i) s) := by
      refine Filter.eventually_of_mem (Ioo_mem_nhds (hr i).1 (hr i).2) fun s hs => ?_
      have hr' := update_mem_Ioo hr i hs
      have hadd := (((hF₁_coord _ hr' j).hasDerivAt).fun_add ((hF₂_coord _ hr' j).hasDerivAt)).deriv
      dsimp only [partialDerivAt]
      rw [hadd]
      change partialDerivAt F₁ j (Function.update r i s) + partialDerivAt F₂ j (Function.update r i s) = _
      rw [hF₂_partial, sumElim_update_inl]
      rfl
    have hd1 := (hasDerivAt_isingFactor_mixed E (fun _ => β) id (fun _ => 1)
      (fun s _ _ => hasDerivAt_id s) r hr i j hij).differentiableAt
    have hd2 := (hasDerivAt_planarFactor_J2_mixed (ghostEdges E) Kp
      (Sum.elim r (fun _ => 1 / 2)) (sumElim_half_mem_Ioo hr)
      (Sum.inl i) (Sum.inl j) (fun h => hij (Sum.inl.inj h))).differentiableAt
    exact (hd1.add hd2).congr_of_eventuallyEq hev
  · rw [hL_eq]
    have hev : (fun s => partialDerivAt (fun r' => F₁ r' + F₂ r') j (Function.update r i s)) =ᶠ[nhds (r i)]
        fun s => partialDerivAt F₁ j (Function.update r i s) +
          partialDerivAt G₂ (Sum.inl j) (Function.update (Sum.elim r (fun _ => 1 / 2)) (Sum.inl i) s) := by
      refine Filter.eventually_of_mem (Ioo_mem_nhds (hr i).1 (hr i).2) fun s hs => ?_
      have hr' := update_mem_Ioo hr i hs
      have hadd := (((hF₁_coord _ hr' j).hasDerivAt).fun_add ((hF₂_coord _ hr' j).hasDerivAt)).deriv
      dsimp only [partialDerivAt]
      rw [hadd]
      change partialDerivAt F₁ j (Function.update r i s) + partialDerivAt F₂ j (Function.update r i s) = _
      rw [hF₂_partial, sumElim_update_inl]
      rfl
    have hd1 := hasDerivAt_isingFactor_mixed E (fun _ => β) id (fun _ => 1)
      (fun s _ _ => hasDerivAt_id s) r hr i j hij
    have hd2 := hasDerivAt_planarFactor_J2_mixed (ghostEdges E) Kp
      (Sum.elim r (fun _ => 1 / 2)) (sumElim_half_mem_Ioo hr)
      (Sum.inl i) (Sum.inl j) (fun h => hij (Sum.inl.inj h))
    have hsum_d := ((hd1.differentiableAt.hasDerivAt).fun_add (hd2.differentiableAt.hasDerivAt)).congr_of_eventuallyEq hev
    change 0 ≤ deriv _ (r i)
    rw [hsum_d.deriv]
    exact add_nonneg
      (mixedPartial_ising_J1_nonneg E (fun _ => β) (fun _ => hβ) r hr i j hij)
      (mixedPartial_planar_J2_nonneg (ghostEdges E) Kp hKp_nn
        (Sum.elim r (fun _ => 1 / 2)) (sumElim_half_mem_Ioo hr)
        (Sum.inl i) (Sum.inl j) (fun h => hij (Sum.inl.inj h)))

/-! ### Field-Tilted Coordinate Derivatives and One-Site `q` Transverse Comparisons -/

private lemma hasDerivAt_log_isingZ_r_field {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (β : ℝ) (c : V → ℝ) (r : V → ℝ) (i : V) :
    HasDerivAt
      (fun s : ℝ =>
        Real.log (isingZ E (fun e => β * edgeValProd (Function.update r i s) e)
          (fun v => c v * Function.update r i s v)))
      ((∑ e ∈ E,
        isingExpect E (fun e' => β * edgeValProd r e') (fun v => c v * r v)
          (fun σ => edgeSpin σ e) *
        (β * edgeProdD1 id (fun _ => (1 : ℝ)) i r e)) +
       isingExpect E (fun e' => β * edgeValProd r e') (fun v => c v * r v)
         (fun σ => isingSpin (σ i)) * c i) (r i) := by
  have h1 := hasDerivAt_log_isingZ_full E
    (fun s e => β * edgeValProd (Function.update r i s) e)
    (fun e => β * edgeProdD1 id (fun _ => (1 : ℝ)) i r e)
    (fun s v => c v * Function.update r i s v)
    (fun v => if v = i then c i else 0) (r i)
    (fun e _ => by
      have hd := hasDerivAt_edgeValProd id (fun _ => (1 : ℝ)) i r (r i) (hasDerivAt_id (r i)) e
      dsimp only [id_eq] at hd
      rw [Function.update_eq_self] at hd
      exact hd.const_mul β)
    (fun v => by
      have hd := (hasDerivAt_update_comp id (1 : ℝ) i v r (r i) (hasDerivAt_id (r i))).const_mul (c v)
      dsimp only [id_eq] at hd
      convert hd using 1
      by_cases hvi : v = i
      · subst hvi; simp
      · simp [hvi])
  simp only [Function.update_eq_self] at h1
  convert h1 using 1
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro v _ hvi; simp [hvi]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma hasDerivAt_log_isingZ_q_field {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (β : ℝ) (c : V → ℝ) (r : V → ℝ)
    (hr : ∀ v : V, 0 < r v ∧ r v < 1) (i : V) :
    HasDerivAt
      (fun s : ℝ =>
        Real.log (isingZ E
          (fun e => β * edgeValProd (fun v => qFun (Function.update r i s v)) e)
          (fun v => c v * qFun (Function.update r i s v))))
      ((∑ e ∈ E,
        isingExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
          (fun v => c v * qFun (r v)) (fun σ => edgeSpin σ e) *
        (β * edgeProdD1 qFun qDeriv i r e)) +
       isingExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
         (fun v => c v * qFun (r v)) (fun σ => isingSpin (σ i)) *
         (c i * qDeriv (r i))) (r i) := by
  have hq_i := hasDerivAt_qFun (r i) (hr i).1 (hr i).2
  have h1 := hasDerivAt_log_isingZ_full E
    (fun s e => β * edgeValProd (fun v => qFun (Function.update r i s v)) e)
    (fun e => β * edgeProdD1 qFun qDeriv i r e)
    (fun s v => c v * qFun (Function.update r i s v))
    (fun v => if v = i then c i * qDeriv (r i) else 0) (r i)
    (fun e _ => by
      have hd := hasDerivAt_edgeValProd qFun qDeriv i r (r i) hq_i e
      rw [Function.update_eq_self] at hd
      exact hd.const_mul β)
    (fun v => by
      have hd := (hasDerivAt_update_comp qFun (qDeriv (r i)) i v r (r i) hq_i).const_mul (c v)
      convert hd using 1
      by_cases hvi : v = i
      · subst hvi; simp
      · simp [hvi])
  simp only [Function.update_eq_self] at h1
  convert h1 using 1
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro v _ hvi; simp [hvi]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma hasDerivAt_log_planarZ_q_field {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (β : ℝ) (c α : V → ℝ) (r : V → ℝ)
    (hr : ∀ v : V, 0 < r v ∧ r v < 1) (i : V) :
    HasDerivAt
      (fun s : ℝ =>
        Real.log (planarZ E
          (fun e => β * edgeValProd (fun v => qFun (Function.update r i s v)) e)
          (fun v => c v * qFun (Function.update r i s v)) α))
      ((∑ e ∈ E,
        planarExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
          (fun v => c v * qFun (r v)) α (fun θ => edgeCos θ e) *
        (β * edgeProdD1 qFun qDeriv i r e)) +
       planarExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
         (fun v => c v * qFun (r v)) α (fun θ => Real.cos (θ i - α i)) *
         (c i * qDeriv (r i))) (r i) := by
  let a := r i / 2
  let b := (r i + 1) / 2
  have ha0 : 0 < a := by dsimp [a]; linarith [(hr i).1]
  have har : a < r i := by dsimp [a]; linarith [(hr i).1]
  have hrb : r i < b := by dsimp [b]; linarith [(hr i).2]
  have hb1 : b < 1 := by dsimp [b]; linarith [(hr i).2]
  let Mq : ℝ := 1 / Real.sqrt (1 - b ^ 2)
  have hMq : 0 ≤ Mq := div_nonneg zero_le_one (Real.sqrt_nonneg _)
  have h1 := hasDerivAt_log_planarZ_full E
    (fun s e => β * edgeValProd (fun v => qFun (Function.update r i s v)) e)
    (fun s e => β * edgeProdD1 qFun qDeriv i (Function.update r i s) e)
    (fun s v => c v * qFun (Function.update r i s v))
    (fun s v => if v = i then c i * qDeriv s else 0)
    α a b (r i) har hrb
    (fun _ => |β|) (fun _ => |β| * (2 * (1 * Mq)))
    (fun v => |c v|) (fun v => |c v| * Mq)
    (fun s hs e _ => by
      have hs0 : 0 < s := lt_of_lt_of_le ha0 hs.1
      have hs1 : s < 1 := lt_of_le_of_lt hs.2 hb1
      exact (hasDerivAt_edgeValProd qFun qDeriv i r s (hasDerivAt_qFun s hs0 hs1) e).const_mul β)
    (fun s hs v => by
      have hs0 : 0 < s := lt_of_lt_of_le ha0 hs.1
      have hs1 : s < 1 := lt_of_le_of_lt hs.2 hb1
      have hd := (hasDerivAt_update_comp qFun (qDeriv s) i v r s
        (hasDerivAt_qFun s hs0 hs1)).const_mul (c v)
      convert hd using 1
      by_cases hvi : v = i
      · subst hvi; simp
      · simp [hvi])
    (fun s hs e _ => by
      have hr' := update_mem_Ioo hr i ⟨lt_of_lt_of_le ha0 hs.1, lt_of_le_of_lt hs.2 hb1⟩
      rw [abs_mul]
      calc |β| * |edgeValProd (fun v => qFun (Function.update r i s v)) e|
          ≤ |β| * (1 * 1) := mul_le_mul_of_nonneg_left
              (edgeValProd_abs_le _ 1 zero_le_one (fun v => qFun_abs_le_one _ (hr' v).1 (hr' v).2) e)
              (abs_nonneg _)
        _ = |β| := by ring)
    (fun s hs e _ => by
      have hr' := update_mem_Ioo hr i ⟨lt_of_lt_of_le ha0 hs.1, lt_of_le_of_lt hs.2 hb1⟩
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine edgeProdD1_abs_le qFun qDeriv i (Function.update r i s) 1 Mq zero_le_one hMq
        (fun v => qFun_abs_le_one _ (hr' v).1 (hr' v).2) ?_ e
      simpa only [Function.update_self] using qDeriv_abs_le_on_Icc ha0 hb1 hs)
    (fun s hs v => by
      have hr' := update_mem_Ioo hr i ⟨lt_of_lt_of_le ha0 hs.1, lt_of_le_of_lt hs.2 hb1⟩
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (qFun_abs_le_one _ (hr' v).1 (hr' v).2))
    (fun s hs v => by
      by_cases hvi : v = i
      · subst hvi; simp only [↓reduceIte, abs_mul]
        exact mul_le_mul_of_nonneg_left (qDeriv_abs_le_on_Icc ha0 hb1 hs) (abs_nonneg _)
      · simp only [hvi, ↓reduceIte, abs_zero]
        exact mul_nonneg (abs_nonneg _) hMq)
  simp only [Function.update_eq_self] at h1
  convert h1 using 1
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro v _ hvi; simp [hvi]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma transverse_deriv_ising_ge_ref {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) {β : ℝ} (hβ : 0 ≤ β) (b₁ c_ref : V → ℝ)
    (hb₁ : ∀ v, |b₁ v| ≤ c_ref v) (r : V → ℝ) (hr : ∀ v, 0 < r v ∧ r v < 1) (i : V) :
    ((∑ e ∈ E, isingExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
        (fun v => c_ref v * qFun (r v)) (fun σ => edgeSpin σ e) *
        (β * edgeProdD1 qFun qDeriv i r e)) +
      isingExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
        (fun v => c_ref v * qFun (r v)) (fun σ => isingSpin (σ i)) * (c_ref i * qDeriv (r i))) ≤
    ((∑ e ∈ E, isingExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
        (fun v => b₁ v * qFun (r v)) (fun σ => edgeSpin σ e) *
        (β * edgeProdD1 qFun qDeriv i r e)) +
      isingExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
        (fun v => b₁ v * qFun (r v)) (fun σ => isingSpin (σ i)) * (b₁ i * qDeriv (r i))) := by
  rw [← sub_nonneg, add_sub_add_comm, ← Finset.sum_sub_distrib]
  have hJ2_nn : ∀ e ∈ E, 0 ≤ β * edgeValProd (fun v => qFun (r v)) e := fun e _ =>
    mul_nonneg hβ (edgeValProd_nonneg _ (fun _ => qFun_nonneg _) e)
  have hh2_le : ∀ v : V, |b₁ v * qFun (r v)| ≤ c_ref v * qFun (r v) := fun v => by
    rw [abs_mul, abs_of_nonneg (qFun_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hb₁ v) (qFun_nonneg _)
  have hh2_ref_nn : ∀ v : V, 0 ≤ c_ref v * qFun (r v) := fun v =>
    (abs_nonneg _).trans (hh2_le v)
  refine add_nonneg (Finset.sum_nonneg fun e _ => ?_) ?_
  · rw [← sub_mul]
    have hexp_le : isingExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
        (fun v => b₁ v * qFun (r v)) (fun σ => edgeSpin σ e) ≤
        isingExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
        (fun v => c_ref v * qFun (r v)) (fun σ => edgeSpin σ e) :=
      (le_abs_self _).trans (isingExpect_edgeSpin_abs_le E _ _ _ hJ2_nn hh2_le e)
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hexp_le)
      (mul_nonpos_of_nonneg_of_nonpos hβ
        (edgeProdD1_nonpos qFun qDeriv i r (fun _ => qFun_nonneg _) (qDeriv_nonpos _ (hr i).1) e))
  · have hfactor :
        isingExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
          (fun v => b₁ v * qFun (r v)) (fun σ => isingSpin (σ i)) * (b₁ i * qDeriv (r i)) -
        isingExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
          (fun v => c_ref v * qFun (r v)) (fun σ => isingSpin (σ i)) * (c_ref i * qDeriv (r i)) =
        (isingExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
          (fun v => b₁ v * qFun (r v)) (fun σ => isingSpin (σ i)) * b₁ i -
         isingExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
          (fun v => c_ref v * qFun (r v)) (fun σ => isingSpin (σ i)) * c_ref i) * qDeriv (r i) := by
      ring
    rw [hfactor]
    have hsite_abs := isingExpect_site_abs_le E _ _ _ hJ2_nn hh2_le i
    have hprod_le :
        isingExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
          (fun v => b₁ v * qFun (r v)) (fun σ => isingSpin (σ i)) * b₁ i ≤
        isingExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
          (fun v => c_ref v * qFun (r v)) (fun σ => isingSpin (σ i)) * c_ref i := by
      calc _ ≤ |isingExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
                (fun v => b₁ v * qFun (r v)) (fun σ => isingSpin (σ i)) * b₁ i| := le_abs_self _
        _ = |isingExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
                (fun v => b₁ v * qFun (r v)) (fun σ => isingSpin (σ i))| * |b₁ i| := abs_mul _ _
        _ ≤ isingExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
                (fun v => c_ref v * qFun (r v)) (fun σ => isingSpin (σ i)) * c_ref i :=
              mul_le_mul hsite_abs (hb₁ i) (abs_nonneg _)
                (ising_site_mean_nonneg E _ _ hJ2_nn hh2_ref_nn i)
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hprod_le) (qDeriv_nonpos _ (hr i).1)

private lemma transverse_deriv_planar_ge_ref {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) {β : ℝ} (hβ : 0 ≤ β) (b_perp c_ref α : V → ℝ)
    (hb_perp_nn : ∀ v, 0 ≤ b_perp v) (hb_perp_le : ∀ v, b_perp v ≤ c_ref v)
    (r : V → ℝ) (hr : ∀ v, 0 < r v ∧ r v < 1) (i : V) :
    ((∑ e ∈ E, planarExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
        (fun v => c_ref v * qFun (r v)) 0 (fun θ => edgeCos θ e) *
        (β * edgeProdD1 qFun qDeriv i r e)) +
      planarExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
        (fun v => c_ref v * qFun (r v)) 0 (fun θ => Real.cos (θ i - (0 : V → ℝ) i)) *
        (c_ref i * qDeriv (r i))) ≤
    ((∑ e ∈ E, planarExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
        (fun v => b_perp v * qFun (r v)) α (fun θ => edgeCos θ e) *
        (β * edgeProdD1 qFun qDeriv i r e)) +
      planarExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
        (fun v => b_perp v * qFun (r v)) α (fun θ => Real.cos (θ i - α i)) *
        (b_perp i * qDeriv (r i))) := by
  rw [← sub_nonneg, add_sub_add_comm, ← Finset.sum_sub_distrib]
  have hJ2_nn : ∀ e ∈ E, 0 ≤ β * edgeValProd (fun v => qFun (r v)) e := fun e _ =>
    mul_nonneg hβ (edgeValProd_nonneg _ (fun _ => qFun_nonneg _) e)
  have hh2_b_nn : ∀ v : V, 0 ≤ b_perp v * qFun (r v) := fun v =>
    mul_nonneg (hb_perp_nn v) (qFun_nonneg _)
  have hh2_le : ∀ v : V, b_perp v * qFun (r v) ≤ c_ref v * qFun (r v) := fun v =>
    mul_le_mul_of_nonneg_right (hb_perp_le v) (qFun_nonneg _)
  have hh2_ref_nn : ∀ v : V, 0 ≤ c_ref v * qFun (r v) := fun v =>
    (hh2_b_nn v).trans (hh2_le v)
  refine add_nonneg (Finset.sum_nonneg fun e _ => ?_) ?_
  · rw [← sub_mul]
    have hexp_le : planarExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
        (fun v => b_perp v * qFun (r v)) α (fun θ => edgeCos θ e) ≤
        planarExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
        (fun v => c_ref v * qFun (r v)) 0 (fun θ => edgeCos θ e) :=
      (le_abs_self _).trans (planarExpect_edgeCos_abs_le E _ _ _ α hJ2_nn hh2_b_nn hh2_le e)
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hexp_le)
      (mul_nonpos_of_nonneg_of_nonpos hβ
        (edgeProdD1_nonpos qFun qDeriv i r (fun _ => qFun_nonneg _) (qDeriv_nonpos _ (hr i).1) e))
  · simp only [Pi.zero_apply, sub_zero]
    have hfactor :
        planarExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
          (fun v => b_perp v * qFun (r v)) α (fun θ => Real.cos (θ i - α i)) *
          (b_perp i * qDeriv (r i)) -
        planarExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
          (fun v => c_ref v * qFun (r v)) 0 (fun θ => Real.cos (θ i)) *
          (c_ref i * qDeriv (r i)) =
        (planarExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
          (fun v => b_perp v * qFun (r v)) α (fun θ => Real.cos (θ i - α i)) * b_perp i -
         planarExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
          (fun v => c_ref v * qFun (r v)) 0 (fun θ => Real.cos (θ i)) * c_ref i) * qDeriv (r i) := by
      ring
    rw [hfactor]
    have hsite_abs := planarExpect_siteCos_abs_le E _ _ _ α hJ2_nn hh2_b_nn hh2_le i
    have hprod_le :
        planarExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
          (fun v => b_perp v * qFun (r v)) α (fun θ => Real.cos (θ i - α i)) * b_perp i ≤
        planarExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
          (fun v => c_ref v * qFun (r v)) 0 (fun θ => Real.cos (θ i)) * c_ref i := by
      calc _ ≤ |planarExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
                (fun v => b_perp v * qFun (r v)) α (fun θ => Real.cos (θ i - α i)) * b_perp i| := le_abs_self _
        _ = |planarExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
                (fun v => b_perp v * qFun (r v)) α (fun θ => Real.cos (θ i - α i))| * |b_perp i| := abs_mul _ _
        _ ≤ planarExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
                (fun v => c_ref v * qFun (r v)) 0 (fun θ => Real.cos (θ i)) * c_ref i := by
              rw [abs_of_nonneg (hb_perp_nn i)]
              exact mul_le_mul hsite_abs (hb_perp_le i) (hb_perp_nn i)
                (planar_siteCos_mean_nonneg E _ _ hJ2_nn hh2_ref_nn i)
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hprod_le) (qDeriv_nonpos _ (hr i).1)

end ContinuousFKGAndGhostSupermodularity

end FKProof
end XYHeisenberg
