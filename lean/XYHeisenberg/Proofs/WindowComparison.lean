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
public import XYHeisenberg.Proofs.Escape
import all XYHeisenberg.Proofs.WindowPin
import all XYHeisenberg.Proofs.WindowOrder
import all XYHeisenberg.Proofs.WindowModels

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Classical Finset BigOperators
open scoped ENNReal BoundedContinuousFunction

namespace XYHeisenberg

namespace FKProof
/-! ### Derivative Comparison and Aligned `TransverseBound` for `n = 2` and `n = 3` -/

set_option maxHeartbeats 800000 in
private lemma pinnedDensity_two_ratio_mono {d : ℕ} (D : Finset (Site d))
    (β : ℝ) (hβ : 0 < β) {η : Measure (Config d 2)} (hG : IsZeroFieldGibbsState β η)
    (hcoex : Window.Approximable β η (e0Spin 2)) :
    Monotone (fun r : D → I01 =>
      pinnedDensity (pinnedModel2 d D) β η (coePi r) /
        Real.exp (alignedRefLogZ2 (internalEdgesSub D) β (fun x => β * extDeg D x) (coePi r))) := by
  have : IsProbabilityMeasure η := hG.1
  let M := pinnedModel2 d D
  let c_ref : D → ℝ := fun x => β * extDeg D x
  let E := internalEdgesSub D
  let BD := |β| * ((touchingEdges D).card : ℝ)
  let L : (D → ℝ) → ℝ := fun r =>
    Real.log (pinnedDensity M β η r) - alignedRefLogZ2 E β c_ref r
  have hWQ_cont : Continuous (fun r : D → I01 => pinnedDensity M β η (coePi r)) :=
    continuous_pinnedDensity_coePi M
      (fun a => continuous_pi fun x => continuous_mkSpin2.comp
        ((continuous_idClamp.subtype_mk _ |>.comp ((continuous_apply x).comp continuous_coePi)).prodMk
          (continuous_const : Continuous (fun _ : D → I01 => (a.1 x, a.2 x)))))
      β η
  have hWP_log_cont : Continuous (fun r : D → I01 => alignedRefLogZ2 E β c_ref (coePi r)) := by
    have hq_cont : ∀ v : D, Continuous (fun x : D → I01 => qFun (coePi x v)) := fun v =>
      Real.continuous_sqrt.comp (continuous_const.sub (((continuous_apply v).comp continuous_coePi).pow 2))
    unfold alignedRefLogZ2
    refine (Continuous.log (continuous_isingZ E _ _ (fun e _ => ?_) (fun _ => continuous_const))
      (fun _ => (isingZ_pos _ _ _).ne')).add
      (Continuous.log (continuous_isingZ E _ _ (fun e _ => ?_) (fun v => continuous_const.mul (hq_cont v)))
        (fun _ => (isingZ_pos _ _ _).ne'))
    · refine Sym2.ind (fun u v => ?_) e
      exact continuous_const.mul (((continuous_apply u).comp continuous_coePi).mul
        ((continuous_apply v).comp continuous_coePi))
    · refine Sym2.ind (fun u v => ?_) e
      exact continuous_const.mul ((hq_cont u).mul (hq_cont v))
  have hL_cont : Continuous (fun r : D → I01 => L (coePi r)) :=
    (Continuous.log hWQ_cont fun r => (pinnedDensity_pos M β η (coePi r)).ne').sub hWP_log_cont
  have hL_mono : Monotone (fun r : D → I01 => L (coePi r)) := by
    refine monotone_on_i01_pi_of_deriv_nonneg L hL_cont fun r hr i => ?_
    let a₀ := r i / 2
    let b₀ := (r i + 1) / 2
    have ha0 : 0 < a₀ := by dsimp [a₀]; linarith [(hr i).1]
    have har : a₀ < r i := by dsimp [a₀]; linarith [(hr i).1]
    have hrb : r i < b₀ := by dsimp [b₀]; linarith [(hr i).2]
    have hb1 : b₀ < 1 := by dsimp [b₀]; linarith [(hr i).2]
    let Mq : ℝ := 1 / Real.sqrt (1 - b₀ ^ 2)
    have hMq : 0 ≤ Mq := div_nonneg zero_le_one (Real.sqrt_nonneg _)
    let Elong' : ℝ → Config d 2 × M.Aux → ℝ := fun s p =>
      (∑ e ∈ E, (β * edgeProdD1 id (fun _ => (1 : ℝ)) i (Function.update r i s) e) * edgeSpin p.2.1 e) +
        bdryFieldVec β D p.1 i 0 * isingSpin (p.2.1 i)
    let Etrans' : ℝ → Config d 2 × M.Aux → ℝ := fun s p =>
      (∑ e ∈ E, (β * edgeProdD1 qFun qDeriv i (Function.update r i s) e) * edgeSpin p.2.2 e) +
        (bdryFieldVec β D p.1 i 1 * qDeriv s) * isingSpin (p.2.2 i)
    let K : ℝ → Config d 2 × M.Aux → ℝ := fun s p =>
      pinnedKernelWeight M β (Function.update r i s) p
    let K' : ℝ → Config d 2 × M.Aux → ℝ := fun s p =>
      K s p * (Elong' s p + Etrans' s p)
    have hesp_m : ∀ e : Sym2 D, Measurable (fun σ : D → Bool => edgeSpin σ e) :=
      fun _ => continuous_of_discreteTopology.measurable
    have his_m : ∀ j : D, Measurable (fun σ : D → Bool => isingSpin (σ j)) :=
      fun _ => continuous_of_discreteTopology.measurable
    have hmp21 : Measurable (fun p : Config d 2 × M.Aux => p.2.1) :=
      measurable_fst.comp measurable_snd
    have hmp22 : Measurable (fun p : Config d 2 × M.Aux => p.2.2) :=
      measurable_snd.comp measurable_snd
    have hElong'_m : ∀ s : ℝ, Measurable (Elong' s) := fun s =>
      (Finset.measurable_sum _ fun e _ =>
        ((hesp_m e).comp hmp21).const_mul
          (β * edgeProdD1 id (fun _ => (1 : ℝ)) i (Function.update r i s) e)).add
      (((bdryFieldVec_meas β D i 0).comp measurable_fst).mul ((his_m i).comp hmp21))
    have hEtrans'_m : ∀ s : ℝ, Measurable (Etrans' s) := fun s =>
      (Finset.measurable_sum _ fun e _ =>
        ((hesp_m e).comp hmp22).const_mul
          (β * edgeProdD1 qFun qDeriv i (Function.update r i s) e)).add
      ((((bdryFieldVec_meas β D i 1).comp measurable_fst).mul_const (qDeriv s)).mul
        ((his_m i).comp hmp22))
    let B₁ : ℝ := (E.card : ℝ) * (|β| * 2) + |β| * extDeg D i
    let B₂ : ℝ := (E.card : ℝ) * (|β| * (2 * (1 * Mq))) + (|β| * extDeg D i) * Mq
    have hElong'_bd : ∀ s ∈ Set.Icc a₀ b₀, ∀ p, |Elong' s p| ≤ B₁ := by
      intro s hs p
      have hr' := update_mem_Ioo hr i ⟨lt_of_lt_of_le ha0 hs.1, lt_of_le_of_lt hs.2 hb1⟩
      dsimp [Elong', B₁]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · calc |∑ e ∈ E, (β * edgeProdD1 id (fun _ => (1 : ℝ)) i (Function.update r i s) e) * edgeSpin p.2.1 e|
            ≤ ∑ e ∈ E, |(β * edgeProdD1 id (fun _ => (1 : ℝ)) i (Function.update r i s) e) * edgeSpin p.2.1 e| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _e ∈ E, (|β| * 2) := Finset.sum_le_sum fun e _ => by
              rw [abs_mul, abs_mul]
              have hesp : |edgeSpin p.2.1 e| ≤ 1 := Sym2.ind (fun u v => by
                dsimp [edgeSpin]; cases p.2.1 u <;> cases p.2.1 v <;> norm_num [isingSpin]) e
              have hed : |edgeProdD1 id (fun _ => (1 : ℝ)) i (Function.update r i s) e| ≤ 2 * (1 * 1) :=
                edgeProdD1_abs_le id (fun _ => (1 : ℝ)) i (Function.update r i s) 1 1 zero_le_one zero_le_one
                  (fun v => by dsimp; rw [abs_of_pos (hr' v).1]; exact (hr' v).2.le) (by norm_num) e
              calc |β| * |edgeProdD1 id (fun _ => (1 : ℝ)) i (Function.update r i s) e| * |edgeSpin p.2.1 e|
                  ≤ |β| * 2 * 1 := mul_le_mul
                    (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)) hesp (abs_nonneg _) (by positivity)
                _ = |β| * 2 := mul_one _
          _ = (E.card : ℝ) * (|β| * 2) := by simp
      · rw [abs_mul]
        have his : |isingSpin (p.2.1 i)| ≤ 1 := by cases p.2.1 i <;> norm_num [isingSpin]
        calc |bdryFieldVec β D p.1 i 0| * |isingSpin (p.2.1 i)|
            ≤ (|β| * extDeg D i) * 1 := mul_le_mul (abs_bdryFieldVec_apply_le β D p.1 i 0) his
              (abs_nonneg _) (mul_nonneg (abs_nonneg _) (extDeg_nonneg D i))
          _ = |β| * extDeg D i := mul_one _
    have hEtrans'_bd : ∀ s ∈ Set.Icc a₀ b₀, ∀ p, |Etrans' s p| ≤ B₂ := by
      intro s hs p
      have hr' := update_mem_Ioo hr i ⟨lt_of_lt_of_le ha0 hs.1, lt_of_le_of_lt hs.2 hb1⟩
      dsimp [Etrans', B₂]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · calc |∑ e ∈ E, (β * edgeProdD1 qFun qDeriv i (Function.update r i s) e) * edgeSpin p.2.2 e|
            ≤ ∑ e ∈ E, |(β * edgeProdD1 qFun qDeriv i (Function.update r i s) e) * edgeSpin p.2.2 e| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _e ∈ E, (|β| * (2 * (1 * Mq))) := Finset.sum_le_sum fun e _ => by
              rw [abs_mul, abs_mul]
              have hesp : |edgeSpin p.2.2 e| ≤ 1 := Sym2.ind (fun u v => by
                dsimp [edgeSpin]; cases p.2.2 u <;> cases p.2.2 v <;> norm_num [isingSpin]) e
              have hed : |edgeProdD1 qFun qDeriv i (Function.update r i s) e| ≤ 2 * (1 * Mq) :=
                edgeProdD1_abs_le qFun qDeriv i (Function.update r i s) 1 Mq zero_le_one hMq
                  (fun v => qFun_abs_le_one _ (hr' v).1 (hr' v).2)
                  (by simpa only [Function.update_self] using qDeriv_abs_le_on_Icc ha0 hb1 hs) e
              calc |β| * |edgeProdD1 qFun qDeriv i (Function.update r i s) e| * |edgeSpin p.2.2 e|
                  ≤ |β| * (2 * (1 * Mq)) * 1 := mul_le_mul
                    (mul_le_mul_of_nonneg_left hed (abs_nonneg _)) hesp (abs_nonneg _) (by positivity)
                _ = |β| * (2 * (1 * Mq)) := mul_one _
          _ = (E.card : ℝ) * (|β| * (2 * (1 * Mq))) := by simp
      · rw [abs_mul, abs_mul]
        have his : |isingSpin (p.2.2 i)| ≤ 1 := by cases p.2.2 i <;> norm_num [isingSpin]
        have hqd := qDeriv_abs_le_on_Icc ha0 hb1 hs
        calc |bdryFieldVec β D p.1 i 1| * |qDeriv s| * |isingSpin (p.2.2 i)|
            ≤ ((|β| * extDeg D i) * Mq) * 1 := mul_le_mul
              (mul_le_mul (abs_bdryFieldVec_apply_le β D p.1 i 1) hqd (abs_nonneg _)
                (mul_nonneg (abs_nonneg _) (extDeg_nonneg D i)))
              his (abs_nonneg _)
              (mul_nonneg (mul_nonneg (abs_nonneg _) (extDeg_nonneg D i)) hMq)
          _ = (|β| * extDeg D i) * Mq := mul_one _
    have hK_int : Integrable (K (r i)) (η.prod M.auxMeas) :=
      Integrable.of_bound (measurable_pinnedKernelWeight M β _).aestronglyMeasurable
        (Real.exp (2 * BD))
        (Eventually.of_forall fun p => by
          have hb := pinnedKernelWeight_bounds M β (Function.update r i (r i)) p
          rw [Real.norm_eq_abs, abs_of_nonneg ((Real.exp_pos _).le.trans hb.1)]
          exact hb.2)
    have h_diff : ∀ᵐ p ∂(η.prod M.auxMeas), ∀ s ∈ Set.Icc a₀ b₀,
        HasDerivAt (fun y => K y p) (K' s p) s := by
      refine Eventually.of_forall fun p s hs => ?_
      have hs0 : 0 < s := lt_of_lt_of_le ha0 hs.1
      have hs1 : s < 1 := lt_of_le_of_lt hs.2 hb1
      let B := bdryFieldVec β D p.1
      let g_open : ℝ → ℝ := fun y =>
        (partZ β D p.1)⁻¹ * Real.exp
          (isingEnergy E (fun e => β * edgeValProd (Function.update r i y) e)
              (fun x => B x 0 * Function.update r i y x) p.2.1 +
            isingEnergy E (fun e => β * edgeValProd (fun v => qFun (Function.update r i y v)) e)
              (fun x => B x 1 * qFun (Function.update r i y x)) p.2.2)
      have hev : (fun y => K y p) =ᶠ[𝓝 s] g_open := by
        refine Filter.eventually_of_mem (Ioo_mem_nhds hs0 hs1) fun y hy => ?_
        have hry := update_mem_Ioo hr i hy
        dsimp [K, g_open, pinnedKernelWeight, pinnedPhi]
        congr 2
        rw [edgeEnergy_glue_split]
        let rI : D → I01 := fun x => clampI01 (Function.update r i y x)
        have hrI : coePi rI = Function.update r i y := by
          ext x; exact clampI01_val_of_mem (hry x).1.le (hry x).2.le
        have hmk : M.mkSpin (Function.update r i y) p.2 =
            fun x => mkSpin2 (rI x) (p.2.1 x) (p.2.2 x) := rfl
        rw [hmk, interiorEnergyVec_mkSpin2_eq]
        simp only [hrI]; rfl
      have hd1 : HasDerivAt (fun y =>
          isingEnergy E (fun e => β * edgeValProd (Function.update r i y) e)
            (fun x => B x 0 * Function.update r i y x) p.2.1) (Elong' s p) s := by
        unfold isingEnergy
        have hsum1 : HasDerivAt
            (fun y => ∑ e ∈ E, (β * edgeValProd (Function.update r i y) e) * edgeSpin p.2.1 e)
            (∑ e ∈ E, (β * edgeProdD1 id (fun _ => (1 : ℝ)) i (Function.update r i s) e) *
              edgeSpin p.2.1 e) s :=
          HasDerivAt.fun_sum fun e _ => by
            have hd := hasDerivAt_edgeValProd id (fun _ => (1 : ℝ)) i r s (hasDerivAt_id s) e
            dsimp only [id_eq] at hd
            exact (hd.const_mul β).mul_const (edgeSpin p.2.1 e)
        have hsum2 : HasDerivAt
            (fun y => ∑ x : D, (B x 0 * Function.update r i y x) * isingSpin (p.2.1 x))
            (B i 0 * isingSpin (p.2.1 i)) s := by
          convert HasDerivAt.fun_sum (u := (Finset.univ : Finset D)) (fun x _ => by
            have hd := (hasDerivAt_update_comp id (1 : ℝ) i x r s (hasDerivAt_id s)).const_mul (B x 0)
            dsimp only [id_eq] at hd
            exact hd.mul_const (isingSpin (p.2.1 x))) using 1
          rw [Finset.sum_eq_single i]
          · simp
          · intro x _ hxi; simp [hxi]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        exact hsum1.fun_add hsum2
      have hd2 : HasDerivAt (fun y =>
          isingEnergy E (fun e => β * edgeValProd (fun v => qFun (Function.update r i y v)) e)
            (fun x => B x 1 * qFun (Function.update r i y x)) p.2.2) (Etrans' s p) s := by
        unfold isingEnergy
        have hqs := hasDerivAt_qFun s hs0 hs1
        have hsum1 : HasDerivAt
            (fun y => ∑ e ∈ E, (β * edgeValProd (fun v => qFun (Function.update r i y v)) e) *
              edgeSpin p.2.2 e)
            (∑ e ∈ E, (β * edgeProdD1 qFun qDeriv i (Function.update r i s) e) *
              edgeSpin p.2.2 e) s :=
          HasDerivAt.fun_sum fun e _ =>
            ((hasDerivAt_edgeValProd qFun qDeriv i r s hqs e).const_mul β).mul_const (edgeSpin p.2.2 e)
        have hsum2 : HasDerivAt
            (fun y => ∑ x : D, (B x 1 * qFun (Function.update r i y x)) * isingSpin (p.2.2 x))
            ((B i 1 * qDeriv s) * isingSpin (p.2.2 i)) s := by
          convert HasDerivAt.fun_sum (u := (Finset.univ : Finset D)) (fun x _ =>
            ((hasDerivAt_update_comp qFun (qDeriv s) i x r s hqs).const_mul (B x 1)).mul_const
              (isingSpin (p.2.2 x))) using 1
          rw [Finset.sum_eq_single i]
          · simp
          · intro x _ hxi; simp [hxi]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        exact hsum1.fun_add hsum2
      have hg_deriv : HasDerivAt g_open (K' s p) s := by
        have h0 := ((hd1.fun_add hd2).exp).const_mul (partZ β D p.1)⁻¹
        have hK_eq : g_open s = K s p := (Filter.EventuallyEq.eq_of_nhds hev).symm
        dsimp only [K']
        rw [← hK_eq]
        dsimp only [g_open]
        rw [mul_assoc]
        exact h0
      exact hg_deriv.congr_of_eventuallyEq hev
    have hd_W : HasDerivAt (fun s => pinnedDensity M β η (Function.update r i s))
        (∫ p, K' (r i) p ∂(η.prod M.auxMeas)) (r i) :=
      (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (Icc_mem_nhds har hrb)
        (Eventually.of_forall fun s =>
          (measurable_pinnedKernelWeight M β (Function.update r i s)).aestronglyMeasurable)
        hK_int
        (((measurable_pinnedKernelWeight M β _).mul
          ((hElong'_m (r i)).add (hEtrans'_m (r i)))).aestronglyMeasurable)
        (Eventually.of_forall fun p s hs => by
          have hb := pinnedKernelWeight_bounds M β (Function.update r i s) p
          rw [Real.norm_eq_abs]; dsimp [K']
          rw [abs_mul, abs_of_nonneg ((Real.exp_pos _).le.trans hb.1)]
          exact mul_le_mul hb.2
            ((abs_add_le _ _).trans (add_le_add (hElong'_bd s hs p) (hEtrans'_bd s hs p)))
            (abs_nonneg _) (Real.exp_pos _).le)
        (integrable_const (Real.exp (2 * BD) * (B₁ + B₂)))
        h_diff).2
    have hW_pos := pinnedDensity_pos M β η r
    have hd_logW : HasDerivAt (fun s => Real.log (pinnedDensity M β η (Function.update r i s)))
        ((∫ p, K' (r i) p ∂(η.prod M.auxMeas)) / pinnedDensity M β η r) (r i) := by
      have h1 := hd_W.log (by simpa only [Function.update_eq_self] using hW_pos.ne')
      simpa only [Function.update_eq_self] using h1
    have hd_ref1 := hasDerivAt_isingFactor_coord E (fun _ => β) id (fun _ => (1 : ℝ))
      (fun s _ _ => hasDerivAt_id s) r hr i
    dsimp only [id_eq] at hd_ref1
    have hd_ref2 := hasDerivAt_log_isingZ_q_field E β c_ref r hr i
    have hd_ref : HasDerivAt (fun s => alignedRefLogZ2 E β c_ref (Function.update r i s))
        ((∑ e ∈ E, isingExpect E (fun e' => β * edgeValProd r e') 0 (fun σ => edgeSpin σ e) *
            (β * edgeProdD1 id (fun _ => (1 : ℝ)) i r e)) +
          ((∑ e ∈ E, isingExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
              (fun v => c_ref v * qFun (r v)) (fun σ => edgeSpin σ e) *
              (β * edgeProdD1 qFun qDeriv i r e)) +
            isingExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
              (fun v => c_ref v * qFun (r v)) (fun σ => isingSpin (σ i)) *
              (c_ref i * qDeriv (r i)))) (r i) :=
      hd_ref1.fun_add hd_ref2
    refine ⟨_, ?_, hd_logW.fun_sub hd_ref⟩
    rw [sub_nonneg]
    have hri_mem : r i ∈ Set.Icc a₀ b₀ := ⟨har.le, hrb.le⟩
    have hint_L : Integrable (fun p => K (r i) p * Elong' (r i) p) (η.prod M.auxMeas) :=
      Integrable.of_bound
        ((measurable_pinnedKernelWeight M β _).mul (hElong'_m (r i))).aestronglyMeasurable
        (Real.exp (2 * BD) * B₁)
        (Eventually.of_forall fun p => by
          have hb := pinnedKernelWeight_bounds M β (Function.update r i (r i)) p
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((Real.exp_pos _).le.trans hb.1)]
          exact mul_le_mul hb.2 (hElong'_bd (r i) hri_mem p) (abs_nonneg _) (Real.exp_pos _).le)
    have hint_T : Integrable (fun p => K (r i) p * Etrans' (r i) p) (η.prod M.auxMeas) :=
      Integrable.of_bound
        ((measurable_pinnedKernelWeight M β _).mul (hEtrans'_m (r i))).aestronglyMeasurable
        (Real.exp (2 * BD) * B₂)
        (Eventually.of_forall fun p => by
          have hb := pinnedKernelWeight_bounds M β (Function.update r i (r i)) p
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((Real.exp_pos _).le.trans hb.1)]
          exact mul_le_mul hb.2 (hEtrans'_bd (r i) hri_mem p) (abs_nonneg _) (Real.exp_pos _).le)
    have hsplit_int : (∫ p, K' (r i) p ∂(η.prod M.auxMeas)) / pinnedDensity M β η r =
        (pinnedDensity M β η r)⁻¹ * (∫ p, K (r i) p * Elong' (r i) p ∂(η.prod M.auxMeas)) +
        (pinnedDensity M β η r)⁻¹ * (∫ p, K (r i) p * Etrans' (r i) p ∂(η.prod M.auxMeas)) := by
      have hadd : (fun p => K' (r i) p) =
          fun p => K (r i) p * Elong' (r i) p + K (r i) p * Etrans' (r i) p := by
        funext p; dsimp [K']; ring
      rw [hadd, integral_add hint_L hint_T, div_eq_inv_mul, mul_add]
    rw [hsplit_int]
    refine add_le_add ?_ ?_
    · -- Longitudinal bound via `pinnedMeasure_long_sum_ge_ref`
      let Flong : Config d 2 → ℝ := fun ω' =>
        β * ∑ y ∈ nnNeighbors i.1, (spinDot (e0Spin 2) (ω' i.1) / r i) * spinDot (e0Spin 2) (ω' y)
      have hFlong_m : Measurable Flong :=
        measurable_const.mul (Finset.measurable_sum _ fun y _ =>
          ((continuous_spinDot.measurable.comp
            (measurable_const.prodMk (measurable_pi_apply i.1))).div_const (r i)).mul
          (continuous_spinDot.measurable.comp
            (measurable_const.prodMk (measurable_pi_apply y))))
      have hFlong_bd : ∀ ω', |Flong ω'| ≤ |β| * ((nnNeighbors i.1).card : ℝ) * (r i)⁻¹ := fun ω' => by
        dsimp [Flong]; rw [abs_mul]
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc |∑ y ∈ nnNeighbors i.1, (spinDot (e0Spin 2) (ω' i.1) / r i) * spinDot (e0Spin 2) (ω' y)|
            ≤ ∑ y ∈ nnNeighbors i.1, |(spinDot (e0Spin 2) (ω' i.1) / r i) * spinDot (e0Spin 2) (ω' y)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _y ∈ nnNeighbors i.1, (r i)⁻¹ := Finset.sum_le_sum fun y _ => by
              rw [abs_mul, abs_div, abs_of_pos (hr i).1]
              calc |spinDot (e0Spin 2) (ω' i.1)| / r i * |spinDot (e0Spin 2) (ω' y)|
                  ≤ (1 / r i) * 1 := mul_le_mul
                    (div_le_div_of_nonneg_right (abs_spinDot_le_one _ _) (hr i).1.le)
                    (abs_spinDot_le_one _ _) (abs_nonneg _) (div_nonneg zero_le_one (hr i).1.le)
                _ = (r i)⁻¹ := by ring
          _ = ((nnNeighbors i.1).card : ℝ) * (r i)⁻¹ := by simp
      have hElong_eq : (pinnedDensity M β η r)⁻¹ *
          (∫ p, K (r i) p * Elong' (r i) p ∂(η.prod M.auxMeas)) =
          ∫ ω', Flong ω' ∂(pinnedMeasure M β η r) := by
        rw [integral_pinnedMeasure_bounded M β η r Flong hFlong_m _ hFlong_bd]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        dsimp [K, Elong', Flong]
        simp only [Function.update_eq_self]
        congr 1
        exact elong_deriv_eq_neighbor_sum D β r hr i p.1 p.2.1 (pinnedPhi M r p)
          (fun x => by
            simp only [pinnedPhi, glue, x.2, ↓reduceDIte, spinDot_e0Spin]
            change isingSpin (p.2.1 x) * idClamp (r x) = isingSpin (p.2.1 x) * r x
            rw [idClamp_eq_of_mem (hr x).1.le (hr x).2.le])
          (fun y hy => by simp [pinnedPhi, glue, hy])
      rw [hElong_eq]
      have hFlong_sum : ∫ ω', Flong ω' ∂(pinnedMeasure M β η r) =
          β * ∑ y ∈ nnNeighbors i.1,
            ∫ ω', (spinDot (e0Spin 2) (ω' i.1) / r i) * spinDot (e0Spin 2) (ω' y)
              ∂(pinnedMeasure M β η r) := by
        have : IsProbabilityMeasure (pinnedMeasure M β η r) :=
          isProbabilityMeasure_pinnedMeasure M β η r
        dsimp [Flong]
        rw [integral_const_mul, integral_finsetSum]
        intro y _
        exact Integrable.of_bound
          (((continuous_spinDot.measurable.comp
            (measurable_const.prodMk (measurable_pi_apply i.1))).div_const (r i)).mul
            (continuous_spinDot.measurable.comp
              (measurable_const.prodMk (measurable_pi_apply y)))).aestronglyMeasurable
          (r i)⁻¹
          (Eventually.of_forall fun ω' => by
            rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (hr i).1]
            calc |spinDot (e0Spin 2) (ω' i.1)| / r i * |spinDot (e0Spin 2) (ω' y)|
                ≤ (1 / r i) * 1 := mul_le_mul
                  (div_le_div_of_nonneg_right (abs_spinDot_le_one _ _) (hr i).1.le)
                  (abs_spinDot_le_one _ _) (abs_nonneg _) (div_nonneg zero_le_one (hr i).1.le)
              _ = (r i)⁻¹ := by ring)
      rw [hFlong_sum]
      exact pinnedMeasure_long_sum_ge_ref M β hβ hG hcoex r hr i
    · -- Transverse bound via `transverse_deriv_ising_ge_ref`
      set d_ref_T : ℝ :=
        (∑ e ∈ E, isingExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
            (fun v => c_ref v * qFun (r v)) (fun σ => edgeSpin σ e) *
            (β * edgeProdD1 qFun qDeriv i r e)) +
          isingExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
            (fun v => c_ref v * qFun (r v)) (fun σ => isingSpin (σ i)) *
            (c_ref i * qDeriv (r i))
      have hK_r_int : Integrable (pinnedKernelWeight M β r) (η.prod M.auxMeas) := by
        simpa only [K, Function.update_eq_self] using hK_int
      have hlhs_eq : d_ref_T = (pinnedDensity M β η r)⁻¹ *
          ∫ ω_ext, d_ref_T * (∫ a : M.Aux, pinnedKernelWeight M β r (ω_ext, a) ∂M.auxMeas) ∂η := by
        rw [integral_const_mul, ← integral_prod _ hK_r_int]
        change _ = (pinnedDensity M β η r)⁻¹ * (d_ref_T * pinnedDensity M β η r)
        field_simp [hW_pos.ne']
      rw [hlhs_eq, integral_prod _ hint_T]
      refine mul_le_mul_of_nonneg_left
        (integral_mono (hK_r_int.integral_prod_left.const_mul d_ref_T)
          hint_T.integral_prod_left fun ω_ext => ?_)
        (inv_nonneg.mpr hW_pos.le)
      dsimp only
      let B := bdryFieldVec β D ω_ext
      let b₀_ext : D → ℝ := fun x => B x 0
      let b₁_ext : D → ℝ := fun x => B x 1
      have hb₁_le : ∀ x : D, |b₁_ext x| ≤ c_ref x := fun x => by
        have := abs_bdryFieldVec_apply_le β D ω_ext x 1
        rwa [abs_of_pos hβ] at this
      let rI : D → I01 := fun x => clampI01 (r x)
      have hrI : coePi rI = r := by ext x; exact clampI01_val_of_mem (hr x).1.le (hr x).2.le
      have hK_pt : ∀ a : M.Aux,
          pinnedKernelWeight M β r (ω_ext, a) =
            (partZ β D ω_ext)⁻¹ *
              isingWeight E (fun e => β * edgeValProd r e) (fun x => b₀_ext x * r x) a.1 *
              isingWeight E (fun e => β * edgeValProd (fun v => qFun (r v)) e)
                (fun x => b₁_ext x * qFun (r x)) a.2 := by
        intro a
        dsimp [pinnedKernelWeight, pinnedPhi]
        rw [edgeEnergy_glue_split]
        have hmk : M.mkSpin r a = fun x => mkSpin2 (rI x) (a.1 x) (a.2 x) := rfl
        rw [hmk, interiorEnergyVec_mkSpin2_eq]
        simp only [hrI]; rw [Real.exp_add]
        unfold isingWeight; dsimp only [E, b₀_ext, b₁_ext, B]; ring
      let cBool2 : ℝ := ((2 : ℝ) ^ Fintype.card D)⁻¹ * ((2 : ℝ) ^ Fintype.card D)⁻¹
      have hslice_0 : ∫ a : M.Aux, pinnedKernelWeight M β r (ω_ext, a) ∂M.auxMeas =
          (partZ β D ω_ext)⁻¹ * cBool2 *
            isingZ E (fun e => β * edgeValProd r e) (fun x => b₀_ext x * r x) *
            isingZ E (fun e => β * edgeValProd (fun v => qFun (r v)) e)
              (fun x => b₁_ext x * qFun (r x)) := by
        change ∫ a : (D → Bool) × (D → Bool), _ ∂((uniformBoolPi D).prod (uniformBoolPi D)) = _
        rw [integral_prod _ Integrable.of_finite]
        simp_rw [integral_uniformBoolPi_fk, hK_pt]
        unfold isingZ; dsimp [cBool2]
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        ring
      let d_ext_T : ℝ :=
        (∑ e ∈ E, isingExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
            (fun v => b₁_ext v * qFun (r v)) (fun σ => edgeSpin σ e) *
            (β * edgeProdD1 qFun qDeriv i r e)) +
          isingExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
            (fun v => b₁_ext v * qFun (r v)) (fun σ => isingSpin (σ i)) *
            (b₁_ext i * qDeriv (r i))
      have hslice_T : ∫ a : M.Aux, K (r i) (ω_ext, a) * Etrans' (r i) (ω_ext, a) ∂M.auxMeas =
          d_ext_T * ∫ a : M.Aux, pinnedKernelWeight M β r (ω_ext, a) ∂M.auxMeas := by
        rw [hslice_0]
        dsimp only [K, Etrans']
        simp only [Function.update_eq_self]
        change ∫ a : (D → Bool) × (D → Bool), _ ∂((uniformBoolPi D).prod (uniformBoolPi D)) = _
        rw [integral_prod _ Integrable.of_finite]
        simp_rw [integral_uniformBoolPi_fk, hK_pt]
        have hsum_σ₂ :
            (∑ σ₂ : D → Bool,
              isingWeight E (fun e => β * edgeValProd (fun v => qFun (r v)) e)
                (fun x => b₁_ext x * qFun (r x)) σ₂ *
              ((∑ e ∈ E, (β * edgeProdD1 qFun qDeriv i r e) * edgeSpin σ₂ e) +
                (b₁_ext i * qDeriv (r i)) * isingSpin (σ₂ i))) =
            d_ext_T * isingZ E (fun e => β * edgeValProd (fun v => qFun (r v)) e)
              (fun x => b₁_ext x * qFun (r x)) := by
          dsimp [d_ext_T, isingExpect]
          have hZ2_ne := (isingZ_pos E (fun e => β * edgeValProd (fun v => qFun (r v)) e)
            (fun x => b₁_ext x * qFun (r x))).ne'
          rw [add_mul, Finset.sum_mul]
          have hterm1 : (∑ e ∈ E,
              (∑ σ₂ : D → Bool, isingWeight E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
                (fun v => b₁_ext v * qFun (r v)) σ₂ * edgeSpin σ₂ e) /
              isingZ E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
                (fun v => b₁_ext v * qFun (r v)) *
              (β * edgeProdD1 qFun qDeriv i r e) *
              isingZ E (fun e => β * edgeValProd (fun v => qFun (r v)) e)
                (fun x => b₁_ext x * qFun (r x))) =
              ∑ σ₂ : D → Bool, isingWeight E (fun e => β * edgeValProd (fun v => qFun (r v)) e)
                (fun x => b₁_ext x * qFun (r x)) σ₂ *
                (∑ e ∈ E, (β * edgeProdD1 qFun qDeriv i r e) * edgeSpin σ₂ e) := by
            calc _ = ∑ e ∈ E, ∑ σ₂ : D → Bool,
                      isingWeight E (fun e => β * edgeValProd (fun v => qFun (r v)) e)
                        (fun x => b₁_ext x * qFun (r x)) σ₂ *
                      ((β * edgeProdD1 qFun qDeriv i r e) * edgeSpin σ₂ e) := by
                    refine Finset.sum_congr rfl fun e _ => ?_
                    have hdiv : (∑ σ₂ : D → Bool,
                        isingWeight E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
                          (fun v => b₁_ext v * qFun (r v)) σ₂ * edgeSpin σ₂ e) /
                        isingZ E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
                          (fun v => b₁_ext v * qFun (r v)) *
                        (β * edgeProdD1 qFun qDeriv i r e) *
                        isingZ E (fun e => β * edgeValProd (fun v => qFun (r v)) e)
                          (fun x => b₁_ext x * qFun (r x)) =
                        (∑ σ₂ : D → Bool,
                          isingWeight E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
                            (fun v => b₁_ext v * qFun (r v)) σ₂ * edgeSpin σ₂ e) *
                        (β * edgeProdD1 qFun qDeriv i r e) := by
                      field_simp [hZ2_ne]
                    rw [hdiv, Finset.sum_mul]
                    exact Finset.sum_congr rfl fun σ₂ _ => by ring
              _ = _ := by
                    rw [Finset.sum_comm]
                    exact Finset.sum_congr rfl fun σ₂ _ => (Finset.mul_sum _ _ _).symm
          have hterm2 :
              (∑ σ₂ : D → Bool, isingWeight E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
                (fun v => b₁_ext v * qFun (r v)) σ₂ * isingSpin (σ₂ i)) /
              isingZ E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
                (fun v => b₁_ext v * qFun (r v)) *
              (b₁_ext i * qDeriv (r i)) *
              isingZ E (fun e => β * edgeValProd (fun v => qFun (r v)) e)
                (fun x => b₁_ext x * qFun (r x)) =
              ∑ σ₂ : D → Bool, isingWeight E (fun e => β * edgeValProd (fun v => qFun (r v)) e)
                (fun x => b₁_ext x * qFun (r x)) σ₂ *
                ((b₁_ext i * qDeriv (r i)) * isingSpin (σ₂ i)) := by
            have hdiv : (∑ σ₂ : D → Bool,
                isingWeight E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
                  (fun v => b₁_ext v * qFun (r v)) σ₂ * isingSpin (σ₂ i)) /
                isingZ E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
                  (fun v => b₁_ext v * qFun (r v)) *
                (b₁_ext i * qDeriv (r i)) *
                isingZ E (fun e => β * edgeValProd (fun v => qFun (r v)) e)
                  (fun x => b₁_ext x * qFun (r x)) =
                (∑ σ₂ : D → Bool,
                  isingWeight E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
                    (fun v => b₁_ext v * qFun (r v)) σ₂ * isingSpin (σ₂ i)) *
                (b₁_ext i * qDeriv (r i)) := by
              field_simp [hZ2_ne]
            rw [hdiv, Finset.sum_mul]
            exact Finset.sum_congr rfl fun σ₂ _ => by ring
          rw [hterm1, hterm2, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun σ₂ _ => by rw [mul_add]
        have hpull : ∀ σ₁ : D → Bool,
            (∑ x : D → Bool,
              (partZ β D ω_ext)⁻¹ *
                isingWeight E (fun e => β * edgeValProd r e) (fun x => b₀_ext x * r x) σ₁ *
                isingWeight E (fun e => β * edgeValProd (fun v => qFun (r v)) e)
                  (fun x => b₁_ext x * qFun (r x)) x *
                ((∑ e ∈ E, (β * edgeProdD1 qFun qDeriv i r e) * edgeSpin x e) +
                  b₁_ext i * qDeriv (r i) * isingSpin (x i))) =
            ((partZ β D ω_ext)⁻¹ *
              isingWeight E (fun e => β * edgeValProd r e) (fun x => b₀_ext x * r x) σ₁) *
              (d_ext_T * isingZ E (fun e => β * edgeValProd (fun v => qFun (r v)) e)
                (fun x => b₁_ext x * qFun (r x))) := fun σ₁ => by
          rw [← hsum_σ₂, Finset.mul_sum]
          exact Finset.sum_congr rfl fun σ₂ _ => by ring
        let A := fun σ : D → Bool => isingWeight E (fun e => β * edgeValProd r e)
          (fun x => b₀_ext x * r x) σ
        let T := isingZ E (fun e => β * edgeValProd (fun v => qFun (r v)) e)
          (fun x => b₁_ext x * qFun (r x))
        let c := ((2 : ℝ) ^ Fintype.card D)⁻¹
        trans c * ∑ σ : D → Bool, c * (((partZ β D ω_ext)⁻¹ * A σ) * (d_ext_T * T))
        · apply congrArg (fun z : ℝ => c * z)
          refine Finset.sum_congr rfl fun σ _ => ?_
          exact congrArg (fun z : ℝ => c * z) (hpull σ)
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul,← Finset.mul_sum]
        unfold c A T cBool2 isingZ
        ring
      rw [hslice_T]
      have hslice_0_nn : 0 ≤ ∫ a : M.Aux, pinnedKernelWeight M β r (ω_ext, a) ∂M.auxMeas :=
        integral_nonneg fun a =>
          (Real.exp_pos _).le.trans (pinnedKernelWeight_bounds M β r (ω_ext, a)).1
      exact mul_le_mul_of_nonneg_right
        (transverse_deriv_ising_ge_ref E hβ.le b₁_ext c_ref hb₁_le r hr i) hslice_0_nn
  intro x y hxy
  have hratio : ∀ z : D → I01,
      pinnedDensity M β η (coePi z) /
        Real.exp (alignedRefLogZ2 E β c_ref (coePi z)) = Real.exp (L (coePi z)) := fun z => by
    dsimp [L]
    rw [Real.exp_sub, Real.exp_log (pinnedDensity_pos M β η (coePi z))]
  dsimp only
  rw [hratio x, hratio y, Real.exp_le_exp]
  exact hL_mono hxy

set_option maxHeartbeats 800000 in
private lemma pinnedDensity_three_ratio_mono {d : ℕ} (D : Finset (Site d))
    (β : ℝ) (hβ : 0 < β) {η : Measure (Config d 3)} (hG : IsZeroFieldGibbsState β η)
    (hcoex : Window.Approximable β η (e0Spin 3)) :
    Monotone (fun r : D → I01 =>
      pinnedDensity (pinnedModel3 d D) β η (coePi r) /
        Real.exp (alignedRefLogZ3 (internalEdgesSub D) β (fun x => β * extDeg D x) (coePi r))) := by
  have : IsProbabilityMeasure η := hG.1
  let M := pinnedModel3 d D
  let c_ref : D → ℝ := fun x => β * extDeg D x
  let E := internalEdgesSub D
  let BD := |β| * ((touchingEdges D).card : ℝ)
  let L : (D → ℝ) → ℝ := fun r =>
    Real.log (pinnedDensity M β η r) - alignedRefLogZ3 E β c_ref r
  have hWQ_cont : Continuous (fun r : D → I01 => pinnedDensity M β η (coePi r)) :=
    continuous_pinnedDensity_coePi M
      (fun a => continuous_pi fun x => continuous_mkSpin3.comp
        ((continuous_idClamp.subtype_mk _ |>.comp ((continuous_apply x).comp continuous_coePi)).prodMk
          (continuous_const : Continuous (fun _ : D → I01 => (a.1 x, a.2 x)))))
      β η
  have hWP_log_cont : Continuous (fun r : D → I01 => alignedRefLogZ3 E β c_ref (coePi r)) := by
    have hq_cont : ∀ v : D, Continuous (fun x : D → I01 => qFun (coePi x v)) := fun v =>
      Real.continuous_sqrt.comp (continuous_const.sub (((continuous_apply v).comp continuous_coePi).pow 2))
    unfold alignedRefLogZ3
    refine (Continuous.log (continuous_isingZ E _ _ (fun e _ => ?_) (fun _ => continuous_const))
      (fun _ => (isingZ_pos _ _ _).ne')).add
      (Continuous.log (continuous_planarZ E _ _ 0 (fun e _ => ?_) (fun v => continuous_const.mul (hq_cont v)))
        (fun _ => (planarZ_full_pos _ _ _ _).ne'))
    · refine Sym2.ind (fun u v => ?_) e
      exact continuous_const.mul (((continuous_apply u).comp continuous_coePi).mul
        ((continuous_apply v).comp continuous_coePi))
    · refine Sym2.ind (fun u v => ?_) e
      exact continuous_const.mul ((hq_cont u).mul (hq_cont v))
  have hL_cont : Continuous (fun r : D → I01 => L (coePi r)) :=
    (Continuous.log hWQ_cont fun r => (pinnedDensity_pos M β η (coePi r)).ne').sub hWP_log_cont
  have hL_mono : Monotone (fun r : D → I01 => L (coePi r)) := by
    refine monotone_on_i01_pi_of_deriv_nonneg L hL_cont fun r hr i => ?_
    let a₀ := r i / 2
    let b₀ := (r i + 1) / 2
    have ha0 : 0 < a₀ := by dsimp [a₀]; linarith [(hr i).1]
    have har : a₀ < r i := by dsimp [a₀]; linarith [(hr i).1]
    have hrb : r i < b₀ := by dsimp [b₀]; linarith [(hr i).2]
    have hb1 : b₀ < 1 := by dsimp [b₀]; linarith [(hr i).2]
    let Mq : ℝ := 1 / Real.sqrt (1 - b₀ ^ 2)
    have hMq : 0 ≤ Mq := div_nonneg zero_le_one (Real.sqrt_nonneg _)
    let Elong' : ℝ → Config d 3 × M.Aux → ℝ := fun s p =>
      (∑ e ∈ E, (β * edgeProdD1 id (fun _ => (1 : ℝ)) i (Function.update r i s) e) * edgeSpin p.2.1 e) +
        bdryFieldVec β D p.1 i 0 * isingSpin (p.2.1 i)
    let Etrans' : ℝ → Config d 3 × M.Aux → ℝ := fun s p =>
      (∑ e ∈ E, (β * edgeProdD1 qFun qDeriv i (Function.update r i s) e) * edgeCos p.2.2 e) +
        qDeriv s * (bdryFieldVec β D p.1 i 1 * Real.cos (p.2.2 i) +
          bdryFieldVec β D p.1 i 2 * Real.sin (p.2.2 i))
    let K : ℝ → Config d 3 × M.Aux → ℝ := fun s p =>
      pinnedKernelWeight M β (Function.update r i s) p
    let K' : ℝ → Config d 3 × M.Aux → ℝ := fun s p =>
      K s p * (Elong' s p + Etrans' s p)
    have hesp_m : ∀ e : Sym2 D, Measurable (fun σ : D → Bool => edgeSpin σ e) :=
      fun _ => continuous_of_discreteTopology.measurable
    have his_m : ∀ j : D, Measurable (fun σ : D → Bool => isingSpin (σ j)) :=
      fun _ => continuous_of_discreteTopology.measurable
    have hmp21 : Measurable (fun p : Config d 3 × M.Aux => p.2.1) :=
      measurable_fst.comp measurable_snd
    have hmp22 : Measurable (fun p : Config d 3 × M.Aux => p.2.2) :=
      measurable_snd.comp measurable_snd
    have hElong'_m : ∀ s : ℝ, Measurable (Elong' s) := fun s =>
      (Finset.measurable_sum _ fun e _ =>
        ((hesp_m e).comp hmp21).const_mul
          (β * edgeProdD1 id (fun _ => (1 : ℝ)) i (Function.update r i s) e)).add
      (((bdryFieldVec_meas β D i 0).comp measurable_fst).mul ((his_m i).comp hmp21))
    have hEtrans'_m : ∀ s : ℝ, Measurable (Etrans' s) := fun s =>
      (Finset.measurable_sum _ fun e _ =>
        ((continuous_edgeCos e).measurable.comp hmp22).const_mul
          (β * edgeProdD1 qFun qDeriv i (Function.update r i s) e)).add
      (((((bdryFieldVec_meas β D i 1).comp measurable_fst).mul
          (Real.continuous_cos.measurable.comp ((measurable_pi_apply i).comp hmp22))).add
        (((bdryFieldVec_meas β D i 2).comp measurable_fst).mul
          (Real.continuous_sin.measurable.comp ((measurable_pi_apply i).comp hmp22)))).const_mul
        (qDeriv s))
    let B₁ : ℝ := (E.card : ℝ) * (|β| * 2) + |β| * extDeg D i
    let B₂ : ℝ := (E.card : ℝ) * (|β| * (2 * (1 * Mq))) +
      Mq * (|β| * extDeg D i + |β| * extDeg D i)
    have hElong'_bd : ∀ s ∈ Set.Icc a₀ b₀, ∀ p, |Elong' s p| ≤ B₁ := by
      intro s hs p
      have hr' := update_mem_Ioo hr i ⟨lt_of_lt_of_le ha0 hs.1, lt_of_le_of_lt hs.2 hb1⟩
      dsimp [Elong', B₁]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · calc |∑ e ∈ E, (β * edgeProdD1 id (fun _ => (1 : ℝ)) i (Function.update r i s) e) * edgeSpin p.2.1 e|
            ≤ ∑ e ∈ E, |(β * edgeProdD1 id (fun _ => (1 : ℝ)) i (Function.update r i s) e) * edgeSpin p.2.1 e| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _e ∈ E, (|β| * 2) := Finset.sum_le_sum fun e _ => by
              rw [abs_mul, abs_mul]
              have hesp : |edgeSpin p.2.1 e| ≤ 1 := Sym2.ind (fun u v => by
                dsimp [edgeSpin]; cases p.2.1 u <;> cases p.2.1 v <;> norm_num [isingSpin]) e
              have hed : |edgeProdD1 id (fun _ => (1 : ℝ)) i (Function.update r i s) e| ≤ 2 * (1 * 1) :=
                edgeProdD1_abs_le id (fun _ => (1 : ℝ)) i (Function.update r i s) 1 1 zero_le_one zero_le_one
                  (fun v => by dsimp; rw [abs_of_pos (hr' v).1]; exact (hr' v).2.le) (by norm_num) e
              calc |β| * |edgeProdD1 id (fun _ => (1 : ℝ)) i (Function.update r i s) e| * |edgeSpin p.2.1 e|
                  ≤ |β| * 2 * 1 := mul_le_mul
                    (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)) hesp (abs_nonneg _) (by positivity)
                _ = |β| * 2 := mul_one _
          _ = (E.card : ℝ) * (|β| * 2) := by simp
      · rw [abs_mul]
        have his : |isingSpin (p.2.1 i)| ≤ 1 := by cases p.2.1 i <;> norm_num [isingSpin]
        calc |bdryFieldVec β D p.1 i 0| * |isingSpin (p.2.1 i)|
            ≤ (|β| * extDeg D i) * 1 := mul_le_mul (abs_bdryFieldVec_apply_le β D p.1 i 0) his
              (abs_nonneg _) (mul_nonneg (abs_nonneg _) (extDeg_nonneg D i))
          _ = |β| * extDeg D i := mul_one _
    have hEtrans'_bd : ∀ s ∈ Set.Icc a₀ b₀, ∀ p, |Etrans' s p| ≤ B₂ := by
      intro s hs p
      have hr' := update_mem_Ioo hr i ⟨lt_of_lt_of_le ha0 hs.1, lt_of_le_of_lt hs.2 hb1⟩
      dsimp [Etrans', B₂]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · calc |∑ e ∈ E, (β * edgeProdD1 qFun qDeriv i (Function.update r i s) e) * edgeCos p.2.2 e|
            ≤ ∑ e ∈ E, |(β * edgeProdD1 qFun qDeriv i (Function.update r i s) e) * edgeCos p.2.2 e| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _e ∈ E, (|β| * (2 * (1 * Mq))) := Finset.sum_le_sum fun e _ => by
              rw [abs_mul, abs_mul]
              have hed : |edgeProdD1 qFun qDeriv i (Function.update r i s) e| ≤ 2 * (1 * Mq) :=
                edgeProdD1_abs_le qFun qDeriv i (Function.update r i s) 1 Mq zero_le_one hMq
                  (fun v => qFun_abs_le_one _ (hr' v).1 (hr' v).2)
                  (by simpa only [Function.update_self] using qDeriv_abs_le_on_Icc ha0 hb1 hs) e
              calc |β| * |edgeProdD1 qFun qDeriv i (Function.update r i s) e| * |edgeCos p.2.2 e|
                  ≤ |β| * (2 * (1 * Mq)) * 1 := mul_le_mul
                    (mul_le_mul_of_nonneg_left hed (abs_nonneg _))
                    (abs_edgeCos_le_one p.2.2 e) (abs_nonneg _) (by positivity)
                _ = |β| * (2 * (1 * Mq)) := mul_one _
          _ = (E.card : ℝ) * (|β| * (2 * (1 * Mq))) := by simp
      · rw [abs_mul]
        have hqd := qDeriv_abs_le_on_Icc ha0 hb1 hs
        have htrig : |bdryFieldVec β D p.1 i 1 * Real.cos (p.2.2 i) +
            bdryFieldVec β D p.1 i 2 * Real.sin (p.2.2 i)| ≤
            |β| * extDeg D i + |β| * extDeg D i := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul]
            exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
              (abs_bdryFieldVec_apply_le β D p.1 i 1)
          · rw [abs_mul]
            exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans
              (abs_bdryFieldVec_apply_le β D p.1 i 2)
        exact mul_le_mul hqd htrig (abs_nonneg _) hMq
    have hK_int : Integrable (K (r i)) (η.prod M.auxMeas) :=
      Integrable.of_bound (measurable_pinnedKernelWeight M β _).aestronglyMeasurable
        (Real.exp (2 * BD))
        (Eventually.of_forall fun p => by
          have hb := pinnedKernelWeight_bounds M β (Function.update r i (r i)) p
          rw [Real.norm_eq_abs, abs_of_nonneg ((Real.exp_pos _).le.trans hb.1)]
          exact hb.2)
    have h_diff : ∀ᵐ p ∂(η.prod M.auxMeas), ∀ s ∈ Set.Icc a₀ b₀,
        HasDerivAt (fun y => K y p) (K' s p) s := by
      refine Eventually.of_forall fun p s hs => ?_
      have hs0 : 0 < s := lt_of_lt_of_le ha0 hs.1
      have hs1 : s < 1 := lt_of_le_of_lt hs.2 hb1
      let B := bdryFieldVec β D p.1
      let g_open : ℝ → ℝ := fun y =>
        (partZ β D p.1)⁻¹ * Real.exp
          (isingEnergy E (fun e => β * edgeValProd (Function.update r i y) e)
              (fun x => B x 0 * Function.update r i y x) p.2.1 +
            ((∑ e ∈ E, (β * edgeValProd (fun v => qFun (Function.update r i y v)) e) * edgeCos p.2.2 e) +
              ∑ x : D, qFun (Function.update r i y x) *
                (B x 1 * Real.cos (p.2.2 x) + B x 2 * Real.sin (p.2.2 x))))
      have hev : (fun y => K y p) =ᶠ[𝓝 s] g_open := by
        refine Filter.eventually_of_mem (Ioo_mem_nhds hs0 hs1) fun y hy => ?_
        have hry := update_mem_Ioo hr i hy
        dsimp [K, g_open, pinnedKernelWeight, pinnedPhi]
        congr 2
        rw [edgeEnergy_glue_split]
        let rI : D → I01 := fun x => clampI01 (Function.update r i y x)
        have hrI : coePi rI = Function.update r i y := by
          ext x; exact clampI01_val_of_mem (hry x).1.le (hry x).2.le
        have hmk : M.mkSpin (Function.update r i y) p.2 =
            fun x => mkSpin3 (rI x) (p.2.1 x) (p.2.2 x) := rfl
        rw [hmk, interiorEnergyVec_mkSpin3_raw]
        simp only [hrI]; rfl
      have hd1 : HasDerivAt (fun y =>
          isingEnergy E (fun e => β * edgeValProd (Function.update r i y) e)
            (fun x => B x 0 * Function.update r i y x) p.2.1) (Elong' s p) s := by
        unfold isingEnergy
        have hsum1 : HasDerivAt
            (fun y => ∑ e ∈ E, (β * edgeValProd (Function.update r i y) e) * edgeSpin p.2.1 e)
            (∑ e ∈ E, (β * edgeProdD1 id (fun _ => (1 : ℝ)) i (Function.update r i s) e) *
              edgeSpin p.2.1 e) s :=
          HasDerivAt.fun_sum fun e _ => by
            have hd := hasDerivAt_edgeValProd id (fun _ => (1 : ℝ)) i r s (hasDerivAt_id s) e
            dsimp only [id_eq] at hd
            exact (hd.const_mul β).mul_const (edgeSpin p.2.1 e)
        have hsum2 : HasDerivAt
            (fun y => ∑ x : D, (B x 0 * Function.update r i y x) * isingSpin (p.2.1 x))
            (B i 0 * isingSpin (p.2.1 i)) s := by
          convert HasDerivAt.fun_sum (u := (Finset.univ : Finset D)) (fun x _ => by
            have hd := (hasDerivAt_update_comp id (1 : ℝ) i x r s (hasDerivAt_id s)).const_mul (B x 0)
            dsimp only [id_eq] at hd
            exact hd.mul_const (isingSpin (p.2.1 x))) using 1
          rw [Finset.sum_eq_single i]
          · simp
          · intro x _ hxi; simp [hxi]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        exact hsum1.fun_add hsum2
      have hd2 : HasDerivAt (fun y =>
          (∑ e ∈ E, (β * edgeValProd (fun v => qFun (Function.update r i y v)) e) * edgeCos p.2.2 e) +
            ∑ x : D, qFun (Function.update r i y x) *
              (B x 1 * Real.cos (p.2.2 x) + B x 2 * Real.sin (p.2.2 x))) (Etrans' s p) s := by
        have hqs := hasDerivAt_qFun s hs0 hs1
        have hsum1 : HasDerivAt
            (fun y => ∑ e ∈ E, (β * edgeValProd (fun v => qFun (Function.update r i y v)) e) *
              edgeCos p.2.2 e)
            (∑ e ∈ E, (β * edgeProdD1 qFun qDeriv i (Function.update r i s) e) *
              edgeCos p.2.2 e) s :=
          HasDerivAt.fun_sum fun e _ =>
            ((hasDerivAt_edgeValProd qFun qDeriv i r s hqs e).const_mul β).mul_const (edgeCos p.2.2 e)
        have hsum2 : HasDerivAt
            (fun y => ∑ x : D, qFun (Function.update r i y x) *
              (B x 1 * Real.cos (p.2.2 x) + B x 2 * Real.sin (p.2.2 x)))
            (qDeriv s * (B i 1 * Real.cos (p.2.2 i) + B i 2 * Real.sin (p.2.2 i))) s := by
          convert HasDerivAt.fun_sum (u := (Finset.univ : Finset D)) (fun x _ =>
            (hasDerivAt_update_comp qFun (qDeriv s) i x r s hqs).mul_const
              (B x 1 * Real.cos (p.2.2 x) + B x 2 * Real.sin (p.2.2 x))) using 1
          rw [Finset.sum_eq_single i]
          · simp
          · intro x _ hxi; simp [hxi]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        exact hsum1.fun_add hsum2
      have hg_deriv : HasDerivAt g_open (K' s p) s := by
        have h0 := ((hd1.fun_add hd2).exp).const_mul (partZ β D p.1)⁻¹
        have hK_eq : g_open s = K s p := (Filter.EventuallyEq.eq_of_nhds hev).symm
        dsimp only [K']
        rw [← hK_eq]
        dsimp only [g_open]
        rw [mul_assoc]
        exact h0
      exact hg_deriv.congr_of_eventuallyEq hev
    have hd_W : HasDerivAt (fun s => pinnedDensity M β η (Function.update r i s))
        (∫ p, K' (r i) p ∂(η.prod M.auxMeas)) (r i) :=
      (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (Icc_mem_nhds har hrb)
        (Eventually.of_forall fun s =>
          (measurable_pinnedKernelWeight M β (Function.update r i s)).aestronglyMeasurable)
        hK_int
        (((measurable_pinnedKernelWeight M β _).mul
          ((hElong'_m (r i)).add (hEtrans'_m (r i)))).aestronglyMeasurable)
        (Eventually.of_forall fun p s hs => by
          have hb := pinnedKernelWeight_bounds M β (Function.update r i s) p
          rw [Real.norm_eq_abs]; dsimp [K']
          rw [abs_mul, abs_of_nonneg ((Real.exp_pos _).le.trans hb.1)]
          exact mul_le_mul hb.2
            ((abs_add_le _ _).trans (add_le_add (hElong'_bd s hs p) (hEtrans'_bd s hs p)))
            (abs_nonneg _) (Real.exp_pos _).le)
        (integrable_const (Real.exp (2 * BD) * (B₁ + B₂)))
        h_diff).2
    have hW_pos := pinnedDensity_pos M β η r
    have hd_logW : HasDerivAt (fun s => Real.log (pinnedDensity M β η (Function.update r i s)))
        ((∫ p, K' (r i) p ∂(η.prod M.auxMeas)) / pinnedDensity M β η r) (r i) := by
      have h1 := hd_W.log (by simpa only [Function.update_eq_self] using hW_pos.ne')
      simpa only [Function.update_eq_self] using h1
    have hd_ref1 := hasDerivAt_isingFactor_coord E (fun _ => β) id (fun _ => (1 : ℝ))
      (fun s _ _ => hasDerivAt_id s) r hr i
    dsimp only [id_eq] at hd_ref1
    have hd_ref2 := hasDerivAt_log_planarZ_q_field E β c_ref 0 r hr i
    have hd_ref : HasDerivAt (fun s => alignedRefLogZ3 E β c_ref (Function.update r i s))
        ((∑ e ∈ E, isingExpect E (fun e' => β * edgeValProd r e') 0 (fun σ => edgeSpin σ e) *
            (β * edgeProdD1 id (fun _ => (1 : ℝ)) i r e)) +
          ((∑ e ∈ E, planarExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
              (fun v => c_ref v * qFun (r v)) 0 (fun θ => edgeCos θ e) *
              (β * edgeProdD1 qFun qDeriv i r e)) +
            planarExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
              (fun v => c_ref v * qFun (r v)) 0 (fun θ => Real.cos (θ i - (0 : D → ℝ) i)) *
              (c_ref i * qDeriv (r i)))) (r i) :=
      hd_ref1.fun_add hd_ref2
    refine ⟨_, ?_, hd_logW.fun_sub hd_ref⟩
    rw [sub_nonneg]
    have hri_mem : r i ∈ Set.Icc a₀ b₀ := ⟨har.le, hrb.le⟩
    have hint_L : Integrable (fun p => K (r i) p * Elong' (r i) p) (η.prod M.auxMeas) :=
      Integrable.of_bound
        ((measurable_pinnedKernelWeight M β _).mul (hElong'_m (r i))).aestronglyMeasurable
        (Real.exp (2 * BD) * B₁)
        (Eventually.of_forall fun p => by
          have hb := pinnedKernelWeight_bounds M β (Function.update r i (r i)) p
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((Real.exp_pos _).le.trans hb.1)]
          exact mul_le_mul hb.2 (hElong'_bd (r i) hri_mem p) (abs_nonneg _) (Real.exp_pos _).le)
    have hint_T : Integrable (fun p => K (r i) p * Etrans' (r i) p) (η.prod M.auxMeas) :=
      Integrable.of_bound
        ((measurable_pinnedKernelWeight M β _).mul (hEtrans'_m (r i))).aestronglyMeasurable
        (Real.exp (2 * BD) * B₂)
        (Eventually.of_forall fun p => by
          have hb := pinnedKernelWeight_bounds M β (Function.update r i (r i)) p
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((Real.exp_pos _).le.trans hb.1)]
          exact mul_le_mul hb.2 (hEtrans'_bd (r i) hri_mem p) (abs_nonneg _) (Real.exp_pos _).le)
    have hsplit_int : (∫ p, K' (r i) p ∂(η.prod M.auxMeas)) / pinnedDensity M β η r =
        (pinnedDensity M β η r)⁻¹ * (∫ p, K (r i) p * Elong' (r i) p ∂(η.prod M.auxMeas)) +
        (pinnedDensity M β η r)⁻¹ * (∫ p, K (r i) p * Etrans' (r i) p ∂(η.prod M.auxMeas)) := by
      have hadd : (fun p => K' (r i) p) =
          fun p => K (r i) p * Elong' (r i) p + K (r i) p * Etrans' (r i) p := by
        funext p; dsimp [K']; ring
      rw [hadd, integral_add hint_L hint_T, div_eq_inv_mul, mul_add]
    rw [hsplit_int]
    refine add_le_add ?_ ?_
    · -- Longitudinal bound via `pinnedMeasure_long_sum_ge_ref`
      let Flong : Config d 3 → ℝ := fun ω' =>
        β * ∑ y ∈ nnNeighbors i.1, (spinDot (e0Spin 3) (ω' i.1) / r i) * spinDot (e0Spin 3) (ω' y)
      have hFlong_m : Measurable Flong :=
        measurable_const.mul (Finset.measurable_sum _ fun y _ =>
          ((continuous_spinDot.measurable.comp
            (measurable_const.prodMk (measurable_pi_apply i.1))).div_const (r i)).mul
          (continuous_spinDot.measurable.comp
            (measurable_const.prodMk (measurable_pi_apply y))))
      have hFlong_bd : ∀ ω', |Flong ω'| ≤ |β| * ((nnNeighbors i.1).card : ℝ) * (r i)⁻¹ := fun ω' => by
        dsimp [Flong]; rw [abs_mul, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc |∑ y ∈ nnNeighbors i.1, (spinDot (e0Spin 3) (ω' i.1) / r i) * spinDot (e0Spin 3) (ω' y)|
            ≤ ∑ y ∈ nnNeighbors i.1, |(spinDot (e0Spin 3) (ω' i.1) / r i) * spinDot (e0Spin 3) (ω' y)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _y ∈ nnNeighbors i.1, (r i)⁻¹ := Finset.sum_le_sum fun y _ => by
              rw [abs_mul, abs_div, abs_of_pos (hr i).1]
              calc |spinDot (e0Spin 3) (ω' i.1)| / r i * |spinDot (e0Spin 3) (ω' y)|
                  ≤ (1 / r i) * 1 := mul_le_mul
                    (div_le_div_of_nonneg_right (abs_spinDot_le_one _ _) (hr i).1.le)
                    (abs_spinDot_le_one _ _) (abs_nonneg _) (div_nonneg zero_le_one (hr i).1.le)
                _ = (r i)⁻¹ := by ring
          _ = ((nnNeighbors i.1).card : ℝ) * (r i)⁻¹ := by simp
      have hElong_eq : (pinnedDensity M β η r)⁻¹ *
          (∫ p, K (r i) p * Elong' (r i) p ∂(η.prod M.auxMeas)) =
          ∫ ω', Flong ω' ∂(pinnedMeasure M β η r) := by
        rw [integral_pinnedMeasure_bounded M β η r Flong hFlong_m _ hFlong_bd]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        dsimp [K, Elong', Flong]
        simp only [Function.update_eq_self]
        congr 1
        exact elong_deriv_eq_neighbor_sum D β r hr i p.1 p.2.1 (pinnedPhi M r p)
          (fun x => by
            simp only [pinnedPhi, glue, x.2, ↓reduceDIte, spinDot_e0Spin]
            change isingSpin (p.2.1 x) * idClamp (r x) = isingSpin (p.2.1 x) * r x
            rw [idClamp_eq_of_mem (hr x).1.le (hr x).2.le])
          (fun y hy => by simp [pinnedPhi, glue, hy])
      rw [hElong_eq]
      have hFlong_sum : ∫ ω', Flong ω' ∂(pinnedMeasure M β η r) =
          β * ∑ y ∈ nnNeighbors i.1,
            ∫ ω', (spinDot (e0Spin 3) (ω' i.1) / r i) * spinDot (e0Spin 3) (ω' y)
              ∂(pinnedMeasure M β η r) := by
        have : IsProbabilityMeasure (pinnedMeasure M β η r) :=
          isProbabilityMeasure_pinnedMeasure M β η r
        dsimp [Flong]
        rw [integral_const_mul, integral_finsetSum]
        intro y _
        exact Integrable.of_bound
          (((continuous_spinDot.measurable.comp
            (measurable_const.prodMk (measurable_pi_apply i.1))).div_const (r i)).mul
            (continuous_spinDot.measurable.comp
              (measurable_const.prodMk (measurable_pi_apply y)))).aestronglyMeasurable
          (r i)⁻¹
          (Eventually.of_forall fun ω' => by
            rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (hr i).1]
            calc |spinDot (e0Spin 3) (ω' i.1)| / r i * |spinDot (e0Spin 3) (ω' y)|
                ≤ (1 / r i) * 1 := mul_le_mul
                  (div_le_div_of_nonneg_right (abs_spinDot_le_one _ _) (hr i).1.le)
                  (abs_spinDot_le_one _ _) (abs_nonneg _) (div_nonneg zero_le_one (hr i).1.le)
              _ = (r i)⁻¹ := by ring)
      rw [hFlong_sum]
      exact pinnedMeasure_long_sum_ge_ref M β hβ hG hcoex r hr i
    · -- Transverse bound via `exists_polar_two` and `transverse_deriv_planar_ge_ref`
      set d_ref_T : ℝ :=
        (∑ e ∈ E, planarExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
            (fun v => c_ref v * qFun (r v)) 0 (fun θ => edgeCos θ e) *
            (β * edgeProdD1 qFun qDeriv i r e)) +
          planarExpect E (fun e' => β * edgeValProd (fun v => qFun (r v)) e')
            (fun v => c_ref v * qFun (r v)) 0 (fun θ => Real.cos (θ i - (0 : D → ℝ) i)) *
            (c_ref i * qDeriv (r i))
      have hK_r_int : Integrable (pinnedKernelWeight M β r) (η.prod M.auxMeas) := by
        simpa only [K, Function.update_eq_self] using hK_int
      have hlhs_eq : d_ref_T = (pinnedDensity M β η r)⁻¹ *
          ∫ ω_ext, d_ref_T * (∫ a : M.Aux, pinnedKernelWeight M β r (ω_ext, a) ∂M.auxMeas) ∂η := by
        rw [integral_const_mul, ← integral_prod _ hK_r_int]
        change _ = (pinnedDensity M β η r)⁻¹ * (d_ref_T * pinnedDensity M β η r)
        field_simp [hW_pos.ne']
      rw [hlhs_eq, integral_prod _ hint_T]
      refine mul_le_mul_of_nonneg_left
        (integral_mono (hK_r_int.integral_prod_left.const_mul d_ref_T)
          hint_T.integral_prod_left fun ω_ext => ?_)
        (inv_nonneg.mpr hW_pos.le)
      dsimp only
      let B := bdryFieldVec β D ω_ext
      let b₀_ext : D → ℝ := fun x => B x 0
      let b_perp : D → ℝ := fun x => Real.sqrt ((B x 1) ^ 2 + (B x 2) ^ 2)
      let α_ext : D → ℝ := fun x => Classical.choose (exists_polar_two (B x 1) (B x 2))
      have hB1 : ∀ x : D, B x 1 = b_perp x * Real.cos (α_ext x) := fun x =>
        (Classical.choose_spec (exists_polar_two (B x 1) (B x 2))).1
      have hB2 : ∀ x : D, B x 2 = b_perp x * Real.sin (α_ext x) := fun x =>
        (Classical.choose_spec (exists_polar_two (B x 1) (B x 2))).2
      have hb_perp_nn : ∀ x : D, 0 ≤ b_perp x := fun _ => Real.sqrt_nonneg _
      have hb_perp_le : ∀ x : D, b_perp x ≤ c_ref x := fun x => by
        have hsq : (B x 1) ^ 2 + (B x 2) ^ 2 ≤ ‖B x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          simp only [Real.norm_eq_abs, sq_abs]
          nlinarith [sq_nonneg (B x 0)]
        calc b_perp x ≤ Real.sqrt (‖B x‖ ^ 2) := Real.sqrt_le_sqrt hsq
          _ = ‖B x‖ := Real.sqrt_sq (norm_nonneg _)
          _ ≤ c_ref x := norm_bdryFieldVec_le hβ.le D ω_ext x
      let rI : D → I01 := fun x => clampI01 (r x)
      have hrI : coePi rI = r := by ext x; exact clampI01_val_of_mem (hr x).1.le (hr x).2.le
      let J₂ : Sym2 D → ℝ := fun e => β * edgeValProd (fun v => qFun (r v)) e
      let h₂ : D → ℝ := fun x => b_perp x * qFun (r x)
      have hK_pt : ∀ a : M.Aux,
          pinnedKernelWeight M β r (ω_ext, a) =
            (partZ β D ω_ext)⁻¹ *
              isingWeight E (fun e => β * edgeValProd r e) (fun x => b₀_ext x * r x) a.1 *
              Real.exp (planarEnergy E J₂ h₂ α_ext a.2) := by
        intro a
        dsimp [pinnedKernelWeight, pinnedPhi]
        rw [edgeEnergy_glue_split]
        have hmk : M.mkSpin r a = fun x => mkSpin3 (rI x) (a.1 x) (a.2 x) := rfl
        rw [hmk, interiorEnergyVec_mkSpin3_raw]
        simp only [hrI]
        have hpl : (∑ e ∈ E, (β * edgeValProd (fun y => qFun (r y)) e) * edgeCos a.2 e) +
            ∑ x : D, qFun (r x) * (B x 1 * Real.cos (a.2 x) + B x 2 * Real.sin (a.2 x)) =
            planarEnergy E J₂ h₂ α_ext a.2 := by
          unfold planarEnergy; congr 1
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hB1 x, hB2 x, Real.cos_sub]; dsimp [h₂]; ring
        rw [hpl, Real.exp_add]; unfold isingWeight; dsimp only [E, b₀_ext, B]; ring
      let cBool3 : ℝ := ((2 : ℝ) ^ Fintype.card D)⁻¹
      have ha_int_0 : Integrable (fun a : (D → Bool) × (D → ℝ) =>
          pinnedKernelWeight M β r (ω_ext, a))
          ((uniformBoolPi D).prod (angleProdMeasure D)) :=
        Integrable.of_bound
          ((measurable_pinnedKernelWeight M β r).comp
            (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          (Real.exp (2 * BD))
          (Eventually.of_forall fun a => by
            have hb := pinnedKernelWeight_bounds M β r (ω_ext, a)
            rw [Real.norm_eq_abs, abs_of_nonneg ((Real.exp_pos _).le.trans hb.1)]
            exact hb.2)
      have hslice_0 : ∫ a : M.Aux, pinnedKernelWeight M β r (ω_ext, a) ∂M.auxMeas =
          (partZ β D ω_ext)⁻¹ * cBool3 *
            isingZ E (fun e => β * edgeValProd r e) (fun x => b₀_ext x * r x) *
            planarZ E J₂ h₂ α_ext := by
        change ∫ a : (D → Bool) × (D → ℝ), _ ∂((uniformBoolPi D).prod (angleProdMeasure D)) = _
        rw [integral_prod _ ha_int_0, integral_uniformBoolPi_fk]
        simp_rw [hK_pt, integral_const_mul]
        unfold isingZ planarZ; dsimp [cBool3]
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
        ring
      let d_ext_T : ℝ :=
        (∑ e ∈ E, planarExpect E J₂ h₂ α_ext (fun θ => edgeCos θ e) *
            (β * edgeProdD1 qFun qDeriv i r e)) +
          planarExpect E J₂ h₂ α_ext (fun θ => Real.cos (θ i - α_ext i)) *
            (b_perp i * qDeriv (r i))
      have ha_int_T : Integrable (fun a : (D → Bool) × (D → ℝ) =>
          K (r i) (ω_ext, a) * Etrans' (r i) (ω_ext, a))
          ((uniformBoolPi D).prod (angleProdMeasure D)) :=
        Integrable.of_bound
          ((((measurable_pinnedKernelWeight M β _).mul (hEtrans'_m (r i)))).comp
            (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          (Real.exp (2 * BD) * B₂)
          (Eventually.of_forall fun a => by
            have hb := pinnedKernelWeight_bounds M β (Function.update r i (r i)) (ω_ext, a)
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((Real.exp_pos _).le.trans hb.1)]
            exact mul_le_mul hb.2 (hEtrans'_bd (r i) hri_mem (ω_ext, a)) (abs_nonneg _)
              (Real.exp_pos _).le)
      have hslice_T : ∫ a : M.Aux, K (r i) (ω_ext, a) * Etrans' (r i) (ω_ext, a) ∂M.auxMeas =
          d_ext_T * ∫ a : M.Aux, pinnedKernelWeight M β r (ω_ext, a) ∂M.auxMeas := by
        change ∫ a : (D → Bool) × (D → ℝ), _ ∂((uniformBoolPi D).prod (angleProdMeasure D)) = _
        rw [integral_prod _ ha_int_T, integral_uniformBoolPi_fk]
        have hEtrans_pt : ∀ θ : D → ℝ,
            Etrans' (r i) (ω_ext, (fun _ => false, θ)) =
              (∑ e ∈ E, (β * edgeProdD1 qFun qDeriv i r e) * edgeCos θ e) +
                (b_perp i * qDeriv (r i)) * Real.cos (θ i - α_ext i) := fun θ => by
          dsimp [Etrans']
          simp only [Function.update_eq_self]
          congr 1
          change qDeriv (r i) * (B i 1 * Real.cos (θ i) + B i 2 * Real.sin (θ i)) = _
          rw [hB1 i, hB2 i, Real.cos_sub]; ring
        have hEtrans_indep : ∀ (σ₁ : D → Bool) (θ : D → ℝ),
            Etrans' (r i) (ω_ext, (σ₁, θ)) = Etrans' (r i) (ω_ext, (fun _ => false, θ)) :=
          fun _ _ => rfl
        have hθ_int :
            (∫ θ : D → ℝ, Real.exp (planarEnergy E J₂ h₂ α_ext θ) *
              ((∑ e ∈ E, (β * edgeProdD1 qFun qDeriv i r e) * edgeCos θ e) +
                (b_perp i * qDeriv (r i)) * Real.cos (θ i - α_ext i))
              ∂(angleProdMeasure D)) =
            d_ext_T * planarZ E J₂ h₂ α_ext := by
          let Bθ := (∑ e ∈ E, |J₂ e|) + ∑ v : D, |h₂ v|
          let g1 : Sym2 D → (D → ℝ) → ℝ := fun e θ =>
            (Real.exp (planarEnergy E J₂ h₂ α_ext θ) * edgeCos θ e) *
              (β * edgeProdD1 qFun qDeriv i r e)
          let g2 : (D → ℝ) → ℝ := fun θ =>
            (Real.exp (planarEnergy E J₂ h₂ α_ext θ) * Real.cos (θ i - α_ext i)) *
              (b_perp i * qDeriv (r i))
          have hg1_int : ∀ e ∈ E, Integrable (g1 e) (angleProdMeasure D) := fun e _ =>
            integrable_angleProd_of_bounded (g1 e)
              (Real.exp Bθ * |β * edgeProdD1 qFun qDeriv i r e|)
              (((Real.continuous_exp.comp (continuous_planarEnergy_full E J₂ h₂ α_ext)).mul
                (continuous_edgeCos e)).mul continuous_const)
              (fun θ => by
                dsimp [g1]; rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
                refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
                exact mul_le_of_le_one_right (Real.exp_pos _).le (abs_edgeCos_le_one θ e) |>.trans
                  (Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_planarEnergy_full_le E J₂ h₂ α_ext θ))))
          have hg2_int : Integrable g2 (angleProdMeasure D) :=
            integrable_angleProd_of_bounded g2
              (Real.exp Bθ * |b_perp i * qDeriv (r i)|)
              (((Real.continuous_exp.comp (continuous_planarEnergy_full E J₂ h₂ α_ext)).mul
                (Real.continuous_cos.comp ((continuous_apply i).sub continuous_const))).mul
                continuous_const)
              (fun θ => by
                dsimp [g2]; rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
                refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
                exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _) |>.trans
                  (Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_planarEnergy_full_le E J₂ h₂ α_ext θ))))
          have hfn : (fun θ : D → ℝ => Real.exp (planarEnergy E J₂ h₂ α_ext θ) *
              ((∑ e ∈ E, (β * edgeProdD1 qFun qDeriv i r e) * edgeCos θ e) +
                (b_perp i * qDeriv (r i)) * Real.cos (θ i - α_ext i))) =
              fun θ => (∑ e ∈ E, g1 e θ) + g2 θ := by
            funext θ; dsimp [g1, g2]
            rw [mul_add, Finset.mul_sum]
            congr 1
            · exact Finset.sum_congr rfl fun _ _ => by ring
            · ring
          rw [hfn, integral_add (integrable_finsetSum E hg1_int) hg2_int,
            integral_finsetSum E hg1_int]
          dsimp [g1, g2, d_ext_T, planarExpect]
          have hZ_ne := (planarZ_full_pos E J₂ h₂ α_ext).ne'
          rw [add_mul, Finset.sum_mul]
          congr 1
          · refine Finset.sum_congr rfl fun e _ => ?_
            rw [integral_mul_const]
            field_simp [hZ_ne]
          · rw [integral_mul_const]
            field_simp [hZ_ne]
        have hrow : ∀ σ₁ : D → Bool,
            ∫ θ : D → ℝ, K (r i) (ω_ext, (σ₁, θ)) * Etrans' (r i) (ω_ext, (σ₁, θ))
              ∂(angleProdMeasure D) =
            ((partZ β D ω_ext)⁻¹ *
              isingWeight E (fun e => β * edgeValProd r e) (fun x => b₀_ext x * r x) σ₁) *
              (d_ext_T * planarZ E J₂ h₂ α_ext) := by
          intro σ₁
          have hpt : (fun θ : D → ℝ => K (r i) (ω_ext, (σ₁, θ)) * Etrans' (r i) (ω_ext, (σ₁, θ))) =
              fun θ => ((partZ β D ω_ext)⁻¹ *
                isingWeight E (fun e => β * edgeValProd r e) (fun x => b₀_ext x * r x) σ₁) *
                (Real.exp (planarEnergy E J₂ h₂ α_ext θ) *
                  ((∑ e ∈ E, (β * edgeProdD1 qFun qDeriv i r e) * edgeCos θ e) +
                    (b_perp i * qDeriv (r i)) * Real.cos (θ i - α_ext i))) := by
            funext θ
            rw [hEtrans_indep σ₁ θ, hEtrans_pt θ]
            dsimp [K]; simp only [Function.update_eq_self]
            rw [hK_pt (σ₁, θ), mul_assoc]
          rw [hpt, integral_const_mul, hθ_int]
        simp_rw [hrow]
        rw [hslice_0]; unfold isingZ; dsimp [cBool3]
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        ring
      rw [hslice_T]
      have hslice_0_nn : 0 ≤ ∫ a : M.Aux, pinnedKernelWeight M β r (ω_ext, a) ∂M.auxMeas :=
        integral_nonneg fun a =>
          (Real.exp_pos _).le.trans (pinnedKernelWeight_bounds M β r (ω_ext, a)).1
      exact mul_le_mul_of_nonneg_right
        (transverse_deriv_planar_ge_ref E hβ.le b_perp c_ref α_ext hb_perp_nn hb_perp_le r hr i)
        hslice_0_nn
  intro x y hxy
  have hratio : ∀ z : D → I01,
      pinnedDensity M β η (coePi z) /
        Real.exp (alignedRefLogZ3 E β c_ref (coePi z)) = Real.exp (L (coePi z)) := fun z => by
    dsimp [L]
    rw [Real.exp_sub, Real.exp_log (pinnedDensity_pos M β η (coePi z))]
  dsimp only
  rw [hratio x, hratio y, Real.exp_le_exp]
  exact hL_mono hxy

private lemma q_test_antitone {D : Type*} (f : (D → ℝ) → ℝ) (hf_mono : Monotone f) :
    Antitone (fun r : D → I01 => f (fun x : D => qFun (coePi r x))) := by
  intro r₁ r₂ hr
  refine hf_mono fun x => Real.sqrt_le_sqrt ?_
  have hle : (r₁ x : ℝ) ≤ (r₂ x : ℝ) := hr x
  have h0 : 0 ≤ (r₁ x : ℝ) := (r₁ x).2.1
  dsimp only [coePi]
  nlinarith

set_option maxHeartbeats 800000 in
private lemma transverseBound_aligned_two {d : ℕ} (D : Finset (Site d))
    (β : ℝ) (hβ : 0 < β) {η : Measure (Config d 2)} (hG : IsZeroFieldGibbsState β η)
    (hcoex : Window.Approximable β η (e0Spin 2))
    (f : (D → ℝ) → ℝ) (hf_cont : Continuous f) (hf_mono : Monotone f) :
    (∫ ω, f (fun x : D => Real.sqrt (1 - (spinDot (e0Spin 2) (ω x.1)) ^ 2)) ∂η) ≤
      (∫ ω, f (fun x : D => Real.sqrt (1 - (spinDot (e0Spin 2) (ω x.1)) ^ 2))
        ∂zeroFieldGibbsKernel β D (fun _ => stdSpin 1)) := by
  have : IsProbabilityMeasure η := hG.1
  let M := pinnedModel2 d D
  let c_ref : D → ℝ := fun x => β * extDeg D x
  let WP : (D → I01) → ℝ :=
    fun r => Real.exp (alignedRefLogZ2 (internalEdgesSub D) β c_ref (coePi r))
  let WQ : (D → I01) → ℝ := fun r => pinnedDensity M β η (coePi r)
  have hΦ_cont : Continuous (fun p : (D → I01) × ((D → Bool) × (D → Bool)) =>
      M.mkSpin (coePi p.1) p.2) := by
    have hp1 : Continuous (fun p : (D → I01) × ((D → Bool) × (D → Bool)) => p.1) :=
      continuous_fst
    have hp21 : Continuous (fun p : (D → I01) × ((D → Bool) × (D → Bool)) => p.2.1) :=
      continuous_fst.comp continuous_snd
    have hp22 : Continuous (fun p : (D → I01) × ((D → Bool) × (D → Bool)) => p.2.2) :=
      continuous_snd.comp continuous_snd
    exact continuous_pi fun x => continuous_mkSpin2.comp
      (((continuous_idClamp.subtype_mk _).comp
        (((continuous_apply x).comp continuous_coePi).comp hp1)).prodMk
        (((continuous_apply x).comp hp21).prodMk ((continuous_apply x).comp hp22)))
  have href : refMeasure D 2 =
      ((ampPriorPi D 2).prod M.auxMeas).map (fun p : (D → I01) × M.Aux => M.mkSpin (coePi p.1) p.2) := by
    rw [refMeasure_two_eq_map D]
    congr 1; funext p x
    change mkSpin2 (p.1 x) (p.2.1 x) (p.2.2 x) = mkSpin2 (clampI01 (coePi p.1 x)) (p.2.1 x) (p.2.2 x)
    rw [show coePi p.1 x = (p.1 x : ℝ) from rfl, clampI01_coe]
  rw [gibbsState_q_expect_ratio M hΦ_cont.measurable href β hG f hf_cont,
    zeroFieldGibbsKernel_q_expect_two β D f hf_cont]
  have hWP_cont : Continuous WP := by
    have hq_cont : ∀ v : D, Continuous (fun x : D → I01 => qFun (coePi x v)) := fun v =>
      Real.continuous_sqrt.comp (continuous_const.sub (((continuous_apply v).comp continuous_coePi).pow 2))
    refine Real.continuous_exp.comp ?_
    unfold alignedRefLogZ2
    refine (Continuous.log (continuous_isingZ _ _ _ (fun e _ => ?_) (fun _ => continuous_const))
      (fun _ => (isingZ_pos _ _ _).ne')).add
      (Continuous.log (continuous_isingZ _ _ _ (fun e _ => ?_) (fun v => continuous_const.mul (hq_cont v)))
        (fun _ => (isingZ_pos _ _ _).ne'))
    · refine Sym2.ind (fun u v => ?_) e
      exact continuous_const.mul (((continuous_apply u).comp continuous_coePi).mul
        ((continuous_apply v).comp continuous_coePi))
    · refine Sym2.ind (fun u v => ?_) e
      exact continuous_const.mul ((hq_cont u).mul (hq_cont v))
  have hWQ_cont : Continuous WQ :=
    continuous_pinnedDensity_coePi M
      (fun a => hΦ_cont.comp (continuous_id.prodMk
        (continuous_const : Continuous (fun _ : D → I01 => a)))) β η
  have hF_cont : Continuous (fun r : D → I01 => f (fun x : D => qFun (coePi r x))) :=
    hf_cont.comp (continuous_pi fun x => Real.continuous_sqrt.comp (continuous_const.sub
      (((continuous_apply x).comp continuous_coePi).pow 2)))
  unfold ampPriorPi
  exact fkg_ratio_antitone_monotone (fun _ => ampPrior 2) WP WQ
    hWP_cont (fun _ => Real.exp_pos _)
    (alignedRefWeight2_supermodular (internalEdgesSub D) hβ.le c_ref
      (fun x => mul_nonneg hβ.le (extDeg_nonneg D x)))
    hWQ_cont (fun r => pinnedDensity_pos M β η (coePi r))
    (pinnedDensity_two_ratio_mono D β hβ hG hcoex)
    (fun r => f (fun x : D => qFun (coePi r x)))
    hF_cont (q_test_antitone f hf_mono)

set_option maxHeartbeats 800000 in
private lemma transverseBound_aligned_three {d : ℕ} (D : Finset (Site d))
    (β : ℝ) (hβ : 0 < β) {η : Measure (Config d 3)} (hG : IsZeroFieldGibbsState β η)
    (hcoex : Window.Approximable β η (e0Spin 3))
    (f : (D → ℝ) → ℝ) (hf_cont : Continuous f) (hf_mono : Monotone f) :
    (∫ ω, f (fun x : D => Real.sqrt (1 - (spinDot (e0Spin 3) (ω x.1)) ^ 2)) ∂η) ≤
      (∫ ω, f (fun x : D => Real.sqrt (1 - (spinDot (e0Spin 3) (ω x.1)) ^ 2))
        ∂zeroFieldGibbsKernel β D (fun _ => stdSpin 1)) := by
  have : IsProbabilityMeasure η := hG.1
  let M := pinnedModel3 d D
  let c_ref : D → ℝ := fun x => β * extDeg D x
  let WP : (D → I01) → ℝ :=
    fun r => Real.exp (alignedRefLogZ3 (internalEdgesSub D) β c_ref (coePi r))
  let WQ : (D → I01) → ℝ := fun r => pinnedDensity M β η (coePi r)
  have hΦ_cont : Continuous (fun p : (D → I01) × ((D → Bool) × (D → ℝ)) =>
      M.mkSpin (coePi p.1) p.2) := by
    have hp1 : Continuous (fun p : (D → I01) × ((D → Bool) × (D → ℝ)) => p.1) :=
      continuous_fst
    have hp21 : Continuous (fun p : (D → I01) × ((D → Bool) × (D → ℝ)) => p.2.1) :=
      continuous_fst.comp continuous_snd
    have hp22 : Continuous (fun p : (D → I01) × ((D → Bool) × (D → ℝ)) => p.2.2) :=
      continuous_snd.comp continuous_snd
    exact continuous_pi fun x => continuous_mkSpin3.comp
      (((continuous_idClamp.subtype_mk _).comp
        (((continuous_apply x).comp continuous_coePi).comp hp1)).prodMk
        (((continuous_apply x).comp hp21).prodMk ((continuous_apply x).comp hp22)))
  have href : refMeasure D 3 =
      ((ampPriorPi D 3).prod M.auxMeas).map (fun p : (D → I01) × M.Aux => M.mkSpin (coePi p.1) p.2) := by
    rw [refMeasure_three_eq_map D]
    congr 1; funext p x
    change mkSpin3 (p.1 x) (p.2.1 x) (p.2.2 x) = mkSpin3 (clampI01 (coePi p.1 x)) (p.2.1 x) (p.2.2 x)
    rw [show coePi p.1 x = (p.1 x : ℝ) from rfl, clampI01_coe]
  rw [gibbsState_q_expect_ratio M hΦ_cont.measurable href β hG f hf_cont,
    zeroFieldGibbsKernel_q_expect_three β D f hf_cont]
  have hWP_cont : Continuous WP := by
    have hq_cont : ∀ v : D, Continuous (fun x : D → I01 => qFun (coePi x v)) := fun v =>
      Real.continuous_sqrt.comp (continuous_const.sub (((continuous_apply v).comp continuous_coePi).pow 2))
    refine Real.continuous_exp.comp ?_
    unfold alignedRefLogZ3
    refine (Continuous.log (continuous_isingZ _ _ _ (fun e _ => ?_) (fun _ => continuous_const))
      (fun _ => (isingZ_pos _ _ _).ne')).add
      (Continuous.log (continuous_planarZ _ _ _ 0 (fun e _ => ?_) (fun v => continuous_const.mul (hq_cont v)))
        (fun _ => (planarZ_full_pos _ _ _ _).ne'))
    · refine Sym2.ind (fun u v => ?_) e
      exact continuous_const.mul (((continuous_apply u).comp continuous_coePi).mul
        ((continuous_apply v).comp continuous_coePi))
    · refine Sym2.ind (fun u v => ?_) e
      exact continuous_const.mul ((hq_cont u).mul (hq_cont v))
  have hWQ_cont : Continuous WQ :=
    continuous_pinnedDensity_coePi M
      (fun a => hΦ_cont.comp (continuous_id.prodMk
        (continuous_const : Continuous (fun _ : D → I01 => a)))) β η
  have hF_cont : Continuous (fun r : D → I01 => f (fun x : D => qFun (coePi r x))) :=
    hf_cont.comp (continuous_pi fun x => Real.continuous_sqrt.comp (continuous_const.sub
      (((continuous_apply x).comp continuous_coePi).pow 2)))
  unfold ampPriorPi
  exact fkg_ratio_antitone_monotone (fun _ => ampPrior 3) WP WQ
    hWP_cont (fun _ => Real.exp_pos _)
    (alignedRefWeight3_supermodular (internalEdgesSub D) hβ.le c_ref
      (fun x => mul_nonneg hβ.le (extDeg_nonneg D x)))
    hWQ_cont (fun r => pinnedDensity_pos M β η (coePi r))
    (pinnedDensity_three_ratio_mono D β hβ hG hcoex)
    (fun r => f (fun x : D => qFun (coePi r x)))
    hF_cont (q_test_antitone f hf_mono)

/-! ### Orthogonal Rotation Lifting to Arbitrary `(u, v)` (`spinDot u v = 0`) -/

theorem transverseBound_of_approximation
    (d n : ℕ) (hn : n = 2 ∨ n = 3) (β : ℝ) (hβ : 0 < β)
    (η : Measure (Config d n)) (hη : IsZeroFieldGibbsState β η)
    (u : Spin n) (hcoex : Window.Approximable β η u) :
    TransverseBound β η u := by
  have hn2 : 2 ≤ n := by rcases hn with rfl | rfl <;> omega
  have : NeZero n := ⟨by omega⟩
  have : IsProbabilityMeasure η := hη.1
  intro D _hDcube v huv f hf_cont hf_mono
  obtain ⟨R, huR, hvR⟩ := exists_ortho_pair_isometry hn2 u v huv
  have huR' : rotateSpin R u = e0Spin n := by
    rw [huR]; rfl
  let η' : Measure (Config d n) := η.map (rotateConfig R)
  have hη' : IsZeroFieldGibbsState β η' := isZeroFieldGibbsState_map_rotateConfig_far β R hη
  have hcoex' : Window.Approximable β η' (e0Spin n) := by
    rw [← huR']
    exact hcoex.rotate R
  let H₀ : Config d n → ℝ :=
    fun ω => f (fun x : D => Real.sqrt (1 - (spinDot (e0Spin n) (ω x.1)) ^ 2))
  have hH₀_cont : Continuous H₀ :=
    hf_cont.comp (continuous_pi fun x => Real.continuous_sqrt.comp (continuous_const.sub
      ((continuous_spinDot.comp (continuous_const.prodMk (continuous_apply x.1))).pow 2)))
  have hH₀_rot : ∀ ω : Config d n,
      H₀ (rotateConfig R ω) = f (fun x : D => Real.sqrt (1 - (spinDot u (ω x.1)) ^ 2)) := by
    intro ω
    dsimp [H₀]
    congr 1; funext x
    rw [← huR']
    have hd : spinDot (rotateSpin R u) (rotateConfig R ω x.1) = spinDot u (ω x.1) :=
      R.inner_map_map _ _
    rw [hd]
  have hlhs : (∫ ω, f (fun x : D => Real.sqrt (1 - (spinDot u (ω x.1)) ^ 2)) ∂η) =
      ∫ ω', H₀ ω' ∂η' := by
    dsimp [η']
    rw [integral_map (continuous_rotateConfig_far R).measurable.aemeasurable
      hH₀_cont.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun ω => (hH₀_rot ω).symm)
  let e1 : Spin n := stdSpin ⟨1, by omega⟩
  have hb_rot : (fun _ : Site d => e1) = rotateConfig R (fun _ => v) := by
    ext z; simp [rotateConfig, hvR, e1]
  have hrhs : (∫ ω, f (fun x : D => Real.sqrt (1 - (spinDot u (ω x.1)) ^ 2))
      ∂zeroFieldGibbsKernel β D (fun _ => v)) =
      ∫ ω', H₀ ω' ∂zeroFieldGibbsKernel β D (fun _ => e1) := by
    rw [hb_rot, ← zeroFieldGibbsKernel_map_rotateConfig β D R (fun _ => v),
      integral_map (continuous_rotateConfig_far R).measurable.aemeasurable
        hH₀_cont.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun ω => (hH₀_rot ω).symm)
  change (∫ ω, f (fun x : D => Real.sqrt (1 - (spinDot u (ω x.1)) ^ 2)) ∂η) ≤
    ∫ ω, f (fun x : D => Real.sqrt (1 - (spinDot u (ω x.1)) ^ 2))
      ∂zeroFieldGibbsKernel β D (fun _ => v)
  rw [hlhs, hrhs]
  rcases hn with rfl | rfl
  · exact transverseBound_aligned_two D β hβ hη' hcoex' f hf_cont hf_mono
  · exact transverseBound_aligned_three D β hβ hη' hcoex' f hf_cont hf_mono

end FKProof
end XYHeisenberg
