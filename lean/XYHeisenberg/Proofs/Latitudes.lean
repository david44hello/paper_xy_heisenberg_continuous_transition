-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.AxisInvariance
import all XYHeisenberg.Proofs.Modes
import all XYHeisenberg.Proofs.Caps

/-! A continuous statistic constant on the latitudes of two nonparallel
axes is constant. Alternating latitudes contracts the axial coordinate
geometrically and avoids a statement about generators of Lie groups. -/

@[expose] public section
noncomputable section
open MeasureTheory Classical Filter Topology
open scoped ENNReal
namespace XYHeisenberg.Axial

variable {d : ℕ} {β : ℝ} {D : Finset (Site d)}

def Zonal (F : Spin 3 → ℝ) (u : Spin 3) : Prop :=
  ∀ s t, spinDot u s = spinDot u t → F s = F t

lemma same_latitude (s t : Spin 3) (h : spinDot (idBasisSpin 0) s = spinDot (idBasisSpin 0) t) :
    ∃ a : ℝ, rotateSpin (turn a) s = t := by
  rw [spinDot_idBasisSpin,spinDot_idBasisSpin] at h
  obtain ⟨x,hx,hx'⟩ := CapsProof.exists_polar_two ((s : Vec 3) 1) ((s : Vec 3) 2)
  obtain ⟨y,hy,hy'⟩ := CapsProof.exists_polar_two ((t : Vec 3) 1) ((t : Vec 3) 2)
  let r := Real.sqrt (((s : Vec 3) 1)^2 + ((s : Vec 3) 2)^2)
  have he : ((t : Vec 3) 1)^2 + ((t : Vec 3) 2)^2 = ((s : Vec 3) 1)^2 + ((s : Vec 3) 2)^2 := by
    have h₁ := idSpin3_norm_sq s
    rw [h] at h₁
    linarith [idSpin3_norm_sq t]
  rw [he] at hy hy'
  change (s : Vec 3) 1 = r * _ at hx
  change (s : Vec 3) 2 = r * _ at hx'
  change (t : Vec 3) 1 = r * _ at hy
  change (t : Vec 3) 2 = r * _ at hy'
  refine ⟨y-x,Subtype.ext ?_⟩
  ext i
  fin_cases i
  · exact (turn_zero _ _).trans h
  · change (s : Vec 3) 1 * Real.cos (y-x) - (s : Vec 3) 2 * Real.sin (y-x) = (t : Vec 3) 1
    rw [hx,hx',hy]
    calc
      _ = r * Real.cos (x+(y-x)) := by rw [Real.cos_add]; ring
      _ = _ := by rw [show x+(y-x) = y by ring]
  · change (s : Vec 3) 1 * Real.sin (y-x) + (s : Vec 3) 2 * Real.cos (y-x) = (t : Vec 3) 2
    rw [hx,hx',hy']
    calc
      _ = r * Real.sin (x+(y-x)) := by rw [Real.sin_add]; ring
      _ = _ := by rw [show x+(y-x) = y by ring]

lemma common_orthogonal (u v : Spin 3) :
    ∃ w : Spin 3, spinDot u w = 0 ∧ spinDot v w = 0 := by
  let R := idHouseholderIso u (idBasisSpin 0)
  let a := rotateSpin R v
  obtain ⟨x,hx,hy⟩ := CapsProof.exists_polar_two ((a : Vec 3) 1) ((a : Vec 3) 2)
  let w : Spin 3 := ⟨(EuclideanSpace.equiv (Fin 3) ℝ).symm
    (fun i => if i = 0 then 0 else if i = 1 then -Real.sin x else Real.cos x), by
      rw [mem_sphere_zero_iff_norm]
      have he : ‖(EuclideanSpace.equiv (Fin 3) ℝ).symm
          (fun i => if i = 0 then 0 else if i = 1 then -Real.sin x else Real.cos x)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
        simp only [Real.norm_eq_abs,sq_abs]
        change (0:ℝ)^2 + (-Real.sin x)^2 + (Real.cos x)^2 = 1
        nlinarith [Real.sin_sq_add_cos_sq x]
      nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin 3) ℝ).symm
          (fun i => if i = 0 then 0 else if i = 1 then -Real.sin x else Real.cos x))]⟩
  refine ⟨rotateSpin R.symm w,?_,?_⟩
  · rw [← idSpinDot_rotateSpin R,rotateSpin_apply_symm]
    have hu : rotateSpin R u = idBasisSpin 0 := rotateSpin_idHouseholderIso _ _
    rw [hu,spinDot_idBasisSpin]
    rfl
  · rw [← idSpinDot_rotateSpin R,rotateSpin_apply_symm,idSpinDot_three]
    change (a : Vec 3) 0 * 0 + (a : Vec 3) 1 * -Real.sin x + (a : Vec 3) 2 * Real.cos x = 0
    let r := Real.sqrt (((a : Vec 3) 1)^2 + ((a : Vec 3) 2)^2)
    change (a : Vec 3) 1 = r * _ at hx
    change (a : Vec 3) 2 = r * _ at hy
    rw [hx,hy]
    ring

def meridian (u w : Spin 3) (h : spinDot u w = 0) (t : ℝ) (ht : |t| ≤ 1) : Spin 3 :=
  ⟨t • (u : Vec 3) + Real.sqrt (1-t^2) • (w : Vec 3),by
    rw [mem_sphere_zero_iff_norm]
    have hs : 0 ≤ 1 - t^2 := by nlinarith [sq_abs t,abs_nonneg t]
    have he : ‖t • (u : Vec 3) + Real.sqrt (1-t^2) • (w : Vec 3)‖^2 = 1 := by
      unfold spinDot at h
      rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,h,
        norm_smul,norm_smul,mem_sphere_zero_iff_norm.mp u.2,mem_sphere_zero_iff_norm.mp w.2,
        mul_one,mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,sq_abs, Real.sq_sqrt hs]
      ring
    nlinarith [norm_nonneg (t • (u : Vec 3) + Real.sqrt (1-t^2) • (w : Vec 3))]⟩

lemma meridian_dot {u w a : Spin 3} (h : spinDot u w = 0) (ha : spinDot a w = 0)
    (t : ℝ) (ht : |t| ≤ 1) :
    spinDot a (meridian u w h t ht) = t * spinDot a u := by
  unfold spinDot at *
  change inner ℝ (a : Vec 3) (t • (u : Vec 3) + Real.sqrt (1-t^2) • (w : Vec 3)) = _
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,ha,mul_zero,add_zero]

private lemma meridian_self {u w : Spin 3} (h : spinDot u w = 0)
    (t : ℝ) (ht : |t| ≤ 1) : spinDot u (meridian u w h t ht) = t := by
  rw [meridian_dot h h,spinDot,real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp u.2,
    one_pow,mul_one]

theorem zonal_constant {u v : Spin 3} (h : |spinDot u v| < 1)
    {F : Spin 3 → ℝ} (hc : Continuous F) (hu : Zonal F u) (hv : Zonal F v)
    (s t : Spin 3) : F s = F t := by
  obtain ⟨w,hu',hv'⟩ := common_orthogonal u v
  let z := spinDot u v
  have hz : z^2 < 1 := by
    change |z| < 1 at h
    nlinarith [sq_abs z,abs_nonneg z]
  have fixed (a : Spin 3) : F a = F w := by
    let r := fun k : ℕ => spinDot u a * (z^2)^k
    have hr (k : ℕ) : |r k| ≤ 1 := by
      unfold r
      rw [abs_mul, abs_of_nonneg (pow_nonneg (sq_nonneg z) k)]
      exact (mul_le_of_le_one_right (abs_nonneg _)
        (pow_le_one₀ (sq_nonneg z) hz.le)).trans (abs_spinDot_le_one _ _)
    let X := fun k => meridian u w hu' (r k) (hr k)
    have he (k : ℕ) : F (X k) = F a := by
      induction k with
      | zero =>
        apply hu
        unfold X
        rw [meridian_self]
        simp [r]
      | succ k ih =>
        let b := spinDot v (X k)
        have hb : b = r k * z := by
          unfold b X z
          rw [meridian_dot hu' hv',spinDot_symm v u]
        let Y := meridian v w hv' b (abs_spinDot_le_one v (X k))
        refine (hu (X (k+1)) Y ?_).trans ((hv Y (X k) ?_).trans ih)
        · unfold X Y
          rw [meridian_self,meridian_dot hv' hu',hb]
          change r (k+1) = r k * z * z
          unfold r
          rw [pow_succ]
          ring
        · exact meridian_self _ _ _
    have hr0 : Tendsto r atTop (𝓝 0) := by
      simpa [r] using (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg z) hz).const_mul (spinDot u a)
    have hx : Tendsto X atTop (𝓝 w) := by
      apply tendsto_subtype_rng.mpr
      have hs := ((tendsto_const_nhds (x := (1:ℝ))).sub (hr0.pow 2)).sqrt
      simpa [X,meridian] using! (hr0.smul (tendsto_const_nhds (x := (u : Vec 3)))).add
        (hs.smul (tendsto_const_nhds (x := (w : Vec 3))))
    exact tendsto_nhds_unique (tendsto_const_nhds (x := F a))
      ((hc.tendsto w |>.comp hx).congr' (Eventually.of_forall he))
  exact (fixed s).trans (fixed t).symm

end XYHeisenberg.Axial
