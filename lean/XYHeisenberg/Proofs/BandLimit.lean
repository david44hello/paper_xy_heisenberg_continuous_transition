-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.SampleBands

/-! Stability of all absolute components along a common exhaustion. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Classical
open scoped ENNReal
namespace XYHeisenberg.Sampling
variable {d n : ℕ}

variable {β : ℝ} {D : Finset (Site d)}

def GoodPair (n : ℕ) (β : ℝ) (p : Pair d) :=
  Closes (radial n β) p.1 ∧
  (n = 3 → Closes (sqDraw β) (remainder (height 3 β p.1),p.2))

theorem good_pair [NeZero n] {μ : Measure (Config d n)}
    (H : State β μ) (ho : OrderedFirst n β d) :
    ∀ᵐ p ∂pairLaw d, GoodPair n β p := by
  have h₁ : ∀ᵐ p ∂pairLaw d, Closes (radial n β) p.1 :=
    Measure.quasiMeasurePreserving_fst.ae (radial_closes H ho)
  by_cases h : n = 3
  · subst n
    have hm : Measurable (fun u : Field d => remainder (height 3 β u)) :=
      remain_cont.measurable.comp (height_meas 3 β)
    have he : (CodingFKG.iidQuantiles d).map (fun u => remainder (height 3 β u)) =
        μ.map transverse := by
      rw [show (fun u : Field d => remainder (height 3 β u)) = remainder ∘ height 3 β from rfl,
        ← Measure.map_map remain_cont.measurable (height_meas 3 β),height_law H ho,
        Measure.map_map remain_cont.measurable (idContinuous_ampField _).measurable]
      congr 1
      ext s x
      simp [Function.comp_apply,remainder,ampField,spinDot_idBasisSpin,sqrtComp,transverse]
    have hmap := Measure.map_prod_map (CodingFKG.iidQuantiles d) (CodingFKG.iidQuantiles d)
      hm measurable_id
    rw [he,Measure.map_id] at hmap
    have ht := angular_closes H.axial
    rw [hmap] at ht
    filter_upwards [h₁,ae_of_ae_map (hm.prodMap measurable_id).aemeasurable ht] with p hp hk
    exact ⟨hp,fun _ => hk⟩
  · filter_upwards [h₁] with p hp
    exact ⟨hp,fun he => (h he).elim⟩

def target (β : ℝ) (i : Fin n) (p : Pair d) : Field d :=
  let r := height n β p.1
  let q := remainder r
  let b := result (sqDraw β) (q,p.2)
  if i.val = 0 then r else if n = 2 then q else
    if i.val = 1 then fun x => Real.sqrt (b x)
    else fun x => Real.sqrt (cap q x ^ 2 - b x)

lemma target_meas (β : ℝ) (i : Fin n) : Measurable (target (d := d) β i) := by
  have hr : Measurable (fun p : Pair d => height n β p.1) :=
    (height_meas n β).comp measurable_fst
  have hq := remain_cont.measurable.comp hr
  have hb := (meas_result (F := sqDraw (d := d) β)
    (fun D up => (cont_sq β D up).measurable)).comp (hq.prodMk measurable_snd)
  unfold target
  dsimp only
  split_ifs
  · exact hr
  · exact hq
  · exact measurable_pi_iff.mpr fun x => Real.continuous_sqrt.measurable.comp
      ((measurable_pi_apply x).comp hb)
  · exact measurable_pi_iff.mpr fun x => Real.continuous_sqrt.measurable.comp
      ((((continuous_clamp01.measurable.comp ((measurable_pi_apply x).comp hq))).pow_const 2).sub
        ((measurable_pi_apply x).comp hb))

lemma side_square (β : ℝ) (D : Finset (Site d)) (p : Pair d) (x : Site d) :
    sideB (short β D p) (azimuth β D p) x =
      Real.sqrt (cap (short β D p) x ^ 2 -
        angularSquare β D true (short β D p) p.2 x) := by
  let q := cap (short β D p) x
  let t := phi2Clamp (azimuth β D p x)
  have h : 0 ≤ q := clamp01_nonneg _
  have he : q^2 - (q*t)^2 = q^2 * (1 - t^2) := by ring
  change q * Real.sqrt (1 - t^2) = Real.sqrt (q^2 - (q*t)^2)
  rw [he,Real.sqrt_mul (sq_nonneg q),Real.sqrt_sq h]

theorem band_limit (hn : n = 2 ∨ n = 3) (hβ : 0 ≤ β) (ho : OrderedFirst n β d)
    {p : Pair d} (hp : GoodPair n β p)
    {L : ℕ → Finset (Site d)} (hL : Grows L) {a : ℕ → Pair d}
    (ha : Tendsto a atTop (𝓝 p)) (i : Fin n) :
    Tendsto (fun k => band β (L k) i (a k)) atTop (𝓝 (target β i p)) := by
  have hr : Tendsto (fun k => long n β (L k) (a k)) atTop (𝓝 (height n β p.1)) :=
    hp.1.tendsto (radial_cont n β) ho hL ((continuous_fst.tendsto p).comp ha) false
  have hq := (remain_cont.tendsto (height n β p.1)).comp hr
  by_cases hi : i.val = 0
  · simp only [band,target,hi,↓reduceIte]
    exact hr
  rcases hn with rfl | rfl
  · simp only [band,target,hi,↓reduceIte]
    exact hq
  have hb := angular_limit hβ (hp.2 rfl) hL (r := fun k => short β (L k) (a k)) hq ((continuous_snd.tendsto p).comp ha) true
  apply tendsto_pi_nhds.mpr
  intro x
  have hx := tendsto_pi_nhds.mp hb x
  by_cases hj : i.val = 1
  · simp only [band,target,hi,hj,show ¬ (3 : ℕ) = 2 by decide,↓reduceIte]
    refine (Real.continuous_sqrt.continuousAt.tendsto.comp hx).congr fun k => ?_
    exact Real.sqrt_sq (sideA_nn (short β (L k) (a k)) (azimuth β (L k) (a k)) x)
  · simp only [band,target,hi,hj,show ¬ (3 : ℕ) = 2 by decide,↓reduceIte,side_square]
    have hv := continuous_clamp01.continuousAt.tendsto.comp (tendsto_pi_nhds.mp hq x)
    exact Real.continuous_sqrt.continuousAt.tendsto.comp ((hv.pow 2).sub hx)

end XYHeisenberg.Sampling
