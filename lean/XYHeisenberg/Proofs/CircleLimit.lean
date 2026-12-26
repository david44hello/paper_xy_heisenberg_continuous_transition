-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.CircleOrder

/-! Convergence for the conditional amplitude. The inner boxes are held
fixed while both the lengths and the quantiles converge. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Classical
open scoped ENNReal
namespace XYHeisenberg.Sampling
variable {d n : ℕ}

open Axial
variable {β : ℝ} {μ : Measure (Config d 3)}
  {D : Finset (Site d)} {x : Site d} {q u : Site d → ℝ}

abbrev Field (d : ℕ) := Site d → ℝ

def Grows (L : ℕ → Finset (Site d)) := ∀ D : Finset (Site d), ∀ᶠ k in atTop, D ⊆ L k

lemma grows_box : Grows (d := d) box := fun D =>
  (eventually_ge_atTop (D.sup linfNorm)).mono fun _ h => CapsProof.subset_box_of_sup_linfNorm_le h

lemma grows_shift (x : Site d) {L : ℕ → ℕ} (h : Tendsto L atTop atTop) :
    Grows (fun k => shiftedBox x (L k)) := by
  intro D
  exact (eventually_all_finset D).mpr fun y _ =>
    (h.eventually (eventually_ge_atTop (linfNorm (y-x)))).mono fun _ hk =>
      CodingSweep.mem_shiftedBox_iff_linfNorm.mpr hk

def Closes {X : Type*} (F : Finset (Site d) → Bool → X → Field d) (p : X) :=
  ∀ x, ∃ a : ℝ, Tendsto (fun j => F (shiftedBox x j) false p x) atTop (𝓝 a) ∧
                 Tendsto (fun j => F (shiftedBox x j) true p x) atTop (𝓝 a)

def result {X : Type*} (F : Finset (Site d) → Bool → X → Field d) (p : X) (x : Site d) :=
  limUnder atTop (fun j => F (shiftedBox x j) true p x)

lemma meas_result {X : Type*} [MeasurableSpace X] {F : Finset (Site d) → Bool → X → Field d}
    (hm : ∀ D up, Measurable (F D up)) : Measurable (result F) := by
  apply measurable_pi_iff.mpr
  intro x
  exact (StronglyMeasurable.limUnder (l := atTop)
    (f := fun j p => F (shiftedBox x j) true p x) (fun j =>
      ((measurable_pi_apply x).comp (hm _ true)).stronglyMeasurable)).measurable

lemma Closes.tendsto {X : Type*} [TopologicalSpace X] {F : Finset (Site d) → Bool → X → Field d}
    {p : X} (hc : Closes F p) (hcont : ∀ D up, Continuous (F D up))
    (hb : ∀ (D L : Finset (Site d)), D ⊆ L → ∀ x ∈ D, ∀ up p,
      F D false p x ≤ F L up p x ∧ F L up p x ≤ F D true p x)
    {L : ℕ → Finset (Site d)} (hL : Grows L) {a : ℕ → X}
    (ha : Tendsto a atTop (𝓝 p)) (up : Bool) :
    Tendsto (fun k => F (L k) up (a k)) atTop (𝓝 (result F p)) := by
  apply tendsto_pi_nhds.mpr
  intro x
  obtain ⟨b,h₁,h₂⟩ := hc x
  have he : result F p x = b := h₂.limUnder_eq
  rw [he]
  exact between_limits _ (fun j k => F (shiftedBox x j) false (a k) x)
    (fun j k => F (shiftedBox x j) true (a k) x) _ _ h₁ h₂
    (fun j => (((continuous_apply x).comp (hcont _ false)).tendsto p).comp ha)
    (fun j => (((continuous_apply x).comp (hcont _ true)).tendsto p).comp ha)
    (fun j => (hL _).mono fun k hk => hb _ _ hk x (CodingSweep.self_mem_shiftedBox x j) up (a k))

def sqDraw (β : ℝ) (D : Finset (Site d)) (up : Bool) (p : Field d × Field d) :=
  angularSquare β D up p.1 p.2

lemma cont_sq (β : ℝ) (D : Finset (Site d)) (up : Bool) : Continuous (sqDraw β D up) :=
  continuous_pi fun x => square_cont β D up x

lemma transverse_cont : Continuous (transverse (d := d)) := by
  apply continuous_pi
  intro x
  unfold transverse
  simp_rw [← spinDot_idBasisSpin (0 : Fin 3)]
  exact Real.continuous_sqrt.comp
    (continuous_const.sub ((continuous_spinDot.comp
      (continuous_const.prodMk (continuous_apply x))).pow 2))

lemma prod_gap [IsProbabilityMeasure μ] (β : ℝ) (i : D) :
    (∫ p, sqDraw β D true p i.1 - sqDraw β D false p i.1
      ∂(μ.map transverse).prod (CodingFKG.iidQuantiles d)) =
    ∫ s, actualGap β i (transverse s) ∂μ := by
  let ν := (μ.map transverse).prod (CodingFKG.iidQuantiles d)
  let f := fun p => sqDraw β D true p i.1 - sqDraw β D false p i.1
  have hi : Integrable f ν := by
    have hm : Continuous f := (square_cont β D true i.1).sub (square_cont β D false i.1)
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_le]
    have h := square_bounds β D true p.1 p.2 i.1
    have h' := square_bounds β D false p.1 p.2 i.1
    unfold f sqDraw
    constructor <;> linarith
  rw [integral_prod f hi, ← integral_map transverse_cont.measurable.aemeasurable
    (gap_measurable β i).aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall fun q => conditional_gap β i q)

theorem angular_closes (H : Reference β μ) :
    ∀ᵐ p ∂(μ.map transverse).prod (CodingFKG.iidQuantiles d), Closes (sqDraw β) p := by
  have : IsProbabilityMeasure μ := H.gibbs.1
  have : IsProbabilityMeasure (μ.map transverse) := idIsProb_map transverse_cont.measurable
  refine ae_all_iff.mpr fun x => ?_
  let D := shiftedBox x
  have hx : ∀ j, x ∈ D j := CodingSweep.self_mem_shiftedBox x
  refine close_brackets (fun j p => sqDraw β (D j) false p x)
    (fun j p => sqDraw β (D j) true p x)
    (fun j => (square_cont ..).measurable) (fun j => (square_cont ..).measurable)
    (fun p j k h => (square_nested H.hβ.le p.1 p.2 (CodingSweep.shiftedBox_mono x h)
      (hx j) false).1)
    (fun p j k h => (square_nested H.hβ.le p.1 p.2 (CodingSweep.shiftedBox_mono x h)
      (hx j) true).2)
    (fun j p => ⟨(square_bounds ..).1,
      (square_nested H.hβ.le p.1 p.2 (le_refl (D j)) (hx j) true).1,(square_bounds ..).2⟩) ?_
  have hlim := actual_gap_limit H x D hx (isLatticeCube_shiftedBox x)
    (fun R => grows_shift x tendsto_id (box R))
  exact hlim.congr (fun j => (prod_gap (μ := μ) β (⟨x,hx j⟩ : D j)).symm)

theorem angular_limit (hβ : 0 ≤ β) (hc : Closes (sqDraw β) (q,u))
    {L : ℕ → Finset (Site d)} (hL : Grows L) {r v : ℕ → Field d}
    (hr : Tendsto r atTop (𝓝 q)) (hv : Tendsto v atTop (𝓝 u)) (up : Bool) :
    Tendsto (fun k => angularSquare β (L k) up (r k) (v k)) atTop
      (𝓝 (result (sqDraw β) (q,u))) :=
  hc.tendsto (cont_sq β) (fun _ _ h _ hx b p => square_nested hβ p.1 p.2 h hx b)
    hL (hr.prodMk_nhds hv) up

end XYHeisenberg.Sampling
