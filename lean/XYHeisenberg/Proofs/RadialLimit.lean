-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.RadialLaw

/-! Coalescence of the first amplitude brackets and the limiting length law. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Classical
open scoped ENNReal
namespace XYHeisenberg.Sampling
variable {d n : ℕ}

variable {β : ℝ} {D : Finset (Site d)}

def OrderedFirst (n : ℕ) (β : ℝ) (d : ℕ) :=
  ∀ (D L : Finset (Site d)), D ⊆ L → ∀ x ∈ D, ∀ up u,
    radial n β D false u x ≤ radial n β L up u x ∧
    radial n β L up u x ≤ radial n β D true u x

lemma wall_zero_or_one (β : ℝ) (D : Finset (Site d)) (up : Bool) :
    wall β D up = pins β D (if up then 1 else 0) := by
  cases up
  · ext i; simp [wall,pins]
  · rfl

lemma unit_eq (β : ℝ) (D : Finset (Site d)) (up : Bool) (u : Field d) :
    unitWeight β D up (D.restrict u) = angularWeight β D up 1 u := by
  have hb : boundedField D 1 = 1 := by ext; simp [boundedField,clamp01]
  have ho : outside β D 1 = pins β D 1 := by ext; simp [outside,pins,clamp01]
  rw [angularWeight,angularDensity,hb,ho]; rfl

lemma radial_two (β : ℝ) (D : Finset (Site d)) (up : Bool) (u : Field d) (x : Site d) :
    radial 2 β D up u x = phi2Clamp (angularDraw β D up 1 u x) := by
  have he : (fun t => axialWeight 2 β D up (D.restrict t)) = angularWeight β D up 1 :=
    funext (unit_eq β D up)
  rw [radial,axialRaw,he]; rfl

lemma ordered_two (hβ : 0 ≤ β) : OrderedFirst 2 β d := by
  intro D L hDL x hx up u
  obtain ⟨hl,hu⟩ := angular_nested hβ 1 u hDL hx up
  simp only [radial_two]
  exact ⟨monotone_phi2Clamp hl,monotone_phi2Clamp hu⟩

lemma height_eq (β : ℝ) (D : Finset (Site d)) (up : Bool) (u : Field d) :
    heightWeight β D up (D.restrict u) =
      levelZ β D (if up then 1 else 0) (cap u) *
      planarLevel β D (if !up then 1 else 0) (fun y => sqrtComp (cap u y)) := by
  unfold heightWeight planarPart
  simp_rw [wall_zero_or_one]
  rfl

lemma axial_add (n : ℕ) (β : ℝ) (z : Site d) (k : ℕ) (up : Bool) (u : Field d) :
    CodingFKG.shiftField z (axialRaw n β (shiftedBox z k) up u) =
      axialRaw n β (box k) up (CodingFKG.shiftField z u) := by
  refine CodingFKG.cubeSeqSample_shiftedBox z k _ _ (fun t => ?_) _
  dsimp only [axialWeight]
  split
  · rw [unit_eq, unit_eq, angular_add]; rfl
  · rw [height_eq,height_eq,levelZ_add,planarLevel_add]
    cases up <;> rfl

lemma radial_add (n : ℕ) (β : ℝ) (z : Site d) (k : ℕ) (up : Bool) (u : Field d) :
    CodingFKG.shiftField z (radial n β (shiftedBox z k) up u) =
      radial n β (box k) up (CodingFKG.shiftField z u) := by
  ext x
  exact congrArg (readAmp n) (congrFun (axial_add n β z k up u) x)

variable [NeZero n] {μ : Measure (Config d n)}

lemma radial_integrable (n : ℕ) (β : ℝ) (D : Finset (Site d)) (up : Bool) (x : Site d) :
    Integrable (fun u => radial n β D up u x) (CodingFKG.iidQuantiles d) := by
  refine Integrable.of_bound ((continuous_apply x).comp
    (radial_cont n β D up)).aestronglyMeasurable 1 (Eventually.of_forall fun u => ?_)
  have h := read_mem n (axialRaw n β D up u x)
  change ‖readAmp n _‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg h.1]
  exact h.2

lemma radial_mean (H : State β μ) (up : Bool) (x : Site d) :
    Tendsto (fun j => ∫ u, radial n β (shiftedBox x j) up u x ∂CodingFKG.iidQuantiles d)
      atTop (𝓝 (∫ s, ampField (idBasisSpin 0) s x ∂μ)) := by
  let i : ({x} : Finset (Site d)) := ⟨x,Finset.mem_singleton_self _⟩
  exact H.field_tendsto (polarWall n up) 0 (grows_shift x tendsto_id) (isLatticeCube_shiftedBox x)
    (F := fun j => radial n β (shiftedBox x j) up)
    (fun j => radial_law H.hn β _ up) {x} (fun p => p i) (continuous_apply i)

theorem radial_closes (H : State β μ) (ho : OrderedFirst n β d) :
    ∀ᵐ u ∂CodingFKG.iidQuantiles d, Closes (radial n β) u := by
  refine ae_all_iff.mpr fun x => ?_
  let D := shiftedBox x
  have hx := CodingSweep.self_mem_shiftedBox x
  refine close_brackets (fun j u => radial n β (D j) false u x)
    (fun j u => radial n β (D j) true u x)
    (fun j => ((continuous_apply x).comp (radial_cont n β _ false)).measurable)
    (fun j => ((continuous_apply x).comp (radial_cont n β _ true)).measurable)
    (fun u j k h => (ho _ _ (CodingSweep.shiftedBox_mono x h) _ (hx j) false u).1)
    (fun u j k h => (ho _ _ (CodingSweep.shiftedBox_mono x h) _ (hx j) true u).2)
    (fun j u => ⟨(read_mem n _).1,(ho _ _ (le_refl (D j)) _ (hx j) true u).1,
      (read_mem n _).2⟩) ?_
  have ht := (radial_mean H true x).sub (radial_mean H false x)
  rw [sub_self] at ht
  refine ht.congr fun j => ?_
  exact (integral_sub (radial_integrable n β (D j) true x)
    (radial_integrable n β (D j) false x)).symm

def height (n : ℕ) (β : ℝ) (u : Field d) := result (radial n β) u

lemma height_meas (n : ℕ) (β : ℝ) : Measurable (height (d := d) n β) :=
  meas_result (fun D up => (radial_cont n β D up).measurable)

theorem height_law (H : State β μ) (ho : OrderedFirst n β d) :
    (CodingFKG.iidQuantiles d).map (height n β) = μ.map (ampField (idBasisSpin 0)) := by
  refine H.field_map (polarWall n false) 0 (F := fun j => radial n β (box j) false)
    (fun j => (radial_cont ..).measurable) (height_meas n β) ?_
    (fun j => radial_law H.hn β (box j) false)
  filter_upwards [radial_closes H ho] with u hu
  exact hu.tendsto (radial_cont n β) ho grows_box tendsto_const_nhds false

end XYHeisenberg.Sampling
