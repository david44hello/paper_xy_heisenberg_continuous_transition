-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.SampleAverage

/-! Densities in the two and three component constructions with fixed
first-axis or second-axis boundary. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Classical
open scoped ENNReal
namespace XYHeisenberg.Sampling
variable {d n : ℕ}

open Axial
variable {D : Finset (Site d)}

def wall (β : ℝ) (D : Finset (Site d)) (active : Bool) : D → ℝ :=
  if active then pins β D 1 else 0

def unitWeight (β : ℝ) (D : Finset (Site d)) (up : Bool) (t : D → ℝ) :=
  density β 1 (pins β D 1) up t

def onAxis (r : D → ℝ) (i : D) := clamp01 (r i)

def planarPart (β : ℝ) (D : Finset (Site d)) (up : Bool) (r : D → ℝ) :=
  planarZ (internalEdgesSub D) (fun e => β * edgeValProd (lengths r) e)
    (fun i => wall β D (!up) i * lengths r i) 0

def heightWeight (β : ℝ) (D : Finset (Site d)) (up : Bool) (r : D → ℝ) :=
  componentZ β (onAxis r) (wall β D up) * planarPart β D up r

def relativeWeight (β : ℝ) (D : Finset (Site d)) (up : Bool) (r : D → ℝ) :=
  density β (lengths r) (wall β D (!up)) true

lemma onAxis_cont (D : Finset (Site d)) : Continuous (onAxis (D := D)) :=
  continuous_pi fun i => continuous_clamp01.comp (continuous_apply i)
lemma leg_cont (D : Finset (Site d)) : Continuous (lengths (D := D)) :=
  continuous_pi fun i => Real.continuous_sqrt.comp (continuous_const.sub
    ((continuous_clamp01.comp (continuous_apply i)).pow 2))

lemma relative_cont (β : ℝ) (D : Finset (Site d)) (up : Bool) :
    Continuous (Function.uncurry (relativeWeight β D up)) :=
  density_cont β true ((leg_cont D).comp continuous_fst) continuous_const continuous_snd

lemma relative_norm (β : ℝ) (D : Finset (Site d)) (up : Bool) (r : D → ℝ) :
    planarPart β D up r = boolMass D ^ 2 * base D (relativeWeight β D up r) := by
  let b := wall β D (!up)
  let W := fun s => Real.exp (circleEnergy β (lengths r) b true s)
  have hc : Continuous W := Real.continuous_exp.comp (circleEnergy_cont ..)
  have h := integrated_circle β (lengths r) b true (continuous_const (y := (1:ℝ)))
    (fun _ => 1) (fun _ _ _ => rfl)
  simp only [mul_one] at h
  refine Eq.trans ?_ h
  rw [asCircle_law hc]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  dsimp only [W]
  unfold circleEnergy planarEnergy
  congr 2
  · refine Finset.sum_congr rfl fun e _ => Sym2.ind (fun i j => ?_) e
    have he := spinDot_idCircleSpin (θ i) (θ j)
    rw [idSpinDot_two] at he
    exact congrArg (β * (lengths r i * lengths r j) * ·) he.symm
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.zero_apply,sub_zero]; rfl

lemma height_cont (β : ℝ) (D : Finset (Site d)) (up : Bool) :
    Continuous (heightWeight β D up) := by
  unfold heightWeight
  simp_rw [relative_norm]
  exact (componentZ_cont β (onAxis_cont D) continuous_const).mul
    (continuous_const.mul ((regular_base D).cont (relative_cont β D up)))

lemma height_pos (β : ℝ) (D : Finset (Site d)) (up : Bool) (r : D → ℝ) :
    0 < heightWeight β D up r :=
  mul_pos (componentZ_pos ..) (planarZ_pos_all _ _ _ _)

lemma unit_cont (β : ℝ) (D : Finset (Site d)) (up : Bool) :
    Continuous (unitWeight β D up) :=
  density_cont β up continuous_const continuous_const continuous_id

lemma mass_pos (D : Finset (Site d)) : 0 < boolMass D := by unfold boolMass; positivity

abbrev Signs2 (D : Finset (Site d)) := (D → Bool) × (D → Bool)
abbrev Signs3 (D : Finset (Site d)) := (D → Bool) × Signs2 D
abbrev Data2 (D : Finset (Site d)) := (D → ℝ) × Signs2 D
abbrev Data3 (D : Finset (Site d)) := (D → ℝ) × (D → ℝ) × Signs3 D

def prior2 (D : Finset (Site d)) : Average (Data2 D) :=
  (base D).next fun _ => (coins D).next fun _ => coins D
def prior3 (D : Finset (Site d)) : Average (Data3 D) :=
  (base D).next fun _ => (base D).next fun _ =>
    (coins D).next fun _ => (coins D).next fun _ => coins D

def law2 (β : ℝ) (D : Finset (Site d)) (up : Bool) : Average (Data2 D) :=
  (weightedDraw D (unitWeight β D up)).next fun t =>
    (signedAvg β (major 1 t) (wall β D up)).next fun _ =>
      signedAvg β (minor 1 t) (wall β D (!up))

def law3 (β : ℝ) (D : Finset (Site d)) (up : Bool) : Average (Data3 D) :=
  (weightedDraw D (heightWeight β D up)).next fun r =>
    (weightedDraw D (relativeWeight β D up r)).next fun t =>
      (signedAvg β (onAxis r) (wall β D up)).next fun _ =>
        (signedAvg β (major (lengths r) t) (wall β D (!up))).next fun _ =>
          signedAvg β (minor (lengths r) t) 0

def weight2 (β : ℝ) (D : Finset (Site d)) (up : Bool) (p : Data2 D) :=
  componentW β (major 1 p.1) (wall β D up) p.2.1 *
    componentW β (minor 1 p.1) (wall β D (!up)) p.2.2

def weight3 (β : ℝ) (D : Finset (Site d)) (up : Bool) (p : Data3 D) :=
  componentW β (onAxis p.1) (wall β D up) p.2.2.1 *
    (componentW β (major (lengths p.1) p.2.1) (wall β D (!up)) p.2.2.2.1 *
      componentW β (minor (lengths p.1) p.2.1) 0 p.2.2.2.2)

lemma major_cont {X : Type} [TopologicalSpace X] {q t : X → D → ℝ}
    (hq : Continuous q) (ht : Continuous t) : Continuous (fun x => major (q x) (t x)) :=
  continuous_pi fun i => ((continuous_apply i).comp hq).mul
    (continuous_phi2Clamp.comp ((continuous_apply i).comp ht))

lemma minor_cont {X : Type} [TopologicalSpace X] {q t : X → D → ℝ}
    (hq : Continuous q) (ht : Continuous t) : Continuous (fun x => minor (q x) (t x)) :=
  continuous_pi fun i => ((continuous_apply i).comp hq).mul
    (Real.continuous_sqrt.comp (continuous_const.sub
      ((continuous_phi2Clamp.comp ((continuous_apply i).comp ht)).pow 2)))

lemma weight2_cont (β : ℝ) (D : Finset (Site d)) (up : Bool) : Continuous (weight2 β D up) :=
  (componentW_cont β (major_cont continuous_const continuous_fst) continuous_const
    (continuous_fst.comp continuous_snd)).mul
  (componentW_cont β (minor_cont continuous_const continuous_fst) continuous_const
    (continuous_snd.comp continuous_snd))

lemma weight3_cont (β : ℝ) (D : Finset (Site d)) (up : Bool) : Continuous (weight3 β D up) := by
  have hq : Continuous (fun p : Data3 D => lengths p.1) := (leg_cont D).comp continuous_fst
  have ht : Continuous (fun p : Data3 D => p.2.1) := continuous_fst.comp continuous_snd
  have hb : Continuous (fun p : Data3 D => p.2.2) := continuous_snd.comp continuous_snd
  have hc := continuous_snd.comp hb
  exact (componentW_cont β ((onAxis_cont D).comp continuous_fst) continuous_const
    (continuous_fst.comp hb)).mul
    ((componentW_cont β (major_cont hq ht) continuous_const (continuous_fst.comp hc)).mul
    (componentW_cont β (minor_cont hq ht) continuous_const (continuous_snd.comp hc)))

end XYHeisenberg.Sampling
