-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.SampleDensity

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Classical
open scoped ENNReal
namespace XYHeisenberg.Sampling
variable {d n : ℕ}

open Axial

theorem sample_two (β : ℝ) (D : Finset (Site d)) (up : Bool) :
    Average.Law (prior2 D) (law2 β D up) (weight2 β D up)
      (boolMass D ^ 2 * base D (unitWeight β D up)) := by
  have ht := unit_cont β D up
  have hp : ∀ t, 0 < unitWeight β D up t := fun _ => density_pos ..
  unfold law2 prior2
  refine (weighted_law ht hp).chain (w := fun t b => weight2 β D up (t,b))
    (regular_base D) ((regular_coins D).next (regular_coins D)) ht hp
    (weight2_cont β D up) (pow_pos (mass_pos D) 2) ?_
  intro t
  cases up <;> exact signLaw_pair β (major 1 t) _ (minor 1 t) _


def signStage (β : ℝ) (D : Finset (Site d)) (up : Bool) (r t : D → ℝ) : Average (Signs3 D) :=
  (signedAvg β (onAxis r) (wall β D up)).next fun _ =>
    (signedAvg β (major (lengths r) t) (wall β D (!up))).next fun _ =>
      signedAvg β (minor (lengths r) t) 0

def triple (D : Finset (Site d)) : Average (Signs3 D) :=
  (coins D).next fun _ => (coins D).next fun _ => coins D

lemma signs_three (β : ℝ) (D : Finset (Site d)) (up : Bool) (r t : D → ℝ) :
    Average.Law (triple D) (signStage β D up r t) (fun p => weight3 β D up (r,t,p))
    (boolMass D ^ 2 * (boolMass D * componentZ β (onAxis r) (wall β D up)) *
      relativeWeight β D up r t) := by
  let a := componentZ β (onAxis r) (wall β D up)
  let m := major (lengths r) t
  let l := minor (lengths r) t
  let b := wall β D (!up)
  have hu := signLaw_pair β m b l 0
  have hC : Continuous (fun p : Signs2 D => componentW β m b p.1 * componentW β l 0 p.2) :=
    (componentW_cont β continuous_const continuous_const continuous_fst).mul
      (componentW_cont β continuous_const continuous_const continuous_snd)
  rw [show boolMass D ^ 2 * (boolMass D * a) * relativeWeight β D up r t =
      (boolMass D ^ 2 * (componentZ β m b * componentZ β l 0)) * (boolMass D * a) by
        change _ * (componentZ β m b * componentZ β l 0) = _
        ring]
  exact (signed_law β (onAxis r) (wall β D up)).independent hu (regular_coins D)
    ((regular_coins D).next (regular_coins D))
    (componentW_cont β continuous_const continuous_const continuous_id)
    (fun _ => Real.exp_pos _) hC


lemma intermediate_three (β : ℝ) (D : Finset (Site d)) (up : Bool) (r : D → ℝ) :
    Average.Law ((base D).next (fun _ => triple D))
      ((weightedDraw D (relativeWeight β D up r)).next (signStage β D up r))
      (fun p => weight3 β D up (r,p)) (boolMass D * heightWeight β D up r) := by
  have hc : Average.Regular (triple D) := (regular_coins D).next ((regular_coins D).next (regular_coins D))
  have hw : Continuous (relativeWeight β D up r) :=
    density_cont β true continuous_const continuous_const continuous_id
  have hv : ∀ t, 0 < relativeWeight β D up r t := fun _ => density_pos ..
  let a := componentZ β (onAxis r) (wall β D up)
  have he : boolMass D * heightWeight β D up r =
      (boolMass D ^ 2 * (boolMass D * a)) * base D (relativeWeight β D up r) := by
    rw [heightWeight,relative_norm]
    unfold a; ring
  rw [he]
  refine (weighted_law hw hv).chain (w := fun t b => weight3 β D up (r,t,b))
    (regular_base D) hc hw hv
    ((weight3_cont β D up).comp ((continuous_const (y := r)).prodMk continuous_id))
    (mul_pos (pow_pos (mass_pos D) 2) (mul_pos (mass_pos D) (componentZ_pos β (onAxis r) (wall β D up)))) ?_
  exact signs_three β D up r

theorem sample_three (β : ℝ) (D : Finset (Site d)) (up : Bool) :
    Average.Law (prior3 D) (law3 β D up) (weight3 β D up)
      (boolMass D * base D (heightWeight β D up)) := by
  have ht := height_cont β D up
  have hp := height_pos β D up
  have hc := (regular_coins D).next ((regular_coins D).next (regular_coins D))
  unfold law3 prior3
  refine (weighted_law ht hp).chain (w := fun r p => weight3 β D up (r,p))
    (regular_base D) ((regular_base D).next hc) ht hp
    (weight3_cont β D up) (mass_pos D) ?_
  exact intermediate_three β D up

end XYHeisenberg.Sampling
