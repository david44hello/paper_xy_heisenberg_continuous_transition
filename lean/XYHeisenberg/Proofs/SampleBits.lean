-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.JointSafe
public import XYHeisenberg.Proofs.BandMeasure
public import XYHeisenberg.Proofs.SampleComponents
import all XYHeisenberg.Proofs.LayerDerivative
import all XYHeisenberg.Proofs.Sec4EmbeddedIsing

/-! Relating sampled Cartesian signs to the sign specifications and their
almost-sure continuity along increasing boxes. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Classical
open scoped ENNReal
namespace XYHeisenberg.Sampling
variable {d n : ℕ}

open CodingFKG
variable {β : ℝ} {D : Finset (Site d)}

def actual (β : ℝ) (D : Finset (Site d)) (i : Fin n) (p : Pair d) :=
  fill D (band β D i p) (if selected i then 1 else 0)

lemma actual_nn (β : ℝ) (D : Finset (Site d)) (i : Fin n) (p : Pair d) :
    0 ≤ actual β D i p := by
  refine fill_nn _ (band_nn β D i p) ?_
  split
  · exact fun _ => zero_le_one
  · exact le_rfl

lemma actual_in (β : ℝ) (D : Finset (Site d)) (i : Fin n) (p : Pair d) :
    D.restrict (actual β D i p) = D.restrict (band β D i p) := by
  ext j; simp [Finset.restrict,actual,fill,j.2]

lemma actual_pin (β : ℝ) (D : Finset (Site d)) (i : Fin n) (p : Pair d) :
    pins β D (actual β D i p) = wall β D (selected i) := by
  rw [wall_zero_or_one]
  ext j
  exact congrArg (β * ·) (Finset.sum_congr rfl fun y hy => by
    simp [actual,fill,(Finset.mem_sdiff.mp hy).2])

lemma actual_weight (β : ℝ) (D : Finset (Site d)) (i : Fin n) (p : Pair d) :
    signWeight β (actual β D i p) D (fun _ => true) = bitWeight β D i p := by
  ext σ
  obtain ⟨h₁,h₂⟩ := layer_ising β D (actual β D i p)
  rw [signWeight,sum_touchingEdges_eq_isingEnergy,boundaryField_true,← h₁,← h₂,
    actual_pin,actual_in]
  rfl

lemma actual_bit (β : ℝ) (D : Finset (Site d)) (i : Fin n) (p : Five d)
    {x : Site d} (hx : x ∈ D) :
    bits β D i p x = signSample β (actual β D i p.1) D (fun _ => true) (noise i p.2) x := by
  rw [signSample_apply_of_mem _ _ _ _ _ hx,actual_weight]
  rfl

lemma actual_add (β : ℝ) (x : Site d) (k : ℕ) (i : Fin n) (l : SiteLabels d) :
    shiftField x (actual β (shiftedBox x k) i (labels l).1) =
      actual β (box k) i (labels (move x l)).1 := by
  ext y
  have he := congrFun (band_add β x k i (labels l).1) y
  simp only [actual,shiftField,fill,box_add,pair_move]
  rw [show band β (shiftedBox x k) i (labels l).1 (y+x) =
      band β (box k) i (splitMove x (labels l).1) y from he]
  split_ifs <;> rfl

lemma noise_add (x : Site d) (i : Fin n) (l : SiteLabels d) :
    shiftField x (noise i (labels l).2) = noise i (labels (move x l)).2 := by
  unfold noise
  split_ifs <;> rfl

lemma actual_moved (β : ℝ) (x : Site d) (k : ℕ) (i : Fin n) (l : SiteLabels d) :
    bits β (box k) i (labels (move x l)) 0 =
      signSample β (actual β (shiftedBox x k) i (labels l).1) (shiftedBox x k)
        (fun _ => true) (noise i (labels l).2) x := by
  have hx : (0 : Site d) ∈ box k := CodingSweep.mem_box_iff_linfNorm.mpr (by simp [linfNorm])
  have he := signSample_shiftedBox_apply β (actual β (shiftedBox x k) i (labels l).1)
    x k (fun _ => true) (noise i (labels l).2) 0
  rw [zero_add,actual_add,noise_add] at he
  rw [actual_bit _ _ _ _ hx,he]
  rfl

lemma actual_limit (hn : n = 2 ∨ n = 3) (hβ : 0 ≤ β) (ho : OrderedFirst n β d)
    {p : Pair d} (hp : GoodPair n β p)
    {L : ℕ → Finset (Site d)} (hL : Grows L) {a : ℕ → Pair d}
    (ha : Tendsto a atTop (𝓝 p)) (i : Fin n) :
    Tendsto (fun k => actual β (L k) i (a k)) atTop (𝓝 (target β i p)) := by
  apply tendsto_pi_nhds.mpr
  intro y
  refine (tendsto_pi_nhds.mp (band_limit hn hβ ho hp hL ha i) y).congr' ?_
  filter_upwards [hL {y}] with k hk
  simp [actual,fill,hk (Finset.mem_singleton_self y)]

lemma noise_agree {l : SiteLabels d} {a : ℕ → SiteLabels d} (h : Agrees l a) (i : Fin n)
    (x : Site d) : ∀ᶠ k in atTop, noise i (labels (a k)).2 x = noise i (labels l).2 x := by
  filter_upwards [h x] with k hk
  unfold noise
  split_ifs
  · exact congrFun hk 2
  · exact congrFun hk 3
  · exact congrFun hk 4

end XYHeisenberg.Sampling
