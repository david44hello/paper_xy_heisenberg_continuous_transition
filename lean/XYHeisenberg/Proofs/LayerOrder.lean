-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.LayerDerivative

/-! Three single-site comparisons for each sign partition function.
The values outside the volume represent aligned boundary amplitudes.
For a free boundary they are zero. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Classical
open scoped ENNReal
namespace XYHeisenberg.Sampling
variable {d n : ℕ}

variable {β a b : ℝ} {D L : Finset (Site d)} {x y : Site d}
  {r s c g : Site d → ℝ}

def fill (D : Finset (Site d)) (r c : Site d → ℝ) (x : Site d) :=
  if x ∈ D then r x else c x

lemma fill_mono (D : Finset (Site d)) (hrs : r ≤ s) (hcg : c ≤ g) :
    fill D r c ≤ fill D s g := by
  intro i
  by_cases hi : i ∈ D
  · simpa [fill,hi] using hrs i
  · simpa [fill,hi] using hcg i

lemma fill_nn (D : Finset (Site d)) (hr : 0 ≤ r) (hc : 0 ≤ c) :
    0 ≤ fill D r c := by
  intro i
  by_cases hi : i ∈ D
  · simpa [fill,hi] using hr i
  · simpa [fill,hi] using hc i

lemma upd_mono (hrs : r ≤ s) (x : Site d) (hab : a ≤ b) :
    Function.update r x a ≤ Function.update s x b := by
  intro i
  by_cases hi : i = x
  · subst i; simpa using hab
  · simpa [hi] using hrs i

lemma upd_nn (hr : 0 ≤ r) (x : Site d) (ha : 0 ≤ a) :
    0 ≤ Function.update r x a := by
  intro i
  by_cases hi : i = x
  · subst i; simpa using ha
  · simpa [hi] using hr i

lemma fill_update (hx : x ∈ D) (r c : Site d → ℝ) (t : ℝ) :
    Function.update (fill D r c) x t = fill D (Function.update r x t) c := by
  ext i
  by_cases hi : i = x
  · subst i; simp [fill,hx]
  · simp [fill,hi]

def levelZ (β : ℝ) (D : Finset (Site d)) (c r : Site d → ℝ) :=
  componentZ β (D.restrict r) (pins β D c)

lemma levelZ_pos (β : ℝ) (D : Finset (Site d)) (c r : Site d → ℝ) :
    0 < levelZ β D c r := componentZ_pos ..

lemma layer_fill (β : ℝ) (D : Finset (Site d)) (r c : Site d → ℝ) :
    layerZ β D (fill D r c) = levelZ β D c r := by
  unfold layerZ levelZ
  congr 1
  · ext i; simp [Finset.restrict,fill,i.2]
  · ext i
    exact congrArg (β * ·) (Finset.sum_congr rfl fun y hy => by
      simp [fill,(Finset.mem_sdiff.mp hy).2])

def atLevel (β : ℝ) (D : Finset (Site d)) (c r : Site d → ℝ) (x : Site d) (t : ℝ) :=
  levelZ β D c (Function.update r x t)

lemma at_pos (β : ℝ) (D : Finset (Site d)) (c r : Site d → ℝ) (x : Site d) (t : ℝ) :
    0 < atLevel β D c r x t := levelZ_pos ..

lemma at_mono (hβ : 0 ≤ β) (hr : 0 ≤ r) (hc : 0 ≤ c) (hrs : r ≤ s) (hcg : c ≤ g)
    (hx : x ∈ D) (ha : 0 ≤ a) (hab : a ≤ b) :
    atLevel β D c r x b * atLevel β D g s x a ≤
    atLevel β D c r x a * atLevel β D g s x b := by
  unfold atLevel
  simp_rw [← layer_fill, ← fill_update hx]
  exact layer_ratio hab hx hx fun t ht => force_mono hβ
    (upd_nn (fill_nn D hr hc) x (ha.trans ht.1)) (upd_mono (fill_mono D hrs hcg) x le_rfl) hx

lemma at_pinned (hβ : 0 ≤ β) (hr : 0 ≤ r) (hg : 0 ≤ g) (hrc : r ≤ c) (hgc : g ≤ c)
    (hDL : D ⊆ L) (hx : x ∈ D) (ha : 0 ≤ a) (hab : a ≤ b) :
    atLevel β L g r x b * atLevel β D c r x a ≤
    atLevel β L g r x a * atLevel β D c r x b := by
  have he : fill L r g ≤ fill D r c := by
    intro i
    by_cases hi : i ∈ D
    · simp [fill,hi,hDL hi]
    · by_cases hj : i ∈ L
      · simpa [fill,hi,hj] using hrc i
      · simpa [fill,hi,hj] using hgc i
  unfold atLevel
  simp_rw [← layer_fill, ← fill_update hx, ← fill_update (hDL hx)]
  refine layer_ratio hab (hDL hx) hx fun t ht => ?_
  have hn := upd_nn (fill_nn L hr hg) x (ha.trans ht.1)
  exact (force_pinned hβ hn hDL hx).trans (force_mono hβ hn (upd_mono he x le_rfl) hx)

lemma at_free (hβ : 0 ≤ β) (hr : 0 ≤ r) (hg : 0 ≤ g)
    (hDL : D ⊆ L) (hx : x ∈ D) (ha : 0 ≤ a) (hab : a ≤ b) :
    atLevel β D 0 r x b * atLevel β L g r x a ≤
    atLevel β D 0 r x a * atLevel β L g r x b := by
  unfold atLevel
  simp_rw [← layer_fill, ← fill_update hx, ← fill_update (hDL hx)]
  refine layer_ratio hab hx (hDL hx) fun t ht => ?_
  rw [fill_update hx, fill_update (hDL hx)]
  have hn := upd_nn hr x (ha.trans ht.1)
  exact (force_free hβ hn hDL hx).trans
    (force_mono hβ (cut_nn hn L) (fill_mono L le_rfl hg) (hDL hx))

end XYHeisenberg.Sampling
