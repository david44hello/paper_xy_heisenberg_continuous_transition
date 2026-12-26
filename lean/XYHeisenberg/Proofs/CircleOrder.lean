-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.LayerOrder

/-! Likelihood order for the conditional angular density.  The complementary
amplitude reverses both the site order and the order of the boundary. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Classical
open scoped ENNReal
namespace XYHeisenberg.Sampling
variable {d n : ℕ}

variable {β a b : ℝ} {D L : Finset (Site d)} {x y : Site d}
  {q u v : Site d → ℝ}

def cap (q : Site d → ℝ) (x : Site d) := clamp01 (q x)
def firstSide (q : Site d → ℝ) (x : Site d) (a : ℝ) := cap q x * phi2Clamp a
def otherSide (q : Site d → ℝ) (x : Site d) (a : ℝ) :=
  cap q x * sqrtComp (phi2Clamp a)

def sideA (q u : Site d → ℝ) (x : Site d) := firstSide q x (u x)
def sideB (q u : Site d → ℝ) (x : Site d) := otherSide q x (u x)

lemma cap_nn (q : Site d → ℝ) : 0 ≤ cap q := fun _ => clamp01_nonneg _
lemma firstSide_nn (q : Site d → ℝ) (x : Site d) (a : ℝ) : 0 ≤ firstSide q x a :=
  mul_nonneg (clamp01_nonneg _) (phi2Clamp_mem_Icc a).1
lemma otherSide_nn (q : Site d → ℝ) (x : Site d) (a : ℝ) : 0 ≤ otherSide q x a :=
  mul_nonneg (clamp01_nonneg _) (Real.sqrt_nonneg _)

lemma firstSide_mono (q : Site d → ℝ) (x : Site d) (hab : a ≤ b) :
    firstSide q x a ≤ firstSide q x b :=
  mul_le_mul_of_nonneg_left (monotone_phi2Clamp hab) (clamp01_nonneg _)
lemma otherSide_anti (q : Site d → ℝ) (x : Site d) (hab : a ≤ b) :
    otherSide q x b ≤ otherSide q x a :=
  mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sub_le_sub_left
    (pow_le_pow_left₀ (phi2Clamp_mem_Icc _).1 (monotone_phi2Clamp hab) 2) _))
    (clamp01_nonneg _)

lemma sideA_nn (q u : Site d → ℝ) : 0 ≤ sideA q u := fun i => firstSide_nn q i _
lemma sideB_nn (q u : Site d → ℝ) : 0 ≤ sideB q u := fun i => otherSide_nn q i _
lemma sideA_le (q u : Site d → ℝ) : sideA q u ≤ cap q := fun i =>
  mul_le_of_le_one_right (clamp01_nonneg _) (phi2Clamp_mem_Icc _).2
lemma sideB_le (q u : Site d → ℝ) : sideB q u ≤ cap q := fun i =>
  mul_le_of_le_one_right (clamp01_nonneg _) (Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _)))

lemma angular_factors (β : ℝ) (D : Finset (Site d)) (up : Bool) (q u : Site d → ℝ) :
    angularWeight β D up q u = levelZ β D (if up then cap q else 0) (sideA q u) *
      levelZ β D (if up then 0 else cap q) (sideB q u) := by
  have hz : pins β D 0 = 0 := by ext i; simp [pins]
  cases up <;> simp only [angularWeight, angularDensity, density, levelZ, Bool.false_eq_true,
    ↓reduceIte, hz] <;> rfl

lemma angular_at (β : ℝ) (D : Finset (Site d)) (up : Bool) (q u : Site d → ℝ)
    (x : Site d) (a : ℝ) :
    angularWeight β D up q (Function.update u x a) =
      atLevel β D (if up then cap q else 0) (sideA q u) x (firstSide q x a) *
      atLevel β D (if up then 0 else cap q) (sideB q u) x (otherSide q x a) := by
  have hA : sideA q (Function.update u x a) =
      Function.update (sideA q u) x (firstSide q x a) := by
    ext i; by_cases h : i = x <;> simp [sideA,h]
  have hB : sideB q (Function.update u x a) =
      Function.update (sideB q u) x (otherSide q x a) := by
    ext i; by_cases h : i = x <;> simp [sideB,h]
  rw [angular_factors,hA,hB]; rfl

lemma angular_step (hβ : 0 ≤ β) (q : Site d → ℝ) (huv : u ≤ v) (hx : x ∈ D)
    (hab : a ≤ b) (up : Bool) :
    angularWeight β D up q (Function.update u x b) * angularWeight β D up q (Function.update v x a) ≤
    angularWeight β D up q (Function.update u x a) * angularWeight β D up q (Function.update v x b) := by
  have ha : sideA q u ≤ sideA q v := fun i => firstSide_mono q i (huv i)
  have hb : sideB q v ≤ sideB q u := fun i => otherSide_anti q i (huv i)
  have hc : 0 ≤ (if up then cap q else 0) := by split; exacts [cap_nn _,le_rfl]
  have hg : 0 ≤ (if up then 0 else cap q) := by split; exacts [le_rfl,cap_nn _]
  have h₁ := at_mono hβ (sideA_nn _ _) hc ha le_rfl hx (firstSide_nn ..) (firstSide_mono q x hab)
  have h₂ := at_mono hβ (sideB_nn _ _) hg hb le_rfl hx (otherSide_nn ..) (otherSide_anti q x hab)
  simp only [angular_at]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (atLevel _ _ _ _ _ (firstSide _ _ a))]
  exact mul_le_mul h₁ (by simpa only [mul_comm] using h₂)
    (mul_nonneg (at_pos ..).le (at_pos ..).le) (mul_nonneg (at_pos ..).le (at_pos ..).le)

lemma angular_lattice (hβ : 0 ≤ β) (D : Finset (Site d)) (up : Bool) (q u₀ : Site d → ℝ)
    (_ : CodingFKG.InUnitBoxOn D u₀) :
    CodingFKG.LogSupermodOn D (angularWeight β D up q) u₀ := by
  intro u _ _ x _ y hy _ a b c g _ _ _ _ hab hcg
  exact angular_step hβ q (upd_mono (le_refl u) x hab) hy hcg up

lemma angular_pinned (hβ : 0 ≤ β) (q u : Site d → ℝ) (hDL : D ⊆ L) (hx : x ∈ D)
    (hab : a ≤ b) (up : Bool) :
    angularWeight β L up q (Function.update u x b) * angularWeight β D true q (Function.update u x a) ≤
    angularWeight β L up q (Function.update u x a) * angularWeight β D true q (Function.update u x b) := by
  have hc : 0 ≤ (if up then cap q else 0) := by split; exacts [cap_nn _,le_rfl]
  have hc' : (if up then cap q else 0) ≤ cap q := by split; exacts [le_rfl,cap_nn _]
  have hg : 0 ≤ (if up then 0 else cap q) := by split; exacts [le_rfl,cap_nn _]
  have h₁ := at_pinned hβ (sideA_nn q u) hc (sideA_le q u) hc' hDL hx
    (firstSide_nn ..) (firstSide_mono q x hab)
  have h₂ := at_free hβ (sideB_nn q u) hg hDL hx (otherSide_nn ..) (otherSide_anti q x hab)
  simp only [angular_at, ↓reduceIte]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (atLevel _ _ _ _ _ (firstSide _ _ a))]
  exact mul_le_mul h₁ (by simpa only [mul_comm] using h₂)
    (mul_nonneg (at_pos ..).le (at_pos ..).le) (mul_nonneg (at_pos ..).le (at_pos ..).le)

lemma angular_free (hβ : 0 ≤ β) (q u : Site d → ℝ) (hDL : D ⊆ L) (hx : x ∈ D)
    (hab : a ≤ b) (up : Bool) :
    angularWeight β D false q (Function.update u x b) * angularWeight β L up q (Function.update u x a) ≤
    angularWeight β D false q (Function.update u x a) * angularWeight β L up q (Function.update u x b) := by
  have hc : 0 ≤ (if up then cap q else 0) := by split; exacts [cap_nn _,le_rfl]
  have hg : 0 ≤ (if up then 0 else cap q) := by split; exacts [le_rfl,cap_nn _]
  have hg' : (if up then 0 else cap q) ≤ cap q := by split; exacts [cap_nn _,le_rfl]
  have h₁ := at_free hβ (sideA_nn q u) hc hDL hx (firstSide_nn ..) (firstSide_mono q x hab)
  have h₂ := at_pinned hβ (sideB_nn q u) hg (sideB_le q u) hg' hDL hx
    (otherSide_nn ..) (otherSide_anti q x hab)
  simp only [angular_at,Bool.false_eq_true, ↓reduceIte]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (atLevel _ _ _ _ _ (firstSide _ _ a))]
  exact mul_le_mul h₁ (by simpa only [mul_comm] using h₂)
    (mul_nonneg (at_pos ..).le (at_pos ..).le) (mul_nonneg (at_pos ..).le (at_pos ..).le)

lemma angular_cont (β : ℝ) (D : Finset (Site d)) (up : Bool) (q : Site d → ℝ) :
    Continuous (angularWeight β D up q) :=
  (angularDensity_cont β D up q).comp
    (show Continuous (D.restrict : (Site d → ℝ) → D → ℝ) from
      continuous_pi fun j => continuous_apply j.1)

lemma angular_dep (β : ℝ) (D : Finset (Site d)) (up : Bool) (q u v : Site d → ℝ)
    (h : ∀ x ∈ D, u x = v x) : angularWeight β D up q u = angularWeight β D up q v :=
  congrArg (angularDensity β D up q) (funext fun i : D => h _ i.2)

lemma angular_nested (hβ : 0 ≤ β) (q u : Site d → ℝ) (hDL : D ⊆ L)
    (hx : x ∈ D) (up : Bool) :
    angularDraw β D false q u x ≤ angularDraw β L up q u x ∧
    angularDraw β L up q u x ≤ angularDraw β D true q u x := by
  constructor
  · exact CodingFKG.cubeSeqSample_ge_of_subset_ratio hDL
      (angular_cont β D false q) (angular_cont β L up q)
      (fun _ => density_pos ..) (fun _ => density_pos ..)
      (angular_dep β D _ q) (angular_lattice hβ D false q)
      (fun t _ _ hi _ _ _ _ hab => angular_free hβ q t hDL hi hab up) u x hx
  · exact CodingFKG.cubeSeqSample_le_of_subset_ratio hDL
      (angular_cont β D true q) (angular_cont β L up q)
      (fun _ => density_pos ..) (fun _ => density_pos ..)
      (angular_dep β D _ q) (angular_lattice hβ D true q)
      (fun t _ _ hi _ _ _ _ hab => angular_pinned hβ q t hDL hi hab up) u x hx

lemma square_nested (hβ : 0 ≤ β) (q u : Site d → ℝ) (hDL : D ⊆ L)
    (hx : x ∈ D) (up : Bool) :
    angularSquare β D false q u x ≤ angularSquare β L up q u x ∧
    angularSquare β L up q u x ≤ angularSquare β D true q u x := by
  obtain ⟨h₁,h₂⟩ := angular_nested hβ q u hDL hx up
  exact ⟨pow_le_pow_left₀ (firstSide_nn ..) (firstSide_mono q x h₁) 2,
    pow_le_pow_left₀ (firstSide_nn ..) (firstSide_mono q x h₂) 2⟩

end XYHeisenberg.Sampling
