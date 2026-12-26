-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.IdentifySpinFactor
public import XYHeisenberg.Proofs.Caps

/-! The planar comparison used in the three-component identification.
The comparison function is defined on all real fields, by clipping each
length to [0,1], so the transverse inequality applies to it directly. -/

@[expose] public section
noncomputable section
open MeasureTheory Classical Filter Topology
open scoped ENNReal
namespace XYHeisenberg.Axial

variable {d : ℕ} {β : ℝ} {D : Finset (Site d)}

def bond (β : ℝ) (q : D → ℝ) (e : Sym2 D) : ℝ :=
  β * edgeValProd (fun i => clamp01 (q i)) e

def pin (β : ℝ) (q : D → ℝ) (i : D) : ℝ :=
  β * ((nnNeighbors i.1 \ D).card : ℝ) * clamp01 (q i)

def phase (k : D → ℤ) (θ : D → ℝ) : ℝ := ∑ i, (k i : ℝ) * θ i

def response (β : ℝ) (k : D → ℤ) (q : D → ℝ) : ℝ :=
  planarExpect (internalEdgesSub D) (bond β q) (pin β q) 0
    (fun θ => Real.cos (phase k θ))

lemma bond_nonneg (hβ : 0 ≤ β) (q : D → ℝ) (e : Sym2 D) : 0 ≤ bond β q e :=
  mul_nonneg hβ (CapsProof.edgeValProd_nonneg _ (fun _ => clamp01_nonneg _) e)

lemma pin_nonneg (hβ : 0 ≤ β) (q : D → ℝ) (i : D) : 0 ≤ pin β q i :=
  mul_nonneg (mul_nonneg hβ (Nat.cast_nonneg _)) (clamp01_nonneg _)

lemma response_nonneg (hβ : 0 ≤ β) (k : D → ℤ) (q : D → ℝ) : 0 ≤ response β k q :=
  planar_cos_mean_nonneg _ _ _ (fun e _ => bond_nonneg hβ q e) (pin_nonneg hβ q) k

lemma response_mono (hβ : 0 ≤ β) (k : D → ℤ) : Monotone (response β k) := by
  intro q r h
  apply planar_cos_mono_coupling_field _ _ _ _ _ (fun e _ => bond_nonneg hβ q e) _
    (pin_nonneg hβ q) _ k
  · intro e _
    refine mul_le_mul_of_nonneg_left ?_ hβ
    induction e using Sym2.inductionOn with
    | _ i j =>
      exact mul_le_mul (monotone_clamp01 (h i)) (monotone_clamp01 (h j))
        (clamp01_nonneg _) (clamp01_nonneg _)
  · intro i
    exact mul_le_mul_of_nonneg_left (monotone_clamp01 (h i)) (mul_nonneg hβ (Nat.cast_nonneg _))

lemma continuous_bond (β : ℝ) (e : Sym2 D) : Continuous (fun q : D → ℝ => bond β q e) := by
  induction e using Sym2.inductionOn with
  | _ i j => exact continuous_const.mul ((continuous_clamp01.comp (continuous_apply i)).mul
      (continuous_clamp01.comp (continuous_apply j)))

lemma continuous_pin (β : ℝ) (i : D) : Continuous (fun q : D → ℝ => pin β q i) :=
  continuous_const.mul (continuous_clamp01.comp (continuous_apply i))

lemma continuous_phase (k : D → ℤ) : Continuous (phase k) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)

lemma continuous_weight (β : ℝ) (D : Finset (Site d)) {g : (D → ℝ) → ℝ}
    (hg : Continuous g) (hb : ∀ θ, |g θ| ≤ 1) :
    Continuous (fun q : D → ℝ => ∫ θ, Real.exp
      (planarEnergy (internalEdgesSub D) (bond β q) (pin β q) 0 θ) * g θ ∂angleProdMeasure D) := by
  let E := internalEdgesSub D
  let M := (∑ _ ∈ E, |β|) + ∑ i : D, |β| * ((nnNeighbors i.1 \ D).card : ℝ)
  refine continuous_of_dominated
    (fun q => ((Real.continuous_exp.comp
      (CapsProof.continuous_planarEnergy_full E (bond β q) (pin β q) 0)).mul hg).aestronglyMeasurable)
    (fun q => Eventually.of_forall fun θ => ?_)
    (integrable_const (Real.exp M))
    (Eventually.of_forall fun θ => Continuous.mul (Real.continuous_exp.comp ?_) continuous_const)
  · rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    refine (mul_le_of_le_one_right (Real.exp_pos _).le (hb θ)).trans (Real.exp_le_exp.mpr ?_)
    refine ((le_abs_self _).trans (CapsProof.abs_planarEnergy_full_le _ _ _ _ _)).trans ?_
    apply add_le_add
    · apply Finset.sum_le_sum
      intro e _
      rw [bond,abs_mul]
      apply mul_le_of_le_one_right (abs_nonneg _)
      have ha := CapsProof.edgeValProd_abs_le (fun i : D => clamp01 (q i)) 1 zero_le_one
        (fun i => by rw [abs_of_nonneg (clamp01_nonneg _)]; exact clamp01_le_one _) e
      simpa using ha
    · apply Finset.sum_le_sum
      intro i _
      rw [pin,abs_mul,abs_mul,Nat.abs_cast,abs_of_nonneg (clamp01_nonneg _)]
      exact mul_le_of_le_one_right (by positivity) (clamp01_le_one _)
  · exact (continuous_finsetSum _ fun e _ => (continuous_bond β e).mul continuous_const).add
      (continuous_finsetSum _ fun i _ => (continuous_pin β i).mul continuous_const)

lemma continuous_response (β : ℝ) (k : D → ℤ) : Continuous (response β k) := by
  have hz : Continuous (fun q : D → ℝ => planarZ (internalEdgesSub D) (bond β q) (pin β q) 0) := by
    simpa only [planarZ,mul_one] using continuous_weight β D (g := fun _ => 1) continuous_const
      (fun _ => abs_one.le)
  exact (continuous_weight β D (Real.continuous_cos.comp (continuous_phase k))
    (fun _ => Real.abs_cos_le_one _)).div hz (fun _ => (planarZ_pos_all _ _ _ _).ne')

lemma domination (hβ : 0 ≤ β) (k : D → ℤ) (q : D → ℝ) (h α : D → ℝ)
    (hn : ∀ i, 0 ≤ h i) (hle : ∀ i, h i ≤ pin β q i) (t : ℝ) :
    |planarExpect (internalEdgesSub D) (bond β q) h α
      (fun θ => Real.cos (phase k θ + t))| ≤ response β k q :=
  (planar_fourier_boundary_le_aligned _ _ _ _ (fun e _ => bond_nonneg hβ q e) hn k t).trans
    (planar_cos_mono_coupling_field _ _ _ _ _ (fun e _ => bond_nonneg hβ q e)
      (fun _ _ => le_rfl) hn hle k)

end XYHeisenberg.Axial
