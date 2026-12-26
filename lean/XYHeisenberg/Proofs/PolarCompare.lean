-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.PolarGibbs
public import XYHeisenberg.Proofs.MovingBoxes

/-! Integrate angular inequalities. Conditional expectations on the aligned
boundary are exact, so both directions are available there. -/

@[expose] public section
noncomputable section
open MeasureTheory Classical Filter Topology
open scoped ENNReal
namespace XYHeisenberg.Axial

variable {d : ℕ} {β : ℝ} {D : Finset (Site d)}

def plane (β : ℝ) (ω : Config d 3) (r : D → ℝ) (b : D → Bool) (f : (D → Spin 3) → ℝ) :=
  planarExpect (internalEdgesSub D) (bond β (lengths r)) (field β ω r) (offset β ω D)
    (fun θ => f (polar r b θ))

lemma planar_int (E : Finset (Sym2 D)) (J : Sym2 D → ℝ) (h α : D → ℝ) :
    Integrable (fun θ => Real.exp (planarEnergy E J h α θ)) (angleProdMeasure D) := by
  refine CapsProof.integrable_angleProd_of_bounded _ (Real.exp ((∑ e ∈ E, |J e|) + ∑ i, |h i|))
    (Real.continuous_exp.comp (CapsProof.continuous_planarEnergy_full _ _ _ _)) fun θ => ?_
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans (CapsProof.abs_planarEnergy_full_le _ _ _ _ _))

lemma plane_int (E : Finset (Sym2 D)) (J : Sym2 D → ℝ) (h α : D → ℝ)
    (r : D → ℝ) (b : D → Bool) {f : (D → Spin 3) → ℝ} (hf : Continuous f) :
    Integrable (fun θ => Real.exp (planarEnergy E J h α θ) * f (polar r b θ))
      (angleProdMeasure D) := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hp : Continuous (polar r b) := by
    refine continuous_pi fun i => ?_
    let p := fun θ : D → ℝ => ((r i,b i),idCircleSpin (θ i))
    have hc : Continuous p := continuous_const.prodMk (continuous_idCircleSpin.comp (continuous_apply i))
    exact continuous_idSphereSpinFromSpin2.comp hc
  exact (planar_int E J h α).mul_bdd (hf.comp hp).aestronglyMeasurable
    (Eventually.of_forall fun θ => hC _ (Set.mem_univ _))

lemma plane_sub (β : ℝ) (ω : Config d 3) (r : D → ℝ) (b : D → Bool)
    {f g : (D → Spin 3) → ℝ} (hf : Continuous f) (hg : Continuous g) :
    plane β ω r b (fun s => f s - g s) = plane β ω r b f - plane β ω r b g := by
  unfold plane planarExpect
  simp_rw [mul_sub]
  rw [integral_sub (plane_int _ _ _ _ _ _ hf) (plane_int _ _ _ _ _ _ hg),sub_div]

lemma plane_const (β : ℝ) (ω : Config d 3) (r : D → ℝ) (b : D → Bool)
    {f : (D → Spin 3) → ℝ} (a : ℝ) (ha : ∀ θ, f (polar r b θ) = a) :
    plane β ω r b f = a := by
  unfold plane planarExpect
  simp_rw [ha,integral_mul_const]
  apply (div_eq_iff (planarZ_pos_all _ _ _ _).ne').mpr
  exact mul_comm _ _

lemma plane_bound (hβ : 0 ≤ β) (ω : Config d 3) (r : D → ℝ) (b : D → Bool)
    {f : (D → Spin 3) → ℝ} (k : D → ℤ) (a t : ℝ)
    (ha : ∀ θ, f (polar r b θ) = a * Real.cos (phase k θ + t)) :
    |plane β ω r b f| ≤ |a| * response β k (lengths r) := by
  have he : plane β ω r b f = a *
      planarExpect (internalEdgesSub D) (bond β (lengths r)) (field β ω r) (offset β ω D)
        (fun θ => Real.cos (phase k θ + t)) := by
    unfold plane planarExpect
    rw [← mul_div_assoc,← integral_const_mul]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun θ => by dsimp only; rw [ha]; ring)
  rw [he,abs_mul]
  exact mul_le_mul_of_nonneg_left (domination hβ k _ _ _ (field_nn _ _ _) (field_le hβ _ _) t)
    (abs_nonneg _)

lemma plane_eq (hβ : 0 ≤ β) (r : D → ℝ) (b : D → Bool)
    {f : (D → Spin 3) → ℝ} (k : D → ℤ) (a : ℝ)
    (ha : ∀ θ, f (polar r b θ) = a * Real.cos (phase k θ)) :
    plane β (aligned d) r b f = a * response β k (lengths r) := by
  unfold plane response planarExpect
  rw [(aligned_values hβ r).1,(aligned_values hβ r).2,← mul_div_assoc,← integral_const_mul]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun θ => by dsimp only; rw [ha]; ring)

lemma kernel_le (β : ℝ) (ω : Config d 3)
    {f g : (D → Spin 3) → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ r b, plane β ω r b f ≤ plane β ω r b g) :
    (∫ s, f (D.restrict s) ∂zeroFieldGibbsKernel β D ω) ≤
      (∫ s, g (D.restrict s) ∂zeroFieldGibbsKernel β D ω) := by
  rw [← sub_nonpos,← integral_sub (CapsProof.integrable_cylinder D hf _)
    (CapsProof.integrable_cylinder D hg _)]
  apply kernel_nonpos β ω (fun s => f s - g s) (hf.sub hg)
  intro r b
  exact (plane_sub β ω r b hf hg).trans_le (sub_nonpos.mpr (h r b))

lemma gibbs_le {η : Measure (Config d 3)} (hη : IsZeroFieldGibbsState β η)
    {f g : (D → Spin 3) → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ ω r b, plane β ω r b f ≤ plane β ω r b g) :
    (∫ s, f (D.restrict s) ∂η) ≤ ∫ s, g (D.restrict s) ∂η := by
  have : IsProbabilityMeasure η := hη.1
  have hk (F : (D → Spin 3) → ℝ) (hc : Continuous F) :
      (∫ s, F (D.restrict s) ∂η) =
      ∫ ω, ∫ s, F (D.restrict s) ∂zeroFieldGibbsKernel β D ω ∂η := by
    have hcont := hc.comp (continuous_pi fun i : D => continuous_apply i.1 (A := fun _ => Spin 3))
    obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    exact (integral_zeroFieldGibbsState_kernel β D η hη hcont.measurable C
      (fun ω => by simpa [Real.norm_eq_abs,Finset.restrict] using! hC (D.restrict ω) (Set.mem_univ _))).symm
  have hi (F : (D → Spin 3) → ℝ) (hc : Continuous F) :
      Integrable (fun ω => ∫ s, F (D.restrict s) ∂zeroFieldGibbsKernel β D ω) η :=
    (continuous_zeroFieldGibbsKernel_integral β D D F hc).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [hk f hf,hk g hg]
  exact integral_mono (hi f hf) (hi g hg) fun ω => kernel_le β ω hf hg (h ω)

end XYHeisenberg.Axial
