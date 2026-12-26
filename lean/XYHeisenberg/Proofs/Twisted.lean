-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.Cost

@[expose] public section

noncomputable section

open MeasureTheory Filter Classical

namespace XYHeisenberg

variable {d n : ℕ}

/-! Theorem 11.1, symmetry consequence. A positive orthant of the translation
subgroup is enough. Each product of the given translations has a compensating
orthogonal map. The maps need not commute. -/

namespace Patch

def Symmetry (η : Measure (Config d n)) (z : Site d) : Prop :=
  ∃ T : Vec n ≃ₗᵢ[ℝ] Vec n, η.map (rotateConfig T ∘ shiftSite z) = η

variable {η : Measure (Config d n)}

lemma measShift (z : Site d) : Measurable (shiftSite (n := n) z) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (i + z)

lemma measRot (T : Vec n ≃ₗᵢ[ℝ] Vec n) : Measurable (rotateConfig (d := d) T) :=
  measurable_pi_iff.mpr fun i => (measurable_rotateSpin T).comp (measurable_pi_apply i)

lemma zero (η : Measure (Config d n)) : Symmetry η 0 := by
  refine ⟨LinearIsometryEquiv.refl ℝ (Vec n), ?_⟩
  have he : rotateConfig (LinearIsometryEquiv.refl ℝ (Vec n)) ∘
      shiftSite (d := d) (n := n) 0 = id := by
    funext ω i
    simp only [Function.comp_apply, shiftSite, rotateConfig, add_zero, id_eq]
    rfl
  rw [he, Measure.map_id]

lemma add {x y : Site d} (hx : Symmetry η x) (hy : Symmetry η y) : Symmetry η (x+y) := by
  obtain ⟨R,hR⟩ := hx
  obtain ⟨S,hS⟩ := hy
  refine ⟨R.trans S, ?_⟩
  have he : rotateConfig (R.trans S) ∘ shiftSite (x+y) =
      (rotateConfig S ∘ shiftSite y) ∘ (rotateConfig R ∘ shiftSite x) := by
    funext ω i
    simp only [Function.comp_apply, shiftSite, rotateConfig, add_assoc, add_comm y x]
    rfl
  rw [he, ← Measure.map_map ((measRot S).comp (measShift y))
    ((measRot R).comp (measShift x)), hR, hS]

lemma multiple {z : Site d} (hz : Symmetry η z) (k : ℕ) : Symmetry η (k • z) := by
  induction k with
  | zero => rw [zero_smul]; exact zero η
  | succ k ih => rw [succ_nsmul]; exact add ih hz

lemma combine {r : ℕ} (z : Fin r → Site d) (hz : ∀ i, Symmetry η (z i))
    (t : Fin r → ℕ) (s : Finset (Fin r)) : Symmetry η (∑ i ∈ s, t i • z i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero η
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact add (multiple (hz i) _) ih

lemma many_centers (ht : TwistedSymmetry η) :
    ∃ L : ℕ, 0 < L ∧ ∀ r : ℕ, ∃ A : Finset (Site d),
      A ⊆ box (L*r) ∧ A.card = r^(d-1) ∧ ∀ x ∈ A, Symmetry η x := by
  obtain ⟨z, hi, hz⟩ := ht
  let L := (∑ i, linfNorm (z i)) + 1
  refine ⟨L, Nat.succ_pos _, ?_⟩
  intro r
  let T := Fintype.piFinset (fun _ : Fin (d-1) => Finset.range r)
  let site := fun t : Fin (d-1) → ℕ => ∑ i, t i • z i
  have hinj : Function.Injective site := by
    intro s t h
    have heq : ∑ i, (s i : ℤ) • z i = ∑ i, (t i : ℤ) • z i := by
      simpa only [natCast_zsmul] using h
    funext i
    exact_mod_cast (Fintype.linearIndependent_iffₛ.mp hi _ _ heq i)
  refine ⟨T.image site, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
    rw [box, Fintype.mem_piFinset]
    intro j
    have hb (i : Fin (d-1)) :
        |(t i : ℤ) * z i j| ≤ (linfNorm (z i) : ℤ) * (r : ℤ) := by
      have ht' : t i < r := Finset.mem_range.mp (Fintype.mem_piFinset.mp ht i)
      have hj : (z i j).natAbs ≤ linfNorm (z i) :=
        Finset.le_sup (f := fun a => (z i a).natAbs) (Finset.mem_univ j)
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _), mul_comm]
      exact mul_le_mul (abs_le.mpr (by omega)) (by omega) (by omega) (by omega)
    have hle : |site t j| ≤ ((L*r : ℕ) : ℤ) := by
      have hs : |∑ i, (t i : ℤ) * z i j| ≤ ∑ i, (linfNorm (z i) : ℤ) * (r : ℤ) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hb i)
      rw [← Finset.sum_mul] at hs
      simp only [site, Finset.sum_apply, nsmul_eq_mul]
      apply hs.trans
      simp only [L, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
      linarith [Int.natCast_nonneg r]
    exact Finset.mem_Icc.mpr (abs_le.mp hle)
  · rw [Finset.card_image_of_injective _ hinj]
    simp [T, Fintype.card_piFinset]
  · intro x hx
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hx
    exact combine z hz t Finset.univ

lemma measRestrict (D : Finset (Site d)) :
    Measurable (D.restrict : Config d n → (D → Spin n)) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply i.1

lemma restrict_prob (D : Finset (Site d)) (ρ : Measure (Config d n))
    [IsProbabilityMeasure ρ] : IsProbabilityMeasure (ρ.map D.restrict) :=
  (Measure.isProbabilityMeasure_map_iff (measRestrict D).aemeasurable).mpr inferInstance

lemma patch_lower {μ : Measure (Config d n)} [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    (hs : IsStationary μ) (ho : IsOnInvariant μ)
    (k : ℕ) (D : Finset (Site d)) (hd : D ⊆ box k)
    (A : Set (D → Spin n)) (ha : MeasurableSet A) {z : Site d} (hz : Symmetry η z) :
    |(η.map D.restrict).real A - (μ.map D.restrict).real A| ≤
      patchTV (shiftedBox z k) η μ := by
  obtain ⟨T,hT⟩ := hz
  let B := shiftedBox z k
  let j : D → B := fun i =>
    ⟨i.1+z, Finset.mem_image.mpr ⟨i.1, hd i.2, add_comm z i.1⟩⟩
  let f : (B → Spin n) → (D → Spin n) := fun σ i => rotateSpin T (σ (j i))
  have hf : Measurable f := measurable_pi_iff.mpr fun i =>
    (measurable_rotateSpin T).comp (measurable_pi_apply (j i))
  have hμ : μ.map (rotateConfig T ∘ shiftSite z) = μ := by
    rw [← Measure.map_map (measRot T) (measShift z), hs z, ho T]
  have he (ρ : Measure (Config d n)) (hρ : ρ.map (rotateConfig T ∘ shiftSite z) = ρ) :
      (ρ.map B.restrict).real (f ⁻¹' A) = (ρ.map D.restrict).real A := by
    unfold Measure.real
    rw [← Measure.map_apply hf ha, Measure.map_map hf (measRestrict B)]
    change (ρ.map (D.restrict ∘ (rotateConfig T ∘ shiftSite z)) A).toReal = _
    rw [← Measure.map_map (measRestrict D) ((measRot T).comp (measShift z)), hρ]
  have : IsProbabilityMeasure (η.map B.restrict) := restrict_prob B η
  have : IsProbabilityMeasure (μ.map B.restrict) := restrict_prob B μ
  unfold patchTV
  apply le_csSup
  · refine ⟨1, ?_⟩
    rintro _ ⟨s,_,rfl⟩
    exact abs_sub_le_iff.mpr
      ⟨(sub_le_self _ measureReal_nonneg).trans measureReal_le_one,
       (sub_le_self _ measureReal_nonneg).trans measureReal_le_one⟩
  · exact ⟨f ⁻¹' A, ha.preimage hf, by rw [he η hT, he μ hμ]⟩

lemma mixture [NeZero n] {β : ℝ} (hη : IsZeroFieldGibbsState β η)
    (D : Finset (Site d)) : IsKernelMixture β D η := by
  refine ⟨η, hη.1, ?_⟩
  ext A hA
  have hm : Measurable (zeroFieldGibbsKernel (n := n) β D) := measurable_zeroFieldGibbsKernel' β D
  rw [Measure.bind_apply hA hm.aemeasurable]
  exact hη.2 D A hA

lemma patch_bound_zero [NeZero n] {μ : Measure (Config d n)} {β : ℝ}
    (hη : IsZeroFieldGibbsState β η) (ht : TwistedSymmetry η)
    (hlim : SurfaceLimit β μ) (k : ℕ) (b : ℝ)
    (hb : ∀ z, Symmetry η z → b ≤ patchTV (shiftedBox z k) η μ) : b ≤ 0 := by
  by_contra! hpos
  obtain ⟨L,hL,hcenters⟩ := many_centers ht
  let a : ℝ := ((L : ℝ)^(d-1))⁻¹
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨r,hr⟩ := eventually_atTop.1 (hlim k a ha b hpos)
  let t := r+1
  have hlarge : r ≤ L * t := by
    have h := Nat.mul_le_mul_right t hL
    unfold t at *
    omega
  obtain ⟨A,hsub,hcard,hgood⟩ := hcenters t
  have hsize : a * ((L*t : ℕ) : ℝ)^(d-1) ≤ A.card := by
    rw [hcard, Nat.cast_pow, Nat.cast_mul, mul_pow]
    unfold a
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have hsmall := hr (L*t) hlarge η (mixture hη _) A hsub hsize
  have hcard' : 0 < (A.card : ℝ) := by rw [hcard]; unfold t; positivity
  have hsum := Finset.sum_le_sum (s := A) (fun i hi => hb i (hgood i hi))
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  exact (not_le.mpr ((div_lt_iff₀ hcard').mp hsmall)) (by rw [mul_comm b]; exact hsum)

theorem eq_of_surface [NeZero n] {μ : Measure (Config d n)} {β : ℝ}
    (hg : IsZeroFieldGibbsState β μ) (hs : IsStationary μ) (ho : IsOnInvariant μ)
    (hlim : SurfaceLimit β μ) (hη : IsZeroFieldGibbsState β η)
    (ht : TwistedSymmetry η) : η = μ := by
  have : IsProbabilityMeasure η := hη.1
  have : IsProbabilityMeasure μ := hg.1
  apply measure_eq_of_forall_cylinder_integral_eq
  intro D f hf
  let k := D.sup linfNorm
  have hd : D ⊆ box k := by
    intro x hx
    have he : linfNorm x ≤ k := Finset.le_sup (f := linfNorm) hx
    rw [box, Fintype.mem_piFinset]
    intro i
    have hi : (x i).natAbs ≤ linfNorm x :=
      Finset.le_sup (f := fun j => (x j).natAbs) (Finset.mem_univ i)
    rw [Finset.mem_Icc]
    omega
  have he : η.map D.restrict = μ.map D.restrict := by
    have : IsProbabilityMeasure (η.map D.restrict) := restrict_prob D η
    have : IsProbabilityMeasure (μ.map D.restrict) := restrict_prob D μ
    ext A hA
    have hz := patch_bound_zero hη ht hlim k _ (fun _ h => patch_lower hs ho k D hd A hA h)
    have hreal := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hz (abs_nonneg _)))
    unfold Measure.real at hreal
    simpa only [ENNReal.ofReal_toReal (measure_ne_top _ _)] using congrArg ENNReal.ofReal hreal
  rw [← integral_map (measRestrict D).aemeasurable hf.aestronglyMeasurable,
    ← integral_map (measRestrict D).aemeasurable hf.aestronglyMeasurable, he]

end Patch

/-- At 0 < β ≤ βc the surface conclusion of Theorem 11.1 implies uniqueness
under d−1 independent translations, each with its own orthogonal compensation. -/
theorem twisted_of_surface
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (u : Spin n)
    (β : ℝ) (hβ : 0 < β) (hc : β ≤ betaC d n u)
    (μ : Measure (Config d n)) (hg : IsZeroFieldGibbsState β μ) (hs : IsStationary μ) (hlim : SurfaceLimit β μ) :
    ∀ η : Measure (Config d n), IsZeroFieldGibbsState β η → TwistedSymmetry η → η = μ := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨ν, _, _, ho, huniq, _⟩ :=
    (theorem_1_1_continuous_transition d n hd hn u).2.2.2.2 β hβ.le hc
  have hrot : IsOnInvariant μ := by rw [huniq μ hg hs]; exact ho
  exact fun _ hη ht => Patch.eq_of_surface hg hs hrot hlim hη ht

end XYHeisenberg
