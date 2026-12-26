-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Defs.Later
public import XYHeisenberg.Proofs.Interfaces
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Tactic

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Classical Finset BigOperators
open scoped ENNReal BoundedContinuousFunction

namespace XYHeisenberg

section SignedPermutations

/-- Signed coordinate permutation on `ℤ^d` (hyperoctahedral group `B_d`). -/
private structure SignedPerm (d : ℕ) where
  perm : Equiv.Perm (Fin d)
  sign : Fin d → ℤ
  sign_sq : ∀ i : Fin d, sign i * sign i = 1

namespace SignedPerm

private def apply {d : ℕ} (τ : SignedPerm d) (x : Site d) : Site d :=
  fun i => τ.sign i * x (τ.perm.symm i)

private def symm {d : ℕ} (τ : SignedPerm d) : SignedPerm d where
  perm := τ.perm.symm
  sign := fun i => τ.sign (τ.perm i)
  sign_sq := fun i => τ.sign_sq (τ.perm i)

private lemma symm_apply_apply {d : ℕ} (τ : SignedPerm d) (x : Site d) :
    τ.symm.apply (τ.apply x) = x := by
  ext i
  dsimp [apply, symm]
  rw [← mul_assoc, τ.sign_sq (τ.perm i), one_mul, Equiv.symm_apply_apply]

private lemma apply_symm_apply {d : ℕ} (τ : SignedPerm d) (x : Site d) :
    τ.apply (τ.symm.apply x) = x := by
  ext i
  dsimp [apply, symm]
  simp only [Equiv.apply_symm_apply]
  rw [← mul_assoc, τ.sign_sq i, one_mul]

private def toEquiv {d : ℕ} (τ : SignedPerm d) : Site d ≃ Site d where
  toFun := τ.apply
  invFun := τ.symm.apply
  left_inv := τ.symm_apply_apply
  right_inv := τ.apply_symm_apply

private lemma apply_zero {d : ℕ} (τ : SignedPerm d) : τ.apply 0 = 0 := by
  ext i; simp [apply]

private lemma apply_add {d : ℕ} (τ : SignedPerm d) (x y : Site d) :
    τ.apply (x + y) = τ.apply x + τ.apply y := by
  ext i; simp [apply, mul_add]

private lemma apply_neg {d : ℕ} (τ : SignedPerm d) (x : Site d) :
    τ.apply (-x) = -τ.apply x := by
  ext i; simp [apply]

private lemma apply_sub {d : ℕ} (τ : SignedPerm d) (x y : Site d) :
    τ.apply (x - y) = τ.apply x - τ.apply y := by
  ext i; simp [apply, mul_sub]

private lemma apply_zsmul {d : ℕ} (τ : SignedPerm d) (c : ℤ) (x : Site d) :
    τ.apply (c • x) = c • τ.apply x := by
  ext i; dsimp [apply]; ring

private lemma apply_nsmul {d : ℕ} (τ : SignedPerm d) (m : ℕ) (x : Site d) :
    τ.apply (m • x) = m • τ.apply x := by
  ext i
  change τ.sign i * (m • x (τ.perm.symm i)) = m • (τ.sign i * x (τ.perm.symm i))
  simp only [nsmul_eq_mul]
  ring

private lemma sign_eq_one_or_neg_one {z : ℤ} (hz : z * z = 1) : z = 1 ∨ z = -1 := by
  have : (z - 1) * (z + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp this with h | h
  · left; omega
  · right; omega

private lemma latticeDot_apply {d : ℕ} (τ : SignedPerm d) (x y : Site d) :
    latticeDot (τ.apply x) (τ.apply y) = latticeDot x y := by
  unfold latticeDot apply
  have h1 : ∀ i : Fin d,
      (τ.sign i * x (τ.perm.symm i)) * (τ.sign i * y (τ.perm.symm i)) =
        x (τ.perm.symm i) * y (τ.perm.symm i) := by
    intro i
    calc (τ.sign i * x (τ.perm.symm i)) * (τ.sign i * y (τ.perm.symm i))
        = (τ.sign i * τ.sign i) * (x (τ.perm.symm i) * y (τ.perm.symm i)) := by ring
      _ = x (τ.perm.symm i) * y (τ.perm.symm i) := by rw [τ.sign_sq i, one_mul]
  simp_rw [h1]
  exact Equiv.sum_comp τ.perm.symm (fun j => x j * y j)

private lemma reflectedSite_apply {d : ℕ} (τ : SignedPerm d) (h x : Site d) :
    reflectedSite (τ.apply h) (τ.apply x) = τ.apply (reflectedSite h x) := by
  unfold reflectedSite
  rw [τ.latticeDot_apply x h, τ.latticeDot_apply h h, τ.apply_sub, τ.apply_zsmul]

private lemma apply_unitStep {d : ℕ} (τ : SignedPerm d) (j : Fin d) :
    τ.apply (unitStep j) = unitStep (τ.perm j) ∨
      τ.apply (unitStep j) = -unitStep (τ.perm j) := by
  have heq : τ.apply (unitStep j) = τ.sign (τ.perm j) • unitStep (τ.perm j) := by
    ext i
    dsimp [apply, unitStep]
    by_cases h : τ.perm.symm i = j
    · have hi : i = τ.perm j := by rw [← h, Equiv.apply_symm_apply]
      subst hi
      simp
    · have hi : i ≠ τ.perm j := fun h' => h (by rw [h', Equiv.symm_apply_apply])
      simp [h, hi]
  rw [heq]
  rcases sign_eq_one_or_neg_one (τ.sign_sq (τ.perm j)) with hs | hs
  · left; rw [hs, one_smul]
  · right; rw [hs, neg_one_smul]

private lemma mem_nnNeighbors_apply_iff {d : ℕ} (τ : SignedPerm d) (x y : Site d) :
    τ.apply y ∈ nnNeighbors (τ.apply x) ↔ y ∈ nnNeighbors x := by
  suffices hdir : ∀ (σ : SignedPerm d) (a b : Site d),
      b ∈ nnNeighbors a → σ.apply b ∈ nnNeighbors (σ.apply a) by
    refine ⟨fun h => ?_, hdir τ x y⟩
    have := hdir τ.symm (τ.apply x) (τ.apply y) h
    rwa [τ.symm_apply_apply, τ.symm_apply_apply] at this
  intro σ a b hb
  simp only [nnNeighbors, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton] at hb ⊢
  rcases hb with ⟨j, rfl | rfl⟩
  · refine ⟨σ.perm j, ?_⟩
    rw [σ.apply_add]
    rcases σ.apply_unitStep j with h | h
    · left; rw [h]
    · right; rw [h, sub_eq_add_neg]
  · refine ⟨σ.perm j, ?_⟩
    rw [σ.apply_sub]
    rcases σ.apply_unitStep j with h | h
    · right; rw [h]
    · left; rw [h, sub_neg_eq_add]

private lemma touchingEdges_map {d : ℕ} (τ : SignedPerm d) (Λ : Finset (Site d)) :
    (touchingEdges Λ).image (Sym2.map τ.apply) = touchingEdges (Λ.image τ.apply) := by
  ext e
  simp only [Finset.mem_image, touchingEdges, Finset.mem_biUnion]
  constructor
  · rintro ⟨e', ⟨x, hxΛ, y, hy, rfl⟩, rfl⟩
    refine ⟨τ.apply x, ⟨x, hxΛ, rfl⟩, τ.apply y, (τ.mem_nnNeighbors_apply_iff x y).mpr hy, rfl⟩
  · rintro ⟨x', ⟨x, hxΛ, rfl⟩, y', hy', rfl⟩
    refine ⟨s(x, τ.symm.apply y'), ⟨x, hxΛ, τ.symm.apply y', ?_, rfl⟩, ?_⟩
    · rw [← τ.mem_nnNeighbors_apply_iff, τ.apply_symm_apply]
      exact hy'
    · change s(τ.apply x, τ.apply (τ.symm.apply y')) = s(τ.apply x, y')
      rw [τ.apply_symm_apply]

end SignedPerm

/-- Pullback of configurations under a signed coordinate permutation. -/
private def pullConfig {d n : ℕ} (τ : SignedPerm d) (ω : Config d n) : Config d n :=
  fun x => ω (τ.apply x)

private lemma continuous_pullConfig {d n : ℕ} (τ : SignedPerm d) :
    Continuous (pullConfig (n := n) τ) :=
  continuous_pi fun x => continuous_apply (τ.apply x)

private lemma measurable_pullConfig {d n : ℕ} (τ : SignedPerm d) :
    Measurable (pullConfig (n := n) τ) :=
  (continuous_pullConfig τ).measurable

private lemma isStationary_map_pullConfig {d n : ℕ} (τ : SignedPerm d)
    (μ : Measure (Config d n)) (hs : IsStationary μ) :
    IsStationary (μ.map (pullConfig τ)) := by
  intro z
  have hm_pull := measurable_pullConfig (n := n) τ
  have hm_sh : ∀ w : Site d, Measurable (shiftSite (d := d) (n := n) w) :=
    fun w => measurable_pi_iff.mpr fun x => measurable_pi_apply (x + w)
  rw [Measure.map_map (hm_sh z) hm_pull]
  have hcomm : shiftSite z ∘ pullConfig (n := n) τ =
      pullConfig τ ∘ shiftSite (τ.apply z) := by
    funext ω x
    simp [shiftSite, pullConfig, τ.apply_add]
  rw [hcomm, ← Measure.map_map hm_pull (hm_sh (τ.apply z)), hs (τ.apply z)]

private lemma zeroFieldGibbsKernel_pullConfig {d n : ℕ} [NeZero n] (β : ℝ)
    (τ : SignedPerm d) (Λ : Finset (Site d)) (ω : Config d n) :
    (zeroFieldGibbsKernel β (Λ.image τ.apply) ω).map (pullConfig τ) =
      zeroFieldGibbsKernel β Λ (pullConfig τ ω) := by
  let Λ' : Finset (Site d) := Λ.image τ.apply
  have hinj : Function.Injective τ.apply := τ.toEquiv.injective
  let eΛ : Λ ≃ Λ' :=
    { toFun := fun x => ⟨τ.apply x.1, Finset.mem_image_of_mem τ.apply x.2⟩
      invFun := fun y => ⟨τ.symm.apply y.1, by
        rcases Finset.mem_image.mp y.2 with ⟨x, hx, hxy⟩
        rw [← hxy, τ.symm_apply_apply]
        exact hx⟩
      left_inv := fun x => Subtype.ext (τ.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (τ.apply_symm_apply y.1) }
  let eInt : (Λ' → Spin n) ≃ᵐ (Λ → Spin n) :=
    MeasurableEquiv.piCongrLeft (fun _ : Λ => Spin n) eΛ.symm
  have heInt_apply : ∀ (σ' : Λ' → Spin n) (x : Λ), eInt σ' x = σ' (eΛ x) := by
    intro σ' x
    change (MeasurableEquiv.piCongrLeft (fun _ : Λ => Spin n) eΛ.symm) σ' x = σ' (eΛ x)
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  have hmp_ref : (refMeasure Λ' n).map eInt = refMeasure Λ n := by
    have h := measurePreserving_piCongrLeft (α := fun _ : Λ => Spin n)
      (fun _ : Λ => uniformSpin n) eΛ.symm
    exact h.map_eq
  have hglue_comm : ∀ σ' : Λ' → Spin n,
      pullConfig τ (glue Λ' σ' ω) = glue Λ (eInt σ') (pullConfig τ ω) := by
    intro σ'
    funext x
    unfold pullConfig glue
    by_cases hx : x ∈ Λ
    · have hx' : τ.apply x ∈ Λ' := Finset.mem_image_of_mem τ.apply hx
      simp only [hx, hx', ↓reduceDIte]
      exact (heInt_apply σ' ⟨x, hx⟩).symm
    · have hx' : τ.apply x ∉ Λ' := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨y, hy, hyx⟩
        exact hx (hinj hyx ▸ hy)
      simp [hx, hx']
  have hE_comm : ∀ η : Config d n,
      edgeEnergy β Λ (pullConfig τ η) = edgeEnergy β Λ' η := by
    intro η
    unfold edgeEnergy
    congr 1
    have himg := τ.touchingEdges_map Λ
    change _ = ∑ e' ∈ touchingEdges Λ', _
    rw [← himg, Finset.sum_image]
    · refine Finset.sum_congr rfl fun e _ => ?_
      induction e using Sym2.ind with
      | _ x y => rfl
    · intro e₁ _ e₂ _ heq
      induction e₁ using Sym2.ind with
      | _ a b =>
        induction e₂ using Sym2.ind with
        | _ c e =>
          change s(τ.apply a, τ.apply b) = s(τ.apply c, τ.apply e) at heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [hinj h1, hinj h2]
          · rw [hinj h1, hinj h2, Sym2.eq_swap]
  have hint_map : (zeroFieldGibbsInterior β Λ' ω).map eInt =
      zeroFieldGibbsInterior β Λ (pullConfig τ ω) := by
    unfold zeroFieldGibbsInterior
    let Z : ℝ := ∫ σ, Real.exp (edgeEnergy β Λ (glue Λ σ (pullConfig τ ω))) ∂(refMeasure Λ n)
    have hZ : ∫ σ', Real.exp (edgeEnergy β Λ' (glue Λ' σ' ω)) ∂(refMeasure Λ' n) = Z := by
      dsimp [Z]
      rw [← hmp_ref, integral_map eInt.measurable.aemeasurable]
      · refine integral_congr_ae (Eventually.of_forall fun σ' => ?_)
        dsimp
        rw [← hglue_comm σ', hE_comm]
      · exact (Real.continuous_exp.comp (continuous_edgeEnergy_glue β Λ _)).aestronglyMeasurable
    ext A hA
    rw [Measure.map_apply eInt.measurable hA,
      tilted_apply' _ _ (eInt.measurable hA),
      tilted_apply' _ _ hA, hZ]
    change ∫⁻ σ' in eInt ⁻¹' A,
        ENNReal.ofReal (Real.exp (edgeEnergy β Λ' (glue Λ' σ' ω)) / Z) ∂(refMeasure Λ' n) =
      ∫⁻ σ in A,
        ENNReal.ofReal (Real.exp (edgeEnergy β Λ (glue Λ σ (pullConfig τ ω))) / Z)
          ∂(refMeasure Λ n)
    rw [← lintegral_indicator (eInt.measurable hA), ← lintegral_indicator hA, ← hmp_ref]
    have hmeas_ind : Measurable
        (A.indicator fun σ : Λ → Spin n =>
          ENNReal.ofReal (Real.exp (edgeEnergy β Λ (glue Λ σ (pullConfig τ ω))) / Z)) :=
      (((Real.continuous_exp.comp (continuous_edgeEnergy_glue β Λ _)).measurable.div_const
        Z).ennreal_ofReal).indicator hA
    rw [lintegral_map hmeas_ind eInt.measurable]
    refine lintegral_congr fun σ' => ?_
    by_cases hmem : eInt σ' ∈ A
    · simp only [Set.mem_preimage, hmem, Set.indicator_of_mem]
      rw [← hglue_comm σ', hE_comm]
    · simp [Set.mem_preimage, hmem, Set.indicator_of_notMem]
  unfold zeroFieldGibbsKernel
  rw [Measure.map_map (measurable_pullConfig τ) (continuous_glue Λ' ω).measurable,
    ← hint_map,
    Measure.map_map (continuous_glue Λ (pullConfig τ ω)).measurable eInt.measurable]
  congr 1
  funext σ'
  exact hglue_comm σ'

private lemma isZeroFieldGibbsState_map_pullConfig {d n : ℕ} [NeZero n] (β : ℝ)
    (τ : SignedPerm d) (μ : Measure (Config d n)) (hg : IsZeroFieldGibbsState β μ) :
    IsZeroFieldGibbsState β (μ.map (pullConfig τ)) := by
  have : IsProbabilityMeasure μ := hg.1
  have hm_pull := measurable_pullConfig (n := n) τ
  have : IsProbabilityMeasure (μ.map (pullConfig τ)) :=
    ⟨by rw [Measure.map_apply hm_pull MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine ⟨inferInstance, fun Λ A hA => ?_⟩
  let Λ' : Finset (Site d) := Λ.image τ.apply
  rw [Measure.map_apply hm_pull hA, hg.2 Λ' (pullConfig τ ⁻¹' A) (hm_pull hA)]
  have hmeas_kerA : Measurable (fun ω : Config d n => zeroFieldGibbsKernel β Λ ω A) := by
    have hrew : (fun ω : Config d n => zeroFieldGibbsKernel β Λ ω A) =
        fun ω => ∫⁻ σ : Λ → Spin n,
          ENNReal.ofReal (Real.exp (edgeEnergy β Λ (glue Λ σ ω)) /
            ∫ σ' : Λ → Spin n, Real.exp (edgeEnergy β Λ (glue Λ σ' ω)) ∂(refMeasure Λ n)) *
            A.indicator 1 (glue Λ σ ω) ∂(refMeasure Λ n) := by
      funext ω
      unfold zeroFieldGibbsKernel zeroFieldGibbsInterior
      rw [Measure.map_apply (continuous_glue Λ ω).measurable hA,
        tilted_apply' _ _ ((continuous_glue Λ ω).measurable hA),
        ← lintegral_indicator ((continuous_glue Λ ω).measurable hA)]
      refine lintegral_congr fun σ => ?_
      by_cases hmem : glue Λ σ ω ∈ A
      · simp [Set.indicator_of_mem, hmem]
      · simp [Set.indicator_of_notMem, hmem]
    rw [hrew]
    have hcont_glue2 : Continuous (fun p : Config d n × (Λ → Spin n) => glue Λ p.2 p.1) := by
      refine continuous_pi fun x => ?_
      unfold glue
      by_cases hx : x ∈ Λ
      · simp only [hx, ↓reduceDIte]; exact (continuous_apply (⟨x, hx⟩ : Λ)).comp continuous_snd
      · simp only [hx, ↓reduceDIte]; exact (continuous_apply x).comp continuous_fst
    have hcont_E2 : Continuous (fun p : Config d n × (Λ → Spin n) =>
        Real.exp (edgeEnergy β Λ (glue Λ p.2 p.1))) := by
      refine Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun e _ => ?_))
      induction e using Sym2.ind with
      | _ x y =>
        exact Continuous.inner
          (continuous_subtype_val.comp ((continuous_apply x).comp hcont_glue2))
          (continuous_subtype_val.comp ((continuous_apply y).comp hcont_glue2))
    have hmeas_Z : Measurable (fun ω : Config d n =>
        ∫ σ' : Λ → Spin n, Real.exp (edgeEnergy β Λ (glue Λ σ' ω)) ∂(refMeasure Λ n)) :=
      hcont_E2.stronglyMeasurable.integral_prod_right'.measurable
    exact (((hcont_E2.measurable.div (hmeas_Z.comp measurable_fst)).ennreal_ofReal).mul
      ((measurable_const.indicator hA).comp hcont_glue2.measurable)).lintegral_prod_right'
  rw [lintegral_map hmeas_kerA hm_pull]
  refine lintegral_congr fun ω => ?_
  rw [← zeroFieldGibbsKernel_pullConfig β τ Λ ω, Measure.map_apply hm_pull hA]

/-- At `0 < β ≤ β_c`, the unique stationary zero-field Gibbs state is invariant under every
signed coordinate permutation `τ ∈ B_d`. -/
private lemma gibbs_map_pullConfig_eq
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (u : Spin n)
    (β : ℝ) (hβ : 0 < β) (hc : β ≤ betaC d n u)
    (μ : Measure (Config d n)) (hg : IsZeroFieldGibbsState β μ) (hs : IsStationary μ)
    (τ : SignedPerm d) :
    μ.map (pullConfig τ) = μ := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨_, _, _, _, hmain⟩ := theorem_1_1_continuous_transition d n hd hn u
  obtain ⟨μ₀, _, _, _, huniq, _⟩ := hmain β hβ.le hc
  have h1 : μ = μ₀ := huniq μ hg hs
  have h2 : μ.map (pullConfig τ) = μ₀ :=
    huniq (μ.map (pullConfig τ))
      (isZeroFieldGibbsState_map_pullConfig β τ μ hg)
      (isStationary_map_pullConfig τ μ hs)
  exact h2.trans h1.symm

private lemma twoPoint_apply_signedPerm
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (u : Spin n)
    (β : ℝ) (hβ : 0 < β) (hc : β ≤ betaC d n u)
    (μ : Measure (Config d n)) (hg : IsZeroFieldGibbsState β μ) (hs : IsStationary μ)
    (τ : SignedPerm d) (z : Site d) :
    twoPoint μ (τ.apply z) = twoPoint μ z := by
  have hinv := gibbs_map_pullConfig_eq d n hd hn u β hβ hc μ hg hs τ
  unfold twoPoint
  conv_rhs => rw [← hinv]
  have hcont : Continuous (fun ω : Config d n => spinDot (ω 0) (ω z)) :=
    continuous_spinDot.comp
      ((continuous_apply (0 : Site d) : Continuous fun ω : Config d n => ω 0).prodMk
        (continuous_apply z))
  rw [integral_map (measurable_pullConfig τ).aemeasurable hcont.aestronglyMeasurable]
  dsimp [pullConfig]
  simp_rw [τ.apply_zero]

private def negSignedPerm (d : ℕ) : SignedPerm d where
  perm := Equiv.refl (Fin d)
  sign := fun _ => -1
  sign_sq := fun _ => by norm_num

private lemma negSignedPerm_apply {d : ℕ} (x : Site d) :
    (negSignedPerm d).apply x = -x := by
  ext i; simp [negSignedPerm, SignedPerm.apply]

private lemma natAbs_eq_one_sq {s : ℤ} (hs : s.natAbs = 1) : s * s = 1 := by
  have h1 : s = 1 ∨ s = -1 := by omega
  rcases h1 with rfl | rfl <;> norm_num

/-- Every reflection normal `h` induces an involutive signed coordinate permutation `τ` whose
action on `Site d` equals `reflectedSite h` and maps `h` to `-h`. -/
private lemma exists_signedPerm_reflectedSite {d : ℕ} {h : Site d} (hh : ReflectionNormal h) :
    ∃ τ : SignedPerm d,
      (∀ x : Site d, reflectedSite h x = τ.apply x) ∧
      (∀ x : Site d, τ.apply (τ.apply x) = x) ∧
      τ.apply h = -h := by
  rcases hh with ⟨i, rfl | rfl⟩ | ⟨i, j, hij, s, t, hs, ht, rfl⟩
  · let τ : SignedPerm d :=
      { perm := Equiv.refl (Fin d)
        sign := fun k => if k = i then -1 else 1
        sign_sq := fun k => by by_cases hk : k = i <;> simp [hk] }
    refine ⟨τ, fun x => ?_, fun x => ?_, ?_⟩
    · have hdot_hh : latticeDot (unitStep i) (unitStep i) = 1 := by
        simp [latticeDot, unitStep]
      have hdot_xh : latticeDot x (unitStep i) = x i := by
        simp [latticeDot, unitStep]
      ext k
      simp only [reflectedSite, hdot_hh, hdot_xh, Int.ediv_one, τ, SignedPerm.apply,
        Equiv.refl_symm, Equiv.refl_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, unitStep]
      by_cases hk : k = i
      · simp [hk]; ring
      · simp [hk]
    · ext k
      dsimp [τ, SignedPerm.apply]
      by_cases hk : k = i <;> simp [hk]
    · ext k
      simp only [τ, SignedPerm.apply, Equiv.refl_symm, Equiv.refl_apply, Pi.neg_apply, unitStep]
      by_cases hk : k = i <;> simp [hk]
  · let τ : SignedPerm d :=
      { perm := Equiv.refl (Fin d)
        sign := fun k => if k = i then -1 else 1
        sign_sq := fun k => by by_cases hk : k = i <;> simp [hk] }
    refine ⟨τ, fun x => ?_, fun x => ?_, ?_⟩
    · have hdot_hh : latticeDot (-unitStep i) (-unitStep i) = 1 := by
        simp [latticeDot, unitStep]
      have hdot_xh : latticeDot x (-unitStep i) = -x i := by
        simp [latticeDot, unitStep]
      ext k
      simp only [reflectedSite, hdot_hh, hdot_xh, Int.ediv_one, τ, SignedPerm.apply,
        Equiv.refl_symm, Equiv.refl_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply,
        smul_eq_mul, unitStep]
      by_cases hk : k = i
      · simp [hk]; ring
      · simp [hk]
    · ext k
      dsimp [τ, SignedPerm.apply]
      by_cases hk : k = i <;> simp [hk]
    · ext k
      simp only [τ, SignedPerm.apply, Equiv.refl_symm, Equiv.refl_apply, Pi.neg_apply, unitStep]
      by_cases hk : k = i <;> simp [hk]
  · have hs2 : s * s = 1 := natAbs_eq_one_sq hs
    have ht2 : t * t = 1 := natAbs_eq_one_sq ht
    let τ : SignedPerm d :=
      { perm := Equiv.swap i j
        sign := fun k => if k = i ∨ k = j then -(s * t) else 1
        sign_sq := fun k => by
          by_cases hk : k = i ∨ k = j
          · simp only [hk, ↓reduceIte]
            calc (-(s * t)) * (-(s * t)) = (s * s) * (t * t) := by ring
              _ = 1 := by rw [hs2, ht2, one_mul]
          · simp [hk] }
    have hdot_hh : latticeDot (s • unitStep i + t • unitStep j)
        (s • unitStep i + t • unitStep j) = 2 := by
      unfold latticeDot
      have hterm : ∀ k : Fin d,
          ((s • unitStep i + t • unitStep j) k) * ((s • unitStep i + t • unitStep j) k) =
            (if k = i then s * s else 0) + (if k = j then t * t else 0) := by
        intro k
        by_cases hki : k = i
        · subst hki; simp [unitStep, hij]
        · by_cases hkj : k = j
          · subst hkj; simp [unitStep, hij.symm]
          · simp [unitStep, hki, hkj]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib]
      simp [hs2, ht2]
    have hdot_xh : ∀ x : Site d,
        latticeDot x (s • unitStep i + t • unitStep j) = s * x i + t * x j := by
      intro x
      unfold latticeDot
      have hterm : ∀ k : Fin d,
          x k * ((s • unitStep i + t • unitStep j) k) =
            (if k = i then s * x i else 0) + (if k = j then t * x j else 0) := by
        intro k
        by_cases hki : k = i
        · subst hki; simp [unitStep, hij, mul_comm]
        · by_cases hkj : k = j
          · subst hkj; simp [unitStep, hij.symm, mul_comm]
          · simp [unitStep, hki, hkj]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib]
      simp
    refine ⟨τ, fun x => ?_, fun x => ?_, ?_⟩
    · ext k
      rw [reflectedSite, hdot_hh, hdot_xh x,
        Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
      dsimp [τ, SignedPerm.apply]
      by_cases hki : k = i
      · subst hki
        simp only [true_or, ↓reduceIte, Equiv.swap_apply_left, unitStep, hij]
        calc x k - (s * x k + t * x j) * (s * 1 + t * 0)
            = (1 - s * s) * x k - (s * t) * x j := by ring
          _ = -(s * t) * x j := by rw [hs2]; ring
      · by_cases hkj : k = j
        · subst hkj
          simp only [or_true, ↓reduceIte, Equiv.swap_apply_right, unitStep, hij.symm]
          calc x k - (s * x i + t * x k) * (s * 0 + t * 1)
              = -(s * t) * x i + (1 - t * t) * x k := by ring
            _ = -(s * t) * x i := by rw [ht2]; ring
        · simp [hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj, unitStep]
    · ext k
      dsimp [τ, SignedPerm.apply]
      by_cases hki : k = i
      · subst hki
        simp only [true_or, or_true, ↓reduceIte, Equiv.swap_apply_left, Equiv.swap_apply_right]
        calc -(s * t) * (-(s * t) * x k) = (s * s) * (t * t) * x k := by ring
          _ = x k := by rw [hs2, ht2]; ring
      · by_cases hkj : k = j
        · subst hkj
          simp only [true_or, or_true, ↓reduceIte, Equiv.swap_apply_left, Equiv.swap_apply_right]
          calc -(s * t) * (-(s * t) * x k) = (s * s) * (t * t) * x k := by ring
            _ = x k := by rw [hs2, ht2]; ring
        · simp [hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]
    · ext k
      dsimp [τ, SignedPerm.apply]
      by_cases hki : k = i
      · subst hki
        simp only [true_or, ↓reduceIte, Equiv.swap_apply_left, unitStep, hij, hij.symm]
        calc -(s * t) * (s * 0 + t * 1) = -s * (t * t) := by ring
          _ = -(s * 1 + t * 0) := by rw [ht2]; ring
      · by_cases hkj : k = j
        · subst hkj
          simp only [or_true, ↓reduceIte, Equiv.swap_apply_right, unitStep, hij, hij.symm]
          calc -(s * t) * (s * 1 + t * 0) = -(s * s) * t := by ring
            _ = -(s * 0 + t * 1) := by rw [hs2]; ring
        · simp [hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj, unitStep]

/-- Proof of `ReflectionSymmetry (twoPoint μ)` from signed coordinate permutation invariance. -/
theorem twoPoint_reflectionSymmetry
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (u : Spin n)
    (β : ℝ) (hβ : 0 < β) (hc : β ≤ betaC d n u)
    (μ : Measure (Config d n)) (hg : IsZeroFieldGibbsState β μ) (hs : IsStationary μ) :
    ReflectionSymmetry (twoPoint μ) := by
  intro h hh m x y
  obtain ⟨τ, hτ_eq, hτ_inv, hτ_h⟩ := exists_signedPerm_reflectedSite hh
  have hinv_τ := twoPoint_apply_signedPerm d n hd hn u β hβ hc μ hg hs τ
    (y - reflectedSite h x + m • h)
  have hinv_neg := twoPoint_apply_signedPerm d n hd hn u β hβ hc μ hg hs (negSignedPerm d)
    (x - reflectedSite h y + m • h)
  rw [negSignedPerm_apply] at hinv_neg
  have hrew : τ.apply (y - reflectedSite h x + m • h) = -(x - reflectedSite h y + m • h) := by
    rw [τ.apply_add, τ.apply_sub, hτ_eq x, hτ_inv x, ← hτ_eq y, τ.apply_nsmul, hτ_h]
    ext k; simp; ring
  rw [← hinv_τ, hrew, hinv_neg]

/-! ### Canonical First Two Coordinates and Normal Reduction -/

private def fin0 (d : ℕ) (hd : 3 ≤ d) : Fin d := ⟨0, by omega⟩

private def fin1 (d : ℕ) (hd : 3 ≤ d) : Fin d := ⟨1, by omega⟩

private lemma fin0_ne_fin1 {d : ℕ} (hd : 3 ≤ d) : fin0 d hd ≠ fin1 d hd := by
  intro heq
  have := congrArg Fin.val heq
  dsimp [fin0, fin1] at this
  omega

private def axialNormal (d : ℕ) (hd : 3 ≤ d) : Site d :=
  unitStep (fin0 d hd)

private def diagNormal (d : ℕ) (hd : 3 ≤ d) : Site d :=
  unitStep (fin0 d hd) + unitStep (fin1 d hd)

private lemma latticeDot_axialNormal_self {d : ℕ} (hd : 3 ≤ d) :
    latticeDot (axialNormal d hd) (axialNormal d hd) = 1 := by
  simp [axialNormal, latticeDot, unitStep]

private lemma latticeDot_axialNormal {d : ℕ} (hd : 3 ≤ d) (z : Site d) :
    latticeDot z (axialNormal d hd) = z (fin0 d hd) := by
  simp [axialNormal, latticeDot, unitStep]

private lemma latticeDot_diagNormal_self {d : ℕ} (hd : 3 ≤ d) :
    latticeDot (diagNormal d hd) (diagNormal d hd) = 2 := by
  have hi₀₁ := fin0_ne_fin1 hd
  unfold latticeDot diagNormal
  have hterm : ∀ k : Fin d,
      ((unitStep (fin0 d hd) + unitStep (fin1 d hd)) k) *
        ((unitStep (fin0 d hd) + unitStep (fin1 d hd)) k) =
        (if k = fin0 d hd then (1 : ℤ) else 0) + (if k = fin1 d hd then 1 else 0) := by
    intro k
    by_cases hk0 : k = fin0 d hd
    · subst hk0; simp [unitStep, hi₀₁]
    · by_cases hk1 : k = fin1 d hd
      · subst hk1; simp [unitStep, hi₀₁.symm]
      · simp [unitStep, hk0, hk1]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  simp

private lemma latticeDot_diagNormal {d : ℕ} (hd : 3 ≤ d) (z : Site d) :
    latticeDot z (diagNormal d hd) = z (fin0 d hd) + z (fin1 d hd) := by
  have hi₀₁ := fin0_ne_fin1 hd
  unfold latticeDot diagNormal
  have hterm : ∀ k : Fin d,
      z k * ((unitStep (fin0 d hd) + unitStep (fin1 d hd)) k) =
        (if k = fin0 d hd then z (fin0 d hd) else 0) +
          (if k = fin1 d hd then z (fin1 d hd) else 0) := by
    intro k
    by_cases hk0 : k = fin0 d hd
    · subst hk0; simp [unitStep, hi₀₁]
    · by_cases hk1 : k = fin1 d hd
      · subst hk1; simp [unitStep, hi₀₁.symm]
      · simp [unitStep, hk0, hk1]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  simp

private lemma exists_signedPerm_to_canonical {d : ℕ} (hd : 3 ≤ d) {h : Site d}
    (hh : ReflectionNormal h) :
    (∃ τ : SignedPerm d, h = τ.apply (axialNormal d hd)) ∨
    (∃ τ : SignedPerm d, h = τ.apply (diagNormal d hd)) := by
  have hi₀₁ := fin0_ne_fin1 hd
  rcases hh with ⟨i, rfl | rfl⟩ | ⟨i, j, hij, s, t, hs, ht, rfl⟩
  · left
    let τ : SignedPerm d :=
      { perm := Equiv.swap (fin0 d hd) i
        sign := fun _ => 1
        sign_sq := fun _ => by norm_num }
    refine ⟨τ, ?_⟩
    ext k
    dsimp [τ, SignedPerm.apply, axialNormal, unitStep]
    by_cases hk : k = i
    · subst hk; simp
    · have hswap : Equiv.swap (fin0 d hd) i k ≠ fin0 d hd := by
        intro h'
        have := (Equiv.swap (fin0 d hd) i).injective
          (h'.trans (Equiv.swap_apply_right (fin0 d hd) i).symm)
        exact hk this
      simp [hk, hswap]
  · left
    let τ : SignedPerm d :=
      { perm := Equiv.swap (fin0 d hd) i
        sign := fun _ => -1
        sign_sq := fun _ => by norm_num }
    refine ⟨τ, ?_⟩
    ext k
    dsimp [τ, SignedPerm.apply, axialNormal, unitStep]
    by_cases hk : k = i
    · subst hk; simp
    · have hswap : Equiv.swap (fin0 d hd) i k ≠ fin0 d hd := by
        intro h'
        have := (Equiv.swap (fin0 d hd) i).injective
          (h'.trans (Equiv.swap_apply_right (fin0 d hd) i).symm)
        exact hk this
      simp [hk, hswap]
  · right
    have hs2 : s * s = 1 := natAbs_eq_one_sq hs
    have ht2 : t * t = 1 := natAbs_eq_one_sq ht
    let π₁ : Equiv.Perm (Fin d) := Equiv.swap (fin0 d hd) i
    let j' : Fin d := π₁ j
    have hj'₀ : j' ≠ fin0 d hd := by
      dsimp [j', π₁]
      intro h'
      have := (Equiv.swap (fin0 d hd) i).injective
        (h'.trans (Equiv.swap_apply_right (fin0 d hd) i).symm)
      exact hij this.symm
    let π₂ : Equiv.Perm (Fin d) := Equiv.swap (fin1 d hd) j'
    let π : Equiv.Perm (Fin d) := π₂.trans π₁
    have hπ₀ : π (fin0 d hd) = i := by
      dsimp [π, π₁, π₂]
      rw [Equiv.swap_apply_of_ne_of_ne hi₀₁ hj'₀.symm, Equiv.swap_apply_left]
    have hπ₁ : π (fin1 d hd) = j := by
      dsimp [π, π₁, π₂, j']
      rw [Equiv.swap_apply_left, Equiv.swap_apply_self]
    let τ : SignedPerm d :=
      { perm := π
        sign := fun k => if k = i then s else if k = j then t else 1
        sign_sq := fun k => by
          by_cases hki : k = i
          · subst hki; simp [hs2]
          · by_cases hkj : k = j
            · subst hkj; simp [hij.symm, ht2]
            · simp [hki, hkj] }
    refine ⟨τ, ?_⟩
    ext k
    change (s • unitStep i + t • unitStep j) k =
      τ.sign k * (unitStep (fin0 d hd) (π.symm k) + unitStep (fin1 d hd) (π.symm k))
    by_cases hki : k = i
    · subst hki
      have hsymm0 : π.symm k = fin0 d hd := by rw [← hπ₀, Equiv.symm_apply_apply]
      simp [τ, hsymm0, hij, unitStep, hi₀₁]
    · by_cases hkj : k = j
      · subst hkj
        have hsymm1 : π.symm k = fin1 d hd := by rw [← hπ₁, Equiv.symm_apply_apply]
        simp [τ, hki, hsymm1, unitStep, hi₀₁.symm]
      · have hsymm0 : π.symm k ≠ fin0 d hd :=
          fun h' => hki (by rw [← hπ₀, ← h', Equiv.apply_symm_apply])
        have hsymm1 : π.symm k ≠ fin1 d hd :=
          fun h' => hkj (by rw [← hπ₁, ← h', Equiv.apply_symm_apply])
        simp [τ, hki, hkj, hsymm0, hsymm1, unitStep]

/-- By `B_d`-invariance and lattice translations, `ReflectionBound G` reduces to three canonical
cases:
1. Axial through-sites: `h = e_0`, `m = 0`.
2. Axial between-sites: `h = e_0`, `m = 1`.
3. Diagonal through-sites: `h = e_0 + e_1`, `m = 0`. -/
private lemma reflectionBound_of_canonical {d : ℕ} (hd : 3 ≤ d) (G : Site d → ℝ)
    (hG_inv : ∀ (τ : SignedPerm d) (z : Site d), G (τ.apply z) = G z)
    (h_axial0 : ∀ (N : ℕ) (y : Fin N → Site d),
      (∀ r, 0 ≤ latticeDot (y r) (axialNormal d hd)) → ∀ c : Fin N → ℝ,
        0 ≤ ∑ i, ∑ j, c i * c j * G (y j - reflectedSite (axialNormal d hd) (y i)))
    (h_axial1 : ∀ (N : ℕ) (y : Fin N → Site d),
      (∀ r, 0 ≤ latticeDot (y r) (axialNormal d hd)) → ∀ c : Fin N → ℝ,
        0 ≤ ∑ i, ∑ j, c i * c j *
          G (y j - reflectedSite (axialNormal d hd) (y i) + axialNormal d hd))
    (h_diag0 : ∀ (N : ℕ) (y : Fin N → Site d),
      (∀ r, 0 ≤ latticeDot (y r) (diagNormal d hd)) → ∀ c : Fin N → ℝ,
        0 ≤ ∑ i, ∑ j, c i * c j * G (y j - reflectedSite (diagNormal d hd) (y i))) :
    ReflectionBound G := by
  have hi₀₁ := fin0_ne_fin1 hd
  intro h hh m N y hy c
  rcases exists_signedPerm_to_canonical hd hh with ⟨τ, rfl⟩ | ⟨τ, rfl⟩
  · let h₀ := axialNormal d hd
    let y' : Fin N → Site d := fun r => τ.symm.apply (y r)
    have hy' : ∀ r, 0 ≤ latticeDot (y' r) h₀ := by
      intro r
      rw [← τ.latticeDot_apply, τ.apply_symm_apply]
      exact hy r
    have hpull : ∀ i j : Fin N,
        G (y j - reflectedSite (τ.apply h₀) (y i) + m • τ.apply h₀) =
          G (y' j - reflectedSite h₀ (y' i) + m • h₀) := by
      intro i j
      rw [← hG_inv τ (y' j - reflectedSite h₀ (y' i) + m • h₀),
        τ.apply_add, τ.apply_sub, ← τ.reflectedSite_apply, τ.apply_nsmul,
        τ.apply_symm_apply, τ.apply_symm_apply]
    have hall : (∑ i, ∑ j, c i * c j *
        G (y j - reflectedSite (τ.apply h₀) (y i) + m • τ.apply h₀)) =
        ∑ i, ∑ j, c i * c j * G (y' j - reflectedSite h₀ (y' i) + m • h₀) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        congrArg (fun z => c i * c j * z) (hpull i j)
    refine le_trans (b := ∑ i, ∑ j, c i * c j * G (y' j - reflectedSite h₀ (y' i) + m • h₀)) ?_ hall.symm.le
    let q : ℕ := m / 2
    let y'' : Fin N → Site d := fun r => y' r + q • h₀
    have hdot_h₀ : latticeDot h₀ h₀ = 1 := latticeDot_axialNormal_self hd
    have hy'' : ∀ r, 0 ≤ latticeDot (y'' r) h₀ := by
      intro r
      dsimp [y'', h₀]
      rw [latticeDot_axialNormal]
      have := hy' r
      dsimp [h₀] at this
      rw [latticeDot_axialNormal] at this
      have h00 : unitStep (fin0 d hd) (fin0 d hd) = 1 := ite_eq_left rfl
      change 0 ≤ y' r (fin0 d hd) + q • unitStep (fin0 d hd) (fin0 d hd)
      rw [h00, nsmul_one]
      omega
    have href_shift : ∀ z : Site d,
        reflectedSite h₀ (z + q • h₀) = reflectedSite h₀ z - q • h₀ := by
      intro z
      unfold reflectedSite
      dsimp [h₀]
      rw [latticeDot_axialNormal_self, latticeDot_axialNormal, latticeDot_axialNormal,
        Int.ediv_one, Int.ediv_one]
      ext k
      change (z k + q • unitStep (fin0 d hd) k) -
          2 * (z (fin0 d hd) + q • unitStep (fin0 d hd) (fin0 d hd)) * unitStep (fin0 d hd) k =
        (z k - 2 * z (fin0 d hd) * unitStep (fin0 d hd) k) - q • unitStep (fin0 d hd) k
      simp only [unitStep, eq_self, ↓reduceIte, nsmul_eq_mul]
      ring
    have hm_decomp : 2 * q + m % 2 = m := Nat.div_add_mod m 2
    rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
    · have hshift_eq : ∀ i j : Fin N,
          y' j - reflectedSite h₀ (y' i) + m • h₀ = y'' j - reflectedSite h₀ (y'' i) := by
        intro i j
        dsimp [y'']
        rw [href_shift (y' i)]
        have hm2 : m = 2 * q := by omega
        rw [hm2]
        ext k
        change y' j k - reflectedSite h₀ (y' i) k + ((2 * q : ℕ) : ℤ) * h₀ k =
          (y' j k + (q : ℤ) * h₀ k) - (reflectedSite h₀ (y' i) k - (q : ℤ) * h₀ k)
        push_cast; ring
      simp_rw [hshift_eq]
      exact h_axial0 N y'' hy'' c
    · have hshift_eq : ∀ i j : Fin N,
          y' j - reflectedSite h₀ (y' i) + m • h₀ =
            y'' j - reflectedSite h₀ (y'' i) + h₀ := by
        intro i j
        dsimp [y'']
        rw [href_shift (y' i)]
        have hm2 : m = 2 * q + 1 := by omega
        rw [hm2]
        ext k
        change y' j k - reflectedSite h₀ (y' i) k + ((2 * q + 1 : ℕ) : ℤ) * h₀ k =
          (y' j k + (q : ℤ) * h₀ k) - (reflectedSite h₀ (y' i) k - (q : ℤ) * h₀ k) + h₀ k
        push_cast; ring
      simp_rw [hshift_eq]
      exact h_axial1 N y'' hy'' c
  · let h₁ := diagNormal d hd
    let y' : Fin N → Site d := fun r => τ.symm.apply (y r)
    have hy' : ∀ r, 0 ≤ latticeDot (y' r) h₁ := by
      intro r
      rw [← τ.latticeDot_apply, τ.apply_symm_apply]
      exact hy r
    have hpull : ∀ i j : Fin N,
        G (y j - reflectedSite (τ.apply h₁) (y i) + m • τ.apply h₁) =
          G (y' j - reflectedSite h₁ (y' i) + m • h₁) := by
      intro i j
      rw [← hG_inv τ (y' j - reflectedSite h₁ (y' i) + m • h₁),
        τ.apply_add, τ.apply_sub, ← τ.reflectedSite_apply, τ.apply_nsmul,
        τ.apply_symm_apply, τ.apply_symm_apply]
    have hall : (∑ i, ∑ j, c i * c j *
        G (y j - reflectedSite (τ.apply h₁) (y i) + m • τ.apply h₁)) =
        ∑ i, ∑ j, c i * c j * G (y' j - reflectedSite h₁ (y' i) + m • h₁) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        congrArg (fun z => c i * c j * z) (hpull i j)
    refine le_trans (b := ∑ i, ∑ j, c i * c j * G (y' j - reflectedSite h₁ (y' i) + m • h₁)) ?_ hall.symm.le
    let e₀ : Site d := unitStep (fin0 d hd)
    let e₁ : Site d := unitStep (fin1 d hd)
    let y'' : Fin N → Site d := fun r => y' r + m • e₀
    have hy'' : ∀ r, 0 ≤ latticeDot (y'' r) h₁ := by
      intro r
      dsimp [y'', h₁]
      rw [latticeDot_diagNormal]
      have := hy' r
      dsimp [h₁] at this
      rw [latticeDot_diagNormal] at this
      have h00 : e₀ (fin0 d hd) = 1 := ite_eq_left rfl
      have h01 : e₀ (fin1 d hd) = 0 := ite_eq_right hi₀₁.symm
      change 0 ≤ (y' r (fin0 d hd) + m • e₀ (fin0 d hd)) +
        (y' r (fin1 d hd) + m • e₀ (fin1 d hd))
      rw [h00, h01, nsmul_one, smul_zero, add_zero]
      omega
    have href_shift : ∀ z : Site d,
        reflectedSite h₁ (z + m • e₀) = reflectedSite h₁ z - m • e₁ := by
      intro z
      unfold reflectedSite
      dsimp [h₁]
      rw [latticeDot_diagNormal_self, latticeDot_diagNormal, latticeDot_diagNormal,
        Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0),
        Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
      ext k
      have he00 : (z + m • e₀) (fin0 d hd) = z (fin0 d hd) + m := by
        change z (fin0 d hd) + m • unitStep (fin0 d hd) (fin0 d hd) = _
        simp [unitStep]
      have he01 : (z + m • e₀) (fin1 d hd) = z (fin1 d hd) := by
        change z (fin1 d hd) + m • unitStep (fin0 d hd) (fin1 d hd) = _
        simp [unitStep, hi₀₁.symm]
      rw [he00, he01]
      change (z k + m • e₀ k) - (z (fin0 d hd) + (m : ℤ) + z (fin1 d hd)) * (e₀ k + e₁ k) =
        (z k - (z (fin0 d hd) + z (fin1 d hd)) * (e₀ k + e₁ k)) - m • e₁ k
      simp only [nsmul_eq_mul]
      ring
    have hshift_eq : ∀ i j : Fin N,
        y' j - reflectedSite h₁ (y' i) + m • h₁ = y'' j - reflectedSite h₁ (y'' i) := by
      intro i j
      dsimp [y'']
      rw [href_shift (y' i)]
      ext k
      change y' j k - reflectedSite h₁ (y' i) k + (m : ℤ) * (e₀ k + e₁ k) =
        (y' j k + (m : ℤ) * e₀ k) - (reflectedSite h₁ (y' i) k - (m : ℤ) * e₁ k)
      ring
    simp_rw [hshift_eq]
    exact h_diag0 N y'' hy'' c

end SignedPermutations

/-! ### Finite Abelian Periodic Quotients, DLR Local Limits, and Quadratic-Form Decomposition -/

section QuotientGibbs

private def quotNeighbors {d : ℕ} {V : Type*} [AddCommGroup V] [DecidableEq V]
    (proj : Site d →+ V) (u : V) : Finset V :=
  (Finset.univ : Finset (Fin d)).biUnion (fun i => {u + proj (unitStep i), u - proj (unitStep i)})

private def quotEdges {d : ℕ} {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
    (proj : Site d →+ V) : Finset (Sym2 V) :=
  (Finset.univ : Finset V).biUnion (fun u => (quotNeighbors proj u).image (fun v => s(u, v)))

private def quotEnergy {d n : ℕ} {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
    (proj : Site d →+ V) (β : ℝ) (σ : V → Spin n) : ℝ :=
  β * ∑ e ∈ quotEdges proj,
    Sym2.lift ⟨fun u v => spinDot (σ u) (σ v), fun _ _ => spinDot_symm _ _⟩ e

private def quotRef (V : Type*) [Fintype V] (n : ℕ) : Measure (V → Spin n) :=
  Measure.pi (fun _ : V => uniformSpin n)

private def quotSpinLaw {d : ℕ} {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
    (proj : Site d →+ V) (n : ℕ) (β : ℝ) : Measure (V → Spin n) :=
  (quotRef V n).tilted (quotEnergy proj β)

private def quotToConfig {d n : ℕ} {V : Type*} [AddCommGroup V]
    (proj : Site d →+ V) (σ : V → Spin n) : Config d n :=
  fun x => σ (proj x)

private def quotMeasure {d : ℕ} {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
    (proj : Site d →+ V) (n : ℕ) (β : ℝ) : Measure (Config d n) :=
  (quotSpinLaw proj n β).map (quotToConfig proj)

private lemma continuous_quotEnergy {d n : ℕ} {V : Type*}
    [AddCommGroup V] [Fintype V] [DecidableEq V] (proj : Site d →+ V) (β : ℝ) :
    Continuous (quotEnergy (n := n) proj β) := by
  unfold quotEnergy
  refine continuous_const.mul (continuous_finsetSum _ fun e _ => ?_)
  induction e using Sym2.ind with
  | _ u v =>
    exact continuous_spinDot.comp
      ((continuous_apply u : Continuous fun σ : V → Spin n => σ u).prodMk (continuous_apply v))

private lemma continuous_quotToConfig {d n : ℕ} {V : Type*} [AddCommGroup V]
    (proj : Site d →+ V) :
    Continuous (quotToConfig (n := n) proj) :=
  continuous_pi fun x => continuous_apply (proj x)

private instance quotRef_isProbabilityMeasure (V : Type*) [Fintype V] (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (quotRef V n) := by
  unfold quotRef; infer_instance

private instance quotSpinLaw_isProbabilityMeasure {d : ℕ} {V : Type*}
    [AddCommGroup V] [Fintype V] [DecidableEq V] (proj : Site d →+ V) (n : ℕ) [NeZero n] (β : ℝ) :
    IsProbabilityMeasure (quotSpinLaw proj n β) := by
  unfold quotSpinLaw
  have hcont : Continuous (fun σ : V → Spin n => Real.exp (quotEnergy proj β σ)) :=
    Real.continuous_exp.comp (continuous_quotEnergy proj β)
  exact isProbabilityMeasure_tilted
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

private instance quotMeasure_isProbabilityMeasure {d : ℕ} {V : Type*}
    [AddCommGroup V] [Fintype V] [DecidableEq V] (proj : Site d →+ V) (n : ℕ) [NeZero n] (β : ℝ) :
    IsProbabilityMeasure (quotMeasure proj n β) := by
  unfold quotMeasure
  refine ⟨?_⟩
  rw [Measure.map_apply (continuous_quotToConfig proj).measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

private lemma quotMeasure_isStationary {d : ℕ} {V : Type*}
    [AddCommGroup V] [Fintype V] [DecidableEq V] (proj : Site d →+ V) (n : ℕ) [NeZero n] (β : ℝ) :
    IsStationary (quotMeasure proj n β) := by
  intro z
  let w : V := proj z
  let shiftV : (V → Spin n) → (V → Spin n) := fun σ u => σ (u + w)
  have hcont_sV : Continuous shiftV := continuous_pi fun u => continuous_apply (u + w)
  have hpi_inv : (quotRef V n).map shiftV = quotRef V n := by
    have hmp := measurePreserving_piCongrLeft (α := fun _ : V => Spin n)
      (fun _ : V => uniformSpin n) (Equiv.addRight w).symm
    have heq : (MeasurableEquiv.piCongrLeft (fun _ : V => Spin n) (Equiv.addRight w).symm :
        (V → Spin n) → (V → Spin n)) = shiftV := by
      funext σ u
      simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, shiftV]
    unfold quotRef
    rw [← heq]
    exact hmp.map_eq
  have hedges_shift : (quotEdges proj).image (Sym2.map (· + w)) = quotEdges proj := by
    ext e
    simp only [Finset.mem_image, quotEdges, Finset.mem_biUnion, Finset.mem_univ, true_and,
      quotNeighbors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨e', ⟨u, v, ⟨i, rfl | rfl⟩, rfl⟩, rfl⟩
      · refine ⟨u + w, (u + proj (unitStep i)) + w, ⟨i, Or.inl ?_⟩, rfl⟩
        abel
      · refine ⟨u + w, (u - proj (unitStep i)) + w, ⟨i, Or.inr ?_⟩, rfl⟩
        abel
    · rintro ⟨u', v', ⟨i, rfl | rfl⟩, rfl⟩
      · refine ⟨s(u' - w, (u' - w) + proj (unitStep i)),
          ⟨u' - w, (u' - w) + proj (unitStep i), ⟨i, Or.inl rfl⟩, rfl⟩, ?_⟩
        change s((u' - w) + w, ((u' - w) + proj (unitStep i)) + w) = s(u', u' + proj (unitStep i))
        have h1 : (u' - w) + w = u' := sub_add_cancel u' w
        have h2 : ((u' - w) + proj (unitStep i)) + w = u' + proj (unitStep i) := by abel
        rw [h1, h2]
      · refine ⟨s(u' - w, (u' - w) - proj (unitStep i)),
          ⟨u' - w, (u' - w) - proj (unitStep i), ⟨i, Or.inr rfl⟩, rfl⟩, ?_⟩
        change s((u' - w) + w, ((u' - w) - proj (unitStep i)) + w) = s(u', u' - proj (unitStep i))
        have h1 : (u' - w) + w = u' := sub_add_cancel u' w
        have h2 : ((u' - w) - proj (unitStep i)) + w = u' - proj (unitStep i) := by abel
        rw [h1, h2]
  have henergy_inv : ∀ σ : V → Spin n, quotEnergy proj β (shiftV σ) = quotEnergy proj β σ := by
    intro σ
    unfold quotEnergy
    congr 1
    conv_rhs => rw [← hedges_shift]
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun e _ => ?_
      induction e using Sym2.ind with
      | _ u v => rfl
    · intro e₁ _ e₂ _ heq
      induction e₁ using Sym2.ind with
      | _ a b =>
        induction e₂ using Sym2.ind with
        | _ c e =>
          change s(a + w, b + w) = s(c + w, e + w) at heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [add_right_cancel h1, add_right_cancel h2]
          · rw [add_right_cancel h1, add_right_cancel h2, Sym2.eq_swap]
  have hlaw_inv : (quotSpinLaw proj n β).map shiftV = quotSpinLaw proj n β :=
    tilted_map_of_measurePreserving (quotRef V n) shiftV hcont_sV.measurable hpi_inv
      (quotEnergy proj β) (continuous_quotEnergy proj β).measurable henergy_inv
  have hm_sh : Measurable (shiftSite (d := d) (n := n) z) :=
    measurable_pi_iff.mpr fun x => measurable_pi_apply (x + z)
  have hm_q2c : Measurable (quotToConfig (n := n) proj) := (continuous_quotToConfig proj).measurable
  unfold quotMeasure
  rw [Measure.map_map hm_sh hm_q2c]
  have hcomm : shiftSite z ∘ quotToConfig (n := n) proj = quotToConfig proj ∘ shiftV := by
    funext σ x
    dsimp [shiftSite, quotToConfig, shiftV, w]
    rw [proj.map_add]
  rw [hcomm, ← Measure.map_map hm_q2c hcont_sV.measurable, hlaw_inv]

/-- Finite-volume DLR identity on any finite abelian periodic quotient whose shortest nonzero
period has `linfNorm ≥ L`. -/
private lemma quotMeasure_gibbs_eq {d n L : ℕ} [NeZero n] {V : Type*}
    [AddCommGroup V] [Fintype V] [DecidableEq V]
    (proj : Site d →+ V)
    (hper : ∀ z : Site d, proj z = 0 → linfNorm z < L → z = 0)
    (β : ℝ) (Λ Δ : Finset (Site d)) (hΛΔ : Λ ⊆ Δ)
    (f : (Δ → Spin n) → ℝ) (hf : Continuous f)
    (hL : 2 * ((Δ ∪ Λ.biUnion nnNeighbors).sup linfNorm + 2) < L) :
    ∫ ω, f (Δ.restrict ω) ∂(quotMeasure proj n β) =
      ∫ ω, (∫ ω', f (Δ.restrict ω') ∂(zeroFieldGibbsKernel β Λ ω))
        ∂(quotMeasure proj n β) := by
  let Γ : Finset (Site d) := Δ ∪ Λ.biUnion nnNeighbors
  let M : ℕ := Γ.sup linfNorm
  have hproj_inj : Set.InjOn proj (Γ : Set (Site d)) := by
    intro x hx y hy hxy
    have hker : proj (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hnorm : linfNorm (x - y) < L := by
      have hle : linfNorm (x - y) ≤ 2 * M := by
        unfold linfNorm
        refine Finset.sup_le fun i _ => ?_
        have hx_le : (x i).natAbs ≤ M :=
          (Finset.le_sup (f := fun j : Fin d => (x j).natAbs) (Finset.mem_univ i)).trans
            (Finset.le_sup (f := linfNorm) hx)
        have hy_le : (y i).natAbs ≤ M :=
          (Finset.le_sup (f := fun j : Fin d => (y j).natAbs) (Finset.mem_univ i)).trans
            (Finset.le_sup (f := linfNorm) hy)
        have hsub : ((x - y) i).natAbs ≤ (x i).natAbs + (y i).natAbs := by
          have : (x - y) i = x i - y i := rfl
          rw [this]; omega
        omega
      dsimp only [M, Γ] at hle
      omega
    exact sub_eq_zero.mp (hper (x - y) hker hnorm)
  have hΛΓ : ∀ x ∈ Λ, x ∈ Γ := fun x hx => Finset.mem_union_left _ (hΛΔ hx)
  have hΔΓ : ∀ x ∈ Δ, x ∈ Γ := fun x hx => Finset.mem_union_left _ hx
  have hnbΓ : ∀ x ∈ Λ, ∀ y ∈ nnNeighbors x, y ∈ Γ := fun x hx y hy =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hx, hy⟩)
  let S : Finset V := Λ.image proj
  let pS : V → Prop := fun t => decide (t ∈ S) = true
  let eS : Λ ≃ {t : V // pS t} := Equiv.ofBijective
    (fun x => ⟨proj x.1, decide_eq_true (Finset.mem_image_of_mem proj x.2)⟩)
    ⟨fun x y h => Subtype.ext (hproj_inj (hΛΓ x.1 x.2) (hΛΓ y.1 y.2) (congrArg Subtype.val h)),
     fun ⟨y, hy⟩ => by
       rcases Finset.mem_image.mp (of_decide_eq_true hy) with ⟨x, hx, rfl⟩
       exact ⟨⟨x, hx⟩, rfl⟩⟩
  let em : (V → Spin n) ≃ᵐ (Λ → Spin n) × ({t : V // ¬ pS t} → Spin n) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V => Spin n) pS).trans
      ((MeasurableEquiv.piCongrLeft (fun _ : Λ => Spin n) eS.symm).prodCongr
        (MeasurableEquiv.refl _))
  let μ_out : Measure ({t : V // ¬ pS t} → Spin n) :=
    Measure.pi (fun _ : {t : V // ¬ pS t} => uniformSpin n)
  have hmap_em : (quotRef V n).map em = (refMeasure Λ n).prod μ_out := by
    have hmp1 := measurePreserving_piEquivPiSubtypeProd (fun _ : V => uniformSpin n) pS
    have hmp2 := (measurePreserving_piCongrLeft (α := fun _ : Λ => Spin n)
      (fun _ : Λ => uniformSpin n) eS.symm).prod (MeasurePreserving.id μ_out)
    exact (hmp2.comp hmp1).map_eq
  let E_in : Finset (Sym2 V) := (quotEdges proj).filter (fun e => ∃ t ∈ S, t ∈ e)
  let E_out : Finset (Sym2 V) := (quotEdges proj).filter (fun e => ¬ ∃ t ∈ S, t ∈ e)
  have hE_in_eq : (touchingEdges Λ).image (Sym2.map proj) = E_in := by
    ext e
    simp only [Finset.mem_image, touchingEdges, Finset.mem_biUnion, nnNeighbors, Finset.mem_insert,
      Finset.mem_singleton, E_in, Finset.mem_filter, quotEdges, quotNeighbors, Finset.mem_univ,
      true_and, S]
    constructor
    · rintro ⟨e', ⟨x, hxΛ, y, ⟨i, rfl | rfl⟩, rfl⟩, rfl⟩
      · refine ⟨⟨proj x, proj (x + unitStep i), ⟨i, Or.inl (proj.map_add x (unitStep i))⟩, rfl⟩,
          ⟨proj x, ⟨x, hxΛ, rfl⟩, Sym2.mem_mk_left _ _⟩⟩
      · refine ⟨⟨proj x, proj (x - unitStep i), ⟨i, Or.inr (map_sub proj x (unitStep i))⟩, rfl⟩,
          ⟨proj x, ⟨x, hxΛ, rfl⟩, Sym2.mem_mk_left _ _⟩⟩
    · rintro ⟨⟨u, v, ⟨i, hvu | hvu⟩, rfl⟩, ⟨t, ⟨x, hxΛ, rfl⟩, hte⟩⟩
      · rcases Sym2.mem_iff.mp hte with rfl | rfl
        · refine ⟨s(x, x + unitStep i), ⟨x, hxΛ, x + unitStep i, ⟨i, Or.inl rfl⟩, rfl⟩, ?_⟩
          change s(proj x, proj (x + unitStep i)) = s(proj x, v)
          rw [hvu, proj.map_add]
        · have hu : u = proj (x - unitStep i) := by
            rw [map_sub]; exact eq_sub_of_add_eq hvu.symm
          refine ⟨s(x, x - unitStep i), ⟨x, hxΛ, x - unitStep i, ⟨i, Or.inr rfl⟩, rfl⟩, ?_⟩
          change s(proj x, proj (x - unitStep i)) = s(u, proj x)
          rw [← hu, Sym2.eq_swap]
      · rcases Sym2.mem_iff.mp hte with rfl | rfl
        · refine ⟨s(x, x - unitStep i), ⟨x, hxΛ, x - unitStep i, ⟨i, Or.inr rfl⟩, rfl⟩, ?_⟩
          change s(proj x, proj (x - unitStep i)) = s(proj x, v)
          rw [hvu, map_sub]
        · have hu : u = proj (x + unitStep i) := by
            rw [proj.map_add]; exact eq_add_of_sub_eq hvu.symm
          refine ⟨s(x, x + unitStep i), ⟨x, hxΛ, x + unitStep i, ⟨i, Or.inl rfl⟩, rfl⟩, ?_⟩
          change s(proj x, proj (x + unitStep i)) = s(u, proj x)
          rw [← hu, Sym2.eq_swap]
  have hmemΓ_touch : ∀ e ∈ touchingEdges Λ, ∀ v ∈ e, v ∈ Γ := by
    intro e he v hv
    rcases Finset.mem_biUnion.mp he with ⟨x0, hxΛ, hye⟩
    rcases Finset.mem_image.mp hye with ⟨y0, hy0, rfl⟩
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact hΛΓ _ hxΛ
    · exact hnbΓ _ hxΛ _ hy0
  have hmap_inj : Set.InjOn (Sym2.map proj) (touchingEdges Λ : Set (Sym2 (Site d))) := by
    intro e₁ he₁ e₂ he₂ heq
    induction e₁ using Sym2.ind with
    | _ a b =>
      induction e₂ using Sym2.ind with
      | _ c e =>
        change s(proj a, proj b) = s(proj c, proj e) at heq
        rw [Sym2.eq_iff] at heq
        have ha : a ∈ Γ := hmemΓ_touch _ he₁ a (Sym2.mem_mk_left _ _)
        have hb : b ∈ Γ := hmemΓ_touch _ he₁ b (Sym2.mem_mk_right _ _)
        have hc : c ∈ Γ := hmemΓ_touch _ he₂ c (Sym2.mem_mk_left _ _)
        have he' : e ∈ Γ := hmemΓ_touch _ he₂ e (Sym2.mem_mk_right _ _)
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hproj_inj ha hc h1, hproj_inj hb he' h2]
        · rw [hproj_inj ha he' h1, hproj_inj hb hc h2, Sym2.eq_swap]
  have hspin_ne : Nonempty (Spin n) := by
    refine ⟨⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ (1 : ℝ), ?_⟩⟩
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single, Real.norm_eq_abs, abs_one]
  obtain ⟨s₀⟩ := hspin_ne
  let σ₀ : Λ → Spin n := fun _ => s₀
  let ωOf : ({t : V // ¬ pS t} → Spin n) → Config d n :=
    fun τ => quotToConfig proj (em.symm (σ₀, τ))
  have hagree_Γ : ∀ (σ : Λ → Spin n) (τ : {t : V // ¬ pS t} → Spin n)
      (x : Site d), x ∈ Γ →
      quotToConfig proj (em.symm (σ, τ)) x = glue Λ σ (ωOf τ) x := by
    intro σ τ x hxΓ
    unfold quotToConfig glue ωOf
    by_cases hxΛ : x ∈ Λ
    · simp only [hxΛ, ↓reduceDIte]
      have hmemS : pS (proj x) := decide_eq_true (Finset.mem_image_of_mem proj hxΛ)
      change (if h' : pS (proj x) then σ (eS.symm ⟨proj x, h'⟩) else τ ⟨proj x, h'⟩) = σ ⟨x, hxΛ⟩
      simp only [hmemS, ↓reduceDIte]
      have heS_eq : eS.symm ⟨proj x, hmemS⟩ = ⟨x, hxΛ⟩ := eS.symm_apply_apply ⟨x, hxΛ⟩
      rw [heS_eq]
    · simp only [hxΛ, ↓reduceDIte]
      have hnotS : ¬ pS (proj x) := by
        intro hmemS
        rcases Finset.mem_image.mp (of_decide_eq_true hmemS) with ⟨y, hyΛ, hyx⟩
        exact hxΛ (hproj_inj (hΛΓ y hyΛ) hxΓ hyx ▸ hyΛ)
      change (if h' : pS (proj x) then σ (eS.symm ⟨proj x, h'⟩) else τ ⟨proj x, h'⟩) =
        (if h' : pS (proj x) then σ₀ (eS.symm ⟨proj x, h'⟩) else τ ⟨proj x, h'⟩)
      simp [hnotS]
  let Eout : ({t : V // ¬ pS t} → Spin n) → ℝ := fun τ =>
    β * ∑ e ∈ E_out,
      Sym2.lift ⟨fun x y => spinDot (em.symm (σ₀, τ) x) (em.symm (σ₀, τ) y),
        fun _ _ => spinDot_symm _ _⟩ e
  have henergy_split : ∀ (σ : Λ → Spin n) (τ : {t : V // ¬ pS t} → Spin n),
      quotEnergy proj β (em.symm (σ, τ)) =
        edgeEnergy β Λ (glue Λ σ (ωOf τ)) + Eout τ := by
    intro σ τ
    unfold quotEnergy edgeEnergy Eout
    have hsum_split := (Finset.sum_filter_add_sum_filter_not (quotEdges proj)
      (fun e => ∃ t ∈ S, t ∈ e)
      (fun e => Sym2.lift ⟨fun x y => spinDot (em.symm (σ, τ) x) (em.symm (σ, τ) y),
        fun _ _ => spinDot_symm _ _⟩ e)).symm
    rw [hsum_split, mul_add]
    congr 1
    · congr 1
      change ∑ e ∈ E_in, _ = _
      rw [← hE_in_eq, Finset.sum_image hmap_inj]
      refine Finset.sum_congr rfl fun e he => ?_
      induction e using Sym2.ind with
      | _ x y =>
        change spinDot (em.symm (σ, τ) (proj x)) (em.symm (σ, τ) (proj y)) =
          spinDot (glue Λ σ (ωOf τ) x) (glue Λ σ (ωOf τ) y)
        exact congrArg₂ spinDot
          (hagree_Γ σ τ x (hmemΓ_touch _ he x (Sym2.mem_mk_left _ _)))
          (hagree_Γ σ τ y (hmemΓ_touch _ he y (Sym2.mem_mk_right _ _)))
    · congr 1
      refine Finset.sum_congr rfl fun e he => ?_
      have hnotS : ∀ t ∈ e, ¬ pS t :=
        fun t ht hS => (Finset.mem_filter.mp he).2 ⟨t, of_decide_eq_true hS, ht⟩
      induction e using Sym2.ind with
      | _ u v =>
        have hu : ¬ pS u := hnotS u (Sym2.mem_mk_left _ _)
        have hv : ¬ pS v := hnotS v (Sym2.mem_mk_right _ _)
        have h1 : em.symm (σ, τ) u = em.symm (σ₀, τ) u := by
          change (if h' : pS u then _ else τ ⟨u, h'⟩) = (if h' : pS u then _ else τ ⟨u, h'⟩)
          simp [hu]
        have h2 : em.symm (σ, τ) v = em.symm (σ₀, τ) v := by
          change (if h' : pS v then _ else τ ⟨v, h'⟩) = (if h' : pS v then _ else τ ⟨v, h'⟩)
          simp [hv]
        simp only [Sym2.lift_mk, h1, h2]
  let G : ({t : V // ¬ pS t} → Spin n) → ℝ := fun τ =>
    ∫ ω', f (Δ.restrict ω') ∂(zeroFieldGibbsKernel β Λ (ωOf τ))
  have hker_indep : ∀ (σ : Λ → Spin n) (τ : {t : V // ¬ pS t} → Spin n),
      (∫ ω', f (Δ.restrict ω') ∂(zeroFieldGibbsKernel β Λ (quotToConfig proj (em.symm (σ, τ))))) =
        G τ := by
    intro σ τ
    have hglue_eq : ∀ σ' : Λ → Spin n, ∀ x ∈ Γ,
        glue Λ σ' (quotToConfig proj (em.symm (σ, τ))) x = glue Λ σ' (ωOf τ) x := by
      intro σ' x hxΓ
      unfold glue
      by_cases hxΛ : x ∈ Λ
      · simp [hxΛ]
      · simp only [hxΛ, ↓reduceDIte]
        have h1 := hagree_Γ σ τ x hxΓ
        unfold glue at h1
        simp only [hxΛ, ↓reduceDIte] at h1
        exact h1
    have hedge_eq : ∀ σ' : Λ → Spin n,
        edgeEnergy β Λ (glue Λ σ' (quotToConfig proj (em.symm (σ, τ)))) =
          edgeEnergy β Λ (glue Λ σ' (ωOf τ)) := by
      intro σ'
      unfold edgeEnergy
      congr 1
      refine Finset.sum_congr rfl fun e he => ?_
      induction e using Sym2.ind with
      | _ x y =>
        simp only [Sym2.lift_mk]
        rw [hglue_eq σ' x (hmemΓ_touch _ he x (Sym2.mem_mk_left _ _)),
          hglue_eq σ' y (hmemΓ_touch _ he y (Sym2.mem_mk_right _ _))]
    have hf_eq : ∀ σ' : Λ → Spin n,
        f (Δ.restrict (glue Λ σ' (quotToConfig proj (em.symm (σ, τ))))) =
          f (Δ.restrict (glue Λ σ' (ωOf τ))) := by
      intro σ'
      congr 1; funext ⟨x, hxΔ⟩
      exact hglue_eq σ' x (hΔΓ x hxΔ)
    unfold G zeroFieldGibbsKernel zeroFieldGibbsInterior
    have hcont_frest0 : Continuous (fun ω : Config d n => f (Δ.restrict ω)) :=
      hf.comp (continuous_pi fun x => continuous_apply x.1)
    rw [integral_map (continuous_glue Λ _).measurable.aemeasurable hcont_frest0.aestronglyMeasurable,
      integral_map (continuous_glue Λ _).measurable.aemeasurable hcont_frest0.aestronglyMeasurable,
      tilted_congr (Eventually.of_forall hedge_eq)]
    exact integral_congr_ae (Eventually.of_forall hf_eq)
  have hcont_q2c : Continuous (quotToConfig (n := n) proj) := continuous_quotToConfig proj
  have hcont_frest : Continuous (fun ω : Config d n => f (Δ.restrict ω)) :=
    hf.comp (continuous_pi fun x => continuous_apply x.1)
  have hcont_em_symm : Continuous em.symm := by
    refine continuous_pi fun u => ?_
    by_cases hu : pS u
    · have : (fun p : (Λ → Spin n) × ({t : V // ¬ pS t} → Spin n) => em.symm p u) =
          fun p => p.1 (eS.symm ⟨u, hu⟩) := by
        funext ⟨σ, τ⟩
        change (if h' : pS u then σ (eS.symm ⟨u, h'⟩) else τ ⟨u, h'⟩) = _
        simp [hu]
      rw [this]
      exact (continuous_apply (eS.symm ⟨u, hu⟩)).comp continuous_fst
    · have : (fun p : (Λ → Spin n) × ({t : V // ¬ pS t} → Spin n) => em.symm p u) =
          fun p => p.2 ⟨u, hu⟩ := by
        funext ⟨σ, τ⟩
        change (if h' : pS u then σ (eS.symm ⟨u, h'⟩) else τ ⟨u, h'⟩) = _
        simp [hu]
      rw [this]
      exact (continuous_apply (⟨u, hu⟩ : {t : V // ¬ pS t})).comp continuous_snd
  have hcont_G_on_config : Continuous (fun ω : Config d n =>
      ∫ ω', f (Δ.restrict ω') ∂(zeroFieldGibbsKernel β Λ ω)) :=
    continuous_zeroFieldGibbsKernel_integral β Λ Δ f hf
  unfold quotMeasure
  rw [integral_map hcont_q2c.measurable.aemeasurable hcont_frest.aestronglyMeasurable,
    integral_map hcont_q2c.measurable.aemeasurable hcont_G_on_config.aestronglyMeasurable]
  unfold quotSpinLaw
  have htilted_int : ∀ (g : (V → Spin n) → ℝ), Continuous g →
      ∫ σ, g σ ∂((quotRef V n).tilted (quotEnergy proj β)) =
        (∫ σ, Real.exp (quotEnergy proj β σ) * g σ ∂(quotRef V n)) /
          (∫ σ, Real.exp (quotEnergy proj β σ) ∂(quotRef V n)) := by
    intro g hg
    rw [Measure.tilted, integral_withDensity_eq_integral_toReal_smul]
    · have hnn : ∀ σ : V → Spin n, 0 ≤ Real.exp (quotEnergy proj β σ) /
          ∫ σ' : V → Spin n, Real.exp (quotEnergy proj β σ') ∂(quotRef V n) :=
        fun _ => div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (Real.exp_pos _).le)
      simp_rw [fun σ => ENNReal.toReal_ofReal (hnn σ), smul_eq_mul, div_mul_eq_mul_div, integral_div]
    · exact ((Real.continuous_exp.comp (continuous_quotEnergy proj β)).measurable.div_const
        _).ennreal_ofReal
    · exact Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  change ∫ σ, f (Δ.restrict (quotToConfig proj σ)) ∂((quotRef V n).tilted (quotEnergy proj β)) =
    ∫ σ, (∫ ω', f (Δ.restrict ω') ∂(zeroFieldGibbsKernel β Λ (quotToConfig proj σ)))
      ∂((quotRef V n).tilted (quotEnergy proj β))
  rw [htilted_int (fun σ => f (Δ.restrict (quotToConfig proj σ))) (hcont_frest.comp hcont_q2c),
    htilted_int (fun σ => ∫ ω', f (Δ.restrict ω') ∂(zeroFieldGibbsKernel β Λ (quotToConfig proj σ)))
      (hcont_G_on_config.comp hcont_q2c)]
  congr 1
  have hpush : ∀ (g : (V → Spin n) → ℝ), Continuous g →
      ∫ σ, Real.exp (quotEnergy proj β σ) * g σ ∂(quotRef V n) =
        ∫ p : (Λ → Spin n) × ({t : V // ¬ pS t} → Spin n),
          Real.exp (quotEnergy proj β (em.symm p)) * g (em.symm p)
            ∂((refMeasure Λ n).prod μ_out) := by
    intro g hg
    rw [← hmap_em, integral_map em.measurable.aemeasurable]
    · refine integral_congr_ae (Eventually.of_forall fun σ => by simp)
    · exact ((Real.continuous_exp.comp ((continuous_quotEnergy proj β).comp hcont_em_symm)).mul
        (hg.comp hcont_em_symm)).aestronglyMeasurable
  rw [hpush (fun σ => f (Δ.restrict (quotToConfig proj σ))) (hcont_frest.comp hcont_q2c),
    hpush (fun σ => ∫ ω', f (Δ.restrict ω') ∂(zeroFieldGibbsKernel β Λ (quotToConfig proj σ)))
      (hcont_G_on_config.comp hcont_q2c)]
  have hint_L : Integrable (fun p : (Λ → Spin n) × ({t : V // ¬ pS t} → Spin n) =>
      Real.exp (quotEnergy proj β (em.symm p)) * f (Δ.restrict (quotToConfig proj (em.symm p))))
      ((refMeasure Λ n).prod μ_out) :=
    ((Real.continuous_exp.comp ((continuous_quotEnergy proj β).comp hcont_em_symm)).mul
      ((hcont_frest.comp hcont_q2c).comp hcont_em_symm)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_R : Integrable (fun p : (Λ → Spin n) × ({t : V // ¬ pS t} → Spin n) =>
      Real.exp (quotEnergy proj β (em.symm p)) *
        (∫ ω', f (Δ.restrict ω') ∂(zeroFieldGibbsKernel β Λ (quotToConfig proj (em.symm p)))))
      ((refMeasure Λ n).prod μ_out) :=
    ((Real.continuous_exp.comp ((continuous_quotEnergy proj β).comp hcont_em_symm)).mul
      ((hcont_G_on_config.comp hcont_q2c).comp hcont_em_symm)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_prod_symm _ hint_L, integral_prod_symm _ hint_R]
  refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
  have h1 : ∀ σ : Λ → Spin n,
      Real.exp (quotEnergy proj β (em.symm (σ, τ))) *
        f (Δ.restrict (quotToConfig proj (em.symm (σ, τ)))) =
      Real.exp (Eout τ) *
        (Real.exp (edgeEnergy β Λ (glue Λ σ (ωOf τ))) * f (Δ.restrict (glue Λ σ (ωOf τ)))) := by
    intro σ
    rw [henergy_split σ τ, Real.exp_add]
    have hrest : Δ.restrict (quotToConfig proj (em.symm (σ, τ))) =
        Δ.restrict (glue Λ σ (ωOf τ)) := by
      funext ⟨x, hxΔ⟩; exact hagree_Γ σ τ x (hΔΓ x hxΔ)
    rw [hrest]; ring
  have h2 : ∀ σ : Λ → Spin n,
      Real.exp (quotEnergy proj β (em.symm (σ, τ))) *
        (∫ ω', f (Δ.restrict ω') ∂(zeroFieldGibbsKernel β Λ (quotToConfig proj (em.symm (σ, τ))))) =
      Real.exp (Eout τ) * (Real.exp (edgeEnergy β Λ (glue Λ σ (ωOf τ))) * G τ) := by
    intro σ
    rw [henergy_split σ τ, Real.exp_add, hker_indep σ τ]; ring
  simp_rw [h1, h2, integral_const_mul, integral_mul_const]
  congr 1
  have hG_eq : G τ =
      (∫ σ : Λ → Spin n, Real.exp (edgeEnergy β Λ (glue Λ σ (ωOf τ))) *
        f (Δ.restrict (glue Λ σ (ωOf τ))) ∂(refMeasure Λ n)) /
      (∫ σ : Λ → Spin n, Real.exp (edgeEnergy β Λ (glue Λ σ (ωOf τ))) ∂(refMeasure Λ n)) := by
    unfold G zeroFieldGibbsKernel zeroFieldGibbsInterior
    rw [integral_map (continuous_glue Λ _).measurable.aemeasurable hcont_frest.aestronglyMeasurable,
      Measure.tilted, integral_withDensity_eq_integral_toReal_smul]
    · have hnn : ∀ σ : Λ → Spin n, 0 ≤ Real.exp (edgeEnergy β Λ (glue Λ σ (ωOf τ))) /
          ∫ σ' : Λ → Spin n, Real.exp (edgeEnergy β Λ (glue Λ σ' (ωOf τ))) ∂(refMeasure Λ n) :=
        fun _ => div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (Real.exp_pos _).le)
      simp_rw [fun σ => ENNReal.toReal_ofReal (hnn σ), smul_eq_mul, div_mul_eq_mul_div, integral_div]
    · exact ((Real.continuous_exp.comp (continuous_edgeEnergy_glue β Λ _)).measurable.div_const
        _).ennreal_ofReal
    · exact Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [hG_eq]
  have hZpos : 0 < ∫ σ : Λ → Spin n,
      Real.exp (edgeEnergy β Λ (glue Λ σ (ωOf τ))) ∂(refMeasure Λ n) :=
    integral_exp_pos ((Real.continuous_exp.comp
      (continuous_edgeEnergy_glue β Λ _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  exact (mul_div_cancel₀ _ hZpos.ne').symm

/-- Subsequential compactness + DLR limit + stationary uniqueness (`Theorem 1.1`):
if a continuous observable `Φ : Config d n → ℝ` has nonnegative expectation under a sequence of
finite abelian periodic quotient spin laws at `β` (`0 < β ≤ β_c`) with diverging shortest period,
then `0 ≤ ∫ ω, Φ ω ∂μ`. -/
private lemma nonneg_integral_of_quotSpinLaw_seq
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (u : Spin n)
    (β : ℝ) (hβ : 0 < β) (hc : β ≤ betaC d n u)
    (μ : Measure (Config d n)) (hg : IsZeroFieldGibbsState β μ) (hs : IsStationary μ)
    {V : ℕ → Type} [∀ k, AddCommGroup (V k)] [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)]
    (proj : ∀ k : ℕ, Site d →+ V k)
    (hper : ∀ (k : ℕ) (z : Site d), proj k z = 0 → linfNorm z < k + 3 → z = 0)
    (Φ : Config d n → ℝ) (hΦ : Continuous Φ)
    (hpos : ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      0 ≤ ∫ σ, Φ (quotToConfig (proj k) σ) ∂(quotSpinLaw (proj k) n β)) :
    0 ≤ ∫ ω, Φ ω ∂μ := by
  have : NeZero n := ⟨by omega⟩
  let μ_prob : ℕ → ProbabilityMeasure (Config d n) :=
    fun k => ⟨quotMeasure (proj k) n β, inferInstance⟩
  obtain ⟨ν_lim, ψ, hψ_mono, hν_conv⟩ := CompactSpace.tendsto_subseq μ_prob
  let ν : Measure (Config d n) := (ν_lim : Measure (Config d n))
  have hν_isProb : IsProbabilityMeasure ν := inferInstance
  have hν_stat : IsStationary ν := by
    intro z
    have hcont_sh : Continuous (shiftSite (d := d) (n := n) z) :=
      continuous_pi fun x => continuous_apply (x + z)
    have : IsProbabilityMeasure (ν.map (shiftSite z)) :=
      ⟨by rw [Measure.map_apply hcont_sh.measurable MeasurableSet.univ, Set.preimage_univ,
        measure_univ]⟩
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    let f_sh : Config d n →ᵇ ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨fun ω => f (shiftSite z ω), f.continuous.comp hcont_sh⟩
    have hlim1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν_conv f_sh
    have hlim2 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν_conv f
    have heq_seq : ∀ j : ℕ,
        ∫ ω, f_sh ω ∂(quotMeasure (proj (ψ j)) n β) =
          ∫ ω, f ω ∂(quotMeasure (proj (ψ j)) n β) := by
      intro j
      have hst := quotMeasure_isStationary (proj (ψ j)) n β z
      have := (integral_map hcont_sh.aemeasurable f.continuous.aestronglyMeasurable
        (μ := quotMeasure (proj (ψ j)) n β)).symm
      rwa [hst] at this
    have hint_eq : ∫ ω, f_sh ω ∂ν = ∫ ω, f ω ∂ν :=
      tendsto_nhds_unique (hlim1.congr heq_seq) hlim2
    rw [integral_map hcont_sh.aemeasurable f.continuous.aestronglyMeasurable]
    exact hint_eq
  have hν_gibbs : IsZeroFieldGibbsState β ν := by
    refine ⟨hν_isProb, fun Λ => ?_⟩
    have hmeas_ker : Measurable (zeroFieldGibbsKernel (d := d) (n := n) β Λ) := by
      refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
      have hrew : (fun ω : Config d n => zeroFieldGibbsKernel β Λ ω A) =
          fun ω => ∫⁻ σ : Λ → Spin n,
            ENNReal.ofReal (Real.exp (edgeEnergy β Λ (glue Λ σ ω)) /
              ∫ σ' : Λ → Spin n, Real.exp (edgeEnergy β Λ (glue Λ σ' ω)) ∂(refMeasure Λ n)) *
              A.indicator 1 (glue Λ σ ω) ∂(refMeasure Λ n) := by
        funext ω
        unfold zeroFieldGibbsKernel zeroFieldGibbsInterior
        rw [Measure.map_apply (continuous_glue Λ ω).measurable hA,
          tilted_apply' _ _ ((continuous_glue Λ ω).measurable hA),
          ← lintegral_indicator ((continuous_glue Λ ω).measurable hA)]
        refine lintegral_congr fun σ => ?_
        by_cases hmem : glue Λ σ ω ∈ A
        · simp [Set.indicator_of_mem, hmem]
        · simp [Set.indicator_of_notMem, hmem]
      rw [hrew]
      have hcont_glue2 : Continuous (fun p : Config d n × (Λ → Spin n) => glue Λ p.2 p.1) := by
        refine continuous_pi fun x => ?_
        unfold glue
        by_cases hx : x ∈ Λ
        · simp only [hx, ↓reduceDIte]; exact (continuous_apply (⟨x, hx⟩ : Λ)).comp continuous_snd
        · simp only [hx, ↓reduceDIte]; exact (continuous_apply x).comp continuous_fst
      have hcont_E2 : Continuous (fun p : Config d n × (Λ → Spin n) =>
          Real.exp (edgeEnergy β Λ (glue Λ p.2 p.1))) := by
        refine Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun e _ => ?_))
        induction e using Sym2.ind with
        | _ x y =>
          exact Continuous.inner
            (continuous_subtype_val.comp ((continuous_apply x).comp hcont_glue2))
            (continuous_subtype_val.comp ((continuous_apply y).comp hcont_glue2))
      have hmeas_Z : Measurable (fun ω : Config d n =>
          ∫ σ' : Λ → Spin n, Real.exp (edgeEnergy β Λ (glue Λ σ' ω)) ∂(refMeasure Λ n)) :=
        hcont_E2.stronglyMeasurable.integral_prod_right'.measurable
      exact (((hcont_E2.measurable.div (hmeas_Z.comp measurable_fst)).ennreal_ofReal).mul
        ((measurable_const.indicator hA).comp hcont_glue2.measurable)).lintegral_prod_right'
    let ν' : Measure (Config d n) := ν.bind (zeroFieldGibbsKernel β Λ)
    have hν'_prob : IsProbabilityMeasure ν' := by
      refine ⟨?_⟩
      rw [Measure.bind_apply MeasurableSet.univ hmeas_ker.aemeasurable]
      simp [measure_univ]
    have hν_eq : ν = ν' := by
      refine measure_eq_of_forall_cylinder_integral_eq ν ν' fun Δ f hf => ?_
      let Δ' : Finset (Site d) := Δ ∪ Λ
      let f' : (Δ' → Spin n) → ℝ := fun σ => f (fun x => σ ⟨x.1, Finset.mem_union_left _ x.2⟩)
      have hf' : Continuous f' :=
        hf.comp (continuous_pi fun x => continuous_apply (⟨x.1, Finset.mem_union_left _ x.2⟩ : Δ'))
      have hf_eq : ∀ ω : Config d n, f (Δ.restrict ω) = f' (Δ'.restrict ω) := fun _ => rfl
      simp_rw [hf_eq]
      have hcont_f'rest : Continuous (fun ω : Config d n => f' (Δ'.restrict ω)) :=
        hf'.comp (continuous_pi fun x => continuous_apply x.1)
      obtain ⟨C, hC0⟩ := isCompact_univ.exists_bound_of_continuousOn hcont_f'rest.continuousOn
      have hC : ∀ ω : Config d n, |f' (Δ'.restrict ω)| ≤ C :=
        fun ω => by simpa [Real.norm_eq_abs] using hC0 ω (Set.mem_univ _)
      have hint_ν' : Integrable (fun ω : Config d n => f' (Δ'.restrict ω)) ν' :=
        hcont_f'rest.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hrhs_bind : ∫ ω', f' (Δ'.restrict ω') ∂ν' =
          ∫ ω, (∫ ω', f' (Δ'.restrict ω') ∂(zeroFieldGibbsKernel β Λ ω)) ∂ν := by
        let Fpos : Config d n → ℝ := fun ω => f' (Δ'.restrict ω) + C
        have hFpos_nn : ∀ ω, 0 ≤ Fpos ω := fun ω => by
          have := (abs_le.mp (hC ω)).1; dsimp [Fpos]; linarith
        have hFpos_cont : Continuous Fpos := hcont_f'rest.add continuous_const
        have h1 : ∫ ω', Fpos ω' ∂ν' = (∫⁻ ω', ENNReal.ofReal (Fpos ω') ∂ν').toReal :=
          integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hFpos_nn)
            hFpos_cont.aestronglyMeasurable
        have h2 : ∫⁻ ω', ENNReal.ofReal (Fpos ω') ∂ν' =
            ∫⁻ ω, (∫⁻ ω', ENNReal.ofReal (Fpos ω') ∂(zeroFieldGibbsKernel β Λ ω)) ∂ν :=
          Measure.lintegral_bind hmeas_ker.aemeasurable
            hFpos_cont.measurable.ennreal_ofReal.aemeasurable
        have hinner_eq : ∀ ω : Config d n,
            ∫⁻ ω', ENNReal.ofReal (Fpos ω') ∂(zeroFieldGibbsKernel β Λ ω) =
              ENNReal.ofReal (∫ ω', Fpos ω' ∂(zeroFieldGibbsKernel β Λ ω)) := by
          intro ω
          exact (ofReal_integral_eq_lintegral_ofReal
            (hFpos_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (Eventually.of_forall hFpos_nn)).symm
        have hcont_outer : Continuous (fun ω : Config d n =>
            ∫ ω', Fpos ω' ∂(zeroFieldGibbsKernel β Λ ω)) :=
          continuous_zeroFieldGibbsKernel_integral β Λ Δ' (fun σ => f' σ + C)
            (hf'.add continuous_const)
        have hpos_eq : ∫ ω', Fpos ω' ∂ν' =
            ∫ ω, (∫ ω', Fpos ω' ∂(zeroFieldGibbsKernel β Λ ω)) ∂ν := by
          rw [h1, h2]
          simp_rw [hinner_eq]
          rw [← ofReal_integral_eq_lintegral_ofReal
            (hcont_outer.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (Eventually.of_forall fun ω => integral_nonneg hFpos_nn)]
          exact ENNReal.toReal_ofReal (integral_nonneg fun ω => integral_nonneg hFpos_nn)
        have hadd_ν' : ∫ ω', Fpos ω' ∂ν' = (∫ ω', f' (Δ'.restrict ω') ∂ν') + C := by
          change ∫ ω', (f' (Δ'.restrict ω') + C) ∂ν' = _
          rw [integral_add hint_ν' (integrable_const C), integral_const]
          simp
        have hadd_ker : ∀ ω : Config d n,
            ∫ ω', Fpos ω' ∂(zeroFieldGibbsKernel β Λ ω) =
              (∫ ω', f' (Δ'.restrict ω') ∂(zeroFieldGibbsKernel β Λ ω)) + C := by
          intro ω
          change ∫ ω', (f' (Δ'.restrict ω') + C) ∂(zeroFieldGibbsKernel β Λ ω) = _
          rw [integral_add (hcont_f'rest.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)) (integrable_const C), integral_const]
          simp
        simp_rw [hadd_ker] at hpos_eq
        rw [hadd_ν'] at hpos_eq
        have hcont_inner : Continuous (fun ω : Config d n =>
            ∫ ω', f' (Δ'.restrict ω') ∂(zeroFieldGibbsKernel β Λ ω)) :=
          continuous_zeroFieldGibbsKernel_integral β Λ Δ' f' hf'
        rw [integral_add (hcont_inner.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) (integrable_const C), integral_const] at hpos_eq
        simp only [probReal_univ, one_smul] at hpos_eq
        linarith
      rw [hrhs_bind]
      let F_bdd : Config d n →ᵇ ℝ :=
        BoundedContinuousFunction.mkOfCompact ⟨fun ω => f' (Δ'.restrict ω), hcont_f'rest⟩
      let G_bdd : Config d n →ᵇ ℝ :=
        BoundedContinuousFunction.mkOfCompact
          ⟨fun ω => ∫ ω', f' (Δ'.restrict ω') ∂(zeroFieldGibbsKernel β Λ ω),
            continuous_zeroFieldGibbsKernel_integral β Λ Δ' f' hf'⟩
      have hlimL := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν_conv F_bdd
      have hlimR := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν_conv G_bdd
      have hev_eq : ∀ᶠ j : ℕ in atTop,
          ∫ ω, F_bdd ω ∂(quotMeasure (proj (ψ j)) n β) =
            ∫ ω, G_bdd ω ∂(quotMeasure (proj (ψ j)) n β) := by
        let B : ℕ := 2 * ((Δ' ∪ Λ.biUnion nnNeighbors).sup linfNorm + 2)
        filter_upwards [Filter.eventually_ge_atTop B] with j hj
        have hψj : j ≤ ψ j := hψ_mono.id_le j
        exact quotMeasure_gibbs_eq (proj (ψ j)) (hper (ψ j)) β Λ Δ'
          (Finset.subset_union_right) f' hf' (by omega)
      exact tendsto_nhds_unique (hlimL.congr' hev_eq) hlimR
    intro A hA
    conv_lhs => rw [hν_eq]
    exact Measure.bind_apply hA hmeas_ker.aemeasurable
  obtain ⟨_, _, _, _, hmain⟩ := theorem_1_1_continuous_transition d n hd hn u
  obtain ⟨μ₀, _, _, _, huniq, _⟩ := hmain β hβ.le hc
  have hνμ : ν = μ := (huniq ν hν_gibbs hν_stat).trans (huniq μ hg hs).symm
  let Φ_bdd : Config d n →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨Φ, hΦ⟩
  have hlimΦ := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν_conv Φ_bdd
  have hlimΦ' : Tendsto (fun j : ℕ => ∫ ω, Φ ω ∂(quotMeasure (proj (ψ j)) n β))
      atTop (nhds (∫ ω, Φ ω ∂μ)) := by
    change Tendsto (fun j : ℕ => ∫ ω, Φ ω ∂(quotMeasure (proj (ψ j)) n β))
      atTop (nhds (∫ ω, Φ ω ∂ν)) at hlimΦ
    rwa [hνμ] at hlimΦ
  rcases hpos with ⟨K, hK⟩
  have hev_nn : ∀ᶠ j : ℕ in atTop,
      0 ≤ ∫ ω, Φ ω ∂(quotMeasure (proj (ψ j)) n β) := by
    filter_upwards [Filter.eventually_ge_atTop K] with j hj
    have hKψ : K ≤ ψ j := hj.trans (hψ_mono.id_le j)
    unfold quotMeasure
    rw [integral_map (continuous_quotToConfig (proj (ψ j))).measurable.aemeasurable
      hΦ.aestronglyMeasurable]
    exact hK (ψ j) hKψ
  exact ge_of_tendsto hlimΦ' hev_nn

/-- For any stationary probability measure `μ`, the reflected two-point quadratic form decomposes
into a sum over spin coordinates `a : Fin n` of expectations `∫ ω, F_a(θ_m ω) * F_a(ω) ∂μ`. -/
private lemma twoPoint_quadForm_eq_sum_coord_integral {d n : ℕ}
    (μ : Measure (Config d n)) [IsProbabilityMeasure μ] (hs : IsStationary μ)
    (h : Site d) (m N : ℕ) (y : Fin N → Site d) (c : Fin N → ℝ) :
    (∑ i : Fin N, ∑ j : Fin N, c i * c j * twoPoint μ (y j - reflectedSite h (y i) + m • h)) =
      ∑ a : Fin n, ∫ ω : Config d n,
        (∑ i : Fin N, c i * (ω (reflectedSite h (y i) - m • h) : Vec n) a) *
          (∑ j : Fin N, c j * (ω (y j) : Vec n) a) ∂μ := by
  let θm : Site d → Site d := fun z => reflectedSite h z - m • h
  have hshift_dot : ∀ x₁ x₂ : Site d,
      twoPoint μ (x₂ - x₁) = ∫ ω, spinDot (ω x₁) (ω x₂) ∂μ := by
    intro x₁ x₂
    unfold twoPoint
    conv_lhs => rw [← hs x₁]
    have hm_sh : Measurable (shiftSite (d := d) (n := n) x₁) :=
      measurable_pi_iff.mpr fun x => measurable_pi_apply (x + x₁)
    have hcont : Continuous (fun ω : Config d n => spinDot (ω 0) (ω (x₂ - x₁))) :=
      continuous_spinDot.comp
        ((continuous_apply (0 : Site d) : Continuous fun ω : Config d n => ω 0).prodMk
          (continuous_apply (x₂ - x₁)))
    rw [integral_map hm_sh.aemeasurable hcont.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp [shiftSite]
    rw [zero_add, sub_add_cancel]
  have harg : ∀ i j : Fin N,
      y j - reflectedSite h (y i) + m • h = y j - θm (y i) := by
    intro i j; dsimp [θm]; abel
  simp_rw [harg, hshift_dot]
  have hcont_coord : ∀ (z : Site d) (a : Fin n),
      Continuous (fun ω : Config d n => (ω z : Vec n) a) := fun z a =>
    (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) a).comp
      (continuous_subtype_val.comp (continuous_apply z))
  have hdot_expand : ∀ (i j : Fin N),
      c i * c j * (∫ ω : Config d n, spinDot (ω (θm (y i))) (ω (y j)) ∂μ) =
        ∫ ω : Config d n, ∑ a : Fin n,
          (c i * (ω (θm (y i)) : Vec n) a) * (c j * (ω (y j) : Vec n) a) ∂μ := by
    intro i j
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only
    unfold spinDot
    rw [PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  simp_rw [hdot_expand]
  have hint_term : ∀ (i j : Fin N) (a : Fin n),
      Integrable (fun ω : Config d n =>
        (c i * (ω (θm (y i)) : Vec n) a) * (c j * (ω (y j) : Vec n) a)) μ :=
    fun i j a => (((continuous_const.mul (hcont_coord (θm (y i)) a)).mul
      (continuous_const.mul (hcont_coord (y j) a)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_ij : ∀ (i j : Fin N),
      Integrable (fun ω : Config d n => ∑ a : Fin n,
        (c i * (ω (θm (y i)) : Vec n) a) * (c j * (ω (y j) : Vec n) a)) μ :=
    fun i j => integrable_finsetSum _ fun a _ => hint_term i j a
  have hsum_j : ∀ i : Fin N,
      (∑ j : Fin N, ∫ ω : Config d n, ∑ a : Fin n,
        (c i * (ω (θm (y i)) : Vec n) a) * (c j * (ω (y j) : Vec n) a) ∂μ) =
      ∫ ω : Config d n, ∑ j : Fin N, ∑ a : Fin n,
        (c i * (ω (θm (y i)) : Vec n) a) * (c j * (ω (y j) : Vec n) a) ∂μ :=
    fun i => (integral_finsetSum _ fun j _ => hint_ij i j).symm
  simp_rw [hsum_j]
  rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hint_ij i j)]
  have hint_rhs : ∀ a : Fin n,
      Integrable (fun ω : Config d n =>
        (∑ i : Fin N, c i * (ω (θm (y i)) : Vec n) a) *
          (∑ j : Fin N, c j * (ω (y j) : Vec n) a)) μ :=
    fun a => ((continuous_finsetSum _ fun i _ => continuous_const.mul (hcont_coord (θm (y i)) a)).mul
      (continuous_finsetSum _ fun j _ => continuous_const.mul
        (hcont_coord (y j) a))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_finsetSum _ fun a _ => hint_rhs a]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  dsimp only
  simp_rw [Finset.sum_mul_sum]
  have hswap1 : ∀ i : Fin N,
      (∑ j : Fin N, ∑ a : Fin n,
        (c i * (ω (θm (y i)) : Vec n) a) * (c j * (ω (y j) : Vec n) a)) =
      ∑ a : Fin n, ∑ j : Fin N,
        (c i * (ω (θm (y i)) : Vec n) a) * (c j * (ω (y j) : Vec n) a) :=
    fun _ => Finset.sum_comm
  simp_rw [hswap1]
  exact Finset.sum_comm

end QuotientGibbs

/-! ### Through-Sites Reflection Positivity (Axial `m = 0` and Diagonal `m = 0`) -/

section ThroughSites

private def subEdgeDot {n : ℕ} {V : Type*} (p : V → Prop) [DecidablePred p]
    (η : {u : V // p u} → Spin n) (x y : V) : ℝ :=
  if hx : p x then
    if hy : p y then spinDot (η ⟨x, hx⟩) (η ⟨y, hy⟩) else 0
  else 0

private lemma subEdgeDot_symm {n : ℕ} {V : Type*} (p : V → Prop) [DecidablePred p]
    (η : {u : V // p u} → Spin n) (x y : V) :
    subEdgeDot p η x y = subEdgeDot p η y x := by
  unfold subEdgeDot
  by_cases hx : p x <;> by_cases hy : p y
  · simp [hx, hy, spinDot_symm]
  · simp [hx, hy]
  · simp [hx, hy]
  · simp [hx, hy]

private lemma continuous_subEdgeDot_lift {n : ℕ} {V : Type*} (p : V → Prop) [DecidablePred p]
    (e : Sym2 V) :
    Continuous (fun η : {u : V // p u} → Spin n =>
      Sym2.lift ⟨subEdgeDot p η, subEdgeDot_symm p η⟩ e) := by
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Sym2.lift_mk, subEdgeDot]
    by_cases hx : p x
    · by_cases hy : p y
      · simp only [hx, hy, ↓reduceDIte]
        exact continuous_spinDot.comp
          ((continuous_apply (⟨x, hx⟩ : {u : V // p u}) :
              Continuous fun η : {u : V // p u} → Spin n => η ⟨x, hx⟩).prodMk
            (continuous_apply (⟨y, hy⟩ : {u : V // p u})))
      · simp only [hx, hy, ↓reduceDIte]; exact continuous_const
    · simp only [hx, ↓reduceDIte]; exact continuous_const

/-- General finite-quotient reflection positivity when the fixed-point set of `θ` separates
`V_+ = {u | isPos u}` from `V_- = {u | isPos (θ u)}` with no crossing edges. -/
private lemma quotSpinLaw_throughSites_nonneg {d n : ℕ} [NeZero n] {V : Type*}
    [AddCommGroup V] [Fintype V] [DecidableEq V]
    (proj : Site d →+ V) (β : ℝ)
    (θ : V → V) (hθ_inv : ∀ u : V, θ (θ u) = u)
    (hθ_edges : ∀ e ∈ quotEdges proj, Sym2.map θ e ∈ quotEdges proj)
    (isPos : V → Prop) [DecidablePred isPos]
    (hdisj : ∀ u : V, isPos u → ¬ isPos (θ u))
    (hfix : ∀ u : V, ¬ isPos u → ¬ isPos (θ u) → θ u = u)
    (hnocross : ∀ u v : V, isPos u → isPos (θ v) → s(u, v) ∉ quotEdges proj)
    (g : ({u : V // ¬ isPos (θ u)} → Spin n) → ℝ) (hg : Continuous g) :
    0 ≤ ∫ σ : V → Spin n, g (fun u => σ (θ u.1)) * g (fun u => σ u.1) ∂(quotSpinLaw proj n β) := by
  let qPred : V → Prop := fun u => ¬ isPos u ∧ ¬ isPos (θ u)
  let Q := {u : V // qPred u}
  let R := {u : V // ¬ qPred u}
  let P := {u : V // isPos u}
  let e₁ : (V → Spin n) ≃ᵐ (Q → Spin n) × (R → Spin n) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V => Spin n) qPred
  let e₂ : (R → Spin n) ≃ᵐ ({w : R // isPos w.1} → Spin n) × ({w : R // ¬ isPos w.1} → Spin n) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : R => Spin n) (fun w : R => isPos w.1)
  let equivPos : {w : R // isPos w.1} ≃ P :=
    { toFun := fun w => ⟨w.1.1, w.2⟩
      invFun := fun p => ⟨⟨p.1, fun hq => hq.1 p.2⟩, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let equivNeg : {w : R // ¬ isPos w.1} ≃ P :=
    { toFun := fun w => ⟨θ w.1.1, by
        have hnot := w.1.2
        dsimp [qPred] at hnot
        have hw2 := w.2
        tauto⟩
      invFun := fun p => ⟨⟨θ p.1, fun hq => by
        have h2 := hq.2
        rw [hθ_inv p.1] at h2
        exact h2 p.2⟩, hdisj p.1 p.2⟩
      left_inv := fun w => Subtype.ext (Subtype.ext (hθ_inv w.1.1))
      right_inv := fun p => Subtype.ext (hθ_inv p.1) }
  let e₃ : ({w : R // isPos w.1} → Spin n) × ({w : R // ¬ isPos w.1} → Spin n) ≃ᵐ
      (P → Spin n) × (P → Spin n) :=
    (MeasurableEquiv.piCongrLeft (fun _ : P => Spin n) equivPos).prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ : P => Spin n) equivNeg)
  let Φ : (V → Spin n) ≃ᵐ (Q → Spin n) × ((P → Spin n) × (P → Spin n)) :=
    e₁.trans ((MeasurableEquiv.refl (Q → Spin n)).prodCongr (e₂.trans e₃))
  let μ_Q : Measure (Q → Spin n) := Measure.pi (fun _ : Q => uniformSpin n)
  let μ_P : Measure (P → Spin n) := Measure.pi (fun _ : P => uniformSpin n)
  have hmap_Φ : (quotRef V n).map Φ = μ_Q.prod (μ_P.prod μ_P) := by
    have hmp₁ := measurePreserving_piEquivPiSubtypeProd (fun _ : V => uniformSpin n) qPred
    have hmp₂ := measurePreserving_piEquivPiSubtypeProd
      (fun _ : R => uniformSpin n) (fun w : R => isPos w.1)
    have hmp₃ := (measurePreserving_piCongrLeft (α := fun _ : P => Spin n)
      (fun _ : P => uniformSpin n) equivPos).prod
      (measurePreserving_piCongrLeft (α := fun _ : P => Spin n)
        (fun _ : P => uniformSpin n) equivNeg)
    exact (((MeasurePreserving.id μ_Q).prod (hmp₃.comp hmp₂)).comp hmp₁).map_eq
  have hΦ_Q : ∀ (σ : V → Spin n) (q : Q), (Φ σ).1 q = σ q.1 := fun _ _ => rfl
  have hΦ_P1 : ∀ (σ : V → Spin n) (p : P), (Φ σ).2.1 p = σ p.1 := by
    intro σ p
    rfl
  have hΦ_P2 : ∀ (σ : V → Spin n) (p : P), (Φ σ).2.2 p = σ (θ p.1) := by
    intro σ p
    change (Equiv.piCongrLeft (fun _ : P => Spin n) equivNeg)
      (fun w : {w : R // ¬ isPos w.1} => σ w.1.1) p = σ (θ p.1)
    rw [Equiv.piCongrLeft_apply_eq_cast, cast_eq]
    rfl
  have hsymm_Q : ∀ (σ₀ : Q → Spin n) (σ₁ σ₂ : P → Spin n) (u : V) (hu : qPred u),
      Φ.symm (σ₀, (σ₁, σ₂)) u = σ₀ ⟨u, hu⟩ := by
    intro σ₀ σ₁ σ₂ u hu
    have h := hΦ_Q (Φ.symm (σ₀, (σ₁, σ₂))) ⟨u, hu⟩
    rw [Φ.apply_symm_apply] at h
    exact h.symm
  have hsymm_P1 : ∀ (σ₀ : Q → Spin n) (σ₁ σ₂ : P → Spin n) (u : V) (hu : isPos u),
      Φ.symm (σ₀, (σ₁, σ₂)) u = σ₁ ⟨u, hu⟩ := by
    intro σ₀ σ₁ σ₂ u hu
    have h := hΦ_P1 (Φ.symm (σ₀, (σ₁, σ₂))) ⟨u, hu⟩
    rw [Φ.apply_symm_apply] at h
    exact h.symm
  have hsymm_P2 : ∀ (σ₀ : Q → Spin n) (σ₁ σ₂ : P → Spin n) (u : V) (hu : isPos (θ u)),
      Φ.symm (σ₀, (σ₁, σ₂)) u = σ₂ ⟨θ u, hu⟩ := by
    intro σ₀ σ₁ σ₂ u hu
    have h := hΦ_P2 (Φ.symm (σ₀, (σ₁, σ₂))) ⟨θ u, hu⟩
    rw [Φ.apply_symm_apply, hθ_inv u] at h
    exact h.symm
  have hcont_symm : Continuous Φ.symm := by
    refine continuous_pi fun u => ?_
    by_cases hu1 : isPos u
    · have : (fun x : (Q → Spin n) × ((P → Spin n) × (P → Spin n)) => Φ.symm x u) =
          fun x => x.2.1 ⟨u, hu1⟩ := by
        funext ⟨σ₀, ⟨σ₁, σ₂⟩⟩; exact hsymm_P1 σ₀ σ₁ σ₂ u hu1
      rw [this]
      exact (continuous_apply (⟨u, hu1⟩ : P)).comp (continuous_fst.comp continuous_snd)
    · by_cases hu2 : isPos (θ u)
      · have : (fun x : (Q → Spin n) × ((P → Spin n) × (P → Spin n)) => Φ.symm x u) =
            fun x => x.2.2 ⟨θ u, hu2⟩ := by
          funext ⟨σ₀, ⟨σ₁, σ₂⟩⟩; exact hsymm_P2 σ₀ σ₁ σ₂ u hu2
        rw [this]
        exact (continuous_apply (⟨θ u, hu2⟩ : P)).comp (continuous_snd.comp continuous_snd)
      · have hq : qPred u := ⟨hu1, hu2⟩
        have : (fun x : (Q → Spin n) × ((P → Spin n) × (P → Spin n)) => Φ.symm x u) =
            fun x => x.1 ⟨u, hq⟩ := by
          funext ⟨σ₀, ⟨σ₁, σ₂⟩⟩; exact hsymm_Q σ₀ σ₁ σ₂ u hq
        rw [this]
        exact (continuous_apply (⟨u, hq⟩ : Q)).comp continuous_fst
  have hsymm_theta : ∀ (σ₀ : Q → Spin n) (σ₁ σ₂ : P → Spin n),
      (fun u => Φ.symm (σ₀, (σ₁, σ₂)) (θ u)) = Φ.symm (σ₀, (σ₂, σ₁)) := by
    intro σ₀ σ₁ σ₂
    funext u
    by_cases hu1 : isPos u
    · have hu_th : isPos (θ (θ u)) := by rwa [hθ_inv u]
      rw [hsymm_P2 σ₀ σ₁ σ₂ (θ u) hu_th, hsymm_P1 σ₀ σ₂ σ₁ u hu1]
      congr 1; exact Subtype.ext (hθ_inv u)
    · by_cases hu2 : isPos (θ u)
      · rw [hsymm_P1 σ₀ σ₁ σ₂ (θ u) hu2, hsymm_P2 σ₀ σ₂ σ₁ u hu2]
      · have hq : qPred u := ⟨hu1, hu2⟩
        rw [hfix u hu1 hu2, hsymm_Q σ₀ σ₁ σ₂ u hq, hsymm_Q σ₀ σ₂ σ₁ u hq]
  let mkHalf : (Q → Spin n) → (P → Spin n) → ({u : V // ¬ isPos (θ u)} → Spin n) :=
    fun σ₀ τ u => if hu : isPos u.1 then τ ⟨u.1, hu⟩ else σ₀ ⟨u.1, ⟨hu, u.2⟩⟩
  have hrestrict_eq : ∀ (σ₀ : Q → Spin n) (σ₁ σ₂ : P → Spin n),
      (fun u : {u : V // ¬ isPos (θ u)} => Φ.symm (σ₀, (σ₁, σ₂)) u.1) = mkHalf σ₀ σ₁ := by
    intro σ₀ σ₁ σ₂
    funext u
    dsimp [mkHalf]
    by_cases hu : isPos u.1
    · simp only [hu, ↓reduceDIte]; exact hsymm_P1 σ₀ σ₁ σ₂ u.1 hu
    · simp only [hu, ↓reduceDIte]; exact hsymm_Q σ₀ σ₁ σ₂ u.1 ⟨hu, u.2⟩
  let E := quotEdges proj
  let E_pos : Finset (Sym2 V) := E.filter (fun e => ∃ w ∈ e, isPos w)
  let E_neg : Finset (Sym2 V) := E.filter (fun e => (¬ ∃ w ∈ e, isPos w) ∧ ∃ w ∈ e, isPos (θ w))
  let E_fix : Finset (Sym2 V) := E.filter (fun e => (¬ ∃ w ∈ e, isPos w) ∧ ¬ ∃ w ∈ e, isPos (θ w))
  have hno_both : ∀ e ∈ E, (∃ w ∈ e, isPos w) → ¬ ∃ v ∈ e, isPos (θ v) := by
    intro e he ⟨w, hwe, hw⟩ ⟨v, hve, hv⟩
    induction e using Sym2.ind with
    | _ a b =>
      rcases Sym2.mem_iff.mp hwe with hw' | hw' <;> rcases Sym2.mem_iff.mp hve with hv' | hv'
      · subst w; subst v; exact hdisj _ hw hv
      · subst w; subst v; exact hnocross _ _ hw hv he
      · subst w; subst v; rw [Sym2.eq_swap] at he; exact hnocross _ _ hw hv he
      · subst w; subst v; exact hdisj _ hw hv
  have hE_neg_eq : E_pos.image (Sym2.map θ) = E_neg := by
    ext e
    simp only [Finset.mem_image, E_pos, E_neg, Finset.mem_filter]
    constructor
    · rintro ⟨e', ⟨he', hw⟩, rfl⟩
      have hth_e' : Sym2.map θ e' ∈ E := hθ_edges e' he'
      have hhas_neg : ∃ w ∈ Sym2.map θ e', isPos (θ w) := by
        rcases hw with ⟨u, hue', hu⟩
        refine ⟨θ u, Sym2.mem_map.mpr ⟨u, hue', rfl⟩, ?_⟩
        rwa [hθ_inv u]
      refine ⟨hth_e', fun hpos => hno_both (Sym2.map θ e') hth_e' hpos hhas_neg, hhas_neg⟩
    · rintro ⟨he, _, ⟨v, hve, hv⟩⟩
      refine ⟨Sym2.map θ e, ⟨hθ_edges e he, ⟨θ v, Sym2.mem_map.mpr ⟨v, hve, rfl⟩, hv⟩⟩, ?_⟩
      induction e using Sym2.ind with
      | _ a b =>
        change s(θ (θ a), θ (θ b)) = s(a, b)
        rw [hθ_inv a, hθ_inv b]
  have hmap_theta_inj : Function.Injective (Sym2.map θ) := by
    intro e₁ e₂ heq
    have : Sym2.map θ (Sym2.map θ e₁) = Sym2.map θ (Sym2.map θ e₂) := congrArg (Sym2.map θ) heq
    have hinv_e : ∀ e : Sym2 V, Sym2.map θ (Sym2.map θ e) = e := by
      intro e; induction e using Sym2.ind with | _ a b => change s(θ (θ a), θ (θ b)) = _; rw [hθ_inv, hθ_inv]
    rwa [hinv_e, hinv_e] at this
  have hpos_not_neg : ∀ e ∈ E_pos, ∀ v ∈ e, ¬ isPos (θ v) := by
    intro e he v hve hv
    exact hno_both e (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2 ⟨v, hve, hv⟩
  have hfix_in_Q : ∀ e ∈ E_fix, ∀ v ∈ e, qPred v := by
    intro e he v hve
    exact ⟨fun hp => (Finset.mem_filter.mp he).2.1 ⟨v, hve, hp⟩,
      fun hn => (Finset.mem_filter.mp he).2.2 ⟨v, hve, hn⟩⟩
  let E_half_fn : ({u : V // ¬ isPos (θ u)} → Spin n) → ℝ := fun η =>
    β * ∑ e ∈ E_pos,
      Sym2.lift ⟨subEdgeDot (fun u => ¬ isPos (θ u)) η,
        subEdgeDot_symm (fun u => ¬ isPos (θ u)) η⟩ e
  let E_fix_fn : (Q → Spin n) → ℝ := fun σ₀ =>
    β * ∑ e ∈ E_fix,
      Sym2.lift ⟨subEdgeDot qPred σ₀, subEdgeDot_symm qPred σ₀⟩ e
  have henergy_decomp : ∀ (σ₀ : Q → Spin n) (σ₁ σ₂ : P → Spin n),
      quotEnergy proj β (Φ.symm (σ₀, (σ₁, σ₂))) =
        E_half_fn (mkHalf σ₀ σ₁) + E_half_fn (mkHalf σ₀ σ₂) + E_fix_fn σ₀ := by
    intro σ₀ σ₁ σ₂
    let σ := Φ.symm (σ₀, (σ₁, σ₂))
    let w : Sym2 V → ℝ :=
      Sym2.lift ⟨fun u v => spinDot (σ u) (σ v), fun _ _ => spinDot_symm _ _⟩
    have hsplit1 := (Finset.sum_filter_add_sum_filter_not E (fun e => ∃ u ∈ e, isPos u) w).symm
    have hsplit2 := (Finset.sum_filter_add_sum_filter_not
      (E.filter (fun e => ¬ ∃ u ∈ e, isPos u)) (fun e => ∃ u ∈ e, isPos (θ u)) w).symm
    rw [Finset.filter_filter, Finset.filter_filter] at hsplit2
    have htot : ∑ e ∈ E, w e = (∑ e ∈ E_pos, w e) + (∑ e ∈ E_neg, w e) + (∑ e ∈ E_fix, w e) := by
      change ∑ e ∈ E, w e = (∑ e ∈ E_pos, w e) +
        (∑ e ∈ E.filter (fun e => (¬ ∃ u ∈ e, isPos u) ∧ ∃ u ∈ e, isPos (θ u)), w e) +
        (∑ e ∈ E.filter (fun e => (¬ ∃ u ∈ e, isPos u) ∧ ¬ ∃ u ∈ e, isPos (θ u)), w e)
      rw [hsplit1, hsplit2, add_assoc]
    have h1 : β * ∑ e ∈ E_pos, w e = E_half_fn (mkHalf σ₀ σ₁) := by
      dsimp [E_half_fn]
      congr 1
      refine Finset.sum_congr rfl fun e he => ?_
      induction e using Sym2.ind with
      | _ a b =>
        have ha_nn : ¬ isPos (θ a) := hpos_not_neg s(a, b) he a (Sym2.mem_mk_left _ _)
        have hb_nn : ¬ isPos (θ b) := hpos_not_neg s(a, b) he b (Sym2.mem_mk_right _ _)
        simp only [w, Sym2.lift_mk, subEdgeDot, ha_nn, hb_nn]
        exact congrArg₂ spinDot
          (congrFun (hrestrict_eq σ₀ σ₁ σ₂) ⟨a, ha_nn⟩)
          (congrFun (hrestrict_eq σ₀ σ₁ σ₂) ⟨b, hb_nn⟩)
    have h2 : β * ∑ e ∈ E_neg, w e = E_half_fn (mkHalf σ₀ σ₂) := by
      dsimp [E_half_fn]
      congr 1
      rw [← hE_neg_eq, Finset.sum_image (fun x _ y _ h => hmap_theta_inj h)]
      refine Finset.sum_congr rfl fun e he => ?_
      induction e using Sym2.ind with
      | _ a b =>
        have ha_nn : ¬ isPos (θ a) := hpos_not_neg s(a, b) he a (Sym2.mem_mk_left _ _)
        have hb_nn : ¬ isPos (θ b) := hpos_not_neg s(a, b) he b (Sym2.mem_mk_right _ _)
        simp only [w, σ, Sym2.map_mk, Sym2.lift_mk, subEdgeDot, ha_nn, hb_nn,not_false_eq_true, ↓reduceDIte]
        have hth := hsymm_theta σ₀ σ₁ σ₂
        rw [congrFun hth a, congrFun hth b]
        exact congrArg₂ spinDot
          (congrFun (hrestrict_eq σ₀ σ₂ σ₁) ⟨a, ha_nn⟩)
          (congrFun (hrestrict_eq σ₀ σ₂ σ₁) ⟨b, hb_nn⟩)
    have h3 : β * ∑ e ∈ E_fix, w e = E_fix_fn σ₀ := by
      dsimp [E_fix_fn]
      congr 1
      refine Finset.sum_congr rfl fun e he => ?_
      induction e using Sym2.ind with
      | _ a b =>
        have ha_q : qPred a := hfix_in_Q s(a, b) he a (Sym2.mem_mk_left _ _)
        have hb_q : qPred b := hfix_in_Q s(a, b) he b (Sym2.mem_mk_right _ _)
        simp only [w, Sym2.lift_mk, subEdgeDot, ha_q, hb_q, ↓reduceDIte]
        exact congrArg₂ spinDot (hsymm_Q σ₀ σ₁ σ₂ a ha_q) (hsymm_Q σ₀ σ₁ σ₂ b hb_q)
    change β * ∑ e ∈ E, w e = _
    rw [htot, mul_add, mul_add, h1, h2, h3]
  let obs : (V → Spin n) → ℝ := fun σ => g (fun u => σ (θ u.1)) * g (fun u => σ u.1)
  have hcont_obs : Continuous obs :=
    (hg.comp (continuous_pi fun u => continuous_apply (θ u.1))).mul
      (hg.comp (continuous_pi fun u => continuous_apply u.1))
  unfold quotSpinLaw
  rw [Measure.tilted, integral_withDensity_eq_integral_toReal_smul]
  · have hZpos : 0 < ∫ σ' : V → Spin n, Real.exp (quotEnergy proj β σ') ∂(quotRef V n) :=
      integral_exp_pos ((Real.continuous_exp.comp
        (continuous_quotEnergy proj β)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    have hnn : ∀ σ : V → Spin n, 0 ≤ Real.exp (quotEnergy proj β σ) /
        ∫ σ' : V → Spin n, Real.exp (quotEnergy proj β σ') ∂(quotRef V n) :=
      fun _ => div_nonneg (Real.exp_pos _).le hZpos.le
    simp_rw [fun σ => ENNReal.toReal_ofReal (hnn σ), smul_eq_mul, div_mul_eq_mul_div, integral_div]
    refine div_nonneg ?_ hZpos.le
    have hcont_num : Continuous (fun x : (Q → Spin n) × ((P → Spin n) × (P → Spin n)) =>
        Real.exp (quotEnergy proj β (Φ.symm x)) * obs (Φ.symm x)) :=
      ((Real.continuous_exp.comp ((continuous_quotEnergy proj β).comp hcont_symm)).mul
        (hcont_obs.comp hcont_symm))
    have hpush : ∫ σ : V → Spin n, Real.exp (quotEnergy proj β σ) * obs σ ∂(quotRef V n) =
        ∫ x : (Q → Spin n) × ((P → Spin n) × (P → Spin n)),
          Real.exp (quotEnergy proj β (Φ.symm x)) * obs (Φ.symm x)
            ∂(μ_Q.prod (μ_P.prod μ_P)) := by
      rw [← hmap_Φ, integral_map Φ.measurable.aemeasurable hcont_num.aestronglyMeasurable]
      exact integral_congr_ae (Eventually.of_forall fun σ => by simp)
    change 0 ≤ ∫ σ : V → Spin n, Real.exp (quotEnergy proj β σ) * obs σ ∂(quotRef V n)
    rw [hpush, integral_prod _ (hcont_num.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
    refine integral_nonneg fun σ₀ => ?_
    dsimp only
    have hinner : ∀ p : (P → Spin n) × (P → Spin n),
        Real.exp (quotEnergy proj β (Φ.symm (σ₀, p))) * obs (Φ.symm (σ₀, p)) =
          Real.exp (E_fix_fn σ₀) *
            ((Real.exp (E_half_fn (mkHalf σ₀ p.1)) * g (mkHalf σ₀ p.1)) *
              (Real.exp (E_half_fn (mkHalf σ₀ p.2)) * g (mkHalf σ₀ p.2))) := by
      rintro ⟨σ₁, σ₂⟩
      rw [henergy_decomp σ₀ σ₁ σ₂, Real.exp_add, Real.exp_add]
      have hobs1 : g (fun u => Φ.symm (σ₀, (σ₁, σ₂)) u.1) = g (mkHalf σ₀ σ₁) :=
        congrArg g (hrestrict_eq σ₀ σ₁ σ₂)
      have hobs2 : g (fun u => Φ.symm (σ₀, (σ₁, σ₂)) (θ u.1)) = g (mkHalf σ₀ σ₂) := by
        have hth := hsymm_theta σ₀ σ₁ σ₂
        have : (fun u : {u : V // ¬ isPos (θ u)} => Φ.symm (σ₀, (σ₁, σ₂)) (θ u.1)) =
            (fun u : {u : V // ¬ isPos (θ u)} => Φ.symm (σ₀, (σ₂, σ₁)) u.1) :=
          funext fun u => congrFun hth u.1
        rw [this, hrestrict_eq σ₀ σ₂ σ₁]
      dsimp [obs]
      rw [hobs1, hobs2]
      ring
    simp_rw [hinner, integral_const_mul]
    refine mul_nonneg (Real.exp_pos _).le ?_
    let f : (P → Spin n) → ℝ :=
      fun s => Real.exp (E_half_fn (mkHalf σ₀ s)) * g (mkHalf σ₀ s)
    exact (integral_prod_mul (μ := μ_P) (ν := μ_P) f f).symm ▸ mul_self_nonneg _
  · exact ((Real.continuous_exp.comp (continuous_quotEnergy proj β)).measurable.div_const
      _).ennreal_ofReal
  · exact Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

/-! #### Elementary `ZMod (2 * L)` half-space lemmas -/

private def zmodIsPos (L : ℕ) (a : ZMod (2 * L)) : Prop :=
  0 < a.val ∧ a.val < L

private lemma zmod_neg_val_of_pos {L : ℕ} [NeZero (2 * L)] {a : ZMod (2 * L)} (ha : 0 < a.val) :
    (-a).val = 2 * L - a.val := by
  have hlt : a.val < 2 * L := ZMod.val_lt a
  let b : ℕ := 2 * L - a.val
  have hb_lt : b < 2 * L := by omega
  have hadd : a + (b : ZMod (2 * L)) = 0 := by
    conv_lhs => rw [← ZMod.natCast_zmod_val a]
    rw [← Nat.cast_add, show a.val + b = 2 * L by omega, ZMod.natCast_self]
  have hneg : -a = (b : ZMod (2 * L)) := neg_eq_of_add_eq_zero_right hadd
  rw [hneg, ZMod.val_natCast, Nat.mod_eq_of_lt hb_lt]

private lemma zmodIsPos_disj {L : ℕ} (hL : 2 ≤ L) (a : ZMod (2 * L)) (ha : zmodIsPos L a) :
    ¬ zmodIsPos L (-a) := by
  have : NeZero (2 * L) := ⟨by omega⟩
  intro hneg
  have hval := zmod_neg_val_of_pos ha.1
  dsimp [zmodIsPos] at ha hneg
  omega

private lemma zmod_eq_zero_or_L_of_not_pos {L : ℕ} (hL : 2 ≤ L) (a : ZMod (2 * L))
    (h1 : ¬ zmodIsPos L a) (h2 : ¬ zmodIsPos L (-a)) :
    a = 0 ∨ a = (L : ZMod (2 * L)) := by
  have : NeZero (2 * L) := ⟨by omega⟩
  have hlt : a.val < 2 * L := ZMod.val_lt a
  by_cases hz : a.val = 0
  · left; rw [← ZMod.natCast_zmod_val a, hz, Nat.cast_zero]
  · have hge : L ≤ a.val := by
      dsimp [zmodIsPos] at h1; omega
    by_cases heqL : a.val = L
    · right; rw [← ZMod.natCast_zmod_val a, heqL]
    · exfalso
      have hgt : L < a.val := by omega
      have hval := zmod_neg_val_of_pos (Nat.pos_of_ne_zero hz)
      exact h2 ⟨by omega, by omega⟩

private lemma zmod_no_step_pos_to_neg {L : ℕ} (hL : 2 ≤ L) (a b : ZMod (2 * L))
    (ha : zmodIsPos L a) (hb : zmodIsPos L (-b)) :
    b ≠ a ∧ b ≠ a + 1 ∧ b ≠ a - 1 := by
  have : NeZero (2 * L) := ⟨by omega⟩
  have hb_ne : (-b).val > 0 := hb.1
  have hneg_neg : b = -(-b) := (neg_neg b).symm
  have hb_val : b.val = 2 * L - (-b).val := by
    conv_lhs => rw [hneg_neg]
    exact zmod_neg_val_of_pos hb_ne
  have hb_gt : L < b.val := by dsimp [zmodIsPos] at hb; omega
  have ha1_val : (a + 1).val = a.val + 1 := by
    have : a + 1 = ((a.val + 1 : ℕ) : ZMod (2 * L)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val a]
      push_cast; rfl
    rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by dsimp [zmodIsPos] at ha; omega)]
  have hasub_val : (a - 1).val = a.val - 1 := by
    have ha_pos : 1 ≤ a.val := ha.1
    have hadd1 : ((a.val - 1 : ℕ) : ZMod (2 * L)) + 1 = a := by
      have hcast : ((a.val - 1 : ℕ) : ZMod (2 * L)) + 1 =
          (((a.val - 1) + 1 : ℕ) : ZMod (2 * L)) := by push_cast; rfl
      rw [hcast, show (a.val - 1) + 1 = a.val by omega, ZMod.natCast_zmod_val]
    have hsub_eq : a - 1 = ((a.val - 1 : ℕ) : ZMod (2 * L)) := (eq_sub_of_add_eq hadd1).symm
    rw [hsub_eq, ZMod.val_natCast, Nat.mod_eq_of_lt (by dsimp [zmodIsPos] at ha; omega)]
  dsimp [zmodIsPos] at ha
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := congrArg ZMod.val h; omega
  · have := congrArg ZMod.val h; omega
  · have := congrArg ZMod.val h; omega

private lemma not_zmodIsPos_neg_intCast {L : ℕ} (hL : 2 ≤ L) {z : ℤ}
    (hz0 : 0 ≤ z) (hzL : z.natAbs < L) :
    ¬ zmodIsPos L (-(z : ZMod (2 * L))) := by
  have : NeZero (2 * L) := ⟨by omega⟩
  have hz_eq : z = (z.natAbs : ℤ) := (Int.natAbs_of_nonneg hz0).symm
  rw [hz_eq, Int.cast_natCast]
  by_cases hm0 : z.natAbs = 0
  · rw [hm0, Nat.cast_zero, neg_zero]
    intro h; exact lt_irrefl 0 (by simpa [ZMod.val_zero] using h.1)
  · have hval : ((z.natAbs : ℕ) : ZMod (2 * L)).val = z.natAbs := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hneg_val := zmod_neg_val_of_pos (a := ((z.natAbs : ℕ) : ZMod (2 * L))) (by omega)
    intro h
    dsimp [zmodIsPos] at h
    omega

/-! #### Case 1: Axial Through-Sites (`h = e_0`, `m = 0`) -/

private def axialProj (d L : ℕ) : Site d →+ TorusSite d (2 * L) where
  toFun z i := (z i : ZMod (2 * L))
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

private lemma axialProj_period {d L : ℕ} (hL : 1 ≤ L) (z : Site d)
    (hz : axialProj d L z = 0) (hnorm : linfNorm z < L) : z = 0 := by
  ext i
  have hi : ((z i : ℤ) : ZMod (2 * L)) = 0 := congrFun hz i
  have hdvd : ((2 * L : ℕ) : ℤ) ∣ z i := (ZMod.intCast_zmod_eq_zero_iff_dvd (z i) (2 * L)).mp hi
  have habs : (z i).natAbs < 2 * L := by
    have : (z i).natAbs ≤ linfNorm z :=
      Finset.le_sup (f := fun j : Fin d => (z j).natAbs) (Finset.mem_univ i)
    omega
  rcases hdvd with ⟨q, hq⟩
  have hq0 : q = 0 := by
    by_contra hqne
    have h1 : 1 ≤ q.natAbs := Int.natAbs_pos.mpr hqne
    have h2 : 2 * L ≤ (z i).natAbs := by
      rw [hq, Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.le_mul_of_pos_right (2 * L) h1
    omega
  rw [hq, hq0, mul_zero]
  rfl

private lemma twoPoint_axial0_nonneg
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (u : Spin n)
    (β : ℝ) (hβ : 0 < β) (hc : β ≤ betaC d n u)
    (μ : Measure (Config d n)) (hg : IsZeroFieldGibbsState β μ) (hs : IsStationary μ)
    (N : ℕ) (y : Fin N → Site d)
    (hy : ∀ r, 0 ≤ latticeDot (y r) (axialNormal d hd)) (c : Fin N → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * twoPoint μ (y j - reflectedSite (axialNormal d hd) (y i)) := by
  have : IsProbabilityMeasure μ := hg.1
  have : NeZero n := ⟨by omega⟩
  have hq := twoPoint_quadForm_eq_sum_coord_integral μ hs (axialNormal d hd) 0 N y c
  simp only [zero_smul, add_zero, sub_zero] at hq
  rw [hq]
  refine Finset.sum_nonneg fun a _ => ?_
  have hcont_coord : ∀ z : Site d, Continuous (fun ω : Config d n => (ω z : Vec n) a) := fun z =>
    (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) a).comp
      (continuous_subtype_val.comp (continuous_apply z))
  let Φ : Config d n → ℝ := fun ω =>
    (∑ i : Fin N, c i * (ω (reflectedSite (axialNormal d hd) (y i)) : Vec n) a) *
      (∑ j : Fin N, c j * (ω (y j) : Vec n) a)
  have hcont_Φ : Continuous Φ :=
    (continuous_finsetSum _ fun i _ => continuous_const.mul (hcont_coord _)).mul
      (continuous_finsetSum _ fun j _ => continuous_const.mul (hcont_coord _))
  have : ∀ k : ℕ, NeZero (2 * (k + 3)) := fun k => ⟨by omega⟩
  refine nonneg_integral_of_quotSpinLaw_seq d n hd hn u β hβ hc μ hg hs
    (V := fun k => TorusSite d (2 * (k + 3)))
    (fun k => axialProj d (k + 3))
    (fun k z hz hnorm => axialProj_period (by omega) z hz hnorm)
    Φ hcont_Φ ?_
  let K : ℕ := Finset.univ.sup (fun r : Fin N => (y r (fin0 d hd)).natAbs)
  refine ⟨K, fun k hk => ?_⟩
  let L : ℕ := k + 3
  have hL2 : 2 ≤ L := by omega
  let θ : TorusSite d (2 * L) → TorusSite d (2 * L) :=
    fun v j => if j = fin0 d hd then -v j else v j
  have hθ_inv : ∀ v : TorusSite d (2 * L), θ (θ v) = v := by
    intro v; ext j; dsimp [θ]; by_cases hj : j = fin0 d hd <;> simp [hj]
  have hθ_proj : ∀ z : Site d,
      axialProj d L (reflectedSite (axialNormal d hd) z) = θ (axialProj d L z) := by
    intro z
    ext j
    rw [reflectedSite, latticeDot_axialNormal_self hd, latticeDot_axialNormal hd z, Int.ediv_one]
    dsimp [axialProj, θ, axialNormal, unitStep]
    by_cases hj : j = fin0 d hd
    · subst hj; simp; ring
    · simp [hj]
  have hθ_add : ∀ v₁ v₂ : TorusSite d (2 * L), θ (v₁ + v₂) = θ v₁ + θ v₂ := by
    intro v₁ v₂; ext j; dsimp [θ]
    by_cases hj : j = fin0 d hd
    · simp [hj]; abel
    · simp [hj]
  have hθ_sub : ∀ v₁ v₂ : TorusSite d (2 * L), θ (v₁ - v₂) = θ v₁ - θ v₂ := by
    intro v₁ v₂; ext j; dsimp [θ]
    by_cases hj : j = fin0 d hd
    · simp [hj]; abel
    · simp [hj]
  have hθ_edges : ∀ e ∈ quotEdges (axialProj d L), Sym2.map θ e ∈ quotEdges (axialProj d L) := by
    intro e he
    simp only [quotEdges, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      quotNeighbors, Finset.mem_insert, Finset.mem_singleton] at he ⊢
    rcases he with ⟨v, w, ⟨j, rfl | rfl⟩, rfl⟩
    · refine ⟨θ v, θ (v + axialProj d L (unitStep j)), ⟨j, ?_⟩, rfl⟩
      rw [hθ_add]
      by_cases hj : j = fin0 d hd
      · right
        have : θ (axialProj d L (unitStep j)) = -axialProj d L (unitStep j) := by
          ext r; dsimp [θ, axialProj, unitStep]; by_cases hr : r = fin0 d hd <;> simp [hr, hj]
        rw [this, sub_eq_add_neg]
      · left
        have : θ (axialProj d L (unitStep j)) = axialProj d L (unitStep j) := by
          ext r; dsimp [θ, axialProj, unitStep]; by_cases hr : r = fin0 d hd <;> simp [hr, Ne.symm hj]
        rw [this]
    · refine ⟨θ v, θ (v - axialProj d L (unitStep j)), ⟨j, ?_⟩, rfl⟩
      rw [hθ_sub]
      by_cases hj : j = fin0 d hd
      · left
        have : θ (axialProj d L (unitStep j)) = -axialProj d L (unitStep j) := by
          ext r; dsimp [θ, axialProj, unitStep]; by_cases hr : r = fin0 d hd <;> simp [hr, hj]
        rw [this, sub_neg_eq_add]
      · right
        have : θ (axialProj d L (unitStep j)) = axialProj d L (unitStep j) := by
          ext r; dsimp [θ, axialProj, unitStep]; by_cases hr : r = fin0 d hd <;> simp [hr, Ne.symm hj]
        rw [this]
  let isPos : TorusSite d (2 * L) → Prop := fun v => zmodIsPos L (v (fin0 d hd))
  have hdisj : ∀ v, isPos v → ¬ isPos (θ v) := by
    intro v hv; dsimp [isPos, θ]; simpa using zmodIsPos_disj hL2 (v (fin0 d hd)) hv
  have hfix : ∀ v, ¬ isPos v → ¬ isPos (θ v) → θ v = v := by
    intro v hv1 hv2
    have hv2' : ¬ zmodIsPos L (-(v (fin0 d hd))) := by simpa [isPos, θ] using hv2
    rcases zmod_eq_zero_or_L_of_not_pos hL2 (v (fin0 d hd)) hv1 hv2' with h0 | hL_eq
    · ext j; dsimp [θ]; by_cases hj : j = fin0 d hd
      · subst hj; simp [h0]
      · simp [hj]
    · ext j; dsimp [θ]; by_cases hj : j = fin0 d hd
      · subst hj
        simp only [↓reduceIte, hL_eq]
        have hsum : ((L : ℕ) : ZMod (2 * L)) + ((L : ℕ) : ZMod (2 * L)) = 0 := by
          rw [← Nat.cast_add, show L + L = 2 * L by omega, ZMod.natCast_self]
        exact neg_eq_of_add_eq_zero_right hsum
      · simp [hj]
  have hnocross : ∀ v w, isPos v → isPos (θ w) → s(v, w) ∉ quotEdges (axialProj d L) := by
    intro v w hv hw he
    have hw' : zmodIsPos L (-(w (fin0 d hd))) := by simpa [isPos, θ] using hw
    have hstep := zmod_no_step_pos_to_neg hL2 (v (fin0 d hd)) (w (fin0 d hd)) hv hw'
    simp only [quotEdges, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      quotNeighbors, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with ⟨p, q, ⟨j, hq | hq⟩, heq⟩
    · rw [Sym2.eq_iff] at heq
      have hstep_j : axialProj d L (unitStep j) (fin0 d hd) = 0 ∨
          axialProj d L (unitStep j) (fin0 d hd) = 1 := by
        dsimp [axialProj, unitStep]; by_cases hj : fin0 d hd = j <;> simp [hj]
      rcases heq with ⟨hp, hq'⟩ | ⟨hp, hq'⟩
      · subst p; subst q
        rcases hstep_j with hs0 | hs1
        · exact hstep.1 (by simp [hq, hs0])
        · exact hstep.2.1 (by simp [hq, hs1])
      · subst p; subst q
        have hcoord : v (fin0 d hd) = w (fin0 d hd) + axialProj d L (unitStep j) (fin0 d hd) :=
          congrFun hq (fin0 d hd)
        rcases hstep_j with hs0 | hs1
        · rw [hs0, add_zero] at hcoord; exact hstep.1 hcoord.symm
        · rw [hs1] at hcoord; exact hstep.2.2 (eq_sub_of_add_eq hcoord.symm)
    · rw [Sym2.eq_iff] at heq
      have hstep_j : axialProj d L (unitStep j) (fin0 d hd) = 0 ∨
          axialProj d L (unitStep j) (fin0 d hd) = 1 := by
        dsimp [axialProj, unitStep]; by_cases hj : fin0 d hd = j <;> simp [hj]
      rcases heq with ⟨hp, hq'⟩ | ⟨hp, hq'⟩
      · subst p; subst q
        rcases hstep_j with hs0 | hs1
        · exact hstep.1 (by simp [hq, hs0])
        · exact hstep.2.2 (by simp [hq, hs1])
      · subst p; subst q
        have hcoord : v (fin0 d hd) = w (fin0 d hd) - axialProj d L (unitStep j) (fin0 d hd) :=
          congrFun hq (fin0 d hd)
        rcases hstep_j with hs0 | hs1
        · rw [hs0, sub_zero] at hcoord; exact hstep.1 hcoord.symm
        · rw [hs1] at hcoord; exact hstep.2.1 (eq_add_of_sub_eq hcoord.symm)
  have hy_in : ∀ r : Fin N, ¬ isPos (θ (axialProj d L (y r))) := by
    intro r
    have h0 : 0 ≤ y r (fin0 d hd) := by
      have := hy r; rwa [latticeDot_axialNormal] at this
    have hlt : (y r (fin0 d hd)).natAbs < L := by
      have : (y r (fin0 d hd)).natAbs ≤ K :=
        Finset.le_sup (f := fun r : Fin N => (y r (fin0 d hd)).natAbs) (Finset.mem_univ r)
      omega
    simpa [isPos, θ, axialProj] using not_zmodIsPos_neg_intCast hL2 h0 hlt
  let HalfT := {v : TorusSite d (2 * L) // ¬ isPos (θ v)}
  let g : (HalfT → Spin n) → ℝ :=
    fun η => ∑ r : Fin N, c r * (η ⟨axialProj d L (y r), hy_in r⟩ : Vec n) a
  have hg_cont : Continuous g :=
    continuous_finsetSum _ fun r _ => continuous_const.mul
      ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) a).comp
        (continuous_subtype_val.comp
          (continuous_apply (⟨axialProj d L (y r), hy_in r⟩ : HalfT))))
  have hmain := quotSpinLaw_throughSites_nonneg (axialProj d L) β θ hθ_inv hθ_edges
    isPos hdisj hfix hnocross g hg_cont
  refine hmain.trans_eq (integral_congr_ae (Eventually.of_forall fun σ => ?_))
  dsimp [Φ, quotToConfig, g]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hθ_proj (y r)]

/-! #### Case 3: Diagonal Through-Sites (`h = e_0 + e_1`, `m = 0`) -/

private abbrev DiagQuot (d L : ℕ) :=
  ZMod (2 * L) × ({i : Fin d // i.val ≠ 0} → ZMod L)

private def diagProj (d L : ℕ) (hd : 3 ≤ d) : Site d →+ DiagQuot d L where
  toFun z := (((z (fin0 d hd) + z (fin1 d hd) : ℤ) : ZMod (2 * L)),
    fun i => (z i.1 : ZMod L))
  map_zero' := by
    apply Prod.ext
    · simp
    · funext i; simp
  map_add' x y := by
    apply Prod.ext
    · change (((x (fin0 d hd) + y (fin0 d hd)) + (x (fin1 d hd) + y (fin1 d hd)) : ℤ) :
          ZMod (2 * L)) =
        ((x (fin0 d hd) + x (fin1 d hd) : ℤ) : ZMod (2 * L)) +
          ((y (fin0 d hd) + y (fin1 d hd) : ℤ) : ZMod (2 * L))
      push_cast; ring
    · funext i; simp

private lemma diagProj_period {d L : ℕ} (hd : 3 ≤ d) (hL : 1 ≤ L) (z : Site d)
    (hz : diagProj d L hd z = 0) (hnorm : linfNorm z < L) : z = 0 := by
  have hsmall : ∀ (m : ℤ) (N : ℕ), 1 ≤ N → ((N : ℕ) : ℤ) ∣ m → m.natAbs < N → m = 0 := by
    intro m N _ ⟨q, hq⟩ habs
    have hq0 : q = 0 := by
      by_contra hqne
      have h1 : 1 ≤ q.natAbs := Int.natAbs_pos.mpr hqne
      have h2 : N ≤ m.natAbs := by
        rw [hq, Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.le_mul_of_pos_right N h1
      omega
    rw [hq, hq0, mul_zero]
  have hother : ∀ i : Fin d, i.val ≠ 0 → z i = 0 := by
    intro i hi
    have hmod : ((z i : ℤ) : ZMod L) = 0 := congrFun (congrArg Prod.snd hz) ⟨i, hi⟩
    have hdvd : ((L : ℕ) : ℤ) ∣ z i := (ZMod.intCast_zmod_eq_zero_iff_dvd (z i) L).mp hmod
    have habs : (z i).natAbs < L :=
      (Finset.le_sup (f := fun j : Fin d => (z j).natAbs) (Finset.mem_univ i)).trans_lt hnorm
    exact hsmall (z i) L hL hdvd habs
  have hz1 : z (fin1 d hd) = 0 := hother (fin1 d hd) (by dsimp [fin1]; omega)
  have hz0 : z (fin0 d hd) = 0 := by
    have hmod : ((z (fin0 d hd) + z (fin1 d hd) : ℤ) : ZMod (2 * L)) = 0 := congrArg Prod.fst hz
    rw [hz1, add_zero] at hmod
    have hdvd : ((2 * L : ℕ) : ℤ) ∣ z (fin0 d hd) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (z (fin0 d hd)) (2 * L)).mp hmod
    have habs : (z (fin0 d hd)).natAbs < 2 * L := by
      have := (Finset.le_sup (f := fun j : Fin d => (z j).natAbs)
        (Finset.mem_univ (fin0 d hd))).trans_lt hnorm
      omega
    exact hsmall (z (fin0 d hd)) (2 * L) (by omega) hdvd habs
  ext i
  by_cases hi : i.val = 0
  · have : i = fin0 d hd := Fin.ext hi
    rw [this, hz0]; rfl
  · rw [hother i hi]; rfl

private def diagReflectQ {d L : ℕ} (p : DiagQuot d L) : DiagQuot d L :=
  (-p.1, fun i =>
    if i.1.val = 1 then p.2 i - ZMod.castHom (dvd_mul_left L 2) (ZMod L) p.1
    else p.2 i)

private lemma diagReflectQ_involutive {d L : ℕ} (p : DiagQuot d L) :
    diagReflectQ (diagReflectQ p) = p := by
  apply Prod.ext
  · unfold diagReflectQ; simp
  · funext i
    unfold diagReflectQ; dsimp only
    by_cases hi : i.1.val = 1
    · simp only [hi, ↓reduceIte, map_neg]; abel
    · simp [hi]

private lemma diagReflectQ_add {d L : ℕ} (p q : DiagQuot d L) :
    diagReflectQ (p + q) = diagReflectQ p + diagReflectQ q := by
  apply Prod.ext
  · unfold diagReflectQ; simp only [Prod.fst_add]; abel
  · funext i
    unfold diagReflectQ
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    by_cases hi : i.1.val = 1
    · simp only [hi, ↓reduceIte, map_add]; abel
    · simp [hi]

private lemma diagReflectQ_sub {d L : ℕ} (p q : DiagQuot d L) :
    diagReflectQ (p - q) = diagReflectQ p - diagReflectQ q := by
  apply Prod.ext
  · unfold diagReflectQ; simp only [Prod.fst_sub]; abel
  · funext i
    unfold diagReflectQ
    simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]
    by_cases hi : i.1.val = 1
    · simp only [hi, ↓reduceIte, map_sub]; abel
    · simp [hi]

private lemma diagProj_reflectedSite {d L : ℕ} (hd : 3 ≤ d) (z : Site d) :
    diagProj d L hd (reflectedSite (diagNormal d hd) z) =
      diagReflectQ (diagProj d L hd z) := by
  have hi₀₁ := fin0_ne_fin1 hd
  have href0 : reflectedSite (diagNormal d hd) z (fin0 d hd) = -z (fin1 d hd) := by
    rw [reflectedSite, latticeDot_diagNormal_self hd, latticeDot_diagNormal hd z,
      Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
    dsimp [diagNormal, unitStep]
    simp only [↓reduceIte, hi₀₁]
    ring
  have href1 : reflectedSite (diagNormal d hd) z (fin1 d hd) = -z (fin0 d hd) := by
    rw [reflectedSite, latticeDot_diagNormal_self hd, latticeDot_diagNormal hd z,
      Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
    dsimp [diagNormal, unitStep]
    simp only [↓reduceIte, hi₀₁.symm]
    ring
  have href_other : ∀ k : Fin d, k.val ≠ 0 → k.val ≠ 1 →
      reflectedSite (diagNormal d hd) z k = z k := by
    intro k hk0 hk1
    rw [reflectedSite, latticeDot_diagNormal_self hd, latticeDot_diagNormal hd z,
      Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
    have hne0 : k ≠ fin0 d hd := fun h => hk0 (congrArg Fin.val h)
    have hne1 : k ≠ fin1 d hd := fun h => hk1 (congrArg Fin.val h)
    dsimp [diagNormal, unitStep]
    simp [hne0, hne1]
  apply Prod.ext
  · change ((reflectedSite (diagNormal d hd) z (fin0 d hd) +
        reflectedSite (diagNormal d hd) z (fin1 d hd) : ℤ) : ZMod (2 * L)) =
      -((z (fin0 d hd) + z (fin1 d hd) : ℤ) : ZMod (2 * L))
    rw [href0, href1]
    push_cast; ring
  · funext i
    unfold diagReflectQ diagProj; dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    by_cases hi1 : i.1.val = 1
    · have hi_eq : i.1 = fin1 d hd := Fin.ext hi1
      simp only [hi1, ↓reduceIte]
      rw [hi_eq, href1, map_intCast]
      push_cast; ring
    · simp only [hi1, ↓reduceIte, href_other i.1 i.2 hi1]

private lemma twoPoint_diag0_nonneg
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (u : Spin n)
    (β : ℝ) (hβ : 0 < β) (hc : β ≤ betaC d n u)
    (μ : Measure (Config d n)) (hg : IsZeroFieldGibbsState β μ) (hs : IsStationary μ)
    (N : ℕ) (y : Fin N → Site d)
    (hy : ∀ r, 0 ≤ latticeDot (y r) (diagNormal d hd)) (c : Fin N → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * twoPoint μ (y j - reflectedSite (diagNormal d hd) (y i)) := by
  have : IsProbabilityMeasure μ := hg.1
  have : NeZero n := ⟨by omega⟩
  have hi₀₁ := fin0_ne_fin1 hd
  have hh₁_norm : ReflectionNormal (diagNormal d hd) :=
    Or.inr ⟨fin0 d hd, fin1 d hd, hi₀₁, 1, 1, rfl, rfl, by simp [diagNormal]⟩
  obtain ⟨τ₁, hτ₁_eq, _, _⟩ := exists_signedPerm_reflectedSite hh₁_norm
  have hq := twoPoint_quadForm_eq_sum_coord_integral μ hs (diagNormal d hd) 0 N y c
  simp only [zero_smul, add_zero, sub_zero] at hq
  rw [hq]
  refine Finset.sum_nonneg fun a _ => ?_
  have hcont_coord : ∀ z : Site d, Continuous (fun ω : Config d n => (ω z : Vec n) a) := fun z =>
    (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) a).comp
      (continuous_subtype_val.comp (continuous_apply z))
  let Φ : Config d n → ℝ := fun ω =>
    (∑ i : Fin N, c i * (ω (reflectedSite (diagNormal d hd) (y i)) : Vec n) a) *
      (∑ j : Fin N, c j * (ω (y j) : Vec n) a)
  have hcont_Φ : Continuous Φ :=
    (continuous_finsetSum _ fun i _ => continuous_const.mul (hcont_coord _)).mul
      (continuous_finsetSum _ fun j _ => continuous_const.mul (hcont_coord _))
  have : ∀ k : ℕ, NeZero (k + 3) := fun k => ⟨by omega⟩
  have : ∀ k : ℕ, NeZero (2 * (k + 3)) := fun k => ⟨by omega⟩
  refine nonneg_integral_of_quotSpinLaw_seq d n hd hn u β hβ hc μ hg hs
    (V := fun k => DiagQuot d (k + 3))
    (fun k => diagProj d (k + 3) hd)
    (fun k z hz hnorm => diagProj_period hd (by omega) z hz hnorm)
    Φ hcont_Φ ?_
  let K : ℕ := Finset.univ.sup (fun r : Fin N => (y r (fin0 d hd) + y r (fin1 d hd)).natAbs)
  refine ⟨K, fun k hk => ?_⟩
  let L : ℕ := k + 3
  have hL2 : 2 ≤ L := by omega
  let projL := diagProj d L hd
  have hθ_edges : ∀ e ∈ quotEdges projL, Sym2.map diagReflectQ e ∈ quotEdges projL := by
    intro e he
    simp only [quotEdges, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      quotNeighbors, Finset.mem_insert, Finset.mem_singleton] at he ⊢
    rcases he with ⟨v, w, ⟨j, rfl | rfl⟩, rfl⟩
    · refine ⟨diagReflectQ v, diagReflectQ (v + projL (unitStep j)), ⟨τ₁.perm j, ?_⟩, rfl⟩
      rw [diagReflectQ_add, ← diagProj_reflectedSite hd (unitStep j), hτ₁_eq (unitStep j)]
      rcases τ₁.apply_unitStep j with hstep | hstep
      · left; rw [hstep]
      · right; rw [hstep, map_neg, sub_eq_add_neg]
    · refine ⟨diagReflectQ v, diagReflectQ (v - projL (unitStep j)), ⟨τ₁.perm j, ?_⟩, rfl⟩
      rw [diagReflectQ_sub, ← diagProj_reflectedSite hd (unitStep j), hτ₁_eq (unitStep j)]
      rcases τ₁.apply_unitStep j with hstep | hstep
      · right; rw [hstep]
      · left; rw [hstep, map_neg, sub_neg_eq_add]
  let isPos : DiagQuot d L → Prop := fun p => zmodIsPos L p.1
  have hdisj : ∀ p, isPos p → ¬ isPos (diagReflectQ p) := by
    intro p hp; dsimp [isPos, diagReflectQ]; exact zmodIsPos_disj hL2 p.1 hp
  have hfix : ∀ p, ¬ isPos p → ¬ isPos (diagReflectQ p) → diagReflectQ p = p := by
    intro p hp1 hp2
    have hp2' : ¬ zmodIsPos L (-p.1) := by simpa [isPos, diagReflectQ] using hp2
    rcases zmod_eq_zero_or_L_of_not_pos hL2 p.1 hp1 hp2' with h0 | hL_eq
    · apply Prod.ext
      · unfold diagReflectQ; simp [h0]
      · funext i; unfold diagReflectQ; simp [h0]
    · apply Prod.ext
      · unfold diagReflectQ; dsimp only
        rw [hL_eq]
        have hsum : ((L : ℕ) : ZMod (2 * L)) + ((L : ℕ) : ZMod (2 * L)) = 0 := by
          rw [← Nat.cast_add, show L + L = 2 * L by omega, ZMod.natCast_self]
        exact neg_eq_of_add_eq_zero_right hsum
      · funext i
        unfold diagReflectQ; dsimp only
        by_cases hi : i.1.val = 1
        · simp only [hi, ↓reduceIte, hL_eq, map_natCast, ZMod.natCast_self, sub_zero]
        · simp [hi]
  have hstep_projL : ∀ j : Fin d, (projL (unitStep j)).1 = 0 ∨ (projL (unitStep j)).1 = 1 := by
    intro j
    dsimp [projL, diagProj, unitStep]
    by_cases hj0 : fin0 d hd = j
    · subst hj0; simp [hi₀₁.symm]
    · by_cases hj1 : fin1 d hd = j
      · subst hj1; simp [hi₀₁]
      · simp [hj0, hj1]
  have hnocross : ∀ v w, isPos v → isPos (diagReflectQ w) → s(v, w) ∉ quotEdges projL := by
    intro v w hv hw he
    have hw' : zmodIsPos L (-w.1) := by simpa [isPos, diagReflectQ] using hw
    have hstep := zmod_no_step_pos_to_neg hL2 v.1 w.1 hv hw'
    simp only [quotEdges, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      quotNeighbors, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with ⟨p, q, ⟨j, hq | hq⟩, heq⟩
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨hp, hq'⟩ | ⟨hp, hq'⟩
      · subst p; subst q
        rcases hstep_projL j with hs0 | hs1
        · exact hstep.1 (by have := congrArg Prod.fst hq; simpa [hs0] using this)
        · exact hstep.2.1 (by have := congrArg Prod.fst hq; simpa [hs1] using this)
      · subst p; subst q
        have hcoord : v.1 = w.1 + (projL (unitStep j)).1 := congrArg Prod.fst hq
        rcases hstep_projL j with hs0 | hs1
        · rw [hs0, add_zero] at hcoord; exact hstep.1 hcoord.symm
        · rw [hs1] at hcoord; exact hstep.2.2 (eq_sub_of_add_eq hcoord.symm)
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨hp, hq'⟩ | ⟨hp, hq'⟩
      · subst p; subst q
        rcases hstep_projL j with hs0 | hs1
        · exact hstep.1 (by have := congrArg Prod.fst hq; simpa [hs0] using this)
        · exact hstep.2.2 (by have := congrArg Prod.fst hq; simpa [hs1] using this)
      · subst p; subst q
        have hcoord : v.1 = w.1 - (projL (unitStep j)).1 := congrArg Prod.fst hq
        rcases hstep_projL j with hs0 | hs1
        · rw [hs0, sub_zero] at hcoord; exact hstep.1 hcoord.symm
        · rw [hs1] at hcoord; exact hstep.2.1 (eq_add_of_sub_eq hcoord.symm)
  have hy_in : ∀ r : Fin N, ¬ isPos (diagReflectQ (projL (y r))) := by
    intro r
    have h0 : 0 ≤ y r (fin0 d hd) + y r (fin1 d hd) := by
      have := hy r; rwa [latticeDot_diagNormal] at this
    have hlt : (y r (fin0 d hd) + y r (fin1 d hd)).natAbs < L := by
      have : (y r (fin0 d hd) + y r (fin1 d hd)).natAbs ≤ K :=
        Finset.le_sup (f := fun r : Fin N => (y r (fin0 d hd) + y r (fin1 d hd)).natAbs)
          (Finset.mem_univ r)
      omega
    simpa [isPos, diagReflectQ, projL, diagProj] using not_zmodIsPos_neg_intCast hL2 h0 hlt
  let HalfD := {p : DiagQuot d L // ¬ isPos (diagReflectQ p)}
  let g : (HalfD → Spin n) → ℝ :=
    fun η => ∑ r : Fin N, c r * (η ⟨projL (y r), hy_in r⟩ : Vec n) a
  have hg_cont : Continuous g :=
    continuous_finsetSum _ fun r _ => continuous_const.mul
      ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) a).comp
        (continuous_subtype_val.comp (continuous_apply (⟨projL (y r), hy_in r⟩ : HalfD))))
  have hmain := quotSpinLaw_throughSites_nonneg projL β diagReflectQ diagReflectQ_involutive
    hθ_edges isPos hdisj hfix hnocross g hg_cont
  refine hmain.trans_eq (integral_congr_ae (Eventually.of_forall fun σ => ?_))
  dsimp [Φ, quotToConfig, g]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [diagProj_reflectedSite hd (y r)]

end ThroughSites

/-! ### Between-Sites Reflection Positivity (Axial `m = 1`) -/

section BetweenSites

private def TensorIdx (I : Type) : ℕ → Type
  | 0 => Fin 1
  | m + 1 => TensorIdx I m × I

private instance tensorIdx_fintype (I : Type) [Fintype I] : ∀ m : ℕ, Fintype (TensorIdx I m)
  | 0 => inferInstanceAs (Fintype (Fin 1))
  | m + 1 => @instFintypeProd _ _ (tensorIdx_fintype I m) _

private def tensorMonomial {I : Type} {α : Type*} (φ : I → α → ℝ) :
    ∀ m : ℕ, TensorIdx I m → α → ℝ
  | 0, _, _ => 1
  | m + 1, p, x => tensorMonomial φ m p.1 x * φ p.2 x

private lemma continuous_tensorMonomial {I : Type} {α : Type*} [TopologicalSpace α]
    (φ : I → α → ℝ) (hφ : ∀ i : I, Continuous (φ i)) :
    ∀ (m : ℕ) (γ : TensorIdx I m), Continuous (tensorMonomial φ m γ)
  | 0, _ => continuous_const
  | m + 1, p => (continuous_tensorMonomial φ hφ m p.1).mul (hφ p.2)

private lemma sum_mul_pow_eq_tensorMonomial {I : Type} {α : Type*} [Fintype I]
    (φ : I → α → ℝ) (x y : α) (m : ℕ) :
    (∑ i : I, φ i x * φ i y) ^ m =
      ∑ γ : TensorIdx I m, tensorMonomial φ m γ x * tensorMonomial φ m γ y := by
  induction m with
  | zero =>
    change (1 : ℝ) = @Finset.sum (Fin 1) ℝ _ (@Finset.univ (Fin 1) _) (fun _ => 1 * 1)
    simp
  | succ m ih =>
    rw [pow_succ, ih, Finset.sum_mul_sum]
    symm
    let _ : Fintype (TensorIdx I m) := tensorIdx_fintype I m
    exact (Fintype.sum_prod_type
      (fun p : TensorIdx I m × I =>
        (tensorMonomial φ m p.1 x * φ p.2 x) * (tensorMonomial φ m p.1 y * φ p.2 y))).trans
      (Fintype.sum_congr _ _ fun γ => Fintype.sum_congr _ _ fun i => by ring)

private lemma zmod_neg_sub_one_val {L : ℕ} (hL : 1 ≤ L) (r : ZMod (2 * L)) :
    have : NeZero (2 * L) := ⟨by omega⟩
    (-r - 1).val = 2 * L - 1 - r.val := by
  have : NeZero (2 * L) := ⟨by omega⟩
  have hr : r.val < 2 * L := ZMod.val_lt r
  let m : ℕ := 2 * L - 1 - r.val
  have hm_lt : m < 2 * L := by omega
  have hadd : (r + 1) + (m : ZMod (2 * L)) = 0 := by
    conv_lhs => rw [← ZMod.natCast_zmod_val r]
    have hcast : ((r.val : ℕ) : ZMod (2 * L)) + 1 + (m : ZMod (2 * L)) =
        ((r.val + 1 + m : ℕ) : ZMod (2 * L)) := by push_cast; rfl
    rw [hcast, show r.val + 1 + m = 2 * L by omega, ZMod.natCast_self]
  have heq : -r - 1 = (m : ZMod (2 * L)) := by
    have h1 : -(r + 1) = (m : ZMod (2 * L)) := neg_eq_of_add_eq_zero_right hadd
    have h2 : -r - 1 = -(r + 1) := by ring
    exact h2.trans h1
  rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt hm_lt]

private lemma hasSum_exp_div_fact (x : ℝ) :
    HasSum (fun m : ℕ => x ^ m / (Nat.factorial m : ℝ)) (Real.exp x) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x
  simpa [Real.exp_eq_exp_ℝ] using h

private lemma twoPoint_axial1_nonneg
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (u : Spin n)
    (β : ℝ) (hβ : 0 < β) (hc : β ≤ betaC d n u)
    (μ : Measure (Config d n)) (hg : IsZeroFieldGibbsState β μ) (hs : IsStationary μ)
    (N : ℕ) (y : Fin N → Site d)
    (hy : ∀ r, 0 ≤ latticeDot (y r) (axialNormal d hd)) (c : Fin N → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j *
      twoPoint μ (y j - reflectedSite (axialNormal d hd) (y i) + axialNormal d hd) := by
  have : IsProbabilityMeasure μ := hg.1
  have : NeZero n := ⟨by omega⟩
  have hq := twoPoint_quadForm_eq_sum_coord_integral μ hs (axialNormal d hd) 1 N y c
  simp only [one_smul] at hq
  rw [hq]
  refine Finset.sum_nonneg fun a _ => ?_
  have hcont_coord : ∀ z : Site d, Continuous (fun ω : Config d n => (ω z : Vec n) a) := fun z =>
    (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) a).comp
      (continuous_subtype_val.comp (continuous_apply z))
  let Φ : Config d n → ℝ := fun ω =>
    (∑ i : Fin N, c i * (ω (reflectedSite (axialNormal d hd) (y i) - axialNormal d hd) : Vec n) a) *
      (∑ j : Fin N, c j * (ω (y j) : Vec n) a)
  have hcont_Φ : Continuous Φ :=
    (continuous_finsetSum _ fun i _ => continuous_const.mul (hcont_coord _)).mul
      (continuous_finsetSum _ fun j _ => continuous_const.mul (hcont_coord _))
  have : ∀ k : ℕ, NeZero (2 * (k + 3)) := fun k => ⟨by omega⟩
  refine nonneg_integral_of_quotSpinLaw_seq d n hd hn u β hβ hc μ hg hs
    (V := fun k => TorusSite d (2 * (k + 3)))
    (fun k => axialProj d (k + 3))
    (fun k z hz hnorm => axialProj_period (by omega) z hz hnorm)
    Φ hcont_Φ ?_
  let K : ℕ := Finset.univ.sup (fun r : Fin N => (y r (fin0 d hd)).natAbs)
  refine ⟨K, fun k hk => ?_⟩
  let L : ℕ := k + 3
  have hL3 : 3 ≤ L := by omega
  let θ₁ : TorusSite d (2 * L) → TorusSite d (2 * L) :=
    fun v j => if j = fin0 d hd then -v j - 1 else v j
  have hθ₁_inv : ∀ v : TorusSite d (2 * L), θ₁ (θ₁ v) = v := by
    intro v; ext j; dsimp [θ₁]
    by_cases hj : j = fin0 d hd <;> simp [hj]
  have hθ₁_proj : ∀ z : Site d,
      axialProj d L (reflectedSite (axialNormal d hd) z - axialNormal d hd) =
        θ₁ (axialProj d L z) := by
    intro z
    ext j
    rw [map_sub, reflectedSite, latticeDot_axialNormal_self hd, latticeDot_axialNormal hd z,
      Int.ediv_one]
    dsimp [axialProj, θ₁, axialNormal, unitStep]
    by_cases hj : j = fin0 d hd
    · subst hj; simp; ring
    · simp [hj]
  have hθ₁_edges : ∀ e ∈ quotEdges (axialProj d L), Sym2.map θ₁ e ∈ quotEdges (axialProj d L) := by
    intro e he
    simp only [quotEdges, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      quotNeighbors, Finset.mem_insert, Finset.mem_singleton] at he ⊢
    rcases he with ⟨v, w, ⟨j, rfl | rfl⟩, rfl⟩
    · refine ⟨θ₁ v, θ₁ (v + axialProj d L (unitStep j)), ⟨j, ?_⟩, rfl⟩
      by_cases hj : j = fin0 d hd
      · right
        subst hj
        ext r; dsimp [θ₁, axialProj, unitStep]
        by_cases hr : r = fin0 d hd
        · subst hr; simp; ring
        · simp [hr]
      · left
        ext r; dsimp [θ₁, axialProj, unitStep]
        by_cases hr : r = fin0 d hd
        · subst hr; simp [Ne.symm hj]
        · simp [hr]
    · refine ⟨θ₁ v, θ₁ (v - axialProj d L (unitStep j)), ⟨j, ?_⟩, rfl⟩
      by_cases hj : j = fin0 d hd
      · left
        subst hj
        ext r; dsimp [θ₁, axialProj, unitStep]
        by_cases hr : r = fin0 d hd
        · subst hr; simp
        · simp [hr]
      · right
        ext r; dsimp [θ₁, axialProj, unitStep]
        by_cases hr : r = fin0 d hd
        · subst hr; simp [Ne.symm hj]
        · simp [hr]
  -- Partition `TorusSite d (2 * L)` into `isHalf v := (v (fin0 d hd)).val < L` and its complement
  let isHalf : TorusSite d (2 * L) → Prop := fun v => (v (fin0 d hd)).val < L
  have hisHalf_theta_iff : ∀ v : TorusSite d (2 * L), isHalf (θ₁ v) ↔ ¬ isHalf v := by
    intro v
    have hθ_at0 : θ₁ v (fin0 d hd) = -v (fin0 d hd) - 1 := by simp [θ₁]
    dsimp [isHalf]
    rw [hθ_at0]
    have hval := zmod_neg_sub_one_val (by omega : 1 ≤ L) (v (fin0 d hd))
    have hlt := ZMod.val_lt (v (fin0 d hd))
    omega
  let P := {v : TorusSite d (2 * L) // isHalf v}
  let equivNeg1 : {v : TorusSite d (2 * L) // ¬ isHalf v} ≃ P :=
    { toFun := fun w => ⟨θ₁ w.1, (hisHalf_theta_iff w.1).mpr w.2⟩
      invFun := fun p => ⟨θ₁ p.1, fun hp => ((hisHalf_theta_iff p.1).mp hp) p.2⟩
      left_inv := fun w => Subtype.ext (hθ₁_inv w.1)
      right_inv := fun p => Subtype.ext (hθ₁_inv p.1) }
  let Ψ : (TorusSite d (2 * L) → Spin n) ≃ᵐ (P → Spin n) × (P → Spin n) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : TorusSite d (2 * L) => Spin n) isHalf).trans
      ((MeasurableEquiv.refl (P → Spin n)).prodCongr
        (MeasurableEquiv.piCongrLeft (fun _ : P => Spin n) equivNeg1))
  let μ_P : Measure (P → Spin n) := Measure.pi (fun _ : P => uniformSpin n)
  have hmap_Ψ : (quotRef (TorusSite d (2 * L)) n).map Ψ = μ_P.prod μ_P := by
    have hmp₁ := measurePreserving_piEquivPiSubtypeProd
      (fun _ : TorusSite d (2 * L) => uniformSpin n) isHalf
    have hmp₂ := (MeasurePreserving.id μ_P).prod
      (measurePreserving_piCongrLeft (α := fun _ : P => Spin n)
        (fun _ : P => uniformSpin n) equivNeg1)
    exact (hmp₂.comp hmp₁).map_eq
  have hΨ_1 : ∀ (σ : TorusSite d (2 * L) → Spin n) (p : P), (Ψ σ).1 p = σ p.1 := fun _ _ => rfl
  have hΨ_2 : ∀ (σ : TorusSite d (2 * L) → Spin n) (p : P), (Ψ σ).2 p = σ (θ₁ p.1) := by
    intro σ p
    change (Equiv.piCongrLeft (fun _ : P => Spin n) equivNeg1)
      (fun w : {w : TorusSite d (2 * L) // ¬ isHalf w} => σ w.1) p = σ (θ₁ p.1)
    rw [Equiv.piCongrLeft_apply_eq_cast, cast_eq]
    rfl
  have hsymm1 : ∀ (σ₁ σ₂ : P → Spin n) (v : TorusSite d (2 * L)) (hv : isHalf v),
      Ψ.symm (σ₁, σ₂) v = σ₁ ⟨v, hv⟩ := by
    intro σ₁ σ₂ v hv
    have h := hΨ_1 (Ψ.symm (σ₁, σ₂)) ⟨v, hv⟩
    rw [Ψ.apply_symm_apply] at h
    exact h.symm
  have hsymm2 : ∀ (σ₁ σ₂ : P → Spin n) (v : TorusSite d (2 * L)) (hv : ¬ isHalf v),
      Ψ.symm (σ₁, σ₂) v = σ₂ ⟨θ₁ v, (hisHalf_theta_iff v).mpr hv⟩ := by
    intro σ₁ σ₂ v hv
    have h := hΨ_2 (Ψ.symm (σ₁, σ₂)) ⟨θ₁ v, (hisHalf_theta_iff v).mpr hv⟩
    rw [Ψ.apply_symm_apply, hθ₁_inv v] at h
    exact h.symm
  have hcont_symm : Continuous Ψ.symm := by
    refine continuous_pi fun v => ?_
    by_cases hv : isHalf v
    · have : (fun x : (P → Spin n) × (P → Spin n) => Ψ.symm x v) = fun x => x.1 ⟨v, hv⟩ := by
        funext ⟨σ₁, σ₂⟩; exact hsymm1 σ₁ σ₂ v hv
      rw [this]; exact (continuous_apply (⟨v, hv⟩ : P)).comp continuous_fst
    · have : (fun x : (P → Spin n) × (P → Spin n) => Ψ.symm x v) =
          fun x => x.2 ⟨θ₁ v, (hisHalf_theta_iff v).mpr hv⟩ := by
        funext ⟨σ₁, σ₂⟩; exact hsymm2 σ₁ σ₂ v hv
      rw [this]
      exact (continuous_apply (⟨θ₁ v, (hisHalf_theta_iff v).mpr hv⟩ : P)).comp continuous_snd
  have hsymm_theta1 : ∀ (σ₁ σ₂ : P → Spin n),
      (fun v => Ψ.symm (σ₁, σ₂) (θ₁ v)) = Ψ.symm (σ₂, σ₁) := by
    intro σ₁ σ₂
    funext v
    by_cases hv : isHalf v
    · have hnot : ¬ isHalf (θ₁ v) := fun h => ((hisHalf_theta_iff v).mp h) hv
      rw [hsymm2 σ₁ σ₂ (θ₁ v) hnot, hsymm1 σ₂ σ₁ v hv]
      congr 1; exact Subtype.ext (hθ₁_inv v)
    · have hpos' : isHalf (θ₁ v) := (hisHalf_theta_iff v).mpr hv
      rw [hsymm1 σ₁ σ₂ (θ₁ v) hpos', hsymm2 σ₂ σ₁ v hv]
  -- Partition `E = quotEdges (axialProj d L)` into `E_pos`, `E_neg`, and `E_cross`
  let E := quotEdges (axialProj d L)
  let E_pos : Finset (Sym2 (TorusSite d (2 * L))) := E.filter (fun e => ∀ v ∈ e, isHalf v)
  let E_neg : Finset (Sym2 (TorusSite d (2 * L))) :=
    E.filter (fun e => (¬ ∀ v ∈ e, isHalf v) ∧ ∀ v ∈ e, ¬ isHalf v)
  let E_cross : Finset (Sym2 (TorusSite d (2 * L))) :=
    E.filter (fun e => (¬ ∀ v ∈ e, isHalf v) ∧ ¬ ∀ v ∈ e, ¬ isHalf v)
  have hmap_theta1_inj : Function.Injective (Sym2.map θ₁) := by
    intro e₁ e₂ heq
    have := congrArg (Sym2.map θ₁) heq
    have hinv_e : ∀ e : Sym2 (TorusSite d (2 * L)), Sym2.map θ₁ (Sym2.map θ₁ e) = e := by
      intro e; induction e using Sym2.ind with | _ x z => change s(θ₁ (θ₁ x), θ₁ (θ₁ z)) = _; rw [hθ₁_inv, hθ₁_inv]
    rwa [hinv_e, hinv_e] at this
  have hE_neg_eq : E_pos.image (Sym2.map θ₁) = E_neg := by
    ext e
    simp only [Finset.mem_image, E_pos, E_neg, Finset.mem_filter]
    constructor
    · rintro ⟨e', ⟨he', hpos'⟩, rfl⟩
      refine ⟨hθ₁_edges e' he', ?_, ?_⟩
      · induction e' using Sym2.ind with
        | _ x z =>
          intro hall
          have hx : isHalf (θ₁ x) := hall (θ₁ x) (Sym2.mem_mk_left _ _)
          exact ((hisHalf_theta_iff x).mp hx) (hpos' x (Sym2.mem_mk_left _ _))
      · intro v hv
        rcases Sym2.mem_map.mp hv with ⟨w, hw, rfl⟩
        exact fun h => ((hisHalf_theta_iff w).mp h) (hpos' w hw)
    · rintro ⟨he, _, hall_neg⟩
      refine ⟨Sym2.map θ₁ e, ⟨hθ₁_edges e he, ?_⟩, ?_⟩
      · intro v hv
        rcases Sym2.mem_map.mp hv with ⟨w, hw, rfl⟩
        exact (hisHalf_theta_iff w).mpr (hall_neg w hw)
      · induction e using Sym2.ind with
        | _ x z => change s(θ₁ (θ₁ x), θ₁ (θ₁ z)) = _; rw [hθ₁_inv, hθ₁_inv]
  -- Characterize `E_cross` as `B_pos.image (fun p => s(p.1, θ₁ p.1))`
  let isBdry : P → Prop := fun p => (p.1 (fin0 d hd)).val = 0 ∨ (p.1 (fin0 d hd)).val = L - 1
  let B_pos : Finset P := (Finset.univ : Finset P).filter isBdry
  have hcross_adj : ∀ (v w : TorusSite d (2 * L)),
      isHalf v → ¬ isHalf w → s(v, w) ∈ E →
        w = θ₁ v ∧ ((v (fin0 d hd)).val = 0 ∨ (v (fin0 d hd)).val = L - 1) := by
    intro v w hv hw he
    have hv_lt : (v (fin0 d hd)).val < L := hv
    have hw_ge : L ≤ (w (fin0 d hd)).val := Nat.le_of_not_lt hw
    have hw_lt : (w (fin0 d hd)).val < 2 * L := ZMod.val_lt (w (fin0 d hd))
    -- Any edge `s(v, w) ∈ E` means `w = v + e_j` or `w = v - e_j` for some `j : Fin d`
    have hstep_vw : ∃ j : Fin d,
        w = v + axialProj d L (unitStep j) ∨ w = v - axialProj d L (unitStep j) := by
      simp only [E, quotEdges, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
        quotNeighbors, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with ⟨p, q, ⟨j, hq | hq⟩, heq⟩ <;> rw [Sym2.eq_iff] at heq <;>
        rcases heq with ⟨hp, hq'⟩ | ⟨hp, hq'⟩ <;> subst p <;> subst q
      · exact ⟨j, Or.inl hq⟩
      · exact ⟨j, Or.inr (eq_sub_of_add_eq hq.symm)⟩
      · exact ⟨j, Or.inr hq⟩
      · exact ⟨j, Or.inl (eq_add_of_sub_eq hq.symm)⟩
    rcases hstep_vw with ⟨j, hw_eq | hw_eq⟩
    · have hj_eq : j = fin0 d hd := by
        by_contra hjne
        have hsame : w (fin0 d hd) = v (fin0 d hd) := by
          rw [hw_eq]; dsimp [axialProj, unitStep]; simp [Ne.symm hjne]
        rw [hsame] at hw_ge; omega
      subst hj_eq
      have hwi0 : w (fin0 d hd) = v (fin0 d hd) + 1 := by
        rw [hw_eq]; dsimp [axialProj, unitStep]; simp
      have hv1_val : (v (fin0 d hd) + 1).val = (v (fin0 d hd)).val + 1 := by
        have : v (fin0 d hd) + 1 = (((v (fin0 d hd)).val + 1 : ℕ) : ZMod (2 * L)) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val (v (fin0 d hd))]
          push_cast; rfl
        rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      rw [hwi0, hv1_val] at hw_ge
      have hv_Lm1 : (v (fin0 d hd)).val = L - 1 := by omega
      refine ⟨?_, Or.inr hv_Lm1⟩
      ext r
      by_cases hr : r = fin0 d hd
      · subst hr
        apply ZMod.val_injective
        rw [hwi0, hv1_val]
        dsimp [θ₁]
        rw [zmod_neg_sub_one_val (by omega : 1 ≤ L) (v (fin0 d hd)), hv_Lm1]
        omega
      · rw [hw_eq]; dsimp [θ₁, axialProj, unitStep]; simp [hr]
    · have hj_eq : j = fin0 d hd := by
        by_contra hjne
        have hsame : w (fin0 d hd) = v (fin0 d hd) := by
          rw [hw_eq]; dsimp [axialProj, unitStep]; simp [Ne.symm hjne]
        rw [hsame] at hw_ge; omega
      subst hj_eq
      have hvi0 : v (fin0 d hd) = w (fin0 d hd) + 1 := by
        have : w (fin0 d hd) = v (fin0 d hd) - 1 := by
          rw [hw_eq]; dsimp [axialProj, unitStep]; simp
        exact eq_add_of_sub_eq this.symm
      have hw_2Lm1 : (w (fin0 d hd)).val = 2 * L - 1 := by
        by_contra hne
        have hw1_lt : (w (fin0 d hd)).val + 1 < 2 * L := by omega
        have hw1_val : (w (fin0 d hd) + 1).val = (w (fin0 d hd)).val + 1 := by
          have : w (fin0 d hd) + 1 = (((w (fin0 d hd)).val + 1 : ℕ) : ZMod (2 * L)) := by
            conv_lhs => rw [← ZMod.natCast_zmod_val (w (fin0 d hd))]
            push_cast; rfl
          rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt hw1_lt]
        rw [hvi0, hw1_val] at hv_lt
        omega
      have hv_0 : (v (fin0 d hd)).val = 0 := by
        have hw1_zero : w (fin0 d hd) + 1 = 0 := by
          conv_lhs => rw [← ZMod.natCast_zmod_val (w (fin0 d hd))]
          have : (((w (fin0 d hd)).val : ℕ) : ZMod (2 * L)) + 1 =
              (((w (fin0 d hd)).val + 1 : ℕ) : ZMod (2 * L)) := by push_cast; rfl
          rw [this, show (w (fin0 d hd)).val + 1 = 2 * L by omega, ZMod.natCast_self]
        rw [hvi0, hw1_zero, ZMod.val_zero]
      refine ⟨?_, Or.inl hv_0⟩
      ext r
      by_cases hr : r = fin0 d hd
      · subst hr
        apply ZMod.val_injective
        dsimp [θ₁]
        rw [zmod_neg_sub_one_val (by omega : 1 ≤ L) (v (fin0 d hd)), hv_0, hw_2Lm1]
        omega
      · rw [hw_eq]; dsimp [θ₁, axialProj, unitStep]; simp [hr]
  have hE_cross_eq : B_pos.image (fun p : P => s(p.1, θ₁ p.1)) = E_cross := by
    ext e
    simp only [Finset.mem_image, B_pos, Finset.mem_filter, Finset.mem_univ, true_and, E_cross]
    constructor
    · rintro ⟨p, hp_bdry, rfl⟩
      have hnot_th : ¬ isHalf (θ₁ p.1) := fun h => ((hisHalf_theta_iff p.1).mp h) p.2
      have hmemE : s(p.1, θ₁ p.1) ∈ E := by
        simp only [E, quotEdges, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
          quotNeighbors, Finset.mem_insert, Finset.mem_singleton]
        rcases hp_bdry with h0 | hLm1
        · refine ⟨p.1, θ₁ p.1, ⟨fin0 d hd, Or.inr ?_⟩, rfl⟩
          ext r
          by_cases hr : r = fin0 d hd
          · subst hr
            have hp0 : p.1 (fin0 d hd) = 0 := by
              rw [← ZMod.natCast_zmod_val (p.1 (fin0 d hd)), h0, Nat.cast_zero]
            dsimp [θ₁, axialProj, unitStep]
            simp [hp0]
          · dsimp [θ₁, axialProj, unitStep]; simp [hr]
        · refine ⟨p.1, θ₁ p.1, ⟨fin0 d hd, Or.inl ?_⟩, rfl⟩
          ext r
          by_cases hr : r = fin0 d hd
          · subst hr
            apply ZMod.val_injective
            dsimp [θ₁]
            rw [zmod_neg_sub_one_val (by omega : 1 ≤ L) (p.1 (fin0 d hd)), hLm1]
            have hadd_val : ((p.1 + axialProj d L (unitStep (fin0 d hd))) (fin0 d hd)).val = L := by
              have : (p.1 + axialProj d L (unitStep (fin0 d hd))) (fin0 d hd) =
                  ((L : ℕ) : ZMod (2 * L)) := by
                change p.1 (fin0 d hd) + axialProj d L (unitStep (fin0 d hd)) (fin0 d hd) = _
                have hs1 : axialProj d L (unitStep (fin0 d hd)) (fin0 d hd) = 1 := by
                  dsimp [axialProj, unitStep]; simp
                rw [hs1, ← ZMod.natCast_zmod_val (p.1 (fin0 d hd)), hLm1]
                have hcast : ((L - 1 : ℕ) : ZMod (2 * L)) + 1 =
                    (((L - 1) + 1 : ℕ) : ZMod (2 * L)) := by push_cast; rfl
                rw [hcast, show (L - 1) + 1 = L by omega]
              rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
            simp only [Pi.add_apply] at hadd_val
            rw [hadd_val]; omega
          · dsimp [θ₁, axialProj, unitStep]; simp [hr]
      refine ⟨hmemE, fun hall => hnot_th (hall (θ₁ p.1) (Sym2.mem_mk_right _ _)),
        fun hall => hall p.1 (Sym2.mem_mk_left _ _) p.2⟩
    · rintro ⟨he, hnot_all_pos, hnot_all_neg⟩
      induction e using Sym2.ind with
      | _ x z =>
        by_cases hx : isHalf x
        · have hz : ¬ isHalf z := by
            intro hz_pos
            exact hnot_all_pos fun u hu => by
              rcases Sym2.mem_iff.mp hu with rfl | rfl <;> assumption
          obtain ⟨rfl, hbdry⟩ := hcross_adj x z hx hz he
          exact ⟨⟨x, hx⟩, hbdry, rfl⟩
        · have hz : isHalf z := by
            by_contra hz_neg
            exact hnot_all_neg fun u hu => by
              rcases Sym2.mem_iff.mp hu with rfl | rfl <;> assumption
          rw [Sym2.eq_swap] at he ⊢
          obtain ⟨rfl, hbdry⟩ := hcross_adj z x hz hx he
          exact ⟨⟨z, hz⟩, hbdry, rfl⟩
  have hcross_inj : Set.InjOn (fun p : P => s(p.1, θ₁ p.1)) (B_pos : Set P) := by
    intro p₁ _ p₂ _ heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Subtype.ext h1
    · exfalso
      have hp1 : isHalf p₁.1 := p₁.2
      rw [h1] at hp1
      exact ((hisHalf_theta_iff p₂.1).mp hp1) p₂.2
  -- Energy decomposition into `E_in σ₁ + E_in σ₂ + X σ₁ σ₂`
  let E_in : (P → Spin n) → ℝ := fun τ =>
    β * ∑ e ∈ E_pos, Sym2.lift ⟨subEdgeDot isHalf τ, subEdgeDot_symm isHalf τ⟩ e
  have hcont_Ein : Continuous E_in :=
    continuous_const.mul (continuous_finsetSum _ fun e _ => continuous_subEdgeDot_lift isHalf e)
  let X : (P → Spin n) → (P → Spin n) → ℝ := fun σ₁ σ₂ =>
    β * ∑ p ∈ B_pos, spinDot (σ₁ p) (σ₂ p)
  have hcont_X : Continuous (fun q : (P → Spin n) × (P → Spin n) => X q.1 q.2) :=
    continuous_const.mul (continuous_finsetSum _ fun p _ =>
      continuous_spinDot.comp
        (((continuous_apply p : Continuous fun τ : P → Spin n => τ p).comp continuous_fst).prodMk
          ((continuous_apply p : Continuous fun τ : P → Spin n => τ p).comp continuous_snd)))
  have henergy_decomp1 : ∀ (σ₁ σ₂ : P → Spin n),
      quotEnergy (axialProj d L) β (Ψ.symm (σ₁, σ₂)) =
        E_in σ₁ + E_in σ₂ + X σ₁ σ₂ := by
    intro σ₁ σ₂
    let σ := Ψ.symm (σ₁, σ₂)
    let w : Sym2 (TorusSite d (2 * L)) → ℝ :=
      Sym2.lift ⟨fun x z => spinDot (σ x) (σ z), fun _ _ => spinDot_symm _ _⟩
    have hsplit1 := (Finset.sum_filter_add_sum_filter_not E (fun e => ∀ v ∈ e, isHalf v) w).symm
    have hsplit2 := (Finset.sum_filter_add_sum_filter_not
      (E.filter (fun e => ¬ ∀ v ∈ e, isHalf v)) (fun e => ∀ v ∈ e, ¬ isHalf v) w).symm
    rw [Finset.filter_filter, Finset.filter_filter] at hsplit2
    have htot : ∑ e ∈ E, w e = (∑ e ∈ E_pos, w e) + (∑ e ∈ E_neg, w e) + (∑ e ∈ E_cross, w e) := by
      change ∑ e ∈ E, w e = (∑ e ∈ E_pos, w e) +
        (∑ e ∈ E.filter (fun e => (¬ ∀ v ∈ e, isHalf v) ∧ ∀ v ∈ e, ¬ isHalf v), w e) +
        (∑ e ∈ E.filter (fun e => (¬ ∀ v ∈ e, isHalf v) ∧ ¬ ∀ v ∈ e, ¬ isHalf v), w e)
      rw [hsplit1, hsplit2, add_assoc]
    have h1 : β * ∑ e ∈ E_pos, w e = E_in σ₁ := by
      dsimp [E_in]
      congr 1
      refine Finset.sum_congr rfl fun e he => ?_
      induction e using Sym2.ind with
      | _ x z =>
        have hx : isHalf x := (Finset.mem_filter.mp he).2 x (Sym2.mem_mk_left _ _)
        have hz : isHalf z := (Finset.mem_filter.mp he).2 z (Sym2.mem_mk_right _ _)
        simp only [w, Sym2.lift_mk, subEdgeDot, hx, hz, ↓reduceDIte]
        exact congrArg₂ spinDot (hsymm1 σ₁ σ₂ x hx) (hsymm1 σ₁ σ₂ z hz)
    have h2 : β * ∑ e ∈ E_neg, w e = E_in σ₂ := by
      dsimp [E_in]
      congr 1
      rw [← hE_neg_eq, Finset.sum_image (fun x _ z _ h => hmap_theta1_inj h)]
      refine Finset.sum_congr rfl fun e he => ?_
      induction e using Sym2.ind with
      | _ x z =>
        have hx : isHalf x := (Finset.mem_filter.mp he).2 x (Sym2.mem_mk_left _ _)
        have hz : isHalf z := (Finset.mem_filter.mp he).2 z (Sym2.mem_mk_right _ _)
        simp only [w, σ, Sym2.map_mk, Sym2.lift_mk, subEdgeDot, hx, hz, ↓reduceDIte]
        have hth := hsymm_theta1 σ₁ σ₂
        rw [congrFun hth x, congrFun hth z]
        exact congrArg₂ spinDot (hsymm1 σ₂ σ₁ x hx) (hsymm1 σ₂ σ₁ z hz)
    have h3 : β * ∑ e ∈ E_cross, w e = X σ₁ σ₂ := by
      dsimp [X]
      congr 1
      rw [← hE_cross_eq, Finset.sum_image hcross_inj]
      refine Finset.sum_congr rfl fun p _ => ?_
      change spinDot (σ p.1) (σ (θ₁ p.1)) = spinDot (σ₁ p) (σ₂ p)
      have hth := congrFun (hsymm_theta1 σ₁ σ₂) p.1
      change σ (θ₁ p.1) = Ψ.symm (σ₂, σ₁) p.1 at hth
      rw [hth]
      exact congrArg₂ spinDot (hsymm1 σ₁ σ₂ p.1 p.2) (hsymm1 σ₂ σ₁ p.1 p.2)
    change β * ∑ e ∈ E, w e = _
    rw [htot, mul_add, mul_add, h1, h2, h3]
  -- Observable on `P → Spin n`
  have hy_half : ∀ r : Fin N, isHalf (axialProj d L (y r)) := by
    intro r
    have h0 : 0 ≤ y r (fin0 d hd) := by
      have := hy r; rwa [latticeDot_axialNormal] at this
    have hlt : (y r (fin0 d hd)).natAbs < L := by
      have : (y r (fin0 d hd)).natAbs ≤ K :=
        Finset.le_sup (f := fun r : Fin N => (y r (fin0 d hd)).natAbs) (Finset.mem_univ r)
      omega
    have hz_eq : y r (fin0 d hd) = ((y r (fin0 d hd)).natAbs : ℤ) :=
      (Int.natAbs_of_nonneg h0).symm
    dsimp [isHalf, axialProj]
    rw [hz_eq, Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    exact hlt
  let g : (P → Spin n) → ℝ :=
    fun τ => ∑ r : Fin N, c r * (τ ⟨axialProj d L (y r), hy_half r⟩ : Vec n) a
  have hg_cont : Continuous g :=
    continuous_finsetSum _ fun r _ => continuous_const.mul
      ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) a).comp
        (continuous_subtype_val.comp
          (continuous_apply (⟨axialProj d L (y r), hy_half r⟩ : P))))
  let obs : (TorusSite d (2 * L) → Spin n) → ℝ := fun σ =>
    Φ (quotToConfig (axialProj d L) σ)
  have hobs_symm : ∀ (σ₁ σ₂ : P → Spin n), obs (Ψ.symm (σ₁, σ₂)) = g σ₂ * g σ₁ := by
    intro σ₁ σ₂
    dsimp [obs, Φ, quotToConfig, g]
    congr 1
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [hθ₁_proj (y r)]
      have hth := congrFun (hsymm_theta1 σ₁ σ₂) (axialProj d L (y r))
      rw [hth, hsymm1 σ₂ σ₁ (axialProj d L (y r)) (hy_half r)]
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [hsymm1 σ₁ σ₂ (axialProj d L (y r)) (hy_half r)]
  -- Evaluate the tilted integral and expand `exp (X σ₁ σ₂)` in tensor powers
  have hcont_obs : Continuous obs := hcont_Φ.comp (continuous_quotToConfig (axialProj d L))
  change 0 ≤ ∫ σ : TorusSite d (2 * L) → Spin n, obs σ ∂(quotSpinLaw (axialProj d L) n β)
  unfold quotSpinLaw
  rw [Measure.tilted, integral_withDensity_eq_integral_toReal_smul]
  · have hZpos : 0 < ∫ σ' : TorusSite d (2 * L) → Spin n,
        Real.exp (quotEnergy (axialProj d L) β σ') ∂(quotRef (TorusSite d (2 * L)) n) :=
      integral_exp_pos ((Real.continuous_exp.comp
        (continuous_quotEnergy (axialProj d L) β)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    have hnn : ∀ σ : TorusSite d (2 * L) → Spin n,
        0 ≤ Real.exp (quotEnergy (axialProj d L) β σ) /
          ∫ σ' : TorusSite d (2 * L) → Spin n,
            Real.exp (quotEnergy (axialProj d L) β σ') ∂(quotRef (TorusSite d (2 * L)) n) :=
      fun _ => div_nonneg (Real.exp_pos _).le hZpos.le
    simp only [fun σ => ENNReal.toReal_ofReal (hnn σ), smul_eq_mul, div_mul_eq_mul_div, integral_div]
    refine div_nonneg ?_ hZpos.le
    have hcont_num : Continuous (fun q : (P → Spin n) × (P → Spin n) =>
        Real.exp (quotEnergy (axialProj d L) β (Ψ.symm q)) * obs (Ψ.symm q)) :=
      (Real.continuous_exp.comp ((continuous_quotEnergy (axialProj d L) β).comp hcont_symm)).mul
        (hcont_obs.comp hcont_symm)
    have hpush : ∫ σ : TorusSite d (2 * L) → Spin n,
          Real.exp (quotEnergy (axialProj d L) β σ) * obs σ
            ∂(quotRef (TorusSite d (2 * L)) n) =
        ∫ q : (P → Spin n) × (P → Spin n),
          Real.exp (quotEnergy (axialProj d L) β (Ψ.symm q)) * obs (Ψ.symm q)
            ∂(μ_P.prod μ_P) := by
      rw [← hmap_Ψ, integral_map Ψ.measurable.aemeasurable hcont_num.aestronglyMeasurable]
      exact integral_congr_ae (Eventually.of_forall fun σ => by simp)
    change 0 ≤ ∫ σ : TorusSite d (2 * L) → Spin n,
      Real.exp (quotEnergy (axialProj d L) β σ) * obs σ ∂(quotRef (TorusSite d (2 * L)) n)
    rw [hpush]
    let W : (P → Spin n) → ℝ := fun τ => Real.exp (E_in τ) * g τ
    have hcont_W : Continuous W := (Real.continuous_exp.comp hcont_Ein).mul hg_cont
    have hnum_rew : ∀ q : (P → Spin n) × (P → Spin n),
        Real.exp (quotEnergy (axialProj d L) β (Ψ.symm q)) * obs (Ψ.symm q) =
          (W q.1 * W q.2) * Real.exp (X q.1 q.2) := by
      rintro ⟨σ₁, σ₂⟩
      rw [henergy_decomp1 σ₁ σ₂, hobs_symm σ₁ σ₂, Real.exp_add, Real.exp_add]
      dsimp [W]
      ring
    simp_rw [hnum_rew]
    -- Represent `X σ₁ σ₂ = β * ∑ α : I, φ α σ₁ * φ α σ₂`
    let I := {p : P // decide (p ∈ B_pos) = true} × Fin n
    let φ : I → (P → Spin n) → ℝ := fun α τ => (τ α.1.1 : Vec n) α.2
    have hcont_φ : ∀ α : I, Continuous (φ α) := fun α =>
      (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) α.2).comp
        (continuous_subtype_val.comp (continuous_apply α.1.1))
    have hX_sum : ∀ σ₁ σ₂ : P → Spin n,
        X σ₁ σ₂ = β * ∑ α : I, φ α σ₁ * φ α σ₂ := by
      intro σ₁ σ₂
      dsimp [X, φ, I]
      congr 1
      rw [Fintype.sum_prod_type]
      have hB : ∑ p ∈ B_pos, spinDot (σ₁ p) (σ₂ p) =
          ∑ p : {p : P // decide (p ∈ B_pos) = true}, spinDot (σ₁ p.1) (σ₂ p.1) := by
        rw [← Finset.sum_attach B_pos]
        let eB : {p : P // p ∈ B_pos} ≃ {p : P // decide (p ∈ B_pos) = true} :=
          { toFun := fun p => ⟨p.1, decide_eq_true p.2⟩
            invFun := fun p => ⟨p.1, of_decide_eq_true p.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact Fintype.sum_equiv eB _ _ fun _ => rfl
      rw [hB]
      refine Fintype.sum_congr _ _ fun p => ?_
      unfold spinDot
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    -- Every degree-`m` term in the Taylor series of `exp (X q.1 q.2)` has nonnegative expectation
    have hterm_nn : ∀ m : ℕ,
        0 ≤ ∫ q : (P → Spin n) × (P → Spin n),
          (W q.1 * W q.2) * ((X q.1 q.2) ^ m / (Nat.factorial m : ℝ)) ∂(μ_P.prod μ_P) := by
      intro m
      let : Fintype (TensorIdx I m) := tensorIdx_fintype I m
      have hexp_m : ∀ q : (P → Spin n) × (P → Spin n),
          (W q.1 * W q.2) * ((X q.1 q.2) ^ m / (Nat.factorial m : ℝ)) =
            (β ^ m / (Nat.factorial m : ℝ)) *
              ∑ γ : TensorIdx I m,
                (W q.1 * tensorMonomial φ m γ q.1) * (W q.2 * tensorMonomial φ m γ q.2) := by
        rintro ⟨σ₁, σ₂⟩
        rw [hX_sum σ₁ σ₂, mul_pow, sum_mul_pow_eq_tensorMonomial φ σ₁ σ₂ m]
        have : (W σ₁ * W σ₂) * (β ^ m *
            (∑ γ : TensorIdx I m, tensorMonomial φ m γ σ₁ * tensorMonomial φ m γ σ₂) /
              (Nat.factorial m : ℝ)) =
          (β ^ m / (Nat.factorial m : ℝ)) *
            ((W σ₁ * W σ₂) *
              ∑ γ : TensorIdx I m, tensorMonomial φ m γ σ₁ * tensorMonomial φ m γ σ₂) := by ring
        rw [this, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun γ _ => by ring
      simp_rw [hexp_m, integral_const_mul]
      refine mul_nonneg (div_nonneg (pow_nonneg hβ.le m) (Nat.cast_nonneg _)) ?_
      have hint_γ : ∀ γ : TensorIdx I m,
          Integrable (fun q : (P → Spin n) × (P → Spin n) =>
            (W q.1 * tensorMonomial φ m γ q.1) * (W q.2 * tensorMonomial φ m γ q.2))
            (μ_P.prod μ_P) := by
        intro γ
        have hcγ := continuous_tensorMonomial φ hcont_φ m γ
        exact (((hcont_W.mul hcγ).comp continuous_fst).mul
          ((hcont_W.mul hcγ).comp continuous_snd)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [integral_finsetSum _ fun γ _ => hint_γ γ]
      refine Finset.sum_nonneg fun γ _ => ?_
      let f : (P → Spin n) → ℝ := fun s => W s * tensorMonomial φ m γ s
      change 0 ≤ ∫ q : (P → Spin n) × (P → Spin n), f q.1 * f q.2 ∂(μ_P.prod μ_P)
      rw [integral_prod_mul f f]
      exact mul_self_nonneg _
    -- Dominated convergence of partial sums `M → ∞`
    let S_fn : ℕ → (P → Spin n) × (P → Spin n) → ℝ := fun M q =>
      (W q.1 * W q.2) * ∑ m ∈ Finset.range M, (X q.1 q.2) ^ m / (Nat.factorial m : ℝ)
    have hcont_WW : Continuous (fun q : (P → Spin n) × (P → Spin n) => W q.1 * W q.2) :=
      (hcont_W.comp continuous_fst).mul (hcont_W.comp continuous_snd)
    obtain ⟨C₁, hC₁0⟩ := isCompact_univ.exists_bound_of_continuousOn hcont_WW.abs.continuousOn
    obtain ⟨C₂, hC₂0⟩ := isCompact_univ.exists_bound_of_continuousOn hcont_X.abs.continuousOn
    have hC₁ : ∀ q : (P → Spin n) × (P → Spin n), |W q.1 * W q.2| ≤ C₁ := by
      intro q
      have := hC₁0 q (Set.mem_univ _)
      simpa [Real.norm_eq_abs] using this
    have hC₂ : ∀ q : (P → Spin n) × (P → Spin n), |X q.1 q.2| ≤ C₂ := by
      intro q
      have := hC₂0 q (Set.mem_univ _)
      simpa [Real.norm_eq_abs] using this
    have hC₁_nn : 0 ≤ C₁ := by
      have hne : Nonempty ((P → Spin n) × (P → Spin n)) := by
        have hsp : Nonempty (Spin n) :=
          ⟨⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ (1 : ℝ), by
            rw [mem_sphere_zero_iff_norm, PiLp.norm_single, Real.norm_eq_abs, abs_one]⟩⟩
        obtain ⟨s₀⟩ := hsp
        exact ⟨(fun _ => s₀, fun _ => s₀)⟩
      obtain ⟨q₀⟩ := hne
      exact (abs_nonneg _).trans (hC₁ q₀)
    have hS_meas : ∀ M : ℕ, AEStronglyMeasurable (S_fn M) (μ_P.prod μ_P) := fun M =>
      (hcont_WW.mul (continuous_finsetSum _ fun m _ =>
        (hcont_X.pow m).div_const _)).aestronglyMeasurable
    have hS_bound : ∀ M : ℕ, ∀ᵐ q ∂(μ_P.prod μ_P), ‖S_fn M q‖ ≤ C₁ * Real.exp C₂ := by
      intro M
      refine Eventually.of_forall fun q => ?_
      rw [Real.norm_eq_abs]
      dsimp [S_fn]
      rw [abs_mul]
      have hsum_bound : |∑ m ∈ Finset.range M, (X q.1 q.2) ^ m / (Nat.factorial m : ℝ)| ≤
          Real.exp C₂ := by
        calc |∑ m ∈ Finset.range M, (X q.1 q.2) ^ m / (Nat.factorial m : ℝ)|
            ≤ ∑ m ∈ Finset.range M, |(X q.1 q.2) ^ m / (Nat.factorial m : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ m ∈ Finset.range M, |X q.1 q.2| ^ m / (Nat.factorial m : ℝ) := by
              refine Finset.sum_congr rfl fun m _ => ?_
              have hfac : |(m.factorial : ℝ)| = (m.factorial : ℝ) :=
                abs_of_nonneg (Nat.cast_nonneg _)
              rw [abs_div, abs_pow, hfac]
          _ ≤ Real.exp |X q.1 q.2| :=
              sum_le_hasSum (Finset.range M)
                (fun m _ => div_nonneg (pow_nonneg (abs_nonneg _) m) (Nat.cast_nonneg _))
                (hasSum_exp_div_fact |X q.1 q.2|)
          _ ≤ Real.exp C₂ := Real.exp_le_exp.mpr (hC₂ q)
      exact mul_le_mul (hC₁ q) hsum_bound (abs_nonneg _) hC₁_nn
    have hS_lim : ∀ᵐ q ∂(μ_P.prod μ_P),
        Tendsto (fun M => S_fn M q) atTop
          (nhds ((W q.1 * W q.2) * Real.exp (X q.1 q.2))) := by
      refine Eventually.of_forall fun q => ?_
      exact tendsto_const_nhds.mul (hasSum_exp_div_fact (X q.1 q.2)).tendsto_sum_nat
    have hint_lim := tendsto_integral_of_dominated_convergence
      (fun _ => C₁ * Real.exp C₂) hS_meas (integrable_const _) hS_bound hS_lim
    have hS_int_nn : ∀ M : ℕ, 0 ≤ ∫ q, S_fn M q ∂(μ_P.prod μ_P) := by
      intro M
      have hrew_M : (fun q => S_fn M q) =
          fun q => ∑ m ∈ Finset.range M,
            (W q.1 * W q.2) * ((X q.1 q.2) ^ m / (Nat.factorial m : ℝ)) := by
        funext q; dsimp [S_fn]; rw [Finset.mul_sum]
      have hint : ∀ m ∈ Finset.range M, Integrable
          (fun q : (P → Spin n) × (P → Spin n) =>
            (W q.1 * W q.2) * ((X q.1 q.2)^m / (m.factorial : ℝ))) (μ_P.prod μ_P) :=
        fun m _ => (hcont_WW.mul ((hcont_X.pow m).div_const (m.factorial : ℝ))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [hrew_M, integral_finsetSum _ hint]
      exact Finset.sum_nonneg fun m _ => hterm_nn m
    exact ge_of_tendsto' hint_lim hS_int_nn
  · exact ((Real.continuous_exp.comp
      (continuous_quotEnergy (axialProj d L) β)).measurable.div_const _).ennreal_ofReal
  · exact Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

end BetweenSites

/-! ### Main Section 12 Reflection Theorem (`twoPoint_reflections`) -/

/-- Reflection positivity (`ReflectionBound`) of the two-point spin correlation function for every
stationary zero-field Gibbs state at `0 < β ≤ β_c`. -/
theorem twoPoint_reflectionBound
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (u : Spin n)
    (β : ℝ) (hβ : 0 < β) (hc : β ≤ betaC d n u)
    (μ : Measure (Config d n)) (hg : IsZeroFieldGibbsState β μ) (hs : IsStationary μ) :
    ReflectionBound (twoPoint μ) :=
  reflectionBound_of_canonical hd (twoPoint μ)
    (twoPoint_apply_signedPerm d n hd hn u β hβ hc μ hg hs)
    (twoPoint_axial0_nonneg d n hd hn u β hβ hc μ hg hs)
    (twoPoint_axial1_nonneg d n hd hn u β hβ hc μ hg hs)
    (twoPoint_diag0_nonneg d n hd hn u β hβ hc μ hg hs)

/-- **Section 12 Reflection Symmetry and Reflection Positivity** (lines 1922–1955 of v1,
including both axial and diagonal reflection planes):
For `d ≥ 3`, `n ∈ {2, 3}`, and `0 < β ≤ β_c`, every stationary zero-field Gibbs state `μ`
satisfies `ReflectionSymmetry (twoPoint μ)` and `ReflectionBound (twoPoint μ)`. -/
theorem twoPoint_reflections
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (u : Spin n)
    (β : ℝ) (hβ : 0 < β) (hc : β ≤ betaC d n u)
    (μ : Measure (Config d n)) (hg : IsZeroFieldGibbsState β μ) (hs : IsStationary μ) :
    ReflectionSymmetry (twoPoint μ) ∧ ReflectionBound (twoPoint μ) :=
  ⟨twoPoint_reflectionSymmetry d n hd hn u β hβ hc μ hg hs,
   twoPoint_reflectionBound d n hd hn u β hβ hc μ hg hs⟩

end XYHeisenberg
