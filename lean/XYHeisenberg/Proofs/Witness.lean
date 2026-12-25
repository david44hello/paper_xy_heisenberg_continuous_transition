-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Defs.Model
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

/-!
# Joint-Consistency Witness for Core Model Definitions

We verify that our real-object definitions in `XYHeisenberg.Defs.Model` are non-degenerate and
jointly consistent by proving that for every `d ≥ 1` and `n ≥ 1`:
1. `uniformSpin n` is an `O(n)`-invariant probability measure on `S^{n-1}`.
2. `infiniteRefMeasure d n` is a probability measure satisfying `IsZeroFieldGibbsState 0`,
   `IsStationary`, `IsOnInvariant`, `IsPeriodicLimit d n 0`, and `VanishingBlockSecondMoment`.
-/

noncomputable section

open MeasureTheory Filter Topology Classical
open scoped ENNReal Pointwise

namespace XYHeisenberg

/-- For `n ≥ 1`, `Vec n` is nontrivial, so `toSphere` has positive finite mass and `uniformSpin n`
is a genuine probability measure. -/
instance uniformSpin_isProbabilityMeasure (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (uniformSpin n) := by
  have : Nontrivial (Vec n) := by
    refine ⟨0, EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ (1 : ℝ), ?_⟩
    intro h
    have h0 := congrArg (fun v : Vec n => v ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩) h
    simp at h0
  have hne : (volume : Measure (Vec n)).toSphere Set.univ ≠ 0 := by
    intro h0
    exact Measure.toSphere_ne_zero (μ := (volume : Measure (Vec n)))
      (Measure.measure_univ_eq_zero.mp h0)
  have htop : (volume : Measure (Vec n)).toSphere Set.univ ≠ ∞ := measure_ne_top _ _
  refine ⟨?_⟩
  rw [uniformSpin, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hne htop]

instance refMeasure_isProbabilityMeasure {d n : ℕ} [NeZero n] (Λ : Finset (Site d)) :
    IsProbabilityMeasure (refMeasure Λ n) := by
  unfold refMeasure
  infer_instance

instance infiniteRefMeasure_isProbabilityMeasure (d n : ℕ) [NeZero n] :
    IsProbabilityMeasure (infiniteRefMeasure d n) := by
  unfold infiniteRefMeasure
  infer_instance

lemma continuous_rotateSpin {n : ℕ} (R : Vec n ≃ₗᵢ[ℝ] Vec n) : Continuous (rotateSpin R) :=
  Continuous.subtype_mk (R.continuous.comp continuous_subtype_val) _

lemma measurable_rotateSpin {n : ℕ} (R : Vec n ≃ₗᵢ[ℝ] Vec n) : Measurable (rotateSpin R) :=
  (continuous_rotateSpin R).measurable

/-- The uniform surface measure on `S^{n-1}` is `O(n)`-invariant. -/
theorem uniformSpin_map_rotateSpin {n : ℕ} [NeZero n] (R : Vec n ≃ₗᵢ[ℝ] Vec n) :
    (uniformSpin n).map (rotateSpin R) = uniformSpin n := by
  have hmeas : Measurable (rotateSpin R) := measurable_rotateSpin R
  have htoSphere :
      (volume : Measure (Vec n)).toSphere.map (rotateSpin R) =
        (volume : Measure (Vec n)).toSphere := by
    ext s hs
    rw [Measure.map_apply hmeas hs,
      Measure.toSphere_apply' (μ := (volume : Measure (Vec n))) (hmeas hs),
      Measure.toSphere_apply' (μ := (volume : Measure (Vec n))) hs]
    congr 1
    have hmp : MeasurePreserving R (volume : Measure (Vec n)) (volume : Measure (Vec n)) :=
      R.measurePreserving
    have hpre :
        Set.Ioo (0 : ℝ) 1 • (Subtype.val '' (rotateSpin R ⁻¹' s)) =
        R ⁻¹' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
      ext x
      simp only [Set.mem_smul, Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨r, hr, R y.1, ⟨rotateSpin R y, hy, rfl⟩, (map_smul R r y.1).symm⟩
      · rintro ⟨r, hr, _, ⟨z, hz, rfl⟩, hRx⟩
        refine ⟨r, hr, (rotateSpin R.symm z).1, ⟨rotateSpin R.symm z, ?_, rfl⟩, ?_⟩
        · have heq : rotateSpin R (rotateSpin R.symm z) = z := by
            ext; simp [rotateSpin]
          rwa [heq]
        · apply R.injective
          change R (r • R.symm z.1) = R x
          rw [map_smul, R.apply_symm_apply, hRx]
    rw [hpre]
    exact hmp.measure_preimage_emb R.toHomeomorph.measurableEmbedding _
  rw [uniformSpin, Measure.map_smul, htoSphere]
  exact hmeas.aemeasurable

/-- `infiniteRefMeasure d n` is `O(n)`-invariant. -/
theorem infiniteRefMeasure_isOnInvariant (d n : ℕ) [NeZero n] :
    IsOnInvariant (infiniteRefMeasure d n) := by
  intro R
  unfold infiniteRefMeasure rotateConfig
  have h := Measure.infinitePi_map_pi (μ := fun _ : Site d => uniformSpin n)
    (f := fun _ : Site d => rotateSpin R) (fun _ => measurable_rotateSpin R)
  simpa [uniformSpin_map_rotateSpin R] using h

/-- `infiniteRefMeasure d n` is stationary under all lattice translations. -/
theorem infiniteRefMeasure_isStationary (d n : ℕ) [NeZero n] :
    IsStationary (infiniteRefMeasure d n) := by
  intro z
  unfold infiniteRefMeasure shiftSite
  let e : Site d ≃ Site d := Equiv.addRight (-z)
  have h := Measure.infinitePi_map_piCongrLeft (μ := fun _ : Site d => uniformSpin n) e
  have heq : (fun ω : Config d n => fun x : Site d => ω (x + z)) =
      (Equiv.piCongrLeft (fun _ : Site d => Spin n) e) := by
    funext ω x
    simp [Equiv.piCongrLeft, e]
  rw [heq]
  exact h

/-- Zero-field Gibbs interior law at `β = 0` is just `refMeasure Λ n`. -/
lemma zeroFieldGibbsInterior_zero {d n : ℕ} [NeZero n] (Λ : Finset (Site d)) (ω : Config d n) :
    zeroFieldGibbsInterior 0 Λ ω = refMeasure Λ n := by
  unfold zeroFieldGibbsInterior edgeEnergy
  simp only [zero_mul]
  exact tilted_zero (refMeasure Λ n)

/-- `infiniteRefMeasure d n` is a zero-field Gibbs state at `β = 0`. -/
theorem infiniteRefMeasure_isZeroFieldGibbsState (d n : ℕ) [NeZero n] :
    IsZeroFieldGibbsState 0 (infiniteRefMeasure d n) := by
  refine ⟨inferInstance, fun Λ A hA => ?_⟩
  unfold zeroFieldGibbsKernel
  simp_rw [zeroFieldGibbsInterior_zero]
  let em : Config d n ≃ᵐ (Λ → Spin n) × ({x : Site d // x ∉ Λ} → Spin n) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Site d => Spin n) (fun x : Site d => x ∈ Λ)
  let μ_out : Measure ({x : Site d // x ∉ Λ} → Spin n) :=
    Measure.infinitePi (fun _ : {x : Site d // x ∉ Λ} => uniformSpin n)
  let ν : Measure (Config d n) := ((refMeasure Λ n).prod μ_out).map em.symm
  have hν_eq : ν = infiniteRefMeasure d n := by
    unfold infiniteRefMeasure
    apply Measure.eq_infinitePi
    intro I t ht
    rw [Measure.map_apply em.symm.measurable (MeasurableSet.pi I.countable_toSet fun i _ => ht i)]
    let s₁ : (x : Λ) → Set (Spin n) := fun x => if x.1 ∈ I then t x.1 else Set.univ
    let s₂ : (x : {y : Site d // y ∉ Λ}) → Set (Spin n) := fun x =>
      if x.1 ∈ I then t x.1 else Set.univ
    have hpre : em.symm ⁻¹' (I : Set (Site d)).pi t =
        (Set.univ.pi s₁) ×ˢ (Set.univ.pi s₂) := by
      ext ⟨σ, τ⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Set.mem_univ,
        true_implies, s₁, s₂]
      constructor
      · intro h
        refine ⟨fun x => ?_, fun x => ?_⟩
        · by_cases hx : x.1 ∈ I
          · simp only [hx, ↓reduceIte]
            have := h x.1 hx
            simpa [em, x.2] using this
          · simp [hx]
        · by_cases hx : x.1 ∈ I
          · simp only [hx, ↓reduceIte]
            have := h x.1 hx
            simpa [em, x.2] using this
          · simp [hx]
      · rintro ⟨h1, h2⟩ x hx
        by_cases hxΛ : x ∈ Λ
        · have := h1 ⟨x, hxΛ⟩
          simp only [hx, ↓reduceIte] at this
          simpa [em, hxΛ] using this
        · have := h2 ⟨x, hxΛ⟩
          simp only [hx, ↓reduceIte] at this
          simpa [em, hxΛ] using this
    rw [hpre, Measure.prod_prod]
    have h1 : refMeasure Λ n (Set.univ.pi s₁) =
        ∏ x ∈ I.filter (fun y => y ∈ Λ), uniformSpin n (t x) := by
      unfold refMeasure
      rw [Measure.pi_pi]
      trans ∏ x ∈ Λ, uniformSpin n (if x ∈ I then t x else Set.univ)
      · exact Finset.prod_coe_sort Λ (fun y => uniformSpin n (if y ∈ I then t y else Set.univ))
      have hsub : I.filter (fun y => y ∈ Λ) ⊆ Λ := fun x hx => (Finset.mem_filter.mp hx).2
      rw [← Finset.prod_subset hsub]
      · refine Finset.prod_congr rfl fun x hx => ?_
        have hxI : x ∈ I := (Finset.mem_filter.mp hx).1
        simp [hxI]
      · intro x hxΛ hxnot
        have hxI : x ∉ I := fun hI => hxnot (Finset.mem_filter.mpr ⟨hI, hxΛ⟩)
        simp [hxI]
    have h2 : μ_out (Set.univ.pi s₂) =
        ∏ x ∈ I.filter (fun y => y ∉ Λ), uniformSpin n (t x) := by
      let K : Finset (Site d) := I.filter (fun y => y ∉ Λ)
      have hK_not : ∀ y ∈ K, y ∉ Λ := fun y hy => (Finset.mem_filter.mp hy).2
      let J : Finset {y : Site d // y ∉ Λ} :=
        K.attach.image (fun x => ⟨x.1, hK_not x.1 x.2⟩)
      have hset : Set.univ.pi s₂ = (J : Set {y : Site d // y ∉ Λ}).pi s₂ := by
        ext τ
        simp only [Set.mem_pi, Set.mem_univ, true_implies, Finset.mem_coe, J, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · intro h x _; exact h x
        · intro h x
          by_cases hxI : x.1 ∈ I
          · exact h x ⟨x.1, Finset.mem_filter.mpr ⟨hxI, x.2⟩, rfl⟩
          · simp [s₂, hxI]
      rw [hset, Measure.infinitePi_pi]
      · refine Finset.prod_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
        · intro x hx
          rcases Finset.mem_image.mp hx with ⟨⟨y, hy⟩, _, rfl⟩
          exact hy
        · intro x₁ _ x₂ _ heq; exact Subtype.ext heq
        · intro y hy
          exact ⟨⟨y, hK_not y hy⟩,
            Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
        · intro x hx
          rcases Finset.mem_image.mp hx with ⟨⟨y, hy⟩, _, rfl⟩
          have hyI : y ∈ I := (Finset.mem_filter.mp hy).1
          simp [s₂, hyI]
      · intro x _
        by_cases hxI : x.1 ∈ I
        · simp only [s₂, hxI, ↓reduceIte]; exact ht x.1
        · simp only [s₂, hxI, ↓reduceIte]; exact MeasurableSet.univ
    rw [h1, h2, Finset.prod_filter_mul_prod_filter_not I (fun y => y ∈ Λ)]
  have hglue : ∀ (σ : Λ → Spin n) (ω : Config d n),
      glue Λ σ ω = em.symm (σ, fun x => ω x.1) := by
    intro σ ω
    ext x
    unfold glue em
    simp only [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
  have hmeas_glue : ∀ ω : Config d n, Measurable (fun σ : Λ → Spin n => glue Λ σ ω) := by
    intro ω
    have : (fun σ : Λ → Spin n => glue Λ σ ω) = fun σ => em.symm (σ, fun x => ω x.1) :=
      funext (fun σ => hglue σ ω)
    rw [this]
    exact em.symm.measurable.comp (measurable_id.prodMk measurable_const)
  have hprod : (infiniteRefMeasure d n).map em = (refMeasure Λ n).prod μ_out := by
    rw [← hν_eq, Measure.map_map em.measurable em.symm.measurable]
    simp
  have hlhs : infiniteRefMeasure d n A = ((refMeasure Λ n).prod μ_out) (em.symm ⁻¹' A) := by
    rw [← hν_eq, Measure.map_apply em.symm.measurable hA]
  rw [hlhs, Measure.prod_apply_symm (em.symm.measurable hA)]
  have hmap_snd :
      (infiniteRefMeasure d n).map (fun ω : Config d n => fun x : {x : Site d // x ∉ Λ} => ω x.1) =
        μ_out := by
    have hproj : (fun ω : Config d n => fun x : {x : Site d // x ∉ Λ} => ω x.1) =
        Prod.snd ∘ em := rfl
    rw [hproj, ← Measure.map_map measurable_snd em.measurable, hprod, Measure.map_snd_prod]
    simp
  have hmeas_fn :
      Measurable (fun τ : {x : Site d // x ∉ Λ} → Spin n =>
        refMeasure Λ n ((fun σ : Λ → Spin n => (σ, τ)) ⁻¹' (em.symm ⁻¹' A))) := by
    have heq : (fun τ : {x : Site d // x ∉ Λ} → Spin n =>
        refMeasure Λ n ((fun σ : Λ → Spin n => (σ, τ)) ⁻¹' (em.symm ⁻¹' A))) =
      fun τ => ∫⁻ σ, (em.symm ⁻¹' A).indicator 1 (σ, τ) ∂(refMeasure Λ n) := by
      funext τ
      have hms : MeasurableSet ((fun σ : Λ → Spin n => (σ, τ)) ⁻¹' (em.symm ⁻¹' A)) :=
        (measurable_id.prodMk measurable_const) (em.symm.measurable hA)
      rw [← lintegral_indicator_one hms]
      refine lintegral_congr fun σ => ?_
      by_cases hmem : (σ, τ) ∈ em.symm ⁻¹' A <;> simp [Set.indicator, hmem]
    rw [heq]
    exact (Measurable.indicator measurable_const (em.symm.measurable hA)).lintegral_prod_left'
  rw [← hmap_snd]
  change ∫⁻ y, (refMeasure Λ n) ((fun x => (x, y)) ⁻¹' (em.symm ⁻¹' A))
      ∂((infiniteRefMeasure d n).map (Prod.snd ∘ em)) = _
  rw [lintegral_map hmeas_fn (measurable_snd.comp em.measurable)]
  refine lintegral_congr (fun ω => ?_)
  rw [Measure.map_apply (hmeas_glue ω) hA]
  exact congrArg (refMeasure Λ n) (Set.ext fun σ => by
    simp only [Set.mem_preimage, Function.comp_apply, hglue σ ω]
    rfl)

/-- `infiniteRefMeasure d n` is a periodic limit at `β = 0`. -/
theorem infiniteRefMeasure_isPeriodicLimit_zero (d n : ℕ) [NeZero n] :
    IsPeriodicLimit d n 0 (infiniteRefMeasure d n) := by
  have hneL : ∀ k : ℕ, NeZero (2 * (k + 2)) := fun k => ⟨by omega⟩
  refine ⟨fun k => 2 * (k + 2), fun _ => 0, hneL,
    fun k => by dsimp; omega, fun _ => le_rfl, ?_, tendsto_const_nhds, ?_⟩
  · exact Filter.tendsto_atTop_atTop.mpr (fun b => ⟨b, fun k hk => by omega⟩)
  · intro Λ f hf
    have hev : ∀ᶠ (k : ℕ) in atTop,
        ∫ ω, f (fun x : Λ => ω x) ∂(@periodicMeasure d n (2 * (k + 2)) (hneL k) 0) =
          ∫ ω, f (fun x : Λ => ω x) ∂(infiniteRefMeasure d n) := by
      let M : ℕ := Λ.sup (fun x => linfNorm x)
      filter_upwards [Filter.eventually_ge_atTop (M + 1)] with k hk
      set L : ℕ := 2 * (k + 2)
      have hL_ne : NeZero L := hneL k
      have htorus0 : @torusSpinLaw d n L hL_ne 0 =
          Measure.pi (fun _ : TorusSite d L => uniformSpin n) := by
        unfold torusSpinLaw torusEnergy
        simp only [zero_mul]
        exact tilted_zero _
      let red : Λ → TorusSite d L := fun x i => (x.1 i : ZMod L)
      have hred_inj : Function.Injective red := by
        intro x y hxy
        apply Subtype.ext
        ext i
        have hi := congrFun hxy i
        change ((x.1 i : ℤ) : ZMod L) = ((y.1 i : ℤ) : ZMod L) at hi
        have hx_le : (x.1 i).natAbs ≤ M :=
          (Finset.le_sup (f := fun j : Fin d => (x.1 j).natAbs) (Finset.mem_univ i)).trans
            (Finset.le_sup (f := fun z => linfNorm z) x.2)
        have hy_le : (y.1 i).natAbs ≤ M :=
          (Finset.le_sup (f := fun j : Fin d => (y.1 j).natAbs) (Finset.mem_univ i)).trans
            (Finset.le_sup (f := fun z => linfNorm z) y.2)
        have hdvd : (L : ℤ) ∣ (x.1 i - y.1 i) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          exact sub_eq_zero.mpr hi
        have habs : (x.1 i - y.1 i).natAbs < L := by
          have htri : (x.1 i - y.1 i).natAbs ≤ (x.1 i).natAbs + (y.1 i).natAbs := by omega
          omega
        rcases hdvd with ⟨q, hq⟩
        have hq0 : q = 0 := by
          by_contra hqne
          have h1 : 1 ≤ q.natAbs := Int.natAbs_pos.mpr hqne
          have h2 : L ≤ (x.1 i - y.1 i).natAbs := by
            rw [hq, Int.natAbs_mul, Int.natAbs_natCast]
            exact Nat.le_mul_of_pos_right L h1
          omega
        have hsub0 : x.1 i - y.1 i = 0 := by rw [hq, hq0, mul_zero]
        omega
      have hmarg_inf : (infiniteRefMeasure d n).map Λ.restrict = refMeasure Λ n := by
        unfold infiniteRefMeasure refMeasure
        exact Measure.infinitePi_map_restrict (fun _ : Site d => uniformSpin n)
      have hmeas_rest : Measurable (Λ.restrict : Config d n → (Λ → Spin n)) :=
        measurable_pi_iff.mpr fun x => measurable_pi_apply x.1
      have hmeas_torus : Measurable (torusToConfig (d := d) (n := n) (L := L)) :=
        measurable_pi_iff.mpr fun x => measurable_pi_apply (fun i => (x i : ZMod L))
      have hmarg_per : (@periodicMeasure d n L hL_ne 0).map Λ.restrict = refMeasure Λ n := by
        unfold periodicMeasure
        rw [htorus0, Measure.map_map hmeas_rest hmeas_torus]
        have hcomp : (Λ.restrict ∘ torusToConfig (d := d) (n := n) (L := L)) =
            fun σ : TorusSite d L → Spin n => fun x : Λ => σ (red x) := rfl
        rw [hcomp]
        have hpi_eq : Measure.pi (fun _ : TorusSite d L => uniformSpin n) =
            Measure.infinitePi (fun _ : TorusSite d L => uniformSpin n) :=
          (Measure.infinitePi_eq_pi (fun _ : TorusSite d L => uniformSpin n)).symm
        rw [hpi_eq]
        let S : Finset (TorusSite d L) := Finset.univ.image red
        let eS : Λ ≃ S := Equiv.ofBijective
          (fun x => ⟨red x, Finset.mem_image_of_mem red (Finset.mem_univ x)⟩)
          ⟨fun x y h => hred_inj (congrArg Subtype.val h),
           fun ⟨y, hy⟩ => by
             rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
             exact ⟨x, rfl⟩⟩
        let reindex : (S → Spin n) → (Λ → Spin n) := fun f x => f (eS x)
        have hfac : (fun σ : TorusSite d L → Spin n => fun x : Λ => σ (red x)) =
            reindex ∘ S.restrict := rfl
        have hmeas_eS : Measurable reindex :=
          measurable_pi_iff.mpr fun x => measurable_pi_apply (eS x)
        have hmeas_S : Measurable (S.restrict : (TorusSite d L → Spin n) → (S → Spin n)) :=
          measurable_pi_iff.mpr fun y => measurable_pi_apply y.1
        rw [hfac, ← Measure.map_map hmeas_eS hmeas_S,
          Measure.infinitePi_map_restrict (fun _ : TorusSite d L => uniformSpin n)]
        symm
        unfold refMeasure
        refine Measure.pi_eq fun t ht => ?_
        rw [Measure.map_apply hmeas_eS (MeasurableSet.univ_pi ht)]
        have hpre_eS :
            reindex ⁻¹' Set.univ.pi t =
              Set.univ.pi (fun y : S => t (eS.symm y)) := by
          ext f
          simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, reindex]
          constructor
          · intro h y
            have := h (eS.symm y)
            simpa using this
          · intro h x
            simpa using h (eS x)
        rw [hpre_eS, Measure.pi_pi]
        exact (Equiv.prod_comp eS (fun y : S => uniformSpin n (t (eS.symm y)))).symm.trans
          (Fintype.prod_congr _ _ fun x => by simp)
      change ∫ ω, f (Λ.restrict ω) ∂(@periodicMeasure d n L hL_ne 0) =
        ∫ ω, f (Λ.restrict ω) ∂(infiniteRefMeasure d n)
      rw [← integral_map hmeas_rest.aemeasurable hf.aestronglyMeasurable, hmarg_per,
          ← integral_map hmeas_rest.aemeasurable hf.aestronglyMeasurable, hmarg_inf]
    exact tendsto_const_nhds.congr' (hev.mono fun k hk => hk.symm)

/-- Under `uniformSpin n`, the mean spin vector is `0` (by antipodal reflection `-id ∈ O(n)`). -/
lemma integral_uniformSpin_val (n : ℕ) [NeZero n] :
    ∫ s : Spin n, (s : Vec n) ∂(uniformSpin n) = 0 := by
  let R : Vec n ≃ₗᵢ[ℝ] Vec n :=
    { toLinearEquiv := LinearEquiv.neg ℝ
      norm_map' := norm_neg }
  have hinv := uniformSpin_map_rotateSpin R
  have hrot : ∀ s : Spin n, ((rotateSpin R s : Spin n) : Vec n) = -(s : Vec n) := fun s => rfl
  have h1 : ∫ s : Spin n, (s : Vec n) ∂(uniformSpin n) =
      ∫ s : Spin n, -(s : Vec n) ∂(uniformSpin n) := by
    conv_lhs => rw [← hinv]
    rw [integral_map (measurable_rotateSpin R).aemeasurable
      continuous_subtype_val.aestronglyMeasurable]
    exact integral_congr_ae (Filter.Eventually.of_forall hrot)
  rw [integral_neg] at h1
  have h2 : (2 : ℝ) • ∫ s : Spin n, (s : Vec n) ∂(uniformSpin n) = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr h1
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- For distinct sites `x ≠ y`, `∫ ω, spinDot (ω x) (ω y) ∂(infiniteRefMeasure d n) = 0`. -/
lemma integral_spinDot_infiniteRefMeasure_ne {d n : ℕ} [NeZero n] {x y : Site d} (hxy : x ≠ y) :
    ∫ ω : Config d n, spinDot (ω x) (ω y) ∂(infiniteRefMeasure d n) = 0 := by
  let Λ : Finset (Site d) := {x, y}
  let f : (Λ → Spin n) → ℝ := fun σ =>
    spinDot (σ ⟨x, Finset.mem_insert_self x {y}⟩)
      (σ ⟨y, Finset.mem_insert_of_mem (Finset.mem_singleton_self y)⟩)
  have hf_cont : Continuous f :=
    Continuous.inner (continuous_subtype_val.comp (continuous_apply _))
      (continuous_subtype_val.comp (continuous_apply _))
  have hmeas_rest : Measurable (Λ.restrict : Config d n → (Λ → Spin n)) :=
    measurable_pi_iff.mpr fun z => measurable_pi_apply z.1
  have hmarg : (infiniteRefMeasure d n).map Λ.restrict = refMeasure Λ n := by
    unfold infiniteRefMeasure refMeasure
    exact Measure.infinitePi_map_restrict (fun _ : Site d => uniformSpin n)
  have h1 : ∫ ω : Config d n, spinDot (ω x) (ω y) ∂(infiniteRefMeasure d n) =
      ∫ σ : Λ → Spin n, f σ ∂(refMeasure Λ n) := by
    rw [← hmarg, integral_map hmeas_rest.aemeasurable hf_cont.aestronglyMeasurable]
    rfl
  rw [h1]
  let e : (Λ → Spin n) ≃ᵐ Spin n × Spin n :=
    { toFun := fun σ => (σ ⟨x, Finset.mem_insert_self x {y}⟩,
        σ ⟨y, Finset.mem_insert_of_mem (Finset.mem_singleton_self y)⟩)
      invFun := fun p z => if z.1 = x then p.1 else p.2
      left_inv := fun σ => by
        funext ⟨z, hz⟩
        simp only [Λ, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · simp
        · simp [hxy.symm]
      right_inv := fun ⟨s, t⟩ => by simp [hxy.symm]
      measurable_toFun := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
      measurable_invFun := measurable_pi_iff.mpr fun z => by
        by_cases hz : z.1 = x
        · simpa [hz] using measurable_fst
        · simpa [hz] using measurable_snd }
  have hmap_prod : (refMeasure Λ n).map e = (uniformSpin n).prod (uniformSpin n) := by
    symm
    refine Measure.prod_eq fun A B hA hB => ?_
    rw [Measure.map_apply e.measurable (hA.prod hB)]
    have hpre : e ⁻¹' (A ×ˢ B) = Set.univ.pi (fun z : Λ => if z.1 = x then A else B) := by
      ext σ
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies, e]
      constructor
      · rintro ⟨h1, h2⟩ ⟨z, hz⟩
        simp only [Λ, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · simpa using h1
        · simpa [hxy.symm] using h2
      · intro h
        exact ⟨by simpa using h ⟨x, Finset.mem_insert_self x {y}⟩,
          by simpa [hxy.symm] using h ⟨y, Finset.mem_insert_of_mem (Finset.mem_singleton_self y)⟩⟩
    rw [hpre]
    unfold refMeasure
    rw [Measure.pi_pi]
    rw [Fintype.prod_eq_mul ⟨x, Finset.mem_insert_self x {y}⟩
      ⟨y, Finset.mem_insert_of_mem (Finset.mem_singleton_self y)⟩]
    · simp [hxy.symm]
    · intro h; exact hxy (congrArg Subtype.val h)
    · rintro ⟨z, hz⟩ ⟨h1, h2⟩
      simp only [Λ, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact absurd rfl h1
      · exact absurd rfl h2
  have h2 : ∫ σ : Λ → Spin n, f σ ∂(refMeasure Λ n) =
      ∫ p : Spin n × Spin n, spinDot p.1 p.2 ∂((uniformSpin n).prod (uniformSpin n)) := by
    rw [← hmap_prod, integral_map e.measurable.aemeasurable]
    · rfl
    · exact (Continuous.inner (continuous_subtype_val.comp continuous_fst)
        (continuous_subtype_val.comp continuous_snd)).aestronglyMeasurable
  rw [h2, integral_prod]
  · have hint_val : Integrable (fun s : Spin n => (s : Vec n)) (uniformSpin n) :=
      continuous_subtype_val.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp_rw [spinDot, integral_inner hint_val]
    simp [integral_uniformSpin_val]
  · exact (Continuous.inner (continuous_subtype_val.comp continuous_fst)
      (continuous_subtype_val.comp continuous_snd)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- `infiniteRefMeasure d n` has vanishing block-average second moment for every `d ≥ 1`. -/
theorem infiniteRefMeasure_vanishingBlockSecondMoment (d n : ℕ) [NeZero n] (hd : 1 ≤ d) :
    VanishingBlockSecondMoment (infiniteRefMeasure d n) := by
  unfold VanishingBlockSecondMoment
  have heq : ∀ L : ℕ,
      ∫ ω, ‖((box (d := d) L).card : ℝ)⁻¹ • ∑ x ∈ box (d := d) L, (ω x : Vec n)‖ ^ 2
        ∂(infiniteRefMeasure d n) = ((box (d := d) L).card : ℝ)⁻¹ := by
    intro L
    set B := box (d := d) L
    have hB_pos : 0 < B.card := by
      refine Finset.card_pos.mpr ⟨0, ?_⟩
      simp [B, box, Fintype.mem_piFinset]
    have hnorm : ∀ ω : Config d n,
        ‖(B.card : ℝ)⁻¹ • ∑ x ∈ B, (ω x : Vec n)‖ ^ 2 =
          ((B.card : ℝ)⁻¹) ^ 2 * ∑ x ∈ B, ∑ y ∈ B, spinDot (ω x) (ω y) := by
      intro ω
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow]
      congr 1
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [inner_sum]
      rfl
    simp_rw [hnorm]
    rw [integral_const_mul]
    have hint_xy : ∀ x ∈ B, ∀ y ∈ B,
        Integrable (fun ω : Config d n => spinDot (ω x) (ω y)) (infiniteRefMeasure d n) := by
      intro x _ y _
      exact (Continuous.inner (continuous_subtype_val.comp (continuous_apply x))
        (continuous_subtype_val.comp (continuous_apply y))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_finsetSum _ (fun x hx => integrable_finsetSum _ (fun y hy => hint_xy x hx y hy))]
    have hsum :
        ∑ x ∈ B, ∫ ω, ∑ y ∈ B, spinDot (ω x) (ω y) ∂(infiniteRefMeasure d n) = (B.card : ℝ) := by
      calc ∑ x ∈ B, ∫ ω, ∑ y ∈ B, spinDot (ω x) (ω y) ∂(infiniteRefMeasure d n)
          = ∑ x ∈ B, ∑ y ∈ B, ∫ ω, spinDot (ω x) (ω y) ∂(infiniteRefMeasure d n) := by
            refine Finset.sum_congr rfl fun x hx => integral_finsetSum _ (fun y hy => hint_xy x hx y hy)
        _ = ∑ x ∈ B, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            rw [Finset.sum_eq_single x]
            · have h1 : ∀ ω : Config d n, spinDot (ω x) (ω x) = 1 := fun ω => by
                unfold spinDot
                rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp (ω x).2, one_pow]
              simp [h1]
            · intro y _ hyx; exact integral_spinDot_infiniteRefMeasure_ne hyx.symm
            · intro h; exact absurd hx h
        _ = (B.card : ℝ) := by simp
    rw [hsum]
    have hne : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hB_pos)
    field_simp [hne]
  simp_rw [heq]
  have hcard_ge : ∀ L : ℕ, (L + 1 : ℝ) ≤ ((box (d := d) L).card : ℝ) := by
    intro L
    have hcard : (box (d := d) L).card = (2 * L + 1) ^ d := by
      unfold box
      rw [Fintype.card_piFinset]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
      congr 1
      omega
    rw [hcard]
    have h1 : L + 1 ≤ (2 * L + 1) ^ d := by
      calc L + 1 ≤ 2 * L + 1 := by omega
        _ = (2 * L + 1) ^ 1 := (pow_one _).symm
        _ ≤ (2 * L + 1) ^ d := Nat.pow_le_pow_right (by omega) hd
    exact_mod_cast h1
  refine squeeze_zero (fun L => by positivity) (fun L => ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat
  rw [one_div]
  exact inv_anti₀ (by positivity) (hcard_ge L)

/-- Combined joint-consistency witness at `β = 0`: for every `d ≥ 3` and `n ∈ {2, 3}`,
`infiniteRefMeasure d n` simultaneously satisfies `IsZeroFieldGibbsState 0`, `IsStationary`,
`IsOnInvariant`, `IsPeriodicLimit d n 0`, and `VanishingBlockSecondMoment`. -/
theorem witness_zero_beta (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) :
    let μ := infiniteRefMeasure d n
    IsZeroFieldGibbsState 0 μ ∧
    IsStationary μ ∧
    IsOnInvariant μ ∧
    IsPeriodicLimit d n 0 μ ∧
    VanishingBlockSecondMoment μ := by
  have : NeZero n := ⟨by omega⟩
  exact ⟨infiniteRefMeasure_isZeroFieldGibbsState d n,
    infiniteRefMeasure_isStationary d n,
    infiniteRefMeasure_isOnInvariant d n,
    infiniteRefMeasure_isPeriodicLimit_zero d n,
    infiniteRefMeasure_vanishingBlockSecondMoment d n (by omega)⟩

section PositiveBetaSanity

lemma continuous_spinDot {n : ℕ} : Continuous (fun p : Spin n × Spin n => spinDot p.1 p.2) :=
  Continuous.inner (continuous_subtype_val.comp continuous_fst)
    (continuous_subtype_val.comp continuous_snd)

lemma abs_spinDot_le_one {n : ℕ} (s t : Spin n) : |spinDot s t| ≤ 1 := by
  unfold spinDot
  calc |inner ℝ (s : Vec n) (t : Vec n)|
      ≤ ‖(s : Vec n)‖ * ‖(t : Vec n)‖ := abs_real_inner_le_norm _ _
    _ = 1 * 1 := by
        rw [mem_sphere_zero_iff_norm.mp s.2, mem_sphere_zero_iff_norm.mp t.2]
    _ = 1 := one_mul 1

lemma continuous_glue {d n : ℕ} (Λ : Finset (Site d)) (ω : Config d n) :
    Continuous (fun σ : Λ → Spin n => glue Λ σ ω) := by
  refine continuous_pi fun x => ?_
  unfold glue
  by_cases hx : x ∈ Λ
  · simp only [hx, ↓reduceDIte]
    exact continuous_apply (⟨x, hx⟩ : Λ)
  · simp only [hx, ↓reduceDIte]
    exact continuous_const

lemma continuous_edgeEnergy_glue {d n : ℕ} (β : ℝ) (Λ : Finset (Site d)) (ω : Config d n) :
    Continuous (fun σ : Λ → Spin n => edgeEnergy β Λ (glue Λ σ ω)) := by
  unfold edgeEnergy
  refine continuous_const.mul (continuous_finsetSum _ fun e _ => ?_)
  induction e using Sym2.ind with
  | _ x y =>
    exact Continuous.inner
      (continuous_subtype_val.comp ((continuous_apply x).comp (continuous_glue Λ ω)))
      (continuous_subtype_val.comp ((continuous_apply y).comp (continuous_glue Λ ω)))

lemma continuous_torusEnergy {d n L : ℕ} [NeZero L] (β : ℝ) :
    Continuous (torusEnergy (d := d) (n := n) (L := L) β) := by
  unfold torusEnergy
  refine continuous_const.mul (continuous_finsetSum _ fun e _ => ?_)
  induction e using Sym2.ind with
  | _ x y =>
    exact Continuous.inner
      (continuous_subtype_val.comp (continuous_apply (A := fun _ : TorusSite d L => Spin n) x))
      (continuous_subtype_val.comp (continuous_apply (A := fun _ : TorusSite d L => Spin n) y))

/-- For every `β : ℝ`, `zeroFieldGibbsInterior β Λ ω` is a probability measure. -/
instance zeroFieldGibbsInterior_isProbabilityMeasure {d n : ℕ} [NeZero n]
    (β : ℝ) (Λ : Finset (Site d)) (ω : Config d n) :
    IsProbabilityMeasure (zeroFieldGibbsInterior β Λ ω) := by
  unfold zeroFieldGibbsInterior
  have hcont : Continuous (fun σ : Λ → Spin n => Real.exp (edgeEnergy β Λ (glue Λ σ ω))) :=
    Real.continuous_exp.comp (continuous_edgeEnergy_glue β Λ ω)
  have hint : Integrable (fun σ : Λ → Spin n => Real.exp (edgeEnergy β Λ (glue Λ σ ω)))
      (refMeasure Λ n) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact isProbabilityMeasure_tilted hint

/-- For every `β : ℝ`, `zeroFieldGibbsKernel β Λ ω` is a probability measure. -/
instance zeroFieldGibbsKernel_isProbabilityMeasure {d n : ℕ} [NeZero n]
    (β : ℝ) (Λ : Finset (Site d)) (ω : Config d n) :
    IsProbabilityMeasure (zeroFieldGibbsKernel β Λ ω) := by
  unfold zeroFieldGibbsKernel
  refine ⟨?_⟩
  rw [Measure.map_apply (continuous_glue Λ ω).measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- For every `β : ℝ` and torus size `L ≥ 1`, `torusSpinLaw d n L β` is a probability measure. -/
instance torusSpinLaw_isProbabilityMeasure (d n L : ℕ) [NeZero L] [NeZero n] (β : ℝ) :
    IsProbabilityMeasure (torusSpinLaw d n L β) := by
  unfold torusSpinLaw
  have : IsProbabilityMeasure (Measure.pi (fun _ : TorusSite d L => uniformSpin n)) :=
    inferInstance
  have hcont : Continuous (fun σ : TorusSite d L → Spin n => Real.exp (torusEnergy β σ)) :=
    Real.continuous_exp.comp (continuous_torusEnergy β)
  have hint : Integrable (fun σ : TorusSite d L → Spin n => Real.exp (torusEnergy β σ))
      (Measure.pi (fun _ : TorusSite d L => uniformSpin n)) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact isProbabilityMeasure_tilted hint

/-- For every `β : ℝ` and torus size `L ≥ 1`, `periodicMeasure d n L β` is a probability measure. -/
instance periodicMeasure_isProbabilityMeasure (d n L : ℕ) [NeZero L] [NeZero n] (β : ℝ) :
    IsProbabilityMeasure (periodicMeasure d n L β) := by
  unfold periodicMeasure
  have hmeas : Measurable (torusToConfig (d := d) (n := n) (L := L)) :=
    measurable_pi_iff.mpr fun x => measurable_pi_apply (fun i => (x i : ZMod L))
  refine ⟨?_⟩
  rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]

/-- Sanity check on torus edge counting: for `L ≥ 3`, every unordered nearest-neighbor edge of
`(ℤ/Lℤ)^d` is counted exactly once, so `(torusEdges d L).card = d * L ^ d`. -/
lemma torusEdges_card (d L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    (torusEdges d L).card = d * L ^ d := by
  let f : TorusSite d L × Fin d → Sym2 (TorusSite d L) := fun p =>
    s(p.1, p.1 + torusUnitStep p.2)
  have hstep_ne : ∀ i : Fin d, (torusUnitStep (d := d) (L := L) i) ≠ 0 := by
    intro i h0
    have hi := congrFun h0 i
    simp only [torusUnitStep, ↓reduceIte, Pi.zero_apply] at hi
    have : Fact (1 < L) := ⟨by omega⟩
    exact one_ne_zero hi
  have hstep_ne_neg : ∀ i j : Fin d,
      torusUnitStep (d := d) (L := L) i ≠ -torusUnitStep (d := d) (L := L) j := by
    intro i j h
    by_cases hij : i = j
    · subst hij
      have hi := congrFun h i
      simp only [torusUnitStep, ↓reduceIte, Pi.neg_apply] at hi
      have h2 : (2 : ZMod L) = 0 := by
        have : (1 : ZMod L) + 1 = 0 := eq_neg_iff_add_eq_zero.mp hi
        simpa [one_add_one_eq_two] using this
      have hdvd : L ∣ 2 := (ZMod.natCast_eq_zero_iff 2 L).mp (by simpa using h2)
      have hle : L ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      omega
    · have hi := congrFun h i
      simp only [torusUnitStep, ↓reduceIte, hij, Pi.neg_apply, neg_zero] at hi
      have : Fact (1 < L) := ⟨by omega⟩
      exact one_ne_zero hi
  have hstep_inj : Function.Injective (torusUnitStep (d := d) (L := L)) := by
    intro i j h
    by_contra hij
    have hi := congrFun h i
    simp only [torusUnitStep, ↓reduceIte, hij] at hi
    have : Fact (1 < L) := ⟨by omega⟩
    exact one_ne_zero hi
  have hf_inj : Function.Injective f := by
    rintro ⟨x, i⟩ ⟨y, j⟩ heq
    have hpair := Sym2.eq_iff.mp heq
    rcases hpair with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
    · have hij : torusUnitStep (d := d) (L := L) i = torusUnitStep j := add_left_cancel h2
      exact Prod.ext rfl (hstep_inj hij)
    · have hadd : y + torusUnitStep j + torusUnitStep i = y := h2
      have h0 : torusUnitStep (d := d) (L := L) j + torusUnitStep i = 0 := by
        have := add_left_cancel (a := y) (by simpa [add_assoc] using hadd.trans (add_zero y).symm)
        exact this
      exact absurd (eq_neg_of_add_eq_zero_left h0) (hstep_ne_neg j i)
  have himg : torusEdges d L = Finset.univ.image f := by
    ext e
    simp only [torusEdges, torusNeighbors, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, Prod.exists, f]
    constructor
    · rintro ⟨x, y, ⟨i, rfl | rfl⟩, rfl⟩
      · exact ⟨x, i, rfl⟩
      · refine ⟨x - torusUnitStep i, i, ?_⟩
        rw [sub_add_cancel, Sym2.eq_swap]
    · rintro ⟨x, i, rfl⟩
      exact ⟨x, x + torusUnitStep i, ⟨i, Or.inl rfl⟩, rfl⟩
  rw [himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fun, ZMod.card, Fintype.card_fin]
  ring

end PositiveBetaSanity

end XYHeisenberg
