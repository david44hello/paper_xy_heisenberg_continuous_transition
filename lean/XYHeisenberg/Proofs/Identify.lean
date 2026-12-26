-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.MovingBoxes
public import XYHeisenberg.Defs.Later
public import XYHeisenberg.Proofs.Interfaces
public import XYHeisenberg.Proofs.IdentifyFKG
public import XYHeisenberg.Proofs.IdentifySpinFactor

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Classical Finset BigOperators
open scoped ENNReal

namespace XYHeisenberg


/-- Any stationary zero-field Gibbs state at `0 < β ≤ betaC d n u` has almost surely unique
embedded Ising sign laws along every spin axis `v : Spin n`. -/
theorem id_stationary_regular
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (u : Spin n)
    (β : ℝ) (hβ : 0 < β) (hc : β ≤ betaC d n u)
    (μ : Measure (Config d n)) (hg : IsZeroFieldGibbsState β μ) (hs : IsStationary μ)
    (v : Spin n) :
    RegularAxis β μ v := by
  obtain ⟨ρ, hρ, ht, hp, hv, _⟩ :=
    (lemma_2_2_from_below d n hd hn u).2.2 β hβ hc
  have : IsProbabilityMeasure ρ := hρ
  have heq := (theorem_5_1_stationary_uniqueness d n hd hn β hβ ρ ht hp hv).2.2 μ hg hs
  rw [heq]
  exact prop_4_1_ae_unique_sign_gibbs d n hd hn β hβ ρ ht hp hv v

/-- Equality of `ampField v` pushforwards transfers `RegularAxis β · v`. -/
theorem id_regularAxis_of_ampField_eq {d n : ℕ} {β : ℝ} (hβ : 0 < β)
    {μ η : Measure (Config d n)} (v : Spin n)
    (hreg : RegularAxis β μ v) (heq : η.map (ampField v) = μ.map (ampField v)) :
    RegularAxis β η v := by
  let S : Set (Site d → ℝ) := {r | (∀ x, 0 ≤ r x) ∧ HasUniqueSignGibbs β r}
  have hS_m : MeasurableSet S := measurableSet_hasUniqueSignGibbs β hβ
  have hamp_m : Measurable (ampField (d := d) v) := (idContinuous_ampField v).measurable
  have hpre : {ω : Config d n | ¬ HasUniqueSignGibbs β (ampField v ω)} = ampField v ⁻¹' Sᶜ := by
    ext ω
    simp only [S, Set.mem_preimage, Set.mem_compl_iff]
    change ¬ HasUniqueSignGibbs β (ampField v ω) ↔
      ¬ ((∀ x, 0 ≤ ampField v ω x) ∧ HasUniqueSignGibbs β (ampField v ω))
    have hnn : ∀ x, 0 ≤ ampField v ω x := fun _ => abs_nonneg _
    tauto
  rw [RegularAxis, ae_iff] at hreg ⊢
  rw [hpre, ← Measure.map_apply hamp_m hS_m.compl, heq,
    Measure.map_apply hamp_m hS_m.compl, ← hpre]
  exact hreg

/-- Stone–Weierstrass measure-integral equality when `Submodule.span ℝ S` contains `1`,
is closed under pairwise multiplication of generators in `S`, and separates points. -/
theorem integral_eq_of_span_separatesPoints
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ₁ μ₂ : Measure X) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (S : Set C(X, ℝ))
    (h1 : (1 : C(X, ℝ)) ∈ Submodule.span ℝ S)
    (hmul : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ Submodule.span ℝ S)
    (hsep : ∀ x y : X, x ≠ y → ∃ f ∈ S, f x ≠ f y)
    (heq : ∀ f ∈ S, ∫ x, f x ∂μ₁ = ∫ x, f x ∂μ₂)
    (f : X → ℝ) (hf : Continuous f) :
    ∫ x, f x ∂μ₁ = ∫ x, f x ∂μ₂ := by
  let fc : C(X, ℝ) := ⟨f, hf⟩
  let E : Submodule ℝ C(X, ℝ) :=
    { carrier := {g : C(X, ℝ) | ∫ x, g x ∂μ₁ = ∫ x, g x ∂μ₂}
      add_mem' := fun {a b} ha hb => by
        change ∫ x, (a x + b x) ∂μ₁ = ∫ x, (a x + b x) ∂μ₂
        have ha1 : Integrable a μ₁ :=
          a.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hb1 : Integrable b μ₁ :=
          b.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have ha2 : Integrable a μ₂ :=
          a.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hb2 : Integrable b μ₂ :=
          b.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        rw [integral_add ha1 hb1, integral_add ha2 hb2, ha, hb]
      zero_mem' := by change ∫ x, (0 : ℝ) ∂μ₁ = ∫ x, (0 : ℝ) ∂μ₂; simp
      smul_mem' := fun c {a} ha => by
        change ∫ x, c * a x ∂μ₁ = ∫ x, c * a x ∂μ₂
        rw [integral_const_mul, integral_const_mul, ha] }
  let sp := Submodule.span ℝ S
  have hsp_mul : ∀ {a b : C(X, ℝ)}, a ∈ sp → b ∈ sp → a * b ∈ sp := by
    intro a b ha hb
    exact Submodule.span_induction₂ (p := fun a b _ _ => a * b ∈ sp)
      (fun x y hx hy => hmul x hx y hy)
      (fun _ _ => by rw [zero_mul]; exact sp.zero_mem)
      (fun _ _ => by rw [mul_zero]; exact sp.zero_mem)
      (fun _ _ _ _ _ _ h₁ h₂ => by rw [add_mul]; exact sp.add_mem h₁ h₂)
      (fun _ _ _ _ _ _ h₁ h₂ => by rw [mul_add]; exact sp.add_mem h₁ h₂)
      (fun r _ _ _ _ h₁ => by rw [smul_mul_assoc]; exact sp.smul_mem r h₁)
      (fun r _ _ _ _ h₁ => by rw [mul_smul_comm]; exact sp.smul_mem r h₁)
      ha hb
  let A : Subalgebra ℝ C(X, ℝ) :=
    { carrier := sp
      mul_mem' := hsp_mul
      one_mem' := h1
      add_mem' := sp.add_mem
      zero_mem' := sp.zero_mem
      algebraMap_mem' := fun r => by
        have hr : (algebraMap ℝ C(X, ℝ)) r = r • (1 : C(X, ℝ)) := by ext x; simp
        rw [hr]; exact sp.smul_mem r h1 }
  have hA_sub : (A : Set C(X, ℝ)) ⊆ (E : Set C(X, ℝ)) :=
    Submodule.span_le.mpr heq
  have hA_sep : A.SeparatesPoints := by
    intro x y hxy
    obtain ⟨g, hgS, hgne⟩ := hsep x y hxy
    exact ⟨g, ⟨g, Submodule.subset_span hgS, rfl⟩, hgne⟩
  have hA_top : A.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hA_sep
  have hInt_cont : ∀ ν : Measure X, IsProbabilityMeasure ν →
      Continuous (fun g : C(X, ℝ) => ∫ x, g x ∂ν) := by
    intro ν _
    rw [Metric.continuous_iff]
    intro g ε hε
    refine ⟨ε, hε, fun h hdist => ?_⟩
    rw [Real.dist_eq]
    have hg_int : Integrable g ν :=
      g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hh_int : Integrable h ν :=
      h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub hh_int hg_int]
    calc |∫ x, (h x - g x) ∂ν|
        ≤ ∫ x, |h x - g x| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ _x, dist h g ∂ν :=
          integral_mono (hh_int.sub hg_int).abs (integrable_const _) fun x => by
            simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := h) (g := g) x
      _ = dist h g := by simp
      _ < ε := hdist
  have hE_closed : IsClosed (E : Set C(X, ℝ)) :=
    isClosed_eq (hInt_cont μ₁ inferInstance) (hInt_cont μ₂ inferInstance)
  have hfc_top : fc ∈ A.topologicalClosure := by rw [hA_top]; trivial
  exact hE_closed.closure_subset_iff.mpr hA_sub hfc_top


def idTransHarmPair (k : ℤ) (y₁ y₂ : ℝ) : ℂ :=
  if 0 ≤ k then ((y₁ : ℂ) + (y₂ : ℂ) * Complex.I) ^ k.natAbs
  else ((y₁ : ℂ) - (y₂ : ℂ) * Complex.I) ^ k.natAbs

lemma continuous_idTransHarmPair (k : ℤ) :
    Continuous (fun p : ℝ × ℝ => idTransHarmPair k p.1 p.2) := by
  unfold idTransHarmPair
  split_ifs
  · exact ((Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).pow k.natAbs
  · exact ((Complex.continuous_ofReal.comp continuous_fst).sub
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).pow k.natAbs

lemma star_idTransHarmPair (k : ℤ) (y₁ y₂ : ℝ) :
    star (idTransHarmPair k y₁ y₂) = idTransHarmPair (-k) y₁ y₂ := by
  have hconj_add : star ((y₁ : ℂ) + (y₂ : ℂ) * Complex.I) = (y₁ : ℂ) - (y₂ : ℂ) * Complex.I := by
    simp [Complex.ext_iff]
  have hconj_sub : star ((y₁ : ℂ) - (y₂ : ℂ) * Complex.I) = (y₁ : ℂ) + (y₂ : ℂ) * Complex.I := by
    simp [Complex.ext_iff]
  by_cases hk0 : k = 0
  · subst hk0; simp [idTransHarmPair]
  · by_cases hk : 0 ≤ k
    · have hneg : ¬ (0 ≤ -k) := by omega
      simp only [idTransHarmPair, hk, hneg, ↓reduceIte, Int.natAbs_neg]
      rw [star_pow, hconj_add]
    · have hpos : 0 ≤ -k := by omega
      simp only [idTransHarmPair, hk, hpos, ↓reduceIte, Int.natAbs_neg]
      rw [star_pow, hconj_sub]

lemma idTransHarmPair_neg_snd (k : ℤ) (y₁ y₂ : ℝ) :
    idTransHarmPair k y₁ (-y₂) = star (idTransHarmPair k y₁ y₂) := by
  have h1 : ((y₁ : ℂ) + ((-y₂ : ℝ) : ℂ) * Complex.I) = star ((y₁ : ℂ) + (y₂ : ℂ) * Complex.I) := by
    simp [Complex.ext_iff]
  have h2 : ((y₁ : ℂ) - ((-y₂ : ℝ) : ℂ) * Complex.I) = star ((y₁ : ℂ) - (y₂ : ℂ) * Complex.I) := by
    simp [Complex.ext_iff]
  unfold idTransHarmPair
  split_ifs <;> simp [h1, h2]

lemma idTransHarmPair_mul (a b : ℤ) (y₁ y₂ : ℝ) :
    idTransHarmPair a y₁ y₂ * idTransHarmPair b y₁ y₂ =
      (((y₁ ^ 2 + y₂ ^ 2) ^ ((a.natAbs + b.natAbs - (a + b).natAbs) / 2) : ℝ) : ℂ) *
        idTransHarmPair (a + b) y₁ y₂ := by
  let z : ℂ := (y₁ : ℂ) + (y₂ : ℂ) * Complex.I
  let zb : ℂ := (y₁ : ℂ) - (y₂ : ℂ) * Complex.I
  have hzzb : z * zb = ((y₁ ^ 2 + y₂ ^ 2 : ℝ) : ℂ) := by
    dsimp only [z, zb]; apply Complex.ext <;> simp [pow_two] <;> ring
  have hzbz : zb * z = ((y₁ ^ 2 + y₂ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, hzzb]
  have hpow_cancel : ∀ (u v : ℂ) (m n : ℕ), m ≤ n → u ^ n * v ^ m = (u * v) ^ m * u ^ (n - m) := by
    intro u v m n hmn
    calc u ^ n * v ^ m = (u ^ m * u ^ (n - m)) * v ^ m := by rw [← pow_add, Nat.add_sub_of_le hmn]
      _ = (u ^ m * v ^ m) * u ^ (n - m) := by ring
      _ = (u * v) ^ m * u ^ (n - m) := by rw [mul_pow]
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · have hab : 0 ≤ a + b := by omega
    have hnat : (a + b).natAbs = a.natAbs + b.natAbs := by omega
    simp only [idTransHarmPair, ha, hb, hab, ↓reduceIte, hnat, Nat.sub_self, Nat.zero_div,
      pow_zero, Complex.ofReal_one, one_mul, ← pow_add]
  · by_cases hcmp : b.natAbs ≤ a.natAbs
    · have hab : 0 ≤ a + b := by omega
      have hsub : (a + b).natAbs = a.natAbs - b.natAbs := by omega
      have hdiv : (a.natAbs + b.natAbs - (a + b).natAbs) / 2 = b.natAbs := by omega
      simp only [idTransHarmPair, ha, hb, hab, ↓reduceIte, hdiv]
      change z ^ a.natAbs * zb ^ b.natAbs = (((y₁ ^ 2 + y₂ ^ 2) ^ b.natAbs : ℝ) : ℂ) * z ^ (a + b).natAbs
      rw [hpow_cancel z zb b.natAbs a.natAbs hcmp, hzzb, hsub]; push_cast; rfl
    · have hcmp' : a.natAbs ≤ b.natAbs := by omega
      have hab : ¬ (0 ≤ a + b) := by omega
      have hsub : (a + b).natAbs = b.natAbs - a.natAbs := by omega
      have hdiv : (a.natAbs + b.natAbs - (a + b).natAbs) / 2 = a.natAbs := by omega
      simp only [idTransHarmPair, ha, hb, hab, ↓reduceIte, hdiv]
      change z ^ a.natAbs * zb ^ b.natAbs = (((y₁ ^ 2 + y₂ ^ 2) ^ a.natAbs : ℝ) : ℂ) * zb ^ (a + b).natAbs
      rw [mul_comm (z ^ a.natAbs), hpow_cancel zb z a.natAbs b.natAbs hcmp', hzbz, hsub]
      push_cast; rfl
  · by_cases hcmp : a.natAbs ≤ b.natAbs
    · have hab : 0 ≤ a + b := by omega
      have hsub : (a + b).natAbs = b.natAbs - a.natAbs := by omega
      have hdiv : (a.natAbs + b.natAbs - (a + b).natAbs) / 2 = a.natAbs := by omega
      simp only [idTransHarmPair, ha, hb, hab, ↓reduceIte, hdiv]
      change zb ^ a.natAbs * z ^ b.natAbs = (((y₁ ^ 2 + y₂ ^ 2) ^ a.natAbs : ℝ) : ℂ) * z ^ (a + b).natAbs
      rw [mul_comm (zb ^ a.natAbs), hpow_cancel z zb a.natAbs b.natAbs hcmp, hzzb, hsub]
      push_cast; rfl
    · have hcmp' : b.natAbs ≤ a.natAbs := by omega
      have hab : ¬ (0 ≤ a + b) := by omega
      have hsub : (a + b).natAbs = a.natAbs - b.natAbs := by omega
      have hdiv : (a.natAbs + b.natAbs - (a + b).natAbs) / 2 = b.natAbs := by omega
      simp only [idTransHarmPair, ha, hb, hab, ↓reduceIte, hdiv]
      change zb ^ a.natAbs * z ^ b.natAbs = (((y₁ ^ 2 + y₂ ^ 2) ^ b.natAbs : ℝ) : ℂ) * zb ^ (a + b).natAbs
      rw [hpow_cancel zb z b.natAbs a.natAbs hcmp', hzbz, hsub]; push_cast; rfl
  · have hab : ¬ (0 ≤ a + b) := by omega
    have hnat : (a + b).natAbs = a.natAbs + b.natAbs := by omega
    simp only [idTransHarmPair, ha, hb, hab, ↓reduceIte, hnat, Nat.sub_self, Nat.zero_div,
      pow_zero, Complex.ofReal_one, one_mul, ← pow_add]

lemma cis_pow_nat (m : ℕ) (θ : ℝ) :
    ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) ^ m =
      (Real.cos ((m : ℝ) * θ) : ℂ) + (Real.sin ((m : ℝ) * θ) : ℂ) * Complex.I := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih]
    have hangle : ((m + 1 : ℕ) : ℝ) * θ = (m : ℝ) * θ + θ := by push_cast; ring
    rw [hangle, Real.cos_add, Real.sin_add]
    apply Complex.ext <;> simp <;> ring

lemma prod_cis_finset {ι : Type*} [DecidableEq ι] (s : Finset ι) (α : ι → ℝ) :
    ∏ i ∈ s, ((Real.cos (α i) : ℂ) + (Real.sin (α i) : ℂ) * Complex.I) =
      (Real.cos (∑ i ∈ s, α i) : ℂ) + (Real.sin (∑ i ∈ s, α i) : ℂ) * Complex.I := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.sum_insert ha, Real.cos_add, Real.sin_add]
    apply Complex.ext <;> simp <;> ring

lemma idTransHarmPair_polar (k : ℤ) (q θ : ℝ) :
    idTransHarmPair k (q * Real.cos θ) (q * Real.sin θ) =
      ((q ^ k.natAbs : ℝ) : ℂ) *
        ((Real.cos ((k : ℝ) * θ) : ℂ) + (Real.sin ((k : ℝ) * θ) : ℂ) * Complex.I) := by
  unfold idTransHarmPair
  by_cases hk : 0 ≤ k
  · simp only [hk, ↓reduceIte]
    have hfac : ((q * Real.cos θ : ℝ) : ℂ) + ((q * Real.sin θ : ℝ) : ℂ) * Complex.I =
        (q : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) := by push_cast; ring
    have hcast : ((k.natAbs : ℕ) : ℝ) = (k : ℝ) := by
      have h2 : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hk
      simpa only [Int.cast_natCast] using congrArg (Int.cast : ℤ → ℝ) h2
    rw [hfac, mul_pow, cis_pow_nat, hcast]; push_cast; rfl
  · simp only [hk, ↓reduceIte]
    have hfac : ((q * Real.cos θ : ℝ) : ℂ) - ((q * Real.sin θ : ℝ) : ℂ) * Complex.I =
        (q : ℂ) * ((Real.cos (-θ) : ℂ) + (Real.sin (-θ) : ℂ) * Complex.I) := by
      rw [Real.cos_neg, Real.sin_neg]; push_cast; ring
    have hcast : ((k.natAbs : ℕ) : ℝ) * (-θ) = (k : ℝ) * θ := by
      have h2 : (k.natAbs : ℤ) = -k := by omega
      have h3 : ((k.natAbs : ℕ) : ℝ) = -(k : ℝ) := by
        simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (Int.cast : ℤ → ℝ) h2
      rw [h3]; ring
    rw [hfac, mul_pow, cis_pow_nat, hcast]; push_cast; rfl

/-- Complex amplitude-harmonic generator on `Δ → Spin 3`. -/
def alignedGen3 {d : ℕ} (Δ : Finset (Site d)) (m : Δ → ℕ) (k : Δ → ℤ)
    (s : Δ → Spin 3) : ℂ :=
  ((∏ x : Δ, (1 - |(s x : Vec 3) 0|) ^ (m x) : ℝ) : ℂ) *
    ∏ x : Δ, idTransHarmPair (k x) ((s x : Vec 3) 1) ((s x : Vec 3) 2)

lemma continuous_alignedGen3 {d : ℕ} (Δ : Finset (Site d)) (m : Δ → ℕ) (k : Δ → ℤ) :
    Continuous (alignedGen3 Δ m k) := by
  have hcoord : ∀ (x : Δ) (a : Fin 3), Continuous (fun s : Δ → Spin 3 => (s x : Vec 3) a) := by
    intro x a
    have h : (fun s : Δ → Spin 3 => (s x : Vec 3) a) =
        fun s => spinDot (idBasisSpin a) (s x) := by
      ext s; exact (spinDot_idBasisSpin a (s x)).symm
    rw [h]; exact continuous_spinDot.comp (continuous_const.prodMk (continuous_apply x))
  refine (Complex.continuous_ofReal.comp
    (continuous_finsetProd _ fun x _ =>
      (continuous_const.sub (continuous_abs.comp (hcoord x 0))).pow (m x))).mul ?_
  exact continuous_finsetProd _ fun x _ =>
    (continuous_idTransHarmPair (k x)).comp ((hcoord x 1).prodMk (hcoord x 2))

/-- Under `zeroFieldGibbsKernel β Λ (fun _ => idBasisSpin 0)` (`n = 3`), the imaginary part of
`alignedGen3 Δ m k` has expectation `0` (by `idFlipCoordIso 2` symmetry). -/
lemma integral_alignedGen3_im_zero_kernel {d : ℕ} (β : ℝ) (Λ Δ : Finset (Site d))
    (m : Δ → ℕ) (k : Δ → ℤ) :
    ∫ ω : Config d 3, (alignedGen3 Δ m k (Δ.restrict ω)).im
      ∂(zeroFieldGibbsKernel β Λ (fun _ => idBasisSpin 0)) = 0 := by
  let R₂ := idFlipCoordIso (2 : Fin 3)
  have hR₂_e0 : rotateSpin R₂ (idBasisSpin (0 : Fin 3)) = idBasisSpin 0 := by
    apply Subtype.ext; ext i; fin_cases i <;> simp [R₂, idFlipCoordIso, rotateSpin, idBasisSpin]
  have hK_inv : (zeroFieldGibbsKernel β Λ (fun _ : Site d => idBasisSpin (0 : Fin 3))).map
      (rotateConfig R₂) = zeroFieldGibbsKernel β Λ (fun _ => idBasisSpin 0) := by
    rw [zeroFieldGibbsKernel_map_rotateConfig]
    congr 1; funext _; exact hR₂_e0
  let g : Config d 3 → ℝ := fun ω => (alignedGen3 Δ m k (Δ.restrict ω)).im
  have hg_cont : Continuous g :=
    Complex.continuous_im.comp ((continuous_alignedGen3 Δ m k).comp
      (continuous_pi fun x => continuous_apply x.1))
  have hg_odd : ∀ ω : Config d 3, g (rotateConfig R₂ ω) = -g ω := by
    intro ω
    dsimp only [g, alignedGen3]
    have h0 : ∀ x : Δ, |(rotateConfig R₂ ω x.1 : Vec 3) 0| = |(ω x.1 : Vec 3) 0| := fun _ => rfl
    have h1 : ∀ x : Δ, (rotateConfig R₂ ω x.1 : Vec 3) 1 = (ω x.1 : Vec 3) 1 := fun _ => rfl
    have h2 : ∀ x : Δ, (rotateConfig R₂ ω x.1 : Vec 3) 2 = -((ω x.1 : Vec 3) 2) := fun _ => rfl
    simp_rw [Finset.restrict, h0, h1, h2, idTransHarmPair_neg_snd]
    rw [← star_prod]
    set c : ℝ := ∏ x : Δ, (1 - |(ω x.1 : Vec 3) 0|) ^ m x
    set z : ℂ := ∏ x : Δ, idTransHarmPair (k x) ((ω x.1 : Vec 3) 1) ((ω x.1 : Vec 3) 2)
    change ((c : ℂ) * star z).im = -((c : ℂ) * z).im
    simp
  have heq : ∫ ω, g ω ∂(zeroFieldGibbsKernel β Λ (fun _ => idBasisSpin 0)) =
      ∫ ω, -g ω ∂(zeroFieldGibbsKernel β Λ (fun _ => idBasisSpin 0)) := by
    conv_lhs => rw [← hK_inv]
    rw [integral_map (idContinuous_rotateConfig R₂).measurable.aemeasurable hg_cont.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall hg_odd)
  rw [integral_neg] at heq
  linarith

lemma integral_alignedGen3_im_zero_onInvariant {d : ℕ} (μ : Measure (Config d 3))
    [IsProbabilityMeasure μ] (hO : IsOnInvariant μ) (Δ : Finset (Site d))
    (m : Δ → ℕ) (k : Δ → ℤ) :
    ∫ ω : Config d 3, (alignedGen3 Δ m k (Δ.restrict ω)).im ∂μ = 0 := by
  let R₂ := idFlipCoordIso (2 : Fin 3)
  let g : Config d 3 → ℝ := fun ω => (alignedGen3 Δ m k (Δ.restrict ω)).im
  have hg_cont : Continuous g :=
    Complex.continuous_im.comp ((continuous_alignedGen3 Δ m k).comp
      (continuous_pi fun x => continuous_apply x.1))
  have hg_odd : ∀ ω : Config d 3, g (rotateConfig R₂ ω) = -g ω := by
    intro ω
    dsimp only [g, alignedGen3]
    have h0 : ∀ x : Δ, |(rotateConfig R₂ ω x.1 : Vec 3) 0| = |(ω x.1 : Vec 3) 0| := fun _ => rfl
    have h1 : ∀ x : Δ, (rotateConfig R₂ ω x.1 : Vec 3) 1 = (ω x.1 : Vec 3) 1 := fun _ => rfl
    have h2 : ∀ x : Δ, (rotateConfig R₂ ω x.1 : Vec 3) 2 = -((ω x.1 : Vec 3) 2) := fun _ => rfl
    simp_rw [Finset.restrict, h0, h1, h2, idTransHarmPair_neg_snd]
    rw [← star_prod]
    set c : ℝ := ∏ x : Δ, (1 - |(ω x.1 : Vec 3) 0|) ^ m x
    set z : ℂ := ∏ x : Δ, idTransHarmPair (k x) ((ω x.1 : Vec 3) 1) ((ω x.1 : Vec 3) 2)
    change ((c : ℂ) * star z).im = -((c : ℂ) * z).im
    simp
  have heq : ∫ ω, g ω ∂μ = ∫ ω, -g ω ∂μ := by
    conv_lhs => rw [← hO R₂]
    rw [integral_map (idContinuous_rotateConfig R₂).measurable.aemeasurable hg_cont.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall hg_odd)
  rw [integral_neg] at heq
  linarith


lemma idMem_box_iff {d : ℕ} {x : Site d} {L : ℕ} :
    x ∈ box (d := d) L ↔ ∀ i : Fin d, -(L : ℤ) ≤ x i ∧ x i ≤ (L : ℤ) := by
  simp [box]

lemma idBox_mono {d : ℕ} {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) :
    box (d := d) L₁ ⊆ box (d := d) L₂ := by
  intro x hx
  rw [idMem_box_iff] at hx ⊢
  intro i; specialize hx i; omega

lemma idFinset_subset_box {d : ℕ} (Λ : Finset (Site d)) :
    ∃ R : ℕ, Λ ⊆ box (d := d) R := by
  refine ⟨Λ.sup linfNorm, fun x hx => ?_⟩
  rw [idMem_box_iff]; intro i
  have h1 : (x i).natAbs ≤ linfNorm x :=
    Finset.le_sup (f := fun j : Fin d => (x j).natAbs) (Finset.mem_univ i)
  have h2 : linfNorm x ≤ Λ.sup linfNorm := Finset.le_sup hx
  have h3 : (x i).natAbs ≤ Λ.sup linfNorm := h1.trans h2
  omega


/-- Two probability measures on `Site d → Fin n → ℝ` agreeing on all finite-cylinder continuous
observables are equal. -/
lemma absCoord_measure_eq_of_cylinder {d n : ℕ}
    (ν₁ ν₂ : Measure (Config d n)) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (h : ∀ (Δ : Finset (Site d)) (F : (Δ → Fin n → ℝ) → ℝ), Continuous F →
      ∫ ω, F (fun x : Δ => absCoordField ω x.1) ∂ν₁ =
        ∫ ω, F (fun x : Δ => absCoordField ω x.1) ∂ν₂) :
    ν₁.map absCoordField = ν₂.map absCoordField := by
  let I01 := Set.Icc (0 : ℝ) 1
  let toIcc : Config d n → (Site d → Fin n → I01) :=
    fun ω x a => ⟨absCoordField ω x a, abs_nonneg _, by
      have h1 : absCoordField ω x a = |spinDot (idBasisSpin a) (ω x)| := by
        simp [absCoordField, spinDot_idBasisSpin]
      rw [h1]; exact abs_spinDot_le_one _ _⟩
  let fromIcc : (Site d → Fin n → I01) → (Site d → Fin n → ℝ) :=
    fun q x a => (q x a).1
  have hto_cont : Continuous toIcc :=
    continuous_pi fun x => continuous_pi fun a =>
      Continuous.subtype_mk
        (((continuous_apply a).comp (continuous_apply x)).comp idContinuous_absCoordField) _
  have hfrom_cont : Continuous fromIcc :=
    continuous_pi fun x => continuous_pi fun a =>
      continuous_subtype_val.comp ((continuous_apply a).comp (continuous_apply x))
  have hcomp : fromIcc ∘ toIcc = absCoordField := rfl
  suffices heqIcc : ν₁.map toIcc = ν₂.map toIcc by
    rw [← hcomp, ← Measure.map_map hfrom_cont.measurable hto_cont.measurable,
      ← Measure.map_map hfrom_cont.measurable hto_cont.measurable, heqIcc]
  haveI : IsProbabilityMeasure (ν₁.map toIcc) := idIsProb_map hto_cont.measurable
  haveI : IsProbabilityMeasure (ν₂.map toIcc) := idIsProb_map hto_cont.measurable
  have hmarg : ∀ Δ : Finset (Site d),
      (ν₁.map toIcc).map Δ.restrict = (ν₂.map toIcc).map Δ.restrict := by
    intro Δ
    have hrest_cont : Continuous (Δ.restrict : (Site d → Fin n → I01) → (Δ → Fin n → I01)) :=
      continuous_pi fun x => continuous_apply x.1
    haveI : IsProbabilityMeasure ((ν₁.map toIcc).map Δ.restrict) := idIsProb_map hrest_cont.measurable
    haveI : IsProbabilityMeasure ((ν₂.map toIcc).map Δ.restrict) := idIsProb_map hrest_cont.measurable
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun fc => ?_
    have hfc_rest : Continuous (fun q : Site d → Fin n → I01 => fc (Δ.restrict q)) :=
      fc.continuous.comp hrest_cont
    rw [integral_map hrest_cont.measurable.aemeasurable fc.continuous.aestronglyMeasurable,
      integral_map hrest_cont.measurable.aemeasurable fc.continuous.aestronglyMeasurable,
      integral_map hto_cont.measurable.aemeasurable hfc_rest.aestronglyMeasurable,
      integral_map hto_cont.measurable.aemeasurable hfc_rest.aestronglyMeasurable]
    let F : (Δ → Fin n → ℝ) → ℝ := fun r =>
      fc (fun x a => ⟨clamp01 (r x a), clamp01_nonneg _, clamp01_le_one _⟩)
    have hF_cont : Continuous F :=
      fc.continuous.comp (continuous_pi fun x => continuous_pi fun a =>
        Continuous.subtype_mk (continuous_clamp01.comp ((continuous_apply a).comp (continuous_apply x))) _)
    have hmatch : ∀ ω : Config d n, F (fun x : Δ => absCoordField ω x.1) = fc (Δ.restrict (toIcc ω)) := by
      intro ω; dsimp only [F]; congr 1; ext x a
      exact clamp01_eq_of_mem (toIcc ω x.1 a).2.1 (toIcc ω x.1 a).2.2
    simpa only [hmatch] using h Δ F hF_cont
  let C : Set (Set (Site d → Fin n → I01)) :=
    {A | ∃ (Δ : Finset (Site d)) (t : Site d → Set (Fin n → I01)),
      (∀ x ∈ Δ, MeasurableSet (t x)) ∧ A = (Δ : Set (Site d)).pi t}
  have hpi : IsPiSystem C := by
    rintro A ⟨Λ₁, t₁, ht₁, rfl⟩ B ⟨Λ₂, t₂, ht₂, rfl⟩ _
    refine ⟨Λ₁ ∪ Λ₂, fun x =>
      (if x ∈ Λ₁ then t₁ x else Set.univ) ∩ (if x ∈ Λ₂ then t₂ x else Set.univ), ?_, ?_⟩
    · intro x _
      refine MeasurableSet.inter ?_ ?_
      · by_cases hx : x ∈ Λ₁ <;> [simpa [hx] using ht₁ x hx; simp [hx]]
      · by_cases hx : x ∈ Λ₂ <;> [simpa [hx] using ht₂ x hx; simp [hx]]
    · ext q
      simp only [Set.mem_inter_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_union]
      constructor
      · rintro ⟨h1, h2⟩ x _
        refine ⟨?_, ?_⟩
        · by_cases hx : x ∈ Λ₁ <;> [simpa [hx] using h1 x hx; simp [hx]]
        · by_cases hx : x ∈ Λ₂ <;> [simpa [hx] using h2 x hx; simp [hx]]
      · intro h12
        exact ⟨fun x hx => by simpa [hx] using (h12 x (Or.inl hx)).1,
          fun x hx => by simpa [hx] using (h12 x (Or.inr hx)).2⟩
  have hgen : (inferInstance : MeasurableSpace (Site d → Fin n → I01)) =
      MeasurableSpace.generateFrom C := by
    apply le_antisymm
    · change MeasurableSpace.pi ≤ MeasurableSpace.generateFrom C
      refine iSup_le fun x => ?_
      rintro A ⟨s, hs, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨{x}, fun _ => s, fun _ _ => hs, by ext q; simp⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro A ⟨Δ, t, ht, rfl⟩
      exact MeasurableSet.pi Δ.countable_toSet fun x hx => ht x hx
  refine ext_of_generate_finite C hgen hpi ?_ (by simp)
  rintro A ⟨Δ, t, ht, rfl⟩
  have hmeas : Measurable (Δ.restrict : (Site d → Fin n → I01) → (Δ → Fin n → I01)) :=
    measurable_pi_iff.mpr fun x => measurable_pi_apply x.1
  have hS : MeasurableSet (Set.univ.pi (fun x : Δ => t x.1)) :=
    MeasurableSet.univ_pi fun x => ht x.1 x.2
  have hpre : Δ.restrict ⁻¹' (Set.univ.pi (fun x : Δ => t x.1)) = (Δ : Set (Site d)).pi t := by
    ext q; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Finset.mem_coe,
      Finset.restrict]
    exact ⟨fun h x hx => h ⟨x, hx⟩, fun h x => h x.1 x.2⟩
  rw [← hpre, ← Measure.map_apply hmeas hS, ← Measure.map_apply hmeas hS, hmarg Δ]




/-! ### 1. Orthogonal Spin & Infinite-Volume Transverse `q`-Field Stochastic Domination -/

/-- For `2 ≤ n`, every spin `u : Spin n` admits an orthogonal spin `v : Spin n` (`spinDot u v = 0`). -/
lemma id_perpendicular_spin {n : ℕ} (hn : 2 ≤ n) (u : Spin n) :
    ∃ v : Spin n, spinDot u v = 0 := by
  let e0 : Spin n := idBasisSpin ⟨0, by omega⟩
  let e1 : Spin n := idBasisSpin ⟨1, by omega⟩
  let R := idHouseholderIso e0 u
  refine ⟨rotateSpin R e1, ?_⟩
  have hRe0 : rotateSpin R e0 = u := rotateSpin_idHouseholderIso e0 u
  rw [← hRe0, idSpinDot_rotateSpin]
  exact spinDot_idBasisSpin_ne (by intro e; have := congrArg Fin.val e; simp at this)

/-- **Infinite-volume transverse `q`-field stochastic domination** (`n ∈ {2, 3}`):
averaging over enclosing cubes in the transverse inequality gives
`∫ f(q|_Δ) ∂η ≤ ∫ f(q|_Δ) ∂μ` for all finite `Δ` and all continuous `Monotone` `f : (Δ → ℝ) → ℝ`. -/
theorem transverse_q_stoch_le
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (u : Spin n)
    (β : ℝ) (hβ : 0 < β) (hc : β ≤ betaC d n u)
    (μ : Measure (Config d n)) (hg : IsZeroFieldGibbsState β μ) (hs : IsStationary μ)
    (η : Measure (Config d n)) [IsProbabilityMeasure η]
    (u₀ : Spin n) (hTB : TransverseBound β η u₀)
    (Δ : Finset (Site d)) {f : (Δ → ℝ) → ℝ} (hf_cont : Continuous f) (hf_mono : Monotone f) :
    ∫ ω, f (fun x : Δ => sqrtComp (ampField u₀ ω x.1)) ∂η ≤
      ∫ ω, f (fun x : Δ => sqrtComp (ampField u₀ ω x.1)) ∂μ := by
  have h2n : 2 ≤ n := by omega
  haveI : IsProbabilityMeasure μ := hg.1
  obtain ⟨v₀, huv₀⟩ := id_perpendicular_spin h2n u₀
  have : NeZero n := ⟨by omega⟩
  have hq_eq : ∀ (ω : Config d n) (x : Site d),
      Real.sqrt (1 - (spinDot u₀ (ω x)) ^ 2) = sqrtComp (ampField u₀ ω x) := by
    intro ω x
    unfold sqrtComp ampField
    rw [sq_abs]
  let FΔ : (Δ → Spin n) → ℝ := fun σ => f (fun x : Δ => Real.sqrt (1 - (spinDot u₀ (σ x)) ^ 2))
  have hFΔ_cont : Continuous FΔ :=
    hf_cont.comp (continuous_pi fun x => Real.continuous_sqrt.comp
      (continuous_const.sub ((continuous_spinDot.comp
        (continuous_const.prodMk (continuous_apply x))).pow 2)))
  have hrew_int : ∀ ν : Measure (Config d n),
      ∫ ω, FΔ (Δ.restrict ω) ∂ν =
        ∫ ω, f (fun x : Δ => sqrtComp (ampField u₀ ω x.1)) ∂ν := by
    intro ν
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only [FΔ]; congr 1; ext x; exact hq_eq ω x.1
  rw [← hrew_int μ]
  refine MovingBoxes.transfer hd hn u hβ hc hg hs v₀ Δ FΔ hFΔ_cont _ ?_
  intro D hΔL hD
  rw [hrew_int]
  let fL : (D → ℝ) → ℝ := fun q => f (fun x : Δ => q ⟨x.1, hΔL x.2⟩)
  have hfL_cont : Continuous fL :=
    hf_cont.comp (continuous_pi fun x => continuous_apply (⟨x.1, hΔL x.2⟩ : D))
  have hfL_mono : Monotone fL := fun a b hab => hf_mono (fun x => hab ⟨x.1, hΔL x.2⟩)
  have hstep := hTB D hD v₀ huv₀ fL hfL_cont hfL_mono
  have hrewL : ∀ ν : Measure (Config d n),
      ∫ ω, fL (fun x : D => Real.sqrt (1 - (spinDot u₀ (ω x.1)) ^ 2)) ∂ν =
        ∫ ω, f (fun x : Δ => sqrtComp (ampField u₀ ω x.1)) ∂ν := by
    intro ν
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only [fL]; congr 1; ext x; exact hq_eq ω x.1
  simpa only [hrewL] using hstep

/-! ### 2. `SO(2)` Rotational Invariance of Every Zero-Field XY Gibbs State (`0 < β ≤ β_c`) -/

/-- Complex Fourier character `∏_{x ∈ Δ} (ω_x^0 + I ω_x^1)^{k_x}` on `Δ → Spin 2`. -/
def xyFourierChar {d : ℕ} (Δ : Finset (Site d)) (k : Δ → ℤ) (s : Δ → Spin 2) : ℂ :=
  ∏ x : Δ, idTransHarmPair (k x) ((s x : Vec 2) 0) ((s x : Vec 2) 1)

lemma continuous_xyFourierChar {d : ℕ} (Δ : Finset (Site d)) (k : Δ → ℤ) :
    Continuous (xyFourierChar Δ k) := by
  have hc : ∀ (x : Δ) (a : Fin 2), Continuous (fun s : Δ → Spin 2 => (s x : Vec 2) a) := by
    intro x a
    have h : (fun s : Δ → Spin 2 => (s x : Vec 2) a) = fun s => spinDot (idBasisSpin a) (s x) :=
      funext (fun s => (spinDot_idBasisSpin a (s x)).symm)
    rw [h]; exact continuous_spinDot.comp (continuous_const.prodMk (continuous_apply x))
  exact continuous_finsetProd _ fun x _ =>
    (continuous_idTransHarmPair (k x)).comp ((hc x 0).prodMk (hc x 1))

lemma xyFourierChar_idCircleSpin {d : ℕ} (Δ : Finset (Site d)) (k : Δ → ℤ) (θ : Δ → ℝ) :
    xyFourierChar Δ k (fun x => idCircleSpin (θ x)) =
      (Real.cos (∑ x : Δ, (k x : ℝ) * θ x) : ℂ) +
        (Real.sin (∑ x : Δ, (k x : ℝ) * θ x) : ℂ) * Complex.I := by
  unfold xyFourierChar
  have hterm : ∀ x : Δ,
      idTransHarmPair (k x) ((idCircleSpin (θ x) : Vec 2) 0) ((idCircleSpin (θ x) : Vec 2) 1) =
        (Real.cos ((k x : ℝ) * θ x) : ℂ) + (Real.sin ((k x : ℝ) * θ x) : ℂ) * Complex.I := by
    intro x
    have h0 : (idCircleSpin (θ x) : Vec 2) 0 = 1 * Real.cos (θ x) := by
      change Real.cos (θ x) = _; ring
    have h1 : (idCircleSpin (θ x) : Vec 2) 1 = 1 * Real.sin (θ x) := by
      change Real.sin (θ x) = _; ring
    rw [h0, h1, idTransHarmPair_polar]
    simp
  simp_rw [hterm]
  exact prod_cis_finset Finset.univ (fun x : Δ => (k x : ℝ) * θ x)

lemma xyFourierChar_rotateSpin {d : ℕ} (Δ : Finset (Site d)) (k : Δ → ℤ)
    (φ : ℝ) (s : Δ → Spin 2) :
    xyFourierChar Δ k (fun x => rotateSpin (idRot2 φ) (s x)) =
      ((Real.cos (((∑ x : Δ, k x : ℤ) : ℝ) * φ) : ℂ) +
        (Real.sin (((∑ x : Δ, k x : ℤ) : ℝ) * φ) : ℂ) * Complex.I) *
      xyFourierChar Δ k s := by
  choose θ hθ using fun x : Δ => idCircleSpin_surj (s x)
  have hs_eq : s = fun x => idCircleSpin (θ x) := funext fun x => (hθ x).symm
  rw [hs_eq]
  simp_rw [rotateSpin_idRot2_idCircleSpin φ]
  rw [xyFourierChar_idCircleSpin, xyFourierChar_idCircleSpin]
  have hsum : (∑ x : Δ, (k x : ℝ) * (φ + θ x)) =
      ((∑ x : Δ, k x : ℤ) : ℝ) * φ + ∑ x : Δ, (k x : ℝ) * θ x := by
    push_cast
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [hsum, Real.cos_add, Real.sin_add]
  apply Complex.ext <;> simp <;> ring

lemma xyFourierChar_mul {d : ℕ} (Δ : Finset (Site d)) (k₁ k₂ : Δ → ℤ) (s : Δ → Spin 2) :
    xyFourierChar Δ k₁ s * xyFourierChar Δ k₂ s =
      xyFourierChar Δ (fun x => k₁ x + k₂ x) s := by
  unfold xyFourierChar
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [idTransHarmPair_mul]
  have hsq : ((s x : Vec 2) 0) ^ 2 + ((s x : Vec 2) 1) ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq (s x : Vec 2)
    rw [mem_sphere_zero_iff_norm.mp (s x).2, one_pow, Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  rw [hsq, one_pow, Complex.ofReal_one, one_mul]

/-- Conditional expectation of `xyFourierChar` under `zeroFieldGibbsKernel β Λ ω` (`Δ ⊆ Λ`, `n = 2`)
equals `planarExpect`, and its absolute value is bounded by the aligned `idBasisSpin 0` kernel! -/
lemma xyFourierChar_kernel_le_aligned {d : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {Δ Λ : Finset (Site d)} (hΔΛ : Δ ⊆ Λ) (k : Δ → ℤ) (ω : Config d 2) :
    |∫ ω', (xyFourierChar Δ k (Δ.restrict ω')).re ∂(zeroFieldGibbsKernel β Λ ω)| ≤
      ∫ ω', (xyFourierChar Δ k (Δ.restrict ω')).re
        ∂(zeroFieldGibbsKernel β Λ (fun _ => idBasisSpin 0)) ∧
    |∫ ω', (xyFourierChar Δ k (Δ.restrict ω')).im ∂(zeroFieldGibbsKernel β Λ ω)| ≤
      ∫ ω', (xyFourierChar Δ k (Δ.restrict ω')).re
        ∂(zeroFieldGibbsKernel β Λ (fun _ => idBasisSpin 0)) := by
  haveI : IsProbabilityMeasure (angleProdMeasure Λ) := angleProdMeasure_isProb_id Λ
  let k_ext : Λ → ℤ := fun y => if hy : y.1 ∈ Δ then k ⟨y.1, hy⟩ else 0
  have hsum_eq : ∀ θ : Λ → ℝ,
      (∑ x : Δ, (k x : ℝ) * θ ⟨x.1, hΔΛ x.2⟩) = ∑ y : Λ, (k_ext y : ℝ) * θ y := by
    intro θ
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : Λ => y.1 ∈ Δ)]
    have h0 : ∑ y ∈ Finset.univ.filter (fun y : Λ => y.1 ∉ Δ), (k_ext y : ℝ) * θ y = 0 :=
      Finset.sum_eq_zero fun y hy => by simp [k_ext, (Finset.mem_filter.mp hy).2]
    rw [h0, add_zero]
    exact Finset.sum_bij (fun (x : Δ) _ => (⟨x.1, hΔΛ x.2⟩ : Λ))
      (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
      (fun _ _ _ _ h => Subtype.ext (congrArg (fun a : Λ => a.1) h))
      (fun y hy => ⟨⟨y.1, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)
      (fun x _ => by simp [k_ext, x.2])
  -- Express kernel integral for ANY exterior `b : Config d 2` and phase shift `t : ℝ`
  have hker_planar : ∀ (b : Config d 2),
      (∫ ω', (xyFourierChar Δ k (Δ.restrict ω')).re ∂(zeroFieldGibbsKernel β Λ b) =
        planarExpect (internalEdgesSub Λ) (fun _ => β)
          (fun y => polarMag (bdryCoordField β Λ b 0 y) (bdryCoordField β Λ b 1 y))
          (fun y => polarAng (bdryCoordField β Λ b 0 y) (bdryCoordField β Λ b 1 y))
          (fun θ => Real.cos ((∑ y : Λ, (k_ext y : ℝ) * θ y) + 0))) ∧
      (∫ ω', (xyFourierChar Δ k (Δ.restrict ω')).im ∂(zeroFieldGibbsKernel β Λ b) =
        planarExpect (internalEdgesSub Λ) (fun _ => β)
          (fun y => polarMag (bdryCoordField β Λ b 0 y) (bdryCoordField β Λ b 1 y))
          (fun y => polarAng (bdryCoordField β Λ b 0 y) (bdryCoordField β Λ b 1 y))
          (fun θ => Real.cos ((∑ y : Λ, (k_ext y : ℝ) * θ y) + (-Real.pi / 2)))) := by
    intro b
    let Eb : (Λ → Spin 2) → ℝ := fun σ => edgeEnergy β Λ (glue Λ σ b)
    have hEb_cont : Continuous Eb := continuous_edgeEnergy_glue β Λ b
    have hZb_pos : 0 < ∫ σ, Real.exp (Eb σ) ∂(refMeasure Λ 2) :=
      integral_exp_pos ((Real.continuous_exp.comp hEb_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    have hw_m : Measurable (fun x : Λ → Spin 2 =>
        ENNReal.ofReal (Real.exp (Eb x) / ∫ σ, Real.exp (Eb σ) ∂(refMeasure Λ 2))) :=
      ((Real.continuous_exp.comp hEb_cont).measurable.div_const _).ennreal_ofReal
    have hnn : ∀ σ, 0 ≤ Real.exp (Eb σ) / ∫ σ', Real.exp (Eb σ') ∂(refMeasure Λ 2) :=
      fun _ => div_nonneg (Real.exp_pos _).le hZb_pos.le
    have href := refMeasure_two_eq_map_angle Λ
    let Φa : (Λ → ℝ) → (Λ → Spin 2) := fun θ y => idCircleSpin (θ y)
    have hΦa_cont : Continuous Φa :=
      continuous_pi fun y => continuous_idCircleSpin.comp (continuous_apply y)
    have hpart : ∀ (proj : ℂ → ℝ) (hproj_cont : Continuous proj) (t : ℝ)
        (ht : ∀ θ : Λ → ℝ, proj (xyFourierChar Δ k (fun x : Δ => idCircleSpin (θ ⟨x.1, hΔΛ x.2⟩))) =
          Real.cos ((∑ y : Λ, (k_ext y : ℝ) * θ y) + t)),
        ∫ ω', proj (xyFourierChar Δ k (Δ.restrict ω')) ∂(zeroFieldGibbsKernel β Λ b) =
          planarExpect (internalEdgesSub Λ) (fun _ => β)
            (fun y => polarMag (bdryCoordField β Λ b 0 y) (bdryCoordField β Λ b 1 y))
            (fun y => polarAng (bdryCoordField β Λ b 0 y) (bdryCoordField β Λ b 1 y))
            (fun θ => Real.cos ((∑ y : Λ, (k_ext y : ℝ) * θ y) + t)) := by
      intro proj hproj_cont t ht
      have hgw_cont : Continuous (fun ω' : Config d 2 => proj (xyFourierChar Δ k (Δ.restrict ω'))) :=
        hproj_cont.comp ((continuous_xyFourierChar Δ k).comp (continuous_pi fun x => continuous_apply x.1))
      have hgσ_cont : Continuous (fun σ : Λ → Spin 2 =>
          proj (xyFourierChar Δ k (fun x : Δ => σ ⟨x.1, hΔΛ x.2⟩))) :=
        hproj_cont.comp ((continuous_xyFourierChar Δ k).comp
          (continuous_pi fun x => continuous_apply (⟨x.1, hΔΛ x.2⟩ : Λ)))
      rw [zeroFieldGibbsKernel,
        integral_map (continuous_glue Λ b).measurable.aemeasurable hgw_cont.aestronglyMeasurable]
      have hglue_eq : ∀ σ : Λ → Spin 2,
          proj (xyFourierChar Δ k (Δ.restrict (glue Λ σ b))) =
            proj (xyFourierChar Δ k (fun x : Δ => σ ⟨x.1, hΔΛ x.2⟩)) := by
        intro σ; congr 2; ext x; simp [Finset.restrict, glue, hΔΛ x.2]
      simp_rw [hglue_eq]
      rw [zeroFieldGibbsInterior, Measure.tilted]
      change (∫ σ : Λ → Spin 2, proj (xyFourierChar Δ k (fun x : Δ => σ ⟨x.1, hΔΛ x.2⟩))
        ∂((refMeasure Λ 2).withDensity _)) = _
      rw [integral_withDensity_eq_integral_toReal_smul hw_m
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      simp_rw [fun σ => ENNReal.toReal_ofReal (hnn σ), smul_eq_mul, div_mul_eq_mul_div, integral_div]
      have hnum_c : Continuous (fun σ : Λ → Spin 2 =>
          Real.exp (Eb σ) * proj (xyFourierChar Δ k (fun x : Δ => σ ⟨x.1, hΔΛ x.2⟩))) :=
        (Real.continuous_exp.comp hEb_cont).mul hgσ_cont
      have hden_c : Continuous (fun σ : Λ → Spin 2 => Real.exp (Eb σ)) :=
        Real.continuous_exp.comp hEb_cont
      rw [href,
        integral_map hΦa_cont.measurable.aemeasurable hnum_c.aestronglyMeasurable,
        integral_map hΦa_cont.measurable.aemeasurable hden_c.aestronglyMeasurable]
      unfold planarExpect planarZ
      congr 1
      · refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
        dsimp only [Eb, Φa]
        rw [edgeEnergy_two_angle_eq β Λ b θ, ht θ]
      · refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
        dsimp only [Eb, Φa]
        rw [edgeEnergy_two_angle_eq β Λ b θ]
    refine ⟨hpart Complex.re Complex.continuous_re 0 (fun θ => ?_),
      hpart Complex.im Complex.continuous_im (-Real.pi / 2) (fun θ => ?_)⟩
    · rw [xyFourierChar_idCircleSpin, hsum_eq θ, add_zero]; simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero,
        mul_one, sub_zero, add_zero, zero_add, zero_sub]
    · rw [xyFourierChar_idCircleSpin, hsum_eq θ]
      have hsin : Real.cos ((∑ y : Λ, (k_ext y : ℝ) * θ y) + (-Real.pi / 2)) =
          Real.sin (∑ y : Λ, (k_ext y : ℝ) * θ y) := by
        rw [show (∑ y : Λ, (k_ext y : ℝ) * θ y) + (-Real.pi / 2) =
          (∑ y : Λ, (k_ext y : ℝ) * θ y) - Real.pi / 2 by ring, Real.cos_sub_pi_div_two]
      rw [hsin]; simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero,
        mul_one, sub_zero, add_zero, zero_add, zero_sub]
  let h_ω : Λ → ℝ := fun y => polarMag (bdryCoordField β Λ ω 0 y) (bdryCoordField β Λ ω 1 y)
  let α_ω : Λ → ℝ := fun y => polarAng (bdryCoordField β Λ ω 0 y) (bdryCoordField β Λ ω 1 y)
  let h₀ : Λ → ℝ := fun y => β * ((nnNeighbors y.1 \ Λ).card : ℝ)
  have hh_ω_nn : ∀ y : Λ, 0 ≤ h_ω y := fun _ => polarMag_nonneg _ _
  have hh_ω_le : ∀ y : Λ, h_ω y ≤ h₀ y :=
    fun y => polarMag_bdry_le hβ Λ ω (0 : Fin 2) (1 : Fin 2) (by decide) y
  have he0_re : ∫ ω', (xyFourierChar Δ k (Δ.restrict ω')).re
      ∂(zeroFieldGibbsKernel β Λ (fun _ => idBasisSpin (0 : Fin 2))) =
      planarExpect (internalEdgesSub Λ) (fun _ => β) h₀ 0
        (fun θ => Real.cos (∑ y : Λ, (k_ext y : ℝ) * θ y)) := by
    rw [(hker_planar (fun _ => idBasisSpin (0 : Fin 2))).1]
    have hb0 : ∀ y : Λ, bdryCoordField β Λ (fun _ => idBasisSpin (0 : Fin 2)) (0 : Fin 2) y = h₀ y :=
      bdryCoordField_idBasisSpin_self β Λ (0 : Fin 2)
    have hb1 : ∀ y : Λ, bdryCoordField β Λ (fun _ => idBasisSpin (0 : Fin 2)) (1 : Fin 2) y = 0 :=
      bdryCoordField_idBasisSpin_ne β Λ (a := (1 : Fin 2)) (b := (0 : Fin 2)) (by decide)
    have hh₀_nn : ∀ y : Λ, 0 ≤ h₀ y := fun _ => mul_nonneg hβ (Nat.cast_nonneg _)
    have hpm : (fun y : Λ => polarMag (bdryCoordField β Λ (fun _ => idBasisSpin (0 : Fin 2)) (0 : Fin 2) y)
        (bdryCoordField β Λ (fun _ => idBasisSpin (0 : Fin 2)) (1 : Fin 2) y)) = h₀ := by
      funext y; rw [hb0 y, hb1 y, polarMag_nonneg_zero (hh₀_nn y)]
    have hpa : (fun y : Λ => polarAng (bdryCoordField β Λ (fun _ => idBasisSpin (0 : Fin 2)) (0 : Fin 2) y)
        (bdryCoordField β Λ (fun _ => idBasisSpin (0 : Fin 2)) (1 : Fin 2) y)) = 0 := by
      funext y; rw [hb0 y, hb1 y, polarAng_pos_zero (hh₀_nn y)]; rfl
    simp_rw [hpm, hpa, add_zero]
  rw [(hker_planar ω).1, (hker_planar ω).2, he0_re]
  have hmono_h := planar_cos_mono_coupling_field (internalEdgesSub Λ)
    (fun _ => β) (fun _ => β) h_ω h₀
    (fun _ _ => hβ) (fun _ _ => le_rfl) hh_ω_nn hh_ω_le k_ext
  exact ⟨(planar_fourier_boundary_le_aligned (internalEdgesSub Λ) (fun _ => β) h_ω α_ω
      (fun _ _ => hβ) hh_ω_nn k_ext 0).trans hmono_h,
    (planar_fourier_boundary_le_aligned (internalEdgesSub Λ) (fun _ => β) h_ω α_ω
      (fun _ _ => hβ) hh_ω_nn k_ext (-Real.pi / 2)).trans hmono_h⟩

/-- **Every zero-field XY Gibbs state at `0 < β ≤ betaC d 2 u` (`d ≥ 3`) is `SO(2)`-invariant.** -/
theorem xy_so2_invariant
    (d : ℕ) (hd : 3 ≤ d) (u : Spin 2)
    (β : ℝ) (hβ : 0 < β) (hc : β ≤ betaC d 2 u)
    (μ : Measure (Config d 2)) (hg : IsZeroFieldGibbsState β μ) (hs : IsStationary μ)
    (η : Measure (Config d 2)) (hη : IsZeroFieldGibbsState β η) (φ : ℝ) :
    η.map (rotateConfig (idRot2 φ)) = η := by
  haveI : IsProbabilityMeasure μ := hg.1
  haveI : IsProbabilityMeasure η := hη.1
  obtain ⟨μ₀, _, _, hO₀, huniq₀, _⟩ :=
    (theorem_1_1_continuous_transition d 2 hd (Or.inl rfl) u).2.2.2.2 β hβ.le hc
  have hO : IsOnInvariant μ := (huniq₀ μ hg hs) ▸ hO₀
  haveI : IsProbabilityMeasure (η.map (rotateConfig (idRot2 φ))) :=
    idIsProb_map (idContinuous_rotateConfig (idRot2 φ)).measurable
  refine measure_eq_of_forall_cylinder_integral_eq (η.map (rotateConfig (idRot2 φ))) η fun Δ f hf => ?_
  have hrest_cont : Continuous (Δ.restrict : Config d 2 → (Δ → Spin 2)) :=
    continuous_pi fun x => continuous_apply x.1
  haveI : IsProbabilityMeasure ((η.map (rotateConfig (idRot2 φ))).map Δ.restrict) :=
    idIsProb_map hrest_cont.measurable
  haveI : IsProbabilityMeasure (η.map Δ.restrict) := idIsProb_map hrest_cont.measurable
  rw [← integral_map hrest_cont.measurable.aemeasurable hf.aestronglyMeasurable,
    ← integral_map hrest_cont.measurable.aemeasurable hf.aestronglyMeasurable]
  let charReC : (Δ → ℤ) → C(Δ → Spin 2, ℝ) :=
    fun k => ⟨fun s => (xyFourierChar Δ k s).re, Complex.continuous_re.comp (continuous_xyFourierChar Δ k)⟩
  let charImC : (Δ → ℤ) → C(Δ → Spin 2, ℝ) :=
    fun k => ⟨fun s => (xyFourierChar Δ k s).im, Complex.continuous_im.comp (continuous_xyFourierChar Δ k)⟩
  let S_char : Set C(Δ → Spin 2, ℝ) :=
    {fc | (∃ k, fc = charReC k) ∨ (∃ k, fc = charImC k)}
  have h1_mem : (1 : C(Δ → Spin 2, ℝ)) ∈ Submodule.span ℝ S_char := by
    have heq1 : (1 : C(Δ → Spin 2, ℝ)) = charReC (fun _ => 0) := by
      ext s; simp [charReC, xyFourierChar, idTransHarmPair]
    rw [heq1]; exact Submodule.subset_span (Or.inl ⟨_, rfl⟩)
  have hstar_char : ∀ (k : Δ → ℤ) (s : Δ → Spin 2),
      star (xyFourierChar Δ k s) = xyFourierChar Δ (fun x => -k x) s := by
    intro k s; unfold xyFourierChar
    rw [star_prod]; refine Finset.prod_congr rfl fun x _ => star_idTransHarmPair _ _ _
  have hmul_mem : ∀ g₁ ∈ S_char, ∀ g₂ ∈ S_char, g₁ * g₂ ∈ Submodule.span ℝ S_char := by
    rintro g₁ (⟨k₁, rfl⟩ | ⟨k₁, rfl⟩) g₂ (⟨k₂, rfl⟩ | ⟨k₂, rfl⟩)
    · have hA : charReC (fun x => k₁ x + k₂ x) ∈ Submodule.span ℝ S_char :=
        Submodule.subset_span (Or.inl ⟨_, rfl⟩)
      have hB : charReC (fun x => k₁ x + -k₂ x) ∈ Submodule.span ℝ S_char :=
        Submodule.subset_span (Or.inl ⟨_, rfl⟩)
      convert (Submodule.span ℝ S_char).smul_mem ((2 : ℝ)⁻¹)
        ((Submodule.span ℝ S_char).add_mem hA hB) using 1
      ext s
      change (xyFourierChar Δ k₁ s).re * (xyFourierChar Δ k₂ s).re =
        2⁻¹ * ((xyFourierChar Δ (fun x => k₁ x + k₂ x) s).re +
          (xyFourierChar Δ (fun x => k₁ x + -k₂ x) s).re)
      rw [← xyFourierChar_mul, ← xyFourierChar_mul, ← hstar_char k₂ s]; simp; ring
    · have hA : charImC (fun x => k₁ x + k₂ x) ∈ Submodule.span ℝ S_char :=
        Submodule.subset_span (Or.inr ⟨_, rfl⟩)
      have hB : charImC (fun x => k₁ x + -k₂ x) ∈ Submodule.span ℝ S_char :=
        Submodule.subset_span (Or.inr ⟨_, rfl⟩)
      convert (Submodule.span ℝ S_char).smul_mem ((2 : ℝ)⁻¹)
        ((Submodule.span ℝ S_char).sub_mem hA hB) using 1
      ext s
      change (xyFourierChar Δ k₁ s).re * (xyFourierChar Δ k₂ s).im =
        2⁻¹ * ((xyFourierChar Δ (fun x => k₁ x + k₂ x) s).im -
          (xyFourierChar Δ (fun x => k₁ x + -k₂ x) s).im)
      rw [← xyFourierChar_mul, ← xyFourierChar_mul, ← hstar_char k₂ s]; simp; ring
    · have hA : charImC (fun x => k₁ x + k₂ x) ∈ Submodule.span ℝ S_char :=
        Submodule.subset_span (Or.inr ⟨_, rfl⟩)
      have hB : charImC (fun x => k₁ x + -k₂ x) ∈ Submodule.span ℝ S_char :=
        Submodule.subset_span (Or.inr ⟨_, rfl⟩)
      convert (Submodule.span ℝ S_char).smul_mem ((2 : ℝ)⁻¹)
        ((Submodule.span ℝ S_char).add_mem hA hB) using 1
      ext s
      change (xyFourierChar Δ k₁ s).im * (xyFourierChar Δ k₂ s).re =
        2⁻¹ * ((xyFourierChar Δ (fun x => k₁ x + k₂ x) s).im +
          (xyFourierChar Δ (fun x => k₁ x + -k₂ x) s).im)
      rw [← xyFourierChar_mul, ← xyFourierChar_mul, ← hstar_char k₂ s]; simp; ring
    · have hA : charReC (fun x => k₁ x + -k₂ x) ∈ Submodule.span ℝ S_char :=
        Submodule.subset_span (Or.inl ⟨_, rfl⟩)
      have hB : charReC (fun x => k₁ x + k₂ x) ∈ Submodule.span ℝ S_char :=
        Submodule.subset_span (Or.inl ⟨_, rfl⟩)
      convert (Submodule.span ℝ S_char).smul_mem ((2 : ℝ)⁻¹)
        ((Submodule.span ℝ S_char).sub_mem hA hB) using 1
      ext s
      change (xyFourierChar Δ k₁ s).im * (xyFourierChar Δ k₂ s).im =
        2⁻¹ * ((xyFourierChar Δ (fun x => k₁ x + -k₂ x) s).re -
          (xyFourierChar Δ (fun x => k₁ x + k₂ x) s).re)
      rw [← xyFourierChar_mul, ← xyFourierChar_mul, ← hstar_char k₂ s]; simp; ring
  have hsep : ∀ s₁ s₂ : Δ → Spin 2, s₁ ≠ s₂ → ∃ fc ∈ S_char, fc s₁ ≠ fc s₂ := by
    intro s₁ s₂ hne
    have hnot : ¬ ∀ x : Δ, s₁ x = s₂ x := fun hall => hne (funext hall)
    push_neg at hnot; rcases hnot with ⟨x₀, hx₀⟩
    let k₀ : Δ → ℤ := fun x => if x = x₀ then 1 else 0
    have hval : ∀ s : Δ → Spin 2,
        xyFourierChar Δ k₀ s = ((s x₀ : Vec 2) 0 : ℂ) + ((s x₀ : Vec 2) 1 : ℂ) * Complex.I := by
      intro s; unfold xyFourierChar
      rw [Finset.prod_eq_single x₀]
      · simp [k₀, idTransHarmPair]
      · intro x _ hxx; simp [k₀, hxx, idTransHarmPair]
      · intro h0; exact (h0 (Finset.mem_univ x₀)).elim
    by_cases h0 : (s₁ x₀ : Vec 2) 0 ≠ (s₂ x₀ : Vec 2) 0
    · refine ⟨charReC k₀, Or.inl ⟨k₀, rfl⟩, ?_⟩
      change (xyFourierChar Δ k₀ s₁).re ≠ (xyFourierChar Δ k₀ s₂).re
      rw [hval s₁, hval s₂]; simpa using h0
    · push_neg at h0
      have h1 : (s₁ x₀ : Vec 2) 1 ≠ (s₂ x₀ : Vec 2) 1 := by
        intro h1_eq; apply hx₀; apply Subtype.ext; ext i; fin_cases i <;> [exact h0; exact h1_eq]
      refine ⟨charImC k₀, Or.inr ⟨k₀, rfl⟩, ?_⟩
      change (xyFourierChar Δ k₀ s₁).im ≠ (xyFourierChar Δ k₀ s₂).im
      rw [hval s₁, hval s₂]; simpa using h1
  -- Show every nonzero total charge `∑ k ≠ 0` has ZERO expectation under `η`!
  have hzero_nonzero : ∀ k : Δ → ℤ, (∑ x : Δ, k x) ≠ 0 →
      ∫ ω, (xyFourierChar Δ k (Δ.restrict ω)).re ∂η = 0 ∧
      ∫ ω, (xyFourierChar Δ k (Δ.restrict ω)).im ∂η = 0 := by
    intro k hk_ne
    -- Under `μ` (`IsOnInvariant μ`), rotating by `π / (∑ k)` negates `xyFourierChar Δ k`!
    have hμ_re_zero : ∫ ω, (xyFourierChar Δ k (Δ.restrict ω)).re ∂μ = 0 := by
      let ψ : ℝ := Real.pi / ((∑ x : Δ, k x : ℤ) : ℝ)
      have hcast_ne : ((∑ x : Δ, k x : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hk_ne
      have hmul_pi : ((∑ x : Δ, k x : ℤ) : ℝ) * ψ = Real.pi := mul_div_cancel₀ Real.pi hcast_ne
      have hg_c : Continuous (fun ω : Config d 2 => (xyFourierChar Δ k (Δ.restrict ω)).re) :=
        (charReC k).continuous.comp hrest_cont
      have heq : ∫ ω, (xyFourierChar Δ k (Δ.restrict ω)).re ∂μ =
          ∫ ω, -(xyFourierChar Δ k (Δ.restrict ω)).re ∂μ := by
        conv_lhs => rw [← hO (idRot2 ψ)]
        rw [integral_map (idContinuous_rotateConfig (idRot2 ψ)).measurable.aemeasurable hg_c.aestronglyMeasurable]
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        dsimp only
        have hrot : Δ.restrict (rotateConfig (idRot2 ψ) ω) =
            fun x : Δ => rotateSpin (idRot2 ψ) (ω x.1) := rfl
        rw [hrot, xyFourierChar_rotateSpin, hmul_pi, Real.cos_pi, Real.sin_pi]
        simp
        rfl
      rw [integral_neg] at heq; linarith
    -- Bound `|∫ (xyFourierChar Δ k).re/im ∂η|` by aligned `box L` kernel and send `L → ∞`!
    have hbd_char : ∀ s : Δ → Spin 2, ‖xyFourierChar Δ k s‖ ≤ 1 := by
      intro s; unfold xyFourierChar
      rw [norm_prod]
      refine finset_prod_le_one _ _ (fun _ _ => norm_nonneg _) (fun x _ => ?_)
      choose θ hθ using idCircleSpin_surj (s x)
      rw [← hθ]
      have h0 : (idCircleSpin θ : Vec 2) 0 = 1 * Real.cos θ := by change Real.cos θ = _; ring
      have h1 : (idCircleSpin θ : Vec 2) 1 = 1 * Real.sin θ := by change Real.sin θ = _; ring
      rw [h0, h1, idTransHarmPair_polar, one_pow, Complex.ofReal_one, one_mul]
      have hnorm_cis : ‖(Real.cos ((k x : ℝ) * θ) : ℂ) + (Real.sin ((k x : ℝ) * θ) : ℂ) * Complex.I‖ = 1 := by
        rw [Complex.norm_add_mul_I, Real.sqrt_eq_one]
        exact Real.cos_sq_add_sin_sq _
      rw [hnorm_cis]
    have hsqueeze : ∀ (proj : ℂ → ℝ) (hproj_c : Continuous proj)
        (hproj_le : ∀ z : ℂ, |proj z| ≤ ‖z‖)
        (hker_le : ∀ L : Finset (Site d), Δ ⊆ L → ∀ ω : Config d 2,
          |∫ ω', proj (xyFourierChar Δ k (Δ.restrict ω')) ∂(zeroFieldGibbsKernel β L ω)| ≤
            ∫ ω', (xyFourierChar Δ k (Δ.restrict ω')).re
              ∂(zeroFieldGibbsKernel β L (fun _ => idBasisSpin 0))),
        ∫ ω, proj (xyFourierChar Δ k (Δ.restrict ω)) ∂η = 0 := by
      intro proj hproj_c hproj_le hker_le
      let G : Config d 2 → ℝ := fun ω => proj (xyFourierChar Δ k (Δ.restrict ω))
      have hG_c : Continuous G := hproj_c.comp ((continuous_xyFourierChar Δ k).comp hrest_cont)
      have hG_bd : ∀ ω, |G ω| ≤ 1 := fun ω => (hproj_le _).trans (hbd_char _)
      have hle_zero : |∫ ω, G ω ∂η| ≤ 0 := by
        rw [← hμ_re_zero]
        refine MovingBoxes.transfer hd (Or.inl rfl) u hβ hc hg hs (idBasisSpin 0) Δ
          (charReC k) (charReC k).continuous _ ?_
        intro L hL _
        rw [← integral_zeroFieldGibbsState_kernel β L η hη hG_c.measurable 1 hG_bd]
        have hK_c : Continuous (fun ω : Config d 2 =>
            ∫ ω', G ω' ∂(zeroFieldGibbsKernel β L ω)) :=
          continuous_zeroFieldGibbsKernel_integral β L Δ
            (fun s => proj (xyFourierChar Δ k s))
            (hproj_c.comp (continuous_xyFourierChar Δ k))
        calc |∫ ω, (∫ ω', G ω' ∂(zeroFieldGibbsKernel β L ω)) ∂η|
            ≤ ∫ ω, |∫ ω', G ω' ∂(zeroFieldGibbsKernel β L ω)| ∂η := abs_integral_le_integral_abs
          _ ≤ ∫ _ω, (∫ ω', (xyFourierChar Δ k (Δ.restrict ω')).re
                ∂(zeroFieldGibbsKernel β L (fun _ => idBasisSpin 0))) ∂η :=
              integral_mono
                (hK_c.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
                (integrable_const _)
                (hker_le L hL)
          _ = ∫ ω', (xyFourierChar Δ k (Δ.restrict ω')).re
                ∂(zeroFieldGibbsKernel β L (fun _ => idBasisSpin 0)) := by simp
      exact abs_nonpos_iff.mp hle_zero
    exact ⟨hsqueeze Complex.re Complex.continuous_re Complex.abs_re_le_norm
        (fun L hL ω => (xyFourierChar_kernel_le_aligned hβ.le hL k ω).1),
      hsqueeze Complex.im Complex.continuous_im Complex.abs_im_le_norm
        (fun L hL ω => (xyFourierChar_kernel_le_aligned hβ.le hL k ω).2)⟩
  -- Conclude invariance on `S_char` for ALL `k : Δ → ℤ`!
  refine integral_eq_of_span_separatesPoints
    ((η.map (rotateConfig (idRot2 φ))).map Δ.restrict) (η.map Δ.restrict) S_char
    h1_mem hmul_mem hsep (fun fc hfc => ?_) f hf
  have hrot_char : ∀ (k : Δ → ℤ),
      ∫ ω, (xyFourierChar Δ k (Δ.restrict (rotateConfig (idRot2 φ) ω))).re ∂η =
        ∫ ω, (xyFourierChar Δ k (Δ.restrict ω)).re ∂η ∧
      ∫ ω, (xyFourierChar Δ k (Δ.restrict (rotateConfig (idRot2 φ) ω))).im ∂η =
        ∫ ω, (xyFourierChar Δ k (Δ.restrict ω)).im ∂η := by
    intro k
    have hpt : ∀ ω : Config d 2,
        xyFourierChar Δ k (Δ.restrict (rotateConfig (idRot2 φ) ω)) =
          ((Real.cos (((∑ x : Δ, k x : ℤ) : ℝ) * φ) : ℂ) +
            (Real.sin (((∑ x : Δ, k x : ℤ) : ℝ) * φ) : ℂ) * Complex.I) *
          xyFourierChar Δ k (Δ.restrict ω) :=
      fun ω => xyFourierChar_rotateSpin Δ k φ (Δ.restrict ω)
    by_cases hk0 : (∑ x : Δ, k x) = 0
    · have h1 : ∀ ω : Config d 2,
          xyFourierChar Δ k (Δ.restrict (rotateConfig (idRot2 φ) ω)) =
            xyFourierChar Δ k (Δ.restrict ω) := by
        intro ω; rw [hpt ω, hk0]; simp
      simp [h1]
    · obtain ⟨hre0, him0⟩ := hzero_nonzero k hk0
      set c_re : ℝ := Real.cos (((∑ x : Δ, k x : ℤ) : ℝ) * φ)
      set c_im : ℝ := Real.sin (((∑ x : Δ, k x : ℤ) : ℝ) * φ)
      have hre_c : Integrable (fun ω : Config d 2 => (xyFourierChar Δ k (Δ.restrict ω)).re) η :=
        ((charReC k).continuous.comp hrest_cont).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have him_c : Integrable (fun ω : Config d 2 => (xyFourierChar Δ k (Δ.restrict ω)).im) η :=
        ((charImC k).continuous.comp hrest_cont).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hre_pt : (fun ω : Config d 2 => (xyFourierChar Δ k (Δ.restrict (rotateConfig (idRot2 φ) ω))).re) =
          fun ω => c_re * (xyFourierChar Δ k (Δ.restrict ω)).re -
            c_im * (xyFourierChar Δ k (Δ.restrict ω)).im := by
        funext ω; rw [hpt ω];
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero,
        mul_one, sub_zero, add_zero, zero_add, zero_sub] <;> ring
      have him_pt : (fun ω : Config d 2 => (xyFourierChar Δ k (Δ.restrict (rotateConfig (idRot2 φ) ω))).im) =
          fun ω => c_re * (xyFourierChar Δ k (Δ.restrict ω)).im +
            c_im * (xyFourierChar Δ k (Δ.restrict ω)).re := by
        funext ω; rw [hpt ω];
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero,
        mul_one, sub_zero, add_zero, zero_add, zero_sub] <;> ring
      rw [hre_pt, him_pt, integral_sub (hre_c.const_mul _) (him_c.const_mul _),
        integral_add (him_c.const_mul _) (hre_c.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
        hre0, him0]
      simp
  rcases hfc with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hRe_rest : Continuous (fun x : Config d 2 => (charReC k) (Δ.restrict x)) :=
      (charReC k).continuous.comp hrest_cont
    rw [integral_map hrest_cont.measurable.aemeasurable (charReC k).continuous.aestronglyMeasurable,
      integral_map (idContinuous_rotateConfig (idRot2 φ)).measurable.aemeasurable hRe_rest.aestronglyMeasurable,
      integral_map hrest_cont.measurable.aemeasurable (charReC k).continuous.aestronglyMeasurable]
    exact (hrot_char k).1
  · have hIm_rest : Continuous (fun x : Config d 2 => (charImC k) (Δ.restrict x)) :=
      (charImC k).continuous.comp hrest_cont
    rw [integral_map hrest_cont.measurable.aemeasurable (charImC k).continuous.aestronglyMeasurable,
      integral_map (idContinuous_rotateConfig (idRot2 φ)).measurable.aemeasurable hIm_rest.aestronglyMeasurable,
      integral_map hrest_cont.measurable.aemeasurable (charImC k).continuous.aestronglyMeasurable]
    exact (hrot_char k).2

/-! ### 3. Complete Proof of `TransverseCriterion β μ` for the XY Model (`n = 2`) -/

/-- **Uniqueness from the transverse bound for the 3D+ XY model (`n = 2`)**:
for `d ≥ 3`, `0 < β ≤ betaC d 2 u`, and stationary reference Gibbs state `(μ, hg, hs)`,
every zero-field Gibbs state `η` satisfying `SufficientAxes (TransverseBound β η)` equals `μ`. -/
theorem transverse_criterion_two
    (d : ℕ) (hd : 3 ≤ d) (u : Spin 2)
    (β : ℝ) (hβ : 0 < β) (hc : β ≤ betaC d 2 u)
    (μ : Measure (Config d 2)) (hg : IsZeroFieldGibbsState β μ) (hs : IsStationary μ) :
    TransverseCriterion β μ := by
  intro η hη haxes
  haveI : IsProbabilityMeasure μ := hg.1
  haveI : IsProbabilityMeasure η := hη.1
  obtain ⟨μ₀, _, _, hO₀, huniq₀, _⟩ :=
    (theorem_1_1_continuous_transition d 2 hd (Or.inl rfl) u).2.2.2.2 β hβ.le hc
  have hO : IsOnInvariant μ := (huniq₀ μ hg hs) ▸ hO₀
  have hu₀_ex : ∃ u₀ : Spin 2, TransverseBound β η u₀ := by
    rcases haxes with ⟨_, u₀, hu₀⟩ | ⟨h23, _⟩
    · exact ⟨u₀, hu₀⟩
    · omega
  rcases hu₀_ex with ⟨u₀, hTB⟩
  let e0 : Spin 2 := idBasisSpin 0
  let R := idHouseholderIso u₀ e0
  have hRu₀ : rotateSpin R u₀ = e0 := rotateSpin_idHouseholderIso u₀ e0
  let η' : Measure (Config d 2) := η.map (rotateConfig R)
  have hη'_gibbs : IsZeroFieldGibbsState β η' :=
    idIsZeroFieldGibbsState_map_rotateConfig β η hη R
  haveI : IsProbabilityMeasure η' := hη'_gibbs.1
  have hTB' : TransverseBound β η' e0 := by
    rw [← hRu₀]; exact transverseBound_map_rotateConfig β η u₀ hTB R
  -- Quarter-turn invariance `idRot2 (Real.pi / 2)` gives `∫ (q_x ω)^2 ∂ν = 1 / 2` for both `η'` and `μ`!
  have hsq_half : ∀ (ν : Measure (Config d 2)), IsProbabilityMeasure ν →
      ν.map (rotateConfig (idRot2 (Real.pi / 2))) = ν →
      ∀ x : Site d, ∫ ω, (sqrtComp (ampField e0 ω x)) ^ 2 ∂ν = 1 / 2 := by
    intro ν _ hrot x
    let c0 : Config d 2 → ℝ := fun ω => ((ω x : Vec 2) 0) ^ 2
    let c1 : Config d 2 → ℝ := fun ω => ((ω x : Vec 2) 1) ^ 2
    have hc0_cont : Continuous c0 := by
      have h : (fun ω : Config d 2 => (ω x : Vec 2) 0) = fun ω => spinDot (idBasisSpin 0) (ω x) :=
        funext (fun ω => (spinDot_idBasisSpin 0 (ω x)).symm)
      dsimp only [c0]; simp_rw [← spinDot_idBasisSpin (0 : Fin 2)]
      exact (continuous_spinDot.comp (continuous_const.prodMk (continuous_apply x))).pow 2
    have hc1_cont : Continuous c1 := by
      have h : (fun ω : Config d 2 => (ω x : Vec 2) 1) = fun ω => spinDot (idBasisSpin 1) (ω x) :=
        funext (fun ω => (spinDot_idBasisSpin 1 (ω x)).symm)
      dsimp only [c1]; simp_rw [← spinDot_idBasisSpin (1 : Fin 2)]
      exact (continuous_spinDot.comp (continuous_const.prodMk (continuous_apply x))).pow 2
    have hc0_eq_c1 : ∫ ω, c0 ω ∂ν = ∫ ω, c1 ω ∂ν := by
      conv_lhs => rw [← hrot]
      rw [integral_map (idContinuous_rotateConfig (idRot2 (Real.pi / 2))).measurable.aemeasurable
        hc0_cont.aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      change (Real.cos (Real.pi / 2) * (ω x : Vec 2) 0 -
        Real.sin (Real.pi / 2) * (ω x : Vec 2) 1) ^ 2 = ((ω x : Vec 2) 1) ^ 2
      rw [Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
    have hsum1 : ∀ ω : Config d 2, c0 ω + c1 ω = 1 := by
      intro ω
      have h := EuclideanSpace.norm_sq_eq (ω x : Vec 2)
      rw [mem_sphere_zero_iff_norm.mp (ω x).2, one_pow, Fin.sum_univ_two] at h
      simpa [c0, c1, Real.norm_eq_abs, sq_abs] using h.symm
    have hq_eq_c1 : ∀ ω : Config d 2, (sqrtComp (ampField e0 ω x)) ^ 2 = c1 ω := by
      intro ω
      have h0 : (ampField e0 ω x) ^ 2 = c0 ω := by
        dsimp only [ampField, e0, c0]; rw [sq_abs, spinDot_idBasisSpin]
      have hnn : 0 ≤ 1 - (ampField e0 ω x) ^ 2 := by rw [h0, ← hsum1 ω]; linarith [sq_nonneg ((ω x : Vec 2) 1)]
      unfold sqrtComp
      rw [Real.sq_sqrt hnn, h0, ← hsum1 ω]; ring
    simp_rw [hq_eq_c1]
    have hint_sum : (∫ ω, c0 ω ∂ν) + (∫ ω, c1 ω ∂ν) = 1 := by
      rw [← integral_add
        (hc0_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (hc1_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
      simp_rw [hsum1]; simp
    linarith
  have hη'_rot : η'.map (rotateConfig (idRot2 (Real.pi / 2))) = η' :=
    xy_so2_invariant d hd u β hβ hc μ hg hs η' hη'_gibbs (Real.pi / 2)
  have hμ_rot : μ.map (rotateConfig (idRot2 (Real.pi / 2))) = μ := hO (idRot2 (Real.pi / 2))
  -- Joint `q`-law equality on every finite `Δ` via `integral_eq_of_stoch_le_of_sq_eq`!
  have hq_eq_cyl : ∀ (Δ : Finset (Site d)) (f : (Δ → ℝ) → ℝ), Continuous f →
      ∫ ω, f (fun x : Δ => sqrtComp (ampField e0 ω x.1)) ∂η' =
        ∫ ω, f (fun x : Δ => sqrtComp (ampField e0 ω x.1)) ∂μ := by
    intro Δ f hf
    let qMap : Config d 2 → (Δ → ℝ) := fun ω x => sqrtComp (ampField e0 ω x.1)
    have hqMap_cont : Continuous qMap :=
      continuous_pi fun x =>
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).comp
          ((continuous_apply x.1).comp (idContinuous_ampField e0))
    have hq_mem : ∀ (ω : Config d 2) (x : Δ), 0 ≤ qMap ω x ∧ qMap ω x ≤ 1 := fun ω x =>
      ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (by linarith [sq_nonneg (ampField e0 ω x.1)])⟩
    haveI : IsProbabilityMeasure (η'.map qMap) := idIsProb_map hqMap_cont.measurable
    haveI : IsProbabilityMeasure (μ.map qMap) := idIsProb_map hqMap_cont.measurable
    have hae01 : ∀ (ν : Measure (Config d 2)),
        ∀ᵐ q ∂(ν.map qMap), ∀ x : Δ, 0 ≤ q x ∧ q x ≤ 1 := by
      intro ν
      let S01 : Set (Δ → ℝ) := {q | ∀ x : Δ, 0 ≤ q x ∧ q x ≤ 1}
      have hS01_m : MeasurableSet S01 := by
        have heq : S01 = ⋂ x : Δ, ({q : Δ → ℝ | 0 ≤ q x} ∩ {q : Δ → ℝ | q x ≤ 1}) := by
          ext q; simp [S01]
        rw [heq]
        exact MeasurableSet.iInter fun x =>
          (measurableSet_Ici.preimage (measurable_pi_apply x)).inter
            (measurableSet_Iic.preimage (measurable_pi_apply x))
      rw [ae_iff]
      change (ν.map qMap) S01ᶜ = 0
      rw [Measure.map_apply hqMap_cont.measurable hS01_m.compl]
      have hempty : qMap ⁻¹' S01ᶜ = ∅ := by
        ext ω; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false,
          not_not]
        exact hq_mem ω
      rw [hempty, measure_empty]
    have hcl_int : ∀ (ν : Measure (Config d 2)) [IsProbabilityMeasure ν]
        (g : (Δ → ℝ) → ℝ), Continuous g →
        ∫ q, g (fun x => clamp01 (q x)) ∂(ν.map qMap) = ∫ ω, g (qMap ω) ∂ν := by
      intro ν _ g hg
      have hgc : Continuous (fun q : Δ → ℝ => g (fun x => clamp01 (q x))) :=
        hg.comp (continuous_pi fun x => continuous_clamp01.comp (continuous_apply x))
      obtain ⟨Bg, hBg⟩ := isCompact_univ.exists_bound_of_continuousOn
        (hg.comp (continuous_pi fun x : Δ =>
          (continuous_subtype_val : Continuous (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)).comp
            (continuous_apply x))).continuousOn
      have hgc_int : Integrable (fun q : Δ → ℝ => g (fun x => clamp01 (q x))) (ν.map qMap) :=
        Integrable.of_bound hgc.aestronglyMeasurable Bg (Eventually.of_forall fun q => by
          let qI : Δ → Set.Icc (0 : ℝ) 1 := fun x => ⟨clamp01 (q x), clamp01_nonneg _, clamp01_le_one _⟩
          simpa [qI] using hBg qI (Set.mem_univ _))
      rw [integral_map hqMap_cont.measurable.aemeasurable hgc_int.aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      dsimp only; congr 1; ext x; exact clamp01_eq_of_mem (hq_mem ω x).1 (hq_mem ω x).2
    let fc : (Δ → ℝ) → ℝ := fun q => f (fun x => clamp01 (q x))
    have hfc_cont : Continuous fc :=
      hf.comp (continuous_pi fun x => continuous_clamp01.comp (continuous_apply x))
    rw [← hcl_int η' f hf, ← hcl_int μ f hf]
    refine integral_eq_of_stoch_le_of_sq_eq (η'.map qMap) (μ.map qMap)
      (hae01 η') (hae01 μ)
      (fun g hg_c hg_m => ?_)
      (fun x => ?_)
      fc hfc_cont
    · have h1 : ∫ q, g q ∂(η'.map qMap) = ∫ q, g (fun x => clamp01 (q x)) ∂(η'.map qMap) :=
        integral_congr_ae ((hae01 η').mono fun q hq => by
          congr 1; ext x; exact (clamp01_eq_of_mem (hq x).1 (hq x).2).symm)
      have h2 : ∫ q, g q ∂(μ.map qMap) = ∫ q, g (fun x => clamp01 (q x)) ∂(μ.map qMap) :=
        integral_congr_ae ((hae01 μ).mono fun q hq => by
          congr 1; ext x; exact (clamp01_eq_of_mem (hq x).1 (hq x).2).symm)
      rw [h1, h2, hcl_int η' g hg_c, hcl_int μ g hg_c]
      exact transverse_q_stoch_le d 2 hd (Or.inl rfl) u β hβ hc μ hg hs η' e0 hTB' Δ hg_c hg_m
    · have h1 : ∫ q, (q x) ^ 2 ∂(η'.map qMap) = ∫ q, (clamp01 (q x)) ^ 2 ∂(η'.map qMap) :=
        integral_congr_ae ((hae01 η').mono fun q hq => by
          dsimp only; rw [clamp01_eq_of_mem (hq x).1 (hq x).2])
      have h2 : ∫ q, (q x) ^ 2 ∂(μ.map qMap) = ∫ q, (clamp01 (q x)) ^ 2 ∂(μ.map qMap) :=
        integral_congr_ae ((hae01 μ).mono fun q hq => by
          dsimp only; rw [clamp01_eq_of_mem (hq x).1 (hq x).2])
      let gx : (Δ → ℝ) → ℝ := fun q => (q x) ^ 2
      have hgx_c : Continuous gx := (continuous_apply x).pow 2
      have hcl_gx1 : ∫ q, (clamp01 (q x)) ^ 2 ∂(η'.map qMap) = ∫ ω, (qMap ω x) ^ 2 ∂η' :=
        hcl_int η' gx hgx_c
      have hcl_gx2 : ∫ q, (clamp01 (q x)) ^ 2 ∂(μ.map qMap) = ∫ ω, (qMap ω x) ^ 2 ∂μ :=
        hcl_int μ gx hgx_c
      rw [h1, h2, hcl_gx1, hcl_gx2,
        hsq_half η' inferInstance hη'_rot x.1, hsq_half μ inferInstance hμ_rot x.1]
  -- Deduce `η'.map absCoordField = μ.map absCoordField`
  have habs_eq : η'.map absCoordField = μ.map absCoordField := by
    refine absCoord_measure_eq_of_cylinder η' μ fun Δ F hF => ?_
    let Fq : (Δ → ℝ) → ℝ := fun q =>
      F (fun x a => if a.val = 0 then sqrtComp (q x) else q x)
    have hFq_cont : Continuous Fq :=
      hF.comp (continuous_pi fun x => continuous_pi fun a => by
        by_cases ha : a.val = 0
        · simp only [ha, ↓reduceIte]
          exact (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).comp
            (continuous_apply x)
        · simp only [ha, ↓reduceIte]; exact continuous_apply x)
    have hmatch : ∀ ω : Config d 2,
        Fq (fun x : Δ => sqrtComp (ampField e0 ω x.1)) = F (fun x : Δ => absCoordField ω x.1) := by
      intro ω; dsimp only [Fq]; congr 1; ext x a
      have hnorm := EuclideanSpace.norm_sq_eq (ω x.1 : Vec 2)
      rw [mem_sphere_zero_iff_norm.mp (ω x.1).2, one_pow, Fin.sum_univ_two] at hnorm
      simp only [Real.norm_eq_abs, sq_abs] at hnorm
      have hq_val : sqrtComp (ampField e0 ω x.1) = |(ω x.1 : Vec 2) 1| := by
        dsimp only [sqrtComp, ampField, e0]
        rw [spinDot_idBasisSpin, sq_abs]
        have h1 : 1 - ((ω x.1 : Vec 2) 0) ^ 2 = ((ω x.1 : Vec 2) 1) ^ 2 := by linarith
        rw [h1, Real.sqrt_sq_eq_abs]
      fin_cases a
      · change sqrtComp (sqrtComp (ampField e0 ω x.1)) = |(ω x.1 : Vec 2) 0|
        rw [hq_val]; unfold sqrtComp
        rw [sq_abs]
        have h0 : 1 - ((ω x.1 : Vec 2) 1) ^ 2 = ((ω x.1 : Vec 2) 0) ^ 2 := by linarith
        rw [h0, Real.sqrt_sq_eq_abs]
      · change sqrtComp (ampField e0 ω x.1) = |(ω x.1 : Vec 2) 1|
        exact hq_val
    simpa only [hmatch] using hq_eq_cyl Δ Fq hFq_cont
  -- Reconstruct `η' = μ` via `spin_law_eq_of_absCoord_eq_and_unique_signs`
  have hμ_uniq : ∀ a : Fin 2,
      ∀ᵐ ω ∂μ, HasUniqueSignGibbs β (fun x => |((ω x : Spin 2) : Vec 2) a|) := by
    intro a
    have hreg := id_stationary_regular d 2 hd (Or.inl rfl) u β hβ hc μ hg hs (idBasisSpin a)
    have heq_a : ∀ ω : Config d 2, (fun x => |((ω x : Spin 2) : Vec 2) a|) = ampField (idBasisSpin a) ω := by
      intro ω; ext x; simp [ampField, spinDot_idBasisSpin]
    simpa only [RegularAxis, heq_a] using hreg
  have hη'_uniq : ∀ a : Fin 2,
      ∀ᵐ ω ∂η', HasUniqueSignGibbs β (fun x => |((ω x : Spin 2) : Vec 2) a|) := by
    intro a
    have hμ_reg := id_stationary_regular d 2 hd (Or.inl rfl) u β hβ hc μ hg hs (idBasisSpin a)
    have hproj_a : ampField (d := d) (idBasisSpin a) =
        (fun (r : Site d → Fin 2 → ℝ) (x : Site d) => r x a) ∘ absCoordField := by
      ext ω x; simp [ampField, absCoordField, spinDot_idBasisSpin]
    have hpm : Measurable (fun (r : Site d → Fin 2 → ℝ) (x : Site d) => r x a) :=
      measurable_pi_iff.mpr fun x => (measurable_pi_apply a).comp (measurable_pi_apply x)
    have hamp_eq : η'.map (ampField (idBasisSpin a)) = μ.map (ampField (idBasisSpin a)) := by
      rw [hproj_a, ← Measure.map_map hpm idContinuous_absCoordField.measurable,
        ← Measure.map_map hpm idContinuous_absCoordField.measurable, habs_eq]
    have hη'_reg := id_regularAxis_of_ampField_eq hβ (idBasisSpin a) hμ_reg hamp_eq
    have heq_a : ∀ ω : Config d 2, (fun x => |((ω x : Spin 2) : Vec 2) a|) = ampField (idBasisSpin a) ω := by
      intro ω; ext x; simp [ampField, spinDot_idBasisSpin]
    simpa only [RegularAxis, heq_a] using hη'_reg
  have hη'_eq_μ : η' = μ :=
    spin_law_eq_of_absCoord_eq_and_unique_signs d 2 β hβ η' μ hη'_gibbs hg habs_eq hη'_uniq hμ_uniq
  -- Rotate back by `R.symm`
  calc η = η.map id := Measure.map_id.symm
    _ = η'.map (rotateConfig R.symm) := by
        dsimp only [η']
        rw [Measure.map_map (idContinuous_rotateConfig R.symm).measurable
          (idContinuous_rotateConfig R).measurable]
        congr 1; ext ω : 1; exact (idRotateConfig_symm_comp R ω).symm
    _ = μ.map (rotateConfig R.symm) := by rw [hη'_eq_μ]
    _ = μ := hO R.symm

end XYHeisenberg
