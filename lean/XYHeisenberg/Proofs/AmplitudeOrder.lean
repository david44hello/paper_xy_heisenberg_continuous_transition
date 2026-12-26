-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Defs.Later
public import XYHeisenberg.Proofs.SampleBrackets
public import XYHeisenberg.Proofs.IdentifySpinFactor
public import XYHeisenberg.Proofs.Caps
public import XYHeisenberg.Paper.Section7
import all XYHeisenberg.Proofs.CodingFKG
import all XYHeisenberg.Proofs.IdentifyFKG
import all XYHeisenberg.Proofs.IdentifySpinFactor
import all XYHeisenberg.Proofs.Caps
import all XYHeisenberg.Proofs.WindowOrder
import all XYHeisenberg.Proofs.WindowPin
import all XYHeisenberg.Proofs.WindowModels
import all XYHeisenberg.Proofs.WindowComparison
import all XYHeisenberg.Paper.Section7

/-!
# Amplitude Order for First-Step Finite-Volume Sampling (Proposition 11.2)

Defines the first-coordinate amplitude map `firstAmp` and finite-volume marginal amplitude weight
`firstWeight` for `n ∈ {2, 3}`, and establishes positivity, continuity, domain locality,
2-site log-supermodularity (`CodingFKG.LogSupermodOn`), single-site nested-volume and
lower/upper likelihood-ratio inequalities (by conditioning on spins/angles in `L \ D`, bounding
edge and site means, and integrating the 1D log-derivative), and the resulting sequential quantile
coupling (`CodingFKG.cubeSeqSample`) monotonicity and sandwich bounds.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Classical Finset BigOperators
open scoped ENNReal

namespace XYHeisenberg

namespace Sampling

variable {d n : ℕ}

/-- Single-site quantile-to-amplitude map for the first coordinate (`phi2Clamp` for `n = 2`,
`clamp01` otherwise, in particular for `n = 3`). -/
def firstAmp (n : ℕ) (s : ℝ) : ℝ :=
  if n = 2 then phi2Clamp s else clamp01 s

private lemma firstAmp_def_check (n : ℕ) (s : ℝ) :
    firstAmp n s = if n = 2 then XYHeisenberg.phi2Clamp s else XYHeisenberg.clamp01 s := rfl

lemma continuous_firstAmp (n : ℕ) : Continuous (firstAmp n) := by
  unfold firstAmp
  by_cases hn : n = 2 <;> simp only [hn, ↓reduceIte]
  · exact continuous_phi2Clamp
  · exact continuous_clamp01

lemma monotone_firstAmp (n : ℕ) : Monotone (firstAmp n) := by
  unfold firstAmp
  by_cases hn : n = 2 <;> simp only [hn, ↓reduceIte]
  · exact monotone_phi2Clamp
  · exact monotone_clamp01

lemma firstAmp_mem_Icc (n : ℕ) (s : ℝ) : firstAmp n s ∈ Set.Icc (0 : ℝ) 1 := by
  unfold firstAmp
  by_cases hn : n = 2 <;> simp only [hn, ↓reduceIte]
  · exact phi2Clamp_mem_Icc s
  · exact ⟨clamp01_nonneg s, clamp01_le_one s⟩

/-- Finite-volume marginal weight for the first amplitude sampling step on `D`:
product of the longitudinal Ising partition function in `r_i = firstAmp n (p i)` (with aligned
exterior field when `upper = true`, free otherwise) and the transverse Ising (`n = 2`) or
zero-angle planar (`n = 3`) partition function in `q_i = sqrtComp r_i` (with aligned exterior
field when `upper = false`, free otherwise). -/
def firstWeight (n : ℕ) (β : ℝ) (D : Finset (Site d)) (upper : Bool) (p : Site d → ℝ) : ℝ :=
  let E := internalEdgesSub D
  let r : D → ℝ := fun i => firstAmp n (p i)
  let q : D → ℝ := fun i => sqrtComp (r i)
  let h₁ : D → ℝ :=
    if upper then fun i => β * r i * ((nnNeighbors (i : Site d) \ D).card : ℝ) else 0
  let h₂ : D → ℝ :=
    if !upper then fun i => β * q i * ((nnNeighbors (i : Site d) \ D).card : ℝ) else 0
  isingZ E (fun e => β * edgeValProd r e) h₁ *
    if n = 2 then isingZ E (fun e => β * edgeValProd q e) h₂
    else planarZ E (fun e => β * edgeValProd q e) h₂ 0

/-! ### 1. Amplitude-Coordinate Representation & Basic Properties -/

private def ampBdryCoeff (β : ℝ) (D : Finset (Site d)) (onBdry : Bool) : D → ℝ :=
  if onBdry then fun i => β * ((nnNeighbors (i : Site d) \ D).card : ℝ) else 0

private lemma ampBdryCoeff_nonneg {β : ℝ} (hβ : 0 ≤ β) (D : Finset (Site d))
    (onBdry : Bool) (i : D) :
    0 ≤ ampBdryCoeff β D onBdry i := by
  unfold ampBdryCoeff
  cases onBdry <;> simp only [Bool.false_eq_true, ↓reduceIte, Pi.zero_apply, le_refl]
  exact mul_nonneg hβ (Nat.cast_nonneg _)

private def rawAmpWeight (n : ℕ) (β : ℝ) (D : Finset (Site d)) (upper : Bool) (r : D → ℝ) : ℝ :=
  let E := internalEdgesSub D
  let q : D → ℝ := fun i => sqrtComp (r i)
  let c₁ := ampBdryCoeff β D upper
  let c₂ := ampBdryCoeff β D (!upper)
  isingZ E (fun e => β * edgeValProd r e) (fun i => c₁ i * r i) *
    if n = 2 then isingZ E (fun e => β * edgeValProd q e) (fun i => c₂ i * q i)
    else planarZ E (fun e => β * edgeValProd q e) (fun i => c₂ i * q i) 0

private lemma firstWeight_eq_rawAmpWeight (n : ℕ) (β : ℝ) (D : Finset (Site d))
    (upper : Bool) (p : Site d → ℝ) :
    firstWeight n β D upper p = rawAmpWeight n β D upper (fun i => firstAmp n (p i)) := by
  dsimp only [firstWeight, rawAmpWeight, ampBdryCoeff]
  have h1 : (if upper then fun i : D => β * firstAmp n (p i) *
        ((nnNeighbors (i : Site d) \ D).card : ℝ) else 0) =
      (fun i : D => (if upper then fun j : D => β * ((nnNeighbors (j : Site d) \ D).card : ℝ)
        else 0) i * firstAmp n (p i)) := by
    cases upper <;> ext i <;> simp [mul_right_comm]
  have h2 : (if !upper then fun i : D => β * sqrtComp (firstAmp n (p i)) *
        ((nnNeighbors (i : Site d) \ D).card : ℝ) else 0) =
      (fun i : D => (if !upper then fun j : D => β * ((nnNeighbors (j : Site d) \ D).card : ℝ)
        else 0) i * sqrtComp (firstAmp n (p i))) := by
    cases upper <;> ext i <;> simp [mul_right_comm]
  rw [h1, h2]

private def rawAmpWeightI01 (n : ℕ) (β : ℝ) (D : Finset (Site d)) (upper : Bool)
    (r : D → CapsProof.I01) : ℝ :=
  rawAmpWeight n β D upper (CapsProof.coePi r)

private lemma continuous_rawAmpWeightI01 (n : ℕ) (β : ℝ) (D : Finset (Site d)) (upper : Bool) :
    Continuous (rawAmpWeightI01 n β D upper) := by
  by_cases hn : n = 2
  · have heq : rawAmpWeightI01 n β D upper =
        CapsProof.ampWeight2 D β (ampBdryCoeff β D upper) (ampBdryCoeff β D (!upper)) := by
      ext r; unfold rawAmpWeightI01 rawAmpWeight CapsProof.ampWeight2
      simp only [hn, ↓reduceIte]; rfl
    rw [heq]
    exact CapsProof.continuous_ampWeight2 D β _ _
  · have heq : rawAmpWeightI01 n β D upper =
        CapsProof.ampWeight3 D β (ampBdryCoeff β D upper) (ampBdryCoeff β D (!upper)) 0 := by
      ext r; unfold rawAmpWeightI01 rawAmpWeight CapsProof.ampWeight3
      simp only [hn, ↓reduceIte]; rfl
    rw [heq]
    exact CapsProof.continuous_ampWeight3 D β _ _ 0

/-- Strict positivity of `firstWeight`. -/
theorem firstWeight_pos (n : ℕ) (β : ℝ) (D : Finset (Site d)) (upper : Bool) (p : Site d → ℝ) :
    0 < firstWeight n β D upper p := by
  unfold firstWeight
  refine mul_pos (isingZ_pos _ _ _) ?_
  by_cases hn : n = 2 <;> simp only [hn, ↓reduceIte]
  · exact isingZ_pos _ _ _
  · exact planarZ_pos_all _ _ _ _

/-- Continuity of `firstWeight` in the quantile configuration `p : Site d → ℝ`. -/
theorem continuous_firstWeight (n : ℕ) (β : ℝ) (D : Finset (Site d)) (upper : Bool) :
    Continuous (firstWeight n β D upper) := by
  let toI01 : (Site d → ℝ) → (D → CapsProof.I01) :=
    fun p i => ⟨firstAmp n (p i), firstAmp_mem_Icc n (p i)⟩
  have hto : Continuous toI01 :=
    continuous_pi fun i =>
      ((continuous_firstAmp n).comp (continuous_apply (i : Site d))).subtype_mk _
  have heq : firstWeight n β D upper = fun p => rawAmpWeightI01 n β D upper (toI01 p) := by
    ext p
    exact firstWeight_eq_rawAmpWeight n β D upper p
  rw [heq]
  exact (continuous_rawAmpWeightI01 n β D upper).comp hto

/-- `firstWeight n β D upper` depends only on coordinates in `D`. -/
theorem firstWeight_congr (n : ℕ) (β : ℝ) (D : Finset (Site d)) (upper : Bool)
    {u v : Site d → ℝ} (h : ∀ z ∈ D, u z = v z) :
    firstWeight n β D upper u = firstWeight n β D upper v := by
  rw [firstWeight_eq_rawAmpWeight, firstWeight_eq_rawAmpWeight]
  exact congrArg (rawAmpWeight n β D upper) (funext fun i => congrArg (firstAmp n) (h i.1 i.2))

/-! ### 2. Affine Interior Shrink `[0, 1] → (0, 1)` & 2-Site Log-Supermodularity -/

private def ampSh (m : ℕ) (t : ℝ) : ℝ :=
  (((m : ℝ) + 1) * t + 1) / ((m : ℝ) + 3)

private lemma ampSh_mem_Ioo (m : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ampSh m t ∈ Set.Ioo (0 : ℝ) 1 := by
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hd : (0 : ℝ) < (m : ℝ) + 3 := by linarith
  unfold ampSh
  refine ⟨div_pos (by nlinarith [ht.1]) hd, (div_lt_one hd).mpr (by nlinarith [ht.2])⟩

private lemma ampSh_mem_Icc (m : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ampSh m t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(ampSh_mem_Ioo m ht).1.le, (ampSh_mem_Ioo m ht).2.le⟩

private lemma ampSh_mono (m : ℕ) : Monotone (ampSh m) := by
  intro s t hst
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hd : (0 : ℝ) < (m : ℝ) + 3 := by linarith
  unfold ampSh
  exact div_le_div_of_nonneg_right (by nlinarith) hd.le

private lemma tendsto_ampSh (t : ℝ) :
    Tendsto (fun m : ℕ => ampSh m t) atTop (𝓝 t) := by
  have heq : (fun m : ℕ => ampSh m t) = fun m : ℕ => t + (1 - 2 * t) / ((m : ℝ) + 3) := by
    ext m
    have hd : (m : ℝ) + 3 ≠ 0 := by positivity
    unfold ampSh
    field_simp [hd]
    ring
  rw [heq]
  have hdiv : Tendsto (fun m : ℕ => (1 - 2 * t) / ((m : ℝ) + 3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa using tendsto_const_nhds.add hdiv

private def ampShI01 (m : ℕ) (t : CapsProof.I01) : CapsProof.I01 :=
  ⟨ampSh m t.1, ampSh_mem_Icc m t.2⟩

private lemma tendsto_rawAmpWeight_ampSh (n : ℕ) (β : ℝ) (D : Finset (Site d)) (upper : Bool)
    (r : D → ℝ) (hr : ∀ i, r i ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun m : ℕ => rawAmpWeight n β D upper (fun i => ampSh m (r i)))
      atTop (𝓝 (rawAmpWeight n β D upper r)) := by
  let rI : D → CapsProof.I01 := fun i => ⟨r i, hr i⟩
  have hpi : Tendsto (fun m : ℕ => fun i : D => ampShI01 m (rI i)) atTop (𝓝 rI) :=
    tendsto_pi_nhds.mpr fun i => tendsto_subtype_rng.mpr (tendsto_ampSh (r i))
  have h1 : ∀ m : ℕ, rawAmpWeight n β D upper (fun i => ampSh m (r i)) =
      rawAmpWeightI01 n β D upper (fun i => ampShI01 m (rI i)) :=
    fun _ => congrArg (rawAmpWeight n β D upper) rfl
  have h2 : rawAmpWeight n β D upper r = rawAmpWeightI01 n β D upper rI :=
    congrArg (rawAmpWeight n β D upper) rfl
  simp_rw [h1, h2]
  exact ((continuous_rawAmpWeightI01 n β D upper).tendsto rI).comp hpi

private lemma isLogSupermodOnCube_rawAmpWeight {n : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (D : Finset (Site d)) (upper : Bool) :
    IsLogSupermodOnCube (rawAmpWeight n β D upper) := by
  let E := internalEdgesSub D
  let K : Sym2 D → ℝ := fun _ => β
  have hK : ∀ e ∈ E, 0 ≤ K e := fun _ _ => hβ
  have hc₁ : ∀ i : D, 0 ≤ ampBdryCoeff β D upper i := ampBdryCoeff_nonneg hβ D upper
  have hc₂ : ∀ i : D, 0 ≤ ampBdryCoeff β D (!upper) i := ampBdryCoeff_nonneg hβ D (!upper)
  have hL : IsLogSupermodOnCube
      (fun x : D → ℝ => isingZ E (fun e => K e * edgeValProd x e)
        (fun i => ampBdryCoeff β D upper i * x i)) :=
    isLogSupermodOnCube_isingZ_id E K (ampBdryCoeff β D upper) hK hc₁
  have hT : IsLogSupermodOnCube
      (fun x : D → ℝ =>
        if n = 2 then
          isingZ E (fun e => K e * edgeValProd (fun v => sqrtComp (x v)) e)
            (fun i => ampBdryCoeff β D (!upper) i * sqrtComp (x i))
        else
          planarZ E (fun e => K e * edgeValProd (fun v => sqrtComp (x v)) e)
            (fun i => ampBdryCoeff β D (!upper) i * sqrtComp (x i)) 0) := by
    by_cases hn : n = 2 <;> simp only [hn, ↓reduceIte]
    · exact isLogSupermodOnCube_isingZ_sqrt E K (ampBdryCoeff β D (!upper)) hK hc₂
    · exact isLogSupermodOnCube_planarZ_sqrt E K (ampBdryCoeff β D (!upper)) hK hc₂
  refine ⟨fun x hx => mul_pos (hL.1 x hx) (hT.1 x hx),
    fun i {x y} hx hy hxy {a b} ha hb hab => ?_⟩
  have h1 := hL.2 i hx hy hxy ha hb hab
  have h2 := hT.2 i hx hy hxy ha hb hab
  have hya : Function.update y i a ∈ OpenCube D := fun v => by
    by_cases hv : v = i <;> [simpa [hv] using ha; simpa [hv] using hy v]
  have hxb : Function.update x i b ∈ OpenCube D := fun v => by
    by_cases hv : v = i <;> [simpa [hv] using hb; simpa [hv] using hx v]
  have hyb : Function.update y i b ∈ OpenCube D := fun v => by
    by_cases hv : v = i <;> [simpa [hv] using hb; simpa [hv] using hy v]
  have hxa : Function.update x i a ∈ OpenCube D := fun v => by
    by_cases hv : v = i <;> [simpa [hv] using ha; simpa [hv] using hx v]
  unfold rawAmpWeight
  dsimp only [E, K] at h1 h2 ⊢
  rw [mul_mul_mul_comm, mul_mul_mul_comm _ _ (isingZ _ _ (fun v => _ * Function.update x i a v))]
  exact mul_le_mul h1 h2
    (mul_nonneg (hT.1 _ hxb).le (hT.1 _ hya).le)
    (mul_nonneg (hL.1 _ hyb).le (hL.1 _ hxa).le)

/-- Pairwise 2-site log-supermodularity of `firstWeight n β D upper` on `D`. -/
theorem firstWeight_logSupermodOn {n : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (D : Finset (Site d)) (upper : Bool) (u₀ : Site d → ℝ) :
    CodingFKG.LogSupermodOn D (firstWeight n β D upper) u₀ := by
  intro u _ _ x hx y hy hxy s₁ s₂ t₁ t₂ _ _ _ _ hs ht
  let ix : D := ⟨x, hx⟩
  let iy : D := ⟨y, hy⟩
  have hixy : ix ≠ iy := fun h => hxy (congrArg Subtype.val h)
  let r₀ : D → ℝ := fun i => firstAmp n (u i)
  have hr₀ : ∀ i : D, r₀ i ∈ Set.Icc (0 : ℝ) 1 := fun i => firstAmp_mem_Icc n (u i)
  let a := firstAmp n s₁
  let b := firstAmp n s₂
  let c := firstAmp n t₁
  let g := firstAmp n t₂
  have ha : a ∈ Set.Icc (0 : ℝ) 1 := firstAmp_mem_Icc n s₁
  have hb : b ∈ Set.Icc (0 : ℝ) 1 := firstAmp_mem_Icc n s₂
  have hc : c ∈ Set.Icc (0 : ℝ) 1 := firstAmp_mem_Icc n t₁
  have hg : g ∈ Set.Icc (0 : ℝ) 1 := firstAmp_mem_Icc n t₂
  have hab : a ≤ b := monotone_firstAmp n hs
  have hcg : c ≤ g := monotone_firstAmp n ht
  have hrew : ∀ (s t : ℝ),
      firstWeight n β D upper (Function.update (Function.update u x s) y t) =
        rawAmpWeight n β D upper
          (Function.update (Function.update r₀ ix (firstAmp n s)) iy (firstAmp n t)) := by
    intro s t
    rw [firstWeight_eq_rawAmpWeight]
    refine congrArg (rawAmpWeight n β D upper) (funext fun i => ?_)
    by_cases hiy : i = iy
    · subst hiy; simp [iy]
    · have hiy' : (i : Site d) ≠ y := fun h => hiy (Subtype.ext h)
      by_cases hix : i = ix
      · subst hix; simp [ix, hiy, hiy']
      · have hix' : (i : Site d) ≠ x := fun h => hix (Subtype.ext h)
        simp [r₀, hiy, hiy', hix, hix']
  rw [hrew s₁ t₂, hrew s₂ t₁, hrew s₁ t₁, hrew s₂ t₂]
  change rawAmpWeight n β D upper (Function.update (Function.update r₀ ix a) iy g) *
      rawAmpWeight n β D upper (Function.update (Function.update r₀ ix b) iy c) ≤
    rawAmpWeight n β D upper (Function.update (Function.update r₀ ix a) iy c) *
      rawAmpWeight n β D upper (Function.update (Function.update r₀ ix b) iy g)
  have hmem_upd : ∀ (s t : ℝ), s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
      ∀ i : D, Function.update (Function.update r₀ ix s) iy t i ∈ Set.Icc (0 : ℝ) 1 := by
    intro s t hsI htI i
    by_cases h1 : i = iy
    · subst h1; simpa using htI
    · rw [Function.update_of_ne h1]
      by_cases h2 : i = ix
      · subst h2; simpa using hsI
      · rw [Function.update_of_ne h2]; exact hr₀ i
  have hlsm := isLogSupermodOnCube_rawAmpWeight (n := n) hβ D upper
  have hstep : ∀ m : ℕ,
      rawAmpWeight n β D upper
          (fun i => ampSh m (Function.update (Function.update r₀ ix a) iy g i)) *
        rawAmpWeight n β D upper
          (fun i => ampSh m (Function.update (Function.update r₀ ix b) iy c i)) ≤
      rawAmpWeight n β D upper
          (fun i => ampSh m (Function.update (Function.update r₀ ix a) iy c i)) *
        rawAmpWeight n β D upper
          (fun i => ampSh m (Function.update (Function.update r₀ ix b) iy g i)) := by
    intro m
    let rm : D → ℝ := fun i => ampSh m (r₀ i)
    have hrm : rm ∈ OpenCube D := fun i => ampSh_mem_Ioo m (hr₀ i)
    let xm : D → ℝ := Function.update rm iy (ampSh m c)
    let ym : D → ℝ := Function.update rm iy (ampSh m g)
    have hxm : xm ∈ OpenCube D := fun i => by
      by_cases h : i = iy
      · subst h; simpa [xm] using ampSh_mem_Ioo m hc
      · simpa [xm, h] using hrm i
    have hym : ym ∈ OpenCube D := fun i => by
      by_cases h : i = iy
      · subst h; simpa [ym] using ampSh_mem_Ioo m hg
      · simpa [ym, h] using hrm i
    have hxym : xm ≤ ym := fun i => by
      by_cases h : i = iy
      · subst h; simpa [xm, ym] using ampSh_mono m hcg
      · simp [xm, ym, h]
    have hineq := hlsm.2 ix hxm hym hxym
      (ampSh_mem_Ioo m ha) (ampSh_mem_Ioo m hb) (ampSh_mono m hab)
    have hmap : ∀ (s t : ℝ),
        (fun i : D => ampSh m (Function.update (Function.update r₀ ix s) iy t i)) =
          Function.update (Function.update rm iy (ampSh m t)) ix (ampSh m s) := by
      intro s t; ext i
      rw [Function.update_comm hixy.symm]
      by_cases h1 : i = iy
      · subst h1; simp
      · by_cases h2 : i = ix
        · subst h2; simp [h1]
        · simp [rm, h1, h2]
    rw [hmap a g, hmap b c, hmap a c, hmap b g]
    simpa only [xm, ym, mul_comm] using hineq
  exact le_of_tendsto_of_tendsto
    ((tendsto_rawAmpWeight_ampSh n β D upper _ (hmem_upd a g ha hg)).mul
      (tendsto_rawAmpWeight_ampSh n β D upper _ (hmem_upd b c hb hc)))
    ((tendsto_rawAmpWeight_ampSh n β D upper _ (hmem_upd a c ha hc)).mul
      (tendsto_rawAmpWeight_ampSh n β D upper _ (hmem_upd b g hb hg)))
    (Eventually.of_forall hstep)

/-- `CodingFKG.LogSupermodOn` wrapper taking `CodingFKG.InUnitBoxOn D u₀`. -/
lemma firstWeight_lattice {n : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (D : Finset (Site d)) (upper : Bool) (u₀ : Site d → ℝ)
    (_ : CodingFKG.InUnitBoxOn D u₀) :
    CodingFKG.LogSupermodOn D (firstWeight n β D upper) u₀ :=
  firstWeight_logSupermodOn hβ D upper u₀

/-! ### 3. 1D Log-Derivative Ratio Helper & Subvolume Configuration Splitting -/

private lemma ratio_le_of_log_deriv_le {W₁ W₂ : ℝ → ℝ} {d₁ d₂ : ℝ → ℝ} {a b : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hab : a ≤ b)
    (hpos₁ : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < W₁ s)
    (hpos₂ : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < W₂ s)
    (hd₁ : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun t => Real.log (W₁ t)) (d₁ s) s)
    (hd₂ : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun t => Real.log (W₂ t)) (d₂ s) s)
    (hle : ∀ s ∈ Set.Ioo (0 : ℝ) 1, d₁ s ≤ d₂ s) :
    W₁ b * W₂ a ≤ W₁ a * W₂ b := by
  let φ : ℝ → ℝ := fun s => Real.log (W₂ s) - Real.log (W₁ s)
  have hIcc : Set.Icc a b ⊆ Set.Ioo (0 : ℝ) 1 := fun s hs =>
    ⟨lt_of_lt_of_le ha.1 hs.1, lt_of_le_of_lt hs.2 hb.2⟩
  have hφ_d : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ (d₂ s - d₁ s) s :=
    fun s hs => (hd₂ s hs).sub (hd₁ s hs)
  have hφ_mono : MonotoneOn φ (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact fun s hs => (hφ_d s (hIcc hs)).continuousAt.continuousWithinAt
    · exact fun s hs => (hφ_d s (hIcc (interior_subset hs))).differentiableAt.differentiableWithinAt
    · intro s hs
      have hsIoo := hIcc (interior_subset hs)
      rw [(hφ_d s hsIoo).deriv]
      exact sub_nonneg.mpr (hle s hsIoo)
  have hφ_le := hφ_mono (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  dsimp only [φ] at hφ_le
  have h1a := hpos₁ a ha
  have h1b := hpos₁ b hb
  have h2a := hpos₂ a ha
  have h2b := hpos₂ b hb
  refine (Real.log_le_log_iff (mul_pos h1b h2a) (mul_pos h1a h2b)).mp ?_
  rw [Real.log_mul h1b.ne' h2a.ne', Real.log_mul h1a.ne' h2b.ne']
  linarith

private abbrev OutSites {d : ℕ} (D L : Finset (Site d)) : Type :=
  {v : ↥L // v.1 ∉ D}

private def splitSubFun {α : Type*} {D L : Finset (Site d)} (_hDL : D ⊆ L)
    (p : (D → α) × (OutSites D L → α)) (v : L) : α :=
  if hvD : v.1 ∈ D then p.1 ⟨v.1, hvD⟩ else p.2 ⟨v, hvD⟩

private def splitSubEquiv {α : Type*} {D L : Finset (Site d)} (hDL : D ⊆ L) :
    ((D → α) × (OutSites D L → α)) ≃ (L → α) where
  toFun := splitSubFun hDL
  invFun f := (fun u => f ⟨u.1, hDL u.2⟩, fun w => f w.1)
  left_inv := fun ⟨f₁, f₂⟩ => Prod.ext
    (funext fun u => by simp [splitSubFun, u.2])
    (funext fun w => by simp [splitSubFun, w.2])
  right_inv := fun f => funext fun v => by
    by_cases hv : v.1 ∈ D <;> simp [splitSubFun, hv]

private lemma continuous_splitSubFun {α : Type*} [TopologicalSpace α]
    {D L : Finset (Site d)} (hDL : D ⊆ L) :
    Continuous (splitSubFun (α := α) hDL) := by
  refine continuous_pi fun v => ?_
  by_cases hvD : v.1 ∈ D
  · simp only [splitSubFun, hvD, ↓reduceDIte]
    exact (continuous_apply (⟨v.1, hvD⟩ : D)).comp continuous_fst
  · simp only [splitSubFun, hvD, ↓reduceDIte]
    exact (continuous_apply (⟨v, hvD⟩ : OutSites D L)).comp continuous_snd

private lemma map_splitAngle_eq {D L : Finset (Site d)} (hDL : D ⊆ L) :
    ((angleProdMeasure D).prod (angleProdMeasure (OutSites D L))).map
      (splitSubFun hDL) = angleProdMeasure L := by
  symm
  unfold angleProdMeasure
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (continuous_splitSubFun hDL).measurable (MeasurableSet.univ_pi hs)]
  have hpre : splitSubFun hDL ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun u : D => s ⟨u.1, hDL u.2⟩) ×ˢ
        (Set.univ.pi fun y : OutSites D L => s y.1) := by
    ext ⟨θ, φ⟩
    simp only [splitSubFun, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies,
      Set.mem_prod]
    refine ⟨fun h => ⟨fun u => ?_, fun y => ?_⟩, fun ⟨h1, h2⟩ v => ?_⟩
    · simpa [u.2] using h ⟨u.1, hDL u.2⟩
    · simpa [y.2] using h y.1
    · by_cases hvD : v.1 ∈ D
      · simp only [hvD, ↓reduceDIte]
        have hEq : s ⟨v.1, hDL hvD⟩ = s v := congrArg s (Subtype.ext rfl)
        rw [← hEq]; exact h1 ⟨v.1, hvD⟩
      · simp only [hvD, ↓reduceDIte]; exact h2 ⟨v, hvD⟩
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v : L => v.1 ∈ D)]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine Finset.prod_bij (fun (u : D) _ => (⟨u.1, hDL u.2⟩ : L)) ?_ ?_ ?_ ?_
    · intro u _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩
    · intro u₁ _ u₂ _ h
      exact Subtype.ext (congrArg (Subtype.val : L → Site d) h)
    · intro v hv
      exact ⟨⟨v.1, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩
    · intro _ _; rfl
  · refine Finset.prod_bij (fun (y : OutSites D L) _ => y.1) ?_ ?_ ?_ ?_
    · intro y _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩
    · intro y₁ _ y₂ _ h; exact Subtype.ext h
    · intro v hv
      exact ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl

/-! ### 4. Free-Boundary Subvolume Comparisons via Embedded Couplings on `L` -/

private def embSubEdge {D L : Finset (Site d)} (hDL : D ⊆ L) : Sym2 D → Sym2 L :=
  Sym2.map (fun u : D => ⟨u.1, hDL u.2⟩)

private lemma embSubEdge_injective {D L : Finset (Site d)} (hDL : D ⊆ L) :
    Function.Injective (embSubEdge hDL) :=
  Sym2.map.injective fun _ _ h => Subtype.ext (congrArg (Subtype.val : L → Site d) h)

private lemma embSubEdge_image_subset {D L : Finset (Site d)} (hDL : D ⊆ L) :
    (internalEdgesSub D).image (embSubEdge hDL) ⊆ internalEdgesSub L := by
  intro e he
  rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
  unfold internalEdgesSub at he₀ ⊢
  rcases Finset.mem_image.mp he₀ with ⟨⟨u, v⟩, hp, rfl⟩
  have hint := (Finset.mem_filter.mp hp).2
  rcases Finset.mem_filter.mp hint with ⟨htouch, hall⟩
  refine Finset.mem_image.mpr ⟨(⟨u.1, hDL u.2⟩, ⟨v.1, hDL v.2⟩), ?_, rfl⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩, ?_⟩
  exact Finset.mem_filter.mpr
    ⟨CapsProof.touchingEdges_subset_of_subset hDL htouch, fun w hw => hDL (hall w hw)⟩

private def embSubCoupling (β : ℝ) {D L : Finset (Site d)} (hDL : D ⊆ L) (e : Sym2 L) : ℝ :=
  if e ∈ (internalEdgesSub D).image (embSubEdge hDL) then β else 0

private lemma isingZ_embSubCoupling_eq (β : ℝ) {D L : Finset (Site d)} (hDL : D ⊆ L)
    (g : ℝ → ℝ) (z : L → ℝ) :
    isingZ (internalEdgesSub L)
      (fun e => embSubCoupling β hDL e * edgeValProd (fun v => g (z v)) e) 0 =
    (Fintype.card (OutSites D L → Bool) : ℝ) *
      isingZ (internalEdgesSub D)
        (fun e₀ => β * edgeValProd (fun u : D => g (z ⟨u.1, hDL u.2⟩)) e₀) 0 := by
  have hE : ∀ (σ : D → Bool) (τ : OutSites D L → Bool),
      isingEnergy (internalEdgesSub L)
        (fun e => embSubCoupling β hDL e * edgeValProd (fun v => g (z v)) e) 0
        (splitSubFun hDL (σ, τ)) =
      isingEnergy (internalEdgesSub D)
        (fun e₀ => β * edgeValProd (fun u : D => g (z ⟨u.1, hDL u.2⟩)) e₀) 0 σ := by
    intro σ τ
    unfold isingEnergy embSubCoupling
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    let Im := (internalEdgesSub D).image (embSubEdge hDL)
    rw [← Finset.sum_filter_add_sum_filter_not (internalEdgesSub L) (fun e => e ∈ Im)]
    have h0 : ∑ e ∈ (internalEdgesSub L).filter (fun e => e ∉ Im),
        (if e ∈ Im then β else 0) * edgeValProd (fun v => g (z v)) e *
          edgeSpin (splitSubFun hDL (σ, τ)) e = 0 :=
      Finset.sum_eq_zero fun e he => by simp [(Finset.mem_filter.mp he).2]
    rw [h0, add_zero]
    have hfilt : (internalEdgesSub L).filter (fun e => e ∈ Im) = Im := by
      ext e
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun h => embSubEdge_image_subset hDL h
    rw [hfilt, Finset.sum_image (fun _ _ _ _ h => embSubEdge_injective hDL h)]
    refine Finset.sum_congr rfl fun e₀ he₀ => ?_
    simp only [Finset.mem_image_of_mem _ he₀, ↓reduceIte]
    refine Sym2.ind (fun u v => ?_) e₀
    simp [embSubEdge, edgeValProd, edgeSpin, Sym2.map_mk, Sym2.lift_mk, splitSubFun, u.2, v.2]
  unfold isingZ
  rw [← Equiv.sum_comp (splitSubEquiv hDL)]
  change ∑ p : (D → Bool) × (OutSites D L → Bool),
      isingWeight _ _ 0 (splitSubFun hDL p) = _
  rw [Fintype.sum_prod_type_right]
  have hterm : ∀ τ : OutSites D L → Bool,
      (∑ σ : D → Bool,
        isingWeight (internalEdgesSub L)
          (fun e => embSubCoupling β hDL e * edgeValProd (fun v => g (z v)) e) 0
          (splitSubFun hDL (σ, τ))) =
      ∑ σ : D → Bool,
        isingWeight (internalEdgesSub D)
          (fun e₀ => β * edgeValProd (fun u : D => g (z ⟨u.1, hDL u.2⟩)) e₀) 0 σ :=
    fun τ => Finset.sum_congr rfl fun σ _ => by simp only [isingWeight, hE σ τ]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma planarZ_embSubCoupling_eq (β : ℝ) {D L : Finset (Site d)} (hDL : D ⊆ L)
    (g : ℝ → ℝ) (z : L → ℝ) :
    planarZ (internalEdgesSub L)
      (fun e => embSubCoupling β hDL e * edgeValProd (fun v => g (z v)) e) 0 0 =
    planarZ (internalEdgesSub D)
      (fun e₀ => β * edgeValProd (fun u : D => g (z ⟨u.1, hDL u.2⟩)) e₀) 0 0 := by
  have hE : ∀ (θ : D → ℝ) (φ : OutSites D L → ℝ),
      planarEnergy (internalEdgesSub L)
        (fun e => embSubCoupling β hDL e * edgeValProd (fun v => g (z v)) e) 0 0
        (splitSubFun hDL (θ, φ)) =
      planarEnergy (internalEdgesSub D)
        (fun e₀ => β * edgeValProd (fun u : D => g (z ⟨u.1, hDL u.2⟩)) e₀) 0 0 θ := by
    intro θ φ
    unfold planarEnergy embSubCoupling
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    let Im := (internalEdgesSub D).image (embSubEdge hDL)
    rw [← Finset.sum_filter_add_sum_filter_not (internalEdgesSub L) (fun e => e ∈ Im)]
    have h0 : ∑ e ∈ (internalEdgesSub L).filter (fun e => e ∉ Im),
        (if e ∈ Im then β else 0) * edgeValProd (fun v => g (z v)) e *
          edgeCos (splitSubFun hDL (θ, φ)) e = 0 :=
      Finset.sum_eq_zero fun e he => by simp [(Finset.mem_filter.mp he).2]
    rw [h0, add_zero]
    have hfilt : (internalEdgesSub L).filter (fun e => e ∈ Im) = Im := by
      ext e
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun h => embSubEdge_image_subset hDL h
    rw [hfilt, Finset.sum_image (fun _ _ _ _ h => embSubEdge_injective hDL h)]
    refine Finset.sum_congr rfl fun e₀ he₀ => ?_
    simp only [Finset.mem_image_of_mem _ he₀, ↓reduceIte]
    refine Sym2.ind (fun u v => ?_) e₀
    simp [embSubEdge, edgeValProd, edgeCos, Sym2.map_mk, Sym2.lift_mk, splitSubFun, u.2, v.2]
  unfold planarZ
  let J_emb : Sym2 L → ℝ :=
    fun e => embSubCoupling β hDL e * edgeValProd (fun v => g (z v)) e
  have hcont : Continuous (fun ψ : L → ℝ => Real.exp (planarEnergy (internalEdgesSub L) J_emb 0 0 ψ)) :=
    Real.continuous_exp.comp (CapsProof.continuous_planarEnergy_full _ _ _ _)
  let B : ℝ := (∑ e ∈ internalEdgesSub L, |J_emb e|) + ∑ v : L, |(0 : L → ℝ) v|
  have hint_prod : Integrable
      (fun p : (D → ℝ) × (OutSites D L → ℝ) =>
        Real.exp (planarEnergy (internalEdgesSub L) J_emb 0 0 (splitSubFun hDL p)))
      ((angleProdMeasure D).prod (angleProdMeasure (OutSites D L))) :=
    Integrable.of_bound (hcont.comp (continuous_splitSubFun hDL)).aestronglyMeasurable
      (Real.exp B)
      (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr
          ((le_abs_self _).trans (CapsProof.abs_planarEnergy_full_le _ _ _ _ _)))
  rw [← map_splitAngle_eq hDL,
    integral_map (continuous_splitSubFun hDL).measurable.aemeasurable
      (by rw [map_splitAngle_eq hDL]; exact hcont.aestronglyMeasurable),
    integral_prod_symm _ hint_prod]
  have hslice : ∀ φ : OutSites D L → ℝ,
      (∫ θ : D → ℝ,
        Real.exp (planarEnergy (internalEdgesSub L) J_emb 0 0 (splitSubFun hDL (θ, φ)))
          ∂(angleProdMeasure D)) =
      ∫ θ : D → ℝ,
        Real.exp (planarEnergy (internalEdgesSub D)
          (fun e₀ => β * edgeValProd (fun u : D => g (z ⟨u.1, hDL u.2⟩)) e₀) 0 0 θ)
          ∂(angleProdMeasure D) :=
    fun φ => integral_congr_ae (Eventually.of_forall fun θ => by dsimp only [J_emb]; rw [hE θ φ])
  simp_rw [hslice, integral_const, probReal_univ, one_smul]

private lemma ising_emb_sum_le {D L : Finset (Site d)} (hDL : D ⊆ L)
    {β : ℝ} (hβ : 0 ≤ β) (h_L : L → ℝ) (hh : ∀ v, 0 ≤ h_L v)
    (g : ℝ → ℝ) (hg_nn : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ g t)
    (i : L) (z : L → ℝ) (hz : z ∈ OpenCube L) :
    let E_L := internalEdgesSub L
    let K_emb := embSubCoupling β hDL
    let J_emb : Sym2 L → ℝ := fun e => K_emb e * edgeValProd (fun v => g (z v)) e
    let J_L : Sym2 L → ℝ := fun e => β * edgeValProd (fun v => g (z v)) e
    let hz_L : L → ℝ := fun v => h_L v * g (z v)
    (∑ e ∈ E_L, K_emb e * incEdgeFactor g i z e *
        isingExpect E_L J_emb 0 (fun σ => edgeSpin σ e)) +
      (0 : L → ℝ) i * isingExpect E_L J_emb 0 (fun σ => isingSpin (σ i)) ≤
    (∑ e ∈ E_L, β * incEdgeFactor g i z e *
        isingExpect E_L J_L hz_L (fun σ => edgeSpin σ e)) +
      h_L i * isingExpect E_L J_L hz_L (fun σ => isingSpin (σ i)) := by
  intro E_L K_emb J_emb J_L hz_L
  have hK_nn : ∀ e : Sym2 L, 0 ≤ K_emb e := fun e => by
    unfold K_emb embSubCoupling; split_ifs <;> [exact hβ; exact le_rfl]
  have hK_le : ∀ e : Sym2 L, K_emb e ≤ β := fun e => by
    unfold K_emb embSubCoupling; split_ifs <;> [exact le_rfl; exact hβ]
  have hgv : ∀ v : L, 0 ≤ g (z v) := fun v => hg_nn (z v) (hz v)
  have hJ_emb_nn : ∀ e ∈ E_L, 0 ≤ J_emb e := fun e _ =>
    mul_nonneg (hK_nn e) (Sym2.ind (fun u w => mul_nonneg (hgv u) (hgv w)) e)
  have hJ_le : ∀ e ∈ E_L, J_emb e ≤ J_L e := fun e _ =>
    mul_le_mul_of_nonneg_right (hK_le e) (Sym2.ind (fun u w => mul_nonneg (hgv u) (hgv w)) e)
  have hJ_L_nn : ∀ e ∈ E_L, 0 ≤ J_L e := fun e he => (hJ_emb_nn e he).trans (hJ_le e he)
  have hhz_nn : ∀ v : L, 0 ≤ hz_L v := fun v => mul_nonneg (hh v) (hgv v)
  refine add_le_add (Finset.sum_le_sum fun e he => ?_) ?_
  · have hinc_nn : 0 ≤ incEdgeFactor g i z e :=
      Sym2.ind (fun u w => add_nonneg
        (by split_ifs <;> [exact hgv w; exact le_rfl])
        (by split_ifs <;> [exact hgv u; exact le_rfl])) e
    have hcoeff_nn : 0 ≤ K_emb e * incEdgeFactor g i z e := mul_nonneg (hK_nn e) hinc_nn
    have hcoeff_le : K_emb e * incEdgeFactor g i z e ≤ β * incEdgeFactor g i z e :=
      mul_le_mul_of_nonneg_right (hK_le e) hinc_nn
    obtain ⟨A, hA⟩ : ∃ A : Finset L, (fun σ : L → Bool => edgeSpin σ e) = spinProd A := by
      refine Sym2.ind (fun u w => ?_) e
      by_cases huw : u = w
      · subst huw; refine ⟨∅, funext fun σ => ?_⟩; simp [edgeSpin_mk, isingSpin_mul_self, spinProd]
      · refine ⟨{u, w}, funext fun σ => ?_⟩
        rw [edgeSpin_eq_spinProd, ite_eq_right_iff.mpr (fun h0 => (huw h0).elim)]
    rw [hA]
    exact mul_le_mul hcoeff_le
      (ising_mono_coupling_field E_L J_emb J_L 0 hz_L hJ_emb_nn hJ_le (fun _ => le_rfl) hhz_nn A)
      (ising_griffiths_first E_L J_emb 0 hJ_emb_nn (fun _ => le_rfl) A)
      (hcoeff_nn.trans hcoeff_le)
  · simp only [Pi.zero_apply, zero_mul]
    have hsp : (fun σ : L → Bool => isingSpin (σ i)) = spinProd {i} := by ext σ; simp [spinProd]
    rw [hsp]
    exact mul_nonneg (hh i) (ising_griffiths_first E_L J_L hz_L hJ_L_nn hhz_nn {i})

private lemma planar_emb_sum_le {D L : Finset (Site d)} (hDL : D ⊆ L)
    {β : ℝ} (hβ : 0 ≤ β) (h_L : L → ℝ) (hh : ∀ v, 0 ≤ h_L v)
    (g : ℝ → ℝ) (hg_nn : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ g t)
    (i : L) (z : L → ℝ) (hz : z ∈ OpenCube L) :
    let E_L := internalEdgesSub L
    let K_emb := embSubCoupling β hDL
    let J_emb : Sym2 L → ℝ := fun e => K_emb e * edgeValProd (fun v => g (z v)) e
    let J_L : Sym2 L → ℝ := fun e => β * edgeValProd (fun v => g (z v)) e
    let hz_L : L → ℝ := fun v => h_L v * g (z v)
    (∑ e ∈ E_L, K_emb e * incEdgeFactor g i z e *
        planarExpect E_L J_emb 0 0 (fun θ => edgeCos θ e)) +
      (0 : L → ℝ) i * planarExpect E_L J_emb 0 0 (fun θ => Real.cos (θ i)) ≤
    (∑ e ∈ E_L, β * incEdgeFactor g i z e *
        planarExpect E_L J_L hz_L 0 (fun θ => edgeCos θ e)) +
      h_L i * planarExpect E_L J_L hz_L 0 (fun θ => Real.cos (θ i)) := by
  intro E_L K_emb J_emb J_L hz_L
  have hK_nn : ∀ e : Sym2 L, 0 ≤ K_emb e := fun e => by
    unfold K_emb embSubCoupling; split_ifs <;> [exact hβ; exact le_rfl]
  have hK_le : ∀ e : Sym2 L, K_emb e ≤ β := fun e => by
    unfold K_emb embSubCoupling; split_ifs <;> [exact le_rfl; exact hβ]
  have hgv : ∀ v : L, 0 ≤ g (z v) := fun v => hg_nn (z v) (hz v)
  have hJ_emb_nn : ∀ e ∈ E_L, 0 ≤ J_emb e := fun e _ =>
    mul_nonneg (hK_nn e) (Sym2.ind (fun u w => mul_nonneg (hgv u) (hgv w)) e)
  have hJ_le : ∀ e ∈ E_L, J_emb e ≤ J_L e := fun e _ =>
    mul_le_mul_of_nonneg_right (hK_le e) (Sym2.ind (fun u w => mul_nonneg (hgv u) (hgv w)) e)
  have hJ_L_nn : ∀ e ∈ E_L, 0 ≤ J_L e := fun e he => (hJ_emb_nn e he).trans (hJ_le e he)
  have hhz_nn : ∀ v : L, 0 ≤ hz_L v := fun v => mul_nonneg (hh v) (hgv v)
  refine add_le_add (Finset.sum_le_sum fun e he => ?_) ?_
  · have hinc_nn : 0 ≤ incEdgeFactor g i z e :=
      Sym2.ind (fun u w => add_nonneg
        (by split_ifs <;> [exact hgv w; exact le_rfl])
        (by split_ifs <;> [exact hgv u; exact le_rfl])) e
    have hcoeff_nn : 0 ≤ K_emb e * incEdgeFactor g i z e := mul_nonneg (hK_nn e) hinc_nn
    have hcoeff_le : K_emb e * incEdgeFactor g i z e ≤ β * incEdgeFactor g i z e :=
      mul_le_mul_of_nonneg_right (hK_le e) hinc_nn
    obtain ⟨ke, hke⟩ : ∃ ke : L → ℤ,
        (fun θ : L → ℝ => edgeCos θ e) = fun θ => Real.cos (∑ v : L, (ke v : ℝ) * θ v) := by
      refine Sym2.ind (fun u w => ⟨fun v => (if v = u then 1 else 0) - (if v = w then 1 else 0), ?_⟩) e
      funext θ; simp only [edgeCos, Sym2.lift_mk]; congr 1
      calc θ u - θ w
          = (∑ v : L, if v = u then θ v else 0) - (∑ v : L, if v = w then θ v else 0) := by simp
        _ = ∑ v : L, _ := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> push_cast <;> ring
    rw [hke]
    exact mul_le_mul hcoeff_le
      (planar_cos_mono_coupling_field E_L J_emb J_L 0 hz_L hJ_emb_nn hJ_le (fun _ => le_rfl) hhz_nn ke)
      (planar_cos_mean_nonneg E_L J_emb 0 hJ_emb_nn (fun _ => le_rfl) ke)
      (hcoeff_nn.trans hcoeff_le)
  · simp only [Pi.zero_apply, zero_mul]
    have hki : (fun θ : L → ℝ => Real.cos (θ i)) =
        fun θ => Real.cos (∑ v : L, ((if v = i then (1 : ℤ) else 0 : ℤ) : ℝ) * θ v) := by
      funext θ; congr 1; rw [Finset.sum_eq_single i]
      · simp
      · intro v _ hvi; simp [hvi]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    rw [hki]
    exact mul_nonneg (hh i)
      (planar_cos_mean_nonneg E_L J_L hz_L hJ_L_nn hhz_nn (fun v => if v = i then 1 else 0))

private lemma restrict_update_sub {D L : Finset (Site d)} (hDL : D ⊆ L)
    (r : Site d → ℝ) {x : Site d} (hx : x ∈ D) (s : ℝ) :
    (fun u : D => Function.update (fun v : L => r v.1) ⟨x, hDL hx⟩ s ⟨u.1, hDL u.2⟩) =
      Function.update (fun u : D => r u.1) ⟨x, hx⟩ s := by
  ext u
  by_cases hu : u = ⟨x, hx⟩
  · subst hu; simp
  · have huL : (⟨u.1, hDL u.2⟩ : L) ≠ ⟨x, hDL hx⟩ :=
      fun h => hu (Subtype.ext (congrArg (Subtype.val : L → Site d) h))
    simp [hu, huL]

/-- Free-on-`D` longitudinal Ising ratio inequality (`g = id`):
`Z_D^free(b) * Z_L(a) ≤ Z_D^free(a) * Z_L(b)` for `a ≤ b` in `(0, 1)`. -/
private lemma isingZ_free_subset_ratio_id {D L : Finset (Site d)} (hDL : D ⊆ L)
    {β : ℝ} (hβ : 0 ≤ β) (h_L : L → ℝ) (hh : ∀ v, 0 ≤ h_L v)
    (r : Site d → ℝ) (hr : ∀ z, r z ∈ Set.Ioo (0 : ℝ) 1)
    {x : Site d} (hx : x ∈ D) {a b : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hab : a ≤ b) :
    let rD := fun u : D => r u.1
    let rL := fun v : L => r v.1
    let ixD : D := ⟨x, hx⟩
    let ixL : L := ⟨x, hDL hx⟩
    isingZ (internalEdgesSub D) (fun e => β * edgeValProd (Function.update rD ixD b) e) 0 *
      isingZ (internalEdgesSub L) (fun e => β * edgeValProd (Function.update rL ixL a) e)
        (fun v => h_L v * Function.update rL ixL a v) ≤
    isingZ (internalEdgesSub D) (fun e => β * edgeValProd (Function.update rD ixD a) e) 0 *
      isingZ (internalEdgesSub L) (fun e => β * edgeValProd (Function.update rL ixL b) e)
        (fun v => h_L v * Function.update rL ixL b v) := by
  intro rD rL ixD ixL
  let E_L := internalEdgesSub L
  let K_emb := embSubCoupling β hDL
  have hrL : rL ∈ OpenCube L := fun v => hr v.1
  let W₁ : ℝ → ℝ := fun s =>
    isingZ E_L (fun e => K_emb e * edgeValProd (Function.update rL ixL s) e) 0
  let W₂ : ℝ → ℝ := fun s =>
    isingZ E_L (fun e => β * edgeValProd (Function.update rL ixL s) e)
      (fun v => h_L v * Function.update rL ixL s v)
  have h0_fn : ∀ s : ℝ,
      (fun v : L => (0 : L → ℝ) v * Function.update rL ixL s v) = 0 := by
    intro s; ext; simp
  let d₁ : ℝ → ℝ := fun s =>
    (∑ e ∈ E_L, K_emb e * incEdgeFactor id ixL (Function.update rL ixL s) e *
        isingExpect E_L (fun e' => K_emb e' * edgeValProd (Function.update rL ixL s) e') 0
          (fun σ => edgeSpin σ e)) +
      (0 : L → ℝ) ixL *
        isingExpect E_L (fun e' => K_emb e' * edgeValProd (Function.update rL ixL s) e') 0
          (fun σ => isingSpin (σ ixL))
  let d₂ : ℝ → ℝ := fun s =>
    (∑ e ∈ E_L, β * incEdgeFactor id ixL (Function.update rL ixL s) e *
        isingExpect E_L (fun e' => β * edgeValProd (Function.update rL ixL s) e')
          (fun v => h_L v * Function.update rL ixL s v) (fun σ => edgeSpin σ e)) +
      h_L ixL *
        isingExpect E_L (fun e' => β * edgeValProd (Function.update rL ixL s) e')
          (fun v => h_L v * Function.update rL ixL s v) (fun σ => isingSpin (σ ixL))
  have hineq := ratio_le_of_log_deriv_le (W₁ := W₁) (W₂ := W₂) (d₁ := d₁) (d₂ := d₂) ha hb hab
    (fun s _ => isingZ_pos _ _ _)
    (fun s _ => isingZ_pos _ _ _)
    (fun s _ => by
      have hd := hasDerivAt_log_isingZ_factor E_L K_emb 0 id (fun _ => 1) ixL rL s (hasDerivAt_id s)
      dsimp only [id_eq] at hd
      simp_rw [h0_fn, one_mul] at hd
      exact hd)
    (fun s _ => by
      have hd := hasDerivAt_log_isingZ_factor E_L (fun _ => β) h_L id (fun _ => 1) ixL rL s
        (hasDerivAt_id s)
      dsimp only [id_eq] at hd
      simp_rw [one_mul] at hd
      exact hd)
    (fun s hs => by
      have hz' : Function.update rL ixL s ∈ OpenCube L := fun v => by
        by_cases hv : v = ixL <;> [simpa [hv] using hs; simpa [hv] using hrL v]
      exact ising_emb_sum_le hDL hβ h_L hh id (fun _ ht => ht.1.le) ixL
        (Function.update rL ixL s) hz')
  have hfac : ∀ s : ℝ,
      W₁ s = (Fintype.card (OutSites D L → Bool) : ℝ) *
        isingZ (internalEdgesSub D) (fun e => β * edgeValProd (Function.update rD ixD s) e) 0 := by
    intro s
    have h1 := isingZ_embSubCoupling_eq β hDL id (Function.update rL ixL s)
    dsimp only [id_eq] at h1
    rw [restrict_update_sub hDL r hx s] at h1
    exact h1
  rw [hfac b, hfac a] at hineq
  have hC_pos : (0 : ℝ) < (Fintype.card (OutSites D L → Bool) : ℝ) := by
    have : Nonempty (OutSites D L → Bool) := ⟨fun _ => false⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  exact le_of_mul_le_mul_left (by simpa only [mul_assoc] using hineq) hC_pos

/-- Free-on-`D` transverse Ising ratio inequality (`g = sqrtComp`):
`Z_L(b) * Z_D^free(a) ≤ Z_L(a) * Z_D^free(b)` for `a ≤ b` in `(0, 1)`. -/
private lemma isingZ_free_subset_ratio_sqrt {D L : Finset (Site d)} (hDL : D ⊆ L)
    {β : ℝ} (hβ : 0 ≤ β) (h_L : L → ℝ) (hh : ∀ v, 0 ≤ h_L v)
    (r : Site d → ℝ) (hr : ∀ z, r z ∈ Set.Ioo (0 : ℝ) 1)
    {x : Site d} (hx : x ∈ D) {a b : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hab : a ≤ b) :
    let rD := fun u : D => r u.1
    let rL := fun v : L => r v.1
    let ixD : D := ⟨x, hx⟩
    let ixL : L := ⟨x, hDL hx⟩
    isingZ (internalEdgesSub L)
        (fun e => β * edgeValProd (fun v => sqrtComp (Function.update rL ixL b v)) e)
        (fun v => h_L v * sqrtComp (Function.update rL ixL b v)) *
      isingZ (internalEdgesSub D)
        (fun e => β * edgeValProd (fun u => sqrtComp (Function.update rD ixD a u)) e) 0 ≤
    isingZ (internalEdgesSub L)
        (fun e => β * edgeValProd (fun v => sqrtComp (Function.update rL ixL a v)) e)
        (fun v => h_L v * sqrtComp (Function.update rL ixL a v)) *
      isingZ (internalEdgesSub D)
        (fun e => β * edgeValProd (fun u => sqrtComp (Function.update rD ixD b u)) e) 0 := by
  intro rD rL ixD ixL
  let E_L := internalEdgesSub L
  let K_emb := embSubCoupling β hDL
  have hrL : rL ∈ OpenCube L := fun v => hr v.1
  let W₁ : ℝ → ℝ := fun s =>
    isingZ E_L (fun e => β * edgeValProd (fun v => sqrtComp (Function.update rL ixL s v)) e)
      (fun v => h_L v * sqrtComp (Function.update rL ixL s v))
  let W₂ : ℝ → ℝ := fun s =>
    isingZ E_L (fun e => K_emb e * edgeValProd (fun v => sqrtComp (Function.update rL ixL s v)) e) 0
  have h0_fn : ∀ s : ℝ,
      (fun v : L => (0 : L → ℝ) v * sqrtComp (Function.update rL ixL s v)) = 0 := by
    intro s; ext; simp
  have hineq := ratio_le_of_log_deriv_le (W₁ := W₁) (W₂ := W₂) ha hb hab
    (fun s _ => isingZ_pos _ _ _)
    (fun s _ => isingZ_pos _ _ _)
    (fun s hs => hasDerivAt_log_isingZ_factor E_L (fun _ => β) h_L sqrtComp sqrtCompDeriv ixL rL s
      (hasDerivAt_sqrtComp hs))
    (fun s hs => by
      have hd := hasDerivAt_log_isingZ_factor E_L K_emb 0 sqrtComp sqrtCompDeriv ixL rL s
        (hasDerivAt_sqrtComp hs)
      simpa only [W₂, h0_fn] using hd)
    (fun s hs => by
      have hz' : Function.update rL ixL s ∈ OpenCube L := fun v => by
        by_cases hv : v = ixL <;> [simpa [hv] using hs; simpa [hv] using hrL v]
      have hsum := ising_emb_sum_le hDL hβ h_L hh sqrtComp
        (fun _ _ => Real.sqrt_nonneg _) ixL (Function.update rL ixL s) hz'
      have hnp : sqrtCompDeriv s ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith [hs.1]) (Real.sqrt_nonneg _)
      simpa only [h0_fn] using mul_le_mul_of_nonpos_left hsum hnp)
  have hfac : ∀ s : ℝ,
      W₂ s = (Fintype.card (OutSites D L → Bool) : ℝ) *
        isingZ (internalEdgesSub D)
          (fun e => β * edgeValProd (fun u => sqrtComp (Function.update rD ixD s u)) e) 0 := by
    intro s
    have h1 := isingZ_embSubCoupling_eq β hDL sqrtComp (Function.update rL ixL s)
    have hres : (fun u : D => sqrtComp (Function.update rL ixL s ⟨u.1, hDL u.2⟩)) =
        (fun u : D => sqrtComp (Function.update rD ixD s u)) :=
      congrArg (fun f : D → ℝ => fun u => sqrtComp (f u)) (restrict_update_sub hDL r hx s)
    simpa only [W₂, hres] using h1
  rw [hfac a, hfac b] at hineq
  have hC_pos : (0 : ℝ) < (Fintype.card (OutSites D L → Bool) : ℝ) := by
    have : Nonempty (OutSites D L → Bool) := ⟨fun _ => false⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  exact le_of_mul_le_mul_left (by linarith) hC_pos

/-- Free-on-`D` transverse planar ratio inequality (`g = sqrtComp`):
`Z_planar_L(b) * Z_planar_D^free(a) ≤ Z_planar_L(a) * Z_planar_D^free(b)` for `a ≤ b` in `(0, 1)`. -/
private lemma planarZ_free_subset_ratio_sqrt {D L : Finset (Site d)} (hDL : D ⊆ L)
    {β : ℝ} (hβ : 0 ≤ β) (h_L : L → ℝ) (hh : ∀ v, 0 ≤ h_L v)
    (r : Site d → ℝ) (hr : ∀ z, r z ∈ Set.Ioo (0 : ℝ) 1)
    {x : Site d} (hx : x ∈ D) {a b : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hab : a ≤ b) :
    let rD := fun u : D => r u.1
    let rL := fun v : L => r v.1
    let ixD : D := ⟨x, hx⟩
    let ixL : L := ⟨x, hDL hx⟩
    planarZ (internalEdgesSub L)
        (fun e => β * edgeValProd (fun v => sqrtComp (Function.update rL ixL b v)) e)
        (fun v => h_L v * sqrtComp (Function.update rL ixL b v)) 0 *
      planarZ (internalEdgesSub D)
        (fun e => β * edgeValProd (fun u => sqrtComp (Function.update rD ixD a u)) e) 0 0 ≤
    planarZ (internalEdgesSub L)
        (fun e => β * edgeValProd (fun v => sqrtComp (Function.update rL ixL a v)) e)
        (fun v => h_L v * sqrtComp (Function.update rL ixL a v)) 0 *
      planarZ (internalEdgesSub D)
        (fun e => β * edgeValProd (fun u => sqrtComp (Function.update rD ixD b u)) e) 0 0 := by
  intro rD rL ixD ixL
  let E_L := internalEdgesSub L
  let K_emb := embSubCoupling β hDL
  have hrL : rL ∈ OpenCube L := fun v => hr v.1
  have hcont_g : ContinuousOn sqrtComp (Set.Ioo (0 : ℝ) 1) :=
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).continuousOn
  have hcont_g' : ContinuousOn sqrtCompDeriv (Set.Ioo (0 : ℝ) 1) :=
    continuous_neg.continuousOn.div
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).continuousOn
      (fun s hs => (Real.sqrt_pos.mpr (by nlinarith [hs.1, hs.2])).ne')
  let W₁ : ℝ → ℝ := fun s =>
    planarZ E_L (fun e => β * edgeValProd (fun v => sqrtComp (Function.update rL ixL s v)) e)
      (fun v => h_L v * sqrtComp (Function.update rL ixL s v)) 0
  let W₂ : ℝ → ℝ := fun s =>
    planarZ E_L (fun e => K_emb e * edgeValProd (fun v => sqrtComp (Function.update rL ixL s v)) e)
      0 0
  have h0_fn : ∀ s : ℝ,
      (fun v : L => (0 : L → ℝ) v * sqrtComp (Function.update rL ixL s v)) = 0 := by
    intro s; ext; simp
  have hineq := ratio_le_of_log_deriv_le (W₁ := W₁) (W₂ := W₂) ha hb hab
    (fun s _ => planarZ_pos_all _ _ _ _)
    (fun s _ => planarZ_pos_all _ _ _ _)
    (fun s hs => hasDerivAt_log_planarZ_factor E_L (fun _ => β) h_L sqrtComp sqrtCompDeriv
      (fun _ ht => hasDerivAt_sqrtComp ht) hcont_g hcont_g' ixL rL hrL s hs)
    (fun s hs => by
      have hd := hasDerivAt_log_planarZ_factor E_L K_emb 0 sqrtComp sqrtCompDeriv
        (fun _ ht => hasDerivAt_sqrtComp ht) hcont_g hcont_g' ixL rL hrL s hs
      simpa only [W₂, h0_fn] using hd)
    (fun s hs => by
      have hz' : Function.update rL ixL s ∈ OpenCube L := fun v => by
        by_cases hv : v = ixL <;> [simpa [hv] using hs; simpa [hv] using hrL v]
      have hsum := planar_emb_sum_le hDL hβ h_L hh sqrtComp
        (fun _ _ => Real.sqrt_nonneg _) ixL (Function.update rL ixL s) hz'
      have hnp : sqrtCompDeriv s ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith [hs.1]) (Real.sqrt_nonneg _)
      simpa only [h0_fn] using mul_le_mul_of_nonpos_left hsum hnp)
  have hfac : ∀ s : ℝ,
      W₂ s = planarZ (internalEdgesSub D)
        (fun e => β * edgeValProd (fun u => sqrtComp (Function.update rD ixD s u)) e) 0 0 := by
    intro s
    have h1 := planarZ_embSubCoupling_eq β hDL sqrtComp (Function.update rL ixL s)
    have hres : (fun u : D => sqrtComp (Function.update rL ixL s ⟨u.1, hDL u.2⟩)) =
        (fun u : D => sqrtComp (Function.update rD ixD s u)) :=
      congrArg (fun f : D → ℝ => fun u => sqrtComp (f u)) (restrict_update_sub hDL r hx s)
    simpa only [W₂, hres] using h1
  rwa [hfac a, hfac b] at hineq

/-! ### 5. Touching-Edges Conditioning & Aligned-on-`D` Subvolume Comparisons -/

private def touchPairEnergy {α : Type*} (pairK : α → α → ℝ) (hK : ∀ a b, pairK a b = pairK b a)
    (β : ℝ) (Λ : Finset (Site d)) (v : Site d → α) : ℝ :=
  β * ∑ e ∈ touchingEdges Λ, Sym2.lift ⟨fun x y => pairK (v x) (v y), fun _ _ => hK _ _⟩ e

private lemma touchPairEnergy_eq_internal_add_bdry {α : Type*}
    (pairK : α → α → ℝ) (hK : ∀ a b, pairK a b = pairK b a)
    (β : ℝ) (Λ : Finset (Site d)) (v : Site d → α) :
    touchPairEnergy pairK hK β Λ v =
      (∑ e ∈ internalEdgesSub Λ,
        β * Sym2.lift ⟨fun u w : Λ => pairK (v u.1) (v w.1), fun _ _ => hK _ _⟩ e) +
      ∑ u : Λ, β * ∑ y ∈ nnNeighbors u.1 \ Λ, pairK (v u.1) (v y) := by
  let term : Sym2 (Site d) → ℝ := Sym2.lift ⟨fun x y => pairK (v x) (v y), fun _ _ => hK _ _⟩
  unfold touchPairEnergy
  rw [← Finset.sum_filter_add_sum_filter_not (touchingEdges Λ) (fun e => ∀ z ∈ e, z ∈ Λ),
    mul_add]
  change β * (∑ e ∈ internalEdges Λ, term e) + β * (∑ e ∈ boundaryEdges Λ, term e) = _
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun (e : Sym2 Λ) _ => Sym2.map Subtype.val e) ?_ ?_ ?_ ?_
    · intro e he
      unfold internalEdgesSub at he
      rcases Finset.mem_image.mp he with ⟨⟨u, w⟩, hp, rfl⟩
      simpa using (Finset.mem_filter.mp hp).2
    · intro e₁ _ e₂ _ h
      exact Sym2.map.injective Subtype.val_injective h
    · intro e he
      refine Sym2.ind (fun x y => ?_) e he
      intro hxy
      have hall := (Finset.mem_filter.mp hxy).2
      have hx : x ∈ Λ := hall x (Sym2.mem_mk_left x y)
      have hy : y ∈ Λ := hall y (Sym2.mem_mk_right x y)
      refine ⟨s(⟨x, hx⟩, ⟨y, hy⟩), ?_, by simp⟩
      unfold internalEdgesSub
      refine Finset.mem_image.mpr ⟨(⟨x, hx⟩, ⟨y, hy⟩), ?_, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩, hxy⟩
    · intro e _; refine Sym2.ind (fun _ _ => rfl) e
  · have hbij : (∑ e ∈ boundaryEdges Λ, term e) =
        ∑ ij ∈ Λ.sigma (fun i => nnNeighbors i \ Λ), pairK (v ij.1) (v ij.2) := by
      symm
      refine Finset.sum_bij (fun ij _ => s(ij.1, ij.2)) ?_ ?_ ?_ ?_
      · intro ij hij
        rcases Finset.mem_sigma.mp hij with ⟨hi, hj⟩
        rcases Finset.mem_sdiff.mp hj with ⟨hjn, hjnotΛ⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
          ⟨ij.1, hi, Finset.mem_image.mpr ⟨ij.2, hjn, rfl⟩⟩, ?_⟩
        intro hall
        exact hjnotΛ (hall ij.2 (Sym2.mem_mk_right _ _))
      · intro ij₁ hij₁ ij₂ hij₂ heq
        rcases Finset.mem_sigma.mp hij₁ with ⟨hi₁, _⟩
        rcases Finset.mem_sigma.mp hij₂ with ⟨_, hj₂⟩
        have hj₂not : ij₂.2 ∉ Λ := (Finset.mem_sdiff.mp hj₂).2
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact Sigma.ext h1 (heq_of_eq h2)
        · exact (hj₂not (h1 ▸ hi₁)).elim
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨het, hnotall⟩
        rcases Finset.mem_biUnion.mp het with ⟨i, hi, himg⟩
        rcases Finset.mem_image.mp himg with ⟨j, hjn, rfl⟩
        have hjnot : j ∉ Λ := fun hjΛ =>
          hnotall fun z hz => by rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
        exact ⟨⟨i, j⟩, Finset.mem_sigma.mpr ⟨hi, Finset.mem_sdiff.mpr ⟨hjn, hjnot⟩⟩, rfl⟩
      · intro _ _; rfl
    rw [hbij, Finset.sum_sigma, Finset.mul_sum, ← Finset.sum_attach Λ]
    rfl

private def touchPairOutEnergy {α : Type*} (pairK : α → α → ℝ) (hK : ∀ a b, pairK a b = pairK b a)
    (β : ℝ) (D L : Finset (Site d)) (w : Site d → α) : ℝ :=
  β * ∑ ed ∈ touchingEdges L \ touchingEdges D,
    Sym2.lift ⟨fun x y => pairK (w x) (w y), fun _ _ => hK _ _⟩ ed

private lemma touchPairEnergy_subset_split {α : Type*}
    (pairK : α → α → ℝ) (hK : ∀ a b, pairK a b = pairK b a)
    (β : ℝ) {D L : Finset (Site d)} (hDL : D ⊆ L) (v w : Site d → α)
    (hvw : ∀ z ∉ D, v z = w z) :
    touchPairEnergy pairK hK β L v =
      touchPairEnergy pairK hK β D v + touchPairOutEnergy pairK hK β D L w := by
  unfold touchPairEnergy touchPairOutEnergy
  rw [← mul_add, ← Finset.sum_sdiff (CapsProof.touchingEdges_subset_of_subset hDL), add_comm]
  congr 2
  refine Finset.sum_congr rfl fun ed hed => ?_
  refine Sym2.ind (fun x y => ?_) ed hed
  intro hed'
  have hnot := CapsProof.not_mem_of_mem_touchingEdges_sdiff hed'
  simp [hvw x (hnot x (Sym2.mem_mk_left x y)), hvw y (hnot y (Sym2.mem_mk_right x y))]

/-! #### 5A. Ising Conditioned Factorization & Aligned-on-`D` Ratio Bounds -/

private def isingOutVal {D L : Finset (Site d)} (f : Site d → ℝ) (extL : Bool)
    (τ : OutSites D L → Bool) (z : Site d) : ℝ :=
  if hzD : z ∈ D then 0
  else if hzL : z ∈ L then f z * isingSpin (τ ⟨⟨z, hzL⟩, hzD⟩)
  else if extL then 1 else 0

private lemma isingOutVal_update_mem {D L : Finset (Site d)} (f : Site d → ℝ) (extL : Bool)
    (τ : OutSites D L → Bool) {x : Site d} (hx : x ∈ D) (s : ℝ) :
    isingOutVal (D := D) (L := L) (Function.update f x s) extL τ =
      isingOutVal (D := D) (L := L) f extL τ := by
  ext z
  by_cases hzD : z ∈ D
  · simp [isingOutVal, hzD]
  · have hzx : z ≠ x := fun h => hzD (h ▸ hx)
    simp [isingOutVal, hzD, hzx]

private def isingCondField (β : ℝ) {D L : Finset (Site d)} (f : Site d → ℝ) (extL : Bool)
    (τ : OutSites D L → Bool) (u : D) : ℝ :=
  β * ∑ y ∈ nnNeighbors u.1 \ D, isingOutVal (D := D) (L := L) f extL τ y

private lemma isingCondField_abs_le {β : ℝ} (hβ : 0 ≤ β) {D L : Finset (Site d)}
    (f : Site d → ℝ) (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1) (extL : Bool)
    (τ : OutSites D L → Bool) (u : D) :
    |isingCondField β (D := D) (L := L) f extL τ u| ≤ ampBdryCoeff β D true u := by
  unfold isingCondField ampBdryCoeff
  simp only [↓reduceIte]
  rw [abs_mul, abs_of_nonneg hβ]
  refine mul_le_mul_of_nonneg_left ?_ hβ
  calc |∑ y ∈ nnNeighbors u.1 \ D, isingOutVal (D := D) (L := L) f extL τ y|
      ≤ ∑ y ∈ nnNeighbors u.1 \ D, |isingOutVal (D := D) (L := L) f extL τ y| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _y ∈ nnNeighbors u.1 \ D, (1 : ℝ) := by
        refine Finset.sum_le_sum fun y hy => ?_
        have hyD : y ∉ D := (Finset.mem_sdiff.mp hy).2
        unfold isingOutVal
        simp only [hyD, ↓reduceDIte]
        by_cases hyL : y ∈ L
        · simp only [hyL, ↓reduceDIte, abs_mul, abs_of_nonneg (hf y).1]
          have hsp : |isingSpin (τ ⟨⟨y, hyL⟩, hyD⟩)| = 1 := by
            cases τ ⟨⟨y, hyL⟩, hyD⟩ <;> norm_num [isingSpin]
          rw [hsp, mul_one]; exact (hf y).2
        · simp only [hyL, ↓reduceDIte]
          cases extL <;> norm_num
    _ = ((nnNeighbors (u : Site d) \ D).card : ℝ) := by simp

private lemma isingZ_cond_decomp (β : ℝ) {D L : Finset (Site d)} (hDL : D ⊆ L)
    (f : Site d → ℝ) (extL : Bool) :
    isingZ (internalEdgesSub L)
      (fun e => β * edgeValProd (fun v : L => f v.1) e)
      (fun v : L => ampBdryCoeff β L extL v * f v.1) =
    ∑ τ : OutSites D L → Bool,
      Real.exp (touchPairOutEnergy (· * ·) (fun _ _ => mul_comm _ _) β D L
        (isingOutVal (D := D) (L := L) f extL τ)) *
      isingZ (internalEdgesSub D)
        (fun e => β * edgeValProd (fun u : D => f u.1) e)
        (fun u : D => isingCondField β (D := D) (L := L) f extL τ u * f u.1) := by
  let vOf : (D → Bool) → (OutSites D L → Bool) → Site d → ℝ := fun σ τ z =>
    if hzD : z ∈ D then f z * isingSpin (σ ⟨z, hzD⟩)
    else isingOutVal (D := D) (L := L) f extL τ z
  have hEL : ∀ (σ : D → Bool) (τ : OutSites D L → Bool),
      isingEnergy (internalEdgesSub L)
        (fun e => β * edgeValProd (fun v : L => f v.1) e)
        (fun v : L => ampBdryCoeff β L extL v * f v.1)
        (splitSubFun hDL (σ, τ)) =
      touchPairEnergy (· * ·) (fun _ _ => mul_comm _ _) β L (vOf σ τ) := by
    intro σ τ
    have hvL : ∀ w : L, vOf σ τ w.1 = f w.1 * isingSpin (splitSubFun hDL (σ, τ) w) := by
      intro w
      by_cases hwD : w.1 ∈ D
      · simp [vOf, splitSubFun, hwD]
      · simp [vOf, isingOutVal, splitSubFun, hwD, w.2]
    have hvOut : ∀ y ∉ L, vOf σ τ y = if extL then 1 else 0 := by
      intro y hyL
      have hyD : y ∉ D := fun hyD => hyL (hDL hyD)
      simp [vOf, isingOutVal, hyD, hyL]
    rw [touchPairEnergy_eq_internal_add_bdry]
    unfold isingEnergy
    congr 1
    · refine Finset.sum_congr rfl fun e _ => Sym2.ind (fun u w => ?_) e
      simp only [Sym2.lift_mk, hvL u, hvL w, edgeValProd, edgeSpin_mk]; ring
    · refine Finset.sum_congr rfl fun w _ => ?_
      have hsum : (∑ y ∈ nnNeighbors w.1 \ L, vOf σ τ w.1 * vOf σ τ y) =
          vOf σ τ w.1 * (if extL then ((nnNeighbors w.1 \ L).card : ℝ) else 0) := by
        rw [← Finset.mul_sum]
        congr 1
        have hc : (∑ y ∈ nnNeighbors w.1 \ L, vOf σ τ y) =
            ∑ _y ∈ nnNeighbors w.1 \ L, (if extL then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun y hy => hvOut y (Finset.mem_sdiff.mp hy).2
        rw [hc]
        cases extL <;> simp
      rw [hsum, hvL w]
      unfold ampBdryCoeff
      cases extL
      · simp
      · simp; ring
  have hED : ∀ (σ : D → Bool) (τ : OutSites D L → Bool),
      touchPairEnergy (· * ·) (fun _ _ => mul_comm _ _) β D (vOf σ τ) =
      isingEnergy (internalEdgesSub D)
        (fun e => β * edgeValProd (fun u : D => f u.1) e)
        (fun u : D => isingCondField β (D := D) (L := L) f extL τ u * f u.1) σ := by
    intro σ τ
    have hvD : ∀ u : D, vOf σ τ u.1 = f u.1 * isingSpin (σ u) := fun u => by simp [vOf, u.2]
    have hvOut : ∀ y ∉ D, vOf σ τ y = isingOutVal (D := D) (L := L) f extL τ y :=
      fun y hyD => by simp [vOf, hyD]
    rw [touchPairEnergy_eq_internal_add_bdry]
    unfold isingEnergy isingCondField
    congr 1
    · refine Finset.sum_congr rfl fun e _ => Sym2.ind (fun u w => ?_) e
      simp only [Sym2.lift_mk, hvD u, hvD w, edgeValProd, edgeSpin_mk]; ring
    · refine Finset.sum_congr rfl fun u _ => ?_
      have hsum : (∑ y ∈ nnNeighbors u.1 \ D, vOf σ τ u.1 * vOf σ τ y) =
          vOf σ τ u.1 * ∑ y ∈ nnNeighbors u.1 \ D, isingOutVal (D := D) (L := L) f extL τ y := by
        rw [← Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun y hy => hvOut y (Finset.mem_sdiff.mp hy).2
      rw [hsum, hvD u]; ring
  unfold isingZ
  rw [← Equiv.sum_comp (splitSubEquiv hDL)]
  change ∑ p : (D → Bool) × (OutSites D L → Bool),
      isingWeight _ _ _ (splitSubFun hDL p) = _
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  unfold isingWeight
  rw [hEL σ τ, touchPairEnergy_subset_split _ _ β hDL (vOf σ τ)
      (isingOutVal (D := D) (L := L) f extL τ) (fun z hzD => by simp [vOf, hzD]),
    hED σ τ, add_comm, Real.exp_add]

/-- Aligned-on-`D` longitudinal Ising ratio inequality (`g = id`):
`Z_L(b) * Z_D^aligned(a) ≤ Z_L(a) * Z_D^aligned(b)` for `a ≤ b` in `(0, 1)`. -/
private lemma isingZ_aligned_subset_ratio_id {D L : Finset (Site d)} (hDL : D ⊆ L)
    {β : ℝ} (hβ : 0 ≤ β) (extL : Bool)
    (r : Site d → ℝ) (hr : ∀ z, r z ∈ Set.Ioo (0 : ℝ) 1)
    {x : Site d} (hx : x ∈ D) {a b : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hab : a ≤ b) :
    let rD := fun u : D => r u.1
    let rL := fun v : L => r v.1
    let ixD : D := ⟨x, hx⟩
    let ixL : L := ⟨x, hDL hx⟩
    isingZ (internalEdgesSub L) (fun e => β * edgeValProd (Function.update rL ixL b) e)
        (fun v => ampBdryCoeff β L extL v * Function.update rL ixL b v) *
      isingZ (internalEdgesSub D) (fun e => β * edgeValProd (Function.update rD ixD a) e)
        (fun u => ampBdryCoeff β D true u * Function.update rD ixD a u) ≤
    isingZ (internalEdgesSub L) (fun e => β * edgeValProd (Function.update rL ixL a) e)
        (fun v => ampBdryCoeff β L extL v * Function.update rL ixL a v) *
      isingZ (internalEdgesSub D) (fun e => β * edgeValProd (Function.update rD ixD b) e)
        (fun u => ampBdryCoeff β D true u * Function.update rD ixD b u) := by
  intro rD rL ixD ixL
  let E_D := internalEdgesSub D
  let c_ref := ampBdryCoeff β D true
  have hrewL : ∀ s : ℝ,
      isingZ (internalEdgesSub L) (fun e => β * edgeValProd (Function.update rL ixL s) e)
        (fun v => ampBdryCoeff β L extL v * Function.update rL ixL s v) =
      ∑ τ : OutSites D L → Bool,
        Real.exp (touchPairOutEnergy (· * ·) (fun _ _ => mul_comm _ _) β D L
          (isingOutVal (D := D) (L := L) r extL τ)) *
        isingZ E_D (fun e => β * edgeValProd (Function.update rD ixD s) e)
          (fun u => isingCondField β (D := D) (L := L) r extL τ u * Function.update rD ixD s u) := by
    intro s
    have h1 := isingZ_cond_decomp β hDL (Function.update r x s) extL
    have hupL_pt : ∀ v : L, Function.update r x s v.1 = Function.update rL ixL s v := by
      intro v; by_cases hv : v = ixL
      · subst hv; simp [rL, ixL]
      · have hv' : v.1 ≠ x := fun h => hv (Subtype.ext h)
        simp [rL, hv, hv']
    have hupL : (fun v : L => Function.update r x s v.1) = Function.update rL ixL s :=
      funext hupL_pt
    have hupD_pt : ∀ u : D, Function.update r x s u.1 = Function.update rD ixD s u := by
      intro u; by_cases hu : u = ixD
      · subst hu; simp [rD, ixD]
      · have hu' : u.1 ≠ x := fun h => hu (Subtype.ext h)
        simp [rD, hu, hu']
    have hupD : (fun u : D => Function.update r x s u.1) = Function.update rD ixD s :=
      funext hupD_pt
    have hout := isingOutVal_update_mem (D := D) (L := L) r extL
    have hcf : ∀ τ : OutSites D L → Bool,
        isingCondField β (D := D) (L := L) (Function.update r x s) extL τ =
          isingCondField β (D := D) (L := L) r extL τ := fun τ => by
      ext u; unfold isingCondField; rw [hout τ hx s]
    simpa only [E_D, hupL, hupL_pt, hupD, hupD_pt, hout _ hx s, hcf] using h1
  rw [hrewL b, hrewL a, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun τ _ => ?_
  let bτ := isingCondField β (D := D) (L := L) r extL τ
  have hbτ : ∀ u : D, |bτ u| ≤ c_ref u :=
    isingCondField_abs_le hβ r (fun z => ⟨(hr z).1.le, (hr z).2.le⟩) extL τ
  let W₁ : ℝ → ℝ := fun s =>
    isingZ E_D (fun e => β * edgeValProd (Function.update rD ixD s) e)
      (fun u => bτ u * Function.update rD ixD s u)
  let W₂ : ℝ → ℝ := fun s =>
    isingZ E_D (fun e => β * edgeValProd (Function.update rD ixD s) e)
      (fun u => c_ref u * Function.update rD ixD s u)
  let d_r : (D → ℝ) → ℝ → ℝ := fun c s =>
    (∑ e ∈ E_D,
      isingExpect E_D (fun e' => β * edgeValProd (Function.update rD ixD s) e')
        (fun u => c u * Function.update rD ixD s u) (fun σ => edgeSpin σ e) *
      (β * CapsProof.edgeProdD1 id (fun _ => (1 : ℝ)) ixD (Function.update rD ixD s) e)) +
    isingExpect E_D (fun e' => β * edgeValProd (Function.update rD ixD s) e')
      (fun u => c u * Function.update rD ixD s u) (fun σ => isingSpin (σ ixD)) * c ixD
  have hslice : W₁ b * W₂ a ≤ W₁ a * W₂ b := by
    refine ratio_le_of_log_deriv_le (W₁ := W₁) (W₂ := W₂) (d₁ := d_r bτ) (d₂ := d_r c_ref)
      ha hb hab
      (fun _ _ => isingZ_pos _ _ _)
      (fun _ _ => isingZ_pos _ _ _)
      (fun s _ => by
        have hd := CapsProof.hasDerivAt_log_isingZ_r_field E_D β bτ (Function.update rD ixD s) ixD
        rw [Function.update_self] at hd
        simpa only [W₁, d_r, Function.update_idem] using hd)
      (fun s _ => by
        have hd := CapsProof.hasDerivAt_log_isingZ_r_field E_D β c_ref (Function.update rD ixD s) ixD
        rw [Function.update_self] at hd
        simpa only [W₂, d_r, Function.update_idem] using hd)
      (fun s hs => ?_)
    let rs := Function.update rD ixD s
    have hrs_nn : ∀ u : D, 0 ≤ rs u := fun u => by
      by_cases hu : u = ixD <;> [simpa [rs, hu] using hs.1.le; simpa [rs, hu] using (hr u.1).1.le]
    have hJ_nn : ∀ e ∈ E_D, 0 ≤ β * edgeValProd rs e := fun e _ =>
      mul_nonneg hβ (CapsProof.edgeValProd_nonneg rs hrs_nn e)
    have hh_le : ∀ u : D, |bτ u * rs u| ≤ c_ref u * rs u := fun u => by
      rw [abs_mul, abs_of_nonneg (hrs_nn u)]
      exact mul_le_mul_of_nonneg_right (hbτ u) (hrs_nn u)
    have hh_ref_nn : ∀ u : D, 0 ≤ c_ref u * rs u := fun u => (abs_nonneg _).trans (hh_le u)
    refine add_le_add (Finset.sum_le_sum fun e _ => ?_) ?_
    · exact mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans (CapsProof.isingExpect_edgeSpin_abs_le E_D _ _ _ hJ_nn hh_le e))
        (mul_nonneg hβ
          (CapsProof.edgeProdD1_nonneg id (fun _ => (1 : ℝ)) ixD rs hrs_nn zero_le_one e))
    · calc isingExpect E_D (fun e' => β * edgeValProd rs e') (fun u => bτ u * rs u)
              (fun σ => isingSpin (σ ixD)) * bτ ixD
          ≤ |isingExpect E_D (fun e' => β * edgeValProd rs e') (fun u => bτ u * rs u)
              (fun σ => isingSpin (σ ixD)) * bτ ixD| := le_abs_self _
        _ = |isingExpect E_D (fun e' => β * edgeValProd rs e') (fun u => bτ u * rs u)
              (fun σ => isingSpin (σ ixD))| * |bτ ixD| := abs_mul _ _
        _ ≤ isingExpect E_D (fun e' => β * edgeValProd rs e') (fun u => c_ref u * rs u)
              (fun σ => isingSpin (σ ixD)) * c_ref ixD :=
            mul_le_mul (CapsProof.isingExpect_site_abs_le E_D _ _ _ hJ_nn hh_le ixD)
              (hbτ ixD) (abs_nonneg _)
              (CapsProof.ising_site_mean_nonneg E_D _ _ hJ_nn hh_ref_nn ixD)
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hslice (Real.exp_pos _).le

/-- Aligned-on-`D` transverse Ising ratio inequality (`g = sqrtComp`):
`Z_D^aligned(b) * Z_L(a) ≤ Z_D^aligned(a) * Z_L(b)` for `a ≤ b` in `(0, 1)`. -/
private lemma isingZ_aligned_subset_ratio_sqrt {D L : Finset (Site d)} (hDL : D ⊆ L)
    {β : ℝ} (hβ : 0 ≤ β) (extL : Bool)
    (r : Site d → ℝ) (hr : ∀ z, r z ∈ Set.Ioo (0 : ℝ) 1)
    {x : Site d} (hx : x ∈ D) {a b : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hab : a ≤ b) :
    let rD := fun u : D => r u.1
    let rL := fun v : L => r v.1
    let ixD : D := ⟨x, hx⟩
    let ixL : L := ⟨x, hDL hx⟩
    isingZ (internalEdgesSub D)
        (fun e => β * edgeValProd (fun u => sqrtComp (Function.update rD ixD b u)) e)
        (fun u => ampBdryCoeff β D true u * sqrtComp (Function.update rD ixD b u)) *
      isingZ (internalEdgesSub L)
        (fun e => β * edgeValProd (fun v => sqrtComp (Function.update rL ixL a v)) e)
        (fun v => ampBdryCoeff β L extL v * sqrtComp (Function.update rL ixL a v)) ≤
    isingZ (internalEdgesSub D)
        (fun e => β * edgeValProd (fun u => sqrtComp (Function.update rD ixD a u)) e)
        (fun u => ampBdryCoeff β D true u * sqrtComp (Function.update rD ixD a u)) *
      isingZ (internalEdgesSub L)
        (fun e => β * edgeValProd (fun v => sqrtComp (Function.update rL ixL b v)) e)
        (fun v => ampBdryCoeff β L extL v * sqrtComp (Function.update rL ixL b v)) := by
  intro rD rL ixD ixL
  let E_D := internalEdgesSub D
  let c_ref := ampBdryCoeff β D true
  let q0 : Site d → ℝ := fun z => sqrtComp (r z)
  have hq0_bd : ∀ z : Site d, 0 ≤ q0 z ∧ q0 z ≤ 1 := fun z =>
    ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (by nlinarith [(hr z).1, (hr z).2])⟩
  have hrewL : ∀ s : ℝ,
      isingZ (internalEdgesSub L)
        (fun e => β * edgeValProd (fun v => sqrtComp (Function.update rL ixL s v)) e)
        (fun v => ampBdryCoeff β L extL v * sqrtComp (Function.update rL ixL s v)) =
      ∑ τ : OutSites D L → Bool,
        Real.exp (touchPairOutEnergy (· * ·) (fun _ _ => mul_comm _ _) β D L
          (isingOutVal (D := D) (L := L) q0 extL τ)) *
        isingZ E_D
          (fun e => β * edgeValProd (fun u => sqrtComp (Function.update rD ixD s u)) e)
          (fun u => isingCondField β (D := D) (L := L) q0 extL τ u *
            sqrtComp (Function.update rD ixD s u)) := by
    intro s
    have h1 := isingZ_cond_decomp β hDL (Function.update q0 x (sqrtComp s)) extL
    have hupL_pt : ∀ v : L,
        Function.update q0 x (sqrtComp s) v.1 = sqrtComp (Function.update rL ixL s v) := by
      intro v; by_cases hv : v = ixL
      · subst hv; simp [q0, rL, ixL]
      · have hv' : v.1 ≠ x := fun h => hv (Subtype.ext h)
        simp [q0, rL, hv, hv']
    have hupL : (fun v : L => Function.update q0 x (sqrtComp s) v.1) =
        (fun v : L => sqrtComp (Function.update rL ixL s v)) := funext hupL_pt
    have hupD_pt : ∀ u : D,
        Function.update q0 x (sqrtComp s) u.1 = sqrtComp (Function.update rD ixD s u) := by
      intro u; by_cases hu : u = ixD
      · subst hu; simp [q0, rD, ixD]
      · have hu' : u.1 ≠ x := fun h => hu (Subtype.ext h)
        simp [q0, rD, hu, hu']
    have hupD : (fun u : D => Function.update q0 x (sqrtComp s) u.1) =
        (fun u : D => sqrtComp (Function.update rD ixD s u)) := funext hupD_pt
    have hout := isingOutVal_update_mem (D := D) (L := L) q0 extL
    have hcf : ∀ τ : OutSites D L → Bool,
        isingCondField β (D := D) (L := L) (Function.update q0 x (sqrtComp s)) extL τ =
          isingCondField β (D := D) (L := L) q0 extL τ := fun τ => by
      ext u; unfold isingCondField; rw [hout τ hx (sqrtComp s)]
    simpa only [E_D, hupL, hupL_pt, hupD, hupD_pt, hout _ hx (sqrtComp s), hcf] using h1
  rw [hrewL a, hrewL b, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun τ _ => ?_
  let bτ := isingCondField β (D := D) (L := L) q0 extL τ
  have hbτ : ∀ u : D, |bτ u| ≤ c_ref u := isingCondField_abs_le hβ q0 hq0_bd extL τ
  let W₁ : ℝ → ℝ := fun s =>
    isingZ E_D (fun e => β * edgeValProd (fun u => qFun (Function.update rD ixD s u)) e)
      (fun u => c_ref u * qFun (Function.update rD ixD s u))
  let W₂ : ℝ → ℝ := fun s =>
    isingZ E_D (fun e => β * edgeValProd (fun u => qFun (Function.update rD ixD s u)) e)
      (fun u => bτ u * qFun (Function.update rD ixD s u))
  let d_q : (D → ℝ) → ℝ → ℝ := fun c s =>
    (∑ e ∈ E_D,
      isingExpect E_D (fun e' => β * edgeValProd (fun u => qFun (Function.update rD ixD s u)) e')
        (fun u => c u * qFun (Function.update rD ixD s u)) (fun σ => edgeSpin σ e) *
      (β * edgeProdD1 qFun qDeriv ixD (Function.update rD ixD s) e)) +
    isingExpect E_D (fun e' => β * edgeValProd (fun u => qFun (Function.update rD ixD s u)) e')
      (fun u => c u * qFun (Function.update rD ixD s u)) (fun σ => isingSpin (σ ixD)) *
      (c ixD * qDeriv (Function.update rD ixD s ixD))
  have hslice :
      isingZ E_D (fun e => β * edgeValProd (fun u => sqrtComp (Function.update rD ixD b u)) e)
          (fun u => c_ref u * sqrtComp (Function.update rD ixD b u)) *
        isingZ E_D (fun e => β * edgeValProd (fun u => sqrtComp (Function.update rD ixD a u)) e)
          (fun u => bτ u * sqrtComp (Function.update rD ixD a u)) ≤
      isingZ E_D (fun e => β * edgeValProd (fun u => sqrtComp (Function.update rD ixD a u)) e)
          (fun u => c_ref u * sqrtComp (Function.update rD ixD a u)) *
        isingZ E_D (fun e => β * edgeValProd (fun u => sqrtComp (Function.update rD ixD b u)) e)
          (fun u => bτ u * sqrtComp (Function.update rD ixD b u)) := by
    change W₁ b * W₂ a ≤ W₁ a * W₂ b
    refine ratio_le_of_log_deriv_le (W₁ := W₁) (W₂ := W₂) (d₁ := d_q c_ref) (d₂ := d_q bτ)
      ha hb hab
      (fun _ _ => isingZ_pos _ _ _)
      (fun _ _ => isingZ_pos _ _ _)
      (fun s hs => by
        have hrs : ∀ u : D, 0 < Function.update rD ixD s u ∧ Function.update rD ixD s u < 1 :=
          fun u => by by_cases hu : u = ixD <;> [simpa [hu] using hs; simpa [hu] using hr u.1]
        have hd := FKProof.hasDerivAt_log_isingZ_q_field E_D β c_ref
          (Function.update rD ixD s) hrs ixD
        have hpt : Function.update rD ixD s ixD = s := Function.update_self ixD s rD
        rw [hpt] at hd
        have hd' : HasDerivAt (fun t => Real.log (W₁ t)) (d_q c_ref s) s := by
          simpa only [W₁, d_q, hpt, Function.update_idem] using hd
        exact hd')
      (fun s hs => by
        have hrs : ∀ u : D, 0 < Function.update rD ixD s u ∧ Function.update rD ixD s u < 1 :=
          fun u => by by_cases hu : u = ixD <;> [simpa [hu] using hs; simpa [hu] using hr u.1]
        have hd := FKProof.hasDerivAt_log_isingZ_q_field E_D β bτ
          (Function.update rD ixD s) hrs ixD
        have hpt : Function.update rD ixD s ixD = s := Function.update_self ixD s rD
        rw [hpt] at hd
        have hd' : HasDerivAt (fun t => Real.log (W₂ t)) (d_q bτ s) s := by
          simpa only [W₂, d_q, hpt, Function.update_idem] using hd
        exact hd')
      (fun s hs => by
        have hrs : ∀ u : D, 0 < Function.update rD ixD s u ∧ Function.update rD ixD s u < 1 :=
          fun u => by by_cases hu : u = ixD <;> [simpa [hu] using hs; simpa [hu] using hr u.1]
        exact FKProof.transverse_deriv_ising_ge_ref E_D hβ bτ c_ref hbτ
          (Function.update rD ixD s) hrs ixD)
  calc isingZ E_D (fun e => β * edgeValProd (fun u => sqrtComp (Function.update rD ixD b u)) e)
          (fun u => c_ref u * sqrtComp (Function.update rD ixD b u)) *
        (Real.exp (touchPairOutEnergy (· * ·) (fun _ _ => mul_comm _ _) β D L
            (isingOutVal (D := D) (L := L) q0 extL τ)) *
          isingZ E_D (fun e => β * edgeValProd (fun u => sqrtComp (Function.update rD ixD a u)) e)
            (fun u => bτ u * sqrtComp (Function.update rD ixD a u)))
      = Real.exp (touchPairOutEnergy (· * ·) (fun _ _ => mul_comm _ _) β D L
          (isingOutVal (D := D) (L := L) q0 extL τ)) *
        (isingZ E_D (fun e => β * edgeValProd (fun u => sqrtComp (Function.update rD ixD b u)) e)
            (fun u => c_ref u * sqrtComp (Function.update rD ixD b u)) *
          isingZ E_D (fun e => β * edgeValProd (fun u => sqrtComp (Function.update rD ixD a u)) e)
            (fun u => bτ u * sqrtComp (Function.update rD ixD a u))) := by ring
    _ ≤ Real.exp (touchPairOutEnergy (· * ·) (fun _ _ => mul_comm _ _) β D L
          (isingOutVal (D := D) (L := L) q0 extL τ)) *
        (isingZ E_D (fun e => β * edgeValProd (fun u => sqrtComp (Function.update rD ixD a u)) e)
            (fun u => c_ref u * sqrtComp (Function.update rD ixD a u)) *
          isingZ E_D (fun e => β * edgeValProd (fun u => sqrtComp (Function.update rD ixD b u)) e)
            (fun u => bτ u * sqrtComp (Function.update rD ixD b u))) :=
        mul_le_mul_of_nonneg_left hslice (Real.exp_pos _).le
    _ = isingZ E_D (fun e => β * edgeValProd (fun u => sqrtComp (Function.update rD ixD a u)) e)
          (fun u => c_ref u * sqrtComp (Function.update rD ixD a u)) *
        (Real.exp (touchPairOutEnergy (· * ·) (fun _ _ => mul_comm _ _) β D L
            (isingOutVal (D := D) (L := L) q0 extL τ)) *
          isingZ E_D (fun e => β * edgeValProd (fun u => sqrtComp (Function.update rD ixD b u)) e)
            (fun u => bτ u * sqrtComp (Function.update rD ixD b u))) := by ring

/-! #### 5B. Planar Conditioned Factorization & Aligned-on-`D` Ratio Bound -/

private def pairDot2 (a b : ℝ × ℝ) : ℝ :=
  a.1 * b.1 + a.2 * b.2

private lemma pairDot2_symm (a b : ℝ × ℝ) : pairDot2 a b = pairDot2 b a := by
  unfold pairDot2; ring

private lemma sqrt_sum_pair_sq_le_card {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (f : ι → ℝ × ℝ) (hf : ∀ y ∈ S, (f y).1 ^ 2 + (f y).2 ^ 2 ≤ 1) :
    Real.sqrt ((∑ y ∈ S, (f y).1) ^ 2 + (∑ y ∈ S, (f y).2) ^ 2) ≤ (S.card : ℝ) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert y₀ S hy₀ ih =>
      have hfS : ∀ y ∈ S, (f y).1 ^ 2 + (f y).2 ^ 2 ≤ 1 :=
        fun y hy => hf y (Finset.mem_insert_of_mem hy)
      have h1 : (f y₀).1 ^ 2 + (f y₀).2 ^ 2 ≤ 1 := hf y₀ (Finset.mem_insert_self y₀ S)
      have hih := ih hfS
      let X := ∑ y ∈ S, (f y).1
      let Y := ∑ y ∈ S, (f y).2
      let R := Real.sqrt (X ^ 2 + Y ^ 2)
      have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
      have hR_sq : R ^ 2 = X ^ 2 + Y ^ 2 := Real.sq_sqrt (by positivity)
      have hcs : ((f y₀).1 * X + (f y₀).2 * Y) ^ 2 ≤ R ^ 2 := by
        nlinarith [sq_nonneg ((f y₀).1 * Y - (f y₀).2 * X), h1, hR_sq]
      have hdot : (f y₀).1 * X + (f y₀).2 * Y ≤ R :=
        (abs_le_of_sq_le_sq' hcs hR_nn).2
      rw [Finset.sum_insert hy₀, Finset.sum_insert hy₀, Finset.card_insert_of_notMem hy₀]
      push_cast
      refine (Real.sqrt_le_left (by positivity)).mpr ?_
      change ((f y₀).1 + X) ^ 2 + ((f y₀).2 + Y) ^ 2 ≤ ((S.card : ℝ) + 1) ^ 2
      have hstep : ((f y₀).1 + X) ^ 2 + ((f y₀).2 + Y) ^ 2 ≤ (R + 1) ^ 2 := by
        nlinarith [h1, hR_sq, hdot]
      have hR_le : (R + 1) ^ 2 ≤ ((S.card : ℝ) + 1) ^ 2 := by
        nlinarith [hih, hR_nn]
      exact hstep.trans hR_le

private def planarOutVal {D L : Finset (Site d)} (f : Site d → ℝ) (extL : Bool)
    (φ : OutSites D L → ℝ) (z : Site d) : ℝ × ℝ :=
  if hzD : z ∈ D then (0, 0)
  else if hzL : z ∈ L then
    (f z * Real.cos (φ ⟨⟨z, hzL⟩, hzD⟩), f z * Real.sin (φ ⟨⟨z, hzL⟩, hzD⟩))
  else if extL then (1, 0) else (0, 0)

private lemma planarOutVal_update_mem {D L : Finset (Site d)} (f : Site d → ℝ) (extL : Bool)
    (φ : OutSites D L → ℝ) {x : Site d} (hx : x ∈ D) (s : ℝ) :
    planarOutVal (D := D) (L := L) (Function.update f x s) extL φ =
      planarOutVal (D := D) (L := L) f extL φ := by
  ext z <;>
  · by_cases hzD : z ∈ D
    · simp [planarOutVal, hzD]
    · have hzx : z ≠ x := fun h => hzD (h ▸ hx)
      simp [planarOutVal, hzD, hzx]

private def planarCondVec (β : ℝ) {D L : Finset (Site d)} (f : Site d → ℝ) (extL : Bool)
    (φ : OutSites D L → ℝ) (u : D) : ℝ × ℝ :=
  (β * ∑ y ∈ nnNeighbors u.1 \ D, (planarOutVal (D := D) (L := L) f extL φ y).1,
   β * ∑ y ∈ nnNeighbors u.1 \ D, (planarOutVal (D := D) (L := L) f extL φ y).2)

private def planarCondMagOfVec (B : ℝ × ℝ) : ℝ :=
  Real.sqrt (B.1 ^ 2 + B.2 ^ 2)

private def planarCondAngleOfVec (B : ℝ × ℝ) : ℝ :=
  Classical.choose (CapsProof.exists_polar_two B.1 B.2)

private def planarCondMag (β : ℝ) {D L : Finset (Site d)} (f : Site d → ℝ) (extL : Bool)
    (φ : OutSites D L → ℝ) (u : D) : ℝ :=
  planarCondMagOfVec (planarCondVec β (D := D) (L := L) f extL φ u)

private def planarCondAngle (β : ℝ) {D L : Finset (Site d)} (f : Site d → ℝ) (extL : Bool)
    (φ : OutSites D L → ℝ) (u : D) : ℝ :=
  planarCondAngleOfVec (planarCondVec β (D := D) (L := L) f extL φ u)

private lemma planarCondMag_le {β : ℝ} (hβ : 0 ≤ β) {D L : Finset (Site d)}
    (f : Site d → ℝ) (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1) (extL : Bool)
    (φ : OutSites D L → ℝ) (u : D) :
    0 ≤ planarCondMag β (D := D) (L := L) f extL φ u ∧
      planarCondMag β (D := D) (L := L) f extL φ u ≤ ampBdryCoeff β D true u := by
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  unfold planarCondMag planarCondMagOfVec planarCondVec ampBdryCoeff
  simp only [↓reduceIte]
  have hsq : (β * ∑ y ∈ nnNeighbors u.1 \ D, (planarOutVal (D := D) (L := L) f extL φ y).1) ^ 2 +
      (β * ∑ y ∈ nnNeighbors u.1 \ D, (planarOutVal (D := D) (L := L) f extL φ y).2) ^ 2 =
      β ^ 2 * ((∑ y ∈ nnNeighbors u.1 \ D, (planarOutVal (D := D) (L := L) f extL φ y).1) ^ 2 +
        (∑ y ∈ nnNeighbors u.1 \ D, (planarOutVal (D := D) (L := L) f extL φ y).2) ^ 2) := by
    ring
  rw [hsq, Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ]
  refine mul_le_mul_of_nonneg_left (sqrt_sum_pair_sq_le_card _ _ fun y hy => ?_) hβ
  have hyD : y ∉ D := (Finset.mem_sdiff.mp hy).2
  unfold planarOutVal
  simp only [hyD, ↓reduceDIte]
  by_cases hyL : y ∈ L
  · simp only [hyL, ↓reduceDIte]
    have hcs := Real.cos_sq_add_sin_sq (φ ⟨⟨y, hyL⟩, hyD⟩)
    have hfy_sq : f y ^ 2 ≤ 1 := by nlinarith [(hf y).1, (hf y).2]
    nlinarith [hcs, hfy_sq]
  · simp only [hyL, ↓reduceDIte]
    cases extL <;> norm_num

private lemma planarEnergy_cond_split (β : ℝ) {D L : Finset (Site d)} (hDL : D ⊆ L)
    (f : Site d → ℝ) (extL : Bool) (θ : D → ℝ) (φ : OutSites D L → ℝ) :
    planarEnergy (internalEdgesSub L)
      (fun e => β * edgeValProd (fun v : L => f v.1) e)
      (fun v : L => ampBdryCoeff β L extL v * f v.1) 0
      (splitSubFun hDL (θ, φ)) =
    touchPairOutEnergy pairDot2 pairDot2_symm β D L
        (planarOutVal (D := D) (L := L) f extL φ) +
      planarEnergy (internalEdgesSub D)
        (fun e => β * edgeValProd (fun u : D => f u.1) e)
        (fun u : D => planarCondMag β (D := D) (L := L) f extL φ u * f u.1)
        (planarCondAngle β (D := D) (L := L) f extL φ) θ := by
  let vOf : Site d → ℝ × ℝ := fun z =>
    if hzD : z ∈ D then (f z * Real.cos (θ ⟨z, hzD⟩), f z * Real.sin (θ ⟨z, hzD⟩))
    else planarOutVal (D := D) (L := L) f extL φ z
  have hEL : planarEnergy (internalEdgesSub L)
      (fun e => β * edgeValProd (fun v : L => f v.1) e)
      (fun v : L => ampBdryCoeff β L extL v * f v.1) 0
      (splitSubFun hDL (θ, φ)) =
      touchPairEnergy pairDot2 pairDot2_symm β L vOf := by
    have hvL : ∀ w : L, vOf w.1 =
        (f w.1 * Real.cos (splitSubFun hDL (θ, φ) w),
         f w.1 * Real.sin (splitSubFun hDL (θ, φ) w)) := by
      intro w
      by_cases hwD : w.1 ∈ D
      · simp [vOf, splitSubFun, hwD]
      · simp [vOf, planarOutVal, splitSubFun, hwD, w.2]
    have hvOut : ∀ y ∉ L, vOf y = if extL then (1, 0) else (0, 0) := by
      intro y hyL
      have hyD : y ∉ D := fun hyD => hyL (hDL hyD)
      simp [vOf, planarOutVal, hyD, hyL]
    rw [touchPairEnergy_eq_internal_add_bdry]
    unfold planarEnergy
    congr 1
    · refine Finset.sum_congr rfl fun e _ => Sym2.ind (fun u w => ?_) e
      simp only [Sym2.lift_mk, hvL u, hvL w, pairDot2, edgeValProd, edgeCos]
      rw [Real.cos_sub]; ring
    · refine Finset.sum_congr rfl fun w _ => ?_
      have hsum : (∑ y ∈ nnNeighbors w.1 \ L, pairDot2 (vOf w.1) (vOf y)) =
          (vOf w.1).1 * (if extL then ((nnNeighbors w.1 \ L).card : ℝ) else 0) := by
        have hc : (∑ y ∈ nnNeighbors w.1 \ L, pairDot2 (vOf w.1) (vOf y)) =
            ∑ _y ∈ nnNeighbors w.1 \ L, (if extL then (vOf w.1).1 else 0) := by
          refine Finset.sum_congr rfl fun y hy => ?_
          rw [hvOut y (Finset.mem_sdiff.mp hy).2]
          cases extL <;> simp [pairDot2]
        rw [hc]
        cases extL <;> simp [mul_comm]
      rw [hsum, hvL w]
      unfold ampBdryCoeff
      cases extL
      · simp
      · simp; ring
  have hED : touchPairEnergy pairDot2 pairDot2_symm β D vOf =
      planarEnergy (internalEdgesSub D)
        (fun e => β * edgeValProd (fun u : D => f u.1) e)
        (fun u : D => planarCondMag β (D := D) (L := L) f extL φ u * f u.1)
        (planarCondAngle β (D := D) (L := L) f extL φ) θ := by
    have hvD : ∀ u : D, vOf u.1 = (f u.1 * Real.cos (θ u), f u.1 * Real.sin (θ u)) :=
      fun u => by simp [vOf, u.2]
    have hvOut : ∀ y ∉ D, vOf y = planarOutVal (D := D) (L := L) f extL φ y :=
      fun y hyD => by simp [vOf, hyD]
    rw [touchPairEnergy_eq_internal_add_bdry]
    unfold planarEnergy
    congr 1
    · refine Finset.sum_congr rfl fun e _ => Sym2.ind (fun u w => ?_) e
      simp only [Sym2.lift_mk, hvD u, hvD w, pairDot2, edgeValProd, edgeCos]
      rw [Real.cos_sub]; ring
    · refine Finset.sum_congr rfl fun u _ => ?_
      let B := planarCondVec β (D := D) (L := L) f extL φ u
      have hB1 : B.1 = planarCondMag β (D := D) (L := L) f extL φ u *
          Real.cos (planarCondAngle β (D := D) (L := L) f extL φ u) :=
        (Classical.choose_spec (CapsProof.exists_polar_two B.1 B.2)).1
      have hB2 : B.2 = planarCondMag β (D := D) (L := L) f extL φ u *
          Real.sin (planarCondAngle β (D := D) (L := L) f extL φ u) :=
        (Classical.choose_spec (CapsProof.exists_polar_two B.1 B.2)).2
      have hsum : β * (∑ y ∈ nnNeighbors u.1 \ D, pairDot2 (vOf u.1) (vOf y)) =
          f u.1 * (B.1 * Real.cos (θ u) + B.2 * Real.sin (θ u)) := by
        have hc : (∑ y ∈ nnNeighbors u.1 \ D, pairDot2 (vOf u.1) (vOf y)) =
            ∑ y ∈ nnNeighbors u.1 \ D,
              ((f u.1 * Real.cos (θ u)) * (planarOutVal (D := D) (L := L) f extL φ y).1 +
               (f u.1 * Real.sin (θ u)) * (planarOutVal (D := D) (L := L) f extL φ y).2) := by
          refine Finset.sum_congr rfl fun y hy => ?_
          rw [hvD u, hvOut y (Finset.mem_sdiff.mp hy).2]; rfl
        rw [hc, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        dsimp [B, planarCondVec]; ring
      rw [hsum, hB1, hB2, Real.cos_sub]; ring
  rw [hEL, touchPairEnergy_subset_split _ _ β hDL vOf
      (planarOutVal (D := D) (L := L) f extL φ) (fun z hzD => by simp [vOf, hzD]),
    hED, add_comm]

/-- Aligned-on-`D` transverse planar ratio inequality (`g = sqrtComp`):
`Z_planar_D^aligned(b) * Z_planar_L(a) ≤ Z_planar_D^aligned(a) * Z_planar_L(b)` for `a ≤ b` in `(0, 1)`. -/
private lemma planarZ_aligned_subset_ratio_sqrt {D L : Finset (Site d)} (hDL : D ⊆ L)
    {β : ℝ} (hβ : 0 ≤ β) (extL : Bool)
    (r : Site d → ℝ) (hr : ∀ z, r z ∈ Set.Ioo (0 : ℝ) 1)
    {x : Site d} (hx : x ∈ D) {a b : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hab : a ≤ b) :
    let rD := fun u : D => r u.1
    let rL := fun v : L => r v.1
    let ixD : D := ⟨x, hx⟩
    let ixL : L := ⟨x, hDL hx⟩
    planarZ (internalEdgesSub D)
        (fun e => β * edgeValProd (fun u => sqrtComp (Function.update rD ixD b u)) e)
        (fun u => ampBdryCoeff β D true u * sqrtComp (Function.update rD ixD b u)) 0 *
      planarZ (internalEdgesSub L)
        (fun e => β * edgeValProd (fun v => sqrtComp (Function.update rL ixL a v)) e)
        (fun v => ampBdryCoeff β L extL v * sqrtComp (Function.update rL ixL a v)) 0 ≤
    planarZ (internalEdgesSub D)
        (fun e => β * edgeValProd (fun u => sqrtComp (Function.update rD ixD a u)) e)
        (fun u => ampBdryCoeff β D true u * sqrtComp (Function.update rD ixD a u)) 0 *
      planarZ (internalEdgesSub L)
        (fun e => β * edgeValProd (fun v => sqrtComp (Function.update rL ixL b v)) e)
        (fun v => ampBdryCoeff β L extL v * sqrtComp (Function.update rL ixL b v)) 0 := by
  intro rD rL ixD ixL
  let E_D := internalEdgesSub D
  let E_L := internalEdgesSub L
  let c_ref := ampBdryCoeff β D true
  let q0 : Site d → ℝ := fun z => sqrtComp (r z)
  have hq0_bd : ∀ z : Site d, 0 ≤ q0 z ∧ q0 z ≤ 1 := fun z =>
    ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (by nlinarith [(hr z).1, (hr z).2])⟩
  let F : ℝ → (D → ℝ) × (OutSites D L → ℝ) → ℝ := fun s p =>
    Real.exp (planarEnergy E_L
      (fun e => β * edgeValProd (fun v => sqrtComp (Function.update rL ixL s v)) e)
      (fun v => ampBdryCoeff β L extL v * sqrtComp (Function.update rL ixL s v)) 0
      (splitSubFun hDL p))
  have hF_int : ∀ s : ℝ,
      Integrable (F s) ((angleProdMeasure D).prod (angleProdMeasure (OutSites D L))) := by
    intro s
    let J_s : Sym2 L → ℝ :=
      fun e => β * edgeValProd (fun v => sqrtComp (Function.update rL ixL s v)) e
    let h_s : L → ℝ :=
      fun v => ampBdryCoeff β L extL v * sqrtComp (Function.update rL ixL s v)
    have hcont : Continuous (fun ψ : L → ℝ => Real.exp (planarEnergy E_L J_s h_s 0 ψ)) :=
      Real.continuous_exp.comp (CapsProof.continuous_planarEnergy_full _ _ _ _)
    let B : ℝ := (∑ e ∈ E_L, |J_s e|) + ∑ v : L, |h_s v|
    exact Integrable.of_bound (hcont.comp (continuous_splitSubFun hDL)).aestronglyMeasurable
      (Real.exp B)
      (Eventually.of_forall fun p => by
        dsimp only [F]
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr
          ((le_abs_self _).trans (CapsProof.abs_planarEnergy_full_le _ _ _ _ _)))
  have hZL_eq : ∀ s : ℝ,
      planarZ E_L
        (fun e => β * edgeValProd (fun v => sqrtComp (Function.update rL ixL s v)) e)
        (fun v => ampBdryCoeff β L extL v * sqrtComp (Function.update rL ixL s v)) 0 =
      ∫ φ : OutSites D L → ℝ, (∫ θ : D → ℝ, F s (θ, φ) ∂(angleProdMeasure D))
        ∂(angleProdMeasure (OutSites D L)) := by
    intro s
    unfold planarZ
    have hcont : Continuous (fun ψ : L → ℝ =>
        Real.exp (planarEnergy E_L
          (fun e => β * edgeValProd (fun v => sqrtComp (Function.update rL ixL s v)) e)
          (fun v => ampBdryCoeff β L extL v * sqrtComp (Function.update rL ixL s v)) 0 ψ)) :=
      Real.continuous_exp.comp (CapsProof.continuous_planarEnergy_full _ _ _ _)
    rw [← map_splitAngle_eq hDL,
      integral_map (continuous_splitSubFun hDL).measurable.aemeasurable
        (by rw [map_splitAngle_eq hDL]; exact hcont.aestronglyMeasurable),
      integral_prod_symm _ (hF_int s)]
  have hslice_eq : ∀ (s : ℝ) (φ : OutSites D L → ℝ),
      (∫ θ : D → ℝ, F s (θ, φ) ∂(angleProdMeasure D)) =
      Real.exp (touchPairOutEnergy pairDot2 pairDot2_symm β D L
        (planarOutVal (D := D) (L := L) q0 extL φ)) *
      planarZ E_D
        (fun e => β * edgeValProd (fun u => sqrtComp (Function.update rD ixD s u)) e)
        (fun u => planarCondMag β (D := D) (L := L) q0 extL φ u *
          sqrtComp (Function.update rD ixD s u))
        (planarCondAngle β (D := D) (L := L) q0 extL φ) := by
    intro s φ
    have hupL_pt : ∀ v : L,
        Function.update q0 x (sqrtComp s) v.1 = sqrtComp (Function.update rL ixL s v) := by
      intro v; by_cases hv : v = ixL
      · subst hv; simp [q0, rL, ixL]
      · have hv' : v.1 ≠ x := fun h => hv (Subtype.ext h)
        simp [q0, rL, hv, hv']
    have hupL : (fun v : L => Function.update q0 x (sqrtComp s) v.1) =
        (fun v : L => sqrtComp (Function.update rL ixL s v)) := funext hupL_pt
    have hupD_pt : ∀ u : D,
        Function.update q0 x (sqrtComp s) u.1 = sqrtComp (Function.update rD ixD s u) := by
      intro u; by_cases hu : u = ixD
      · subst hu; simp [q0, rD, ixD]
      · have hu' : u.1 ≠ x := fun h => hu (Subtype.ext h)
        simp [q0, rD, hu, hu']
    have hupD : (fun u : D => Function.update q0 x (sqrtComp s) u.1) =
        (fun u : D => sqrtComp (Function.update rD ixD s u)) := funext hupD_pt
    have hout := planarOutVal_update_mem (D := D) (L := L) q0 extL φ hx (sqrtComp s)
    have hvec : planarCondVec β (D := D) (L := L) (Function.update q0 x (sqrtComp s)) extL φ =
        planarCondVec β (D := D) (L := L) q0 extL φ := by
      ext u <;> simp [planarCondVec, hout]
    have hmag : planarCondMag β (D := D) (L := L) (Function.update q0 x (sqrtComp s)) extL φ =
        planarCondMag β (D := D) (L := L) q0 extL φ :=
      funext fun u => congrArg planarCondMagOfVec (congrFun hvec u)
    have hang : planarCondAngle β (D := D) (L := L) (Function.update q0 x (sqrtComp s)) extL φ =
        planarCondAngle β (D := D) (L := L) q0 extL φ :=
      funext fun u => congrArg planarCondAngleOfVec (congrFun hvec u)
    have hpt : ∀ θ : D → ℝ,
        F s (θ, φ) =
          Real.exp (touchPairOutEnergy pairDot2 pairDot2_symm β D L
            (planarOutVal (D := D) (L := L) q0 extL φ)) *
          Real.exp (planarEnergy E_D
            (fun e => β * edgeValProd (fun u => sqrtComp (Function.update rD ixD s u)) e)
            (fun u => planarCondMag β (D := D) (L := L) q0 extL φ u *
              sqrtComp (Function.update rD ixD s u))
            (planarCondAngle β (D := D) (L := L) q0 extL φ) θ) := by
      intro θ
      have hsp := planarEnergy_cond_split β hDL (Function.update q0 x (sqrtComp s)) extL θ φ
      simp only [hupL_pt, hupD_pt, hout, hmag, hang] at hsp
      dsimp only [F, E_L, E_D]
      rw [hsp, Real.exp_add]
    simp_rw [hpt, integral_const_mul]
    rfl
  set ZD_b := planarZ E_D
    (fun e => β * edgeValProd (fun u => sqrtComp (Function.update rD ixD b u)) e)
    (fun u => c_ref u * sqrtComp (Function.update rD ixD b u)) 0
  set ZD_a := planarZ E_D
    (fun e => β * edgeValProd (fun u => sqrtComp (Function.update rD ixD a u)) e)
    (fun u => c_ref u * sqrtComp (Function.update rD ixD a u)) 0
  change ZD_b * planarZ E_L _ _ 0 ≤ ZD_a * planarZ E_L _ _ 0
  rw [hZL_eq a, hZL_eq b, ← integral_const_mul, ← integral_const_mul]
  refine integral_mono
    (((hF_int a).integral_prod_right).const_mul ZD_b)
    (((hF_int b).integral_prod_right).const_mul ZD_a)
    fun φ => ?_
  dsimp only
  rw [hslice_eq a φ, hslice_eq b φ]
  let bφ := planarCondMag β (D := D) (L := L) q0 extL φ
  let αφ := planarCondAngle β (D := D) (L := L) q0 extL φ
  have hbφ_nn : ∀ u : D, 0 ≤ bφ u := fun u => (planarCondMag_le hβ q0 hq0_bd extL φ u).1
  have hbφ_le : ∀ u : D, bφ u ≤ c_ref u := fun u => (planarCondMag_le hβ q0 hq0_bd extL φ u).2
  have hq_eq : (sqrtComp : ℝ → ℝ) = qFun := rfl
  have hslice :
      ZD_b * planarZ E_D
          (fun e => β * edgeValProd (fun u => sqrtComp (Function.update rD ixD a u)) e)
          (fun u => bφ u * sqrtComp (Function.update rD ixD a u)) αφ ≤
      ZD_a * planarZ E_D
          (fun e => β * edgeValProd (fun u => sqrtComp (Function.update rD ixD b u)) e)
          (fun u => bφ u * sqrtComp (Function.update rD ixD b u)) αφ := by
    dsimp only [ZD_b, ZD_a]
    simp only [hq_eq]
    refine ratio_le_of_log_deriv_le ha hb hab
      (fun _ _ => planarZ_pos_all _ _ _ _)
      (fun _ _ => planarZ_pos_all _ _ _ _)
      (fun s hs => by
        have hrs : ∀ u : D, 0 < Function.update rD ixD s u ∧ Function.update rD ixD s u < 1 :=
          fun u => by by_cases hu : u = ixD <;> [simpa [hu] using hs; simpa [hu] using hr u.1]
        have hd := FKProof.hasDerivAt_log_planarZ_q_field E_D β c_ref 0
          (Function.update rD ixD s) hrs ixD
        simpa only [Function.update_self, Function.update_idem] using hd)
      (fun s hs => by
        have hrs : ∀ u : D, 0 < Function.update rD ixD s u ∧ Function.update rD ixD s u < 1 :=
          fun u => by by_cases hu : u = ixD <;> [simpa [hu] using hs; simpa [hu] using hr u.1]
        have hd := FKProof.hasDerivAt_log_planarZ_q_field E_D β bφ αφ
          (Function.update rD ixD s) hrs ixD
        simpa only [Function.update_self, Function.update_idem] using hd)
      (fun s hs => by
        have hrs : ∀ u : D, 0 < Function.update rD ixD s u ∧ Function.update rD ixD s u < 1 :=
          fun u => by by_cases hu : u = ixD <;> [simpa [hu] using hs; simpa [hu] using hr u.1]
        simpa only [Function.update_self] using
          FKProof.transverse_deriv_planar_ge_ref E_D hβ bφ c_ref αφ hbφ_nn hbφ_le
            (Function.update rD ixD s) hrs ixD)
  set cOut := Real.exp (touchPairOutEnergy pairDot2 pairDot2_symm β D L
    (planarOutVal (D := D) (L := L) q0 extL φ))
  calc ZD_b * (cOut * planarZ E_D
          (fun e => β * edgeValProd (fun u => sqrtComp (Function.update rD ixD a u)) e)
          (fun u => bφ u * sqrtComp (Function.update rD ixD a u)) αφ)
      = cOut * (ZD_b * planarZ E_D
          (fun e => β * edgeValProd (fun u => sqrtComp (Function.update rD ixD a u)) e)
          (fun u => bφ u * sqrtComp (Function.update rD ixD a u)) αφ) := by ring
    _ ≤ cOut * (ZD_a * planarZ E_D
          (fun e => β * edgeValProd (fun u => sqrtComp (Function.update rD ixD b u)) e)
          (fun u => bφ u * sqrtComp (Function.update rD ixD b u)) αφ) :=
        mul_le_mul_of_nonneg_left hslice (Real.exp_pos _).le
    _ = ZD_a * (cOut * planarZ E_D
          (fun e => β * edgeValProd (fun u => sqrtComp (Function.update rD ixD b u)) e)
          (fun u => bφ u * sqrtComp (Function.update rD ixD b u)) αφ) := by ring

/-! ### 6. Combined Subset Likelihood-Ratio Inequalities & Sequential Quantile Order -/

private lemma rawAmpWeight_subset_upper_ratio_Ioo {n : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {D L : Finset (Site d)} (hDL : D ⊆ L) (up : Bool)
    (r : Site d → ℝ) (hr : ∀ z, r z ∈ Set.Ioo (0 : ℝ) 1)
    {x : Site d} (hx : x ∈ D) {a b : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hab : a ≤ b) :
    rawAmpWeight n β L up (fun v => Function.update r x b v.1) *
      rawAmpWeight n β D true (fun u => Function.update r x a u.1) ≤
    rawAmpWeight n β L up (fun v => Function.update r x a v.1) *
      rawAmpWeight n β D true (fun u => Function.update r x b u.1) := by
  let rD := fun u : D => r u.1
  let rL := fun v : L => r v.1
  let ixD : D := ⟨x, hx⟩
  let ixL : L := ⟨x, hDL hx⟩
  have hupL : ∀ s : ℝ, (fun v : L => Function.update r x s v.1) = Function.update rL ixL s := by
    intro s; ext v; by_cases hv : v = ixL
    · subst hv; simp [rL, ixL]
    · have hv' : v.1 ≠ x := fun h => hv (Subtype.ext h)
      simp [rL, hv, hv']
  have hupD : ∀ s : ℝ, (fun u : D => Function.update r x s u.1) = Function.update rD ixD s := by
    intro s; ext u; by_cases hu : u = ixD
    · subst hu; simp [rD, ixD]
    · have hu' : u.1 ≠ x := fun h => hu (Subtype.ext h)
      simp [rD, hu, hu']
  rw [hupL b, hupD a, hupL a, hupD b]
  have hlong := isingZ_aligned_subset_ratio_id hDL hβ up r hr hx ha hb hab
  have h0D : ∀ s : ℝ,
      (fun u : D => ampBdryCoeff β D (!true) u * sqrtComp (Function.update rD ixD s u)) = 0 := by
    intro s; ext u; simp [ampBdryCoeff]
  unfold rawAmpWeight
  simp only [h0D]
  by_cases hn : n = 2 <;> simp only [hn, ↓reduceIte]
  · have htrans := isingZ_free_subset_ratio_sqrt hDL hβ (ampBdryCoeff β L (!up))
      (ampBdryCoeff_nonneg hβ L (!up)) r hr hx ha hb hab
    rw [mul_mul_mul_comm, mul_mul_mul_comm _ _ (isingZ _ _ (fun u => _ * Function.update rD ixD b u))]
    exact mul_le_mul hlong htrans
      (mul_nonneg (isingZ_pos _ _ _).le (isingZ_pos _ _ _).le)
      (mul_nonneg (isingZ_pos _ _ _).le (isingZ_pos _ _ _).le)
  · have htrans := planarZ_free_subset_ratio_sqrt hDL hβ (ampBdryCoeff β L (!up))
      (ampBdryCoeff_nonneg hβ L (!up)) r hr hx ha hb hab
    rw [mul_mul_mul_comm, mul_mul_mul_comm _ _ (isingZ _ _ (fun u => _ * Function.update rD ixD b u))]
    exact mul_le_mul hlong htrans
      (mul_nonneg (planarZ_pos_all _ _ _ _).le (planarZ_pos_all _ _ _ _).le)
      (mul_nonneg (isingZ_pos _ _ _).le (isingZ_pos _ _ _).le)

private lemma rawAmpWeight_subset_lower_ratio_Ioo {n : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {D L : Finset (Site d)} (hDL : D ⊆ L) (up : Bool)
    (r : Site d → ℝ) (hr : ∀ z, r z ∈ Set.Ioo (0 : ℝ) 1)
    {x : Site d} (hx : x ∈ D) {a b : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hab : a ≤ b) :
    rawAmpWeight n β D false (fun u => Function.update r x b u.1) *
      rawAmpWeight n β L up (fun v => Function.update r x a v.1) ≤
    rawAmpWeight n β D false (fun u => Function.update r x a u.1) *
      rawAmpWeight n β L up (fun v => Function.update r x b v.1) := by
  let rD := fun u : D => r u.1
  let rL := fun v : L => r v.1
  let ixD : D := ⟨x, hx⟩
  let ixL : L := ⟨x, hDL hx⟩
  have hupL : ∀ s : ℝ, (fun v : L => Function.update r x s v.1) = Function.update rL ixL s := by
    intro s; ext v; by_cases hv : v = ixL
    · subst hv; simp [rL, ixL]
    · have hv' : v.1 ≠ x := fun h => hv (Subtype.ext h)
      simp [rL, hv, hv']
  have hupD : ∀ s : ℝ, (fun u : D => Function.update r x s u.1) = Function.update rD ixD s := by
    intro s; ext u; by_cases hu : u = ixD
    · subst hu; simp [rD, ixD]
    · have hu' : u.1 ≠ x := fun h => hu (Subtype.ext h)
      simp [rD, hu, hu']
  rw [hupD b, hupL a, hupD a, hupL b]
  have hlong := isingZ_free_subset_ratio_id hDL hβ (ampBdryCoeff β L up)
    (ampBdryCoeff_nonneg hβ L up) r hr hx ha hb hab
  have h0D : ∀ s : ℝ,
      (fun u : D => ampBdryCoeff β D false u * Function.update rD ixD s u) = 0 := by
    intro s; ext u; simp [ampBdryCoeff]
  unfold rawAmpWeight
  simp only [h0D, Bool.not_false]
  by_cases hn : n = 2 <;> simp only [hn, ↓reduceIte]
  · have htrans := isingZ_aligned_subset_ratio_sqrt hDL hβ (!up) r hr hx ha hb hab
    rw [mul_mul_mul_comm, mul_mul_mul_comm _ _ (isingZ _ _ (fun v => _ * Function.update rL ixL b v))]
    exact mul_le_mul hlong htrans
      (mul_nonneg (isingZ_pos _ _ _).le (isingZ_pos _ _ _).le)
      (mul_nonneg (isingZ_pos _ _ _).le (isingZ_pos _ _ _).le)
  · have htrans := planarZ_aligned_subset_ratio_sqrt hDL hβ (!up) r hr hx ha hb hab
    rw [mul_mul_mul_comm, mul_mul_mul_comm _ _ (isingZ _ _ (fun v => _ * Function.update rL ixL b v))]
    exact mul_le_mul hlong htrans
      (mul_nonneg (planarZ_pos_all _ _ _ _).le (planarZ_pos_all _ _ _ _).le)
      (mul_nonneg (isingZ_pos _ _ _).le (isingZ_pos _ _ _).le)

/-- General upper subset single-site likelihood-ratio inequality (`D ⊆ L`, arbitrary `up : Bool` on `L`,
`upper = true` on `D`). -/
theorem firstWeight_subset_upper_ratio {n : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {D L : Finset (Site d)} (hDL : D ⊆ L) (up : Bool)
    (u : Site d → ℝ) {x : Site d} (hx : x ∈ D) {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) :
    firstWeight n β L up (Function.update u x s₂) *
      firstWeight n β D true (Function.update u x s₁) ≤
    firstWeight n β L up (Function.update u x s₁) *
      firstWeight n β D true (Function.update u x s₂) := by
  let r₀ : Site d → ℝ := fun z => firstAmp n (u z)
  have hr₀ : ∀ z, r₀ z ∈ Set.Icc (0 : ℝ) 1 := fun z => firstAmp_mem_Icc n (u z)
  let a := firstAmp n s₁
  let b := firstAmp n s₂
  have ha : a ∈ Set.Icc (0 : ℝ) 1 := firstAmp_mem_Icc n s₁
  have hb : b ∈ Set.Icc (0 : ℝ) 1 := firstAmp_mem_Icc n s₂
  have hab : a ≤ b := monotone_firstAmp n hs
  have hrew : ∀ (Λ : Finset (Site d)) (flag : Bool) (t : ℝ),
      firstWeight n β Λ flag (Function.update u x t) =
        rawAmpWeight n β Λ flag (fun w => Function.update r₀ x (firstAmp n t) w.1) := by
    intro Λ flag t
    rw [firstWeight_eq_rawAmpWeight]
    refine congrArg (rawAmpWeight n β Λ flag) (funext fun w => ?_)
    by_cases hw : (w : Site d) = x
    · simp [hw]
    · simp [r₀, hw]
  rw [hrew L up s₂, hrew D true s₁, hrew L up s₁, hrew D true s₂]
  change rawAmpWeight n β L up (fun w => Function.update r₀ x b w.1) *
      rawAmpWeight n β D true (fun w => Function.update r₀ x a w.1) ≤
    rawAmpWeight n β L up (fun w => Function.update r₀ x a w.1) *
      rawAmpWeight n β D true (fun w => Function.update r₀ x b w.1)
  have hmem_upd : ∀ {c : ℝ}, c ∈ Set.Icc (0 : ℝ) 1 →
      ∀ (Λ : Finset (Site d)) (w : Λ), Function.update r₀ x c w.1 ∈ Set.Icc (0 : ℝ) 1 := by
    intro c hc Λ w
    by_cases hw : w.1 = x <;> [simpa [hw] using hc; simpa [hw] using hr₀ w.1]
  have hstep : ∀ m : ℕ,
      rawAmpWeight n β L up (fun w => ampSh m (Function.update r₀ x b w.1)) *
        rawAmpWeight n β D true (fun w => ampSh m (Function.update r₀ x a w.1)) ≤
      rawAmpWeight n β L up (fun w => ampSh m (Function.update r₀ x a w.1)) *
        rawAmpWeight n β D true (fun w => ampSh m (Function.update r₀ x b w.1)) := by
    intro m
    have hmap : ∀ (Λ : Finset (Site d)) (c : ℝ),
        (fun w : Λ => ampSh m (Function.update r₀ x c w.1)) =
          (fun w : Λ => Function.update (fun z => ampSh m (r₀ z)) x (ampSh m c) w.1) := by
      intro Λ c; ext w
      by_cases hw : w.1 = x <;> simp [hw]
    rw [hmap L b, hmap D a, hmap L a, hmap D b]
    exact rawAmpWeight_subset_upper_ratio_Ioo hβ hDL up
      (fun z => ampSh m (r₀ z)) (fun z => ampSh_mem_Ioo m (hr₀ z)) hx
      (ampSh_mem_Ioo m ha) (ampSh_mem_Ioo m hb) (ampSh_mono m hab)
  exact le_of_tendsto_of_tendsto
    ((tendsto_rawAmpWeight_ampSh n β L up _ (hmem_upd hb L)).mul
      (tendsto_rawAmpWeight_ampSh n β D true _ (hmem_upd ha D)))
    ((tendsto_rawAmpWeight_ampSh n β L up _ (hmem_upd ha L)).mul
      (tendsto_rawAmpWeight_ampSh n β D true _ (hmem_upd hb D)))
    (Eventually.of_forall hstep)

/-- General lower subset single-site likelihood-ratio inequality (`D ⊆ L`, `upper = false` on `D`,
arbitrary `up : Bool` on `L`). -/
theorem firstWeight_subset_lower_ratio {n : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {D L : Finset (Site d)} (hDL : D ⊆ L) (up : Bool)
    (u : Site d → ℝ) {x : Site d} (hx : x ∈ D) {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) :
    firstWeight n β D false (Function.update u x s₂) *
      firstWeight n β L up (Function.update u x s₁) ≤
    firstWeight n β D false (Function.update u x s₁) *
      firstWeight n β L up (Function.update u x s₂) := by
  let r₀ : Site d → ℝ := fun z => firstAmp n (u z)
  have hr₀ : ∀ z, r₀ z ∈ Set.Icc (0 : ℝ) 1 := fun z => firstAmp_mem_Icc n (u z)
  let a := firstAmp n s₁
  let b := firstAmp n s₂
  have ha : a ∈ Set.Icc (0 : ℝ) 1 := firstAmp_mem_Icc n s₁
  have hb : b ∈ Set.Icc (0 : ℝ) 1 := firstAmp_mem_Icc n s₂
  have hab : a ≤ b := monotone_firstAmp n hs
  have hrew : ∀ (Λ : Finset (Site d)) (flag : Bool) (t : ℝ),
      firstWeight n β Λ flag (Function.update u x t) =
        rawAmpWeight n β Λ flag (fun w => Function.update r₀ x (firstAmp n t) w.1) := by
    intro Λ flag t
    rw [firstWeight_eq_rawAmpWeight]
    refine congrArg (rawAmpWeight n β Λ flag) (funext fun w => ?_)
    by_cases hw : (w : Site d) = x
    · simp [hw]
    · simp [r₀, hw]
  rw [hrew D false s₂, hrew L up s₁, hrew D false s₁, hrew L up s₂]
  change rawAmpWeight n β D false (fun w => Function.update r₀ x b w.1) *
      rawAmpWeight n β L up (fun w => Function.update r₀ x a w.1) ≤
    rawAmpWeight n β D false (fun w => Function.update r₀ x a w.1) *
      rawAmpWeight n β L up (fun w => Function.update r₀ x b w.1)
  have hmem_upd : ∀ {c : ℝ}, c ∈ Set.Icc (0 : ℝ) 1 →
      ∀ (Λ : Finset (Site d)) (w : Λ), Function.update r₀ x c w.1 ∈ Set.Icc (0 : ℝ) 1 := by
    intro c hc Λ w
    by_cases hw : w.1 = x <;> [simpa [hw] using hc; simpa [hw] using hr₀ w.1]
  have hstep : ∀ m : ℕ,
      rawAmpWeight n β D false (fun w => ampSh m (Function.update r₀ x b w.1)) *
        rawAmpWeight n β L up (fun w => ampSh m (Function.update r₀ x a w.1)) ≤
      rawAmpWeight n β D false (fun w => ampSh m (Function.update r₀ x a w.1)) *
        rawAmpWeight n β L up (fun w => ampSh m (Function.update r₀ x b w.1)) := by
    intro m
    have hmap : ∀ (Λ : Finset (Site d)) (c : ℝ),
        (fun w : Λ => ampSh m (Function.update r₀ x c w.1)) =
          (fun w : Λ => Function.update (fun z => ampSh m (r₀ z)) x (ampSh m c) w.1) := by
      intro Λ c; ext w
      by_cases hw : w.1 = x <;> simp [hw]
    rw [hmap D b, hmap L a, hmap D a, hmap L b]
    exact rawAmpWeight_subset_lower_ratio_Ioo hβ hDL up
      (fun z => ampSh m (r₀ z)) (fun z => ampSh_mem_Ioo m (hr₀ z)) hx
      (ampSh_mem_Ioo m ha) (ampSh_mem_Ioo m hb) (ampSh_mono m hab)
  exact le_of_tendsto_of_tendsto
    ((tendsto_rawAmpWeight_ampSh n β D false _ (hmem_upd hb D)).mul
      (tendsto_rawAmpWeight_ampSh n β L up _ (hmem_upd ha L)))
    ((tendsto_rawAmpWeight_ampSh n β D false _ (hmem_upd ha D)).mul
      (tendsto_rawAmpWeight_ampSh n β L up _ (hmem_upd hb L)))
    (Eventually.of_forall hstep)

/-- Upper subset ratio comparison in the exact form required by
`CodingFKG.cubeSeqSample_le_of_subset_ratio`. -/
theorem firstWeight_upper_subset_ratio {n : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {D L : Finset (Site d)} (hDL : D ⊆ L) :
    ∀ u : Site d → ℝ, CodingFKG.InUnitBoxOn L u →
      ∀ i ∈ D, ∀ s₁ s₂ : ℝ, s₁ ∈ Set.Icc (0 : ℝ) 1 → s₂ ∈ Set.Icc (0 : ℝ) 1 → s₁ ≤ s₂ →
        firstWeight n β L true (Function.update u i s₂) *
          firstWeight n β D true (Function.update u i s₁) ≤
        firstWeight n β L true (Function.update u i s₁) *
          firstWeight n β D true (Function.update u i s₂) :=
  fun u _ _i hi _ _ _ _ hs => firstWeight_subset_upper_ratio hβ hDL true u hi hs

/-- Lower subset ratio comparison in the exact form required by
`CodingFKG.cubeSeqSample_ge_of_subset_ratio`. -/
theorem firstWeight_lower_subset_ratio {n : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {D L : Finset (Site d)} (hDL : D ⊆ L) :
    ∀ u : Site d → ℝ, CodingFKG.InUnitBoxOn L u →
      ∀ i ∈ D, ∀ s₁ s₂ : ℝ, s₁ ∈ Set.Icc (0 : ℝ) 1 → s₂ ∈ Set.Icc (0 : ℝ) 1 → s₁ ≤ s₂ →
        firstWeight n β D false (Function.update u i s₂) *
          firstWeight n β L false (Function.update u i s₁) ≤
        firstWeight n β D false (Function.update u i s₁) *
          firstWeight n β L false (Function.update u i s₂) :=
  fun u _ _i hi _ _ _ _ hs => firstWeight_subset_lower_ratio hβ hDL false u hi hs

/-- Same-volume lower-vs-upper ratio comparison on `D`. -/
theorem firstWeight_lower_upper_ratio {n : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (D : Finset (Site d)) :
    ∀ u : Site d → ℝ, CodingFKG.InUnitBoxOn D u →
      ∀ i ∈ D, ∀ s₁ s₂ : ℝ, s₁ ∈ Set.Icc (0 : ℝ) 1 → s₂ ∈ Set.Icc (0 : ℝ) 1 → s₁ ≤ s₂ →
        firstWeight n β D false (Function.update u i s₂) *
          firstWeight n β D true (Function.update u i s₁) ≤
        firstWeight n β D false (Function.update u i s₁) *
          firstWeight n β D true (Function.update u i s₂) :=
  fun u _ _i hi _ _ _ _ hs => firstWeight_subset_lower_ratio hβ (Finset.Subset.refl D) true u hi hs

/-! ### 7. Sequential Quantile Sample (`CodingFKG.cubeSeqSample`) Monotonicity & Sandwich Bounds -/

theorem continuous_cubeSeqSample_firstWeight (n : ℕ) (β : ℝ) (D : Finset (Site d))
    (upper : Bool) :
    Continuous (CodingFKG.cubeSeqSample D (firstWeight n β D upper)) :=
  CodingFKG.continuous_cubeSeqSample D
    (continuous_firstWeight n β D upper) (firstWeight_pos n β D upper)

theorem cubeSeqSample_firstWeight_mem_Icc (n : ℕ) (β : ℝ) (D : Finset (Site d))
    (upper : Bool) (q : Site d → ℝ) (y : Site d) :
    CodingFKG.cubeSeqSample D (firstWeight n β D upper) q y ∈ Set.Icc (0 : ℝ) 1 :=
  CodingFKG.cubeSeqSample_mem_Icc D
    (continuous_firstWeight n β D upper) (firstWeight_pos n β D upper) q y

/-- General nested bracket for `CodingFKG.cubeSeqSample` on `D ⊆ L` with arbitrary `up : Bool` on `L`:
for the same quantile field `q` and every `x ∈ D`,
`lower(D) ≤ sample(L, up) ≤ upper(D)`. -/
theorem cubeSeqSample_firstWeight_nested {n : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {D L : Finset (Site d)} (hDL : D ⊆ L) (up : Bool) (q : Site d → ℝ)
    {x : Site d} (hx : x ∈ D) :
    CodingFKG.cubeSeqSample D (firstWeight n β D false) q x ≤
      CodingFKG.cubeSeqSample L (firstWeight n β L up) q x ∧
    CodingFKG.cubeSeqSample L (firstWeight n β L up) q x ≤
      CodingFKG.cubeSeqSample D (firstWeight n β D true) q x := by
  refine ⟨?_, ?_⟩
  · exact CodingFKG.cubeSeqSample_ge_of_subset_ratio hDL
      (continuous_firstWeight n β D false)
      (continuous_firstWeight n β L up)
      (firstWeight_pos n β D false)
      (firstWeight_pos n β L up)
      (fun _ _ h => firstWeight_congr n β D false h)
      (firstWeight_lattice hβ D false)
      (fun u _ _i hi _ _ _ _ hs => firstWeight_subset_lower_ratio hβ hDL up u hi hs)
      q x hx
  · exact CodingFKG.cubeSeqSample_le_of_subset_ratio hDL
      (continuous_firstWeight n β D true)
      (continuous_firstWeight n β L up)
      (firstWeight_pos n β D true)
      (firstWeight_pos n β L up)
      (fun _ _ h => firstWeight_congr n β D true h)
      (firstWeight_lattice hβ D true)
      (fun u _ _i hi _ _ _ _ hs => firstWeight_subset_upper_ratio hβ hDL up u hi hs)
      q x hx

/-- Upper sequential quantile samples decrease as the volume grows (`D ⊆ L`):
`sample(L, true) ≤ sample(D, true)` at every `x ∈ D` for the same quantiles `q`. -/
theorem cubeSeqSample_firstWeight_upper_le {n : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {D L : Finset (Site d)} (hDL : D ⊆ L) (q : Site d → ℝ) {x : Site d} (hx : x ∈ D) :
    CodingFKG.cubeSeqSample L (firstWeight n β L true) q x ≤
      CodingFKG.cubeSeqSample D (firstWeight n β D true) q x :=
  (cubeSeqSample_firstWeight_nested hβ hDL true q hx).2

/-- Lower sequential quantile samples increase as the volume grows (`D ⊆ L`):
`sample(D, false) ≤ sample(L, false)` at every `x ∈ D` for the same quantiles `q`. -/
theorem cubeSeqSample_firstWeight_lower_le {n : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {D L : Finset (Site d)} (hDL : D ⊆ L) (q : Site d → ℝ) {x : Site d} (hx : x ∈ D) :
    CodingFKG.cubeSeqSample D (firstWeight n β D false) q x ≤
      CodingFKG.cubeSeqSample L (firstWeight n β L false) q x :=
  (cubeSeqSample_firstWeight_nested hβ hDL false q hx).1

/-- Lower sequential quantile samples lie below upper sequential quantile samples on `D`:
`sample(D, false) ≤ sample(D, true)` at every `x ∈ D` for the same quantiles `q`. -/
theorem cubeSeqSample_firstWeight_lower_le_upper {n : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (D : Finset (Site d)) (q : Site d → ℝ) {x : Site d} (hx : x ∈ D) :
    CodingFKG.cubeSeqSample D (firstWeight n β D false) q x ≤
      CodingFKG.cubeSeqSample D (firstWeight n β D true) q x :=
  (cubeSeqSample_firstWeight_nested hβ (Finset.Subset.refl D) true q hx).1

/-- Nested bracket pushed through `firstAmp n`. -/
theorem firstAmp_cubeSeqSample_nested {n : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {D L : Finset (Site d)} (hDL : D ⊆ L) (up : Bool) (q : Site d → ℝ)
    {x : Site d} (hx : x ∈ D) :
    firstAmp n (CodingFKG.cubeSeqSample D (firstWeight n β D false) q x) ≤
      firstAmp n (CodingFKG.cubeSeqSample L (firstWeight n β L up) q x) ∧
    firstAmp n (CodingFKG.cubeSeqSample L (firstWeight n β L up) q x) ≤
      firstAmp n (CodingFKG.cubeSeqSample D (firstWeight n β D true) q x) := by
  obtain ⟨h₁, h₂⟩ := cubeSeqSample_firstWeight_nested hβ hDL up q hx
  exact ⟨monotone_firstAmp n h₁, monotone_firstAmp n h₂⟩

theorem firstAmp_cubeSeqSample_upper_le {n : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {D L : Finset (Site d)} (hDL : D ⊆ L) (q : Site d → ℝ) {x : Site d} (hx : x ∈ D) :
    firstAmp n (CodingFKG.cubeSeqSample L (firstWeight n β L true) q x) ≤
      firstAmp n (CodingFKG.cubeSeqSample D (firstWeight n β D true) q x) :=
  monotone_firstAmp n (cubeSeqSample_firstWeight_upper_le hβ hDL q hx)

theorem firstAmp_cubeSeqSample_lower_le {n : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {D L : Finset (Site d)} (hDL : D ⊆ L) (q : Site d → ℝ) {x : Site d} (hx : x ∈ D) :
    firstAmp n (CodingFKG.cubeSeqSample D (firstWeight n β D false) q x) ≤
      firstAmp n (CodingFKG.cubeSeqSample L (firstWeight n β L false) q x) :=
  monotone_firstAmp n (cubeSeqSample_firstWeight_lower_le hβ hDL q hx)

theorem firstAmp_cubeSeqSample_lower_le_upper {n : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (D : Finset (Site d)) (q : Site d → ℝ) {x : Site d} (hx : x ∈ D) :
    firstAmp n (CodingFKG.cubeSeqSample D (firstWeight n β D false) q x) ≤
      firstAmp n (CodingFKG.cubeSeqSample D (firstWeight n β D true) q x) :=
  monotone_firstAmp n (cubeSeqSample_firstWeight_lower_le_upper hβ D q hx)

/-- Combined nested-volume and lower-vs-upper sequential quantile order for `0 < β` and
`n = 2 ∨ n = 3`: for `D ⊆ L`, common quantiles `q`, and every `x ∈ D`,
`lower(D) ≤ lower(L) ≤ upper(L) ≤ upper(D)`. -/
theorem firstWeight_sample_order {n : ℕ} (_hn : n = 2 ∨ n = 3) {β : ℝ} (hβ : 0 < β)
    {D L : Finset (Site d)} (hDL : D ⊆ L) (q : Site d → ℝ) {x : Site d} (hx : x ∈ D) :
    CodingFKG.cubeSeqSample L (firstWeight n β L true) q x ≤
      CodingFKG.cubeSeqSample D (firstWeight n β D true) q x ∧
    CodingFKG.cubeSeqSample D (firstWeight n β D false) q x ≤
      CodingFKG.cubeSeqSample L (firstWeight n β L false) q x ∧
    CodingFKG.cubeSeqSample D (firstWeight n β D false) q x ≤
      CodingFKG.cubeSeqSample D (firstWeight n β D true) q x ∧
    CodingFKG.cubeSeqSample L (firstWeight n β L false) q x ≤
      CodingFKG.cubeSeqSample L (firstWeight n β L true) q x :=
  ⟨cubeSeqSample_firstWeight_upper_le hβ.le hDL q hx,
   cubeSeqSample_firstWeight_lower_le hβ.le hDL q hx,
   cubeSeqSample_firstWeight_lower_le_upper hβ.le D q hx,
   cubeSeqSample_firstWeight_lower_le_upper hβ.le L q (hDL hx)⟩

end Sampling

end XYHeisenberg
