-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.Inheritance
public import XYHeisenberg.Proofs.LabelLaw
import all XYHeisenberg.Proofs.Sec4EmbeddedIsing
import all XYHeisenberg.Proofs.Sec3AmplitudeOrder
import all XYHeisenberg.Proofs.FKTools

/-! The uniform FK density bound of Section 9.
Wire the exterior to plus signs by a finite four-functions comparison.
Use the resulting continuous upper bounds before taking spatial averages.
-/

noncomputable section
open MeasureTheory Filter Topology Classical Finset
open scoped ENNReal BoundedContinuousFunction
namespace XYHeisenberg
namespace FKDensity
variable {d n : ℕ} {Λ : Finset (Site d)}

private abbrev Boundary (d : ℕ) := SignConfig d
private abbrev Mask (Λ : Finset (Site d)) := (touchingBonds Λ → Bool)
private def plus (d : ℕ) : Boundary d := fun _ => true

private def compatible (Λ : Finset (Site d)) (τ : Boundary d) (q : Mask Λ) :
    Finset (Λ → Bool) :=
  Finset.univ.filter fun s => ∀ e : touchingBonds Λ, q e = true →
    glueSign Λ s τ e.1.1 = glueSign Λ s τ (e.1.1 + unitStep e.1.2)

private lemma mem_compatible {q : Mask Λ} {τ : Boundary d} {s : Λ → Bool} :
    s ∈ compatible Λ τ q ↔ ∀ e : touchingBonds Λ, q e = true →
      glueSign Λ s τ e.1.1 = glueSign Λ s τ (e.1.1 + unitStep e.1.2) := by
  simp [compatible]

private def agree {X : Type*} (a b : X → Bool) : X → Bool :=
  fun x => a x == b x

private lemma agree_inv {X : Type*} (a b : X → Bool) : agree a (agree a b) = b := by
  funext i
  simp only [agree]
  cases a i <;> cases b i <;> rfl

private lemma agree_comm {X : Type*} (a b : X → Bool) : agree a b = agree b a := by
  funext i
  simp only [agree]
  cases a i <;> cases b i <;> rfl

private lemma agree_swap {X : Type*} {a b c d : X → Bool}
    (h : agree a b = agree c d) : agree a c = agree b d := by
  funext i
  have e := congrFun h i
  have bit : ∀ a b c d : Bool, (a == b) = (c == d) → (a == c) = (b == d) := by decide
  exact bit _ _ _ _ e

private lemma glue_agree (a b : Λ → Bool) (τ σ : Boundary d) :
    glueSign Λ (agree a b) (agree τ σ) =
      agree (glueSign Λ a τ) (glueSign Λ b σ) := by
  funext x
  by_cases hx : x ∈ Λ <;> simp [glueSign,agree,hx]

private lemma comp_agree {a b : Λ → Bool} {τ σ : Boundary d} {q : Mask Λ}
    (ha : a ∈ compatible Λ τ q) (hb : b ∈ compatible Λ σ q) :
    agree a b ∈ compatible Λ (agree τ σ) q := by
  apply mem_compatible.mpr
  intro e he
  rw [glue_agree]
  simp only [agree,mem_compatible.mp ha e he,mem_compatible.mp hb e he]

private lemma comp_mono {τ : Boundary d} {q r : Mask Λ}
    (h : bLe q r) : compatible Λ τ r ⊆ compatible Λ τ q :=
  fun _ hs => mem_compatible.mpr fun e he => mem_compatible.mp hs e (h e he)

private lemma agree_self {τ : Boundary d} : agree τ τ = plus d := by
  funext i
  simp [agree,plus]

private lemma agree_plus {τ : Boundary d} : agree τ (plus d) = τ := by
  funext i
  simp [agree,plus]

/-- The first output of the injection is the overlap. Relative to one fixed pair
with that overlap, both sign changes agree, so the second output is compatible
with every edge of the union and has plus exterior. -/
private lemma comp_holley (τ : Boundary d) (q r : Mask Λ) :
    (compatible Λ τ q).card * (compatible Λ (plus d) r).card ≤
      (compatible Λ (plus d) (bOr q r)).card * (compatible Λ τ (bAnd q r)).card := by
  let S := compatible Λ τ q ×ˢ compatible Λ (plus d) r
  let f := fun x : (Λ → Bool) × (Λ → Bool) => agree x.1 x.2
  have hex : ∀ u : Λ → Bool, ∃ y, u ∈ S.image f → y ∈ S ∧ f y = u := by
    intro u
    by_cases h : u ∈ S.image f
    · obtain ⟨y,hy,he⟩ := mem_image.mp h
      exact ⟨y,fun _ => ⟨hy,he⟩⟩
    · exact ⟨(fun _ => true, fun _ => true), fun ha => (h ha).elim⟩
  choose pick hpick using hex
  let g := fun x : (Λ → Bool) × (Λ → Bool) => (agree (pick (f x)).1 x.1, f x)
  rw [← Finset.card_product, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn g ?_ ?_
  · intro x hx
    have hq := (mem_product.mp hx).1
    have hr := (mem_product.mp hx).2
    obtain ⟨hy,he⟩ := hpick (f x) (mem_image_of_mem f hx)
    have hy₁ := (mem_product.mp hy).1
    have hy₂ := (mem_product.mp hy).2
    apply mem_product.mpr
    constructor
    · have h₁ := comp_agree hy₁ hq
      have h₂ := comp_agree hy₂ hr
      rw [agree_self] at h₁ h₂
      change agree (pick (f x)).1 x.1 ∈ _
      apply mem_compatible.mpr
      intro e hedge
      rcases Bool.or_eq_true_iff.mp hedge with h | h
      · exact mem_compatible.mp h₁ e h
      · rw [agree_swap he]
        exact mem_compatible.mp h₂ e h
    · have h := comp_agree
        (comp_mono (q := bAnd q r) (fun i hi => (Bool.and_eq_true_iff.mp hi).1) hq)
        (comp_mono (q := bAnd q r) (fun i hi => (Bool.and_eq_true_iff.mp hi).2) hr)
      rw [agree_plus] at h
      exact h
  · intro x _ y _ e
    have he : f x = f y := congrArg Prod.snd e
    have h : agree (pick (f x)).1 x.1 = agree (pick (f y)).1 y.1 := congrArg Prod.fst e
    rw [he] at h
    have he₁ : x.1 = y.1 := by
      simpa only [agree_inv] using congrArg (agree (pick (f y)).1) h
    have he₂ : x.2 = y.2 := by
      unfold f at he
      rw [he₁] at he
      simpa only [agree_inv] using congrArg (agree y.1) he
    exact Prod.ext he₁ he₂

private def forced (x : Λ) (q : Mask Λ) : Prop :=
  ∀ σ ∈ compatible Λ (plus d) q, σ x = true

private def pin (x : Λ) (q : Mask Λ) : ℝ := if forced x q then 1 else 0

private lemma pin_mono (x : Λ) {q r : Mask Λ} (h : bLe q r) :
    pin x q ≤ pin x r := by
  by_cases hq : forced x q
  · have hr : forced x r := fun σ hs => hq σ (comp_mono h hs)
    simp [pin,hq,hr]
  · unfold pin
    rw [ite_eq_right hq]
    split <;> norm_num

private lemma pin_sum (x : Λ) (q : Mask Λ) :
    ∑ σ ∈ compatible Λ (plus d) q, isingSpin (σ x) =
      ((compatible Λ (plus d) q).card : ℝ) * pin x q := by
  by_cases h : forced x q
  · simp only [pin, ite_eq_left h, mul_one]
    have he : ∀ σ ∈ compatible Λ (plus d) q, isingSpin (σ x) = 1 := by
      intro σ hσ
      simp [isingSpin,h σ hσ]
    rw [Finset.sum_congr rfl he]
    simp
  · rw [pin, ite_eq_right h, mul_zero]
    unfold forced at h
    push Not at h
    obtain ⟨a,ha,hx⟩ := h
    let S := compatible Λ (plus d) q
    have hm : ∀ s ∈ S, agree a s ∈ S := by
      intro s hs
      have ht := comp_agree ha hs
      rwa [agree_self] at ht
    have hneg : ∑ s ∈ S, isingSpin (s x) = -∑ s ∈ S, isingSpin (s x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun s _ => agree a s) hm ?_ ?_ ?_
      · intro s _ t _ he
        simpa only [agree_inv] using congrArg (agree a) he
      · exact fun s hs => ⟨agree a s,hm s hs,agree_inv a s⟩
      · intro s _
        have he : a x = false := by simpa using hx
        simp [agree,he,isingSpin_not]
    change ∑ s ∈ S, isingSpin (s x) = 0
    linarith

private def weight (β : ℝ) (r : Site d → ℝ) (Λ : Finset (Site d)) (q : Mask Λ) : ℝ :=
  (∏ e ∈ touchingBonds Λ, Real.exp (β * r e.1 * r (e.1 + unitStep e.2))) *
    ∏ e : touchingBonds Λ, if q e then
      1 - Real.exp (-2 * (β * r e.1.1 * r (e.1.1 + unitStep e.1.2)))
      else Real.exp (-2 * (β * r e.1.1 * r (e.1.1 + unitStep e.1.2)))

private def mass (β : ℝ) (r : Site d → ℝ) (Λ : Finset (Site d))
    (τ : Boundary d) (q : Mask Λ) : ℝ :=
  weight β r Λ q * (compatible Λ τ q).card

variable {β : ℝ} {r : Site d → ℝ}

private lemma weight_nn (hβ : 0 ≤ β) (hr : ∀ u, 0 ≤ r u) (q : Mask Λ) :
    0 ≤ weight β r Λ q := by
  unfold weight
  apply mul_nonneg (by positivity)
  refine Finset.prod_nonneg fun e _ => ?_
  split
  · rw [sub_nonneg,Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num)
      (mul_nonneg (mul_nonneg hβ (hr _)) (hr _))
  · positivity

private lemma mass_holley (hβ : 0 ≤ β) (hr : ∀ u, 0 ≤ r u) (τ : Boundary d)
    (q s : Mask Λ) :
    mass β r Λ τ q * mass β r Λ (plus d) s ≤
      mass β r Λ (plus d) (bOr q s) * mass β r Λ τ (bAnd q s) := by
  have hw : weight β r Λ q * weight β r Λ s =
      weight β r Λ (bOr q s) * weight β r Λ (bAnd q s) := by
    unfold weight
    conv_lhs => rw [mul_mul_mul_comm]
    conv_rhs => rw [mul_mul_mul_comm]
    congr 1
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    simp only [bOr,bAnd]
    rcases Bool.eq_false_or_eq_true (q e) with hq|hq <;>
      rcases Bool.eq_false_or_eq_true (s e) with hs|hs <;> simp [hq,hs,mul_comm]
  unfold mass
  rw [mul_mul_mul_comm, mul_mul_mul_comm (weight β r Λ (bOr q s)), ← hw]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast comp_holley τ q s)
    (mul_nonneg (weight_nn hβ hr _) (weight_nn hβ hr _))

private def labels (β : ℝ) (r : Site d → ℝ) (Λ : Finset (Site d)) (σ : SignConfig d)
    (q : Mask Λ) : ℝ :=
  (iidBondLabels d).real {l | (touchingBonds Λ).restrict (ampSignBonds β r σ l) = q}

private lemma sum_labels (hβ : 0 ≤ β) (hr : ∀ u, 0 ≤ r u) (Λ : Finset (Site d))
    (σ : SignConfig d) : ∑ q, labels β r Λ σ q = 1 := by
  let f := fun l => (touchingBonds Λ).restrict (ampSignBonds β r σ l)
  have hs : ∀ q ∈ (univ : Finset (Mask Λ)), MeasurableSet (f ⁻¹' {q}) :=
    fun q _ => (iidBondLabels_ampSignBonds_cyl β hβ r hr _ σ q).1
  have hp := sum_measureReal_preimage_singleton (μ := iidBondLabels d) univ hs
  have : IsProbabilityMeasure (iidBondLabels d) := LabelLaw.bond_probability d
  change ∑ q, (iidBondLabels d).real (f ⁻¹' {q}) = _
  simpa using hp

private def W (β : ℝ) (r : Site d → ℝ) (Λ : Finset (Site d)) (τ : Boundary d) :=
  isingWeight (internalEdgesSub Λ) (JSub β r Λ) (bdryField β r Λ τ)

private lemma joint (hβ : 0 ≤ β) (hr : ∀ u, 0 ≤ r u) (τ : Boundary d)
    (q : Mask Λ) (σ : Λ → Bool) :
    W β r Λ τ σ * labels β r Λ (glueSign Λ σ τ) q =
      weight β r Λ q * (if σ ∈ compatible Λ τ q then 1 else 0) := by
  unfold W isingWeight
  rw [isingEnergy_eq_sum_touchingBonds]
  simpa only [mem_compatible,weight,labels,mul_assoc] using
    (iidBondLabels_ampSignBonds_cyl β hβ r hr _ (glueSign Λ σ τ) q).2

private lemma rearrange (hβ : 0 ≤ β) (hr : ∀ u, 0 ≤ r u) (τ : Boundary d)
    (f : (Λ → Bool) → Mask Λ → ℝ) :
    (∑ σ, W β r Λ τ σ * ∑ q, labels β r Λ (glueSign Λ σ τ) q * f σ q) =
      ∑ q, weight β r Λ q * ∑ σ ∈ compatible Λ τ q, f σ q := by
  simp only [Finset.mul_sum, ← mul_assoc, joint hβ hr]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.sum_filter_of_ne (s := Finset.univ)
    (p := fun σ => σ ∈ compatible Λ τ q) (by
      intro σ _ h
      by_contra hh
      exact h (by simp [hh]))]
  simp

private lemma regroup (hβ : 0 ≤ β) (hr : ∀ u, 0 ≤ r u) (τ : Boundary d)
    (f : Mask Λ → ℝ) :
    (∑ σ, W β r Λ τ σ * ∑ q, labels β r Λ (glueSign Λ σ τ) q * f q) =
      ∑ q, mass β r Λ τ q * f q := by
  rw [rearrange hβ hr τ (fun _ q => f q)]
  simp only [Finset.sum_const,nsmul_eq_mul,mass,mul_assoc]

private lemma sum_mass (hβ : 0 ≤ β) (hr : ∀ u, 0 ≤ r u)
    (Λ : Finset (Site d)) (τ : Boundary d) :
    ∑ q, mass β r Λ τ q = isingZ (internalEdgesSub Λ) (JSub β r Λ) (bdryField β r Λ τ) := by
  simpa only [mul_one,sum_labels hβ hr,isingZ,W] using
    (regroup hβ hr τ (fun _ : Mask Λ => 1)).symm

private lemma plus_sum (hβ : 0 ≤ β) (hr : ∀ u, 0 ≤ r u) (x : Λ) :
    (∑ q, mass β r Λ (plus d) q * pin x q) =
      ∑ σ, W β r Λ (plus d) σ * isingSpin (σ x) := by
  have hx := rearrange hβ hr (plus d) (fun σ (_ : Mask Λ) => isingSpin (σ x))
  simp only [← Finset.sum_mul,sum_labels hβ hr,one_mul,pin_sum] at hx
  simpa only [mass,mul_assoc] using hx.symm

private lemma pin_estimate (hβ : 0 ≤ β) (hr : ∀ u, 0 ≤ r u)
    (τ : Boundary d) (x : Λ) :
    isingExpect (internalEdgesSub Λ) (JSub β r Λ) (bdryField β r Λ τ)
      (fun σ => ∑ q, labels β r Λ (glueSign Λ σ τ) q * pin x q) ≤
    isingExpect (internalEdgesSub Λ) (JSub β r Λ) (bdryField β r Λ (plus d))
      (fun σ => isingSpin (σ x)) := by
  have hn (a : Boundary d) (q : Mask Λ) : 0 ≤ mass β r Λ a q :=
    mul_nonneg (weight_nn hβ hr q) (by positivity)
  have hp (a : Boundary d) : 0 < ∑ q, mass β r Λ a q := by
    rw [sum_mass hβ hr]
    exact isingZ_pos _ _ _
  have hnn (q : Mask Λ) : 0 ≤ pin x q := by unfold pin; split <;> norm_num
  have h := holley_finset (mass β r Λ τ) (mass β r Λ (plus d)) (pin x) (pin x)
    (hn τ) (hn _) (hp _) (hp _) (mass_holley hβ hr τ) hnn hnn
    (fun _ _ hle => pin_mono x hle)
  rw [sum_mass hβ hr, sum_mass hβ hr, ← regroup hβ hr τ, plus_sum hβ hr] at h
  exact h

private def reaches (x : Λ) (_v : Spin n) : Set (FKSample d n) :=
  {p | forced x ((touchingBonds Λ).restrict p.2)}

private lemma reaches_meas (x : Λ) (v : Spin n) : MeasurableSet (reaches x v) := by
  have h : Measurable (fun p : FKSample d n => (touchingBonds Λ).restrict p.2) :=
    measurable_pi_iff.mpr fun e => (measurable_pi_apply e.1).comp measurable_snd
  exact h (Set.toFinite {q : Mask Λ | forced x q}).measurableSet

private lemma infinite_reaches (x : Λ) (v : Spin n) :
    {p : FKSample d n | InInfiniteCluster p.2 x} ⊆ reaches x v := by
  intro p hp
  have hex : ∃ w ∉ Λ, (openBondGraph p.2).Reachable x w := by
    by_contra! he
    apply hp
    exact Λ.finite_toSet.subset fun w hw => by
      by_contra h
      exact he w h hw
  obtain ⟨w,hw,⟨path⟩⟩ := (reachable_out_iff_touchingBonds Λ p.2 x.2).mp hex
  intro s hs
  let τ := glueSign Λ s (plus d)
  have adj {a b : Site d} (h : (openGraphOnBonds (touchingBonds Λ) p.2).Adj a b) :
      τ a = τ b := by
    rcases h with ⟨i,hb,rfl,hq⟩ | ⟨i,hb,rfl,hq⟩
    · exact mem_compatible.mp hs ⟨_,hb⟩ hq
    · exact (mem_compatible.mp hs ⟨_,hb⟩ hq).symm
  have along {a b : Site d} (t : (openGraphOnBonds (touchingBonds Λ) p.2).Walk a b) :
      τ a = τ b := by
    induction t with
    | nil => rfl
    | cons h _ ih => exact (adj h).trans ih
  simpa [τ,glueSign,hw,plus,x.2] using along path

private def event (β : ℝ) (x : Λ) (v : Spin n) : Set (Config d n × BondLabels d) :=
  (fun p => (p.1, fkBonds β v p.1 p.2)) ⁻¹' reaches x v

private def chance (β : ℝ) (x : Λ) (v : Spin n) (ω : Config d n) : ℝ :=
  (iidBondLabels d).real (Prod.mk ω ⁻¹' event β x v)

private lemma chance_meas (β : ℝ) (x : Λ) (v : Spin n) :
    Measurable (chance β x v) := by
  have : IsProbabilityMeasure (iidBondLabels d) := LabelLaw.bond_probability d
  exact (measurable_measure_prodMk_left (ν := iidBondLabels d)
    ((reaches_meas x v).preimage (LabelLaw.measurable_sample β v))).ennreal_toReal

private lemma chance_bound (β : ℝ) (x : Λ) (v : Spin n) (ω : Config d n) :
    |chance β x v ω| ≤ 1 := by
  have : IsProbabilityMeasure (iidBondLabels d) := LabelLaw.bond_probability d
  unfold chance
  rw [abs_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

private lemma sign_identity (v : Spin n) (ω : Config d n) (s : Λ → Bool) (y : Site d) :
    spinDot v (setSignOn Λ v s ω y) =
      isingSpin (glueSign Λ s (signField v ω) y) * ampField v ω y := by
  by_cases hy : y ∈ Λ
  · simp [setSignOn,glueSign,hy,spinDot_setSign_v,ampField]
  · simp only [setSignOn,glueSign,hy,signField,spinSign,ampField]
    by_cases ht : 0 ≤ spinDot v (ω y)
    · simp [ht,isingSpin,abs_of_nonneg ht]
    · simp [ht,isingSpin,abs_of_neg (lt_of_not_ge ht)]

private lemma sign_bond_le (β : ℝ) (v : Spin n) (ω : Config d n)
    (s : Λ → Bool) (l : BondLabels d) (e : LatticeBond d)
    (he : fkBonds β v (setSignOn Λ v s ω) l e = true) :
    ampSignBonds β (ampField v ω) (glueSign Λ s (signField v ω)) l e = true := by
  simp only [fkBonds,decide_eq_true_eq,sign_identity] at he
  simp only [ampSignBonds,decide_eq_true_eq]
  let t := glueSign Λ s (signField v ω)
  let a := e.1
  let b := a + unitStep e.2
  have hr (j : Site d) : 0 ≤ ampField v ω j := abs_nonneg _
  have hab := mul_nonneg (hr a) (hr b)
  have hh : 0 < (isingSpin (t a) * ampField v ω a) * (isingSpin (t b) * ampField v ω b) :=
    he.1
  constructor
  · change t a = t b
    cases h : t a <;> cases k : t b <;> first | rfl | (simp [h,k,isingSpin] at hh; nlinarith)
  · have h (j : Site d) : |isingSpin (t j) * ampField v ω j| = ampField v ω j := by
      rw [abs_mul,abs_of_nonneg (hr j)]
      cases t j <;> simp [isingSpin]
    change l e < 1 - Real.exp (-2 * β * ampField v ω a * ampField v ω b)
    rw [← h a, ← h b]
    exact he.2

private lemma chance_le_pin (β : ℝ) (x : Λ) (v : Spin n)
    (ω : Config d n) (s : Λ → Bool) :
    chance β x v (setSignOn Λ v s ω) ≤
      ∑ q, labels β (ampField v ω) Λ (glueSign Λ s (signField v ω)) q * pin x q := by
  have : IsProbabilityMeasure (iidBondLabels d) := LabelLaw.bond_probability d
  let t := glueSign Λ s (signField v ω)
  let f := fun l => (touchingBonds Λ).restrict (ampSignBonds β (ampField v ω) t l)
  let A := (univ : Finset (Mask Λ)).filter (forced x)
  have he : Prod.mk (setSignOn Λ v s ω) ⁻¹' event β x v ⊆
      ⋃ q ∈ A, f ⁻¹' {q} := by
    intro l hl
    have himp : bLe ((touchingBonds Λ).restrict (fkBonds β v (setSignOn Λ v s ω) l)) (f l) :=
      fun e => sign_bond_le β v ω s l e
    have hq : forced x (f l) := fun σ hs =>
      (show forced x ((touchingBonds Λ).restrict (fkBonds β v (setSignOn Λ v s ω) l)) from hl)
        σ (comp_mono himp hs)
    exact Set.mem_iUnion₂.mpr ⟨f l,mem_filter.mpr ⟨mem_univ _,hq⟩,rfl⟩
  refine (measureReal_mono he (measure_ne_top (iidBondLabels d) _)).trans ((measureReal_biUnion_finset_le A
    (fun q => f ⁻¹' {q})).trans_eq ?_)
  simp only [A,Finset.sum_filter,pin,mul_ite,mul_one,mul_zero]
  rfl

private lemma sign_integral (hβ : 0 ≤ β) (x : Λ) (v : Spin n) (ω : Config d n) :
    (∫ σ, chance β x v (setSignOn Λ v (fun i : Λ => σ i.1) ω)
      ∂signGibbsKernel β (ampField v ω) Λ (signField v ω)) ≤
    ∫ σ, isingSpin (σ x.1) ∂signGibbsKernel β (ampField v ω) Λ (plus d) := by
  rw [integral_signGibbsKernel_eq_isingExpect_far, integral_signGibbsKernel_eq_isingExpect_far]
  have he (s : Λ → Bool) (τ : SignConfig d) (i : Λ) : glueSign Λ s τ i = s i := by
    simp [glueSign,i.2]
  simp only [he]
  have hr : ∀ i, 0 ≤ ampField v ω i := fun _ => abs_nonneg _
  refine le_trans ?_ (pin_estimate hβ hr (signField v ω) x)
  unfold isingExpect
  apply div_le_div_of_nonneg_right _ (isingZ_pos _ _ _).le
  exact Finset.sum_le_sum fun s _ =>
    mul_le_mul_of_nonneg_left (chance_le_pin β x v ω s) (isingWeight_pos _ _ _ _).le

private lemma continuous_mag (β : ℝ) (v : Spin n) (L : ℕ) (x : Site d)
    (hx : x ∈ box L) :
    Continuous (fun ω : Config d n => plusMagBox β (ampField v ω) L x) :=
  (continuous_plusMagBox β L x hx).comp (continuous_pi fun i =>
    (continuous_spinDot.comp (continuous_const.prodMk (continuous_apply i))).abs)

private lemma mag_nonneg (hβ : 0 ≤ β) (v : Spin n) (ω : Config d n)
    (L : ℕ) (x : Site d) (hx : x ∈ box L) :
    0 ≤ plusMagBox β (ampField v ω) L x :=
  spinProdPlusBox_nonneg hβ (fun _ => abs_nonneg _) (Finset.singleton_subset_iff.mpr hx)

private lemma arm_le_mag [NeZero n] (hβ : 0 ≤ β)
    (η : Measure (Config d n)) (hg : IsZeroFieldGibbsState β η)
    (v : Spin n) (L : ℕ) (x : Site d) (hx : x ∈ box L) :
    (fkLaw β η v).real {p | InInfiniteCluster p.2 x} ≤
      ∫ ω, plusMagBox β (ampField v ω) L x ∂η := by
  have : IsProbabilityMeasure η := hg.1
  have : IsProbabilityMeasure (iidBondLabels d) := LabelLaw.bond_probability d
  have : IsProbabilityMeasure (fkLaw β η v) := LabelLaw.fk_probability β η v
  let i : box (d := d) L := ⟨x,hx⟩
  have hevent : MeasurableSet (event β i v) :=
    (reaches_meas i v).preimage (LabelLaw.measurable_sample β v)
  have hreach : (fkLaw β η v).real (reaches i v) = ∫ ω, chance β i v ω ∂η := by
    unfold Measure.real fkLaw
    rw [Measure.map_apply (LabelLaw.measurable_sample β v) (reaches_meas i v)]
    change ((η.prod (iidBondLabels d)) (event β i v)).toReal = _
    rw [Measure.prod_apply hevent]
    exact (integral_toReal (measurable_measure_prodMk_left
      (ν := iidBondLabels d) hevent).aemeasurable
      (Eventually.of_forall fun _ => measure_lt_top _ _)).symm
  refine le_trans (measureReal_mono (infinite_reaches i v) (measure_ne_top (fkLaw β η v) _)) ?_
  rw [hreach, zeroFieldGibbs_sign_average β η hg v (box L)
    _ (chance_meas β i v) 1 (chance_bound β i v)]
  apply integral_mono_of_nonneg
  · exact Eventually.of_forall fun _ => integral_nonneg fun _ => measureReal_nonneg
  · exact (continuous_mag β v L x hx).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact Eventually.of_forall fun ω => by
      simpa only [plusMagBox,spinProdPlusBox,plusKernelBox,signProd,Finset.prod_singleton,i,plus]
        using! sign_integral hβ i v ω

private lemma cesaro_gibbs [NeZero n] (L : ℕ) {η : Measure (Config d n)}
    (hg : IsZeroFieldGibbsState β η) : IsZeroFieldGibbsState β (cesaroBox L η) := by
  have : IsProbabilityMeasure η := hg.1
  refine ⟨cesaroBox_isProbabilityMeasure L η, ?_⟩
  intro S A hA
  rw [cesaroBox, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply,
    lintegral_smul_measure, lintegral_finsetSum_measure]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  exact (isZeroFieldGibbsState_map_shiftSite β x hg).2 S A hA

private def average (L : ℕ) (η : Measure (Config d n)) (hp : IsProbabilityMeasure η) :
    ProbabilityMeasure (Config d n) :=
  ⟨cesaroBox L η, cesaroBox_isProbabilityMeasure L η⟩

private lemma stationary_limit (η : ℕ → Measure (Config d n))
    (hp : ∀ i, IsProbabilityMeasure (η i)) (L : ℕ → ℕ) (hL : Tendsto L atTop atTop)
    (μ : ProbabilityMeasure (Config d n))
    (hlim : Tendsto (fun i => average (L i) (η i) (hp i)) atTop (𝓝 μ)) :
    IsStationary (μ : Measure (Config d n)) := by
  let ps := fun i => average (L i) (η i) (hp i)
  have conv (g : Config d n → ℝ) (hg : Continuous g) :
      Tendsto (fun i => ∫ ω, g ω ∂(ps i : Measure (Config d n))) atTop
        (𝓝 (∫ ω, g ω ∂(μ : Measure (Config d n)))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim
      (BoundedContinuousFunction.mkOfCompact ⟨g,hg⟩)
  intro z
  have hshift : Continuous (shiftSite (n := n) z) := continuous_shiftSite_far z
  have : IsProbabilityMeasure ((μ : Measure (Config d n)).map (shiftSite z)) :=
    isProb_map_far hshift.measurable
  apply measure_eq_of_forall_cylinder_integral_eq
  intro D f hf
  let g := fun ω : Config d n => f (D.restrict ω)
  have hg : Continuous g := hf.comp (continuous_pi fun x : D => continuous_apply x.1)
  rw [integral_map hshift.measurable.aemeasurable hg.aestronglyMeasurable]
  have hc := (conv (g ∘ shiftSite z) (hg.comp hshift)).sub (conv g hg)
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique hc ?_
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  let R := linfNorm z
  have hzr : z ∈ box R := by
    simp only [box,Fintype.mem_piFinset,Finset.mem_Icc]
    intro j
    have hj : (z j).natAbs ≤ R :=
      Finset.le_sup (f := fun i => (z i).natAbs) (Finset.mem_univ j)
    omega
  have hbound (ω : Config d n) : |g ω| ≤ max B 0 := by
    rw [← Real.norm_eq_abs]
    exact (hB ω (Set.mem_univ _)).trans (le_max_left _ _)
  have hrat : Tendsto (fun i => 2 * max B 0 *
      ((((box (d := d) (L i)).card - (box (d := d) (L i - R)).card : ℕ) : ℝ) /
        ((box (d := d) (L i)).card : ℝ))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((tendsto_box_shell_ratio d R).comp hL).const_mul (2 * max B 0)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hrat
  filter_upwards [hL.eventually (eventually_ge_atTop R)] with i hi
  have : IsProbabilityMeasure (η i) := hp i
  rw [Real.norm_eq_abs]
  exact cesaroBox_shift_diff_bound (L i) R hi (η i) z hzr g hg _ (le_max_right _ _) hbound

private lemma origin_mem (d L : ℕ) : (0 : Site d) ∈ box L := by
  simp [box]

private def test (β : ℝ) (u : Spin n) (L : ℕ) (ω : Config d n) : ℝ :=
  plusMagBox β (ampField u ω) L 0

private lemma test_limit (hβ : 0 < β) (u : Spin n)
    {μ : Measure (Config d n)} [IsProbabilityMeasure μ] (hreg : RegularAxis β μ u) :
    Tendsto (fun L => ∫ ω, test β u L ω ∂μ) atTop (𝓝 0) := by
  have h0 : ∀ᵐ ω ∂μ, Tendsto (fun L => test β u L ω) atTop (𝓝 0) := by
    filter_upwards [hreg] with ω hω
    have hr : ∀ z, 0 ≤ ampField u ω z := fun _ => abs_nonneg _
    have ht := tendsto_spinProdPlusBox hβ.le hr {0}
    have he := (hasUniqueSignGibbs_iff_plusMag_eq_zero β hβ _ hr).mp hω 0
    rw [← he]
    exact ht
  have hcont (L : ℕ) : Continuous (test (d := d) β u L) :=
    continuous_mag β u L _ (origin_mem d L)
  have hle (L : ℕ) : ∀ᵐ ω ∂μ, ‖test β u L ω‖ ≤ (1 : ℝ) := by
    refine Eventually.of_forall fun ω => ?_
    rw [test, Real.norm_eq_abs, abs_of_nonneg (mag_nonneg hβ.le u ω L _ (origin_mem d L))]
    exact spinProdPlusBox_le_one β _ L _
  simpa using (tendsto_integral_of_dominated_convergence (μ := μ)
    (fun _ => (1 : ℝ)) (fun L => (hcont L).aestronglyMeasurable)
    (integrable_const _) hle h0)

private def percolation (β : ℝ) (η : Measure (Config d n)) (v : Spin n) (x : Site d) : ℝ :=
  (fkLaw β η v).real {p | InInfiniteCluster p.2 x}

private lemma percolation_shift (β : ℝ) (η : Measure (Config d n)) [IsProbabilityMeasure η]
    (v : Spin n) (z x : Site d) :
    percolation β (η.map (shiftSite z)) v x = percolation β η v (x + z) := by
  have hmap : Measurable (fun p : FKSample d n => (shiftSite z p.1,shiftBond z p.2)) :=
    ((continuous_shiftSite_far z).measurable.comp measurable_fst).prodMk
      ((measurable_shiftBond z).comp measurable_snd)
  have he : ∀ ω : BondConfig d, InInfiniteCluster (shiftBond z ω) x ↔
      InInfiniteCluster ω (x+z) := by
    intro ω
    have hset : openCluster (shiftBond z ω) x =
        (fun w => w - z) '' openCluster ω (x+z) := by
      ext w
      simp only [openCluster, Set.mem_ofPred_eq, Set.mem_image, openBondGraph_shiftBond_reachable_far]
      exact ⟨fun hw => ⟨w + z, hw, add_sub_cancel_right w z⟩,
        fun ⟨w', hw', hEq⟩ => by rw [← hEq, sub_add_cancel]; exact hw'⟩
    unfold InInfiniteCluster
    rw [hset]
    exact Set.infinite_image_iff (fun a _ b _ hab => by simpa only [sub_add_cancel] using congrArg (fun t => t + z) hab)
  have hm : MeasurableSet {p : FKSample d n | InInfiniteCluster p.2 x} :=
    (measurableSet_inInfiniteCluster x).preimage measurable_snd
  unfold percolation Measure.real
  rw [fkLaw_map_shiftSite, Measure.map_apply hmap hm]
  simp only [Set.preimage_ofPred_eq, he]

private lemma percolation_rotate (β : ℝ) (η : Measure (Config d n)) [IsProbabilityMeasure η]
    (v : Spin n) (R : Vec n ≃ₗᵢ[ℝ] Vec n) (x : Site d) :
    percolation β (η.map (rotateConfig R)) (rotateSpin R v) x =
      percolation β η v x := by
  have hm : MeasurableSet {p : FKSample d n | InInfiniteCluster p.2 x} :=
    (measurableSet_inInfiniteCluster x).preimage measurable_snd
  have hmap : Measurable (fun p : FKSample d n => (rotateConfig R p.1,p.2)) :=
    ((continuous_rotateConfig_far R).measurable.comp measurable_fst).prodMk measurable_snd
  unfold percolation Measure.real
  rw [fkLaw_map_rotateConfig, Measure.map_apply hmap hm]
  rfl

/-- Rotate and translate only the approximating states. The test direction and
the spatial center are then fixed while the averaging cubes grow. -/
private lemma density_recenter [NeZero n] (β : ℝ) (u : Spin n)
    {η : Measure (Config d n)} (hg : IsZeroFieldGibbsState β η) (v : Spin n) (z : Site d) :
    ∃ ξ : Measure (Config d n), IsZeroFieldGibbsState β ξ ∧
      ∀ L : ℕ, fkDensity β η v z L =
        (∑ x ∈ box L, percolation β ξ u x) / ((box (d := d) L).card : ℝ) := by
  have : IsProbabilityMeasure η := hg.1
  have hn : ‖v.val‖ = ‖u.val‖ := (mem_sphere_zero_iff_norm.mp v.2).trans
    (mem_sphere_zero_iff_norm.mp u.2).symm
  have hex : ∃ R : Vec n ≃ₗᵢ[ℝ] Vec n, rotateSpin R v = u :=
    ⟨_,Subtype.ext (Submodule.reflection_sub hn)⟩
  obtain ⟨R,hR⟩ := hex
  have ht := isZeroFieldGibbsState_map_shiftSite β z hg
  have : IsProbabilityMeasure (η.map (shiftSite z)) := ht.1
  refine ⟨_, isZeroFieldGibbsState_map_rotateConfig_far β R ht, ?_⟩
  intro L
  change (∑ x ∈ shiftedBox z L, percolation β η v x) / _ = _
  rw [shiftedBox, Finset.sum_image (fun _ _ _ _ h => add_left_cancel h)]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [← hR, percolation_rotate, percolation_shift, add_comm z x]

private lemma density_test [NeZero n] (hβ : 0 ≤ β) (u : Spin n)
    {ξ : Measure (Config d n)} (hg : IsZeroFieldGibbsState β ξ) (L R : ℕ) :
    (∑ x ∈ box L, percolation β ξ u x) / ((box (d := d) L).card : ℝ) ≤
      ∫ ω, test β u R ω ∂cesaroBox L ξ := by
  have : IsProbabilityMeasure ξ := hg.1
  have ht : Continuous (test (d := d) β u R) := continuous_mag β u R 0 (origin_mem d R)
  rw [integral_cesaroBox L ξ _ ht, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by positivity)
  have he := arm_le_mag hβ _ (isZeroFieldGibbsState_map_shiftSite β x hg)
    u R (0 : Site d) (origin_mem d R)
  change percolation β (ξ.map (shiftSite x)) u 0 ≤ ∫ ω, test β u R ω ∂ξ.map (shiftSite x) at he
  rw [percolation_shift,zero_add,
    integral_map (continuous_shiftSite_far x).measurable.aemeasurable ht.aestronglyMeasurable] at he
  exact he


/-- For a regular direction the sign comparison rules out any infinite
cluster, even for a Gibbs state without translation invariance. -/
public theorem regular_no_infinite [NeZero n] (hβ : 0 < β)
    {η : Measure (Config d n)} (hg : IsZeroFieldGibbsState β η)
    (v : Spin n) (hv : RegularAxis β η v) (x : Site d) :
    fkLaw β η v {p | InInfiniteCluster p.2 x} = 0 := by
  have : IsProbabilityMeasure η := hg.1
  have : IsProbabilityMeasure (fkLaw β η v) := LabelLaw.fk_probability β η v
  let L := fun k : ℕ => linfNorm x + k
  have ht : Tendsto L atTop atTop := tendsto_atTop_mono (fun k => Nat.le_add_left k (linfNorm x)) tendsto_id
  have hx (k : ℕ) : x ∈ box (L k) := by
    simp only [box,Fintype.mem_piFinset,Finset.mem_Icc]
    intro j
    have hj : (x j).natAbs ≤ linfNorm x :=
      Finset.le_sup (f := fun i => (x i).natAbs) (Finset.mem_univ j)
    unfold L
    omega
  let g := fun k (ω : Config d n) => plusMagBox β (ampField v ω) (L k) x
  have h0 : ∀ᵐ ω ∂η, Tendsto (fun k => g k ω) atTop (𝓝 0) := by
    filter_upwards [hv] with ω hω
    have hr : ∀ z, 0 ≤ ampField v ω z := fun _ => abs_nonneg _
    have he := (hasUniqueSignGibbs_iff_plusMag_eq_zero β hβ _ hr).mp hω x
    rw [← he]
    exact (tendsto_spinProdPlusBox hβ.le hr {x}).comp ht
  have hc (k : ℕ) : Continuous (g k) := continuous_mag β v _ x (hx k)
  have hb (k : ℕ) : ∀ᵐ ω ∂η, ‖g k ω‖ ≤ (1 : ℝ) := by
    refine Eventually.of_forall fun ω => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ g k ω from mag_nonneg hβ.le v ω _ _ (hx k))]
    exact spinProdPlusBox_le_one β _ _ _
  have hlim : Tendsto (fun k => ∫ ω, g k ω ∂η) atTop (𝓝 0) := by
    simpa using (tendsto_integral_of_dominated_convergence (μ := η)
      (fun _ => (1 : ℝ)) (fun k => (hc k).aestronglyMeasurable)
      (integrable_const _) hb h0)
  have hz : (fkLaw β η v).real {p | InInfiniteCluster p.2 x} ≤ 0 :=
    ge_of_tendsto' hlim (fun k => arm_le_mag hβ.le _ hg v _ _ (hx k))
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (le_antisymm hz measureReal_nonneg)

public theorem regular_no_coexistence [NeZero n] (hβ : 0 < β)
    {η : Measure (Config d n)} (hg : IsZeroFieldGibbsState β η)
    (v : Spin n) (hv : RegularAxis β η v) :
    fkLaw β η v (coexistence v) = 0 := by
  refine measure_mono_null ?_ (measure_iUnion_null (regular_no_infinite hβ hg v hv))
  rintro p ⟨x,_,hx,_⟩
  exact Set.mem_iUnion.mpr ⟨x,hx⟩

end FKDensity

open FKDensity

/-- For 0 < β ≤ βc, the mean probability of belonging to an infinite embedded
cluster tends to zero, uniformly over all Gibbs states, axes, and translated boxes. -/
public theorem fk_density_tends_zero
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (u : Spin n)
    (β : ℝ) (hβ : 0 < β) (hc : β ≤ betaC d n u)
    (μ : Measure (Config d n)) (hg : IsZeroFieldGibbsState β μ) (hs : IsStationary μ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in atTop, ∀ η : Measure (Config d n),
      IsZeroFieldGibbsState β η → ∀ v z, fkDensity β η v z L < ε := by
  have : NeZero n := ⟨by omega⟩
  have : IsProbabilityMeasure μ := hg.1
  intro ε hε
  by_contra h
  rw [eventually_atTop] at h
  push Not at h
  have bad (i : ℕ) : ∃ (L : ℕ) (ξ : Measure (Config d n)), i ≤ L ∧
      IsZeroFieldGibbsState β ξ ∧
      ∀ R, ε ≤ ∫ ω, FKDensity.test β u R ω ∂cesaroBox L ξ := by
    obtain ⟨L,hL,η,hη,v,z,hbad⟩ := h i
    obtain ⟨ξ,hξ,he⟩ := density_recenter β u hη v z
    rw [he] at hbad
    exact ⟨L,ξ,hL,hξ,fun R => hbad.trans (density_test hβ.le u hξ L R)⟩
  choose L ξ hL hg' hbad using bad
  have ht : Tendsto L atTop atTop := tendsto_atTop_mono hL tendsto_id
  let P := fun i => FKDensity.average (L i) (ξ i) (hg' i).1
  obtain ⟨ρ,m,hm,hseq⟩ := CompactSpace.tendsto_subseq P
  have hρ := isZeroFieldGibbsState_of_weak_tendsto β (P ∘ m) ρ hseq
    (fun i => cesaro_gibbs (L (m i)) (hg' (m i)))
  have hstat : IsStationary (ρ : Measure (Config d n)) :=
    stationary_limit (ξ ∘ m) (fun i => (hg' (m i)).1)
      (L ∘ m) (ht.comp hm.tendsto_atTop) ρ hseq
  obtain ⟨ν,_,_,_,huniq,_⟩ :=
    (theorem_1_1_continuous_transition d n hd hn u).2.2.2.2 β hβ.le hc
  have heq : (ρ : Measure (Config d n)) = μ :=
    (huniq _ hρ hstat).trans (huniq _ hg hs).symm
  have hlow (R : ℕ) : ε ≤ ∫ ω, FKDensity.test β u R ω ∂μ := by
    let g : Config d n →ᵇ ℝ :=
      BoundedContinuousFunction.mkOfCompact
        ⟨FKDensity.test β u R, continuous_mag β u R 0 (origin_mem d R)⟩
    rw [← heq]
    exact ge_of_tendsto' (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hseq g)
      (fun i => hbad (m i) R)
  exact hε.not_ge (ge_of_tendsto' (test_limit hβ u
    (stationary_regular d n hd hn u β hβ hc μ hg hs u)) hlow)

end XYHeisenberg
