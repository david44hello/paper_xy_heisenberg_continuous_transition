-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.PolarTransfer

/-! If the mean of a test reaches its aligned bound, the conditional
comparison has no slack in the limit. This identifies mixed moments with
any continuous weight in the common length field. -/

@[expose] public section
noncomputable section
open MeasureTheory Classical Filter Topology
open scoped ENNReal
namespace XYHeisenberg.Axial

variable {d : ℕ} {β : ℝ} {D : Finset (Site d)}

variable {Δ : Finset (Site d)} {μ η : Measure (Config d 3)}

def SameLengths (η μ : Measure (Config d 3)) : Prop :=
  ∀ (D : Finset (Site d)) (P : (D → ℝ) → ℝ), Continuous P →
    ev η (P ∘ qField) = ev μ (P ∘ qField)

lemma plane_weight (β : ℝ) (ω : Config d 3) (r : D → ℝ) (b : D → Bool)
    (f : (D → Spin 3) → ℝ) (W : (D → ℝ) → ℝ) :
    plane β ω r b (fun s => W (qField s) * f s) = W (lengths r) * plane β ω r b f := by
  unfold plane planarExpect
  rw [← mul_div_assoc,← integral_const_mul]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun θ => by dsimp only; rw [q_polar]; ring)

lemma split_weight {ν : Measure (Config d 3)} [IsProbabilityMeasure ν]
    {f : (D → Spin 3) → ℝ} (hf : Continuous f)
    {W : (D → ℝ) → ℝ} (hW : Continuous W) :
    ev ν (fun s => (1 - W (qField s)) * f s) =
      ev ν f - ev ν (fun s => W (qField s) * f s) := by
  unfold ev
  simp_rw [sub_mul,one_mul]
  exact integral_sub (CapsProof.integrable_cylinder D hf ν)
    (CapsProof.integrable_cylinder D ((hW.comp continuous_q).mul hf) ν)

lemma weighted_le (hη : IsZeroFieldGibbsState β η)
    {f : (D → Spin 3) → ℝ} {P : (D → ℝ) → ℝ} (hf : Continuous f)
    (hP : Continuous P) (hp : ∀ ω r b, plane β ω r b f ≤ P (lengths r))
    (W : (D → ℝ) → ℝ) (hW : Continuous W) (hn : ∀ q, 0 ≤ W q) :
    ev η (fun s => W (qField s) * f s) ≤ ev η ((fun q => W q * P q) ∘ qField) := by
  refine to_profile hη ((hW.comp continuous_q).mul hf) (hW.mul hP) fun ω r b => ?_
  rw [plane_weight]
  exact mul_le_mul_of_nonneg_left (hp ω r b) (hn _)

lemma complement_sum {ν : Measure (Config d 3)} [IsProbabilityMeasure ν]
    {P W : (D → ℝ) → ℝ} (hP : Continuous P) (hW : Continuous W) :
    ev ν ((fun q => W q * P q) ∘ qField) +
      ev ν ((fun q => (1-W q) * P q) ∘ qField) = ev ν (P ∘ qField) := by
  change ev ν (fun s => W (qField s) * (P ∘ qField) s) +
    ev ν (fun s => (1-W (qField s)) * (P ∘ qField) s) = _
  rw [split_weight (hP.comp continuous_q) hW]
  ring

private lemma transfer_weight (H : Reference β μ)
    (hT : TransverseBound β η (idBasisSpin 0))
    (he : SameLengths η μ) {f : (Δ → Spin 3) → ℝ} (hf : Continuous f)
    (h : ∀ (D : Finset (Site d)) (hd : Δ ⊆ D), ∃ P,
      Envelope β (f ∘ crop hd) (f ∘ crop hd) P)
    {ν ρ : Measure (Config d 3)} (hν : IsZeroFieldGibbsState β ν) (hρ : IsZeroFieldGibbsState β ρ)
    (heν : SameLengths ν η) (heρ : SameLengths ρ η)
    (W : (Δ → ℝ) → ℝ) (hW : Continuous W) (hw : ∀ q, W q ∈ Set.Icc 0 1) :
    ev ν (fun s => W (qField s) * f s) + ev ρ (fun s => (1-W (qField s)) * f s) ≤ ev μ f := by
  obtain ⟨u,hu⟩ := H.hc
  have : IsProbabilityMeasure μ := H.gibbs.1
  refine MovingBoxes.transfer H.hd (Or.inr rfl) u H.hβ hu H.gibbs H.stat (idBasisSpin 1)
    Δ f hf _ ?_
  intro D hsub hD
  obtain ⟨P,hP,hm,hf',hg'⟩ := h D hsub
  let A : (D → ℝ) → ℝ := W ∘ crop hsub
  have ha : Continuous A := hW.comp (continuous_crop hsub)
  have hb : Continuous (fun q => 1-A q) := continuous_const.sub ha
  have hc := hf.comp (continuous_crop hsub)
  have h₁ := weighted_le hν hc hP hf' A ha (fun q => (hw _).1)
  have h₂ := weighted_le hρ hc hP hf' _ hb (fun q => sub_nonneg.mpr (hw _).2)
  have he₁ := (heν D _ (ha.mul hP)).trans (he D _ (ha.mul hP))
  have he₂ := (heρ D _ (hb.mul hP)).trans (he D _ (hb.mul hP))
  have hh := add_le_add (h₁.trans_eq he₁) (h₂.trans_eq he₂)
  have hx := hh.trans_eq (complement_sum (ν := μ) hP ha)
  exact (hx.trans_eq (he D P hP).symm).trans ((profile_order hT hD hP hm).trans (from_profile hc hP hg'))

theorem saturation (H : Reference β μ) (hη : IsZeroFieldGibbsState β η)
    (hT : TransverseBound β η (idBasisSpin 0)) (he : SameLengths η μ)
    {f : (Δ → Spin 3) → ℝ} (hf : Continuous f)
    (h : ∀ (D : Finset (Site d)) (hd : Δ ⊆ D), ∃ P,
      Envelope β (f ∘ crop hd) (f ∘ crop hd) P)
    (heq : ev η f = ev μ f)
    (W : (Δ → ℝ) → ℝ) (hW : Continuous W) (hw : ∀ q, W q ∈ Set.Icc 0 1) :
    ev η (fun s => W (qField s) * f s) = ev μ (fun s => W (qField s) * f s) := by
  have : IsProbabilityMeasure μ := H.gibbs.1
  have : IsProbabilityMeasure η := hη.1
  have hr : SameLengths η η := fun _ _ _ => rfl
  have hs : SameLengths μ η := fun _ _ hc => (he _ _ hc).symm
  have h₁ := transfer_weight H hT he hf h hη H.gibbs hr hs W hW hw
  have h₂ := transfer_weight H hT he hf h H.gibbs hη hs hr W hW hw
  rw [split_weight hf hW] at h₁ h₂
  linarith

end XYHeisenberg.Axial
