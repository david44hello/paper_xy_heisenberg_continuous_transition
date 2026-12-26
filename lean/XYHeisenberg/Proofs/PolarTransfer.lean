-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.PolarCompare
public import XYHeisenberg.Proofs.Identify

/-! Transfer of a planar bound to the infinite-volume law. The only
required alignment statement is a bound common to every enclosing cube. -/

@[expose] public section
noncomputable section
open MeasureTheory Classical Filter Topology
open scoped ENNReal
namespace XYHeisenberg.Axial

variable {d : ℕ} {β : ℝ} {D : Finset (Site d)}

variable {Δ : Finset (Site d)} {μ η : Measure (Config d 3)}

def crop {X : Type*} (h : Δ ⊆ D) (s : D → X) : Δ → X :=
  fun i => s ⟨i.1,h i.2⟩

lemma continuous_crop {X : Type*} [TopologicalSpace X] (h : Δ ⊆ D) :
    Continuous (crop (X := X) h) := continuous_pi fun i => continuous_apply _

lemma crop_restrict {X : Type*} (h : Δ ⊆ D) (s : Site d → X) :
    crop h (D.restrict s) = Δ.restrict s := rfl

def ev (η : Measure (Config d 3)) (f : (D → Spin 3) → ℝ) : ℝ :=
  ∫ s, f (D.restrict s) ∂η

lemma ev_crop (η : Measure (Config d 3)) (h : Δ ⊆ D) (f : (Δ → Spin 3) → ℝ) :
    ev η (f ∘ crop h) = ev η f := rfl

structure Reference (β : ℝ) (μ : Measure (Config d 3)) : Prop where
  hd : 3 ≤ d
  hβ : 0 < β
  hc : ∃ u : Spin 3, β ≤ betaC d 3 u
  gibbs : IsZeroFieldGibbsState β μ
  stat : IsStationary μ

lemma Reference.symm (H : Reference β μ) : IsOnInvariant μ := by
  obtain ⟨u,hu⟩ := H.hc
  obtain ⟨μ₀,_,_,hs,huniq,_⟩ :=
    (theorem_1_1_continuous_transition d 3 H.hd (Or.inr rfl) u).2.2.2.2 β H.hβ.le hu
  exact (huniq μ H.gibbs H.stat) ▸ hs

/-- The same comparison function bounds the general plane law from above
and is the exact conditional expectation for the aligned law. -/
def Envelope (β : ℝ) (f g : (D → Spin 3) → ℝ) (P : (D → ℝ) → ℝ) : Prop :=
  Continuous P ∧ Monotone P ∧
  (∀ ω r b, plane β ω r b f ≤ P (lengths r)) ∧
  ∀ r b, P (lengths r) = plane β (aligned d) r b g

lemma to_profile (hη : IsZeroFieldGibbsState β η)
    {f : (D → Spin 3) → ℝ} {P : (D → ℝ) → ℝ} (hf : Continuous f) (hP : Continuous P)
    (h : ∀ ω r b, plane β ω r b f ≤ P (lengths r)) :
    ev η f ≤ ev η (P ∘ qField) := by
  refine gibbs_le hη hf (hP.comp continuous_q) fun ω r b => (h ω r b).trans_eq ?_
  exact (plane_const β ω r b (f := P ∘ qField) _ (fun θ => by simp [q_polar])).symm

lemma from_profile {g : (D → Spin 3) → ℝ} {P : (D → ℝ) → ℝ}
    (hg : Continuous g) (hP : Continuous P)
    (h : ∀ r b, P (lengths r) = plane β (aligned d) r b g) :
    ev (zeroFieldGibbsKernel β D (aligned d)) (P ∘ qField) ≤
      ev (zeroFieldGibbsKernel β D (aligned d)) g := by
  refine kernel_le β _ (hP.comp continuous_q) hg fun r b => le_of_eq ?_
  exact (plane_const β _ r b (f := P ∘ qField) _ (fun θ => by simp [q_polar])).trans (h r b)

lemma profile_order (hT : TransverseBound β η (idBasisSpin 0)) (hD : IsLatticeCube D)
    {P : (D → ℝ) → ℝ} (hp : Continuous P) (hm : Monotone P) :
    ev η (P ∘ qField) ≤ ev (zeroFieldGibbsKernel β D (aligned d)) (P ∘ qField) := by
  have h := hT D hD (idBasisSpin 1) (spinDot_idBasisSpin_ne (by decide)) P hp hm
  simpa only [ev,Function.comp_def,qField,aligned,spinDot_idBasisSpin,Finset.restrict] using! h

theorem compare (H : Reference β μ) (hη : IsZeroFieldGibbsState β η)
    (hT : TransverseBound β η (idBasisSpin 0)) {f g : (Δ → Spin 3) → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ (D : Finset (Site d)) (hd : Δ ⊆ D), ∃ P,
      Envelope β (f ∘ crop hd) (g ∘ crop hd) P) : ev η f ≤ ev μ g := by
  obtain ⟨u,hu⟩ := H.hc
  refine MovingBoxes.transfer H.hd (Or.inr rfl) u H.hβ hu H.gibbs H.stat (idBasisSpin 1)
    Δ g hg _ ?_
  intro D hsub hD
  obtain ⟨P,hp,hm,hf',hg'⟩ := h D hsub
  exact (to_profile hη (hf.comp (continuous_crop hsub)) hp hf').trans
    ((profile_order hT hD hp hm).trans (from_profile (hg.comp (continuous_crop hsub)) hp hg'))

end XYHeisenberg.Axial
