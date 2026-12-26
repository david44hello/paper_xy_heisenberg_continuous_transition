-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.ModeBounds

/-! Products of transverse coordinates are positive averages of modes.
The two terms in a product-to-sum identity have the same sign. -/

@[expose] public section
noncomputable section
open MeasureTheory Classical Filter Topology
open scoped ENNReal
namespace XYHeisenberg.Axial

variable {d : ℕ} {β : ℝ} {D : Finset (Site d)}

variable {L : Finset (Site d)}

lemma plane_avg (β : ℝ) (ω : Config d 3) (r : D → ℝ) (b : D → Bool)
    {f g : (D → Spin 3) → ℝ} (hf : Continuous f) (hg : Continuous g) :
    plane β ω r b (fun s => (f s + g s)/2) =
      (plane β ω r b f + plane β ω r b g)/2 := by
  unfold plane planarExpect
  simp_rw [← mul_div_assoc,mul_add]
  rw [integral_div,integral_add (plane_int _ _ _ _ _ _ hf) (plane_int _ _ _ _ _ _ hg)]
  ring

def Admits (β : ℝ) (f : (D → Spin 3) → ℝ) : Prop :=
  Continuous f ∧ ∀ (L : Finset (Site d)) (h : D ⊆ L),
    ∃ P, Envelope β (f ∘ crop h) (f ∘ crop h) P

lemma avg_admits {f g : (D → Spin 3) → ℝ} (hf : Admits β f) (hg : Admits β g) :
    Admits β (fun s => (f s + g s)/2) := by
  refine ⟨(hf.1.add hg.1).div_const _,?_⟩
  intro L h
  obtain ⟨P,hP,hmp,hpf,hpe⟩ := hf.2 L h
  obtain ⟨Q,hQ,hmq,hqf,hqe⟩ := hg.2 L h
  have ha := plane_avg (D := L) β (f := f ∘ crop h) (g := g ∘ crop h)
  have hc := hf.1.comp (continuous_crop h)
  have hd := hg.1.comp (continuous_crop h)
  refine ⟨fun q => (P q + Q q)/2, (hP.add hQ).div_const _, fun x y hxy =>
    div_le_div_of_nonneg_right (add_le_add (hmp hxy) (hmq hxy)) (by norm_num),?_,?_⟩
  · intro ω r b
    exact (ha ω r b hc hd).trans_le (div_le_div_of_nonneg_right
      (add_le_add (hpf ω r b) (hqf ω r b)) (by norm_num))
  · intro r b
    dsimp only
    rw [hpe r b,hqe r b]
    exact (ha _ r b hc hd).symm

def word (xs : List D) (s : D → Spin 3) : ℝ :=
  (xs.map (fun i => (s i : Vec 3) 1)).prod

lemma word_admits (hβ : 0 ≤ β) (xs : List D) : Admits β (word xs) := by
  suffices h : ∀ (Z : (D → Spin 3) → ℂ) (m : ℤ), Mode Z m →
      Admits β (fun s => (Z s).re * word xs s) by
    simpa only [Complex.one_re,one_mul] using h _ _ mode_one
  induction xs with
  | nil =>
    intro Z m hz
    simp only [word,List.map_nil,List.prod_nil,mul_one]
    exact ⟨Complex.continuous_re.comp hz.cont,hz.envelope hβ⟩
  | cons x xs ih =>
    intro Z m hz
    have h := avg_admits (ih _ _ (hz.mul (mode_lateral x)))
      (ih _ _ (hz.mul (mode_lateral x).conj))
    convert h using 1
    funext s
    simp [word]
    <;> ring

lemma word_append (xs ys : List D) (s : D → Spin 3) :
    word (xs ++ ys) s = word xs s * word ys s := by simp [word]

end XYHeisenberg.Axial
