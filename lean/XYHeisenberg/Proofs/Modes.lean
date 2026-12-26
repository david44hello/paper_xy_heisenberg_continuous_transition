-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.Saturation
import all XYHeisenberg.Proofs.Caps
public import Mathlib.Tactic

/-! Finite transverse monomials, their polar form and axial rotations. -/

noncomputable section
open MeasureTheory Classical Filter Topology
open scoped ENNReal
namespace XYHeisenberg.Axial

variable {d : ℕ} {β : ℝ} {D : Finset (Site d)}

public def turn (t : ℝ) : Vec 3 ≃ₗᵢ[ℝ] Vec 3 := CapsProof.rot3Iso true t

@[expose] public section

lemma turn_zero (t : ℝ) (s : Spin 3) : (rotateSpin (turn t) s : Vec 3) 0 = (s : Vec 3) 0 := by
  change (1:ℝ) * (s : Vec 3) 0 = _
  rw [one_mul]

def rotate (t : ℝ) (s : D → Spin 3) (i : D) := rotateSpin (turn t) (s i)

def cis (t : ℝ) : ℂ := (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I

@[simp] lemma cis_re (t : ℝ) : (cis t).re = Real.cos t := by
  simp only [cis,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.ofReal_im,
    mul_zero,zero_mul,sub_zero,add_zero]

@[simp] lemma cis_im (t : ℝ) : (cis t).im = Real.sin t := by
  simp only [cis,Complex.add_im,Complex.ofReal_re,Complex.mul_im,Complex.I_re,Complex.ofReal_im,
    Complex.I_im,mul_zero,mul_one,zero_mul,zero_add,add_zero]

@[simp] lemma cis_zero : cis 0 = 1 := by apply Complex.ext <;> simp

lemma cis_add (x y : ℝ) : cis (x+y) = cis x * cis y := by
  apply Complex.ext <;> simp only [cis_re,cis_im,Complex.mul_re,Complex.mul_im,Real.cos_add,Real.sin_add] <;> ring

lemma cis_neg (x : ℝ) : cis (-x) = star (cis x) := by
  apply Complex.ext <;> simp [Real.cos_neg,Real.sin_neg]

def lateral (i : D) (s : D → Spin 3) : ℂ :=
  ((s i : Vec 3) 1 : ℂ) + ((s i : Vec 3) 2 : ℂ) * Complex.I

@[simp] lemma lateral_re (i : D) (s : D → Spin 3) : (lateral i s).re = (s i : Vec 3) 1 := by
  simp [lateral]

@[simp] lemma lateral_im (i : D) (s : D → Spin 3) : (lateral i s).im = (s i : Vec 3) 2 := by
  simp [lateral]

lemma coordinate_cont (i : D) (j : Fin 3) : Continuous (fun s : D → Spin 3 => (s i : Vec 3) j) := by
  simp_rw [← spinDot_idBasisSpin j]
  exact continuous_spinDot.comp (continuous_const.prodMk (continuous_apply i))

lemma lateral_cont (i : D) : Continuous (lateral i) :=
  (Complex.continuous_ofReal.comp (coordinate_cont i 1)).add
    ((Complex.continuous_ofReal.comp (coordinate_cont i 2)).mul continuous_const)

lemma lateral_turn (i : D) (t : ℝ) (s : D → Spin 3) :
    lateral i (rotate t s) = cis t * lateral i s := by
  apply Complex.ext
  · rw [lateral_re,Complex.mul_re,cis_re,cis_im,lateral_re,lateral_im]
    change (s i : Vec 3) 1 * Real.cos t - (s i : Vec 3) 2 * Real.sin t = _
    ring
  · rw [lateral_im,Complex.mul_im,cis_re,cis_im,lateral_re,lateral_im]
    change (s i : Vec 3) 1 * Real.sin t + (s i : Vec 3) 2 * Real.cos t = _
    ring

lemma lateral_polar (i : D) (r : D → ℝ) (b : D → Bool) (θ : D → ℝ) :
    lateral i (polar r b θ) = (lengths r i : ℂ) * cis (θ i) := by
  apply Complex.ext
  · rw [lateral_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,cis_re,zero_mul,sub_zero]
    rfl
  · rw [lateral_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,cis_im,zero_mul,add_zero]
    rfl

/-- A continuous monomial with an integer rotation exponent and a nonnegative,
increasing radial factor, also on a larger set of sites. -/
structure Mode (Z : (D → Spin 3) → ℂ) (m : ℤ) : Prop where
  cont : Continuous Z
  equiv : ∀ t s, Z (rotate t s) = cis ((m : ℝ)*t) * Z s
  form : ∀ (L : Finset (Site d)) (h : D ⊆ L), ∃ (k : L → ℤ) (P : (L → ℝ) → ℝ),
    Continuous P ∧ Monotone P ∧ (∀ q, 0 ≤ P q) ∧
    ∀ r b θ, Z (crop h (polar r b θ)) = (P (lengths r) : ℂ) * cis (phase k θ)

lemma mode_one : Mode (D := D) (fun _ => 1) 0 := by
  refine ⟨continuous_const,by simp,?_⟩
  intro L h
  exact ⟨0,fun _ => 1,continuous_const,monotone_const,fun _ => zero_le_one,by simp [phase]⟩

lemma mode_lateral (i : D) : Mode (lateral i) 1 := by
  refine ⟨lateral_cont i,by simpa using lateral_turn i,?_⟩
  intro L h
  let j : L := ⟨i.1,h i.2⟩
  let k : L → ℤ := fun x => if x = j then 1 else 0
  refine ⟨k,fun q => clamp01 (q j), continuous_clamp01.comp (continuous_apply j),
    fun q q' hq => monotone_clamp01 (hq j),fun _ => clamp01_nonneg _,?_⟩
  intro r b θ
  have he : phase k θ = θ j := by simp [phase,k]
  dsimp only
  rw [he,clamp_length]
  exact lateral_polar j _ _ _

variable {Z W : (D → Spin 3) → ℂ} {m n : ℤ}

lemma Mode.mul (hz : Mode Z m) (hw : Mode W n) : Mode (fun s => Z s * W s) (m+n) := by
  refine ⟨hz.cont.mul hw.cont,?_,?_⟩
  · intro t s
    rw [hz.equiv,hw.equiv,Int.cast_add,add_mul,cis_add]
    ring
  intro L h
  obtain ⟨k,P,hp,hmp,hnp,hz'⟩ := hz.form L h
  obtain ⟨j,Q,hq,hmq,hnq,hw'⟩ := hw.form L h
  refine ⟨k+j,fun q => P q * Q q,hp.mul hq,fun a b hab =>
    mul_le_mul (hmp hab) (hmq hab) (hnq a) (hnp b),fun q => mul_nonneg (hnp q) (hnq q),?_⟩
  intro r b θ
  have he : phase (k+j) θ = phase k θ + phase j θ := by
    simp only [phase,Pi.add_apply,Int.cast_add,add_mul,Finset.sum_add_distrib]
  rw [hz',hw',he,cis_add,Complex.ofReal_mul]
  ring

lemma Mode.conj (hz : Mode Z m) : Mode (fun s => star (Z s)) (-m) := by
  refine ⟨hz.cont.star,?_,?_⟩
  · intro t s
    rw [hz.equiv,Int.cast_neg,neg_mul,cis_neg,star_mul,mul_comm]
  intro L h
  obtain ⟨k,P,hp,hmp,hnp,hz'⟩ := hz.form L h
  refine ⟨-k,P,hp,hmp,hnp,?_⟩
  intro r b θ
  have he : phase (-k) θ = -phase k θ := by
    simp only [phase,Pi.neg_apply,Int.cast_neg,neg_mul,Finset.sum_neg_distrib]
  rw [hz',he,cis_neg,star_mul,mul_comm]
  simp

end
end XYHeisenberg.Axial
