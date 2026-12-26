-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.FieldLimit

/-! The first coordinate. Its distribution is the projection of the exact
finite sampler. Its limit only needs the nested comparison. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Classical
open scoped ENNReal
namespace XYHeisenberg.Sampling
variable {d n : ℕ}

open Axial
variable {D : Finset (Site d)} {β : ℝ}

def axialWeight (n : ℕ) (β : ℝ) (D : Finset (Site d)) (up : Bool) :=
  if n = 2 then unitWeight β D up else heightWeight β D up

def axialRaw (n : ℕ) (β : ℝ) (D : Finset (Site d)) (up : Bool) :=
  CodingFKG.cubeSeqSample D (fun u => axialWeight n β D up (D.restrict u))

def readAmp (n : ℕ) := if n = 2 then phi2Clamp else clamp01

def radial (n : ℕ) (β : ℝ) (D : Finset (Site d)) (up : Bool) (u : Field d) (x : Site d) :=
  readAmp n (axialRaw n β D up u x)

lemma read_cont (n : ℕ) : Continuous (readAmp n) := by
  unfold readAmp; split; exact continuous_phi2Clamp; exact continuous_clamp01

lemma read_mem (n : ℕ) (s : ℝ) : 0 ≤ readAmp n s ∧ readAmp n s ≤ 1 := by
  unfold readAmp; split
  · exact phi2Clamp_mem_Icc s
  · exact ⟨clamp01_nonneg _,clamp01_le_one _⟩

lemma read_mono (n : ℕ) : Monotone (readAmp n) := by
  unfold readAmp; split; exact monotone_phi2Clamp; exact monotone_clamp01

lemma axial_cont (n : ℕ) (β : ℝ) (D : Finset (Site d)) (up : Bool) : Continuous (axialRaw n β D up) := by
  have h : Continuous (axialWeight n β D up) := by
    unfold axialWeight; split; exact unit_cont ..; exact height_cont ..
  have hp (t) : 0 < axialWeight n β D up t := by
    unfold axialWeight; split; exact density_pos ..; exact height_pos ..
  exact CodingFKG.continuous_cubeSeqSample D
    (h.comp (show Continuous (D.restrict : Field d → D → ℝ) from continuous_pi fun i =>
      continuous_apply i.1)) (fun _ => hp _)

lemma radial_cont (n : ℕ) (β : ℝ) (D : Finset (Site d)) (up : Bool) : Continuous (radial n β D up) :=
  continuous_pi fun x => (read_cont n).comp ((continuous_apply x).comp (axial_cont n β D up))

lemma abs_sign (b : Bool) : |isingSpin b| = 1 := by cases b <;> simp [isingSpin]

def project {n : ℕ} (i : Fin n) (s : D → Spin n) (x : D) := coord i (s x)

lemma project_cont [NeZero n] (D : Finset (Site d)) (i : Fin n) : Continuous (project (D := D) i) :=
  continuous_pi fun j => (coord_cont i).comp (continuous_apply j)

lemma project_two (p : Data2 D) :
    project 0 (assemble2 p) = fun i => phi2Clamp (p.1 i) := by
  ext i
  rw [project,coord,spinDot_idBasisSpin]
  change |isingSpin (p.2.1 i) * phi2Clamp (p.1 i)| = _
  rw [abs_mul,abs_sign,one_mul,abs_of_nonneg (phi2Clamp_mem_Icc _).1]

lemma project_three (p : Data3 D) :
    project 0 (assemble3 p) = onAxis p.1 := by
  ext i
  rw [project,coord,spinDot_idBasisSpin]
  change |isingSpin (p.2.2.1 i) * clamp01 (p.1 i)| = _
  rw [abs_mul,abs_sign,one_mul,abs_of_nonneg (clamp01_nonneg _)]
  rfl

lemma randoms_const (d : ℕ) (a : ℝ) : randoms d (fun _ => a) = a := by
  simp [randoms,Average.ofMeasure]

lemma signed_const (β : ℝ) (r b : D → ℝ) (a : ℝ) : signedAvg β r b (fun _ => a) = a :=
  randoms_const d a

lemma weighted_const (D : Finset (Site d)) (w : (D → ℝ) → ℝ) (a : ℝ) :
    weightedDraw D w (fun _ => a) = a := randoms_const d a

theorem radial_law [NeZero n] (hn : n = 2 ∨ n = 3) (β : ℝ) (D : Finset (Site d)) (up : Bool) :
    FieldLaw β (CodingFKG.iidQuantiles d) D (polarWall n up) 0 (radial n β D up) := by
  intro f hf
  rcases hn with rfl|rfl
  · have h := two_kernel β D up (fun s => f (project 0 s)) (hf.comp (project_cont D 0))
    simp only [project_two,law2,Average.next,signed_const] at h
    exact h
  · have h := three_kernel β D up (fun s => f (project 0 s)) (hf.comp (project_cont D 0))
    simp only [project_three,law3,Average.next,signed_const,weighted_const] at h
    exact h

end XYHeisenberg.Sampling
