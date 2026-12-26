-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.RadialLimit

/-! Absolute components as functions of the first two independent fields. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Classical
open scoped ENNReal
namespace XYHeisenberg.Sampling
variable {d n : ℕ}

open Axial
variable {β : ℝ} {D : Finset (Site d)}

abbrev Pair (d : ℕ) := Field d × Field d
abbrev pairLaw (d : ℕ) := (CodingFKG.iidQuantiles d).prod (CodingFKG.iidQuantiles d)

def remainder (r : Field d) : Field d := fun x => sqrtComp (r x)

lemma remain_cont : Continuous (remainder (d := d)) :=
  continuous_pi fun x => Real.continuous_sqrt.comp
    (continuous_const.sub ((continuous_apply x).pow 2))

def long (n : ℕ) (β : ℝ) (D : Finset (Site d)) (p : Pair d) :=
  radial n β D false p.1

def short (β : ℝ) (D : Finset (Site d)) (p : Pair d) :=
  remainder (long 3 β D p)

def azimuth (β : ℝ) (D : Finset (Site d)) : Pair d → Field d :=
  (fun p : Pair d => angularDraw β D true p.1 p.2) ∘
    (fun p => (short β D p,p.2))

def band (β : ℝ) (D : Finset (Site d)) (i : Fin n) (p : Pair d) : Field d :=
  if i.val = 0 then long n β D p
  else if n = 2 then remainder (long n β D p)
  else if i.val = 1 then sideA (short β D p) (azimuth β D p)
  else sideB (short β D p) (azimuth β D p)

lemma long_cont (n : ℕ) (β : ℝ) (D : Finset (Site d)) : Continuous (long n β D) :=
  (radial_cont n β D false).comp continuous_fst

lemma short_cont (β : ℝ) (D : Finset (Site d)) : Continuous (short β D) :=
  remain_cont.comp (long_cont 3 β D)

lemma angular_joint (β : ℝ) (D : Finset (Site d)) :
    Continuous (fun p : Pair d => angularDraw β D true p.1 p.2) :=
  CodingFKG.continuous_cubeSeqSample_param D (angularWeight_cont β D true)
    (fun _ _ => density_pos ..)

lemma azimuth_cont (β : ℝ) (D : Finset (Site d)) : Continuous (azimuth β D) :=
  (angular_joint β D).comp ((short_cont β D).prodMk continuous_snd)

lemma band_cont (β : ℝ) (D : Finset (Site d)) (i : Fin n) :
    Continuous (band β D i) := by
  have hu (x) := (continuous_apply x).comp (short_cont β D)
  have ht (x) := continuous_phi2Clamp.comp ((continuous_apply x).comp (azimuth_cont β D))
  unfold band
  split_ifs
  · exact long_cont ..
  · exact remain_cont.comp (long_cont ..)
  · exact continuous_pi fun x => (continuous_clamp01.comp (hu x)).mul (ht x)
  · exact continuous_pi fun x => (continuous_clamp01.comp (hu x)).mul
      (Real.continuous_sqrt.comp (continuous_const.sub ((ht x).pow 2)))

lemma band_nn (β : ℝ) (D : Finset (Site d)) (i : Fin n) (p : Pair d) : 0 ≤ band β D i p := by
  unfold band
  split_ifs
  · exact fun x => (read_mem n _).1
  · exact fun x => Real.sqrt_nonneg _
  · exact sideA_nn _ _
  · exact sideB_nn _ _

def splitMove (z : Site d) (p : Pair d) : Pair d :=
  (CodingFKG.shiftField z p.1, CodingFKG.shiftField z p.2)

lemma short_add (β : ℝ) (z : Site d) (k : ℕ) (p : Pair d) :
    CodingFKG.shiftField z (short β (shiftedBox z k) p) = short β (box k) (splitMove z p) := by
  ext x
  exact congrArg sqrtComp (congrFun (radial_add 3 β z k false p.1) x)

lemma azimuth_add (β : ℝ) (z : Site d) (k : ℕ) (p : Pair d) :
    CodingFKG.shiftField z (azimuth β (shiftedBox z k) p) = azimuth β (box k) (splitMove z p) := by
  simp only [azimuth,Function.comp_apply]
  rw [angularDraw_add,short_add]; rfl

lemma band_add (β : ℝ) (z : Site d) (k : ℕ) (i : Fin n) (p : Pair d) :
    CodingFKG.shiftField z (band β (shiftedBox z k) i p) = band β (box k) i (splitMove z p) := by
  unfold band
  split_ifs
  · exact radial_add n β z k false p.1
  · exact congrArg remainder (radial_add n β z k false p.1)
  · exact congrArg₂ sideA (short_add β z k p) (azimuth_add β z k p)
  · exact congrArg₂ sideB (short_add β z k p) (azimuth_add β z k p)

def raw2 (β : ℝ) (D : Finset (Site d)) (u : Field d) := draw D (unitWeight β D false) u
def raw3 (β : ℝ) (D : Finset (Site d)) (u : Field d) := draw D (heightWeight β D false) u
def rel3 (β : ℝ) (D : Finset (Site d)) (p : Pair d) :=
  draw D (relativeWeight β D false (raw3 β D p.1)) p.2

lemma short_restrict (β : ℝ) (D : Finset (Site d)) (p : Pair d) :
    boundedField D (short β D p) = lengths (raw3 β D p.1) := by
  ext i
  exact clamp_length (raw3 β D p.1) i

lemma short_out (β : ℝ) (D : Finset (Site d)) (p : Pair d) (x : Site d) (hx : x ∉ D) :
    short β D p x = 1 := by
  have he : axialRaw 3 β D false p.1 x = 0 :=
    CodingFKG.seqList_off _ _ _ _ (mt CodingFKG.mem_sortedSites.mp hx)
  simp [short, remainder,long,radial,he,readAmp,clamp01,sqrtComp]

lemma short_pin (β : ℝ) (D : Finset (Site d)) (p : Pair d) :
    outside β D (short β D p) = wall β D true := by
  ext i
  refine congrArg (β * ·) (Finset.sum_congr rfl fun y hy => ?_)
  rw [short_out β D p y (Finset.mem_sdiff.mp hy).2]
  simp [clamp01]

lemma azimuth_restrict (β : ℝ) (D : Finset (Site d)) (p : Pair d) :
    D.restrict (azimuth β D p) = rel3 β D p := by
  have he : angularDensity β D true (short β D p) =
      relativeWeight β D false (raw3 β D p.1) := by
    rw [angularDensity,short_restrict,short_pin]; rfl
  simp only [azimuth,Function.comp_apply,angularDraw]
  unfold angularWeight
  rw [he]
  rfl

lemma band2_fst (β : ℝ) (D : Finset (Site d)) (p : Pair d) :
    D.restrict (band β D (0 : Fin 2) p) = major 1 (raw2 β D p.1) := by
  ext i; rw [major,Pi.one_apply,one_mul]; rfl

lemma band2_snd (β : ℝ) (D : Finset (Site d)) (p : Pair d) :
    D.restrict (band β D (1 : Fin 2) p) = minor 1 (raw2 β D p.1) := by
  ext i; rw [minor,Pi.one_apply,one_mul]; rfl

lemma band3_fst (β : ℝ) (D : Finset (Site d)) (p : Pair d) :
    D.restrict (band β D (0 : Fin 3) p) = onAxis (raw3 β D p.1) := rfl

lemma band3_snd (β : ℝ) (D : Finset (Site d)) (p : Pair d) :
    D.restrict (band β D (1 : Fin 3) p) = major (lengths (raw3 β D p.1)) (rel3 β D p) := by
  rw [← short_restrict β D p, ← azimuth_restrict]; rfl

lemma band3_last (β : ℝ) (D : Finset (Site d)) (p : Pair d) :
    D.restrict (band β D (2 : Fin 3) p) = minor (lengths (raw3 β D p.1)) (rel3 β D p) := by
  rw [← short_restrict β D p, ← azimuth_restrict]; rfl

end XYHeisenberg.Sampling
