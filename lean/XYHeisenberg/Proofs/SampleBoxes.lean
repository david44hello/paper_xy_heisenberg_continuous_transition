-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.SampleBands
public import XYHeisenberg.Proofs.SampleChannels

/-! Finite spin samples assembled from two amplitude channels and one
independent quantile field per Cartesian sign. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Classical
open scoped ENNReal
namespace XYHeisenberg.Sampling
variable {d n : ℕ}

open CodingFKG
variable {D : Finset (Site d)}

def selected (i : Fin n) : Bool := decide (i.val = 1)

def bitWeight (β : ℝ) (D : Finset (Site d)) (i : Fin n) (p : Pair d) (σ : SignConfig d) :=
  componentW β (D.restrict (band β D i p)) (wall β D (selected i)) (D.restrict σ)

def bits (β : ℝ) (D : Finset (Site d)) (i : Fin n) : Five d → SignConfig d :=
  (fun t : Pair d × Field d => cubeSignSample D (bitWeight β D i t.1) t.2) ∘
    (fun p => (p.1,noise i p.2))

lemma bit_meas (β : ℝ) (D : Finset (Site d)) (i : Fin n) :
    Measurable (bits β D i) := by
  have hr : Continuous (fun p => D.restrict (band β D i p)) :=
    continuous_pi fun j => (continuous_apply j.1).comp (band_cont β D i)
  have hw (σ : SignConfig d) : Measurable (fun p => bitWeight β D i p σ) :=
    (componentW_cont β hr (continuous_const (y := wall β D (selected i)))
      (continuous_const (y := D.restrict σ))).measurable
  exact (measurable_cubeSignSample_param D (W := bitWeight β D i) hw).comp
    (measurable_fst.prodMk ((noise_cont i).measurable.comp measurable_snd))

def spin2 (β : ℝ) (D : Finset (Site d)) (p : Five d) (x : Site d) : Spin 2 :=
  idCircleSpinFromQuad (axialRaw 2 β D false p.1.1 x)
    (bits β D (0 : Fin 2) p x) (bits β D (1 : Fin 2) p x)

def spin3 (β : ℝ) (D : Finset (Site d)) (p : Five d) (x : Site d) : Spin 3 :=
  idSphereSpinFromSpin2 (axialRaw 3 β D false p.1.1 x) (bits β D (0 : Fin 3) p x)
    (idCircleSpinFromQuad (azimuth β D p.1 x)
      (bits β D (1 : Fin 3) p x) (bits β D (2 : Fin 3) p x))

lemma pull {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {u : Y → Z} {v : X → Y} (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun a => u (v a)) := hu.comp hv

lemma quad_meas {X : Type} [MeasurableSpace X] {r : X → ℝ} {b c : X → Bool}
    (hr : Measurable r) (hb : Measurable b) (hc : Measurable c) :
    Measurable (fun x => idCircleSpinFromQuad (r x) (b x) (c x)) :=
  continuous_idCircleSpinFromQuad.measurable.comp ((hr.prodMk hb).prodMk hc)

lemma cyl_meas {X : Type} [MeasurableSpace X] {r : X → ℝ} {b : X → Bool} {v : X → Spin 2}
    (hr : Measurable r) (hb : Measurable b) (hv : Measurable v) :
    Measurable (fun x => idSphereSpinFromSpin2 (r x) (b x) (v x)) :=
  pull (v := fun x => ((r x,b x),v x)) continuous_idSphereSpinFromSpin2.measurable
    ((hr.prodMk hb).prodMk hv)

lemma spin2_meas (β : ℝ) (D : Finset (Site d)) : Measurable (spin2 β D) := by
  apply measurable_pi_iff.mpr
  intro x
  have hr : Measurable (fun p : Five d => axialRaw 2 β D false p.1.1 x) :=
    (measurable_pi_apply x).comp ((axial_cont 2 β D false).measurable.comp
      (measurable_fst.comp measurable_fst))
  have hs (i : Fin 2) : Measurable (fun p => bits β D i p x) :=
    (measurable_pi_apply x).comp (bit_meas ..)
  exact quad_meas hr (hs 0) (hs 1)

lemma spin3_meas (β : ℝ) (D : Finset (Site d)) : Measurable (spin3 β D) := by
  apply measurable_pi_iff.mpr
  intro x
  have hr : Measurable (fun p : Five d => axialRaw 3 β D false p.1.1 x) :=
    (measurable_pi_apply x).comp ((axial_cont 3 β D false).measurable.comp
      (measurable_fst.comp measurable_fst))
  have ht : Measurable (fun p : Five d => azimuth β D p.1 x) :=
    (measurable_pi_apply x).comp ((azimuth_cont β D).measurable.comp measurable_fst)
  have hs (i : Fin 3) : Measurable (fun p => bits β D i p x) :=
    (measurable_pi_apply x).comp (bit_meas ..)
  exact cyl_meas hr (hs 0) (quad_meas ht (hs 1) (hs 2))

lemma bit_restrict (β : ℝ) (D : Finset (Site d)) (i : Fin n) (p : Five d) :
    D.restrict (bits β D i p) =
      signedDraw β (D.restrict (band β D i p.1)) (wall β D (selected i)) (noise i p.2) := rfl

def params2 (β : ℝ) (D : Finset (Site d)) (p : Five d) : Data2 D :=
  let t := raw2 β D p.1.1
  (t, signedDraw β (major 1 t) (wall β D false) p.2.1,
    signedDraw β (minor 1 t) (wall β D true) p.2.2.1)

def params3 (β : ℝ) (D : Finset (Site d)) (p : Five d) : Data3 D :=
  let r := raw3 β D p.1.1
  let t := rel3 β D p.1
  (r,t,signedDraw β (onAxis r) (wall β D false) p.2.1,
    signedDraw β (major (Axial.lengths r) t) (wall β D true) p.2.2.1,
    signedDraw β (minor (Axial.lengths r) t) 0 p.2.2.2)

lemma spin2_restrict (β : ℝ) (D : Finset (Site d)) (p : Five d) :
    D.restrict (spin2 β D p) = assemble2 (params2 β D p) := by
  change assemble2 (raw2 β D p.1.1, D.restrict (bits β D (0 : Fin 2) p),
    D.restrict (bits β D (1 : Fin 2) p)) = _
  rw [bit_restrict,bit_restrict,band2_fst,band2_snd]; rfl

lemma spin3_restrict (β : ℝ) (D : Finset (Site d)) (p : Five d) :
    D.restrict (spin3 β D p) = assemble3 (params3 β D p) := by
  change assemble3 (raw3 β D p.1.1,D.restrict (azimuth β D p.1),
    D.restrict (bits β D (0 : Fin 3) p), D.restrict (bits β D (1 : Fin 3) p),
    D.restrict (bits β D (2 : Fin 3) p)) = _
  rw [azimuth_restrict,bit_restrict,bit_restrict,bit_restrict,band3_fst,band3_snd,band3_last]
  rfl

end XYHeisenberg.Sampling
