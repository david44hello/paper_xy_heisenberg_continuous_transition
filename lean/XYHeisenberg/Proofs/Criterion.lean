-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.JointAmplitude

/-! Identification of a zero-field Gibbs state from the transverse
comparisons along the axes in Section 7. No stationarity is required of
the state being identified. -/

@[expose] public section
noncomputable section
open MeasureTheory Classical Filter Topology
open scoped ENNReal
namespace XYHeisenberg.Axial

variable {d : ℕ} {β : ℝ} {D : Finset (Site d)}

variable {μ η : Measure (Config d 3)}

lemma reconstruct (H : Reference β μ) (hη : IsZeroFieldGibbsState β η)
    (ha : η.map absCoordField = μ.map absCoordField) : η = μ := by
  obtain ⟨u,hu⟩ := H.hc
  have hr (i : Fin 3) : RegularAxis β μ (idBasisSpin i) :=
    id_stationary_regular d 3 H.hd (Or.inr rfl) u β H.hβ hu μ H.gibbs H.stat (idBasisSpin i)
  have hr' (i : Fin 3) : RegularAxis β η (idBasisSpin i) := by
    apply id_regularAxis_of_ampField_eq H.hβ _ (hr i)
    let π := fun (r : Site d → Fin 3 → ℝ) (x : Site d) => r x i
    have he : ampField (d := d) (idBasisSpin i) = π ∘ absCoordField := by
      ext s x; simp [π,ampField,absCoordField,spinDot_idBasisSpin]
    have hp : Measurable π := measurable_pi_iff.mpr fun x =>
      (measurable_pi_apply i).comp (measurable_pi_apply x)
    rw [he,← Measure.map_map hp idContinuous_absCoordField.measurable,
      ← Measure.map_map hp idContinuous_absCoordField.measurable,ha]
  have hab (i : Fin 3) (s : Config d 3) :
      (fun x => |(s x : Vec 3) i|) = ampField (idBasisSpin i) s := by
    ext x
    simp [ampField,spinDot_idBasisSpin]
  apply spin_law_eq_of_absCoord_eq_and_unique_signs d 3 β H.hβ η μ hη H.gibbs ha
  · intro i
    simpa only [RegularAxis,hab i] using hr' i
  · intro i
    simpa only [RegularAxis,hab i] using hr i

theorem criterion_three (H : Reference β μ) : TransverseCriterion β μ := by
  intro η hη haxes
  have : IsProbabilityMeasure η := hη.1
  obtain ⟨u,v,huv,hu,hv⟩ := (haxes.resolve_left (fun h => by have := h.1; omega)).2
  let R := idHouseholderIso u (idBasisSpin 0)
  have he : rotateSpin R u = idBasisSpin 0 := rotateSpin_idHouseholderIso _ _
  let ν := η.map (rotateConfig R)
  have hν : IsZeroFieldGibbsState β ν := idIsZeroFieldGibbsState_map_rotateConfig β η hη R
  have hU := transverseBound_map_rotateConfig β η u hu R
  have hV := transverseBound_map_rotateConfig β η v hv R
  have hsep : |spinDot (rotateSpin R u) (rotateSpin R v)| < 1 := by
    rw [idSpinDot_rotateSpin]; exact huv
  have hi : Isotropic ν := isotropic_of_pair H hν hsep hU hV
  rw [he] at hU
  have hn : ν = μ := reconstruct H hν (amplitudes H hν hU hi)
  calc
    η = η.map id := Measure.map_id.symm
    _ = ν.map (rotateConfig R.symm) := by
      unfold ν
      rw [Measure.map_map (idContinuous_rotateConfig _).measurable
        (idContinuous_rotateConfig _).measurable]
      congr 1
      exact funext fun s => (idRotateConfig_symm_comp R s).symm
    _ = μ := by rw [hn,H.symm]

end XYHeisenberg.Axial

namespace XYHeisenberg

theorem transverse_criterion
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (u : Spin n)
    (β : ℝ) (hβ : 0 < β) (hc : β ≤ betaC d n u)
    (μ : Measure (Config d n)) (hg : IsZeroFieldGibbsState β μ) (hs : IsStationary μ) :
    TransverseCriterion β μ := by
  rcases hn with rfl | rfl
  · exact transverse_criterion_two d hd u β hβ hc μ hg hs
  · exact Axial.criterion_three ⟨hd,hβ,⟨u,hc⟩,hg,hs⟩

end XYHeisenberg
