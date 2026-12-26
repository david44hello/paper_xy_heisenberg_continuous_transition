-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.BandLimit
public import XYHeisenberg.Proofs.BoxLaw

/-! Every limiting absolute component has the corresponding amplitude
law of the stationary Gibbs state. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Classical
open scoped ENNReal
namespace XYHeisenberg.Sampling
variable {d n : ℕ}

variable {β : ℝ} {D : Finset (Site d)}

lemma coord2 (β : ℝ) (D : Finset (Site d)) (p : Five d) (x : Site d) (i : Fin 2) :
    coord i (spin2 β D p x) = band β D i p.1 x := by
  rw [coord,spinDot_idBasisSpin]
  let t := axialRaw 2 β D false p.1.1 x
  fin_cases i
  · change |isingSpin (bits β D (0 : Fin 2) p x) * phi2Clamp t| = phi2Clamp t
    rw [abs_mul,abs_sign,one_mul,abs_of_nonneg (phi2Clamp_mem_Icc _).1]
  · change |isingSpin (bits β D (1 : Fin 2) p x) * sqrtComp (phi2Clamp t)| = sqrtComp (phi2Clamp t)
    rw [abs_mul,abs_sign,one_mul,abs_of_nonneg (show 0 ≤ sqrtComp (phi2Clamp t) from Real.sqrt_nonneg _)]

lemma short_eq_cap (β : ℝ) (D : Finset (Site d)) (p : Pair d) (x : Site d) :
    cap (short β D p) x = short β D p x :=
  clamp01_eq_of_mem (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _)))

lemma coord3 (β : ℝ) (D : Finset (Site d)) (p : Five d) (x : Site d) (i : Fin 3) :
    coord i (spin3 β D p x) = band β D i p.1 x := by
  rw [coord,spinDot_idBasisSpin]
  let r := axialRaw 3 β D false p.1.1 x
  let t := azimuth β D p.1 x
  let q := short β D p.1 x
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  fin_cases i
  · change |isingSpin (bits β D (0 : Fin 3) p x) * clamp01 r| = clamp01 r
    rw [abs_mul,abs_sign,one_mul,abs_of_nonneg (clamp01_nonneg _)]
  · change |q * (isingSpin (bits β D (1 : Fin 3) p x) * phi2Clamp t)| =
      cap (short β D p.1) x * phi2Clamp t
    rw [short_eq_cap,abs_mul,abs_of_nonneg hq,abs_mul,abs_sign,one_mul,
      abs_of_nonneg (phi2Clamp_mem_Icc _).1]
  · change |q * (isingSpin (bits β D (2 : Fin 3) p x) * sqrtComp (phi2Clamp t))| =
      cap (short β D p.1) x * sqrtComp (phi2Clamp t)
    rw [short_eq_cap,abs_mul,abs_of_nonneg hq,abs_mul,abs_sign,one_mul,
      abs_of_nonneg (show 0 ≤ sqrtComp (phi2Clamp t) from Real.sqrt_nonneg _)]

lemma field_from_box [NeZero n] {S : Five d → Config d n} (hw : ExactBox β D S)
    (i : Fin n) (h : ∀ p x, coord i (S p x) = band β D i p.1 x) :
    FieldLaw β (pairLaw d) D (polarWall n false) i (band β D i) := by
  intro f hf
  have ht := hw (fun s => f (project i s)) (hf.comp (project_cont D i))
  have he (p) : project i (D.restrict (S p)) = D.restrict (band β D i p.1) :=
    funext fun j => h p j.1
  simp_rw [he] at ht
  have hp : (inputs d).map Prod.fst = pairLaw d := by
    rw [inputs,Measure.map_fst_prod, measure_univ,one_smul]
  have hc : Continuous (fun p => f (D.restrict (band β D i p))) :=
    hf.comp (continuous_pi fun j => (continuous_apply j.1).comp (band_cont β D i))
  rw [← hp, integral_map measurable_fst.aemeasurable hc.aestronglyMeasurable]
  exact ht

variable [NeZero n] {μ : Measure (Config d n)}
theorem target_law (H : State β μ) (ho : OrderedFirst n β d) (i : Fin n) :
    (pairLaw d).map (target β i) = μ.map (ampField (idBasisSpin i)) := by
  refine H.field_map (polarWall n false) i (F := fun k => band β (box k) i)
    (fun k => (band_cont ..).measurable) (target_meas β i) ?_ ?_
  · filter_upwards [good_pair H ho] with p hp
    exact band_limit H.hn H.hβ.le ho hp grows_box tendsto_const_nhds i
  · intro k
    rcases H.hn with rfl | rfl
    · exact field_from_box (exact_two β (box k)) i (fun p x => coord2 _ _ p x i)
    · exact field_from_box (exact_three β (box k)) i (fun p x => coord3 _ _ p x i)

theorem target_unique (H : State β μ) (ho : OrderedFirst n β d) (i : Fin n) :
    ∀ᵐ p ∂pairLaw d, (∀ y, 0 ≤ target β i p y) ∧ HasUniqueSignGibbs β (target β i p) := by
  obtain ⟨u,hu⟩ := H.hc
  have hv := id_stationary_regular d n H.hd H.hn u β H.hβ hu μ H.gibbs H.stat (idBasisSpin i)
  let B := {r : Field d | (∀ x, 0 ≤ r x) ∧ HasUniqueSignGibbs β r}
  have hm : MeasurableSet B := measurableSet_hasUniqueSignGibbs β H.hβ
  have ha : ∀ᵐ r ∂(pairLaw d).map (target β i), r ∈ B := by
    rw [target_law H ho]
    apply (ae_map_iff (idContinuous_ampField (d := d) (idBasisSpin i)).measurable.aemeasurable hm).mpr
    exact hv.mono (fun _ h => ⟨fun _ => abs_nonneg _,h⟩)
  exact ae_of_ae_map (target_meas β i).aemeasurable ha

end XYHeisenberg.Sampling
