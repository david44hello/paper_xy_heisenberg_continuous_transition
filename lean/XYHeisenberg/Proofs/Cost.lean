-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Defs.Later
public import XYHeisenberg.Proofs.Interfaces
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Tactic

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Classical InformationTheory
open scoped ENNReal NNReal BoundedContinuousFunction

namespace XYHeisenberg

section CostAndEntropyBounds

/-- Monotonicity of `UniformLocalLimit` in the boundary predicate. -/
theorem UniformLocalLimit.mono {d n : ℕ} {β : ℝ} {μ : Measure (Config d n)}
    {P Q : Finset (Site d) → Config d n → Prop}
    (hQ : UniformLocalLimit β μ Q) (hPQ : ∀ Λ b, P Λ b → Q Λ b) :
    UniformLocalLimit β μ P := by
  intro D f hf ε hε
  obtain ⟨R, hR⟩ := hQ D f hf ε hε
  exact ⟨R, fun Λ hcube hbox b hb => hR Λ hcube hbox b (hPQ Λ b hb)⟩

private lemma nnNeighbors_symm {d : ℕ} (x y : Site d) :
    y ∈ nnNeighbors x ↔ x ∈ nnNeighbors y := by
  constructor <;>
  · intro h
    simp only [nnNeighbors, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at h ⊢
    rcases h with ⟨i, h | h⟩
    · refine ⟨i, Or.inr ?_⟩
      ext k
      have hk := congrFun h k
      simp only [Pi.add_apply, Pi.sub_apply] at hk ⊢
      omega
    · refine ⟨i, Or.inl ?_⟩
      ext k
      have hk := congrFun h k
      simp only [Pi.add_apply, Pi.sub_apply] at hk ⊢
      omega

private lemma card_nnNeighbors_le {d : ℕ} (x : Site d) :
    (nnNeighbors x).card ≤ 2 * d := by
  unfold nnNeighbors
  calc ((Finset.univ : Finset (Fin d)).biUnion (fun i => {x + unitStep i, x - unitStep i})).card
      ≤ ∑ i : Fin d, ({x + unitStep i, x - unitStep i} : Finset (Site d)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin d, 2 := Finset.sum_le_sum fun _ _ => Finset.card_le_two
    _ = 2 * d := by simp [mul_comm]

private lemma boundaryCost_nonneg {d n : ℕ} (Λ : Finset (Site d)) (b c : Config d n) :
    0 ≤ boundaryCost Λ b c :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- Modifying at most `M` exterior spins incurs a boundary cost of at most `4 * d * M`. -/
theorem boundaryCost_le_of_card_filter_le {d n : ℕ}
    (Λ : Finset (Site d)) (b c : Config d n) (M : ℕ)
    (hcard : ((exteriorSites Λ).filter fun j => b j ≠ c j).card ≤ M) :
    boundaryCost Λ b c ≤ (4 * d * M : ℝ) := by
  let S : Finset (Site d) := (exteriorSites Λ).filter fun j => b j ≠ c j
  have hnorm_two : ∀ j : Site d, ‖(b j : Vec n) - (c j : Vec n)‖ ≤ 2 := fun j => by
    calc ‖(b j : Vec n) - (c j : Vec n)‖
        ≤ ‖(b j : Vec n)‖ + ‖(c j : Vec n)‖ := norm_sub_le _ _
      _ = 1 + 1 := by
          rw [mem_sphere_zero_iff_norm.mp (b j).2, mem_sphere_zero_iff_norm.mp (c j).2]
      _ = 2 := by norm_num
  have hrow : ∀ i ∈ Λ,
      ‖∑ j ∈ nnNeighbors i \ Λ, ((b j : Vec n) - (c j : Vec n))‖ ≤
        ∑ j ∈ S, (if j ∈ nnNeighbors i then (2 : ℝ) else 0) := by
    intro i hi
    calc ‖∑ j ∈ nnNeighbors i \ Λ, ((b j : Vec n) - (c j : Vec n))‖
        ≤ ∑ j ∈ nnNeighbors i \ Λ, ‖(b j : Vec n) - (c j : Vec n)‖ := norm_sum_le _ _
      _ = ∑ j ∈ (nnNeighbors i \ Λ).filter (fun j => b j ≠ c j),
            ‖(b j : Vec n) - (c j : Vec n)‖ := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot => ?_
          simp only [Finset.mem_filter, not_and, not_not] at hnot
          simp [hnot hj]
      _ ≤ ∑ j ∈ (nnNeighbors i \ Λ).filter (fun j => b j ≠ c j),
            (if j ∈ nnNeighbors i then (2 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjn : j ∈ nnNeighbors i := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj).1).1
          simpa [hjn] using hnorm_two j
      _ ≤ ∑ j ∈ S, (if j ∈ nnNeighbors i then (2 : ℝ) else 0) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
          intro j hj
          rcases Finset.mem_filter.mp hj with ⟨hjs, hjne⟩
          rcases Finset.mem_sdiff.mp hjs with ⟨hjn, hjnotΛ⟩
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨i, hi, hjn⟩, hjnotΛ⟩, hjne⟩
  calc boundaryCost Λ b c
      ≤ ∑ i ∈ Λ, ∑ j ∈ S, (if j ∈ nnNeighbors i then (2 : ℝ) else 0) :=
        Finset.sum_le_sum hrow
    _ = ∑ j ∈ S, ∑ i ∈ Λ, (if j ∈ nnNeighbors i then (2 : ℝ) else 0) := Finset.sum_comm
    _ ≤ ∑ _j ∈ S, (4 * (d : ℝ)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hcol : ∑ i ∈ Λ, (if j ∈ nnNeighbors i then (2 : ℝ) else 0) ≤
            ∑ _i ∈ nnNeighbors j, (2 : ℝ) := by
          calc ∑ i ∈ Λ, (if j ∈ nnNeighbors i then (2 : ℝ) else 0)
              = ∑ i ∈ Λ, (if i ∈ nnNeighbors j then (2 : ℝ) else 0) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                simp only [nnNeighbors_symm i j]
            _ = ∑ _i ∈ Λ.filter (fun i => i ∈ nnNeighbors j), (2 : ℝ) := by
                rw [Finset.sum_filter]
            _ ≤ ∑ _i ∈ nnNeighbors j, (2 : ℝ) := by
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
                intro i hi
                exact (Finset.mem_filter.mp hi).2
        calc ∑ i ∈ Λ, (if j ∈ nnNeighbors i then (2 : ℝ) else 0)
            ≤ ∑ _i ∈ nnNeighbors j, (2 : ℝ) := hcol
          _ = ((nnNeighbors j).card : ℝ) * 2 := by simp
          _ ≤ ((2 * d : ℕ) : ℝ) * 2 := by
              gcongr
              exact_mod_cast card_nnNeighbors_le j
          _ = 4 * (d : ℝ) := by push_cast; ring
    _ = (S.card : ℝ) * (4 * (d : ℝ)) := by simp
    _ ≤ (M : ℝ) * (4 * (d : ℝ)) := by gcongr
    _ = (4 * d * M : ℝ) := by ring

private lemma abs_edgeEnergy_glue_sub_le {d n : ℕ} (β : ℝ) (Λ : Finset (Site d))
    (σ : Λ → Spin n) (b c : Config d n) :
    |edgeEnergy β Λ (glue Λ σ b) - edgeEnergy β Λ (glue Λ σ c)| ≤
      |β| * boundaryCost Λ b c := by
  let term : Config d n → Sym2 (Site d) → ℝ := fun ω e =>
    Sym2.lift ⟨fun x y => spinDot (ω x) (ω y), fun _ _ => spinDot_symm _ _⟩ e
  have hdiff : edgeEnergy β Λ (glue Λ σ b) - edgeEnergy β Λ (glue Λ σ c) =
      β * ∑ e ∈ boundaryEdges Λ, (term (glue Λ σ b) e - term (glue Λ σ c) e) := by
    unfold edgeEnergy
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    unfold boundaryEdges
    rw [← Finset.sum_filter_add_sum_filter_not (touchingEdges Λ) (fun e => ∀ v ∈ e, v ∈ Λ)]
    have hzero : ∑ e ∈ (touchingEdges Λ).filter (fun e => ∀ v ∈ e, v ∈ Λ),
        (term (glue Λ σ b) e - term (glue Λ σ c) e) = 0 := by
      refine Finset.sum_eq_zero fun e he => ?_
      have hall := (Finset.mem_filter.mp he).2
      induction e using Sym2.ind with
      | _ x y =>
        have hx : x ∈ Λ := hall x (Sym2.mem_mk_left x y)
        have hy : y ∈ Λ := hall y (Sym2.mem_mk_right x y)
        simp [term, glue, hx, hy]
    rw [hzero, zero_add]
  have hbij : ∑ e ∈ boundaryEdges Λ, (term (glue Λ σ b) e - term (glue Λ σ c) e) =
      ∑ ij ∈ Λ.sigma (fun i => nnNeighbors i \ Λ),
        (spinDot (glue Λ σ b ij.1) (b ij.2) - spinDot (glue Λ σ c ij.1) (c ij.2)) := by
    symm
    refine Finset.sum_bij (fun ij _ => s(ij.1, ij.2)) ?_ ?_ ?_ ?_
    · intro ij hij
      rcases Finset.mem_sigma.mp hij with ⟨hi, hj⟩
      rcases Finset.mem_sdiff.mp hj with ⟨hjn, hjnotΛ⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
        ⟨ij.1, hi, Finset.mem_image.mpr ⟨ij.2, hjn, rfl⟩⟩, ?_⟩
      intro hall
      exact hjnotΛ (hall ij.2 (Sym2.mem_mk_right _ _))
    · intro ij₁ hij₁ ij₂ hij₂ heq
      rcases Finset.mem_sigma.mp hij₁ with ⟨hi₁, hj₁⟩
      rcases Finset.mem_sigma.mp hij₂ with ⟨_, hj₂⟩
      have hj₂not : ij₂.2 ∉ Λ := (Finset.mem_sdiff.mp hj₂).2
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Sigma.ext h1 (heq_of_eq h2)
      · exfalso; exact hj₂not (h1 ▸ hi₁)
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨het, hnotall⟩
      rcases Finset.mem_biUnion.mp het with ⟨i, hi, himg⟩
      rcases Finset.mem_image.mp himg with ⟨j, hjn, rfl⟩
      have hjnot : j ∉ Λ := by
        intro hjΛ
        apply hnotall
        intro v hv
        rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
      exact ⟨⟨i, j⟩, Finset.mem_sigma.mpr ⟨hi, Finset.mem_sdiff.mpr ⟨hjn, hjnot⟩⟩, rfl⟩
    · intro ij hij
      rcases Finset.mem_sigma.mp hij with ⟨hi, hj⟩
      have hjnot : ij.2 ∉ Λ := (Finset.mem_sdiff.mp hj).2
      simp [term, glue, hi, hjnot]
  rw [hdiff, hbij, Finset.sum_sigma, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg β)
  calc |∑ i ∈ Λ, ∑ j ∈ nnNeighbors i \ Λ,
          (spinDot (glue Λ σ b i) (b j) - spinDot (glue Λ σ c i) (c j))|
      ≤ ∑ i ∈ Λ, |∑ j ∈ nnNeighbors i \ Λ,
          (spinDot (glue Λ σ b i) (b j) - spinDot (glue Λ σ c i) (c j))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Λ, ‖∑ j ∈ nnNeighbors i \ Λ, ((b j : Vec n) - (c j : Vec n))‖ := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hinner : ∑ j ∈ nnNeighbors i \ Λ,
            (spinDot (glue Λ σ b i) (b j) - spinDot (glue Λ σ c i) (c j)) =
            inner ℝ (σ ⟨i, hi⟩ : Vec n)
              (∑ j ∈ nnNeighbors i \ Λ, ((b j : Vec n) - (c j : Vec n))) := by
          rw [inner_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [glue, hi, ↓reduceDIte, spinDot, inner_sub_right]
        rw [hinner]
        calc |inner ℝ (σ ⟨i, hi⟩ : Vec n)
                (∑ j ∈ nnNeighbors i \ Λ, ((b j : Vec n) - (c j : Vec n)))|
            ≤ ‖(σ ⟨i, hi⟩ : Vec n)‖ *
                ‖∑ j ∈ nnNeighbors i \ Λ, ((b j : Vec n) - (c j : Vec n))‖ :=
              abs_real_inner_le_norm _ _
          _ = ‖∑ j ∈ nnNeighbors i \ Λ, ((b j : Vec n) - (c j : Vec n))‖ := by
              rw [mem_sphere_zero_iff_norm.mp (σ ⟨i, hi⟩).2, one_mul]
    _ = boundaryCost Λ b c := rfl

private lemma klDiv_tilted_le_of_abs_sub_le {Ω : Type*}
    [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (ν₀ : Measure Ω) [IsProbabilityMeasure ν₀]
    (E₁ E₂ : Ω → ℝ) (hE₁ : Continuous E₁) (hE₂ : Continuous E₂)
    (M : ℝ) (hdiff : ∀ x, |E₁ x - E₂ x| ≤ M) :
    klDiv (ν₀.tilted E₁) (ν₀.tilted E₂) ≤ ENNReal.ofReal (2 * M) := by
  let Q : Measure Ω := ν₀.tilted E₂
  let Δ : Ω → ℝ := fun x => E₁ x - E₂ x
  have hexp₂ : Integrable (fun x => Real.exp (E₂ x)) ν₀ :=
    (Real.continuous_exp.comp hE₂).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have : IsProbabilityMeasure Q := isProbabilityMeasure_tilted hexp₂
  have hΔ_cont : Continuous Δ := hE₁.sub hE₂
  have hexpΔ : Integrable (fun x => Real.exp (Δ x)) Q :=
    (Real.continuous_exp.comp hΔ_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hP_eq : ν₀.tilted E₁ = Q.tilted Δ := by
    rw [tilted_tilted hexp₂ Δ]
    congr 1
    ext x
    simp [Δ]
  rw [hP_eq]
  let P : Measure Ω := Q.tilted Δ
  have : IsProbabilityMeasure P := isProbabilityMeasure_tilted hexpΔ
  have hPQ : P ≪ Q := tilted_absolutelyContinuous Q Δ
  have hllr_Q : llr P Q =ᵐ[Q] fun x => Δ x - Real.log (∫ y, Real.exp (Δ y) ∂Q) :=
    log_rnDeriv_tilted_left_self hexpΔ
  have hllr_P : llr P Q =ᵐ[P] fun x => Δ x - Real.log (∫ y, Real.exp (Δ y) ∂Q) :=
    hPQ.ae_le hllr_Q
  have hΔ_int : Integrable Δ P :=
    hΔ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hllr_int : Integrable (llr P Q) P :=
    (hΔ_int.sub (integrable_const _)).congr hllr_P.symm
  rw [klDiv_of_ac_of_integrable hPQ hllr_int]
  refine ENNReal.ofReal_le_ofReal ?_
  have hreal_univ : Q.real Set.univ - P.real Set.univ = 0 := by simp
  have hint_eq : ∫ x, llr P Q x ∂P =
      (∫ x, Δ x ∂P) - Real.log (∫ y, Real.exp (Δ y) ∂Q) := by
    rw [integral_congr_ae hllr_P, integral_sub hΔ_int (integrable_const _), integral_const]
    simp
  have h1 : ∫ x, Δ x ∂P ≤ M := by
    calc ∫ x, Δ x ∂P ≤ ∫ _x, M ∂P :=
          integral_mono hΔ_int (integrable_const M) fun x => (abs_le.mp (hdiff x)).2
      _ = M := by simp
  have h2 : -M ≤ Real.log (∫ y, Real.exp (Δ y) ∂Q) := by
    have hexp_le : Real.exp (-M) ≤ ∫ y, Real.exp (Δ y) ∂Q := by
      calc Real.exp (-M) = ∫ _y, Real.exp (-M) ∂Q := by simp
        _ ≤ ∫ y, Real.exp (Δ y) ∂Q :=
            integral_mono (integrable_const _) hexpΔ fun y =>
              Real.exp_le_exp.mpr (abs_le.mp (hdiff y)).1
    calc -M = Real.log (Real.exp (-M)) := (Real.log_exp (-M)).symm
      _ ≤ Real.log (∫ y, Real.exp (Δ y) ∂Q) :=
          Real.log_le_log (Real.exp_pos (-M)) hexp_le
  linarith

/-- A uniform bound `C` on `boundaryCost Λ b c` changes the interior Hamiltonian by at most `β * C`
and therefore costs at most `2 * β * C` in relative entropy `boundaryEntropy β Λ b c`. -/
theorem boundaryEntropy_le_of_boundaryCost_le {d n : ℕ} [NeZero n]
    {β : ℝ} (hβ : 0 < β) (Λ : Finset (Site d)) (b c : Config d n)
    (C : ℝ) (hcost : boundaryCost Λ b c ≤ C) :
    boundaryEntropy β Λ b c ≤ ENNReal.ofReal (2 * β * C) := by
  unfold boundaryEntropy zeroFieldGibbsInterior
  have h1 : klDiv ((refMeasure Λ n).tilted (fun σ => edgeEnergy β Λ (glue Λ σ b)))
      ((refMeasure Λ n).tilted (fun σ => edgeEnergy β Λ (glue Λ σ c))) ≤
      ENNReal.ofReal (2 * (β * C)) := by
    refine klDiv_tilted_le_of_abs_sub_le (refMeasure Λ n)
      (fun σ => edgeEnergy β Λ (glue Λ σ b))
      (fun σ => edgeEnergy β Λ (glue Λ σ c))
      (continuous_edgeEnergy_glue β Λ b)
      (continuous_edgeEnergy_glue β Λ c)
      (β * C) fun σ => ?_
    calc |edgeEnergy β Λ (glue Λ σ b) - edgeEnergy β Λ (glue Λ σ c)|
        ≤ |β| * boundaryCost Λ b c := abs_edgeEnergy_glue_sub_le β Λ σ b c
      _ = β * boundaryCost Λ b c := by rw [abs_of_pos hβ]
      _ ≤ β * C := mul_le_mul_of_nonneg_left hcost hβ.le
  simpa [mul_assoc] using h1

private lemma integral_sub_log_integral_exp_le_klDiv {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (F : Ω → ℝ) (hfP : Integrable F P) (hfQ : Integrable (fun x => Real.exp (F x)) Q)
    (C : ℝ) (hC : 0 ≤ C) (hkl : klDiv P Q ≤ ENNReal.ofReal C) :
    (∫ x, F x ∂P) - Real.log (∫ x, Real.exp (F x) ∂Q) ≤ C := by
  have hne : klDiv P Q ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl
  obtain ⟨hPQ, hint_llr⟩ := klDiv_ne_top_iff.mp hne
  have : IsProbabilityMeasure (Q.tilted F) := isProbabilityMeasure_tilted hfQ
  have hP_Qtilt : P ≪ Q.tilted F := hPQ.trans (absolutelyContinuous_tilted hfQ)
  have hint_tilt : Integrable (llr P (Q.tilted F)) P :=
    integrable_llr_tilted_right hPQ hfP hint_llr hfQ
  have hnonneg := integral_llr_add_sub_measure_univ_nonneg hP_Qtilt hint_tilt
  simp only [probReal_univ, add_sub_cancel_right] at hnonneg
  rw [integral_llr_tilted_right hPQ hfP hfQ hint_llr,
    ← toReal_klDiv_of_measure_eq hPQ (by simp)] at hnonneg
  have htoReal : (klDiv P Q).toReal ≤ C := by
    calc (klDiv P Q).toReal ≤ (ENNReal.ofReal C).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl
      _ = C := ENNReal.toReal_ofReal hC
  linarith

end CostAndEntropyBounds

section CylinderVariationalAC

private lemma mem_box_of_linfNorm_le {d : ℕ} {x : Site d} {L : ℕ} (h : linfNorm x ≤ L) :
    x ∈ box L := by
  rw [box, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  have hi : (x i).natAbs ≤ L :=
    (Finset.le_sup (f := fun j : Fin d => (x j).natAbs) (Finset.mem_univ i)).trans h
  omega

private lemma subset_box_of_sup_linfNorm_le {d : ℕ} {Δ : Finset (Site d)} {L : ℕ}
    (h : Δ.sup linfNorm ≤ L) : Δ ⊆ box L := by
  intro x hx
  exact mem_box_of_linfNorm_le ((Finset.le_sup (f := linfNorm) hx).trans h)

private lemma box_mono {d : ℕ} {R₁ R₂ : ℕ} (h : R₁ ≤ R₂) :
    box (d := d) R₁ ⊆ box R₂ := by
  intro x hx
  rw [box, Fintype.mem_piFinset] at hx ⊢
  intro i
  have hi := Finset.mem_Icc.mp (hx i)
  rw [Finset.mem_Icc]
  omega

private lemma continuous_glue_left {d n : ℕ} (Λ : Finset (Site d)) (ω₀ : Config d n) :
    Continuous (fun σ : Λ → Spin n => glue Λ σ ω₀) := by
  refine continuous_pi fun x => ?_
  unfold glue
  by_cases hx : x ∈ Λ
  · simp only [hx, ↓reduceDIte]; exact continuous_apply (⟨x, hx⟩ : ↥Λ)
  · simp only [hx, ↓reduceDIte]; exact continuous_const

private lemma exists_box_uniform_approx_of_continuous {d n : ℕ}
    (F : Config d n → ℝ) (hF : Continuous F) (ω₀ : Config d n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∀ ω : Config d n,
      |F ω - F (glue (box m) ((box m).restrict ω) ω₀)| < ε := by
  by_contra hnot
  simp only [not_exists, not_forall, not_lt] at hnot
  choose ωs hωs using hnot
  obtain ⟨ω_bar, ψ, hψ_mono, hψ_conv⟩ := CompactSpace.tendsto_subseq ωs
  have htrunc_conv :
      Tendsto (fun k : ℕ => glue (box (ψ k)) ((box (ψ k)).restrict (ωs (ψ k))) ω₀)
        atTop (𝓝 ω_bar) := by
    rw [tendsto_pi_nhds]
    intro x
    have hcoord : Tendsto (fun k : ℕ => ωs (ψ k) x) atTop (𝓝 (ω_bar x)) :=
      (tendsto_pi_nhds.mp hψ_conv) x
    refine hcoord.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (linfNorm x)] with k hk
    have hx : x ∈ box (ψ k) :=
      mem_box_of_linfNorm_le (hk.trans (hψ_mono.id_le k))
    simp [glue, hx]
  have hdiff_zero :
      Tendsto (fun k : ℕ =>
          |F (ωs (ψ k)) - F (glue (box (ψ k)) ((box (ψ k)).restrict (ωs (ψ k))) ω₀)|)
        atTop (𝓝 0) := by
    have h1 := (hF.tendsto ω_bar).comp hψ_conv
    have h2 := (hF.tendsto ω_bar).comp htrunc_conv
    simpa using (h1.sub h2).abs
  have hge : ε ≤ 0 :=
    ge_of_tendsto' hdiff_zero fun k => hωs (ψ k)
  linarith

private lemma variational_bound_of_cylinder {d n : ℕ} [NeZero n]
    (η μ : Measure (Config d n)) [IsProbabilityMeasure η] [IsProbabilityMeasure μ]
    (C : ℝ)
    (hcyl : ∀ (Δ : Finset (Site d)) (f : (Δ → Spin n) → ℝ), Continuous f →
      (∫ ω, f (Δ.restrict ω) ∂η) - Real.log (∫ ω, Real.exp (f (Δ.restrict ω)) ∂μ) ≤ C)
    (F : Config d n → ℝ) (hF : Continuous F) :
    (∫ ω, F ω ∂η) - Real.log (∫ ω, Real.exp (F ω) ∂μ) ≤ C := by
  have hs₀ : Nonempty (Spin n) := by
    refine ⟨⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ (1 : ℝ), ?_⟩⟩
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single, Real.norm_eq_abs, abs_one]
  obtain ⟨s₀⟩ := hs₀
  let ω₀ : Config d n := fun _ => s₀
  by_contra hgt
  rw [not_le] at hgt
  let ε : ℝ := ((∫ ω, F ω ∂η) - Real.log (∫ ω, Real.exp (F ω) ∂μ) - C) / 3
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨m, hm⟩ := exists_box_uniform_approx_of_continuous F hF ω₀ hε
  let fm : (box (d := d) m → Spin n) → ℝ := fun σ => F (glue (box m) σ ω₀)
  have hfm_cont : Continuous fm := hF.comp (continuous_glue_left (box m) ω₀)
  have hFm_cont : Continuous (fun ω : Config d n => fm ((box m).restrict ω)) :=
    hfm_cont.comp (continuous_pi fun x => continuous_apply x.1)
  have hbound_m := hcyl (box m) fm hfm_cont
  have hint_F_η : Integrable F η :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_Fm_η : Integrable (fun ω => fm ((box m).restrict ω)) η :=
    hFm_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_expF_μ : Integrable (fun ω => Real.exp (F ω)) μ :=
    (Real.continuous_exp.comp hF).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_expFm_μ : Integrable (fun ω => Real.exp (fm ((box m).restrict ω))) μ :=
    (Real.continuous_exp.comp hFm_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hη_le : ∫ ω, F ω ∂η ≤ (∫ ω, fm ((box m).restrict ω) ∂η) + ε := by
    have hpt : ∀ ω, F ω ≤ fm ((box m).restrict ω) + ε := fun ω => by
      have := (abs_lt.mp (hm ω)).2
      dsimp [fm]
      linarith
    calc ∫ ω, F ω ∂η ≤ ∫ ω, (fm ((box m).restrict ω) + ε) ∂η :=
          integral_mono hint_F_η (hint_Fm_η.add (integrable_const ε)) hpt
      _ = (∫ ω, fm ((box m).restrict ω) ∂η) + ε := by
          rw [integral_add hint_Fm_η (integrable_const ε), integral_const]
          simp
  have hμ_le : Real.log (∫ ω, Real.exp (fm ((box m).restrict ω)) ∂μ) ≤
      ε + Real.log (∫ ω, Real.exp (F ω) ∂μ) := by
    have hexp_le : ∫ ω, Real.exp (fm ((box m).restrict ω)) ∂μ ≤
        Real.exp ε * ∫ ω, Real.exp (F ω) ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono hint_expFm_μ (hint_expF_μ.const_mul (Real.exp ε)) fun ω => ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have := (abs_lt.mp (hm ω)).1
      dsimp [fm]
      linarith
    have hpos_Fm : 0 < ∫ ω, Real.exp (fm ((box m).restrict ω)) ∂μ :=
      integral_exp_pos hint_expFm_μ
    have hpos_F : 0 < ∫ ω, Real.exp (F ω) ∂μ :=
      integral_exp_pos hint_expF_μ
    calc Real.log (∫ ω, Real.exp (fm ((box m).restrict ω)) ∂μ)
        ≤ Real.log (Real.exp ε * ∫ ω, Real.exp (F ω) ∂μ) :=
          Real.log_le_log hpos_Fm hexp_le
      _ = ε + Real.log (∫ ω, Real.exp (F ω) ∂μ) := by
          rw [Real.log_mul (Real.exp_pos ε).ne' hpos_F.ne', Real.log_exp]
  have : (∫ ω, F ω ∂η) - Real.log (∫ ω, Real.exp (F ω) ∂μ) ≤ C + 2 * ε := by
    linarith
  dsimp [ε] at this
  linarith

/-- Cylinder entropy variational criterion for absolute continuity on `Config d n`:
if `η(f) - log μ(e^f) ≤ C` for every continuous finite-cylinder observable `f`, then `η ≪ μ`. -/
theorem ac_of_cylinder_variational_bound {d n : ℕ} [NeZero n]
    (η μ : Measure (Config d n)) [IsProbabilityMeasure η] [IsProbabilityMeasure μ]
    (C : ℝ) (hC : 0 ≤ C)
    (hcyl : ∀ (Δ : Finset (Site d)) (f : (Δ → Spin n) → ℝ), Continuous f →
      (∫ ω, f (Δ.restrict ω) ∂η) - Real.log (∫ ω, Real.exp (f (Δ.restrict ω)) ∂μ) ≤ C) :
    η ≪ μ := by
  have hcont_var : ∀ (F : Config d n → ℝ), Continuous F →
      (∫ ω, F ω ∂η) - Real.log (∫ ω, Real.exp (F ω) ∂μ) ≤ C :=
    variational_bound_of_cylinder η μ C hcyl
  have hclosed : ∀ K : Set (Config d n), IsClosed K → μ K = 0 → η K = 0 := by
    intro K hK hμK
    have ht_all : ∀ t : ℝ, 0 < t → t * η.real K ≤ C := by
      intro t ht
      let Fr : ℕ → Config d n → ℝ := fun r ω => t * (hK.apprSeq r ω : ℝ)
      have hFr_cont : ∀ r : ℕ, Continuous (Fr r) := fun r =>
        continuous_const.mul (NNReal.continuous_coe.comp (hK.apprSeq r).continuous)
      have hstep_r : ∀ r : ℕ,
          t * η.real K ≤ C + Real.log (∫ ω, Real.exp (Fr r ω) ∂μ) := by
        intro r
        have hvar_r := hcont_var (Fr r) (hFr_cont r)
        have hind_int : Integrable (fun ω => t * K.indicator (fun _ => (1 : ℝ)) ω) η :=
          ((integrable_indicator_iff hK.measurableSet).mpr
            (integrableOn_const (measure_ne_top η K))).const_mul t
        have hFr_int : Integrable (Fr r) η :=
          (hFr_cont r).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hle_int : t * η.real K ≤ ∫ ω, Fr r ω ∂η := by
          have heq_ind : ∫ ω, t * K.indicator (fun _ => (1 : ℝ)) ω ∂η = t * η.real K := by
            rw [integral_const_mul, integral_indicator_const _ hK.measurableSet,
              smul_eq_mul, mul_one]
          rw [← heq_ind]
          refine integral_mono hind_int hFr_int fun ω => ?_
          by_cases hω : ω ∈ K
          · simp [Fr, hω, HasOuterApproxClosed.apprSeq_apply_eq_one hK r hω]
          · simp only [Set.indicator_of_notMem hω, mul_zero, Fr]
            exact mul_nonneg ht.le (NNReal.coe_nonneg _)
        linarith
      have hae_notK : ∀ᵐ ω ∂μ, ω ∉ K := by
        rw [ae_iff]
        simpa using hμK
      have hexp_tendsto :
          Tendsto (fun r : ℕ => ∫ ω, Real.exp (Fr r ω) ∂μ) atTop (𝓝 (1 : ℝ)) := by
        suffices Tendsto (fun r : ℕ => ∫ ω, Real.exp (Fr r ω) ∂μ)
            atTop (𝓝 (∫ _ω, (1 : ℝ) ∂μ)) by
          simpa using this
        refine tendsto_integral_of_dominated_convergence (fun _ => Real.exp t) ?_ ?_ ?_ ?_
        · exact fun r => (Real.continuous_exp.comp (hFr_cont r)).aestronglyMeasurable
        · exact integrable_const (Real.exp t)
        · intro r
          refine Eventually.of_forall fun ω => ?_
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          refine Real.exp_le_exp.mpr ?_
          dsimp [Fr]
          calc t * (hK.apprSeq r ω : ℝ) ≤ t * 1 := by
                gcongr
                exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hK r ω
            _ = t := mul_one t
        · filter_upwards [hae_notK] with ω hω
          have happr := (tendsto_pi_nhds.mp (HasOuterApproxClosed.tendsto_apprSeq hK)) ω
          simp only [Set.indicator_of_notMem hω] at happr
          have hcont0 : Continuous (fun x : ℝ≥0 => Real.exp (t * (x : ℝ))) :=
            Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)
          simpa [Function.comp_def, Fr] using (hcont0.tendsto 0).comp happr
      have hlog_tendsto :
          Tendsto (fun r : ℕ => C + Real.log (∫ ω, Real.exp (Fr r ω) ∂μ))
            atTop (𝓝 C) := by
        have hlog0 : Tendsto (fun r : ℕ => Real.log (∫ ω, Real.exp (Fr r ω) ∂μ))
            atTop (𝓝 (Real.log 1)) :=
          (Real.continuousAt_log one_ne_zero).tendsto.comp hexp_tendsto
        simpa [Real.log_one] using tendsto_const_nhds.add hlog0
      exact ge_of_tendsto' hlog_tendsto hstep_r
    have hreal0 : η.real K = 0 := by
      by_contra hne
      have hpos : 0 < η.real K := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
      have ht_pos : 0 < (C + 1) / η.real K := div_pos (by linarith) hpos
      have hle := ht_all ((C + 1) / η.real K) ht_pos
      rw [div_mul_cancel₀ _ hpos.ne'] at hle
      linarith
    exact (measureReal_eq_zero_iff (h := measure_ne_top η K)).mp hreal0
  intro s hμs
  obtain ⟨A, hsA, hA_meas, hμA⟩ := exists_measurable_superset_of_null hμs
  have hηA : η A = 0 := by
    rw [hA_meas.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top η A)]
    refine ENNReal.iSup_eq_zero.mpr fun K =>
      ENNReal.iSup_eq_zero.mpr fun hKA =>
        ENNReal.iSup_eq_zero.mpr fun hKclosed => ?_
    exact hclosed K hKclosed (measure_mono_null hKA hμA)
  exact measure_mono_null hsA hηA

end CylinderVariationalAC

section FiniteVolumeGibbsConsistency

private lemma touchingEdges_subset_of_subset' {d : ℕ} {Λ Λ' : Finset (Site d)}
    (h : Λ ⊆ Λ') : touchingEdges Λ ⊆ touchingEdges Λ' := by
  intro e he
  simp only [touchingEdges, Finset.mem_biUnion, Finset.mem_image] at he ⊢
  rcases he with ⟨x, hx, y, hy, rfl⟩
  exact ⟨x, h hx, y, hy, rfl⟩

private lemma not_mem_of_mem_touchingEdges_sdiff {d : ℕ} {Λ Λ' : Finset (Site d)}
    {e : Sym2 (Site d)} (he : e ∈ touchingEdges Λ' \ touchingEdges Λ) :
    ∀ v ∈ e, v ∉ Λ := by
  rcases Finset.mem_sdiff.mp he with ⟨he', henot⟩
  simp only [touchingEdges, Finset.mem_biUnion, Finset.mem_image] at he'
  rcases he' with ⟨x, _, y, hyn, rfl⟩
  intro v hv hvΛ
  apply henot
  simp only [touchingEdges, Finset.mem_biUnion, Finset.mem_image]
  rcases Sym2.mem_iff.mp hv with rfl | rfl
  · exact ⟨v, hvΛ, y, hyn, rfl⟩
  · exact ⟨v, hvΛ, x, (nnNeighbors_symm x v).mp hyn, Sym2.eq_swap⟩

private lemma glue_glue_self {d n : ℕ} (Λ : Finset (Site d))
    (σ' σ : Λ → Spin n) (ω : Config d n) :
    glue Λ σ' (glue Λ σ ω) = glue Λ σ' ω := by
  funext x
  unfold glue
  by_cases hx : x ∈ Λ <;> simp [hx]

private lemma zeroFieldGibbsKernel_glue_self {d n : ℕ} (β : ℝ) (Λ : Finset (Site d))
    (σ : Λ → Spin n) (ω : Config d n) :
    zeroFieldGibbsKernel β Λ (glue Λ σ ω) = zeroFieldGibbsKernel β Λ ω := by
  unfold zeroFieldGibbsKernel zeroFieldGibbsInterior
  have hfun : (fun σ' : Λ → Spin n => glue Λ σ' (glue Λ σ ω)) =
      fun σ' : Λ → Spin n => glue Λ σ' ω := by
    funext σ'
    exact glue_glue_self Λ σ' σ ω
  have hE : (fun σ' : Λ → Spin n => edgeEnergy β Λ (glue Λ σ' (glue Λ σ ω))) =
      fun σ' : Λ → Spin n => edgeEnergy β Λ (glue Λ σ' ω) := by
    funext σ'
    rw [glue_glue_self]
  rw [hfun, hE]

/-- Finite-volume DLR consistency of `zeroFieldGibbsKernel` for nested volumes `Λ ⊆ Λ'`. -/
theorem zeroFieldGibbsKernel_gibbs_eq {d n : ℕ} [NeZero n]
    (β : ℝ) {Λ Λ' : Finset (Site d)} (hΛ : Λ ⊆ Λ') (b : Config d n)
    (Δ : Finset (Site d)) (f : (Δ → Spin n) → ℝ) (hf : Continuous f) :
    ∫ ω, f (Δ.restrict ω) ∂(zeroFieldGibbsKernel β Λ' b) =
      ∫ ω, (∫ ω', f (Δ.restrict ω') ∂(zeroFieldGibbsKernel β Λ ω))
        ∂(zeroFieldGibbsKernel β Λ' b) := by
  let p : ↥Λ' → Prop := fun x => (x : Site d) ∈ Λ
  let Out : Type := {x : ↥Λ' // ¬ p x}
  let μ_out : Measure (Out → Spin n) := Measure.pi (fun _ : Out => uniformSpin n)
  have : IsProbabilityMeasure μ_out := inferInstance
  let equivΛ : ↥Λ ≃ {x : ↥Λ' // p x} :=
    { toFun := fun x => ⟨⟨x.1, hΛ x.2⟩, x.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e₁ : (Λ' → Spin n) ≃ᵐ ({x : ↥Λ' // p x} → Spin n) × (Out → Spin n) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ↥Λ' => Spin n) p
  let e₂ : ({x : ↥Λ' // p x} → Spin n) ≃ᵐ (Λ → Spin n) :=
    MeasurableEquiv.piCongrLeft (fun _ : ↥Λ => Spin n) equivΛ.symm
  let em : (Λ' → Spin n) ≃ᵐ (Λ → Spin n) × (Out → Spin n) :=
    e₁.trans (e₂.prodCongr (MeasurableEquiv.refl (Out → Spin n)))
  have hmp₁ : MeasurePreserving e₁ (refMeasure Λ' n)
      ((Measure.pi fun _ : {x : ↥Λ' // p x} => uniformSpin n).prod μ_out) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : ↥Λ' => uniformSpin n) p
  have hmp₂ : MeasurePreserving e₂
      (Measure.pi fun _ : {x : ↥Λ' // p x} => uniformSpin n) (refMeasure Λ n) :=
    measurePreserving_piCongrLeft (fun _ : ↥Λ => uniformSpin n) equivΛ.symm
  have hmp : MeasurePreserving em (refMeasure Λ' n) ((refMeasure Λ n).prod μ_out) :=
    (hmp₂.prod (MeasurePreserving.id μ_out)).comp hmp₁
  let ωOf : (Out → Spin n) → Config d n := fun τ x =>
    if hx' : x ∈ Λ' then
      if hx : x ∈ Λ then b x else τ ⟨⟨x, hx'⟩, hx⟩
    else b x
  have hglue_eq : ∀ (σ : Λ → Spin n) (τ : Out → Spin n),
      glue Λ' (em.symm (σ, τ)) b = glue Λ σ (ωOf τ) := by
    intro σ τ
    have hpair : em (em.symm (σ, τ)) = (σ, τ) := em.apply_symm_apply (σ, τ)
    have hfst : e₂ ((e₁ (em.symm (σ, τ))).1) = σ := congrArg Prod.fst hpair
    have hsnd : (e₁ (em.symm (σ, τ))).2 = τ := congrArg Prod.snd hpair
    funext x
    unfold glue ωOf
    by_cases hx : x ∈ Λ
    · have hx' : x ∈ Λ' := hΛ hx
      simp only [hx', hx, ↓reduceDIte]
      have hval := congrFun hfst ⟨x, hx⟩
      have he₂_eval : e₂ ((e₁ (em.symm (σ, τ))).1) ⟨x, hx⟩ =
          em.symm (σ, τ) ⟨x, hx'⟩ := by
        change (Equiv.piCongrLeft (fun _ : ↥Λ => Spin n) equivΛ.symm
          ((e₁ (em.symm (σ, τ))).1)) (equivΛ.symm ⟨⟨x, hx'⟩, hx⟩) = _
        rw [Equiv.piCongrLeft_apply]
        rfl
      rw [← he₂_eval, hval]
    · by_cases hx' : x ∈ Λ'
      · simp only [hx', hx, ↓reduceDIte]
        have hval := congrFun hsnd ⟨⟨x, hx'⟩, hx⟩
        exact hval
      · simp [hx', hx]
  have hcont_em_symm : Continuous em.symm := by
    refine continuous_pi fun z => ?_
    by_cases hz : (z : Site d) ∈ Λ
    · have heval : (fun q : (Λ → Spin n) × (Out → Spin n) => em.symm q z) =
          fun q => q.1 ⟨z.1, hz⟩ := by
        funext ⟨σ, τ⟩
        have h := congrFun (hglue_eq σ τ) z.1
        simp only [glue, z.2, hz, ↓reduceDIte] at h
        exact h
      rw [heval]
      exact (continuous_apply (⟨z.1, hz⟩ : ↥Λ)).comp continuous_fst
    · have heval : (fun q : (Λ → Spin n) × (Out → Spin n) => em.symm q z) =
          fun q => q.2 ⟨z, hz⟩ := by
        funext ⟨σ, τ⟩
        have h := congrFun (hglue_eq σ τ) z.1
        simp only [glue, ωOf, z.2, hz, ↓reduceDIte] at h
        exact h
      rw [heval]
      exact (continuous_apply (⟨z, hz⟩ : Out)).comp continuous_snd
  let Eout : (Out → Spin n) → ℝ := fun τ =>
    β * ∑ e ∈ touchingEdges Λ' \ touchingEdges Λ,
      Sym2.lift ⟨fun x y => spinDot (ωOf τ x) (ωOf τ y), fun _ _ => spinDot_symm _ _⟩ e
  have henergy_split : ∀ (σ : Λ → Spin n) (τ : Out → Spin n),
      edgeEnergy β Λ' (glue Λ' (em.symm (σ, τ)) b) =
        edgeEnergy β Λ (glue Λ σ (ωOf τ)) + Eout τ := by
    intro σ τ
    rw [hglue_eq σ τ]
    unfold edgeEnergy Eout
    rw [← mul_add, ← Finset.sum_sdiff (touchingEdges_subset_of_subset' hΛ), add_comm]
    congr 2
    refine Finset.sum_congr rfl fun e he => ?_
    have hnot := not_mem_of_mem_touchingEdges_sdiff he
    induction e using Sym2.ind with
    | _ x y =>
      have hx : x ∉ Λ := hnot x (Sym2.mem_mk_left x y)
      have hy : y ∉ Λ := hnot y (Sym2.mem_mk_right x y)
      simp [glue, hx, hy]
  let H₁ : Config d n → ℝ := fun ω => f (Δ.restrict ω)
  let H₂ : Config d n → ℝ := fun ω =>
    ∫ ω', f (Δ.restrict ω') ∂(zeroFieldGibbsKernel β Λ ω)
  have hcont_H₁ : Continuous H₁ :=
    hf.comp (continuous_pi fun x => continuous_apply x.1)
  have hcont_H₂ : Continuous H₂ :=
    continuous_zeroFieldGibbsKernel_integral β Λ Δ f hf
  have htilted_int : ∀ (g : (Λ' → Spin n) → ℝ), Continuous g →
      ∫ σ', g σ' ∂(zeroFieldGibbsInterior β Λ' b) =
        (∫ σ', Real.exp (edgeEnergy β Λ' (glue Λ' σ' b)) * g σ' ∂(refMeasure Λ' n)) /
          (∫ σ', Real.exp (edgeEnergy β Λ' (glue Λ' σ' b)) ∂(refMeasure Λ' n)) := by
    intro g _
    unfold zeroFieldGibbsInterior
    rw [Measure.tilted, integral_withDensity_eq_integral_toReal_smul]
    · have hnn : ∀ σ' : Λ' → Spin n, 0 ≤ Real.exp (edgeEnergy β Λ' (glue Λ' σ' b)) /
          ∫ σ'' : Λ' → Spin n, Real.exp (edgeEnergy β Λ' (glue Λ' σ'' b)) ∂(refMeasure Λ' n) :=
        fun _ => div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (Real.exp_pos _).le)
      simp_rw [fun σ' => ENNReal.toReal_ofReal (hnn σ'), smul_eq_mul,
        div_mul_eq_mul_div, integral_div]
    · exact ((Real.continuous_exp.comp (continuous_edgeEnergy_glue β Λ' b)).measurable.div_const _).ennreal_ofReal
    · exact Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  unfold zeroFieldGibbsKernel
  change ∫ ω, H₁ ω ∂((zeroFieldGibbsInterior β Λ' b).map (fun σ' => glue Λ' σ' b)) =
    ∫ ω, H₂ ω ∂((zeroFieldGibbsInterior β Λ' b).map (fun σ' => glue Λ' σ' b))
  have hcont_glue' : Continuous (fun σ' : Λ' → Spin n => glue Λ' σ' b) :=
    continuous_glue_left Λ' b
  rw [integral_map hcont_glue'.measurable.aemeasurable hcont_H₁.aestronglyMeasurable,
    integral_map hcont_glue'.measurable.aemeasurable hcont_H₂.aestronglyMeasurable,
    htilted_int (fun σ' => H₁ (glue Λ' σ' b)) (hcont_H₁.comp hcont_glue'),
    htilted_int (fun σ' => H₂ (glue Λ' σ' b)) (hcont_H₂.comp hcont_glue')]
  congr 1
  have hpush : ∀ (g : (Λ' → Spin n) → ℝ), Continuous g →
      ∫ σ', Real.exp (edgeEnergy β Λ' (glue Λ' σ' b)) * g σ' ∂(refMeasure Λ' n) =
        ∫ q : (Λ → Spin n) × (Out → Spin n),
          Real.exp (edgeEnergy β Λ' (glue Λ' (em.symm q) b)) * g (em.symm q)
            ∂((refMeasure Λ n).prod μ_out) := by
    intro g hg
    rw [← hmp.map_eq, integral_map em.measurable.aemeasurable]
    · refine integral_congr_ae (Eventually.of_forall fun σ' => by simp)
    · exact ((Real.continuous_exp.comp ((continuous_edgeEnergy_glue β Λ' b).comp hcont_em_symm)).mul
        (hg.comp hcont_em_symm)).aestronglyMeasurable
  rw [hpush (fun σ' => H₁ (glue Λ' σ' b)) (hcont_H₁.comp hcont_glue'),
    hpush (fun σ' => H₂ (glue Λ' σ' b)) (hcont_H₂.comp hcont_glue')]
  have hint_L : Integrable (fun q : (Λ → Spin n) × (Out → Spin n) =>
      Real.exp (edgeEnergy β Λ' (glue Λ' (em.symm q) b)) * H₁ (glue Λ' (em.symm q) b))
      ((refMeasure Λ n).prod μ_out) :=
    ((Real.continuous_exp.comp ((continuous_edgeEnergy_glue β Λ' b).comp hcont_em_symm)).mul
      ((hcont_H₁.comp hcont_glue').comp hcont_em_symm)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_R : Integrable (fun q : (Λ → Spin n) × (Out → Spin n) =>
      Real.exp (edgeEnergy β Λ' (glue Λ' (em.symm q) b)) * H₂ (glue Λ' (em.symm q) b))
      ((refMeasure Λ n).prod μ_out) :=
    ((Real.continuous_exp.comp ((continuous_edgeEnergy_glue β Λ' b).comp hcont_em_symm)).mul
      ((hcont_H₂.comp hcont_glue').comp hcont_em_symm)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_prod_symm _ hint_L, integral_prod_symm _ hint_R]
  refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
  have h1 : ∀ σ : Λ → Spin n,
      Real.exp (edgeEnergy β Λ' (glue Λ' (em.symm (σ, τ)) b)) * H₁ (glue Λ' (em.symm (σ, τ)) b) =
      Real.exp (Eout τ) *
        (Real.exp (edgeEnergy β Λ (glue Λ σ (ωOf τ))) * H₁ (glue Λ σ (ωOf τ))) := by
    intro σ
    rw [henergy_split σ τ, hglue_eq σ τ, Real.exp_add]
    ring
  have h2 : ∀ σ : Λ → Spin n,
      Real.exp (edgeEnergy β Λ' (glue Λ' (em.symm (σ, τ)) b)) * H₂ (glue Λ' (em.symm (σ, τ)) b) =
      Real.exp (Eout τ) *
        (Real.exp (edgeEnergy β Λ (glue Λ σ (ωOf τ))) * H₂ (ωOf τ)) := by
    intro σ
    have hH₂_eq : H₂ (glue Λ' (em.symm (σ, τ)) b) = H₂ (ωOf τ) := by
      rw [hglue_eq σ τ]
      dsimp [H₂]
      rw [zeroFieldGibbsKernel_glue_self]
    rw [henergy_split σ τ, hH₂_eq, Real.exp_add]
    ring
  simp_rw [h1, h2, integral_const_mul, integral_mul_const]
  congr 1
  have hH₂_val : H₂ (ωOf τ) =
      (∫ σ : Λ → Spin n, Real.exp (edgeEnergy β Λ (glue Λ σ (ωOf τ))) *
        H₁ (glue Λ σ (ωOf τ)) ∂(refMeasure Λ n)) /
      (∫ σ : Λ → Spin n, Real.exp (edgeEnergy β Λ (glue Λ σ (ωOf τ))) ∂(refMeasure Λ n)) := by
    dsimp [H₂]
    unfold zeroFieldGibbsKernel zeroFieldGibbsInterior
    rw [integral_map (continuous_glue_left Λ (ωOf τ)).measurable.aemeasurable
      hcont_H₁.aestronglyMeasurable,
      Measure.tilted, integral_withDensity_eq_integral_toReal_smul]
    · have hnn : ∀ σ : Λ → Spin n, 0 ≤ Real.exp (edgeEnergy β Λ (glue Λ σ (ωOf τ))) /
          ∫ σ' : Λ → Spin n, Real.exp (edgeEnergy β Λ (glue Λ σ' (ωOf τ))) ∂(refMeasure Λ n) :=
        fun _ => div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (Real.exp_pos _).le)
      simp_rw [fun σ => ENNReal.toReal_ofReal (hnn σ), smul_eq_mul,
        div_mul_eq_mul_div, integral_div]
    · exact ((Real.continuous_exp.comp (continuous_edgeEnergy_glue β Λ (ωOf τ))).measurable.div_const _).ennreal_ofReal
    · exact Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [hH₂_val]
  have hZpos : 0 < ∫ σ : Λ → Spin n,
      Real.exp (edgeEnergy β Λ (glue Λ σ (ωOf τ))) ∂(refMeasure Λ n) :=
    integral_exp_pos ((Real.continuous_exp.comp (continuous_edgeEnergy_glue β Λ (ωOf τ))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  exact (mul_div_cancel₀ _ hZpos.ne').symm

lemma measurable_zeroFieldGibbsKernel' {d n : ℕ} [NeZero n]
    (β : ℝ) (Λ : Finset (Site d)) :
    Measurable (zeroFieldGibbsKernel (d := d) (n := n) β Λ) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have hrew : (fun ω : Config d n => zeroFieldGibbsKernel β Λ ω A) =
      fun ω => ∫⁻ σ : Λ → Spin n,
        ENNReal.ofReal (Real.exp (edgeEnergy β Λ (glue Λ σ ω)) /
          ∫ σ' : Λ → Spin n, Real.exp (edgeEnergy β Λ (glue Λ σ' ω)) ∂(refMeasure Λ n)) *
          A.indicator 1 (glue Λ σ ω) ∂(refMeasure Λ n) := by
    funext ω
    unfold zeroFieldGibbsKernel zeroFieldGibbsInterior
    have hmeas_g : Measurable (fun σ : Λ → Spin n => glue Λ σ ω) :=
      (continuous_glue_left Λ ω).measurable
    rw [Measure.map_apply hmeas_g hA, tilted_apply' _ _ (hmeas_g hA),
      ← lintegral_indicator (hmeas_g hA)]
    refine lintegral_congr fun σ => ?_
    by_cases hmem : glue Λ σ ω ∈ A
    · simp [Set.indicator_of_mem, hmem]
    · simp [Set.indicator_of_notMem, hmem]
  rw [hrew]
  have hcont_glue2 : Continuous (fun p : Config d n × (Λ → Spin n) => glue Λ p.2 p.1) := by
    refine continuous_pi fun x => ?_
    unfold glue
    by_cases hx : x ∈ Λ
    · simp only [hx, ↓reduceDIte]; exact (continuous_apply (⟨x, hx⟩ : Λ)).comp continuous_snd
    · simp only [hx, ↓reduceDIte]; exact (continuous_apply x).comp continuous_fst
  have hcont_E2 : Continuous (fun p : Config d n × (Λ → Spin n) =>
      Real.exp (edgeEnergy β Λ (glue Λ p.2 p.1))) := by
    refine Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun e _ => ?_))
    induction e using Sym2.ind with
    | _ x y =>
      exact Continuous.inner
        (continuous_subtype_val.comp ((continuous_apply x).comp hcont_glue2))
        (continuous_subtype_val.comp ((continuous_apply y).comp hcont_glue2))
  have hmeas_Z : Measurable (fun ω : Config d n =>
      ∫ σ' : Λ → Spin n, Real.exp (edgeEnergy β Λ (glue Λ σ' ω)) ∂(refMeasure Λ n)) :=
    hcont_E2.stronglyMeasurable.integral_prod_right'.measurable
  have hmeas_int : Measurable (fun p : Config d n × (Λ → Spin n) =>
      ENNReal.ofReal (Real.exp (edgeEnergy β Λ (glue Λ p.2 p.1)) /
        ∫ σ' : Λ → Spin n, Real.exp (edgeEnergy β Λ (glue Λ σ' p.1)) ∂(refMeasure Λ n)) *
        A.indicator 1 (glue Λ p.2 p.1)) :=
    ((hcont_E2.measurable.div (hmeas_Z.comp measurable_fst)).ennreal_ofReal).mul
      ((measurable_const.indicator hA).comp hcont_glue2.measurable)
  exact hmeas_int.lintegral_prod_right'

/-- Any weak limit of finite-volume zero-field Gibbs kernels along exhausting finite volumes is a
zero-field Gibbs state. -/
theorem isZeroFieldGibbsState_of_tendsto_kernels {d n : ℕ} [NeZero n]
    (β : ℝ) (Λs : ℕ → Finset (Site d)) (bs : ℕ → Config d n)
    (hexhaust : ∀ Λ₀ : Finset (Site d), ∀ᶠ j in atTop, Λ₀ ⊆ Λs j)
    (ps : ℕ → ProbabilityMeasure (Config d n))
    (hps : ∀ j, (ps j : Measure (Config d n)) = zeroFieldGibbsKernel β (Λs j) (bs j))
    (η_prob : ProbabilityMeasure (Config d n))
    (hconv : Tendsto ps atTop (𝓝 η_prob)) :
    IsZeroFieldGibbsState β (η_prob : Measure (Config d n)) := by
  let η : Measure (Config d n) := (η_prob : Measure (Config d n))
  refine ⟨η_prob.prop, fun Λ => ?_⟩
  have hmeas_ker : Measurable (zeroFieldGibbsKernel (d := d) (n := n) β Λ) :=
    measurable_zeroFieldGibbsKernel' β Λ
  let ν : Measure (Config d n) := η.bind (zeroFieldGibbsKernel β Λ)
  have : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [Measure.bind_apply MeasurableSet.univ hmeas_ker.aemeasurable]
    simp [measure_univ]
  have hην : η = ν := by
    refine measure_eq_of_forall_cylinder_integral_eq η ν fun Δ f hf => ?_
    have hcont_frest : Continuous (fun ω : Config d n => f (Δ.restrict ω)) :=
      hf.comp (continuous_pi fun x => continuous_apply x.1)
    have hcont_ker : Continuous (fun ω : Config d n =>
        ∫ ω', f (Δ.restrict ω') ∂(zeroFieldGibbsKernel β Λ ω)) :=
      continuous_zeroFieldGibbsKernel_integral β Λ Δ f hf
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont_frest.continuousOn
    have hCabs : ∀ ω : Config d n, |f (Δ.restrict ω)| ≤ C := fun ω => by
      simpa [Real.norm_eq_abs] using hC ω (Set.mem_univ _)
    have hCnn : 0 ≤ C := by
      have hs₀ : Nonempty (Config d n) := by
        refine ⟨fun _ => ⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ (1 : ℝ), ?_⟩⟩
        rw [mem_sphere_zero_iff_norm, PiLp.norm_single, Real.norm_eq_abs, abs_one]
      exact (abs_nonneg _).trans (hCabs (Classical.arbitrary _))
    have hrhs_bind : ∫ ω', f (Δ.restrict ω') ∂ν =
        ∫ ω, (∫ ω', f (Δ.restrict ω') ∂(zeroFieldGibbsKernel β Λ ω)) ∂η := by
      let Fpos : Config d n → ℝ := fun ω => f (Δ.restrict ω) + C
      have hFpos_nn : ∀ ω, 0 ≤ Fpos ω := fun ω => by
        have := (abs_le.mp (hCabs ω)).1
        dsimp [Fpos]
        linarith
      have hFpos_cont : Continuous Fpos := hcont_frest.add continuous_const
      have hinner_add : ∀ ω : Config d n,
          ∫ ω', Fpos ω' ∂(zeroFieldGibbsKernel β Λ ω) =
            (∫ ω', f (Δ.restrict ω') ∂(zeroFieldGibbsKernel β Λ ω)) + C := by
        intro ω
        dsimp [Fpos]
        rw [integral_add (hcont_frest.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (integrable_const C)]
        simp
      have hpos_eq : ∫ ω', Fpos ω' ∂ν =
          ∫ ω, (∫ ω', Fpos ω' ∂(zeroFieldGibbsKernel β Λ ω)) ∂η := by
        rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hFpos_nn) hFpos_cont.aestronglyMeasurable,
          Measure.lintegral_bind hmeas_ker.aemeasurable hFpos_cont.measurable.ennreal_ofReal.aemeasurable]
        have hinner : ∀ ω : Config d n,
            ∫⁻ ω', ENNReal.ofReal (Fpos ω') ∂(zeroFieldGibbsKernel β Λ ω) =
              ENNReal.ofReal (∫ ω', Fpos ω' ∂(zeroFieldGibbsKernel β Λ ω)) := fun ω =>
          (ofReal_integral_eq_lintegral_ofReal
            (hFpos_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (Eventually.of_forall hFpos_nn)).symm
        simp_rw [hinner]
        have hint_out : Integrable (fun ω => ∫ ω', Fpos ω' ∂(zeroFieldGibbsKernel β Λ ω)) η := by
          simp_rw [hinner_add]
          exact (hcont_ker.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).add
            (integrable_const C)
        rw [← ofReal_integral_eq_lintegral_ofReal hint_out
          (Eventually.of_forall fun ω => integral_nonneg hFpos_nn),
          ENNReal.toReal_ofReal (integral_nonneg fun ω => integral_nonneg hFpos_nn)]
      simp_rw [hinner_add] at hpos_eq
      dsimp [Fpos] at hpos_eq
      rw [integral_add (hcont_frest.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (integrable_const C),
        integral_add (hcont_ker.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (integrable_const C)] at hpos_eq
      simp only [integral_const, probReal_univ, one_smul] at hpos_eq
      linarith
    rw [hrhs_bind]
    let F₁_bdd : Config d n →ᵇ ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨fun ω => f (Δ.restrict ω), hcont_frest⟩
    let F₂_bdd : Config d n →ᵇ ℝ :=
      BoundedContinuousFunction.mkOfCompact
        ⟨fun ω => ∫ ω', f (Δ.restrict ω') ∂(zeroFieldGibbsKernel β Λ ω), hcont_ker⟩
    have ht₁ := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv F₁_bdd
    have ht₂ := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv F₂_bdd
    have hev_eq : (fun j : ℕ => ∫ ω, F₁_bdd ω ∂(ps j : Measure (Config d n))) =ᶠ[atTop]
        fun j : ℕ => ∫ ω, F₂_bdd ω ∂(ps j : Measure (Config d n)) := by
      filter_upwards [hexhaust Λ] with j hj
      rw [hps j]
      exact zeroFieldGibbsKernel_gibbs_eq β hj (bs j) Δ f hf
    exact tendsto_nhds_unique ht₁ (ht₂.congr' hev_eq.symm)
  intro A hA
  change η A = _
  rw [hην]
  exact Measure.bind_apply hA hmeas_ker.aemeasurable

end FiniteVolumeGibbsConsistency

section MainCorollary

private lemma uniformLocalLimit_of_boundaryEntropy_le {d n : ℕ} [NeZero n]
    {β : ℝ} {μ : Measure (Config d n)} (hg : IsZeroFieldGibbsState β μ)
    {δ : ℝ} (hcaps : UniformLocalLimit β μ (CapBoundary δ))
    (hac : ∀ η : Measure (Config d n), IsZeroFieldGibbsState β η → η ≪ μ → η = μ)
    (C : ℝ) (hC : 0 ≤ C) :
    UniformLocalLimit β μ fun Λ b =>
      ∃ c, CapBoundary δ Λ c ∧ boundaryEntropy β Λ b c ≤ ENNReal.ofReal C := by
  have : IsProbabilityMeasure μ := hg.1
  intro D₀ f₀ hf₀ ε hε
  by_contra hnot
  have hseq : ∀ k : ℕ, ∃ (Λ : Finset (Site d)) (b c : Config d n),
      IsLatticeCube Λ ∧ box k ⊆ Λ ∧ CapBoundary δ Λ c ∧
      boundaryEntropy β Λ b c ≤ ENNReal.ofReal C ∧
      ε ≤ |(∫ ω, f₀ (D₀.restrict ω) ∂zeroFieldGibbsKernel β Λ b) -
        ∫ ω, f₀ (D₀.restrict ω) ∂μ| := by
    intro k
    by_contra hk
    apply hnot
    refine ⟨k, fun Λ hcube hbox b ⟨c, hcap, hent⟩ => ?_⟩
    by_contra hge
    exact hk ⟨Λ, b, c, hcube, hbox, hcap, hent, not_lt.mp hge⟩
  choose Λs bs cs hcube hbox hcap hent hge using hseq
  let ps : ℕ → ProbabilityMeasure (Config d n) := fun k =>
    ⟨zeroFieldGibbsKernel β (Λs k) (bs k), inferInstance⟩
  obtain ⟨η_prob, φ, hφ_mono, hconv⟩ := CompactSpace.tendsto_subseq ps
  let η : Measure (Config d n) := (η_prob : Measure (Config d n))
  have : IsProbabilityMeasure η := η_prob.prop
  have hexhaust : ∀ Λ₀ : Finset (Site d), ∀ᶠ j in atTop, Λ₀ ⊆ Λs (φ j) := by
    intro Λ₀
    filter_upwards [Filter.eventually_ge_atTop (Λ₀.sup linfNorm)] with j hj
    exact (subset_box_of_sup_linfNorm_le (hj.trans (hφ_mono.id_le j))).trans (hbox (φ j))
  have hη_gibbs : IsZeroFieldGibbsState β η :=
    isZeroFieldGibbsState_of_tendsto_kernels β (fun j => Λs (φ j)) (fun j => bs (φ j))
      hexhaust (ps ∘ φ) (fun _ => rfl) η_prob hconv
  have hcyl : ∀ (Δ : Finset (Site d)) (f : (Δ → Spin n) → ℝ), Continuous f →
      (∫ ω, f (Δ.restrict ω) ∂η) - Real.log (∫ ω, Real.exp (f (Δ.restrict ω)) ∂μ) ≤ C := by
    intro Δ f hf
    have hcont_f : Continuous (fun ω : Config d n => f (Δ.restrict ω)) :=
      hf.comp (continuous_pi fun x => continuous_apply x.1)
    let F_bdd : Config d n →ᵇ ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨fun ω => f (Δ.restrict ω), hcont_f⟩
    have ht_P : Tendsto (fun j : ℕ =>
        ∫ ω, f (Δ.restrict ω) ∂zeroFieldGibbsKernel β (Λs (φ j)) (bs (φ j)))
        atTop (𝓝 (∫ ω, f (Δ.restrict ω) ∂η)) :=
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv F_bdd
    let g : (Δ → Spin n) → ℝ := fun σ => Real.exp (f σ)
    have hg_cont : Continuous g := Real.continuous_exp.comp hf
    have ht_Q : Tendsto (fun j : ℕ =>
        ∫ ω, Real.exp (f (Δ.restrict ω)) ∂zeroFieldGibbsKernel β (Λs (φ j)) (cs (φ j)))
        atTop (𝓝 (∫ ω, Real.exp (f (Δ.restrict ω)) ∂μ)) := by
      rw [Metric.tendsto_atTop]
      intro ε' hε'
      obtain ⟨R, hR⟩ := hcaps Δ g hg_cont ε' hε'
      refine ⟨R, fun j hj => ?_⟩
      rw [Real.dist_eq]
      exact hR (Λs (φ j)) (hcube (φ j))
        ((box_mono (hj.trans (hφ_mono.id_le j))).trans (hbox (φ j)))
        (cs (φ j)) (hcap (φ j))
    have hpos_exp : 0 < ∫ ω, Real.exp (f (Δ.restrict ω)) ∂μ :=
      integral_exp_pos ((Real.continuous_exp.comp hcont_f).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    have ht_logQ : Tendsto (fun j : ℕ =>
        Real.log (∫ ω, Real.exp (f (Δ.restrict ω)) ∂zeroFieldGibbsKernel β (Λs (φ j)) (cs (φ j))))
        atTop (𝓝 (Real.log (∫ ω, Real.exp (f (Δ.restrict ω)) ∂μ))) :=
      (Real.continuousAt_log hpos_exp.ne').tendsto.comp ht_Q
    have hev_le : ∀ᶠ j : ℕ in atTop,
        (∫ ω, f (Δ.restrict ω) ∂zeroFieldGibbsKernel β (Λs (φ j)) (bs (φ j))) -
          Real.log (∫ ω, Real.exp (f (Δ.restrict ω))
            ∂zeroFieldGibbsKernel β (Λs (φ j)) (cs (φ j))) ≤ C := by
      filter_upwards [hexhaust Δ] with j hjΔ
      let Λ' : Finset (Site d) := Λs (φ j)
      let b' : Config d n := bs (φ j)
      let c' : Config d n := cs (φ j)
      let Fint : (Λ' → Spin n) → ℝ := fun σ => f (fun x : ↥Δ => σ ⟨x.1, hjΔ x.2⟩)
      have hFint_cont : Continuous Fint :=
        hf.comp (continuous_pi fun x => continuous_apply (⟨x.1, hjΔ x.2⟩ : ↥Λ'))
      have hrest_glue : ∀ (ω : Config d n) (σ : Λ' → Spin n),
          Δ.restrict (glue Λ' σ ω) = fun x : ↥Δ => σ ⟨x.1, hjΔ x.2⟩ := by
        intro ω σ
        funext ⟨x, hx⟩
        have hxΛ' : x ∈ Λ' := hjΔ hx
        simp [Finset.restrict, glue, hxΛ']
      have hint_P_eq : ∫ ω, f (Δ.restrict ω) ∂zeroFieldGibbsKernel β Λ' b' =
          ∫ σ, Fint σ ∂zeroFieldGibbsInterior β Λ' b' := by
        unfold zeroFieldGibbsKernel
        rw [integral_map (continuous_glue_left Λ' b').measurable.aemeasurable
          hcont_f.aestronglyMeasurable]
        refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
        simp [Fint, hrest_glue]
      have hint_Q_eq : ∫ ω, Real.exp (f (Δ.restrict ω)) ∂zeroFieldGibbsKernel β Λ' c' =
          ∫ σ, Real.exp (Fint σ) ∂zeroFieldGibbsInterior β Λ' c' := by
        unfold zeroFieldGibbsKernel
        have hcont_expf : Continuous (fun ω : Config d n => Real.exp (f (Δ.restrict ω))) :=
          Real.continuous_exp.comp hcont_f
        rw [integral_map (continuous_glue_left Λ' c').measurable.aemeasurable
          hcont_expf.aestronglyMeasurable]
        refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
        simp [Fint, hrest_glue]
      rw [hint_P_eq, hint_Q_eq]
      exact integral_sub_log_integral_exp_le_klDiv
        (zeroFieldGibbsInterior β Λ' b') (zeroFieldGibbsInterior β Λ' c') Fint
        (hFint_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((Real.continuous_exp.comp hFint_cont).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        C hC (hent (φ j))
    exact le_of_tendsto (ht_P.sub ht_logQ) hev_le
  have hη_ac : η ≪ μ := ac_of_cylinder_variational_bound η μ C hC hcyl
  have hη_eq : η = μ := hac η hη_gibbs hη_ac
  have hcont_f₀ : Continuous (fun ω : Config d n => f₀ (D₀.restrict ω)) :=
    hf₀.comp (continuous_pi fun x => continuous_apply x.1)
  let F₀_bdd : Config d n →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun ω => f₀ (D₀.restrict ω), hcont_f₀⟩
  have ht₀ : Tendsto (fun j : ℕ =>
      ∫ ω, f₀ (D₀.restrict ω) ∂zeroFieldGibbsKernel β (Λs (φ j)) (bs (φ j)))
      atTop (𝓝 (∫ ω, f₀ (D₀.restrict ω) ∂η)) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv F₀_bdd
  have ht_diff : Tendsto (fun j : ℕ =>
      |(∫ ω, f₀ (D₀.restrict ω) ∂zeroFieldGibbsKernel β (Λs (φ j)) (bs (φ j))) -
        ∫ ω, f₀ (D₀.restrict ω) ∂μ|)
      atTop (𝓝 0) := by
    have hsub := (ht₀.sub (tendsto_const_nhds (x := ∫ ω, f₀ (D₀.restrict ω) ∂μ))).abs
    simpa [hη_eq] using hsub
  have hε_le : ε ≤ 0 := ge_of_tendsto' ht_diff fun j => hge (φ j)
  linarith

/-- **Corollary 8.2 (`cor:cost`)**:
Uniform local convergence to `μ` continues to hold when exterior boundary spins `b` have
`CapBoundary δ` comparison spins `c` with uniformly bounded relative entropy
`boundaryEntropy β Λ b c ≤ ENNReal.ofReal C`, uniformly bounded `boundaryCost Λ b c ≤ C`,
or at most `M` altered exterior spins. -/
theorem cost_of_caps
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (u : Spin n)
    (β : ℝ) (hβ : 0 < β) (hc : β ≤ betaC d n u)
    (μ : Measure (Config d n)) (hg : IsZeroFieldGibbsState β μ) (hs : IsStationary μ) (δ : ℝ) (hδ : 0 < δ)
    (hcaps : UniformLocalLimit β μ (CapBoundary δ))
    (hac : ∀ η : Measure (Config d n), IsZeroFieldGibbsState β η → η ≪ μ → η = μ) :
    (∀ C : ℝ, UniformLocalLimit β μ fun Λ b =>
      ∃ c, CapBoundary δ Λ c ∧ boundaryEntropy β Λ b c ≤ ENNReal.ofReal C) ∧
    (∀ C : ℝ, UniformLocalLimit β μ fun Λ b =>
      ∃ c, CapBoundary δ Λ c ∧ boundaryCost Λ b c ≤ C) ∧
    (∀ M : ℕ, UniformLocalLimit β μ fun Λ b =>
      ∃ c, CapBoundary δ Λ c ∧ ((exteriorSites Λ).filter fun j => b j ≠ c j).card ≤ M) := by
  let _ : 3 ≤ d ∧ β ≤ betaC d n u ∧ IsStationary μ ∧ 0 < δ := ⟨hd, hc, hs, hδ⟩
  have : NeZero n := ⟨by rcases hn with rfl | rfl <;> omega⟩
  have hpart1 : ∀ C : ℝ, UniformLocalLimit β μ fun Λ b =>
      ∃ c, CapBoundary δ Λ c ∧ boundaryEntropy β Λ b c ≤ ENNReal.ofReal C := by
    intro C
    refine (uniformLocalLimit_of_boundaryEntropy_le hg hcaps hac (max C 0) (le_max_right C 0)).mono
      fun Λ b ⟨c, hcap, hent⟩ => ⟨c, hcap, hent.trans (ENNReal.ofReal_le_ofReal (le_max_left C 0))⟩
  have hpart2 : ∀ C : ℝ, UniformLocalLimit β μ fun Λ b =>
      ∃ c, CapBoundary δ Λ c ∧ boundaryCost Λ b c ≤ C := by
    intro C
    refine (hpart1 (2 * β * C)).mono fun Λ b ⟨c, hcap, hcost⟩ =>
      ⟨c, hcap, boundaryEntropy_le_of_boundaryCost_le hβ Λ b c C hcost⟩
  have hpart3 : ∀ M : ℕ, UniformLocalLimit β μ fun Λ b =>
      ∃ c, CapBoundary δ Λ c ∧ ((exteriorSites Λ).filter fun j => b j ≠ c j).card ≤ M := by
    intro M
    refine (hpart2 (4 * d * M : ℝ)).mono fun Λ b ⟨c, hcap, hcard⟩ =>
      ⟨c, hcap, boundaryCost_le_of_card_filter_le Λ b c M hcard⟩
  exact ⟨hpart1, hpart2, hpart3⟩

end MainCorollary

end XYHeisenberg
