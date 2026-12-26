-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.CircleLimit
import all XYHeisenberg.Proofs.WindowModels
import all XYHeisenberg.Proofs.IdentifySpinFactor

/-! Translating the lattice and the input fields together preserves the
finite-volume sampler, with its deterministic ordering of sites. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Classical
open scoped ENNReal
namespace XYHeisenberg.Sampling
variable {d n : ℕ}

open CodingFKG
variable {z x y : Site d} {k : ℕ}

lemma box_add (z y : Site d) (k : ℕ) : y + z ∈ shiftedBox z k ↔ y ∈ box k := by
  rw [CodingSweep.mem_shiftedBox_iff_linfNorm, add_sub_cancel_right, CodingSweep.mem_box_iff_linfNorm]

def translate (z : Site d) (k : ℕ) : box (d := d) k ≃ shiftedBox z k where
  toFun i := ⟨i.1 + z, (box_add z _ _).mpr i.2⟩
  invFun i := ⟨i.1 - z, CodingSweep.mem_box_iff_linfNorm.mpr
    (CodingSweep.mem_shiftedBox_iff_linfNorm.mp i.2)⟩
  left_inv i := Subtype.ext (add_sub_cancel_right i.1 z)
  right_inv i := Subtype.ext (sub_add_cancel i.1 z)

lemma edges_add (z : Site d) (k : ℕ) :
    (internalEdgesSub (box k)).image (Sym2.map (translate z k)) =
      internalEdgesSub (shiftedBox z k) := by
  have he (e : Sym2 (box (d := d) k)) : Sym2.map (translate z k) e ∈
      internalEdgesSub (shiftedBox z k) ↔ e ∈ internalEdgesSub (box k) := by
    induction e using Sym2.inductionOn with
    | _ i j =>
      rw [Sym2.map_mk, FKProof.mem_internalEdgesSub_iff_nnNeighbors,
        FKProof.mem_internalEdgesSub_iff_nnNeighbors]
      change j.1 + z ∈ nnNeighbors (i.1 + z) ↔ _
      rw [CodingSweep.nnNeighbors_add_right, Finset.mem_image]
      exact ⟨fun ⟨_,hy,h⟩ => add_right_cancel h ▸ hy, fun hj => ⟨_,hj,rfl⟩⟩
  ext e
  rw [Finset.mem_image]
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact (he f).mpr hf
  · intro he'
    induction e using Sym2.inductionOn with
    | _ i j =>
      let f := s((translate z k).symm i, (translate z k).symm j)
      have hf : Sym2.map (translate z k) f = s(i,j) := by simp [f]
      exact ⟨f,(he f).mp (hf.symm ▸ he'),hf⟩

lemma pins_add (β : ℝ) (z : Site d) (k : ℕ) (c : Field d) (i : box (d := d) k) :
    pins β (shiftedBox z k) c (translate z k i) = pins β (box k) (shiftField z c) i := by
  have he : nnNeighbors (i.1 + z) \ shiftedBox z k =
      (nnNeighbors i.1 \ box k).image (· + z) := by
    ext y
    rw [CodingSweep.nnNeighbors_add_right,Finset.mem_sdiff,Finset.mem_image,Finset.mem_image]
    constructor
    · rintro ⟨⟨a,ha,rfl⟩,hy⟩
      exact ⟨a,Finset.mem_sdiff.mpr ⟨ha,mt (box_add z _ _).mpr hy⟩,rfl⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨⟨a,(Finset.mem_sdiff.mp ha).1,rfl⟩,mt (box_add z _ _).mp (Finset.mem_sdiff.mp ha).2⟩
  unfold pins
  change β * (∑ y ∈ nnNeighbors (i.1 + z) \ shiftedBox z k, c y) = _
  rw [he,Finset.sum_image (fun _ _ _ _ h => add_right_cancel h)]
  rfl

lemma levelZ_add (β : ℝ) (z : Site d) (k : ℕ) (c r : Field d) :
    levelZ β (shiftedBox z k) c r = levelZ β (box k) (shiftField z c) (shiftField z r) := by
  let e := translate z k
  let re : (shiftedBox z k → Bool) ≃ (box (d := d) k → Bool) :=
    Equiv.arrowCongr e.symm (Equiv.refl Bool)
  unfold levelZ componentZ isingZ
  refine Fintype.sum_equiv re _ _ fun σ => ?_
  unfold isingWeight isingEnergy
  rw [← edges_add, Finset.sum_image (fun _ _ _ _ h => Sym2.map.injective e.injective h)]
  congr 2
  · refine Finset.sum_congr rfl fun f _ => ?_
    induction f using Sym2.inductionOn with
    | _ i j => rfl
  · rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [e]
    rw [pins_add]
    rfl

def planarLevel (β : ℝ) (D : Finset (Site d)) (c r : Field d) :=
  planarZ (internalEdgesSub D) (fun e => β * edgeValProd (D.restrict r) e)
    (fun i => pins β D c i * r i.1) 0

lemma planarLevel_add (β : ℝ) (z : Site d) (k : ℕ) (c r : Field d) :
    planarLevel β (shiftedBox z k) c r = planarLevel β (box k) (shiftField z c) (shiftField z r) := by
  let e := translate z k
  let f := fun θ : shiftedBox z k → ℝ => fun i => θ (e i)
  have hm : Measurable f := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have he : angleProdMeasure (box (d := d) k) =
      (angleProdMeasure (shiftedBox z k)).map f := (idMap_pi_comp_equiv circleAngleLaw e).symm
  unfold planarLevel planarZ
  rw [he, integral_map hm.aemeasurable]
  all_goals try exact (Real.continuous_exp.comp
    (CapsProof.continuous_planarEnergy_full _ _ _ _)).aestronglyMeasurable
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  dsimp only
  unfold planarEnergy
  rw [← edges_add, Finset.sum_image (fun _ _ _ _ h => Sym2.map.injective e.injective h)]
  congr 2
  · refine Finset.sum_congr rfl fun g _ => ?_
    induction g using Sym2.inductionOn with
    | _ i j => rfl
  · rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [e]
    rw [pins_add]
    rfl

lemma angular_add (β : ℝ) (z : Site d) (k : ℕ) (up : Bool) (q t : Field d) :
    angularWeight β (shiftedBox z k) up q t =
    angularWeight β (box k) up (shiftField z q) (shiftField z t) := by
  rw [angular_factors, angular_factors, levelZ_add, levelZ_add]
  cases up <;> rfl

lemma angularDraw_add (β : ℝ) (z : Site d) (k : ℕ) (up : Bool) (q u : Field d) :
    shiftField z (angularDraw β (shiftedBox z k) up q u) =
    angularDraw β (box k) up (shiftField z q) (shiftField z u) :=
  cubeSeqSample_shiftedBox z k _ _ (angular_add β z k up q) u

end XYHeisenberg.Sampling
