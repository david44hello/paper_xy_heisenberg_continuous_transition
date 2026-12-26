-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.SamplingShift

/-! Iterated integrals for sampling a sequence of conditional densities.
The normalizing constants remain explicit. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Classical
open scoped ENNReal
namespace XYHeisenberg.Sampling
variable {d n : ℕ}

abbrev Average (X : Type) := (X → ℝ) → ℝ

namespace Average
variable {X Y T : Type}

def ofMeasure [MeasurableSpace X] (ν : Measure X) : Average X := fun f => ∫ x, f x ∂ν
def next (P : Average X) (Q : X → Average Y) : Average (X × Y) :=
  fun f => P fun x => Q x fun y => f (x,y)
def push (P : Average X) (g : X → Y) : Average Y := fun f => P fun x => f (g x)

structure Regular [TopologicalSpace X] (P : Average X) : Prop where
  scale : ∀ (c : ℝ) (f : X → ℝ), P (fun x => c * f x) = c * P f
  cont : ∀ {T : Type} [TopologicalSpace T] {f : T → X → ℝ},
    Continuous (Function.uncurry f) → Continuous (fun t => P (f t))

lemma scale_measure [MeasurableSpace X] (ν : Measure X) (c : ℝ) (f : X → ℝ) :
    ofMeasure ν (fun x => c * f x) = c * ofMeasure ν f := integral_const_mul _ _

variable [TopologicalSpace X] [TopologicalSpace Y]

lemma Regular.next {P : Average X} {Q : Average Y} (hp : Regular P) (hq : Regular Q) :
    Regular (P.next (fun _ => Q)) := by
  constructor
  · intro c f
    unfold Average.next
    simp_rw [hq.scale]
    exact hp.scale _ _
  · intro T _ f hf
    have hg : Continuous (fun p : (T × X) × Y => f p.1.1 (p.1.2,p.2)) :=
      hf.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    exact hp.cont (f := fun t x => Q fun y => f t (x,y))
      (hq.cont (f := fun p : T × X => fun y => f p.1 (p.2,y)) hg)

structure Law (P R : Average X) (w : X → ℝ) (z : ℝ) : Prop where
  pos : 0 < z
  test : ∀ f : X → ℝ, Continuous f → P (fun x => w x * f x) = z * R f

variable {P R : Average X} {Q : Average Y} {S : X → Average Y}
  {v : X → ℝ} {z : ℝ} {w : X → Y → ℝ} {c : ℝ}

theorem Law.chain (h : Law P R v z) (hp : Regular P) (hq : Regular Q)
    (hv : Continuous v) (hvpos : ∀ x, 0 < v x) (hw : Continuous (Function.uncurry w))
    (hc : 0 < c) (hs : ∀ x, Law Q (S x) (w x) (c * v x)) :
    Law (P.next (fun _ => Q)) (R.next S) (Function.uncurry w) (c * z) := by
  refine ⟨mul_pos hc h.pos,?_⟩
  intro f hf
  let g := fun x y => w x y * f (x,y)
  let b := fun x => S x (fun y => f (x,y))
  have he (x) : Q (g x) = c * (v x * b x) := by
    rw [← mul_assoc]
    exact (hs x).test _ (hf.comp ((continuous_const (y := x)).prodMk continuous_id))
  have hb : Continuous b := by
    have hg : Continuous (Function.uncurry g) := hw.mul hf
    have he' : b = fun x => Q (g x) / (c * v x) := by
      ext x
      rw [he, ← mul_assoc,mul_div_cancel_left₀ _ (mul_pos hc (hvpos x)).ne']
    rw [he']
    exact (hq.cont hg).div (continuous_const.mul hv) (fun x => (mul_pos hc (hvpos x)).ne')
  change P (fun x => Q (g x)) = c * z * R b
  simp_rw [he]
  rw [hp.scale,h.test b hb,mul_assoc]

theorem Law.independent {U : Average Y} {u : Y → ℝ} {a : ℝ}
    (h : Law P R v z) (k : Law Q U u a) (hp : Regular P) (hq : Regular Q)
    (hv : Continuous v) (hvpos : ∀ x, 0 < v x) (hu : Continuous u) :
    Law (P.next (fun _ => Q)) (R.next (fun _ => U)) (fun p => v p.1 * u p.2) (a * z) := by
  refine h.chain (w := fun x y => v x * u y) hp hq hv hvpos
    ((hv.comp continuous_fst).mul (hu.comp continuous_snd)) k.pos ?_
  intro x
  refine ⟨mul_pos k.pos (hvpos x),?_⟩
  intro f hf
  simp_rw [mul_assoc]
  rw [hq.scale,k.test f hf]
  ring

end Average

def base (D : Finset (Site d)) := Average.ofMeasure (flat D)
def coins (D : Finset (Site d)) := Average.ofMeasure (idUniformBoolPi D)
def randoms (d : ℕ) := Average.ofMeasure (CodingFKG.iidQuantiles d)

lemma regular_base (D : Finset (Site d)) : Average.Regular (base D) := by
  refine ⟨Average.scale_measure _,?_⟩
  intro T _ f hf
  let r := fun u : Site d → ℝ => D.restrict u
  have hr : Continuous r := continuous_pi fun i => continuous_apply i.1
  have he (t : T) : base D (f t) = CodingFKG.intList (CodingFKG.sortedSites D)
      (fun u => f t (r u)) (fun _ => 0) :=
    (flat_integral D (f := f t) (hf.comp ((continuous_const (y := t)).prodMk continuous_id))).symm
  simp_rw [he]
  exact (CodingFKG.continuous_intList_param (CodingFKG.sortedSites D)
    (F := fun t u => f t (r u)) (hf.comp (continuous_fst.prodMk (hr.comp continuous_snd)))).comp
      (continuous_id.prodMk (continuous_const (y := fun _ => (0:ℝ))))

lemma regular_coins (D : Finset (Site d)) : Average.Regular (coins D) := by
  refine ⟨Average.scale_measure _,?_⟩
  intro T _ f hf
  unfold coins Average.ofMeasure
  simp_rw [integral_idUniformBoolPi]
  exact continuous_const.mul (continuous_finsetSum _ fun σ _ =>
    hf.comp (continuous_id.prodMk (continuous_const (y := σ))))

def weightedDraw (D : Finset (Site d)) (w : (D → ℝ) → ℝ) :=
  (randoms d).push (draw D w)

lemma weighted_law {D : Finset (Site d)} {w : (D → ℝ) → ℝ} (hw : Continuous w) (hp : ∀ r, 0 < w r) :
    Average.Law (base D) (weightedDraw D w) w (base D w) := by
  have hz : 0 < base D w := by
    unfold base Average.ofMeasure
    rw [← flat_integral D hw]
    have hr : Continuous (D.restrict : Field d → (D → ℝ)) :=
      continuous_pi fun i => continuous_apply i.1
    exact CodingFKG.intList_pos _ (hw.comp hr) (fun u => hp _) _
  refine ⟨hz,fun f hf => ?_⟩
  rw [mul_comm]
  exact (div_eq_iff hz.ne').mp (draw_law hw hp hf).symm

def boolDraw (D : Finset (Site d)) (w : (D → Bool) → ℝ) (q : Field d) : D → Bool :=
  D.restrict (CodingFKG.cubeSignSample D (fun σ => w (D.restrict σ)) q)

lemma bool_sum {V : Type} [Fintype V] [DecidableEq V] (f : (V → Bool) → ℝ) :
    (∫ b, f b ∂idUniformBoolPi V) = ((2 : ℝ) ^ Fintype.card V)⁻¹ * ∑ b, f b := by
  rw [integral_idUniformBoolPi]
  congr 1
  exact Finset.sum_congr (by congr 1; exact Subsingleton.elim _ _) fun _ _ => rfl

lemma bool_law (D : Finset (Site d)) (w : (D → Bool) → ℝ) (hp : ∀ b, 0 < w b) :
    Average.Law (coins D) ((randoms d).push (boolDraw D w)) w
      (boolMass D * ∑ σ, w σ) := by
  have hz := Finset.sum_pos (fun σ _ => hp σ) Finset.univ_nonempty
  have hb : 0 < boolMass D := by unfold boolMass; positivity
  refine ⟨mul_pos hb hz, fun f _ => ?_⟩
  let r := (D.restrict : SignConfig d → D → Bool)
  have hu (σ : D → Bool) : r (fun z => if hz : z ∈ D then σ ⟨z,hz⟩ else false) = σ := by
    ext i; simp [r,Finset.restrict,i.2]
  have he := CodingFKG.integral_cubeSignSample D (W := fun σ => w (r σ))
    (fun σ => hp _) (fun σ => f (r σ))
  have hm (z : Site d) : z ∈ D ↔ z ∈ CodingFKG.sortedSites D := CodingFKG.mem_sortedSites.symm
  simp only [CodingFKG.sumListBool_eq_sum_finset _ (CodingFKG.sortedSites_nodup D) D hm,hu] at he
  unfold coins Average.ofMeasure
  rw [bool_sum]
  change boolMass D * _ = _ * (∫ q, f (r (CodingFKG.cubeSignSample D (fun σ => w (r σ)) q))
    ∂CodingFKG.iidQuantiles d)
  rw [he, mul_assoc, mul_div_cancel₀ _ hz.ne']


def signedDraw {D : Finset (Site d)} (β : ℝ) (a b : D → ℝ) :=
  boolDraw D (componentW β a b)

def signedAvg {D : Finset (Site d)} (β : ℝ) (a b : D → ℝ) :=
  (randoms d).push (signedDraw β a b)

lemma signed_law {D : Finset (Site d)} (β : ℝ) (a b : D → ℝ) :
    Average.Law (coins D) (signedAvg β a b) (componentW β a b)
      (boolMass D * componentZ β a b) := by
  exact bool_law _ _ (fun _ => Real.exp_pos _)

lemma componentW_cont {X : Type} [TopologicalSpace X] {D : Finset (Site d)}
    (β : ℝ) {a b : X → D → ℝ} {v : X → D → Bool}
    (ha : Continuous a) (hb : Continuous b) (hv : Continuous v) :
    Continuous (fun x => componentW β (a x) (b x) (v x)) := by
  have hs (i : D) : Continuous (fun x => isingSpin (v x i)) :=
    (continuous_of_discreteTopology (f := isingSpin)).comp ((continuous_apply i).comp hv)
  refine Real.continuous_exp.comp (Continuous.add
    (continuous_finsetSum _ fun e _ => ?_) (continuous_finsetSum _ fun i _ => ?_))
  · induction e using Sym2.inductionOn with
    | _ i j => exact (continuous_const.mul (((continuous_apply i).comp ha).mul
        ((continuous_apply j).comp ha))).mul ((hs i).mul (hs j))
  · exact (((continuous_apply i).comp hb).mul ((continuous_apply i).comp ha)).mul (hs i)

lemma signLaw_pair {D : Finset (Site d)} (β : ℝ) (a b c g : D → ℝ) :
    Average.Law ((coins D).next (fun _ => coins D))
      ((signedAvg β a b).next (fun _ => signedAvg β c g))
      (fun p => componentW β a b p.1 * componentW β c g p.2)
      (boolMass D ^ 2 * (componentZ β a b * componentZ β c g)) := by
  rw [show boolMass D ^ 2 * (componentZ β a b * componentZ β c g) =
    boolMass D * componentZ β c g * (boolMass D * componentZ β a b) by ring]
  exact (signed_law β a b).independent (signed_law β c g) (regular_coins D) (regular_coins D)
    (componentW_cont β continuous_const continuous_const continuous_id) (fun _ => Real.exp_pos _)
    (componentW_cont β continuous_const continuous_const continuous_id)

end XYHeisenberg.Sampling
