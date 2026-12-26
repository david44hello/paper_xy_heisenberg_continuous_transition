-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.BandLimit
public import XYHeisenberg.Proofs.BoxLaw

/-! Stability in product coordinates implies approximate finite determination
of the reconstructed spin. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Classical
open scoped ENNReal
namespace XYHeisenberg.Sampling
variable {d n : ℕ}

variable {β : ℝ} {D : Finset (Site d)}

def Factors (β : ℝ) (S : Finset (Site d) → Five d → Config d n) :=
  ∀ D p x i, (S D p x : Vec n) i = isingSpin (bits β D i p x) * band β D i p.1 x

lemma factors_two (β : ℝ) : Factors (d := d) β (spin2 β) := by
  intro D p x i
  fin_cases i <;> rfl

lemma factors_three (β : ℝ) : Factors (d := d) β (spin3 β) := by
  intro D p x i
  let q := short β D p.1 x
  let t := azimuth β D p.1 x
  have he : cap (short β D p.1) x = q :=
    clamp01_eq_of_mem (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _)))
  fin_cases i
  · rfl
  · let s := isingSpin (bits β D (1 : Fin 3) p x)
    change q * (s * phi2Clamp t) = s * (cap (short β D p.1) x * phi2Clamp t)
    rw [he]; ring
  · let s := isingSpin (bits β D (2 : Fin 3) p x)
    change q * (s * sqrtComp (phi2Clamp t)) =
      s * (cap (short β D p.1) x * sqrtComp (phi2Clamp t))
    rw [he]; ring

def BitsReady (n : ℕ) (β : ℝ) (l : SiteLabels d) :=
  ∀ (x : Site d) (i : Fin n), ∃ b : Bool,
    (∀ᶠ k in atTop, bits β (box k) i (labels l) x = b) ∧
    ∀ a : ℕ → SiteLabels d, Agrees l a → ∀ L : ℕ → ℕ, Tendsto L atTop atTop →
      ∀ᶠ k in atTop, bits β (box (L k)) i (labels (move x (a k))) 0 = b

lemma pair_move (x : Site d) (l : SiteLabels d) :
    (labels (move x l)).1 = splitMove x (labels l).1 := rfl

lemma pair_tends {l : SiteLabels d} {a : ℕ → SiteLabels d} (h : Agrees l a) :
    Tendsto (fun k => (labels (a k)).1) atTop (𝓝 (labels l).1) :=
  (h.channel 0).prodMk_nhds (h.channel 1)

lemma vec_limit {s : ℕ → Spin n} {v : Fin n → ℝ}
    (h : ∀ i, Tendsto (fun k => (s k : Vec n) i) atTop (𝓝 (v i))) :
    Tendsto (fun k => (s k : Vec n)) atTop (𝓝 ((EuclideanSpace.equiv (Fin n) ℝ).symm v)) :=
  ((EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.tendsto v).comp
    (show Tendsto (fun k i => (s k : Vec n) i) atTop (𝓝 v) from tendsto_pi_nhds.mpr h)

lemma combine {S : Finset (Site d) → Five d → Config d n}
    (hn : n = 2 ∨ n = 3) (hβ : 0 ≤ β) (ho : OrderedFirst n β d)
    (hf : Factors β S) (l : SiteLabels d)
    (hp : GoodPair n β (labels l).1) (hs : BitsReady n β l) :
    Stable (fun k u => S (box k) (labels u)) l := by
  intro x
  choose b hb hmove using hs x
  let v := fun i => isingSpin (b i) * target β i (labels l).1 x
  have h₁ (i : Fin n) : Tendsto (fun k => (S (box k) (labels l) x : Vec n) i)
      atTop (𝓝 (v i)) := by
    have hu := band_limit hn hβ ho hp grows_box tendsto_const_nhds i
    refine ((tendsto_pi_nhds.mp hu x).const_mul (isingSpin (b i))).congr' ?_
    filter_upwards [hb i] with k hk
    rw [hf,hk]
  have hv := vec_limit (s := fun k => S (box k) (labels l) x) h₁
  have hm : (EuclideanSpace.equiv (Fin n) ℝ).symm v ∈ Metric.sphere (0 : Vec n) 1 :=
    Metric.isClosed_sphere.mem_of_tendsto hv (Eventually.of_forall fun k => (S (box k) (labels l) x).2)
  refine ⟨⟨_,hm⟩,tendsto_subtype_rng.mpr hv,?_⟩
  intro a ha L hL
  apply tendsto_subtype_rng.mpr
  refine vec_limit (v := v) (s := fun k => S (box (L k)) (labels (move x (a k))) 0) ?_
  intro i
  have hu := band_limit hn hβ ho hp (grows_shift x hL) (pair_tends ha) i
  refine ((tendsto_pi_nhds.mp hu x).const_mul (isingSpin (b i))).congr' ?_
  filter_upwards [hmove i a ha L hL] with k hk
  have hg := congrFun (band_add β x (L k) i (labels (a k)).1) 0
  simp only [CodingFKG.shiftField,zero_add] at hg
  rw [hf,hk,pair_move,← hg]

theorem from_components [NeZero n] {μ : Measure (Config d n)}
    (H : State β μ) (ho : OrderedFirst n β d)
    (hb : ∀ᵐ l ∂iidSiteLabels d, BitsReady n β l)
    {S : Finset (Site d) → Five d → Config d n} (hf : Factors β S)
    (hm : ∀ D, Measurable (S D)) (he : ∀ D, ExactBox β D (S D)) :
    ApproxFinitaryCoding μ := by
  obtain ⟨u,hu⟩ := H.hc
  refine of_box_laws (S := fun k l => S (box k) (labels l)) H.hd H.hn u β H.hβ hu μ H.gibbs
    H.stat (polarWall n false) (fun k => pull (hm _) labels_cont.measurable) ?_
    (fun k D hD f h => (he _).labels_test (hm _) D hD f h)
  have hp := good_pair H ho
  rw [show pairLaw d = (iidSiteLabels d).map (fun l => (channel 0 l,channel 1 l))
      from channel_pair.symm] at hp
  have hmeas : Measurable (fun l : SiteLabels d => (channel 0 l,channel 1 l)) :=
    (channel_cont 0).measurable.prodMk (channel_cont 1).measurable
  filter_upwards [ae_of_ae_map hmeas.aemeasurable hp,hb] with l hl hbl
  exact combine H.hn H.hβ.le ho hf l hl hbl

theorem approximate_complete [NeZero n] {μ : Measure (Config d n)}
    (H : State β μ) (ho : OrderedFirst n β d)
    (hb : ∀ᵐ l ∂iidSiteLabels d, BitsReady n β l) : ApproxFinitaryCoding μ := by
  rcases H.hn with rfl | rfl
  · exact from_components H ho hb (factors_two β) (spin2_meas β) (exact_two β)
  · exact from_components H ho hb (factors_three β) (spin3_meas β) (exact_three β)

end XYHeisenberg.Sampling
