-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.SampleLimit

/-! Closing ordered finite-volume brackets and passing to the limit with
varying inputs. At each fixed inner radius only the inner bounds need
to be continuous at the actual data. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Classical
open scoped ENNReal
namespace XYHeisenberg.Sampling
variable {d n : ℕ}

open CodingFKG

theorem close_brackets {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (lo hi : ℕ → X → ℝ) (hm : ∀ k, Measurable (lo k)) (hm' : ∀ k, Measurable (hi k))
    (hl : ∀ x, Monotone (fun k => lo k x)) (hu : ∀ x, Antitone (fun k => hi k x))
    (hb : ∀ k x, 0 ≤ lo k x ∧ lo k x ≤ hi k x ∧ hi k x ≤ 1)
    (hgap : Tendsto (fun k => ∫ x, hi k x - lo k x ∂μ) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, ∃ a : ℝ, Tendsto (fun k => lo k x) atTop (𝓝 a) ∧
                        Tendsto (fun k => hi k x) atTop (𝓝 a) := by
  let L := fun x => ⨆ k, lo k x
  let U := fun x => ⨅ k, hi k x
  have hL (x) : Tendsto (fun k => lo k x) atTop (𝓝 (L x)) :=
    tendsto_atTop_ciSup (hl x) ⟨1,by rintro _ ⟨k,rfl⟩; exact (hb k x).2.1.trans (hb k x).2.2⟩
  have hU (x) : Tendsto (fun k => hi k x) atTop (𝓝 (U x)) :=
    tendsto_atTop_ciInf (hu x) ⟨0,by rintro _ ⟨k,rfl⟩; exact (hb k x).1.trans (hb k x).2.1⟩
  have hh (k) (x) : ‖hi k x - lo k x‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hb k x).2.1)]
    exact (sub_le_self _ (hb k x).1).trans (hb k x).2.2
  have ht := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun k x => hi k x - lo k x) (f := fun x => U x - L x) (fun _ => 1)
    (fun k => ((hm' k).sub (hm k)).aestronglyMeasurable)
    (integrable_const _) (fun k => Eventually.of_forall (hh k))
    (Eventually.of_forall fun x => (hU x).sub (hL x))
  have hn : 0 ≤ (fun x => U x - L x) := fun x => sub_nonneg.mpr
    (le_of_tendsto_of_tendsto' (hL x) (hU x) (fun k => (hb k x).2.1))
  have hin : Integrable (fun x => U x - L x) μ :=
    Integrable.of_bound ((Measurable.iInf hm').sub (Measurable.iSup hm)).aestronglyMeasurable 1
      (Eventually.of_forall fun x => le_of_tendsto' ((hU x).sub (hL x)).norm (fun k => hh k x))
  have he := (integral_eq_zero_iff_of_nonneg hn hin).mp (tendsto_nhds_unique ht hgap)
  filter_upwards [he] with x hx
  have h : U x = L x := sub_eq_zero.mp hx
  exact ⟨L x,hL x,h ▸ hU x⟩

theorem between_limits {a : ℝ} (s : ℕ → ℝ) (lo hi : ℕ → ℕ → ℝ)
    (l u : ℕ → ℝ)
    (hl : Tendsto l atTop (𝓝 a)) (hu : Tendsto u atTop (𝓝 a))
    (hlo : ∀ j, Tendsto (lo j) atTop (𝓝 (l j)))
    (hhi : ∀ j, Tendsto (hi j) atTop (𝓝 (u j)))
    (hb : ∀ j, ∀ᶠ k in atTop, lo j k ≤ s k ∧ s k ≤ hi j k) :
    Tendsto s atTop (𝓝 a) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b h
    obtain ⟨j,hj⟩ := (tendsto_order.mp hl |>.1 b h).exists
    filter_upwards [tendsto_order.mp (hlo j) |>.1 b hj,hb j] with k hk hbk
    exact hk.trans_le hbk.1
  · intro b h
    obtain ⟨j,hj⟩ := (tendsto_order.mp hu |>.2 b h).exists
    filter_upwards [tendsto_order.mp (hhi j) |>.2 b hj,hb j] with k hk hbk
    exact hbk.2.trans_lt hk

lemma Agrees.channel {l : SiteLabels d} {a : ℕ → SiteLabels d} (h : Agrees l a) (i : ℕ) :
    Tendsto (fun k x => a k x i) atTop (𝓝 (fun x => l x i)) := by
  apply tendsto_pi_nhds.mpr
  intro x
  exact tendsto_nhds_of_eventually_eq ((h x).mono fun k hk => congrFun hk i)

lemma Agrees.sign {Θ : Type*} [TopologicalSpace Θ] {l : SiteLabels d} {a : ℕ → SiteLabels d}
    (h : Agrees l a) (i : ℕ) (D : Finset (Site d))
    {W : Θ → (Site d → Bool) → ℝ} {θ : Θ} {b : ℕ → Θ}
    (ht : Tendsto b atTop (𝓝 θ)) (hw : ∀ σ, ContinuousAt (fun y => W y σ) θ)
    (hp : ∀ σ, 0 < W θ σ)
    (hn : NoSignTie (sortedSites D) (W θ) (fun x => l x i) (fun _ => false)) :
    ∀ᶠ k in atTop, cubeSignSample D (W (b k)) (fun x => a k x i) =
      cubeSignSample D (W θ) (fun x => l x i) := by
  have hs := eventually_seqListBool_eq_of_noSignTie (sortedSites D) hw hp _ _ hn
  have hD : ∀ᶠ k in atTop, ∀ y ∈ D, a k y = l y :=
    (eventually_all_finset D).mpr fun y _ => h y
  filter_upwards [ht.eventually hs,hD] with k hk hdk
  exact hk _ (fun y hy => congrFun (hdk y (mem_sortedSites.mp hy)) i)

lemma Agrees.real_sample {Θ : Type*} [TopologicalSpace Θ] {l : SiteLabels d} {a : ℕ → SiteLabels d}
    (h : Agrees l a) (i : ℕ) (D : Finset (Site d))
    {W : Θ → (Site d → ℝ) → ℝ} {θ : Θ} {b : ℕ → Θ}
    (ht : Tendsto b atTop (𝓝 θ)) (hw : Continuous (Function.uncurry W))
    (hp : ∀ y r, 0 < W y r) :
    Tendsto (fun k => cubeSeqSample D (W (b k)) (fun x => a k x i)) atTop
      (𝓝 (cubeSeqSample D (W θ) (fun x => l x i))) :=
  ((continuous_cubeSeqSample_param D hw hp).tendsto _).comp (ht.prodMk_nhds (h.channel i))

end XYHeisenberg.Sampling
