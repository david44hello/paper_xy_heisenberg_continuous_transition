-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Proofs.Coding
public import XYHeisenberg.Paper.Section7

/-! Obtaining approximate finite determination from finite-volume samples.
A convergent sequence of spin laws alone is insufficient. The local limit
must be stable as more and more label sites are held fixed. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Classical
open scoped ENNReal
namespace XYHeisenberg.Sampling
variable {d n : ℕ}

def move (x : Site d) (l : SiteLabels d) : SiteLabels d := fun y => l (y+x)

def Agrees (l : SiteLabels d) (a : ℕ → SiteLabels d) :=
  ∀ y, ∀ᶠ k in atTop, a k y = l y

def Stable (S : ℕ → SiteLabels d → Config d n) (l : SiteLabels d) : Prop :=
  ∀ x : Site d, ∃ s : Spin n,
    Tendsto (fun k => S k l x) atTop (𝓝 s) ∧
    ∀ (a : ℕ → SiteLabels d), Agrees l a → ∀ L : ℕ → ℕ, Tendsto L atTop atTop →
      Tendsto (fun k => S (L k) (move x (a k)) 0) atTop (𝓝 s)

variable {S : ℕ → SiteLabels d → Config d n}

def sample [NeZero n] (S : ℕ → SiteLabels d → Config d n) (l : SiteLabels d) (x : Site d) : Spin n :=
  have : Nonempty (Spin n) := ⟨idBasisSpin 0⟩
  limUnder atTop (fun k => S k (move x l) 0)

variable [NeZero n]

lemma sample_meas (hm : ∀ k, Measurable (S k)) : Measurable (sample S) := by
  have : Nonempty (Spin n) := ⟨idBasisSpin 0⟩
  apply measurable_pi_iff.mpr
  intro x
  have hx : Measurable (move x) := measurable_pi_iff.mpr fun y => measurable_pi_apply (y+x)
  exact (StronglyMeasurable.limUnder (l := atTop)
    (f := fun k l => S k (move x l) 0) (fun k =>
      ((measurable_pi_apply 0).comp ((hm k).comp hx)).stronglyMeasurable)).measurable

lemma sample_shift (S : ℕ → SiteLabels d → Config d n) (z : Site d) (l : SiteLabels d) :
    sample S (move z l) = shiftSite z (sample S l) := by
  funext x
  have h : move x (move z l) = move (x+z) l := by ext y; simp [move,add_assoc]
  unfold shiftSite sample
  rw [h]

lemma Stable.limits {l : SiteLabels d} (h : Stable S l) (x : Site d) :
    Tendsto (fun k => S k l x) atTop (𝓝 (sample S l x)) ∧
    Tendsto (fun k => S k (move x l) 0) atTop (𝓝 (sample S l x)) := by
  obtain ⟨s,hs,ht⟩ := h x
  have hx : Tendsto (fun k => S k (move x l) 0) atTop (𝓝 s) :=
    ht (fun _ => l) (fun _ => Eventually.of_forall fun _ => rfl) id tendsto_id
  have he : sample S l x = s := hx.limUnder_eq
  rw [he]
  exact ⟨hs,hx⟩

lemma Stable.local_limit {l : SiteLabels d} (h : Stable S l) (x : Site d)
    {a : ℕ → SiteLabels d} (ha : Agrees l a) (hs : ∀ k, Stable S (a k)) :
    Tendsto (fun k => sample S (a k) x) atTop (𝓝 (sample S l x)) := by
  obtain ⟨s,h₁,h₂⟩ := h x
  have he := tendsto_nhds_unique (h.limits x).1 h₁
  rw [he]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp := half_pos hε
  have hx (k : ℕ) : ∃ L, k ≤ L ∧ dist (S L (move x (a k)) 0) (sample S (a k) x) < ε/2 :=
    ((eventually_ge_atTop k).and
      (Metric.tendsto_nhds.mp ((hs k).limits x).2 (ε/2) hp)).exists
  choose L hL hdist using hx
  have hv := h₂ a ha L (tendsto_atTop_mono hL tendsto_id)
  filter_upwards [Metric.tendsto_nhds.mp hv (ε/2) hp] with k hk
  have hlt := hdist k
  rw [dist_comm] at hlt
  exact lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add hlt hk).trans_eq (add_halves ε))

lemma Stable.finite_data {l : SiteLabels d} (h : Stable S l) (x : Site d) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℕ, ∀ l', Stable S l' → (∀ y ∈ shiftedBox x R, l' y = l y) →
      dist (sample S l' x) (sample S l x) < ε := by
  by_contra! hn
  choose a ha hbox hbad using hn
  have hagree : Agrees l a := by
    intro y
    filter_upwards [eventually_ge_atTop (linfNorm (y-x))] with k hk
    exact hbox k y (CodingSweep.mem_shiftedBox_iff_linfNorm.mpr hk)
  obtain ⟨k,hk⟩ := (Metric.tendsto_nhds.mp (h.local_limit x hagree ha) ε hε).exists
  exact (hbad k).not_gt hk

lemma law_limit {μ : Measure (Config d n)} [IsProbabilityMeasure μ]
    (hm : ∀ k, Measurable (S k)) (hh : ∀ᵐ l ∂iidSiteLabels d, Stable S l)
    (hw : ∀ (D : Finset (Site d)) (f : (D → Spin n) → ℝ), Continuous f →
      Tendsto (fun k => ∫ l, f (D.restrict (S k l)) ∂iidSiteLabels d) atTop
        (𝓝 (∫ s, f (D.restrict s) ∂μ))) : (iidSiteLabels d).map (sample S) = μ := by
  have : IsProbabilityMeasure (iidSiteLabels d) := LabelLaw.site_probability d
  have : IsProbabilityMeasure ((iidSiteLabels d).map (sample S)) := idIsProb_map (sample_meas hm)
  apply measure_eq_of_forall_cylinder_integral_eq
  intro D f hf
  have hr : Continuous (D.restrict : Config d n → (D → Spin n)) :=
    continuous_pi fun i => continuous_apply i.1
  rw [integral_map (f := fun s => f (D.restrict s)) (sample_meas hm).aemeasurable (hf.comp hr).aestronglyMeasurable]
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  refine tendsto_nhds_unique ?_ (hw D f hf)
  refine tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun k => ((hf.comp hr).measurable.comp (hm k)).aestronglyMeasurable)
    (integrable_const C) (fun k => Eventually.of_forall fun l => hC _ (Set.mem_univ _)) ?_
  filter_upwards [hh] with l hl
  exact ((hf.comp hr).tendsto (sample S l)).comp (tendsto_pi_nhds.mpr fun x => (hl.limits x).1)

theorem approximate {μ : Measure (Config d n)} [IsProbabilityMeasure μ]
    (hm : ∀ k, Measurable (S k)) (hh : ∀ᵐ l ∂iidSiteLabels d, Stable S l)
    (hw : ∀ (D : Finset (Site d)) (f : (D → Spin n) → ℝ), Continuous f →
      Tendsto (fun k => ∫ l, f (D.restrict (S k l)) ∂iidSiteLabels d) atTop
        (𝓝 (∫ s, f (D.restrict s) ∂μ))) : ApproxFinitaryCoding μ := by
  have : IsProbabilityMeasure (iidSiteLabels d) := LabelLaw.site_probability d
  refine ⟨sample S,sample_meas hm,law_limit hm hh hw,sample_shift S,?_⟩
  obtain ⟨A,hsub,hmA,hzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hh)
  refine ⟨Aᶜ,hmA.compl,(prob_compl_eq_zero_iff hmA.compl).mp (by rwa [compl_compl]),?_⟩
  have he (l) (hl : l ∈ Aᶜ) : Stable S l := by
    by_contra hn
    exact hl (hsub hn)
  intro l hl x ε hε
  obtain ⟨R,hR⟩ := (he l hl).finite_data x ε hε
  exact ⟨R,fun l' hl' => hR l' (he l' hl')⟩


/-- For fixed boundary v the finite sampler need only have the correct
marginal inside its own box. Its extension outside that box is immaterial. -/
theorem of_box_laws (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (u : Spin n)
    (β : ℝ) (hβ : 0 < β) (hc : β ≤ betaC d n u)
    (μ : Measure (Config d n)) (hg : IsZeroFieldGibbsState β μ) (hs : IsStationary μ)
    (v : Spin n) (hm : ∀ k, Measurable (S k)) (hh : ∀ᵐ l ∂iidSiteLabels d, Stable S l)
    (hw : ∀ k (D : Finset (Site d)), D ⊆ box k → ∀ f : (D → Spin n) → ℝ, Continuous f →
      (∫ l, f (D.restrict (S k l)) ∂iidSiteLabels d) =
        ∫ s, f (D.restrict s) ∂zeroFieldGibbsKernel β (box k) (fun _ => v)) :
    ApproxFinitaryCoding μ := by
  have : IsProbabilityMeasure μ := hg.1
  have hcap := (theorem_7_1_caps d n hd hn u β hβ hc μ hg hs).2 0 le_rfl (by positivity)
  refine approximate hm hh ?_
  intro D f hf
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨R,hR⟩ := hcap D f hf ε hε
  filter_upwards [eventually_ge_atTop R,eventually_ge_atTop (D.sup linfNorm)] with k hk hD
  rw [hw k D (CapsProof.subset_box_of_sup_linfNorm_le hD) f hf,Real.dist_eq]
  exact hR _ (isLatticeCube_box k) (idBox_mono hk) (fun _ => v)
    ⟨v,fun _ _ => by rw [Real.cos_zero,spinDot_self]⟩

end XYHeisenberg.Sampling
