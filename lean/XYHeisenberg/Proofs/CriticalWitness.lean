-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Paper.Statements

/-! A joint witness at the positive critical temperature, for each spin
dimension covered by the paper and every choice of the ordering axis. -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace XYHeisenberg

theorem critical_witness
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (u : Spin n) :
    let β := betaC d n u
    0 < β ∧ ∃ μ : Measure (Config d n),
      IsProbabilityMeasure μ ∧ IsStationary μ ∧ IsPeriodicLimit d n β μ ∧
      VanishingBlockSecondMoment μ ∧ IsZeroFieldGibbsState β μ := by
  obtain ⟨_,hβ,h⟩ := lemma_2_2_from_below d n hd hn u
  obtain ⟨μ,hp,hs,hl,hv,_⟩ := h _ hβ le_rfl
  have : IsProbabilityMeasure μ := hp
  exact ⟨hβ,μ,hp,hs,hl,hv,(theorem_5_1_stationary_uniqueness d n hd hn _ hβ μ hs hl hv).1⟩

end XYHeisenberg
