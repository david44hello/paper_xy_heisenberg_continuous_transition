# Continuous Phase Transition Proven for Classical XY and Heisenberg Magnets in 3D and Higher

What is in this repository:

- `lean/` — Lean 4 formalization of **Theorem 1.1** (continuous phase transition: `0 < β_c < ∞`, `m(β_c) = 0`, `lim_{β → β_c} m(β) = 0`, uniqueness and `O(n)`-invariance of the stationary zero-field Gibbs state for every `0 ≤ β ≤ β_c`, and two-point decay `lim_{|x| → ∞} μ_β(S_0 · S_x) = 0`) and **Theorem 5.1** (uniqueness and `O(n)`-invariance of the stationary zero-field Gibbs state at `β > 0` from any stationary periodic limit with vanishing block second moment), both for `d ≥ 3` and `n ∈ {2, 3}`, proved directly from Mathlib with no outside inputs and using only Lean's three standard axioms. See [lean/README.md](lean/README.md) for the exact scope (including the later-section results not yet formalized: Theorems 7.1, 8.1, 9.1, 11.1, 12.1, Corollary 8.2, and Propositions 10.2 and 11.2) and verification instructions.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
