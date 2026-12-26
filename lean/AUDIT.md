# Kernel axiom audit

Lean reported dependencies for 13 distinct declarations in 13 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `XYHeisenberg.JointTail.infinite_contacts_of_nonconvergence` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `XYHeisenberg.corollary_8_2_cost` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `XYHeisenberg.critical_witness` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `XYHeisenberg.lemma_10_1_separation` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `XYHeisenberg.proposition_10_2_far_contacts` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `XYHeisenberg.proposition_11_2_coding` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `XYHeisenberg.theorem_11_1_surface` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `XYHeisenberg.theorem_12_1_decay` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `XYHeisenberg.theorem_1_1_continuous_transition` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `XYHeisenberg.theorem_5_1_stationary_uniqueness` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `XYHeisenberg.theorem_7_1_caps` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `XYHeisenberg.theorem_8_1_axes` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `XYHeisenberg.theorem_9_1_opposite` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
