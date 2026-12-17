# Kernel axiom audit

Lean reported dependencies for 21 distinct declarations in 21 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 9.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `IcoWreath.eq8_10_ext_square` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `IcoWreath.eq8_13_odd_classes` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `IcoWreath.eq8_1_asai_three` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `IcoWreath.eq8_2_asai_mul` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `IcoWreath.eq8_5_asai_sum` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `IcoWreath.eq8_6_parameter_identity` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `IcoWreath.eq9_7_off_coset` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `IcoWreath.sec8_1_characters` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `IcoWreath.sec8_1_sextic` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `IcoWreath.sec8_1c_asai_restriction` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `IcoWreath.sec8_3a_averages` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `IcoWreath.sec8_3c_sparse_exceptions` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `IcoWreath.sec8_3c_spectra` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `IcoWreath.sec8_6a_generation` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `IcoWreath.sec8_9_fivecycle_moments` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `IcoWreath.sec8_9_fivecycle_span` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `IcoWreath.sec8_9_split_moments` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `IcoWreath.sec8_table_values` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `IcoWreath.sec9_1_W9` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `IcoWreath.sec9_2_W36` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `IcoWreath.sec9_4a_exchanging_classes` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
