# One NOT saves at least two gates on table 19975908733

For OpenGoat unit `L-meta-124974`, the minimum size of an AND/OR/NOT circuit with at most one NOT lies in **[13, 14]**. The file contains a concrete 14-gate circuit using one NOT and a lower bound of 13 that also holds when more NOT gates are allowed. An exhaustive search subsequently excluded every 13-gate circuit and gives a computational minimum of **14**. The lower bound checked in Lean by this file remains **13**. [Lean proof](Bounds.lean)

The inputs are six row indicators followed by six column indicators. Exactly one row and one column are active. Entry `(i, j)` is bit `6*i+j` of 19975908733, with indices starting at zero. Each gate reads at most two earlier wires.

| Row | 0 | 1 | 2 | 3 | 4 | 5 |
| --- | --- | --- | --- | --- | --- | --- |
| 0 | 1 | 0 | 1 | 1 | 1 | 1 |
| 1 | 1 | 0 | 1 | 0 | 1 | 1 |
| 2 | 0 | 1 | 0 | 0 | 0 | 0 |
| 3 | 0 | 1 | 0 | 1 | 0 | 1 |
| 4 | 0 | 1 | 1 | 0 | 0 | 1 |
| 5 | 0 | 1 | 0 | 0 | 1 | 0 |

## Why 12 gates are insufficient

Deleting row 2 and column 0 leaves a permuted 5-by-5 table with a proved unrestricted lower bound of 12. Suppose a 12-gate circuit represented the full table. If its total Boolean function depended on either deleted indicator, fixing that indicator to false would eliminate a gate. Fixing the other indicator can preserve or reduce size. This would yield an 11-gate circuit for the smaller table. The total function must therefore ignore both indicators. [First subtable proof](https://github.com/open-goat/pequalnp-proofs/blob/e923697dd4426e499537abd445cc720da297ee27/lean/PEqualNP/Outside/V_meta_124024__k12.lean) · [Gate elimination](https://github.com/open-goat/pequalnp-proofs/blob/e923697dd4426e499537abd445cc720da297ee27/lean/PEqualNP/MetaComplexity/Helpers/Elim.lean)

Now delete row 1 and column 2. Column 0 distinguishes rows 1 and 2. Row 4 distinguishes columns 2 and 0 even after row 1 has been removed. Using the two indicators proved irrelevant above, these differences witness two successive gate eliminations. The resulting circuit would have at most 10 gates, while this second subtable requires at least 11. [Second subtable proof](https://github.com/open-goat/pequalnp-proofs/blob/e923697dd4426e499537abd445cc720da297ee27/lean/PEqualNP/Outside/V_meta_123935__k11.lean)

## Exhaustive check of the remaining gate count

The standalone C++ verifier checks all 49 possible sets of used input wires. It searches both zero-NOT and one-NOT circuits, and uses the two unrestricted 5-by-5 lower bounds cited above. The accompanying note describes the enumeration, pruning rules, positive controls and replay commands. [Verifier and search record](search/README.md)

## The 14-gate witness

`PlutoResearch.L124974.saving` checks the gate count, the single NOT, all input-wire bounds and all 36 outputs. Combined with the project's established monotone lower bound of 16, this proves a saving of at least two gates on this table. [Witness and comparison](Bounds.lean) · [Monotone minimum](https://github.com/open-goat/pequalnp-proofs/blob/e923697dd4426e499537abd445cc720da297ee27/lean/PEqualNP/Outside/V_meta_124596__k16.lean)

## Reproduce

The research branch is based on upstream commit `e923697dd4426e499537abd445cc720da297ee27` and uses Lean 4.36.0 with the repository's pinned Mathlib. From the repository root, run the following commands.

```sh
cd lean
lake exe cache get
lake build PEqualNP.MetaComplexity.Helpers.Elim PEqualNP.MetaComplexity.Helpers.PermInputs \
  PEqualNP.Outside.V_meta_124024__k12 PEqualNP.Outside.V_meta_123935__k11 \
  PEqualNP.Outside.V_meta_124596__k16
lake env lean ../research/L-meta-124974/Bounds.lean
```
