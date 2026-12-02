# Exhaustive search at 13 gates

The program excludes every circuit with at most 13 gates and at most one NOT for the 36 promised inputs of OpenGoat unit `L-meta-124974`. Together with the Lean-checked 14-gate witness, this gives a computational minimum of 14. This directory records the finite calculation. The published Lean bounds and their dependencies appear in the parent directory. [Lean bounds](../Bounds.lean) · [Research note](../README.md)

## Reproduce

The program requires a C++17 compiler. It runs locally and reads no credentials or network resources.

```sh
c++ -O3 -std=c++17 verify.cpp -o verify
./verify self-test
for i in $(seq 0 48); do ./verify "$i" || exit 1; done
```

The self-test compares the search against direct gate-list enumeration on four independent Boolean inputs, through four gates, for 8,356 checks. Each of the 49 main cases exits successfully and prints `excluded`. Printed counters count search calls, expanded states and memoization hits. [Expected outputs](results.txt)

## Why the search covers the circuits

Each wire is represented by its 36 truth values. The search tries every subset of the 12 free input wires and retains those that distinguish each positive observation from each negative observation. All six row signatures and all six column signatures are different. At most one row wire and one column wire can be missing. Enumerating the subsets produces 49 cases.

A state contains the live wire values, the remaining NOT allowance and a budget for reusing wires. When a gate reads two operands, the search tries all ways of retaining either operand for future reads. An operand is removed after its last use. A unary gate can also retain its operand. With `m` live wires, `t` remaining unary gates and `r` available reuses, the remaining gate budget is `m − 1 + t + r`. A shortest circuit has no dead gates. A constant or an already available truth value can be propagated or substituted. A nonconstant output therefore has a representative among the circuits searched. Both possible NOT counts are covered.

For a frontier of live wires, order the observations by coordinatewise comparison of their live-wire values. With only AND and OR remaining, a positive observation cannot lie below a negative one. With one NOT remaining, every such descent must cross the monotone function feeding that NOT. This function must be false at each lower endpoint and true at each upper endpoint. If an upper endpoint lies below a lower endpoint, the state is impossible.

Two restrictions give an independent pruning rule. Removing row 2 and column 0 yields a subtable requiring at least 12 gates. Removing row 1 and column 2 yields one requiring at least 11. On either subtable, a gate that becomes constant or equals an earlier available wire can be eliminated. Constants propagate through later gates and aliases can point to earlier representatives, so these eliminations can be performed together. A 13-gate circuit can lose at most one gate under the first restriction and two under the second. The program checks both allowances separately. [12-gate subtable theorem](https://github.com/open-goat/pequalnp-proofs/blob/e923697dd4426e499537abd445cc720da297ee27/lean/PEqualNP/Outside/V_meta_124024__k12.lean) · [11-gate subtable theorem](https://github.com/open-goat/pequalnp-proofs/blob/e923697dd4426e499537abd445cc720da297ee27/lean/PEqualNP/Outside/V_meta_123935__k11.lean)

Memoization compares the complete sorted vector of live truth values, the budgets and the remaining restriction allowances. Hash collisions do not identify distinct keys. Clearing the memoization cache only causes states to be recomputed.
