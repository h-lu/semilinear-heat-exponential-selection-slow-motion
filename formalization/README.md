# Lean formalization

The four principal theorems and two corollaries of the paper are formalized in Lean 4.36.0. The independent challenge and solution use identical declaration names. Import `RigiditySolution` for the proven statements.

| Paper result | Formalized conclusion |
|---|---|
| Theorem 1.2 | Finite imaginary-root count; window characterization of dissipation and exponential selection |
| Theorem 1.3 | Compact manifold decomposition and fast/slow classification under the initial observation |
| Theorem 2.3 | Constrained cost and contact tests for the initial observation and selection |
| Theorem 2.4 | Entrance/exit minimizers, exponential selection or slow motion and excess-cost asymptotics |
| Corollary 10.5 | Ordered separated visits in the mismatch case |
| Corollary 11.1 | Finite-window obstruction when no first comparison test succeeds |

The six exact target names and permitted axioms are in [comparator.json](comparator.json). [Paper-to-Lean mapping](source/proof-map.tsv) records the source and proof locations. The scope does not include every auxiliary lemma in the paper or the existence of specific data realizing slow motion.

## Reproduce

```sh
lake exe cache get
lake build
```

The [verification workflow](../.github/workflows/lean.yml) runs the independent verification pipeline, including the protected theorem comparison. Only the workflow's actual result establishes hosted verification.

## Attribution

Original paper and adapted notation are CC BY 4.0; Lean code is Apache-2.0. The 914 original `HeatProof` modules are from the earlier [verified formalization](https://github.com/h-lu/semilinear-heat-multiple-steady-optima/tree/92e35d24af9a2e3039470322099f60d33ad74e6a/formalization), with [source hashes](reuse/old-modules.tsv) and original [license notice](notices/LICENSE-SCOPE.md). The present proof development is AI-assisted. The original manuscript, underlying third-party licenses, and earlier formalization are unchanged.
