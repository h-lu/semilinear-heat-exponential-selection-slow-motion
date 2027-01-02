[![Lean CI](https://github.com/h-lu/semilinear-heat-exponential-selection-slow-motion/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/h-lu/semilinear-heat-exponential-selection-slow-motion/actions/workflows/lean.yml)

# Exponential selection and slow motion among optimal steady states of the semilinear heat equation

**Haibo Lu · Shanghai Institute of Technology**

[Paper (38 pages)](main.pdf) · [LaTeX source](Selection.tex) · [Complete source](artifacts/Turnpike-Rigidity-source.zip) · [Zenodo](https://doi.org/10.5281/zenodo.25864056) · [Hexagon](https://hexagonmath.org/2701.00471v1)

## Main results

For the internally controlled semilinear Dirichlet heat equation on concentric balls in dimensions one to three, the paper characterizes uniform exponential selection among a general set of optimal steady states. Under the stated initial-observation condition, it identifies two alternatives for a fixed initial state:

- **Exponential selection:** the entrance and exit optimization problems have a common minimizing steady label.
- **Slow motion:** disjoint minimizing sets force motion along a component of the steady-optimum manifold, with an excess cost of order $1/T$ above the limiting excess.

The characterization uses all global optimizers and arbitrary positive real horizons. It includes equivalent cost tests, manifold structure and a finite-window obstruction.

## Lean formalization

The four principal theorems and two corollaries are formalized in Lean 4.36.0. The [independent official verification](https://github.com/h-lu/semilinear-heat-exponential-selection-slow-motion/actions/runs/53266298030) passed all six exact targets using Lean, ConRon and NanoDa.

| Result | Formalized conclusion |
| --- | --- |
| Theorem 1.2 | Finite imaginary-root count; window characterization and exponential selection |
| Theorem 1.3 | Compact manifold decomposition and fast/slow classification under the observation hypothesis |
| Theorem 2.3 | Equivalent constrained cost and contact tests |
| Theorem 2.4 | Entrance/exit minimizers, exponential selection or slow motion, and excess-cost asymptotics |
| Corollary 10.5 | Ordered separated visits in the mismatch case |
| Corollary 11.1 | Finite-window obstruction when the first comparison test fails |

[Lean source and exact scope](formalization/README.md) · [Target declarations](formalization/comparator.json) · [Paper-to-Lean mapping](formalization/source/proof-map.tsv)

The formalization does not claim every auxiliary lemma or an example realizing the positive-dimensional mismatch case.

## Reproducibility

```sh
sha256sum -c SHA256SUMS
sh build.sh --check
cd formalization
lake exe cache get
lake build
```

The paper contains complete analytical proofs. The [earlier preprint](https://github.com/h-lu/semilinear-heat-multiple-steady-optima) treats discrete switching and periodic operation; this paper develops a self-contained geometric characterization and reuses the earlier formalized foundations.

## Licenses

[Paper: CC BY 4.0](PAPER-LICENSE.md) · [Lean code: Apache-2.0](LICENSE) · [License scope](LICENSE-SCOPE.md)
