[![Lean CI](https://github.com/h-lu/semilinear-heat-exponential-selection-slow-motion/actions/workflows/lean.yml/badge.svg?branch=lean-principal-results-20270102)](https://github.com/h-lu/semilinear-heat-exponential-selection-slow-motion/actions/workflows/lean.yml)

# Exponential selection and slow motion among optimal steady states of the semilinear heat equation

**Haibo Lu · Shanghai Institute of Technology**

[Article (38 pages) and complete proofs](main.pdf) · [Single-file LaTeX](Selection.tex) · [Modular LaTeX](main.tex) · [Build script](build.sh) · [Complete source archive](artifacts/Turnpike-Rigidity-source.zip) · [Paper license](PAPER-LICENSE.md) · [Lean code license](LICENSE) · [License scope](LICENSE-SCOPE.md) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25864056) · [Hexagon](https://hexagonmath.org/2701.00471v1)

The article studies the internally controlled Dirichlet heat equation on concentric balls in dimensions one to three, with tracking on the exterior shell and a free final state. The input space is the full time and space L² space. The horizons are arbitrary positive real numbers. The proofs are analytical. No numerical examples, external datasets or computational certificates are needed.

## Lean formalization

[Lean source and precise scope](formalization/README.md): Theorems 1.2, 1.3, 2.3 and 2.4, together with Corollaries 10.5 and 11.1, are formalized. These cover exponential selection, the steady-optimum manifold and fast/slow classification, equivalent cost tests, entrance/exit minimizers, separated visits and the finite-window obstruction. The verification badge reflects the hosted workflow status.

## Reading the results

- Definition 1.1 and Theorem 1.2 on pp. 2–3 compare observations along one sequence of optimizers per initial state in a dense set with estimates for every global optimizer on every bounded initial ball. The observation constant is uniform on each ball. The steady label in (1.9) may depend on the optimizer and the horizon.
- Theorem 2.3 on pp. 5–6 gives equivalent cost tests. For each candidate integer k, (2.1) tests controlled arcs of duration at most 4k². The two minimizations in Construction 2.2 have prescribed envelopes for the increments about each steady input. Appendix B supplies constants and an error bound for truncating the two ends. These tests still involve infinite-dimensional inputs, the existence of an integer k and exact cost comparisons.
- Theorems 1.3 and 2.4 on pp. 3 and 6 classify a prescribed initial state under condition (I), equivalently under Theorem 2.3(1). For a fixed bounded start $x$, the excess $V_T(x)-mT$ tends to $A_x$. A common minimizer of $I_{k,R}(x,\cdot)+g$ and $F_k-g$ gives exponential selection. If the two minimizing sets are disjoint, $V_T(x)-mT-A_x=\Theta_x(1/T)$, and rescaled interior limits move along a single component. Corollary 10.5 gives the order of the quantifiers for separated visits. Corollary 11.1 describes the obstruction if the first test fails.
- Sections 4–7 derive the cost inequality from the fixed-window observations. Section 8 derives the structure of the steady set and the restriction on imaginary eigenvalues. Sections 9–11 prove the free-end normalization and matching statements. Appendix A gives the continuation arguments.

This is a characterization of uniform exponential selection for arbitrary steady sets. The classification at a prescribed initial state has a separate hypothesis. The paper leaves open the full classification outside that hypothesis, realization of the positive-dimensional mismatch case by specific data, and realization of every tied common label.

## Rebuild and compare

The modular source consists of `main.tex` and the files in `sections/`. The bibliography is included. `Selection.tex` contains the whole article and compiles on its own with pdfLaTeX. Edit the modular source if you plan to regenerate both forms.

The reference build used pdfTeX 1.40.28 from TeX Live 2025 (Debian), LaTeX2e 2025-11-01 and Latin Modern. Required packages include geometry, the AMS packages, color, hyperref and bookmark. A POSIX shell with awk, cmp, grep, mktemp and standard file utilities suffices for the script. The checksum command below uses GNU coreutils.

```sh
sha256sum -c SHA256SUMS
sh build.sh --check
```

The script builds both source forms in separate temporary directories with shell escape disabled, a fixed UTC epoch and fresh directories for HOME, TEXMFHOME, TEXMFCONFIG, TEXMFVAR and TEXMFCACHE. It runs three passes per form, checks the final logs and compares both PDFs. With `--check` it also compares the results with the supplied files without replacing them. TeX or font version changes may affect the bytes. To generate new copies of `main.pdf` and `Selection.tex` after editing, run `sh build.sh`. The supplied checksums describe the original package.

The two builds and integrity checks verify document reproduction. The mathematical conclusions rest on the proofs in the article. Source attribution and the AI-use statement appear on p. 38.

## Relation to the earlier preprint

This manuscript follows [*Global selection and switching times for semilinear heat control with several steady optima*](https://github.com/h-lu/semilinear-heat-multiple-steady-optima/blob/79be55566faae59d772fb024c62332b99dce821c/Turnpike.pdf), cited as reference [5]. The earlier work includes discrete switching and periodic operation; the present work proves a rigidity and classification result allowing general steady-optimum sets, under the stated observation hypotheses. The article includes its own mathematical arguments. Neither paper is represented here as journal-published.
