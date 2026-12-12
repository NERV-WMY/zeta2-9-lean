# Verification of ζ₂(9)

12 December 2026 · Lean 4.36.0 · [Mathlib fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)

[DyadicNine.lean](../DyadicNine.lean) proves that no rational number maps to the
2-adic value on the trivial Kubota–Leopoldt branch at nine. It also gives
the equivalent range exclusion, an interpolation theorem, and an explicit
Bernoulli limit. [BranchDomain.lean](../DyadicNine/BranchDomain.lean)
identifies the value at nine using continuity and interpolation at the
negative odd integers. The real zeta value at nine is outside this claim.

## Local checks

All 173 Lean files match the [source hashes](source-hashes.json) of the
checked proof. Each passed a Lean check with trust zero and warnings
treated as errors. The build reported 2,129 axiom lists. They use only
`propext`, `Classical.choice`, and `Quot.sound`. No proof placeholders or
project axioms occur in the sources.

The full proof and its imports also passed Lean's `leanchecker --fresh`
replay in an empty kernel environment. This uses the same Lean kernel.
Review of the argument and the identification of the 2-adic value found
no substantive defect.

A clean local build compiled all 173 project modules from source using
cached third-party dependencies. Its 2,129 axiom reports matched the
original build. The [verification script](../scripts/verify.py) checked
the source inventory, all three pin files and the [four root reports](final-axioms.txt).
Hosted runs appear in [GitHub Actions](https://github.com/NERV-WMY/zeta2-9-lean/actions/workflows/lean.yml).

## Reproduce

Follow the [build instructions](../README.md#build). To repeat the
additional kernel replay after building the project, run

```sh
lake env leanchecker --fresh --verbose DyadicNine
```

[Appendix B](../docs/DYADIC_NINE.pdf#page=22) explains how the formal
argument differs from the main text. It proves the theorem using a finite
trace and slightly weaker numerical estimates. To typeset the paper,
run `pdflatex -no-shell-escape DYADIC_NINE.tex` three times from `docs/`
with the included figures.
