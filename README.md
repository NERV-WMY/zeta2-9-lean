# Irrationality of ζ₂(9) in Lean

*WMY's research note*

A Lean 4 proof that the 2-adic zeta value at nine on the trivial Kubota–Leopoldt branch is irrational.

$$
\zeta_2(9)=L_2(9,\mathbf{1})\in\mathbb{Q}_2\setminus\mathbb{Q}.
$$

The main theorem [`DyadicNine.zetaTwoNine_irrational`](DyadicNine.lean#L19) has no additional hypotheses. The same file proves an [equivalent statement using Bernoulli numbers](DyadicNine.lean#L36).

## Build

Install [Lean through elan](https://lean-lang.org/install/) and run

```sh
lake exe cache get
lake build DyadicNine
python3 scripts/verify.py
```

The project pins Lean **4.36.0** and its dependencies.

## Proof

Assuming rationality, the proof constructs a nonzero rational determinant from two cusp expansions and nine solutions of a differential equation. Bounds at 2, at the odd primes, and at infinity contradict the product formula.

Appendix B of the [paper](docs/DYADIC_NINE.pdf) explains the Lean argument. The [TeX source](docs/DYADIC_NINE.tex) is included.

## Verification and credit

The [verification record](verification/STATUS.md) covers the build, kernel replay, and axiom checks. The main theorem uses only `propext`, `Classical.choice`, and `Quot.sound`.

Formalized in Lean with Mathlib and OpenAI Codex assistance.
