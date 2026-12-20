# A fixed-length obstruction to the R21 comparison

Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID](https://orcid.org/0009-0006-8168-9648) · 17 December 2026

[Paper](paper/R21.pdf) · [TeX](paper/R21.tex) · [Lean conclusion](lean/Reduction.lean) · [Finite checks](checks.py)

## What the proof establishes

For every fixed k ≥ 17 and positive real C, eventually **C r₃(N) < rₖ(N)**. Here rₖ(N) is the largest size of a subset of 1 through N without a nonconstant k-term arithmetic progression. The single choice k = 17 disproves [premise H2 of reduction R21](https://github.com/lefttosolve2/open-math-agents/blob/bbb6516520f25cab040f7d79443838f3ec29202c/reductions/Erdos142.erdos_142.variants.lower.R21.lean). The threshold and constant in that premise may each depend on k.

[Scales.lean](lean/Scales.lean) proves a common threshold for every k ≥ 17. For any s < 1/4 and A > 0 the factor exp(A (log N)^s) eventually works.

**Boundary.** The conditional implication in R21 can remain valid. The premise fails. This calculation leaves 4 ≤ k ≤ 16, the endpoint exponent 1/4 and the complete [Erdős problem 142](https://www.erdosproblems.com/142) open here. It combines existing inputs and asserts no priority.

## Source pins and replay

Run `python -B r21-separation/checks.py` from the repository root. It compares four definition digests with the recorded [Formal Conjectures source](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean), tests the text of H2 and its extremum alias, and rejects four changed quantifiers or types. The 69,615 finite cases compare two progression searches on every subset for lengths 0 to 11 and progression sizes 2 to 18. A separate test covers 222 fifth-power boundaries.

The optional `--external ROTH RANKIN FC142 R21` arguments denote the [roth-subquarter checkout](https://github.com/c0ldzy17/roth-subquarter/tree/cc026e0360d8784eb2946418d7cdb51074fe3eab) with its pinned Mathlib dependency, the [Atlas input](https://github.com/0thernes/erdos-142-atlas/blob/c13f223ade5830f77e2cb8282fd1bf6fcb3bc5b5/lab/subquarter_bridges/RankinK17Ghost16.lean) in a Git checkout, the archived Formal Conjectures 142.lean file and the R21 source linked above. The script checks these external sources only when supplied. Use LF checkouts.

The Lean argument requires **Lean 4.34.1** and [Mathlib d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612). Build R3.CheckedQuarter in that environment. Add the fresh output directory to LEAN_PATH, compile RankinK17Ghost16 there and then compile [Interface](lean/Interface.lean), [Extremum](lean/Extremum.lean), [Separation](lean/Separation.lean), [Reduction](lean/Reduction.lean) and [Scales](lean/Scales.lean) in that order. Inspect the printed dependencies, including R21.not_H2, R21.separation and R21.scales. This step requires the external proofs and is separate from the offline tests.

[Return to the archive guide](../README.md)
