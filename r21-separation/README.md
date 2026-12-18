# A fixed-length obstruction to the R21 comparison

Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID](https://orcid.org/0009-0006-8168-9648) · 17 December 2026

[Three-page working paper](R21.pdf) · [LaTeX](R21.tex) · [Lean conclusion](Reduction.lean) · [Clean build](clean.json) · [Base build](build-base.json) · [Independent tests](checks.json) · [R8, R20 and R21](archived locally) · [Discovery records](archived locally)

## What the proof establishes

For every fixed k ≥ 17 and positive real C, eventually **C r₃(N) < rₖ(N)**. Here rₖ(N) is the largest size of a subset of 1 through N without a nonconstant k-term arithmetic progression. The single choice k = 17 disproves [premise H2 of reduction R21](https://github.com/lefttosolve2/open-math-agents/blob/bbb6516520f25cab040f7d79443838f3ec29202c/reductions/Erdos142.erdos_142.variants.lower.R21.lean). The threshold and constant in that premise may each depend on k.

[Scales.lean](Scales.lean) proves a common threshold for every k ≥ 17. For any s < 1/4 and A > 0 the factor exp(A (log N)^s) eventually works. See the [compiler receipt](kernel.json).

**Boundary.** The conditional implication in R21 can remain valid. The premise fails. This calculation leaves 4 ≤ k ≤ 16, the endpoint exponent 1/4 and the complete [Erdős problem 142](https://www.erdosproblems.com/142) open here. It combines existing inputs and asserts no priority. This local working paper has no new public release or identifier.

## Why the older argument needed care

The [historical review](archived locally) correctly describes a sufficient large length, then also asserts failure at every k ≥ 4. Its comparison of exponents 1/12 and 1/ceil(log₂ k) only gives strict separation by that argument when ceil(log₂ k) > 12. A single sufficient k is enough for the negation. The simple finite witness r₄(3) = 3 > 2 = r₃(3) addresses R8 and R20. It says nothing by itself about eventual domination with an arbitrary factor.

## Proof and verification

1. [Extremum.lean](Extremum.lean) identifies the mask maximum on zero-based indices with the Formal Conjectures supremum over subsets of 1 through N for every k ≥ 2. See [four original definitions](../07_Asymptotics_Orders_and_Bounds/06_Cyclic_AP_Free_and_Certificates/Z_tmp_erdos-fixed-index-dec01/FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean), [problem 142](archived locally) and the [Apache License 2.0](archived locally). The definitions are copied under attribution. Their source is [pinned here](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean).
2. [Separation.lean](Separation.lean) relates the three-term maximum to Mathlib's Roth number. It bounds the [Atlas length-seventeen cost](https://github.com/0thernes/erdos-142-atlas/blob/c13f223ade5830f77e2cb8282fd1bf6fcb3bc5b5/lab/subquarter_bridges/RankinK17Ghost16.lean) by exp(79 (log N)^(1/5)). The [subquarter theorem](https://github.com/c0ldzy17/roth-subquarter/blob/cc026e0360d8784eb2946418d7cdb51074fe3eab/R3/CheckedQuarter.lean) at exponent 6/25 gives strict separation.
3. [Reduction.lean](Reduction.lean) restates H2 over that extremum with its real constant and eventual quantifier. The [log](Reduction.log) reports only propext, Classical.choice and Quot.sound. No OMA proof is imported.
4. [checks.py](checks.py) compares 69,615 masks and lengths by two independent progression tests, checks 222 integer scale boundaries, compares the four definition excerpts with their recorded hashes and tests the quantifiers against four altered statements. The finite checks are separate from the asymptotic argument.
5. The [clean build](clean.json) began with an empty directory. All five modules compiled under warnings-as-errors and reproduced the previous object bytes. The compiler evaluation threshold was set to 17,000 for the explicit exponent 7⁵ = 16,807. [Clean replay log](clean-logs/kernel.log). [LeanChecker replay](kernel.json) checked all five local modules against their imports. It reused the cached dependencies. The upper-bound sources match the local December 15 receipt. This pass does not rebuild all Mathlib or all 221 upstream modules. The Atlas file is compiled unchanged with the upper-bound project's Lean 4.34.1 and Mathlib revision d13f23b723b8.

## Reproduce on L

Run from this directory in PowerShell with the existing pinned toolchain and dependency checkout. The first command verifies sources and regenerates the finite evidence. The second builds all five modules in an empty local directory, checks their declarations and compares object hashes. The third checks the retained object files. The last command typesets the paper.

~~~powershell
py -3.12 -B -X utf8 checks.py
py -3.12 -B -X utf8 clean.py
py -3.12 -B -X utf8 replay.py --kernel
tectonic --keep-logs R21.tex
~~~

[Return to the workspace guide](archived locally) · [Paper layout and link check](paper-check.json)
