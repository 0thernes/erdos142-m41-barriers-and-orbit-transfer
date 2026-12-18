# Erdős Problem #142 — M41 Structural Barriers, R21 Disproof, and Interval Orbit-Transfer Packing

**Author:** Alexander Stephen Donahue ([ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648), Independent Researcher, Spokane, WA, USA)
**Date:** 17–18 December 2026
**License:** Apache-2.0

Public archival release of three December 17, 2026 Erdős #142 structural-barrier and interval-packing packages (37 Lean 4 source modules, 3 compiled working papers with full LaTeX sources, and standalone Python scripts):

## 1. `orbit-transfer/` — Unconditional Interval Packing & Orbit-Transfer Analysis
- **Unconditional Lean 4 theorem (`30` Lean modules, strictly `[propext, Classical.choice, Quot.sound]`):**
  - For every positive integer $n$, $r_3(17n + 17) \le 17 r_3(n)$.
  - For every $m \ge 136$, $r_3(m(n+1)+1) \le m r_3(n)$.
  - In particular, $r_3(n^2) \le \min\{(n-1) r_3(n),\, n r_3(n-1)\}$ for all $n \ge 137$.
- **Papers:** `orbit-transfer/paper/Packing.pdf` (3 pp.) & `orbit-transfer/paper/Transfer.pdf` (7 pp.) + full LaTeX sources (`Packing.tex`, `Transfer.tex`, `Drift.tex`, `Models.tex`).
- **Honest boundary:** The packing theorem for triples is unconditional; the two requested extremal limits on the arithmetic mean $M_f$ and cube sequence $X_i = 2^{3^i}$ remain open.

## 2. `r21-separation/` — Fixed-Length Obstruction to Open-Math-Agents Reduction R21
- **Main Lean 4 theorem (`5` modules: `Extremum.lean`, `Interface.lean`, `Reduction.lean`, `Scales.lean`, `Separation.lean`):**
  - For every fixed $k \ge 17$ and $C > 0$, eventually $C r_3(N) < r_k(N)$ (and uniformly with factor $\exp(A(\log N)^s)$ for any $s < 1/4$), disproving premise H2 of Open-Math-Agents reduction `R21`.
- **Paper:** `r21-separation/paper/R21.pdf` (3 pp.) + `R21.tex`.
- **Honest boundary:** Modular on upstream Lean 4.34.1 + Mathlib `d13f23b723b8` + `c0ldzy17/roth-subquarter` (`CheckedQuarter.lean`) + `0thernes/erdos-142-atlas` (`RankinK17Ghost16.lean`); leaves $4 \le k \le 16$, endpoint $s = 1/4$, and full Erdős #142 open.

## 3. `raw-count-17/` — Refutation of Regular Variation for Raw `r_3(N)`
- **Lean 4 modules:** `raw-count-17/lean/RawCount.lean` (`refute_raw : ¬ Erdos142_regularly_varying`) and `CountDoubling.lean`.
- **Honest boundary:** Modular on upstream `GrokChallenges` interface definitions.

## AI-Assistance Disclosure

Prepared with AI assistance under human direction, mathematical auditing, and cryptographic checksum sealing by Alexander Stephen Donahue.
