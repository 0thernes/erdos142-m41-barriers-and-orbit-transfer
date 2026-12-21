# Erdős #142 · Interval packing, separation and raw counts

Alexander Stephen Donahue · [ORCID](https://orcid.org/0009-0006-8168-9648) · [Apache 2.0](LICENSE) · [Citation](CITATION.cff)

Let $r_k(N)$ denote the largest size of a subset of $[0,N)$ containing no nonconstant arithmetic progression of length $k$. Translating the interval by one leaves the maximum unchanged. The [fixed-length asymptotic problem](https://www.erdosproblems.com/142) remains open.

| Study | Exact conclusion and scope | Evidence |
|---|---|---|
| [Interval packing](orbit-transfer/README.md) | For $n>0$, $r_3(17n+17)\le17r_3(n)$. For $m\ge136$, $r_3(m(n+1)+1)\le m r_3(n)$. In particular $r_3(n^2)\le\min((n-1)r_3(n),n r_3(n-1))$ for $n\ge137$. | [Packing paper](orbit-transfer/paper/Packing.pdf) · [Lean](orbit-transfer/lean/SquareBound.lean) |
| [Orbit transfer](orbit-transfer/README.md) | The transfer criteria have explicit hypotheses. The signed mean and the limit along $2^{3^i}$ remain unresolved in this study. | [Analysis](orbit-transfer/paper/Transfer.pdf) · [Lean](orbit-transfer/lean/Transfer.lean) |
| [Fixed-length separation](r21-separation/README.md) | For each $C>0$ and $k\ge17$, eventually $C r_3(N)< r_k(N)$. This refutes premise H2 in R21. The implication with H2 assumed is a separate statement. | [Paper](r21-separation/paper/R21.pdf) · [Lean](r21-separation/lean/Reduction.lean) |
| [Raw counts](raw-count-17/lean/CountDoubling.lean) | Arbitrarily large positive $n$ satisfy $5 r_3(2n)\ge7 r_3(n)$. This excludes a doubling limit of one for the raw count. | [Interface adapter](raw-count-17/lean/RawCount.lean) |

## What the checks establish

Run the following from a full Git checkout with Python 3.12 and Git. All three commands work offline.

~~~sh
python -B verify.py
python -B r21-separation/checks.py
python -B orbit-transfer/scripts/span.py
~~~

The [inventory check](verify.py) verifies the SHA-256 entry of every tracked file except the manifest itself, rejects missing records and checks local Markdown paths. Five negative tests exercise the Lean dependency parser. The source scan is a conservative text filter. The finite checks cover the 17-gap obstruction, its spacing witness, small progression tests and the stated comparison in R21. A digest establishes identity relative to a revision. When citing a result, record the commit and declaration along with the paper.

### Lean coverage

Install Lean 4.35.0 with elan. The [replay driver](replay.py) builds in an empty temporary directory, treats warnings as errors, checks every requested dependency report and runs leanchecker on each built module. The allowed dependencies are propext, Classical.choice and Quot.sound.

~~~sh
elan toolchain install leanprover/lean4:v4.35.0
python -B replay.py
~~~

| Mode | Modules and required inputs |
|---|---|
| Default and [CI](.github/workflows/ci.yml) | Two modules using Std, [Rank17](orbit-transfer/lean/Rank17.lean) and [CountDoubling](raw-count-17/lean/CountDoubling.lean). Seven reports. |
| Optional full orbit replay | Run `python -B replay.py --mathlib /path/to/mathlib4` with a clean, built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). Compiles the 30 orbit modules plus CountDoubling and checks 74 reports. The installed Mathlib build and its packages are trusted inputs. |
| R21 | Five modules with a separate Lean 4.34.1 dependency stack. See [source pins and build order](r21-separation/README.md). |
| Raw count adapter | One additional file imports GrokChallenges. It identifies the indexed maximum with the interval extremum and applies the obstruction to the specific archived predicate. This adapter is outside the Std replay. |

The raw-count statement uses a ratio tending to **one** under doubling. Standard regular variation of index one would instead give a ratio tending to **two**. The displayed obstruction is compatible with that second limit. No conclusion about slow variation of $r_3(N)/N$ follows from it.

## Which version to use

Use **v1.0.1** for reproduction. It repairs the R21 checker’s source paths, removes its dependency on unpublished local records, and adds the two-module Lean replay and three manuscript builds described above. The Lean sources, TeX sources and paper PDFs are unchanged from [v1.0.0](https://github.com/0thernes/erdos142-m41-barriers-and-orbit-transfer/releases/tag/v1.0.0).

The earlier overview overstated the doubling obstruction. When citing it, specify the raw count and the excluded limit of one. The checksums in the source tree cover the tracked files. The release attachment `SHA256SUMS` covers just the three downloadable PDFs.

## Papers and provenance

Run `tectonic Packing.tex` and `tectonic Transfer.tex` from [the orbit paper directory](orbit-transfer/paper/Packing.tex), keeping the two included files alongside Transfer.tex. Run `tectonic R21.tex` from [the R21 paper directory](r21-separation/paper/R21.tex). Typesetting checks establish that the manuscript builds. They do not certify its mathematical arguments.

The [original archive](https://github.com/0thernes/erdos142-m41-barriers-and-orbit-transfer/tree/2633df37006e50ab23af001421b7c08c4504fcba) preserves the December 2026 sources. The present revision corrects the reproduction instructions and adds portable checks. The work used AI assistance under the author's direction. No independent peer review or priority determination is claimed.
