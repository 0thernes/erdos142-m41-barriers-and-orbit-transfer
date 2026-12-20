# Erdős 142 · Interval bounds and the two outstanding limits

**17 December 2026.** The packing theorem for triples is unconditional. The two requested extremal limits remain open.

[Packing PDF](paper/Packing.pdf) · [TeX](paper/Packing.tex) · [Transfer PDF](paper/Transfer.pdf) · [TeX](paper/Transfer.tex) · [Replay](../README.md)

## Interval geometry

For all positive $n$, $r_3(17n+17)\le17r_3(n)$. For every $m\ge136$ the stronger general comparison is $r_3(m(n+1)+1)\le m r_3(n)$. In particular,

$$r_3(n^2)\le \min\{(n-1)r_3(n),n r_3(n-1)\}\qquad(n\ge137).$$

The proof selects points at distance at least $n$ until no point remains. Each deletion costs at most $r_3(n)$. The first 18 selected points would need span at least $17n+17$ because their residual gaps cannot have two adjoining blocks of equal length and sum. The corresponding notion of a double arithmetic progression is discussed by [Brown, Jungić and Poelstra](https://arxiv.org/abs/1304.1829). The Lean kernel checks both the finite obstruction and coverage of the search. The [independent enumeration](scripts/span.py) visits all 397,212 admissible prefixes of the residual search with last value at most 16. None reach 18 points. It also tests the 816 triples of the matching witness symbolically for all integer spacings at least 18. See [the finite proof](lean/Rank17.lean), [the deletion argument](lean/Packing.lean) and [the general packing and sharpness results](lean/SquareBound.lean).

## What remains

With $G(n)=\log(n/r_k(n))$, $f=G+d\log\log n-B$, $d\ge0$, assume eventual growth $f(n)\ge c(\log n)^a$ for positive $a,c$. For triples this follows externally from [Kelley and Meka](https://arxiv.org/abs/2302.05537).

1. The arithmetic mean $M_f$ of $f(n^4)-f(n^2)^2/f(n)$ is still unknown. Theorem 3 checks a weighted sum of these actual means with an error uniform in the number of squarings. Its weights can conceal large individual means.
2. Given $M_f\to0$, the cube test reduces in Lean to ordinary convergence of $f(X_{i+1})/f(X_i)$ on $X_i=2^{3^i}$. That one limit would imply convergence on all integers. The ordinary limit along that one sequence remains unproved.
3. The interval product rules out the old staircase. Two further integer examples obey block and padded product bounds while separating the tests. They first differ from the actual triple maxima at length seven. The packing result gives a positive lower bound on the square increment. This lower bound tends to zero.

Sections 4 and 5 of the analysis give manuscript proofs. They show how one-sided boundedness of the signed mean would suffice for the same transfer, why failure of square ratio convergence implies arbitrarily large signed excursions, and how affine drift $M_G(N)=-D_0\log\log N+L+o(1)$ would uniquely identify both correction parameters. The algebraic shift identity has a Lean proof. The affine drift is an outstanding target.

## Verification

The [replay guide](../README.md) separates the two-module standard library check from the 30-module Mathlib development. [Drift](paper/Drift.tex) and [Models](paper/Models.tex) are inputs to the analysis. The earlier [word enumeration](scripts/words.py) and [increment search](scripts/increments.py) remain available as exploratory calculations.
