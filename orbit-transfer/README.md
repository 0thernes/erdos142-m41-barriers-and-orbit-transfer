# Erdős 142 · Interval bounds and the two outstanding limits

**17 December 2026.** The packing theorem for triples is unconditional. The two requested extremal limits remain open.

[Three-page packing paper](archived locally) · [Seven-page analysis](archived locally) · [Proofs and reproduction](archived locally) · [Combined ZIP](archived locally)

## Interval geometry

For all positive $n$, $r_3(17n+17)\le17r_3(n)$. For every $m\ge136$ the stronger general comparison is $r_3(m(n+1)+1)\le m r_3(n)$. In particular,

$$r_3(n^2)\le \min\{(n-1)r_3(n),n r_3(n-1)\}\qquad(n\ge137).$$

The proof selects points at distance at least $n$ until no point remains. Each deletion costs at most $r_3(n)$. The first 18 selected points would need span at least $17n+17$ because their residual gaps cannot have two adjoining blocks of equal length and sum. The corresponding notion of a double arithmetic progression is discussed by [Brown, Jungić and Poelstra](https://arxiv.org/abs/1304.1829). The Lean kernel checks both the finite obstruction and coverage of the search. The [independent enumeration](gaps.log) checked 1,576 prefixes with pruning and 397,212 without it. Both gave zero terminal prefixes. All 816 triples of the sharp spacing witness passed.

## What remains

With $G(n)=\log(n/r_k(n))$, $f=G+d\log\log n-B$, $d\ge0$, assume eventual growth $f(n)\ge c(\log n)^a$ for positive $a,c$. For triples this follows externally from [Kelley and Meka](https://arxiv.org/abs/2302.05537).

1. The arithmetic mean $M_f$ of $f(n^4)-f(n^2)^2/f(n)$ is still unknown. Theorem 3 checks a weighted sum of these actual means with an error uniform in the number of squarings. Its weights can conceal large individual means.
2. Given $M_f\to0$, the cube test reduces in Lean to ordinary convergence of $f(X_{i+1})/f(X_i)$ on $X_i=2^{3^i}$. That one limit would imply convergence on all integers. The ordinary limit along that one sequence remains unproved.
3. The interval product rules out the old staircase. Two further integer examples obey block and padded product bounds while separating the tests. They first differ from the actual triple maxima at length seven. The packing result gives a positive lower bound on the square increment. This lower bound tends to zero.

Sections 4 and 5 of the analysis give manuscript proofs. They show how one-sided boundedness of the signed mean would suffice for the same transfer, why failure of square ratio convergence implies arbitrarily large signed excursions, and how affine drift $M_G(N)=-D_0\log\log N+L+o(1)$ would uniquely identify both correction parameters. The algebraic shift identity has a Lean proof. The affine drift is an outstanding target.

## Replay evidence

[Main clean replay](fresh-replay.log) checked 27 modules and 57 dependency reports. [Supplement clean replay](packing-replay.log) checked four modules and 14 reports. One shared module has two reports, giving 30 distinct modules and 69 reports. [Source and object hashes](validated.json) cover the two builds. The only permitted dependencies were propext, Classical.choice and Quot.sound. The finite search itself reports only propext.

[Exact controls](controls.log) · [44-file package and PDF hashes](package.json) · [Source pins](pins.log) · [Packing pages](packing-pages.png) · [Analysis pages](final-pages.png)

This local package includes all 20 support modules at the original Dossier revision. It requires a compatible installed Lean and built Mathlib. Both PDF builds used cached resources. Fontconfig warned about its default configuration. All ten pages rendered and passed text extraction. No new public release or priority claim is made.
