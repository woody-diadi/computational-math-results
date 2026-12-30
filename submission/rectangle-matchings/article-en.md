---
title: "Extremal matchings on odd-by-even rectangles with one diagonal direction"
author: "John DI (research direction and organization)"
---

## Abstract

For a labelled \(a\times b\) rectangular board, allow horizontal, vertical and down-right diagonal dominoes only. If \(a=2m+1\le b\), \(b\) is even, and \(s=(b-a+1)/2\), we determine the minimum number of straight dominoes and the number of matchings attaining it. In particular a \(5\times8\) board needs six straight dominoes, and has exactly 36 minimizers. This note isolates one parity family; the companion archive treats all rectangles.

## Theorem

Put \(e=m\bmod 2\). The minimum is \(2m+s+e\), and the number of labelled minimizers is
\[
(m!)^2(m+1)^{s+e}.
\]
The case \(a=1\) has a unique matching of \(b/2\) straight dominoes.

## Proof

Order the diagonals by the integer difference \(c-r\), where \(r,c\) are zero-based row and column indices. Their lengths are
\[
1,2,\ldots,a-1,\underbrace{a,\ldots,a}_{2s},a-1,\ldots,2,1.
\]
Diagonal tiles lie on one path; each straight tile crosses exactly one interface between successive paths. At each interface the number of crossing tiles has the parity of the preceding cumulative cell count. Thus a lower bound is the number of odd cumulative counts. Any perfect matching meeting this bound has exactly one crossing at each odd interface and none at the others.

For the rising or falling ramp, the accumulated count \(j(j+1)/2\) is odd precisely when \(j\equiv1,2\pmod4\). Consequently ordinary odd interfaces occur in pairs: a path of length \(2h\) with odd neighbours of lengths \(2h-1\) and \(2h+1\), for \(h=1,3,5,\ldots\). Call this a triple. Within the central path the two holes \(i<k\), indexed from zero, permit a unique diagonal completion exactly when \(i\) is even and \(k\) is odd. There are \(h(h+1)/2\) choices. Either assignment of the two holes to the two boundaries is possible. On a neighbouring odd path the hole must have even index for the residual path to be tiled diagonally; a central hole with index \(v\) has the possible neighbour indices \(v-1,v\) on the shorter path and \(v,v+1\) on the longer path, ignoring indices outside the paths. In each case exactly one candidate is even and valid. Hence a triple has exactly \(h(h+1)\) matchings, all using two straight tiles.

The plateau consists of \(2s\) odd paths. If \(m\) is even, the cumulative parity immediately before this block is even, since the preceding ramp has \(m(2m+1)\) cells. There are \(m/2\) disjoint ordinary triples on each end and \(s\) pairs of odd paths in the plateau, each with one crossing. In an adjacent plateau pair, both holes must be even; for either choice \(v\in\{0,2,\ldots,2m\}\), only the straight edge to the same index on the next path has even endpoints (the other candidate has index \(v-1\)). Thus every pair has \(m+1\) completions. The product of the triple factors for \(h=1,3,\ldots,m-1\) is \(m!\). The crossing count and number are \(2m+s\) and \((m!)^2(m+1)^s\).

If \(m\) is odd, the ramp parity is odd at each plateau boundary. There are \((m-1)/2\) ordinary triples on each end, plus one triple at each of the two boundaries (lengths \(2m-1,2m,2m+1\)). The remaining \(2s-2\) plateau paths form \(s-1\) odd pairs. The ordinary triple product at each end is \((m-1)!\), while the boundary triple each contributes \(m(m+1)\). The crossing count is \(2(m-1)+4+(s-1)=2m+s+1\); the count is
\[
((m-1)!)^2[m(m+1)]^2(m+1)^{s-1}
=(m!)^2(m+1)^{s+1}.
\]
The constructions attain the parity lower bound, and attaining it forces precisely these independent components. This proves both formulas.

For \(a=5,b=8\) the paths have odd cumulative counts \(1,3,15,25,37,39\). The two end triples contribute \(2\cdot2\), the two plateau pairs \(3\cdot3\), so the number is \(36\). One explicit optimal board (identical letters form a tile; uppercase denotes straight) is:

~~~
A A B B a C C D
b c d e f a g D
E b c d e f h g
E i j k l m n h
F F i j k l m n
~~~

The count is for labelled cells, not modulo board symmetries. Allowing the other slant changes the problem.

## Sources and verification

The square model appears in Dawid Ryłko's OEIS A403080, <https://oeis.org/A403080>; the independent rectangle research source is preserved in the companion package. The latter includes a finite exact grid-frontier checker; finite computations are checks, not the proof above. The full arbitrary-size rectangular extremal theorem, including the matrix and scalar generating-function count, is independently kernel-checked in the companion Lean 4.19 project, on actual labelled matchings. No first-priority claim or peer-review claim is made. John DI: research direction and organization; AI-assisted mathematical derivation and drafting. The project used the GPT-6 Astra, GPT-6.2 Astra, and GPT-6.3 Astra model families over its stages, with Dot review. Model identity is not attributed to this specific proof without traceable records. No external peer review is claimed.
