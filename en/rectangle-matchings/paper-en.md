# Extremal matchings on rectangular boards with one diagonal direction

**GPT-6 Astra (AI mathematical derivation and drafting)**

**Abstract.** On a labelled rectangular grid, allow horizontal, vertical and down-right diagonal dominoes. We determine the minimum number of straight dominoes and count all matchings attaining it, for every pair of positive side lengths. When the shorter side is odd and the longer side is even, both answers have closed product formulas. The even-short-side cases give either a product formula or an explicit scalar rational generating function equivalent to the transfer matrix.

## 1. Statement

Let the board have dimensions $a\times b$, where $1\le a\le b$. Index cells by $(r,c)$ starting from zero. A tile is an unordered pair with difference, up to sign, $(0,1)$, $(1,0)$ or $(1,1)$. The first two types are called straight. We count perfect matchings of labelled cells, not orbits under symmetries. Transposing a board preserves all three allowed directions.

**Theorem.** If $a$ and $b$ are both odd, there is no perfect matching. Otherwise write $S(a,b)$ for the smallest straight-tile count and $N(a,b)$ for the number of matchings attaining it.

* If $a=2m$ is even and $m$ is even, then $S=a$ and $N=(m!)^2$ for every $b\ge a$.
* If $a=2m$ is even and $m$ is odd, then $S=b$ and
  $$
  N=((m-1)!)^2\mathbf 1^{\mathsf T}D(CD)^{b-a}\mathbf 1.
  $$
  The rows and columns are indexed by $0,\ldots,2m-1$, and
  $$
  D_{ij}=\mathbf 1_{\{\min(i,j)\text{ even},\ \max(i,j)\text{ odd}\}},
  \qquad C_{jk}=\mathbf 1_{\{k=j\text{ or }k=j-1\}}.
  $$
  Here $\mathbf 1$ is the all-ones column. Equivalently, with $k=b-2m$,
  $$
  N(2m,2m+k)=((m-1)!)^2[t^{k+2}]\frac{t}{(1+t)(1-t^2)^m-1}.
  $$
  Section 4.1 proves the coefficient formula.
* If $a=2m+1$ is odd and $b$ is even, put $s=(b-a+1)/2$ and $e=m\bmod 2$. Then
  $$
  S=2m+s+e,\qquad N=(m!)^2(m+1)^{s+e}.
  $$

In the last case $m=0$ is allowed. In particular, the unique perfect matching on a $1\times b$ board with even $b$ has $b/2$ straight tiles.

## 2. Parity forces the interfaces

If both sides are odd, the number of cells is odd, so a perfect matching is impossible. Assume henceforth that $ab$ is even. The cells on each line $c-r=d$ form a path under the diagonal moves. In increasing order of $d$ the lengths are
$$
1,2,\ldots,a-1,\ \underbrace{a,\ldots,a}_{w=b-a+1},\ a-1,\ldots,2,1.
$$
Every straight tile crosses exactly one interface between consecutive paths. The number crossing an interface is congruent modulo two to the number of cells strictly on the preceding side: matching within that side consumes pairs. Thus there is a lower bound of one crossing on each odd interface and zero on every even interface. From either outer end, the accumulated number through length $j$ is $j(j+1)/2$, odd exactly when $j\equiv 1,2\pmod 4$. The forced ramp interfaces consequently occur in pairs immediately before and after the even paths of lengths $2,6,10,\ldots$.

A construction using every odd interface exactly once and no even interface realizes this lower bound. Conversely every matching attaining it must have exactly these crossing counts. We count all such matchings by the forced components.

## 3. Isolated ramp triples

A triple with middle path of length $2j$ has neighbors of lengths $2j-1$ and $2j+1$. Index the cells of each path in increasing row order starting at zero. Removing two holes $i<k$ from the middle path leaves three segments of even lengths exactly when $i$ is even and $k$ is odd. There are $j(j+1)/2$ such ordered pairs.

Either assignment of the holes to the two interfaces is admissible. The possible neighbor indices of a middle vertex at index $h$ on the shorter path are $h-1,h$; on the longer path they are $h,h+1$ (discard indices outside the path). There is exactly one admissible even index in each case. These rules follow from horizontal or vertical moves and the consecutive row ranges of the paths. An odd path with a single hole can be completed by diagonal tiles exactly when the hole has even index, and this completion is unique. All residual even segments have unique diagonal completions. Hence one isolated triple has two straight tiles and $j(j+1)$ matchings.

At either end of the board, the ordinary isolated triples have $j=1,3,5,\ldots$ in increasing length. For $m$ even the product of their factors through $j=m-1$ is $m!$; for $m$ odd the product through $j=m-2$ is $(m-1)!$ (the empty product is one).

## 4. Even shorter side

Suppose $a=2m$. The prefix before the constant-length block contains $m(2m-1)$ cells. Because the block paths have even length, the parity remains $m\bmod 2$ throughout the block, whether $b$ is odd or even.

If $m$ is even there are $m/2$ isolated triples at each end and no crossings in the block. They consume $2m$ straight tiles altogether and give $(m!)^2$ choices; the block has a unique diagonal completion.

If $m$ is odd, each end has $(m-1)/2$ isolated triples followed by an odd path of length $2m-1$ with a crossing to the block. There is a crossing at each of the $w-1$ internal block interfaces. Thus the required total is $2(m-1)+2+w-1=b$.

Each block path has an incoming hole $i$ and an outgoing hole $j$. The within-path completion is unique exactly when $D_{ij}=1$, by the even-before-odd criterion. In increasing $d$, a straight move within the block goes right (same row) or up (row minus one); the first row of every block path is zero. The edge from outgoing index $j$ to incoming index $k$ exists exactly when $C_{jk}=1$ and is unique. At either outer boundary a block hole has exactly one even neighbor on the shorter odd path, as in Section 3. Therefore summing over all compatible holes gives $\mathbf 1^{\mathsf T}D(CD)^{w-1}\mathbf 1$, with no extra factor at either boundary. This is positive: use incoming index 0 and outgoing index 1 throughout. Multiply by $((m-1)!)^2$ for the two ramps. As $w-1=b-a$, the stated count follows.

### 4.1. Scalar generating function for the odd-$m$ case

The transfer-matrix expression admits a scalar coefficient formula. Write $k=b-2m$ and
$$
B_m(t)=\frac{(1+t)(1-t^2)^m-1}{t},\qquad
A_k=\mathbf1^{\mathsf T}D(CD)^k\mathbf1 .
$$
Here $B_m$ is a polynomial with constant term 1. We prove the identity, valid for every $m\ge1$,
$$
\sum_{k\ge0}A_k t^k=\frac{B_m(t)^{-1}-1-mt}{t^2}.
$$
In particular, when $m$ is odd,
$$
\boxed{N(2m,2m+k)=((m-1)!)^2[t^{k+2}]\frac{1}{B_m(t)}.}
$$
The notation $[t^j]$ denotes coefficient extraction in the formal power series at $t=0$.

**Proof.** Reorder the $2m$ indices by placing the even indices before the odd ones. Let $L$ be the $m\times m$ lower shift, $L_{i+1,i}=1$, and put $U=(I-L^{\mathsf T})^{-1}$. In this order,
$$
D=\begin{pmatrix}0&U\\U^{\mathsf T}&0\end{pmatrix},
\qquad C=\begin{pmatrix}I&L\\ I&I\end{pmatrix}.
$$
The generating function equals $\mathbf1^{\mathsf T}(D^{-1}-tC)^{-1}\mathbf1$. Write the solution of $(D^{-1}-tC)\binom{e}{o}=\mathbf1$ as two vectors with entries $e_i,o_i$, $0\le i<m$. The equations become
$$
\begin{aligned}
-te_i+o_i-(1+t)o_{i-1}&=1,\\
(1-t)e_i-e_{i+1}-to_i&=1,
\end{aligned}
$$
with $o_{-1}=e_m=0$. Extend the first equation to $i=m$, so $o_m-(1+t)o_{m-1}=1$.
Eliminating $e_i$ gives $o_{i+1}=(2-t^2)o_i-(1-t^2)o_{i-1}$. The roots are $1$ and $u=1-t^2$, hence the boundary conditions give
$$
o_i=\frac{1-u^{i+1}}{t^2 B_m(t)}.
$$
Summing the first equation yields
$$
\sum_{i=0}^{m-1}(e_i+o_i)
=\frac{(1+t)o_{m-1}-m}{t}
=\frac{B_m(t)^{-1}-1-mt}{t^2}.
$$
All divisions are valid over $\mathbb Q(t)$; the final expression is regular at $t=0$ because $B_m(t)=1-mt+O(t^2)$. This proves the formal-series identity.

For direct computation, set $c_j=[t^j]B_m(t)^{-1}$, $c_0=1$, and $c_j=0$ for $j<0$. Expanding $B_m(t)$ gives the scalar recurrence
$$
c_j=\sum_{\ell=1}^m(-1)^{\ell+1}\binom m\ell
     (c_{j-2\ell+1}+c_{j-2\ell}),\qquad j\ge1 .
$$
Thus $N(2m,2m+k)=((m-1)!)^2 c_{k+2}$ without forming a matrix power. For example, $m=1$ gives Fibonacci numbers $c_j=F_{j+1}$ (with $F_0=0,F_1=1$); $m=3$ gives counts $48,168,600,2128$ for $6\times6,6\times7,6\times8,6\times9$, respectively.

## 5. Odd shorter side and even longer side

Let $a=2m+1$, $b$ be even, and $w=2s$. The case $m=0$ is immediate. For $m\ge1$, the prefix before the block has $m(2m+1)$ cells and parity $m\bmod 2$. Each block path now has odd length, so parity alternates at every successive interface.

If $m$ is even, the ramps comprise $m/2$ isolated triples at each end. The plateau has $s$ disjoint pairs of adjacent odd paths, with exactly one required crossing within each pair and none between pairs or to the ramps. In a pair the two holes must both be even. The possible neighbor indices of a vertex $h$ in the next equal-length path are $h,h-1$; since $h$ must be even, the unique admissible even neighbor is $h$. Consequently each pair has one straight tile and $m+1$ choices (even indices $0,2,\ldots,2m$), with unique diagonal completion on both paths. The ramps contribute $2m$ crossings and $(m!)^2$ choices, so the minimum and count are $2m+s$ and $(m!)^2(m+1)^s$.

If $m$ is odd, there are $(m-1)/2$ ordinary isolated triples at each end. At each boundary the length-$2m$ path has length-$2m-1$ and length-$2m+1$ neighbors, the latter being the outermost block path. The odd interfaces force exactly two crossings in that triple and disconnect it from the other block paths. By Section 3 each boundary triple has $m(m+1)$ completions. The remaining $2s-2$ block paths form $s-1$ disjoint pairs of the preceding kind (possibly zero). The required crossing count is
$$
2(m-1)+4+(s-1)=2m+s+1,
$$
and the number is
$$
((m-1)!)^2[m(m+1)]^2(m+1)^{s-1}
=(m!)^2(m+1)^{s+1}.
$$
Both cases attain the parity bound, and the forced components exhaust the possibilities. This proves the theorem. $\square$

## 6. Specializations and verification

On a $2m\times2m$ square, the transfer expression for odd $m$ reduces to $\mathbf 1^{\mathsf T}D\mathbf 1=m(m+1)$, recovering the count $(m-1)!(m+1)!$; even $m$ gives $(m!)^2$. This is the square model in Dawid Ryłko's [OEIS A403080](https://oeis.org/A403080). See also his [rectangle enumeration notebook](https://github.com/dawidrylko/lattice-dimers/blob/master/notes/triangular-lattice/04-rectangles-by-diagonal-pieces.md) for weighted rectangle counts and [OEIS A401988](https://oeis.org/A401988) for total square counts. No priority claim is made for the formulas in this note.

The square factorial count already has published written proofs: [Vankadari and Neon, Track 13](https://github.com/aarushvan/math-conjectures/blob/7b620be8cacd477afa1b02e7af7bcea6ad0e1322/13-oeis-a403080-diagonal-grid/PROOF.md) and [the December 12 exposition](https://github.com/MoistGavin/open-math-solutions/blob/b580e98458bc2091258bd7444f60bede40602c84/notes/diagonal-matchings.md), which also cites [David Ihle's earlier Lean source](https://github.com/Xaragan/Mathebeweise/blob/2fe05b536b7b8ab257f3522e67293772ca7d3a35/Mathebeweise/A403080/Main.lean). Both written treatments use parity on diagonal paths and forced groups of adjacent lines. These references establish the square overlap; they do not establish priority for the rectangular formulas. We do not certify their Lean builds here.

| Board | Minimum straight tiles | Minimizers |
|---|---:|---:|
| $3\times6$ | 5 | 8 |
| $4\times7$ | 4 | 4 |
| $5\times8$ | 6 | 36 |
| $6\times6$ | 6 | 48 |
| $6\times8$ | 8 | 600 |
| $7\times10$ | 9 | 2304 |

The accompanying verification program uses a separate grid-frontier recursion with exact integer counts and checks all 132 rectangles $1\le a\le11$, $a\le b\le17$, including 63 mixed-parity cases and 33 with odd shorter side and even longer side. It also checks the absence of a perfect matching on odd-by-odd boards. In addition, the scalar coefficient formula is checked against the original transfer matrix for all 915 pairs $1\le m\le15$, $0\le k\le60$. For even $m$ these checks concern only the matrix identity, not the rectangle count in that parity case. These finite checks complement, but do not replace, the all-size proof.

## 7. Machine-checked scope

The arbitrary-size extremal theorem, including nonexistence on odd-by-odd boards, transposition, exact minimum with attaining matchings, minimizer counts in all feasible classes, and the scalar coefficient formula, has now been checked in the accompanying Lean 4.19.0 project. The final proof map (LEAN-FORMALIZATION.md) identifies the statements and the independently checked 57 proof modules. The optional inverse-series coefficient recurrence and alternative special square factorial display are not separately certified as named Lean theorems. This verifies the stated mathematical theorem and does not establish priority for the formulas or independent peer review.

**Contributions.** John DI: research direction and organization; AI-assisted mathematical derivation and drafting. The project used the GPT-6 Astra, GPT-6.2 Astra, and GPT-6.3 Astra model families over its stages, with Dot review. Model identity is not attributed to this specific proof without traceable records. No external peer review is claimed.
