#import "layout.typ": *
#show: layout.with("en", [Derivation of the split-graph counterexample], [Proof notes])
#titleblock([Where the last coefficient comes from], [Derivation and independent checks · 1 December 2026])

= 1. Finding the two competing counts

Došlić and Zubac asked about the shape of the numbers of inclusion-maximal matchings of each size. The published question is on #link("https://www.dlib.si/stream/URN%3ANBN%3ASI%3ADOC-S2VZ954B/0a2429ef-4b35-463a-9eec-b9a6106849d2/PDF#page=21")[p. 275 of their paper]. Our graph has an independent part of order $b$ and a clique of order $c$, with all cross edges. An uncovered clique vertex forces every other vertex to be covered. An odd total order makes this exceptional event possible at the maximum edge size.

Write $c=b+2h+1$ and $K=b+h$. A maximal matching with $K-r$ edges leaves $2r+1$ vertices exposed. If they all lie in the independent part, the count is
$ A_(2r+1)=binom(b,2r+1)(c!)/(2^(h+r+1)(h+r+1)!). $
There is a second possibility at $r=0$. One clique vertex is exposed, contributing $E=c!/(2^h h!)$. Thus the final three coefficients, in increasing order of size, are $A_5$, $A_3$ and $A_1+E$.

= 2. Locating a strict valley

Cancellation of factorials gives two tests for $A_5>A_3<A_1+E$, valid for $b>=5$:
$ (b-3)(b-4) &> 40(h+3), \
 12(h+2)(b+2h+2) &> b(b-1)(b-2). $
For $b=62$ and $h=82$ the first compares $59 dot 58$ with $40 dot 85$. The second compares $12 dot 84 dot 228$ with $62 dot 61 dot 60$. Decomposing the coefficients also shows exactly which contribution reverses the decline. The unit in the table is $F=227!/(2^85 85!)$.

#numberrow([Edges], [Exposed in $I$], [Exposed in $C$], [Total],
  table.hline(stroke: .35pt + hair),
  [142], [6,471,002], [0], [6,471,002],
  [143], [6,429,400], [0], [6,429,400],
  [144], [1,770,720], [4,740,960], [6,511,680])

The last two entries in the first contribution fall sharply. The extra 4,740,960 units from the clique take the total past the value at 143.

#pagebreak()
= 3. Choosing a scale for arbitrary depth

In the regime $b << h << b^2$, the left-to-middle ratio grows on the scale $b^2/h$, and the right-to-middle ratio on the scale $h^2/b^3$. Matching those powers suggests $h^3$ of order $b^5$. This motivates $b=t^3+5$ and $h=t^5$. The additive 5 keeps all five omissions legal. The paper proves the two strict inequalities for $t=200(R+1)$ using integer bounds. No limiting argument is needed for a specified $R$.

= 4. An independent recurrence

Process the independent vertices in a fixed order. After $i$ steps let $D_(i,j)$ count partial choices with $j$ cross edges. Initially $D_(0,0)=1$. From state $(i,j)$ one may expose the next left vertex, or match it to one of the $c-j$ unused clique vertices. The respective increments are
$ D_(i+1,j) &" receives " D_(i,j), \
  D_(i+1,j+1) &" receives " (c-j)D_(i,j). $
After $b$ steps put $q=c-j$. When $q$ is even, pair its vertices perfectly. When $q$ is odd, a completion exists only if $j=b$. Choose the exposed clique vertex and pair the other $q-1$. The completion has $j+floor(q/2)$ edges. With the empty pairing counted once, these rules also handle $q=0$ and $q=1$.

This recurrence reproduces all 145 coefficients on 289 vertices. For each of the 66 ordered pairs $(b,c)$ with $b+c<=10$, a third method lists matchings of the labelled graph directly and tests whether the uncovered subgraph contains an edge. The three outputs agree coefficient by coefficient.

= 5. Reading the formal proof

The Lean source starts with labelled vertices and actual edge lists. Its partner enumeration always pairs the first surviving vertex, so an unordered matching determines its traversal uniquely. The omission lists fix the uncovered vertices. The theorems #raw("maximalLists_spec") and #raw("maximalLists_nodup") verify that these lists enumerate each canonical maximal matching exactly once. The theorem #raw("free_iff_independent") relates the omission test to the simple-graph adjacency relation.

#raw("top_three") extracts the common positive factor. #raw("doslic_zubac_counterexample") rules out every possible mode in the witness. #raw("arbitrarily_deep_valleys") quantifies over the factor $R$ and proves positivity of the middle coefficient as well as both strict comparisons. The proof uses the Lean standard library.
