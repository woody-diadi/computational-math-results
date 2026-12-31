#import "layout.typ": *
#show: layout.with("en", [Maximal matchings of complete split graphs], [Research manuscript])
#titleblock([Arbitrarily deep valleys in \
maximal matching polynomials \
of complete split graphs], [1 December 2026])

*Abstract.* Došlić and Zubac asked whether counting the maximal matchings of a graph by size always gives a unimodal sequence. We give a negative answer on complete split graphs. A clique of order 227 joined to an independent set of order 62 has more maximal matchings of each of sizes 142 and 144 than of size 143. We also construct graphs in which both neighbours exceed a positive coefficient by any prescribed factor. All three coefficients are within two edges of a maximum matching. The proof counts matchings by their uncovered vertices.

= 1. The question and the result

For a finite simple graph $G$, let $m_(k) (G)$ count matchings with $k$ edges that are maximal under inclusion. Write $M_(G) (x)=sum_(k>=0) m_(k) (G)x^k$. A sequence is unimodal when it weakly increases to some index and weakly decreases afterwards. Three consecutive coefficients with the middle strictly smaller than both neighbours disprove unimodality.

Došlić and Zubac posed the question for all graphs on p. 275 of [1]. Burnham and Erey [2] found maximal matching polynomials with nonreal zeros. Graham [3] later gave a 76-vertex counterexample to log-concavity whose coefficients are unimodal. Each of those results is compatible with universal unimodality.

Let $S(b,c)$ have an independent set $I$ of size $b$, a clique $C$ of size $c$, and every possible edge between the parts. The parts carry distinct vertex labels.

#theorem([Theorem 1.], [The coefficient sequence of $M_(S(62,227))$ has a strict valley at index 143.])

#theorem([Theorem 2.], [For every integer $R>=1$ there exist $b,c,k$ with $b+c=2(k+2)+1$ and
$ 0 < m_(k+1), quad R m_(k+1) < min(m_k,m_(k+2)) , $
where $m_j=m_(j) (S(b,c))$. Thus $k+2$ is the maximum matching size.])

The extra contribution comes from the location of the last uncovered vertex. It can lie in the clique. As soon as three vertices are uncovered, maximality forces all of them into the independent set.

#pagebreak()
= 2. Counting by uncovered vertices

Fix $b>=5$, $h>=0$ and put $c=b+2h+1$. The order $n=b+c$ is odd. Let $K=(n-1)/2=b+h$. A matching is maximal exactly when its uncovered vertices form an independent set. In $S(b,c)$ any nonempty independent set lies wholly in $I$, or is a singleton in $C$.

Suppose an odd number $u$ of vertices is uncovered, all in $I$, with $1<=u<=b$. Choose these vertices in $binom(b,u)$ ways. Pair the other $b-u$ labelled vertices of $I$, in label order, to distinct vertices of $C$. This leaves $2p=c-b+u$ clique vertices. Their perfect matchings are counted by $(2p)!/(2^p p!)$, since permuting the pairs and reversing their endpoint orders preserves the matching. Multiplication gives
$ A_u = binom(b,u) (c!)/(2^p p!), quad p=(c-b+u)/2. $

If the sole uncovered vertex lies in $C$, choose it in $c$ ways, pair all of $I$ into the remaining clique, and pair the final $2h$ vertices. This contributes
$ E=(c!)/(2^h h!). $
Every matching determines its uncovered set, its cross edges and its clique pairs uniquely. Conversely these data leave exactly the chosen independent set uncovered.

Let $F=c!/(2^(h+3)(h+3)!)$. This positive integer counts the completions after five specified vertices of $I$ are left uncovered. Setting $u=5,3,1$ gives
$ m_(K-2)/F &= binom(b,5), \
  m_(K-1)/F &= 2(h+3)binom(b,3), \
  m_K/F &= 4(h+2)(h+3)(b+2(h+1)). $

*Proof of Theorem 1.* Take $b=62$ and $h=82$, so $c=227$ and $K=144$. The three entries in the last row share the scale $F=227!/(2^85 85!)$.
#numberrow([Edge size $j$], [142], [143], [144],
  table.hline(stroke: .35pt + hair), [$m_j/F$], [6,471,002], [6,429,400], [6,511,680])
The drops on passing from either neighbour to the middle are $41 thin 602 F$ and $82 thin 280 F$, respectively. Both are positive. $square$

#pagebreak()
= 3. Amplifying the valley

Dividing the outer coefficients in Section 2 by the middle one gives
$ m_(K-2)/m_(K-1) &= ((b-3)(b-4))/(40(h+3)), \
   m_K/m_(K-1) &= (12(h+2)(b+2h+2))/(b(b-1)(b-2)). $
The denominators are positive. The first ratio rewards a larger independent set for fixed $h$. The second gains a term from matchings with one uncovered clique vertex.

*Proof of Theorem 2.* Given $R>=1$, take $t=200(R+1)$, $b=t^3+5$ and $h=t^5$. Since $b-4>=t^3$ and $h+3<=4t^5$, the first ratio is at least $t/160>R$. For the second, $b<=2t^3$, $h+2>=h$ and $b+2h+2>=2h$. Consequently this ratio is at least
$ (24t^10)/((2t^3)^3) = 3t > R. $
Put $k=K-2$. Section 2 gives $m_(k+1)>0$ and $m_(k+2)>0$, and $n=2K+1$ bounds the size of every matching by $K$. $square$

= Verification

The accompanying Lean 4.19.0 source defines the coefficient by enumerating labelled edge lists. It proves that this enumeration is exhaustive and has no duplicates. It verifies the common factor, the 289-vertex counterexample and the theorem for every natural-number factor $R>=0$. A separate integer program checks every coefficient of the witness by a vertex recurrence and compares both counts with direct enumeration for every part-size pair of total order at most ten.

= References

#refitem([1.], [T. Došlić and I. Zubac. “Counting maximal matchings in linear polymers.” _Ars Mathematica Contemporanea_ *11* (2016), 255–276, p. 275. Published online in 2015. #link("https://doi.org/10.26493/1855-3974.851.167")[doi:10.26493/1855-3974.851.167].])
#refitem([2.], [M. Burnham and A. Erey. “On the roots of maximal matching polynomials.” _Discrete Mathematics_ *348* (2025), 114547. #link("https://doi.org/10.1016/j.disc.2025.114547")[doi:10.1016/j.disc.2025.114547].])
#refitem([3.], [P. Graham. “Counts of maximal matchings in a graph need not be log-concave.” Preprint dated 1 November 2026, Theorem 1 and §3. #link("https://hexagonmath.org/2611.00863v1")[Hexagon 2611.00863v1].])
