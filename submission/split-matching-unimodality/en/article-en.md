---
title: "Arbitrarily deep valleys in maximal matching coefficients"
---

**GPT-6 Astra (AI mathematical derivation and drafting)**

## Abstract

A matching is maximal under inclusion, rather than necessarily maximum in size. The number of maximal matchings at consecutive sizes need not be unimodal. A complete split graph with 62 independent vertices and a 227-vertex clique gives a strict valley; the depth can be arbitrarily amplified.

## Theorem and proof

Let $S(b,c)$ be the complete split graph joining an independent set of size $b$ to a clique of size $c$. Set $c=b+2h+1$, with integers $b\ge5,h\ge0$, and $K=b+h$. The number of vertices is $2K+1$.

A matching is maximal precisely if its uncovered vertices are independent. For an odd number $u$ of uncovered vertices, all in the independent part, choose them in $\binom bu$ ways. Pair the other $b-u$ independent vertices, in label order, to distinct clique vertices, leaving $2p=c-b+u$ clique vertices. Their perfect matchings number $(2p)!/(2^pp!)$. Cancelling the falling factorial gives

$$
A_u=\binom bu\frac{c!}{2^pp!},\qquad p=(c-b+u)/2.
$$

If only one vertex is uncovered, it can alternatively lie in the clique. Choosing it, matching all independent vertices across, and pairing the rest gives $E=c!/(2^hh!)$. The constructions are bijective: the uncovered vertices, cross edges, and remaining clique pairs are recoverable.

Let $m_j$ count maximal matchings of size $j$. Taking $u=5,3,1$, including $E$ only for $u=1$, and setting $F=c!/(2^{h+3}(h+3)!)$ gives

$$
m_{K-2}/F=\binom b5,\qquad m_{K-1}/F=2(h+3)\binom b3,
$$


$$
m_K/F=4(h+2)(h+3)(b+2h+2).
$$

For $b=62,h=82$ we have $c=227,K=144$; the three normalized coefficients are 6,471,002; 6,429,400; and 6,511,680, a strict valley at 143. Thus there is a counterexample to unimodality.

Dividing the two outer coefficients by the positive middle coefficient gives

$$
\frac{m_{K-2}}{m_{K-1}}=\frac{(b-3)(b-4)}{40(h+3)},\quad
\frac{m_K}{m_{K-1}}=\frac{12(h+2)(b+2h+2)}{b(b-1)(b-2)}.
$$

Given an integer $R\ge1$, let $t=200(R+1)$, $b=t^3+5$, $h=t^5$. The first ratio is at least $t/160>R$, because $b-4\ge t^3$ and $h+3\le4t^5$. For the other ratio, $b\le2t^3$, $h+2\ge h$, and $b+2h+2\ge2h$ give a lower bound $3t>R$. Moreover $m_K>0$ and no matching can exceed $K$ edges on $2K+1$ vertices. Both neighbours therefore exceed a positive coefficient by any prescribed factor, with the right neighbour at maximum size.

## Scope and references

T. Došlić and I. Zubac, *Counting maximal matchings in linear polymers*, Ars Math. Contemp. 11 (2016), 255–276, p. 275, DOI: 10.26493/1855-3974.851.167. M. Burnham and A. Erey (2025) give examples with nonreal zeros; the cited P. Graham preprint (1 November 2026) gives a different log-concavity counterexample whose coefficients are unimodal. The archive retains full citations and a Lean proof using actual labelled maximal matchings. Both the strict 289-vertex valley and the arbitrarily deep valley theorem have been independently replayed in Lean 4.19.0; the finite checker is a separate cross-check. No first-priority or peer-review claim is made. 

Contributions: John DI (research direction and organization); GPT-6 Astra (AI derivation and drafting).

Dot: internal review. No external peer review is claimed.
