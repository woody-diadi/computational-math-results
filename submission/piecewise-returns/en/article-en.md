---
title: "Square return times for a piecewise affine bijection"
---

**GPT-6.3 Astra (AI mathematical derivation and drafting)**

## Abstract

We give a two-piece affine bijection of the complex plane with a dense orbit visiting a line exactly at square times. This provides a counterexample to the piecewise algebraic extension of dynamical Mordell--Lang asked in Xie's arXiv:2307.05885v2, Question 9.9. The ordinary conjecture for morphisms is not contradicted.

## Theorem

Let $L=\{x=0\}\subset\mathbb A_{\mathbb C}^2$. Define $S(x,y)=(0,-y)$ on $L$ and $S(x,y)=(x,y)$ off $L$. Put $T(x,y)=(x+y,y+1)$ and $F=T\circ S$. Then $F$ is a piecewise affine bijection with piecewise affine inverse. Starting at $P=(0,0)$,

$$
\{n\ge0:F^n(P)\in L\}=\{m^2:m\ge0\}.
$$

The orbit is Zariski dense. Its intersection with $L$ is dense in $L$, but no positive iterate returns the generic point of $L$ to $L$.

## Proof

The two pieces $L$ and its complement are locally closed. The exceptional rule extends to $T\circ(-I_2)$, so both rules extend to integral affine automorphisms. As $S^2=1$ and $T^{-1}(x,y)=(x-y+1,y-1)$, the inverse is $S\circ T^{-1}$ and is piecewise affine.

Write $(0,m)$ for the $m$-th return. Its initial reflection gives $(0,-m)$. After $j$ steps of $T$, direct summation of the second coordinate gives

$$
(x,y)=\left(\frac{j(j-1-2m)}2,j-m\right).
$$

For $1\le j\le2m$ the first coordinate is strictly negative, so there is no intermediate reflection. At $j=2m+1$ the point is $(0,m+1)$. Induction, including $m=0$, gives the return times $m^2$, since $(m+1)^2-m^2=2m+1$.

A finite union of arithmetic progressions (allowing singleton progressions) is either finite or has bounded consecutive gaps after a finite initial segment. The return set is infinite with consecutive gaps tending to infinity. Hence it is not such a union.

Fix any integer $h$. In the block beginning at $m^2$, choose $j=m+h$ for sufficiently large $m$; then $1\le j\le2m+1$. The resulting point is

$$
y=h,\qquad 2x=h(h-1)-m(m+1).
$$

For fixed $h$, these $x$-coordinates are distinct as $m$ increases. A polynomial vanishing on the orbit therefore vanishes identically on each horizontal line $y=h$. Writing it as a polynomial in $x$, each coefficient polynomial in $y$ vanishes on all integers, so the polynomial is zero. This proves Zariski density in the plane. The points $(0,m)$ are likewise Zariski dense in $L$.

Finally start from $(0,t)$ with $t$ an indeterminate. After the first reflection and $j$ steps, the first coordinate is the nonzero rational function $j(j-1-2t)/2$ for every positive integer $j$. Induction therefore excludes intermediate reflections and proves the generic point does not return. This establishes the geometric failure directly.

## Scope and references

The question is about maps specified by morphisms on a finite constructible partition (not about morphisms of the whole plane). The generic rational continuation here is $T$, a different rule on $L$. For the precise original question see Junyi Xie, *Around the dynamical Mordell--Lang conjecture*, arXiv:2307.05885v2, pp. 26--27, Question 9.9, <https://arxiv.org/abs/2307.05885v2>. This version is the one checked; the later book chapter and independent priority have not been conclusively verified. The larger companion study treats weak DML, higher dimensions and rational multipliers. The complete complex-plane theorem of this short paper, including the two-piece affine maps, dense orbit, dense hits on the line, exact square return times and generic nonreturn over the rational function field, is kernel-checked in the companion Lean 4.19.0 package (`ReturnGeometry.lean`, theorem `PiecewiseReturns.Geometry.square_return_counterexample`). The larger companion is not claimed fully formalized. John DI directed and organized the research. AI assisted the mathematical derivations and drafting; Dot coordinated verification and review. Original project prose: CC BY 4.0; third-party material retains its own terms. Venue-specific disclosure remains to be checked. This draft has not been peer reviewed.
