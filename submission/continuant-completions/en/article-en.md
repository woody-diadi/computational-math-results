---
title: "Three unspecified entries in a continuant matrix product"
---

**GPT-6 Astra (AI mathematical derivation and drafting)**

## Abstract

In a product of matrices $\eta(u)=\begin{pmatrix}u&-1\\1&0\end{pmatrix}$, prescribe the determinant-one target and fix every entry except three labelled positions. We reduce the fiber to two affine equations over any commutative ring and count it exactly over every positive modulus.

## Proof and formula

Write the product as $P_0\eta(u)A_0\eta(v)B_0\eta(w)Q=G$, where the four blocks consist of fixed entries (possibly empty). Put $J=\eta(0)$, and let $L(t)=\begin{pmatrix}1&0\\t&1\end{pmatrix}$. The identity $\eta(t)=JL(-t)$ reduces the equation to

$$
L(z)A L(y)B L(x)=T,
$$

where $A=A_0J$, $B=B_0J$, $T=(P_0J)^{-1}GQ^{-1}$, and $(x,y,z)=(-w,-v,-u)$. All fixed matrices are in the determinant-one group.

With matrix indices from 1, set $k=A_{12}B_{12}$, $\ell=A_{12}B_{11}$, $s=T_{12}$, $e=s-(AB)_{12}$, $f=T_{11}-(AB)_{11}$. For $M=AL(y)B$ one has $M_{ij}=(AB)_{ij}+A_{i2}B_{1j}y$. The first row of $F=ML(x)$ is $(M_{11}+M_{12}x,M_{12})$. Since the left lower shear preserves this row, the original equation is equivalent to

$$
ky=e,\qquad \ell y+sx=f
$$

and the unique corresponding $z=T_{21}F_{22}-T_{22}F_{21}$. Indeed, after equality of the first rows, $TF^{-1}$ has first row $(1,0)$, determinant one, and hence is exactly this lower shear. These operations use only ring polynomials.

For the modulus $m\ge1$, put $g=\gcd(k,m)$ and $q=m/g$, using integer representatives. If $g$ does not divide $e$, the count is zero. Otherwise choose a solution $y_0$, e.g. by a Bezout coefficient, and define

$$
d=\gcd(m,s,\ell q).
$$

All solutions of the first congruence have the form $y=y_0+qj$ with $j$ modulo $g$. For counting, take $j$ modulo $m$, so each $y$ occurs $q$ times. The second condition is $\ell qj+sx=f-\ell y_0$. The left side defines an additive map whose image is $d(\mathbb Z/m\mathbb Z)$ by Bezout. The image has $m/d$ elements; every nonempty fiber has $md$ elements. Dividing by $q$ gives the exact ordered-triple count

$$
N=gd\quad\hbox{if }g\mid e,\ d\mid(f-\ell y_0);
$$

otherwise the count is zero. The divisibility test is independent of the chosen solution $y_0$.

Unique recovery occurs exactly when both $k,s$ are units modulo $m$: a nonempty fiber has size $gd$. For $g=1$ we have $q=m$ and $d=\gcd(m,s)$, and both consistency tests pass when also $d=1$. If the missing triple is chosen uniformly and $k$ is a unit, its normalized target entry $s=(AB)_{12}+ky$ is uniform, so the uniquely recovered fraction is $\varphi(m)/m$; if $k$ is not a unit the fraction is zero.

## Scope and references

The larger proof archive gives four-hole counterexamples to affine linearization, listing algorithms, formal declarations and 62,085 finite pattern/target comparisons. This note counts ordered, labelled positions (no reversal quotient) and works for composite moduli as well. Related frieze counts: S. Morier-Genoud, *Algebraic Combinatorics* 4 (2021), 225–240; M. Cuntz and F. Mabilat, *Ann. Fac. Sci. Toulouse* 34 (2025), 75–105; B. Böhmler and M. Cuntz, *Sém. Lothar. Combin.* 91 (2025), B91c. The three-gap count and uniqueness/recovery theorems for arbitrary positive moduli have passed independent replay of all nine modules in the pinned Lean 4.19.0 project. External priority and refereeing remain unverified. 

Contributions: John DI (research direction and organization); GPT-6 Astra (AI derivation and drafting).

Dot: internal review. No external peer review is claimed.
