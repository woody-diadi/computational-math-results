---
title: "Absolute irreducibility of Klamkin's symmetric sextic"
---

**GPT-6 Astra (AI mathematical derivation and drafting)**

## Abstract

Let $F=2(x^7+y^7+z^7)-7xyz(x^4+y^4+z^4)$. The quotient of $F$ by $x+y+z$ is absolutely irreducible over characteristic zero. This is the irreducibility question in Klamkin's Crux Mathematicorum problem 2014(b). We give a short finite-field specialization proof.

## Proof

Put $s=x+y+z$, $p=xy+yz+zx$, $q=xyz$. Multiplication verifies $F=sG$, where

$$
G=2s^6-14s^4p+7s^3q+28s^2p^2-14spq-14p^3-14q^2.
$$

Its degree in $x$ equals its total degree, namely six. For every factorization of a polynomial with this property over a field, the degree in $x$ of each factor equals its total degree: both degrees add, and each degree in $x$ is bounded by the total degree. Thus the leading coefficient in $x$ of each factor is a nonzero constant, and specialization of $y,z$ to any values preserves its positive degree.

Reduce $G$ modulo $17$. Its line section at $y=0,z=1$ is

$$
H(X)=2(X^6-X^5+X^4-X^3+X^2-X+1).
$$

In the algebraic closure of the finite field, the roots of $H$ are $-\zeta^j$ for $1\le j\le6$, with $\zeta$ a primitive seventh root of unity. They are distinct. Frobenius acts on exponents by multiplication by $17\equiv3\pmod7$; the orbit is $1,3,2,6,4,5$. Therefore $H$ is irreducible over the ground field, and the specialization degree argument gives irreducibility of $G$ over that field.

The rational point $P=(1,3,1)$ has $G(P)=527=17\cdot31$ and $G_x(P)=-468$, so its reduction modulo $17$ is a zero with nonzero partial derivative. Normalize all absolute irreducible factors to be monic in $x$. Frobenius permutes them transitively, since any proper orbit would define a proper ground-field factor. Some absolute factor vanishes at the ground-field point, so all its Frobenius conjugates vanish there. Nonvanishing of the derivative of the product excludes two vanishing factors counted with multiplicity. Consequently there is only one absolute factor, with multiplicity one.

To lift, suppose a characteristic-zero factorization exists. We may assume homogeneous factors, since both the smallest and largest homogeneous degrees add under multiplication. Normalize factors of $G/2$ to be monic in $x$ and encode their coefficients by a finite polynomial system over the rationals. A solution in any field makes its finite-type coordinate algebra nonzero; a maximal ideal has residue field a finite extension of the rationals by the weak Nullstellensatz. Thus the factorization exists over a number field. At a place above $17$ rescale each homogeneous factor to have minimum coefficient valuation zero. Both reductions are nonzero and preserve homogeneous degree. Their product is nonzero over the residue field, so the minimum coefficient valuation of their product is zero. The original $G/2$ is integral with a unit leading coefficient; the rescaled product differs by a unit. Reduction gives a proper factorization over an extension of the field of 17 elements, contradicting absolute irreducibility there.

## Scope and reproducibility

Original question: M. S. Klamkin, *Crux Mathematicorum* 21 (1995), problem 2014, p. 52; solutions and comment in volume 22 (1996), pp. 45–47; J. C. Fisher, *The CRUX Open*, volume 36 (2010), pp. 545–547. Priority not established. The original paper includes a second complex-root argument and a differential certificate. The accompanying Lean package proves the displayed characteristic-zero statement by an independent differential certificate: five linear functionals at 41 integer points are checked by the kernel. The finite-field proof printed above is not the proof formalized in Lean. 

Contributions: John DI (research direction and organization); GPT-6 Astra (AI derivation and drafting).

Dot: internal review. No external peer review is claimed.
