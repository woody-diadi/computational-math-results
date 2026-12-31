# An independently checkable proof of Klamkin 2014(b)

**Statement, not just sample cases.** `Klamkin.problem2014b` (in [Klamkin.lean](Klamkin.lean)) quantifies over every field of characteristic zero. In its actual three-variable polynomial ring, the seventh-degree expression is `(x+y+z)*G` with `Irreducible G`. No assumption on an irreducible finite-field reduction or on the absence of a factor is present. Taking a characteristic-zero algebraic closure gives absolute irreducibility.

**How it works.** If `G=A*B`, consider the two polynomials `P=B*∂xA`, `Q=B*∂yA`. Each has total degree at most five when the first factor is nonconstant; the equality of mixed partials gives a linear relation in their coefficients. On the plane `z=1` there are 21 monomials in each of two coordinates. Five explicit integer-weighted sums of evaluations at 41 integer points extract five coefficient equations on `P(x,0,1)`. Lean proves the 210 underlying monomial identities (five functionals, 21 monomials, both components) by kernel reduction, derives their consequences for *arbitrary* ternary polynomials of degree ≤ 5 using linearity, and proves the remaining Bézout and factor/degree arguments. The characteristic-zero requirement ensures the five nonzero integer scales can be cancelled. This is not merely a rank calculation leaving a bridge axiom.

**Files.**
- [Basic](Klamkin/Basic.lean): actual sextic, original factorization identity, total degree, derivative and line specialization.
- [Certificate](Klamkin/Certificate.lean) and [Generic](Klamkin/Generic.lean): data and kernel proofs for the monomial identities.
- [Evaluation](Klamkin/Evaluation.lean) and [Moments](Klamkin/Moments.lean): prove the weighted sample identities for the actual differential operators and extract the line-coefficient relation.
- [Top-level theorem](Klamkin.lean) and [audit](Audit.lean); [observed compiler output](audit.txt).
- [Python replay](checks/check_moments.py): an additional transparent arbitrary-precision integer check. The Lean proof neither trusts nor calls Python.

**Rebuild** using Lean 4.19.0 and the included Lake manifest (mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b`):

```sh
lake exe cache get
lake build
lake env lean --trust=0 -DwarningAsError=true Audit.lean
python3 checks/check_moments.py
```

The formal proof is an alternative to the printed mod-17 proof; it does not assert that every lemma in that exposition has been formalized. Historical priority and peer review are separate from kernel verification.
