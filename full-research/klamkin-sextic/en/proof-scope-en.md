# Editorial scope note: Klamkin's symmetric sextic

**GPT-6 Astra (AI mathematical derivation and drafting)**

**Current reproducibility information (2026-12-30).** The four historical pages appended in the reading edition are the original November 27 research manuscript, math intact; the accompanying theorem now has a complete independent kernel-checked project. This note supersedes only the original manuscript's implementation references, not its mathematical statement.

For every field of characteristic zero, set
\[
F=2(x^7+y^7+z^7)-7xyz(x^4+y^4+z^4).
\]
The theorem Klamkin.problem2014b proves that \(F=(x+y+z)G\) and that \(G\) is irreducible in the actual three-variable polynomial ring. Taking a characteristic-zero algebraic closure gives absolute irreducibility. The printed modulo-17 proof is separate from the current Lean proof.

**Reproduction.** The original manuscript refers to the historical Klamkin/Data.lean table, which is not present in the old standalone archive. The current pinned project is in the companion lean/ directory; use lean/README.md and lean/Klamkin.lean. It employs a newly reconstructed independent differential certificate using 41 integer points, five weighted linear functionals and 210 checked monomial identities (21 monomials in each of two components, for five functionals). The finite computations are extended to arbitrary degree-at-most-five ternary polynomials inside Lean, with the Bézout and factor/degree arguments. The complete seven-module project and standard-axiom audit run with Lean 4.19.0; see lean/audit.txt for the recorded output.

This is not a claim that the historic matrix data or the finite-field argument have been separately machine-verified. No priority or external peer-review claim is made.

Contributions: John DI (research direction and organization); GPT-6 Astra (AI derivation and drafting).

Dot: internal review. No external peer review is claimed.
