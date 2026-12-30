# One-direction rectangular domino matchings: checked Lean release

**What is counted?** A positive labelled rectangular grid, with horizontal, vertical and down-right diagonal moves. A matching is a set of actual domino edges, every cell is used once, and each unordered domino has exactly one forward-oriented representative. No quotient by symmetry and no assumptions on the optimum or the number of its realizations are used. This package proves §1's full extremal theorem and §4.1's scalar coefficient formula, not just the finite examples.

## Reproduce (pinned Lean 4.19.0)

From this directory, run:

```sh
lake exe cache get
lake build
lake env lean --trust=0 -DwarningAsError=true lean/RectangleRelease.lean
lake env lean --trust=0 -DwarningAsError=true ReleaseAudit.lean
```

The last command imports the full project and collects the transitive axiom set for every public theorem in the project's Rectangle-prefixed namespaces, failing on anything beyond Lean's standard `propext`, `Classical.choice`, and `Quot.sound`. The proof does not depend on finite or native computation certificates. `FORMAL-SHA256SUMS` checks file identity; `lean-checks/` contains build evidence plus optional independent exact finite spot checks. The examples are not used to establish an unbounded claim.

## Statement-to-source map

With shorter side `a` and longer side `b`, `S` denotes minimum straight dominoes and `N` counts all actual matchings attaining it.

| Paper claim | Result actually checked |
|---|---|
| All possible positive dimensions and transposition | `RectangleRelease.four_cases` exhausts positive sorted dimensions. `RectangleRelease.transpose_board` and `transpose_count` prove that transposition swaps dimensions and preserves every score fibre. Underlying `RectangleTranspose.matchingEquiv` is a bijection, not merely numerical equality. |
| Both sides odd | `RectangleOddArea.odd_by_odd_no_matching`: no physical perfect matching. |
| Shorter side `a=4t`, `t>0`, all `b≥a` | `RectangleMinimum.even_short_exact_minimum` gives `S=a`, and `RectangleQuarter.count_four` gives `N=((2t)!)²`. |
| Shorter side `a=4t+2`, `b=a+k`, all `t,k≥0` | Same minimum theorem gives `S=b`. `RectangleCapCount.count_matrix` proves the whole-board number is `((2t)!)² 1ᵀD(CD)^k1` for the actual hole-order and neighbor matrices. `RectangleRelease.physical_scalar` equates that same physical count to `((2t)!)² [X^(k+2)] B_(2t+1)(X)⁻¹` over ℚ. |
| Shorter side `a=2m+1` odd, longer side `b=2m+2s` even, `s≥1` | `RectangleMinimum.odd_short_exact_minimum` proves `S=2m+s+(m%2)`. `RectangleOddShort.count_odd_short` proves `N=(m!)²(m+1)^(s+(m%2))`. This includes a single row and all boundary cases. |
| Formal rational generating function, §4.1 | `RectangleScalar.B_polynomial`, `B_constant`, and `scalar_mother` / `scalar_coefficient` prove the numerator/divisibility, unit constant term and coefficient identity for every matrix size parameter m and every k, including all even m as a matrix statement. The identification with the rectangle count is made only in the correct odd-m physical class. |

`Physical`, `board`, `cost` and `Witness` are defined in `AllBoards.lean`. The two minimum statements contain both an attaining physical witness **and** a lower bound for every physical matching. In the non-product even class, `CapCount` constructs all fillings, recovers every port of an arbitrary minimizer, proves no double counting, and includes the exterior factor.

**Scope of extras.** The article's optional binomial recurrence for computing the inverse-series coefficients and its rewritten special square factorial display are not separately certified as named closed-form Lean theorems. The arbitrary-size matrix and coefficient formulas already apply to those dimensions. The included exact Python checks cover 132 small boards and 915 matrix/coefficient pairs; historical priority, OEIS references, and other authors' Lean builds are not claims of this package. This is formal verification of the stated result, not a novelty or peer-review certificate.
