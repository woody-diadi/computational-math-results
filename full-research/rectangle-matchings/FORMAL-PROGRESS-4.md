# The exact counting reduction (not yet closed-form evaluation)

Extend the preceding three packages in order. Lean 4.19.0 and the unchanged pinned mathlib build this stage with `lake build`. Each added module has also passed `lake env lean -DwarningAsError=true lean/<module>.lean`.

* `RectangleEnumeration.exact_interface_count`: in **every physical optimal matching**, the crossing count on each actual grid interface is exactly the parity of its prefix.
* `RectangleEnumeration.straight_set_injective`: for **any finite subboard**, a matching is uniquely determined by its straight edges.
* `RectangleResidual.diagonal_solution_iff`: on a finite set of unoccupied cells, an entirely diagonal completion exists **iff** a direct scan pairing alternate cells along each diagonal never points out of the residual set. It gives the only possible completion.
* `RectangleAssembly.prescribed_iff`: a proposed set of straight edges extends to precisely one physical matching **iff** its edges are valid, are mutually disjoint, and the scan succeeds after their endpoints are deleted.
* `RectangleAssembly.interface_count`: the exact number of labelled physical matchings of any score equals the cardinal of these directly testable straight-edge sets of that size. This is a constructive two-way reduction; the criterion does not enumerate perfect matchings or assume their existence.

The factorial/product/transfer evaluations of the full count from this reduced problem are **not** consequences claimed by this package. The proved all-size exact minima in stage 3 are unaffected.
