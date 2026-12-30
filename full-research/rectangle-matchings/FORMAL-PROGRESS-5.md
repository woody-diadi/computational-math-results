# Physical component factorization and the actual diagonal path model

Add the files from this overlay after 1–4. All five files strictly typecheck in Lean 4.19.0; Lake's complete-project log and their axiom reports accompany them.

**New counting theorem:** `RectangleCutProduct.full_factorization` proves that the number of original labelled optimal matchings, for *every nonempty sorted rectangle of even area*, is precisely the product of independent optimal counts of the pieces cut out by **all** even-prefix interfaces. It uses no guessed local counts. `RectangleProduct.count_pieces` proves the general product law even if there are nonoptimal matchings crossing the seams. Local optima can be swapped independently without changing the global minimum; factorization is proved in both directions.

**New local connection:** `RectangleLine.physical_interval` identifies perfect diagonal matchings on arbitrary actual translated coordinate segments with holes, with the independently verified path-cover test. `RectangleLinewise.prescribed_linewise` proves that an arbitrary straight-edge assignment extends uniquely exactly when it is legal and every individual residual diagonal passes the scan. `RectangleRows.row_hole` explicitly proves that removing a vertex from an actual segment leaves a valid diagonal completion exactly when both gaps are even.

These results fill the actual local-to-global factorization step. They do **not** yet evaluate all physical pieces, nor establish the full factorial/matrix closed form (N(a,b)). The exact global minimum (S(a,b)) remains proved in stage 3.
