# Strict replay: split matchings

- Release snapshot: 365da963, unchanged `SplitMatchings.lean` (Git blob `977b833af97ed1d9639c7e297c5298773b4e71d4`).
- From this directory: `lean -DwarningAsError=true SplitMatchings.lean`, then `python3 -B verify.py`. Both exited 0, with the included fresh output logs.
- The proof works on explicit duplicate-free lists of actual labelled maximal matchings. The computed 289-vertex strict valley, its translation to the Došlić–Zubac counterexample, and existence of arbitrarily deep valleys are not premised on a conjectural count. The Python enumeration is an independent cross-check, not a logical premise.
- Printed Lean axioms are standard kernel foundations; no placeholder or project axiom occurs in the checked conclusions. This is a proof-scope and build statement, not an external priority or refereeing claim.
