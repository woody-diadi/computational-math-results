# Stage 3: complete exact-minimum theorem on all rectangular boards

This overlay applies after stages 1 and 2. It resolves the **global attainment** gap described there. The existence of an optimally glued matching is a theorem now, not a hypothesis.

- For 2m×b, m>0 and b≥2m: a genuine labelled perfect matching attaining 2m straight tiles when m is even or b when m is odd is exhibited; every allowed matching satisfies the same lower bound.
- For (2m+1)×(2m+2s), s>0: a genuine labelled perfect matching attaining 2m+s+(m mod 2) is exhibited and every matching has at least this cost. These are exactly all odd-shorter-side even-area cases. The odd×odd impossibility was already checked. The paper orders sides as a≤b.
- The two public theorems are `RectangleMinimum.even_short_exact_minimum` and `RectangleMinimum.odd_short_exact_minimum` in `lean/Minimum.lean`. They quantify over finite sets of genuinely allowed, canonical undirected edges covering each cell exactly once, not abstract candidate integers.
- `Wires` builds a fixed-point-free involution on all layered coordinates; `Attainment` transports it to the real labelled grid and proves adjacency. `Packed` removes the orientation duplicate and proves the resulting set is a physical matching. `Bridge` proves that such an edge set is a perfect matching in the original parity/cut representation. `Minimum` proves that two edges crossing the same diagonal cut in this construction must be the same, hence every parity bound is attained simultaneously.
- This completes the S(a,b) half of the article for every size. **The N(a,b) half is not completely closed in Lean.** An exact solver is certified for all sizes, Fibonacci enumeration for width 2 and local ramp hole factors are proved, but the *all-family closed minimizer-count formulas* still need the global enumeration bijection and generating-function derivation.

Build with the updated `lakefile.toml` and pinned manifest. All five new files passed `lake env lean -DwarningAsError=true` with at most the ordinary axioms `propext`, `Classical.choice`, and `Quot.sound`.
