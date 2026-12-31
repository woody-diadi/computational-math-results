# Lean proof map · 形式化范围

The project uses Lean 4.19.0 and the collection's pinned manifest. The integer core imports only `Std`; the complex geometry uses the pinned mathlib. All [45 public proof checks](Audit.lean) have a [kernel axiom report](axioms.txt). The single release entrance is [`square_return_counterexample`](ReturnGeometry.lean).

| Source | Proven statement · 机器证明 |
|---|---|
| [Plane](PiecewiseReturns.lean#L17) | Reflection is involutive. The two integer maps undo each other. 平面整数点上的双向复合。 |
| [Blocks](PiecewiseReturns.lean#L37) | The coordinates through an entire block, including its endpoint. 平方数时刻及其间的逐步坐标。 |
| [Exact zero set](PiecewiseReturns.lean#L93) | Every time lies between consecutive squares. A hit occurs exactly at a square. 回时充要条件。 |
| [Progressions](PiecewiseReturns.lean#L121) | Each contained progression has step zero. No finite list covers the hits exactly. 允许步长为零，仍非有限等差并。 |
| [Actual complex map](ComplexPlane.lean) and [strata](ReturnGeometry.lean) | Equations of the two hyperplanes defining the forward and inverse partitions, affine ambient extensions and bijectivity. |
| [Complex return set](ComplexPlane.lean) | The folds of the integer and complex map commute with the injective ring inclusion, so the actual complex iterates have exactly the square hit times and no finite progression description. |
| [Horizontal slices](Horizontal.lean) and [zero ideal](ComplexPlane.lean) | Infinitely many different abscissas at every natural height. Repeated use of the univariate root theorem computes the zero ideal of the orbit in the genuine bivariate ring ℂ[y][x]. All closed sets containing the orbit are the plane. |
| [Marked line and generic orbit](ComplexPlane.lean) | Tested on hypotheses of vanishing of arbitrary univariate polynomials; all vanish identically. Over actual ℂ(t), the linear coefficient certificate for the iterate is nonzero at every positive time. |
| [Fibre](PiecewiseReturns.lean#L161) | A family of maps indexed by integers acts on a type with distinguished zero and one. Opposite indices cancel, the central action is trivial and zero is fixed. A separate map swaps zero and one. The symmetric product is proved to be the identity. 一般纤维作用的假设与整段消去。 |
| [Lifted recurrence](PiecewiseReturns.lean#L213) | The coordinate recurrence over the actual plane orbit alternates full zero and nonzero blocks. 平方时刻的翻转及整段零与非零。 |
| [Residual intervals](PiecewiseReturns.lean#L261) | Removing any finite list of contained progressions leaves arbitrarily late intervals of any prescribed length. 删掉任意有限条所含等差列后的长区间。 |

For the application, take the fibre to be the complex numbers, the flip to be $z\mapsto1-z$, and the action at integer $t$ to be multiplication by $r(t)$. The substitution uses the displayed hypotheses on $r$ in the paper. The axiom report is about the abstract fibre proof. It does not formalize this substitution. The complete complex-plane theorem of the short submission is formalized. The higher-dimensional companion extensions, rational difference equations, curve targets and asymptotic counts are outside that statement and remain written proofs.

应用时取复数纤维、翻转 $1-z$ 和乘法 $r(t)z$。具体有理函数满足结构条件的证明见论文。Lean 没有假设回时、消去结论或等差并结论。短投稿版中复仿射平面的几何结论已完整形式化；长伴随稿的高维推广、乘子判据、曲线目标和渐近计数不包括在此。泛点用实际函数域 ℂ(t)；“稠密”不是外加条件，而是证明任一包含整条轨道的仿射代数闭集都等于全空间。

```sh
lake build
lake env lean Audit.lean | diff -u axioms.txt -
```

