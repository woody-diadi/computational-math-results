# Square returns for a piecewise affine bijection

**分片仿射双射的平方数返回** · [中文 zh](zh/) · [English en](en/) · [入门手稿](zh/guide/guide-zh.pdf) · [中文论文](zh/paper/paper-zh.pdf) · [文献核查](SOURCES.md)

| Edition | English | 中文 |
|---|---|---|
| Guide · 入门 | [PDF](en/guide/guide-en.pdf) · [TeX](en/guide/guide-en.tex) | [PDF](zh/guide/guide-zh.pdf) · [TeX](zh/guide/guide-zh.tex) |
| Article · 论文 | [PDF](en/paper/paper-en.pdf) · [TeX](en/paper/paper-en.tex) | [PDF](zh/paper/paper-zh.pdf) · [TeX](zh/paper/paper-zh.tex) |

[Xie, Question 9.9](https://arxiv.org/pdf/2307.05885v2#page=27) has a negative answer. On the complex affine plane first negate $y$ if $x=0$, then apply $(x,y)\mapsto(x+y,y+1)$. This two-piece bijection has a dense orbit from the origin returning to $x=0$ exactly at square times. The line also gives a direct failure of the geometric formulation.

The weak dynamical Mordell–Lang property survives for closed targets of dimension at most one. On an irreducible surface, dense orbits visit each proper closed target with upper Banach density zero, though the threshold can depend on the point. In dimension three, an invertible piecewise algebraic example over $\mathbb Q$ has dense orbit and a plane whose visit set disagrees with **every** eventually periodic set on $N/2+O(\sqrt N)$ of the first $N$ times. The implicit constant may depend on the periodic model.

论文给出 Xie 分片代数映射问题的反例。平方数例子只需两条整仿射规则。对曲线目标则证明了最终周期或相邻间隔趋于无穷的二择一。允许有限等差并另加上 Banach 密度为零的集合时，反例的最小环境维数为三，最小闭目标维数为二。另举固定双射与变动起点说明二维也不能要求统一阈值。

For $m$ rational function multipliers $r_i$ satisfying the hypotheses of §3, put $v_i(\alpha)=\sum_{t\in\alpha}\operatorname{ord}_t r_i$ for $\alpha\in\mathbb C/\mathbb Z$. The dimension of the orbit closure is $2+\operatorname{rank}_{\mathbb Q}(v_1,\ldots,v_m)$. The proof uses rational shift quotients of products on the even blocks. It is independent of any cross-prime lifting theorem.

按零极点所在的整数平移类计阶数，得到轨道闭包维数的完整公式。乘子 $(a-t)/(a+t)$ 在 $a=1/3$ 与 $1/2$ 时给出完全相同的返回集，只有前者轨道稠密。分片处发生的规则切换对反例至关重要。通常关于态射的猜想、有理映射的一致弱定理以及原有有理映射统一界均不受反驳。

## Verification · 验证

- [Lean proof map](lean/README.md) · [source](lean/PiecewiseReturns.lean) · [axiom report](lean/axioms.txt). The complete complex-plane theorem from the short draft is now formalized, including the exact square return set, Zariski-dense orbit and hits, piecewise affine bijection, and generic nonreturn over the rational function field. See [ReturnGeometry](lean/ReturnGeometry.lean) and the new proof map. The larger companion's higher-dimensional extensions are not fully formalized.
- The complex geometric statements, the application to specific rational functions, the dimension formula, the curve theorem and the asymptotic mismatch estimate are written proofs.
- [Exact finite checks](checks/verify.py) · [reference output](checks/expected.txt). Python standard library only. The checks exercise both inverses, the exceptional values of the multipliers, the dependent surface, the nonzero blocks and several periodic models.

## Portable replay / 可携复算

From this directory:

```sh
python3 -B checks/verify.py
cd lean
lake build
lake env lean Audit.lean
```

Compare stdout with `checks/expected.txt` and `lean/axioms.txt` respectively. Lean 4.19.0, the original pinned Mathlib manifest included (the integer core imports Std; the geometry modules import mathlib; first dependency acquisition may need network). The English and Chinese source files in each language folder (`en/` and `zh/`) are standalone TeX; build with the appropriate pdfLaTeX / XeLaTeX engine twice, as the preamble indicates. All four PDF reading editions retain the mathematical body, page layout, exact formal-proof scope and contribution statement; the visible AI title credit and source header have been aligned. No geometric formalization beyond the proof map is claimed.

[短投稿稿 / Submission draft](../../submission/piecewise-returns/)

Project credit: John DI (research direction and organization); AI-assisted mathematical derivation and drafting; Dot coordinated verification and review. Original prose CC BY 4.0 and original code MIT; third-party materials retain their own terms. Public research draft released on 2026-12-31. Public availability does not imply journal submission, acceptance, or external peer review.
