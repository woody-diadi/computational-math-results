# Extremal matchings on arbitrary rectangles

[中文 zh](zh/) · [PDF](zh/paper-zh.pdf) · [Markdown](zh/paper-zh.md) | [English en](en/) · [PDF](en/paper-en.pdf) · [Markdown](en/paper-en.md)

This paper extends the earlier square result to all labelled rectangular boards $a\times b$ with $1\le a\le b$. Only horizontal, vertical, and down-right diagonal tiles are allowed. It determines the minimum number of straight tiles and the count of minimizers.

- Both sides odd: no perfect matching.
- $a=2m$: minimum $a$ and count $(m!)^2$ if $m$ is even; minimum $b$ and the equivalent scalar coefficient count $((m-1)!)^2[t^{b-a+2}]\,t/((1+t)(1-t^2)^m-1)$ if $m$ is odd (Section 4.1), with the transfer-matrix derivation retained.
- $a=2m+1$, $b$ even: with $s=(b-a+1)/2$ and $e=m\bmod 2$, minimum $2m+s+e$ and count $(m!)^2(m+1)^{s+e}$.

本文将此前的偶边长方形推广至任意正整数边长，补齐两边奇偶不同与两边均奇数的分类。短边为奇数、长边为偶数时得到最小直铺数及计数的闭式公式。例如 $5\times8$ 棋盘最少使用 6 块直铺砖，恰有 36 种最优铺法。短边为 $2m$ 且 $m$ 为奇数时，第 4.1 节给出与转移矩阵等价的标量生成函数和递推。正方形特例回到 [OEIS A403080](https://oeis.org/A403080)。本文不作优先权声明。

The square specialization in Section 6 is already covered by the cited public proofs; the rectangle formulas are the focus here. No priority is asserted. / 第 6 节明确列出已有的正方形证明，长方形公式为本文重点，不作优先权声明。

## Reproduction / 复算

Run `python3 verify.py` (Python standard library only). The formulas are checked by an independent grid-frontier recursion on all 132 rectangles with $1\le a\le11$, $a\le b\le17$, including 63 mixed-parity cases. See [the recorded TSV](verification.tsv). A further 915 exact comparisons of the scalar generating function and the transfer matrix cover $1\le m\le15$, $0\le k\le60$ (for even $m$, the matrix identity only). The full matrix comparison is reproducible via `python3 verify.py --generating-function`; see [recorded results](verification-generating-function.tsv). Finite verification is separate from the proof.

The two full PDF editions preserve the corresponding research paper's mathematical text and original pagination. The 2026-12-31 credit correction was checked by rendering both title and final contribution blocks, and extracting every page's text outside those blocks. The corrected source can be rebuilt from the [English TeX](en/paper-en.tex) or [Chinese TeX](zh/paper-zh.tex) with XeLaTeX twice (Latin Modern, xeCJK and Noto Serif CJK SC for Chinese). / 本次署名更正保留原有论文页数及数学正文，逐份实际渲染并核验首页及末尾贡献栏。按语言目录提供的 TeX 可供 XeLaTeX 复编。

[短投稿稿 / Submission draft](../../submission/rectangle-matchings/)

## Machine-checked theorem / 机器证明

[Final formal proof map / 完整机器证明范围](LEAN-FORMALIZATION.md): the full extremal theorem for all positive labelled rectangular dimensions, including impossibility when both sides are odd, actual attaining matchings, optimal counts in all three feasible classes, transposition, and the scalar rational generating-function coefficient identity in Section 4.1, is now machine-proved in Lean 4.19.0. The complete proof includes 57 modules and a kernel axiom audit. The optional coefficient recurrence and the rewritten special square factorial display are not separately certified as named Lean theorems. This is formal verification of the existing mathematical theorem, not an expansion of its scope or evidence of priority.

所有正尺寸标号棋盘的原有极值及计数主定理（含奇奇不可铺、三类可铺公式、换边双射和标量生成函数）均已机器验证。辅助递推和正方形阶乘改写未另作具名定理认证。有限复算、机器证明和原创性审查分别记录。

[Historical coverage](LEANCOVERAGE.md) and earlier [stage 2](FORMAL-PROGRESS-2.md), [stage 3](FORMAL-PROGRESS-3.md), [stage 4](FORMAL-PROGRESS-4.md), [stage 5](FORMAL-PROGRESS-5.md) retain the intermediate proof states and formerly open gaps; the final map supersedes those status reports.

**Contributions / 贡献说明：** John DI (research direction and organization / 研究方向与组织)；GPT-6 Astra (AI mathematical derivation and drafting / AI 数学推导与撰写)；Dot (internal review / 内部复核)。No external peer review is claimed.
