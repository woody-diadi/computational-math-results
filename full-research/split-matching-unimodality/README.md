# 完全分裂图的极大匹配多项式 / Maximal matching polynomials of complete split graphs

## 结论与原题

Došlić 和 Zubac 在 2015 年 11 月 30 日在线发表的论文第 275 页询问，所有图的极大匹配多项式是否都具有单峰系数序列。令 $m_k$ 为恰含 $k$ 条边的包含极大匹配数。把 62 点独立集与 227 点团完全相连后，三个连续系数满足

```text
(m_142, m_143, m_144) = F · (6,471,002, 6,429,400, 6,511,680)
F = 227! / (2^85 · 85!) > 0.
```

因此单峰性问题的答案为否。更一般地，对每个整数 $R ≥ 1$，都存在完全分裂图和正系数 $m_{k+1}$，使相邻的 $m_k$ 与 $m_{k+2}$ 都严格大于 $R m_{k+1}$，其中 $k+2$ 是最大匹配的边数。

For every prescribed factor, a complete split graph has a positive coefficient smaller than each of its two neighbours by more than that factor. The right neighbour is the coefficient at the matching number. A concrete graph has 289 vertices and a strict valley at 143 edges.

## 原始文献与优先权核查 / Literature

- Tomislav Došlić and Ivana Zubac, *Counting maximal matchings in linear polymers*, Ars Mathematica Contemporanea **11** (2016), 255–276. Both the log-concavity and unimodality questions appear on p. 275. [原始论文第 275 页](https://www.dlib.si/stream/URN%3ANBN%3ASI%3ADOC-S2VZ954B/0a2429ef-4b35-463a-9eec-b9a6106849d2/PDF#page=21) · [DOI](https://doi.org/10.26493/1855-3974.851.167)
- Matt Burnham and Aysel Erey, *On the roots of maximal matching polynomials*, Discrete Mathematics **348** (2025), 114547. Their paper gives graph families with nonreal zeros. [DOI](https://doi.org/10.1016/j.disc.2025.114547)
- Peter Graham, *Counts of maximal matchings in a graph need not be log-concave*, preprint dated 1 November 2026. Theorem 1 gives a 76-vertex example and §3 records its coefficients. The author explicitly observes that its sequence is unimodal. [预印本](https://hexagonmath.org/2611.00863v1)

2026 年 12 月 1 日按作者、论文题名及 maximal matching polynomial、unimodality、counterexample、split graph 等词核查，检索到的直接前作如上，未找到先前的非单峰反例。这是有范围的文献核查。本文为 AI 辅助生成并经形式验证的研究稿，尚未经独立同行评审或投稿，期刊分区与优先权尚待外部评估。

## 材料 / Files

| 文件 | 内容 |
| --- | --- |
| [zh/paper-zh.pdf](zh/paper-zh.pdf), [en/paper-en.pdf](en/paper-en.pdf) | 两种语言的完整论文 / Full research papers |
| [zh/note-zh.pdf](zh/note-zh.pdf), [en/note-en.pdf](en/note-en.pdf) | 构造动机、整数判据、递推和证明索引 / Derivation and checks |
| manuscripts/ | 四篇文档的可编辑 Typst 源文件及共享版式 |
| SplitMatchings.lean, lean-toolchain | 自包含形式证明和固定的 Lean 版本 |
| verify.py, verification.txt | 独立整数复算程序与本次运行记录 |

## 复现 / Reproduction

在本目录、安装 Lean 4.19.0 和 Python 3.8 或以上的环境中运行以下命令。Lean 只需标准库，Python 检查只需标准库。

```sh
lean --version
lean SplitMatchings.lean
python verify.py
```

The formal graph has two labelled parts and a Boolean adjacency rule for each kind of distinct pair. The coefficient is the length of a list of actual edge lists. A canonical edge list pairs the first remaining covered vertex with its partner, then recurses. Uncovered vertices must form an independent set.

| Lean declaration in namespace `SplitMatchings` | What it certifies |
| --- | --- |
| `free_iff_independent` | The test for admissible uncovered parts expresses simple-graph independence. |
| `maximalLists_spec`, `maximalLists_nodup` | The enumeration contains each canonical maximal matching of the given edge size exactly once. |
| `top_three`, `common_factor` | The three symbolic coefficients and their common positive factorial factor. |
| `witness_289`, `doslic_zubac_counterexample` | The exact triple and the failure of the ordinary weak definition of unimodality. |
| `arbitrarily_deep_valleys` | Unbounded valley depth, positivity and the order of the graph for every natural factor. |

Python 的顶点递推复核 289 点图的全部 145 个系数。直接按原图枚举匹配的第三种算法适用于总阶数不超过 10 的全部 66 对部大小，包括空部。

要重排四份 PDF，可在本目录运行以下 Typst 命令。PDF 已提供。此次排版使用 Python 的 typst 0.15.2 绑定和 Windows 上的宋体、微软雅黑等字体，也可在共享版式文件中指定本机中文字体。

```sh
typst compile --root . manuscripts/paper-zh.typ zh/paper-zh.pdf
typst compile --root . manuscripts/paper-en.typ en/paper-en.pdf
typst compile --root . manuscripts/note-zh.typ zh/note-zh.pdf
typst compile --root . manuscripts/note-en.typ en/note-en.pdf
```

[短投稿稿 / Submission](../../submission/split-matching-unimodality/)

**贡献与版本说明 / Contributions and edition.** John DI：研究方向与组织；GPT-6 Astra：AI 数学推导与撰写；Dot：内部复核。不声称外部同行评审。历史稿件的数学正文保留，官方阅读版更新了贡献标注；原归档文件保留其历史状态。
