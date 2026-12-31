# Computational Math Results · 计算数学成果集

AI-assisted mathematical research, manuscripts, reproducible experiments, and Lean formalizations.

## 目录 / Catalogue

每个研究成果在各自目录内分别按中文（`zh/`）和英文（`en/`）归档。完整研究与 Lean 代码见 [full-research/](full-research/)，精简稿见 [submission/](submission/)。

Each study keeps its own Chinese (`zh/`) and English (`en/`) editions inside its study directory. Shared proof and reproduction artifacts remain together.

This collection shares mathematical studies as research drafts, together with their proofs, source material and verification records. Statements marked machine-checked have a separate exact scope. Neither a successful formal check nor a finite experiment is a claim of novelty or external peer review.

## Study 01 · Extremal matchings on arbitrary rectangles

How many straight dominoes are necessary when horizontal, vertical and one diagonal direction are allowed on a labelled rectangular board? For the 5×8 board the minimum is six straight tiles and there are exactly 36 optimal tilings.

- **[完整研究 / Full research](full-research/rectangle-matchings/)** · [中文 zh](full-research/rectangle-matchings/zh/) · [English en](full-research/rectangle-matchings/en/)
- **[短投稿稿 / Submission draft](submission/rectangle-matchings/)** · [中文 zh（Markdown）](submission/rectangle-matchings/zh/) · [English en（PDF）](submission/rectangle-matchings/en/)
- [Actual Lean proof and reproduction instructions](full-research/rectangle-matchings/LEAN-FORMALIZATION.md)

The complete extremal theorem for positive labelled dimensions, including all feasible parity classes and the rational generating-function identity, has been machine-checked in Lean 4.19.0. This verifies the stated mathematical result; it does not certify priority or all ancillary claims.

## Study 02 · Maximal matching polynomials: arbitrarily deep valleys / 极大匹配多项式的任意深谷

An explicit 289-vertex counterexample to unimodality and its arbitrary-depth extension; the main theorem is machine-checked. / 289 顶点严格反例及任意深度推广。

Original manuscript date / 原研究稿日期: 2026-12-01.

- **[完整研究 / Full research](full-research/split-matching-unimodality/)** · [中文 zh](full-research/split-matching-unimodality/zh/) · [English en](full-research/split-matching-unimodality/en/)
- **[短投稿稿 / Submission draft](submission/split-matching-unimodality/)** · [中文 zh（Markdown）](submission/split-matching-unimodality/zh/) · [English en（PDF）](submission/split-matching-unimodality/en/)

## Study 03 · Three missing entries in a continuant product / 连分式矩阵乘积三缺项

Exact counting and unique recovery modulo every positive integer, with an arbitrary-ring linearization and checked Lean theorem. / 任意正模数精确补全与唯一恢复。

Original manuscript date / 原研究稿日期: 2026-11-27.

- **[完整研究 / Full research](full-research/continuant-completions/)** · [中文 zh](full-research/continuant-completions/zh/) · [English en](full-research/continuant-completions/en/)
- **[短投稿稿 / Submission draft](submission/continuant-completions/)** · [中文 zh（Markdown）](submission/continuant-completions/zh/) · [English en（PDF）](submission/continuant-completions/en/)

## Study 04 · Klamkin's symmetric sextic / Klamkin 对称六次式的绝对不可约性

A characteristic-zero absolute irreducibility proof; the independently formalized differential argument proves the same statement as the short finite-field proof. / 1995 年原题第二问的完整书面证明及独立 Lean 证明。

Original manuscript date / 原研究稿日期: 2026-11-27.

- **[完整研究 / Full research](full-research/klamkin-sextic/)** · [中文 zh](full-research/klamkin-sextic/zh/) · [English en](full-research/klamkin-sextic/en/)
- **[短投稿稿 / Submission draft](submission/klamkin-sextic/)** · [中文 zh（Markdown）](submission/klamkin-sextic/zh/) · [English en（PDF）](submission/klamkin-sextic/en/)

## Study 05 · Exact revivals of homogeneous two-state quantum walks / 齐次两态量子行走完全复现

For the specified fixed mixing coin and nearest-neighbor model, exactly lengths 2, 3, 4, 5, 6, 8, 10 admit full revival. Known positive examples are credited; the result addresses exhaustion under these hypotheses. / 固定混合硬币模型的精确环长判别。

Original manuscript date / 原研究稿日期: 2026-12-01.

- **[完整研究 / Full research](full-research/quantum-cycle-revivals/)** · [中文 zh](full-research/quantum-cycle-revivals/zh/) · [English en](full-research/quantum-cycle-revivals/en/)
- **[短投稿稿 / Submission draft](submission/quantum-cycle-revivals/)** · [中文 zh（Markdown）](submission/quantum-cycle-revivals/zh/) · [English en（PDF）](submission/quantum-cycle-revivals/en/)

## Contributions / 贡献说明

**John DI** — research direction and project organization / 研究方向与组织。

AI-assisted mathematical exploration, derivation, drafting and formal verification: the project has used GPT-6 Astra, GPT-6.2 Astra and GPT-6.3 Astra at different stages. Dot conducted internal review and verification coordination. For Studies 01–05, GPT-6 Astra is credited for mathematical derivation and drafting, as confirmed by the project organizer. We identify the model for other studies only with provenance. AI internal review is not external peer review.

## License / 许可

Original manuscripts and explanatory materials: CC BY 4.0. Original Lean, Python and other code: MIT. Third-party works, citations and dependencies retain their own terms. See [license scope](LICENSE.md).

Corrections and independently reproducible checks are welcome.
