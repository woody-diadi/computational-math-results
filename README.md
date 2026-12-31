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

## Contributions / 贡献说明

**John DI** — research direction and project organization / 研究方向与组织。

AI-assisted mathematical exploration, derivation, drafting and formal verification: the project has used GPT-6 Astra, GPT-6.2 Astra and GPT-6.3 Astra at different stages. Dot conducted internal review and verification coordination. For Study 01, GPT-6 Astra is credited for mathematical derivation and drafting, as confirmed by the project organizer. We identify the model for other studies only with provenance. AI internal review is not external peer review.

## License / 许可

Original manuscripts and explanatory materials: CC BY 4.0. Original Lean, Python and other code: MIT. Third-party works, citations and dependencies retain their own terms. See [license scope](LICENSE.md).

Corrections and independently reproducible checks are welcome.
