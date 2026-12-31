# Computational Math Results · 计算数学成果集

AI-assisted mathematical research, manuscripts, reproducible experiments, and Lean formalizations.

## 阅读语言 / Choose your language

**[中文论文（zh）](zh/)**　|　**[English papers (en)](en/)**

两种语言分别浏览，完整研究与 Lean 代码保留在 [full-research/](full-research/)；英文投稿短稿见 [submission/](submission/)。

This collection shares mathematical studies as research drafts, together with their proofs, source material and verification records. Statements marked machine-checked have a separate exact scope. Neither a successful formal check nor a finite experiment is a claim of novelty or external peer review.

## Study 01 · Extremal matchings on arbitrary rectangles

How many straight dominoes are necessary when horizontal, vertical and one diagonal direction are allowed on a labelled rectangular board? For the 5×8 board the minimum is six straight tiles and there are exactly 36 optimal tilings.

- **中文完整论文：** [PDF](zh/rectangle-matchings/paper-zh.pdf) · [Markdown](zh/rectangle-matchings/paper-zh.md)
- **English full paper:** [PDF](en/rectangle-matchings/paper-en.pdf) · [Markdown](en/rectangle-matchings/paper-en.md)
- **English short paper:** [PDF](en/rectangle-matchings/article-en.pdf) · [Markdown](en/rectangle-matchings/article-en.md)
- [Full mathematical study](full-research/rectangle-matchings/) · [English PDF](full-research/rectangle-matchings/paper-en.pdf) · [中文 PDF](full-research/rectangle-matchings/paper-zh.pdf)
- [Actual Lean proof and reproduction instructions](full-research/rectangle-matchings/LEAN-FORMALIZATION.md)

The complete extremal theorem for positive labelled dimensions, including all feasible parity classes and the rational generating-function identity, has been machine-checked in Lean 4.19.0. This verifies the stated mathematical result; it does not certify priority or all ancillary claims.

## Contributions / 贡献说明

**John DI** — research direction and project organization / 研究方向与组织。

AI-assisted mathematical exploration, derivation, drafting and formal verification: the project has used GPT-6 Astra, GPT-6.2 Astra and GPT-6.3 Astra at different stages. Dot conducted internal review and verification coordination. We do not identify a specific per-paper model without traceable evidence or characterize AI review as external peer review.

## License / 许可

Original manuscripts and explanatory materials: CC BY 4.0. Original Lean, Python and other code: MIT. Third-party works, citations and dependencies retain their own terms. See [license scope](LICENSE.md).

Corrections and independently reproducible checks are welcome.
