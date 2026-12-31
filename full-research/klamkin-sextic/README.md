# Klamkin 对称六次式绝对不可约

[短投稿稿](../../submission/klamkin-sextic/) · [英文完整阅读版：当前范围说明＋原论文](en/paper-en-with-scope.pdf) · [中文完整阅读版：当前范围说明＋原论文](zh/paper-zh-with-scope.pdf) · [英文历史原论文](en/paper-en.pdf) · [中文历史原论文](zh/paper-zh.pdf) · [英文推导](en/note-en.pdf) · [中文推导](zh/note-zh.pdf)

当前范围说明：[English PDF](en/proof-scope-en.pdf) · [中文 PDF](zh/proof-scope-zh.pdf)。两篇阅读版均将更新贡献标注的一页 TeX 说明前置，原论文四页的文字、链接及渲染保持一致（仅阅读版前置说明调整）；不把历史原稿假称为新证书的重编。阅读版附录保留历史稿件原貌；当前公开的独立论文副本仅更新署名和末尾贡献说明。

**完整 Lean 项目：** [原题的定理陈述](lean/Klamkin.lean) · [从头复核说明](lean/README.md) · [内核审计](lean/audit.txt)。

这不是只验了模 17 或有限个系数。定理 `Klamkin.problem2014b` 对**每个特征零域**给出七次式的分解，并证明三元多项式环中的六次商不可约。取代数闭包即得绝对不可约性。短稿采用有限域截面及光滑有理点证明；Lean 证明同一结论，采用独立的微分证书。两条论证不可混称。

旧的孤立入口是历史材料，已不作为公开可构建入口。请使用上方 `lean/` 中带依赖锁与全部本项目模块的完整版本。可复算整数证书不依赖原来未归档的矩阵；本次由 41 个整数点重新构造。研究尚待独立外审，不作首创声明。

**贡献与版本说明 / Contributions and edition.** John DI：研究方向与组织；GPT-6 Astra：AI 数学推导与撰写；Dot：内部复核。不声称外部同行评审。历史稿件的数学正文保留，官方阅读版更新了贡献标注；原归档文件保留其历史状态。
