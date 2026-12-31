# 三个空位的整数剪切矩阵词：补全纤维

[中文完整版](zh/paper-zh.pdf) · [英文完整版](en/paper-en.pdf) · [双语推导手稿](derivation.pdf) · [短投稿稿](../../submission/continuant-completions/) · [原始完整源码包](continuant-three-entries.zip) · [独立阅读的词模型文件](Words.lean)

Lean 证明不只覆盖几个小模数。入口是压缩包内的 `shear-fibers/lean/ShearFibers.lean`；定理 `ShearFibers.completions_card` 对任意正模数、四个模该数的固定词块以及行列式为 1 的目标矩阵给出完整补全数。其他顶层结果包括唯一恢复判据及可恢复词数；完整签名与范围见 `lean/ShearFibers/Words.lean`、`lean/ShearFibers/Recovery.lean` 和 `lean/Audit.lean`。

```sh
unzip continuant-three-entries.zip
cd shear-fibers
sha256sum -c SHA256SUMS
python3 checks/verify.py
cd lean
lake exe cache get
lake build
lake env lean --trust=0 -DwarningAsError=true Audit.lean
```

ZIP 包的 28 项 SHA-256 均已比对；Python 独立枚举复跑与原记录一致：645 个模式、73,501 个三元组、62,085 次目标比较。枚举不代替一般模数的 Lean 证明。锁定依赖、源文件与原构建审计都在 ZIP 内；不要只下载裸 `Words.lean`。

**本轮复核：** [2026-12-30 Linux 完整重编与公理输出](lean-replay-20261230.txt)。锁定的九个外部包 commit 逐一核实；7 个证明模块、入口和审计从空项目构建目录以 `--trust=0 -DwarningAsError=true` 全部通过。15 项声明的公理仅为 Lean/mathlib 的标准公理。

**贡献与版本说明 / Contributions and edition.** John DI：研究方向与组织；GPT-6 Astra：AI 数学推导与撰写；Dot：内部复核。不声称外部同行评审。历史稿件的数学正文保留，官方阅读版更新了贡献标注；原归档文件保留其历史状态。
