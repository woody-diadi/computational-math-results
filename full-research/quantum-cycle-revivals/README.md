# 齐次两态量子游走：哪些环能精确回归？

[短投稿稿](../../submission/quantum-cycle-revivals/) · [英文完整版](en/paper-en.pdf) · [中文完整版](zh/paper-zh.pdf)

研究的是全位置空间上的精确周期，而非单个初态的一次近似返回。对 n ≥ 2、左右步长 +1/−1，存在混合硬币使游走精确回归，当且仅当 n 为 2、3、4、5、6、8、10 中的一个。有限阿贝尔群版本的条件是两步长之差的加法阶至多为 5。

**Lean 源码：** [入口与 18 项公理审计](Revival.lean) · [各证明模块](Revival/) · [锁定依赖](lake-manifest.json)。`Revival.position_cycle_iff` 是位置空间的环长判别；`Revival.abelian_unitary_classification` 给出一般酉硬币在有限阿贝尔群上的判别。适用条件以相应定理签名为准。此处没有连分式词或三空位 ZIP 依赖。

依赖地址改用无需个人 SSH 配置的公开 HTTPS，锁定的 commit 没有变化。

**复核：** 使用 `lean-toolchain` 的 Lean 4.19.0 和锁定的 mathlib commit；在本目录执行：

```sh
lake exe cache get
lake build
lake env lean --trust=0 -DwarningAsError=true Revival.lean
python3 verify.py
```

[原始构建、公理与见证报告](verification.txt)。12 个算例是示范，不替代分类定理证明。

**本轮复核：** [Linux 完整重编与公理报告](lean-replay-20261230.txt)。18 个源文件均从空项目构建目录以 `--trust=0 -DwarningAsError=true` 通过；18 个入口声明只依赖 Lean/mathlib 标准公理。

**贡献与版本说明 / Contributions and edition.** John DI：研究方向与组织；GPT-6 Astra：AI 数学推导与撰写；Dot：内部复核。不声称外部同行评审。历史稿件的数学正文保留，官方阅读版更新了贡献标注；原归档文件保留其历史状态。
