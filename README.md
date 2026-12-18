# 三次幂二项式多项式的严格系数正性

**匿名研究稿 · 公开复证**　[English review guide](docs/REVIEW.md) · [中文复现说明](docs/REPRODUCIBILITY.md) · [出处与归属](docs/SOURCES.md) · [开源许可](NOTICE.md)

这份工作研究 [孙智伟猜想 1.1(i) 第二句](https://arxiv.org/html/2505.02767v4) 中的多项式

$$
R_n^{(m)}(q)=\sum_{k=0}^n \binom{n+k}{k}^{m} q^k,\qquad
D_n^{(m)}(q)=R_{n-1}^{(m)}(q) R_{n+1}^{(m)}(q)-\left(R_n^{(m)}(q)\right)^2.
$$

**主结论**　对每个整数 $n\ge1$，$D_n^{(3)}$ 从 $q$ 到 $q^{2n}$ 的系数全部严格为正，常数项和更高次项为零。**最大指数**　对所有整数 $m\ge4$ 和 $n\ge23$，$D_n^{(m)}$ 的二次项系数严格为负。因此在原问题的整数指数中，3 是使整个序列满足逐系数对数凸性的最大值。

本文未判定 $m=2$，也未处理原猜想第一句中的 $\binom nk^3$。四次幂分解与五次幂反例的来源见英文稿附录 C。研究稿未经过期刊同行评审，未作首创或录用声明。

## 反例、在先工作与复算入口

[两个已知反例的逐项计算](COUNTEREXAMPLES.md)直接否定了“每个整数幂 $m\ge2$ 都成立”的断言。[Qiping Zhou 的五次幂例](https://mathoverflow.net/a/513542)给出 $-499140$，[Shivam Patel 的四次幂分析](https://mathdb.com/p/lbc3ab2b3f1d/sun-s-q-log-convexity-conjecture-for-binomial-sums-and-the-p)在 $n=23$ 给出 $-2999950$。可用标准库执行以下命令。

~~~console
python -B scripts/counterexamples.py
~~~

三次幂结论和统一负性已有[在先稿](https://doi.org/10.5281/zenodo.24438493)。本项目提供另一组证书及 Lean 证明。另见[探索笔记](exploration/sun_q_notes.md)与[综合仓库的逐行分类](https://github.com/learnstudystudent/math-physics-proofs/tree/main/formal)。

**English.** This repository gives an alternative proof with checkable coefficients and Lean 4 proof exports. The universal assertion in Sun's Conjecture 1.1(i), second sentence, has published counterexamples. The positive cubic result also has prior proofs. See the [verification guide](docs/REVIEW.md) and [references](docs/SOURCES.md).

## 阅读和复算

| 目标 | 文件 | 内容 |
| --- | --- | --- |
| 阅读匿名论文 | [英文 PDF](manuscript/sun-cubic.pdf) · [LaTeX 源码](manuscript/sun-cubic.tex) | 13 页，含完整证明、构造、增长率、整数代码和指数界 |
| 按步骤理解证明 | [中文 PDF](manuscript/zh/sun-cubic-zh.pdf) · [Typst 源码](manuscript/zh/sun-cubic-zh.typ) | 15 页，从一个负贡献的实例讲到严格正性与最大指数 |
| 检查目标是否吻合 | [命题](proof/Statement.lean) · [等价证明](proof/Bridge.lean) · [最大指数](proof/Results.lean) | 闭区间、自然数后继下标、整数多项式 |
| 检查完整程序 | [三次幂单文件](proof/SunCubic.lean) · [高次幂](proof/Sharpness.lean) | 另有 [直接展开](proof/direct_lean/) 和 [分层证明](proof/compact_lean/) 两个模块化版本 |
| 查看实测结果 | [Lean](records/lean-replay.txt) · [证明对象](records/export-replay.txt) · [整数与符号复算](records/python-check.txt) | 原始检查输出、定理签名、公理与源文件摘要 |

在项目根目录运行以下命令。轻量包解压后也可使用，要求 Python 3.10 或更高版本，默认不联网、不安装依赖。

```console
python -B scripts/check.py
python -B scripts/package.py --verify
```

第一条命令逐项比较三张表中的 1,005 个非零系数，并检查两种补充拆分、三条高次幂分解、数值例子和 Lean 源文件摘要。第二条命令核对本包清单。要对无穷多个下标的结论做形式化复验，请按[复现说明](docs/REPRODUCIBILITY.md)运行 Lean 内核或独立检查器。比值极限的证明在论文第 7 节，形式化部分覆盖定理 1 和命题 6。

## 两个压缩文件的区别

- 完整仓库的 `artifacts/proof-source.zip` 是轻量匿名包，包含两份稿件及源码、程序、表格、复验说明和日志。解压后可从源代码重新导出证明。
- `artifacts/Sun_cubic_export.zip` 中仅有 `terms.ndjson`，含七个目标定理及其依赖。保留在该路径下即可用 `python -B scripts/check_terms.py` 执行六次核验。仅执行 `--audit-only` 会检查摘要、声明名和公理，不运行内核。
- 轻量包有自己的 `SHA256SUMS.txt`，不含上述两个压缩文件。完整仓库的清单同时涵盖它们。两种版本均不包含 Git 历史、账号信息、私钥、编译缓存或第三方可执行文件。

原创代码采用 [MIT](LICENSE)，原创论文与图表采用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)。第三方许可及署名见 [NOTICE](NOTICE.md)。研究使用了 OpenAI Codex，参与范围见英文稿末页。
