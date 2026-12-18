# 出处、归属与核查范围

英文稿有九项参考文献。原始猜想和他人的反例分别按其实际内容引用。网页解答按公开讨论标注，文中需要的算术和关键恒等式另行复算。

## 主要依据

| 英文稿编号 | 可核查来源 | 在论文中的用途 |
| --- | --- | --- |
| [7] | Z.-W. Sun, [期刊记录](https://www.aimsciences.org/article/doi/10.3934/fcnt.2026009)，[arXiv:2505.02767v4 全文](https://arxiv.org/html/2505.02767v4) | 猜想 1.1(i) 第二句，核对幂次范围、求和上界及序列起点。第一句为普通二项式的另一问题 |
| [6] | Z.-W. Sun, [MathOverflow 问题 479301](https://mathoverflow.net/q/479301) | 2024 年原始提问，网页记号与本文不同 |
| [9] | Q. Zhou, [回答 513542](https://mathoverflow.net/a/513542) | $m=5,n=7$ 时二次项为 $-499140$。直接整数复算见 `proof/sharpness.py` |
| [5] | S. Patel, [MathDB 帖文](https://mathdb.com/p/lbc3ab2b3f1d/sun-s-q-log-convexity-conjecture-for-binomial-sums-and-the-p)，第 (6) 至 (16) 式 | 四次幂分解、$n=23$ 的反例及固定高次指数的渐近论证。在线解答未当作审稿论文使用。本文附录 C 对指数作同步归纳，在 $m\ge4,n\ge23$ 的整个范围内证明负性 |
| [1] | W. Y. C. Chen, R. L. Tang, L. X. W. Wang, A. L. B. Yang, [Adv. Appl. Math. 44 (2010), 85–110](https://doi.org/10.1016/j.aam.2009.03.004) | B 型 Narayana 多项式的逐系数对数凸性，提供相关背景 |
| [3] | D. Q. J. Dou, A. X. Y. Ren, [Util. Math. 96 (2015), 49–64](https://combinatorialpress.com/um/vol96/)，[预印本](https://arxiv.org/abs/1308.2736) | 另一族多项式的自反性方法，提示截断后为何要处理边界 |
| [8] | H. S. Wilf, D. Zeilberger, [J. Amer. Math. Soc. 3 (1990), 147–158](https://doi.org/10.1090/S0894-0347-1990-1007910-7) | 有限求和的差分证书背景。本文另需证明余项和截断边界的符号 |
| [2] | L. de Moura, S. Ullrich, [CADE 28 (2021), 625–635](https://doi.org/10.1007/978-3-030-79876-5_37) | Lean 4 系统说明 |
| [4] | The mathlib Community, [CPP 2020, 367–381](https://doi.org/10.1145/3372885.3373824) | 数学形式化库背景。具体版本由本包的工具链与依赖记录确定 |

检索范围包括期刊网站、arXiv、MathOverflow 和 MathDB 中与该多项式族、三次幂和逐系数对数凸性有关的公开材料。网络检索无法排除未索引稿件或独立工作。本文不以检索结果保证优先权。英文稿和中文讲解均披露了 OpenAI Codex 的参与。本公开版供独立复核。

## 与旧稿重合的在先工作

- [janahesse580-star 的 2026 年 11 月存档](https://doi.org/10.5281/zenodo.24438493)及[项目](https://github.com/janahesse580-star/sun-binomial-q-log-convexity)包含上升二项式平方、三次幂和高次幂障碍。本文的三次幂严格正性与统一高次幂负性有在先工作。
- [Zixuan He 的 12 月存档](https://doi.org/10.5281/zenodo.24807847)也研究截断上升二项式的平方和三次幂。[另一套 Lean 源码](https://github.com/QNcm7Qef8A/sun-cubic-q-log-convexity)陈述三次幂逐系数非负性。
- 本仓库提供替代证书、直接整数校验、形式化及导出重放。[早期局部分析](../exploration/sun_q_notes.md)解释简单逐对正性论证的局限。后续[逐行分类与对照报告](https://github.com/learnstudystudent/math-physics-proofs/blob/main/formal/AUDIT.md)进一步区分了已知结果与复证。两个仓库复用了部分同一份 Lean 证明。

## 依赖与第三方声明

- [Lean 4.36.0](https://github.com/leanprover/lean4/releases/tag/v4.36.0) 与 [Mathlib 4.36.0](https://github.com/leanprover-community/mathlib4/releases/tag/v4.36.0) 的上游许可原文分别见 [Lean](third-party/Lean.txt) 与 [Mathlib](third-party/Mathlib.txt)。[Lean 核验文档](https://lean-lang.org/doc/reference/latest/ValidatingProofs/) 解释了证明重放的目的。
- [依赖版本记录](dependencies.json) 取自固定版本 Mathlib 的 `lake-manifest.json`。上游依赖的许可副本见 [Cli](third-party/Cli.txt) 及 [其他七个依赖](third-party/Packages.txt)。后者涵盖 aesop、batteries、importGraph、LeanSearchClient、plausible、proofwidgets 与 Qq，对应文件内容相同。
- 随包归档的是本工作源码、系数表、记录和导出的证明声明。编译器、依赖库工作目录与第三方可执行程序均不随包分发。第三方许可副本仅用于说明上游材料，原创部分适用[公开许可](../NOTICE.md)。
