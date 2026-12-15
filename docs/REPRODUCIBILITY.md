# 复现与审阅说明

建议先通读英文稿第 1 页，再读中文详解第 1 至 6 页。英文稿的公式、定理编号与中文详解独立。下列命令从解压后的项目根目录开始，除非代码块内明确进入 `proof`。路径不含用户名，适用于本地副本。完整包和轻量包都可用到第 3 步。

## 1　先核对内容，再复算

完整包有两个压缩文件。轻量包只保留可重新生成证明的输入和记录，大小更适合在受控环境里审阅。ZIP 文件未加密，持有副本即可读取。

```console
python -B scripts/package.py --verify
python -B scripts/check.py
```

第一条核对 `SHA256SUMS.txt` 中的每一个文件。第二条使用 Python 3.10+ 标准库，最后应显示 `PASS: all requested Python checks.`。禁止使用 `-O`、`-OO` 或 `PYTHONOPTIMIZE`，因为短程序需要断言。脚本可从其他目录用绝对路径运行。推荐使用新的解压目录，避免本机同名 Python 模块干扰。

| 显示的项目 | 预期值 | 如何解释 |
| --- | --- | --- |
| near | 次数 14，112 项，最小正系数 288768 | 相邻下标，对应正文式 (16) |
| far | 次数 15，768 项，最小正系数 393216 | 其余非中心内部项，对应式 (17) |
| edge | 次数 15，125 项，最小正系数 77856768 | 截断边界，对应式 (25)，常数项为零 |
| 精确展开 | 1,005 个非零项完全相符 | `verify.py` 的稀疏乘法、`digits.py` 的有符号整数解码与存档 CSV 逐项对比 |
| 两种补充拆分 | 7 张二元表，以及 9 个一次组、20 个二次组和 399 个正项 | 英文稿附录 A，中文详解附录 D 和 E |
| 指数界 | 三个次数至多为 10 的恒等式 | `sharpness.py` 在 11 个不同整数处比较多项式。严格次数界来自式中因子 |
| 文件对照 | 5 + 16 + 10 个 Lean 文件的 SHA-256 | 仅对照日志中已核验的源码版本，重新编译见第 3 步 |

`proof/example.py 30` 的有限区间检验、147 组有理比值测试以及高次幂的样例属于回归检查。覆盖任意下标的结论依据正文证明及 Lean 源文件。数值测试不能代替这些证明。

要从头生成系数表和 Lean 中的表达式，请运行

```console
python -B scripts/check.py --regenerate
```

该选项使用一次性目录。脚本先复制必要的手写模块和生成器，再新建六个 CSV，生成直接展开式和分层代数式，最后合成 `SunCubic.lean`。核对时只统一换行符。27 份核对的 Lean 文件含复用的手写模块。`Statement.lean`、`Bridge.lean`、`Sharpness.lean` 与 `Results.lean` 由各自源码直接给出。请勿在归档目录手工运行带写入功能的生成器，否则会改变本地文件。

## 2　可选的第三种符号复算

安装 Python 环境需要网络或本地安装包。已装好 SymPy 时，无需再次安装。建议在独立虚拟环境中运行。

```console
python -m pip install -r proof/requirements-optional.txt
python -B scripts/check.py --regenerate --sympy
```

`short_check.py` 和 `sympy_check.py` 都从原式构造整数系数多项式，后者还读取三张 CSV。`motivation.py` 验证英文稿第 6 节及中文详解附录 A 的主导项计算。实测版本、结果见 [dependencies.json](dependencies.json) 和 [python-check.txt](../records/python-check.txt)。

## 3　用 Lean 重新证明

使用 [Lean 4.36.0](https://github.com/leanprover/lean4/releases/tag/v4.36.0) 和 [Mathlib 4.36.0](https://github.com/leanprover-community/mathlib4/releases/tag/v4.36.0)。项目通过 `lean-toolchain` 选定 Lean，通过 `lakefile.toml` 固定 Mathlib 完整提交号。可参考 [Mathlib 的项目说明](https://leanprover-community.github.io/install/project.html)。以下步骤要求 `lake`、Git 和 Python 在命令搜索路径上。

```console
cd proof
lake update
lake exe cache get Mathlib.Data.Nat.Choose.Basic Mathlib.Algebra.BigOperators.Intervals Mathlib.Algebra.Polynomial.Coeff Mathlib.Tactic.Ring Mathlib.Tactic.NormNum Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.FieldSimp Mathlib.Tactic.GCongr Mathlib.Tactic.LinearCombination Mathlib.Data.Rat.Cast.Order Mathlib.Algebra.Order.BigOperators.Group.Finset
lake env python -B recheck.py
```

前两项 Lake 准备命令会下载公开依赖及对应的构建缓存。仓库没有自动上传脚本。若机器已有对应的 Lean 和 Mathlib 环境并已设置 `PATH` 和 `LEAN_PATH`，在 `proof` 目录直接执行 `python -B recheck.py` 即可。随包日志来自后一方式。本次复验沿用已准备好的外部依赖，每次验证都在新目录中从源码重建本项目的模块。依赖库自身没有从零编译。

`recheck.py` 将本次临时目录放在模块搜索路径最前，逐一编译、重放并审查定理公理。五个模块按顺序为

1. `Statement.lean` 以闭区间和互补下标陈述主命题，只依赖 Mathlib。
2. `SunCubic.lean` 以单文件给出完整三次幂证明及显式严格正性公式。
3. `Bridge.lean` 逐行证明两个定义相等，推出 `Paper.main`。
4. `Sharpness.lean` 从幂次为参数的整数多项式出发，证明所有更高整数幂的统一反例。
5. `Results.lean` 在同一个定义下推出 `Paper.greatest`。

预期结果为 `PASS: all five modules rebuilt and replayed. Seven targets checked.`。每个最终定理仅依赖 `propext`、`Classical.choice`、`Quot.sound`。对照 [lean-replay.txt](../records/lean-replay.txt) 可查看完整的量词、定义与公理输出。

若要沿另两条模块化路径检查三次幂结论，继续在 `proof` 目录运行

```console
lake env python -B compact_lean/rebuild.py --replay
lake env python -B direct_lean/rebuild.py --replay
```

先运行分层版本。直接展开版本的 `SunFar.lean` 需要显著更多内存，建议逐条串行执行。两版共享卷积和边界推导，内部正性采用不同拆分。它们证明相同的三个整数定理。请分开构建，目录中有同名模块。输出见 [16 模块记录](../records/compact-replay.txt) 与 [10 模块记录](../records/direct-replay.txt)。

## 4　导出证明对象或复核随包副本

完整包的 `artifacts/Sun_cubic_export.zip` 存放一个大小为 241,702,455 字节的 `terms.ndjson`。解压后的 SHA-256 为

```text
1bf57bb7d978010c90641ea270c0a58003bdf0cb3b199b6009608fdb04cb4eeb
```

返回项目根目录运行以下命令。第一条只需要 Python 标准库，第二条还要求相应 Lean 发行版的六个可执行文件在 `PATH` 上。

```console
python -B scripts/check_terms.py --audit-only
python -B scripts/check_terms.py
```

若已用 Lake 配置环境，也可在 `proof` 目录执行 `lake env python -B ../scripts/check_terms.py`。检查器依次为 `leanchecker`、`leanchecker-paranoid`、`con-ron`、`con-leche`、`nanoda_bin` 和 `lean4lean`。完整 ZIP 的压缩包目录、解压长度和证明数据摘要均有检查。默认在系统临时目录解压，完成后清除临时副本。只做摘要、目标名和公理审计不足以验证证明项，六次运行的退出码均为零才算该步骤通过。详见 [原始记录](../records/export-replay.txt)。

轻量包或希望重新导出的读者可在 `proof` 下运行

```console
lake env python -B recheck.py --export ../fresh.ndjson
lake env python -B ../scripts/check_terms.py --file ../fresh.ndjson
```

`fresh.ndjson` 应为不存在的新文件名。导出过程中会先写临时副本，建议另留至少 1 GB 可用磁盘空间。`--file` 保留七个目标名、公理审计及六次验证，但不强制新产物采用随包文件的字节摘要。比较版本时另行计算 SHA-256。六个程序使用同一份导出，部分程序共享实现。不同检查器对生成声明的计数不同，日志分别保留了这些输出。每个程序的接受结果、实际定理的类型和公理是主要检查项。

## 5　重新排版

英文稿使用标准 LaTeX 文档类，文献条目内嵌。中文讲解使用 Typst 并从相邻文件读入附录 F 代码。以下命令从根目录执行，输出写入独立文件夹，避免更动随包版本。

```console
mkdir private-build
tectonic -X compile --untrusted --outdir private-build manuscript/sun-cubic.tex
typst compile manuscript/zh/sun-cubic-zh.typ private-build/sun-cubic-zh.pdf
```

本次英文稿由 Tectonic 0.17.0 的离线缓存编译。中文稿由 Typst 的 Python 包 0.15.2 编译，PDF 记录的排版引擎版本为 0.15.1。中文源文件指定了 New Computer Modern Math、Libertinus Serif、中文宋体、微软雅黑或思源系列字体以及 Consolas。其他字体组合可能改变分页。建议保留现有 PDF 供排版对照。

## 6　异常处理与复核边界

- 出现 `unknown module prefix 'Mathlib'` 时，先检查当前目录、Lean 版本和依赖缓存。仅从编辑器打开单个文件通常缺少模块搜索路径。
- 若标准库验证通过但 `--sympy` 出错，先核对 `python -m pip show sympy` 与实际运行的解释器。若提示摘要不一致，请在新目录解压并比较对应文件，保留失败版本以便定位。
- 若独立检查器缺失，安装匹配发行版或把它的 `bin` 目录加入当前会话的命令搜索路径。未执行某个检查器时请保留该事实。
- 日志记录了一次核验。摘要可以检测传输差异，无法单独证明作者身份、原创优先权或同行评审结论。
- 论文第 6 节的发现过程、独立整数解码程序和第 7 节比值极限未编入 Lean 定理。主定理不依赖这些补充推导。
