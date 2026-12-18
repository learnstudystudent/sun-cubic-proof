# 两个负系数否定了哪条断言

[孙智伟的论文，猜想 1.1(i) 第二句](https://arxiv.org/html/2505.02767v4#S1)及 [MathOverflow 原问题](https://mathoverflow.net/q/479301)讨论的是上升二项式多项式。令

$$
R_n^{(m)}(q)=\sum_{k=0}^n \binom{n+k}{k}^{m} q^k,
\qquad D_n^{(m)}=R_{n-1}^{(m)}R_{n+1}^{(m)}-(R_n^{(m)})^2.
$$

全称断言要求每个整数 $m\ge2$、每个中心 $n\ge1$ 及每个次数 $j\ge0$ 都有 $[q^j]D_n^{(m)}\ge0$。任意一个负系数就足以推翻它。两个例子均有在先公开出处。

## 手算只需二次项

当 $n\ge3$，三行都保留了二次项。要得到乘积中的二次项，只有三种次数组合 $(0,2),(1,1),(2,0)$。因此

$$
\begin{aligned}
[q^2]D_n^{(m)}
 &=\binom{n+1}{2}^m+[n(n+2)]^m+\binom{n+3}{2}^m\\
 &\quad-2\binom{n+2}{2}^m-(n+1)^{2m}.
\end{aligned}
$$

| 已公开的例子 | 代入公式 | 结果 |
|---|---|---:|
| [Qiping Zhou，MathOverflow 回答 513542](https://mathoverflow.net/a/513542)，$m=5,n=7$ | $28^5+63^5+45^5-2\cdot36^5-64^5$ | $-499140$ |
| [Shivam Patel，MathDB 讨论](https://mathdb.com/p/lbc3ab2b3f1d/sun-s-q-log-convexity-conjecture-for-binomial-sums-and-the-p)，$m=4,n=23$ | $276^4+575^4+325^4-2\cdot300^4-576^4$ | $-2999950$ |

## 只用整数复算

在仓库根目录用 Python 3.10 或更新版本运行 [counterexamples.py](scripts/counterexamples.py)。程序先卷积完整的三行多项式，再独立代入上述公式。结论不依赖浮点运算、网络服务或外部数学库。

~~~console
python -B scripts/counterexamples.py
~~~

## 反例的边界

- 反例否定的是所有幂次同时成立的断言。平方和三次幂的正性有[在先证明](https://doi.org/10.5281/zenodo.24438493)，本仓库另给[三次幂形式化复证](proof/Results.lean)和[统一的高次幂负性](proof/Sharpness.lean)。
- 普通二项式 $\binom nk^3$、猜想 1.1(ii) 的双重求和、以及只比较 $q=1$ 的数值问题各自需要单独的论证。一个负系数不能决定所有系数的和。
- 参见[完整逐行分类](https://github.com/learnstudystudent/math-physics-proofs/blob/main/formal/rising/RisingClass.lean)和[先例对照](https://github.com/learnstudystudent/math-physics-proofs/blob/main/formal/AUDIT.md)。这份复算不主张首次发现反例。
