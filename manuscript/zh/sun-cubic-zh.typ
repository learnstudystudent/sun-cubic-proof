#set document(title: "孙智伟猜想的三次幂情形｜三次幂二项式多项式的严格系数正性")
#let navy = rgb("#142841")
#let ink = rgb("#16263a")
#let accent = rgb("#00695f")
#let muted = rgb("#476075")
#let rule = rgb("#bbcbd0")
#let light = rgb("#eff6f5")
#let sans = ("Noto Sans SC", "Microsoft YaHei", "Libertinus Serif")
#let serif = ("Libertinus Serif", "SimSun", "Noto Serif SC")
#let face(body, size: 10pt, color: accent, weight: "medium") = text(body, font: sans, size: size, fill: color, weight: weight)
#set page(paper: "a4", margin: (left: 21mm,right: 21mm,top: 22mm,bottom: 22mm),
  header: context [
    #face[组合数学　/　形式化证明] #h(1fr) #face(size: 9pt,color: muted)[二项式多项式　·　$q$-对数凸性]
    #v(-1.5pt)
    #line(length: 100%,stroke: 0.55pt + rule)
  ],
  footer: context [
    #line(length: 100%,stroke: 0.5pt + rule)
    #v(1pt)
    #face(size: 8.6pt,color: muted)[孙智伟猜想 1.1(i) 第二句　·　三次幂情形]
    #h(1fr) #face(size: 9pt,color: muted)[#counter(page).display("1 / 1", both: true)]
  ])
#set text(lang: "zh", font: serif, size: 11.8pt, fill: ink)
#set par(justify: true, leading: 0.85em, spacing: 1.08em)
#show math.equation: set text(font: "New Computer Modern Math", size: 12pt,fill: navy)
#show math.equation.where(block: true): set block(above: 0.87em, below: 0.87em)
#show strong: it => text(font: sans, weight: "bold", fill: navy, it.body)
#show raw: set text(font: "Consolas", size: 9pt, fill: navy)
#let step(id, title) = [
  #v(0.48em)
  #face(size: 12pt, weight: "bold")[#id] #h(4pt) #face(size: 13pt,color: navy,weight: "bold")[#title]
  #v(0.06em)
]
#let top(id,title) = [
  #face(size: 10pt,weight:"bold")[#id] #v(4pt)
  #face(size: 18pt,color: navy,weight:"bold")[#title]
  #v(2pt)
]
#let note(body) = block(width: 100%,fill: light, stroke: (left: 2pt + accent),inset: (x: 11pt,y:9pt),radius: 1pt,breakable:false)[#body]
#let tag(name) = face(name,size:9.5pt,weight:"bold")
#let thead(body) = text(font: sans, size:9.3pt,weight:"bold",fill:navy,body)
#set table(stroke: (x,y) => (bottom: 0.5pt+rule), inset:(x:5pt,y:6pt),fill:(x,y) => if y==0 {light} else {none})
#show link: it => text(fill:accent,it)
#let eqno(label,body) = grid(columns:(1fr,22pt),align:(center+horizon,right+horizon),body, text(size:9pt,fill:muted)[(#label)])
#face(size: 20pt, color: navy, weight: "bold")[三次幂二项式多项式的严格系数正性]
#v(3pt)
#face(size: 12.8pt,color: accent,weight: "medium")[孙智伟 $q$-对数凸性猜想的三次幂情形]
#v(5pt)
#text(size:10.3pt,fill:muted)[匿名稿中文详解　 /　 组合恒等式与离散求和　 /　 Lean 4.36.0 形式化核验]
#v(4pt)

#note[
  *定理*　对每个非负整数 $n$，令
  $ R_(n) (q) = sum_(k=0)^n binom(n+k,k)^3 q^k , quad
    D_(n) (q) = R_(n-1)(q) R_(n+1)(q)-R_(n) (q)^2 . $
  其中差式仅对 $n >= 1$ 定义。对每个正整数 $n$ 和非负整数 $j$，有
  $ [q^j] D_(n) (q)>0 quad <==> quad 1 <= j <= 2n . $
  其他系数均为零。这就证明了该序列的 $q$-对数凸性。
]

#step[01][要证明什么]
符号 $[q^j]$ 表示取出第 $j$ 次项系数。把 $q$ 换成若干个正数，只能观察不同次项加权后的总和。本题要求每个系数单独满足不等式，而且 $n$ 没有上限。

孙智伟在文献 [1] 的猜想 1.1(i) 第二句中提出了关于所有整数指数 $m >= 2$ 的命题。本文复证 #link("https://doi.org/10.5281/zenodo.24438493")[已有的三次幂结论]。五次幂反例见 [2]。第一句涉及 $binom(n,k)$，属于另一族。

#step[02][为什么需要重新分配求和项]
取 $n=6,j=7$。把 $k$ 与 $7-k$ 配对，并把截断引起的变化归入边界组。下面的右列将修正后的贡献统一写成分母为 $361$ 的分数，表中列出分子。
#block[
 #set text(size: 10.3pt)
 #table(columns:(1.1fr,1fr,1.12fr),align:(left,right,right),
 [#thead[下标分组]], [#thead[修正前的贡献]], [#thead[修正后贡献 $times 361$]],
 [内部 $(2,5)$], [1 018 014 165 504], [55 014 349 807 501],
 [内部 $(3,4)$], [−1 210 301 568 000], [26 182 107 196 000],
 [边界 $(1,6)$ 及补入项], [590 700 781 440], [62 630 772 795 283],
 [*合计*], [*398 413 378 944*], [*143 827 229 798 784*])
]
将右下角的数除以 $361$，恰好得到 $398" "413" "378" "944$。原先为负的中间组变成了正数，三组贡献的总和保持不变。例中的计算可运行附件 `example.py` 复核。

#note[*证明路线*　先从二项式递推导出能相互抵消的差分项，再把内部项拆成平方项与正余项，最后补回边界。正文第 2 至 6 页完成证明。附录 A 至 G 解释构造、给出复算方法和两条补充证明。附录 H 讨论比值极限，附录 I 证明三次幂是最大可行整数幂。]

#pagebreak()
#top[第 1 步　/　系数展开][把两个卷积归到同一个权重]
固定正整数 $n$ 和次数 $1 <= j <= 2n$。求和时令 $k+l=j$，其中 $k,l$ 为非负整数。为避免与截断混淆，先定义任意下标都可用的二项式数
$ u_(s) (k)=binom(s+k,k), quad B_k=u_(n-1)(k), quad W_(k,l)=(B_k B_l)^3>0. $
记两个卷积的原始乘积为
$ A_(k,l)=(B_k u_(n+1)(l))^3, quad C_(k,l)=(u_(n) (k)u_(n) (l))^3. $
多项式的上限决定了各自的求和范围。令 $c_(n,j)=[q^j]D_(n) (q)$，由乘法法则有
#eqno[1][$
  c_(n,j)=sum_(k=max(0,j-n-1))^min(n-1,j) A_(k,j-k)
            -sum_(k=max(0,j-n))^min(n,j) C_(k,j-k).
$]

#step[1.1][二项式递推]
用阶乘约分即可得到三个关系，后文的换元都从这里出发。
#eqno[2][$
  n u_(n) (k)&=(n+k) B_k, \
  n(n+1)u_(n+1)(k)&=(n+k)(n+k+1)B_k, \
  (k+1) B_(k+1)&=(n+k) B_k .
$]
为突出配对时的对称性，引入
$ h=j/2, quad d=(k-l)/2, quad a=n+h, quad L=n^6 (n+1)^3 . $
于是 $k=h+d$，$l=h-d$。当 $j$ 为奇数时，$h,d$ 同为半整数。

#step[1.2][对称化]
将式 (2) 的前两行分别代入两种乘积，并记 $f(t)=(t(t+1))^3$。得到
$ L A_(k,l)=W_(k,l)n^3 f(n+l), quad
  L C_(k,l)=W_(k,l)(n+1)^3 ((n+k)(n+l))^3 . $
因此对所有 $k+l=j$，都有
#eqno[3][$
  L(A_(k,l)+A_(l,k)-2 C_(k,l))=W_(k,l) g(d),
$]
其中
$ g(d) = n^3(f(a+d)+f(a-d))-2(n+1)^3 (a^2-d^2)^3 . $
式 (3) 把两类乘积变成同一个正权重乘上偶多项式。$g(d)$ 在靠近中心的位置可以为负，接下来要利用不同下标之间的联系。

#pagebreak()
#top[第 2 步　/　相邻抵消][构造一个求和后只留下端点的修正项]
设 $b=(n+k)l=(a+d)(h-d)$，$c=(n+l)k=(a-d)(h+d)$。式 (2) 的第三行给出
$ W_(k,l) b^3 = W_(k+1,l-1) ((n+l-1)(k+1))^3 quad (l >= 1). $
令 $F$ 为任意奇多项式，定义
$ H_k = W_(k,l) c^3 F(2d-1) quad (0 <= k <= j), quad H_(j+1)=0. $
于是 $H_0=0$，且
#eqno[4][$
  H_(k+1)-H_k = W_(k,l) (b^3 F(2d+1)-c^3 F(2d-1)).
$]
当 $k=j$ 时，$l=0$ 使第一项消失，所以末项也适用。对任意整数区间求和，右边的修正量只会留下两端的差。

#step[2.1][选取三次奇多项式]
令 $u=(n+1)a$，$v=n(a+1)$。以下构造只用有理数运算。
$
  T &= u^2+u v+v^2, quad P = 24h^4 n^2 a^2, quad N = L P, \
  J &= -3h^3+7h^2 n+3h n^2-5n^3 .
$
#eqno[5][$
  F(y) = T y (24h^2 n^2 a^2 + 2h a^4 + n J (y^2-1)).
$]
记 $E(h,n,d)=P g(d)+b^3 F(2d+1)-c^3 F(2d-1)$。由式 (3)、(4) 可得
#eqno[6][$
  W_(k,l) E(h,n,d)=N(A_(k,l)+A_(l,k)-2C_(k,l))+H_(k+1)-H_k.
$]

#step[2.2][这个选择怎样起作用]
交换 $k,l$ 相当于将 $d$ 换成 $-d$。同时 $b,c$ 互换，$F$ 为奇函数，所以 $E$ 是偶函数。在 $d=0$ 处，利用 $u-v=h$，有 $g(0)=-2h a^3T$。式 (5) 中第一项恰好抵消 $P g(0)$，第二项使结果严格为正，第三项在 $y=±1$ 时消失，保留调整其他位置的自由度。
附录 A 将说明，若要求靠近截断处的内部项和边界项同时非负，主导项会对三次修正的系数施加相反的约束。这也解释了下一步的平方项。

#note[接下来分两步。第一，证明 $E$ 在所需下标处恒正。第二，确定截断时留下的端点差能否被式 (1) 中未配对的乘积补足。]

#pagebreak()
#top[第 3 步　/　内部正性][用一个平方和两份系数表证明内部项为正]
#note[*引理 1*　若整数 $k,l$ 满足 $0 <= k,l <= n$ 且 $k+l>0$，则 $E(h,n,d)>0$。其中 $h=(k+l)/2$，$d=(k-l)/2$。]

令
$ S(h,n,d)=4h^2 a^7 T (h-3d^2)^2 . $
由于 $E$ 为偶函数且 $E(h,n,0)=4h^4 a^7 T=S(h,n,0)$，可在有理系数多项式环中整除，定义
#eqno[7][$
 Q(h,n,d)=(E(h,n,d)-S(h,n,d))/(4d^2) .
$]
式 (7) 是多项式恒等式 $E=S+4d^2 Q$ 的简写。当 $d=0$ 时，原式给出 $E=4h^4 a^7 T>0$，不涉及除以零。

#step[3.1][把允许的下标写成非负变量]
由对称性，可取 $k>l$。设 $X=l$，$Y=n-k$，二者均非负。由于 $k,l$ 均为整数，剩余情形恰好分为以下两类。

*相差 1*　此时 $d=1/2$，$h=X+1/2$，$n=X+Y+1$。令
$ Q_(1) (X,Y)=2^15 Q(X+1/2, X+Y+1, 1/2). $

*相差至少 2*　再令 $Z=(k-l)/2-1>=0$，它可以是半整数。令
$ Q_(2) (X,Y,Z)=2^15 Q(X+Z+1, X+Y+2Z+2, Z+1). $

#step[3.2][检验所有系数的符号]
将式 (5)、(7) 展开并合并同类项。附录 B 给出精确的复算方法。表中“最小值”指非零单项式系数的最小值，未出现的项系数为零。
#block[
 #set text(size:10.5pt)
 #table(columns:(1fr,1fr,1fr,1.1fr,1.4fr),align:(left,right,right,right,right),
 [#thead[多项式]], [#thead[总次数]], [#thead[非零项数]], [#thead[最小值]], [#thead[常数项]],
 [$Q_1$],[14],[112],[288 768],[9 820 764],
 [$Q_2$],[15],[768],[393 216],[90 593 427 456])
]
两张表都有正的常数项，其他系数非负。因此两种情形下 $Q>0$，从而 $E=S+4d^2Q>0$。引理 1 得证。#h(1fr)$square.stroked$

#pagebreak()
#top[第 4 步　/　区间求和][把内部结果还原到目标系数]
若整数区间 $I={p,p+1,dots,r-1}$ 满足 $0<=p<=r$ 且 $p+r=j+1$，则映射 $k mapsto j-k$ 在区间内交换下标。对式 (6) 求和，记 $l=j-k$，得到
#eqno[8][$
  2N sum_(k in I) (A_(k,l)-C_(k,l))
    = sum_(k in I) W_(k,l) E(h,n,d) - H_r + H_p .
$]
这里利用了 $C_(k,l)=C_(l,k)$，以及 $sum_(k=p)^(r-1) (H_(k+1)-H_k)=H_r-H_p$。当 $p=r$ 时两边都为零。

#step[4.1][低次范围 $1 <= j < n$]
两组卷积都在 $I={0,dots,j}$ 上求和。由 $H_0=H_(j+1)=0$ 及引理 1，
$ 2N c_(n,j) = sum_(k=0)^j W_(k,j-k) E(h,n,k-h)>0 . $
因为 $N>0$，低次范围的每一项都严格为正。

#step[4.2][截断范围 $n <= j < 2n$]
暂设 $n>=2$。写 $j=n+x$，其中 $0<=x<n$，再取 $I={x+1,dots,n-1}$。原卷积的两端不再一致。式 (1) 给出
$ c_(n,j)=sum_(k in I)(A_(k,l)-C_(k,l))+U, $
$ U=A_(x,n)+V-2C_(n,x), quad V=cases(0 & quad x=0, A_(x-1,n+1) & quad x>=1). $
其中 $A_(x,n)$ 一定存在，$V$ 只在 $x>=1$ 时补入，两个被减去的端点项因对称而相等。由式 (4) 所用的递推及 $F$ 的奇性，
$ H_(x+1)=W_(x,n)((n+x)n)^3 F(x-n+1)=-H_n . $
代回式 (8) 得到
#eqno[9][$
  N c_(n,j) = 1/2 sum_(k in I) W_(k,l) E(h,n,d) + (N U-H_n).
$]
#note[若 $j=2n-1$，则 $I$ 为空。此时 $F(0)=0$，$H_n=0$，式 (9) 仍成立。因此需要证明边界项 $N U-H_n$ 本身严格为正。]

#pagebreak()
#top[第 5 步　/　截断边界][补回换入的项并完成证明]
令 $t=2h-1=n+x-1$。在 $n>=2$、$0<=x<n$ 时，$t>=1$。由式 (2) 可得
$
  L A_(x,n) &= W_(n,x) n^3 (2n(2n+1))^3, \
  L C_(n,x) &= W_(n,x) (n+1)^3 (4n h)^3, \
  t^3 L V &= W_(n,x) n^6 (4(2n+1)x)^3 .
$
第三行在 $x=0$ 时两边均为零。若 $x>=1$，则 $t B_(x-1)=x B_x$，并且
$ u_(n+1)(n+1) = 2u_(n+1)(n) = (4(2n+1))/(n+1) B_n . $
将这两式相乘再取三次幂即得第三行。又有 $H_n=W_(n,x)(2n h)^3 F(2(n-h)-1)$。因此
#eqno[10][$
 t^3 (N U-H_n) = W_(n,x) G(h,n),
$]
其中 $x=2h-n$，边界多项式为
$
 G(h,n) &= t^3 P (n^3 (2n(2n+1))^3 - 2(n+1)^3 (4n h)^3) \
        & quad - t^3 (2n h)^3 F(2(n-h)-1) + P n^6 (4(2n+1)x)^3 .
$

#step[5.1][第三份系数表]
设 $X=x$，$Y=(n-x-1)/2$，则 $h=X+Y+1/2$，$n=X+2Y+1$。定义
$ B(h,n)=G(h,n)/(8h^3 n^2), quad
 Q_3=2^15 B(X+Y+1/2,X+2Y+1). $
整除及展开由附录 B 核实。$Q_3$ 有 125 个非零系数，全为正，且包含
$ 268" "959" "744 X^3 + 77" "856" "768 Y^3 . $
由于 $X,Y>=0$ 且 $X+2Y=n-1>0$，有 $G>0$。由式 (9)、(10) 得 $c_(n,j)>0$。

#step[5.2][其余次数]
令 $M_n=binom(2n,n)$。最高次项满足
$ c_(n,2n)=M_n^6 ( (1 + 1/((n+1)(2n-1)))^3 -1 ) >0, $
因为 $(M_(n-1) M_(n+1))/M_n^2=1+1/((n+1)(2n-1))$。另有 $D_(1) (q)=11q+152q^2$。常数项为 $1-1=0$，高于 $2n$ 次的系数均为零。定理得证。#h(1fr)$square.stroked$

#pagebreak()
#top[附录 A　/　构造动机][三次修正项从何而来]
正文已经给出了精确证明。本页回到构造阶段，说明如何缩小待定系数的搜索范围。以下只用多项式主导项来寻找候选式，最终的正性由正文的精确恒等式保证。

#step[A.1][内部约束与边界约束]
在式 (5) 中，暂将 $2h a^4$ 换成 $2 sigma h a^4$，将 $J$ 换成未知的三次齐次式 $J_(0) (h,n)$。记 $beta=J_(0) (1,1)$。在靠近边界的位置，取 $h=s^2$，$n=s^2+z s$，$d=rho s$，其中 $z>0$，$0<=rho<=z$。展开后 $E,G$ 的次数分别至多为 30、37。令 $w=rho^2$，有
$
  [s^30] E &= 768 p(w), \
  p(w) &= 8 sigma +(3 beta -30-24 sigma) w +(78-3 beta) w^2, \
  [s^37] G &= 6144 z ((24-8 sigma)+(2-beta) z^2).
$
为了使该构造对整个区域有效，这些主导项必须非负。取满足 $0<=rho<z$ 的有理 $z,rho$，再令 $s$ 沿其分母的公倍数趋向无穷，就可保持 $k,l,n$ 为整数。由连续性可以对所有允许的实参数作此检验。

由于 $z$ 可任意大，边界式要求 $beta<=2$。内部取 $w=1/3$，有 $p(1/3)=(2 (beta-2))/3$，因此 $beta>=2$。可见 $beta=2$。此时 $p$ 在正半轴的内点 $1/3$ 取零，故 $p'(1/3)=24(1-sigma)=0$，给出 $sigma=1$。于是
$ p(w) = 8 (1-3w)^2 . $
这一步揭示了式 (7) 中平方因子 $(h-3d^2)^2$ 的来源。

#step[A.2][把边界处的选择延伸到全部下标]
取 $sigma=1$，给 $h,n,d$ 分别赋权 $2,2,1$，保留 $E$ 中权重为 30 的部分。其 $d^4$ 系数为
$ 144h^2 n^4 a^4(-J_0+16h^2 n+12h n^2-2n^3). $
令括号等于 $3a^3$，恰好得到正文的 $J$，并满足 $J(1,1)=2$。代回后，权重为 30 的部分等于
$ 12h^2 n^2 a^7 ((a h)^2-24h^2 n d^2+36n^2 d^4). $
括号可写成 $a^2(h-3d^2)^2+6h(n-h)^2d^2+9(n-h)(3n+h)d^4$，故对 $n>=h>=0$ 非负。余下低权重项的符号仍需检验，这一步由引理 1 和第三份系数表完成。

#pagebreak()
#top[附录 B　/　精确复算][三份系数表如何独立核对]
#step[B.1][以指数三元组收集系数]
把多项式表示成“指数三元组对应整数系数”的有限表。相加时合并相同的三元组，相乘时将指数逐项相加、系数相乘，再累加到新表中。例如 $X^2Y$ 与 $7Y Z^3$ 的乘积写入 $(2,2,3)$，增量为 $7$。

按式 (5) 至 (7) 和式 (10) 构造 $E,S,G$。对 $E-S$ 的每个非零项，将 $d$ 的次数减 2、系数除以 4。对 $G$ 的每个非零项，将 $h,n$ 的次数分别减 3 和 2、系数除以 8。逐项检查不出现负指数或非零余数，得到含 157 项的 $Q$ 和含 82 项的 $B$。还可乘回去核对原式，两者总次数都不超过 15。

#step[B.2][换元时消去所有分母]
若 $p(h,n,d)=sum c_(i j k) h^i n^j d^k$，定义
$ cal(T)_(p) (u,v,w)=sum c_(i j k) 2^(15-i-j-k) u^i v^j w^k. $
这恰好是 $2^15 p(u/2,v/2,w/2)$。以下各行取对应的 $p,u,v,w$，逐项相乘再合并即可。第三行中的多项式 $B$ 只用两个变量。
#block[
 #set text(size:10.5pt)
 #table(columns:(0.75fr,0.6fr,1.65fr,1.7fr,0.85fr),align:center,
 [#thead[结果]], [$p$], [$u$], [$v$], [$w$],
 [$Q_1$],[$Q$],[$2X+1$],[$2X+2Y+2$],[$1$],
 [$Q_2$],[$Q$],[$2X+2Z+2$],[$2X+2Y+4Z+4$],[$2Z+2$],
 [$Q_3$],[$B$],[$2X+2Y+1$],[$2X+4Y+2$],[$0$])
]
下表的系数总和用于复算对照。符号检验逐项进行，不能只检验总和。
#block[
 #set text(size:10.5pt)
 #table(columns:(1fr,1fr,1fr,2.1fr),align:(left,right,right,right),
 [#thead[结果]], [#thead[非零项]], [#thead[负系数]], [#thead[全部系数总和]],
 [$Q_1$],[112],[0],[14 379 592 963 212],
 [$Q_2$],[768],[0],[406 305 643 900 207 104],
 [$Q_3$],[125],[0],[1 842 872 669 962 240])
]

#note[附件中的 #raw("python verify.py") 不依赖第三方库。#raw("python sympy_check.py --csv") 使用另一套符号多项式运算，逐项核对三份 CSV。两者都不需要给 $n$ 指定最大值。]

#pagebreak()
#top[附录 C　/　形式化核验][如何确认程序证明的就是第一页的定理]
#step[C.1][用两种记号写同一个命题]
#raw("Statement.lean") 只导入 Mathlib。它在整数多项式环内对闭区间 $0<=k<=r$ 求和，把 $binom(r+k,r)^3$ 作为单项式 $q^k$ 的系数。取中间行的下标 $n=a+1$，其中 $a$ 为任意自然数，就不必在自然数中作可能截断的减法。
#block[
 #set text(size:10.1pt)
 #table(columns:(1.3fr,1.5fr), align:(left,left),
 [#thead[证明文件中的定理]], [#thead[在 $n>=1$、$j>=0$ 时的断言]],
 [#raw("SunCubic.sun_cubic")], [$c_(n,j)>=0$],
 [#raw("SunCubic.sun_cubic_strict")], [$c_(n,j)>0 <==> 1<=j<=2n$],
 [#raw("SunCubic.sun_cubic_zero")], [$c_(n,j)=0 <==> j=0$ 或 $j>2n$])
]
#raw("SunCubic.lean") 用 $binom(r+k,k)$ 和从 0 起的 $r+1$ 项定义相同行。其末尾的 #raw("sun_cubic_explicit") 直接写出求和式。#raw("Bridge.lean") 用二项式对称性、求和区间等价和单项式恒等式证明两套行定义相同，再以 #raw("Paper.main") 一次给出上表三条结论。

#step[C.2][检查的范围与限度]
直接展开版有 10 个模块，附录 D 的分层版有 16 个模块。两者都用 Lean 4.36.0 和 Mathlib 4.36.0 证明主定理。半整数计算先在有理数上完成，最后逐系数转回整数。Lean 在证明内部验证多项式恒等式及正性，无需读入 CSV。

单文件版采用分层证明。它连同命题文件及等价证明一起重新编译，并由 #raw("leanchecker") 逐模块重放。将上述五个定理和附录 I 的两个定理连同依赖导出后，六个检查程序均接受同一份证明对象。导出中公理只有 #raw("propext")、#raw("Classical.choice") 和 #raw("Quot.sound")。复验日志见 #raw("records/")，命令见 #raw("docs/REPRODUCIBILITY.md")。

附录 A 的构造推导、附录 G 的解码算法和附录 H 的极限论证另行给出。OpenAI Codex 参与了修正项搜索、推导、程序开发、形式化与写作。本文未主张发表优先权。

#step[C.3][原始出处]
#block[
 #set text(size:10.2pt)
 [1] Zhi-Wei Sun. #emph[A family of polynomials and related congruences and series]. Frontiers in Combinatorics and Number Theory, 2 (2026), 1–22. #link("https://doi.org/10.3934/fcnt.2026009")[期刊原文]。见 #link("https://arxiv.org/html/2505.02767v4")[arXiv 版猜想 1.1(i) 第二句]。

 [2] Zhi-Wei Sun. #link("https://mathoverflow.net/q/479301")[MathOverflow 问题 479301]。Qiping Zhou 在 #link("https://mathoverflow.net/a/513542")[回答 513542] 中给出 $m=5,n=7$ 时二次项为 $-499140$ 的反例。
]

#pagebreak()
#top[附录 D　/　统一的内部正性证明][把最大的系数表拆成两个平方]
当 $k>l$ 时，取 $z=d>=1/2$，$X=l/z$，$Y=(n-k)/z$。这给出 $h=z(X+1)$ 和 $n=z(X+Y+2)$。将式 (7) 中的 $Q$ 按总次数分成 11 到 15 次的五个齐次部分。记
$
 Q(z(X+1),z(X+Y+2),z)=z^11 sum_(i=0)^4 H_(i) (X,Y) z^i .
$
本页重新使用 $H_i$ 表示二变量系数多项式，$U,V$ 也仅指本页定义的两个多项式。$H_3$ 中有 20 个负系数。将所有负项变号后相加，其中 $X$ 次数为 0 且 $Y$ 次数为 7 至 10 的四项记为 $V$，其余十六项记为 $U$。设
$
 L_0 &= 2H_0+H_1, quad M_0=H_1, quad B_0=H_3+U+V, \
 A_0 &= 58H_2-29U-24V, quad C_0=48H_4-24U-29V .
$
展开这七个二变量多项式，各表的非零系数均为正。它们的系数统计如下。
#block[
 #set text(size:10.1pt)
 #set table(inset:(x:3pt,y:5.2pt))
 #table(columns:(1.5fr,1fr,1fr,1fr,1fr,1fr,0.85fr,0.9fr),align:(left,right,right,right,right,right,right,right),
 [#thead[多项式]],[$L_0$],[$M_0$],[$A_0$],[$B_0$],[$C_0$],[$U$],[$V$],
 [非零项数],[88],[88],[101],[91],[101],[16],[4],
 [最小正系数],[198],[198],[5 046],[18],[192],[222],[5 520])
]
#step[D.1][正性恒等式]
用上面的定义直接展开右边，得到
$
 1392 sum_(i=0)^4 H_i z^i
  &=696 L_0 + 696(2z-1) M_0 \
  &quad + z^2 (24A_0+1392z B_0+29z^2 C_0) \
  &quad + z^2 (696 U dot (z-1)^2 + V dot (29z-24)^2).
$
这两个平方来自一次配方。若 $a-b z+c z^2$ 中 $a,b,c>0$，可抽出 $b/(2r) dot (r z-1)^2$，前提是 $b/(2a)<=r<=(2c)/b$。对 $U$ 中的十六项取 $r=1$，对 $V$ 中的四项取 $r=29/24$。系数表检验了抽取后余下的项均非负。

由于 $L_0$ 的常数项为 $523" "046$，且 $X,Y>=0$，第一项严格为正。其余各项均非负，所以 $Q>0$。

#note[*复验*　此法把 $k-l=1$ 和 $k-l>=2$ 合并。运行 #raw("python compact.py") 即可检查上面的恒等式。#raw("compact_lean/CompactAlt.lean") 给出同一推导的形式化版本。]

#pagebreak()
#top[附录 E　/　逐组核算][29 个负系数怎样被补足]
另取 $X=l$，$Y=n-k$，$z=d>=1/2$。不作附录 D 的除法，直接展开 $Q(X+z,X+Y+2z,z)$，共得 477 项。对每个负项 $-b X^i Y^j z^k$，分两类配组。表中三元组 $(i,j,k)$ 是指数，和正文求和下标无关。

#step[E.1][九个一次式]
当 $i+j+k=11$，配上 $z$ 次数高一次的正项。所得 $X^i Y^j z^(k) dot (c z-b)$ 非负。下表各列均满足 $c>=2b$，而 $z>=1/2$。
#block[
 #set text(size:9pt)
 #set table(inset:(x:2pt,y:4pt))
 #table(columns:(0.58fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr),align:center,
 [$i$],[6],[7],[8],[8],[9],[9],[10],[10],[11],
 [$j$],[0],[0],[0],[1],[0],[1],[0],[1],[0],
 [$k$],[5],[4],[3],[2],[2],[1],[1],[0],[0],
 [$b$],[451823],[528234],[280128],[94248],[84544],[29736],[14064],[2976],[1008],
 [$c$],[27649971],[13826316],[5001300],[7659576],[1290864],[1469072],[228736],[170592],[25344])
]
#step[E.2][二十个二次式]
当 $i+j+k=14$，配上 $z$ 次数低一次和高一次的两项，得到 $X^i Y^j z^(k-1) dot (a-b z+c z^2)$。检验 $4a c-b^2>0$ 即可。各行 $k=14-i-j$。
#block[
 #set text(size:9.4pt)
 #set table(inset:(x:4pt,y:4.1pt))
 #let celltab(data) = table(columns:(0.5fr,0.5fr,1.35fr,1.35fr,1.35fr),align:right,[$i$],[$j$],[$a$],[$b$],[$c$],..data.map(t=>str(t)))
 #grid(columns:(1fr,1fr),gutter:10pt,
  celltab((0,4,4646311,1516572,11260308, 0,5,2619797,2898738,7060068, 0,6,1192573,2192712,3176634, 0,7,434093,990120,1028454, 0,8,118902,286230,234984, 0,9,22383,52263,36060, 0,10,2535,5520,3339, 0,11,129,258,141, 1,5,21031094,5947794,42086772, 1,6,8463934,6260580,16325892)),
  celltab((1,7,2561050,2777904,4437324, 1,8,553791,706377,821628, 1,9,78462,104337,97122, 1,10,6264,8010,6378, 1,11,198,222,162, 2,6,22730900,2719446,36734562, 2,7,5729333,1940424,8333406, 2,8,979803,437499,1238823, 2,9,103023,43005,111225, 2,10,5544,1038,5103)))
]
最小的 $4a c-b^2$ 为 $4 dot 129 dot 141-258^2=6192$。配组只在同一 $(i,j)$ 下进行，所用次数为 11、12 和 13、14、15，故各组没有重复使用正项。剩余 $477-2 times 9-3 times 20=399$ 个系数全正，其中 $49039 z^11>0$。这给出第三种内部证明，可由 #raw("grouped.py") 复算。

#pagebreak()
#top[附录 F　/　自包含复算代码][用短程序重建正文的三张表]
下列 Python 代码只需 SymPy。程序在整数系数多项式环中展开，保留三个独立变量，不用任何外部数据或预先生成的系数表。每次换元都乘以 $2^15$，因此出现分母时会由整数多项式的类型检查发现。

#block(fill: rgb("#f1f5f7"), width:100%,inset: (x:9pt,y:9pt),breakable:false)[
#set par(leading: 0.34em,justify:false)
#show raw: set text(font:"Consolas",size:9.3pt)
#raw(read("short_check.py"),block:true)
]
#step[F.1][怎样读输出]
输出的三列依次为非零项数、最小正系数和常数项。前两张表的常数项为正。第三张表的常数项为零，代码单独检查了 $X^3$ 和 $Y^3$ 的系数为正。程序中的乘回检查也验证了两次整除。
#note[这一页只复核系数表。完整求和、上下界与整数定理的复核见附录 C。保留运行时断言，使用 #raw("python short_check.py")。]
#pagebreak()
#top[附录 G　/　整数复算][为什么一个大整数可以记录全部系数]
英文稿附录 B 的 #raw("digits.py") 只用整数。它把三元多项式的每个单项式放在大整数的一个固定位置。要从结果读回系数，必须排除两个风险，即不同单项式占用同一位置，或某个系数的绝对值过大而产生进位。

#step[G.1][先界定次数与系数]
式 (7) 的分子关于 $d$ 为偶式，且在 $d=0$ 时为零，故含因子 $d^2$。其中 $P,S$ 和 $(2d±1)^2-1$ 都是 4 的倍数。余下部分
$ 2h a^4 T (b^3(2d+1)-c^3(2d-1)) $
也是 4 的倍数，因为 $b-c=-2n d$。故 $Q$ 的系数均为整数。$P$ 与 $(2n h)^3$ 均含 $8h^3 n^2$，故 $B$ 也有整数系数。由 $E,S,G$ 的总次数上界依次为 17、17、20，可知 $Q,B$ 总次数至多为 15。

记 $norm(p)_1$ 为多项式全部系数绝对值之和。乘法展开给出 $norm(p q)_1<=norm(p)_1 norm(q)_1$。若 $norm(y)_1<=w$，由式 (5) 有
$ norm(F(y))_1 <= K(w)=37w (96+32+18(w^2+1)). $
这里 $norm(T)_1<=37$、$norm(J)_1<=18$。再用 $norm(g)_1<=5456$、$norm(b)_1,norm(c)_1<=6$，得到
$
 norm(E-S)_1 &<=96 dot 5456+432 K(3)+4 dot 2^7 dot 37 dot 16 <2^25, \
 norm(G)_1 &<=27(96(216+1024)+8K(5))+96 dot 36^3 <2^25.
$
除以指定单项式不会增大此界。换元时每个代入式的范数至多为 6，再乘 $2^15$，每个系数的绝对值都小于 $2^15 dot 6^15 dot 2^25 < 2^79$。

#step[G.2][逐位恢复带符号的整数]
取 $b_0=2^96$，令 $X=b_0$、$Y=b_0^16$、$Z=b_0^256$。单项式 $X^i Y^j Z^k$ 占用第 $i+16j+256k$ 位。由于每个指数在 0 到 15 之间，这 4096 个位置各有唯一的三元组。

每次取模 $b_0$ 的余数。若余数不小于 $b_0/2$，就减去 $b_0$ 并给商加 1。所得带符号余数落在 $[-b_0/2,b_0/2)$，由上述绝对值界可知它恰好是原系数。对修正后的商重复操作，最后检查商为零。任何负系数都会在所在位置被检出。

#note[*交叉核对*　英文稿附录 B 的整数程序和本册附录 B 所述的稀疏多项式程序给出的 1005 个非零项逐项相符。运行 #raw("python -B scripts/check.py") 可同时复算两条路径。]

#pagebreak()
#top[附录 H　/　一个应用][正实数处的相邻比值增大到多少]
#note[*推论*　对固定的实数 $q>0$，从 $n=0$ 起，相邻比值 $frac(R_(n+1) (q), R_(n) (q))$ 严格递增，每一项都严格小于其极限
$
 Lambda(q)=cases(
 (1-q^(1/3))^(-3) & 0<q<1/8,
 64q & q>=1/8.
 )
$
两段在 $q=1/8$ 时都给出 8。例如 $q=1$ 时，序列以 $1,9,244,9065$ 开始，相邻比值趋向 64。]

#step[H.1][先求增长率]
主定理给出 $D_(n) (q)>0$，除以 $R_(n-1)(q) R_(n) (q)>0$ 即得比值严格递增。令 $r=q^(1/3)$、$b_(n,k)=binom(n+k,k) r^k$。若 $M$ 是 $0<=k<=n$ 内最大的 $b_(n,k)$，则
$ M^3 <= R_(n) (q) <= (n+1) M^3. $

现取 $n>=1$、$1<=k<=n$，令 $p=k/(n+k)$。二项分布中恰有 $i$ 次成功的概率为 $w_i=binom(n+k,i)p^i (1-p)^(n+k-i)$。由于
$ w_(i+1)/w_i = ((n+k-i)p)/((i+1)(1-p)) $
在 $i=k-1$ 时大于 1，在 $i=k$ 时小于 1，且随 $i$ 递减，$w_k$ 为最大值，故 $1/(n+k+1)<=w_k<=1$。记 $x=k/n$，移项得
$
 e^(n phi(x))/(2n+1) <= b_(n,k) <= e^(n phi(x)), quad
 phi(x) = (1+x) log(1+x)-x log x+x log r .
$
约定 $0 log 0=0$，上式在 $k=0$ 时也成立。连续函数 $phi$ 在网格 ${0,1/n,dots,1}$ 上的最大值趋向区间 $[0,1]$ 上的最大值。两边取 $n$ 次方根并夹逼，得到 $root(n,R_(n) (q)) -> exp(3 max_([0,1]) phi)$。

#step[H.2][临界点为何是八分之一]
$phi'(x)=log(r(1+x)/x)$ 严格递减。若 $r<1/2$，最大值在 $x=r/(1-r)$ 处取得，等于 $-log(1-r)$。若 $r>=1/2$，最大值在截断点 $x=1$ 处取得，等于 $log(4r)$。所以增长率恰为上式的 $Lambda(q)$。

最后，前 $n$ 个相邻比值的对数平均为 $frac(log(R_(n) (q)),n)$，因为 $R_(0) (q)=1$。递增序列与其算术平均有相同的广义极限。这里平均值收敛于 $log Lambda(q)$，故比值收敛于 $Lambda(q)$。严格递增保证每个有限项都达不到极限。#h(1fr)$square.stroked$

#pagebreak()
#top[附录 I　/　指数的上界][为什么三次幂是最大的可行整数幂]
#note[*命题*　将幂次 3 改为任意整数 $m>=4$，记新多项式为 $R_n^((m))$。对每个 $n>=23$，差式 $R_(n-1)^((m)) R_(n+1)^((m))-(R_n^((m)))^2$ 的二次项系数都严格为负。由此与主定理可知，满足孙智伟所问性质的最大整数指数是 3。]

Zhou 已给出五次幂反例，见 [2]。Patel 的 #link("https://mathdb.com/p/lbc3ab2b3f1d/sun-s-q-log-convexity-conjecture-for-binomial-sums-and-the-p")[MathDB 帖文第 (6) 至 (16) 式] 给出了四次幂分解和对每个固定高次幂的渐近论证。下面用关于指数的归纳法给出统一的下标界。

#step[I.1][同时递推三个量]
本页令 $x=n+1>=24$，并重新记
$ a=x(x-1), quad b=(x+1)(x+2), quad c=x(x+1), quad d=2(x^2-1), quad s=2x^2 . $
每行 $r>=2$ 的前三项系数为 $1,(r+1)^m,((r+1)(r+2)/2)^m$。将目标二次项系数乘以 $2^m$，得到 $U_m=a^m+b^m-2c^m+d^m-s^m$。辅助量取为
$ T_m=(s-b)b^m-(s-c)c^m, quad F_m=(s-a)a^m+(s-b)b^m-2(s-c)c^m. $
利用 $a+b-2c=2$，直接展开得
$
 T_(m+1)&=c T_m+(b-c)(s-b)b^m, \
 F_(m+1)&=a F_m+2(c-a)T_m+2(s-b)b^m, \
 U_(m+1)&=s U_m-F_m-(s-d)d^m.
$
因为 $0<a<c<b<s$ 和 $0<d<s$，一旦有 $T_m,F_m>=0$ 且 $U_m<0$，三条不等式就同时对 $m+1$ 成立。

#step[I.2][验证起点和最小统一界]
在 $m=4$ 时，展开得 $T_4=2(x+1)^5 P_T$、$F_4=2(x+1) P_F$、$-U_4=8(x+1)P_U$，其中
#block[
 #show math.equation: set text(size: 11.2pt)
 $
 P_T &=3x^4-4x^3-24x^2-40x-16, \
 P_F &=11x^7-23x^6-147x^5-333x^4-404x^3-280x^2-104x-16, \
 P_U &=x^5-22x^4-30x^3-15x^2-8x-4 .
 $
]
三式在 $x=24$ 的值依次为 $925232$、$44769081392$、$239996$。各式除以最高次幂后，余下各项都是负常数乘以 $x$ 的负次幂，所以商在正半轴递增。这就证明了起点，归纳完成。#h(1fr)$square.stroked$

四次幂在 $n=22,23$ 时的二次项系数依次为 $1119504,-2999950$，故 23 是该系数的最小统一界。#raw("Sharpness.above_cubic") 与 #raw("Paper.greatest") 形式化了上述负性和最大指数。本文未判定二次幂情形。
