# 简单环修正项的 Lean 4 证明

ATG · Q29 · 第 26 篇独立分题 · 2026 年 12 月 30 日

**修订说明**　[独立前提审查](REVIEW.md)发现并修补了有限处同刻异标签的费用问题。可从 [Review.audited](Ring/Review.lean#L92) 用原文有限交错和、有效删点和 Artin 插值推导主公式。旧工程及原稿均保留。

**以两篇上游论文的指定结果为前提，环稿的主公式、推论和算例都已在 Lean 4.19 中推出。** 适用对象是一条经过所有轴的简单环及其删边子图，环长 $N\ge 3$ 任意。环外厚度可以非零，只要求其谱包为零。计算宽度时仍须保留每一条边的两端质量。

[主定理](Ring/Main.lean#L70) · [数学推导](PROOF.md) · [逐项前提和原文](SOURCES.md) · [复验说明](VERIFY.md) · [内核日志](report/replay.log)

令 $p_1,\ldots,p_{N-1}$ 顺序连接相邻顶点，$z$ 从第一个顶点指向末顶点。令 $P=p_1*\cdots*p_{N-1}$。匹配和 $\mathfrak m$ 使用完整调整宽度，$\lambda$ 为参考矩形的截面长度。结论为

$$
\begin{aligned}
 \chi(D)&=\lambda\big(\mathfrak m(D)-T_N\big),\\
 T_N&=\mathcal E(P+z)-\mathcal E(P)-\mathcal E(z)\\
 &=\operatorname{Re}\sum_{\rho,\gamma}
   \operatorname{tr}\big(\widehat z_{\rho,\gamma}^{\,*}
   \widehat p_{N-1,\rho,\gamma}\cdots\widehat p_{1,\rho,\gamma}\big).
\end{aligned}
$$

[`Manuscript`](Ring/Main.lean#L38) 同时断言全次数欧拉级数的和、两种修正量相等、**复迹绝对收敛**及式（3）的界。矩阵来自积分，零点按解析重数计入。Lean 中环长写为 `n+3`，三角形对应 `n=0`，四边形对应 `n=1`。

## 回到三角形问题

第一卷[删点段落的例子](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L9477-L9486)问到零宽度、三条边能量都为 $E$ 的情形。这时匹配和为零，结论为 $\chi=-\lambda B(p_{12}*p_{23},p_{13})$。这项需要三条边在同一谱位置上的矩阵信息。

可以直接比较原文提出的两个候选值。设 $\lambda>0$ 且 $E>0$。[三角形展开](Ring/Consequences.lean#L43)给出

$$
\begin{aligned}
 \chi/\lambda=0 &\iff T_3=0,\\
 \chi/\lambda=2E^{3/2} &\iff T_3=-2E^{3/2}.
\end{aligned}
$$

第二行是[所有边都取正平方根的行列式](Phase/Choose.lean#L32)给出的值。两个条件都不满足时，两个候选值都不适用。

[孤立零点的三角形](Ring/Rows.lean#L20)给出直接检验。在第 8 节指定的上游存在数据下，令 $\lambda=1$，取同一个正零点的重数 $m_0>0$，三条边能量均为 $m_0$。把闭边分别平移 $0$ 和 $\pi/\omega$，每次重新调极点使全部宽度为零。欧拉数分别是 $-2m_0$ 和 $+2m_0$。第一种取值严格为负，直接排除了原文的两个候选值。两次计算还说明，同一组宽度和逐边能量无法确定答案。这也解释了全正平方根行列式为何只能在[特定条件](Phase/Choose.lean#L81)下适用。

## 五项收尾结果

| 范围 | 现在能直接调用的结果 |
|---|---|
| 任意带符号厚度的卷积与极化 | [允许的剖面恰好等价](Ring/Admissible.lean)、[真实乘积测度积分](Conv/Integral.lean#L59)、[傅里叶反序](Conv/Fourier.lean#L40)、[路径极化](Conv/Polar.lean#L46)。 |
| 复迹求和和方向约定 | [先绝对收敛再取实部](Trace/Absolute.lean#L84)、[扣除条件的符号](Ring/Main.lean#L83)、[任意轴序](Trace/Manuscript.lean#L102)、[旋转与反向](Trace/Manuscript.lean#L75)。 |
| 换到更高的共同数域层 | [真实数域塔](Ring/Levels.lean#L74)上证明旧型重数相同、新型为零、宽度和匹配和不变。[环序和升层可交换](Ring/Transport.lean#L60)。 |
| 四边形和一般环的推论 | [三角形及四边形展开](Ring/Consequences.lean#L27)、[式（12）](Ring/Square.lean#L73)、[式（13）](Ring/Sharp.lean#L66)、[相位与实根性](Ring/Consequences.lean#L58)、[偶环和奇环的上同调次数与长度](Ring/Degrees.lean)。 |
| 孤立零点算例 | [任意长度的平移公式](Ring/Example.lean#L31)、[3 至 6 边逐行推论及一般存在性](Ring/Rows.lean)。对同宽、同逐边能量的两组有效边，修正量和欧拉数均不同。 |

**式（11）还能加强。** [`Difference.all_boxes`](Ring/AllBoxes.lean#L66) 证明固定环外厚度与全部单轴极点时，余项 $C=\chi-\lambda\mathfrak m$ 的全环混合差分对任意带符号增量 $d$ 都等于 $-\lambda T_N(d)$。这是从式（2）得到的推论。证明式（2）本身只用分离的半线测试。

## 结论的边界

[上游输入清单](SOURCES.md)区分主定理、加强推论与算例。两篇原文的框架存在性、解析延拓、零点条件和若干算术定理作为显式参数传入。独立回放检查的是给定这些参数后的推导。没有重建上游算术范畴，也没有重新证明强 BSD。

**一个已修补的问题。** 旧的 `convolve` 只为非负紧支切口设计。取 $p(t)=e^{-t/2-t^2}$，在单元素群上，旧定义对 $(-p,p)$ 给零，实际卷积处处负。[Lean 反例](Ring/Gaussian.lean#L73)已通过。主公式改用对全部有符号剖面成立的 `RingPaper.conv`。二者在旧定义的有效范围内相同。

原先三个接口已分别由[切口传递](Slots/Original.lean)、[定量插值](Pad/Direct.lean)、[复形上的三个字段](Axis/CellThird.lean#L71)接入。本次相对于 336 模块版修改 4 个实现或测试模块和 2 个导入入口，新增 2 个模块，另有独立审查程序。审计没有发现把环结论作为前提的依赖。对原文假设的数学解读仍可由读者逐项复核。

## 使用方法

只需环公式时可 `import Ring.Main`。包含全部应用时可 `import Ring`。`Rings` 另含历史和本轮诊断例。工程自带项目源码，不携带 Lean 或 Mathlib 的副本。

~~~sh
cd outputs/lean4-rings-reviewed
shasum -a 256 -c project.sha256
python3 verify.py --jobs 4 --mutations \
  --references "$HOME/.local/share/atg-lean/library-436/upstream" \
  --manuscript ../sac-cycles/README.md
~~~

[最小调用示例及独立复验](VERIFY.md) · [原环稿](../sac-cycles/README.md)
