# 从切口比较到带符号环公式

[本次逐项独立审查及守卫修补](REVIEW.md) · [首页](README.md) · [前提与原文位置](SOURCES.md) · [验证方法](VERIFY.md)

用 $N=n+3$ 表示环长。以下所有恒等式均在固定环长下证明。长度与谱数据属于同一个框架。Lean 入口在 [`RingPaper`](Ring/Main.lean) 下。

## 1　确定常数的符号

先从[全轴对除子](Axis/CellDivisor.lean)构造有界上同调对象的有限代表。将它们的交错长度求和得 $\chi$。删点时只删匹配图中的点，剩余宽度仍由原除子的全部极点和全部边给出。

| 环稿中的环节 | 对应推导 |
|---|---|
| §3 式（4）、（5） | [正增量拆分和复合](Axis/CellSigned.lean)、[匹配多项式与三条性质](Axis/CellThird.lean)、[独立的小边估计](Axis/CellSmall.lean)。小边使用共同宽度的两侧森林夹逼。 |
| §4 式（6）、（7） | [混合差分的计数](ATG/Matching.lean)与[删轴增量](ATG/Corner.lean)。全环有两种有贡献的端点分配，标记单轴后只留一种。 |
| §4 式（8） | [总复形与截面商](Slots/Comparison.lean)、[四条映射传递](Slots/FourMaps.lean)、[商的满射](Slots/Surjection.lean)及[两项长度](Slots/TwoTerms.lean)。闭合切口保留可能存在的负一次上同调，其长度以减号进入。 |
| §5 式（9）至（11） | [共同半线带](ATG/Fine.lean)、[路径守卫](ATG/GuardPath.lean)、[接触上界](ATG/Contact.lean)和[细分比较](ATG/Guards.lean)。[`fine`](ATG/Fine.lean#L125) 给出与容差无关的权重上界，实际填入 [`fromCuts`](ATG/ArithmeticCycle.lean#L100) 的参数。 |
| §6 两个差分盒 | [插值和截断](Pad/Padding.lean)、[逼近](ATG/ArithmeticCycle.lean#L82)、[两个方向的估计](ATG/Cycles.lean)与[环的极限](ATG/CycleFormula.lean#L28)。只对已经固定的有限个角点取极限。 |

这里需区别定理的适用范围和证明所选的测试。第 5 节中，Lean 选取路径增量在 $[1,\infty)$、闭边增量在 $(-\infty,-1]$ 的紧支测试。这一族满足分离要求，并由两侧插值逼近任意带符号输入。这一选择足以验证主公式。未把细分过程中式（10）的局部误差证明逐字推广到所有相隔正距离的支撑。极限证明使用足够的收敛控制，不要求最终把每个误差写成原稿相同的指数。

对两个差分盒，目标角的系数分别为 $(-1)^N$ 和 $(-1)^{N-1}$，对应的谱包符号积也相反。两侧合并后，原除子的余项恒为 $-\lambda T_N$。若环上每条边实际写作 $-b_i$，则修正为 $(-1)^{N+1}\lambda T_N(b)$。可见[一般符号公式](Ring/Main.lean#L83)和[三、四、五边特例](Ring/Crossing.lean)。

**从主定理再推一个全域等式。** 设 $X[y]$ 只将原除子的环边改成 $y$，单轴极点和一切环外边都固定，宽度按实际质量重算。记 $C(y)=\chi(X[y])-\lambda\mathfrak m(X[y])$。对任意路径和闭边增量 $d$ 有

$$
 \sum_{b\in\{0,1\}^N}(-1)^{N-\sum b_i}C(x+b\cdot d)
 =-\lambda T_N(d).
$$

[`Difference.top`](Ring/AllBoxes.lean)先在一般多线性映射上对每个坐标展开 $P(x_i+d_i)-P(x_i)=P(d_i)$，得到恰好 $2^N$ 个带符号角项。谱包级数是连续多线性映射，故同一结论适用。把主公式应用于各角，就得到[任意增量的等式](Ring/AllBoxes.lean#L66)。这包含了式（11）的不等式结论，且不需要分离、非负或紧支条件。此步只在主公式完成后使用。注意这里算的是余项 $C$ 的差分。

## 2　把谱迹等式写成真实卷积

对 $G$ 的有限群概率测度及 Lebesgue 测度，取

$$
(u*v)(t,g)=|G|^{-1}\sum_{h\in G}\int_{\mathbb R}u(x,h)v(t-x,h^{-1}g)\,dx.
$$

[允许条件的双向刻画](Ring/Admissible.lean)使用所有标签和导数共同适用的 $d>1/2$。若两条边的平衡函数分别有速度 $a,b$，取 $1/2<c<\min(a,b)$。对平衡卷积在第二因子上求任意阶导时，乘积有界于

$$
U V_j e^{-(a-c)|x|} e^{-c|t|}.
$$

这同时给出[逐阶求导](Conv/Line.lean)与[合格衰减](Conv/Decay.lean)。利用[真实积分](Conv/Integral.lean)、[结合律](Conv/Algebra.lean#L80)和[换元反序](Conv/Fourier.lean#L40)，得到 $\widehat{u*v}=\widehat v\,\widehat u$ 和两端质量各自相乘。积分核用 $\rho(g)^{-1}$，因此闭边矩阵的伴随在最左。

[反例](Ring/Gaussian.lean)取 $p(t)=e^{-t/2-t^2}$，平衡后所有阶导数都是多项式乘高斯函数。其负值没有紧支撑。实际卷积 $(-p)*p$ 在每点严格小于零，旧切口操作在这里给零。原有细分只在合格切口上调用旧操作。[`path_cut`](Conv/Agreement.lean#L53)保证在这个范围内逐段一致。对任意输入，最终式直接由新卷积算出路径谱包。

令 $\alpha_z$ 为按出现次数展开的谱矩阵。单项极化满足

$$
\operatorname{Re}\operatorname{tr}(\alpha_z(v)^*\alpha_z(u))
=\frac{\|\alpha_z(u+v)\|^2-\|\alpha_z(u)\|^2-\|\alpha_z(v)\|^2}{2}.
$$

故环稿的 $B(u,v)$ 对应第一卷的 $2Q(u,v)$。[极化求和](Conv/Polar.lean#L32)使用三条平方范数级数的可和性。[复迹证明](Trace/Absolute.lean)先对有限任意子集估计绝对值和，前两列用柯西不等式，其余列用各列的平方和范数。因而

$$
\sum_z|\operatorname{tr}(A_{N,z}^* A_{N-1,z}\cdots A_{1,z})|
\leq\prod_{i=1}^{N}\|\alpha(p_i)\|_2.
$$

[交换实部和求和](Trace/Absolute.lean#L92)之后，[`of_formula`](Ring/Main.lean#L52) 才把旧版逐项实部的和、原始复迹级数及真实极化接在一起。

## 3　改变环序与共同层

[重编号](Trace/Labels.lean)对全部轴对作用。端点大小颠倒就换成 $\check p(t,g)=e^{-t}p(-t,g^{-1})$。[换向](Trace/Flip.lean)交换两端质量、使矩阵取伴随。[复形图](Trace/Pull.lean)保留每个原始上同调项，[环序版](Trace/Manuscript.lean#L102)返回原 $\chi$ 与原匹配和。第一次选定次序需要相应切口图的守卫规则。循环换起点和整环反走分别使用迹的循环性以及复共轭，无需再引入守卫。交叉顺序 $0,2,1,3$ 的四条存储边在[回归测试](Ring/Crossing.lean)中逐条核对。

在全虚有限伽罗瓦层 $K\subset E$，取限制满射 $\pi$，厚度拉回为 $p(t,\pi h)$。[有限处](Places/Finite.lean)和[无穷处](Places/Arch.lean)分别计算局部次数和。[时间单元](Places/Mass.lean)保留半开区间并对标签原像求和。由此得[逐轴宽度及所有顶点子集的匹配和](Ring/Tower.lean#L53)保持不变。

[`levels`](Ring/Levels.lean#L52) 可直接用第一卷单边能量换层不变的结论。另一路 [`levels_by_types`](Ring/Levels.lean#L74) 只要求[旧表示选择协调基和相同完备函数芽](Ring/Inflate.lean#L22)，不输入能量不变式。两条数域验证路径都在相应框架条件下使用主定理。

1. 同一临界点的芽相等给出解析阶相等。每个 $j,t$ 处的 `Fin (mult j t)` 用等长有限集的等价逐次搬运。
2. [正规角色计算](Conv/Exhaust.lean)由角色正交及维数平方和推出，所有不在旧型像中的表示在核上非平凡。[核平均](Conv/NewTypes.lean)利用交换子为标量，迫使拉回厚度在新型上为零。
3. [复迹延零重排](Ring/Extension.lean#L67)先逐项比较旧矩阵，再对新型消失的级数重排。两层都归一化时 $\chi_E=\chi_K$。对一般长度只断言 $\lambda_K\chi_E=\lambda_E\chi_K$，避免除以可能为零的量。
4. [三层复合、重编号及宽度直线](Ring/Transport.lean)都与除子升层交换。这里比较的是这些数值和输入变换，未断言不同范畴中的复形对象相等。

## 4　从四边形得到更强的界

[`exhibit`](Ring/Framework.lean#L31)先扣除所有边质量，再用无穷处单位极点实现指定宽度。令四边为 $p,q,\check q,p$，宽度均为零。取含两个互不相邻顶点的集合，同时作[上下惯性检验](Ring/Window.lean)，只可能有 $H^2$。两份完美匹配各给 $\mathcal E(p)\mathcal E(q)$。两条不同路径的比较给 $2\mathcal E(p*q)$。因此

$$
\ell H^2=2\lambda_4\big(\mathcal E(p)\mathcal E(q)-\mathcal E(p*q)\big).
$$

取 $\lambda_4>0$，由长度非负得[卷积次乘性](Ring/Square.lean#L81)。它与极化的柯西界一起给出[式（13）](Ring/Sharp.lean#L66)的常数 $2$。这部分需要同谱数据的正四轴框架。主定理只使用式（3）。

[行列式展开](Phase/Expand.lean#L95)把每个非零置换项分到匹配或两个整环方向。令 $R_E=\sqrt{\prod_i E_i}$，得到

$$
\det M_\theta=\mathfrak m+2(-1)^{N-1}R_E\cos\theta .
$$

由式（13）选择 $\theta$。当 $R_E=0$ 时先推出 $T_N=0$，此时可取零相位。全正平方根矩阵适用的[充要条件](Phase/Choose.lean#L81)也单独验证。沿固定边、各宽度正速率变化的直线，令速度矩阵为 $H$。对 $H^{-1/2}M_\theta H^{-1/2}$ 用厄米谱分解，[得到](Ring/Consequences.lean#L65)当 $\lambda>0$ 时欧拉多项式次数恰为 $N$ 且所有复根均为实数。这是宽度多项式的结论。

零宽度时，[完美匹配分类](Ring/Matching.lean#L74)给出偶环两份、奇环零份。[偶环](Ring/Degrees.lean#L20)只剩中间次数，代入式（13）得到两侧平方界。[奇环](Ring/Degrees.lean#L37)可能有相邻两个次数，仅确定带符号长度差。

## 5　只改变一条边的平移

[`Source`](Ring/Isolate.lean)记录平凡表示的正零点纵坐标 $\omega$、两边相同的重数和原文提供的有效厚度在两个频率的矩阵值。用 $\omega>0$ 证明两个节点集合不交，计算得 $2m_0$ 个谱位置。没有把能量、平移后的矩阵或欧拉数写进假设。

闭边平移为 $e^{-s/2}p(t-s,g)$。由[傅里叶换元](Conv/Shift.lean)逐频率得到 $e^{i\gamma s}$。闭边取伴随之后两处实部都给出 $\cos(\omega s)$。所以[所有能量等于 $m_0$，且 $T_N=2m_0\cos(\omega s)$](Ring/Wave.lean#L50)。归一化与零宽度下，奇数行匹配项是零，偶数行匹配项是 $2(-1)^{N/2}m_0^{N/2}$。

对同一非零频率取 $s=0$ 和 $\pi/\omega$，两修正量相差 $4m_0$。[实际除子的存在结论](Ring/Rows.lean#L37)保留所有边的有效性和零宽度。[相位也必不同](Ring/Example.lean#L71)。这里任意 $m_0>0$ 均可。
