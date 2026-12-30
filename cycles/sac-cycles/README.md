# 从四边形到任意简单环的欧拉示性数

2026 年 12 月 27 日 · ATG / Q28 · 第 26 篇独立分题 · [三角形复核稿](../sac-triangle/audit.md) · [有限检验](./check.py)

**结论。** 在 OpenAI《合成算术上同调 I》采用的框架和算术输入下，一个长度 $n\ge3$ 的简单环对匹配多项式的修正，等于沿环依次相乘的谱矩阵的迹取实部、按零点求和后取负号。按原文的带符号厚度约定，这个负号对所有 $n$ 相同。若把边写成从矩形扣除的正消失条件，则换算时另有 $(-1)^n$。

原文在[简单环段落](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L9459-L9486)确定了修正项与所有单轴极点无关，留下其值。下文给出新推导。对奇环和偶环统一使用一个比较引理，特别处理四边形仍有完美匹配的困难。未重新证明第一卷的底层存在定理及其引用的算术结果，尚未经独立评审。

## 1　四边形先给出什么

四条边为 $p_{12},p_{23},p_{34},p_{14}$，记 $E_{ij}=\mathcal E(p_{ij})$。令 $w_i$ 表示已计入所有边质量的调整宽度。第一卷实际构造的[矩形归一化](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L35904-L35927)为 $\lambda=1$。在此归一化下，结论为

$$
\begin{aligned}
\chi(D)={}&w_1w_2w_3w_4\\
&-E_{12}w_3w_4-E_{23}w_1w_4-E_{34}w_1w_2-E_{14}w_2w_3\\
&+E_{12}E_{34}+E_{23}E_{14}\\
&-\underbrace{B(p_{12}*p_{23}*p_{34},p_{14})}_{T_4}.
\end{aligned}
\tag{1}
$$

星号为群卷积，$B(u,v)=\mathcal E(u+v)-\mathcal E(u)-\mathcal E(v)$。若记 $p_{43}=\check p_{34}$ 为反向边，则同一项也可写成

$$
T_4=B(p_{12}*p_{23},\ p_{14}*p_{43}).
$$

这是沿两条不同的路径 $1\to2\to3$ 与 $1\to4\to3$ 到达同一终点后，比较它们在每个谱位置上的矩阵。两式的等价性由第 2 节的迹公式给出。

**为什么需要新论证。** 设所有宽度为零，即使 $E_{14}\to0$，$E_{12}E_{34}$ 仍可非零。此时对二分集合 $\{1,3\},\{2,4\}$ 分别作下、上惯性检验，只得到 $\chi=\ell H^2\ge0$。这不足以证明 $\chi-E_{12}E_{34}-E_{23}E_{14}$ 趋零。第 3 节改在足够大的共同宽度下，从两侧比较实际截面长度。

## 2　简单环定理

取[第一卷实宽度框架与长度假设](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L8090-L8126)，在 $n\ge3$ 个轴上，设非零谱包图包含于一个经过全部轴的简单环。沿环依次编号为 $1,\ldots,n$。记

$$
p_i=p_{i,i+1}\quad(1\le i\le n-1),\qquad z=p_{1n}.
$$

其他边只要求谱包为零，其质量仍计入调整宽度。原来的轴顺序若不同，就按[换向规定](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L1928-L1953)读相应厚度。下文的路径从 1 到 $n$，用 $z$ 的反向返回 1。环外零谱包边在整个证明中固定。

统一到全虚有限伽罗瓦层，令 $X=\mathbb R\times G$，用实轴 Lebesgue 测度和群上的概率测度。群乘法为 $(x,h)(y,k)=(x+y,hk)$。按[原文厚度约定](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L670-L699)，

$$
\begin{gathered}
\mu(u)=\int_X u,\qquad \nu(u)=\int_X e^t u,\qquad
\check u(t,g)=e^{-t}u(-t,g^{-1}),\\
(u*v)(t,g)=\int_X u(x,h)v(t-x,h^{-1}g)\,dx\,dh .
\end{gathered}
$$

$\mu,\nu$ 分别贡献给有向边第一端、第二端。令 $f_u=e^{t/2}u$，允许 $f_u$ 光滑且连同各阶导数有大于 $1/2$ 的指数衰减。记 $\alpha(u)$ 为[原文谱包](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L1895-L1913)，每个不可约酉类型 $\rho$ 和对应完备 Artin 函数零点纵坐标 $\gamma$ 给一个矩阵

$$
\widehat u_{\rho,\gamma}=\int_X e^{(1/2+i\gamma)t}u(t,g)\rho(g)^{-1}\,dt\,dg,\qquad
\mathcal E(u)=\tfrac12\sum_{\rho,\gamma}\|\widehat u_{\rho,\gamma}\|_{\rm HS}^2 .
$$

零点按重数计。对环 $C_n$ 定义[匹配多项式](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L9188-L9223)

$$
\mathfrak m_n(D)=
 \sum_{M\ \text{为}\ C_n\ \text{的匹配}}
  (-1)^{|M|}\prod_{e\in M}E_e\prod_{i\notin V(M)}w_i .
$$

若有边的能量为零，包含它的项自然消失。下文记 $E_i=\mathcal E(p_i)$，$E_n=\mathcal E(z)$。

**定理。** 在以上条件下，任意带符号光滑厚度和任意单轴极点都满足

$$
\boxed{\begin{aligned}
\chi(D)&=\lambda\big(\mathfrak m_n(D)-T_n\big),\\
T_n&=B(p_1*\cdots*p_{n-1},z)\\
&=\operatorname{Re}\sum_{\rho,\gamma}
 \operatorname{tr}\!\left(\widehat z_{\rho,\gamma}^{\,*}
       \widehat p_{n-1,\rho,\gamma}\cdots\widehat p_{1,\rho,\gamma}\right).
\end{aligned}} \tag{2}
$$

**谱侧的准备。** 平衡函数满足 $f_{u*v}=f_u*f_v$。有限次卷积及任意阶导数仍保持大于 $1/2$ 的某个共同衰减率，可把初始指数略微减小以吸收多项式因子。直接换元给出

$$
\mu(u*v)=\mu(u)\mu(v),\qquad
\nu(u*v)=\nu(u)\nu(v),\qquad
\widehat{u*v}=\widehat v\,\widehat u,\qquad
\widehat{\check u}=\widehat u^{\,*}.
$$

逆元使乘法次序反转。极化抵消能量中的 $1/2$，所以 $T_n$ 两种表达相同。循环改变起点用迹的循环性，反向绕环使迹取复共轭，实部都不变。换层时新出现的不可约类型对提升的厚度给零矩阵。记谱包范数为各矩阵 Hilbert–Schmidt 范数平方和开方，逐项用乘积界，取其中两列用 Cauchy–Schwarz、余下列用上确界，得绝对收敛及

$$
|T_n|\le\|\alpha(z)\|_2\prod_{i<n}\|\alpha(p_i)\|_2.
\tag{3}
$$

以下证明只需 (3)。第 7 节会从四边形推出对所有 $n$ 都更强的界。

## 3　新引理　一条边的谱包很小时，用两个森林夹住欧拉数

记 $C(D)=\chi(D)-\lambda\mathfrak m_n(D)$。删除任一个顶点都留下森林，由[第一卷的删点差分](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L9459-L9480)，任一轴 $j$ 的单轴增量 $P$ 满足

$$
\Delta_P\chi(D)=\lambda\operatorname{mass}(P)\,
\mathfrak m(C_n-j).
\tag{4}
$$

右边使用完整除子的剩余宽度，包含通向被删顶点的质量。$\lambda\mathfrak m_n$ 的差分与 (4) 相同，故 $C$ 对全部单轴数据不变。图缺边时，零权项仍可保留，结论一样。

**引理。** 固定层和 $n$。设各条边的谱包都能由平衡侧的实光滑函数代表，在某个 $0<\eta<1/2$ 和下述有限阶数 $k$ 上，代表的范数一致有界。若其中一条环边 $e$ 的代表范数不超过 $\varepsilon\le1$，则

$$
|C(D)|\le K\varepsilon . \tag{5}
$$

常数可依赖于框架、层、$n$ 和代表范数的共同上界。无需假设 $C$ 只依赖谱包。

**证明。** 用 $\|f\|_{\eta,k}=\max_{j\le k}\sup_{t,g}e^{\eta|t|}|\partial_t^j f(t,g)|$。这里“代表”指其普通傅里叶矩阵在全部所需谱位置与该边的平衡函数相同。[第一卷的谱包余量引理](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L8674-L8707)给 $k\ge2$ 与 $K_0$，使两端所需余量和谱包范数各不超过 $K_0\|f\|_{\eta,k}$。其中谱包范数的界也由两次分部积分和[零点计数](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L1853-L1860)直接可得。故其他边的余量及能量都有界，$E_e=O(\varepsilon^2)$。

按[余量的定义](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L5653-L5673)，取该环边 $e$ 的上述小余量。它来自一对支撑不交的有效厚度，各自又是两份有效厚度之和。取其中一份和，写成 $u+v$。各厚度都非负，因此单份的两端质量也受这对余量控制。记 $p_e$ 为该边原来的有向厚度，则

$$
\alpha(u)=\alpha(p_e),\qquad
\alpha(v)=-\alpha(p_e),\qquad
0\le\mu(u),\nu(u),\mu(v),\nu(v)\le K_0\varepsilon .
$$

现在用 (4) 把所有调整宽度改成同一个固定的 $W$，仍把改过单轴数据的除子记为 $D$。取 $W$ 大于各轴所需余量之和的共同上界再加 $K_0+1$ 即可。原来的单轴极点可正可负，这一调整总能完成。比较

$$
D-u\ \le\ D\ \le\ D+v .
$$

三者都宽。两端的边 $e$ 谱包均为零，实际厚度可以非零，图在两端都是森林。由[框架规则 2](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L5791-L5796)，[任一有效厚度切口](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L5630-L5638)的单切口复形无负次上同调。若 $X$ 为其中一个切口，从 $R(B)\to R(B+X)\to K_X R(B+X)$ 的长正合列得 $H^0R(B)\hookrightarrow H^0R(B+X)$。这适用于这里可能非紧支的 $u,v$。由[宽处惯性](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L5740-L5760)及[森林公式](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L9207-L9223)，

$$
\lambda\mathfrak m_n(D-u)\le \chi(D)\le
\lambda\mathfrak m_n(D+v).
$$

两端与中间的匹配多项式相比，仅两端点宽度变化 $O(\varepsilon)$，一份能量从 $O(\varepsilon^2)$ 变为零。所有变量落在同一有界集，固定多项式的差为 $O(\varepsilon)$。扣去 $\lambda\mathfrak m_n(D)$ 即得 (5)。再用单轴不变性回到原宽度。证毕。

这一步保留了不使用 $e$ 的完美匹配。它们在比较时抵消，无须假定它们本身趋于零。

## 4　把一条长路径与闭环比较

设 $a_i$ 为 $i,i+1$ 上的有效光滑紧支增量，$1\le i<n$，$c$ 为 $1,n$ 上的同类增量。单轴数据固定，$\Delta_a F(D)=F(D+a)-F(D)$。写

$$
\mathcal D=\Delta_{a_1}\cdots\Delta_{a_{n-1}}\Delta_c .
$$

### 4.1　最高次混合差分的两个分配

若一项匹配有 $k>0$ 条边，该项含 $k$ 个能量因子和 $n-2k$ 个宽度因子。每个能量只涉及一个增量变量。每个宽度是常数与若干单变量函数之和。把每个宽度展开后，任一单项至多涉及 $n-k<n$ 个不同的增量，因此被 $\mathcal D$ 消去。

空匹配的宽度乘积要留下贡献，必须使每条边恰好给一个端点供给增量，且每个顶点恰取一条边。沿环只有两种选择。于是

$$
\mathcal D\mathfrak m_n=
  \nu(c)\prod_{i<n}\mu(a_i)+\mu(c)\prod_{i<n}\nu(a_i).
\tag{6}
$$

特别地，$\mathcal D\chi$ 不随共同单轴平移改变。若把 $c$ 换成轴 $n$ 上的有效单轴切口 $P$，先用 (4) 删去 $n$。同样的计数消去所有非空匹配。$a_{n-1}$ 只能供给顶点 $n-1$，依次倒推到 $a_1$，只剩一种选择。因此

$$
\Delta_{a_1}\cdots\Delta_{a_{n-1}}\Delta_P\chi
 =\lambda\operatorname{mass}(P)\prod_{i<n}\mu(a_i).
\tag{7}
$$

### 4.2　按路径次序连接守卫

设 $H_1=a_1$。对 $j=2,\ldots,n-1$，假定有连接 $1,j+1$ 的紧支有效边 $H_j$ 守卫 $H_{j-1},a_j$。再取轴 $n$ 上的有效极点 $P$ 守卫 $H_{n-1},c$。这些守卫的数值构造留到第 5 节。

给 $D$ 增加公共的单轴极点得到 $D'$，取终点 $D_*=D'+\sum_{i<n} a_i+c$。要求从它减去路径增量、闭边增量、辅助守卫及 $P$ 的任意子集所得角点都宽。只用有限多个角点，按轴取所需补量的最大值即可。由 (4)、(6)，目标差分未变。中途可能出现非零的弦 $H_j$，对含这些辅助弦的角点只用框架公理，**不使用**简单环的删点公式。

记 $W_*=H^0R(D_*)$，$J_U=\operatorname{im}(H^0R(D_*-U)\to W_*)$。按[切口总复形](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L5690-L5728)，所有角点都宽时可以[函子性截断到零次](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L5845-L5866)，故

$$
H^0K_{U_1,\ldots,U_s}R(D_*)=W_*/\sum_iJ_{U_i}.
$$

若 $V$ 守卫 $U,U'$，则从 $D_*-V$ 到 $D_*$ 的双切口上同调映射为零。由自然性，$H^0R(D_*-V)$ 到 $W_*/(J_U+J_{U'})$ 的复合映射为零，得 $J_V\subseteq J_U+J_{U'}$。逐次应用[守卫规则](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L5774-L5815)，

$$
J_{H_j}\subseteq\sum_{i=1}^j J_{a_i},\qquad
J_P\subseteq L+J_c,\qquad L=\sum_{i<n}J_{a_i}.
$$

于是有满射 $W_*/(L+J_P)\twoheadrightarrow W_*/(L+J_c)$。

### 4.3　为何长环仍至多多出一个负次数

[切口森林界](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L6424-L6451)允许基点带任意边。路径的 $n-1$ 个切口在 $D_*-c$ 与 $D_*$ 都无负次，宽角点又排除正次。对这两个零次对象的映射取锥，闭环的 $n$ 个切口只可能有 $-1,0$ 次。路径加一个标记 $P$ 已是 $n$ 个森林切口，只有零次。对于这列切口，应用 (7) 的基点为 $D_*-\sum_{i<n}a_i-P=D'+c-P$。这里 $c$ 只改变闭边，$P$ 只改变单轴数据，所有角点均不含新增的辅助弦。对于闭环切口，差分基点则为 $D'$。由[切口欧拉数与差分](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L8242-L8254)以及 (7)，得到精确差额

$$
\begin{aligned}
 &\lambda\operatorname{mass}(P)\prod_{i<n}\mu(a_i)-\mathcal D\chi(D)\\
 &\qquad=\ell\big((L+J_c)/(L+J_P)\big)
     +\ell H^{-1}K_{a_1,\ldots,a_{n-1},c}R(D_*)\ \ge0 .
\end{aligned}
\tag{8}
$$

这里没有把闭环当作正则切口列。与三角形一样，负一次项即使存在也只会加强所需上界。若有零切口，含该切口的复形为恒等映射的锥，相关比较仍成立。

## 5　细分路径，求出能决定符号的上界

设 $S_i=\operatorname{supp}_t a_i$，$S_c=\operatorname{supp}_t c$，即所有群标签的时间支撑之并。只在本节假设

$$
\operatorname{dist}(S_1+\cdots+S_{n-1},S_c)>0 .
\tag{9}
$$

零增量时结论平凡，以下取增量非零。

### 5.1　守卫越来越长，支撑仍能收缩

按[第一卷细分办法](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L8602-L8613)，每条 $a_i$ 独立拆成有限个非负光滑片，单片只有一个群标签，时间直径和高度均不超过 $\delta$。每条路径边各取一片 $a_i'$，记标签 $h_i$，时间支撑的最小闭区间为 $I_i$。令 $g_j=h_1\cdots h_j$。取 $R\ge1$ 使所有原支撑在 $[-R,R]$ 内，取 $0<\delta<1$。

设 $U_1=I_1$、$H_1=a'_1$、$L_1=1$。对 $2\le j<n$，递推

$$
U_j=U_{j-1}+I_j+[-\delta,\delta],\qquad
L_j=L_{j-1}+e^{n(R+1)} .
$$

在 $1,j+1$ 边的标签 $g_j$ 上做光滑守卫 $H_j$，在 $U_{j-1}+I_j$ 上为常数 $L_j\delta$，支撑在 $U_j$，高度不超过该常数，其他标签为零。若前一守卫和本片同时活动，设其相对时间分别为 $s,x$。有 $|s|\le n(R+1)$，并且

$$
H_j(s+x,g_{j-1}h_j)\ge
 H_{j-1}(s,g_{j-1})+e^{-s}a'_j(x,h_j).
$$

乘以 $e^{t_1}$ 即为[规则 4 的共同单位比较](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L5806-L5814)。这里已经覆盖前一守卫扩大的整个支撑，不能只在由真实路径点合成的子集上比较。

归纳给出 $|U_j|\le(3j-2)\delta$，高度至多 $L_j\delta$。固定 $n$ 时，最终守卫 $H_{n-1}$ 的时间直径与高度都是 $O(\delta)$，且任意选出的实际合成时间 $s=\sum_{i<n}x_i$ 都在其平台内。由 (9)，最终守卫与 $c$ 一致分离。

### 5.2　只在最后一条边上付一次局部费用

记 $V_c(t,g)=\sum_v\beta_vV_{v,c}(t,g)$，用第一卷[分离接触核](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L8485-L8517)，$v$ 为轴 $n$ 上的处，$\beta_v$ 为处质量。对整组小片，存在轴 $n$ 上**同一个**极点守卫 $P$，使所有实际合成点满足

$$
\operatorname{mass}(P)\le V_c\bigl(\textstyle\sum_{i<n}x_i,g_{n-1}\bigr)+K\delta .
\tag{10}
$$

这是[三角形补证第 3 节](../sac-triangle/audit.md)的局部估计。它只使用最后两个切口。为核实常数与片号无关，取统一的 $\delta'=A\delta$，$A$ 足够大以覆盖 $3(n-1)-2$ 及 $L_{n-1}$。固定任意合成点 $(s,g)$，$g=g_{n-1}$，最终守卫全部活动点到此点的时间距离至多 $\delta'$。固定 $v$ 后只有轴 1 上的处 $gv$ 所对应的图能同时出现两种切口。在无穷处令 $h_+=1$、$h_-$ 为 $v$ 处复共轭。在素数 $r$ 上方令 $l=\log r$，$I_v$ 为惯性群，$\phi_v$ 为算术 Frobenius 提升。所需核为

$$
\begin{aligned}
V_{v,c}(s,g)&=\frac12\sum_{\sigma=\pm 1}\int
 \frac{c(y,gh_\sigma)}{|e^{-s}-\sigma e^{-y}|}\,dy
 &&(v\mid\infty),\\
V_{v,c}(s,g)&=l\sum_{m\ne0}e^{s+\min(0,ml)}
 \frac{1}{|I_v|}\sum_{\xi\in I_v\phi_v^m}c(s+ml,g\xi)
 &&(v\mid r).
\end{aligned}
$$

依[局部费用定义](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L2491-L2539)逐处检查。

* 无穷处。取 $M$ 使所有合成时间及其一邻域和 $S_c$ 都在 $[-M,M]$ 内。活动坐标写成 $\pm e^{-t}$。由紧性和分离，最终守卫的坐标与 $c$ 的坐标间有固定正间隔。从守卫的活动点朝另一点走 $2e^M\delta'$ 作测试。守卫同色，全部坐标距测试点至少 $e^M\delta'$，分子积分至多 $(\delta')^2$。其贡献为 $O(\delta')$。另一切口分母一致远离零，换回目标合成点的费用也只变动 $O(\delta')$。
* 有限处。$\delta'<\log2$ 时，同一轨道至多一个最终守卫的活动点。对素数 $r$，$c$ 的同轨点时间差为 $m\log r$，$0<|m|\log r\le2M$，没有同时刻分歧项。守卫自身的项受异切口接触量截断，贡献为 $O(\delta')$。其余项去掉截断后至多为原文的 $V_{v,c}$。有限多个位移项均为光滑函数，换到目标时间误差为 $O(\delta')$。

对该目标点的估计已同时控制全部测试，故在每处取上确界后仍成立。[规则 3](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L5797-L5805)给出合法的极点守卫。只有固定有限多个有理处参与，按 $\beta_v$ 求和即得 (10)。常数可依赖 $n$ 和固定的原增量，不依赖小片元组或片数。

### 5.3　求和

沿 $n-1$ 组小片分别做望远镜求和。展开 $\prod_{i<n}\Delta_{a_i}$ 时，每个元组出现一次，基点只平移各组当前小片之前的和。对每项用 (8)，再将 (10) 对 $\prod_{i<n}a'_i(x_i,h_i)$ 加权积分。总误差至多为

$$
\lambda K\delta\prod_{i<n}\mu(a_i).
$$

令 $\delta\downarrow0$，左边没有近似。把各组乘积积分写成卷积，得

$$
\mathcal D\chi(D)\le \lambda\int_X(a_1*\cdots*a_{n-1})(t,g)V_c(t,g)\,dt\,dg .
$$

卷积非负、光滑、紧支，时间支撑包含于 (9) 的和集。用[第一卷极化显式公式](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L8510-L8548)，右边等于 $\lambda(\mathcal D\mathfrak m_n-T_n(a_1,\ldots,a_{n-1},c))$。这是因为 $\mu,\nu$ 对卷积可乘，恰好产生 (6) 的两项。因此

$$
\boxed{\quad \mathcal D C(D)\le-\lambda T_n(a_1,\ldots,a_{n-1},c).\quad}
\tag{11}
$$

该上界对任意允许的环形基点成立，只有所加的增量需要满足 (9)。

## 6　两个 $n$ 维差分盒给出相反方向

取任意原始边 $p_1,\ldots,p_{n-1},z$，不要求它们有效、紧支或分离。令 $\sigma=\pm1$。按[指定支撑的正插值](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L2275-L2323)，用 $\eta=1/4$ 和输出衰减率 1，对平衡函数分别取所需符号插值，再乘回 $e^{-t/2}$。得到有效光滑增量

| 所在边 | 增量 | 谱包 | 时间支撑所在半轴 |
|---|---|---|---|
| $1,2$ | $A_1^\sigma$ | $\sigma\alpha(p_1)$ | $[1,\infty)$ |
| $i,i+1$，$2\le i<n$ | $A_i$ | $-\alpha(p_i)$ | $[1,\infty)$ |
| $1,n$ | $A_n$ | $-\alpha(z)$ | $(-\infty,-1]$ |

[配套论文推论 6.5](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-holomorphy-and-positive-interpolation-December-25-2026/build/main.tex#L1874-L1903)允许有指数衰减的非紧支输入，并匹配所有需要的矩阵值。增量之间不要求两两分离。用光滑截断 $\theta_N$，在 $[-N,N]$ 内为一，在 $[-N-1,N+1]$ 外为零，取值在 $[0,1]$，各阶导数按阶数一致有界。对上表每个增量 $A$ 记 $A_N=\theta_N A$，由乘积求导

$$
\|f_{A-A_N}\|_{1/4,k}=O(e^{-3N/4}).
$$

路径各增量的时间之和至少为 $n-1$，闭边增量时间至多为 $-1$，故每次截断后都可用 (11)。若有零增量则相应差分为零。

以目标 $D$ 为参照，让另外 $n-1$ 个坐标的下端都为原值。第一坐标按下表放置。

| $\sigma$ | 第一坐标下端 | 目标角 | 目标角在 $n$ 重差分中的系数 |
|---|---|---|---|
| $-1$ | $p_1$ | $(0,0,\ldots,0)$ | $(-1)^n$ |
| $+1$ | $p_1-A_{1,N}^+$ | $(1,0,\ldots,0)$ | $(-1)^{n-1}$ |

两行的系数统一为 $s_\sigma=\sigma(-1)^{n-1}$。在其余 $2^n-1$ 个角，每个在差分盒中与目标角取不同端点的坐标都有一个小尾部代表。第一坐标的两种可能分别为

$$
\alpha(p_1+A_{1,N}^-)=-\alpha(A_1^--A_{1,N}^-),\qquad
\alpha(p_1-A_{1,N}^+)=\alpha(A_1^+-A_{1,N}^+).
$$

其余坐标发生变化时，谱包都是相应尾部谱包的负值。每个非目标角至少有一个这种坐标，其他坐标要么也有小尾部代表，要么固定为原始边。因此满足第 3 节的一致有界条件，(5) 给出每个非目标角的 $C=O(e^{-3N/4})$。固定 $n$ 时求和仍趋零。

另一方面，谱包截断误差在平方和范数下也为 $O(e^{-3N/4})$。由 (3) 和多线性，在 (11) 右边得到

$$
T_n(A_{1,N}^\sigma,A_{2,N},\ldots,A_{n,N})
 =s_\sigma T_n(p_1,\ldots,p_{n-1},z)+O(e^{-3N/4}).
$$

因此

$$
s_\sigma C(D)\le -s_\sigma\lambda T_n+O(e^{-3N/4}).
$$

对每个 $N$，先完成第 5 节的细分极限，再令 $N\to\infty$。两个 $s_\sigma$ 互为相反数，给出 $C(D)=-\lambda T_n$。定理得证。

**符号复核。** 当 $n$ 改变奇偶性时，目标角的系数和右边的谱包符号积一起变号，故 (2) 中的负号保持不变。若改用正的消失量 $b_i$，实际输入是 $-b_i$，此时修正项为 $(-1)^{n+1}\lambda T_n(b_1,\ldots,b_n)$。不需要假设欧拉数连续或对环长一致收敛。

## 7　四边形给出的额外限制

以下均为定理证明后的推论。

### 7.1　能量对卷积次乘

在第一卷的标准四轴框架中取零调整宽度，四条边依次为

$$
p_{12}=p,\qquad p_{23}=q,\qquad p_{34}=\check q,\qquad p_{14}=p.
$$

按[惯性界](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L5740-L5757)，分别计入 $\{1,3\}$ 和 $\{2,4\}$，两集合内部都无非零谱包，因此只有 $H^2$ 可能非零。式 (1) 的两份完美匹配各为 $\mathcal E(p)\mathcal E(q)$。两条 $1\to3$ 的路径同为 $p*q$，故 $T_4=B(p*q,p*q)=2\mathcal E(p*q)$。这给出

$$
\ell H^2=2\big(\mathcal E(p)\mathcal E(q)-\mathcal E(p*q)\big)\ge0,\qquad
\boxed{\mathcal E(p*q)\le\mathcal E(p)\mathcal E(q)} .
\tag{12}
$$

由此迭代，再对 $B$ 用 Cauchy–Schwarz，得到与环长无关的系数

$$
\boxed{\quad |T_n|\le2\sqrt{E_1\cdots E_n}.\quad} \tag{13}
$$

这个推论用了标准四轴框架的存在与正归一化。主证明中仅使用直接的 (3)，所以没有循环依赖。

### 7.2　一个相位恢复行列式与实根性

记 $R_E=\sqrt{E_1\cdots E_n}$。若 $R_E>0$，选 $\theta\in[0,\pi]$ 满足

$$
\cos\theta=\frac{(-1)^nT_n}{2R_E}.
$$

由 (13) 知可行。取厄米矩阵 $M_\theta$，对角为 $w_i$，路径相邻的对称元为 $\sqrt{E_i}$，闭边的 $(1,n)$ 元为 $e^{i\theta}\sqrt{E_n}$，$(n,1)$ 元为其共轭，其余为零。行列式展开中，不动点与对换给出匹配多项式。其他非零项只能是两种绕完整环的排列，故

$$
\det M_\theta=\mathfrak m_n+2(-1)^{n-1}R_E\cos\theta
             =\mathfrak m_n-T_n .
$$

若有零能量边，则 $T_n=0$，可取 $\theta=0$。于是 $\chi=\lambda\det M_\theta$。正平方根原矩阵对应 $\theta=0$，仅在 $R_E=0$ 或 $T_n=2(-1)^nR_E$ 时给出同一归一化答案。$\theta$ 由全环的共同谱数据决定，无法仅从 $E_i$ 求得。

固定各边，沿单轴极点让宽度以正速率变化。记该速率组成的正对角矩阵为 $H$。这时 $\theta$ 固定，并有

$$
\det(M_\theta+tH)=\det(H)
\det(H^{-1/2}M_\theta H^{-1/2}+tI).
$$

右侧来自厄米矩阵，故 $\lambda>0$ 时欧拉多项式的根全实。这把第一卷[森林的实根结论](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L9220-L9238)推广到简单环。

### 7.3　零宽度时的偶环与奇环

若 $n=2k$，设 $A=\prod_{i\ {\rm odd}}E_i$，$B_0=\prod_{i\ {\rm even}}E_i$。两个二分集的惯性把上同调限制在第 $k$ 次。宽度全零时只有两份完美匹配留下，因而

$$
\ell H^k=\lambda\big(A+B_0-(-1)^kT_{2k}\big),\qquad
\lambda(\sqrt A-\sqrt{B_0})^2\le\ell H^k
      \le\lambda(\sqrt A+\sqrt{B_0})^2 .
$$

若 $n=2k+1$，匹配项全为零，$\chi=-\lambda T_n$。一个大小为 $k$ 的独立集可同时用于惯性上下界，故仅 $H^k,H^{k+1}$ 可能非零。欧拉数只给出它们长度的带符号差。

## 8　同一例子检查所有长度

取第一卷[孤立 ζ 零点的有效厚度](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L8894-L8972) $u$，使谱包只在平凡类型的 $\pm\omega$ 处取值 1，设正纵坐标 $\omega$ 的重数为 $m_0$。取所有路径边为 $u$，闭边为 $e^{-s/2}u(t-s,g)$。所有边能量均为 $m_0$，而 $T_n=2m_0\cos(\omega s)$。重新调单轴极点使各宽度为零，取 $\lambda=1$。

| 环长 | 匹配项 | 欧拉示性数 |
|---:|---:|---:|
| 3 | $0$ | $-2m_0\cos(\omega s)$ |
| 4 | $2m_0^2$ | $2m_0^2-2m_0\cos(\omega s)$ |
| 5 | $0$ | $-2m_0\cos(\omega s)$ |
| 6 | $-2m_0^3$ | $-2m_0^3-2m_0\cos(\omega s)$ |
| $2k$ | $2(-1)^k m_0^k$ | $2(-1)^k m_0^k-2m_0\cos(\omega s)$ |

这个例子不要求零点简单。即使固定每条边的能量与全部宽度，改变一个平移量就能改变任意长度的环修正。

**适用边界。** 证明针对一个简单环及其删边所得的子图。允许环外有零谱包的厚度，须保留它们的质量。带非零谱包的弦、多个相交的环或额外的挂树不在本定理的陈述内。特别是不能据此在一般图上逐环相加。

[有限检验程序](./check.py)单独检查质量差分、删点后的路径系数、差分盒符号、非交换矩阵次序、四边形恒等式及相位行列式。本次在隔离副本中使用 Python 标准库，对 $3\le n\le12$ 的共 8,184 个角点组合展开两类混合差分，使用正方形对称群检验卷积和换向，在整数二次扩张中按子式独立计算 80 组行列式，全部通过。谱侧检验使用模拟的共轭谱对，未数值求取 Artin 零点或算术上同调。有限运算无法证明第一卷的算术输入或这里的极限步骤。
