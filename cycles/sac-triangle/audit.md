# 三角形修正项复核　从两层守卫到唯一值

2026 年 12 月 27 日 · ATG / Q27 · [原证明稿](./README.md)第 4 至 6 节的逐项审查与补证 · 保留原稿

**审查结论。** 在第一卷的三轴实宽度框架及该卷采用的算术输入下，原稿 (5) 至 (10) 和两个差分立方体可以推出所述公式。没有发现需要另加假设的缺口。下文给出可单独检查的证明，写明三处原稿较简略的细节，并用两种符号直接夹出未知常数。没有使用“闭环正则”“欧拉数连续”或“欧拉数已由谱包决定”中的任何一个假设。

**原文版本。** 重新读取 [OpenAI 第一卷的完整 TeX 主文件](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex)，固定提交 0364b3e，复核时主分支的这份文件与固定版一致。另查[正插值配套论文](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-holomorphy-and-positive-interpolation-December-25-2026/build/main.tex)的推论 6.5。以下链接定位到原文行号。这里核验新推导如何使用论文结论，未从头验证第一卷的构造及其引用的全部算术定理。

| 原稿 | 最可能破坏推论的问题 | 复核结果 |
|---|---|---|
| [第 4 节，行 129–175](./README.md) | 守卫只给上同调零映射，能否得到所需的商映射？闭环若有负次项怎么办？ | 同时加宽后可函子性取零次商。下文式 (4) 精确写出被忽略的两个非负长度。 |
| [第 5 节，行 178–245](./README.md) | 守卫须同时通过全部图和活动点对的测试。逐点估计取上确界后还成立吗？ | 先固定任一目标标签，再对全部测试给同一个上界。误差可取 $K\delta$，$K$ 与片数、片号无关。 |
| [第 6 节，行 247–261](./README.md) | 插值能否处理非紧支有符号输入？截断后七个角的欧拉数如何控制？ | 插值适用。控制的是扣除匹配项后的余量，七个角的余量均为 $O(e^{-3N/4})$。 |
| [第 3 节，行 100–127](./README.md) | 论文对二轴误差的界能否直接用于三轴？ | 这里只用论文的宽度余量界，所需三轴估计由两次惯性检验另证。 |

## 1　待定量和已知输入

三条边取带符号厚度 $p=p_{12},q=p_{23},z=p_{13}$。统一到一个全虚有限伽罗瓦层 $F$，群 $G$ 取概率测度，$X=\mathbb R\times G$，群乘法为 $(x,h)(y,k)=(x+y,hk)$。用[第一卷的厚度与调整宽度](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L670-L699)，取 $\mu(u)=\int_X u$ 和 $\nu(u)=\int_X e^t u$。积分用 $dt\,dg$。第一个端点取 $\mu$，第二个端点取 $\nu$。采用[原文的框架与长度假设](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L8090-L8126)，$\lambda$ 为矩形归一化，[实际构造](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L35904-L35927)有 $\lambda=1$。

置

$$
\begin{aligned}
m(D)&=w_1w_2w_3-w_3\mathcal E(p)-w_1\mathcal E(q)-w_2\mathcal E(z),\\
C(p,q,z)&=\chi(D)-\lambda m(D).
\end{aligned}
$$

对轴 3 的任一单轴增量 $P$，[删点差分](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L9459-L9486)给出

$$
\Delta_P\chi(D)=\lambda\,\operatorname{mass}(P)\big(w_1w_2-\mathcal E(p)\big).
\tag{1}
$$

这里 $\Delta_P f(D)=f(D+P)-f(D)$。删去 3 后只剩两轴，必为森林。[删点证明中的宽度约定](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L9259-L9277)保留连向已删顶点的质量，因而 $w_1,w_2$ 仍计入 $z,q$。式 (1) 允许任意有效单轴切口，包含多个处拼成的一个极点除子。其他轴同理。$\lambda m$ 的单轴差分完全相同，故 $C$ 与所有单轴数据无关，下文也写作 $C(D)$。这里不把单个顶点当成整个三角形的顶点覆盖，较早的[顶点覆盖引理](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L8322-L8326)本身不够。

记 $f_u(t,g)=e^{t/2}u(t,g)$，$\alpha(u)$ 为其在各不可约类型和相应零点纵坐标上的傅里叶矩阵，重复零点计重数。取

$$
(p*q)(t,g)=\int_X p(x,h)q(t-x,h^{-1}g)\,dx\,dh,\qquad
B(u,v)=\mathcal E(u+v)-\mathcal E(u)-\mathcal E(v).
$$

按[谱包定义](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L1895-L1913)与[能量归一化](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L8072-L8088)，

$$
\begin{aligned}
\mathcal E(u)&=\tfrac12\|\alpha(u)\|_2^2,\\
T(p,q,z):=B(p*q,z)
 &=\operatorname{Re}\sum_{\rho,\gamma}
 \operatorname{tr}\bigl(\widehat q_{\rho,\gamma}\widehat p_{\rho,\gamma}
                         \widehat z_{\rho,\gamma}^{\,*}\bigr),\\
|T(p,q,z)|&\le \|\alpha(p)\|_2\|\alpha(q)\|_2\|\alpha(z)\|_2 .
\end{aligned} \tag{2}
$$

范数为各矩阵 Hilbert–Schmidt 范数的平方和开方。最后一步逐项用迹的乘积界，对两列用 Cauchy–Schwarz，对第三列用上确界。归一化中 $B(u,v)=2Q(f_u,f_v)$。因为 $(hk)^{-1}=k^{-1}h^{-1}$，矩阵乘法次序为先写 $\widehat q$ 再写 $\widehat p$。平衡卷积 $f_{p*q}=f_p*f_q$ 仍有大于 $1/2$ 的指数衰减，选小于两项衰减率的共同指数即可。目标是证明 $C=-\lambda T$。

## 2　复核原稿第 4 节　精确计算不等式的差额

设 $a,b,c$ 是 $12,23,13$ 上的有效光滑紧支增量。假定 $H$ 是 $13$ 上守卫 $a,b$ 的边，$P$ 是轴 3 上守卫 $H,c$ 的有效单轴极点。先不使用它们的具体构造。

### 2.1　加宽前后保持的是三重差分

在固定单轴数据下沿三条边取差分。三个宽度的增量依次是

$$
\mu(a)+\mu(c),\qquad \nu(a)+\mu(b),\qquad \nu(b)+\nu(c).
$$

故

$$
\Delta_a\Delta_b\Delta_c m
=\mu(a)\mu(b)\nu(c)+\nu(a)\nu(b)\mu(c). \tag{3}
$$

每项能量只涉及一条边，另两个增量在余下宽度中只作加法，没有混合差分。由 (1) 和 (3)，$\Delta_a\Delta_b\Delta_c\chi$ 对公共的单轴平移不变。这个结论不要求任何一个角点的 $\chi$ 单独不变。

把原基点同时增加足够大的三个单轴极点，记加宽后的基点为 $D^{\prime}$，令 $D_*=D^{\prime}+a+b+c$。要求从 $D_*$ 减去 $a,b,c,H,P$ 的任意子集所得至多 32 个角点都宽。给每个角点分别选择[宽度余量](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L5653-L5688)，每轴取所需补量的最大正部即可。即便某个角点的厚度为负，它仍是允许的除子。对每个有限问题单独作此选择，不需要对全部切片或截断有一个共同上界。

### 2.2　从上同调零映射到商映射

记 $W=H^0R(D_*)$，$J_U=\operatorname{im}(H^0R(D_*-U)\to W)$，$L=J_a+J_b$。由[惯性](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L5740-L5760)，宽角点仅有零次上同调。在这个有限图上使用自然的好截断

$$
R\ \longleftarrow\ \tau_{\le0}R\ \longrightarrow\ H^0R[0].
$$

两个箭头逐角都是拟同构，有限总化对外次数过滤后仍保持拟同构。这正是第一卷[有限比较证明](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L5845-L5866)中的操作。于是按[切口复形的外次数](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L5690-L5728)，零次上同调自然等于

$$
H^0 K_{U_1,\ldots,U_s}R(D_*)\simeq W/\sum_i J_{U_i}.
$$

这里只算最后一个余核，不需要先假定所有截面映射单射，也不需要给每个角点选择互不相容的分裂。

若 $V$ 守卫 $U_1,U_2$，在 $D_*-V$ 应用[守卫定义](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L5774-L5815)。复合

$$
H^0R(D_*-V)\longrightarrow W
\longrightarrow W/(J_{U_1}+J_{U_2})
$$

由自然性经过 $H^0K_{U_1,U_2} R(D_*-V)$，后者到终点双切口的映射为零。因此 $J_V\subseteq J_{U_1}+J_{U_2}$。先后代入两个守卫，得

$$
J_H\subseteq L,\qquad J_P\subseteq J_H+J_c\subseteq L+J_c.
$$

故有短正合列

$$
0\longrightarrow (L+J_c)/(L+J_P)\longrightarrow
W/(L+J_P)\longrightarrow W/(L+J_c)\longrightarrow0.
$$

这一步没有要求 $J_P\subseteq J_c$，也未把双切口上的零映射直接张量到任意复形。

### 2.3　闭环可能多出的项恰好带负号

[切口森林界](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L6424-L6451)检验的是所列切口。基点的非零边图可以含环。切口 $a,b,P$ 构成路径加一个标记，只有零次。由[切口欧拉数恒等式](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L8242-L8254)，其长度为在 $D_*-a-b-P$ 处作 $\Delta_a\Delta_b\Delta_P\chi$。由 (1)，只需对 $w_1 w_2-\mathcal E(p)$ 作 $a,b$ 差分。$b$ 改变 $w_2$ 和 $w_3$，但 $w_3$ 已经退出该式。结果为 $\lambda\mu(a)\mu(b)\operatorname{mass}(P)$。

切口 $a,b$ 在 $D_*-c$ 和 $D_*$ 都没有负次上同调，因为它们是路径。所有角点宽，外次数均非正，故也没有正次。对这两个零次对象的映射取锥，$K_{a,b,c}$ 只有 $-1,0$ 两种可能次数。负一次就是该映射的核。由上面的短正合列，得到比原稿 (5) 更精确的式子，左边可以用加宽前的基点 $D$ 计算。

$$
\begin{aligned}
&\lambda\mu(a)\mu(b)\operatorname{mass}(P)
                  -\Delta_a\Delta_b\Delta_c\chi(D)\\
&\qquad=\ell\big((L+J_c)/(L+J_P)\big)
        +\ell H^{-1}K_{a,b,c}R(D_*)\ \ge 0 .
\end{aligned} \tag{4}
$$

[第一卷对长度范畴的说明](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L8118-L8126)保证上述有限图的核、像和余核可计长度。只要求非负与可加性。若 $P=0$，把含零切口的复形看成恒等映射的锥，结论仍成立。任一增量为零时不等式直接成立。

**反向测试。** 若把闭环欧拉数直接换成右商长度，线性代数层面就可能错误。在 $\mathbb Q^5$ 内取 $J_a=\langle e_1\rangle$、$J_b=\langle e_2\rangle$、$J_c=\langle e_1+e_2,e_3,e_4\rangle$、$J_H=\langle e_1-e_2\rangle$、$J_P=\langle e_1-e_2+e_3\rangle$。取各交作为更低角点。两层像包含均成立，左商维数 2、右商维数 1。三切口 $a,b,c$ 两两交为零，向总空间求和的核却有一维，故闭环欧拉数为 0。式 (4) 的两个误差项均为 1。在隔离副本内用有理数矩阵求秩和核空间，得到同样的维数。这是对商与锥步骤的局部测试，不声称这些向量空间给出了算术框架。

## 3　复核原稿第 5 节　先固定比较点，再对全部测试取上确界

用 $A,B_0,C_0$ 表示 $a,b,c$ 在所有群标签上的时间支撑之并。固定此三条**增量**，假定均非零且

$$
d_0=\operatorname{dist}(A+B_0,C_0)>0.
$$

这项分离只限制增量，基点除子的支撑随意。取 $M>0$ 使 $[-M,M]$ 包含 $A+B_0$ 的闭一邻域和 $C_0$，记

$$
D_\infty=\min_{s\in A+B_0,\ u\in C_0,\ \epsilon=\pm1}
       |e^{-s}-\epsilon e^{-u}|>0.
$$

正号情形用时间分离，负号情形用紧性。以下取 $\delta>0$ 充分小，使

$$
4\delta<\min(1,d_0/2,\log2),\qquad
12e^M\delta<D_\infty/2.
$$

### 3.1　两条不同边上的输入怎样变成同一条边上的测试

如第一卷[细分方法](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L8602-L8613)，把 $a,b$ 各自分成有限个非负光滑片。每片只有一个群标签，高度和时间直径均不超过 $\delta$。固定其中一对非零片 $a_i,b_j$，群标签为 $h,k$，时间支撑的最小闭区间为 $I,J$。令 $g=hk$，$L_0>1+\sup_{x\in A}e^{-x}$，与片号无关。

在 $13$ 边上造单色光滑切口 $H$，颜色 $g$，在 $I+J$ 取值 $L_0\delta$，在其 $\delta$ 邻域外取零，且 $0\le H\le L_0\delta$。若两片在绝对标签 $(t_r,g_r)$ 上同时活动，写 $x=t_1-t_2,y=t_2-t_3$。由 $g_1g_2^{-1}=h,\ g_2g_3^{-1}=k$ 得 $g_1g_3^{-1}=hk$。于是

$$
e^{t_1}H(x+y,hk)\ge
e^{t_1}a_i(x,h)+e^{t_2}b_j(y,k).
$$

这是[规则 4](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L5806-L5814)所需的所有绝对标签检验。共同顶点为 2，使用 $12$ 边的第一端单位是允许的，因为[交换端点](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L1928-L1953)后 $e^{t_2}e^{x}=e^{t_1}$。$H$ 守卫 $a_i,b_j$。其支撑时间直径至多 $4\delta$，离 $C_0$ 至少 $d_0-4\delta$，故 $H,c$ 构成同一对轴上的两个不相交紧支切口。

### 3.2　第二层守卫的一致界

用第一卷[分离接触核](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L8485-L8517) $V_{v,c}$，令 $V_c=\sum_v\beta_v V_{v,c}$，其中 $v$ 是轴 3 上的处，$\beta_v=[F_v:\mathbb Q_{v|_{\mathbb Q}}]/[F:\mathbb Q]$。取 $P_{ij}$ 在每个 $v$ 的持续量为[局部费用](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L2491-L2539)定义的上确界。要证明的是

$$
\exists\,K\ \ \forall\,i,j\ \ \forall\,(x,h)\in\operatorname{supp}a_i,\
(y,k)\in\operatorname{supp}b_j,\qquad
\operatorname{mass}(P_{ij})\le V_c(x+y,hk)+K\delta .
\tag{5}
$$

存在一个用于整对小片的 $P_{ij}$，不能随积分点更换。下面固定**任一**目标时间 $s=x+y$。对 $H$ 上任一活动点 $(t,g)$ 有 $|t-s|\le4\delta$。对 $v$ 的所有[局部图](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L2424-L2436)，只有轴 1 上的处 $gv$ 可能有这样的点。输入 $H,c$ 均无单轴 pin，故局部费用中的 pin 项为零。

**无穷处。** 可同时反射坐标，使第一个活动点坐标为 $e^{-t}$。另一个群标签为 $g$ 右乘 $v$ 处复共轭。令测试点 $\xi$ 从 $e^{-t}$ 向另一边的活动点移动 $8e^M\delta$。$e^{-t}$ 距 $e^{-s}$ 至多 $4e^M\delta$，故测试点严格在该对点之间。它距 $H$ 的全部活动坐标至少 $4e^M\delta$，距 $c$ 的全部活动坐标至少 $D_\infty/2$。由原文费用的 $1/2$ 因子，$H$ 的贡献不超过

$$
\tfrac12\,\frac{(4\delta)(L_0\delta)}{4e^M\delta}
=\frac{L_0}{2e^M}\delta .
$$

对 $c$ 的任意活动坐标 $u'$，

$$
\left|\frac1{|u'-\xi|}-\frac1{|u'-e^{-s}|}\right|
\le \frac{24e^M}{D_\infty^2}\delta .
$$

令 $C_1=\max_g\int c(u,g)\,du$。将正负坐标的两个积分相加再除二，得本测试费用至多

$$
V_{v,c}(s,g)
+\left(\frac{L_0}{2e^M}+\frac{24e^M C_1}{D_\infty^2}\right)\delta.
$$

费用对测试点取下确界只会更小。这个上界不依赖所选活动点对。

**有限处。** 设 $v$ 在素数 $r$ 上方，$l=\log r$，$d_v=|I_v|$ 为分歧指数。每个轨道中至多一个 $H$ 活动点，理由是它单色且时间直径小于 $\log2$。同轨的 $c$ 活动点必在 $t+ml$，$m\ne0$。于是

$$
|m|l\le2M,\qquad
M_v\big((t,g),(t+ml,g\alpha)\big)
=\frac{l}{d_v}e^{\min(t,t+ml)},\quad \alpha\in I_v\phi_v^m .
$$

同时刻的高阶分歧项消失。局部费用里 $H$ 自身的接触量为无穷，但它被这对不同切口的接触量截断，贡献至多 $L_0\delta\,l e^M$。对 $c$ 的所有项用未截断的接触量作上界，得到

$$
V_{v,c}(t,g)=l\sum_{m\ne0}
 e^{t+\min(0,ml)}
 \frac1{d_v}\sum_{\alpha\in I_v\phi_v^m}c(t+ml,g\alpha).
$$

这也核对了右乘、Frobenius 幂的正负和惯性群分母。令 $J_r=\lfloor2M/\log r\rfloor$，$C_2=\sup_{u,\alpha}(|c(u,\alpha)|+|\partial_u c(u,\alpha)|)$。在 $t,s$ 之间，非零项只可能有 $0<|m|\le J_r$。逐项求导给

$$
|V_{v,c}(t,g)-V_{v,c}(s,g)|
 \le 8\delta\,l J_r e^M C_2.
$$

故全部同轨测试的上界为 $V_{v,c}(s,g)+\delta\, l e^M(L_0+8J_r C_2)$。不同轨道无需测试，$l>2M$ 的各处费用全为零。

**先上确界，再加权。** 两种估计已对固定 $s$ 下的全部图与点对成立，空上确界按零处理。取上确界后由[规则 3](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L5797-L5805)得到合法的 $P_{ij}$。它只用有限多个处，是轴 3 上的**一个**单轴切口。利用[每个有理处上方的质量和为一](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L1069-L1097)，(5) 可取

$$
K=\frac{L_0}{2e^M}+\frac{24e^M C_1}{D_\infty^2}
  +e^M\sum_{\substack{r\ {\rm prime}\\\log r\le2M}}
           (\log r)(L_0+8J_r C_2).
$$

这里 $s$ 是任取的，$P_{ij}$ 的选取没有使用 $s$。这就核实了 (5) 的量词。原稿采用移动 $\sqrt\delta$ 的办法也够用，得到的是 $O(\sqrt\delta)$。

### 3.3　不能把小片数量乘到误差上

写 $a=\sum_i a_i,\ b=\sum_j b_j$。对任意基点 $D$，两次望远镜恒等式给

$$
\Delta_a\Delta_b\Delta_c\chi(D)
=\sum_{i,j}\Delta_{a_i}\Delta_{b_j}\Delta_c\chi
 \left(D+\sum_{i'<i}a_{i'}+\sum_{j'<j}b_{j'}\right).
$$

每一项用 (4) 上界，再对 (5) 用非负权 $a_i(x,h)b_j(y,k)$ 积分。总误差至多为
$\lambda K\delta\sum_{i,j}\mu(a_i)\mu(b_j)=\lambda K\delta\,\mu(a)\mu(b)$。
左边与 $\delta$ 无关。令 $\delta\downarrow0$，变换 $t=x+y,\ g=hk$，左乘保持群概率测度，得

$$
\Delta_a\Delta_b\Delta_c\chi(D)
 \le\lambda\int_X(a*b)(t,g)V_c(t,g)\,dt\,dg .
$$

$a*b$ 非负光滑紧支，时间支撑包含于 $A+B_0$。第一卷[极化显式公式](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L8510-L8548)可用在 $a*b,c$ 上。结合 $\mu(a*b)=\mu(a)\mu(b)$、$\nu(a*b)=\nu(a)\nu(b)$，右边恰等于 $\lambda\big(\Delta_a\Delta_b\Delta_c m-T(a,b,c)\big)$。相减得到

$$
\boxed{\quad\Delta_a\Delta_b\Delta_c C(D)\le -\lambda T(a,b,c).\quad} \tag{6}
$$

也可用原文更早的[非对角能量公式](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L2152-L2198)复核因子和符号。这里没有把上确界直接换成积分等式，等号来自下一节。

## 4　复核原稿第 6 节　直接夹住未知常数

这次直接使用 $C$，不预先消去候选值。这样能分别核对差分左边的上同调极限和右边的谱极限。

### 4.1　七个角只需有一条边的谱包足够小

设 $(d_1,d_2)$ 是 $p$ 的任意一对余量。用 (1) 改变单轴数据而保持 $C$。按[惯性定义](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L5740-L5757)，只需考虑被计入集合内部的边。

* 在 $(d_1,d_2,0)$ 处，用 $\{1,2\}$ 给上界、$\{3\}$ 给下界，故只可能有 $H^1$，$\chi\le0$。
* 在 $(-d_1,-d_2,0)$ 处，用 $\{1,2\}$ 给下界、$\{3\}$ 给上界，故只可能有 $H^2$，$\chi\ge0$。

代入 $m(D)$ 得

$$
|C(p,q,z)|\le\lambda\left(d_1\mathcal E(q)+d_2\mathcal E(z)\right).
$$

对 $q$ 与 $z$ 分别改用 $\{2,3\}$ 与 $\{1,3\}$，结论按端点相应置换。特别地 $\lambda=0$ 时已完成证明。

令 $\eta=1/4$。若平衡侧的任意实光滑函数 $f$ 具有衰减率 $\eta$，且其谱包为 $\alpha(p)$，按[谱包余量引理](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L8674-L8707)的第一部分，取 $k\ge2$ 充分大，存在常数 $K_0$ 使

$$
\begin{aligned}
\max(d_1,d_2)&\le K_0\|f\|_{\eta,k},\qquad
\|\alpha(p)\|_2\le K_0\|f\|_{\eta,k},\\
|C(p,q,z)|&\le \lambda K_0\|f\|_{\eta,k}
              (\mathcal E(q)+\mathcal E(z)).
\end{aligned}\tag{7}
$$

第二个不等式来自对 $f$ 分部积分两次，再用[固定层零点计数](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L1853-L1860)对 $(1+|\gamma|)^{-4}$ 求和。范数为 $\max_{0\le j\le k}\sup_{t,g}e^{\eta|t|}|\partial_t^j f(t,g)|$。常数与实际边的极点、质量和支撑位置无关。此处没有套用原文针对星形误差的二次小量结论，也没有由“小能量”倒推“小余量”。

### 4.2　非紧支插值与截断

原来 $p,q,z$ 是任意允许的实光滑有符号边。令 $\sigma=\pm1$。按[第一卷指定支撑的正插值](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L2275-L2323)，输入 $\sigma f_p,-f_q,-f_z$，输出衰减率取 1，三个支撑分别选 $[1,\infty),[1,\infty),(-\infty,-1]$。对每个输入分别应用定理，乘回 $e^{-t/2}$，得有效边 $a^\sigma,b^-,c^-$，满足

$$
\alpha(a^\sigma)=\sigma\alpha(p),\qquad
\alpha(b^-)=-\alpha(q),\qquad \alpha(c^-)=-\alpha(z).
$$

这里有两项容易漏看的条件。[配套论文的推论 6.5](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-holomorphy-and-positive-interpolation-December-25-2026/build/main.tex#L1874-L1903)允许有指定衰减率的光滑输入，超出了摘要所举的紧支情形。[标量插值在零频的自由常数](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-holomorphy-and-positive-interpolation-December-25-2026/build/main.tex#L1827-L1859)对所有标签相同，转为矩阵后只作用于不变向量。非平凡既约类型的不变投影为零，平凡类型在 $1/2$ 处没有零点。故所需**全部矩阵值**确实匹配。前两条边可共用相同时间半轴，(6) 检验的是时间之和与第三边的分离。

对上述边 $u$ 令 $u_N=\theta_Nu$，$0\le\theta_N\le1$，在 $[-N,N]$ 上等于一，在 $[-N-1,N+1]$ 外为零，各阶导数按阶数一致有界。由乘积求导及平衡函数的衰减率 1，

$$
\|f_{u-u_N}\|_{1/4,k}=O(e^{-3N/4}).
\tag{8}
$$

插值中心固定在 $1$ 或 $-1$，从平移后的衰减范数换回原坐标只需固定常数。由 (7)，各截断谱包以同一速率趋向目标谱包，故所有相关能量有界。

### 4.3　两个方向使用同一条单侧不等式

在 (6) 中取增量 $a^\sigma_N,b^-_N,c^-_N$。它们非负光滑紧支，前两项时间之和至少为 2，最后一项至多为 $-1$。零增量直接给平凡不等式。下表以 0 表示该坐标的下端，以 1 表示上端。

| $\sigma$ | 三条边的基点 | 目标 $(p,q,z)$ 所在角 | 符号 $(-1)^{3-i-j-k}$ |
|---|---|---|---:|
| $-1$ | $(p,q,z)$ | $(0,0,0)$ | $-1$ |
| $+1$ | $(p-a^+_N,q,z)$ | $(1,0,0)$ | $+1$ |

在第一行，第一坐标若非目标值，$\alpha(p+a^-_N)=-\alpha(a^--a^-_N)$。在第二行，非目标的第一坐标满足 $\alpha(p-a^+_N)=\alpha(a^+-a^+_N)$。两行中，第二或第三坐标若非目标值，其谱包分别为 $-\alpha(b^--b^-_N)$ 或 $-\alpha(c^--c^-_N)$。因而每行其余七个角都至少有一个小尾部代表。由 (7)、(8)，各自的 $C$ 为 $O(e^{-3N/4})$。**被控制的是 $C$，完整的 $\chi$ 无需趋零。**

由 (2) 对三个输入依次作差，谱侧有

$$
T(a^\sigma_N,b^-_N,c^-_N)
  =\sigma T(p,q,z)+O(e^{-3N/4}).
$$

因此对于两种 $\sigma$，(6) 都给出

$$
\sigma C(p,q,z)\le-\sigma\lambda T(p,q,z)+O(e^{-3N/4}).
$$

先固定 $N$ 在第 3 节令 $\delta\downarrow0$，才得到所用的 (6)。此后再令 $N\to\infty$。系数 $K$ 可以随 $N$ 增长，不需要交换两个极限。两种符号分别给出上下界，得

$$
\boxed{\chi(D)=\lambda\big(w_1w_2w_3-w_3\mathcal E(p)
-w_1\mathcal E(q)-w_2\mathcal E(z)-B(p*q,z)\big).} \tag{9}
$$

## 5　结论的边界

* 第一卷[原问题](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L9459-L9486)要求确定扣除匹配项后、与单轴极点无关的常数。式 (9) 对任意允许的三条带符号边给出唯一值。若从矩形减去三个有效消失条件 $a,b,c$，代入 $p=-a,q=-b,z=-c$，修正项为 $+\lambda B(a*b,c)$。任一边零谱包时恢复森林结果。
* 一致性检验有两种。倒转路径把 $p,q,z$ 换成 $\check q,\check p,\check z$，其中 $\check u(x^{-1})=e^{t_x}u(x)$，则 $\check q*\check p=\check{(p*q)}$。取伴随与迹的实部保证结果不变。独立地，用[第一卷隔离和平移一个 ζ 零点](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L8894-L8972)的边 $u$，令 $p=q=u,\ z(t,g)=e^{-s/2}u(t-s,g)$，零宽度、$\lambda=1$ 时得到 $-2m_0\cos(\omega s)$，$m_0$ 为正纵坐标 $\omega$ 处的重数。三份能量都固定为 $m_0$，故匹配和与正平方根行列式均不能作通式。
* 这一推导适用于三轴，包括任意实宽度、带符号输入和非紧支基点。它给出欧拉示性数，不分别确定一般三角形的各次上同调长度。证明未用第 26 篇的整数维数下界，也未把[张量例子](./triangle-tensor.md)或程序当作上同调证明。本次由原推导者复核，尚无第三方审稿或形式化验证。
