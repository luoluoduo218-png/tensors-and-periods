# 三角形的欧拉示性数怎样读出三条边的共同信息

2026 年 12 月 27 日 · ATG / Q27 · 第 26 篇的独立分题，保留原篇号

[原问题](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L9459-L9486) · [第 26 篇 §2.2](../../triangle/triangle.pdf) · [原张量的逐项实现](./triangle-tensor.md) · [有限检验](./check.py)

**结论与状态。** 在 OpenAI《合成算术上同调 I》给出的三轴框架及其谱论输入下，下面推出三角形修正项的公式。沿路径 $1\to2\to3$ 把两条有向边卷积，再与 $13$ 边做能量的实极化，取负号。由此得到同样三份能量、同样三个调整宽度下不同的欧拉示性数。这是本笔记的新推导，尚待独立审读。引用固定在 [2026 年 12 月 25 日稿](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/paper.pdf)，未重证其算术输入，也不讨论四边以上的环。

## 1　公式和一个能区分两个候选值的例子

三条边的**带符号**厚度记为 $p=p_{12}, q=p_{23}, z=p_{13}$。采用[原文约定](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L670-L698)，有效消失条件 $a$ 写成 $-a$。厚度 $p$ 对两端宽度分别贡献 $\mu(p)=\int p$ 和 $\nu(p)=\int e^t p$。三个 $w_i$ 已计入一切边的质量。记

$$
m=w_1w_2w_3-w_3\mathcal E(p)-w_1\mathcal E(q)-w_2\mathcal E(z).
$$

在共同的全虚有限伽罗瓦层上，取 $X=\mathbb R\times G$，实轴用 Lebesgue 测度，有限群用均匀概率测度。令

$$
(p*q)(t,g)=\int_X p(x,h)q(t-x,h^{-1}g)\,dx\,dh,\qquad
B(u,v)=\mathcal E(u+v)-\mathcal E(u)-\mathcal E(v).
$$

**三角形公式。** 对满足第一卷[星形定理假设](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L8090-L8126)的任一三轴框架，取其矩形归一化 $\lambda$，则

$$
\boxed{\quad \chi(D)=\lambda\{m-B(p*q,z)\}.\quad} \tag{1}
$$

[该卷实际构造](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L35904-L35927)中 $\lambda=1$。若写成从矩形扣除三个有效条件 $a,b,c$，则在调整后的宽度上，匹配项以外要**加** $\lambda B(a*b,c)$。

先看原文提出的 $w_1=w_2=w_3=0$、三条边能量同为 $E>0$ 的情形。匹配和给 $0$，原文的正平方根矩阵给 $2E^{3/2}$，两者均指 $\lambda=1$。取一个正纵坐标 $\omega$ 的 ζ 零点，重数为 $m_0$。按第一卷[孤立单个零点的构造及其平移](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L8894-L8972)，有光滑有效边 $u$，只在平凡表示的 $\pm\omega$ 处有值，均为 $1$。取

$$
p=q=u,\qquad z(t,g)=e^{-s/2}u(t-s,g).
$$

每次调整单轴极点使三个宽度归零。三份能量恒为 $E=m_0$，第三条边的两份谱值是 $e^{\pm i\omega s}$。由 (1) 得

$$
\chi(D)=-2m_0\cos(\omega s).
$$

| $s$ | $0$ | $\pi/(2\omega)$ | $\pi/\omega$ |
|---|---:|---:|---:|
| $\chi(D)$ | $-2m_0$ | $0$ | $2m_0$ |

第一列已同时排除两个候选值作为通式。这里没有假定零点简单。把三条边全换成负号后再调整宽度，表中三数全变号。若要任意给定的 $E>0$，把三条边同乘 $\sqrt{E/m_0}$，表中结果乘 $(E/m_0)^{3/2}$。

## 2　第 26 篇的中间顶点与谱矩阵

[第 26 篇](../../triangle/triangle.pdf)在一个顶点先露出两条输入腿，保留共享标签，然后检验剩下的一条边。在这里，给三轴绝对标签 $x_i=(t_i,g_i)$，同一中间顶点迫使

$$
x_1x_3^{-1}=(x_1x_2^{-1})(x_2x_3^{-1})=(x+y,hk).
$$

先固定两条输入的标签 $(x,h),(y,k)$，比较第三边，再对标签积分。这解释了为何要试卷积。要证明卷积真的给出欧拉示性数，还需要第 4 至 6 节的守卫与插值。第 26 篇的整数维数下界本身不提供上同调长度。[附记](./triangle-tensor.md)反过来从 (1) 逐个系数恢复第 26 篇所有张量幂。

明确写出[谱包与能量](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L8072-L8088)。对既约酉表示 $\rho$ 与其完备 Artin 函数的零点纵坐标 $\gamma$，记

$$
\widehat p_{\rho,\gamma}=\int_X e^{(1/2+i\gamma)t}p(t,g)\rho(g)^{-1}\,dt\,dg,
\qquad \mathcal E(p)=\frac12\sum_{\rho,\gamma}\|\widehat p_{\rho,\gamma}\|_{\rm HS}^2.
$$

每个零点按重数计，谱包 $\alpha(p)$ 指这些矩阵的全体。令 $f_p=e^{t/2}p$，则 $f_{p*q}=f_p*f_q$。两因子的各阶导数以某个共同指数 $b>1/2$ 衰减，卷积及各阶导数可用 $O((1+|t|)e^{-b|t|})$ 控制，故仍是[允许的边](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L1920-L1953)。换元立即有

$$
\mu(p*q)=\mu(p)\mu(q),\quad \nu(p*q)=\nu(p)\nu(q),\quad
\widehat{p*q}=\widehat q\,\widehat p .
$$

最后一个次序来自 $(hk)^{-1}=k^{-1}h^{-1}$。因而

$$
B(p*q,z)=\operatorname{Re}\sum_{\rho,\gamma}
      \operatorname{tr}(\widehat q_{\rho,\gamma}\widehat p_{\rho,\gamma}
                           \widehat z_{\rho,\gamma}^{\,*}).\tag{2}
$$

用第一卷的[双线性记号](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L1895-L1913)，本文 $B(u,v)=2Q(f_u,f_v)$，极化已抵消能量前的 $1/2$。酉换基及升层均不改变结果。倒转边取伴随，循环换起点用迹的循环性，反向绕环取共轭，实部不变。用 Hilbert–Schmidt 范数的乘积界、两列的 Cauchy–Schwarz 不等式和第三列的上确界得绝对收敛，且

$$
|B(p*q,z)|\le 2\sqrt2\sqrt{\mathcal E(p)\mathcal E(q)\mathcal E(z)}. \tag{3}
$$

若任一谱包为零，(1) 回到第一卷的森林公式。

**什么时候能恰好得到正平方根行列式？** 仅讨论三条边都与群标签无关且能量均为正的情形。这时只有 ζ 零点参加求和，按正负纵坐标配对，能量恰为正纵坐标一侧的平方和。记这一侧的三列谱值为 $P_j,Q_j,Z_j$，重根重复列入。由

$$
|B(p*q,z)|=2\left|\operatorname{Re}\sum_j Q_jP_j\overline{Z_j}\right|
\le 2\|P\|_2\|Q\|_2\|Z\|_\infty
\le 2\sqrt{\mathcal E(p)\mathcal E(q)\mathcal E(z)}
$$

可见正平方根行列式给出 $\chi/\lambda$ 的上界（$\lambda>0$）。等号要求三列集中在同一个正纵坐标的单根及其共轭上，且 $Q_jP_j\overline{Z_j}$ 为负实数。因为最后一步等号要求 $Z$ 只有一个非零坐标，倒推前一步，$P,Q$ 也只能在该坐标非零。反过来这两个条件足够。这里用到 ζ 在 $1/2$ 处不为零，未把此界直接移用于有中心零点的一般表示。

## 3　控制只剩一个小谱包的角点

置 $C=\chi-\lambda m$，$\Psi=C+\lambda B(p*q,z)$。根据[去点差分](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L9459-L9486)，$C$ 与所有单轴极点数据无关。非满三角形的情形也成立，此时[森林定理](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L9207-L9223)给 $C=0$。故 $\Psi$ 也只依赖三条边。暂时不假定它只依赖谱包。

取 $p$ 的任意一对[宽度余量](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L5653-L5673) $(d_1,d_2)$。改变单轴极点，令调整宽度分别等于下表两行。对集合 $\{1,2\}$ 作惯性检验时只须为内部的 $p$ 选余量，单点 $\{3\}$ 无需余量。这是[惯性界](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L5740-L5757)中特别重要的量词。

| 调整宽度 | 用于次数下界的集合 | 用于次数上界的集合 | 可能的次数 | 欧拉数 |
|---|---|---|---|---|
| $(d_1,d_2,0)$ | $\{3\}$ | $\{1,2\}$ | $1$ | $\chi\le0$ |
| $(-d_1,-d_2,0)$ | $\{1,2\}$ | $\{3\}$ | $2$ | $\chi\ge0$ |

把 $m$ 代入，两边夹出

$$
|C(p,q,z)|\le\lambda\big(d_1\mathcal E(q)+d_2\mathcal E(z)\big). \tag{4}
$$

其他两边同理。固定层与 $0<\eta<1/2$。第一卷[谱包余量引理及其证明](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L8674-L8707)给常数 $K,k$。只要实光滑函数 $f$ 在各零点的普通傅里叶矩阵恰为 $\alpha(p)$，就可选取

$$
\max(d_1,d_2)\le K\|f\|_{\eta,k},\qquad
\mathcal E(p)\le K\|f\|_{\eta,k}^2,\qquad
\|f\|_{\eta,k}=\max_{j\le k}\sup_{t,g}e^{\eta|t|}|\partial_t^j f(t,g)|.
$$

这里的代表可以与实际的 $f_p$ 相差很大。由 (3)、(4) 得到后面唯一需要的极限结论。

> 三条边中，只要任一条的谱包能由上述范数趋零的函数代表，另两条能量有界，就有 $\Psi\to0$。

## 4　打开中间顶点，比较两个商

下文 $\Delta_a$ 一律表示把所在边增加 $a$ 后的值减去原值，单轴极点保持固定。设 $a,b,c$ 是分别在 $12,23,13$ 上的非负光滑紧支撑增量。先证明一个有限的比较。

**两层守卫引理。** 假设 $13$ 上的紧支撑有效边 $H$ 守卫 $a,b$，轴 3 上的有效极点除子 $P$ 守卫 $H,c$。则在任意基点 $D$，

$$
\Delta_a\Delta_b\Delta_c\chi(D)
\le \lambda\,\mu(a)\mu(b)\operatorname{mass}(P). \tag{5}
$$

**证明。** [守卫的定义](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L5774-L5815)是给两个切口同时施加条件所得的复形，在增加守卫后，其诱导的上同调映射为零。原文把这个复形称作 slot，下文记为 $K$。对三个切口，按[原文的总复形约定](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L5690-L5728)，以 $T=D+a+b+c$ 为终点，有

$$
\chi(K_{a,b,c} R(T))=\Delta_a\Delta_b\Delta_c\chi(D).
$$

先把三个单轴极点同时加大到使下文用到的有限多个角点全都充分宽，包括从 $T$ 减去 $a,b,c,H,P$ 任意子集的角点。各角点有有限余量，故能同时做到。左端数值保持不变，因为 $C$ 无关单轴极点，且直接展开得

$$
\Delta_a\Delta_b\Delta_c m
=\mu(a)\mu(b)\nu(c)+\nu(a)\nu(b)\mu(c). \tag{6}
$$

事实上，三个含能量的项对其余两条边至多分别给出一次相加的变化，没有混合项。只剩宽度乘积的两种分配。

在加宽后的终点，写 $W=H^0R(T)$，$I_U=\operatorname{im}(H^0 R(T-U)\to W)$。各角点仅有零次上同调，按外次数过滤总复形可得

$$
H^0 K_{U_1,\ldots,U_s}R(T)
= W/(I_{U_1}+\cdots+I_{U_s}).
$$

因此若 $V$ 守卫 $U_1,U_2$，从 $T-V$ 到 $T$ 的双切口零次商映射为零，推出 $I_V\subseteq I_{U_1}+I_{U_2}$。两次使用，得到

$$
 I_P\subseteq I_H+I_c\subseteq I_a+I_b+I_c,\qquad
 \frac{W}{I_a+I_b+I_P}\ \twoheadrightarrow\
 \frac{W}{I_a+I_b+I_c}. \tag{7}
$$

现在必须区分两个商的长度和相应欧拉数。

* 切口列表 $a,b,P$ 是一条路径加一个标记。[切口森林界](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L6424-L6451)给出仅有零次上同调，即使基点已有三角形也成立。由[删去轴 3 的公式](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L9459-L9477)，其欧拉数等于在 $T-a-b-P$ 处对 $\lambda\operatorname{mass}(P)(w_1w_2-\mathcal E(p_{12}))$ 作 $a,b$ 两次差分。$b$ 不动 $w_1$ 和 $p_{12}$，只给 $w_2$ 增加 $\mu(b)$。再差分 $a$，得到 $\lambda\operatorname{mass}(P)\mu(a)\mu(b)$。
* 切口列表 $a,b,c$ 闭合成环。先看 $K_{a,b}$ 在 $T-c,T$ 两处的值。路径森林界排除负次数，全角点充分宽排除正次数。再对这两个零次对象取锥，$K_{a,b,c}$ 只可能在 $-1,0$ 次有上同调。故它的欧拉数是右商的长度减去 $\ell H^{-1}$，至多为右商的长度。

由 (7) 及长度的非负可加性得到 (5)。整个论证没有要求闭环切口正则。$\square$


## 5　支撑分离时，三重差分有固定符号

用 $\operatorname{supp}_t$ 表示所有颜色的时间支撑之并。对 §4 的增量，假定

$$
\operatorname{dist}\big(\operatorname{supp}_t a+\operatorname{supp}_t b,\,
                              \operatorname{supp}_t c\big)>0 . \tag{8}
$$

集合加法表示取所有两两之和。有一个增量为零时结论平凡。下面证明

$$
\Delta_a\Delta_b\Delta_c\Psi\le0. \tag{9}
$$

**第一层守卫。** 取小的 $\delta>0$，把 $a,b$ 分别写成有限个非负光滑小片之和，每片仅有一种颜色，时间支撑直径至多 $\delta$，高度至多 $\delta$。先对时间用非负光滑单位分解，再把高度过大的片分成若干等份即可。

任取一对非零小片 $a',b'$，颜色为 $h,k$，支撑在长度至多 $\delta$ 的最小闭区间 $I,J$。在 $13$ 边的颜色 $hk$ 上造光滑函数 $H$，在 $I+J$ 取常数 $L\delta$，在其 $\delta$ 邻域外为零，其间介于二者之间，其他颜色取零。取 $L>1+\sup_{x\in\operatorname{supp}_t a}e^{-x}$。固定任意三轴的绝对标签。只要两片同时为正，就有

$$
H(x+y,hk)\ge a'(x,h)+e^{-x} b'(y,k).
$$

乘 $e^{t_1}$ 正是 $e^{t_1}H\ge e^{t_1}a'+e^{t_2}b'$。故[框架规则 4](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L5806-L5814)使 $H$ 成为所需守卫。它的时间直径至多 $4\delta$，高度 $O(\delta)$，当 $\delta$ 充分小时离 $c$ 仍有一致的正距离。这里 $H$ 只是比较用的上界，不能把它当成卷积。

**第二层守卫。** 按第一卷[分离接触核](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L8485-L8517)，在轴 3 的处 $v$ 上以 $c$ 为固定边定义 $V_{v,c}$，记

$$
V_c(t,g)=\sum_v\beta_v V_{v,c}(t,g),\qquad
\beta_v=\frac{[F_v:\mathbb Q_{v|_{\mathbb Q}}]}{[F:\mathbb Q]}.
$$

现说明可以取轴 3 的极点守卫 $P=P(a',b')$，使对该对小片支撑内**每一对** $(x,h),(y,k)$ 都有

$$
\operatorname{mass}(P)\le V_c(x+y,hk)+\varepsilon(\delta),
\qquad \varepsilon(\delta)\longrightarrow0 .\tag{10}
$$

这是第一卷[单色小片估计](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L8602-L8640)的同一个局部比较。这里直径与高度多了固定常数，需核对误差一致性。固定 $v$ 和 $g=hk$，仅有轴 1 上的处 $gv$ 所给的图含 $H$。取 $H$ 上活动点 $(t,g)$ 和 $c$ 上任一同图活动点，应用[局部费用定义](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L2491-L2539)。

* 在无穷处，令 $h_+=1$，$h_-$ 为 $v$ 处复共轭。把第一点放在 $e^{-t}$，从这里朝第二点移动 $\sqrt\delta$ 作测试点。两边的时间紧且分离，故测试点严格在中间。$H$ 的质量为 $O(\delta^2)$，分母至少为 $\sqrt\delta/2$，贡献为 $O(\delta^{3/2})$。$c$ 的分母一致远离零，其费用至多为
  $$
  V_{v,c}(t,g)+O(\sqrt\delta)
  =\frac12\sum_{\sigma=\pm1}\int
  \frac{c(u,gh_\sigma)}{|e^{-t}-\sigma e^{-u}|}\,du+O(\sqrt\delta).
  $$
* 在素数 $s$ 上方，写 $l=\log s$，$I_v$ 为惯性群，$\phi_v$ 为算术 Frobenius 的提升。$4\delta<\log2$ 时，每个轨道仅有至多一个 $H$ 上的活动点。$c$ 的同轨道活动点时间是 $t+jl$，$j\ne0$。没有同时刻分歧项。把每个被截断的接触量换成未截断的上界，$c$ 的费用至多为
  $$
  V_{v,c}(t,g)=l\sum_{j\ne0}e^{\min(t,t+jl)}
    \frac1{|I_v|}\sum_{\xi\in I_v\phi_v^j}c(t+jl,g\xi).
  $$
  $H$ 自身的项受两条切口之间的接触量截断，贡献 $O(\delta)$。固定的时间跨度限制 $|j|\log s$，只有固定有限多个 $(s,j)$ 需要考虑。

各处取活动点对费用的上确界，无点对则取零。这些持续量按[规则 3](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L5797-L5805)给一个守卫。有限多个核在共同的分离紧集上一致连续，$H$ 的时间范围含有所有 $x+y$ 且直径 $O(\delta)$。故取上确界后仍可在每个 $x+y$ 计算右端，只需加一致的 $o(1)$。按 $\beta_v$ 求和得到 (10)。

**求和与极化。** 沿两组小片分别作望远镜求和，每一对小片用 (5)，基点平移不影响上界。用 (10) 时，将其两端对 $a'(x,h)b'(y,k)$ 加权积分。所有误差之和至多为 $\lambda\varepsilon(\delta)\mu(a)\mu(b)$，不随小片数额外增长。令 $\delta\to0$，得到

$$
\begin{aligned}
\Delta_a\Delta_b\Delta_c\chi
&\le\lambda\int_{X^2}a(x,h)b(y,k)V_c(x+y,hk)\,dx\,dh\,dy\,dk\\
&=\lambda\int_X(a*b)(t,g)V_c(t,g)\,dt\,dg\\
&=\lambda\{\mu(a)\mu(b)\nu(c)+\nu(a)\nu(b)\mu(c)-B(a*b,c)\}.
\end{aligned}
$$

最后一步对 $a*b,c$ 用[极化显式公式](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L8510-L8545)，其支撑条件正由 (8) 保证。比较 (6)，并注意 (2) 是实三线性的，便得 (9)。没有对重叠支撑直接套用分离接触核。

## 6　同一目标放在两个角，消去余项

现在任取原来的三条有符号边 $p,q,z$，不附加支撑条件。用[指定支撑的正插值](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L2275-L2297)，对平衡函数或其负函数插值，再乘 $e^{-t/2}$，得到下列有效光滑边。

| 边增量 | $A^-$ | $A^+$ | $B^-$ | $C^-$ |
|---|---|---|---|---|
| 谱包 | $-\alpha(p)$ | $\alpha(p)$ | $-\alpha(q)$ | $-\alpha(z)$ |
| 时间支撑所在半轴 | $[1,\infty)$ | $[1,\infty)$ | $[1,\infty)$ | $(-\infty,-1]$ |

上标只标记谱包的符号。给这些边乘同一族光滑截断函数，在 $[-N,N]$ 上等于一，在 $[-N-1,N+1]$ 外等于零，值域 $[0,1]$ 且各阶导数一致有界。截断后加下标 $N$。平衡函数衰减指数大于 $1/2$，所以被舍弃的尾部在 §3 的 $\|\cdot\|_{\eta,k}$ 中趋零。每个立方体的三个增量满足 (8)，因为前两个时间的和至少为 $2$，第三个至多为 $-1$。

1. 以 $(p,q,z)$ 为下角，增量取 $A^-_N,B^-_N,C^-_N$。三重差分中目标系数是 $-1$。其余七角至少有一条边的谱包可用一个舍弃尾部的负值代表。例如 $\alpha(p+A^-_N)=-\alpha(A^--A^-_N)$。其余两条边的能量有界。由 §3，七项均趋零。在 (9) 中取极限，得 $-\Psi(p,q,z)\le0$。
2. 以下角 $(p-A^+_N,q,z)$ 和增量 $A^+_N,B^-_N,C^-_N$ 再做一次。目标改在 $(1,0,0)$ 角，系数变为 $+1$。第一坐标若在下端，$\alpha(p-A^+_N)=\alpha(A^+-A^+_N)$。若在上端又不是目标，另外两条边至少一条在上端，仍有小谱包。故其余七项也都趋零。得到 $+\Psi(p,q,z)\le0$。

合并得 $\Psi=0$，证毕。此处不要求 $\chi$ 对厚度连续，也不曾在证明前假定它仅由谱包决定。

## 7　复核范围

优先审读 (7) 的商映射方向、(10) 取上确界后的统一误差，以及 §6 第二个立方体的角点符号。三处分别决定上界、常数与等号。第一卷在[零点部分](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L1831-L1859)说明了所用的算术输入，本笔记把原文的框架构造、森林结果、显式公式和正插值作为前提。

[复算程序](./check.py)独立展开质量多项式，检查两个立方体、非交换卷积的次序和[旧张量的实现](./triangle-tensor.md)。这些有限检验不验证第一卷的存在定理，也不代替上述解析估计和上同调证明。

本次在隔离副本中用 Python 3.15 标准库运行。质量差分和两组角点均通过。对 $n=1,2,3,4$ 检查了阶为 $8,32,128,512$ 的群上全部 $340$ 个矩阵单位和一对次序敏感的卷积。对 $(n,r)=(1,2),(2,3),(3,5),(4,7),(5,11)$ 检查了合计 $37\,448$ 个相接系数和五组稠密输入的收缩。均为整数或有理数精确运算。
