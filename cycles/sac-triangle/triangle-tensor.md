# 第 26 篇的三角张量如何逐项出现在修正项中

[返回三角形公式](./README.md) · [第 26 篇](../../triangle/triangle.pdf) · [三角网络原稿](../../triangle/triangle.tex) · [有限核验](./check.py)

设 $n\ge1$，$d=2^n$，$r$ 为素数，$i,j,k$ 是 $n$ 位串，$h(i,j,k)$ 为三串逐位全相同的次数。把第 26 篇张量的三个输出分别同实矩阵 $X,Y,Z$ 配对，所得三线性型是

$$
\mathcal T_r(X,Y,Z)=
\sum_{i,j,k} r^{2h(i,j,k)} X_{ij}Y_{jk}Z_{ki}.
$$

**命题。** 接受[主文公式 (1)](./README.md)和第一卷的紧支撑谱包下界。在第一卷归一化 $\lambda=1$ 下，有一个有限伽罗瓦层和三个实线性映射，把 $X,Y,Z$ 分别送到 $23,12,13$ 上光滑、紧支撑、有符号的边 $q,p,z$。所有单轴极点都可取零，所有调整宽度也为零，并有

$$
-\chi(D)=\mathcal T_r(X,Y,Z). \tag{A}
$$

只需在矩阵单位上取值，便能读出旧张量的每个系数，包括支撑外的零。

## 1　造出任意所需维数的实表示

令 $N=2d$，$\zeta=\exp(2\pi i/N)$，$K=\mathbb Q(\zeta)$，$\theta=3^{1/N}$。取全虚伽罗瓦层 $F=K(\theta)$，即 $x^N-3$ 的分裂域。

先核对群的大小。$4\mid N$，所以 $i=\sqrt{-1}\in K$。若 $\sqrt3\in K$，则 $(-1+i\sqrt3)/2\in K$，与分圆域次数 $\varphi(3N)=2\varphi(N)$ 矛盾。$\operatorname{Gal}(F/K)$ 通过 $\sigma\mapsto\sigma(\theta)/\theta$ 嵌入 $N$ 次单位根。由于 $N$ 为二的幂，任一真子群都会固定 $\theta^{N/2}=\sqrt3$。故该嵌入满射。整个群 $G=\operatorname{Gal}(F/\mathbb Q)$ 在根 $\zeta^j\theta$ 上忠实作用为

$$
j\longmapsto s j+b\pmod{N},\qquad s\in(\mathbb Z/N)^\times,\quad b\in\mathbb Z/N.
$$

比较阶数 $N\varphi(N)$ 可知这些仿射变换全部出现。

在实置换表示中取 $d$ 个正交单位向量 $v_j=(e_j-e_{j+d})/\sqrt2$，$0\le j<d$。它们的张成空间在 $G$ 下稳定，因 $s$ 为奇数。所得表示 $\rho$ 的矩阵为带符号置换矩阵。其复化仍既约。事实上平移 $j\mapsto j+1$ 在此空间复化上有 $d$ 个不同的奇频率特征线，乘以奇数的变换在这些线间传递。任一非零不变子空间是一些特征线的和，故为全空间。

## 2　把自由矩阵放进同一份时间函数

选任意非零实光滑紧支撑函数 $u$，令 $\widetilde u(t)=u(-t)$，$f=u*\widetilde u$。普通时间傅里叶变换用正号，于是 $\widehat f(\gamma)=|\widehat u(\gamma)|^2$。对每个 $d$ 阶实矩阵 $A$ 定义

$$
S_A(t,g)=e^{-t/2}f(t)\,d\,\operatorname{tr}(A\rho(g)).
$$

由 Schur 正交性，对于每个既约类型 $\pi$，取 $\rho$ 本身为该类型的代表，有

$$
\frac{d}{|G|}\sum_{g\in G}\operatorname{tr}(A\rho(g))\pi(g)^{-1}
=\begin{cases} A,&\pi=\rho,\\ 0,&\pi\ne\rho .\end{cases}
$$

在 $\pi=\rho$ 时，第 $(i,j)$ 项由 $\rho(g)_{ba}\overline{\rho(g)_{ji}}$ 的平均得到 $A_{ij}$。特别地，平凡类型消失，$S_A$ 在每一时刻的群平均为零，因此两端质量都为零。

记 $\mathcal Z_\rho$ 为带重数的零点纵坐标。定义

$$
\kappa=\sum_{\gamma\in\mathcal Z_\rho}|\widehat u(\gamma)|^6.
$$

[第一卷零点计数](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L1853-L1860)与光滑紧支撑给出收敛。若 $\kappa=0$，则任意 $S_A$ 的整个谱包都为零。取 $A=I_d$，其平衡函数在 $(0,1_G)$ 非零，因为 $f(0)=\int u^2>0$。这违反[紧支撑谱包下界](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L2023-L2033)，故 $\kappa>0$。

现在统一取 $\Phi(A)=\kappa^{-1/3} S_A$。它的唯一可能非零的谱矩阵为 $\kappa^{-1/3}|\widehat u(\gamma)|^2 A$。由[主文 (2)](./README.md)可得

$$
 B\big(\Phi(A)*\Phi(B_0),\Phi(C_0)\big)
  =\operatorname{tr}(B_0 A C_0^{\mathsf T}).\tag{B}
$$

三个输入共用一个时间函数，一个固定归一化。实矩阵的转置来自第三条边的伴随。前两条边的互换来自群傅里叶变换采用 $\rho(g)^{-1}$。

## 3　恢复全部系数

以 $u_{ij}$ 表示 $i,j$ 的逐位相等次数。为避免混淆，此处的下标计数与上节时间函数无关。取

$$
X'_{ij}=r^{u_{ij}-n}X_{ij},\qquad
Y'_{jk}=r^{u_{jk}}Y_{jk},\qquad
Z'_{ki}=r^{u_{ki}}Z_{ki}.
$$

令 $p=\Phi(Y')$，$q=\Phi(X')$，$z=\Phi((Z')^{\mathsf T})$。逐位看，三位全同贡献三次相等，否则仅一次，因此

$$
u_{ij}+u_{jk}+u_{ki}-n=2h(i,j,k).
$$

由 (B)，$B(p*q,z)=\operatorname{tr}(X'Y'Z')=\mathcal T_r(X,Y,Z)$。三条边的六个端点质量全零，取零单轴极点时，匹配项消失。主文 (1) 即给 (A)。

例如 $n=1$ 时，取三个全一矩阵得 $-\chi=2r^2+6$。要检查一个权重，只取 $X=E_{ij},Y=E_{jk},Z=E_{ki}$，得到全相同时 $r^2$、其他六种情形 $1$。若矩阵单位的相接下标不符，迹为零。

这也划清了适用范围。由 (A) 得到的系数数组在指定基下恰好是整数张量。把它带回第 26 篇规定的整数网络，就有锁定两边时第三边的 $2^n$ 与 $4^n$ 之差。本节使用的归一化和边映射本身在实数域上，不能据此给合成上同调增添整数格或比特成本。

## 4　相同边能量、相同极点、紧支撑的三种答案

另取 $P=\Phi(E_{00})$，$Q=\Phi(E_{11})$。两者的能量同为

$$
E_*=\frac12\kappa^{-2/3}\sum_{\gamma\in\mathcal Z_\rho}|\widehat u(\gamma)|^4>0.
$$

三条边一律用零单轴极点，令 $p=q=P$，有

| $z$ | $P$ | $Q$ | $-P$ |
|---|---:|---:|---:|
| $\operatorname{tr}(E_{00}E_{00}C_0^{\mathsf T})$，其中 $z=\Phi(C_0)$ | $1$ | $0$ | $-1$ |
| $\chi$ | $-1$ | $0$ | $1$ |

三种情形在每条边的每一个谱位置上连奇异值都相同。区别在于矩阵相接时，中间指标能否对上，以及相接后的符号。这正是逐边压成能量后丢掉的信息。若指定任意 $E>0$，把每条边同乘 $\sqrt{E/E_*}$ 即可。

[复算程序](./check.py)对有限群、矩阵单位及张量系数作精确算术检验。它不计算无限零点和 $\kappa$。
