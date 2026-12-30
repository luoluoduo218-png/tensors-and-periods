# 复验、反例与循环检查

[首页](README.md) · [数学推导](PROOF.md) · [外部输入](SOURCES.md)

## 复算命令

本轮使用 Python 3.10 以上版本的标准库、Git、Lean 4.19.0 和锁定的九个依赖。Mathlib 提交为 `c44e0c8ee63ca166450922a373c7409c5d26b00b`。以下命令从工作区根目录运行。

~~~sh
cd outputs/lean4-rings-reviewed
shasum -a 256 -c project.sha256
python3 verify.py --jobs 4 --mutations \
  --packages ../lean4-real/.lake/packages \
  --references "$HOME/.local/share/atg-lean/library-436/upstream" \
  --manuscript ../sac-cycles/README.md
~~~

独立解压后可用 `--packages` 指向已有的 `.lake/packages`，用 `--lean` 指向该版本编译器的实际 `bin/lean`。省略 `--references` 及 `--manuscript` 可以在没有外部资料归档的环境中运行 Lean 检查。前者额外要求本机有两份原始 TeX 和 Git 路径归档，后者额外要求环稿与同目录的 `check.py`。可用 `--reports 新目录` 保留复验结果。省略 `--mutations` 只跳过故意改错的测试。

[验证脚本](verify.py)先检查版本、清单和依赖提交。随后将项目源码复制到空临时目录。它不调用下载工具，不通过 elan 自动安装编译器。Mathlib 查本机缓存，仅在缺少编译产物时从本地对应版本源码补编。本轮缺失数为零。

## 额外的独立审查

[逐项报告](REVIEW.md) · [审查器](review/Inspect.lean) · [字段、入口、类型及公理](review/inspect.log) · [各入口的项目声明依赖](review/closures.log) · [新增故障对照](review/controls.log)

以下命令从本工程目录执行。脚本默认在临时目录编译项目，再在新进程中对入口的参数逐一展开。若已经保留此次修订版编译的全部 .olean，可追加 --objects 指向其根目录以免重编。本轮先用上面的完整命令重编，再从临时目录保存该次编译对象，额外审查复用的是同一次构建。使用的 Lean 内核与依赖相同。

~~~sh
python3 review/check.py --packages ../lean4-real/.lake/packages --reports ../ring-input-check
~~~

报告目录须不存在。独立程序核对 34 个入口、639 个参数位置和 13 个结构的 74 个字段。36 份公理检查还包括局部费用比较和两标签反例。另加 4 个故障对照。最初直接删去分歧项触发了未使用变量警告，换为零乘该项，要求实际不等式证明失败。宽松时间顺序的测试显式固定实数类型，排除类型推断失败。上述调试结果不计入通过数。

[前版源码摘要](baseline.sha256)对应 336 模块版。[新源码摘要](source.sha256)保留 330 个项目模块不变。修改 ATG/Level、ATG/Fields、Slots/Payments、Axis/Sample，新增 Ring/Collision、Ring/Review，另更新 Ring 与 Rings 两个导入入口。具体差异见[修订补丁](review/changes.diff)。修订版以独立目录交付，不覆盖旧项目。

## 检查结果

| 检查 | 数量和证据 |
|---|---|
| [项目编译](report/build.log) | 空目录重编 338 个模块，含 [266 个早期模块的修订基线](verify/upstream.sha256)。开启 `-t0`、`-DautoImplicit=false` 和 `-DwarningAsError=true`。 |
| [内核回放](report/replay.log) | 5,868 条内核声明在新环境中重放，点名核对 433 个目标。全部声明的公理闭包只含 `propext`、`Classical.choice`、`Quot.sound`。另有 1,735 个编译器非内核辅助项单列。 |
| [本轮审计](report/ring-audit.log) | 120 项，含 50 个完整参数序列、21 个前提检查、41 个证明依赖检查、3 个结构、4 个定义与 1 个直接输入检查。 |
| 既有审计 | [复形](report/cell-audit.log)与[全轴对](report/axis-audit.log)各 123 项，[插值](report/audit.log) 70 项，[切口](report/slots-audit.log) 29 项及[初始检查](report/prior.log) 3 项。连同本轮共 468 项。 |
| 故意改错 | [本轮 37 项](report/ring-mutations.log)、[复形与全轴对 70 项](report/axis-mutations.log)、[插值 39 项](report/mutations.log)、[切口 12 项](report/slots-mutations.log)，共 158 个错误版本被拒。 |
| 独立有限检验 | [环稿原程序输出](report/ring-cases.log)覆盖 3 至 12 边的 8,184 个角点组合与 80 个行列式。另有[匹配、删点和质量](report/cases.log)、[带符号时间区间](report/intervals.log)。没有数值求取 Artin 零点。 |
| 原文身份 | [提交和内容摘要](report/references.log)核对第一卷 87 处、Artin 14 处。[本地环稿与配套程序](report/manuscript.log)作全文版本核对。没有外部签名密钥认证。 |

[独立回放](verify/Replay.lean)在仅加载外部依赖的环境中排除预装的项目声明，拒绝项目公理，并调用 `Environment.replay`。回放后逐个检查存在性，再遍历证明使用的公理。此处独立指环境独立，内核仍为同一版本 Lean。非内核代码生成辅助项的命名模式单独核对。前版开发中第一次回放发现两条由自动化简生成的私有证明与旧模块重名，改为在[匹配分类](Ring/Matching.lean)和[奇偶计算](Ring/Parity.lean)里显式引用相应引理，再完整回放。检查覆盖修复后的全部项目声明。

## 怎样检查循环

[审计程序](verify/RingAudit.lean)同时核查声明依赖和参数。若不分开检查，目标中必然出现的迹或欧拉公式就会被误判为假设。

1. 对入口的每个参数独立展开，追踪其定义和结构字段。另按顺序核对所有参数类型的头部，防止加入未经列明的假设。
2. 检查证明确实调用了必要结果。式（2）必须经 `fromCuts`、切口比较、定量插值、复形差分、复迹可和及反序卷积。主定理的证明与前提均排除式（12）、（13）、相位行列式、算例和事后得到的 `all_boxes`。
3. 式（13）必须使用二次上同调长度非负和卷积次乘性，禁止从行列式的必要条件回推。实根入口实际用到了式（13）、厄米谱分解和固定剖面下的宽度变化。
4. 在旧型升层路线中只给解析函数芽和表示的相容数据，禁止将单缝能量不变或环公式作为谱比较的输入。算例中，直接检查输入类型没有余弦项，另检查不借用待证能量、位移或迹公式。复分析库本身会引用三角函数，故区分直接参数和底层库依赖。
5. [故障注入](verify/ring_mutations.py)对每个改错的定理先编译相同的干净代码，再要求错误出现在目标证明中。另造可正常编译的错误前提和定义，要求审计按指定理由拒绝。语法错误、模块缺失、超时或无关警告均不算通过。

依赖检查可以发现目标被显式或间接传入等问题。它不能代替对上游原文是否真正支持每一个条件的数学审阅。输入中仍需实际图、表示与完备函数、计数、森林和守卫等条件，详见[原文对照](SOURCES.md)。

## 最小调用示例

以下片段在已编译本工程模块的环境中通过。参数使用 Artin 插值与活动森林单槽路线。

~~~lean
import Ring
open NumberField SlotBridge Quantitative RingPaper
open RimEuler RimEuler.Cells RimEuler.AllPairs
open ATG.Cycle.Fine ATG.Cycle.Fine.Analytic ATG.Cycle.Fine.Fields
attribute [local instance] discrete atoms

variable {n : ℕ} {K J : Type} [Field K] [NumberField K]
  [IsGalois ℚ K] [IsTotallyComplex K] [Fintype J]
  {U : Models K J} {F : U.Continuation} {W : Diagram n (level K)}

example (Z : ZeroCount F) (e : separatedFormula F)
    (w : WideLaw W F.spectrum) (f : ForestLaw W F.spectrum)
    (X : Divisor n (level K)) (u : circle X F.spectrum)
    (o : Original (restrict (base W) (other X)).diagram (functions_spec (Gal K)))
    (A : Corollary65 F) (s : SlotLaw W F.spectrum) (m : UnitObject W) :
    chi W X = poly X F.spectrum Finset.univ -
      polar F.spectrum (RingPaper.path (rim X)) (rim X (close n)) ∧
    T X F = (∑' z, onZeros X F z).re ∧
    Summable (fun z => ‖onZeros X F z‖) := by
  have r := arithmetic_two Z e w f X u o A s m
  have q := (sums W X).unique r.1
  rw [one_mul] at q
  exact ⟨q,r.2.1,r.2.2.1⟩
~~~

若只用给定的一次有效删点公式，使用 [`equation_two`](Ring/Main.lean#L70)。若图上顶点顺序并非环序，可选用 [`cycle_in_order_by_cone`](Trace/Manuscript.lean#L109)。
