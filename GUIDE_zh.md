# 从论文到 Lean 的阅读指南

对应 Hristo Sendov 和 Mengxu Yuan 的 *Majorization and Gyires' conjectures on permanents*。第 0.2.0 版覆盖四个猜想在论文中的结论。下表和末尾的范围说明区分了原稿证明、替代证明以及带前提的中间结果。

## 先核对四个猜想

最短的阅读路径从 [AuditStatements.lean](AuditStatements.lean) 开始。它直接写出二维子式条件、主子矩阵的 `Matrix.permanent`、二项式指数和反例的两条严格反向不等式。四个 `example` 只负责核对定理的类型，由项目里已经证明的定理给出证明项。

| 猜想 | 结果 | 主要声明 |
| --- | --- | --- |
| 2.2 | 成立，局部乘积不等式严格成立 | `Gyires.tp2_strict` 第一部分 |
| 3.2 | 成立，相邻两层严格递增 | `Gyires.tp2_strict` 第二部分 |
| 2.1 | 350 阶复 Hermitian 正定矩阵违反凸性 | `Gyires.Cert.counterexample350` |
| 3.1 | 同一个矩阵在第 349 到 350 层严格反向 | `Gyires.Cert.fails_21_31` |

`Gyires.conjectures_22_32` 从任意阶按递增指标选取的子式严格为正推出前两项结果。第 5 节的主定理 `tp2_strict` 仅要求所有元素严格为正、所有按序二阶子式非负。可直接核对 [第 5 节的类型和公理](verification/five.txt) 以及 [反例及扩阶定理](verification/explicit.txt)。

## 论文和代码的对应关系

| 论文位置 | Lean 声明或文件 | 已经检查的内容 |
| --- | --- | --- |
| 引言的谱比较与 Szász 不等式 | [Compression](Gyires/Compression.lean)、[Szasz](Gyires/Szasz.lean) | 对所有凸函数的谱比较、局部行列式不等式、归一化行列式链及相邻等号当且仅当相应矩阵为对角矩阵 |
| 定义 1.1 与命题 1.2 | [Systems](Gyires/Systems.lean)、[Levels](Gyires/Levels.lean) | 四种系统，局部不等式向相邻两级归一化乘积不等式的传递 |
| 定义 2.1 | [Weak](Gyires/Weak.lean)、[PartialSums](Gyires/PartialSums.lean) | 用所有等大小子集上求和的最大值或最小值表达部分和，证明它们与代码中的两种弱序等价 |
| 定理 2.2、推论 2.3 | `upper_iff_super`、`lower_iff_weak`、`Upper.level`、`Lower.level`、`Upper.propagate`、`Lower.propagate` | 四个局部等价命题、对应的层间弱序和最终乘积链 |
| 定理 3.1、推论 3.2 | [Monotone](Gyires/Monotone.lean) | 单调性、弱序、交事件概率的乘积链及全链等号条件，即 Gyires 定理 3.9 的内容 |
| 推论 3.3、命题 3.4 | [Means](Gyires/Means.lean)、[Applications](Gyires/Applications.lean)、[Permanent](Gyires/Permanent.lean) | 元素和、迹、两个调和型函数、矩阵与逐项倒数矩阵的主 permanent 之积 |
| 定理 4.1 | [Entries](Gyires/Entries.lean)、`entries_majorization` | 删除乘积恒等式、成对乘积的充要条件、等号条件和两种弱序 |
| 第 5 节，引理 5.1–5.3 | [Cofactors](Gyires/Cofactors.lean)、[Interlace](Gyires/Interlace.lean)、[Cost](Gyires/Cost.lean) | 余子式恒等式、交错性和对数导数界、删除代价 |
| 第 5 节，命题 5.4、5.5 和定理 5.6 | [Cross](Gyires/Cross.lean)、[Conjectures](Gyires/Conjectures.lean)、[Strict](Gyires/Strict.lean) | 跨块估计、有序插入、严格凸性和相邻层严格不等式 |
| 定理 6.1 | [Expansion](Gyires/Expansion.lean)、[RankOne](Gyires/RankOne.lean) | 复数秩一扰动的主 permanent 公式，允许对角元为零的局部不等式，正值条件下的乘积链 |
| 第 7 节，引理 7.1 | [Fock](Gyires/Fock.lean) | 任意多元复多项式的能量下界、齐次多项式的上界、Gram permanent 和系数范数的等式 |
| 第 7 节、命题 7.2 | [Words](Gyires/Words.lean)、[Border](Gyires/Border.lean)、[Deletion](Gyires/Deletion.lean) | 任意有限维的 Gram 矩阵的对称化平方和公式、单位向量情形的正性和删除比上下界 |
| 引理 8.1 | [Correlation](Gyires/Correlation.lean)、[Perturbation](Gyires/Perturbation.lean) | 复数对角缩放不变性、半正定相关矩阵的扰动下界 |
| 定理 8.2、附录 A | [Binary](Gyires/Binary.lean)、[GramBound](Gyires/GramBound.lean)、[Reality](Gyires/Reality.lean)、[Bridge](Gyires/Bridge.lean)、[Native](Gyires/Native.lean)、[Statement](Gyires/Statement.lean) | 二元齐次多项式公式、数值证书的正确性、具体矩阵正定且违反两项猜想 |
| 附录 B，定理 B.1 | [Padding](Gyires/Padding.lean)、[Larger](Gyires/Larger.lean) | 16384 阶正定相关矩阵存在，采用确定性扩阶证明 |
| 附录 B 的概率推导 | [Spacings](Gyires/Spacings.lean)、[Analytic](Gyires/Analytic.lean)、[Marked](Gyires/Marked.lean) | 指数变量加权和分布、尾积分、期望合并、数值界和正定化。原稿中的高斯模型及标记根公式仍需前提 |

## 如何读懂第 2 节

用有限集 `U` 代表全集。代码的 `(T,i)` 代表论文里的 `(T∖{i},T)`，这样删除的下标本身就记录在坐标里。两个不同下标即使得到相同数值，也保留两个坐标。

| 代码 | 论文 |
| --- | --- |
| `Weak I x y` | 对每个 r，x 的 r 个最大分量之和不超过 y 的对应和 |
| `Super I x y` | 对每个 r，x 的 r 个最小分量之和不小于 y 的对应和 |
| `Upper true`、`Lower true` | convex、concave。使用 log a(S) 除以集合大小 |
| `Upper false`、`Lower false` | quasi-convex、quasi-concave。直接使用 log a(S) |
| `normalized true U a k` | 第 k 层乘积取二项式系数 C(n−1,k−1) 的倒数次幂 |
| `normalized false U a k` | 第 k 层乘积取 C(n,k) 的倒数次幂 |

常向量与一般向量的局部比较用平均值判断。拼接时，把任意一组被选中的坐标按 T 分组，在每组中选出同样多的坐标并合并。这样直接得到层间部分和不等式。代码不需要引入双随机矩阵。最后对所有坐标求和时，每个 k 元集出现 n−k 次，每个 k+1 元集出现 k+1 次。

第 3 节的概率函数随集合增大而不增。等号条件在代码中明确要求各事件可测。两个调和型函数使用删除计数和对数形式的算术几何平均不等式，无须假定它们本身单调。

## 第 5 节如何补上原有前提

在 [TP2.lean](Gyires/TP2.lean) 中，`tp2_reduction` 保留了原有的一般归约。现在 [Conjectures.lean](Gyires/Conjectures.lean) 先证明 `border_estimate : BorderEstimate α`，然后用 `tp2_reduction border_estimate ha ht` 得到 `tp2_strict`。调用主定理时无需提供边界估计、稳定性或交错性。

1. [Minors](Gyires/Minors.lean) 允许行列集合分别选择。它用两个子类型之间的双射定义 permanent，证明主子矩阵情形与原有定义一致，并证明按行、列展开。
2. [Ferrers](Gyires/Ferrers.lean) 和 [Stability](Gyires/Stability.lean) 证明列单调矩阵的稳定性。对任意上半平面中的列变量，平移后的 permanent 不为零。这里使用 Ferrers 矩阵归纳和逐列仿射性质。
3. [Cofactors](Gyires/Cofactors.lean) 中的 `mass` 是所有一次删除余子式的 permanent 之和，`score` 是它除以原 permanent，也就是文中的 $s(B)$。[Pick](Gyires/Pick.lean) 通过上半平面商函数的边界导数证明一侧比较。
4. [Cost](Gyires/Cost.lean) 中的 `column_bounds` 把 $s(B)$ 限制在相应加权平均值与该平均值加一之间。对转置使用同样的比较，得到一次删行删列至多损失 2。归纳给出 $s(B)\le s(B(I\mid K))+2k$，允许删去的行与列使用不同指标。
5. [Cross](Gyires/Cross.lean) 按排列跨块的部分展开。若一侧原分值为 $s$，跨块数为 $k$，则 $k+\max(0,s-2k)\ge s/2$。合并两侧即得跨块估计。这里的 `pays` 由 `deletion_cost` 保证，右块用反序处理。
6. 全 1 边界公式、正对角缩放、有序插入及严格传播给出定理 5.6。只有一般归约和中间引理显式接收局部估计，两个最终声明只保留论文的矩阵条件。

**引理 5.2 另有独立证明。** [Hermite](Gyires/Hermite.lean) 和 [Interlace](Gyires/Interlace.lean) 对稳定的 $f(x)+yg(x)$ 处理公共因子与重根。`HB.Pair.counts` 证明对每个实阈值，两组大于阈值的根数之差在 0 与 1 之间，根按重数计算。这给出弱交错的计数形式。`HB.Pair.derivative_bound` 和 `HB.common_interlacer` 分别给出原文的两条对数导数界。矩阵证明直接使用边界导数，因而不依赖这组多项式引理。

## 第 6、7 节采用的证明

第 6 节使用有限展开和阶乘递推。第 7 节用系数定义 Fischer–Fock 内积。`Fock.adjoint` 证明乘一个变量与偏导互为伴随，`Fock.creation_identity` 给出范数平方差。结合齐次多项式的 Euler 恒等式和投影估计，`Fock.fock_energy` 给出引理 7.1。`Fock.gram_fock` 把线性型乘积的能量写成 Gram permanent。命题 7.2 还保留了第一版的有限对称求和证明。这里没有逐项重建原稿的高斯积分证明。

## 为什么一个矩阵足以否定两项猜想

设 U 有 n 个元素，a(S) 为相应主子矩阵的 permanent。对全集，凸性要求

$$
\prod_{i\in U}a(U\setminus\{i\})\le a(U)^{n-1}.
$$

左边正好是第 n−1 层的全部乘积，右边是最后一层乘积的 n−1 次方。因此它也等价于猜想 3.1 的最后一级不等式。这是 [Strict.lean](Gyires/Strict.lean) 中 `last_step_iff` 的凸性情形。反例证明了严格的反向不等式。

在 [Statement.lean](Gyires/Statement.lean) 中，`H_entry` 展开了矩阵的每个元素。`H_principals` 说明所有主 permanent 都等于某个严格正实数的复数嵌入，所以使用实部做大小比较没有丢失信息。该反例是复 Hermitian 正定矩阵，没有给出实对称正定情形的反例。

## 如何复核附录 A

1. [Data.lean](Gyires/Data.lean) 的 `point` 把论文第 1 至 350 行依次放在下标 0 至 349。程序还证明了数组的长度为 350。
2. [Binary.lean](Gyires/Binary.lean) 按子集大小汇总排列。固定 k 时，每个像集出现 k!(n−k)! 次，因此得到系数模平方的加权和。
3. [Integers.lean](Gyires/Integers.lean) 把高斯整数表示为两个整数。每乘入一个一次因子，第 k 个新系数是原第 k 个系数乘以该复数，再加上原第 k−1 个系数乘以 D。每次删除都重新从其余因子相乘。
4. [Bridge.lean](Gyires/Bridge.lean) 证明上述递推与矩阵公式一致。`Cert.conclusion` 对所有输入成立，前提是对应的 Boolean 检查为真。
5. [Native.lean](Gyires/Native.lean) 用一次 `native_decide` 检查完整的 350 行，得到 $106P^{349}<\prod_i q_i<107P^{349}$。这一步会信任 Lean 编译器和运行时。它的额外依赖是 `Lean.ofReduceBool` 和 `Lean.trustCompiler`。
6. 另一路 [Python 复算](certificate/verify.py) 先乘出完整多项式，再逐项整除一次因子，检查每个余数与常数项。它还比较了 Lean 数组和 TSV 表。附带的 [复算记录](certificate/result.txt) 也核对了本次上传的原始 LaTeX 表。

## 附录 B 的两条路线

**存在性结论已完成。** 设 $B=A\oplus I_m$。删去旧坐标得到相应旧余子式的 permanent，删去新坐标得到 $\operatorname{per}A$。分子多出的 $m$ 个因子正好抵消分母多出的幂，故 $R(B)=R(A)$。再由正对角合同缩放把对角元归一为 1。Lean 中的 `Cert.all_orders` 对每个 $n\ge350$ 都给出正定 Hermitian 相关矩阵，满足 $R>106/3$ 且违反两个猜想。`Cert.appendix_B` 取 $n=16384$。这条证明沿用第 8 节的证书，未提供独立于证书的第二个反例来源。

**原稿的随机证明只完成了部分推导。** 下面这些引理只使用常规基础公理，具体概率前提保留在声明中。

- `spacing_cdf` 对独立的标准指数变量 $E_i$，由卷积和微积分基本定理证明 $\Pr(\sum_{i=1}^n E_i/i\le t)=(1-e^{-t})^n$，其中 $t\ge0$。`law_of_spacings` 证明只要 $S$ 几乎处处不小于这个加权和，就有需要的分布上界。
- `negative_part` 和 `expected_log_S` 由尾积分证明负部期望至多为 $1/n$，并在 $n=16384$ 时证明 $\mathbb E\log S>8159/4000-1/16384$。
- `log_decompose` 展开矩阵实际的删除比。`expected_scale` 用 Fubini 定理交换两个积分，`expected_P` 从因子分解的范数公式求出期望。`of_marked_model` 合并标记根的期望、指数变量表示和数值估计，推出存在性。所用的 $\mathbb E\log R>650$ 估计与正定化见 `expected_log_R` 和 `regularize`。
- **尚缺的推导**包括从 $SU(2)$ 高斯二元型建立可测分解与各向同性平均值、证明所需的可积性及矩条件、推导带标记的 Kac–Rice 公式及条件加权后指数变量的表示。可在 [核心声明记录](verification/core.txt) 查阅 `of_marked_model` 的全部参数，特别是 `hKR`、`hL`、`hS`。这些前提没有被加入任何项目公理，也没有进入 `Cert.appendix_B`。

## 公理审计与复现

[汇总](verification/summary.txt) 与 [逐条输出](verification/all.txt) 覆盖 362 条具名定理和引理，其中 356 条至多依赖 `propext`、`Classical.choice`、`Quot.sound`。其余 6 条为 `Gyires.Cert` 下的 `arithmetic350`、`C_bounds`、`counterexample350`、`fails_21_31`、`all_orders`、`appendix_B`。它们共享一次 `native_decide`，需额外信任 Lean 编译器和运行时。Python 复算提供独立数值核对，不改变 Lean 的公理依赖。定理数包括辅助引理，不能视为论文完成比例。

首次使用需要 elan、Git、Python 3 和联网下载依赖的环境。解压后进入含有 `lakefile.toml` 的目录，执行

```sh
lake exe cache get
sh verify.sh
```

只复查第 5 节时，可以单独执行

```sh
lake build Gyires.Core
lake env lean AuditFive.lean
```

完整命令会检查 [4 个目标声明](AuditStatements.lean)，再由 [check_audit.py](check_audit.py) 比较源码、审计列表和 Lean 打印的公理。只核对已保存的审计记录时运行 `python3 check_audit.py`。在本地提供原始论文路径可进一步运行 `python3 certificate/verify.py /path/to/paper.tex`。首次完整构建中的大整数检查通常需要几分钟。
