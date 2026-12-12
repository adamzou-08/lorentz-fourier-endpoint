# 傅里叶延拓的维数端点 · Lean 核验记录

2026 年 12 月 12 日

**结论**　主定理、两套权重的定量构造，以及辅助范数的必要覆盖成本均有 Lean 证明。数学论证、代码和本说明有大量 AI 参与。学术优先权、创新程度和外部同行评阅均待确认。

**与已有工作的关系**　[Zixuan He 的预印本](https://zenodo.org/records/25029447)于 2026 年 12 月 10 日公开。其定理 1 与普通 $L^p$ 端点对偶，构造用到 [Jinjun Li 的命题 2.2](https://arxiv.org/pdf/2610.11227v2#page=7)。本项目不主张普通端点的首创权。需要同行核实的是，是否已有结果能对每个指定维数构造出同一个测度，同时满足所有 Lorentz 次指标的端点估计、逐点 Fourier 衰减和精确的支撑维数控制。两份工作的构造差别可参见 [Fraser 推论 5.1](https://arxiv.org/pdf/2405.05878v2#page=11)。本次修订只涉及说明、稿件和引用，Lean 证明与核验日志保持原样。

## 先读哪部分

只读一份文件时，请读 `Lean/Statement.lean` 中的 `Lorentz.lorentz_extension`。该文件把需要人核对的命题写成 Mathlib 的对象，单独下载它可以阅读，编译需要完整压缩包。外部专家可以先检查以下三点。

1. **量词顺序**　给定自然数维数 $d$ 和实数 $0<α<d$，先选出一个概率测度 $μ$，再对每个 $s>0$ 选常数，最后量化所有 $L^2(μ)$ 输入。所有 $s$ 共用同一测度。$s=∞$ 另写为对所有 $t>0$ 的弱型不等式。
2. **指数和积分**　$p=2d/α$。相位为 $e^{2π i⟨x,ξ⟩}$，输出在整个欧氏空间上使用 Lebesgue 测度。有限 $s$ 估计写成准范数的 $s$ 次方，开 $s$ 次根后就是稿件的写法。$s=p$ 的结论还直接使用了 Mathlib 的 `MemLp` 与 `lpNorm`。
3. **支撑与维数**　$F$ 直接取测度的拓扑支撑。代码证明 $F$ 紧、$μ(F)=1$、Hausdorff 维数为 $α$，且最少闭球覆盖数的对数比在半径趋零时收敛到 $α$。因此上盒维和下盒维都为 $α$。代码也证明了临界维 Hausdorff 测度在 $F$ 上非 σ 有限。

## 结果与入口

| 稿件内容 | 经过核验的声明 |
| --- | --- |
| 式 (1) 和通常的强型 $L^p$ 界 | `Lorentz.lorentz_extension` |
| 式 (2) 的指数平方根权重版本 | `Lorentz.endpoint_geometry` |
| 式 (2) 的线性权重版本 | `Lorentz.polynomial_geometry` |
| 线性权重的 $s>2/3$、$s=1$、$s=p$ 和 $O(2^{αj}(1+j)^{10})$ 覆盖数 | `Lorentz.polynomial_cost` |
| $0<u<2d/α$ 的弱型与强型障碍 | `Lorentz.Geom.no_smaller_weak` 和 `no_smaller_strong` |
| 式 (20) 和多项式开销的必要条件 | `Lorentz.cover_cost`、`cover_costP`、`cover_cost_beta`、`cover_cost_betaP`、`cover_cost_powerP` |

两种权重可以选用不同的测度。每个版本内部，覆盖数、球质量、傅里叶衰减和延拓结论同时成立。式 (20) 的一般性推论使用更强的辅助范数假设。证明没有解决稿件中保留的最优覆盖开销问题。

## 证明与原稿的对应

主证明用有限支撑的经验概率测度做每一步平滑，对单点测度做第一次平滑。平滑核由归一化的 Schwartz 函数模平方给出。代码从单位环面的 Parseval 恒等式推出所需的展开，也证明了抽样估计相应的失败概率和联合选择。极限传递分别保留局部辅助范数和全空间重排界。原稿中按 $j=1$ 起算的第一个抽样阶段在代码中记为 $j=0$。详细证明位置见包内英文说明。

**附加核验**　另一个独立文件 `GeneralSmoothing.lean` 对本构造所用的归一化光滑核证明了一般输入概率测度的平滑估计。它允许输入测度有无限支撑，覆盖两种权重。附加文件另经两个内核复核，Nanoda 对其证明依赖的 52,492 项声明检查无误。该数字与主证明有重叠，不能相加。原始日志 `SMOOTHING.log` 记录了 37 个复用模块和 1 个新增模块。另一次从空目录重建全部 38 个模块及复核导出结果的日志见 `SMOOTHING-CLEAN.log`。

## 复核记录

| 项目 | 结果 |
| --- | --- |
| Lean | 4.36.0，提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| 干净构建 | 140 个 Lean 模块，12,284 行源码，警告视为错误 |
| 公理 | 17 项导出入口均只使用 `propext`、`Classical.choice`、`Quot.sound` |
| 导出复核 | `leanchecker` 接受，独立内核 Nanoda 检查 62,180 项声明，无错误 |

在已安装 elan、Lake 和 Python 的环境中，解压后进入项目目录，执行以下命令。首次下载 Mathlib 依赖需要网络或已有缓存。

```sh
lake exe cache get
python3 verify.py --jobs 2
```

额外的内核复核需要兼容的 `leanexport`、`leanchecker` 和 `nanoda_bin`，命令为 `python3 verify.py --jobs 2 --kernels`。本次实际运行使用已准备好的固定版本 Mathlib。包内附原始核验日志、源码校验和及运行工具的指纹。核验的对象是 Lean 所陈述的数学命题，学术上的新颖性需要另行查证。
