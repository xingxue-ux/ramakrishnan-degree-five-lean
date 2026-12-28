# 五度 Ramakrishnan：文献复核、已形式化内容与剩余障碍

日期：2026-12-29。本文件对应 goal `goal-443ec8a5-53ca-4948-a113-bd5300c63f0a` 的“复核文献与 Lean 资产、诚实记录剩余障碍”部分。

## 1. 问题是什么

Ramakrishnan 的猜想（其 1981 年 ICM 报告中的 Conjecture 7.1.2，亦见 Neumann–Yang 等文献的转述）预测：对每个奇数度 \(2n-1\)，Beilinson 调节子在 \(\overline{\mathbb Q}\) 的奇数 \(K\)-群（张量 \(\mathbb Q\)）上单射。等价地，对每个子域 \(F\subset\mathbb C\) 与相应商空间，调节子保持非零类。三度 \(K_3\) 对应二重对数/Bloch 群；五度 \(K_5\) 对应三次对数 \(\mathrm{Li}_3\) 以及 Goncharov 意义下的高次 Bloch 群 \(B_3(F)\)。

- 三度：`maresb/degree-three-ramakrishnan` 的 Lean 证明处理的是 **Bloch 群形式**：`regulator_injective_transcendental`（调节子单射；非零 Bloch 类的任意代表元超越）、`algebraic_combination_iff`（线性组合为代数 iff 对应 Bloch 组合为零）、`borel_volume_detection`、`volume_eq`。README 明确列出**未形式化**的内容：\(\mathcal B(K)_{\mathbb Q}\cong K_3(K)_{\mathbb Q}\) 的同构、调节子与 Chern 类的比较（DHZ 猜想）、超越扩张的单射性、Chern–Simons 不变量。
- 五度：没有已发表的完整证明，也没有 Lean 形式化。需要的额外层次：
  1. Goncharov 高次 Bloch 群 \(\mathcal B_3(F)\)（或相应的 4 次/3 次多重多对数复形）的严格定义与函子性；
  2. 三次对数调节子（实/复）以及其模去低权周期项的良定义性（Goncharov 1991；Zagier 的 trilogarithm 与 \(\zeta_F(3)\) 系列工作）；
  3. Beilinson 调节子与 Bloch 复形/调节子公式的比较（K-理论、上同调、比较定理）；
  4. 对 \(\overline{\mathbb Q}\) 上所有代数点的单射性，需超越性理论；目前只有 OpenAI 2026-12 的周期轨道/算术张量几何预印本作为**未验证假设**，且 [polylog paper] 的相应结论条件于 (O),(R),(M),(Z)；
  5. 与 \(\pi\)、\(\zeta\) 值、L-值的代数独立理论对接（[polylog paper] 的 Theorem A–C 给出条件性结论）。

## 2. 2026-12 的 Lean / 预印本资产复核

| 来源 | 已核验到何种程度 | 覆盖范围/限制 |
|---|---|---|
| `maresb/degree-three-ramakrishnan`（commit `d623bac8`，Palomar `PALOMAR-2026-12-19-000185`，Hexagon 2612.03158） | Lean 4.35.0-rc2 构建 + comparator + con-ron（README 自述） | 仅三度 Bloch 群；线性独立/超越性，不含多项式关系、\(K_3\) 同构、Chern 类比较；五度无对应物 |
| `abderr03/polylogarithms-at-algebraic-points`（commit `7542c3f`） | 论文只有 LaTeX/PDF；README 明言 **Lean 形式化 in progress，nothing published** | 全部数值结果**条件于 (O),(R),(M),(Z)**；含 Theorem `thm:symbol`（权重层符号秩）、`cor:classical-rank`（张量秩）、`cor:classical-tails`（所有高阶联合）、Theorem B（\(K_*\) 上的 \(J_n\) 递归） |
| `siqiliu-tsinghua/Li2Transcendental`（commit `9b1b8681`） | Lean 4.34.1，README 自述 206 模块/68 项检查/2,936 声明 | \(n=2\) 的无条件符号秩判据；\(n\ge3\) 只有 roots-of-unity 等附注，不含本工程的新恒等式 |
| `eidetic-arithmetic/periods-transcendence-and-semiabelian-orbits`（2026-12-23）；research drafts “rational wedge tests and ramification obstructions at arbitrary Lyndon depth” | README 自述 Lean 4.36.0 五定理成文（57 声明，公理审计三标准公理），但研究草稿无完整 Lean 证明/外审 | 指数周期/相对 Schanuel/Γ 次数/MZV 权重分次；其研究草稿处理 Dirichlet 值与多对数，但依赖 (O),(Z) 和经典 mixed Tate 输入 |
| `yutongzhang-scu/gamma-values-and-periods` | Lean 4 条件性翻译；README 自述 12 条陈述 | 条件于 (O) 与几何比较数据；不构造几何目录 |
| OpenAI 2026-12-11 预印本（Schanuel、奇 ζ 值、周期轨道/算术张量几何） | 预印本/Lean 库，**未经同行评审** | 是上述多条条件性结果的输入；本工程未独立验证 |

**结论：五度 Ramakrishnan 的完整证明目前不是已完成的 Lean 资产，也不在 [polylog paper] 的覆盖范围内。** [polylog paper] 提供的是条件性的代数独立秩理论；它比三度 Bloch 群的线性独立强（给出多项式关系与超越次数），但代价是更强的假设，且不涉及 \(K_5\) 或调节子单射的 K-理论表述。

## 3. 本仓库实际形式化了什么

### 3.1 无条件的张量代数核心（已编译、公理审计通过）

- `Core.lean`：显式 \(p\)-进赋值 `vp`、`commCoeff`、符号 `liSymbol q`、三次张量 `T q : (Nat.Primes × Nat.Primes × Nat.Primes) →₀ ℚ`；有限支集来自素因数分解。
- `BasicTheorems.lean`：`vp_one_sub_inv`、`commCoeff_inv`、`T_inv`（\(T(1/q)=T(q)\)）。
- `SmallSupport.lean`、`VpEval.lean`、`GeneratedEval.lean`：证明 2、3 以外素数赋值为零，并对 20 个有理数给出 `Small` 与 `vp p2`/`vp p3` 的精确引理。
- `Classes.lean`：\(C_3\) 与 \(C_2\) 两个六元类的全部成比例恒等式（`class_C3_rank_one`、`class_C2_rank_one`）。证明用 `T_eq_of_small` 归约到 8 个坐标。
- `SignedPrimes.lean`：`signed_odd_primes_linearIndependent`（任意有限奇素数集、任意符号选择）；测试坐标 \((p,2,p)\)。此证明比论文初稿中“最大素数坐标”论证更简洁：因 \(1\mp p\) 恒为偶数，坐标 \((p,2,p)\) 对所有奇素数同时可用。

这些是无条件真命题，关于有限维自由 \(\mathbb Q\)-模中的张量，对应上一份数学笔记 [trilog-rank-degree-five](https://github.com/xingxue-ux/trilog-rank-degree-five) 的 §4.3、§4.4 的代数核心（该笔记另有 Python 精确计算、高度 ≤60 的完全普查等）。

### 3.2 条件性接口（Lean，但假设未证）

- `TargetStatement.lean` 定义 `TrilogRankLaw B Ω z`：对所有有限有理数族，张量线性独立 iff 三次对数值在 \(B\) 上代数独立。
- 由 `TrilogRankLaw` 与 3.1 的无条件定理推出：
  - `signed_odd_primes_algebraicIndependent_of_rankLaw`；
  - `algebraicDependent_of_proportional_rankLaw`。
- **这不是证明 `TrilogRankLaw`。** 它的验证来自 [polylog paper, Theorem `thm:symbol` + `cor:classical-rank`] 在 (O),(R) 下的结论（该结论是该论文自己的证明事业，非本仓库可重复的形式化证明，因为其 (O),(R) 涉及完整的 motivic 几何/算术输入）。

## 4. 剩余障碍（诚实清单）

1. **(O)、(R) 未 Lean 化**：它们是 OpenAI 预印本中的声称（周期轨道、实现）。没有 Lean 陈述与证明，也没有第三方核验报告（不同于 maresb 的 Palomar 核验）。因此 `TrilogRankLaw` 目前只能作为假设。
2. **高次 Bloch 群与调节子未定义**：需要把 Goncharov 的三次(及高次) Bloch 群复形、五項/3-参数函数方程、以及调节子映射形式化；Mathlib 没有相应库。
3. **K-理论比较缺失**：即使定义了三次数值/Bloch 群，要声称“Ramakrishnan 五度”还需 \(K_5\) 的定义、Beilinson 调节子、Chern 类/比较定理的形式化；这远超单个仓库范围。
4. **解析部分缺失**：Lean 没有 \(\mathrm{Li}_3\) 的复解析定义与超越性理论；本仓库完全没有定义 \(\mathrm{Li}_3(q)\) 的数值，只用其张量符号模型。
5. **超越性工具的假设性质**：即使不能完整做 K-理论，[polylog paper] 的秩定理本身依赖 (O),(R)；OpenAI 的奇 ζ/周期轨道结果尚无同行评审。
6. **本机环境**：`git` 直连 github.com 被重置；Mathlib 缓存与依赖是经 codeload/curl 获取并在本地 `.lake` 中构造的（依赖目录用指向官方 rev 的 ref 兼容 Lake）。若迁移工作区，需要重新获取 Mathlib；联网机器上正常 `lake exe cache get && lake build` 即可。

## 5. 下一步优先级

1. 若坚持继续做“真证明五度”：先系统研读 Goncharov 1991 / Zagier 的 trilogarithm 与高次 Bloch 群文献，给出 \(B_3(F)\) 的 Lean 定义与基本函数方程；这是下一阶段的核心（本仓库尚未开始）。
2. 在 (O),(R) 条件世界内：把 `TrilogRankLaw` 的陈述与 [polylog paper] Theorem `thm:symbol` 的精确公式对齐（目前 `TrilogRankLaw` 取“张量线性独立 ↔ 代数独立”，是秩公式对有限族的等价形式；若需要带基数/超越次数的版本，可在 `TargetStatement` 扩展）。
3. 试验在 Lean 中形式化文章 [trilog-rank-degree-five](https://github.com/xingxue-ux/trilog-rank-degree-five) 的**高度 ≤60 完全普查**（纯有限计算），可作为独立的可复现机器核验证书。
4. 把本工程与上一份笔记仓库互相链接、在 README/issue 中说明进展；不要把它宣传为五度 Ramakrishnan 的证明。
