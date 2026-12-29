# ramakrishnan-degree-five-lean

**五度 Ramakrishnan（\(K_5\)）目标下三次对数张量层的 Lean 4 形式化**
*Lean 4 formalization of the unconditional tensor-algebra core of the trilogarithm (\(K_5\)-weight) layer*

这是 [ramakrishnan-degree-five](https://github.com/xingxue-ux) 目标的 Lean 工程：以五度 Ramakrishnan 猜想为长期方向，先在本机装好 Lean 4.34.1 + Mathlib v4.34.1，并把三次对数（\(\mathrm{Li}_3\)，\(K_5\) 权重）张量层的**无条件代数结果**形式化、通过 Lean 内核检验。

> **2026-12-29 更新：五度 Ramakrishnan 的论文级证明已另文发表：[degree-five-ramakrishnan-proof](https://github.com/xingxue-ux/degree-five-ramakrishnan-proof)。该证明以 Goel 的 2026-12-22 混合 Tate 周期猜想定理（`thm:main-gpc` / `cor:ext-indep`）为黑箱，是数学论文级归约，不是本 Lean 仓库的机器核验证明。**

> **明确的范围声明：本仓库没有证明五度 Ramakrishnan 猜想。** 没有定义 \(K_5\)、Beilinson 调节子、高次 Bloch 群，也没有形式化任何解析对数值或 (O)、(R) 假设。已形式化的是该问题最表层（张量代数层）的无条件命题，以及一个把 (O)、(R) 下秩定理作为假设的**条件性接口**。详见 [docs/STATUS.md](docs/STATUS.md)。

---

## 已由 Lean 内核核验的无条件结果

全部模块由 Lean 4.34.1 + Mathlib v4.34.1 编译通过；`Main.lean` 打印的公理依赖均只有 `[propext, Classical.choice, Quot.sound]`（见下）。

| Lean 名称 | 文件 | 内容 |
|---|---|---|
| `T_inv` | `BasicTheorems.lean` | 反演对称：对 \(q\ne0,1\)，\(T_3(q^{-1})=T_3(q)\) |
| `class_C3_rank_one` | `Classes.lean` | 六个恒等式：\(T(-1/3)=2T(1/3)\)，\(T(1/9)=12T(1/3)\)，\(T(3)=T(1/3)\)，\(T(9)=12T(1/3)\)，\(T(-3)=2T(1/3)\) |
| `class_C2_rank_one` | `Classes.lean` | 六个恒等式：\(T(1/4)=T(4)\)，\(T(-2)=\frac14T(4)\)，\(T(-1/2)=\frac14T(4)\)，\(T(-8)=\frac92T(4)\)，\(T(-1/8)=\frac92T(4)\) |
| `signed_odd_primes_linearIndependent` | `SignedPrimes.lean` | 任意有限奇素数集 \(S\)、任意符号 \(\varepsilon_p\in\{\pm1\}\)，张量族 \(\{T_3(\varepsilon_p p)\}_{p\in S}\) 在 \(\mathbb Q\) 上线性无关 |
| `commCoeff_inv`, `vp_one_sub_inv` | 辅助引理 | 反演公式所需的赋值恒等式 |

其中 `T q` 是 `RamakrishnanDegreeFive.Core` 中定义的有限支集 `Finsupp` 模型：
\[
T_3(q)(p,r,k)=\bigl(v_p(q)v_r(1-q)-v_r(q)v_p(1-q)\bigr)\,v_k(q)\in\mathbb Q ,
\]
即 \(s_q\otimes [q]\in\bigwedge^2 V\otimes V\) 在素数基下的坐标。

带符号奇素数族线性无关的证明使用测试坐标 \((p,2,p)\)：对奇素数 \(p\) 与 \(\varepsilon=\pm1\)，第 \(p\) 个张量在此坐标非零（`T_signed_prime_coord_self`），其余奇素数行在此坐标为零（`T_signed_prime_coord_other`）。

## 条件性接口（以 (O)、(R) 秩定理为假设）

`TargetStatement.lean` 定义

```lean
def TrilogRankLaw (B Ω : Type*) [Field B] [Field Ω] [Algebra B Ω] (z : ℚ → Ω) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (q : ι → ℚ),
    LinearIndependent ℚ (fun i => T (q i)) ↔ AlgebraicIndependent B (fun i => z (q i))
```

这是论文 [On the algebraic independence of polylogarithms at algebraic points](https://github.com/abderr03/polylogarithms-at-algebraic-points) 在假设 (O)、(R) 下三次对数张量秩公式的 Lean 转录（此处取 \(B=B_2\subset\mathbb C\)、\(\Omega=\mathbb C\)、\(z(q)=\mathrm{Li}_3(q)\)）。**该陈述在本仓库中是假设/接口，不是被证明的定理。**

由它形式化推出的条件性推论：

- `signed_odd_primes_algebraicIndependent_of_rankLaw`：在 `TrilogRankLaw` 下，带符号奇素数族的三次对数值在 \(B\) 上代数独立。
- `algebraicDependent_of_proportional_rankLaw`：在 `TrilogRankLaw` 下，若 \(T(q')=c\,T(q)\)，则对应的两个三次对数值代数相关。

`Main.lean` 的公理审计输出（完整重编译时产生）：

```text
'RamakrishnanDegreeFive.T_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
'RamakrishnanDegreeFive.class_C3_rank_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RamakrishnanDegreeFive.class_C2_rank_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RamakrishnanDegreeFive.signed_odd_primes_linearIndependent' depends on axioms: [propext, Classical.choice, Quot.sound]
'RamakrishnanDegreeFive.signed_odd_primes_algebraicIndependent_of_rankLaw' depends on axioms: [propext, Classical.choice, Quot.sound]
'RamakrishnanDegreeFive.algebraicDependent_of_proportional_rankLaw' depends on axioms: [propext, Classical.choice, Quot.sound]
'RamakrishnanDegreeFive.linearMap_injective_of_transcendental' depends on axioms: [propext, Classical.choice, Quot.sound]
'RamakrishnanDegreeFive.injective_of_submodule_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
```

无 `sorry`，无 `native_decide`，无额外公理。

## 目录

| 路径 | 内容 |
|---|---|
| `RamakrishnanDegreeFive/Core.lean` | `vp`、`commCoeff`、`liSymbol`、`T` 的定义与有限支撑/基本引理 |
| `RamakrishnanDegreeFive/BasicTheorems.lean` | `vp_one_sub_inv`、`commCoeff_inv`、`T_inv` |
| `RamakrishnanDegreeFive/SmallSupport.lean` | 2、3 以外素数赋值为 0 的判据 `Small`、`small_of_repr`、`vp_eq_zero_of_repr` |
| `RamakrishnanDegreeFive/VpEval.lean` | 2、3 处赋值的表示公式 `vp_p2_of_repr`、`vp_p3_of_repr` |
| `RamakrishnanDegreeFive/GeneratedEval.lean` | 论文中 20 个有理数的 `Small` 与具体 `vp` 引理 |
| `RamakrishnanDegreeFive/Classes.lean` | 两个例外秩 1 类 \(C_3\)、\(C_2\) 的全部比例恒等式 |
| `RamakrishnanDegreeFive/SignedPrimes.lean` | 带符号奇素数族的张量线性无关定理 |
| `RamakrishnanDegreeFive/TargetStatement.lean` | `TrilogRankLaw` 条件性接口及两条条件推论 |
| `RamakrishnanDegreeFive/ReductionLogic.lean` | 论文级证明抽象归约逻辑的两条无条件线性代数引理：`linearMap_injective_of_transcendental`、`injective_of_submodule_cover` |
| `RamakrishnanDegreeFive/Main.lean` | 导入全部模块并打印公理审计 |
| `scripts/verify_lean.ps1` | 本机（无 git 网络）下的完整重编译脚本 |
| `docs/STATUS.md` | 文献复核、五度 Ramakrishnan 所需内容、已做/未做与障碍 |
| `lakefile.toml`, `lean-toolchain`, `lake-manifest.json` | Lake / Lean 4.34.1 / Mathlib v4.34.1 工程配置 |

## 复现

### 在联网、可 git clone 的机器上

```sh
lake exe cache get
lake build
```

工具链：Lean `v4.34.1`（`lean-toolchain`），Mathlib `v4.34.1`（`lake-manifest.json`）。

### 在本机（本仓库的实际构建方式）

本机 `git` 直连 github.com 会被重置，因此 Mathlib v4.34.1 源码、8 个依赖与预编译缓存（从 `cache.mathlib.org` 取得的 8,908 个文件）放在同级目录 `../mathlib4`。从 Mathlib 根目录用 `lake env lean` 编译本项目模块并输出 olean 到 Mathlib 构建路径；`Main.lean` 最后运行并审计公理：

```powershell
powershell -ExecutionPolicy Bypass -File scripts/verify_lean.ps1
# 如 Mathlib 在别处：
# powershell -ExecutionPolicy Bypass -File scripts/verify_lean.ps1 -MathlibDir D:\path\to\mathlib4
```

本轮（2026-12-29）干净重编译 8 个模块 + `Main.lean` 成功。环境：elan 4.5.0、Lean 4.34.1、Lake 5.0.0、Python 3.13.7；Mathlib 工作区在 `C:\学习工作\Li2Transcendental-解读\mathlib4`。

## 相关来源

- [abderr03/polylogarithms-at-algebraic-points](https://github.com/abderr03/polylogarithms-at-algebraic-points)（commit `7542c3f`）：(O)、(R)、(M)、(Z) 假设与（条件性的）多对数秩定理。
- [maresb/degree-three-ramakrishnan](https://github.com/maresb/degree-three-ramakrishnan)（commit `d623bac8`；Palomar `PALOMAR-2026-12-19-000185`）：三度 Bloch 群 Ramakrishnan 的 Lean 证明；五度没有对应物。
- [siqiliu-tsinghua/Li2Transcendental](https://github.com/siqiliu-tsinghua/Li2Transcendental)（commit `9b1b8681`）：无条件的 \(n=2\) 符号秩判据（本仓库的 \(n=2\) 背景）。
- [xingxue-ux/dilog-independent-families](https://github.com/xingxue-ux/dilog-independent-families)：上一份研究笔记（\(n=2\) 的带符号素数族与例外类，含 Python 精确证书）。
- [xingxue-ux/trilog-rank-degree-five](https://github.com/xingxue-ux/trilog-rank-degree-five)：本工程对应的研究笔记与精确普查（\(n=3\) 全部结论的数学来源）。
- Zagier, *Polylogarithms, Dedekind zeta functions, and the algebraic K-theory of fields*；Goncharov, *The classical trilogarithm, algebraic K-theory of fields, and Dedekind zeta functions*（五度/三次对数层级的经典文献，见 [docs/STATUS.md](docs/STATUS.md)）。

## 许可证

MIT License，见 [LICENSE](LICENSE)。
