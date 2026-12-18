# 第三部分交付说明：论证在更多模态系统中的有效性

## 0. 本轮结论

把 Plantinga 论证的命题核心

```text
P1: ◇G
P2: □(G → □G)
```

放到原有九个系统之外的十个正规模态系统中检验，结论是：

1. **`S4.2` 和 `S4.3` 都救不了论证。** 收敛性（有向性）和线性（弱连通性）都没有补上 S5 所需的那条“回边”；两个系统连 `◇□G → □G` 和 `◇□G → G` 都不验证，因此 `MOA` 与 `MOABox` 均失败。
2. **`K45` 和 `KD5` 只验证必然结论。** 它们有欧几里得性，能推出 `□G`（`MOABox`），但没有自反性，推不出实际存在 `G`（`MOA` 失败）。这再次显示“必然存在”与“实际存在”不是一回事。
3. **`K4`、`K4.2`、`K4.3`、`KD`、`KD4` 全部失败。** 传递性、有向性、弱连通性、序列性单独或两两组合，都不足以替代对称性/欧几里得性。
4. **`GL`（可证性逻辑）两个结论都失败。** 它的框架是传递、反自反、逆良基的；其招牌 Löb 公理的方向与论证所需的自反性相反。
5. **S5 的特殊性在于“对称/自反”这一层，而不是收敛或线性。** 机器检查了：`S4.2` 或 `S4.3` 加上对称性就得到 S5；`K45` 或 `KD5` 加上自反性就得到 S5（`s42_symmetric_is_s5`、`s43_symmetric_is_s5`、`k45_reflexive_is_s5`、`kd5_reflexive_is_s5`）。

最初这一部分是**语义有效性**的扩展：新增 10 个系统、对应的框架条件、有限反模型与若干一般性证明。随后在补完轮中加入了 Hilbert 证明系统、可靠性与九个 canonical 系统的完全性；GL 证了可靠性、Löb 在 `GLFrame` 上的有效性与反模型，但未证完全性（原因见 §9）。原有九系统的完全性结果保持不变（见 [PART1.md](PART1.md)）。

## 1. 新系统与框架条件

| 系统 | 框架条件 | 说明 |
|---|---|---|
| `S4.2` | 自反、传递、有向（收敛） | `◇□φ → □◇φ` 的框架对应；常用于讨论“模态收敛”的框架条件 |
| `S4.3` | 自反、传递、弱连通（线性） | `.3` 公理的框架对应；模态词可比较 |
| `K4` | 传递 | 只有 4，没有 T、5、B、D |
| `K4.2` | 传递、有向 | `S4.2` 去掉自反性 |
| `K4.3` | 传递、弱连通 | `S4.3` 去掉自反性 |
| `KD` | 序列 | 只有 D |
| `KD4` | 序列、传递 | D + 4 |
| `KD5` | 序列、欧几里得 | D + 5；没有传递性要求 |
| `K45` | 传递、欧几里得 | 4 + 5；没有自反性、序列性要求 |
| `GL` | 传递、反自反、有秩函数 | 可证性逻辑；有秩函数保证逆良基 |

新定义（`Plantinga/Modal/Extensions.lean`）：

```lean
def Directed (F : Frame) : Prop :=
  ∀ {w v u}, F.rel w v → F.rel w u → ∃ z, F.rel v z ∧ F.rel u z

def WeaklyConnected (F : Frame) : Prop :=
  ∀ {w v u}, F.rel w v → F.rel w u → v = u ∨ F.rel v u ∨ F.rel u v

def Irreflexive (F : Frame) : Prop := ∀ w, ¬ F.rel w w

def Ranked (F : Frame) : Prop :=
  ∃ rank : F.World → Nat, ∀ {w v}, F.rel w v → rank v < rank w

def GLFrame (F : Frame) : Prop := Transitive F ∧ Irreflexive F ∧ Ranked F
```

`Directed` 就是通常的“有向/收敛”条件：同一个世界的两个后继有共同后继。`WeaklyConnected` 就是 `.3` 的线性条件：同一个世界的两个后继可比较。`Ranked` 是一个方便且充分的逆良基条件；它比完整的 GL 框架类窄，但足以给出 GL 反模型，因此“在秩化子类上不有效”直接推出“在 GL 上不有效”。

## 2. 主结果表

记：

```text
MOA    = (◇G ∧ □(G → □G)) → G       -- 实际存在结论
MOABox = (◇G ∧ □(G → □G)) → □G      -- 必然存在结论
```

表中 `✗` 均由有限反模型证明，`✓` 都是对一般帧类的证明：

| 系统 | `◇□G → □G` | `◇□G → G` | `P1,P2 → □G` | `P1,P2 → G` |
|---|---|---|---|---|
| **S4.2** | ✗ | ✗ | ✗ | ✗ |
| **S4.3** | ✗ | ✗ | ✗ | ✗ |
| **K4** | ✗ | ✗ | ✗ | ✗ |
| **K4.2** | ✗ | ✗ | ✗ | ✗ |
| **K4.3** | ✗ | ✗ | ✗ | ✗ |
| **KD** | ✗ | ✗ | ✗ | ✗ |
| **KD4** | ✗ | ✗ | ✗ | ✗ |
| **KD5** | ✓ | ✗ | ✓ | ✗ |
| **K45** | ✓ | ✗ | ✓ | ✗ |
| **GL** | ✗ | ✗ | ✗ | ✗ |

对应的 Lean 定理：

```lean
-- 正结果
valid_K45_diaBoxImpBox      : ExtValid .K45 (◇□G → □G)
valid_KD5_diaBoxImpBox      : ExtValid .KD5 (◇□G → □G)
valid_K45_MOABox            : ExtValid .K45 (MOABox G)
valid_KD5_MOABox            : ExtValid .KD5 (MOABox G)

-- 反结果（代表性）
not_valid_S42_MOA           : ¬ ExtValid .S42 (MOA G0)
not_valid_S42_MOABox        : ¬ ExtValid .S42 (MOABox G0)
not_valid_S42_DiaBoxImpBox  : ¬ ExtValid .S42 (◇□G0 → □G0)
not_valid_S42_DiaBoxImpG    : ¬ ExtValid .S42 (◇□G0 → G0)
not_valid_S43_MOA           : ¬ ExtValid .S43 (MOA G0)
not_valid_S43_MOABox        : ¬ ExtValid .S43 (MOABox G0)
not_valid_K4_MOA            : ¬ ExtValid .K4 (MOA G0)
not_valid_K4_MOABox         : ¬ ExtValid .K4 (MOABox G0)
not_valid_K42_MOA           : ¬ ExtValid .K42 (MOA G0)
not_valid_K43_MOA           : ¬ ExtValid .K43 (MOA G0)
not_valid_KD_MOA            : ¬ ExtValid .KD (MOA G0)
not_valid_KD4_MOA           : ¬ ExtValid .KD4 (MOA G0)
not_valid_K45_MOA           : ¬ ExtValid .K45 (MOA G0)
not_valid_KD5_MOA           : ¬ ExtValid .KD5 (MOA G0)
not_valid_GL_MOA            : ¬ ExtValid .GL (MOA G0)
not_valid_GL_MOABox         : ¬ ExtValid .GL (MOABox G0)
```

## 3. 反模型长什么样

### 3.1 `S4.2` / `S4.3`：线性也救不了

沿用原工程的 `F_rt`：

```text
世界: 0, 1        R: 0→0, 0→1, 1→1        G: 只在 1 真
```

这个帧是自反、传递的；因为它是线性的，所以同时满足有向性和弱连通性，因此同时是 **S4.2** 和 **S4.3** 帧。在 0 处：

- `◇G` 真（经 1）；
- `□(G → □G)` 真：0 处 `G` 假；1 处 `G` 真且 `□G` 真（1 只看到自己）；
- `G` 假；`□G` 也假（0→0 且 `G(0)` 假）。

所以 `MOA` 与 `MOABox` 都失败。它同时还否定 `◇□G → □G`（0 看到 1 处的 `□G`，但 0 看到 0 处的 `¬G`）和 `◇□G → G`（同样由 0 处的 `G` 假）。

**结论**：S4.2 的“收敛”和 S4.3 的“线性”都没有提供 S5 所需的从可能世界回到现实世界的对称性；它们不是 S5 的替代品。

### 3.2 `K4`、`K4.2`、`K4.3`、`KD`、`KD4`：三世界反模型

`F_dir`：

```text
世界: 0, 1, 2        R: 0→1, 0→2, 1→1, 2→1        G: 只在 1 真
```

这个帧是传递、有向、弱连通、序列的，因此是 `K4`、`K4.2`、`K4.3`、`KD`、`KD4` 的帧。在 0 处：

- `◇G` 真（经 1）；
- `□(G → □G)` 真：1 处 `G` 真且 `□G` 真（1 只看到自己）；2 处 `G` 假；
- `G` 假；
- `□G` 假（0 看到 2，而 `G(2)` 假）。

因此 `MOA` 和 `MOABox` 都失败；它同时否定了 `◇□G → □G` 与 `◇□G → G`（0 看到 1 处的 `□G`，但 0 处的 `G` 假）。

### 3.3 `K45` / `KD5`：欧几里得性只够推出必然性

沿用 `F_k5`：

```text
世界: 0, 1        R: 0→1, 1→1        G: 只在 1 真
```

这个帧是传递、欧几里得、序列的，因此同时是 `K45` 和 `KD5` 的帧。它验证 `◇□G → □G`，从而验证 `MOABox`（这是对一般欧几里得帧的证明，不是模型检查）。但它否定 `MOA`：0 处 `G` 假，尽管 `◇G` 和 `□(G → □G)` 都真。它也否定 `◇□G → G`。

因此 `K45` 和 `KD5` 与原有的 `K5`、`KD45` 属于同一族：**必然存在可以推出，实际存在不行**。

### 3.4 `GL`：可证性逻辑的方向反了

`F_gl`：

```text
世界: 0, 1, 2        R: 0→1, 0→2        G: 只在 1 真
```

关系的秩为 `rank(0)=1`、`rank(1)=rank(2)=0`，所以它是传递、反自反、逆良基的 GL 帧。在 0 处：

- `◇G` 真（经 1）；
- `□(G → □G)` 真：1 处 `G` 真且 `□G` 真（1 没有后继）；2 处 `G` 假；
- `G` 假；`□G` 假（0 看到 2，`G(2)` 假）。

所以 `MOA`、`MOABox` 都失败。GL 的 Löb 公理

```text
□(□G → G) → □G
```

和论证的“必要性前提”方向相反：Löb 说的是“如果‘必然性蕴含现实性’本身是必然的，那么必然性成立”；论证需要的是 `□(G → □G)`。GL 的框架又都是反自反的，`□G → G` 不成立，所以即使有 Löb，也无法得到实际存在。本工程在 §9 中进一步给出了 GL 的 Hilbert 系统与可靠性，并证明了 Löb 在 `GLFrame` 上有效（`valid_lob`）；但 GL 的完全性仍未形式化。

## 4. 逆论证在扩展系统中的表现

原工程的“对称性问题”在两个新方向上继续成立：

- **`S4.2` / `S4.3` 与 `S4` 一样不对称**：
  - 逆论证到实际不存在 `RMOA` 有效（自反性）；
  - 逆论证到必然不存在 `RMOABox` 无效；
  - 正论证 `MOA` 无效。

  ```lean
  S42_asymmetry : ExtValid .S42 (RMOA G0) ∧ ¬ ExtValid .S42 (MOA G0)
  S43_asymmetry : ExtValid .S43 (RMOA G0) ∧ ¬ ExtValid .S43 (MOA G0)
  not_valid_S42_RMOABox
  not_valid_S43_RMOABox
  ```

- **`K45` / `KD5` 对必然结论正反都有效，但都推不出实际结论**：
  - 正论证 `MOABox` 有效；
  - 逆论证 `RMOABox` 有效；
  - 逆论证 `RMOA` 失败（因为无自反性）；
  - 正论证 `MOA` 失败。

  ```lean
  valid_K45_RMOABox
  valid_KD5_RMOABox
  not_valid_K45_RMOA
  not_valid_KD5_RMOA
  ```

这说明“正反都成立”的对称性至少需要欧几里得性；而“到实际存在的正反论证”还需要自反性。S5 同时满足两者，所以它同时验证正反两个**实际**结论，并因此把冲突集中到两个可能性前提 `◇G` 与 `◇¬G` 上。

## 5. 与 S5 的关系，以及为什么 S5 仍然特殊

四个机器检查的包含/归约结果：

```lean
s42_symmetric_is_s5 : ExtFrameClass .S42 F → Symmetric F → FrameClass .S5 F
s43_symmetric_is_s5 : ExtFrameClass .S43 F → Symmetric F → FrameClass .S5 F
k45_reflexive_is_s5 : ExtFrameClass .K45 F → Reflexive F → FrameClass .S5 F
kd5_reflexive_is_s5 : ExtFrameClass .KD5 F → Reflexive F → FrameClass .S5 F
```

换言之：

- `S4.2` / `S4.3` 加对称性 = S5；
- `K45` / `KD5` 加自反性 = S5。

所以 `.2`（收敛）和 `.3`（线性）不能替代对称性；`K45` / `KD5` 的欧几里得性只补上了“必然性”，没有补上“现实性”。在扩展的十个系统中，只有 `K45` 和 `KD5` 能验证 `MOABox`，但没有任何一个新系统能验证 `MOA`。

这与原工程的图景一致：S5 不是“唯一有效的系统”（`B`、`KB`、`KB4` 在相应结论上也有效），但它是**同时**给出正论证与逆论证、并把两者对称地推到实际存在/不存在的系统。

## 6. 形式化与审计

新增文件：[Plantinga/Modal/Extensions.lean](Plantinga/Modal/Extensions.lean)

- 扩展系统与框架条件：`ExtSystem`、`ExtFrameClass`、`ExtValid`；
- 反模型：`F_rt`、`F_dir`、`F_k5`、`F_gl` 及相应 `M_*`；
- 反有效性：`not_valid_*`；
- 正结果：`valid_K45_MOABox`、`valid_KD5_MOABox`；
- 正/逆论证：`S42_asymmetry`、`S43_asymmetry`、`valid_K45_RMOABox`、`valid_KD5_RMOABox`；
- 框架归约：`s42_symmetric_is_s5` 等。

验证命令与结果：

```powershell
cd plantinga-lean
lake build
.\verify.cmd
```

- `lake build`：**54 jobs（本部分初次交付时），成功**；
- `.\verify.cmd`：通过；无 `sorry`/`admit`；
- 新增定理的 `#print axioms` 只出现 `propext`、`Classical.choice`、`Quot.sound`；归约定理 `s42_symmetric_is_s5` 等不依赖公理。

## 7. 边界

1. **Hilbert 与完全性已补到九个系统；GL 除外。** 补完轮为十个系统建立了 Hilbert 系统与可靠性，并为 `S4.2`、`S4.3`、`K4`、`K4.2`、`K4.3`、`KD`、`KD4`、`KD5`、`K45` 证明了 canonical 完全性。`GL` 是非 canonical 逻辑，本轮的 canonical model 路线不适用；GL 只有可靠性、Löb 在秩化帧上的有效性、以及有限反模型，未在本工程内证明完全性（标准 GL 有有限模型性质/完全性，但本工程未展开该路线；这不是断言 GL 不完全）。详见 §9。
2. **没有把一阶层逐一重跑。** 本轮比较的是论证的命题核心 `MOA` / `MOABox`。一阶有效性另受量词域、actualism、Barcan 公式等影响；S5/S4 的一阶情况已在第一部分分析。不能把“命题层在 S4.2 失败”直接等同于“一阶版本一定失败”，但命题层的反模型至少说明论证的模态骨架不在 S4.2 中有效。
3. **`GL` 使用的是秩化子类。** `GLFrame = Transitive ∧ Irreflexive ∧ Ranked` 比标准 GL 框架类窄；反模型属于该子类，所以足以否定 GL 有效性。补完轮证明了 Löb 公理在 `GLFrame` 上可靠（`valid_lob`），但没有证明 GL 的完全性，也没有证明 GL 与标准逆良基帧类的等价。
4. **反模型是有限的具体模型**，不是所有框架类的分类定理。表中的 ✓ 有一般证明；✗ 有具体反模型；但没有给出“在哪些更弱的额外条件下 `MOA` 成立”的完整充要条件（例如对 S4.2 加什么条件可以恢复论证）。
5. **论证前提未证明**：`◇G`、`□(G → □G)` 是否为真，以及 S5 是否适合作为形而上学模态逻辑，不在 Lean 证明范围内。

## 8. 建议的下一步

如果继续玩：

1. 为 `GL` 做有限模型性质或标准模型（Boolos/standard model）路线，补上 GL 完全性的 Lean 形式化；标准 GL 本身已有有限模型/标准模型完全性，但本工程只做了 canonical 路线，直接复用 canonical model 不行。
2. 把“命题层在哪些系统有效”与“一阶实际主义版本在哪些系统有效”合并成一张完整地形图；一阶层面尚未在扩展系统中重跑。
3. 对更多系统（如 `T5`、`KTB` 等等价/冗余系统）做公理化归约。
4. 一阶完全性（已决定不在工程内形式化，按标准结果引用；见 [PART1.md](PART1.md) §7 与 [REPORT.md](REPORT.md) §9.7）。

## 9. 补完：Hilbert 系统与完全性

### 9.1 新增文件与公理

- `Plantinga/Modal/ExtHilbert.lean`：`ExtAxiom`、`ExtDerivable`、可靠性，以及结构性的证明论引理；
- `Plantinga/Modal/ExtCanonical.lean`：扩展系统的极大一致集、canonical model、真值引理与帧条件；
- `Plantinga/Modal/ExtCompleteness.lean`：九个 canonical 系统的完全性、逐系统推论、不可证性与 `MOABox` 可证性。

公理模式：

| 名称 | 公式 | 帧条件 |
|---|---|---|
| `T` | `□φ → φ` | 自反 |
| `4` | `□φ → □□φ` | 传递 |
| `5′` | `◇□φ → □φ` | 欧几里得 |
| `D` | `□φ → ◇φ` | 序列 |
| `.2` | `◇□φ → □◇φ` | 有向（收敛） |
| `.3w` | `◇φ ∧ ◇ψ → ◇(φ∧◇ψ) ∨ ◇(φ∧ψ) ∨ ◇(ψ∧◇φ)` | 弱连通（宽度 1） |
| `L` | `□(□φ→φ) → □φ` | 传递 + 反自反 + 有秩（GL） |

**关于 `.3` 的技术说明。** 对 K4.3（没有 `T`），工程使用不预设自反性的 `.3w` 析取形式（与 boxdot 形式 `□(φ∧□φ→ψ) ∨ □(ψ∧□ψ→φ)` 等价）；它对应 `Extensions.lean` 中的 `WeaklyConnected`（宽度 1）。熟悉的简单形式 `□(□φ→ψ) ∨ □(□ψ→φ)` 在非自反帧上会额外编码“每个后继自反”，因此不能直接作为 K4.3 的宽度 1 公理。对 S4.3，`T` 使 `.3w` 与通常的 `.3` 等价，帧类不变。这也是为什么 `K4.3` 的反模型 `F_dir` 仍然是 K4.3 帧，而 K4.3 的完全性证明使用 `WeaklyConnected` 的宽度 1 版本。

### 9.2 完全性定理

```lean
complete_ext_of_valid  : ExtValid S φ → ExtDerivable S [] φ    -- S ≠ GL，[Enumerable Atom]
extValid_iff_derivable : ExtValid S φ ↔ ExtDerivable S [] φ    -- 同上
```

覆盖 `S4.2`、`S4.3`、`K4`、`K4.2`、`K4.3`、`KD`、`KD4`、`KD5`、`K45`。逐系统推论：`complete_S42`、`complete_S43`、`complete_K4`、`complete_K42`、`complete_K43`、`complete_KD`、`complete_KD4`、`complete_KD5`、`complete_K45`；以及 `extValid_iff_derivable_*`。

canonical frame 的帧条件：

- 自反来自 `T`（`canonical_reflexive`）；
- 传递来自 `4`（`canonical_transitive`）；
- 欧几里得来自 `5`（`canonical_euclidean`）；
- 序列来自 `D`（`canonical_serial`）；
- 有向来自 `.2`（`canonical_directed`）；
- 弱连通来自 `.3w`（`canonical_weaklyConnected`）。

其中 `canonical_directed` 使用 `.2` 在 `w` 处把 `◇□β` 转成 `□◇β`，再用 `exists_rel_of_diamond_mem` 构造共同后继；`canonical_weaklyConnected` 用反证法：若 `wRv`、`wRu` 但 `v`、`u` 不可比，取见证 `φ`（`□φ∈v`、`φ∉u`）、`ψ`（`□ψ∈u`、`ψ∉v`）和区分公式 `χ`，令 `p=□φ∧¬ψ∧χ`、`q=□ψ∧¬φ∧¬χ`，则 `w` 满足 `.3w` 的前件却否定三个析取支，矛盾。

### 9.3 GL 的例外

`GL` 是标准的非 canonical 逻辑：文献中已知其 canonical frame 不属于逆良基帧类（这条元定理本工程没有形式化），因此不能通过“canonical frame 属于 `GLFrame`”得到完全性。标准 GL 本身有有限模型性质与完全性；本工程没有走有限模型/标准模型路线，所以这里只是未在 Lean 中形式化 GL 的完全性。本轮对 GL 做到了：

- 可靠性：`ExtDerivable.sound`；
- Löb 在 `GLFrame` 上有效：`valid_lob`；
- 有限反模型：`F_gl` 否定 `MOA`、`MOABox`；
- 不可证性：`GL_MOA_not_derivable`（由 `not_derivable_of_not_valid` + `not_valid_GL_MOA`）。

没有做到：`GL` 的完全性在 Lean 中的形式化、GL 与标准逆良基帧类的等价。这是本部分唯一没有闭合的证明论主项；若补，需要有限模型性质或标准模型路线。

### 9.4 句法侧的推论

- `K45_MOABox_derivable`、`KD5_MOABox_derivable`：正论证到必然存在在 K45/KD5 中可证；
- `not_derivable_of_not_valid`：任意不有效公式都不可证（也适用于 GL）；
- `S42_MOA_not_derivable`、`S43_MOA_not_derivable`、`K4_MOA_not_derivable`、`K42_MOA_not_derivable`、`K43_MOA_not_derivable`、`KD_MOA_not_derivable`、`KD4_MOA_not_derivable`、`K45_MOA_not_derivable`、`KD5_MOA_not_derivable`、`GL_MOA_not_derivable`：MOA 在十个系统中不可证。

### 9.5 验证

```powershell
cd plantinga-lean
lake build
.\verify.cmd
```

- `lake build`：**82 jobs**（当前完整构建；加入 `Nonvacuity.lean` 时为 66，随后加入 `ActualInclusive.lean`、`AttributeEntailment.lean`、`RichAttributes.lean`、`Omnipotence.lean` 以及联合模型、析取/合取道义反例和弱文本版本），成功；
- `.\verify.cmd`：通过；无 `sorry`/`admit`；
- 审计：新增定理只依赖 `propext`、`Classical.choice`、`Quot.sound`。
