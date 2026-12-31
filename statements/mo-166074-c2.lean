-- corrects: mo-166074
import Mathlib

/-!
# A small unavoidable collection of subgraphs

Bill Martin, MathOverflow 166074
https://mathoverflow.net/questions/166074/a-small-unavoidable-collection-of-subgraphs

把每个 k 阶图的同构类看作一个点，每个 n 阶图所含的 k 阶诱导子图类型组成一条超边。
原题的 S(k,n) 就是这个超图的横截数（transversal number）。这里用两两不同构的代表
表述无标号图族，图嵌入同时保持和反映邻接关系。

下面的有限公式只枚举 k 阶图族和它们在 n 个顶点上的放置集合。对每组放置逐边计算
相容的布尔值个数，再用容斥计算避开整个图族的标号图数。由此求出 S(k,n)，无需逐个
生成 n 阶宿主图。公式没有效率保证。计数下界加强了原帖中 user36212 的随机图估计。

大 n 情形的背景见 F. P. Ramsey, On a Problem of Formal Logic (1930)。
Ding、Oporowski、Oxley 和 Vertigan 在 Unavoidable Minors of Large 3-Connected
Binary Matroids (1996) 定理 5.3 前已使用 “unavoidable induced subgraphs” 一词。
该定理讨论连通图，本文不主张它最早研究了 S(k,n)。
-/

namespace OMA.S_mo_166074_c2

open Finset

/-- 每个 n 阶简单图都包含族中某个图的诱导副本。 -/
def Unavoidable {k : ℕ} (n : ℕ) (F : Finset (SimpleGraph (Fin k))) : Prop :=
  ∀ G : SimpleGraph (Fin n), ∃ H ∈ F, Nonempty (H ↪g G)

/-- 无标号不可避免图族的所有可能大小。 -/
def sizes (k n : ℕ) : Set ℕ :=
  {t | ∃ F : Finset (SimpleGraph (Fin k)), F.card = t ∧
    (F : Set (SimpleGraph (Fin k))).Pairwise (fun G H => ¬ Nonempty (G ≃g H)) ∧
    Unavoidable n F}

/-- 对角 Ramsey 性质，即每个 n 阶图都有大小为 k 的独立集或团。 -/
def Ramsey (k n : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), Nonempty ((⊥ : SimpleGraph (Fin k)) ↪g G) ∨
    Nonempty ((⊤ : SimpleGraph (Fin k)) ↪g G)

/-- 不含自环的无序顶点对。 -/
abbrev Pair (k : ℕ) := {p : Sym2 (Fin k) // ¬ p.IsDiag}

/-- 用每个无序对上的一位记录一个标号图。 -/
abbrev Mask (k : ℕ) := Pair k → Bool

/-- 一次放置指定一个 k 阶图和一个顶点单射。 -/
abbrev Placement (k n : ℕ) := Mask k × (Fin k ↪ Fin n)

def place {k n : ℕ} (e : Fin k ↪ Fin n) (p : Pair k) : Pair n :=
  ⟨p.val.map e, fun h => p.property ((Sym2.isDiag_map e.injective).mp h)⟩

/-- 要使所有指定放置同时出现，宿主中 q 处允许的取值。矛盾时这个集合为空。 -/
def choices {k n : ℕ} (J : Finset (Placement k n)) (q : Pair n) : Finset Bool :=
  univ.filter fun b => ∀ u ∈ J, ∀ p : Pair k, place u.2 p = q → u.1 p = b

/-- 从所有顶点映射筛出单射，以便直接计算。 -/
def injections (k n : ℕ) : Finset (Fin k ↪ Fin n) :=
  univ.map (Equiv.subtypeInjectiveEquivEmbedding (Fin k) (Fin n)).toEmbedding

/-- 容斥和的每一项是带符号的逐边选择数之积。 -/
def avoidance {k : ℕ} (n : ℕ) (A : Finset (Mask k)) : ℤ :=
  ∑ J ∈ (A ×ˢ injections k n).powerset,
    (-1 : ℤ) ^ J.card * ↑(∏ q : Pair n, (choices J q).card)

/-- 取容斥和为零的候选族的最小大小。空集的最小值为 ⊤。 -/
def S (k n : ℕ) : WithTop ℕ :=
  ((univ.powerset.filter (fun A : Finset (Mask k) => avoidance n A = 0)).image
    Finset.card).min

/-- 任意参数的精确公式、Ramsey 分界、单射计数下界及小 n 范围内的增长估计。 -/
theorem main :
    ∀ k n : ℕ,
      (k ≤ n → ∃ t : ℕ, S k n = ↑t ∧ IsLeast (sizes k n) t ∧
        2 ^ k.choose 2 ≤ t * n.descFactorial k ∧
        (2 ≤ k → (Ramsey k n → t = 2) ∧ (¬ Ramsey k n → 3 ≤ t)) ∧
        (2 ≤ k → n ^ 4 ≤ 2 ^ k → 2 ^ (k * (k - 2)) ≤ t ^ 4)) ∧
      (n < k → S k n = ⊤ ∧ ∀ F : Finset (SimpleGraph (Fin k)), ¬ Unavoidable n F) := by
  sorry

end OMA.S_mo_166074_c2
