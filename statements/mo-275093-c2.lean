-- corrects: mo-275093
import Mathlib

/-!
# Quantified imbalance in signed graphs

BharatRam 在 MathOverflow 275093 中提出的第 3、4 问。
https://mathoverflow.net/questions/275093

依照作者在回答下的澄清，闭游走带起点，允许重复经过顶点和边。精确平分和平均
符号的误差都只考察正长度，以免空游走本身造成障碍。正负计数之差记为 excess。
用计数之和乘去平均值的分母后，没有闭游走的长度不施加限制。

只要图中有边，所有正长度共用的最优平均符号绝对值上界就是 1。对 n 个顶点的
d 正则图，任何签名在长度 2k 的计数差都至少为 n d^k。每个 d 都有一个 2^d
个顶点的例子，所有偶数长度同时取等号，所有奇数长度计数差为零。

对任意给定的正则图，还存在同一个签名满足随长度变化的上界。令 K = n d (2d − 1)，
则长度 m ≥ 4 时计数差的绝对值同时不超过 K d^(m−4) 和 K^(m/4)。
后一项用四次幂表述以避免取整。
-/

namespace OMA.S_mo_275093_c2

open Matrix

variable {V : Type} {G : SimpleGraph V}

/-- 对称的带符号邻接矩阵为每条无向边指定一个符号。 -/
structure Signing (G : SimpleGraph V) where
  mat : Matrix V V ℤ
  symm : matᵀ = mat
  onEdge : ∀ u v, G.Adj u v → mat u v = 1 ∨ mat u v = -1
  offEdge : ∀ u v, ¬ G.Adj u v → mat u v = 0

/-- 每次经过一条边都乘上它的符号，重复经过也计入。 -/
def walkSign (s : Signing G) : {u v : V} → G.Walk u v → ℤ
  | _, _, .nil => 1
  | u, _, .cons (v := v) _ p => s.mat u v * walkSign s p

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- 对所有起点求和，统计长度为 k、符号为 a 的闭游走。 -/
def signCount (s : Signing G) (k : ℕ) (a : ℤ) : ℕ :=
  ∑ v : V, ((G.finsetWalkLength k v v).filter fun w => walkSign s w = a).card

def excess (s : Signing G) (k : ℕ) : ℤ :=
  (signCount s k 1 : ℤ) - signCount s k (-1)

def horriblyImbalanced (s : Signing G) : Prop :=
  ∀ k : ℕ, 0 < k → signCount s k 1 = signCount s k (-1)

/-- 同一个签名在每个正长度上都满足平均符号的误差界。 -/
def withinError (s : Signing G) (ε : ℝ) : Prop :=
  ∀ k : ℕ, 0 < k → |(excess s k : ℝ)| ≤
    ε * ((signCount s k 1 : ℝ) + signCount s k (-1))

/-- 刻画精确平分与最优统一误差，给出各长度的界及达到下界的构造。 -/
theorem main :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ s : Signing G, horriblyImbalanced s ↔ G = ⊥) ∧
      (∀ ε : ℝ, (∃ s : Signing G, withinError s ε) ↔ G = ⊥ ∨ 1 ≤ ε) ∧
      ∀ d : ℕ, G.IsRegularOfDegree d →
        (∀ s : Signing G, excess s 1 = 0 ∧ excess s 2 = Fintype.card V * (d : ℤ) ∧
          ∀ k : ℕ, Fintype.card V * (d : ℤ) ^ k ≤ excess s (2 * k)) ∧
        (∃ s : Signing G, excess s 3 ^ 2 ≤ (Fintype.card V * (d : ℤ)) ^ 2 * (d - 1 : ℤ) ∧
          ∀ k : ℕ,
            let K := Fintype.card V * (d : ℤ) * (2 * d - 1)
            |excess s (k + 4)| ≤ K * (d : ℤ) ^ k ∧ excess s (k + 4) ^ 4 ≤ K ^ (k + 4))) ∧
    (∀ d : ℕ, ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
        (G : SimpleGraph V) (_ : DecidableRel G.Adj) (s : Signing G),
      Fintype.card V = 2 ^ d ∧ G.IsRegularOfDegree d ∧
      ∀ k : ℕ, excess s (2 * k) = Fintype.card V * (d : ℤ) ^ k ∧
        excess s (2 * k + 1) = 0) := by
  sorry

end OMA.S_mo_275093_c2
