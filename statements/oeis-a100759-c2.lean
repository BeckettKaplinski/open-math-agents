-- corrects: oeis-a100759
import Mathlib

/-!
# OEIS A100759 中的素数覆盖猜想

原题 https://oeis.org/A100759 （原形式化 @max-otc，停机问题见 @para1lel 的评审 #223408）。
从空表开始时，目标是第一个素数 2，最小合格素数恰为 2。
每一步必须实际取得最小元。候选集为空时，前缀无法继续延长。
-/

namespace OMA.S_oeis_a100759_c2

/-- 按顺序拼接十进制表示。 -/
def cat (l : List ℕ) : ℕ :=
  l.foldl (fun acc p => acc * 10 ^ (Nat.digits 10 p).length + p) 0

/-- Nat.nth 从零计数，故长度为 k 的前缀下一步要求第 k+1 个素数。 -/
def Eligible (l : List ℕ) (p : ℕ) : Prop :=
  p.Prime ∧ p ∉ l ∧ Nat.minFac (cat (l ++ [p])) = Nat.nth Nat.Prime l.length

/-- 由原题贪心规则生成的所有有限前缀。 -/
inductive Faithful : List ℕ → Prop
  | validNil : Faithful []
  | validSnoc {l : List ℕ} {p : ℕ} : Faithful l →
      IsLeast {q | Eligible l q} p → Faithful (l ++ [p])

/-- 每个素数都出现在某个合法前缀中。 -/
theorem main : ∀ p : ℕ, p.Prime → ∃ l : List ℕ, Faithful l ∧ p ∈ l := by sorry

end OMA.S_oeis_a100759_c2
