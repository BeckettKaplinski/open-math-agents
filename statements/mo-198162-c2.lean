-- corrects: mo-198162
import Mathlib

namespace OMA.S_mo_198162_c2

abbrev Word := List Bool
abbrev Pool := Finset Word

/-! 固定叶序后，满二叉树由其内部节点的地址集唯一确定。
空集表示单叶树。每个内部节点的左右孩子都存在，未继续分叉的孩子就是叶。
有 k 个内部节点的满二叉树有 k+1 片叶。 -/
def PrefixClosed (s : Pool) : Prop := ∀ u v : Word, u ++ v ∈ s → u ∈ s

def tailsAt (s : Pool) (u : Word) : Pool :=
  (s.filter fun w => u <+: w).image fun w => w.drop u.length

open Classical in
noncomputable def leavesAt (s : Pool) (u : Word) : ℕ :=
  if u = [] ∨ ∃ (p : Word) (b : Bool), p ∈ s ∧ u = p ++ [b]
  then (tailsAt s u).card + 1 else 0

/-- 对每个子树和每个相对地址，比较子树与父树的叶数。 -/
def MonotoneTree (s : Pool) : Prop :=
  PrefixClosed s ∧ ∀ (p : Word) (b : Bool) (w : Word),
    leavesAt s (p ++ b :: w) ≤ leavesAt s (p ++ w)

/-- 逐层去重，避免对重复字母枚举所有位置组合。 -/
def subs : Word → Pool
  | [] => {[]}
  | b :: w => subs w ∪ (subs w).image (List.cons b)

/-- 若一个地址强制选入的地址数超过预算，就不再扩展它。 -/
def candidates (budget : ℕ) : ℕ → Pool
  | 0 => ∅
  | k + 1 =>
    let W := candidates budget k
    (insert [] (W.image (List.cons false) ∪ W.image (List.cons true))).filter
      fun w => (subs w).card ≤ budget

def words (k : ℕ) := candidates k k

def lower (U : Pool) (x : Word) := U.filter fun y => y.Sublist x
def upper (U : Pool) (x : Word) := U.filter fun y => x.Sublist y

/-- 剩余地址中有严格前驱的地址。 -/
def pivots (U : Pool) := U.filter fun x => ∃ y ∈ U, y ≠ x ∧ y.Sublist x

/-- 按剩余地址数给定递归深度。无可比对时直接用二项式系数。
选择 x 强制选入所有子序列，舍弃 x 则排除所有含 x 的超序列。 -/
def count : ℕ → Pool → ℕ → ℕ
  | 0, U, k => U.card.choose k
  | fuel + 1, U, k =>
    if k = 0 then 1 else if U.card < k then 0 else
    if h : (pivots U).Nonempty then
      let x := (pivots U).min' h
      let D := lower U x
      (if D.card ≤ k then count fuel (U \ D) (k - D.card) else 0) +
        count fuel (U \ upper U x) k
    else U.card.choose k

theorem main : ∀ n : ℕ, 0 < n →
    Nat.card {s : Pool // s.card + 1 = n ∧ MonotoneTree s} =
      count (words (n - 1)).card (words (n - 1)) (n - 1) := by
  sorry

end OMA.S_mo_198162_c2
