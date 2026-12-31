-- corrects: mo-78906
import Mathlib

/-!
# 等大小等和的无序划分
https://mathoverflow.net/questions/78906

用 Fin n 的元素 i 表示整数 i.val + 1。每组的和必须是 b(n+1)/2，
用两倍和避免奇数时的截断。划分是组的集合，每个数恰好出现一次。

递推状态只记录余集 S 和还需取出的组数 k。固定 S 的最小元后，
只枚举含它的大小为 b 的子集，取走该组即可查余集的计数。
同一余集可共享计算结果，无需枚举所有候选组族。
-/

namespace OMA.S_mo_78906_c2

open Finset

def partitions {n : ℕ} (b k : ℕ) (S : Finset (Fin n)) :=
  (univ : Finset (Finset (Finset (Fin n)))).filter fun P =>
    P.card = k ∧
    (∀ B ∈ P, B.card = b ∧ 2 * (∑ i ∈ B, (i.val + 1)) = b * (n + 1)) ∧
    ∀ x : Fin n, (P.filter (fun B => x ∈ B)).card = if x ∈ S then 1 else 0

def choices {n : ℕ} (b : ℕ) (S : Finset (Fin n)) (x : Fin n) :=
  (S.powersetCard b).filter fun B =>
    x ∈ B ∧ 2 * (∑ i ∈ B, (i.val + 1)) = b * (n + 1)

def count {n : ℕ} (b : ℕ) : ℕ → Finset (Fin n) → ℕ
  | 0, S => if S = ∅ then 1 else 0
  | k + 1, S => if h : S.Nonempty then
      ∑ B ∈ choices b S (S.min' h), count b k (S \ B)
    else 0

theorem main : ∀ a b : ℕ, 0 < a → 0 < b →
    (partitions b a (univ : Finset (Fin (a * b)))).card =
      count b a (univ : Finset (Fin (a * b))) := by sorry

end OMA.S_mo_78906_c2
