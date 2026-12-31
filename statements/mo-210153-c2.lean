-- corrects: mo-210153
import Mathlib

namespace OMA.S_mo_210153_c2

/-!
MathOverflow 210153 的精确分支定界算法。点以索引区分，允许坐标重合。
任意实数的算术和比较按精确运算理解。最坏情形仍可能需要指数时间。

对当前可行解 B，给每一点的权重是它到 B 中各点的平方距离之和。
等势集 T 的权重和乘二，减去 B 的目标值后，是 T 的目标值的上界。
两者之差恰为两组向量和之差的范数平方的两倍。
因此可以用线性权重排除整个分支。若 B 中各点的权重均不小于
外部各点的权重，则根节点即可认证 B 最优，并得到定量的最优性界。
-/

variable {N d : ℕ}

noncomputable def weight (X : Fin N → EuclideanSpace ℝ (Fin d))
    (B : Finset (Fin N)) (i : Fin N) : ℝ :=
  ∑ j ∈ B, ‖X i - X j‖ ^ 2

noncomputable def score (X : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin N)) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S, ‖X i - X j‖ ^ 2

/-- 已选 A，尚可选 U。为每个名额先计入 t，再计入必选点的差额及可选点的正差额。 -/
noncomputable def upper (n : ℕ) (w : Fin N → ℝ) (A U : Finset (Fin N)) (t : ℝ) : ℝ :=
  (n : ℝ) * t + (∑ i ∈ A, (w i - t)) + ∑ i ∈ U, max (w i - t) 0

/-- 只需在各可选点的权重处检查分段线性的界。任一阈值给出证书即可剪枝。 -/
noncomputable def prune (X : Fin N → EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (A U B : Finset (Fin N)) : Bool :=
  decide (∃ i ∈ U, upper n (weight X B) A U (weight X B i) ≤ score X B)

/-- B 始终是可行解。先搜索包含 i 的分支，用更新后的解给另一分支定界。 -/
noncomputable def search (X : Fin N → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    List (Fin N) → Finset (Fin N) → Finset (Fin N) → Finset (Fin N)
  | [], A, B => if A.card = n ∧ score X B < score X A then A else B
  | i :: L, A, B =>
      if A.card = n then
        if score X B < score X A then A else B
      else if A.card + L.length + 1 < n then B
      else if prune X n A (i :: L).toFinset B then B
      else search X n L A (search X n L (insert i A) B)

/-- 以最前 n 个索引为初始可行解。 -/
noncomputable def select (X : Fin N → EuclideanSpace ℝ (Fin d)) (n : ℕ) : Finset (Fin N) :=
  search X n (List.finRange N) ∅ ((List.finRange N).take n).toFinset

theorem main : ∀ (N d n : ℕ), n ≤ N → ∀ X : Fin N → EuclideanSpace ℝ (Fin d),
    (select X n).card = n ∧
    (∀ T : Finset (Fin N), T.card = n → score X T ≤ score X (select X n)) ∧
    (∀ B : Finset (Fin N), B.card = n →
      (∀ i ∈ B, ∀ j ∉ B, weight X B j ≤ weight X B i) →
      (0 < n → prune X n ∅ Finset.univ B = true) ∧
      ∀ T : Finset (Fin N), T.card = n →
        score X T + 2 * ‖(∑ i ∈ T, X i) - ∑ i ∈ B, X i‖ ^ 2 ≤ score X B) := by
  sorry

end OMA.S_mo_210153_c2
