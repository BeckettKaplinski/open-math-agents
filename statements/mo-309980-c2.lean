-- corrects: mo-309980
import Mathlib

/-!
# 零对角矩阵的列锥何时包含全一向量

原题 https://mathoverflow.net/questions/309980

将列和行分别看作二分图的两侧，边 (i, σ i) 的权为 A (σ i) i。
删去第 k 列后，把其余各列匹配到互异的行，避开对角线。
令 σ 将 k 映到唯一剩下的行，由补全所得排列的奇偶性给匹配分类。
每个匹配的权重为实际所用的 n − 1 条边的权之积。

判据要求同一个奇偶类在所有 k 上都占优。第一项允许平局，对应正文的
非负系数。第二项要求每一列都严格占优，对应作者在评论及自答中
明确提出的严格正系数版本。
-/

namespace OMA.S_mo_309980_c2

open Matrix

noncomputable def matchingWeight {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin n) (s : ℤˣ) : ℝ :=
  ∑ σ ∈ (Equiv.Perm.ofSign s : Finset (Equiv.Perm (Fin n))).filter
      (fun σ => ∀ i, i ≠ k → σ i ≠ i),
    ∏ i ∈ Finset.univ.erase k, A (σ i) i

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
    (∀ i j, 0 ≤ A i j) → (∀ i, A i i = 0) → A.det ≠ 0 →
    ((∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i) ∧ A *ᵥ x = fun _ => 1) ↔
      (∀ k, matchingWeight A k (-1) ≤ matchingWeight A k 1) ∨
      (∀ k, matchingWeight A k 1 ≤ matchingWeight A k (-1))) ∧
    ((∃ x : Fin n → ℝ, (∀ i, 0 < x i) ∧ A *ᵥ x = fun _ => 1) ↔
      (∀ k, matchingWeight A k (-1) < matchingWeight A k 1) ∨
      (∀ k, matchingWeight A k 1 < matchingWeight A k (-1))) := by sorry

end OMA.S_mo_309980_c2
