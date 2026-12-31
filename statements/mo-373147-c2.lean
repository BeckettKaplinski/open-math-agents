-- corrects: mo-373147
import Mathlib

/-!
# 完全图的列表总染色
原题 https://mathoverflow.net/questions/373147
证明原题所问的 n + 1 上界。每条无向边的列表对称，对角线没有边。
-/
namespace OMA.S_mo_373147_c2

theorem main : ∀ n : ℕ, Odd n → ∀ (C : Type)
    (V : Fin n → Finset C) (E : Fin n → Fin n → Finset C),
    (∀ i j, E i j = E j i) →
    (∀ i, n + 1 ≤ (V i).card) →
    (∀ i j, i ≠ j → n + 1 ≤ (E i j).card) →
    ∃ (v : Fin n → C) (e : ∀ i j : Fin n, i ≠ j → C),
      (∀ i, v i ∈ V i) ∧
      (∀ i j h, e i j h ∈ E i j) ∧
      (∀ i j h, e i j h = e j i (Ne.symm h)) ∧
      Function.Injective v ∧
      (∀ i j h, e i j h ≠ v i) ∧
      (∀ i j k hij hik, j ≠ k → e i j hij ≠ e i k hik) := by
  sorry

end OMA.S_mo_373147_c2
