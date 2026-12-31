-- corrects: mo-168474
import Mathlib

/-!
对任意正阶二元循环矩阵，以首行 a 编码，第 i 行在 i+j 处的元素为 a j。
逐个检查 n 的正因子 d。每个候选从周期 d 的指示函数出发，
对 d 的每个不同素因子 p 做一次步长 d/p 的循环差分。
leaves 计算求一个坐标时递归树的叶数。对全部候选的 n 行各 n 项
都直接计算时，叶数总计至多 n^4。因子与素因子可用试除法求出。
-/

namespace OMA.S_mo_168474_c2

def candidate {n : ℕ} [NeZero n] (d : ℕ) : List ℕ → ZMod n → ℤ
  | [], i => if (↑(n / d) : ZMod n) * i = 0 then 1 else 0
  | p :: ps, i => candidate d ps (i + ↑(d / p)) - candidate d ps i

def leaves : List ℕ → ℕ
  | [] => 1
  | _ :: ps => leaves ps + leaves ps

def factors (d : ℕ) := d.primeFactorsList.dedup

def test {n : ℕ} [NeZero n] (a : ZMod n → Bool) : Bool :=
  (List.range (n + 1)).any fun d =>
    decide (d ∈ n.divisors) && decide (∀ i : ZMod n, ∑ j : ZMod n,
      (if a j then candidate d (factors d) (i + j) else 0) = 0)

theorem main : ∀ (n : ℕ) [NeZero n] (a : ZMod n → Bool),
    (test a = true ↔ ∃ v : ZMod n → ℤ, v ≠ 0 ∧
      (∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1) ∧
      ∀ i, ∑ j : ZMod n, (if a j then v (i + j) else 0) = 0) ∧
    (∑ d ∈ n.divisors, n * n * leaves (factors d)) ≤ n ^ 4 := by sorry

end OMA.S_mo_168474_c2
