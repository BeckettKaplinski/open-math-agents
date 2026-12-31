-- corrects: oeis-a132415
import Mathlib

/-!
A132415（https://oeis.org/A132415）与 A033461（https://oeis.org/A033461）。

用 A033461 中 Jean-François Alcover 给出的递推独立计算数列。
除了证明 Kotesovec 的素数下标判据，还要从平方和定义推出
A132415 在 154 以内的完整列表，即原条目列出的前 60 项。
-/
namespace OMA.S_oeis_a132415_c2

/-- 每个正平方至多使用一次，顺序不计。-/
def ways (n : ℕ) : ℕ :=
  (((Finset.Icc 1 (Nat.sqrt n)).powerset).filter
    (fun s => ∑ i ∈ s, i ^ 2 = n)).card

/-- 按最大允许底数递推。-/
def b : ℕ → ℕ → ℕ
  | 0, n => if n = 0 then 1 else 0
  | k + 1, n => b k n + if (k + 1)^2 ≤ n then b k (n - (k + 1)^2) else 0

def A033461 (n : ℕ) : ℕ := b (Nat.sqrt n) n

theorem main :
    (∀ n : ℕ, ways n = A033461 n) ∧
    (∀ n : ℕ, (0 < n ∧ (ways n).Prime) ↔ (A033461 n).Prime) ∧
    (List.range 155).filter (fun n => decide (0 < n ∧ (ways n).Prime)) =
      [25, 26, 29, 30, 41, 45, 46, 49, 50, 53, 54, 61, 62, 66, 69,
       70, 75, 77, 79, 81, 82, 84, 85, 86, 87, 89, 91, 93, 94, 95,
       98, 99, 100, 102, 103, 104, 107, 109, 110, 113, 116, 118, 119,
       123, 125, 129, 131, 133, 136, 137, 140, 142, 143, 144, 145,
       148, 149, 151, 152, 154] := by sorry

end OMA.S_oeis_a132415_c2
