-- corrects: oeis-a330607
import Mathlib

/-!
OEIS A330607（https://oeis.org/A330607）与 A071304。

原比值猜想与 A071304 已有的乘法递推等价。本版同时给出 A330607 的全列
二步递推，并把比值公式推广到整行。每列与第 1 列之差由同奇偶性的初始行
决定，每增加两个坐标就扩大五倍。ZMod 5 的五个元素对应代表元 0 到 4。
-/

namespace OMA.S_oeis_a330607_c2

def T (n : ℕ) (k : ZMod 5) : ℕ :=
  (Finset.univ.filter (fun x : Fin n → ZMod 5 => (∑ i, x i ^ 2) = k)).card

noncomputable def A071304 (n : ℕ) : ℚ :=
  ({M : Matrix (Fin n) (Fin n) (ZMod 5) | M * M.transpose = 1}.ncard : ℚ) / 2

theorem main :
    (∀ (n : ℕ) (k : ZMod 5), T (n + 2) k = 5 * T n k + 4 * 5 ^ n) ∧
    ∀ n : ℕ, 2 ≤ n →
      (T n 1 : ℚ) = A071304 n / A071304 (n - 1) ∧
      ∀ k : ZMod 5, (T n k : ℚ) = A071304 n / A071304 (n - 1) +
        5 ^ (n / 2) * ((T (n % 2) k : ℚ) - T (n % 2) 1) := by
  sorry

end OMA.S_oeis_a330607_c2
