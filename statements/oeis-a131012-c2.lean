-- corrects: oeis-a131012
import Mathlib

namespace OMA.S_oeis_a131012_c2

def readDecimal (base number : ℕ) : ℕ :=
  Nat.ofDigits base (Nat.digits 10 number)

/-- 从 b + 10 到 10 依次换底，每一步都重新取十进制数字。 -/
def descend : ℕ → ℕ → ℕ
  | 0, x => readDecimal 10 x
  | b + 1, x => descend b (readDecimal (b + 11) x)

/-- A121296，从 OEIS 下标 10 起算。 -/
def delta : ℕ → ℕ
  | 0 => 10
  | n + 1 => descend n (n + 11)

/-- A121265，从 OEIS 下标 10 起算。 -/
def beta : ℕ → ℕ
  | 0 => 10
  | n + 1 => readDecimal (n + 11) (beta n)

/-- A131012 的数据对应 δ − β，原题标题误用了 A121295。 -/
theorem main :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      0 ≤ (delta n : ℤ) - beta n := by sorry

end OMA.S_oeis_a131012_c2
