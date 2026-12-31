-- corrects: oeis-a179988
import Mathlib

namespace OMA.S_oeis_a179988_c2

def digitSum (x : ℕ) : ℕ := (Nat.digits 10 x).sum

/-- A108971 已取的各项按逆序存放，每次选取满足数位和条件的最小未用正整数。
空前缀的前一项视为 0，因此首项为 1。 -/
def eligible (xs : List ℕ) (x : ℕ) : Bool :=
  let a := digitSum (xs.headD 0)
  let b := digitSum x
  (0 < x) && (a + 1 == b || b + 1 == a) && !xs.contains x

noncomputable def prefixRev : ℕ → List ℕ
  | 0 => []
  | k + 1 =>
    let xs := prefixRev k
    sInf {x : ℕ | eligible xs x = true} :: xs

noncomputable def A108971 (m : ℕ) : ℕ := (prefixRev m).headD 0

/-- A179988 的下标从 1 开始。 -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ digitSum (A108971 m) = n}

/-- A051885 从 0 开始，取十进制数位和为 n 的最小自然数。 -/
noncomputable def A051885 (n : ℕ) : ℕ :=
  sInf {x : ℕ | digitSum x = n}

/-- 保留 Zumkeller 猜想原文的 n + 1。 -/
theorem main : ∀ n : ℕ, 18 ≤ n →
    a n = A051885 (n + 1) + 7 * (10 ^ (n / 9) - 1) / 9 - 3 * (n % 2) := by
  sorry

end OMA.S_oeis_a179988_c2
