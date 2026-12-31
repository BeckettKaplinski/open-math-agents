-- corrects: oeis-a181741
import Mathlib

/-!
# A181741 的两种素数交集刻画

R. J. Mathar 在 https://oeis.org/A181741 的公式栏提出了两种刻画。
第一种对所有素数成立。第二种交集多出且仅多出 2，其二进制表示为 10。
这里保留两条序列各自的原始定义，并明确断言这个例外确实属于第二种交集。

* https://oeis.org/A081118 的第 n 行依次列出二进制中恰有 n 个 1 的最小 n 个数。
* https://oeis.org/A089633 的项在二进制中至多有一个 0，不计前导零。
-/

namespace OMA.S_oeis_a181741_c2

def ones (m : ℕ) : ℕ := (Nat.digits 2 m).count 1

def zeros (m : ℕ) : ℕ := (Nat.digits 2 m).count 0

/-- 在整数中计算差，避免自然数减法截断。 -/
def IsA181741 (p : ℕ) : Prop :=
  p.Prime ∧ ∃ t k : ℕ, 1 ≤ k ∧ (p : ℤ) = 2 ^ t - 2 ^ k - 1

/-- 取 n = ones m，严格小于 m 的同一行候选数必须少于 n 个。 -/
def IsA081118 (m : ℕ) : Prop :=
  1 ≤ ones m ∧ ((Finset.range m).filter (fun j => ones j = ones m)).card < ones m

def IsA089633 (m : ℕ) : Prop := zeros m ≤ 1

theorem main :
    {p : ℕ | IsA181741 p} = {p : ℕ | p.Prime} ∩ {m : ℕ | IsA081118 m} ∧
    {p : ℕ | IsA181741 p} = ({p : ℕ | p.Prime} ∩ {m : ℕ | IsA089633 m}) \ {2} ∧
    (2 : ℕ) ∈ {p : ℕ | p.Prime} ∩ {m : ℕ | IsA089633 m} := by
  sorry

end OMA.S_oeis_a181741_c2
