-- corrects: oeis-a208277
import Mathlib

/-!
# OEIS A208277 — 阶乘进制的乘法持久度

https://oeis.org/A208277 记载了存在性及经典界。Diamond 和 Reidpath
(1998, Lemma 4 及文末问题) 询问能否改进该界，未指定目标公式。
最后一项给出本版的具体回答。将最高位从第 k 位降至第 ⌊k/3⌋ 位，
得到严格小于经典界的显式阶乘上界。
沿用 @julianibarz 在 oeis-a208277 中的定义。
-/

namespace OMA.S_oeis_a208277_c2

/-- Product of the factorial-base digits of `n`, starting with the remainder for base `b + 2`. -/
def prFrom (b n : ℕ) : ℕ :=
  if h : n = 0 then 1 else (n % (b + 2)) * prFrom (b + 1) (n / (b + 2))
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by omega)

/-- Product of the digits of `n` in factorial base (`pr` in the PARI program of the entry). -/
def pr (n : ℕ) : ℕ := prFrom 0 n

/-- Multiplicative persistence of `n` in factorial base: the least number of applications of
`pr` after which the value is at most `1`. -/
noncomputable def persistence (n : ℕ) : ℕ := sInf {t : ℕ | pr^[t] n ≤ 1}

/-- A208277: the smallest number of multiplicative persistence `n` in factorial base. -/
noncomputable def a (n : ℕ) : ℕ := sInf {m : ℕ | persistence m = n}

/-- The explicit upper bound in A208277, from the construction of Diamond and Reidpath. -/
def classicalBound (k : ℕ) : ℕ :=
  k * k.factorial + ∑ j ∈ Finset.Ico 1 k, j.factorial

theorem main :
    (∀ m : ℕ, pr^[persistence m] m ≤ 1) ∧
    (∀ n : ℕ, ∃ m : ℕ, persistence m = n) ∧
    (∀ n : ℕ, 1 < n → a n ≤ classicalBound (a (n - 1)) ∧
      classicalBound (a (n - 1)) < (a (n - 1) + 1).factorial) ∧
    ∀ n : ℕ, 4 ≤ n →
      let k := a (n - 1)
      a n < (k / 3 + 1).factorial ∧ (k / 3 + 1).factorial < classicalBound k := by
  sorry

end OMA.S_oeis_a208277_c2
