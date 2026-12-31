-- corrects: oeis-a187873
import Mathlib

/-!
# A187873：严格大于 n² 的第二小素数

依据 https://oeis.org/A187873 中 Robert Israel 于 2018 年 12 月 18 日的评注。
修订版补入 Oppermann 猜想推出的上界。只有上界以该猜想为前提，
下界及其等号条件均无条件成立。
-/

namespace OMA.S_oeis_a187873_c2

/-- A187873。Nat.nth 从 0 开始编号，索引 1 对应第二小的素数。 -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.nth (fun p => p.Prime ∧ n ^ 2 < p) 1

/-- A080149 中的数 k 满足 k² + 1 和 k² + 3 同为素数。 -/
def A080149 : Set ℕ := {k | (k ^ 2 + 1).Prime ∧ (k ^ 2 + 3).Prime}

/-- Oppermann 猜想要求每个 m ≥ 2 的平方两侧的指定开区间都含有素数。 -/
def Oppermann : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    (∃ p : ℕ, p.Prime ∧ m * (m - 1) < p ∧ p < m ^ 2) ∧
    (∃ q : ℕ, q.Prime ∧ m ^ 2 < q ∧ q < m * (m + 1))

theorem main :
    (Oppermann → ∀ n : ℕ, 0 < n → a n < (n + 1) ^ 2) ∧
    (∀ n : ℕ, 1 < n → n ^ 2 + 3 ≤ a n ∧ (a n = n ^ 2 + 3 ↔ n ∈ A080149)) := by
  sorry

end OMA.S_oeis_a187873_c2
