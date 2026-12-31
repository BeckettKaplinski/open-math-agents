-- corrects: oeis-a306759
import Mathlib

/-!
# A306759　巴西素数倒数和的十进制展开

https://oeis.org/A306759 的下标从 0 开始。依照 A085104，巴西素数是
底数至少为 2、长度至少为 3 的全 1 数中的素数。对素数而言其余重复
数字不可能出现，因为共同数字是该素数的因子且小于它。

用有限的底数和长度计算十进制前缀。每个表示的倒数至多为最高位
对应幂的倒数，所有这些上界之和为 1。把未用的上界加到已去重的
有限和上，再取各个截断规模所得前缀的最小值。这样也覆盖有限小数
的情形。下文证明这个公式在每一位都稳定到正确的值。

Goormaghtigh 猜想只用于第二种求和方式。按表示逐项累加时，
要从总和中各扣掉一次 31 和 8191 的倒数。
-/

namespace OMA.S_oeis_a306759_c2

open Filter

/-- 在底数大于 1 时，这是长度为 m 的全 1 数。 -/
def repunit (b m : ℕ) : ℕ := (b ^ m - 1) / (b - 1)

/-- 用从零开始的坐标枚举所有允许的底数和长度。 -/
def value (q : ℕ × ℕ) : ℕ := repunit (q.1 + 2) (q.2 + 3)

def GoormaghtighConjecture : Prop :=
  ∀ x y m n : ℕ, 1 < y → y < x → 2 < m → 2 < n →
    repunit x m = repunit y n →
      (x = 5 ∧ y = 2 ∧ m = 3 ∧ n = 5) ∨ (x = 90 ∧ y = 2 ∧ m = 3 ∧ n = 13)

def twiceBrazilianPrime (p : ℕ) : Prop :=
  p.Prime ∧ ∃ q r : ℕ × ℕ, q.1 ≠ r.1 ∧ value q = p ∧ value r = p

noncomputable def primeRecip (p : ℕ) : ℝ :=
  if p.Prime then 1 / (p : ℝ) else 0

/-- 按不同数值求和。合数的贡献为零。 -/
noncomputable def constant : ℝ := ∑' p : Set.range value, primeRecip p

noncomputable def weight (q : ℕ × ℕ) : ℝ :=
  1 / (↑((q.1 + 2) ^ (q.2 + 2) : ℕ) : ℝ)

noncomputable def subtotal (s : Finset (ℕ × ℕ)) : ℝ :=
  ∑ p ∈ s.image value, primeRecip p

noncomputable def upper (s : Finset (ℕ × ℕ)) : ℝ :=
  subtotal s + (1 - ∑ q ∈ s, weight q)

def box (k : ℕ) : Finset (ℕ × ℕ) := Finset.range k ×ˢ Finset.range k

/-- 只用有限和给出的前 n+1 位的整数上界。 -/
noncomputable def prefixBound (k n : ℕ) : ℕ :=
  ⌊upper (box k) * 10 ^ (n + 1)⌋₊

noncomputable def a306759 (n : ℕ) : Fin 10 :=
  Fin.ofNat 10 (⨅ k : ℕ, prefixBound k n)

theorem main :
    HasSum (fun p : Set.range value => primeRecip p) constant ∧
    (∀ s, subtotal s ≤ constant ∧ constant ≤ upper s) ∧
    (∀ k : ℕ, upper (box k) - subtotal (box k) ≤ 1 / (k+1 : ℝ) + (1 / 2 : ℝ)^k) ∧
    (∀ n : ℕ, ∀ᶠ k in atTop, prefixBound k n = ⌊constant * 10 ^ (n + 1)⌋₊) ∧
    a306759 = Real.digits constant 10 ∧
    HasSum (Real.ofDigitsTerm a306759) constant ∧
    a306759 0 = 3 ∧ a306759 1 = 3 ∧ a306759 2 = 1 ∧
    Nat.digits 5 31 = List.replicate 3 1 ∧ Nat.digits 2 31 = List.replicate 5 1 ∧
    Nat.digits 90 8191 = List.replicate 3 1 ∧ Nat.digits 2 8191 = List.replicate 13 1 ∧
    (GoormaghtighConjecture →
      (∀ p, twiceBrazilianPrime p ↔ p = 31 ∨ p = 8191) ∧
      HasSum (fun q => primeRecip (value q)) (constant + 1 / 31 + 1 / 8191)) := by
  sorry

end OMA.S_oeis_a306759_c2
