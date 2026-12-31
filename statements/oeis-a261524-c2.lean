-- corrects: oeis-a261524
import Mathlib

/-!
OEIS A261524 中 Jianing Song 于 2023 年 10 月 13 日提出的两条猜想。
原形式化由 @k-irona 编写。依据社区评审 #184182，两条猜想均取 d ≥ 3，
排除第一条在 d = 2 及第二条在 d = 1 的退化反例，保留其余偶数指标。
例外按 (d,p) 排列，原文的 (7,9) 因 p 为素数而冗余。
https://oeis.org/A261524
-/

namespace OMA.S_oeis_a261524_c2

/-- Remove from W = p^d-1 the full prime powers whose primes occur earlier.
The exponent log₂(W)+1 bounds every prime valuation of W. -/
def zsig (d p : ℕ) : ℕ :=
  let W := p ^ d - 1
  let earlier := ∏ j ∈ Finset.range (d - 1), (p ^ (j + 1) - 1)
  W / Nat.gcd W (earlier ^ (W.log2 + 1))

open Polynomial

/-- A common divisor with degree strictly greater than t, in characteristic p. -/
def common (p m t : ℕ) : Prop :=
  ∃ f : (ZMod p)[X], t < f.natDegree ∧
    f ∣ X ^ m - 1 ∧ f ∣ (X + 1) ^ m - 1

/-- The two conjectures, with the exception lists as printed in the source. -/
theorem main :
    (∀ d : ℕ, 3 ≤ d → (common 2 (zsig d 2) 1 ↔
      Odd d ∧ d ∉ ([1, 15, 21] : List ℕ))) ∧
    (∀ p d : ℕ, p.Prime → 3 ≤ p → 3 ≤ d →
      (common p (zsig d p) 0 ↔
        Odd d ∧ IsPrimePow d ∧ (d,p) ∉
          ([(7,3), (7,9), (13,3), (37,3), (43,3), (79,3)] : List (ℕ × ℕ)))) := by
  sorry

end OMA.S_oeis_a261524_c2

