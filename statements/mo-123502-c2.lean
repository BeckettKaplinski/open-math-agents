-- corrects: mo-123502
import Mathlib

/-!
原题 https://mathoverflow.net/questions/123502

给出有限区间上极值的精确容斥公式。每条数列由首项和正公差唯一标记。
对两种长度的数列族求和，只需知道各族大小及其覆盖的点数。
以大于全部子集数的整数为底，最高非零位的下标即为所求极值。
此公式不主张高效计算或渐近估计。
-/

namespace OMA.S_mo_123502_c2

open Finset

def terms (k : ℕ) (p : ℕ × ℕ) : Finset ℕ :=
  (range k).image fun i => p.1 + i * p.2

def aps (n k : ℕ) (A : Finset ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 n) ×ˢ (Icc 1 n)).filter fun p => terms k p ⊆ A

def base (n : ℕ) : ℕ := 2 ^ n + 1

def total (n k : ℕ) : ℤ :=
  ∑ S ∈ (aps n k (Icc 1 n)).powerset,
    ∑ T ∈ (aps n (k+1) (Icc 1 n)).powerset,
      ((base n : ℤ) - 1) ^ S.card * (-1 : ℤ) ^ T.card *
        2 ^ (n - (S.biUnion (terms k) ∪ T.biUnion (terms (k+1))).card)

theorem main :
    ∀ n k : ℕ, 2 ≤ k →
      IsGreatest {m : ℕ | ∃ A : Finset ℕ, A ⊆ Icc 1 n ∧
        aps n (k+1) A = ∅ ∧ (aps n k A).card = m}
        (Nat.log (base n) (total n k).toNat) := by sorry

end OMA.S_mo_123502_c2
