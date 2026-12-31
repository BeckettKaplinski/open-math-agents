-- corrects: oeis-a317358
import Mathlib

/-!
OEIS A317358 conjectures that every composite value belongs to A121707.
We use the defining cubic divisibility condition of A121707 directly.
A prime larger than n satisfies the minimum condition by Fermat's little theorem.
-/

namespace OMA.S_oeis_a317358_c2

def qualifies (n k : ℕ) : Prop :=
  1 < k ∧ (∑ i ∈ Finset.Icc 1 n, i ^ (k - 1)) % k = n % k

noncomputable def a (n : ℕ) : ℕ := sInf {k | qualifies n k}

theorem main : ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, a n = k → 1 < k → ¬ k.Prime →
    k ^ 3 ∣ ∑ i ∈ Finset.Ico 1 k, i ^ k := by sorry

end OMA.S_oeis_a317358_c2
