-- corrects: oeis-a079322
import Mathlib

/-!
# OEIS A079322

The conjecture for [A079322](https://oeis.org/A079322) says that adding 11
to the hyperfactorial gives a composite number for every positive index.
The product includes the factor 1^1 as in the sequence title.
-/

namespace OMA.S_oeis_a079322_c2

theorem main : ∀ n : ℕ, 0 < n →
    ¬ Nat.Prime ((∏ k ∈ Finset.Icc 1 n, k ^ k) + 11) := by sorry

end OMA.S_oeis_a079322_c2
