-- corrects: oeis-a227183
import Mathlib

/-!
OEIS A227183, A227368 and A227370 (Antti Karttunen).

Read a positive code from the leading one downwards. The first bit of each
run contributes one to the sum. Every additional bit in a run contributes
the number of runs seen so far. Indeed, in the original right-to-left
partial sums, each run length minus one occurs once for its own part and
once for each run to its left, and each part has a base contribution of one.

The first indices f are A227368. Sorting them gives A227369, so the
permutation π that puts them in increasing order is A227370. Its swaps
are precisely (2k-1, 2k) for positive k in A061887. The width formula
is the A000267 conjecture at A227368.
-/

namespace OMA.S_oeis_a227183_c2

/-- Score of the remaining m bits, including the base ones for r runs already seen. -/
def score : ℕ → ℕ → Bool → ℕ → ℕ
  | 0, r, _, _ => r
  | m+1, r, b, x =>
    if x < 2^m then
      if b then score m (r+1) false x else r + score m r false x
    else
      if b then r + score m r true (x - 2^m) else score m (r+1) true (x - 2^m)

def a (x : ℕ) : ℕ :=
  if x = 0 then 0 else score x.log2 1 true (x - 2^x.log2)

def swapEnd (n : ℕ) : Prop :=
  ∃ k j : ℕ, 0 < k ∧ n = 2*k ∧ 2*j^2 ≤ k ∧ k ≤ 2*j^2 + 2*j

theorem main :
    ∃ f π : ℕ → ℕ,
      (∀ n, IsLeast {x | a x = n} (f n)) ∧
      (∀ n : ℕ, (f (n+1)).log2 + 1 = Nat.sqrt (4*n+1)) ∧
      StrictMono (f ∘ π) ∧ Function.Involutive π ∧
      (∀ n, (swapEnd n → π n = n-1) ∧
        (swapEnd (n+1) → π n = n+1) ∧
        (¬swapEnd n → ¬swapEnd (n+1) → π n = n)) := by sorry

end OMA.S_oeis_a227183_c2
