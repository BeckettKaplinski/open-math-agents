-- corrects: oeis-a243677
import Mathlib

/-!
A243677, Weiner's double sum with the missing index shift restored.

We use the parking quasi-ribbon model of hypoplactic classes (Novelli and
Thibon, https://arxiv.org/abs/1403.5962, §§2.6, 6.7). For fixed content,
recoils are encoded by arbitrary bars at strict rises in the sorted word.
Parking depends only on content, so the same parametrization applies for m = 5.

`Ribbon n k` encodes n+1 positive weakly increasing letters with the letter
at zero-based position r bounded by k + 5*r, and bars only at strict rises.
The first letter b is stored as its slack i = k - b in Fin k.
Without a bar subtract b-1 from the tail, giving first bound i+6.
With a bar subtract b, giving first bound i+5. Adding back the subtracted
constant recovers the tail uniquely. At length one only the slack remains.
-/

namespace OMA.S_oeis_a243677_c2

def Ribbon : ℕ → ℕ → Type
  | 0, k => Fin k
  | n + 1, k => Σ i : Fin k, Ribbon n (i.val + 6) ⊕ Ribbon n (i.val + 5)

noncomputable def a : ℕ → ℕ
  | 0 => 1
  | n + 1 => Nat.card (Ribbon n 1)

theorem main : ∀ n : ℕ, (a (n + 1) : ℚ) =
    ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (i + 1),
      (-2 : ℚ) ^ (n - i) * (i.choose j : ℚ) * ((5 * i + j).choose n : ℚ) *
        ((n + 1).choose i : ℚ) / (n + 1) := by sorry

end OMA.S_oeis_a243677_c2
