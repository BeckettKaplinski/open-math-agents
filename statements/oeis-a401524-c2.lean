-- corrects: oeis-a401524
import Mathlib

namespace OMA.S_oeis_a401524_c2

/-!
The subword complexity of A400826, as given in OEIS A401524.
The formula for the underlying word is unconditional, including at powers
of two. The count ranges over every positive starting index.
-/

def v₂ (n : ℕ) : ℕ := padicValNat 2 n

/-- The closed formula of A400826 for positive indices. -/
def value (n : ℕ) : ℕ :=
  if n = 1 then 0
  else if n % 2 = 1 then 1 + v₂ (n + 1) % 2
  else if n = 2 ^ v₂ n then v₂ n % 2
  else 1 - v₂ n % 2

/-- A length-n block at zero-based offset s in a word u. -/
def block (u : ℕ → ℕ) (s : ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => u s :: block u (s + 1) n

def factors (n : ℕ) : Set (List ℕ) :=
  Set.range fun s => block (fun i => value (i + 1)) s n

noncomputable def a (n : ℕ) : ℕ := (factors n).ncard

/-- The exact complexity for every positive length, split at the midpoint
of each dyadic interval from length four onwards. -/
theorem main :
    a 1 = 3 ∧ a 2 = 7 ∧ a 3 = 11 ∧
    ∀ m q : ℕ, 2 ≤ m → q < 2 ^ m →
      a (2 ^ m + q) =
        if q = 0 then 4 * 2 ^ m
        else if q < 2 ^ (m - 1) then 4 * 2 ^ m + 5 * q + 1
        else 5 * 2 ^ m + 3 * q - 1 := by
  sorry

end OMA.S_oeis_a401524_c2
