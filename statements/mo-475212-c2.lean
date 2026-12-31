-- corrects: mo-475212
import Mathlib

/-!
# When is a ring complete with respect to its nilradical?

Source: https://mathoverflow.net/questions/475212

For arbitrary commutative rings we give an algebraic criterion by solvability of
infinite difference equations. The tail unknowns must have a common nilpotence
bound, with both the bound and the starting index independent of the input.
Taking inputs supported at one index shows that this forces bounded nilpotence
on a whole power of the nilradical. This constraint comes from Baire category.
When the nilradical is countable we get a classification purely by ideal powers,
in particular ruling out completeness for every non-nilpotent countable nilradical.
-/

namespace OMA.S_mo_475212_c2

theorem main : ∀ (R : Type) [CommRing R],
    let I := nilradical R
    (IsAdicComplete I R ↔
      (∀ z : R, (∀ n : ℕ, z ∈ I ^ n) → z = 0) ∧
      ∃ k d : ℕ, 0 < d ∧ ∀ a : ℕ → R, (∀ n, a n ∈ I ^ n) →
        ∃ x : ℕ → R, ∀ n, x n ∈ I ^ n ∧ x n - x (n + 1) = a n ∧
          (k ≤ n → x n ^ d = 0)) ∧
    (Countable ↥I → (IsAdicComplete I R ↔ ∃ N : ℕ, I ^ N = ⊥)) := by sorry

end OMA.S_mo_475212_c2
