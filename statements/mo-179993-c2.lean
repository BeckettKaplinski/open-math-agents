-- corrects: mo-179993
import Mathlib

namespace OMA.S_mo_179993_c2

/-!
We answer the statistical alternative in MathOverflow 179993. For each fixed
positive degree, order integral forms by the maximum absolute coefficient.
Among those representing one, the fraction with either endpoint coefficient
equal to one stays uniformly below one as the height bound increases.
-/

def form {d : ℕ} (f : Fin (d + 1) → ℤ) (x y : ℤ) : ℤ :=
  ∑ i, f i * x ^ (d - i.val) * y ^ i.val

noncomputable def box (d H : ℕ) : Finset (Fin (d + 1) → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(H : ℤ)) (H : ℤ)

noncomputable def representing (d H : ℕ) : Finset (Fin (d + 1) → ℤ) := by
  classical
  exact (box d H).filter fun f => ∃ x y : ℤ, form f x y = 1

noncomputable def trivialForms (d H : ℕ) : Finset (Fin (d + 1) → ℤ) :=
  (representing d H).filter fun f => f 0 = 1 ∨ f (Fin.last d) = 1

/-- The conditional proportion is at most C/(C+1) for H ≥ d+1. -/
theorem main : ∀ d : ℕ, 0 < d → ∃ C : ℕ, ∀ H : ℕ, d + 1 ≤ H →
    0 < (representing d H).card ∧
    (C + 1) * (trivialForms d H).card ≤ C * (representing d H).card := by sorry

end OMA.S_mo_179993_c2
