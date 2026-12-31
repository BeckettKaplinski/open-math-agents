-- corrects: mo-103974
import Mathlib

/-!
# Roots with negative real parts
MathOverflow 103974, https://mathoverflow.net/questions/103974

An exact parameter test for complex coefficients and any fixed real k.
For nonnegative k only one radius is needed. For negative k use all natural
radii. At each required radius the certificate is a positive integer n.
Check the displayed strict inequality on the finite half-grid of spacing
1/n inside the enlarged disk. Its margin accounts for rounding both
coordinates down. The test uses only the parameters and integer indices.
-/

namespace OMA.S_mo_103974_c2

noncomputable def value (a b c : ℂ) (k : ℝ) (z : ℂ) : ℂ :=
  z + a + b * Complex.exp (-z) + c * Complex.exp (-((k : ℂ) * z))

noncomputable def grid (n : ℕ) (i j : ℤ) : ℂ :=
  ⟨(i : ℝ) / n, (j : ℝ) / n⟩

noncomputable def bound (b c : ℂ) (k R : ℝ) : ℝ :=
  1 + 2 * ‖b‖ + 2 * ‖c‖ * |k| * Real.exp (max 0 (-k) * R)

def certificate (a b c : ℂ) (k R : ℝ) : Prop :=
  ∃ n : ℕ, 2 ≤ (n : ℝ) ∧ 2 * |k| ≤ (n : ℝ) ∧
    ∀ i j : ℤ, 0 ≤ i → ‖grid n i j‖ ≤ R + 1 →
      2 * bound b c k R / n < ‖value a b c k (grid n i j)‖

theorem main : ∀ (a b c : ℂ) (k : ℝ),
    (∀ z : ℂ, z + a + b * Complex.exp (-z) + c * Complex.exp (-((k : ℂ) * z)) = 0 →
      z.re < 0) ↔
    (if 0 ≤ k then certificate a b c k (‖a‖ + ‖b‖ + ‖c‖)
     else ∀ m : ℕ, certificate a b c k m) := by sorry

end OMA.S_mo_103974_c2
