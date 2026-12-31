-- corrects: mo-186500
import Mathlib

/-!
MathOverflow 186500, §2. The relative commutator bounds use the products
in the order given in the question. Rank is minimized over all admissible
splittings, without restricting the second summand to scalar matrices
or to compressions. The minimum is strictly below the full rank of A.
-/

namespace OMA.S_mo_186500_c2

open scoped Matrix.Norms.Frobenius

def Admissible {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (X Y : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A = X + Y ∧ Y ≠ 0 ∧
  ‖X * Y - Y * X‖ ≤ α * ‖X * Y‖ ∧
  ‖B * Y - Y * B‖ ≤ α * ‖B * Y‖

theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ),
    A.IsSymm → B.IsSymm → A.rank = n → B.rank < n → A * B ≠ B * A →
    ∀ α : ℝ, 0 ≤ α →
    ∃ A₁ A₂, Admissible A B α A₁ A₂ ∧ A₁.rank < n ∧
      ∀ X Y, Admissible A B α X Y → A₁.rank ≤ X.rank := by sorry

end OMA.S_mo_186500_c2
