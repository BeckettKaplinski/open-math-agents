-- corrects: mo-87099
import Mathlib

/-!
MathOverflow 87099, the recovery question with the additional Gram matrices.
https://mathoverflow.net/questions/87099

For fixed dimensions a single rule receives BᵀA, AᵀA and BᵀB and returns
U, V, UA and VB in that order. Its outputs must work for every realization
of the data. Allow arbitrary functions, so even an information-theoretic
obstruction suffices to rule out an algorithm. With J of size m × d the
right factor's columns are those of Jᵀ, hence the square test is V Jᵀ.
The suggested singular vectors are one possible method, not a requirement.
-/

open Matrix

namespace OMA.S_mo_87099_c2

theorem main : ∀ (d n m : ℕ), m < min d n →
    ∃ recover : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ →
        Matrix (Fin n) (Fin n) ℝ →
        Matrix (Fin m) (Fin d) ℝ × Matrix (Fin m) (Fin d) ℝ ×
        Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ,
      ∀ (A B : Matrix (Fin d) (Fin n) ℝ) (I : Matrix (Fin d) (Fin m) ℝ)
        (J : Matrix (Fin m) (Fin d) ℝ) (γ : Fin m → ℝ),
        A * Bᵀ = I * diagonal γ * J →
        let (U, V, P, Q) := recover (Bᵀ * A) (Aᵀ * A) (Bᵀ * B)
        IsUnit (U * I) ∧ IsUnit (V * Jᵀ) ∧ U * A = P ∧ V * B = Q := by
  sorry

end OMA.S_mo_87099_c2
