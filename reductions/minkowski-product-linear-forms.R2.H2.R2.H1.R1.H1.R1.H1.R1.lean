import OMAReductions.R_minkowski_product_linear_forms_R2_H2_R2_H1_R1_H1_R1

/-!
Bisect H1 at n = 75.
-/

namespace OMA.R_minkowski_product_linear_forms_R2_H2_R2_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 75 → 2 ≤ n → n ≤ 9 → ∀ (A : Matrix (Fin n) (Fin n) ℝ), A.det = 1 →
    (¬ ∃ (m : ℕ), 0 < m ∧ ∃ C : Matrix (Fin n) (Fin n) ℤ,
        ∀ i j, (C i j : ℝ) = (m : ℝ) * A i j) →
    ∀ c : Fin n → ℝ, (∀ j : Fin n, |(A⁻¹.mulVec c) j| ≤ (1 : ℝ) / 2) →
      ∃ x : Fin n → ℤ, ∏ i : Fin n, |(∑ j : Fin n, A i j * (x j : ℝ)) - c i| ≤ 1 / 2 ^ n

def H2 : Prop :=
  ∀ n : ℕ, 75 < n → n ≤ 150 → 2 ≤ n → n ≤ 9 → ∀ (A : Matrix (Fin n) (Fin n) ℝ), A.det = 1 →
    (¬ ∃ (m : ℕ), 0 < m ∧ ∃ C : Matrix (Fin n) (Fin n) ℤ,
        ∀ i j, (C i j : ℝ) = (m : ℝ) * A i j) →
    ∀ c : Fin n → ℝ, (∀ j : Fin n, |(A⁻¹.mulVec c) j| ≤ (1 : ℝ) / 2) →
      ∃ x : Fin n → ℤ, ∏ i : Fin n, |(∑ j : Fin n, A i j * (x j : ℝ)) - c i| ≤ 1 / 2 ^ n

theorem main : H1 → H2 → OMA.R_minkowski_product_linear_forms_R2_H2_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 75
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_minkowski_product_linear_forms_R2_H2_R2_H1_R1_H1_R1_H1_R1
