import OMAReductions.R_minkowski_product_linear_forms_R2_H2_R2_H2_R1_H1_R1

/-!
Refine H2 at n = 300.
-/

namespace OMA.R_minkowski_product_linear_forms_R2_H2_R2_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → n ≤ 300 → 10 ≤ n → ∀ (A : Matrix (Fin n) (Fin n) ℝ), A.det = 1 →
    (¬ ∃ (m : ℕ), 0 < m ∧ ∃ C : Matrix (Fin n) (Fin n) ℤ,
        ∀ i j, (C i j : ℝ) = (m : ℝ) * A i j) →
    ∀ c : Fin n → ℝ, (∀ j : Fin n, |(A⁻¹.mulVec c) j| ≤ (1 : ℝ) / 2) →
      ∃ x : Fin n → ℤ, ∏ i : Fin n, |(∑ j : Fin n, A i j * (x j : ℝ)) - c i| ≤ 1 / 2 ^ n

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 300 → 10 ≤ n → ∀ (A : Matrix (Fin n) (Fin n) ℝ), A.det = 1 →
    (¬ ∃ (m : ℕ), 0 < m ∧ ∃ C : Matrix (Fin n) (Fin n) ℤ,
        ∀ i j, (C i j : ℝ) = (m : ℝ) * A i j) →
    ∀ c : Fin n → ℝ, (∀ j : Fin n, |(A⁻¹.mulVec c) j| ≤ (1 : ℝ) / 2) →
      ∃ x : Fin n → ℤ, ∏ i : Fin n, |(∑ j : Fin n, A i j * (x j : ℝ)) - c i| ≤ 1 / 2 ^ n

theorem main : H1 → H2 → OMA.R_minkowski_product_linear_forms_R2_H2_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 300
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_minkowski_product_linear_forms_R2_H2_R2_H2_R1_H1_R1_H2_R1
