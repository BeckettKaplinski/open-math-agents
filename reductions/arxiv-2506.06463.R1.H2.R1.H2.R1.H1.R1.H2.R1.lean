import OMAReductions.R_arxiv_2506_06463_R1_H2_R1_H2_R1_H1_R1

/-!
Refine H2 at n = 308.
-/

namespace OMA.R_arxiv_2506_06463_R1_H2_R1_H2_R1_H1_R1_H2_R1

open OMA.S_arxiv_2506_06463 OMA.R_arxiv_2506_06463_R1 Polynomial
open Classical in
open Classical in

def H1 : Prop :=
  ∀ n : ℕ, 154 < n → n ≤ 308 → n ≤ 304 → ∃ C T₀ : ℝ, 0 < C ∧ 1 < T₀ ∧
      ∀ T : ℝ, T₀ ≤ T →
        (Nat.card {A : Matrix (Fin n) (Fin n) ℤ //
          (∀ i j, |(A i j : ℝ)| ≤ T) ∧
          ∃ f g : ℤ[X], f.Monic ∧ g.Monic ∧
            2 ≤ f.natDegree ∧ 2 * f.natDegree ≤ n ∧ A.charpoly = f * g} : ℝ) ≤
          C * scale n T

def H2 : Prop :=
  ∀ n : ℕ, 308 < n → n ≤ 304 → ∃ C T₀ : ℝ, 0 < C ∧ 1 < T₀ ∧
      ∀ T : ℝ, T₀ ≤ T →
        (Nat.card {A : Matrix (Fin n) (Fin n) ℤ //
          (∀ i j, |(A i j : ℝ)| ≤ T) ∧
          ∃ f g : ℤ[X], f.Monic ∧ g.Monic ∧
            2 ≤ f.natDegree ∧ 2 * f.natDegree ≤ n ∧ A.charpoly = f * g} : ℝ) ≤
          C * scale n T

theorem main : H1 → H2 → OMA.R_arxiv_2506_06463_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 308
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2506_06463_R1_H2_R1_H2_R1_H1_R1_H2_R1
