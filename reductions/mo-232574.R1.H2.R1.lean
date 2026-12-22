import OMAReductions.R_mo_232574_R1

namespace OMA.R_mo_232574_R1_H2_R1

def H1 : Prop :=
  ∀ f : Polynomial ℤ, f.natDegree = 2 → f.leadingCoeff < 0 →
    (∀ g h : Polynomial ℤ, 1 < g.natDegree → 1 < h.natDegree → f ≠ g.comp h) →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      let S := {p : ℤ × ℤ | f.eval p.1 + f.eval p.2 = (n : ℤ)}
      S.Finite ∧ (S.ncard : ℝ) ≤ C * (n : ℝ) ^ ε

def H2 : Prop :=
  ∀ f : Polynomial ℤ, 1 < f.natDegree → f.natDegree ≠ 3 →
    ¬ (f.natDegree = 2 ∧ f.leadingCoeff < 0) →
    (∀ g h : Polynomial ℤ, 1 < g.natDegree → 1 < h.natDegree → f ≠ g.comp h) →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      let S := {p : ℤ × ℤ | f.eval p.1 + f.eval p.2 = (n : ℤ)}
      S.Finite ∧ (S.ncard : ℝ) ≤ C * (n : ℝ) ^ ε

theorem main : H1 → H2 → OMA.R_mo_232574_R1.H2 := by
  intro h1 h2 f hdeg hne3 hcomp ε hε
  by_cases hq : f.natDegree = 2 ∧ f.leadingCoeff < 0
  · exact h1 f hq.1 hq.2 hcomp ε hε
  · exact h2 f hdeg hne3 hq hcomp ε hε

end OMA.R_mo_232574_R1_H2_R1
