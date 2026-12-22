import OMAReductions.R_OeisA67836_conjecture_R1

namespace OMA.R_OeisA67836_conjecture_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 13 < p → p ≤ 23 →
    ∃ m : ℕ, ((OeisA67836.state m).product + p).Prime ∧
      ∀ q : ℕ, (OeisA67836.state m).product + 1 < q →
        q < (OeisA67836.state m).product + p → ¬ q.Prime

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 23 < p →
    ∃ m : ℕ, ((OeisA67836.state m).product + p).Prime ∧
      ∀ q : ℕ, (OeisA67836.state m).product + 1 < q →
        q < (OeisA67836.state m).product + p → ¬ q.Prime

theorem main : H1 → H2 → OMA.R_OeisA67836_conjecture_R1.H2 := by
  intro h1 h2 p hp h13
  by_cases hle : p ≤ 23
  · exact h1 p hp h13 hle
  · exact h2 p hp (by omega)

end OMA.R_OeisA67836_conjecture_R1_H2_R1
