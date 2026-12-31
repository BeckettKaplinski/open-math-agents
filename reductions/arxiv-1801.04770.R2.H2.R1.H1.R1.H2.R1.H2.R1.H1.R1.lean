import OMAReductions.R_arxiv_1801_04770_R2_H2_R1_H1_R1_H2_R1_H2_R1

/-!
Bisect H1 band (600, 1200] at d = 900.
-/

namespace OMA.R_arxiv_1801_04770_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ d e a b u v : ℕ, 600 < d → d ≤ 900 → Squarefree d → (e = 9 ∨ e = 15 ∨ e = 25) →
    2 < a → 2 < b → d % 2 = 1 →
    a % 8 = (d+2) % 8 → b % 8 = (d+2) % 8 →
    a.Coprime u → b.Coprime v →
    d*u^2 + 2 = a^e → d*v^2 + 2 = b^e → a = b

def H2 : Prop :=
  ∀ d e a b u v : ℕ, 900 < d → d ≤ 1200 → Squarefree d → (e = 9 ∨ e = 15 ∨ e = 25) →
    2 < a → 2 < b → d % 2 = 1 →
    a % 8 = (d+2) % 8 → b % 8 = (d+2) % 8 →
    a.Coprime u → b.Coprime v →
    d*u^2 + 2 = a^e → d*v^2 + 2 = b^e → a = b

theorem main : H1 → H2 → OMA.R_arxiv_1801_04770_R2_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 d e a b u v hlo hhi
  by_cases h : d ≤ 900
  · exact h1 d e a b u v hlo h
  · exact h2 d e a b u v (Nat.lt_of_not_ge h) hhi

end OMA.R_arxiv_1801_04770_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
