import OMAReductions.R_OeisA1157_conjecture_R2_H1_R1_H1_R1_H1_R1_H1_R1

/-!
Refine H2 at r = 300.
-/

namespace OMA.R_OeisA1157_conjecture_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

open Finset ArithmeticFunction
open scoped sigma

def H1 : Prop :=
  ∀ r p q α β m n : ℕ, 150 < r → r ≤ 300 → r ≤ 300 → r.Prime → p.Prime → q.Prime → p ≠ q →
    0 < α → 0 < β → 3 ≤ m → 3 ≤ n → p^(r*α) < q^(r*β) →
    (∑ j ∈ range m, (p^(r*α))^j) ≠ ∑ j ∈ range n, (q^(r*β))^j

def H2 : Prop :=
  ∀ r p q α β m n : ℕ, 300 < r → r ≤ 300 → r.Prime → p.Prime → q.Prime → p ≠ q →
    0 < α → 0 < β → 3 ≤ m → 3 ≤ n → p^(r*α) < q^(r*β) →
    (∑ j ∈ range m, (p^(r*α))^j) ≠ ∑ j ∈ range n, (q^(r*β))^j

theorem main : H1 → H2 → OMA.R_OeisA1157_conjecture_R2_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 r p q α β m n hlo
  by_cases h : r ≤ 300
  · exact h1 r p q α β m n hlo h
  · exact h2 r p q α β m n (Nat.lt_of_not_ge h)

end OMA.R_OeisA1157_conjecture_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
