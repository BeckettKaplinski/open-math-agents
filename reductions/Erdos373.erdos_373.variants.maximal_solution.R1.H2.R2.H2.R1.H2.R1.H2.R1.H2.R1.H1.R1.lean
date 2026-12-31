import OMAReductions.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (600, 1200] at n = 900.
-/

namespace OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n k b t e : ℕ, 600 < n → n ≤ 900 → 16 < n → 2 ≤ k → k < b → 7 ≤ b → b ≤ n - k →
    (∀ p : ℕ, p.Prime → p ∣ n.choose k → p ≤ b) →
    n.choose k = (b.factorial / k.factorial) * t →
    (∀ p : ℕ, p.Prime → p ∣ t → p.factorial ∣ t) →
    2 ^ e ∣ t → b ^ (2 * e) < t

def H2 : Prop :=
  ∀ n k b t e : ℕ, 900 < n → n ≤ 1200 → 16 < n → 2 ≤ k → k < b → 7 ≤ b → b ≤ n - k →
    (∀ p : ℕ, p.Prime → p ∣ n.choose k → p ≤ b) →
    n.choose k = (b.factorial / k.factorial) * t →
    (∀ p : ℕ, p.Prime → p ∣ t → p.factorial ∣ t) →
    2 ^ e ∣ t → b ^ (2 * e) < t

theorem main : H1 → H2 → OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n k b t e hlo hhi
  by_cases h : n ≤ 900
  · exact h1 n k b t e hlo h
  · exact h2 n k b t e (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
