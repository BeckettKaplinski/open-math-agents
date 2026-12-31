import OMAReductions.R_oeis_a005479_R1_H2_R1_H1_R1_H4_R1_H1_R1

/-!
Refine H2 at t = 322.
-/

namespace OMA.R_oeis_a005479_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1

open OMA.S_oeis_a005479

def H1 : Prop :=
  ∀ t : ℕ, 161 < t → t ≤ 322 → t ≤ 311 → t % 4 = 3 →
    lucas (2 ^ t) % 210 = 107 → lucas (2 ^ t) % 11 = 3 →
    2 ^ (t + 1) ∣ lucas (2 ^ t) + 1 → ¬ (lucas (2 ^ t)).Prime

def H2 : Prop :=
  ∀ t : ℕ, 322 < t → t ≤ 311 → t % 4 = 3 →
    lucas (2 ^ t) % 210 = 107 → lucas (2 ^ t) % 11 = 3 →
    2 ^ (t + 1) ∣ lucas (2 ^ t) + 1 → ¬ (lucas (2 ^ t)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a005479_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro h1 h2 t hlo
  by_cases h : t ≤ 322
  · exact h1 t hlo h
  · exact h2 t (Nat.lt_of_not_ge h)

end OMA.R_oeis_a005479_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
