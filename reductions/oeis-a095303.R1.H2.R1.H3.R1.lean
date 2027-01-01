import OMAReductions.R_oeis_a095303_R1_H2_R1

namespace OMA.R_oeis_a095303_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ x y m : ℕ, 2 ≤ y → y % 8 = 7 → 3 ∣ y → Odd m → x ^ 2 ≠ y ^ m + 2

def H2 : Prop :=
  ∃ B : ℕ, ∀ x y m : ℕ, 2 ≤ y → y % 8 = 7 → ¬ 3 ∣ y → Odd m → x ^ 2 = y ^ m + 2 → m ≤ B

theorem main : H1 → H2 → OMA.R_oeis_a095303_R1_H2_R1.H3 := by
  rintro h1 ⟨B, h2⟩
  refine ⟨B, fun x y m hy h8 hm heq => ?_⟩
  by_cases h3 : 3 ∣ y
  · exact False.elim (h1 x y m hy h8 h3 hm heq)
  · exact h2 x y m hy h8 h3 hm heq

end OMA.R_oeis_a095303_R1_H2_R1_H3_R1
