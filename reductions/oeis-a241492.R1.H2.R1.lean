import OMAReductions.R_oeis_a241492_R1

namespace OMA.R_oeis_a241492_R1_H2_R1

open OMA.S_oeis_a241492

def H1 : Prop :=
  ∀ p : ℕ, 1000 < p → Nat.Prime p →
    IsPrimitiveRootMod 42 p →
    ∃ k : ℕ, k * (k + 1) < p ∧ IsPrimitiveRootMod (k * (k + 1)) p

def H2 : Prop :=
  ∀ p : ℕ, 1000 < p → Nat.Prime p →
    ¬ IsPrimitiveRootMod 2 p →
    ¬ IsPrimitiveRootMod 6 p →
    ¬ IsPrimitiveRootMod 12 p →
    ¬ IsPrimitiveRootMod 20 p →
    ¬ IsPrimitiveRootMod 30 p →
    ¬ IsPrimitiveRootMod 42 p →
    ∃ k : ℕ, k * (k + 1) < p ∧ IsPrimitiveRootMod (k * (k + 1)) p

theorem main : H1 → H2 → OMA.R_oeis_a241492_R1.H2 := by
  intro h1 h2 p h1000 hp h2p h6p h12p h20p h30p
  by_cases h42p : IsPrimitiveRootMod 42 p
  · exact h1 p h1000 hp h42p
  · exact h2 p h1000 hp h2p h6p h12p h20p h30p h42p

end OMA.R_oeis_a241492_R1_H2_R1
