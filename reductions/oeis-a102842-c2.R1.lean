import OMAStatements.S_oeis_a102842_c2

-- Reduction oeis-a102842-c2.R1 of A102842: Insipid numbers: n is defined to be insipid if "G is a primitive subgroup of the symmetric group Sn" implies that "G=An or G=S_n".
-- Credit: @adavidzh

namespace OMA.R_oeis_a102842_c2_R1
open OMA.S_oeis_a102842_c2

/-- First half. -/
def H1 : Prop :=
  { n : ℕ | (0 < n ∧ ∀ j : Fin 6, NonInsipid (n + j.val)) ∧ n % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { n : ℕ | (0 < n ∧ ∀ j : Fin 6, NonInsipid (n + j.val)) ∧ n % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a102842_c2.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a102842_c2_R1
