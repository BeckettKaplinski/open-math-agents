import OMAStatements.S_oeis_a260625_c2

/-!
# Reduction R1 for oeis-a260625-c2

Credit: @svengeboers

Splits Zhi-Wei Sun's A260625 conjecture (i) into its two independent clauses:
- `H1`: existence of a representation `Represents n v` for all `n > 0`.
- `H2`: classification of unique-representation indices (`(∃! v, Represents n v) → Listed n`).
-/

namespace OMA.R_oeis_a260625_c2_R1

open OMA.S_oeis_a260625_c2

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∃ v, Represents n v

def H2 : Prop :=
  ∀ n : ℕ, 0 < n → (∃! v, Represents n v) → Listed n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a260625_c2.main :=
  fun h1 h2 n hn => ⟨h1 n hn, h2 n hn⟩

end OMA.R_oeis_a260625_c2_R1
