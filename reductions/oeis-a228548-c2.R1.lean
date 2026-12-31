import OMAStatements.S_oeis_a228548_c2

/-!
# Reduction R1 for oeis-a228548-c2

Credit: @svengeboers

Splits A228548 into its two independent clauses:
- `H1`: nonvanishing (`∀ n ≥ 1, a n ≠ 0`).
- `H2`: superexponential growth (`|(a n : ℝ)| ^ (1 / n) → ∞`).
-/

namespace OMA.R_oeis_a228548_c2_R1

open OMA.S_oeis_a228548_c2

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → a n ≠ 0

def H2 : Prop :=
  Filter.Tendsto (fun n : ℕ => |(a n : ℝ)| ^ ((1 : ℝ) / n)) Filter.atTop Filter.atTop

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a228548_c2.main :=
  fun h1 h2 => ⟨h1, h2⟩

end OMA.R_oeis_a228548_c2_R1
