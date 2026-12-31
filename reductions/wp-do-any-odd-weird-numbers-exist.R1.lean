import OMAStatements.S_wp_do_any_odd_weird_numbers_exist

-- Reduction wp-do-any-odd-weird-numbers-exist.R1 of Do any odd weird numbers exist?
-- Credit: @adavidzh

namespace OMA.R_wp_do_any_odd_weird_numbers_exist_R1
open OMA.S_wp_do_any_odd_weird_numbers_exist

/-- First half. -/
def H1 : Prop :=
  ∃ (n : ℕ), n % 2 = 0 ∧ Odd n ∧ IsWeird n

/-- Second half. -/
def H2 : Prop :=
  ∃ (n : ℕ), n % 2 ≠ 0 ∧ Odd n ∧ IsWeird n

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_do_any_odd_weird_numbers_exist.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨n, _hc, hrest⟩
  exact ⟨n, hrest⟩

end OMA.R_wp_do_any_odd_weird_numbers_exist_R1
