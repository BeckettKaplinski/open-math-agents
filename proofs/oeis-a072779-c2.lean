import OMAStatements.S_oeis_a072779_c2

open OMA.S_oeis_a072779_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a072779_c2.main) := by
  intro h
  -- 15 = 3 * 5, but the proposed pair for these parameters is (1, 15).
  have test : a 15 = 2 + 2 * 15 ^ 2 :=
    (h.2.1 15 (by decide)).mpr ⟨3, 5, by decide, by decide, by decide, rfl⟩
  have pair := (h.2.2.2 8 7 (by decide) (by decide)).mpr test
  exact Nat.not_prime_one pair.1
