import OMAStatements.S_oeis_a272564

-- At index 7 the recurrence forces a 7 ≡ a 1 modulo 3, but 208 ≢ 8.
open OMA.S_oeis_a272564 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a272564.main) := by
  rintro ⟨-, -, odd, recur, -⟩
  have h := recur 7 (by decide)
  norm_num [odd 7 (by decide) (by decide), show a 1 = 8 by decide] at h
  omega
