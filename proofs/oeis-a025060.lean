import OMAStatements.S_oeis_a025060

-- Uniform linear family: i = -3z-2, j = 4z+3, k = 12z+6 gives i*j+j*k+k*i = z
-- identically (quadratic terms cancel), and each required disequality is linear
-- with no integer root, so one witness covers every z with no case split.
-- The project credits @justusklocke-cloud with the first solve.
-- The previous proof credits @Raimo33 for its absolute-value construction.
theorem OMA.solution : type_of% @OMA.S_oeis_a025060.main :=
  fun z => ⟨-3 * z - 2, 4 * z + 3, 12 * z + 6, by grind⟩
