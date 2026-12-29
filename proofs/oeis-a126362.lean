import OMAStatements.S_oeis_a126362

open OMA.S_oeis_a126362 Finset Matrix PowerSeries

private lemma F : adjacency ^ 4 *ᵥ ones = (5 : ℤ) • (adjacency ^ 3 *ᵥ ones) - (6 : ℤ) • (adjacency ^ 2 *ᵥ ones) - adjacency *ᵥ ones + (2 : ℤ) • ones := by
  decide

private lemma R (m : ℕ) : a (m + 5) = 5 * a (m + 4) - 6 * a (m + 3) - a (m + 2) + 2 * a (m + 1) := by
  simp only [a, pow_add adjacency m, ← mulVec_mulVec, F, mulVec_add, mulVec_sub, mulVec_smul]
  simp [sum_add_distrib, sum_sub_distrib, mul_sum]

theorem OMA.solution : type_of% @OMA.S_oeis_a126362.main := by
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact R m
  · ext (_ | _ | _ | _ | _ | m) <;>
      simp only [denominator, numerator, generating, add_mul, sub_mul, neg_mul, mul_assoc,
        map_add, map_sub, map_neg, coeff_C_mul] <;>
      simp (disch := omega) [coeff_X_pow_mul', coeff_succ_X_mul, coeff_X, coeff_X_pow,
        coeff_one, Nat.reduceSubDiff] <;> try decide
    linarith [R m]
