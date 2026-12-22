import OMAStatements.S_mo_336573

open OMA.S_mo_336573

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_336573.main) := by
  intro H
  obtain ⟨a, b, hab⟩ := H 1 1 (by decide) (by decide) 1
  simp only [Nat.sub_self, pow_zero, one_mul, Nat.reduceAdd, topQuotient,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, Int.cast_one,
    Nat.cast_ofNat, pow_one, mul_one, Nat.sub_zero] at hab
  have h1 : (h : R) = h ^ 2 * a + k ^ 2 * b := by
    have : (k - h + (2 : R) * h) - k = h := by ring
    simpa [this] using hab
  have h2 := congrArg (fun p : R => (p.eval 0).coeff 1) h1
  simp [h, k, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, sq, mul_assoc,
    Polynomial.coeff_X_mul, Polynomial.coeff_X_mul_zero, Polynomial.coeff_X_one] at h2
