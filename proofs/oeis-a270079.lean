import OMAStatements.S_oeis_a270079

-- At degree 12 the recurrence gives coefficient zero, while the generating function gives −4.
open OMA.S_oeis_a270079 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a270079.main) := by
  rintro ⟨r, h⟩
  generalize a = f at h r
  ring_nf at h
  have hc := congrArg (coeff 12) h
  simp [coeff_mul_X_pow', coeff_mul_C, coeff_X, ← map_ofNat (C : ℤ →+* _),
    -eq_intCast] at hc
  linarith [r 12 (by decide)]
