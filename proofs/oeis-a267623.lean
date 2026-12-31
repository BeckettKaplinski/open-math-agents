import OMAStatements.S_oeis_a267623

open OMA.S_oeis_a267623 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a267623.main := by
  have L (n) : ∀ x : ℤ, 0 ≤ x → state (n + 1 + 1) x = true := by
    induction n <;> intro x hx <;> simp [state, step, initial, show ∀ l c r, rule l c r = (!c || r) by decide, *] at * <;> grind
  have h (m) : a (m + 2) = 10 * a (m + 1) + 1 := by simp [a, column, L, bit]
  constructor
  rintro (_ | _ | _ | m) <;> simp_all; omega
  trans series - X * (11 • series - X * (10 • series))
  ring
  ext (_ | _ | _ | m) <;> simp only [map_sub, map_nsmul, coeff_succ_X_mul] <;>
    simp [series, coeff_X, h, show a 0 = 1 ∧ a 1 = 10 by decide]; omega
