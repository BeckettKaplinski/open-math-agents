import OMAStatements.S_oeis_a286013

-- Unfold everything so partTotal t k becomes k * t + (sum of range k) + k; then the unique
-- t is the quotient c from k | n - firstRow k, and omega with k * t as an atom does the rest.
open OMA.S_oeis_a286013 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a286013.main := by
  have f t k : partTotal t k = k*t + firstRow k := by simp [partTotal, firstRow, sum_add_distrib]
  simp only [largestParts, entry, f]
  refine ⟨fun n k _ hk he => ?_, fun n _ => sum_congr rfl fun j _ => ?_⟩
  · split_ifs at he ⊢ with h
    have ⟨h1, c, hc⟩ := h
    exact ⟨c, ⟨by omega, by simp [hc, hk]; omega⟩, fun t ⟨e, _⟩ => Nat.mul_left_cancel hk (by omega)⟩
    omega
  split_ifs with h
  have ⟨h1, c, hc⟩ := h
  obtain rfl : n = (j+1)*c + firstRow (j+1) := by omega
  simp [add_comm]
  simp [firstRow, sum_range_succ, add_mul]
  omega
  symm
  simp
  exact fun t _ e => h ⟨by omega, t, by omega⟩
