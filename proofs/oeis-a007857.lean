import OMAStatements.S_oeis_a007857

-- Credit: @ivillar (original proof).
open OMA.S_oeis_a007857 in
theorem OMA.solution : type_of% @OMA.S_oeis_a007857.main := by
  intro n hn
  obtain ⟨k,rfl⟩ : ∃ k, n=k+4 := ⟨n-4,by omega⟩
  simp (disch := omega) only [a, Nat.add_sub_assoc, Nat.reduceSub, Nat.add_sub_cancel, Nat.add_zero]
  simp (disch := omega) only [Nat.cast_choose]
  simp only [show ∀ m : ℕ, 3*m-m=2*m by omega, show ∀ m : ℕ, 2*m-m=m by omega]
  simp only [Nat.mul_add,Nat.reduceMul,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  field_simp
  ring
