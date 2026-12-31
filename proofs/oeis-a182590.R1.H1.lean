import OMAReductions.R_oeis_a182590_R1

-- Credit: @PaulClark4AWC

open OMA.S_oeis_a182590

/-- Even case: for n = 2m with m at least 2, the prime 3 divides 4^m - 1 = 2^n - 1 but 3 is not 1 mod n,
so not every prime factor of 2^n - 1 is 1 mod n; only n = 2 is left, and it is prime. -/
theorem OMA.solution : OMA.R_oeis_a182590_R1.H1 := by
  intro n hev hn heq
  obtain ⟨m, rfl⟩ : 2 ∣ n := Nat.dvd_of_mod_eq_zero hev
  by_cases hm : m = 1
  · subst hm; norm_num
  exfalso
  have hm2 : 2 ≤ m := by omega
  have h3 : 3 ∣ 2 ^ (2 * m) - 1 := by
    have : (4 : ℕ) ^ m ≡ 1 ^ m [MOD 3] := Nat.ModEq.pow m (by decide)
    rw [pow_mul]
    norm_num at this ⊢
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by norm_num))).mp this.symm
  have hpos : 2 ^ (2 * m) - 1 ≠ 0 := by
    have : 2 ^ 2 ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hmem : 3 ∈ (2 ^ (2 * m) - 1).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hpos⟩
  have := Finset.filter_card_eq heq 3 hmem
  have h2 : 2 * m ≤ 3 - 1 := Nat.le_of_dvd (by norm_num) this
  omega
