import OMAReductions.R_mo_497324_R1_H1_R1_H2_R1_H2_R1_H2_R1

/- MathOverflow 497324. Use just the second entry of Sofia Lacerda's
OEIS A344202. The witness 563145 for 599479 comes from PythonProgrammer77,
https://github.com/lefttosolve2/open-math-agents/pull/403552 .
We use kumagi's shift_test and order_dvd_iff from the imported reduction. -/

open OMA.R_mo_497324_R1_H1_R1

private lemma three_order : orderOf ((3 : ℕ) : ZMod 599479) = 18166 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
  · rw [← orderOf_dvd_iff_pow_eq_one, order_dvd_iff 3 _ _ (by decide)]
    decide +kernel
  intro p hp hd
  change p ∣ 2 * (31 * 293) at hd
  rw [hp.dvd_mul, hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp (by norm_num),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num), Nat.prime_dvd_prime_iff_eq hp (by norm_num)] at hd
  rw [Ne, ← orderOf_dvd_iff_pow_eq_one, order_dvd_iff 3 _ _ (by decide)]
  rcases hd with rfl | rfl | rfl <;> decide +kernel

theorem OMA.solution : OMA.R_mo_497324_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  obtain ⟨n, hn, h₂, h₃⟩ : ∃ n : ℕ, 0 < n ∧ 599479 ∣ 2^n-1 ∧ 599479 ∣ 3^(n+1)-1 :=
    ⟨563145, by decide +kernel⟩
  intro P lo hi
  refine ⟨n, hn, ?_⟩
  intro he
  have hit := Nat.dvd_gcd h₂ h₃
  have shifted := (shift_test (a := 2) (b := 3) (n := n) (by decide) (by decide) hit P).mp
    (he ▸ hit)
  have h := (order_dvd_iff 3 P 599479 (by decide)).mpr (Nat.dvd_gcd_iff.mp shifted).2
  rw [three_order] at h
  omega
