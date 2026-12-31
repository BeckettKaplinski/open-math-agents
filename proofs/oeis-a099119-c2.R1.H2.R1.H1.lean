import OMAReductions.R_oeis_a099119_c2_R1_H2_R1

-- Credit: @Nocitule
-- AI-generated with Claude Code (claude-opus-5-5).
-- For each m ≤ 20 and each proper divisor r of m with two distinct primes: the coprimality hypothesis
-- forces c = M * e, where M is the part of (m-1)! made of the primes of r and e divides the rest R;
-- every such 4 r c + 1 is then shown not to be a square. Other r are excluded by the hypotheses.

theorem a099119h2_key : ∀ F r M R j c : ℕ, F ≠ 0 → F = M * R → M ∣ r ^ j → c ∣ F →
    Nat.Coprime r (F / c) → ∃ e, e ∣ R ∧ c = M * e := by
  intro F r M R j c hF0 hF hM hc hcop
  obtain ⟨d, hd⟩ := hc
  have hc0 : 0 < c := Nat.pos_of_ne_zero (fun h => hF0 (by rw [hd, h, zero_mul]))
  have hd0 : 0 < d := Nat.pos_of_ne_zero (fun h => hF0 (by rw [hd, h, mul_zero]))
  rw [hd, Nat.mul_div_cancel_left d hc0] at hcop
  have hMd : Nat.Coprime M d := Nat.Coprime.coprime_dvd_left hM (Nat.Coprime.pow_left j hcop)
  have hdMR : d ∣ M * R := ⟨c, by rw [← hF, hd, mul_comm]⟩
  obtain ⟨e, he⟩ := Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.symm hMd) hdMR
  refine ⟨e, ⟨d, by rw [he, mul_comm]⟩, ?_⟩
  apply Nat.eq_of_mul_eq_mul_right hd0
  rw [← hd, hF, he]
  ring

theorem a099119h2_no_two : ∀ m r a : ℕ, r.Prime → m = r ^ a →
    ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p * q ∣ m := by
  rintro m r a hr rfl ⟨p, q, hp, hq, hpq, hd⟩
  have h1 : p = r := (Nat.prime_dvd_prime_iff_eq hp hr).mp
    (hp.dvd_of_dvd_pow (dvd_trans (dvd_mul_right p q) hd))
  have h2 : q = r := (Nat.prime_dvd_prime_iff_eq hq hr).mp
    (hq.dvd_of_dvd_pow (dvd_trans (dvd_mul_left q p) hd))
  exact hpq (h1.trans h2.symm)

set_option maxHeartbeats 0 in
theorem a099119h2_m12_r6 (c x : ℕ) (hc : c ∣ (12-1).factorial) (hcop : Nat.Coprime 6 ((12-1).factorial / c))
    (hx : x ^ 2 = 4 * 6 * c + 1) : 2 * 6 ∣ x - 1 ∨ 2 * 6 ∣ x + 1 := by
  obtain ⟨e0, he0, rfl⟩ := a099119h2_key ((12-1).factorial) 6 (2^8*3^4) (5^2 * (7^1 * (11^1))) 8 c (Nat.factorial_ne_zero _) (by decide) (by decide) hc hcop
  obtain ⟨y1, e1, hy1, he1, rfl⟩ := Nat.dvd_mul.mp he0
  obtain ⟨y2, e2, hy2, he2, rfl⟩ := Nat.dvd_mul.mp he1
  obtain ⟨i0, hi0, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 5)).mp hy1
  obtain ⟨i1, hi1, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 7)).mp hy2
  obtain ⟨i2, hi2, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 11)).mp he2
  interval_cases i0 <;> interval_cases i1 <;> interval_cases i2
  all_goals
    have hs := Nat.sqrt_eq' x
    rw [hx] at hs
    norm_num at hs
    subst hs
    norm_num at hx

set_option maxHeartbeats 0 in
theorem a099119h2_m18_r6 (c x : ℕ) (hc : c ∣ (18-1).factorial) (hcop : Nat.Coprime 6 ((18-1).factorial / c))
    (hx : x ^ 2 = 4 * 6 * c + 1) : 2 * 6 ∣ x - 1 ∨ 2 * 6 ∣ x + 1 := by
  obtain ⟨e0, he0, rfl⟩ := a099119h2_key ((18-1).factorial) 6 (2^15*3^6) (5^3 * (7^2 * (11^1 * (13^1 * (17^1))))) 15 c (Nat.factorial_ne_zero _) (by decide) (by decide) hc hcop
  obtain ⟨y1, e1, hy1, he1, rfl⟩ := Nat.dvd_mul.mp he0
  obtain ⟨y2, e2, hy2, he2, rfl⟩ := Nat.dvd_mul.mp he1
  obtain ⟨y3, e3, hy3, he3, rfl⟩ := Nat.dvd_mul.mp he2
  obtain ⟨y4, e4, hy4, he4, rfl⟩ := Nat.dvd_mul.mp he3
  obtain ⟨i0, hi0, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 5)).mp hy1
  obtain ⟨i1, hi1, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 7)).mp hy2
  obtain ⟨i2, hi2, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 11)).mp hy3
  obtain ⟨i3, hi3, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 13)).mp hy4
  obtain ⟨i4, hi4, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 17)).mp he4
  interval_cases i0 <;> interval_cases i1 <;> interval_cases i2 <;> interval_cases i3 <;> interval_cases i4
  all_goals
    have hs := Nat.sqrt_eq' x
    rw [hx] at hs
    norm_num at hs
    subst hs
    norm_num at hx

set_option maxHeartbeats 0 in
theorem a099119h2_m20_r10 (c x : ℕ) (hc : c ∣ (20-1).factorial) (hcop : Nat.Coprime 10 ((20-1).factorial / c))
    (hx : x ^ 2 = 4 * 10 * c + 1) : 2 * 10 ∣ x - 1 ∨ 2 * 10 ∣ x + 1 := by
  obtain ⟨e0, he0, rfl⟩ := a099119h2_key ((20-1).factorial) 10 (2^16*5^3) (3^8 * (7^2 * (11^1 * (13^1 * (17^1 * (19^1)))))) 16 c (Nat.factorial_ne_zero _) (by decide) (by decide) hc hcop
  obtain ⟨y1, e1, hy1, he1, rfl⟩ := Nat.dvd_mul.mp he0
  obtain ⟨y2, e2, hy2, he2, rfl⟩ := Nat.dvd_mul.mp he1
  obtain ⟨y3, e3, hy3, he3, rfl⟩ := Nat.dvd_mul.mp he2
  obtain ⟨y4, e4, hy4, he4, rfl⟩ := Nat.dvd_mul.mp he3
  obtain ⟨y5, e5, hy5, he5, rfl⟩ := Nat.dvd_mul.mp he4
  obtain ⟨i0, hi0, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 3)).mp hy1
  obtain ⟨i1, hi1, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 7)).mp hy2
  obtain ⟨i2, hi2, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 11)).mp hy3
  obtain ⟨i3, hi3, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 13)).mp hy4
  obtain ⟨i4, hi4, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 17)).mp hy5
  obtain ⟨i5, hi5, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 19)).mp he5
  interval_cases i0 <;> interval_cases i1 <;> interval_cases i2 <;> interval_cases i3 <;> interval_cases i4 <;> interval_cases i5
  all_goals
    have hs := Nat.sqrt_eq' x
    rw [hx] at hs
    norm_num at hs
    subst hs
    norm_num at hx

theorem OMA.solution : OMA.R_oeis_a099119_c2_R1_H2_R1.H1 := by
  intro m r c x hm hmN hr hrm hc hcop hpq hx
  interval_cases m
  · interval_cases r
    · norm_num at hr
    · exact absurd hpq (a099119h2_no_two 1 2 0 (by norm_num) (by norm_num))
  · interval_cases r
    · norm_num at hr
    · exact absurd hpq (a099119h2_no_two 1 2 0 (by norm_num) (by norm_num))
    · norm_num at hr
  · interval_cases r
    · norm_num at hr
    · exact absurd hpq (a099119h2_no_two 1 2 0 (by norm_num) (by norm_num))
    · exact absurd hpq (a099119h2_no_two 2 2 1 (by norm_num) (by norm_num))
    · norm_num at hr
  · interval_cases r
    · norm_num at hr
    · exact absurd hpq (a099119h2_no_two 1 2 0 (by norm_num) (by norm_num))
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
  · interval_cases r
    · norm_num at hr
    · exact absurd hpq (a099119h2_no_two 1 2 0 (by norm_num) (by norm_num))
    · exact absurd hpq (a099119h2_no_two 2 2 1 (by norm_num) (by norm_num))
    · exact absurd hpq (a099119h2_no_two 3 3 1 (by norm_num) (by norm_num))
    · norm_num at hr
    · norm_num at hr
  · interval_cases r
    · norm_num at hr
    · exact absurd hpq (a099119h2_no_two 1 2 0 (by norm_num) (by norm_num))
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
  · interval_cases r
    · norm_num at hr
    · exact absurd hpq (a099119h2_no_two 1 2 0 (by norm_num) (by norm_num))
    · exact absurd hpq (a099119h2_no_two 2 2 1 (by norm_num) (by norm_num))
    · norm_num at hr
    · exact absurd hpq (a099119h2_no_two 4 2 2 (by norm_num) (by norm_num))
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
  · interval_cases r
    · norm_num at hr
    · exact absurd hpq (a099119h2_no_two 1 2 0 (by norm_num) (by norm_num))
    · norm_num at hr
    · exact absurd hpq (a099119h2_no_two 3 3 1 (by norm_num) (by norm_num))
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
  · interval_cases r
    · norm_num at hr
    · exact absurd hpq (a099119h2_no_two 1 2 0 (by norm_num) (by norm_num))
    · exact absurd hpq (a099119h2_no_two 2 2 1 (by norm_num) (by norm_num))
    · norm_num at hr
    · norm_num at hr
    · exact absurd hpq (a099119h2_no_two 5 5 1 (by norm_num) (by norm_num))
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
  · interval_cases r
    · norm_num at hr
    · exact absurd hpq (a099119h2_no_two 1 2 0 (by norm_num) (by norm_num))
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
  · interval_cases r
    · norm_num at hr
    · exact absurd hpq (a099119h2_no_two 1 2 0 (by norm_num) (by norm_num))
    · exact absurd hpq (a099119h2_no_two 2 2 1 (by norm_num) (by norm_num))
    · exact absurd hpq (a099119h2_no_two 3 3 1 (by norm_num) (by norm_num))
    · exact absurd hpq (a099119h2_no_two 4 2 2 (by norm_num) (by norm_num))
    · norm_num at hr
    · exact a099119h2_m12_r6 c x hc hcop hx
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
  · interval_cases r
    · norm_num at hr
    · exact absurd hpq (a099119h2_no_two 1 2 0 (by norm_num) (by norm_num))
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
  · interval_cases r
    · norm_num at hr
    · exact absurd hpq (a099119h2_no_two 1 2 0 (by norm_num) (by norm_num))
    · exact absurd hpq (a099119h2_no_two 2 2 1 (by norm_num) (by norm_num))
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · exact absurd hpq (a099119h2_no_two 7 7 1 (by norm_num) (by norm_num))
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
  · interval_cases r
    · norm_num at hr
    · exact absurd hpq (a099119h2_no_two 1 2 0 (by norm_num) (by norm_num))
    · norm_num at hr
    · exact absurd hpq (a099119h2_no_two 3 3 1 (by norm_num) (by norm_num))
    · norm_num at hr
    · exact absurd hpq (a099119h2_no_two 5 5 1 (by norm_num) (by norm_num))
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
  · interval_cases r
    · norm_num at hr
    · exact absurd hpq (a099119h2_no_two 1 2 0 (by norm_num) (by norm_num))
    · exact absurd hpq (a099119h2_no_two 2 2 1 (by norm_num) (by norm_num))
    · norm_num at hr
    · exact absurd hpq (a099119h2_no_two 4 2 2 (by norm_num) (by norm_num))
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · exact absurd hpq (a099119h2_no_two 8 2 3 (by norm_num) (by norm_num))
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
  · interval_cases r
    · norm_num at hr
    · exact absurd hpq (a099119h2_no_two 1 2 0 (by norm_num) (by norm_num))
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
  · interval_cases r
    · norm_num at hr
    · exact absurd hpq (a099119h2_no_two 1 2 0 (by norm_num) (by norm_num))
    · exact absurd hpq (a099119h2_no_two 2 2 1 (by norm_num) (by norm_num))
    · exact absurd hpq (a099119h2_no_two 3 3 1 (by norm_num) (by norm_num))
    · norm_num at hr
    · norm_num at hr
    · exact a099119h2_m18_r6 c x hc hcop hx
    · norm_num at hr
    · norm_num at hr
    · exact absurd hpq (a099119h2_no_two 9 3 2 (by norm_num) (by norm_num))
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
  · interval_cases r
    · norm_num at hr
    · exact absurd hpq (a099119h2_no_two 1 2 0 (by norm_num) (by norm_num))
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
  · interval_cases r
    · norm_num at hr
    · exact absurd hpq (a099119h2_no_two 1 2 0 (by norm_num) (by norm_num))
    · exact absurd hpq (a099119h2_no_two 2 2 1 (by norm_num) (by norm_num))
    · norm_num at hr
    · exact absurd hpq (a099119h2_no_two 4 2 2 (by norm_num) (by norm_num))
    · exact absurd hpq (a099119h2_no_two 5 5 1 (by norm_num) (by norm_num))
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · exact a099119h2_m20_r10 c x hc hcop hx
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
