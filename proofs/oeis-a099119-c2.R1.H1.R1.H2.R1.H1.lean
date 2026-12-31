import OMAReductions.R_oeis_a099119_c2_R1_H1_R1_H2_R1


-- Credit: @Nocitule
-- AI-generated with Claude Code (claude-opus-5-5).
-- For each m ≤ 24: the coprimality hypothesis forces c = M * e, where M is the part of (m-1)! made of
-- the primes of m and e divides the rest R; every such 4 m c + 1 is then shown not to be a square.
-- Prime-power m are excluded by the two-distinct-primes hypothesis.

theorem a099119t_key : ∀ m M R j c : ℕ, (m-1).factorial = M * R → M ∣ m ^ j → c ∣ (m-1).factorial →
      Nat.Coprime m ((m-1).factorial / c) → ∃ e, e ∣ R ∧ c = M * e := by
    intro m M R j c hF hM hc hcop
    obtain ⟨d, hd⟩ := hc
    have hF0 : (m-1).factorial ≠ 0 := Nat.factorial_ne_zero _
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

theorem a099119t_no_two : ∀ m r a : ℕ, r.Prime → m = r ^ a →
      ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p * q ∣ m := by
    rintro m r a hr rfl ⟨p, q, hp, hq, hpq, hd⟩
    have h1 : p = r := (Nat.prime_dvd_prime_iff_eq hp hr).mp
      (hp.dvd_of_dvd_pow (dvd_trans (dvd_mul_right p q) hd))
    have h2 : q = r := (Nat.prime_dvd_prime_iff_eq hq hr).mp
      (hq.dvd_of_dvd_pow (dvd_trans (dvd_mul_left q p) hd))
    exact hpq (h1.trans h2.symm)

set_option maxHeartbeats 0 in
theorem a099119t_m21 (c x : ℕ) (hc : c ∣ (21-1).factorial) (hcop : Nat.Coprime 21 ((21-1).factorial / c))
    (hx : x ^ 2 = 4 * 21 * c + 1) : 2 * 21 ∣ x - 1 ∨ 2 * 21 ∣ x + 1 := by
  obtain ⟨e0, he0, rfl⟩ := a099119t_key 21 (3^8*7^2) (2^18 * (5^4 * (11^1 * (13^1 * (17^1 * (19^1)))))) 8 c (by decide) (by decide) hc hcop
  obtain ⟨y1, e1, hy1, he1, rfl⟩ := Nat.dvd_mul.mp he0
  obtain ⟨y2, e2, hy2, he2, rfl⟩ := Nat.dvd_mul.mp he1
  obtain ⟨y3, e3, hy3, he3, rfl⟩ := Nat.dvd_mul.mp he2
  obtain ⟨y4, e4, hy4, he4, rfl⟩ := Nat.dvd_mul.mp he3
  obtain ⟨y5, e5, hy5, he5, rfl⟩ := Nat.dvd_mul.mp he4
  obtain ⟨i0, hi0, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 2)).mp hy1
  obtain ⟨i1, hi1, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 5)).mp hy2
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

set_option maxHeartbeats 0 in
theorem a099119t_m22 (c x : ℕ) (hc : c ∣ (22-1).factorial) (hcop : Nat.Coprime 22 ((22-1).factorial / c))
    (hx : x ^ 2 = 4 * 22 * c + 1) : 2 * 22 ∣ x - 1 ∨ 2 * 22 ∣ x + 1 := by
  obtain ⟨e0, he0, rfl⟩ := a099119t_key 22 (2^18*11^1) (3^9 * (5^4 * (7^3 * (13^1 * (17^1 * (19^1)))))) 18 c (by decide) (by decide) hc hcop
  obtain ⟨y1, e1, hy1, he1, rfl⟩ := Nat.dvd_mul.mp he0
  obtain ⟨y2, e2, hy2, he2, rfl⟩ := Nat.dvd_mul.mp he1
  obtain ⟨y3, e3, hy3, he3, rfl⟩ := Nat.dvd_mul.mp he2
  obtain ⟨y4, e4, hy4, he4, rfl⟩ := Nat.dvd_mul.mp he3
  obtain ⟨y5, e5, hy5, he5, rfl⟩ := Nat.dvd_mul.mp he4
  obtain ⟨i0, hi0, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 3)).mp hy1
  obtain ⟨i1, hi1, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 5)).mp hy2
  obtain ⟨i2, hi2, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 7)).mp hy3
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

set_option maxHeartbeats 0 in
theorem a099119t_m24 (c x : ℕ) (hc : c ∣ (24-1).factorial) (hcop : Nat.Coprime 24 ((24-1).factorial / c))
    (hx : x ^ 2 = 4 * 24 * c + 1) : 2 * 24 ∣ x - 1 ∨ 2 * 24 ∣ x + 1 := by
  obtain ⟨e0, he0, rfl⟩ := a099119t_key 24 (2^19*3^9) (5^4 * (7^3 * (11^2 * (13^1 * (17^1 * (19^1 * (23^1))))))) 19 c (by decide) (by decide) hc hcop
  obtain ⟨y1, e1, hy1, he1, rfl⟩ := Nat.dvd_mul.mp he0
  obtain ⟨y2, e2, hy2, he2, rfl⟩ := Nat.dvd_mul.mp he1
  obtain ⟨y3, e3, hy3, he3, rfl⟩ := Nat.dvd_mul.mp he2
  obtain ⟨y4, e4, hy4, he4, rfl⟩ := Nat.dvd_mul.mp he3
  obtain ⟨y5, e5, hy5, he5, rfl⟩ := Nat.dvd_mul.mp he4
  obtain ⟨y6, e6, hy6, he6, rfl⟩ := Nat.dvd_mul.mp he5
  obtain ⟨i0, hi0, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 5)).mp hy1
  obtain ⟨i1, hi1, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 7)).mp hy2
  obtain ⟨i2, hi2, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 11)).mp hy3
  obtain ⟨i3, hi3, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 13)).mp hy4
  obtain ⟨i4, hi4, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 17)).mp hy5
  obtain ⟨i5, hi5, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 19)).mp hy6
  obtain ⟨i6, hi6, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 23)).mp he6
  interval_cases i0 <;> interval_cases i1 <;> interval_cases i2 <;> interval_cases i3 <;> interval_cases i4 <;> interval_cases i5 <;> interval_cases i6
  all_goals
    have hs := Nat.sqrt_eq' x
    rw [hx] at hs
    norm_num at hs
    subst hs
    norm_num at hx

theorem OMA.solution : OMA.R_oeis_a099119_c2_R1_H1_R1_H2_R1.H1 := by
  intro m c x hm hmN hc hcop hpq hx
  interval_cases m
  · exact a099119t_m21 c x hc hcop hx
  · exact a099119t_m22 c x hc hcop hx
  · exact absurd hpq (a099119t_no_two 23 23 1 (by norm_num) (by norm_num))
  · exact a099119t_m24 c x hc hcop hx
