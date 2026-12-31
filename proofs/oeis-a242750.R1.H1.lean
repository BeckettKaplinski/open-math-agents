import OMAReductions.R_oeis_a242750_R1

open OMA.S_oeis_a242750

private lemma nth_prime_at {k p : ℕ} (hp : p.Prime)
    (hcnt : ((Finset.range p).filter Nat.Prime).card = k) :
    Nat.nth Nat.Prime k = p := by
  rw [← hcnt, ← Nat.count_eq_card_filter_range, Nat.nth_count hp]

private lemma square_not_primRoot (m : ℕ) (hm2 : 2 ≤ m) :
    orderOf ((m ^ 2 : ℕ) : ZMod (Nat.nth Nat.Prime (m ^ 2 - 1))) ≠
      Nat.nth Nat.Prime (m ^ 2 - 1) - 1 := by
  set p := Nat.nth Nat.Prime (m ^ 2 - 1)
  have hp : p.Prime := Nat.prime_nth_prime (m ^ 2 - 1)
  letI : Fact p.Prime := ⟨hp⟩
  have hp3 : Nat.nth Nat.Prime 3 = 7 := nth_prime_at (by norm_num) (by decide)
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hm4_sq : 4 ≤ m ^ 2 := by nlinarith
  have hm4 : 3 ≤ m ^ 2 - 1 := by omega
  have hp_ge7 : 7 ≤ p := by
    have := hmono.monotone hm4
    rw [hp3] at this; exact this
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have htwo_mul : 2 * ((p - 1) / 2) = p - 1 := by omega
  intro hord
  by_cases hm0 : (m : ZMod p) = 0
  · have hz0 : ((m ^ 2 : ℕ) : ZMod p) = 0 := by push_cast; rw [hm0]; ring
    rw [hz0, orderOf_zero] at hord
    omega
  · have hfermat : (m : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hm0
    have hhalf : ((m ^ 2 : ℕ) : ZMod p) ^ ((p - 1) / 2) = 1 := by
      push_cast
      rw [← pow_mul, htwo_mul, hfermat]
    have hdvd : orderOf ((m ^ 2 : ℕ) : ZMod p) ∣ (p - 1) / 2 := orderOf_dvd_of_pow_eq_one hhalf
    rw [hord] at hdvd
    have hle : p - 1 ≤ (p - 1) / 2 := Nat.le_of_dvd (by omega) hdvd
    omega

theorem OMA.solution : OMA.R_oeis_a242750_R1.H1 := by
  have p0 : Nat.nth Nat.Prime 0 = 2 := nth_prime_at (by norm_num) (by decide)
  have p1 : Nat.nth Nat.Prime 1 = 3 := nth_prime_at (by norm_num) (by decide)
  have p2 : Nat.nth Nat.Prime 2 = 5 := nth_prime_at (by norm_num) (by decide)
  refine ⟨fun n hn => ?_, square_not_primRoot, fun hunb => Set.infinite_of_forall_exists_gt (fun M => ?_)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl
    · refine ⟨by omega, ?_⟩
      rw [show 1 - 1 = 0 from rfl, p0]
      change orderOf (1 : ZMod 2) = 1
      exact orderOf_one
    · refine ⟨by omega, ?_⟩
      rw [show 2 - 1 = 1 from rfl, p1]
      refine orderOf_eq_of_pow_and_pow_div_prime (by omega) (by decide) (fun q hqp hqd => ?_)
      have hq2 : q = 2 := by have := Nat.le_of_dvd (by omega) hqd; have := hqp.two_le; omega
      subst hq2; decide
    · refine ⟨by omega, ?_⟩
      rw [show 3 - 1 = 2 from rfl, p2]
      refine orderOf_eq_of_pow_and_pow_div_prime (by omega) (by decide) (fun q hqp hqd => ?_)
      have hle4 : q ≤ 4 := Nat.le_of_dvd (by omega) hqd
      have hge2 := hqp.two_le
      have hqc : q = 2 ∨ q = 3 ∨ q = 4 := by omega
      rcases hqc with rfl | rfl | rfl
      · decide
      · norm_num at hqd
      · norm_num at hqp
  · obtain ⟨n, hgt, _, hord⟩ := hunb (max M 5) (Nat.le_max_right M 5)
    have hMn : M < n := lt_of_le_of_lt (Nat.le_max_left M 5) hgt
    exact ⟨n, ⟨by omega, hord⟩, hMn⟩
