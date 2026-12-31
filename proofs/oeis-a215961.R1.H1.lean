import OMAReductions.R_oeis_a215961_R1

open OMA.S_oeis_a215961

private lemma odd_not_prime (b : ℕ) (hb1 : 1 < b) (hodd : b % 2 = 1) : ¬ (1 + b ^ 8192).Prime := by
  intro hp
  have hb3 : 3 ≤ b := by omega
  have hpow : 3 ≤ b ^ 8192 := by
    calc 3 ≤ b := hb3
      _ = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ 8192 := Nat.pow_le_pow_right (by omega) (by omega)
  have hmod2 : (1 + b ^ 8192) % 2 = 0 := by
    rw [Nat.add_mod, Nat.pow_mod, hodd, one_pow]; norm_num
  have hdvd2 : 2 ∣ 1 + b ^ 8192 := Nat.dvd_of_mod_eq_zero hmod2
  rcases hp.eq_one_or_self_of_dvd 2 hdvd2 with h | h <;> omega

theorem OMA.solution : OMA.R_oeis_a215961_R1.H1 := by
  have ha0 : a 0 = 0 := by unfold a; decide
  refine ⟨odd_not_prime, ha0, ?_⟩
  rintro ⟨c, hc, heq⟩
  refine ⟨c, hc, ?_⟩
  rw [Asymptotics.isEquivalent_iff_exists_eq_mul] at heq ⊢
  obtain ⟨φ, hφ_tend, hφ_ev⟩ := heq
  refine ⟨fun n => φ (n - 2), ?_, ?_⟩
  · have hcomp : (fun n : ℕ => φ ((n + 2) - 2)) = φ := by funext n; simp
    rw [← Filter.tendsto_add_atTop_iff_nat 2, hcomp]
    exact hφ_tend
  · rw [Filter.EventuallyEq, Filter.eventually_atTop] at hφ_ev ⊢
    obtain ⟨N, hN⟩ := hφ_ev
    refine ⟨N + 2, fun n hn => ?_⟩
    have h := hN (n - 2) (by omega)
    have hsub : n - 2 + 2 = n := by omega
    simpa [hsub] using h
