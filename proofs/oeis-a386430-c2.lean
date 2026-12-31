import OMAStatements.S_oeis_a386430_c2

open ArithmeticFunction OMA.S_oeis_a386430_c2

/-!
取 k = (3 · 5 · 13 · 29 · 37)² · 61。
σ(k) 的奇素因子中，7、31、67 分别来自 5、29、61 的后继素数，
其余的 3、13、61 在 k 与 σ(k) 中的指数分别为 2、2、1。
-/

private theorem sigma_value : sigma 1 2670536398725 = 5603509051686 := by
  rw [show 2670536398725 = 3^2 * 5^2 * 13^2 * 29^2 * 37^2 * 61^1 by decide]
  iterate 5 rw [isMultiplicative_sigma.map_mul_of_coprime]
  · rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
        sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
        sigma_one_apply_prime_pow (by decide : Nat.Prime 13),
        sigma_one_apply_prime_pow (by decide : Nat.Prime 29),
        sigma_one_apply_prime_pow (by decide : Nat.Prime 37),
        sigma_one_apply_prime_pow (by decide : Nat.Prime 61)]
    norm_num [Finset.sum_range_succ]
  all_goals decide

private theorem shifted_dvd {n a b : ℕ} (hn : n ≠ 0) (ha : a.Prime) (hd : a ∣ n)
    (hab : a < b) (hb : b.Prime) (gap : ∀ r : ℕ, a < r → r < b → ¬ r.Prime) :
    b ∣ A003961 n := by
  have hnext : nextPrime a = b := by
    have hm : b ∈ {q : ℕ | a < q ∧ q.Prime} := ⟨hab, hb⟩
    refine le_antisymm (Nat.sInf_le hm) (le_of_not_gt ?_)
    intro h
    have hmin : a < nextPrime a ∧ (nextPrime a).Prime :=
      Nat.sInf_mem (Set.nonempty_of_mem hm)
    exact gap _ hmin.1 h hmin.2
  have hs : a ∈ n.factorization.support := by
    rw [Nat.support_factorization, Nat.mem_primeFactors]
    exact ⟨ha, hd, hn⟩
  have hpow : b ∣ nextPrime a ^ n.factorization a := by
    rw [hnext]
    exact dvd_pow_self b (Finsupp.mem_support_iff.mp hs)
  exact hpow.trans (Finset.dvd_prod_of_mem (fun p => nextPrime p ^ n.factorization p) hs)

private theorem exact_exponent {p n : ℕ} (hp : p.Prime) (e : ℕ) (hn : n ≠ 0)
    (hd : p ^ e ∣ n) (hnd : ¬ p ^ (e + 1) ∣ n) : n.factorization p = e := by
  refine le_antisymm ?_ ((hp.pow_dvd_iff_le_factorization hn).mp hd)
  apply Nat.le_of_lt_succ
  exact lt_of_not_ge (mt (hp.pow_dvd_iff_le_factorization hn).mpr hnd)

private theorem witness_mem : InA386430 2670536398725 := by
  refine ⟨⟨1335268199362, by decide⟩, ?_⟩
  intro p hp hodd hd hshift
  rw [sigma_value] at hd ⊢
  rw [show 5603509051686 = 2 * 3 * 3 * 7 * 13 * 13 * 31 * 31 * 61 * 67 * 67 by decide] at hd
  simp only [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp Nat.prime_two,
    Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13),
    Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 31),
    Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 61),
    Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 67)] at hd
  have cases_p : p = 3 ∨ p = 7 ∨ p = 13 ∨ p = 31 ∨ p = 61 ∨ p = 67 := by tauto
  rcases cases_p with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (exact_exponent hp 2 (by decide) (by decide) (by decide)).trans
      (exact_exponent hp 2 (by decide) (by decide) (by decide)).symm
  · exfalso
    apply hshift
    apply shifted_dvd (a := 5) (by decide) (by decide) (by decide) (by decide) hp
    intro r h₁ h₂
    interval_cases r
    norm_num
  · exact (exact_exponent hp 2 (by decide) (by decide) (by decide)).trans
      (exact_exponent hp 2 (by decide) (by decide) (by decide)).symm
  · exfalso
    apply hshift
    apply shifted_dvd (a := 29) (by decide) (by decide) (by decide) (by decide) hp
    intro r h₁ h₂
    interval_cases r
    norm_num
  · exact (exact_exponent hp 1 (by decide) (by decide) (by decide)).trans
      (exact_exponent hp 1 (by decide) (by decide) (by decide)).symm
  · exfalso
    apply hshift
    apply shifted_dvd (a := 61) (by decide) (by decide) (by decide) (by decide) hp
    intro r h₁ h₂
    interval_cases r <;> norm_num

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a386430_c2.main) := by
  intro h
  have hd := h 2670536398725 witness_mem (by decide) (by rw [sigma_value]; decide)
  rw [sigma_value] at hd
  exact (by decide : ¬ 4 ∣ 5603509051686) hd
