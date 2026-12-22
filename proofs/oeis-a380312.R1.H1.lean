import OMAReductions.R_oeis_a380312_R1

open OMA.S_oeis_a380312

private lemma f_of_prime {p q : ℕ} (hq : q.Prime) (heq : 2 * p - 1 = q) : f p = q := by
  unfold f
  rw [heq, hq.primeFactors, Finset.sup_singleton, id]

private lemma f_of_two_primes {p q₁ q₂ : ℕ} (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hle : q₁ ≤ q₂) (heq : 2 * p - 1 = q₁ * q₂) : f p = q₂ := by
  unfold f
  have hpf : (q₁ * q₂).primeFactors = {q₁, q₂} := by
    ext r
    rw [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hr, hd, _⟩
      rcases hr.dvd_mul.mp hd with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr hq₁).mp h)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr hq₂).mp h)
    · rintro (hr | hr) <;> subst r
      · exact ⟨hq₁, dvd_mul_right q₁ q₂, by have := hq₁.pos; have := hq₂.pos; nlinarith⟩
      · exact ⟨hq₂, dvd_mul_left q₂ q₁, by have := hq₁.pos; have := hq₂.pos; nlinarith⟩
  rw [heq, hpf, Finset.sup_insert, Finset.sup_singleton]
  exact max_eq_right hle

private lemma f2 : f 2 = 3 := f_of_prime (by norm_num) (by omega)
private lemma f3 : f 3 = 5 := f_of_prime (by norm_num) (by omega)
private lemma f5 : f 5 = 3 := by
  unfold f
  have hpf : (2 * 5 - 1).primeFactors = {3} := by
    rw [show 2 * 5 - 1 = 3 ^ 2 from rfl, Nat.primeFactors_pow_succ 3 1, (by norm_num : Nat.Prime 3).primeFactors]
  rw [hpf, Finset.sup_singleton, id]
private lemma f7 : f 7 = 13 := f_of_prime (by norm_num) (by omega)
private lemma f11 : f 11 = 7 := f_of_two_primes (q₁ := 3) (q₂ := 7) (by norm_num) (by norm_num) (by omega) (by omega)
private lemma f13 : f 13 = 5 := f_of_two_primes (q₁ := 5) (q₂ := 5) (by norm_num) (by norm_num) (by omega) (by omega)
private lemma f17 : f 17 = 11 := f_of_two_primes (q₁ := 3) (q₂ := 11) (by norm_num) (by norm_num) (by omega) (by omega)

private lemma f19 : f 19 = 37 := f_of_prime (by norm_num) (by omega)
private lemma f37 : f 37 = 73 := f_of_prime (by norm_num) (by omega)
private lemma f73 : f 73 = 29 := f_of_two_primes (q₁ := 5) (q₂ := 29) (by norm_num) (by norm_num) (by omega) (by omega)
private lemma f29 : f 29 = 19 := f_of_two_primes (q₁ := 3) (q₂ := 19) (by norm_num) (by norm_num) (by omega) (by omega)

private lemma avoid3_of_cycle4 {x : ℕ} (hper : f^[4] x = x)
    (h0 : x ≠ 3) (h1 : f x ≠ 3) (h2 : f (f x) ≠ 3) (h3 : f (f (f x)) ≠ 3) :
    ∀ k : ℕ, f^[k] x ≠ 3 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < 4
    · have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hc with rfl | rfl | rfl | rfl
      · exact h0
      · exact h1
      · simpa [Function.iterate_succ_apply'] using h2
      · simpa [Function.iterate_succ_apply'] using h3
    · have hsub : k - 4 < k := by omega
      have heq : (k - 4) + 4 = k := by omega
      rw [← heq, Function.iterate_add_apply, hper]
      exact ih (k - 4) hsub

theorem OMA.solution : OMA.R_oeis_a380312_R1.H1 := by
  have hs19 : 19 ∈ S := ⟨by norm_num, avoid3_of_cycle4
    (by simp [Function.iterate_succ_apply, f19, f37, f73, f29])
    (by omega) (by rw [f19]; omega) (by rw [f19, f37]; omega) (by rw [f19, f37, f73]; omega)⟩
  have hs37 : 37 ∈ S := ⟨by norm_num, avoid3_of_cycle4
    (by simp [Function.iterate_succ_apply, f37, f73, f29, f19])
    (by omega) (by rw [f37]; omega) (by rw [f37, f73]; omega) (by rw [f37, f73, f29]; omega)⟩
  have hs73 : 73 ∈ S := ⟨by norm_num, avoid3_of_cycle4
    (by simp [Function.iterate_succ_apply, f73, f29, f19, f37])
    (by omega) (by rw [f73]; omega) (by rw [f73, f29]; omega) (by rw [f73, f29, f19]; omega)⟩
  have hs29 : 29 ∈ S := ⟨by norm_num, avoid3_of_cycle4
    (by simp [Function.iterate_succ_apply, f29, f19, f37, f73])
    (by omega) (by rw [f29]; omega) (by rw [f29, f19]; omega) (by rw [f29, f19, f37]; omega)⟩
  have ha1 : a 1 = 19 := by
    unfold a
    change Nat.nth (fun p => p ∈ S) 0 = 19
    rw [Nat.nth_zero]
    refine le_antisymm (Nat.sInf_le hs19) (le_csInf ⟨19, hs19⟩ (fun p ⟨hp, havoid⟩ => ?_))
    by_contra hlt
    have hge2 := hp.two_le
    have hc : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨
        p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 ∨ p = 16 ∨ p = 17 ∨ p = 18 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact havoid 1 (by simp [f2])
    · exact havoid 0 rfl
    · norm_num at hp
    · exact havoid 1 (by simp [f5])
    · norm_num at hp
    · exact havoid 3 (by simp [Function.iterate_succ_apply, f7, f13, f5])
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact havoid 4 (by simp [Function.iterate_succ_apply, f11, f7, f13, f5])
    · norm_num at hp
    · exact havoid 2 (by simp [Function.iterate_succ_apply, f13, f5])
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact havoid 5 (by simp [Function.iterate_succ_apply, f17, f11, f7, f13, f5])
    · norm_num at hp
  refine ⟨⟨hs19, hs29, hs37, hs73⟩, ha1, ?_⟩
  rintro ⟨k, heq⟩
  refine ⟨k, ?_⟩
  rw [Asymptotics.isEquivalent_iff_exists_eq_mul] at heq ⊢
  obtain ⟨φ, hφ_tend, hφ_ev⟩ := heq
  refine ⟨fun n => φ (n - 5), ?_, ?_⟩
  · have hcomp : (fun n : ℕ => φ ((n + 5) - 5)) = φ := by funext n; simp
    rw [← Filter.tendsto_add_atTop_iff_nat 5, hcomp]
    exact hφ_tend
  · rw [Filter.EventuallyEq, Filter.eventually_atTop] at hφ_ev ⊢
    obtain ⟨N, hN⟩ := hφ_ev
    refine ⟨N + 5, fun n hn => ?_⟩
    have h := hN (n - 5) (by omega)
    have hsub : n - 5 + 5 = n := by omega
    have hsubR : ((n - 5 : ℕ) : ℝ) + 5 = (n : ℝ) := by exact_mod_cast hsub
    simpa [hsub, hsubR] using h
