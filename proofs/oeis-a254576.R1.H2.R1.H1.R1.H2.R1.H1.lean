import OMAReductions.R_oeis_a254576_R1_H2_R1_H1_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a254576_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro p c hp300 hp hc _ h3 hgcd heq
  have hp2 : 2 ≤ p := hp.two_le
  have hp_ne2 : p ≠ 2 := by
    intro h2; subst h2; simp at hgcd
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h2 | hodd
    · exact absurd h2 hp_ne2
    · exact hodd
  set m := p - 2 with hm_def
  have hm_ge3 : 3 ≤ m := by omega
  have hm_le : m ≤ 298 := by omega
  have hm_odd : m % 2 = 1 := by omega
  have h4phi : 4 * Nat.totient m ≤ m + 1 := by
    have h1 : 4 * Nat.totient m ≤ c * Nat.totient m := Nat.mul_le_mul_right _ hc
    have h2 : m + 1 = p - 1 := by omega
    linarith [mul_comm (Nat.totient m) c]
  -- Every prime factor of m is odd, hence ≥ 3.
  have hpf_ge3 : ∀ q ∈ m.primeFactors, 3 ≤ q := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    have hq2 : q ≠ 2 := by
      intro h; subst h; omega
    have := hqp.two_le
    omega
  -- m.primeFactors.card ≤ 3 (since otherwise ∏ q ∈ m.primeFactors, q ≥ 3 * 5 * 5 * 11 > 298).
  have hcard : m.primeFactors.card ≤ 3 := by
    by_contra hgt
    push_neg at hgt
    have hprod_le : ∏ q ∈ m.primeFactors, q ≤ m :=
      Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd m)
    -- At most three elements of m.primeFactors can lie in {3, 5, 7}, so there is q ≥ 11.
    have hdiff : (m.primeFactors \ ({3, 5, 7} : Finset ℕ)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : m.primeFactors ⊆ ({3, 5, 7} : Finset ℕ) := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have := Finset.card_le_card hsub
      have h3c : ({3, 5, 7} : Finset ℕ).card ≤ 3 := by decide
      omega
    obtain ⟨q, hq_mem⟩ := hdiff
    have hq_pf : q ∈ m.primeFactors := (Finset.mem_sdiff.mp hq_mem).1
    have hq_not : q ∉ ({3, 5, 7} : Finset ℕ) := (Finset.mem_sdiff.mp hq_mem).2
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
    have hq11 : 11 ≤ q := by
      have h3q := hpf_ge3 q hq_pf
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq_not
      by_contra hlt
      push_neg at hlt
      interval_cases q <;> first | exact hq_not.1 rfl | exact hq_not.2.1 rfl | exact hq_not.2.2 rfl | (norm_num at hq_prime)
    -- In m.primeFactors.erase q (card ≥ 3), at most one element is 3, so at least 2 are ≥ 5.
    set S1 := m.primeFactors.erase q
    have hS1_card : 3 ≤ S1.card := by
      rw [Finset.card_erase_of_mem hq_pf]; omega
    have hS1_ge3 : ∀ r ∈ S1, 3 ≤ r := fun r hr => hpf_ge3 r (Finset.mem_of_mem_erase hr)
    set S2 := S1.erase 3
    have hS2_card : 2 ≤ S2.card := by
      have := Finset.card_erase_le (s := S1) (a := 3)
      by_cases h3in : 3 ∈ S1
      · rw [Finset.card_erase_of_mem h3in]; omega
      · show 2 ≤ (S1.erase 3).card
        rw [Finset.erase_eq_of_notMem h3in]; omega
    have hS2_ge5 : ∀ r ∈ S2, 5 ≤ r := by
      intro r hr
      have hr1 := Finset.mem_of_mem_erase hr
      have hr_ne3 := Finset.ne_of_mem_erase hr
      have hr_pf := Finset.mem_of_mem_erase hr1
      have hr_p := Nat.prime_of_mem_primeFactors hr_pf
      have := hpf_ge3 r hr_pf
      by_contra hlt; push_neg at hlt
      interval_cases r
      · exact hr_ne3 rfl
      · norm_num at hr_p
    have hprod_S2 : 5 ^ 2 ≤ ∏ r ∈ S2, r := by
      calc 5 ^ 2 ≤ 5 ^ S2.card := Nat.pow_le_pow_right (by norm_num) hS2_card
        _ = ∏ _r ∈ S2, 5 := by simp
        _ ≤ ∏ r ∈ S2, r := Finset.prod_le_prod' fun r hr => hS2_ge5 r hr
    have hprod_S1 : 3 * 5 ^ 2 ≤ ∏ r ∈ S1, r := by
      by_cases h3in : 3 ∈ S1
      · rw [← Finset.mul_prod_erase S1 (fun r => r) h3in]
        exact Nat.mul_le_mul_left 3 hprod_S2
      · have hS2_eq : S2 = S1 := Finset.erase_eq_of_notMem h3in
        rw [← hS2_eq]
        have h3_card : 3 ≤ S2.card := by rw [hS2_eq]; exact hS1_card
        calc 3 * 5 ^ 2 ≤ 5 ^ 3 := by norm_num
          _ ≤ 5 ^ S2.card := Nat.pow_le_pow_right (by norm_num) h3_card
          _ = ∏ _r ∈ S2, 5 := by simp
          _ ≤ ∏ r ∈ S2, r := Finset.prod_le_prod' fun r hr => hS2_ge5 r hr
    have hprod_all : 11 * (3 * 5 ^ 2) ≤ ∏ r ∈ m.primeFactors, r := by
      rw [← Finset.mul_prod_erase m.primeFactors (fun r => r) hq_pf]
      exact Nat.mul_le_mul hq11 hprod_S1
    omega
  -- Now use Nat.totient_eq_mul_prod_factors: φ(m) / m = ∏_{q ∈ m.primeFactors} (1 - 1/q) ≥ (2/3)^3 = 8/27.
  by_cases hm15 : m < 15
  · -- m ∈ {3, 9} since 3 ∣ m and m is odd.
    have : m = 3 ∨ m = 9 := by omega
    rcases this with hm3 | hm9
    · rw [hm3] at h4phi
      have : Nat.totient 3 = 2 := by decide
      omega
    · rw [hm9] at h4phi
      have : Nat.totient 9 = 6 := by decide
      omega
  · have hm_ge15 : 15 ≤ m := by omega
    have htot := Nat.totient_eq_mul_prod_factors m
    have htot_r : (Nat.totient m : ℝ) = (m : ℝ) * ∏ q ∈ m.primeFactors, (1 - (1 : ℝ) / (q : ℝ)) := by
      have h1 := congrArg (fun x : ℚ => (x : ℝ)) htot
      simpa [Rat.cast_prod] using h1
    have hprod_lb : ((2 : ℝ) / 3) ^ 3 ≤ ∏ q ∈ m.primeFactors, (1 - (1 : ℝ) / (q : ℝ)) := by
      have h1 : ((2 : ℝ) / 3) ^ 3 ≤ ((2 : ℝ) / 3) ^ m.primeFactors.card :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hcard
      refine h1.trans ?_
      rw [← Finset.prod_const]
      refine Finset.prod_le_prod (fun _ _ => by positivity) fun q hq => ?_
      have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpf_ge3 q hq
      have hdiv : (1 : ℝ) / (q : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hq3
      linarith
    have hphi_lb : (8 / 27 : ℝ) * (m : ℝ) ≤ (Nat.totient m : ℝ) := by
      rw [htot_r]
      calc (8 / 27 : ℝ) * (m : ℝ) = (m : ℝ) * ((2 : ℝ) / 3) ^ 3 := by ring
        _ ≤ (m : ℝ) * ∏ q ∈ m.primeFactors, (1 - (1 : ℝ) / (q : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod_lb (by positivity)
    have h4phi_r : 4 * (Nat.totient m : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast h4phi
    have hm15_r : (15 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge15
    linarith
