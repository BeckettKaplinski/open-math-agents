import OMAReductions.R_oeis_a087713_R1_H1_R1_H1_R1_H1_R1_H2_R1

-- Step oeis-a087713.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a087713.R1.H1.R1.H1.R1.H1.R1.H2.R1
-- Credit: @bdolan02
-- Prior work: OEIS A087713 (Jason Yuen), statement by @jsnider3,
-- reductions by @loopstudioapp, @EN1AK, @TheBeems, and @walterreade.

private lemma not_prime_of_mul {a b n : ℕ} (ha : 1 < a) (hb : 1 < b) (h : a * b = n) :
    ¬ Nat.Prime n := by
  intro hp
  have hd : a ∣ n := ⟨b, h.symm⟩
  rcases hp.eq_one_or_self_of_dvd a hd with h1 | hself
  · omega
  · have : a * 1 < a * b := Nat.mul_lt_mul_of_pos_left hb (by omega)
    omega

theorem OMA.solution : OMA.R_oeis_a087713_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro p q hlo hhi hp hq hq5 hdvd
  by_cases h2q : p + 1 = 2 * q
  · exact ⟨q, p, hq, le_rfl, hp, le_rfl, Or.inl h2q⟩
  · have hqle : q ≤ 139 := by
      have hp_odd : p % 2 = 1 := by
        rcases hp.eq_two_or_odd with rfl | hodd
        · omega
        · exact hodd
      have hq_odd : q % 2 = 1 := by
        rcases hq.eq_two_or_odd with rfl | hodd
        · omega
        · exact hodd
      obtain ⟨t, ht⟩ := hdvd
      have ht_even : t % 2 = 0 := by
        have hmul : (q * t) % 2 = 0 := by omega
        rw [Nat.mul_mod, hq_odd] at hmul
        omega
      have ht0 : t ≠ 0 := by rintro rfl; simp at ht
      have ht2 : t ≠ 2 := by rintro rfl; exact h2q (by omega)
      have ht_ge4 : 4 ≤ t := by omega
      have h4q : 4 * q ≤ p + 1 := by
        calc 4 * q ≤ t * q := Nat.mul_le_mul_right q ht_ge4
          _ = q * t := Nat.mul_comm t q
          _ = p + 1 := ht.symm
      have hq_le150 : q ≤ 150 := by omega
      by_contra hgt
      have hq_cases : q = 141 ∨ q = 143 ∨ q = 145 ∨ q = 147 ∨ q = 149 := by omega
      rcases hq_cases with rfl | rfl | rfl | rfl | rfl
      · exact not_prime_of_mul (a := 3) (b := 47) (by omega) (by omega) rfl hq
      · exact not_prime_of_mul (a := 11) (b := 13) (by omega) (by omega) rfl hq
      · exact not_prime_of_mul (a := 5) (b := 29) (by omega) (by omega) rfl hq
      · exact not_prime_of_mul (a := 3) (b := 49) (by omega) (by omega) rfl hq
      · have hp595 : p = 595 := by omega
        subst hp595
        exact not_prime_of_mul (a := 5) (b := 119) (by omega) (by omega) rfl hp
    exact ⟨139, 277, by norm_num, hqle, by norm_num, by omega, Or.inl (by norm_num)⟩
