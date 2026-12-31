import OMAReductions.R_oeis_a072868_R1_H1_R1_H2_R1

-- Reduction oeis-a072868.R1.H1.R1.H2.R1.H2.R1 of step oeis-a072868.R1.H1.R1.H2.R1.H2
-- Credit: @PythonProgrammer77

namespace OMA.R_oeis_a072868_R1_H1_R1_H2_R1_H2_R1

/- For d dividing n, σ(d)/d ≤ σ(n)/n by embedding the divisor set.
When 3 divides k, the square condition gives 9 dividing k and therefore
σ(k)/k ≥ 13/9. If a > 1, the complementary upper bound is 11/7,
excluding multiples of 45 and 63, hence a = 2 and a = 3. Once a ≥ 4,
the lower bound forces σ(s²)/s² ≤ 36/31, strictly below 57/49.
The separate case a = 1 uses 441 instead of 63 since its upper bound
on σ(k)/k is only 5/3. -/
open ArithmeticFunction

/-- Abundancy can only increase on passing to a multiple. Scale each divisor
of d by n/d to get distinct divisors of n. -/
theorem scale {d n : ℕ} (hn : 0 < n) (h : d ∣ n) :
    sigma 1 d * n ≤ sigma 1 n * d := by
  obtain ⟨c, rfl⟩ := h
  have hc : 0 < c := Nat.pos_of_mul_pos_left hn
  have hs : (d.divisors.image (fun x => x * c)) ⊆ (d * c).divisors := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors hx) (dvd_refl c), hn.ne'⟩
  have hb : sigma 1 d * c ≤ sigma 1 (d * c) := by
    rw [sigma_one_apply, sigma_one_apply, Finset.sum_mul]
    have hh := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x : ℕ => x) hs
      (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_image (fun x _ y _ he => Nat.eq_of_mul_eq_mul_right hc he)] at hh
    exact hh
  rw [show sigma 1 d * (d * c) = sigma 1 d * c * d by ring]
  exact Nat.mul_le_mul_right d hb

theorem divisorCheck : sigma 1 9 = 13 ∧ sigma 1 45 = 78 ∧ sigma 1 63 = 104 ∧
    sigma 1 25 = 31 ∧ sigma 1 49 = 57 := by
  simp only [sigma_one_apply]
  decide

theorem powSum (a : ℕ) : sigma 1 (2 ^ a) + 1 = 2 * 2 ^ a := by
  rw [sigma_one_apply_prime_pow Nat.prime_two, mul_comm, ← pow_succ]
  exact OMA.R_oeis_a072868_R1.geom_two a

theorem even_exp {a : ℕ} (h : ¬3 ∣ sigma 1 (2 ^ a)) : Even a := by
  rcases Nat.even_or_odd a with he | ⟨m, hm⟩
  · exact he
  exfalso
  apply h
  have hh := powSum a
  have he : 2 * 2 ^ a % 3 = 1 := by
    rw [hm, pow_succ, pow_mul, Nat.mul_mod, Nat.mul_mod ((2 ^ 2) ^ m) 2, Nat.pow_mod]
    simp
  omega

/-- If 3 does not divide the odd square k, its exponent parameter is even. -/
def H1 : Prop :=
  ∀ k a s : ℕ, 300 < k → Odd k → IsSquare k → ¬3 ∣ k → Even a → 2 ≤ a → Odd s →
    k = sigma 1 (2 ^ a) * sigma 1 (s ^ 2) → sigma 1 k ≠ k + 2 ^ a * s ^ 2

/-- When 3 divides k and a > 1, both k and s have restricted prime support. -/
def H2 : Prop :=
  ∀ k a s : ℕ, 300 < k → Odd k → IsSquare k → 9 ∣ k → ¬5 ∣ k → ¬7 ∣ k →
    4 ≤ a → Odd s → ¬3 ∣ s → ¬5 ∣ s → ¬7 ∣ s →
    k = sigma 1 (2 ^ a) * sigma 1 (s ^ 2) → sigma 1 k ≠ k + 2 ^ a * s ^ 2

/-- For a = 1 we can eliminate k entirely. -/
def H3 : Prop :=
  ∀ s : ℕ, Odd s → 100 < sigma 1 (s ^ 2) → 3 ∣ sigma 1 (s ^ 2) →
    IsSquare (3 * sigma 1 (s ^ 2)) → ¬5 ∣ sigma 1 (s ^ 2) → ¬7 ∣ sigma 1 (s ^ 2) →
    2 * sigma 1 (s ^ 2) ≤ 3 * s ^ 2 →
    sigma 1 (3 * sigma 1 (s ^ 2)) ≠ 3 * sigma 1 (s ^ 2) + 2 * s ^ 2

theorem main : H1 → H2 → H3 → OMA.R_oeis_a072868_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 k a s hk _ ok ha os hm he
  have sk : 0 < k := by omega
  have ss : 0 < s ^ 2 := pow_pos (Nat.pos_of_ne_zero (fun h => Nat.not_odd_zero (h ▸ os))) _
  have hpos : 0 < 2 ^ a * s ^ 2 := by positivity
  have sum : sigma 1 k = k + 2 ^ a * s ^ 2 := by omega
  have o : Odd (sigma 1 k) := by
    rw [sum]
    exact ok.add_even ((even_two.pow_of_ne_zero (by omega : a ≠ 0)).mul_right _)
  have sq := OMA.R_oeis_a072868_R1_H1_R1.isSquare_of_odd_sigma k ok o
  have prod : k = sigma 1 (2 ^ a) * sigma 1 (s ^ 2) := by
    rw [← he]
    exact isMultiplicative_sigma.map_mul_of_coprime
      (Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr os.pow))
  have key : k + sigma 1 (s ^ 2) = 2 * 2 ^ a * sigma 1 (s ^ 2) := by
    rw [prod, ← add_one_mul, powSum]
  by_cases h : 3 ∣ k
  · have hd : 9 ∣ k := by
      obtain ⟨x, hx⟩ := sq
      rw [hx] at h ⊢
      have hx3 := (Nat.prime_three.dvd_mul.mp h).elim id id
      exact Nat.mul_dvd_mul hx3 hx3
    obtain ⟨e9, e45, e63, e25, e49⟩ := divisorCheck
    have bound := scale sk hd
    rw [e9] at bound
    have low := scale ss (one_dvd _)
    rw [show sigma 1 1 = 1 by rw [sigma_one_apply]; decide, one_mul, mul_one] at low
    by_cases ha1 : a = 1
    · rw [ha1] at sum key
      norm_num at sum key
      have hk3 : k = 3 * sigma 1 (s ^ 2) := by omega
      have hn5 : ¬5 ∣ sigma 1 (s ^ 2) := by
        intro hs5
        have hk5 : 5 ∣ k := hk3 ▸ dvd_mul_of_dvd_right hs5 _
        have hz := scale sk (show 45 ∣ k from
          (show Nat.Coprime 9 5 by decide).mul_dvd_of_dvd_of_dvd hd hk5)
        rw [e45] at hz
        omega
      have hn7 : ¬7 ∣ sigma 1 (s ^ 2) := by
        intro hs7
        have hk7 : 7 ∣ k := hk3 ▸ dvd_mul_of_dvd_right hs7 _
        have hk49 : 49 ∣ k := by
          obtain ⟨x, hx⟩ := sq
          rw [hx] at hk7 ⊢
          have hx7 := ((show Nat.Prime 7 by decide).dvd_mul.mp hk7).elim id id
          exact Nat.mul_dvd_mul hx7 hx7
        have hz := scale sk (show 441 ∣ k from
          (show Nat.Coprime 9 49 by decide).mul_dvd_of_dvd_of_dvd hd hk49)
        have hz' : sigma 1 441 = 741 := by
          change sigma 1 (9 * 49) = _
          rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 9 49), e9, e49]
          decide
        rw [hz'] at hz
        omega
      rw [hk3] at sum sq bound
      exact h3 s os (by omega) (by omega) sq hn5 hn7 (by omega) sum
    have ha2 : 2 ≤ a := by omega
    have ht : 4 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < 2) ha2
    have mid : 7 * (2 ^ a * s ^ 2) ≤ 4 * k := by
      nlinarith only [key, Nat.mul_le_mul_left (2 ^ a) low, Nat.mul_le_mul_right (sigma 1 (s ^ 2)) ht]
    have h5 : ¬5 ∣ k := by
      intro hk5
      have hz := scale sk (show 45 ∣ k from
        (show Nat.Coprime 9 5 by decide).mul_dvd_of_dvd_of_dvd hd hk5)
      rw [e45] at hz
      omega
    have h7 : ¬7 ∣ k := by
      intro hk7
      have hz := scale sk (show 63 ∣ k from
        (show Nat.Coprime 9 7 by decide).mul_dvd_of_dvd_of_dvd hd hk7)
      rw [e63] at hz
      omega
    have hp : sigma 1 (2 ^ a) ∣ k := prod ▸ dvd_mul_right _ _
    have ha4 : 4 ≤ a := by
      have ht' := powSum a
      by_contra! ha'
      have : a = 2 ∨ a = 3 := by omega
      rcases this with h | h
      · rw [h] at ht' hp
        norm_num at ht'
        exact h7 ((show sigma 1 (2 ^ 2) = 7 by norm_num; omega) ▸ hp)
      · rw [h] at ht' hp
        norm_num at ht'
        have hh : sigma 1 (2 ^ 3) = 15 := by norm_num; omega
        rw [hh] at hp
        exact h5 (dvd_trans (by decide : 5 ∣ 15) hp)
    have ht16 : 16 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < 2) ha4
    have upper : 31 * sigma 1 (s ^ 2) ≤ 36 * s ^ 2 := by
      apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2 ^ a)
      nlinarith only [key, sum, bound, Nat.mul_le_mul_right (sigma 1 (s ^ 2)) ht16]
    have ns3 : ¬3 ∣ s := by
      intro h3
      have hz := scale ss (show 9 ∣ s ^ 2 from pow_dvd_pow_of_dvd h3 2)
      rw [e9] at hz
      omega
    have ns5 : ¬5 ∣ s := by
      intro hs5
      have hz := scale ss (show 25 ∣ s ^ 2 from pow_dvd_pow_of_dvd hs5 2)
      rw [e25] at hz
      omega
    have ns7 : ¬7 ∣ s := by
      intro hs7
      have hz := scale ss (show 49 ∣ s ^ 2 from pow_dvd_pow_of_dvd hs7 2)
      rw [e49] at hz
      omega
    exact h2 k a s hk ok sq hd h5 h7 ha4 os ns3 ns5 ns7 prod sum
  · have ev := even_exp (a := a) (fun e => h (prod ▸ dvd_mul_of_dvd_left e _))
    have hae : 2 ≤ a := by obtain ⟨m, hm'⟩ := ev; omega
    exact h1 k a s hk ok sq h ev hae os prod sum

end OMA.R_oeis_a072868_R1_H1_R1_H2_R1_H2_R1
