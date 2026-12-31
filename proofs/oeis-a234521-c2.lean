import OMAStatements.S_oeis_a234521_c2

open ArithmeticFunction OMA.S_oeis_a234521_c2

namespace RecordCheck

def possible (p : ℕ) : Bool :=
  p ≤ 3 || (p % 2 != 0 && p % 3 != 0)

/-- Search remaining cofactors up to b with no divisor in [2,p).
The current prime power t has divisor sum s, and a is the product
of the divisor sums for the completed prime powers. -/
def check : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => false
  | f+1, b, p, a, s, t =>
    if b < p then decide (a*s < 2976000)
    else if b < p*p ∧ a*s*(b+1) < 2976000 then true
    else (!possible p || check f (b/p) p a (s+t*p) (t*p)) &&
      check f b (p+1) (a*s) 1 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem certificate : check 900 718199 2 1 1 1 = true := by decide +kernel

lemma possible_prime {p : ℕ} (hp : p.Prime) : possible p = true := by
  by_cases h : p ≤ 3
  · simp [possible, h]
  have h2 : p % 2 ≠ 0 := fun he => by
    have := hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero he)
    omega
  have h3 : p % 3 ≠ 0 := fun he => by
    have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero he)
    omega
  simp [possible, h3]
  omega

lemma step {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p^(e+1)) = sigma 1 (p^e) + p^e*p := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
    Finset.sum_range_succ, pow_succ]

lemma split_off {p n e : ℕ} (he : e = 0 ∨ p.Prime) (hd : ¬ p ∣ n) :
    sigma 1 (p^e*n) = sigma 1 (p^e) * sigma 1 n := by
  apply isMultiplicative_sigma.map_mul_of_coprime
  rcases he with rfl | hp
  · simp
  exact (hp.coprime_iff_not_dvd.mpr hd).pow_left e

lemma small {p n e : ℕ} (he : e = 0 ∨ p.Prime) (hn : n.Prime) :
    sigma 1 (p^e*n) ≤ sigma 1 (p^e) * (n+1) := by
  by_cases h : p = n
  · subst p
    rw [← pow_succ, step hn, Nat.mul_add, Nat.mul_one, Nat.add_comm]
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul_right
    rw [sigma_one_apply_prime_pow hn, Finset.sum_range_succ]
    omega
  have hd : ¬ p ∣ n ∨ e = 0 := by
    rcases he with hz | hp
    · exact Or.inr hz
    exact Or.inl fun d => (hn.eq_one_or_self_of_dvd p d).elim hp.ne_one h
  have hs : sigma 1 n = n+1 := by
    simpa [Nat.add_comm] using step hn 0
  rcases hd with hd | rfl
  · rw [split_off he hd, hs]
  simp [hs]

set_option maxHeartbeats 1000000 in
theorem sound (f b p a e n : ℕ) (hp : 2 ≤ p) (he : e = 0 ∨ p.Prime)
    (hn : 0 < n) (hb : n ≤ b) (hr : ∀ d : ℕ, 2 ≤ d → d ∣ n → p ≤ d)
    (hc : check f b p a (sigma 1 (p^e)) (p^e) = true) :
    a * sigma 1 (p^e*n) < 2976000 := by
  induction f generalizing b p a e n with
  | zero => simp [check] at hc
  | succ f ih =>
    rw [check] at hc
    have hmin (h : n ≠ 1) : p ≤ n.minFac :=
      hr _ (Nat.minFac_prime h).two_le n.minFac_dvd
    split at hc
    · have : n = 1 := by
        by_contra h
        have := (hmin h).trans (Nat.minFac_le hn)
        omega
      rw [this, mul_one]
      exact of_decide_eq_true hc
    split at hc
    · rename_i h
      apply lt_of_le_of_lt _ h.2
      rw [Nat.mul_assoc]
      apply Nat.mul_le_mul_left
      by_cases h1 : n = 1
      · rw [h1, mul_one]
        exact Nat.le_mul_of_pos_right _ (by omega)
      have hpr : n.Prime := by
        by_contra hnp
        have hsq := Nat.minFac_sq_le_self hn hnp
        rw [sq] at hsq
        exact (Nat.not_lt_of_ge ((Nat.mul_le_mul (hmin h1) (hmin h1)).trans
          (hsq.trans hb))) h.1
      exact (small he hpr).trans (Nat.mul_le_mul_left _ (by omega))
    obtain ⟨hdiv, hnext⟩ := Bool.and_eq_true_iff.mp hc
    by_cases hd : p ∣ n
    · have hne : n ≠ 1 := by have := Nat.le_of_dvd hn hd; omega
      have hpr : p.Prime := by
        have eq := le_antisymm (hmin hne) (Nat.minFac_le_of_dvd hp hd)
        rw [eq]
        exact Nat.minFac_prime hne
      rw [possible_prime hpr] at hdiv
      obtain ⟨m, rfl⟩ := hd
      rw [← mul_assoc, ← pow_succ]
      apply ih (b/p) p a (e+1) m hp (Or.inr hpr) (Nat.pos_of_mul_pos_left hn)
      · rw [Nat.le_div_iff_mul_le (by omega), mul_comm]
        exact hb
      · exact fun d h d1 => hr d h (dvd_mul_of_dvd_right d1 p)
      · rw [step hpr, pow_succ]
        exact hdiv
    · rw [split_off he hd, ← mul_assoc]
      have hrough : ∀ d : ℕ, 2 ≤ d → d ∣ n → p+1 ≤ d := by
        intro d h d1
        have := hr d h d1
        have : p ≠ d := by rintro rfl; contradiction
        omega
      simpa using ih b (p+1) (a*sigma 1 (p^e)) 0 n (by omega) (Or.inl rfl)
        hn hb hrough (by simpa using hnext)

lemma bound (f b : ℕ) (hc : check f b 2 1 1 1 = true) (n : ℕ)
    (hn : 1 ≤ n) (hb : n ≤ b) : sigma 1 n < 2976000 := by
  simpa only [pow_zero, one_mul] using sound f b 2 1 0 n (by decide)
    (Or.inl rfl) hn hb (fun _ h _ => h) (by rw [pow_zero, sigma_one]; exact hc)

lemma factor (n v p e m w : ℕ) (hp : p.Prime) (hc : Nat.Coprime (p^e) m)
    (hn : n = p^e*m) (hv : (∑ i ∈ Finset.range (e+1), p^i) * w = v)
    (hm : sigma 1 m = w) : sigma 1 n = v := by
  rw [hn, isMultiplicative_sigma.map_mul_of_coprime hc, sigma_one_apply_prime_pow hp, hm, hv]

lemma value718200 : sigma 1 718200 = 2976000 := by
  refine factor 718200 2976000 2 3 89775 198400 (by decide) (by decide) (by decide)
    (by norm_num [Finset.sum_range_succ]) ?_
  refine factor 89775 198400 3 3 3325 4960 (by decide) (by decide) (by decide)
    (by norm_num [Finset.sum_range_succ]) ?_
  refine factor 3325 4960 5 2 133 160 (by decide) (by decide) (by decide)
    (by norm_num [Finset.sum_range_succ]) ?_
  refine factor 133 160 7 1 19 20 (by decide) (by decide) (by decide)
    (by norm_num [Finset.sum_range_succ]) ?_
  refine factor 19 20 19 1 1 1 (by decide) (by decide) (by decide)
    (by norm_num [Finset.sum_range_succ]) ?_
  exact sigma_one 1

lemma value720720 : sigma 1 720720 = 3249792 := by
  refine factor 720720 3249792 2 4 45045 104832 (by decide) (by decide) (by decide)
    (by norm_num [Finset.sum_range_succ]) ?_
  refine factor 45045 104832 3 2 5005 8064 (by decide) (by decide) (by decide)
    (by norm_num [Finset.sum_range_succ]) ?_
  refine factor 5005 8064 5 1 1001 1344 (by decide) (by decide) (by decide)
    (by norm_num [Finset.sum_range_succ]) ?_
  refine factor 1001 1344 7 1 143 168 (by decide) (by decide) (by decide)
    (by norm_num [Finset.sum_range_succ]) ?_
  refine factor 143 168 11 1 13 14 (by decide) (by decide) (by decide)
    (by norm_num [Finset.sum_range_succ]) ?_
  refine factor 13 14 13 1 1 1 (by decide) (by decide) (by decide)
    (by norm_num [Finset.sum_range_succ]) ?_
  exact sigma_one 1

lemma compareRoots (n m a b u v : ℕ) (z : ℝ)
    (hn : sigma 1 n = a) (hm : sigma 1 m = b)
    (hz : 0 < z) (hu : (u : ℝ)*z = 1/(n : ℝ)) (hv : (v : ℝ)*z = 1/(m : ℝ))
    (h : a^u < b^v) : k n < k m := by
  have hr : (a : ℝ)^u < (b : ℝ)^v := by exact_mod_cast h
  unfold k
  rw [hn, hm, ← hu, ← hv, Real.rpow_natCast_mul (Nat.cast_nonneg a),
    Real.rpow_natCast_mul (Nat.cast_nonneg b)]
  exact Real.rpow_lt_rpow (pow_nonneg (Nat.cast_nonneg a) u) hr hz

lemma score : k 718200 < k 720720 :=
  compareRoots 718200 720720 2976000 3249792 286 285 (1/205405200)
    value718200 value720720 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

end RecordCheck

open RecordCheck

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a234521_c2.main) := by
  intro claim
  have ha : HighlyAbundant 718200 := by
    refine ⟨by decide, ?_⟩
    intro m hm hlt
    rw [value718200]
    exact bound 900 718199 certificate m hm (by omega)
  exact (by decide : ¬ 720720 < 718200) ((claim 718200 (by decide) ha).2 720720 (by decide) score)
