import OMAReductions.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_euclid_R2_H2_R1_H1_R1_H2_R1

-- Step PrimorialPrime.infinitely_many_primorial_primes.variants.composite_euclid.R2.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction PrimorialPrime.infinitely_many_primorial_primes.variants.composite_euclid.R2.H2.R1.H1.R1.H2.R1
-- Credit: @J3FaRR
-- H1 := ∀ n : ℕ, 150 < n → n ≤ 300 → n ≤ 300 → (EuclidNumbers.Euclid n).Composite → ∃ m : ℕ, n < m ∧ (EuclidNumbers.Euclid m).Composite

/-! One witness for every `n` in the range: `Euclid 302 = 1 + 2 · 3 · 5 ⋯ 1997` is divisible by
`13613`, so it is composite and `302 > n`. The product of the first `count Prime N` primes equals
the product of the primes below `N` (`prod_nth_prime`, a bijection by `Nat.nth`); there are 302
primes below 1998. Primality below `53 ^ 2` is decided by `σ m = m + 1`, with `σ` computed by
trial division over the primes up to 47 and proved equal to `ArithmeticFunction.sigma 1`, and the
kernel checks `(1 + ∏) % 13613 = 0`. Non-vacuous: 9001 divides Euclid 154. -/

namespace EuclidStep
open ArithmeticFunction

/-- Strip the prime `p` from `m` (with fuel); returns the cofactor and `σ (p ^ k)`. -/
def strip (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, m => (m, 1)
  | f + 1, m =>
    if m % p = 0 then ((strip p f (m / p)).1, 1 + p * (strip p f (m / p)).2)
    else (m, 1)

/-- `σ` by trial division over a list of primes. -/
def sg : List ℕ → ℕ → ℕ
  | [], m => if m = 1 then 1 else m + 1
  | p :: ps, m => (strip p 12 m).2 * sg ps (strip p 12 m).1

def P47 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

lemma P47_prime : ∀ p ∈ P47, p.Prime := by decide

lemma P47_cover : ∀ q, q < 53 → q.Prime → q ∈ P47 := by decide

lemma sigma_pow_succ {p : ℕ} (hp : p.Prime) (k : ℕ) :
    sigma 1 (p ^ (k + 1)) = 1 + p * sigma 1 (p ^ k) := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
    Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, pow_succ]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  have h := sigma_pow_succ hp 0
  simp only [zero_add, pow_one, pow_zero] at h
  rw [h, show sigma 1 1 = 1 from isMultiplicative_sigma.map_one]; ring

lemma strip_spec {p : ℕ} (hp : p.Prime) : ∀ (f m : ℕ), 0 < m → m < 2 ^ f →
    ∃ k, m = p ^ k * (strip p f m).1 ∧ (strip p f m).2 = sigma 1 (p ^ k) ∧
      ¬ p ∣ (strip p f m).1 ∧ 0 < (strip p f m).1
  | 0, m, hm, hlt => by simp at hlt; omega
  | f + 1, m, hm, hlt => by
    by_cases hd : m % p = 0
    · have hdvd : p ∣ m := Nat.dvd_of_mod_eq_zero hd
      have h2 := hp.two_le
      have hq : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm hdvd) hp.pos
      have hmeq : m = p * (m / p) := (Nat.mul_div_cancel' hdvd).symm
      have h3 : 2 * (m / p) ≤ m := by
        calc 2 * (m / p) ≤ p * (m / p) := Nat.mul_le_mul_right _ h2
          _ = m := Nat.mul_div_cancel' hdvd
      have hlt' : m / p < 2 ^ f := by rw [pow_succ] at hlt; omega
      obtain ⟨k, hk1, hk2, hk3, hk4⟩ := strip_spec hp f (m / p) hq hlt'
      simp only [strip, if_pos hd]
      generalize strip p f (m / p) = r at hk1 hk2 hk3 hk4 ⊢
      refine ⟨k + 1, ?_, ?_, hk3, hk4⟩
      · rw [hmeq, hk1]; ring
      · rw [hk2, sigma_pow_succ hp]
    · simp only [strip, if_neg hd]
      refine ⟨0, by simp, by simp, fun h => hd (Nat.mod_eq_zero_of_dvd h), hm⟩

lemma sg_spec : ∀ (L : List ℕ) (m : ℕ), (∀ p ∈ L, p.Prime) → 0 < m → m < 2809 →
    (∀ q, q.Prime → q ∣ m → q ∈ L ∨ 53 ≤ q) → sg L m = sigma 1 m
  | [], m, _, hm, hlt, hcov => by
    simp only [sg]
    by_cases h1 : m = 1
    · subst h1; simp
    · rw [if_neg h1]
      have hpm : m.Prime := by
        by_contra hnp
        have hmf : m.minFac.Prime := Nat.minFac_prime h1
        have h53 := (hcov _ hmf (Nat.minFac_dvd m)).resolve_left (by simp)
        have hsq := Nat.minFac_sq_le_self hm hnp
        nlinarith
      exact (sigma_prime hpm).symm
  | p :: ps, m, hL, hm, hlt, hcov => by
    have hp : p.Prime := hL p (by simp)
    obtain ⟨k, hk1, hk2, hk3, hk4⟩ := strip_spec hp 12 m hm (by norm_num; omega)
    simp only [sg]
    generalize strip p 12 m = r at hk1 hk2 hk3 hk4 ⊢
    have hr_dvd : r.1 ∣ m := ⟨p ^ k, by rw [hk1]; ring⟩
    have hrle : r.1 ≤ m := Nat.le_of_dvd hm hr_dvd
    have ih := sg_spec ps r.1 (fun q hq => hL q (by simp [hq])) hk4 (by omega)
      (fun q hq hqd => by
        rcases hcov q hq (dvd_trans hqd hr_dvd) with h | h
        · rcases List.mem_cons.mp h with rfl | h
          · exact absurd hqd hk3
          · exact Or.inl h
        · exact Or.inr h)
    rw [ih, hk2]
    conv_rhs => rw [hk1]
    exact (isMultiplicative_sigma.map_mul_of_coprime
      (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).2 hk3))).symm

lemma sgP_eq {m : ℕ} (hm : 0 < m) (hlt : m < 2809) : sg P47 m = sigma 1 m :=
  sg_spec P47 m P47_prime hm hlt fun q hq _ => by
    by_cases h : q < 53
    · exact Or.inl (P47_cover q h hq)
    · exact Or.inr (by omega)

lemma prime_of_sigma {m : ℕ} (hm : 2 ≤ m) (h : sigma 1 m = m + 1) : m.Prime := by
  rw [← Nat.sum_properDivisors_eq_one_iff_prime]
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
  omega

/-- Fast primality below `53 ^ 2`. -/
def isPB (x : ℕ) : Bool := decide (2 ≤ x) && sg P47 x == x + 1

lemma isPB_iff {x : ℕ} (hx : x < 2809) : isPB x = true ↔ x.Prime := by
  simp only [isPB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨h2, h⟩
    rw [sgP_eq (by omega) hx] at h
    exact prime_of_sigma h2 h
  · intro hp
    exact ⟨hp.two_le, by rw [sgP_eq hp.pos hx, sigma_prime hp]⟩

lemma filter_prime_eq : (Finset.range 1998).filter Nat.Prime =
    (Finset.range 1998).filter (fun x => isPB x = true) :=
  Finset.filter_congr fun x hx => (isPB_iff (by simp at hx; omega)).symm

/-- The product of the first `m` primes is the product of the primes below `N`
when exactly `m` primes lie below `N`. -/
lemma prod_nth_prime (N : ℕ) :
    ∏ i ∈ Finset.range (Nat.count Nat.Prime N), Nat.nth Nat.Prime i =
      ∏ p ∈ (Finset.range N).filter Nat.Prime, p := by
  refine Finset.prod_nbij (Nat.nth Nat.Prime) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.nth_lt_of_lt_count hi, Nat.prime_nth_prime i⟩
  · intro i _ j _ h
    exact Nat.nth_injective Nat.infinite_setOf_prime h
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hp
    refine ⟨Nat.count Nat.Prime p, ?_, Nat.nth_count hp.2⟩
    simp only [Finset.coe_range, Set.mem_Iio]
    exact Nat.count_strict_mono hp.2 hp.1

lemma count_1998 : Nat.count Nat.Prime 1998 = 302 := by
  rw [Nat.count_eq_card_filter_range, filter_prime_eq]
  decide +kernel

lemma euclid302_eq : EuclidNumbers.Euclid 302 =
    1 + ∏ p ∈ (Finset.range 1998).filter (fun x => isPB x = true), p := by
  rw [EuclidNumbers.Euclid, ← count_1998, prod_nth_prime, filter_prime_eq]

lemma dvd_302 : 13613 ∣ EuclidNumbers.Euclid 302 := by
  rw [euclid302_eq, Nat.dvd_iff_mod_eq_zero]
  decide +kernel

lemma lt_302 : 13613 < EuclidNumbers.Euclid 302 := by
  rw [euclid302_eq]
  decide +kernel

/-- `Euclid 302 = 1 + p₁ ⋯ p₃₀₂` (the primes up to `1997`) is divisible by `13613`. -/
lemma euclid302_composite : (EuclidNumbers.Euclid 302).Composite := by
  refine ⟨by have := lt_302; omega, fun hp => ?_⟩
  rcases hp.eq_one_or_self_of_dvd 13613 dvd_302 with h | h
  · omega
  · have := lt_302; omega

end EuclidStep

theorem OMA.solution : OMA.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_euclid_R2_H2_R1_H1_R1_H2_R1.H1 :=
  fun _ _ _ _ _ => ⟨302, by omega, EuclidStep.euclid302_composite⟩
