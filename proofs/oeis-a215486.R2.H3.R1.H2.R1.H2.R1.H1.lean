import OMAReductions.R_oeis_a215486_R2_H3_R1_H2_R1_H2_R1

-- Step oeis-a215486.R2.H3.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a215486.R2.H3.R1.H2.R1.H2.R1
-- Credit: @J3FaRR
-- H1 := ∀ n : ℕ, 1400 < n → n ≤ 2800 → Odd n → ¬ n.Prime → Squarefree n → n % 3 = 2 → (n - 1) % Nat.totient n ≠ 0

/-! A kernel check over `n = 1401..2800 < 53 ^ 2`: every odd `n` with `n % 3 = 2` is either prime or has
`(n - 1) % φ n ≠ 0` (squarefreeness is not needed). `φ` is computed by trial division over the primes up
to 47 (`ph`) and proved equal to `Nat.totient` through `Nat.totient_mul` and `Nat.totient_prime_pow`;
primality is decided by `σ m = m + 1` with `σ` computed the same way. Example meeting every hypothesis:
`n = 1403 = 23 · 61`, `φ = 1320`, `1402 % 1320 = 82`. -/

namespace A215486Step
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

/-- Strip the prime `p` from `m` (with fuel); returns the cofactor and `p ^ k`. -/
def stripP (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, m => (m, 1)
  | f + 1, m =>
    if m % p = 0 then ((stripP p f (m / p)).1, p * (stripP p f (m / p)).2)
    else (m, 1)

lemma stripP_spec {p : ℕ} (hp : p.Prime) : ∀ (f m : ℕ), 0 < m → m < 2 ^ f →
    ∃ k, m = p ^ k * (stripP p f m).1 ∧ (stripP p f m).2 = p ^ k ∧
      ¬ p ∣ (stripP p f m).1 ∧ 0 < (stripP p f m).1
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
      obtain ⟨k, hk1, hk2, hk3, hk4⟩ := stripP_spec hp f (m / p) hq hlt'
      simp only [stripP, if_pos hd]
      generalize stripP p f (m / p) = r at hk1 hk2 hk3 hk4 ⊢
      refine ⟨k + 1, ?_, ?_, hk3, hk4⟩
      · rw [hmeq, hk1]; ring
      · rw [hk2]; ring
    · simp only [stripP, if_neg hd]
      refine ⟨0, by simp, by simp, fun h => hd (Nat.mod_eq_zero_of_dvd h), hm⟩

/-- `φ (p ^ k)` from `p ^ k`. -/
def tp (p q : ℕ) : ℕ := if q = 1 then 1 else q / p * (p - 1)

lemma tp_eq {p : ℕ} (hp : p.Prime) (k : ℕ) : tp p (p ^ k) = Nat.totient (p ^ k) := by
  cases k with
  | zero => simp [tp]
  | succ k =>
    have h1 : p ^ (k + 1) ≠ 1 := (Nat.one_lt_pow (Nat.succ_ne_zero k) hp.one_lt).ne'
    rw [tp, if_neg h1, Nat.totient_prime_pow hp (Nat.succ_pos k), pow_succ,
      Nat.mul_div_cancel _ hp.pos]
    rfl

/-- `φ` by trial division over a list of primes. -/
def ph : List ℕ → ℕ → ℕ
  | [], m => if m = 1 then 1 else m - 1
  | p :: ps, m => tp p (stripP p 12 m).2 * ph ps (stripP p 12 m).1

lemma ph_spec : ∀ (L : List ℕ) (m : ℕ), (∀ p ∈ L, p.Prime) → 0 < m → m < 2809 →
    (∀ q, q.Prime → q ∣ m → q ∈ L ∨ 53 ≤ q) → ph L m = Nat.totient m
  | [], m, _, hm, hlt, hcov => by
    simp only [ph]
    by_cases h1 : m = 1
    · subst h1; simp
    · rw [if_neg h1]
      have hpm : m.Prime := by
        by_contra hnp
        have hmf : m.minFac.Prime := Nat.minFac_prime h1
        have h53 := (hcov _ hmf (Nat.minFac_dvd m)).resolve_left (by simp)
        have hsq := Nat.minFac_sq_le_self hm hnp
        nlinarith
      exact (Nat.totient_prime hpm).symm
  | p :: ps, m, hL, hm, hlt, hcov => by
    have hp : p.Prime := hL p (by simp)
    obtain ⟨k, hk1, hk2, hk3, hk4⟩ := stripP_spec hp 12 m hm (by norm_num; omega)
    simp only [ph]
    generalize stripP p 12 m = r at hk1 hk2 hk3 hk4 ⊢
    have hr_dvd : r.1 ∣ m := ⟨p ^ k, by rw [hk1]; ring⟩
    have hrle : r.1 ≤ m := Nat.le_of_dvd hm hr_dvd
    have ih := ph_spec ps r.1 (fun q hq => hL q (by simp [hq])) hk4 (by omega)
      (fun q hq hqd => by
        rcases hcov q hq (dvd_trans hqd hr_dvd) with h | h
        · rcases List.mem_cons.mp h with rfl | h
          · exact absurd hqd hk3
          · exact Or.inl h
        · exact Or.inr h)
    rw [ih, hk2, tp_eq hp]
    conv_rhs => rw [hk1]
    exact (Nat.totient_mul (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).2 hk3))).symm

lemma phP_eq {m : ℕ} (hm : 0 < m) (hlt : m < 2809) : ph P47 m = Nat.totient m :=
  ph_spec P47 m P47_prime hm hlt fun q hq _ => by
    by_cases h : q < 53
    · exact Or.inl (P47_cover q h hq)
    · exact Or.inr (by omega)

def chk : Bool :=
  (List.range' 1401 1400).all fun n =>
    n % 2 == 0 || n % 3 != 2 || isPB n || (n - 1) % ph P47 n != 0

lemma chk_true : chk = true := by decide +kernel

lemma main_n (n : ℕ) (hlo : 1400 < n) (hhi : n ≤ 2800) (hodd : Odd n) (hnp : ¬ n.Prime)
    (h3 : n % 3 = 2) : (n - 1) % Nat.totient n ≠ 0 := by
  have hc := List.all_eq_true.mp chk_true n (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
  have h2 : n % 2 = 1 := Nat.odd_iff.mp hodd
  rcases hc with ((h | h) | h) | h
  · omega
  · exact absurd h3 h
  · exact absurd ((isPB_iff (by omega)).mp h) hnp
  · rwa [phP_eq (by omega) (by omega)] at h

end A215486Step

theorem OMA.solution : OMA.R_oeis_a215486_R2_H3_R1_H2_R1_H2_R1.H1 :=
  fun n hlo hhi hodd hnp _ h3 => A215486Step.main_n n hlo hhi hodd hnp h3
