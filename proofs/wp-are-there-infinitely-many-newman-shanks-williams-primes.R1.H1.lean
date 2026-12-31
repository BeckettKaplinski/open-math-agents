import OMAReductions.R_wp_are_there_infinitely_many_newman_shanks_williams_primes_R1

-- Step wp-are-there-infinitely-many-newman-shanks-williams-primes.R1.H1
-- Credit: @Cube-Oakley
-- Source: https://en.wikipedia.org/wiki/Newman%E2%80%93Shanks%E2%80%93Williams_prime

open OMA.S_wp_are_there_infinitely_many_newman_shanks_williams_primes

namespace NSWPrimeIndex

private lemma recurrence (n : ℕ) : nswSeq (n + 2) = 2 * nswSeq (n + 1) + nswSeq n := rfl

private lemma term_bounds (n : ℕ) :
    0 < nswSeq n ∧ nswSeq n ≤ nswSeq (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [recurrence n]
    omega

private lemma mono : Monotone nswSeq :=
  monotone_nat_of_le_succ fun i => (term_bounds i).2

private lemma strict_step (n : ℕ) : nswSeq (n + 1) < nswSeq (n + 2) := by
  have h := (term_bounds n).1
  rw [recurrence n]
  omega

-- A two-variable addition formula. The recurrence lets us move one
-- unit from one argument to the other without changing the result.
private lemma addition (a b : ℕ) :
    nswSeq (a + b + 1) + nswSeq (a + b) =
      nswSeq (a + 1) * nswSeq (b + 1) + nswSeq a * nswSeq b := by
  induction a generalizing b with
  | zero => simp [nswSeq]
  | succ a ih =>
    rw [show a + 1 + b = a + (b + 1) by omega, ih (b + 1), recurrence b, recurrence a]
    ring

-- The two alternatives encode the alternating sign in the doubling
-- formula without subtraction in ℕ.
private lemma reflect (a b : ℕ) :
    nswSeq (2 * a + b) + nswSeq b = 2 * nswSeq a * nswSeq (a + b) ∨
    nswSeq (2 * a + b) = 2 * nswSeq a * nswSeq (a + b) + nswSeq b := by
  induction a with
  | zero => left; simp [nswSeq, two_mul]
  | succ a ih =>
    have h := addition a (a + b)
    rw [show a + (a + b) = 2 * a + b by omega] at h
    rw [show 2 * (a + 1) + b = 2 * a + b + 2 by omega, recurrence (2 * a + b),
      show a + 1 + b = a + b + 1 by omega]
    simp only [mul_assoc] at ih ⊢
    omega

/-- Multiplying the index by an odd number preserves divisibility. -/
theorem dvd_odd_multiple (a k : ℕ) (hk : Odd k) :
    nswSeq a ∣ nswSeq (a * k) := by
  obtain ⟨n, rfl⟩ := hk
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show a * (2 * (n + 1) + 1) = 2 * a + a * (2 * n + 1) by ring]
    have h : nswSeq a ∣ 2 * nswSeq a * nswSeq (a + a * (2 * n + 1)) :=
      dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    rcases reflect a (a * (2 * n + 1)) with e | e
    · exact (Nat.dvd_add_iff_left ih).mpr (e.symm ▸ h)
    · rw [e]
      exact dvd_add h ih

/-- An odd index yielding a prime must itself be prime. -/
theorem prime_index {n : ℕ} (hn : Odd n) (hp : (nswSeq n).Prime) : n.Prime := by
  refine Nat.prime_def_lt'.mpr ⟨?_, ?_⟩
  · have h : n ≠ 1 := by rintro rfl; exact hp.ne_one rfl
    have := Nat.odd_iff.mp hn
    omega
  intro m hm hmn hd
  obtain ⟨k, he⟩ := hd
  have hdk : nswSeq m ∣ nswSeq n := he.symm ▸ dvd_odd_multiple m k
    (hn.of_dvd_nat (he.symm ▸ dvd_mul_left k m))
  refine (Nat.prime_def_lt'.mp hp).2 (nswSeq m) ?_ ?_ hdk
  · exact le_trans (by decide : 2 ≤ nswSeq 2) (mono hm)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact lt_of_lt_of_le (strict_step j) (mono hmn)

private lemma odd_term (n : ℕ) : Odd (nswSeq n) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h _ =>
    rw [recurrence n, Nat.odd_iff]
    have := Nat.odd_iff.mp h
    omega

-- The Pell identity supplies a square root of 2 modulo a prime
-- factor of an odd-indexed term.
private lemma pell {R : Type*} [CommRing R] (n : ℕ) :
    ((nswSeq (n + 1) : R) - (nswSeq n : R))^2 - 2 * (nswSeq n : R)^2 =
      -2 * (-1 : R)^n := by
  induction n with
  | zero => simp [nswSeq]
  | succ n ih =>
    rw [recurrence n, pow_succ]
    push_cast
    linear_combination -ih

-- The formula defining NSW primes works over any commutative ring
-- containing a square root r of 2. We clear the denominator.
private lemma closed {R : Type*} [CommRing R] (r : R) (hr : r^2 = 2) (n : ℕ) :
    (1 + r)^n + (1 - r)^n = 2 * (nswSeq n : R) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [nswSeq]; ring
  | one => simp [nswSeq]; ring
  | more n h0 h1 =>
    have ha : (1 + r)^2 = 2 * (1 + r) + 1 := by linear_combination hr
    have hb : (1 - r)^2 = 2 * (1 - r) + 1 := by linear_combination hr
    rw [recurrence n, pow_add, pow_add, ha, hb]
    push_cast
    rw [pow_succ, pow_succ] at h1
    linear_combination h0 + 2 * h1

/-- Every prime divisor q of an odd prime-indexed term is 1 modulo
twice the index and belongs to one of the two classes ±1 modulo 8. -/
theorem prime_divisor {p q : ℕ} (hp : p.Prime) (ho : Odd p) (hq : q.Prime)
    (hd : q ∣ nswSeq p) : 2 * p ∣ q - 1 ∧ (q % 8 = 1 ∨ q % 8 = 7) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have hqodd := (odd_term p).of_dvd_nat hd
  have hq2 : q ≠ 2 := by
    intro he
    exact hqodd.not_two_dvd_nat (he.symm ▸ dvd_refl 2)
  have h2 : (2 : ZMod q) ≠ 0 := by
    have hnd : ¬ q ∣ 2 := by
      intro h
      exact hq2 ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hq.ne_one)
    simpa using (ZMod.natCast_eq_zero_iff 2 q).not.mpr hnd
  have hzero := (ZMod.natCast_eq_zero_iff (nswSeq p) q).mpr hd
  let r : ZMod q := nswSeq (p + 1)
  have hr : r^2 = 2 := by
    have h := pell (R := ZMod q) p
    rw [hzero, ho.neg_one_pow] at h
    simpa using h
  refine ⟨?_, (ZMod.exists_sq_eq_two_iff hq2).mp ⟨r, by rw [← pow_two, hr]⟩⟩
  -- In the field modulo q, x² has order exactly p, so p divides q − 1.
  let x := 1 + r
  let y := 1 - r
  have hsum : x^p + y^p = 0 := by simpa [hzero] using closed r hr p
  have hxy : x * y = -1 := by
    dsimp [x, y]
    linear_combination -hr
  have hrel : x^2 = 2 * x + 1 := by
    dsimp [x]
    linear_combination hr
  have hx0 : x ≠ 0 := by
    intro hz
    rw [hz] at hrel
    simp at hrel
  have hnot : x^2 ≠ 1 := by
    intro hi
    exact (mul_ne_zero h2 hx0) (by linear_combination hi - hrel)
  -- xᵖ = −yᵖ and xy = −1 imply x²ᵖ = 1.
  have hx : (x^2)^p = 1 := calc
    (x^2)^p = x^p * x^p := by rw [← pow_mul, mul_comm, pow_mul, pow_two]
    _ = -(x^p * y^p) := by linear_combination x^p * hsum
    _ = 1 := by rw [← mul_pow, hxy, ho.neg_one_pow, neg_neg]
  apply (Nat.coprime_two_left.mpr ho).mul_dvd_of_dvd_of_dvd
  · have := Nat.odd_iff.mp hqodd
    omega
  · rw [← orderOf_eq_prime hx hnot]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (pow_ne_zero _ hx0))

/-- At any odd index, primality is equivalent to primality of the
index and the absence of small prime divisors in the indicated classes. -/
theorem prime_iff {n : ℕ} (ho : Odd n) :
    (nswSeq n).Prime ↔ n.Prime ∧
      ∀ q : ℕ, q.Prime → q ≤ (nswSeq n).sqrt → 2 * n ∣ q - 1 →
        (q % 8 = 1 ∨ q % 8 = 7) → ¬ q ∣ nswSeq n := by
  constructor
  · intro h
    refine ⟨prime_index ho h, fun q hq hle _ _ => ?_⟩
    exact (Nat.prime_def_le_sqrt.mp h).2 q hq.two_le hle
  rintro ⟨hn, h⟩
  have h2 : 2 ≤ nswSeq n := le_trans (by decide : 2 ≤ nswSeq 2) (mono hn.two_le)
  refine Nat.prime_def_le_sqrt.mpr ⟨h2, ?_⟩
  intro m hm hle hd
  have hp := Nat.minFac_prime (show nswSeq n ≠ 1 by omega)
  have hmin := Nat.minFac_dvd (nswSeq n)
  have hq := prime_divisor hn ho hp hmin
  exact h _ hp ((Nat.minFac_le_of_dvd hm hd).trans hle) hq.1 hq.2 hmin

end NSWPrimeIndex

-- The first admissible index is 5. Since S₅ = 41, a prime divisor
-- at most √S₅ cannot be 1 modulo 10.
theorem OMA.solution :
    OMA.R_wp_are_there_infinitely_many_newman_shanks_williams_primes_R1.H1 := by
  refine ⟨2, le_rfl, ?_⟩
  change (nswSeq 5).Prime
  refine (NSWPrimeIndex.prime_iff (by decide : Odd 5)).mpr ⟨by decide, ?_⟩
  intro q hq hle hd _
  have h7 := Nat.sqrt_lt.mpr (show nswSeq 5 < 7 * 7 by decide)
  have := hq.two_le
  omega
