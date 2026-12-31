import OMAStatements.S_wp_are_there_any_wieferich_primes_in_base_47

-- Reduction wp-are-there-any-wieferich-primes-in-base-47.R1 of Are there any Wieferich primes in base 47?
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_wp_are_there_any_wieferich_primes_in_base_47_R1

open OMA.S_wp_are_there_any_wieferich_primes_in_base_47
open scoped BigOperators Classical

/-!
# Algebraic, Cyclotomic, and Analytic Reduction for Base-47 Wieferich Primes

We establish unconditionally in Lean 4:
1. **Small-prime exclusions & Fermat-quotient algebra**: `p = 2, 3, 23, 47` are not base-47
   Wieferich primes; `IsWieferichPrimeInBase a p ↔ fermatQuotient a p = 0`; the logarithmic
   homomorphism law `q_p(ab) = q_p(a) + q_p(b)` in `ZMod p`; the half-power quadratic-residue
   criterion; exact multiplicative order-stability
   `IsWieferichPrimeInBase 47 p ↔ orderOf (47 : ZMod (p ^ 2)) = orderOf (47 : ZMod p)`; and
   `3 ≤ orderOf (47 : ZMod p)` for every base-47 Wieferich prime.
2. **Exact Non-Squarefree Cyclotomic Value Theorem**:
   `(∃ p, IsWieferichPrimeInBase 47 p) ↔ (∃ n ≥ 3, ¬ Squarefree ((Polynomial.cyclotomic n ℤ).eval 47).natAbs)`.
3. **Analytic Character Orthogonality & Euler Divergence**:
   - Unboundedness of `M(X) = ∑_{3 ≤ p ≤ X, p prime, p ≠ 47} 1 / p` via Euler's divergence theorem.
   - Exact symmetric cosine orthogonality identity for the Fermat-quotient zero indicator.
   - Exact frequency split at the Burgess/Shparlinski threshold `Nat.sqrt p ≤ (p - 1) / 2`:
     `W_47(X) = M(X) + S_low(X) + S_high(X)`.
4. **Two independent analytic hypotheses** `H1` (low-frequency cancellation `1 ≤ a ≤ Nat.sqrt p`)
   and `H2` (high-frequency cancellation `Nat.sqrt p < a ≤ (p - 1) / 2`), together implying not
   only `OMA.S_wp_are_there_any_wieferich_primes_in_base_47.main` but infinitely many base-47
   Wieferich primes.
-/

/-! ### Private definitions -/

/-- The Fermat quotient `((a ^ (p - 1) - 1) / p) % p` in `ℕ`. -/
private def fermatQuotient (a p : ℕ) : ℕ :=
  ((a ^ (p - 1) - 1) / p) % p

/-- Odd primes `p ≤ X` different from `47`. -/
private def oddPrimesNe47 (X : ℕ) : Finset ℕ :=
  (Finset.range (X + 1)).filter (fun p => p.Prime ∧ 3 ≤ p ∧ p ≠ 47)

/-- Count of odd base-47 Wieferich primes `p ≤ X`. -/
private noncomputable def wieferichCount47 (X : ℕ) : ℕ :=
  ((oddPrimesNe47 X).filter (fun p => IsWieferichPrimeInBase 47 p)).card

/-- Euler prime-reciprocal main term `∑_{3 ≤ p ≤ X, p prime, p ≠ 47} 1 / p`. -/
private noncomputable def mainTerm (X : ℕ) : ℝ :=
  ∑ p ∈ oddPrimesNe47 X, (1 : ℝ) / (p : ℝ)

/-- Low-frequency Fermat-quotient cosine sum (`1 ≤ a ≤ Nat.sqrt p`). -/
private noncomputable def lowFreqSum (X : ℕ) : ℝ :=
  ∑ p ∈ oddPrimesNe47 X,
    (2 / (p : ℝ)) * ∑ a ∈ Finset.Icc 1 (Nat.sqrt p),
      Real.cos (2 * Real.pi * (a : ℝ) * (fermatQuotient 47 p : ℝ) / (p : ℝ))

/-- High-frequency Fermat-quotient cosine sum (`Nat.sqrt p < a ≤ (p - 1) / 2`). -/
private noncomputable def highFreqSum (X : ℕ) : ℝ :=
  ∑ p ∈ oddPrimesNe47 X,
    (2 / (p : ℝ)) * ∑ a ∈ Finset.Icc (Nat.sqrt p + 1) ((p - 1) / 2),
      Real.cos (2 * Real.pi * (a : ℝ) * (fermatQuotient 47 p : ℝ) / (p : ℝ))

/-! ### Part I: Small-Prime Exclusions, Fermat Quotients, and Multiplicative Order Stability -/

private lemma not_isWieferich47_two : ¬ IsWieferichPrimeInBase 47 2 := by
  rintro ⟨_, _, h⟩
  norm_num at h

private lemma not_isWieferich47_three : ¬ IsWieferichPrimeInBase 47 3 := by
  rintro ⟨_, _, h⟩
  norm_num at h

private lemma not_isWieferich47_23 : ¬ IsWieferichPrimeInBase 47 23 := by
  rintro ⟨_, _, h⟩
  have hcast : ((47 ^ 22 - 1 : ℕ) : ZMod (23 ^ 2)) = 0 :=
    (ZMod.natCast_eq_zero_iff (47 ^ 22 - 1) (23 ^ 2)).2 h
  have h1 : 1 ≤ 47 ^ 22 := Nat.one_le_pow _ _ (by decide)
  rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one] at hcast
  have hpow : ((47 : ZMod (23 ^ 2)) ^ 22) = 1 := sub_eq_zero.mp hcast
  have hne : ((47 : ZMod (23 ^ 2)) ^ 22) ≠ 1 := by decide
  exact hne hpow

private lemma not_isWieferich47_47 : ¬ IsWieferichPrimeInBase 47 47 := by
  rintro ⟨_, h, _⟩
  exact h dvd_rfl

private lemma prime_dvd_pow_sub_one {a p : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (hnd : ¬ p ∣ a) :
    p ∣ a ^ (p - 1) - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro h0
    exact hnd ((ZMod.natCast_eq_zero_iff a p).1 h0)
  have hflt : (a : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha0
  have h1 : 1 ≤ a ^ (p - 1) := Nat.one_le_pow _ _ ha
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one, hflt, sub_self]

private lemma isWieferich_iff_fermatQuotient_eq_zero {a p : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (hnd : ¬ p ∣ a) :
    IsWieferichPrimeInBase a p ↔ fermatQuotient a p = 0 := by
  have hdvd : p ∣ a ^ (p - 1) - 1 := prime_dvd_pow_sub_one hp ha hnd
  have hmul : p * ((a ^ (p - 1) - 1) / p) = a ^ (p - 1) - 1 := Nat.mul_div_cancel' hdvd
  constructor
  · rintro ⟨_, _, hsq⟩
    rw [fermatQuotient, ← Nat.dvd_iff_mod_eq_zero]
    rw [← hmul, sq] at hsq
    exact (mul_dvd_mul_iff_left hp.ne_zero).1 hsq
  · intro hq
    refine ⟨hp, hnd, ?_⟩
    rw [fermatQuotient, ← Nat.dvd_iff_mod_eq_zero] at hq
    rw [← hmul, sq]
    exact mul_dvd_mul_left p hq

private lemma fermatQuotient_mul {a b p : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hnda : ¬ p ∣ a) (hndb : ¬ p ∣ b) :
    (fermatQuotient (a * b) p : ZMod p) =
      (fermatQuotient a p : ZMod p) + (fermatQuotient b p : ZMod p) := by
  set qa := (a ^ (p - 1) - 1) / p
  set qb := (b ^ (p - 1) - 1) / p
  have hda : p ∣ a ^ (p - 1) - 1 := prime_dvd_pow_sub_one hp ha hnda
  have hdb : p ∣ b ^ (p - 1) - 1 := prime_dvd_pow_sub_one hp hb hndb
  have h1a : 1 ≤ a ^ (p - 1) := Nat.one_le_pow _ _ ha
  have h1b : 1 ≤ b ^ (p - 1) := Nat.one_le_pow _ _ hb
  have heqa : a ^ (p - 1) = 1 + p * qa := by
    have h : p * qa = a ^ (p - 1) - 1 := Nat.mul_div_cancel' hda
    omega
  have heqb : b ^ (p - 1) = 1 + p * qb := by
    have h : p * qb = b ^ (p - 1) - 1 := Nat.mul_div_cancel' hdb
    omega
  have hab : (a * b) ^ (p - 1) - 1 = p * (qa + qb + p * qa * qb) := by
    rw [mul_pow, heqa, heqb]
    have hring : (1 + p * qa) * (1 + p * qb) = 1 + p * (qa + qb + p * qa * qb) := by ring
    omega
  have hdiv : ((a * b) ^ (p - 1) - 1) / p = qa + qb + p * qa * qb := by
    rw [hab, Nat.mul_div_cancel_left _ hp.pos]
  simp only [fermatQuotient, hdiv, ZMod.natCast_mod]
  push_cast
  have hp0 : (p : ZMod p) = 0 := ZMod.natCast_self p
  rw [hp0]
  ring

private lemma isWieferich_iff_half_pow {a p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (ha : 1 ≤ a)
    (hnd : ¬ p ∣ a) :
    IsWieferichPrimeInBase a p ↔
      p ^ 2 ∣ a ^ ((p - 1) / 2) - 1 ∨ p ^ 2 ∣ a ^ ((p - 1) / 2) + 1 := by
  have hodd : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two (by omega))
  set m := (p - 1) / 2
  have h2m : 2 * m = p - 1 := by omega
  have h1m : 1 ≤ a ^ m := Nat.one_le_pow _ _ ha
  have h1p : 1 ≤ a ^ (p - 1) := Nat.one_le_pow _ _ ha
  have hfac : a ^ (p - 1) - 1 = (a ^ m - 1) * (a ^ m + 1) := by
    zify [h1m, h1p]
    rw [← h2m, pow_mul']
    ring
  have hnotboth : ¬ (p ∣ a ^ m - 1 ∧ p ∣ a ^ m + 1) := by
    rintro ⟨h1, h2⟩
    have hdiff : p ∣ (a ^ m + 1) - (a ^ m - 1) := Nat.dvd_sub h2 h1
    have htwo : (a ^ m + 1) - (a ^ m - 1) = 2 := by omega
    rw [htwo] at hdiff
    have hle := Nat.le_of_dvd (by decide) hdiff
    omega
  constructor
  · rintro ⟨_, _, hsq⟩
    rw [hfac] at hsq
    have hp_dvd : p ∣ (a ^ m - 1) * (a ^ m + 1) := dvd_trans (dvd_pow_self p two_ne_zero) hsq
    rcases hp.dvd_mul.1 hp_dvd with h1 | h2
    · left
      have hnd2 : ¬ p ∣ a ^ m + 1 := fun h2 => hnotboth ⟨h1, h2⟩
      rcases h1 with ⟨k, hk⟩
      rw [hk, sq, mul_assoc] at hsq
      have hpk : p ∣ k * (a ^ m + 1) := (mul_dvd_mul_iff_left hp.ne_zero).1 hsq
      have hpk' : p ∣ k := (hp.dvd_mul.1 hpk).resolve_right hnd2
      rw [hk, sq]
      exact mul_dvd_mul_left p hpk'
    · right
      have hnd1 : ¬ p ∣ a ^ m - 1 := fun h1 => hnotboth ⟨h1, h2⟩
      rcases h2 with ⟨k, hk⟩
      rw [hk, sq, mul_left_comm] at hsq
      have hpk : p ∣ (a ^ m - 1) * k := (mul_dvd_mul_iff_left hp.ne_zero).1 hsq
      have hpk' : p ∣ k := (hp.dvd_mul.1 hpk).resolve_left hnd1
      rw [hk, sq]
      exact mul_dvd_mul_left p hpk'
  · rintro (h1 | h2)
    · refine ⟨hp, hnd, ?_⟩
      rw [hfac]
      exact dvd_mul_of_dvd_left h1 _
    · refine ⟨hp, hnd, ?_⟩
      rw [hfac]
      exact dvd_mul_of_dvd_right h2 _

private lemma one_add_mul_pow_zmod_sq (p m : ℕ) :
    ∀ k : ℕ, ((1 + p * m : ℕ) : ZMod (p ^ 2)) ^ k = 1 + (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * (m : ZMod (p ^ 2)) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : ((1 + p * m : ℕ) : ZMod (p ^ 2)) ^ (k + 1) =
        ((1 + p * m : ℕ) : ZMod (p ^ 2)) ^ k * ((1 + p * m : ℕ) : ZMod (p ^ 2)) := pow_succ _ k
    rw [hstep, ih]
    have hpsq : ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) = 0 := by
      rw [← sq, ← Nat.cast_pow, ZMod.natCast_self]
    push_cast
    calc
      (1 + (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * (m : ZMod (p ^ 2))) *
          (1 + (p : ZMod (p ^ 2)) * (m : ZMod (p ^ 2)))
        = 1 + ((k : ZMod (p ^ 2)) + 1) * (p : ZMod (p ^ 2)) * (m : ZMod (p ^ 2)) +
            (k : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
              ((m : ZMod (p ^ 2)) * (m : ZMod (p ^ 2))) := by ring
      _ = 1 + ((k : ZMod (p ^ 2)) + 1) * (p : ZMod (p ^ 2)) * (m : ZMod (p ^ 2)) := by
          rw [hpsq]; ring

private lemma zmod_pow_eq_one_iff_dvd {a n k : ℕ} (ha : 1 ≤ a) :
    ((a : ZMod n) ^ k = 1) ↔ n ∣ a ^ k - 1 := by
  have h1 : 1 ≤ a ^ k := Nat.one_le_pow _ _ ha
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one, sub_eq_zero]

private lemma sq_dvd_pow_sub_one_of_mul_dvd {a p d k : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (hd : p ∣ a ^ d - 1) (hnd : ¬ p ∣ k) (hsq : p ^ 2 ∣ a ^ (d * k) - 1) :
    p ^ 2 ∣ a ^ d - 1 := by
  have h1d : 1 ≤ a ^ d := Nat.one_le_pow _ _ ha
  rcases hd with ⟨m, hm⟩
  have had : a ^ d = 1 + p * m := by omega
  have hpow1 : ((a : ZMod (p ^ 2)) ^ (d * k)) = 1 :=
    (zmod_pow_eq_one_iff_dvd ha).2 hsq
  rw [pow_mul, ← Nat.cast_pow, had, one_add_mul_pow_zmod_sq] at hpow1
  have hzero : ((k * m * p : ℕ) : ZMod (p ^ 2)) = 0 := by
    push_cast
    linear_combination hpow1
  have hdvd2 : p ^ 2 ∣ k * m * p := (ZMod.natCast_eq_zero_iff _ _).1 hzero
  have hdvd1 : p ∣ k * m := by
    rw [sq, mul_comm (k * m) p] at hdvd2
    exact (mul_dvd_mul_iff_left hp.ne_zero).1 hdvd2
  have hpm : p ∣ m := (hp.dvd_mul.1 hdvd1).resolve_left hnd
  rw [hm, sq]
  exact mul_dvd_mul_left p hpm

private lemma isWieferich47_iff_orderOf_eq {p : ℕ} (hp : p.Prime) (hp47 : p ≠ 47) :
    IsWieferichPrimeInBase 47 p ↔
      orderOf (47 : ZMod (p ^ 2)) = orderOf (47 : ZMod p) := by
  have hnd47 : ¬ p ∣ 47 := by
    intro h
    have hprime47 : Nat.Prime 47 := by decide
    rcases (Nat.dvd_prime hprime47).1 h with h1 | h47
    · exact hp.ne_one h1
    · exact hp47 h47
  have : Fact p.Prime := ⟨hp⟩
  set d := orderOf (47 : ZMod p)
  set D := orderOf (47 : ZMod (p ^ 2))
  have hd_dvd_D : d ∣ D := by
    let φ : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)
    have hφ : φ (47 : ZMod (p ^ 2)) = (47 : ZMod p) := map_ofNat φ 47
    simpa [d, D, hφ] using orderOf_map_dvd φ.toMonoidHom (47 : ZMod (p ^ 2))
  have h47ne : (47 : ZMod p) ≠ 0 := by
    intro h0
    exact hnd47 ((ZMod.natCast_eq_zero_iff 47 p).1 h0)
  have hd_dvd_pm1 : d ∣ p - 1 := by
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h47ne)
  have hd_pos : 0 < d := by
    exact Nat.pos_of_dvd_of_pos hd_dvd_pm1 (Nat.sub_pos_of_lt hp.one_lt)
  constructor
  · rintro ⟨_, _, hsq⟩
    rcases hd_dvd_pm1 with ⟨k, hk⟩
    have hk_lt : k < p := by
      have hk_le : k ≤ p - 1 := by
        have h1 : 1 * k ≤ d * k := Nat.mul_le_mul_right k hd_pos
        omega
      have hp1 := hp.one_lt
      omega
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, mul_zero] at hk
      have := hp.one_lt
      omega
    have hnd_k : ¬ p ∣ k := Nat.not_dvd_of_pos_of_lt hk_pos hk_lt
    have hd_div : p ∣ 47 ^ d - 1 := by
      exact (zmod_pow_eq_one_iff_dvd (by decide)).1 (pow_orderOf_eq_one (47 : ZMod p))
    have hsq_dk : p ^ 2 ∣ 47 ^ (d * k) - 1 := by
      rwa [← hk]
    have hsq_d : p ^ 2 ∣ 47 ^ d - 1 :=
      sq_dvd_pow_sub_one_of_mul_dvd hp (by decide) hd_div hnd_k hsq_dk
    have hD_dvd_d : D ∣ d :=
      orderOf_dvd_of_pow_eq_one ((zmod_pow_eq_one_iff_dvd (by decide)).2 hsq_d)
    exact Nat.dvd_antisymm hD_dvd_d hd_dvd_D
  · intro heq
    refine ⟨hp, hnd47, ?_⟩
    have hD_dvd : D ∣ p - 1 := heq ▸ hd_dvd_pm1
    have hpow : (47 : ZMod (p ^ 2)) ^ (p - 1) = 1 :=
      orderOf_dvd_iff_pow_eq_one.1 hD_dvd
    exact (zmod_pow_eq_one_iff_dvd (by decide)).1 hpow

private lemma orderOf_ge_three_of_isWieferich47 {p : ℕ} (h : IsWieferichPrimeInBase 47 p) :
    3 ≤ orderOf (47 : ZMod p) := by
  rcases h with ⟨hp, hnd, hsq⟩
  have : Fact p.Prime := ⟨hp⟩
  have h47ne : (47 : ZMod p) ≠ 0 := fun h0 => hnd ((ZMod.natCast_eq_zero_iff 47 p).1 h0)
  have hd_dvd : orderOf (47 : ZMod p) ∣ p - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h47ne)
  have hd_pos : 0 < orderOf (47 : ZMod p) :=
    Nat.pos_of_dvd_of_pos hd_dvd (Nat.sub_pos_of_lt hp.one_lt)
  by_contra hlt
  have hle : orderOf (47 : ZMod p) = 1 ∨ orderOf (47 : ZMod p) = 2 := by omega
  rcases hle with h1 | h2
  · have hdiv : p ∣ 47 ^ 1 - 1 := by
      have := pow_orderOf_eq_one (47 : ZMod p)
      rw [h1] at this
      exact (zmod_pow_eq_one_iff_dvd (by decide)).1 this
    have h46 : p ∣ 2 * 23 := by simpa using hdiv
    rcases hp.dvd_mul.1 h46 with hp2 | hp23
    · have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hp2
      exact not_isWieferich47_two (this ▸ ⟨hp, hnd, hsq⟩)
    · have hprime23 : Nat.Prime 23 := by decide
      have : p = 23 := (Nat.prime_dvd_prime_iff_eq hp hprime23).1 hp23
      exact not_isWieferich47_23 (this ▸ ⟨hp, hnd, hsq⟩)
  · have hdiv : p ∣ 47 ^ 2 - 1 := by
      have := pow_orderOf_eq_one (47 : ZMod p)
      rw [h2] at this
      exact (zmod_pow_eq_one_iff_dvd (by decide)).1 this
    have hfac : p ∣ 2 ^ 5 * 3 * 23 := by
      have heq : 47 ^ 2 - 1 = 2 ^ 5 * 3 * 23 := by decide
      rwa [heq] at hdiv
    rcases hp.dvd_mul.1 hfac with h1 | hp23
    · rcases hp.dvd_mul.1 h1 with hp2pow | hp3
      · have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow hp2pow
        have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hp2
        exact not_isWieferich47_two (this ▸ ⟨hp, hnd, hsq⟩)
      · have : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 hp3
        exact not_isWieferich47_three (this ▸ ⟨hp, hnd, hsq⟩)
    · have hprime23 : Nat.Prime 23 := by decide
      have : p = 23 := (Nat.prime_dvd_prime_iff_eq hp hprime23).1 hp23
      exact not_isWieferich47_23 (this ▸ ⟨hp, hnd, hsq⟩)

private lemma isWieferich47_of_sq_dvd_pow_sub_one {n p : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (hndn : ¬ p ∣ n) (hsq : p ^ 2 ∣ 47 ^ n - 1) :
    IsWieferichPrimeInBase 47 p := by
  have : Fact p.Prime := ⟨hp⟩
  have hpdvd : p ∣ 47 ^ n - 1 := dvd_trans (dvd_pow_self p two_ne_zero) hsq
  have hnd47 : ¬ p ∣ 47 := by
    intro h47
    have hpow : p ∣ 47 ^ n := dvd_pow h47 (by omega)
    have h1 : 1 ≤ 47 ^ n := Nat.one_le_pow _ _ (by decide)
    have hsub : p ∣ 47 ^ n - (47 ^ n - 1) := Nat.dvd_sub hpow hpdvd
    have heq : 47 ^ n - (47 ^ n - 1) = 1 := by omega
    rw [heq] at hsub
    exact hp.not_dvd_one hsub
  have h47ne : (47 : ZMod p) ≠ 0 := fun h0 => hnd47 ((ZMod.natCast_eq_zero_iff 47 p).1 h0)
  set d := orderOf (47 : ZMod p)
  have hd_dvd_n : d ∣ n :=
    orderOf_dvd_of_pow_eq_one ((zmod_pow_eq_one_iff_dvd (by decide)).2 hpdvd)
  rcases hd_dvd_n with ⟨k, hk⟩
  have hnd_k : ¬ p ∣ k := fun hpk => hndn (hk ▸ dvd_mul_of_dvd_right hpk d)
  have hd_div : p ∣ 47 ^ d - 1 :=
    (zmod_pow_eq_one_iff_dvd (by decide)).1 (pow_orderOf_eq_one (47 : ZMod p))
  have hsq_dk : p ^ 2 ∣ 47 ^ (d * k) - 1 := hk ▸ hsq
  have hsq_d : p ^ 2 ∣ 47 ^ d - 1 :=
    sq_dvd_pow_sub_one_of_mul_dvd hp (by decide) hd_div hnd_k hsq_dk
  have hd_dvd_pm1 : d ∣ p - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h47ne)
  have hD_dvd_d : orderOf (47 : ZMod (p ^ 2)) ∣ d :=
    orderOf_dvd_of_pow_eq_one ((zmod_pow_eq_one_iff_dvd (by decide)).2 hsq_d)
  have hpow_pm1 : (47 : ZMod (p ^ 2)) ^ (p - 1) = 1 :=
    orderOf_dvd_iff_pow_eq_one.1 (dvd_trans hD_dvd_d hd_dvd_pm1)
  exact ⟨hp, hnd47, (zmod_pow_eq_one_iff_dvd (by decide)).1 hpow_pm1⟩

/-! ### Part II: Exact Non-Squarefree Cyclotomic Value Theorem -/

private lemma cyclotomic_eval_dvd_pow_sub_one (n : ℕ) (hn : 0 < n) :
    (Polynomial.cyclotomic n ℤ).eval 47 ∣ (47 : ℤ) ^ n - 1 := by
  have hprod := Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn ℤ
  have heval := congrArg (Polynomial.eval (47 : ℤ)) hprod
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one] at heval
  rw [← heval]
  exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors_self n (Nat.ne_of_gt hn))

private lemma cyclotomic_eval_47_ne_zero (n : ℕ) (hn : 0 < n) :
    (Polynomial.cyclotomic n ℤ).eval 47 ≠ 0 := by
  intro h0
  have hdvd := cyclotomic_eval_dvd_pow_sub_one n hn
  rw [h0, zero_dvd_iff] at hdvd
  have hgt : (1 : ℤ) < (47 : ℤ) ^ n := one_lt_pow₀ (by norm_num) (Nat.ne_of_gt hn)
  omega

private lemma cyclotomic_dvd_geom_sum_of_dvd {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (hrn : r ∣ n) (hne : r ≠ n) :
    (Polynomial.cyclotomic n ℤ).eval 47 ∣ ∑ j ∈ Finset.range (n / r), ((47 : ℤ) ^ r) ^ j := by
  have hsub : r.divisors ⊆ n.divisors := Nat.divisors_subset_of_dvd (Nat.ne_of_gt hn) hrn
  have hprod_n := Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn ℤ
  have hprod_r := Polynomial.prod_cyclotomic_eq_X_pow_sub_one hr ℤ
  have hsplit : (∏ i ∈ r.divisors, Polynomial.cyclotomic i ℤ) *
      (∏ i ∈ n.divisors \ r.divisors, Polynomial.cyclotomic i ℤ) =
      ∏ i ∈ n.divisors, Polynomial.cyclotomic i ℤ := by
    rw [mul_comm, Finset.prod_sdiff hsub]
  rw [hprod_r, hprod_n] at hsplit
  have hgeom : (Polynomial.X ^ r - 1 : Polynomial ℤ) *
      (∑ j ∈ Finset.range (n / r), (Polynomial.X ^ r : Polynomial ℤ) ^ j) =
      Polynomial.X ^ n - 1 := by
    rw [mul_comm, geom_sum_mul, ← pow_mul, Nat.mul_div_cancel' hrn]
  have hne0 : (Polynomial.X ^ r - 1 : Polynomial ℤ) ≠ 0 := by
    intro h0
    have := congrArg (Polynomial.eval (47 : ℤ)) h0
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_zero] at this
    have hgt : (1 : ℤ) < (47 : ℤ) ^ r := one_lt_pow₀ (by norm_num) (Nat.ne_of_gt hr)
    omega
  have heq : ∏ i ∈ n.divisors \ r.divisors, Polynomial.cyclotomic i ℤ =
      ∑ j ∈ Finset.range (n / r), (Polynomial.X ^ r : Polynomial ℤ) ^ j :=
    mul_left_cancel₀ hne0 (hsplit.trans hgeom.symm)
  have hmem : n ∈ n.divisors \ r.divisors := by
    rw [Finset.mem_sdiff, Nat.mem_divisors, Nat.mem_divisors]
    refine ⟨⟨dvd_rfl, Nat.ne_of_gt hn⟩, ?_⟩
    rintro ⟨hnr, _⟩
    exact hne (Nat.dvd_antisymm hrn hnr)
  have hdvd_poly : Polynomial.cyclotomic n ℤ ∣
      ∑ j ∈ Finset.range (n / r), (Polynomial.X ^ r : Polynomial ℤ) ^ j := by
    rw [← heq]
    exact Finset.dvd_prod_of_mem _ hmem
  rcases hdvd_poly with ⟨Q, hQ⟩
  refine ⟨Q.eval 47, ?_⟩
  have heval := congrArg (Polynomial.eval (47 : ℤ)) hQ
  simpa [Polynomial.eval_finsetSum] using heval

private lemma not_four_dvd_cyclotomic_eval_47 {n : ℕ} (hn3 : 3 ≤ n) :
    ¬ ((4 : ℤ) ∣ (Polynomial.cyclotomic n ℤ).eval 47) := by
  intro h4
  rcases Nat.exists_eq_two_pow_mul_odd (show n ≠ 0 by omega) with ⟨k, m, hm_odd, hkm⟩
  have hm_pos : 0 < m := by
    rcases hm_odd with ⟨t, rfl⟩
    omega
  by_cases hk0 : k = 0
  · subst hk0
    have hnm : n = m := by simpa using hkm
    have hdvd := cyclotomic_dvd_geom_sum_of_dvd (n := n) (r := 1) (by omega) (by decide)
      (one_dvd n) (by omega)
    have h2 : (2 : ℤ) ∣ ∑ j ∈ Finset.range n, (47 : ℤ) ^ j := by
      have hdvd' : (Polynomial.cyclotomic n ℤ).eval 47 ∣ ∑ j ∈ Finset.range n, (47 : ℤ) ^ j := by
        simpa using hdvd
      exact dvd_trans (dvd_trans (by decide : (2 : ℤ) ∣ 4) h4) hdvd'
    have hmod : ((∑ j ∈ Finset.range n, (47 : ℤ) ^ j : ℤ) : ZMod 2) = (n : ZMod 2) := by
      push_cast
      have h47 : (47 : ZMod 2) = 1 := by decide
      simp [h47]
    have hzero : ((∑ j ∈ Finset.range n, (47 : ℤ) ^ j : ℤ) : ZMod 2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 h2
    rw [hmod] at hzero
    have h2n : 2 ∣ n := (ZMod.natCast_eq_zero_iff n 2).1 hzero
    rw [hnm] at h2n
    rcases hm_odd with ⟨t, rfl⟩
    omega
  · by_cases hk1 : k = 1
    · subst hk1
      have hnm : n = 2 * m := by simpa using hkm
      have hm3 : 3 ≤ m := by
        rcases hm_odd with ⟨t, rfl⟩
        omega
      have hprod_n := Polynomial.prod_cyclotomic_eq_X_pow_sub_one (show 0 < n by omega) ℤ
      have hprod_m := Polynomial.prod_cyclotomic_eq_X_pow_sub_one hm_pos ℤ
      have hsub : m.divisors ⊆ n.divisors :=
        Nat.divisors_subset_of_dvd (by omega) (by rw [hnm]; exact dvd_mul_left m 2)
      have hsplit : (Polynomial.X ^ m - 1 : Polynomial ℤ) *
          (∏ i ∈ n.divisors \ m.divisors, Polynomial.cyclotomic i ℤ) =
          Polynomial.X ^ n - 1 := by
        rw [← hprod_m, ← hprod_n, mul_comm, Finset.prod_sdiff hsub]
      have hfac : (Polynomial.X ^ m - 1 : Polynomial ℤ) * (Polynomial.X ^ m + 1) =
          Polynomial.X ^ n - 1 := by
        rw [hnm, pow_mul']
        ring
      have hne0 : (Polynomial.X ^ m - 1 : Polynomial ℤ) ≠ 0 := by
        intro h0
        have := congrArg (Polynomial.eval (47 : ℤ)) h0
        simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_one, Polynomial.eval_zero] at this
        have hgt : (1 : ℤ) < (47 : ℤ) ^ m := one_lt_pow₀ (by norm_num) (Nat.ne_of_gt hm_pos)
        omega
      have heq_plus : ∏ i ∈ n.divisors \ m.divisors, Polynomial.cyclotomic i ℤ =
          Polynomial.X ^ m + 1 :=
        mul_left_cancel₀ hne0 (hsplit.trans hfac.symm)
      have h2mem : 2 ∈ n.divisors \ m.divisors := by
        rw [Finset.mem_sdiff, Nat.mem_divisors, Nat.mem_divisors]
        refine ⟨⟨by rw [hnm]; exact dvd_mul_right 2 m, by omega⟩, ?_⟩
        rintro ⟨h2m, _⟩
        rcases hm_odd with ⟨t, rfl⟩
        omega
      have hnmem : n ∈ (n.divisors \ m.divisors).erase 2 := by
        rw [Finset.mem_erase, Finset.mem_sdiff, Nat.mem_divisors, Nat.mem_divisors]
        refine ⟨by omega, ⟨dvd_rfl, by omega⟩, ?_⟩
        rintro ⟨hnm', _⟩
        have := Nat.le_of_dvd hm_pos hnm'
        omega
      have hprod2 : Polynomial.cyclotomic 2 ℤ *
          (∏ i ∈ (n.divisors \ m.divisors).erase 2, Polynomial.cyclotomic i ℤ) =
          Polynomial.X ^ m + 1 := by
        rw [Finset.mul_prod_erase (n.divisors \ m.divisors) (fun i => Polynomial.cyclotomic i ℤ) h2mem,
          heq_plus]
      have hcyc2 : Polynomial.cyclotomic 2 ℤ = Polynomial.X + 1 := Polynomial.cyclotomic_two ℤ
      have hsum_odd : (Polynomial.X + 1 : Polynomial ℤ) *
          (∑ j ∈ Finset.range m, (-Polynomial.X : Polynomial ℤ) ^ j) =
          Polynomial.X ^ m + 1 := by
        have hg := geom_sum_mul (-Polynomial.X : Polynomial ℤ) m
        have hodd_pow : (-Polynomial.X : Polynomial ℤ) ^ m = -Polynomial.X ^ m :=
          hm_odd.neg_pow Polynomial.X
        rw [hodd_pow] at hg
        linear_combination -hg
      have hne_x1 : (Polynomial.X + 1 : Polynomial ℤ) ≠ 0 := by
        intro h0
        have := congrArg (Polynomial.eval (47 : ℤ)) h0
        simp at this
      have heq_sum : ∏ i ∈ (n.divisors \ m.divisors).erase 2, Polynomial.cyclotomic i ℤ =
          ∑ j ∈ Finset.range m, (-Polynomial.X : Polynomial ℤ) ^ j := by
        rw [hcyc2] at hprod2
        exact mul_left_cancel₀ hne_x1 (hprod2.trans hsum_odd.symm)
      have hdvd_poly : Polynomial.cyclotomic n ℤ ∣
          ∑ j ∈ Finset.range m, (-Polynomial.X : Polynomial ℤ) ^ j := by
        rw [← heq_sum]
        exact Finset.dvd_prod_of_mem _ hnmem
      have hdvd_eval : (Polynomial.cyclotomic n ℤ).eval 47 ∣
          ∑ j ∈ Finset.range m, (-47 : ℤ) ^ j := by
        rcases hdvd_poly with ⟨Q, hQ⟩
        refine ⟨Q.eval 47, ?_⟩
        have heval := congrArg (Polynomial.eval (47 : ℤ)) hQ
        simpa [Polynomial.eval_finsetSum] using heval
      have h2 : (2 : ℤ) ∣ ∑ j ∈ Finset.range m, (-47 : ℤ) ^ j :=
        dvd_trans (dvd_trans (by decide : (2 : ℤ) ∣ 4) h4) hdvd_eval
      have hmod : ((∑ j ∈ Finset.range m, (-47 : ℤ) ^ j : ℤ) : ZMod 2) = (m : ZMod 2) := by
        push_cast
        have h47 : (-47 : ZMod 2) = 1 := by decide
        simp [h47]
      have hzero : ((∑ j ∈ Finset.range m, (-47 : ℤ) ^ j : ℤ) : ZMod 2) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 h2
      rw [hmod] at hzero
      have h2m : 2 ∣ m := (ZMod.natCast_eq_zero_iff m 2).1 hzero
      rcases hm_odd with ⟨t, rfl⟩
      omega
    · have hk2 : 2 ≤ k := by omega
      set r := 2 ^ (k - 1) * m
      have hr_pos : 0 < r := Nat.mul_pos (pow_pos (by decide) _) hm_pos
      have hn2r : n = 2 * r := by
        rw [hkm]
        have : 2 ^ k = 2 * 2 ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        rw [this, mul_assoc]
      have hdvd := cyclotomic_dvd_geom_sum_of_dvd (n := n) (r := r) (by omega) hr_pos
        (by rw [hn2r]; exact dvd_mul_left r 2) (by omega)
      have hdiv2 : n / r = 2 := by rw [hn2r, Nat.mul_div_cancel _ hr_pos]
      rw [hdiv2] at hdvd
      have h4plus : (4 : ℤ) ∣ 1 + (47 : ℤ) ^ r := by
        have hdvd' : (Polynomial.cyclotomic n ℤ).eval 47 ∣ 1 + (47 : ℤ) ^ r := by
          simpa [Finset.sum_range_succ] using hdvd
        exact dvd_trans h4 hdvd'
      have h2r : 2 ∣ r := by
        have : 2 ∣ 2 ^ (k - 1) := dvd_pow_self 2 (by omega)
        exact dvd_mul_of_dvd_left this m
      rcases h2r with ⟨s, hs⟩
      have hmod4 : ((1 + (47 : ℤ) ^ r : ℤ) : ZMod 4) = 2 := by
        rw [hs, pow_mul]
        push_cast
        have h2209 : (2209 : ZMod 4) = 1 := by decide
        rw [h2209, one_pow]
        decide
      have hzero : ((1 + (47 : ℤ) ^ r : ℤ) : ZMod 4) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).2 h4plus
      rw [hmod4] at hzero
      exact (by decide : (2 : ZMod 4) ≠ 0) hzero

private lemma not_sq_dvd_cyclotomic_of_dvd {n p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hpn : p ∣ n) (hn : 0 < n) :
    ¬ ((p : ℤ) ^ 2 ∣ (Polynomial.cyclotomic n ℤ).eval 47) := by
  intro hsq
  rcases hpn with ⟨r, hr⟩
  have hr_pos : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0, mul_zero] at hr
    omega
  have hdvd := cyclotomic_dvd_geom_sum_of_dvd (n := n) (r := r) hn hr_pos
    (by rw [hr]; exact dvd_mul_left r p) (by have := hp.one_lt; nlinarith)
  have hdivp : n / r = p := by rw [hr, Nat.mul_div_cancel _ hr_pos]
  rw [hdivp] at hdvd
  set y : ℕ := 47 ^ r
  have hy_pos : 1 ≤ y := Nat.one_le_pow _ _ (by decide)
  have hsq_sum : (p : ℤ) ^ 2 ∣ ∑ j ∈ Finset.range p, (y : ℤ) ^ j := by
    have hdvd' : (Polynomial.cyclotomic n ℤ).eval 47 ∣ ∑ j ∈ Finset.range p, (y : ℤ) ^ j := by
      simpa [y] using hdvd
    exact dvd_trans hsq hdvd'
  have hp_sum : p ∣ ∑ j ∈ Finset.range p, y ^ j := by
    have h1 : (p : ℤ) ∣ ∑ j ∈ Finset.range p, (y : ℤ) ^ j :=
      dvd_trans (dvd_pow_self (p : ℤ) two_ne_zero) hsq_sum
    exact_mod_cast h1
  have hp_yp : p ∣ y ^ p - 1 := by
    have hg : (∑ j ∈ Finset.range p, y ^ j) * (y - 1) = y ^ p - 1 := by
      have h1yp : 1 ≤ y ^ p := Nat.one_le_pow _ _ hy_pos
      zify [hy_pos, h1yp]
      simpa using geom_sum_mul (y : ℤ) p
    rw [← hg]
    exact dvd_mul_of_dvd_left hp_sum _
  have : Fact p.Prime := ⟨hp⟩
  have hy_mod_p : (y : ZMod p) = 1 := by
    have h1 : (y : ZMod p) ^ p = 1 := (zmod_pow_eq_one_iff_dvd hy_pos).2 hp_yp
    rwa [ZMod.pow_card] at h1
  have hp_y1 : p ∣ y - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hy_pos, hy_mod_p, Nat.cast_one, sub_self]
  rcases hp_y1 with ⟨t, ht⟩
  have hy_eq : y = 1 + p * t := by omega
  have hsum_zmod : ((∑ j ∈ Finset.range p, (y : ℤ) ^ j : ℤ) : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) := by
    have hterm : ∀ j ∈ Finset.range p, ((y : ZMod (p ^ 2)) ^ j) =
        1 + (j : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * (t : ZMod (p ^ 2)) := by
      intro j _
      rw [hy_eq]
      exact one_add_mul_pow_zmod_sq p t j
    push_cast
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
    have hsum_j : ∑ j ∈ Finset.range p, (j : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * (t : ZMod (p ^ 2)) = 0 := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      have htri : (∑ j ∈ Finset.range p, j) * p = (p * ((p - 1) / 2)) * p := by
        have hodd : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two (by omega))
        have hsum_nat := Finset.sum_range_id p
        have heven : 2 ∣ p - 1 := by omega
        rcases heven with ⟨u, hu⟩
        have htri_nat : p * (p - 1) / 2 = p * u := by
          rw [hu, ← mul_assoc, mul_comm p 2, mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
        have hu_eq : (p - 1) / 2 = u := by omega
        rw [hsum_nat, htri_nat, hu_eq]
      have hcast : (∑ j ∈ Finset.range p, (j : ZMod (p ^ 2))) * (p : ZMod (p ^ 2)) = 0 := by
        rw [← Nat.cast_sum, ← Nat.cast_mul, htri]
        have hdvd2 : p ^ 2 ∣ p * ((p - 1) / 2) * p := by
          rw [sq, mul_right_comm]
          exact dvd_mul_right (p * p) _
        exact (ZMod.natCast_eq_zero_iff _ _).2 hdvd2
      rw [hcast, zero_mul]
    rw [hsum_j, add_zero]
  have hzero : ((∑ j ∈ Finset.range p, (y : ℤ) ^ j : ℤ) : ZMod (p ^ 2)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 2)).2 (by simpa using hsq_sum)
  rw [hsum_zmod] at hzero
  have hdvd_self : p ^ 2 ∣ p := (ZMod.natCast_eq_zero_iff p (p ^ 2)).1 hzero
  have hle := Nat.le_of_dvd hp.pos hdvd_self
  nlinarith [hp.one_lt]

private theorem exists_isWieferich47_iff_exists_not_squarefree_cyclotomic :
    (∃ p : ℕ, IsWieferichPrimeInBase 47 p) ↔
      ∃ n : ℕ, 3 ≤ n ∧ ¬ Squarefree ((Polynomial.cyclotomic n ℤ).eval 47).natAbs := by
  constructor
  · rintro ⟨p, hw⟩
    have hp : p.Prime := hw.1
    have hnd : ¬ p ∣ 47 := hw.2.1
    have hp47 : p ≠ 47 := fun h => hnd (h ▸ dvd_rfl)
    set d := orderOf (47 : ZMod p)
    have hd3 : 3 ≤ d := orderOf_ge_three_of_isWieferich47 hw
    have hd_pos : 0 < d := by omega
    refine ⟨d, hd3, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    push Not
    refine ⟨p, hp, ?_⟩
    have hD : orderOf (47 : ZMod (p ^ 2)) = d := (isWieferich47_iff_orderOf_eq hp hp47).1 hw
    have hpow_sq : (47 : ZMod (p ^ 2)) ^ d = 1 := by
      rw [← hD]
      exact pow_orderOf_eq_one _
    have hsq_nat : p ^ 2 ∣ 47 ^ d - 1 := (zmod_pow_eq_one_iff_dvd (by decide)).1 hpow_sq
    have hsq_int : (p : ℤ) ^ 2 ∣ (47 : ℤ) ^ d - 1 := by
      have h1 : 1 ≤ 47 ^ d := Nat.one_le_pow _ _ (by decide)
      exact_mod_cast hsq_nat
    have hprod := congrArg (Polynomial.eval (47 : ℤ))
      (Polynomial.prod_cyclotomic_eq_X_pow_sub_one hd_pos ℤ)
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] at hprod
    rw [← hprod, ← Finset.mul_prod_erase _ _ (Nat.mem_divisors_self d (Nat.ne_of_gt hd_pos))] at hsq_int
    have hcop : IsCoprime ((p : ℤ) ^ 2)
        (∏ i ∈ d.divisors.erase d, (Polynomial.cyclotomic i ℤ).eval 47) := by
      refine IsCoprime.pow_left (IsCoprime.prod_right fun i hi => ?_)
      rw [Finset.mem_erase, Nat.mem_divisors] at hi
      rcases hi with ⟨hine, hid, _⟩
      have hi_pos : 0 < i := Nat.pos_of_dvd_of_pos hid hd_pos
      have hi_lt : i < d := lt_of_le_of_ne (Nat.le_of_dvd hd_pos hid) hine
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
      rw [Prime.coprime_iff_not_dvd hp_int]
      intro hpi
      have hp_pow : (p : ℤ) ∣ (47 : ℤ) ^ i - 1 :=
        dvd_trans hpi (cyclotomic_eval_dvd_pow_sub_one i hi_pos)
      have hp_nat : p ∣ 47 ^ i - 1 := by
        have h1 : 1 ≤ 47 ^ i := Nat.one_le_pow _ _ (by decide)
        exact_mod_cast hp_pow
      have hd_le : d ∣ i :=
        orderOf_dvd_of_pow_eq_one ((zmod_pow_eq_one_iff_dvd (by decide)).2 hp_nat)
      have := Nat.le_of_dvd hi_pos hd_le
      omega
    have hsq_cyc : (p : ℤ) ^ 2 ∣ (Polynomial.cyclotomic d ℤ).eval 47 :=
      hcop.dvd_of_dvd_mul_right hsq_int
    have hsq_abs : p * p ∣ ((Polynomial.cyclotomic d ℤ).eval 47).natAbs := by
      rw [← Int.natCast_dvd]
      simpa [sq] using hsq_cyc
    exact hsq_abs
  · rintro ⟨n, hn3, hnsq⟩
    rw [Nat.squarefree_iff_prime_squarefree] at hnsq
    push Not at hnsq
    rcases hnsq with ⟨p, hp, hpp⟩
    have hsq_int : (p : ℤ) ^ 2 ∣ (Polynomial.cyclotomic n ℤ).eval 47 := by
      rw [sq, ← Int.natCast_mul]
      exact Int.natCast_dvd.2 hpp
    by_cases hp2 : p = 2
    · subst hp2
      exact False.elim (not_four_dvd_cyclotomic_eval_47 hn3 (by simpa using hsq_int))
    · have hp3 : 3 ≤ p := by
        have := hp.two_le
        omega
      by_cases hpn : p ∣ n
      · exact False.elim (not_sq_dvd_cyclotomic_of_dvd hp hp3 hpn (by omega) hsq_int)
      · have hsq_pow_int : (p : ℤ) ^ 2 ∣ (47 : ℤ) ^ n - 1 :=
          dvd_trans hsq_int (cyclotomic_eval_dvd_pow_sub_one n (by omega))
        have hsq_pow : p ^ 2 ∣ 47 ^ n - 1 := by
          have h1 : 1 ≤ 47 ^ n := Nat.one_le_pow _ _ (by decide)
          exact_mod_cast hsq_pow_int
        exact ⟨p, isWieferich47_of_sq_dvd_pow_sub_one hp (by omega) hpn hsq_pow⟩

/-! ### Part III: Euler Prime-Reciprocal Divergence & Exact Cosine Character Decomposition -/

private lemma mainTerm_mono {X Y : ℕ} (hXY : X ≤ Y) : mainTerm X ≤ mainTerm Y := by
  unfold mainTerm
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    simp only [oddPrimesNe47, Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  · intro p _ _
    positivity

private lemma sum_odd_prime_recip_unbounded : ∀ B : ℝ, ∃ X : ℕ, B < mainTerm X := by
  intro B
  by_contra h
  push Not at h
  have hsum : Summable (fun p : Nat.Primes => (1 : ℝ) / ((p : ℕ) : ℝ)) := by
    refine summable_of_sum_le (c := B + (1 : ℝ) / 2 + (1 : ℝ) / 47)
      (fun p => by positivity) (fun s => ?_)
    let X : ℕ := s.sup (fun p => (p : ℕ))
    have hinj : ∀ a ∈ s, ∀ b ∈ s, (a : ℕ) = (b : ℕ) → a = b := fun _ _ _ _ hab => Subtype.ext hab
    have himg : ∑ p ∈ s, (1 : ℝ) / ((p : ℕ) : ℝ) =
        ∑ n ∈ s.image (fun p : Nat.Primes => (p : ℕ)), (1 : ℝ) / (n : ℝ) := by
      rw [Finset.sum_image (fun a ha b hb hab => hinj a ha b hb hab)]
    rw [himg]
    have hsub : s.image (fun p : Nat.Primes => (p : ℕ)) ⊆
        insert 2 (insert 47 (oddPrimesNe47 X)) := by
      intro n hn
      rcases Finset.mem_image.1 hn with ⟨p, hp, rfl⟩
      by_cases h2 : (p : ℕ) = 2
      · simp [h2]
      · by_cases h47 : (p : ℕ) = 47
        · simp [h47]
        · simp only [Finset.mem_insert]
          right; right
          simp only [oddPrimesNe47, Finset.mem_filter, Finset.mem_range]
          have hle : (p : ℕ) ≤ X := Finset.le_sup (f := fun q : Nat.Primes => (q : ℕ)) hp
          have h2le := p.prop.two_le
          exact ⟨by omega, p.prop, by omega, h47⟩
    have hle1 : ∑ n ∈ s.image (fun p : Nat.Primes => (p : ℕ)), (1 : ℝ) / (n : ℝ) ≤
        ∑ n ∈ insert 2 (insert 47 (oddPrimesNe47 X)), (1 : ℝ) / (n : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have h2_notin : (2 : ℕ) ∉ insert 47 (oddPrimesNe47 X) := by
      simp [oddPrimesNe47]
    have h47_notin : (47 : ℕ) ∉ oddPrimesNe47 X := by
      simp [oddPrimesNe47]
    rw [Finset.sum_insert h2_notin, Finset.sum_insert h47_notin] at hle1
    have hmain : mainTerm X ≤ B := h X
    unfold mainTerm at hmain
    simp only [one_div] at hmain hle1 ⊢
    norm_num at hle1 ⊢
    linarith
  exact Nat.Primes.not_summable_one_div hsum

private lemma cosine_orthogonality_odd_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (q : ℕ) :
    (if q % p = 0 then (1 : ℝ) else 0) =
      (1 : ℝ) / (p : ℝ) +
        (2 / (p : ℝ)) * ∑ a ∈ Finset.Icc 1 ((p - 1) / 2),
          Real.cos (2 * Real.pi * (a : ℝ) * (q : ℝ) / (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 hp.pos
  have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((q : ℂ) / (p : ℂ)))
  have hζ_pow : ∀ a : ℕ, ζ ^ a = Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * (q : ℂ) / (p : ℂ))) := by
    intro a
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have hζ_re : ∀ a : ℕ, (ζ ^ a).re = Real.cos (2 * Real.pi * (a : ℝ) * (q : ℝ) / (p : ℝ)) := by
    intro a
    rw [hζ_pow a]
    have harg : (2 * Real.pi * Complex.I * ((a : ℂ) * (q : ℂ) / (p : ℂ))) =
        ((2 * Real.pi * (a : ℝ) * (q : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_ofReal_mul_I_re]
  have hζ_eq_one : ζ = 1 ↔ q % p = 0 := by
    rw [Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨k, hk⟩
      have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : ((q : ℂ) / (p : ℂ)) = (k : ℂ) := by
        apply mul_left_cancel₀ h2pi
        linear_combination hk
      have hqp : (q : ℂ) = (k : ℂ) * (p : ℂ) := by
        have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
        exact (div_eq_iff hpC).1 hdiv
      have hqp_int : (q : ℤ) = k * (p : ℤ) := by
        exact_mod_cast hqp
      have hdvd_int : (p : ℤ) ∣ (q : ℤ) := ⟨k, by linarith⟩
      have hdvd : p ∣ q := Int.natCast_dvd_natCast.1 hdvd_int
      exact Nat.mod_eq_zero_of_dvd hdvd
    · intro hmod
      have hdvd : p ∣ q := Nat.dvd_of_mod_eq_zero hmod
      rcases hdvd with ⟨k, rfl⟩
      refine ⟨(k : ℤ), ?_⟩
      have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
      push_cast
      field_simp [hpC]
  have hsum_c : ∑ a ∈ Finset.range p, ζ ^ a = if q % p = 0 then (p : ℂ) else 0 := by
    by_cases hq : q % p = 0
    · have h1 : ζ = 1 := hζ_eq_one.2 hq
      simp [hq, h1]
    · have hne : ζ ≠ 1 := fun h1 => hq (hζ_eq_one.1 h1)
      rw [geom_sum_eq hne, if_neg hq]
      have hζp : ζ ^ p = 1 := by
        rw [hζ_pow p]
        have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
        have harg : 2 * Real.pi * Complex.I * ((p : ℂ) * (q : ℂ) / (p : ℂ)) =
            (q : ℕ) * (2 * Real.pi * Complex.I) := by
          field_simp [hpC]
        rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
      rw [hζp, sub_self, zero_div]
  have hsum_re : ∑ a ∈ Finset.range p, Real.cos (2 * Real.pi * (a : ℝ) * (q : ℝ) / (p : ℝ)) =
      if q % p = 0 then (p : ℝ) else 0 := by
    have hre := congrArg Complex.re hsum_c
    rw [Complex.re_sum] at hre
    have hlhs : ∑ a ∈ Finset.range p, (ζ ^ a).re =
        ∑ a ∈ Finset.range p, Real.cos (2 * Real.pi * (a : ℝ) * (q : ℝ) / (p : ℝ)) :=
      Finset.sum_congr rfl (fun a _ => hζ_re a)
    rw [hlhs] at hre
    split_ifs at hre ⊢ <;> simpa using hre
  have hodd : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two (by omega))
  set h := (p - 1) / 2
  have h2h : 2 * h + 1 = p := by omega
  have hsplit_range : Finset.range p =
      insert 0 (Finset.Icc 1 h ∪ Finset.Icc (h + 1) (p - 1)) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]
    omega
  have h0_notin : (0 : ℕ) ∉ Finset.Icc 1 h ∪ Finset.Icc (h + 1) (p - 1) := by
    simp
  have hdisj : Disjoint (Finset.Icc 1 h) (Finset.Icc (h + 1) (p - 1)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2
    omega
  have hsymm : ∑ a ∈ Finset.Icc (h + 1) (p - 1),
      Real.cos (2 * Real.pi * (a : ℝ) * (q : ℝ) / (p : ℝ)) =
      ∑ a ∈ Finset.Icc 1 h, Real.cos (2 * Real.pi * (a : ℝ) * (q : ℝ) / (p : ℝ)) := by
    refine Finset.sum_nbij (fun a => p - a) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_Icc] at ha ⊢
      omega
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
      dsimp only at hab
      omega
    · intro b hb
      simp only [Finset.mem_coe, Finset.mem_Icc] at hb
      refine ⟨p - b, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_coe, Finset.mem_Icc]
      omega
    · intro a ha
      simp only [Finset.mem_Icc] at ha
      have hpa : ((p - a : ℕ) : ℝ) = (p : ℝ) - (a : ℝ) := Nat.cast_sub (by omega)
      rw [hpa]
      have harg : 2 * Real.pi * ((p : ℝ) - (a : ℝ)) * (q : ℝ) / (p : ℝ) =
          -(2 * Real.pi * (a : ℝ) * (q : ℝ) / (p : ℝ)) - (-(q : ℤ) : ℤ) * (2 * Real.pi) := by
        push_cast
        field_simp [hp_ne]
        ring
      rw [harg, Real.cos_sub_int_mul_two_pi, Real.cos_neg]
  rw [hsplit_range, Finset.sum_insert h0_notin, Finset.sum_union hdisj, hsymm] at hsum_re
  have hcos0 : Real.cos (2 * Real.pi * ((0 : ℕ) : ℝ) * (q : ℝ) / (p : ℝ)) = 1 := by norm_num
  rw [hcos0] at hsum_re
  split_ifs at hsum_re ⊢
  · field_simp [hp_ne]
    linarith
  · field_simp [hp_ne]
    linarith

private lemma nat_sqrt_le_half_pred {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    Nat.sqrt p ≤ (p - 1) / 2 := by
  have hodd : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two (by omega))
  have hlt : Nat.sqrt p < (p - 1) / 2 + 1 := by
    rw [Nat.sqrt_lt']
    have h2 : 2 * ((p - 1) / 2 + 1) = p + 1 := by omega
    nlinarith
  omega

private lemma wieferichCount47_eq_main_add_low_add_high (X : ℕ) :
    (wieferichCount47 X : ℝ) = mainTerm X + lowFreqSum X + highFreqSum X := by
  unfold wieferichCount47 mainTerm lowFreqSum highFreqSum
  rw [Finset.card_filter, Nat.cast_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  simp only [oddPrimesNe47, Finset.mem_filter, Finset.mem_range] at hp
  rcases hp with ⟨_, hp_prime, hp3, hp47⟩
  have hnd47 : ¬ p ∣ 47 := by
    intro hdvd
    have hprime47 : Nat.Prime 47 := by decide
    rcases (Nat.dvd_prime hprime47).1 hdvd with h1 | h47
    · exact hp_prime.ne_one h1
    · exact hp47 h47
  have hiff : IsWieferichPrimeInBase 47 p ↔ fermatQuotient 47 p = 0 :=
    isWieferich_iff_fermatQuotient_eq_zero hp_prime (by decide) hnd47
  have hmod_iff : fermatQuotient 47 p % p = 0 ↔ fermatQuotient 47 p = 0 := by
    have hlt : fermatQuotient 47 p < p := Nat.mod_lt _ hp_prime.pos
    rw [Nat.mod_eq_of_lt hlt]
  have hcos := cosine_orthogonality_odd_prime hp_prime hp3 (fermatQuotient 47 p)
  have hlhs : ((if IsWieferichPrimeInBase 47 p then 1 else 0 : ℕ) : ℝ) =
      if fermatQuotient 47 p % p = 0 then (1 : ℝ) else 0 := by
    by_cases hw : IsWieferichPrimeInBase 47 p
    · have hq0 : fermatQuotient 47 p % p = 0 := hmod_iff.2 (hiff.1 hw)
      simp [hw, hq0]
    · have hq0 : fermatQuotient 47 p % p ≠ 0 := fun h => hw (hiff.2 (hmod_iff.1 h))
      simp [hw, hq0]
  rw [hlhs, hcos]
  have hle : Nat.sqrt p ≤ (p - 1) / 2 := nat_sqrt_le_half_pred hp_prime hp3
  have hpos_sqrt : 1 ≤ Nat.sqrt p := by
    rw [Nat.le_sqrt]
    omega
  have hIcc_union : Finset.Icc 1 ((p - 1) / 2) =
      Finset.Icc 1 (Nat.sqrt p) ∪ Finset.Icc (Nat.sqrt p + 1) ((p - 1) / 2) := by
    ext a
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hIcc_disj : Disjoint (Finset.Icc 1 (Nat.sqrt p))
      (Finset.Icc (Nat.sqrt p + 1) ((p - 1) / 2)) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp only [Finset.mem_Icc] at ha1 ha2
    omega
  rw [hIcc_union, Finset.sum_union hIcc_disj]
  ring

/-! ### Part IV: The Two-Step Frequency-Split Reduction -/

/-- Low-frequency Fermat-quotient cancellation (`1 ≤ a ≤ Nat.sqrt p`): for some `c < 1 / 2`,
the low-frequency cosine sum over odd primes `p ≤ X` (`p ≠ 47`) eventually exceeds `-c * M(X)`. -/
def H1 : Prop :=
  ∃ c : ℝ, c < (1 : ℝ) / 2 ∧
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      -(c * ∑ p ∈ (Finset.range (X + 1)).filter (fun p => p.Prime ∧ 3 ≤ p ∧ p ≠ 47),
          (1 : ℝ) / (p : ℝ)) ≤
        ∑ p ∈ (Finset.range (X + 1)).filter (fun p => p.Prime ∧ 3 ≤ p ∧ p ≠ 47),
          (2 / (p : ℝ)) * ∑ a ∈ Finset.Icc 1 (Nat.sqrt p),
            Real.cos (2 * Real.pi * (a : ℝ) * (((47 ^ (p - 1) - 1) / p % p : ℕ) : ℝ) / (p : ℝ))

/-- High-frequency Fermat-quotient cancellation (`Nat.sqrt p < a ≤ (p - 1) / 2`): for some
`c < 1 / 2`, the high-frequency cosine sum over odd primes `p ≤ X` (`p ≠ 47`) exceeds
`-c * M(X)` for arbitrarily large `X`. -/
def H2 : Prop :=
  ∃ c : ℝ, c < (1 : ℝ) / 2 ∧
    ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
      -(c * ∑ p ∈ (Finset.range (X + 1)).filter (fun p => p.Prime ∧ 3 ≤ p ∧ p ≠ 47),
          (1 : ℝ) / (p : ℝ)) ≤
        ∑ p ∈ (Finset.range (X + 1)).filter (fun p => p.Prime ∧ 3 ≤ p ∧ p ≠ 47),
          (2 / (p : ℝ)) * ∑ a ∈ Finset.Icc (Nat.sqrt p + 1) ((p - 1) / 2),
            Real.cos (2 * Real.pi * (a : ℝ) * (((47 ^ (p - 1) - 1) / p % p : ℕ) : ℝ) / (p : ℝ))

theorem main : H1 → H2 → type_of% @OMA.S_wp_are_there_any_wieferich_primes_in_base_47.main := by
  rintro ⟨c₁, hc₁, X₁, h1⟩ ⟨c₂, hc₂, h2⟩
  rcases sum_odd_prime_recip_unbounded 0 with ⟨X₂, hX₂⟩
  rcases h2 (max X₁ X₂) with ⟨X, hX, hhigh⟩
  have hX1 : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hX2 : X₂ ≤ X := le_trans (le_max_right _ _) hX
  have hlow : -(c₁ * mainTerm X) ≤ lowFreqSum X := h1 X hX1
  have hhigh' : -(c₂ * mainTerm X) ≤ highFreqSum X := hhigh
  have hMpos : 0 < mainTerm X := lt_of_lt_of_le hX₂ (mainTerm_mono hX2)
  have hcnt : (0 : ℝ) < (wieferichCount47 X : ℝ) := by
    rw [wieferichCount47_eq_main_add_low_add_high X]
    have hcoeff : 0 < 1 - c₁ - c₂ := by linarith
    have hprod : 0 < (1 - c₁ - c₂) * mainTerm X := mul_pos hcoeff hMpos
    linarith
  have hcnt_nat : 0 < wieferichCount47 X := by
    exact_mod_cast hcnt
  have hne : ((oddPrimesNe47 X).filter (fun p => IsWieferichPrimeInBase 47 p)).Nonempty :=
    Finset.card_pos.1 hcnt_nat
  rcases hne with ⟨p, hp⟩
  exact ⟨p, (Finset.mem_filter.1 hp).2⟩

/-- Stronger corollary: the same two hypotheses imply infinitely many base-47 Wieferich primes. -/
theorem infinitely_many_wieferich47_of_H1_H2 :
    H1 → H2 → {p : ℕ | IsWieferichPrimeInBase 47 p}.Infinite := by
  rintro ⟨c₁, hc₁, X₁, h1⟩ ⟨c₂, hc₂, h2⟩
  rw [Set.infinite_iff_exists_gt]
  intro N
  have hcoeff : 0 < 1 - c₁ - c₂ := by linarith
  rcases sum_odd_prime_recip_unbounded (((N + 1 : ℕ) : ℝ) / (1 - c₁ - c₂)) with ⟨X₂, hX₂⟩
  rcases h2 (max X₁ X₂) with ⟨X, hX, hhigh⟩
  have hX1 : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hX2 : X₂ ≤ X := le_trans (le_max_right _ _) hX
  have hlow : -(c₁ * mainTerm X) ≤ lowFreqSum X := h1 X hX1
  have hhigh' : -(c₂ * mainTerm X) ≤ highFreqSum X := hhigh
  have hM : ((N + 1 : ℕ) : ℝ) / (1 - c₁ - c₂) < mainTerm X :=
    lt_of_lt_of_le hX₂ (mainTerm_mono hX2)
  have hcnt : ((N + 1 : ℕ) : ℝ) < (wieferichCount47 X : ℝ) := by
    rw [wieferichCount47_eq_main_add_low_add_high X]
    have hmul : ((N + 1 : ℕ) : ℝ) < mainTerm X * (1 - c₁ - c₂) :=
      (div_lt_iff₀ hcoeff).1 hM
    linarith
  have hcnt_nat : N + 1 < wieferichCount47 X := by exact_mod_cast hcnt
  set S := (oddPrimesNe47 X).filter (fun p => IsWieferichPrimeInBase 47 p)
  by_contra hall
  push Not at hall
  have hsub : S ⊆ Finset.range (N + 1) := by
    intro p hp
    rw [Finset.mem_range]
    have hp_le : p ≤ N := hall p (Finset.mem_filter.1 hp).2
    omega
  have hcard_le : S.card ≤ N + 1 := by
    calc
      S.card ≤ (Finset.range (N + 1)).card := Finset.card_le_card hsub
      _ = N + 1 := Finset.card_range (N + 1)
  exact not_lt_of_ge hcard_le hcnt_nat

end OMA.R_wp_are_there_any_wieferich_primes_in_base_47_R1
