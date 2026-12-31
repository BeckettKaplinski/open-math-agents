import OMAReductions.R_oeis_a000166_R1_H3_R3

-- Reduction oeis-a000166.R1.H3.R3.H2.R1 of step oeis-a000166.R1.H3.R3.H2
-- Credit: @GTXFerrari

/-
Write m = n−1 and C = D(m−1)+D(m). Here 121 divides m and the multiplicity
of 11 in C is exactly one. Extract the maximal kth power from 11m, writing
11m = b^k r. The putative equation mC = a^k now gives rC = 11w^k.

The factor 11 has disappeared from r. An elementary signed recurrence
modulo 27 restricts the residual exponent of 3 to 0, 2 or k−2. Any other
prime of r exceeds 71 and satisfies the signed derangement congruence.
There is no assumption classifying these exceptional primes.
-/

namespace OMA.R_oeis_a000166_R1_H3_R3_H2_R1

open OMA.R_oeis_a000166_R1_H3_R3

/-- In the absence of further exceptional primes there are at most three
possible multipliers, independently of the size of the prime exponent. -/
def H1 : Prop :=
  ∀ n k b e w : ℕ, 10000 < n → k.Prime → Odd k → 121 ∣ n - 1 →
    (e = 0 ∨ e = 2 ∨ e + 2 = k) →
    11 * (n - 1) = b ^ k * 3 ^ e →
    3 ^ e * (numDerangements (n - 1) + numDerangements (n - 2)) ≠ 11 * w ^ k

/-- A nonstandard multiplier must involve a large exceptional prime, and
every prime divisor other than 3 must be such a prime. -/
def H2 : Prop :=
  ∀ n k b r w : ℕ, 10000 < n → k.Prime → Odd k → 121 ∣ n - 1 →
    (r.factorization 3 = 0 ∨ r.factorization 3 = 2 ∨ r.factorization 3 + 2 = k) →
    (∀ p : ℕ, p.Prime → r.factorization p < k) →
    (∃ p : ℕ, p.Prime ∧ p ∣ r ∧ 71 < p) →
    (∀ p : ℕ, p.Prime → p ∣ r → p ≠ 3 → 71 < p ∧
      ((-1 : ℤ) ^ (p - 1) * (numDerangements (p - 1) : ℤ) ≡ 1 [ZMOD (p : ℤ)])) →
    11 * (n - 1) = b ^ k * r →
    r * (numDerangements (n - 1) + numDerangements (n - 2)) ≠ 11 * w ^ k

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a70c86cbfa1c74c86bcbbc4273642955b19d8cc2/reductions/oeis-a000166.R1.H3.R1.lean#L46-L84 (via LTS Wiki)
/-- Extract the maximal kth-power divisor without assuming a classification
of the primes in the remaining factor. -/
lemma extract (M k : ℕ) (hM : M ≠ 0) (hk : 0 < k) :
    ∃ b r : ℕ, M = b ^ k * r ∧ r ≠ 0 ∧
      ∀ p : ℕ, r.factorization p = M.factorization p % k := by
  let b := Nat.floorRoot k M
  have hb : b ≠ 0 := Nat.floorRoot_ne_zero.mpr ⟨hk.ne', hM⟩
  obtain ⟨r, hr⟩ := (Nat.floorRoot_pow_dvd : b ^ k ∣ M)
  have hr0 : r ≠ 0 := by intro h; apply hM; rw [hr, h, mul_zero]
  refine ⟨b, r, hr, hr0, fun p => ?_⟩
  have hbval : b.factorization p = M.factorization p / k := by
    simp [b, Nat.factorization_floorRoot]
  have h := congrArg (fun x : ℕ => x.factorization p) hr
  rw [Nat.factorization_mul (pow_ne_zero _ hb) hr0, Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hbval] at h
  have hdiv := Nat.mod_add_div (M.factorization p) k
  omega

/-- At indices m = n−1 divisible by 27 the cofactor has exactly two factors of 3. -/
lemma cofactor_three (n : ℕ) (hn : 2 < n) (hm : 27 ∣ n - 1) :
    (numDerangements (n - 1) + numDerangements (n - 2)).factorization 3 = 2 := by
  let C := numDerangements (n - 1) + numDerangements (n - 2)
  have h1 : (n - 1) % 27 = 0 := Nat.mod_eq_zero_of_dvd hm
  have h2 : (n - 2) % 27 = 26 := by omega
  have hs := (A000166.signed_mod_reduce 27 (n - 1)).sub
    (A000166.signed_mod_reduce 27 (n - 2))
  rw [h1, h2] at hs
  have he : (-1 : ℤ) ^ (n - 1) * (numDerangements (n - 1) : ℤ) -
      (-1 : ℤ) ^ (n - 2) * (numDerangements (n - 2) : ℤ) =
      (-1 : ℤ) ^ (n - 1) * (C : ℤ) := by
    have hpow : (-1 : ℤ) ^ (n - 1) = (-1 : ℤ) ^ (n - 2) * (-1) := by
      rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
    dsimp only [C]
    push_cast
    rw [hpow]
    ring
  rw [he] at hs
  have hres : (-1 : ℤ) ^ (n - 1) * (C : ℤ) ≡ 18 [ZMOD 27] :=
    hs.trans (by decide +kernel)
  have hmod : 9 ∣ C ∧ ¬ 27 ∣ C := by
    change ((-1 : ℤ) ^ (n - 1) * (C : ℤ)) % 27 = 18 % 27 at hres
    rcases Nat.even_or_odd (n - 1) with heven | hodd
    · rw [heven.neg_one_pow, one_mul] at hres
      omega
    · rw [hodd.neg_one_pow, neg_one_mul] at hres
      omega
  have hne : C ≠ 0 := by intro h; exact hmod.2 (by rw [h]; exact dvd_zero _)
  have hl := (Nat.prime_three.pow_dvd_iff_le_factorization (k := 2) hne).mp hmod.1
  have hu : ¬ 3 ≤ C.factorization 3 :=
    fun h => hmod.2 ((Nat.prime_three.pow_dvd_iff_le_factorization (k := 3) hne).mpr h)
  change C.factorization 3 = 2
  omega

lemma exponent_three {n a k : ℕ} (hn : 2 < n) (hk : 3 ≤ k)
    (h9 : ¬ (n % 9 = 4 ∨ n % 9 = 7)) (heq : numDerangements n = a ^ k) :
    let e := (n - 1).factorization 3 % k
    e = 0 ∨ e = 2 ∨ e + 2 = k := by
  dsimp only
  by_cases h3 : 3 ∣ n - 1
  · have hm : n - 1 ≠ 0 := by omega
    by_cases h27 : 27 ∣ n - 1
    · have hc := cofactor_three n hn h27
      have hnz : numDerangements (n - 1) + numDerangements (n - 2) ≠ 0 := by
        intro h; rw [h] at hc; simp at hc
      have hd : k ∣ (n - 1).factorization 3 + 2 := by
        have hd' : k ∣ (numDerangements n).factorization 3 := by
          rw [heq, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
          exact dvd_mul_right _ _
        have hrec := numDerangements_add_two (n - 2)
        rw [show n - 2 + 2 = n by omega, show n - 2 + 1 = n - 1 by omega,
          add_comm (numDerangements (n - 2))] at hrec
        rwa [hrec, Nat.factorization_mul hm hnz, Finsupp.add_apply, hc] at hd'
      let e := (n - 1).factorization 3 % k
      have hl : e < k := Nat.mod_lt _ (by omega)
      have hd' : k ∣ e + 2 := by
        apply Nat.dvd_of_mod_eq_zero
        unfold e
        rw [Nat.mod_add_mod]
        exact Nat.mod_eq_zero_of_dvd hd
      obtain ⟨q, hq⟩ := hd'
      have hq1 : q = 1 := by
        by_contra h
        by_cases hz : q = 0
        · rw [hz, mul_zero] at hq; omega
        have := Nat.mul_le_mul_left k (show 2 ≤ q by omega)
        omega
      rw [hq1, mul_one] at hq
      exact Or.inr (Or.inr hq)
    · have hl := (Nat.prime_three.pow_dvd_iff_le_factorization (k := 2) hm).mp
        (show 9 ∣ n - 1 by omega)
      have hu : ¬ 3 ≤ (n - 1).factorization 3 :=
        fun h => h27 ((Nat.prime_three.pow_dvd_iff_le_factorization (k := 3) hm).mpr h)
      right; left
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
  · left; rw [Nat.factorization_eq_zero_of_not_dvd h3, Nat.zero_mod]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a70c86cbfa1c74c86bcbbc4273642955b19d8cc2/reductions/oeis-a000166.R1.H3.R1.lean#L88-L98 (via LTS Wiki)
/-- Cancel the extracted kth power after moving the factor 11 to the index. -/
lemma cancel_shift {m C a k b r : ℕ} (hC : 11 ∣ C) (hm : m ≠ 0) (hk : 0 < k)
    (he : m * C = a ^ k) (hf : 11 * m = b ^ k * r) :
    ∃ w : ℕ, r * C = 11 * w ^ k := by
  have hb : b ≠ 0 := by
    intro h
    rw [h, zero_pow hk.ne', zero_mul] at hf
    exact (mul_ne_zero (by decide) hm) hf
  obtain ⟨c, hc⟩ := hC
  have hpow : a ^ k = b ^ k * (r * c) := by
    rw [← he, hc, ← mul_assoc (b ^ k), ← hf]; ac_rfl
  obtain ⟨w, hw⟩ := (Nat.pow_dvd_pow_iff hk.ne').mp (show b ^ k ∣ a ^ k from ⟨_, hpow⟩)
  have hrc : r * c = w ^ k := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos (Nat.pos_of_ne_zero hb) k)
    rw [← hpow, hw, mul_pow]
  refine ⟨w, ?_⟩
  rw [hc, ← hrc]; ac_rfl

theorem main : H1 → H2 → OMA.R_oeis_a000166_R1_H3_R3.H2 := by
  intro h1 h2 n a k hn _ hk hodd _ h9 _ _ _ h121 h11 heq
  let m := n - 1
  let C := numDerangements (n - 1) + numDerangements (n - 2)
  have hm : m ≠ 0 := by dsimp [m]; omega
  have h11p : Nat.Prime 11 := by decide
  have hne : 11 * m ≠ 0 := mul_ne_zero (by decide) hm
  have hC : 11 ∣ C := by
    have hc := Lift.C_mod n (by omega) h121
    dsimp only [C]
    omega
  have hrec : m * C = a ^ k := by
    have h := numDerangements_add_two (n - 2)
    rw [show n - 2 + 2 = n by omega, show n - 2 + 1 = n - 1 by omega,
      add_comm (numDerangements (n - 2)), heq] at h
    exact h.symm
  obtain ⟨b, r, hf, hr, hv⟩ := extract (11 * m) k hne hk.pos
  obtain ⟨w, hw⟩ := cancel_shift hC hm hk.pos hrec hf
  have h11r : r.factorization 11 = 0 := by
    rw [hv, Nat.factorization_mul (by decide) hm, Finsupp.add_apply, h11p.factorization_self,
      add_comm, Nat.mod_eq_zero_of_dvd h11]
  have hval (p : ℕ) (hp : p.Prime) (hne11 : p ≠ 11) :
      r.factorization p = m.factorization p % k := by
    have hnd : ¬ p ∣ 11 := fun h => hne11 ((Nat.prime_dvd_prime_iff_eq hp h11p).mp h)
    rw [hv, Nat.factorization_mul (by decide) hm, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, zero_add]
  have h3 : r.factorization 3 = 0 ∨ r.factorization 3 = 2 ∨ r.factorization 3 + 2 = k := by
    rw [hval 3 Nat.prime_three (by decide)]
    exact exponent_three (n := n) (by omega) (hk.odd_iff.mp hodd) h9 heq
  have hlarge : ∀ p : ℕ, p.Prime → p ∣ r → p ≠ 3 → 71 < p ∧
      ((-1 : ℤ) ^ (p - 1) * (numDerangements (p - 1) : ℤ) ≡ 1 [ZMOD (p : ℤ)]) := by
    intro p hp hpr hp3
    have hpos := (hp.dvd_iff_one_le_factorization hr).mp hpr
    have hp11 : p ≠ 11 := by intro h; rw [h, h11r] at hpos; omega
    rw [hval p hp hp11] at hpos
    have hpm : p ∣ m := by
      by_contra h
      rw [Nat.factorization_eq_zero_of_not_dvd h, Nat.zero_mod] at hpos
      omega
    have hex : ((-1 : ℤ) ^ (p - 1) * (numDerangements (p - 1) : ℤ) ≡ 1 [ZMOD (p : ℤ)]) := by
      by_contra h
      have hdiv := A000166.power_exponent_dvd_inherited_factorization (n := n) (by omega) hp hpm h heq
      have hz : m.factorization p % k = 0 := Nat.mod_eq_zero_of_dvd hdiv
      omega
    exact ⟨Classical.byContradiction fun h => Lift.good71 ⟨p, by omega⟩ hp hp3 hp11 hex, hex⟩
  by_cases hx : ∃ p : ℕ, p.Prime ∧ p ∣ r ∧ 71 < p
  · have hfree (p : ℕ) (_ : p.Prime) : r.factorization p < k := by
      rw [hv]; exact Nat.mod_lt _ hk.pos
    exact h2 n k b r w hn hk hodd h121 h3 hfree hx hlarge hf hw
  · have hrpow : r = 3 ^ r.factorization 3 := by
      apply Nat.eq_of_factorization_eq hr (by positivity)
      intro p
      rw [Nat.prime_three.factorization_pow, Finsupp.single_apply]
      by_cases hp3 : p = 3
      · subst p; simp
      rw [if_neg (Ne.symm hp3)]
      by_cases hp : p.Prime
      · exact Nat.factorization_eq_zero_of_not_dvd
          (fun h => hx ⟨p, hp, h, (hlarge p hp h hp3).1⟩)
      · exact Nat.factorization_eq_zero_of_not_prime _ hp
    rw [hrpow] at hf hw
    exact h1 n k b (r.factorization 3) w hn hk hodd h121 h3 hf hw

end OMA.R_oeis_a000166_R1_H3_R3_H2_R1
