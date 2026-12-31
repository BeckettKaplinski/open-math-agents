import OMAReductions.R_oeis_a378550_R2

-- Credit: @antanairesis
-- Parent reduction by @MBimrose. Original statement by Sudharsan Rajendiran.
-- The first three lemmas adapt the author's even-case reduction R2.H2.R2.
-- Compare Proposition 11.31 of On the Almost Perfect Number Conjecture
-- (viXra 2610.0070) and Shnoudi on prime factors of odd almost perfect numbers.
-- Delete the smallest prime power. Division recovers the prime, then a single
-- valuation on the smaller square recovers the exponent and a final unit test.
namespace OMA.R_oeis_a378550_R2_H3_R2
open ArithmeticFunction Finset

lemma oddLength {p e : ℕ} (ho : Odd p)
    (hs : Odd (∑ i ∈ range (e + 1), p ^ i)) : Even e := by
  simpa [Finset.odd_sum_iff_odd_card_odd, ho.pow, Nat.odd_add] using hs

lemma divideGap {d s p g : ℕ} (hg : 0 < g) (ho : Odd p) (hs : s < 2 * d)
    (h : (2 * d - s) * (p * g + 1) = 2 * d * g + 1) :
    let D := 2 * d - s
    1 < D ∧ 2 * d / D = p ∧ 0 < 2 * d % D ∧ D = 1 + 2 * d % D * g := by
  intro D
  have pos : 0 < D := Nat.sub_pos_of_lt hs
  change D * (p * g + 1) = _ at h
  rw [mul_add, mul_one, ← mul_assoc] at h
  have ne : D ≠ 1 := by
    intro hd
    have heq : p = 2 * d := Nat.eq_of_mul_eq_mul_right hg (by simpa [hd] using h)
    exact ho.not_two_dvd_nat ⟨d, heq⟩
  have lt : D * p < 2 * d := Nat.lt_of_mul_lt_mul_right (show D * p * g < 2 * d * g by omega)
  have rep : D = 1 + (2 * d - D * p) * g := by
    rw [Nat.sub_mul]
    omega
  have hrem : 2 * d - D * p < D := by
    have := Nat.le_mul_of_pos_right (2 * d - D * p) hg
    omega
  obtain ⟨hq, ht⟩ := (Nat.div_mod_unique pos).mpr ⟨Nat.sub_add_cancel lt.le, hrem⟩
  exact ⟨by omega, hq, by omega, ht.symm ▸ rep⟩

lemma descend {p e d : ℕ} (hp : p.Prime) (ho : Odd p) (he : 0 < e)
    (hpd : ¬p ∣ d) (h : sigma 1 (p ^ e * d) + 1 = 2 * (p ^ e * d)) :
    let D := 2 * d - sigma 1 d
    let t := 2 * d % D
    Odd (sigma 1 d) ∧ Even e ∧ 1 < D ∧ 2 * d / D = p ∧ 0 < t ∧
      D = 1 + t * ∑ i ∈ range e, p ^ i := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (hp.coprime_pow_of_not_dvd hpd).symm,
    sigma_one_apply_prime_pow hp] at h
  obtain ⟨hG, hσ⟩ : Odd (∑ i ∈ range (e + 1), p ^ i) ∧ Odd (sigma 1 d) :=
    Nat.odd_mul.mp (Nat.odd_iff.mpr (by omega))
  have hg : 0 < ∑ i ∈ range e, p ^ i :=
    Finset.sum_pos (fun i _ => pow_pos hp.pos i) (nonempty_range_iff.mpr he.ne')
  rw [geom_sum_succ'] at h
  have hs : sigma 1 d < 2 * d := lt_of_mul_lt_mul_left
    (show p ^ e * sigma 1 d < p ^ e * (2 * d) by nlinarith) (Nat.zero_le _)
  refine ⟨hσ, oddLength ho hG, divideGap hg ho hs ?_⟩
  rw [← geom_sum_succ, geom_sum_succ', Nat.sub_mul]
  exact Nat.sub_eq_of_eq_add (by nlinarith)

lemma oddSquare {n : ℕ} (hn : Odd n) (hs : Odd (sigma 1 n)) :
    ∃ x : ℕ, n = x ^ 2 := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  refine ⟨∏ p : ↥n.primeFactors, (p : ℕ) ^ (n.factorization p / 2), ?_⟩
  rw [← Finset.prod_pow]
  refine (Nat.prod_primeFactors_coe_pow_factorization hn0).trans (prod_congr rfl ?_)
  intro p _
  obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp p.property
  have hnd := Nat.not_dvd_ordCompl hp hn0
  rw [← Nat.ordProj_mul_ordCompl_eq_self n p,
    isMultiplicative_sigma.map_mul_of_coprime (hp.coprime_pow_of_not_dvd hnd).symm,
    sigma_one_apply_prime_pow hp] at hs
  have h := Nat.even_iff.mp (oddLength (hn.of_dvd_nat hd) (Nat.odd_mul.mp hs).1)
  rw [← pow_mul]
  exact congrArg ((p : ℕ) ^ ·) (by omega)

/-- Every divisor of 2x²−1 lies in the two classes where 2 splits. -/
lemma splitTwo {x q : ℕ} (h : q ∣ 2 * x ^ 2 - 1) (hx : 0 < x) :
    q % 8 = 1 ∨ q % 8 = 7 := by
  have hx' : 1 ≤ 2 * x ^ 2 := Nat.succ_le_of_lt (by positivity)
  have hq : Odd q := Odd.of_dvd_nat (Nat.odd_iff.mpr (by omega)) h
  have hm : (1 : ℕ) ≡ 2 * x ^ 2 [MOD q] := (Nat.modEq_iff_dvd' hx').mpr h
  have hj : jacobiSym (2 * (x : ℤ) ^ 2) q = 1 := by
    rw [← jacobiSym.one_left q]
    apply jacobiSym.mod_left'
    exact_mod_cast (show (2 * x ^ 2) % q = 1 % q from hm.symm)
  by_contra hbad
  rw [jacobiSym.mul_left, jacobiSym.pow_left, jacobiSym.at_two hq,
    ZMod.χ₈_nat_eq_if_mod_eight, if_neg (by rw [Nat.odd_iff.mp hq]; decide),
    if_neg hbad] at hj
  nlinarith [sq_nonneg (jacobiSym x q)]

/-- The unit part of s+1−p is the remainder in the division recovering p.
No search over exponents is needed. -/
lemma recover {p e d s : ℕ} (hp : p.Prime) (ho : Odd p) (hpd : ¬p ∣ d)
    (hs : s < 2 * d) (hq : 2 * d / (2 * d - s) = p)
    (ht : 0 < 2 * d % (2 * d - s))
    (hD : 2 * d - s = 1 + 2 * d % (2 * d - s) * ∑ i ∈ range e, p ^ i) :
    let t := 2 * d % (2 * d - s)
    p * s + 2 * d = p * (2 * d) + t ∧
      (s + 1 - p).factorization p = e ∧ ordCompl[p] (s + 1 - p) = t := by
  intro t
  have hdiv : (2 * d - s) * p + t = 2 * d := by
    rw [← hq]
    exact Nat.div_add_mod _ _
  have hmul : p * s + 2 * d = p * (2 * d) + t := by
    rw [Nat.sub_mul] at hdiv
    have := Nat.mul_le_mul_right p hs.le
    rw [mul_comm p s, mul_comm p (2 * d)]
    omega
  have hpt : ¬p ∣ t := by
    intro hd
    have hpd' : p ∣ 2 * d := hdiv ▸ dvd_add (dvd_mul_left _ _) hd
    exact (hp.dvd_mul.mp hpd').elim (fun h2 => ho.not_two_dvd_nat
      ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2 ▸ dvd_refl _)) hpd
  have hg : p * (∑ i ∈ range e, p ^ i) + 1 = (∑ i ∈ range e, p ^ i) + p ^ e := by
    rw [← geom_sum_succ, sum_range_succ]
  have hu : s + 1 - p = p ^ e * t := by
    have hs' : 2 * d - s + s = 2 * d := Nat.sub_add_cancel hs.le
    change _ = 1 + t * _ at hD
    rw [hD] at hdiv hs'
    apply Nat.sub_eq_of_eq_add
    nlinarith [congrArg (· * t) hg]
  rw [hu]
  refine ⟨hmul, ?_, Nat.ordCompl_pow_mul_of_not_dvd e hp hpt⟩
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) ht.ne', Finsupp.add_apply,
    hp.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hpt, add_zero]

lemma subseries {p m k : ℕ} (hp : 1 < p) (hk : k ∣ m) :
    (∑ i ∈ range k, p ^ i) ∣ (∑ i ∈ range m, p ^ i) := by
  apply (Nat.mul_dvd_mul_iff_right (Nat.sub_pos_of_lt hp)).mp
  simpa only [geom_sum_mul_of_one_le (le_of_lt hp)] using
    (show p ^ k - 1 ∣ p ^ m - 1 from Nat.pow_sub_one_dvd_pow_sub_one p hk)

lemma oddResidue {p : ℕ} (ho : Odd p) : p ^ 2 % 8 = 1 := by
  rw [Nat.pow_mod]
  have : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
    have := Nat.odd_iff.mp ho
    omega
  rcases this with h | h | h | h <;> rw [h]

lemma unitThree {x : ℕ} (h : ¬3 ∣ x) : x ^ 2 % 3 = 1 := by
  rw [Nat.pow_mod]
  have : x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases this with h | h <;> rw [h]

lemma seriesMod {p m : ℕ} (h : p ^ 2 ≡ 1 [MOD m]) (a : ℕ) :
    (∑ i ∈ range (2 * a + 1), p ^ i) ≡ 1 + a * (p + 1) [MOD m] := by
  induction a
  · simpa using (Nat.ModEq.refl (n := m) 1)
  rename_i a ih
  rw [Nat.mul_succ, show 2 * a + 2 + 1 = 2 * a + 1 + 1 + 1 by omega,
    geom_sum_succ, geom_sum_succ]
  rw [mul_add, mul_one, ← mul_assoc, ← sq, add_assoc]
  simpa only [one_mul, Nat.succ_mul, ← add_assoc] using
    (h.mul ih).add (Nat.ModEq.refl (p + 1))

/-- The constraint applies to every divisor of e+1. The length five
is independently excluded by the divisor 11 of 121. -/
lemma threeLengths {e : ℕ} (he : 0 < e) (hev : Even e)
    (h : ∀ q, q ∣ ∑ i ∈ range (e + 1), (3 : ℕ) ^ i → q % 8 = 1 ∨ q % 8 = 7) :
    12 ≤ e ∧ 4 ∣ e ∧ ¬5 ∣ e + 1 ∧ (∀ k, k ∣ e + 1 → k % 4 = 1) := by
  have hd : ∀ k, k ∣ e + 1 → k % 4 = 1 := by
    intro k hk
    have hk' := (show Odd (e + 1) from hev.add_one).of_dvd_nat hk
    obtain ⟨a, ha⟩ := hk'
    subst k
    have hu := h _ (subseries (by decide : 1 < 3) hk)
    have hm := seriesMod (by decide : 3 ^ 2 ≡ 1 [MOD 8]) a
    unfold Nat.ModEq at hm
    omega
  have h5 : ¬5 ∣ e + 1 := by
    intro h5
    have h11 : 11 ∣ ∑ i ∈ range 5, (3 : ℕ) ^ i := by decide
    have := h 11 (h11.trans (subseries (by decide) h5))
    omega
  have h4 := hd (e + 1) (dvd_refl _)
  have h3 : ¬3 ∣ e + 1 := fun h3 => (by decide : 3 % 4 ≠ 1) (hd 3 h3)
  have hne4 : e ≠ 4 := by rintro rfl; exact h5 (by decide)
  have hne8 : e ≠ 8 := by rintro rfl; exact h3 (by decide)
  exact ⟨by omega, by omega, h5, hd⟩

lemma threeUnit {e b s t : ℕ} (he : 4 ∣ e) (hb : Odd b) (h3 : ¬3 ∣ b)
    (h : ((∑ i ∈ range (e + 1), (3 : ℕ) ^ i) * s) % 8 = 1)
    (hr : 3 * s + 2 * b ^ 2 = 3 * (2 * b ^ 2) + t) :
    t % 24 = 23 := by
  obtain ⟨a, rfl⟩ := he
  have hg : (∑ i ∈ range (4 * a + 1), (3 : ℕ) ^ i) % 8 = 1 := by
    have hm := seriesMod (by decide : 3 ^ 2 ≡ 1 [MOD 8]) (2 * a)
    unfold Nat.ModEq at hm
    rw [← mul_assoc] at hm
    exact hm.trans (by omega)
  rw [Nat.mul_mod, hg, one_mul, Nat.mod_mod] at h
  have hb' := oddResidue hb
  have hb'' := unitThree h3
  omega

lemma fiveRestrictions {e b s t : ℕ} (he : Even e) (h3 : ¬3 ∣ b)
    (hs : (∑ i ∈ range (e + 1), (5 : ℕ) ^ i) % 8 = 1 ∨
      (∑ i ∈ range (e + 1), (5 : ℕ) ^ i) % 8 = 7)
    (h : (∑ i ∈ range (e + 1), (5 : ℕ) ^ i) * s + 1 = 2 * (5 ^ e * b ^ 2))
    (hr : 5 * s + 2 * b ^ 2 = 5 * (2 * b ^ 2) + t) :
    (e % 8 = 0 ∨ e % 8 = 2) ∧ 3 ∣ t := by
  obtain ⟨a, ha⟩ := he
  rw [← two_mul] at ha
  subst e
  have hm := seriesMod (by decide : 5 ^ 2 ≡ 1 [MOD 8]) a
  unfold Nat.ModEq at hm
  refine ⟨by omega, ?_⟩
  have hg : (∑ i ∈ range (2 * a + 1), (5 : ℕ) ^ i) ≡ 1 [MOD 3] :=
    (seriesMod (by decide : 5 ^ 2 ≡ 1 [MOD 3]) a).trans (by unfold Nat.ModEq; omega)
  have hb : b ^ 2 ≡ 1 [MOD 3] := unitThree h3
  have hp : 5 ^ (2 * a) ≡ 1 [MOD 3] := by
    rw [pow_mul]
    simpa only [one_pow] using (show 5 ^ 2 ≡ 1 [MOD 3] by decide).pow a
  have ht := (hg.mul (Nat.ModEq.refl s)).add (Nat.ModEq.refl 1)
  rw [h] at ht
  have ht' := ht.symm.trans ((Nat.ModEq.refl 2).mul (hp.mul hb))
  unfold Nat.ModEq at ht' hb
  omega

lemma sigmaBound {n : ℕ} (hn : n ≠ 0) :
    sigma 1 n * (∏ q ∈ n.primeFactors, (q - 1)) ≤ n * (∏ q ∈ n.primeFactors, q) := by
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
  conv_rhs => lhs; rw [Nat.prod_primeFactors_pow_factorization hn]
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  intro q hq
  simp only [mul_one, geom_sum_mul_of_one_le (Nat.prime_of_mem_primeFactors hq).one_le,
    pow_succ]
  exact Nat.sub_le _ _

lemma ratioStep {p q : ℕ} (h : p + 2 ≤ q) :
    (2 * p + 1) * q ^ 2 ≤ (2 * (p + 2) + 1) * (q - 1) ^ 2 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show p + 2 + r - 1 = p + 1 + r by omega]
  ring_nf; omega

/-- Telescope over the sorted odd primes above p.
Using 2p+1 here retains the half-unit shift in the bound. -/
lemma ratioProduct (S : Finset ℕ) {p : ℕ} (h : ∀ q ∈ S, p + 2 ≤ q ∧ Odd q) :
    (2 * p + 1) * (∏ q ∈ S, q) ^ 2 ≤
      (2 * p + 1 + 4 * S.card) * (∏ q ∈ S, (q - 1)) ^ 2 := by
  induction S using Finset.induction_on_min generalizing p
  · simp
  rename_i q S hmin ih
  have hnot : q ∉ S := fun hq => lt_irrefl q (hmin q hq)
  obtain ⟨hq, hqo⟩ := h q (mem_insert_self _ _)
  have hr := ih (p := p + 2) (by
    intro r hr
    obtain ⟨_, hro⟩ := h r (mem_insert_of_mem hr)
    have := hmin r hr
    exact ⟨by have := Nat.odd_iff.mp hqo; have := Nat.odd_iff.mp hro; omega, hro⟩)
  rw [prod_insert hnot, prod_insert hnot, card_insert_of_notMem hnot,
    mul_pow, mul_pow, ← mul_assoc]
  refine (Nat.mul_le_mul_right _ (ratioStep hq)).trans ?_
  rw [mul_right_comm, mul_comm ((q - 1) ^ 2), ← mul_assoc,
    show 2 * p + 1 + 4 * (S.card + 1) = 2 * (p + 2) + 1 + 4 * S.card by omega]
  exact Nat.mul_le_mul_right _ hr

lemma cardBound {p k U L : ℕ} (ho : Odd p)
    (hl : 2 * (p - 1) * L < p * U)
    (hr : (2 * p + 1) * U ^ 2 ≤ (2 * p + 1 + 4 * k) * L ^ 2) :
    3 * p ≤ 2 * k + 5 := by
  have h := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hl (by decide : 2 ≠ 0))
    (show 0 < 2 * p + 1 by omega)
  rw [mul_pow, mul_pow p, mul_left_comm (2 * p + 1) (p ^ 2)] at h
  have h' := h.trans_le (Nat.mul_le_mul_left (p ^ 2) hr)
  rw [← mul_assoc, ← mul_assoc (p ^ 2)] at h'
  have h'' := Nat.lt_of_mul_lt_mul_right h'
  have hp := Nat.odd_iff.mp ho
  by_contra hn
  have hbad : 4 * k + 13 ≤ 6 * p := by omega
  obtain ⟨z, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
  rw [Nat.succ_sub_one] at h''
  nlinarith only [h'', Nat.mul_le_mul_right ((z + 1) ^ 2) hbad]

/-- The cofactor must have at least (3p−5)/2 distinct prime divisors.
This estimate grows with the least prime and requires no enumeration. -/
lemma manyPrimes {p b : ℕ} (ho : Odd p) (hb : Odd b) (hmin : p < b.minFac)
    (hs : 2 * (p - 1) * b ^ 2 < p * sigma 1 (b ^ 2)) :
    3 * p ≤ 2 * b.primeFactors.card + 5 := by
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb
  have ha := sigmaBound (pow_ne_zero 2 hb0)
  rw [Nat.primeFactors_pow _ (by decide : 2 ≠ 0)] at ha
  have hL : 0 < ∏ q ∈ b.primeFactors, (q - 1) :=
    prod_pos fun q hq => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hq).one_lt
  have hx := Nat.mul_lt_mul_of_pos_right hs hL
  rw [mul_assoc p] at hx
  have hy := hx.trans_le (Nat.mul_le_mul_left p ha)
  rw [mul_right_comm, mul_left_comm p, mul_comm (b ^ 2)] at hy
  refine cardBound ho (Nat.lt_of_mul_lt_mul_right hy) (ratioProduct _ ?_)
  intro q hq
  have hq' := Nat.dvd_of_mem_primeFactors hq
  have hl := hmin.trans_le (Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hq).two_le hq')
  have hoq := hb.of_dvd_nat hq'
  exact ⟨by have := Nat.odd_iff.mp ho; have := Nat.odd_iff.mp hoq; omega, hoq⟩

/-- First test. Remove the power of 3. The remaining square determines both
its exponent and the unit part. All divisors of the series length must pass. -/
def H1 : Prop := ∀ b : ℕ, 1 < b → Odd b → ¬3 ∣ b →
  let s := sigma 1 (b ^ 2)
  let e := (s - 2).factorization 3
  let t := ordCompl[3] (s - 2)
  12 ≤ e → 4 ∣ e → ¬5 ∣ e + 1 → (∀ k, k ∣ e + 1 → k % 4 = 1) →
  t % 24 = 23 → 3 * s ≠ 4 * b ^ 2 + t

/-- Second test. Remove the power of 5 when 3 is absent. -/
def H2 : Prop := ∀ b : ℕ, Odd b → ¬3 ∣ b → ¬5 ∣ b → 5 ≤ b.primeFactors.card →
  let s := sigma 1 (b ^ 2)
  let e := (s - 4).factorization 5
  let t := ordCompl[5] (s - 4)
  2 ≤ e → (e % 8 = 0 ∨ e % 8 = 2) → 3 ∣ t → 5 * s ≠ 8 * b ^ 2 + t

/-- Third test. The quotient specifies the only possible missing prime.
As this prime increases, so does the minimum number of other primes. -/
def H3 : Prop := ∀ b : ℕ, Odd b →
  let s := sigma 1 (b ^ 2)
  let D := 2 * b ^ 2 - s
  let p := 2 * b ^ 2 / D
  let e := (s + 1 - p).factorization p
  1 < D → 7 ≤ p → p.Prime → p < b.minFac → 3 * p ≤ 2 * b.primeFactors.card + 5 →
  2 ≤ e → Even e → (s % 8 = 1 ∨ s % 8 = 7) →
  2 * b ^ 2 % D ≠ ordCompl[p] (s + 1 - p)

lemma productResidues {n A B : ℕ} (hn : Odd n) (hs : sigma 1 n + 1 = 2 * n)
    (h : sigma 1 n = A * B) :
    A * B % 8 = 1 ∧ (∀ q, q ∣ A → q % 8 = 1 ∨ q % 8 = 7) ∧
      (B % 8 = 1 ∨ B % 8 = 7) := by
  obtain ⟨x, rfl⟩ := oddSquare hn (Nat.odd_iff.mpr (by omega))
  have hx : Odd x := hn.of_dvd_nat (dvd_pow_self _ (by decide : 2 ≠ 0))
  have pos : 0 < x := by have := Nat.odd_iff.mp hx; omega
  have h8 := oddResidue hx
  have hy : 2 * x ^ 2 - 1 = A * B := by omega
  refine ⟨by omega, fun q hq => splitTwo ?_ pos, splitTwo ?_ pos⟩
  · exact hy.symm ▸ hq.trans (dvd_mul_right _ _)
  exact hy.symm ▸ dvd_mul_left _ _

lemma cofactor (h₁ : H1) (h₂ : H2) (h₃ : H3) {p e b : ℕ}
    (hp : p.Prime) (ho : Odd p) (he : 0 < e) (hb : Odd b) (hb1 : 1 < b)
    (hm : p < b.minFac) (hpd : ¬p ∣ b ^ 2)
    (h : sigma 1 (p ^ e * b ^ 2) + 1 = 2 * (p ^ e * b ^ 2)) : False := by
  obtain ⟨_, hev, hD, hq, ht, hgap⟩ := descend hp ho he hpd h
  obtain ⟨hr, hv, hu⟩ := recover hp ho hpd (by omega : sigma 1 (b ^ 2) < 2 * b ^ 2) hq ht hgap
  have hcard := manyPrimes ho hb hm (by
    rw [show 2 * (p - 1) * b ^ 2 = p * (2 * b ^ 2) - 2 * b ^ 2 by
      rw [mul_comm 2, mul_assoc, Nat.sub_mul, one_mul]]
    have := Nat.le_mul_of_pos_left (2 * b ^ 2) hp.pos
    omega)
  have he2 : 2 ≤ e := by have := Nat.even_iff.mp hev; omega
  have hpb : ¬p ∣ b := fun hpb => hpd (dvd_pow hpb (by decide))
  have hmul : sigma 1 (p ^ e * b ^ 2) = (∑ i ∈ range (e + 1), p ^ i) * sigma 1 (b ^ 2) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (hp.coprime_pow_of_not_dvd hpd).symm,
      sigma_one_apply_prime_pow hp]
  obtain ⟨h8, hA, hB⟩ := productResidues (ho.pow.mul hb.pow) h hmul
  rw [hmul] at h
  by_cases h3 : p = 3
  · subst h3
    obtain ⟨h12, h4, h5, hd⟩ := threeLengths he hev hA
    have ht3 := threeUnit h4 hb hpb h8 hr
    specialize h₁ b hb1 hb hpb
    dsimp only at h₁
    rw [show sigma 1 (b ^ 2) - 2 = sigma 1 (b ^ 2) + 1 - 3 by omega, hu, hv] at h₁
    exact h₁ h12 h4 h5 hd ht3 (by omega)
  have hp5 : 5 ≤ p := by have := Nat.odd_iff.mp ho; have := hp.two_le; omega
  by_cases h5 : p = 5
  · subst h5
    have hb3 : ¬3 ∣ b := fun h3b => by
      have := Nat.minFac_le_of_dvd (by decide : 2 ≤ 3) h3b
      omega
    obtain ⟨he8, ht5⟩ := fiveRestrictions hev hb3 (hA _ (dvd_refl _)) h hr
    specialize h₂ b hb hb3 hpb (by omega)
    dsimp only at h₂
    rw [show sigma 1 (b ^ 2) - 4 = sigma 1 (b ^ 2) + 1 - 5 by omega, hu, hv] at h₂
    exact h₂ he2 he8 ht5 (by omega)
  have hp7 : 7 ≤ p := by have := Nat.odd_iff.mp ho; omega
  specialize h₃ b hb
  dsimp only at h₃
  rw [hq, hu, hv] at h₃
  exact h₃ hD hp7 hp hm hcard he2 hev hB rfl

theorem main : H1 → H2 → H3 → OMA.R_oeis_a378550_R2.H3 := by
  intro h₁ h₂ h₃ n hn hn1 hσ
  by_contra hn'
  let p := n.minFac
  let e := n.factorization p
  let d := ordCompl[p] n
  have hp : p.Prime := Nat.minFac_prime hn'
  have hpn : p ∣ n := Nat.minFac_dvd _
  have ho := hn.of_dvd_nat hpn
  have h0 : n ≠ 0 := by omega
  have he : 0 < e := (hp.dvd_iff_one_le_factorization h0).mp hpn
  have hd : ¬p ∣ d := Nat.not_dvd_ordCompl hp h0
  have hdn : d ∣ n := Nat.ordCompl_dvd n p
  have h : sigma 1 (p ^ e * d) + 1 = 2 * (p ^ e * d) := by
    have heq : p ^ e * d = n := Nat.ordProj_mul_ordCompl_eq_self n p
    rw [heq]
    omega
  obtain ⟨hs, _, hD, _⟩ := descend hp ho he hd h
  have hod := hn.of_dvd_nat hdn
  obtain ⟨b, hb⟩ := oddSquare hod hs
  have hbd : b ∣ d := hb.symm ▸ dvd_pow_self b (by decide : 2 ≠ 0)
  have hob := hod.of_dvd_nat hbd
  have hb1 : 1 < b := by
    have := Nat.odd_iff.mp hob
    by_contra! hle
    have hone : b = 1 := by omega
    simp [hb, hone] at hD
  have hq := Nat.minFac_prime hb1.ne'
  have hqb := Nat.minFac_dvd b
  have hneq : p ≠ b.minFac := fun heq => hd (heq.symm ▸ (hqb.trans hbd))
  have hle : p ≤ b.minFac := Nat.minFac_le_of_dvd hq.two_le (hqb.trans (hbd.trans hdn))
  rw [hb] at hd h
  exact cofactor h₁ h₂ h₃ hp ho he hob hb1 (lt_of_le_of_ne hle hneq) hd h

end OMA.R_oeis_a378550_R2_H3_R2
