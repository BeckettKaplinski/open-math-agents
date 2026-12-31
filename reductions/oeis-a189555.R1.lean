import OMAStatements.S_oeis_a189555

-- Reduction oeis-a189555.R1 of A189555: Numbers n such that x' = n has two solutions, where x' is the arithmetic derivative (A003415) of x.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a189555_R1

/-
We work at odd prime squares. O counts distinct odd products obtained by
adjoining a forced prime to a squarefree product of 8, 16, ... primes.
E counts possible halves of even solutions. The identity proved below
is valid for every odd prime, including those where either count vanishes.

Keep the bases for which O is at most two. At each of these, put k = 2 - O.
There are choose(E,k) choices of k even solutions. Count extensions by
multiplying choose(E,k+1) by k+1. Their difference gives a lower bound
for the indicator of exactly two solutions in all.

The first hypothesis asks only for unboundedly many retained bases.
The other two compare the sums of choices and extensions separately
against a common weight, scaled by 60. For O equal to 0, 1, 2, the
respective comparison values per base are 1/12, 1/3, 1. All three
estimates remain open. In particular no density for the retained bases
or independence of the two searches is assumed.
-/

open OMA.S_oeis_a189555

private lemma d_zero : arithDeriv 0 = 0 := by simp [arithDeriv]
private lemma d_one : arithDeriv 1 = 0 := by simp [arithDeriv]

private lemma d_prime {p : ℕ} (hp : p.Prime) : arithDeriv p = 1 := by
  simp [arithDeriv, hp.primeFactors, hp.factorization, Nat.div_self hp.pos]

private lemma d_extend {a : ℕ} {s : Finset ℕ} (h : a.primeFactors ⊆ s) (b : ℕ) :
    (∑ p ∈ s, a.factorization p * (a*b / p)) = arithDeriv a * b := by
  rw [arithDeriv, Finset.sum_mul]
  symm
  refine (Finset.sum_congr rfl (fun p hp => ?_)).trans (Finset.sum_subset h ?_)
  · rw [mul_assoc, Nat.mul_comm a b, Nat.mul_div_assoc b (Nat.dvd_of_mem_primeFactors hp),
      Nat.mul_comm b]
  · intro p _ hn
    rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hn
    rw [hn, zero_mul]

/-- Leibniz rule, with no restriction on common prime factors. -/
private lemma d_mul (a b : ℕ) :
    arithDeriv (a*b) = arithDeriv a * b + arithDeriv b * a := by
  by_cases ha : a = 0
  · simp [ha, d_zero]
  by_cases hb : b = 0
  · simp [hb, d_zero]
  unfold arithDeriv at *
  rw [Nat.primeFactors_mul ha hb, Nat.factorization_mul ha hb]
  simp only [Finsupp.add_apply, add_mul, Finset.sum_add_distrib]
  rw [d_extend Finset.subset_union_left, mul_comm a b, d_extend Finset.subset_union_right]
  rfl

private lemma d_pos {x : ℕ} (hx : 1 < x) : 0 < arithDeriv x := by
  obtain ⟨p,hp,y,rfl⟩ := Nat.exists_prime_and_dvd (by omega : x ≠ 1)
  rw [d_mul, d_prime hp, one_mul]
  have : y ≠ 0 := by rintro rfl; simp at hx
  omega

private lemma d_mod {a b : ℕ} : arithDeriv (a*b) % a = arithDeriv a * b % a := by
  rw [d_mul, Nat.add_mul_mod_self_right]

/-- If p divides x, the product rule forces another factor p. Removing
both leaves 2b + p D(b) = p, impossible for odd p. -/
private lemma no_common {x p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h : arithDeriv x = p^2) :
    ¬ p ∣ x := by
  rintro ⟨a,rfl⟩
  rw [d_mul, d_prime hp, one_mul] at h
  have ha : p ∣ a := by
    exact (Nat.dvd_add_iff_left (dvd_mul_left p (arithDeriv a))).mpr
      (by rw [h]; exact dvd_pow_self p (by decide))
  obtain ⟨b,rfl⟩ := ha
  rw [d_mul, d_prime hp, one_mul, sq] at h
  have eq : 2*b + arithDeriv b*p = p := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    linear_combination h
  by_cases hb : 1 < b
  · have := Nat.mul_le_mul_right p (d_pos hb)
    simp at this
    omega
  interval_cases b <;> simp [d_zero,d_one] at eq
  · exact hp.ne_zero eq.symm
  · exact h2 eq.symm

private lemma odd8 {a : ℕ} (ha : Odd a) : a^2 ≡ 1 [MOD 8] := by
  rw [Nat.odd_iff] at ha
  have h : a^2 % 8 = (a % 8)^2 % 8 := Nat.pow_mod a 2 8
  rw [Nat.ModEq, h]
  have : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
  rcases this with h1|h1|h1|h1 <;> rw [h1] <;> decide

private lemma j_mod {a b n : ℕ} (h : a % n = b % n) :
    jacobiSym a n = jacobiSym b n := by
  rw [jacobiSym.mod_left, jacobiSym.mod_left (b : ℤ), ← Int.natCast_emod, ← Int.natCast_emod, h]

private lemma j_step {p a : ℕ} (hp : p.Prime) (hop : Odd p) (ha : Odd a)
    (hj : jacobiSym (arithDeriv (p*a)) (p*a) ≠ 0) :
    jacobiSym (arithDeriv (p*a)) (p*a) =
      (-1 : ℤ) ^ (p / 2 * (a / 2)) * jacobiSym (arithDeriv a) a := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have ha0 : a ≠ 0 := by rw [Nat.odd_iff] at ha; omega
  let : NeZero a := ⟨ha0⟩
  have hjp : jacobiSym (arithDeriv (p*a)) p = jacobiSym a p := by
    apply j_mod
    rw [d_mod, d_prime hp, one_mul]
  have hja : jacobiSym (arithDeriv (p*a)) a =
      jacobiSym (arithDeriv a) a * jacobiSym p a := by
    rw [← jacobiSym.mul_left, ← Nat.cast_mul]
    apply j_mod
    rw [mul_comm p a, d_mod]
  rw [jacobiSym.mul_right, hjp, hja] at hj ⊢
  have hc : Int.gcd (p : ℤ) (a : ℤ) = 1 := by
    by_contra h
    rw [jacobiSym.eq_zero_iff.mpr ⟨ha0,h⟩] at hj
    simp at hj
  rw [jacobiSym.quadratic_reciprocity ha hop, mul_comm (a / 2)]
  linear_combination jacobiSym (arithDeriv a) a * (-1 : ℤ) ^ (p / 2 * (a / 2)) *
    (jacobiSym.sq_one hc)

/-- For odd x coprime to D(x), track the Jacobi symbol and the residue
of x D(x) together. Adjoining a prime adds the reciprocity exponent
to j and four times that exponent to the correction modulo eight. -/
private lemma jacobi_length {x : ℕ} (ho : Odd x)
    (hj : jacobiSym (arithDeriv x) x ≠ 0) :
    ∃ j : ℕ, jacobiSym (arithDeriv x) x = (-1 : ℤ)^j ∧
      x * arithDeriv x + 1 ≡ x + x.primeFactorsList.length + 4*j [MOD 8] := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x = 1
    · subst x
      exact ⟨0, by simp, by simp [d_one, Nat.ModEq]⟩
    obtain ⟨p, hp, a, rfl⟩ := Nat.exists_prime_and_dvd hx
    obtain ⟨hop, hoa⟩ := Nat.odd_mul.mp ho
    have ha : 0 < a := by have := Nat.odd_iff.mp hoa; omega
    have hs := j_step hp hop hoa hj
    rw [hs] at hj ⊢
    obtain ⟨j, ej, hjc⟩ := ih a (by nlinarith [hp.two_le]) hoa
      (by intro hz; rw [hz,mul_zero] at hj; contradiction)
    refine ⟨p / 2 * (a / 2) + j, by rw [pow_add, ej], ?_⟩
    rw [(Nat.perm_primeFactorsList_mul hp.ne_zero ha.ne').length_eq,
      List.length_append, Nat.primeFactorsList_prime hp, List.length_singleton,
      d_mul, d_prime hp, one_mul]
    have hop2 := Nat.odd_iff.mp hop
    have hoa2 := Nat.odd_iff.mp hoa
    have hid : 4 * (p / 2 * (a / 2)) + p + a = p*a+1 := by
      have he : (2 * (p/2) + 1) * (2 * (a/2) + 1) = p * a := by
        congr 1 <;> omega
      have hp2 : 2 * (p/2) + 1 = p := by omega
      have ha2 : 2 * (a/2) + 1 = a := by omega
      linear_combination he - hp2 - ha2
    calc
      p*a * (a + arithDeriv a * p) + 1 =
          a^2 * p + p^2 * (a * arithDeriv a) + 1 := by ring
      _ ≡ 1*p + 1*(a*arithDeriv a) + 1 [MOD 8] :=
        (((odd8 hoa).mul_right p).add ((odd8 hop).mul_right _)).add_right _
      _ ≡ _ [MOD 8] := by
        simp only [one_mul, mul_add]
        unfold Nat.ModEq at *
        omega

private lemma symbol_sq {p a : ℕ} (hc : p.Coprime a) :
    jacobiSym (↑(p^2) : ℤ) a = 1 := by
  push_cast
  rw [sq, jacobiSym.mul_left, ← sq]
  apply jacobiSym.sq_one
  rwa [Int.gcd_natCast_natCast]

private lemma prime_sq_free {p x : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h : arithDeriv x = p^2) : Squarefree x := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  rintro q hq ⟨b,rfl⟩
  have hd : q ∣ p^2 := by
    rw [← h, d_mul, d_mul, d_prime hq]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_add (dvd_mul_left _ _) (dvd_mul_left _ _)) _)
      (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  have he := (Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow hd)
  rcases he with he|rfl
  · exact hq.ne_one he
  · exact no_common hp hp2 h (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)

/-- For an odd prime-square derivative the symbol is positive. This eliminates
odd inputs with five factors, in addition to the three-factor exclusion. -/
private lemma odd_len {p x : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h : arithDeriv x = p^2) (ho : Odd x) :
    x.primeFactorsList.length % 8 = 1 ∧ 9 ≤ x.primeFactorsList.length := by
  have ej : jacobiSym (arithDeriv x) x = 1 := by
    rw [h]
    exact symbol_sq (hp.coprime_iff_not_dvd.mpr (no_common hp hp2 h))
  obtain ⟨j, hj, hm⟩ := jacobi_length ho (by simp [ej])
  have j2 : j % 2 = 0 := by
    rw [ej, neg_one_pow_eq_pow_mod_two] at hj
    by_contra hj2
    rw [show j % 2 = 1 by omega] at hj
    norm_num at hj
  have hmod := ((odd8 (hp.odd_of_ne_two hp2)).mul_left x).add_right 1
  rw [h] at hm
  have hlen : x.primeFactorsList.length % 8 = 1 := by
    simp only [Nat.ModEq, mul_one] at hm hmod
    omega
  refine ⟨hlen, ?_⟩
  by_contra! hsmall
  obtain ⟨q, hq⟩ := List.length_eq_one_iff.mp
    (by omega : x.primeFactorsList.length = 1)
  have hx : x = q := by
    have := Nat.prod_primeFactorsList (by have := Nat.odd_iff.mp ho; omega : x ≠ 0)
    simpa [hq] using this.symm
  have hqp : q.Prime := Nat.prime_of_mem_primeFactorsList (n := x) (by simp [hq])
  rw [hx, d_prime hqp] at h
  nlinarith [hp.two_le]

private lemma even_square_sign {a j : ℕ} (ha : Odd a)
    (hj : jacobiSym 2 a = (-1 : ℤ)^j) : a^2 ≡ 1+8*j [MOD 16] := by
  have h := Nat.odd_iff.mp ha
  rw [jacobiSym.at_two ha, ZMod.χ₈_nat_eq_if_mod_eight, if_neg (by omega),
    neg_one_pow_eq_pow_mod_two] at hj
  have aux : a % 16 < 16 := Nat.mod_lt _ (by decide)
  have hmod := Nat.pow_mod a 2 16
  have h1 : j % 2 = 0 ∨ j % 2 = 1 := by omega
  rw [Nat.ModEq, hmod]
  rcases h1 with hj2|hj2 <;> rw [hj2] at hj <;> norm_num at hj
  · have ht : a % 16 = 1 ∨ a % 16 = 7 ∨ a % 16 = 9 ∨ a % 16 = 15 := by omega
    rcases ht with h2|h2|h2|h2 <;> rw [h2] <;> omega
  · have ht : a % 16 = 3 ∨ a % 16 = 5 ∨ a % 16 = 11 ∨ a % 16 = 13 := by omega
    rcases ht with h2|h2|h2|h2 <;> rw [h2] <;> omega

private lemma d_two (m : ℕ) :
    arithDeriv (2*m) = m + 2*arithDeriv m := by
  rw [d_mul, d_prime Nat.prime_two, one_mul, mul_comm (arithDeriv m)]

/-- Here the symbol of D(m) equals the symbol of 2. Its sign accounts
for the residue of m squared modulo sixteen. -/
private lemma even_len {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h : arithDeriv (2*m) = p^2) :
    Odd m ∧ 2*m.primeFactorsList.length + 2*m ≡ m*p^2+1 [MOD 16] := by
  have hc := hp.coprime_iff_not_dvd.mpr (no_common hp hp2 h)
  have hcm := Nat.Coprime.coprime_dvd_right (dvd_mul_left m 2) hc
  rw [d_two] at h
  have hm : Odd m := by
    have hpo := Nat.odd_iff.mp ((hp.odd_of_ne_two hp2).pow (n := 2))
    rw [Nat.odd_iff]
    omega
  have hs : jacobiSym 2 m * jacobiSym (arithDeriv m) m = 1 := by
    rw [← symbol_sq hcm, ← jacobiSym.mul_left]
    norm_cast
    apply j_mod
    rw [← h, Nat.add_mod_left]
  have he : jacobiSym 2 m = jacobiSym (arithDeriv m) m := by
    have h2 : (jacobiSym 2 m)^2 = 1 := by
      rw [jacobiSym.at_two hm, ZMod.χ₈_nat_eq_if_mod_eight, if_neg (by simp [Nat.odd_iff.mp hm])]
      split <;> norm_num
    linear_combination jacobiSym (arithDeriv m) m * h2 - jacobiSym 2 m * hs
  obtain ⟨j,hj,hmod⟩ := jacobi_length hm (by intro hz; rw [hz,mul_zero] at hs; contradiction)
  have he2 := even_square_sign hm (he.trans hj)
  have eq : m*p^2 = m^2 + 2*(m*arithDeriv m) := by rw [← h]; ring
  refine ⟨hm, ?_⟩
  unfold Nat.ModEq at *
  omega

private lemma d_bound (a q : ℕ) (ha : a ≠ 0) (hq : ∀ t ∈ a.primeFactors, t ≤ q) :
    a.primeFactorsList.length * a ≤ q * arithDeriv a := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases h : a = 1
    · simp [h]
    obtain ⟨p, hp, b, rfl⟩ := Nat.exists_prime_and_dvd h
    obtain ⟨_, hb⟩ := mul_ne_zero_iff.mp ha
    rw [Nat.primeFactors_mul hp.ne_zero hb, Finset.forall_mem_union] at hq
    have hpq := hq.1 p (by simp [hp.primeFactors])
    have hrec := ih b (by nlinarith [hp.two_le, Nat.pos_of_ne_zero hb]) hb hq.2
    rw [(Nat.perm_primeFactorsList_mul hp.ne_zero hb).length_eq, List.length_append,
      Nat.primeFactorsList_prime hp, List.length_singleton, d_mul, d_prime hp, one_mul]
    calc
      _ = p * b + p * (b.primeFactorsList.length * b) := by ring
      _ ≤ q * b + p * (q * arithDeriv b) :=
        Nat.add_le_add (Nat.mul_le_mul_right b hpq) (Nat.mul_le_mul_left p hrec)
      _ = _ := by ring

/-- Remove a largest prime q. Each of the other factors contributes at
least a to q D(a), which bounds the remaining product a by p²/9. -/
private lemma odd_decomp {p x : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h : arithDeriv x = p^2) (ho : Odd x) :
    ∃ a q : ℕ, x = q*a ∧ q.Prime ∧ Odd a ∧ Odd q ∧ Squarefree a ∧
      8 ≤ a.primeFactorsList.length ∧ a.primeFactorsList.length % 8 = 0 ∧
      a ≤ p^2/9 ∧ 0 < arithDeriv a ∧ a + q * arithDeriv a = p^2 := by
  obtain ⟨h1, h9⟩ := odd_len hp hp2 h ho
  have hx : x ≠ 0 := by have := Nat.odd_iff.mp ho; omega
  have hne : x ≠ 1 := by rintro rfl; simp at h9
  obtain ⟨s, hs, hsd⟩ := Nat.exists_prime_and_dvd hne
  have hnf : x.primeFactors.Nonempty := ⟨s, Nat.mem_primeFactors.mpr ⟨hs,hsd,hx⟩⟩
  obtain ⟨q,hqm,hmax⟩ : ∃ q ∈ x.primeFactors, ∀ t ∈ x.primeFactors, t ≤ q :=
    ⟨_, Finset.max'_mem _ hnf, fun t ht => Finset.le_max' _ t ht⟩
  obtain ⟨hq,⟨a,rfl⟩,_⟩ := Nat.mem_primeFactors.mp hqm
  have ha := (mul_ne_zero_iff.mp hx).2
  have hsf := (prime_sq_free hp hp2 h).squarefree_of_dvd (dvd_mul_left a q)
  have hlen := (Nat.perm_primeFactorsList_mul hq.ne_zero ha).length_eq
  rw [List.length_append, Nat.primeFactorsList_prime hq, List.length_singleton] at hlen
  have h8 : 8 ≤ a.primeFactorsList.length := by omega
  have ha1 : 1 < a := by
    have : a ≠ 1 := by rintro rfl; simp at h8
    omega
  rw [Nat.primeFactors_mul hq.ne_zero ha, Finset.forall_mem_union] at hmax
  have hb := d_bound _ _ ha hmax.2
  have he := Nat.mul_le_mul_right a h8
  rw [d_mul, d_prime hq, one_mul, mul_comm (arithDeriv a)] at h
  exact ⟨a,q,rfl,hq,(Nat.odd_mul.mp ho).2,(Nat.odd_mul.mp ho).1,hsf,h8,
    by omega, by omega, d_pos ha1,h⟩

/-- For each a the equation determines q. Taking the image counts a product
only once even if several factorizations pass the test. -/
private lemma odd_code {p x : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    x ∈ (((Finset.Icc 1 (p^2/9)).filter fun a =>
      Odd a ∧ Squarefree a ∧ 8 ≤ a.primeFactorsList.length ∧
      a.primeFactorsList.length % 8 = 0 ∧
      let q := (p^2 - a) / arithDeriv a
      q.Prime ∧ Odd q ∧ a + q * arithDeriv a = p^2).image
      (fun a => ((p^2 - a) / arithDeriv a) * a)) ↔ Odd x ∧ arithDeriv x = p^2 := by
  constructor
  · intro hx
    obtain ⟨a,hfa,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨_,ha,_,_,_,hq,hqo,he⟩ := Finset.mem_filter.mp hfa
    refine ⟨Nat.odd_mul.mpr ⟨hqo,ha⟩, ?_⟩
    rw [d_mul, d_prime hq, one_mul, mul_comm (arithDeriv a)]
    exact he
  · rintro ⟨ho,h⟩
    obtain ⟨a,q,hx,hq,ha,hqo,hsf,hl,hl8,hle,hd,he⟩ := odd_decomp hp hp2 h ho
    have hqv : (p^2-a)/arithDeriv a = q := by
      rw [← he, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hd]
    refine Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨by have := Nat.odd_iff.mp ha; omega,hle⟩,ha,hsf,hl,hl8,?_⟩,?_⟩
    · simp only [hqv]
      exact ⟨hq,hqo,he⟩
    · rw [hqv,hx]

private lemma even_code {p x : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    x ∈ (((Finset.Icc 1 (p^2)).filter fun m =>
      Odd m ∧ Squarefree m ∧
      (2*m.primeFactorsList.length + 2*m) % 16 = (m*p^2 + 1) % 16 ∧
      m + 2 * arithDeriv m = p^2).image (fun m => 2*m)) ↔
    Even x ∧ arithDeriv x = p^2 := by
  constructor
  · intro hx
    obtain ⟨m,hfm,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨_,_,_,_,he⟩ := Finset.mem_filter.mp hfm
    exact ⟨even_two_mul m, (d_two m).trans he⟩
  · rintro ⟨⟨m,hm⟩,h⟩
    rw [← two_mul] at hm
    subst x
    have hs := (prime_sq_free hp hp2 h).squarefree_of_dvd (dvd_mul_left m 2)
    obtain ⟨ho,hmod⟩ := even_len hp hp2 h
    rw [d_two] at h
    exact Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by have := Nat.odd_iff.mp ho; omega,by omega⟩,ho,hs,hmod,h⟩,rfl⟩

private lemma square_count {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    {x : ℕ | arithDeriv x = p^2}.ncard =
    (((Finset.Icc 1 (p^2/9)).filter fun a =>
      Odd a ∧ Squarefree a ∧ 8 ≤ a.primeFactorsList.length ∧
      a.primeFactorsList.length % 8 = 0 ∧
      let q := (p^2 - a) / arithDeriv a
      q.Prime ∧ Odd q ∧ a + q * arithDeriv a = p^2).image
      (fun a => ((p^2 - a) / arithDeriv a) * a)).card +
    ((Finset.Icc 1 (p^2)).filter fun m =>
      Odd m ∧ Squarefree m ∧
      (2*m.primeFactorsList.length + 2*m) % 16 = (m*p^2 + 1) % 16 ∧
      m + 2 * arithDeriv m = p^2).card := by
  let S := ((Finset.Icc 1 (p^2/9)).filter fun a =>
      Odd a ∧ Squarefree a ∧ 8 ≤ a.primeFactorsList.length ∧
      a.primeFactorsList.length % 8 = 0 ∧
      let q := (p^2 - a) / arithDeriv a
      q.Prime ∧ Odd q ∧ a + q * arithDeriv a = p^2).image
      (fun a => ((p^2 - a) / arithDeriv a) * a)
  let T := (Finset.Icc 1 (p^2)).filter fun m =>
      Odd m ∧ Squarefree m ∧
      (2*m.primeFactorsList.length + 2*m) % 16 = (m*p^2 + 1) % 16 ∧
      m + 2 * arithDeriv m = p^2
  let U := T.image (fun m => 2*m)
  have hS (x : ℕ) : x ∈ S ↔ Odd x ∧ arithDeriv x = p^2 := odd_code hp hp2
  have hU (x : ℕ) : x ∈ U ↔ Even x ∧ arithDeriv x = p^2 := even_code hp hp2
  have hd : Disjoint S U := by
    rw [Finset.disjoint_left]
    exact fun x hx hy => (Nat.not_even_iff_odd.mpr ((hS x).mp hx).1) ((hU x).mp hy).1
  have hset : {x : ℕ | arithDeriv x = p^2} = (↑(S ∪ U) : Set ℕ) := by
    ext x
    change arithDeriv x = p^2 ↔ x ∈ S ∪ U
    rw [Finset.mem_union, hS, hU, ← or_and_right]
    rw [← Nat.not_even_iff_odd]; tauto
  rw [hset, Set.ncard_coe_finset, Finset.card_union_of_disjoint hd]
  exact congrArg (S.card + ·) (Finset.card_image_of_injective T
    (fun a b he => Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) he))

/-- Of e objects choose 2 minus o. Each such choice can be extended
unless it already exhausts all e objects. Each larger choice has
exactly 3 minus o possible deletions. -/
private lemma excess_le (o e : ℕ) (ho : o ≤ 2) :
    e.choose (2-o) ≤ (3-o)*e.choose (3-o) + (if o+e=2 then 1 else 0) := by
  by_cases he : o+e = 2
  · rw [show 2-o=e by omega, Nat.choose_self, if_pos he]
    omega
  by_cases hlt : e < 2-o
  · rw [Nat.choose_eq_zero_of_lt hlt]
    omega
  rw [if_neg he, add_zero, show 3-o = (2-o)+1 by omega,
    mul_comm, Nat.choose_succ_right_eq]
  exact Nat.le_mul_of_pos_right _ (by omega)

private lemma many_pairs (O E : ℕ → ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, O p ≤ 2) :
    (∑ p ∈ s, (E p).choose (2-O p)) ≤
      (∑ p ∈ s, (3-O p)*(E p).choose (3-O p)) +
        (s.filter fun p => O p + E p = 2).card := by
  have h := Finset.sum_le_sum fun p hp => excess_le (O p) (E p) (hs p hp)
  simpa only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id] using h

/-- Combine both estimates to bound the number of bases with two solutions
from below in terms of the size of the set being tested. -/
private lemma count_gap (O E : ℕ → ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, O p ≤ 2)
    {w c d : ℕ}
    (hl : w ≤ 60 * (∑ p ∈ s, (E p).choose (2-O p)) + c)
    (hu : 60 * (∑ p ∈ s, (3-O p)*(E p).choose (3-O p)) + Nat.sqrt s.card ≤ w + d) :
    Nat.sqrt s.card ≤ 60 * (s.filter fun p => O p + E p = 2).card + c + d := by
  have := many_pairs O E s hs
  omega

/-- At arbitrarily large prime bases, completing the eligible products
with a prime gives at most two distinct odd inputs. -/
def H1 : Prop :=
  let O := fun p : ℕ => (((Finset.Icc 1 (p^2/9)).filter fun a =>
      Odd a ∧ Squarefree a ∧ 8 ≤ a.primeFactorsList.length ∧
      a.primeFactorsList.length % 8 = 0 ∧
      let q := (p^2 - a) / arithDeriv a
      q.Prime ∧ Odd q ∧ a + q * arithDeriv a = p^2).image
      (fun a => ((p^2 - a) / arithDeriv a) * a)).card
  let S := fun n : ℕ => (Finset.Icc 3 n).filter fun p => p.Prime ∧ O p ≤ 2
  ∀ b : ℕ, ∃ n : ℕ, b ≤ (S n).card

/-- Lower bound on the aggregate number of choices of zero, one or two
even cofactors, depending on the number of completed odd products. -/
def H2 : Prop :=
  let O := fun p : ℕ => (((Finset.Icc 1 (p^2/9)).filter fun a =>
      Odd a ∧ Squarefree a ∧ 8 ≤ a.primeFactorsList.length ∧
      a.primeFactorsList.length % 8 = 0 ∧
      let q := (p^2 - a) / arithDeriv a
      q.Prime ∧ Odd q ∧ a + q * arithDeriv a = p^2).image
      (fun a => ((p^2 - a) / arithDeriv a) * a)).card
  let E := fun p : ℕ => ((Finset.Icc 1 (p^2)).filter fun m =>
      Odd m ∧ Squarefree m ∧
      (2*m.primeFactorsList.length + 2*m) % 16 = (m*p^2 + 1) % 16 ∧
      m + 2 * arithDeriv m = p^2).card
  let S := fun n : ℕ => (Finset.Icc 3 n).filter fun p => p.Prime ∧ O p ≤ 2
  let W := fun p : ℕ => if O p = 0 then 5 else if O p = 1 then 20 else 60
  ∃ c : ℕ, ∀ n : ℕ, (∑ p ∈ S n, W p) ≤
    60 * (∑ p ∈ S n, (E p).choose (2 - O p)) + c

/-- At arbitrarily large cutoffs the aggregate extension count stays
below the same benchmark by a square-root margin, up to a fixed error. -/
def H3 : Prop :=
  let O := fun p : ℕ => (((Finset.Icc 1 (p^2/9)).filter fun a =>
      Odd a ∧ Squarefree a ∧ 8 ≤ a.primeFactorsList.length ∧
      a.primeFactorsList.length % 8 = 0 ∧
      let q := (p^2 - a) / arithDeriv a
      q.Prime ∧ Odd q ∧ a + q * arithDeriv a = p^2).image
      (fun a => ((p^2 - a) / arithDeriv a) * a)).card
  let E := fun p : ℕ => ((Finset.Icc 1 (p^2)).filter fun m =>
      Odd m ∧ Squarefree m ∧
      (2*m.primeFactorsList.length + 2*m) % 16 = (m*p^2 + 1) % 16 ∧
      m + 2 * arithDeriv m = p^2).card
  let S := fun n : ℕ => (Finset.Icc 3 n).filter fun p => p.Prime ∧ O p ≤ 2
  let W := fun p : ℕ => if O p = 0 then 5 else if O p = 1 then 20 else 60
  ∃ d : ℕ, ∀ b : ℕ, ∃ n : ℕ, b ≤ n ∧
    60 * (∑ p ∈ S n, (3 - O p) * (E p).choose (3 - O p)) +
      Nat.sqrt (S n).card ≤ (∑ p ∈ S n, W p) + d

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a189555.main := by
  intro h₁ h₂ h₃
  let O := fun p : ℕ => (((Finset.Icc 1 (p^2/9)).filter fun a =>
      Odd a ∧ Squarefree a ∧ 8 ≤ a.primeFactorsList.length ∧
      a.primeFactorsList.length % 8 = 0 ∧
      let q := (p^2 - a) / arithDeriv a
      q.Prime ∧ Odd q ∧ a + q * arithDeriv a = p^2).image
      (fun a => ((p^2 - a) / arithDeriv a) * a)).card
  let E := fun p : ℕ => ((Finset.Icc 1 (p^2)).filter fun m =>
      Odd m ∧ Squarefree m ∧
      (2*m.primeFactorsList.length + 2*m) % 16 = (m*p^2 + 1) % 16 ∧
      m + 2 * arithDeriv m = p^2).card
  let S := fun n : ℕ => (Finset.Icc 3 n).filter fun p => p.Prime ∧ O p ≤ 2
  let W := fun p : ℕ => if O p = 0 then 5 else if O p = 1 then 20 else 60
  change ∀ b : ℕ, ∃ n : ℕ, b ≤ (S n).card at h₁
  change ∃ c : ℕ, ∀ n : ℕ, (∑ p ∈ S n, W p) ≤
    60 * (∑ p ∈ S n, (E p).choose (2 - O p)) + c at h₂
  change ∃ d : ℕ, ∀ b : ℕ, ∃ n : ℕ, b ≤ n ∧
    60 * (∑ p ∈ S n, (3 - O p) * (E p).choose (3 - O p)) +
      Nat.sqrt (S n).card ≤ (∑ p ∈ S n, W p) + d at h₃
  obtain ⟨c,hl⟩ := h₂
  obtain ⟨d,hu⟩ := h₃
  apply Set.infinite_of_forall_exists_gt
  intro b
  let k := 60 * (b+1) + c + d + 1
  obtain ⟨m,hm⟩ := h₁ (k*k)
  obtain ⟨n,hmn,hn⟩ := hu m
  have hsub : S m ⊆ S n := by
    intro p h
    obtain ⟨hI,hp⟩ := Finset.mem_filter.mp h
    obtain ⟨h3,hpm⟩ := Finset.mem_Icc.mp hI
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h3,hpm.trans hmn⟩,hp⟩
  have hsize : k ≤ Nat.sqrt (S n).card :=
    Nat.le_sqrt.mpr (hm.trans (Finset.card_le_card hsub))
  have hgap := count_gap O E (S n) (fun p h => (Finset.mem_filter.mp h).2.2) (hl n) hn
  by_contra! hsmall
  have hle : ((S n).filter fun p => O p + E p = 2) ⊆ Finset.range (b+1) := by
    intro p h
    obtain ⟨hs,he⟩ := Finset.mem_filter.mp h
    obtain ⟨hI,hp,_⟩ := Finset.mem_filter.mp hs
    have hp3 := (Finset.mem_Icc.mp hI).1
    have hmem : p^2 ∈ a189555Set := by
      exact ⟨by nlinarith, (square_count hp (by omega)).trans he⟩
    have hpb := hsmall (p^2) hmem
    rw [Finset.mem_range]
    nlinarith
  have hcard := Finset.card_le_card hle
  rw [Finset.card_range] at hcard
  unfold k at hsize
  omega

end OMA.R_oeis_a189555_R1
