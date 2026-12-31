import OMAStatements.S_oeis_a262730_c2

-- Reduction oeis-a262730-c2.R1 of A262730: Primes p such that p^2 = pi(x^3) + pi(y^3) for some positive integers x and y, where pi(m) denotes the number of primes not exceed
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a262730_c2_R1

/-
For each possible root n, F counts ordered representations of its square.
In the interval I = (z², z³], let M count all such representations and
let P count primes. Center the counts by putting W(n) = |I| F(n) - M.

The finite sieve identity below expresses |I| times the count at prime
roots as MP plus a short divisor sum minus two sums over products.
Pairing divisors at the least prime factor leaves products (p a) b with
both factors above floor(sqrt z). Any composite escaping the sieve is
a product of two primes larger than z, including the case of equal primes.

The estimates allow losses of MP/2, MP/4 and MP/8 respectively. They
are one-sided and allow M = 0. The first hypothesis supplies nonempty
intervals at arbitrarily large scales.
-/

open Finset ArithmeticFunction

/-- Bare square recurrence, with no restriction on the factors of the root. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ n > B, ∃ x y : ℕ, 0 < x ∧ 0 < y ∧
    n^2 = Nat.primeCounting (x^3) + Nat.primeCounting (y^3)

/-- Lower estimate for the signed short divisor sum. -/
def H2 : Prop :=
  ∃ Z : ℕ, ∀ z ≥ Z,
    let I := Ioc (z^2) (z^3)
    let u := z.sqrt
    let F := fun n : ℕ => (Set.ncard {w : ℕ × ℕ | 0 < w.1 ∧ 0 < w.2 ∧
      n^2 = Nat.primeCounting (w.1^3) + Nat.primeCounting (w.2^3)} : ℤ)
    let M := ∑ n ∈ I, F n
    let P : ℤ := (I.filter Nat.Prime).card
    let W := fun n => (I.card : ℤ) * F n - M
    (-(M*P) ≤ 2 * (∑ d ∈ Icc 1 u, moebius d * ∑ n ∈ I with d ∣ n, W n))

/-- Upper estimate for the least-factor contribution with both factors above u. -/
def H3 : Prop :=
  ∃ Z : ℕ, ∀ z ≥ Z,
    let I := Ioc (z^2) (z^3)
    let u := z.sqrt
    let F := fun n : ℕ => (Set.ncard {w : ℕ × ℕ | 0 < w.1 ∧ 0 < w.2 ∧
      n^2 = Nat.primeCounting (w.1^3) + Nat.primeCounting (w.2^3)} : ℤ)
    let M := ∑ n ∈ I, F n
    let P : ℤ := (I.filter Nat.Prime).card
    let W := fun n => (I.card : ℤ) * F n - M
    4 * (∑ p ∈ (Icc 2 z).filter Nat.Prime,
        ∑ a ∈ Icc 1 u with (a = 1 ∨ p < a.minFac) ∧ u < p*a,
          moebius a *
            ∑ b ∈ Ioc (z^2/(p*a)) (z^3/(p*a)) with p ≤ b.minFac, W (p*a*b)) ≤ M*P

/-- Upper estimate for the sum over prime pairs in increasing or equal order above z. -/
def H4 : Prop :=
  ∃ Z : ℕ, ∀ z ≥ Z,
    let I := Ioc (z^2) (z^3)
    let F := fun n : ℕ => (Set.ncard {w : ℕ × ℕ | 0 < w.1 ∧ 0 < w.2 ∧
      n^2 = Nat.primeCounting (w.1^3) + Nat.primeCounting (w.2^3)} : ℤ)
    let M := ∑ n ∈ I, F n
    let P : ℤ := (I.filter Nat.Prime).card
    let W := fun n => (I.card : ℤ) * F n - M
    8 * (∑ t ∈ Ioc z (z^2) ×ˢ Ioc z (z^2) with
        t.1.Prime ∧ t.2.Prime ∧ t.1 ≤ t.2 ∧ t.1*t.2 ≤ z^3, W (t.1*t.2)) ≤ M*P

lemma mu_pair {p a : ℕ} (hp : p.Prime) :
    moebius (p * a) = if p ∣ a then 0 else -moebius a := by
  split_ifs with h
  · have hns : ¬ Squarefree (p*a) := by
      intro hs
      exact hp.not_isUnit (hs p (Nat.mul_dvd_mul_left p h))
    exact moebius_eq_zero_of_not_squarefree hns
  · rw [isMultiplicative_moebius.map_mul_of_coprime (hp.coprime_iff_not_dvd.mpr h),
        moebius_apply_prime hp, neg_one_mul]

/-- Pair a divisor coprime to p with p times itself. The latter either lies
    past the cutoff or exactly cancels the former. -/
lemma truncate_at_prime {n p : ℕ} (hp : p.Prime) (hd : p ∣ n) (u : ℕ) :
    (∑ d ∈ Icc 1 u with d ∣ n, moebius d) =
    ∑ a ∈ Icc 1 u with a ∣ n ∧ ¬p ∣ a ∧ u < p*a, moebius a := by
  let D := (Icc 1 u).filter (fun d => d ∣ n)
  have paired :
      (∑ d ∈ D with p ∣ d, moebius d) =
      ∑ a ∈ D with p*a ≤ u, moebius (p*a) := by
    symm
    let A := D.filter (fun a => p*a ≤ u)
    let B := (Icc 1 u).filter (fun a => p*a ≤ u ∧ p*a ∣ n)
    have sub : B ⊆ A := by
      intro a ha
      simp only [B, A, D, mem_filter] at ha ⊢
      exact ⟨⟨ha.1, dvd_trans (Nat.dvd_mul_left _ _) ha.2.2⟩, ha.2.1⟩
    calc
      _ = ∑ a ∈ B, moebius (p*a) := by
        refine (sum_subset sub ?_).symm
        intro a ha hnot
        simp only [A, D, mem_filter] at ha
        have hpa : p ∣ a := by
          by_contra h
          exact hnot (mem_filter.mpr ⟨ha.1.1, ha.2,
            (hp.coprime_iff_not_dvd.mpr h).mul_dvd_of_dvd_of_dvd hd ha.1.2⟩)
        simp [mu_pair hp, hpa]
      _ = _ := by
        refine sum_bij (fun a _ => p*a) ?_ ?_ ?_ (by intros; rfl)
        · intro a ha
          simp only [B, D, mem_filter, mem_Icc] at ha ⊢
          exact ⟨⟨⟨ha.1.1.trans (Nat.le_mul_of_pos_left _ hp.pos), ha.2.1⟩,
            ha.2.2⟩, dvd_mul_right _ _⟩
        · exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hp.pos he
        · intro d hd'
          simp only [D, mem_filter, mem_Icc] at hd'
          obtain ⟨a, rfl⟩ := hd'.2
          refine ⟨a, ?_, rfl⟩
          simp only [B, mem_filter, mem_Icc]
          have hap : 1 ≤ a := Nat.pos_of_ne_zero (by intro h; simp [h] at hd')
          exact ⟨⟨hap, (Nat.le_mul_of_pos_left _ hp.pos).trans hd'.1.1.2⟩,
            hd'.1.1.2, hd'.1.2⟩
  change (∑ d ∈ D, moebius d) = _
  rw [← sum_filter_add_sum_filter_not D (fun d => p ∣ d), paired]
  simp only [mu_pair hp, sum_filter, D]
  rw [← sum_add_distrib]
  refine sum_congr rfl ?_
  intro a ha
  split_ifs <;> omega

lemma truncate_rough {n u : ℕ} (hu : 1 ≤ u) (hp : u < n.minFac) :
    (∑ d ∈ Icc 1 u with d ∣ n, moebius d) = 1 := by
  have he : (Icc 1 u).filter (fun d => d ∣ n) = {1} := by
    ext d
    simp only [mem_filter, mem_Icc, mem_singleton]
    constructor
    · rintro ⟨⟨ha, hb⟩, hd⟩
      by_contra h
      have := Nat.minFac_le_of_dvd (by omega : 2 ≤ d) hd
      omega
    · rintro rfl
      exact ⟨⟨le_rfl, hu⟩, one_dvd _⟩
  rw [he, sum_singleton, moebius_apply_one]

lemma truncate_decomp {u z n : ℕ} (hu : 1 ≤ u) (huz : u ≤ z) (hn : 2 ≤ n) :
    (∑ d ∈ Icc 1 u with d ∣ n, moebius d) =
      (if z < n.minFac then 1 else 0) +
      ∑ p ∈ (Icc 2 z).filter Nat.Prime,
        ∑ a ∈ Icc 1 u with ¬p ∣ a ∧ u < p*a,
          if n.minFac = p ∧ p*a ∣ n then moebius a else 0 := by
  have hp := Nat.minFac_prime (n := n) (by omega)
  by_cases h : z < n.minFac
  · rw [truncate_rough hu (huz.trans_lt h), if_pos h, sum_eq_zero, add_zero]
    intro p hmem
    have hne : n.minFac ≠ p := ne_of_gt ((mem_Icc.mp (mem_filter.mp hmem).1).2.trans_lt h)
    simp [hne]
  · have hmem : n.minFac ∈ (Icc 2 z).filter Nat.Prime :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le, le_of_not_gt h⟩, hp⟩
    rw [if_neg h, zero_add, sum_eq_single_of_mem _ hmem,
      truncate_at_prime hp (Nat.minFac_dvd n) u]
    · rw [sum_filter, sum_filter]
      refine sum_congr rfl ?_
      intro a ha
      by_cases hd : n.minFac ∣ a
      · simp [hd]
      · have hiff : n.minFac * a ∣ n ↔ a ∣ n :=
          ⟨fun h' => dvd_trans (Nat.dvd_mul_left _ _) h',
            (hp.coprime_iff_not_dvd.mpr hd).mul_dvd_of_dvd_of_dvd (Nat.minFac_dvd n)⟩
        simp only [hd, not_false_eq_true, true_and, hiff]
        split_ifs <;> grind
    · intro p _ hne
      simp [Ne.symm hne]

lemma sift_sum {I : Finset ℕ} {u z : ℕ} (hu : 1 ≤ u) (huz : u ≤ z)
    (hI : ∀ n ∈ I, 2 ≤ n) (W : ℕ → ℤ) :
    (∑ d ∈ Icc 1 u, moebius d * ∑ n ∈ I with d ∣ n, W n) =
      (∑ n ∈ I with z < n.minFac, W n) +
      ∑ p ∈ (Icc 2 z).filter Nat.Prime,
        ∑ a ∈ Icc 1 u with ¬p ∣ a ∧ u < p*a,
          moebius a * ∑ n ∈ I with n.minFac = p ∧ p*a ∣ n, W n := by
  let P := (Icc 2 z).filter Nat.Prime
  let A := fun p => (Icc 1 u).filter (fun a => ¬p ∣ a ∧ u < p*a)
  change _ = _ + ∑ p ∈ P, ∑ a ∈ A p,
    moebius a * ∑ n ∈ I with n.minFac = p ∧ p*a ∣ n, W n
  simp only [sum_filter, mul_sum, mul_ite, mul_zero]
  have sw (p : ℕ) :
      (∑ a ∈ A p, ∑ n ∈ I, if n.minFac = p ∧ p*a ∣ n then moebius a * W n else 0) =
       ∑ n ∈ I, ∑ a ∈ A p, if n.minFac = p ∧ p*a ∣ n then moebius a * W n else 0 :=
    sum_comm
  simp only [sw]
  rw [sum_comm, sum_comm (s := P) (t := I), ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro n hn
  have hc := congrArg (fun k : ℤ => k * W n) (truncate_decomp hu huz (hI n hn))
  change (∑ d ∈ Icc 1 u with d ∣ n, moebius d) * W n =
      ((if z < n.minFac then 1 else 0) + ∑ p ∈ P, ∑ a ∈ A p,
        if n.minFac = p ∧ p*a ∣ n then moebius a else 0) * W n at hc
  simpa only [sum_filter, add_mul, sum_mul, ite_mul, zero_mul, one_mul] using hc

lemma rough_composite {n z : ℕ} (hn : 2 ≤ n) (h : n < (z+1)^3)
    (hs : z < n.minFac) (hc : ¬ n.Prime) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ z < a ∧ a ≤ b ∧ n = a*b := by
  have hp := Nat.minFac_prime (n := n) (by omega)
  obtain ⟨b, hb⟩ := Nat.minFac_dvd n
  have hl : n.minFac ≤ b := by
    apply Nat.le_of_mul_le_mul_left _ hp.pos
    rw [← hb, ← sq]
    exact Nat.minFac_sq_le_self (by omega) hc
  refine ⟨n.minFac, b, hp, ?_, hs, hl, hb⟩
  by_contra hnb
  have hb2 : 2 ≤ b := hp.two_le.trans hl
  have hmb := Nat.minFac_prime (n := b) (by omega)
  have hd : b.minFac ∣ n := dvd_trans (Nat.minFac_dvd b) ⟨n.minFac, hb.trans (mul_comm _ _)⟩
  have hmin := Nat.minFac_le_of_dvd hmb.two_le hd
  have hs2 := Nat.minFac_sq_le_self (n := b) (by omega) hnb
  apply h.not_ge
  calc (z+1)^3 = (z+1)*(z+1)^2 := by ring
       _ ≤ n.minFac * b.minFac^2 := by gcongr <;> omega
       _ ≤ n.minFac * b := Nat.mul_le_mul_left _ hs2
       _ = n := hb.symm

lemma sorted_min {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hle : a ≤ b) :
    (a*b).minFac = a ∧ ¬(a*b).Prime := by
  have hgt : a < a*b := by
    have h := Nat.mul_le_mul_left a hb.two_le
    have := ha.pos
    omega
  have hp := Nat.minFac_prime (n := a*b) (by have := ha.two_le; omega)
  have hm : (a*b).minFac = a := by
    apply le_antisymm (Nat.minFac_le_of_dvd ha.two_le (dvd_mul_right _ _))
    rcases hp.dvd_mul.mp (Nat.minFac_dvd (a*b)) with h | h
    · exact ((Nat.prime_dvd_prime_iff_eq hp ha).mp h).symm.le
    · exact hle.trans_eq ((Nat.prime_dvd_prime_iff_eq hp hb).mp h).symm
  exact ⟨hm, fun h => hgt.ne (hm.symm.trans h.minFac_eq)⟩

/-- The surviving composites are indexed without multiplicity by sorted prime pairs.
    The weak order keeps repeated factors. -/
lemma pair_sum (z : ℕ) (hz : 2 ≤ z) (W : ℕ → ℤ) :
    (∑ t ∈ Ioc z (z^2) ×ˢ Ioc z (z^2) with
        t.1.Prime ∧ t.2.Prime ∧ t.1 ≤ t.2 ∧ t.1*t.2 ≤ z^3, W (t.1*t.2)) =
      ∑ n ∈ Ioc (z^2) (z^3) with z < n.minFac ∧ ¬n.Prime, W n := by
  have hzpos : 0 < z := by omega
  have hzz : z ≤ z^2 := Nat.le_self_pow (by decide) _
  refine sum_bij (fun t _ => t.1*t.2) ?_ ?_ ?_ (by intros; rfl)
  · rintro ⟨a,b⟩ h
    simp only [mem_filter, mem_product, mem_Ioc] at h ⊢
    obtain ⟨⟨⟨hza, _⟩, ⟨hzb, _⟩⟩, ha, hb, hab, hprod⟩ := h
    obtain ⟨hm,hc⟩ := sorted_min ha hb hab
    refine ⟨⟨?_, hprod⟩, hm.symm ▸ hza, hc⟩
    rw [sq]
    exact Nat.mul_lt_mul_of_lt_of_lt hza hzb
  · rintro ⟨a,b⟩ h ⟨c,d⟩ k he
    simp only [mem_filter, mem_product, mem_Ioc] at h k he
    obtain ⟨_, ha, hb, hab, _⟩ := h
    obtain ⟨_, hc, hd, hcd, _⟩ := k
    have hac := (sorted_min ha hb hab).1.symm.trans
      ((congrArg Nat.minFac he).trans (sorted_min hc hd hcd).1)
    subst c
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left ha.pos he)
  · intro n hn
    simp only [mem_filter, mem_Ioc] at hn
    obtain ⟨⟨hl,hu⟩,hr,hc⟩ := hn
    have hup : n < (z+1)^3 := hu.trans_lt
      ((Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mpr (Nat.lt_succ_self z))
    obtain ⟨a,b,ha,hb,hza,hab,rfl⟩ := rough_composite (by omega) hup hr hc
    have hbb : b ≤ z^2 := by
      apply Nat.le_of_mul_le_mul_left _ hzpos
      exact (Nat.mul_le_mul_right _ hza.le).trans (by simpa [pow_succ', sq] using hu)
    refine ⟨(a,b), ?_, rfl⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ioc.mpr ⟨hza, hab.trans hbb⟩,
      mem_Ioc.mpr ⟨hza.trans_le hab, hbb⟩⟩, ha,hb,hab,hu⟩

lemma factor_lower {n a : ℕ} (ha : a ≠ 1) (hd : a ∣ n) :
    n.minFac ≤ a.minFac :=
  Nat.minFac_le_of_dvd (Nat.minFac_prime ha).two_le ((Nat.minFac_dvd a).trans hd)

lemma min_of_three {p a b : ℕ} (hp : p.Prime) (ha : 0 < a)
    (ha' : a = 1 ∨ p < a.minFac) (hb : 1 < b) :
    (p*a*b).minFac = p ↔ p ≤ b.minFac := by
  have hpa : 1 < p*a := hp.one_lt.trans_le (Nat.le_mul_of_pos_right _ ha)
  have ht : 1 < p*a*b := hpa.trans_le (Nat.le_mul_of_pos_right _ (by omega))
  have hq := Nat.minFac_prime (n := p*a*b) (by omega)
  constructor
  · intro h
    rw [← h]
    exact factor_lower (by omega) (Nat.dvd_mul_left _ _)
  · intro h
    apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le
      ((dvd_mul_right p a).trans (dvd_mul_right _ _)))
    rcases hq.dvd_mul.mp (Nat.minFac_dvd (p*a*b)) with h₁|h₁
    · rcases hq.dvd_mul.mp h₁ with h₂|h₂
      · exact ((Nat.prime_dvd_prime_iff_eq hq hp).mp h₂).symm.le
      · rcases ha' with h₃|h₃
        · exact (hq.not_dvd_one (h₂.trans (by rw [h₃]))).elim
        · exact h₃.le.trans (Nat.minFac_le_of_dvd hq.two_le h₂)
    · exact h.trans (Nat.minFac_le_of_dvd hq.two_le h₁)

lemma multiples_as_products {p a z : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hpa : p*a ≤ z^2) (ha' : a = 1 ∨ p < a.minFac) (W : ℕ → ℤ) :
    (∑ n ∈ Ioc (z^2) (z^3) with n.minFac = p ∧ p*a ∣ n, W n) =
     ∑ b ∈ Ioc (z^2/(p*a)) (z^3/(p*a)) with p ≤ b.minFac, W (p*a*b) := by
  have hpos := Nat.mul_pos hp.pos ha
  have hmem (b : ℕ) :
      b ∈ Ioc (z^2/(p*a)) (z^3/(p*a)) ↔ p*a*b ∈ Ioc (z^2) (z^3) := by
    rw [mem_Ioc, mem_Ioc, Nat.div_lt_iff_lt_mul hpos, Nat.le_div_iff_mul_le hpos,
      mul_comm b (p*a)]
  have hbig (b : ℕ) (hb : p*a*b ∈ Ioc (z^2) (z^3)) : 1 < b :=
    Nat.lt_of_mul_lt_mul_left (a := p*a) (by rw [mul_one]; exact hpa.trans_lt (mem_Ioc.mp hb).1)
  symm
  refine sum_bij (fun b _ => p*a*b) ?_ ?_ ?_ (by intros; rfl)
  · intro b hb
    obtain ⟨h1,h2⟩ := mem_filter.mp hb
    have hm := (hmem b).mp h1
    exact mem_filter.mpr ⟨hm, (min_of_three hp ha ha' (hbig b hm)).mpr h2, dvd_mul_right _ _⟩
  · exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hpos he
  · intro n hn
    obtain ⟨hm,hf,b,rfl⟩ := mem_filter.mp hn
    exact ⟨b, mem_filter.mpr ⟨(hmem b).mpr hm,
      (min_of_three hp ha ha' (hbig b hm)).mp hf⟩, rfl⟩

/-- Write the truncation error using a product p*a above u but at most z*u.
    In particular for u = floor(sqrt z) both p*a and b are greater than u. -/
lemma factor_error {u z : ℕ} (huz : u ≤ z) (W : ℕ → ℤ) :
    (∑ p ∈ (Icc 2 z).filter Nat.Prime,
        ∑ a ∈ Icc 1 u with ¬p ∣ a ∧ u < p*a,
          moebius a * ∑ n ∈ Ioc (z^2) (z^3) with n.minFac = p ∧ p*a ∣ n, W n) =
    (∑ p ∈ (Icc 2 z).filter Nat.Prime,
        ∑ a ∈ Icc 1 u with (a = 1 ∨ p < a.minFac) ∧ u < p*a,
          moebius a *
            ∑ b ∈ Ioc (z^2/(p*a)) (z^3/(p*a)) with p ≤ b.minFac, W (p*a*b)) := by
  refine sum_congr rfl ?_
  intro p hp
  obtain ⟨hpr,hpp⟩ := mem_filter.mp hp
  rw [sum_filter, sum_filter]
  refine sum_congr rfl ?_
  intro a ha
  obtain ⟨ha1,hau⟩ := mem_Icc.mp ha
  have hpa : p*a ≤ z^2 := by
    rw [sq]
    exact Nat.mul_le_mul (mem_Icc.mp hpr).2 (hau.trans huz)
  by_cases h : (a = 1 ∨ p < a.minFac) ∧ u < p*a
  · have hnd : ¬p ∣ a := by
      rcases h.1 with h₁|h₁
      · rw [h₁]
        exact hpp.not_dvd_one
      · exact fun hd => h₁.not_ge (Nat.minFac_le_of_dvd hpp.two_le hd)
    rw [if_pos ⟨hnd, h.2⟩, if_pos h, multiples_as_products hpp ha1 hpa h.1]
  rw [if_neg h]
  split_ifs with ha'
  · rw [sum_eq_zero, mul_zero]
    intro n hn
    obtain ⟨_,hm,hd⟩ := mem_filter.mp hn
    exfalso
    apply h
    refine ⟨or_iff_not_imp_left.mpr (fun hne => ?_),ha'.2⟩
    have hle := factor_lower hne ((Nat.dvd_mul_left a p).trans hd)
    rw [hm] at hle
    exact lt_of_le_of_ne hle fun he => ha'.1 (he.symm ▸ Nat.minFac_dvd a)
  · rfl

/-- An exact finite identity for an arbitrary function F on candidate roots.
    The reference distribution gives equal weight to each integer in I. -/
lemma prime_mass (z : ℕ) (hz : 2 ≤ z) (F : ℕ → ℤ) :
    let I := Ioc (z^2) (z^3)
    let u := z.sqrt
    let M := ∑ n ∈ I, F n
    let P : ℤ := (I.filter Nat.Prime).card
    let W := fun n => (I.card : ℤ) * F n - M
    (I.card : ℤ) * (∑ n ∈ I with Nat.Prime n, F n) =
      M*P + (∑ d ∈ Icc 1 u, moebius d * ∑ n ∈ I with d ∣ n, W n) -
      (∑ p ∈ (Icc 2 z).filter Nat.Prime,
        ∑ a ∈ Icc 1 u with ¬p ∣ a ∧ u < p*a,
          moebius a * ∑ n ∈ I with n.minFac = p ∧ p*a ∣ n, W n) -
      (∑ t ∈ Ioc z (z^2) ×ˢ Ioc z (z^2) with
        t.1.Prime ∧ t.2.Prime ∧ t.1 ≤ t.2 ∧ t.1*t.2 ≤ z^3, W (t.1*t.2)) := by
  intro I u M P W
  have hz2 : z ≤ z^2 := Nat.le_self_pow (by decide) _
  have hI : ∀ n ∈ I, z < n := fun n hn => hz2.trans_lt (mem_Ioc.mp hn).1
  have hsum := sift_sum (u := u) (z := z) (I := I)
    (Nat.sqrt_pos.mpr (by omega)) (Nat.sqrt_le_self _)
    (fun n hn => hz.trans (hI n hn).le) W
  have hsplit :
      (∑ n ∈ I with z < n.minFac, W n) =
        (∑ n ∈ I with Nat.Prime n, W n) +
        ∑ n ∈ I with z < n.minFac ∧ ¬n.Prime, W n := by
    simp only [sum_filter]
    rw [← sum_add_distrib]
    refine sum_congr rfl ?_
    intro n hn
    by_cases hp : Nat.Prime n
    · simp [hp, hI n hn]
    · simp [hp]
  have hmain :
      (∑ n ∈ I with Nat.Prime n, W n) =
        (I.card : ℤ) * (∑ n ∈ I with Nat.Prime n, F n) - M*P := by
    dsimp only [W, P]
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_comm _ M]
  rw [hsplit, hmain] at hsum
  rw [hsum, pair_sum z hz]
  dsimp only [I]
  ring

/-- The bounds leave at least one eighth of the reference prime mass. -/
lemma prime_found (z : ℕ) (hz : 2 ≤ z) (F : ℕ → ℤ) :
    let I := Ioc (z^2) (z^3)
    let u := z.sqrt
    let M := ∑ n ∈ I, F n
    let P : ℤ := (I.filter Nat.Prime).card
    let W := fun n => (I.card : ℤ) * F n - M
    0 < M →
    -(M*P) ≤ 2 * (∑ d ∈ Icc 1 u, moebius d * ∑ n ∈ I with d ∣ n, W n) →
    4 * (∑ p ∈ (Icc 2 z).filter Nat.Prime,
        ∑ a ∈ Icc 1 u with (a = 1 ∨ p < a.minFac) ∧ u < p*a,
          moebius a *
            ∑ b ∈ Ioc (z^2/(p*a)) (z^3/(p*a)) with p ≤ b.minFac, W (p*a*b)) ≤ M*P →
    8 * (∑ t ∈ Ioc z (z^2) ×ˢ Ioc z (z^2) with
        t.1.Prime ∧ t.2.Prime ∧ t.1 ≤ t.2 ∧ t.1*t.2 ≤ z^3, W (t.1*t.2)) ≤ M*P →
    ∃ p ∈ I, p.Prime ∧ 0 < F p := by
  intro I u M P W hm ha hb hc
  have hP : 0 < P := by
    apply Int.natCast_pos.mpr
    obtain ⟨p,hp,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul (z^2) (by positivity)
    refine card_pos.mpr ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl, hu.trans ?_⟩, hp⟩⟩
    rw [show z^3 = z*z^2 by ring]
    exact Nat.mul_le_mul_right _ hz
  rw [← factor_error (show u ≤ z from Nat.sqrt_le_self z) W] at hb
  have hmp := mul_pos hm hP
  have hid := prime_mass z hz F
  have hlower : M * P ≤ 8 * ((I.card : ℤ) * (∑ n ∈ I with Nat.Prime n, F n)) := by
    linarith only [ha, hb, hc, hid]
  have hmain : 0 < (I.card : ℤ) * (∑ n ∈ I with Nat.Prime n, F n) := by
    linarith only [hmp, hlower]
  by_contra! hn
  apply hmain.not_ge
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) (sum_nonpos ?_)
  intro n h
  exact hn n (mem_filter.mp h).1 (mem_filter.mp h).2

lemma pi_nth (n : ℕ) : Nat.primeCounting (Nat.nth Nat.Prime n) = n + 1 := by
  unfold Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_succ, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime,
    if_pos (Nat.prime_nth_prime n)]

lemma coord_bound {n x y : ℕ}
    (h : n ^ 2 = Nat.primeCounting (x ^ 3) + Nat.primeCounting (y ^ 3)) :
    x < Nat.nth Nat.Prime (n ^ 2) := by
  by_contra! hle
  have hpow : x ≤ x ^ 3 := Nat.le_self_pow (by decide) x
  have hcount := Nat.monotone_primeCounting (hle.trans hpow)
  rw [pi_nth] at hcount
  omega

lemma rep_pos (n : ℕ) :
    let F := fun n : ℕ => (Set.ncard {w : ℕ × ℕ | 0 < w.1 ∧ 0 < w.2 ∧
      n^2 = Nat.primeCounting (w.1^3) + Nat.primeCounting (w.2^3)} : ℤ)
    0 < F n ↔ ∃ x y : ℕ, 0 < x ∧ 0 < y ∧
      n^2 = Nat.primeCounting (x^3) + Nat.primeCounting (y^3) := by
  let A := {w : ℕ × ℕ | 0 < w.1 ∧ 0 < w.2 ∧
      n^2 = Nat.primeCounting (w.1^3) + Nat.primeCounting (w.2^3)}
  have hfin : A.Finite := by
    let B := Nat.nth Nat.Prime (n^2)
    apply ((Set.finite_Iio B).prod (Set.finite_Iio B)).subset
    rintro ⟨x,y⟩ ⟨_, _, h⟩
    exact ⟨coord_bound h, coord_bound (h.trans (add_comm _ _))⟩
  change 0 < (A.ncard : ℤ) ↔ _
  rw [Int.natCast_pos, Set.ncard_pos hfin]
  constructor
  · rintro ⟨⟨x,y⟩, hw⟩
    exact ⟨x,y,hw⟩
  · rintro ⟨x,y,hw⟩
    exact ⟨(x,y),hw⟩

lemma scale_for {K n : ℕ} (hk : 4 ≤ K) (hn : K^2 < n) :
    ∃ z ≥ K, n ∈ Ioc (z^2) (z^3) := by
  let z := (n-1).sqrt
  have hz : K ≤ z := Nat.le_sqrt.mpr (by rw [← sq]; omega)
  have h1 : z*z ≤ n-1 := Nat.sqrt_le _
  have h2 : n-1 < (z+1)*(z+1) := Nat.lt_succ_sqrt _
  refine ⟨z,hz,mem_Ioc.mpr ⟨by rw [sq]; omega, ?_⟩⟩
  calc n ≤ (z+1)*(z+1) := by omega
       _ ≤ (2*z)*(2*z) := by gcongr <;> omega
       _ = 4*z^2 := by ring
       _ ≤ z*z^2 := Nat.mul_le_mul_right _ (hk.trans hz)
       _ = z^3 := by ring

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a262730_c2.main := by
  rintro hs ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  intro hfin
  obtain ⟨k,hk⟩ := Set.Finite.bddAbove hfin
  let K := A + B + C + k + 4
  obtain ⟨n,hn,hw⟩ := hs (K^2)
  obtain ⟨z,hz,hm⟩ := scale_for (by unfold K; omega) hn
  have hbig : A + B + C + k + 4 ≤ z := hz
  let F := fun n : ℕ => (Set.ncard {w : ℕ × ℕ | 0 < w.1 ∧ 0 < w.2 ∧
    n^2 = Nat.primeCounting (w.1^3) + Nat.primeCounting (w.2^3)} : ℤ)
  have hpos : 0 < ∑ i ∈ Ioc (z^2) (z^3), F i :=
    sum_pos' (fun i _ => Int.natCast_nonneg _) ⟨n,hm,(rep_pos n).mpr hw⟩
  obtain ⟨p,hp,hpp,hf⟩ := prime_found z (by omega) F hpos
    (hA z (by omega)) (hB z (by omega)) (hC z (by omega))
  have hpk : p ≤ k := hk (show p ∈ OMA.S_oeis_a262730_c2.S from ⟨hpp, (rep_pos p).mp hf⟩)
  have hzp : z < p := (Nat.le_self_pow (by decide : 2 ≠ 0) z).trans_lt (mem_Ioc.mp hp).1
  omega

end OMA.R_oeis_a262730_c2_R1
