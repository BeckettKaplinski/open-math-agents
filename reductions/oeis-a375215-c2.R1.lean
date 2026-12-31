import OMAStatements.S_oeis_a375215_c2

-- Reduction oeis-a375215-c2.R1 of A375215: Primes of the form p^16 + 2^16, where p is prime (see also A157764).
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a375215_c2_R1

-- Write F(n) = n^16 + 2^16. For each count C on [2^j,2^(j+1)), average
-- j^2 C / 2^j over 3m ≤ j < 4m. All three bounds clear the denominator
-- by multiplying by 10 m 2^(4m). Only the lower bound needs arbitrarily large m.

-- Average above 2.4 for inputs and outputs free of small factors.
def H1 : Prop :=
  ∀ M : ℕ, ∃ m ≥ M,
    24 * (m * 2^(4*m)) <
    ∑ j ∈ Finset.Ico (3*m) (4*m), 10 * j^2 * 2^(4*m-j) *
      ((Finset.Ico (2^j) (2^(j+1))).filter (fun n : ℕ =>
        n < n.minFac^3 ∧ n^5 < (n^16 + 2^16).minFac)).card

-- Average at most 1.3 for the loss from products of two comparable primes.
def H2 : Prop :=
  ∃ M : ℕ, ∀ m ≥ M,
    (∑ j ∈ Finset.Ico (3*m) (4*m), 10 * j^2 * 2^(4*m-j) *
      (∑ a ∈ (Finset.range (2^(j+1))).filter Nat.Prime,
          ((Finset.Ico a (a^2)).filter (fun b : ℕ =>
            b.Prime ∧ a*b ∈ Finset.Ico (2^j) (2^(j+1)) ∧ (a*b)^5 < ((a*b)^16 + 2^16).minFac)).card)) ≤
    13 * (m * 2^(4*m))

-- Average at most 1.1 for distinct prime moduli with a small prime
-- representative of twice a primitive 32nd root and a sifted cofactor.
-- This uses the weaker cofactor threshold p^4 and allows excess counts.
def H3 : Prop :=
  ∃ M : ℕ, ∀ m ≥ M,
    (∑ j ∈ Finset.Ico (3*m) (4*m), 10 * j^2 * 2^(4*m-j) *
      (((Finset.Ioc ((2^j)^5) ((2^(j+1))^8)).filter (fun q : ℕ => q.Prime ∧ 32 ∣ q - 1)).filter (fun q =>
          ((Finset.Ico (2^j) (2^(j+1))).filter (fun p : ℕ =>
            p.Prime ∧ p^5 < q ∧ q ≤ p^8 ∧ orderOf ((p : ZMod q) * (2 : ZMod q)⁻¹) = 32 ∧
            p^4 < ((p^16 + 2^16) / q).minFac)).Nonempty)).card) ≤
    11 * (m * 2^(4*m))

open Finset

-- The square immediately above p^16 already exceeds F(p).
lemma primeBelow {p : ℕ} (hp : 5 ≤ p) (hf : ¬ Nat.Prime (p^16 + 2^16)) :
    ∃ q : ℕ, Nat.Prime q ∧ q ∣ p^16 + 2^16 ∧ q ≤ p^8 := by
  let n := p^16 + 2^16
  have hn : n ≠ 1 := by unfold n; omega
  refine ⟨n.minFac, Nat.minFac_prime hn, Nat.minFac_dvd n, ?_⟩
  have hsm : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by unfold n; omega) hf
  have hp8 : 5^8 ≤ p^8 := Nat.pow_le_pow_left hp 8
  by_contra! h
  have hle : (p^8+1)^2 ≤ n.minFac^2 := Nat.pow_le_pow_left h 2
  unfold n at hsm
  nlinarith

-- The order observation is also in the board note by @perturbedmuffin.
lemma orderRestriction {p q : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hq : q.Prime) (hd : q ∣ p^16 + 2^16) : 32 ∣ q - 1 ∧ orderOf ((p : ZMod q) * (2 : ZMod q)⁻¹) = 32 := by
  have hq2 : q ≠ 2 := by
    rintro rfl
    have hqp := hq.dvd_of_dvd_pow ((Nat.dvd_add_iff_left
      (dvd_pow_self 2 (by decide : 16 ≠ 0))).mpr hd)
    exact (ne_of_lt hp2) ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp)
  let : Fact (Nat.Prime q) := ⟨hq⟩
  have h2 : (2 : ZMod q) ≠ 0 := by
    have h := mt (ZMod.natCast_eq_zero_iff 2 q).mp
      (mt (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2)
    simpa using h
  have hz := (ZMod.natCast_eq_zero_iff _ q).mpr hd
  push_cast at hz
  let x : ZMod q := p / 2
  have hx : x^16 = -1 := by
    dsimp [x]
    rw [div_pow, div_eq_iff (pow_ne_zero _ h2)]
    linear_combination hz
  have hne : x ≠ 0 := by
    intro he
    simp [he] at hx
  have ho : orderOf x = 2 ^ (4+1) := by
    apply orderOf_eq_prime_pow
    · change ¬ x^16 = 1
      rw [hx]
      intro hc
      apply h2
      linear_combination -hc
    · change x^32 = 1
      rw [show 32 = 16 * 2 by rfl, pow_mul, hx]
      norm_num
  refine ⟨?_, by simpa [x, div_eq_mul_inv] using ho⟩
  change 2 ^ (4+1) ∣ q - 1
  rw [← ho]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hne)

-- A composite surviving the input cutoff is a product a b with a ≤ b < a².
lemma balanced {n : ℕ} (hn : 5 ≤ n) (hr : n < n.minFac ^ 3) (hc : ¬ n.Prime) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ b < a^2 ∧ a * b = n := by
  let a := n.minFac
  have ha : a.Prime := Nat.minFac_prime (by omega)
  have hl : a^2 ≤ n := Nat.minFac_sq_le_self (by omega) hc
  obtain ⟨b, he⟩ := Nat.minFac_dvd n
  change n = a * b at he
  have hab : a ≤ b := by
    apply le_of_mul_le_mul_left _ ha.pos
    rw [← he, ← sq]
    exact hl
  have hb : b < a^2 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le a)
    rw [← he]
    change n < a^3 at hr
    simpa [pow_succ', sq, mul_assoc] using hr
  refine ⟨a, b, ha, ?_, hab, hb, he.symm⟩
  by_contra h
  have h2 : 2 ≤ b := ha.two_le.trans hab
  have hbf : b.minFac.Prime := Nat.minFac_prime (by omega)
  have hd : b ∣ n := he ▸ dvd_mul_left b a
  have hle : a ≤ b.minFac := Nat.minFac_le_of_dvd hbf.two_le
    (dvd_trans (Nat.minFac_dvd b) hd)
  exact (not_lt_of_ge ((Nat.pow_le_pow_left hle 2).trans
    (Nat.minFac_sq_le_self (by omega) h))) hb

-- A composite surviving the output cutoff yields at least one modulus.
lemma charge {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hr : p^5 < (p^16 + 2^16).minFac) (hc : ¬ (p^16 + 2^16).Prime) :
    ∃ q : ℕ, q.Prime ∧ 32 ∣ q - 1 ∧ p^5 < q ∧ q ≤ p^8 ∧
      orderOf ((p : ZMod q) * (2 : ZMod q)⁻¹) = 32 ∧ p^4 < ((p^16 + 2^16) / q).minFac := by
  obtain ⟨q, hq, hd, hq8⟩ := primeBelow h5 hc
  obtain ⟨hrq, horder⟩ := orderRestriction hp (by omega) hq hd
  have hq5 := hr.trans_le (Nat.minFac_le_of_dvd hq.two_le hd)
  refine ⟨q, hq, hrq, hq5, hq8, horder, ?_⟩
  have hne : (p^16 + 2^16) / q ≠ 1 := by
    intro he
    have hh := Nat.mul_div_cancel' hd
    rw [he, mul_one] at hh
    have hle : p^8 ≤ p^16 := Nat.pow_le_pow_right hp.pos (by decide)
    omega
  have hd' := dvd_trans (Nat.minFac_dvd _) (Nat.div_dvd_of_dvd hd)
  exact (Nat.pow_le_pow_right hp.pos (by decide : 4 ≤ 5)).trans_lt
    (hr.trans_le (Nat.minFac_le_of_dvd (Nat.minFac_prime hne).two_le hd'))

lemma orderImpliesDivisor {p q : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    (ho : orderOf ((p : ZMod q) * (2 : ZMod q)⁻¹) = 32) : q ∣ p^16 + 2^16 := by
  let : Fact (Nat.Prime q) := ⟨hq⟩
  let x : ZMod q := (p : ZMod q) / 2
  have hx : orderOf x = 32 := by simpa [x, div_eq_mul_inv] using ho
  have h32 : x^32 = 1 := hx ▸ pow_orderOf_eq_one x
  have hne : x^16 ≠ 1 := by
    intro he
    have hd := orderOf_dvd_of_pow_eq_one he
    rw [hx] at hd
    exact (by decide : ¬ 32 ∣ 16) hd
  have hz : (x^16-1)*(x^16+1) = 0 := by linear_combination h32
  have hn := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)
  have h2 : (2 : ZMod q) ≠ 0 := by
    have h := mt (ZMod.natCast_eq_zero_iff 2 q).mp
      (mt (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (ne_of_gt hq2))
    simpa using h
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  have hfrac := eq_neg_of_add_eq_zero_left hn
  dsimp [x] at hfrac
  rw [div_pow, div_eq_iff (pow_ne_zero _ h2)] at hfrac
  linear_combination hfrac

lemma smallSquares {q a b : ℕ} (hq : q.Prime) (ha : 0 < a) (hab : a+b < q)
    (he : (a : ZMod q)^2 = (b : ZMod q)^2) : a = b := by
  let : Fact (Nat.Prime q) := ⟨hq⟩
  have hz : ((a : ZMod q) - b) * ((a : ZMod q) + b) = 0 := by
    linear_combination he
  rcases mul_eq_zero.mp hz with h | h
  · have h' := congrArg ZMod.val (sub_eq_zero.mp h)
    rwa [ZMod.val_natCast_of_lt (show a < q by omega),
      ZMod.val_natCast_of_lt (show b < q by omega)] at h'
  · have hd : q ∣ a+b := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact h)
    exact False.elim ((not_le_of_gt hab) (Nat.le_of_dvd (by omega) hd))

lemma noMixed {q p r : ℕ} (hq : q.Prime) (hr : r.Prime) (hr2 : 2 < r)
    (hp : 0 < p) (hle : 4*p + r^3 < q)
    (he : (4 * (p : ZMod q))^2 = ((r : ZMod q)^3)^2) : False := by
  have h : 4*p = r^3 := smallSquares hq (by omega) hle (by push_cast; exact he)
  have hd : 2 ∣ r^3 := h ▸ dvd_mul_of_dvd_left (by decide : 2 ∣ 4) p
  exact (ne_of_lt hr2) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp
    (Nat.prime_two.dvd_of_dvd_pow hd))

-- A single q cannot account for two distinct inputs. Equal eighth powers
-- force equal fourth powers by size. Opposite eighth powers give (pr)^4
-- equal to ±256 modulo q. The negative branch gives one of the mixed
-- square congruences excluded above.
lemma largeFactorUnique {q p r : ℕ} (hq : q.Prime)
    (hp : p.Prime) (hr : r.Prime) (hp5 : 5 ≤ p) (hr5 : 5 ≤ r)
    (hpq : p^5 < q) (hrq : r^5 < q)
    (hdp : q ∣ p^16 + 2^16) (hdr : q ∣ r^16 + 2^16) : p = r := by
  let : Fact (Nat.Prime q) := ⟨hq⟩
  let m := max p r
  have hpm : p ≤ m := le_max_left _ _
  have hrm : r ≤ m := le_max_right _ _
  have hm : 5 ≤ m := hp5.trans hpm
  have hmq : m^5 < q := by
    unfold m
    rcases le_total p r with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  have hmp : m^4 * 5 ≤ m^5 := by
    rw [pow_succ m 4]
    exact Nat.mul_le_mul_left _ hm
  have h4 : 5^4 ≤ m^4 := Nat.pow_le_pow_left hm _
  have ha : p^4 + r^4 < q := by
    have h1 := Nat.pow_le_pow_left hpm 4
    have h2 := Nat.pow_le_pow_left hrm 4
    omega
  have hb : (p*r)^2 + 16 < q := by
    have h := Nat.pow_le_pow_left (Nat.mul_le_mul hpm hrm) 2
    rw [← sq, ← pow_mul] at h
    norm_num at h
    omega
  have hc : 4*m + m^3 < q := by
    have h1 : m^3 ≤ m^4 := Nat.pow_le_pow_right (by omega) (by decide)
    have h2 : m^1 ≤ m^3 := Nat.pow_le_pow_right (by omega) (by decide)
    rw [pow_one] at h2
    have h3 : m^3*5 ≤ m^4 := by
      rw [pow_succ m 3]
      exact Nat.mul_le_mul_left _ hm
    omega
  have hpz := (ZMod.natCast_eq_zero_iff _ q).mpr hdp
  have hrz := (ZMod.natCast_eq_zero_iff _ q).mpr hdr
  push_cast at hpz hrz
  let x := (p : ZMod q)
  let y := (r : ZMod q)
  have he : (x^8 - y^8) * (x^8 + y^8) = 0 := by
    dsimp [x,y]
    linear_combination hpz - hrz
  rcases mul_eq_zero.mp he with he | he
  · have hv : p^4 = r^4 := smallSquares hq (by positivity) ha (by
      push_cast
      simpa [← pow_mul, x, y] using sub_eq_zero.mp he)
    rcases lt_trichotomy p r with h | h | h
    · exact False.elim ((Nat.pow_lt_pow_left h (by decide : 4 ≠ 0)).ne hv)
    · exact h
    · exact False.elim ((Nat.pow_lt_pow_left h (by decide : 4 ≠ 0)).ne hv.symm)
  have hu : ((x*y)^4 - 256) * ((x*y)^4 + 256) = 0 := by
    change x^16 + 65536 = 0 at hpz
    linear_combination x^8 * he - hpz
  rcases mul_eq_zero.mp hu with hu | hu
  · have hv : (p*r)^2 = 16 := smallSquares hq (by positivity) hb (by
      push_cast
      change ((x*y)^2)^2 = 16^2
      linear_combination hu)
    have hl : 5*5 ≤ p*r := Nat.mul_le_mul hp5 hr5
    have h := Nat.pow_le_pow_left hl 2
    omega
  have hw : ((4*x)^2 - (y^3)^2) * ((4*y)^2 - (x^3)^2) = 0 := by
    linear_combination (x*y)^2 * hu - 16 * he
  rcases mul_eq_zero.mp hw with hw | hw
  · have h3 := Nat.pow_le_pow_left hrm 3
    exact (noMixed hq hr (by omega) hp.pos (by omega) (sub_eq_zero.mp hw)).elim
  · have h3 := Nat.pow_le_pow_left hpm 3
    exact (noMixed hq hp (by omega) hr.pos (by omega) (sub_eq_zero.mp hw)).elim

-- Each survivor is a balanced product, the unique input for some modulus,
-- or a prime pair. The cover need not be disjoint.
lemma sieveBound (j : ℕ) (hj : 5 ≤ 2^j) :
    ((Ico (2^j) (2^(j+1))).filter (fun n : ℕ =>
      n < n.minFac^3 ∧ n^5 < (n^16 + 2^16).minFac)).card ≤
    (∑ a ∈ (range (2^(j+1))).filter Nat.Prime,
    ((Ico a (a^2)).filter (fun b : ℕ =>
      b.Prime ∧ a*b ∈ Ico (2^j) (2^(j+1)) ∧ (a*b)^5 < ((a*b)^16 + 2^16).minFac)).card) +
    (((Ioc ((2^j)^5) ((2^(j+1))^8)).filter (fun q : ℕ => q.Prime ∧ 32 ∣ q - 1)).filter (fun q =>
    ((Ico (2^j) (2^(j+1))).filter (fun p : ℕ =>
      p.Prime ∧ p^5 < q ∧ q ≤ p^8 ∧ orderOf ((p : ZMod q) * (2 : ZMod q)⁻¹) = 32 ∧
      p^4 < ((p^16 + 2^16) / q).minFac)).Nonempty)).card +
    ((Ico (2^j) (2^(j+1))).filter (fun p : ℕ => p.Prime ∧ (p^16 + 2^16).Prime)).card := by
  let S : Finset ℕ := (Ico (2^j) (2^(j+1))).filter (fun n : ℕ =>
      n < n.minFac^3 ∧ n^5 < (n^16 + 2^16).minFac)
  let A := (range (2^(j+1))).filter Nat.Prime
  let B (a : ℕ) := (Ico a (a^2)).filter (fun b : ℕ =>
      b.Prime ∧ a*b ∈ Ico (2^j) (2^(j+1)) ∧ (a*b)^5 < ((a*b)^16 + 2^16).minFac)
  let Q := (Ioc ((2^j)^5) ((2^(j+1))^8)).filter (fun q : ℕ => q.Prime ∧ 32 ∣ q - 1)
  let P (q : ℕ) := (Ico (2^j) (2^(j+1))).filter (fun p : ℕ =>
      p.Prime ∧ p^5 < q ∧ q ≤ p^8 ∧ orderOf ((p : ZMod q) * (2 : ZMod q)⁻¹) = 32 ∧
      p^4 < ((p^16 + 2^16) / q).minFac)
  let G := (Ico (2^j) (2^(j+1))).filter (fun p : ℕ => p.Prime ∧ (p^16 + 2^16).Prime)
  let U := A.biUnion (fun a => (B a).image (a * ·))
  let D := Q.filter (fun q => (P q).Nonempty)
  let V := D.biUnion P
  have hcover : S ⊆ U ∪ V ∪ G := by
    intro n hn
    obtain ⟨hi, h3, h5⟩ := mem_filter.mp hn
    obtain ⟨hl, hu⟩ := mem_Ico.mp hi
    have hn5 := hj.trans hl
    by_cases hp : n.Prime
    · by_cases hc : (n^16 + 2^16).Prime
      · exact mem_union_right _ (mem_filter.mpr ⟨hi, hp, hc⟩)
      obtain ⟨q, hq, hm, hq5, hq8, ho, hr⟩ := charge hp hn5 h5 hc
      apply mem_union_left
      apply mem_union_right
      have hnP : n ∈ P q := mem_filter.mpr ⟨hi, hp, hq5, hq8, ho, hr⟩
      refine mem_biUnion.mpr ⟨q, mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_Ioc.mpr ⟨?_, ?_⟩, hq, hm⟩, ⟨n, hnP⟩⟩, hnP⟩
      · exact (Nat.pow_le_pow_left hl 5).trans_lt hq5
      · exact hq8.trans (Nat.pow_le_pow_left hu.le 8)
    · obtain ⟨a, b, ha, hb, hab, hba, he⟩ := balanced hn5 h3 hp
      have ha' : a < 2^(j+1) := by
        have h := Nat.le_mul_of_pos_right a hb.pos
        omega
      apply mem_union_left
      apply mem_union_left
      refine mem_biUnion.mpr ⟨a, mem_filter.mpr ⟨mem_range.mpr ha', ha⟩,
        mem_image.mpr ⟨b, mem_filter.mpr ⟨mem_Ico.mpr ⟨hab, hba⟩, hb, ?_, ?_⟩, he⟩⟩
      · rwa [he]
      · rwa [he]
  have hU : U.card ≤ ∑ a ∈ A, (B a).card :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  have hV : V.card ≤ D.card := by
    suffices V.card ≤ D.card * 1 by simpa only [mul_one] using this
    apply card_biUnion_le_card_mul
    intro q hqD
    have hq := (mem_filter.mp (mem_filter.mp hqD).1).2.1
    apply card_le_one.mpr
    intro p hpP r hrP
    obtain ⟨hi, hp, hpq, _, hpo, _⟩ := mem_filter.mp hpP
    obtain ⟨hi', hr, hrq, _, hro, _⟩ := mem_filter.mp hrP
    have hp5 := hj.trans (mem_Ico.mp hi).1
    have hr5 := hj.trans (mem_Ico.mp hi').1
    have hq2 : 2 < q := by
      have h := Nat.pow_le_pow_left hp5 5
      omega
    exact largeFactorUnique hq hp hr hp5 hr5 hpq hrq
      (orderImpliesDivisor hq hq2 hpo) (orderImpliesDivisor hq hq2 hro)
  exact (card_le_card hcover).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le U V).trans (Nat.add_le_add hU hV)) le_rfl))

-- Some interval must have more survivors than the sum of the two upper counts.
lemma weightedGap {m : ℕ} {s a t : ℕ → ℕ}
    (hs : 24 * (m * 2^(4*m)) <
      ∑ j ∈ Ico (3*m) (4*m), 10 * j^2 * 2^(4*m-j) * s j)
    (ha : (∑ j ∈ Ico (3*m) (4*m), 10 * j^2 * 2^(4*m-j) * a j) ≤
      13 * (m * 2^(4*m)))
    (ht : (∑ j ∈ Ico (3*m) (4*m), 10 * j^2 * 2^(4*m-j) * t j) ≤
      11 * (m * 2^(4*m))) :
    ∃ j ∈ Ico (3*m) (4*m), a j + t j < s j := by
  by_contra! h
  have hsum := Finset.sum_le_sum (s := Ico (3*m) (4*m))
    (fun j hj => Nat.mul_le_mul_left (10 * j^2 * 2^(4*m-j)) (h j hj))
  simp only [mul_add, sum_add_distrib] at hsum
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a375215_c2.main := by
  intro h1 h2 h3
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨A, hA⟩ := h2
  obtain ⟨T, hT⟩ := h3
  obtain ⟨m, hm, hS⟩ := h1 (N + A + T + 5)
  obtain ⟨j, hj, hgap⟩ := weightedGap hS (hA m (by omega)) (hT m (by omega))
  have hlo := (mem_Ico.mp hj).1
  have hj' : j < 2^j := Nat.lt_two_pow_self
  have hbound := sieveBound j (by omega)
  have hpos : 0 < ((Ico (2^j) (2^(j+1))).filter (fun p : ℕ => p.Prime ∧ (p^16 + 2^16).Prime)).card := by
    have hlt := hgap.trans_le hbound
    exact Nat.pos_of_ne_zero (fun hz => by
      rw [hz, add_zero] at hlt
      exact (lt_irrefl _ hlt))
  obtain ⟨p, hp⟩ := card_pos.mp hpos
  obtain ⟨hi, hpair⟩ := mem_filter.mp hp
  exact ⟨p, hpair, (show N < 2^j by omega).trans_le (mem_Ico.mp hi).1⟩

end OMA.R_oeis_a375215_c2_R1

