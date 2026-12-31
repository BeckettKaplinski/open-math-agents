import OMAStatements.S_oeis_a347225

-- Reduction oeis-a347225.R1 of A347225: Lesser of twin primes (A001359) being both half-period primes (A097443).
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a347225_R1

open OMA.S_oeis_a347225
open Finset

open scoped Classical

-- At both endpoints quadratic reciprocity will give a return at the half length.
-- This first input concerns only the distribution of twins in fixed residue classes.
def H1 : Prop :=
  {p : ℕ | p.Prime ∧ (p + 2).Prime}.Infinite →
    {p : ℕ | p.Prime ∧ (p + 2).Prime ∧
      (p % 120 = 41 ∨ p % 120 = 77 ∨ p % 120 = 119)}.Infinite

-- At arbitrarily large cutoffs at least a quarter of the candidates pass
-- the four tests for 2, 3, 5 and 7. All sample thresholds count candidates,
-- so these estimates require no lower bound on the growth of the twin count.
def H2 : Prop :=
  ∃ K : ℕ, ∀ N : ℕ, ∃ x ≥ N,
    let S := ((range x).filter fun p => p.Prime ∧ (p + 2).Prime ∧
      (p % 120 = 41 ∨ p % 120 = 77 ∨ p % 120 = 119))
    K ≤ S.card → S.card ≤ 4 * (S.filter fun p => ∀ d ∈ ({0, 2} : Finset ℕ),
        ∀ r ∈ ((p + d - 1) / 2).primeFactors, r ≤ 7 →
          10 ^ ((p + d - 1) / 2 / r) % (p + d) ≠ 1 % (p + d)).card

-- Each fixed prime r gets its own threshold. Composite r contribute nothing.
-- The estimate concerns only one endpoint at a time.
def H3 : Prop :=
  ∀ r : ℕ, 11 ≤ r → ∃ N : ℕ, ∀ x : ℕ, ∀ d ∈ ({0, 2} : Finset ℕ),
    let S := ((range x).filter fun p => p.Prime ∧ (p + 2).Prime ∧
      (p % 120 = 41 ∨ p % 120 = 77 ∨ p % 120 = 119))
    N ≤ S.card → 2 * r * (r - 2) * (S.filter fun p => r ∈ ((p + d - 1) / 2).primeFactors ∧
          10 ^ ((p + d - 1) / 2 / r) % (p + d) = 1 % (p + d)).card ≤ 3 * S.card

-- Beyond some fixed cutoff, bound the remaining events on each side.
-- Only exponents above B need to be estimated by this input.
def H4 : Prop :=
  ∃ k N : ℕ, ∀ x : ℕ, ∀ d ∈ ({0, 2} : Finset ℕ),
    let S := ((range x).filter fun p => p.Prime ∧ (p + 2).Prime ∧
      (p % 120 = 41 ∨ p % 120 = 77 ∨ p % 120 = 119))
    let b := Nat.log 2 (S.card / 200 + 2)
    let B := Nat.sqrt (b * S.card / 800)
    N ≤ S.card → 50 * (S.filter fun p => ∃ r ∈ ((p + d - 1) / 2).primeFactors,
          2 * k + 9 < r ∧ B < (p + d - 1) / 2 / r ∧
          10 ^ ((p + d - 1) / 2 / r) % (p + d) = 1 % (p + d)).card ≤ S.card

lemma exp_eq (q e : ℕ) : 10 ^ e % q = 1 % q ↔ (10 : ZMod q) ^ e = 1 := by
  change 10 ^ e ≡ 1 [MOD q] ↔ _
  rw [← ZMod.natCast_eq_natCast_iff]
  simp

lemma exact_from_order {q h : ℕ} (hh : 0 < h) (ho : orderOf (10 : ZMod q) = h) :
    ordBase10 q = h := by
  have he : h ∈ {e : ℕ | 1 ≤ e ∧ 10 ^ e % q = 1 % q} :=
    ⟨hh, (exp_eq q h).mpr (by rw [← ho]; exact pow_orderOf_eq_one _)⟩
  apply le_antisymm (Nat.sInf_le he)
  have hs := Nat.sInf_mem (Set.nonempty_of_mem he)
  rw [← ho]
  exact Nat.le_of_dvd hs.1 (orderOf_dvd_of_pow_eq_one ((exp_eq q _).mp hs.2))

-- The endpoint residues are 1, 3, 37 and 39 modulo 40. In each case
-- the signs for 2 and 5 agree, so their product is a square modulo q.
lemma period_of_class {q : ℕ} (hq : q.Prime)
    (hc : q % 40 = 1 ∨ q % 40 = 3 ∨ q % 40 = 37 ∨ q % 40 = 39) :
    (10 : ZMod q) ^ ((q - 1) / 2) = 1 := by
  let : Fact q.Prime := ⟨hq⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h2 : q ≠ 2 := by omega
  have hm : q % 2 = 1 := by omega
  have h5 : legendreSym q 5 = legendreSym 5 (q % 5 : ℕ) := by
    have hr := legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (by decide) h2
    rw [legendreSym.mod 5 (q : ℤ)] at hr
    push_cast
    exact hr
  have h10 : legendreSym q 10 = 1 := by
    rw [show (10 : ℤ) = 2 * 5 by decide, legendreSym.mul, h5,
      legendreSym.at_two h2, ZMod.χ₈_nat_eq_if_mod_eight, hm]
    rcases hc with h | h | h | h
    · rw [show q % 8 = 1 by omega, show q % 5 = 1 by omega]
      norm_num
    · rw [show q % 8 = 3 by omega, show q % 5 = 3 by omega]
      norm_num
    · rw [show q % 8 = 5 by omega, show q % 5 = 2 by omega]
      norm_num
    · rw [show q % 8 = 7 by omega, show q % 5 = 4 by omega]
      norm_num
  have hx := legendreSym.eq_pow q 10
  rw [h10] at hx
  rw [show (q - 1) / 2 = q / 2 by omega]
  simpa using hx.symm

lemma period_test {q : ℕ} (hq : 3 ≤ q) (hx : (10 : ZMod q) ^ ((q - 1) / 2) = 1)
    (ht : ∀ r : ℕ, r.Prime → r ∣ (q - 1) / 2 →
      10 ^ ((q - 1) / 2 / r) % q ≠ 1 % q) : halfPer q := by
  have hh : 0 < (q - 1) / 2 := by omega
  apply exact_from_order hh
  apply orderOf_eq_of_pow_and_pow_div_prime hh hx
  exact fun r hr hd he => ht r hr hd ((exp_eq q _).mpr he)

-- If t distinct prime divisors are at least 2^b, their product is at
-- least 2^(bt) and divides 10^e - 1, which is smaller than 2^(4e).
lemma large_returns (e b : ℕ) (he : 0 < e) :
    b * ((10 ^ e - 1 : ℕ).primeFactors.filter fun q => 2 ^ b ≤ q).card ≤ 4 * e := by
  let A := (10 ^ e - 1 : ℕ).primeFactors
  let G := A.filter (fun q => 2 ^ b ≤ q)
  have hn : 0 < 10 ^ e - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) he.ne')
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_mul, pow_mul]
  calc
    _ = ∏ _q ∈ G, 2 ^ b := by rw [prod_const]
    _ ≤ ∏ q ∈ G, q := by
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      exact fun q hq => (mem_filter.mp hq).2
    _ ≤ ∏ q ∈ A, q := by
      refine prod_le_prod_of_subset_of_one_le (filter_subset _ _) (fun _ _ => Nat.zero_le _) ?_
      exact fun q hq _ => (Nat.prime_of_mem_primeFactors hq).one_lt.le
    _ ≤ 10 ^ e - 1 := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd _)
    _ ≤ _ := (Nat.sub_le _ _).trans (Nat.pow_le_pow_left (by decide) e)

lemma large_total (B b : ℕ) :
    b * ((Icc 1 B).biUnion fun e =>
      (10 ^ e - 1 : ℕ).primeFactors.filter (fun q => 2 ^ b ≤ q)).card ≤ 4 * B ^ 2 := by
  apply le_trans (Nat.mul_le_mul_left _ card_biUnion_le)
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _e ∈ Icc 1 B, 4 * B := by
      apply sum_le_sum
      intro e he
      obtain ⟨h1,h2⟩ := mem_Icc.mp he
      exact (large_returns e b h1).trans (Nat.mul_le_mul_left _ h2)
    _ = _ := by rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]; ring

-- Charge primes below 2^b at most m/200 places and all larger primes
-- returning at exponents through B at most another m/200 places.
lemma scaled_short (m d : ℕ) :
    let b := Nat.log 2 (m / 200 + 2)
    let B := Nat.sqrt (b * m / 800)
    100 * (((Icc 1 B).biUnion fun e =>
        (10 ^ e - 1 : ℕ).primeFactors).image (fun q => q - d)).card ≤ m := by
  intro b B
  let A := (Icc 1 B).biUnion fun e => (10 ^ e - 1 : ℕ).primeFactors
  let G := (Icc 1 B).biUnion fun e =>
    (10 ^ e - 1 : ℕ).primeFactors.filter (fun q => 2 ^ b ≤ q)
  have hb : 0 < b := Nat.log_pos (by decide) (by omega)
  have hsmall : 200 * (Ico 2 (2 ^ b)).card ≤ m := by
    rw [Nat.card_Ico]
    have h : 2 ^ b ≤ m / 200 + 2 := Nat.pow_log_le_self 2 (by omega)
    omega
  have hlarge : 200 * G.card ≤ m := by
    have hsq : B ^ 2 ≤ b * m / 800 := Nat.sqrt_le' _
    have hest : b * G.card ≤ 4 * B ^ 2 := large_total B b
    apply Nat.le_of_mul_le_mul_left _ hb
    nlinarith only [(Nat.le_div_iff_mul_le (by decide : 0 < 800)).mp hsq, hest]
  have cover : A ⊆ Ico 2 (2 ^ b) ∪ G := by
    intro q hq
    obtain ⟨e, he, hf⟩ := mem_biUnion.mp hq
    rcases lt_or_ge q (2 ^ b) with h | h
    · exact mem_union_left _ (mem_Ico.mpr ⟨(Nat.prime_of_mem_primeFactors hf).two_le, h⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨e, he, mem_filter.mpr ⟨hf, h⟩⟩)
  apply le_trans (Nat.mul_le_mul_left _ card_image_le)
  have hu := (card_le_card cover).trans (card_union_le _ _)
  change 100 * A.card ≤ m
  omega

lemma short_mem {p d e B : ℕ} (hp : (p + d).Prime) (he : 0 < e) (hb : e ≤ B)
    (hx : 10 ^ e % (p + d) = 1 % (p + d)) :
    p ∈ ((Icc 1 B).biUnion fun j => (10 ^ j - 1 : ℕ).primeFactors).image
      (fun q => q - d) := by
  refine mem_image.mpr ⟨p + d, mem_biUnion.mpr ⟨e, mem_Icc.mpr ⟨he,hb⟩, ?_⟩,
    Nat.add_sub_cancel _ _⟩
  have hs : 1 < 10 ^ e := one_lt_pow₀ (by decide) he.ne'
  exact Nat.mem_primeFactors.mpr ⟨hp, (Nat.modEq_iff_dvd' hs.le).mp hx.symm, by omega⟩

-- Telescoping over all odd r starting at 11 bounds the sum of
-- 3/(2r(r-2)) by 1/12. We keep the remainder term and clear denominators.
lemma loss_sum (C : ℕ) (a : ℕ → ℕ) (n : ℕ)
    (ha : ∀ j < n, 2 * (2 * j + 11) * (2 * j + 9) * a j ≤ 3 * C) :
    12 * (2 * n + 9) * (∑ j ∈ range n, a j) + 9 * C ≤ (2 * n + 9) * C := by
  induction n with
  | zero => simp [Nat.mul_comm]
  | succ n ih =>
    have h := ih fun j hj => ha j (by omega)
    have h' := ha n (Nat.lt_succ_self n)
    rw [sum_range_succ]
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 2 * n + 9)
    nlinarith only [Nat.mul_le_mul_left (2 * n + 11) h, h']

lemma loss_bound (S : Finset ℕ) (E : ℕ → Finset ℕ) (n : ℕ)
    (he : ∀ j < n, 2 * (2 * j + 11) * (2 * j + 9) * (E (2 * j + 11)).card ≤ 3 * S.card) :
    12 * ((range n).biUnion (fun j => E (2 * j + 11))).card ≤ S.card := by
  have h := loss_sum S.card (fun j => (E (2 * j + 11)).card) n he
  apply le_trans (Nat.mul_le_mul_left 12 card_biUnion_le)
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 2 * n + 9)
  nlinarith only [h, Nat.zero_le S.card]

-- A finite maximum makes the fixed-divisor estimates simultaneous.
lemma common_bound (h3 : H3) (k : ℕ) :
    ∃ N : ℕ, ∀ x : ℕ, ∀ d ∈ ({0, 2} : Finset ℕ),
      let S := ((range x).filter fun p => p.Prime ∧ (p + 2).Prime ∧
      (p % 120 = 41 ∨ p % 120 = 77 ∨ p % 120 = 119))
      N ≤ S.card → ∀ j < k,
        let r := 2 * j + 11
        2 * r * (2 * j + 9) * (S.filter fun p => r ∈ ((p + d - 1) / 2).primeFactors ∧
          10 ^ ((p + d - 1) / 2 / r) % (p + d) = 1 % (p + d)).card ≤ 3 * S.card := by
  induction k with
  | zero =>
    refine ⟨0, ?_⟩
    intro x d _ S _ j hj
    omega
  | succ k ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨M, hM⟩ := h3 (2 * k + 11) (by omega)
    refine ⟨max N M, ?_⟩
    intro x d hd S hx j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hl | rfl
    · exact hN x d hd (le_trans (le_max_left _ _) hx) j hl
    · exact hM x d hd (le_trans (le_max_right _ _) hx)

lemma half_of_avoid {p d k B : ℕ} {S : Finset ℕ} (hmem : p ∈ S)
    (hp : (p + d).Prime)
    (hc : (p + d) % 40 = 1 ∨ (p + d) % 40 = 3 ∨
      (p + d) % 40 = 37 ∨ (p + d) % 40 = 39)
    (hsmall : ∀ r ∈ ((p + d - 1) / 2).primeFactors, r ≤ 7 →
          10 ^ ((p + d - 1) / 2 / r) % (p + d) ≠ 1 % (p + d))
    (hmed : p ∉ (range k).biUnion (fun j =>
      let r := 2 * j + 11
      (S.filter fun p => r ∈ ((p + d - 1) / 2).primeFactors ∧
          10 ^ ((p + d - 1) / 2 / r) % (p + d) = 1 % (p + d))))
    (htail : p ∉ (S.filter fun p => ∃ r ∈ ((p + d - 1) / 2).primeFactors,
          2 * k + 9 < r ∧ B < (p + d - 1) / 2 / r ∧
          10 ^ ((p + d - 1) / 2 / r) % (p + d) = 1 % (p + d)))
    (hshort : p ∉ ((Icc 1 B).biUnion fun e =>
        (10 ^ e - 1 : ℕ).primeFactors).image (fun q => q - d)) :
    halfPer (p + d) := by
  have hp2 := hp.two_le
  have h3 : 3 ≤ p + d := by omega
  have hh : 0 < (p + d - 1) / 2 := by omega
  apply period_test h3 (period_of_class hp hc)
  intro r hr hd he
  have hf := Nat.mem_primeFactors.mpr ⟨hr, hd, hh.ne'⟩
  by_cases hl : r ≤ 7
  · exact hsmall r hf hl he
  have ho := hr.eq_two_or_odd
  have h9 : r ≠ 9 := by
    intro h
    subst r
    exact (by decide : ¬Nat.Prime 9) hr
  by_cases hm : r ≤ 2 * k + 9
  · apply hmed
    refine mem_biUnion.mpr ⟨(r - 11) / 2, mem_range.mpr (by omega), ?_⟩
    have hr' : 2 * ((r - 11) / 2) + 11 = r := by omega
    dsimp only
    rw [hr']
    exact mem_filter.mpr ⟨hmem, hf, he⟩
  by_cases hb : B < (p + d - 1) / 2 / r
  · apply htail
    simp only [mem_filter]
    exact ⟨hmem, r, hf, by omega, hb, he⟩
  have hepos := Nat.div_pos (Nat.le_of_dvd hh hd) hr.pos
  exact hshort (short_mem hp hepos (by omega) he)

-- Each side costs at most 1/12 + 1/50 + 1/100 = 34/300.
-- Of the original 75/300 this leaves at least 7/300 after both sides.
lemma many_survive (S L : Finset ℕ) (E T U : ℕ → Finset ℕ)
    (hl : S.card ≤ 4 * L.card)
    (h : ∀ d ∈ ({0, 2} : Finset ℕ), 12 * (E d).card ≤ S.card ∧
      50 * (T d).card ≤ S.card ∧ 100 * (U d).card ≤ S.card) :
    7 * S.card ≤ 300 * (L \ ((E 0 ∪ T 0 ∪ U 0) ∪ (E 2 ∪ T 2 ∪ U 2))).card := by
  have hside (d : ℕ) (hd : d ∈ ({0, 2} : Finset ℕ)) :
      300 * (E d ∪ T d ∪ U d).card ≤ 34 * S.card := by
    obtain ⟨he,ht,hu⟩ := h d hd
    have h1 := card_union_le (E d) (T d)
    have h2 := card_union_le (E d ∪ T d) (U d)
    omega
  have h0 := hside 0 (by simp)
  have h2 := hside 2 (by simp)
  have hsum := card_union_le (E 0 ∪ T 0 ∪ U 0) (E 2 ∪ T 2 ∪ U 2)
  let W := (E 0 ∪ T 0 ∪ U 0) ∪ (E 2 ∪ T 2 ∪ U 2)
  have hw := card_sdiff_add_card_inter L W
  have hcap : (L ∩ W).card ≤ W.card := card_le_card inter_subset_right
  unfold W at hw hcap
  omega

lemma survivor_above (S F : Finset ℕ) (a : ℕ)
    (hs : 300 * (a + 1) ≤ S.card) (hf : 7 * S.card ≤ 300 * F.card) :
    ∃ p ∈ F, a < p := by
  by_contra! h
  have hsub : F ⊆ range (a + 1) := fun p hp => mem_range.mpr (Nat.lt_succ_of_le (h p hp))
  have hh := card_le_card hsub
  rw [card_range] at hh
  omega

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a347225.main := by
  intro h1 h2 h3 h4 ht
  obtain ⟨Nl, hL⟩ := h2
  obtain ⟨k, Nt, ht'⟩ := h4
  obtain ⟨Nm, hm⟩ := common_bound h3 k
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨F, hF, hcard⟩ := (h1 ht).exists_subset_card_eq (300 * (a + 1) + Nl + Nm + Nt)
  obtain ⟨z, hz⟩ := F.exists_le
  obtain ⟨x, hx, hl⟩ := hL (z + 1)
  let S := ((range x).filter fun p => p.Prime ∧ (p + 2).Prime ∧
      (p % 120 = 41 ∨ p % 120 = 77 ∨ p % 120 = 119))
  let b := Nat.log 2 (S.card / 200 + 2)
  let B := Nat.sqrt (b * S.card / 800)
  let L := (S.filter fun p => ∀ d ∈ ({0, 2} : Finset ℕ),
        ∀ r ∈ ((p + d - 1) / 2).primeFactors, r ≤ 7 →
          10 ^ ((p + d - 1) / 2 / r) % (p + d) ≠ 1 % (p + d))
  let M (d r : ℕ) := (S.filter fun p => r ∈ ((p + d - 1) / 2).primeFactors ∧
          10 ^ ((p + d - 1) / 2 / r) % (p + d) = 1 % (p + d))
  let E (d : ℕ) := (range k).biUnion fun j => M d (2 * j + 11)
  let T (d : ℕ) := (S.filter fun p => ∃ r ∈ ((p + d - 1) / 2).primeFactors,
          2 * k + 9 < r ∧ B < (p + d - 1) / 2 / r ∧
          10 ^ ((p + d - 1) / 2 / r) % (p + d) = 1 % (p + d))
  let U (d : ℕ) := ((Icc 1 B).biUnion fun e =>
        (10 ^ e - 1 : ℕ).primeFactors).image (fun q => q - d)
  have hsize : 300 * (a + 1) + Nl + Nm + Nt ≤ S.card := by
    rw [← hcard]
    apply card_le_card
    intro p hp
    have hpz := hz p hp
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hF hp⟩
  have hl' : S.card ≤ 4 * L.card := hl (show Nl ≤ S.card by omega)
  have hnm : Nm ≤ S.card := by omega
  have hnt : Nt ≤ S.card := by omega
  have hside : ∀ d ∈ ({0, 2} : Finset ℕ), 12 * (E d).card ≤ S.card ∧
      50 * (T d).card ≤ S.card ∧ 100 * (U d).card ≤ S.card := by
    intro d hd
    exact ⟨loss_bound S (M d) k (hm x d hd hnm),
      ht' x d hd hnt, scaled_short S.card d⟩
  obtain ⟨p, hp, hpa⟩ := survivor_above S _ a (by omega) (many_survive S L E T U hl' hside)
  obtain ⟨hlp, haway⟩ := mem_sdiff.mp hp
  simp only [L, mem_filter] at hlp
  obtain ⟨hps, hlocal⟩ := hlp
  have hpS := hps
  simp only [S, mem_filter] at hpS
  obtain ⟨_, hp0, hp2, hc⟩ := hpS
  simp only [mem_union, not_or] at haway
  refine ⟨p, ⟨hp0, hp2, ?_, ?_⟩, hpa⟩
  · exact half_of_avoid (d := 0) (k := k) (B := B) hps hp0 (by omega)
      (hlocal 0 (by simp)) haway.1.1.1 haway.1.1.2 haway.1.2
  · exact half_of_avoid (d := 2) (k := k) (B := B) hps hp2 (by omega)
      (hlocal 2 (by simp)) haway.2.1.1 haway.2.1.2 haway.2.2

end OMA.R_oeis_a347225_R1
