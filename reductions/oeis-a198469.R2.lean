import OMAStatements.S_oeis_a198469

-- Credit: @antanairesis. OEIS A198469 by V. Shevelev and P. J. C. Moses.
-- Lean statement by @jswiergo.
-- Split at a dyadic height for the scaled left endpoint. The first step
-- only localizes an attained jump. The second tests exceptional spans of
-- eight prime gaps by rescaling their endpoints back to the prime axis.
-- Both estimates remain open. At height 2^k the scales first needing
-- this height satisfy k^2 ≤ 6n. This choice separates the two searches
-- for 16 ≤ n ≤ 228 in a finite sieve, which is no part of the proof.
namespace OMA.R_oeis_a198469_R2
open Nat Finset OMA.S_oeis_a198469

/-- If seven occurs as a jump of the sampled counting function,
it occurs already in the indicated finite prefix. -/
def H1 : Prop := {p : ℕ | p.Prime ∧ (p + 2).Prime}.Infinite →
  ∀ n : ℕ, 16 ≤ n →
    let F := fun i => primeCounting' (nth Nat.Prime i * n)
    (∃ i, F (i + 1) = F i + 7) →
    ∃ i, nth Nat.Prime i * n ≤ 2 ^ (6 * n).sqrt ∧ F (i + 1) = F i + 7

/-- A long span with endpoints a and b leaves no prime above 2 in
(a/n, b/n - 4] before the dyadic cutoff, with integer quotients. -/
def H2 : Prop := ∀ n : ℕ, 16 ≤ n → ∀ j : ℕ,
  let a := nth Nat.Prime j
  let b := nth Nat.Prime (j + 8)
  a + 4 * n < b →
    primeCounting (min (2 ^ (6 * n).sqrt / n) (b / n - 4)) ≤
      primeCounting (max 2 (a / n))

lemma jump {n m : ℕ} (hn : 16 ≤ n) :
    Good n m ↔ primeCounting' (nth Nat.Prime (m + 1) * n) =
      primeCounting' (nth Nat.Prime m * n) + 7 := by
  let a := nth Nat.Prime m * n
  let b := nth Nat.Prime (m + 1) * n
  have hab : a < b := Nat.mul_lt_mul_of_pos_right
    (nth_strictMono infinite_setOfPred_prime (Nat.lt_succ_self m)) (by omega)
  have hsub : a.primesLE ⊆ b.primesBelow :=
    primesBelow_mono (show a + 1 ≤ b from hab)
  have he : b.primesBelow \ a.primesLE = (Ioo a b).filter Nat.Prime := by
    ext x
    simp only [mem_sdiff, mem_primesBelow, mem_primesLE, mem_filter, mem_Ioo]
    grind
  have ha : ¬ a.Prime := Nat.not_prime_mul (prime_nth_prime m).ne_one (by omega)
  have he' : a.primeCounting = a.primeCounting' := count_succ_eq_count ha
  have hc := card_sdiff_add_card_eq_card hsub
  rw [he, primesLE_card_eq_primeCounting, primesBelow_card_eq_primeCounting', he'] at hc
  change ((Ioo a b).filter Nat.Prime).card = 7 ↔ b.primeCounting' = a.primeCounting' + 7
  omega

lemma count_cross {a b p : ℕ} (hp : p.Prime) (ha : a < p) (hb : p ≤ b) :
    primeCounting a < primeCounting b := by
  refine lt_of_le_of_lt (b := Nat.count Nat.Prime p) ?_ ?_
  · exact count_monotone Nat.Prime (show a + 1 ≤ p from ha)
  · exact (lt_nth_iff_count_lt infinite_setOfPred_prime).mpr
      ((nth_count hp).trans_lt (Nat.lt_succ_of_le hb))

/-- The last prime below p*n and the eighth thereafter bracket the
full scaled gap. After division by n their shortened interval contains p. -/
lemma wide_span (h : H2) {n p q : ℕ} (hn : 16 ≤ n) (hp : p.Prime) (hp2 : 2 < p)
    (hB : p * n ≤ 2 ^ (6 * n).sqrt) (hgap : p + 4 ≤ q)
    (hc : primeCounting' (q * n) = primeCounting' (p * n) + 7) : False := by
  let j := primeCounting' (p * n) - 1
  have hpos : primeCounting' (p * n) ≠ 0 := mt primeCounting'_eq_zero_iff.mp
    (not_le.mpr (hp2.trans_le (Nat.le_mul_of_pos_right _ (by omega))))
  have ha : nth Nat.Prime j < p * n :=
    (lt_nth_iff_count_lt infinite_setOfPred_prime).mp
      (show j < primeCounting' (p * n) by omega)
  have hb : q * n ≤ nth Nat.Prime (j + 8) :=
    (count_le_iff_le_nth infinite_setOfPred_prime).mp
      (show primeCounting' (q * n) ≤ j + 8 by omega)
  have hn0 : 0 < n := by omega
  have h4 := (Nat.mul_le_mul_right n hgap).trans hb
  have span : nth Nat.Prime j + 4 * n < nth Nat.Prime (j + 8) :=
    lt_of_lt_of_le (Nat.add_lt_add_right ha (4 * n)) (by rwa [Nat.add_mul] at h4)
  refine (h n hn j span).not_gt (count_cross hp ?_ ?_)
  · exact max_lt hp2 ((Nat.div_lt_iff_lt_mul hn0).mpr ha)
  · exact le_min ((Nat.le_div_iff_mul_le hn0).mpr hB)
      (Nat.le_sub_of_add_le ((Nat.le_div_iff_mul_le hn0).mpr h4))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a198469.main := by
  intro hl hs ht n hn m hm hmin
  have hc := (jump hn).mp hm
  obtain ⟨i, hi, hi'⟩ := hl ht n hn ⟨m, hc⟩
  have hmi : m ≤ i := le_of_not_gt fun h => hmin i h ((jump hn).mpr hi')
  have hmono := nth_strictMono infinite_setOfPred_prime
  have hB := (Nat.mul_le_mul_right n (hmono.monotone hmi)).trans hi
  by_contra! hbad
  have hp := prime_nth_prime m
  have hq := prime_nth_prime (m + 1)
  have hp2 : 2 < nth Nat.Prime m := lt_of_le_of_ne hp.two_le hbad.1.symm
  refine wide_span hs hn hp hp2 hB ?_ hc
  have hlt : nth Nat.Prime m < nth Nat.Prime (m + 1) := hmono (Nat.lt_succ_self m)
  have hne : nth Nat.Prime m + 2 ≠ nth Nat.Prime (m + 1) :=
    fun he => hbad.2 (he.symm ▸ hq)
  have hodd := hp.eq_two_or_odd
  have hodd' := hq.eq_two_or_odd
  omega

end OMA.R_oeis_a198469_R2
