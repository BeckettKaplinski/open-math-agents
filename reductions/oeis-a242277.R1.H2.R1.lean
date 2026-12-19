import OMAReductions.R_oeis_a242277_R1

-- Reduction oeis-a242277.R1.H2.R1 of step oeis-a242277.R1.H2
-- Credit: @GTXFerrari

/-!
# A two-part counting criterion for Sun's prime prefix sums

Let A consist of the positive prefix sums below p. It suffices to consider
lengths at most p since each term is at least one. Write d = floor(log₂ p).
The first estimate concerns joint avoidance for small prime divisors of p−1.
The second only counts individual incidences for the remaining divisors,
on all of A, with no conditioning on the first estimate.
-/

namespace OMA.R_oeis_a242277_R1_H2_R1

open OMA.S_oeis_a242277 Finset

/-- At least a 1/d fraction survives the tests for q ≤ d². -/
def H1 : Prop :=
  ∀ n : ℕ, 3000 < n →
    let p := pr n
    let d := Nat.log 2 p
    let A := ((Icc 1 p).image (fun k => ∑ i ∈ Icc 1 k, pr i)).filter
      (fun g => 0 < g ∧ g < p)
    A.card ≤ d * (A.filter (fun g : ℕ => ∀ q ∈ (p - 1).primeFactors, q ≤ d ^ 2 →
      (g : ZMod p) ^ ((p - 1) / q) ≠ 1)).card

/-- Summing all counts for q > d² costs strictly less than a 1/d fraction. -/
def H2 : Prop :=
  ∀ n : ℕ, 3000 < n →
    let p := pr n
    let d := Nat.log 2 p
    let A := ((Icc 1 p).image (fun k => ∑ i ∈ Icc 1 k, pr i)).filter
      (fun g => 0 < g ∧ g < p)
    d * (∑ q ∈ (p - 1).primeFactors.filter (fun q => d ^ 2 < q),
      (A.filter (fun g : ℕ => (g : ZMod p) ^ ((p - 1) / q) = 1)).card) < A.card

lemma outside_union (S Q : Finset ℕ) (B : ℕ → Finset ℕ) (d N : ℕ)
    (hS : N ≤ d * S.card) (hB : d * (∑ q ∈ Q, (B q).card) < N) :
    ∃ x ∈ S, ∀ q ∈ Q, x ∉ B q := by
  have hcard : (Q.biUnion B).card < S.card := by
    by_contra! h
    exact (not_le_of_gt hB) (hS.trans (Nat.mul_le_mul_left d (h.trans card_biUnion_le)))
  obtain ⟨x, hx, hx'⟩ := exists_mem_notMem_of_card_lt_card hcard
  exact ⟨x, hx, fun q hq h => hx' (mem_biUnion.mpr ⟨q, hq, h⟩)⟩

theorem main : H1 → H2 → OMA.R_oeis_a242277_R1.H2 := by
  intro hsmall hlarge n hn
  let p := pr n
  let d := Nat.log 2 p
  let A := ((Icc 1 p).image (fun k => ∑ i ∈ Icc 1 k, pr i)).filter
    (fun g => 0 < g ∧ g < p)
  let S := A.filter (fun g : ℕ => ∀ q ∈ (p - 1).primeFactors, q ≤ d ^ 2 →
    (g : ZMod p) ^ ((p - 1) / q) ≠ 1)
  let Q := (p - 1).primeFactors.filter (fun q => d ^ 2 < q)
  let B := fun q : ℕ => A.filter (fun g : ℕ => (g : ZMod p) ^ ((p - 1) / q) = 1)
  obtain ⟨g, hg, havoid⟩ :=
    outside_union S Q B d A.card (hsmall n hn) (hlarge n hn)
  obtain ⟨hgA, hs⟩ := mem_filter.mp hg
  obtain ⟨himg, hpos, hlt⟩ := mem_filter.mp hgA
  obtain ⟨k, hk, he⟩ := mem_image.mp himg
  refine ⟨g, k, (mem_Icc.mp hk).1, he.symm, hlt, ?_⟩
  have hp : p.Prime := Nat.prime_nth_prime (n - 1)
  letI : Fact p.Prime := ⟨hp⟩
  have hne : (g : ZMod p) ≠ 0 := by
    intro h
    exact (not_le_of_gt hlt) (Nat.le_of_dvd hpos ((ZMod.natCast_eq_zero_iff g p).mp h))
  have hpn : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  apply orderOf_eq_of_pow_and_pow_div_prime hpn (ZMod.pow_card_sub_one_eq_one hne)
  intro q hq hdiv
  have hmem : q ∈ (p - 1).primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hdiv, hpn.ne'⟩
  rcases le_or_gt q (d ^ 2) with h | h
  · exact hs q hmem h
  · exact fun heq => havoid q (mem_filter.mpr ⟨hmem, h⟩) (mem_filter.mpr ⟨hgA, heq⟩)

end OMA.R_oeis_a242277_R1_H2_R1
