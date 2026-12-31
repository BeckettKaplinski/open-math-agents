import OMAReductions.R_oeis_a268081_R1
import Mathlib

/-!
# Small common factors and pairs of primes

For a prime exponent n greater than two, the order of two modulo any
prime factor q of 2^n - 1 is n. Thus q-1 is a multiple of 2n.
A common factor up to 100n consequently gives one of 49 linear forms.
A separate dyadic bound on each form suffices by a union bound.
-/

namespace OMA.R_oeis_a268081_R1_H1_R1

open Finset Filter

private theorem orderB {n q : ℕ} (hn : n.Prime) (hq : q.Prime) (hd : q ∣ 2^n-1) :
    n ∣ q-1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hp : (2 : ZMod q)^n = 1 := by
    have h := (ZMod.natCast_eq_zero_iff (2^n-1) q).mpr hd
    rw [Nat.cast_sub (Nat.one_le_pow n 2 (by decide)), Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one, sub_eq_zero] at h
    exact h
  have hne : (2 : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow hn.ne_zero] at hp
    exact zero_ne_one hp
  have he : orderOf (2 : ZMod q) = n := by
    rcases (Nat.dvd_prime hn).mp (orderOf_dvd_of_pow_eq_one hp) with h|h
    · have ht := orderOf_eq_one_iff.mp h
      rw [← one_add_one_eq_two, add_eq_left] at ht
      exact (one_ne_zero ht).elim
    · exact h
  rw [← he]
  exact ZMod.orderOf_dvd_card_sub_one hne

/-- Each small common factor forces the exponent into one of 49 prime pairs. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n.Prime → ∀ q : ℕ, q.Prime → q ∣ 2^n-1 → q ≤ 100*n →
    ∃ k ∈ Icc 1 49, q = 2*k*n+1

/-- A dyadic upper bound for each fixed pair of linear forms. -/
def H2 : Prop :=
  ∀ k ∈ Icc 1 49, ∃ A : ℕ, ∀ N ≥ A,
    let P := (Icc N (2*N)).filter Nat.Prime
    98 * (P.filter fun n => (2*k*n+1).Prime).card ≤ P.card

theorem H1_holds : H1 := by
  intro n hn hnp q hq hd hb
  obtain ⟨r, hr⟩ := orderB hnp hq hd
  have hq2 := hq.two_le
  have hrp : 0 < r := by
    by_contra! h
    rw [show r = 0 by omega, mul_zero] at hr
    omega
  have hnr : n ≤ n*r := Nat.le_mul_of_pos_right _ hrp
  have hqodd : q % 2 = 1 := (hq.eq_two_or_odd).resolve_left (by omega)
  have hnodd : n % 2 = 1 := (hnp.eq_two_or_odd).resolve_left (by omega)
  have hr2 : 2 ∣ r := by
    have he : (n*r)%2 = 0 := by omega
    rw [Nat.mul_mod, hnodd, one_mul, Nat.mod_mod] at he
    exact Nat.dvd_of_mod_eq_zero he
  obtain ⟨k, rfl⟩ := hr2
  have hk : 2*k < 100 := by
    by_contra! hc
    have := Nat.mul_le_mul_left n hc
    rw [Nat.mul_comm n 100] at this
    omega
  refine ⟨k, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  rw [Nat.mul_comm (2*k) n]
  omega

theorem main : H1 → H2 → OMA.R_oeis_a268081_R1.H1 := by
  intro h1 h2
  let K := Icc (1 : ℕ) 49
  let P := fun n : ℕ => (Icc n (2*n)).filter Nat.Prime
  let pairs := fun n k : ℕ => (P n).filter fun x => (2*k*x+1).Prime
  have jointly : ∀ᶠ N : ℕ in Filter.atTop, ∀ k ∈ K,
      98 * (pairs N k).card ≤ (P N).card := by
    apply (Filter.eventually_all_finite K.finite_toSet
      (p := fun k N => 98 * (pairs N k).card ≤ (P N).card)).2
    intro k hk
    exact Filter.eventually_atTop.2 (h2 k hk)
  obtain ⟨A,hA⟩ := Filter.eventually_atTop.1 jointly
  refine ⟨max A 3, ?_⟩
  intro N hN
  let S := (P N).filter fun n =>
    Nat.gcd (3 ^ n - 1) (2 ^ n - 1) ≠ 1 ∧
    (Nat.gcd (3 ^ n - 1) (2 ^ n - 1)).minFac ≤ 100*n
  have sub : S ⊆ K.biUnion (pairs N) := by
    intro n hn
    obtain ⟨hnP, hne, hsmall⟩ := mem_filter.mp hn
    obtain ⟨hnI, hnp⟩ := mem_filter.mp hnP
    have hn3 := (mem_Icc.mp hnI).1
    let g := Nat.gcd (3^n-1) (2^n-1)
    have hq : g.minFac.Prime := Nat.minFac_prime hne
    have hd : g.minFac ∣ 2^n-1 := (Nat.minFac_dvd g).trans (Nat.gcd_dvd_right _ _)
    obtain ⟨k,hk,he⟩ := h1 n (by omega) hnp _ hq hd hsmall
    exact mem_biUnion.mpr ⟨k, hk, mem_filter.mpr ⟨hnP, he ▸ hq⟩⟩
  have hcard : 98 * S.card ≤ 49 * (P N).card := by
    calc
      _ ≤ 98 * ∑ k ∈ K, (pairs N k).card :=
        Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)
      _ = ∑ k ∈ K, 98 * (pairs N k).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _k ∈ K, (P N).card := Finset.sum_le_sum (hA N (by omega))
      _ = 49 * (P N).card := by simp [K, Nat.card_Icc]
  change 2 * S.card ≤ (P N).card
  omega

end OMA.R_oeis_a268081_R1_H1_R1

