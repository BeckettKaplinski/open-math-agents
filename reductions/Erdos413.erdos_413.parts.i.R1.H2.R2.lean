import OMAReductions.R_Erdos413_erdos_413_parts_i_R1
import Mathlib

-- Reduction Erdos413.erdos_413.parts.i.R1.H2.R2 of Erdős Problem 413 (ω-barriers)
-- Credit: @granaria

/-
Growing primorial wheel with sub-logarithmic window compression.

Scale: n in the dyadic block [2 ^ k, 2 ^ (k + 1)], with
  s  = max 2 (Nat.log 2 (Nat.log 2 k + 4)),
  P  = product of the primes up to 2 ^ s (a primorial of size k ^ O(1)),
  J₀ = 4 * (Nat.log 2 k + 1),
  L  = k / s + Nat.log 2 (k + 1).
The lags 1 ≤ d ≤ Nat.log 2 n are split into three ranges without a gap:

* 1 ≤ d ≤ J₀: the sieve condition, counted by H1 (the set S is non-empty).
* J₀ < d ≤ L: the first-moment defect bound H2 (on average over S, less than half a
  violated lag per element), followed by a pigeonhole step.
* L < d ≤ Nat.log 2 n: proved here for every element of the wheel. If P ∣ n, every prime
  p ≤ 2 ^ s dividing n - d divides d, so the primes up to 2 ^ s contribute at most
  ω(d) ≤ Nat.log 2 (k + 1). The primes above 2 ^ s contribute at most k / s, since their
  product is below 2 ^ (k + 1).

No prime condition is imposed anywhere, and the wheel modulus grows with k.
-/

namespace OMA.R_Erdos413_erdos_413_parts_i_R1_H2_R2

/-- **Short-window wheel barriers exist.** At arbitrarily large dyadic scales `k` some multiple
`n` of the primorial `P` in `[2 ^ k, 2 ^ (k + 1)]` satisfies `ω (n - d) ≤ d` for all lags
`1 ≤ d ≤ 4 * (Nat.log 2 k + 1)`. -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ k ≥ K,
    let s := max 2 (Nat.log 2 (Nat.log 2 k + 4))
    let P := ((Finset.Icc 1 (2 ^ s)).filter Nat.Prime).prod id
    let J₀ := 4 * (Nat.log 2 k + 1)
    0 < ((Finset.Icc (2 ^ k) (2 ^ (k + 1))).filter fun n : ℕ =>
      P ∣ n ∧ ∀ d ≤ J₀, 1 ≤ d → (n - d).primeFactors.card ≤ d).card

/-- **First-moment defect bound.** From some scale on, the short-window wheel barriers `n` of
`H1` have on average at most half a violated lag `d` in the middle range `J₀ < d ≤ L`, where
`L = k / s + Nat.log 2 (k + 1)`. -/
def H2 : Prop :=
  ∃ K₀ : ℕ, ∀ k ≥ K₀,
    let s := max 2 (Nat.log 2 (Nat.log 2 k + 4))
    let P := ((Finset.Icc 1 (2 ^ s)).filter Nat.Prime).prod id
    let J₀ := 4 * (Nat.log 2 k + 1)
    let L := k / s + Nat.log 2 (k + 1)
    let S := (Finset.Icc (2 ^ k) (2 ^ (k + 1))).filter fun n : ℕ =>
      P ∣ n ∧ ∀ d ≤ J₀, 1 ≤ d → (n - d).primeFactors.card ≤ d
    2 * ∑ n ∈ S,
        ((Finset.Ioc J₀ L).filter fun d : ℕ => d < (n - d).primeFactors.card).card ≤ S.card

section

private theorem two_pow_card_primeFactors_le {m : ℕ} (hm : 1 ≤ m) :
    2 ^ m.primeFactors.card ≤ m :=
  calc 2 ^ m.primeFactors.card = ∏ _p ∈ m.primeFactors, 2 := (Finset.prod_const _).symm
    _ ≤ ∏ p ∈ m.primeFactors, p :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ m := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)

private theorem small_prime_pinning {n d s : ℕ}
    (hP : ((Finset.Icc 1 (2 ^ s)).filter Nat.Prime).prod id ∣ n) (hd : 1 ≤ d) (hdn : d ≤ n) :
    (n - d).primeFactors.card ≤
      d.primeFactors.card + ((n - d).primeFactors.filter (2 ^ s < ·)).card := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (n - d).primeFactors) (fun p => 2 ^ s < p)
  have hsub : ((n - d).primeFactors.filter fun p => ¬ 2 ^ s < p) ⊆ d.primeFactors := by
    intro p hp
    obtain ⟨hp, hle⟩ := Finset.mem_filter.1 hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpn : p ∣ n :=
      (Finset.dvd_prod_of_mem id (Finset.mem_filter.2
        ⟨Finset.mem_Icc.2 ⟨hpp.one_lt.le, not_lt.1 hle⟩, hpp⟩)).trans hP
    have hpd : p ∣ n - (n - d) := Nat.dvd_sub hpn (Nat.dvd_of_mem_primeFactors hp)
    rw [Nat.sub_sub_self hdn] at hpd
    exact Nat.mem_primeFactors.2 ⟨hpp, hpd, Nat.one_le_iff_ne_zero.1 hd⟩
  have hcard := Finset.card_le_card hsub
  omega

private theorem rough_card_le {m k s : ℕ} (hm : m < 2 ^ (k + 1)) (hs : 1 ≤ s) :
    (m.primeFactors.filter (2 ^ s < ·)).card ≤ k / s := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp
  have hpow : (2 ^ s) ^ (m.primeFactors.filter (2 ^ s < ·)).card ≤ m :=
    calc (2 ^ s) ^ (m.primeFactors.filter (2 ^ s < ·)).card
        = ∏ _p ∈ m.primeFactors.filter (2 ^ s < ·), 2 ^ s := (Finset.prod_const _).symm
      _ ≤ ∏ p ∈ m.primeFactors.filter (2 ^ s < ·), p :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
          fun _ hp => (Finset.mem_filter.1 hp).2.le
      _ ≤ ∏ p ∈ m.primeFactors, p :=
        Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
          fun _ hp _ => (Nat.prime_of_mem_primeFactors hp).one_lt.le
      _ ≤ m := Nat.le_of_dvd hm0 (Nat.prod_primeFactors_dvd m)
  rw [← pow_mul] at hpow
  have hexp := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 (hpow.trans_lt hm)
  rw [Nat.le_div_iff_mul_le hs, Nat.mul_comm]
  exact Nat.lt_succ_iff.1 hexp

private theorem sublog_window_compression {n d k s : ℕ} (hs : 1 ≤ s)
    (hP : ((Finset.Icc 1 (2 ^ s)).filter Nat.Prime).prod id ∣ n) (hn : n ≤ 2 ^ (k + 1))
    (hd : 1 ≤ d) (hdk : d ≤ k + 1) (hL : k / s + Nat.log 2 (k + 1) < d) :
    (n - d).primeFactors.card ≤ d := by
  rcases Nat.lt_or_ge n d with hlt | hdn
  · simp [Nat.sub_eq_zero_of_le hlt.le]
  have hpin := small_prime_pinning hP hd hdn
  have hrough : ((n - d).primeFactors.filter (2 ^ s < ·)).card ≤ k / s :=
    rough_card_le (by omega) hs
  have hsmall : d.primeFactors.card ≤ Nat.log 2 (k + 1) :=
    Nat.le_log_of_pow_le (by norm_num) ((two_pow_card_primeFactors_le hd).trans hdk)
  omega

private theorem first_moment_pigeonhole (S : Finset ℕ) (f : ℕ → ℕ) (hS : 0 < S.card)
    (h : 2 * ∑ n ∈ S, f n ≤ S.card) : ∃ n ∈ S, f n = 0 := by
  by_contra hcon
  have hone : ∀ n ∈ S, 1 ≤ f n := fun n hn =>
    Nat.one_le_iff_ne_zero.2 fun h0 => hcon ⟨n, hn, h0⟩
  have hsum : S.card ≤ ∑ n ∈ S, f n := by
    simpa using Finset.card_nsmul_le_sum S f 1 hone
  omega

end

theorem main : H1 → H2 → OMA.R_Erdos413_erdos_413_parts_i_R1.H2 := by
  intro h1 h2 N
  obtain ⟨K₀, hK₀⟩ := h2
  obtain ⟨k, hk, hpos⟩ := h1 (max K₀ N)
  have hdef := hK₀ k ((le_max_left _ _).trans hk)
  have hNk : N ≤ k := (le_max_right _ _).trans hk
  dsimp only at hpos hdef
  obtain ⟨n, hnS, hn0⟩ := first_moment_pigeonhole _ _ hpos hdef
  obtain ⟨hnI, hP, hshort⟩ := Finset.mem_filter.1 hnS
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.1 hnI
  refine ⟨n, hNk.trans (Nat.lt_two_pow_self.le.trans hlo), fun d hd1 hdlog => ?_⟩
  have hdk : d ≤ k + 1 := by
    have hmono := Nat.log_mono_right (b := 2) hhi
    rw [Nat.log_pow (by norm_num)] at hmono
    exact hdlog.trans hmono
  by_cases hdJ : d ≤ 4 * (Nat.log 2 k + 1)
  · exact hshort d hdJ hd1
  by_cases hdL : d ≤ k / max 2 (Nat.log 2 (Nat.log 2 k + 4)) + Nat.log 2 (k + 1)
  · have hmem := Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 hn0)
      (Finset.mem_Ioc.2 ⟨not_le.1 hdJ, hdL⟩)
    exact not_lt.1 hmem
  · exact sublog_window_compression (le_max_of_le_left (by norm_num)) hP hhi hd1 hdk
      (not_le.1 hdL)

end OMA.R_Erdos413_erdos_413_parts_i_R1_H2_R2
