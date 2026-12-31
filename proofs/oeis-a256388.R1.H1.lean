import OMAReductions.R_oeis_a256388_R1

open OMA.S_oeis_a256388

private lemma cardFactors_two_mul_eq_two {a : ℕ} (ha : a ≠ 0) :
    ArithmeticFunction.cardFactors (2 * a) = 2 ↔ a.Prime := by
  rw [ArithmeticFunction.cardFactors_mul (by decide) ha,
    ArithmeticFunction.cardFactors_apply_prime (by decide : Nat.Prime 2)]
  constructor
  · intro h
    have h1 : ArithmeticFunction.cardFactors a = 1 := by omega
    exact ArithmeticFunction.cardFactors_eq_one_iff_prime.mp h1
  · intro hp
    rw [ArithmeticFunction.cardFactors_apply_prime hp]

theorem OMA.solution : OMA.R_oeis_a256388_R1.H1 := by
  intro n hn
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn.pos.ne'
  have hmem : ∀ p : ℕ, p ∈ primesFor n ↔ p = n + 4 ∧ T (n + 2) := by
    intro p
    constructor
    · rintro ⟨hp, hnp, hsub, hadd⟩
      have hp2 : p ≠ 2 := by
        intro h2
        subst h2
        have hn_eq : n = 1 := by omega
        subst hn_eq
        simp at hsub
      have hp_odd : Odd p := hp.odd_of_ne_two hp2
      have hsub_even : 2 ∣ p - n := by
        obtain ⟨k, rfl⟩ := hn
        obtain ⟨m, rfl⟩ := hp_odd
        refine ⟨m - k, by omega⟩
      have hadd_even : 2 ∣ p + n := by
        obtain ⟨k, rfl⟩ := hn
        obtain ⟨m, rfl⟩ := hp_odd
        refine ⟨m + k + 1, by omega⟩
      obtain ⟨a, ha_eq⟩ := hsub_even
      obtain ⟨b, hb_eq⟩ := hadd_even
      have ha0 : a ≠ 0 := by omega
      have hb0 : b ≠ 0 := by omega
      have ha_prime : a.Prime := (cardFactors_two_mul_eq_two ha0).mp (ha_eq ▸ hsub)
      have hb_prime : b.Prime := (cardFactors_two_mul_eq_two hb0).mp (hb_eq ▸ hadd)
      have hba : a + n = b := by omega
      have ha_even : Even a := by
        by_contra ha_odd
        have hodd_a : Odd a := Nat.not_even_iff_odd.mp ha_odd
        have heven_b : Even b := hba ▸ hodd_a.add_odd hn
        have hb2 : b = 2 := (hb_prime.even_iff.mp heven_b)
        have ha2_le : 2 ≤ a := ha_prime.two_le
        omega
      have ha2 : a = 2 := ha_prime.even_iff.mp ha_even
      subst ha2
      have hp_eq : p = n + 4 := by omega
      have hb_eq2 : b = n + 2 := by omega
      subst hb_eq2
      exact ⟨hp_eq, hb_prime, hp_eq ▸ hp⟩
    · rintro ⟨rfl, hT2, hT4⟩
      refine ⟨hT4, by omega, ?_, ?_⟩
      · rw [show n + 4 - n = 2 * 2 by omega]
        exact (cardFactors_two_mul_eq_two (by decide)).mpr (by decide)
      · rw [show n + 4 + n = 2 * (n + 2) by omega]
        exact (cardFactors_two_mul_eq_two (by omega)).mpr hT2
  constructor
  · rintro ⟨_, hcard⟩
    have hne : (primesFor n).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty.mp hempty, Set.ncard_empty] at hcard
      omega
    obtain ⟨p, hp⟩ := hne
    exact ((hmem p).mp hp).2
  · intro hT
    refine ⟨hn1, ?_⟩
    have hset : primesFor n = {n + 4} := by
      ext p
      rw [hmem p, Set.mem_singleton_iff]
      exact ⟨fun h => h.1, fun hp => ⟨hp, hT⟩⟩
    rw [hset, Set.ncard_singleton]
