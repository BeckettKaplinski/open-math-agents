import OMAReductions.R_Erdos413_erdos_413_parts_i_R2_H1_R1

-- Reduction Erdos413.erdos_413.parts.i.R2.H1.R1.H1.R1 of step
-- Erdos413.erdos_413.parts.i.R2.H1.R1.H1
-- Credit: @granaria

/-
Lift the 60-wheel (`m = 10 * r`, `6 * m = 60 * r`) into the parent 6-wheel
after discarding candidates that fail the strict cube test on `20 * r - 1`.

1. Unconditional `omega_le_of_pow_lt`: `u < u.minFac ^ (d + 1) → ω u ≤ d`.
2. Unconditional `60`-wheel factorizations for lags `j = 4, 5, 6` (`lags456`):
   `60r - 4 = 4(15r - 1)`, `60r - 5 = 5(12r - 1)`, `60r - 6 = 6(10r - 1)`.
3. Pure-ℕ Buchstab roughness split on `20 * r - 1` (`(2^k)^3 < minFac^10` vs
   `minFac^3 ≤ 20 * r - 1`): asymptotic survival ~90% (loss ~10% vs 50% limit).
-/

namespace OMA.R_Erdos413_erdos_413_parts_i_R2_H1_R1_H1_R1

open ArithmeticFunction
open scoped omega

/-- **Cofinal abundance of `60`-wheel rough candidates.** At arbitrarily large dyadic scales
`k`, more than `8 * 2 ^ (k - 2 L ^ 2)` multipliers `r` with `2 ^ k ≤ 60 * r ≤ 2 ^ (k + 1)`
satisfy the `60`-wheel primality and roughness conditions plus `ω (60 * r - j) ≤ j` for
`7 ≤ j ≤ 2 L`. -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ k ≥ K,
    let L := Nat.log 2 k + 1
    8 * 2 ^ (k - 2 * L ^ 2) <
      ((Finset.Icc ((2 ^ k + 59) / 60) (2 ^ (k + 1) / 60)).filter fun r : ℕ =>
        (60 * r - 1).Prime ∧ (30 * r - 1).Prime ∧
        (2 ^ k) ^ 3 < (20 * r - 1).minFac ^ 10 ∧
        15 * r - 1 < (15 * r - 1).minFac ^ 4 ∧
        12 * r - 1 < (12 * r - 1).minFac ^ 5 ∧
        10 * r - 1 < (10 * r - 1).minFac ^ 5 ∧
        ∀ j ≤ 2 * L, 7 ≤ j → ω (60 * r - j) ≤ j).card

/-- **Eventual Buchstab cube-roughness survival.** From some scale on, at most half of the
rough `60`-wheel candidates in `A` fail the strict cube test `20 * r - 1 < (20 * r - 1).minFac ^ 3`. -/
def H2 : Prop :=
  ∃ K₀ : ℕ, ∀ k ≥ K₀,
    let L := Nat.log 2 k + 1
    let A := (Finset.Icc ((2 ^ k + 59) / 60) (2 ^ (k + 1) / 60)).filter fun r : ℕ =>
      (60 * r - 1).Prime ∧ (30 * r - 1).Prime ∧
      (2 ^ k) ^ 3 < (20 * r - 1).minFac ^ 10 ∧
      15 * r - 1 < (15 * r - 1).minFac ^ 4 ∧
      12 * r - 1 < (12 * r - 1).minFac ^ 5 ∧
      10 * r - 1 < (10 * r - 1).minFac ^ 5 ∧
      ∀ j ≤ 2 * L, 7 ≤ j → ω (60 * r - j) ≤ j
    2 * (A.filter fun r => (20 * r - 1).minFac ^ 3 ≤ 20 * r - 1).card ≤ A.card

section

private theorem omega_card (u : ℕ) : ω u = u.primeFactors.card := by
  rw [cardDistinctFactors_apply, Nat.primeFactors, List.card_toFinset]

private theorem omega_le_of_pow_lt {u d : ℕ} (h : u < u.minFac ^ (d + 1)) :
    ω u ≤ d := by
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · simp
  rw [omega_card]
  by_contra! hd
  apply h.not_ge
  calc
    u.minFac ^ (d + 1) ≤ u.minFac ^ u.primeFactors.card :=
      Nat.pow_le_pow_right u.minFac_pos hd
    _ = ∏ _p ∈ u.primeFactors, u.minFac := (Finset.prod_const _).symm
    _ ≤ ∏ p ∈ u.primeFactors, p :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun _ hp =>
        Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hp).two_le
          (Nat.dvd_of_mem_primeFactors hp)
    _ ≤ u := Nat.le_of_dvd hu (Nat.prod_primeFactors_dvd u)

private theorem omega_mul_le (a b : ℕ) : ω (a * b) ≤ ω a + ω b := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  simp only [omega_card, Nat.primeFactors_mul ha hb]
  exact Finset.card_union_le _ _

private theorem lags456 {r : ℕ} (hr : 1 ≤ r)
    (h4 : 15 * r - 1 < (15 * r - 1).minFac ^ 4)
    (h5 : 12 * r - 1 < (12 * r - 1).minFac ^ 5)
    (h6 : 10 * r - 1 < (10 * r - 1).minFac ^ 5) :
    ∀ j, 4 ≤ j → j ≤ 6 → ω (60 * r - j) ≤ j := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr
  intro j hj hj'
  interval_cases j
  · rw [show 60 * (1 + s) - 4 = 4 * (15 * (1 + s) - 1) by omega]
    exact (omega_mul_le _ _).trans (Nat.add_le_add
      (cardDistinctFactors_apply_prime_pow Nat.prime_two (by decide : 2 ≠ 0)).le
      (omega_le_of_pow_lt (d := 3) h4))
  · rw [show 60 * (1 + s) - 5 = 5 * (12 * (1 + s) - 1) by omega]
    exact (omega_mul_le _ _).trans (Nat.add_le_add
      (cardDistinctFactors_apply_prime (by decide : Nat.Prime 5)).le
      (omega_le_of_pow_lt (d := 4) h5))
  · rw [show 60 * (1 + s) - 6 = 6 * (10 * (1 + s) - 1) by omega]
    exact (omega_mul_le _ _).trans (Nat.add_le_add
      (show ω 6 ≤ 2 from (omega_mul_le 2 3).trans (Nat.add_le_add
        (cardDistinctFactors_apply_prime Nat.prime_two).le
        (cardDistinctFactors_apply_prime Nat.prime_three).le))
      (omega_le_of_pow_lt (d := 4) h6))

private theorem lift_Icc {k r : ℕ}
    (hr : r ∈ Finset.Icc ((2 ^ k + 59) / 60) (2 ^ (k + 1) / 60)) :
    10 * r ∈ Finset.Icc ((2 ^ k + 5) / 6) (2 ^ (k + 1) / 6) := by
  rw [Finset.mem_Icc] at hr ⊢
  omega

end

theorem main : H1 → H2 → OMA.R_Erdos413_erdos_413_parts_i_R2_H1_R1.H1 := by
  rintro h₁ ⟨K₀, h₂⟩ K
  obtain ⟨k, hk, hcount⟩ := h₁ (max K (max K₀ 6))
  refine ⟨k, by omega, ?_⟩
  let L := Nat.log 2 k + 1
  let A := (Finset.Icc ((2 ^ k + 59) / 60) (2 ^ (k + 1) / 60)).filter fun r : ℕ =>
    (60 * r - 1).Prime ∧ (30 * r - 1).Prime ∧
    (2 ^ k) ^ 3 < (20 * r - 1).minFac ^ 10 ∧
    15 * r - 1 < (15 * r - 1).minFac ^ 4 ∧
    12 * r - 1 < (12 * r - 1).minFac ^ 5 ∧
    10 * r - 1 < (10 * r - 1).minFac ^ 5 ∧
    ∀ j ≤ 2 * L, 7 ≤ j → ω (60 * r - j) ≤ j
  let bad (r : ℕ) := (20 * r - 1).minFac ^ 3 ≤ 20 * r - 1
  let G := A.filter fun r => ¬ bad r
  have hc : 8 * 2 ^ (k - 2 * L ^ 2) < A.card := hcount
  have hb : 2 * (A.filter bad).card ≤ A.card := h₂ k (by omega)
  have hp : (A.filter bad).card + G.card = A.card :=
    Finset.card_filter_add_card_filter_not _
  have hg : 4 * 2 ^ (k - 2 * L ^ 2) < G.card := by omega
  have hinj : Function.Injective (fun r : ℕ => 10 * r) := by
    intro a b hab
    dsimp at hab
    omega
  apply hg.trans_le
  rw [← Finset.card_image_of_injective G hinj]
  apply Finset.card_le_card
  intro m hm
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hm
  obtain ⟨ha, hn⟩ := Finset.mem_filter.mp hr
  obtain ⟨hi, h60, h30, _, h4, h5, h6, htail⟩ := Finset.mem_filter.mp ha
  have h64 : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
  have hr1 : 1 ≤ r := by
    have := (Finset.mem_Icc.mp hi).1
    omega
  refine Finset.mem_filter.mpr ⟨lift_Icc hi, ?_⟩
  rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc]
  refine ⟨h60, h30, lt_of_not_ge hn, ?_⟩
  intro j hj hj4
  by_cases hj6 : j ≤ 6
  · exact lags456 hr1 h4 h5 h6 j hj4 hj6
  · exact htail j hj (by omega)

end OMA.R_Erdos413_erdos_413_parts_i_R2_H1_R1_H1_R1
