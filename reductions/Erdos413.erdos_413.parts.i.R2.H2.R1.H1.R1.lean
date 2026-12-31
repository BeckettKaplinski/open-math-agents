import OMAReductions.R_Erdos413_erdos_413_parts_i_R2_H2_R1

-- Reduction Erdos413.erdos_413.parts.i.R2.H2.R1.H1.R1 of step
-- Erdos413.erdos_413.parts.i.R2.H2.R1.H1
-- Credit: @granaria

/-
Pin the primes `2` and `3` via `6 ∣ 6 * m` in the lower lag band `3 * L + 1 ≤ j ≤ 9 * L / 2`,
and charge each exceptional pair in the upper lag band `9 * L / 2 < j ≤ 6 * L` to the
shifted divisor sum via `2 ^ (7 * L / 2 + 2) ≤ (6 * m - j).divisors.card`.
-/

namespace OMA.R_Erdos413_erdos_413_parts_i_R2_H2_R1_H1_R1

open ArithmeticFunction
open scoped omega

/-- **Lower sub-band pair count (`3 * L + 1 ≤ j ≤ 9 * L / 2`).** From some scale on, after
pinning primes `≤ 3` to `j`, eight times the pair count is at most `A.card`. -/
def H1 : Prop :=
  ∃ K₁ : ℕ, ∀ k ≥ K₁,
    let L := Nat.log 2 k + 1
    let B := 2 ^ ((k + 1) / (L + 1) + 1)
    let A := (Finset.Icc ((2 ^ k + 5) / 6) (2 ^ (k + 1) / 6)).filter fun m : ℕ =>
      (6 * m - 1).Prime ∧ (3 * m - 1).Prime ∧ ω (2 * m - 1) ≤ 2 ∧
        ∀ j ≤ 3 * L, 4 ≤ j → ω (6 * m - j) ≤ j
    8 * (∑ m ∈ A, ((Finset.Icc (3 * L + 1) (9 * L / 2)).filter fun j =>
      j < L + (j.primeFactors.filter fun p => p ≤ 3).card +
        ((6 * m - j).primeFactors.filter fun p => 3 < p ∧ p ≤ B).card).card) ≤ A.card

/-- **Upper sub-band shifted divisor moment (`9 * L / 2 < j ≤ 6 * L`).** From some scale on,
eight times the shifted divisor sum over `A` and `9 * L / 2 < j ≤ 6 * L` is at most
`2 ^ (7 * L / 2 + 2) * A.card`. -/
def H2 : Prop :=
  ∃ K₂ : ℕ, ∀ k ≥ K₂,
    let L := Nat.log 2 k + 1
    let A := (Finset.Icc ((2 ^ k + 5) / 6) (2 ^ (k + 1) / 6)).filter fun m : ℕ =>
      (6 * m - 1).Prime ∧ (3 * m - 1).Prime ∧ ω (2 * m - 1) ≤ 2 ∧
        ∀ j ≤ 3 * L, 4 ≤ j → ω (6 * m - j) ≤ j
    8 * (∑ m ∈ A, ∑ j ∈ Finset.Icc (9 * L / 2 + 1) (6 * L),
      (6 * m - j).divisors.card) ≤ 2 ^ (7 * L / 2 + 2) * A.card

section

private theorem pin_6 {m j B : ℕ} (hj : 1 ≤ j) :
    ((6 * m - j).primeFactors.filter fun p => p ≤ B).card ≤
      (j.primeFactors.filter fun p => p ≤ 3).card +
      ((6 * m - j).primeFactors.filter fun p => 3 < p ∧ p ≤ B).card := by
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro p hp
  obtain ⟨hu, hb⟩ := Finset.mem_filter.mp hp
  apply Finset.mem_union.mpr
  rcases le_or_gt p 3 with h | h
  · obtain ⟨hp', hd, hn⟩ := Nat.mem_primeFactors.mp hu
    have h6 : p ∣ 6 := by
      have := hp'.two_le
      rcases show p = 2 ∨ p = 3 by omega with rfl | rfl <;> decide
    have hjp := Nat.dvd_sub (dvd_mul_of_dvd_left h6 m) hd
    rw [show 6 * m - (6 * m - j) = j by omega] at hjp
    exact .inl (Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp', hjp, by omega⟩, h⟩)
  · exact .inr (Finset.mem_filter.mpr ⟨hu, h, hb⟩)

private theorem two_pow_card_le_divisors {u : ℕ} (hu : u ≠ 0) :
    2 ^ u.primeFactors.card ≤ u.divisors.card := by
  rw [Nat.card_divisors hu, ← Finset.prod_const]
  refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => ?_
  obtain ⟨h, hd, _⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.succ_le_succ (h.factorization_pos_of_dvd hu hd)

private theorem band_split (m L B : ℕ) :
    let P := fun j : ℕ => j < L + ((6 * m - j).primeFactors.filter fun p => p ≤ B).card
    ((Finset.Icc (3 * L + 1) (6 * L)).filter P).card ≤
      ((Finset.Icc (3 * L + 1) (9 * L / 2)).filter fun j =>
        j < L + (j.primeFactors.filter fun p => p ≤ 3).card +
          ((6 * m - j).primeFactors.filter fun p => 3 < p ∧ p ≤ B).card).card +
      ((Finset.Icc (9 * L / 2 + 1) (6 * L)).filter P).card := by
  intro P
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro j hj
  obtain ⟨hi, h⟩ := Finset.mem_filter.mp hj
  obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hi
  apply Finset.mem_union.mpr
  rcases le_or_gt j (9 * L / 2) with ht | ht
  · refine .inl (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl, ht⟩, ?_⟩)
    rw [Nat.add_assoc]
    exact h.trans_le (Nat.add_le_add_left (pin_6 (by omega)) _)
  · exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht, hr⟩, h⟩)

private theorem upper_charge (m L B : ℕ) :
    let J := Finset.Icc (9 * L / 2 + 1) (6 * L)
    let P := fun j : ℕ => j < L + ((6 * m - j).primeFactors.filter fun p => p ≤ B).card
    2 ^ (7 * L / 2 + 2) * (J.filter P).card ≤
      ∑ j ∈ J, (6 * m - j).divisors.card := by
  intro J P
  calc
    _ = ∑ _j ∈ J.filter P, 2 ^ (7 * L / 2 + 2) := by
      rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ ∑ j ∈ J.filter P, (6 * m - j).divisors.card := by
      refine Finset.sum_le_sum fun j hj => ?_
      obtain ⟨hi, h⟩ := Finset.mem_filter.mp hj
      have hl := (Finset.mem_Icc.mp hi).1
      unfold P at h
      have hc : 7 * L / 2 + 2 ≤ (6 * m - j).primeFactors.card :=
        le_trans (by omega) (Finset.card_filter_le _ (fun p => p ≤ B))
      have hn : 6 * m - j ≠ 0 := by
        intro hz
        simp [hz] at hc
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) hc).trans
        (two_pow_card_le_divisors hn)
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

end

theorem main : H1 → H2 → OMA.R_Erdos413_erdos_413_parts_i_R2_H2_R1.H1 := by
  rintro ⟨K₁, h₁⟩ ⟨K₂, h₂⟩
  refine ⟨max K₁ K₂, ?_⟩
  intro k hk L B A
  let I := Finset.Icc (3 * L + 1) (9 * L / 2)
  let J := Finset.Icc (9 * L / 2 + 1) (6 * L)
  let P := fun m j : ℕ => j < L + ((6 * m - j).primeFactors.filter fun p => p ≤ B).card
  let X := ∑ m ∈ A, (I.filter fun j =>
    j < L + (j.primeFactors.filter fun p => p ≤ 3).card +
      ((6 * m - j).primeFactors.filter fun p => 3 < p ∧ p ≤ B).card).card
  let Y := ∑ m ∈ A, (J.filter (P m)).card
  have hx : 8 * X ≤ A.card := h₁ k (le_max_left _ _ |>.trans hk)
  have hy : 8 * Y ≤ A.card := by
    apply Nat.le_of_mul_le_mul_left (c := 2 ^ (7 * L / 2 + 2)) _ (by positivity)
    rw [Nat.mul_left_comm]
    refine le_trans (Nat.mul_le_mul_left 8 ?_) (h₂ k (le_max_right _ _ |>.trans hk))
    unfold Y
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun m _ => upper_charge m L B
  have hs : (∑ m ∈ A, ((Finset.Icc (3 * L + 1) (6 * L)).filter (P m)).card) ≤ X + Y := by
    unfold X Y
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun m _ => band_split m L B
  exact (Nat.mul_le_mul_left 4 hs).trans (by omega)

end OMA.R_Erdos413_erdos_413_parts_i_R2_H2_R1_H1_R1
