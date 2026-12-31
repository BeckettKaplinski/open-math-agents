import OMAReductions.R_Erdos413_erdos_413_parts_i_R2_H1_R1

-- Reduction Erdos413.erdos_413.parts.i.R2.H1.R1.H2.R1 of step
-- Erdos413.erdos_413.parts.i.R2.H1.R1.H2
-- Credit: @granaria

/-
Pin the primes `2` and `3` via `6 ∣ 6 * m` in the lower lag band `2 * L < j ≤ 5 * L / 2`,
and charge each exceptional candidate in the upper lag band `5 * L / 2 < j ≤ 3 * L`
to the shifted divisor sum via `2 ^ (9 * L / 4 + 2) ≤ (6 * m - j).divisors.card`.
-/

namespace OMA.R_Erdos413_erdos_413_parts_i_R2_H1_R1_H2_R1

open ArithmeticFunction
open scoped omega

/-- **Lower sub-band first moment (`2 * L < j ≤ 5 * L / 2`).** From some scale on, after
pinning primes `≤ 3` to `j`, the first-moment count of lags exceeding `j` is at most a
quarter of `A.card`. -/
def H1 : Prop :=
  ∃ K₁ : ℕ, ∀ k ≥ K₁,
    let L := Nat.log 2 k + 1
    let B := 2 ^ ((k + 1) / (L / 4 + 1) + 1)
    let A := (Finset.Icc ((2 ^ k + 5) / 6) (2 ^ (k + 1) / 6)).filter fun m : ℕ =>
      (6 * m - 1).Prime ∧ (3 * m - 1).Prime ∧ 2 * m - 1 < (2 * m - 1).minFac ^ 3 ∧
        ∀ j ≤ 2 * L, 4 ≤ j → ω (6 * m - j) ≤ j
    4 * (∑ m ∈ A, ((Finset.Icc (2 * L + 1) (5 * L / 2)).filter fun j =>
      j < L / 4 + (j.primeFactors.filter fun p => p ≤ 3).card +
        ((6 * m - j).primeFactors.filter fun p => 3 < p ∧ p ≤ B).card).card) ≤ A.card

/-- **Upper sub-band shifted divisor moment (`5 * L / 2 < j ≤ 3 * L`).** From some scale on,
four times the shifted divisor sum over `A` and `5 * L / 2 < j ≤ 3 * L` is at most
`2 ^ (9 * L / 4 + 2) * A.card`. -/
def H2 : Prop :=
  ∃ K₂ : ℕ, ∀ k ≥ K₂,
    let L := Nat.log 2 k + 1
    let A := (Finset.Icc ((2 ^ k + 5) / 6) (2 ^ (k + 1) / 6)).filter fun m : ℕ =>
      (6 * m - 1).Prime ∧ (3 * m - 1).Prime ∧ 2 * m - 1 < (2 * m - 1).minFac ^ 3 ∧
        ∀ j ≤ 2 * L, 4 ≤ j → ω (6 * m - j) ≤ j
    4 * (∑ m ∈ A, ∑ j ∈ Finset.Icc (5 * L / 2 + 1) (3 * L),
      (6 * m - j).divisors.card) ≤ 2 ^ (9 * L / 4 + 2) * A.card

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

private theorem charge (A : Finset ℕ) (P : ℕ → Prop) [DecidablePred P]
    (f : ℕ → ℕ) (c : ℕ) (h : ∀ m, P m → c ≤ f m) :
    c * (A.filter P).card ≤ ∑ m ∈ A, f m := by
  calc
    c * (A.filter P).card = ∑ _m ∈ A.filter P, c := by
      rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ ∑ m ∈ A.filter P, f m :=
      Finset.sum_le_sum fun m hm => h m (Finset.mem_filter.mp hm).2
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

private theorem first_moment (A I : Finset ℕ) (P : ℕ → ℕ → Prop)
    [∀ m, DecidablePred (P m)] :
    (A.filter fun m => ∃ j ∈ I, P m j).card ≤ ∑ m ∈ A, (I.filter (P m)).card := by
  simpa only [one_mul] using charge A (fun m => ∃ j ∈ I, P m j)
    (fun m => (I.filter (P m)).card) 1 (by
      rintro m ⟨j, hj, h⟩
      exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, h⟩⟩)

private theorem divisor_moment (A : Finset ℕ) (L B : ℕ) :
    let J := Finset.Icc (5 * L / 2 + 1) (3 * L)
    2 ^ (9 * L / 4 + 2) * (A.filter fun m => ∃ j ∈ J,
      j < L / 4 + ((6 * m - j).primeFactors.filter fun p => p ≤ B).card).card ≤
      ∑ m ∈ A, ∑ j ∈ J, (6 * m - j).divisors.card := by
  intro J
  apply charge
  rintro m ⟨j, hj, h⟩
  have hl := (Finset.mem_Icc.mp hj).1
  have hc : 9 * L / 4 + 2 ≤ (6 * m - j).primeFactors.card :=
    le_trans (by omega) (Finset.card_filter_le _ (fun p => p ≤ B))
  have hn : 6 * m - j ≠ 0 := by
    intro hz
    simp [hz] at hc
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) hc).trans
    ((two_pow_card_le_divisors hn).trans
      (Finset.single_le_sum (f := fun i => (6 * m - i).divisors.card)
        (fun _ _ => Nat.zero_le _) hj))

end

theorem main : H1 → H2 → OMA.R_Erdos413_erdos_413_parts_i_R2_H1_R1.H2 := by
  rintro ⟨K₁, h₁⟩ ⟨K₂, h₂⟩
  refine ⟨max K₁ K₂, ?_⟩
  intro k hk L B A
  let I := Finset.Icc (2 * L + 1) (5 * L / 2)
  let J := Finset.Icc (5 * L / 2 + 1) (3 * L)
  let P := fun m j : ℕ => j < L / 4 + (j.primeFactors.filter fun p => p ≤ 3).card +
    ((6 * m - j).primeFactors.filter fun p => 3 < p ∧ p ≤ B).card
  let Q := fun m j : ℕ => j < L / 4 + ((6 * m - j).primeFactors.filter fun p => p ≤ B).card
  let lo := A.filter fun m => ∃ j ∈ I, P m j
  let hi := A.filter fun m => ∃ j ∈ J, Q m j
  let bad := A.filter fun m => ∃ j ≤ 3 * L, 2 * L < j ∧ Q m j
  have hlo : 4 * lo.card ≤ A.card :=
    (Nat.mul_le_mul_left 4 (first_moment A I P)).trans (h₁ k (le_max_left _ _ |>.trans hk))
  have hhi : 4 * hi.card ≤ A.card := by
    apply Nat.le_of_mul_le_mul_left (c := 2 ^ (9 * L / 4 + 2)) _ (by positivity)
    rw [Nat.mul_left_comm]
    exact (Nat.mul_le_mul_left 4 (divisor_moment A L B)).trans
      (h₂ k (le_max_right _ _ |>.trans hk))
  have hsub : bad ⊆ lo ∪ hi := by
    intro m hm
    obtain ⟨ha, j, hj, hl, h⟩ := Finset.mem_filter.mp hm
    apply Finset.mem_union.mpr
    rcases le_or_gt j (5 * L / 2) with ht | ht
    · refine .inl (Finset.mem_filter.mpr ⟨ha, j, Finset.mem_Icc.mpr ⟨hl, ht⟩, ?_⟩)
      unfold P
      rw [Nat.add_assoc]
      exact h.trans_le (Nat.add_le_add_left (pin_6 (by omega)) _)
    · exact .inr (Finset.mem_filter.mpr ⟨ha, j, Finset.mem_Icc.mpr ⟨ht, hj⟩, h⟩)
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le lo hi)
  change 2 * bad.card ≤ A.card
  omega

end OMA.R_Erdos413_erdos_413_parts_i_R2_H1_R1_H2_R1
