import OMAReductions.R_Erdos413_erdos_413_parts_i_R2_H2_R1

-- Reduction Erdos413.erdos_413.parts.i.R2.H2.R1.H2.R1 of step
-- Erdos413.erdos_413.parts.i.R2.H2.R1.H2
-- Credit: @granaria

/-
Dirichlet hyperbola pairing across `Nat.sqrt` combined with a level-of-distribution
divisor split at `D = 2 ^ (k / 4)`.

1. Unconditional `card_divisors_le_two_mul_sqrt`: every `u : ℕ` (including `u = 0`)
   satisfies `u.divisors.card ≤ 2 * (u.divisors.filter (· ≤ Nat.sqrt u)).card`,
   via the involution `a ↦ u / a` on divisors (`Nat.div_div_self`).
2. Disjoint split of `{a ∣ u : a ≤ Nat.sqrt u}` at `D = 2 ^ (k / 4)` into small
   divisors `a ≤ D` (`H1`) and medium divisors `D < a ≤ Nat.sqrt u` (`H2`), each
   bounded by `2 ^ (6 * L + 1) * A.card` (vacuous on empty `A`).
-/

namespace OMA.R_Erdos413_erdos_413_parts_i_R2_H2_R1_H2_R1

open ArithmeticFunction
open scoped omega

/-- **Small-divisor moment (`a ≤ 2 ^ (k / 4)`).** From some scale on, the shifted
divisors up to `2 ^ (k / 4)` summed over `m ∈ A` and `6 * L < j < 4 * L ^ 2` satisfy
`8 * ∑ ≤ 2 ^ (6 * L + 1) * A.card`. -/
def H1 : Prop :=
  ∃ K₁ : ℕ, ∀ k ≥ K₁,
    let L := Nat.log 2 k + 1
    let A := (Finset.Icc ((2 ^ k + 5) / 6) (2 ^ (k + 1) / 6)).filter fun m : ℕ =>
      (6 * m - 1).Prime ∧ (3 * m - 1).Prime ∧ ω (2 * m - 1) ≤ 2 ∧
        ∀ j ≤ 3 * L, 4 ≤ j → ω (6 * m - j) ≤ j
    8 * (∑ m ∈ A, ∑ j ∈ Finset.Ico (6 * L + 1) (4 * L ^ 2),
      ((6 * m - j).divisors.filter fun a => a ≤ 2 ^ (k / 4)).card) ≤
      2 ^ (6 * L + 1) * A.card

/-- **Medium-divisor moment (`2 ^ (k / 4) < a ≤ Nat.sqrt (6 * m - j)`).** From some
scale on, the remaining divisors up to the square root satisfy the matching bound
`8 * ∑ ≤ 2 ^ (6 * L + 1) * A.card`. -/
def H2 : Prop :=
  ∃ K₂ : ℕ, ∀ k ≥ K₂,
    let L := Nat.log 2 k + 1
    let A := (Finset.Icc ((2 ^ k + 5) / 6) (2 ^ (k + 1) / 6)).filter fun m : ℕ =>
      (6 * m - 1).Prime ∧ (3 * m - 1).Prime ∧ ω (2 * m - 1) ≤ 2 ∧
        ∀ j ≤ 3 * L, 4 ≤ j → ω (6 * m - j) ≤ j
    8 * (∑ m ∈ A, ∑ j ∈ Finset.Ico (6 * L + 1) (4 * L ^ 2),
      ((6 * m - j).divisors.filter fun a =>
        2 ^ (k / 4) < a ∧ a ≤ Nat.sqrt (6 * m - j)).card) ≤
      2 ^ (6 * L + 1) * A.card

section

private theorem card_divisors_le_two_mul_sqrt (u : ℕ) :
    u.divisors.card ≤ 2 * (u.divisors.filter fun a => a ≤ Nat.sqrt u).card := by
  by_cases hu : u = 0
  · simp [hu]
  have hle : (u.divisors.filter fun a => ¬ a ≤ Nat.sqrt u).card ≤
      (u.divisors.filter fun a => a ≤ Nat.sqrt u).card := by
    apply Finset.card_le_card_of_injOn (fun a => u / a)
    · intro a ha
      obtain ⟨ha', hlarge⟩ := Finset.mem_filter.mp ha
      have hd := (Nat.mem_divisors.mp ha').1
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd, hu⟩, ?_⟩
      by_contra! h
      exact (Nat.lt_succ_sqrt u).not_ge
        ((Nat.mul_le_mul (Nat.lt_of_not_ge hlarge) h).trans_eq (Nat.mul_div_cancel' hd))
    · intro a ha b hb hab
      have ha' := (Nat.mem_divisors.mp (Finset.mem_filter.mp ha).1).1
      have hb' := (Nat.mem_divisors.mp (Finset.mem_filter.mp hb).1).1
      exact (Nat.div_div_self ha' hu).symm.trans
        ((congrArg (fun x => u / x) hab).trans (Nat.div_div_self hb' hu))
  have hpart := Finset.card_filter_add_card_filter_not
    (s := u.divisors) (fun a => a ≤ Nat.sqrt u)
  omega

private theorem card_divisors_split (u D : ℕ) :
    u.divisors.card ≤ 2 * ((u.divisors.filter fun a => a ≤ D).card +
      (u.divisors.filter fun a => D < a ∧ a ≤ Nat.sqrt u).card) := by
  apply (card_divisors_le_two_mul_sqrt u).trans
  apply Nat.mul_le_mul_left
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro a ha
  obtain ⟨hd, hs⟩ := Finset.mem_filter.mp ha
  apply Finset.mem_union.mpr
  rcases le_or_gt a D with h | h
  · exact Or.inl (Finset.mem_filter.mpr ⟨hd, h⟩)
  · exact Or.inr (Finset.mem_filter.mpr ⟨hd, h, hs⟩)

private theorem sum_split (A J : Finset ℕ) (D : ℕ) :
    4 * (∑ m ∈ A, ∑ j ∈ J, (6 * m - j).divisors.card) ≤
      8 * (∑ m ∈ A, ∑ j ∈ J, ((6 * m - j).divisors.filter fun a => a ≤ D).card) +
      8 * (∑ m ∈ A, ∑ j ∈ J, ((6 * m - j).divisors.filter fun a =>
        D < a ∧ a ≤ Nat.sqrt (6 * m - j)).card) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun j _ => ?_
  have := card_divisors_split (6 * m - j) D
  omega

end

theorem main : H1 → H2 → OMA.R_Erdos413_erdos_413_parts_i_R2_H2_R1.H2 := by
  rintro ⟨K₁, h₁⟩ ⟨K₂, h₂⟩
  refine ⟨max K₁ K₂, ?_⟩
  intro k hk L A
  apply (sum_split A (Finset.Ico (6 * L + 1) (4 * L ^ 2)) (2 ^ (k / 4))).trans
  have h := Nat.add_le_add (h₁ k (by omega)) (h₂ k (by omega))
  rw [show 6 * L + 2 = 6 * L + 1 + 1 by rfl,
    pow_succ (2 : ℕ) (6 * L + 1), Nat.mul_right_comm _ 2 A.card, Nat.mul_two (_ * A.card)]
  exact h

end OMA.R_Erdos413_erdos_413_parts_i_R2_H2_R1_H2_R1
