import OMAReductions.R_Erdos413_erdos_413_parts_i_R2

/-
Split the middle range at 6L. The lower estimate counts pairs after removing
at most L large prime factors. The upper estimate charges a whole divisor
moment to each exceptional candidate. Neither estimate needs a lower bound
on the size of the candidate set for the reduction.
-/

namespace OMA.R_Erdos413_erdos_413_parts_i_R2_H2_R1

open ArithmeticFunction
open scoped omega

def H1 : Prop :=
  ∃ K₁ : ℕ, ∀ k ≥ K₁,
    let L := Nat.log 2 k + 1
    let B := 2 ^ ((k + 1) / (L + 1) + 1)
    let A := (Finset.Icc ((2 ^ k + 5) / 6) (2 ^ (k + 1) / 6)).filter fun m : ℕ =>
      (6 * m - 1).Prime ∧ (3 * m - 1).Prime ∧ ω (2 * m - 1) ≤ 2 ∧
        ∀ j ≤ 3 * L, 4 ≤ j → ω (6 * m - j) ≤ j
    4 * (∑ m ∈ A, ((Finset.Icc (3 * L + 1) (6 * L)).filter fun j =>
      j < L + ((6 * m - j).primeFactors.filter fun p => p ≤ B).card).card) ≤ A.card

def H2 : Prop :=
  ∃ K₂ : ℕ, ∀ k ≥ K₂,
    let L := Nat.log 2 k + 1
    let A := (Finset.Icc ((2 ^ k + 5) / 6) (2 ^ (k + 1) / 6)).filter fun m : ℕ =>
      (6 * m - 1).Prime ∧ (3 * m - 1).Prime ∧ ω (2 * m - 1) ≤ 2 ∧
        ∀ j ≤ 3 * L, 4 ≤ j → ω (6 * m - j) ≤ j
    4 * (∑ m ∈ A, ∑ j ∈ Finset.Ico (6 * L + 1) (4 * L ^ 2),
      (6 * m - j).divisors.card) ≤ 2 ^ (6 * L + 2) * A.card

section

private theorem omega_card (u : ℕ) : ω u = u.primeFactors.card := by
  rw [cardDistinctFactors_apply, Nat.primeFactors, List.card_toFinset]

private theorem rough_omega_le (k L u : ℕ) (hu : u ≤ 2 ^ (k + 1)) :
    ω u ≤ L + (u.primeFactors.filter fun p => p ≤ 2 ^ ((k + 1) / (L + 1) + 1)).card := by
  rcases Nat.eq_zero_or_pos u with rfl | hpos
  · simp
  let B := 2 ^ ((k + 1) / (L + 1) + 1)
  let S := u.primeFactors.filter fun p => ¬ p ≤ B
  have hB : 2 ^ (k + 1) < B ^ (L + 1) := by
    unfold B
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by decide)
      ((Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self _))
  have hprod : B ^ S.card ≤ u := by
    calc
      B ^ S.card = ∏ _p ∈ S, B := (Finset.prod_const _).symm
      _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        fun p hp => (lt_of_not_ge (Finset.mem_filter.mp hp).2).le
      _ ≤ u := Nat.le_of_dvd hpos ((Finset.prod_dvd_prod_of_subset S u.primeFactors
        (fun p => p) (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd u))
  have hS : S.card ≤ L := by
    by_contra! h
    exact (hB.trans_le (Nat.pow_le_pow_right (by unfold B; positivity) h)).not_ge
      (hprod.trans hu)
  have hpart : (u.primeFactors.filter fun p => p ≤ B).card + S.card = u.primeFactors.card :=
    Finset.card_filter_add_card_filter_not _
  rw [omega_card, ← hpart, Nat.add_comm]
  exact Nat.add_le_add_right hS _

private theorem two_pow_omega_le_card_divisors (u : ℕ) (hu : u ≠ 0) :
    2 ^ ω u ≤ u.divisors.card := by
  rw [Nat.card_divisors hu, omega_card, ← Finset.prod_const]
  refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => ?_
  obtain ⟨hp', hd, _⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.succ_le_succ (hp'.factorization_pos_of_dvd hu hd)

private theorem charge (A : Finset ℕ) (P : ℕ → Prop) [DecidablePred P]
    (f : ℕ → ℕ) (c : ℕ) (h : ∀ m, P m → c ≤ f m) :
    c * (A.filter P).card ≤ ∑ m ∈ A, f m := by
  calc
    c * (A.filter P).card = ∑ _m ∈ A.filter P, c := by
      rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ ∑ m ∈ A.filter P, f m :=
      Finset.sum_le_sum fun m hm => h m (Finset.mem_filter.mp hm).2
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

private theorem first_moment (A J : Finset ℕ) (P : ℕ → ℕ → Prop)
    [∀ m, DecidablePred (P m)] :
    (A.filter fun m => ∃ j ∈ J, P m j).card ≤ ∑ m ∈ A, (J.filter (P m)).card := by
  simpa only [one_mul] using charge A (fun m => ∃ j ∈ J, P m j)
    (fun m => (J.filter (P m)).card) 1 (by
      rintro m ⟨j, hj, h⟩
      exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, h⟩⟩)

private theorem divisor_moment (A : Finset ℕ) (L : ℕ) :
    let J := Finset.Ico (6 * L + 1) (4 * L ^ 2)
    2 ^ (6 * L + 2) * (A.filter fun m => ∃ j ∈ J, j < ω (6 * m - j)).card ≤
      ∑ m ∈ A, ∑ j ∈ J, (6 * m - j).divisors.card := by
  intro J
  apply charge
  rintro m ⟨j, hj, h⟩
  have hn : 6 * m - j ≠ 0 := by
    intro hz
    simp [hz] at h
  have hj' := (Finset.mem_Ico.mp hj).1
  calc
    2 ^ (6 * L + 2) ≤ 2 ^ ω (6 * m - j) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ (6 * m - j).divisors.card := two_pow_omega_le_card_divisors _ hn
    _ ≤ _ := Finset.single_le_sum (f := fun i => (6 * m - i).divisors.card)
      (fun _ _ => Nat.zero_le _) hj

end

theorem main : H1 → H2 → OMA.R_Erdos413_erdos_413_parts_i_R2.H2 := by
  rintro ⟨K₁, h₁⟩ ⟨K₂, h₂⟩
  refine ⟨max K₁ K₂, ?_⟩
  intro k hk
  let L := Nat.log 2 k + 1
  let B := 2 ^ ((k + 1) / (L + 1) + 1)
  let A := (Finset.Icc ((2 ^ k + 5) / 6) (2 ^ (k + 1) / 6)).filter fun m : ℕ =>
    (6 * m - 1).Prime ∧ (3 * m - 1).Prime ∧ ω (2 * m - 1) ≤ 2 ∧
      ∀ j ≤ 3 * L, 4 ≤ j → ω (6 * m - j) ≤ j
  let I := Finset.Icc (3 * L + 1) (6 * L)
  let J := Finset.Ico (6 * L + 1) (4 * L ^ 2)
  let P := fun m j : ℕ => j < L + ((6 * m - j).primeFactors.filter fun p => p ≤ B).card
  let lo := A.filter fun m => ∃ j ∈ I, P m j
  let hi := A.filter fun m => ∃ j ∈ J, j < ω (6 * m - j)
  let bad := A.filter fun m => ∃ j < 4 * L ^ 2, 3 * L < j ∧ j < ω (6 * m - j)
  have hlo : 4 * lo.card ≤ A.card :=
    (Nat.mul_le_mul_left 4 (first_moment A I P)).trans (h₁ k (le_max_left _ _ |>.trans hk))
  have hhi : 4 * hi.card ≤ A.card := by
    apply Nat.le_of_mul_le_mul_left (c := 2 ^ (6 * L + 2)) _ (by positivity)
    rw [Nat.mul_left_comm]
    exact (Nat.mul_le_mul_left 4 (divisor_moment A L)).trans
      (h₂ k (le_max_right _ _ |>.trans hk))
  have hsub : bad ⊆ lo ∪ hi := by
    intro m hm
    obtain ⟨ha, j, hj, hl, hw⟩ := Finset.mem_filter.mp hm
    apply Finset.mem_union.mpr
    by_cases h : j ≤ 6 * L
    · have hm' := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2
      have hb : 6 * m - j ≤ 2 ^ (k + 1) := by
        have := (Nat.le_div_iff_mul_le (by decide : 0 < 6)).mp hm'
        omega
      exact Or.inl (Finset.mem_filter.mpr ⟨ha, j, Finset.mem_Icc.mpr ⟨hl, h⟩,
        hw.trans_le (rough_omega_le k L _ hb)⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨ha, j, Finset.mem_Ico.mpr
        ⟨lt_of_not_ge h, hj⟩, hw⟩)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le lo hi)
  change 2 * bad.card ≤ A.card
  omega

end OMA.R_Erdos413_erdos_413_parts_i_R2_H2_R1
