import OMAStatements.S_oeis_a377335

-- Credit: @planet-poler-egion, with Codex (GPT-6.3 Astra Persistent Standard).
-- Sequence and conjecture by Pontus von Brömssen, OEIS A377335.
-- Formal statement by Sudharsan Rajendiran.
-- Background: @stjordanis (R1, #308185) on orbit sizes and @aniket-yamle
-- (board #1400972) on the obstruction to fixed off-diagonal cores.

/-!
# A binomial transform for symmetric polycubes

H1 is an exact, finite census. A chamber point x ≤ y ≤ z represents the
signed coordinate permutations of an absolute radius triple. The weights
1, 3, 6 are the orbit sizes divided by eight. Remove a diagonal point
only if it has one neighbor. Keep all two-neighbor diagonal points, even
those needed to connect different branches. The resulting remainder C
can be completed by subsets of its fan of p free diagonal sites.

H2 and H3 are integer sign questions with no reference to the original
geometric count. At weight b we use j = b - price C leaves. The change in
the binomial coefficient is choose(p,j) * (p-2*j-1) / (j+1). This division
is exact. A remainder coming into range with all walls touched contributes
one new shape. A remainder missing a wall at zero leaves needs a correction
of one at its first transition. The sign questions are necessary as well
as sufficient given H1, so a counterexample to either test also transfers.

The repeated local bindings keep the statements of the steps self-contained.
-/

open Finset OMA.S_oeis_a377335
namespace OMA.R_oeis_a377335_R2

/-- The full binomial census, including the zero-leaf wall test. -/
def H1 : Prop :=
  let V := Fin 3 → ℤ
  let S := Finset V
  let edge := fun x y : V => |x 0-y 0| + |x 1-y 1| + |x 2-y 2| = 1
  let price := fun C : S => ∑ x ∈ C,
    if x 0 = x 2 then (1 : ℕ) else if x 0 = x 1 ∨ x 1 = x 2 then 3 else 6
  let walls := fun C : S => (∃ x ∈ C, x 0 = 0) ∧
    (∃ x ∈ C, x 0 = x 1) ∧ (∃ x ∈ C, x 1 = x 2)
  let fan := fun C : S => (C.image fun x => (fun _ : Fin 3 => x 1)).filter fun d =>
    (d 0 = d 1 ∧ d 1 = d 2) ∧ ∃ x ∈ C, edge x d ∧ ∀ y ∈ C, edge y d → y = x
  let pool := fun m : ℕ =>
    let r := range ((3*m-3)/7 + 1)
    let triples : S := (r ×ˢ r ×ˢ r).image
      fun v => ![(v.1 : ℤ), (v.2.1 : ℤ), (v.2.2 : ℤ)]
    let support : S := triples.filter fun x => 0 ≤ x 0 ∧ x 0 ≤ x 1 ∧ x 1 ≤ x 2
    support.powerset.filter fun C : S =>
      (∀ x ∈ C, 0 ≤ x 0 ∧ x 0 ≤ x 1 ∧ x 1 ≤ x 2) ∧
      (C.Nonempty ∧ ∀ A ∈ C.powerset, A.Nonempty →
        A = C ∨ ∃ x ∈ A, ∃ y ∈ C, y ∉ A ∧ |x 0-y 0| + |x 1-y 1| + |x 2-y 2| = 1) ∧
      (∃ x ∈ C, x 0 = 0) ∧ Disjoint C (fan C)
  ∀ n m : ℕ, n ≤ m → a n = ∑ C ∈ pool m,
    if price C ≤ n ∧ (price C < n ∨ walls C)
    then (fan C).card.choose (n-price C) else 0

/-- The sign on the drop residue. -/
def H2 : Prop :=
  let V := Fin 3 → ℤ
  let S := Finset V
  let edge := fun x y : V => |x 0-y 0| + |x 1-y 1| + |x 2-y 2| = 1
  let price := fun C : S => ∑ x ∈ C,
    if x 0 = x 2 then (1 : ℕ) else if x 0 = x 1 ∨ x 1 = x 2 then 3 else 6
  let walls := fun C : S => (∃ x ∈ C, x 0 = 0) ∧
    (∃ x ∈ C, x 0 = x 1) ∧ (∃ x ∈ C, x 1 = x 2)
  let fan := fun C : S => (C.image fun x => (fun _ : Fin 3 => x 1)).filter fun d =>
    (d 0 = d 1 ∧ d 1 = d 2) ∧ ∃ x ∈ C, edge x d ∧ ∀ y ∈ C, edge y d → y = x
  let pool := fun m : ℕ =>
    let r := range ((3*m-3)/7 + 1)
    let triples : S := (r ×ˢ r ×ˢ r).image
      fun v => ![(v.1 : ℤ), (v.2.1 : ℤ), (v.2.2 : ℤ)]
    let support : S := triples.filter fun x => 0 ≤ x 0 ∧ x 0 ≤ x 1 ∧ x 1 ≤ x 2
    support.powerset.filter fun C : S =>
      (∀ x ∈ C, 0 ≤ x 0 ∧ x 0 ≤ x 1 ∧ x 1 ≤ x 2) ∧
      (C.Nonempty ∧ ∀ A ∈ C.powerset, A.Nonempty →
        A = C ∨ ∃ x ∈ A, ∃ y ∈ C, y ∉ A ∧ |x 0-y 0| + |x 1-y 1| + |x 2-y 2| = 1) ∧
      (∃ x ∈ C, x 0 = 0) ∧ Disjoint C (fan C)
  let slope := fun p j : ℕ =>
    ((p.choose j : ℤ) * ((p : ℤ) - 2 * (j : ℤ) - 1)) / ((j : ℤ) + 1)
  let balance := fun b : ℕ => ∑ C ∈ pool (b+1),
    ((if price C = b+1 ∧ walls C then (1 : ℤ) else 0) +
    (if price C ≤ b then slope (fan C).card (b-price C) else 0) +
    (if price C = b ∧ ¬walls C then 1 else 0))
  ∀ k : ℕ, balance (3*k+1) < 0

/-- The two other signs. -/
def H3 : Prop :=
  let V := Fin 3 → ℤ
  let S := Finset V
  let edge := fun x y : V => |x 0-y 0| + |x 1-y 1| + |x 2-y 2| = 1
  let price := fun C : S => ∑ x ∈ C,
    if x 0 = x 2 then (1 : ℕ) else if x 0 = x 1 ∨ x 1 = x 2 then 3 else 6
  let walls := fun C : S => (∃ x ∈ C, x 0 = 0) ∧
    (∃ x ∈ C, x 0 = x 1) ∧ (∃ x ∈ C, x 1 = x 2)
  let fan := fun C : S => (C.image fun x => (fun _ : Fin 3 => x 1)).filter fun d =>
    (d 0 = d 1 ∧ d 1 = d 2) ∧ ∃ x ∈ C, edge x d ∧ ∀ y ∈ C, edge y d → y = x
  let pool := fun m : ℕ =>
    let r := range ((3*m-3)/7 + 1)
    let triples : S := (r ×ˢ r ×ˢ r).image
      fun v => ![(v.1 : ℤ), (v.2.1 : ℤ), (v.2.2 : ℤ)]
    let support : S := triples.filter fun x => 0 ≤ x 0 ∧ x 0 ≤ x 1 ∧ x 1 ≤ x 2
    support.powerset.filter fun C : S =>
      (∀ x ∈ C, 0 ≤ x 0 ∧ x 0 ≤ x 1 ∧ x 1 ≤ x 2) ∧
      (C.Nonempty ∧ ∀ A ∈ C.powerset, A.Nonempty →
        A = C ∨ ∃ x ∈ A, ∃ y ∈ C, y ∉ A ∧ |x 0-y 0| + |x 1-y 1| + |x 2-y 2| = 1) ∧
      (∃ x ∈ C, x 0 = 0) ∧ Disjoint C (fan C)
  let slope := fun p j : ℕ =>
    ((p.choose j : ℤ) * ((p : ℤ) - 2 * (j : ℤ) - 1)) / ((j : ℤ) + 1)
  let balance := fun b : ℕ => ∑ C ∈ pool (b+1),
    ((if price C = b+1 ∧ walls C then (1 : ℤ) else 0) +
    (if price C ≤ b then slope (fan C).card (b-price C) else 0) +
    (if price C = b ∧ ¬walls C then 1 else 0))
  ∀ k : ℕ, 0 ≤ balance (3*k+2) ∧ 0 ≤ balance (3*k+3)

theorem slope_identity (p j : ℕ) :
    ((p.choose (j+1) : ℤ) - (p.choose j : ℤ)) * ((j : ℤ)+1) =
      (p.choose j : ℤ) * ((p : ℤ) - 2*(j : ℤ) - 1) := by
  by_cases h : j ≤ p
  · have he := congrArg (fun x : ℕ => (x : ℤ)) (Nat.choose_succ_right_eq p j)
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub h] at he
    linear_combination he
  · rw [Nat.choose_eq_zero_of_lt (show p < j by omega),
      Nat.choose_eq_zero_of_lt (show p < j+1 by omega)]
    simp

theorem slope_eq (p j : ℕ) :
    ((p.choose j : ℤ) * ((p : ℤ) - 2*j - 1)) / ((j : ℤ) + 1) = (p.choose (j+1) : ℤ) - (p.choose j : ℤ) := by
  rw [← slope_identity]
  exact Int.mul_ediv_cancel _ (by omega)

theorem increment_eq (n p b : ℕ) (W : Prop) [Decidable W] :
    let slope := fun j : ℕ =>
      ((p.choose j : ℤ) * ((p : ℤ) - 2*j - 1)) / ((j : ℤ) + 1)
    let term := fun k : ℕ => if n ≤ k ∧ (n < k ∨ W) then p.choose (k-n) else 0
    (if n = b+1 ∧ W then (1 : ℤ) else 0) +
      (if n ≤ b then slope (b-n) else 0) + (if n = b ∧ ¬W then 1 else 0) =
        (term (b+1) : ℤ) - (term b : ℤ) := by
  dsimp only
  rcases lt_trichotomy (n) b with h|h|h
  · have hl : n < b+1 := by omega
    simp only [if_neg (show ¬(n = b + 1 ∧ W) by omega),
      if_pos h.le,if_neg (show ¬(n = b ∧ ¬W) by omega),
      if_pos (show n ≤ b+1 ∧ (n < b+1 ∨ W) from ⟨hl.le,Or.inl hl⟩),
      if_pos (show n ≤ b ∧ (n < b ∨ W) from ⟨h.le,Or.inl h⟩),
      slope_eq, show b+1-n = b-n+1 by omega]
    omega
  · by_cases hw : W <;> simp [h,hw]
  · rcases eq_or_ne (n) (b+1) with he|he
    · by_cases hw : W <;> simp [he,hw]
    · have hh : ¬n ≤ b+1 := by omega
      simp [h.ne',he,hh,not_le.mpr h]

theorem signs (h : H1) (m : ℕ) :
  let V := Fin 3 → ℤ
  let S := Finset V
  let edge := fun x y : V => |x 0-y 0| + |x 1-y 1| + |x 2-y 2| = 1
  let price := fun C : S => ∑ x ∈ C,
    if x 0 = x 2 then (1 : ℕ) else if x 0 = x 1 ∨ x 1 = x 2 then 3 else 6
  let walls := fun C : S => (∃ x ∈ C, x 0 = 0) ∧
    (∃ x ∈ C, x 0 = x 1) ∧ (∃ x ∈ C, x 1 = x 2)
  let fan := fun C : S => (C.image fun x => (fun _ : Fin 3 => x 1)).filter fun d =>
    (d 0 = d 1 ∧ d 1 = d 2) ∧ ∃ x ∈ C, edge x d ∧ ∀ y ∈ C, edge y d → y = x
  let pool := fun m : ℕ =>
    let r := range ((3*m-3)/7 + 1)
    let triples : S := (r ×ˢ r ×ˢ r).image
      fun v => ![(v.1 : ℤ), (v.2.1 : ℤ), (v.2.2 : ℤ)]
    let support : S := triples.filter fun x => 0 ≤ x 0 ∧ x 0 ≤ x 1 ∧ x 1 ≤ x 2
    support.powerset.filter fun C : S =>
      (∀ x ∈ C, 0 ≤ x 0 ∧ x 0 ≤ x 1 ∧ x 1 ≤ x 2) ∧
      (C.Nonempty ∧ ∀ A ∈ C.powerset, A.Nonempty →
        A = C ∨ ∃ x ∈ A, ∃ y ∈ C, y ∉ A ∧ |x 0-y 0| + |x 1-y 1| + |x 2-y 2| = 1) ∧
      (∃ x ∈ C, x 0 = 0) ∧ Disjoint C (fan C)
  let slope := fun p j : ℕ =>
    ((p.choose j : ℤ) * ((p : ℤ) - 2 * (j : ℤ) - 1)) / ((j : ℤ) + 1)
  let balance := fun b : ℕ => ∑ C ∈ pool (b+1),
    ((if price C = b+1 ∧ walls C then (1 : ℤ) else 0) +
    (if price C ≤ b then slope (fan C).card (b-price C) else 0) +
    (if price C = b ∧ ¬walls C then 1 else 0))
  balance m = (a (m+1) : ℤ) - (a m : ℤ) := by
  rw [h (m+1) (m+1) le_rfl,h m (m+1) (by omega),Nat.cast_sum,Nat.cast_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro C hc
  exact increment_eq _ _ _ _

theorem dec_of_neg {x y : ℕ} {d : ℤ} (h : d = (y : ℤ) - x) (hd : d < 0) : y < x := by
  omega

theorem inc_of_nonneg {x y : ℕ} {d : ℤ} (h : d = (y : ℤ) - x)
    (hd : 0 ≤ d) : x ≤ y := by
  omega

theorem necessary_tests (h : H1) (hp : type_of% @OMA.S_oeis_a377335.main) : H2 ∧ H3 := by
  constructor
  · intro k
    have e := signs h (3*k+1)
    have hd := (hp (3*k+2) (by omega)).mpr (by omega)
    rw [show 3*k+2-1 = 3*k+1 by omega] at hd
    exact lt_of_not_ge (fun hn => (not_le_of_gt hd) (inc_of_nonneg e hn))
  · intro k
    constructor
    · apply le_of_not_gt
      intro ht
      have hn := dec_of_neg (signs h (3*k+2)) ht
      have he := (hp (3*k+3) (by omega)).mp (by
        rw [show 3*k+3-1 = 3*k+2 by omega]
        exact hn)
      omega
    · apply le_of_not_gt
      intro ht
      have hn := dec_of_neg (signs h (3*k+3)) ht
      have he := (hp (3*k+4) (by omega)).mp (by
        rw [show 3*k+4-1 = 3*k+3 by omega]
        exact hn)
      omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a377335.main := by
  intro h h₂ h₃ n hn
  constructor
  · intro hlt
    by_contra hmod
    rcases (show (∃ k : ℕ, n = 3*k+3) ∨ (∃ k : ℕ, n = 3*k+4) by
      rcases (show n%3 = 0 ∨ n%3 = 1 by omega) with h0|h0
      · exact Or.inl ⟨n/3-1,by omega⟩
      · exact Or.inr ⟨n/3-1,by omega⟩) with ⟨k,rfl⟩|⟨k,rfl⟩
    · rw [show 3*k+3-1 = 3*k+2 by omega] at hlt
      exact (not_lt_of_ge (inc_of_nonneg (signs h (3*k+2)) (h₃ k).1)) hlt
    · rw [show 3*k+4-1 = 3*k+3 by omega] at hlt
      exact (not_lt_of_ge (inc_of_nonneg (signs h (3*k+3)) (h₃ k).2)) hlt
  · intro hmod
    obtain ⟨k,rfl⟩ : ∃ k : ℕ, n = 3*k+2 := ⟨n/3,by omega⟩
    rw [show 3*k+2-1 = 3*k+1 by omega]
    exact dec_of_neg (signs h (3*k+1)) (h₂ k)

end OMA.R_oeis_a377335_R2
