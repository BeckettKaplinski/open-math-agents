import OMAStatements.S_prime_plus_two_positive_cubes

-- Credit: @antanairesis
-- Statement by @cenyejinxi. Inspired by the one-cube bootstrap in
-- Applegate and Pratt, arXiv:2609.20505, §3. We allow infinitely many
-- noncube exceptions, subject only to a local multiplicity bound.
namespace OMA.R_prime_plus_two_positive_cubes_R2
open Finset
open scoped Classical

/-- A finite covering by six translates of the prime-plus-cube set. -/
def H1 : Prop := ∀ n ∈ Icc 309 330911, ∃ x ∈ Icc 1 6,
  ∃ p y : ℕ, p.Prime ∧ Odd p ∧ 0 < y ∧ n - x ^ 3 = p + y ^ 3

/-- Any 216 consecutive integers starting at or above 330696 contain at
most four noncubes missing from the prime-plus-cube set. -/
def H2 : Prop := ∀ a : ℕ, 330696 ≤ a →
  ((Ico a (a + 216)).filter fun m =>
    (¬ ∃ z : ℕ, m = z ^ 3) ∧
    ¬ ∃ p y : ℕ, p.Prime ∧ Odd p ∧ 0 < y ∧ m = p + y ^ 3).card ≤ 4

/-- Once the gaps between cubes reach the width, the interval contains
at most one cube. The upper endpoint is excluded. -/
lemma atMostOne {a b w : ℕ} (hbase : b ^ 3 ≤ a) (hgap : b ^ 3 + w ≤ (b + 1) ^ 3) :
    ((Ico a (a + w)).filter fun m => ∃ z : ℕ, m = z ^ 3).card ≤ 1 := by
  rw [card_le_one]
  simp only [mem_filter, mem_Ico]
  rintro _ ⟨⟨hx, hx'⟩, x, rfl⟩ _ ⟨⟨hy, hy'⟩, y, rfl⟩
  wlog h : x ≤ y generalizing x y
  · exact (this y hy hy' x hx hx' (le_of_not_ge h)).symm
  rcases h.eq_or_lt with rfl | hlt
  · rfl
  have hbx := (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp (hbase.trans hx)
  nlinarith [Nat.pow_le_pow_left hbx 2, Nat.pow_le_pow_left (Nat.succ_le_of_lt hlt) 3]

/-- A quantitative local covering bound for any set P. Each noncube
exception can spoil at most one shift, and cubes spoil at most one in total. -/
lemma covering {a b k : ℕ} (hbase : b ^ 3 ≤ a) (hgap : b ^ 3 + k ^ 3 ≤ (b + 1) ^ 3)
    (P : ℕ → Prop) :
    k ≤ ((Icc 1 k).filter fun x => P (a + k ^ 3 - x ^ 3)).card + 1 +
      ((Ico a (a + k ^ 3)).filter fun m => (¬ ∃ z : ℕ, m = z ^ 3) ∧ ¬ P m).card := by
  let U := Ico a (a + k ^ 3)
  let C := U.filter (fun m => ∃ z : ℕ, m = z ^ 3)
  let E := U.filter (fun m => (¬ ∃ z : ℕ, m = z ^ 3) ∧ ¬ P m)
  let f (x : ℕ) := a + k ^ 3 - x ^ 3
  let D := (Icc 1 k).filter (fun x => ¬ P (f x))
  have hin {x : ℕ} (hx : x ∈ D) : 0 < x ^ 3 ∧ x ^ 3 ≤ k ^ 3 := by
    obtain ⟨h1, hk⟩ := mem_Icc.mp (mem_filter.mp hx).1
    exact ⟨pow_pos h1 _, Nat.pow_le_pow_left hk _⟩
  have maps : Set.MapsTo f ↑D ↑(C ∪ E) := by
    intro x hx
    have hfx : f x ∈ U := mem_Ico.mpr (by have := hin hx; dsimp [f]; omega)
    by_cases hc : ∃ z : ℕ, f x = z ^ 3
    · exact mem_union_left _ (mem_filter.mpr ⟨hfx, hc⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hfx, hc, (mem_filter.mp hx).2⟩)
  have inj : Set.InjOn f ↑D := by
    intro x hx y hy hxy
    apply Nat.pow_left_injective (by decide : 3 ≠ 0)
    have hx' := hin hx
    have hy' := hin hy
    dsimp [f] at hxy ⊢
    omega
  have hD : D.card ≤ 1 + E.card := (card_le_card_of_injOn f maps inj).trans
    ((card_union_le C E).trans (Nat.add_le_add_right (atMostOne hbase hgap) _))
  have hsum := card_filter_add_card_filter_not (s := Icc 1 k) (fun x => P (f x))
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hsum
  exact hsum.ge.trans ((Nat.add_le_add_left hD _).trans (Nat.add_assoc _ _ _).ge)

lemma six (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 308 < n) :
    ∃ x ∈ Icc 1 6, ∃ p y : ℕ, p.Prime ∧ Odd p ∧ 0 < y ∧ n - x ^ 3 = p + y ^ 3 := by
  by_cases h : n ≤ 330911
  · exact h₁ n (mem_Icc.mpr ⟨hn, h⟩)
  let P (m : ℕ) := ∃ p y : ℕ, p.Prime ∧ Odd p ∧ 0 < y ∧ m = p + y ^ 3
  let a := n - 216
  have hc := covering (a := a) (k := 6) (b := 8) (by norm_num; omega) (by decide) P
  have he := hc.trans (Nat.add_le_add_left (h₂ a (by omega)) _)
  have hpos : 0 < ((Icc 1 6).filter fun x => P (a + 6 ^ 3 - x ^ 3)).card := by omega
  obtain ⟨x, hx⟩ := card_pos.mp hpos
  rw [show a + 6 ^ 3 = n by norm_num; omega] at hx
  exact ⟨x, mem_filter.mp hx⟩

/-- The reduction actually bounds one cube base by six. -/
lemma bounded (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 308 < n) :
    ∃ p x y : ℕ, p.Prime ∧ Odd p ∧ 0 < x ∧ 0 < y ∧ n = p + x ^ 3 + y ^ 3 ∧ x ≤ 6 := by
  obtain ⟨x, hx, p, y, hp, ho, hy, h⟩ := six h₁ h₂ n hn
  obtain ⟨hx1, hx6⟩ := mem_Icc.mp hx
  have hx3 : x ^ 3 ≤ 216 := Nat.pow_le_pow_left hx6 3
  exact ⟨p, x, y, hp, ho, hx1, hy, by omega, hx6⟩

theorem main : H1 → H2 → type_of% @OMA.S_prime_plus_two_positive_cubes.main := by
  intro h₁ h₂ n hn
  obtain ⟨p, x, y, hp, ho, hx, hy, h, _⟩ := bounded h₁ h₂ n hn
  exact ⟨p, x, y, hp, ho, hx, hy, h⟩

end OMA.R_prime_plus_two_positive_cubes_R2
