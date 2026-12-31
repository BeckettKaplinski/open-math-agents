import OMAReductions.R_mo_327327_R3

-- Reduction mo-327327.R3.H1.R1 of step mo-327327.R3.H1
-- Credit: @qixingyiguan

namespace OMA.R_mo_327327_R3_H1_R1
open OMA.S_mo_327327

/-- A local compression problem. The maps need only respect conjugacy,
and may be chosen afresh at each scale. -/
def H1 : Prop :=
  ∃ (G : Type) (_ : Group G), Group.IsFinitelyPresented G ∧ Infinite G ∧
    ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤ ∧
      ∃ a : ℕ, ∀ n ≥ a, ∃ f g : G → G,
        (∀ x y, IsConj x y → IsConj (f x) (f y)) ∧
        (∀ x y, IsConj x y → IsConj (g x) (g y)) ∧
        ∀ x, wordLength S x ≤ 4*n →
          ∃ y, wordLength S y ≤ n ∧ (IsConj x (f y) ∨ IsConj x (g y))

/-- Finiteness of each fixed word ball. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] (S : Finset G), Subgroup.closure (S : Set G) = ⊤ →
    ∀ b : ℕ, ∃ U : Finset G, ∀ x, wordLength S x ≤ b → x ∈ U

theorem main : H1 → H2 → OMA.R_mo_327327_R3.H1 := by
  classical
  rintro ⟨G, inst, fp, inf, S, gen, a, compress⟩ finiteBall
  letI : Group G := inst
  refine ⟨G, inst, fp, inf, S, gen, ?_⟩
  obtain ⟨U, hu⟩ := finiteBall G S gen (a+1)
  have iter (j : ℕ) : ∃ T : Finset G, T.card ≤ 2^j * U.card ∧
      ∀ x, wordLength S x ≤ 4^j * (a+1) → ∃ t ∈ T, IsConj x t := by
    induction j with
    | zero =>
      simp only [pow_zero, one_mul]
      exact ⟨U, le_rfl, fun x hx => ⟨x, hu x hx, IsConj.refl _⟩⟩
    | succ j ih =>
      obtain ⟨T, size, cover⟩ := ih
      have large : a ≤ 4^j * (a+1) := by
        have hp : 0 < (4:ℕ)^j := by positivity
        nlinarith
      obtain ⟨f, g, hf, hg, step⟩ := compress _ large
      refine ⟨T.image f ∪ T.image g, ?_, ?_⟩
      · apply (Finset.card_union_le _ _).trans
        apply (Nat.add_le_add (Finset.card_image_le.trans size)
          (Finset.card_image_le.trans size)).trans
        rw [pow_succ]
        exact le_of_eq (by ring)
      · intro x hx
        rw [pow_succ', mul_assoc] at hx
        obtain ⟨y, hy, h⟩ := step x hx
        obtain ⟨t, ht, c⟩ := cover y hy
        rcases h with h | h
        · exact ⟨f t, Finset.mem_union.mpr (.inl (Finset.mem_image_of_mem f ht)),
            h.trans (hf y t c)⟩
        · exact ⟨g t, Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem g ht)),
            h.trans (hg y t c)⟩
  intro K
  let j := K * U.card
  obtain ⟨T, size, cover⟩ := iter j
  refine ⟨_, T, ?_, cover⟩
  have exp (k : ℕ) : k < 2^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ]; omega
  calc
    K * T.card ≤ K * (2^j * U.card) := Nat.mul_le_mul_left _ size
    _ = 2^j * j := by unfold j; ring
    _ < 2^j * 2^j := Nat.mul_lt_mul_of_pos_left (exp j) (by positivity)
    _ = 4^j := by rw [← mul_pow]; rfl
    _ ≤ 4^j * (a+1) := by rw [Nat.mul_succ]; omega

end OMA.R_mo_327327_R3_H1_R1
