import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1

-- Higher-genus h = 1 Zieve conjecture (Sub 4, 4 <= W2, V2 = 3) -- 4-Way Split Reduction
-- Credit: @pokemonlover1234
--
-- Losslessly splits H4.R1.H3.R1.H3 (a = {p, q, 3, 1^sA}, sA >= 2, 1 notin b, c.count 1 = 1,
-- 4 <= b.card, 5 <= c.card, 4 <= W2, V2 = 3) into four disjoint subcases by c.card, W1 + V1,
-- c.count 2, and (c.count 3 = 2 and all y in c <= 3), dropping the unused O2/BowTie exclusions
-- so each child proof stays comfortably under the 16 GiB 4-thread CI RAM cap:
-- - H1: c.card = 5 or W1 + V1 <= 8 (lc = 2 and small-top regimes)
-- - H2: 6 <= c.card, 9 <= W1 + V1, and c.count 2 <= 1 (y1 = 3 regime)
-- - H3: 6 <= c.card, 9 <= W1 + V1, 2 <= c.count 2, c.count 3 = 2, and all y in c <= 3 (V1 = 3, m3 = 0)
-- - H4: 6 <= c.card, 9 <= W1 + V1, 2 <= c.count 2, and not (c.count 3 = 2 and all y in c <= 3) (V1 >= 4 or m3 >= 1)

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1

open OMA.S_aist_zieve_conjecture_three_branch_points Equiv Multiset

def H1 : Prop :=
 ∀ d, 12 ≤ d → ∀ a b c : Multiset ℕ, let T : Multiset _ := {a, b, c};
 (∀ m ∈ T, Branch d m ∧ 3 ≤ (m.filter (2 ≤ ·)).card ∧ 2 ≤ (m.filter (3 ≤ ·)).card) →
 (a.filter (2 ≤ ·)).card = 3 → a.card + b.card + c.card = d →
 2 ∉ a → 3 ∈ a → a.count 3 = 1 →
 ¬((∀ x ∈ b, x ≤ 3) ∧ (∀ y ∈ c, y ≤ 3)) → ¬(∀ x ∈ a, x ≤ 6) →
 ¬((∃ W, ∀ x ∈ b, x = 1 ∨ x = W) ∨ (∃ V, ∀ y ∈ c, y = 1 ∨ y = V) ∨ (∃ W V, (∀ x ∈ b, x = 1 ∨ x = W ∨ x = W - 1) ∧ (∀ y ∈ c, y = 1 ∨ y = V ∨ y = V - 1))) →
 2 ≤ a.count 1 → 1 ∉ b → c.count 1 = 1 → 4 ≤ b.card → 5 ≤ c.card →
 (∀ W ∈ b, ∃ x ∈ b.erase W, 3 < x) → (∃ V ∈ c, ∀ y ∈ c.erase V, y ≤ 3) →
 (c.card = 5 ∨ ∃ W ∈ b, ∃ V ∈ c, (∀ x ∈ b, x ≤ W) ∧ (∀ y ∈ c, y ≤ V) ∧ W + V ≤ 8) →
 ∃ x y z : Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z

def H2 : Prop :=
 ∀ d, 12 ≤ d → ∀ a b c : Multiset ℕ, let T : Multiset _ := {a, b, c};
 (∀ m ∈ T, Branch d m ∧ 3 ≤ (m.filter (2 ≤ ·)).card ∧ 2 ≤ (m.filter (3 ≤ ·)).card) →
 (a.filter (2 ≤ ·)).card = 3 → a.card + b.card + c.card = d →
 2 ∉ a → 3 ∈ a → a.count 3 = 1 →
 ¬((∀ x ∈ b, x ≤ 3) ∧ (∀ y ∈ c, y ≤ 3)) → ¬(∀ x ∈ a, x ≤ 6) →
 ¬((∃ W, ∀ x ∈ b, x = 1 ∨ x = W) ∨ (∃ V, ∀ y ∈ c, y = 1 ∨ y = V) ∨ (∃ W V, (∀ x ∈ b, x = 1 ∨ x = W ∨ x = W - 1) ∧ (∀ y ∈ c, y = 1 ∨ y = V ∨ y = V - 1))) →
 2 ≤ a.count 1 → 1 ∉ b → c.count 1 = 1 → 4 ≤ b.card → 5 ≤ c.card →
 (∀ W ∈ b, ∃ x ∈ b.erase W, 3 < x) → (∃ V ∈ c, ∀ y ∈ c.erase V, y ≤ 3) →
 6 ≤ c.card → (∀ W ∈ b, ∀ V ∈ c, (∀ x ∈ b, x ≤ W) → (∀ y ∈ c, y ≤ V) → 9 ≤ W + V) → c.count 2 ≤ 1 →
 ∃ x y z : Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z

def H3 : Prop :=
 ∀ d, 12 ≤ d → ∀ a b c : Multiset ℕ, let T : Multiset _ := {a, b, c};
 (∀ m ∈ T, Branch d m ∧ 3 ≤ (m.filter (2 ≤ ·)).card ∧ 2 ≤ (m.filter (3 ≤ ·)).card) →
 (a.filter (2 ≤ ·)).card = 3 → a.card + b.card + c.card = d →
 2 ∉ a → 3 ∈ a → a.count 3 = 1 →
 ¬((∀ x ∈ b, x ≤ 3) ∧ (∀ y ∈ c, y ≤ 3)) → ¬(∀ x ∈ a, x ≤ 6) →
 ¬((∃ W, ∀ x ∈ b, x = 1 ∨ x = W) ∨ (∃ V, ∀ y ∈ c, y = 1 ∨ y = V) ∨ (∃ W V, (∀ x ∈ b, x = 1 ∨ x = W ∨ x = W - 1) ∧ (∀ y ∈ c, y = 1 ∨ y = V ∨ y = V - 1))) →
 2 ≤ a.count 1 → 1 ∉ b → c.count 1 = 1 → 4 ≤ b.card → 5 ≤ c.card →
 (∀ W ∈ b, ∃ x ∈ b.erase W, 3 < x) → (∃ V ∈ c, ∀ y ∈ c.erase V, y ≤ 3) →
 6 ≤ c.card → (∀ W ∈ b, ∀ V ∈ c, (∀ x ∈ b, x ≤ W) → (∀ y ∈ c, y ≤ V) → 9 ≤ W + V) → 2 ≤ c.count 2 → c.count 3 = 2 → (∀ y ∈ c, y ≤ 3) →
 ∃ x y z : Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z

def H4 : Prop :=
 ∀ d, 12 ≤ d → ∀ a b c : Multiset ℕ, let T : Multiset _ := {a, b, c};
 (∀ m ∈ T, Branch d m ∧ 3 ≤ (m.filter (2 ≤ ·)).card ∧ 2 ≤ (m.filter (3 ≤ ·)).card) →
 (a.filter (2 ≤ ·)).card = 3 → a.card + b.card + c.card = d →
 2 ∉ a → 3 ∈ a → a.count 3 = 1 →
 ¬((∀ x ∈ b, x ≤ 3) ∧ (∀ y ∈ c, y ≤ 3)) → ¬(∀ x ∈ a, x ≤ 6) →
 ¬((∃ W, ∀ x ∈ b, x = 1 ∨ x = W) ∨ (∃ V, ∀ y ∈ c, y = 1 ∨ y = V) ∨ (∃ W V, (∀ x ∈ b, x = 1 ∨ x = W ∨ x = W - 1) ∧ (∀ y ∈ c, y = 1 ∨ y = V ∨ y = V - 1))) →
 2 ≤ a.count 1 → 1 ∉ b → c.count 1 = 1 → 4 ≤ b.card → 5 ≤ c.card →
 (∀ W ∈ b, ∃ x ∈ b.erase W, 3 < x) → (∃ V ∈ c, ∀ y ∈ c.erase V, y ≤ 3) →
 6 ≤ c.card → (∀ W ∈ b, ∀ V ∈ c, (∀ x ∈ b, x ≤ W) → (∀ y ∈ c, y ≤ V) → 9 ≤ W + V) → 2 ≤ c.count 2 → ¬(c.count 3 = 2 ∧ ∀ y ∈ c, y ≤ 3) →
 ∃ x y z : Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z

theorem main : H1 → H2 → H3 → H4 → OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 d hd a b c
  dsimp only
  intro hall hr2 hcards _ho2 _hbt h2not h3in hc3 hnot3 hnot6 hnotsp ha2 hb1 hc1 hb4 hc5 hWge4 hVle3
  by_cases h1c : c.card = 5 ∨ ∃ W ∈ b, ∃ V ∈ c, (∀ x ∈ b, x ≤ W) ∧ (∀ y ∈ c, y ≤ V) ∧ W + V ≤ 8
  · exact h1 d hd a b c hall hr2 hcards h2not h3in hc3 hnot3 hnot6 hnotsp ha2 hb1 hc1 hb4 hc5 hWge4 hVle3 h1c
  · have hc6 : 6 ≤ c.card := by
      have hne5 : c.card ≠ 5 := fun h => h1c (Or.inl h)
      omega
    have hWV9 : ∀ W ∈ b, ∀ V ∈ c, (∀ x ∈ b, x ≤ W) → (∀ y ∈ c, y ≤ V) → 9 ≤ W + V := by
      intro W hW V hV hWm hVm
      by_contra hlt
      exact h1c (Or.inr ⟨W, hW, V, hV, hWm, hVm, by omega⟩)
    by_cases hc2 : c.count 2 ≤ 1
    · exact h2 d hd a b c hall hr2 hcards h2not h3in hc3 hnot3 hnot6 hnotsp ha2 hb1 hc1 hb4 hc5 hWge4 hVle3 hc6 hWV9 hc2
    · have hc2_2 : 2 ≤ c.count 2 := by omega
      by_cases hc3_2 : c.count 3 = 2 ∧ ∀ y ∈ c, y ≤ 3
      · exact h3 d hd a b c hall hr2 hcards h2not h3in hc3 hnot3 hnot6 hnotsp ha2 hb1 hc1 hb4 hc5 hWge4 hVle3 hc6 hWV9 hc2_2 hc3_2.1 hc3_2.2
      · exact h4 d hd a b c hall hr2 hcards h2not h3in hc3 hnot3 hnot6 hnotsp ha2 hb1 hc1 hb4 hc5 hWge4 hVle3 hc6 hWV9 hc2_2 hc3_2

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1
