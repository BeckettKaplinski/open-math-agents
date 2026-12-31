import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1

-- Higher-genus h = 1 Zieve conjecture (Sub 4, 4 <= W2, 4 <= V2) -- 4-Way Split Reduction
-- Credit: @pokemonlover1234
--
-- Losslessly splits H4.R1.H3.R1.H4 (a = {p, q, 3, 1^sA}, sA >= 2, 1 notin b, c.count 1 = 1,
-- 4 <= b.card, 5 <= c.card, 4 <= W2, 4 <= V2) into four disjoint subcases comparing the
-- second-smallest non-unit parts x1 of b and y1 of c (and isolating the bigW2 regime at x1 = y1 >= 4),
-- dropping the unused O2/BowTie exclusions so each child proof stays under the 16 GiB CI RAM cap:
-- - H1: x1 < y1 (D2 regime)
-- - H2: y1 < x1 (D2_W regime)
-- - H3: x1 = y1 outside D1_tge4_bigW2 (D0, D1_t2, D1_t3, D1_tge4_le, D1_tge4_lb2, D1_tge4_bigV2)
-- - H4: x1 = y1 = t >= 4 with t + 3 <= W2 <= 2*t + 1, V2 <= t + 1, 6 <= c.card, tail c <= t (D1_tge4_bigW2)

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1

open OMA.S_aist_zieve_conjecture_three_branch_points Equiv Multiset

def H1 : Prop :=
 ∀ d, 12 ≤ d → ∀ a b c : Multiset ℕ, let T : Multiset _ := {a, b, c};
 (∀ m ∈ T, Branch d m ∧ 3 ≤ (m.filter (2 ≤ ·)).card ∧ 2 ≤ (m.filter (3 ≤ ·)).card) →
 (a.filter (2 ≤ ·)).card = 3 → a.card + b.card + c.card = d →
 2 ∉ a → 3 ∈ a → a.count 3 = 1 →
 ¬((∀ x ∈ b, x ≤ 3) ∧ (∀ y ∈ c, y ≤ 3)) → ¬(∀ x ∈ a, x ≤ 6) →
 ¬((∃ W, ∀ x ∈ b, x = 1 ∨ x = W) ∨ (∃ V, ∀ y ∈ c, y = 1 ∨ y = V) ∨ (∃ W V, (∀ x ∈ b, x = 1 ∨ x = W ∨ x = W - 1) ∧ (∀ y ∈ c, y = 1 ∨ y = V ∨ y = V - 1))) →
 2 ≤ a.count 1 → 1 ∉ b → c.count 1 = 1 → 4 ≤ b.card → 5 ≤ c.card →
 (∀ W ∈ b, ∃ x ∈ b.erase W, 3 < x) → (∀ V ∈ c, ∃ y ∈ c.erase V, 3 < y) →
 (∃ t, 2 ≤ (b.filter (· ≤ t)).card ∧ (c.filter (fun y => 2 ≤ y ∧ y ≤ t)).card ≤ 1) →
 ∃ x y z : Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z

def H2 : Prop :=
 ∀ d, 12 ≤ d → ∀ a b c : Multiset ℕ, let T : Multiset _ := {a, b, c};
 (∀ m ∈ T, Branch d m ∧ 3 ≤ (m.filter (2 ≤ ·)).card ∧ 2 ≤ (m.filter (3 ≤ ·)).card) →
 (a.filter (2 ≤ ·)).card = 3 → a.card + b.card + c.card = d →
 2 ∉ a → 3 ∈ a → a.count 3 = 1 →
 ¬((∀ x ∈ b, x ≤ 3) ∧ (∀ y ∈ c, y ≤ 3)) → ¬(∀ x ∈ a, x ≤ 6) →
 ¬((∃ W, ∀ x ∈ b, x = 1 ∨ x = W) ∨ (∃ V, ∀ y ∈ c, y = 1 ∨ y = V) ∨ (∃ W V, (∀ x ∈ b, x = 1 ∨ x = W ∨ x = W - 1) ∧ (∀ y ∈ c, y = 1 ∨ y = V ∨ y = V - 1))) →
 2 ≤ a.count 1 → 1 ∉ b → c.count 1 = 1 → 4 ≤ b.card → 5 ≤ c.card →
 (∀ W ∈ b, ∃ x ∈ b.erase W, 3 < x) → (∀ V ∈ c, ∃ y ∈ c.erase V, 3 < y) →
 ¬(∃ t, 2 ≤ (b.filter (· ≤ t)).card ∧ (c.filter (fun y => 2 ≤ y ∧ y ≤ t)).card ≤ 1) → (∃ t, 2 ≤ (c.filter (fun y => 2 ≤ y ∧ y ≤ t)).card ∧ (b.filter (· ≤ t)).card ≤ 1) →
 ∃ x y z : Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z

def H3 : Prop :=
 ∀ d, 12 ≤ d → ∀ a b c : Multiset ℕ, let T : Multiset _ := {a, b, c};
 (∀ m ∈ T, Branch d m ∧ 3 ≤ (m.filter (2 ≤ ·)).card ∧ 2 ≤ (m.filter (3 ≤ ·)).card) →
 (a.filter (2 ≤ ·)).card = 3 → a.card + b.card + c.card = d →
 2 ∉ a → 3 ∈ a → a.count 3 = 1 →
 ¬((∀ x ∈ b, x ≤ 3) ∧ (∀ y ∈ c, y ≤ 3)) → ¬(∀ x ∈ a, x ≤ 6) →
 ¬((∃ W, ∀ x ∈ b, x = 1 ∨ x = W) ∨ (∃ V, ∀ y ∈ c, y = 1 ∨ y = V) ∨ (∃ W V, (∀ x ∈ b, x = 1 ∨ x = W ∨ x = W - 1) ∧ (∀ y ∈ c, y = 1 ∨ y = V ∨ y = V - 1))) →
 2 ≤ a.count 1 → 1 ∉ b → c.count 1 = 1 → 4 ≤ b.card → 5 ≤ c.card →
 (∀ W ∈ b, ∃ x ∈ b.erase W, 3 < x) → (∀ V ∈ c, ∃ y ∈ c.erase V, 3 < y) →
 ¬(∃ t, 2 ≤ (b.filter (· ≤ t)).card ∧ (c.filter (fun y => 2 ≤ y ∧ y ≤ t)).card ≤ 1) → ¬(∃ t, 2 ≤ (c.filter (fun y => 2 ≤ y ∧ y ≤ t)).card ∧ (b.filter (· ≤ t)).card ≤ 1) → ¬(∃ t, 4 ≤ t ∧ 2 ≤ (b.filter (· ≤ t)).card ∧ (b.filter (· < t)).card ≤ 1 ∧ 6 ≤ c.card ∧ (∃ W ∈ b, (∀ x ∈ b, x ≤ W) ∧ ∃ W' ∈ b.erase W, (∀ x ∈ b.erase W, x ≤ W') ∧ t + 3 ≤ W' ∧ W' ≤ 2 * t + 1) ∧ (∃ V ∈ c, (∀ y ∈ c, y ≤ V) ∧ ∃ V' ∈ c.erase V, (∀ y ∈ c.erase V, y ≤ V') ∧ V' ≤ t + 1 ∧ ∀ y ∈ (c.erase V).erase V', y ≤ t)) →
 ∃ x y z : Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z

def H4 : Prop :=
 ∀ d, 12 ≤ d → ∀ a b c : Multiset ℕ, let T : Multiset _ := {a, b, c};
 (∀ m ∈ T, Branch d m ∧ 3 ≤ (m.filter (2 ≤ ·)).card ∧ 2 ≤ (m.filter (3 ≤ ·)).card) →
 (a.filter (2 ≤ ·)).card = 3 → a.card + b.card + c.card = d →
 2 ∉ a → 3 ∈ a → a.count 3 = 1 →
 ¬((∀ x ∈ b, x ≤ 3) ∧ (∀ y ∈ c, y ≤ 3)) → ¬(∀ x ∈ a, x ≤ 6) →
 ¬((∃ W, ∀ x ∈ b, x = 1 ∨ x = W) ∨ (∃ V, ∀ y ∈ c, y = 1 ∨ y = V) ∨ (∃ W V, (∀ x ∈ b, x = 1 ∨ x = W ∨ x = W - 1) ∧ (∀ y ∈ c, y = 1 ∨ y = V ∨ y = V - 1))) →
 2 ≤ a.count 1 → 1 ∉ b → c.count 1 = 1 → 4 ≤ b.card → 5 ≤ c.card →
 (∀ W ∈ b, ∃ x ∈ b.erase W, 3 < x) → (∀ V ∈ c, ∃ y ∈ c.erase V, 3 < y) →
 ¬(∃ t, 2 ≤ (b.filter (· ≤ t)).card ∧ (c.filter (fun y => 2 ≤ y ∧ y ≤ t)).card ≤ 1) → ¬(∃ t, 2 ≤ (c.filter (fun y => 2 ≤ y ∧ y ≤ t)).card ∧ (b.filter (· ≤ t)).card ≤ 1) → (∃ t, 4 ≤ t ∧ 2 ≤ (b.filter (· ≤ t)).card ∧ (b.filter (· < t)).card ≤ 1 ∧ 6 ≤ c.card ∧ (∃ W ∈ b, (∀ x ∈ b, x ≤ W) ∧ ∃ W' ∈ b.erase W, (∀ x ∈ b.erase W, x ≤ W') ∧ t + 3 ≤ W' ∧ W' ≤ 2 * t + 1) ∧ (∃ V ∈ c, (∀ y ∈ c, y ≤ V) ∧ ∃ V' ∈ c.erase V, (∀ y ∈ c.erase V, y ≤ V') ∧ V' ≤ t + 1 ∧ ∀ y ∈ (c.erase V).erase V', y ≤ t)) →
 ∃ x y z : Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z

theorem main : H1 → H2 → H3 → H4 → OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.H4 := by
  intro h1 h2 h3 h4 d hd a b c
  dsimp only
  intro hall hr2 hcards _ho2 _hbt h2not h3in hc3 hnot3 hnot6 hnotsp ha2 hb1 hc1 hb4 hc5 hWge4 hVge4
  by_cases hlt : (∃ t, 2 ≤ (b.filter (· ≤ t)).card ∧ (c.filter (fun y => 2 ≤ y ∧ y ≤ t)).card ≤ 1)
  · exact h1 d hd a b c hall hr2 hcards h2not h3in hc3 hnot3 hnot6 hnotsp ha2 hb1 hc1 hb4 hc5 hWge4 hVge4 hlt
  · by_cases hgt : (∃ t, 2 ≤ (c.filter (fun y => 2 ≤ y ∧ y ≤ t)).card ∧ (b.filter (· ≤ t)).card ≤ 1)
    · exact h2 d hd a b c hall hr2 hcards h2not h3in hc3 hnot3 hnot6 hnotsp ha2 hb1 hc1 hb4 hc5 hWge4 hVge4 hlt hgt
    · by_cases hbig : (∃ t, 4 ≤ t ∧ 2 ≤ (b.filter (· ≤ t)).card ∧ (b.filter (· < t)).card ≤ 1 ∧ 6 ≤ c.card ∧ (∃ W ∈ b, (∀ x ∈ b, x ≤ W) ∧ ∃ W' ∈ b.erase W, (∀ x ∈ b.erase W, x ≤ W') ∧ t + 3 ≤ W' ∧ W' ≤ 2 * t + 1) ∧ (∃ V ∈ c, (∀ y ∈ c, y ≤ V) ∧ ∃ V' ∈ c.erase V, (∀ y ∈ c.erase V, y ≤ V') ∧ V' ≤ t + 1 ∧ ∀ y ∈ (c.erase V).erase V', y ≤ t))
      · exact h4 d hd a b c hall hr2 hcards h2not h3in hc3 hnot3 hnot6 hnotsp ha2 hb1 hc1 hb4 hc5 hWge4 hVge4 hlt hgt hbig
      · exact h3 d hd a b c hall hr2 hcards h2not h3in hc3 hnot3 hnot6 hnotsp ha2 hb1 hc1 hb4 hc5 hWge4 hVge4 hlt hgt hbig

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1
