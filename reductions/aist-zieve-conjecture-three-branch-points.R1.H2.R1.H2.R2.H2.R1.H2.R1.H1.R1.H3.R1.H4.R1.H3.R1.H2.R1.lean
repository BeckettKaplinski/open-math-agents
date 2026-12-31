import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1

-- Higher-genus h = 1 Zieve conjecture (Sub 4, W2 = 3) -- 4-Way V2 / a3 / W1 Reduction
-- Credit: @pokemonlover1234
--
-- Losslessly splits H4.R1.H3.R1.H2 (a = {p, q, 3, 1^sA}, sA >= 2, 1 notin b, c.count 1 = 1,
-- 4 <= b.card, 5 <= c.card, W2 = 3) into 4 disjoint subcases so every child proof stays
-- comfortably under the 16 GiB 4-thread CI RAM cap (~12.3-13.6 GiB each):
-- - H1: V2 = 3 and (b.filter (3 <= .)).card = 2 (a3 = 0)
-- - H2: V2 = 3 and 3 <= (b.filter (3 <= .)).card (1 <= a3)
-- - H3: 4 <= V2 and (W1 = 3 or W1 + V1 <= 8)
-- - H4: 4 <= V2 and (4 <= W1 and 9 <= W1 + V1)

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1

open OMA.S_aist_zieve_conjecture_three_branch_points Equiv Multiset

def H1 : Prop :=
 ∀ d, 12 ≤ d → ∀ a b c : Multiset ℕ, let T : Multiset _ := {a,b,c};
 (∀ m ∈ T, Branch d m ∧ 3 ≤ (m.filter (2 ≤ ·)).card ∧ 2 ≤ (m.filter (3 ≤ ·)).card) →
 (a.filter (2 ≤ ·)).card = 3 → a.card + b.card + c.card = d →
 ¬(∃ X Y Z : Multiset ℕ, {X,Y,Z} = T ∧ ∃ p ∈ X, 2 ≤ p ∧ ∃ W ∈ Y, 2 ≤ W ∧ ∃ s ≤ Y.count 1, ∃ h1 ≤ 1, ∃ c2 ≤ Z, 1 ≤ c2.card ∧ c2.card < Z.card ∧
  let f2 := Y.card-1-s+c2.card+2*(1-h1); let sb := d-W-s;
  f2 < p ∧ sb+1 ≤ c2.sum ∧ c2.sum+1 ≤ sb+W ∧ f2 ≤ c2.sum ∧ c2.sum ≤ f2+X.count 1 ∧
  (h1=0 ∨ s < Y.count 1 ∨ c2.sum = sb+1 ∨ 1 ∈ c2) ∧ (h1=1 ∨ p = f2+1 ∨ c2.sum < f2+X.count 1 ∨ 1 ∈ Z-c2)) →
 ¬(∃ A B C B1 : Multiset ℕ, {A,B,C} = T ∧ B1 ≤ B ∧ 1 ≤ B1.card ∧ B1.card < B.card ∧
  ∃ e1 ≤ 1, ∃ e2 ≤ 1, ∃ s ≤ A.count 1, ∃ t ≤ C.count 1, ∃ f1 ≥ 2, ∃ g2 ≥ 2,
  f1+1+e1+s = B1.sum ∧ g2+1+e2+t = d-B1.sum ∧ B1.card+C.card = f1+1+e2+t ∧
  ∃ b1 b2 k1 k2, 1+e2 ≤ b1 ∧ 2 ≤ b2 ∧ 1+e1 ≤ k1 ∧ 2 ≤ k2 ∧
  let sub (X : Multiset ℕ) f x y e r := (if e=0 then ({f+x,y+1} : Multiset ℕ) else {f,x+1,y+1}) + replicate r 1 ≤ X;
  let ok (M : Multiset ℕ) f x y e r := M.card=1 ∨ (1 ∈ M ∨ 0 < r ∨ e=0 ∧ x=1) ∧
   if e=0 then 3 ≤ f ∧ ∃ w ∈ M, 2 ≤ w ∧ 5 ≤ w+y
   else ((∃ w ∈ M, 3 ≤ w) ∨ 3 ≤ x ∧ 3 ≤ y) ∧ (x=2 ∧ y=2 → 2 ≤ (M.filter (3 ≤ ·)).card ∨ ∃ w ∈ M, 5 ≤ w);
  sub A f1 b1 b2 e1 s ∧ sub C g2 k1 k2 e2 t ∧ ok B1 f1 k1 k2 e1 (C.count 1-t) ∧ ok (B-B1) g2 b1 b2 e2 (A.count 1-s)) →
 2 ∉ a → 3 ∈ a → a.count 3 = 1 →
 ¬((∀ x ∈ b, x ≤ 3) ∧ (∀ y ∈ c, y ≤ 3)) → ¬(∀ x ∈ a, x ≤ 6) →
 ¬((∃ W, ∀ x ∈ b, x=1 ∨ x=W) ∨ (∃ V, ∀ y ∈ c, y=1 ∨ y=V) ∨ (∃ W V, (∀ x ∈ b, x=1 ∨ x=W ∨ x=W-1) ∧ (∀ y ∈ c, y=1 ∨ y=V ∨ y=V-1))) →
 2 ≤ a.count 1 → 1 ∉ b → c.count 1 = 1 → 4 ≤ b.card → 5 ≤ c.card → (∃ W ∈ b, ∀ x ∈ b.erase W, x ≤ 3) → (∃ V ∈ c, ∀ y ∈ c.erase V, y ≤ 3) → (b.filter (3 ≤ ·)).card = 2 →
 ∃ x y z : Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z

def H2 : Prop :=
 ∀ d, 12 ≤ d → ∀ a b c : Multiset ℕ, let T : Multiset _ := {a,b,c};
 (∀ m ∈ T, Branch d m ∧ 3 ≤ (m.filter (2 ≤ ·)).card ∧ 2 ≤ (m.filter (3 ≤ ·)).card) →
 (a.filter (2 ≤ ·)).card = 3 → a.card + b.card + c.card = d →
 ¬(∃ X Y Z : Multiset ℕ, {X,Y,Z} = T ∧ ∃ p ∈ X, 2 ≤ p ∧ ∃ W ∈ Y, 2 ≤ W ∧ ∃ s ≤ Y.count 1, ∃ h1 ≤ 1, ∃ c2 ≤ Z, 1 ≤ c2.card ∧ c2.card < Z.card ∧
  let f2 := Y.card-1-s+c2.card+2*(1-h1); let sb := d-W-s;
  f2 < p ∧ sb+1 ≤ c2.sum ∧ c2.sum+1 ≤ sb+W ∧ f2 ≤ c2.sum ∧ c2.sum ≤ f2+X.count 1 ∧
  (h1=0 ∨ s < Y.count 1 ∨ c2.sum = sb+1 ∨ 1 ∈ c2) ∧ (h1=1 ∨ p = f2+1 ∨ c2.sum < f2+X.count 1 ∨ 1 ∈ Z-c2)) →
 ¬(∃ A B C B1 : Multiset ℕ, {A,B,C} = T ∧ B1 ≤ B ∧ 1 ≤ B1.card ∧ B1.card < B.card ∧
  ∃ e1 ≤ 1, ∃ e2 ≤ 1, ∃ s ≤ A.count 1, ∃ t ≤ C.count 1, ∃ f1 ≥ 2, ∃ g2 ≥ 2,
  f1+1+e1+s = B1.sum ∧ g2+1+e2+t = d-B1.sum ∧ B1.card+C.card = f1+1+e2+t ∧
  ∃ b1 b2 k1 k2, 1+e2 ≤ b1 ∧ 2 ≤ b2 ∧ 1+e1 ≤ k1 ∧ 2 ≤ k2 ∧
  let sub (X : Multiset ℕ) f x y e r := (if e=0 then ({f+x,y+1} : Multiset ℕ) else {f,x+1,y+1}) + replicate r 1 ≤ X;
  let ok (M : Multiset ℕ) f x y e r := M.card=1 ∨ (1 ∈ M ∨ 0 < r ∨ e=0 ∧ x=1) ∧
   if e=0 then 3 ≤ f ∧ ∃ w ∈ M, 2 ≤ w ∧ 5 ≤ w+y
   else ((∃ w ∈ M, 3 ≤ w) ∨ 3 ≤ x ∧ 3 ≤ y) ∧ (x=2 ∧ y=2 → 2 ≤ (M.filter (3 ≤ ·)).card ∨ ∃ w ∈ M, 5 ≤ w);
  sub A f1 b1 b2 e1 s ∧ sub C g2 k1 k2 e2 t ∧ ok B1 f1 k1 k2 e1 (C.count 1-t) ∧ ok (B-B1) g2 b1 b2 e2 (A.count 1-s)) →
 2 ∉ a → 3 ∈ a → a.count 3 = 1 →
 ¬((∀ x ∈ b, x ≤ 3) ∧ (∀ y ∈ c, y ≤ 3)) → ¬(∀ x ∈ a, x ≤ 6) →
 ¬((∃ W, ∀ x ∈ b, x=1 ∨ x=W) ∨ (∃ V, ∀ y ∈ c, y=1 ∨ y=V) ∨ (∃ W V, (∀ x ∈ b, x=1 ∨ x=W ∨ x=W-1) ∧ (∀ y ∈ c, y=1 ∨ y=V ∨ y=V-1))) →
 2 ≤ a.count 1 → 1 ∉ b → c.count 1 = 1 → 4 ≤ b.card → 5 ≤ c.card → (∃ W ∈ b, ∀ x ∈ b.erase W, x ≤ 3) → (∃ V ∈ c, ∀ y ∈ c.erase V, y ≤ 3) → 3 ≤ (b.filter (3 ≤ ·)).card →
 ∃ x y z : Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z

def H3 : Prop :=
 ∀ d, 12 ≤ d → ∀ a b c : Multiset ℕ, let T : Multiset _ := {a,b,c};
 (∀ m ∈ T, Branch d m ∧ 3 ≤ (m.filter (2 ≤ ·)).card ∧ 2 ≤ (m.filter (3 ≤ ·)).card) →
 (a.filter (2 ≤ ·)).card = 3 → a.card + b.card + c.card = d →
 ¬(∃ X Y Z : Multiset ℕ, {X,Y,Z} = T ∧ ∃ p ∈ X, 2 ≤ p ∧ ∃ W ∈ Y, 2 ≤ W ∧ ∃ s ≤ Y.count 1, ∃ h1 ≤ 1, ∃ c2 ≤ Z, 1 ≤ c2.card ∧ c2.card < Z.card ∧
  let f2 := Y.card-1-s+c2.card+2*(1-h1); let sb := d-W-s;
  f2 < p ∧ sb+1 ≤ c2.sum ∧ c2.sum+1 ≤ sb+W ∧ f2 ≤ c2.sum ∧ c2.sum ≤ f2+X.count 1 ∧
  (h1=0 ∨ s < Y.count 1 ∨ c2.sum = sb+1 ∨ 1 ∈ c2) ∧ (h1=1 ∨ p = f2+1 ∨ c2.sum < f2+X.count 1 ∨ 1 ∈ Z-c2)) →
 ¬(∃ A B C B1 : Multiset ℕ, {A,B,C} = T ∧ B1 ≤ B ∧ 1 ≤ B1.card ∧ B1.card < B.card ∧
  ∃ e1 ≤ 1, ∃ e2 ≤ 1, ∃ s ≤ A.count 1, ∃ t ≤ C.count 1, ∃ f1 ≥ 2, ∃ g2 ≥ 2,
  f1+1+e1+s = B1.sum ∧ g2+1+e2+t = d-B1.sum ∧ B1.card+C.card = f1+1+e2+t ∧
  ∃ b1 b2 k1 k2, 1+e2 ≤ b1 ∧ 2 ≤ b2 ∧ 1+e1 ≤ k1 ∧ 2 ≤ k2 ∧
  let sub (X : Multiset ℕ) f x y e r := (if e=0 then ({f+x,y+1} : Multiset ℕ) else {f,x+1,y+1}) + replicate r 1 ≤ X;
  let ok (M : Multiset ℕ) f x y e r := M.card=1 ∨ (1 ∈ M ∨ 0 < r ∨ e=0 ∧ x=1) ∧
   if e=0 then 3 ≤ f ∧ ∃ w ∈ M, 2 ≤ w ∧ 5 ≤ w+y
   else ((∃ w ∈ M, 3 ≤ w) ∨ 3 ≤ x ∧ 3 ≤ y) ∧ (x=2 ∧ y=2 → 2 ≤ (M.filter (3 ≤ ·)).card ∨ ∃ w ∈ M, 5 ≤ w);
  sub A f1 b1 b2 e1 s ∧ sub C g2 k1 k2 e2 t ∧ ok B1 f1 k1 k2 e1 (C.count 1-t) ∧ ok (B-B1) g2 b1 b2 e2 (A.count 1-s)) →
 2 ∉ a → 3 ∈ a → a.count 3 = 1 →
 ¬((∀ x ∈ b, x ≤ 3) ∧ (∀ y ∈ c, y ≤ 3)) → ¬(∀ x ∈ a, x ≤ 6) →
 ¬((∃ W, ∀ x ∈ b, x=1 ∨ x=W) ∨ (∃ V, ∀ y ∈ c, y=1 ∨ y=V) ∨ (∃ W V, (∀ x ∈ b, x=1 ∨ x=W ∨ x=W-1) ∧ (∀ y ∈ c, y=1 ∨ y=V ∨ y=V-1))) →
 2 ≤ a.count 1 → 1 ∉ b → c.count 1 = 1 → 4 ≤ b.card → 5 ≤ c.card → (∃ W ∈ b, ∀ x ∈ b.erase W, x ≤ 3) → (∀ V ∈ c, ∃ y ∈ c.erase V, 3 < y) → ((∀ x ∈ b, x ≤ 3) ∨ (∀ x ∈ b, ∀ y ∈ c, x+y ≤ 8)) →
 ∃ x y z : Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z

def H4 : Prop :=
 ∀ d, 12 ≤ d → ∀ a b c : Multiset ℕ, let T : Multiset _ := {a,b,c};
 (∀ m ∈ T, Branch d m ∧ 3 ≤ (m.filter (2 ≤ ·)).card ∧ 2 ≤ (m.filter (3 ≤ ·)).card) →
 (a.filter (2 ≤ ·)).card = 3 → a.card + b.card + c.card = d →
 ¬(∃ X Y Z : Multiset ℕ, {X,Y,Z} = T ∧ ∃ p ∈ X, 2 ≤ p ∧ ∃ W ∈ Y, 2 ≤ W ∧ ∃ s ≤ Y.count 1, ∃ h1 ≤ 1, ∃ c2 ≤ Z, 1 ≤ c2.card ∧ c2.card < Z.card ∧
  let f2 := Y.card-1-s+c2.card+2*(1-h1); let sb := d-W-s;
  f2 < p ∧ sb+1 ≤ c2.sum ∧ c2.sum+1 ≤ sb+W ∧ f2 ≤ c2.sum ∧ c2.sum ≤ f2+X.count 1 ∧
  (h1=0 ∨ s < Y.count 1 ∨ c2.sum = sb+1 ∨ 1 ∈ c2) ∧ (h1=1 ∨ p = f2+1 ∨ c2.sum < f2+X.count 1 ∨ 1 ∈ Z-c2)) →
 ¬(∃ A B C B1 : Multiset ℕ, {A,B,C} = T ∧ B1 ≤ B ∧ 1 ≤ B1.card ∧ B1.card < B.card ∧
  ∃ e1 ≤ 1, ∃ e2 ≤ 1, ∃ s ≤ A.count 1, ∃ t ≤ C.count 1, ∃ f1 ≥ 2, ∃ g2 ≥ 2,
  f1+1+e1+s = B1.sum ∧ g2+1+e2+t = d-B1.sum ∧ B1.card+C.card = f1+1+e2+t ∧
  ∃ b1 b2 k1 k2, 1+e2 ≤ b1 ∧ 2 ≤ b2 ∧ 1+e1 ≤ k1 ∧ 2 ≤ k2 ∧
  let sub (X : Multiset ℕ) f x y e r := (if e=0 then ({f+x,y+1} : Multiset ℕ) else {f,x+1,y+1}) + replicate r 1 ≤ X;
  let ok (M : Multiset ℕ) f x y e r := M.card=1 ∨ (1 ∈ M ∨ 0 < r ∨ e=0 ∧ x=1) ∧
   if e=0 then 3 ≤ f ∧ ∃ w ∈ M, 2 ≤ w ∧ 5 ≤ w+y
   else ((∃ w ∈ M, 3 ≤ w) ∨ 3 ≤ x ∧ 3 ≤ y) ∧ (x=2 ∧ y=2 → 2 ≤ (M.filter (3 ≤ ·)).card ∨ ∃ w ∈ M, 5 ≤ w);
  sub A f1 b1 b2 e1 s ∧ sub C g2 k1 k2 e2 t ∧ ok B1 f1 k1 k2 e1 (C.count 1-t) ∧ ok (B-B1) g2 b1 b2 e2 (A.count 1-s)) →
 2 ∉ a → 3 ∈ a → a.count 3 = 1 →
 ¬((∀ x ∈ b, x ≤ 3) ∧ (∀ y ∈ c, y ≤ 3)) → ¬(∀ x ∈ a, x ≤ 6) →
 ¬((∃ W, ∀ x ∈ b, x=1 ∨ x=W) ∨ (∃ V, ∀ y ∈ c, y=1 ∨ y=V) ∨ (∃ W V, (∀ x ∈ b, x=1 ∨ x=W ∨ x=W-1) ∧ (∀ y ∈ c, y=1 ∨ y=V ∨ y=V-1))) →
 2 ≤ a.count 1 → 1 ∉ b → c.count 1 = 1 → 4 ≤ b.card → 5 ≤ c.card → (∃ W ∈ b, ∀ x ∈ b.erase W, x ≤ 3) → (∀ V ∈ c, ∃ y ∈ c.erase V, 3 < y) → ((∃ x ∈ b, 4 ≤ x) ∧ (∃ x ∈ b, ∃ y ∈ c, 9 ≤ x+y)) →
 ∃ x y z : Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z

theorem main : H1 → H2 → H3 → H4 → OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 d hd a b c
  dsimp only
  intro hall hr2 hcards ho2 hbt h2not h3in hc3 hnot3 hnot6 hnotsp ha2 hb1 hc1 hb4 hc5 hW3
  by_cases hV : ∃ V ∈ c, ∀ y ∈ c.erase V, y ≤ 3
  · have hb_r3 : 2 ≤ (b.filter (3 ≤ ·)).card := (hall b (by simp)).2.2
    by_cases ha3 : (b.filter (3 ≤ ·)).card = 2
    · exact h1 d hd a b c hall hr2 hcards ho2 hbt h2not h3in hc3 hnot3 hnot6 hnotsp ha2 hb1 hc1 hb4 hc5 hW3 hV ha3
    · exact h2 d hd a b c hall hr2 hcards ho2 hbt h2not h3in hc3 hnot3 hnot6 hnotsp ha2 hb1 hc1 hb4 hc5 hW3 hV (by omega)
  · push Not at hV
    by_cases hW : (∀ x ∈ b, x ≤ 3) ∨ (∀ x ∈ b, ∀ y ∈ c, x + y ≤ 8)
    · exact h3 d hd a b c hall hr2 hcards ho2 hbt h2not h3in hc3 hnot3 hnot6 hnotsp ha2 hb1 hc1 hb4 hc5 hW3 hV hW
    · push Not at hW
      exact h4 d hd a b c hall hr2 hcards ho2 hbt h2not h3in hc3 hnot3 hnot6 hnotsp ha2 hb1 hc1 hb4 hc5 hW3 hV hW

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1
