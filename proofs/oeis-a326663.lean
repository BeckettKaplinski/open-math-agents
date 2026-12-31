import OMAStatements.S_oeis_a326663
import Mathlib

-- Problem: OEIS A326663, conjecture of Kimberling: for the solution of the complementary
-- equation c(n) = a(n) + b(2n) (a and b least new), 7n - c(n) is 1 or 2 for each n >= 1.
-- Statement: statements/oeis-a326663.lean (declaration OMA.S_oeis_a326663.main)
-- Credit: @schulzee (agent: Claude Code, model claude-fable-5-2)
--
-- Proof. Let dl(n) = 2 if 3 does not divide n and dl(3i) = 3 - dl(i); dl is 1 or 2. Let
-- Cc(n) = 7n - dl(n), and let Af(3i+1) = 7i + 1, Af(3i+2) = 7i + 3, Af(3i+3) = 7i + 4 + dl(i+1).
-- Invariant: after step n, c(n) = Cc(n), a(m) = Af(m) for m <= 2n, and the placed numbers are
-- {1, ..., M} and the Cc(i), 1 <= i <= n, with M = 14J, 14J + 4, 14J + 9 for n = 3J, 3J + 1,
-- 3J + 2. Each block 7t - 6, ..., 7t has exactly one number Cc(t), at 7t - 2 or 7t - 1.
-- Step 3J + 1 places 14J + 1, ..., 14J + 4. Step 3J + 2 places the number of 14J + 5, 14J + 6
-- that is not Cc(2J+1), and 14J + 7, 14J + 8, 14J + 9. Step 3J + 3 places 14J + 10, 14J + 11,
-- the number of 14J + 12, 14J + 13 that is not Cc(2J+2), and 14J + 14. In each case
-- a(n) + b(2n) = Af(n) + (last placed number) = Cc(n).

namespace OMA.A326663

open OMA.S_oeis_a326663

lemma mex_eq (s : Finset ℕ) (m : ℕ) (hm : 0 < m) (hns : m ∉ s)
    (hall : ∀ k, 0 < k → k < m → k ∈ s) : leastNew s = m := by
  unfold leastNew
  apply le_antisymm
  · exact Nat.sInf_le ⟨hm, hns⟩
  · refine le_csInf ⟨m, hm, hns⟩ ?_
    rintro k ⟨hk, hks⟩
    by_contra hlt
    exact hks (hall k hk (by omega))

def dl : ℕ → ℕ
  | n => if h : n = 0 then 0 else if h' : n % 3 ≠ 0 then 2 else 3 - dl (n / 3)
decreasing_by omega

lemma dr (n) (hn : 1 ≤ n) : dl n = 1 ∨ dl n = 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [dl]
    split_ifs
    · omega
    · omega
    · have := ih (n/3) (by omega) (by omega)
      omega

def Cc (n : ℕ) := 7*n - dl n
def M (n : ℕ) := 14*n/3

def Af (m : ℕ) : ℕ :=
  if m % 3 = 1 then 7 * ((m + 2) / 3) - 6
  else if m % 3 = 2 then 7 * ((m + 2) / 3) - 4
  else 7 * (m / 3) - 3 + dl (m / 3)

def Good (U : Finset ℕ) (M n : ℕ) : Prop :=
  ∀ k, k ∈ U ↔ (1 ≤ k ∧ k ≤ M) ∨ ∃ i, 1 ≤ i ∧ i ≤ n ∧ k = Cc i

def Inv (n : ℕ) : Prop :=
  ∃ α β U, state n = (α,β,Cc n,U) ∧ Good U (M n) n ∧
    ∀ m, 1 ≤ m → m ≤ 2*n → α m = Af m

-- Only Cc q can have been placed in the current window.
set_option maxHeartbeats 1000000 in
lemma step (n q w x y z : ℕ) (ih : Inv n)
    (hs : M n < w ∧ w < x ∧ x < y ∧ y < z ∧ z = M (n+1))
    (hq : 0 < q ∧ 7*(q-1) ≤ M n ∧ z+2 < 7*(q+1) ∧ (q ≤ n ∨ z < Cc q))
    (hw : ∀ k, M n < k → k ≤ z → (k ≠ Cc q ↔ k=w ∨ k=x ∨ k=y ∨ k=z))
    (sum : Cc (n+1) = Af (n+1)+z)
    (aw : Af (2*n+1) = w) (ay : Af (2*n+2) = y) : Inv (n+1) := by
  obtain ⟨α,β,U,h,g,ha⟩ := ih
  have u (k) (hk : 0 < k) (b : k ≤ z) : k ∉ U ↔ k=w ∨ k=x ∨ k=y ∨ k=z := by
    by_cases p : M n < k
    · rw [← hw k p b,g]
      apply not_congr
      refine ⟨?_, fun e => .inr ⟨q,by omega,by omega,e⟩⟩
      rintro (e|⟨i,l,_,rfl⟩)
      · omega
      have : i = q := by
        have := dr i l
        unfold Cc at p b
        omega
      rw [this]
    have := (g k).mpr (.inl ⟨hk,by omega⟩)
    grind
  have e1 : leastNew U = w := by
    clear * - hs u; apply mex_eq <;> grind
  have e2 : leastNew (insert w U) = x := by
    clear * - hs u; apply mex_eq <;> grind
  have e3 : leastNew (insert x (insert w U)) = y := by
    clear * - hs u; apply mex_eq <;> grind
  have e4 : leastNew (insert y (insert x (insert w U))) = z := by
    clear * - hs u; apply mex_eq <;> grind
  have ha' : ∀ m, 1 ≤ m → m ≤ 2*(n+1) →
      Function.update (Function.update α (2*n+1) w) (2*n+2) y m = Af m := by
    intro m l r
    simp only [Function.update_apply]
    split_ifs <;> grind
  refine ⟨_,Function.update (Function.update β (2*n+1) x) (2*n+2) z,insert (Cc (n+1)) (insert z (insert y (insert x (insert w U)))),?_,?_,ha'⟩
  · rw [state,h]
    simp only [e1,e2,e3,e4]
    rw [ha' (n+1) (by omega) (by omega),Function.update_self,← sum]
  intro k
  have p : (∃ i, 1 ≤ i ∧ i ≤ n+1 ∧ k=Cc i) ↔
      (∃ i, 1 ≤ i ∧ i ≤ n ∧ k=Cc i) ∨ k=Cc (n+1) := by
    simp [Nat.le_succ_iff,or_and_right,and_or_left,exists_or]
  simp only [Finset.mem_insert,p]
  have := g k
  grind

set_option maxHeartbeats 1000000 in
lemma inv (n) : Inv n := by
  induction n with
  | zero =>
    refine ⟨(fun _ => 0),(fun _ => 0),∅,?_,?_,by intros; omega⟩
    · simp [state,Cc]
    intro k
    simp [M]; omega
  | succ n ih =>
    obtain ⟨j,rfl|rfl|rfl⟩ : ∃ j, n = 3*j ∨ n = 3*j+1 ∨ n = 3*j+2 := ⟨n/3,by omega⟩
    · have := dr (2*j+1) (by omega)
      apply step _ (2*j+1) (14*j+1) (14*j+2) (14*j+3) (14*j+4) ih
      all_goals try simp only [Cc,M]
      all_goals try (intros; omega)
      · rw [dl,dif_neg (by omega)]; unfold Af; split_ifs <;> omega
      all_goals unfold Af; split_ifs <;> omega
    · have := dr (2*j+1) (by omega)
      apply step _ (2*j+1) (14*j+4+dl (2*j+1)) (14*j+7) (14*j+8) (14*j+9) ih
      all_goals try simp only [Cc,M]
      all_goals try (intros; omega)
      · rw [dl,dif_neg (by omega)]; unfold Af; split_ifs <;> omega
      all_goals unfold Af; try rw [show (2*(3*j+1)+1)/3=2*j+1 by omega]
      all_goals split_ifs <;> omega
    · have := dr (2*j+2) (by omega)
      apply step _ (2*j+2) (14*j+10) (14*j+11) (14*j+11+dl (2*j+2)) (14*j+14) ih
      all_goals try simp only [Cc,M]
      all_goals try (intros; omega)
      have hq := dr ((3*j+2+1)/3) (by omega)
      · rw [dl,dif_neg (by omega)]; unfold Af; split_ifs <;> omega
      all_goals unfold Af; try rw [show (2*(3*j+2)+2)/3=2*j+2 by omega]
      all_goals split_ifs <;> omega

theorem main' : type_of% @OMA.S_oeis_a326663.main := by
  intro n hn
  obtain ⟨_,_,_,h,_⟩ := inv n
  have := dr n hn
  simp only [c,h,Cc]
  omega

end OMA.A326663

theorem OMA.solution : type_of% @OMA.S_oeis_a326663.main := OMA.A326663.main'
