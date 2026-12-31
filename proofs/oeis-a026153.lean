import OMAStatements.S_oeis_a026153

open OMA.S_oeis_a026153

-- The unrestricted trinomial rows and their horizontal recurrence.
private def U : ℕ → ℤ → ℤ
  | 0, d => if d = 0 then 1 else 0
  | l+1, d => U l (d-1) + U l d + U l (d+1)

private theorem reflU (l : ℕ) : ∀ d, U l (-d) = U l d := by
  induction l with
  | zero => simp [U]
  | succ l ih =>
    intro d
    rw [U, U, show -d-1 = -(d+1) by ring, show -d+1 = -(d-1) by ring, ih, ih, ih]
    ring

private theorem row (l : ℕ) : ∀ d : ℤ,
    ((l : ℤ)+d+1)*U l (d+1) + d*U l d - ((l : ℤ)-d+1)*U l (d-1) = 0 := by
  induction l with
  | zero => intro d; simp [U]; split_ifs <;> omega
  | succ l ih =>
    intro d
    simp only [U, add_sub_cancel_right, sub_add_cancel, Nat.cast_add, Nat.cast_one]
    linear_combination (norm := (simp only [add_sub_cancel_right, sub_add_cancel]; ring))
      ih (d+1) + ih d + ih (d-1)

-- Row two is (1+x+1/x)^2 - (1+x+1/x). Reflect about the missing
-- column -3 in coordinates relative to the centre of the row.
private def C (m : ℕ) (i : ℤ) :=
  U (m+2) i - U (m+1) i - (U (m+2) (i+6) - U (m+1) (i+6))

private lemma step (m : ℕ) (i : ℤ) :
    C (m+1) i = C m (i+1) + C m i + C m (i-1) := by
  simp only [C,U]
  ring_nf

private lemma far (m : ℕ) (i : ℤ) (h : m < i) : U m i = 0 := by
  induction m generalizing i with
  | zero => simp [U,show i ≠ 0 by omega]
  | succ m ih => simp (disch := omega) [U,ih]

private lemma outside (m : ℕ) (i : ℤ) (h : (m:ℤ)+2 < i) : C m i = 0 := by
  simp (disch := omega) [C,far]

private lemma matchRow (m k : ℕ) (h : k ≤ m+5) :
    (T (m+2) k : ℤ) = C m ((m:ℤ)+2-k) := by
  induction m generalizing k with
  | zero => interval_cases k <;> decide
  | succ m ih =>
    rw [T]
    by_cases e : k = m+6
    · subst k
      rw [if_pos (by omega),show ((m+1:ℕ):ℤ)+2-(↑(m+6:ℕ):ℤ) = -3 by omega]
      norm_num only [C,show (-3:ℤ)+6 = 3 by norm_num,reflU,sub_self,Nat.cast_zero]
    rw [if_neg (by omega),step]
    cases k with
    | zero =>
      have b : T (m+2) 0 = 1 := by cases m <;> simp [T]
      rw [outside m _ (by omega),outside m _ (by omega),
        show (↑(m+1:ℕ):ℤ)+2-(0:ℕ)-1=↑m+2-(0:ℕ) by omega,← ih 0 (by omega),b]
      simp
    | succ k =>
      cases k with
      | zero =>
        have b : T (m+2) 0 = 1 ∧ T (m+2) 1 = m+1 := by cases m <;> simp [T]
        rw [outside m _ (by omega),← show (m:ℤ)+2-(0:ℕ) = ↑m.succ+2-(1:ℕ) by omega,
          ← ih 0 (by omega),show (m:ℤ)+2-(0:ℕ)-1=↑m+2-(1:ℕ) by omega,← ih 1 (by omega)]
        simp [b.1,b.2]
        ring
      | succ k =>
        have recu : T (m+3) (k+2) = T (m+2) k + T (m+2) (k+1) + T (m+2) (k+2) := by
          rw [T,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
          split
          · rename_i hk
            have hh : T (m+2) (m+5) = 0 := by cases m <;> simp [T]
            rw [show k=m+3 by omega,hh,add_zero]
          rfl
        rw [T,if_neg (by omega)] at recu
        rw [recu,Nat.cast_add,Nat.cast_add,ih k (by omega),ih (k+1) (by omega),ih (k+2) (by omega)]
        push_cast
        ring_nf

private lemma closed (m : ℕ) : (a (m+2) : ℤ) = C m 2 := by
  unfold a
  rw [matchRow m _ (by omega)]
  congr 1
  omega

set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a026153.main := by
  intro n hn
  obtain ⟨m,rfl⟩ : ∃ m,n=m+7 := ⟨n-7,by omega⟩
  simp only [Nat.reduceSubDiff]
  rw [closed (m+5), closed (m+4), closed (m+3), closed (m+2), closed (m+1), closed m]
  simp only [C,U]
  let z : ℤ := m
  linear_combination (norm := (dsimp [z]; norm_num [reflU]; ring))
    (-7*z-275)*row m 1 + (47*z-669)*row m 2 + (-2*(7*z+202))*row m 3
    + (2*(51*z-128))*row m 4 + (-14*(z+1))*row m 5 + (103*z+603)*row m 6
    + (383-7*z)*row m 7 + (553-z)*row m 8 + (130)*row m 9
    + (-55*(z+1))*row m 10 + (7*z-75)*row m 11 + (-2*(24*z+149))*row m 12
    + (7*z-113)*row m 13 + (z-111)*row m 14
