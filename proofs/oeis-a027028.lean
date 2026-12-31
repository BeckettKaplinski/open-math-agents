import OMAStatements.S_oeis_a027028

open OMA.S_oeis_a027028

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

-- G n i describes row n+1 at distance i from the right edge,
-- before imposing the condition at that edge. The left edge
-- shifts two places per row, adding one at k=0 and removing one at k=2.
private def G : ℕ → ℤ → ℤ
  | 0,i => U 1 i + U 0 (i-2)
  | n+1,i => G n (i-2) + U (n+2) i - U n (i-2)

private lemma advance (n : ℕ) (i : ℤ) :
    G (n+1) i = G n (i-1) + G n i + G n (i+1) +
      U 0 (i-2*n-4) - U 0 (i-2*n-2) := by
  induction n generalizing i with
  | zero =>
    simp only [G,U.eq_2,Nat.cast_zero]
    ring_nf
  | succ n ih =>
    linear_combination (norm := (simp only [G,U.eq_2,Nat.cast_succ]; ring_nf)) ih (i-2)

-- Maintain the constant endpoint by summing reflected impulses.
private def H : ℕ → ℤ → ℤ
  | 0,i => U 0 i + U 0 (i-1) - U 0 (i+1)
  | n+1,i => H n i + U (n+1) (i-1) - U (n+1) (i+1)

private lemma middle (n : ℕ) : H n 0 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [H,ih,zero_sub,zero_add,reflU]
    ring

private lemma hs (n : ℕ) (i : ℤ) :
    H (n+1) i = H n (i-1) + H n i + H n (i+1) - 2*U 0 (i+1) := by
  induction n with
  | zero => simp only [H,U.eq_2]; ring_nf
  | succ n ih =>
    linear_combination (norm := (simp only [H,U.eq_2]; ring_nf)) ih

private def D (n : ℕ) (i : ℤ) := G n i - G n (-i) + H n i

private lemma shift (n : ℕ) (i : ℤ) (hi : 1 ≤ i) :
    D (n+1) i = D n (i-1) + D n i + D n (i+1) +
      U 0 (i-2*n-4) - U 0 (i-2*n-2) := by
  unfold D
  rw [advance,advance,hs]
  simp only [U.eq_1,if_neg (show -i-2*↑n-4 ≠ 0 by omega),
    if_neg (show -i-2*↑n-2 ≠ 0 by omega),if_neg (show i+1 ≠ 0 by omega)]
  ring_nf

private def B (n : ℕ) (k : ℤ) : ℤ := if k < 0 then 0 else T (n+1) k.toNat

private lemma recur (n : ℕ) (k : ℤ) (hk : k ≤ 2*(n:ℤ)+3) :
    B (n+1) k = B n (k-3) + B n (k-2) + B n (k-1) + U 0 (-k) - U 0 (2-k) := by
  by_cases e : k < 0
  · simp (disch := omega) only [B,U.eq_1,if_pos,if_neg,add_zero,sub_zero]
  by_cases e2 : k ≤ 2
  · interval_cases k <;> simp (disch := omega) [B,U,T]
    omega
  simp (disch := omega) only [B,if_neg,U.eq_1,add_zero,sub_zero]
  rw [T,if_neg (by omega),if_neg (by omega)]
  rw [show (k-1).toNat=k.toNat-1 by omega,show (k-2).toNat=k.toNat-2 by omega,
    show (k-3).toNat=k.toNat-3 by omega]
  push_cast
  rfl

private lemma matchRow (n : ℕ) (k : ℤ) (hk : k ≤ 2*(n:ℤ)+2) :
    B n k = D n (2*n+2-k) := by
  induction n generalizing k with
  | zero =>
    by_cases h : k < 0
    · simp only [B,if_pos h,D,G,H,U,Nat.cast_zero]
      split_ifs <;> omega
    have : k ≤ 2 := by omega
    interval_cases k <;> decide
  | succ n ih =>
    by_cases h : k = 2*n+4
    · subst k
      rw [show 2*(↑n.succ:ℤ)+2-(2*↑n+4) = 0 by omega]
      simp (disch := omega) [D,middle,B,show ¬ 2*(n:ℤ)+4<0 by omega,show (2*(n:ℤ)+4).toNat=2*(n+2) by omega,T]
    rw [recur n k (by omega),shift n _ (by omega),ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    push_cast
    ring_nf

private lemma closed (m : ℕ) : (a (m+2) : ℤ) = D (m+1) 4 := by
  have h := matchRow (m+1) (2*((m:ℤ)+1)+2-4) (by omega)
  rw [B,if_neg (by omega),show (2*((m:ℤ)+1)+2-4).toNat=2*(m+2)-4 by omega,
    show 2*(↑(m+1:ℕ):ℤ)+2-(2*((m:ℤ)+1)+2-4)=4 by omega] at h
  exact h

-- The cubic in the shift operator cancels the moving boundary.
private lemma interiorStep (m : ℕ) (i : ℤ) (h : i ≤ 2*(m:ℤ)+1) :
    G (m+1) i = G m (i-1) + G m i + G m (i+1) := by
  rw [advance]
  simp (disch := omega) only [U.eq_1,if_neg,add_zero,sub_zero]

private lemma cubic (m : ℕ) (i : ℤ) (h : i ≤ 4) :
    G (m+4) i - 3*G (m+3) i - G (m+2) i - G (m+1) i =
    U (m+3) (i+2) - U (m+1) i - U (m+4) i + U (m+2) (i-2) := by
  rw [interiorStep (m+3) _ (by omega),interiorStep (m+2) (i-1) (by omega),
    interiorStep (m+2) (i+1) (by omega),interiorStep (m+2) i (by omega)]
  have h1 : G (m+2) (i+2) = G (m+1) i + U (m+3) (i+2) - U (m+1) i := by
    rw [G,add_sub_cancel_right]
  have h2 := interiorStep (m+2) i (by omega)
  rw [G] at h2
  linear_combination (norm := ring_nf) h1 + h2

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 2400 in
theorem OMA.solution : type_of% @OMA.S_oeis_a027028.main := by
  intro n hn
  obtain ⟨m,rfl⟩ : ∃ m,n=m+8 := ⟨n-8,by omega⟩
  simp only [Nat.reduceSubDiff]
  rw [closed (m+6),closed (m+5),closed (m+4),closed (m+3),closed (m+2),closed (m+1),closed m]
  let z : ℤ := m
  linear_combination (norm := (dsimp [z]; simp only [D,H,U]; norm_num [reflU]; ring))
    (-3*(z+4)*(z+5))*(cubic m 4 (by decide) - cubic m (-4) (by decide))
    + ((z+1)*(z+5))*(cubic (m+1) 4 (by decide) - cubic (m+1) (-4) (by decide))
    + (3*(z^2+11*z+25))*(cubic (m+2) 4 (by decide) - cubic (m+2) (-4) (by decide))
    + (-(z+2)*(z+10))*(cubic (m+3) 4 (by decide) - cubic (m+3) (-4) (by decide))
    + (-12*(z+19))*row m 1 + (-4*(z+73))*row m 2 + (20*(z-8))*row m 3
    + (32*(z+1))*row m 4 + (4*(5*z+32))*row m 5 + (-4*(z-23))*row m 6
    + (-4*(4*z-5))*row m 7 + (-12*(z+1))*row m 8 + (-4*(z+2))*row m 9
