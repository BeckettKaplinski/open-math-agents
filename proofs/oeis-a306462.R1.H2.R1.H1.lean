import OMAReductions.R_oeis_a306462_R1_H2_R1

open OMA.S_oeis_a306462

theorem omaChooseLe (k : ℕ) : ∀ x : ℕ, x ≤ Nat.choose (x + k) (k + 1) := by
  intro x
  induction x with
  | zero => simp
  | succ x ih =>
    have h : x + 1 + k = (x + k) + 1 := by omega
    rw [h, Nat.choose_succ_succ]
    have := Nat.choose_pos (show k ≤ x + k by omega)
    simp only [Nat.succ_eq_add_one] at *
    omega

theorem OMA.solution : OMA.R_oeis_a306462_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a306462_R1_H2_R1.H1
  intro n _ hn
  subst hn
  have hfin : {t : ℕ × ℕ × ℕ × ℕ | P 10001 t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
    apply ((Set.finite_Iic 10001).prod ((Set.finite_Iic 10001).prod ((Set.finite_Iic 10001).prod (Set.finite_Iic 10001)))).subset
    rintro ⟨w, x, y, z⟩ ⟨hw, hs⟩
    dsimp only at hs
    have h1 : w ≤ Nat.choose (w + 1) 2 := omaChooseLe 1 w
    have h1' : Nat.choose (w + 1) 2 ≤ Nat.choose (2 * w) 2 := Nat.choose_le_choose 2 (show w + 1 ≤ 2 * w by omega)
    have h2 : x ≤ Nat.choose (x + 2) 3 := omaChooseLe 2 x
    have h3 : y ≤ Nat.choose (y + 3) 4 := omaChooseLe 3 y
    have h4 : z ≤ Nat.choose (z + 4) 5 := omaChooseLe 4 z
    simp only [Set.mem_prod, Set.mem_Iic]
    omega
  have h2 : 1 < a 10001 := by
    unfold a
    rw [Set.one_lt_ncard_iff hfin]
    refine ⟨(2, 18, 20, 0), (3, 32, 16, 5), ⟨by norm_num, by decide⟩, ⟨by norm_num, by decide⟩, by decide⟩
  exact ⟨by omega, fun h => by omega⟩

