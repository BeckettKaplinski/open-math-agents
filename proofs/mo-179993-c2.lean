import OMAStatements.S_mo_179993_c2

open OMA.S_mo_179993_c2 Finset

namespace UnityCount

private theorem upper (d H : ℕ) (j : Fin (d+1)) :
    ((representing d H).filter fun f => f j = 1).card ≤ (2*H+1)^d := by
  classical
  let B : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Icc (-(H : ℤ)) (H : ℤ)
  have hB : B.card = (2*H+1)^d := by
    simp [B, Fintype.card_piFinset, Int.card_Icc, show ((H : ℤ) + 1 + ↑H).toNat = 2*H+1 by omega]
  rw [← hB]
  apply card_le_card_of_injOn (fun f i => f (j.succAbove i))
  · intro f hf
    have h := (mem_filter.mp (mem_filter.mp hf).1).1
    exact Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp h _
  · intro f hf g hg he
    funext k
    refine Fin.succAboveCases j ?_ (fun i => ?_) k
    · exact (mem_filter.mp hf).2.trans (mem_filter.mp hg).2.symm
    · exact congrFun he i

private def build {d : ℕ} (g : Fin d → ℤ) : Fin (d+1) → ℤ :=
  Fin.cons (1 - ∑ i, g i) g

-- Each negative tail determines a distinct form taking value one at (1,1).
private theorem lower (d H m : ℕ) (hd : 0 < d) (hm : 0 < m)
    (hb : (d+1)*m ≤ H) :
    m^d ≤ (representing d H \ trivialForms d H).card := by
  classical
  let B : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Icc (-(m : ℤ)) (-1)
  have hB : B.card = m^d := by simp [B, Fintype.card_piFinset, Int.card_Icc]
  rw [← hB]
  apply card_le_card_of_injOn build
  · intro g hg
    have h (i : Fin d) : -(m : ℤ) ≤ g i ∧ g i ≤ -1 :=
      mem_Icc.mp (Fintype.mem_piFinset.mp hg i)
    have lo := sum_le_sum (s := univ) fun i _ => (h i).1
    have hi := sum_le_sum (s := univ) fun i _ => (h i).2
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg, mul_one] at lo hi
    rw [Nat.add_mul, one_mul] at hb
    have hb' : (d : ℤ)*m + m ≤ H := by exact_mod_cast hb
    have bounds (i : Fin (d+1)) :
        (-(H : ℤ) ≤ build g i ∧ build g i ≤ H) ∧ build g i ≠ 1 := by
      cases i using Fin.cases with
      | zero => simp only [build, Fin.cons_zero]; omega
      | succ j =>
        simp only [build, Fin.cons_succ]
        have := h j
        omega
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨?_, 1, 1, ?_⟩, ?_⟩
    · exact Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr (bounds i).1
    · simp [form, Fin.sum_univ_succ, build]
    · intro ht
      exact ((mem_filter.mp ht).2).elim (bounds 0).2 (bounds (Fin.last d)).2
  · intro f _ g _ he
    funext i
    simpa [build] using congrFun he i.succ

end UnityCount

theorem OMA.solution : type_of% @OMA.S_mo_179993_c2.main := by
  intro d hd
  let K := 4*(d+1)
  let C := 2*K^d
  refine ⟨C, fun H hH => ?_⟩
  let m := H / (d+1)
  have hm : 0 < m := Nat.div_pos hH (by omega)
  have hb : (d+1)*m ≤ H := Nat.mul_div_le H (d+1)
  have hK : 2*H+1 ≤ K*m := by
    have ha : d+1 ≤ (d+1)*m := Nat.le_mul_of_pos_right _ hm
    have hr := Nat.mod_lt H (show 0 < d+1 by omega)
    have he : (d+1)*m + H % (d+1) = H := Nat.div_add_mod _ _
    unfold K
    rw [Nat.mul_assoc]
    omega
  have ht : (trivialForms d H).card ≤ C*m^d := by
    unfold trivialForms
    rw [filter_or]
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add (UnityCount.upper d H 0) (UnityCount.upper d H (Fin.last d))).trans
    unfold C
    rw [← two_mul, Nat.mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hK _)
  have hl := UnityCount.lower d H m hd hm hb
  have hs : trivialForms d H ⊆ representing d H := filter_subset _ _
  rw [card_sdiff_of_subset hs] at hl
  have hp : 0 < m^d := pow_pos hm _
  refine ⟨by omega, ?_⟩
  have ha : (trivialForms d H).card + m^d ≤ (representing d H).card := by omega
  have hu := Nat.mul_le_mul_left C ha
  rw [Nat.mul_add] at hu
  rw [Nat.add_mul, one_mul]
  exact (Nat.add_le_add le_rfl ht).trans hu
