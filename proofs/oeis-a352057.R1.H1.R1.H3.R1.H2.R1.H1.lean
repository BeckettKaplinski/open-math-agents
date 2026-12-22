import OMAReductions.R_oeis_a352057_R1_H1_R1_H3_R1_H2_R1
import Mathlib

theorem OMA.solution :
    OMA.R_oeis_a352057_R1_H1_R1_H3_R1_H2_R1.H1 := by
  have hsub : ∀ m : ℕ, m ≠ 0 → ∀ x ∈ Nat.digits 10 (m / 10), x ∈ Nat.digits 10 m := by
    intro m hm x hx
    rw [Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero hm)]
    exact List.mem_cons_of_mem _ hx
  intro _ u hu hlt _ hdig _ _
  exfalso
  let q : ℕ := u / 10000000
  have hq_bounds : 1 ≤ q ∧ q < 3 := by dsimp [q]; omega
  have hq_mem_self : q ∈ Nat.digits 10 q := by
    rw [Nat.digits_of_lt 10 q (by omega) (by omega)]
    exact List.mem_singleton_self q
  have h0 : u / 10000000 = u / 10 / 10 / 10 / 10 / 10 / 10 / 10 := by omega
  have hmem : q ∈ Nat.digits 10 u := by
    dsimp [q] at hq_mem_self ⊢
    rw [h0] at hq_mem_self ⊢
    exact hsub _ (by omega) _ (hsub _ (by omega) _ (hsub _ (by omega) _
      (hsub _ (by omega) _ (hsub _ (by omega) _ (hsub _ (by omega) _
        (hsub _ (by omega) _ hq_mem_self))))))
  rcases hdig q hmem with hq0 | hq3 <;> omega
