import OMAStatements.S_mse_4107563
import Mathlib

-- A member containing y must contain everything strictly below y/2.
-- This allows arbitrarily wide antichains between n and 2n, whereas
-- missing any fixed a restricts the whole set to the finite interval [0,2a].
theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_4107563.main) := by
  classical
  intro h
  let F : Set (Set ℕ) := {X | ∀ ⦃x y : ℕ⦄, y ∈ X → 2*x < y → x ∈ X}
  obtain ⟨a, ha⟩ := h ℕ F (fun E hE x y hy hxy =>
    Set.mem_sInter.2 fun X hX => hE hX (hy X hX) hxy) (by
    rintro ⟨n, C, hC, hU⟩
    let B (i : Fin (n+1)) := Set.Iio n ∪ {n + i.val}
    have hs (i j) (s : B i ⊆ B j) : i = j := by
      have := s (Or.inr rfl)
      simp [B] at this
      omega
    have hc (i) : ∃ j, B i ∈ C j := by
      rw [← Set.mem_iUnion, ← hU]
      intro x y hy hxy
      simp [B] at *
      omega
    choose c hc using hc
    have := Fintype.card_le_of_injective c fun i j e =>
      ((hC _).total (hc i) (e ▸ hc j)).elim (hs i j) fun s => (hs j i s).symm
    simp at this)
  refine not_lt_of_ge ha ((Cardinal.mk_lt_aleph0_iff.2
    ((Set.finite_Iic (2*a)).powerset.subset fun X hX x hx =>
      not_lt.1 fun h => hX.2 (hX.1 hx h))).trans_le
    (Cardinal.aleph0_le_mk_iff.2 (Set.infinite_coe_iff.2
      (Set.infinite_of_injective_forall_mem (f := fun k : ℕ => Set.Iic (a+k))
        (fun i j e => Nat.add_left_cancel (Set.Iic_injective e)) fun i =>
          ⟨fun x y hy hxy => Nat.le_trans (show x ≤ y by omega) hy, Nat.le_add_right _ _⟩))))
