import OMAStatements.S_mo_116687_c2

open Finset Module Matrix

private theorem kernelCount {p : ℕ} [Fact p.Prime]
    {V W : Type} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    [AddCommGroup W] [Module (ZMod p) W] [DecidableEq W]
    (f : V →ₗ[ZMod p] W) :
    (univ.filter fun x => f x = 0).card = p ^ finrank (ZMod p) f.ker := by
  classical
  have h : (univ.filter fun x => f x = 0) = (univ.filter fun x => x ∈ f.ker) := by
    ext x
    simp
  rw [h, ← Fintype.card_subtype, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]

theorem OMA.solution : type_of% @OMA.S_mo_116687_c2.main := by
  classical
  intro p n k hp hk hkn A₁ A₂
  let V := Fin n → ZMod p
  let M := Matrix (Fin n) (Fin n) (ZMod p)
  let T := (univ : Finset V).erase 0
  have hc : T.card = p ^ n - 1 := by
    unfold T
    rw [card_erase_of_mem (mem_univ _), card_univ, Module.card_eq_pow_finrank (K := ZMod p),
      ZMod.card, finrank_pi, Fintype.card_fin]
  -- For a fixed nonzero x, evaluation at x imposes n independent equations.
  have column (x : V) (hx : x ∈ T) :
      (univ.filter fun D : M => D.mulVecLin x = 0).card = p ^ (n * n - n) := by
    let e : M →ₗ[ZMod p] V := (Matrix.mulVecBilin (ZMod p) (ZMod p)).flip x
    have hne := (mem_erase.mp hx).1
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    change x j ≠ 0 at hj
    have hs : Function.Surjective e := by
      intro y
      refine ⟨Matrix.of fun i l => if l = j then y i / x j else 0, ?_⟩
      funext i
      change (∑ l, (if l = j then y i / x j else 0) * x l) = y i
      simp [ite_mul, hj]
    have hd := e.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs, finrank_top, finrank_pi, finrank_matrix,
      finrank_self, Fintype.card_fin, mul_one] at hd
    have he : finrank (ZMod p) e.ker = n * n - n := by omega
    exact (kernelCount e).trans (congrArg (p ^ ·) he)
  have bound (s : Finset M) (hr : ∀ B ∈ s, (A₁ - B).rank ≤ n - k) :
      s.card * (p ^ k - 1) ≤ (p ^ n - 1) * p ^ (n * n - n) := by
    rw [← hc]
    refine card_mul_le_card_mul (fun B x => (A₁ - B).mulVecLin x = 0) ?_ ?_
    · intro B hB
      have hb := hr B hB
      unfold Matrix.rank at hb
      have hd := (A₁ - B).mulVecLin.finrank_range_add_finrank_ker
      rw [finrank_pi, Fintype.card_fin] at hd
      have hk' : k ≤ finrank (ZMod p) (A₁ - B).mulVecLin.ker := by omega
      unfold bipartiteAbove T
      rw [filter_erase, card_erase_of_mem (by simp), kernelCount]
      exact Nat.sub_le_sub_right (Nat.pow_le_pow_right hp.out.pos hk') 1
    · intro x hx
      rw [← column x hx]
      refine card_le_card_of_injOn (fun B => A₁ - B) ?_ ?_
      · intro B hB
        change B ∈ s.filter (fun C => (A₁ - C).mulVecLin x = 0) at hB
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hB).2⟩
      · intro B _ C _ h
        exact sub_right_injective h
  constructor
  · exact bound _ fun B h => (mem_filter.mp h).2.1
  · exact bound _ fun B h => (mem_filter.mp h).2.1.le
