import OMAStatements.S_mo_277765_c2

theorem OMA.solution : type_of% @OMA.S_mo_277765_c2.main := by
  classical
  intro R _ h
  cases subsingleton_or_nontrivial Rᵐᵒᵖ with
  | inl hs =>
    have : Finite Rᵐᵒᵖ := Finite.of_subsingleton
    infer_instance
  | inr hn =>
    -- Index the product by the disjoint union of all possible finite targets.
    let I := Σ k : ℕ, Fin k → Rᵐᵒᵖ
    obtain ⟨k, g, hg⟩ := h (I → Rᵐᵒᵖ) Rᵐᵒᵖ ⟨I, LinearMap.id, fun _ _ e => e⟩
    -- The inverse on the image would list every function at its own index.
    let e : (I → Rᵐᵒᵖ) → I := fun x => ⟨k, g x⟩
    have he : Function.Injective e := by
      intro x y hxy
      exact hg (eq_of_heq (Sigma.mk.inj hxy).2)
    let d : I → Rᵐᵒᵖ := fun i => if Function.invFun e i i = 0 then 1 else 0
    have hd : d (e d) = if d (e d) = 0 then 1 else 0 := by
      conv => lhs; unfold d
      rw [Function.leftInverse_invFun he d]
    split at hd <;> simp_all
