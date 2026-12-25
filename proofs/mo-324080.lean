import OMAStatements.S_mo_324080

-- The space is the triangle stdSimplex ℝ (Fin 3) with the sup metric: x j = 1 - dist (vertex j) x, and three points at
-- mutual distance 1 are vertices, so an isometry permutes the vertices and is determined by that permutation.
abbrev X := stdSimplex ℝ (Fin 3)

lemma M (x y : X) : dist x y = max |x.1 0 - y.1 0| (max |x.1 1 - y.1 1| |x.1 2 - y.1 2|) :=
  (dist_pi_def x.1 y.1).trans (by simp [Fin.univ_succ]; rfl)

lemma K (x y z : X) : (∀ j, 1 ≤ x.1 j → dist x y = 1 - y.1 j) ∧ (dist x y = 1 → dist x z = 1 → dist y z = 1 → ∃ j, 1 ≤ x.1 j) := by
  have := x.2
  have := y.2
  have := z.2
  simp [M, stdSimplex, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_three] at *
  grind (splits := 40)

theorem OMA.solution : type_of% @OMA.S_mo_324080.main := by
  let e i : X := ⟨_, ite_eq_mem_stdSimplex ℝ i⟩
  let p (σ : Equiv.Perm (Fin 3)) (x : X) : X := ⟨x.1 ∘ σ, fun _ => x.2.1 _, (Equiv.sum_comp σ x.1).trans x.2.2⟩
  refine ⟨X, inferInstance, inferInstance, inferInstance, ⟨(MulEquiv.ofBijective (MonoidHom.mk' (fun σ => .mk' (p σ⁻¹) (p σ) (fun x => by simp [p, Function.comp_assoc])
    fun x y => (IsometryEquiv.piCongrLeft' (Y := fun _ => ℝ) σ).isometry x.1 y.1) fun _ _ => rfl) ⟨fun σ τ h => inv_injective (Equiv.ext fun j => ?_), fun f => ?_⟩).symm⟩⟩
  · have : (e (σ⁻¹ j)).1 (σ⁻¹ j) = (e (σ⁻¹ j)).1 (τ⁻¹ j) := congr(($h (e (σ⁻¹ j))).1 j)
    simpa [e] using this
  · have g i x : dist (e i) x = 1 - x.1 i := (K _ x x).1 _ (by simp [e])
    have d i j (h : i ≠ j := by omega) : dist (f (e i)) (f (e j)) = 1 := by simp [f.dist_eq, g, e, h.symm]
    choose τ t using fun i => (K _ _ _).2 (d i (i + 1)) (d i (i + 2)) (d _ _)
    have u x i : (f x).1 (τ i) = x.1 i := by linarith [f.dist_eq (e i) x, (K _ (f x) x).1 _ (t i), g i x]
    let σ := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 fun i j h => by
      have := u (e i) j
      rw [← h, u] at this
      simpa [e] using this)
    exact ⟨σ, IsometryEquiv.ext fun x => Subtype.ext (funext fun j => (u x _).symm.trans (congrArg (f x).1 (σ.apply_symm_apply j)))⟩
