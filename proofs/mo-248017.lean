import OMAStatements.S_mo_248017

-- Idea: a cubic form is a combination of products X a * X b * X c. Each variable restricts to a linear form with coefficient
-- vector u, u i homogeneous of degree weight i, so a product with some index at least 2 gives X 2 times a rank one form;
-- the matrix is symmetrized only at the end. Uniqueness is polarization.

open OMA.S_mo_248017 MvPolynomial

theorem inj {Q P : Matrix (Fin 3) (Fin 3) BaseRing} (a : Q.transpose = Q) (b : P.transpose = P) (h : quadratic Q = quadratic P) : Q = P := by
  have k v := congr(eval v $h)
  have a i j := congr($a i j)
  have b i j := congr($b i j)
  simp [quadratic, Fin.sum_univ_three] at k a b
  ext1 i j
  have p := k (Pi.single i 1 + Pi.single j 1)
  have q := k (Pi.single i 1)
  have r := k (Pi.single j 1)
  apply mul_left_cancel₀ (two_ne_zero' BaseRing)
  fin_cases i <;> fin_cases j <;> simp at p q r ⊢ <;> grind

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_248017.main := by
  refine ⟨fun F h l => ?_, fun Q h => ?_, fun Q P t => by simp [Matrix.det_mul]; ring⟩
  · let φ : MvPolynomial (Fin 2) ℂ →+* FiberRing := eval₂Hom (C.comp C) ![X 0, X 1]
    have ⟨Q, q, r⟩ : ∃ Q, restrictToPlane F = X 2 * quadratic Q + φ (restrictToLine F) ∧ ∀ i j, (Q i j).IsHomogeneous (1 + weight i + weight j) := by
      clear l
      rw [← mem_homogeneousSubmodule, ← homogeneousSubmodule_one_pow, homogeneousSubmodule_one_eq_span_X, pow_three, Submodule.span_mul_span, Submodule.span_mul_span] at h
      induction h using Submodule.span_induction with
      | zero => exact ⟨0, by simp [quadratic], fun _ _ => isHomogeneous_zero ..⟩
      | add x y _ _ h k =>
        have ⟨Q, q, r⟩ := h
        have ⟨P, p, s⟩ := k
        exact ⟨Q + P, by simp [quadratic, q, p, add_mul, Finset.sum_add_distrib]; ring, fun i j => (r i j).add (s i j)⟩
      | smul c x _ h =>
        have ⟨Q, q, r⟩ := h
        have e : restrictToPlane (C c) = C (C c) := eval₂_C ..
        have f : φ (restrictToLine (C c)) = C (C c) := by simp [φ, restrictToLine]
        exact ⟨fun i j => C c * Q i j, by simp [quadratic, q, smul_eq_C_mul, Fin.sum_univ_three, e, f]; ring, fun i j => (r i j).C_mul c⟩
      | mem x h =>
        obtain ⟨_, ⟨a, rfl⟩, _, ⟨_, ⟨b, rfl⟩, _, ⟨c, rfl⟩, rfl⟩, rfl⟩ := h
        have K a : ∃ u : Fin 3 → BaseRing, restrictToPlane (X a) = ∑ i, C (u i) * X i ∧ (∀ i, (u i).IsHomogeneous (weight i)) ∧
            (φ (restrictToLine (X a)) = restrictToPlane (X a) ∨ restrictToLine (X a) = 0 ∧ ∃ i, restrictToPlane (X a) = X 2 * C (X i)) := by
          obtain rfl | rfl | ⟨i, rfl⟩ : a = 0 ∨ a = 1 ∨ ∃ i : Fin 3, a = i.succ.succ := by decide +revert
          · exact ⟨Pi.single 0 1, by simp [restrictToPlane, Fin.sum_univ_three], fun j => by fin_cases j <;> simp [isHomogeneous_zero, isHomogeneous_one, weight], .inl (by simp [φ, restrictToPlane, restrictToLine])⟩
          · have e : restrictToPlane (X 1) = X 1 := eval₂_X ..
            have f : restrictToLine (X 1) = X 1 := eval₂_X ..
            exact ⟨Pi.single 1 1, by simp [e, Fin.sum_univ_three], fun j => by fin_cases j <;> simp [isHomogeneous_zero, isHomogeneous_one, weight], .inl (by simp [φ, e, f])⟩
          · exact ⟨Pi.single 2 (X i), by simp [restrictToPlane, Fin.sum_univ_three, mul_comm], fun j => by fin_cases j <;> simp [isHomogeneous_zero, isHomogeneous_X, weight], .inr ⟨by simp [restrictToLine], i, by simp [restrictToPlane]⟩⟩
        have ⟨u, p, r, h⟩ := K a
        have ⟨v, q, s, k⟩ := K b
        have ⟨w, o, t, l⟩ := K c
        obtain h | ⟨h, i, e⟩ := h
        · obtain k | ⟨k, i, e⟩ := k
          · obtain l | ⟨l, i, e⟩ := l
            · exact ⟨0, by simp [quadratic, h, k, l], fun _ _ => isHomogeneous_zero ..⟩
            · exact ⟨fun j k => X i * u j * v k, by simp [l, e, p, q, quadratic, Fin.sum_univ_three]; ring, fun j k => ((isHomogeneous_X ..).mul (r j)).mul (s k)⟩
          · exact ⟨fun j k => X i * u j * w k, by simp [k, e, p, o, quadratic, Fin.sum_univ_three]; ring, fun j k => ((isHomogeneous_X ..).mul (r j)).mul (t k)⟩
        · exact ⟨fun j k => X i * v j * w k, by simp [h, e, q, o, quadratic, Fin.sum_univ_three]; ring, fun j k => ((isHomogeneous_X ..).mul (s j)).mul (t k)⟩
    let S := (C (1 / 2) : BaseRing) • (Q + Q.transpose)
    have z : quadratic S = quadratic Q := by
      have : (C (C (1 / 2)) : FiberRing) * 2 = 1 := by
        rw [← map_ofNat (C.comp C)]
        simp [← C_mul]
      simp [quadratic, Fin.sum_univ_three, S] at this ⊢
      grind
    rw [l, map_zero, add_zero, ← z] at q
    have c : S.transpose = S := by simp [S, add_comm]
    exact ⟨S, ⟨c, q, fun i j => ((r i j).add (by simpa [add_right_comm] using r j i)).C_mul _⟩, fun P ⟨a, b, _⟩ => inj a c (by simpa [q] using b.symm)⟩
  · have m a b c := ((h 0 a).mul (h 1 b)).mul (h 2 c)
    have : Q.det.IsHomogeneous 5 := by
      rw [Matrix.det_fin_three]
      exact (((((m 0 1 2).sub (m 0 2 1)).sub (m 1 0 2)).add (m 1 2 0)).add (m 2 0 1)).sub (m 2 1 0)
    exact ⟨this, this.totalDegree⟩
