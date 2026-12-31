import OMAStatements.S_mo_186500_c2

open OMA.S_mo_186500_c2
open scoped Matrix.Norms.Frobenius

theorem OMA.solution : type_of% @OMA.S_mo_186500_c2.main := by
  classical
  intro n A B hA _ hRank _ hComm α hα
  have hn : 0 < n := by
    by_contra! h
    have hn0 : n = 0 := by omega
    subst n
    exact hComm (Subsingleton.elim _ _)
  let i : Fin n := ⟨0, hn⟩
  have fullRankInjective (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.rank = n) :
      Function.Injective M.mulVec := by
    have hdim := M.mulVecLin.finrank_range_add_finrank_ker
    rw [← Matrix.rank, hM, Module.finrank_pi, Fintype.card_fin] at hdim
    have hker : Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 0 := by omega
    exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker)
  have hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  let c := hH.eigenvalues i
  let v : Fin n → ℝ := (hH.eigenvectorBasis i).ofLp
  have hv : v ≠ 0 := by
    intro h
    apply hH.eigenvectorBasis.toBasis.ne_zero i
    exact @WithLp.ofLp_injective 2 (Fin n → ℝ) (hH.eigenvectorBasis i) 0 h
  have he : A.mulVec v = c • v := by
    simpa [c, v] using hH.mulVec_eigenvectorBasis i
  have hInj := fullRankInjective A hRank
  have hc : c ≠ 0 := by
    intro hc
    apply hv
    apply hInj
    simpa [hc] using he
  let Y : Matrix (Fin n) (Fin n) ℝ := c • 1
  let X := A - Y
  have hY : Y ≠ 0 := by
    intro h
    apply hc
    simpa [Y] using congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i i) h
  have hXY : Admissible A B α X Y := by
    refine ⟨by simp [X], hY, ?_, ?_⟩
    all_goals
      simp [Y, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
      positivity
  have hXv : X.mulVec v = 0 := by
    simp [X, Y, Matrix.sub_mulVec, Matrix.smul_mulVec, he]
  have hX : X.rank < n := by
    by_contra! h
    have heq : X.rank = n := le_antisymm (Matrix.rank_le_width X) h
    have hiX := fullRankInjective X heq
    exact hv (hiX (by simpa using hXv))
  let P : ℕ → Prop := fun k => ∃ X Y, Admissible A B α X Y ∧ X.rank = k
  have hP : ∃ k, P k := ⟨X.rank, X, Y, hXY, rfl⟩
  obtain ⟨U, V, hUV, hU⟩ := Nat.find_spec hP
  refine ⟨U, V, hUV, ?_, ?_⟩
  · rw [hU]
    exact lt_of_le_of_lt (Nat.find_min' hP ⟨X, Y, hXY, rfl⟩) hX
  · intro W Z hWZ
    rw [hU]
    exact Nat.find_min' hP ⟨W, Z, hWZ, rfl⟩
