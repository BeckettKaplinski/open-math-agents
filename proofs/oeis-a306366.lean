import OMAStatements.S_oeis_a306366

theorem OMA.solution : type_of% @OMA.S_oeis_a306366.main := by
  intro K p q a hv hK hp1 hp _ hd hq1 hq ha n hn
  have H (j : ℕ) : 1 ≤ p (j + 1) ∧ K (p (j + 1)) = j % 2 + 1 ∧
      q (j + 1) = j + j / 2 + 1 := by
    induction j with
    | zero => simp [hp1, hK, hq1]
    | succ j ih =>
      have := hp (j + 1) (by omega)
      have := hv (p (j + 1 + 1)) (by omega)
      have := hd (j + 1) (by omega)
      have := hq (j + 1) (by omega)
      omega
  obtain ⟨J, e⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ (2*n+2)/3 by omega)
  rw [e]
  exact ha (J + 1) (by omega) n (by have := H J; omega) (by have := H (J+1); omega)
