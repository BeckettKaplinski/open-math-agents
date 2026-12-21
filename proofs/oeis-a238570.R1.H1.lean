import OMAReductions.R_oeis_a238570_R1

-- A composite x > 1 has a prime factor at most √x, so cannot be coprime to ⌊√x⌋!.
private def cert (x : ℕ) : Bool := 1 < x && Nat.Coprime x x.sqrt.factorial

private theorem cert_prime {x : ℕ} (h : cert x) : x.Prime := by
  simp [cert] at h
  rw [Nat.coprime_factorial_iff (by omega)] at h
  by_contra hn
  exact h.2.not_ge (Nat.le_sqrt.mpr (by simpa [sq] using Nat.minFac_sq_le_self (by omega) hn))

private theorem cert_iff (x : ℕ) : cert x ↔ x.Prime := by
  refine ⟨cert_prime, fun h => ?_⟩
  simp only [cert, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨h.one_lt, h.coprime_factorial_of_lt (Nat.sqrt_lt_self h.one_lt)⟩


private def pc (n : ℕ) := Nat.count (fun p => cert p) (n ^ 2 + 1)

private theorem pc_eq (n : ℕ) : pc n = Nat.primeCounting (n ^ 2) := by
  unfold pc Nat.primeCounting Nat.primeCounting'
  simp only [Nat.count_eq_card_filter_range]
  congr 1
  apply Finset.filter_congr
  intro p _
  exact cert_iff p

set_option maxRecDepth 10000 in
theorem OMA.solution : OMA.R_oeis_a238570_R1.H1 := by
  have h : ∀ n ≤ 60, 1 < n → ∃ k < n, 0 < k ∧
      cert (pc (k+1) - pc k) ∧ cert (pc n - pc k) := by decide +kernel
  intro n a b
  obtain ⟨k, hk, hp, u, v⟩ := h n a b
  simp only [pc_eq] at u v
  exact ⟨k, hp, hk, cert_prime u, cert_prime v⟩
