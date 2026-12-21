import OMAReductions.R_OeisA238568_conjecture_3_R2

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


private def pc (n : ℕ) := Nat.count (fun p => cert p) (n + 1)

private theorem pc_eq (n : ℕ) : pc n = Nat.primeCounting n := by
  unfold pc Nat.primeCounting Nat.primeCounting'
  simp only [Nat.count_eq_card_filter_range]
  congr 1
  apply Finset.filter_congr
  intro p _
  exact cert_iff p

set_option maxRecDepth 10000 in
theorem OMA.solution : OMA.R_OeisA238568_conjecture_3_R2.H1 := by
  have h : ∀ n ≤ 100, 6 < n → ∃ k ≤ 24,
      0 < k ∧ k < n ∧ cert (n ^ 2 + pc (k * n) - 1) := by decide +kernel
  intro n a b
  obtain ⟨k, _, u, v, e⟩ := h n b a
  rw [pc_eq] at e
  exact ⟨k, u, v, cert_prime e⟩
