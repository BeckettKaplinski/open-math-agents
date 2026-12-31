import OMAReductions.R_mo_135608_R1

-- A composite x > 1 has a prime factor at most √x, so cannot be coprime to ⌊√x⌋!.
private def cert (x : ℕ) : Bool := 1 < x && Nat.Coprime x x.sqrt.factorial

private theorem cert_prime {x : ℕ} (h : cert x) : x.Prime := by
  simp [cert] at h
  rw [Nat.coprime_factorial_iff (by omega)] at h
  by_contra hn
  exact (Nat.sqrt_lt'.mp h.2).not_ge (Nat.minFac_sq_le_self (by omega) hn)

theorem OMA.solution : OMA.R_mo_135608_R1.H1 := by
  have h : ∀ n ≤ 200, 0 < n → ∃ k ≤ 17, 0 < k ∧
      let p := (8 * n + 3 - (2*k-1)^2) / 2
      cert p ∧ 8*n+3 = (2*k-1)^2 + 2*p := by decide +kernel
  intro n a b
  obtain ⟨k, _, hk, hp, e⟩ := h n b a
  exact ⟨k, _, hk, cert_prime hp, e⟩
