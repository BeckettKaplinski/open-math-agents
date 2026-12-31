import OMAReductions.R_OeisA219791_conjecture_1_R1_H1_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9fcfdf1cd21faec4409e96c8e191c42b1012f1c5/reductions/oeis-a261625.R1.H2.R1.lean#L21-L27 (via LTS Wiki)
-- A composite x > 1 has a prime factor at most √x, so cannot be coprime to ⌊√x⌋!.
private def cert (x : ℕ) : Bool := 1 < x && Nat.Coprime x x.sqrt.factorial

private theorem cert_prime {x : ℕ} (h : cert x) : x.Prime := by
  simp [cert] at h
  rw [Nat.coprime_factorial_iff (by omega)] at h
  by_contra hn
  exact (Nat.sqrt_lt'.mp h.2).not_ge (Nat.minFac_sq_le_self (by omega) hn)

set_option maxRecDepth 30000 in
theorem OMA.solution : OMA.R_OeisA219791_conjecture_1_R1_H1_R1.H1 := by
  have h : ∀ n ≤ 500, 0 < n ∧ n ≠ 1 ∧ n ≠ 6 ∧ n ≠ 16 ∧ n ≠ 24 →
      ∃ x ≤ 50, 1 ≤ x ∧ x ≤ n / 2 ∧ cert ((x * (n - x)) ^ 2 + 1) := by decide +kernel
  intro n a b c d e f
  obtain ⟨_, _, u, v, p⟩ := h n f ⟨a, b, c, d, e⟩
  exact Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨u, v⟩, cert_prime p⟩⟩
