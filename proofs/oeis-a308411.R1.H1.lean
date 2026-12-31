import OMAReductions.R_oeis_a308411_R1

open OMA.S_oeis_a308411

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



private def primeAt (i : ℕ) := ((List.range 270).filter cert).getD i 0

private theorem prime_eq (m : ℕ) (hm : m ≤ 57) : pr m = primeAt (m-1) := by
  have t : ∀ i < 57, cert (primeAt i) ∧ Nat.count (fun p => cert p) (primeAt i) = i := by decide +kernel
  obtain ⟨hp, hc⟩ := t (m-1) (by omega)
  have e : Nat.count Nat.Prime (primeAt (m-1)) = m - 1 := by
    refine Eq.trans ?_ hc
    simp only [Nat.count_eq_card_filter_range]
    congr 1
    apply Finset.filter_congr
    intro p _
    exact (cert_iff p).symm
  exact (congrArg (Nat.nth Nat.Prime) e.symm).trans (Nat.nth_count (cert_prime hp))

set_option maxRecDepth 10000 in
theorem OMA.solution : OMA.R_oeis_a308411_R1.H1 := by
  have h : ∀ n ≤ (225 : ℕ), 1 < n →
      ∃ k ≤ 57, 0 < k ∧ ∃ i ≤ 7, ∃ j ≤ 4,
        (n : ℤ) = 2 ^ i * 3 ^ j +
          ∑ m ∈ Finset.Icc 1 k, (-1) ^ (k - m) * (primeAt (m-1) : ℤ) := by decide +kernel
  intro n a b
  obtain ⟨k, hk, hp, i, _, j, _, e⟩ := h n b a
  refine ⟨i, j, k, hp, e.trans ?_⟩
  unfold s
  congr 1
  apply Finset.sum_congr rfl
  intro m hm
  rw [prime_eq m ((Finset.mem_Icc.mp hm).2.trans hk)]
