import OMAReductions.R_oeis_a352298_R1

open OMA.S_oeis_a352298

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

set_option maxRecDepth 10000 in
theorem OMA.solution : OMA.R_oeis_a352298_R1.H1 := by
  let ws := [0, 0, 10, 22, 34, 48, 60, 78, 84, 90, 114, 144, 120, 168, 180, 234, 246,
             288, 240, 210, 324, 300, 360, 474, 330, 528, 576, 390, 462, 480, 420, 570, 510,
             672, 792, 756, 876, 714, 798, 690, 1038, 630, 1008, 930, 780, 960, 870, 924,
             900, 1134, 1434, 840, 990, 1302, 1080, 1230, 1518, 1050, 1140, 1386, 1290]
  have h : ∀ n ≤ 60, 2 ≤ n →
      let m := ws.getD n 0
      ((Finset.Icc 3 (m/2)).filter fun p => cert p ∧ cert (m-p)).card = n := by
    unfold ws
    decide +kernel
  intro n a b
  refine ⟨ws.getD n 0, ?_⟩
  refine Eq.trans ?_ (h n b a)
  unfold oddPrimeWays
  congr 1
  apply Finset.filter_congr
  intro p _
  simp [cert_iff]
