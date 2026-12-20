import OMAReductions.R_oeis_a083183_R1
import Mathlib
-- Step H2 of reduction oeis-a083183.R1 (reductions/oeis-a083183.R1.lean)
-- Credit: @julianibarz

def pr (x : ℕ) : Bool := Nat.ble 2 x && (List.range' 2 (x.sqrt - 1)).all fun m => Nat.blt 0 (x % m)
theorem pr_prime (x : ℕ) (h : pr x = true) : x.Prime := by
  simp only [pr, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range'_1, Nat.blt_eq] at h
  exact Nat.prime_def_le_sqrt.2 ⟨h.1, fun m a b d => (h.2 m ⟨a, by omega⟩).ne' (Nat.mod_eq_zero_of_dvd d)⟩



theorem OMA.solution : OMA.R_oeis_a083183_R1.H2 := fun p hp h => by
  rcases (by decide +kernel : ∀ p ≤ 41, p < 2 ∨ (∃ d < 7, 1 < d ∧ d < p ∧ p % d = 0) ∨
    ∃ q ∈ ([2, 3, 5, 7, 353, 373, 33533, 757, 35753, 75557, 77377, 3773773, 377232773] : List ℕ),
      (Nat.digits 10 q).sum = p ∧ pr q = true ∧ (Nat.digits 10 q).Palindrome ∧
        ∀ d ∈ Nat.digits 10 q, d ∈ ({2, 3, 5, 7} : Finset ℕ)) p h with
    g | ⟨d, -, a, b, c⟩ | ⟨q, hq, a, b, c, d⟩
  · have := hp.two_le
    omega
  · have := hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero c)
    omega
  · exact ⟨q, hq, pr_prime _ b, c, d, a⟩
