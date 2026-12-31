import OMAReductions.R_oeis_a077028_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a077028.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a077028.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- H1 := ∀ n : ℕ, 1799 < n → n ≤ 2099 → n ≠ 0 → n ≠ 1 → n ≠ 6 → n ≠ 30 → n ≠ 54 → ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * (n - k) + 1)
namespace OMA.Oa077028x16
/-- `n` is below `(K + 1) ^ 2` and coprime to `K !`. -/
def g (K n : ℕ) : Bool :=
  Nat.blt n ((K + 1) ^ 2) && Nat.beq (n.gcd K.factorial) 1
lemma G {K n : ℕ} (h1 : 1 < n) (h : g K n = true) : n.Prime := by
  simp only [g, Bool.and_eq_true, Nat.blt_eq] at h
  refine Nat.prime_def_le_sqrt.2 ⟨h1, fun m a b d => ?_⟩
  have hb := Nat.le_sqrt.1 b
  have h3 := Nat.dvd_gcd d (Nat.dvd_factorial (by omega) (by nlinarith [h.1] : m ≤ K))
  rw [Nat.eq_of_beq_eq_true h.2, Nat.dvd_one] at h3
  omega
/-- A sound primality test; it finds the primes below 390625. -/
def pb (n : ℕ) : Bool :=
  Nat.blt 1 n && (g 624 n || g 24 n || g 4 n || g 1 n)
lemma L {n : ℕ} (h : pb n = true) : n.Prime := by
  simp only [pb, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at h
  obtain ⟨h1, h⟩ := h
  rcases h with ((h | h) | h) | h <;> exact G h1 h
/-- Row test: a bounded search for the witness. -/
def r (n : ℕ) : Bool :=
  (List.range 103).any fun d =>
    Nat.ble ((d)) (n) && pb ((d) * (n - (d)) + 1)

lemma T0 : ((List.range 300).all fun k => r (1800 + k)) = true := by
  decide +kernel
lemma T (n : ℕ) (h1 : 1800 ≤ n) (h2 : n < 2100) : r n = true := by
  have key : ∀ a c : ℕ, ((List.range c).all fun k => r (a + k)) = true → a ≤ n → n < a + c →
      r n = true := by
    intro a c h ha hc
    have := List.all_eq_true.1 h (n - a) (List.mem_range.2 (by omega))
    rwa [show a + (n - a) = n by omega] at this
  exact key _ _ T0 (by omega) (by omega)

end OMA.Oa077028x16

open OMA.Oa077028x16 in
theorem OMA.solution : OMA.R_oeis_a077028_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n h1 h2 h3 h4 h5 h6 h7
  have hr := T n (by omega) (by omega)
  simp only [r, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq] at hr
  obtain ⟨d, -, ⟨c0, c1⟩⟩ := hr
  exact ⟨d, c0, L c1⟩
