import OMAReductions.R_oeis_a240708_R1_H2_R1_H2_R1

-- Step oeis-a240708.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a240708.R1.H2.R1.H2.R1
-- H1 := ∀ n : ℕ, 450 < n → n ≤ 6000 → ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2*n
namespace OMA.Oa240708qk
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
/-- A sound test for membership in A240699: `p` and one of `p + 2`, `p + 4`, `p + 6` are prime. -/
def a (p : ℕ) : Bool := pb p && (pb (p + 2) || pb (p + 4) || pb (p + 6))
lemma A {p : ℕ} (h : a p = true) : OMA.S_oeis_a240708.IsA240699 p := by
  simp only [a, Bool.and_eq_true, Bool.or_eq_true] at h
  refine ⟨L h.1, ?_⟩
  rcases h.2 with (h2 | h2) | h2
  · exact ⟨2, by simp, Or.inl (L h2)⟩
  · exact ⟨4, by simp, Or.inl (L h2)⟩
  · exact ⟨6, by simp, Or.inl (L h2)⟩
/-- Small members of A240699 for the search. -/
def P : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 97, 101, 103, 107, 109, 127, 131, 137, 149, 151, 157, 163, 167, 173, 179, 191, 193, 197, 223, 227, 229, 233, 239, 251, 257, 263, 269, 271, 277, 281, 307, 311, 313, 331, 347, 349, 353, 367, 373, 379, 383, 397, 419, 431, 433, 439, 443, 457, 461, 463, 487, 499, 503, 521, 541, 557, 563, 569, 571, 587, 593, 599, 601, 607, 613, 617, 641, 643, 647, 653, 659, 673, 677, 727, 733, 739, 751, 757, 769, 809, 821, 823, 827, 853, 857, 859, 877, 881, 883, 907, 937, 941, 947, 967, 971, 977, 991, 1009]
lemma PP : P.all a = true := by decide +kernel
/-- Row test: a `p` of the list below `2 * n` with `2 * n - p` in A240699. -/
def r (n : ℕ) : Bool := P.any fun p => Nat.blt p (2 * n) && a (2 * n - p)

lemma T0 : ((List.range 700).all fun k => r (451 + k)) = true := by
  decide +kernel
lemma T1 : ((List.range 700).all fun k => r (1151 + k)) = true := by
  decide +kernel
lemma T2 : ((List.range 700).all fun k => r (1851 + k)) = true := by
  decide +kernel
lemma T3 : ((List.range 700).all fun k => r (2551 + k)) = true := by
  decide +kernel
lemma T4 : ((List.range 700).all fun k => r (3251 + k)) = true := by
  decide +kernel
lemma T5 : ((List.range 700).all fun k => r (3951 + k)) = true := by
  decide +kernel
lemma T6 : ((List.range 700).all fun k => r (4651 + k)) = true := by
  decide +kernel
lemma T7 : ((List.range 650).all fun k => r (5351 + k)) = true := by
  decide +kernel
lemma T (n : ℕ) (h1 : 451 ≤ n) (h2 : n < 6001) : r n = true := by
  have key : ∀ a c : ℕ, ((List.range c).all fun k => r (a + k)) = true → a ≤ n → n < a + c →
      r n = true := by
    intro a c h ha hc
    have := List.all_eq_true.1 h (n - a) (List.mem_range.2 (by omega))
    rwa [show a + (n - a) = n by omega] at this
  rcases Nat.lt_or_ge n 1151 with g0 | g0
  · exact key _ _ T0 (by omega) (by omega)
  rcases Nat.lt_or_ge n 1851 with g1 | g1
  · exact key _ _ T1 (by omega) (by omega)
  rcases Nat.lt_or_ge n 2551 with g2 | g2
  · exact key _ _ T2 (by omega) (by omega)
  rcases Nat.lt_or_ge n 3251 with g3 | g3
  · exact key _ _ T3 (by omega) (by omega)
  rcases Nat.lt_or_ge n 3951 with g4 | g4
  · exact key _ _ T4 (by omega) (by omega)
  rcases Nat.lt_or_ge n 4651 with g5 | g5
  · exact key _ _ T5 (by omega) (by omega)
  rcases Nat.lt_or_ge n 5351 with g6 | g6
  · exact key _ _ T6 (by omega) (by omega)
  exact key _ _ T7 (by omega) (by omega)

end OMA.Oa240708qk

open OMA.Oa240708qk in
theorem OMA.solution : OMA.R_oeis_a240708_R1_H2_R1_H2_R1.H1 := by
  intro n h1 h2
  have h := T n (by omega) (by omega)
  simp only [r, List.any_eq_true, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨p, hp, hlt, h⟩ := h
  exact ⟨p, 2 * n - p, A (List.all_eq_true.1 PP p hp), A h, by omega⟩
