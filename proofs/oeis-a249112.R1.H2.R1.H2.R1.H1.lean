import OMAReductions.R_oeis_a249112_R1_H2_R1_H2_R1

-- Step oeis-a249112.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a249112.R1.H2.R1.H2.R1
-- H1 := ∀ n : ℕ, 351 ≤ n → n ≤ 16734 → ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime
namespace OMA.Oa249112s8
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
/-- Row test: a search for `a < b` below 197. -/
def r (n : ℕ) : Bool :=
  (List.range 197).any fun a => Nat.blt 0 a && pb (n + a * (a + 1) / 2) &&
    (List.range 197).any fun b => Nat.blt a b && pb (n + b * (b + 1) / 2)

lemma T0 : ((List.range 4096).all fun k => r (351 + k)) = true := by
  decide +kernel
lemma T1 : ((List.range 4096).all fun k => r (4447 + k)) = true := by
  decide +kernel
lemma T2 : ((List.range 4096).all fun k => r (8543 + k)) = true := by
  decide +kernel
lemma T3 : ((List.range 4096).all fun k => r (12639 + k)) = true := by
  decide +kernel
lemma T (n : ℕ) (h1 : 351 ≤ n) (h2 : n < 16735) : r n = true := by
  have key : ∀ a c : ℕ, ((List.range c).all fun k => r (a + k)) = true → a ≤ n → n < a + c →
      r n = true := by
    intro a c h ha hc
    have := List.all_eq_true.1 h (n - a) (List.mem_range.2 (by omega))
    rwa [show a + (n - a) = n by omega] at this
  rcases Nat.lt_or_ge n 4447 with g0 | g0
  · exact key _ _ T0 (by omega) (by omega)
  rcases Nat.lt_or_ge n 8543 with g1 | g1
  · exact key _ _ T1 (by omega) (by omega)
  rcases Nat.lt_or_ge n 12639 with g2 | g2
  · exact key _ _ T2 (by omega) (by omega)
  exact key _ _ T3 (by omega) (by omega)

end OMA.Oa249112s8

open OMA.Oa249112s8 in
theorem OMA.solution : OMA.R_oeis_a249112_R1_H2_R1_H2_R1.H1 := by
  intro n h1 h2
  have h := T n (by omega) (by omega)
  simp only [r, List.any_eq_true, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨a, -, ⟨h0, pa⟩, b, -, hab, pb'⟩ := h
  exact ⟨a, b, h0, hab, L pa, L pb'⟩
