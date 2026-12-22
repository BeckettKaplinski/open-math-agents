import OMAReductions.R_oeis_a377178_R1_H2_R1
import Mathlib

open Filter

theorem OMA.solution :
    OMA.R_oeis_a377178_R1_H2_R1.H1 := by
  intro ε hε
  refine ⟨0, fun B _ => eventually_atTop.mpr ⟨2, fun N hN => ?_⟩⟩
  let P : Finset ℕ := (Finset.range (N + 1)).filter Nat.Prime
  have hP_set : (P : Set ℕ) = {p : ℕ | p ≤ N ∧ p.Prime} := by
    ext p
    simp [P, Nat.lt_succ_iff]
  have hle_ncard :
      Set.ncard {p : ℕ | p ≤ N ∧ p.Prime ∧ ∃ u : ZMod p,
        2 * u = ((9 : ℤ) : ZMod p) ∧ orderOf u ∣ p - 1 ∧
        ∃ q : ℕ, q.Prime ∧ B < q ∧ q ∣ (p - 1) / orderOf u} ≤ P.card := by
    calc _ ≤ Set.ncard {p : ℕ | p ≤ N ∧ p.Prime} :=
          Set.ncard_le_ncard (fun p hp => ⟨hp.1, hp.2.1⟩)
            (by rw [← hP_set]; exact P.finite_toSet)
      _ = P.card := by rw [← hP_set, Set.ncard_coe_finset]
  have hpc : P.card = Nat.primeCounting N := by
    simp only [P, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  rw [hpc] at hle_ncard
  have hle_r :
      (Set.ncard {p : ℕ | p ≤ N ∧ p.Prime ∧ ∃ u : ZMod p,
        2 * u = ((9 : ℤ) : ZMod p) ∧ orderOf u ∣ p - 1 ∧
        ∃ q : ℕ, q.Prime ∧ B < q ∧ q ∣ (p - 1) / orderOf u} : ℝ) ≤
      (Nat.primeCounting N : ℝ) := by exact_mod_cast hle_ncard
  have h1 : (Set.ncard {p : ℕ | p ≤ N ∧ p.Prime ∧ ∃ u : ZMod p,
        2 * u = ((9 : ℤ) : ZMod p) ∧ orderOf u ∣ p - 1 ∧
        ∃ q : ℕ, q.Prime ∧ B < q ∧ q ∣ (p - 1) / orderOf u} : ℝ) /
      (Nat.primeCounting N : ℝ) ≤ 1 :=
    div_le_one_of_le₀ hle_r (Nat.cast_nonneg _)
  exact h1.trans hε
