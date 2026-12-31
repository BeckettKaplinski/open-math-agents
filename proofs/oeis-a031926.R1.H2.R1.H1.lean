import OMAReductions.R_oeis_a031926_R1_H2_R1

open OMA.S_oeis_a031926

instance omaDecP : DecidablePred P := fun p =>
  decidable_of_iff (p.Prime ∧ (p + 8).Prime ∧ ∀ q < p + 8, p < q → ¬ q.Prime)
    (by unfold P; exact and_congr_right fun _ => and_congr_right fun _ =>
      ⟨fun h q h1 h2 => h q h2 h1, fun h q h2 h1 => h q h1 h2⟩)

theorem OMA.solution : OMA.R_oeis_a031926_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a031926_R1_H2_R1.H1
  intro n _ hn
  subst hn
  have h1 : a 1 = 89 := by
    have h := Nat.nth_count (p := P) (n := 89) (by decide +kernel)
    have hc : Nat.count P 89 = 0 := by decide +kernel
    rw [hc] at h
    exact h
  have h2 : a 2 = 359 := by
    have h := Nat.nth_count (p := P) (n := 359) (by decide +kernel)
    have hc : Nat.count P 359 = 1 := by decide +kernel
    rw [hc] at h
    exact h
  rw [h1, h2]
  norm_num

