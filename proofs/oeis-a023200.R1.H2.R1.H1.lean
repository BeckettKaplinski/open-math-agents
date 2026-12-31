import OMAReductions.R_oeis_a023200_R1_H2_R1

open OMA.S_oeis_a023200

instance omaDecS : DecidablePred (· ∈ S) := fun p => inferInstanceAs (Decidable (p.Prime ∧ (p + 4).Prime))

theorem OMA.solution : OMA.R_oeis_a023200_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a023200_R1_H2_R1.H1
  intro n _ hn
  subst hn
  have h1 : a 1 = 3 := by
    have h := Nat.nth_count (p := (· ∈ S)) (n := 3) (by decide)
    have hc : Nat.count (· ∈ S) 3 = 0 := by decide
    rw [hc] at h
    exact h
  have h2 : a 2 = 7 := by
    have h := Nat.nth_count (p := (· ∈ S)) (n := 7) (by decide)
    have hc : Nat.count (· ∈ S) 7 = 1 := by decide
    rw [hc] at h
    exact h
  rw [h1, h2]
  norm_num

