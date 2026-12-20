import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H3_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H3_R1_H2_R1.H2 := fun a b h P hP he => by
  have h17 : 17 ∈ P := by
    have c : Nat.Coprime 17 (2 ^ (a + 1) * 1565001) :=
      (Nat.Coprime.pow_right _ (by norm_num)).mul_right (by norm_num)
    obtain ⟨z, hz, hd⟩ := ((by norm_num : Nat.Prime 17).prime.dvd_finset_prod_iff _).1
      (c.dvd_of_dvd_mul_left (by rw [← he, h]; exact ((dvd_mul_right 17 b).mul_right _).mul_right _))
    rwa [(Nat.prime_dvd_prime_iff_eq (by norm_num) (hP z hz)).1 hd]
  rw [← Finset.mul_prod_erase P (fun q => q + 1) h17, ← Finset.mul_prod_erase P (fun q => q) h17, h] at he
  linarith
