import OMAReductions.R_Erdos128_erdos_128_R1_H2_R3_H1_R1_H2_R2_H2_R1

-- Reuse the maximum-removal idea of the preceding proof. Charge only
-- the selected subset against the removed maximum. No division is needed.

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R1_H2_R2_H2_R1.H1 := by
  classical
  intro V B w s hs
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    rcases hs.eq_or_lt with e | h
    · exact ⟨B, Finset.Subset.refl _, e.symm, by rw [e]⟩
    obtain ⟨a, ha, hm⟩ := Finset.exists_max_image B w
      (Finset.card_pos.mp (Nat.zero_le s |>.trans_lt h))
    have size := Finset.card_erase_add_one ha
    obtain ⟨T, ht, hc, hb⟩ := ih _ (Finset.erase_ssubset ha) (by omega)
    have sub := ht.trans (Finset.erase_subset a B)
    refine ⟨T, sub, hc, ?_⟩
    have top : ∑ v ∈ T, w v ≤ s * w a := by
      simpa [hc] using
        (Finset.sum_le_sum (s := T) fun v hv => hm v (sub hv))
    rw [← size, Nat.succ_mul, ← Finset.sum_erase_add B w ha, Nat.mul_add]
    exact Nat.add_le_add hb top
