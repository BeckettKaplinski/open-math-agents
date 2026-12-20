import OMAReductions.R_oeis_a281312_R1
import Mathlib
-- Step oeis-a281312.R1.H2: hypothesis H2 of reduction oeis-a281312.R1
-- Credit: @ehsanmok

theorem OMA.solution : OMA.R_oeis_a281312_R1.H2 := fun p h => by
  rcases Nat.lt_or_ge p 3 with s | s
  · interval_cases p <;> decide
  have e := LucasLehmer.norm_num_ext.sModNat_eq_sMod p (p - 2) (by omega)
  have r := LucasLehmer.residue_eq_zero_iff_sMod_eq_zero p (by omega)
  rw [← ((by decide +kernel : ∀ p ≤ 127, p < 3 ∨
    (LucasLehmer.norm_num_ext.sModNat (2 ^ p - 1) (p - 2) = 0 ↔
      p ∈ ({2, 3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127} : Finset ℕ))) p h).resolve_left (by omega)]
  exact ⟨fun hp => by
      have := r.1 (lucas_lehmer_necessity p s hp)
      rw [← e] at this
      exact_mod_cast this,
    fun hs => lucas_lehmer_sufficiency p (by omega) (r.2 (by rw [← e, hs]; rfl))⟩
