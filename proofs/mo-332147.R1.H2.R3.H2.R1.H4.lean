import OMAReductions.R_mo_332147_R1_H2_R3_H2_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).
theorem OMA.solution : OMA.R_mo_332147_R1_H2_R3_H2_R1.H4 := by
  intro p hp hp2 d a ha k instK instP u h0 hu hv
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  have htwo : (2 : k) ≠ 0 := by
    have := mt (CharP.cast_eq_zero_iff k p 2).mp (Nat.not_dvd_of_pos_of_lt (by decide) hp2)
    norm_num at this
    exact this
  have hneg : (1 : k) ≠ -1 := by
    intro h
    apply htwo
    linear_combination h
  let ι := ZMod.castHom (dvd_refl p) k
  have hd : (d : ZMod p) ≠ 0 := by
    intro h
    have hh := congrArg ι h
    rw [map_intCast, map_zero, ←hu] at hh
    exact (pow_ne_zero 2 h0) hh
  have hodd := hp.out.eq_two_or_odd.resolve_left (by omega)
  have he : (legendreSym p d : k) = (a : k) := by
    have h := congrArg ι (legendreSym.eq_pow p d)
    rw [map_intCast, map_pow, map_intCast, ←hu, ←pow_mul] at h
    apply mul_right_cancel₀ h0
    rw [h, ← pow_succ, show 2 * (p / 2) + 1 = p by omega, hv]
  rcases legendreSym.eq_one_or_neg_one p hd with heq|heq <;>
    rcases ha with rfl|rfl <;> simp_all
