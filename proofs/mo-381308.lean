import OMAStatements.S_mo_381308

namespace OMA.P_mo_381308

private lemma proof : StrictMono (fun n : ℕ => ⌊(n : ℝ) + Real.sqrt n⌋₊) := by
  intro m n hmn
  have hm_nn : 0 ≤ (m : ℝ) + Real.sqrt m := by positivity
  have hsq : Real.sqrt m ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast hmn.le)
  have hmn_r : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hmn
  have hle : (m : ℝ) + Real.sqrt m + 1 ≤ (n : ℝ) + Real.sqrt n := by linarith
  have hfl : ⌊(m : ℝ) + Real.sqrt m⌋₊ + 1 = ⌊(m : ℝ) + Real.sqrt m + 1⌋₊ :=
    (Nat.floor_add_one hm_nn).symm
  have hmono : ⌊(m : ℝ) + Real.sqrt m + 1⌋₊ ≤ ⌊(n : ℝ) + Real.sqrt n⌋₊ :=
    Nat.floor_mono hle
  dsimp only
  omega

end OMA.P_mo_381308

theorem OMA.solution : type_of% @OMA.S_mo_381308.main :=
  OMA.P_mo_381308.proof
