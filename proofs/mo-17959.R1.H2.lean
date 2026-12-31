import OMAReductions.R_mo_17959_R1
import Mathlib.Algebra.BigOperators.Ring.Finset

-- Step mo-17959.R1.H2: hypothesis H2 of reduction mo-17959.R1
-- Credit: @PythonProgrammer77
-- H2 := ∀ (n : ℕ) (w : Fin n → ℚ), ∃ L : (Fin n → ℚ) →ₗ[ℚ] ℚ,     ∀ u, L (Pi.single u 1) = w u

theorem OMA.solution : OMA.R_mo_17959_R1.H2 := by
  intro n w
  let L : (Fin n → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun x => ∑ i, x i * w i
      map_add' := by
        intro x y
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro t x
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
  refine ⟨L, fun u => ?_⟩
  change (∑ i, (Pi.single u (1 : ℚ) : Fin n → ℚ) i * w i) = w u
  rw [Finset.sum_eq_single u]
  · simp
  · intro i _ hi
    simp [Pi.single_apply, hi]
  · simp
