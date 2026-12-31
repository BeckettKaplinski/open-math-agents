import OMAStatements.S_oeis_a126360
import Mathlib

open Finset Matrix PowerSeries OMA.S_oeis_a126360 in
theorem OMA.solution : type_of% @OMA.S_oeis_a126360.main := by
  have c : adjacency *ᵥ (adjacency *ᵥ (adjacency *ᵥ ones)) =
      (4:ℤ) • (adjacency *ᵥ (adjacency *ᵥ ones)) - (3:ℤ) • (adjacency *ᵥ ones) - ones := by decide
  have R (m : ℕ) : a (m+4) = 4 * a (m+3) - 3 * a (m+2) - a (m+1) := by
    simp only [a, pow_succ, ← mulVec_mulVec, c, mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, sum_sub_distrib, ← mul_sum]
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact R k
  · ext (_ | _ | _ | _ | m) <;>
      simp only [denominator, numerator, generating, add_mul, sub_mul, mul_assoc,
        map_add, map_sub, map_neg, coeff_C_mul] <;>
      simp (disch := omega) [coeff_X_pow_mul', coeff_succ_X_mul, coeff_X, coeff_X_pow,
        coeff_one, Nat.reduceSubDiff] <;> try decide
    linarith [R m]
