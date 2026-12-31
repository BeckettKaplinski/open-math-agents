import OMAReductions.R_mo_218298_R1_H1_R1

-- Step mo-218298.R1.H1.R1.H1: hypothesis H1 of reduction mo-218298.R1.H1.R1
-- Credit: @PythonProgrammer77
-- Source: https://mathoverflow.net/questions/218298
-- The depressed normal forms and quadratic extension lemma are from
-- the parent reduction by @pmaster (PR #169642).
open Polynomial OMA.R_mo_218298_R1_H1_R1

theorem OMA.solution : OMA.R_mo_218298_R1_H1_R1.H1 := by
  intro f g mf irf mg irg df dg cf cg
  obtain ⟨α, ha⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure ℚ) f
    (fun h => by have := natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h); omega)
  obtain ⟨β, hb⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure ℚ) g
    (fun h => by have := natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h); omega)
  have ma : minpoly ℚ α = f := (minpoly.eq_of_irreducible_of_monic irf ha mf).symm
  have mb : minpoly ℚ β = g := (minpoly.eq_of_irreducible_of_monic irg hb mg).symm
  have ia : IsIntegral ℚ α := ⟨f,mf,ha⟩
  have ib : IsIntegral ℚ β := ⟨g,mg,hb⟩
  have na : α ≠ 0 := by
    intro e
    rw [← ma,e,minpoly.zero,natDegree_X] at df
    contradiction
  have nb : β ≠ 0 := by
    intro e
    rw [← mb,e,minpoly.zero,natDegree_X] at dg
    contradiction
  have outside : α ∉ IntermediateField.adjoin ℚ ({β} : Set (AlgebraicClosure ℚ)) := by
    intro inside
    have h := IntermediateField.finrank_dvd_of_le_right
      (IntermediateField.adjoin_simple_le_iff.mpr inside)
    rw [IntermediateField.adjoin.finrank ia, IntermediateField.adjoin.finrank ib,
      ma,mb,df,dg] at h
    exact (by decide : ¬ (2:ℕ) ∣ 3) h
  let a := f.coeff 0
  let p := g.coeff 1
  let q := g.coeff 0
  let ι := algebraMap ℚ (AlgebraicClosure ℚ)
  have aq : a*q ≠ 0 := by
    dsimp only [a,q]
    rw [← ma, ← mb]
    exact mul_ne_zero (minpoly.coeff_zero_ne_zero ia na) (minpoly.coeff_zero_ne_zero ib nb)
  have ha2 : α^2 + ι a = 0 := by
    have h := ha
    rw [depressed_quad_eq mf df cf] at h
    simpa [ι,a] using h
  have hb3 : β^3 + ι p * β + ι q = 0 := by
    have h := hb
    rw [depressed_cubic_eq mg dg cg] at h
    simpa [ι,p,q] using h
  let γ := β * α
  -- The cubic relation gives γ³ - apγ = aqα.
  let P : ℚ[X] := C ((a*q)⁻¹) * (X^3 - C (a*p)*X)
  have deg : P.natDegree = 3 := by
    have h : (C (a*p)*X).natDegree ≤ 1 := by compute_degree
    dsimp only [P]
    rw [natDegree_C_mul (inv_ne_zero aq),
      natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; omega),
      natDegree_X_pow]
  have prod : γ^3 - ι (a*p) * γ = ι (a*q) * α := by
    dsimp only [γ]
    rw [map_mul, map_mul]
    linear_combination β^3 * α * ha2 - ι a * α * hb3
  have recov : aeval γ P = α := by
    have ne : ι (a*q) ≠ 0 := (map_ne_zero_iff ι (RingHom.injective ι)).mpr aq
    dsimp only [P]
    rw [map_mul, aeval_C, map_sub, map_pow, aeval_X, map_mul, aeval_C, aeval_X, map_inv₀]
    change (ι (a*q))⁻¹ * (γ^3 - ι (a*p) * γ) = α
    rw [prod, inv_mul_cancel_left₀ ne]
  let L := IntermediateField.adjoin ℚ ({γ} : Set (AlgebraicClosure ℚ))
  have gm : γ ∈ L := IntermediateField.mem_adjoin_simple_self ℚ γ
  have am : α ∈ L :=
    (IntermediateField.mem_adjoin_simple_iff ℚ _).mpr ⟨P, 1, by simp [recov]⟩
  have bm : β ∈ L := by
    have eq : γ * α⁻¹ = β := by rw [show γ = β * α from rfl, mul_assoc, mul_inv_cancel₀ na, mul_one]
    exact eq ▸ (show γ * α⁻¹ ∈ L from mul_mem gm (inv_mem am))
  have pair : γ ∈ IntermediateField.adjoin ℚ ({β,α} : Set (AlgebraicClosure ℚ)) :=
    mul_mem (IntermediateField.subset_adjoin ℚ {β,α} (by simp))
      (IntermediateField.subset_adjoin ℚ {β,α} (by simp))
  have h := quadratic_extension_degree_of_not_mem β α a ib ha2 outside γ
    (ib.mul ia) pair bm am
  refine ⟨α,β,γ,P,by omega,ha,hb,recov,?_,bm⟩
  rw [h, mb, dg, deg]
