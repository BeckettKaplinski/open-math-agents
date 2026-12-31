import OMAStatements.S_mo_211574
import Mathlib

-- Credit: counterexample from the comment by Daryl Cooper under
-- https://mathoverflow.net/questions/211574
-- (M = <x^2 y, x y^2>, M_k = <x^2 y, x y^2 + (x+y)^3 / k>); here V(M) is nonempty
-- but every V(M_k) is empty.

-- The same jump already occurs in degree two for ⟨x²,xy + c y²⟩.
namespace MO211574
open OMA.S_mo_211574 MvPolynomial Filter

noncomputable def c (k : ℕ) : ℂ := ((1 / ((k : ℝ) + 1) : ℝ) : ℂ)

noncomputable def p : Fin 2 → MvPolynomial (Fin (1 + 1)) ℂ :=
  ![X 0 ^ 2, X 0 * X 1]

noncomputable def q (k : ℕ) : Fin 2 → MvPolynomial (Fin (1 + 1)) ℂ :=
  ![X 0 ^ 2, X 0 * X 1 + C (c k) * X 1 ^ 2]

lemma c_tendsto : Tendsto c atTop (nhds 0) := by
  have h := (Complex.continuous_ofReal.tendsto 0).comp
    tendsto_one_div_add_atTop_nhds_zero_nat
  rw [Complex.ofReal_zero] at h
  show Tendsto (fun k : ℕ => ((1 / ((k : ℝ) + 1) : ℝ) : ℂ)) atTop (nhds 0)
  exact h

lemma hX0 : (X 0 : MvPolynomial (Fin (1 + 1)) ℂ).IsHomogeneous 1 := isHomogeneous_X ℂ 0
lemma hX1 : (X 1 : MvPolynomial (Fin (1 + 1)) ℂ).IsHomogeneous 1 := isHomogeneous_X ℂ 1

lemma t1 : (X 0 ^ 2 : MvPolynomial (Fin (1 + 1)) ℂ).IsHomogeneous 2 :=
  hX0.pow 2

lemma t2 : (X 0 * X 1 : MvPolynomial (Fin (1 + 1)) ℂ).IsHomogeneous 2 :=
  hX0.mul hX1

lemma t3 (a : ℂ) : (C a * X 1 ^ 2 : MvPolynomial (Fin (1 + 1)) ℂ).IsHomogeneous 2 :=
  (isHomogeneous_C _ a).mul (hX1.pow 2)

lemma hp : ∀ i, (p i).IsHomogeneous 2 := Fin.forall_fin_two.mpr ⟨t1, t2⟩

lemma hq : ∀ k i, (q k i).IsHomogeneous 2 := fun k =>
  Fin.forall_fin_two.mpr ⟨t1, by
    show (X 0 * X 1 + C (c k) * X 1 ^ 2 : MvPolynomial (Fin (1 + 1)) ℂ).IsHomogeneous 2
    exact t2.add (t3 _)⟩

lemma linind : LinearIndependent ℂ p := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 := congrArg (MvPolynomial.eval ![(1 : ℂ),0]) hg
  have h1 := congrArg (MvPolynomial.eval ![(1 : ℂ),1]) hg
  simp [Fin.sum_univ_two,p,MvPolynomial.smul_eval] at h0
  simp [Fin.sum_univ_two,p,MvPolynomial.smul_eval,h0] at h1
  fin_cases i <;> assumption

lemma conv : ∀ i m, Tendsto (fun k => (q k i).coeff m) atTop (nhds ((p i).coeff m)) := by
  intro i m
  fin_cases i
  · exact tendsto_const_nhds
  · have key := (tendsto_const_nhds (x := (X 0 * X 1 : MvPolynomial (Fin (1 + 1)) ℂ).coeff m)).add
      (c_tendsto.mul_const ((X 1 ^ 2 : MvPolynomial (Fin (1 + 1)) ℂ).coeff m))
    simpa [q, p, coeff_add, coeff_C_mul] using key

lemma exP : ∃ P : Projectivization ℂ (Fin (1 + 1) → ℂ), P ∈ zeroSet p := by
  have hv : (![0, 1] : Fin (1 + 1) → ℂ) ≠ 0 := fun h => by
    have := congrFun h 1
    simp at this
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ (![0, 1] : Fin (1 + 1) → ℂ) hv
  refine ⟨Projectivization.mk ℂ ![0, 1] hv, ?_⟩
  show ∀ i, MvPolynomial.eval (Projectivization.mk ℂ ![0, 1] hv).rep (p i) = 0
  rw [← ha]
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;> simp [p]

lemma no_zero (k : ℕ) (Q : Projectivization ℂ (Fin (1 + 1) → ℂ))
    (hQ : Q ∈ zeroSet (q k)) : False := by
  have hQ' : ∀ i, MvPolynomial.eval Q.rep (q k i) = 0 := hQ
  have h0 : Q.rep 0 = 0 := by simpa [q] using hQ' 0
  have hc : c k ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have h1 : Q.rep 1 = 0 := by simpa [q,h0,hc] using hQ' 1
  apply Q.rep_nonzero
  funext j
  fin_cases j <;> assumption

end MO211574

open MO211574 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_211574.main) := by
  intro h
  obtain ⟨K, hK⟩ := h 1 2 2 p q hp hq linind conv 1 one_pos
  obtain ⟨P, hP⟩ := exP
  obtain ⟨Q, hQ, _⟩ := (hK (K + 1) (Nat.lt_succ_self K)).1 P hP
  exact no_zero _ Q hQ
