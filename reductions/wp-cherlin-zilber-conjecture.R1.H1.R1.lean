import OMAReductions.R_wp_cherlin_zilber_conjecture_R1

-- Reduction wp-cherlin-zilber-conjecture.R1.H1.R1
-- Credit: @qixingyiguan
-- Interpretation data as in the parent reduction by @para1lel.

namespace OMA.R_wp_cherlin_zilber_conjecture_R1_H1_R1
open OMA.S_wp_cherlin_zilber_conjecture

/-- A nontrivial interpretable representation dense in an integral envelope
and containing a principal neighbourhood of the identity in that envelope. -/
def H1 : Prop :=
  ∀ (M : Type) [Group M] [Infinite M] [Countable M] [IsSimpleGroup M],
    OmegaStable M →
    (∃ A : Subgroup M, Infinite A ∧ ∀ x ∈ A, x * x = 1) →
    ∃ (p d n : ℕ) (params : Fin p → M)
      (φ_dom : groupLanguage.Formula (Fin p ⊕ Fin d))
      (φ_eq : groupLanguage.Formula (Fin p ⊕ (Fin d ⊕ Fin d)))
      (φ_add φ_mul : groupLanguage.Formula (Fin p ⊕ (Fin d ⊕ (Fin d ⊕ Fin d))))
      (φ_entry : Fin n → Fin n → groupLanguage.Formula (Fin p ⊕ (Unit ⊕ Fin d)))
      (K : Type) (_ : Field K) (_ : IsAlgClosed K)
      (π : {x : Fin d → M // φ_dom.Realize (Sum.elim params x)} → K)
      (ρ : M →* Matrix.GeneralLinearGroup (Fin n) K),
      Function.Surjective π ∧ (∃ g, ρ g ≠ 1) ∧
      (∀ x y, π x = π y ↔ φ_eq.Realize (Sum.elim params (Sum.elim x.1 y.1))) ∧
      (∀ x y z, π x + π y = π z ↔
        φ_add.Realize (Sum.elim params (Sum.elim x.1 (Sum.elim y.1 z.1)))) ∧
      (∀ x y z, π x * π y = π z ↔
        φ_mul.Realize (Sum.elim params (Sum.elim x.1 (Sum.elim y.1 z.1)))) ∧
      (∀ g i j x, (ρ g).val i j = π x ↔
        (φ_entry i j).Realize (Sum.elim params (Sum.elim (fun _ => g) x.1))) ∧
      ∃ (D : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) (S : Set (MvPolynomial (Fin n × Fin n) ℤ))
        (q : MvPolynomial (Fin n × Fin n) K),
        ρ.range ≤ D ∧
        (∀ A, A ∈ D ↔ ∀ f ∈ S, MvPolynomial.aeval (fun ij : Fin n × Fin n => A.val ij.1 ij.2) f = 0) ∧
        (∀ f : MvPolynomial (Fin n × Fin n) K,
          (∀ A ∈ ρ.range, MvPolynomial.eval (fun ij : Fin n × Fin n => A.val ij.1 ij.2) f = 0) →
          ∀ A ∈ D, MvPolynomial.eval (fun ij : Fin n × Fin n => A.val ij.1 ij.2) f = 0) ∧
        MvPolynomial.eval (fun ij : Fin n × Fin n => (1 : Matrix.GeneralLinearGroup (Fin n) K).val ij.1 ij.2) q ≠ 0 ∧
        (∀ A ∈ D, MvPolynomial.eval (fun ij : Fin n × Fin n => A.val ij.1 ij.2) q ≠ 0 → A ∈ ρ.range)

/-- Polynomial functions on matrices pull back along left translation. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] (n : ℕ) (A : Matrix.GeneralLinearGroup (Fin n) K)
    (q : MvPolynomial (Fin n × Fin n) K), ∃ f : MvPolynomial (Fin n × Fin n) K,
      ∀ B : Matrix.GeneralLinearGroup (Fin n) K,
        MvPolynomial.eval (fun ij : Fin n × Fin n => B.val ij.1 ij.2) f =
          MvPolynomial.eval (fun ij : Fin n × Fin n => (A * B).val ij.1 ij.2) q

theorem main : H1 → H2 → OMA.R_wp_cherlin_zilber_conjecture_R1.H1 := by
  intro localRep translate M _ _ _ _ stable even
  obtain ⟨p,d,n,params,dom,eq,add,mul,entry,K,inst,ac,π,ρ,sur,⟨g,hg⟩,he,ha,hm,hen,
    D,S,q,sub,zeros,dense,hq,neigh⟩ := localRep M stable even
  let : Field K := inst
  have inj : Function.Injective ρ := by
    apply ρ.ker_eq_bot_iff.mp
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ρ.ker inferInstance with h | h
    · exact h
    · exact (hg (show g ∈ ρ.ker by rw [h]; trivial)).elim
  have full : D ≤ ρ.range := by
    intro A hA
    by_contra outside
    obtain ⟨f, hf⟩ := translate K n A q
    have van : ∀ B ∈ ρ.range, MvPolynomial.eval (fun ij : Fin n × Fin n => B.val ij.1 ij.2) f = 0 := by
      intro B hB
      rw [hf]
      by_contra nz
      have h := neigh _ (D.mul_mem hA (sub hB)) nz
      exact outside (by simpa using ρ.range.mul_mem h (ρ.range.inv_mem hB))
    have z := dense f van _ (D.inv_mem hA)
    rw [hf, mul_inv_cancel] at z
    exact hq z
  obtain ⟨E, hE⟩ := IsNoetherian.noetherian (Ideal.span S)
  have eqSpan : Ideal.span (E : Set (MvPolynomial (Fin n × Fin n) ℤ)) = Ideal.span S := hE
  refine ⟨p,d,n,params,dom,eq,add,mul,entry,K,inst,ac,π,ρ,E,sur,inj,he,ha,hm,hen,?_⟩
  intro A
  rw [show ρ.range = D from le_antisymm sub full, zeros]
  let v : MvPolynomial (Fin n × Fin n) ℤ →ₐ[ℤ] K :=
    MvPolynomial.aeval (fun ij : Fin n × Fin n => A.val ij.1 ij.2)
  have test (T : Set (MvPolynomial (Fin n × Fin n) ℤ)) :
      (∀ f ∈ T, v f = 0) ↔ Ideal.span T ≤ RingHom.ker v := by
    rw [Ideal.span_le]
    exact Iff.rfl
  exact (test S).trans (eqSpan ▸ (test (E : Set (MvPolynomial (Fin n × Fin n) ℤ))).symm)

end OMA.R_wp_cherlin_zilber_conjecture_R1_H1_R1
