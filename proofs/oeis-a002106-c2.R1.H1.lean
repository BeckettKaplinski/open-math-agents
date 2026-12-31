import OMAReductions.R_oeis_a002106_c2_R1
import Mathlib

-- Target step: oeis-a002106-c2.R1.H1 (OMA.R_oeis_a002106_c2_R1.H1)

namespace OMA.P_oeis_a002106_c2_R1_H1

lemma realizable_of_surjective {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    [IsGalois ℚ K] {G : Type} [Group G] (f : (K ≃ₐ[ℚ] K) →* G) (hf : Function.Surjective f) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L),
      FiniteDimensional ℚ L ∧ IsGalois ℚ L ∧ Nonempty ((L ≃ₐ[ℚ] L) ≃* G) := by
  refine ⟨IntermediateField.fixedField f.ker, _, _, ?_, ?_,
    ⟨(IsGalois.normalAutEquivQuotient f.ker).symm.trans
      (QuotientGroup.quotientKerEquivOfSurjective f hf)⟩⟩
  · first
      | infer_instance
      | exact IntermediateField.finiteDimensional_left _
      | exact Module.Finite.left ℚ _ K
  · first
      | infer_instance
      | exact IsGalois.of_fixedField_normal_subgroup f.ker

lemma exists_surjective_units_zmod (G : Type) [CommGroup G] [Finite G] :
    ∃ (N : ℕ) (_ : 0 < N) (f : (ZMod N)ˣ →* G), Function.Surjective f := by
  classical
  haveI : Fintype G := Fintype.ofFinite G
  have hn : Nat.card G ≠ 0 := Nat.card_pos.ne'
  let S : Set ℕ := {q : ℕ | q.Prime ∧ Nat.ModEq (Nat.card G) q 1}
  have hinf : S.Infinite := Nat.infinite_setOf_prime_modEq_one hn
  haveI : Infinite S := hinf.to_subtype
  let emb : ℕ ↪ S := Infinite.natEmbedding S
  let p : G → ℕ := fun g => (emb (Finite.equivFin G g : ℕ)).1
  have hp : ∀ g, (p g).Prime := fun g => (emb (Finite.equivFin G g : ℕ)).2.1
  have hp1 : ∀ g, Nat.ModEq (Nat.card G) (p g) 1 := fun g => (emb (Finite.equivFin G g : ℕ)).2.2
  have hinj : Function.Injective p := by
    intro a b hab
    have h1 : emb (Finite.equivFin G a : ℕ) = emb (Finite.equivFin G b : ℕ) := Subtype.ext hab
    have h2 := emb.injective h1
    exact (Finite.equivFin G).injective (Fin.ext h2)
  have hcop : Pairwise (Function.onFun Nat.Coprime p) := by
    intro a b hab
    exact (Nat.coprime_primes (hp a) (hp b)).mpr (fun h => hab (hinj h))
  haveI : ∀ g, Fact (p g).Prime := fun g => ⟨hp g⟩
  have hφ : ∀ g : G, ∃ φ : (ZMod (p g))ˣ →* G, ∃ z, φ z = g := by
    intro g
    obtain ⟨z, hz⟩ := IsCyclic.exists_generator (α := (ZMod (p g))ˣ)
    have hcard : Nat.card (ZMod (p g))ˣ = p g - 1 := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units]
    have hord : orderOf g ∣ orderOf z := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hz, hcard]
      exact (orderOf_dvd_natCard g).trans
        ((Nat.modEq_iff_dvd' (hp g).one_le).mp (hp1 g).symm)
    exact ⟨monoidHomOfForallMemZpowers hz hord, z, monoidHomOfForallMemZpowers_apply_gen hz hord⟩
  choose φ z hz using hφ
  let e1 : (ZMod (∏ g, p g))ˣ ≃* ((g : G) → ZMod (p g))ˣ :=
    Units.mapEquiv (ZMod.prodEquivPi p hcop).toMulEquiv
  let e2 : ((g : G) → ZMod (p g))ˣ ≃* ((g : G) → (ZMod (p g))ˣ) := MulEquiv.piUnits
  let ψ : ((g : G) → (ZMod (p g))ˣ) →* G :=
    { toFun := fun x => ∏ g, φ g (x g)
      map_one' := by simp
      map_mul' := fun x y => by simp [Finset.prod_mul_distrib] }
  refine ⟨∏ g, p g, Finset.prod_pos (fun g _ => (hp g).pos),
    ψ.comp (e2.toMonoidHom.comp e1.toMonoidHom), ?_⟩
  intro g
  obtain ⟨y, hy⟩ := (e1.trans e2).surjective (Pi.mulSingle g (z g))
  have hy' : e2 (e1 y) = Pi.mulSingle g (z g) := hy
  have hψ : ψ (Pi.mulSingle g (z g)) = g := by
    change ∏ i, φ i ((Pi.mulSingle g (z g) : (i : G) → (ZMod (p i))ˣ) i) = g
    rw [Finset.prod_eq_single g
      (fun b _ hb => by rw [Pi.mulSingle_eq_of_ne hb, map_one])
      (fun h => absurd (Finset.mem_univ g) h), Pi.mulSingle_eq_same, hz]
  refine ⟨y, ?_⟩
  change ψ (e2 (e1 y)) = g
  rw [hy']
  exact hψ

lemma realizable_of_commGroup (G : Type) [CommGroup G] [Finite G] :
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L),
      FiniteDimensional ℚ L ∧ IsGalois ℚ L ∧ Nonempty ((L ≃ₐ[ℚ] L) ≃* G) := by
  obtain ⟨N, hN, f, hf⟩ := exists_surjective_units_zmod G
  haveI : NeZero N := ⟨hN.ne'⟩
  haveI : IsCyclotomicExtension {N} ℚ (CyclotomicField N ℚ) :=
    CyclotomicField.isCyclotomicExtension N ℚ
  haveI : FiniteDimensional ℚ (CyclotomicField N ℚ) := by
    first
      | exact IsCyclotomicExtension.finiteDimensional {N} ℚ (CyclotomicField N ℚ)
      | infer_instance
  haveI : IsGalois ℚ (CyclotomicField N ℚ) := by
    first
      | exact IsCyclotomicExtension.isGalois {N} ℚ (CyclotomicField N ℚ)
      | exact IsCyclotomicExtension.isGalois N ℚ (CyclotomicField N ℚ)
      | infer_instance
  let e : ((CyclotomicField N ℚ) ≃ₐ[ℚ] (CyclotomicField N ℚ)) ≃* (ZMod N)ˣ :=
    IsCyclotomicExtension.autEquivPow (CyclotomicField N ℚ)
      (Polynomial.cyclotomic.irreducible_rat hN)
  exact realizable_of_surjective (f.comp e.toMonoidHom) (hf.comp e.surjective)

end OMA.P_oeis_a002106_c2_R1_H1

open OMA.P_oeis_a002106_c2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a002106_c2_R1.H1 := by
  unfold OMA.R_oeis_a002106_c2_R1.H1
  intro G _ _ _ hcomm
  letI : CommGroup G := { (inferInstance : Group G) with mul_comm := hcomm }
  exact realizable_of_commGroup G
