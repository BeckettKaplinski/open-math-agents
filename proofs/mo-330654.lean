import OMAStatements.S_mo_330654
import Mathlib
-- J: a finite abelian group of order divisible by p has a subgroup of index p (structure theorem).
-- Take E with r dividing m E and [L : E] minimal; a leftover prime p would give a larger field of degree p over E.
open OMA.S_mo_330654 Module IntermediateField Algebra
theorem J {A : Type} [CommGroup A] [Finite A] {p : ℕ} (hp : p.Prime) (hd : p ∣ Nat.card A) : ∃ H : Subgroup A, H.index = p := by
  obtain ⟨ι, _, n, -, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite A
  rw [Nat.card_congr e.toEquiv, Nat.card_pi, hp.prime.dvd_finsetProd_iff] at hd
  obtain ⟨i, _, h⟩ := hd
  replace h : p ∣ n i := h.trans (Nat.card_zmod _).dvd
  use ((ZMod.castHom h (ZMod p)).toAddMonoidHom.toMultiplicative.comp ((Pi.evalMonoidHom _ i).comp e.toMonoidHom)).ker
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 ((ZMod.castHom_surjective h).comp ((Function.surjective_eval i).comp e.surjective))]
  exact Subgroup.card_top.trans (Nat.card_zmod p)
theorem OMA.solution : type_of% @OMA.S_mo_330654.main := by
  constructor
  · intro G _ _ K L _ _ _ _ χ
    have a : RealizableMult χ ⊆ RealizableMult (algebraMap K L ∘ χ) := fun k ⟨h, d, ρ, e⟩ => ⟨h, d, (algebraMap K L).mapMatrix.toMonoidHom.comp ρ, by
      simpa [AddMonoidHom.map_trace] using congrArg (algebraMap K L) e⟩
    have b : ∀ k ∈ RealizableMult (algebraMap K L ∘ χ), finrank K L * k ∈ RealizableMult χ := by
      rintro k ⟨h, d, ρ, e⟩
      let φ : Matrix (Fin d) (Fin d) L →+* _ := (Matrix.reindexRingEquiv K finProdFinEquiv).toRingHom.comp ((Matrix.compRingEquiv _ _ K).toRingHom.comp (leftMulMatrix (finBasis K L)).toRingHom.mapMatrix)
      have t M : (φ M).trace = trace K L M.trace := (finProdFinEquiv.symm.sum_comp fun x : Fin d × _ => leftMulMatrix (finBasis K L) (M x.1 x.1) x.2 x.2).trans (by simp [Fintype.sum_prod_type, trace_eq_matrix_trace (finBasis K L), Matrix.trace, Matrix.sum_apply]; exact Finset.sum_comm)
      refine ⟨Nat.mul_pos finrank_pos h, _, φ.toMonoidHom.comp ρ, ?_⟩
      have h := congrArg (trace K L) e
      rw [← map_natCast (algebraMap K L), trace_algebraMap] at h
      simpa [t, LinearMap.map_mul_algebraMap, mul_assoc] using h
    exact ⟨a, b, fun m n h i j k => ⟨((i _).1 (a ((h _).2 ⟨j, dvd_rfl⟩))).2, ((h _).1 (b _ ((i _).2 ⟨k, dvd_rfl⟩))).2⟩⟩
  · intro K L _ _ _ _ _ c m h t _ d r s
    obtain ⟨E, ⟨a, e⟩, n⟩ := (measure fun E : IntermediateField K L => finrank E L).wf.has_min {E | r ∣ m E} ⟨⊥, s⟩
    use E
    by_contra f
    obtain ⟨p, q, u, rfl⟩ := Nat.exists_prime_and_dvd (n := a) (by rintro rfl; simp_all)
    let : CommGroup (L ≃ₐ[K] L) := { mul_comm := c }
    have g := d E ⊤ le_top
    have w := IsGalois.card_fixingSubgroup_eq_finrank E
    rw [t, finrank_top', ← finrank_mul_finrank K E L, mul_one, mul_comm, Nat.mul_dvd_mul_iff_left finrank_pos, ← w] at g
    obtain ⟨J, j⟩ := J q (.trans ⟨r*u, by rw [e]; ring⟩ g)
    let F := fixedField (J.map E.fixingSubgroup.subtype)
    have l : E ≤ F := (le_iff_le _ _).2 (by rintro z ⟨y, _, rfl⟩; exact y.2)
    have x := finrank_fixedField_eq_card (J.map E.fixingSubgroup.subtype)
    have y := J.index_mul_card
    rw [Subgroup.card_map_of_injective (Subgroup.subtype_injective _)] at x
    rw [j, w, ← x] at y
    have z := d E F l
    have v := finrank_mul_finrank K F L
    rw [← finrank_mul_finrank K E L, ← y, ← mul_assoc, Nat.mul_left_inj finrank_pos.ne'] at v
    rw [v, mul_comm, mul_assoc, Nat.mul_dvd_mul_iff_left finrank_pos, e] at z
    exact n F (Nat.dvd_of_mul_dvd_mul_left q.pos (.trans ⟨u, by ring⟩ z)) (show finrank F L < finrank E L from y ▸ lt_mul_left finrank_pos q.one_lt)
