import OMAStatements.S_mo_339497
-- Problem: mo-339497
-- Upstream: https://mathoverflow.net/questions/339497
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)
open OMA.S_mo_339497 MeasureTheory Module
open scoped Kronecker

section
variable {N : ℕ} (μ : Measure (U N)) [IsProbabilityMeasure μ] [μ.IsHaarMeasure] {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

instance : BorelSpace (U N) := ⟨rfl⟩

instance : LocallyCompactSpace (U N) :=
  have : LocallyCompactSpace (Matrix (Fin N) (Fin N) ℂ) := inferInstanceAs (LocallyCompactSpace (Fin N → Fin N → ℂ))
  (isClosed_unitary (R := Matrix (Fin N) (Fin N) ℂ)).locallyCompactSpace

include μ in
lemma cs : CompactSpace (U N) := by
  by_contra h
  rw [not_compactSpace_iff] at h
  simpa using measure_univ_of_isMulLeftInvariant μ

lemma ri : μ.IsMulRightInvariant := ⟨fun g => by
  have := Measure.isProbabilityMeasure_map (μ := μ) (measurable_mul_const g).aemeasurable
  have : (μ.map (· * g)).IsHaarMeasure := inferInstance
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

variable {P : U N →* Matrix I I ℂ} {Q : U N →* Matrix J J ℂ} (p : Continuous P) (q : Continuous Q)

include p q in
lemma av : ∃ B : Matrix I J ℂ →ₗ[ℂ] Dual ℂ (Dual ℂ (Matrix I J ℂ)), ∀ X φ, B X φ = ∫ g, φ (orbit P Q g X) ∂μ := by
  have := cs μ
  have i X (φ : Dual ℂ (Matrix I J ℂ)) : Integrable (fun g => φ (orbit P Q g X)) μ := by
    refine Continuous.integrable_of_hasCompactSupport (φ.continuous_of_finiteDimensional.comp ?_) (.of_compactSpace _)
    exact (p.matrix_mul continuous_const).matrix_mul (q.comp continuous_inv)
  refine ⟨.mk₂ ℂ (fun X φ => ∫ g, φ (orbitLinear P Q g X) ∂μ) ?_ ?_ ?_ ?_, fun _ _ => rfl⟩
  · intro X Y φ; simp only [map_add]; exact integral_add (i _ _) (i _ _)
  · intro a X φ; simp only [map_smul]; exact integral_const_mul _ _
  · intro X φ ψ; exact integral_add (i _ _) (i _ _)
  · intro a X φ; exact integral_const_mul _ _

lemma om (a b : U N) (X : Matrix I J ℂ) : orbit P Q (a * b) X = orbit P Q a (orbit P Q b X) := by
  simp [orbit, Matrix.mul_assoc]

include p q in
lemma ev {X Y} (h : Solves P Q X Y) (φ : Dual ℂ (Matrix I J ℂ)) : ∫ g, φ (orbit P Q g X) ∂μ = φ Y := by
  obtain ⟨B, b⟩ := av μ p q
  have := ri μ
  have := h.2 (B.flip φ) fun a Z => by
    simp only [LinearMap.flip_apply, b, ← om]
    exact integral_mul_right_eq_self (fun g => φ (orbit P Q g Z)) a
  simpa [b, h.1] using this.symm

lemma o (a : U N) (X : Matrix I J ℂ) : orbitLinear P Q a X = orbit P Q a X := rfl

include p q in
lemma ker : KernelFormula μ P Q := by
  refine ⟨?_, fun X => ?_, fun i j k l Y h => ?_⟩
  · obtain ⟨t, s, -, h, -⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℂ (Set.range fun g => orbitLinear P Q g - LinearMap.id)
    have k (K : Submodule ℂ (Matrix I J ℂ →ₗ[ℂ] Matrix I J ℂ)) : (∀ D ∈ t, D ∈ K) ↔ ∀ g, orbitLinear P Q g - LinearMap.id ∈ K := by
      have := Submodule.span_le (s := t) (p := K)
      rw [h, Submodule.span_le, Set.range_subset_iff] at this
      exact this.symm
    refine ⟨t, s, fun X Y => and_congr ?_ (forall_congr' fun L => imp_congr_left ?_)⟩
    · simpa [sub_eq_zero, o, -Subtype.forall] using (k (LinearMap.ker (LinearMap.applyₗ (R := ℂ) Y))).symm
    · have := forall_congr' fun Z => k (LinearMap.ker (L ∘ₗ LinearMap.applyₗ (R := ℂ) Z))
      simp [sub_eq_zero, o, -Subtype.forall] at this
      grind
  · obtain ⟨B, b⟩ := av μ p q
    refine ⟨(evalEquiv ℂ _).symm (B X), ⟨fun a => ?_, fun L h => ?_⟩, fun Y h => ?_⟩
    · have (φ : Dual ℂ (Matrix I J ℂ)) : (φ ∘ₗ orbitLinear P Q a) ((evalEquiv ℂ _).symm (B X)) = φ ((evalEquiv ℂ _).symm (B X)) := by
        simp only [apply_evalEquiv_symm_apply, b]
        simp only [LinearMap.comp_apply, o, ← om]
        exact integral_mul_left_eq_self (μ := μ) (fun g => φ (orbit P Q g X)) a
      ext i j
      exact this (Matrix.entryLinearMap ℂ ℂ i j)
    · simp [b, h]
    · ext i j
      have := ev μ p q h (Matrix.entryLinearMap ℂ ℂ i j)
      rw [← b, ← apply_evalEquiv_symm_apply] at this
      exact this.symm
  · refine .trans ?_ (ev μ p q h (Matrix.entryLinearMap ℂ ℂ i l))
    congr! 2 with g
    simp [orbit, Matrix.mul_apply, Matrix.single_apply, ite_and]

variable {M : Type*} [Monoid M] {e : U N →* M} {R : M →* Matrix I I ℂ} {S : M →* Matrix J J ℂ} (r : Continuous (R.comp e)) (s : Continuous (S.comp e))

include r s

lemma c : Continuous ((tensor R S).comp e) := continuous_matrix fun a b => (r.matrix_elem a.1 b.1).mul (s.matrix_elem a.2 b.2)

lemma an : Answer μ e R S := by
  refine ⟨ker μ (c r r) (c s s), ker μ (c r s) (c r s), fun i j k l m n r' s' Y h => ?_, fun A B Y h => ?_⟩
  · rw [← (ker μ (c r r) (c s s)).2.2 (i, m) (j, n) (k, r') (l, s') Y h]
    congr! 2 with g
    simp [tensor]
    ring
  · refine Eq.trans ?_ (ev μ (c r s) (c r s) h (Matrix.traceLinearMap (I × J) ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ (R A ⊗ₖ S (A ^ 2))))
    congr! 2 with g
    simp [orbit, tensor, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, Matrix.mul_assoc]
end

-- Only scalar integrals: B X phi = integral of phi (orbit g X) is bilinear, and the averaged matrix is recovered
-- from B X by the double dual isomorphism.
theorem OMA.solution : type_of% @OMA.S_mo_339497.main :=
  fun _ _ _ μ _ _ => ⟨fun _ _ => an μ, fun _ _ => an μ, fun _ => rfl⟩
