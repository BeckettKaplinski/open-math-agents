import OMAStatements.S_mo_249816
-- Brackets of F-spans via map₂_span_span; the derived series of the F-span lies in the F-span of the derived series; Nakayama for the finite case.
open LieAlgebra LieSubalgebra Submodule PowerSeries IsLocalRing OMA.S_mo_249816

variable {V : Type*} [LieRing V] [LieAlgebra F V] {S : LieSubalgebra O V}

instance : IsScalarTower O F V := .restrictScalars O F V

lemma br {A C : Set V} (h : ∀ a ∈ A, ∀ b ∈ A, ⁅a, b⁆ ∈ span F C) {x y} (i : x ∈ span F A) (j : y ∈ span F A) : ⁅x, y⁆ ∈ span F C :=
  (map₂_span_span F (.mk₂ F (⁅·, ·⁆) add_lie smul_lie lie_add lie_smul) A A).trans_le (span_le.2 (Set.image2_subset_iff.2 h)) (apply_mem_map₂ _ i j)

lemma sp : (fieldSpan S).toSubmodule = span F S :=
  let K : LieSubalgebra F V := ⟨span F S, br fun _ h _ k => subset_span (S.lie_mem h k)⟩
  congr(($((lieSpan_le (K := K).2 subset_span).antisymm submodule_span_le_lieSpan)).1)

noncomputable def res (T : LieSubalgebra F V) : LieSubalgebra O V := ⟨T.1.restrictScalars O, T.lie_mem⟩

lemma sol : IsSolvable (fieldSpan S) ↔ IsSolvable S := by
  refine ⟨fun h => (LieSubalgebra.inclusion_injective (K' := res (fieldSpan S)) subset_lieSpan).lieAlgebra_isSolvable (hL := h), fun h => ?_⟩
  have ⟨k, h⟩ := h.solvable O S
  have t k : ∀ x ∈ derivedSeries F (fieldSpan S) k, x.1 ∈ span F (Subtype.val '' (derivedSeries O S k : Set S)) := by
    induction k with
    | zero => simp [← sp]
    | succ k ih =>
      intro x hx
      rw [derivedSeries_def, derivedSeriesOfIdeal_succ, ← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
      refine span_le (p := (span F _).comap (fieldSpan S).toSubmodule.subtype).2 ?_ hx
      rintro _ ⟨a, i, b, j, rfl⟩
      refine br ?_ (ih a i) (ih b j)
      rintro _ ⟨a, i, rfl⟩ _ ⟨b, j, rfl⟩
      exact subset_span ⟨⁅a, b⁆, (derivedSeriesOfIdeal_succ ..).ge (LieSubmodule.lie_mem_lie i j), rfl⟩
  exact .mk (eq_bot_iff.2 fun x i => by simpa [h] using t k x i)

lemma fin [Module.Finite O S] (h : Maximal (fun T : LieSubalgebra O V => IsSolvable T) S) (x : V) : x = 0 := by
  have e : S.toSubmodule = ⊥ := eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal O) _ (Module.Finite.iff_fg.1 ‹_›) (fun x i => 
    have e : (X : O) • (algebraMap O F X)⁻¹ • x = x := smul_inv_smul₀ (by simp) x
    e ▸ smul_mem_smul (by simp [isUnit_iff_constantCoeff]) (h.2 (y := res (fieldSpan S)) (sol.2 h.1) subset_lieSpan ((fieldSpan S).smul_mem _ (subset_lieSpan i)))) (maximalIdeal_le_jacobson _)
  have : IsLieAbelian (lieSpan F V {x}) := by simp
  exact e.le (h.2 (y := res (lieSpan F V {x})) (inferInstanceAs (IsSolvable (lieSpan F V {x}))) (e.trans_le bot_le) (subset_lieSpan rfl))

theorem OMA.solution : type_of% @OMA.S_mo_249816.main := by
  refine fun 𝔤 _ _ => ⟨fun S => ⟨sp, sol, ⟨fun h => ⟨h.1, fun T i j => h.2 (y := res T) i j⟩,
    fun ⟨h, i⟩ => ⟨h, fun T j k => subset_lieSpan.trans (i (fieldSpan T) (sol.2 j) (Set.Subset.trans k subset_lieSpan))⟩⟩, fun _ => ⟨⟨fun h => ⟨fun x y => (fin h x).trans (fin h y).symm⟩, fun h => ⟨?_, fun T _ _ x _ => ?_⟩⟩, fun h T => ?_⟩⟩, fun I h => sol.symm.trans ?_⟩
  · have : IsLieAbelian S := ⟨fun x y => Subsingleton.elim _ _⟩
    infer_instance
  · simp [Subsingleton.elim x 0]
  · ext x
    simp [fin h x]
  · have : fieldSpan I = ⊤ := eq_top_iff.2 fun z _ => z.induction_on (by simp) (fun a x => by
        have := (fieldSpan I).smul_mem (a * (algebraMap O F X)⁻¹) (subset_lieSpan (h x))
        rwa [TensorProduct.smul_tmul', smul_eq_mul, inv_mul_cancel_right₀ (by simp)] at this) fun _ _ => add_mem
    exact this ▸ solvable_iff_equiv_solvable topEquiv
