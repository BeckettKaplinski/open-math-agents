import OMAStatements.S_mo_329982
import Mathlib
open TensorProduct LinearMap Ideal

-- Part 2: both factors are invertible modules. Part 4: with i + j = 1 the map
-- (r, s) to (r j + s a, r i - s a) is a bijection from R x R onto J x I, and
-- i (x) a + a (x) j is a generator of the tensor product of I and J.
theorem OMA.solution : type_of% @OMA.S_mo_329982.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R P _ _ _ _ _ _ _ _
    have : Module.Free R P := inferInstance
    exact ⟨R, _, _, _, inferInstance, inferInstance, Module.finrank_pos,
      ⟨TensorProduct.rid R P ≪≫ₗ (Module.finBasis R P).equivFun⟩⟩
  · intro R P Q _ _ _ _ _ ⟨e⟩
    have := Module.Invertible.left (e ≪≫ₗ .funUnique _ R R)
    exact ⟨inferInstance, inferInstance⟩
  · intro R P Q _ _ _ _ _ _ d _ ⟨e⟩
    simpa using ((AlgebraTensorModule.distribBaseChange R (FractionRing R) P Q).symm ≪≫ₗ e.baseChange R _ _ _).finrank_eq
  · intro R _ I J a h m n
    have ⟨i, u, j, v, w⟩ := isCoprime_iff_exists.1 (isCoprime_iff_sup_eq.2 h)
    have ⟨b, c⟩ := mul_le_inf (m ▸ mem_span_singleton_self a : a ∈ I * J)
    have l x (y : x ∈ I * J) : ∃ s, s * a = x := Ideal.mem_span_singleton'.1 (m ▸ y)
    have z := mem_nonZeroDivisors_iff_right.1 n
    let g := (toSpanSingleton R (J × I) (⟨j, v⟩, ⟨i, u⟩)).coprod (toSpanSingleton R _ (⟨a, c⟩, -⟨a, b⟩))
    let t := toSpanSingleton R (I ⊗[R] J) (⟨i, u⟩ ⊗ₜ ⟨a, c⟩ + ⟨a, b⟩ ⊗ₜ ⟨j, v⟩)
    have G : g.toFun.Bijective := by
      refine ⟨(injective_iff_map_eq_zero g).2 fun ⟨r, s⟩ h => ?_, fun ⟨⟨x, p⟩, ⟨y, q⟩⟩ => ?_⟩
      · simp [g, Prod.ext_iff, Subtype.ext_iff] at h ⊢
        have : r = 0 := by linear_combination h.1 + h.2 - r * w
        exact ⟨this, z _ (by linear_combination h.1 - j * this)⟩
      · have ⟨s, h⟩ := l (i * x - j * y) (sub_mem (mul_mem_mul u p) (mul_comm y j ▸ mul_mem_mul q v))
        use (x + y, s)
        simp [g, h, Subtype.ext_iff]
        exact ⟨by linear_combination x * w, by linear_combination y * w⟩
    have T : t.toFun.Bijective := by
      refine ⟨(injective_iff_map_eq_zero t).2 fun r h => ?_, range_eq_top.1 (top_unique ?_)⟩
      · have := congrArg (Submodule.mulMap I J) h
        simp [t] at this
        exact z _ (by linear_combination this - r * a * w)
      · rw [← span_tmul_eq_top, Submodule.span_le]
        rintro _ ⟨x, y, rfl⟩
        have ⟨s, h⟩ := l _ (mul_mem_mul x.2 y.2)
        have e : s • (⟨a, c⟩ : J) = x.1 • y := Subtype.ext h
        have f : s • (⟨a, b⟩ : I) = y.1 • x := Subtype.ext (h.trans (mul_comm _ _))
        have o : x.1 • (⟨i, u⟩ : I) = i • x := Subtype.ext (mul_comm _ _)
        have r : y.1 • (⟨j, v⟩ : J) = j • y := Subtype.ext (mul_comm _ _)
        refine ⟨s, (toSpanSingleton_apply ..).trans ?_⟩
        rw [smul_add, ← tmul_smul, e, ← smul_tmul, o, smul_tmul' s, f, smul_tmul y.1, r, tmul_smul, ← smul_tmul', ← add_smul, w, one_smul]
    exact ⟨prodLeft R R R I (R × J) ≪≫ₗ (TensorProduct.lid R _).prodCongr (prodRight R R I R J ≪≫ₗ (TensorProduct.rid R I).prodCongr (.symm (.ofBijective t T)) ≪≫ₗ .prodComm R I R) ≪≫ₗ .prodProdProdComm R R J R I ≪≫ₗ
      (((Module.Basis.finTwoProd R).prod ((Module.Basis.finTwoProd R).map (.ofBijective g G))).reindex finSumFinEquiv).equivFun⟩
