import OMAStatements.S_mo_419060_c2

open OMA.S_mo_419060_c2
open scoped Pointwise

namespace RegularWord

variable {n : ℕ} {L : Type} [Field L]

private abbrev Mat (n : ℕ) (L : Type) := Matrix (Fin n) (Fin n) L

private def entries (A B : Mat n L) (v : Bool × Fin n × Fin n) : L :=
  if v.1 then B v.2.1 v.2.2 else A v.2.1 v.2.2

private noncomputable def delta (A : Mat n L) : L :=
  Polynomial.resultant A.charpoly A.charpoly.derivative n (n - 1)

private theorem eval_test (A B : Mat n L) :
    MvPolynomial.eval₂Hom (Int.castRingHom L) (entries A B) (testPolynomial n) =
      delta (A * B) := by
  let φ := MvPolynomial.eval₂Hom (Int.castRingHom L) (entries A B)
  let M (b : Bool) : Mat n (MvPolynomial (Bool × Fin n × Fin n) ℤ) :=
    Matrix.of fun i j => MvPolynomial.X (b, i, j)
  have hA : (M false).map φ = A := by
    ext i j
    simp [M, φ, entries]
  have hB : (M true).map φ = B := by
    ext i j
    simp [M, φ, entries]
  change φ (Polynomial.resultant (M false * M true).charpoly
    (M false * M true).charpoly.derivative n (n - 1)) = _
  rw [← Polynomial.resultant_map_map, ← Polynomial.derivative_map,
    ← Matrix.charpoly_map, Matrix.map_mul, hA, hB]
  rfl

private theorem delta_ne [CharZero L] (A : Mat n L) :
    delta A ≠ 0 ↔ A.charpoly.Separable := by
  rw [Polynomial.separable_def, ← Polynomial.isUnit_resultant_iff_isCoprime A.charpoly_monic,
    isUnit_iff_ne_zero, Polynomial.natDegree_derivative, Matrix.charpoly_natDegree_eq_dim,
    Fintype.card_fin]
  rfl

private theorem roots_iff (A : Mat n L) :
    (A.charpoly.aroots (AlgebraicClosure L)).Nodup ↔ A.charpoly.Separable :=
  Polynomial.nodup_aroots_iff_of_splits A.charpoly_monic.ne_zero (IsAlgClosed.splits _)

/- 对最短的见证字 w，取所有前缀与所有后缀两两相乘。
   只要前缀与后缀之间有空隙，就得到了更短的字，故对应的函数值为零。
   所得下三角矩阵的秩为 w.length + 1，同时受分解项数的限制。 -/
private theorem short_word {G ι : Type} [Monoid G] [Fintype ι]
    (T : Set G) (F : G → L) (u v : G → ι → L)
    (fac : ∀ a b, F (a * b) = ∑ k, u a k * v b k)
    (hex : ∃ w : List G, (∀ x ∈ w, x ∈ T) ∧ F w.prod ≠ 0) :
    ∃ w : List G, w.length < Fintype.card ι ∧ (∀ x ∈ w, x ∈ T) ∧ F w.prod ≠ 0 := by
  classical
  obtain ⟨w, ⟨hw, hF⟩, hmin⟩ := exists_minimalFor_of_wellFoundedLT _ List.length hex
  refine ⟨w, ?_, hw, hF⟩
  let U : Matrix (Fin (w.length + 1)) ι L :=
    Matrix.of fun i k => u (w.take i.val).prod k
  let V : Matrix ι (Fin (w.length + 1)) L :=
    Matrix.of fun k j => v (w.drop j.val).prod k
  have e (i j : Fin (w.length + 1)) :
      (U * V) i j = F ((w.take i.val).prod * (w.drop j.val).prod) := by
    rw [fac, Matrix.mul_apply]
    rfl
  have ht : (U * V).IsLowerTriangular := by
    intro i j hij
    change i.val < j.val at hij
    rw [e, ← List.prod_append]
    by_contra h
    have hlt : (w.take i.val ++ w.drop j.val).length < w.length := by
      rw [List.length_append, List.length_take, List.length_drop]
      omega
    apply hlt.not_ge
    refine hmin ⟨?_, h⟩ hlt.le
    intro x hx
    apply hw x
    rcases List.mem_append.mp hx with a | b
    · exact List.take_subset _ _ a
    · exact List.drop_subset _ _ b
  have hd : (U * V).det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular _ ht, Finset.prod_ne_zero_iff]
    intro i _
    rw [e, List.prod_take_mul_prod_drop]
    exact hF
  have hu := (Matrix.isUnit_iff_isUnit_det (U * V)).mpr (isUnit_iff_ne_zero.mpr hd)
  have hb := (Matrix.rank_mul_le_left U V).trans U.rank_le_card_width
  rw [Matrix.rank_of_isUnit _ hu, Fintype.card_fin] at hb
  exact hb

/- 按单项式拆分两组变量，每一项恰好是仅依赖 A 和仅依赖 B 的因子的乘积。 -/
private theorem factor_delta (n : ℕ) (L : Type) [Field L] :
    ∃ u v : Mat n L → (testPolynomial n).support → L,
      ∀ A B, delta (A * B) = ∑ k, u A k * v B k := by
  classical
  let D := testPolynomial n
  let left (A : Mat n L) (z : Bool × Fin n × Fin n) : L :=
    if z.1 then 1 else A z.2.1 z.2.2
  let right (B : Mat n L) (z : Bool × Fin n × Fin n) : L :=
    if z.1 then B z.2.1 z.2.2 else 1
  refine ⟨fun A k => Int.castRingHom L (D.coeff k.val) *
    ∏ z ∈ k.val.support, left A z ^ k.val z,
    fun B k => ∏ z ∈ k.val.support, right B z ^ k.val z, ?_⟩
  intro A B
  have h (z : Bool × Fin n × Fin n) : entries A B z = left A z * right B z := by
    cases z with
    | mk b ij => cases b <;> simp [entries, left, right]
  rw [← eval_test, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq,
    ← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro k _
  simp only [h, mul_pow, Finset.prod_mul_distrib, mul_assoc, D]

private theorem continuous_delta {K : Type} [NormedField K] :
    Continuous (delta : Mat n K → K) := by
  let D := MvPolynomial.map (Int.castRingHom K) (testPolynomial n)
  have he : (delta : Mat n K → K) = fun A => MvPolynomial.eval (entries A 1) D := by
    funext A
    rw [show MvPolynomial.eval (entries A 1) D =
        MvPolynomial.eval₂Hom (Int.castRingHom K) (entries A 1) (testPolynomial n) from
          (MvPolynomial.eval₂_eq_eval_map _ _ _).symm, eval_test, mul_one]
  rw [he]
  apply (MvPolynomial.continuous_eval D).comp (f := fun A : Mat n K => entries A 1)
  apply continuous_pi
  rintro ⟨b, i, j⟩
  cases b
  · exact continuous_id.matrix_elem i j
  · exact continuous_const

end RegularWord

open RegularWord

theorem OMA.solution : type_of% @OMA.S_mo_419060_c2.main := by
  intro p hp L hL hAlg hfin n Γ S hS
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[p] L).injective
  constructor
  · rintro ⟨g, hg⟩
    let F : Γ → L := fun a => delta a.val.val
    have hc : Continuous F := by
      have hv : Continuous (fun a : Γ => a.val.val) :=
        Units.continuous_val.comp continuous_subtype_val
      exact continuous_delta.comp hv
    have hne : F g ≠ 0 := (delta_ne _).mpr ((roots_iff _).mp hg)
    obtain ⟨a, ha, ha'⟩ := hS.exists_mem_open
      (isOpen_ne_fun hc (continuous_const (y := (0 : L)))) ⟨g, hne⟩
    change a ∈ (Subgroup.closure S).toSubmonoid at ha
    rw [Subgroup.closure_toSubmonoid] at ha
    obtain ⟨w, hw, he⟩ := Submonoid.exists_list_of_mem_closure ha
    have hw' : F w.prod ≠ 0 := by
      rw [he]
      exact ha'
    obtain ⟨u, v, huv⟩ := factor_delta n L
    obtain ⟨z, hz, hmem, hreg⟩ := short_word (S ∪ S⁻¹) F
      (fun x => u x.val.val) (fun x => v x.val.val)
      (fun x y => huv x.val.val y.val.val) ⟨w, hw, hw'⟩
    rw [Fintype.card_coe] at hz
    exact ⟨z, hz, hmem, (delta_ne _).mp hreg⟩
  · rintro ⟨w, _, _, hw⟩
    exact ⟨w.prod, (roots_iff _).mpr hw⟩
