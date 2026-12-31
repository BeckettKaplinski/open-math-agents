import OMAStatements.S_mo_206181

-- Reduction mo-206181.R1 of A "slice-map" type problem for symmetric tensors in the square of a nuclear C*-algebra
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_206181_R1

open OMA.S_mo_206181
open scoped InnerProductSpace

-- A completely positive contraction of finite rank acts contractively on the second factor.
def H1 : Prop :=
  ∀ (I : Type) (F : Operators (Hilbert I) →ₗ[ℂ] Operators (Hilbert I)),
    FiniteDimensional ℂ (LinearMap.range F) →
    CompletelyPositive id F → (∀ T, ‖F T‖ ≤ ‖T‖) →
    ∃ P : Operators (Operators (Hilbert (I × I))), (∀ X, ‖P X‖ ≤ ‖X‖) ∧
      ∀ (S T : Operators (Hilbert I)) (X : Operators (Hilbert (I × I))),
        (∀ i j : I × I, entry X i j = entry S i.1 j.1 * entry T i.2 j.2) →
          ∀ i j : I × I, entry (P X) i j = entry S i.1 j.1 * entry (F T) i.2 j.2

-- For one fixed functional vanishing on finite A-A sums, test bounded finite
-- A-B sums where it has modulus at least one. The map may depend on the sum.
-- The simultaneous span of pairs records a sum and its image using the same terms.
def H2 : Prop :=
  ∀ (I : Type) (A B : StarSubalgebra ℂ (Operators (Hilbert I))),
    IsClosed (A : Set (Operators (Hilbert I))) → IsClosed (B : Set (Operators (Hilbert I))) →
    A ≤ B → Nuclear B → ¬ FiniteDimensional ℂ A →
    let elem := fun (S T : Operators (Hilbert I)) (X : Operators (Hilbert (I × I))) =>
      ∀ i j : I × I, entry X i j = entry S i.1 j.1 * entry T i.2 j.2
    let sums := fun (D : StarSubalgebra ℂ (Operators (Hilbert I)))
        (F : Operators (Hilbert I) →ₗ[ℂ] Operators (Hilbert I)) =>
      Submodule.span ℂ {X | ∃ S T : Operators (Hilbert I), S ∈ A ∧ T ∈ D ∧ elem S (F T) X}
    ∀ f : Operators (Hilbert (I × I)) →L[ℂ] ℂ, (∀ W, ‖f W‖ ≤ ‖W‖) →
      (∀ Z ∈ sums A LinearMap.id, f Z = 0) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ X ∈ sums B LinearMap.id, ‖X‖ ≤ 2 →
      1 ≤ ‖f X‖ →
      ∃ F : Operators (Hilbert I) →ₗ[ℂ] Operators (Hilbert I),
        FiniteDimensional ℂ (LinearMap.range F) ∧
        CompletelyPositive id F ∧ (∀ T, ‖F T‖ ≤ ‖T‖) ∧
        ∃ Y, (X,Y) ∈ Submodule.span ℂ {p | ∃ S T : Operators (Hilbert I),
          S ∈ A ∧ T ∈ B ∧ elem S T p.1 ∧ elem S (F T) p.2} ∧
          ∀ Z ∈ sums A F, ε ≤ ‖Y - Z‖

lemma entry_eq {J : Type*} [d : DecidableEq J] (T : Operators (Hilbert J)) (i j : J) :
    entry T i j = T (lp.single 2 j 1) i := by
  have e : d = Classical.typeDecidableEq J := Subsingleton.elim _ _
  subst d
  rfl

lemma entries_ext {I : Type*} {X Y : Operators (Hilbert I)} (h : ∀ i j, entry X i j = entry Y i j) :
    X = Y := by
  classical
  have h' (j : I) : X (lp.single 2 j 1) = Y (lp.single 2 j 1) := by
    apply lp.ext
    exact funext fun i => h i j
  apply ContinuousLinearMap.ext
  intro x
  have e := (lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) x)
  apply (e.map X X.continuous).unique
  convert e.map Y Y.continuous using 1
  funext j
  simp only [Function.comp_apply]
  have aux (a : ℂ) : (lp.single 2 j a : Hilbert I) = a • lp.single 2 j 1 := by
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  rw [aux, map_smul, map_smul, h']

lemma mem2 {I : Type*} {f : I → ℂ} :
    Memℓp f 2 ↔ Summable fun i => ‖f i‖ ^ 2 := by
  simpa using (memℓp_gen_iff (f := f) (by norm_num : 0 < (2 : ENNReal).toReal))

lemma sqsum {I : Type*} (x : Hilbert I) : (∑' i, ‖x i‖ ^ 2) = ‖x‖ ^ 2 := by
  simpa using (lp.norm_rpow_eq_tsum (by norm_num) x).symm

lemma sum2 {I : Type*} (x : Hilbert I) : Summable fun i => ‖x i‖ ^ 2 :=
  mem2.mp (lp.memℓp x)

-- The two coordinate operations are constructed directly on the square-summable families.
set_option maxHeartbeats 1800000 in
lemma coordinates (I : Type*) :
    ∃ (kron : Operators (Hilbert I) → Operators (Hilbert I) → Operators (Hilbert (I × I)))
      (slice : I → I → Operators (Hilbert (I × I)) →L[ℂ] Operators (Hilbert I))
      (swapOp : Operators (Operators (Hilbert (I × I)))),
      (∀ S T p q, entry (kron S T) p q = entry S p.1 q.1 * entry T p.2 q.2) ∧
      (∀ R i j k l, entry (slice i j R) k l = entry R (i,k) (j,l)) ∧
      (∀ R i j, entry (swapOp R) i j = entry R i.swap j.swap) ∧
      (∀ S T, swapOp (kron S T) = kron T S) := by
  classical
  let row (i : I) : Hilbert (I × I) →L[ℂ] Hilbert I :=
    LinearMap.mkContinuous
      { toFun := fun x => ⟨fun j => x (i,j), mem2.mpr ((sum2 x).comp_injective
           (i := Prod.mk i) (fun _ _ h => (Prod.mk.inj h).2))⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } 1 (by
          intro x
          rw [one_mul]
          apply le_of_sq_le_sq _ (norm_nonneg _)
          rw [← sqsum, ← sqsum x]
          exact Summable.tsum_le_tsum_of_inj (Prod.mk i) (fun _ _ h => (Prod.mk.inj h).2)
            (fun _ _ => sq_nonneg _) (fun _ => le_rfl) (sum2 _) (sum2 x))

  have row_apply (x : Hilbert (I × I)) (i j : I) : row i x j = x (i,j) := rfl

  have adj_single (i j : I) :
      (row i).adjoint (lp.single 2 j 1) = lp.single 2 (i,j) 1 := by
    apply ext_inner_right ℂ
    intro x
    rw [ContinuousLinearMap.adjoint_inner_left, lp.inner_single_left, lp.inner_single_left]
    rfl

  let slice (i j : I) : Operators (Hilbert (I × I)) →L[ℂ] Operators (Hilbert I) :=
    ((row i).postcomp (Hilbert I)).comp ((row j).adjoint.precomp (Hilbert (I × I)))

  have slice_entry (R : Operators (Hilbert (I × I))) (i j k l : I) :
      entry (slice i j R) k l = entry R (i,k) (j,l) := by
    change row i (R ((row j).adjoint (lp.single 2 l 1))) k = _
    rw [adj_single, row_apply]
    rw [entry_eq]

  let act (S : Operators (Hilbert I)) : Operators (Hilbert (I × I)) := by
    let f (x : Hilbert (I × I)) (ij : I × I) := S (row ij.1 x) ij.2
    have hsum (x : Hilbert (I × I)) : Summable fun i => ‖row i x‖ ^ 2 := by
      have h := ((summable_prod_of_nonneg (fun _ => sq_nonneg _)).mp (sum2 x)).2
      exact h.congr fun i => sqsum (row i x)
    have hbound (x : Hilbert (I × I)) (i : I) :
        (∑' j, ‖f x (i,j)‖ ^ 2) ≤ ‖S‖ ^ 2 * ‖row i x‖ ^ 2 := by
      change (∑' j, ‖S (row i x) j‖ ^ 2) ≤ _
      rw [sqsum, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (S.le_opNorm _) _
    have hs (x : Hilbert (I × I)) : Summable fun ij => ‖f x ij‖ ^ 2 := by
      refine (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr ⟨fun i => sum2 (S (row i x)), ?_⟩
      exact Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => sq_nonneg _)
        (hbound x) ((hsum x).mul_left _)
    refine LinearMap.mkContinuous
      { toFun := fun x => ⟨f x, mem2.mpr (hs x)⟩
        map_add' := ?_
        map_smul' := ?_ } ‖S‖ ?_
    · intro x y
      apply lp.ext
      funext p
      change S (row p.1 (x+y)) p.2 = S (row p.1 x) p.2 + S (row p.1 y) p.2
      rw [map_add, map_add]
      rfl
    · intro c x
      apply lp.ext
      funext p
      change S (row p.1 (c • x)) p.2 = c • S (row p.1 x) p.2
      rw [map_smul, map_smul]
      rfl
    · intro x
      apply le_of_sq_le_sq _ (by positivity)
      rw [← sqsum, mul_pow]
      change (∑' p, ‖f x p‖ ^ 2) ≤ _
      rw [(hs x).tsum_prod]
      have eq : (∑' i, ‖row i x‖ ^ 2) = ‖x‖ ^ 2 := by
        rw [← sqsum x, (sum2 x).tsum_prod]
        exact tsum_congr fun i => (sqsum (row i x)).symm
      rw [← eq, ← tsum_mul_left]
      exact Summable.tsum_le_tsum (hbound x)
        ((summable_prod_of_nonneg (fun _ => sq_nonneg _)).mp (hs x)).2 ((hsum x).mul_left _)

  let flip : Operators (Hilbert (I × I)) :=
    LinearMap.mkContinuous
      { toFun := fun x => ⟨fun p => x p.swap, mem2.mpr ((sum2 x).comp_injective
          (i := Prod.swap) Prod.swap_injective)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } 1 (by
          intro x
          rw [one_mul]
          apply le_of_sq_le_sq _ (norm_nonneg _)
          rw [← sqsum, ← sqsum x]
          exact ((Equiv.prodComm I I).tsum_eq (fun p => ‖x p‖ ^ 2)).le)

  let kron (S T : Operators (Hilbert I)) : Operators (Hilbert (I × I)) :=
    (flip).comp ((act S).comp ((flip).comp (act T)))

  have kron_entry (S T : Operators (Hilbert I)) (p q : I × I) :
      entry (kron S T) p q = entry S p.1 q.1 * entry T p.2 q.2 := by
    have hr : row p.2 (flip (act T (lp.single 2 q 1))) =
        entry T p.2 q.2 • lp.single 2 q.1 1 := by
      apply lp.ext
      funext i
      change T (row i (lp.single 2 q 1)) p.2 = entry T p.2 q.2 * (lp.single 2 q.1 (1 : ℂ) : Hilbert I) i
      by_cases hi : i = q.1
      · subst i
        have e : row q.1 (lp.single 2 q 1) = lp.single 2 q.2 1 := by
          apply lp.ext
          funext j
          simp [row_apply, lp.single_apply, Pi.single_apply, Prod.ext_iff]
        rw [e, lp.single_apply_self, mul_one]
        rfl
      · have e : row i (lp.single 2 q 1) = 0 := by
          apply lp.ext
          funext j
          simp [row_apply, lp.single_apply, Prod.ext_iff, hi]
        rw [e, map_zero]
        simp [lp.single_apply, hi]
    rw [entry_eq]
    change S (row p.2 (flip (act T (lp.single 2 q 1)))) p.1 = _
    rw [hr, map_smul, mul_comm]
    rfl

  let swapOp : Operators (Operators (Hilbert (I × I))) :=
    ((flip).postcomp (Hilbert (I × I))).comp ((flip).precomp (Hilbert (I × I)))

  have swap_entry (R : Operators (Hilbert (I × I))) (i j : I × I) :
      entry (swapOp R) i j = entry R i.swap j.swap := by
    have h : flip (lp.single 2 j 1) = lp.single 2 j.swap 1 := by
      apply lp.ext
      funext p
      change (lp.single 2 j 1 : Hilbert (I × I)) p.swap = _
      simp [lp.single_apply, Pi.single_apply, Prod.ext_iff, and_comm]
    rw [entry_eq,entry_eq R]
    change R (flip (lp.single 2 j 1)) i.swap = _
    rw [h]

  have swap_kron (S T : Operators (Hilbert I)) :
      swapOp (kron S T) = kron T S := by
    apply entries_ext
    intro i j
    rw [swap_entry,kron_entry,kron_entry,mul_comm]
    rfl
  exact ⟨kron,slice,swapOp,kron_entry,slice_entry,swap_entry,swap_kron⟩

-- Choose a bounded representative in the intersection, separated from the smaller subspace.
lemma normalize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (J D : Submodule ℂ E) (hD : IsClosed (D : Set E)) (hle : D ≤ J)
    {x : E} (hx : x ∈ J) (hn : x ∉ D) :
    ∃ u ∈ J, ‖u‖ < 5/3 ∧ ∃ f : E →L[ℂ] ℂ,
      (∀ w, ‖f w‖ ≤ ‖w‖) ∧ ‖f u‖ = 4/3 ∧ ∀ z ∈ D, f z = 0 := by
  let : IsClosed (D : Set E) := hD
  let d := ‖D.mkQL x‖
  have hd : 0 < d := norm_pos_iff.mpr (mt (Submodule.Quotient.mk_eq_zero D).mp hn)
  obtain ⟨y,hy,hy'⟩ := Submodule.Quotient.norm_mk_lt (D.mkQL x) (show 0 < d/4 by positivity)
  change D.mkQL y = D.mkQL x at hy
  have hx' : y-x ∈ D := (Submodule.Quotient.mk_eq_zero D).mp (show D.mkQL (y-x) = 0 by
    rw [map_sub,hy,sub_self])
  have hY : y ∈ J := by simpa using J.add_mem (hle hx') hx
  let c : ℂ := ↑((4/3)/d)
  have hc : ‖c‖ = (4/3)/d := by
    unfold c
    rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  refine ⟨c • y,J.smul_mem c hY,?_,?_⟩
  · rw [norm_smul,hc,div_mul_eq_mul_div,div_lt_iff₀ hd]
    change ‖y‖ < d + d/4 at hy'
    linarith
  · obtain ⟨g,hg,he⟩ := exists_dual_vector ℂ (D.mkQL x) hd.ne'
    refine ⟨g.comp D.mkQL,?_,?_,?_⟩
    · intro w
      have h := g.le_opNorm (D.mkQL w)
      rw [hg,one_mul] at h
      exact h.trans (Submodule.Quotient.norm_mk_le D w)
    · change ‖g (D.mkQL (c • y))‖ = _
      rw [map_smul,hy,map_smul,norm_smul,hc,he]
      change (4/3)/d * ‖(↑d : ℂ)‖ = _
      rw [Complex.norm_real,Real.norm_of_nonneg hd.le,div_mul_cancel₀ _ hd.ne']
    · intro z hz
      have hq : D.mkQL z = 0 := (Submodule.Quotient.mk_eq_zero D).mpr hz
      change g (D.mkQL z) = _
      rw [hq,map_zero]

set_option maxHeartbeats 4500000 in
lemma conclude (ha : H1) (hb : H2)
    (I : Type) (A B : StarSubalgebra ℂ (Operators (Hilbert I)))
    (hA : IsClosed (A : Set (Operators (Hilbert I))))
    (hB : IsClosed (B : Set (Operators (Hilbert I))))
    (hle : A ≤ B) (hnuc : Nuclear B)
    (R : Operators (Hilbert (I × I))) (h1 : R ∈ spatial A B) (h2 : R ∈ spatial B A) :
    R ∈ spatial A A := by
  classical
  obtain ⟨kron,slice,swapOp,kron_entry,slice_entry,swap_entry,swap_kron⟩ := coordinates I
  let alg (A B : StarSubalgebra ℂ (Operators (Hilbert I))) :
      Submodule ℂ (Operators (Hilbert (I × I))) :=
    Submodule.span ℂ {R | ∃ (S T : Operators (Hilbert I)), S ∈ A ∧ T ∈ B ∧
      ∀ i j : I × I, entry R i j = entry S i.1 j.1 * entry T i.2 j.2}

  have alg_sub {A B : StarSubalgebra ℂ (Operators (Hilbert I))} :
      alg A B ≤ spatial A B := Submodule.le_topologicalClosure _

  let coeff {J : Type} (i j : J) : Module.Dual ℂ (Operators (Hilbert J)) :=
    { toFun X := entry X i j
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }

  -- Matrix coefficients span the entire dual on each finite-dimensional range.
  have coeff_span (V : Submodule ℂ (Operators (Hilbert I))) [FiniteDimensional ℂ V] :
      Submodule.span ℂ (Set.range fun p : I × I => (coeff p.1 p.2).comp V.subtype) = ⊤ := by
    let W := Submodule.span ℂ (Set.range fun p : I × I => (coeff p.1 p.2).comp V.subtype)
    have hW : W.dualCoannihilator = ⊥ := by
      refine eq_bot_iff.mpr ?_
      intro x hx
      change x = 0
      apply Subtype.ext
      apply entries_ext
      intro i j
      exact (Submodule.mem_dualCoannihilator x).mp hx ((coeff i j).comp V.subtype)
        (Submodule.subset_span (Set.mem_range_self (f := fun p : I × I => (coeff p.1 p.2).comp V.subtype) (i,j)))
    change W = ⊤
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W), hW]
    simp

  have spatial_ind {A B : StarSubalgebra ℂ (Operators (Hilbert I))}
      {D : Submodule ℂ (Operators (Hilbert (I × I)))} (hd : IsClosed (D : Set (Operators (Hilbert (I × I)))))
      (h : ∀ S ∈ A, ∀ T ∈ B, kron S T ∈ D) : spatial A B ≤ D := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hd
    rintro X ⟨S,T,hS,hT,he⟩
    rw [show X = kron S T from entries_ext fun i j => (he i j).trans (kron_entry S T i j).symm]
    exact h S hS T hT

  have generator {A B : StarSubalgebra ℂ (Operators (Hilbert I))}
      {S T : Operators (Hilbert I)} (hS : S ∈ A) (hT : T ∈ B) :
      kron S T ∈ alg A B :=
    Submodule.subset_span ⟨S,T,hS,hT,kron_entry S T⟩

  have slice_kron (S T : Operators (Hilbert I)) (i j : I) :
      slice i j (kron S T) = entry S i j • T := by
    apply entries_ext
    intro k l
    rw [slice_entry,kron_entry]
    rfl

  have two_coord {A : StarSubalgebra ℂ (Operators (Hilbert I))}
      {R : Operators (Hilbert (I × I))}
      (ha : ∀ i j, slice i j (swapOp R) ∈ A)
      (V : Submodule ℂ (Operators (Hilbert I))) [FiniteDimensional ℂ V]
      (hv : ∀ i j, slice i j R ∈ V)
      (f : Module.Dual ℂ V) :
      ∃ X ∈ A, ∀ i j, entry X i j = f ⟨slice i j R, hv i j⟩ := by
    have hf : f ∈ Submodule.span ℂ
        (Set.range fun p : I × I => (coeff p.1 p.2).comp V.subtype) := by
      rw [coeff_span]; trivial
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨⟨k,l⟩,rfl⟩ := hg
      refine ⟨slice k l (swapOp R),ha k l, fun i j => ?_⟩
      change entry (slice k l (swapOp R)) i j = entry (slice i j R) k l
      rw [slice_entry, slice_entry, swap_entry]
      rfl
    | zero => exact ⟨0,A.zero_mem,fun _ _ => rfl⟩
    | add f g _ _ ih ig =>
      obtain ⟨X,hX,eX⟩ := ih
      obtain ⟨Y,hY,eY⟩ := ig
      refine ⟨X+Y,A.add_mem hX hY,fun i j => ?_⟩
      exact congrArg₂ (· + ·) (eX i j) (eY i j)
    | smul c f _ ih =>
      obtain ⟨X,hX,eX⟩ := ih
      refine ⟨c • X,A.smul_mem hX _,fun i j => ?_⟩
      exact congrArg (c * ·) (eX i j)

  -- Recover a finite tensor by expressing all of its slices in one basis.
  have recover {A : StarSubalgebra ℂ (Operators (Hilbert I))}
      {R : Operators (Hilbert (I × I))}
      (ha : ∀ i j, slice i j (swapOp R) ∈ A)
      (V : Submodule ℂ (Operators (Hilbert I))) [FiniteDimensional ℂ V]
      (hv : ∀ i j, slice i j R ∈ V) :
      ∃ (n : ℕ) (X : Fin n → Operators (Hilbert I)) (Y : Fin n → V),
        (∀ k, X k ∈ A) ∧ R = ∑ k, kron (X k) (Y k) := by
    let b := Module.finBasis ℂ V
    choose X hX eX using fun k => two_coord ha V hv (b.coord k)
    have e : R = ∑ k, kron (X k) (b k) := by
      apply entries_ext
      rintro ⟨i,k⟩ ⟨j,l⟩
      let v : V := ⟨slice i j R, hv i j⟩
      change entry R (i,k) (j,l) = coeff (i,k) (j,l) _
      rw [map_sum, ← slice_entry]
      change (coeff k l).comp V.subtype v = _
      rw [← b.sum_repr v, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_smul]
      change b.repr v m * entry (b m) k l = entry (kron (X m) (b m)) (i,k) (j,l)
      rw [kron_entry, eX]
      rfl
    exact ⟨_,X,b,hX,e⟩

  -- Both mixed memberships are used here. The output has an exact finite lift.
  have compress {A B : StarSubalgebra ℂ (Operators (Hilbert I))}
      (hA : IsClosed (A : Set (Operators (Hilbert I)))) (hle : A ≤ B)
      {R : Operators (Hilbert (I × I))} (h1 : R ∈ spatial A B) (h2 : R ∈ spatial B A)
      (P : Operators (Operators (Hilbert (I × I)))) (F : Operators (Hilbert I) →ₗ[ℂ] Operators (Hilbert I))
      (hfin : FiniteDimensional ℂ (A.toSubalgebra.toSubmodule.map F))
      (hp : ∀ S ∈ B, ∀ T ∈ B, P (kron S T) = kron S (F T)) :
      ∃ Z ∈ alg A A, P R = P Z := by
    let V := A.toSubalgebra.toSubmodule.map F
    let : FiniteDimensional ℂ V := hfin
    have hleft (i j : I) : slice i j (swapOp (P R)) ∈ A := by
      let L := ((slice i j).comp (swapOp)).comp P
      let D := A.toSubalgebra.toSubmodule.comap L.toLinearMap
      have hc : IsClosed (D : Set (Operators (Hilbert (I × I)))) := hA.preimage L.continuous
      suffices spatial A B ≤ D from this h1
      apply spatial_ind hc
      intro S hS T hT
      change slice i j (swapOp (P (kron S T))) ∈ A
      rw [hp S (hle hS) T hT, swap_kron, slice_kron]
      exact A.smul_mem hS _
    have hright (i j : I) : slice i j (P R) ∈ V := by
      let L := (slice i j).comp P
      let D := V.comap L.toLinearMap
      have hc : IsClosed (D : Set (Operators (Hilbert (I × I)))) := V.closed_of_finiteDimensional.preimage L.continuous
      suffices spatial B A ≤ D from this h2
      apply spatial_ind hc
      intro S hS T hT
      change slice i j (P (kron S T)) ∈ V
      rw [hp S hS T (hle hT), slice_kron]
      exact V.smul_mem _ (Submodule.mem_map.mpr ⟨T,hT,rfl⟩)
    obtain ⟨n,X,Y,hX,e⟩ := recover hleft V hright
    choose T hT eT using fun k => Submodule.mem_map.mp (Y k).property
    refine ⟨∑ k, kron (X k) (T k), Submodule.sum_mem _ (fun k _ => generator (hX k) (hT k)), ?_⟩
    rw [map_sum,e]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hp _ (hle (hX k)) _ (hle (hT k)),eT]
  have spatial_mono {A B C D : StarSubalgebra ℂ (Operators (Hilbert I))}
      (hA : A ≤ C) (hB : B ≤ D) : spatial A B ≤ spatial C D := by
    apply spatial_ind (Submodule.isClosed_topologicalClosure _)
    exact fun _ hS _ hT => alg_sub (generator (hA hS) (hB hT))

  have one_graph {P : Operators (Operators (Hilbert (I × I)))}
      {F : Operators (Hilbert I) →ₗ[ℂ] Operators (Hilbert I)}
      (hp : ∀ S T, P (kron S T) = kron S (F T))
      {A B : StarSubalgebra ℂ (Operators (Hilbert I))}
      {X Y : Operators (Hilbert (I × I))}
      (h : (X,Y) ∈ Submodule.span ℂ {p : Operators (Hilbert (I × I)) × Operators (Hilbert (I × I)) |
        ∃ S T : Operators (Hilbert I), S ∈ A ∧ T ∈ B ∧
          (∀ i j, entry p.1 i j = entry S i.1 j.1 * entry T i.2 j.2) ∧
          (∀ i j, entry p.2 i j = entry S i.1 j.1 * entry (F T) i.2 j.2)}) :
      P X = Y := by
    let L : (Operators (Hilbert (I × I)) × Operators (Hilbert (I × I))) →ₗ[ℂ] Operators (Hilbert (I × I)) :=
      P.toLinearMap.comp (LinearMap.fst ℂ _ _) - LinearMap.snd ℂ _ _
    suffices (X,Y) ∈ LinearMap.ker L from sub_eq_zero.mp (LinearMap.mem_ker.mp this)
    refine (Submodule.span_le.mpr ?_) h
    rintro ⟨U,V⟩ ⟨S,T,_,_,hU,hV⟩
    apply LinearMap.mem_ker.mpr
    change P U - V = 0
    have eu : U = kron S T := entries_ext fun i j => (hU i j).trans (kron_entry S T i j).symm
    have ev : V = kron S (F T) := entries_ext fun i j => (hV i j).trans (kron_entry S (F T) i j).symm
    rw [eu,ev,hp,sub_self]

  have image_alg {P : Operators (Operators (Hilbert (I × I)))}
      {F : Operators (Hilbert I) →ₗ[ℂ] Operators (Hilbert I)}
      (hp : ∀ S T, P (kron S T) = kron S (F T))
      {A : StarSubalgebra ℂ (Operators (Hilbert I))}
      {X : Operators (Hilbert (I × I))} (h : X ∈ alg A A) :
      P X ∈ Submodule.span ℂ {Y | ∃ S T : Operators (Hilbert I), S ∈ A ∧ T ∈ A ∧
        ∀ i j : I × I, entry Y i j = entry S i.1 j.1 * entry (F T) i.2 j.2} := by
    unfold alg at h
    induction h using Submodule.span_induction with
    | mem U hU =>
      obtain ⟨S,T,hS,hT,e⟩ := hU
      have eu : U = kron S T := entries_ext fun i j => (e i j).trans (kron_entry S T i j).symm
      rw [eu,hp]
      exact Submodule.subset_span ⟨S,T,hS,hT,kron_entry S (F T)⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | smul c x _ ih => rw [map_smul]; exact Submodule.smul_mem _ c ih
    | add x y _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
  -- For finite-dimensional A the identity already has finite range on the required leg.
  by_cases hf : FiniteDimensional ℂ A
  · have hfin : FiniteDimensional ℂ (A.toSubalgebra.toSubmodule.map
        (LinearMap.id : Operators (Hilbert I) →ₗ[ℂ] Operators (Hilbert I))) := by
      rw [Submodule.map_id]
      exact hf
    obtain ⟨Z,hZ,e⟩ := compress hA hle h1 h2 (ContinuousLinearMap.id ℂ _) LinearMap.id
      hfin (fun _ _ _ _ => rfl)
    change R = Z at e
    rw [e]
    exact alg_sub hZ
  by_contra hn
  have hsub : spatial A A ≤ spatial A B ⊓ spatial B A :=
    le_inf (spatial_mono le_rfl hle) (spatial_mono hle le_rfl)
  obtain ⟨U,hU,hbnd,f,hf',heqf,hz⟩ := normalize _ _ (Submodule.isClosed_topologicalClosure _)
    hsub (x := R) ⟨h1,h2⟩ hn
  have hu := hU.1
  have hv := hU.2
  -- The positive test threshold may depend on this particular functional.
  obtain ⟨ε,hε,ht⟩ := hb I A B hA hB hle hnuc hf f hf' (fun Z hZ => hz Z (alg_sub hZ))
  have hc : U ∈ closure (alg A B : Set _) := hu
  obtain ⟨X,hx,hd⟩ := Metric.mem_closure_iff.mp hc (min ε (1/3)) (by positivity)
  rw [dist_eq_norm,lt_min_iff] at hd
  have he : ‖X-U‖ < ε := by rw [norm_sub_rev]; exact hd.1
  have hnx : ‖X‖ ≤ 2 := by
    have ht := norm_sub_le U (U-X)
    rw [sub_sub_cancel] at ht
    linarith [hd.2]
  have hfx : 1 ≤ ‖f X‖ := by
    have hq := norm_sub_le (f (U-X)) (-f X)
    rw [sub_neg_eq_add,map_sub,sub_add_cancel,heqf,norm_neg] at hq
    have hh := hf' (U-X)
    rw [map_sub] at hh
    linarith [hd.2]
  obtain ⟨F,hfin,hcp,hc,Y,hy,hY⟩ := ht X hx hnx hfx
  obtain ⟨P,hp,htp⟩ := ha I F hfin hcp hc
  have heq (S T) : P (kron S T) = kron S (F T) := by
    apply entries_ext
    intro i j
    exact (htp _ _ _ (kron_entry S T) i j).trans (kron_entry _ _ _ _).symm
  have hj : A.toSubalgebra.toSubmodule.map F ≤ LinearMap.range F := by
    rintro _ ⟨x,_,rfl⟩
    exact ⟨x,rfl⟩
  have hh := FiniteDimensional.of_injective (Submodule.inclusion hj) (Submodule.inclusion_injective hj)
  obtain ⟨Z,hZ,e⟩ := compress hA hle hu hv P F hh (fun S _ T _ => heq S T)
  have hYX : P X = Y := one_graph (A := A) (B := B) heq hy
  have hlt := (hp (X-U)).trans_lt he
  rw [map_sub,hYX,e] at hlt
  exact (hY _ (image_alg heq hZ)).not_gt hlt

-- Reduction to a small representation, retaining the full CP approximation property.

lemma sm_sub {X : Type*} {s t : Set X} (h : s ⊆ t) (ht : Small.{0} t) : Small.{0} s :=
  small_of_injective (Set.inclusion_injective h)

lemma sm_rng {X Y : Type*} [Small.{0} X] (f : X → Y) : Small.{0} (Set.range f) :=
  small_of_surjective (Set.rangeFactorization_surjective (f := f))

lemma sm_union {X : Type*} {s t : Set X} (hs : Small.{0} s) (ht : Small.{0} t) :
    Small.{0} (↥(s ∪ t)) := by
  apply sm_sub (t := Set.range (Sum.elim ((↑) : s → X) ((↑) : t → X))) _ (sm_rng _)
  rintro x (hx|hx)
  · exact ⟨Sum.inl ⟨x,hx⟩,rfl⟩
  · exact ⟨Sum.inr ⟨x,hx⟩,rfl⟩

lemma sm_iUnion {X Y : Type*} [Small.{0} X] (f : X → Set Y) (h : ∀ x, Small.{0} (f x)) :
    Small.{0} (↥(⋃ x, f x)) := by
  let _ : ∀ x, Small.{0} (f x) := h
  apply sm_sub (t := Set.range (fun p : Σ x, f x => (p.2 : Y))) _ (sm_rng _)
  intro y hy
  obtain ⟨x,hx⟩ := Set.mem_iUnion.mp hy
  exact ⟨⟨x,y,hx⟩,rfl⟩

lemma sm_closure {X : Type*} [MetricSpace X] (s : Set X) (hs : Small.{0} s) :
    Small.{0} (closure s) := by
  choose f hf he using fun x : closure s => mem_closure_iff_seq_limit.mp x.property
  refine small_of_injective (f := fun x : closure s => fun n => (⟨f x n, hf x n⟩ : s)) ?_
  intro x y h
  have hx : f x = f y := funext fun n => congrArg Subtype.val (congrFun h n)
  apply Subtype.ext
  exact tendsto_nhds_unique (he x) (hx.symm ▸ he y : Filter.Tendsto (f x) Filter.atTop (nhds y.val))

lemma sm_fin {X : Type*} [Small.{0} X] : Small.{0} (Finset X) :=
  small_of_injective (f := fun s : Finset X => (s : Set X)) (by
    intro s t h; ext i; exact Set.ext_iff.mp h i)

lemma sm_hull {X : Type*} {s : Set X} (hs : Small.{0} s)
    (f : Finset X → Set X) (hf : ∀ t, Small.{0} (f t)) :
    ∃ u : Set X, Small.{0} u ∧ s ⊆ u ∧ ∀ t : Finset X, (↑t : Set X) ⊆ u → f t ⊆ u := by
  classical
  let step := fun u : Set X => u ∪ ⋃ t : Finset u, f (t.image Subtype.val)
  let a : ℕ → Set X := Nat.rec s (fun _ u => step u)
  have inc : Monotone a := monotone_nat_of_le_succ fun _ => Set.subset_union_left
  have hsmall (n : ℕ) : Small.{0} ↥(a n) := by
    induction n with
    | zero => exact hs
    | succ n ih =>
      let _ := @sm_fin ↥(a n) ih
      exact sm_union ih (sm_iUnion (fun t : Finset ↥(a n) => f (t.image Subtype.val)) (fun t => hf _))
  refine ⟨⋃ n, a n, sm_iUnion _ hsmall, Set.subset_iUnion a 0, ?_⟩
  intro t ht
  have he : ∃ n, (t : Set X) ⊆ a n := by
    induction t using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert x t hxt ih =>
      rw [Finset.coe_insert, Set.insert_subset_iff] at ht
      obtain ⟨n,hn⟩ := Set.mem_iUnion.mp ht.1
      obtain ⟨m,hm⟩ := ih ht.2
      rw [Finset.coe_insert]
      exact ⟨max n m, Set.insert_subset_iff.mpr
        ⟨inc (le_max_left n m) hn, hm.trans (inc (le_max_right n m))⟩⟩
  obtain ⟨n,hn⟩ := he
  let u : Finset ↥(a n) := t.attach.image fun i => ⟨i.val,hn i.property⟩
  have hu : u.image Subtype.val = t := by
    ext i
    simp [u, Finset.mem_image]
    exact fun h => hn h
  refine Set.Subset.trans ?_ (Set.subset_iUnion a (n+1))
  change f t ⊆ step (a n)
  intro x hx
  exact Or.inr (Set.mem_iUnion.mpr ⟨u,by rw [hu]; exact hx⟩)

lemma sm_span {X : Type*} [AddCommGroup X] [Module ℂ X] {s : Set X} (hs : Small.{0} s) :
    Small.{0} (Submodule.span ℂ s) := by
  classical
  let f := fun t : Finset X =>
    Set.range (fun _ : Unit => (0:X)) ∪
    Set.range (fun p : t × t => p.1.val + p.2.val) ∪
    Set.range (fun p : ℂ × t => p.1 • p.2.val)
  obtain ⟨u,hu,hsu,hf⟩ := sm_hull hs f
    (fun _ => sm_union (sm_union (sm_rng _) (sm_rng _)) (sm_rng _))
  apply sm_sub (s := ↑(Submodule.span ℂ s)) _ hu
  intro x hx
  change x ∈ Submodule.span ℂ s at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hsu hx
  | zero => exact hf ∅ (by simp) (Or.inl (Or.inl ⟨(),rfl⟩))
  | add x y _ _ ih ig =>
    exact hf {x,y} (by simp [Set.insert_subset_iff,ih,ig]) (Or.inl (Or.inr ⟨(⟨x,by simp⟩,⟨y,by simp⟩),rfl⟩))
  | smul c x _ ih =>
    exact hf {x} (by simp [ih]) (Or.inr ⟨(c,⟨x,by simp⟩),rfl⟩)

-- Close under algebra operations and any prescribed small families of witnesses.
set_option maxHeartbeats 1100000 in
lemma sm_algebra {I : Type*} (B : StarSubalgebra ℂ (Operators (Hilbert I)))
    (s : Set (Operators (Hilbert I))) (hs : Small.{0} s) (hsB : s ⊆ B)
    (g : Finset B → Set B) (hg : ∀ t, Small.{0} (g t)) :
    ∃ D : StarSubalgebra ℂ (Operators (Hilbert I)), Small.{0} D ∧ s ⊆ D ∧ D ≤ B ∧
      ∀ t : Finset B, (∀ x ∈ t, (x : Operators (Hilbert I)) ∈ D) →
      ∀ y ∈ g t, (y : Operators (Hilbert I)) ∈ D := by
  classical
  let f := fun t : Finset B =>
    Set.range (algebraMap ℂ B) ∪
    Set.range (fun p : t × t => p.1.val + p.2.val) ∪
    Set.range (fun p : t × t => p.1.val * p.2.val) ∪
    Set.range (fun p : t => star p.val) ∪ g t
  let j := fun x : s => (⟨x.val,hsB x.property⟩ : B)
  obtain ⟨u,hu,hsu,hf⟩ := sm_hull (sm_rng j) f
    (fun t => sm_union (sm_union (sm_union (sm_union
      (sm_rng _) (sm_rng _)) (sm_rng _)) (sm_rng _)) (hg t))
  let D : StarSubalgebra ℂ (Operators (Hilbert I)) :=
    { carrier := Set.range (fun x : u => (x.val : Operators (Hilbert I)))
      algebraMap_mem' := fun c =>
        ⟨⟨algebraMap ℂ B c,hf ∅ (by simp) (Or.inl (Or.inl (Or.inl (Or.inl ⟨c,rfl⟩))))⟩,rfl⟩
      add_mem' := by
        rintro _ _ ⟨⟨x,hx⟩,rfl⟩ ⟨⟨y,hy⟩,rfl⟩
        exact ⟨⟨x+y,hf {x,y} (by simp [Set.insert_subset_iff,hx,hy])
          (Or.inl (Or.inl (Or.inl (Or.inr ⟨(⟨x,by simp⟩,⟨y,by simp⟩),rfl⟩))))⟩,rfl⟩
      mul_mem' := by
        rintro _ _ ⟨⟨x,hx⟩,rfl⟩ ⟨⟨y,hy⟩,rfl⟩
        exact ⟨⟨x*y,hf {x,y} (by simp [Set.insert_subset_iff,hx,hy])
          (Or.inl (Or.inl (Or.inr ⟨(⟨x,by simp⟩,⟨y,by simp⟩),rfl⟩)))⟩,rfl⟩
      star_mem' := by
        rintro _ ⟨⟨x,hx⟩,rfl⟩
        exact ⟨⟨star x,hf {x} (by simp [hx]) (Or.inl (Or.inr ⟨⟨x,by simp⟩,rfl⟩))⟩,rfl⟩ }
  refine ⟨D,sm_rng (fun x : u => (x.val : Operators (Hilbert I))),?_,?_,?_⟩
  · exact fun x hx => ⟨⟨j ⟨x,hx⟩,hsu (Set.mem_range_self _)⟩,rfl⟩
  · rintro _ ⟨x,rfl⟩
    exact x.val.property
  · intro t ht y hy
    have htu : (↑t : Set B) ⊆ u := by
      intro x hx
      obtain ⟨z,hz⟩ := ht x hx
      exact (show z.val = x from Subtype.ext hz) ▸ z.property
    exact ⟨⟨y,hf t htu (Or.inr hy)⟩,rfl⟩

-- Include all return-map ranges, for each finite test and tolerance, at the next stage.
set_option maxHeartbeats 1200000 in
lemma sm_nuclear {I : Type*} (B : StarSubalgebra ℂ (Operators (Hilbert I)))
    (hB : IsClosed (B : Set (Operators (Hilbert I)))) (hn : Nuclear B) (s : Set (Operators (Hilbert I))) (hs : Small.{0} s) (hsB : s ⊆ B) :
    ∃ D : StarSubalgebra ℂ (Operators (Hilbert I)), Small.{0} D ∧ s ⊆ D ∧ D ≤ B ∧ IsClosed (D : Set (Operators (Hilbert I))) ∧ Nuclear D := by
  classical
  choose n φ ψ h using fun t : Finset B => fun r : {r : ℝ // 0 < r} => hn t r.val r.property
  let g := fun t : Finset B => ⋃ r, Set.range (ψ t r)
  obtain ⟨E,hE,hsE,hEB,hg⟩ := sm_algebra B s hs hsB g
    (fun t => sm_iUnion _ (fun r => sm_rng _))
  let D := E.topologicalClosure
  have hD : Small.{0} D :=
    sm_closure (X := Operators (Hilbert I)) (E : Set (Operators (Hilbert I))) hE
  have hDB : D ≤ B := StarSubalgebra.topologicalClosure_minimal hEB hB
  refine ⟨D,hD,(fun _ h => E.le_topologicalClosure (hsE h)),hDB,E.isClosed_topologicalClosure,?_⟩
  intro u ε hε
  let j := (Subalgebra.inclusion (show D.toSubalgebra ≤ B.toSubalgebra from hDB)).toLinearMap
  let r : {r : ℝ // 0 < r} := ⟨ε/3,by positivity⟩
  have approx (x : D) : ∃ y : B, y.val ∈ E ∧ dist (j x) y < ε/3 := by
    obtain ⟨y,hy,he⟩ := Metric.mem_closure_iff.mp
      (show x.val ∈ closure (E : Set (Operators (Hilbert I))) from x.property) _ r.property
    exact ⟨⟨y,hEB hy⟩,hy,he⟩
  choose y hy hd using approx
  let t := u.image y
  have ht : ∀ x ∈ t, (x : Operators (Hilbert I)) ∈ E := by
    intro x hx
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx
    exact hy z
  let P := (φ t r).comp j
  let Q : Operators (EuclideanSpace ℂ (Fin (n t r))) →ₗ[ℂ] D :=
    LinearMap.codRestrict D.toSubalgebra.toSubmodule
      (B.toSubalgebra.toSubmodule.subtype.comp (ψ t r))
      (fun x => E.le_topologicalClosure (hg t ht (ψ t r x) (Set.mem_iUnion.mpr ⟨r,Set.mem_range_self x⟩)))
  obtain ⟨hn,hφ,hψ,hp,hq,he⟩ := h t r
  refine ⟨n t r,P,Q,hn,(fun m T hT => hφ m (fun i k => j (T i k)) hT),
    hψ,(fun x => hp (j x)),hq,?_⟩
  intro x hx
  let F := (ψ t r).comp (φ t r)
  have hc (z) : ‖F z‖ ≤ ‖z‖ := (hq _).trans (hp z)
  have ha : dist (F (j x)) (F (y x)) ≤ dist (j x) (y x) := by
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact hc _
  have hb : dist (F (y x)) (y x) < ε/3 := by
    rw [dist_eq_norm]
    exact he (y x) (Finset.mem_image_of_mem _ hx)
  change ‖F (j x) - j x‖ < ε
  rw [← dist_eq_norm]
  have hg' := dist_triangle (F (j x)) (F (y x)) (j x)
  have hh := dist_triangle (F (y x)) (y x) (j x)
  rw [dist_comm (y x) (j x)] at hh
  linarith [hd x]

-- Only a small collection of factors is needed for one norm-convergent sequence.
set_option maxHeartbeats 800000 in
lemma sm_seed {I : Type*} {A B : StarSubalgebra ℂ (Operators (Hilbert I))}
    {R : Operators (Hilbert (I × I))} (h : R ∈ spatial A B) :
    ∃ s t : Set (Operators (Hilbert I)), Small.{0} s ∧ Small.{0} t ∧ s ⊆ A ∧ t ⊆ B ∧
      ∀ C D : StarSubalgebra ℂ (Operators (Hilbert I)), s ⊆ C → t ⊆ D → R ∈ spatial C D := by
  classical
  let alg (C D : StarSubalgebra ℂ (Operators (Hilbert I))) :=
    Submodule.span ℂ {X : Operators (Hilbert (I × I)) |
      ∃ S T : Operators (Hilbert I), S ∈ C ∧ T ∈ D ∧
      ∀ i j : I × I, entry X i j = entry S i.1 j.1 * entry T i.2 j.2}
  have finite_part (X) (hx : X ∈ alg A B) :
      ∃ s t : Set (Operators (Hilbert I)), Small.{0} s ∧ Small.{0} t ∧ s ⊆ A ∧ t ⊆ B ∧
        ∀ C D : StarSubalgebra ℂ (Operators (Hilbert I)), s ⊆ C → t ⊆ D → X ∈ alg C D := by
    unfold alg at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨S,T,hS,hT,e⟩ := hx
      exact ⟨{S},{T},inferInstance,inferInstance,Set.singleton_subset_iff.mpr hS,
        Set.singleton_subset_iff.mpr hT,fun _ _ h k =>
        Submodule.subset_span ⟨S,T,h (Set.mem_singleton _),k (Set.mem_singleton _),e⟩⟩
    | zero => exact ⟨∅,∅,inferInstance,inferInstance,Set.empty_subset _,Set.empty_subset _,
        fun _ _ _ _ => Submodule.zero_mem _⟩
    | add x y _ _ ih ig =>
      obtain ⟨s,t,hs,ht,ha,hb,hx⟩ := ih
      obtain ⟨u,v,hu,hv,hc,hd,hy⟩ := ig
      exact ⟨s ∪ u,t ∪ v,sm_union hs hu,sm_union ht hv,Set.union_subset ha hc,
        Set.union_subset hb hd,fun _ _ h k => Submodule.add_mem _
          (hx _ _ (Set.subset_union_left.trans h) (Set.subset_union_left.trans k))
          (hy _ _ (Set.subset_union_right.trans h) (Set.subset_union_right.trans k))⟩
    | smul c x _ ih =>
      obtain ⟨s,t,hs,ht,ha,hb,hx⟩ := ih
      exact ⟨s,t,hs,ht,ha,hb,fun _ _ h k => Submodule.smul_mem _ c (hx _ _ h k)⟩
  obtain ⟨x,hx,he⟩ := mem_closure_iff_seq_limit.mp (show R ∈ closure (alg A B : Set _) from h)
  choose s t hs ht ha hb hx' using fun n => finite_part (x n) (hx n)
  refine ⟨⋃ n, s n,⋃ n, t n,sm_iUnion _ hs,sm_iUnion _ ht,Set.iUnion_subset ha,
    Set.iUnion_subset hb,?_⟩
  intro C D hc hd
  exact mem_closure_iff_seq_limit.mpr ⟨x,fun n => hx' n C D ((Set.subset_iUnion _ n).trans hc)
    ((Set.subset_iUnion _ n).trans hd),he⟩

lemma sm_pair {I : Type*} {A B : StarSubalgebra ℂ (Operators (Hilbert I))}
    (hA : IsClosed (A : Set (Operators (Hilbert I)))) (hB : IsClosed (B : Set (Operators (Hilbert I))))
    (hle : A ≤ B) (hn : Nuclear B)
    {R : Operators (Hilbert (I × I))} (h1 : R ∈ spatial A B) (h2 : R ∈ spatial B A) :
    ∃ C D : StarSubalgebra ℂ (Operators (Hilbert I)), Small.{0} C ∧ Small.{0} D ∧
      IsClosed (C : Set (Operators (Hilbert I))) ∧ IsClosed (D : Set (Operators (Hilbert I))) ∧
      C ≤ A ∧ C ≤ D ∧ Nuclear D ∧
      R ∈ spatial C D ∧ R ∈ spatial D C := by
  obtain ⟨s,t,hs,ht,ha,hb,hx⟩ := sm_seed h1
  obtain ⟨u,v,hu,hv,hc,hd,hy⟩ := sm_seed h2
  obtain ⟨E,hE,hsub,hEA,_⟩ := sm_algebra A (s ∪ v) (sm_union hs hv) (Set.union_subset ha hd)
    (fun _ => ∅) (fun _ => inferInstance)
  let C := E.topologicalClosure
  have hC : Small.{0} C := sm_closure (X := Operators (Hilbert I)) (E : Set (Operators (Hilbert I))) hE
  have hCA : C ≤ A := StarSubalgebra.topologicalClosure_minimal hEA hA
  have hsc : s ∪ v ⊆ (C : Set _) := hsub.trans (fun _ h => E.le_topologicalClosure h)
  obtain ⟨D,hD,hCD,_,hclD,hnD⟩ := sm_nuclear B hB hn ((C : Set _) ∪ (t ∪ u))
    (sm_union hC (sm_union ht hu)) (Set.union_subset (fun _ h => hle (hCA h)) (Set.union_subset hb hc))
  refine ⟨C,D,hC,hD,E.isClosed_topologicalClosure,hclD,hCA,(fun _ h => hCD (Or.inl h)),hnD,
    hx C D (fun _ h => hsc (Or.inl h)) (fun _ h => hCD (Or.inr (Or.inl h))),
    hy D C (fun _ h => hCD (Or.inr (Or.inr h))) (fun _ h => hsc (Or.inr h))⟩

lemma sm_supp {I : Type*} (x : Hilbert I) : Small.{0} (Function.support (fun i => x i)) := by
  have h := (sum2 x).countable_support
  have h' : (Function.support (fun i => x i)).Countable :=
    h.mono (by intro i hi; simpa [Function.mem_support] using hi)
  let _ := h'.to_subtype
  infer_instance

-- Norming vectors and their images suffice to preserve each selected operator norm.
lemma sm_norm {I : Type*} (s : Set (Operators (Hilbert I))) (hs : Small.{0} s) :
    ∃ u : Set I, Small.{0} u ∧ ∀ T ∈ s, ∀ c : ℝ, 0 ≤ c → c < ‖T‖ →
      ∃ x : Hilbert I, c * ‖x‖ < ‖T x‖ ∧ Function.support (fun i => x i) ⊆ u ∧
        Function.support (fun i => T x i) ⊆ u := by
  let K := Σ T : s, {c : ℝ // 0 ≤ c ∧ c < ‖T.val‖}
  have aux (k : K) : ∃ x : Hilbert I, k.2.val * ‖x‖ < ‖k.1.val x‖ := by
    by_contra! hn
    exact k.2.property.2.not_ge (k.1.val.opNorm_le_bound k.2.property.1 hn)
  choose x hx using aux
  let f := fun k : K => Function.support (fun i => x k i) ∪ Function.support (fun i => k.1.val (x k) i)
  refine ⟨⋃ k, f k,sm_iUnion f (fun k => sm_union (sm_supp _) (sm_supp _)),?_⟩
  intro T hT c hc hl
  let k : K := ⟨⟨T,hT⟩,c,hc,hl⟩
  exact ⟨x k,hx k,Set.subset_union_left.trans (Set.subset_iUnion f k),
    Set.subset_union_right.trans (Set.subset_iUnion f k)⟩

-- A single negative test (or a non-real value) witnesses each failure of positivity.
lemma sm_pos {I : Type*} (B : StarSubalgebra ℂ (Operators (Hilbert I))) (hs : Small.{0} B) :
    ∃ u : Set I, Small.{0} u ∧ ∀ (n : ℕ) (T : Fin n → Fin n → B),
      (∀ ξ : Fin n → Hilbert I, (∀ i, Function.support (fun k => ξ i k) ⊆ u) →
        let q := ∑ i, ∑ j, ⟪ξ i, (T i j).val (ξ j)⟫_ℂ
        0 ≤ q.re ∧ q.im = 0) → PositiveBlock (fun i j => (T i j).val) := by
  classical
  let K := Σ n : ℕ, Fin n → Fin n → B
  have aux (p : K) : ∃ ξ : Fin p.1 → Hilbert I,
      (let q := ∑ i, ∑ j, ⟪ξ i, (p.2 i j).val (ξ j)⟫_ℂ
       0 ≤ q.re ∧ q.im = 0) → PositiveBlock (fun i j => (p.2 i j).val) := by
    by_cases h : PositiveBlock (fun i j => (p.2 i j).val)
    · exact ⟨0,fun _ => h⟩
    unfold PositiveBlock at h
    obtain ⟨ξ,hξ⟩ := not_forall.mp h
    exact ⟨ξ,fun he => (hξ he).elim⟩
  choose x hx using aux
  let f := fun p : K => ⋃ i, Function.support (fun k => x p i k)
  refine ⟨⋃ p, f p,sm_iUnion f (fun p => sm_iUnion _ (fun i => sm_supp _)),?_⟩
  intro n T ht
  let p : K := ⟨n,T⟩
  exact hx p (ht (x p) (fun i => (Set.subset_iUnion _ i).trans (Set.subset_iUnion f p)))

lemma sm_invariant {I : Type*} [DecidableEq I] (B : StarSubalgebra ℂ (Operators (Hilbert I)))
    (hB : Small.{0} B) (s : Set I) (hs : Small.{0} s) :
    ∃ (J : Type) (e : J → I), Function.Injective e ∧ s ⊆ Set.range e ∧
      ∀ T ∈ B, ∀ j, Function.support (fun i => T (lp.single 2 (e j) 1) i) ⊆ Set.range e := by
  let f := fun t : Finset I => ⋃ p : B × t, Function.support (fun i => p.1.val (lp.single 2 p.2.val 1) i)
  obtain ⟨u,hu,hsu,hf⟩ := sm_hull hs f (fun t => sm_iUnion _ (fun p => sm_supp _))
  let e := fun j : Shrink.{0} u => ((equivShrink.{0} u).symm j).val
  have hr : u ⊆ Set.range e := by
    intro i hi
    exact ⟨equivShrink.{0} u ⟨i,hi⟩,by simp [e]⟩
  refine ⟨_,e,Subtype.val_injective.comp (equivShrink.{0} u).symm.injective,hsu.trans hr,?_⟩
  intro T hT j
  have hj : e j ∈ u := ((equivShrink.{0} u).symm j).property
  intro i hi
  exact hr (hf {e j} (by simp [hj]) (Set.mem_iUnion.mpr ⟨(⟨T,hT⟩,⟨e j,by simp⟩),hi⟩))

-- Coordinate restriction is a coisometry, with initial projection onto the chosen coordinates.
set_option maxHeartbeats 900000 in
lemma restriction {I : Type*} {J : Type} [DecidableEq I] [DecidableEq J] (e : J → I)
    (he : Function.Injective e) :
    ∃ L : Hilbert I →L[ℂ] Hilbert J, (∀ x j, L x j = x (e j)) ∧
      (∀ j, L.adjoint (lp.single 2 j 1) = lp.single 2 (e j) 1) ∧
      (∀ x, ‖L x‖ ≤ ‖x‖) ∧ (∀ y, ‖L.adjoint y‖ ≤ ‖y‖) ∧
      (∀ y, L (L.adjoint y) = y) ∧
      ∀ x : Hilbert I, Function.support (fun i => x i) ⊆ Set.range e → L.adjoint (L x) = x := by
  let L : Hilbert I →L[ℂ] Hilbert J :=
    LinearMap.mkContinuous
      { toFun := fun x => ⟨fun j => x (e j), mem2.mpr ((sum2 x).comp_injective he)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } 1 (by
          intro x
          rw [one_mul]
          apply le_of_sq_le_sq _ (norm_nonneg _)
          rw [← sqsum, ← sqsum x]
          exact Summable.tsum_le_tsum_of_inj e he (fun _ _ => sq_nonneg _)
            (fun _ => le_rfl) (sum2 _) (sum2 x))
  have hl (x j) : L x j = x (e j) := rfl
  have hadj (j) : L.adjoint (lp.single 2 j 1) = lp.single 2 (e j) 1 := by
    apply ext_inner_right ℂ
    intro x
    rw [ContinuousLinearMap.adjoint_inner_left, lp.inner_single_left, lp.inner_single_left]
    rfl
  have hn (x) : ‖L x‖ ≤ ‖x‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [← sqsum, ← sqsum x]
    exact Summable.tsum_le_tsum_of_inj e he (fun _ _ => sq_nonneg _)
      (fun _ => le_rfl) (sum2 _) (sum2 x)
  have hn' (y) : ‖L.adjoint y‖ ≤ ‖y‖ := by
    have h : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one (fun x => by rw [one_mul]; exact hn x)
    apply (L.adjoint.le_opNorm y).trans
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact mul_le_of_le_one_left (norm_nonneg _) h
  have hsingle (j) : L (lp.single 2 (e j) 1) = lp.single 2 j 1 := by
    apply lp.ext
    funext k
    rw [hl]
    by_cases hk : k = j
    · subst k; rw [lp.single_apply_self,lp.single_apply_self]
    · rw [lp.single_apply_ne _ _ _ (he.ne hk),lp.single_apply_ne _ _ _ hk]
  have hin (y : Hilbert J) (j : J) : L.adjoint y (e j) = y j := by
    have hh := ContinuousLinearMap.adjoint_inner_right L (lp.single 2 (e j) 1) y
    rw [hsingle,lp.inner_single_left,lp.inner_single_left] at hh
    simpa [RCLike.inner_apply] using hh
  refine ⟨L,hl,hadj,hn,hn',fun y => lp.ext (funext (hin y)),?_⟩
  intro x hx
  apply lp.ext
  funext i
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := hi
    rw [hin,hl]
  have h0 : L (lp.single 2 i 1) = 0 := by
    apply lp.ext
    funext j
    rw [hl,lp.single_apply_ne _ _ _ (show e j ≠ i from fun h => hi ⟨j,h⟩)]
    rfl
  have hx0 : x i = 0 := by_contra fun h => hi (hx h)
  have hh := ContinuousLinearMap.adjoint_inner_right L (lp.single 2 i 1) (L x)
  rw [h0,inner_zero_left,lp.inner_single_left] at hh
  rw [hx0]
  simpa [RCLike.inner_apply] using hh

lemma norming_cut {I : Type*} (s : Set (Operators (Hilbert I))) (hs : Small.{0} s) :
    ∃ u : Set I, Small.{0} u ∧ ∀ {J : Type} (e : J → I), Function.Injective e → u ⊆ Set.range e →
      ∀ L : Hilbert I →L[ℂ] Hilbert J, (∀ x, ‖L x‖ ≤ ‖x‖) → (∀ y, ‖L.adjoint y‖ ≤ ‖y‖) →
      (∀ x : Hilbert I, Function.support (fun i => x i) ⊆ Set.range e → L.adjoint (L x) = x) →
      ∃ P : Operators (Hilbert I) →L[ℂ] Operators (Hilbert J),
        (∀ T y, P T y = L (T (L.adjoint y))) ∧ ∀ T ∈ s, ‖P T‖ = ‖T‖ := by
  obtain ⟨u,hu,h⟩ := sm_norm s hs
  refine ⟨u,hu,?_⟩
  intro J e _ he L hl hl' hi
  let P : Operators (Hilbert I) →L[ℂ] Operators (Hilbert J) :=
    (L.postcomp (Hilbert J)).comp (L.adjoint.precomp (Hilbert I))
  have hp (T y) : P T y = L (T (L.adjoint y)) := rfl
  refine ⟨P,hp,?_⟩
  intro T hT
  apply le_antisymm
  · apply (P T).opNorm_le_bound (norm_nonneg _)
    intro y
    rw [hp]
    exact (hl _).trans ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hl' y) (norm_nonneg _)))
  by_contra! hlt
  obtain ⟨x,hx,h1,h2⟩ := h T hT _ (norm_nonneg _) hlt
  have hy : L.adjoint (P T (L x)) = T x := by rw [hp,hi x (h1.trans he),hi _ (h2.trans he)]
  have hh := hl' (P T (L x))
  rw [hy] at hh
  exact hx.not_ge (hh.trans (((P T).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hl x) (norm_nonneg _))))

lemma cut_entries {I : Type*} {J : Type} [DecidableEq I] [DecidableEq J] (e : J → I)
    {L : Hilbert I →L[ℂ] Hilbert J} {P : Operators (Hilbert I) →L[ℂ] Operators (Hilbert J)}
    (hl : ∀ x j, L x j = x (e j))
    (ha : ∀ j, L.adjoint (lp.single 2 j 1) = lp.single 2 (e j) 1)
    (hp : ∀ T y, P T y = L (T (L.adjoint y))) :
    ∀ T i j, entry (P T) i j = entry T (e i) (e j) := by
  intro T i j
  rw [entry_eq,entry_eq,hp,ha,hl]

set_option maxHeartbeats 800000 in
lemma cut_algebra {I : Type*} {J : Type} [DecidableEq I] [DecidableEq J] (e : J → I)
    (B : StarSubalgebra ℂ (Operators (Hilbert I)))
    (hinv : ∀ T ∈ B, ∀ j, Function.support (fun i => T (lp.single 2 (e j) 1) i) ⊆ Set.range e)
    {L : Hilbert I →L[ℂ] Hilbert J} {P : Operators (Hilbert I) →L[ℂ] Operators (Hilbert J)}
    (ha : ∀ j, L.adjoint (lp.single 2 j 1) = lp.single 2 (e j) 1)
    (hl : ∀ y, L (L.adjoint y) = y)
    (hi : ∀ x : Hilbert I, Function.support (fun i => x i) ⊆ Set.range e → L.adjoint (L x) = x)
    (hp : ∀ T y, P T y = L (T (L.adjoint y)))
    (hn : ∀ T ∈ B, ‖P T‖ = ‖T‖) :
    ∀ A : StarSubalgebra ℂ (Operators (Hilbert I)), A ≤ B →
      ∃ C : StarSubalgebra ℂ (Operators (Hilbert J)), (∀ Y, Y ∈ C ↔ ∃ X ∈ A, P X = Y) ∧
        (IsClosed (A : Set (Operators (Hilbert I))) → IsClosed (C : Set (Operators (Hilbert J)))) := by
  have hone : P 1 = 1 := by
    apply ContinuousLinearMap.ext
    intro x
    rw [hp,one_apply_eq_self,hl,one_apply_eq_self]
  have hmul (S T) (ht : T ∈ B) : P (S*T) = P S * P T := by
    apply entries_ext
    intro i j
    rw [entry_eq,entry_eq]
    change P (S*T) _ i = P S (P T _) i
    rw [hp,hp,hp,ha,hi _ (hinv T ht j)]
    rfl
  have hstar (T) : P (star T) = star (P T) := by
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_right ℂ
    intro x
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left,hp,hp,← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_left]
  intro A hAB
  let f : A →ₗ[ℂ] Operators (Hilbert J) := P.toLinearMap.comp A.toSubalgebra.toSubmodule.subtype
  let C : StarSubalgebra ℂ (Operators (Hilbert J)) :=
    { carrier := Set.range f
      algebraMap_mem' := fun c => ⟨algebraMap ℂ A c,by
        change P (algebraMap ℂ (Operators (Hilbert I)) c) = _
        rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,map_smul,hone]⟩
      mul_mem' := by
        rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
        exact ⟨x*y,hmul x.val y.val (hAB y.property)⟩
      add_mem' := by
        rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
        exact ⟨x+y,map_add f x y⟩
      star_mem' := by
        rintro _ ⟨x,rfl⟩
        exact ⟨star x,hstar x.val⟩ }
  refine ⟨C,?_,?_⟩
  · intro Y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x.val,x.property,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩
  · intro hA
    let _ : CompleteSpace A := IsClosed.completeSpace_coe (s := (A : Set (Operators (Hilbert I))))
    have he : Isometry f := AddMonoidHomClass.isometry_of_norm f (fun x => hn _ (hAB x.property))
    exact he.isClosedEmbedding.isClosed_range

lemma cut_positive {I : Type*} {J : Type} (B : StarSubalgebra ℂ (Operators (Hilbert I)))
    (u : Set I)
    (ht : ∀ (n : ℕ) (T : Fin n → Fin n → B),
      (∀ ξ : Fin n → Hilbert I, (∀ i, Function.support (fun k => ξ i k) ⊆ u) →
        let q := ∑ i, ∑ j, ⟪ξ i, (T i j).val (ξ j)⟫_ℂ
        0 ≤ q.re ∧ q.im = 0) → PositiveBlock (fun i j => (T i j).val))
    {L : Hilbert I →L[ℂ] Hilbert J} {P : Operators (Hilbert I) →L[ℂ] Operators (Hilbert J)}
    (hi : ∀ x : Hilbert I, Function.support (fun i => x i) ⊆ u → L.adjoint (L x) = x)
    (hp : ∀ T y, P T y = L (T (L.adjoint y))) :
    ∀ (n : ℕ) (T : Fin n → Fin n → B),
      PositiveBlock (fun i j => P (T i j).val) ↔ PositiveBlock (fun i j => (T i j).val) := by
  have he (T x y) : ⟪x, P T y⟫_ℂ = ⟪L.adjoint x, T (L.adjoint y)⟫_ℂ := by
    rw [hp,ContinuousLinearMap.adjoint_inner_left]
  intro n T
  constructor
  · intro h
    apply ht n T
    intro ξ hξ
    have hh (i) := hi (ξ i) (hξ i)
    simpa only [he,hh] using h (fun i => L (ξ i))
  · intro h ξ
    simpa only [he] using h (fun i => L.adjoint (ξ i))

lemma cut_nuclear {I : Type*} {J : Type} (B : StarSubalgebra ℂ (Operators (Hilbert I)))
    (D : StarSubalgebra ℂ (Operators (Hilbert J))) (hn : Nuclear B)
    (P : Operators (Hilbert I) →L[ℂ] Operators (Hilbert J))
    (hnorm : ∀ T ∈ B, ‖P T‖ = ‖T‖)
    (hpos : ∀ (n : ℕ) (T : Fin n → Fin n → B),
      PositiveBlock (fun i j => P (T i j).val) ↔ PositiveBlock (fun i j => (T i j).val))
    (hd : ∀ Y, Y ∈ D ↔ ∃ X ∈ B, P X = Y) : Nuclear D := by
  classical
  let f : B →ₗ[ℂ] D := LinearMap.codRestrict D.toSubalgebra.toSubmodule
    (P.toLinearMap.comp B.toSubalgebra.toSubmodule.subtype)
    (fun x => (hd _).mpr ⟨x.val,x.property,rfl⟩)
  have hnorm' (x) : ‖f x‖ = ‖x‖ := hnorm _ x.property
  have hf : Function.Bijective f := by
    refine ⟨(AddMonoidHomClass.isometry_of_norm f hnorm').injective,?_⟩
    intro y
    obtain ⟨x,hx,e⟩ := (hd _).mp y.property
    exact ⟨⟨x,hx⟩,Subtype.ext e⟩
  let E : B ≃ₗ[ℂ] D := LinearEquiv.ofBijective f hf
  have hE (x) : ‖E x‖ = ‖x‖ := hnorm' _
  have hE' (y) : ‖E.symm y‖ = ‖y‖ := by rw [← hE (E.symm y),E.apply_symm_apply]
  intro s ε hε
  obtain ⟨n,φ,ψ,hn,hφ,hψ,hp,hq,he⟩ := hn (s.image E.symm) ε hε
  refine ⟨n,φ.comp E.symm.toLinearMap,E.toLinearMap.comp ψ,hn,?_,?_,?_,?_,?_⟩
  · intro m T hT
    apply hφ m (fun i j => E.symm (T i j))
    apply (hpos m _).mp
    change PositiveBlock (fun i j => (E (E.symm (T i j))).val)
    simpa only [E.apply_symm_apply] using hT
  · intro m T hT
    exact (hpos m (fun i j => ψ (T i j))).mpr (hψ m T hT)
  · intro x
    exact (hp (E.symm x)).trans_eq (hE' x)
  · intro x
    exact (hE (ψ x)).trans_le (hq x)
  · intro x hx
    have h := he (E.symm x) (Finset.mem_image_of_mem _ hx)
    rw [← hE, map_sub, E.apply_symm_apply] at h
    exact h

-- The image of the algebraic tensor span is exactly the algebraic tensor span of the images.
lemma cut_span {I : Type*} {J : Type} (e : J → I)
    (P : Operators (Hilbert I) →L[ℂ] Operators (Hilbert J))
    (Q : Operators (Hilbert (I × I)) →L[ℂ] Operators (Hilbert (J × J)))
    (hp : ∀ T i j, entry (P T) i j = entry T (e i) (e j))
    (hq : ∀ T i j, entry (Q T) i j = entry T (e i.1,e i.2) (e j.1,e j.2))
    (kron : Operators (Hilbert I) → Operators (Hilbert I) → Operators (Hilbert (I × I)))
    (hk : ∀ S T i j, entry (kron S T) i j = entry S i.1 j.1 * entry T i.2 j.2)
    {A B : StarSubalgebra ℂ (Operators (Hilbert I))}
    {C D : StarSubalgebra ℂ (Operators (Hilbert J))}
    (hc : ∀ Y, Y ∈ C ↔ ∃ X ∈ A, P X = Y)
    (hd : ∀ Y, Y ∈ D ↔ ∃ X ∈ B, P X = Y) :
    (Submodule.span ℂ {X : Operators (Hilbert (I × I)) | ∃ S T : Operators (Hilbert I),
      S ∈ A ∧ T ∈ B ∧ ∀ i j : I × I, entry X i j = entry S i.1 j.1 * entry T i.2 j.2}).map
      Q.toLinearMap =
    Submodule.span ℂ {X : Operators (Hilbert (J × J)) | ∃ S T : Operators (Hilbert J),
      S ∈ C ∧ T ∈ D ∧ ∀ i j : J × J, entry X i j = entry S i.1 j.1 * entry T i.2 j.2} := by
  rw [Submodule.map_span]
  congr 1
  ext X
  constructor
  · rintro ⟨Y,⟨S,T,hs,ht,he⟩,rfl⟩
    refine ⟨P S,P T,(hc _).mpr ⟨S,hs,rfl⟩,(hd _).mpr ⟨T,ht,rfl⟩,?_⟩
    intro i j
    change entry (Q Y) i j = _
    rw [hq,he,hp,hp]
  · rintro ⟨S,T,hs,ht,he⟩
    obtain ⟨U,hu,rfl⟩ := (hc _).mp hs
    obtain ⟨V,hv,rfl⟩ := (hd _).mp ht
    refine ⟨kron U V,⟨U,V,hu,hv,hk U V⟩,?_⟩
    apply entries_ext
    intro i j
    change entry (Q (kron U V)) i j = _
    rw [hq,hk,he,hp,hp]

lemma closure_image {E : Type*} {F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Submodule ℂ E} {V : Submodule ℂ F} (Q : E →L[ℂ] F)
    (h : U.map Q.toLinearMap = V) {x : E} :
    (x ∈ U.topologicalClosure → Q x ∈ V.topologicalClosure) ∧
    ((∀ z ∈ U, ‖Q (x-z)‖ = ‖x-z‖) → Q x ∈ V.topologicalClosure → x ∈ U.topologicalClosure) := by
  subst V
  constructor
  · intro hx
    obtain ⟨y,hy,he⟩ := mem_closure_iff_seq_limit.mp (show x ∈ closure (U : Set _) from hx)
    exact mem_closure_iff_seq_limit.mpr ⟨fun n => Q (y n),
      fun n => Submodule.mem_map.mpr ⟨y n,hy n,rfl⟩,(Q.continuous.tendsto x).comp he⟩
  · intro hn hx
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp hx ε hε
    obtain ⟨z,hz,rfl⟩ := Submodule.mem_map.mp hy
    refine ⟨z,hz,?_⟩
    rw [dist_eq_norm,← hn z hz,map_sub]
    exact (dist_eq_norm _ _).symm.trans_lt hxy

-- Use a common set of coordinates on both legs. In the square also norm
-- every difference between the operator and an algebraic approximant.
set_option maxHeartbeats 3500000 in
lemma descend {I : Type*} (A B : StarSubalgebra ℂ (Operators (Hilbert I)))
    (hA : IsClosed (A : Set (Operators (Hilbert I)))) (hB : IsClosed (B : Set (Operators (Hilbert I))))
    (hle : A ≤ B) (hn : Nuclear B)
    (hsA : Small.{0} A) (hsB : Small.{0} B)
    (R : Operators (Hilbert (I × I))) (h1 : R ∈ spatial A B) (h2 : R ∈ spatial B A)
    (kron : Operators (Hilbert I) → Operators (Hilbert I) → Operators (Hilbert (I × I)))
    (hk : ∀ S T i j, entry (kron S T) i j = entry S i.1 j.1 * entry T i.2 j.2)
    (small_case : ∀ (J : Type) (C D : StarSubalgebra ℂ (Operators (Hilbert J))),
      IsClosed (C : Set (Operators (Hilbert J))) → IsClosed (D : Set (Operators (Hilbert J))) →
      C ≤ D → Nuclear D →
      ∀ X, X ∈ spatial C D → X ∈ spatial D C → X ∈ spatial C C) :
    R ∈ spatial A A := by
  classical
  let gens : Set (Operators (Hilbert (I × I))) :=
    {X | ∃ S T : Operators (Hilbert I), S ∈ A ∧ T ∈ A ∧
      ∀ i j : I × I, entry X i j = entry S i.1 j.1 * entry T i.2 j.2}
  have hg : Small.{0} gens := by
    refine sm_sub ?_ (sm_rng (fun p : A × A => kron p.1 p.2))
    rintro X ⟨S,T,hS,hT,he⟩
    exact ⟨(⟨S,hS⟩,⟨T,hT⟩),entries_ext fun i j => (hk S T i j).trans (he i j).symm⟩
  let U := Submodule.span ℂ gens
  have hU : Small.{0} U := sm_span hg
  let delta := fun z : U => R - z.val
  obtain ⟨w,hw,hq⟩ := norming_cut (Set.range delta) (sm_rng _)
  obtain ⟨u,hu,hp⟩ := norming_cut (B : Set (Operators (Hilbert I))) hsB
  obtain ⟨v,hv,ht⟩ := sm_pos B hsB
  let a := fun p : w => p.val.1
  let b := fun p : w => p.val.2
  obtain ⟨J,e,he,hsub,hinv⟩ := sm_invariant B hsB
    ((u ∪ v) ∪ (Set.range a ∪ Set.range b))
    (sm_union (sm_union hu hv) (sm_union (sm_rng _) (sm_rng _)))
  have hu' : u ⊆ Set.range e := fun _ h => hsub (Or.inl (Or.inl h))
  have hv' : v ⊆ Set.range e := fun _ h => hsub (Or.inl (Or.inr h))
  have hw' : w ⊆ Set.range (Prod.map e e) := by
    intro p h
    obtain ⟨i,hi⟩ := hsub (Or.inr (Or.inl (Set.mem_range_self (f := a) ⟨p,h⟩)))
    obtain ⟨j,hj⟩ := hsub (Or.inr (Or.inr (Set.mem_range_self (f := b) ⟨p,h⟩)))
    exact ⟨(i,j),Prod.ext hi hj⟩
  obtain ⟨L,hl,ha,hnl,hnl',hll,hi⟩ := restriction e he
  obtain ⟨P,hP,hpn⟩ := hp e he hu' L hnl hnl' hi
  have ep := cut_entries e hl ha hP
  have images := cut_algebra e B hinv ha hll hi hP hpn
  obtain ⟨C,hC,hc⟩ := images A hle
  obtain ⟨D,hD,hd⟩ := images B le_rfl
  have hp' := cut_positive B v ht (L := L) (fun x h => hi x (h.trans hv')) hP
  have hnD := cut_nuclear B D hn P hpn hp' hD
  have hCD : C ≤ D := by
    intro Y hY
    obtain ⟨X,hX,rfl⟩ := (hC Y).mp hY
    exact (hD _).mpr ⟨X,hle hX,rfl⟩
  obtain ⟨M,hm,hm',hnm,hnm',_,hj⟩ := restriction (Prod.map e e) (he.prodMap he)
  obtain ⟨Q,hQ,hqn⟩ := hq _ (he.prodMap he) hw' M hnm hnm' hj
  have eq := cut_entries (Prod.map e e) hm hm' hQ
  have h1' : Q R ∈ spatial C D := (closure_image Q (cut_span e P Q ep eq kron hk hC hD)).1 h1
  have h2' : Q R ∈ spatial D C := (closure_image Q (cut_span e P Q ep eq kron hk hD hC)).1 h2
  have hr := small_case J C D (hc hA) (hd hB) hCD hnD (Q R) h1' h2'
  exact (closure_image Q (cut_span e P Q ep eq kron hk hC hC)).2
    (fun z hz => hqn _ (Set.mem_range_self (f := delta) ⟨z,hz⟩)) hr

theorem main : H1 → H2 → type_of% @OMA.S_mo_206181.main := by
  intro ha hb I A B hA hB hle hnuc R h1 h2 _
  obtain ⟨C,D,hsC,hsD,hC,hD,hCA,hCD,hnD,h1',h2'⟩ := sm_pair hA hB hle hnuc h1 h2
  obtain ⟨kron,_,_,hk,_,_,_⟩ := coordinates I
  have hr := descend C D hC hD hCD hnD hsC hsD R h1' h2' kron hk (conclude ha hb)
  have hsub : spatial C C ≤ spatial A A := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (Submodule.isClosed_topologicalClosure _)
    rintro X ⟨S,T,hs,ht,he⟩
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨S,T,hCA hs,hCA ht,he⟩)
  exact hsub hr

end OMA.R_mo_206181_R1
