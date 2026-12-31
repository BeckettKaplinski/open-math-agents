import OMAStatements.S_mo_282468_c2

namespace MO282468C2Proof

open Polynomial OMA.S_mo_282468_c2

/-! ## Section 0: Polynomial, Matrix Degree, and Monicity Helpers -/

lemma coeff_mul_eq_of_natDegree_le {F : Type*} [Field F] {p q : F[X]} {m k : ℕ}
    (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ k) :
    (p * q).coeff (m + k) = p.coeff m * q.coeff k := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_single (m, k) ?_ ?_
  · intro x hx hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have hlt : m < x.1 ∨ k < x.2 := by
      by_contra h
      push Not at h
      have h1 : x.1 = m := by omega
      have h2 : x.2 = k := by omega
      exact hne (Prod.ext h1 h2)
    rcases hlt with h1 | h2
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h1), zero_mul]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq h2), mul_zero]
  · intro hmk
    exfalso
    exact hmk (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)

lemma natDegree_prod_le_sum {F : Type*} [Field F] {ι : Type*} (s : Finset ι)
    (f : ι → F[X]) (d : ι → ℕ) (h : ∀ i ∈ s, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, d i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact le_trans Polynomial.natDegree_mul_le
      (add_le_add (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma coeff_prod_eq_prod_coeff_of_natDegree_le {F : Type*} [Field F] {ι : Type*}
    (s : Finset ι) (f : ι → F[X]) (d : ι → ℕ) (h : ∀ i ∈ s, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (f i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    have ha_deg : (f a).natDegree ≤ d a := h a (Finset.mem_insert_self a s)
    have hs_deg : (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, d i :=
      natDegree_prod_le_sum s f d fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [coeff_mul_eq_of_natDegree_le ha_deg hs_deg,
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

lemma natDegree_le_rowDeg {F : Type*} [Field F] {n : ℕ} (D : Sq n F[X])
    (i j : Fin (n + 1)) : (D i j).natDegree ≤ rowDeg D i :=
  Finset.le_sup (f := fun j => (D i j).natDegree) (Finset.mem_univ j)

lemma rowDeg_le_iff {F : Type*} [Field F] {n : ℕ} {D : Sq n F[X]}
    {i : Fin (n + 1)} {d : ℕ} :
    rowDeg D i ≤ d ↔ ∀ j : Fin (n + 1), (D i j).natDegree ≤ d := by
  simp [rowDeg, Finset.sup_le_iff]

lemma rowDeg_le_matDeg {F : Type*} [Field F] {n : ℕ} (D : Sq n F[X])
    (i : Fin (n + 1)) : rowDeg D i ≤ matDeg D :=
  Finset.le_sup (f := rowDeg D) (Finset.mem_univ i)

lemma natDegree_le_matDeg {F : Type*} [Field F] {n : ℕ} (D : Sq n F[X])
    (i j : Fin (n + 1)) : (D i j).natDegree ≤ matDeg D :=
  le_trans (natDegree_le_rowDeg D i j) (rowDeg_le_matDeg D i)

lemma matDeg_le_iff {F : Type*} [Field F] {n : ℕ} {D : Sq n F[X]} {d : ℕ} :
    matDeg D ≤ d ↔ ∀ i j : Fin (n + 1), (D i j).natDegree ≤ d := by
  simp [matDeg, Finset.sup_le_iff, rowDeg_le_iff]

lemma natDegree_matPolyEquiv {F : Type*} [Field F] {n : ℕ} (P : Sq n F[X]) :
    (matPolyEquiv P).natDegree = matDeg P := by
  apply le_antisymm
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    ext i j
    rw [matPolyEquiv_coeff_apply, Matrix.zero_apply]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (natDegree_le_matDeg P i j) hk)
  · rw [matDeg_le_iff]
    intro i j
    by_cases h : P i j = 0
    · simp [h]
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      intro hzero
      have h1 : (matPolyEquiv P).coeff (P i j).natDegree i j = 0 := by
        rw [hzero, Matrix.zero_apply]
      rw [matPolyEquiv_coeff_apply] at h1
      exact (Polynomial.leadingCoeff_ne_zero.mpr h) h1

lemma isMonicMat_iff {F : Type*} [Field F] {n : ℕ} (P : Sq n F[X]) :
    IsMonicMat P ↔ ∀ i j : Fin (n + 1), (P i j).coeff (matDeg P) = (1 : Sq n F) i j := by
  unfold IsMonicMat Polynomial.Monic Polynomial.leadingCoeff
  rw [natDegree_matPolyEquiv]
  constructor
  · intro h i j
    have := congr_fun (congr_fun h i) j
    simpa [matPolyEquiv_coeff_apply] using this
  · intro h
    ext i j
    simpa [matPolyEquiv_coeff_apply] using h i j

lemma isMonicMat_of_coeff {F : Type*} [Field F] {n : ℕ} (P : Sq n F[X]) (d : ℕ)
    (hdeg : ∀ i j : Fin (n + 1), (P i j).natDegree ≤ d)
    (hcoeff : ∀ i j : Fin (n + 1), (P i j).coeff d = (1 : Sq n F) i j) :
    IsMonicMat P ∧ matDeg P = d := by
  have hle : matDeg P ≤ d := matDeg_le_iff.mpr hdeg
  have hge : d ≤ matDeg P := by
    have h00 : (P 0 0).coeff d ≠ 0 := by
      rw [hcoeff 0 0]
      simp
    exact le_trans (Polynomial.le_natDegree_of_ne_zero h00) (natDegree_le_matDeg P 0 0)
  have hmd : matDeg P = d := le_antisymm hle hge
  refine ⟨(isMonicMat_iff P).mpr ?_, hmd⟩
  simpa [hmd] using hcoeff

lemma isRowReduced_of_isMonicMat {F : Type*} [Field F] {n : ℕ} {P : Sq n F[X]}
    (hP : IsMonicMat P) : IsRowReduced P := by
  have hcoeff := (isMonicMat_iff P).mp hP
  have hrow : ∀ i : Fin (n + 1), rowDeg P i = matDeg P := by
    intro i
    apply le_antisymm (rowDeg_le_matDeg P i)
    have hii : (P i i).coeff (matDeg P) ≠ 0 := by
      rw [hcoeff i i]
      simp
    exact le_trans (Polynomial.le_natDegree_of_ne_zero hii) (natDegree_le_rowDeg P i i)
  have hlead : rowLeadMat P = 1 := by
    ext i j
    simp [rowLeadMat, hrow i, hcoeff i j]
  unfold IsRowReduced
  rw [hlead, Matrix.det_one]
  exact isUnit_one

/-! ## Section 1: Part 1 - Determinant and Predictable Degree Property -/

lemma rowReduced_det_coeff_top {F : Type*} [Field F] {n : ℕ} (D : Sq n F[X]) :
    (D.det).coeff (∑ i : Fin (n + 1), rowDeg D i) = (rowLeadMat D).det := by
  rw [Matrix.det_apply, Matrix.det_apply, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hprod :
      (∏ i : Fin (n + 1), D (σ i) i).coeff (∑ i : Fin (n + 1), rowDeg D i) =
      ∏ i : Fin (n + 1), rowLeadMat D (σ i) i := by
    have hsum : ∑ i : Fin (n + 1), rowDeg D (σ i) = ∑ i : Fin (n + 1), rowDeg D i :=
      Equiv.sum_comp σ (rowDeg D)
    rw [← hsum]
    exact coeff_prod_eq_prod_coeff_of_natDegree_le Finset.univ
      (fun i => D (σ i) i) (fun i => rowDeg D (σ i))
      (fun i _ => natDegree_le_rowDeg D (σ i) i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul, one_smul, hprod]
  · rw [hs, Units.smul_def, Units.smul_def, Units.val_neg, Units.val_one,
      neg_one_zsmul, neg_one_zsmul, Polynomial.coeff_neg, hprod]

lemma rowReduced_det_natDegree_le {F : Type*} [Field F] {n : ℕ} (D : Sq n F[X]) :
    D.det.natDegree ≤ ∑ i : Fin (n + 1), rowDeg D i := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [Matrix.det_apply, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun σ _ => ?_
  have hdeg : (∏ i : Fin (n + 1), D (σ i) i).natDegree ≤ ∑ i : Fin (n + 1), rowDeg D i := by
    rw [← Equiv.sum_comp σ (rowDeg D)]
    exact natDegree_prod_le_sum Finset.univ (fun i => D (σ i) i)
      (fun i => rowDeg D (σ i)) (fun i _ => natDegree_le_rowDeg D (σ i) i)
  have hzero : (∏ i : Fin (n + 1), D (σ i) i).coeff k = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hk)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul, hzero]
  · rw [hs, Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul,
      Polynomial.coeff_neg, hzero, neg_zero]

lemma rowReduced_det_props {F : Type*} [Field F] {n : ℕ} {D : Sq n F[X]}
    (hD : IsRowReduced D) :
    D.det ≠ 0 ∧ D.det.natDegree = ∑ i : Fin (n + 1), rowDeg D i := by
  have htop : (D.det).coeff (∑ i : Fin (n + 1), rowDeg D i) ≠ 0 := by
    rw [rowReduced_det_coeff_top]
    exact hD.ne_zero
  have hne : D.det ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at htop
    exact htop rfl
  have hdeg : D.det.natDegree = ∑ i : Fin (n + 1), rowDeg D i :=
    le_antisymm (rowReduced_det_natDegree_le D) (Polynomial.le_natDegree_of_ne_zero htop)
  exact ⟨hne, hdeg⟩

lemma predictable_degree {F : Type*} [Field F] {n : ℕ} {D : Sq n F[X]}
    (hD : IsRowReduced D) (Q : Sq n F[X]) (i : Fin (n + 1))
    (hQ : ∃ j : Fin (n + 1), Q i j ≠ 0) :
    (∃ j : Fin (n + 1), (Q * D) i j ≠ 0) ∧
    rowDeg (Q * D) i =
      (open Classical in
        (Finset.univ.filter (fun j : Fin (n + 1) => Q i j ≠ 0)).sup
          (fun j => (Q i j).natDegree + rowDeg D j)) := by
  classical
  set s := Finset.univ.filter (fun j : Fin (n + 1) => Q i j ≠ 0)
  set d := s.sup (fun j => (Q i j).natDegree + rowDeg D j)
  have hs_ne : s.Nonempty := by
    rcases hQ with ⟨j, hj⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  have hle : rowDeg (Q * D) i ≤ d := by
    rw [rowDeg_le_iff]
    intro k
    rw [Matrix.mul_apply]
    refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
    refine Finset.sup_le fun j _ => ?_
    dsimp only [Function.comp_apply]
    by_cases hj : Q i j = 0
    · simp [hj]
    · have hjs : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      have hterm : (Q i j * D j k).natDegree ≤ (Q i j).natDegree + rowDeg D j :=
        le_trans Polynomial.natDegree_mul_le
          (add_le_add le_rfl (natDegree_le_rowDeg D j k))
      exact le_trans hterm
        (Finset.le_sup (f := fun j => (Q i j).natDegree + rowDeg D j) hjs)
  let v : Fin (n + 1) → F := fun j =>
    if Q i j ≠ 0 ∧ (Q i j).natDegree + rowDeg D j = d then (Q i j).leadingCoeff else 0
  have hcoeff : ∀ k : Fin (n + 1),
      ((Q * D) i k).coeff d = Matrix.vecMul v (rowLeadMat D) k := by
    intro k
    rw [Matrix.mul_apply, Polynomial.finsetSum_coeff, Matrix.vecMul, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : Q i j = 0
    · simp [v, hj]
    · have hjs : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      have hjd : (Q i j).natDegree + rowDeg D j ≤ d :=
        Finset.le_sup (f := fun j => (Q i j).natDegree + rowDeg D j) hjs
      by_cases heq : (Q i j).natDegree + rowDeg D j = d
      · simp only [v, hj, heq, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        rw [← heq, Polynomial.leadingCoeff, rowLeadMat]
        exact coeff_mul_eq_of_natDegree_le le_rfl (natDegree_le_rowDeg D j k)
      · simp only [v, hj, heq, ne_eq, not_false_eq_true, and_false, ↓reduceIte, zero_mul]
        have hlt : (Q i j).natDegree + rowDeg D j < d := lt_of_le_of_ne hjd heq
        have hdeg_lt : (Q i j * D j k).natDegree < d :=
          lt_of_le_of_lt
            (le_trans Polynomial.natDegree_mul_le
              (add_le_add le_rfl (natDegree_le_rowDeg D j k)))
            hlt
        exact Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt
  have hv_ne : v ≠ 0 := by
    obtain ⟨j₀, hj₀_mem, hj₀_eq⟩ :=
      Finset.exists_mem_eq_sup s hs_ne (fun j => (Q i j).natDegree + rowDeg D j)
    have hj₀_ne : Q i j₀ ≠ 0 := (Finset.mem_filter.mp hj₀_mem).2
    have hd_eq : (Q i j₀).natDegree + rowDeg D j₀ = d := hj₀_eq.symm
    intro hv0
    have h0 : v j₀ = 0 := congr_fun hv0 j₀
    simp only [v, hj₀_ne, hd_eq, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at h0
    exact Polynomial.leadingCoeff_ne_zero.mpr hj₀_ne h0
  have hvm_ne : Matrix.vecMul v (rowLeadMat D) ≠ 0 := by
    intro h0
    apply hv_ne
    calc v = Matrix.vecMul v 1 := (Matrix.vecMul_one v).symm
      _ = Matrix.vecMul v (rowLeadMat D * (rowLeadMat D)⁻¹) := by
            rw [Matrix.mul_nonsing_inv (rowLeadMat D) hD]
      _ = Matrix.vecMul (Matrix.vecMul v (rowLeadMat D)) (rowLeadMat D)⁻¹ := by
            rw [Matrix.vecMul_vecMul]
      _ = 0 := by rw [h0, Matrix.zero_vecMul]
  have hk_ex : ∃ k : Fin (n + 1), Matrix.vecMul v (rowLeadMat D) k ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hvm_ne (funext hall)
  rcases hk_ex with ⟨k, hk⟩
  rw [← hcoeff k] at hk
  have hne : (Q * D) i k ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hk
    exact hk rfl
  have hge : d ≤ rowDeg (Q * D) i :=
    le_trans (Polynomial.le_natDegree_of_ne_zero hk) (natDegree_le_rowDeg (Q * D) i k)
  exact ⟨⟨k, hne⟩, le_antisymm hle hge⟩

/-! ## Section 2a: Existence of a Row-Reduced Principal Generator -/

lemma inLeftIdeal_iff_rows_mem {F : Type*} [Field F] {n : ℕ} (A B P : Sq n F[X]) :
    InLeftIdeal A B P ↔ ∀ i : Fin (n + 1), P i ∈ rowIdealSubmodule A B := by
  constructor
  · rintro ⟨U, V, rfl⟩ i
    have hrow : (U * A + V * B) i =
        (∑ j : Fin (n + 1), U i j • A j) + (∑ j : Fin (n + 1), V i j • B j) := by
      ext k
      simp [Matrix.mul_apply, Finset.sum_apply]
    rw [hrow]
    refine Submodule.add_mem _ ?_ ?_
    · refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span (Or.inl ⟨j, rfl⟩)
    · refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
  · intro h
    have hsplit : ∀ i : Fin (n + 1),
        ∃ u v : Fin (n + 1) → F[X],
          P i = (∑ j : Fin (n + 1), u j • A j) + (∑ j : Fin (n + 1), v j • B j) := by
      intro i
      have hi : P i ∈ Submodule.span F[X] (Set.range A) ⊔ Submodule.span F[X] (Set.range B) := by
        simpa [rowIdealSubmodule, Submodule.span_union] using h i
      rcases Submodule.mem_sup.mp hi with ⟨x, hx, y, hy, hxy⟩
      obtain ⟨u, hu⟩ := (Submodule.mem_span_range_iff_exists_fun F[X]).mp hx
      obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun F[X]).mp hy
      exact ⟨u, v, by rw [← hxy, hu, hv]⟩
    choose U V hUV using hsplit
    refine ⟨Matrix.of U, Matrix.of V, Matrix.ext fun i k => ?_⟩
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    have := congr_fun (hUV i) k
    simpa [Finset.sum_apply, Matrix.of_apply] using this

lemma exists_mul_eq_iff_rows_mem_span {F : Type*} [Field F] {n : ℕ} (D P : Sq n F[X]) :
    (∃ Q : Sq n F[X], P = Q * D) ↔
      ∀ i : Fin (n + 1), P i ∈ Submodule.span F[X] (Set.range D) := by
  constructor
  · rintro ⟨Q, rfl⟩ i
    have hrow : (Q * D) i = ∑ j : Fin (n + 1), Q i j • D j := by
      ext k
      simp [Matrix.mul_apply, Finset.sum_apply]
    rw [hrow]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · intro h
    have hex : ∀ i : Fin (n + 1), ∃ q : Fin (n + 1) → F[X],
        P i = ∑ j : Fin (n + 1), q j • D j := by
      intro i
      obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun F[X]).mp (h i)
      exact ⟨q, hq.symm⟩
    choose Q hQ using hex
    refine ⟨Matrix.of Q, Matrix.ext fun i k => ?_⟩
    rw [Matrix.mul_apply]
    have := congr_fun (hQ i) k
    simpa [Finset.sum_apply, Matrix.of_apply] using this

lemma exists_principal_generator {F : Type*} [Field F] {n : ℕ} (A B : Sq n F[X])
    (hA : IsMonicMat A) :
    ∃ D : Sq n F[X], D.det ≠ 0 ∧
      ∀ P : Sq n F[X], InLeftIdeal A B P ↔ ∃ Q : Sq n F[X], P = Q * D := by
  let L := rowIdealSubmodule A B
  let stdB : Module.Basis (Fin (n + 1)) F[X] (Fin (n + 1) → F[X]) :=
    Pi.basisFun F[X] (Fin (n + 1))
  obtain ⟨m, bL⟩ := L.basisOfPid stdB
  have : Module.Finite F[X] L := Module.Finite.of_basis bL
  have hfinL : Module.finrank F[X] L = m := by
    simpa using Module.finrank_eq_card_basis bL
  have hm_le : m ≤ n + 1 := by
    calc m = Module.finrank F[X] L := hfinL.symm
      _ ≤ Module.finrank F[X] (Fin (n + 1) → F[X]) := Submodule.finrank_le L
      _ = n + 1 := by simp [Module.finrank_eq_card_basis stdB]
  have hAdet : A.det ≠ 0 := (rowReduced_det_props (isRowReduced_of_isMonicMat hA)).1
  have hadj_mem : ∀ i : Fin (n + 1),
      (A.det • Pi.single i (1 : F[X])) ∈ L := by
    intro i
    have hmem : InLeftIdeal A B (A.adjugate * A) := ⟨A.adjugate, 0, by simp⟩
    have hrow := (inLeftIdeal_iff_rows_mem A B (A.adjugate * A)).mp hmem i
    have heq : (A.adjugate * A) i = A.det • Pi.single i (1 : F[X]) := by
      rw [Matrix.adjugate_mul]
      ext j
      simp [Matrix.smul_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
    rwa [heq] at hrow
  let v : Fin (n + 1) → L := fun i => ⟨A.det • Pi.single i (1 : F[X]), hadj_mem i⟩
  have hv_li : LinearIndependent F[X] v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hval : (∑ j : Fin (n + 1), g j • (v j : Fin (n + 1) → F[X])) i = 0 := by
      have hsub : (∑ j : Fin (n + 1), g j • v j : L).1 = 0 := by rw [hg]; rfl
      have h1 : (∑ j : Fin (n + 1), g j • (v j : Fin (n + 1) → F[X])) = 0 := by
        simpa [Submodule.coe_sum, Submodule.coe_smul] using hsub
      exact congr_fun h1 i
    have hgi : g i * A.det = 0 := by
      simpa [v, Finset.sum_apply, Pi.single_apply, mul_comm] using hval
    exact (mul_eq_zero.mp hgi).resolve_right hAdet
  have hle_m : n + 1 ≤ m := by
    have := hv_li.fintype_card_le_finrank
    simpa [hfinL] using this
  have hm_eq : m = n + 1 := le_antisymm hm_le hle_m
  let bL' : Module.Basis (Fin (n + 1)) F[X] L := bL.reindex (finCongr hm_eq)
  let D : Sq n F[X] := fun i => (bL' i : Fin (n + 1) → F[X])
  have hspan : Submodule.span F[X] (Set.range D) = L := by
    have htop : Submodule.span F[X] (Set.range bL') = ⊤ := bL'.span_eq
    have hmap := congr_arg (Submodule.map L.subtype) htop
    rw [Submodule.map_span, ← Set.range_comp] at hmap
    simpa [D, Submodule.map_top, Submodule.range_subtype, Function.comp_def] using hmap
  have hgen : ∀ P : Sq n F[X], InLeftIdeal A B P ↔ ∃ Q : Sq n F[X], P = Q * D := by
    intro P
    rw [inLeftIdeal_iff_rows_mem, exists_mul_eq_iff_rows_mem_span, hspan]
  have hDdet : D.det ≠ 0 := by
    obtain ⟨Q, hQ⟩ := (hgen A).mp ⟨1, 0, by simp⟩
    intro h0
    apply hAdet
    rw [hQ, Matrix.det_mul, h0, mul_zero]
  exact ⟨D, hDdet, hgen⟩

lemma row_reduce_step {F : Type*} [Field F] {n : ℕ} (A B : Sq n F[X]) :
    ∀ S : ℕ, ∀ D : Sq n F[X],
      (∑ i : Fin (n + 1), rowDeg D i) = S →
      D.det ≠ 0 →
      (∀ P : Sq n F[X], InLeftIdeal A B P ↔ ∃ Q : Sq n F[X], P = Q * D) →
      ∃ D' : Sq n F[X], IsRowReduced D' ∧
        (∀ P : Sq n F[X], InLeftIdeal A B P ↔ ∃ Q : Sq n F[X], P = Q * D') := by
  intro S
  induction S using Nat.strong_induction_on with
  | h S ih =>
    intro D hS hdet hgen
    by_cases hrr : IsRowReduced D
    · exact ⟨D, hrr, hgen⟩
    · classical
      have hdet0 : (rowLeadMat D).det = 0 := by
        by_contra hne
        exact hrr (isUnit_iff_ne_zero.mpr hne)
      obtain ⟨c, hc_ne, hc_mul⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet0
      set s := Finset.univ.filter (fun i : Fin (n + 1) => c i ≠ 0)
      have hs_ne : s.Nonempty := by
        have : ∃ i : Fin (n + 1), c i ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hc_ne (funext hall)
        rcases this with ⟨i, hi⟩
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      obtain ⟨i₀, hi₀_mem, hi₀_max⟩ := Finset.exists_max_image s (rowDeg D) hs_ne
      have hci₀ : c i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
      have hdeg_le : ∀ j : Fin (n + 1), c j ≠ 0 → rowDeg D j ≤ rowDeg D i₀ :=
        fun j hj => hi₀_max j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
      let p : Fin (n + 1) → F[X] := fun j =>
        if c j = 0 then 0
        else Polynomial.C (c j * (c i₀)⁻¹) * (X : F[X]) ^ (rowDeg D i₀ - rowDeg D j)
      have hpi₀ : p i₀ = 1 := by
        dsimp only [p]
        rw [if_neg hci₀, mul_inv_cancel₀ hci₀, Nat.sub_self, pow_zero, map_one, mul_one]
      let U : Sq n F[X] := fun i j =>
        if i = i₀ then p j else if i = j then 1 else 0
      let Uinv : Sq n F[X] := fun i j =>
        if i = i₀ then (if j = i₀ then 1 else -p j) else if i = j then 1 else 0
      have hUinvU : Uinv * U = 1 := by
        refine Matrix.ext fun i k => ?_
        rw [Matrix.mul_apply, Matrix.one_apply]
        by_cases hi : i = i₀
        · subst hi
          by_cases hk : i = k
          · subst hk
            rw [Finset.sum_eq_single i]
            · simp [U, Uinv, hpi₀]
            · intro j _ hj
              simp [U, Uinv, hj]
            · intro h; exact absurd (Finset.mem_univ i) h
          · simp only [hk, ↓reduceIte]
            have hsum : (∑ j : Fin (n + 1), Uinv i j * U j k) =
                Uinv i i * U i k + Uinv i k * U k k := by
              have hsub : ∀ j : Fin (n + 1), j ≠ i → j ≠ k → Uinv i j * U j k = 0 := by
                intro j hji hjk
                simp [U, Uinv, hji, hjk]
              rw [← Finset.sum_subset (s₁ := {i, k}) (Finset.subset_univ _)]
              · rw [Finset.sum_pair hk]
              · intro j _ hj
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
                exact hsub j hj.1 hj.2
            rw [hsum]
            simp [U, Uinv, Ne.symm hk]
        · rw [Finset.sum_eq_single i]
          · simp [U, Uinv, hi]
          · intro j _ hji
            simp [Uinv, hi, Ne.symm hji]
          · intro h; exact absurd (Finset.mem_univ i) h
      let D' : Sq n F[X] := U * D
      have hUdet : U.det ≠ 0 := by
        intro h0
        have h1 : (Uinv * U).det = 1 := by rw [hUinvU, Matrix.det_one]
        rw [Matrix.det_mul, h0, mul_zero] at h1
        exact zero_ne_one h1
      have hD'det : D'.det ≠ 0 := by
        dsimp [D']
        rw [Matrix.det_mul]
        exact mul_ne_zero hUdet hdet
      have hD'gen : ∀ P : Sq n F[X], InLeftIdeal A B P ↔ ∃ Q : Sq n F[X], P = Q * D' := by
        intro P
        rw [hgen P]
        constructor
        · rintro ⟨Q, rfl⟩
          refine ⟨Q * Uinv, ?_⟩
          calc Q * D = Q * (1 * D) := by simp
            _ = Q * ((Uinv * U) * D) := by rw [hUinvU]
            _ = Q * Uinv * D' := by simp [D', Matrix.mul_assoc]
        · rintro ⟨Q, rfl⟩
          exact ⟨Q * U, by simp [D', Matrix.mul_assoc]⟩
      have hrow_ne : ∀ i : Fin (n + 1), i ≠ i₀ → rowDeg D' i = rowDeg D i := by
        intro i hi
        have hri : ∀ k : Fin (n + 1), D' i k = D i k := by
          intro k
          dsimp [D']
          rw [Matrix.mul_apply, Finset.sum_eq_single i]
          · simp [U, hi]
          · intro j _ hji
            simp [U, hi, Ne.symm hji]
          · intro h; exact absurd (Finset.mem_univ i) h
        simp [rowDeg, hri]
      have hdeg_i₀_le : ∀ k : Fin (n + 1), (D' i₀ k).natDegree ≤ rowDeg D i₀ := by
        intro k
        dsimp [D']
        rw [Matrix.mul_apply]
        refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
        refine Finset.sup_le fun j _ => ?_
        dsimp only [Function.comp_apply]
        simp only [U, ↓reduceIte]
        by_cases hcj : c j = 0
        · simp [p, hcj]
        · simp only [p, hcj, ↓reduceIte]
          have hjle := hdeg_le j hcj
          have h1 : (Polynomial.C (c j * (c i₀)⁻¹) *
              (X : F[X]) ^ (rowDeg D i₀ - rowDeg D j)).natDegree ≤
              rowDeg D i₀ - rowDeg D j :=
            le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
          have h2 : (Polynomial.C (c j * (c i₀)⁻¹) *
              (X : F[X]) ^ (rowDeg D i₀ - rowDeg D j) * D j k).natDegree ≤
              (rowDeg D i₀ - rowDeg D j) + rowDeg D j :=
            le_trans Polynomial.natDegree_mul_le (add_le_add h1 (natDegree_le_rowDeg D j k))
          omega
      have hcoeff_i₀ : ∀ k : Fin (n + 1), (D' i₀ k).coeff (rowDeg D i₀) = 0 := by
        intro k
        dsimp [D']
        rw [Matrix.mul_apply, Polynomial.finsetSum_coeff]
        have hterm : ∀ j : Fin (n + 1),
            (U i₀ j * D j k).coeff (rowDeg D i₀) =
              (c i₀)⁻¹ * (c j * rowLeadMat D j k) := by
          intro j
          simp only [U, ↓reduceIte]
          by_cases hcj : c j = 0
          · simp [p, hcj]
          · simp only [p, hcj, ↓reduceIte]
            have hjle := hdeg_le j hcj
            have hadd : rowDeg D j + (rowDeg D i₀ - rowDeg D j) = rowDeg D i₀ := by omega
            have hpow_c :
                ((X : F[X]) ^ (rowDeg D i₀ - rowDeg D j) * D j k).coeff (rowDeg D i₀) =
                  (D j k).coeff (rowDeg D j) := by
              simpa [hadd] using
                Polynomial.coeff_X_pow_mul (D j k) (rowDeg D i₀ - rowDeg D j) (rowDeg D j)
            rw [mul_assoc, Polynomial.coeff_C_mul, hpow_c]
            simp only [rowLeadMat]
            ring
        simp_rw [hterm, ← Finset.mul_sum]
        have hvm : ∑ j : Fin (n + 1), c j * rowLeadMat D j k = 0 := by
          have := congr_fun hc_mul k
          simpa [Matrix.vecMul, dotProduct] using this
        rw [hvm, mul_zero]
      have hpos : 0 < rowDeg D i₀ := by
        by_contra h0
        have hzero : rowDeg D i₀ = 0 := by omega
        have hrow0 : ∀ k : Fin (n + 1), D' i₀ k = 0 := by
          intro k
          ext m
          cases m with
          | zero => simpa [hzero] using hcoeff_i₀ k
          | succ m =>
            have hlt : (D' i₀ k).natDegree < m + 1 := by
              have := hdeg_i₀_le k
              omega
            simpa using Polynomial.coeff_eq_zero_of_natDegree_lt hlt
        exact hD'det (Matrix.det_eq_zero_of_row_eq_zero i₀ hrow0)
      have hrow_lt : rowDeg D' i₀ < rowDeg D i₀ := by
        have hle' : rowDeg D' i₀ ≤ rowDeg D i₀ - 1 := by
          rw [rowDeg_le_iff]
          intro k
          have hk_le := hdeg_i₀_le k
          have hk_ne : (D' i₀ k).natDegree ≠ rowDeg D i₀ := by
            intro heq
            have hne0 : D' i₀ k ≠ 0 := by
              intro h0
              rw [h0, Polynomial.natDegree_zero] at heq
              omega
            have hlc := Polynomial.leadingCoeff_ne_zero.mpr hne0
            rw [Polynomial.leadingCoeff, heq] at hlc
            exact hlc (hcoeff_i₀ k)
          omega
        omega
      have hS' : ∑ i : Fin (n + 1), rowDeg D' i < S := by
        rw [← hS]
        refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, hrow_lt⟩
        by_cases hi : i = i₀
        · subst hi; exact le_of_lt hrow_lt
        · rw [hrow_ne i hi]
      exact ih (∑ i : Fin (n + 1), rowDeg D' i) hS' D' rfl hD'det hD'gen

lemma exists_rowReduced_generator {F : Type*} [Field F] {n : ℕ} (A B : Sq n F[X])
    (hA : IsMonicMat A) :
    ∃ D : Sq n F[X], IsRowReduced D ∧
      ∀ P : Sq n F[X], InLeftIdeal A B P ↔ ∃ Q : Sq n F[X], P = Q * D := by
  obtain ⟨D₀, hdet, hgen⟩ := exists_principal_generator A B hA
  exact row_reduce_step A B (∑ i : Fin (n + 1), rowDeg D₀ i) D₀ rfl hdet hgen

/-! ## Section 2b: Constructive Minimum Monic C and Minimum Nonzero E -/

lemma minMonic_props {F : Type*} [Field F] {n : ℕ} {A B D : Sq n F[X]}
    (hD : IsRowReduced D)
    (hgen : ∀ P : Sq n F[X], InLeftIdeal A B P ↔ ∃ Q : Sq n F[X], P = Q * D) :
    let C := minMonicFromRowReduced D
    InLeftIdeal A B C ∧
    IsMonicMat C ∧
    matDeg C = matDeg D ∧
    (∀ P : Sq n F[X], InLeftIdeal A B P → IsMonicMat P → matDeg D ≤ matDeg P) := by
  dsimp only
  let d := matDeg D
  let diagX : Sq n F[X] := Matrix.diagonal (fun i : Fin (n + 1) => (X : F[X]) ^ (d - rowDeg D i))
  let L_inv : Sq n F := (rowLeadMat D)⁻¹
  let M : Sq n F[X] := diagX * D
  have hC_eq : minMonicFromRowReduced D = L_inv.map Polynomial.C * M := by
    simp [minMonicFromRowReduced, L_inv, M, diagX, d, Matrix.mul_assoc]
  have hC_in : InLeftIdeal A B (minMonicFromRowReduced D) := by
    rw [hgen]
    exact ⟨L_inv.map Polynomial.C * diagX, rfl⟩
  have hM_entry : ∀ i j : Fin (n + 1), M i j = (X : F[X]) ^ (d - rowDeg D i) * D i j := by
    intro i j
    simp [M, diagX, Matrix.diagonal_mul]
  have hM_deg : ∀ i j : Fin (n + 1), (M i j).natDegree ≤ d := by
    intro i j
    rw [hM_entry]
    have hri : rowDeg D i ≤ d := rowDeg_le_matDeg D i
    have h1 : ((X : F[X]) ^ (d - rowDeg D i) * D i j).natDegree ≤
        (d - rowDeg D i) + rowDeg D i :=
      le_trans Polynomial.natDegree_mul_le (by
        have := natDegree_le_rowDeg D i j
        simp only [Polynomial.natDegree_X_pow]
        omega)
    omega
  have hM_coeff : ∀ i j : Fin (n + 1), (M i j).coeff d = rowLeadMat D i j := by
    intro i j
    rw [hM_entry]
    have hri : rowDeg D i ≤ d := rowDeg_le_matDeg D i
    have hadd : rowDeg D i + (d - rowDeg D i) = d := by omega
    simpa [hadd, rowLeadMat] using
      Polynomial.coeff_X_pow_mul (D i j) (d - rowDeg D i) (rowDeg D i)
  have hC_deg : ∀ i j : Fin (n + 1), (minMonicFromRowReduced D i j).natDegree ≤ d := by
    intro i j
    rw [hC_eq, Matrix.mul_apply]
    refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
    refine Finset.sup_le fun k _ => ?_
    dsimp only [Function.comp_apply]
    rw [Matrix.map_apply]
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (hM_deg k j)
  have hC_coeff : ∀ i j : Fin (n + 1),
      (minMonicFromRowReduced D i j).coeff d = (1 : Sq n F) i j := by
    intro i j
    rw [hC_eq, Matrix.mul_apply, Polynomial.finsetSum_coeff]
    have hterm : ∀ k : Fin (n + 1),
        (L_inv.map Polynomial.C i k * M k j).coeff d = L_inv i k * rowLeadMat D k j := by
      intro k
      rw [Matrix.map_apply, Polynomial.coeff_C_mul, hM_coeff]
    simp_rw [hterm]
    have hinv : L_inv * rowLeadMat D = 1 := Matrix.nonsing_inv_mul (rowLeadMat D) hD
    have := congr_fun (congr_fun hinv i) j
    simpa [Matrix.mul_apply] using this
  obtain ⟨hC_monic, hC_mdeg⟩ := isMonicMat_of_coeff (minMonicFromRowReduced D) d hC_deg hC_coeff
  have hmin : ∀ P : Sq n F[X], InLeftIdeal A B P → IsMonicMat P → matDeg D ≤ matDeg P := by
    intro P hP_in hP_monic
    obtain ⟨Q, rfl⟩ := (hgen P).mp hP_in
    by_contra hlt
    push Not at hlt
    obtain ⟨j₀, -, hj₀⟩ :=
      Finset.exists_mem_eq_sup Finset.univ (Finset.univ_nonempty (α := Fin (n + 1))) (rowDeg D)
    have hmd_eq : matDeg D = rowDeg D j₀ := hj₀
    have hcol0 : ∀ i : Fin (n + 1), Q i j₀ = 0 := by
      intro i
      by_contra hne
      have hpd := (predictable_degree hD Q i ⟨j₀, hne⟩).2
      have hj₀_le : matDeg D ≤ rowDeg (Q * D) i := by
        rw [hpd, hmd_eq]
        classical
        have hmem : j₀ ∈ Finset.univ.filter (fun j : Fin (n + 1) => Q i j ≠ 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hne⟩
        exact le_trans (Nat.le_add_left _ _)
          (Finset.le_sup (f := fun j => (Q i j).natDegree + rowDeg D j) hmem)
      have := le_trans hj₀_le (rowDeg_le_matDeg (Q * D) i)
      omega
    have hQdet : Q.det = 0 := Matrix.det_eq_zero_of_column_eq_zero j₀ hcol0
    have hPdet : (Q * D).det ≠ 0 :=
      (rowReduced_det_props (isRowReduced_of_isMonicMat hP_monic)).1
    rw [Matrix.det_mul, hQdet, zero_mul] at hPdet
    exact hPdet rfl
  exact ⟨hC_in, hC_monic, hC_mdeg, hmin⟩

lemma minNonzero_props {F : Type*} [Field F] {n : ℕ} {A B D : Sq n F[X]}
    (hD : IsRowReduced D)
    (hgen : ∀ P : Sq n F[X], InLeftIdeal A B P ↔ ∃ Q : Sq n F[X], P = Q * D) :
    ∃ i_min : Fin (n + 1),
      let d_min := Finset.univ.inf' Finset.univ_nonempty (rowDeg D)
      let E : Sq n F[X] := Matrix.single 0 i_min (1 : F[X]) * D
      rowDeg D i_min = d_min ∧
      InLeftIdeal A B E ∧
      E ≠ 0 ∧
      matDeg E = d_min ∧
      (∀ P : Sq n F[X], InLeftIdeal A B P → P ≠ 0 → d_min ≤ matDeg P) := by
  let d_min := Finset.univ.inf' (Finset.univ_nonempty (α := Fin (n + 1))) (rowDeg D)
  obtain ⟨i_min, -, hi_min⟩ :=
    Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin (n + 1))) (rowDeg D)
  have hd_eq : rowDeg D i_min = d_min := hi_min.symm
  refine ⟨i_min, ?_⟩
  dsimp only
  let E : Sq n F[X] := Matrix.single 0 i_min (1 : F[X]) * D
  have hE0 : ∀ j : Fin (n + 1), E 0 j = D i_min j := by
    intro j
    simp [E, Matrix.single_mul_apply_same]
  have hE_ne0 : ∀ i : Fin (n + 1), i ≠ 0 → ∀ j : Fin (n + 1), E i j = 0 := by
    intro i hi j
    simp [E, Matrix.mul_apply, Matrix.single, hi.symm]
  have hE_in : InLeftIdeal A B E := (hgen E).mpr ⟨Matrix.single 0 i_min 1, rfl⟩
  have hE_nz : E ≠ 0 := by
    intro h0
    have hrow0 : ∀ j : Fin (n + 1), D i_min j = 0 := by
      intro j
      rw [← hE0 j, h0, Matrix.zero_apply]
    exact (rowReduced_det_props hD).1 (Matrix.det_eq_zero_of_row_eq_zero i_min hrow0)
  have hE_deg : matDeg E = d_min := by
    have hrowE0 : rowDeg E 0 = d_min := by
      rw [← hd_eq]
      simp [rowDeg, hE0]
    apply le_antisymm
    · rw [matDeg_le_iff]
      intro i j
      by_cases hi : i = 0
      · subst hi
        rw [hE0, ← hd_eq]
        exact natDegree_le_rowDeg D i_min j
      · rw [hE_ne0 i hi j]
        simp
    · rw [← hrowE0]
      exact rowDeg_le_matDeg E 0
  have hmin : ∀ P : Sq n F[X], InLeftIdeal A B P → P ≠ 0 → d_min ≤ matDeg P := by
    intro P hP_in hP_ne
    obtain ⟨Q, rfl⟩ := (hgen P).mp hP_in
    have hQ_ne : Q ≠ 0 := by
      intro h0
      exact hP_ne (by simp [h0])
    have hij : ∃ i j : Fin (n + 1), Q i j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hQ_ne (Matrix.ext hall)
    rcases hij with ⟨i, j, hij⟩
    have hpd := (predictable_degree hD Q i ⟨j, hij⟩).2
    have hd_le_j : d_min ≤ rowDeg D j := Finset.inf'_le (rowDeg D) (Finset.mem_univ j)
    have hj_le_row : rowDeg D j ≤ rowDeg (Q * D) i := by
      rw [hpd]
      classical
      have hmem : j ∈ Finset.univ.filter (fun k : Fin (n + 1) => Q i k ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩
      exact le_trans (Nat.le_add_left _ _)
        (Finset.le_sup (f := fun k => (Q i k).natDegree + rowDeg D k) hmem)
    exact le_trans hd_le_j (le_trans hj_le_row (rowDeg_le_matDeg (Q * D) i))
  exact ⟨hd_eq, hE_in, hE_nz, hE_deg, hmin⟩

/-! ## Section 2c: Krylov Subspace Stabilization -/

lemma krylov_mono {F : Type*} [Field F] {n : ℕ} (A B : Sq n F[X]) {k d : ℕ} (h : k ≤ d) :
    krylovSubspace A B k ≤ krylovSubspace A B d := by
  refine Submodule.span_mono ?_
  rintro q ⟨r, hr, j, rfl⟩
  exact ⟨r, lt_of_lt_of_le hr h, j, rfl⟩

lemma monic_row_decomp {F : Type*} [Field F] {n : ℕ} {C : Sq n F[X]} (hC : IsMonicMat C)
    (j : Fin (n + 1)) (t : ℕ) :
    ((X : F[X]) ^ t) • C j =
      Pi.single j ((X : F[X]) ^ (matDeg C + t)) +
        ∑ l : Fin (n + 1), ∑ r ∈ Finset.range (matDeg C),
          ((C j l).coeff r) • (Pi.single l ((X : F[X]) ^ (r + t)) : Fin (n + 1) → F[X]) := by
  have hcoeff := (isMonicMat_iff C).mp hC
  funext l
  simp only [Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul,
    Polynomial.smul_eq_C_mul]
  have hsingle_sum : (∑ l' : Fin (n + 1), ∑ r ∈ Finset.range (matDeg C),
      Polynomial.C ((C j l').coeff r) *
        (Pi.single l' ((X : F[X]) ^ (r + t)) : Fin (n + 1) → F[X]) l) =
      ∑ r ∈ Finset.range (matDeg C), Polynomial.C ((C j l).coeff r) * (X : F[X]) ^ (r + t) := by
    rw [Finset.sum_eq_single l]
    · simp [Pi.single_eq_same]
    · intro l' _ hl'
      refine Finset.sum_eq_zero fun r _ => ?_
      simp [Pi.single_eq_of_ne (Ne.symm hl')]
    · intro h; exact absurd (Finset.mem_univ l) h
  rw [hsingle_sum]
  have hCjl : C j l =
      ∑ r ∈ Finset.range (matDeg C + 1), Polynomial.C ((C j l).coeff r) * (X : F[X]) ^ r :=
    (C j l).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (natDegree_le_matDeg C j l))
  rw [Finset.sum_range_succ] at hCjl
  have htop : Polynomial.C ((C j l).coeff (matDeg C)) * (X : F[X]) ^ (matDeg C) =
      (Pi.single j ((X : F[X]) ^ (matDeg C)) : Fin (n + 1) → F[X]) l := by
    rw [hcoeff j l]
    by_cases hjl : l = j
    · subst hjl; simp [Pi.single_eq_same]
    · simp [Ne.symm hjl]
  conv_lhs => rw [hCjl, htop, mul_add, Finset.mul_sum]
  have h1 : (X : F[X]) ^ t * (Pi.single j ((X : F[X]) ^ (matDeg C)) : Fin (n + 1) → F[X]) l =
      (Pi.single j ((X : F[X]) ^ (matDeg C + t)) : Fin (n + 1) → F[X]) l := by
    by_cases hjl : l = j
    · subst hjl; simp [Pi.single_eq_same, pow_add, mul_comm]
    · simp [Pi.single_eq_of_ne hjl]
  rw [h1, add_comm]
  refine congr_arg
    ((Pi.single j ((X : F[X]) ^ (matDeg C + t)) : Fin (n + 1) → F[X]) l + ·) ?_
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [pow_add]
  ring

lemma krylov_iff_exists_monic {F : Type*} [Field F] {n : ℕ} (A B : Sq n F[X]) (d : ℕ) :
    (∃ C : Sq n F[X], InLeftIdeal A B C ∧ IsMonicMat C ∧ matDeg C ≤ d) ↔
      krylovSubspace A B d = ⊤ := by
  let L := rowIdealSubmodule A B
  let mkF : (Fin (n + 1) → F[X]) →ₗ[F] (Fin (n + 1) → F[X]) ⧸ L :=
    L.mkQ.restrictScalars F
  have hmkF : ∀ v : Fin (n + 1) → F[X], mkF v = Submodule.Quotient.mk (p := L) v := fun _ => rfl
  constructor
  · rintro ⟨C, hC_in, hC_monic, hC_deg⟩
    have hVk : krylovSubspace A B (matDeg C) = ⊤ := by
      have hpow : ∀ m : ℕ, ∀ j : Fin (n + 1),
          (Submodule.Quotient.mk (p := L) (Pi.single j ((X : F[X]) ^ m))) ∈
            krylovSubspace A B (matDeg C) := by
        intro m
        induction m using Nat.strong_induction_on with
        | h m ih =>
          intro j
          by_cases hm : m < matDeg C
          · exact Submodule.subset_span ⟨m, hm, j, rfl⟩
          · push Not at hm
            set t := m - matDeg C
            have hmt : matDeg C + t = m := by omega
            have hCjL : C j ∈ L := (inLeftIdeal_iff_rows_mem A B C).mp hC_in j
            have hXtCjL : ((X : F[X]) ^ t) • C j ∈ L := Submodule.smul_mem L _ hCjL
            have hmk0 : mkF (((X : F[X]) ^ t) • C j) = 0 :=
              (Submodule.Quotient.mk_eq_zero L).mpr hXtCjL
            rw [monic_row_decomp hC_monic j t, hmt, map_add, map_sum] at hmk0
            simp_rw [map_sum, map_smul, hmkF] at hmk0
            have heq :
                Submodule.Quotient.mk (p := L) (Pi.single j ((X : F[X]) ^ m)) =
                - ∑ l : Fin (n + 1), ∑ r ∈ Finset.range (matDeg C),
                    ((C j l).coeff r) •
                      Submodule.Quotient.mk (p := L) (Pi.single l ((X : F[X]) ^ (r + t))) :=
              eq_neg_of_add_eq_zero_left hmk0
            rw [heq]
            refine Submodule.neg_mem _ (Submodule.sum_mem _ fun l _ =>
              Submodule.sum_mem _ fun r hr => Submodule.smul_mem _ _ ?_)
            have hrt : r + t < m := by
              have hr' := Finset.mem_range.mp hr
              omega
            exact ih (r + t) hrt l
      rw [eq_top_iff]
      intro q _
      refine Submodule.Quotient.induction_on L q fun v => ?_
      have hv : v = ∑ j : Fin (n + 1), ∑ m ∈ (v j).support,
          ((v j).coeff m) • (Pi.single j ((X : F[X]) ^ m) : Fin (n + 1) → F[X]) := by
        funext l
        simp only [Finset.sum_apply, Pi.smul_apply, Polynomial.smul_eq_C_mul]
        rw [Finset.sum_eq_single l]
        · simp only [Pi.single_eq_same]
          exact (v l).as_sum_support_C_mul_X_pow
        · intro j _ hjl
          refine Finset.sum_eq_zero fun m _ => ?_
          simp [Pi.single_eq_of_ne (Ne.symm hjl)]
        · intro h; exact absurd (Finset.mem_univ l) h
      rw [← hmkF v, hv, map_sum]
      simp_rw [map_sum, map_smul, hmkF]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (hpow m j)
    exact eq_top_iff.mpr (hVk ▸ krylov_mono A B hC_deg)
  · intro htop
    let g : Fin d × Fin (n + 1) → (Fin (n + 1) → F[X]) ⧸ L :=
      fun p => Submodule.Quotient.mk (p := L) (Pi.single p.2 ((X : F[X]) ^ p.1.1))
    have hset :
        {q : (Fin (n + 1) → F[X]) ⧸ L |
          ∃ (k : ℕ) (_ : k < d) (j : Fin (n + 1)),
            q = Submodule.Quotient.mk (p := L) (Pi.single j ((X : F[X]) ^ k))} =
        Set.range g := by
      ext q
      constructor
      · rintro ⟨k, hk, j, rfl⟩
        exact ⟨(⟨k, hk⟩, j), rfl⟩
      · rintro ⟨⟨⟨k, hk⟩, j⟩, rfl⟩
        exact ⟨k, hk, j, rfl⟩
    have hrow_ex : ∀ i : Fin (n + 1),
        ∃ c : Fin d × Fin (n + 1) → F,
          (Pi.single i ((X : F[X]) ^ d) : Fin (n + 1) → F[X]) -
            ∑ p : Fin d × Fin (n + 1),
              c p • (Pi.single p.2 ((X : F[X]) ^ p.1.1) : Fin (n + 1) → F[X]) ∈ L := by
      intro i
      have hmem : Submodule.Quotient.mk (p := L) (Pi.single i ((X : F[X]) ^ d)) ∈
          Submodule.span F (Set.range g) := by
        have : Submodule.Quotient.mk (p := L) (Pi.single i ((X : F[X]) ^ d)) ∈
            krylovSubspace A B d := by
          rw [htop]
          trivial
        dsimp only [krylovSubspace] at this
        rwa [hset] at this
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hmem
      refine ⟨c, (Submodule.Quotient.mk_eq_zero L).mp ?_⟩
      rw [← hmkF, map_sub, map_sum]
      simp_rw [map_smul, hmkF]
      change Submodule.Quotient.mk (p := L) (Pi.single i ((X : F[X]) ^ d)) -
        ∑ p : Fin d × Fin (n + 1), c p • g p = 0
      rw [hc, sub_self]
    choose c hcL using hrow_ex
    let C : Sq n F[X] := fun i =>
      (Pi.single i ((X : F[X]) ^ d) : Fin (n + 1) → F[X]) -
        ∑ p : Fin d × Fin (n + 1),
          c i p • (Pi.single p.2 ((X : F[X]) ^ p.1.1) : Fin (n + 1) → F[X])
    have hC_in : InLeftIdeal A B C := (inLeftIdeal_iff_rows_mem A B C).mpr hcL
    have hC_entry : ∀ i j : Fin (n + 1),
        C i j = (Pi.single i ((X : F[X]) ^ d) : Fin (n + 1) → F[X]) j -
          ∑ k : Fin d, Polynomial.C (c i (k, j)) * (X : F[X]) ^ k.1 := by
      intro i j
      dsimp [C]
      simp only [Finset.sum_apply, Pi.smul_apply, Polynomial.smul_eq_C_mul]
      congr 1
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single j]
      · simp [Pi.single_eq_same]
      · intro j' _ hj'
        simp [Pi.single_eq_of_ne (Ne.symm hj')]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hC_deg : ∀ i j : Fin (n + 1), (C i j).natDegree ≤ d := by
      intro i j
      rw [hC_entry]
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
      · by_cases hij : j = i
        · subst hij; simp [Pi.single_eq_same]
        · simp [Pi.single_eq_of_ne hij]
      · refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
        refine Finset.sup_le fun k _ => ?_
        dsimp only [Function.comp_apply]
        refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
        simp only [Polynomial.natDegree_X_pow]
        exact le_of_lt k.2
    have hC_coeff : ∀ i j : Fin (n + 1), (C i j).coeff d = (1 : Sq n F) i j := by
      intro i j
      rw [hC_entry, Polynomial.coeff_sub, Polynomial.finsetSum_coeff]
      have hsum0 : ∑ k : Fin d, (Polynomial.C (c i (k, j)) * (X : F[X]) ^ k.1).coeff d = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        have hlt : (Polynomial.C (c i (k, j)) * (X : F[X]) ^ k.1).natDegree < d :=
          lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) (by simp [k.2])
        exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
      rw [hsum0, sub_zero]
      by_cases hij : j = i
      · subst hij; simp [Pi.single_eq_same]
      · simp [Ne.symm hij]
    obtain ⟨hC_monic, hC_mdeg⟩ := isMonicMat_of_coeff C d hC_deg hC_coeff
    exact ⟨C, hC_in, hC_monic, le_of_eq hC_mdeg⟩

/-! ## Section 3: Concrete 2 x 2 Separation Witness over Any Field -/

lemma separation_witness (F : Type) [Field F] :
    ∃ A B : Sq 1 F[X],
      IsMonicMat A ∧ IsMonicMat B ∧ matDeg A = 2 ∧ matDeg B = 2 ∧
      (∃ E : Sq 1 F[X], InLeftIdeal A B E ∧ E ≠ 0 ∧ matDeg E = 0) ∧
      (∃ C : Sq 1 F[X], InLeftIdeal A B C ∧ IsMonicMat C ∧ matDeg C = 1) ∧
      (∀ P : Sq 1 F[X], InLeftIdeal A B P → IsMonicMat P → 1 ≤ matDeg P) := by
  let A : Sq 1 F[X] := Matrix.diagonal (fun _ : Fin 2 => (X : F[X]) ^ 2)
  let B : Sq 1 F[X] := Matrix.diagonal
    (fun i : Fin 2 => if i = 0 then (X : F[X]) ^ 2 + 1 else (X : F[X]) ^ 2 + X)
  have hA : IsMonicMat A ∧ matDeg A = 2 := by
    refine isMonicMat_of_coeff A 2 ?_ ?_
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [A]
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [A]
  have hB : IsMonicMat B ∧ matDeg B = 2 := by
    refine isMonicMat_of_coeff B 2 ?_ ?_
    · intro i j
      by_cases hij : i = j
      · subst hij
        simp only [B, Matrix.diagonal_apply_eq]
        split_ifs
        · exact le_trans (Polynomial.natDegree_add_le _ _) (by simp)
        · exact le_trans (Polynomial.natDegree_add_le _ _) (by simp)
      · simp [B, Matrix.diagonal_apply_ne _ hij]
    · intro i j
      fin_cases i <;> fin_cases j <;>
        simp [B, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one,
          Polynomial.coeff_X]
  have hE : ∃ E : Sq 1 F[X], InLeftIdeal A B E ∧ E ≠ 0 ∧ matDeg E = 0 := by
    let E : Sq 1 F[X] := Matrix.single 0 0 (1 : F[X])
    refine ⟨E, ?_, ?_, ?_⟩
    · refine ⟨-E, E, Matrix.ext fun i j => ?_⟩
      fin_cases i <;> fin_cases j <;>
        simp [E, A, B, Matrix.mul_apply, Matrix.single]
    · intro h0
      have h1 : E 0 0 = 0 := by rw [h0, Matrix.zero_apply]
      simp [E] at h1
    · apply Nat.eq_zero_of_le_zero
      rw [matDeg_le_iff]
      intro i j
      fin_cases i <;> fin_cases j <;> simp [E, Matrix.single]
  have hC : ∃ C : Sq 1 F[X], InLeftIdeal A B C ∧ IsMonicMat C ∧ matDeg C = 1 := by
    let C : Sq 1 F[X] := Matrix.diagonal (fun _ : Fin 2 => (X : F[X]))
    let W : Sq 1 F[X] := Matrix.diagonal (fun i : Fin 2 => if i = 0 then (X : F[X]) else 1)
    have hCm : IsMonicMat C ∧ matDeg C = 1 := by
      refine isMonicMat_of_coeff C 1 ?_ ?_
      · intro i j
        fin_cases i <;> fin_cases j <;> simp [C]
      · intro i j
        fin_cases i <;> fin_cases j <;> simp [C]
    refine ⟨C, ⟨-W, W, Matrix.ext fun i j => ?_⟩, hCm.1, hCm.2⟩
    (fin_cases i <;> fin_cases j <;> simp [C, W, A, B])
    ring
  have hlow : ∀ P : Sq 1 F[X], InLeftIdeal A B P → IsMonicMat P → 1 ≤ matDeg P := by
    rintro P ⟨U, V, rfl⟩ hP
    by_contra hlt
    have h0 : matDeg (U * A + V * B) = 0 := by omega
    have hdeg11 : ((U * A + V * B) 1 1).natDegree = 0 := by
      have := natDegree_le_matDeg (U * A + V * B) 1 1
      omega
    have hcoeff11 : ((U * A + V * B) 1 1).coeff 0 = 1 := by
      have := (isMonicMat_iff (U * A + V * B)).mp hP 1 1
      simpa [h0] using this
    have heval1 : ((U * A + V * B) 1 1).eval 0 = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg11, hcoeff11, Polynomial.eval_C]
    have heval0 : ((U * A + V * B) 1 1).eval 0 = 0 := by
      simp [A, B, Matrix.mul_apply, Fin.sum_univ_two, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X]
    exact one_ne_zero (heval1.symm.trans heval0)
  exact ⟨A, B, hA.1, hB.1, hA.2, hB.2, hE, hC, hlow⟩

end MO282468C2Proof

theorem OMA.solution : type_of% @OMA.S_mo_282468_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro F _ n D hD
    have hdet := MO282468C2Proof.rowReduced_det_props hD
    exact ⟨hdet.1, hdet.2, fun Q i hQ => MO282468C2Proof.predictable_degree hD Q i hQ⟩
  · intro F _ n A B hA _hB
    refine ⟨MO282468C2Proof.exists_rowReduced_generator A B hA, ?_, ?_⟩
    · intro D hD hgen
      have hC := MO282468C2Proof.minMonic_props hD hgen
      have hE := MO282468C2Proof.minNonzero_props hD hgen
      exact ⟨hC.1, hC.2.1, hC.2.2.1, hC.2.2.2, hE⟩
    · intro d
      exact MO282468C2Proof.krylov_iff_exists_monic A B d
  · intro F _
    exact MO282468C2Proof.separation_witness F
