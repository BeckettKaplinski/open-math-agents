import OMAStatements.S_mo_397133_c2

namespace OMA.P_mo_397133_c2

open OMA.S_mo_397133_c2

variable {n : ℕ}

/- 酉群紧性及轨道恒等式沿用 mo-397133 的证明。 -/
private lemma isCompact_unitaryGroup (n : ℕ) :
    IsCompact (Matrix.unitaryGroup (Fin n) ℂ : Set (Mat n)) := by
  let box : Set (Mat n) :=
    Set.pi Set.univ fun _ : Fin n => Set.pi Set.univ fun _ : Fin n => Metric.closedBall (0 : ℂ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1
  refine hbox.of_isClosed_subset ?_ ?_
  · have hEq : (Matrix.unitaryGroup (Fin n) ℂ : Set (Mat n)) = {U : Mat n | U * star U = 1} := by
      ext U
      exact Matrix.mem_unitaryGroup_iff
    rw [hEq]
    exact isClosed_eq (f := fun U : Mat n => U * star U) (g := fun _ => (1 : Mat n))
      (continuous_id.mul continuous_star) continuous_const
  · intro U hU i _ j _
    rw [Metric.mem_closedBall, dist_zero_right]
    have hmul : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
    have hii : (U * star U) i i = 1 := by rw [hmul]; simp
    have hre : ((U * star U) i i).re = 1 := by rw [hii]; simp
    rw [Matrix.mul_apply] at hre
    have hsum : ∑ k : Fin n, ‖U i k‖ ^ 2 = 1 := by
      rw [← hre, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Matrix.star_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    have hle : ‖U i j‖ ^ 2 ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum (fun k _ => sq_nonneg ‖U i k‖) (Finset.mem_univ j)
    nlinarith [norm_nonneg (U i j)]

private lemma isCompact_orbit {n : ℕ} (A : Mat n) : IsCompact (orbit A) := by
  have hcont : Continuous (fun U : Mat n => U * A * star U) :=
    (continuous_id.mul continuous_const).mul continuous_star
  exact (isCompact_unitaryGroup n).image hcont

private lemma mem_orbit_self {n : ℕ} (A : Mat n) : A ∈ orbit A :=
  ⟨1, Submonoid.one_mem _, by simp⟩

private lemma orbit_eq_of_mem {n : ℕ} {A B : Mat n} (hB : B ∈ orbit A) :
    orbit B = orbit A := by
  rcases hB with ⟨U, hU, rfl⟩
  have hU1 : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hU2 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  ext X
  constructor
  · rintro ⟨V, hV, rfl⟩
    refine ⟨V * U, Submonoid.mul_mem _ hV hU, ?_⟩
    simp only [star_mul, Matrix.mul_assoc]
  · rintro ⟨V, hV, rfl⟩
    have hUs : star U ∈ Matrix.unitaryGroup (Fin n) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      simpa using hU2
    refine ⟨V * star U, Submonoid.mul_mem _ hV hUs, ?_⟩
    simp only [star_mul, star_star, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U) U, hU2, Matrix.one_mul,
      ← Matrix.mul_assoc (star U) U, hU2, Matrix.one_mul]

private lemma skew_entry {M : Mat n} (h : M.transpose = -M) (i j : Fin n) :
    M j i = -M i j := congrArg (fun B : Mat n => B i j) h

private lemma skew_diag {M : Mat n} (h : M.transpose = -M) (i : Fin n) : M i i = 0 := by
  have e := skew_entry h i i
  linear_combination e / 2

private lemma cont_entry (i j : Fin n) : Continuous (fun B : Mat n => B i j) :=
  (continuous_apply j).comp (continuous_apply i)

private lemma compact_skew (A : Mat n) :
    IsCompact {B ∈ orbit A | B.transpose = -B} := by
  apply (isCompact_orbit A).inter_right
  exact isClosed_eq (f := fun B : Mat n => B.transpose) (g := fun B => -B)
    (continuous_pi fun i => continuous_pi fun j => cont_entry j i) continuous_id.neg

private lemma compact_fixed (A : Mat n) : IsCompact (FixedReal A) := by
  have e : FixedReal A = {B ∈ orbit A | B.transpose = -B} ∩
      {B | ∀ i j, (B i j).re = (A i j).re} := by
    ext
    simp only [FixedReal, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
  rw [e]
  simp only [Set.ofPred_forall]
  exact (compact_skew A).inter_right (isClosed_iInter fun i =>
    isClosed_iInter fun j =>
      isClosed_eq (Complex.continuous_re.comp (cont_entry i j)) continuous_const)

private lemma find_max {ι : Type} [LinearOrder ι] [Fintype ι]
    (f : ι → Mat n → ℝ) (hf : ∀ i, Continuous (f i))
    (s : Set (Mat n)) (hc : IsCompact s) (hs : s.Nonempty) :
    ∃ M ∈ s, Maximizes f s M := by
  suffices H : ∀ t : Finset ι, ∃ M ∈ s, ∀ k ∈ t, ∀ B ∈ s,
      (∀ l ∈ t, l < k → f l B = f l M) → f k B ≤ f k M by
    simpa [Maximizes] using H Finset.univ
  intro t
  induction t using Finset.induction_on_min generalizing s with
  | empty =>
    obtain ⟨M,hM⟩ := hs
    exact ⟨M,hM,by simp⟩
  | insert i t ht ih =>
    obtain ⟨P,hP,hmax⟩ := hc.exists_isMaxOn hs (hf i).continuousOn
    obtain ⟨M, ⟨hM,he⟩, hm⟩ := ih (s ∩ {B | f i B = f i P})
      (hc.inter_right (isClosed_eq (hf i) continuous_const)) ⟨P,hP,rfl⟩
    change f i M = f i P at he
    refine ⟨M,hM,?_⟩
    intro k hk B hB hprev
    rcases Finset.mem_insert.mp hk with rfl | hk
    · rw [he]
      exact hmax hB
    · exact hm k hk B ⟨hB, (hprev i (Finset.mem_insert_self ..) (ht k hk)).trans he⟩
        (fun l hl => hprev l (Finset.mem_insert_of_mem hl))

private lemma max_eq {ι : Type} [LinearOrder ι] [Fintype ι]
    {f : ι → Mat n → ℝ} {s : Set (Mat n)} {A B : Mat n}
    (ha : A ∈ s) (hb : B ∈ s) (hma : Maximizes f s A) (hmb : Maximizes f s B) :
    ∀ k, f k A = f k B := by
  intro k
  induction k using WellFoundedLT.induction with
  | ind k ih => exact le_antisymm (hmb k A ha ih) (hma k B hb fun l h => (ih l h).symm)

private lemma pair_lt (k : Fin (n / 2)) : lo k < (hi k : Fin n) := by
  simp [lo, hi]

private lemma earlier {k l : Fin (n / 2)} (h : k < l) : hi k < (lo l : Fin n) := by
  simp only [hi, lo, Fin.mk_lt_mk]
  omega

private lemma split_index (i : Fin n) (h : i.val / 2 < n / 2) :
    i = lo (n := n) ⟨i.val / 2, h⟩ ∨ i = hi (n := n) ⟨i.val / 2, h⟩ := by
  simp only [lo, hi, Fin.ext_iff]
  omega

/- 对反对称的 M，有 M - M* = 2 Re M。实部的标准块使其平方成为
   对角矩阵，每个块的参数出现两次。 -/
private def weight (M : Mat n) (i : Fin n) : ℝ :=
  if h : i.val / 2 < n / 2 then (pivot M ⟨i.val / 2, h⟩).re else 0

private lemma weight_nonneg {M : Mat n} (h : RealBlocks M) (i : Fin n) :
    0 ≤ weight M i := by
  unfold weight
  split
  · exact h.2.1 _
  · exact le_rfl

private lemma weight_anti {M : Mat n} (h : RealBlocks M) : Antitone (weight M) := by
  intro i j hij
  unfold weight
  split <;> split
  · apply h.2.2.1
    simp only [Fin.mk_le_mk]
    omega
  · omega
  · exact h.2.1 _
  · exact le_rfl

private lemma outside {M : Mat n} (h : RealBlocks M) {i j : Fin n}
    (hij : i.val / 2 < j.val / 2) : (M i j).re = 0 := by
  have he : i.val / 2 < n / 2 := by omega
  have hn : hi (n := n) ⟨i.val / 2, he⟩ < j := by
    rw [Fin.lt_def]
    simp only [hi]
    omega
  have hz := h.2.2.2 _ _ hn
  rcases split_index i he with e | e
  · exact congrArg (fun t => (M t j).re) e |>.trans hz.1
  · exact congrArg (fun t => (M t j).re) e |>.trans hz.2

private lemma support_real {M : Mat n} (h : RealBlocks M) {i j : Fin n}
    (hne : (M i j).re ≠ 0) : i ≠ j ∧ i.val / 2 = j.val / 2 := by
  refine ⟨fun e => hne (by rw [e, skew_diag h.1]; rfl), ?_⟩
  rcases lt_trichotomy (i.val / 2) (j.val / 2) with e | e | e
  · exact (hne (outside h e)).elim
  · exact e
  · exact (hne (by rw [skew_entry h.1 j i, Complex.neg_re, outside h e, neg_zero])).elim

private lemma at_pair {M : Mat n} (_h : RealBlocks M) {i j : Fin n}
    (hij : i < j) (he : i.val / 2 = j.val / 2) :
    (M i j).re = weight M i ∧ (M i j).re = weight M j := by
  have hi' : i.val / 2 < n / 2 := by omega
  have hj' : j.val / 2 < n / 2 := by omega
  have ei : i = lo (n := n) ⟨i.val / 2, hi'⟩ := by
    simp only [lo, Fin.ext_iff]; omega
  have ej : j = hi (n := n) ⟨i.val / 2, hi'⟩ := by
    simp only [hi, Fin.ext_iff]; omega
  have ew : weight M i = weight M j := by
    rw [weight, weight, dif_pos hi', dif_pos hj']
    congr 3
  rw [← ew, and_self, weight, dif_pos hi']
  exact congrArg Complex.re (congrArg₂ (fun a b => M a b) ei ej)

private lemma diff_entry {M : Mat n} (h : RealBlocks M) (i j : Fin n) :
    (M - star M) i j = 2 * ((M i j).re : ℂ) := by
  rw [Matrix.sub_apply, Matrix.star_apply, skew_entry h.1 i j]
  apply Complex.ext <;> simp; ring

private lemma square_diff {M : Mat n} (h : RealBlocks M) :
    (M - star M) * (M - star M) =
      Matrix.diagonal (fun i => -4 * (weight M i : ℂ) ^ 2) := by
  ext i j : 1
  simp only [Matrix.mul_apply, diff_entry h]
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq]
    by_cases hi' : i.val / 2 < n / 2
    · obtain ⟨r, hr, he⟩ : ∃ r : Fin n, i ≠ r ∧ i.val / 2 = r.val / 2 := by
        rcases split_index i hi' with e | e
        · refine ⟨hi ⟨i.val / 2, hi'⟩, ?_⟩
          simp only [ne_eq, lo, Fin.ext_iff, hi] at e ⊢
          omega
        · refine ⟨lo ⟨i.val / 2, hi'⟩, ?_⟩
          simp only [ne_eq, hi, Fin.ext_iff, lo] at e ⊢
          omega
      rw [Finset.sum_eq_single r]
      · rcases lt_or_gt_of_ne hr with lt | lt
        · rw [skew_entry h.1 i r, Complex.neg_re, (at_pair h lt he).1, Complex.ofReal_neg]
          ring
        · rw [skew_entry h.1 r i, Complex.neg_re, (at_pair h lt he.symm).2, Complex.ofReal_neg]
          ring
      · intro t _ ht
        have ez : (M i t).re = 0 := by
          by_contra hh
          obtain ⟨_,_⟩ := support_real h hh
          omega
        simp [ez]
      · simp
    · rw [weight, dif_neg hi']
      simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero]
      apply Finset.sum_eq_zero
      intro t _
      have ez : (M i t).re = 0 := by
        by_contra hh
        obtain ⟨_,_⟩ := support_real h hh
        omega
      simp [ez]
  · rw [Matrix.diagonal_apply_ne _ hij]
    apply Finset.sum_eq_zero
    intro t _
    by_cases e : (M i t).re = 0
    · simp [e]
    have ez : (M t j).re = 0 := by
      by_contra hh
      obtain ⟨_,_⟩ := support_real h hh
      obtain ⟨_,_⟩ := support_real h e
      omega
    simp [ez]

private lemma sorted_le {d e : Fin n → ℝ} (hd : Antitone d) (he : Antitone e)
    (σ : Equiv.Perm (Fin n)) (h : ∀ i, d i = e (σ i)) (i : Fin n) : d i ≤ e i := by
  obtain ⟨j,hj,hs⟩ : ∃ j ≤ i, i ≤ σ j := by
    by_contra! hn
    have hsub : (Finset.Iic i).image σ ⊆ Finset.Iio i := by
      intro a ha
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_Iio.mpr (hn b (Finset.mem_Iic.mp hb))
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ σ.injective, Fin.card_Iic, Fin.card_Iio] at hc
    omega
  exact (hd hj).trans ((h j).le.trans (he hs))

private lemma matching {U : Mat n} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, U (σ i) i ≠ 0 := by
  have hdet : U.det ≠ 0 := by
    have e := congrArg Matrix.det (Matrix.mem_unitaryGroup_iff.mp hU)
    rw [Matrix.det_mul, Matrix.det_one] at e
    exact left_ne_zero_of_mul_eq_one e
  rw [Matrix.det_apply] at hdet
  obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet
  refine ⟨σ,fun i => (Finset.prod_ne_zero_iff (s := Finset.univ)
    (f := fun j => U (σ j) j)).mp ?_ i (Finset.mem_univ i)⟩
  exact fun he => hσ (by rw [he, smul_zero])

private lemma weights_unique {M N : Mat n} (hM : RealBlocks M) (hN : RealBlocks N)
    (h : M ∈ orbit N) : ∀ i, weight M i = weight N i := by
  obtain ⟨U, hU, e⟩ := h
  have hu := Matrix.mem_unitaryGroup_iff'.mp hU
  have hinter : (M - star M) * U = U * (N - star N) := by
    rw [← e, star_mul, star_mul, star_star, sub_mul, mul_sub]
    simp only [Matrix.mul_assoc, hu, Matrix.mul_one]
  have hd : (M - star M) * (M - star M) * U = U * ((N - star N) * (N - star N)) := by
    rw [Matrix.mul_assoc, hinter, ← Matrix.mul_assoc, hinter, Matrix.mul_assoc]
  rw [square_diff hM, square_diff hN] at hd
  obtain ⟨σ,hσ⟩ := matching hU
  have he : ∀ i, weight N i = weight M (σ i) := by
    intro i
    have h' := congrArg (fun B : Mat n => B (σ i) i) hd
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (U (σ i) i)] at h'
    have hsq := mul_left_cancel₀ (show (-4 : ℂ) ≠ 0 by norm_num)
      (mul_right_cancel₀ (hσ i) h')
    have eq : weight M (σ i) ^ 2 = weight N i ^ 2 := by exact_mod_cast hsq
    nlinarith [weight_nonneg hM (σ i), weight_nonneg hN i]
  intro i
  refine le_antisymm (sorted_le (weight_anti hM) (weight_anti hN) σ.symm ?_ i)
    (sorted_le (weight_anti hN) (weight_anti hM) σ he i)
  intro j
  rw [he, Equiv.apply_symm_apply]

private lemma real_unique {M N : Mat n} (hM : RealBlocks M) (hN : RealBlocks N)
    (h : M ∈ orbit N) : ∀ i j, (M i j).re = (N i j).re := by
  have hupper : ∀ i j : Fin n, i < j → (M i j).re = (N i j).re := by
    intro i j hij
    by_cases e : i.val / 2 = j.val / 2
    · rw [(at_pair hM hij e).1, (at_pair hN hij e).1, weights_unique hM hN h]
    · have he : i.val / 2 < j.val / 2 := by omega
      rw [outside hM he, outside hN he]
  intro i j
  rcases lt_trichotomy i j with lt | rfl | gt
  · exact hupper i j lt
  · rw [skew_diag hM.1, skew_diag hN.1]
  · rw [skew_entry hM.1 j i, skew_entry hN.1 j i, Complex.neg_re, Complex.neg_re,
      hupper j i gt]

/- 实正交反射仅作用于 p、q 两个坐标。 -/
private def reflMat (p q : Fin n) (a b : ℝ) : Mat n :=
  Matrix.of fun i j =>
    if i = p then (a : ℂ) * (1 : Mat n) p j + (b : ℂ) * (1 : Mat n) q j
    else if i = q then (b : ℂ) * (1 : Mat n) p j - (a : ℂ) * (1 : Mat n) q j
    else (1 : Mat n) i j

private lemma row_mul (p q : Fin n) (a b : ℝ) (M : Mat n) (i j : Fin n) :
    (reflMat p q a b * M) i j =
    if i = p then (a : ℂ) * M p j + (b : ℂ) * M q j
    else if i = q then (b : ℂ) * M p j - (a : ℂ) * M q j
    else M i j := by
  rw [Matrix.mul_apply]
  simp only [reflMat, Matrix.of_apply]
  split_ifs <;> simp only [add_mul, sub_mul, mul_assoc, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Matrix.mul_apply, Matrix.one_mul]

private lemma refl_symm {p q : Fin n} (hpq : p ≠ q) (a b : ℝ) :
    (reflMat p q a b).transpose = reflMat p q a b := by
  ext i j : 1
  rw [Matrix.transpose_apply]
  by_cases hip : i = p <;> by_cases hjp : j = p <;>
    by_cases hiq : i = q <;> by_cases hjq : j = q <;>
      subst_vars <;> simp_all [reflMat, Matrix.one_apply, eq_comm]

private lemma refl_star {p q : Fin n} (hpq : p ≠ q) (a b : ℝ) :
    star (reflMat p q a b) = reflMat p q a b := by
  ext i j : 1
  rw [Matrix.star_apply]
  have e := congrArg (fun B : Mat n => B i j) (refl_symm hpq a b)
  change reflMat p q a b j i = _ at e
  rw [e]
  simp [reflMat, Matrix.one_apply, apply_ite star]

private lemma col_mul {p q : Fin n} (hpq : p ≠ q) (a b : ℝ) (M : Mat n) (i j : Fin n) :
    (M * reflMat p q a b) i j =
    if j = p then (a : ℂ) * M i p + (b : ℂ) * M i q
    else if j = q then (b : ℂ) * M i p - (a : ℂ) * M i q
    else M i j := by
  rw [← Matrix.transpose_apply (M * reflMat p q a b) j i, Matrix.transpose_mul, refl_symm hpq, row_mul]
  simp only [Matrix.transpose_apply]

private lemma refl_unitary {p q : Fin n} (hpq : p ≠ q) {a b : ℝ} (hab : a^2 + b^2 = 1) :
    reflMat p q a b ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, refl_star hpq]
  have hc : (a : ℂ)^2 + (b : ℂ)^2 = 1 := by exact_mod_cast hab
  ext i j : 1
  rw [row_mul]
  split_ifs with hi hq
  · subst i
    simp only [reflMat, Matrix.of_apply, if_true, if_neg hpq.symm]
    linear_combination (1 : Mat n) p j * hc
  · subst i
    simp only [reflMat, Matrix.of_apply, if_true, if_neg hpq.symm]
    linear_combination (1 : Mat n) q j * hc
  · simp [reflMat, hi, hq]

private def turn (p q : Fin n) (a b : ℝ) (M : Mat n) : Mat n :=
  reflMat p q a b * M * reflMat p q a b

private lemma turn_skew {p q : Fin n} (hpq : p ≠ q) (a b : ℝ) {M : Mat n}
    (hM : M.transpose = -M) : (turn p q a b M).transpose = -turn p q a b M := by
  simp only [turn, Matrix.transpose_mul, refl_symm hpq, hM, neg_mul, mul_neg, Matrix.mul_assoc]

private lemma turn_orbit {p q : Fin n} (hpq : p ≠ q) {a b : ℝ} (hab : a^2 + b^2 = 1)
    (M : Mat n) : turn p q a b M ∈ orbit M :=
  ⟨reflMat p q a b, refl_unitary hpq hab, by simp only [refl_star hpq, turn]⟩

private lemma unchanged {p q i j : Fin n} (hpq : p ≠ q) (a b : ℝ) (M : Mat n)
    (hip : i ≠ p) (hiq : i ≠ q) (hjp : j ≠ p) (hjq : j ≠ q) :
    turn p q a b M i j = M i j := by
  simp only [turn, col_mul hpq, if_neg hjp, if_neg hjq, row_mul, if_neg hip, if_neg hiq]

private def Stable (s : Set (Mat n)) (k : Fin (n / 2)) : Prop :=
  ∀ M ∈ s, ∀ p q : Fin n, lo k ≤ p → lo k ≤ q → p ≠ q →
    ∀ a b : ℝ, a^2 + b^2 = 1 → turn p q a b M ∈ s

private lemma stable_skew (A : Mat n) (k : Fin (n / 2)) :
    Stable {M ∈ orbit A | M.transpose = -M} k := by
  rintro M ⟨hM, hsk⟩ p q _ _ hpq a b hab
  exact ⟨orbit_eq_of_mem hM ▸ turn_orbit hpq hab M, turn_skew hpq a b hsk⟩

private lemma tail_zero {N : Mat n} (hN : RealBlocks N) {k : Fin (n / 2)}
    (hk : (pivot N k).re = 0) (i : Fin n) (hi' : lo k ≤ i) (j : Fin n) : (N i j).re = 0 := by
  have hw : weight N i = 0 := by
    have he : weight N (lo k) = (pivot N k).re := by
      simp [weight, lo, k.isLt]
    exact le_antisymm ((weight_anti hN hi').trans (he.trans hk).le) (weight_nonneg hN i)
  by_contra hn
  obtain ⟨hne,he⟩ := support_real hN hn
  apply hn
  rcases lt_or_gt_of_ne hne with lt | gt
  · exact (at_pair hN lt he).1.trans hw
  · rw [skew_entry hN.1 j i, Complex.neg_re, (at_pair hN gt he.symm).2, hw, neg_zero]

private lemma stable_fixed {N : Mat n} (hN : RealBlocks N) {k : Fin (n / 2)}
    (hk : (pivot N k).re = 0) : Stable (FixedReal N) k := by
  rintro M ⟨ho, hs, hr⟩ p q hp hq hpq a b hab
  refine ⟨orbit_eq_of_mem ho ▸ turn_orbit hpq hab M, turn_skew hpq a b hs, ?_⟩
  have rp := tail_zero hN hk p hp
  have rq := tail_zero hN hk q hq
  have he : ∀ i j, ((reflMat p q a b * M) i j).re = (N i j).re := by
    intro i j
    rw [row_mul]
    split_ifs <;> subst_vars <;> simp [Complex.mul_re, hr, rp, rq]
  intro i j
  have cp : (N i p).re = 0 := by rw [skew_entry hN.1, Complex.neg_re, rp, neg_zero]
  have cq : (N i q).re = 0 := by rw [skew_entry hN.1, Complex.neg_re, rq, neg_zero]
  rw [turn, col_mul hpq]
  split_ifs <;> subst_vars <;> simp [Complex.mul_re, he, cp, cq]

private lemma earlier_pivot {k l : Fin (n / 2)} (hl : l < k)
    {p q : Fin n} (hp : lo k ≤ p) (hq : lo k ≤ q) (hpq : p ≠ q)
    (a b : ℝ) (M : Mat n) : pivot (turn p q a b M) l = pivot M l := by
  have hu : (hi l : Fin n) < lo k := earlier hl
  have hv := (pair_lt l).trans hu
  exact unchanged hpq a b M (hv.trans_le hp).ne (hv.trans_le hq).ne
    (hu.trans_le hp).ne (hu.trans_le hq).ne

/- 若在单位圆上 a*x + b*y 的最大值在 (1,0) 处取得，则 y = 0。 -/
private lemma forced_zero (x y : ℝ) (h : ∀ a b : ℝ, a^2 + b^2 = 1 → a*x + b*y ≤ x) :
    y = 0 := by
  by_contra hy
  let t := Real.sqrt (x^2 + y^2)
  have hpos : 0 < x^2 + y^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)
  have ht : 0 < t := Real.sqrt_pos.2 hpos
  have ht2 : t^2 = x^2 + y^2 := Real.sq_sqrt hpos.le
  have he : (x/t)^2 + (y/t)^2 = 1 := by
    rw [div_pow, div_pow, ← add_div, ht2, div_self hpos.ne']
  have hb := h _ _ he
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← sq, ← sq, ← ht2,
    sq, mul_div_cancel_right₀ _ ht.ne'] at hb
  nlinarith [sq_pos_of_ne_zero hy]

private lemma score_add (f : ℂ →L[ℝ] ℝ) (a b : ℝ) (z w : ℂ) :
    f ((a : ℂ) * z + (b : ℂ) * w) = a * f z + b * f w := by
  rw [← Complex.real_smul, ← Complex.real_smul, map_add, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul]

private lemma pair_reduction {M : Mat n} (hM : M.transpose = -M)
    {s : Set (Mat n)} (hm : M ∈ s) (f : ℂ →L[ℝ] ℝ)
    (hmax : Maximizes (fun l B => f (pivot B l)) s M)
    (k : Fin (n / 2)) (hc : Stable s k) :
    0 ≤ f (pivot M k) ∧
    (∀ l, k < l → f (pivot M l) ≤ f (pivot M k)) ∧
    ∀ j, hi k < j → f (M (lo k) j) = 0 ∧ f (M (hi k) j) = 0 := by
  have hlt : (lo k : Fin n) < hi k := pair_lt k
  have bound : ∀ (p q : Fin n), lo k ≤ p → lo k ≤ q → p ≠ q →
      ∀ a b : ℝ, a^2 + b^2 = 1 → f (pivot (turn p q a b M) k) ≤ f (pivot M k) := by
    intro p q hp hq hpq a b hab
    exact hmax k _ (hc M hm p q hp hq hpq a b hab) fun l hl =>
      congrArg f (earlier_pivot hl hp hq hpq a b M)
  have unit : (0 : ℝ)^2 + 1^2 = 1 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · have h := bound _ _ le_rfl hlt.le hlt.ne 0 1 unit
    have e : pivot (turn (lo k) (hi k) 0 1 M) k = -pivot M k := by
      simp [pivot, turn, col_mul hlt.ne, row_mul, hlt.ne', skew_entry hM (lo k) (hi k)]
    rw [e, map_neg] at h
    linarith
  · intro l hkl
    have hmid : (hi k : Fin n) < lo l := earlier hkl
    have hend : (lo l : Fin n) < hi l := pair_lt l
    have hp := hlt.trans hmid
    have hq := hmid.trans hend
    let B := turn (lo k) (lo l) 0 1 M
    let C := turn (hi k) (hi l) 0 1 B
    have hB : B ∈ s := hc M hm _ _ le_rfl hp.le hp.ne _ _ unit
    have hC : C ∈ s := hc B hB _ _ hlt.le (hlt.trans hq).le hq.ne _ _ unit
    have e : pivot C k = pivot M l := by
      simp [pivot, C, B, turn, col_mul hp.ne, col_mul hq.ne, row_mul, hlt.ne,
        (hlt.trans hq).ne, hend.ne', (hlt.trans hq).ne']
    rw [← e]
    refine hmax k C hC ?_
    intro r hr
    change f (pivot C r) = f (pivot M r)
    rw [show pivot C r = pivot B r from
      earlier_pivot hr hlt.le (hlt.trans hq).le hq.ne 0 1 B,
      show pivot B r = pivot M r from earlier_pivot hr le_rfl hp.le hp.ne 0 1 M]
  · intro j hj
    have hj' := hlt.trans hj
    constructor
    · apply forced_zero (f (pivot M k))
      intro a b hab
      have h := bound _ _ hlt.le hj'.le hj.ne a b hab
      simpa only [pivot, turn, col_mul hj.ne, if_true, row_mul, if_neg hlt.ne,
        if_neg hj'.ne, score_add] using h
    · have hz : f (M j (hi k)) = 0 := by
        apply forced_zero (f (pivot M k))
        intro a b hab
        have h := bound _ _ le_rfl hj'.le hj'.ne a b hab
        simpa only [pivot, turn, col_mul hj'.ne, if_neg hlt.ne', if_neg hj.ne, row_mul,
          if_true, score_add] using h
      rw [skew_entry hM j (hi k), map_neg, hz, neg_zero]

private lemma exists_real {A : Mat n} (hs : {M ∈ orbit A | M.transpose = -M}.Nonempty) :
    ∃ M ∈ orbit A, RealBlocks M := by
  obtain ⟨M, hm, hmax⟩ := find_max (fun k B => (pivot B k).re)
    (fun k => Complex.continuous_re.comp (cont_entry (lo k) (hi k)))
    _ (compact_skew A) hs
  have h := fun k => pair_reduction hm.2 hm Complex.reCLM hmax k (stable_skew A k)
  refine ⟨M, hm.1, hm.2, fun k => (h k).1, ?_, fun k => (h k).2.2⟩
  intro k l hkl
  rcases hkl.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (h k).2.1 l hlt

private lemma fixed_self {N : Mat n} (hN : RealBlocks N) : N ∈ FixedReal N :=
  ⟨mem_orbit_self N, hN.1, fun _ _ => rfl⟩

private lemma fixed_eq {M N : Mat n} (hm : M ∈ FixedReal N) : FixedReal M = FixedReal N := by
  unfold FixedReal
  rw [orbit_eq_of_mem hm.1]
  simp only [hm.2.2]

private lemma fixed_blocks {M N : Mat n} (hm : M ∈ FixedReal N) (hn : RealBlocks N) :
    RealBlocks M := by
  unfold RealBlocks
  refine ⟨hm.2.1, ?_⟩
  simpa only [pivot, hm.2.2] using hn.2

private lemma choose_canonical {N : Mat n} (hn : RealBlocks N) :
    ∃ M ∈ orbit N, Canonical M := by
  have hc := compact_fixed N
  have cont : ∀ k, Continuous (fun B : Mat n => (pivot B k).im) :=
    fun k => Complex.continuous_im.comp (cont_entry (lo k) (hi k))
  obtain ⟨P, hp, hmax⟩ := find_max (fun k B => (pivot B k).im) cont _ hc ⟨N,fixed_self hn⟩
  let s := {B ∈ FixedReal N | ∀ k, (pivot B k).im = (pivot P k).im}
  have hsc : IsCompact s := by
    unfold s
    apply hc.inter_right
    change IsClosed {B : Mat n | ∀ k, (pivot B k).im = (pivot P k).im}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_eq (cont k) continuous_const
  obtain ⟨M, ⟨hm, he⟩, hupper⟩ := find_max upperIm
    (fun p => Complex.continuous_im.comp (cont_entry (ofLex p.val).1 (ofLex p.val).2))
    s hsc ⟨P,hp,fun _ => rfl⟩
  have hreal := fixed_blocks hm hn
  have e : ∀ k, (pivot M k).im = (pivot P k).im := he
  have hy : Maximizes (fun k B => (pivot B k).im) (FixedReal M) M := by
    rw [fixed_eq hm]
    intro k B hb hprev
    change (pivot B k).im ≤ (pivot M k).im
    rw [e]
    exact hmax k B hb fun l hl => (hprev l hl).trans (e l)
  refine ⟨M, hm.1, hreal, ?_, hy, ?_⟩
  · intro k hk
    exact pair_reduction hreal.1 (fixed_self hreal) Complex.imCLM hy k (stable_fixed hreal hk)
  · rw [fixed_eq hm]
    simp only [e]
    exact hupper

private lemma canonical_unique {M N : Mat n} (hm : Canonical M) (hn : Canonical N)
    (ho : M ∈ orbit N) : M = N := by
  have hr := real_unique hm.1 hn.1 ho
  have hf : M ∈ FixedReal N := ⟨ho, hm.1.1, hr⟩
  have hM := hm.2.2.1
  rw [fixed_eq hf] at hM
  have e : ∀ k, (pivot M k).im = (pivot N k).im :=
    max_eq hf (fixed_self hn.1) hM hn.2.2.1
  have hU := hm.2.2.2
  rw [fixed_eq hf] at hU
  simp only [e] at hU
  have he := max_eq (A := M) (B := N)
    (s := {B ∈ FixedReal N | ∀ k, (pivot B k).im = (pivot N k).im})
    ⟨hf,e⟩ ⟨fixed_self hn.1,fun _ => rfl⟩ hU hn.2.2.2
  have hu : ∀ i j, i < j → M i j = N i j := by
    intro i j hij
    exact Complex.ext (hr i j) (he ⟨toLex (i,j),hij⟩)
  ext i j : 1
  rcases lt_trichotomy i j with lt | rfl | gt
  · exact hu _ _ lt
  · rw [skew_diag hm.1.1, skew_diag hn.1.1]
  · rw [skew_entry hm.1.1 j i, skew_entry hn.1.1 j i, hu j i gt]

end OMA.P_mo_397133_c2

open OMA.S_mo_397133_c2 OMA.P_mo_397133_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_397133_c2.main := by
  intro n
  refine ⟨fun _ _ => real_unique, ?_⟩
  intro A
  constructor
  · rintro ⟨S, hs, ha⟩
    have hso : S ∈ orbit A := by rw [orbit_eq_of_mem ha]; exact mem_orbit_self S
    obtain ⟨N,hn,hb⟩ := exists_real (A := A) ⟨S,hso,hs⟩
    obtain ⟨M,hm,hc⟩ := choose_canonical hb
    rw [orbit_eq_of_mem hn] at hm
    refine ⟨M, ⟨hm,hc⟩, ?_⟩
    rintro P ⟨hp,hp'⟩
    exact canonical_unique hp' hc (by rw [orbit_eq_of_mem hm]; exact hp)
  · rintro ⟨N, ⟨hn,hc⟩, _⟩
    exact ⟨N, hc.1.1, by rw [orbit_eq_of_mem hn]; exact mem_orbit_self A⟩

