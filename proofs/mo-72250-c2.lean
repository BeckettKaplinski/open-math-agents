import OMAStatements.S_mo_72250_c2

namespace TwoRows

open OMA.S_mo_72250_c2 Matrix
open scoped Matrix

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n m : ℕ} {d z : Vec n} {b : Bool}

private lemma coeff_ne (b : Bool) : coeff b ≠ 0 := by cases b <;> simp [coeff]

private lemma coeff_sq (b : Bool) : coeff b * coeff b = 1 := by cases b <;> simp [coeff]

private def perturb (d z : ι → ℝ) (b : Bool) : Matrix ι ι ℝ :=
  diagonal d + coeff b • vecMulVec z z

private lemma act (d z x : ι → ℝ) (b : Bool) (k : ι) :
    (perturb d z b *ᵥ x) k = d k * x k + coeff b * (z k * (z ⬝ᵥ x)) := by
  rw [perturb, add_mulVec, smul_mulVec, vecMulVec_mulVec, Pi.add_apply, mulVec_diagonal]
  rfl

omit [DecidableEq ι] in
private lemma gram_entry (X : Matrix ι (Fin n) ℝ) (i j : Fin n) :
    (Xᵀ * X) i j = Xᵀ i ⬝ᵥ Xᵀ j := rfl

/- 在互异极点和非零权重上证明求根子问题可解。谱定理只用于证明
   实根存在，更新公式并不把特征向量作为输入。 -/
private lemma simpleRoots (D w : ι → ℝ) (hd : Function.Injective D)
    (hw : ∀ k, w k ≠ 0) (b : Bool) :
    ∃ t : ι → ℝ, Function.Injective t ∧ ∀ i, (∀ k, t i ≠ D k) ∧
      (∑ k, w k ^ 2 / (t i - D k)) = coeff b := by
  have h : (perturb D w b).IsHermitian := by
    rw [isHermitian_iff_isSymm]
    show (perturb D w b)ᵀ = _
    simp [perturb, transpose_vecMulVec]
  let V : Matrix ι ι ℝ := h.eigenvectorUnitary
  let u : ι → ι → ℝ := Vᵀ
  let t := h.eigenvalues
  have hV : Vᵀ * V = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
    exact h.eigenvectorUnitary.property.1
  have orth (i j : ι) : u i ⬝ᵥ u j = if i = j then 1 else 0 := by
    change (Vᵀ * V) i j = _
    rw [hV, one_apply]
  have eqn (i k : ι) :
      (t i - D k) * u i k = w k * (coeff b * (w ⬝ᵥ u i)) := by
    have e : (perturb D w b *ᵥ u i) k = t i * u i k :=
      congrFun (h.mulVec_eigenvectorBasis i) k
    rw [act] at e
    linear_combination -e
  let c (i : ι) := coeff b * (w ⬝ᵥ u i)
  have cn (i : ι) : c i ≠ 0 := by
    intro hz
    have hdot : w ⬝ᵥ u i = 0 := (mul_eq_zero.mp hz).resolve_left (coeff_ne b)
    have nu : u i ≠ 0 := by
      intro he
      have ho := orth i i
      simp [he] at ho
    obtain ⟨j, hj⟩ := Function.ne_iff.mp nu
    change u i j ≠ 0 at hj
    have only (k : ι) (hk : u i k ≠ 0) : t i = D k := by
      have a := eqn i k
      rw [hdot, mul_zero, mul_zero] at a
      exact sub_eq_zero.mp ((mul_eq_zero.mp a).resolve_right hk)
    apply mul_ne_zero (hw j) hj
    symm
    rw [← hdot, dotProduct, Finset.sum_eq_single j]
    · intro k _ hkj
      have uk : u i k = 0 := by
        by_contra hn
        exact hkj (hd ((only k hn).symm.trans (only j hj)))
      rw [uk, mul_zero]
    · simp
  have reg (i k : ι) : t i ≠ D k := by
    intro he
    apply mul_ne_zero (hw k) (cn i)
    change w k * (coeff b * (w ⬝ᵥ u i)) = 0
    rw [← eqn i k, he, sub_self, zero_mul]
  have scale (i k : ι) : u i k = w k * c i / (t i - D k) := by
    rw [eq_div_iff (sub_ne_zero.mpr (reg i k)), mul_comm]
    exact eqn i k
  refine ⟨t, ?_, fun i => ⟨reg i, ?_⟩⟩
  · intro i j e
    by_contra hij
    have prop : c j • u i = c i • u j := by
      funext k
      simp only [Pi.smul_apply, smul_eq_mul, scale i k, scale j k, e]
      ring
    have he := congrArg (fun x => x ⬝ᵥ u i) prop
    simp [smul_dotProduct, orth, Ne.symm hij] at he
    exact cn j he
  · apply mul_right_cancel₀ (cn i)
    calc
      _ = w ⬝ᵥ u i := by
        rw [Finset.sum_mul, dotProduct]
        apply Finset.sum_congr rfl
        intro k _
        rw [scale i k]
        ring
      _ = coeff b * c i := by unfold c; rw [← mul_assoc, coeff_sq, one_mul]

private lemma head_iff (k : Fin n) : k ∈ heads d z ↔
    z k ≠ 0 ∧ ∀ j, j < k → d j = d k → z j = 0 := by
  simp [heads]

private lemma head_inj (d z : Vec n) :
    Function.Injective (fun i : ↥(heads d z) => d i.val) := by
  intro i j h
  have hi := (head_iff _).mp i.property
  have hj := (head_iff _).mp j.property
  apply Subtype.ext
  rcases lt_trichotomy i.val j.val with l|l|l
  · exact (hi.1 (hj.2 _ l h)).elim
  · exact l
  · exact (hj.1 (hi.2 _ l h.symm)).elim

private lemma covered (d z : Vec n) (k : Fin n) (hk : z k ≠ 0) :
    ∃ i : ↥(heads d z), d k = d i.val := by
  let S := Finset.univ.filter fun j => d k = d j ∧ z j ≠ 0
  have ne : S.Nonempty := ⟨k, by simp [S, hk]⟩
  let i := S.min' ne
  have hi : d k = d i ∧ z i ≠ 0 := (Finset.mem_filter.mp (S.min'_mem ne)).2
  refine ⟨⟨i, (head_iff _).mpr ⟨hi.2, ?_⟩⟩, hi.1⟩
  intro j hji he
  by_contra hj
  exact (not_le.mpr hji) (S.min'_le j (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hi.1.trans he.symm, hj⟩))

private lemma roots_exist (d z : Vec n) (b : Bool) : Nonempty (Roots d z b) := by
  let D := fun i : ↥(heads d z) => d i.val
  let mass := fun i : ↥(heads d z) => ∑ k, if d k = D i then (z k)^2 else 0
  have pos (i : ↥(heads d z)) : 0 < mass i := by
    apply Finset.sum_pos'
    · intro k _
      split <;> positivity
    · refine ⟨i.val, Finset.mem_univ _, ?_⟩
      rw [if_pos (show d i.val = D i from rfl)]
      exact sq_pos_of_ne_zero ((head_iff _).mp i.property).1
  let w := fun i => Real.sqrt (mass i)
  have wn : ∀ i, w i ≠ 0 := fun i => (Real.sqrt_pos.mpr (pos i)).ne'
  obtain ⟨t, hinj, hr⟩ := simpleRoots D w (head_inj d z) wn b
  refine ⟨⟨t, hinj, fun i => ⟨?_, ?_⟩⟩⟩
  · intro k hk
    obtain ⟨j, hj⟩ := covered d z k hk
    rw [hj]
    exact (hr i).1 j
  · rw [← (hr i).2]
    have w2 (j) : w j ^ 2 = mass j := Real.sq_sqrt (pos j).le
    simp only [w2, mass, Finset.sum_div]
    rw [Finset.sum_comm, dotProduct]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : z k = 0
    · simp [hk]
    obtain ⟨j, hj⟩ := covered d z k hk
    change d k = D j at hj
    rw [Finset.sum_eq_single j]
    · simp only [fraction, hj, if_true]
      ring
    · intro l _ hlj
      have ne : d k ≠ D l := fun e => hlj (head_inj d z (e.symm.trans hj))
      rw [if_neg ne, zero_div]
    · simp

private lemma fixed_ne (i : Fin n) (hi : i ∉ heads d z) : fixedCol d z i ≠ 0 := by
  intro e
  have ei := congrFun e i
  by_cases h : z i = 0
  · simp [fixedCol, h] at ei
  have hprev : ∃ k, k < i ∧ d k = d i ∧ z k ≠ 0 := by
    by_contra! hh
    exact hi ((head_iff _).mpr ⟨h,hh⟩)
  obtain ⟨k, l, he, hz⟩ := hprev
  have hp : 0 < prior d z i ⬝ᵥ z := by
    apply Finset.sum_pos'
    · intro j _
      simp only [prior]
      split
      · exact mul_self_nonneg _
      · simp
    · exact ⟨k, Finset.mem_univ _, by simp [prior, l, he, mul_self_pos.mpr hz]⟩
  have epi : prior d z i i = 0 := by simp [prior]
  simp [fixedCol, h, epi] at ei
  exact hp.ne' ei

private lemma fixed_dot (i : Fin n) (x : Vec n) (c : ℝ)
    (hx : ∀ k, k ≤ i → d k = d i → x k = c * z k) :
    fixedCol d z i ⬝ᵥ x = 0 := by
  have hi := hx i le_rfl rfl
  by_cases h : z i = 0
  · simp [fixedCol, h, single_dotProduct, hi]
  have hp : prior d z i ⬝ᵥ x = c * (prior d z i ⬝ᵥ z) := by
    rw [dotProduct, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k < i ∧ d k = d i
    · rw [hx k hk.1.le hk.2]
      ring
    · simp [prior, hk]
  simp only [fixedCol, if_neg h, sub_dotProduct, single_dotProduct, smul_dotProduct,
    smul_eq_mul, hi, hp]
  ring

private lemma fixed_orth (d z : Vec n) {i j : Fin n} (h : i < j) :
    fixedCol d z i ⬝ᵥ fixedCol d z j = 0 := by
  apply fixed_dot i _ (if d i = d j then -z j else 0)
  intro k hk he
  have l := hk.trans_lt h
  by_cases hj : z j = 0
  · simp [fixedCol, hj, l.ne]
  simp only [fixedCol, if_neg hj, Pi.sub_apply, Pi.single_apply, if_neg l.ne, Pi.smul_apply,
    smul_eq_mul, prior, l, he, true_and]
  split <;> ring


private lemma fixed_eigen (d z : Vec n) (b : Bool) (i : Fin n) :
    perturb d z b *ᵥ fixedCol d z i = d i • fixedCol d z i := by
  have hz : z ⬝ᵥ fixedCol d z i = 0 := by
    rw [dotProduct_comm]
    exact fixed_dot i _ 1 (fun _ _ _ => (one_mul _).symm)
  funext k
  rw [act, hz, mul_zero, mul_zero, add_zero, Pi.smul_apply, smul_eq_mul]
  by_cases h : d k = d i
  · rw [h]
  have hki : k ≠ i := fun e => h (congrArg d e)
  have he : fixedCol d z i k = 0 := by
    by_cases hi : z i = 0 <;> simp [fixedCol, hi, hki, prior, h]
  rw [he, mul_zero, mul_zero]

private lemma frac_eigen {t : ℝ} (ht : Secular d z b t) :
    perturb d z b *ᵥ fraction d z t = t • fraction d z t := by
  funext k
  rw [act, ht.2, Pi.smul_apply, smul_eq_mul, mul_left_comm (coeff b), coeff_sq, mul_one]
  by_cases h : z k = 0
  · simp [fraction, h]
  have he : (t - d k) * fraction d z t k = z k :=
    mul_div_cancel₀ _ (sub_ne_zero.mpr (ht.1 k h))
  linear_combination -he

private lemma frac_orth {t s : ℝ} (ht : Secular d z b t) (hs : Secular d z b s)
    (ne : t ≠ s) : fraction d z t ⬝ᵥ fraction d z s = 0 := by
  have sym : (perturb d z b)ᵀ = perturb d z b := by
    simp [perturb, transpose_vecMulVec]
  have h := dotProduct_mulVec (fraction d z t) (perturb d z b) (fraction d z s)
  rw [frac_eigen hs, ← mulVec_transpose, sym, frac_eigen ht, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, smul_eq_mul] at h
  apply (mul_eq_zero.mp (show (t - s) * (fraction d z t ⬝ᵥ fraction d z s) = 0 by
    rw [sub_mul, h, sub_self])).resolve_left (sub_ne_zero.mpr ne)

private lemma fixed_frac (d z : Vec n) (i : Fin n) (t : ℝ) :
    fixedCol d z i ⬝ᵥ fraction d z t = 0 := by
  apply fixed_dot i _ (t - d i)⁻¹
  intro k _ he
  rw [fraction, he, div_eq_mul_inv, mul_comm]

private lemma raw_orth (r : Roots d z b) {i j : Fin n} (h : i ≠ j) :
    rawCol r i ⬝ᵥ rawCol r j = 0 := by
  by_cases hi : i ∈ heads d z <;> by_cases hj : j ∈ heads d z <;>
    simp only [rawCol, hi, hj, dite_true, dite_false]
  · exact frac_orth (r.property.2 ⟨i,hi⟩) (r.property.2 ⟨j,hj⟩)
      (fun e => h (congrArg Subtype.val (r.property.1 e)))
  · rw [dotProduct_comm]
    exact fixed_frac _ _ _ _
  · exact fixed_frac _ _ _ _
  · rcases lt_or_gt_of_ne h with l|l
    · exact fixed_orth _ _ l
    · rw [dotProduct_comm]
      exact fixed_orth _ _ l

private lemma raw_ne (r : Roots d z b) (i : Fin n) : rawCol r i ≠ 0 := by
  by_cases hi : i ∈ heads d z
  · rw [rawCol, dif_pos hi]
    intro h
    have e := (r.property.2 ⟨i,hi⟩).2
    rw [h, dotProduct_zero] at e
    exact coeff_ne _ e.symm
  · rw [rawCol, dif_neg hi]
    exact fixed_ne i hi

private lemma raw_eigen (r : Roots d z b) (i : Fin n) :
    perturb d z b *ᵥ rawCol r i = values r i • rawCol r i := by
  by_cases hi : i ∈ heads d z
  · simp only [rawCol, values, dif_pos hi]
    exact frac_eigen (r.property.2 ⟨i,hi⟩)
  · simp only [rawCol, values, dif_neg hi]
    exact fixed_eigen d z b i

private lemma dot_nonneg (v : Vec n) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg (fun k _ => mul_self_nonneg (v k))


/- 以下给出逐根二分的收敛界。全部区间均在符号变换后的坐标中讨论。 -/
private def Gap (D z : Vec n) (p t : ℝ) : Prop :=
  p < t ∧ ∀ j, z j ≠ 0 → p < D j → t < D j

private lemma term (a t : ℝ) : a * (a / t) = a ^ 2 / t := by ring

private lemma term_lt {D z : Vec n} {p x y : ℝ} (hx : Gap D z p x) (hy : Gap D z p y)
    (l : x < y) (j : Fin n) (hj : z j ≠ 0) :
    z j * fraction D z y j < z j * fraction D z x j := by
  have hp : 0 < (x - D j) * (y - D j) := by
    by_cases h : p < D j
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (hx.2 j hj h)) (sub_neg.mpr (hy.2 j hj h))
    · exact mul_pos (sub_pos.mpr (lt_of_le_of_lt (le_of_not_gt h) hx.1))
        (sub_pos.mpr (lt_of_le_of_lt (le_of_not_gt h) hy.1))
  have hn := mul_ne_zero_iff.mp hp.ne'
  simp only [fraction, term]
  rw [← sub_pos, div_sub_div _ _ hn.1 hn.2, mul_comm (x - D j) (z j ^ 2),
    ← mul_sub, sub_sub_sub_cancel_right]
  exact div_pos (mul_pos (sq_pos_of_ne_zero hj) (sub_pos.mpr l)) hp

private lemma decreasing {D z : Vec n} {p x y : ℝ} (hz : ∃ j, z j ≠ 0)
    (hx : Gap D z p x) (hy : Gap D z p y) (l : x < y) :
    z ⬝ᵥ fraction D z y < z ⬝ᵥ fraction D z x := by
  apply Finset.sum_lt_sum
  · intro j _
    by_cases hj : z j = 0
    · simp [hj]
    · exact (term_lt hx hy l j hj).le
  · obtain ⟨j,hj⟩ := hz
    exact ⟨j, Finset.mem_univ _, term_lt hx hy l j hj⟩

private lemma width {D z : Vec n} {p t : ℝ} (ht : Gap D z p t)
    (e : z ⬝ᵥ fraction D z t = 1) : t - p ≤ z ⬝ᵥ z := by
  calc
    _ = (t - p) * (z ⬝ᵥ fraction D z t) := by rw [e, mul_one]
    _ ≤ _ := by
      rw [dotProduct, dotProduct, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : z j = 0
      · simp [hj]
      rw [fraction, term, ← sq]
      by_cases h : p < D j
      · exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.1.le)
          (div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr
            (ht.2 j hj h).le))).trans (sq_nonneg _)
      · have hle := le_of_not_gt h
        rw [← mul_div_assoc, div_le_iff₀ (sub_pos.mpr (lt_of_le_of_lt hle ht.1)), mul_comm]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_left hle _) (sq_nonneg _)

private lemma lower_error {D z : Vec n} {p t : ℝ} (hz : ∃ j, z j ≠ 0)
    (ht : Gap D z p t) (e : z ⬝ᵥ fraction D z t = 1) (k : ℕ) :
    0 ≤ t - lower D z p k ∧ t - lower D z p k ≤ (z ⬝ᵥ z) / (2 : ℝ)^k := by
  obtain ⟨j,hj⟩ := hz
  have hpos : 0 < z ⬝ᵥ z := by
    refine lt_of_le_of_ne (dot_nonneg z) ?_
    exact fun h => hj (congrFun (dotProduct_self_eq_zero.mp h.symm) j)
  have hb (k : ℕ) : p ≤ lower D z p k ∧ lower D z p k ≤ t ∧
      t - lower D z p k ≤ (z ⬝ᵥ z) / (2 : ℝ)^k := by
    induction k with
    | zero => simpa [lower] using And.intro ht.1.le (width ht e)
    | succ k ih =>
      let δ := (z ⬝ᵥ z) / (2 : ℝ)^(k+1)
      let mid := lower D z p k + δ
      have hp : 0 < δ := by unfold δ; positivity
      have hm : p < mid := lt_of_le_of_lt ih.1 (lt_add_of_pos_right _ hp)
      have hd : (z ⬝ᵥ z) / (2 : ℝ)^k = δ + δ := by
        unfold δ
        rw [pow_succ]
        ring
      have he := ih.2.2
      rw [hd] at he
      have test : ((∀ j, z j ≠ 0 → p < D j → mid < D j) ∧
          1 < z ⬝ᵥ fraction D z mid) ↔ mid < t := by
        constructor
        · rintro ⟨hl, hf⟩
          rcases lt_trichotomy mid t with h|h|h
          · exact h
          · rw [h, e] at hf
            exact (lt_irrefl _ hf).elim
          · have hh := decreasing ⟨j,hj⟩ ht ⟨hm,hl⟩ h
            linarith
        · intro h
          have hl : Gap D z p mid := ⟨hm, fun a ha ha' => h.trans (ht.2 a ha ha')⟩
          exact ⟨hl.2, e ▸ decreasing ⟨j,hj⟩ hl ht h⟩
      rw [lower]
      split
      · rename_i h
        have hh := test.mp h
        refine ⟨hm.le, hh.le, ?_⟩
        change t - mid ≤ δ
        unfold mid
        linarith
      · rename_i h
        have hh := le_of_not_gt (mt test.mpr h)
        refine ⟨ih.1, ih.2.1, ?_⟩
        change t - lower D z p k ≤ δ
        unfold mid at hh
        linarith
  exact ⟨sub_nonneg.mpr (hb k).2.1, (hb k).2.2⟩


private lemma orient {t : ℝ} (hs : Secular d z b t) :
    Secular (fun j => coeff b * d j) z true (coeff b * t) := by
  refine ⟨fun k hk e => hs.1 k hk (mul_left_cancel₀ (coeff_ne b) e), ?_⟩
  have hf : fraction (fun j => coeff b * d j) z (coeff b * t) = coeff b • fraction d z t := by
    funext j
    cases b
    · change z j / (-1 * t - -1 * d j) = -1 * (z j / (t - d j))
      rw [← mul_sub, neg_one_mul, div_neg, neg_one_mul]
    · simp [coeff, fraction]
  rw [hf, dotProduct_smul, smul_eq_mul, hs.2, coeff_sq]
  rfl

private lemma locate {t : ℝ} (hs : Secular d z b t) :
    ∃ i : ↥(heads d z), Gap (fun j => coeff b * d j) z (coeff b * d i.val) (coeff b * t) := by
  let D := fun j => coeff b * d j
  let x := coeff b * t
  have hr : Secular D z true x := orient hs
  let S := Finset.univ.filter fun j => z j ≠ 0 ∧ D j < x
  have ne : S.Nonempty := by
    by_contra hn
    have hle : z ⬝ᵥ fraction D z x ≤ 0 := by
      apply Finset.sum_nonpos
      intro j _
      by_cases hj : z j = 0
      · simp [hj]
      have he : x ≤ D j := le_of_not_gt (fun h =>
        hn ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj,h⟩⟩)
      rw [fraction, term]
      exact div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr he)
    rw [hr.2] at hle
    norm_num [coeff] at hle
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image S D ne
  have ha : z k ≠ 0 ∧ D k < x := (Finset.mem_filter.mp hk).2
  obtain ⟨i,hi⟩ := covered d z k ha.1
  refine ⟨i, ?_⟩
  rw [← hi]
  refine ⟨ha.2, ?_⟩
  intro j hj l
  rcases lt_or_gt_of_ne (hr.1 j hj) with h|h
  · exact h
  · exact (not_le.mpr l (hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj,h⟩))).elim

private lemma ordered (d z : Vec n) (b : Bool) :
    ∃ r : Roots d z b, ∀ i : ↥(heads d z),
      Gap (fun j => coeff b * d j) z (coeff b * d i.val) (coeff b * r.val i) := by
  obtain ⟨r⟩ := roots_exist d z b
  choose f hf using fun j => locate (r.property.2 j)
  have inj : Function.Injective f := by
    intro i j h
    have hi := hf i
    rw [h] at hi
    have hz : ∃ k, z k ≠ 0 := ⟨i.val, ((head_iff _).mp i.property).1⟩
    have ei := (orient (r.property.2 i)).2
    have ej := (orient (r.property.2 j)).2
    apply r.property.1
    apply mul_left_cancel₀ (coeff_ne b)
    rcases lt_trichotomy (coeff b * r.val i) (coeff b * r.val j) with l|l|l
    · have he := decreasing hz hi (hf j) l
      rw [ei,ej] at he
      exact (lt_irrefl _ he).elim
    · exact l
    · have he := decreasing hz (hf j) hi l
      rw [ei,ej] at he
      exact (lt_irrefl _ he).elim
  let e := Equiv.ofBijective f ⟨inj, Finite.surjective_of_injective inj⟩
  refine ⟨⟨r.val ∘ e.symm, r.property.1.comp e.symm.injective,
    fun j => r.property.2 (e.symm j)⟩, fun i => ?_⟩
  have h := hf (e.symm i)
  rw [show f (e.symm i) = i from e.apply_symm_apply i] at h
  exact h

private lemma bisection_solver (n : ℕ) : ∃ solve : Solver n, ByBisection solve := by
  choose solve hs using fun (d z : Vec n) b => ordered d z b
  refine ⟨solve, ?_⟩
  intro d z b i k
  exact lower_error ⟨i.val, ((head_iff _).mp i.property).1⟩ (hs d z b i)
    (orient ((solve d z b).property.2 i)).2 k

private lemma dot_unit {x : Vec n} (hx : x ≠ 0) : unitCol x ⬝ᵥ unitCol x = 1 := by
  have hn := mt dotProduct_self_eq_zero.mp hx
  simp only [unitCol, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc, ← mul_inv, ← sq, Real.sq_sqrt (dot_nonneg x), inv_mul_cancel₀ hn]

private lemma rot_orth (r : Roots d z b) : (rotation r)ᵀ * rotation r = 1 := by
  ext i j
  rw [gram_entry, one_apply]
  change unitCol (rawCol r i) ⬝ᵥ unitCol (rawCol r j) = _
  by_cases h : i = j
  · subst j
    rw [if_pos rfl]
    exact dot_unit (raw_ne r i)
  · rw [if_neg h]
    simp only [unitCol, smul_dotProduct, dotProduct_smul, raw_orth r h, smul_zero]

private lemma rot_diag (r : Roots d z b) :
    (rotation r)ᵀ * perturb d z b * rotation r = diagonal (values r) := by
  have he : perturb d z b * rotation r = rotation r * diagonal (values r) := by
    ext k i
    rw [mul_diagonal]
    change (perturb d z b *ᵥ unitCol (rawCol r i)) k = unitCol (rawCol r i) k * _
    rw [unitCol, mulVec_smul, raw_eigen, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply]
    simp only [smul_eq_mul]
    ring
  rw [Matrix.mul_assoc, he, ← Matrix.mul_assoc, rot_orth, Matrix.one_mul]


/- 用因子表逐个投影，不形成稠密的右矩阵乘积。 -/
private lemma project_eq (L : List (Mat n n)) (x : Vec n) :
    project L x = (expand L)ᵀ *ᵥ x := by
  induction L with
  | nil => simp [project, expand]
  | cons Q qs ih => rw [project, ih, expand, transpose_mul, mulVec_mulVec]

private def Represents (F : Frame n) (G : Mat n n) : Prop :=
  (expand F.factors)ᵀ * expand F.factors = 1 ∧
  (expand F.factors)ᵀ * G * expand F.factors = diagonal F.diag

private lemma nested (P Q G : Mat n n) :
    (P * Q)ᵀ * G * (P * Q) = Qᵀ * (Pᵀ * G * P) * Q := by
  simp only [transpose_mul, Matrix.mul_assoc]

private lemma advance (solve : Solver n) {F : Frame n} {G : Mat n n}
    (h : Represents F G) (b : Bool) (x : Vec n) :
    Represents (step solve F b x) (G + coeff b • vecMulVec x x) := by
  let P := expand F.factors
  let y := project F.factors x
  let r := solve F.diag y b
  have hh : Pᵀ * (G + coeff b • vecMulVec x x) * P = perturb F.diag y b := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec,
      vecMulVec_mul, ← mulVec_transpose, show Pᵀ * G * P = _ from h.2]
    unfold perturb y
    rw [project_eq]
  change (P * rotation r)ᵀ * (P * rotation r) = 1 ∧
    (P * rotation r)ᵀ * _ * (P * rotation r) = diagonal (values r)
  constructor
  · have hP : Pᵀ * P = 1 := h.1
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Pᵀ, hP, Matrix.one_mul, rot_orth]
  · rw [nested, hh]
    exact rot_diag r

private lemma start {A U : Mat m n} {σ : Vec n} {V : Mat n n} (h : IsSVD A U σ V) :
    Represents ⟨fun i => σ i ^ 2, [V], 0, 0⟩ (Aᵀ * A) := by
  obtain ⟨hv, _, hu, ha⟩ := h
  have e : A * V = U * diagonal σ := by
    rw [ha, Matrix.mul_assoc, hv, Matrix.mul_one]
  simp only [Represents, expand, Matrix.one_mul]
  refine ⟨hv, ?_⟩
  have g : Vᵀ * (Aᵀ * A) * V = (A * V)ᵀ * (A * V) := by
    simp only [transpose_mul, Matrix.mul_assoc]
  rw [g, e, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hu]
  simp only [diagonal_transpose, diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases hi : σ i = 0 <;> simp [hi, sq]

private lemma end_gram (A : Mat (m+2) n) (a c : Vec n) :
    (replaceEnds A a c)ᵀ * replaceEnds A a c =
    Aᵀ * A + coeff false • vecMulVec (A 0) (A 0) +
      coeff false • vecMulVec (A (Fin.last (m+1))) (A (Fin.last (m+1))) +
      coeff true • vecMulVec a a + coeff true • vecMulVec c c := by
  let last := Fin.last (m+1)
  have diff : (0 : Fin (m+2)) ≠ last := by
    simp [last, Fin.ext_iff]
  ext i j
  have aux (k : Fin (m+2)) :
      replaceEnds A a c k i * replaceEnds A a c k j =
      A k i * A k j + (if k = 0 then a i * a j - A 0 i * A 0 j else 0) +
        (if k = last then c i * c j - A last i * A last j else 0) := by
    by_cases h : k = 0
    · subst k
      simp [replaceEnds, diff]
    · by_cases l : k = last
      · subst k
        simp [replaceEnds, h, last]
      · simp [replaceEnds, h, show k ≠ Fin.last (m+1) from l, l]
  simp only [Matrix.mul_apply, transpose_apply, aux, Finset.sum_add_distrib, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, vecMulVec_apply]
  simp [coeff, last]
  ring

private lemma after_update (solve : Solver n) {A U : Mat (m+2) n} {σ : Vec n} {V : Mat n n}
    (h : IsSVD A U σ V) (a c : Vec n) :
    Represents (update solve A σ V a c) ((replaceEnds A a c)ᵀ * replaceEnds A a c) := by
  rw [end_gram]
  exact advance solve (advance solve (advance solve (advance solve (start h) false (A 0))
    false (A (Fin.last (m+1)))) true a) true c

private lemma count_step (solve : Solver n) (F : Frame n) (b : Bool) (x : Vec n) :
    (step solve F b x).rootCount ≤ F.rootCount + n := by
  apply Nat.add_le_add_left
  simpa using (heads F.diag (project F.factors x)).card_le_univ

private lemma budget (solve : Solver n) (A : Mat (m+2) n) (σ : Vec n) (V : Mat n n)
    (a c : Vec n) :
    let F := update solve A σ V a c
    F.factors.length = 5 ∧ F.matvecs = 10 ∧ F.rootCount ≤ 4 * n := by
  refine ⟨rfl, rfl, ?_⟩
  unfold update
  dsimp only
  refine (count_step _ _ _ _).trans ?_
  refine (Nat.add_le_add_right (count_step _ _ _ _) _).trans ?_
  refine (Nat.add_le_add_right (Nat.add_le_add_right (count_step _ _ _ _) _) _).trans ?_
  refine (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (count_step _ _ _ _) _) _) _).trans ?_
  change 0 + n + n + n + n ≤ 4 * n
  omega


/- 对于最终为零的奇异值，先由列平方和为零推出整列为零。 -/
private lemma finish {M : Mat m n} {F : Frame n} (h : Represents F (Mᵀ * M)) :
    IsSVD M (leftFactor M F) (singular F) (expand F.factors) := by
  let V := expand F.factors
  let Y := M * V
  let s := singular F
  have hv : Vᵀ * V = 1 := h.1
  have gy : Yᵀ * Y = diagonal F.diag := by
    calc
      _ = Vᵀ * (Mᵀ * M) * V := by simp only [Y, transpose_mul, Matrix.mul_assoc]
      _ = diagonal F.diag := h.2
  have norm (i : Fin n) : Yᵀ i ⬝ᵥ Yᵀ i = F.diag i := by
    rw [← gram_entry, gy, diagonal_apply_eq]
  have ss (i : Fin n) : (s i)^2 = F.diag i :=
    Real.sq_sqrt ((norm i) ▸ dot_nonneg (Yᵀ i))
  have ys : leftFactor M F * diagonal s = Y := by
    ext k i
    change (Y * diagonal (fun j => (s j)⁻¹) * diagonal s) k i = _
    rw [mul_diagonal, mul_diagonal]
    by_cases hi : s i = 0
    · have hz : Yᵀ i = 0 := by
        rw [← dotProduct_self_eq_zero, norm, ← ss, hi, zero_pow (by decide : 2 ≠ 0)]
      have hz' : Y k i = 0 := congrFun hz k
      rw [hz', zero_mul, zero_mul]
    · rw [mul_assoc, inv_mul_cancel₀ hi, mul_one]
  refine ⟨hv, fun i => Real.sqrt_nonneg _, ?_, ?_⟩
  · let W := diagonal (fun j => (s j)⁻¹)
    change (Y * W)ᵀ * (Y * W) = diagonal (fun i => if s i = 0 then (0 : ℝ) else 1)
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Yᵀ, gy]
    simp only [W, diagonal_transpose, diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← ss]
    by_cases hi : s i = 0
    · simp [hi]
    · rw [if_neg hi]
      field_simp
  · change M = leftFactor M F * diagonal s * Vᵀ
    rw [ys]
    unfold Y
    rw [Matrix.mul_assoc, mul_eq_one_comm.mp hv, Matrix.mul_one]

end
end TwoRows

open TwoRows

theorem OMA.solution : type_of% @OMA.S_mo_72250_c2.main := by
  intro n
  refine ⟨bisection_solver n, ?_⟩
  intro solve m A U σ V a c h
  exact ⟨finish (after_update solve h a c), budget solve A σ V a c⟩
