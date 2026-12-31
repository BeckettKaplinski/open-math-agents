import OMAStatements.S_mo_306041_c2

open Polynomial OMA.S_mo_306041_c2

namespace ExpansionRank

noncomputable section

variable {F : Type} [Field F] {n : ℕ}

abbrev Vec (F : Type) (n : ℕ) := Fin (n + 1) → F

def ev (x : LaurentSeries F) (w : Vec F n) : LaurentSeries F :=
  ∑ i, algebraMap F (LaurentSeries F) (w i) * x ^ i.val

def poly (w : Vec F n) : F[X] :=
  ∑ i, C (w i) * X ^ i.val

lemma degree_poly (w : Vec F n) : (poly w).natDegree ≤ n :=
  natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ i.isLt)

lemma eval_poly (x : LaurentSeries F) (w : Vec F n) : aeval x (poly w) = ev x w := by
  simp only [poly, ev, map_sum, map_mul, aeval_C, map_pow, aeval_X]

lemma eval_vec (x : LaurentSeries F) {P : F[X]} (h : P.natDegree ≤ n) :
    aeval x P = ev x (n := n) (fun i => P.coeff i.val) := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le h)]
  simp only [Algebra.smul_def]
  exact (Fin.sum_univ_eq_sum_range (fun i => algebraMap F (LaurentSeries F) (P.coeff i) * x ^ i) (n + 1)).symm

lemma t_pow (i : ℕ) : t F ^ i = HahnSeries.single (i : ℤ) 1 := by
  simp [t, HahnSeries.single_pow]

lemma coeff_scalar (u : F) (x : LaurentSeries F) (j : ℤ) :
    (algebraMap F (LaurentSeries F) u * x).coeff j = u * x.coeff j := by
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul]

lemma ev_coeff (w : Vec F n) (k : Fin (n + 1)) :
    (ev (t F) w).coeff (k.val : ℤ) = w k := by
  simp [ev, t_pow, HahnSeries.coeff_sum, coeff_scalar,
    HahnSeries.coeff_single, Fin.val_inj]

lemma ev_out (w : Vec F n) (j : ℤ) (h : ¬(0 ≤ j ∧ j ≤ (n : ℤ))) :
    (ev (t F) w).coeff j = 0 := by
  rw [ev, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi : j ≠ (i.val : ℤ) := by omega
  rw [t_pow, coeff_scalar, HahnSeries.coeff_single_of_ne hi, mul_zero]

lemma prod_coeff (A : LaurentSeries F) (w : Vec F n) (j : ℤ) :
    (A * ev (t F) w).coeff j = ∑ i, w i * A.coeff (j - i.val) := by
  rw [ev, Finset.mul_sum, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, coeff_scalar, t_pow, HahnSeries.coeff_mul_single, mul_one]

lemma conv_eq (P : F[X]) (S : LaurentSeries F) (j : ℤ) :
    convCoeff P S j = (S * aeval (t F) P).coeff j := by
  rw [eval_vec (t F) (le_refl P.natDegree), prod_coeff]
  exact (Fin.sum_univ_eq_sum_range (fun i => P.coeff i * S.coeff (j - i)) _).symm

lemma trans_t : Transcendental F (t F) := by
  rw [transcendental_iff]
  intro P h
  rw [eval_vec (t F) (le_refl P.natDegree)] at h
  ext k
  rw [coeff_zero]
  by_cases hk : k ≤ P.natDegree
  · let i : Fin (P.natDegree + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
    have he := ev_coeff (fun l => P.coeff l.val) i
    rw [h, HahnSeries.coeff_zero] at he
    exact he.symm
  · exact coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hk)

def den (c d : F) : LaurentSeries F :=
  algebraMap F (LaurentSeries F) c * t F + algebraMap F (LaurentSeries F) d

lemma den_ne {a b c d : F} (hd : a * d - b * c ≠ 0) : den c d ≠ 0 := by
  intro h
  have hp : (C c * X + C d : F[X]) = 0 :=
    (transcendental_iff.mp trans_t) _ (by simpa only [den, map_add, map_mul, aeval_C, aeval_X] using h)
  have hc : c = 0 := by simpa using congrArg (fun p : F[X] => p.coeff 1) hp
  have hd' : d = 0 := by simpa using congrArg (fun p : F[X] => p.coeff 0) hp
  exact hd (by simp [hc, hd'])

/-- 由逆分式线性变换恢复 t，故变换后的参数也超越。 -/
lemma trans_arg {a b c d : F} (hd : a * d - b * c ≠ 0) :
    Transcendental F (arg a b c d) := by
  let ι := algebraMap F (LaurentSeries F)
  let y := arg a b c d
  have he : y * (ι c * t F + ι d) = ι a * t F + ι b :=
    div_mul_cancel₀ _ (den_ne hd)
  have hu : ι c * y - ι a ≠ 0 := by
    intro h
    apply hd
    apply ι.injective
    rw [map_zero, map_sub, map_mul, map_mul]
    linear_combination ι c * he - (ι c * t F + ι d) * h
  have hx : t F = (ι b - ι d * y) / (ι c * y - ι a) := by
    apply (eq_div_iff hu).mpr
    linear_combination he
  intro hy
  apply trans_t (F := F)
  rw [hx, div_eq_mul_inv]
  exact ((isAlgebraic_algebraMap b).sub ((isAlgebraic_algebraMap d).mul hy)).mul
    (((isAlgebraic_algebraMap c).mul hy).sub (isAlgebraic_algebraMap a)).inv

variable {a b c d : F}

lemma image_eval (hd : a * d - b * c ≠ 0) (i : Fin (n + 1)) :
    aeval (t F) (imageMonomial a b c d n i) =
      arg a b c d ^ i.val * den c d ^ n := by
  simp only [imageMonomial, map_mul, map_pow, map_add, aeval_C, aeval_X]
  change den a b ^ i.val * den c d ^ (n - i.val) =
    (den a b / den c d) ^ i.val * den c d ^ n
  have hn : den c d ^ n = den c d ^ i.val * den c d ^ (n - i.val) := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)]
  rw [div_pow, hn, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ (den_ne hd))]

lemma transformed_coeff (hd : a * d - b * c ≠ 0) (S : LaurentSeries F)
    (w : Vec F n) (j : ℤ) :
    (S * (ev (arg a b c d) w * den c d ^ n)).coeff j =
      ∑ i, w i * convCoeff (imageMonomial a b c d n i) S j := by
  rw [ev, Finset.sum_mul, Finset.mul_sum, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [conv_eq, image_eval hd, mul_assoc (algebraMap F (LaurentSeries F) (w i)),
    mul_left_comm S, coeff_scalar]

/-- 从 A 与候选分母的卷积读出唯一可能的分子。 -/
def numerator (A : LaurentSeries F) (w : Vec F n) : Vec F n :=
  fun k => (A * ev (t F) w).coeff (k.val : ℤ)

lemma left_rows (a b c d : F) (A B : LaurentSeries F) (w : Vec F n) :
    (∀ j : ℤ, ∑ i, w i * relationMatrix a b c d A B n (.inl j) i = 0) ↔
    A * ev (t F) w = ev (t F) (numerator A w) := by
  constructor
  · intro h
    apply HahnSeries.ext
    funext j
    by_cases hj : 0 ≤ j ∧ j ≤ (n : ℤ)
    · let k : Fin (n + 1) := ⟨j.toNat, by omega⟩
      have hk : (k.val : ℤ) = j := Int.toNat_of_nonneg hj.1
      rw [← hk, ev_coeff]
      rfl
    · rw [ev_out _ _ hj, prod_coeff]
      simpa only [relationMatrix, Matrix.of_apply, if_neg hj] using h j
  · intro h j
    by_cases hj : 0 ≤ j ∧ j ≤ (n : ℤ)
    · simp [relationMatrix, hj]
    · simp only [relationMatrix, Matrix.of_apply, if_neg hj]
      rw [← prod_coeff, h, ev_out _ _ hj]

lemma right_row (hd : a * d - b * c ≠ 0) (A B : LaurentSeries F)
    (w : Vec F n) (j : ℤ) :
    ∑ i, w i * relationMatrix a b c d A B n (.inr j) i =
      (ev (arg a b c d) (numerator A w) * den c d ^ n).coeff j -
      (B * (ev (arg a b c d) w * den c d ^ n)).coeff j := by
  have hp := transformed_coeff hd 1 (numerator A w) j
  rw [one_mul] at hp
  rw [hp, transformed_coeff hd B w j]
  simp only [relationMatrix, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib, numerator,
    prod_coeff, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

lemma right_rows (hd : a * d - b * c ≠ 0) (A B : LaurentSeries F) (w : Vec F n) :
    (∀ j : ℤ, ∑ i, w i * relationMatrix a b c d A B n (.inr j) i = 0) ↔
    B * ev (arg a b c d) w = ev (arg a b c d) (numerator A w) := by
  simp only [right_row hd, sub_eq_zero, ← mul_assoc]
  constructor
  · intro h
    exact mul_right_cancel₀ (pow_ne_zero n (den_ne hd)) (HahnSeries.ext (funext h)).symm
  · intro h j
    rw [h]


/-- 列秩下降等价于存在一个非零向量使所有行的点积为零，行数可以无限。 -/
lemma rank_iff (M : Matrix (ℤ ⊕ ℤ) (Fin (n + 1)) F) :
    M.rank ≤ n ↔ ∃ w : Vec F n, w ≠ 0 ∧ ∀ r, ∑ i, w i * M r i = 0 := by
  have h : M.rank ≤ n ↔ ¬ LinearIndependent F M.col := by
    rw [M.rank_eq_finrank_span_cols, linearIndependent_iff_card_le_finrank_span,
      Fintype.card_fin, not_le, Nat.lt_succ_iff]
    rfl
  rw [h, Fintype.not_linearIndependent_iff]
  apply exists_congr
  intro w
  rw [and_comm, Function.ne_iff]
  simp only [funext_iff, Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.col, Matrix.transpose_apply]

lemma criterion (hd : a * d - b * c ≠ 0) (A B : LaurentSeries F) (n : ℕ) :
    (relationMatrix a b c d A B n).rank ≤ n ↔
      ∃ w : Vec F n, w ≠ 0 ∧ A * ev (t F) w = ev (t F) (numerator A w) ∧
        B * ev (arg a b c d) w = ev (arg a b c d) (numerator A w) := by
  rw [rank_iff]
  apply exists_congr
  intro w
  rw [← left_rows a b c d A B w, ← right_rows hd A B w]
  exact and_congr_right fun _ => Sum.forall

lemma poly_ne {w : Vec F n} (hw : w ≠ 0) : poly w ≠ 0 := by
  intro h
  have he : ev (t F) w = 0 := by rw [← eval_poly, h, map_zero]
  apply hw
  funext i
  rw [← ev_coeff w i, he, HahnSeries.coeff_zero]
  rfl

lemma eval_ne {x : LaurentSeries F} (hx : Transcendental F x)
    {q : F[X]} (hq : q ≠ 0) : aeval x q ≠ 0 :=
  fun e => hq (transcendental_iff.mp hx q e)

end
end ExpansionRank

open ExpansionRank

theorem OMA.solution : type_of% @OMA.S_mo_306041_c2.main := by
  intro F inst a b c d hd A B n
  rw [criterion hd]
  constructor
  · rintro ⟨p, q, hp, hq, hne, ha, hb⟩
    have ht := eval_ne (trans_t (F := F)) hne
    have hy := eval_ne (trans_arg hd) hne
    replace ha := (eq_div_iff ht).mp ha
    replace hb := (eq_div_iff hy).mp hb
    let w : Vec F n := fun i => q.coeff i.val
    let v : Vec F n := fun i => p.coeff i.val
    rw [eval_vec _ hq, eval_vec _ hp] at ha hb
    have hv : numerator A w = v := by
      funext i
      change (A * ev (t F) w).coeff (i.val : ℤ) = v i
      exact (congrArg (fun x : LaurentSeries F => x.coeff (i.val : ℤ)) ha).trans (ev_coeff v i)
    refine ⟨w, ?_, ?_⟩
    · intro hw
      apply ht
      rw [eval_vec _ hq]
      change ev (t F) w = 0
      simp [hw, ev]
    · rw [hv]
      exact ⟨ha, hb⟩
  · rintro ⟨w, hw, ha, hb⟩
    have hq := poly_ne hw
    refine ⟨poly (numerator A w), poly w, degree_poly _, degree_poly _, hq,
      (eq_div_iff (eval_ne trans_t hq)).mpr ?_, (eq_div_iff (eval_ne (trans_arg hd) hq)).mpr ?_⟩
    · rw [eval_poly, eval_poly]
      exact ha
    · rw [eval_poly, eval_poly]
      exact hb
