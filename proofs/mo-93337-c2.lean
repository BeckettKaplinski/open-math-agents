import OMAStatements.S_mo_93337_c2

open Matrix InnerProductSpace

namespace OMA.S_mo_93337_c2

noncomputable section

variable {n m : ℕ}

private lemma band_of_upper {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (P : Matrix (Fin n) (Fin n) ℝ) (b : ℕ)
    (h : ∀ i j : Fin n, i.val + b < j.val → (Pᵀ * M * P) i j = 0) :
    Banded b (Pᵀ * M * P) := by
  have hs : (Pᵀ * M * P).IsSymm := by
    unfold IsSymm
    rw [transpose_mul, transpose_mul, transpose_transpose, hM.eq, Matrix.mul_assoc]
  rintro i j (hij | hji)
  · exact h i j hij
  · exact (hs.apply j i).trans (h j i hji)

private lemma fixed_initial (f : Fin n → EuclideanSpace ℝ (Fin n))
    (hf : ∀ i : Fin n, i.val < n / 2 → f i = EuclideanSpace.single i 1)
    (hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n))
    (i : Fin n) (hi : i.val < n / 2) :
    gramSchmidtOrthonormalBasis hd f i = EuclideanSpace.single i 1 := by
  have hgs : ∀ k : Fin n, k.val < n / 2 →
      gramSchmidt ℝ f k = EuclideanSpace.single k 1 := by
    intro k
    have wf : WellFounded (fun a b : Fin n => a < b) := wellFounded_lt
    induction k using wf.induction with
    | h k ih =>
      intro hk
      have e := gramSchmidt_def'' ℝ f k
      rw [Finset.sum_eq_zero, add_zero] at e
      · exact e.symm.trans (hf k hk)
      · intro l hl
        have hlk := Finset.mem_Iio.mp hl
        rw [ih l hlk (lt_trans hlk hk), hf k hk]
        simp [EuclideanSpace.inner_single_left, hlk.ne]
  have hnorm : gramSchmidtNormed ℝ f i = EuclideanSpace.single i 1 := by
    simp [gramSchmidtNormed, hgs i hi]
  rw [gramSchmidtOrthonormalBasis_apply hd, hnorm]
  simp [hnorm]

/- 先放入标准基的前半段，再依次放入 A 的前几行。补齐正交基时，即使
   输入向量线性相关，较晚的基向量仍与所有较早的输入正交。 -/
private lemma half_band (A : Matrix (Fin n) (Fin n) ℝ) (d : Fin m → Fin n → ℝ)
    (hA : A.IsSymm) : Attainable A d (n / 2) := by
  let f : Fin n → EuclideanSpace ℝ (Fin n) := fun i =>
    if i.val < n / 2 then EuclideanSpace.single i 1
    else WithLp.toLp 2 (A ⟨i.val - n / 2, by omega⟩)
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) := by simp
  let e := gramSchmidtOrthonormalBasis hd f
  let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => e j i
  have hfix (i : Fin n) (hi : i.val < n / 2) : e i = EuclideanSpace.single i 1 :=
    fixed_initial f (fun k hk => by simp [f, hk]) hd i hi
  have hrow (M : Matrix (Fin n) (Fin n) ℝ) (i k : Fin n) (hi : i.val < n / 2) :
      (Pᵀ * M) i k = M i k := by
    simp [Matrix.mul_apply, P, hfix i hi]
  refine ⟨P, isUnit_iff_exists_inv'.mpr ⟨Pᵀ, ?_⟩, band_of_upper hA P _ ?_,
    fun k => band_of_upper (isSymm_diagonal (d k)) P _ ?_⟩
  · ext i j
    simpa [Matrix.mul_apply, P, Matrix.one_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, mul_comm] using e.inner_eq_ite i j
  · intro i j hij
    have hi : i.val < n / 2 := by omega
    let t : Fin n := ⟨i.val + n / 2, by omega⟩
    have ht : t < j := hij
    have hft : f t = WithLp.toLp 2 (A i) := by
      have h : ¬ t.val < n / 2 := by simp [t]
      rw [show f t = _ from if_neg h]
      congr 2
      exact Fin.ext (Nat.add_sub_cancel i.val (n / 2))
    have hz : inner ℝ (e j) (f t) = 0 :=
      gramSchmidtOrthonormalBasis_inv_triangular hd f ht
    rw [hft] at hz
    rw [Matrix.mul_apply]
    simp_rw [fun k => hrow A i k hi]
    simpa [P, EuclideanSpace.inner_eq_star_dotProduct, dotProduct] using hz
  · intro i j hij
    have hi : i.val < n / 2 := by omega
    have hn : i ≠ j := by omega
    have hz := e.inner_eq_zero hn
    rw [hfix i hi, EuclideanSpace.inner_single_left] at hz
    have hji : e j i = 0 := by simpa using hz
    rw [Matrix.mul_apply]
    simp_rw [fun l => hrow (diagonal (d k)) i l hi]
    simp [diagonal_apply, P, hji]

private lemma optimum (A : Matrix (Fin n) (Fin n) ℝ) (d : Fin m → Fin n → ℝ)
    (hA : A.IsSymm) : ∃ b ≤ n / 2, IsLeast {w | Attainable A d w} b := by
  classical
  have hex : ∃ b, Attainable A d b := ⟨_, half_band A d hA⟩
  exact ⟨Nat.find hex, Nat.find_min' hex (half_band A d hA),
    Nat.find_spec hex, fun _ hb => Nat.find_min' hex hb⟩

/- 反例为 I + uuᵀ + vvᵀ，u 为全 1 向量，v 为从 0 开始的等差数列。
   对角矩阵取 I 和每个 I + Eᵢᵢ。 -/
private def coord (i : Fin n) : ℝ := i.val

private def dense (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  1 + vecMulVec (fun _ => 1) (fun _ => 1) + vecMulVec coord coord

private def weights (k : Fin (n + 1)) (i : Fin n) : ℝ :=
  1 + if k = i.succ then 1 else 0

private lemma dense_entry (i j : Fin n) :
    dense n i j = (if i = j then 1 else 0) + 1 + coord i * coord j := by
  simp [dense, Matrix.one_apply, vecMulVec_apply]

private lemma dense_symm (n : ℕ) : (dense n).IsSymm := by
  unfold IsSymm
  ext i j
  simp only [transpose_apply, dense_entry, eq_comm (a := j) (b := i), mul_comm (coord j)]

private lemma dense_pd (n : ℕ) : (dense n).PosDef := by
  have ps (v : Fin n → ℝ) : (vecMulVec v v).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star v
  exact (PosDef.one.add_posSemidef (ps (fun _ => 1))).add_posSemidef (ps coord)

private lemma dense_pos (i j : Fin n) : 0 < dense n i j := by
  rw [dense_entry]
  unfold coord
  split <;> positivity

/- 第二差分消去常数和一次项。每一列只涉及至多三个相邻的坐标。 -/
private def back (j : Fin n) (r : ℕ) : Fin n := ⟨j.val - r, by omega⟩

private def diff (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    (if i = j then 1 else 0) +
      if 2 ≤ j.val then
        (if i = back j 2 then 1 else 0) - (if i = back j 1 then 2 else 0)
      else 0

private lemma diff_support {i j : Fin n} (h : diff n i j ≠ 0) :
    i.val ≤ j.val ∧ j.val ≤ i.val + 2 := by
  simp only [diff, Matrix.of_apply, Fin.ext_iff, back] at h
  split_ifs at h <;> first | norm_num at h; done | omega

private lemma diff_unit (n : ℕ) : IsUnit (diff n) := by
  have hu : (diff n).IsUpperTriangular := by
    intro i j h
    by_contra hn
    exact (not_lt_of_ge (diff_support hn).1) h
  have hd (i : Fin n) : diff n i i = 1 := by
    simp only [diff, Matrix.of_apply, Fin.ext_iff, back]
    split_ifs <;> first | norm_num; done | omega
  rw [isUnit_iff_isUnit_det, det_of_isUpperTriangular hu]
  simp [hd]

private lemma vec_diff (x : Fin n → ℝ) (j : Fin n) (hj : 2 ≤ j.val) :
    (x ᵥ* diff n) j = x j + (x (back j 2) - x (back j 1) * 2) := by
  simp [vecMul, dotProduct, diff, hj, mul_add, mul_sub, mul_ite,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]

private lemma diff_diag (d : Fin n → ℝ) :
    Banded 2 ((diff n)ᵀ * diagonal d * diff n) := by
  intro i j h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  rw [Matrix.mul_diagonal, transpose_apply]
  by_cases hi : diff n k i = 0
  · simp [hi]
  by_cases hj : diff n k j = 0
  · simp [hj]
  have := diff_support hi
  have := diff_support hj
  omega

private lemma dense_two (n : ℕ) : Attainable (dense n) weights 2 := by
  refine ⟨diff n, diff_unit n, band_of_upper (dense_symm n) _ _ ?_, fun k => diff_diag _⟩
  intro i j hij
  have hj : 2 ≤ j.val := by omega
  have h1 : ((fun _ => (1 : ℝ)) ᵥ* diff n) j = 0 := by
    rw [vec_diff _ j hj]
    norm_num
  have hc : (coord ᵥ* diff n) j = 0 := by
    rw [vec_diff _ j hj]
    simp only [coord, back, Nat.cast_sub hj, Nat.cast_sub (show 1 ≤ j.val by omega)]
    push_cast
    ring
  have hz := diff_diag (fun _ : Fin n => 1) i j (Or.inl hij)
  rw [diagonal_one] at hz
  simp only [dense, Matrix.mul_add, Matrix.add_mul, mul_vecMulVec, vecMulVec_mul,
    Matrix.add_apply, vecMulVec_apply, h1, hc, hz, mul_zero, add_zero]

/- 若所有对角矩阵都变成三对角，作差得到 Pᵀ Eᵢᵢ P 也是三对角。
   因此 P 每行的非零元至多出现在两个相邻位置。 -/
private lemma row_sparse (P : Matrix (Fin n) (Fin n) ℝ)
    (hD : ∀ k, Banded 1 (Pᵀ * diagonal (weights k) * P))
    (i a b : Fin n) (hab : a.val + 1 < b.val ∨ b.val + 1 < a.val) :
    P i a * P i b = 0 := by
  have he : diagonal (weights i.succ) - diagonal (@weights n 0) =
      diagonal (fun l : Fin n => if l = i then (1 : ℝ) else 0) := by
    ext k l
    by_cases h : k = l
    · subst l
      by_cases e : k = i <;> simp [weights, e, Ne.symm, eq_comm]
    · simp [h]
  have hz : (Pᵀ * (diagonal (weights i.succ) - diagonal (@weights n 0)) * P) a b = 0 := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, hD i.succ a b hab, hD 0 a b hab, sub_zero]
  rw [he, Matrix.mul_apply] at hz
  simpa [Matrix.mul_diagonal] using hz

private lemma sum_two {a b : Fin n} (hab : a ≠ b) (f : Fin n → ℝ)
    (hf : ∀ k, k ≠ a → k ≠ b → f k = 0) : ∑ k, f k = f a + f b := by
  calc
    _ = ∑ k ∈ ({a, b} : Finset (Fin n)), f k := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      exact hf k hk.1 hk.2
    _ = _ := by simp [hab]

/- 两行都支撑在 a,b 上时，PQ = I 迫使 Q 的第 a,b 行在其余位置为零。 -/
private lemma inverse_zeros (P Q : Matrix (Fin n) (Fin n) ℝ) {i j a b k : Fin n}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (hj : P j a ≠ 0)
    (hiQ : ∀ l, P i a * Q a l + P i b * Q b l = if i = l then 1 else 0)
    (hjQ : ∀ l, P j a * Q a l + P j b * Q b l = if j = l then 1 else 0) :
    Q a k = 0 ∧ Q b k = 0 := by
  have hii := hiQ i
  have hji := hjQ i
  have hik := hiQ k
  have hjk := hjQ k
  rw [if_pos rfl] at hii
  rw [if_neg hij.symm] at hji
  rw [if_neg hki.symm] at hik
  rw [if_neg hkj.symm] at hjk
  let Δ := P j a * P i b - P i a * P j b
  have hΔ : Δ ≠ 0 := by
    have e : Δ * Q b i = P j a := by
      unfold Δ
      linear_combination P j a * hii - P i a * hji
    intro h
    exact hj (by rw [← e, h, zero_mul])
  have hb : Q b k = 0 := by
    apply (mul_eq_zero.mp (show Δ * Q b k = 0 by
      unfold Δ
      linear_combination P j a * hik - P i a * hjk)).resolve_left hΔ
  rw [hb, mul_zero, add_zero] at hjk
  exact ⟨(mul_eq_zero.mp hjk).resolve_left hj, hb⟩

private lemma outside_pair (hn : 4 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    ∃ k l : Fin n, k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧ k ≠ l := by
  have h₂ : ({i, j} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    simp [hij]
    omega
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card h₂
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  have h₃ : ({k, i, j} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    simp [hk.1, hk.2, hij]
    omega
  obtain ⟨l, _, hl⟩ := Finset.exists_mem_notMem_of_card_lt_card h₃
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
  exact ⟨k, l, hk.1, hk.2, hl.2.1, hl.2.2, Ne.symm hl.1⟩

/- 行列指标互不相交的二阶子式等于两个非零差的乘积。 -/
private lemma dense_minor {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l)
    (hki : k ≠ i) (hkj : k ≠ j) (hli : l ≠ i) (hlj : l ≠ j) :
    dense n i k * dense n j l - dense n i l * dense n j k ≠ 0 := by
  have inj : Function.Injective (@coord n) := by
    intro a b h
    apply Fin.ext
    unfold coord at h
    exact_mod_cast h
  have e : dense n i k * dense n j l - dense n i l * dense n j k =
      (coord i - coord j) * (coord k - coord l) := by
    simp only [dense_entry, if_neg hki.symm, if_neg hkj.symm, if_neg hli.symm, if_neg hlj.symm]
    ring
  rw [e]
  exact mul_ne_zero (sub_ne_zero.mpr (inj.ne hij)) (sub_ne_zero.mpr (inj.ne hkl))

/- a 是第一列或最后一列，b 是它唯一的邻列。若第 a 列有两个非零元，
   用逆矩阵将三对角条件拉回原坐标，会迫使一个这样的二阶子式为零。 -/
private lemma endpoint_unique (hn : 4 ≤ n) (P Q : Matrix (Fin n) (Fin n) ℝ)
    (hpq : P * Q = 1) (hA : Banded 1 (Pᵀ * dense n * P))
    (hD : ∀ k, Banded 1 (Pᵀ * diagonal (weights k) * P))
    {a b : Fin n} (hab : a ≠ b)
    (hfar : ∀ t : Fin n, t ≠ a → t ≠ b → a.val + 1 < t.val ∨ t.val + 1 < a.val)
    {i j : Fin n} (hi : P i a ≠ 0) (hj : P j a ≠ 0) : i = j := by
  by_contra hij
  have row (r : Fin n) (hr : P r a ≠ 0) (s : Fin n) :
      P r a * Q a s + P r b * Q b s = if r = s then 1 else 0 := by
    rw [← Matrix.one_apply, ← hpq, Matrix.mul_apply]
    symm
    apply sum_two hab
    intro t hta htb
    have ht := (mul_eq_zero.mp (row_sparse P hD r a t (hfar t hta htb))).resolve_left hr
    rw [ht, zero_mul]
  have outside (s : Fin n) (hsi : s ≠ i) (hsj : s ≠ j) : Q a s = 0 ∧ Q b s = 0 :=
    inverse_zeros P Q hij hsi hsj hj (row i hi) (row j hj)
  have sparse (s : Fin n) (hsi : s ≠ i) (hsj : s ≠ j) : P s a = 0 := by
    by_contra hsa
    obtain ⟨ha, hb⟩ := outside s hsi hsj
    have e := row s hsa s
    rw [ha, hb, mul_zero, mul_zero, add_zero, if_pos rfl] at e
    exact zero_ne_one e
  have vanish (s : Fin n) (hsi : s ≠ i) (hsj : s ≠ j) :
      P i a * dense n i s + P j a * dense n j s = 0 := by
    obtain ⟨ha, hb⟩ := outside s hsi hsj
    have e : (Pᵀ * dense n * P * Q) a s = 0 := by
      rw [Matrix.mul_apply, sum_two hab]
      · rw [ha, hb, mul_zero, mul_zero, add_zero]
      · intro t hta htb
        rw [hA a t (hfar t hta htb), zero_mul]
    rw [Matrix.mul_assoc _ P Q, hpq, Matrix.mul_one, Matrix.mul_apply, sum_two hij] at e
    · exact e
    · intro t hti htj
      rw [transpose_apply, sparse t hti htj, zero_mul]
  obtain ⟨k, l, hki, hkj, hli, hlj, hkl⟩ := outside_pair hn hij
  apply mul_ne_zero hi (dense_minor hij hkl hki hkj hli hlj)
  linear_combination dense n j l * vanish k hki hkj - dense n j k * vanish l hli hlj

/- 首末两列各恰有一个非零元。由于 A 的每个元素都严格为正，
   变换后矩阵的右上角不可能为零。 -/
private lemma no_tridiagonal (hn : 4 ≤ n) : ¬ Attainable (dense n) weights 1 := by
  rintro ⟨P, hp, hA, hD⟩
  let Q := P⁻¹
  have hdet := (isUnit_iff_isUnit_det P).mp hp
  have hpq : P * Q = 1 := P.mul_nonsing_inv hdet
  have hqp : Q * P = 1 := P.nonsing_inv_mul hdet
  have col (a : Fin n) : ∃ i, P i a ≠ 0 := by
    by_contra! hz
    have e := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M a a) hqp
    simp [Matrix.mul_apply, hz] at e
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨n - 2, by omega⟩
  let z : Fin n := ⟨n - 1, by omega⟩
  have ha : a.val = 0 := rfl
  have hb : b.val = 1 := rfl
  have hc : c.val = n - 2 := rfl
  have hz : z.val = n - 1 := rfl
  obtain ⟨i, hi⟩ := col a
  obtain ⟨j, hj⟩ := col z
  have first (k : Fin n) (hk : k ≠ i) : P k a = 0 := by
    by_contra hka
    apply hk
    exact endpoint_unique hn P Q hpq hA hD (show a ≠ b by omega)
      (by intro t hta htb; omega) hka hi
  have last (k : Fin n) (hk : k ≠ j) : P k z = 0 := by
    by_contra hkz
    apply hk
    exact endpoint_unique hn P Q hpq hA hD (show z ≠ c by omega)
      (by intro t htz htc; omega) hkz hj
  have corner := hA a z (Or.inl (by omega))
  rw [Matrix.mul_apply, Finset.sum_eq_single j] at corner
  · rw [Matrix.mul_apply, Finset.sum_eq_single i] at corner
    · exact mul_ne_zero (mul_ne_zero hi (dense_pos i j).ne') hj corner
    · intro k _ hk
      rw [transpose_apply, first k hk, zero_mul]
    · simp
  · intro k _ hk
    rw [last k hk, mul_zero]
  · simp

private lemma sharp_example (hn : 4 ≤ n) :
    IsLeast {w | Attainable (dense n) weights w} 2 := by
  refine ⟨dense_two n, ?_⟩
  rintro w ⟨P, hP, hA, hD⟩
  by_contra hw
  apply no_tridiagonal hn
  exact ⟨P, hP, fun i j hij => hA i j (by omega),
    fun k i j hij => hD k i j (by omega)⟩

end
end OMA.S_mo_93337_c2

open OMA.S_mo_93337_c2

theorem OMA.solution : type_of% @OMA.S_mo_93337_c2.main := by
  refine ⟨fun _ _ A d hA => optimum A d hA, ?_⟩
  intro n hn
  refine ⟨dense n, weights, dense_symm n, dense_pd n, dense_pos, ?_, sharp_example hn⟩
  intro k i
  unfold weights
  split <;> norm_num
