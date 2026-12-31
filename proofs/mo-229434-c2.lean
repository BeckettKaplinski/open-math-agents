import OMAStatements.S_mo_229434_c2

open Matrix OMA.S_mo_229434_c2

namespace OMAProof229434

lemma dot_pos {W : Type*} [Fintype W] (v : W → ℝ) (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  have h1 : v i * v i ≤ v ⬝ᵥ v := by
    unfold dotProduct
    exact Finset.single_le_sum (f := fun k => v k * v k) (fun k _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  have h2 : 0 < v i * v i := mul_self_pos.2 hi
  exact h2.trans_le h1

lemma quad_eq {W : Type*} [Fintype W] (A : Matrix W W ℝ) (x : W → ℝ) :
    x ⬝ᵥ A *ᵥ x = ∑ i, ∑ j, x i * (A i j * x j) := by
  simp [dotProduct, Matrix.mulVec, Finset.mul_sum]

variable {W : Type} [Fintype W] [DecidableEq W] {M N : Matrix W W ℝ}

/-- 取正交特征基下的坐标，内积保持不变，矩阵作用变成逐坐标乘法。 -/
lemma coordinates (hM : M.IsHermitian) :
    ∃ T : Matrix W W ℝ,
      (∀ x y, (T *ᵥ x) ⬝ᵥ (T *ᵥ y) = x ⬝ᵥ y) ∧
      (∀ x i, (T *ᵥ (M *ᵥ x)) i = hM.eigenvalues i * (T *ᵥ x) i) := by
  let U : Matrix W W ℝ := hM.eigenvectorUnitary
  have hr : U * Uᵀ = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hl : Uᵀ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hd : M = U * diagonal hM.eigenvalues * Uᵀ := by
    conv_lhs => rw [hM.spectral_theorem]
    simp [Unitary.conjStarAlgAut_apply, U, star_eq_conjTranspose]
  refine ⟨Uᵀ, ?_, ?_⟩
  · intro x y
    calc
      _ = x ⬝ᵥ (U *ᵥ (Uᵀ *ᵥ y)) := by
        symm
        rw [dotProduct_mulVec, ← mulVec_transpose]
      _ = _ := by rw [mulVec_mulVec, hr, one_mulVec]
  · intro x i
    have he : Uᵀ * M = diagonal hM.eigenvalues * Uᵀ := by
      conv_lhs => rw [hd]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hl, Matrix.one_mul]
    rw [mulVec_mulVec, he, ← mulVec_mulVec, mulVec_diagonal]

lemma ray (hM : M.IsHermitian) (c : ℝ) (hc : ∀ j, hM.eigenvalues j ≤ c) (x : W → ℝ) :
    x ⬝ᵥ M *ᵥ x ≤ c * (x ⬝ᵥ x) := by
  obtain ⟨T, ht, hd⟩ := coordinates hM
  rw [← ht x (M *ᵥ x), ← ht x x]
  unfold dotProduct
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hd, mul_left_comm]
  exact mul_le_mul_of_nonneg_right (hc i) (mul_self_nonneg _)

lemma eigenvector (hM : M.IsHermitian) {μ : ℝ} (hμ : μ ∈ spectrum ℝ M) :
    ∃ x : W → ℝ, x ≠ 0 ∧ M *ᵥ x = μ • x := by
  rw [hM.spectrum_real_eq_range_eigenvalues] at hμ
  obtain ⟨i, rfl⟩ := hμ
  refine ⟨⇑(hM.eigenvectorBasis i), ?_, hM.mulVec_eigenvectorBasis i⟩
  intro h
  have h1 : ‖hM.eigenvectorBasis i‖ = 1 := hM.eigenvectorBasis.orthonormal.1 i
  have h2 : hM.eigenvectorBasis i = 0 := by
    ext k
    exact congrFun h k
  simp [h2] at h1

/-- 对特征向量逐项取绝对值，用 N 的 Rayleigh 上界控制 M 的任意特征值。 -/
lemma compare_abs (hM : M.IsHermitian) (hN : N.IsHermitian)
    (h0 : ∀ i j, 0 ≤ M i j) (hle : ∀ i j, M i j ≤ N i j)
    {c : ℝ} (hc : ∀ j, hN.eigenvalues j ≤ c) {μ : ℝ} (hμ : μ ∈ spectrum ℝ M) :
    |μ| ≤ c := by
  obtain ⟨x, hx, he⟩ := eigenvector hM hμ
  have hp := dot_pos x hx
  apply le_of_mul_le_mul_right _ hp
  let y : W → ℝ := fun i => |x i|
  have hy : y ⬝ᵥ y = x ⬝ᵥ x := by simp only [y, dotProduct, abs_mul_abs_self]
  calc
    |μ| * (x ⬝ᵥ x) = |x ⬝ᵥ M *ᵥ x| := by
      rw [he, dotProduct_smul, smul_eq_mul, abs_mul, abs_of_pos hp]
    _ ≤ y ⬝ᵥ N *ᵥ y := by
      rw [quad_eq, quad_eq]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (h0 i j)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hle i j)
        (abs_nonneg _)) (abs_nonneg _)
    _ ≤ c * (y ⬝ᵥ y) := ray hN c hc y
    _ = c * (x ⬝ᵥ x) := by rw [hy]

lemma top [Nonempty W] (hM : M.IsHermitian) (h0 : ∀ i j, 0 ≤ M i j) :
    IsGreatest (spectrum ℝ M) (radius M) := by
  obtain ⟨i, hi⟩ := Finite.exists_max hM.eigenvalues
  let c := hM.eigenvalues i
  have hmem : c ∈ spectrum ℝ M := hM.eigenvalues_mem_spectrum_real i
  have hb : ∀ μ ∈ spectrum ℝ M, |μ| ≤ c :=
    fun _ hμ => compare_abs hM hM h0 (fun _ _ => le_rfl) hi hμ
  have hc : 0 ≤ c := (abs_nonneg _).trans (hb c hmem)
  have hr : spectralRadius ℝ M = ‖c‖₊ := by
    unfold spectralRadius
    refine le_antisymm (iSup₂_le fun μ hμ => ?_) (le_iSup₂_of_le c hmem le_rfl)
    apply ENNReal.coe_le_coe.mpr
    apply NNReal.coe_le_coe.mp
    simpa only [coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg hc] using hb μ hμ
  have he : radius M = c := by
    simp [radius, hr, Real.norm_eq_abs, abs_of_nonneg hc]
  rw [he]
  exact ⟨hmem, fun μ hμ => (le_abs_self _).trans (hb μ hμ)⟩

/-- 在 N 的特征基上计算残差平方和。如果每个谱间距都大于 1，
非零特征向量的残差范数就会严格大于它本身的范数。 -/
lemma nearby (hM : M.IsHermitian) (hN : N.IsHermitian)
    (hc : ∀ x : W → ℝ, ((M - N) *ᵥ x) ⬝ᵥ ((M - N) *ᵥ x) ≤ x ⬝ᵥ x)
    (μ : ℝ) (hμ : μ ∈ spectrum ℝ M) : ∃ ν ∈ spectrum ℝ N, |μ - ν| ≤ 1 := by
  obtain ⟨x, hx, he⟩ := eigenvector hM hμ
  obtain ⟨T, ht, hd⟩ := coordinates hN
  let y := T *ᵥ x
  let z := T *ᵥ ((M - N) *ᵥ x)
  have hz : ∀ i, z i = (μ - hN.eigenvalues i) * y i := by
    intro i
    unfold z y
    rw [sub_mulVec, he, mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      hd, sub_mul]
  have hy : 0 < y ⬝ᵥ y := (ht x x).symm ▸ dot_pos x hx
  obtain ⟨k, hk⟩ : ∃ k, y k ≠ 0 := by
    by_contra! h
    simp [dotProduct, h] at hy
  have hzle : z ⬝ᵥ z ≤ y ⬝ᵥ y := by
    unfold z y
    rw [ht, ht]
    exact hc x
  by_contra! h
  have gap (i : W) : 1 < (μ - hN.eigenvalues i) * (μ - hN.eigenvalues i) := by
    have hg := h _ (hN.eigenvalues_mem_spectrum_real i)
    simpa only [one_mul, abs_mul_abs_self] using mul_self_lt_mul_self zero_le_one hg
  have eq (i : W) : z i * z i =
      ((μ - hN.eigenvalues i) * (μ - hN.eigenvalues i)) * (y i * y i) := by
    rw [hz, mul_mul_mul_comm]
  apply (not_lt_of_ge hzle)
  unfold dotProduct
  apply Finset.sum_lt_sum
  · intro i _
    rw [eq]
    exact le_mul_of_one_le_left (mul_self_nonneg _) (gap i).le
  · refine ⟨k, Finset.mem_univ _, ?_⟩
    rw [eq]
    exact lt_mul_of_one_lt_left (mul_self_pos.mpr hk) (gap k)

omit [DecidableEq W] in
/-- 每行、每列至多一个非零元素且其绝对值不超过 1 时，矩阵不增加欧氏范数。 -/
lemma contraction (E : Matrix W W ℝ) (hs : E.IsSymm)
    (hb : ∀ i j, |E i j| ≤ 1)
    (hrow : ∀ i j k, E i j ≠ 0 → E i k ≠ 0 → j = k) (x : W → ℝ) :
    (E *ᵥ x) ⬝ᵥ (E *ᵥ x) ≤ x ⬝ᵥ x := by
  have row (i : W) :
      (E *ᵥ x) i * (E *ᵥ x) i = ∑ j, (E i j * x j) * (E i j * x j) := by
    change (∑ j, E i j * x j) * (∑ j, E i j * x j) = _
    by_cases h : ∃ j, E i j ≠ 0
    · obtain ⟨j, hj⟩ := h
      have hz (k : W) (_ : k ∈ Finset.univ) (hk : k ≠ j) : E i k = 0 :=
        Classical.byContradiction fun h' => hk (hrow i k j h' hj)
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun k hk hn => by rw [hz k hk hn, zero_mul]),
        Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun k hk hn => by rw [hz k hk hn, zero_mul, zero_mul])]
    · push Not at h
      simp [h]
  unfold dotProduct
  simp_rw [row]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  by_cases h : ∃ i, E j i ≠ 0
  · obtain ⟨i, hi⟩ := h
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · have hij : E i j * E i j ≤ 1 := by
        simpa only [abs_mul_abs_self, one_mul] using
          mul_self_le_mul_self (abs_nonneg _) (hb i j)
      rw [mul_mul_mul_comm]
      exact mul_le_of_le_one_left (mul_self_nonneg _) hij
    · intro k _ hki
      have hz : E j k = 0 := Classical.byContradiction fun h' => hki (hrow j k i h' hi)
      rw [hs.apply j k, hz, zero_mul, zero_mul]
  · push Not at h
    have hz : ∀ i, E i j = 0 := fun i => (hs.apply j i).trans (h i)
    simpa [hz] using mul_self_nonneg (x j)

/-- 匹配上的同向增删。各行至多一个元素改变，由对称性各列也如此。 -/
lemma matching [Nonempty W] (hM : M.IsSymm) (hN : N.IsSymm)
    (hbin : ∀ i j, M i j = 0 ∨ M i j = 1) {e : ℝ}
    (hd : ∀ i j, N i j ≠ M i j → M i j = e ∧ N i j = 1 - e)
    (hm : ∀ i j k, N i j ≠ M i j → N i k ≠ M i k → j = k) :
    Perturbation M N e := by
  have hbin' (i j : W) : N i j = 0 ∨ N i j = 1 := by
    by_cases h : N i j = M i j
    · rw [h]
      exact hbin i j
    obtain ⟨h1, h2⟩ := hd i j h
    rw [h2, ← h1]
    rcases hbin i j with h0 | h0 <;> simp [h0]
  have h0 (i j : W) : 0 ≤ M i j := by rcases hbin i j with h | h <;> simp [h]
  have h1 (i j : W) : 0 ≤ N i j := by rcases hbin' i j with h | h <;> simp [h]
  have hH := isHermitian_iff_isSymm.mpr hM
  have hK := isHermitian_iff_isSymm.mpr hN
  have gM := top hH h0
  have gN := top hK h1
  have hc : ∀ x : W → ℝ, ((N - M) *ᵥ x) ⬝ᵥ ((N - M) *ᵥ x) ≤ x ⬝ᵥ x := by
    apply contraction (N - M) (hN.sub hM)
    · intro i j
      rcases hbin i j with ha | ha <;> rcases hbin' i j with hb | hb <;>
        norm_num [ha, hb]
    · simpa only [Matrix.sub_apply, sub_ne_zero] using hm
  have hc' : ∀ x : W → ℝ, ((M - N) *ᵥ x) ⬝ᵥ ((M - N) *ᵥ x) ≤ x ⬝ᵥ x := by
    intro x
    rw [← neg_sub N M, neg_mulVec, neg_dotProduct, dotProduct_neg, neg_neg]
    exact hc x
  have mn := nearby hH hK hc'
  have nm := nearby hK hH hc
  refine ⟨gM, gN, mn, nm, ?_, ?_⟩
  · intro he
    have hle (i j : W) : M i j ≤ N i j := by
      by_cases h : N i j = M i j
      · exact h.ge
      rw [(hd i j h).1, he]
      exact h1 _ _
    have hl := compare_abs hH hK h0 hle
      (fun i => gN.2 (hK.eigenvalues_mem_spectrum_real i)) gM.1
    obtain ⟨μ, hμ, hdist⟩ := nm _ gN.1
    exact ⟨sub_nonneg.mpr ((le_abs_self _).trans hl),
      (sub_le_sub_left (gM.2 hμ) _).trans (abs_le.mp hdist).2⟩
  · intro he
    have hle (i j : W) : N i j ≤ M i j := by
      by_cases h : N i j = M i j
      · exact h.le
      rw [(hd i j h).2, he, sub_self]
      exact h0 _ _
    have hl := compare_abs hK hH h1 hle
      (fun i => gM.2 (hH.eigenvalues_mem_spectrum_real i)) gN.1
    obtain ⟨ν, hν, hdist⟩ := mn _ gM.1
    exact ⟨sub_nonneg.mpr ((le_abs_self _).trans hl),
      (sub_le_sub_left (gN.2 hν) _).trans (abs_le.mp hdist).2⟩

/-- 从关联块转到二分图。上半部对应 B 的行，下半部对应 B 的列。 -/
lemma block [Nonempty W] (hbin : ∀ i j, M i j = 0 ∨ M i j = 1) {e : ℝ}
    (hd : ∀ i j, N i j ≠ M i j → M i j = e ∧ N i j = 1 - e)
    (hr : ∀ i j k, N i j ≠ M i j → N i k ≠ M i k → j = k)
    (hc : ∀ i j k, N j i ≠ M j i → N k i ≠ M k i → j = k) :
    Perturbation (bipAdj M) (bipAdj N) e := by
  have hs (B : Matrix W W ℝ) : (bipAdj B).IsSymm := by
    unfold IsSymm
    ext i j
    cases i <;> cases j <;> simp [bipAdj]
  apply matching (hs M) (hs N)
  · rintro (i | i) (j | j) <;> simp [bipAdj, hbin]
  · rintro (i | i) (j | j) <;> simp [bipAdj] <;> apply hd
  · rintro (i | i) (j | j) (k | k) <;> simp [bipAdj] <;> first | apply hr | apply hc

section
omit [Fintype W]

lemma toggle_symm (hM : M.IsSymm) (u v : W) : (toggleEdge M u v).IsSymm := by
  unfold IsSymm
  ext i j
  have h : ((j = u ∧ i = v) ∨ (j = v ∧ i = u)) ↔
      ((i = u ∧ j = v) ∨ (i = v ∧ j = u)) := by tauto
  simp only [transpose_apply, toggleEdge, of_apply, h, hM.apply i j]

lemma toggle_pos {u v i j : W} (h : toggleEdge M u v i j ≠ M i j) :
    (i = u ∧ j = v) ∨ (i = v ∧ j = u) := by
  by_contra hn
  exact h (if_neg hn)

lemma toggle_value (hM : M.IsSymm) (u v i j : W) (h : toggleEdge M u v i j ≠ M i j) :
    M i j = M u v ∧ toggleEdge M u v i j = 1 - M u v := by
  have hp := toggle_pos h
  have he : M i j = M u v := by
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact hM.apply _ _
  simp only [toggleEdge, of_apply, if_pos hp, he, and_self]

lemma toggle_row (M : Matrix W W ℝ) (u v i j k : W)
    (h : toggleEdge M u v i j ≠ M i j) (h' : toggleEdge M u v i k ≠ M i k) : j = k := by
  have hj := toggle_pos h
  have hk := toggle_pos h'
  grind

lemma entry_pos {u v i j : W} (h : toggleEntry M u v i j ≠ M i j) :
    i = u ∧ j = v := by
  by_contra hn
  exact h (if_neg hn)

end

end OMAProof229434

open OMAProof229434

theorem OMA.solution : type_of% @OMA.S_mo_229434_c2.main := by
  constructor
  · intro n B hs hb i j
    have : Nonempty (Fin n) := ⟨i⟩
    have hs' := toggle_symm hs i j
    refine ⟨block hb ?_ ?_ ?_, hs', block hb (toggle_value hs i j) (toggle_row B i j) ?_⟩
    · intro a b h
      obtain ⟨rfl, rfl⟩ := entry_pos h
      simp [toggleEntry]
    · intro a b c h h'
      exact (entry_pos h).2.trans (entry_pos h').2.symm
    · intro a b c h h'
      exact (entry_pos h).1.trans (entry_pos h').1.symm
    · intro a b c h h'
      rw [hs'.apply a b, hs.apply a b] at h
      rw [hs'.apply a c, hs.apply a c] at h'
      exact toggle_row B i j a b c h h'
  · intro W _ _ m part A hs hb hz u v huv
    have : Nonempty W := ⟨u⟩
    refine ⟨?_, matching hs (toggle_symm hs u v) hb (toggle_value hs u v) (toggle_row A u v)⟩
    intro a b hab
    have hn : ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact huv hab
      · exact huv hab.symm
    exact (if_neg hn).trans (hz a b hab)
