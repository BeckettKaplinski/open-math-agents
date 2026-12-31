import OMAStatements.S_mo_346962_c2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cca644da71e2998a953caab01ee8ecc875c8bd42/proofs/mo-346962-c2.lean
-- Apache-2.0. Retains the reverse implication, spectral basis and sum lemmas,
-- and adapts the proof of the corner obstruction from the linked source.
-- Modified by @scottypotty62-sketch with OpenAI Codex. Conjugation invariance
-- in part 1, a Jordan chain in part 2 and an integer construction in part 3.
-- Problem: https://mathoverflow.net/questions/346962

namespace OMA.P_mo_346962_c2
open Matrix Polynomial OMA.S_mo_346962_c2

lemma symm_of_eigen {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → (Fin n → ℝ)) (μ : Fin n → ℝ)
    (hv : LinearIndependent ℝ v) (h : ∀ i, T *ᵥ v i = μ i • v i) : ∃ P, Symmetrizes P T := by
  have hu : IsUnit (Matrix.of v)ᵀ.det := by
    rw [det_transpose, ← isUnit_iff_isUnit_det]
    exact linearIndependent_rows_iff_isUnit.mp hv
  refine ⟨(Matrix.of v)ᵀ, hu, ?_⟩
  have e : T * (Matrix.of v)ᵀ = (Matrix.of v)ᵀ * diagonal μ := by
    ext i j
    have := congrFun (h j) i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    rw [Matrix.mul_diagonal, mul_apply]
    simp only [transpose_apply, of_apply]
    rw [this, mul_comm]
  rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.one_mul]
  exact isSymm_diagonal μ

-- Conjugation and the diagonal embedding preserve minimal polynomials.
-- In the algebra of tuples, polynomial evaluation is pointwise.
lemma cond_of_symm {n : ℕ} (T P : Matrix (Fin n) (Fin n) ℝ) (h : Symmetrizes P T) :
    (minpoly ℝ T).Splits ∧ Squarefree (minpoly ℝ T) := by
  classical
  have H : (P⁻¹ * T * P).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact h.2
  let d := H.eigenvalues
  have e : minpoly ℝ T = minpoly ℝ d := by
    calc
      _ = minpoly ℝ (P⁻¹ * T * P) :=
        (minpoly.algEquiv_eq (MulSemiringAction.toAlgEquiv ℝ _
          (ConjAct.toConjAct (P.nonsingInvUnit h.1)⁻¹)) T).symm
      _ = minpoly ℝ (diagonal d) := by
        rw [H.spectral_theorem]
        exact minpoly.algEquiv_eq
          (Unitary.conjStarAlgAut ℝ _ H.eigenvectorUnitary).toAlgEquiv (diagonal d)
      _ = _ := minpoly.algHom_eq (diagonalAlgHom ℝ) diagonal_injective d
  rw [e]
  let q : ℝ[X] := ∏ x ∈ Finset.univ.image d, (X - C x)
  have hd : minpoly ℝ d ∣ q := by
    apply minpoly.dvd
    funext i
    unfold q
    rw [aeval_pi_apply₂, coe_aeval_eq_eval, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_image_of_mem d (Finset.mem_univ i)) (by simp)
  have hm : q.Monic := monic_prod_of_monic _ _ fun x _ => monic_X_sub_C x
  refine ⟨Splits.of_dvd (Splits.prod fun x _ => Splits.X_sub_C x) hm.ne_zero hd, ?_⟩
  refine Squarefree.squarefree_of_dvd hd ?_
  exact (separable_prod_X_sub_C_iff'.mpr (by intro x _ y _ h; exact h)).squarefree

lemma ker_le {V : Type*} [AddCommGroup V] [Module ℝ V] (f : Module.End ℝ V) (s : Finset ℝ) :
    LinearMap.ker (aeval f (∏ x ∈ s, (X - C x))) ≤ Submodule.span ℝ {v | ∃ μ : ℝ, f v = μ • v} := by
  classical
  induction s using Finset.induction_on with
  | empty => intro v hv; simp at hv; simp [hv]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hc : IsCoprime (X - C a) (∏ x ∈ s, (X - C x)) :=
      IsCoprime.prod_right fun x hx => isCoprime_X_sub_C_of_isUnit_sub (by
        have : a ≠ x := by rintro rfl; exact ha hx
        exact (sub_ne_zero.mpr this).isUnit)
    rw [← Polynomial.sup_ker_aeval_eq_ker_aeval_mul_of_coprime f hc]
    refine sup_le ?_ ih
    intro v hv
    apply Submodule.subset_span
    refine ⟨a, ?_⟩
    simpa [sub_eq_zero] using hv

lemma symm_of_cond {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ)
    (h : (minpoly ℝ T).Splits ∧ Squarefree (minpoly ℝ T)) : ∃ P, Symmetrizes P T := by
  classical
  obtain ⟨hs, hsq⟩ := h
  have hm : (minpoly ℝ T).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral T)
  have hnd : (minpoly ℝ T).roots.Nodup := nodup_roots (PerfectField.separable_iff_squarefree.mpr hsq)
  have hp : minpoly ℝ T = ∏ x ∈ (minpoly ℝ T).roots.toFinset, (X - C x) := by
    conv_lhs => rw [hs.eq_prod_roots_of_monic hm]
    rw [Finset.prod_multiset_map_count]
    refine Finset.prod_congr rfl fun x hx => ?_
    rw [Multiset.count_eq_one_of_mem hnd (Multiset.mem_toFinset.mp hx), pow_one]
  have hf : aeval (toLin' T) (minpoly ℝ T) = 0 := by
    have := Polynomial.aeval_algHom_apply (toLinAlgEquiv' (R := ℝ) (n := Fin n)).toAlgHom T (minpoly ℝ T)
    rw [minpoly.aeval, map_zero] at this
    exact this
  have hspan : ⊤ ≤ Submodule.span ℝ {v | ∃ μ : ℝ, toLin' T v = μ • v} := by
    have := ker_le (toLin' T) (minpoly ℝ T).roots.toFinset
    rw [← hp, hf, LinearMap.ker_zero] at this
    exact this
  let b := Module.Basis.ofSpan hspan
  have hb : ∀ i, ∃ μ : ℝ, toLin' T (b i) = μ • b i := fun i =>
    Module.Basis.ofSpan_subset hspan ⟨i, rfl⟩
  have : Fintype _ := FiniteDimensional.fintypeBasisIndex b
  have hc := Module.finrank_eq_card_basis b
  rw [Module.finrank_fin_fun] at hc
  let e := (Fintype.equivFinOfCardEq hc.symm).symm
  choose μ hμ using hb
  exact symm_of_eigen T (fun i => b (e i)) (fun i => μ (e i))
    (b.linearIndependent.comp _ e.injective) fun i => by simpa using hμ (e i)

/-- Orient the first band to the right and the second to the left. The
    outgoing weight exceeds the incoming count by one at each vertex.
    Dividing by the displacement makes the coordinate vector map to one. -/
lemma part2 (n : ℕ) (hn : 3 ≤ n) : ∃ T : Matrix (Fin n) (Fin n) ℝ,
    Pentadiagonal T ∧ PositiveProducts T ∧ ¬ ∃ P, Symmetrizes P T := by
  let f (i j : Fin n) : ℝ := if i.val + 1 = j.val ∨ j.val + 2 = i.val then 1 else 0
  have nf (i j) : 0 ≤ f i j := by unfold f; split <;> simp
  have pf (i) : 0 < ∑ j, f i j := by
    apply Finset.sum_pos' (fun j _ => nf i j)
    refine ⟨⟨if i.val + 1 < n then i.val + 1 else i.val - 2, by split <;> omega⟩,
      Finset.mem_univ _, ?_⟩
    unfold f
    rw [if_pos (by simp only; split <;> omega)]
    exact zero_lt_one
  let k (i) := (1 + ∑ j, f j i) / ∑ j, f i j
  have hk (i) : 0 < k i :=
    div_pos (add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun j _ => nf j i)) (pf i)
  let w (i : Fin n) := (i.val : ℝ)
  let B : Matrix (Fin n) (Fin n) ℝ := fun i j => (k i * f i j - f j i) / (w j - w i)
  let u : Fin n → ℝ := fun _ => 1
  let T := B - diagonal (B *ᵥ u)
  have off (i j : Fin n) (h : i ≠ j) : T i j = B i j := by simp [T, h]
  refine ⟨T, ?_, ?_, ?_⟩
  · intro i j h
    rw [off i j (by omega), off j i (by omega)]
    simp [B, f, show ¬ (i.val + 1 = j.val ∨ j.val + 2 = i.val) by omega,
      show ¬ (j.val + 1 = i.val ∨ i.val + 2 = j.val) by omega]
  · intro i j h l
    rw [off i j h.ne, off j i h.ne']
    have a : w i < w j := Nat.cast_lt.mpr h
    unfold B f
    by_cases e : i.val + 1 = j.val
    · rw [if_pos (by omega), if_neg (by omega)]
      simp only [mul_one, sub_zero, mul_zero, zero_sub]
      exact mul_pos (div_pos (hk _) (sub_pos.mpr a))
        (div_pos_of_neg_of_neg (neg_lt_zero.mpr one_pos) (sub_neg.mpr a))
    · rw [if_neg (by omega), if_pos (by omega)]
      simp only [mul_one, sub_zero, mul_zero, zero_sub]
      exact mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos (neg_lt_zero.mpr one_pos) (sub_pos.mpr a))
        (div_neg_of_pos_of_neg (hk _) (sub_neg.mpr a))
  · rintro ⟨P,hP,hs⟩
    have h0 : T *ᵥ u = 0 := by
      ext i
      rw [sub_mulVec, Pi.sub_apply, mulVec_diagonal]
      simp [u]
    have h1 : T *ᵥ w = u := by
      ext i
      rw [sub_mulVec, Pi.sub_apply, mulVec_diagonal]
      change (∑ j, B i j * w j) - (∑ j, B i j * 1) * w i = 1
      simp only [mul_one, Finset.sum_mul, ← Finset.sum_sub_distrib, ← mul_sub]
      have he (j) : B i j * (w j - w i) = k i * f i j - f j i := by
        by_cases h : j = i
        · subst j; simp [f]
        · exact div_mul_cancel₀ _ (sub_ne_zero.mpr (fun e => h (Fin.ext (Nat.cast_injective e))))
      simp only [he, Finset.sum_sub_distrib, ← Finset.mul_sum, k, div_mul_cancel₀ _ (pf i).ne',
        add_sub_cancel_right]
    have e (v) : (P⁻¹ * T * P) *ᵥ (P⁻¹ *ᵥ v) = P⁻¹ *ᵥ (T *ᵥ v) := by
      rw [mulVec_mulVec, Matrix.mul_assoc, mul_nonsing_inv _ hP, Matrix.mul_one, mulVec_mulVec]
    have g := dotProduct_transpose_mulVec (P⁻¹ * T * P) (P⁻¹ *ᵥ u) (P⁻¹ *ᵥ w)
    rw [hs, e, h1, e, h0, mulVec_zero, dotProduct_zero, dotProduct_self_eq_zero] at g
    have v := congrArg (P.mulVec) g
    rw [mulVec_mulVec, mul_nonsing_inv _ hP, one_mulVec, mulVec_zero] at v
    exact one_ne_zero (congrFun v ⟨0, by omega⟩)

noncomputable section

/-- Superdiagonal of the upper unit bidiagonal factor R. -/
def a (k : ℕ) : ℝ := if k < 2 then 2 else 1
def d (k : ℕ) : ℝ := if k = 0 then 1 else if k ≤ 2 then 5 else 2

private def r (i j : ℕ) : ℝ := (if i = j then 1 else 0) + (if i+1 = j then a i else 0)
def R (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun i j => r i.val j.val

/-- The adjacency matrix of the path. -/
def pathAdj (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun i j =>
  (if j.val+1 = i.val then 1 else 0) + (if i.val+1 = j.val then 1 else 0)

def T (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := pathAdj n * ((R n)ᵀ * R n)

private lemma pick (n m : ℕ) (f : ℕ → ℝ) :
    (∑ k : Fin n, if k.val = m then f k.val else 0) = if m < n then f m else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if k = m then f k else 0)]
  simp

private lemma prev {n : ℕ} (i : Fin n) (f : ℕ → ℝ) :
    (∑ k : Fin n, if k.val+1 = i.val then f k.val else 0) =
    if i.val = 0 then 0 else f (i.val-1) := by
  by_cases h : i.val = 0
  · simp [h]
  have e (k : ℕ) : k+1 = i.val ↔ k = i.val-1 := by omega
  simp only [e, pick, if_neg h, if_pos (show i.val-1 < n by omega)]

private def g (i j : ℕ) : ℝ :=
  if i = j then d i else if i+1 = j then a i else if j+1 = i then a j else 0

private lemma gram {n : ℕ} (i j : Fin n) :
    ((R n)ᵀ * R n) i j = g i.val j.val := by
  change (∑ k : Fin n, r k.val i.val * r k.val j.val) = _
  conv_lhs => arg 2; ext k; lhs; unfold r
  simp only [add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib]
  rw [pick n i.val (fun k => r k j.val), prev i (fun k => a k * r k j.val), if_pos i.isLt]
  by_cases e : i.val = j.val
  · unfold g r d a
    split_ifs <;> first | omega | norm_num
  · unfold g r
    rw [if_neg e, if_neg e]
    split_ifs <;> first | omega | simp_all only [zero_add, add_zero, mul_zero, mul_one]

private lemma pathGram {n : ℕ} (i j : Fin n) :
    T n i j =
    (if i.val = 0 then 0 else g (i.val-1) j.val) +
    (if i.val + 1 < n then g (i.val+1) j.val else 0) := by
  rw [T, Matrix.mul_apply]
  simp only [pathAdj, gram, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib]
  rw [prev i (fun k => g k j.val)]
  simp_rw [@eq_comm _ (i.val+1)]
  rw [pick n (i.val+1) (fun k => g k j.val)]

lemma T_far {n : ℕ} (i j : Fin n) (h : i.val + 2 < j.val) :
    T n i j = 0 ∧ T n j i = 0 := by
  rw [pathGram, pathGram]
  unfold g
  constructor <;> split_ifs <;> first | omega | simp

lemma T_one {n : ℕ} (i j : Fin n) (h : i.val + 1 = j.val) :
    T n i j = d j.val ∧ T n j i = d i.val := by
  rw [pathGram, pathGram, h, show j.val-1 = i.val by omega]
  unfold g
  constructor <;> split_ifs <;> first | omega | simp

lemma T_two {n : ℕ} (i j : Fin n) (h : i.val + 2 = j.val) :
    T n i j = a (i.val + 1) ∧ T n j i = a i.val := by
  rw [pathGram, pathGram, show j.val-1 = i.val+1 by omega]
  unfold g
  constructor <;> split_ifs <;> first | omega | simp

lemma T_diag {n : ℕ} (i : Fin n) :
    T n i i = (if i.val = 0 then 0 else a (i.val - 1)) + (if i.val + 1 < n then a i.val else 0) := by
  rw [pathGram]
  unfold g
  split_ifs <;> first | omega | rfl

lemma T_symm (n : ℕ) : ∃ P, Symmetrizes P (T n) := by
  have up : (R n).IsUpperTriangular := by
    intro i j h
    change j < i at h
    simp [R, r, show i.val ≠ j.val by omega, show i.val+1 ≠ j.val by omega]
  have hu : IsUnit (R n).det := by
    rw [det_of_isUpperTriangular up]
    simp [R,r]
  have hb : (pathAdj n)ᵀ = pathAdj n := by
    ext i j
    exact add_comm _ _
  refine ⟨(R n)⁻¹, isUnit_nonsing_inv_det _ hu, ?_⟩
  rw [nonsing_inv_nonsing_inv _ hu,T]
  simp only [Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]
  unfold Matrix.IsSymm
  rw [transpose_mul, transpose_mul, hb, transpose_transpose, Matrix.mul_assoc]

end

lemma sum3 {n : ℕ} (f : Fin n → ℝ) (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : ∀ k, k ≠ a → k ≠ b → k ≠ c → f k = 0) : ∑ k, f k = f a + f b + f c := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ {a, b, c})]
  · rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton, add_assoc]
  · intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact h k hk.1 hk.2.1 hk.2.2

lemma sum4 {n : ℕ} (f : Fin n → ℝ) (a b c d : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (had : a ≠ d) (hbd : b ≠ d) (hcd : c ≠ d)
    (h : ∀ k, k ≠ a → k ≠ b → k ≠ c → k ≠ d → f k = 0) : ∑ k, f k = f a + f b + f c + f d := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ {a, b, c, d})]
  · rw [Finset.sum_insert (by simp [hab, hac, had]), Finset.sum_insert (by simp [hbc, hbd]),
      Finset.sum_insert (by simp [hcd]), Finset.sum_singleton]
    ring
  · intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact h k hk.1 hk.2.1 hk.2.2.1 hk.2.2.2

lemma part3 (n : ℕ) (hn : 3 ≤ n) : ∃ T : Matrix (Fin n) (Fin n) ℝ,
      Pentadiagonal T ∧ PositiveProducts T ∧ (∃ P, Symmetrizes P T) ∧
        ¬ ∃ P, LowerBidiagonal P ∧ Symmetrizes P T := by
  refine ⟨T n, ?_, ?_, T_symm n, ?_⟩
  · exact fun i j h => T_far i j h
  · intro i j h l
    rcases (show i.val + 1 = j.val ∨ i.val + 2 = j.val by omega) with hi | hi
    · rw [(T_one i j hi).1, (T_one i j hi).2]
      unfold d
      split_ifs <;> norm_num
    · rw [(T_two i j hi).1, (T_two i j hi).2]
      unfold a
      split_ifs <;> norm_num
  rintro ⟨P, hP, hu, hs⟩
  set S := P * Pᵀ with hS
  have hSs : ∀ i j, S i j = S j i := by
    intro i j; simp only [hS, mul_apply, transpose_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hS0 : ∀ i j : Fin n, (i : ℕ) + 2 ≤ j → S i j = 0 := by
    intro i j hij
    simp only [hS, mul_apply, transpose_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : (i : ℕ) = k ∨ (i : ℕ) = k + 1
    · rw [hP j k (by omega) (by omega), mul_zero]
    · rw [hP i k (by omega) (by omega), zero_mul]
  have hS0' : ∀ i j : Fin n, (j : ℕ) + 2 ≤ i → S i j = 0 := fun i j h => by rw [hSs, hS0 j i h]
  have hpos : ∀ i, 0 < S i i := by
    intro i
    simp only [hS, mul_apply, transpose_apply]
    have h0 : 0 ≤ ∑ k, P i k * P i k := Finset.sum_nonneg fun k _ => mul_self_nonneg _
    refine lt_of_le_of_ne h0 fun h => ?_
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (P i k))).mp h.symm
    refine hu.ne_zero (det_eq_zero_of_row_eq_zero i fun k => ?_)
    simpa using this k (Finset.mem_univ k)
  have hTS : ∀ i j, (T n * S) i j = (T n * S) j i := by
    have e1 : T n * S = P * (P⁻¹ * T n * P) * Pᵀ := by
      calc T n * S = (P * P⁻¹) * T n * (P * Pᵀ) := by rw [mul_nonsing_inv _ hu, Matrix.one_mul]
        _ = _ := by simp only [Matrix.mul_assoc]
    have e2 : (T n * S)ᵀ = T n * S := by
      rw [e1, transpose_mul, transpose_mul, transpose_transpose, hs.eq, ← Matrix.mul_assoc]
    intro i j
    exact congrFun (congrFun e2 j) i
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  have ab : a ≠ b := by simp [a, b]
  have ac : a ≠ c := by simp [a, c]
  have bc : b ≠ c := by simp [b, c]
  have ge3 : ∀ k : Fin n, k ≠ a → k ≠ b → k ≠ c → 3 ≤ (k : ℕ) := by
    intro k h1 h2 h3
    have h1 : (k : ℕ) ≠ 0 := fun h => h1 (Fin.ext h)
    have h2 : (k : ℕ) ≠ 1 := fun h => h2 (Fin.ext h)
    have h3 : (k : ℕ) ≠ 2 := fun h => h3 (Fin.ext h)
    omega
  have T00 : T n a a = 2 := by rw [T_diag]; norm_num [a, OMA.P_mo_346962_c2.a, show 1 < n by omega]
  have T11 : T n b b = 4 := by rw [T_diag]; norm_num [b, OMA.P_mo_346962_c2.a, show 2 < n by omega]
  have T22 : T n c c = 2 + (if 3 < n then 1 else 0) := by
    rw [T_diag]; norm_num [c, OMA.P_mo_346962_c2.a]
  obtain ⟨T01,T10⟩ := T_one a b rfl
  obtain ⟨T02,T20⟩ := T_two a c rfl
  obtain ⟨T12,T21⟩ := T_one b c rfl
  change T n a b = 5 at T01
  change T n b a = 1 at T10
  change T n a c = 2 at T02
  change T n c a = 2 at T20
  change T n b c = 5 at T12
  change T n c b = 5 at T21
  have Sac : S a c = 0 := hS0 _ _ (by simp [a, c])
  have Sca : S c a = 0 := hS0' _ _ (by simp [a, c])
  -- The zeroth row gives the (0,1), (0,2) and (0,3) relations.
  have first (i : Fin n) :
      2 * S a i + 5 * S b i + 2 * S c i = T n i a * S a a + T n i b * S a b := by
    have e := hTS a i
    rw [mul_apply, mul_apply,
      sum3 _ a b c ab ac bc (fun k h1 h2 h3 => by
        rw [(T_far a k (ge3 k h1 h2 h3)).1, zero_mul]),
      sum3 _ a b c ab ac bc (fun k h1 h2 h3 => by
        rw [hS0' k a (by have := ge3 k h1 h2 h3; simp [a]; omega), mul_zero]),
      T00, T01, T02, Sca, mul_zero, add_zero, hSs b a] at e
    exact e
  have q01 := first b
  have q02 := first c
  rw [T10, T11, hSs c b] at q01
  rw [Sac, T20, T21] at q02
  have q12 := hTS b c
  rw [mul_apply, mul_apply, sum3 (fun k => T n c k * S k b) a b c ab ac bc (fun k h1 h2 h3 => by
        show T n c k * S k b = 0
        rw [hS0' k b (by have := ge3 k h1 h2 h3; simp [b]; omega), mul_zero]),
      T20, T21, T22, hSs c b] at q12
  have hp := hpos a
  have hz := hpos c
  -- A fourth row contributes only when n > 3. In either case the equations
  -- contradict positivity of the first and third diagonal entries of S.
  by_cases h4 : 3 < n
  · let d : Fin n := ⟨3, h4⟩
    have ad : a ≠ d := by simp [a, d]
    have bd : b ≠ d := by simp [b, d]
    have cd : c ≠ d := by simp [c, d]
    have q03 := first d
    obtain ⟨T13,T31⟩ := T_two b d rfl
    change T n b d = 1 at T13
    change T n d b = 2 at T31
    rw [hS0 a d (by simp [a, d]), hS0 b d (by simp [b, d]), (T_far a d (by simp [a,d])).2,
      T31] at q03
    rw [sum4 _ a b c d ab ac bc ad bd cd (fun k h1 h2 h3 h5 => by
      have := ge3 k h1 h2 h3
      have h5 : (k : ℕ) ≠ 3 := fun h => h5 (Fin.ext h)
      rw [hS0' k c (by simp [c]; omega), mul_zero]), T10, T11, T12, T13, Sac, hSs d c, if_pos h4] at q12
    linarith only [q01,q02,q03,q12,hp,hz]
  · rw [sum3 _ a b c ab ac bc (fun k h1 h2 h3 => by have := ge3 k h1 h2 h3; omega),
      T10, T11, T12, Sac, if_neg h4] at q12
    linarith only [q01,q02,q12,hp,hz]

end OMA.P_mo_346962_c2

theorem OMA.solution : type_of% @OMA.S_mo_346962_c2.main := by
  exact ⟨fun n T _ => ⟨fun ⟨P, h⟩ => OMA.P_mo_346962_c2.cond_of_symm T P h,
    OMA.P_mo_346962_c2.symm_of_cond T⟩, OMA.P_mo_346962_c2.part2, OMA.P_mo_346962_c2.part3⟩
