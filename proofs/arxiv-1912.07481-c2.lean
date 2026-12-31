import OMAStatements.S_arxiv_1912_07481_c2

/-!
Self-contained proof of `OMA.S_arxiv_1912_07481_c2.main`:
* Part 1: zero-chain property of `A²`, quadratic root `q α`, unique solution of `(A² + α I) y = e₁`,
  and geometric approximation error `‖ŷ - y*‖ ≤ q^(n+1)/(α(1-q))`.
* Part 2: symmetry and `‖A‖₂ ≤ 2`, proximal saddle-point characterization, Theorem 3.1
  (`q^(2⌈k/2⌉)` for all `k` and `q ∈ (0,1)`, and `q^k` whenever `Even k ∨ 1/2 ≤ q`), and
  explicit logarithmic complexity bounds (`remark:complexity-proximal`).
* Part 3: Householder orthogonal extension (`lemma:yyx`) and adversary rotation lower bound
  for general deterministic proximal algorithms (`theorem:gen-prox`).
* Part 4: exact quartic root estimation via `t = u(u-1)` and IVT (`lemma:root-estimation`),
  explicit inverse `A⁻¹`, approximate solution error bound (`lemma:apxsolu-pure`),
  Theorem 4.1 (`thm:pure`), and Remark 4.1 (`remark:complexity-pure`).
-/

namespace Arxiv191207481Proof

open Matrix Finset
open OMA.S_arxiv_1912_07481_c2

/-! ### Basic properties of `normSq`, `eucNorm`, and `A` -/

lemma normSq_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ normSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma eucNorm_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ eucNorm v :=
  Real.sqrt_nonneg _

lemma eucNorm_sq {n : ℕ} (v : Fin n → ℝ) : eucNorm v ^ 2 = normSq v :=
  Real.sq_sqrt (normSq_nonneg v)

lemma normSq_eq_dot {n : ℕ} (v : Fin n → ℝ) : normSq v = dotProduct v v := by
  simp [normSq, dotProduct, sq]

lemma dot_le_eucNorm_mul {n : ℕ} (u v : Fin n → ℝ) :
    dotProduct u v ≤ eucNorm u * eucNorm v := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) u v
  have hsq : (dotProduct u v) ^ 2 ≤ (eucNorm u * eucNorm v) ^ 2 := by
    rw [mul_pow, eucNorm_sq, eucNorm_sq]
    simpa [dotProduct, normSq] using hcs
  nlinarith [mul_nonneg (eucNorm_nonneg u) (eucNorm_nonneg v)]

lemma eucNorm_add_le {n : ℕ} (u v : Fin n → ℝ) : eucNorm (u + v) ≤ eucNorm u + eucNorm v := by
  have hsq : eucNorm (u + v) ^ 2 ≤ (eucNorm u + eucNorm v) ^ 2 := by
    rw [eucNorm_sq]
    have hexp : normSq (u + v) = normSq u + 2 * dotProduct u v + normSq v := by
      simp only [normSq, Pi.add_apply, dotProduct]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hexp]
    have hcs := dot_le_eucNorm_mul u v
    have hu := eucNorm_sq u
    have hv := eucNorm_sq v
    nlinarith
  nlinarith [eucNorm_nonneg (u + v), eucNorm_nonneg u, eucNorm_nonneg v]

lemma eucNorm_sub_ge {n : ℕ} (u v : Fin n → ℝ) : eucNorm u - eucNorm v ≤ eucNorm (u - v) := by
  have h := eucNorm_add_le (u - v) v
  rw [sub_add_cancel] at h; linarith

lemma normSq_orth_mul {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1) (v : Fin n → ℝ) :
    normSq (U *ᵥ v) = normSq v := by
  rw [normSq_eq_dot, normSq_eq_dot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]

lemma mul_transpose_of_orth {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1) :
    U * Uᵀ = 1 := by
  have hlin : Function.LeftInverse (Matrix.mulVecLin Uᵀ) (Matrix.mulVecLin U) := fun v => by
    change Uᵀ *ᵥ (U *ᵥ v) = v; rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  have hsurj : Function.Surjective (Matrix.mulVecLin U) :=
    (LinearMap.injective_iff_surjective (f := Matrix.mulVecLin U)).mp hlin.injective
  have hvec : ∀ w : Fin n → ℝ, (U * Uᵀ) *ᵥ w = w := fun w => by
    obtain ⟨v, hv⟩ := hsurj w
    rw [show w = U *ᵥ v from hv.symm, Matrix.mulVec_mulVec, Matrix.mul_assoc, hU, Matrix.mul_one]
  ext i j
  have h := congrFun (hvec (Pi.single j 1)) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply] using h

lemma normSq_orth_transpose_mul {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1)
    (v : Fin n → ℝ) : normSq (Uᵀ *ᵥ v) = normSq v := by
  have hU' : (Uᵀ)ᵀ * Uᵀ = 1 := by rw [Matrix.transpose_transpose]; exact mul_transpose_of_orth hU
  exact normSq_orth_mul hU' v

lemma A_isSymm (n : ℕ) : (A n)ᵀ = A n := by
  ext i j
  simp only [Matrix.transpose_apply, A]
  split_ifs <;> try rfl
  all_goals omega

lemma A_mulVec_apply {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    (A n *ᵥ v) i =
      v ⟨n - 1 - i.val, by omega⟩ -
      (if h : 0 < i.val then v ⟨n - i.val, by omega⟩ else 0) := by
  simp only [Matrix.mulVec, dotProduct, A]
  have h1_mem : (⟨n - 1 - i.val, by omega⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
  by_cases hi : 0 < i.val
  · rw [dif_pos hi]
    let j1 : Fin n := ⟨n - 1 - i.val, by omega⟩
    let j2 : Fin n := ⟨n - i.val, by omega⟩
    have hjne : j1 ≠ j2 := by intro h; have := congrArg Fin.val h; dsimp [j1, j2] at this; omega
    have hsum : (∑ j : Fin n, (if i.val + j.val + 1 = n then (1 : ℝ)
        else if i.val + j.val = n then -1 else 0) * v j) =
        ∑ j ∈ ({j1, j2} : Finset (Fin n)), (if i.val + j.val + 1 = n then (1 : ℝ)
          else if i.val + j.val = n then -1 else 0) * v j := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have hne1 : i.val + j.val + 1 ≠ n := by
        intro h; apply hj.1; ext; dsimp [j1]; omega
      have hne2 : i.val + j.val ≠ n := by
        intro h; apply hj.2; ext; dsimp [j2]; omega
      rw [if_neg hne1, if_neg hne2, zero_mul]
    rw [hsum, Finset.sum_pair hjne]
    have c1 : i.val + j1.val + 1 = n := by dsimp [j1]; omega
    have c2a : i.val + j2.val + 1 ≠ n := by dsimp [j2]; omega
    have c2b : i.val + j2.val = n := by dsimp [j2]; omega
    rw [if_pos c1, if_neg c2a, if_pos c2b]; ring
  · rw [dif_neg hi, sub_zero]
    let j1 : Fin n := ⟨n - 1 - i.val, by omega⟩
    rw [Finset.sum_eq_single j1]
    · have c1 : i.val + j1.val + 1 = n := by dsimp [j1]; omega
      rw [if_pos c1, one_mul]
    · intro j _ hj
      have hne1 : i.val + j.val + 1 ≠ n := by intro h; apply hj; ext; dsimp [j1]; omega
      have hne2 : i.val + j.val ≠ n := by omega
      rw [if_neg hne1, if_neg hne2, zero_mul]
    · simp

lemma A_norm_le_two {n : ℕ} (v : Fin n → ℝ) : eucNorm (A n *ᵥ v) ≤ 2 * eucNorm v := by
  have hsq : normSq (A n *ᵥ v) ≤ 4 * normSq v := by
    simp only [normSq]
    have hpt : ∀ i : Fin n, ((A n *ᵥ v) i) ^ 2 ≤
        2 * v ⟨n - 1 - i.val, by omega⟩ ^ 2 +
        2 * (if h : 0 < i.val then v ⟨n - i.val, by omega⟩ ^ 2 else 0) := fun i => by
      rw [A_mulVec_apply]
      by_cases hi : 0 < i.val
      · rw [dif_pos hi, dif_pos hi]
        nlinarith [sq_nonneg (v ⟨n - 1 - i.val, by omega⟩ + v ⟨n - i.val, by omega⟩)]
      · rw [dif_neg hi, dif_neg hi]; nlinarith [sq_nonneg (v ⟨n - 1 - i.val, by omega⟩)]
    calc ∑ i : Fin n, ((A n *ᵥ v) i) ^ 2
        ≤ ∑ i : Fin n, (2 * v ⟨n - 1 - i.val, by omega⟩ ^ 2 +
            2 * (if h : 0 < i.val then v ⟨n - i.val, by omega⟩ ^ 2 else 0)) :=
          Finset.sum_le_sum fun i _ => hpt i
      _ = 2 * ∑ i : Fin n, v ⟨n - 1 - i.val, by omega⟩ ^ 2 +
          2 * ∑ i : Fin n, (if h : 0 < i.val then v ⟨n - i.val, by omega⟩ ^ 2 else 0) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * ∑ j : Fin n, v j ^ 2 + 2 * ∑ j : Fin n, v j ^ 2 := by
          have hs1 : ∑ i : Fin n, v ⟨n - 1 - i.val, by omega⟩ ^ 2 = ∑ j : Fin n, v j ^ 2 := by
            have heq : (fun i : Fin n => v ⟨n - 1 - i.val, by omega⟩ ^ 2) =
                fun i => v (Fin.revPerm i) ^ 2 := by
              funext i; congr 2; ext; simp [Fin.revPerm, Fin.val_rev]; omega
            rw [heq]; exact Equiv.sum_comp Fin.revPerm (fun j => v j ^ 2)
          have hs2 : ∑ i : Fin n, (if h : 0 < i.val then v ⟨n - i.val, by omega⟩ ^ 2 else 0) ≤
              ∑ j : Fin n, v j ^ 2 := by
            let f : Fin n → Fin n := fun i =>
              if h : 0 < i.val then ⟨n - i.val, by have := i.isLt; omega⟩ else i
            have hinj : ∀ i1 i2 : Fin n, 0 < i1.val → 0 < i2.val → f i1 = f i2 → i1 = i2 := by
              intro i1 i2 h1 h2 heq
              have hv := congrArg Fin.val heq
              dsimp [f] at hv; rw [dif_pos h1, dif_pos h2] at hv; dsimp at hv
              exact Fin.ext (by have := i1.isLt; have := i2.isLt; omega)
            have hfilter : ∑ i : Fin n, (if h : 0 < i.val then v ⟨n - i.val, by omega⟩ ^ 2 else 0) =
                ∑ i ∈ Finset.univ.filter (fun i : Fin n => 0 < i.val), v (f i) ^ 2 := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases h : 0 < i.val
              · simp [f, h]
              · simp [h]
            rw [hfilter]
            calc ∑ i ∈ Finset.univ.filter (fun i : Fin n => 0 < i.val), v (f i) ^ 2
                = ∑ j ∈ (Finset.univ.filter (fun i : Fin n => 0 < i.val)).image f, v j ^ 2 := by
                  rw [Finset.sum_image]
                  intro i1 hi1 i2 hi2 heq
                  exact hinj i1 i2 (Finset.mem_filter.mp hi1).2 (Finset.mem_filter.mp hi2).2 heq
              _ ≤ ∑ j : Fin n, v j ^ 2 :=
                  Finset.sum_le_univ_sum_of_nonneg fun j => sq_nonneg _
          linarith
      _ = 4 * ∑ j : Fin n, v j ^ 2 := by ring
  have hsq' : eucNorm (A n *ᵥ v) ^ 2 ≤ (2 * eucNorm v) ^ 2 := by
    rw [eucNorm_sq, mul_pow, eucNorm_sq]; linarith
  nlinarith [eucNorm_nonneg (A n *ᵥ v), eucNorm_nonneg v]

lemma A2_mulVec_apply {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    ((A n ^ 2) *ᵥ v) i =
      (if i.val = 0 then v i else 2 * v i) -
      (if h : 0 < i.val then v ⟨i.val - 1, by omega⟩ else 0) -
      (if h : i.val + 1 < n then v ⟨i.val + 1, h⟩ else 0) := by
  rw [sq, ← Matrix.mulVec_mulVec, A_mulVec_apply]
  rw [A_mulVec_apply]
  by_cases h0 : i.val = 0
  · rw [if_pos h0, dif_neg (by omega : ¬0 < i.val), dif_neg (by omega : ¬0 < i.val), sub_zero, sub_zero]
    have hv_hi : (⟨n - 1 - (n - 1 - i.val), by have := i.isLt; omega⟩ : Fin n) = i :=
      Fin.ext (by dsimp; have := i.isLt; omega)
    by_cases h1 : i.val + 1 < n
    · rw [dif_pos (by have := i.isLt; omega : 0 < n - 1 - i.val), dif_pos h1, hv_hi]
      have hidx : (⟨n - (n - 1 - i.val), by have := i.isLt; omega⟩ : Fin n) = ⟨i.val + 1, h1⟩ :=
        Fin.ext (by dsimp; have := i.isLt; omega)
      rw [hidx]
    · rw [dif_neg (by have := i.isLt; omega : ¬0 < n - 1 - i.val), dif_neg h1, hv_hi, sub_zero]
  · rw [if_neg h0, dif_pos (by omega : 0 < i.val), dif_pos (by omega : 0 < i.val)]
    have hv1 : (⟨n - 1 - (n - 1 - i.val), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
    have hv2 : (⟨n - 1 - (n - i.val), by omega⟩ : Fin n) = ⟨i.val - 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hv3 : (⟨n - (n - i.val), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
    rw [A_mulVec_apply, dif_pos (by have := i.isLt; omega : 0 < n - i.val), hv1, hv2, hv3]
    by_cases h1 : i.val + 1 < n
    · rw [dif_pos (by have := i.isLt; omega : 0 < n - 1 - i.val), dif_pos h1]
      have hidx : (⟨n - (n - 1 - i.val), by omega⟩ : Fin n) = ⟨i.val + 1, h1⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx]; ring
    · rw [dif_neg (by have := i.isLt; omega : ¬0 < n - 1 - i.val), dif_neg h1]; ring

lemma A2_isSymm (n : ℕ) : (A n ^ 2)ᵀ = A n ^ 2 := by
  rw [sq, Matrix.transpose_mul, A_isSymm]

lemma A4_isSymm (n : ℕ) : (A n ^ 4)ᵀ = A n ^ 4 := by
  rw [show A n ^ 4 = A n ^ 2 * A n ^ 2 by rw [← pow_add], Matrix.transpose_mul, A2_isSymm]

lemma A2_posSemidef_quad {n : ℕ} (v : Fin n → ℝ) : 0 ≤ dotProduct v ((A n ^ 2) *ᵥ v) := by
  rw [sq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    A_isSymm, ← normSq_eq_dot]
  exact normSq_nonneg _

lemma A4_posSemidef_quad {n : ℕ} (v : Fin n → ℝ) : 0 ≤ dotProduct v ((A n ^ 4) *ᵥ v) := by
  rw [show A n ^ 4 = A n ^ 2 * A n ^ 2 by rw [← pow_add], ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, A2_isSymm, ← normSq_eq_dot]
  exact normSq_nonneg _

lemma A_mul_Ainv {n : ℕ} :
    A n * (Matrix.of fun i j : Fin n => if i.val + j.val ≤ n - 1 then (1 : ℝ) else 0) = 1 := by
  ext i j
  change (A n *ᵥ fun k => if k.val + j.val ≤ n - 1 then (1 : ℝ) else 0) i = (1 : Matrix (Fin n) (Fin n) ℝ) i j
  rw [A_mulVec_apply, Matrix.one_apply]
  by_cases hi : 0 < i.val
  · rw [dif_pos hi]
    by_cases heq : i = j
    · subst heq; rw [if_pos rfl, if_pos (by dsimp; omega), if_neg (by dsimp; omega)]; ring
    · rw [if_neg heq]
      have hne : i.val ≠ j.val := fun h => heq (Fin.ext h)
      by_cases hlt : j.val < i.val
      · rw [if_pos (by dsimp; omega), if_pos (by dsimp; omega)]; ring
      · rw [if_neg (by dsimp; omega), if_neg (by dsimp; omega)]; ring
  · rw [dif_neg hi, sub_zero]
    by_cases heq : i = j
    · subst heq; rw [if_pos rfl, if_pos (by dsimp; omega)]
    · rw [if_neg heq]; have hne : i.val ≠ j.val := fun h => heq (Fin.ext h)
      rw [if_neg (by dsimp; omega)]

lemma A_zero_chain {n k : ℕ} (v : Fin n → ℝ) (hk1 : 1 ≤ k) (_hkn : k + 1 ≤ n)
    (hv : ∀ i : Fin n, k ≤ i.val → v i = 0) :
    ∀ i : Fin n, k + 1 ≤ i.val → ((A n ^ 2) *ᵥ v) i = 0 := fun i hi => by
  rw [A2_mulVec_apply, if_neg (by omega), hv i (by omega), mul_zero,
    dif_pos (by omega), hv ⟨i.val - 1, by omega⟩ (by dsimp; omega)]
  by_cases h1 : i.val + 1 < n
  · rw [dif_pos h1, hv ⟨i.val + 1, h1⟩ (by dsimp; omega)]; ring
  · rw [dif_neg h1]; ring

/-! ### Spectral lower bound & unique solvability for SPD shifts of `A²` and `A⁴ + α A²` -/

lemma spd_solve_unique {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {c : ℝ} (hc : 0 < c)
    (hquad : ∀ v : Fin n → ℝ, c * normSq v ≤ dotProduct v (M *ᵥ v)) :
    (∀ b : Fin n → ℝ, ∃! y : Fin n → ℝ, M *ᵥ y = b) ∧
    (∀ v : Fin n → ℝ, eucNorm v ≤ c⁻¹ * eucNorm (M *ᵥ v)) := by
  have hinj : Function.Injective (Matrix.mulVecLin M) := by
    intro u v huv
    have h0 : M *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub]; exact sub_eq_zero.mpr huv
    have hq := hquad (u - v)
    rw [h0, dotProduct_zero] at hq
    have hns : normSq (u - v) = 0 := le_antisymm (by nlinarith [normSq_nonneg (u - v)]) (normSq_nonneg _)
    ext i
    have hi : (u - v) i ^ 2 = 0 := by
      have hle : (u - v) i ^ 2 ≤ normSq (u - v) :=
        Finset.single_le_sum (fun j _ => sq_nonneg ((u - v) j)) (Finset.mem_univ i)
      linarith [sq_nonneg ((u - v) i)]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi)
  have hsurj : Function.Surjective (Matrix.mulVecLin M) :=
    (LinearMap.injective_iff_surjective (f := Matrix.mulVecLin M)).mp hinj
  have hbij : Function.Bijective (Matrix.mulVecLin M) := ⟨hinj, hsurj⟩
  refine ⟨fun b => ?_, fun v => ?_⟩
  · obtain ⟨y, hy⟩ := hbij.2 b
    exact ⟨y, hy, fun z hz => hbij.1 (hz.trans hy.symm)⟩
  · have hq := hquad v
    have hcs := dot_le_eucNorm_mul v (M *ᵥ v)
    have h1 : c * eucNorm v ^ 2 ≤ eucNorm v * eucNorm (M *ᵥ v) := by
      rw [eucNorm_sq]; linarith
    by_cases hv0 : eucNorm v = 0
    · rw [hv0]; exact mul_nonneg (inv_nonneg.mpr hc.le) (eucNorm_nonneg _)
    · have hvp : 0 < eucNorm v := lt_of_le_of_ne (eucNorm_nonneg v) (Ne.symm hv0)
      have h2 : c * eucNorm v ≤ eucNorm (M *ᵥ v) := by nlinarith
      rw [inv_mul_eq_div, le_div_iff₀ hc]; linarith

/-! ### Part 1: Quadratic root `q α` and Lemma 3.3 -/

lemma q_props {α : ℝ} (hα : 0 < α) :
    0 < q α ∧ q α < 1 ∧ 1 - (2 + α) * q α + q α ^ 2 = 0 ∧
      ∀ t : ℝ, 1 - (2 + α) * t + t ^ 2 = 0 → q α ≤ t := by
  have hd_pos : 0 < (2 + α) ^ 2 - 4 := by nlinarith
  have hsq : Real.sqrt ((2 + α) ^ 2 - 4) ^ 2 = (2 + α) ^ 2 - 4 := Real.sq_sqrt hd_pos.le
  have hsn : 0 < Real.sqrt ((2 + α) ^ 2 - 4) := Real.sqrt_pos.mpr hd_pos
  have hs_lt : Real.sqrt ((2 + α) ^ 2 - 4) < 2 + α := by nlinarith
  have hα_lt : α < Real.sqrt ((2 + α) ^ 2 - 4) := by nlinarith
  refine ⟨by dsimp [q]; linarith, by dsimp [q]; linarith, by dsimp [q]; nlinarith, fun t ht => ?_⟩
  have hfac : (t - q α) * (t - ((2 + α) + Real.sqrt ((2 + α) ^ 2 - 4)) / 2) = 0 := by
    dsimp [q]; nlinarith
  rcases mul_eq_zero.mp hfac with h1 | h2
  · linarith
  · have : q α ≤ ((2 + α) + Real.sqrt ((2 + α) ^ 2 - 4)) / 2 := by dsimp [q]; linarith
    linarith

lemma part1_lemma33 {n : ℕ} {α : ℝ} (hn : 0 < n) (hα : 0 < α) :
    (0 < q α ∧ q α < 1 ∧ 1 - (2 + α) * q α + q α ^ 2 = 0 ∧
      ∀ t : ℝ, 1 - (2 + α) * t + t ^ 2 = 0 → q α ≤ t) ∧
    ∃ y : Fin n → ℝ, (A n ^ 2 + α • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ y = e1 n ∧
      (∀ z : Fin n → ℝ, (A n ^ 2 + α • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ z = e1 n → z = y) ∧
      eucNorm (yhat n α - y) ≤ q α ^ (n + 1) / (α * (1 - q α)) := by
  have hqp := q_props hα
  obtain ⟨hq0, hq1, hqeq, hqmin⟩ := q_props hα
  have h1q : 0 < 1 - q α := by linarith
  let M : Matrix (Fin n) (Fin n) ℝ := A n ^ 2 + α • 1
  have hM_quad : ∀ v : Fin n → ℝ, α * normSq v ≤ dotProduct v (M *ᵥ v) := fun v => by
    have : dotProduct v (M *ᵥ v) = dotProduct v ((A n ^ 2) *ᵥ v) + α * normSq v := by
      simp [M, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, normSq_eq_dot]
    rw [this]; linarith [A2_posSemidef_quad v]
  obtain ⟨hex, hnorm⟩ := spd_solve_unique hα hM_quad
  obtain ⟨y, hy, hyu⟩ := hex (e1 n)
  refine ⟨⟨hq0, hq1, hqeq, hqmin⟩, y, hy, hyu, ?_⟩
  have hres : ∀ i : Fin n, (M *ᵥ (yhat n α - y)) i =
      if i.val = n - 1 then q α ^ (n + 1) / (1 - q α) else 0 := fun i => by
    rw [Matrix.mulVec_sub, Pi.sub_apply, hy]
    simp only [M, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [A2_mulVec_apply]
    simp only [yhat, e1]
    by_cases h0 : i.val = 0
    · rw [if_pos h0, if_pos h0, dif_neg (by omega)]
      by_cases h1 : i.val + 1 < n
      · rw [dif_pos h1, if_neg (by omega), h0]
        simp only [zero_add, pow_one, sub_zero]
        rw [show (1 : ℕ) + 1 = 2 from rfl]
        field_simp [h1q.ne']; linear_combination -hqeq
      · rw [dif_neg h1, if_pos (by omega), h0]
        have hn1 : n = 1 := by omega
        subst hn1
        simp only [zero_add, pow_one, sub_zero]
        rw [show (1 : ℕ) + 1 = 2 from rfl]
        field_simp [h1q.ne']; linear_combination -hqeq
    · rw [if_neg h0, if_neg h0, dif_pos (by omega)]
      by_cases h1 : i.val + 1 < n
      · rw [dif_pos h1, if_neg (by omega)]
        have hp1 : i.val - 1 + 1 = i.val := by omega
        have hp2 : i.val + 1 + 1 = i.val + 2 := by omega
        rw [hp1, hp2]
        have hpow : q α ^ (i.val + 2) = q α ^ i.val * q α ^ 2 := by rw [← pow_add]
        have hpow1 : q α ^ (i.val + 1) = q α ^ i.val * q α := by rw [pow_succ]
        rw [hpow, hpow1]; field_simp [h1q.ne']; nlinarith [hqeq, pow_nonneg hq0.le i.val]
      · rw [dif_neg h1, if_pos (by omega)]
        have hp1 : i.val - 1 + 1 = i.val := by omega
        have hni : i.val + 1 = n := by omega
        rw [hp1, hni]
        have hpow1 : q α ^ n = q α ^ i.val * q α := by
          conv_lhs => rw [← hni]
          rw [pow_succ]
        have hpow2 : q α ^ (n + 1) = q α ^ i.val * q α ^ 2 := by
          conv_lhs => rw [← hni]
          rw [pow_succ, pow_succ]; ring
        rw [hpow1, hpow2]; field_simp [h1q.ne']; nlinarith [hqeq, pow_nonneg hq0.le i.val]
  have hres_norm : eucNorm (M *ᵥ (yhat n α - y)) = q α ^ (n + 1) / (1 - q α) := by
    have hns : normSq (M *ᵥ (yhat n α - y)) = (q α ^ (n + 1) / (1 - q α)) ^ 2 := by
      simp only [normSq, hres]
      rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
      · rw [if_pos rfl]
      · intro i _ hi; rw [if_neg (fun h => hi (Fin.ext h)), zero_pow two_ne_zero]
      · simp
    rw [eucNorm, hns, Real.sqrt_sq (div_nonneg (pow_nonneg hq0.le _) h1q.le)]
  have hbd := hnorm (yhat n α - y)
  rw [hres_norm] at hbd
  calc eucNorm (yhat n α - y) ≤ α⁻¹ * (q α ^ (n + 1) / (1 - q α)) := hbd
    _ = q α ^ (n + 1) / (α * (1 - q α)) := by field_simp [hα.ne', h1q.ne']

/-! ### Reusable tail-geometric lower bound (Lemma 3.4 and Lemma 4.4) -/

lemma geom_tail_normSq_ge {n m : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hm : 2 * m ≤ n) :
    r ^ (2 * m) / 2 * (∑ j : Fin n, r ^ (2 * (j.val + 1))) ≤
      ∑ j : Fin n, if m ≤ j.val then r ^ (2 * (j.val + 1)) else 0 := by
  let S_tail := ∑ j : Fin n, if m ≤ j.val then r ^ (2 * (j.val + 1)) else 0
  let S_head := ∑ j : Fin n, if j.val < m then r ^ (2 * (j.val + 1)) else 0
  have htot : (∑ j : Fin n, r ^ (2 * (j.val + 1))) = S_head + S_tail := by
    dsimp [S_head, S_tail]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : j.val < m
    · rw [if_pos h, if_neg (by omega), add_zero]
    · rw [if_neg h, if_pos (by omega), zero_add]
  have htail_eq : S_tail = r ^ (2 * m) * ∑ t ∈ Finset.range (n - m), r ^ (2 * (t + 1)) := by
    have h1 : S_tail = ∑ j ∈ Finset.univ.filter (fun j : Fin n => m ≤ j.val), r ^ (2 * (j.val + 1)) := by
      dsimp [S_tail]; rw [Finset.sum_filter]
    rw [h1, Finset.mul_sum]
    refine Finset.sum_bij (fun (j : Fin n) _ => j.val - m) ?_ ?_ ?_ ?_
    · intro j hj; have := (Finset.mem_filter.mp hj).2; simp only [Finset.mem_range]; omega
    · intro j1 h1 j2 h2 heq
      have a1 := (Finset.mem_filter.mp h1).2
      have a2 := (Finset.mem_filter.mp h2).2
      exact Fin.ext (by omega)
    · intro t ht; simp only [Finset.mem_range] at ht
      exact ⟨⟨m + t, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
    · intro j hj
      have a := (Finset.mem_filter.mp hj).2
      rw [← pow_add]; congr 1; omega
  have hhead_eq : S_head = ∑ t ∈ Finset.range m, r ^ (2 * (t + 1)) := by
    have h1 : S_head = ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < m), r ^ (2 * (j.val + 1)) := by
      dsimp [S_head]; rw [Finset.sum_filter]
    rw [h1]
    refine Finset.sum_bij (fun (j : Fin n) _ => j.val) ?_ ?_ ?_ ?_
    · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    · intro j1 _ j2 _ heq; exact Fin.ext heq
    · intro t ht; simp only [Finset.mem_range] at ht
      exact ⟨⟨t, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, rfl⟩
    · intro j _; rfl
  have hrange_le : ∑ t ∈ Finset.range m, r ^ (2 * (t + 1)) ≤
      ∑ t ∈ Finset.range (n - m), r ^ (2 * (t + 1)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => pow_nonneg hr0.le _
  have hpow_le : r ^ (2 * m) ≤ 1 := pow_le_one₀ hr0.le hr1.le
  have hS_head_le : r ^ (2 * m) * S_head ≤ S_tail := by
    rw [hhead_eq, htail_eq]; exact mul_le_mul_of_nonneg_left hrange_le (pow_nonneg hr0.le _)
  have htail_ge : r ^ (2 * m) * S_tail ≤ S_tail :=
    mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) hpow_le
  rw [htot]; linarith

lemma distance_lower_from_approx_strong {n m : ℕ} {r c : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hm : 2 * m ≤ n) (_hn : 0 < n) (_hc : 0 < c)
    (ys yhat yt : Fin n → ℝ)
    (hyhat : ∀ j : Fin n, yhat j = c * r ^ (j.val + 1))
    (hyt : ∀ j : Fin n, m ≤ j.val → yt j = 0)
    (herr : eucNorm (yhat - ys) ≤ (r ^ m / (4 * Real.sqrt 2)) * eucNorm yhat) :
    (9 / 50) * r ^ (2 * m) * normSq ys ≤ normSq (yt - ys) := by
  have hsq_tail : (r ^ m / Real.sqrt 2) ^ 2 * normSq yhat ≤ normSq (yt - yhat) := by
    have h1 : (∑ j : Fin n, if m ≤ j.val then yhat j ^ 2 else 0) ≤ normSq (yt - yhat) := by
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : m ≤ j.val
      · rw [if_pos hj, Pi.sub_apply, hyt j hj, zero_sub, neg_sq]
      · rw [if_neg hj]; exact sq_nonneg _
    have h2 : (r ^ m / Real.sqrt 2) ^ 2 = r ^ (2 * m) / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← pow_mul]; ring_nf
    rw [h2]
    calc (r ^ (2 * m) / 2) * normSq yhat
        = c ^ 2 * ((r ^ (2 * m) / 2) * ∑ j : Fin n, r ^ (2 * (j.val + 1))) := by
          simp only [normSq, hyhat, mul_pow, ← pow_mul, show ∀ k, (k + 1) * 2 = 2 * (k + 1) from fun k => by ring]
          rw [show (∑ j : Fin n, c ^ 2 * r ^ (2 * (j.val + 1))) =
            c ^ 2 * ∑ j : Fin n, r ^ (2 * (j.val + 1)) by rw [← Finset.mul_sum]]
          ring
      _ ≤ c ^ 2 * ∑ j : Fin n, (if m ≤ j.val then r ^ (2 * (j.val + 1)) else 0) :=
          mul_le_mul_of_nonneg_left (geom_tail_normSq_ge hr0 hr1 hm) (sq_nonneg c)
      _ = ∑ j : Fin n, (if m ≤ j.val then yhat j ^ 2 else 0) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : m ≤ j.val
          · rw [if_pos hj, if_pos hj, hyhat, mul_pow, ← pow_mul]; ring_nf
          · rw [if_neg hj, if_neg hj, mul_zero]
      _ ≤ normSq (yt - yhat) := h1
  set δ := (r ^ m / Real.sqrt 2) * eucNorm yhat
  have hδ_nn : 0 ≤ δ := mul_nonneg (div_nonneg (pow_nonneg hr0.le _) (Real.sqrt_nonneg _)) (eucNorm_nonneg _)
  have hdist_hat : δ ≤ eucNorm (yt - yhat) := by
    have hsq : δ ^ 2 ≤ eucNorm (yt - yhat) ^ 2 := by
      rw [eucNorm_sq]; dsimp [δ]; rw [mul_pow, eucNorm_sq]; exact hsq_tail
    nlinarith [eucNorm_nonneg (yt - yhat)]
  have htri : eucNorm (yt - yhat) - eucNorm (yhat - ys) ≤ eucNorm (yt - ys) := by
    have := eucNorm_sub_ge (yt - yhat) (ys - yhat)
    rw [show (yt - yhat) - (ys - yhat) = yt - ys by abel] at this
    have heq : eucNorm (ys - yhat) = eucNorm (yhat - ys) := by
      simp only [eucNorm, normSq, Pi.sub_apply]
      congr 1; refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  have herr' : eucNorm (yhat - ys) ≤ δ / 4 := by
    have : δ / 4 = (r ^ m / (4 * Real.sqrt 2)) * eucNorm yhat := by dsimp [δ]; ring
    linarith
  have hdist_s : (3 / 4) * δ ≤ eucNorm (yt - ys) := by linarith
  have hrm_le : r ^ m ≤ 1 := pow_le_one₀ hr0.le hr1.le
  have hys_norm : eucNorm ys ≤ (5 / 4) * eucNorm yhat := by
    have := eucNorm_add_le (ys - yhat) yhat
    rw [sub_add_cancel] at this
    have heq : eucNorm (ys - yhat) = eucNorm (yhat - ys) := by
      simp only [eucNorm, normSq, Pi.sub_apply]
      congr 1; refine Finset.sum_congr rfl fun i _ => by ring
    have hsqrt2 : 1 ≤ Real.sqrt 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    have hfac : r ^ m / (4 * Real.sqrt 2) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have : eucNorm (yhat - ys) ≤ (1 / 4) * eucNorm yhat := by
      calc eucNorm (yhat - ys) ≤ (r ^ m / (4 * Real.sqrt 2)) * eucNorm yhat := herr
        _ ≤ (1 / 4) * eucNorm yhat := mul_le_mul_of_nonneg_right hfac (eucNorm_nonneg _)
    linarith
  have hδ_sq : δ ^ 2 = (r ^ (2 * m) / 2) * normSq yhat := by
    dsimp [δ]; rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← pow_mul, eucNorm_sq]; ring_nf
  have h1 : (9 / 32) * r ^ (2 * m) * normSq yhat ≤ normSq (yt - ys) := by
    have := pow_le_pow_left₀ (by linarith) hdist_s 2
    rw [mul_pow, hδ_sq, eucNorm_sq] at this; linarith
  have h2 : normSq ys ≤ (25 / 16) * normSq yhat := by
    have := pow_le_pow_left₀ (eucNorm_nonneg ys) hys_norm 2
    rw [eucNorm_sq, mul_pow, eucNorm_sq] at this; linarith
  nlinarith [pow_nonneg hr0.le (2 * m), normSq_nonneg yhat]

lemma distance_lower_from_approx {n m : ℕ} {r c : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hm : 2 * m ≤ n) (hn : 0 < n) (hc : 0 < c)
    (ys yhat yt : Fin n → ℝ)
    (hyhat : ∀ j : Fin n, yhat j = c * r ^ (j.val + 1))
    (hyt : ∀ j : Fin n, m ≤ j.val → yt j = 0)
    (herr : eucNorm (yhat - ys) ≤ (r ^ m / (4 * Real.sqrt 2)) * eucNorm yhat) :
    r ^ (2 * m) * (normSq ys / 16) ≤ normSq (yt - ys) := by
  have h := distance_lower_from_approx_strong hr0 hr1 hm hn hc ys yhat yt hyhat hyt herr
  nlinarith [pow_nonneg hr0.le (2 * m), normSq_nonneg ys]

/-! ### Part 2: Proximal saddle-point Theorem 3.1 and Remark 3.2 -/

lemma Fprox_saddle_and_gap {n : ℕ} {μx μy Lxy : ℝ} (hμx : 0 < μx) (hμy : 0 < μy) (hLxy : 0 < Lxy)
    (hn : 0 < n) :
    let α := 4 * μx * μy / Lxy ^ 2
    let b := bProx n μx Lxy
    ∃ xs ys : Fin n → ℝ,
      (A n ^ 2 + α • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ ys = e1 n ∧
      (∀ x y : Fin n → ℝ,
        Fprox n μx μy Lxy b x ys ≥ Fprox n μx μy Lxy b xs ys ∧
        Fprox n μx μy Lxy b xs y ≤ Fprox n μx μy Lxy b xs ys) ∧
      (∀ xt yt : Fin n → ℝ, ∀ g : ℝ,
        DualityGapLe (Fprox n μx μy Lxy b) xt yt g →
        (μy / 2) * normSq (yt - ys) ≤ g) := by
  intro α b
  have hα : 0 < α := by positivity
  obtain ⟨_, ys, hys, _, _⟩ := part1_lemma33 hn hα
  let xs : Fin n → ℝ := -(Lxy / (2 * μx)) • (A n *ᵥ ys)
  have hdiff_x : ∀ x : Fin n → ℝ,
      Fprox n μx μy Lxy b x ys = Fprox n μx μy Lxy b xs ys + (μx / 2) * normSq (x - xs) := by
    intro x
    have hgrad_x : μx • xs + (Lxy / 2) • (A n *ᵥ ys) = 0 := by
      ext i; simp only [xs, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      field_simp [hμx.ne']; ring
    have hns : normSq x = normSq xs + 2 * dotProduct (x - xs) xs + normSq (x - xs) := by
      simp only [normSq, dotProduct, Pi.sub_apply]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hdp : dotProduct x (A n *ᵥ ys) = dotProduct xs (A n *ᵥ ys) + dotProduct (x - xs) (A n *ᵥ ys) := by
      conv_lhs => rw [show x = xs + (x - xs) by abel]
      rw [add_dotProduct]
    have hor : μx * dotProduct (x - xs) xs + (Lxy / 2) * dotProduct (x - xs) (A n *ᵥ ys) = 0 := by
      have h0 : dotProduct (x - xs) (μx • xs + (Lxy / 2) • (A n *ᵥ ys)) = 0 := by rw [hgrad_x, dotProduct_zero]
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at h0
      exact h0
    dsimp only [Fprox]; rw [hns, hdp]; linarith
  have hdiff_y : ∀ y : Fin n → ℝ,
      Fprox n μx μy Lxy b xs y = Fprox n μx μy Lxy b xs ys - (μy / 2) * normSq (y - ys) := by
    intro y
    have hgrad_y : (Lxy / 2) • (A n *ᵥ xs) - μy • ys - b = 0 := by
      have hAx : A n *ᵥ xs = -(Lxy / (2 * μx)) • ((A n ^ 2) *ᵥ ys) := by
        dsimp only [xs]; rw [Matrix.mulVec_smul, sq, Matrix.mulVec_mulVec]
      have hys_eq : ∀ i : Fin n, ((A n ^ 2) *ᵥ ys) i + α * ys i = e1 n i := fun i => by
        have := congrFun hys i
        simpa [Matrix.add_mulVec, Matrix.smul_mulVec] using this
      ext i
      simp only [hAx, b, bProx, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hi := hys_eq i
      dsimp only [α] at hi
      field_simp [hμx.ne', hLxy.ne'] at hi ⊢; linarith
    have hns : normSq y = normSq ys + 2 * dotProduct (y - ys) ys + normSq (y - ys) := by
      simp only [normSq, dotProduct, Pi.sub_apply]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hsym : dotProduct xs (A n *ᵥ y) = dotProduct (A n *ᵥ xs) y := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, A_isSymm]
    have hsym_s : dotProduct xs (A n *ᵥ ys) = dotProduct (A n *ᵥ xs) ys := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, A_isSymm]
    have hdp1 : dotProduct (A n *ᵥ xs) y = dotProduct (A n *ᵥ xs) ys + dotProduct (A n *ᵥ xs) (y - ys) := by
      conv_lhs => rw [show y = ys + (y - ys) by abel]
      rw [dotProduct_add]
    have hdp2 : dotProduct b y = dotProduct b ys + dotProduct b (y - ys) := by
      conv_lhs => rw [show y = ys + (y - ys) by abel]
      rw [dotProduct_add]
    have hor : (Lxy / 2) * dotProduct (y - ys) (A n *ᵥ xs) - μy * dotProduct (y - ys) ys -
        dotProduct (y - ys) b = 0 := by
      have : dotProduct (y - ys) ((Lxy / 2) • (A n *ᵥ xs) - μy • ys - b) = 0 := by
        rw [hgrad_y, dotProduct_zero]
      rwa [dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
    dsimp only [Fprox]
    rw [hsym, hsym_s, hns, hdp1, hdp2,
      dotProduct_comm (A n *ᵥ xs) (y - ys), dotProduct_comm b (y - ys)]
    linarith
  refine ⟨xs, ys, hys, fun x y => ⟨?_, ?_⟩, fun xt yt g hg => ?_⟩
  · rw [hdiff_x x]; linarith [mul_nonneg (by positivity : 0 ≤ μx / 2) (normSq_nonneg (x - xs))]
  · rw [hdiff_y y]; linarith [mul_nonneg (by positivity : 0 ≤ μy / 2) (normSq_nonneg (y - ys))]
  · have h1 := hg xs ys
    have hx := hdiff_x xt
    have hy := hdiff_y yt
    have h2 : Fprox n μx μy Lxy b xs ys ≤ Fprox n μx μy Lxy b xt ys := by
      rw [hx]; linarith [mul_nonneg (by positivity : 0 ≤ μx / 2) (normSq_nonneg (xt - xs))]
    have h3 : Fprox n μx μy Lxy b xs yt = Fprox n μx μy Lxy b xs ys - (μy / 2) * normSq (yt - ys) := hy
    linarith

lemma prox_err_hyp {n m : ℕ} {μx μy Lxy : ℝ} (hμx : 0 < μx) (hμy : 0 < μy) (hLxy : 0 < Lxy)
    (hn : 0 < n) (hm : 2 * m ≤ n)
    (hqn : q (4 * μx * μy / Lxy ^ 2) ^ ((n : ℝ) / 2) ≤ μx * μy / (Real.sqrt 2 * Lxy ^ 2))
    (ys : Fin n → ℝ)
    (hys : (A n ^ 2 + (4 * μx * μy / Lxy ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ ys = e1 n) :
    eucNorm (yhat n (4 * μx * μy / Lxy ^ 2) - ys) ≤
      (q (4 * μx * μy / Lxy ^ 2) ^ m / (4 * Real.sqrt 2)) *
        eucNorm (yhat n (4 * μx * μy / Lxy ^ 2)) := by
  set α := 4 * μx * μy / Lxy ^ 2
  set q0 := q α
  have hα : 0 < α := by positivity
  obtain ⟨⟨hq0, hq1, _, _⟩, y, hy, hyu, herr⟩ := part1_lemma33 hn hα
  have hyeq : ys = y := hyu ys hys
  rw [hyeq]
  have h1q : 0 < 1 - q0 := by linarith
  have hyhat_ge : q0 / (1 - q0) ≤ eucNorm (yhat n α) := by
    have h0 := Finset.single_le_sum (fun j _ => sq_nonneg (yhat n α j)) (Finset.mem_univ (⟨0, hn⟩ : Fin n))
    simp only [yhat, zero_add, pow_one] at h0
    have hsq : (q0 / (1 - q0)) ^ 2 ≤ eucNorm (yhat n α) ^ 2 := by rw [eucNorm_sq]; exact h0
    nlinarith [div_nonneg hq0.le h1q.le, eucNorm_nonneg (yhat n α)]
  have hq_split : q0 ^ (n + 1) = q0 ^ ((n : ℝ) / 2) * q0 ^ ((n : ℝ) / 2) * q0 := by
    rw [← Real.rpow_add hq0, show (n : ℝ) / 2 + (n : ℝ) / 2 = (n : ℝ) by ring,
      Real.rpow_natCast, ← pow_succ]
  have hqm : q0 ^ ((n : ℝ) / 2) ≤ q0 ^ m := by
    rw [← Real.rpow_natCast q0 m]
    exact Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le (by
      have : (2 * m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm
      linarith)
  have hqa : q0 ^ ((n : ℝ) / 2) / α ≤ 1 / (4 * Real.sqrt 2) := by
    have hα' : α = 4 * (μx * μy / Lxy ^ 2) := by dsimp [α]; ring
    have h1 : q0 ^ ((n : ℝ) / 2) * (Real.sqrt 2 * Lxy ^ 2) ≤ μx * μy :=
      (le_div_iff₀ (by positivity)).mp hqn
    rw [div_le_div_iff₀ hα (by positivity), hα', one_mul]
    have h2 : q0 ^ ((n : ℝ) / 2) * Real.sqrt 2 ≤ μx * μy / Lxy ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  calc eucNorm (yhat n α - y) ≤ q0 ^ (n + 1) / (α * (1 - q0)) := herr
    _ = (q0 ^ ((n : ℝ) / 2) / α) * q0 ^ ((n : ℝ) / 2) * (q0 / (1 - q0)) := by
        rw [hq_split]; field_simp [hα.ne', h1q.ne']
    _ ≤ (1 / (4 * Real.sqrt 2)) * q0 ^ m * eucNorm (yhat n α) := by
        refine mul_le_mul (mul_le_mul hqa hqm (Real.rpow_nonneg hq0.le _) (by positivity))
          hyhat_ge (div_nonneg hq0.le h1q.le) (by positivity)
    _ = (q0 ^ m / (4 * Real.sqrt 2)) * eucNorm (yhat n α) := by ring

/-! ### Part 3: Lemma A.1 (`lemma:yyx`, Householder reflection) and Theorem 3.2 -/

lemma lemma_yyx {n : ℕ} (X Xbar : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (xbar : EuclideanSpace ℝ (Fin n)) (hlt : X < Xbar) :
    ∃ Γ : Matrix (Fin n) (Fin n) ℝ, Γᵀ * Γ = 1 ∧
      (∀ x ∈ X, WithLp.toLp 2 (Γ *ᵥ x.ofLp) = x) ∧
      WithLp.toLp 2 (Γ *ᵥ xbar.ofLp) ∈ Xbar := by
  have : CompleteSpace X := FiniteDimensional.complete ℝ X
  let xp : EuclideanSpace ℝ (Fin n) := (X.orthogonalProjectionOnto xbar).1
  have hxp_mem : xp ∈ X := (X.orthogonalProjectionOnto xbar).2
  let r : EuclideanSpace ℝ (Fin n) := xbar - xp
  have hr_orth : r ∈ Xᗮ := X.sub_starProjection_mem_orthogonal xbar
  by_cases hr0 : r = 0
  · refine ⟨1, by simp, fun x _ => by simp, ?_⟩
    have hx : xbar = xp := sub_eq_zero.mp hr0
    simpa [hx] using hlt.le hxp_mem
  · obtain ⟨y0, hy0_in, hy0_not⟩ := SetLike.exists_of_lt hlt
    let y0p : EuclideanSpace ℝ (Fin n) := (X.orthogonalProjectionOnto y0).1
    let w0 : EuclideanSpace ℝ (Fin n) := y0 - y0p
    have hw0_in : w0 ∈ Xbar := Xbar.sub_mem hy0_in (hlt.le (X.orthogonalProjectionOnto y0).2)
    have hw0_orth : w0 ∈ Xᗮ := X.sub_starProjection_mem_orthogonal y0
    have hw0_ne : w0 ≠ 0 := fun h => hy0_not (by
      have := sub_eq_zero.mp h; rw [this]; exact (X.orthogonalProjectionOnto y0).2)
    let w : EuclideanSpace ℝ (Fin n) := (‖r‖ / ‖w0‖) • w0
    have hw_in : w ∈ Xbar := Xbar.smul_mem _ hw0_in
    have hw_orth : w ∈ Xᗮ := Xᗮ.smul_mem _ hw0_orth
    have hw_norm : ‖w‖ = ‖r‖ := by
      dsimp [w]; rw [norm_smul, Real.norm_of_nonneg (div_nonneg (norm_nonneg r) (norm_nonneg w0)),
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hw0_ne)]
    let u : EuclideanSpace ℝ (Fin n) := r - w
    by_cases hu0 : u = 0
    · refine ⟨1, by simp, fun x _ => by simp, ?_⟩
      have hrw : r = w := sub_eq_zero.mp hu0
      have hx : xbar = xp + w := by rw [← hrw]; dsimp [r]; abel
      simpa [hx] using Xbar.add_mem (hlt.le hxp_mem) hw_in
    · have hu_orth : u ∈ Xᗮ := Xᗮ.sub_mem hr_orth hw_orth
      have hu_sq_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
      let c : ℝ := 2 / ‖u‖ ^ 2
      let Γ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
        (if i = j then (1 : ℝ) else 0) - c * u i * u j
      have hΓ_sym : Γᵀ = Γ := by
        ext i j; simp only [Matrix.transpose_apply, Γ, Matrix.of_apply]
        by_cases h : j = i
        · subst h; rfl
        · rw [if_neg h, if_neg (Ne.symm h)]; ring
      have hΓ_app : ∀ v : EuclideanSpace ℝ (Fin n),
          WithLp.toLp 2 (Γ *ᵥ v.ofLp) = v - (c * inner ℝ u v) • u := fun v => by
        ext i
        change (∑ j : Fin n, ((if i = j then (1 : ℝ) else 0) - c * u i * u j) * v j) =
          v i - c * (∑ j : Fin n, v j * u j) * u i
        simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, if_true]
        congr 1; rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hΓ_orth : Γᵀ * Γ = 1 := by
        rw [hΓ_sym]
        ext i j
        simp only [Matrix.mul_apply, Γ, Matrix.of_apply, Matrix.one_apply]
        have hdot : ∑ k : Fin n, u k * u k = ‖u‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
          simp [dotProduct]
        have hexp : ∑ k : Fin n, ((if i = k then (1 : ℝ) else 0) - c * u i * u k) *
            ((if k = j then (1 : ℝ) else 0) - c * u k * u j) =
            (if i = j then (1 : ℝ) else 0) - 2 * c * u i * u j +
              c ^ 2 * u i * u j * ∑ k : Fin n, u k * u k := by
          have : ∀ k : Fin n,
              ((if i = k then (1 : ℝ) else 0) - c * u i * u k) *
              ((if k = j then (1 : ℝ) else 0) - c * u k * u j) =
              (if i = k then (if k = j then (1 : ℝ) else 0) else 0) -
              (if i = k then c * u k * u j else 0) -
              (if k = j then c * u i * u k else 0) +
              c ^ 2 * u i * u j * (u k * u k) := fun k => by split_ifs <;> ring
          simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
          ring
        rw [hexp, hdot]; dsimp [c]; field_simp [hu_sq_pos.ne']; ring
      have hfix : ∀ x ∈ X, WithLp.toLp 2 (Γ *ᵥ x.ofLp) = x := fun x hx => by
        rw [hΓ_app x, Submodule.inner_left_of_mem_orthogonal hx hu_orth, mul_zero, zero_smul, sub_zero]
      have hΓr : WithLp.toLp 2 (Γ *ᵥ r.ofLp) = w := by
        rw [hΓ_app r]
        have hcoeff : c * inner ℝ u r = 1 := by
          have hrw_sq : ‖r - w‖ ^ 2 = ‖r‖ ^ 2 - 2 * inner ℝ w r + ‖w‖ ^ 2 := by
            have hgen : ∀ a b : EuclideanSpace ℝ (Fin n),
                ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - 2 * inner ℝ b a + ‖b‖ ^ 2 := fun a b => by
              rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
                inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
                real_inner_comm a b]
              ring
            exact hgen r w
          have h2ur : 2 * inner ℝ u r = ‖u‖ ^ 2 := by
            dsimp [u]
            rw [inner_sub_left, real_inner_self_eq_norm_sq, hrw_sq, hw_norm]; ring
          dsimp [c]; rw [div_mul_eq_mul_div, h2ur, div_self hu_sq_pos.ne']
        rw [hcoeff, one_smul]; dsimp [u]; abel
      refine ⟨Γ, hΓ_orth, hfix, ?_⟩
      have hx_eq : xbar = xp + r := by dsimp [r]; abel
      have hres : WithLp.toLp 2 (Γ *ᵥ xbar.ofLp) =
          WithLp.toLp 2 (Γ *ᵥ xp.ofLp) + WithLp.toLp 2 (Γ *ᵥ r.ofLp) := by
        rw [hx_eq]; ext i; simp [Matrix.mulVec_add]
      rw [hres, hfix xp hxp_mem, hΓr]
      exact Xbar.add_mem (hlt.le hxp_mem) hw_in

def Sx (n m : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) where
  carrier := {x | ∀ j : Fin n, j.val + m < n → x j = 0}
  add_mem' ha hb j hj := by simp [ha j hj, hb j hj]
  zero_mem' j _ := rfl
  smul_mem' c a ha j hj := by simp [ha j hj]

def Sy (n m : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) where
  carrier := {y | ∀ j : Fin n, m ≤ j.val → y j = 0}
  add_mem' ha hb j hj := by simp [ha j hj, hb j hj]
  zero_mem' j _ := rfl
  smul_mem' c a ha j hj := by simp [ha j hj]

lemma Sx_mono {n m1 m2 : ℕ} (h : m1 ≤ m2) : Sx n m1 ≤ Sx n m2 :=
  fun _ hx j hj => hx j (by omega)

lemma Sy_mono {n m1 m2 : ℕ} (h : m1 ≤ m2) : Sy n m1 ≤ Sy n m2 :=
  fun _ hy j hj => hy j (by omega)

lemma Sx_strictMono {n m : ℕ} (hm : m < n) : Sx n m < Sx n (m + 1) := by
  refine lt_of_le_of_ne (Sx_mono (Nat.le_succ m)) fun heq => ?_
  let v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨n - 1 - m, by omega⟩ 1
  have hv_in : v ∈ Sx n (m + 1) := fun j hj => by
    have hne : j ≠ ⟨n - 1 - m, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    simp [v, hne]
  have hv_old : v ∈ Sx n m := heq ▸ hv_in
  have h0 := hv_old ⟨n - 1 - m, by omega⟩ (by dsimp; omega)
  simp [v] at h0

lemma Sy_strictMono {n m : ℕ} (hm : m < n) : Sy n m < Sy n (m + 1) := by
  refine lt_of_le_of_ne (Sy_mono (Nat.le_succ m)) fun heq => ?_
  let v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨m, hm⟩ 1
  have hv_in : v ∈ Sy n (m + 1) := fun j hj => by
    have hne : j ≠ ⟨m, hm⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    simp [v, hne]
  have hv_old : v ∈ Sy n m := heq ▸ hv_in
  have h0 := hv_old ⟨m, hm⟩ (by dsimp; omega)
  simp [v] at h0

lemma A_maps_Sy_to_Sx {n m : ℕ} {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Sy n m) :
    WithLp.toLp 2 (A n *ᵥ y.ofLp) ∈ Sx n m := fun i hi => by
  change (A n *ᵥ y.ofLp) i = 0
  rw [A_mulVec_apply, hy ⟨n - 1 - i.val, by omega⟩ (by dsimp; omega)]
  by_cases h0 : 0 < i.val
  · rw [dif_pos h0, hy ⟨n - i.val, by omega⟩ (by dsimp; omega), sub_self]
  · rw [dif_neg h0, sub_zero]

lemma A_maps_Sx_to_Sy {n m : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Sx n m) :
    WithLp.toLp 2 (A n *ᵥ x.ofLp) ∈ Sy n (m + 1) := fun i hi => by
  change (A n *ᵥ x.ofLp) i = 0
  rw [A_mulVec_apply, hx ⟨n - 1 - i.val, by omega⟩ (by dsimp; omega)]
  by_cases h0 : 0 < i.val
  · rw [dif_pos h0, hx ⟨n - i.val, by omega⟩ (by dsimp; omega), sub_self]
  · rw [dif_neg h0, sub_zero]

lemma bProx_mem_Sy1 {n : ℕ} (μx Lxy : ℝ) :
    WithLp.toLp 2 (bProx n μx Lxy) ∈ Sy n 1 := fun j hj => by
  simp [bProx, e1, show j.val ≠ 0 by omega]

lemma part3_gen_prox {n k : ℕ} (μx μy Lxy : ℝ) (γ σ : ℕ → ℝ)
    (Au : (t : ℕ) → (Fin (t + 1) → Fin n → ℝ) → (Fin (t + 1) → Fin n → ℝ) → Fin n → ℝ)
    (Av : (t : ℕ) → (Fin (t + 1) → Fin n → ℝ) → (Fin (t + 1) → Fin n → ℝ) → Fin n → ℝ)
    (Ax : (t : ℕ) → (Fin (t + 1) → Fin n → ℝ) → (Fin (t + 1) → Fin n → ℝ) →
      (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ))
    (Ay : (t : ℕ) → (Fin (t + 1) → Fin n → ℝ) → (Fin (t + 1) → Fin n → ℝ) →
      (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ))
    (hμx : 0 < μx) (hμy : 0 < μy) (hLxy : 0 < Lxy)
    (hk1 : 1 ≤ k) (hkn : 4 * k + 2 ≤ n)
    (hqn : q (4 * μx * μy / Lxy ^ 2) ^ ((n : ℝ) / 2) ≤ μx * μy / (Real.sqrt 2 * Lxy ^ 2)) :
    ∃ (U V : Matrix (Fin n) (Fin n) ℝ) (ys : Fin n → ℝ),
      Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧
      (A n ^ 2 + (4 * μx * μy / Lxy ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ ys = e1 n ∧
      let res := runProx μx μy Lxy (bProx n μx Lxy) U V γ σ Au Av Ax Ay k
      (q (4 * μx * μy / Lxy ^ 2) ^ (4 * k) * (normSq ys / 16) ≤ normSq (res.2.2.2 - Vᵀ *ᵥ ys)) ∧
      (∀ g : ℝ, DualityGapLe (FproxRot n μx μy Lxy (bProx n μx Lxy) U V) res.2.2.1 res.2.2.2 g →
        q (4 * μx * μy / Lxy ^ 2) ^ (4 * k) * (μy * normSq ys / 32) ≤ g) := by
  let b := bProx n μx Lxy
  let R := runProx μx μy Lxy b
  have hprefix_x : ∀ (U V : Matrix (Fin n) (Fin n) ℝ) (s t : ℕ) (hst : s ≤ t) (j : Fin (s + 1)),
      (R U V γ σ Au Av Ax Ay t).1 (Fin.castLE (by omega) j) = (R U V γ σ Au Av Ax Ay s).1 j := by
    intro U V s t hst
    induction hst with
    | refl => intro j; rfl
    | @step m hsm ih =>
      intro j
      change Fin.snoc (α := fun _ => Fin n → ℝ) (R U V γ σ Au Av Ax Ay m).1 _
        (Fin.castSucc (Fin.castLE (Nat.succ_le_succ hsm) j)) = _
      rw [Fin.snoc_castSucc]
      exact ih j
  have hprefix_y : ∀ (U V : Matrix (Fin n) (Fin n) ℝ) (s t : ℕ) (hst : s ≤ t) (j : Fin (s + 1)),
      (R U V γ σ Au Av Ax Ay t).2.1 (Fin.castLE (by omega) j) = (R U V γ σ Au Av Ax Ay s).2.1 j := by
    intro U V s t hst
    induction hst with
    | refl => intro j; rfl
    | @step m hsm ih =>
      intro j
      change Fin.snoc (α := fun _ => Fin n → ℝ) (R U V γ σ Au Av Ax Ay m).2.1 _
        (Fin.castSucc (Fin.castLE (Nat.succ_le_succ hsm) j)) = _
      rw [Fin.snoc_castSucc]
      exact ih j
  have hrun_eq : ∀ (t : ℕ) (U V Γx Γy : Matrix (Fin n) (Fin n) ℝ),
      Γxᵀ * Γx = 1 → Γyᵀ * Γy = 1 →
      (∀ x ∈ Sx n (2 * t + 1), WithLp.toLp 2 (Γx *ᵥ x.ofLp) = x) →
      (∀ y ∈ Sy n (2 * t + 1), WithLp.toLp 2 (Γy *ᵥ y.ofLp) = y) →
      Vᵀ *ᵥ b = b →
      (∀ j : Fin (t + 1), WithLp.toLp 2 (U *ᵥ (R U V γ σ Au Av Ax Ay t).1 j) ∈ Sx n (2 * t)) →
      (∀ j : Fin (t + 1), WithLp.toLp 2 (V *ᵥ (R U V γ σ Au Av Ax Ay t).2.1 j) ∈ Sy n (2 * t + 1)) →
      (∀ s : ℕ, s ≤ t → R (Γx * U) (Γy * V) γ σ Au Av Ax Ay s = R U V γ σ Au Av Ax Ay s) ∧
      ((Γx * U)ᵀ * A n * (Γy * V)) *ᵥ ((R U V γ σ Au Av Ax Ay t).2.1 ⟨0, Nat.succ_pos t⟩) =
        (Uᵀ * A n * V) *ᵥ ((R U V γ σ Au Av Ax Ay t).2.1 ⟨0, Nat.succ_pos t⟩) ∧
      (∀ j : Fin (t + 1), ((Γx * U)ᵀ * A n * (Γy * V)) *ᵥ (R U V γ σ Au Av Ax Ay t).2.1 j =
        (Uᵀ * A n * V) *ᵥ (R U V γ σ Au Av Ax Ay t).2.1 j) ∧
      (∀ j : Fin (t + 1), ((Γy * V)ᵀ * A n * (Γx * U)) *ᵥ (R U V γ σ Au Av Ax Ay t).1 j =
        (Vᵀ * A n * U) *ᵥ (R U V γ σ Au Av Ax Ay t).1 j) ∧
      (Γy * V)ᵀ *ᵥ b = b := by
    intro t U V Γx Γy hΓx hΓy hfx hfy hVb hxs hys
    have hΓxT : ∀ x ∈ Sx n (2 * t + 1), Γxᵀ *ᵥ x.ofLp = x.ofLp := fun x hx => by
      have h1 := congrArg WithLp.ofLp (hfx x hx)
      have h2 := congrArg (fun z => Γxᵀ *ᵥ z) h1
      simpa [Matrix.mulVec_mulVec, hΓx] using h2.symm
    have hΓyT : ∀ y ∈ Sy n (2 * t + 1), Γyᵀ *ᵥ y.ofLp = y.ofLp := fun y hy => by
      have h1 := congrArg WithLp.ofLp (hfy y hy)
      have h2 := congrArg (fun z => Γyᵀ *ᵥ z) h1
      simpa [Matrix.mulVec_mulVec, hΓy] using h2.symm
    have hV'b : (Γy * V)ᵀ *ᵥ b = b := by
      rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec,
        hΓyT (WithLp.toLp 2 b) (Sy_mono (by omega : 1 ≤ 2 * t + 1) (bProx_mem_Sy1 μx Lxy)), hVb]
    have hMxy_eq : ∀ j : Fin (t + 1),
        ((Γx * U)ᵀ * A n * (Γy * V)) *ᵥ (R U V γ σ Au Av Ax Ay t).2.1 j =
        (Uᵀ * A n * V) *ᵥ (R U V γ σ Au Av Ax Ay t).2.1 j := fun j => by
      have hyj := hys j
      have h1 : Γy *ᵥ (V *ᵥ (R U V γ σ Au Av Ax Ay t).2.1 j) =
          V *ᵥ (R U V γ σ Au Av Ax Ay t).2.1 j := congrArg WithLp.ofLp (hfy _ hyj)
      have h2 : Γxᵀ *ᵥ (A n *ᵥ (V *ᵥ (R U V γ σ Au Av Ax Ay t).2.1 j)) =
          A n *ᵥ (V *ᵥ (R U V γ σ Au Av Ax Ay t).2.1 j) := hΓxT _ (A_maps_Sy_to_Sx hyj)
      calc ((Γx * U)ᵀ * A n * (Γy * V)) *ᵥ (R U V γ σ Au Av Ax Ay t).2.1 j
          = Uᵀ *ᵥ (Γxᵀ *ᵥ (A n *ᵥ (Γy *ᵥ (V *ᵥ (R U V γ σ Au Av Ax Ay t).2.1 j)))) := by
            simp only [Matrix.transpose_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = Uᵀ *ᵥ (A n *ᵥ (V *ᵥ (R U V γ σ Au Av Ax Ay t).2.1 j)) := by rw [h1, h2]
        _ = (Uᵀ * A n * V) *ᵥ (R U V γ σ Au Av Ax Ay t).2.1 j := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hMyx_eq : ∀ j : Fin (t + 1),
        ((Γy * V)ᵀ * A n * (Γx * U)) *ᵥ (R U V γ σ Au Av Ax Ay t).1 j =
        (Vᵀ * A n * U) *ᵥ (R U V γ σ Au Av Ax Ay t).1 j := fun j => by
      have hxj := hxs j
      have h1 : Γx *ᵥ (U *ᵥ (R U V γ σ Au Av Ax Ay t).1 j) =
          U *ᵥ (R U V γ σ Au Av Ax Ay t).1 j :=
        congrArg WithLp.ofLp (hfx _ (Sx_mono (by omega : 2 * t ≤ 2 * t + 1) hxj))
      have h2 : Γyᵀ *ᵥ (A n *ᵥ (U *ᵥ (R U V γ σ Au Av Ax Ay t).1 j)) =
          A n *ᵥ (U *ᵥ (R U V γ σ Au Av Ax Ay t).1 j) := hΓyT _ (A_maps_Sx_to_Sy hxj)
      calc ((Γy * V)ᵀ * A n * (Γx * U)) *ᵥ (R U V γ σ Au Av Ax Ay t).1 j
          = Vᵀ *ᵥ (Γyᵀ *ᵥ (A n *ᵥ (Γx *ᵥ (U *ᵥ (R U V γ σ Au Av Ax Ay t).1 j)))) := by
            simp only [Matrix.transpose_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = Vᵀ *ᵥ (A n *ᵥ (U *ᵥ (R U V γ σ Au Av Ax Ay t).1 j)) := by rw [h1, h2]
        _ = (Vᵀ * A n * U) *ᵥ (R U V γ σ Au Av Ax Ay t).1 j := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hseq : ∀ s : ℕ, s ≤ t →
        R (Γx * U) (Γy * V) γ σ Au Av Ax Ay s = R U V γ σ Au Av Ax Ay s := by
      intro s
      induction s with
      | zero => intro _; rfl
      | succ s ihs =>
        intro hst
        have hp := ihs (by omega)
        have hm1 : (fun j : Fin (s + 1) => ((Γx * U)ᵀ * A n * (Γy * V)) *ᵥ (R U V γ σ Au Av Ax Ay s).2.1 j) =
            (fun j : Fin (s + 1) => (Uᵀ * A n * V) *ᵥ (R U V γ σ Au Av Ax Ay s).2.1 j) := by
          funext j
          rw [← hprefix_y U V s t (by omega) j]
          exact hMxy_eq (Fin.castLE (by omega) j)
        have hm2 : (fun j : Fin (s + 1) => ((Γy * V)ᵀ * A n * (Γx * U)) *ᵥ (R U V γ σ Au Av Ax Ay s).1 j) =
            (fun j : Fin (s + 1) => (Vᵀ * A n * U) *ᵥ (R U V γ σ Au Av Ax Ay s).1 j) := by
          funext j
          rw [← hprefix_x U V s t (by omega) j]
          exact hMyx_eq (Fin.castLE (by omega) j)
        have hp' : runProx μx μy Lxy b (Γx * U) (Γy * V) γ σ Au Av Ax Ay s =
            runProx μx μy Lxy b U V γ σ Au Av Ax Ay s := hp
        dsimp only [R, runProx]
        rw [hp', hm1, hm2, hV'b, hVb]
    exact ⟨hseq, hMxy_eq ⟨0, Nat.succ_pos t⟩, hMxy_eq, hMyx_eq, hV'b⟩
  have hpartI : ∀ t : ℕ, t ≤ k →
      ∃ (U V : Matrix (Fin n) (Fin n) ℝ),
        Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ Vᵀ *ᵥ b = b ∧
        (∀ j : Fin (t + 1), WithLp.toLp 2 (U *ᵥ (R U V γ σ Au Av Ax Ay t).1 j) ∈ Sx n (2 * t)) ∧
        (∀ j : Fin (t + 1), WithLp.toLp 2 (V *ᵥ (R U V γ σ Au Av Ax Ay t).2.1 j) ∈ Sy n (2 * t + 1)) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨1, 1, by simp, by simp, by simp, ?_, ?_⟩
      · intro _; change WithLp.toLp 2 ((1 : Matrix _ _ ℝ) *ᵥ 0) ∈ Sx n 0; simp
      · intro _; change WithLp.toLp 2 ((1 : Matrix _ _ ℝ) *ᵥ 0) ∈ Sy n 1; simp
    | succ t ih =>
      intro htk
      obtain ⟨U, V, hU, hV, hVb, hxs, hys⟩ := ih (by omega)
      let prev := R U V γ σ Au Av Ax Ay t
      let Mxy := Uᵀ * A n * V
      let Myx := Vᵀ * A n * U
      let ut := Au t prev.1 (fun j => Mxy *ᵥ prev.2.1 j)
      let vt := Av t prev.2.1 (fun j => Myx *ᵥ prev.1 j)
      let pu := (1 + γ t * μx)⁻¹ • ut
      let pv := (1 + σ t * μy)⁻¹ • (vt - σ t • (Vᵀ *ᵥ b))
      let ox := Ax t prev.1 (fun j => Mxy *ᵥ prev.2.1 j) pu
      let oy := Ay t prev.2.1 (fun j => Myx *ᵥ prev.1 j) pv
      obtain ⟨Γx, hΓx_o, hΓx_fix, hΓx_in⟩ :=
        lemma_yyx (Sx n (2 * t + 1)) (Sx n (2 * t + 2)) (WithLp.toLp 2 (U *ᵥ ox.1))
          (Sx_strictMono (by omega))
      obtain ⟨Γy, hΓy_o, hΓy_fix, hΓy_in⟩ :=
        lemma_yyx (Sy n (2 * t + 1)) (Sy n (2 * t + 2)) (WithLp.toLp 2 (V *ᵥ oy.1))
          (Sy_strictMono (by omega))
      obtain ⟨hseq, _, hMxy_eq, hMyx_eq, hV'b⟩ :=
        hrun_eq t U V Γx Γy hΓx_o hΓy_o hΓx_fix hΓy_fix hVb hxs hys
      let U' := Γx * U
      let V' := Γy * V
      have hU'_o : U'ᵀ * U' = 1 := by
        dsimp [U']; rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Γxᵀ, hΓx_o, Matrix.one_mul, hU]
      have hV'_o : V'ᵀ * V' = 1 := by
        dsimp [V']; rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Γyᵀ, hΓy_o, Matrix.one_mul, hV]
      have hstep_eq : R U' V' γ σ Au Av Ax Ay (t + 1) = R U V γ σ Au Av Ax Ay (t + 1) := by
        have hm1 : (fun j : Fin (t + 1) => (U'ᵀ * A n * V') *ᵥ prev.2.1 j) =
            (fun j : Fin (t + 1) => Mxy *ᵥ prev.2.1 j) := funext hMxy_eq
        have hm2 : (fun j : Fin (t + 1) => (V'ᵀ * A n * U') *ᵥ prev.1 j) =
            (fun j : Fin (t + 1) => Myx *ᵥ prev.1 j) := funext hMyx_eq
        have hseq_t : runProx μx μy Lxy b U' V' γ σ Au Av Ax Ay t =
            runProx μx μy Lxy b U V γ σ Au Av Ax Ay t := hseq t le_rfl
        dsimp only [R, runProx]
        rw [hseq_t, hm1, hm2, hV'b, hVb]
      refine ⟨U', V', hU'_o, hV'_o, hV'b, ?_, ?_⟩
      · intro j
        rw [hstep_eq]
        refine Fin.lastCases ?_ ?_ j
        · change WithLp.toLp 2 ((Γx * U) *ᵥ Fin.snoc (α := fun _ => Fin n → ℝ) prev.1 ox.1 (Fin.last (t + 1))) ∈ Sx n (2 * (t + 1))
          rw [Fin.snoc_last, ← Matrix.mulVec_mulVec]
          exact hΓx_in
        · intro i
          change WithLp.toLp 2 ((Γx * U) *ᵥ Fin.snoc (α := fun _ => Fin n → ℝ) prev.1 ox.1 i.castSucc) ∈ Sx n (2 * (t + 1))
          rw [Fin.snoc_castSucc, ← Matrix.mulVec_mulVec,
            hΓx_fix _ (Sx_mono (by omega : 2 * t ≤ 2 * t + 1) (hxs i))]
          exact Sx_mono (by omega : 2 * t ≤ 2 * (t + 1)) (hxs i)
      · intro j
        rw [hstep_eq]
        refine Fin.lastCases ?_ ?_ j
        · change WithLp.toLp 2 ((Γy * V) *ᵥ Fin.snoc (α := fun _ => Fin n → ℝ) prev.2.1 oy.1 (Fin.last (t + 1))) ∈ Sy n (2 * (t + 1) + 1)
          rw [Fin.snoc_last, ← Matrix.mulVec_mulVec]
          exact Sy_mono (by omega : 2 * t + 2 ≤ 2 * (t + 1) + 1) hΓy_in
        · intro i
          change WithLp.toLp 2 ((Γy * V) *ᵥ Fin.snoc (α := fun _ => Fin n → ℝ) prev.2.1 oy.1 i.castSucc) ∈ Sy n (2 * (t + 1) + 1)
          rw [Fin.snoc_castSucc, ← Matrix.mulVec_mulVec, hΓy_fix _ (hys i)]
          exact Sy_mono (by omega : 2 * t + 1 ≤ 2 * (t + 1) + 1) (hys i)
  -- Part II: one final rotation on V putting ytilde^k ∈ V'ᵀ Sy (2k)
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨U, V, hU, hV, hVb, hxs, hys⟩ := hpartI k' (by omega)
  let prev := R U V γ σ Au Av Ax Ay k'
  let Myx := Vᵀ * A n * U
  let vt := Av k' prev.2.1 (fun j => Myx *ᵥ prev.1 j)
  let pv := (1 + σ k' * μy)⁻¹ • (vt - σ k' • (Vᵀ *ᵥ b))
  let oy := Ay k' prev.2.1 (fun j => Myx *ᵥ prev.1 j) pv
  obtain ⟨Γy, hΓy_o, hΓy_fix, hΓy_in⟩ :=
    lemma_yyx (Sy n (2 * k' + 1)) (Sy n (2 * k' + 2)) (WithLp.toLp 2 (V *ᵥ oy.2))
      (Sy_strictMono (by omega))
  obtain ⟨hseq, _, hMxy_eq, hMyx_eq, hV'b⟩ :=
    hrun_eq k' U V 1 Γy (by simp) hΓy_o (fun _ _ => by simp) hΓy_fix hVb hxs hys
  let V' := Γy * V
  have hU1 : (1 : Matrix (Fin n) (Fin n) ℝ) * U = U := Matrix.one_mul U
  have hV'_o : V'ᵀ * V' = 1 := by
    dsimp [V']; rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Γyᵀ, hΓy_o, Matrix.one_mul, hV]
  have hstep_eq : R U V' γ σ Au Av Ax Ay (k' + 1) = R U V γ σ Au Av Ax Ay (k' + 1) := by
    have hseq' : runProx μx μy Lxy b U V' γ σ Au Av Ax Ay k' =
        runProx μx μy Lxy b U V γ σ Au Av Ax Ay k' := by
      have h0 := hseq k' le_rfl; rwa [hU1] at h0
    have hm1 : (fun j : Fin (k' + 1) => (Uᵀ * A n * V') *ᵥ prev.2.1 j) =
        (fun j : Fin (k' + 1) => (Uᵀ * A n * V) *ᵥ prev.2.1 j) := by
      funext j; simpa [hU1, prev, V'] using hMxy_eq j
    have hm2 : (fun j : Fin (k' + 1) => (V'ᵀ * A n * U) *ᵥ prev.1 j) =
        (fun j : Fin (k' + 1) => (Vᵀ * A n * U) *ᵥ prev.1 j) := by
      funext j; simpa [hU1, prev, V'] using hMyx_eq j
    dsimp only [R, runProx]
    rw [hseq', hm1, hm2, hV'b, hVb]
  have hyt_supp : ∀ i : Fin n, 2 * (k' + 1) ≤ i.val → (V' *ᵥ (R U V' γ σ Au Av Ax Ay (k' + 1)).2.2.2) i = 0 := by
    have hyt_eq : (R U V' γ σ Au Av Ax Ay (k' + 1)).2.2.2 = oy.2 := by
      rw [hstep_eq]; rfl
    rw [hyt_eq, show V' *ᵥ oy.2 = Γy *ᵥ (V *ᵥ oy.2) from (Matrix.mulVec_mulVec _ _ _).symm]
    intro i hi
    exact hΓy_in i (by omega)
  have hn_pos : 0 < n := by omega
  obtain ⟨xs, ys, hys_eq, _, hgap_lb⟩ := Fprox_saddle_and_gap hμx hμy hLxy hn_pos
  have hα_pos : 0 < 4 * μx * μy / Lxy ^ 2 := by positivity
  obtain ⟨hq0, hq1, _, _⟩ := q_props hα_pos
  have herr := prox_err_hyp hμx hμy hLxy hn_pos (by omega : 2 * (2 * (k' + 1)) ≤ n) hqn ys hys_eq
  have hd_lb := distance_lower_from_approx hq0 hq1 (by omega : 2 * (2 * (k' + 1)) ≤ n) hn_pos
    (div_pos one_pos (by linarith : 0 < 1 - q (4 * μx * μy / Lxy ^ 2)))
    ys (yhat n (4 * μx * μy / Lxy ^ 2)) (V' *ᵥ (R U V' γ σ Au Av Ax Ay (k' + 1)).2.2.2)
    (fun j => by simp [yhat, div_eq_inv_mul]) hyt_supp herr
  have hnorm_eq : normSq (V' *ᵥ (R U V' γ σ Au Av Ax Ay (k' + 1)).2.2.2 - ys) =
      normSq ((R U V' γ σ Au Av Ax Ay (k' + 1)).2.2.2 - V'ᵀ *ᵥ ys) := by
    have hvec : V' *ᵥ ((R U V' γ σ Au Av Ax Ay (k' + 1)).2.2.2 - V'ᵀ *ᵥ ys) =
        V' *ᵥ (R U V' γ σ Au Av Ax Ay (k' + 1)).2.2.2 - ys := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, mul_transpose_of_orth hV'_o, Matrix.one_mulVec]
    rw [← hvec, normSq_orth_mul hV'_o]
  have hd_final : q (4 * μx * μy / Lxy ^ 2) ^ (4 * (k' + 1)) * (normSq ys / 16) ≤
      normSq ((R U V' γ σ Au Av Ax Ay (k' + 1)).2.2.2 - V'ᵀ *ᵥ ys) := by
    rw [show 2 * (2 * (k' + 1)) = 4 * (k' + 1) by omega] at hd_lb
    rwa [hnorm_eq] at hd_lb
  refine ⟨U, V', ys, hU, hV'_o, hys_eq, hd_final, fun g hg => ?_⟩
  have hgap_unrot : DualityGapLe (Fprox n μx μy Lxy b)
      (U *ᵥ (R U V' γ σ Au Av Ax Ay (k' + 1)).2.2.1) (V' *ᵥ (R U V' γ σ Au Av Ax Ay (k' + 1)).2.2.2) g := by
    intro x' y'
    have h1 := hg (Uᵀ *ᵥ x') (V'ᵀ *ᵥ y')
    dsimp only [FproxRot] at h1
    rw [show U *ᵥ (Uᵀ *ᵥ x') = x' by rw [Matrix.mulVec_mulVec, mul_transpose_of_orth hU, Matrix.one_mulVec],
      show V' *ᵥ (V'ᵀ *ᵥ y') = y' by rw [Matrix.mulVec_mulVec, mul_transpose_of_orth hV'_o, Matrix.one_mulVec]] at h1
    exact h1
  have hg_lb := hgap_lb _ _ g hgap_unrot
  rw [hnorm_eq] at hg_lb
  nlinarith

/-! ### Part 4: Pure first-order Lemmas 4.2–4.4, Theorem 4.1, and Remark 4.1 -/

lemma A4_mulVec_apply {n : ℕ} (hn : 4 ≤ n) (v : Fin n → ℝ) (i : Fin n) :
    ((A n ^ 4) *ᵥ v) i =
      if i.val = 0 then 2 * v i - 3 * v ⟨1, by omega⟩ + v ⟨2, by omega⟩
      else if h1 : i.val = 1 then
        -3 * v ⟨0, by omega⟩ + 6 * v i - 4 * v ⟨2, by omega⟩ + v ⟨3, by omega⟩
      else if h2 : i.val + 2 < n then
        v ⟨i.val - 2, by omega⟩ - 4 * v ⟨i.val - 1, by omega⟩ + 6 * v i -
          4 * v ⟨i.val + 1, by omega⟩ + v ⟨i.val + 2, h2⟩
      else if h3 : i.val + 1 < n then
        v ⟨i.val - 2, by omega⟩ - 4 * v ⟨i.val - 1, by omega⟩ + 6 * v i -
          4 * v ⟨i.val + 1, h3⟩
      else
        v ⟨i.val - 2, by omega⟩ - 4 * v ⟨i.val - 1, by omega⟩ + 5 * v i := by
  rw [show A n ^ 4 = A n ^ 2 * A n ^ 2 by rw [← pow_add], ← Matrix.mulVec_mulVec, A2_mulVec_apply]
  obtain ⟨iv, hiv⟩ := i
  dsimp only
  by_cases h0 : iv = 0
  · subst h0
    rw [if_pos rfl, if_pos rfl, dif_neg (by omega), dif_pos (by omega)]
    rw [A2_mulVec_apply, A2_mulVec_apply]
    have e1 : ∀ h, (⟨(0 : ℕ) + 1, h⟩ : Fin n) = ⟨1, by omega⟩ := fun _ => Fin.ext rfl
    have e2 : ∀ h, (⟨(1 : ℕ) - 1, h⟩ : Fin n) = ⟨0, by omega⟩ := fun _ => Fin.ext rfl
    have e3 : ∀ h, (⟨(1 : ℕ) + 1, h⟩ : Fin n) = ⟨2, by omega⟩ := fun _ => Fin.ext rfl
    simp only [e1, e2, e3, if_true, if_neg (by omega : ¬(1 : ℕ) = 0),
      dif_neg (by omega : ¬0 < 0), dif_pos (by omega : 0 < 1),
      dif_pos (by omega : (0 : ℕ) + 1 < n), dif_pos (by omega : (1 : ℕ) + 1 < n)]
    ring
  · rw [if_neg h0, if_neg h0, dif_pos (by omega)]
    by_cases h1 : iv = 1
    · subst h1
      rw [dif_pos rfl, dif_pos (by omega)]
      rw [A2_mulVec_apply, A2_mulVec_apply, A2_mulVec_apply]
      simp only [if_true, if_neg (by omega : ¬(1 : ℕ) = 0), if_neg (by omega : ¬(2 : ℕ) = 0),
        dif_pos (by omega : 0 < 1), dif_pos (by omega : 0 < 2), dif_neg (by omega : ¬0 < 0),
        dif_pos (by omega : (1 : ℕ) + 1 < n), dif_pos (by omega : (0 : ℕ) + 1 < n),
        dif_pos (by omega : (2 : ℕ) + 1 < n)]
      ring
    · rw [dif_neg h1]
      by_cases h2 : iv + 2 < n
      · rw [dif_pos h2, dif_pos (by omega)]
        rw [A2_mulVec_apply, A2_mulVec_apply, A2_mulVec_apply]
        have e1 : ∀ h, (⟨iv - 1 + 1, h⟩ : Fin n) = ⟨iv, hiv⟩ := fun _ => Fin.ext (by dsimp; omega)
        have e2 : ∀ h, (⟨iv + 1 - 1, h⟩ : Fin n) = ⟨iv, hiv⟩ := fun _ => Fin.ext rfl
        have e3 : ∀ h, (⟨iv - 1 - 1, h⟩ : Fin n) = ⟨iv - 2, by omega⟩ := fun _ => Fin.ext (by dsimp; omega)
        have e4 : ∀ h, (⟨iv + 1 + 1, h⟩ : Fin n) = ⟨iv + 2, h2⟩ := fun _ => Fin.ext rfl
        simp only [if_neg h0, if_neg (by omega : ¬iv - 1 = 0),
          if_neg (by omega : ¬iv + 1 = 0),
          dif_pos (by omega : 0 < iv), dif_pos (by omega : 0 < iv - 1),
          dif_pos (by omega : 0 < iv + 1),
          dif_pos (by omega : iv + 1 < n), dif_pos (by omega : iv - 1 + 1 < n),
          dif_pos (by omega : iv + 1 + 1 < n), e1, e2, e3, e4]
        ring
      · rw [dif_neg h2]
        by_cases h3 : iv + 1 < n
        · rw [dif_pos h3, dif_pos h3]
          rw [A2_mulVec_apply, A2_mulVec_apply, A2_mulVec_apply]
          have e1 : ∀ h, (⟨iv - 1 + 1, h⟩ : Fin n) = ⟨iv, hiv⟩ := fun _ => Fin.ext (by dsimp; omega)
          have e2 : ∀ h, (⟨iv + 1 - 1, h⟩ : Fin n) = ⟨iv, hiv⟩ := fun _ => Fin.ext rfl
          have e3 : ∀ h, (⟨iv - 1 - 1, h⟩ : Fin n) = ⟨iv - 2, by omega⟩ := fun _ => Fin.ext (by dsimp; omega)
          simp only [if_neg h0, if_neg (by omega : ¬iv - 1 = 0),
            if_neg (by omega : ¬iv + 1 = 0),
            dif_pos (by omega : 0 < iv), dif_pos (by omega : 0 < iv - 1),
            dif_pos (by omega : 0 < iv + 1),
            dif_pos h3, dif_pos (by omega : iv - 1 + 1 < n),
            dif_neg (by omega : ¬iv + 1 + 1 < n), e1, e2, e3]
          ring
        · rw [dif_neg h3, dif_neg h3]
          rw [A2_mulVec_apply, A2_mulVec_apply]
          have e1 : ∀ h, (⟨iv - 1 + 1, h⟩ : Fin n) = ⟨iv, hiv⟩ := fun _ => Fin.ext (by dsimp; omega)
          have e3 : ∀ h, (⟨iv - 1 - 1, h⟩ : Fin n) = ⟨iv - 2, by omega⟩ := fun _ => Fin.ext (by dsimp; omega)
          simp only [if_neg h0, if_neg (by omega : ¬iv - 1 = 0),
            dif_pos (by omega : 0 < iv), dif_pos (by omega : 0 < iv - 1),
            dif_neg h3, dif_pos (by omega : iv - 1 + 1 < n), e1, e3]
          ring

lemma root_estimation {μx μy Lx Ly Lxy : ℝ}
    (hμx : 0 < μx) (hLx : μx < Lx) (hμy : 0 < μy) (hLy : μy < Ly) (hLxy : 0 < Lxy) :
    let α := alphaPure μx μy Lx Ly Lxy
    let β := betaPure μx μy Lx Ly
    let S := Lx / μx + Lxy ^ 2 / (μx * μy) + Ly / μy
    0 < α ∧ 0 < β ∧
    ∃ r : ℝ,
      1 - (1 / 2 + Real.sqrt S / (2 * Real.sqrt 2))⁻¹ < r ∧
      r < 1 - (1 / 2 + Real.sqrt (S - 1) / 2)⁻¹ ∧
      1 - (4 + α) * r + (6 + 2 * α + β) * r ^ 2 - (4 + α) * r ^ 3 + r ^ 4 = 0 := by
  intro α β S
  have hBx : 0 < (Lx - μx) / 4 := by linarith
  have hBy : 0 < (Ly - μy) / 4 := by linarith
  have hα : 0 < α := by dsimp [α, alphaPure]; positivity
  have hβ : 0 < β := by dsimp [β, betaPure]; positivity
  refine ⟨hα, hβ, ?_⟩
  have hS_gt2 : 2 < S := by
    dsimp [S]
    have h1 : 1 < Lx / μx := (one_lt_div hμx).mpr hLx
    have h2 : 1 < Ly / μy := (one_lt_div hμy).mpr hLy
    have h3 : 0 < Lxy ^ 2 / (μx * μy) := by positivity
    linarith
  have hαβ : α / β = (S - 2) / 4 := by
    dsimp [α, β, S, alphaPure, betaPure]
    have hdx : Lx - μx ≠ 0 := by linarith
    have hdy : Ly - μy ≠ 0 := by linarith
    field_simp [hμx.ne', hμy.ne', hdx, hdy]; ring
  let f : ℝ → ℝ := fun u => 1 + α * u + (β - α) * u ^ 2 - 2 * β * u ^ 3 + β * u ^ 4
  have hf_id : ∀ u : ℝ, f u = β * (u * (u - 1)) ^ 2 - α * (u * (u - 1)) + 1 := fun u => by
    dsimp [f]; ring
  let ulo : ℝ := 1 / 2 + Real.sqrt S / (2 * Real.sqrt 2)
  let uhi : ℝ := 1 / 2 + Real.sqrt (S - 1) / 2
  have hulo_pos : 0 < ulo := by dsimp [ulo]; positivity
  have huhi_pos : 0 < uhi := by dsimp [uhi]; positivity
  have hulo_lt_uhi : ulo < uhi := by
    dsimp [ulo, uhi]
    have h1 : (Real.sqrt S / (2 * Real.sqrt 2)) ^ 2 < (Real.sqrt (S - 1) / 2) ^ 2 := by
      rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.sq_sqrt (by linarith)]; linarith
    have ha : 0 ≤ Real.sqrt S / (2 * Real.sqrt 2) := by positivity
    have hb : 0 ≤ Real.sqrt (S - 1) / 2 := by positivity
    nlinarith
  have htlo : ulo * (ulo - 1) = α / (2 * β) := by
    dsimp [ulo]
    have hs1 : Real.sqrt S ^ 2 = S := Real.sq_sqrt (by linarith)
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have : (1 / 2 + Real.sqrt S / (2 * Real.sqrt 2)) * (1 / 2 + Real.sqrt S / (2 * Real.sqrt 2) - 1) =
        (S - 2) / 8 := by
      have hs2p : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hs2p]; nlinarith [hs1, hs2]
    rw [this]; rw [show α / (2 * β) = (α / β) / 2 by ring, hαβ]; ring
  have hthi : uhi * (uhi - 1) = α / β := by
    dsimp [uhi]
    have hs1 : Real.sqrt (S - 1) ^ 2 = S - 1 := Real.sq_sqrt (by linarith)
    have : (1 / 2 + Real.sqrt (S - 1) / 2) * (1 / 2 + Real.sqrt (S - 1) / 2 - 1) = (S - 2) / 4 := by
      nlinarith [hs1]
    rw [this, hαβ]
  have hdisc_pos : 0 < α ^ 2 - 4 * β := by
    dsimp [α, β, alphaPure, betaPure]
    have hBx' : 0 < (Lx - μx) / 4 := hBx
    have hBy' : 0 < (Ly - μy) / 4 := hBy
    have h1 : 0 < Lxy ^ 2 / (4 * ((Lx - μx) / 4) * ((Ly - μy) / 4)) := by positivity
    have h2 : 0 < μx / ((Lx - μx) / 4) + μy / ((Ly - μy) / 4) := by positivity
    have h3 : (μx / ((Lx - μx) / 4) + μy / ((Ly - μy) / 4)) ^ 2 -
        4 * (μx * μy / (((Lx - μx) / 4) * ((Ly - μy) / 4))) =
        (μx / ((Lx - μx) / 4) - μy / ((Ly - μy) / 4)) ^ 2 := by
      have hdx : Lx - μx ≠ 0 := by linarith
      have hdy : Ly - μy ≠ 0 := by linarith
      field_simp [hdx, hdy]; ring
    have h4 : 0 < (Lxy ^ 2 / (4 * ((Lx - μx) / 4) * ((Ly - μy) / 4))) ^ 2 +
        2 * (Lxy ^ 2 / (4 * ((Lx - μx) / 4) * ((Ly - μy) / 4))) *
        (μx / ((Lx - μx) / 4) + μy / ((Ly - μy) / 4)) := by positivity
    linarith [sq_nonneg (μx / ((Lx - μx) / 4) - μy / ((Ly - μy) / 4))]
  have hflo : f ulo < 0 := by
    rw [hf_id, htlo]
    have : β * (α / (2 * β)) ^ 2 - α * (α / (2 * β)) + 1 = -(α ^ 2 - 4 * β) / (4 * β) := by
      field_simp [hβ.ne']; ring
    rw [this]; exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  have hfhi : 0 < f uhi := by
    rw [hf_id, hthi]
    have : β * (α / β) ^ 2 - α * (α / β) + 1 = 1 := by field_simp [hβ.ne']; ring
    rw [this]; norm_num
  have hcont : ContinuousOn f (Set.Icc ulo uhi) := by dsimp [f]; fun_prop
  have hmem : (0 : ℝ) ∈ Set.Icc (f ulo) (f uhi) := ⟨hflo.le, hfhi.le⟩
  obtain ⟨u, hu_mem, hfu⟩ := intermediate_value_Icc hulo_lt_uhi.le hcont hmem
  have hu_gt : ulo < u := lt_of_le_of_ne hu_mem.1 fun h => by rw [← h] at hfu; linarith
  have hu_lt : u < uhi := lt_of_le_of_ne hu_mem.2 fun h => by rw [h] at hfu; linarith
  have hu_pos : 0 < u := lt_trans hulo_pos hu_gt
  refine ⟨1 - u⁻¹, ?_, ?_, ?_⟩
  · have : u⁻¹ < ulo⁻¹ := inv_strictAnti₀ hulo_pos hu_gt
    linarith
  · have : uhi⁻¹ < u⁻¹ := inv_strictAnti₀ hu_pos hu_lt
    linarith
  · have hpoly : 1 - (4 + α) * (1 - u⁻¹) + (6 + 2 * α + β) * (1 - u⁻¹) ^ 2 -
        (4 + α) * (1 - u⁻¹) ^ 3 + (1 - u⁻¹) ^ 4 = f u / u ^ 4 := by
      dsimp [f]; field_simp [hu_pos.ne']; ring
    rw [hpoly, hfu, zero_div]

lemma Fpure_saddle_and_gap {n : ℕ} {μx μy Lx Ly Lxy : ℝ}
    (hμx : 0 < μx) (hLx : μx < Lx) (hμy : 0 < μy) (hLy : μy < Ly) (hLxy : 0 < Lxy)
    (b : Fin n → ℝ) :
    let Bx := (Lx - μx) / 4
    let By := (Ly - μy) / 4
    let α := alphaPure μx μy Lx Ly Lxy
    let β := betaPure μx μy Lx Ly
    ∃ xs ys : Fin n → ℝ,
      (A n ^ 4 + α • (A n ^ 2) + β • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ xs =
        (Lxy / (2 * Bx * By)) • (A n *ᵥ b) ∧
      (∀ x y : Fin n → ℝ,
        Fpure n μx μy Lx Ly Lxy b x ys ≥ Fpure n μx μy Lx Ly Lxy b xs ys ∧
        Fpure n μx μy Lx Ly Lxy b xs y ≤ Fpure n μx μy Lx Ly Lxy b xs ys) ∧
      (∀ xt yt : Fin n → ℝ, ∀ g : ℝ,
        DualityGapLe (Fpure n μx μy Lx Ly Lxy b) xt yt g →
        (μx / 2) * normSq (xt - xs) ≤ g) := by
  intro Bx By α β
  have hBx : 0 < Bx := by dsimp [Bx]; linarith
  have hBy : 0 < By := by dsimp [By]; linarith
  have hα : 0 < α := by dsimp [α, alphaPure]; positivity
  have hβ : 0 < β := by dsimp [β, betaPure]; positivity
  let Mx : Matrix (Fin n) (Fin n) ℝ := Bx • (A n ^ 2) + μx • 1
  let My : Matrix (Fin n) (Fin n) ℝ := By • (A n ^ 2) + μy • 1
  let M : Matrix (Fin n) (Fin n) ℝ := A n ^ 4 + α • (A n ^ 2) + β • 1
  have hMx_s : Mxᵀ = Mx := by simp [Mx, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_pow, A_isSymm]
  have hMy_s : Myᵀ = My := by simp [My, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_pow, A_isSymm]
  have hMx_q : ∀ v, μx * normSq v ≤ dotProduct v (Mx *ᵥ v) := fun v => by
    have : dotProduct v (Mx *ᵥ v) = Bx * dotProduct v ((A n ^ 2) *ᵥ v) + μx * normSq v := by
      simp [Mx, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, normSq_eq_dot]
    rw [this]; linarith [mul_nonneg hBx.le (A2_posSemidef_quad v)]
  have hMy_q : ∀ v, μy * normSq v ≤ dotProduct v (My *ᵥ v) := fun v => by
    have : dotProduct v (My *ᵥ v) = By * dotProduct v ((A n ^ 2) *ᵥ v) + μy * normSq v := by
      simp [My, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, normSq_eq_dot]
    rw [this]; linarith [mul_nonneg hBy.le (A2_posSemidef_quad v)]
  have hM_q : ∀ v, β * normSq v ≤ dotProduct v (M *ᵥ v) := fun v => by
    have : dotProduct v (M *ᵥ v) = dotProduct v ((A n ^ 4) *ᵥ v) +
        α * dotProduct v ((A n ^ 2) *ᵥ v) + β * normSq v := by
      simp [M, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, normSq_eq_dot]
    rw [this]; linarith [A4_posSemidef_quad v, mul_nonneg hα.le (A2_posSemidef_quad v)]
  obtain ⟨hexM, _⟩ := spd_solve_unique hβ hM_q
  obtain ⟨hexMy, _⟩ := spd_solve_unique hμy hMy_q
  obtain ⟨xs, hxs, _⟩ := hexM ((Lxy / (2 * Bx * By)) • (A n *ᵥ b))
  obtain ⟨ys, hys, _⟩ := hexMy ((Lxy / 2) • (A n *ᵥ xs) - b)
  have hgrad_x : Mx *ᵥ xs + (Lxy / 2) • (A n *ᵥ ys) = 0 := by
    -- Multiply by My (injective!) and use My * A = A * My and My * Mx + (Lxy²/4) A² = Bx By M
    have hcomm : ∀ v, My *ᵥ (A n *ᵥ v) = A n *ᵥ (My *ᵥ v) := fun v => by
      simp only [My, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, sq, Matrix.mul_assoc]
    have hinjMy : ∀ w, My *ᵥ w = 0 → w = 0 := fun w hw => by
      have := hMy_q w; rw [hw, dotProduct_zero] at this
      have hns : normSq w = 0 := le_antisymm (by nlinarith [normSq_nonneg w]) (normSq_nonneg _)
      ext i
      have hi : w i ^ 2 = 0 := by
        have := Finset.single_le_sum (fun j _ => sq_nonneg (w j)) (Finset.mem_univ i)
        dsimp [normSq] at hns; linarith [sq_nonneg (w i)]
      exact sq_eq_zero_iff.mp hi
    refine hinjMy _ ?_
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hcomm ys, hys]
    have hprod : My *ᵥ (Mx *ᵥ xs) + (Lxy ^ 2 / 4) • ((A n ^ 2) *ᵥ xs) = (Bx * By) • (M *ᵥ xs) := by
      have hA2A2 : (A n ^ 2) *ᵥ ((A n ^ 2) *ᵥ xs) = (A n ^ 4) *ᵥ xs := by
        rw [Matrix.mulVec_mulVec, ← pow_add]
      ext i
      simp only [My, Mx, M, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_add, Matrix.mulVec_smul, hA2A2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      dsimp only [α, β, alphaPure, betaPure]
      have hdx : Lx - μx ≠ 0 := by linarith
      have hdy : Ly - μy ≠ 0 := by linarith
      dsimp only [Bx, By]
      field_simp [hdx, hdy]; ring
    have hrhs : (Lxy / 2) • (A n *ᵥ ((Lxy / 2) • (A n *ᵥ xs) - b)) =
        (Lxy ^ 2 / 4) • ((A n ^ 2) *ᵥ xs) - (Lxy / 2) • (A n *ᵥ b) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, smul_sub, smul_smul, Matrix.mulVec_mulVec,
        show A n * A n = A n ^ 2 from (sq _).symm]
      congr 1; congr 1; ring
    rw [hrhs, ← add_sub_assoc, hprod, hxs]
    ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    field_simp [hBx.ne', hBy.ne']; ring
  have hgrad_y : (Lxy / 2) • (A n *ᵥ xs) - My *ᵥ ys - b = 0 := by
    rw [hys]; abel
  have hdiff_x : ∀ x : Fin n → ℝ,
      Fpure n μx μy Lx Ly Lxy b x ys =
        Fpure n μx μy Lx Ly Lxy b xs ys + (1 / 2) * dotProduct (x - xs) (Mx *ᵥ (x - xs)) := by
    intro x
    have hq_exp : dotProduct x (Mx *ᵥ x) =
        dotProduct xs (Mx *ᵥ xs) + 2 * dotProduct (x - xs) (Mx *ᵥ xs) +
          dotProduct (x - xs) (Mx *ᵥ (x - xs)) := by
      have hx : x = xs + (x - xs) := by abel
      conv_lhs => rw [hx]
      rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
      have hsym : dotProduct xs (Mx *ᵥ (x - xs)) = dotProduct (x - xs) (Mx *ᵥ xs) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMx_s, dotProduct_comm]
      linarith
    have hdp : dotProduct x (A n *ᵥ ys) = dotProduct xs (A n *ᵥ ys) + dotProduct (x - xs) (A n *ᵥ ys) := by
      conv_lhs => rw [show x = xs + (x - xs) by abel]
      rw [add_dotProduct]
    have hor : dotProduct (x - xs) (Mx *ᵥ xs) + (Lxy / 2) * dotProduct (x - xs) (A n *ᵥ ys) = 0 := by
      have : dotProduct (x - xs) (Mx *ᵥ xs + (Lxy / 2) • (A n *ᵥ ys)) = 0 := by rw [hgrad_x, dotProduct_zero]
      rwa [dotProduct_add, dotProduct_smul, smul_eq_mul] at this
    change (1 / 2) * dotProduct x (Mx *ᵥ x) + (Lxy / 2) * dotProduct x (A n *ᵥ ys) -
        (1 / 2) * dotProduct ys (My *ᵥ ys) - dotProduct b ys =
      (1 / 2) * dotProduct xs (Mx *ᵥ xs) + (Lxy / 2) * dotProduct xs (A n *ᵥ ys) -
        (1 / 2) * dotProduct ys (My *ᵥ ys) - dotProduct b ys +
        (1 / 2) * dotProduct (x - xs) (Mx *ᵥ (x - xs))
    rw [hq_exp, hdp]; linarith
  have hdiff_y : ∀ y : Fin n → ℝ,
      Fpure n μx μy Lx Ly Lxy b xs y =
        Fpure n μx μy Lx Ly Lxy b xs ys - (1 / 2) * dotProduct (y - ys) (My *ᵥ (y - ys)) := by
    intro y
    have hq_exp : dotProduct y (My *ᵥ y) =
        dotProduct ys (My *ᵥ ys) + 2 * dotProduct (y - ys) (My *ᵥ ys) +
          dotProduct (y - ys) (My *ᵥ (y - ys)) := by
      have hy : y = ys + (y - ys) := by abel
      conv_lhs => rw [hy]
      rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
      have hsym : dotProduct ys (My *ᵥ (y - ys)) = dotProduct (y - ys) (My *ᵥ ys) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMy_s, dotProduct_comm]
      linarith
    have hsym : dotProduct xs (A n *ᵥ y) = dotProduct (A n *ᵥ xs) y := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, A_isSymm]
    have hsym_s : dotProduct xs (A n *ᵥ ys) = dotProduct (A n *ᵥ xs) ys := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, A_isSymm]
    have hdp1 : dotProduct (A n *ᵥ xs) y = dotProduct (A n *ᵥ xs) ys + dotProduct (y - ys) (A n *ᵥ xs) := by
      conv_lhs => rw [show y = ys + (y - ys) by abel]
      rw [dotProduct_add, dotProduct_comm (A n *ᵥ xs) (y - ys)]
    have hdp2 : dotProduct b y = dotProduct b ys + dotProduct (y - ys) b := by
      conv_lhs => rw [show y = ys + (y - ys) by abel]
      rw [dotProduct_add, dotProduct_comm b (y - ys)]
    have hor : (Lxy / 2) * dotProduct (y - ys) (A n *ᵥ xs) -
        dotProduct (y - ys) (My *ᵥ ys) - dotProduct (y - ys) b = 0 := by
      have : dotProduct (y - ys) ((Lxy / 2) • (A n *ᵥ xs) - My *ᵥ ys - b) = 0 := by
        rw [hgrad_y, dotProduct_zero]
      rwa [dotProduct_sub, dotProduct_sub, dotProduct_smul, smul_eq_mul] at this
    change (1 / 2) * dotProduct xs (Mx *ᵥ xs) + (Lxy / 2) * dotProduct xs (A n *ᵥ y) -
        (1 / 2) * dotProduct y (My *ᵥ y) - dotProduct b y =
      (1 / 2) * dotProduct xs (Mx *ᵥ xs) + (Lxy / 2) * dotProduct xs (A n *ᵥ ys) -
        (1 / 2) * dotProduct ys (My *ᵥ ys) - dotProduct b ys -
        (1 / 2) * dotProduct (y - ys) (My *ᵥ (y - ys))
    rw [hsym, hsym_s, hq_exp, hdp1, hdp2]; linarith
  refine ⟨xs, ys, hxs, fun x y => ⟨?_, ?_⟩, fun xt yt g hg => ?_⟩
  · rw [hdiff_x x]; linarith [mul_nonneg hμx.le (normSq_nonneg (x - xs)), hMx_q (x - xs)]
  · rw [hdiff_y y]; linarith [mul_nonneg hμy.le (normSq_nonneg (y - ys)), hMy_q (y - ys)]
  · have h1 := hg xs ys
    have hx := hdiff_x xt
    have hy := hdiff_y yt
    have hqx := hMx_q (xt - xs)
    have hqy := hMy_q (yt - ys)
    linarith [mul_nonneg hμy.le (normSq_nonneg (yt - ys))]

lemma apxsolu_pure {n : ℕ} {α β r : ℝ} (hn : 4 ≤ n) (hα : 0 < α) (hβ : 0 < β)
    (hr0 : 0 < r) (hr1 : r < 1)
    (hquart : 1 - (4 + α) * r + (6 + 2 * α + β) * r ^ 2 - (4 + α) * r ^ 3 + r ^ 4 = 0)
    (xs : Fin n → ℝ)
    (hxs : (A n ^ 4 + α • (A n ^ 2) + β • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ xs =
      bhatPure n α β r) :
    eucNorm (xhatPure n r - xs) ≤ ((7 + α) / β) * r ^ n := by
  let M : Matrix (Fin n) (Fin n) ℝ := A n ^ 4 + α • (A n ^ 2) + β • 1
  have hM_q : ∀ v, β * normSq v ≤ dotProduct v (M *ᵥ v) := fun v => by
    have : dotProduct v (M *ᵥ v) = dotProduct v ((A n ^ 4) *ᵥ v) +
        α * dotProduct v ((A n ^ 2) *ᵥ v) + β * normSq v := by
      simp [M, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, normSq_eq_dot]
    rw [this]; linarith [A4_posSemidef_quad v, mul_nonneg hα.le (A2_posSemidef_quad v)]
  obtain ⟨_, hnorm⟩ := spd_solve_unique hβ hM_q
  have hres : ∀ i : Fin n, (M *ᵥ (xhatPure n r - xs)) i =
      if i.val = n - 2 then -(r ^ (n + 1))
      else if i.val = n - 1 then -(r ^ n) + (4 + α) * r ^ (n + 1) - r ^ (n + 2)
      else 0 := fun i => by
    rw [Matrix.mulVec_sub, Pi.sub_apply, hxs]
    simp only [M, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [A4_mulVec_apply hn, A2_mulVec_apply]
    simp only [xhatPure, bhatPure]
    by_cases h0 : i.val = 0
    · rw [if_pos h0, if_pos h0, if_pos h0, dif_neg (by omega), dif_pos (by omega),
        if_neg (by omega), if_neg (by omega), h0]
      ring
    · rw [if_neg h0, if_neg h0, if_neg h0]
      by_cases h1 : i.val = 1
      · rw [dif_pos h1, if_pos h1, dif_pos (by omega : 0 < i.val), dif_pos (by omega : i.val + 1 < n),
          if_neg (by omega), if_neg (by omega), h1]
        norm_num; linear_combination hquart
      · rw [dif_neg h1, if_neg h1, dif_pos (by omega : 0 < i.val)]
        by_cases h2 : i.val + 2 < n
        · rw [dif_pos h2, dif_pos (by omega), if_neg (by omega), if_neg (by omega)]
          have p1 : i.val - 2 + 1 = i.val - 1 := by omega
          have p2 : i.val - 1 + 1 = i.val := by omega
          have p3 : i.val + 1 + 1 = i.val + 2 := by omega
          have p4 : i.val + 2 + 1 = i.val + 3 := by omega
          rw [p1, p2, p3, p4]
          have hfac : r ^ (i.val - 1) * (1 - (4 + α) * r + (6 + 2 * α + β) * r ^ 2 -
              (4 + α) * r ^ 3 + r ^ 4) = 0 := by rw [hquart, mul_zero]
          have hp0 : r ^ i.val = r ^ (i.val - 1) * r := by rw [← pow_succ]; congr 1; omega
          have hp1 : r ^ (i.val + 1) = r ^ (i.val - 1) * r ^ 2 := by rw [← pow_add]; congr 1; omega
          have hp2 : r ^ (i.val + 2) = r ^ (i.val - 1) * r ^ 3 := by rw [← pow_add]; congr 1; omega
          have hp3 : r ^ (i.val + 3) = r ^ (i.val - 1) * r ^ 4 := by rw [← pow_add]; congr 1; omega
          rw [hp3, hp2, hp1, hp0]; linear_combination hfac
        · rw [dif_neg h2]
          by_cases h3 : i.val + 1 < n
          · rw [dif_pos h3, dif_pos h3, if_pos (by omega)]
            have p1 : i.val - 2 + 1 = i.val - 1 := by omega
            have p2 : i.val - 1 + 1 = i.val := by omega
            have p3 : i.val + 1 + 1 = n := by omega
            have hni : i.val + 1 = n - 1 := by omega
            rw [p1, p2, p3]
            have hfac : r ^ (i.val - 1) * (1 - (4 + α) * r + (6 + 2 * α + β) * r ^ 2 -
                (4 + α) * r ^ 3 + r ^ 4) = 0 := by rw [hquart, mul_zero]
            have hp0 : r ^ i.val = r ^ (i.val - 1) * r := by rw [← pow_succ]; congr 1; omega
            have hp1 : r ^ (n - 1) = r ^ (i.val - 1) * r ^ 2 := by rw [← pow_add]; congr 1; omega
            have hp2 : r ^ n = r ^ (i.val - 1) * r ^ 3 := by rw [← pow_add]; congr 1; omega
            have hp3 : r ^ (n + 1) = r ^ (i.val - 1) * r ^ 4 := by rw [← pow_add]; congr 1; omega
            rw [hni, hp3, hp2, hp1, hp0]; linear_combination hfac
          · rw [dif_neg h3, dif_neg h3, if_neg (by omega), if_pos (by omega)]
            have p1 : i.val - 2 + 1 = i.val - 1 := by omega
            have p2 : i.val - 1 + 1 = i.val := by omega
            have hni : i.val + 1 = n := by omega
            rw [p1, p2, hni]
            have hfac : r ^ (i.val - 1) * (1 - (4 + α) * r + (6 + 2 * α + β) * r ^ 2 -
                (4 + α) * r ^ 3 + r ^ 4) = 0 := by rw [hquart, mul_zero]
            have hp0 : r ^ i.val = r ^ (i.val - 1) * r := by rw [← pow_succ]; congr 1; omega
            have hp1 : r ^ n = r ^ (i.val - 1) * r ^ 2 := by rw [← pow_add]; congr 1; omega
            have hp2 : r ^ (n + 1) = r ^ (i.val - 1) * r ^ 3 := by rw [← pow_add]; congr 1; omega
            have hp3 : r ^ (n + 2) = r ^ (i.val - 1) * r ^ 4 := by rw [← pow_add]; congr 1; omega
            rw [hp3, hp2, hp1, hp0]; linear_combination hfac
  have hns_le : normSq (M *ᵥ (xhatPure n r - xs)) ≤ ((7 + α) * r ^ n) ^ 2 := by
    let i1 : Fin n := ⟨n - 2, by omega⟩
    let i2 : Fin n := ⟨n - 1, by omega⟩
    have hne : i1 ≠ i2 := fun h => by have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
    have hsum : normSq (M *ᵥ (xhatPure n r - xs)) =
        (-(r ^ (n + 1))) ^ 2 + (-(r ^ n) + (4 + α) * r ^ (n + 1) - r ^ (n + 2)) ^ 2 := by
      simp only [normSq, hres]
      have hsub : (∑ i : Fin n, (if i.val = n - 2 then -(r ^ (n + 1))
          else if i.val = n - 1 then -(r ^ n) + (4 + α) * r ^ (n + 1) - r ^ (n + 2) else 0) ^ 2) =
          ∑ i ∈ ({i1, i2} : Finset (Fin n)), (if i.val = n - 2 then -(r ^ (n + 1))
          else if i.val = n - 1 then -(r ^ n) + (4 + α) * r ^ (n + 1) - r ^ (n + 2) else 0) ^ 2 := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rw [if_neg (fun h => hi.1 (Fin.ext h)), if_neg (fun h => hi.2 (Fin.ext h)), zero_pow two_ne_zero]
      rw [hsub, Finset.sum_pair hne]
      simp [i1, i2, show n - 1 ≠ n - 2 by omega]
    rw [hsum]
    have h1 : |-(r ^ (n + 1))| ≤ r ^ n := by
      rw [abs_neg, abs_of_nonneg (pow_nonneg hr0.le _), pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hr0.le _) hr1.le
    have h2 : |-(r ^ n) + (4 + α) * r ^ (n + 1) - r ^ (n + 2)| ≤ (6 + α) * r ^ n := by
      rw [abs_le]
      have hle1 : r ^ (n + 1) ≤ r ^ n := by rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hr0.le _) hr1.le
      have hle2 : r ^ (n + 2) ≤ r ^ n := by
        calc r ^ (n + 2) = r ^ (n + 1) * r := pow_succ _ _
          _ ≤ r ^ (n + 1) := mul_le_of_le_one_right (pow_nonneg hr0.le _) hr1.le
          _ ≤ r ^ n := hle1
      constructor <;> nlinarith [pow_nonneg hr0.le n, pow_nonneg hr0.le (n + 1), pow_nonneg hr0.le (n + 2)]
    have h1sq : (-(r ^ (n + 1))) ^ 2 ≤ (r ^ n) ^ 2 := by
      rw [← sq_abs (-(r ^ (n + 1)))]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h2sq : (-(r ^ n) + (4 + α) * r ^ (n + 1) - r ^ (n + 2)) ^ 2 ≤ ((6 + α) * r ^ n) ^ 2 := by
      rw [← sq_abs (-(r ^ n) + (4 + α) * r ^ (n + 1) - r ^ (n + 2))]
      exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    nlinarith [sq_nonneg (r ^ n)]
  have hrm_norm : eucNorm (M *ᵥ (xhatPure n r - xs)) ≤ (7 + α) * r ^ n := by
    have hsq : eucNorm (M *ᵥ (xhatPure n r - xs)) ^ 2 ≤ ((7 + α) * r ^ n) ^ 2 := by
      rw [eucNorm_sq]; exact hns_le
    nlinarith [eucNorm_nonneg (M *ᵥ (xhatPure n r - xs)), mul_nonneg (by linarith : 0 ≤ 7 + α) (pow_nonneg hr0.le n)]
  calc eucNorm (xhatPure n r - xs) ≤ β⁻¹ * eucNorm (M *ᵥ (xhatPure n r - xs)) := hnorm _
    _ ≤ β⁻¹ * ((7 + α) * r ^ n) := mul_le_mul_of_nonneg_left hrm_norm (inv_nonneg.mpr hβ.le)
    _ = ((7 + α) / β) * r ^ n := by field_simp [hβ.ne']

lemma part4_tail {n k : ℕ} {μx α β r g ε : ℝ} {xs xt : Fin n → ℝ}
    (hn : 4 ≤ n) (hμx : 0 < μx) (hα : 0 < α) (hβ : 0 < β) (hr0 : 0 < r) (hr1 : r < 1)
    (h2kn : 2 * k ≤ n)
    (hqn : r ^ ((n : ℝ) / 2 - 1) ≤ β / (4 * Real.sqrt 2 * (7 + α)))
    (hxs : (A n ^ 4 + α • (A n ^ 2) + β • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ xs =
      bhatPure n α β r)
    (herr : eucNorm (xhatPure n r - xs) ≤ ((7 + α) / β) * r ^ n)
    (hxt : ∀ i : Fin n, k ≤ i.val → xt i = 0)
    (hgap_val : (μx / 2) * normSq (xt - xs) ≤ g) :
    r ^ (2 * k) * (normSq xs / 16) ≤ normSq (xt - xs) ∧
    r ^ (2 * k) * (μx * normSq xs / 32) ≤ g ∧
    (0 < ε → g ≤ ε →
      (1 / 2) * (Real.log (μx * normSq xs / (32 * ε)) / Real.log r⁻¹) ≤ (k : ℝ)) := by
  have herr' : eucNorm (xhatPure n r - xs) ≤ (r ^ k / (4 * Real.sqrt 2)) * eucNorm (xhatPure n r) := by
    have hxhat_ge : r ≤ eucNorm (xhatPure n r) := by
      have h0 := Finset.single_le_sum (fun j _ => sq_nonneg (xhatPure n r j))
        (Finset.mem_univ (⟨0, by omega⟩ : Fin n))
      simp only [xhatPure, zero_add, pow_one] at h0
      have hsq : r ^ 2 ≤ eucNorm (xhatPure n r) ^ 2 := by rw [eucNorm_sq]; exact h0
      exact le_of_sq_le_sq hsq (eucNorm_nonneg (xhatPure n r))
    have hsplit : r ^ n = r ^ ((n : ℝ) / 2 - 1) * r ^ ((n : ℝ) / 2) * r := by
      calc r ^ n = r ^ (n : ℝ) := (Real.rpow_natCast r n).symm
        _ = r ^ (((n : ℝ) / 2 - 1) + ((n : ℝ) / 2) + 1) := by congr 1; ring
        _ = r ^ ((n : ℝ) / 2 - 1) * r ^ ((n : ℝ) / 2) * r ^ (1 : ℝ) := by
            rw [Real.rpow_add hr0, Real.rpow_add hr0]
        _ = r ^ ((n : ℝ) / 2 - 1) * r ^ ((n : ℝ) / 2) * r := by rw [Real.rpow_one]
    have hrk : r ^ ((n : ℝ) / 2) ≤ r ^ k := by
      rw [← Real.rpow_natCast r k]
      exact Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le (by
        have : (2 * k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2kn
        linarith)
    have hcoef : ((7 + α) / β) * r ^ ((n : ℝ) / 2 - 1) ≤ 1 / (4 * Real.sqrt 2) := by
      calc ((7 + α) / β) * r ^ ((n : ℝ) / 2 - 1)
          ≤ ((7 + α) / β) * (β / (4 * Real.sqrt 2 * (7 + α))) :=
            mul_le_mul_of_nonneg_left hqn (by positivity)
        _ = 1 / (4 * Real.sqrt 2) := by field_simp [hβ.ne', (by linarith : 7 + α ≠ 0)]
    calc eucNorm (xhatPure n r - xs)
        ≤ ((7 + α) / β) * r ^ n := herr
      _ = (((7 + α) / β) * r ^ ((n : ℝ) / 2 - 1)) * r ^ ((n : ℝ) / 2) * r := by
          rw [hsplit]; ring
      _ ≤ (1 / (4 * Real.sqrt 2)) * r ^ k * eucNorm (xhatPure n r) :=
          mul_le_mul (mul_le_mul hcoef hrk (Real.rpow_nonneg hr0.le _) (by positivity))
            hxhat_ge hr0.le (by positivity)
      _ = (r ^ k / (4 * Real.sqrt 2)) * eucNorm (xhatPure n r) := by ring
  have hd_lb := distance_lower_from_approx hr0 hr1 h2kn (by omega) one_pos xs (xhatPure n r) xt
    (fun j => by simp [xhatPure]) hxt herr'
  have hg_lb : r ^ (2 * k) * (μx * normSq xs / 32) ≤ g := by nlinarith
  refine ⟨hd_lb, hg_lb, fun hε hgε => ?_⟩
  have hlog_r_pos : 0 < Real.log r⁻¹ := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hr0, hr1⟩)
  have hxs_ne : xs ≠ 0 := fun h0 => by
    have := congrFun hxs ⟨1, by omega⟩
    simp [h0, bhatPure] at this; linarith
  have hns_pos : 0 < normSq xs := by
    by_contra hc; push Not at hc
    have h0 : normSq xs = 0 := le_antisymm hc (normSq_nonneg xs)
    apply hxs_ne; ext i
    have := Finset.single_le_sum (fun j _ => sq_nonneg (xs j)) (Finset.mem_univ i)
    dsimp [normSq] at h0; exact sq_eq_zero_iff.mp (by linarith [sq_nonneg (xs i)])
  have hpos : 0 < μx * normSq xs / (32 * ε) := by positivity
  have hle : μx * normSq xs / (32 * ε) ≤ (r⁻¹) ^ (2 * k) := by
    have h1 : r ^ (2 * k) * (μx * normSq xs / 32) ≤ ε := le_trans hg_lb hgε
    rw [inv_pow, div_le_iff₀ (by positivity : 0 < 32 * ε), inv_mul_eq_div,
      le_div_iff₀ (pow_pos hr0 (2 * k))]
    linarith
  have hln := Real.log_le_log hpos hle
  rw [Real.log_pow] at hln
  have hdiv : Real.log (μx * normSq xs / (32 * ε)) / Real.log r⁻¹ ≤ (2 * k : ℝ) := by
    rw [div_le_iff₀ hlog_r_pos]; push_cast at hln; linarith
  linarith

end Arxiv191207481Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_07481_c2.main := by
  open Matrix OMA.S_arxiv_1912_07481_c2 Arxiv191207481Proof in
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  · -- Part 1a: zero-chain property
    intro n k v hk1 hkn hv
    exact A_zero_chain v hk1 hkn hv
  · -- Part 1b: Lemma 3.3
    intro n α hn hα
    exact part1_lemma33 hn hα
  · -- Part 2: proximal class properties, Theorem 3.1, and Remark 3.2
    intro n k μx μy Lxy hμx hμy hLxy
    dsimp only
    refine ⟨A_isSymm n, A_norm_le_two, fun hn hk1 hmn hqn => ?_⟩
    set α := 4 * μx * μy / Lxy ^ 2
    set q0 := q α
    have hα : 0 < α := by positivity
    obtain ⟨hq0, hq1, hqeq, _⟩ := q_props hα
    obtain ⟨xs, ys, hys, hsaddle, hgap_lb⟩ := Fprox_saddle_and_gap hμx hμy hLxy hn
    refine ⟨xs, ys, hsaddle, hys, fun xt yt g ε hyt hgap => ?_⟩
    have herr := prox_err_hyp hμx hμy hLxy hn hmn hqn ys hys
    have hd_s := distance_lower_from_approx_strong hq0 hq1 hmn hn
      (div_pos one_pos (by linarith : 0 < 1 - q0))
      ys (yhat n α) yt (fun j => by simp [yhat, div_eq_inv_mul, q0]) hyt herr
    have hd_lb : q0 ^ (2 * ((k + 1) / 2)) * (normSq ys / 16) ≤ normSq (yt - ys) := by
      nlinarith [pow_nonneg hq0.le (2 * ((k + 1) / 2)), normSq_nonneg ys]
    have hg_lb : q0 ^ (2 * ((k + 1) / 2)) * (μy * normSq ys / 32) ≤ g := by
      have := hgap_lb xt yt g hgap; nlinarith
    have heven_or : (Even k ∨ (1 : ℝ) / 2 ≤ q0) →
        q0 ^ k * (normSq ys / 16) ≤ normSq (yt - ys) ∧
        q0 ^ k * (μy * normSq ys / 32) ≤ g := fun h => by
      rcases h with he | hqge
      · have hke : 2 * ((k + 1) / 2) = k := by rcases he with ⟨m, rfl⟩; omega
        rw [hke] at hd_lb hg_lb; exact ⟨hd_lb, hg_lb⟩
      · by_cases he : Even k
        · have hke : 2 * ((k + 1) / 2) = k := by rcases he with ⟨m, rfl⟩; omega
          rw [hke] at hd_lb hg_lb; exact ⟨hd_lb, hg_lb⟩
        · have hko : 2 * ((k + 1) / 2) = k + 1 := by
            rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
            · exact absurd ⟨m, hm⟩ he
            · omega
          rw [hko] at hd_s
          have hpow : q0 ^ (k + 1) = q0 ^ k * q0 := pow_succ q0 k
          rw [hpow] at hd_s
          have hd_k : q0 ^ k * (normSq ys / 16) ≤ normSq (yt - ys) := by
            nlinarith [mul_nonneg (pow_nonneg hq0.le k) (normSq_nonneg ys)]
          have hg_k : q0 ^ k * (μy * normSq ys / 32) ≤ g := by
            have := hgap_lb xt yt g hgap; nlinarith
          exact ⟨hd_k, hg_k⟩
    refine ⟨hd_lb, hg_lb, heven_or, fun hε hgε => ?_⟩
    have hlog_q_pos : 0 < Real.log q0⁻¹ := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hq0, hq1⟩)
    have hlog_k1 : Real.log (μy * normSq ys / (32 * ε)) / Real.log q0⁻¹ ≤ (k + 1 : ℝ) := by
      rw [div_le_iff₀ hlog_q_pos]
      have hpos : 0 < μy * normSq ys / (32 * ε) := by
        have hys_ne : ys ≠ 0 := fun h => by
          have := congrFun hys ⟨0, hn⟩; simp [h, e1] at this
        have hns_pos : 0 < normSq ys := by
          by_contra hc; push Not at hc
          have h0 : normSq ys = 0 := le_antisymm hc (normSq_nonneg ys)
          apply hys_ne; ext i
          have := Finset.single_le_sum (fun j _ => sq_nonneg (ys j)) (Finset.mem_univ i)
          dsimp [normSq] at h0; exact sq_eq_zero_iff.mp (by linarith [sq_nonneg (ys i)])
        positivity
      have hle : μy * normSq ys / (32 * ε) ≤ (q0⁻¹) ^ (2 * ((k + 1) / 2)) := by
        have h1 : q0 ^ (2 * ((k + 1) / 2)) * (μy * normSq ys / 32) ≤ ε := le_trans hg_lb hgε
        rw [inv_pow, div_le_iff₀ (by positivity : 0 < 32 * ε), inv_mul_eq_div,
          le_div_iff₀ (pow_pos hq0 (2 * ((k + 1) / 2)))]
        linarith
      have hln := Real.log_le_log hpos hle
      rw [Real.log_pow] at hln
      have hk_le : ((2 * ((k + 1) / 2) : ℕ) : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast (by omega : 2 * ((k + 1) / 2) ≤ k + 1)
      nlinarith
    have hlog_k : (Even k ∨ (1 : ℝ) / 2 ≤ q0) →
        Real.log (μy * normSq ys / (32 * ε)) / Real.log q0⁻¹ ≤ (k : ℝ) := fun h => by
      have hg_k := (heven_or h).2
      rw [div_le_iff₀ hlog_q_pos]
      have hpos : 0 < μy * normSq ys / (32 * ε) := by
        have hys_ne : ys ≠ 0 := fun h0 => by
          have := congrFun hys ⟨0, hn⟩; simp [h0, e1] at this
        have hns_pos : 0 < normSq ys := by
          by_contra hc; push Not at hc
          have h0 : normSq ys = 0 := le_antisymm hc (normSq_nonneg ys)
          apply hys_ne; ext i
          have := Finset.single_le_sum (fun j _ => sq_nonneg (ys j)) (Finset.mem_univ i)
          dsimp [normSq] at h0; exact sq_eq_zero_iff.mp (by linarith [sq_nonneg (ys i)])
        positivity
      have hle : μy * normSq ys / (32 * ε) ≤ (q0⁻¹) ^ k := by
        have h1 : q0 ^ k * (μy * normSq ys / 32) ≤ ε := le_trans hg_k hgε
        rw [inv_pow, div_le_iff₀ (by positivity : 0 < 32 * ε), inv_mul_eq_div,
          le_div_iff₀ (pow_pos hq0 k)]
        linarith
      have hln := Real.log_le_log hpos hle
      rw [Real.log_pow] at hln; linarith
    have hrate : μx * μy ≤ Lxy ^ 2 →
        (1 / (2 * (1 + Real.sqrt 2))) * Real.sqrt (Lxy ^ 2 / (μx * μy)) ≤ 1 / Real.log q0⁻¹ := fun hrle => by
      set r := μx * μy / Lxy ^ 2
      have hr0 : 0 < r := by positivity
      have hr1 : r ≤ 1 := (div_le_one (by positivity)).mpr hrle
      have hα_r : α = 4 * r := by dsimp [α, r]; ring
      have hq_inv : q0⁻¹ = 1 + 2 * r + 2 * Real.sqrt (r ^ 2 + r) := by
        have hq_eq : q0 = 1 + 2 * r - 2 * Real.sqrt (r ^ 2 + r) := by
          dsimp [q0, q]; rw [hα_r]
          have : (2 + 4 * r) ^ 2 - 4 = 16 * (r ^ 2 + r) := by ring
          rw [this, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16),
            show Real.sqrt 16 = 4 by norm_num]; ring
        rw [hq_eq]
        exact inv_eq_of_mul_eq_one_right (by
          have hs := Real.sq_sqrt (by positivity : 0 ≤ r ^ 2 + r); nlinarith)
      have hlog_ub : Real.log q0⁻¹ ≤ 2 * (1 + Real.sqrt 2) * Real.sqrt r := by
        have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hq0)
        rw [hq_inv] at h1 ⊢
        have hsr : r ≤ Real.sqrt r := by
          have := Real.sq_sqrt hr0.le; nlinarith [Real.sqrt_nonneg r]
        have hs2r : Real.sqrt (r ^ 2 + r) ≤ Real.sqrt 2 * Real.sqrt r := by
          rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
          exact Real.sqrt_le_sqrt (by nlinarith)
        linarith
      have hs_inv : Real.sqrt (Lxy ^ 2 / (μx * μy)) = (Real.sqrt r)⁻¹ := by
        rw [show Lxy ^ 2 / (μx * μy) = r⁻¹ by dsimp [r]; field_simp, Real.sqrt_inv]
      rw [hs_inv]
      have hsr_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
      rw [show (1 / (2 * (1 + Real.sqrt 2))) * (Real.sqrt r)⁻¹ = 1 / (2 * (1 + Real.sqrt 2) * Real.sqrt r) by
        field_simp]
      exact one_div_le_one_div_of_le hlog_q_pos hlog_ub
    exact ⟨hlog_k1, hlog_k, hrate⟩
  · -- Part 3a: Lemma A.1 (Xu Lemma 3.1)
    intro n X Xbar xbar hlt
    exact lemma_yyx X Xbar xbar hlt
  · -- Part 3b: Theorem 3.2 (adversary rotation for general proximal)
    intro n k μx μy Lxy γ σ Au Av Ax Ay hμx hμy hLxy _ _ hk1 hkn hqn
    exact part3_gen_prox μx μy Lxy γ σ Au Av Ax Ay hμx hμy hLxy hk1 hkn hqn
  · -- Part 4: Pure first-order class
    intro n k μx μy Lx Ly Lxy hμx hLx hμy hLy hLxy
    dsimp only
    obtain ⟨hα, hβ, r, hlo, hhi, hquart⟩ := root_estimation hμx hLx hμy hLy hLxy
    refine ⟨hα, hβ, r, hlo, hhi, hquart, fun hn => ?_⟩
    set Bx := (Lx - μx) / 4
    set By := (Ly - μy) / 4
    let Ainv : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if i.val + j.val ≤ n - 1 then 1 else 0
    let b : Fin n → ℝ := (2 * Bx * By / Lxy) • (Ainv *ᵥ bhatPure n (alphaPure μx μy Lx Ly Lxy) (betaPure μx μy Lx Ly) r)
    have hBx : 0 < Bx := by dsimp [Bx]; linarith
    have hBy : 0 < By := by dsimp [By]; linarith
    have hAAi : A n * Ainv = 1 := A_mul_Ainv
    obtain ⟨xs, ys, hxs_raw, hsaddle, hgap_lb⟩ := Fpure_saddle_and_gap hμx hLx hμy hLy hLxy b
    have hxs : (A n ^ 4 + alphaPure μx μy Lx Ly Lxy • (A n ^ 2) +
        betaPure μx μy Lx Ly • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ xs =
        bhatPure n (alphaPure μx μy Lx Ly Lxy) (betaPure μx μy Lx Ly) r := by
      rw [hxs_raw]; dsimp only [b]
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hAAi, Matrix.one_mulVec, smul_smul]
      have : Lxy / (2 * Bx * By) * (2 * Bx * By / Lxy) = 1 := by field_simp [hBx.ne', hBy.ne', hLxy.ne']
      rw [this, one_smul]
    have hS_gt2 : 2 < Lx / μx + Lxy ^ 2 / (μx * μy) + Ly / μy := by
      have h1 : 1 < Lx / μx := (one_lt_div hμx).mpr hLx
      have h2 : 1 < Ly / μy := (one_lt_div hμy).mpr hLy
      have h3 : 0 < Lxy ^ 2 / (μx * μy) := by positivity
      linarith
    have hr0 : 0 < r := by
      have hd : 1 < 1 / 2 + Real.sqrt (Lx / μx + Lxy ^ 2 / (μx * μy) + Ly / μy) / (2 * Real.sqrt 2) := by
        have h1 : 2 < Lx / μx + Lxy ^ 2 / (μx * μy) + Ly / μy := hS_gt2
        have h2 : Real.sqrt 2 < Real.sqrt (Lx / μx + Lxy ^ 2 / (μx * μy) + Ly / μy) :=
          Real.sqrt_lt_sqrt (by norm_num) h1
        have hs2 : 0 < Real.sqrt 2 := by positivity
        have : 1 / 2 < Real.sqrt (Lx / μx + Lxy ^ 2 / (μx * μy) + Ly / μy) / (2 * Real.sqrt 2) := by
          rw [lt_div_iff₀ (by positivity)]; linarith
        linarith
      have : (1 / 2 + Real.sqrt (Lx / μx + Lxy ^ 2 / (μx * μy) + Ly / μy) / (2 * Real.sqrt 2))⁻¹ < 1 :=
        inv_lt_one_of_one_lt₀ hd
      linarith [hlo]
    have hr1 : r < 1 := by
      have : 0 < (1 / 2 + Real.sqrt (Lx / μx + Lxy ^ 2 / (μx * μy) + Ly / μy - 1) / 2)⁻¹ := by
        apply inv_pos.mpr; positivity
      linarith [hhi]
    have herr := apxsolu_pure hn hα hβ hr0 hr1 hquart xs hxs
    refine ⟨hAAi, xs, ys, hsaddle, hxs, herr, fun _hk1 h2kn hqn xt yt g ε hxt hgap => ?_⟩
    exact part4_tail hn hμx hα hβ hr0 hr1 h2kn hqn hxs herr hxt (hgap_lb xt yt g hgap)
