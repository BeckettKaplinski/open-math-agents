import OMAStatements.S_mo_261512_c2

/-! # Proof of `mo-261512-c2`

Self-contained proof of:
1. `2×2` matrix geometric mean `geomMean A B` (`sqrt2` via Cayley-Hamilton), Schur-complement
   positive semidefiniteness, Loewner maximality (via `Y² ≤ C ⇒ Y ≤ √C` for symmetric `Y` and
   SPD `C`), congruence equivariance, and harmonic/arithmetic mean bounds.
2. Standard `ℤ²`-periodic checkerboard `checker` has `cell2`-measure `1/2`, complement measure `1/2`,
   and is swapped a.e. by the `90°` torus rotation `rot90`.
3. `2D` `L²` Hodge decomposition on `𝕋²`: `G` (the `L²`-closure of smooth periodic gradients) and
   `J(G)` (rotated gradients) are orthogonal to constants and each other, and their orthogonal
   complement is `⊥` (proved directly from `cos`/`sin` test functions and `AddCircle` Fourier
   completeness via Fubini).
4. Existence and uniqueness of the homogenized matrix via parallelogram-law minimization of the
   quadratic Dirichlet energy over `G`, the `5`-line Keller duality proof of `S̄' = 1` when
   `S'(rot90 y) = (S'(y))⁻¹`, the `P ℤ²` lattice change of variables `S(x) = P S'(P⁻¹ x) Pᵀ`,
   and the Keller / Jikov–Kozlov–Oleinik special case `B = (det A) • A⁻¹`.
-/

open OMA.S_mo_261512_c2 MeasureTheory Set Matrix Filter Topology
open scoped ENNReal RealInnerProductSpace Classical

namespace Mo261512Proof

/-! ## Part 1: `2×2` Linear Algebra, `sqrt2`, and `geomMean` -/

private lemma matVec_add (M : Mat2) (u v : Vec2) : matVec M (u + v) = matVec M u + matVec M v := by
  ext i; fin_cases i <;> simp [matVec, mulVec, dotProduct, Fin.sum_univ_two] <;> ring

private lemma matVec_smul (M : Mat2) (c : ℝ) (v : Vec2) : matVec M (c • v) = c • matVec M v := by
  ext i; fin_cases i <;> simp [matVec, mulVec, dotProduct, Fin.sum_univ_two] <;> ring

private lemma matVec_sub (M : Mat2) (u v : Vec2) : matVec M (u - v) = matVec M u - matVec M v := by
  ext i; fin_cases i <;> simp [matVec, mulVec, dotProduct, Fin.sum_univ_two] <;> ring

private lemma matVec_neg (M : Mat2) (v : Vec2) : matVec M (-v) = -matVec M v := by
  ext i; fin_cases i <;> simp [matVec, mulVec, dotProduct, Fin.sum_univ_two] <;> ring

private lemma matVec_one (v : Vec2) : matVec 1 v = v := by
  ext i; simp [matVec]

private lemma matVec_mul (M N : Mat2) (v : Vec2) : matVec (M * N) v = matVec M (matVec N v) := by
  ext i; fin_cases i <;> simp [matVec, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma matVec_smul_mat (c : ℝ) (M : Mat2) (v : Vec2) : matVec (c • M) v = c • matVec M v := by
  ext i; fin_cases i <;> simp [matVec, mulVec, dotProduct, Fin.sum_univ_two] <;> ring

private lemma matVec_sub_mat (M N : Mat2) (v : Vec2) : matVec (M - N) v = matVec M v - matVec N v := by
  ext i; fin_cases i <;> simp [matVec, mulVec, dotProduct, Fin.sum_univ_two] <;> ring

private lemma matVec_add_mat (M N : Mat2) (v : Vec2) : matVec (M + N) v = matVec M v + matVec N v := by
  ext i; fin_cases i <;> simp [matVec, mulVec, dotProduct, Fin.sum_univ_two] <;> ring

private lemma inner_matVec_eq_dot (M : Mat2) (u v : Vec2) :
    inner ℝ (matVec M u) v = v.ofLp ⬝ᵥ M.mulVec u.ofLp := by
  simp [matVec, EuclideanSpace.inner_eq_star_dotProduct]

private lemma inner_matVec_comm_transpose (M : Mat2) (u v : Vec2) :
    inner ℝ (matVec M u) v = inner ℝ u (matVec Mᵀ v) := by
  simp [matVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mulVec, Fin.sum_univ_two]
  ring

private lemma inner_matVec_symm {M : Mat2} (hM : M.IsSymm) (u v : Vec2) :
    inner ℝ (matVec M u) v = inner ℝ u (matVec M v) := by
  rw [inner_matVec_comm_transpose, hM.eq]

private lemma mat2_det_eq (M : Mat2) : M.det = M 0 0 * M 1 1 - M 0 1 * M 1 0 :=
  Matrix.det_fin_two M

private lemma mat2_inv_eq {M : Mat2} (_hd : M.det ≠ 0) :
    M⁻¹ = M.det⁻¹ • !![M 1 1, -M 0 1; -M 1 0, M 0 0] := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two]

private lemma mat2_inv_smul {M : Mat2} {c : ℝ} (hM : IsUnit M.det) (hc : c ≠ 0) :
    (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  have hd : M.det ≠ 0 := isUnit_iff_ne_zero.mp hM
  have hcd : (c • M).det ≠ 0 := by
    rw [Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero 2 hc) hd
  rw [mat2_inv_eq hcd, mat2_inv_eq hd, Matrix.det_smul, Fintype.card_fin]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp [hc, hd]

private lemma mat2_cayley_hamilton (M : Mat2) :
    M * M = (M 0 0 + M 1 1) • M - M.det • (1 : Mat2) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, mat2_det_eq] <;> ring

private lemma mat2_isSymm_iff {M : Mat2} : M.IsSymm ↔ M 0 1 = M 1 0 := by
  constructor
  · intro h; have := congrArg (fun N : Mat2 => N 0 1) h.eq; simpa using this.symm
  · intro h; ext i j; fin_cases i <;> fin_cases j <;> simp [h]

private lemma posDef_iff_isSymm_quad {M : Mat2} :
    M.PosDef ↔ M.IsSymm ∧ ∀ v : Vec2, v ≠ 0 → 0 < inner ℝ (matVec M v) v := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨hH, hpos⟩
    refine ⟨hH.eq, fun v hv => ?_⟩
    rw [inner_matVec_eq_dot]
    exact hpos (by intro h; apply hv; ext i; exact congrFun h i)
  · rintro ⟨hS, hpos⟩
    refine ⟨hS, fun x hx => ?_⟩
    have hv : WithLp.toLp 2 x ≠ 0 := by intro h; apply hx; funext i; exact congrArg (fun w : Vec2 => w i) h
    have := hpos (WithLp.toLp 2 x) hv
    simpa [inner_matVec_eq_dot] using this

private lemma posSemidef_iff_isSymm_quad {M : Mat2} :
    M.PosSemidef ↔ M.IsSymm ∧ ∀ v : Vec2, 0 ≤ inner ℝ (matVec M v) v := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨hH, hnn⟩
    refine ⟨hH.eq, fun v => ?_⟩
    rw [inner_matVec_eq_dot]
    exact hnn v.ofLp
  · rintro ⟨hS, hnn⟩
    refine ⟨hS, fun x => ?_⟩
    have := hnn (WithLp.toLp 2 x)
    simpa [inner_matVec_eq_dot] using this

private lemma posDef_diag_det_pos {M : Mat2} (hM : M.PosDef) :
    0 < M 0 0 ∧ 0 < M 1 1 ∧ 0 < M.det := by
  obtain ⟨hS, hpos⟩ := posDef_iff_isSymm_quad.mp hM
  have hs : M 0 1 = M 1 0 := mat2_isSymm_iff.mp hS
  have h0 : 0 < M 0 0 := by
    have := hpos (WithLp.toLp 2 ![1, 0]) (by intro h; have := congrArg (fun w : Vec2 => w 0) h; norm_num at this)
    simpa [inner_matVec_eq_dot, dotProduct, mulVec, Fin.sum_univ_two] using this
  have h1 : 0 < M 1 1 := by
    have := hpos (WithLp.toLp 2 ![0, 1]) (by intro h; have := congrArg (fun w : Vec2 => w 1) h; norm_num at this)
    simpa [inner_matVec_eq_dot, dotProduct, mulVec, Fin.sum_univ_two] using this
  have hd : 0 < M.det := by
    have hv : WithLp.toLp 2 ![M 1 0, -M 0 0] ≠ 0 := by
      intro h; have := congrArg (fun w : Vec2 => w 1) h; simp at this; linarith
    have := hpos (WithLp.toLp 2 ![M 1 0, -M 0 0]) hv
    simp [inner_matVec_eq_dot, dotProduct, mulVec, Fin.sum_univ_two, hs] at this
    rw [mat2_det_eq, hs]; nlinarith
  exact ⟨h0, h1, hd⟩

private lemma posDef_of_symm_diag_det {M : Mat2} (hS : M.IsSymm) (h0 : 0 < M 0 0) (hd : 0 < M.det) :
    M.PosDef := by
  rw [posDef_iff_isSymm_quad]
  refine ⟨hS, fun v hv => ?_⟩
  have hs : M 0 1 = M 1 0 := mat2_isSymm_iff.mp hS
  rw [mat2_det_eq, hs] at hd
  have hq : inner ℝ (matVec M v) v =
      (M 0 0 * v 0 + M 1 0 * v 1) ^ 2 / M 0 0 + (M 0 0 * M 1 1 - M 1 0 * M 1 0) * (v 1) ^ 2 / M 0 0 := by
    simp [inner_matVec_eq_dot, dotProduct, mulVec, Fin.sum_univ_two, hs]
    field_simp [h0.ne']; ring
  rw [hq]
  by_cases hv1 : v 1 = 0
  · have hv0 : v 0 ≠ 0 := by
      intro h0'; apply hv; ext i; fin_cases i <;> assumption
    simp [hv1]; positivity
  · have h1 : 0 ≤ (M 0 0 * v 0 + M 1 0 * v 1) ^ 2 / M 0 0 := by positivity
    have h2 : 0 < (M 0 0 * M 1 1 - M 1 0 * M 1 0) * (v 1) ^ 2 / M 0 0 := by positivity
    linarith

private lemma posSemidef_of_symm_diag_det {M : Mat2} (hS : M.IsSymm)
    (h0 : 0 ≤ M 0 0) (h1 : 0 ≤ M 1 1) (hd : 0 ≤ M.det) : M.PosSemidef := by
  rw [posSemidef_iff_isSymm_quad]
  refine ⟨hS, fun v => ?_⟩
  have hs : M 0 1 = M 1 0 := mat2_isSymm_iff.mp hS
  rw [mat2_det_eq, hs] at hd
  by_cases h00 : M 0 0 = 0
  · have h10 : M 1 0 = 0 := by nlinarith
    simp [inner_matVec_eq_dot, dotProduct, mulVec, Fin.sum_univ_two, hs, h00, h10]
    nlinarith [sq_nonneg (v 1)]
  · have h0p : 0 < M 0 0 := lt_of_le_of_ne h0 (Ne.symm h00)
    have hq : inner ℝ (matVec M v) v =
        (M 0 0 * v 0 + M 1 0 * v 1) ^ 2 / M 0 0 + (M 0 0 * M 1 1 - M 1 0 * M 1 0) * (v 1) ^ 2 / M 0 0 := by
      simp [inner_matVec_eq_dot, dotProduct, mulVec, Fin.sum_univ_two, hs]
      field_simp [h0p.ne']; ring
    rw [hq]; positivity

private lemma symm_exists_eigenpair {Z : Mat2} (hZ : Z.IsSymm) :
    ∃ (α : ℝ) (w : Vec2), w ≠ 0 ∧ matVec Z w = α • w := by
  have hs : Z 0 1 = Z 1 0 := mat2_isSymm_iff.mp hZ
  let tr : ℝ := Z 0 0 + Z 1 1
  let Δ : ℝ := (Z 0 0 - Z 1 1) ^ 2 + 4 * Z 1 0 ^ 2
  have hΔ : 0 ≤ Δ := by dsimp [Δ]; positivity
  let α : ℝ := (tr - Real.sqrt Δ) / 2
  have hchar : (Z 0 0 - α) * (Z 1 1 - α) = Z 1 0 ^ 2 := by
    have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ
    dsimp [α, tr, Δ] at hsq ⊢; nlinarith
  by_cases hc : Z 1 0 = 0
  · refine ⟨Z 0 0, WithLp.toLp 2 ![1, 0], ?_, ?_⟩
    · intro h; have := congrArg (fun u : Vec2 => u 0) h; norm_num at this
    · ext i; fin_cases i <;> simp [matVec, hs, hc]
  · refine ⟨α, WithLp.toLp 2 ![Z 1 0, α - Z 0 0], ?_, ?_⟩
    · intro h; have := congrArg (fun u : Vec2 => u 0) h; exact hc (by simpa using this)
    · ext i; fin_cases i <;> simp [matVec, hs] <;> nlinarith

private lemma posDef_inv {M : Mat2} (hM : M.PosDef) : M⁻¹.PosDef := by
  obtain ⟨h0, _, hd⟩ := posDef_diag_det_pos hM
  have hS : M.IsSymm := (posDef_iff_isSymm_quad.mp hM).1
  have hs : M 0 1 = M 1 0 := mat2_isSymm_iff.mp hS
  have hSi : M⁻¹.IsSymm := by
    rw [mat2_inv_eq hd.ne', mat2_isSymm_iff]; simp [hs]
  have hdet_i : M⁻¹.det = M.det⁻¹ := by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  rw [posDef_iff_isSymm_quad]
  refine ⟨hSi, fun v hv => ?_⟩
  have hinv_r : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hd.ne')
  have hne : matVec M⁻¹ v ≠ 0 := by
    intro h0'; apply hv
    have := congrArg (matVec M) h0'
    rw [← matVec_mul, hinv_r, matVec_one] at this
    simpa [matVec] using this
  have hp := (posDef_iff_isSymm_quad.mp hM).2 (matVec M⁻¹ v) hne
  have heq : inner ℝ (matVec M (matVec M⁻¹ v)) (matVec M⁻¹ v) = inner ℝ (matVec M⁻¹ v) v := by
    rw [← matVec_mul, hinv_r, matVec_one, real_inner_comm]
  rwa [heq] at hp

private lemma posDef_cong {M P : Mat2} (hM : M.PosDef) (hP : IsUnit P.det) :
    (P * M * Pᵀ).PosDef := by
  obtain ⟨hS, hpos⟩ := posDef_iff_isSymm_quad.mp hM
  rw [posDef_iff_isSymm_quad]
  refine ⟨by change (P * M * Pᵀ)ᵀ = P * M * Pᵀ; simp [Matrix.mul_assoc, hS.eq], fun v hv => ?_⟩
  have hne : matVec Pᵀ v ≠ 0 := by
    intro h0'; apply hv
    have hinv : (Pᵀ)⁻¹ * Pᵀ = 1 := Matrix.nonsing_inv_mul Pᵀ (by simpa [det_transpose] using hP)
    have := congrArg (matVec (Pᵀ)⁻¹) h0'
    rw [← matVec_mul, hinv, matVec_one] at this
    simpa [matVec] using this
  have hp := hpos (matVec Pᵀ v) hne
  have heq : inner ℝ (matVec (P * M * Pᵀ) v) v = inner ℝ (matVec M (matVec Pᵀ v)) (matVec Pᵀ v) := by
    rw [Matrix.mul_assoc, matVec_mul, matVec_mul, inner_matVec_comm_transpose]
  rw [heq]; exact hp

private lemma posDef_conj_symm {M Q : Mat2} (hM : M.PosDef) (hQ : Q.IsSymm) (hQu : IsUnit Q.det) :
    (Q * M * Q).PosDef := by
  simpa [hQ.eq] using posDef_cong hM hQu

private lemma posDef_inv_det_unit {M : Mat2} (hM : IsUnit M.det) : IsUnit M⁻¹.det := by
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]; exact hM.inv

private lemma posSemidef_cong {M P : Mat2} (hM : M.PosSemidef) :
    (P * M * Pᵀ).PosSemidef := by
  obtain ⟨hS, hnn⟩ := posSemidef_iff_isSymm_quad.mp hM
  rw [posSemidef_iff_isSymm_quad]
  refine ⟨by change (P * M * Pᵀ)ᵀ = P * M * Pᵀ; simp [Matrix.mul_assoc, hS.eq], fun v => ?_⟩
  have heq : inner ℝ (matVec (P * M * Pᵀ) v) v = inner ℝ (matVec M (matVec Pᵀ v)) (matVec Pᵀ v) := by
    rw [Matrix.mul_assoc, matVec_mul, matVec_mul, inner_matVec_comm_transpose]
  rw [heq]; exact hnn _

private lemma posDef_smul {M : Mat2} {c : ℝ} (hM : M.PosDef) (hc : 0 < c) : (c • M).PosDef := by
  obtain ⟨hS, hpos⟩ := posDef_iff_isSymm_quad.mp hM
  rw [posDef_iff_isSymm_quad]
  refine ⟨by change (c • M)ᵀ = c • M; simp [hS.eq], fun v hv => ?_⟩
  rw [matVec_smul_mat, real_inner_smul_left]; exact mul_pos hc (hpos v hv)

private lemma posDef_add {M N : Mat2} (hM : M.PosDef) (hN : N.PosDef) : (M + N).PosDef := by
  obtain ⟨hSM, hpM⟩ := posDef_iff_isSymm_quad.mp hM
  obtain ⟨hSN, hpN⟩ := posDef_iff_isSymm_quad.mp hN
  rw [posDef_iff_isSymm_quad]
  refine ⟨by change (M + N)ᵀ = M + N; simp [hSM.eq, hSN.eq], fun v hv => ?_⟩
  rw [matVec_add_mat, inner_add_left]; exact add_pos (hpM v hv) (hpN v hv)

private lemma sqrt2_posDef {M : Mat2} (hM : M.PosDef) : (sqrt2 M).PosDef := by
  obtain ⟨h0, h1, hd⟩ := posDef_diag_det_pos hM
  have hS : M.IsSymm := (posDef_iff_isSymm_quad.mp hM).1
  have hs : 0 < Real.sqrt M.det := Real.sqrt_pos.mpr hd
  have hr : 0 < Real.sqrt (M 0 0 + M 1 1 + 2 * Real.sqrt M.det) := Real.sqrt_pos.mpr (by linarith)
  dsimp only [sqrt2]
  exact posDef_smul (posDef_add hM (posDef_smul Matrix.PosDef.one hs)) (inv_pos.mpr hr)

private lemma sqrt2_mul_self {M : Mat2} (hM : M.PosDef) : sqrt2 M * sqrt2 M = M := by
  obtain ⟨h0, h1, hd⟩ := posDef_diag_det_pos hM
  set s := Real.sqrt M.det
  set t := M 0 0 + M 1 1
  have hs : 0 < s := Real.sqrt_pos.mpr hd
  have ht2 : 0 < t + 2 * s := by linarith
  have hs2 : s * s = M.det := Real.mul_self_sqrt hd.le
  have hr2 : Real.sqrt (t + 2 * s) * Real.sqrt (t + 2 * s) = t + 2 * s := Real.mul_self_sqrt ht2.le
  dsimp only [sqrt2]
  change (Real.sqrt (t + 2 * s))⁻¹ • (M + s • 1) * ((Real.sqrt (t + 2 * s))⁻¹ • (M + s • 1)) = M
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← mul_inv, hr2]
  have hexp : (M + s • (1 : Mat2)) * (M + s • (1 : Mat2)) = (t + 2 * s) • M := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, mat2_cayley_hamilton M,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, smul_smul, hs2]
    ext i j; simp [t]; ring
  rw [hexp, smul_smul, inv_mul_cancel₀ ht2.ne', one_smul]

private lemma sqrt2_det {M : Mat2} (hM : M.PosDef) : (sqrt2 M).det = Real.sqrt M.det := by
  have hd_pos : 0 < (sqrt2 M).det := (posDef_diag_det_pos (sqrt2_posDef hM)).2.2
  have hsq : (sqrt2 M).det * (sqrt2 M).det = M.det := by
    rw [← Matrix.det_mul, sqrt2_mul_self hM]
  exact ((Real.sqrt_eq_iff_mul_self_eq (posDef_diag_det_pos hM).2.2.le hd_pos.le).mpr hsq.symm).symm

private lemma sqrt2_unique {M N : Mat2} (hM : M.PosDef) (hN : N.PosDef) (hsq : N * N = M) :
    N = sqrt2 M := by
  obtain ⟨hn0, hn1, hnd⟩ := posDef_diag_det_pos hN
  have hdM : M.det = N.det * N.det := by rw [← hsq, Matrix.det_mul]
  have hs : Real.sqrt M.det = N.det := by
    rw [hdM, Real.sqrt_mul_self hnd.le]
  have hch := mat2_cayley_hamilton N
  rw [hsq] at hch
  have htr_sq : (N 0 0 + N 1 1) ^ 2 = M 0 0 + M 1 1 + 2 * N.det := by
    have h00 := congrArg (fun K : Mat2 => K 0 0) hch
    have h11 := congrArg (fun K : Mat2 => K 1 1) hch
    simp at h00 h11; linarith
  have htr_pos : 0 < N 0 0 + N 1 1 := by linarith
  have htr_eq : N 0 0 + N 1 1 = Real.sqrt (M 0 0 + M 1 1 + 2 * Real.sqrt M.det) := by
    rw [hs, ← htr_sq, Real.sqrt_sq htr_pos.le]
  dsimp only [sqrt2]
  rw [← htr_eq, hs]
  have heq : (N 0 0 + N 1 1) • N = M + N.det • (1 : Mat2) := by
    ext i j
    have hij := congrArg (fun K : Mat2 => K i j) hch
    simp at hij ⊢; linarith
  rw [← heq, smul_smul, inv_mul_cancel₀ htr_pos.ne', one_smul]

private lemma sqrt2_inv {M : Mat2} (hM : M.PosDef) : (sqrt2 M)⁻¹ = sqrt2 M⁻¹ := by
  have h1 : (sqrt2 M)⁻¹.PosDef := posDef_inv (sqrt2_posDef hM)
  have hsq : (sqrt2 M)⁻¹ * (sqrt2 M)⁻¹ = M⁻¹ := by
    rw [← Matrix.mul_inv_rev, sqrt2_mul_self hM]
  exact sqrt2_unique (posDef_inv hM) h1 hsq

private lemma geomMean_posDef {A B : Mat2} (hA : A.PosDef) (hB : B.PosDef) :
    (geomMean A B).PosDef := by
  have hsA : (sqrt2 A).PosDef := sqrt2_posDef hA
  have hSA : (sqrt2 A).IsSymm := (posDef_iff_isSymm_quad.mp hsA).1
  have hSAi : (sqrt2 A)⁻¹.IsSymm := (posDef_iff_isSymm_quad.mp (posDef_inv hsA)).1
  have hdu : IsUnit (sqrt2 A).det := isUnit_iff_ne_zero.mpr (posDef_diag_det_pos hsA).2.2.ne'
  have hC : ((sqrt2 A)⁻¹ * B * (sqrt2 A)⁻¹).PosDef :=
    posDef_conj_symm hB hSAi (posDef_inv_det_unit hdu)
  have hsC := sqrt2_posDef hC
  exact posDef_conj_symm hsC hSA hdu

private lemma posSemidef_fromBlocks_iff {A X B : Mat2} (hA : A.IsSymm) (hX : X.IsSymm) (hB : B.IsSymm) :
    (Matrix.fromBlocks A X X B).PosSemidef ↔
      ∀ u v : Vec2, 0 ≤ inner ℝ (matVec A u) u + 2 * inner ℝ (matVec X v) u + inner ℝ (matVec B v) v := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hH : (Matrix.fromBlocks A X X B).IsHermitian := by
    change (Matrix.fromBlocks A X X B)ᵀ = Matrix.fromBlocks A X X B
    rw [Matrix.fromBlocks_transpose, hA.eq, hX.eq, hB.eq]
  constructor
  · rintro ⟨_, hnn⟩ u v
    have h := hnn (Sum.elim u.ofLp v.ofLp)
    have heq : star (Sum.elim u.ofLp v.ofLp) ⬝ᵥ (Matrix.fromBlocks A X X B).mulVec (Sum.elim u.ofLp v.ofLp) =
        inner ℝ (matVec A u) u + 2 * inner ℝ (matVec X v) u + inner ℝ (matVec B v) v := by
      have hsym : inner ℝ (matVec X u) v = inner ℝ (matVec X v) u := by
        rw [inner_matVec_symm hX, real_inner_comm]
      simp [dotProduct, Matrix.mulVec, Matrix.fromBlocks, Fintype.sum_sum_type,
        inner_matVec_eq_dot, Fin.sum_univ_two] at hsym ⊢
      linarith
    linarith
  · intro hnn
    refine ⟨hH, fun x => ?_⟩
    let u : Vec2 := WithLp.toLp 2 (fun i => x (Sum.inl i))
    let v : Vec2 := WithLp.toLp 2 (fun i => x (Sum.inr i))
    have h := hnn u v
    have hsym : inner ℝ (matVec X u) v = inner ℝ (matVec X v) u := by
      rw [inner_matVec_symm hX, real_inner_comm]
    have heq : star x ⬝ᵥ (Matrix.fromBlocks A X X B).mulVec x =
        inner ℝ (matVec A u) u + 2 * inner ℝ (matVec X v) u + inner ℝ (matVec B v) v := by
      simp [u, v, dotProduct, Matrix.mulVec, Matrix.fromBlocks, Fintype.sum_sum_type,
        inner_matVec_eq_dot, Fin.sum_univ_two] at hsym ⊢
      linarith
    linarith

private lemma geomMean_schur {A B : Mat2} (hA : A.PosDef) (hB : B.PosDef) :
    (Matrix.fromBlocks A (geomMean A B) (geomMean A B) B).PosSemidef := by
  have hSA : (sqrt2 A).IsSymm := (posDef_iff_isSymm_quad.mp (sqrt2_posDef hA)).1
  have hSB : B.IsSymm := (posDef_iff_isSymm_quad.mp hB).1
  have hdu : IsUnit (sqrt2 A).det := isUnit_iff_ne_zero.mpr (posDef_diag_det_pos (sqrt2_posDef hA)).2.2.ne'
  set sA := sqrt2 A
  set C := sA⁻¹ * B * sA⁻¹
  have hC : C.PosDef := by
    have hT : (sA⁻¹).IsSymm := (posDef_iff_isSymm_quad.mp (posDef_inv (sqrt2_posDef hA))).1
    exact posDef_conj_symm hB hT (posDef_inv_det_unit hdu)
  set sC := sqrt2 C
  have hSC : sC.IsSymm := (posDef_iff_isSymm_quad.mp (sqrt2_posDef hC)).1
  have hsA_inv_r : sA * sA⁻¹ = 1 := Matrix.mul_nonsing_inv sA hdu
  have hsA_inv_l : sA⁻¹ * sA = 1 := Matrix.nonsing_inv_mul sA hdu
  have hsA_sq : sA * sA = A := sqrt2_mul_self hA
  have hsC_sq : sC * sC = C := sqrt2_mul_self hC
  have hSG : (geomMean A B).IsSymm := (posDef_iff_isSymm_quad.mp (geomMean_posDef hA hB)).1
  rw [posSemidef_fromBlocks_iff (posDef_iff_isSymm_quad.mp hA).1 hSG hSB]
  intro u v
  let u' : Vec2 := matVec sA u
  let v' : Vec2 := matVec sA v
  have h1 : inner ℝ (matVec A u) u = inner ℝ u' u' := by
    rw [← hsA_sq, matVec_mul, inner_matVec_symm hSA]
  have h2 : inner ℝ (matVec (geomMean A B) v) u = inner ℝ (matVec sC v') u' := by
    change inner ℝ (matVec (sA * sC * sA) v) u = _
    rw [Matrix.mul_assoc, matVec_mul, inner_matVec_symm hSA, matVec_mul]
  have h3 : inner ℝ (matVec B v) v = inner ℝ (matVec sC v') (matVec sC v') := by
    have hBeq : B = sA * C * sA := by
      dsimp only [C]
      calc B = 1 * B * 1 := by simp
        _ = (sA * sA⁻¹) * B * (sA⁻¹ * sA) := by rw [hsA_inv_r, hsA_inv_l]
        _ = sA * (sA⁻¹ * B * sA⁻¹) * sA := by simp only [Matrix.mul_assoc]
    rw [hBeq, Matrix.mul_assoc, matVec_mul, inner_matVec_symm hSA, matVec_mul,
      ← hsC_sq, matVec_mul, inner_matVec_symm hSC]
  rw [h1, h2, h3]
  have hsq : 0 ≤ inner ℝ (u' + matVec sC v') (u' + matVec sC v') := real_inner_self_nonneg
  rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm (matVec sC v') u'] at hsq
  linarith

private lemma geomMean_maximal {A B X : Mat2} (hA : A.PosDef) (hB : B.PosDef)
    (hX : X.IsSymm) (hpsd : (Matrix.fromBlocks A X X B).PosSemidef) :
    (geomMean A B - X).PosSemidef := by
  set sA := sqrt2 A
  have hsA : sA.PosDef := sqrt2_posDef hA
  have hSA : sA.IsSymm := (posDef_iff_isSymm_quad.mp hsA).1
  have hdu : IsUnit sA.det := isUnit_iff_ne_zero.mpr (posDef_diag_det_pos hsA).2.2.ne'
  have hsA_inv_r : sA * sA⁻¹ = 1 := Matrix.mul_nonsing_inv sA hdu
  have hsA_inv_l : sA⁻¹ * sA = 1 := Matrix.nonsing_inv_mul sA hdu
  have hsAi_S : (sA⁻¹).IsSymm := (posDef_iff_isSymm_quad.mp (posDef_inv hsA)).1
  have hsA_sq : sA * sA = A := sqrt2_mul_self hA
  set C := sA⁻¹ * B * sA⁻¹
  have hC : C.PosDef := posDef_conj_symm hB hsAi_S (posDef_inv_det_unit hdu)
  set sC := sqrt2 C
  have hsC : sC.PosDef := sqrt2_posDef hC
  have hsC_S : sC.IsSymm := (posDef_iff_isSymm_quad.mp hsC).1
  have hsC_sq : sC * sC = C := sqrt2_mul_self hC
  set Y := sA⁻¹ * X * sA⁻¹
  have hY_S : Y.IsSymm := by
    change (sA⁻¹ * X * sA⁻¹)ᵀ = sA⁻¹ * X * sA⁻¹
    simp [Matrix.mul_assoc, hsAi_S.eq, hX.eq]
  have hY_sq_le : ∀ w : Vec2, inner ℝ (matVec Y w) (matVec Y w) ≤
      inner ℝ (matVec sC w) (matVec sC w) := fun w => by
    have hnn := (posSemidef_fromBlocks_iff (posDef_iff_isSymm_quad.mp hA).1 hX
      (posDef_iff_isSymm_quad.mp hB).1).mp hpsd
    have h := hnn (-(matVec sA⁻¹ (matVec Y w))) (matVec sA⁻¹ w)
    have ht1 : inner ℝ (matVec A (-(matVec sA⁻¹ (matVec Y w)))) (-(matVec sA⁻¹ (matVec Y w))) =
        inner ℝ (matVec Y w) (matVec Y w) := by
      rw [matVec_neg, inner_neg_left, inner_neg_right, neg_neg, ← hsA_sq, matVec_mul,
        inner_matVec_symm hSA, ← matVec_mul, hsA_inv_r, matVec_one]
    have ht2 : inner ℝ (matVec X (matVec sA⁻¹ w)) (-(matVec sA⁻¹ (matVec Y w))) =
        -inner ℝ (matVec Y w) (matVec Y w) := by
      rw [inner_neg_right, ← inner_matVec_symm hsAi_S, ← matVec_mul, ← matVec_mul]
    have ht3 : inner ℝ (matVec B (matVec sA⁻¹ w)) (matVec sA⁻¹ w) =
        inner ℝ (matVec sC w) (matVec sC w) := by
      rw [← inner_matVec_symm hsAi_S, ← matVec_mul, ← matVec_mul]
      change inner ℝ (matVec C w) w = _
      rw [← hsC_sq, matVec_mul, inner_matVec_symm hsC_S]
    linarith
  have hZ_psd : (sC - Y).PosSemidef := by
    have hZ_S : (sC - Y).IsSymm := by
      change (sC - Y)ᵀ = sC - Y; simp [hsC_S.eq, hY_S.eq]
    have hs : (sC - Y) 0 1 = (sC - Y) 1 0 := mat2_isSymm_iff.mp hZ_S
    have hno_neg : ∀ (μ : ℝ) (u : Vec2), u ≠ 0 → matVec (sC - Y) u = μ • u → 0 ≤ μ := by
      intro μ u hu heq
      by_contra hn; push Not at hn
      have hYu : matVec Y u = matVec sC u - μ • u := by
        have : matVec sC u - matVec Y u = μ • u := by rwa [← matVec_sub_mat]
        exact eq_sub_of_add_eq (by rw [← this]; abel)
      have hnorm : inner ℝ (matVec Y u) (matVec Y u) =
          inner ℝ (matVec sC u) (matVec sC u) - 2 * μ * inner ℝ (matVec sC u) u +
          μ ^ 2 * inner ℝ u u := by
        rw [hYu, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_comm u (matVec sC u)]
        ring
      have h1 : 0 < inner ℝ (matVec sC u) u := (posDef_iff_isSymm_quad.mp hsC).2 u hu
      have h2 : 0 < inner ℝ u u := real_inner_self_pos.mpr hu
      nlinarith [hY_sq_le u]
    set Z := sC - Y
    let tr : ℝ := Z 0 0 + Z 1 1
    let Δ : ℝ := (Z 0 0 - Z 1 1) ^ 2 + 4 * Z 1 0 ^ 2
    have hΔ : 0 ≤ Δ := by dsimp [Δ]; positivity
    let lam1 : ℝ := (tr - Real.sqrt Δ) / 2
    have hlam1 : 0 ≤ lam1 := by
      by_cases hc : Z 1 0 = 0
      · have h0 := hno_neg (Z 0 0) (WithLp.toLp 2 ![1, 0])
          (by intro h; have := congrArg (fun u : Vec2 => u 0) h; norm_num at this)
          (by ext i; fin_cases i <;> simp [Z, matVec, hs, hc])
        have h1 := hno_neg (Z 1 1) (WithLp.toLp 2 ![0, 1])
          (by intro h; have := congrArg (fun u : Vec2 => u 1) h; norm_num at this)
          (by ext i; fin_cases i <;> simp [Z, matVec, hs, hc])
        have hΔ' : Real.sqrt Δ = |Z 0 0 - Z 1 1| := by
          dsimp [Δ]; rw [hc]; simp [Real.sqrt_sq_eq_abs]
        dsimp [lam1, tr]; rw [hΔ']
        by_cases hle : Z 0 0 ≤ Z 1 1
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      · have hch : (Z 0 0 - lam1) * (Z 1 1 - lam1) = Z 1 0 ^ 2 := by
          have hsq := Real.sq_sqrt hΔ; dsimp [lam1, tr, Δ] at hsq ⊢; nlinarith
        exact hno_neg lam1 (WithLp.toLp 2 ![Z 1 0, lam1 - Z 0 0])
          (by intro h; have := congrArg (fun u : Vec2 => u 0) h; exact hc (by simpa using this))
          (by
            have h00 : Z 0 0 = sC 0 0 - Y 0 0 := rfl
            have h11 : Z 1 1 = sC 1 1 - Y 1 1 := rfl
            have h10 : Z 1 0 = sC 1 0 - Y 1 0 := rfl
            rw [h00, h11, h10] at hch
            ext i; fin_cases i <;> simp [Z, matVec, hs] <;> nlinarith)
    have htr_nn : 0 ≤ tr := by
      have hsr : 0 ≤ Real.sqrt Δ := Real.sqrt_nonneg Δ
      dsimp only [lam1] at hlam1; linarith
    have hdet_nn : 0 ≤ Z.det := by
      have hsq := Real.sq_sqrt hΔ
      have : Z.det = lam1 * ((tr + Real.sqrt Δ) / 2) := by
        rw [mat2_det_eq, hs]; dsimp [lam1, tr, Δ] at hsq ⊢; nlinarith
      rw [this]; exact mul_nonneg hlam1 (by linarith [Real.sqrt_nonneg Δ])
    have hd_expand : 0 ≤ Z 0 0 * Z 1 1 - Z 1 0 ^ 2 := by
      rw [mat2_det_eq, hs] at hdet_nn; linarith
    refine posSemidef_of_symm_diag_det hZ_S ?_ ?_ hdet_nn
    · nlinarith [sq_nonneg (Z 1 0)]
    · nlinarith [sq_nonneg (Z 1 0)]
  have heq : geomMean A B - X = sA * (sC - Y) * sA := by
    dsimp only [geomMean, Y]
    rw [Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    calc X = 1 * X * 1 := by simp
      _ = (sA * sA⁻¹) * X * (sA⁻¹ * sA) := by rw [hsA_inv_r, hsA_inv_l]
      _ = sA * (sA⁻¹ * X * sA⁻¹) * sA := by simp only [Matrix.mul_assoc]
  rw [heq]
  simpa [hSA.eq] using posSemidef_cong (P := sA) hZ_psd

private lemma geomMean_inv {A B : Mat2} (hA : A.PosDef) (hB : B.PosDef) :
    (geomMean A B)⁻¹ = geomMean A⁻¹ B⁻¹ := by
  set sA := sqrt2 A
  have hsA : sA.PosDef := sqrt2_posDef hA
  have hdu : IsUnit sA.det := isUnit_iff_ne_zero.mpr (posDef_diag_det_pos hsA).2.2.ne'
  have hsAi_S : (sA⁻¹).IsSymm := (posDef_iff_isSymm_quad.mp (posDef_inv hsA)).1
  set C := sA⁻¹ * B * sA⁻¹
  have hC : C.PosDef := posDef_conj_symm hB hsAi_S (posDef_inv_det_unit hdu)
  have hCi : C⁻¹ = sA * B⁻¹ * sA := by
    dsimp only [C]
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hdu, ← Matrix.mul_assoc]
  dsimp only [geomMean]
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, sqrt2_inv hC, sqrt2_inv hA]
  have hsAi_inv : (sqrt2 A⁻¹)⁻¹ = sA := by
    rw [← sqrt2_inv hA, Matrix.nonsing_inv_nonsing_inv _ hdu]
  rw [hsAi_inv, hCi, ← Matrix.mul_assoc]

private lemma posDef_le_inv {M N : Mat2} (hM : M.PosDef) (hN : N.PosDef)
    (hle : (N - M).PosSemidef) : (M⁻¹ - N⁻¹).PosSemidef := by
  have hdM : IsUnit M.det := isUnit_iff_ne_zero.mpr (posDef_diag_det_pos hM).2.2.ne'
  have hdN : IsUnit N.det := isUnit_iff_ne_zero.mpr (posDef_diag_det_pos hN).2.2.ne'
  have hSM := (posDef_iff_isSymm_quad.mp hM).1
  have hSN := (posDef_iff_isSymm_quad.mp hN).1
  have hSMi := (posDef_iff_isSymm_quad.mp (posDef_inv hM)).1
  have hSNi := (posDef_iff_isSymm_quad.mp (posDef_inv hN)).1
  rw [posSemidef_iff_isSymm_quad]
  refine ⟨by change (M⁻¹ - N⁻¹)ᵀ = M⁻¹ - N⁻¹; simp [hSMi.eq, hSNi.eq], fun v => ?_⟩
  have h1 : inner ℝ (matVec (N - M) (matVec N⁻¹ v)) (matVec N⁻¹ v) ≥ 0 :=
    (posSemidef_iff_isSymm_quad.mp hle).2 (matVec N⁻¹ v)
  have h2 : inner ℝ (matVec M (matVec (M⁻¹ - N⁻¹) v)) (matVec (M⁻¹ - N⁻¹) v) ≥ 0 :=
    (posSemidef_iff_isSymm_quad.mp hM.posSemidef).2 (matVec (M⁻¹ - N⁻¹) v)
  have hexp : inner ℝ (matVec (M⁻¹ - N⁻¹) v) v =
      inner ℝ (matVec (N - M) (matVec N⁻¹ v)) (matVec N⁻¹ v) +
      inner ℝ (matVec M (matVec (M⁻¹ - N⁻¹) v)) (matVec (M⁻¹ - N⁻¹) v) := by
    have hMr : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdM
    have hNr : N * N⁻¹ = 1 := Matrix.mul_nonsing_inv N hdN
    have hl1 : matVec M (matVec (M⁻¹ - N⁻¹) v) = v - matVec M (matVec N⁻¹ v) := by
      rw [matVec_sub_mat, matVec_sub, ← matVec_mul, hMr, matVec_one]
    have hl2 : matVec (N - M) (matVec N⁻¹ v) = v - matVec M (matVec N⁻¹ v) := by
      rw [matVec_sub_mat, ← matVec_mul, hNr, matVec_one]
    rw [hl1, hl2, matVec_sub_mat, inner_sub_left, inner_sub_left, inner_sub_right,
      inner_sub_left, inner_sub_left]
    have hs1 : inner ℝ v (matVec M⁻¹ v) = inner ℝ (matVec M⁻¹ v) v := real_inner_comm _ _
    have hs2 : inner ℝ (matVec M (matVec N⁻¹ v)) (matVec M⁻¹ v) = inner ℝ (matVec N⁻¹ v) v := by
      rw [inner_matVec_symm hSM, ← matVec_mul, hMr, matVec_one]
    have hs3 : inner ℝ (matVec M (matVec N⁻¹ v)) (matVec N⁻¹ v) =
        inner ℝ (matVec N⁻¹ v) (matVec M (matVec N⁻¹ v)) := real_inner_comm _ _
    have hs4 : inner ℝ v (matVec N⁻¹ v) = inner ℝ (matVec N⁻¹ v) v := real_inner_comm _ _
    linarith
  linarith

private lemma geomMean_bounds {A B : Mat2} (hA : A.PosDef) (hB : B.PosDef) :
    (geomMean A B - (2 : ℝ) • (A⁻¹ + B⁻¹)⁻¹).PosSemidef ∧
    ((2 : ℝ)⁻¹ • (A + B) - geomMean A B).PosSemidef := by
  have hup : ∀ X Y : Mat2, X.PosDef → Y.PosDef →
      ((2 : ℝ)⁻¹ • (X + Y) - geomMean X Y).PosSemidef := fun X Y hX hY => by
    have hSX := (posDef_iff_isSymm_quad.mp hX).1
    have hSY := (posDef_iff_isSymm_quad.mp hY).1
    have hSG := (posDef_iff_isSymm_quad.mp (geomMean_posDef hX hY)).1
    have hnn := (posSemidef_fromBlocks_iff hSX hSG hSY).mp (geomMean_schur hX hY)
    rw [posSemidef_iff_isSymm_quad]
    refine ⟨by change ((2 : ℝ)⁻¹ • (X + Y) - geomMean X Y)ᵀ = _; simp [hSX.eq, hSY.eq, hSG.eq],
      fun v => ?_⟩
    have h := hnn v (-v)
    rw [matVec_neg, matVec_neg, inner_neg_left, inner_neg_left, inner_neg_right, neg_neg] at h
    rw [matVec_sub_mat, matVec_smul_mat, matVec_add_mat, inner_sub_left, real_inner_smul_left, inner_add_left]
    linarith
  refine ⟨?_, hup A B hA hB⟩
  have hAi := posDef_inv hA
  have hBi := posDef_inv hB
  have h1 := hup A⁻¹ B⁻¹ hAi hBi
  rw [← geomMean_inv hA hB] at h1
  have hGi := posDef_inv (geomMean_posDef hA hB)
  have hH := posDef_smul (posDef_add hAi hBi) (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
  have h2 := posDef_le_inv hGi hH h1
  have hdG := (posDef_diag_det_pos (geomMean_posDef hA hB)).2.2.ne'
  have hGinv : (geomMean A B)⁻¹⁻¹ = geomMean A B :=
    Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdG)
  have hHinv : ((2 : ℝ)⁻¹ • (A⁻¹ + B⁻¹))⁻¹ = (2 : ℝ) • (A⁻¹ + B⁻¹)⁻¹ := by
    rw [mat2_inv_smul (isUnit_iff_ne_zero.mpr (posDef_diag_det_pos (posDef_add hAi hBi)).2.2.ne')
      (by norm_num : (2 : ℝ)⁻¹ ≠ 0), inv_inv]
  rwa [hGinv, hHinv] at h2

private lemma geomMean_unique_max {A B G : Mat2} (hA : A.PosDef) (hB : B.PosDef) (hG : G.IsSymm)
    (hschur : (Matrix.fromBlocks A G G B).PosSemidef)
    (hmax : ∀ X : Mat2, X.IsSymm → (Matrix.fromBlocks A X X B).PosSemidef → (G - X).PosSemidef) :
    G = geomMean A B := by
  have h1 := geomMean_maximal hA hB hG hschur
  have h2 := hmax (geomMean A B) (posDef_iff_isSymm_quad.mp (geomMean_posDef hA hB)).1
    (geomMean_schur hA hB)
  have hS : (geomMean A B - G).IsSymm := (posSemidef_iff_isSymm_quad.mp h1).1
  have h0 : ∀ v : Vec2, inner ℝ (matVec (geomMean A B - G) v) v = 0 := fun v => by
    have ha := (posSemidef_iff_isSymm_quad.mp h1).2 v
    have hb := (posSemidef_iff_isSymm_quad.mp h2).2 v
    rw [matVec_sub_mat, inner_sub_left] at ha hb
    rw [matVec_sub_mat, inner_sub_left]; linarith
  have hpol : ∀ u v : Vec2, inner ℝ (matVec (geomMean A B - G) u) v = 0 := fun u v => by
    have hp := h0 (u + v)
    rw [matVec_add, inner_add_left, inner_add_right, inner_add_right, h0 u, h0 v,
      inner_matVec_symm hS v u, real_inner_comm v] at hp
    linarith [real_inner_comm v (matVec (geomMean A B - G) u)]
  ext i j
  have := hpol (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
  simp [inner_matVec_eq_dot, dotProduct, mulVec, PiLp.single_apply] at this
  linarith

private lemma geomMean_congr {A B P : Mat2} (hA : A.PosDef) (hB : B.PosDef) (hP : IsUnit P.det) :
    geomMean (P⁻¹ * A * (P⁻¹)ᵀ) (P⁻¹ * B * (P⁻¹)ᵀ) = P⁻¹ * geomMean A B * (P⁻¹)ᵀ := by
  have hPi : IsUnit (P⁻¹).det := posDef_inv_det_unit hP
  have hA' := posDef_cong hA hPi
  have hB' := posDef_cong hB hPi
  set G := geomMean A B
  have hSG : G.IsSymm := (posDef_iff_isSymm_quad.mp (geomMean_posDef hA hB)).1
  have hSA := (posDef_iff_isSymm_quad.mp hA).1
  have hSB := (posDef_iff_isSymm_quad.mp hB).1
  have hG'S : (P⁻¹ * G * (P⁻¹)ᵀ).IsSymm := by
    change (P⁻¹ * G * (P⁻¹)ᵀ)ᵀ = P⁻¹ * G * (P⁻¹)ᵀ; simp [Matrix.mul_assoc, hSG.eq]
  have hcong_psd : ∀ {M1 M2 M3 : Mat2}, M1.IsSymm → M2.IsSymm → M3.IsSymm →
      (Matrix.fromBlocks M1 M2 M2 M3).PosSemidef →
      (Matrix.fromBlocks (P⁻¹ * M1 * (P⁻¹)ᵀ) (P⁻¹ * M2 * (P⁻¹)ᵀ)
        (P⁻¹ * M2 * (P⁻¹)ᵀ) (P⁻¹ * M3 * (P⁻¹)ᵀ)).PosSemidef := fun {M1 M2 M3} h1 h2 h3 hpsd => by
    rw [posSemidef_fromBlocks_iff
      (by change _ᵀ = _; simp [Matrix.mul_assoc, h1.eq])
      (by change _ᵀ = _; simp [Matrix.mul_assoc, h2.eq])
      (by change _ᵀ = _; simp [Matrix.mul_assoc, h3.eq])]
    have hnn := (posSemidef_fromBlocks_iff h1 h2 h3).mp hpsd
    intro u v
    have h := hnn (matVec (P⁻¹)ᵀ u) (matVec (P⁻¹)ᵀ v)
    have ht1 : inner ℝ (matVec (P⁻¹ * M1 * (P⁻¹)ᵀ) u) u =
        inner ℝ (matVec M1 (matVec (P⁻¹)ᵀ u)) (matVec (P⁻¹)ᵀ u) := by
      rw [Matrix.mul_assoc, matVec_mul, matVec_mul, inner_matVec_comm_transpose]
    have ht2 : inner ℝ (matVec (P⁻¹ * M2 * (P⁻¹)ᵀ) v) u =
        inner ℝ (matVec M2 (matVec (P⁻¹)ᵀ v)) (matVec (P⁻¹)ᵀ u) := by
      rw [Matrix.mul_assoc, matVec_mul, matVec_mul, inner_matVec_comm_transpose]
    have ht3 : inner ℝ (matVec (P⁻¹ * M3 * (P⁻¹)ᵀ) v) v =
        inner ℝ (matVec M3 (matVec (P⁻¹)ᵀ v)) (matVec (P⁻¹)ᵀ v) := by
      rw [Matrix.mul_assoc, matVec_mul, matVec_mul, inner_matVec_comm_transpose]
    rwa [ht1, ht2, ht3]
  refine (geomMean_unique_max hA' hB' hG'S (hcong_psd hSA hSG hSB (geomMean_schur hA hB)) ?_).symm
  intro X' hX' hpsd'
  let X := P * X' * Pᵀ
  have hXS : X.IsSymm := by change (P * X' * Pᵀ)ᵀ = P * X' * Pᵀ; simp [Matrix.mul_assoc, hX'.eq]
  have hpsdX : (Matrix.fromBlocks A X X B).PosSemidef := by
    rw [posSemidef_fromBlocks_iff hSA hXS hSB]
    have hnn := (posSemidef_fromBlocks_iff
      (posDef_iff_isSymm_quad.mp hA').1 hX' (posDef_iff_isSymm_quad.mp hB').1).mp hpsd'
    intro u v
    have h := hnn (matVec Pᵀ u) (matVec Pᵀ v)
    have hinv_l : Pᵀ * (P⁻¹)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul P hP, Matrix.transpose_one]
    have hinv_r : (P⁻¹)ᵀ * Pᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv P hP, Matrix.transpose_one]
    have hPr : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP
    have ht1 : inner ℝ (matVec (P⁻¹ * A * (P⁻¹)ᵀ) (matVec Pᵀ u)) (matVec Pᵀ u) =
        inner ℝ (matVec A u) u := by
      rw [Matrix.mul_assoc, matVec_mul, matVec_mul, ← matVec_mul (P⁻¹)ᵀ Pᵀ, hinv_r, matVec_one,
        inner_matVec_comm_transpose, ← matVec_mul, hinv_r, matVec_one]
    have ht2 : inner ℝ (matVec X' (matVec Pᵀ v)) (matVec Pᵀ u) =
        inner ℝ (matVec X v) u := by
      dsimp only [X]; rw [Matrix.mul_assoc, matVec_mul, matVec_mul,
        inner_matVec_comm_transpose (M := P) (u := matVec X' (matVec Pᵀ v))]
    have ht3 : inner ℝ (matVec (P⁻¹ * B * (P⁻¹)ᵀ) (matVec Pᵀ v)) (matVec Pᵀ v) =
        inner ℝ (matVec B v) v := by
      rw [Matrix.mul_assoc, matVec_mul, matVec_mul, ← matVec_mul (P⁻¹)ᵀ Pᵀ, hinv_r, matVec_one,
        inner_matVec_comm_transpose, ← matVec_mul, hinv_r, matVec_one]
    rwa [ht1, ht2, ht3] at h
  have hdiff := geomMean_maximal hA hB hXS hpsdX
  have heq : P⁻¹ * G * (P⁻¹)ᵀ - X' = P⁻¹ * (G - X) * (P⁻¹)ᵀ := by
    dsimp only [X]
    rw [Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    calc X' = 1 * X' * 1 := by simp
      _ = (P⁻¹ * P) * X' * (Pᵀ * (P⁻¹)ᵀ) := by
          rw [Matrix.nonsing_inv_mul P hP, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul P hP,
            Matrix.transpose_one]
      _ = P⁻¹ * (P * X' * Pᵀ) * (P⁻¹)ᵀ := by simp only [Matrix.mul_assoc]
  rw [heq]; exact posSemidef_cong hdiff

private lemma geomMean_scale_inv {A : Mat2} (hA : A.PosDef) :
    geomMean A (A.det • A⁻¹) = Real.sqrt A.det • (1 : Mat2) := by
  have hd : 0 < A.det := (posDef_diag_det_pos hA).2.2
  set s := Real.sqrt A.det
  have hs : 0 < s := Real.sqrt_pos.mpr hd
  set sA := sqrt2 A
  have hsA := sqrt2_posDef hA
  have hdu : IsUnit sA.det := isUnit_iff_ne_zero.mpr (posDef_diag_det_pos hsA).2.2.ne'
  have hsA_sq : sA * sA = A := sqrt2_mul_self hA
  have hsA_inv_r : sA * sA⁻¹ = 1 := Matrix.mul_nonsing_inv sA hdu
  have hsA_inv_l : sA⁻¹ * sA = 1 := Matrix.nonsing_inv_mul sA hdu
  have hC_eq : sA⁻¹ * (A.det • A⁻¹) * sA⁻¹ = (s • A⁻¹) * (s • A⁻¹) := by
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      smul_smul, Real.mul_self_sqrt hd.le]
    congr 1
    have hAi : A⁻¹ = sA⁻¹ * sA⁻¹ := by rw [← hsA_sq, Matrix.mul_inv_rev]
    rw [hAi]; simp [Matrix.mul_assoc]
  have hsqrt_C : sqrt2 (sA⁻¹ * (A.det • A⁻¹) * sA⁻¹) = s • A⁻¹ := by
    have hsAi := posDef_smul (posDef_inv hA) hs
    have hSAi : (sA⁻¹).IsSymm := (posDef_iff_isSymm_quad.mp (posDef_inv hsA)).1
    have hC_pd : (sA⁻¹ * (A.det • A⁻¹) * sA⁻¹).PosDef :=
      posDef_conj_symm (posDef_smul (posDef_inv hA) hd) hSAi (posDef_inv_det_unit hdu)
    exact (sqrt2_unique hC_pd hsAi hC_eq.symm).symm
  dsimp only [geomMean]
  rw [hsqrt_C, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  congr 1
  have hAi : A⁻¹ = sA⁻¹ * sA⁻¹ := by rw [← hsA_sq, Matrix.mul_inv_rev]
  rw [hAi]
  calc sA * (sA⁻¹ * sA⁻¹) * sA = (sA * sA⁻¹) * (sA⁻¹ * sA) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hsA_inv_r, hsA_inv_l, Matrix.one_mul]

/-! ## Part 2: Measure Theory of `cell`, `cell2`, `checker`, and `rot90` -/

private lemma cell_eq_restrict : cell = volume.restrict (Ico (0 : ℝ) 1) := rfl

private lemma cell_univ : cell Set.univ = 1 := by
  simp [cell, Real.volume_Ico]

private lemma cell_real_univ : cell.real Set.univ = 1 := by
  simp [Measure.real, cell_univ]

private instance : IsProbabilityMeasure cell := ⟨cell_univ⟩

private lemma cell2_eq_restrict :
    cell2 = (volume.prod volume).restrict (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) := by
  change cell.prod cell = _
  simp [cell, Measure.prod_restrict]

private lemma cell2_univ : cell2 Set.univ = 1 := by
  change (cell.prod cell) Set.univ = 1
  rw [← Set.univ_prod_univ, Measure.prod_prod, cell_univ, mul_one]

private instance : IsProbabilityMeasure cell2 := ⟨cell2_univ⟩

private lemma cell2_real_univ : cell2.real Set.univ = 1 := by
  simp [Measure.real]

private lemma measurableSet_checker : MeasurableSet checker := by
  have hm1 : Measurable (fun z : ℝ × ℝ => Int.fract z.1) :=
    measurable_fract.comp measurable_fst
  have hm2 : Measurable (fun z : ℝ × ℝ => Int.fract z.2) :=
    measurable_fract.comp measurable_snd
  have hs1 : MeasurableSet {z : ℝ × ℝ | Int.fract z.1 < (1 : ℝ) / 2} :=
    measurableSet_lt hm1 measurable_const
  have hs2 : MeasurableSet {z : ℝ × ℝ | Int.fract z.2 < (1 : ℝ) / 2} :=
    measurableSet_lt hm2 measurable_const
  have heq : checker = ({z | Int.fract z.1 < (1 : ℝ) / 2} ∩ {z | Int.fract z.2 < (1 : ℝ) / 2}) ∪
      ({z | Int.fract z.1 < (1 : ℝ) / 2}ᶜ ∩ {z | Int.fract z.2 < (1 : ℝ) / 2}ᶜ) := by
    ext z; simp [checker, iff_iff_and_or_not_and_not]
  rw [heq]; exact (hs1.inter hs2).union (hs1.compl.inter hs2.compl)

private lemma cell2_checker_eq : cell2.real checker = 1 / 2 ∧ cell2.real checkerᶜ = 1 / 2 := by
  have h1 : cell2 checker = (1 : ℝ≥0∞) / 2 := by
    rw [cell2_eq_restrict, Measure.restrict_apply measurableSet_checker]
    have hsplit : checker ∩ (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) =
        (Ico (0 : ℝ) (1 / 2) ×ˢ Ico (0 : ℝ) (1 / 2)) ∪
        (Ico (1 / 2 : ℝ) 1 ×ˢ Ico (1 / 2 : ℝ) 1) := by
      ext ⟨x, y⟩
      simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Ico, Set.mem_union, checker,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hiff, ⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
        rw [Int.fract_eq_self.mpr ⟨hx0, hx1⟩, Int.fract_eq_self.mpr ⟨hy0, hy1⟩] at hiff
        by_cases hx : x < 1 / 2
        · left; exact ⟨⟨hx0, hx⟩, ⟨hy0, hiff.mp hx⟩⟩
        · right; exact ⟨⟨not_lt.mp hx, hx1⟩, ⟨not_lt.mp (fun hy => hx (hiff.mpr hy)), hy1⟩⟩
      · rintro (⟨⟨hx0, hx⟩, ⟨hy0, hy⟩⟩ | ⟨⟨hx, hx1⟩, ⟨hy, hy1⟩⟩)
        · have hx1 : x < 1 := by linarith
          have hy1 : y < 1 := by linarith
          refine ⟨?_, ⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
          rw [Int.fract_eq_self.mpr ⟨hx0, hx1⟩, Int.fract_eq_self.mpr ⟨hy0, hy1⟩]
          exact ⟨fun _ => hy, fun _ => hx⟩
        · have hx0 : 0 ≤ x := by linarith
          have hy0 : 0 ≤ y := by linarith
          refine ⟨?_, ⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
          rw [Int.fract_eq_self.mpr ⟨hx0, hx1⟩, Int.fract_eq_self.mpr ⟨hy0, hy1⟩]
          exact ⟨fun h => absurd h (not_lt_of_ge hx), fun h => absurd h (not_lt_of_ge hy)⟩
    rw [hsplit, measure_union]
    · simp only [Measure.prod_prod, Real.volume_Ico, sub_zero]
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      rw [show (1 : ℝ) / 2 * (1 / 2) + 1 / 2 * (1 / 2) = 1 / 2 by norm_num,
        one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat, ← one_div]
    · refine Set.disjoint_left.mpr fun ⟨x, y⟩ h1 h2 => ?_
      simp only [Set.mem_prod, Set.mem_Ico] at h1 h2; linarith
    · exact (measurableSet_Ico.prod measurableSet_Ico)
  have hr : cell2.real checker = 1 / 2 := by
    simp [Measure.real, h1]
  have hc : cell2.real checkerᶜ = 1 / 2 := by
    have := measureReal_compl measurableSet_checker (μ := cell2)
    rw [cell2_real_univ, hr] at this; linarith
  exact ⟨hr, hc⟩

private noncomputable def rot90 (z : ℝ × ℝ) : ℝ × ℝ := (Int.fract (-z.2), Int.fract z.1)

private def rot90Lin (z : ℝ × ℝ) : ℝ × ℝ := (1 - z.2, z.1)

private lemma rot90_ae_eq_lin : rot90 =ᵐ[cell2] rot90Lin := by
  have h1 : ∀ᵐ z ∂cell2, z.2 ≠ 0 := by
    have hm : MeasurableSet {z : ℝ × ℝ | z.2 = 0} := measurableSet_eq_fun measurable_snd measurable_const
    rw [ae_iff]; push Not
    rw [cell2_eq_restrict, Measure.restrict_apply hm]
    have hsub : {z : ℝ × ℝ | z.2 = 0} ∩ (Ico 0 1 ×ˢ Ico 0 1) ⊆ Ico 0 1 ×ˢ ({0} : Set ℝ) := by
      rintro ⟨x, y⟩ ⟨hy, hx, _⟩; exact ⟨hx, hy⟩
    refine measure_mono_null hsub ?_
    simp [Measure.prod_prod]
  have hcell : ∀ᵐ z ∂cell2, z.1 ∈ Ico (0 : ℝ) 1 ∧ z.2 ∈ Ico (0 : ℝ) 1 := by
    rw [ae_iff, cell2_eq_restrict, Measure.restrict_apply]
    · have hem : {z : ℝ × ℝ | ¬(z.1 ∈ Ico (0 : ℝ) 1 ∧ z.2 ∈ Ico (0 : ℝ) 1)} ∩ (Ico 0 1 ×ˢ Ico 0 1) = ∅ := by
        ext z; simp
      rw [hem]; simp
    · exact (measurableSet_Ico.prod measurableSet_Ico).compl
  filter_upwards [h1, hcell] with ⟨x, y⟩ hy ⟨hx, hyI⟩
  have hy_pos : 0 < y := lt_of_le_of_ne hyI.1 (Ne.symm hy)
  dsimp only [rot90, rot90Lin]
  ext
  · have h1y : 1 - y ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hyI.2], by linarith⟩
    have hf : Int.fract (-y) = Int.fract (1 - y) := by
      have : -y = (1 - y) + (-1 : ℤ) := by push_cast; ring
      rw [this, Int.fract_add_intCast]
    rw [hf, Int.fract_eq_self.mpr h1y]
  · exact Int.fract_eq_self.mpr hx

private lemma rot90_measurePreserving : MeasurePreserving rot90 cell2 cell2 := by
  have hlin_mp : MeasurePreserving rot90Lin cell2 cell2 := by
    have hm : Measurable rot90Lin := by
      exact (measurable_const.sub measurable_snd).prodMk measurable_fst
    refine ⟨hm, ?_⟩
    ext s hs
    rw [Measure.map_apply hm hs]
    rw [cell2_eq_restrict, Measure.restrict_apply (hm hs), Measure.restrict_apply hs]
    let Q := Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1
    let Q' := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
    have hQeq : Q' =ᵐ[volume.prod volume] Q := by
      refine ae_eq_set.mpr ⟨?_, ?_⟩
      · have hsub : Q' \ Q = ∅ := Set.sdiff_eq_empty.mpr fun ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ =>
          ⟨⟨hx1.le, hx2⟩, ⟨hy1.le, hy2⟩⟩
        rw [hsub]; simp
      · have hsub : Q \ Q' ⊆ ({0} ×ˢ Ico 0 1) ∪ (Ico 0 1 ×ˢ {0}) := by
          rintro ⟨x, y⟩ ⟨⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, hnot⟩
          by_cases hx : x = 0
          · left; exact ⟨hx, hy0, hy1⟩
          · right
            refine ⟨⟨hx0, hx1⟩, ?_⟩
            by_contra hy; exact hnot ⟨⟨lt_of_le_of_ne hx0 (Ne.symm hx), hx1⟩,
              ⟨lt_of_le_of_ne hy0 (Ne.symm hy), hy1⟩⟩
        refine measure_mono_null hsub ?_
        exact measure_union_null (by simp [Measure.prod_prod]) (by simp [Measure.prod_prod])
    have hinv_mp : MeasurePreserving rot90Lin (volume.prod volume) (volume.prod volume) := by
      have h1 : MeasurePreserving (fun z : ℝ × ℝ => (z.2, z.1)) (volume.prod volume) (volume.prod volume) :=
        Measure.measurePreserving_swap
      have hsub1 : MeasurePreserving (fun t : ℝ => 1 - t) volume volume := by
        simpa [sub_eq_add_neg, Function.comp_def] using
          (measurePreserving_add_left (volume : Measure ℝ) (1 : ℝ)).comp (Measure.measurePreserving_neg (volume : Measure ℝ))
      have h2 : MeasurePreserving (fun p : ℝ × ℝ => (1 - p.1, p.2)) (volume.prod volume) (volume.prod volume) :=
        hsub1.prod (MeasurePreserving.id volume)
      have hcomp : ((fun p : ℝ × ℝ => (1 - p.1, p.2)) ∘ (fun z : ℝ × ℝ => (z.2, z.1))) = rot90Lin := rfl
      rw [← hcomp]; exact h2.comp h1
    have hpre : rot90Lin ⁻¹' Q' = Q' := by
      ext ⟨x, y⟩; simp only [Set.mem_preimage, rot90Lin, Q', Set.mem_prod, Set.mem_Ioo]
      constructor <;> rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩
      · exact ⟨⟨c, d⟩, ⟨by linarith, by linarith⟩⟩
      · exact ⟨⟨by linarith, by linarith⟩, ⟨a, b⟩⟩
    calc (volume.prod volume) (rot90Lin ⁻¹' s ∩ Q)
        = (volume.prod volume) (rot90Lin ⁻¹' s ∩ Q') :=
          measure_congr (Filter.EventuallyEq.inter EventuallyEq.rfl hQeq.symm)
      _ = (volume.prod volume) (rot90Lin ⁻¹' (s ∩ Q')) := by rw [Set.preimage_inter, hpre]
      _ = (volume.prod volume) (s ∩ Q') :=
          hinv_mp.measure_preimage (hs.inter (measurableSet_Ioo.prod measurableSet_Ioo)).nullMeasurableSet
      _ = (volume.prod volume) (s ∩ Q) :=
          measure_congr (Filter.EventuallyEq.inter EventuallyEq.rfl hQeq)
  refine ⟨(measurable_fract.comp measurable_snd.neg).prodMk (measurable_fract.comp measurable_fst), ?_⟩
  rw [Measure.map_congr rot90_ae_eq_lin]
  exact hlin_mp.map_eq

private lemma checker_rot90_ae : ∀ᵐ z ∂cell2, (rot90 z ∈ checker) ↔ z ∉ checker := by
  have hbad : ∀ᵐ z ∂cell2, z.1 ∈ Ioo (0 : ℝ) 1 ∧ z.2 ∈ Ioo (0 : ℝ) 1 ∧ z.2 ≠ 1 / 2 := by
    rw [ae_iff, cell2_eq_restrict, Measure.restrict_apply]
    · have hsub : {z : ℝ × ℝ | ¬(z.1 ∈ Ioo 0 1 ∧ z.2 ∈ Ioo 0 1 ∧ z.2 ≠ 1 / 2)} ∩
          (Ico 0 1 ×ˢ Ico 0 1) ⊆
          ({0} ×ˢ Ico 0 1) ∪ (Ico 0 1 ×ˢ {0}) ∪ (Ico 0 1 ×ˢ {1 / 2}) := by
        rintro ⟨x, y⟩ ⟨hnot, ⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
        by_cases hx : x = 0
        · left; left; exact ⟨hx, hy0, hy1⟩
        · by_cases hy : y = 0
          · left; right; exact ⟨⟨hx0, hx1⟩, hy⟩
          · right
            refine ⟨⟨hx0, hx1⟩, ?_⟩
            by_contra hy2
            exact hnot ⟨⟨lt_of_le_of_ne hx0 (Ne.symm hx), hx1⟩,
              ⟨lt_of_le_of_ne hy0 (Ne.symm hy), hy1⟩, hy2⟩
      refine measure_mono_null hsub ?_
      exact measure_union_null
        (measure_union_null (by simp [Measure.prod_prod]) (by simp [Measure.prod_prod]))
        (by simp [Measure.prod_prod])
    · exact ((measurableSet_Ioo.preimage measurable_fst).inter
        ((measurableSet_Ioo.preimage measurable_snd).inter
          (measurableSet_eq_fun measurable_snd measurable_const).compl)).compl
  filter_upwards [rot90_ae_eq_lin, hbad] with ⟨x, y⟩ heq ⟨hx, hy, hy2⟩
  rw [heq]; dsimp only [rot90Lin, checker, Set.mem_ofPred_eq]
  have h1y : 1 - y ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  rw [Int.fract_eq_self.mpr h1y, Int.fract_eq_self.mpr ⟨hx.1.le, hx.2⟩,
    Int.fract_eq_self.mpr ⟨hy.1.le, hy.2⟩]
  have hflip : (1 - y < (1 : ℝ) / 2) ↔ ¬(y < (1 : ℝ) / 2) := by
    constructor
    · intro h hy'; linarith
    · intro h
      have hy_gt : 1 / 2 < y := lt_of_le_of_ne (not_lt.mp h) (Ne.symm hy2)
      linarith
  rw [hflip]; tauto

private lemma checker_periodic (z : ℝ × ℝ) (k1 k2 : ℤ) :
    ((z.1 + k1, z.2 + k2) ∈ checker) ↔ z ∈ checker := by
  simp [checker, Int.fract_add_intCast]

/-! ## Part 3: Smooth Periodic Functions, `90°` Rotation `J`, and `2D` Hodge Decomposition -/

private def rotVec (v : Vec2) : Vec2 := WithLp.toLp 2 ![-v 1, v 0]
private def rotVecInv (v : Vec2) : Vec2 := WithLp.toLp 2 ![v 1, -v 0]

private lemma rotVec_neg_inv (v : Vec2) : rotVec v = -rotVecInv v := by
  ext i; fin_cases i <;> simp [rotVec, rotVecInv]

private lemma rotVecInv_rotVec (v : Vec2) : rotVecInv (rotVec v) = v := by
  ext i; fin_cases i <;> simp [rotVec, rotVecInv]

private lemma rotVec_rotVecInv (v : Vec2) : rotVec (rotVecInv v) = v := by
  ext i; fin_cases i <;> simp [rotVec, rotVecInv]

private lemma inner_rotVec (u v : Vec2) : inner ℝ (rotVec u) (rotVec v) = inner ℝ u v := by
  simp [rotVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; ring

private lemma norm_rotVec (v : Vec2) : ‖rotVec v‖ = ‖v‖ := by
  have : inner ℝ (rotVec v) (rotVec v) = inner ℝ v v := inner_rotVec v v
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
  nlinarith [norm_nonneg (rotVec v), norm_nonneg v]

private lemma norm_rotVecInv (v : Vec2) : ‖rotVecInv v‖ = ‖v‖ := by
  rw [← norm_rotVec (rotVecInv v), rotVec_rotVecInv]

private def rotVecLI : Vec2 →ₗᵢ[ℝ] Vec2 where
  toFun := rotVec
  map_add' u v := by ext i; fin_cases i <;> simp [rotVec] <;> ring
  map_smul' c v := by ext i; fin_cases i <;> simp [rotVec]
  norm_map' := norm_rotVec

private def rotVecInvLI : Vec2 →ₗᵢ[ℝ] Vec2 where
  toFun := rotVecInv
  map_add' u v := by ext i; fin_cases i <;> simp [rotVecInv] <;> ring
  map_smul' c v := by ext i; fin_cases i <;> simp [rotVecInv]
  norm_map' := norm_rotVecInv

private abbrev SmoothPer2 := SmoothPerLattice (1 : Mat2)

private lemma smoothPer2_iff {ψ : ℝ × ℝ → ℝ} :
    ψ ∈ SmoothPer2 ↔ ContDiff ℝ ⊤ ψ ∧
      (∀ x y : ℝ, ψ (x + 1, y) = ψ (x, y)) ∧
      (∀ x y : ℝ, ψ (x, y + 1) = ψ (x, y)) := by
  simp only [SmoothPerLattice, Set.mem_ofPred_eq, toPair, ofPair, matVec_one, Prod.forall]
  constructor
  · rintro ⟨hc, h1, h2⟩
    exact ⟨hc, fun x y => by simpa using h1 x y, fun x y => by simpa using h2 x y⟩
  · rintro ⟨hc, h1, h2⟩
    exact ⟨hc, fun x y => by simpa using h1 x y, fun x y => by simpa using h2 x y⟩

private lemma smoothPer2_continuous_grad {ψ : ℝ × ℝ → ℝ} (hψ : ψ ∈ SmoothPer2) :
    Continuous (gradVec ψ) := by
  obtain ⟨hc, _, _⟩ := smoothPer2_iff.mp hψ
  have hd : Differentiable ℝ ψ := hc.differentiable (by simp)
  have hf_cont : Continuous (fderiv ℝ ψ) := hc.continuous_fderiv (by simp)
  have h1 : ∀ z : ℝ × ℝ, deriv (fun x => ψ (x, z.2)) z.1 = fderiv ℝ ψ z (1, 0) := fun z => by
    have hline : HasDerivAt (fun x : ℝ => (x, z.2)) (1, 0) z.1 :=
      (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
    exact ((hd z).hasFDerivAt.comp_hasDerivAt z.1 hline).deriv
  have h2 : ∀ z : ℝ × ℝ, deriv (fun y => ψ (z.1, y)) z.2 = fderiv ℝ ψ z (0, 1) := fun z => by
    have hline : HasDerivAt (fun y : ℝ => (z.1, y)) (0, 1) z.2 :=
      (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
    exact ((hd z).hasFDerivAt.comp_hasDerivAt z.2 hline).deriv
  have hcf1 : Continuous (fun z : ℝ × ℝ => fderiv ℝ ψ z (1, 0)) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp hf_cont
  have hcf2 : Continuous (fun z : ℝ × ℝ => fderiv ℝ ψ z (0, 1)) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp hf_cont
  have hgrad_eq : gradVec ψ = fun z =>
      fderiv ℝ ψ z (1, 0) • EuclideanSpace.single 0 1 +
      fderiv ℝ ψ z (0, 1) • EuclideanSpace.single 1 1 := by
    funext z; ext i; fin_cases i <;> simp [gradVec, h1, h2]
  rw [hgrad_eq]
  exact (hcf1.smul continuous_const).add (hcf2.smul continuous_const)

private lemma smoothPer2_grad_periodic {ψ : ℝ × ℝ → ℝ} (hψ : ψ ∈ SmoothPer2) :
    (∀ x y : ℝ, gradVec ψ (x + 1, y) = gradVec ψ (x, y)) ∧
    (∀ x y : ℝ, gradVec ψ (x, y + 1) = gradVec ψ (x, y)) := by
  obtain ⟨_, h1, h2⟩ := smoothPer2_iff.mp hψ
  constructor
  · intro x y; ext i; fin_cases i
    · have : (fun t => ψ (t, y)) = fun t => ψ (t + 1, y) := funext fun t => (h1 t y).symm
      have hd : deriv (fun t => ψ (t + 1, y)) x = deriv (fun t => ψ (t, y)) (x + 1) := by
        simpa using deriv_comp_add_const (fun t => ψ (t, y)) 1 x
      simp only [gradVec, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      change deriv (fun t => ψ (t, y)) (x + 1) = deriv (fun t => ψ (t, y)) x
      rw [← hd, ← this]
    · have : (fun t => ψ (x + 1, t)) = fun t => ψ (x, t) := funext fun t => h1 x t
      simp only [gradVec, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      change deriv (fun t => ψ (x + 1, t)) y = deriv (fun t => ψ (x, t)) y
      rw [this]
  · intro x y; ext i; fin_cases i
    · have : (fun t => ψ (t, y + 1)) = fun t => ψ (t, y) := funext fun t => h2 t y
      simp only [gradVec, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      change deriv (fun t => ψ (t, y + 1)) x = deriv (fun t => ψ (t, y)) x
      rw [this]
    · have : (fun t => ψ (x, t)) = fun t => ψ (x, t + 1) := funext fun t => (h2 x t).symm
      have hd : deriv (fun t => ψ (x, t + 1)) y = deriv (fun t => ψ (x, t)) (y + 1) := by
        simpa using deriv_comp_add_const (fun t => ψ (x, t)) 1 y
      simp only [gradVec, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      change deriv (fun t => ψ (x, t)) (y + 1) = deriv (fun t => ψ (x, t)) y
      rw [← hd, ← this]

private lemma smoothPer2_grad_memLp {ψ : ℝ × ℝ → ℝ} (hψ : ψ ∈ SmoothPer2) :
    MemLp (gradVec ψ) 2 cell2 := by
  have hc := smoothPer2_continuous_grad hψ
  have hcp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcp.exists_bound_of_continuousOn hc.continuousOn
  refine MemLp.of_bound hc.aestronglyMeasurable M ?_
  rw [ae_iff, cell2_eq_restrict, Measure.restrict_apply]
  · have hsub : {z : ℝ × ℝ | ¬‖gradVec ψ z‖ ≤ M} ∩ (Ico 0 1 ×ˢ Ico 0 1) = ∅ := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Ico, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, not_and, not_not]
      intro h hx0 hx1 hy0
      exact h (hM z ⟨⟨hx0.1, hx0.2.le⟩, ⟨hx1, hy0.le⟩⟩)
    rw [hsub]; simp
  · exact (isClosed_le hc.norm continuous_const).measurableSet.compl

private lemma cell2_integral_eq_iter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} (hf : Integrable f cell2) :
    ∫ z, f z ∂cell2 = ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, f (x, y) := by
  change ∫ z, f z ∂(cell.prod cell) = _
  rw [integral_prod f hf]
  have h1 : ∀ g : ℝ → E, ∫ t, g t ∂cell = ∫ t in (0 : ℝ)..1, g t := fun g => by
    rw [cell, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      MeasureTheory.integral_Ico_eq_integral_Ioc]
  rw [h1]
  congr 1; funext x; exact h1 (fun y => f (x, y))

private lemma smoothPer2_integral_grad_zero {ψ : ℝ × ℝ → ℝ} (hψ : ψ ∈ SmoothPer2) :
    ∫ z, gradVec ψ z ∂cell2 = 0 := by
  obtain ⟨hc, h1, h2⟩ := smoothPer2_iff.mp hψ
  have hd : Differentiable ℝ ψ := hc.differentiable (by simp)
  have hmem := smoothPer2_grad_memLp hψ
  have hint : Integrable (gradVec ψ) cell2 := hmem.integrable one_le_two
  have hc_g := smoothPer2_continuous_grad hψ
  ext i; fin_cases i
  · change (∫ z, gradVec ψ z ∂cell2) 0 = 0
    have hev : (∫ z, gradVec ψ z ∂cell2) 0 = ∫ z, gradVec ψ z 0 ∂cell2 :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).integral_comp_comm hint).symm
    rw [hev]
    change ∫ z, (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) (gradVec ψ z) ∂cell2 = 0
    rw [cell2_integral_eq_iter ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).integrable_comp hint)]
    have hswap : ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, gradVec ψ (x, y) 0 =
        ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, gradVec ψ (x, y) 0 := by
      have hi1 : Integrable (Function.uncurry fun x y => gradVec ψ (x, y) 0) (cell.prod cell) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).integrable_comp hint
      have := integral_integral_swap hi1
      simp only [cell, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        ← MeasureTheory.integral_Ico_eq_integral_Ioc] at this ⊢
      exact this
    change ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, gradVec ψ (x, y) 0 = 0
    rw [hswap]
    have hinner : ∀ y : ℝ, ∫ x in (0 : ℝ)..1, gradVec ψ (x, y) 0 = 0 := fun y => by
      have hdv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t => ψ (t, y)) (gradVec ψ (x, y) 0) x := fun x _ => by
        have hx : DifferentiableAt ℝ (fun t => ψ (t, y)) x :=
          (hd (x, y)).comp x (differentiableAt_id.prodMk (differentiableAt_const y))
        exact hx.hasDerivAt
      have hint_x : IntervalIntegrable (fun x => gradVec ψ (x, y) 0) volume 0 1 :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
          (hc_g.comp (continuous_id.prodMk continuous_const))).intervalIntegrable 0 1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdv hint_x]
      have := h1 0 y; simp only [zero_add] at this; rw [this, sub_self]
    simp [hinner]
  · change (∫ z, gradVec ψ z ∂cell2) 1 = 0
    have hev : (∫ z, gradVec ψ z ∂cell2) 1 = ∫ z, gradVec ψ z 1 ∂cell2 :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).integral_comp_comm hint).symm
    rw [hev]
    change ∫ z, (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) (gradVec ψ z) ∂cell2 = 0
    rw [cell2_integral_eq_iter ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).integrable_comp hint)]
    have hinner : ∀ x : ℝ, ∫ y in (0 : ℝ)..1, gradVec ψ (x, y) 1 = 0 := fun x => by
      have hdv : ∀ y ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t => ψ (x, t)) (gradVec ψ (x, y) 1) y := fun y _ => by
        have hy : DifferentiableAt ℝ (fun t => ψ (x, t)) y :=
          (hd (x, y)).comp y ((differentiableAt_const x).prodMk differentiableAt_id)
        exact hy.hasDerivAt
      have hint_y : IntervalIntegrable (fun y => gradVec ψ (x, y) 1) volume 0 1 :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (hc_g.comp (continuous_const.prodMk continuous_id))).intervalIntegrable 0 1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdv hint_y]
      have := h2 x 0; simp only [zero_add] at this; rw [this, sub_self]
    simp [hinner]

private lemma smoothPer2_partial_comm {ψ : ℝ × ℝ → ℝ} (hψ : ψ ∈ SmoothPer2) (x y : ℝ) :
    deriv (fun s => deriv (fun t => ψ (s, t)) y) x =
    deriv (fun t => deriv (fun s => ψ (s, t)) x) y := by
  obtain ⟨hc, _, _⟩ := smoothPer2_iff.mp hψ
  have hd : Differentiable ℝ ψ := hc.differentiable (by simp)
  have hf_d : Differentiable ℝ (fderiv ℝ ψ) :=
    (hc.fderiv_right (m := 1) (by simp)).differentiable (by norm_num)
  have hsym : ∀ u v : ℝ × ℝ, fderiv ℝ (fderiv ℝ ψ) (x, y) u v = fderiv ℝ (fderiv ℝ ψ) (x, y) v u :=
    (hc.contDiffAt.isSymmSndFDerivAt (by simp)).eq
  have hdx : deriv (fun s => deriv (fun t => ψ (s, t)) y) x =
      fderiv ℝ (fderiv ℝ ψ) (x, y) (1, 0) (0, 1) := by
    have heq : (fun s => deriv (fun t => ψ (s, t)) y) = fun s => fderiv ℝ ψ (s, y) (0, 1) := by
      funext s
      exact ((hd (s, y)).hasFDerivAt.comp_hasDerivAt y
        ((hasDerivAt_const y s).prodMk (hasDerivAt_id y))).deriv
    rw [heq]
    have h1 : HasFDerivAt (fun s : ℝ => fderiv ℝ ψ (s, y))
        ((fderiv ℝ (fderiv ℝ ψ) (x, y)).comp ((ContinuousLinearMap.id ℝ ℝ).prod 0)) x :=
      (hf_d (x, y)).hasFDerivAt.comp x (hasFDerivAt_id x |>.prodMk (hasFDerivAt_const y x))
    have h2 := ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp x h1).hasDerivAt
    simpa [Function.comp_def] using h2.deriv
  have hdy : deriv (fun t => deriv (fun s => ψ (s, t)) x) y =
      fderiv ℝ (fderiv ℝ ψ) (x, y) (0, 1) (1, 0) := by
    have heq : (fun t => deriv (fun s => ψ (s, t)) x) = fun t => fderiv ℝ ψ (x, t) (1, 0) := by
      funext t
      exact ((hd (x, t)).hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))).deriv
    rw [heq]
    have h1 : HasFDerivAt (fun t : ℝ => fderiv ℝ ψ (x, t))
        ((fderiv ℝ (fderiv ℝ ψ) (x, y)).comp ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ))) y :=
      (hf_d (x, y)).hasFDerivAt.comp y ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y))
    have h2 := ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp y h1).hasDerivAt
    simpa [Function.comp_def] using h2.deriv
  rw [hdx, hdy, hsym]

private lemma smoothPer2_orth_J {ψ1 ψ2 : ℝ × ℝ → ℝ} (h1 : ψ1 ∈ SmoothPer2) (h2 : ψ2 ∈ SmoothPer2) :
    ∫ z, inner ℝ (gradVec ψ1 z) (rotVec (gradVec ψ2 z)) ∂cell2 = 0 := by
  obtain ⟨hc1, h1x, h1y⟩ := smoothPer2_iff.mp h1
  obtain ⟨hc2, _, _⟩ := smoothPer2_iff.mp h2
  obtain ⟨h2gx, h2gy⟩ := smoothPer2_grad_periodic h2
  have hd1 : Differentiable ℝ ψ1 := hc1.differentiable (by simp)
  have hd2 : Differentiable ℝ ψ2 := hc2.differentiable (by simp)
  let F : ℝ × ℝ → ℝ := fun z => ψ1 z * gradVec ψ2 z 1
  let G : ℝ × ℝ → ℝ := fun z => ψ1 z * gradVec ψ2 z 0
  have hF_cd : ContDiff ℝ 1 F := by
    refine (hc1.of_le (by simp)).mul ?_
    have : (fun z => gradVec ψ2 z 1) = fun z => fderiv ℝ ψ2 z (0, 1) := by
      funext z; exact ((hd2 z).hasFDerivAt.comp_hasDerivAt z.2
        ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))).deriv
    rw [this]
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp
      (hc2.fderiv_right (m := 1) (by simp))
  have hG_cd : ContDiff ℝ 1 G := by
    refine (hc1.of_le (by simp)).mul ?_
    have : (fun z => gradVec ψ2 z 0) = fun z => fderiv ℝ ψ2 z (1, 0) := by
      funext z; exact ((hd2 z).hasFDerivAt.comp_hasDerivAt z.1
        ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))).deriv
    rw [this]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp
      (hc2.fderiv_right (m := 1) (by simp))
  have hdF_x : ∀ z : ℝ × ℝ, deriv (fun s => F (s, z.2)) z.1 =
      gradVec ψ1 z 0 * gradVec ψ2 z 1 + ψ1 z * deriv (fun s => deriv (fun t => ψ2 (s, t)) z.2) z.1 := by
    rintro ⟨x, y⟩
    have ha : HasDerivAt (fun s => ψ1 (s, y)) (gradVec ψ1 (x, y) 0) x := by
      have ha' := (hd1 (x, y)).hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
      change HasDerivAt (fun s => ψ1 (s, y)) (deriv (fun s => ψ1 (s, y)) x) x
      exact ha'.differentiableAt.hasDerivAt
    have hb_d : DifferentiableAt ℝ (fun s => gradVec ψ2 (s, y) 1) x := by
      have hf2 : Differentiable ℝ (fderiv ℝ ψ2) :=
        (hc2.fderiv_right (m := 1) (by simp)).differentiable (by norm_num)
      have : (fun s => gradVec ψ2 (s, y) 1) = fun s => fderiv ℝ ψ2 (s, y) (0, 1) := by
        funext s; exact ((hd2 (s, y)).hasFDerivAt.comp_hasDerivAt y
          ((hasDerivAt_const y s).prodMk (hasDerivAt_id y))).deriv
      rw [this]
      exact ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).differentiableAt.comp x
        ((hf2 (x, y)).comp x (differentiableAt_id.prodMk (differentiableAt_const y))))
    exact (ha.mul hb_d.hasDerivAt).deriv
  have hdG_y : ∀ z : ℝ × ℝ, deriv (fun t => G (z.1, t)) z.2 =
      gradVec ψ1 z 1 * gradVec ψ2 z 0 + ψ1 z * deriv (fun t => deriv (fun s => ψ2 (s, t)) z.1) z.2 := by
    rintro ⟨x, y⟩
    have ha : HasDerivAt (fun t => ψ1 (x, t)) (gradVec ψ1 (x, y) 1) y := by
      have ha' := (hd1 (x, y)).hasFDerivAt.comp_hasDerivAt y ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
      change HasDerivAt (fun t => ψ1 (x, t)) (deriv (fun t => ψ1 (x, t)) y) y
      exact ha'.differentiableAt.hasDerivAt
    have hb_d : DifferentiableAt ℝ (fun t => gradVec ψ2 (x, t) 0) y := by
      have hf2 : Differentiable ℝ (fderiv ℝ ψ2) :=
        (hc2.fderiv_right (m := 1) (by simp)).differentiable (by norm_num)
      have : (fun t => gradVec ψ2 (x, t) 0) = fun t => fderiv ℝ ψ2 (x, t) (1, 0) := by
        funext t; exact ((hd2 (x, t)).hasFDerivAt.comp_hasDerivAt x
          ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))).deriv
      rw [this]
      exact ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).differentiableAt.comp y
        ((hf2 (x, y)).comp y ((differentiableAt_const x).prodMk differentiableAt_id)))
    exact (ha.mul hb_d.hasDerivAt).deriv
  have hpw : ∀ z : ℝ × ℝ, inner ℝ (gradVec ψ1 z) (rotVec (gradVec ψ2 z)) =
      deriv (fun t => G (z.1, t)) z.2 - deriv (fun s => F (s, z.2)) z.1 := by
    rintro ⟨x, y⟩
    rw [hdG_y (x, y), hdF_x (x, y), smoothPer2_partial_comm h2 x y]
    simp [rotVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    ring
  have hcont_dF : Continuous (fun z : ℝ × ℝ => deriv (fun s => F (s, z.2)) z.1) := by
    have : (fun z : ℝ × ℝ => deriv (fun s => F (s, z.2)) z.1) = fun z => fderiv ℝ F z (1, 0) := by
      funext z; exact ((hF_cd.differentiable (by norm_num) z).hasFDerivAt.comp_hasDerivAt z.1
        ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))).deriv
    rw [this]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp
      (hF_cd.continuous_fderiv (by norm_num))
  have hcont_dG : Continuous (fun z : ℝ × ℝ => deriv (fun t => G (z.1, t)) z.2) := by
    have : (fun z : ℝ × ℝ => deriv (fun t => G (z.1, t)) z.2) = fun z => fderiv ℝ G z (0, 1) := by
      funext z; exact ((hG_cd.differentiable (by norm_num) z).hasFDerivAt.comp_hasDerivAt z.2
        ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))).deriv
    rw [this]
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp
      (hG_cd.continuous_fderiv (by norm_num))
  have hint_cont : ∀ {φ : ℝ × ℝ → ℝ}, Continuous φ → Integrable φ cell2 := fun {φ} hφ => by
    have hcp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨M, hM⟩ := hcp.exists_bound_of_continuousOn hφ.continuousOn
    refine (MemLp.of_bound hφ.aestronglyMeasurable M ?_).integrable one_le_two
    rw [ae_iff, cell2_eq_restrict]
    have hm_bad : MeasurableSet {a : ℝ × ℝ | ¬‖φ a‖ ≤ M} :=
      (isClosed_le hφ.norm continuous_const).measurableSet.compl
    rw [Measure.restrict_apply hm_bad]
    have hsub : {z : ℝ × ℝ | ¬‖φ z‖ ≤ M} ∩ (Ico 0 1 ×ˢ Ico 0 1) = ∅ := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Ico, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro h hx0 hx1 hy0; exact h (hM z ⟨⟨hx0.1, hx0.2.le⟩, ⟨hx1, hy0.le⟩⟩)
    rw [hsub]; simp
  simp_rw [hpw]
  rw [integral_sub (hint_cont hcont_dG) (hint_cont hcont_dF)]
  have hG0 : ∫ z, deriv (fun t => G (z.1, t)) z.2 ∂cell2 = 0 := by
    rw [cell2_integral_eq_iter (hint_cont hcont_dG)]
    have hi : ∀ x : ℝ, ∫ y in (0 : ℝ)..1, deriv (fun t => G (x, t)) y = 0 := fun x => by
      have hdv : ∀ y ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t => G (x, t)) (deriv (fun t => G (x, t)) y) y :=
        fun y _ => ((hG_cd.differentiable (by norm_num) (x, y)).comp y
          ((differentiableAt_const x).prodMk differentiableAt_id)).hasDerivAt
      have hiy : IntervalIntegrable (fun y => deriv (fun t => G (x, t)) y) volume 0 1 :=
        (hcont_dG.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdv hiy]
      dsimp only [G]
      have hpy1 : ψ1 (x, 1) = ψ1 (x, 0) := by simpa using h1y x 0
      have hgy2 : gradVec ψ2 (x, 1) 0 = gradVec ψ2 (x, 0) 0 := by
        simpa using congrArg (fun u : Vec2 => u 0) (h2gy x 0)
      rw [hpy1, hgy2, sub_self]
    simp [hi]
  have hF0 : ∫ z, deriv (fun s => F (s, z.2)) z.1 ∂cell2 = 0 := by
    rw [cell2_integral_eq_iter (hint_cont hcont_dF)]
    have hsw : ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, deriv (fun s => F (s, y)) x =
        ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, deriv (fun s => F (s, y)) x := by
      have h_int : Integrable (Function.uncurry fun x y => deriv (fun s => F (s, y)) x) (cell.prod cell) :=
        hint_cont hcont_dF
      have := integral_integral_swap (μ := cell) (ν := cell) h_int
      simp only [cell, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        ← MeasureTheory.integral_Ico_eq_integral_Ioc] at this ⊢
      exact this
    rw [hsw]
    have hi : ∀ y : ℝ, ∫ x in (0 : ℝ)..1, deriv (fun s => F (s, y)) x = 0 := fun y => by
      have hdv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s => F (s, y)) (deriv (fun s => F (s, y)) x) x := fun x _ => by
        have hdF : HasDerivAt (F ∘ fun s => (s, y)) (fderiv ℝ F (x, y) (1, 0)) x :=
          (hF_cd.differentiable (by norm_num) (x, y)).hasFDerivAt.comp_hasDerivAt x
            ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
        change HasDerivAt (F ∘ fun s => (s, y)) (deriv (F ∘ fun s => (s, y)) x) x
        exact hdF.differentiableAt.hasDerivAt
      have hix : IntervalIntegrable (fun x => deriv (fun s => F (s, y)) x) volume 0 1 :=
        (hcont_dF.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdv hix]
      dsimp only [F]
      have hpx1 : ψ1 (1, y) = ψ1 (0, y) := by simpa using h1x 0 y
      have hgx2 : gradVec ψ2 (1, y) 1 = gradVec ψ2 (0, y) 1 := by
        simpa using congrArg (fun u : Vec2 => u 1) (h2gx 0 y)
      rw [hpx1, hgx2, sub_self]
    simp [hi]
  rw [hG0, hF0, sub_self]

/-! ### 1D & 2D Fourier completeness on `cell` and `cell2` -/

private lemma integrable_sq_norm_of_memLp {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} (hf : MemLp f 2 μ) : Integrable (fun x => ‖f x‖ ^ 2) μ := by
  have h := hf.integrable_norm_rpow (by norm_num) (by norm_num)
  simpa only [ENNReal.toReal_ofNat, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using h

private lemma fourier1_zero_of_orth {g : ℝ → ℂ} (hg : MemLp g 2 cell)
    (horth : ∀ k : ℤ, ∫ x, g x * Complex.exp (-2 * Real.pi * Complex.I * k * x) ∂cell = 0) :
    g =ᵐ[cell] 0 := by
  have : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
  let g' : ℝ → ℂ := hg.aestronglyMeasurable.mk g
  have hgg' : g =ᵐ[cell] g' := hg.aestronglyMeasurable.ae_eq_mk
  have hg'_sm : StronglyMeasurable g' := hg.aestronglyMeasurable.stronglyMeasurable_mk
  have hg'_mem : MemLp g' 2 cell := hg.ae_eq hgg'
  let G : AddCircle (1 : ℝ) → ℂ := AddCircle.liftIco 1 0 g'
  have hcell_eq : cell = volume.restrict (Ioc (0 : ℝ) 1) :=
    Measure.restrict_congr_set Ico_ae_eq_Ioc
  let mk1 : ℝ → AddCircle (1 : ℝ) := QuotientAddGroup.mk
  have hmp : MeasurePreserving mk1 cell AddCircle.haarAddCircle := by
    have hvol : (volume : Measure (AddCircle (1 : ℝ))) = AddCircle.haarAddCircle := by
      have := AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))
      simpa using this
    have hm := AddCircle.measurePreserving_mk (T := (1 : ℝ)) 0
    rw [hcell_eq]
    simpa [hvol] using hm
  have hG_comp_fract : ∀ x : ℝ, G (mk1 x) = g' (Int.fract x) := fun x => by
    have hcoe : mk1 (Int.fract x) = mk1 x := by
      rw [QuotientAddGroup.eq_iff_sub_mem]
      refine ⟨-⌊x⌋, ?_⟩
      change (-⌊x⌋ : ℤ) • (1 : ℝ) = Int.fract x - x
      rw [zsmul_eq_mul, mul_one, Int.fract]; push_cast; ring
    rw [← hcoe]
    exact AddCircle.liftIco_coe_apply (by simp only [zero_add, Set.mem_Ico]; exact ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩)
  have hG_meas : Measurable G := by
    intro s hs
    change MeasurableSet (mk1 ⁻¹' (G ⁻¹' s))
    rw [show mk1 ⁻¹' (G ⁻¹' s) = (g' ∘ Int.fract) ⁻¹' s by
      ext x; simp [Function.comp_def, hG_comp_fract]]
    exact (hg'_sm.measurable.comp measurable_fract) hs
  have hG_aem : AEStronglyMeasurable G AddCircle.haarAddCircle :=
    hG_meas.stronglyMeasurable.aestronglyMeasurable
  have hcomp_ae : (G ∘ mk1) =ᵐ[cell] g' := by
    have hsub_ae : ∀ᵐ x : ℝ ∂cell, G (mk1 x) = g' x := by
      rw [ae_iff, cell, Measure.restrict_apply']
      · have hsub : {x : ℝ | ¬(G (mk1 x) = g' x)} ∩ Ico 0 1 = ∅ := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_ofPred_eq,
            Set.mem_empty_iff_false, iff_false]
          rintro ⟨hbad, hx0, hx1⟩
          exact hbad (AddCircle.liftIco_coe_apply (by simp only [zero_add, Set.mem_Ico]; exact ⟨hx0, hx1⟩))
        rw [hsub]; simp
      · exact measurableSet_Ico
    exact hsub_ae
  have hG_mem : MemLp G 2 AddCircle.haarAddCircle := by
    rw [← hmp.map_eq]
    have hae_m : AEStronglyMeasurable G (Measure.map mk1 cell) := by
      rw [hmp.map_eq]; exact hG_aem
    exact (memLp_map_measure_iff hae_m hmp.measurable.aemeasurable).mpr
      (hg'_mem.ae_eq hcomp_ae.symm)
  have hfc : ∀ k : ℤ, fourierCoeff G k = 0 := fun k => by
    rw [fourierCoeff_liftIco_eq (T := (1 : ℝ)) (a := 0) g' k]
    rw [fourierCoeffOn_eq_integral]
    have heq : (∫ x in (0 : ℝ)..1,
        (fourier (T := (0 : ℝ) + 1 - 0) (-k) (x : AddCircle ((0 : ℝ) + 1 - 0))) • g' x) =
        ∫ x, g x * Complex.exp (-2 * Real.pi * Complex.I * k * x) ∂cell := by
      rw [cell, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        ← MeasureTheory.integral_Ico_eq_integral_Ioc]
      refine integral_congr_ae ?_
      filter_upwards [hgg'] with x hx
      rw [hx, smul_eq_mul, mul_comm, fourier_coe_apply]
      congr 2; push_cast; simp only [zero_add, sub_zero]; ring
    simp only [zero_add, sub_zero, div_one, one_smul]
    exact heq.trans (horth k)
  have hsum := hasSum_fourier_series_L2 (hG_mem.toLp G)
  have hzero_term : ∀ k : ℤ, (fourierCoeff (hG_mem.toLp G : AddCircle (1 : ℝ) → ℂ) k) •
      (fourierLp (T := (1 : ℝ)) 2 k) = 0 := fun k => by
    have hcoeff : fourierCoeff (hG_mem.toLp G : AddCircle (1 : ℝ) → ℂ) k = fourierCoeff G k :=
      congrFun (fourierCoeff_congr_ae hG_mem.coeFn_toLp) k
    rw [hcoeff, hfc k, zero_smul]
  simp_rw [hzero_term] at hsum
  have hLp0 : hG_mem.toLp G = 0 := hsum.unique hasSum_zero
  have hG0 : G =ᵐ[AddCircle.haarAddCircle] 0 := by
    have h1 := hG_mem.coeFn_toLp.symm
    have h2 : (hG_mem.toLp G : AddCircle (1 : ℝ) → ℂ) =ᵐ[AddCircle.haarAddCircle] 0 := by
      rw [hLp0]; exact Lp.coeFn_zero ℂ 2 AddCircle.haarAddCircle
    exact h1.trans h2
  have hpull : (G ∘ ((↑) : ℝ → AddCircle (1 : ℝ))) =ᵐ[cell] 0 :=
    hmp.quasiMeasurePreserving.ae_eq_comp hG0
  exact hgg'.trans (hcomp_ae.symm.trans hpull)

private lemma cos_sin_mem_smoothPer2 (k1 k2 : ℤ) :
    (fun z : ℝ × ℝ => Real.cos (2 * Real.pi * (k1 * z.1 + k2 * z.2))) ∈ SmoothPer2 ∧
    (fun z : ℝ × ℝ => Real.sin (2 * Real.pi * (k1 * z.1 + k2 * z.2))) ∈ SmoothPer2 := by
  rw [smoothPer2_iff, smoothPer2_iff]
  have hlin : ContDiff ℝ ⊤ (fun z : ℝ × ℝ => 2 * Real.pi * (k1 * z.1 + k2 * z.2)) := by fun_prop
  refine ⟨⟨Real.contDiff_cos.comp hlin, ?_, ?_⟩, ⟨Real.contDiff_sin.comp hlin, ?_, ?_⟩⟩
  · intro x y
    have : 2 * Real.pi * ((k1 : ℝ) * (x + 1) + k2 * y) =
        2 * Real.pi * (k1 * x + k2 * y) + (k1 : ℤ) * (2 * Real.pi) := by ring
    rw [this, Real.cos_add_int_mul_two_pi]
  · intro x y
    have : 2 * Real.pi * ((k1 : ℝ) * x + k2 * (y + 1)) =
        2 * Real.pi * (k1 * x + k2 * y) + (k2 : ℤ) * (2 * Real.pi) := by ring
    rw [this, Real.cos_add_int_mul_two_pi]
  · intro x y
    have : 2 * Real.pi * ((k1 : ℝ) * (x + 1) + k2 * y) =
        2 * Real.pi * (k1 * x + k2 * y) + (k1 : ℤ) * (2 * Real.pi) := by ring
    rw [this, Real.sin_add_int_mul_two_pi]
  · intro x y
    have : 2 * Real.pi * ((k1 : ℝ) * x + k2 * (y + 1)) =
        2 * Real.pi * (k1 * x + k2 * y) + (k2 : ℤ) * (2 * Real.pi) := by ring
    rw [this, Real.sin_add_int_mul_two_pi]

private lemma fourier2_zero_of_orth {w : Lp Vec2 2 cell2}
    (hmean : ∫ z, w z ∂cell2 = 0)
    (hG : ∀ ψ ∈ SmoothPer2, ∫ z, inner ℝ (w z) (gradVec ψ z) ∂cell2 = 0)
    (hJG : ∀ ψ ∈ SmoothPer2, ∫ z, inner ℝ (w z) (rotVec (gradVec ψ z)) ∂cell2 = 0) :
    w = 0 := by
  have hw_mem : MemLp (w : ℝ × ℝ → Vec2) 2 cell2 := Lp.memLp w
  have hw_int : Integrable (w : ℝ × ℝ → Vec2) cell2 := hw_mem.integrable one_le_two
  have hcomp_eq : ∀ (j : Fin 2) (k1 k2 : ℤ),
      ∫ z, ((w z j : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (k1 * z.1 + k2 * z.2)) ∂cell2 = 0 := by
    intro j k1 k2
    by_cases hk : k1 = 0 ∧ k2 = 0
    · obtain ⟨rfl, rfl⟩ := hk
      simp only [Int.cast_zero, zero_mul, add_zero, mul_zero, Complex.exp_zero, mul_one]
      have h0 : ∫ z, w z j ∂cell2 = 0 := by
        have := ((EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm hw_int).symm
        rw [hmean, map_zero] at this; exact this.symm
      have hr0 := Complex.ofRealCLM.integral_comp_comm ((EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp hw_int)
      simpa [h0] using hr0
    · let c_k : ℝ × ℝ → ℝ := fun z => Real.cos (2 * Real.pi * (k1 * z.1 + k2 * z.2))
      let s_k : ℝ × ℝ → ℝ := fun z => Real.sin (2 * Real.pi * (k1 * z.1 + k2 * z.2))
      have ⟨hcm, hsm⟩ := cos_sin_mem_smoothPer2 k1 k2
      have hgc : ∀ z, gradVec c_k z = (-2 * Real.pi * s_k z) • WithLp.toLp 2 ![(k1 : ℝ), (k2 : ℝ)] := fun z => by
        ext i; fin_cases i
        · have hd : HasDerivAt (fun x => c_k (x, z.2))
              (-Real.sin (2 * Real.pi * (k1 * z.1 + k2 * z.2)) * (2 * Real.pi * k1)) z.1 := by
            have hlin : HasDerivAt (fun x : ℝ => 2 * Real.pi * (k1 * x + k2 * z.2)) (2 * Real.pi * k1) z.1 := by
              simpa using (((hasDerivAt_id z.1).const_mul (k1 : ℝ)).add_const ((k2 : ℝ) * z.2)).const_mul (2 * Real.pi)
            exact (Real.hasDerivAt_cos _).comp z.1 hlin
          simp [gradVec, s_k, hd.deriv]; ring
        · have hd : HasDerivAt (fun y => c_k (z.1, y))
              (-Real.sin (2 * Real.pi * (k1 * z.1 + k2 * z.2)) * (2 * Real.pi * k2)) z.2 := by
            have hlin : HasDerivAt (fun y : ℝ => 2 * Real.pi * (k1 * z.1 + k2 * y)) (2 * Real.pi * k2) z.2 := by
              simpa using (((hasDerivAt_id z.2).const_mul (k2 : ℝ)).const_add ((k1 : ℝ) * z.1)).const_mul (2 * Real.pi)
            exact (Real.hasDerivAt_cos _).comp z.2 hlin
          simp [gradVec, s_k, hd.deriv]; ring
      have hgs : ∀ z, gradVec s_k z = (2 * Real.pi * c_k z) • WithLp.toLp 2 ![(k1 : ℝ), (k2 : ℝ)] := fun z => by
        ext i; fin_cases i
        · have hd : HasDerivAt (fun x => s_k (x, z.2))
              (Real.cos (2 * Real.pi * (k1 * z.1 + k2 * z.2)) * (2 * Real.pi * k1)) z.1 := by
            have hlin : HasDerivAt (fun x : ℝ => 2 * Real.pi * (k1 * x + k2 * z.2)) (2 * Real.pi * k1) z.1 := by
              simpa using (((hasDerivAt_id z.1).const_mul (k1 : ℝ)).add_const ((k2 : ℝ) * z.2)).const_mul (2 * Real.pi)
            exact (Real.hasDerivAt_sin _).comp z.1 hlin
          simp [gradVec, c_k, hd.deriv]; ring
        · have hd : HasDerivAt (fun y => s_k (z.1, y))
              (Real.cos (2 * Real.pi * (k1 * z.1 + k2 * z.2)) * (2 * Real.pi * k2)) z.2 := by
            have hlin : HasDerivAt (fun y : ℝ => 2 * Real.pi * (k1 * z.1 + k2 * y)) (2 * Real.pi * k2) z.2 := by
              simpa using (((hasDerivAt_id z.2).const_mul (k2 : ℝ)).const_add ((k1 : ℝ) * z.1)).const_mul (2 * Real.pi)
            exact (Real.hasDerivAt_sin _).comp z.2 hlin
          simp [gradVec, c_k, hd.deriv]; ring
      have hknz : (k1 : ℝ) ^ 2 + (k2 : ℝ) ^ 2 ≠ 0 := by
        have : k1 ≠ 0 ∨ k2 ≠ 0 := by tauto
        rcases this with h | h
        · have : (k1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h; positivity
        · have : (k2 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h; positivity
      have hpi_ne : 2 * Real.pi ≠ 0 := by positivity
      have hi_trig : ∀ (f : ℝ × ℝ → ℝ), Continuous f → (∀ z, |f z| ≤ 1) →
          ∀ r : Fin 2, Integrable (fun z => f z * w z r) cell2 := fun f hf hfb r => by
        have hw_r := (EuclideanSpace.proj (𝕜 := ℝ) r).integrable_comp hw_int
        refine hw_r.norm.mono' (hf.aestronglyMeasurable.mul hw_r.aestronglyMeasurable) ?_
        filter_upwards with z
        rw [Real.norm_eq_abs, abs_mul]
        exact le_trans (mul_le_mul_of_nonneg_right (hfb z) (abs_nonneg _)) (by rw [one_mul, Real.norm_eq_abs]; rfl)
      have hsc_orth : ∀ (f : ℝ × ℝ → ℝ), Continuous f → (∀ z, |f z| ≤ 1) →
          (∫ z, f z * ((k1 : ℝ) * w z 0 + (k2 : ℝ) * w z 1) ∂cell2 = 0) →
          (∫ z, f z * (-(k2 : ℝ) * w z 0 + (k1 : ℝ) * w z 1) ∂cell2 = 0) →
          ∫ z, f z * w z j ∂cell2 = 0 := fun f hf hfb ha hb => by
        have h0 : Integrable (fun z => f z * w z 0) cell2 := hi_trig f hf hfb 0
        have h1 : Integrable (fun z => f z * w z 1) cell2 := hi_trig f hf hfb 1
        have ha' : (k1 : ℝ) * ∫ z, f z * w z 0 ∂cell2 + (k2 : ℝ) * ∫ z, f z * w z 1 ∂cell2 = 0 := by
          rw [← integral_const_mul, ← integral_const_mul, ← integral_add (h0.const_mul _) (h1.const_mul _)]
          convert ha using 1; congr 1; funext z; ring
        have hb' : -(k2 : ℝ) * ∫ z, f z * w z 0 ∂cell2 + (k1 : ℝ) * ∫ z, f z * w z 1 ∂cell2 = 0 := by
          rw [← integral_const_mul, ← integral_const_mul, ← integral_add (h0.const_mul _) (h1.const_mul _)]
          convert hb using 1; congr 1; funext z; ring
        fin_cases j
        · have : ((k1 : ℝ) ^ 2 + (k2 : ℝ) ^ 2) * ∫ z, f z * w z 0 ∂cell2 = 0 := by
            linear_combination (k1 : ℝ) * ha' - (k2 : ℝ) * hb'
          exact (mul_eq_zero.mp this).resolve_left hknz
        · have : ((k1 : ℝ) ^ 2 + (k2 : ℝ) ^ 2) * ∫ z, f z * w z 1 ∂cell2 = 0 := by
            linear_combination (k2 : ℝ) * ha' + (k1 : ℝ) * hb'
          exact (mul_eq_zero.mp this).resolve_left hknz
      have hs0 : ∫ z, s_k z * w z j ∂cell2 = 0 := by
        refine hsc_orth s_k (by fun_prop) (fun z => Real.abs_sin_le_one _) ?_ ?_
        · have h := hG c_k hcm
          have heq : (fun z => inner ℝ (w z) (gradVec c_k z)) =
              fun z => (-2 * Real.pi) * (s_k z * ((k1 : ℝ) * w z 0 + (k2 : ℝ) * w z 1)) := by
            funext z; rw [hgc z]
            simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; ring
          rw [heq, integral_const_mul] at h
          exact (mul_eq_zero.mp h).resolve_left (by linarith [Real.pi_pos])
        · have h := hJG c_k hcm
          have heq : (fun z => inner ℝ (w z) (rotVec (gradVec c_k z))) =
              fun z => (-2 * Real.pi) * (s_k z * (-(k2 : ℝ) * w z 0 + (k1 : ℝ) * w z 1)) := by
            funext z; rw [hgc z]
            simp [rotVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; ring
          rw [heq, integral_const_mul] at h
          exact (mul_eq_zero.mp h).resolve_left (by linarith [Real.pi_pos])
      have hc0 : ∫ z, c_k z * w z j ∂cell2 = 0 := by
        refine hsc_orth c_k (by fun_prop) (fun z => Real.abs_cos_le_one _) ?_ ?_
        · have h := hG s_k hsm
          have heq : (fun z => inner ℝ (w z) (gradVec s_k z)) =
              fun z => (2 * Real.pi) * (c_k z * ((k1 : ℝ) * w z 0 + (k2 : ℝ) * w z 1)) := by
            funext z; rw [hgs z]
            simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; ring
          rw [heq, integral_const_mul] at h
          exact (mul_eq_zero.mp h).resolve_left hpi_ne
        · have h := hJG s_k hsm
          have heq : (fun z => inner ℝ (w z) (rotVec (gradVec s_k z))) =
              fun z => (2 * Real.pi) * (c_k z * (-(k2 : ℝ) * w z 0 + (k1 : ℝ) * w z 1)) := by
            funext z; rw [hgs z]
            simp [rotVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; ring
          rw [heq, integral_const_mul] at h
          exact (mul_eq_zero.mp h).resolve_left hpi_ne
      have heuler : ∀ z : ℝ × ℝ,
          ((w z j : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (k1 * z.1 + k2 * z.2)) =
          ((c_k z * w z j : ℝ) : ℂ) - Complex.I * ((s_k z * w z j : ℝ) : ℂ) := fun z => by
        rw [show (-2 : ℂ) * Real.pi * Complex.I * ((k1 : ℂ) * z.1 + k2 * z.2) =
            (-(2 * Real.pi * (k1 * z.1 + k2 * z.2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, ← Complex.ofReal_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_neg, Real.sin_neg]
        dsimp only [c_k, s_k]; push_cast; ring
      simp_rw [heuler]
      have hic_r : Integrable (fun z => c_k z * w z j) cell2 :=
        hi_trig c_k (by fun_prop) (fun z => Real.abs_cos_le_one _) j
      have his_r : Integrable (fun z => s_k z * w z j) cell2 :=
        hi_trig s_k (by fun_prop) (fun z => Real.abs_sin_le_one _) j
      rw [integral_sub (f := fun z => ((c_k z * w z j : ℝ) : ℂ))
        (g := fun z => Complex.I * ((s_k z * w z j : ℝ) : ℂ))
        (Complex.ofRealCLM.integrable_comp hic_r)
        ((Complex.ofRealCLM.integrable_comp his_r).const_mul Complex.I), integral_const_mul]
      have ic1 : ∫ z, ((c_k z * w z j : ℝ) : ℂ) ∂cell2 = ((∫ z, c_k z * w z j ∂cell2 : ℝ) : ℂ) :=
        Complex.ofRealCLM.integral_comp_comm hic_r
      have is1 : ∫ z, ((s_k z * w z j : ℝ) : ℂ) ∂cell2 = ((∫ z, s_k z * w z j ∂cell2 : ℝ) : ℂ) :=
        Complex.ofRealCLM.integral_comp_comm his_r
      rw [ic1, is1, hc0, hs0]; simp
  -- Apply 1D Fourier completeness twice via Fubini
  have hcomp_zero : ∀ j : Fin 2, (fun z => w z j) =ᵐ[cell2] 0 := fun j => by
    have hj_mem : MemLp (fun z => ((w z j : ℝ) : ℂ)) 2 cell2 :=
      ((EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hw_mem).ofReal
    have hj_int : Integrable (fun z => ((w z j : ℝ) : ℂ)) cell2 := hj_mem.integrable one_le_two
    have hgk_ae : ∀ k2 : ℤ,
        (fun x => ∫ y, ((w (x, y) j : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * k2 * y) ∂cell) =ᵐ[cell] 0 := fun k2 => by
      let gk : ℝ → ℂ := fun x => ∫ y, ((w (x, y) j : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * k2 * y) ∂cell
      have hprod_int : Integrable (fun z : ℝ × ℝ => ((w z j : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * k2 * z.2)) cell2 := by
        refine hj_int.norm.mono' (hj_int.aestronglyMeasurable.mul (by fun_prop)) ?_
        filter_upwards with z
        rw [norm_mul, show (-2 : ℂ) * Real.pi * Complex.I * k2 * z.2 =
            ((-2 * Real.pi * k2 * z.2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hgk_mem : MemLp gk 2 cell := by
        have hsq_int : Integrable (fun z : ℝ × ℝ => ‖((w z j : ℝ) : ℂ)‖ ^ 2) cell2 :=
          integrable_sq_norm_of_memLp hj_mem
        have hsq_x : Integrable (fun x => ∫ y, ‖((w (x, y) j : ℝ) : ℂ)‖ ^ 2 ∂cell) cell :=
          hsq_int.integral_prod_left
        have hpw_le : ∀ᵐ x ∂cell, ‖gk x‖ ^ 2 ≤ ∫ y, ‖((w (x, y) j : ℝ) : ℂ)‖ ^ 2 ∂cell := by
          have hx_sq : ∀ᵐ x ∂cell, Integrable (fun y => ‖((w (x, y) j : ℝ) : ℂ)‖ ^ 2) cell :=
            (integrable_prod_iff hsq_int.aestronglyMeasurable).mp hsq_int |>.1
          have hx_i : ∀ᵐ x ∂cell, Integrable (fun y => ‖((w (x, y) j : ℝ) : ℂ)‖) cell :=
            hj_int.norm.prod_right_ae
          filter_upwards [hx_sq, hx_i] with x hsqi hi
          have h1 : ‖gk x‖ ≤ ∫ y, ‖((w (x, y) j : ℝ) : ℂ)‖ ∂cell := by
            refine (norm_integral_le_integral_norm _).trans ?_
            refine le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_))
            dsimp only
            rw [norm_mul, show (-2 : ℂ) * Real.pi * Complex.I * k2 * y =
                ((-2 * Real.pi * k2 * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one]
          set m := ∫ y, ‖((w (x, y) j : ℝ) : ℂ)‖ ∂cell
          have hvar : 0 ≤ ∫ y, (‖((w (x, y) j : ℝ) : ℂ)‖ - m) ^ 2 ∂cell :=
            integral_nonneg fun y => sq_nonneg _
          have hexp : ∫ y, (‖((w (x, y) j : ℝ) : ℂ)‖ - m) ^ 2 ∂cell =
              (∫ y, ‖((w (x, y) j : ℝ) : ℂ)‖ ^ 2 ∂cell) - m ^ 2 := by
            have hpw : (fun y => (‖((w (x, y) j : ℝ) : ℂ)‖ - m) ^ 2) =
                fun y => (‖((w (x, y) j : ℝ) : ℂ)‖ ^ 2 - (2 * m) * ‖((w (x, y) j : ℝ) : ℂ)‖) + m ^ 2 := by
              funext y; ring
            rw [hpw, integral_add (f := fun y => ‖((w (x, y) j : ℝ) : ℂ)‖ ^ 2 - (2 * m) * ‖((w (x, y) j : ℝ) : ℂ)‖)
                (g := fun _ => m ^ 2) (hsqi.sub (hi.const_mul (2 * m))) (integrable_const _),
              integral_sub hsqi (hi.const_mul (2 * m)), integral_const_mul, integral_const,
              cell_real_univ, one_smul]
            ring
          have hsq1 : ‖gk x‖ ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          linarith
        refine (memLp_two_iff_integrable_sq_norm hprod_int.integral_prod_left.aestronglyMeasurable).mpr ?_
        refine hsq_x.mono' (hprod_int.integral_prod_left.aestronglyMeasurable.norm.pow 2) ?_
        filter_upwards [hpw_le] with x hx
        rwa [Real.norm_of_nonneg (sq_nonneg _)]
      refine fourier1_zero_of_orth hgk_mem fun k1 => ?_
      have hprod2 : Integrable (fun z : ℝ × ℝ =>
          ((w z j : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (k1 * z.1 + k2 * z.2))) cell2 := by
        refine hj_int.norm.mono' (hj_int.aestronglyMeasurable.mul (by fun_prop)) ?_
        filter_upwards with z
        rw [norm_mul, show (-2 : ℂ) * Real.pi * Complex.I * (k1 * z.1 + k2 * z.2) =
            ((-2 * Real.pi * (k1 * z.1 + k2 * z.2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have heq_fub : ∫ x, gk x * Complex.exp (-2 * Real.pi * Complex.I * k1 * x) ∂cell =
          ∫ z, ((w z j : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (k1 * z.1 + k2 * z.2)) ∂cell2 := by
        change _ = ∫ z, _ ∂(cell.prod cell)
        rw [integral_prod _ hprod2]
        congr 1; funext x
        rw [← integral_mul_const]
        congr 1; funext y
        rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
      rw [heq_fub, hcomp_eq j k1 k2]
    have hall : ∀ᵐ x ∂cell, ∀ k2 : ℤ,
        ∫ y, ((w (x, y) j : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * k2 * y) ∂cell = 0 :=
      ae_all_iff.mpr hgk_ae
    have hx_mem : ∀ᵐ x ∂cell, MemLp (fun y => ((w (x, y) j : ℝ) : ℂ)) 2 cell := by
      have hi_sq : Integrable (fun z => ‖((w z j : ℝ) : ℂ)‖ ^ 2) cell2 :=
        integrable_sq_norm_of_memLp hj_mem
      have hx_sq : ∀ᵐ x ∂cell, Integrable (fun y => ‖((w (x, y) j : ℝ) : ℂ)‖ ^ 2) cell :=
        (integrable_prod_iff hi_sq.aestronglyMeasurable).mp hi_sq |>.1
      have hx_meas : ∀ᵐ x ∂cell, AEStronglyMeasurable (fun y => ((w (x, y) j : ℝ) : ℂ)) cell :=
        hj_int.prod_right_ae.mono fun x hx => hx.aestronglyMeasurable
      filter_upwards [hx_sq, hx_meas] with x hsq hm
      exact memLp_two_iff_integrable_sq_norm hm |>.mpr hsq
    have hxy : ∀ᵐ x ∂cell, ∀ᵐ y ∂cell, w (x, y) j = 0 := by
      filter_upwards [hall, hx_mem] with x hx0 hxm
      have h0 := fourier1_zero_of_orth hxm hx0
      filter_upwards [h0] with y hy
      exact Complex.ofReal_eq_zero.mp hy
    have hmeas : MeasurableSet {z : ℝ × ℝ | w z j = 0} := by
      exact (measurableSet_eq_fun ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp
        (Lp.stronglyMeasurable w).measurable) measurable_const)
    exact (Measure.ae_prod_iff_ae_ae hmeas).mpr hxy
  have hae : (w : ℝ × ℝ → Vec2) =ᵐ[cell2] 0 := by
    filter_upwards [hcomp_zero 0, hcomp_zero 1] with z h0 h1
    ext i; fin_cases i <;> assumption
  exact Lp.ext (hae.trans (Lp.coeFn_zero Vec2 2 cell2).symm)

/-! ## Part 4: Variational Homogenization, Keller Duality, Lattice Change, and Main Theorem -/

private noncomputable def gradLp (ψ : ℝ × ℝ → ℝ) (hψ : ψ ∈ SmoothPer2) : Lp Vec2 2 cell2 :=
  (smoothPer2_grad_memLp hψ).toLp (gradVec ψ)

private noncomputable def gradSub : Submodule ℝ (Lp Vec2 2 cell2) :=
  (Submodule.span ℝ {u : Lp Vec2 2 cell2 | ∃ (ψ : ℝ × ℝ → ℝ) (hψ : ψ ∈ SmoothPer2),
    u = gradLp ψ hψ}).topologicalClosure

private lemma L2_norm_sq_eq_integral (u : Lp Vec2 2 cell2) :
    ‖u‖ ^ 2 = ∫ z, ‖u z‖ ^ 2 ∂cell2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  congr 1; funext z; exact real_inner_self_eq_norm_sq (u z)

private lemma cellP_one_eq : cellP (1 : Mat2) = cell2 := by
  have : (fun y : ℝ × ℝ => toPair (matVec 1 (ofPair y))) = id := by
    funext ⟨x, y⟩; simp [toPair, ofPair, matVec_one]
  simp [cellP, this]

private lemma isGradField_iff_mem_gradSub {g : ℝ × ℝ → Vec2} :
    IsGradFieldLattice 1 g ↔ ∃ hg : MemLp g 2 cell2, hg.toLp g ∈ gradSub := by
  have hdense : ∀ u ∈ gradSub, ∀ ε : ℝ, 0 < ε →
      ∃ (ψ : ℝ × ℝ → ℝ) (hψ : ψ ∈ SmoothPer2), ‖u - gradLp ψ hψ‖ < ε := by
    intro u hu ε hε
    rw [gradSub, ← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hu
    obtain ⟨v, hv, hdist⟩ := hu ε hε
    have hv_eq : ∃ (ψ : ℝ × ℝ → ℝ) (hψ : ψ ∈ SmoothPer2), v = gradLp ψ hψ := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨ψ, hψ, rfl⟩; exact ⟨ψ, hψ, rfl⟩
      · have h0_mem : ((fun _ => (0 : ℝ)) : ℝ × ℝ → ℝ) ∈ SmoothPer2 :=
          smoothPer2_iff.mpr ⟨contDiff_const, fun _ _ => rfl, fun _ _ => rfl⟩
        refine ⟨fun _ => 0, h0_mem, ?_⟩
        apply Lp.ext
        refine (Lp.coeFn_zero Vec2 2 cell2).trans ?_
        have hmem0 := smoothPer2_grad_memLp h0_mem
        filter_upwards [hmem0.coeFn_toLp] with z hz
        rw [show gradLp (fun _ => 0) h0_mem z = gradVec (fun _ => 0) z from hz]
        ext i; fin_cases i <;> simp [gradVec]
      · rintro _ _ _ _ ⟨ψ1, h1, rfl⟩ ⟨ψ2, h2, rfl⟩
        obtain ⟨hc1, hx1, hy1⟩ := smoothPer2_iff.mp h1
        obtain ⟨hc2, hx2, hy2⟩ := smoothPer2_iff.mp h2
        have hadd : (fun z => ψ1 z + ψ2 z) ∈ SmoothPer2 :=
          smoothPer2_iff.mpr ⟨hc1.add hc2, fun x y => by rw [hx1, hx2], fun x y => by rw [hy1, hy2]⟩
        refine ⟨fun z => ψ1 z + ψ2 z, hadd, ?_⟩
        apply Lp.ext
        refine ((Lp.coeFn_add (gradLp ψ1 h1) (gradLp ψ2 h2)).trans ?_).trans
          (smoothPer2_grad_memLp hadd).coeFn_toLp.symm
        filter_upwards [(smoothPer2_grad_memLp h1).coeFn_toLp, (smoothPer2_grad_memLp h2).coeFn_toLp] with z hz1 hz2
        change gradLp ψ1 h1 z + gradLp ψ2 h2 z = gradVec (fun z => ψ1 z + ψ2 z) z
        rw [show gradLp ψ1 h1 z = gradVec ψ1 z from hz1, show gradLp ψ2 h2 z = gradVec ψ2 z from hz2]
        ext i; fin_cases i
        · have d1 : DifferentiableAt ℝ (fun x => ψ1 (x, z.2)) z.1 :=
            (hc1.differentiable (by simp) z).comp z.1 (differentiableAt_id.prodMk (differentiableAt_const _))
          have d2 : DifferentiableAt ℝ (fun x => ψ2 (x, z.2)) z.1 :=
            (hc2.differentiable (by simp) z).comp z.1 (differentiableAt_id.prodMk (differentiableAt_const _))
          simp only [PiLp.add_apply, gradVec, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
          exact (deriv_add d1 d2).symm
        · have d1 : DifferentiableAt ℝ (fun y => ψ1 (z.1, y)) z.2 :=
            (hc1.differentiable (by simp) z).comp z.2 ((differentiableAt_const _).prodMk differentiableAt_id)
          have d2 : DifferentiableAt ℝ (fun y => ψ2 (z.1, y)) z.2 :=
            (hc2.differentiable (by simp) z).comp z.2 ((differentiableAt_const _).prodMk differentiableAt_id)
          simp only [PiLp.add_apply, gradVec, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          exact (deriv_add d1 d2).symm
      · rintro c _ _ ⟨ψ1, h1, rfl⟩
        obtain ⟨hc1, hx1, hy1⟩ := smoothPer2_iff.mp h1
        have hsm : (fun z => c * ψ1 z) ∈ SmoothPer2 :=
          smoothPer2_iff.mpr ⟨contDiff_const.mul hc1, fun x y => by rw [hx1], fun x y => by rw [hy1]⟩
        refine ⟨fun z => c * ψ1 z, hsm, ?_⟩
        apply Lp.ext
        refine ((Lp.coeFn_smul c (gradLp ψ1 h1)).trans ?_).trans
          (smoothPer2_grad_memLp hsm).coeFn_toLp.symm
        filter_upwards [(smoothPer2_grad_memLp h1).coeFn_toLp] with z hz1
        change c • gradLp ψ1 h1 z = gradVec (fun z => c * ψ1 z) z
        rw [show gradLp ψ1 h1 z = gradVec ψ1 z from hz1]
        ext i; fin_cases i
        · have d1 : DifferentiableAt ℝ (fun x => ψ1 (x, z.2)) z.1 :=
            (hc1.differentiable (by simp) z).comp z.1 (differentiableAt_id.prodMk (differentiableAt_const _))
          simp [gradVec, deriv_const_mul c d1]
        · have d1 : DifferentiableAt ℝ (fun y => ψ1 (z.1, y)) z.2 :=
            (hc1.differentiable (by simp) z).comp z.2 ((differentiableAt_const _).prodMk differentiableAt_id)
          simp [gradVec, deriv_const_mul c d1]
    obtain ⟨ψ, hψ, rfl⟩ := hv_eq
    exact ⟨ψ, hψ, by simpa [dist_eq_norm] using hdist⟩
  constructor
  · rintro ⟨hg, happrox⟩
    rw [cellP_one_eq] at hg happrox
    refine ⟨hg, ?_⟩
    rw [gradSub, ← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨ψ, hψ, hlt⟩ := happrox (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨gradLp ψ hψ, Submodule.subset_span ⟨ψ, hψ, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hnsq : ‖hg.toLp g - gradLp ψ hψ‖ ^ 2 = ∫ z, ‖g z - gradVec ψ z‖ ^ 2 ∂cell2 := by
      rw [L2_norm_sq_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (hg.toLp g) (gradLp ψ hψ), hg.coeFn_toLp,
        (smoothPer2_grad_memLp hψ).coeFn_toLp] with z hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, show gradLp ψ hψ z = gradVec ψ z from h2]
    nlinarith [norm_nonneg (hg.toLp g - gradLp ψ hψ)]
  · rintro ⟨hg, hmem⟩
    rw [IsGradFieldLattice, cellP_one_eq]
    refine ⟨hg, fun ε hε => ?_⟩
    obtain ⟨ψ, hψ, hlt⟩ := hdense (hg.toLp g) hmem (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
    refine ⟨ψ, hψ, ?_⟩
    have hnsq : ‖hg.toLp g - gradLp ψ hψ‖ ^ 2 = ∫ z, ‖g z - gradVec ψ z‖ ^ 2 ∂cell2 := by
      rw [L2_norm_sq_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (hg.toLp g) (gradLp ψ hψ), hg.coeFn_toLp,
        (smoothPer2_grad_memLp hψ).coeFn_toLp] with z hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, show gradLp ψ hψ z = gradVec ψ z from h2]
    rw [← hnsq]
    have hsq := Real.sq_sqrt hε.le
    nlinarith [norm_nonneg (hg.toLp g - gradLp ψ hψ)]

private lemma gradSub_integral_zero (v : Lp Vec2 2 cell2) (hv : v ∈ gradSub) :
    ∫ z, v z ∂cell2 = 0 := by
  have hcont : Continuous (fun w : Lp Vec2 2 cell2 => ∫ z, w z ∂cell2) := by
    have hlip : ∀ w : Lp Vec2 2 cell2, ‖∫ z, w z ∂cell2‖ ≤ ‖w‖ := fun w => by
      have h1 := norm_integral_le_integral_norm (fun z => w z) (μ := cell2)
      set mv := ∫ z, ‖w z‖ ∂cell2
      have hsq_i : Integrable (fun z => ‖w z‖ ^ 2) cell2 :=
        integrable_sq_norm_of_memLp (Lp.memLp w)
      have hni : Integrable (fun z => ‖w z‖) cell2 := ((Lp.memLp w).integrable one_le_two).norm
      have hvar : 0 ≤ ∫ z, (‖w z‖ - mv) ^ 2 ∂cell2 := integral_nonneg fun _ => sq_nonneg _
      have hexp : ∫ z, (‖w z‖ - mv) ^ 2 ∂cell2 = (∫ z, ‖w z‖ ^ 2 ∂cell2) - mv ^ 2 := by
        have hpw : (fun z => (‖w z‖ - mv) ^ 2) = fun z => (‖w z‖ ^ 2 - (2 * mv) * ‖w z‖) + mv ^ 2 := by
          funext z; ring
        rw [hpw, integral_add (f := fun z => ‖w z‖ ^ 2 - (2 * mv) * ‖w z‖) (g := fun _ => mv ^ 2)
            (hsq_i.sub (hni.const_mul (2 * mv))) (integrable_const _),
          integral_sub hsq_i (hni.const_mul (2 * mv)), integral_const_mul, integral_const,
          cell2_real_univ, one_smul]; ring
      rw [← L2_norm_sq_eq_integral] at hexp
      nlinarith [norm_nonneg w]
    refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun w1 w2 => ?_)
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    have : ∫ z, w1 z ∂cell2 - ∫ z, w2 z ∂cell2 = ∫ z, (w1 - w2 : Lp Vec2 2 cell2) z ∂cell2 := by
      rw [← integral_sub ((Lp.memLp w1).integrable one_le_two) ((Lp.memLp w2).integrable one_le_two)]
      exact integral_congr_ae (Lp.coeFn_sub w1 w2).symm
    rw [this]; exact hlip (w1 - w2)
  let zeroMean : Submodule ℝ (Lp Vec2 2 cell2) :=
    { carrier := {w | ∫ z, w z ∂cell2 = 0}
      zero_mem' := by
        change ∫ z, (0 : Lp Vec2 2 cell2) z ∂cell2 = 0
        rw [integral_congr_ae (Lp.coeFn_zero Vec2 2 cell2)]; simp
      add_mem' := fun {a b} ha hb => by
        change ∫ z, (a + b : Lp Vec2 2 cell2) z ∂cell2 = 0
        rw [integral_congr_ae (Lp.coeFn_add a b)]
        change ∫ z, (a z + b z) ∂cell2 = 0
        rw [integral_add ((Lp.memLp a).integrable one_le_two) ((Lp.memLp b).integrable one_le_two),
          ha, hb, add_zero]
      smul_mem' := fun c {a} ha => by
        change ∫ z, (c • a : Lp Vec2 2 cell2) z ∂cell2 = 0
        rw [integral_congr_ae (Lp.coeFn_smul c a)]
        change ∫ z, c • a z ∂cell2 = 0
        rw [integral_smul, ha, smul_zero] }
  have hle : gradSub ≤ zeroMean := by
    refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_eq hcont continuous_const)
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨ψ, hψ, rfl⟩
    change ∫ z, gradLp ψ hψ z ∂cell2 = 0
    have hae : (gradLp ψ hψ : ℝ × ℝ → Vec2) =ᵐ[cell2] gradVec ψ := (smoothPer2_grad_memLp hψ).coeFn_toLp
    rw [integral_congr_ae hae]
    exact smoothPer2_integral_grad_zero hψ
  exact hle hv

private noncomputable def constLp (c : Vec2) : Lp Vec2 2 cell2 :=
  (memLp_const c).toLp (fun _ => c)

private noncomputable def rotLp : Lp Vec2 2 cell2 →ₗᵢ[ℝ] Lp Vec2 2 cell2 :=
  let m := fun u : Lp Vec2 2 cell2 => rotVecLI.toContinuousLinearMap.comp_memLp' (Lp.memLp u)
  let mk := fun u : Lp Vec2 2 cell2 => (m u).toLp (fun z => rotVecLI.toContinuousLinearMap (u z))
  have hcoe : ∀ u, (mk u : ℝ × ℝ → Vec2) =ᵐ[cell2] fun z => rotVec (u z) :=
    fun u => (m u).coeFn_toLp
  { toFun := mk
    map_add' := fun u v => by
      apply Lp.ext
      filter_upwards [hcoe (u + v), Lp.coeFn_add (mk u) (mk v), hcoe u, hcoe v,
        Lp.coeFn_add u v] with z h1 h2 h3 h4 h5
      rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
      exact rotVecLI.map_add (u z) (v z)
    map_smul' := fun c u => by
      apply Lp.ext
      simp only [RingHom.id_apply]
      filter_upwards [hcoe (c • u), Lp.coeFn_smul c (mk u), hcoe u,
        Lp.coeFn_smul c u] with z h1 h2 h3 h4
      rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply]
      exact rotVecLI.map_smul c (u z)
    norm_map' := fun u => by
      have hsq : ‖mk u‖ ^ 2 = ‖u‖ ^ 2 := by
        rw [L2_norm_sq_eq_integral, L2_norm_sq_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [hcoe u] with z hz
        rw [hz, norm_rotVec]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

private noncomputable def rotInvLp : Lp Vec2 2 cell2 →ₗᵢ[ℝ] Lp Vec2 2 cell2 :=
  let m := fun u : Lp Vec2 2 cell2 => rotVecInvLI.toContinuousLinearMap.comp_memLp' (Lp.memLp u)
  let mk := fun u : Lp Vec2 2 cell2 => (m u).toLp (fun z => rotVecInvLI.toContinuousLinearMap (u z))
  have hcoe : ∀ u, (mk u : ℝ × ℝ → Vec2) =ᵐ[cell2] fun z => rotVecInv (u z) :=
    fun u => (m u).coeFn_toLp
  { toFun := mk
    map_add' := fun u v => by
      apply Lp.ext
      filter_upwards [hcoe (u + v), Lp.coeFn_add (mk u) (mk v), hcoe u, hcoe v,
        Lp.coeFn_add u v] with z h1 h2 h3 h4 h5
      rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
      exact rotVecInvLI.map_add (u z) (v z)
    map_smul' := fun c u => by
      apply Lp.ext
      simp only [RingHom.id_apply]
      filter_upwards [hcoe (c • u), Lp.coeFn_smul c (mk u), hcoe u,
        Lp.coeFn_smul c u] with z h1 h2 h3 h4
      rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply]
      exact rotVecInvLI.map_smul c (u z)
    norm_map' := fun u => by
      have hsq : ‖mk u‖ ^ 2 = ‖u‖ ^ 2 := by
        rw [L2_norm_sq_eq_integral, L2_norm_sq_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [hcoe u] with z hz
        rw [hz, show ‖rotVecInv (u z)‖ = ‖u z‖ by
          rw [← norm_rotVec (rotVecInv (u z)), rotVec_rotVecInv]]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

private lemma rotLp_coeFn (u : Lp Vec2 2 cell2) :
    (rotLp u : ℝ × ℝ → Vec2) =ᵐ[cell2] fun z => rotVec (u z) :=
  (rotVecLI.toContinuousLinearMap.comp_memLp' (Lp.memLp u)).coeFn_toLp

private lemma rotInvLp_coeFn (u : Lp Vec2 2 cell2) :
    (rotInvLp u : ℝ × ℝ → Vec2) =ᵐ[cell2] fun z => rotVecInv (u z) :=
  (rotVecInvLI.toContinuousLinearMap.comp_memLp' (Lp.memLp u)).coeFn_toLp

private lemma divFree_eq_rot_gradSub {w : Lp Vec2 2 cell2}
    (hmean : ∫ z, w z ∂cell2 = 0)
    (horth : ∀ ψ ∈ SmoothPer2, ∫ z, inner ℝ (w z) (gradVec ψ z) ∂cell2 = 0) :
    ∃ g : Lp Vec2 2 cell2, g ∈ gradSub ∧ w = rotLp g := by
  have : CompleteSpace gradSub := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let u : Lp Vec2 2 cell2 := rotInvLp w
  let gs : gradSub := gradSub.orthogonalProjectionOnto u
  let g : Lp Vec2 2 cell2 := gs.1
  refine ⟨g, gs.prop, ?_⟩
  let r : Lp Vec2 2 cell2 := u - g
  suffices hr0 : r = 0 by
    have : u = g := sub_eq_zero.mp hr0
    apply Lp.ext
    filter_upwards [rotLp_coeFn g, show (rotInvLp w : ℝ × ℝ → Vec2) =ᵐ[cell2] g by rw [← this],
      rotInvLp_coeFn w] with z h1 h2 h3
    rw [h1, ← h2, h3, rotVec_rotVecInv]
  have hr_mean : ∫ z, r z ∂cell2 = 0 := by
    have hr_sub : ∫ z, r z ∂cell2 = ∫ z, u z ∂cell2 - ∫ z, g z ∂cell2 := by
      rw [← integral_sub ((Lp.memLp u).integrable one_le_two) ((Lp.memLp g).integrable one_le_two)]
      refine integral_congr_ae (Lp.coeFn_sub u g)
    have hu_mean : ∫ z, u z ∂cell2 = 0 := by
      have : ∫ z, u z ∂cell2 = ∫ z, rotVecInvLI.toContinuousLinearMap (w z) ∂cell2 :=
        integral_congr_ae (rotInvLp_coeFn w)
      rw [this, rotVecInvLI.toContinuousLinearMap.integral_comp_comm ((Lp.memLp w).integrable one_le_two),
        hmean, map_zero]
    have hg_mean : ∫ z, g z ∂cell2 = 0 := gradSub_integral_zero g gs.prop
    rw [hr_sub, hu_mean, hg_mean, sub_zero]
  have hr_G : ∀ ψ ∈ SmoothPer2, ∫ z, inner ℝ (r z) (gradVec ψ z) ∂cell2 = 0 := fun ψ hψ => by
    have hmem : gradLp ψ hψ ∈ gradSub :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨ψ, hψ, rfl⟩)
    have hor : inner ℝ (u - g) (gradLp ψ hψ) = 0 := by
      have hsp : g = gradSub.starProjection u := rfl
      have := Submodule.inner_right_of_mem_orthogonal hmem (hsp ▸ gradSub.sub_starProjection_mem_orthogonal u)
      simpa [real_inner_comm] using this
    rw [L2.inner_def] at hor
    rw [← hor]
    refine integral_congr_ae ?_
    filter_upwards [(smoothPer2_grad_memLp hψ).coeFn_toLp] with z hz
    rw [show gradLp ψ hψ z = gradVec ψ z from hz]
  have hr_JG : ∀ ψ ∈ SmoothPer2, ∫ z, inner ℝ (r z) (rotVec (gradVec ψ z)) ∂cell2 = 0 := fun ψ hψ => by
    have h1 : ∫ z, inner ℝ (u z) (rotVec (gradVec ψ z)) ∂cell2 = 0 := by
      have heq : (fun z => inner ℝ (u z) (rotVec (gradVec ψ z))) =ᵐ[cell2]
          fun z => -inner ℝ (w z) (gradVec ψ z) := by
        filter_upwards [rotInvLp_coeFn w] with z hz
        rw [hz]
        simp [rotVecInv, rotVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      rw [integral_congr_ae heq, integral_neg, horth ψ hψ, neg_zero]
    have h2 : ∫ z, inner ℝ (g z) (rotVec (gradVec ψ z)) ∂cell2 = 0 := by
      have hker : ∀ v ∈ gradSub, inner ℝ v (rotLp (gradLp ψ hψ)) = 0 := by
        intro v hv
        have hsub : (Submodule.span ℝ {u : Lp Vec2 2 cell2 | ∃ (φ : ℝ × ℝ → ℝ) (hφ : φ ∈ SmoothPer2),
            u = gradLp φ hφ}) ≤ (Submodule.span ℝ {rotLp (gradLp ψ hψ)})ᗮ := by
          refine Submodule.span_le.mpr ?_
          rintro _ ⟨φ, hφ, rfl⟩
          rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
          rw [L2.inner_def]
          have heq : (fun z => inner ℝ (gradLp φ hφ z) (rotLp (gradLp ψ hψ) z)) =ᵐ[cell2]
              fun z => inner ℝ (gradVec φ z) (rotVec (gradVec ψ z)) := by
            filter_upwards [(smoothPer2_grad_memLp hφ).coeFn_toLp, rotLp_coeFn (gradLp ψ hψ),
              (smoothPer2_grad_memLp hψ).coeFn_toLp] with z h1' h2' h3'
            rw [show gradLp φ hφ z = gradVec φ z from h1', h2', show gradLp ψ hψ z = gradVec ψ z from h3']
          rw [integral_congr_ae heq]
          exact smoothPer2_orth_J hφ hψ
        have hcl_sub : gradSub ≤ (Submodule.span ℝ {rotLp (gradLp ψ hψ)})ᗮ :=
          Submodule.topologicalClosure_minimal _ hsub (Submodule.isClosed_orthogonal _)
        exact (Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hcl_sub hv))
      have hgg := hker g gs.prop
      rw [L2.inner_def] at hgg
      rw [← hgg]
      refine integral_congr_ae ?_
      filter_upwards [rotLp_coeFn (gradLp ψ hψ), (smoothPer2_grad_memLp hψ).coeFn_toLp] with z h1' h2'
      rw [h1', show gradLp ψ hψ z = gradVec ψ z from h2']
    have heq : (fun z => inner ℝ (r z) (rotVec (gradVec ψ z))) =ᵐ[cell2]
        fun z => inner ℝ (u z) (rotVec (gradVec ψ z)) - inner ℝ (g z) (rotVec (gradVec ψ z)) := by
      filter_upwards [Lp.coeFn_sub u g] with z hz
      rw [hz, Pi.sub_apply, inner_sub_left]
    rw [integral_congr_ae heq, integral_sub]
    · rw [h1, h2, sub_self]
    · refine Integrable.congr (L2.integrable_inner u (rotLp (gradLp ψ hψ))) ?_
      filter_upwards [rotLp_coeFn (gradLp ψ hψ), (smoothPer2_grad_memLp hψ).coeFn_toLp] with z h1' h2'
      rw [h1', show gradLp ψ hψ z = gradVec ψ z from h2']
    · refine Integrable.congr (L2.integrable_inner g (rotLp (gradLp ψ hψ))) ?_
      filter_upwards [rotLp_coeFn (gradLp ψ hψ), (smoothPer2_grad_memLp hψ).coeFn_toLp] with z h1' h2'
      rw [h1', show gradLp ψ hψ z = gradVec ψ z from h2']
  exact fourier2_zero_of_orth hr_mean hr_G hr_JG

/-! ### Checkerboard matrix field & rotation operator `U` -/

private noncomputable def checkerField (A B : Mat2) (z : ℝ × ℝ) : Mat2 :=
  if z ∈ checker then A else B

private lemma checkerField_aem {μ : Measure (ℝ × ℝ)} (A B : Mat2) {u : ℝ × ℝ → Vec2}
    (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun z => matVec (checkerField A B z) (u z)) μ := by
  have hpw : (fun z => matVec (checkerField A B z) (u z)) =
      checker.piecewise (fun z => matVec A (u z)) (fun z => matVec B (u z)) := by
    funext z; dsimp only [checkerField, Set.piecewise]; split_ifs <;> rfl
  rw [hpw]
  refine AEStronglyMeasurable.piecewise measurableSet_checker ?_ ?_
  · exact ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
      (by fun_prop : Continuous fun v : Vec2 => A.mulVec v.ofLp)).comp_aestronglyMeasurable hu.restrict
  · exact ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
      (by fun_prop : Continuous fun v : Vec2 => B.mulVec v.ofLp)).comp_aestronglyMeasurable hu.restrict

private lemma checkerField_rot90_inv {A : Mat2} (hA : A.PosDef) :
    ∀ᵐ z ∂cell2, checkerField A A⁻¹ (rot90 z) = (checkerField A A⁻¹ z)⁻¹ := by
  have hd : IsUnit A.det := isUnit_iff_ne_zero.mpr (posDef_diag_det_pos hA).2.2.ne'
  filter_upwards [checker_rot90_ae] with z hz
  dsimp only [checkerField]
  by_cases h : z ∈ checker
  · rw [if_pos h, if_neg (by simpa [h] using hz)]
  · rw [if_neg h, if_pos (hz.mpr h), Matrix.nonsing_inv_nonsing_inv A hd]

private lemma matVec_bounds_of_posDef {M : Mat2} (hM : M.PosDef) :
    ∃ (α β : ℝ), 0 < α ∧ 0 < β ∧
      (∀ v : Vec2, α * ‖v‖ ^ 2 ≤ inner ℝ (matVec M v) v) ∧
      (∀ v : Vec2, ‖matVec M v‖ ≤ β * ‖v‖) := by
  have hS := (posDef_iff_isSymm_quad.mp hM).1
  have hs := mat2_isSymm_iff.mp hS
  let tr : ℝ := M 0 0 + M 1 1
  let Δ : ℝ := (M 0 0 - M 1 1) ^ 2 + 4 * M 1 0 ^ 2
  have hΔ : 0 ≤ Δ := by dsimp [Δ]; positivity
  let α : ℝ := (tr - Real.sqrt Δ) / 2
  let β : ℝ := (tr + Real.sqrt Δ) / 2
  have hdet := (posDef_diag_det_pos hM).2.2
  have htr := add_pos (posDef_diag_det_pos hM).1 (posDef_diag_det_pos hM).2.1
  have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ
  have hprod : α * β = M.det := by rw [mat2_det_eq, hs]; dsimp [α, β, tr, Δ] at hsq ⊢; nlinarith
  have hα_pos : 0 < α := by
    have hβ_pos : 0 < β := by dsimp [β]; linarith [Real.sqrt_nonneg Δ]
    nlinarith
  have hβ_pos : 0 < β := by dsimp [β]; linarith [Real.sqrt_nonneg Δ]
  refine ⟨α, β, hα_pos, hβ_pos, ?_, ?_⟩
  · intro v
    have hdiff_psd : (M - α • 1).PosSemidef := by
      have hds : (M - α • 1).IsSymm := by change _ᵀ = _; simp [hS.eq]
      have hd_eq : (M - α • 1).det = 0 := by
        rw [mat2_det_eq]; simp [hs]; dsimp [α, tr, Δ] at hsq ⊢; nlinarith
      have h00 : 0 ≤ (M - α • 1) 0 0 := by
        simp; dsimp [α, tr]
        have : (M 0 0 - M 1 1) ^ 2 ≤ Δ := by dsimp [Δ]; nlinarith [sq_nonneg (M 1 0)]
        have : |M 0 0 - M 1 1| ≤ Real.sqrt Δ := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt this
        linarith [neg_abs_le (M 0 0 - M 1 1)]
      have h11 : 0 ≤ (M - α • 1) 1 1 := by
        simp; dsimp [α, tr]
        have : (M 0 0 - M 1 1) ^ 2 ≤ Δ := by dsimp [Δ]; nlinarith [sq_nonneg (M 1 0)]
        have : |M 0 0 - M 1 1| ≤ Real.sqrt Δ := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt this
        linarith [le_abs_self (M 0 0 - M 1 1)]
      exact posSemidef_of_symm_diag_det hds h00 h11 hd_eq.ge
    have hnn := (posSemidef_iff_isSymm_quad.mp hdiff_psd).2 v
    rw [matVec_sub_mat, matVec_smul_mat, matVec_one, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq] at hnn
    linarith
  · intro v
    have hup_psd : (β • 1 - M).PosSemidef := by
      have hds : (β • 1 - M).IsSymm := by change _ᵀ = _; simp [hS.eq]
      have hd_eq : (β • 1 - M).det = 0 := by
        rw [mat2_det_eq]; simp [hs]; dsimp [β, tr, Δ] at hsq ⊢; nlinarith
      have h00 : 0 ≤ (β • 1 - M) 0 0 := by
        simp; dsimp [β, tr]
        have : (M 0 0 - M 1 1) ^ 2 ≤ Δ := by dsimp [Δ]; nlinarith [sq_nonneg (M 1 0)]
        have : |M 0 0 - M 1 1| ≤ Real.sqrt Δ := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt this
        linarith [le_abs_self (M 0 0 - M 1 1)]
      have h11 : 0 ≤ (β • 1 - M) 1 1 := by
        simp; dsimp [β, tr]
        have : (M 0 0 - M 1 1) ^ 2 ≤ Δ := by dsimp [Δ]; nlinarith [sq_nonneg (M 1 0)]
        have : |M 0 0 - M 1 1| ≤ Real.sqrt Δ := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt this
        linarith [neg_abs_le (M 0 0 - M 1 1)]
      exact posSemidef_of_symm_diag_det hds h00 h11 hd_eq.ge
    have hub_quad : inner ℝ (matVec M v) v ≤ β * ‖v‖ ^ 2 := by
      have hnn := (posSemidef_iff_isSymm_quad.mp hup_psd).2 v
      rw [matVec_sub_mat, matVec_smul_mat, matVec_one, inner_sub_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq] at hnn
      linarith
    have hch : ‖matVec M v‖ ^ 2 = tr * inner ℝ (matVec M v) v - M.det * ‖v‖ ^ 2 := by
      have hnorm : ∀ w : Vec2, ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := fun w => by
        simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
        exact Real.sq_sqrt (by positivity)
      rw [hnorm, hnorm, mat2_det_eq]
      simp only [matVec, mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, hs, tr]
      ring
    have htr_ab : tr = α + β := by dsimp [α, β]; ring
    have hsq_b : ‖matVec M v‖ ^ 2 ≤ (β * ‖v‖) ^ 2 := by
      rw [hch, htr_ab, ← hprod, mul_pow]
      nlinarith [hub_quad, add_pos hα_pos hβ_pos]
    nlinarith [mul_nonneg hβ_pos.le (norm_nonneg v), norm_nonneg (matVec M v)]

private lemma checker_homog_exist_unique {A B : Mat2} (hA : A.PosDef) (hB : B.PosDef) :
    ∃ Sbar : Mat2, IsHomogLattice 1 (checkerField A B) Sbar ∧ Sbar.PosDef ∧
      ∀ M : Mat2, IsHomogLattice 1 (checkerField A B) M → M = Sbar := by
  let S := checkerField A B
  have hS_symm : ∀ z, (S z).IsSymm := fun z => by
    dsimp [S, checkerField]; split_ifs
    · exact (posDef_iff_isSymm_quad.mp hA).1
    · exact (posDef_iff_isSymm_quad.mp hB).1
  obtain ⟨αA, βA, hαA, hβA, hlbA, hubA⟩ := matVec_bounds_of_posDef hA
  obtain ⟨αB, βB, hαB, hβB, hlbB, hubB⟩ := matVec_bounds_of_posDef hB
  let α := min αA αB
  let β := max βA βB
  have hα : 0 < α := lt_min hαA hαB
  have hβ : 0 < β := lt_of_lt_of_le hβA (le_max_left _ _)
  have hlb : ∀ z v, α * ‖v‖ ^ 2 ≤ inner ℝ (matVec (S z) v) v := fun z v => by
    dsimp [S, checkerField]; split_ifs
    · exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)) (hlbA v)
    · exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)) (hlbB v)
  have hub : ∀ z v, ‖matVec (S z) v‖ ≤ β * ‖v‖ := fun z v => by
    dsimp [S, checkerField]; split_ifs
    · exact le_trans (hubA v) (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · exact le_trans (hubB v) (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hS_memLp : ∀ (u : Lp Vec2 2 cell2), MemLp (fun z => matVec (S z) (u z)) 2 cell2 := fun u => by
    have hm : AEStronglyMeasurable (fun z => matVec (S z) (u z)) cell2 :=
      checkerField_aem A B (Lp.aestronglyMeasurable u)
    have hsm : MemLp (fun z => β * ‖u z‖) 2 cell2 := (Lp.memLp u).norm.const_mul β
    exact hsm.mono hm (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (mul_nonneg hβ.le (norm_nonneg _))]; exact hub z (u z))
  let SLp : Lp Vec2 2 cell2 → Lp Vec2 2 cell2 := fun u => (hS_memLp u).toLp _
  have hSLp_coe : ∀ u, (SLp u : ℝ × ℝ → Vec2) =ᵐ[cell2] fun z => matVec (S z) (u z) :=
    fun u => (hS_memLp u).coeFn_toLp
  have hconst_coe : ∀ c : Vec2, (constLp c : ℝ × ℝ → Vec2) =ᵐ[cell2] fun _ => c :=
    fun c => (memLp_const c).coeFn_toLp
  have hSLp_add : ∀ u v, SLp (u + v) = SLp u + SLp v := fun u v => by
    apply Lp.ext
    filter_upwards [hSLp_coe (u + v), Lp.coeFn_add (SLp u) (SLp v),
      hSLp_coe u, hSLp_coe v, Lp.coeFn_add u v] with z h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, matVec_add]
  have hSLp_smul : ∀ (c : ℝ) u, SLp (c • u) = c • SLp u := fun c u => by
    apply Lp.ext
    filter_upwards [hSLp_coe (c • u), Lp.coeFn_smul c (SLp u),
      hSLp_coe u, Lp.coeFn_smul c u] with z h1 h2 h3 h4
    rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, matVec_smul]
  have hSLp_sub : ∀ u v, SLp (u - v) = SLp u - SLp v := fun u v => by
    have hn : -v = (-1 : ℝ) • v := by simp
    rw [sub_eq_add_neg, hn, hSLp_add, hSLp_smul]
    simp [sub_eq_add_neg]
  have hSLp_symm : ∀ u v, inner ℝ (SLp u) v = inner ℝ u (SLp v) := fun u v => by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hSLp_coe u, hSLp_coe v] with z h1 h2
    rw [h1, h2, inner_matVec_symm (hS_symm z)]
  have hSLp_lb : ∀ u, α * ‖u‖ ^ 2 ≤ inner ℝ (SLp u) u := fun u => by
    rw [L2_norm_sq_eq_integral, ← integral_const_mul, L2.inner_def]
    refine integral_mono_ae ((integrable_sq_norm_of_memLp (Lp.memLp u)).const_mul α) (L2.integrable_inner (SLp u) u) ?_
    filter_upwards [hSLp_coe u] with z hz
    rw [hz]; exact hlb z (u z)
  have hSLp_ub : ∀ u, ‖SLp u‖ ≤ β * ‖u‖ := fun u => by
    have hnsq : ‖SLp u‖ ^ 2 ≤ (β * ‖u‖) ^ 2 := by
      rw [L2_norm_sq_eq_integral, mul_pow, L2_norm_sq_eq_integral, ← integral_const_mul]
      refine integral_mono_ae
        (integrable_sq_norm_of_memLp (Lp.memLp (SLp u)))
        ((integrable_sq_norm_of_memLp (Lp.memLp u)).const_mul (β ^ 2)) ?_
      filter_upwards [hSLp_coe u] with z hz
      rw [hz]; have := hub z (u z)
      have hsq1 : ‖matVec (S z) (u z)‖ ^ 2 ≤ (β * ‖u z‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) this 2
      rw [mul_pow] at hsq1; exact hsq1
    have hsq2 : ‖SLp u‖ ^ 2 ≤ (β * ‖u‖) ^ 2 := hnsq
    nlinarith [norm_nonneg (SLp u), mul_nonneg hβ.le (norm_nonneg u)]
  -- Existence & uniqueness of corrector g_q ∈ gradSub via parallelogram law
  have hcorr : ∀ q : Vec2, ∃! g : Lp Vec2 2 cell2, g ∈ gradSub ∧
      ∀ h ∈ gradSub, inner ℝ (SLp (constLp q + g)) h = 0 := fun q => by
    let E : Lp Vec2 2 cell2 → ℝ := fun g => inner ℝ (SLp (constLp q + g)) (constLp q + g)
    have hE_nn : ∀ g, 0 ≤ E g := fun g => le_trans (by positivity) (hSLp_lb (constLp q + g))
    have hE_par : ∀ g1 g2,
        E g1 + E g2 = 2 * E ((1 / 2 : ℝ) • (g1 + g2)) +
          (1 / 2 : ℝ) * inner ℝ (SLp (g1 - g2)) (g1 - g2) := fun g1 g2 => by
      dsimp only [E]
      set x1 := constLp q + g1
      set x2 := constLp q + g2
      have ha : constLp q + (1 / 2 : ℝ) • (g1 + g2) = (1 / 2 : ℝ) • (x1 + x2) := by
        dsimp only [x1, x2]; module
      have hb : g1 - g2 = x1 - x2 := by dsimp only [x1, x2]; abel
      rw [ha, hb,
        show SLp ((1 / 2 : ℝ) • (x1 + x2)) = (1 / 2 : ℝ) • (SLp x1 + SLp x2) by rw [hSLp_smul, hSLp_add],
        hSLp_sub]
      simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
        inner_sub_left, inner_sub_right]
      ring
    have hbdd : BddBelow (E '' (gradSub : Set (Lp Vec2 2 cell2))) := ⟨0, by rintro _ ⟨g, _, rfl⟩; exact hE_nn g⟩
    have hne : (E '' (gradSub : Set (Lp Vec2 2 cell2))).Nonempty := ⟨E 0, 0, gradSub.zero_mem, rfl⟩
    let m : ℝ := sInf (E '' (gradSub : Set (Lp Vec2 2 cell2)))
    have hmin_seq : ∀ k : ℕ, ∃ g ∈ gradSub, E g < m + ((k + 1 : ℕ) : ℝ)⁻¹ := fun k => by
      have hlt : m < m + ((k + 1 : ℕ) : ℝ)⁻¹ := by
        have : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)⁻¹ := by positivity
        linarith
      obtain ⟨_, ⟨g, hg, rfl⟩, hgl⟩ := exists_lt_of_csInf_lt hne hlt
      exact ⟨g, hg, hgl⟩
    choose gs hgs_mem hgs_lt using hmin_seq
    have hcauchy : CauchySeq gs := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (4 / (α * ε ^ 2))
      refine ⟨N, fun j hj k hk => ?_⟩
      rw [dist_eq_norm]
      have hmid : (1 / 2 : ℝ) • (gs j + gs k) ∈ gradSub :=
        gradSub.smul_mem _ (gradSub.add_mem (hgs_mem j) (hgs_mem k))
      have hml : m ≤ E ((1 / 2 : ℝ) • (gs j + gs k)) := csInf_le hbdd ⟨_, hmid, rfl⟩
      have hpar := hE_par (gs j) (gs k)
      have hlb_d := hSLp_lb (gs j - gs k)
      have hj_i : ((j + 1 : ℕ) : ℝ)⁻¹ < α * ε ^ 2 / 4 := by
        have h1 : 4 / (α * ε ^ 2) < ((j + 1 : ℕ) : ℝ) := by
          exact lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hj)
        exact (inv_lt_comm₀ (by positivity) (by positivity)).mp (by
          rw [show (α * ε ^ 2 / 4)⁻¹ = 4 / (α * ε ^ 2) by field_simp]; exact h1)
      have hk_i : ((k + 1 : ℕ) : ℝ)⁻¹ < α * ε ^ 2 / 4 := by
        have h1 : 4 / (α * ε ^ 2) < ((k + 1 : ℕ) : ℝ) := by
          exact lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hk)
        exact (inv_lt_comm₀ (by positivity) (by positivity)).mp (by
          rw [show (α * ε ^ 2 / 4)⁻¹ = 4 / (α * ε ^ 2) by field_simp]; exact h1)
      have : α * ‖gs j - gs k‖ ^ 2 < α * ε ^ 2 := by linarith [hgs_lt j, hgs_lt k]
      have hsq : ‖gs j - gs k‖ ^ 2 < ε ^ 2 := lt_of_mul_lt_mul_left this hα.le
      exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hsq
    haveI : CompleteSpace gradSub := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    obtain ⟨g0, hg0_mem, hg0_lim⟩ := cauchySeq_tendsto_of_isComplete
      (Submodule.isClosed_topologicalClosure _).isComplete hgs_mem hcauchy
    have hE_cont : Continuous E := by
      have hS_cont : Continuous SLp := by
        refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal β) fun u v => ?_).continuous
        rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hβ.le]
        have : SLp u - SLp v = SLp (u - v) := (hSLp_sub u v).symm
        rw [this]; exact hSLp_ub (u - v)
      exact (hS_cont.comp (continuous_const.add continuous_id)).inner (continuous_const.add continuous_id)
    have hE_min : ∀ g ∈ gradSub, E g0 ≤ E g := fun g hg => by
      have hlimE : Tendsto (fun k => E (gs k)) atTop (𝓝 (E g0)) := (hE_cont.tendsto g0).comp hg0_lim
      have hle_m : E g0 ≤ m := le_of_tendsto_of_tendsto' hlimE
        (by
          have ht : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
          simpa using ht.const_add m)
        (fun k => (hgs_lt k).le)
      exact le_trans hle_m (csInf_le hbdd ⟨g, hg, rfl⟩)
    have hor : ∀ h ∈ gradSub, inner ℝ (SLp (constLp q + g0)) h = 0 := fun h hh => by
      have hquad : ∀ t : ℝ, 0 ≤ 2 * t * inner ℝ (SLp (constLp q + g0)) h + t ^ 2 * inner ℝ (SLp h) h := fun t => by
        have h1 := hE_min (g0 + t • h) (gradSub.add_mem hg0_mem (gradSub.smul_mem t hh))
        dsimp only [E] at h1
        rw [show constLp q + (g0 + t • h) = (constLp q + g0) + t • h by abel,
          show SLp ((constLp q + g0) + t • h) = SLp (constLp q + g0) + t • SLp h by
            rw [hSLp_add, hSLp_smul]] at h1
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at h1 ⊢
        have hsym : inner ℝ (SLp h) (constLp q) + inner ℝ (SLp h) g0 =
            inner ℝ (SLp (constLp q + g0)) h := by
          rw [← inner_add_right, hSLp_symm, real_inner_comm]
        have hsym' : t * inner ℝ (SLp h) (constLp q) + t * inner ℝ (SLp h) g0 =
            t * inner ℝ (SLp (constLp q + g0)) h := by
          rw [← mul_add, hsym]
        have ht2 : t * (t * inner ℝ (SLp h) h) = t ^ 2 * inner ℝ (SLp h) h := by ring
        linarith [h1, hsym', ht2]
      by_contra hne0
      set a := inner ℝ (SLp (constLp q + g0)) h
      set b := inner ℝ (SLp h) h
      have hb_nn : 0 ≤ b := le_trans (by positivity) (hSLp_lb h)
      by_cases hb0 : b = 0
      · have := hquad (-a)
        rw [hb0] at this; nlinarith [sq_pos_of_ne_zero hne0]
      · have hbp : 0 < b := lt_of_le_of_ne hb_nn (Ne.symm hb0)
        have := hquad (-a / b)
        have : 2 * (-a / b) * a + (-a / b) ^ 2 * b = -(a ^ 2 / b) := by field_simp [hbp.ne']; ring
        have : 0 < a ^ 2 / b := by positivity
        linarith
    refine ⟨g0, ⟨hg0_mem, hor⟩, ?_⟩
    rintro g1 ⟨hg1_mem, hor1⟩
    have hd_mem : g1 - g0 ∈ gradSub := gradSub.sub_mem hg1_mem hg0_mem
    have h0 : inner ℝ (SLp (g1 - g0)) (g1 - g0) = 0 := by
      have h1 := hor1 (g1 - g0) hd_mem
      have h2 := hor (g1 - g0) hd_mem
      have hsub : SLp (g1 - g0) = SLp (constLp q + g1) - SLp (constLp q + g0) := by
        rw [show g1 - g0 = (constLp q + g1) - (constLp q + g0) by abel, hSLp_sub]
      rw [hsub, inner_sub_left, h1, h2, sub_self]
    have := hSLp_lb (g1 - g0)
    have hsq0 : ‖g1 - g0‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖g1 - g0‖, hα, h0]
    have hnorm0 : ‖g1 - g0‖ = 0 := sq_eq_zero_iff.mp hsq0
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  choose gFn hgFn_spec hgFn_uniq using hcorr
  have hgFn_add : ∀ q1 q2, gFn (q1 + q2) = gFn q1 + gFn q2 := fun q1 q2 => by
    have hc_add : ∀ q1 q2 : Vec2, constLp (q1 + q2) = constLp q1 + constLp q2 := fun q1 q2 => by
      apply Lp.ext
      filter_upwards [hconst_coe (q1 + q2), Lp.coeFn_add (constLp q1) (constLp q2),
        hconst_coe q1, hconst_coe q2] with z h1 h2 h3 h4
      rw [h1, h2, Pi.add_apply, h3, h4]
    have hc_smul : ∀ (c : ℝ) (q : Vec2), constLp (c • q) = c • constLp q := fun c q => by
      apply Lp.ext
      filter_upwards [hconst_coe (c • q), Lp.coeFn_smul c (constLp q),
        hconst_coe q] with z h1 h2 h3
      rw [h1, h2, Pi.smul_apply, h3]
    refine (hgFn_uniq (q1 + q2) (gFn q1 + gFn q2) ⟨gradSub.add_mem (hgFn_spec q1).1 (hgFn_spec q2).1, fun h hh => ?_⟩).symm
    rw [hc_add, show constLp q1 + constLp q2 + (gFn q1 + gFn q2) = (constLp q1 + gFn q1) + (constLp q2 + gFn q2) by abel,
      hSLp_add, inner_add_left, (hgFn_spec q1).2 h hh, (hgFn_spec q2).2 h hh, add_zero]
  have hgFn_smul : ∀ (c : ℝ) q, gFn (c • q) = c • gFn q := fun c q => by
    refine (hgFn_uniq (c • q) (c • gFn q) ⟨gradSub.smul_mem c (hgFn_spec q).1, fun h hh => ?_⟩).symm
    have hc : constLp (c • q) = c • constLp q := by
      apply Lp.ext
      filter_upwards [hconst_coe (c • q), Lp.coeFn_smul c (constLp q),
        hconst_coe q] with z h1 h2 h3
      rw [h1, h2, Pi.smul_apply, h3]
    rw [hc, ← smul_add, hSLp_smul, real_inner_smul_left, (hgFn_spec q).2 h hh, mul_zero]
  let fluxLin : Vec2 →ₗ[ℝ] Vec2 :=
    { toFun := fun q => ∫ z, (SLp (constLp q + gFn q)) z ∂cell2
      map_add' := fun q1 q2 => by
        rw [hgFn_add]
        have hc : constLp (q1 + q2) = constLp q1 + constLp q2 := by
          apply Lp.ext
          filter_upwards [hconst_coe (q1 + q2), Lp.coeFn_add (constLp q1) (constLp q2),
            hconst_coe q1, hconst_coe q2] with z h1 h2 h3 h4
          rw [h1, h2, Pi.add_apply, h3, h4]
        rw [hc, show constLp q1 + constLp q2 + (gFn q1 + gFn q2) = (constLp q1 + gFn q1) + (constLp q2 + gFn q2) by abel,
          hSLp_add, integral_congr_ae (Lp.coeFn_add _ _)]
        exact integral_add ((Lp.memLp _).integrable one_le_two) ((Lp.memLp _).integrable one_le_two)
      map_smul' := fun c q => by
        rw [hgFn_smul]
        have hc : constLp (c • q) = c • constLp q := by
          apply Lp.ext
          filter_upwards [hconst_coe (c • q), Lp.coeFn_smul c (constLp q),
            hconst_coe q] with z h1 h2 h3
          rw [h1, h2, Pi.smul_apply, h3]
        rw [hc, ← smul_add, hSLp_smul, integral_congr_ae (Lp.coeFn_smul c _)]
        change ∫ z, c • (SLp (constLp q + gFn q)) z ∂cell2 = c • ∫ z, (SLp (constLp q + gFn q)) z ∂cell2
        exact integral_smul c _ }
  let Sbar : Mat2 := Matrix.of fun i j => fluxLin (EuclideanSpace.single j 1) i
  have hSbar_apply : ∀ q : Vec2, matVec Sbar q = fluxLin q := fun q => by
    have hq : q = q 0 • EuclideanSpace.single 0 1 + q 1 • EuclideanSpace.single 1 1 := by
      ext i; fin_cases i <;> simp [PiLp.single_apply]
    conv_rhs => rw [hq]
    rw [map_add, map_smul, map_smul]
    ext i; fin_cases i <;> simp [matVec, Sbar] <;> ring
  have hSbar_quad : ∀ q1 q2 : Vec2,
      inner ℝ (matVec Sbar q1) q2 = inner ℝ (SLp (constLp q1 + gFn q1)) (constLp q2 + gFn q2) := fun q1 q2 => by
    rw [hSbar_apply]
    dsimp only [fluxLin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [inner_add_right, (hgFn_spec q1).2 _ (hgFn_spec q2).1, add_zero, L2.inner_def]
    have hl : inner ℝ (∫ z, SLp (constLp q1 + gFn q1) z ∂cell2) q2 =
        ∫ z, inner ℝ (SLp (constLp q1 + gFn q1) z) q2 ∂cell2 := by
      have := ((InnerProductSpace.toDual ℝ Vec2 q2).integral_comp_comm
        ((Lp.memLp (SLp (constLp q1 + gFn q1))).integrable one_le_two)).symm
      simpa [InnerProductSpace.toDual_apply_apply, real_inner_comm] using this
    rw [hl]
    refine integral_congr_ae ?_
    filter_upwards [hconst_coe q2] with z hz
    rw [hz]
  have hSbar_pd : Sbar.PosDef := by
    rw [posDef_iff_isSymm_quad]
    refine ⟨?_, fun q hq => ?_⟩
    · ext i j
      have h1 := hSbar_quad (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
      have h2 := hSbar_quad (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
      have heq : inner ℝ (SLp (constLp (EuclideanSpace.single j 1) + gFn (EuclideanSpace.single j 1)))
          (constLp (EuclideanSpace.single i 1) + gFn (EuclideanSpace.single i 1)) =
          inner ℝ (SLp (constLp (EuclideanSpace.single i 1) + gFn (EuclideanSpace.single i 1)))
          (constLp (EuclideanSpace.single j 1) + gFn (EuclideanSpace.single j 1)) := by
        rw [hSLp_symm, real_inner_comm]
      have hentry : ∀ a b : Fin 2,
          inner ℝ (matVec Sbar (EuclideanSpace.single b 1)) (EuclideanSpace.single a 1) = Sbar a b :=
        fun a b => by simp [EuclideanSpace.inner_eq_star_dotProduct, matVec, PiLp.single_apply]
      change Sbar j i = Sbar i j
      rw [← hentry j i, ← hentry i j, h1, heq, ← h2]
    · rw [hSbar_quad]
      have hlb1 := hSLp_lb (constLp q + gFn q)
      have hor_c : inner ℝ (constLp q) (gFn q) = 0 := by
        have hmean0 : ∫ z, (gFn q) z ∂cell2 = 0 := gradSub_integral_zero (gFn q) (hgFn_spec q).1
        rw [L2.inner_def]
        have heq : (fun z => inner ℝ (constLp q z) (gFn q z)) =ᵐ[cell2] fun z => inner ℝ q (gFn q z) := by
          filter_upwards [hconst_coe q] with z hz; rw [hz]
        rw [integral_congr_ae heq]
        have := ((InnerProductSpace.toDual ℝ Vec2 q).integral_comp_comm ((Lp.memLp (gFn q)).integrable one_le_two)).symm
        exact Eq.symm (by simpa [InnerProductSpace.toDual_apply_apply, hmean0] using this)
      have hpyth : ‖constLp q + gFn q‖ ^ 2 = ‖q‖ ^ 2 + ‖gFn q‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
          hor_c, real_inner_comm (constLp q) (gFn q), hor_c, real_inner_self_eq_norm_sq,
          real_inner_self_eq_norm_sq]
        have hc_n : ‖constLp q‖ ^ 2 = ‖q‖ ^ 2 := by
          rw [L2_norm_sq_eq_integral, integral_congr_ae (by
            filter_upwards [hconst_coe q] with z hz; rw [hz]),
            integral_const, cell2_real_univ, one_smul]
        linarith
      have hqp : 0 < ‖q‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hq)
      nlinarith [sq_nonneg ‖gFn q‖]
  have hhom : IsHomogLattice 1 S Sbar := fun q => by
    refine ⟨(gFn q : ℝ × ℝ → Vec2), ?_, ?_, ?_⟩
    · exact isGradField_iff_mem_gradSub.mpr ⟨Lp.memLp (gFn q), by
        simpa [Lp.toLp_coeFn] using (hgFn_spec q).1⟩
    · intro ψ hψ
      rw [cellP_one_eq]
      have h0 := (hgFn_spec q).2 (gradLp ψ hψ) (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨ψ, hψ, rfl⟩))
      rw [L2.inner_def] at h0
      rw [← h0]
      refine integral_congr_ae ?_
      filter_upwards [hSLp_coe (constLp q + gFn q),
        Lp.coeFn_add (constLp q) (gFn q), hconst_coe q,
        (smoothPer2_grad_memLp hψ).coeFn_toLp] with z h1 h2 h3 h4
      rw [h1, h2, Pi.add_apply, h3, show gradLp ψ hψ z = gradVec ψ z from h4]
    · rw [cellP_one_eq, hSbar_apply]
      dsimp only [fluxLin, LinearMap.coe_mk, AddHom.coe_mk]
      refine integral_congr_ae ?_
      filter_upwards [hSLp_coe (constLp q + gFn q),
        Lp.coeFn_add (constLp q) (gFn q), hconst_coe q] with z h1 h2 h3
      rw [h1, h2, Pi.add_apply, h3]
  refine ⟨Sbar, hhom, hSbar_pd, ?_⟩
  intro M hM
  have hMq : ∀ q : Vec2, matVec M q = matVec Sbar q := fun q => by
    obtain ⟨g, hg, hor, havg⟩ := hM q
    obtain ⟨hgm, hg_sub⟩ := isGradField_iff_mem_gradSub.mp hg
    have hg_eq : hgm.toLp g = gFn q := by
      refine hgFn_uniq q (hgm.toLp g) ⟨hg_sub, fun h hh => ?_⟩
      have hsub_zero : ∀ v ∈ gradSub, inner ℝ (SLp (constLp q + hgm.toLp g)) v = 0 := by
        intro v hv
        have hle : Submodule.span ℝ {u : Lp Vec2 2 cell2 | ∃ (ψ : ℝ × ℝ → ℝ) (hψ : ψ ∈ SmoothPer2),
            u = gradLp ψ hψ} ≤ (Submodule.span ℝ {SLp (constLp q + hgm.toLp g)})ᗮ := by
          refine Submodule.span_le.mpr ?_
          rintro _ ⟨ψ, hψ, rfl⟩
          rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
          rw [L2.inner_def]
          have heq : (fun z => inner ℝ (SLp (constLp q + hgm.toLp g) z) (gradLp ψ hψ z)) =ᵐ[cell2]
              fun z => inner ℝ (matVec (S z) (q + g z)) (gradVec ψ z) := by
            filter_upwards [hSLp_coe (constLp q + hgm.toLp g),
              Lp.coeFn_add (constLp q) (hgm.toLp g), hconst_coe q,
              hgm.coeFn_toLp, (smoothPer2_grad_memLp hψ).coeFn_toLp] with z h1 h2 h3 h4 h5
            rw [h1, h2, Pi.add_apply, h3, h4, show gradLp ψ hψ z = gradVec ψ z from h5]
          rw [integral_congr_ae heq]
          simpa [cellP_one_eq] using hor ψ hψ
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp
          (Submodule.topologicalClosure_minimal _ hle (Submodule.isClosed_orthogonal _) hv)
      exact hsub_zero h hh
    rw [← havg, cellP_one_eq, hSbar_apply]
    dsimp only [fluxLin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← hg_eq]
    refine integral_congr_ae ?_
    filter_upwards [hSLp_coe (constLp q + hgm.toLp g),
      Lp.coeFn_add (constLp q) (hgm.toLp g), hconst_coe q, hgm.coeFn_toLp] with z h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4]
  ext i j
  have := congrArg (fun v : Vec2 => v i) (hMq (EuclideanSpace.single j 1))
  simpa [matVec, PiLp.single_apply] using this

private lemma checker_rot90_op_maps_gradSub (g : Lp Vec2 2 cell2) (hg : g ∈ gradSub) :
    ∃ g' ∈ gradSub, (g' : ℝ × ℝ → Vec2) =ᵐ[cell2] fun z => rotVecInv (g (rot90 z)) := by
  let compRot : Lp Vec2 2 cell2 →ₗᵢ[ℝ] Lp Vec2 2 cell2 :=
    Lp.compMeasurePreservingₗᵢ ℝ rot90 rot90_measurePreserving
  let U : Lp Vec2 2 cell2 →ₗᵢ[ℝ] Lp Vec2 2 cell2 := rotInvLp.comp compRot
  have hU_coe : ∀ u : Lp Vec2 2 cell2, (U u : ℝ × ℝ → Vec2) =ᵐ[cell2] fun z => rotVecInv (u (rot90 z)) := fun u => by
    have h1 := rotInvLp_coeFn (compRot u)
    have h2 : (compRot u : ℝ × ℝ → Vec2) =ᵐ[cell2] fun z => u (rot90 z) :=
      Lp.coeFn_compMeasurePreserving u rot90_measurePreserving
    filter_upwards [h1, h2] with z hz1 hz2
    change rotInvLp (compRot u) z = rotVecInv (u (rot90 z))
    rw [hz1, hz2]
  have hU_mem : U g ∈ gradSub := by
    have hpre : Submodule.span ℝ {u : Lp Vec2 2 cell2 | ∃ (ψ : ℝ × ℝ → ℝ) (hψ : ψ ∈ SmoothPer2),
        u = gradLp ψ hψ} ≤ gradSub.comap U.toLinearMap := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨ψ, hψ, rfl⟩
      obtain ⟨hc, h1, h2⟩ := smoothPer2_iff.mp hψ
      obtain ⟨hg1, hg2⟩ := smoothPer2_grad_periodic hψ
      let ψ' : ℝ × ℝ → ℝ := fun z => ψ (-z.2, z.1)
      have hψ' : ψ' ∈ SmoothPer2 := smoothPer2_iff.mpr ⟨by fun_prop,
        fun x y => by dsimp [ψ']; exact h2 (-y) x,
        fun x y => by
          dsimp [ψ']
          have := h1 (-(y + 1)) x
          have heq : -(y + 1) + 1 = -y := by ring
          rw [heq] at this; exact this.symm⟩
      have hd : Differentiable ℝ ψ := hc.differentiable (by simp)
      have hgrad_eq : ∀ z : ℝ × ℝ, gradVec ψ' z = rotVecInv (gradVec ψ (-z.2, z.1)) := fun ⟨x, y⟩ => by
        ext i; fin_cases i
        · have hx : HasDerivAt (fun s : ℝ => ψ (-y, s)) (gradVec ψ (-y, x) 1) x :=
            ((hd (-y, x)).hasFDerivAt.comp_hasDerivAt x
              ((hasDerivAt_const x (-y)).prodMk (hasDerivAt_id x))).differentiableAt.hasDerivAt
          change deriv (fun s => ψ (-y, s)) x = gradVec ψ (-y, x) 1
          exact hx.deriv
        · have hy : HasDerivAt (fun t : ℝ => ψ (-t, x)) (-gradVec ψ (-y, x) 0) y := by
            have hraw := (hd (-y, x)).hasFDerivAt.comp_hasDerivAt y
              ((hasDerivAt_id y).neg.prodMk (hasDerivAt_const y x))
            have h1' : deriv (fun s : ℝ => ψ (s, x)) (-y) = fderiv ℝ ψ (-y, x) (1, 0) :=
              ((hd (-y, x)).hasFDerivAt.comp_hasDerivAt (-y)
                ((hasDerivAt_id (-y)).prodMk (hasDerivAt_const (-y) x))).deriv
            have heq_d : fderiv ℝ ψ (-y, x) (-1, 0) = -gradVec ψ (-y, x) 0 := by
              change fderiv ℝ ψ (-y, x) (-1, 0) = -deriv (fun s : ℝ => ψ (s, x)) (-y)
              rw [h1', show ((-1 : ℝ), (0 : ℝ)) = -((1 : ℝ), (0 : ℝ)) by ext <;> simp, map_neg]
            rw [← heq_d]; exact hraw
          change deriv (fun t => ψ (-t, x)) y = -gradVec ψ (-y, x) 0
          exact hy.deriv
      have hgrad_per_int : ∀ (u : ℝ × ℝ) (k1 k2 : ℤ), gradVec ψ (u.1 + k1, u.2 + k2) = gradVec ψ u := by
        rintro ⟨a, b⟩ k1 k2
        have hstep1 : ∀ k : ℤ, gradVec ψ (a + k, b) = gradVec ψ (a, b) := fun k => by
          induction k using Int.induction_on with
          | zero => simp
          | succ n ih =>
            have hs : a + ((↑n + 1 : ℤ) : ℝ) = (a + ((n : ℤ) : ℝ)) + 1 := by push_cast; ring
            rw [hs, hg1, ih]
          | pred n ih =>
            have hp : a + ((-(n : ℤ) - 1 : ℤ) : ℝ) + 1 = a + ((-(n : ℤ) : ℤ) : ℝ) := by push_cast; ring
            have := hg1 (a + ((-(n : ℤ) - 1 : ℤ) : ℝ)) b
            rw [hp] at this; exact this.symm.trans ih
        have hstep2 : ∀ k : ℤ, gradVec ψ (a + k1, b + k) = gradVec ψ (a + k1, b) := fun k => by
          induction k using Int.induction_on with
          | zero => simp
          | succ n ih =>
            have hs : b + ((↑n + 1 : ℤ) : ℝ) = (b + ((n : ℤ) : ℝ)) + 1 := by push_cast; ring
            rw [hs, hg2, ih]
          | pred n ih =>
            have hp : b + ((-(n : ℤ) - 1 : ℤ) : ℝ) + 1 = b + ((-(n : ℤ) : ℤ) : ℝ) := by push_cast; ring
            have := hg2 (a + k1) (b + ((-(n : ℤ) - 1 : ℤ) : ℝ))
            rw [hp] at this; exact this.symm.trans ih
        exact (hstep2 k2).trans (hstep1 k1)
      have hU_eq : U (gradLp ψ hψ) = gradLp ψ' hψ' := by
        apply Lp.ext
        filter_upwards [hU_coe (gradLp ψ hψ),
          rot90_measurePreserving.quasiMeasurePreserving.ae_eq_comp (smoothPer2_grad_memLp hψ).coeFn_toLp,
          (smoothPer2_grad_memLp hψ').coeFn_toLp] with ⟨x, y⟩ h1' h2' h3'
        rw [h1', show gradLp ψ hψ (rot90 (x, y)) = gradVec ψ (rot90 (x, y)) from h2',
          show gradLp ψ' hψ' (x, y) = gradVec ψ' (x, y) from h3', hgrad_eq (x, y)]
        congr 1
        dsimp only [rot90]
        rw [Int.fract, Int.fract]
        have := hgrad_per_int (-y, x) (-⌊-y⌋) (-⌊x⌋)
        simpa [sub_eq_add_neg] using this
      change U (gradLp ψ hψ) ∈ gradSub
      rw [hU_eq]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨ψ', hψ', rfl⟩)
    have hcl : IsClosed (gradSub.comap U.toLinearMap : Set (Lp Vec2 2 cell2)) :=
      (Submodule.isClosed_topologicalClosure _).preimage U.continuous
    exact Submodule.topologicalClosure_minimal _ hpre hcl hg
  exact ⟨U g, hU_mem, hU_coe g⟩

private lemma checker_homog_one {A' : Mat2} (hA' : A'.PosDef) :
    ∀ M : Mat2, IsHomogLattice 1 (checkerField A' A'⁻¹) M ↔ M = 1 := by
  obtain ⟨Sbar, hhom, hpd, huniq⟩ := checker_homog_exist_unique hA' (posDef_inv hA')
  suffices hSbar1 : Sbar = 1 by
    intro M
    exact ⟨fun hM => (huniq M hM).trans hSbar1, fun hM => by rw [hM]; exact hSbar1 ▸ hhom⟩
  obtain ⟨αA, βA, hαA, hβA, hlbA, hubA⟩ := matVec_bounds_of_posDef hA'
  obtain ⟨αB, βB, hαB, hβB, hlbB, hubB⟩ := matVec_bounds_of_posDef (posDef_inv hA')
  -- Core 5-line Keller duality miracle: Sbar (Sbar q) = q for all q : Vec2
  have hinv_sq : ∀ q : Vec2, matVec Sbar (matVec Sbar q) = q := fun q => by
    obtain ⟨g, hg, hor, havg⟩ := hhom q
    obtain ⟨hgm, hg_sub⟩ := isGradField_iff_mem_gradSub.mp hg
    let S' := checkerField A' A'⁻¹
    have hp_mem : MemLp (fun z => matVec (S' z) (q + g z)) 2 cell2 := by
      have hm : AEStronglyMeasurable (fun z => matVec (S' z) (q + g z)) cell2 :=
        checkerField_aem A' A'⁻¹ ((memLp_const q).add hgm).aestronglyMeasurable
      exact (((memLp_const q).add hgm).norm.const_mul (max βA βB)).mono hm (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (mul_nonneg (le_trans hβA.le (le_max_left _ _)) (norm_nonneg _))]
        dsimp only [S', checkerField]; split_ifs
        · exact le_trans (hubA _) (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
        · exact le_trans (hubB _) (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
    let pLp : Lp Vec2 2 cell2 := hp_mem.toLp _
    let wLp : Lp Vec2 2 cell2 := pLp - constLp (matVec Sbar q)
    have hw_mean : ∫ z, wLp z ∂cell2 = 0 := by
      rw [integral_congr_ae (Lp.coeFn_sub pLp (constLp (matVec Sbar q)))]
      change ∫ z, (pLp z - constLp (matVec Sbar q) z) ∂cell2 = 0
      rw [integral_sub ((Lp.memLp pLp).integrable one_le_two) ((Lp.memLp _).integrable one_le_two),
        integral_congr_ae hp_mem.coeFn_toLp,
        integral_congr_ae (show (constLp (matVec Sbar q) : ℝ × ℝ → Vec2) =ᵐ[cell2]
          fun _ => matVec Sbar q from (memLp_const (matVec Sbar q)).coeFn_toLp),
        integral_const, cell2_real_univ, one_smul]
      rw [cellP_one_eq] at havg; rw [havg, sub_self]
    have hw_orth : ∀ ψ ∈ SmoothPer2, ∫ z, inner ℝ (wLp z) (gradVec ψ z) ∂cell2 = 0 := fun ψ hψ => by
      have heq : (fun z => inner ℝ (wLp z) (gradVec ψ z)) =ᵐ[cell2]
          fun z => inner ℝ (matVec (S' z) (q + g z)) (gradVec ψ z) -
            inner ℝ (matVec Sbar q) (gradVec ψ z) := by
        filter_upwards [Lp.coeFn_sub pLp (constLp (matVec Sbar q)), hp_mem.coeFn_toLp,
          (memLp_const (matVec Sbar q)).coeFn_toLp] with z h1 h2 h3
        rw [h1, Pi.sub_apply, show pLp z = matVec (S' z) (q + g z) from h2,
          show constLp (matVec Sbar q) z = matVec Sbar q from h3, inner_sub_left]
      rw [integral_congr_ae heq, integral_sub]
      · have h1 := hor ψ hψ; rw [cellP_one_eq] at h1
        have h2 : ∫ z, inner ℝ (matVec Sbar q) (gradVec ψ z) ∂cell2 = 0 := by
          have := (InnerProductSpace.toDual ℝ Vec2 (matVec Sbar q)).integral_comp_comm
            ((smoothPer2_grad_memLp hψ).integrable one_le_two)
          simpa [InnerProductSpace.toDual_apply_apply, smoothPer2_integral_grad_zero hψ] using this
        rw [h1, h2, sub_self]
      · refine Integrable.congr (L2.integrable_inner pLp (gradLp ψ hψ)) ?_
        filter_upwards [hp_mem.coeFn_toLp, (smoothPer2_grad_memLp hψ).coeFn_toLp] with z h1 h2
        rw [show pLp z = matVec (S' z) (q + g z) from h1, show gradLp ψ hψ z = gradVec ψ z from h2]
      · refine Integrable.congr (L2.integrable_inner (constLp (matVec Sbar q)) (gradLp ψ hψ)) ?_
        filter_upwards [(memLp_const (matVec Sbar q)).coeFn_toLp, (smoothPer2_grad_memLp hψ).coeFn_toLp] with z h1 h2
        rw [show constLp (matVec Sbar q) z = matVec Sbar q from h1, show gradLp ψ hψ z = gradVec ψ z from h2]
    obtain ⟨gt, hgt_sub, hgt_eq⟩ := divFree_eq_rot_gradSub hw_mean hw_orth
    obtain ⟨h1, hh1_sub, hh1_ae⟩ := checker_rot90_op_maps_gradSub gt hgt_sub
    obtain ⟨h2, hh2_sub, hh2_ae⟩ := checker_rot90_op_maps_gradSub (hgm.toLp g) hg_sub
    let f : ℝ × ℝ → Vec2 := fun z => -(h1 z)
    have hSf_ae : (fun z => matVec (S' z) (matVec Sbar q + f z)) =ᵐ[cell2]
        fun z => q + rotVec (h2 z) := by
      have hp_rot := rot90_measurePreserving.quasiMeasurePreserving.ae_eq_comp hp_mem.coeFn_toLp
      have hgt_rot := rot90_measurePreserving.quasiMeasurePreserving.ae_eq_comp
        (hgt_eq ▸ rotLp_coeFn gt)
      have hw_rot := rot90_measurePreserving.quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_sub pLp (constLp (matVec Sbar q)))
      have hc_rot := rot90_measurePreserving.quasiMeasurePreserving.ae_eq_comp
        (show (constLp (matVec Sbar q) : ℝ × ℝ → Vec2) =ᵐ[cell2] fun _ => matVec Sbar q from
          (memLp_const (matVec Sbar q)).coeFn_toLp)
      have hg_rot := rot90_measurePreserving.quasiMeasurePreserving.ae_eq_comp hgm.coeFn_toLp
      filter_upwards [checkerField_rot90_inv hA', hp_rot, hgt_rot, hw_rot, hc_rot, hg_rot, hh1_ae, hh2_ae]
        with z hSinv hpr hgr hwr hcr hgr0 hh1z hh2z
      dsimp only [Function.comp] at hpr hgr hwr hcr hgr0
      have hfz : f z = rotVec (gt (rot90 z)) := by
        dsimp only [f]; rw [hh1z, ← rotVec_neg_inv]
      have harg : matVec Sbar q + f z = pLp (rot90 z) := by
        rw [hfz, ← hgr, hwr, Pi.sub_apply, hcr]; abel
      rw [harg, show pLp (rot90 z) = matVec (S' (rot90 z)) (q + g (rot90 z)) from hpr]
      have hdet_S : ∀ z', (S' z').det ≠ 0 := fun z' => by
        dsimp only [S', checkerField]; split_ifs
        · exact (posDef_diag_det_pos hA').2.2.ne'
        · exact (posDef_diag_det_pos (posDef_inv hA')).2.2.ne'
      have hcancel : S' z * S' (rot90 z) = 1 := by
        rw [show S' (rot90 z) = (S' z)⁻¹ from hSinv,
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet_S z))]
      rw [← matVec_mul, hcancel, matVec_one, hh2z, hgr0, rotVec_rotVecInv]
    -- Show f is the corrector for S' at matVec Sbar q
    obtain ⟨g2, hg2, hor2, havg2⟩ := hhom (matVec Sbar q)
    obtain ⟨hg2m, hg2_sub⟩ := isGradField_iff_mem_gradSub.mp hg2
    have hfor : ∀ ψ ∈ SmoothPer2,
        ∫ z, inner ℝ (matVec (S' z) (matVec Sbar q + f z)) (gradVec ψ z) ∂cell2 = 0 := fun ψ hψ => by
      have heq : (fun z => inner ℝ (matVec (S' z) (matVec Sbar q + f z)) (gradVec ψ z)) =ᵐ[cell2]
          fun z => inner ℝ q (gradVec ψ z) + inner ℝ (rotVec (h2 z)) (gradVec ψ z) := by
        filter_upwards [hSf_ae] with z hz; rw [hz, inner_add_left]
      rw [integral_congr_ae heq, integral_add]
      · have h1' : ∫ z, inner ℝ q (gradVec ψ z) ∂cell2 = 0 := by
          have := (InnerProductSpace.toDual ℝ Vec2 q).integral_comp_comm
            ((smoothPer2_grad_memLp hψ).integrable one_le_two)
          simpa [InnerProductSpace.toDual_apply_apply, smoothPer2_integral_grad_zero hψ] using this
        have h2' : ∫ z, inner ℝ (rotVec (h2 z)) (gradVec ψ z) ∂cell2 = 0 := by
          have hsub : gradSub ≤ (Submodule.span ℝ {rotLp (gradLp ψ hψ)})ᗮ := by
            refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
              (Submodule.isClosed_orthogonal _)
            rintro _ ⟨φ, hφ, rfl⟩
            rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left, L2.inner_def]
            have heq' : (fun z => inner ℝ (gradLp φ hφ z) (rotLp (gradLp ψ hψ) z)) =ᵐ[cell2]
                fun z => inner ℝ (gradVec φ z) (rotVec (gradVec ψ z)) := by
              filter_upwards [(smoothPer2_grad_memLp hφ).coeFn_toLp, rotLp_coeFn (gradLp ψ hψ),
                (smoothPer2_grad_memLp hψ).coeFn_toLp] with z a b c
              rw [show gradLp φ hφ z = gradVec φ z from a, b, show gradLp ψ hψ z = gradVec ψ z from c]
            rw [integral_congr_ae heq']; exact smoothPer2_orth_J hφ hψ
          have ho : inner ℝ (rotLp h2) (gradLp ψ hψ) = 0 := by
            have ho' := Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hsub hh2_sub)
            rw [L2.inner_def] at ho' ⊢
            rw [show (∫ z, inner ℝ (rotLp h2 z) (gradLp ψ hψ z) ∂cell2) =
                -∫ z, inner ℝ (h2 z) (rotLp (gradLp ψ hψ) z) ∂cell2 by
              rw [← integral_neg]; refine integral_congr_ae ?_
              filter_upwards [rotLp_coeFn h2, rotLp_coeFn (gradLp ψ hψ)] with z a b
              rw [a, b, ← inner_rotVec (rotVec (h2 z)) _, show rotVec (rotVec (h2 z)) = -(h2 z) by
                ext i; fin_cases i <;> simp [rotVec], inner_neg_left]]
            rw [ho', neg_zero]
          rw [L2.inner_def] at ho; rw [← ho]
          refine integral_congr_ae ?_
          filter_upwards [rotLp_coeFn h2, (smoothPer2_grad_memLp hψ).coeFn_toLp] with z a b
          rw [a, show gradLp ψ hψ z = gradVec ψ z from b]
        rw [h1', h2', add_zero]
      · refine Integrable.congr (L2.integrable_inner (constLp q) (gradLp ψ hψ)) ?_
        filter_upwards [(memLp_const q).coeFn_toLp, (smoothPer2_grad_memLp hψ).coeFn_toLp] with z a b
        rw [show constLp q z = q from a, show gradLp ψ hψ z = gradVec ψ z from b]
      · refine Integrable.congr (L2.integrable_inner (rotLp h2) (gradLp ψ hψ)) ?_
        filter_upwards [rotLp_coeFn h2, (smoothPer2_grad_memLp hψ).coeFn_toLp] with z a b
        rw [a, show gradLp ψ hψ z = gradVec ψ z from b]
    -- By coercivity, f =ᵐ g2, hence Sbar (Sbar q) = ∫ S' (Sbar q + f) = ∫ (q + rotVec h2) = q!
    have hfg2 : f =ᵐ[cell2] g2 := by
      have hf_mem : MemLp f 2 cell2 := (Lp.memLp h1).neg
      have hdiff_sub : hg2m.toLp g2 - hf_mem.toLp f ∈ gradSub :=
        gradSub.sub_mem hg2_sub (by
          have : hf_mem.toLp f = -h1 := by apply Lp.ext; exact hf_mem.coeFn_toLp.trans (Lp.coeFn_neg h1).symm
          rw [this]; exact gradSub.neg_mem hh1_sub)
      have hdm : MemLp (fun z => matVec (S' z) (g2 z - f z)) 2 cell2 :=
        ((hg2m.sub hf_mem).norm.const_mul (max βA βB)).mono
          (checkerField_aem A' A'⁻¹ (hg2m.sub hf_mem).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun z => by
            rw [Real.norm_of_nonneg (mul_nonneg (le_trans hβA.le (le_max_left _ _)) (norm_nonneg _))]
            dsimp [S', checkerField]; split_ifs
            · exact le_trans (hubA _) (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
            · exact le_trans (hubB _) (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
      have hzero : ∫ z, inner ℝ (matVec (S' z) (g2 z - f z)) (g2 z - f z) ∂cell2 = 0 := by
        have hor_both : ∀ ψ ∈ SmoothPer2,
            ∫ z, inner ℝ (matVec (S' z) (g2 z - f z)) (gradVec ψ z) ∂cell2 = 0 := fun ψ hψ => by
          rw [cellP_one_eq] at hor2
          have : (fun z => inner ℝ (matVec (S' z) (g2 z - f z)) (gradVec ψ z)) =
              fun z => inner ℝ (matVec (S' z) (matVec Sbar q + g2 z)) (gradVec ψ z) -
                inner ℝ (matVec (S' z) (matVec Sbar q + f z)) (gradVec ψ z) := by
            funext z; rw [← inner_sub_left, ← matVec_sub]; congr 2; abel
          rw [this, integral_sub]
          · rw [hor2 ψ hψ, hfor ψ hψ, sub_self]
          · have hm : MemLp (fun z => matVec (S' z) (matVec Sbar q + g2 z)) 2 cell2 :=
              (((memLp_const (matVec Sbar q)).add hg2m).norm.const_mul (max βA βB)).mono
                (checkerField_aem A' A'⁻¹ ((memLp_const (matVec Sbar q)).add hg2m).aestronglyMeasurable)
                (Filter.Eventually.of_forall fun z => by
                  rw [Real.norm_of_nonneg (mul_nonneg (le_trans hβA.le (le_max_left _ _)) (norm_nonneg _))]
                  dsimp [S', checkerField]; split_ifs
                  · exact le_trans (hubA _) (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
                  · exact le_trans (hubB _) (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
            refine Integrable.congr (L2.integrable_inner (hm.toLp _) (gradLp ψ hψ)) ?_
            filter_upwards [hm.coeFn_toLp, (smoothPer2_grad_memLp hψ).coeFn_toLp] with z a b
            rw [a, show gradLp ψ hψ z = gradVec ψ z from b]
          · have hm : MemLp (fun z => matVec (S' z) (matVec Sbar q + f z)) 2 cell2 :=
              ((memLp_const q).add (Lp.memLp (rotLp h2))).ae_eq (by
                filter_upwards [rotLp_coeFn h2, hSf_ae] with z hr hs
                dsimp only [Pi.add_apply]; rw [hr, hs])
            refine Integrable.congr (L2.integrable_inner (hm.toLp _) (gradLp ψ hψ)) ?_
            filter_upwards [hm.coeFn_toLp, (smoothPer2_grad_memLp hψ).coeFn_toLp] with z a b
            rw [a, show gradLp ψ hψ z = gradVec ψ z from b]
        have hcl : inner ℝ (hdm.toLp _) (hg2m.toLp g2 - hf_mem.toLp f) = 0 := by
          have hle : Submodule.span ℝ {u : Lp Vec2 2 cell2 | ∃ (ψ : ℝ × ℝ → ℝ) (hψ : ψ ∈ SmoothPer2),
              u = gradLp ψ hψ} ≤ (Submodule.span ℝ {hdm.toLp _})ᗮ := by
            refine Submodule.span_le.mpr ?_
            rintro _ ⟨ψ, hψ, rfl⟩
            rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right, L2.inner_def]
            rw [integral_congr_ae (by
              filter_upwards [hdm.coeFn_toLp, (smoothPer2_grad_memLp hψ).coeFn_toLp] with z a b
              rw [a, show gradLp ψ hψ z = gradVec ψ z from b])]
            exact hor_both ψ hψ
          exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp
            (Submodule.topologicalClosure_minimal _ hle (Submodule.isClosed_orthogonal _) hdiff_sub)
        rw [L2.inner_def] at hcl; rw [← hcl]
        refine integral_congr_ae ?_
        filter_upwards [hdm.coeFn_toLp, Lp.coeFn_sub (hg2m.toLp g2) (hf_mem.toLp f),
          hg2m.coeFn_toLp, hf_mem.coeFn_toLp] with z a b c d
        rw [a, b, Pi.sub_apply, c, d]
      have hα_pos : 0 < min αA αB := lt_min hαA hαB
      have hnn : ∫ z, min αA αB * ‖g2 z - f z‖ ^ 2 ∂cell2 ≤ 0 := by
        have h_rhs_int : Integrable (fun z => inner ℝ (matVec (S' z) (g2 z - f z)) (g2 z - f z)) cell2 := by
          refine Integrable.congr (L2.integrable_inner (hdm.toLp _) ((hg2m.sub hf_mem).toLp _)) ?_
          filter_upwards [hdm.coeFn_toLp, (hg2m.sub hf_mem).coeFn_toLp] with z a b
          rw [a, b]; rfl
        rw [← hzero]
        refine integral_mono_ae
          ((integrable_sq_norm_of_memLp (hg2m.sub hf_mem)).const_mul _) h_rhs_int
          (Filter.Eventually.of_forall fun z => by
            dsimp only [S', checkerField]; split_ifs
            · exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)) (hlbA _)
            · exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)) (hlbB _))
      have h0_i : ∫ z, ‖g2 z - f z‖ ^ 2 ∂cell2 = 0 := by
        rw [integral_const_mul] at hnn
        have hge : 0 ≤ ∫ z, ‖g2 z - f z‖ ^ 2 ∂cell2 := integral_nonneg fun _ => sq_nonneg _
        nlinarith
      have h0_ae : (fun z => ‖g2 z - f z‖ ^ 2) =ᵐ[cell2] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
          (integrable_sq_norm_of_memLp (hg2m.sub hf_mem))).mp h0_i
      filter_upwards [h0_ae] with z hz
      exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))).symm
    rw [cellP_one_eq] at havg2
    rw [← havg2, integral_congr_ae (by filter_upwards [hfg2] with z hz; rw [← hz]),
      integral_congr_ae hSf_ae,
      integral_add (integrable_const q)
        (show Integrable (fun z => rotVec (h2 z)) cell2 from
          rotVecLI.toContinuousLinearMap.integrable_comp ((Lp.memLp h2).integrable one_le_two)),
      integral_const, cell2_real_univ, one_smul]
    have hh2_mean : ∫ z, h2 z ∂cell2 = 0 := gradSub_integral_zero h2 hh2_sub
    have hr0 : ∫ z, rotVec (h2 z) ∂cell2 = 0 := by
      have := rotVecLI.toContinuousLinearMap.integral_comp_comm ((Lp.memLp h2).integrable one_le_two)
      change ∫ z, rotVecLI.toContinuousLinearMap (h2 z) ∂cell2 = 0
      simpa [hh2_mean] using this
    rw [hr0, add_zero]
  -- Sbar is SPD with Sbar² = 1 ⇒ Sbar = 1 in 2 lines!
  have hSbar_eq : ∀ q : Vec2, matVec Sbar q = q := fun q => by
    let v : Vec2 := matVec Sbar q - q
    have hv_eig : matVec Sbar v = -v := by
      dsimp only [v]; rw [matVec_sub, hinv_sq q]; abel
    by_contra hne
    have hvnz : v ≠ 0 := sub_ne_zero.mpr hne
    have hp := (posDef_iff_isSymm_quad.mp hpd).2 v hvnz
    rw [hv_eig, inner_neg_left, real_inner_self_eq_norm_sq] at hp
    linarith [sq_nonneg ‖v‖]
  ext i j
  have := congrArg (fun v : Vec2 => v i) (hSbar_eq (EuclideanSpace.single j 1))
  simpa [matVec, mulVec, dotProduct, PiLp.single_apply, Fin.sum_univ_two, Matrix.one_apply] using this

private noncomputable def matVecCLM (M : Mat2) : Vec2 →L[ℝ] Vec2 :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((Matrix.mulVecLin M).toContinuousLinearMap.comp
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap)

private lemma matVecCLM_apply (M : Mat2) (v : Vec2) : matVecCLM M v = matVec M v := by
  ext i; simp [matVecCLM, matVec]

private lemma lattice_homog_iff {P : Mat2} (hP : IsUnit P.det)
    {S' : ℝ × ℝ → Mat2}
    (hS'_aem : ∀ {μ : Measure (ℝ × ℝ)} {u : ℝ × ℝ → Vec2},
      AEStronglyMeasurable u μ → AEStronglyMeasurable (fun y => matVec (S' y) (u y)) μ)
    (hS'_bd : ∃ β : ℝ, 0 ≤ β ∧ ∀ y v, ‖matVec (S' y) v‖ ≤ β * ‖v‖)
    (M : Mat2) :
    let S : ℝ × ℝ → Mat2 := fun x => P * S' (toPair (matVec P⁻¹ (ofPair x))) * Pᵀ
    IsHomogLattice P S M ↔ IsHomogLattice 1 S' (P⁻¹ * M * (P⁻¹)ᵀ) := by
  intro S
  let φP : ℝ × ℝ → ℝ × ℝ := fun y => toPair (matVec P (ofPair y))
  let φPi : ℝ × ℝ → ℝ × ℝ := fun x => toPair (matVec P⁻¹ (ofPair x))
  have hPr : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP
  have hPl : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP
  have hTr : Pᵀ * (P⁻¹)ᵀ = 1 := by rw [← Matrix.transpose_mul, hPl, Matrix.transpose_one]
  have hTl : (P⁻¹)ᵀ * Pᵀ = 1 := by rw [← Matrix.transpose_mul, hPr, Matrix.transpose_one]
  have hφP_cont : Continuous φP := by
    have : φP = fun y => (P 0 0 * y.1 + P 0 1 * y.2, P 1 0 * y.1 + P 1 1 * y.2) := by
      funext ⟨a, b⟩; simp [φP, toPair, ofPair, matVec, mulVec, dotProduct, Fin.sum_univ_two]
    rw [this]; fun_prop
  have hφPi_cont : Continuous φPi := by
    have : φPi = fun x => (P⁻¹ 0 0 * x.1 + P⁻¹ 0 1 * x.2, P⁻¹ 1 0 * x.1 + P⁻¹ 1 1 * x.2) := by
      funext ⟨a, b⟩; simp [φPi, toPair, ofPair, matVec, mulVec, dotProduct, Fin.sum_univ_two]
    rw [this]; fun_prop
  have hinv_comp : ∀ y, φPi (φP y) = y := fun ⟨a, b⟩ => by
    simp only [φPi, φP, toPair, ofPair]
    have h1 : WithLp.toLp 2 ![matVec P (WithLp.toLp 2 ![a, b]) 0, matVec P (WithLp.toLp 2 ![a, b]) 1] =
        matVec P (WithLp.toLp 2 ![a, b]) := by ext i; fin_cases i <;> simp
    rw [h1, ← matVec_mul, hPl, matVec_one]; simp
  have hinv_comp' : ∀ x, φP (φPi x) = x := fun ⟨a, b⟩ => by
    simp only [φPi, φP, toPair, ofPair]
    have h1 : WithLp.toLp 2 ![matVec P⁻¹ (WithLp.toLp 2 ![a, b]) 0, matVec P⁻¹ (WithLp.toLp 2 ![a, b]) 1] =
        matVec P⁻¹ (WithLp.toLp 2 ![a, b]) := by ext i; fin_cases i <;> simp
    rw [h1, ← matVec_mul, hPr, matVec_one]; simp
  have hcellP_prob : IsProbabilityMeasure (cellP P) :=
    ⟨by rw [cellP, Measure.map_apply hφP_cont.measurable MeasurableSet.univ, Set.preimage_univ, cell2_univ]⟩
  have hcellP_map_inv : (cellP P).map φPi = cell2 := by
    rw [cellP, Measure.map_map hφPi_cont.measurable hφP_cont.measurable,
      show φPi ∘ φP = id from funext hinv_comp, Measure.map_id]
  have hmpP : MeasurePreserving φP cell2 (cellP P) := ⟨hφP_cont.measurable, rfl⟩
  have hmpPi : MeasurePreserving φPi (cellP P) cell2 := ⟨hφPi_cont.measurable, hcellP_map_inv⟩
  have hS_aem : ∀ {u : ℝ × ℝ → Vec2},
      AEStronglyMeasurable u (cellP P) → AEStronglyMeasurable (fun x => matVec (S x) (u x)) (cellP P) := fun {u} hu => by
    have h1 : (fun x => matVec (S x) (u x)) =
        fun x => matVecCLM P (matVec (S' (φPi x)) (matVecCLM Pᵀ (u x))) := by
      funext x; simp only [S, matVecCLM_apply]; rw [Matrix.mul_assoc, matVec_mul, matVec_mul]
    rw [h1]
    have hu' : AEStronglyMeasurable (fun x => matVecCLM Pᵀ (u x)) (cellP P) :=
      (matVecCLM Pᵀ).continuous.comp_aestronglyMeasurable hu
    have hmap_aem : AEStronglyMeasurable (fun x => matVec (S' (φPi x)) (matVecCLM Pᵀ (u x))) (cellP P) := by
      have : (fun x => matVec (S' (φPi x)) (matVecCLM Pᵀ (u x))) =
          (fun y => matVec (S' y) (matVecCLM Pᵀ (u (φP y)))) ∘ φPi := funext fun x => by
        simp [Function.comp_def, hinv_comp']
      rw [this]
      exact (hS'_aem (hu'.comp_quasiMeasurePreserving hmpP.quasiMeasurePreserving)).comp_quasiMeasurePreserving
        hmpPi.quasiMeasurePreserving
    exact (matVecCLM P).continuous.comp_aestronglyMeasurable hmap_aem
  have hcellP_int : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ × ℝ → E},
      AEStronglyMeasurable f (cellP P) →
      ∫ x, f x ∂(cellP P) = ∫ y, f (φP y) ∂cell2 := fun hf =>
    integral_map hφP_cont.aemeasurable hf
  have hsmooth_iff : ∀ ψ : ℝ × ℝ → ℝ, ψ ∈ SmoothPerLattice P ↔ (ψ ∘ φP) ∈ SmoothPer2 := fun ψ => by
    rw [smoothPer2_iff]
    constructor
    · rintro ⟨hc, hp1, hp2⟩
      refine ⟨hc.comp (by
        have : φP = fun y => (P 0 0 * y.1 + P 0 1 * y.2, P 1 0 * y.1 + P 1 1 * y.2) := by
          funext ⟨a, b⟩; simp [φP, toPair, ofPair, matVec, mulVec, dotProduct, Fin.sum_univ_two]
        rw [this]; fun_prop), ?_, ?_⟩
      · intro a b; dsimp [Function.comp]
        have := hp1 (φP (a, b))
        have h1 : φP (a + 1, b) = toPair (ofPair (φP (a, b)) + matVec P (WithLp.toLp 2 ![1, 0])) := by
          have ho : ofPair (a + 1, b) = ofPair (a, b) + WithLp.toLp 2 ![1, 0] := by
            ext i; fin_cases i <;> simp [ofPair]
          have hP0 : ofPair (φP (a, b)) = matVec P (ofPair (a, b)) := by
            ext i; fin_cases i <;> simp [φP, toPair, ofPair]
          dsimp only [φP]; rw [ho, matVec_add, hP0]
        rwa [h1]
      · intro a b; dsimp [Function.comp]
        have := hp2 (φP (a, b))
        have h1 : φP (a, b + 1) = toPair (ofPair (φP (a, b)) + matVec P (WithLp.toLp 2 ![0, 1])) := by
          have ho : ofPair (a, b + 1) = ofPair (a, b) + WithLp.toLp 2 ![0, 1] := by
            ext i; fin_cases i <;> simp [ofPair]
          have hP0 : ofPair (φP (a, b)) = matVec P (ofPair (a, b)) := by
            ext i; fin_cases i <;> simp [φP, toPair, ofPair]
          dsimp only [φP]; rw [ho, matVec_add, hP0]
        rwa [h1]
    · rintro ⟨hc, hp1, hp2⟩
      have hψ_eq : ψ = (ψ ∘ φP) ∘ φPi := funext fun x => by simp [hinv_comp']
      refine ⟨by rw [hψ_eq]; exact hc.comp (by
        have : φPi = fun x => (P⁻¹ 0 0 * x.1 + P⁻¹ 0 1 * x.2, P⁻¹ 1 0 * x.1 + P⁻¹ 1 1 * x.2) := by
          funext ⟨a, b⟩; simp [φPi, toPair, ofPair, matVec, mulVec, dotProduct, Fin.sum_univ_two]
        rw [this]; fun_prop), ?_, ?_⟩
      · intro x
        have := hp1 (φPi x).1 (φPi x).2
        have h1 : φP ((φPi x).1 + 1, (φPi x).2) =
            toPair (ofPair x + matVec P (WithLp.toLp 2 ![1, 0])) := by
          have ho : ofPair ((φPi x).1 + 1, (φPi x).2) = ofPair (φPi x) + WithLp.toLp 2 ![1, 0] := by
            ext i; fin_cases i <;> simp [ofPair]
          have hP0 : toPair (matVec P (ofPair (φPi x))) = x := hinv_comp' x
          dsimp only [φP]
          rw [ho, matVec_add]
          ext <;> dsimp only [toPair, ofPair] <;> simp only [PiLp.add_apply]
          · exact congrArg (fun p : ℝ × ℝ => p.1 + matVec P (WithLp.toLp 2 ![1, 0]) 0) hP0
          · exact congrArg (fun p : ℝ × ℝ => p.2 + matVec P (WithLp.toLp 2 ![1, 0]) 1) hP0
        dsimp [Function.comp] at this; rwa [h1, hinv_comp'] at this
      · intro x
        have := hp2 (φPi x).1 (φPi x).2
        have h1 : φP ((φPi x).1, (φPi x).2 + 1) =
            toPair (ofPair x + matVec P (WithLp.toLp 2 ![0, 1])) := by
          have ho : ofPair ((φPi x).1, (φPi x).2 + 1) = ofPair (φPi x) + WithLp.toLp 2 ![0, 1] := by
            ext i; fin_cases i <;> simp [ofPair]
          have hP0 : toPair (matVec P (ofPair (φPi x))) = x := hinv_comp' x
          dsimp only [φP]
          rw [ho, matVec_add]
          ext <;> dsimp only [toPair, ofPair] <;> simp only [PiLp.add_apply]
          · exact congrArg (fun p : ℝ × ℝ => p.1 + matVec P (WithLp.toLp 2 ![0, 1]) 0) hP0
          · exact congrArg (fun p : ℝ × ℝ => p.2 + matVec P (WithLp.toLp 2 ![0, 1]) 1) hP0
        dsimp [Function.comp] at this; rwa [h1, hinv_comp'] at this
  have hgrad_chain : ∀ {ψ : ℝ × ℝ → ℝ}, ψ ∈ SmoothPerLattice P →
      ∀ y : ℝ × ℝ, gradVec (ψ ∘ φP) y = matVec Pᵀ (gradVec ψ (φP y)) := fun {ψ} hψ ⟨a, b⟩ => by
    have hd : Differentiable ℝ ψ := hψ.1.differentiable (by simp)
    have hfd_φ : ∀ v : ℝ × ℝ, fderiv ℝ ψ (φP (a, b)) v =
        inner ℝ (gradVec ψ (φP (a, b))) (ofPair v) := fun ⟨v1, v2⟩ => by
      have h1 : deriv (fun s => ψ (s, (φP (a, b)).2)) (φP (a, b)).1 = fderiv ℝ ψ (φP (a, b)) (1, 0) :=
        ((hd _).hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))).deriv
      have h2 : deriv (fun t => ψ ((φP (a, b)).1, t)) (φP (a, b)).2 = fderiv ℝ ψ (φP (a, b)) (0, 1) :=
        ((hd _).hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))).deriv
      have hv : (v1, v2) = v1 • ((1 : ℝ), (0 : ℝ)) + v2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      rw [hv, map_add, map_smul, map_smul]
      simp [gradVec, ofPair, h1, h2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    ext i; fin_cases i
    · have hl : HasDerivAt (fun s : ℝ => φP (s, b)) (P 0 0, P 1 0) a := by
        have : (fun s : ℝ => φP (s, b)) = fun s => (P 0 0 * s + P 0 1 * b, P 1 0 * s + P 1 1 * b) := by
          funext s; simp [φP, toPair, ofPair, matVec, mulVec, dotProduct, Fin.sum_univ_two]
        rw [this]
        exact (((hasDerivAt_id a).const_mul _).add_const _ |>.prodMk
          (((hasDerivAt_id a).const_mul _).add_const _)) |> fun h => by simpa using h
      have hcomp := ((hd (φP (a, b))).hasFDerivAt.comp_hasDerivAt a hl).deriv
      change deriv (ψ ∘ fun s => φP (s, b)) a = _
      rw [hcomp, hfd_φ]
      simp [matVec, mulVec, dotProduct, ofPair, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two]
    · have hl : HasDerivAt (fun t : ℝ => φP (a, t)) (P 0 1, P 1 1) b := by
        have : (fun t : ℝ => φP (a, t)) = fun t => (P 0 0 * a + P 0 1 * t, P 1 0 * a + P 1 1 * t) := by
          funext t; simp [φP, toPair, ofPair, matVec, mulVec, dotProduct, Fin.sum_univ_two]
        rw [this]
        exact (((hasDerivAt_id b).const_mul _).const_add _ |>.prodMk
          (((hasDerivAt_id b).const_mul _).const_add _)) |> fun h => by simpa using h
      have hcomp := ((hd (φP (a, b))).hasFDerivAt.comp_hasDerivAt b hl).deriv
      change deriv (ψ ∘ fun t => φP (a, t)) b = _
      rw [hcomp, hfd_φ]
      simp [matVec, mulVec, dotProduct, ofPair, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two]
  have hnorm_P : ∃ (c1 c2 : ℝ), 0 < c1 ∧ 0 < c2 ∧
      ∀ v : Vec2, c1 * ‖v‖ ≤ ‖matVec Pᵀ v‖ ∧ ‖matVec Pᵀ v‖ ≤ c2 * ‖v‖ := by
    obtain ⟨α1, β1, hα1, hβ1, hlb1, hub1⟩ := matVec_bounds_of_posDef (posDef_cong Matrix.PosDef.one hP)
    refine ⟨Real.sqrt α1, Real.sqrt β1, Real.sqrt_pos.mpr hα1, Real.sqrt_pos.mpr hβ1, fun v => ?_⟩
    have hq : inner ℝ (matVec (P * 1 * Pᵀ) v) v = ‖matVec Pᵀ v‖ ^ 2 := by
      rw [Matrix.mul_one, matVec_mul, inner_matVec_comm_transpose, real_inner_self_eq_norm_sq]
    have h1 : α1 * ‖v‖ ^ 2 ≤ ‖matVec Pᵀ v‖ ^ 2 := by rw [← hq]; exact hlb1 v
    have h2 : ‖matVec Pᵀ v‖ ^ 2 ≤ β1 * ‖v‖ ^ 2 := by
      rw [← hq]
      have hcs := real_inner_le_norm (matVec (P * 1 * Pᵀ) v) v
      have hu := hub1 v
      nlinarith [norm_nonneg v]
    constructor
    · have hs := Real.sq_sqrt hα1.le; nlinarith [mul_nonneg (Real.sqrt_nonneg α1) (norm_nonneg v), norm_nonneg (matVec Pᵀ v)]
    · have hs := Real.sq_sqrt hβ1.le; nlinarith [mul_nonneg (Real.sqrt_nonneg β1) (norm_nonneg v), norm_nonneg (matVec Pᵀ v)]
  obtain ⟨c1, c2, hc1, hc2, hPT_bd⟩ := hnorm_P
  have hPiT_ub : ∀ v : Vec2, ‖matVec (P⁻¹)ᵀ v‖ ≤ c1⁻¹ * ‖v‖ := fun v => by
    have h := (hPT_bd (matVec (P⁻¹)ᵀ v)).1
    rw [← matVec_mul, hTr, matVec_one] at h
    exact (le_inv_mul_iff₀ hc1).mpr h
  obtain ⟨β, hβ_nn, hβ_bd⟩ := hS'_bd
  have hcont_gradP : ∀ {ψ : ℝ × ℝ → ℝ}, ψ ∈ SmoothPerLattice P → Continuous (gradVec ψ) := fun {ψ} hψ => by
    have hψ' : (ψ ∘ φP) ∈ SmoothPer2 := (hsmooth_iff ψ).mp hψ
    have hcg' : Continuous (gradVec (ψ ∘ φP)) := smoothPer2_continuous_grad hψ'
    have heq : gradVec ψ = fun x => matVec (P⁻¹)ᵀ (gradVec (ψ ∘ φP) (φPi x)) := funext fun x => by
      rw [hgrad_chain hψ (φPi x), hinv_comp' x, ← matVec_mul, hTl, matVec_one]
    rw [heq]; exact (matVecCLM (P⁻¹)ᵀ).continuous.comp (hcg'.comp hφPi_cont)
  have hgradP_memLp : ∀ {ψ : ℝ × ℝ → ℝ}, ψ ∈ SmoothPerLattice P → MemLp (gradVec ψ) 2 (cellP P) := fun {ψ} hψ => by
    have hψ' : (ψ ∘ φP) ∈ SmoothPer2 := (hsmooth_iff ψ).mp hψ
    have hgm' : MemLp (gradVec (ψ ∘ φP)) 2 cell2 := smoothPer2_grad_memLp hψ'
    refine (memLp_map_measure_iff (hcont_gradP hψ).aestronglyMeasurable hφP_cont.aemeasurable).mpr ?_
    refine (hgm'.norm.const_mul c1⁻¹).mono ((hcont_gradP hψ).comp hφP_cont).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hc1.le) (norm_nonneg _))]
    have : gradVec ψ (φP y) = matVec (P⁻¹)ᵀ (gradVec (ψ ∘ φP) y) := by
      rw [hgrad_chain hψ y, ← matVec_mul, hTl, matVec_one]
    change ‖gradVec ψ (φP y)‖ ≤ c1⁻¹ * ‖gradVec (ψ ∘ φP) y‖
    rw [this]; exact hPiT_ub _
  constructor
  · intro hP_hom q'
    let q := matVec (P⁻¹)ᵀ q'
    obtain ⟨g, ⟨hg_mem, hg_app⟩, hor, havg⟩ := hP_hom q
    let g' : ℝ × ℝ → Vec2 := fun y => matVec Pᵀ (g (φP y))
    have hg_pb : MemLp (fun y => g (φP y)) 2 cell2 :=
      (memLp_map_measure_iff hg_mem.aestronglyMeasurable hφP_cont.aemeasurable).mp hg_mem
    have hg'_mem : MemLp g' 2 cell2 :=
      (hg_pb.norm.const_mul c2).mono
        (show AEStronglyMeasurable (fun y => matVecCLM Pᵀ (g (φP y))) cell2 from
          (matVecCLM Pᵀ).continuous.comp_aestronglyMeasurable hg_pb.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun y => by
          rw [Real.norm_of_nonneg (mul_nonneg hc2.le (norm_nonneg _))]; exact (hPT_bd _).2)
    refine ⟨g', ⟨?_, ?_⟩, ?_, ?_⟩
    · rwa [cellP_one_eq]
    · intro ε hε
      rw [cellP_one_eq]
      obtain ⟨ψ, hψ, hlt⟩ := hg_app (ε / c2 ^ 2) (by positivity)
      have hψ' : (ψ ∘ φP) ∈ SmoothPer2 := (hsmooth_iff ψ).mp hψ
      refine ⟨ψ ∘ φP, hψ', ?_⟩
      have hpw : ∀ y, ‖g' y - gradVec (ψ ∘ φP) y‖ ^ 2 ≤ c2 ^ 2 * ‖g (φP y) - gradVec ψ (φP y)‖ ^ 2 := fun y => by
        rw [hgrad_chain hψ y]; dsimp only [g']; rw [← matVec_sub]
        have := (hPT_bd (g (φP y) - gradVec ψ (φP y))).2
        nlinarith [norm_nonneg (matVec Pᵀ (g (φP y) - gradVec ψ (φP y))),
          norm_nonneg (g (φP y) - gradVec ψ (φP y))]
      have hi1 : Integrable (fun y => ‖g' y - gradVec (ψ ∘ φP) y‖ ^ 2) cell2 :=
        integrable_sq_norm_of_memLp (hg'_mem.sub (smoothPer2_grad_memLp hψ'))
      have hd_m : MemLp (fun x => g x - gradVec ψ x) 2 (cellP P) := hg_mem.sub (hgradP_memLp hψ)
      have hd_pb : MemLp (fun y => g (φP y) - gradVec ψ (φP y)) 2 cell2 :=
        (memLp_map_measure_iff hd_m.aestronglyMeasurable hφP_cont.aemeasurable).mp hd_m
      have hi2 : Integrable (fun y => ‖g (φP y) - gradVec ψ (φP y)‖ ^ 2) cell2 :=
        integrable_sq_norm_of_memLp hd_pb
      calc ∫ y, ‖g' y - gradVec (ψ ∘ φP) y‖ ^ 2 ∂cell2
          ≤ ∫ y, c2 ^ 2 * ‖g (φP y) - gradVec ψ (φP y)‖ ^ 2 ∂cell2 := integral_mono hi1 (hi2.const_mul _) hpw
        _ = c2 ^ 2 * ∫ x, ‖g x - gradVec ψ x‖ ^ 2 ∂(cellP P) := by
            rw [integral_const_mul]; congr 1
            exact (hcellP_int (show AEStronglyMeasurable (fun x => ‖g x - gradVec ψ x‖ ^ 2) (cellP P) from
              hd_m.aestronglyMeasurable.norm.pow 2)).symm
        _ < c2 ^ 2 * (ε / c2 ^ 2) := mul_lt_mul_of_pos_left hlt (sq_pos_of_pos hc2)
        _ = ε := by field_simp [hc2.ne']
    · intro ψ' hψ'
      rw [cellP_one_eq]
      let ψ := ψ' ∘ φPi
      have hψ : ψ ∈ SmoothPerLattice P :=
        (hsmooth_iff ψ).mpr (by simpa [ψ, Function.comp_def, hinv_comp] using hψ')
      have h0 := hor ψ hψ
      have hmeas_int : AEStronglyMeasurable
          (fun x => inner ℝ (matVec (S x) (q + g x)) (gradVec ψ x)) (cellP P) :=
        (hS_aem (aestronglyMeasurable_const.add hg_mem.aestronglyMeasurable)).inner
          (hcont_gradP hψ).aestronglyMeasurable
      rw [hcellP_int hmeas_int] at h0
      rw [← h0]
      congr 1; funext y
      have hψ'_eq : ψ' = ψ ∘ φP := funext fun t => by simp [ψ, hinv_comp]
      rw [show gradVec ψ' y = matVec Pᵀ (gradVec ψ (φP y)) by rw [hψ'_eq]; exact hgrad_chain hψ y]
      have hq_eq : q' + g' y = matVec Pᵀ (q + g (φP y)) := by
        dsimp only [g', q]; rw [matVec_add, ← matVec_mul, hTr, matVec_one]
      have hS_eq : S (φP y) = P * S' y * Pᵀ := by
        dsimp only [S]
        rw [show toPair (matVec P⁻¹ (ofPair (φP y))) = φPi (φP y) from rfl, hinv_comp]
      rw [hq_eq, hS_eq, Matrix.mul_assoc, matVec_mul, matVec_mul,
        inner_matVec_comm_transpose (M := P) (u := matVec (S' y) (matVec Pᵀ (q + g (φP y))))]
    · rw [cellP_one_eq]
      have hmeas_S : AEStronglyMeasurable (fun x => matVec (S x) (q + g x)) (cellP P) :=
        hS_aem (aestronglyMeasurable_const.add hg_mem.aestronglyMeasurable)
      rw [hcellP_int hmeas_S] at havg
      have hcomp_eq : (fun y => matVec (S' y) (q' + g' y)) =
          fun y => matVecCLM P⁻¹ (matVec (S (φP y)) (q + g (φP y))) := by
        funext y
        have hq_eq : q' + g' y = matVec Pᵀ (q + g (φP y)) := by
          dsimp only [g', q]; rw [matVec_add, ← matVec_mul, hTr, matVec_one]
        have hS_eq : S (φP y) = P * S' y * Pᵀ := by
          dsimp only [S]
          rw [show toPair (matVec P⁻¹ (ofPair (φP y))) = φPi (φP y) from rfl, hinv_comp]
        rw [matVecCLM_apply, hq_eq, hS_eq]
        calc matVec (S' y) (matVec Pᵀ (q + g (φP y)))
            = matVec (S' y * Pᵀ) (q + g (φP y)) := (matVec_mul _ _ _).symm
          _ = matVec (P⁻¹ * (P * S' y * Pᵀ)) (q + g (φP y)) := by
              rw [show P⁻¹ * (P * S' y * Pᵀ) = (P⁻¹ * P) * (S' y * Pᵀ) by simp only [Matrix.mul_assoc],
                hPl, Matrix.one_mul]
          _ = matVec P⁻¹ (matVec (P * S' y * Pᵀ) (q + g (φP y))) := matVec_mul _ _ _
      have hS'_int : Integrable (fun y => matVec (S' y) (q' + g' y)) cell2 :=
        ((((memLp_const q').add hg'_mem).norm.const_mul β).mono
          (hS'_aem (aestronglyMeasurable_const.add hg'_mem.aestronglyMeasurable))
          (Filter.Eventually.of_forall fun y => by
            rw [Real.norm_of_nonneg (mul_nonneg hβ_nn (norm_nonneg _))]; exact hβ_bd y _)).integrable one_le_two
      have hS_pb_int : Integrable (fun y => matVec (S (φP y)) (q + g (φP y))) cell2 := by
        have heq : (fun y => matVec (S (φP y)) (q + g (φP y))) =
            fun y => matVecCLM P (matVec (S' y) (q' + g' y)) := funext fun y => by
          rw [congrFun hcomp_eq y, matVecCLM_apply, matVecCLM_apply, ← matVec_mul, hPr, matVec_one]
        rw [heq]; exact (matVecCLM P).integrable_comp hS'_int
      rw [hcomp_eq, (matVecCLM P⁻¹).integral_comp_comm hS_pb_int, havg, matVecCLM_apply]
      dsimp only [q]; rw [← matVec_mul, ← matVec_mul]
  · intro h1_hom q
    let q' := matVec Pᵀ q
    obtain ⟨g', ⟨hg'_mem, hg'_app⟩, hor', havg'⟩ := h1_hom q'
    rw [cellP_one_eq] at hg'_mem hg'_app hor' havg'
    let g : ℝ × ℝ → Vec2 := fun x => matVec (P⁻¹)ᵀ (g' (φPi x))
    have hg'_pb : MemLp (fun x => g' (φPi x)) 2 (cellP P) := by
      rw [← hcellP_map_inv] at hg'_mem
      exact (memLp_map_measure_iff hg'_mem.aestronglyMeasurable hφPi_cont.aemeasurable).mp hg'_mem
    have hg_mem : MemLp g 2 (cellP P) :=
      (hg'_pb.norm.const_mul c1⁻¹).mono
        ((matVecCLM (P⁻¹)ᵀ).continuous.comp_aestronglyMeasurable hg'_pb.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hc1.le) (norm_nonneg _))]; exact hPiT_ub _)
    refine ⟨g, ⟨hg_mem, ?_⟩, ?_, ?_⟩
    · intro ε hε
      obtain ⟨ψ', hψ', hlt⟩ := hg'_app (ε * c1 ^ 2) (by positivity)
      let ψ := ψ' ∘ φPi
      have hψ : ψ ∈ SmoothPerLattice P :=
        (hsmooth_iff ψ).mpr (by simpa [ψ, Function.comp_def, hinv_comp] using hψ')
      have hψ'_eq : ψ' = ψ ∘ φP := funext fun y => by simp [ψ, hinv_comp]
      refine ⟨ψ, hψ, ?_⟩
      have hd_m : MemLp (fun x => g x - gradVec ψ x) 2 (cellP P) := hg_mem.sub (hgradP_memLp hψ)
      have hd'_m : MemLp (fun y => g' y - gradVec ψ' y) 2 cell2 :=
        hg'_mem.sub (smoothPer2_grad_memLp hψ')
      have hpw : ∀ y, ‖g (φP y) - gradVec ψ (φP y)‖ ^ 2 ≤
          (c1⁻¹) ^ 2 * ‖g' y - gradVec ψ' y‖ ^ 2 := fun y => by
        have hg_y : g (φP y) = matVec (P⁻¹)ᵀ (g' y) := by simp [g, hinv_comp]
        have hgr_y : gradVec ψ (φP y) = matVec (P⁻¹)ᵀ (gradVec ψ' y) := by
          rw [hψ'_eq, hgrad_chain hψ y, ← matVec_mul, hTl, matVec_one]
        rw [hg_y, hgr_y, ← matVec_sub]
        have := hPiT_ub (g' y - gradVec ψ' y)
        nlinarith [norm_nonneg (matVec (P⁻¹)ᵀ (g' y - gradVec ψ' y)),
          norm_nonneg (g' y - gradVec ψ' y)]
      have hi1 : Integrable (fun y => ‖g (φP y) - gradVec ψ (φP y)‖ ^ 2) cell2 :=
        integrable_sq_norm_of_memLp ((memLp_map_measure_iff hd_m.aestronglyMeasurable hφP_cont.aemeasurable).mp hd_m)
      have hi2 : Integrable (fun y => ‖g' y - gradVec ψ' y‖ ^ 2) cell2 :=
        integrable_sq_norm_of_memLp hd'_m
      calc ∫ x, ‖g x - gradVec ψ x‖ ^ 2 ∂(cellP P)
          = ∫ y, ‖g (φP y) - gradVec ψ (φP y)‖ ^ 2 ∂cell2 :=
            hcellP_int (hd_m.aestronglyMeasurable.norm.pow 2)
        _ ≤ ∫ y, (c1⁻¹) ^ 2 * ‖g' y - gradVec ψ' y‖ ^ 2 ∂cell2 := integral_mono hi1 (hi2.const_mul _) hpw
        _ = (c1⁻¹) ^ 2 * ∫ y, ‖g' y - gradVec ψ' y‖ ^ 2 ∂cell2 := integral_const_mul _ _
        _ < (c1⁻¹) ^ 2 * (ε * c1 ^ 2) := mul_lt_mul_of_pos_left hlt (by positivity)
        _ = ε := by field_simp [hc1.ne']
    · intro ψ hψ
      have hψ' : (ψ ∘ φP) ∈ SmoothPer2 := (hsmooth_iff ψ).mp hψ
      have hmeas_int : AEStronglyMeasurable
          (fun x => inner ℝ (matVec (S x) (q + g x)) (gradVec ψ x)) (cellP P) :=
        (hS_aem (aestronglyMeasurable_const.add hg_mem.aestronglyMeasurable)).inner
          (hcont_gradP hψ).aestronglyMeasurable
      rw [hcellP_int hmeas_int, ← hor' (ψ ∘ φP) hψ']
      congr 1; funext y
      have hq_eq : q + g (φP y) = matVec (P⁻¹)ᵀ (q' + g' y) := by
        dsimp only [g, q']; rw [hinv_comp, matVec_add, ← matVec_mul, hTl, matVec_one]
      have hS_eq : S (φP y) = P * S' y * Pᵀ := by
        dsimp only [S]
        rw [show toPair (matVec P⁻¹ (ofPair (φP y))) = φPi (φP y) from rfl, hinv_comp]
      rw [hq_eq, hS_eq, hgrad_chain hψ y, Matrix.mul_assoc, matVec_mul, matVec_mul,
        ← matVec_mul Pᵀ (P⁻¹)ᵀ, hTr, matVec_one, inner_matVec_comm_transpose]
    · have hmeas_S : AEStronglyMeasurable (fun x => matVec (S x) (q + g x)) (cellP P) :=
        hS_aem (aestronglyMeasurable_const.add hg_mem.aestronglyMeasurable)
      rw [hcellP_int hmeas_S]
      have hcomp_eq : (fun y => matVec (S (φP y)) (q + g (φP y))) =
          fun y => matVecCLM P (matVec (S' y) (q' + g' y)) := funext fun y => by
        have hq_eq : q + g (φP y) = matVec (P⁻¹)ᵀ (q' + g' y) := by
          dsimp only [g, q']; rw [hinv_comp, matVec_add, ← matVec_mul, hTl, matVec_one]
        have hS_eq : S (φP y) = P * S' y * Pᵀ := by
          dsimp only [S]
          rw [show toPair (matVec P⁻¹ (ofPair (φP y))) = φPi (φP y) from rfl, hinv_comp]
        rw [matVecCLM_apply, hq_eq, hS_eq, Matrix.mul_assoc, matVec_mul, matVec_mul,
          ← matVec_mul Pᵀ (P⁻¹)ᵀ, hTr, matVec_one]
      have hS'_int : Integrable (fun y => matVec (S' y) (q' + g' y)) cell2 :=
        ((((memLp_const q').add hg'_mem).norm.const_mul β).mono
          (hS'_aem (aestronglyMeasurable_const.add hg'_mem.aestronglyMeasurable))
          (Filter.Eventually.of_forall fun y => by
            rw [Real.norm_of_nonneg (mul_nonneg hβ_nn (norm_nonneg _))]; exact hβ_bd y _)).integrable one_le_two
      rw [hcomp_eq, (matVecCLM P).integral_comp_comm hS'_int, havg', matVecCLM_apply]
      dsimp only [q']
      rw [← matVec_mul, ← matVec_mul]
      congr 1
      calc P * (P⁻¹ * M * (P⁻¹)ᵀ) * Pᵀ
          = (P * P⁻¹) * M * ((P⁻¹)ᵀ * Pᵀ) := by simp only [Matrix.mul_assoc]
        _ = M := by rw [hPr, hTl, Matrix.one_mul, Matrix.mul_one]

private lemma checkerField_bounds {A B : Mat2} (hA : A.PosDef) (hB : B.PosDef) :
    ∃ β : ℝ, 0 ≤ β ∧ ∀ y v, ‖matVec (checkerField A B y) v‖ ≤ β * ‖v‖ := by
  obtain ⟨_, βA, _, hβA, _, hubA⟩ := matVec_bounds_of_posDef hA
  obtain ⟨_, βB, _, hβB, _, hubB⟩ := matVec_bounds_of_posDef hB
  refine ⟨max βA βB, le_trans hβA.le (le_max_left _ _), fun y v => ?_⟩
  dsimp only [checkerField]; split_ifs
  · exact le_trans (hubA v) (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · exact le_trans (hubB v) (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

private lemma homog_smul_iff {c : ℝ} (hc : 0 < c) (S : ℝ × ℝ → Mat2) (M : Mat2) :
    IsHomogLattice 1 (fun y => c • S y) M ↔ IsHomogLattice 1 S (c⁻¹ • M) := by
  constructor
  · intro h q
    obtain ⟨g, hg, hor, havg⟩ := h q
    refine ⟨g, hg, fun ψ hψ => ?_, ?_⟩
    · have h0 := hor ψ hψ
      have heq : (fun x => inner ℝ (matVec (c • S x) (q + g x)) (gradVec ψ x)) =
          fun x => c * inner ℝ (matVec (S x) (q + g x)) (gradVec ψ x) := by
        funext x; rw [matVec_smul_mat, real_inner_smul_left]
      rw [heq, integral_const_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left hc.ne'
    · have heq : (fun x => matVec (c • S x) (q + g x)) =
          fun x => c • matVec (S x) (q + g x) := funext fun x => matVec_smul_mat _ _ _
      rw [heq, integral_smul] at havg
      rw [matVec_smul_mat, ← havg, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  · intro h q
    obtain ⟨g, hg, hor, havg⟩ := h q
    refine ⟨g, hg, fun ψ hψ => ?_, ?_⟩
    · have heq : (fun x => inner ℝ (matVec (c • S x) (q + g x)) (gradVec ψ x)) =
          fun x => c * inner ℝ (matVec (S x) (q + g x)) (gradVec ψ x) := by
        funext x; rw [matVec_smul_mat, real_inner_smul_left]
      rw [heq, integral_const_mul, hor ψ hψ, mul_zero]
    · have heq : (fun x => matVec (c • S x) (q + g x)) =
          fun x => c • matVec (S x) (q + g x) := funext fun x => matVec_smul_mat _ _ _
      rw [heq, integral_smul, havg, matVec_smul_mat, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]

end Mo261512Proof

theorem OMA.solution : type_of% @OMA.S_mo_261512_c2.main := by
  open OMA.S_mo_261512_c2 Mo261512Proof in
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: characterization and bounds of geomMean A B
    intro A B hA hB
    exact ⟨geomMean_posDef hA hB, geomMean_schur hA hB,
      fun X hX hpsd => geomMean_maximal hA hB hX hpsd,
      (geomMean_bounds hA hB).1, (geomMean_bounds hA hB).2⟩
  · -- Part 2: Serre–Sikorav d = 2 homogenization theorem
    intro A B hA hB
    set G := geomMean A B
    have hG : G.PosDef := geomMean_posDef hA hB
    set P := sqrt2 G
    have hP_pd : P.PosDef := sqrt2_posDef hG
    have hP_sym : P.IsSymm := (posDef_iff_isSymm_quad.mp hP_pd).1
    have hP_det : IsUnit P.det := isUnit_iff_ne_zero.mpr (posDef_diag_det_pos hP_pd).2.2.ne'
    have hPPt : P * Pᵀ = G := by rw [hP_sym.eq]; exact sqrt2_mul_self hG
    have hPi_det : IsUnit (P⁻¹).det := posDef_inv_det_unit hP_det
    have hPr : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP_det
    have hPl : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP_det
    have hTr : Pᵀ * (P⁻¹)ᵀ = 1 := by rw [← Matrix.transpose_mul, hPl, Matrix.transpose_one]
    have hTl : (P⁻¹)ᵀ * Pᵀ = 1 := by rw [← Matrix.transpose_mul, hPr, Matrix.transpose_one]
    let A' := P⁻¹ * A * (P⁻¹)ᵀ
    let B' := P⁻¹ * B * (P⁻¹)ᵀ
    have hA' : A'.PosDef := posDef_cong hA hPi_det
    have hB' : B'.PosDef := posDef_cong hB hPi_det
    have hB'_eq : B' = A'⁻¹ := by
      have hsA := sqrt2_posDef hA
      have hsA_S := (posDef_iff_isSymm_quad.mp hsA).1
      have hsA_u : IsUnit (sqrt2 A).det := isUnit_iff_ne_zero.mpr (posDef_diag_det_pos hsA).2.2.ne'
      have hsA_sq : sqrt2 A * sqrt2 A = A := sqrt2_mul_self hA
      have hAi : A⁻¹ = (sqrt2 A)⁻¹ * (sqrt2 A)⁻¹ :=
        Matrix.inv_eq_right_inv (calc
          A * ((sqrt2 A)⁻¹ * (sqrt2 A)⁻¹)
              = (sqrt2 A * sqrt2 A) * ((sqrt2 A)⁻¹ * (sqrt2 A)⁻¹) := by rw [hsA_sq]
            _ = sqrt2 A * ((sqrt2 A * (sqrt2 A)⁻¹) * (sqrt2 A)⁻¹) := by simp only [Matrix.mul_assoc]
            _ = sqrt2 A * (1 * (sqrt2 A)⁻¹) := by rw [Matrix.mul_nonsing_inv _ hsA_u]
            _ = sqrt2 A * (sqrt2 A)⁻¹ := by rw [Matrix.one_mul]
            _ = 1 := Matrix.mul_nonsing_inv _ hsA_u)
      set C := (sqrt2 A)⁻¹ * B * (sqrt2 A)⁻¹
      have hsAi_S : ((sqrt2 A)⁻¹).IsSymm := (posDef_iff_isSymm_quad.mp (posDef_inv hsA)).1
      have hC_pd : C.PosDef := posDef_conj_symm hB hsAi_S (posDef_inv_det_unit hsA_u)
      have hGAG : G * A⁻¹ * G = B := by
        dsimp only [G, geomMean]
        rw [hAi]
        calc sqrt2 A * sqrt2 C * sqrt2 A * ((sqrt2 A)⁻¹ * (sqrt2 A)⁻¹) *
              (sqrt2 A * sqrt2 C * sqrt2 A)
            = sqrt2 A * sqrt2 C * (sqrt2 A * (sqrt2 A)⁻¹) * ((sqrt2 A)⁻¹ * sqrt2 A) *
              sqrt2 C * sqrt2 A := by simp only [Matrix.mul_assoc]
          _ = sqrt2 A * (sqrt2 C * sqrt2 C) * sqrt2 A := by
              rw [Matrix.mul_nonsing_inv _ hsA_u, Matrix.nonsing_inv_mul _ hsA_u]
              simp only [Matrix.mul_one, Matrix.mul_assoc]
          _ = sqrt2 A * C * sqrt2 A := by rw [sqrt2_mul_self hC_pd]
          _ = (sqrt2 A * (sqrt2 A)⁻¹) * B * ((sqrt2 A)⁻¹ * sqrt2 A) := by
              dsimp only [C]; simp only [Matrix.mul_assoc]
          _ = B := by rw [Matrix.mul_nonsing_inv _ hsA_u, Matrix.nonsing_inv_mul _ hsA_u,
              Matrix.one_mul, Matrix.mul_one]
      have hG_u : IsUnit G.det := isUnit_iff_ne_zero.mpr (posDef_diag_det_pos hG).2.2.ne'
      have hA_u : IsUnit A.det := isUnit_iff_ne_zero.mpr (posDef_diag_det_pos hA).2.2.ne'
      have hA'B' : A' * B' = 1 := by
        dsimp only [A', B']
        have hmid : (P⁻¹)ᵀ * P⁻¹ = G⁻¹ :=
          (Matrix.inv_eq_right_inv (by
            rw [← hPPt, Matrix.mul_assoc, ← Matrix.mul_assoc Pᵀ (P⁻¹)ᵀ,
              hTr, Matrix.one_mul, hPr])).symm
        calc (P⁻¹ * A * (P⁻¹)ᵀ) * (P⁻¹ * B * (P⁻¹)ᵀ)
            = P⁻¹ * A * ((P⁻¹)ᵀ * P⁻¹) * B * (P⁻¹)ᵀ := by simp only [Matrix.mul_assoc]
          _ = P⁻¹ * A * G⁻¹ * (G * A⁻¹ * G) * (P⁻¹)ᵀ := by rw [hmid, hGAG]
          _ = P⁻¹ * A * (G⁻¹ * G) * A⁻¹ * G * (P⁻¹)ᵀ := by simp only [Matrix.mul_assoc]
          _ = P⁻¹ * (A * A⁻¹) * G * (P⁻¹)ᵀ := by
              rw [Matrix.nonsing_inv_mul _ hG_u]; simp only [Matrix.mul_one, Matrix.mul_assoc]
          _ = P⁻¹ * (P * Pᵀ) * (P⁻¹)ᵀ := by
              rw [Matrix.mul_nonsing_inv _ hA_u, Matrix.mul_one, hPPt]
          _ = (P⁻¹ * P) * (Pᵀ * (P⁻¹)ᵀ) := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hPl, hTr, Matrix.one_mul]
      have hA'_u : IsUnit A'.det := isUnit_iff_ne_zero.mpr (posDef_diag_det_pos hA').2.2.ne'
      calc B' = 1 * B' := by simp
        _ = (A'⁻¹ * A') * B' := by rw [Matrix.nonsing_inv_mul _ hA'_u]
        _ = A'⁻¹ * (A' * B') := by rw [Matrix.mul_assoc]
        _ = A'⁻¹ := by rw [hA'B', Matrix.mul_one]
    let φP : ℝ × ℝ → ℝ × ℝ := fun y => toPair (matVec P (ofPair y))
    let φPi : ℝ × ℝ → ℝ × ℝ := fun x => toPair (matVec P⁻¹ (ofPair x))
    have hφP_meas : Measurable φP := by
      have : φP = fun y => (P 0 0 * y.1 + P 0 1 * y.2, P 1 0 * y.1 + P 1 1 * y.2) := by
        funext ⟨a, b⟩; simp [φP, toPair, ofPair, matVec, mulVec, dotProduct, Fin.sum_univ_two]
      rw [this]; fun_prop
    have hφPi_meas : Measurable φPi := by
      have : φPi = fun x => (P⁻¹ 0 0 * x.1 + P⁻¹ 0 1 * x.2, P⁻¹ 1 0 * x.1 + P⁻¹ 1 1 * x.2) := by
        funext ⟨a, b⟩; simp [φPi, toPair, ofPair, matVec, mulVec, dotProduct, Fin.sum_univ_two]
      rw [this]; fun_prop
    have hinv_comp : ∀ y, φPi (φP y) = y := fun ⟨a, b⟩ => by
      simp only [φPi, φP, toPair, ofPair]
      have h1 : WithLp.toLp 2 ![matVec P (WithLp.toLp 2 ![a, b]) 0, matVec P (WithLp.toLp 2 ![a, b]) 1] =
          matVec P (WithLp.toLp 2 ![a, b]) := by ext i; fin_cases i <;> simp
      rw [h1, ← matVec_mul, hPl, matVec_one]; simp
    have hE_meas : MeasurableSet {x : ℝ × ℝ | φPi x ∈ checker} :=
      measurableSet_checker.preimage hφPi_meas
    have hpre_E : φP ⁻¹' {x : ℝ × ℝ | φPi x ∈ checker} = checker := by
      ext y; simp [hinv_comp y]
    have hE_half : (cellP P).real {x : ℝ × ℝ | φPi x ∈ checker} = 1 / 2 := by
      simp only [Measure.real, cellP]
      rw [Measure.map_apply hφP_meas hE_meas, hpre_E]
      exact cell2_checker_eq.1
    have hEc_half : (cellP P).real {x : ℝ × ℝ | φPi x ∈ checker}ᶜ = 1 / 2 := by
      simp only [Measure.real, cellP]
      rw [Measure.map_apply hφP_meas hE_meas.compl, Set.preimage_compl, hpre_E]
      exact cell2_checker_eq.2
    have hhom_S' : ∀ M : Mat2,
        IsHomogLattice 1 (fun y => if y ∈ checker then A' else B') M ↔ M = 1 := by
      change ∀ M, IsHomogLattice 1 (checkerField A' B') M ↔ M = 1
      rw [hB'_eq]; exact checker_homog_one hA'
    refine ⟨P, hP_det, hPPt, hA', hB', hB'_eq, measurableSet_checker,
      cell2_checker_eq.1, cell2_checker_eq.2, hhom_S', hE_meas, hE_half, hEc_half, ?_, ?_, ?_, ?_⟩
    · intro x
      have hshift : φPi (toPair (ofPair x + matVec P (WithLp.toLp 2 ![1, 0]))) =
          ((φPi x).1 + 1, (φPi x).2) := by
        dsimp only [φPi]
        have h1 : ofPair (toPair (ofPair x + matVec P (WithLp.toLp 2 ![1, 0]))) =
            ofPair x + matVec P (WithLp.toLp 2 ![1, 0]) := by ext i; fin_cases i <;> simp [toPair, ofPair]
        rw [h1, matVec_add, ← matVec_mul, hPl, matVec_one]
        ext <;> simp [toPair, ofPair]
      have hc := checker_periodic (φPi x) 1 0
      simp only [Int.cast_one, Int.cast_zero, add_zero] at hc
      change P * (if φPi (toPair (ofPair x + matVec P (WithLp.toLp 2 ![1, 0]))) ∈ checker then A' else B') * Pᵀ =
        P * (if φPi x ∈ checker then A' else B') * Pᵀ
      rw [hshift]; simp only [hc]
    · intro x
      have hshift : φPi (toPair (ofPair x + matVec P (WithLp.toLp 2 ![0, 1]))) =
          ((φPi x).1, (φPi x).2 + 1) := by
        dsimp only [φPi]
        have h1 : ofPair (toPair (ofPair x + matVec P (WithLp.toLp 2 ![0, 1]))) =
            ofPair x + matVec P (WithLp.toLp 2 ![0, 1]) := by ext i; fin_cases i <;> simp [toPair, ofPair]
        rw [h1, matVec_add, ← matVec_mul, hPl, matVec_one]
        ext <;> simp [toPair, ofPair]
      have hc := checker_periodic (φPi x) 0 1
      simp only [Int.cast_zero, Int.cast_one, add_zero] at hc
      change P * (if φPi (toPair (ofPair x + matVec P (WithLp.toLp 2 ![0, 1]))) ∈ checker then A' else B') * Pᵀ =
        P * (if φPi x ∈ checker then A' else B') * Pᵀ
      rw [hshift]; simp only [hc]
    · intro x
      by_cases hx : φPi x ∈ checker
      · have hx' : x ∈ {x | φPi x ∈ checker} := hx
        change P * (if φPi x ∈ checker then A' else B') * Pᵀ = if x ∈ {x | φPi x ∈ checker} then A else B
        rw [if_pos hx, if_pos hx']
        dsimp only [A']
        calc P * (P⁻¹ * A * (P⁻¹)ᵀ) * Pᵀ = (P * P⁻¹) * A * ((P⁻¹)ᵀ * Pᵀ) := by simp only [Matrix.mul_assoc]
          _ = A := by rw [hPr, hTl, Matrix.one_mul, Matrix.mul_one]
      · have hx' : x ∉ {x | φPi x ∈ checker} := hx
        change P * (if φPi x ∈ checker then A' else B') * Pᵀ = if x ∈ {x | φPi x ∈ checker} then A else B
        rw [if_neg hx, if_neg hx']
        dsimp only [B']
        calc P * (P⁻¹ * B * (P⁻¹)ᵀ) * Pᵀ = (P * P⁻¹) * B * ((P⁻¹)ᵀ * Pᵀ) := by simp only [Matrix.mul_assoc]
          _ = B := by rw [hPr, hTl, Matrix.one_mul, Matrix.mul_one]
    · intro M
      have hiff : IsHomogLattice P (fun x => P * checkerField A' B' (φPi x) * Pᵀ) M ↔
          IsHomogLattice 1 (checkerField A' B') (P⁻¹ * M * (P⁻¹)ᵀ) :=
        lattice_homog_iff hP_det (fun hu => checkerField_aem A' B' hu)
          (checkerField_bounds hA' hB') M
      rw [show (fun x => P * (if φPi x ∈ checker then A' else B') * Pᵀ) =
          (fun x => P * checkerField A' B' (φPi x) * Pᵀ) from rfl, hiff]
      have hhom1 := hhom_S' (P⁻¹ * M * (P⁻¹)ᵀ)
      rw [show (fun y => if y ∈ checker then A' else B') = checkerField A' B' from rfl] at hhom1
      rw [hhom1]
      constructor
      · intro hM
        rw [← hPPt]
        calc M = 1 * M * 1 := by simp
          _ = (P * P⁻¹) * M * ((P⁻¹)ᵀ * Pᵀ) := by rw [hPr, hTl]
          _ = P * (P⁻¹ * M * (P⁻¹)ᵀ) * Pᵀ := by simp only [Matrix.mul_assoc]
          _ = P * Pᵀ := by rw [hM, Matrix.mul_one]
      · intro hM
        rw [hM, ← hPPt]
        calc P⁻¹ * (P * Pᵀ) * (P⁻¹)ᵀ = (P⁻¹ * P) * (Pᵀ * (P⁻¹)ᵀ) := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hPl, hTr, Matrix.one_mul]
  · -- Part 3: Keller / Jikov–Kozlov–Oleinik special case
    intro A hA
    have hd : 0 < A.det := (posDef_diag_det_pos hA).2.2
    set s := Real.sqrt A.det
    have hs : 0 < s := Real.sqrt_pos.mpr hd
    have hB : (A.det • A⁻¹).PosDef := posDef_smul (posDef_inv hA) hd
    refine ⟨hB, geomMean_scale_inv hA, fun M => ?_⟩
    set A' := s⁻¹ • A
    have hA' : A'.PosDef := posDef_smul hA (inv_pos.mpr hs)
    have hdetA' : A'.det = 1 := by
      dsimp only [A']; rw [Matrix.det_smul, Fintype.card_fin]
      have : (s⁻¹) ^ 2 * A.det = 1 := by
        rw [inv_pow, Real.sq_sqrt hd.le, inv_mul_cancel₀ hd.ne']
      exact this
    have hB_eq : A.det • A⁻¹ = s • A'⁻¹ := by
      dsimp only [A']
      rw [mat2_inv_smul (isUnit_iff_ne_zero.mpr hd.ne') (inv_ne_zero hs.ne'),
        inv_inv, smul_smul, Real.mul_self_sqrt hd.le]
    have hS_eq : (fun y : ℝ × ℝ => if y ∈ checker then A else A.det • A⁻¹) =
        fun y => s • checkerField A' A'⁻¹ y := funext fun y => by
      dsimp only [checkerField]; split_ifs
      · dsimp only [A']; rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
      · exact hB_eq
    rw [hS_eq, homog_smul_iff hs, checker_homog_one hA']
    constructor
    · intro hM
      calc M = s • (s⁻¹ • M) := by rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
        _ = s • 1 := by rw [hM]
    · intro hM; rw [hM, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]


