import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R5
import Mathlib

/-!
The determinantal conjecture when one of the two matrices has the form of a scalar matrix plus a
matrix of rank at most one. In an orthonormal eigenbasis of the other matrix the determinant is
expanded by the formula for a diagonal matrix plus a matrix of rank at most one. The squared
absolute values of the entries of one row of a unitary matrix are the weights of a convex
combination of permutation products, and only transpositions and the identity occur. This is an
elementary case. No priority is claimed.

Credit: Lean text written by Claude Opus 5.6.
-/

open Matrix

namespace DetNear

variable {n : Type} [Fintype n] [DecidableEq n]

lemma det_diag_add_rank_one_unit (e u w : n → ℂ) (he : ∀ i, e i ≠ 0) :
    (diagonal e + vecMulVec u w).det
      = ∏ i, e i + ∑ i, u i * w i * ∏ j ∈ Finset.univ.erase i, e j := by
  have hdet : IsUnit (diagonal e).det := by
    rw [det_diagonal]
    exact (Finset.prod_ne_zero_iff.2 fun i _ => he i).isUnit
  have hinv : (diagonal e)⁻¹ = diagonal (fun i => (e i)⁻¹) := by
    apply inv_eq_right_inv
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (he i)
  have h := det_add_replicateCol_mul_replicateRow (ι := Unit) hdet u w
  have hv : vecMulVec u w = replicateCol Unit u * replicateRow Unit w := by
    ext i j
    simp [vecMulVec_apply, mul_apply]
  rw [hv, h, det_diagonal, det_unique, hinv]
  have hs : ((1 : Matrix Unit Unit ℂ) + replicateRow Unit w * diagonal (fun i => (e i)⁻¹) *
      replicateCol Unit u) default default = 1 + ∑ i, w i * (e i)⁻¹ * u i := by
    simp [mul_apply, diagonal_apply]
  rw [hs, mul_add, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ e (Finset.mem_univ i)]
  field_simp [he i]

lemma det_diag_add_rank_one (e u w : n → ℂ) :
    (diagonal e + vecMulVec u w).det
      = ∏ i, e i + ∑ i, u i * w i * ∏ j ∈ Finset.univ.erase i, e j := by
  let F : ℂ → ℂ := fun t => (diagonal (fun i => e i + t) + vecMulVec u w).det
  let G : ℂ → ℂ := fun t =>
    ∏ i, (e i + t) + ∑ i, u i * w i * ∏ j ∈ Finset.univ.erase i, (e j + t)
  have hF : Continuous F := by
    refine Continuous.matrix_det ?_
    refine Continuous.add (Continuous.matrix_diagonal ?_) continuous_const
    fun_prop
  have hG : Continuous G := by fun_prop
  have hd : Dense ((Set.range fun i => -e i)ᶜ : Set ℂ) :=
    (Set.finite_range _).countable.dense_compl ℝ
  have hFG : F = G := by
    refine Continuous.ext_on hd hF hG ?_
    intro t ht
    refine det_diag_add_rank_one_unit (fun i => e i + t) u w fun i hi => ht ⟨i, ?_⟩
    simpa using (eq_neg_of_add_eq_zero_right hi).symm
  simpa [F, G] using congrFun hFG 0

lemma prod_swap (a b : n → ℂ) (c : ℂ) (k i : n) (h : ∀ j, j ≠ k → a j = c) :
    ∏ j, (a j + b (Equiv.swap k i j)) =
      (a k + b i) * ∏ j ∈ Finset.univ.erase i, (c + b j) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Equiv.swap_apply_left]
  congr 1
  refine Finset.prod_bij (fun j _ => Equiv.swap k i j) ?_ ?_ ?_ ?_
  · intro j hj
    refine Finset.mem_erase.2 ⟨fun hji => (Finset.mem_erase.1 hj).1 ?_, Finset.mem_univ _⟩
    exact (Equiv.swap k i).injective (by rw [hji, Equiv.swap_apply_left])
  · intro j _ l _ hjl
    exact (Equiv.swap k i).injective hjl
  · intro j hj
    refine ⟨Equiv.swap k i j, Finset.mem_erase.2 ⟨fun hjk => (Finset.mem_erase.1 hj).1 ?_,
      Finset.mem_univ _⟩, Equiv.swap_apply_self k i j⟩
    rw [← Equiv.swap_apply_self k i j, hjk, Equiv.swap_apply_left]
  · intro j hj
    rw [h j (Finset.mem_erase.1 hj).1]

/-- The determinant of a unitary conjugate of `diagonal a` plus `diagonal b`, where `a` is constant away from `k`. -/
lemma core (a b : n → ℂ) (V : Matrix n n ℂ) (hV : V * star V = 1) (c : ℂ) (k : n)
    (h : ∀ j, j ≠ k → a j = c) :
    (star V * diagonal a * V + diagonal b).det
      ∈ convexHull ℝ { x | ∃ σ : Equiv.Perm n, ∏ i, (a i + b (σ i)) = x } := by
  have hV' : star V * V = 1 := mul_eq_one_comm.1 hV
  have ha : diagonal a = c • (1 : Matrix n n ℂ) + vecMulVec (Pi.single k (a k - c)) (Pi.single k 1) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hik : i = k
      · subst hik; simp [vecMulVec_apply]
      · simp [vecMulVec_apply, hik, h i hik]
    · by_cases hik : i = k
      · subst hik; simp [vecMulVec_apply, hij, Ne.symm hij]
      · simp [vecMulVec_apply, hij, hik]
  have hM : star V * diagonal a * V + diagonal b =
      diagonal (fun i => c + b i) + vecMulVec (fun i => (a k - c) * star (V k i)) (fun j => V k j) := by
    rw [ha, mul_add, add_mul, mul_smul_comm, mul_one, smul_mul_assoc, hV']
    ext i j
    have h1 : (star V * vecMulVec (Pi.single k (a k - c)) (Pi.single k 1) * V) i j
        = (a k - c) * star (V k i) * V k j := by
      simp [mul_apply, vecMulVec_apply, Pi.single_apply, star_apply, mul_comm]
    rw [Matrix.add_apply, Matrix.add_apply, h1, Matrix.add_apply, vecMulVec_apply]
    by_cases hij : i = j
    · subst hij; simp; ring
    · simp [hij]
  have hsum : ∑ i, Complex.normSq (V k i) = 1 := by
    have := congrFun (congrFun hV k) k
    rw [mul_apply, one_apply_eq] at this
    have h2 : (∑ i, (Complex.normSq (V k i) : ℂ)) = 1 := by
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [star_apply, Complex.star_def, Complex.mul_conj]
    exact_mod_cast h2
  have hval : (star V * diagonal a * V + diagonal b).det =
      ∑ i, Complex.normSq (V k i) • ∏ j, (a j + b (Equiv.swap k i j)) := by
    rw [hM, det_diag_add_rank_one]
    have h3 : ∏ i, (c + b i) = ∑ i, (Complex.normSq (V k i) : ℂ) * ∏ i, (c + b i) := by
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, hsum, Complex.ofReal_one, one_mul]
    rw [h3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [prod_swap a b c k i h, Complex.real_smul,
      ← Finset.mul_prod_erase Finset.univ (fun j => c + b j) (Finset.mem_univ i)]
    have h4 : star (V k i) * V k i = (Complex.normSq (V k i) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
    rw [← h4]
    ring
  rw [hval]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => Complex.normSq_nonneg _) hsum
    fun i _ => subset_convexHull ℝ _ ⟨Equiv.swap k i, rfl⟩

lemma first (d1 d2 : n → ℂ) (U1 U2 : unitary (Matrix n n ℂ)) (c : ℂ) (k : n)
    (h : ∀ j, j ≠ k → d1 j = c) :
    (U1 * diagonal d1 * star U1 + U2 * diagonal d2 * star U2 : Matrix n n ℂ).det
      ∈ convexHull ℝ { ∏ i, (d1 i + d2 (σ i)) | σ : Equiv.Perm n } := by
  let A : Matrix n n ℂ := U1
  let B : Matrix n n ℂ := U2
  have hA : A * star A = 1 := Unitary.coe_mul_star_self U1
  have hA' : star A * A = 1 := Unitary.coe_star_mul_self U1
  have hB : B * star B = 1 := Unitary.coe_mul_star_self U2
  have hB' : star B * B = 1 := Unitary.coe_star_mul_self U2
  have hV : (star A * B) * star (star A * B) = 1 := by
    rw [star_mul, star_star, mul_assoc, ← mul_assoc B, hB, one_mul, hA']
  have key := core d1 d2 (star A * B) hV c k h
  have hdet : B.det * (star B).det = 1 := by rw [← det_mul, hB, det_one]
  have hEq : A * diagonal d1 * star A + B * diagonal d2 * star B =
      B * (star (star A * B) * diagonal d1 * (star A * B) + diagonal d2) * star B := by
    rw [star_mul, star_star, mul_add, add_mul]
    congr 1
    calc A * diagonal d1 * star A = 1 * (A * diagonal d1 * star A) * 1 := by simp
      _ = B * star B * (A * diagonal d1 * star A) * (B * star B) := by rw [hB]
      _ = _ := by simp only [mul_assoc]
  change (A * diagonal d1 * star A + B * diagonal d2 * star B).det ∈ _
  rw [hEq, det_mul, det_mul, mul_right_comm, hdet, one_mul]
  exact key

theorem near_scalar (d1 d2 : n → ℂ) (U1 U2 : unitary (Matrix n n ℂ))
    (h : ∃ (c : ℂ) (k : n), (∀ j, j ≠ k → d1 j = c) ∨ ∀ j, j ≠ k → d2 j = c) :
    (U1 * diagonal d1 * star U1 + U2 * diagonal d2 * star U2 : Matrix n n ℂ).det
      ∈ convexHull ℝ { ∏ i, (d1 i + d2 (σ i)) | σ : Equiv.Perm n } := by
  obtain ⟨c, k, h | h⟩ := h
  · exact first d1 d2 U1 U2 c k h
  · have := first d2 d1 U2 U1 c k h
    rw [add_comm] at this
    convert this using 2
    ext x
    constructor
    · rintro ⟨σ, rfl⟩
      refine ⟨σ⁻¹, ?_⟩
      rw [← Equiv.prod_comp σ]
      simp [add_comm]
    · rintro ⟨σ, rfl⟩
      refine ⟨σ⁻¹, ?_⟩
      rw [← Equiv.prod_comp σ]
      simp [add_comm]

end DetNear

theorem OMA.solution : OMA.R_DeterminantalConjecture_determinantal_conjecture_R5.H2 := by
  intro n _ _ d1 d2 U1 U2 h
  exact DetNear.near_scalar d1 d2 U1 U2 h
