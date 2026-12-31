import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R5_H3_R1
import Mathlib

/-!
The determinantal conjecture when the spectra of the first matrix and of the negative of the
second lie on one circle. Choose a further point `m` of the circle. The map sending `a` to
`2 * I * (m - c) / (m - a)` takes the circle without `m` into the line of imaginary part one.
Inverting the two matrices multiplies the determinant and every permutation product by the same
factor, so the case follows from the theorem for Hermitian matrices of M. Fiedler, Bounds for the
determinant of the sum of Hermitian matrices, Proc. Amer. Math. Soc. 30 (1971), 27-31, which is
proved in the first part of the file. No priority is claimed.

Credit: the Hermitian part was written by GPT-6.3 Astra, the circle part by Claude Opus 5.6.
-/

namespace Fiedler

open Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

def valProd (r s : n → ℝ) (σ : Equiv.Perm n) : ℝ :=
  ∏ i, (r i + s (σ i))

lemma rectangle (r s : n → ℝ) (i j a b : n) (hij : i ≠ j) (hab : a ≠ b)
    (h : (r i + s a) * (r i + s b) * ((r j + s b) * (r j + s a)) ≤ 0) :
    ∃ σ τ, valProd r s σ * valProd r s τ ≤ 0 := by
  let e := Equiv.swap i a
  have ei : e i = a := Equiv.swap_apply_left _ _
  have ej : a ≠ e j := ei ▸ (show e i ≠ e j from e.injective.ne hij)
  let σ := e.trans (Equiv.swap (e j) b)
  have hi : σ i = a := by
    change Equiv.swap (e j) b (e i) = _
    rw [ei, Equiv.swap_apply_of_ne_of_ne ej hab]
  have hj : σ j = b := Equiv.swap_apply_left _ _
  refine ⟨σ, (Equiv.swap i j).trans σ, ?_⟩
  unfold valProd
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_prod_compl ({i, j} : Finset n)]
  apply mul_nonpos_of_nonpos_of_nonneg
  · simpa [hij, hi, hj] using h
  · apply Finset.prod_nonneg
    intro k hk
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp only [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hk.1 hk.2]
    exact mul_self_nonneg _

lemma signs (r s : n → ℝ)
    (hrow : ∃ i a b, r i + s a ≤ 0 ∧ 0 ≤ r i + s b)
    (hcol : ∃ a i j, r i + s a ≤ 0 ∧ 0 ≤ r j + s a) :
    ∃ σ τ, valProd r s σ * valProd r s τ ≤ 0 := by
  by_cases hz : ∃ i j, r i + s j = 0
  · obtain ⟨i, j, h⟩ := hz
    refine ⟨Equiv.swap i j, 1, ?_⟩
    have hp : valProd r s (Equiv.swap i j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simpa using h)
    simp [hp]
  push Not at hz
  obtain ⟨i, a, b, ha, hb⟩ := hrow
  obtain ⟨c, j, k, hj, hk⟩ := hcol
  obtain ⟨l, _, hl⟩ := Finset.exists_min_image Finset.univ r ⟨i, Finset.mem_univ _⟩
  obtain ⟨d, _, hd⟩ := Finset.exists_max_image Finset.univ s ⟨a, Finset.mem_univ _⟩
  rcases lt_or_gt_of_ne (hz l d) with h | h
  · have hn (x) : r l + s x < 0 := by linarith [hd x (Finset.mem_univ _)]
    apply rectangle r s i l a b
    · rintro rfl
      exact (hn b).not_ge hb
    · rintro rfl
      exact hz i a (le_antisymm ha hb)
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ha hb)
      (mul_nonneg_of_nonpos_of_nonpos (hn b).le (hn a).le)
  · have hp (x) : 0 < r x + s d := by linarith [hl x (Finset.mem_univ _)]
    apply rectangle r s j k c d
    · rintro rfl
      exact hz j c (le_antisymm hj hk)
    · rintro rfl
      exact (hp j).not_ge hj
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hj (hp j).le)
      (mul_nonneg (hp k).le hk)

def D (r : n → ℝ) : Matrix n n ℂ := diagonal fun i => (r i : ℂ)

def rot (U : unitary (Matrix n n ℂ)) (B : Matrix n n ℂ) : Matrix n n ℂ :=
  U * B * star U

def matSum (r s : n → ℝ) (U : unitary (Matrix n n ℂ)) := D r + rot U (D s)

lemma cancelL (U : unitary (Matrix n n ℂ)) :
    (star U : unitary (Matrix n n ℂ)).val * U.val = 1 := U.property.1

lemma cancelR (U : unitary (Matrix n n ℂ)) :
    U.val * (star U : unitary (Matrix n n ℂ)).val = 1 := U.property.2

lemma rot_add (U : unitary (Matrix n n ℂ)) (X Y : Matrix n n ℂ) :
    rot U (X + Y) = rot U X + rot U Y := by
  simp only [rot, Matrix.mul_add, Matrix.add_mul]

lemma rot_det (U : unitary (Matrix n n ℂ)) (B : Matrix n n ℂ) :
    (rot U B).det = B.det := by
  unfold rot
  rw [det_mul, det_mul, mul_right_comm, ← det_mul, cancelR, det_one, one_mul]

lemma rot_inv (U : unitary (Matrix n n ℂ)) (B : Matrix n n ℂ) :
    rot (star U) (rot U B) = B := by
  unfold rot
  rw [star_star, ← Matrix.mul_assoc, ← Matrix.mul_assoc, cancelL, one_mul,
    Matrix.mul_assoc, cancelL, Matrix.mul_one]

lemma det_swap (r s : n → ℝ) (U : unitary (Matrix n n ℂ)) :
    (matSum s r (star U)).det = (matSum r s U).det := by
  rw [← rot_det (star U) (matSum r s U)]
  rw [matSum, matSum, rot_add, rot_inv, add_comm]

lemma norm_eq (U : unitary (Matrix n n ℂ)) (v : n → ℂ) :
    ∑ i, ‖(U.val *ᵥ v) i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  have he : star (U.val *ᵥ v) ⬝ᵥ (U.val *ᵥ v) = star v ⬝ᵥ v := by
    rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul]
    change (star v ᵥ* ((star U).val * U.val)) ⬝ᵥ v = _
    rw [cancelL, vecMul_one]
  apply Complex.ofReal_injective
  simpa [dotProduct, Complex.conj_mul'] using he

lemma mixed (r s : n → ℝ) (U : unitary (Matrix n n ℂ)) (hz : (matSum r s U).det = 0) :
    ∃ i a b, r i + s a ≤ 0 ∧ 0 ≤ r i + s b := by
  obtain ⟨x, hx, hx0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  obtain ⟨k, hk⟩ : ∃ k, x k ≠ 0 := Function.ne_iff.mp hx
  let y := (star U).val *ᵥ x
  have hy : U.val *ᵥ y = x := by
    unfold y
    rw [mulVec_mulVec, cancelR, one_mulVec]
  have hnorm := norm_eq U y
  rw [hy] at hnorm
  obtain ⟨a, _, ha⟩ := Finset.exists_min_image Finset.univ s ⟨k, Finset.mem_univ _⟩
  obtain ⟨b, _, hb⟩ := Finset.exists_max_image Finset.univ s ⟨k, Finset.mem_univ _⟩
  let c := (s a + s b) / 2
  let d := (s b - s a) / 2
  have hs : U.val *ᵥ (D s *ᵥ y) = -(D r *ᵥ x) := by
    rw [matSum, rot, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec] at hx0
    exact eq_neg_of_add_eq_zero_right hx0
  have he : U.val *ᵥ ((c : ℂ) • y - D s *ᵥ y) = (c : ℂ) • x + D r *ᵥ x := by
    rw [mulVec_sub, mulVec_smul, hy, hs, sub_neg_eq_add]
  have heq : ∑ i, (c + r i)^2 * ‖x i‖^2 = ∑ i, (c - s i)^2 * ‖y i‖^2 := by
    have h := norm_eq U ((c : ℂ) • y - D s *ᵥ y)
    rw [he] at h
    simpa only [D, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      mulVec_diagonal, ← add_mul, ← sub_mul, ← Complex.ofReal_add, ← Complex.ofReal_sub,
      norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] using h
  by_contra h
  have hr (i) : d^2 < (c + r i)^2 := by
    have hn : ¬ (r i + s a ≤ 0 ∧ 0 ≤ r i + s b) := fun ht => h ⟨i, a, b, ht⟩
    have hl := ha b (Finset.mem_univ _)
    unfold c d
    push Not at hn
    rcases le_or_gt (r i + s a) 0 with ht | ht
    · nlinarith [mul_pos_of_neg_of_neg (show r i + s a < 0 by linarith [hn ht]) (hn ht)]
    · nlinarith [mul_pos ht (show 0 < r i + s b by linarith)]
  have hlt : ∑ i, d^2 * ‖x i‖^2 < ∑ i, (c + r i)^2 * ‖x i‖^2 :=
    Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_right (hr i).le (sq_nonneg _))
      ⟨k, Finset.mem_univ _, mul_lt_mul_of_pos_right (hr k) (pow_pos (norm_pos_iff.mpr hk) _)⟩
  rw [heq, ← Finset.mul_sum, hnorm, Finset.mul_sum] at hlt
  apply hlt.not_ge
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold c d
  nlinarith [mul_nonneg (sub_nonneg.mpr (ha i (Finset.mem_univ _)))
    (sub_nonneg.mpr (hb i (Finset.mem_univ _)))]

open NormedSpace
open scoped Matrix.Norms.L2Operator

lemma off_perm {σ : Equiv.Perm n} (h : σ ≠ 1) (i : n) :
    ∃ j, j ≠ i ∧ σ j ≠ j := by
  by_contra! hn
  apply h
  ext j
  change σ j = j
  by_cases hj : j = i
  · subst j
    by_contra hi
    exact hi (σ.injective (hn (σ i) hi))
  exact hn j hj

lemma entry_deriv {X : ℝ → Matrix n n ℂ} {Y : Matrix n n ℂ}
    (h : HasDerivAt X Y 0) (i j : n) :
    HasDerivAt (fun t => X t i j) (Y i j) 0 :=
  ((Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt 0 h

lemma det_deriv_one {X : ℝ → Matrix n n ℂ} {Y : Matrix n n ℂ}
    (h : HasDerivAt X Y 0) (h0 : X 0 = 1) :
    HasDerivAt (fun t => (X t).det) Y.trace 0 := by
  classical
  let f (σ : Equiv.Perm n) (t : ℝ) := (↑(Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, X t (σ i) i
  have hd (σ : Equiv.Perm n) :
      HasDerivAt (f σ) (if σ = 1 then Y.trace else 0) 0 := by
    have hp := HasDerivAt.fun_finsetProd (u := Finset.univ)
      (f := fun i t => X t (σ i) i) (f' := fun i => Y (σ i) i)
      (fun i _ => entry_deriv h (σ i) i)
    have hh := hp.const_mul (↑(Equiv.Perm.sign σ : ℤ) : ℂ)
    by_cases he : σ = 1
    · subst σ
      simpa [f, h0, Matrix.trace] using hh
    · have hz (i : n) : ∏ j ∈ Finset.univ.erase i, X 0 (σ j) j = 0 := by
        obtain ⟨j, hji, hj⟩ := off_perm he i
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩)
          (by simp [h0, hj])
      simpa [f, he, hz] using hh
  have ht := HasDerivAt.fun_sum (u := Finset.univ) (A := f)
    (A' := fun σ => if σ = 1 then Y.trace else 0) (fun σ _ => hd σ)
  simpa only [f, Matrix.det_apply', Finset.sum_ite_eq', Finset.mem_univ, if_true] using ht

lemma det_deriv {X : ℝ → Matrix n n ℂ} {Y M : Matrix n n ℂ}
    (h : HasDerivAt X Y 0) (h0 : X 0 = M) (hm : IsUnit M.det) :
    HasDerivAt (fun t => (X t).det) ((Y * M⁻¹).trace * M.det) 0 := by
  have hh := (det_deriv_one (h.mul_const M⁻¹) (by rw [h0, mul_nonsing_inv _ hm])).mul_const M.det
  have he (t : ℝ) : (X t * M⁻¹).det * M.det = (X t).det := by
    rw [← det_mul, Matrix.mul_assoc, nonsing_inv_mul _ hm, Matrix.mul_one]
  simpa only [he] using hh

lemma zero_deriv {f : ℝ → ℂ} {v : ℂ} (hf : HasDerivAt f v 0)
    (hr : ∀ t, ((f t).re : ℂ) = f t) (he : IsLocalExtr (fun t => (f t).re) 0) : v = 0 := by
  have hd : HasDerivAt (fun t => (f t).re) v.re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hf
  rw [he.hasDerivAt_eq_zero hd] at hd
  have h0 : HasDerivAt (fun t => ((f t).re : ℂ)) 0 0 := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hd
    rw [map_zero] at h
    exact h
  simp only [hr] at h0
  exact hf.unique h0

omit [Fintype n] in
lemma herm_D (r : n → ℝ) : (D r).IsHermitian := by
  apply isHermitian_diagonal_of_self_adjoint
  ext i
  simp

lemma herm_rot (B : Matrix n n ℂ) (hb : B.IsHermitian) (U : unitary (Matrix n n ℂ)) :
    (rot U B).IsHermitian := by
  change (U.val * B * U.valᴴ)ᴴ = U.val * B * U.valᴴ
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hb.eq,
    Matrix.mul_assoc]

lemma det_real {M : Matrix n n ℂ} (h : M.IsHermitian) : (M.det.re : ℂ) = M.det := by
  apply Complex.conj_eq_iff_re.mp
  change star M.det = M.det
  rw [← det_conjTranspose, h.eq]

lemma skew_exp {K : Matrix n n ℂ} (hK : star K = -K) (t : ℝ) :
    exp (t • K) ∈ unitary (Matrix n n ℂ) := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (Matrix n n ℂ)
  have he : star (exp (t • K)) = exp (t • -K) := by
    rw [star_exp, star_smul, star_trivial, hK]
  constructor
  · rw [he, smul_neg, ← NormedSpace.exp_add_of_commute (Commute.refl _).neg_left, neg_add_cancel, exp_zero]
  · rw [he, smul_neg, ← NormedSpace.exp_add_of_commute (Commute.refl _).neg_right, add_neg_cancel, exp_zero]

lemma compactU : CompactSpace (unitary (Matrix n n ℂ)) := by
  let := FiniteDimensional.proper_real (Matrix n n ℂ)
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_closedBall (0 : Matrix n n ℂ) 1).of_isClosed_subset
  · exact (isClosed_eq (continuous_id.star.mul continuous_id) continuous_const).inter
      (isClosed_eq (continuous_id.mul continuous_id.star) continuous_const)
  · intro U hu
    rw [Metric.mem_closedBall, dist_zero_right]
    rcases subsingleton_or_nontrivial (Matrix n n ℂ) with hs | hn
    · rw [Subsingleton.elim U 0, norm_zero]
      exact zero_le_one
    · exact (CStarRing.norm_of_mem_unitary hu).le

omit [DecidableEq n] in
lemma gram_zero (X : Matrix n n ℂ) (h : (Xᴴ * X).trace = 0) : X = 0 := by
  have hn : ∑ i, ∑ j, ‖X j i‖ ^ 2 = 0 := by
    apply Complex.ofReal_injective
    simpa [Matrix.trace, Matrix.mul_apply, Complex.conj_mul'] using h
  ext i j
  have hc := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => Finset.sum_nonneg (fun l _ => sq_nonneg ‖X l k‖))).mp hn j (Finset.mem_univ _)
  have he := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => sq_nonneg ‖X k j‖)).mp hc i (Finset.mem_univ _)
  simpa using he

lemma critical_trace {A B : Matrix n n ℂ} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hm : IsUnit (A + B).det)
    (he : (∀ V, (A + B).det.re ≤ (A + rot V B).det.re) ∨
      (∀ V, (A + rot V B).det.re ≤ (A + B).det.re))
    (K : Matrix n n ℂ) (hk : star K = -K) :
    (K * (B * (A + B)⁻¹ - (A + B)⁻¹ * B)).trace = 0 := by
  let V (t : ℝ) : unitary (Matrix n n ℂ) := ⟨_, skew_exp hk t⟩
  let X (t : ℝ) := A + exp (t • K) * B * exp (t • -K)
  have hv (t : ℝ) : X t = A + rot (V t) B := by
    change X t = A + exp (t • K) * B * star (exp (t • K))
    rw [star_exp, star_smul, star_trivial, hk]
  have h0 : X 0 = A + B := by simp [X]
  have hd : HasDerivAt X (K * B - B * K) 0 := by
    have h1 := (hasDerivAt_exp_smul_const K (0 : ℝ)).mul_const B
    have h2 := hasDerivAt_exp_smul_const (-K) (0 : ℝ)
    simpa only [X, zero_smul, exp_zero, Matrix.one_mul, Matrix.mul_one, mul_neg, sub_eq_add_neg]
      using (h1.fun_mul h2).const_add A
  have hr (t : ℝ) : ((X t).det.re : ℂ) = (X t).det := by
    rw [hv]
    exact det_real (ha.add (herm_rot B hb _))
  have hx : IsLocalExtr (fun t => (X t).det.re) 0 := by
    rcases he with he | he
    · left
      exact Filter.Eventually.of_forall fun t => by
        change (X 0).det.re ≤ (X t).det.re
        rw [h0, hv]
        exact he _
    · right
      exact Filter.Eventually.of_forall fun t => by
        change (X t).det.re ≤ (X 0).det.re
        rw [h0, hv]
        exact he _
  have hz := (mul_eq_zero.mp (zero_deriv (det_deriv hd h0 hm) hr hx)).resolve_right hm.ne_zero
  rw [Matrix.sub_mul, trace_sub, Matrix.mul_assoc K, Matrix.mul_assoc B, trace_mul_comm B] at hz
  rw [Matrix.mul_sub, trace_sub, ← Matrix.mul_assoc K _ B]
  exact hz

lemma commute_critical {A B : Matrix n n ℂ} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hm : IsUnit (A + B).det)
    (he : (∀ V, (A + B).det.re ≤ (A + rot V B).det.re) ∨
      (∀ V, (A + rot V B).det.re ≤ (A + B).det.re)) :
    A * B = B * A := by
  let M := A + B
  let C := B * M⁻¹ - M⁻¹ * B
  have hinv : (M⁻¹)ᴴ = M⁻¹ := (ha.add hb).inv.eq
  have hc : Cᴴ = -C := by
    unfold C
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hb.eq, hinv, neg_sub]
  have hk : star Cᴴ = -Cᴴ := by
    rw [star_eq_conjTranspose, conjTranspose_conjTranspose, hc, neg_neg]
  have hz : C = 0 := gram_zero C (critical_trace ha hb hm he Cᴴ hk)
  have hcomm : B * M⁻¹ = M⁻¹ * B := sub_eq_zero.mp hz
  have h := congrArg (fun X => M * X * M) hcomm
  change M * (B * M⁻¹) * M = M * (M⁻¹ * B) * M at h
  rw [← Matrix.mul_assoc M B, nonsing_inv_mul_cancel_right M _ hm,
    mul_nonsing_inv_cancel_left M _ hm] at h
  unfold M at h
  rw [Matrix.add_mul, Matrix.mul_add] at h
  exact add_right_cancel h

end Fiedler

namespace Fiedler

open Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

lemma diagonal_of_commute (r : n → ℝ) (hr : Function.Injective r)
    (B : Matrix n n ℂ) (hc : D r * B = B * D r) :
    B = diagonal fun i => B i i := by
  ext i j
  rw [diagonal_apply]
  split_ifs with hij
  · rw [hij]
  have he := congrArg (fun M : Matrix n n ℂ => M i j) hc
  change (D r * B) i j = (B * D r) i j at he
  rw [D, diagonal_mul, mul_diagonal, mul_comm (B i j)] at he
  exact (mul_eq_zero.mp (show ((r i : ℂ) - r j) * B i j = 0 by
    rw [sub_mul, he, sub_self])).resolve_left
    (sub_ne_zero.mpr (Complex.ofReal_injective.ne (hr.ne hij)))

lemma transversal (U : unitary (Matrix n n ℂ)) :
    ∃ σ : Equiv.Perm n, ∀ i, U.val i (σ i) ≠ 0 := by
  have h := det_ne_zero_of_left_inverse (cancelL U)
  rw [Matrix.det_apply'] at h
  obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hp : ∏ i, U.val (σ i) i ≠ 0 := right_ne_zero_of_mul hσ
  refine ⟨σ.symm, fun i => ?_⟩
  simpa using (Finset.prod_ne_zero_iff.mp hp) (σ.symm i) (Finset.mem_univ _)

lemma value_of_commute (r s : n → ℝ) (hr : Function.Injective r)
    (U : unitary (Matrix n n ℂ)) (hc : D r * rot U (D s) = rot U (D s) * D r) :
    ∃ σ, (matSum r s U).det.re = valProd r s σ := by
  let B := rot U (D s)
  have hd := diagonal_of_commute r hr B hc
  obtain ⟨σ, hσ⟩ := transversal U
  have hu : B * U.val = U.val * D s := by
    unfold B rot
    rw [Matrix.mul_assoc, cancelL, Matrix.mul_one]
  rw [hd] at hu
  have he (i : n) : B i i = (s (σ i) : ℂ) := by
    apply mul_right_cancel₀ (hσ i)
    rw [← diagonal_mul (fun j => B j j), hu, D, mul_diagonal, mul_comm]
  refine ⟨σ, ?_⟩
  change (D r + B).det.re = _
  rw [hd, D, diagonal_add, det_diagonal]
  simp only [he, ← Complex.ofReal_add, ← Complex.ofReal_prod, Complex.ofReal_re, valProd]

lemma rot_mul (U V : unitary (Matrix n n ℂ)) (B : Matrix n n ℂ) :
    rot (V * U) B = rot V (rot U B) := by
  simp only [rot, star_mul, Submonoid.coe_mul, Matrix.mul_assoc]

def realDet (r s : n → ℝ) (U : unitary (Matrix n n ℂ)) : ℝ := (matSum r s U).det.re

lemma extremal_bounds (r s : n → ℝ) (hr : Function.Injective r)
    (U : unitary (Matrix n n ℂ))
    (he : (∀ V, realDet r s U ≤ realDet r s V) ∨ (∀ V, realDet r s V ≤ realDet r s U)) :
    ∃ σ τ, valProd r s σ ≤ realDet r s U ∧ realDet r s U ≤ valProd r s τ := by
  by_cases hz : (matSum r s U).det = 0
  · have hz' : (matSum s r (star U)).det = 0 := (det_swap r s U).trans hz
    obtain ⟨a, i, j, h1, h2⟩ := mixed s r (star U) hz'
    obtain ⟨σ, τ, hστ⟩ := signs r s (mixed r s U hz)
      ⟨a, i, j, by rwa [add_comm], by rwa [add_comm]⟩
    unfold realDet
    rw [hz, Complex.zero_re]
    rcases mul_nonpos_iff.mp hστ with h | h
    · exact ⟨τ, σ, h.2, h.1⟩
    · exact ⟨σ, τ, h.1, h.2⟩
  have hc : D r * rot U (D s) = rot U (D s) * D r := by
    apply commute_critical (herm_D r) (herm_rot _ (herm_D s) U) (isUnit_iff_ne_zero.mpr hz)
    rcases he with he | he
    · left
      intro V
      rw [← rot_mul]
      exact he (V * U)
    · right
      intro V
      rw [← rot_mul]
      exact he (V * U)
  obtain ⟨σ, hσ⟩ := value_of_commute r s hr U hc
  exact ⟨σ, σ, hσ.ge, hσ.le⟩

lemma simple_bounds (r s : n → ℝ) (hr : Function.Injective r)
    (U : unitary (Matrix n n ℂ)) :
    ∃ σ τ, valProd r s σ ≤ realDet r s U ∧ realDet r s U ≤ valProd r s τ := by
  let := compactU (n := n)
  have hf : Continuous (realDet r s) := by
    apply Complex.continuous_re.comp
    apply Continuous.matrix_det
    change Continuous (fun V : unitary (Matrix n n ℂ) => D r + V.val * D s * star V.val)
    exact continuous_const.add ((continuous_subtype_val.mul continuous_const).mul
      continuous_subtype_val.star)
  obtain ⟨L, _, hl⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty) hf.continuousOn
  obtain ⟨H, _, hh⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty) hf.continuousOn
  have hL (V) : realDet r s L ≤ realDet r s V := hl (Set.mem_univ V)
  have hH (V) : realDet r s V ≤ realDet r s H := hh (Set.mem_univ V)
  obtain ⟨σ, _, hσ, _⟩ := extremal_bounds r s hr L (Or.inl hL)
  obtain ⟨_, τ, _, hτ⟩ := extremal_bounds r s hr H (Or.inr hH)
  exact ⟨σ, τ, hσ.trans (hL U), (hH U).trans hτ⟩

end Fiedler

namespace Fiedler

open Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

lemma dense_simple : Dense {r : n → ℝ | Function.Injective r} := by
  let F (p : {p : n × n // p.1 ≠ p.2}) := {r : n → ℝ | r p.val.1 ≠ r p.val.2}
  have ho (p) : IsOpen (F p) := isOpen_ne_fun (continuous_apply _) (continuous_apply _)
  have hd (p) : Dense (F p) := by
    apply dense_iff_inter_open.mpr
    rintro T hT ⟨r, hr⟩
    let g (a : ℝ) := Function.update r p.val.1 a
    have hg : Continuous g := by
      apply continuous_pi
      intro j
      by_cases hj : j = p.val.1
      · subst j
        simp only [g, Function.update_self]
        exact continuous_id
      · simp only [g, Function.update_of_ne hj]
        exact continuous_const
    have hn : (g ⁻¹' T).Nonempty := by
      refine ⟨r p.val.1, ?_⟩
      simpa [g] using hr
    obtain ⟨a, ha, he⟩ := dense_iff_inter_open.mp (dense_compl_singleton (r p.val.2))
      _ (hT.preimage hg) hn
    refine ⟨g a, ha, ?_⟩
    change Function.update r p.val.1 a p.val.1 ≠ Function.update r p.val.1 a p.val.2
    rw [Function.update_self, Function.update_of_ne p.property.symm]
    exact he
  apply (dense_iInter_of_isOpen ho hd).mono
  intro r hr i j hij
  by_contra h
  exact Set.mem_iInter.mp hr ⟨(i, j), h⟩ hij

lemma bounds (r s : n → ℝ) (U : unitary (Matrix n n ℂ)) :
    ∃ σ τ, valProd r s σ ≤ realDet r s U ∧ realDet r s U ≤ valProd r s τ := by
  classical
  let T := {x | ∃ σ τ, valProd x s σ ≤ realDet x s U ∧ realDet x s U ≤ valProd x s τ}
  have hf : Continuous (fun x => realDet x s U) := by
    apply Complex.continuous_re.comp
    apply Continuous.matrix_det
    apply Continuous.add _ continuous_const
    apply continuous_matrix
    intro i j
    simp only [D, Matrix.diagonal_apply]
    split_ifs
    · exact Complex.continuous_ofReal.comp (continuous_apply _)
    · exact continuous_const
  have hp (σ : Equiv.Perm n) : Continuous (fun x => valProd x s σ) := by
    unfold valProd
    exact continuous_finsetProd _ (fun i _ => (continuous_apply i).add continuous_const)
  have hT : IsClosed T := by
    unfold T
    simp only [Set.ofPred_exists, Set.ofPred_and]
    apply isClosed_iUnion_of_finite
    intro σ
    apply isClosed_iUnion_of_finite
    intro τ
    exact (isClosed_le (hp σ) hf).inter (isClosed_le hf (hp τ))
  have hsub : {x : n → ℝ | Function.Injective x} ⊆ T :=
    fun x hx => simple_bounds x s hx U
  exact hT.closure_subset (closure_mono hsub (dense_simple r))

lemma rot_affine (z w : ℂ) (r : n → ℝ) (U : unitary (Matrix n n ℂ)) :
    rot U (diagonal fun i => z + w * r i) = z • (1 : Matrix n n ℂ) + w • rot U (D r) := by
  have hd : (diagonal fun i => z + w * r i) = z • (1 : Matrix n n ℂ) + w • D r := by
    ext i j
    by_cases h : i = j <;> simp [h, D]
  rw [hd]
  unfold rot
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.smul_mul, cancelR]

lemma affine_det (z w : ℂ) (r s : n → ℝ) (U V : unitary (Matrix n n ℂ)) :
    (rot U (diagonal fun i => z + w * r i) + rot V (diagonal fun i => -z + w * s i)).det =
      w ^ Fintype.card n * (realDet r s (star U * V) : ℂ) := by
  have h : (realDet r s (star U * V) : ℂ) = (matSum r s (star U * V)).det :=
    det_real ((herm_D r).add (herm_rot _ (herm_D s) _))
  rw [rot_affine, rot_affine, neg_smul, add_add_add_comm, add_neg_cancel, zero_add,
    ← smul_add, det_smul, h, ← rot_det (star U) (rot U (D r) + rot V (D s))]
  rw [rot_add, rot_inv, matSum, rot_mul]

omit [DecidableEq n] in
lemma affine_prod (z w : ℂ) (r s : n → ℝ) (σ : Equiv.Perm n) :
    ∏ i, ((z + w * r i) + (-z + w * s (σ i))) =
      w ^ Fintype.card n * (valProd r s σ : ℂ) := by
  rw [valProd, Complex.ofReal_prod, ← Finset.card_univ, ← Finset.prod_const,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [Complex.ofReal_add]
  ring

lemma scaled_hull (c : ℂ) {T : Set ℂ} {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hx : c * x ∈ T) (hz : c * z ∈ T) : c * y ∈ convexHull ℝ T := by
  have hy : y ∈ segment ℝ x z := by
    rw [segment_eq_Icc (hxy.trans hyz)]
    exact ⟨hxy, hyz⟩
  obtain ⟨a, b, ha, hb, hab, h⟩ := hy
  have hm := convex_convexHull ℝ T (subset_convexHull ℝ T hx) (subset_convexHull ℝ T hz) ha hb hab
  rw [← h, smul_eq_mul, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul]
  rw [Complex.real_smul, Complex.real_smul] at hm
  convert hm using 1
  ring

end Fiedler

open Fiedler

theorem hermitian_family (n : Type) [Fintype n] [DecidableEq n] (d1 d2 : n → ℂ) (U1 U2 : unitary (Matrix n n ℂ))
    (h : ∃ (z w : ℂ) (r s : n → ℝ), (∀ i, d1 i = z + w * r i) ∧ (∀ i, d2 i = -z + w * s i)) :
    (U1 * Matrix.diagonal d1 * star U1 + U2 * Matrix.diagonal d2 * star U2).det
      ∈ convexHull ℝ { ∏ i, (d1 i + d2 (σ i)) | σ : Equiv.Perm n } := by
  obtain ⟨z, w, r, s, h1, h2⟩ := h
  obtain ⟨σ, τ, hσ, hτ⟩ := bounds r s (star U1 * U2)
  change (rot U1 (Matrix.diagonal d1) + rot U2 (Matrix.diagonal d2)).det ∈ _
  rw [funext h1, funext h2, affine_det]
  exact scaled_hull _ hσ hτ ⟨σ, affine_prod z w r s σ⟩ ⟨τ, affine_prod z w r s τ⟩

namespace DetCircle

open Matrix Fiedler

variable {n : Type} [Fintype n] [DecidableEq n]

lemma rot_mul_rot (U : unitary (Matrix n n ℂ)) (X Y : Matrix n n ℂ) :
    rot U X * rot U Y = rot U (X * Y) := by
  unfold rot
  calc U.val * X * star U.val * (U.val * Y * star U.val)
      = U.val * X * (star U.val * U.val) * Y * star U.val := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [show star U.val * U.val = 1 from U.property.1, Matrix.mul_one,
        Matrix.mul_assoc U.val X Y]
      rfl

lemma rot_one (U : unitary (Matrix n n ℂ)) : rot U (1 : Matrix n n ℂ) = 1 := by
  unfold rot
  rw [Matrix.mul_one]
  exact U.property.2

lemma rot_smul (U : unitary (Matrix n n ℂ)) (q : ℂ) (X : Matrix n n ℂ) :
    rot U (q • X) = q • rot U X := by
  simp only [rot, Matrix.mul_smul, Matrix.smul_mul]

lemma split_diag (U : unitary (Matrix n n ℂ)) (m q : ℂ) (e : n → ℂ) :
    rot U (diagonal fun i => m + q * (e i)⁻¹)
      = m • (1 : Matrix n n ℂ) + q • rot U (diagonal fun i => (e i)⁻¹) := by
  have hd : (diagonal fun i => m + q * (e i)⁻¹)
      = m • (1 : Matrix n n ℂ) + q • diagonal fun i => (e i)⁻¹ := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [hd, rot_add, rot_smul, rot_smul, rot_one]

/-- Inverting both matrices multiplies the determinant by an explicit factor. -/
lemma det_invert (U V : unitary (Matrix n n ℂ)) (m q : ℂ) (e f : n → ℂ)
    (he : ∀ i, e i ≠ 0) (hf : ∀ i, f i ≠ 0) :
    (rot U (diagonal fun i => m + -q * (e i)⁻¹) + rot V (diagonal fun i => -m + q * (f i)⁻¹)).det
      = q ^ Fintype.card n * (∏ i, e i)⁻¹ * (∏ i, f i)⁻¹
        * (rot U (diagonal e) + rot V (diagonal fun i => -f i)).det := by
  have h1 : rot U (diagonal e) * rot U (diagonal fun i => (e i)⁻¹) = 1 := by
    rw [rot_mul_rot, diagonal_mul_diagonal]
    simp only [mul_inv_cancel₀ (he _)]
    rw [diagonal_one, rot_one]
  have h2 : rot V (diagonal fun i => (f i)⁻¹) * rot V (diagonal f) = 1 := by
    rw [rot_mul_rot, diagonal_mul_diagonal]
    simp only [inv_mul_cancel₀ (hf _)]
    rw [diagonal_one, rot_one]
  have hneg : rot V (diagonal fun i => -f i) = -rot V (diagonal f) := by
    have : (diagonal fun i => -f i) = (-1 : ℂ) • diagonal f := by
      ext i j
      by_cases h : i = j <;> simp [h]
    rw [this, rot_smul, neg_one_smul]
  have key : rot U (diagonal e)
      * (rot V (diagonal fun i => (f i)⁻¹) - rot U (diagonal fun i => (e i)⁻¹)) * rot V (diagonal f)
      = rot U (diagonal e) + rot V (diagonal fun i => -f i) := by
    rw [Matrix.mul_sub, h1, Matrix.sub_mul, Matrix.mul_assoc, h2, Matrix.mul_one, Matrix.one_mul,
      hneg, sub_eq_add_neg]
  have hdet := congrArg Matrix.det key
  rw [det_mul, det_mul, rot_det, rot_det, det_diagonal, det_diagonal] at hdet
  have hsum : rot U (diagonal fun i => m + -q * (e i)⁻¹) + rot V (diagonal fun i => -m + q * (f i)⁻¹)
      = q • (rot V (diagonal fun i => (f i)⁻¹) - rot U (diagonal fun i => (e i)⁻¹)) := by
    rw [split_diag, split_diag, smul_sub, neg_smul, neg_smul]
    abel
  rw [hsum, det_smul, ← hdet]
  have pe : (∏ i, e i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => he i
  have pf : (∏ i, f i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hf i
  field_simp

omit [DecidableEq n] in
lemma prod_invert (m q : ℂ) (e f : n → ℂ) (he : ∀ i, e i ≠ 0) (hf : ∀ i, f i ≠ 0)
    (σ : Equiv.Perm n) :
    ∏ i, ((m + -q * (e i)⁻¹) + (-m + q * (f (σ i))⁻¹))
      = q ^ Fintype.card n * (∏ i, e i)⁻¹ * (∏ i, f i)⁻¹ * ∏ i, (e i + -f (σ i)) := by
  rw [← Equiv.prod_comp σ f, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_inv_distrib,
    ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h1 := he i
  have h2 := hf (σ i)
  field_simp
  ring

lemma mul_hull (c : ℂ) {S T : Set ℂ} (h : ∀ x ∈ S, c * x ∈ T) {y : ℂ}
    (hy : y ∈ convexHull ℝ S) : c * y ∈ convexHull ℝ T := by
  let g : ℂ →ₗ[ℝ] ℂ := LinearMap.mulLeft ℝ c
  have h1 : g y ∈ g '' convexHull ℝ S := ⟨y, hy, rfl⟩
  rw [g.image_convexHull] at h1
  refine convexHull_mono ?_ h1
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx

/-- Two different points `m`, `a` of a circle with centre `c`. -/
lemma im_one (c m a : ℂ) (hn : ‖a - c‖ = ‖m - c‖) (hne : m ≠ a) :
    (2 * Complex.I * (m - c) / (m - a)).im = 1 := by
  have h0 : m - a ≠ 0 := sub_ne_zero.2 hne
  have hs : Complex.normSq (a - c) = Complex.normSq (m - c) := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hn]
  have hp : Complex.normSq (m - a) ≠ 0 := by simpa using h0
  rw [Complex.div_im]
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat] at *
  rw [← sub_div, div_eq_one_iff_eq hp]
  linarith

lemma exists_point (c a : ℂ) (ha : a ≠ c) (S : Set ℂ) (hS : S.Finite) :
    ∃ m, ‖m - c‖ = ‖a - c‖ ∧ m ∉ S := by
  have hpos : 0 < ‖a - c‖ := norm_pos_iff.2 (sub_ne_zero.2 ha)
  have hinf : (Metric.sphere c ‖a - c‖).Infinite := by
    have hc : IsPreconnected (Metric.sphere c ‖a - c‖) :=
      isPreconnected_sphere (by simp [Complex.rank_real_complex]) c _
    refine hc.infinite_of_nontrivial ?_
    refine ⟨a, by simp [dist_eq_norm], 2 * c - a, ?_, ?_⟩
    · rw [mem_sphere_iff_norm, show 2 * c - a - c = -(a - c) by ring, norm_neg]
    · intro h
      apply ha
      have : (2 : ℂ) * a = 2 * c := by linear_combination h
      exact mul_left_cancel₀ two_ne_zero this
  obtain ⟨m, hm, hmS⟩ := hinf.exists_notMem_finite hS
  exact ⟨m, by simpa using hm, hmS⟩

theorem circle_family (n : Type) [Fintype n] [DecidableEq n] (d1 d2 : n → ℂ)
    (U1 U2 : unitary (Matrix n n ℂ))
    (h : ∃ (c : ℂ) (ρ : ℝ), (∀ i, ‖d1 i - c‖ = ρ) ∧ ∀ i, ‖-d2 i - c‖ = ρ) :
    (U1 * Matrix.diagonal d1 * star U1 + U2 * Matrix.diagonal d2 * star U2).det
      ∈ convexHull ℝ { ∏ i, (d1 i + d2 (σ i)) | σ : Equiv.Perm n } := by
  obtain ⟨c, ρ, h1, h2⟩ := h
  by_cases hd : ∀ i, d1 i = c
  · refine hermitian_family n d1 d2 U1 U2 ⟨c, 0, 0, 0, fun i => by simp [hd i], fun i => ?_⟩
    have hρ : ρ = 0 := by rw [← h1 i, hd i]; simp
    have := h2 i
    rw [hρ, norm_eq_zero] at this
    simp only [zero_mul, add_zero]
    linear_combination -this
  push Not at hd
  obtain ⟨j, hj⟩ := hd
  obtain ⟨m, hm, hmS⟩ := exists_point c (d1 j) hj (Set.range d1 ∪ Set.range fun i => -d2 i)
    ((Set.finite_range _).union (Set.finite_range _))
  rw [h1 j] at hm
  have hρ : 0 < ρ := by rw [← h1 j]; exact norm_pos_iff.2 (sub_ne_zero.2 hj)
  have hmc : m - c ≠ 0 := norm_pos_iff.1 (hm ▸ hρ)
  have m1 (i) : m ≠ d1 i := fun h => hmS (Or.inl ⟨i, h.symm⟩)
  have m2 (i) : m ≠ -d2 i := fun h => hmS (Or.inr ⟨i, h.symm⟩)
  let q : ℂ := 2 * Complex.I * (m - c)
  have hq : q ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hmc
  let e : n → ℂ := fun i => q / (m - d1 i)
  let f : n → ℂ := fun i => q / (m - -d2 i)
  have he (i) : e i ≠ 0 := div_ne_zero hq (sub_ne_zero.2 (m1 i))
  have hf (i) : f i ≠ 0 := div_ne_zero hq (sub_ne_zero.2 (m2 i))
  have e1 (i) : d1 i = m + -q * (e i)⁻¹ := by
    have := sub_ne_zero.2 (m1 i)
    simp only [e, inv_div]
    field_simp
    ring
  have e2 (i) : d2 i = -m + q * (f i)⁻¹ := by
    have := sub_ne_zero.2 (m2 i)
    simp only [f, inv_div]
    field_simp
    ring
  have r1 (i) : e i = Complex.I + 1 * ((e i).re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using im_one c m (d1 i) ((h1 i).trans hm.symm) (m1 i)
  have r2 (i) : -f i = -Complex.I + 1 * ((-(f i).re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp
    · have h3 : (f i).im = 1 := im_one c m (-d2 i) ((h2 i).trans hm.symm) (m2 i)
      simp [h3]
  have base := hermitian_family n e (fun i => -f i) U1 U2
    ⟨Complex.I, 1, fun i => (e i).re, fun i => -(f i).re, r1, r2⟩
  change (rot U1 (Matrix.diagonal d1) + rot U2 (Matrix.diagonal d2)).det ∈ _
  change (rot U1 (Matrix.diagonal e) + rot U2 (Matrix.diagonal fun i => -f i)).det ∈ _ at base
  rw [funext e1, funext e2, det_invert U1 U2 m q e f he hf]
  refine mul_hull _ ?_ base
  rintro _ ⟨σ, rfl⟩
  exact ⟨σ, prod_invert m q e f he hf σ⟩

end DetCircle

theorem OMA.solution : OMA.R_DeterminantalConjecture_determinantal_conjecture_R5_H3_R1.H1 := by
  intro n _ _ d1 d2 U1 U2 h
  exact DetCircle.circle_family n d1 d2 U1 U2 h
