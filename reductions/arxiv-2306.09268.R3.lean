import OMAStatements.S_arxiv_2306_09268
import Mathlib

/-!
# Reduction of the Funk geometry volume-growth conjecture via polar-projective duality and even moments

Source: Dmitry Faifman, Constantin Vernicos, and Cormac Walsh,
*Volume growth of Funk geometry and the flags of polytopes*,
arXiv:2306.09268 (Geometry & Topology 29 (2025), 3773–3811).

We reduce Conjecture 1.1 and the nonsymmetric simplex conjecture of arXiv:2306.09268
(`OMA.S_arxiv_2306_09268.main`) to two clean double-integral / moment inequalities in
dimensions `n ≥ 2`:

* `H1`: For `n ≥ 2`, centrally symmetric compact convex `K ⊂ ℝ^n` with `0 ∈ interior K`,
  and `t ∈ (0, 1)`, the even-moment power series
  `∑' k, C(n + 2k, n) * t^(n + 2k) * ∬_{K × K°} ⟨x, y⟩^(2k) dy dx`
  is minimized by the unit hypercube `[-1, 1]^n`.
* `H2`: For `n ≥ 2`, compact convex `K ⊂ ℝ^n` with `0 ∈ interior K`, and `t ∈ (0, 1)`,
  the polar-projective double integral
  `∬_{K × K°} (1 - t ⟨x, y⟩)^(-(n + 1)) dy dx`
  is minimized by the centered simplex `Δ_n - b_n`.

Inside this reduction we prove without `sorry`:
1. Full translation invariance and `GL(n, ℝ)`-invariance of the Funk ball volume `funkVolume`.
2. The exact polar-projective diffeomorphism Jacobian `det D(y ↦ y / (1 - ⟨x, y⟩)) = (1 - ⟨x, y⟩)^(-(n+1))`
   and double-integral representation
   `funkVolume K 0 r = t^n * ∫ x in K, ∫ y in K°, (1 - t ⟨x, y⟩)^(-(n + 1))`
   for `t = 1 - exp (-r)` (Proposition 2.2 of Faifman–Vernicos–Walsh).
3. The exact standard simplex volume `volume (simplex n) = 1 / n!` and exact hypercube Funk volume
   `funkVolume [-1, 1]^n 0 r = (2^n / n!) * (log (2 * exp r - 1))^n` for all `n ≥ 1` and `r > 0`
   (and hence for every parallelotope `L '' [-1, 1]^n` by `GL(n, ℝ)`-invariance).
4. Complete resolution of dimension `n = 1` (both the nonsymmetric simplex bound and the
   centrally symmetric bound) via exact integration and AM-GM.
5. The exact even-moment power series expansion of `funkVolume K 0 r` for all centrally
   symmetric compact convex bodies `K` with `0 ∈ interior K`.
-/

namespace OMA.R_arxiv_2306_09268_R3

open MeasureTheory Filter Topology
open scoped BigOperators ENNReal Pointwise

noncomputable section

private abbrev E (n : ℕ) := Fin n → ℝ

private def dot {n : ℕ} (x y : E n) : ℝ :=
  ∑ i, x i * y i

private def polarAt {n : ℕ} (K : Set (E n)) (x : E n) : Set (E n) :=
  {y | ∀ z ∈ K, dot y (z - x) ≤ 1}

private def polar {n : ℕ} (K : Set (E n)) : Set (E n) :=
  {y | ∀ z ∈ K, dot y z ≤ 1}

private def forwardBall {n : ℕ} (K : Set (E n)) (c : E n) (r : ℝ) : Set (E n) :=
  (fun y : E n => c + (1 - Real.exp (-r)) • (y - c)) '' K

private def funkVolume {n : ℕ} (K : Set (E n)) (c : E n) (r : ℝ) : ℝ :=
  ∫ x in forwardBall K c r, (volume (polarAt K x)).toReal

private def simplex (n : ℕ) : Set (E n) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) ≤ 1}

private def openSimplex (n : ℕ) : Set (E n) :=
  {x | (∀ i, 0 < x i) ∧ (∑ i, x i) ≤ 1}

private def barycenter (n : ℕ) : E n :=
  fun _ => 1 / ((n : ℝ) + 1)

private def centeredSimplex (n : ℕ) : Set (E n) :=
  (fun x : E n => x - barycenter n) '' simplex n

private def unitCube (n : ℕ) : Set (E n) :=
  Set.pi Set.univ (fun _ : Fin n => Set.Icc (-1 : ℝ) 1)

/-! ### Basic bilinear properties of `dot` and geometry of `polar` -/

private lemma dot_comm {n : ℕ} (x y : E n) : dot x y = dot y x := by
  simp only [dot, mul_comm]

private lemma dot_add_right {n : ℕ} (x y z : E n) : dot x (y + z) = dot x y + dot x z := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma dot_sub_right {n : ℕ} (x y z : E n) : dot x (y - z) = dot x y - dot x z := by
  simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma dot_smul_left {n : ℕ} (c : ℝ) (x y : E n) : dot (c • x) y = c * dot x y := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private lemma dot_smul_right {n : ℕ} (c : ℝ) (x y : E n) : dot x (c • y) = c * dot x y := by
  rw [dot_comm, dot_smul_left, dot_comm]

private lemma dot_neg_left {n : ℕ} (x y : E n) : dot (-x) y = -dot x y := by
  simp only [dot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

private lemma dot_neg_right {n : ℕ} (x y : E n) : dot x (-y) = -dot x y := by
  rw [dot_comm, dot_neg_left, dot_comm]

private lemma continuous_dot {n : ℕ} : Continuous (fun p : E n × E n => dot p.1 p.2) := by
  unfold dot
  fun_prop

private lemma continuous_dot_left {n : ℕ} (x : E n) : Continuous (fun y : E n => dot x y) :=
  continuous_dot.comp (continuous_const.prodMk continuous_id)

private def dotCLM {n : ℕ} (x : E n) : E n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => dot x y
      map_add' := fun y z => dot_add_right x y z
      map_smul' := fun c y => by simp [dot_smul_right] }

@[simp]
private lemma dotCLM_apply {n : ℕ} (x y : E n) : dotCLM x y = dot x y := rfl

private lemma isClosed_polar {n : ℕ} (K : Set (E n)) : IsClosed (polar K) := by
  have h : polar K = ⋂ z ∈ K, {y : E n | dot y z ≤ 1} := by
    ext y; simp [polar]
  rw [h]
  refine isClosed_biInter fun z _ => ?_
  exact isClosed_le (continuous_dot.comp (continuous_id.prodMk continuous_const)) continuous_const

private lemma isCompact_polar {n : ℕ} {K : Set (E n)} (hint : (0 : E n) ∈ interior K) :
    IsCompact (polar K) := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
  obtain ⟨δ, hδ, hball⟩ := hint
  have hsub : polar K ⊆ Metric.closedBall (0 : E n) (2 / δ) := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    let s : ℝ := if 0 ≤ y i then 1 else -1
    let z : E n := Pi.single i ((δ / 2) * s)
    have hzK : z ∈ K := by
      apply hball
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hδ]
      intro j
      by_cases hj : j = i
      · subst hj
        simp only [z, Pi.single_eq_same, Real.norm_eq_abs, abs_mul]
        have hs : |s| = 1 := by
          dsimp only [s]; split_ifs <;> norm_num
        rw [hs, mul_one, abs_of_pos (by positivity)]
        linarith
      · simp [z, Pi.single_eq_of_ne hj, hδ]
    have hdot := hy z hzK
    have hval : dot y z = (δ / 2) * |y i| := by
      unfold dot
      rw [Finset.sum_eq_single i]
      · simp only [z, Pi.single_eq_same, s]
        split_ifs with h0
        · rw [abs_of_nonneg h0]; ring
        · rw [abs_of_neg (not_le.mp h0)]; ring
      · intro j _ hji
        simp [z, Pi.single_eq_of_ne hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hval] at hdot
    rw [Real.norm_eq_abs]
    have hle : |y i| * (δ / 2) ≤ 1 := by linarith
    have h1 : |y i| ≤ 1 / (δ / 2) := (le_div_iff₀ (by positivity)).mpr hle
    have h2 : 1 / (δ / 2) = 2 / δ := by field_simp
    linarith
  exact (isCompact_closedBall (0 : E n) (2 / δ)).of_isClosed_subset (isClosed_polar K) hsub

private lemma abs_dot_le_one_of_symm {n : ℕ} {K : Set (E n)}
    (hsym : ∀ x : E n, x ∈ K ↔ -x ∈ K) {x y : E n} (hx : x ∈ K) (hy : y ∈ polar K) :
    |dot x y| ≤ 1 := by
  rw [abs_le]
  constructor
  · have h1 := hy (-x) ((hsym x).mp hx)
    rw [dot_neg_right, dot_comm] at h1
    linarith
  · rw [dot_comm]
    exact hy x hx

/-! ### Module 1: Translation invariance and `GL(n, ℝ)`-invariance of `funkVolume` -/

private lemma polarAt_translate {n : ℕ} (K : Set (E n)) (v x : E n) :
    polarAt ((fun z => z + v) '' K) (x + v) = polarAt K x := by
  ext y
  simp only [polarAt, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · intro h z hz
    have := h (z + v) ⟨z, hz, rfl⟩
    simpa [add_sub_add_right_eq_sub] using this
  · rintro h w ⟨z, hz, rfl⟩
    simpa [add_sub_add_right_eq_sub] using h z hz

private lemma forwardBall_translate {n : ℕ} (K : Set (E n)) (v c : E n) (r : ℝ) :
    forwardBall ((fun z => z + v) '' K) (c + v) r =
      (fun x => x + v) '' forwardBall K c r := by
  ext w
  simp only [forwardBall, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨c + (1 - Real.exp (-r)) • (z - c), ⟨z, hz, rfl⟩, ?_⟩
    simp only [add_sub_add_right_eq_sub]
    abel
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨z + v, ⟨z, hz, rfl⟩, ?_⟩
    simp only [add_sub_add_right_eq_sub]
    abel

private lemma funkVolume_translate {n : ℕ} (K : Set (E n)) (v c : E n) (r : ℝ) :
    funkVolume ((fun z => z + v) '' K) (c + v) r = funkVolume K c r := by
  unfold funkVolume
  rw [forwardBall_translate]
  have hmp : MeasurePreserving (fun x : E n => x + v) volume volume :=
    measurePreserving_add_right volume v
  have hinj : Function.Injective (fun x : E n => x + v) := add_left_injective v
  have hme : MeasurableEmbedding (fun x : E n => x + v) :=
    (Homeomorph.addRight v).toMeasurableEquiv.measurableEmbedding
  have hstep := hmp.setIntegral_preimage_emb hme
    (fun w => (volume (polarAt ((fun z => z + v) '' K) w)).toReal)
    ((fun x => x + v) '' forwardBall K c r)
  rw [Set.preimage_image_eq _ hinj] at hstep
  rw [← hstep]
  congr 1
  ext x
  rw [polarAt_translate]

private lemma funkVolume_simplex_eq_centered (n : ℕ) (r : ℝ) :
    funkVolume (simplex n) (barycenter n) r = funkVolume (centeredSimplex n) 0 r := by
  have hcs : centeredSimplex n = (fun z : E n => z + (-barycenter n)) '' simplex n := by
    ext x; simp [centeredSimplex, sub_eq_add_neg]
  have h0 : barycenter n + (-barycenter n) = 0 := add_neg_cancel _
  rw [hcs, ← h0]
  exact (funkVolume_translate (simplex n) (-barycenter n) (barycenter n) r).symm

/-- Transpose of a linear equivalence on `Fin n → ℝ` with respect to `dot`. -/
private def transposeEquiv {n : ℕ} (L : E n ≃ₗ[ℝ] E n) : E n ≃ₗ[ℝ] E n :=
  LinearEquiv.ofLinearMap
    (Matrix.toLin' (LinearMap.toMatrix' L.toLinearMap).transpose)
    (Matrix.toLin' (LinearMap.toMatrix' L.symm.toLinearMap).transpose)
    (by
      have hcomp : LinearMap.toMatrix' L.symm.toLinearMap * LinearMap.toMatrix' L.toLinearMap = 1 := by
        rw [← LinearMap.toMatrix'_mul]
        have : L.symm.toLinearMap * L.toLinearMap = 1 := by ext x; simp
        rw [this, LinearMap.toMatrix'_one]
      have ht : (LinearMap.toMatrix' L.toLinearMap).transpose *
          (LinearMap.toMatrix' L.symm.toLinearMap).transpose = 1 := by
        rw [← Matrix.transpose_mul, hcomp, Matrix.transpose_one]
      rw [← Matrix.toLin'_mul, ht, Matrix.toLin'_one])
    (by
      have hcomp : LinearMap.toMatrix' L.toLinearMap * LinearMap.toMatrix' L.symm.toLinearMap = 1 := by
        rw [← LinearMap.toMatrix'_mul]
        have : L.toLinearMap * L.symm.toLinearMap = 1 := by ext x; simp
        rw [this, LinearMap.toMatrix'_one]
      have ht : (LinearMap.toMatrix' L.symm.toLinearMap).transpose *
          (LinearMap.toMatrix' L.toLinearMap).transpose = 1 := by
        rw [← Matrix.transpose_mul, hcomp, Matrix.transpose_one]
      rw [← Matrix.toLin'_mul, ht, Matrix.toLin'_one])

private lemma dot_transposeEquiv {n : ℕ} (L : E n ≃ₗ[ℝ] E n) (y z : E n) :
    dot (transposeEquiv L y) z = dot y (L z) := by
  have hL : L z = Matrix.mulVec (LinearMap.toMatrix' L.toLinearMap) z := by
    have := Matrix.toLin'_toMatrix' L.toLinearMap
    exact congrArg (fun f => f z) this.symm
  have hT : transposeEquiv L y =
      Matrix.mulVec (LinearMap.toMatrix' L.toLinearMap).transpose y := rfl
  rw [hL, hT]
  unfold dot
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma det_transposeEquiv {n : ℕ} (L : E n ≃ₗ[ℝ] E n) :
    LinearMap.det (transposeEquiv L).toLinearMap = LinearMap.det L.toLinearMap := by
  change LinearMap.det (Matrix.toLin' (LinearMap.toMatrix' L.toLinearMap).transpose) =
    LinearMap.det L.toLinearMap
  rw [LinearMap.det_toLin', Matrix.det_transpose, LinearMap.det_toMatrix']

private lemma det_linearEquiv_ne_zero {n : ℕ} (L : E n ≃ₗ[ℝ] E n) :
    LinearMap.det L.toLinearMap ≠ 0 := by
  intro h
  have h1 : LinearMap.det (L.toLinearMap.comp L.symm.toLinearMap) = 1 := by
    have hc : L.toLinearMap.comp L.symm.toLinearMap = LinearMap.id := by ext x; simp
    rw [hc, LinearMap.det_id]
  rw [LinearMap.det_comp, h, zero_mul] at h1
  exact zero_ne_one h1

private lemma det_symm_linearEquiv {n : ℕ} (L : E n ≃ₗ[ℝ] E n) :
    LinearMap.det L.symm.toLinearMap = (LinearMap.det L.toLinearMap)⁻¹ := by
  have h1 : LinearMap.det L.toLinearMap * LinearMap.det L.symm.toLinearMap = 1 := by
    rw [← LinearMap.det_comp]
    have hc : L.toLinearMap.comp L.symm.toLinearMap = LinearMap.id := by ext x; simp
    rw [hc, LinearMap.det_id]
  exact eq_inv_of_mul_eq_one_right h1

private lemma polarAt_linearEquiv {n : ℕ} (L : E n ≃ₗ[ℝ] E n) (K : Set (E n)) (x : E n) :
    polarAt (L '' K) (L x) = (transposeEquiv L).symm.toLinearMap '' polarAt K x := by
  ext y
  simp only [polarAt, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · intro hy
    refine ⟨transposeEquiv L y, ?_, by simp⟩
    intro z hz
    have := hy (L z) ⟨z, hz, rfl⟩
    rw [← map_sub, ← dot_transposeEquiv] at this
    exact this
  · rintro ⟨w, hw, rfl⟩ _ ⟨z, hz, rfl⟩
    rw [← map_sub, ← dot_transposeEquiv]
    simpa using hw z hz

private lemma forwardBall_linearEquiv {n : ℕ} (L : E n ≃ₗ[ℝ] E n) (K : Set (E n)) (c : E n)
    (r : ℝ) : forwardBall (L '' K) (L c) r = L '' forwardBall K c r := by
  ext w
  simp only [forwardBall, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨c + (1 - Real.exp (-r)) • (z - c), ⟨z, hz, rfl⟩, ?_⟩
    simp [map_add, map_smul, map_sub]
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨L z, ⟨z, hz, rfl⟩, ?_⟩
    simp [map_add, map_smul, map_sub]

private lemma funkVolume_linearEquiv {n : ℕ} (L : E n ≃ₗ[ℝ] E n) {K : Set (E n)}
    (hK : IsCompact K) (c : E n) (r : ℝ) :
    funkVolume (L '' K) (L c) r = funkVolume K c r := by
  unfold funkVolume
  rw [forwardBall_linearEquiv]
  have hFBm : MeasurableSet (forwardBall K c r) :=
    (hK.image (by fun_prop)).isClosed.measurableSet
  let Lc : E n →L[ℝ] E n := L.toLinearMap.toContinuousLinearMap
  have hderiv : ∀ x ∈ forwardBall K c r, HasFDerivWithinAt (fun x => L x) Lc (forwardBall K c r) x :=
    fun x _ => Lc.hasFDerivAt.hasFDerivWithinAt
  have hinj : Set.InjOn (fun x => L x) (forwardBall K c r) := L.injective.injOn
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hFBm hderiv hinj]
  have hdet_ne : |LinearMap.det L.toLinearMap| ≠ 0 := abs_ne_zero.mpr (det_linearEquiv_ne_zero L)
  have hdet_symm : |LinearMap.det (transposeEquiv L).symm.toLinearMap| =
      |LinearMap.det L.toLinearMap|⁻¹ := by
    rw [det_symm_linearEquiv, det_transposeEquiv, abs_inv]
  have hcongr : ∀ x, |Lc.det| • (volume (polarAt (L '' K) (L x))).toReal =
      (volume (polarAt K x)).toReal := by
    intro x
    rw [polarAt_linearEquiv, Measure.addHaar_image_linearMap volume (transposeEquiv L).symm.toLinearMap]
    rw [hdet_symm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have hLc_det : Lc.det = LinearMap.det L.toLinearMap := rfl
    rw [hLc_det, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hdet_ne, one_mul]
  simp_rw [hcongr]

/-! ### Convexity, compactness, and interior of `simplex`, `centeredSimplex`, and `unitCube` -/

private lemma convex_simplex (n : ℕ) : Convex ℝ (simplex n) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hx.1 i, hy.1 i]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    nlinarith [hx.2, hy.2]

private lemma isCompact_simplex (n : ℕ) : IsCompact (simplex n) := by
  have hcl : IsClosed (simplex n) := by
    have h1 : IsClosed {x : E n | ∀ i, 0 ≤ x i} := by
      have : {x : E n | ∀ i, 0 ≤ x i} = ⋂ i : Fin n, {x : E n | (0 : ℝ) ≤ x i} := by
        ext x; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {x : E n | (∑ i, x i) ≤ 1} :=
      isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    exact h1.inter h2
  have hsub : simplex n ⊆ Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1) := by
    intro x hx i _
    refine ⟨hx.1 i, ?_⟩
    calc x i ≤ ∑ j, x j :=
          Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)
      _ ≤ 1 := hx.2
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hcl hsub

private lemma barycenter_mem_interior_simplex (n : ℕ) (hn : 0 < n) :
    barycenter n ∈ interior (simplex n) := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  let δ : ℝ := 1 / (2 * ((n : ℝ) + 1) ^ 2)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun x hx => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hδ] at hx
  have hcoord : ∀ i : Fin n, |x i - 1 / ((n : ℝ) + 1)| < δ := fun i => by
    simpa [barycenter, Real.norm_eq_abs] using hx i
  refine ⟨fun i => ?_, ?_⟩
  · have hi := (abs_lt.mp (hcoord i)).1
    have hle : δ ≤ 1 / ((n : ℝ) + 1) := by
      dsimp only [δ]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  · have hsum : ∑ i : Fin n, x i ≤ ∑ _i : Fin n, (1 / ((n : ℝ) + 1) + δ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      linarith [(abs_lt.mp (hcoord i)).2]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hbound : (n : ℝ) * (1 / ((n : ℝ) + 1) + δ) ≤ 1 := by
      dsimp only [δ]
      rw [← sub_nonneg]
      have heq : 1 - (n : ℝ) * (1 / ((n : ℝ) + 1) + 1 / (2 * ((n : ℝ) + 1) ^ 2)) =
          ((n : ℝ) + 2) / (2 * ((n : ℝ) + 1) ^ 2) := by
        field_simp
        ring
      rw [heq]
      positivity
    linarith

private lemma isCompact_centeredSimplex (n : ℕ) : IsCompact (centeredSimplex n) :=
  (isCompact_simplex n).image (continuous_id.sub continuous_const)

private lemma zero_mem_interior_centeredSimplex (n : ℕ) (hn : 0 < n) :
    (0 : E n) ∈ interior (centeredSimplex n) := by
  let e : E n ≃ₜ E n := Homeomorph.subRight (barycenter n)
  have heq : centeredSimplex n = e '' simplex n := rfl
  rw [heq, ← e.image_interior]
  exact ⟨barycenter n, barycenter_mem_interior_simplex n hn, sub_self _⟩

private lemma isCompact_unitCube (n : ℕ) : IsCompact (unitCube n) :=
  isCompact_univ_pi fun _ => isCompact_Icc

private lemma zero_mem_interior_unitCube (n : ℕ) : (0 : E n) ∈ interior (unitCube n) := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨1, by norm_num, fun x hx => ?_⟩
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (by norm_num)] at hx
  intro i _
  have hi := abs_lt.mp (by simpa [Real.norm_eq_abs] using hx i)
  exact ⟨le_of_lt hi.1, le_of_lt hi.2⟩

private lemma symm_unitCube (n : ℕ) : ∀ x : E n, x ∈ unitCube n ↔ -x ∈ unitCube n := by
  intro x
  simp only [unitCube, Set.mem_univ_pi, Set.mem_Icc, Pi.neg_apply]
  constructor <;> intro h i <;> constructor <;> linarith [(h i).1, (h i).2]

/-! ### Module 2: Rank-one matrix determinant lemma and polar-projective double integral -/

/-- Determinant of a rank-one update `id + f(·) • v` equals `1 + f v`. -/
private lemma det_id_add_smulRight {n : ℕ} (f : E n →ₗ[ℝ] ℝ) (v : E n) :
    LinearMap.det (LinearMap.id + f.smulRight v) = 1 + f v := by
  by_cases hv : v = 0
  · subst hv
    have : f.smulRight (0 : E n) = 0 := by ext x; simp
    rw [this, add_zero, map_zero, add_zero, LinearMap.det_id]
  · have hex : ∃ i0 : Fin n, v i0 ≠ 0 := by
      by_contra h
      exact hv (funext fun i => by_contra fun hi => h ⟨i, hi⟩)
    obtain ⟨i0, hi0⟩ := hex
    let std := Pi.basisFun ℝ (Fin n)
    let P_lin : E n →ₗ[ℝ] E n :=
      std.constr ℝ (fun j => if j = i0 then v else std j)
    let P_inv : E n →ₗ[ℝ] E n :=
      std.constr ℝ (fun j => if j = i0 then
          (v i0)⁻¹ • (std i0 - ∑ k ∈ Finset.univ.erase i0, v k • std k)
        else std j)
    have hP_std : ∀ j, P_lin (std j) = if j = i0 then v else std j := fun j =>
      std.constr_basis ℝ _ j
    have hPinv_std : ∀ j, P_inv (std j) =
        if j = i0 then (v i0)⁻¹ • (std i0 - ∑ k ∈ Finset.univ.erase i0, v k • std k)
        else std j := fun j => std.constr_basis ℝ _ j
    have hPinv_v : P_inv v = std i0 := by
      have hv_exp : v = v i0 • std i0 + ∑ k ∈ Finset.univ.erase i0, v k • std k := by
        ext j
        by_cases hj : j = i0
        · rw [hj]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, std, Pi.basisFun_apply,
            Pi.single_eq_same, mul_one, Finset.sum_apply]
          have hzero' : ∑ k ∈ Finset.univ.erase i0,
              v k * (Pi.single (M := fun _ : Fin n => ℝ) k (1 : ℝ) i0) = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            simp [Pi.single_eq_of_ne (Ne.symm (Finset.mem_erase.mp hk).1)]
          rw [hzero', add_zero]
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, std, Pi.basisFun_apply,
            Pi.single_eq_of_ne hj, mul_zero, zero_add, Finset.sum_apply]
          rw [Finset.sum_eq_single j]
          · simp [Pi.single_eq_same]
          · intro k _ hkj; simp [Pi.single_eq_of_ne (Ne.symm hkj)]
          · intro hj'; exact absurd (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) hj'
      conv_lhs => rw [hv_exp]
      rw [map_add, map_smul, map_sum, hPinv_std i0, if_pos rfl]
      have hsum : ∑ k ∈ Finset.univ.erase i0, P_inv (v k • std k) =
          ∑ k ∈ Finset.univ.erase i0, v k • std k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [map_smul, hPinv_std k, if_neg (Finset.mem_erase.mp hk).1]
      rw [hsum, smul_smul, mul_inv_cancel₀ hi0, one_smul, sub_add_cancel]
    have hP_comp : P_inv.comp P_lin = LinearMap.id := by
      apply std.ext
      intro j
      simp only [LinearMap.comp_apply, LinearMap.id_apply, hP_std]
      split_ifs with hj
      · rw [hj]; exact hPinv_v
      · rw [hPinv_std j, if_neg hj]
    have hP_comp2 : P_lin.comp P_inv = LinearMap.id := by
      apply std.ext
      intro j
      simp only [LinearMap.comp_apply, LinearMap.id_apply, hPinv_std]
      split_ifs with hj
      · rw [hj]
        rw [map_smul, map_sub, hP_std i0, if_pos rfl, map_sum]
        have hsum : ∑ k ∈ Finset.univ.erase i0, P_lin (v k • std k) =
            ∑ k ∈ Finset.univ.erase i0, v k • std k := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [map_smul, hP_std k, if_neg (Finset.mem_erase.mp hk).1]
        rw [hsum]
        ext m
        by_cases hm : m = i0
        · rw [hm]
          simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_apply, std,
            Pi.basisFun_apply, Pi.single_eq_same]
          have hzero : ∑ k ∈ Finset.univ.erase i0,
              v k * (Pi.single (M := fun _ : Fin n => ℝ) k (1 : ℝ) i0) = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            simp [Pi.single_eq_of_ne (Ne.symm (Finset.mem_erase.mp hk).1)]
          rw [hzero, sub_zero, inv_mul_cancel₀ hi0]
        · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_apply, std,
            Pi.basisFun_apply, Pi.single_eq_of_ne hm]
          rw [Finset.sum_eq_single m]
          · simp [Pi.single_eq_same]
          · intro k _ hkm; simp [Pi.single_eq_of_ne (Ne.symm hkm)]
          · intro hm'; exact absurd (Finset.mem_erase.mpr ⟨hm, Finset.mem_univ m⟩) hm'
      · rw [hP_std j, if_neg hj]
    let P : E n ≃ₗ[ℝ] E n := LinearEquiv.ofLinearMap P_lin P_inv hP_comp2 hP_comp
    let b : Module.Basis (Fin n) ℝ (E n) := std.map P
    have hb_apply : ∀ j, b j = if j = i0 then v else std j := fun j => by
      simp [b, P, hP_std]
    let T : E n →ₗ[ℝ] E n := LinearMap.id + f.smulRight v
    let z0 : Fin n := ⟨0, Fin.pos i0⟩
    let σ : Equiv.Perm (Fin n) := Equiv.swap z0 i0
    let b' : Module.Basis (Fin n) ℝ (E n) := b.reindex σ.symm
    have hb'_zero : b' z0 = v := by
      simp [b', σ, hb_apply]
    have hM'_apply : ∀ (i j : Fin n),
        LinearMap.toMatrix b' b' T i j =
          (if i = j then 1 else 0) + (if i = z0 then f (b' j) else 0) := by
      intro i j
      rw [LinearMap.toMatrix_apply]
      have hTj : T (b' j) = b' j + f (b' j) • b' z0 := by
        simp [T, hb'_zero]
      rw [hTj, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
        b'.repr_self, b'.repr_self, Finsupp.single_apply, Finsupp.single_apply]
      congr 1
      · by_cases hij : j = i
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      · by_cases hi : i = z0
        · subst hi; simp
        · simp [hi, Ne.symm hi]
    have hUT : (LinearMap.toMatrix b' b' T).IsUpperTriangular := by
      intro i j hij
      rw [hM'_apply]
      have hne : i ≠ j := ne_of_gt hij
      have hne0 : i ≠ z0 := by
        intro h0
        rw [h0] at hij
        exact Nat.not_lt_zero j.val (Fin.lt_def.mp hij)
      simp [hne, hne0]
    rw [← LinearMap.det_toMatrix b' T, Matrix.det_of_isUpperTriangular hUT]
    rw [Finset.prod_eq_single z0]
    · rw [hM'_apply, if_pos rfl, if_pos rfl, hb'_zero]
    · intro k _ hk
      rw [hM'_apply, if_pos rfl, if_neg hk, add_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- The projective map `y ↦ (1 - ⟨x, y⟩)⁻¹ • y` sends `polar K` bijectively onto `polarAt K x`
with Jacobian `(1 - ⟨x, y⟩)⁻¹ ^ (n + 1)`. -/
private lemma volume_polarAt_eq_integral {n : ℕ} {K : Set (E n)}
    (hint : (0 : E n) ∈ interior K) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {u : E n} (hu : u ∈ K) :
    (volume (polarAt K (t • u))).toReal =
      ∫ y in polar K, (1 - t * dot u y)⁻¹ ^ (n + 1) := by
  let x : E n := t • u
  let F : E n → E n := fun y => (1 - dot x y)⁻¹ • y
  have hden_pos : ∀ y ∈ polar K, 0 < 1 - dot x y := by
    intro y hy
    have hdyu : dot y u ≤ 1 := hy u hu
    have hdot : dot x y = t * dot y u := by rw [dot_smul_left, dot_comm]
    rw [hdot]
    nlinarith
  have himg : F '' polar K = polarAt K x := by
    ext w
    simp only [Set.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩ z hz
      have hd : 0 < 1 - dot x y := hden_pos y hy
      rw [dot_smul_left, dot_sub_right]
      have h1 : dot y z ≤ 1 := hy z hz
      have h2 : dot y x = dot x y := dot_comm y x
      rw [h2, inv_mul_le_iff₀ hd]
      linarith
    · intro hw
      have h1pw : 0 < 1 + dot x w := by
        rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
        obtain ⟨δ, hδ, hball⟩ := hint
        let ε : ℝ := δ / (2 * (‖x‖ + 1))
        have hε : 0 < ε := by positivity
        have hzK : -(ε • x) ∈ K := by
          apply hball
          rw [Metric.mem_ball, dist_zero_right, norm_neg, norm_smul, Real.norm_eq_abs,
            abs_of_pos hε]
          dsimp only [ε]
          have h1 : ‖x‖ / (‖x‖ + 1) < 1 := by
            rw [div_lt_one (by positivity)]; linarith
          have heq : δ / (2 * (‖x‖ + 1)) * ‖x‖ = (δ / 2) * (‖x‖ / (‖x‖ + 1)) := by
            field_simp [ne_of_gt (by positivity : (0 : ℝ) < ‖x‖ + 1)]
          rw [heq]
          calc (δ / 2) * (‖x‖ / (‖x‖ + 1)) < (δ / 2) * 1 := by gcongr
            _ < δ := by linarith
        have hle := hw (-(ε • x)) hzK
        have hcalc : dot w (-(ε • x) - x) = -(1 + ε) * dot x w := by
          rw [dot_sub_right, dot_neg_right, dot_smul_right, dot_comm w x]
          ring
        rw [hcalc] at hle
        have hmul : (1 + ε) * (1 + dot x w) ≥ ε := by linarith
        nlinarith
      let y : E n := (1 + dot x w)⁻¹ • w
      have hyK : y ∈ polar K := by
        intro z hz
        rw [dot_smul_left, inv_mul_le_iff₀ h1pw]
        have hle := hw z hz
        rw [dot_sub_right, dot_comm w x] at hle
        linarith
      have h1my : 1 - dot x y = (1 + dot x w)⁻¹ := by
        rw [dot_smul_right]
        field_simp [ne_of_gt h1pw]
        ring
      refine ⟨y, hyK, ?_⟩
      dsimp only [F, y]
      rw [h1my, inv_inv, smul_smul, mul_inv_cancel₀ (ne_of_gt h1pw), one_smul]
  have hinj : Set.InjOn F (polar K) := by
    intro y1 hy1 y2 hy2 hEq
    have hd1 := hden_pos y1 hy1
    have hinv : ∀ y ∈ polar K, 1 + dot x (F y) = (1 - dot x y)⁻¹ := by
      intro y hy
      have hd := hden_pos y hy
      dsimp only [F]
      rw [dot_smul_right]
      field_simp [ne_of_gt hd]
      ring
    have hdEq : (1 - dot x y1)⁻¹ = (1 - dot x y2)⁻¹ := by
      rw [← hinv y1 hy1, ← hinv y2 hy2, hEq]
    have hdenEq : 1 - dot x y1 = 1 - dot x y2 := inv_injective hdEq
    have hne : (1 - dot x y1)⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt hd1)
    dsimp only [F] at hEq
    rw [← hdenEq] at hEq
    exact smul_right_injective (E n) hne hEq
  let DF : E n → E n →L[ℝ] E n := fun y =>
    (1 - dot x y)⁻¹ •
      (ContinuousLinearMap.id ℝ (E n) +
        (((1 - dot x y)⁻¹ • dotCLM x).smulRight y))
  have hderiv : ∀ y ∈ polar K, HasFDerivWithinAt F (DF y) (polar K) y := by
    intro y hy
    have hd : 1 - dot x y ≠ 0 := ne_of_gt (hden_pos y hy)
    have h1 : HasFDerivAt (fun z : E n => 1 - dot x z) (-dotCLM x) y :=
      (dotCLM x).hasFDerivAt.const_sub 1
    have h2 : HasFDerivAt (fun z : E n => (1 - dot x z)⁻¹)
        (((1 - dot x y) ^ 2)⁻¹ • dotCLM x) y := by
      have hinv := (hasDerivAt_inv hd).comp_hasFDerivAt y h1
      have hder : -((1 - dot x y) ^ 2)⁻¹ • (-dotCLM x) =
          ((1 - dot x y) ^ 2)⁻¹ • dotCLM x := by
        ext h; simp
      rw [hder] at hinv
      exact hinv
    have h3 : HasFDerivAt F
        ((1 - dot x y)⁻¹ • ContinuousLinearMap.id ℝ (E n) +
          (((1 - dot x y) ^ 2)⁻¹ • dotCLM x).smulRight y) y :=
      h2.smul (hasFDerivAt_id y)
    have hEqDF : (1 - dot x y)⁻¹ • ContinuousLinearMap.id ℝ (E n) +
        (((1 - dot x y) ^ 2)⁻¹ • dotCLM x).smulRight y = DF y := by
      ext h i
      change (1 - dot x y)⁻¹ * h i + (((1 - dot x y) ^ 2)⁻¹ * dot x h) * y i =
        (1 - dot x y)⁻¹ * (h i + ((1 - dot x y)⁻¹ * dot x h) * y i)
      rw [← inv_pow]
      ring
    rw [hEqDF] at h3
    exact h3.hasFDerivWithinAt
  have hdet : ∀ y ∈ polar K, |(DF y).det| = (1 - dot x y)⁻¹ ^ (n + 1) := by
    intro y hy
    have hd : 0 < 1 - dot x y := hden_pos y hy
    let c : ℝ := (1 - dot x y)⁻¹
    have hdet_eq : (DF y).det =
        LinearMap.det (c • (LinearMap.id + ((c • (dotCLM x).toLinearMap).smulRight y))) := rfl
    rw [hdet_eq, LinearMap.det_smul, Module.finrank_fin_fun, det_id_add_smulRight]
    have h1 : 1 + (c • (dotCLM x).toLinearMap) y = c := by
      simp only [c, LinearMap.smul_apply, ContinuousLinearMap.coe_coe, dotCLM_apply, smul_eq_mul]
      field_simp [ne_of_gt hd]
      ring
    rw [h1, ← pow_succ, abs_of_pos (pow_pos (inv_pos.mpr hd) _)]
  have hpm : MeasurableSet (polar K) := (isClosed_polar K).measurableSet
  have hvol : volume (polarAt K x) =
      ∫⁻ y in polar K, ENNReal.ofReal ((1 - dot x y)⁻¹ ^ (n + 1)) := by
    rw [← himg, ← MeasureTheory.setLIntegral_one]
    rw [MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hpm hderiv hinj]
    refine MeasureTheory.setLIntegral_congr_fun hpm (fun y hy => ?_)
    rw [hdet y hy, mul_one]
  rw [hvol]
  have hcont : ContinuousOn (fun y : E n => (1 - dot x y)⁻¹ ^ (n + 1)) (polar K) := by
    intro y hy
    have hd : 1 - dot x y ≠ 0 := ne_of_gt (hden_pos y hy)
    have hc : ContinuousAt (fun z : E n => (1 - dot x z)⁻¹ ^ (n + 1)) y :=
      (((continuousAt_const.sub (continuous_dot_left x).continuousAt).inv₀ hd).pow (n + 1))
    exact hc.continuousWithinAt
  have hint_on : IntegrableOn (fun y : E n => (1 - dot x y)⁻¹ ^ (n + 1)) (polar K) volume :=
    hcont.integrableOn_compact (isCompact_polar hint)
  have hnn : ∀ y ∈ polar K, 0 ≤ (1 - dot x y)⁻¹ ^ (n + 1) := fun y hy =>
    pow_nonneg (inv_nonneg.mpr (le_of_lt (hden_pos y hy))) _
  rw [← MeasureTheory.integral_eq_lintegral_of_nonneg_ae
    (ae_restrict_of_forall_mem hpm hnn) hint_on.aestronglyMeasurable]
  refine setIntegral_congr_fun hpm fun y _ => ?_
  simp only [x, dot_smul_left]

/-- Proposition 2.2 of Faifman–Vernicos–Walsh (arXiv:2306.09268):
the Funk ball volume of `K` centered at `0` equals the polar-projective double integral
`t^n * ∫ u in K, ∫ y in K°, (1 - t ⟨u, y⟩)^(-(n + 1))` where `t = 1 - exp (-r)`. -/
private lemma funkVolume_eq_double_integral {n : ℕ} {K : Set (E n)}
    (hK : IsCompact K) (hint : (0 : E n) ∈ interior K) {r : ℝ} (hr : 0 < r) :
    funkVolume K 0 r =
      (1 - Real.exp (-r)) ^ n *
        ∫ u in K, ∫ y in polar K, (1 - (1 - Real.exp (-r)) * dot u y)⁻¹ ^ (n + 1) := by
  let t : ℝ := 1 - Real.exp (-r)
  have ht0 : 0 < t := by
    dsimp only [t]; linarith [Real.exp_lt_one_iff.mpr (by linarith : -r < 0)]
  have ht1 : t < 1 := by
    dsimp only [t]; linarith [Real.exp_pos (-r)]
  unfold funkVolume
  have hFB : forwardBall K 0 r = (fun u : E n => t • u) '' K := by
    ext x; simp [forwardBall, t]
  rw [hFB]
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  let S : E n →L[ℝ] E n := t • ContinuousLinearMap.id ℝ (E n)
  have hderiv : ∀ u ∈ K, HasFDerivWithinAt (fun u : E n => t • u) S K u :=
    fun u _ => S.hasFDerivAt.hasFDerivWithinAt
  have hinj : Set.InjOn (fun u : E n => t • u) K :=
    (smul_right_injective (E n) (ne_of_gt ht0)).injOn
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hKm hderiv hinj]
  have hdet : |S.det| = t ^ n := by
    have hS : S.det = LinearMap.det (t • (LinearMap.id : E n →ₗ[ℝ] E n)) := rfl
    rw [hS, LinearMap.det_smul, Module.finrank_fin_fun, LinearMap.det_id, mul_one,
      abs_of_pos (pow_pos ht0 n)]
  simp_rw [hdet, smul_eq_mul]
  rw [MeasureTheory.integral_const_mul]
  congr 1
  refine setIntegral_congr_fun hKm fun u hu => ?_
  exact volume_polarAt_eq_integral hint ht0 ht1 hu

/-! ### Module 3: Standard simplex volume and exact hypercube Funk volume -/

private lemma volume_coord_eq_zero {n : ℕ} (i : Fin n) :
    volume {x : E n | x i = 0} = 0 := by
  let S : Submodule ℝ (E n) := LinearMap.ker (LinearMap.proj i)
  have hne : S ≠ ⊤ := by
    intro htop
    have hmem : (Pi.single i (1 : ℝ) : E n) ∈ S := by
      rw [htop]; trivial
    simp [S, Pi.single_eq_same] at hmem
  have hcar : (S : Set (E n)) = {x : E n | x i = 0} := by
    ext x; simp [S]
  rw [← hcar]
  exact Measure.addHaar_submodule volume S hne

private lemma integral_one_sub_pow_zero_one (n : ℕ) :
    ∫ a in (0 : ℝ)..1, (1 - a) ^ n = 1 / ((n : ℝ) + 1) := by
  let F : ℝ → ℝ := fun a => -(1 - a) ^ (n + 1) / ((n : ℝ) + 1)
  have hderiv : ∀ a ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((1 - a) ^ n) a := by
    intro a _
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) a :=
      (hasDerivAt_id a).const_sub 1
    have h2 : HasDerivAt (fun x : ℝ => (1 - x) ^ (n + 1))
        (((n + 1 : ℕ) : ℝ) * (1 - a) ^ n * (-1)) a :=
      h1.pow (n + 1)
    have h3 : HasDerivAt F (-(((n + 1 : ℕ) : ℝ) * (1 - a) ^ n * (-1)) / ((n : ℝ) + 1)) a :=
      (h2.neg).div_const ((n : ℝ) + 1)
    convert h3 using 1
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp [hne]
  have hint : IntervalIntegrable (fun a : ℝ => (1 - a) ^ n) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, sub_self, zero_pow (Nat.succ_ne_zero n), zero_div, sub_zero, one_pow, neg_zero]
  ring

private lemma volume_simplex (n : ℕ) :
    volume (simplex n) = ENNReal.ofReal (1 / (n.factorial : ℝ)) := by
  induction n with
  | zero =>
    have h : simplex 0 = Set.univ := by
      ext x; simp [simplex]
    rw [h]
    simp [volume_pi]
  | succ n ih =>
    let e : E (n + 1) ≃ᵐ ℝ × E n :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hS : MeasurableSet (e '' simplex (n + 1)) := by
      have hm : MeasurableSet (simplex (n + 1)) := (isCompact_simplex (n + 1)).isClosed.measurableSet
      exact e.measurableEmbedding.measurableSet_image.mpr hm
    have hvol : volume (simplex (n + 1)) = (volume.prod volume) (e '' simplex (n + 1)) := by
      rw [← hmp.measure_preimage hS.nullMeasurableSet, Set.preimage_image_eq _ e.injective]
    rw [hvol, Measure.prod_apply hS]
    have hslice : ∀ a : ℝ, Prod.mk a ⁻¹' (e '' simplex (n + 1)) =
        if 0 ≤ a ∧ a ≤ 1 then {v : E n | (∀ i, 0 ≤ v i) ∧ ∑ i, v i ≤ 1 - a} else ∅ := by
      intro a
      ext v
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨x, hx, hxe⟩
        have hx0 : x 0 = a := by
          have := congrArg Prod.fst hxe
          simpa [e] using this
        have hxs : (fun i : Fin n => x i.succ) = v := by
          have := congrArg Prod.snd hxe
          exact this
        have ha0 : 0 ≤ a := hx0 ▸ hx.1 0
        have hsum : a + ∑ i : Fin n, v i ≤ 1 := by
          have hs := hx.2
          rw [Fin.sum_univ_succ, hx0] at hs
          simpa [hxs] using hs
        have hv0 : ∀ i : Fin n, 0 ≤ v i := fun i => by
          rw [← hxs]; exact hx.1 i.succ
        have ha1 : a ≤ 1 := by
          have hvn : 0 ≤ ∑ i : Fin n, v i := Finset.sum_nonneg fun i _ => hv0 i
          linarith
        rw [if_pos ⟨ha0, ha1⟩]
        exact ⟨hv0, by linarith⟩
      · intro hv
        split_ifs at hv with ha
        · refine ⟨Fin.cons a v, ?_, ?_⟩
          · refine ⟨Fin.cases ha.1 hv.1, ?_⟩
            rw [Fin.sum_univ_succ, Fin.cons_zero]
            simp only [Fin.cons_succ]
            linarith [hv.2]
          · ext <;> simp [e]
        · exact absurd hv (Set.notMem_empty v)
    have hslice_oo : ∀ a ∈ Set.Ioo (0 : ℝ) 1,
        Prod.mk a ⁻¹' (e '' simplex (n + 1)) = (1 - a) • simplex n := by
      intro a ha
      rw [hslice a, if_pos ⟨le_of_lt ha.1, le_of_lt ha.2⟩]
      have hpos : 0 < 1 - a := by linarith [ha.2]
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_smul_set]
      constructor
      · intro hv
        refine ⟨(1 - a)⁻¹ • v, ?_, ?_⟩
        · refine ⟨fun i => mul_nonneg (inv_nonneg.mpr (le_of_lt hpos)) (hv.1 i), ?_⟩
          simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
          rw [inv_mul_le_iff₀ hpos, mul_one]
          exact hv.2
        · rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hpos), one_smul]
      · rintro ⟨w, hw, rfl⟩
        refine ⟨fun i => mul_nonneg (le_of_lt hpos) (hw.1 i), ?_⟩
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        calc (1 - a) * ∑ i, w i ≤ (1 - a) * 1 := by gcongr; exact hw.2
          _ = 1 - a := mul_one _
    have hae : ∀ᵐ a : ℝ ∂volume,
        volume (Prod.mk a ⁻¹' (e '' simplex (n + 1))) =
          Set.indicator (Set.Ioo (0 : ℝ) 1)
            (fun a => ENNReal.ofReal ((1 - a) ^ n) * volume (simplex n)) a := by
      have hnull : volume ({(0 : ℝ), 1} : Set ℝ) = 0 :=
        (Set.toFinite ({(0 : ℝ), 1} : Set ℝ)).measure_zero volume
      filter_upwards [compl_mem_ae_iff.mpr hnull] with a ha
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ha
      by_cases hoo : a ∈ Set.Ioo (0 : ℝ) 1
      · rw [Set.indicator_of_mem hoo, hslice_oo a hoo, Measure.addHaar_smul]
        rw [Module.finrank_fin_fun, abs_of_nonneg (pow_nonneg (by linarith [hoo.2] : 0 ≤ 1 - a) n)]
      · rw [Set.indicator_of_notMem hoo, hslice a]
        have hnot : ¬(0 ≤ a ∧ a ≤ 1) := by
          intro hle
          exact hoo ⟨lt_of_le_of_ne hle.1 (Ne.symm ha.1), lt_of_le_of_ne hle.2 ha.2⟩
        rw [if_neg hnot, measure_empty]
    rw [lintegral_congr_ae hae, lintegral_indicator measurableSet_Ioo,
      lintegral_mul_const _ (by fun_prop), ih]
    have hlint : ∫⁻ a in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - a) ^ n) =
        ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
      have hnn : ∀ a ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ (1 - a) ^ n := fun a ha =>
        pow_nonneg (by linarith [ha.2]) n
      have hcont : Continuous (fun a : ℝ => (1 - a) ^ n) :=
        (continuous_const.sub continuous_id).pow n
      have hint_on : IntegrableOn (fun a : ℝ => (1 - a) ^ n) (Set.Ioo (0 : ℝ) 1) volume :=
        (hcont.continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hint_on (ae_restrict_of_forall_mem measurableSet_Ioo hnn)]
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      rw [integral_one_sub_pow_zero_one]
    rw [hlint, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    have hne1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hne2 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hne1, hne2]

private lemma volume_openSimplex (n : ℕ) :
    volume (openSimplex n) = ENNReal.ofReal (1 / (n.factorial : ℝ)) := by
  have hsub : openSimplex n ⊆ simplex n := fun x hx => ⟨fun i => le_of_lt (hx.1 i), hx.2⟩
  have hdiff : simplex n \ openSimplex n ⊆ ⋃ i : Fin n, {x : E n | x i = 0} := by
    intro x hx
    have hnot : ¬(∀ i, 0 < x i) := fun h => hx.2 ⟨h, hx.1.2⟩
    have hex : ∃ i, ¬(0 < x i) := by
      by_contra hall
      exact hnot fun i => by_contra fun hi => hall ⟨i, hi⟩
    obtain ⟨i, hi⟩ := hex
    exact Set.mem_iUnion.mpr ⟨i, le_antisymm (not_lt.mp hi) (hx.1.1 i)⟩
  have hnull : volume (simplex n \ openSimplex n) = 0 :=
    measure_mono_null hdiff (measure_iUnion_null fun i => volume_coord_eq_zero i)
  have heq : volume (openSimplex n) = volume (simplex n) := by
    have h1 := measure_mono hsub (μ := volume)
    have h2 : volume (simplex n) ≤ volume (openSimplex n) + volume (simplex n \ openSimplex n) := by
      calc volume (simplex n) ≤ volume (openSimplex n ∪ (simplex n \ openSimplex n)) :=
            measure_mono (fun x hx => by by_cases h : x ∈ openSimplex n <;> simp [hx, h])
        _ ≤ volume (openSimplex n) + volume (simplex n \ openSimplex n) := measure_union_le _ _
    rw [hnull, add_zero] at h2
    exact le_antisymm h1 h2
  rw [heq, volume_simplex]

/-- Exact 1D logarithmic integral used both for the unit hypercube in all dimensions
and for the complete resolution of dimension `n = 1`. -/
private lemma integral_one_div_sub_add {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht0 : 0 < t) (ht1 : t < 1) :
    ∫ u in Set.Icc (-t * a) (t * b), ((b - u)⁻¹ + (a + u)⁻¹) =
      Real.log (((a + t * b) * (b + t * a)) / (a * b * (1 - t) ^ 2)) := by
  have hle : -t * a ≤ t * b := by nlinarith
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  let F : ℝ → ℝ := fun u => Real.log (a + u) - Real.log (b - u)
  have hderiv : ∀ u ∈ Set.uIcc (-t * a) (t * b), HasDerivAt F ((b - u)⁻¹ + (a + u)⁻¹) u := by
    intro u hu
    rw [Set.uIcc_of_le hle] at hu
    have hpos1 : 0 < a + u := by nlinarith [hu.1]
    have hpos2 : 0 < b - u := by nlinarith [hu.2]
    have hd1 : HasDerivAt (fun x => Real.log (a + x)) ((a + u)⁻¹) u := by
      have := ((hasDerivAt_id u).const_add a).log (ne_of_gt hpos1)
      simpa [div_eq_mul_inv] using this
    have hd2 : HasDerivAt (fun x => Real.log (b - x)) (-(b - u)⁻¹) u := by
      have := ((hasDerivAt_id u).const_sub b).log (ne_of_gt hpos2)
      simpa [div_eq_mul_inv] using this
    have hsub : HasDerivAt F ((a + u)⁻¹ - -(b - u)⁻¹) u := hd1.sub hd2
    have hval : (a + u)⁻¹ - -(b - u)⁻¹ = (b - u)⁻¹ + (a + u)⁻¹ := by ring
    rwa [hval] at hsub
  have hint : IntervalIntegrable (fun u : ℝ => (b - u)⁻¹ + (a + u)⁻¹) volume (-t * a) (t * b) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hle]
    intro u hu
    have hpos1 : a + u ≠ 0 := ne_of_gt (by nlinarith [hu.1])
    have hpos2 : b - u ≠ 0 := ne_of_gt (by nlinarith [hu.2])
    exact (((continuousAt_const.sub continuousAt_id).inv₀ hpos2).add
      ((continuousAt_const.add continuousAt_id).inv₀ hpos1)).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  have h1 : 0 < a + t * b := by nlinarith
  have h2 : 0 < b + t * a := by nlinarith
  have h3 : 0 < b * (1 - t) := by nlinarith
  have h4 : 0 < a * (1 - t) := by nlinarith
  have hbsub : b - t * b = b * (1 - t) := by ring
  have hasub : a + (-t * a) = a * (1 - t) := by ring
  have hbadd : b - (-t * a) = b + t * a := by ring
  rw [hbsub, hasub, hbadd]
  have hnum : 0 < (a + t * b) * (b + t * a) := mul_pos h1 h2
  have hden : a * b * (1 - t) ^ 2 = (b * (1 - t)) * (a * (1 - t)) := by ring
  have hR : Real.log (((a + t * b) * (b + t * a)) / (a * b * (1 - t) ^ 2)) =
      (Real.log (a + t * b) + Real.log (b + t * a)) -
        (Real.log (b * (1 - t)) + Real.log (a * (1 - t))) := by
    rw [hden, Real.log_div (ne_of_gt hnum) (ne_of_gt (mul_pos h3 h4)),
      Real.log_mul (ne_of_gt h1) (ne_of_gt h2),
      Real.log_mul (ne_of_gt h3) (ne_of_gt h4)]
  rw [hR]
  ring

private lemma setIntegral_pi_prod_eq_pow {n : ℕ} {a b : ℝ} (_hab : a ≤ b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) :
    ∫ x in Set.pi Set.univ (fun _ : Fin n => Set.Icc a b), ∏ i : Fin n, g (x i) =
      (∫ u in Set.Icc a b, g u) ^ n := by
  induction n with
  | zero =>
    have hpi : Set.pi Set.univ (fun _ : Fin 0 => Set.Icc a b) = Set.univ := by
      ext x; simp
    rw [hpi, pow_zero]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real]
    have hv : (volume (Set.univ : Set (Fin 0 → ℝ))) = 1 := by simp [volume_pi]
    rw [hv]
    simp
  | succ n ih =>
    let e : E (n + 1) ≃ᵐ ℝ × E n :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    let boxN : Set (E n) := Set.pi Set.univ (fun _ : Fin n => Set.Icc a b)
    let boxS : Set (E (n + 1)) := Set.pi Set.univ (fun _ : Fin (n + 1) => Set.Icc a b)
    have hpre : e ⁻¹' (Set.Icc a b ×ˢ boxN) = boxS := by
      ext x
      simp only [Set.mem_preimage, Set.mem_prod, boxN, boxS, Set.mem_univ_pi]
      constructor
      · rintro ⟨h0, hs⟩ i
        refine Fin.cases h0 (fun j => hs j) i
      · intro h
        exact ⟨h 0, fun j => h j.succ⟩
    have hfn : ∀ x : E (n + 1), (∏ i : Fin (n + 1), g (x i)) =
        (fun p : ℝ × E n => g p.1 * ∏ i : Fin n, g (p.2 i)) (e x) := fun x => by
      rw [Fin.prod_univ_succ]; rfl
    simp_rw [hfn]
    change ∫ x in boxS, (fun p : ℝ × E n => g p.1 * ∏ i : Fin n, g (p.2 i)) (e x) = _
    rw [← hpre, hmp.setIntegral_preimage_emb e.measurableEmbedding
      (fun p : ℝ × E n => g p.1 * ∏ i : Fin n, g (p.2 i)) (Set.Icc a b ×ˢ boxN)]
    have hint_prod : IntegrableOn (fun p : ℝ × E n => g p.1 * ∏ i : Fin n, g (p.2 i))
        (Set.Icc a b ×ˢ boxN) (volume.prod volume) := by
      have hcont : ContinuousOn (fun p : ℝ × E n => g p.1 * ∏ i : Fin n, g (p.2 i))
          (Set.Icc a b ×ˢ boxN) := by
        refine (hg.comp continuousOn_fst (fun p hp => hp.1)).mul ?_
        refine continuousOn_finsetProd _ fun i _ => ?_
        exact hg.comp ((continuous_apply i).comp continuous_snd).continuousOn
          (fun p hp => hp.2 i (Set.mem_univ i))
      exact hcont.integrableOn_compact (isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc))
    rw [MeasureTheory.setIntegral_prod _ hint_prod]
    simp_rw [MeasureTheory.integral_const_mul]
    rw [MeasureTheory.integral_mul_const, ih, pow_succ']

private lemma volume_polarAt_unitCube {n : ℕ} {x : E n}
    (hx : ∀ i : Fin n, -1 < x i ∧ x i < 1) :
    (volume (polarAt (unitCube n) x)).toReal =
      (1 / (n.factorial : ℝ)) * ∏ i : Fin n, ((1 - x i)⁻¹ + (1 + x i)⁻¹) := by
  have hchar : ∀ y : E n, y ∈ polarAt (unitCube n) x ↔
      (∑ i : Fin n, if 0 ≤ y i then y i * (1 - x i) else (-y i) * (1 + x i)) ≤ 1 := by
    intro y
    constructor
    · intro hy
      let z : E n := fun i => if 0 ≤ y i then 1 else -1
      have hz : z ∈ unitCube n := fun i _ => by
        dsimp only [z]; split_ifs <;> norm_num
      have hle := hy z hz
      have hEq : dot y (z - x) =
          ∑ i : Fin n, if 0 ≤ y i then y i * (1 - x i) else (-y i) * (1 + x i) := by
        unfold dot
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [z, Pi.sub_apply]
        split_ifs <;> ring
      rwa [← hEq]
    · intro hsum z hz
      unfold dot
      refine le_trans (Finset.sum_le_sum fun i _ => ?_) hsum
      have hzi := hz i (Set.mem_univ i)
      dsimp only [Pi.sub_apply]
      split_ifs with hyi
      · nlinarith [hzi.2]
      · nlinarith [hzi.1]
  let d : (Fin n → Bool) → Fin n → ℝ := fun s i =>
    if s i then (1 - x i)⁻¹ else -(1 + x i)⁻¹
  have hd_ne : ∀ s i, d s i ≠ 0 := fun s i => by
    dsimp only [d]
    split_ifs
    · exact inv_ne_zero (by linarith [(hx i).2])
    · exact neg_ne_zero.mpr (inv_ne_zero (by linarith [(hx i).1]))
  let D : (Fin n → Bool) → E n ≃ₗ[ℝ] E n := fun s =>
    LinearEquiv.piCongrRight fun i =>
      LinearEquiv.smulOfNeZero ℝ ℝ (d s i) (hd_ne s i)
  let O : (Fin n → Bool) → Set (E n) := fun s => D s '' openSimplex n
  have hO_eq : ∀ s : Fin n → Bool, O s =
      {y : E n | (∀ i, if s i then 0 < y i else y i < 0) ∧ y ∈ polarAt (unitCube n) x} := by
    intro s
    ext y
    simp only [O, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hsign : ∀ i, if s i then 0 < D s u i else D s u i < 0 := fun i => by
        simp only [D, LinearEquiv.piCongrRight_apply, LinearEquiv.smulOfNeZero_apply,
          smul_eq_mul, d]
        split_ifs
        · exact mul_pos (inv_pos.mpr (by linarith [(hx i).2])) (hu.1 i)
        · have : 0 < (1 + x i)⁻¹ * u i :=
            mul_pos (inv_pos.mpr (by linarith [(hx i).1])) (hu.1 i)
          linarith
      refine ⟨hsign, (hchar _).mpr ?_⟩
      have hterm : ∀ i : Fin n,
          (if 0 ≤ D s u i then D s u i * (1 - x i) else (-D s u i) * (1 + x i)) = u i := by
        intro i
        have hsi := hsign i
        simp only [D, LinearEquiv.piCongrRight_apply, LinearEquiv.smulOfNeZero_apply,
          smul_eq_mul, d] at hsi ⊢
        cases hsb : s i <;> simp only [hsb, Bool.false_eq_true, ↓reduceIte] at hsi ⊢
        · rw [if_neg (not_le.mpr hsi)]
          have hne : 1 + x i ≠ 0 := by linarith [(hx i).1]
          field_simp [hne]
        · rw [if_pos (le_of_lt hsi)]
          have hne : 1 - x i ≠ 0 := by linarith [(hx i).2]
          field_simp [hne]
      simp_rw [hterm]
      exact hu.2
    · rintro ⟨hsign, hy⟩
      let u : E n := (D s).symm y
      have hu_apply : ∀ i, u i = (d s i)⁻¹ * y i := fun i => by
        have h1 : D s u i = y i := congrFun ((D s).apply_symm_apply y) i
        simp only [D, LinearEquiv.piCongrRight_apply, LinearEquiv.smulOfNeZero_apply,
          smul_eq_mul] at h1
        calc u i = (d s i)⁻¹ * (d s i * u i) := by
              rw [← mul_assoc, inv_mul_cancel₀ (hd_ne s i), one_mul]
          _ = (d s i)⁻¹ * y i := by rw [h1]
      refine ⟨u, ⟨fun i => ?_, ?_⟩, (D s).apply_symm_apply y⟩
      · rw [hu_apply]
        have hsi := hsign i
        dsimp only [d]
        cases hsb : s i <;> simp only [hsb, Bool.false_eq_true, ↓reduceIte] at hsi ⊢
        · rw [inv_neg, inv_inv]
          have : 0 < (1 + x i) * (-y i) := mul_pos (by linarith [(hx i).1]) (by linarith)
          linarith
        · rw [inv_inv]
          exact mul_pos (by linarith [(hx i).2]) hsi
      · have hle := (hchar y).mp hy
        have hterm : ∀ i, u i =
            if 0 ≤ y i then y i * (1 - x i) else (-y i) * (1 + x i) := by
          intro i
          rw [hu_apply]
          have hsi := hsign i
          dsimp only [d]
          cases hsb : s i <;> simp only [hsb, Bool.false_eq_true, ↓reduceIte] at hsi ⊢
          · rw [if_neg (not_le.mpr hsi), inv_neg, inv_inv]; ring
          · rw [if_pos (le_of_lt hsi), inv_inv]; ring
        simp_rw [hterm]
        exact hle
  have hO_meas : ∀ s, MeasurableSet (O s) := fun s => by
    have hm : MeasurableSet (openSimplex n) := by
      have h1 : MeasurableSet {u : E n | ∀ i, 0 < u i} := by
        have : {u : E n | ∀ i, 0 < u i} = ⋂ i : Fin n, {u : E n | (0 : ℝ) < u i} := by ext u; simp
        rw [this]
        exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
      have h2 : MeasurableSet {u : E n | (∑ i, u i) ≤ 1} :=
        measurableSet_le (Finset.measurable_sum _ fun i _ => measurable_pi_apply i) measurable_const
      exact h1.inter h2
    exact (D s).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr hm
  have hO_disj : Pairwise (fun s1 s2 => Disjoint (O s1) (O s2)) := by
    intro s1 s2 hne
    rw [Set.disjoint_left]
    intro y hy1 hy2
    rw [hO_eq] at hy1 hy2
    have hex : ∃ i, s1 i ≠ s2 i := by
      by_contra h
      exact hne (funext fun i => by_contra fun hi => h ⟨i, hi⟩)
    obtain ⟨i, hi⟩ := hex
    have h1 := hy1.1 i
    have h2 := hy2.1 i
    cases hb1 : s1 i <;> cases hb2 : s2 i <;> simp_all <;> linarith
  have hU_sub : (⋃ s : Fin n → Bool, O s) ⊆ polarAt (unitCube n) x := by
    intro y hy
    obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hy
    rw [hO_eq] at hs
    exact hs.2
  have hdiff_sub : polarAt (unitCube n) x \ (⋃ s : Fin n → Bool, O s) ⊆
      ⋃ i : Fin n, {y : E n | y i = 0} := by
    intro y hy
    by_contra hnz
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hnz
    let s : Fin n → Bool := fun i => decide (0 < y i)
    have hyO : y ∈ O s := by
      rw [hO_eq]
      refine ⟨fun i => ?_, hy.1⟩
      dsimp only [s]
      by_cases hpos : 0 < y i
      · simp [hpos]
      · simp [hpos]
        exact lt_of_le_of_ne (not_lt.mp hpos) (hnz i)
    exact hy.2 (Set.mem_iUnion.mpr ⟨s, hyO⟩)
  have hvol_eq : volume (polarAt (unitCube n) x) = ∑ s : Fin n → Bool, volume (O s) := by
    have hnull : volume (polarAt (unitCube n) x \ (⋃ s, O s)) = 0 :=
      measure_mono_null hdiff_sub (measure_iUnion_null fun i => volume_coord_eq_zero i)
    have hU : volume (polarAt (unitCube n) x) = volume (⋃ s, O s) := by
      have h1 := measure_mono hU_sub (μ := volume)
      have h2 : volume (polarAt (unitCube n) x) ≤
          volume (⋃ s, O s) + volume (polarAt (unitCube n) x \ (⋃ s, O s)) := by
        calc volume (polarAt (unitCube n) x) ≤
              volume ((⋃ s, O s) ∪ (polarAt (unitCube n) x \ (⋃ s, O s))) :=
            measure_mono (fun y hy => by by_cases h : y ∈ ⋃ s, O s <;> simp [hy, h])
          _ ≤ _ := measure_union_le _ _
      rw [hnull, add_zero] at h2
      exact le_antisymm h2 h1
    rw [hU, measure_iUnion hO_disj hO_meas, tsum_fintype]
  have hdet_D : ∀ s : Fin n → Bool,
      |LinearMap.det (D s).toLinearMap| =
        ∏ i : Fin n, (if s i then (1 - x i)⁻¹ else (1 + x i)⁻¹) := by
    intro s
    have hmat : LinearMap.toMatrix' (D s).toLinearMap = Matrix.diagonal (d s) := by
      ext i j
      simp only [LinearMap.toMatrix'_apply, Matrix.diagonal_apply, D]
      split_ifs with hij
      · subst hij; simp
      · simp [Ne.symm hij]
    rw [← LinearMap.det_toMatrix', hmat, Matrix.det_diagonal, Finset.abs_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp only [d]
    split_ifs
    · exact abs_of_pos (inv_pos.mpr (by linarith [(hx i).2]))
    · rw [abs_neg, abs_of_pos (inv_pos.mpr (by linarith [(hx i).1]))]
  have hO_vol : ∀ s : Fin n → Bool,
      volume (O s) = ENNReal.ofReal ((1 / (n.factorial : ℝ)) *
        ∏ i : Fin n, (if s i then (1 - x i)⁻¹ else (1 + x i)⁻¹)) := by
    intro s
    have hOs : O s = (D s).toLinearMap '' openSimplex n := rfl
    rw [hOs, Measure.addHaar_image_linearMap volume (D s).toLinearMap, hdet_D s, volume_openSimplex,
      ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => by
        split_ifs <;> exact inv_nonneg.mpr (by linarith [(hx i).1, (hx i).2])),
      mul_comm]
  rw [hvol_eq]
  simp_rw [hO_vol]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => mul_nonneg (by positivity)
    (Finset.prod_nonneg fun i _ => by
      split_ifs <;> exact inv_nonneg.mpr (by linarith [(hx i).1, (hx i).2])))]
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun s _ => mul_nonneg (by positivity)
    (Finset.prod_nonneg fun i _ => by
      split_ifs <;> exact inv_nonneg.mpr (by linarith [(hx i).1, (hx i).2])))]
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.prod_add]
  refine Finset.sum_bij (fun (s : Fin n → Bool) _ => Finset.univ.filter (fun i => s i = true))
    (fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _))
    (fun s1 _ s2 _ hEq => by
      funext i
      have hi : i ∈ Finset.univ.filter (fun j => s1 j = true) ↔
          i ∈ Finset.univ.filter (fun j => s2 j = true) := by rw [hEq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      cases hb1 : s1 i <;> cases hb2 : s2 i <;> simp_all)
    (fun T _ => ⟨fun i => decide (i ∈ T), Finset.mem_univ _, by
      ext i; simp⟩)
    (fun s _ => ?_)
  have hsplit := (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => s i = true)
    (fun i => if s i then (1 - x i)⁻¹ else (1 + x i)⁻¹)).symm
  rw [hsplit]
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    simp [(Finset.mem_filter.mp hi).2]
  · have hsdiff : Finset.univ \ Finset.univ.filter (fun i => s i = true) =
        Finset.univ.filter (fun i => ¬s i = true) := by
      ext i; simp
    rw [hsdiff]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hns : s i = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2
    simp [hns]

/-- Exact Funk ball volume of the unit hypercube `[-1, 1]^n` in every dimension `n : ℕ`. -/
private lemma funkVolume_unitCube (n : ℕ) {r : ℝ} (hr : 0 < r) :
    funkVolume (unitCube n) 0 r =
      (2 : ℝ) ^ n / (n.factorial : ℝ) * (Real.log (2 * Real.exp r - 1)) ^ n := by
  let t : ℝ := 1 - Real.exp (-r)
  have ht0 : 0 < t := by
    dsimp only [t]; linarith [Real.exp_lt_one_iff.mpr (by linarith : -r < 0)]
  have ht1 : t < 1 := by
    dsimp only [t]; linarith [Real.exp_pos (-r)]
  unfold funkVolume
  have hFB : forwardBall (unitCube n) 0 r = Set.pi Set.univ (fun _ : Fin n => Set.Icc (-t) t) := by
    ext x
    simp only [forwardBall, unitCube, Set.mem_image, Set.mem_univ_pi, Set.mem_Icc, sub_zero, zero_add]
    constructor
    · rintro ⟨y, hy, rfl⟩ i
      simp only [Pi.smul_apply, smul_eq_mul]
      exact ⟨by nlinarith [(hy i).1], by nlinarith [(hy i).2]⟩
    · intro hx
      refine ⟨t⁻¹ • x, fun i => ?_, ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul]
        exact ⟨by rw [← mul_le_mul_iff_right₀ ht0]; nlinarith [(hx i).1, mul_inv_cancel₀ (ne_of_gt ht0)],
               by rw [← mul_le_mul_iff_right₀ ht0]; nlinarith [(hx i).2, mul_inv_cancel₀ (ne_of_gt ht0)]⟩
      · rw [smul_smul, mul_inv_cancel₀ (ne_of_gt ht0), one_smul]
  rw [hFB]
  have hbox_meas : MeasurableSet (Set.pi Set.univ (fun _ : Fin n => Set.Icc (-t) t)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hcongr : ∀ x ∈ Set.pi Set.univ (fun _ : Fin n => Set.Icc (-t) t),
      (volume (polarAt (unitCube n) x)).toReal =
        (1 / (n.factorial : ℝ)) * ∏ i : Fin n, ((1 - x i)⁻¹ + (1 + x i)⁻¹) := fun x hx =>
    volume_polarAt_unitCube fun i =>
      ⟨by linarith [(hx i (Set.mem_univ i)).1], by linarith [(hx i (Set.mem_univ i)).2]⟩
  rw [setIntegral_congr_fun hbox_meas hcongr, MeasureTheory.integral_const_mul]
  have hcont : ContinuousOn (fun u : ℝ => (1 - u)⁻¹ + (1 + u)⁻¹) (Set.Icc (-t) t) := by
    intro u hu
    have h1 : 1 - u ≠ 0 := by linarith [hu.2]
    have h2 : 1 + u ≠ 0 := by linarith [hu.1]
    exact (((continuousAt_const.sub continuousAt_id).inv₀ h1).add
      ((continuousAt_const.add continuousAt_id).inv₀ h2)).continuousWithinAt
  rw [setIntegral_pi_prod_eq_pow (by linarith) hcont]
  have h1d := integral_one_div_sub_add (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) ht0 ht1
  simp only [mul_one] at h1d
  rw [h1d]
  have hratio : (1 + t) * (1 + t) / (1 * (1 - t) ^ 2) = (2 * Real.exp r - 1) ^ 2 := by
    dsimp only [t]
    have h1 : 1 - (1 - Real.exp (-r)) = Real.exp (-r) := by ring
    rw [h1, Real.exp_neg]
    have hexp : Real.exp r ≠ 0 := ne_of_gt (Real.exp_pos r)
    field_simp [hexp]
    ring
  rw [hratio, Real.log_pow]
  push_cast
  rw [mul_pow]
  ring

/-! ### Module 4: Complete resolution of dimension `n = 1` -/

private lemma compact_convex_eq_Icc_real {S : Set ℝ} (hconv : Convex ℝ S) (hcomp : IsCompact S)
    (hne : S.Nonempty) : S = Set.Icc (sInf S) (sSup S) := by
  have hbddB : BddBelow S := hcomp.bddBelow
  have hbddA : BddAbove S := hcomp.bddAbove
  have hmin : sInf S ∈ S := hcomp.isClosed.csInf_mem hne hbddB
  have hmax : sSup S ∈ S := hcomp.isClosed.csSup_mem hne hbddA
  ext u
  constructor
  · intro hu
    exact ⟨csInf_le hbddB hu, le_csSup hbddA hu⟩
  · intro hu
    exact hconv.ordConnected.out hmin hmax hu

private lemma main_dim_one (K : Set (E 1)) (hconv : Convex ℝ K) (hcomp : IsCompact K)
    (hint : (0 : E 1) ∈ interior K) (r : ℝ) (hr : 0 < r) :
    funkVolume (simplex 1) (barycenter 1) r ≤ funkVolume K 0 r ∧
    ((∀ x : E 1, x ∈ K ↔ -x ∈ K) →
      (2 : ℝ) ^ 1 / ((1 : ℕ).factorial : ℝ) * (Real.log (2 * Real.exp r - 1)) ^ 1 ≤
        funkVolume K 0 r) := by
  let t : ℝ := 1 - Real.exp (-r)
  have ht0 : 0 < t := by
    dsimp only [t]; linarith [Real.exp_lt_one_iff.mpr (by linarith : -r < 0)]
  have ht1 : t < 1 := by
    dsimp only [t]; linarith [Real.exp_pos (-r)]
  let e : E 1 ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp : MeasurePreserving e volume volume :=
    MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  let S : Set ℝ := (fun x : E 1 => x 0) '' K
  have hS_conv : Convex ℝ S := hconv.linear_image (LinearMap.proj (0 : Fin 1))
  have hS_comp : IsCompact S := hcomp.image (continuous_apply 0)
  have h0K : (0 : E 1) ∈ K := interior_subset hint
  have hS_ne : S.Nonempty := ⟨0, 0, h0K, rfl⟩
  have hS_eq : S = Set.Icc (sInf S) (sSup S) := compact_convex_eq_Icc_real hS_conv hS_comp hS_ne
  let a : ℝ := -sInf S
  let b : ℝ := sSup S
  have ha : 0 < a := by
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
    obtain ⟨δ, hδ, hball⟩ := hint
    have hmem : (fun _ : Fin 1 => -(δ / 2)) ∈ K := by
      apply hball
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hδ]
      intro i
      rw [Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
      linarith
    have hle : sInf S ≤ -(δ / 2) := csInf_le hS_comp.bddBelow ⟨_, hmem, rfl⟩
    dsimp only [a]; linarith
  have hb : 0 < b := by
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
    obtain ⟨δ, hδ, hball⟩ := hint
    have hmem : (fun _ : Fin 1 => δ / 2) ∈ K := by
      apply hball
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hδ]
      intro i
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    have hle : δ / 2 ≤ sSup S := le_csSup hS_comp.bddAbove ⟨_, hmem, rfl⟩
    dsimp only [b]; linarith
  have hK_eq : K = {x : E 1 | -a ≤ x 0 ∧ x 0 ≤ b} := by
    ext x
    constructor
    · intro hx
      have hmem : x 0 ∈ S := ⟨x, hx, rfl⟩
      rw [hS_eq] at hmem
      exact ⟨by change -(-sInf S) ≤ x 0; linarith [hmem.1], hmem.2⟩
    · intro hx
      have hmem : x 0 ∈ S := by
        rw [hS_eq]
        have haeq : -a = sInf S := by simp [a]
        exact ⟨by linarith [hx.1], hx.2⟩
      obtain ⟨y, hy, hy0⟩ := hmem
      have hxy : y = x := by
        ext i; rw [Subsingleton.elim i 0]; exact hy0
      rwa [← hxy]
  have hvol_K : funkVolume K 0 r =
      Real.log (((a + t * b) * (b + t * a)) / (a * b * (1 - t) ^ 2)) := by
    unfold funkVolume
    have hFB : forwardBall K 0 r = e ⁻¹' Set.Icc (-t * a) (t * b) := by
      ext x
      simp only [forwardBall, Set.mem_image, Set.mem_preimage, Set.mem_Icc, sub_zero, zero_add]
      have he0 : e x = x 0 := rfl
      rw [he0, hK_eq]
      constructor
      · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
        simp only [Pi.smul_apply, smul_eq_mul]
        exact ⟨by nlinarith, by nlinarith⟩
      · intro hx
        refine ⟨t⁻¹ • x, ⟨?_, ?_⟩, by rw [smul_smul, mul_inv_cancel₀ (ne_of_gt ht0), one_smul]⟩
        · simp only [Pi.smul_apply, smul_eq_mul]
          rw [← mul_le_mul_iff_right₀ ht0]
          have : t⁻¹ * x 0 * t = x 0 := by field_simp [ne_of_gt ht0]
          linarith [hx.1]
        · simp only [Pi.smul_apply, smul_eq_mul]
          rw [← mul_le_mul_iff_right₀ ht0]
          have : t⁻¹ * x 0 * t = x 0 := by field_simp [ne_of_gt ht0]
          linarith [hx.2]
    have hpolar : ∀ x : E 1, x 0 ∈ Set.Icc (-t * a) (t * b) →
        (volume (polarAt K x)).toReal = (b - x 0)⁻¹ + (a + x 0)⁻¹ := by
      intro x hx
      have hpos1 : 0 < a + x 0 := by nlinarith [hx.1]
      have hpos2 : 0 < b - x 0 := by nlinarith [hx.2]
      have hp : polarAt K x = e ⁻¹' Set.Icc (-(a + x 0)⁻¹) (b - x 0)⁻¹ := by
        ext y
        simp only [polarAt, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc,
          dot, Fin.sum_univ_one, Pi.sub_apply]
        have hey : e y = y 0 := rfl
        rw [hey, hK_eq]
        constructor
        · intro hy
          have h1 := hy (fun _ => -a) ⟨le_refl _, by linarith⟩
          have h2 := hy (fun _ => b) ⟨by linarith, le_refl _⟩
          constructor
          · rw [neg_le, ← mul_le_mul_iff_right₀ hpos1, mul_inv_cancel₀ (ne_of_gt hpos1)]
            linarith
          · rw [← mul_le_mul_iff_right₀ hpos2, mul_inv_cancel₀ (ne_of_gt hpos2)]
            linarith
        · rintro ⟨hy1, hy2⟩ z ⟨hz1, hz2⟩
          by_cases hy0 : 0 ≤ y 0
          · have h1 : (b - x 0) * y 0 ≤ 1 := by
              rw [← mul_le_mul_iff_right₀ hpos2, mul_inv_cancel₀ (ne_of_gt hpos2)] at hy2
              exact hy2
            nlinarith
          · have h1 : (a + x 0) * (-y 0) ≤ 1 := by
              rw [neg_le, ← mul_le_mul_iff_right₀ hpos1, mul_inv_cancel₀ (ne_of_gt hpos1)] at hy1
              exact hy1
            nlinarith
      rw [hp, hmp.measure_preimage measurableSet_Icc.nullMeasurableSet, Real.volume_Icc]
      have hnn : 0 ≤ (b - x 0)⁻¹ - -(a + x 0)⁻¹ := by
        have h1 : 0 < (b - x 0)⁻¹ := inv_pos.mpr hpos2
        have h2 : 0 < (a + x 0)⁻¹ := inv_pos.mpr hpos1
        linarith
      rw [ENNReal.toReal_ofReal hnn]
      ring
    rw [hFB]
    have hpre_meas : MeasurableSet (e ⁻¹' Set.Icc (-t * a) (t * b)) :=
      measurableSet_Icc.preimage e.measurable
    have hcongr : ∀ x ∈ e ⁻¹' Set.Icc (-t * a) (t * b),
        (volume (polarAt K x)).toReal = ((b - e x)⁻¹ + (a + e x)⁻¹) := fun x hx =>
      hpolar x hx
    rw [setIntegral_congr_fun hpre_meas hcongr,
      hmp.setIntegral_preimage_emb e.measurableEmbedding
        (fun u => (b - u)⁻¹ + (a + u)⁻¹) (Set.Icc (-t * a) (t * b))]
    exact integral_one_div_sub_add ha hb ht0 ht1
  have hlb : 2 * Real.log (2 * Real.exp r - 1) ≤ funkVolume K 0 r := by
    rw [hvol_K]
    have hden : 0 < a * b * (1 - t) ^ 2 := by positivity
    have hsq : 0 ≤ (a - b) ^ 2 := sq_nonneg (a - b)
    have hamgm : a * b * (1 + t) ^ 2 ≤ (a + t * b) * (b + t * a) := by nlinarith
    have hdiv : ((1 + t) / (1 - t)) ^ 2 ≤
        ((a + t * b) * (b + t * a)) / (a * b * (1 - t) ^ 2) := by
      have h1 : ((1 + t) / (1 - t)) ^ 2 = (a * b * (1 + t) ^ 2) / (a * b * (1 - t) ^ 2) := by
        field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt (sub_pos.mpr ht1)]
      rw [h1]
      exact div_le_div_of_nonneg_right hamgm (le_of_lt hden)
    have hratio : (1 + t) / (1 - t) = 2 * Real.exp r - 1 := by
      dsimp only [t]
      have h1 : 1 - (1 - Real.exp (-r)) = Real.exp (-r) := by ring
      rw [h1, Real.exp_neg]
      have hexp : Real.exp r ≠ 0 := ne_of_gt (Real.exp_pos r)
      field_simp [hexp]
      ring
    have hpos : 0 < (2 * Real.exp r - 1) ^ 2 := by
      rw [← hratio]
      exact pow_pos (div_pos (by linarith) (by linarith)) 2
    calc 2 * Real.log (2 * Real.exp r - 1)
        = Real.log ((2 * Real.exp r - 1) ^ 2) := by rw [Real.log_pow]; push_cast; ring
      _ = Real.log (((1 + t) / (1 - t)) ^ 2) := by rw [hratio]
      _ ≤ Real.log (((a + t * b) * (b + t * a)) / (a * b * (1 - t) ^ 2)) :=
          Real.log_le_log (by rw [hratio]; exact hpos) hdiv
  have hsimplex1 : funkVolume (simplex 1) (barycenter 1) r = 2 * Real.log (2 * Real.exp r - 1) := by
    rw [funkVolume_simplex_eq_centered]
    let L : E 1 ≃ₗ[ℝ] E 1 := LinearEquiv.smulOfNeZero ℝ (E 1) ((1 / 2 : ℝ)) (by norm_num)
    have hcs1 : centeredSimplex 1 = L '' unitCube 1 := by
      ext x
      simp only [centeredSimplex, simplex, unitCube, Set.mem_image,
        Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc, L, LinearEquiv.smulOfNeZero_apply]
      constructor
      · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
        refine ⟨fun i => 2 * y i - 1, fun i => ?_, ?_⟩
        · have hy2' : y i ≤ 1 := by
            have := hy2; rw [Fin.sum_univ_one] at this; rwa [Subsingleton.elim i 0]
          exact ⟨by linarith [hy1 i], by linarith⟩
        · ext i
          change (1 / 2 : ℝ) * (2 * y i - 1) = y i - 1 / (((1 : ℕ) : ℝ) + 1)
          norm_num; ring
      · rintro ⟨y, hy, rfl⟩
        refine ⟨fun i => (y i + 1) / 2, ⟨fun i => by linarith [(hy i).1], ?_⟩, ?_⟩
        · rw [Fin.sum_univ_one]; linarith [(hy 0).2]
        · ext i
          change (y i + 1) / 2 - 1 / (((1 : ℕ) : ℝ) + 1) = (1 / 2 : ℝ) * y i
          norm_num; ring
    have hL0 : L 0 = 0 := map_zero L
    rw [hcs1, ← hL0, funkVolume_linearEquiv L (isCompact_unitCube 1) 0 r,
      funkVolume_unitCube 1 hr]
    norm_num
  refine ⟨by linarith, fun _ => ?_⟩
  simpa using hlb

/-! ### Module 5: Negative binomial series and even-moment expansion for symmetric bodies -/

/-- Exact negative binomial power series for `0 ≤ u < 1`. -/
private lemma hasSum_choose_mul_pow_nonneg (n : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    HasSum (fun m : ℕ => ((n + m).choose n : ℝ) * u ^ m) ((1 - u)⁻¹ ^ (n + 1)) := by
  induction n with
  | zero =>
    simpa [pow_one] using hasSum_geometric_of_lt_one hu0 hu1
  | succ n ih =>
    have h1mu : 1 - u ≠ 0 := by linarith
    have hchoose_le : ∀ m : ℕ, ((n + 1 + m).choose (n + 1) : ℝ) ≤ ((m + n + 1 : ℕ) : ℝ) ^ (n + 1) := by
      intro m
      have hnat : (n + 1 + m).choose (n + 1) ≤ (n + 1 + m) ^ (n + 1) := Nat.choose_le_pow _ _
      have heq : n + 1 + m = m + n + 1 := by omega
      rw [heq] at hnat
      have hcast : (((m + n + 1).choose (n + 1) : ℕ) : ℝ) ≤ (((m + n + 1) ^ (n + 1) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat
      simpa [heq, Nat.cast_pow] using hcast
    have htail : Tendsto (fun N : ℕ => ((n + 1 + N).choose (n + 1) : ℝ) * u ^ (N + 1))
        atTop (𝓝 0) := by
      refine squeeze_zero (fun N => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hu0 _))
        (fun N => mul_le_mul_of_nonneg_right (hchoose_le N) (pow_nonneg hu0 _)) ?_
      have hlim : Tendsto (fun N : ℕ => ((N : ℝ) ^ (n + 1)) * u ^ N) atTop (𝓝 0) :=
        tendsto_pow_const_mul_const_pow_of_lt_one (n + 1) hu0 hu1
      have hshift : Tendsto (fun N : ℕ => (((N + (n + 1) : ℕ) : ℝ) ^ (n + 1)) * u ^ (N + (n + 1)))
          atTop (𝓝 0) := hlim.comp (tendsto_add_atTop_nat (n + 1))
      by_cases hzu : u = 0
      · subst hzu; simp
      · have hpos : 0 < u ^ n := pow_pos (lt_of_le_of_ne hu0 (Ne.symm hzu)) n
        have hdiv : Tendsto (fun N : ℕ => (u ^ n)⁻¹ * ((((N + (n + 1) : ℕ) : ℝ) ^ (n + 1)) * u ^ (N + (n + 1))))
            atTop (𝓝 0) := by simpa using hshift.const_mul (u ^ n)⁻¹
        refine hdiv.congr fun N => ?_
        have hpow : u ^ (N + (n + 1)) = u ^ n * u ^ (N + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow]
        have hidx : N + (n + 1) = N + n + 1 := by omega
        rw [hidx]
        field_simp [ne_of_gt hpos]
    have htele : ∀ N : ℕ,
        (1 - u) * (∑ m ∈ Finset.range (N + 1), ((n + 1 + m).choose (n + 1) : ℝ) * u ^ m) =
          (∑ m ∈ Finset.range (N + 1), ((n + m).choose n : ℝ) * u ^ m) -
            ((n + 1 + N).choose (n + 1) : ℝ) * u ^ (N + 1) := by
      intro N
      induction N with
      | zero => simp [Nat.choose_self]
      | succ N ihN =>
        rw [Finset.sum_range_succ _ (N + 1), mul_add, ihN, Finset.sum_range_succ _ (N + 1)]
        have hpascal : ((n + 1 + (N + 1)).choose (n + 1) : ℝ) =
            ((n + (N + 1)).choose n : ℝ) + ((n + 1 + N).choose (n + 1) : ℝ) := by
          have h1 : n + 1 + (N + 1) = (n + 1 + N) + 1 := by omega
          have h2 : n + (N + 1) = n + 1 + N := by omega
          rw [h1, h2, Nat.choose_succ_succ]; push_cast; ring
        rw [hpascal]; ring
    have hpart : Tendsto (fun N : ℕ => ∑ m ∈ Finset.range N, ((n + 1 + m).choose (n + 1) : ℝ) * u ^ m)
        atTop (𝓝 ((1 - u)⁻¹ ^ (n + 2))) := by
      rw [← tendsto_add_atTop_iff_nat 1]
      have hsub := (ih.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).sub htail
      rw [sub_zero] at hsub
      have hmul := hsub.const_mul (1 - u)⁻¹
      have htarget : (1 - u)⁻¹ * (1 - u)⁻¹ ^ (n + 1) = (1 - u)⁻¹ ^ (n + 2) := (pow_succ' _ _).symm
      rw [htarget] at hmul
      refine hmul.congr fun N => ?_
      simp only [Function.comp_apply]
      rw [← htele N, ← mul_assoc, inv_mul_cancel₀ h1mu, one_mul]
    exact (hasSum_iff_tendsto_nat_of_nonneg
      (fun m => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hu0 _)) _).mpr hpart

/-- Exact negative binomial power series `∑' m, C(n + m, n) * u^m = (1 - u)⁻¹^(n + 1)`
for `|u| < 1`. -/
private lemma hasSum_choose_mul_pow (n : ℕ) {u : ℝ} (hu : |u| < 1) :
    HasSum (fun m : ℕ => ((n + m).choose n : ℝ) * u ^ m) ((1 - u)⁻¹ ^ (n + 1)) := by
  induction n with
  | zero =>
    simpa [pow_one] using hasSum_geometric_of_abs_lt_one hu
  | succ n ih =>
    have h1mu : 1 - u ≠ 0 := by linarith [(abs_lt.mp hu).2]
    have hchoose_le : ∀ m : ℕ, ((n + 1 + m).choose (n + 1) : ℝ) ≤ ((m + n + 1 : ℕ) : ℝ) ^ (n + 1) := by
      intro m
      have hnat : (n + 1 + m).choose (n + 1) ≤ (n + 1 + m) ^ (n + 1) := Nat.choose_le_pow _ _
      have heq : n + 1 + m = m + n + 1 := by omega
      rw [heq] at hnat
      have hcast : (((m + n + 1).choose (n + 1) : ℕ) : ℝ) ≤ (((m + n + 1) ^ (n + 1) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat
      simpa [heq, Nat.cast_pow] using hcast
    have htail : Tendsto (fun N : ℕ => ((n + 1 + N).choose (n + 1) : ℝ) * u ^ (N + 1))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (g := fun N : ℕ => (((N + n + 1 : ℕ) : ℝ) ^ (n + 1)) * |u| ^ (N + 1))
        (fun N => norm_nonneg _) (fun N => ?_) ?_
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
        exact mul_le_mul_of_nonneg_right (hchoose_le N) (pow_nonneg (abs_nonneg u) _)
      · have hlim : Tendsto (fun N : ℕ => ((N : ℝ) ^ (n + 1)) * |u| ^ N) atTop (𝓝 0) :=
          tendsto_pow_const_mul_const_pow_of_lt_one (n + 1) (abs_nonneg u) hu
        have hshift : Tendsto (fun N : ℕ => (((N + (n + 1) : ℕ) : ℝ) ^ (n + 1)) * |u| ^ (N + (n + 1)))
            atTop (𝓝 0) := hlim.comp (tendsto_add_atTop_nat (n + 1))
        by_cases hu0 : |u| = 0
        · have h0 : u = 0 := abs_eq_zero.mp hu0
          simp [h0]
        · have hpos : 0 < |u| ^ n := pow_pos (lt_of_le_of_ne (abs_nonneg u) (Ne.symm hu0)) n
          have hdiv : Tendsto (fun N : ℕ => (|u| ^ n)⁻¹ * ((((N + (n + 1) : ℕ) : ℝ) ^ (n + 1)) * |u| ^ (N + (n + 1))))
              atTop (𝓝 0) := by simpa using hshift.const_mul (|u| ^ n)⁻¹
          refine hdiv.congr fun N => ?_
          have hpow : |u| ^ (N + (n + 1)) = |u| ^ n * |u| ^ (N + 1) := by
            rw [← pow_add]; congr 1; omega
          rw [hpow]
          have hidx : N + (n + 1) = N + n + 1 := by omega
          rw [hidx]
          field_simp [ne_of_gt hpos]
    have htele : ∀ N : ℕ,
        (1 - u) * (∑ m ∈ Finset.range (N + 1), ((n + 1 + m).choose (n + 1) : ℝ) * u ^ m) =
          (∑ m ∈ Finset.range (N + 1), ((n + m).choose n : ℝ) * u ^ m) -
            ((n + 1 + N).choose (n + 1) : ℝ) * u ^ (N + 1) := by
      intro N
      induction N with
      | zero => simp [Nat.choose_self]
      | succ N ihN =>
        rw [Finset.sum_range_succ _ (N + 1), mul_add, ihN, Finset.sum_range_succ _ (N + 1)]
        have hpascal : ((n + 1 + (N + 1)).choose (n + 1) : ℝ) =
            ((n + (N + 1)).choose n : ℝ) + ((n + 1 + N).choose (n + 1) : ℝ) := by
          have h1 : n + 1 + (N + 1) = (n + 1 + N) + 1 := by omega
          have h2 : n + (N + 1) = n + 1 + N := by omega
          rw [h1, h2, Nat.choose_succ_succ]; push_cast; ring
        rw [hpascal]; ring
    have hpart : Tendsto (fun N : ℕ => ∑ m ∈ Finset.range N, ((n + 1 + m).choose (n + 1) : ℝ) * u ^ m)
        atTop (𝓝 ((1 - u)⁻¹ ^ (n + 2))) := by
      rw [← tendsto_add_atTop_iff_nat 1]
      have hsub := (ih.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).sub htail
      rw [sub_zero] at hsub
      have hmul := hsub.const_mul (1 - u)⁻¹
      have htarget : (1 - u)⁻¹ * (1 - u)⁻¹ ^ (n + 1) = (1 - u)⁻¹ ^ (n + 2) := (pow_succ' _ _).symm
      rw [htarget] at hmul
      refine hmul.congr fun N => ?_
      simp only [Function.comp_apply]
      rw [← htele N, ← mul_assoc, inv_mul_cancel₀ h1mu, one_mul]
    have hsumm : Summable (fun m : ℕ => ((n + 1 + m).choose (n + 1) : ℝ) * u ^ m) := by
      refine Summable.of_norm ?_
      have hnn := (hasSum_choose_mul_pow_nonneg (n + 1) (abs_nonneg u) hu).summable
      refine hnn.congr fun m => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      congr 1
      exact (abs_of_nonneg (Nat.cast_nonneg ((n + 1 + m).choose (n + 1)))).symm
    have hsum_eq : ∑' m : ℕ, ((n + 1 + m).choose (n + 1) : ℝ) * u ^ m = (1 - u)⁻¹ ^ (n + 2) :=
      tendsto_nhds_unique hsumm.hasSum.tendsto_sum_nat hpart
    rw [← hsum_eq]
    exact hsumm.hasSum

private lemma integral_odd_moment_eq_zero {n : ℕ} {K : Set (E n)}
    (hsym : ∀ x : E n, x ∈ K ↔ -x ∈ K) (k : ℕ) :
    ∫ x in K, ∫ y in polar K, (dot x y) ^ (2 * k + 1) = 0 := by
  have hmp : MeasurePreserving (fun x : E n => -x) volume volume :=
    Measure.measurePreserving_neg volume
  have hme : MeasurableEmbedding (fun x : E n => -x) :=
    (Homeomorph.neg (E n)).toMeasurableEquiv.measurableEmbedding
  have hpre : (fun x : E n => -x) ⁻¹' K = K := by
    ext x; exact (hsym x).symm
  have hstep := hmp.setIntegral_preimage_emb hme
    (fun x : E n => ∫ y in polar K, (dot x y) ^ (2 * k + 1)) K
  rw [hpre] at hstep
  have hneg : ∫ x in K, ∫ y in polar K, (dot x y) ^ (2 * k + 1) =
      -(∫ x in K, ∫ y in polar K, (dot x y) ^ (2 * k + 1)) := by
    have hinner : ∀ x : E n,
        (∫ y in polar K, (dot (-x) y) ^ (2 * k + 1)) =
          -(∫ y in polar K, (dot x y) ^ (2 * k + 1)) := by
      intro x
      simp_rw [dot_neg_left, Odd.neg_pow (odd_two_mul_add_one k), integral_neg]
    calc ∫ x in K, ∫ y in polar K, (dot x y) ^ (2 * k + 1)
        = ∫ x in K, ∫ y in polar K, (dot (-x) y) ^ (2 * k + 1) := hstep.symm
      _ = ∫ x in K, -(∫ y in polar K, (dot x y) ^ (2 * k + 1)) := by
          simp_rw [hinner]
      _ = -(∫ x in K, ∫ y in polar K, (dot x y) ^ (2 * k + 1)) := integral_neg _
  linarith

/-- Even-moment power series expansion of `funkVolume K 0 r` for centrally symmetric
compact convex bodies `K` with `0 ∈ interior K`. -/
private lemma funkVolume_eq_even_moment_tsum {n : ℕ} {K : Set (E n)}
    (hK : IsCompact K) (hint : (0 : E n) ∈ interior K)
    (hsym : ∀ x : E n, x ∈ K ↔ -x ∈ K) {r : ℝ} (hr : 0 < r) :
    funkVolume K 0 r =
      ∑' k : ℕ, ((n + 2 * k).choose n : ℝ) * (1 - Real.exp (-r)) ^ (n + 2 * k) *
        ∫ x in K, ∫ y in polar K, (dot x y) ^ (2 * k) := by
  let t : ℝ := 1 - Real.exp (-r)
  have ht0 : 0 < t := by
    dsimp only [t]; linarith [Real.exp_lt_one_iff.mpr (by linarith : -r < 0)]
  have ht1 : t < 1 := by
    dsimp only [t]; linarith [Real.exp_pos (-r)]
  rw [funkVolume_eq_double_integral hK hint hr]
  change t ^ n * ∫ x in K, ∫ y in polar K, (1 - t * dot x y)⁻¹ ^ (n + 1) =
    ∑' k : ℕ, ((n + 2 * k).choose n : ℝ) * t ^ (n + 2 * k) *
      ∫ x in K, ∫ y in polar K, (dot x y) ^ (2 * k)
  let P : Set (E n × E n) := K ×ˢ polar K
  have hP_comp : IsCompact P := hK.prod (isCompact_polar hint)
  have hP_meas : MeasurableSet P := hP_comp.isClosed.measurableSet
  have hcont_ker : ContinuousOn (fun p : E n × E n => (1 - t * dot p.1 p.2)⁻¹ ^ (n + 1)) P := by
    intro p hp
    have habs : |dot p.1 p.2| ≤ 1 := abs_dot_le_one_of_symm hsym hp.1 hp.2
    have hpos : 1 - t * dot p.1 p.2 ≠ 0 := by
      have := (abs_le.mp habs).2
      nlinarith
    exact (((continuousAt_const.sub (continuousAt_const.mul continuous_dot.continuousAt)).inv₀ hpos).pow (n + 1)).continuousWithinAt
  have hprod_eq : ∫ x in K, ∫ y in polar K, (1 - t * dot x y)⁻¹ ^ (n + 1) =
      ∫ p in P, (1 - t * dot p.1 p.2)⁻¹ ^ (n + 1) ∂(volume.prod volume) :=
    (MeasureTheory.setIntegral_prod _ (hcont_ker.integrableOn_compact hP_comp)).symm
  rw [hprod_eq]
  let g : ℕ → E n × E n → ℝ := fun m p => ((n + m).choose n : ℝ) * (t * dot p.1 p.2) ^ m
  have hsum_pt : ∀ p ∈ P, (1 - t * dot p.1 p.2)⁻¹ ^ (n + 1) = ∑' m : ℕ, g m p := by
    intro p hp
    have habs : |t * dot p.1 p.2| < 1 := by
      rw [abs_mul, abs_of_pos ht0]
      have := abs_dot_le_one_of_symm hsym hp.1 hp.2
      nlinarith
    exact (hasSum_choose_mul_pow n habs).tsum_eq.symm
  rw [setIntegral_congr_fun hP_meas hsum_pt]
  have hmeas_g : ∀ m : ℕ, AEStronglyMeasurable (g m) ((volume.prod volume).restrict P) := fun m =>
    (continuous_const.mul ((continuous_const.mul continuous_dot).pow m)).aestronglyMeasurable
  have hbound : ∑' m : ℕ, ∫⁻ p in P, ‖g m p‖ₑ ∂(volume.prod volume) ≠ ⊤ := by
    have hvol_lt : (volume.prod volume) P < ⊤ := hP_comp.measure_lt_top
    have hle_m : ∀ m : ℕ, ∫⁻ p in P, ‖g m p‖ₑ ∂(volume.prod volume) ≤
        ENNReal.ofReal (((n + m).choose n : ℝ) * t ^ m) * (volume.prod volume) P := by
      intro m
      calc ∫⁻ p in P, ‖g m p‖ₑ ∂(volume.prod volume)
          ≤ ∫⁻ _p in P, ENNReal.ofReal (((n + m).choose n : ℝ) * t ^ m) ∂(volume.prod volume) := by
            refine setLIntegral_mono_ae aemeasurable_const (Filter.Eventually.of_forall fun p hp => ?_)
            dsimp only [g]
            rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow,
              abs_mul, abs_of_pos ht0, mul_pow]
            refine ENNReal.ofReal_le_ofReal ?_
            have hpow : |dot p.1 p.2| ^ m ≤ 1 :=
              pow_le_one₀ (abs_nonneg _) (abs_dot_le_one_of_symm hsym hp.1 hp.2)
            calc ((n + m).choose n : ℝ) * (t ^ m * |dot p.1 p.2| ^ m)
                ≤ ((n + m).choose n : ℝ) * (t ^ m * 1) := by gcongr
              _ = ((n + m).choose n : ℝ) * t ^ m := by rw [mul_one]
        _ = ENNReal.ofReal (((n + m).choose n : ℝ) * t ^ m) * (volume.prod volume) P := by
            simp
    have hsum_le : ∑' m : ℕ, ∫⁻ p in P, ‖g m p‖ₑ ∂(volume.prod volume) ≤
        (∑' m : ℕ, ENNReal.ofReal (((n + m).choose n : ℝ) * t ^ m)) * (volume.prod volume) P := by
      rw [← ENNReal.tsum_mul_right]
      exact ENNReal.tsum_le_tsum hle_m
    have hhs := hasSum_choose_mul_pow_nonneg n (le_of_lt ht0) ht1
    have htsum_fin : ∑' m : ℕ, ENNReal.ofReal (((n + m).choose n : ℝ) * t ^ m) < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun m => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_of_lt ht0) m)) hhs.summable]
      exact ENNReal.ofReal_lt_top
    exact ne_of_lt (lt_of_le_of_lt hsum_le (ENNReal.mul_lt_top htsum_fin hvol_lt))
  rw [MeasureTheory.integral_tsum hmeas_g hbound]
  have hcont_pow : ∀ m : ℕ, Continuous (fun p : E n × E n => (dot p.1 p.2) ^ m) := fun m =>
    continuous_dot.pow m
  have hm_int : ∀ m : ℕ, ∫ p in P, g m p ∂(volume.prod volume) =
      ((n + m).choose n : ℝ) * t ^ m * ∫ x in K, ∫ y in polar K, (dot x y) ^ m := by
    intro m
    have hgm : g m = fun p => (((n + m).choose n : ℝ) * t ^ m) * (dot p.1 p.2) ^ m := by
      ext p; simp only [g, mul_pow]; ring
    rw [hgm, MeasureTheory.integral_const_mul]
    congr 1
    exact MeasureTheory.setIntegral_prod (fun p : E n × E n => (dot p.1 p.2) ^ m)
      ((hcont_pow m).continuousOn.integrableOn_compact hP_comp)
  simp_rw [hm_int]
  rw [← tsum_mul_left]
  let a : ℕ → ℝ := fun m =>
    t ^ n * (((n + m).choose n : ℝ) * t ^ m * ∫ x in K, ∫ y in polar K, (dot x y) ^ m)
  have ha_summ : Summable a := by
    have hhs := hasSum_choose_mul_pow_nonneg n (le_of_lt ht0) ht1
    let V : ℝ := ((volume.prod volume) P).toReal
    refine Summable.of_norm_bounded (g := fun m => t ^ n * V * (((n + m).choose n : ℝ) * t ^ m))
      (hhs.summable.mul_left _) (fun m => ?_)
    dsimp only [a]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos ht0 n), abs_mul,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_of_lt ht0) m))]
    have hint_le : |∫ x in K, ∫ y in polar K, (dot x y) ^ m| ≤ V := by
      let μP : Measure (E n × E n) := (volume : Measure (E n)).prod (volume : Measure (E n))
      have hpe := (MeasureTheory.setIntegral_prod (μ := (volume : Measure (E n)))
        (ν := (volume : Measure (E n))) (fun p : E n × E n => (dot p.1 p.2) ^ m)
        ((hcont_pow m).continuousOn.integrableOn_compact (μ := μP) hP_comp)).symm
      rw [hpe]
      calc |∫ p in P, (dot p.1 p.2) ^ m ∂μP|
          = ‖∫ p in P, (dot p.1 p.2) ^ m ∂μP‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ p in P, ‖(dot p.1 p.2) ^ m‖ ∂μP :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _p in P, (1 : ℝ) ∂μP := by
            refine setIntegral_mono_on
              ((continuous_norm.comp (hcont_pow m)).continuousOn.integrableOn_compact (μ := μP) hP_comp)
              (integrableOn_const (μ := μP) (ne_of_lt (hP_comp.measure_lt_top (μ := μP))))
              hP_meas fun p hp => ?_
            rw [Real.norm_eq_abs, abs_pow]
            exact pow_le_one₀ (abs_nonneg _) (abs_dot_le_one_of_symm hsym hp.1 hp.2)
        _ = V := by simp [V, μP, Measure.real]
    have hfac : 0 ≤ t ^ n * (((n + m).choose n : ℝ) * t ^ m) :=
      mul_nonneg (pow_nonneg (le_of_lt ht0) n)
        (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_of_lt ht0) m))
    calc t ^ n * (((n + m).choose n : ℝ) * t ^ m * |∫ x in K, ∫ y in polar K, (dot x y) ^ m|)
        = (t ^ n * (((n + m).choose n : ℝ) * t ^ m)) * |∫ x in K, ∫ y in polar K, (dot x y) ^ m| := by ring
      _ ≤ (t ^ n * (((n + m).choose n : ℝ) * t ^ m)) * V := mul_le_mul_of_nonneg_left hint_le hfac
      _ = t ^ n * V * (((n + m).choose n : ℝ) * t ^ m) := by ring
  change ∑' m, a m = _
  rw [← tsum_even_add_odd (ha_summ.comp_injective (fun _ _ h => by omega))
    (ha_summ.comp_injective (fun _ _ h => by omega))]
  have hodd : (∑' k : ℕ, a (2 * k + 1)) = 0 := by
    have hzero : ∀ k, a (2 * k + 1) = 0 := fun k => by
      dsimp only [a]
      rw [integral_odd_moment_eq_zero hsym k, mul_zero, mul_zero]
    simp [hzero]
  rw [hodd, add_zero]
  refine tsum_congr fun k => ?_
  dsimp only [a]
  rw [pow_add]
  ring

end

/-! ### Reduction hypotheses `H1` and `H2` -/

/-- `H1` (Symmetric even-moment series bound, `n ≥ 2`): for every centrally symmetric compact
convex body `K ⊂ ℝ^n` with `0 ∈ interior K` and every `t ∈ (0, 1)`, the even-moment power series
of `K × K°` is bounded below by that of the unit hypercube `[-1, 1]^n × ([-1, 1]^n)°`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ∀ (K : Set (Fin n → ℝ)), Convex ℝ K → IsCompact K → (0 : Fin n → ℝ) ∈ interior K →
      (∀ x : Fin n → ℝ, x ∈ K ↔ -x ∈ K) →
      ∀ t : ℝ, 0 < t → t < 1 →
        (∑' k : ℕ, ((n + 2 * k).choose n : ℝ) * t ^ (n + 2 * k) *
          ∫ x in Set.pi Set.univ (fun _ : Fin n => Set.Icc (-1 : ℝ) 1),
            ∫ y in {y : Fin n → ℝ | ∀ z ∈ Set.pi Set.univ (fun _ : Fin n => Set.Icc (-1 : ℝ) 1),
              (∑ i, y i * z i) ≤ 1}, (∑ i, x i * y i) ^ (2 * k)) ≤
        (∑' k : ℕ, ((n + 2 * k).choose n : ℝ) * t ^ (n + 2 * k) *
          ∫ x in K,
            ∫ y in {y : Fin n → ℝ | ∀ z ∈ K, (∑ i, y i * z i) ≤ 1},
              (∑ i, x i * y i) ^ (2 * k))

/-- `H2` (Nonsymmetric polar-projective double-integral bound, `n ≥ 2`): for every compact
convex body `K ⊂ ℝ^n` with `0 ∈ interior K` and every `t ∈ (0, 1)`, the polar-projective
double integral `∬_{K × K°} (1 - t ⟨x, y⟩)^(-(n + 1)) dy dx` is bounded below by that of
the centered standard simplex `Δ_n - b_n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ∀ (K : Set (Fin n → ℝ)), Convex ℝ K → IsCompact K → (0 : Fin n → ℝ) ∈ interior K →
      ∀ t : ℝ, 0 < t → t < 1 →
        (∫ x in (fun z : Fin n → ℝ => z - fun _ : Fin n => 1 / ((n : ℝ) + 1)) ''
            {z : Fin n → ℝ | (∀ i, 0 ≤ z i) ∧ (∑ i, z i) ≤ 1},
          ∫ y in {y : Fin n → ℝ |
              ∀ w ∈ (fun z : Fin n → ℝ => z - fun _ : Fin n => 1 / ((n : ℝ) + 1)) ''
                {z : Fin n → ℝ | (∀ i, 0 ≤ z i) ∧ (∑ i, z i) ≤ 1},
              (∑ i, y i * w i) ≤ 1},
            (1 - t * (∑ i, x i * y i))⁻¹ ^ (n + 1)) ≤
        (∫ x in K,
          ∫ y in {y : Fin n → ℝ | ∀ w ∈ K, (∑ i, y i * w i) ≤ 1},
            (1 - t * (∑ i, x i * y i))⁻¹ ^ (n + 1))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2306_09268.main := by
  intro h1 h2 n hn K hconv hcomp hint r hr
  match n with
  | 0 => exact absurd hn (Nat.lt_irrefl 0)
  | 1 => exact main_dim_one K hconv hcomp hint r hr
  | m + 2 =>
    let t : ℝ := 1 - Real.exp (-r)
    have ht0 : 0 < t := by
      dsimp only [t]; linarith [Real.exp_lt_one_iff.mpr (by linarith : -r < 0)]
    have ht1 : t < 1 := by
      dsimp only [t]; linarith [Real.exp_pos (-r)]
    constructor
    · change funkVolume (simplex (m + 2)) (barycenter (m + 2)) r ≤ funkVolume K 0 r
      rw [funkVolume_simplex_eq_centered,
        funkVolume_eq_double_integral (isCompact_centeredSimplex (m + 2))
          (zero_mem_interior_centeredSimplex (m + 2) (by omega)) hr,
        funkVolume_eq_double_integral hcomp hint hr]
      exact mul_le_mul_of_nonneg_left
        (h2 (m + 2) (by omega) K hconv hcomp hint t ht0 ht1)
        (pow_nonneg (le_of_lt ht0) (m + 2))
    · intro hsym
      change (2 : ℝ) ^ (m + 2) / ((m + 2).factorial : ℝ) * (Real.log (2 * Real.exp r - 1)) ^ (m + 2) ≤
        funkVolume K 0 r
      rw [← funkVolume_unitCube (m + 2) hr,
        funkVolume_eq_even_moment_tsum (isCompact_unitCube (m + 2))
          (zero_mem_interior_unitCube (m + 2)) (symm_unitCube (m + 2)) hr,
        funkVolume_eq_even_moment_tsum hcomp hint hsym hr]
      exact h1 (m + 2) (by omega) K hconv hcomp hint hsym t ht0 ht1

end OMA.R_arxiv_2306_09268_R3
