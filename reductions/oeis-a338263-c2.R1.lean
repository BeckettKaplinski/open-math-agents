import OMAStatements.S_oeis_a338263_c2

-- Credit: @king-p3nguin
/-!
# Sun's first conjecture in OEIS A338263

The reduction covers every number outside the three-square obstruction
by taking w = 0. Within the obstruction, multiplying all coordinates by
four preserves both square conditions. It suffices to handle two progressions.
This step uses the observation by @PianothShaveck on the problem page.

For 32n+28 there is an additional test. The even-w case holds precisely when
8n+7 has a witness in which some coordinate becomes a square after doubling.
That coordinate itself need not be square. This leaves only odd w to handle
when that test fails. See even_iff_lift.

For both progressions the finite certificates below cover all m < 4096.
Source: https://oeis.org/A338263 (Conjecture 1, all nonnegative integers).
-/

namespace OMA.R_oeis_a338263_c2_R1

-- Gauss–Legendre as adapted by @winsid96, with the original notices below.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b3a357d5f329f7382c5b4509b54c96ae6d136b3d/reductions/OeisA255916.conjecture_3.R1.H1.R2.lean#L25-L831 (via LTS Wiki)
-- Changes for the reduction: use dot products and explicit coordinates,
-- keep the real quadratic form local to the Minkowski argument.
-- Gauss–Legendre proof by Juan Pablo Traverso Gianini, via the adaptation by @QYshen-0521.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/26deebcc0038f035ba0376359450fa83436b683e/proofs/oeis-a273134.R2.H3.lean#L30-L844 (via LTS Wiki)
-- Extracted with an updated import. Original notices follow.
/- Adaptation to Lean 4.33.1 of the Apache-2.0 Gauss–Legendre proof by Juan Pablo Traverso Gianini, revision 783ec66b0db2ff2acf75cc2cd22a9e69737411b5. See https://github.com/jtraverso/three-squares-gauss-legendre. -/
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-
# A small value of a positive definite ternary form

`exists_qf_lt_two`: a positive definite integral ternary quadratic form of determinant at most `2`
takes a value smaller than `2` at a nonzero integer vector. The ellipsoid `{q < 2}` is the preimage
of a Euclidean ball under the linear map of the `LDLᵀ` decomposition of the form, so its volume is
`(4/3) π 2^{3/2} / √det ≥ 8π/3 > 8`, and Minkowski's convex body theorem applies to `ℤ³`.
-/


namespace ThreeSquares

open MeasureTheory Matrix Real

theorem symm_entries {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A) :
    A 1 0 = A 0 1 ∧ A 2 0 = A 0 2 ∧ A 2 1 = A 1 2 := by
  refine ⟨?_, ?_, ?_⟩
  · have := congrFun (congrFun hA 0) 1; simpa [transpose_apply] using this
  · have := congrFun (congrFun hA 0) 2; simpa [transpose_apply] using this
  · have := congrFun (congrFun hA 1) 2; simpa [transpose_apply] using this

theorem qf_expand {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A) (x : Fin 3 → ℤ) :
    (x ⬝ᵥ (A *ᵥ x)) = A 0 0 * x 0 ^ 2 + A 1 1 * x 1 ^ 2 + A 2 2 * x 2 ^ 2 + 2 * A 0 1 * x 0 * x 1 +
      2 * A 0 2 * x 0 * x 2 + 2 * A 1 2 * x 1 * x 2 := by
  obtain ⟨h10, h20, h21⟩ := symm_entries hA
  simp only [dotProduct, mulVec, Fin.sum_univ_three, h10, h20, h21]
  ring

theorem det_expand {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A) :
    A.det = A 0 0 * A 1 1 * A 2 2 + 2 * A 0 1 * A 0 2 * A 1 2 - A 0 0 * A 1 2 ^ 2 -
      A 0 1 ^ 2 * A 2 2 - A 0 2 ^ 2 * A 1 1 := by
  obtain ⟨h10, h20, h21⟩ := symm_entries hA
  rw [det_fin_three, h10, h20, h21]
  ring

/-- The leading minors of a positive definite integral form are positive. -/
theorem minors_pos {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A)
    (hpos : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < (x ⬝ᵥ (A *ᵥ x))) :
    0 < A 0 0 ∧ 0 < A 0 0 * A 1 1 - A 0 1 ^ 2 := by
  have h1 := hpos ![1, 0, 0] (by intro h; have := congrFun h 0; simp at this)
  rw [qf_expand hA] at h1
  simp at h1
  refine ⟨h1, ?_⟩
  have h2 := hpos ![-A 0 1, A 0 0, 0] (by
    intro h; have := congrFun h 1; simp at this; omega)
  rw [qf_expand hA] at h2
  simp at h2
  have key : 0 < A 0 0 * (A 0 0 * A 1 1 - A 0 1 ^ 2) := by nlinarith
  exact pos_of_mul_pos_right key h1.le

set_option maxHeartbeats 4000000 in
-- the `LDLᵀ` identity and the volume computation exceed the default heartbeat budget
/-- **A small value.** A positive definite integral ternary form of determinant at most `2` takes a
value smaller than `2` at a nonzero integer vector. -/
theorem exists_qf_lt_two {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A)
    (hpos : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < (x ⬝ᵥ (A *ᵥ x))) (hdet : 0 < A.det) (hdet2 : A.det ≤ 2) :
    ∃ x : Fin 3 → ℤ, x ≠ 0 ∧ (x ⬝ᵥ (A *ᵥ x)) < 2 := by
  let qr (y : Fin 3 → ℝ) : ℝ :=
    (A 0 0 : ℝ) * y 0 ^ 2 + (A 1 1 : ℝ) * y 1 ^ 2 + (A 2 2 : ℝ) * y 2 ^ 2 +
      2 * (A 0 1 : ℝ) * y 0 * y 1 + 2 * (A 0 2 : ℝ) * y 0 * y 2 + 2 * (A 1 2 : ℝ) * y 1 * y 2
  have qr_intCast (x : Fin 3 → ℤ) :
      qr (fun i => (x i : ℝ)) = ((x ⬝ᵥ (A *ᵥ x) : ℤ) : ℝ) := by
    rw [qf_expand hA]
    simp only [qr]
    push_cast
    ring
  have qr_neg (y : Fin 3 → ℝ) : qr (-y) = qr y := by
    simp only [qr, Pi.neg_apply]
    ring
  obtain ⟨ha0, hM0⟩ := minors_pos hA hpos
  rw [det_expand hA] at hdet hdet2
  have ha : (0 : ℝ) < (A 0 0 : ℝ) := by exact_mod_cast ha0
  have hM : (0 : ℝ) < (A 0 0 : ℝ) * (A 1 1 : ℝ) - (A 0 1 : ℝ) ^ 2 := by exact_mod_cast hM0
  have hD : (0 : ℝ) < (A 0 0 : ℝ) * (A 1 1 : ℝ) * (A 2 2 : ℝ) +
      2 * (A 0 1 : ℝ) * (A 0 2 : ℝ) * (A 1 2 : ℝ) - (A 0 0 : ℝ) * (A 1 2 : ℝ) ^ 2 -
      (A 0 1 : ℝ) ^ 2 * (A 2 2 : ℝ) - (A 0 2 : ℝ) ^ 2 * (A 1 1 : ℝ) := by exact_mod_cast hdet
  have hD2 : (A 0 0 : ℝ) * (A 1 1 : ℝ) * (A 2 2 : ℝ) +
      2 * (A 0 1 : ℝ) * (A 0 2 : ℝ) * (A 1 2 : ℝ) - (A 0 0 : ℝ) * (A 1 2 : ℝ) ^ 2 -
      (A 0 1 : ℝ) ^ 2 * (A 2 2 : ℝ) - (A 0 2 : ℝ) ^ 2 * (A 1 1 : ℝ) ≤ 2 := by exact_mod_cast hdet2
  set a : ℝ := (A 0 0 : ℝ) with ha_def
  set b : ℝ := (A 0 1 : ℝ) with hb_def
  set c : ℝ := (A 0 2 : ℝ) with hc_def
  set d : ℝ := (A 1 1 : ℝ) with hd_def
  set e : ℝ := (A 1 2 : ℝ) with he_def
  set f : ℝ := (A 2 2 : ℝ) with hf_def
  set M : ℝ := a * d - b ^ 2 with hM_def
  set D : ℝ := a * d * f + 2 * b * c * e - a * e ^ 2 - b ^ 2 * f - c ^ 2 * d with hD_def
  -- the `LDLᵀ` decomposition
  have hldl : ∀ y : Fin 3 → ℝ, qr y = a * (y 0 + b / a * y 1 + c / a * y 2) ^ 2 +
      M / a * (y 1 + (a * e - b * c) / M * y 2) ^ 2 + D / M * y 2 ^ 2 := by
    intro y
    simp only [qr]
    rw [← ha_def, ← hb_def, ← hc_def, ← hd_def, ← he_def, ← hf_def]
    field_simp
    rw [hM_def, hD_def]
    ring
  have hqr_nonneg : ∀ y, 0 ≤ qr y := by
    intro y
    rw [hldl]
    have h1 : 0 ≤ M / a := div_nonneg hM.le ha.le
    have h2 : 0 ≤ D / M := div_nonneg hD.le hM.le
    positivity
  -- the linear map
  set s₁ := Real.sqrt a
  set s₂ := Real.sqrt (M / a)
  set s₃ := Real.sqrt (D / M)
  have hs₁ : s₁ ^ 2 = a := Real.sq_sqrt ha.le
  have hs₂ : s₂ ^ 2 = M / a := Real.sq_sqrt (div_nonneg hM.le ha.le)
  have hs₃ : s₃ ^ 2 = D / M := Real.sq_sqrt (div_nonneg hD.le hM.le)
  let T : Matrix (Fin 3) (Fin 3) ℝ :=
    !![s₁, s₁ * (b / a), s₁ * (c / a); 0, s₂, s₂ * ((a * e - b * c) / M); 0, 0, s₃]
  have hT : ∀ y : Fin 3 → ℝ, ∑ i, (T *ᵥ y) i ^ 2 = qr y := by
    intro y
    rw [hldl]
    have hsum : ∑ i, (T *ᵥ y) i ^ 2 = s₁ ^ 2 * (y 0 + b / a * y 1 + c / a * y 2) ^ 2 +
        s₂ ^ 2 * (y 1 + (a * e - b * c) / M * y 2) ^ 2 + s₃ ^ 2 * y 2 ^ 2 := by
      simp [T, mulVec, dotProduct, Fin.sum_univ_three]
      ring
    rw [hsum, hs₁, hs₂, hs₃]
  have hdetT : T.det = s₁ * s₂ * s₃ := by
    simp [T, det_fin_three]
  have hs_pos : 0 < s₁ * s₂ * s₃ := by
    have := Real.sqrt_pos.mpr ha
    have := Real.sqrt_pos.mpr (div_pos hM ha)
    have := Real.sqrt_pos.mpr (div_pos hD hM)
    positivity
  have hdetT_sq : (s₁ * s₂ * s₃) ^ 2 = D := by
    rw [mul_pow, mul_pow, hs₁, hs₂, hs₃]
    field_simp
  -- the convex body
  set S : Set (Fin 3 → ℝ) := {y | qr y < 2} with hS
  set B : Set (Fin 3 → ℝ) := {z | (∑ i, |z i| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) < Real.sqrt 2} with hB
  have hSB : S = (Matrix.toLin' T) ⁻¹' B := by
    ext y
    simp only [hS, hB, Set.mem_ofPred_eq, Set.mem_preimage, Matrix.toLin'_apply]
    have hsum : ∑ i, |(T *ᵥ y) i| ^ (2 : ℝ) = qr y := by
      rw [← hT]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.rpow_two, sq_abs]
    rw [hsum, ← Real.sqrt_eq_rpow, Real.sqrt_lt_sqrt_iff (hqr_nonneg y)]
  have hvolB : volume B = ENNReal.ofReal (Real.sqrt 2 ^ 3 * (4 * π / 3)) := by
    rw [hB, MeasureTheory.volume_sum_rpow_lt (Fin 3) (by norm_num : (1 : ℝ) ≤ 2) (Real.sqrt 2)]
    simp only [Fintype.card_fin]
    have g1 : Real.Gamma (1 / 2 + 1) = Real.sqrt π / 2 := by
      rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
    have g2 : Real.Gamma ((3 : ℕ) / 2 + 1) = 3 * Real.sqrt π / 4 := by
      rw [show ((3 : ℕ) : ℝ) / 2 + 1 = (1 / 2 + 1) + 1 by norm_num,
        Real.Gamma_add_one (by norm_num), g1]
      ring
    rw [g1, g2, ← ENNReal.ofReal_pow (Real.sqrt_nonneg 2), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hpi : Real.sqrt π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
    have hpi0 : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
    field_simp
    exact hpi
  have hdet0 : LinearMap.det (Matrix.toLin' T) ≠ 0 := by
    rw [LinearMap.det_toLin', hdetT]; exact hs_pos.ne'
  have hvolS : volume S = ENNReal.ofReal ((s₁ * s₂ * s₃)⁻¹ * (Real.sqrt 2 ^ 3 * (4 * π / 3))) := by
    rw [hSB, MeasureTheory.Measure.addHaar_preimage_linearMap _ hdet0, hvolB,
      LinearMap.det_toLin', hdetT, abs_of_pos (inv_pos.mpr hs_pos),
      ← ENNReal.ofReal_mul (inv_pos.mpr hs_pos).le]
  -- the volume exceeds `8`
  have hbig : (8 : ℝ) < (s₁ * s₂ * s₃)⁻¹ * (Real.sqrt 2 ^ 3 * (4 * π / 3)) := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hle : s₁ * s₂ * s₃ ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_sq hs_pos.le, hdetT_sq]
      exact Real.sqrt_le_sqrt hD2
    rw [inv_mul_eq_div, lt_div_iff₀ hs_pos]
    have hpi := Real.pi_gt_three
    calc 8 * (s₁ * s₂ * s₃) ≤ 8 * Real.sqrt 2 := by linarith
      _ < Real.sqrt 2 ^ 3 * (4 * π / 3) := by
        rw [show Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 by ring, h2]
        nlinarith
  -- Minkowski
  have hconv : Convex ℝ S := by
    have hcvx : ConvexOn ℝ Set.univ (qr) := by
      refine ⟨convex_univ, fun y _ z _ s t hs ht hst => ?_⟩
      have key : s * qr y + t * qr z - qr (s • y + t • z) = s * t * qr (y - z) := by
        have ht' : t = 1 - s := by linarith
        subst ht'
        simp only [qr, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
      have := hqr_nonneg (y - z)
      simp only [smul_eq_mul]
      nlinarith [mul_nonneg (mul_nonneg hs ht) this]
    have := hcvx.convex_lt 2
    simpa [hS] using this
  have hsymm : ∀ y ∈ S, -y ∈ S := by
    intro y hy
    simp only [hS, Set.mem_ofPred_eq] at hy ⊢
    rwa [qr_neg]
  let L := (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))).toAddSubgroup
  have fund := ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin 3)) volume
  have hmemL : ∀ m : Fin 3 → ℤ, (fun i => (m i : ℝ)) ∈ L := fun m =>
    ((Pi.basisFun ℝ (Fin 3)).mem_span_iff_repr_mem ℤ _).mpr (fun i => ⟨m i, by simp⟩)
  have hcoordL : ∀ x : L, ∀ i, ∃ m : ℤ, (m : ℝ) = (x : Fin 3 → ℝ) i := by
    intro x i
    obtain ⟨m, hm⟩ := ((Pi.basisFun ℝ (Fin 3)).mem_span_iff_repr_mem ℤ _).mp x.2 i
    exact ⟨m, by simpa [Pi.basisFun_repr] using hm⟩
  have : Countable L := by
    refine Function.Surjective.countable (f := fun m : Fin 3 → ℤ => (⟨_, hmemL m⟩ : L)) ?_
    intro x
    choose m hm using hcoordL x
    exact ⟨m, Subtype.ext (funext fun i => hm i)⟩
  have hF : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) = 1 := by
    rw [ZSpan.volume_fundamentalDomain]
    have : Matrix.of (Pi.basisFun ℝ (Fin 3)) = 1 := by
      ext i j
      simp [Pi.basisFun_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [this, det_one, abs_one, ENNReal.ofReal_one]
  have hvol : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) *
      2 ^ Module.finrank ℝ (Fin 3 → ℝ) < volume S := by
    rw [hF, Module.finrank_fin_fun, one_mul, hvolS]
    rw [show (2 : ENNReal) ^ 3 = ENNReal.ofReal 8 by norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hbig
  obtain ⟨x, hx0, hxS⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure fund hsymm hconv hvol
  -- an integer vector
  choose m hm using hcoordL x
  refine ⟨m, ?_, ?_⟩
  · intro h0
    apply hx0
    ext i
    have := hm i
    rw [h0] at this
    simp only [Pi.zero_apply, Int.cast_zero] at this
    rw [← this]
    rfl
  · have hx : (x : Fin 3 → ℝ) = fun i => (m i : ℝ) := funext fun i => (hm i).symm
    have h := hxS
    simp only [hS, Set.mem_ofPred_eq] at h
    rw [hx, qr_intCast] at h
    exact_mod_cast h

end ThreeSquares
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-
# Positive definite unimodular ternary forms

`exists_eq_transpose_mul`: a positive definite integral ternary quadratic form of determinant `1` is
equivalent to `x² + y² + z²`, i.e. its matrix is `Pᵀ P` for an integer matrix `P`. A vector `v₁`
with `q(v₁) = 1` exists by `exists_qf_lt_two`; applied to the form `q(x) + B(v₁, x)²` (determinant
`2`) it gives `v₂` with `q(v₂) = 1` and `B(v₁, v₂) = 0`; the vector `w = adj(A) (v₁ × v₂)` completes
an orthonormal basis.
-/


namespace ThreeSquares

open Matrix

theorem bf_symm {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A) (x y : Fin 3 → ℤ) :
    (x ⬝ᵥ (A *ᵥ y)) = (y ⬝ᵥ (A *ᵥ x)) := by
  obtain ⟨h10, h20, h21⟩ := symm_entries hA
  simp only [dotProduct, mulVec, Fin.sum_univ_three, h10, h20, h21]
  ring

theorem det_add_vecMulVec (A : Matrix (Fin 3) (Fin 3) ℤ) (c : Fin 3 → ℤ) :
    (A + vecMulVec c c).det = A.det + c ⬝ᵥ (adjugate A *ᵥ c) := by
  simp [det_fin_three, adjugate_fin_three, vecMulVec_apply, dotProduct, mulVec,
    Fin.sum_univ_three]
  ring

theorem cr_dot_left (u v : Fin 3 → ℤ) : u ⬝ᵥ ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0] = 0 := by
  simp [dotProduct, Fin.sum_univ_three]
  ring

theorem cr_dot_right (u v : Fin 3 → ℤ) : v ⬝ᵥ ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0] = 0 := by
  simp [dotProduct, Fin.sum_univ_three]
  ring

/-- `(v₁ × v₂)ᵀ adj(A) (v₁ × v₂)` is the Gram determinant of `v₁, v₂`. -/
theorem cr_adj_cr {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A) (v₁ v₂ : Fin 3 → ℤ) :
    ![v₁ 1 * v₂ 2 - v₁ 2 * v₂ 1, v₁ 2 * v₂ 0 - v₁ 0 * v₂ 2, v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0] ⬝ᵥ (adjugate A *ᵥ ![v₁ 1 * v₂ 2 - v₁ 2 * v₂ 1, v₁ 2 * v₂ 0 - v₁ 0 * v₂ 2, v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0]) = (v₁ ⬝ᵥ (A *ᵥ v₁)) * (v₂ ⬝ᵥ (A *ᵥ v₂)) - (v₁ ⬝ᵥ (A *ᵥ v₂)) ^ 2 := by
  obtain ⟨h10, h20, h21⟩ := symm_entries hA
  simp [adjugate_fin_three, dotProduct, mulVec, Fin.sum_univ_three, h10, h20, h21]
  ring

/-- `A (adj(A) u) = u` for `det A = 1`. -/
theorem mulVec_adjugate_mulVec {A : Matrix (Fin 3) (Fin 3) ℤ} (hdet : A.det = 1)
    (u : Fin 3 → ℤ) : A *ᵥ (adjugate A *ᵥ u) = u := by
  rw [mulVec_mulVec, mul_adjugate, hdet, one_smul, one_mulVec]

set_option maxHeartbeats 4000000 in
-- the construction of the orthonormal basis exceeds the default heartbeat budget
/-- **Unimodular ternary forms.** A positive definite integral ternary form of determinant `1` has
matrix `Pᵀ P` for an integer matrix `P`. -/
theorem exists_eq_transpose_mul {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A)
    (hpos : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < (x ⬝ᵥ (A *ᵥ x))) (hdet : A.det = 1) :
    ∃ P : Matrix (Fin 3) (Fin 3) ℤ, A = Pᵀ * P := by
  -- a vector of norm one
  obtain ⟨v₁, hv₁0, hv₁⟩ := exists_qf_lt_two hA hpos (by rw [hdet]; norm_num)
    (by rw [hdet]; norm_num)
  have hq₁ : (v₁ ⬝ᵥ (A *ᵥ v₁)) = 1 := by have := hpos v₁ hv₁0; omega
  -- a second one, orthogonal to the first
  set c := A *ᵥ v₁ with hc
  set A' := A + vecMulVec c c with hAeq
  have hA' : A'ᵀ = A' := by
    rw [hAeq, transpose_add, hA, transpose_vecMulVec]
  have hcx : ∀ x, c ⬝ᵥ x = (v₁ ⬝ᵥ (A *ᵥ x)) := by
    intro x
    rw [hc, bf_symm hA, dotProduct_comm]
  have hqA' : ∀ x, (x ⬝ᵥ (A' *ᵥ x)) = (x ⬝ᵥ (A *ᵥ x)) + (c ⬝ᵥ x) ^ 2 := by
    intro x
    simp [hAeq, dotProduct, mulVec, vecMulVec_apply,
      Fin.sum_univ_three]
    ring
  have hposA' : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < (x ⬝ᵥ (A' *ᵥ x)) := by
    intro x hx
    rw [hqA']
    have := hpos x hx
    positivity
  have hdetA' : A'.det = 2 := by
    rw [hAeq, det_add_vecMulVec, hdet, hc, mulVec_mulVec, adjugate_mul, hdet, one_smul,
      one_mulVec, dotProduct_comm, hq₁]
    norm_num
  obtain ⟨v₂, hv₂0, hv₂⟩ := exists_qf_lt_two hA' hposA' (by rw [hdetA']; norm_num)
    (by rw [hdetA'])
  rw [hqA'] at hv₂
  have hq₂pos := hpos v₂ hv₂0
  set t := (c ⬝ᵥ v₂) ^ 2 with ht
  have ht0 : 0 ≤ t := sq_nonneg _
  have hq₂ : (v₂ ⬝ᵥ (A *ᵥ v₂)) = 1 := by omega
  have hb₁₂ : (v₁ ⬝ᵥ (A *ᵥ v₂)) = 0 := by
    have : t = 0 := by omega
    rw [ht] at this
    rw [← hcx]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  -- the third vector
  set u := ![v₁ 1 * v₂ 2 - v₁ 2 * v₂ 1, v₁ 2 * v₂ 0 - v₁ 0 * v₂ 2, v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0] with hu
  set w := adjugate A *ᵥ u with hw
  have hAw : A *ᵥ w = u := mulVec_adjugate_mulVec hdet u
  have hbw : ∀ v, (v ⬝ᵥ (A *ᵥ w)) = v ⬝ᵥ u := by
    intro v; rw [hAw]
  have hw₁ : (v₁ ⬝ᵥ (A *ᵥ w)) = 0 := by rw [hbw, hu, cr_dot_left]
  have hw₂ : (v₂ ⬝ᵥ (A *ᵥ w)) = 0 := by rw [hbw, hu, cr_dot_right]
  have hqw : (w ⬝ᵥ (A *ᵥ w)) = 1 := by
    rw [hbw, hw, dotProduct_comm, hu, cr_adj_cr hA, hq₁, hq₂, hb₁₂]
    norm_num
  -- the basis matrix
  let cols : Fin 3 → Fin 3 → ℤ := ![v₁, v₂, w]
  let V : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j => cols j i
  have hentry : ∀ j k, (Vᵀ * A * V) j k = ((cols j) ⬝ᵥ (A *ᵥ (cols k))) := by
    intro j k
    simp only [V, Matrix.mul_apply, transpose_apply, of_apply, dotProduct, mulVec,
      Fin.sum_univ_three]
    ring
  have hgram : Vᵀ * A * V = 1 := by
    rw [hc] at hq₁
    ext j k
    rw [hentry]
    fin_cases j <;> fin_cases k <;>
      simp [cols, hq₁, hq₂, hqw, hb₁₂, hw₁, hw₂, bf_symm hA v₂ v₁,
        bf_symm hA w v₁, bf_symm hA w v₂]
  have hdetV : V.det * V.det = 1 := by
    have := congrArg Matrix.det hgram
    rw [det_mul, det_mul, det_transpose, hdet, det_one, mul_one] at this
    exact this
  have hunit : IsUnit V.det := isUnit_iff_exists_inv.mpr ⟨V.det, hdetV⟩
  refine ⟨V⁻¹, ?_⟩
  have hVP : V * V⁻¹ = 1 := mul_nonsing_inv V hunit
  calc A = (V * V⁻¹)ᵀ * A * (V * V⁻¹) := by rw [hVP, transpose_one, Matrix.one_mul, Matrix.mul_one]
    _ = (V⁻¹)ᵀ * (Vᵀ * A * V) * V⁻¹ := by
        rw [transpose_mul]; simp only [Matrix.mul_assoc]
    _ = (V⁻¹)ᵀ * V⁻¹ := by rw [hgram, Matrix.mul_one]

/-- The diagonal entries of a positive definite integral ternary form of determinant `1` are sums
of three squares. -/
theorem sum_three_sq_of_unimodular {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A)
    (hpos : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < (x ⬝ᵥ (A *ᵥ x))) (hdet : A.det = 1) (k : Fin 3) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = A k k := by
  obtain ⟨P, hP⟩ := exists_eq_transpose_mul hA hpos hdet
  refine ⟨P 0 k, P 1 k, P 2 k, ?_⟩
  rw [hP, Matrix.mul_apply, Fin.sum_univ_three]
  simp only [transpose_apply]
  ring

end ThreeSquares
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-
# A unimodular form representing `n`

`sum_three_sq_of_dvd`: if `a ≥ 1`, `d = a n − 1 > 0` and `d ∣ 1 + n b²`, then with
`c = (1 + n b²) / d` the matrix `[[a, b, 1], [b, c, 0], [1, 0, n]]` is positive definite of
determinant `1` (`a d q(x, y, z) = d (a x + b y + z)² + a y² + (b y − d z)²`), so its diagonal entry
`n` is a sum of three squares (`sum_three_sq_of_unimodular`).
-/


namespace ThreeSquares

open Matrix

set_option maxHeartbeats 4000000 in
-- the positivity argument for the explicit matrix exceeds the default heartbeat budget
theorem sum_three_sq_of_dvd (n : ℕ) {a b : ℤ} (ha : 0 < a) (hd : 0 < a * n - 1)
    (hdvd : a * n - 1 ∣ 1 + n * b ^ 2) : ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = n := by
  obtain ⟨c, hc⟩ := hdvd
  let A : Matrix (Fin 3) (Fin 3) ℤ := !![a, b, 1; b, c, 0; 1, 0, (n : ℤ)]
  have hA : Aᵀ = A := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hdet : A.det = 1 := by
    simp [A, det_fin_three]
    linear_combination -hc
  have hpos : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < (x ⬝ᵥ (A *ᵥ x)) := by
    intro x hx
    rw [qf_expand hA]
    simp only [A, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_two, empty_val',
      cons_val_fin_one]
    set d := a * n - 1 with hd_def
    have key : a * d * (a * x 0 ^ 2 + c * x 1 ^ 2 + (n : ℤ) * x 2 ^ 2 + 2 * b * x 0 * x 1 +
        2 * 1 * x 0 * x 2 + 2 * 0 * x 1 * x 2) =
        d * (a * x 0 + b * x 1 + x 2) ^ 2 + a * x 1 ^ 2 + (b * x 1 - d * x 2) ^ 2 := by
      rw [hd_def] at hc ⊢
      linear_combination (-(a * x 1 ^ 2)) * hc
    by_contra hQ
    push Not at hQ
    have had : 0 < a * d := mul_pos ha hd
    have hS : d * (a * x 0 + b * x 1 + x 2) ^ 2 + a * x 1 ^ 2 + (b * x 1 - d * x 2) ^ 2 ≤ 0 := by
      rw [← key]
      exact mul_nonpos_of_nonneg_of_nonpos had.le hQ
    have t1 : 0 ≤ d * (a * x 0 + b * x 1 + x 2) ^ 2 := by positivity
    have t2 : 0 ≤ a * x 1 ^ 2 := by positivity
    have t3 : 0 ≤ (b * x 1 - d * x 2) ^ 2 := by positivity
    have e2 : a * x 1 ^ 2 = 0 := by linarith
    have e3 : (b * x 1 - d * x 2) ^ 2 = 0 := by linarith
    have e1 : d * (a * x 0 + b * x 1 + x 2) ^ 2 = 0 := by linarith
    have hx1 : x 1 = 0 := by
      rcases mul_eq_zero.mp e2 with h | h
      · exact absurd h ha.ne'
      · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
    have hx2 : x 2 = 0 := by
      have h := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp e3
      rw [hx1, mul_zero, zero_sub, neg_eq_zero] at h
      rcases mul_eq_zero.mp h with h | h
      · exact absurd h hd.ne'
      · exact h
    have hx0 : x 0 = 0 := by
      rcases mul_eq_zero.mp e1 with h | h
      · exact absurd h hd.ne'
      · have h' := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
        rw [hx1, hx2, mul_zero, add_zero, add_zero] at h'
        rcases mul_eq_zero.mp h' with h'' | h''
        · exact absurd h'' ha.ne'
        · exact h''
    apply hx
    ext i
    fin_cases i
    · exact hx0
    · exact hx1
    · exact hx2
  obtain ⟨x, y, z, hxyz⟩ := sum_three_sq_of_unimodular hA hpos hdet 2
  exact ⟨x, y, z, by rw [hxyz]; rfl⟩

end ThreeSquares
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-
# The parameters of the unimodular form

`exists_param`: for `n ≢ 0 (mod 4)` and `n ≢ 7 (mod 8)` there are `a ≥ 1` and `b` with
`a n − 1 > 0` and `a n − 1 ∣ 1 + n b²`. Take a prime `p` in a suitable residue class modulo `4n`
(Dirichlet's theorem, `Nat.forall_exists_prime_gt_and_zmodEq`) so that `n ∣ p + 1` (respectively
`n ∣ 2p + 1`) and `−n` is a square modulo `p` (quadratic reciprocity for the Jacobi symbol); then
`a n − 1 = p` (respectively `2p`).
-/


namespace ThreeSquares

/-- `n` is a unit modulo a prime `p` when `n ∣ s p + 1`. -/
theorem natCast_ne_zero_of_dvd {n p : ℕ} (hp : p.Prime) {s : ℤ} (hs : (n : ℤ) ∣ s * p + 1) :
    (n : ZMod p) ≠ 0 := by
  intro h
  have h1 : (p : ℤ) ∣ n := (ZMod.intCast_zmod_eq_zero_iff_dvd (n : ℤ) p).mp (by exact_mod_cast h)
  have h2 : (p : ℤ) ∣ 1 := by
    have := dvd_trans h1 hs
    have h3 : (p : ℤ) ∣ s * p + 1 - s * p := dvd_sub this (dvd_mul_left _ _)
    simpa using h3
  have := Int.eq_one_of_dvd_one (by positivity) h2
  exact hp.one_lt.ne' (by exact_mod_cast this)

/-- A square root of `−n⁻¹` modulo a prime `p` with `p ∤ n` and `J(−n | p) = 1`. -/
theorem exists_b_of_prime {n p : ℕ} (hp : p.Prime) (hn0 : (n : ZMod p) ≠ 0)
    (hJ : jacobiSym (-(n : ℤ)) p = 1) : ∃ b : ℤ, (p : ℤ) ∣ 1 + n * b ^ 2 := by
  have := Fact.mk hp
  obtain ⟨r, hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one hJ
  have hr' : r * r = -(n : ZMod p) := by rw [← hr]; push_cast; ring
  set t : ZMod p := r * (n : ZMod p)⁻¹
  have ht : 1 + (n : ZMod p) * t ^ 2 = 0 := by
    calc 1 + (n : ZMod p) * t ^ 2 = 1 + (r * r) * ((n : ZMod p) * (n : ZMod p)⁻¹) *
          (n : ZMod p)⁻¹ := by simp only [t]; ring
      _ = 0 := by rw [hr', mul_inv_cancel₀ hn0, mul_one, neg_mul, mul_inv_cancel₀ hn0]; ring
  refine ⟨(t.val : ℤ), ?_⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  push_cast
  rw [ZMod.natCast_val, ZMod.cast_id', id]
  exact ht

/-- The parameters from a prime `p` with `n ∣ p + 1` and `J(−n | p) = 1`. -/
theorem param_of_prime {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hnp : (n : ℤ) ∣ p + 1)
    (hJ : jacobiSym (-(n : ℤ)) p = 1) :
    ∃ a b : ℤ, 0 < a ∧ 0 < a * n - 1 ∧ a * n - 1 ∣ 1 + n * b ^ 2 := by
  obtain ⟨a, ha⟩ := hnp
  obtain ⟨b, hb⟩ := exists_b_of_prime hp
    (natCast_ne_zero_of_dvd hp (s := 1) ⟨a, by rw [one_mul]; exact ha⟩) hJ
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hn0 : (0 : ℤ) < n := by exact_mod_cast hn
  have hapos : 0 < a := by
    by_contra h
    push Not at h
    have : (n : ℤ) * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn0.le h
    linarith
  have hd : a * n - 1 = p := by linarith
  exact ⟨a, b, hapos, by rw [hd]; exact hp0, by rw [hd]; exact hb⟩

theorem prime_odd_of_mod_four {p : ℕ} (hp4 : p % 4 = 1) : Odd p :=
  Nat.odd_iff.mpr (by omega)

/-- **Case `n ≡ 1 (mod 4)`.** -/
theorem param_one_mod_four {n : ℕ} (hn : n % 4 = 1) :
    ∃ a b : ℤ, 0 < a ∧ 0 < a * n - 1 ∧ a * n - 1 ∣ 1 + n * b ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 1 := ⟨n / 4, by omega⟩
  have hcop : IsCoprime (2 * ((4 * k + 1 : ℕ) : ℤ) - 1) ((4 * (4 * k + 1) : ℕ) : ℤ) :=
    ⟨2 * ((4 * k + 1 : ℕ) : ℤ) - 1, -(4 * (k : ℤ)), by push_cast; ring⟩
  obtain ⟨p, -, hp, hpmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  have hdvd : ((4 * (4 * k + 1) : ℕ) : ℤ) ∣ p - (2 * ((4 * k + 1 : ℕ) : ℤ) - 1) :=
    (Int.ModEq.dvd hpmod.symm)
  push_cast at hdvd
  have hnp : ((4 * k + 1 : ℕ) : ℤ) ∣ p + 1 := by
    obtain ⟨m, hm⟩ := hdvd
    exact ⟨4 * m + 2, by push_cast; linarith⟩
  have hp4 : p % 4 = 1 := by
    obtain ⟨m, hm⟩ := hdvd
    have h' : (p : ℤ) = 8 * k + 1 + 4 * ((4 * k + 1) * m) := by linarith
    have : (p : ℤ) % 4 = 1 := by omega
    omega
  refine param_of_prime (by omega) hp hnp ?_
  rw [show -(((4 * k + 1 : ℕ) : ℤ)) = -1 * ((4 * k + 1 : ℕ) : ℤ) by ring, jacobiSym.mul_left,
    jacobiSym.at_neg_one (prime_odd_of_mod_four hp4), ZMod.χ₄_nat_one_mod_four hp4, one_mul,
    ← jacobiSym.quadratic_reciprocity_one_mod_four hp4 (Nat.odd_iff.mpr (by omega))]
  have hmod : (p : ℤ) % ((4 * k + 1 : ℕ) : ℤ) = (-1) % ((4 * k + 1 : ℕ) : ℤ) := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    apply Int.emod_eq_zero_of_dvd
    simpa using hnp
  rw [jacobiSym.mod_left' hmod, jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),
    ZMod.χ₄_nat_one_mod_four (by omega)]

/-- **Case `n ≡ 2 (mod 4)`.** -/
theorem param_two_mod_four {n : ℕ} (hn : n % 4 = 2) :
    ∃ a b : ℤ, 0 < a ∧ 0 < a * n - 1 ∧ a * n - 1 ∣ 1 + n * b ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 2 := ⟨n / 4, by omega⟩
  have hcop : IsCoprime (((4 * k + 2 : ℕ) : ℤ) - 1) ((4 * (4 * k + 2) : ℕ) : ℤ) :=
    ⟨((4 * k + 2 : ℕ) : ℤ) - 1, -(k : ℤ), by push_cast; ring⟩
  obtain ⟨p, -, hp, hpmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  have hdvd : ((4 * (4 * k + 2) : ℕ) : ℤ) ∣ p - (((4 * k + 2 : ℕ) : ℤ) - 1) :=
    (Int.ModEq.dvd hpmod.symm)
  push_cast at hdvd
  obtain ⟨m, hm⟩ := hdvd
  have hnp : ((4 * k + 2 : ℕ) : ℤ) ∣ p + 1 := ⟨4 * m + 1, by push_cast; linarith⟩
  have hp8 : (p : ℤ) % 8 = (4 * k + 1) % 8 := by
    have h' : (p : ℤ) = 4 * k + 1 + 8 * ((2 * k + 1) * m) := by linarith
    omega
  have hp4 : p % 4 = 1 := by omega
  -- `n = 2 (2k + 1)`
  have hm' : ((2 * k + 1 : ℕ) : ℤ) ∣ p + 1 := by
    obtain ⟨t, ht⟩ := hnp
    exact ⟨2 * t, by push_cast at ht ⊢; linarith⟩
  refine param_of_prime (by omega) hp hnp ?_
  rw [show -(((4 * k + 2 : ℕ) : ℤ)) = -1 * (2 * ((2 * k + 1 : ℕ) : ℤ)) by push_cast; ring,
    jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.at_neg_one (prime_odd_of_mod_four hp4),
    ZMod.χ₄_nat_one_mod_four hp4, one_mul, jacobiSym.at_two (prime_odd_of_mod_four hp4),
    ← jacobiSym.quadratic_reciprocity_one_mod_four hp4 (Nat.odd_iff.mpr (by omega))]
  have hmod : (p : ℤ) % ((2 * k + 1 : ℕ) : ℤ) = (-1) % ((2 * k + 1 : ℕ) : ℤ) := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    apply Int.emod_eq_zero_of_dvd
    simpa using hm'
  rw [jacobiSym.mod_left' hmod, jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),
    ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₄_nat_eq_if_mod_four]
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have h1 : p % 8 = 1 := by omega
    simp [h1, show p % 2 = 1 by omega, show (2 * (j + j) + 1) % 4 = 1 by omega]
  · have h5 : p % 8 = 5 := by omega
    simp [h5, show p % 2 = 1 by omega, show (2 * (2 * j + 1) + 1) % 4 = 3 by omega]

/-- **Case `n ≡ 3 (mod 8)`.** -/
theorem param_three_mod_eight {n : ℕ} (hn : n % 8 = 3) :
    ∃ a b : ℤ, 0 < a ∧ 0 < a * n - 1 ∧ a * n - 1 ∣ 1 + n * b ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 8 * k + 3 := ⟨n / 8, by omega⟩
  have hcop : IsCoprime ((4 * k + 1 : ℕ) : ℤ) ((4 * (8 * k + 3) : ℕ) : ℤ) :=
    ⟨8 * (k : ℤ) + 1, -(k : ℤ), by push_cast; ring⟩
  obtain ⟨q, hq2, hq, hqmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq 2 (by omega) hcop
  have hdvd : ((4 * (8 * k + 3) : ℕ) : ℤ) ∣ q - ((4 * k + 1 : ℕ) : ℤ) :=
    (Int.ModEq.dvd hqmod.symm)
  push_cast at hdvd
  obtain ⟨m, hm⟩ := hdvd
  have hq4 : q % 4 = 1 := by
    have h' : (q : ℤ) = 4 * k + 1 + 4 * ((8 * k + 3) * m) := by linarith
    have : (q : ℤ) % 4 = 1 := by omega
    omega
  have hnq : ((8 * k + 3 : ℕ) : ℤ) ∣ 2 * q + 1 := ⟨8 * m + 1, by push_cast; linarith⟩
  -- `J(−n | q) = 1`
  have hJ : jacobiSym (-(((8 * k + 3 : ℕ) : ℤ))) q = 1 := by
    have hn_odd : Odd (8 * k + 3) := Nat.odd_iff.mpr (by omega)
    rw [show -(((8 * k + 3 : ℕ) : ℤ)) = -1 * ((8 * k + 3 : ℕ) : ℤ) by ring, jacobiSym.mul_left,
      jacobiSym.at_neg_one (prime_odd_of_mod_four hq4), ZMod.χ₄_nat_one_mod_four hq4, one_mul,
      ← jacobiSym.quadratic_reciprocity_one_mod_four hq4 hn_odd]
    have hmod : (q : ℤ) % ((8 * k + 3 : ℕ) : ℤ) =
        ((4 * k + 1 : ℕ) : ℤ) % ((8 * k + 3 : ℕ) : ℤ) := by
      apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      apply Int.emod_eq_zero_of_dvd
      exact ⟨4 * m, by push_cast; linarith⟩
    rw [jacobiSym.mod_left' hmod]
    -- `J(2 | n) J((n − 1)/2 | n) = J(−1 | n)`
    have h2 : jacobiSym 2 (8 * k + 3) = -1 := by
      rw [jacobiSym.at_two hn_odd, ZMod.χ₈_nat_eq_if_mod_eight]
      simp [show (8 * k + 3) % 2 = 1 by omega, show (8 * k + 3) % 8 = 3 by omega]
    have hm1 : jacobiSym (-1) (8 * k + 3) = -1 := by
      rw [jacobiSym.at_neg_one hn_odd, ZMod.χ₄_nat_three_mod_four (by omega)]
    have hprod : jacobiSym 2 (8 * k + 3) * jacobiSym ((4 * k + 1 : ℕ) : ℤ) (8 * k + 3) =
        jacobiSym (-1) (8 * k + 3) := by
      rw [← jacobiSym.mul_left]
      apply jacobiSym.mod_left'
      apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      apply Int.emod_eq_zero_of_dvd
      exact ⟨1, by push_cast; ring⟩
    rw [h2, hm1] at hprod
    linarith
  -- a root modulo `q`, made odd
  obtain ⟨b₀, hb₀⟩ := exists_b_of_prime hq
    (natCast_ne_zero_of_dvd hq (s := 2) (by simpa [mul_comm] using hnq)) hJ
  have hq_odd : Odd (q : ℤ) := by
    have : Odd q := prime_odd_of_mod_four hq4
    exact_mod_cast this
  obtain ⟨b, hb_odd, hqb⟩ : ∃ b : ℤ, Odd b ∧ (q : ℤ) ∣ 1 + ((8 * k + 3 : ℕ) : ℤ) * b ^ 2 := by
    rcases Int.even_or_odd b₀ with hb | hb
    · refine ⟨b₀ + q, hb.add_odd hq_odd, ?_⟩
      have : 1 + ((8 * k + 3 : ℕ) : ℤ) * (b₀ + q) ^ 2 =
          (1 + ((8 * k + 3 : ℕ) : ℤ) * b₀ ^ 2) + q * (((8 * k + 3 : ℕ) : ℤ) * (2 * b₀ + q)) := by
        ring
      rw [this]
      exact dvd_add hb₀ (dvd_mul_right _ _)
    · exact ⟨b₀, hb, hb₀⟩
  have hn_odd : Odd (((8 * k + 3 : ℕ) : ℤ)) := ⟨4 * k + 1, by push_cast; ring⟩
  have h2b : (2 : ℤ) ∣ 1 + ((8 * k + 3 : ℕ) : ℤ) * b ^ 2 :=
    even_iff_two_dvd.mp (odd_one.add_odd (hn_odd.mul (hb_odd.pow)))
  have hcop2 : IsCoprime (2 : ℤ) q := by
    obtain ⟨j, hj⟩ := hq_odd
    exact ⟨-j, 1, by rw [hj]; ring⟩
  have h2q : (2 * q : ℤ) ∣ 1 + ((8 * k + 3 : ℕ) : ℤ) * b ^ 2 := IsCoprime.mul_dvd hcop2 h2b hqb
  obtain ⟨a, ha⟩ := hnq
  have hq0 : (0 : ℤ) < q := by exact_mod_cast hq.pos
  have hn0 : (0 : ℤ) < ((8 * k + 3 : ℕ) : ℤ) := by positivity
  have hapos : 0 < a := by
    by_contra h
    push Not at h
    have : ((8 * k + 3 : ℕ) : ℤ) * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn0.le h
    linarith
  have hd : a * ((8 * k + 3 : ℕ) : ℤ) - 1 = 2 * q := by linarith
  exact ⟨a, b, hapos, by rw [hd]; positivity, by rw [hd]; exact h2q⟩

/-- **The parameters.** For `n ≢ 0 (mod 4)` and `n ≢ 7 (mod 8)`. -/
theorem exists_param {n : ℕ} (hn4 : n % 4 ≠ 0) (hn8 : n % 8 ≠ 7) :
    ∃ a b : ℤ, 0 < a ∧ 0 < a * n - 1 ∧ a * n - 1 ∣ 1 + n * b ^ 2 := by
  rcases (by omega : n % 4 = 1 ∨ n % 4 = 2 ∨ n % 8 = 3) with h | h | h
  · exact param_one_mod_four h
  · exact param_two_mod_four h
  · exact param_three_mod_eight h

end ThreeSquares
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-
# The three squares theorem

**Gauss–Legendre.** A natural number is a sum of three squares if and only if it is not of the form
`4^a (8 b + 7)` (`sum_three_sq_iff`). Necessity: squares are `0, 1, 4 (mod 8)`, and a sum of three
squares divisible by `4` has all three terms even. Sufficiency: remove factors `4`, then use the
unimodular form of `ThreeSquaresLib.Construct` with the parameters of `ThreeSquaresLib.Arith`.
-/


namespace ThreeSquares

theorem sum_three_sq_emod_eight_ne_seven (x y z : ℤ) : (x ^ 2 + y ^ 2 + z ^ 2) % 8 ≠ 7 := by
  have key : ∀ a b c : ZMod 8, a ^ 2 + b ^ 2 + c ^ 2 ≠ 7 := by decide
  intro h
  apply key x y z
  have h' : ((x ^ 2 + y ^ 2 + z ^ 2 : ℤ) : ZMod 8) = ((7 : ℤ) : ZMod 8) := by
    rw [ZMod.intCast_eq_intCast_iff']
    simpa using h
  push_cast at h'
  exact h'

theorem even_of_sum_three_sq_four_dvd {x y z : ℤ} (h : 4 ∣ x ^ 2 + y ^ 2 + z ^ 2) :
    2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z := by
  have key : ∀ a b c : ZMod 4, a ^ 2 + b ^ 2 + c ^ 2 = 0 →
      (a = 0 ∨ a = 2) ∧ (b = 0 ∨ b = 2) ∧ (c = 0 ∨ c = 2) := by decide
  have h0 : ((x ^ 2 + y ^ 2 + z ^ 2 : ℤ) : ZMod 4) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr (by exact_mod_cast h)
  push_cast at h0
  have even_of : ∀ w : ℤ, ((w : ZMod 4) = 0 ∨ (w : ZMod 4) = 2) → 2 ∣ w := by
    intro w hw
    rcases hw with hw | hw
    · have : (4 : ℤ) ∣ w := (ZMod.intCast_zmod_eq_zero_iff_dvd w 4).mp hw
      exact dvd_trans (by norm_num) this
    · have hw' : ((w - 2 : ℤ) : ZMod 4) = 0 := by push_cast; rw [hw]; ring
      have : (4 : ℤ) ∣ w - 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hw'
      have : (2 : ℤ) ∣ w - 2 := dvd_trans (by norm_num) this
      have := dvd_add this (dvd_refl (2 : ℤ))
      simpa using this
  obtain ⟨hx, hy, hz⟩ := key _ _ _ h0
  exact ⟨even_of x hx, even_of y hy, even_of z hz⟩

/-- **Necessity.** No number of the form `4^a (8 b + 7)` is a sum of three squares. -/
theorem not_sum_three_sq (a b : ℕ) :
    ∀ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 ≠ 4 ^ a * (8 * b + 7) := by
  induction a with
  | zero =>
    intro x y z h
    apply sum_three_sq_emod_eight_ne_seven x y z
    rw [h]
    omega
  | succ a ih =>
    intro x y z h
    have h4 : (4 : ℤ) ∣ x ^ 2 + y ^ 2 + z ^ 2 := by
      rw [h]; exact ⟨4 ^ a * (8 * b + 7), by ring⟩
    obtain ⟨⟨x', rfl⟩, ⟨y', rfl⟩, ⟨z', rfl⟩⟩ := even_of_sum_three_sq_four_dvd h4
    apply ih x' y' z'
    have : 4 * (x' ^ 2 + y' ^ 2 + z' ^ 2) = 4 * (4 ^ a * (8 * b + 7)) := by
      rw [← mul_assoc, ← pow_succ']
      linarith [h]
    linarith

/-- **Sufficiency.** A natural number not of the form `4^a (8 b + 7)` is a sum of three squares. -/
theorem sum_three_sq_of_not (n : ℕ) (h : ¬ ∃ a b : ℕ, n = 4 ^ a * (8 * b + 7)) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, 0, 0, by norm_num⟩
    by_cases h4 : n % 4 = 0
    · obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m := ⟨n / 4, by omega⟩
      have hm : ¬ ∃ a b : ℕ, m = 4 ^ a * (8 * b + 7) := by
        rintro ⟨a, b, rfl⟩
        exact h ⟨a + 1, b, by ring⟩
      obtain ⟨x, y, z, hxyz⟩ := ih m (by omega) hm
      exact ⟨2 * x, 2 * y, 2 * z, by push_cast; rw [← hxyz]; ring⟩
    · have h8 : n % 8 ≠ 7 := by
        intro h8
        exact h ⟨0, n / 8, by omega⟩
      obtain ⟨a, b, ha, hd, hdvd⟩ := exists_param h4 h8
      exact sum_three_sq_of_dvd n ha hd hdvd

/-- **The three squares theorem (Gauss–Legendre).** -/
theorem sum_three_sq_iff (n : ℕ) :
    (∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n) ↔ ¬ ∃ a b : ℕ, n = 4 ^ a * (8 * b + 7) := by
  constructor
  · rintro ⟨x, y, z, hxyz⟩ ⟨a, b, rfl⟩
    exact not_sum_three_sq a b x y z (by exact_mod_cast hxyz)
  · intro h
    obtain ⟨x, y, z, hxyz⟩ := sum_three_sq_of_not n h
    refine ⟨x.natAbs, y.natAbs, z.natAbs, ?_⟩
    have : ((x.natAbs ^ 2 + y.natAbs ^ 2 + z.natAbs ^ 2 : ℕ) : ℤ) = n := by
      push_cast
      rw [sq_abs, sq_abs, sq_abs]
      exact hxyz
    exact_mod_cast this

end ThreeSquares

/- Each row (w,x,y,z,t,s) exhibits the four coordinates, a square root
of w(3x+7y+10z), and a square root of one coordinate. The kernel checks
every equality at each index. -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private lemma small8 (n : ℕ) (hn : n < 512) :
    ∃ w x y z : ℕ, 8*n+7 = 2*w^2+x^2+y^2+z^2 ∧
      IsSquare (w*(3*x+7*y+10*z)) ∧
      (IsSquare w ∨ IsSquare x ∨ IsSquare y ∨ IsSquare z) := by
  let rows : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
    (1,2,0,1,4,1), (1,2,0,3,6,1), (1,4,2,1,6,1), (1,0,2,5,8,1), (1,6,1,0,5,1),
    (1,0,3,6,9,1), (1,4,6,1,8,1), (3,6,0,3,12,0), (1,4,7,2,9,1), (3,5,0,6,15,0),
    (1,7,0,6,9,1), (1,2,5,8,11,1), (1,4,7,6,11,1), (1,0,3,10,11,1), (1,6,9,0,9,1),
    (7,3,2,4,21,2), (1,4,6,9,12,1), (1,2,4,11,12,1), (1,2,12,1,10,1), (3,4,5,10,21,2),
    (9,2,0,1,12,3), (1,0,2,13,12,1), (7,0,6,7,28,0), (1,8,10,5,12,1), (1,14,1,0,7,1),
    (1,13,6,0,9,1), (3,0,1,14,21,0), (1,13,6,4,11,1), (9,4,7,2,27,3), (3,3,14,4,21,2),
    (7,12,1,2,21,1), (1,10,12,3,12,1), (5,14,4,1,20,2), (1,8,6,13,14,1), (1,6,4,15,14,1),
    (1,10,8,11,14,1), (1,15,8,2,11,1), (3,5,16,2,21,4), (1,4,2,17,14,1), (7,0,5,14,35,0),
    (1,12,10,9,14,1), (9,0,2,13,36,3), (1,1,18,4,13,1), (3,18,3,0,15,0), (9,14,1,0,21,3),
    (1,2,0,19,14,1), (1,0,18,7,14,1), (1,10,5,16,15,1), (1,12,7,14,15,1), (1,8,3,18,15,1),
    (1,18,0,9,12,1), (1,3,20,2,13,1), (1,14,9,12,15,1), (1,2,20,5,14,1), (1,6,1,20,15,1),
    (3,16,2,13,24,4), (1,10,8,17,16,1), (1,8,6,19,16,1), (1,12,10,15,16,1), (1,16,11,10,15,1),
    (1,20,7,6,13,1), (1,0,18,13,16,1), (7,4,10,17,42,2), (1,4,22,3,14,1), (3,1,20,10,27,1),
    (1,2,20,11,16,1), (3,20,6,9,24,3), (9,10,5,16,45,3), (1,4,2,23,16,1), (1,18,13,8,15,1),
    (9,18,0,9,36,3), (1,16,14,11,16,1), (1,1,18,16,17,1), (1,18,16,3,14,1), (3,6,16,17,30,4),
    (1,3,20,14,17,1), (1,6,24,1,14,1), (1,21,6,12,15,1), (1,2,0,25,16,1), (9,16,11,10,45,3),
    (3,0,10,23,30,0), (1,5,22,12,17,1), (1,6,24,7,16,1), (9,4,22,3,42,3), (13,2,16,9,52,4),
    (1,10,12,21,18,1), (1,1,26,4,15,1), (1,12,14,19,18,1), (9,4,2,23,48,3), (7,16,2,19,42,4),
    (1,6,8,25,18,1), (7,14,0,21,42,0), (1,14,16,17,18,1), (1,16,3,22,17,1), (3,7,26,4,27,2),
    (1,8,26,5,16,1), (1,0,22,17,18,1), (1,4,6,27,18,1), (1,22,17,4,15,1), (1,3,28,2,15,1),
    (1,2,24,15,18,1), (9,5,22,12,51,3), (1,9,26,8,17,1), (1,0,27,10,17,1), (5,17,22,4,35,2),
    (1,10,13,24,19,1), (1,12,15,22,19,1), (1,2,4,29,18,1), (1,24,2,17,16,1), (3,4,13,26,33,2),
    (1,14,17,20,19,1), (1,10,28,3,16,1), (1,6,9,28,19,1), (1,2,29,8,17,1), (1,26,4,15,16,1),
    (1,5,30,0,15,1), (9,0,22,17,54,3), (1,6,28,11,18,1), (9,22,17,4,45,3), (9,3,28,2,45,3),
    (1,0,2,31,18,1), (5,30,5,0,25,0), (5,26,1,16,35,1), (1,13,6,28,19,1), (3,0,9,30,33,0),
    (1,20,22,11,18,1), (1,4,31,6,17,1), (1,6,16,27,20,1), (1,10,20,23,20,1), (1,11,4,30,19,1),
    (1,8,30,9,18,1), (1,2,5,32,19,1), (5,16,26,9,40,4), (1,12,22,21,20,1), (3,9,28,14,33,3),
    (1,13,30,4,17,1), (3,16,25,14,33,4), (1,26,8,19,18,1), (1,2,12,31,20,1), (1,26,21,0,15,1),
    (1,20,23,14,19,1), (1,14,24,19,20,1), (1,6,33,4,17,1), (5,26,16,13,40,4), (5,2,32,9,40,3),
    (1,0,3,34,19,1), (1,10,32,7,18,1), (9,6,16,27,60,3), (1,0,10,33,20,1), (9,11,4,30,57,3),
    (1,7,0,34,19,1), (3,4,34,5,30,2), (1,16,26,17,20,1), (1,18,8,29,20,1), (3,14,20,25,36,5),
    (5,34,4,5,30,2), (1,15,32,2,17,1), (1,0,30,19,20,1), (1,12,15,30,21,1), (3,35,6,0,21,0),
    (3,16,22,23,36,4), (1,8,35,2,17,1), (1,1,34,12,19,1), (15,29,4,2,45,2), (1,2,32,17,20,1),
    (1,12,34,5,18,1), (1,18,28,15,20,1), (1,8,11,34,21,1), (1,34,12,7,16,1), (3,4,10,35,36,2),
    (3,36,2,7,24,6), (1,12,2,35,20,1), (5,1,6,36,45,1), (1,32,14,13,18,1), (1,4,34,15,20,1),
    (1,3,36,10,19,1), (1,6,9,36,21,1), (1,21,14,28,21,1), (5,30,20,9,40,3), (3,36,5,10,27,6),
    (1,15,8,34,21,1), (1,38,0,3,12,1), (1,23,16,26,21,1), (1,10,0,37,20,1), (3,34,4,17,30,2),
    (1,26,28,5,18,1), (9,18,28,15,60,3), (1,6,36,13,20,1), (1,4,7,38,21,1), (1,36,14,5,16,1),
    (1,25,18,24,21,1), (1,4,26,29,22,1), (1,2,24,31,22,1), (1,6,28,27,22,1), (1,1,34,20,21,1),
    (1,12,14,35,22,1), (1,0,22,33,22,1), (1,11,4,38,21,1), (1,8,30,25,22,1), (27,4,5,10,63,2),
    (1,40,2,1,12,1), (1,10,12,37,22,1), (3,28,14,25,36,5), (1,2,5,40,21,1), (1,31,24,10,19,1),
    (3,16,2,37,36,4), (1,10,32,23,22,1), (9,6,36,13,60,3), (5,36,6,17,40,6), (5,38,13,4,35,2),
    (1,7,40,6,19,1), (1,28,30,3,18,1), (1,16,38,1,18,1), (1,38,16,3,16,1), (3,16,17,34,39,4),
    (1,5,38,16,21,1), (1,32,22,15,20,1), (1,12,34,21,22,1), (5,10,40,1,40,1), (7,2,36,19,56,6),
    (9,40,2,1,36,3), (1,0,3,42,21,1), (1,6,8,41,22,1), (3,42,3,0,21,0), (9,31,24,10,57,3),
    (1,5,22,36,23,1), (1,7,0,42,21,1), (3,36,5,22,33,6), (1,33,26,8,19,1), (3,19,38,4,33,2),
    (1,7,40,14,21,1), (1,3,20,38,23,1), (1,9,42,4,19,1), (1,2,29,32,23,1), (1,4,31,30,23,1),
    (1,0,27,34,23,1), (1,38,20,7,18,1), (1,4,6,43,22,1), (1,6,33,28,23,1), (3,42,11,4,27,2),
    (1,1,18,40,23,1), (1,42,0,13,16,1), (1,2,44,1,18,1), (5,36,11,22,45,6), (1,12,42,7,20,1),
    (1,8,35,26,23,1), (1,28,10,33,22,1), (1,24,6,37,22,1), (1,9,42,12,21,1), (5,0,10,43,50,0),
    (1,30,12,31,22,1), (9,3,20,38,69,3), (1,17,34,24,23,1), (5,36,26,3,40,6), (1,38,8,23,20,1),
    (1,0,43,14,21,1), (7,36,25,6,49,6), (1,11,44,2,19,1), (1,38,25,0,17,1), (13,2,36,21,78,6),
    (1,20,2,41,22,1), (1,36,26,11,20,1), (5,42,17,0,35,0), (1,8,26,37,24,1), (3,16,42,9,36,4),
    (1,0,42,19,22,1), (1,6,24,39,24,1), (1,19,36,22,23,1), (1,12,39,22,23,1), (1,11,44,10,21,1),
    (1,22,9,40,23,1), (1,2,45,12,21,1), (1,4,22,41,24,1), (1,42,5,20,19,1), (1,44,6,15,18,1),
    (1,35,28,14,21,1), (1,0,2,47,22,1), (7,36,10,27,56,6), (1,2,44,17,22,1), (25,13,6,28,95,5),
    (1,20,18,39,24,1), (1,2,20,43,24,1), (1,18,16,41,24,1), (1,42,12,19,20,1), (1,14,41,20,23,1),
    (1,13,46,0,19,1), (3,30,36,9,36,6), (1,16,14,43,24,1), (1,38,28,9,20,1), (3,38,4,29,36,2),
    (1,4,47,10,21,1), (1,20,42,13,22,1), (1,26,24,33,24,1), (1,0,18,45,24,1), (1,4,46,15,22,1),
    (1,14,12,45,24,1), (1,38,20,23,22,1), (1,16,3,46,23,1), (1,48,6,7,16,1), (3,0,34,35,42,0),
    (1,0,38,31,24,1), (1,37,30,12,21,1), (1,28,26,31,24,1), (1,16,43,18,23,1), (1,6,49,0,19,1),
    (1,2,40,29,24,1), (1,12,10,47,24,1), (5,21,26,36,55,6), (1,20,38,25,24,1), (1,29,6,40,23,1),
    (1,33,10,36,23,1), (9,20,42,13,66,3), (1,6,49,8,21,1), (1,4,42,27,24,1), (1,7,32,38,25,1),
    (1,0,50,5,20,1), (1,9,34,36,25,1), (1,22,44,11,22,1), (1,39,32,2,19,1), (1,3,28,42,25,1),
    (1,10,8,49,24,1), (1,11,36,34,25,1), (3,4,50,7,36,2), (1,34,37,8,21,1), (1,6,44,25,24,1),
    (1,18,45,16,23,1), (1,1,26,44,25,1), (1,34,36,13,22,1), (1,18,48,1,20,1), (1,13,38,32,25,1),
    (1,23,0,46,23,1), (1,32,30,27,24,1), (1,44,7,26,21,1), (1,0,35,38,25,1), (1,39,16,30,23,1),
    (1,8,50,11,22,1), (1,4,39,34,25,1), (1,8,6,51,24,1), (1,8,46,23,24,1), (1,2,52,3,20,1),
    (1,15,40,30,25,1), (9,11,36,34,75,3), (1,6,41,32,25,1), (9,34,37,8,63,3), (1,28,23,38,25,1),
    (9,18,45,16,69,3), (1,24,46,9,22,1), (1,24,42,21,24,1), (1,32,42,1,20,1), (1,18,13,48,25,1),
    (1,17,50,4,21,1), (1,8,43,30,25,1), (1,30,25,36,25,1), (1,40,2,35,22,1), (1,17,42,28,25,1),
    (1,10,48,21,24,1), (1,36,39,6,21,1), (1,6,4,53,24,1), (1,42,4,33,22,1), (1,16,11,50,25,1),
    (1,10,52,9,22,1), (1,12,30,43,26,1), (1,14,32,41,26,1), (1,10,28,45,26,1), (1,54,1,0,13,1),
    (1,10,53,4,21,1), (1,4,54,1,20,1), (1,51,4,18,19,1), (1,8,26,47,26,1), (9,18,13,48,75,3),
    (9,17,50,4,63,3), (1,19,44,26,25,1), (1,14,9,52,25,1), (1,18,36,37,26,1), (1,54,9,0,15,1),
    (1,12,50,19,24,1), (1,6,24,49,26,1), (1,34,29,32,25,1), (1,12,47,26,25,1), (9,16,11,50,75,3),
    (1,4,2,55,24,1), (9,12,30,43,78,3), (1,54,1,12,17,1), (1,19,52,2,21,1), (3,1,36,42,45,1),
    (1,22,0,51,24,1), (1,22,20,47,26,1), (1,4,22,51,26,1), (1,12,7,54,25,1), (25,2,29,32,115,5),
    (1,0,38,41,26,1), (1,21,46,24,25,1), (1,28,26,41,26,1), (1,4,42,37,26,1), (1,36,31,30,25,1),
    (9,12,50,19,72,3), (1,12,55,2,21,1), (1,18,16,51,26,1), (1,14,52,17,24,1), (1,6,44,35,26,1),
    (1,30,28,39,26,1), (1,2,20,53,26,1), (1,44,31,18,23,1), (5,36,11,42,55,6), (1,52,2,23,20,1),
    (1,56,3,10,17,1), (1,2,0,57,24,1), (1,10,5,56,25,1), (1,8,46,33,26,1), (1,24,51,10,23,1),
    (1,55,8,14,19,1), (1,19,4,54,25,1), (1,24,42,31,26,1), (1,28,50,5,22,1), (1,23,48,22,25,1),
    (17,16,42,27,102,4), (7,44,25,26,63,5), (1,16,51,22,25,1), (1,0,18,55,26,1), (1,14,56,5,22,1),
    (1,10,48,31,26,1), (1,13,30,48,27,1), (1,17,34,44,27,1), (25,19,36,22,115,5), (1,16,54,15,24,1),
    (1,8,35,46,27,1), (1,40,42,7,22,1), (1,19,36,42,27,1), (1,6,33,48,27,1), (1,8,3,58,25,1),
    (1,14,57,0,21,1), (1,26,44,29,26,1), (1,9,26,52,27,1), (1,56,18,3,18,1), (1,4,31,50,27,1),
    (1,12,50,29,26,1), (1,12,10,57,26,1), (1,40,35,26,25,1), (1,1,58,12,23,1), (3,36,21,42,45,6),
    (1,25,50,20,25,1), (1,18,53,20,25,1), (1,7,24,54,27,1), (1,2,29,52,27,1), (3,16,57,6,39,4),
    (9,8,35,46,81,3), (1,23,40,38,27,1), (5,46,36,11,50,6), (1,15,0,58,25,1), (9,8,3,58,75,3),
    (1,48,26,25,24,1), (1,30,52,3,22,1), (9,9,26,52,81,3), (1,14,52,27,26,1), (1,6,1,60,25,1),
    (1,0,27,54,27,1), (1,0,58,17,24,1), (3,54,0,27,36,0), (3,24,49,26,45,7), (23,51,2,4,69,2),
    (1,25,42,36,27,1), (1,32,50,13,24,1), (1,34,12,49,26,1), (1,3,60,10,23,1), (1,58,8,17,20,1),
    (1,32,10,51,26,1), (3,9,60,6,39,3), (7,45,36,18,63,6), (1,20,55,18,25,1), (1,27,52,18,25,1),
    (1,20,47,34,27,1), (1,3,20,58,27,1), (3,56,2,25,36,5), (1,42,0,45,24,1), (1,16,54,25,26,1),
    (3,42,27,36,45,6), (1,46,4,41,24,1), (1,8,6,61,26,1), (1,2,60,15,24,1), (1,56,26,5,20,1),
    (1,28,6,55,26,1), (9,32,50,13,72,3), (1,48,6,39,24,1), (1,0,62,5,22,1), (3,4,38,49,48,2),
    (1,20,58,11,24,1), (1,14,36,49,28,1), (1,12,34,51,28,1), (1,16,38,47,28,1), (3,2,36,51,48,6),
    (1,1,18,60,27,1), (1,5,62,8,23,1), (1,26,4,57,26,1), (1,18,40,45,28,1), (3,9,4,62,45,3),
    (1,35,52,6,23,1), (3,55,26,16,39,4), (1,26,13,56,27,1), (1,8,30,55,28,1), (3,11,62,4,39,2),
    (1,38,25,44,27,1), (1,20,42,43,28,1), (1,6,4,63,26,1), (1,4,62,13,24,1), (3,58,24,9,36,3),
    (1,52,30,21,24,1), (1,32,50,23,26,1), (1,24,2,59,26,1), (1,6,28,57,28,1), (1,24,51,30,27,1),
    (1,22,24,55,28,1), (1,0,58,27,26,1)]
  have cert : ∀ i : Fin 512,
      let (w,x,y,z,t,s) := rows.getD i.val (0,0,0,0,0,0)
      8*i.val+7 = 2*w^2+x^2+y^2+z^2 ∧
      w*(3*x+7*y+10*z) = t*t ∧
      (w=s*s ∨ x=s*s ∨ y=s*s ∨ z=s*s) := by
    unfold rows
    decide +kernel
  have h := cert ⟨n,hn⟩
  change (let (a,b,c,d,p,q) := rows.getD n (0,0,0,0,0,0)
          8*n+7 = 2*a^2+b^2+c^2+d^2 ∧ a*(3*b+7*c+10*d) = p*p ∧
          (a=q*q ∨ b=q*q ∨ c=q*q ∨ d=q*q)) at h
  generalize rows.getD n (0,0,0,0,0,0) = row at h
  obtain ⟨w,x,y,z,t,s⟩ := row
  dsimp only at h
  refine ⟨w,x,y,z,h.1,⟨t,h.2.1⟩,?_⟩
  rcases h.2.2 with hw | hx | hy | hz
  · exact Or.inl ⟨s,hw⟩
  · exact Or.inr (Or.inl ⟨s,hx⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨s,hy⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨s,hz⟩))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private lemma small32 (n : ℕ) (hn : n < 128) :
    ∃ w x y z : ℕ, 32*n+28 = 2*w^2+x^2+y^2+z^2 ∧
      IsSquare (w*(3*x+7*y+10*z)) ∧
      (IsSquare w ∨ IsSquare x ∨ IsSquare y ∨ IsSquare z) := by
  let rows : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
    (1,1,3,4,8,1), (2,4,0,6,12,2), (1,5,8,1,9,1), (2,0,4,10,16,0), (1,1,3,12,12,1),
    (1,1,8,11,13,1), (1,5,12,7,13,1), (3,3,9,12,24,3), (2,8,14,4,18,2), (1,0,17,5,13,1),
    (1,9,16,3,13,1), (1,1,16,11,15,1), (2,18,4,8,18,2), (2,0,6,20,22,0), (1,5,20,7,15,1),
    (1,1,19,12,16,1), (1,15,13,12,16,1), (1,23,5,4,12,1), (2,4,24,2,20,2), (9,5,20,7,45,3),
    (1,9,24,3,15,1), (2,0,4,26,24,0), (5,9,24,5,35,3), (2,16,20,10,24,4), (1,13,0,25,17,1),
    (1,9,27,4,16,1), (1,4,29,1,15,1), (1,25,3,16,16,1), (3,4,23,19,33,2), (5,11,1,28,40,1),
    (1,23,21,4,16,1), (1,9,19,24,20,1), (3,3,32,1,27,1), (2,16,12,26,28,4), (6,0,12,30,48,0),
    (1,1,11,32,20,1), (1,29,16,9,17,1), (6,10,32,4,42,2), (2,8,4,34,28,2), (1,15,5,32,20,1),
    (1,1,24,27,21,1), (1,5,28,23,21,1), (1,37,0,1,11,1), (3,3,9,36,36,3), (5,24,9,27,45,3),
    (1,4,37,9,19,1), (2,0,36,14,28,0), (1,0,33,21,21,1), (1,7,37,12,20,1), (2,16,6,36,30,4),
    (2,36,0,18,24,6), (1,31,21,16,20,1), (1,13,36,15,21,1), (2,4,40,10,28,2), (5,40,5,9,35,3),
    (3,11,32,25,39,5), (2,20,16,34,32,4), (2,16,12,38,32,4), (1,33,3,28,20,1), (1,8,41,13,21,1),
    (1,16,13,39,23,1), (1,24,21,31,23,1), (1,17,40,11,21,1), (1,41,19,0,16,1), (1,12,9,43,23,1),
    (1,1,44,13,21,1), (1,25,12,37,23,1), (1,12,45,1,19,1), (1,41,11,20,20,1), (2,36,26,16,30,6),
    (1,15,45,4,20,1), (1,1,19,44,24,1), (1,5,48,1,19,1), (2,36,32,6,28,6), (1,32,29,23,23,1),
    (1,21,44,7,21,1), (1,37,0,33,21,1), (1,28,5,41,23,1), (1,8,33,37,25,1), (1,36,13,33,23,1),
    (1,31,29,28,24,1), (1,1,51,4,20,1), (1,0,25,45,25,1), (1,16,49,5,21,1), (1,5,40,33,25,1),
    (1,36,33,19,23,1), (1,7,5,52,24,1), (1,9,52,5,21,1), (3,0,51,15,39,0), (1,25,43,20,24,1),
    (1,37,4,39,23,1), (1,25,3,48,24,1), (1,41,8,35,23,1), (1,44,21,25,23,1), (5,41,36,3,45,6),
    (1,41,19,32,24,1), (1,13,48,25,25,1), (1,45,12,31,23,1), (1,56,1,5,15,1), (1,40,37,15,23,1),
    (2,4,48,30,36,2), (9,13,48,25,75,3), (1,15,53,16,24,1), (2,0,54,20,34,0), (1,52,5,25,21,1),
    (1,12,29,49,27,1), (1,0,57,13,23,1), (1,5,32,49,27,1), (2,48,4,34,32,2), (9,52,5,25,63,3),
    (1,4,41,43,27,1), (1,0,37,47,27,1), (1,8,45,39,27,1), (2,4,58,16,34,2), (1,57,20,5,19,1),
    (1,4,21,57,27,1), (1,1,59,16,24,1), (1,12,49,35,27,1), (18,50,20,16,90,4), (1,21,48,33,27,1),
    (1,21,56,17,25,1), (1,15,37,48,28,1), (9,12,49,35,81,3), (1,61,4,15,19,1), (1,48,13,39,25,1),
    (1,7,29,56,28,1), (1,25,27,52,28,1), (2,36,42,32,38,6)]
  have cert : ∀ i : Fin 128,
      let (w,x,y,z,t,s) := rows.getD i.val (0,0,0,0,0,0)
      32*i.val+28 = 2*w^2+x^2+y^2+z^2 ∧
      w*(3*x+7*y+10*z) = t*t ∧
      (w=s*s ∨ x=s*s ∨ y=s*s ∨ z=s*s) := by
    unfold rows
    decide +kernel
  have h := cert ⟨n,hn⟩
  change (let (a,b,c,d,p,q) := rows.getD n (0,0,0,0,0,0)
          32*n+28 = 2*a^2+b^2+c^2+d^2 ∧ a*(3*b+7*c+10*d) = p*p ∧
          (a=q*q ∨ b=q*q ∨ c=q*q ∨ d=q*q)) at h
  generalize rows.getD n (0,0,0,0,0,0) = row at h
  obtain ⟨w,x,y,z,t,s⟩ := row
  dsimp only at h
  refine ⟨w,x,y,z,h.1,⟨t,h.2.1⟩,?_⟩
  rcases h.2.2 with hw | hx | hy | hz
  · exact Or.inl ⟨s,hw⟩
  · exact Or.inr (Or.inl ⟨s,hx⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨s,hy⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨s,hz⟩))

/-- The first primitive progression after the checked prefix. -/
def H1 : Prop :=
  ∀ n : ℕ, 512 ≤ n →
    ∃ w x y z : ℕ, 8*n+7 = 2*w^2+x^2+y^2+z^2 ∧
      IsSquare (w*(3*x+7*y+10*z)) ∧
      (IsSquare w ∨ IsSquare x ∨ IsSquare y ∨ IsSquare z)

/-- For the second progression it suffices to treat the odd-w case
whenever no witness of the first norm has a coordinate that becomes
a square on doubling. There is no square-coordinate test before doubling. -/
def H2 : Prop :=
  ∀ n : ℕ, 128 ≤ n →
    (¬ ∃ w x y z : ℕ, 8*n+7 = 2*w^2+x^2+y^2+z^2 ∧
      IsSquare (w*(3*x+7*y+10*z)) ∧
      (IsSquare (2*w) ∨ IsSquare (2*x) ∨ IsSquare (2*y) ∨ IsSquare (2*z))) →
    ∃ w x y z : ℕ, Odd w ∧ 32*n+28 = 2*w^2+x^2+y^2+z^2 ∧
      IsSquare (w*(3*x+7*y+10*z)) ∧
      (IsSquare w ∨ IsSquare x ∨ IsSquare y ∨ IsSquare z)

lemma scale_sq (x : ℕ) (hx : IsSquare x) : IsSquare (4*x) :=
  (show IsSquare (4 : ℕ) from ⟨2,rfl⟩).mul hx

lemma remove_four (x : ℕ) (hx : IsSquare (4*x)) : IsSquare x := by
  obtain ⟨r, hr⟩ := hx
  have hd : 2 ∣ r*r := by rw [← hr]; exact dvd_mul_of_dvd_left (by decide) _
  obtain ⟨s,rfl⟩ := (Nat.prime_two.dvd_mul.mp hd).elim id id
  exact ⟨s, by nlinarith⟩

lemma even_parts (w x y z n : ℕ) (hw : Even w)
    (h : 32*n+28 = 2*w^2+x^2+y^2+z^2) : 2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z := by
  obtain ⟨u,rfl⟩ := hw
  have ht : 4 ∣ (x : ℤ)^2+(y : ℤ)^2+(z : ℤ)^2 := by
    refine ⟨8*(n : ℤ)+7-2*(u : ℤ)^2, ?_⟩
    have e : 32*(n : ℤ)+28 = 2*((u : ℤ)+u)^2+(x : ℤ)^2+(y : ℤ)^2+(z : ℤ)^2 := by
      exact_mod_cast h
    linarith
  exact_mod_cast ThreeSquares.even_of_sum_three_sq_four_dvd ht

/-- Characterizing, in both directions, when even w can work at 32n+28. -/
theorem even_iff_lift (n : ℕ) :
    (∃ w x y z : ℕ, Even w ∧ 32*n+28 = 2*w^2+x^2+y^2+z^2 ∧
      IsSquare (w*(3*x+7*y+10*z)) ∧
      (IsSquare w ∨ IsSquare x ∨ IsSquare y ∨ IsSquare z)) ↔
    (∃ w x y z : ℕ, 8*n+7 = 2*w^2+x^2+y^2+z^2 ∧
      IsSquare (w*(3*x+7*y+10*z)) ∧
      (IsSquare (2*w) ∨ IsSquare (2*x) ∨ IsSquare (2*y) ∨ IsSquare (2*z))) := by
  constructor
  · rintro ⟨w,x,y,z,hw,h,hp,hs⟩
    obtain ⟨⟨b,rfl⟩,⟨c,rfl⟩,⟨d,rfl⟩⟩ := even_parts _ _ _ _ _ hw h
    obtain ⟨a,rfl⟩ := even_iff_two_dvd.mp hw
    refine ⟨a,b,c,d,by nlinarith,remove_four _ ?_,hs⟩
    convert hp using 1
    ring
  · rintro ⟨w,x,y,z,h,hp,hs⟩
    refine ⟨2*w,2*x,2*y,2*z,even_two_mul _,by nlinarith,?_,hs⟩
    convert scale_sq _ hp using 1
    ring

private lemma progression32 (h2 : H2) (n : ℕ) :
    ∃ w x y z : ℕ, 32*n+28 = 2*w^2+x^2+y^2+z^2 ∧
      IsSquare (w*(3*x+7*y+10*z)) ∧
      (IsSquare w ∨ IsSquare x ∨ IsSquare y ∨ IsSquare z) := by
  by_cases hn : n < 128
  · exact small32 n hn
  by_cases he : ∃ w x y z : ℕ, 8*n+7 = 2*w^2+x^2+y^2+z^2 ∧
      IsSquare (w*(3*x+7*y+10*z)) ∧
      (IsSquare (2*w) ∨ IsSquare (2*x) ∨ IsSquare (2*y) ∨ IsSquare (2*z))
  · obtain ⟨w,x,y,z,_,h⟩ := (even_iff_lift n).mpr he
    exact ⟨w,x,y,z,h⟩
  · obtain ⟨w,x,y,z,_,h⟩ := h2 n (by omega) he
    exact ⟨w,x,y,z,h⟩

private lemma exceptional (h1 : H1) (h2 : H2) (a n : ℕ) :
    ∃ w x y z : ℕ, 4^a*(8*n+7) = 2*w^2+x^2+y^2+z^2 ∧
      IsSquare (w*(3*x+7*y+10*z)) ∧
      (IsSquare w ∨ IsSquare x ∨ IsSquare y ∨ IsSquare z) := by
  induction a using Nat.twoStepInduction with
  | zero =>
    rw [pow_zero, one_mul]
    exact if hn : n < 512 then small8 n hn else h1 n (by omega)
  | one =>
    rw [show 4^1*(8*n+7) = 32*n+28 by ring]
    exact progression32 h2 n
  | more a ih _ =>
    obtain ⟨w,x,y,z,h,hp,hs⟩ := ih
    refine ⟨4*w,4*x,4*y,4*z,?_,?_,?_⟩
    · rw [show 4^(a+2)*(8*n+7) = 16*(4^a*(8*n+7)) by ring, h]
      ring
    · convert scale_sq _ (scale_sq _ hp) using 1
      ring
    · exact hs.imp (scale_sq _) (fun h' => h'.imp (scale_sq _)
        (fun h'' => h''.imp (scale_sq _) (scale_sq _)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a338263_c2.main := by
  intro h1 h2 m
  by_cases he : ∃ a b : ℕ, m = 4^a*(8*b+7)
  · obtain ⟨a,b,rfl⟩ := he
    exact exceptional h1 h2 a b
  · obtain ⟨x,y,z,h⟩ := (ThreeSquares.sum_three_sq_iff m).mpr he
    exact ⟨0,x,y,z,by simpa using h.symm,by simp,Or.inl ⟨0,rfl⟩⟩

end OMA.R_oeis_a338263_c2_R1
