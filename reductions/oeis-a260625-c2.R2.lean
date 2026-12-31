import OMAStatements.S_oeis_a260625_c2

-- Credit: @king-p3nguin
-- Source: https://oeis.org/A260625 (Zhi-Wei Sun, conjecture (i))
-- Thanks to @mattdax for the quaternion construction in note 3323793.
-- The scaling argument is also discussed by @perturbedmuffin in note 3381402.

/-!
# Prime-square descent for the multiplicity assertion in A260625

A represented number stays represented after multiplication by k². If a
lift is unique, the original representation is unique. A new tuple at the
lift with a coordinate not divisible by k disproves uniqueness there.

For squarefree n away from 7 mod 8, three squares and permuting coordinates
resolve both assertions. The potential singleton cases 1 and 3 require
care after lifting. A quaternion of norm an odd prime p supplies different
solutions on the spheres of squared radii p² and 3p². Powers of four times
1 or 3 are already allowed.

It remains to find two solutions for large squarefree inputs 7 mod 8 and
a solution without a common factor p on the nineteen exceptional families
mp², for p prime. The kernel checks initial ranges of both families.
-/

namespace OMA.R_oeis_a260625_c2_R2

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

open OMA.S_oeis_a260625_c2

private lemma split_prime {p : ℕ} (hp : p.Prime) :
    ∃ a b c d : ℕ, 0 < a^2+b^2 ∧ 0 < c^2+d^2 ∧ a^2+b^2+(c^2+d^2) = p := by
  have ns (t : ℕ) : t^2 ≠ p := by
    intro e
    have h := Nat.isUnit_iff.mp ((Nat.prime_iff.mp hp).squarefree t (by rw [← e, sq]))
    subst t
    exact hp.ne_one (by simpa using e.symm)
  obtain ⟨a,b,c,d,h⟩ := Nat.sum_four_squares p
  by_cases ha : a^2 + b^2 = 0
  · have := ns c
    have := ns d
    exact ⟨c,0,d,0,by norm_num; omega,by norm_num; omega,by norm_num; omega⟩
  by_cases hc : c^2 + d^2 = 0
  · have := ns a
    have := ns b
    exact ⟨a,0,b,0,by norm_num; omega,by norm_num; omega,by norm_num; omega⟩
  exact ⟨a,b,c,d,by omega,by omega,by omega⟩

/-- Orthogonality of the quaternion matrix, with the denominator cleared. -/
private lemma norm_rotation (a b c d u v w : ℤ) :
    (((a^2+b^2)-(c^2+d^2))*u + 2*(b*c-a*d)*v + 2*(b*d+a*c)*w)^2 +
    (2*(b*c+a*d)*u + (a^2-b^2+c^2-d^2)*v + 2*(c*d-a*b)*w)^2 +
    (2*(b*d-a*c)*u + 2*(c*d+a*b)*v + (a^2-b^2-c^2+d^2)*w)^2 =
    (u^2+v^2+w^2) * (a^2+b^2+(c^2+d^2))^2 := by ring

private lemma signed_abs (x : ℤ) : ∃ s : ℤ, s^2 = 1 ∧ x*s = |x| := by
  rcases le_total 0 x with h | h
  · exact ⟨1,by norm_num,by rw [mul_one,abs_of_nonneg h]⟩
  · exact ⟨-1,by norm_num,by rw [mul_neg_one,abs_of_nonpos h]⟩

private lemma strict_row (p r s t : ℤ) (hp : 0 < p)
    (hr : 0 < |r|) (hrp : |r| < p) (he : r^2 + s^2 + t^2 = p^2) :
    p < |r| + |s| + |t| := by
  have hs : 0 < |s| + |t| := by
    by_contra! h
    have sz : |s| = 0 := by have := abs_nonneg s; have := abs_nonneg t; omega
    have tz : |t| = 0 := by have := abs_nonneg t; omega
    rw [abs_eq_zero.mp sz, abs_eq_zero.mp tz] at he
    nlinarith [sq_abs r]
  have hcross : 0 < |r| * (|s| + |t|) := mul_pos hr hs
  by_contra! h
  nlinarith [sq_abs r,sq_abs s,sq_abs t,mul_nonneg (abs_nonneg s) (abs_nonneg t)]

/-- For an odd prime p the spheres of squared radii p² and 3p² have points
with first coordinate strictly between 0 and p, respectively above p. -/
theorem two_rotations {p : ℕ} (hp : p.Prime) (hne : p ≠ 2) :
    (∃ x y w : ℕ, 0 < x ∧ x < p ∧ x^2+y^2+w^2 = p^2) ∧
    (∃ x y w : ℕ, p < x ∧ x^2+y^2+w^2 = 3*p^2) := by
  obtain ⟨A,B,C,D,hA,hB,he⟩ := split_prime hp
  let a : ℤ := A
  let b : ℤ := B
  let c : ℤ := C
  let d : ℤ := D
  let r := (a^2+b^2)-(c^2+d^2)
  let s := 2*(b*c-a*d)
  let t := 2*(b*d+a*c)
  have hnorm : a^2+b^2+(c^2+d^2) = (p : ℤ) := by
    dsimp [a,b,c,d]
    exact_mod_cast he
  have ha : (0 : ℤ) < a^2+b^2 := by dsimp [a,b]; exact_mod_cast hA
  have hb : (0 : ℤ) < c^2+d^2 := by dsimp [c,d]; exact_mod_cast hB
  obtain ⟨k,hodd⟩ := hp.odd_of_ne_two hne
  have hr : 0 < |r| := abs_pos.mpr (by dsimp [r]; omega)
  have hrp : |r| < (p : ℤ) := by rw [abs_lt]; dsimp [r]; omega
  have heq : r^2+s^2+t^2 = (p : ℤ)^2 := by
    dsimp only [r,s,t]
    rw [← hnorm]
    ring
  constructor
  · have ee : ((r.natAbs^2+s.natAbs^2+t.natAbs^2 : ℕ) : ℤ) = (p : ℤ)^2 := by
      push_cast
      rw [sq_abs, sq_abs, sq_abs, heq]
    exact ⟨r.natAbs,s.natAbs,t.natAbs,by omega,by omega,by exact_mod_cast ee⟩
  · obtain ⟨u,hu,eu⟩ := signed_abs r
    obtain ⟨v,hv,ev⟩ := signed_abs s
    obtain ⟨w,hw,ew⟩ := signed_abs t
    let X := r*u+s*v+t*w
    let Y := 2*(b*c+a*d)*u + (a^2-b^2+c^2-d^2)*v + 2*(c*d-a*b)*w
    let Z := 2*(b*d-a*c)*u + 2*(c*d+a*b)*v + (a^2-b^2-c^2+d^2)*w
    have hx : (p : ℤ) < X := by
      dsimp only [X]
      rw [eu,ev,ew]
      exact strict_row p r s t (by omega) hr hrp heq
    have hq : X^2+Y^2+Z^2 = 3*(p : ℤ)^2 := by
      have hh := norm_rotation a b c d u v w
      rw [hnorm,hu,hv,hw] at hh
      exact hh
    have ee : ((X.natAbs^2+Y.natAbs^2+Z.natAbs^2 : ℕ) : ℤ) = 3*(p : ℤ)^2 := by
      push_cast
      rw [sq_abs, sq_abs, sq_abs,hq]
    exact ⟨X.natAbs,Y.natAbs,Z.natAbs,by omega,by exact_mod_cast ee⟩

private lemma zero_z {n x y w : ℕ} (hx : 0 < x) (he : x^2 + y^2 + w^2 = n) :
    Represents n (x,y,0,w) := by
  refine ⟨hx,Nat.zero_le _,?_,?_⟩
  · simpa using he.symm
  · simp

private lemma ordinary_aux {n a b c : ℕ} (hs : Squarefree n)
    (ha : 0 < a) (he : a^2+b^2+c^2=n) :
    (∃ v, Represents n v) ∧ ((∃! v, Represents n v) → Listed n) := by
  have hu := zero_z ha he
  refine ⟨⟨_,hu⟩,fun hone => ?_⟩
  have hv := zero_z (n := n) (y := c) (w := b) ha (by rw [← he]; ring)
  have eq : b = c := congrArg (fun u : ℕ × ℕ × ℕ × ℕ => u.2.1) (hone.unique hu hv)
  subst c
  have both : b = 0 ∨ a = b := by
    by_cases hb : b = 0
    · exact .inl hb
    have hw := zero_z (n := n) (x := b) (y := a) (w := b)
      (by omega) (by rw [← he]; ring)
    exact .inr (congrArg Prod.fst (hone.unique hu hw))
  right
  rcases both with hb|hb
  · have one := Nat.isUnit_iff.mp (hs a (by rw [← he]; simp [hb,sq]))
    exact ⟨0,1,by decide,by rw [← he, one,hb]; norm_num⟩
  · have one := Nat.isUnit_iff.mp (hs a ⟨3, by rw [← he, ← hb]; ring⟩)
    exact ⟨0,3,by decide,by rw [← he, ← hb,one]; norm_num⟩

/-- Away from the three-square obstruction a squarefree number with one
representation must be 1 or 3. -/
theorem ordinary (n : ℕ) (hn : 0 < n) (hs : Squarefree n) (hr : n % 8 ≠ 7) :
    (∃ v, Represents n v) ∧ ((∃! v, Represents n v) → Listed n) := by
  have h3 : ¬ ∃ k t : ℕ, n = 4^k * (8*t+7) := by
    rintro ⟨k,t,e⟩
    cases k with
    | zero => simp only [pow_zero,one_mul] at e; omega
    | succ k =>
      have h := Nat.isUnit_iff.mp (hs 2 ⟨4^k*(8*t+7),by rw [e,pow_succ]; ring⟩)
      omega
  obtain ⟨a,b,c,he⟩ := (ThreeSquares.sum_three_sq_iff n).mpr h3
  by_cases ha : 0 < a
  · exact ordinary_aux hs ha he
  by_cases hb : 0 < b
  · exact ordinary_aux (b := a) (c := c) hs hb (by rw [← he];ring)
  have hc : 0 < c := by
    by_contra! h
    simp [show a=0 by omega,show b=0 by omega,show c=0 by omega] at he
    omega
  exact ordinary_aux (b := a) (c := b) hs hc (by rw [← he];ring)

lemma dilate {n k x y z w : ℕ} (hk : 0 < k) (h : Represents n (x,y,z,w)) :
    Represents (k^2*n) (k*x,k*y,k*z,k*w) := by
  obtain ⟨hx,hy,he,t,ht⟩ := h
  refine ⟨Nat.mul_pos hk hx, Nat.mul_le_mul_left k hy, ?_, k^2*t, ?_⟩
  · rw [he]; ring
  · calc
      _ = k^4 * ((x+3*y+13*z)*x*y*z) := by ring
      _ = _ := by rw [ht]; ring

lemma descend {m k : ℕ} (hk : 0 < k)
    (hu : ∃! v, Represents (k^2*m) v)
    {u v : ℕ × ℕ × ℕ × ℕ} (ha : Represents m u) (hb : Represents m v) : u = v := by
  obtain ⟨a,b,c,d⟩ := u
  obtain ⟨x,y,z,w⟩ := v
  have he := hu.unique (dilate hk ha) (dilate hk hb)
  simpa only [Prod.mk.injEq, Nat.mul_right_inj hk.ne'] using he

lemma two_odd {p m : ℕ} (hp : p.Prime) (ho : p ≠ 2) (hm : m ∈ ({1,3} : Finset ℕ)) :
    ∃ u v, Represents (p^2*m) u ∧ Represents (p^2*m) v ∧ u ≠ v := by
  have h := two_rotations hp ho
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl
  · obtain ⟨x,y,w,hx,hlt,he⟩ := h.1
    refine ⟨(p,0,0,0),(x,y,0,w),zero_z hp.pos (by ring),zero_z hx (by simpa using he),?_⟩
    exact fun e => hlt.ne (congrArg Prod.fst e.symm)
  · obtain ⟨x,y,w,hlt,he⟩ := h.2
    refine ⟨(p,p,0,p),(x,y,0,w),zero_z hp.pos (by ring),
      zero_z (by omega) (by rw [he,mul_comm]),?_⟩
    exact fun e => hlt.ne (congrArg Prod.fst e)

private lemma unpack_initial (n : ℕ) (r : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
    (h : let (x,y,z,w,t,a,b,c,d,s) := r
      (0 < x ∧ z ≤ y ∧ n=x^2+y^2+z^2+w^2 ∧ (x+3*y+13*z)*x*y*z=t*t) ∧
      (0 < a ∧ c ≤ b ∧ n=a^2+b^2+c^2+d^2 ∧ (a+3*b+13*c)*a*b*c=s*s) ∧
      ((x,y,z,w) ≠ (a,b,c,d) ∨ n ∈ ({7,39,47,95,191,239,327,439,871,1167,1199,1367,1487,1727,1751,2063,2351,2471,4647} : Finset ℕ))) :
    (∃ v, Represents n v) ∧ ((∃! v, Represents n v) → Listed n) := by
  rcases r with ⟨x,y,z,w,t,a,b,c,d,s⟩
  dsimp only at h
  obtain ⟨⟨hx,hz,en,eq⟩,⟨ha,hc,em,ef⟩,hpair⟩ := h
  have hu : Represents n (x,y,z,w) := ⟨hx,hz,en,t,eq⟩
  have hv : Represents n (a,b,c,d) := ⟨ha,hc,em,s,ef⟩
  exact ⟨⟨_,hu⟩,fun huniq => Or.inl (hpair.resolve_left (not_not.mpr (huniq.unique hu hv)))⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4500000 in
/-- Two ordered tuples with their square roots for every 8i+7 ≤ 10000,
allowing a repeated witness only for the nineteen listed exceptions. Each integer lists ten witnesses
in base 10²⁶, least significant first. A 26-digit block, padded with
leading zeros, holds two groups of widths 2,2,2,2,5 in x,y,z,w,t order. -/
theorem small_index (i : ℕ) (hi : i < 1250) :
    (∃ v, Represents (8*i+7) v) ∧
    ((∃! v, Represents (8*i+7) v) → Listed (8*i+7)) := by
  let rows : List ℕ := [
    6030305000540705010200035020303070003003070302000630203010700012060303030005401030306000210105050200045020303050003002030305000300203010500012020301050001202010105000060203030300030010303020002102030103000120201010300006020301010001202010101000060201010100006,
    9070205000841005050300150010505100004506090305001080203031100030050901060004502030111000120603030900054020101110000606090301001080103031000021030301100001505090102000450703020700042020303090003003070306000630203010900012020301090001201050506000450201010900006,
    2030115000120203011500012020101150000607030213000420114010500028051007070021001030314000210303011400015011401030002803090906001890114010100028051007050021002030313000300203031300030020301130001205100703002100201011300006030909020018903070310000630909010200063,
    1140111000280609091100270020303170003005150605002400203011700012050901140004502010117000060510071100210051506010024007030215000420114010900028060303150005403090910001890705011400035030703140006309090110000630510070900210090702110008401050514000450114010700028,
    5100715002100705011800035030703180006319020105000380203031900030180505030021001050518000450203011900012011401130002802010119000060907021500084090901140006306090315001080703021700042010303180002103030118000150515060700240150605070021011030114000331103011400033,
    2151505003300515150200525011811050019810150511003000117130200221020303210003001181103001980203012100012011811010019802010121000061005051700150100505170015005090118000451015050900300011401150002806090915002700603031900054060903170010805150611002400901011800015,
    1140119000280117131000221020303230003003070322000630203012300012072102070016801050522000450201012300006011811090019815110910004950721020500168072105020031505150615002400515150600525010303220002102151507003300117130600221011811070019801140117000280609031900108,
    1140121000280203012500012020101250000609171506007650215151300330151109140049501181113001980123070600161092109020056718090911004860917150200765091911060062705090122000450703022300042012307020016106030323000540215151100330051506170024001181111001980609032100108,
    7210215001681015151300750072105140031510150519003000510072300210092109100056701030326000210303012600015070302250004209220111001320123071000161021515150033001181115001980515151400525072102130016809070223000840117131400221030909220018902030325000300515061900240,
    5100725002100515151800525032707020031507030227000420117131800221022701070007201230714001610127030600099052703020022514210709005880227010500072090101260001502030327000300609032500108012703020009902030127000120118111700198020101270000601050526000450114012300028,
    5271005005401005052700150211503140031521150314003150203032900030052703100022502030129000120227011100072020101290000603090926001890127031000099072105180031519140715005322309051400345011401250002803270706003150215151900330022701090007201181119001981103012600033,
    2270115000720515152200525010505300004509250714005250117132200221031515220040501270314000990221210700546011401270002806090927002700103033000021030301300001502212105005460515062500240012307180016102270113000720215152100330022121030054601181121001980221210100546,
    1140129000280609092900270072121100102911030130000330227011700072052710130054005100729002100515062700240022121110054605090130000450721052200315072711100069310050529001501015152100750020303310003002151523003300118112300198020301310001202010131000060221210900546,
    1330502001650721022500168020303330003002212115005460203013300012142121050147002010133000060227011900072052703180022506090331001080215152500330052710150054001181125001980309093000189012307220016101270318000990221211300546181903190034209191122006271421071900588,
    14212111014701421211101470072105260031507310910006510215152700330092906150052201030334000210118112700198221111210072622111121007260114013100028060909310027001330506001650515152600525052710170054006030333000540117132600221031515260040505150629002400721211401029,
    5252502011250603033500054032707220031509171526007650227012300072050901340004501230726001610721211801029013311060029702030335000300203013500012090101340001502010135000060705013400035012703220009903070334000630133051000165013311020029701050534000451902012900038,
    1171330002210227012500072060903350010821150326003152707062300378271103220029707210229001680907073400231022121210054603090934001890727211001197090901340006301330514001650133111000297142121150147018270913009720215152900330052710210054001140133000280118112900198,
    1330518001650527032600225070302370004209250726005250114013500028060303370005401270326000990215153100330011811310019801331114002970510073500210073510050077002030337000301015152900750020301370001205271023005400201013700006051506330024014212117014701421211701470,
    7050138000351005053700150022121250054603070338000630907023700084092109300056701050538000450609033700108092906230052209290623005220123073000161052710250054005252514011250735011400175010303380002102270127000720721023100168073510090077015270322004051725230201955,
    1330522001650525251801125153021050189019020135000380527102700540070302390004202270129000720603033900054011401370002806090937002702727011000297351510030105005090138000452529070601015020303390003002151533003300118113300198013311180029702010139000060901013800015,
    2151535003301535150201575011811350019807210534003150527033000225073510170077005150637002400907023900084060903390010811250130001650127033000099092727100170105151534005251515053400375090707380023113141333007280117133400221022121270054607212126010290909013800063,
    5252522011250735012200175091715340076509171534007650703024100042180505370021001230734001610339130600663022121290054602212129005460114013900028060909390027015351506015751809093500486020303410003003391302006630133112200297020301410001202010141000060327073000315,
    7050142000352529071801015030703420006303420307002520215153700330022701330007201050542000450118113700198034203050025205150639002400339131000663064109010073801330526001650342030300252010303420002103030142000151015153500750142107330058807310926006511725231801955,
    5151538005250527033400225070302430004209250734005250117133800221031515380040501270334000990339131400663013311260029719020139000380114014100028060909410027002030343000300509014200045020301430001203420309002520201014300006051007410021002212131005460641090700738,
    7351025007701005054300150073109300065125212122019950907024300084223311170145202151539003300221213300546011811390019805150641002400227013500072072105380031503420313002520525252601125032707340031505271033005400309094200189090903420013509090142000631530211901890,
    5271035005400603034500054034203170025210151539007501819033700342181903370034207271134006931314133900728011401430002802030345000300203014500012091715380076502010145000061015054100300012307380016103391318006630133053000165072102390016803420315002520919113800627,
    6410919007380907024500084060903450010809370526005550342031900252140707430029401030346000210215154100330011811410019819140739005320727213001197152703340040501331130002970221213500546022701370007207351027007701530212301890182709310097206410917007380703024500042,
    5151542005250641092100738020303470003003270738003150114014500028011713420022101333306007590201014700006052703380022514210739005880510074500210090101460001507050146000351125013800165012703380009901333302007590525253001125072102410016801050546000451421213301470,
    14070745002942233112501452034203230025205150645002400215154300330113333020254101181143001980907074600231030909460018909090346001350133331000759072105420031501330534001650703024700042060303470005421070342001890221213700546022701390007207310934006510922014100132,
    10151543007501133331002541190201450003826391305020280510074700210131413430072801333314007590339132600663013311340029709210942005670917154200765100505470015015351526015751535152601575012307420016107210243001680609034700108073510310077006410923007380919114200627,
    2151545003300929063900522011811450019801181145001980703024900042073510330077002490107001260603034900054142121370147026391309020280927273001701211503420031502490105001260525253401125020303490003006410925007380203014900012022701410007201140147000280201014900006,
    1330538001650147180500564010505500004503270742003150147180300564151109460049501471801005640527104100540024901110012605270342002250103035000021030301500001503420327002521125014200165012703420009901333318007590515064700240113333140254102490109001260949010200273,
    6410929007380929064100522024901150012607210546003150203035100030034203290025201471809005640203015100012020101510000605090150000450114014900028033913300066305151546005250922014500132014718070056402270143000720117134600221024901130012602212141005460307035000063,
    5252538011250735013800175075106050071409171546007650147181300564052710430054001230746001610249011700126051506490024007510601007140907075000231091911460062703090950001890909035000135013333220075902151547003300118114700198013311380029719341729019383514013500210,
    1140151000280609095100270153021350189021150346003150349180701008113333220254105100751002100922014700132024901190012607510609007140147181500564022701450007209491310013651005055100150034203310025203491803010080221214300546034918010100806090351001081527034200405,
    1330542001650527034600225034203330025207030253000420603035300054112501460016501270346000990133332600759011811490019802490121001262707064500378491111140115502030353000301535153401575014718170056402030153000120201015300006034918090100807510611007140929064300522,
    1171350002210315155000405101505510030010151549007500227014700072090702530008401030354000210249012300126114909180115514212143014700937053800555131309500050702212145005460751061500714032707460031503491813010080147181900564072102490016805150651002400641093300738,
    2030155000120525254201125020101550000602490125001260349181701008050901540004507210550003150727114600693011401530002803420335002520901015400015183535150357007050154000351045290502610030703540006305100753002100133114200297014718210056401050554000450922014900132,
    15351538015754921140902058254909020178531300535009300921095000567140707530029402212147005460349181901008030909540018907030255000420123075000161013333300075927352126028353515103901050014718230056405271047005400215155100330073510410077001181151001980139390200975,
    5100755002100755110201155104529150261015540505009901805055300210462323030317403491821010080735352602205064109370073809220151001320147182500564090702550008403420337002520609035500108013939100097503391338006630227014900072024901270012607510621007142211114900726,
    11490926011552529074201015020303570003025212142019950147182700564020301570001201181153001980201015700006024901290012609492706024570127035000099013939140097501330546001650755110601155011401550002806090955002700751062300714094927020245707310946006511725234201955,
    3491825010080929064900522114225290231025450526011251314135300728151109540049501333334007590227015100072013311460029709491326013650641093900738140707550029405150655002400703025700042034203390025206030357000540755111001155180909530048602212149005460327075000315,
    7050158000351535154201575030703580006307210554003150510075700210472701220042301050558000450751062700714094927140245710452921026100727115000693073510450077005151554005250525254601125010303580002103030158000150117135400221014718290056401393918009750249013100126,
    7210255001680755111801155091715540076518090955004860203035900030114909300115501230754001610147183100564020101590000602212151005460215155500330064109410073801181155001980509015800045033913420066303420341002520527105100540113333340254101140157000280609095700270,
    10150557003001142253302310073109500065109220155001320735104700770210906550037803491829010081015155500750313005410093049211423020580929065100522131413550072809491330013652309055400345022701530007207030259000420309095800189051506570024001393922009750751062900714,
    1140159000280527035400225092507540052527500919018900527105300540112501540016501270354000990510075900210064109430073807510631007140949013400273195702050068402490135001260342034300252013333380075901471833005640133055000165090702590008406090359001081554052100990,
    1471835005640227015500072221111550072622333333036300203036100030072102570016802030161000121142253502310020101610000626393903050700139392600975072721500119701331150002971421075500588021515570033003270754003150118115700198022121530054625211150011552949111802233,
    5151558005251515055800375056109020091510150559003000117135800221031515580040503391346006630727115400693034203450025209491334013651015155700750154518350216015110958004951535154601575070302610004213130958005070249013700126052525500112505150659002400929065300522,
    1140161000280609096100270022121550054603070362000630147183700564195702170068401050562000450510076100210094927260245713393926035490527105500540072105580031507551126011551005056100150010303620002103030162000150907026100084180505590021006090361001080721215401029,
    18353535035702309055800345020303630003003420347002520203016300012022701570007202010163000060721025900168092109580056715302149018900349183501008091715580076505090162000452554171103060012307580016101333342007590215155900330142107570058801181159001980249013900126,
    2454505017100963020500504101505610030029292542030450245450301710035433070178201471839005640245450101710092201590013211490938011550354330501782092727500170101330554001650703026300042035433030178205610914009150309096200189035433010178205150661002400641094700738,
    18270955009722639392105070032707580031505610918009150510076300210183535370357002212157005460245450901710013311540029705270358002250925075800525100505630015006454505029700949273002457012703580009902454507017100354330901782060903630010802490141001260645450102970,
    2030165000120354331501782020101650000603513910019890245451301710035927020159301471841005640227015900072064545110297007510639007140139393400975033913500066305252554011250735015400175034203490025203543313017820215156100330024545110171001140163000280118116100198,
    3592710015930515156200525056109220091506454515029700117136200221031515620040501333346007590357291401653070302650004209220161001320245451501710060303650005410151561007501511096200495072711580069307353542022050249014300126034918390100802030365000300949014200273,
    5100765002100641095100738093705540055515540535009900147184300564034203510025201030366000210303016600015022121590054607510641007140721056200315090702650008406090365001080755113401155024545170171009630217005040527105900540104529370261003513914019890945451403645,
    1330558001652309056200345034945060220515454514047250509016600045072102630016802270161000720351391801989064545190297009210962005670349450202205090101660001502490145001260705016600035011401650002801230762001610118116300198024545190171001050566000450919116200627,
    1471845005641421215901470070302670004225211158011550354332301782035927180159303494510022050751064300714030909660018906454521029700909016600063101515630075002030367000300515066500240020301670001205610926009150201016700006024545210171001393938009751045293902610,
    3543325017820525255801125032707620031503494514022050735105700770090702670008402490147001260339135400663022121610054605270362002250925076200525094901460027303420353002521125016200165012703620009902454523017100133115800297052710610054017494114048792163061101512,
    7210265001681142254702310064545250297007510645007140227016300072035927220159311631122016171749411804879011401670002806090967002700133335000759021515650033001181165001982163061501512051007670021013651013016900949273802457133939380354910452941026101045294102610,
    11333350025411421216101470075738070319209220165001320203036900030024545270171002030169000120357292601653020101690000607573805031920349184501008034945180220507573803031923354112502574014718470056403543327017822163061701512216315100283505610930009151139135401287,
    19380755010642529075801015072105660031522333347036300757381103192116619050250802212163005460354332901782116619030250815540541009900937055800555101505670030005151566005251515056600375052710630054006410955007380117136600221031515660040501393942009750249014900126,
    1140169000280133056200165010505700004505700501007000215156700330034918470100801181167001980123076600161064545290297009290663005220103037000021030301700001507573813031921005056900150092727580170118493333041580245452901710035927260159306090369001081163112601617,
    10151567007501535155801575034203570025203513930019891314136700728136510230169002454531017100963023100504024901510012605090170000450357293001653057005070070010452945026102309056600345056109340091507210267001680354333101782057005050070003070370000630757381503192,
    3592730015930525256201125016627050099002212165005460354333301782070302710004201270366000990133335400759016627010099007510649007140527106500540090707700023103090970001890570051100700020303710003003391358006630133116200297020301710001202010171000060515066900240,
    11661919025082554173703060100505710015015540545009900757382103192092906650052205700515007000645453302970016627090099006090371001080139394600975215738050558609491350013654535352605775024545330171003270766003150147185100564016627070099011661917025081902016900038,
    2454535017100641095900738056109380091507573823031920342035900252182727590243001662713009900357293401653036921060144918090969004860114017100028035433350178235540133006304545053401575022701670007213651027016900215156900330024901530012601181169001980166271100990,
    1171370002210315157000405020303730003006692305022080147185300564020301730001202010173000060349185101008016923060089705150671002400937056200555114225530231001662715009900369211001449142121650147021573813055860169230200897131413690072803513934019890721216601029,
    25503533052503563071402205024901550012615454534047250245453701710096302370050407210570003150735355402205036921140144906692309022080949015400273210703700018901692310008970570052100700035433370178206030373000540166271700990022121670054607573825031921045294902610,
    6410961007381149095401155255417410306035540137006300342036100252051007730021001030374000210215157100330011811710019801692314008970123077000161057005230070001330566001650757382703192090702730008409191170006270609037300108064545370297001662719009900669231102208,
    7351065007701545185502160034945340220505610942009150509017400045075738290319202454539017100351393801989013311660029709491354013650147185500564090101740001506692315022080705017400035013333580075901393950009750354333901782036921180144901050574000450114017300028,
    5700527007000603037500054216306350151229292558030450359273801593052703700022502490157001260907077400231020303750003002212169005460127037000099020301750001202010175000060525256601125140707730029418270967009720166272300990016923180089706454539029700922017100132,
    3491855010080907027500084034203630025206090375001082639394505070275733260564302454541017100963024100504142107710058834511741034680929066900522136510350169001662725009900751065500714075738310319218050573002100354334101782036921220144903270770003150669231902208,
    14212169014701849334504158072121700102907573833031920114017500028060909750027001662727009901749413804879335411410257450250951016500510077500210072711700069305700529007001175030600825014718570056402151573003300118117300198016923220089706410963007380645454102970,
    14070775002941467350304690051506750024005700531007000245454301710096302430050403513942019890527107100540024901590012603692126014490349453802205101515730075025290766010152550353905250035433430178203572942016530669232302208117503100082509490158002732639135902028,
    3751902014250929067100522070302770004207210574003150349185701008035927420159310150575003001163114201617016923260089707573835031920139395400975146735070469002030377000300515157400525020301770001205610946009150117137400221020101770000601662729009900221217100546,
    2151575003300245454501710011811750019809171574007650227017300072025555030231001230774001610255550102310016627310099033690114007590354334501782057005330070003751906014251467351104690013333620075906410965007380133057000165014718590056403420365002521827276502430,
    7050178000351314137500728030703780006321150374003151133336202541223333590363001050578000450255550902310011401770002802490161001260721027500168072721700119701331170002970369213001449010303780002102555507023100375191001425215738310558625211170011552639136102028,
    5270374002251175032200825092507740052511422561023100255551302310035433470178201270374000990221217300546115555060544511661937025080349454202205146735170469001692330008970375191401425052710730054021090675003780166273300990025555110231006692329022080751065900714,
    3751918014250570053700700016627350099014210775005880703027900042180505770021006030379000540645454702970064109670073806692331022080255551502310101505770030003420367002521155551005445020303790003002454547017100147186100564020301790001202010179000060351394601989,
    21631542028353045155702700100505790015015454546047250215157700330027527050153001181177001980249016300126027527030153003692134014490227017500072027527010153014673521046902211117500726025555170231007353562022050359274601593263913630202805610950009150949016200273,
    2752711015300375192201425057005390070021630645015121314137700728182709730097201662737009900245454901710016923340089710452959026100114017900028027527090153011750326008251475211303360072102770016807573841031920255551902310035433490178201393958009750275270701530,
    5151578005250641096900738034945460220506692335022080117137800221031515780040501333366007591407077900294027527130153005150679002400775290203045116619410250802212175005461511097800495014718630056413130978005070255552102310092201770013206454549029701475211503360,
    7810502009451467352704690024901650012603513950019890379180701422070302810004203543351017820603038100054016627390099006810301006480339137000663035729500165301330574001650757384303192020303810003002555523023100203018100012037918010142202010181000060731097400651,
    2752719015300359275001593077529140304510050581001500349186301008073510730077002151579003300379181101422011811790019801331174002970181090600513025555250231003751926014250781050600945012307780016102270177000720245455101710036921380144901810902005130275271701530,
    2752721015300379181501422030703820006309810710013230255552702310052710770054001050582000450681031300648016627410099007573845031920114018100028014718650056403810910008910525257401125010303820002101810910005130169233800897051007810021006810311006480981070601323,
    35151073010503563024101050032707780031511772514034650245455301710037918170142207353566022051103018200033038109140089105150681002400181091400513064109710073805090182000450681031500648012703780009903420371002520221217700546215738410558609010182000150922017900132,
    3491865010080781051800945070302830004207573847031920603038300054235505580126501662743009900349455002205142107790058819020181000381725237401955337503140148502030383000300751066500714020301830001209070782002310201018300006024901670012601393962009750275272301530,
    3543355017820755116201155254505660112527500961018900147186700564090702830008402151581003300255553102310011811810019806692341022080735107500770077529220304513654914059151475212703360027527250153007271178006930227017900072036921420144901810918005130681031900648,
    7810522009450981210602835016627450099003420373002520379182301422147521290336005271079005401314138100728011401830002802752727015300133337000759024545550171011555530054453417017500238051007830021015451867021600169234200897072102810016803513954019890681032100648,
    1330578001650275272901530056109580091507752926030450117138200221031515820040503391374006630515068300240024901690012619140781005320570054700700117725220346503751934014251511098200495025555330231007573849031920359275401593038109220089101810922005130221217900546,
    2555535023100603038500054114225690231025211178011550354335701782180505830021017515142060691819038100342020303850003014210781005880203018500012072105820031502010185000060681032500648034918670100814752131033603130057300930353007710126029292570030452949116202233,
    5252578011250735017800175034945540220505700549007000215158300330075738510319201181183001980645455702970036921460144903810926008910181092600513027527310153007810526009452554175903060012307820016102454557017100133117800297014718690056407030285000420919118200627,
    3751938014251015158300750146735390469019341775019380114018500028025555370231001030386000210303018600015016923460089703420375002520139396600975051007850021015540565009902766254104950072102830016809490170002731005058500150180909830048609810726013232554513507650,
    9290681005221175034200825032707820031505150685002400509018600045114909700115503491869010080351395801989016627490099005270382002250901018600015092507820052507050186000351125018200165012703820009903070386000630922018300132104529670261001050586000450221218100546,
    7832506029051805058500210020303870003009810730013230203018700012027527350153001471871005640201018700006030909860018906454559029700909018600063093705780055503810930008910570055100700018109300051315810926020250245455901710037918310142211030186000331725237801955,
    2151585003302103028500084011811850019805610962009150379183301422078325100290501333374007590721218201029116619530250858292951050461421218101470154545580472507030287000420985151002295022701830007206030387000540735107900770115555380544517515146060693354115902574,
    3751942014250570055300700116657050627037450166005550510078700210052710830054002490173001260255554102310027527370153006410977007380721028500168100505870015003420377002520369215001449090702870008422333371036300609038700108068103330064801662751009901527038200405,
    1330582001651142257302310068103350064811772534034651511098600495255451410765007310982006511313098600507038109340089106454561029700181093400513034945580220501692350008970781053400945033913780066313390378005070221218300546024545610171001140187000280609098700270,
    10150587003001819038500342072105860031514210785005880255554302310154518730216001662753009901139137801287078325180290523694914082110275273901530257530270600005151586005251175034600825014718730056411661955025080117138600221031515860040509290683005220981073401323,
    5252582011250663630504914075738570319209171586007650354336301782066363030491401230786001610351396201989142121830147033690146007590227018500072077529380304511665715062701365493405915013939700097502030389000300133118200297020301890001202010189000060669235102208,
    2555545023100275490702520100505890015021150386003150349187301008035927620159302754905025200645456302970060903890010807832522029050275274101530027549030252002490175001260275490102520021515870033002454563017100118118700198075106730071410452971026102549097001785,
    1471875005640527038600225010505900004502754911025200663631304914112501860016501270386000990590010300360036921540144905900101003600103039000021011401890002801662755009900221218500546131413870072818353573035700379183901422038109380089101810938005131166195702508,
    3543365017820783252602905059009050126011030190000330757385903192356302550105005900903012601365106101690016923540089702752743015300275491302520057005570070019623155047122181331006237032707860031505610966009150590010700360070501900003503070390000631166572106270,
    2754917025201166195902508064545650297007510675007140203039100030022701870007202030191000120590011300360020101910000605900909012600245456501710034945620220503090990001890909039000135013333780075902555547023100275491502520037918410142205900111003604669232906348,
    7810542009451535158201575027549190252029292578030450275274501530113333780254102151589003300590091301260011811890019819341781019380349187501008064109810073805900115003600669235502208034203810025207030291000420166275700990024901770012605900911012600721218601029,
    1140191000280609099100270027549210252010151589007500147187700564075738610319202212187005460255554902310313005810093035630257010501142257702310117725420346505700559007000590091501260033913820066303791843014220381094200891059001170036001810942005130609039100108,
    1171390002210275492302520357049051029074370541018500245456701710096302670050411391382012873451176703468092906870052209812138028350139397400975131309900050701330586001651467355104690035433670178206636323049140375195001425059009170126003513966019890590011900360,
    27500973018907527134602925068103450064807752946030451365650207605195757420758107210590003150727218601197013311860029714210789005880379184501422066363250491410452975026102175500508400073535780220522331183014520359276601593036921580144901662759009900275274701530,
    7832534029051365106501690070302930004207573863031920603039300054066363270491409171590007651934178301938064109830073809492774024570123079000161171701900015302030393000300342038300252020301930001203491877010080169235800897020101930000602490179001260590092101260,
    10050593001501865650508970034945660220511772546034650379184701422090702930008401471879005640354336901782038109460089118090991004860181094600513027527490153005900125003600781054600945193807830106425515154073950215159100330059009230126001181191001980561097000915,
    9290689005223322098501188027549290252009370586005550255555302310052703900022501030394000210303019400015011401930002806090993002700127039000099172103900035705900925012601015159100750051007930021018656507089700245456901710066363290491401662761009900221218900546,
    2752751015302538018300380116657350627025545153076500509019400045073510870077005150693002400590092701260075106790071421755019084000570056300700090101940001503751954014250705019400035013333820075903070394000631045297702610186565110897001050594000450327079000315,
    2030195000124957055801995020101950000603513970019890641098500738113333820254102270191000720281490702646030909940018903420385002520357297001653072711900069302754931025200281490502646136510670169015810946020250281490302646034918790100802490181001260281490102646,
    2754933025200359277001593116311700161725503569052500215159300330136565220760501181193001980147188100564028149110264605900131003600255555502310060303950005411422581023101475215303360066363330491411661965025080166276300990035433710178202030395000300281490902646,
    5100795002100663633504914028149150264607310990006511181491006237131413930072803791851014220570056500700022121910054602752753015300907029500084146735570469003810950008910609039500108018109500051307210293001680169236200897028149130264601393978009750645457102970,
    7551178011551181491406237174941700487927632762051031511099400495223311870145202754935025200281491702646075106810071411665739062700929069100522195702750068407573867031926319017000399011401950002806090995002700133059000165059001330036006810351006480949018200273,
    3751958014251421219101470034203870025205900135003600354337301782066363370491403494570022051421079300588028149190264607832542029050727219001197140707950029401331190002970166276500990025555570231005610974009150117139400221024901830012614752155033602521119001155,
    5700567007000921099400567020303970003005900935012600147188300564020301970001201230794001610201019700006028149210264611665741062700275493702520091911940062714673559046901902019500038022701930007202454573017100525259001125073501900017506410987007381581095002025,
    7210295001681365653007605147521570336018090995004860527109300540075738690319202814923026460590013700360153021890189021630671015120215159500330210302950008401181195001980703029700042060303970005415451883021602369494208211255417750306029491178022335025097901650,
    3791855014220527039400225028149250264609220195001320510079700210098121500283501270394000990133338600759036921660144903810954008910181095400513100505970015002754939025200669236502208090702970008417252390019550221219300546025555590231010452981026102175503108400,
    1980507004200245457501710030703980006325515162073951835358303570235505780126501050598000450198050500420016923660089705900139003600198050300420035433750178201980501004200249018500126010303980002103030198000151865652908970223311890145201140197000280275275701530,
    1471885005640227019500072019805110042007980707013721475215903360184933770415807271194006931103019800033059009390126007980705013720641098900738181903950034201980509004200275494102520034203890025207980701013720281492702646035927740159309010198000151163117401617,
    2752759015300375196201425254909820178531930514023250203039900030037918570142202030199000120669236702208020101990000602814929026460198051300420033913900066321755035084002735218602835075738710319207980709013720255556102310030909980018901393982009750721219401029,
    1980517004200755118201155022121950054603494574022050721029700168773322490508207353586022051581304704860059009410126022333385036300275494302520052710950054007980713013722750098101890021515970033007030299000420118119700198019805150042001662769009901530219101890,
    1140199000280609099900270019805190042005700571007000245457701710067763070554402490187001260510079900210210906970037827573370056430199110600693034918850100801330594001651005059900150035433770178206776303055440677630105544090702990008401991102006930281493102646]
  have cert : ∀ j : Fin 1250,
      let r := (rows.getD (j.val/10) 0) / 100000000000000000000000000 ^ (j.val%10) % 100000000000000000000000000
      let (x,y,z,w,t,a,b,c,d,s) := (r / 1000000000000000000000000 % 100,
        r / 10000000000000000000000 % 100,
        r / 100000000000000000000 % 100,
        r / 1000000000000000000 % 100,
        r / 10000000000000 % 100000,
        r / 100000000000 % 100,
        r / 1000000000 % 100,
        r / 10000000 % 100,
        r / 100000 % 100,
        r % 100000)
      let n := 8*j.val+7
      (0 < x ∧ z ≤ y ∧ n=x^2+y^2+z^2+w^2 ∧ (x+3*y+13*z)*x*y*z=t*t) ∧
      (0 < a ∧ c ≤ b ∧ n=a^2+b^2+c^2+d^2 ∧ (a+3*b+13*c)*a*b*c=s*s) ∧
      ((x,y,z,w) ≠ (a,b,c,d) ∨ n ∈ ({7,39,47,95,191,239,327,439,871,1167,1199,1367,1487,1727,1751,2063,2351,2471,4647} : Finset ℕ)) := by
    unfold rows
    decide +kernel
  let r := (rows.getD (i/10) 0) / 100000000000000000000000000 ^ (i%10) % 100000000000000000000000000
  exact unpack_initial (8*i+7)
    (r / 1000000000000000000000000 % 100,
        r / 10000000000000000000000 % 100,
        r / 100000000000000000000 % 100,
        r / 1000000000000000000 % 100,
        r / 10000000000000 % 100000,
        r / 100000000000 % 100,
        r / 1000000000 % 100,
        r / 10000000 % 100,
        r / 100000 % 100,
        r % 100000)
    (cert ⟨i,hi⟩)

private lemma unpack_lift (m p : ℕ) (r : ℕ × ℕ × ℕ × ℕ × ℕ)
    (h : let (x,y,z,w,t) := r
      0 < x ∧ z ≤ y ∧ p^2*m=x^2+y^2+z^2+w^2 ∧
      (x+3*y+13*z)*x*y*z=t*t ∧ ¬ (p ∣ x ∧ p ∣ y ∧ p ∣ z ∧ p ∣ w)) :
    ∃ x y z w : ℕ, Represents (p^2*m) (x,y,z,w) ∧
      ¬ (p ∣ x ∧ p ∣ y ∧ p ∣ z ∧ p ∣ w) := by
  obtain ⟨x,y,z,w,t⟩ := r
  dsimp only at h
  obtain ⟨hx,hz,eq,et,hd⟩ := h
  exact ⟨x,y,z,w,⟨hx,hz,eq,t,et⟩,hd⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5000000 in
/-- Each row gives a solution at p²m that cannot be a p-fold dilation.
The table has 95 entries per exception, in increasing prime order.
Each integer holds five entries, least significant first. One entry
has decimal field widths 5,5,5,5,9 in x,y,z,w,t order. -/
theorem small_lift (m p : ℕ) (hm : m ∈ ({7,39,47,95,191,239,327,439,871,1167,1199,1367,1487,1727,1751,2063,2351,2471,4647} : Finset ℕ))
    (hp : p.Prime) (hle : p ≤ 499) :
    ∃ x y z w : ℕ, Represents (p^2*m) (x,y,z,w) ∧
      ¬ (p ∣ x ∧ p ∣ y ∧ p ∣ z ∧ p ∣ w) := by
  let exceptions : List ℕ := [7,39,47,95,191,239,327,439,871,1167,1199,1367,1487,1727,1751,2063,2351,2471,4647]
  let primes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499]
  let rows : List ℕ := [
    200001000010002900000000600001000030000300018000000021000020000100001000130000000060000200003000010000700000001200001000030000300003000000021,
    200049000010005900000012600002000150001500057000000330000020004900001000110000001260000100023000070003800000016100002000150001500027000000330,
    100023000070012200000016100002000550005500083000002310000150003000021001010000018900000500010000070009700000021000006000810000300011000000648,
    100098000590014900000247800025000540005100159000007650000060000900003001610000001080000900029000060015300000052200007000830002500110000002905,
    1900038000070025300000106400006000810000300221000000648000180002700009002170000009720000200001000010020900000000600006000030000300193000000054,
    100023000070029800000016100006000690002300279000002208000060000300003002830000000540002500054000510026100000765000081000530000600249000002862,
    300009000090039400000018900009000810002100358000002835000230004900017003580000027370002700081000810032600001530900005001350012300282000012915,
    5400033000170045300000336600015000810000900434000002025000570002700023004260000039330003700074000070040700000259000017000490004100394000004879,
    5400027000270051700000437400186000930009300457000051894000030009800027004950000022680000600041000090047700000073800021000090000600473000000378,
    18900129000020056100000541800054000330001700597000003366000740003700037005830000082140011700169000060051900000912600062000310003100521000005766,
    300054000330067700000178200006000450004500661000002970000270009300017006300000047430005700114000210061900000957600006000410000900615000000738,
    600081000030073900000064800169000130000200713000001014000210007500050007110000084000002100081000330070600000623700085001870009500658000053295,
    1900038000070082700000106400133000570000300810000002793001110007500014008010000077700002600169000410075500001385800029000870008700738000017661,
    6600003000010092100000013200125000970006500902000031525000740003700037008870000082140008100289002430078600015284700033000090000300838000000297,
    24900166000090095700001792800021001710011400965000028728000270009300017009660000047430001500030000210094900000189000015001250011700918000020475,
    200049000010108100000012600033000540001101059000002574000050002700003010500000002250002700087000180102500000469800033000750000301010000001485,
    6200031000310115900000576600169000130000201133000001014000330014700027011300000103950010500162000030109700000567000130000650000101099000001690,
    11400057000570121700001949400027000810008101214000015309000270006600003012070000011880003800121000190118100000752400027001450010501158000027405,
    1500155000060131100000279000081000810000301294000002673000180004900033012870000041580001500055000090126600000148500018001230002701229000006642,
    700021000020006500000016800007000030000200043000000042000010001800011000230000001980000700003000020001700000004200005000090000100007000000045,
    100033000050017800000016500002000490000100135000000126000050002700010001150000005400000100078000650003100000234000001000330000500074000000165,
    1700081000650027400000994500031000300000500265000000930000130001400013002550000007280001800077000770020300001155000001000990001100166000000693,
    1000015000050044300000030000049000350000700414000001715000130006500010003750000016900000100047000180036500000056400055000150000500326000000825,
    1700195000910056600002320500077000210000700550000001617000450003500035005140000057750001000015000050049300000030000065000700006500441000018200,
    1800077000770069700001155000011000810004900674000006237000050023500090006190000141000004700121000010063000000155100025001770005900602000018585,
    1700225001730088600004411500038000190000500867000000760000250004500005008540000011250003800057000190081500000433200045000350001000791000002100,
    19000095000250105900001900000038001210001901035000007524000910009800091010050000356720016900039000020096500000202800035000250000500942000000875,
    6500065000450122600001267500001000780006501201000002340000470023500090011650000437100004900021000140112900000205800049001300011701103000038220,
    13000207000130140900001794000046000690002301415000006348002350013500005013660000105750003800019000050131700000076000035000250000501242000000875,
    5000079000630160100001659000035000150001001567000001050000090000700002015050000000840012200183000610147500004465200190002850009501411000108300,
    16200035000010174700000126000023000990005501726000011385000350028500190016570000798000004900021000140167900000205800289000950000701614000011305,
    2500045000050195400000112500009000250000701942000000525000500024300019019010000153900000200289000810180500000948600065001690001101758000009295,
    17500150000350216700003150000007000030000202167000000042000630013300077020980000307230031500245000700202700010290000049000150000201979000000420,
    1800065000650236500000897000035006300038502209000242550000630004900049022900000113190012100098000830223500003834600029001620012102195000034452,
    17100343000380252500006144600090003430000702479000016170001300006500001024750000016900002500177000590242200001858500063000490004902390000011319,
    4900021000140274100000205800162000350000102699000001260001690028600009026710000223080019300405000550259000009553500035003330007702594000042735,
    1100042000250289100000231000325006620063702709001204840000020021100081028450000075960005500342002530277100014421000299003220029902715000385112,
    9000385003850306700028875000041003380004503047000031980000090063700130029710000518700015500567002030292600028318500045000950005502914000015675,
    300027000070007000000031500002000150001500043000000330000010000300003000340000000210000100014000010001500000002800001000030000300013000000021,
    2700075000070018200000220500022000330003300149000003630000010003900039001180000009750000200075000270008500000153000001000390003900070000000975,
    9300030000050030700000186000031000930009300262000020181000110019800009001990000037620000500061000090024600000091500002000750002700197000001530,
    3500105000010047400000115500007000270002100458000001197000090000900001004180000000630003900169001260034300004258800069000690000100350000001173,
    3800057000570065900001083000014000750002100605000003360000020000300003005690000000300005700025000030053800000085500063001190000300482000003213,
    700135000350076200000535500002000750002700743000001530000270000700006007330000003780006200093000930069100002883000098000990009900671000040194,
    100066000270101900000099000022000930007700945000014322000110003300033009380000025410000900009000010089800000006300033000770003300866000007623,
    300007000030118600000006300003003630009101082000015015001470013800017010990000164220003700243001110104200004695300066000110000901033000001188,
    18900121000690133000004781700018000050000501323000000210000020007500027013070000015300002100175000750122600002047500049000150001501226000001785,
    1000045000290156900000261000098000150001501553000002730000460006900069015250000158700004500049000060144500000189000042003570005301315000037842,
    10500119000510175400002677500069000690000101718000001173001860015500105016310000781200009900191001540161700008824200005001890002101586000004095,
    16500189000110191000001732500007000030000201899000000042001470008300027018500000156870000900578001890174100006426000009000070000201803000000084,
    13500049000060214100000378000037001110011102126000028749000860012900129020950000554700006100075000390200600001189500045000490000601939000001890,
    3900169001260238300004258800042003570005302351000037842000140007500021023090000033600012100189000210225800002148300361001470000302138000011571,
    4500289002850256600013081500027000070000602557000000378003380025500255024670003116100000200021000210246100000054600147000830002702414000015687,
    16900231000420278900004804800046000690006902747000015870001330039900243026780002405970030100315000100263100003612000007001350003502622000005355,
    33300259000740297900011499600063000700000502967000002730000590002700021029540000037170001800209002090287100005141400003002890026102846000031059,
    2100161000090317000000434700081000810004903158000017577000050018900091031260000122850002100371002430304600009015300153005750013802975000211140,
    27900279000310339800006054300050002070020703353000084870000850005700030033370000096900017100046000230327900001048800022001650016503193000039930,
    200021000210010300000054600009000490002700038000002457000010003300033000140000007590000200003000010002900000001200001000030000300019000000021,
    1500054000050027700000099000003000790001800209000001422000100004500029001770000026100000100033000110016200000029700009000070000700126000000231,
    8100025000130045000000292500001000660002700413000000990000070002100002003990000001680004100045000180035500000369000018000190000300301000000342,
    4500065000260068700000663000141001950014300590000100815000030007900018005890000014220000700027000210057400000119700063001540000700489000006468,
    4900342000430087900003431400011000660005700863000006270000290005700027008060000049590003500105000010076200000115500002000270000100711000000072,
    500027000100110100000054000015001050001401057000003360000540012500045010330000175500000100150001230098500000615000081000550005500978000015345,
    8100005000030145000000040500001000330003301354000000759001010018900003013180000063630009800009000090127300000138600081000980002701231000012474,
    4100045000180168500000369000135002050001801609000022140001420013500071015750000447300000900025000070153000000052500001001180000901467000000708,
    5400033000170191900000336600007000210000201881000000168003780010500055018190000554400003300054000110176300000257400027003630003101706000021483,
    6200093000310222900001153200147003050004502186000057645001150062100230020670002856600008100063000070205400000359100315002450002101898000046305,
    20600103000810249300005191200001000330003302446000000759001530032300054023210000697680002500142000090232500000426000002000030000102271000000012,
    5900027000210273800000371700023000690006902698000011109002430014700019026260000251370004900177000870261400003593100022001410004702559000012408,
    9800125000990304500004620000063003740005103007000047124000090017500175029820000278250004600621000230278700003808800046000690002302757000006348,
    5400033000170340100000336600007000210002103382000001029000330024900083032740000356070000700027000210322600000119700066001830006103083000032208,
    300189000380368900000478800041000450001803635000003690000810009000013035750000070200001800019000030349900000034200189001290000203433000005418,
    4500385000660396700004851000015001050001403907000003360000060017500063038650000094500001800049000330379100000415800031003330000903718000010323,
    20700361000690425800010619100105005810037504162000392175000210036100138041830000550620035100098000390408700003931200046000690002304083000006348,
    6300169000380450900002074800067001260000704491000005628000150010500014044530000033600012600287000250436500003444000011001350007804315000012870,
    1800289000150485500000918000287003150012604765000180810000100039900255047230000678300011900507001210463800015315300182002730009104539000099372,
    300098000270011300000226800003000750001900058000001425000020000300001000690000000120000100014000010003900000002800001000270000300005000000099,
    1500089000810038200001201500010000150001500317000000750000030004900045002540000022050000200075000270022100000153000002000750002700161000001530,
    2700050000090064700000189000025001350001500578000005625000860012900003005450000041280009100039000260050100000709800045000050000500426000000375,
    3500189000210096200001102500075000390001300922000003705000070000300002008430000000420002500075000300081100000600000007002650008100678000016695,
    100261000490131400000426300001001830007501214000004575000090004900001011460000002730000500249000060106300000249000075002430006700974000045225,
    100381000390151400000495300003003630000701462000003003001300019500195014470001267500031500077000130138600001501500026000390001301395000002028,
    13500055000150205400000742500055001650016501906000063525000750010300018018890000092700003500171000090180200000598500063001190000301750000003213,
    5000273002730235900012831000001002050006302298000004305000630013300114022450000430920001800331000750214300002979000011001350007802081000012870,
    8100289000010270600000474300047002350009002655000043710000990018700165026260000925650003500105000100249900000420000025001530012102466000030855,
    1700729005510303000025290900190002850009503117000108300004340065100651029090014126700014200213002130289700015123000035001050010502746000025725,
    6500195000780354500004056000021001250006303466000014175000150024500225033140000551250004200357000530328300003784200550003630036303131000678810,
    49000075000750385100006825000018001690010503823000024570000050024900006037370000024900028700315001260369100018081000179005370053703550000672861,
    40700495000110427800006715500006003350001504285000006030000780037500065042250000624000018200273000910403500009937200014000210002103911000001470,
    2200033000330482300000363000009001210003104794000005115000410004500018046570000036900006600245002430456100012474000259003150000704362000027195,
    28700315001260521900018081000001000990001105154000000693005950073500105049820004373250016900195000870495400007351500075003500006304865000056700,
    500249000060564700000249000001000780006505541000002340000490016500102054830000392700025301449000990517000046223100310004650046505243000720750,
    2300099000550606600001138500009006460004905949000027132001250005100010059550000051000006600165000850581500003927000102005130001705767000040698,
    25400381003810637100048387000098001470014706367000072030001310039300393062900003603810014700399002660618500027371400315006650000506078000049875,
    2700606005050685100026361000289003570005106770000103173000330006900023067300000053130072200605005310653100147972000135003300012506443000123750,
    100003000030017000000002100003000980002700037000002268000110006300011000420000016170000900037000050002600000055500003000270000700013000000315,
    4300090000090043700000387000001000330000500354000000165000010003300033002900000007590001500011000090026200000049500005000900005500171000004950,
    14500051000150071000000739500098002430014700593000097902000450008500075006220000191250000300363000070044200000300300002000450004500475000001710,
    12100189000860107100005959800014001050010501025000016170000100007500075009370000082500000100149001260089100000625800049000750002700814000007875,
    500195001950147400002437500035000630000701374000002205000180037700377011670001244100001500245000900119300002520000011000750000301126000000825,
    5500015000050174600000082500330002970018501615000256410000090001700015016540000007650013500119000210158200001606500075000550004501558000012375,
    4900147000350229800001543500363001830001902110000038247001180017700033021070000272580000500027000100202500000054000070001050003501959000014700,
    3500069000460267300000966000055005550018502514000152625000270009300017025180000047430016900165001650241000011368500002004410026502277000033390,
    200165000210304100000231000133001380005702977000036708001290021500027029420000290250076500493000170264600012571500063001190010502762000037485,
    300189000380353500000478800070001590001503505000011130001170016900050034410000354900042900150001430322700015873000049003570004203055000034986,
    17100323002850394600027616500175002700000503867000015750000490013500002037230000025200005400357001750367300010710000290004350014503561000252300,
    4300090000090434300000387000162000450001104279000005940000500003300033041890000056100002100189000490415400001543500099003850005704046000065835,
    16100150000910483300006279000507002420000904775000038610002250025300011047340000265650000100150000410452700000246000111000750001404373000007770,
    3301225002970524600030145500022015510025505129000263670005940027500129051670002554200000700126000770511500000970200005003900003904885000011310,
    58900750005270575700150195000159001590002505762000024645000660029100097056650000640200020700315000460553700007245000025001770005905454000018585,
    10500035000150632200000472500162005950056106143000706860003330016900035061260000505050004900147001470601000005042100075002750004505914000037125,
    11100595001530675800019813500035002550003006689000017850005940050700235066130006048900013500595003570647000043375500003014630067506274000197505,
    500165001650715400001897500183003050000907118000024705000140002100007070650000005880034301218000290682500023020200094007050070506775000728970,
    2500142000090771300000426000115003450024507578000205275000410033800045075210000319800005000831002770735300026592000017001530000707218000003213,
    100161000990006200000531300022000930007700031000014322000050009000001000070000003600000200027000010004700000007200001000230000700027000000161,
    9900077000140050900000739200018000770007700401000011550000990005000011003250000046200000200121000730027300000481800005001890009100106000012285,
    2200093000770084100001432200002003270010900697000013080000190001400007007410000005320001800035000350066700000357000199001990008100478000077013,
    13300350002470120300022477000171001210008901190000055803000020008100049010990000026460028700738000070071500006199200001004690013400825000014070,
    17500323001330171000014696500029001890000101598000001827002500056700005013670000378000016900134001210140700007664800037001260003701313000012432,
    27500114000490202100004389000005000900000101969000000360000220009300077019310000143220027500550000630175700016170000110005390004501741000078540,
    16900162001310268100009196200250000210000502501000003150000290018900001024700000018270019900689006370216600095977700182002730000102273000007098,
    15300185000850311800006604500166002490001103005000021912000580065100203028670001887900002900203001620282700005115600049003300024502699000129360,
    19000045000130355700000741000369000410004103470000025215000180013100049034510000110040016200011000110326900000257400018000770007703235000011550,
    1400927007210397100033742800331006620034304023000713636000990005000011040310000046200003500054000010381500000063000595001190008503546000111265,
    23000961005390450900109802000121002380000904531000015708000260016900121043530000334620008100730000050425900002628000181003500018104191000202720,
    1100718004410501100016585800125001210000905006000009075006970254100221041260020930910016900286000090485300002230800098001250004504753000024150,
    10700107000010565800000224700901001530003405549000091902002330105300689054020014448330004700385001100528300007238000182002730000105107000007098,
    15400131000990630700006052200455008190036106194001011465002110117300833059180017325210013001309002210583500051051000013006380063705661000232232,
    4900330002450684100012936000338002730000706731000028392001210059900175066060002306150015300017000170649000000433500306007810053906305001115268,
    33800741000190735100011559601071010430014907094001010667000630126700023070660000874230083001377009130678700419067000310008370045506853001015560,
    49000539000110790500008085000009006370063707778000193011001460240901111073270029197080045000143001430759700015873000207000110000107574000000759,
    105300013000070830600001064700005003210004908330000011235001430157500143081100004654650019000561002090809500031977000130013090022107899000510510,
    112500038000070895300001995000874008510016908793000840788001900070700133087750002686600042500357001870864200033379500005004420006508433000017680,
    3700074000070021500000259000001000980000500109000000420000060004500045000830000029700000500009000010006200000004500007000050000100041000000035,
    1300065000490060200000591500006000810000300475000000648000070000500001003980000000350001700049000410035000000487900038000190000500269000000760,
    2700063000270098200000510300003000990009900890000006831000030045000033007310000089100000100098000050076900000042000150000750007500623000033750,
    3800019000050148700000076000027000570003301402000005643002250029400027012230000510300010500042000030123100000189000117001170001301098000010647,
    28700343000470198200009442300105000930004201859000019530000100000500005017390000001500004100361001690160600009114300121002460024301485000170478,
    1900098000490236500000931000105000420000302281000001890000410004500018022410000036900007500150001050214900004725000050001870018702099000072930,
    300234001950310700002106000017002450000102902000001785001950019500135028540001140750000100098000050274300000042000338003430000702617000034398,
    29400375002970358100041580000231000990000303490000006237000150003000021034150000018900011500391001190326200012316500075000710002703162000009585,
    6300027000180412700000340200318001590015904025000151686000750015000105039970000472500000900765001020371300005049000054003690008103731000059778,
    37800123000750478100007749000310001550015504741000144150002430046200033046430000873180016900270001470440700013923000351002730007804145000127764,
    15000399003990535300039501000170001150001705255000015640000690016100069050460000333270013100343002030499000018615100153014620014704653000460530,
    2100273001950587800006142500017003610027505786000088825001690007700022056750000140140009400047000470563500001325400297005730046205453000794178,
    300234001950655100002106000165001100004506513000029700003700018500025064190000462500016900270001470612900013923000003005670006305902000016443,
    36300279000150729800004603500003000810000907270000000891003710026500053070460000983150033000055000450692700002970000430001610011506625000138460,
    4900245000020793700000441000039006750035107778000247455003750018900021076780000425250005000375003750750300020625000189004170021007379000262710,
    5400369000810856100005977800529003570035708370000648669000500037500375083010002062500031501215004950803800140332500147007110017107990000283689,
    8100559003510917400031695300050003610002509065000025650000090052500198090130000623700069300253000210879000007969500175000700000508777000005250,
    27300351001190969000018099900494002470006509643000128440000060004500045095750000029700050700243001210939000020463300035003990006609273000043890,
    202301001951019700009204000035009100006510247000086450002750152100738100590021106800075000105001051000700014175000165000660004909783000023100,
    1300065000490031400000591500010000750007500177000008250000010001700013001460000002210000100033000050008200000016500001000170001300055000000221,
    700055000110085400000115500021000570003800675000005586000270008700018005530000046980008100081000490048600001757700002000910006500367000003640,
    100039000390138600000097500075000980000901263000005670000010000500005012100000000450001800135001350107500002673000033001470002700902000010395,
    1000245000050208100000315000050001210000701973000004620000090017100087017900000148770024500081000090172200001039500013000650004901562000005915,
    13300095000190285800001263500021000750005002625000008400000020009100065024470000036400002600319001430230500005805800006001210000902151000001782,
    1900323002470331000007978100023001250004903214000012075001020076500765029650008583300016500110000450303300002970000118001770003302973000027258,
    13500605005850431400067567500329001750005004085000065800000030009900015040420000014850000500025000250386600000112500054002210003903741000023868,
    23400507000270507500008213400037001850001004925000007030000350017500050048070000192500001000245000050462700000315000098000390003904455000010374,
    5000777007770570900061383000077000700000505695000003080003510009800039056250000393120015000189001890533300013041000243002550001405271000032130,
    45500715003850669400097597500023001250004906698000012075001530076500765064900010534050025500385000210621000005890500181003500018105857000202720,
    47500526002630754700059964000007001550003107406000005425000150039500090071010000355500002100330001050704500004158000237007650073506790001269135,
    3500175000500829100001925000287003610000508162000027265002020024500101079910001060500015000189001890793300013041000693006300004507705000249480,
    300198000810923500000891000735001650016509146000259875001020076500765089950008583300000200325003250863500003315000385003870006308334000148995,
    7500375003751028600025312500387003870007510226000168345003510093900286098910008056620000700182000130976700000345801025015730106609103005804370,
    22600791000231115500010915800486003630031510987000561330002050087500287107900005811750009800319003191058500022776600549003050014710398000288225,
    4700121000011207000000155100385002300016111825000212520001580118501185115950020595300002700375000811147400004252500054011950071711217000774360,
    36300159000211295000003672900147007350000612757000039690000230023700138127170000436080017700118000271242300002230201078013230050712237002900898,
    51301398006991356500262963800098000090000913605000001386000340083300625134470004343500005100459001751324200012316500486004290042913051000810810,
    49700355000711471400017643500182002730002714487000042588000570025500095143700000532950001501095000551409400006022500609005670009013757000328860,
    5800029000290036900000504600007000030000200239000000042000110006300011001580000016170000700027000110009800000069300005000610000900029000000915,
    4900121000090098200000531300090000490000100779000001050000550007700013006420000050050012500121000090055400000907500065001890009100386000045045,
    20700098000230158900001932000007004830002601387000012558000850015500034013890000210800007700033000220126100000508200002000010000101059000000006,
    15800079000090241900000758400199001990008102270000077013000010068900689018420000723450003800297000250199300001881000025003610000901774000009975,
    20900627000220324700008276400049006810022702954000195447003410077500011027060000903650025100753003610255400070104300035003330007702470000042735,
    34300287000430383400008638700289001890010703706000114597002250012100049036460000404250032500273001430349000019519500002000810004903449000002646,
    4500161001150508600004105500035001450002904746000011165002500006300005046730000063000080101445010700401900485673000081005890017504294000185535,
    16900247000630590200006743100338001470001905693000031122003330004900037055580000240870001900057000020536300000068400035009270033805063000281190,
    16200455004550669700049959001006005030050306477001518054006890068900477064340014241630005000007000070618300000063000049000650006506114000015015,
    27500351002860780500037323000333002890003707742000077367005950072600119075590004712400008900361000810719800007609500245001690009006791000084630,
    700266002070877300003670800245000100000108571000000840001210101000115081690002555300017100247000260815900003705000101014030109807757001700436,
    93100783005510950600204806701025029250063708918005876325002380042300007092450000335580012100155001550918600008695500875003610008908934000295925,
    96201521008331050700446464200215001290007010621000054180016430195300434101630042783720046600233002330999300032573400001010290038609605000056742,
    3800171000291192100001322401557001730002511750000127155001300062100299114910003767400009101521012531113400190581300938010990073710707003239852,
    11500639003551292600041641500497012780042712661001637118062140310703107099630579206940060500010000011224900000198001550002170021711955000605430,
    28900021000021396900000214200125004410016913690000184275005220076300203135290006638100029900715000651326600021378500875003430001713050000104125,
    205902349007251465000806098500065007930011714770000154635003380074100019147010001155960009101521012531424600190581300242002590008114309000102564,
    95501719000011569400010027500638003190031915729000610566001710034300038156070000614460019900289001171533400013193700011017710108914990000642873,
    100095000951704600000370500473006490000916754000083721001170118300047165940001668030045501690001191626900080444000685001370004515938000084255,
    600121000090036100000178200005000900000100225000000360000020002700001001710000000720000700098000070003300000137200003000490004500019000002205,
    200075000270100100000153000083001740014500759000072210000180004900033006550000041580004100123000150057400000676500011000030000100450000000033,
    200153001530161300001071000049000750002701486000007875000540035700005013730000107100002500153001210126600003085500035000630000201071000001050,
    2700035000210245800000283500009004250032102258000081855001350017500105020980000708750002900189000010203400000182700003000490004501834000002205,
    22500037000140335100000777000117000910003503078000017745000270027000031028610000167400000300049000180273500000100800375007350012502386000380625,
    6500234000450390500003042000021005950001803727000021420001170016900050036990000354900016500245000450355400005197500169001470002703490000025389,
    2600039000390515900000507000001003330033304790000024309000700010500105047410000367500001500267001700452500004539000117000910002604395000014196,
    8101225001210586200025294500133003990027005761000263340002610002500021056380000091350007500327000110542600001798500015002450022505218000055125,
    27800417000030680300002335200003003990001006671000003990003380001500015066050000066300005400357000050625700001071000175003780011906183000149940,
    27000625002250789700043875000507008470000307798000063063001330034200007077130000199500000100039000390730600000097500001002490005106886000004233,
    1000015000150889900000075000735003930014508650000398895001260118300735082270012039300008600363000750826700007095000005015390017107918000094905,
    55900507002700969700065403000190007350009509561000219450002430125001089092330024502500032900705000070928200006415500021011830025509026000208845,
    16500245000451083400005197501050000890006310717000112140000590050700295106140002185950027000885002951009900069030000106007350005309771000111300,
    20301575004061197300115101000213007980000711987000056658008670060500486116110015147000080100623001781141500066536400665006900028510931000917700,
    2500153001211312200003085500023009180002712883000042228002650076500170126810004054500009701809000751229800029245500045000490000612223000001890,
    48100585000131414200009379500306005950024313867000481950001980008100049137450000291060047500686001531344300047481000845010350011513194000740025,
    56700119000271519000004819500202001350010114991000072720004650127500775148420025691250030900210000071457300002163000315003430004214501000092610,
    12601183007351597100120393000075001470000115962000002415003990057000037158090001476300019501365001821548500056784000126015050110515225001995630,
    2101141004891723400033887701323014340119516847006926220006750049000225168410006142500018300061000181658500001098000525009610012616133000566370,
    300111000140039100000155400013000130000900258000000507000140002100007001830000005880000500027000100010700000054000003000570002900037000001653,
    9900049000330106600001039500022001410004700837000012408000940014100141006670000662700000100150000410060900000246000058000870008700461000025230,
    100047000180173700000056400022000330003301589000003630000130011700063015100000106470000300049000180136700000100800022000330003301145000003630,
    9800147001470261500007203000003014750002701990000023895001890007700021022460000145530001100198001210216900002395800098000150001501957000002730,
    22500046000110357900000759000133011730042503042000780045000900056700343029950003307500002700391000510289400003167100010001470000302695000001470,
    6300289000620416700004426800015000110000904030000000495001530003400003039530000021420001900399003500377100012369000106001590005303729000033708,
    1000147000030550700000147000735003550000905074000067095000050013500123050620000129150012200183001830483500011163000015000890008104694000012015,
    1700225001730639000004411500063000910007806173000024570001470027000145060170001278900001100363003630578200009183900031003630001405571000014322,
    47400289002250725900036261000015004790044107106000150885000350040500126070490000718200006600183000610668900003220800015001230000206617000001230,
    48301431002890832600130554900013005070024308374000086697002350027000057082370000803700018900007000060779900000151200855005390016507286000592515,
    5700475000030949000001111500594006490056709221001471932002700024300037089030000599400039500375001140881900022515000525007490000908566000101115,
    42900177000261037900005062200270002430003710235000059940004500040700407099930007203900015000621000610992500012627000243010470034909658000838647,
    12200183001831156900011163001155005940001111425000152460001980020900033113470000413820002200033000111083300000145200545002100002710447000068670,
    84100266000991287300025456200179002940000112825000007518004230060500005124380000542850156502817003131180200440860500005007830053511682000139635,
    4301083001471397000018872700098001470014713789000072030005780072900063135370003084480006300287000331327000002841300375000410000913046000009225,
    12100726006271509100075867000169004590005114818000093483000030018900038146770000047880035402891004591407700265393800077002410019814157000111342,
    102500961000811617000062914501161010250008115934000714015007290038500015159140000935550008602871004731529100131683200110008670000315467000028050,
    104300483004471707400136737300095013110121916950001737075003150046900201168860003587850006900689001171658600014262300045016820121516247001385910,
    107100119000211841800006747300274004110001118147000045210002420050700049179970001201200005800609006091768900045918600021015330007717198000118041,
    700051000060042100000071400003000590002700262000001593000170005100051001780000060690001800035000350010300000357000001000030000300077000000021,
    100189000210110200000182700165001250002700862000022275000810008100049007220000175770010500119000510063400002677500018000770007700489000011550,
    300169001530179800001392300018000490003301657000004158000170030600011015510000078540012100243001020139700008078400055000150001101194000001485,
    3400189000270273100001285200027001210011702578000027027000210058900399022420001855350028500155001140224900010602000118002430018902017000133812,
    8100133000420373700002154600005005290008103390000023805000030009800027031990000022680035700042000230302500001642200207000460000302807000003312,
    200045000450435700000171000050006630066304097000483990000030002700007041260000003150000100150000110396900000099000002002310023103881000019866,
    45000077000770572700006699000015001050001405359000003360000570034300162052690001005480000200231002310504100001986600021001750003904894000012285,
    8100081000490667000001757700375002970000506422000027225003450016100009062740000217350005100459001750603400012316500063007250004205777000073080,
    22501575007220739300191520000722005070036307381000961818002130012100054073610000421740004300693000220694500003973200015006050054906854000211365,
    6100075000390883000001189500117010010046208683000702702002750055000063085770001617000033001463011970790700342342000099003190008707666000077517,
    17000765004930986700075429000169007050070509626000980655004770036100039092740001178190015400189000110921300001663200251007530075308918001323021,
    4900486004111081700025893000105002170013510678000087885002300131100735103390017436300052500529000751034600025357500561011730001710058000219351,
    42900686004291203500100900800090006050038111971000377190000210044200273118270001113840038700473000211128200008939700051013500000110829000016830,
    14700578005131343500061047000057002550009513378000053295001580121501185128830020903400027000031000151276100000837000361000930009312218000075981,
    12100081000631461400002702700030001150000314383000002070000540027500099141490000564300071400075000011382500000714000850010710107113501004187610,
    71401701002771566100178000200098004290042915451000354354000110067500049152940000311850101400663001191495100060333000625006750031814737000954000,
    287001071003691664500351288000245010890044116654001042965004410060500270166010006444900013401407003511616900076822200315007490030516134000685335,
    40702478019471756900806836800717003570017517758000426615000900052900351176110003229200028900406000091730700004141200949002190002617055000102492,
    100099000111924200000069300049004860041118923000258930006300258502457184270127026900004301161001291843400018305100002025410042717823000169092,
    2300069000690044600001110900029000870008700262000017661000010002700003002060000000990001800035000350011300000357000001000030000300083000000021,
    3500063000020120300000105000057000750004700950000013395000110013300081007740000131670009000049000010069900000105000039000270001300538000001989,
    200027000010195300000007200030001150000301783000002070001890021000065016790000655200002200243001470151100004573800033000690000101286000000759,
    3900507000490290600004613700025001750006302778000019425000090047500019024900000116850025000021000050243900000315000133003990000302162000014763,
    46500217000450399800008788500338006090060903581001124214002450013500078034370000655200046500123000620324700007626000061001830018303022000078141,
    12100243001020468700008078400049004050039504494000223965003150046900201044060003587850033500207000450426200006934500038003990039904159000197106,
    9800039000390619100001037400213001210005405771000042174000180004900033056930000041580015900159001210543800008220300177006860017705227000312228,
    8700290000150718300002088000007004050013006927000032760001650089300855066580013261050012700127000090652200000952500049005700000506249000015960,
    2700245000300818300001512000150003610000908011000025650003150065500399078940007840350043400651000270748100014452200513000190000607421000006156,
    10300309003090950600022278900002001530015309431000010710001500036100009092590000256500091301494007290856100384555600243005790001108246000057321,
    2900203001621067700005115600013001170006310430000010647001610022500171100100001376550002100345000550992600002656500029000870008709682000017661,
    32500507000271166200009886500007013580047711421000215922006570124100051111740004579290067500083000631115800007843500198002250009710925000096030,
    9900018000171300700000336600507000910002112914000031941000270002700001127580000002970009801647016471195100265167000189003710027911750000310527,
    35100169000811449800009582300867008470042614363001672902004070066600013139830000952380002200729004411372900023700600363005290016213157000355212,
    9100351000031574600001064700125002430021015497000151200002170124200093151990003593520058500338001471490300031941000357007310038714642000875007,
    133101281002731689400201501300511015210001416587000239148003630019900018164930000394020002101141004891611800033887700058007830002915897000060552,
    13500529001261823500017388000885003540000117969000024780000060006900023179110000022080044100025000011749000000241500522004410004117399000149814,
    11700247000381923900003853200275001660008119155000082170007670050700118189690004187820049400247000091865100003853200162000670000318409000003618,
    17500511000092073000003832500511002190001420397000045990006250095400539201990018364500024200261002611990100026987400391001020000319403000009384,
    1100075000030045400000082500003000390001300290000000663000090019800067000010000132660000100047000180011500000056400001000810000900019000000513,
    300175000660119900000693000102000850002100953000010710000150003500015007940000015750005100051000490070600001035300031000990000100534000001023,
    6100183000300195700001830000045002450000501782000006825000070056700063016180000251370007500350000630150500005670000001001210006301290000003003,
    30900175001260294700012978000169007020010502707000212940001020008500021025490000107100004500095000550246600001567500049001660000902211000006972,
    8700015000010405800000043500250003150031503689000362250000050036300027034540000084150012600041000250330300000861000215002700002703035000046440,
    2100553002370469000011447100035003990006604543000043890000390016900021044740000106470017500189000530430200005008500021002430005004219000018900,
    1500245002250622600005512500005002350009005811000014100003430018900125057180001433250024200121000090547500001379400021000490002105314000003087,
    4100123000150723800000676500014001470014706985000026754001110025900111068140000862470006300385000290655800003349500017001380002706317000007038,
    902206001690794100017206800567001210006208055000085932000100010500105079910000136500037300729000900752900030213000057000210000107490000000399,
    73500055000450955400005197500342003250003909487000088920000510005400049093310000107100001300611002340880500009531600025001350001508326000005625,
    2100049000211075400000308700011005940016310485000064548000490022500009100820000091350019800567003430997700049480200297006450034109718000659835,
    50700385000661174100018018000245011130074211511001636110005070072200243113030007202520012600385000031124900001386000169001770010511002000080535,
    2700889007621304500048006000265000450001013011000007950003150059500525128180009371250004901377010451213800111919500054002950017711837000095580,
    13500330001251459900012375000078003750006514515000062400011830123900735139780039462150000300175001261384900001197000171005670035013247000466830,
    35700378003431584700052479000171005670035015593000466830007070056700101153300003881430098701365010011489400493993500051000540004914771000010710,
    2100125000631711400001417500243000470000316778000003807002750007500003166100000057750005000735000151626100003675000411002740000916019000036990,
    24500441000141836300005145000450002030020318111000261870000270047100010180290000141300036300823001621759300048886200210001650000517531000011550,
    10500385000631937000007276500065030550117019011002382900005070021500090191150001509300005402057018751858100252450000297023650012618383000893970,
    8500405003252087400024862500189000070000620545000001512000210012500063203780000141750113400315000772000900029106000550016170147319411005671050,
    300079000180049300000142200066000030000100311000000132000030004900018002210000010080001400097000810004900001222200009000490002700071000002457,
    700021000020131700000016800006003930013100959000029868000030003900013008620000006630005100054000490076700001071000001000990001100582000000693,
    900049000270213400000245700021005050004501886000031815000270001100003018620000002970016900162001310165900009196200053000090000201407000000318,
    43000387003330315500057276000009000290000603043000000522001170016900002027630000050700009300031000030267800000139500093001740002902399000021576,
    27300169000210439400003194100045000350000304042000000945000100014700003037670000014700000900242001470357700002910600105001410001003311000009870,
    18900007000060512900000151200309003090012104930000180147000810005300006048590000028620004900167000990467400003857700126004750002104561000047880,
    12500609000060673900003045000150000890000906311000008010000810033800219062090001537380006500189000910594600004504500174005290050705719000624312,
    19800441001690784100023423400275007510044107530000867405004110027400009073870000369900002101369010830691400075291300242005070007506835000158730,
    3401377000490884100010495800422006330002508733000132930000500003300033086750000056100016500066000490821900002310000207006670013808099000276138,
    26700375002901038700038715000343012420097510183002637180001230015900121101260000717090005500294000110957900001386000507003430012609017000263718,
    7500833001531164200020884500297015470132611213003675672000980132300841108330012789000056700635000151082200012001500243007220065710535001123470,
    28900177001231275800012336901215009870020312482001288035003850034500027122980000796950000700027000211221800000119700261001210003911942000037323,
    16900429000421420900007807800203002970005814121000080388001190110700486138910007903980034202831000311299900052656600270008470006312823000228690,
    13500054000111585100000594000018017690176915561001263066001050072600035152890000854700012500102000851503300004080000027000750000714398000002205,
    34200361000571720700012346200009012770029416891000160902001690100100099166380002732730050600609002311628500061630800330016810013515941000730620,
    115000069000691854100011109000035003990006618209000043890000700015900015180310000111300051301045003301762700118503000445007350015917374000495285,
    41400667002031992300053226600722002310023119651000412566001460240901111193950029197080004300363001291911800007520700301011610052518986001395135,
    4500361001352102600007951500507003250005720930000144495002790018700119207540001217370057802967029671994901563609001177009630047520058002348115,
    12101377001532262200039887100473015870050722234002121405009150052900441220900013258350171000931000192166900037905000049006210006921202000076797,
    1100042000250053100000231000045000950005500318000015675000060007700063002210000055440000100099000110010600000069300001000330003300085000000759,
    1500054000050140500000099000002000150001501115000000330000050016500025009060000041250000600175000630080300000945000013000130000900630000000507,
    4500045000050227800000157500165003850031502018000329175000020016500021019810000023100000900001000010179400000001500015001550000601495000002790,
    29700361000690341000012978900049001210000903246000005313001750018900053029460000500850000900175001750285000002782500003001750006602563000006930,
    36300189000620468500008593200145002610001004305000020010001410032900141040060001391670001000075000750382900000825000185003330000203519000012210,
    16200095000950547500004959000161007020009105235000188370000900012500093051850000418500009900385000570497800006583501023012500122104459005677650,
    13800057000230722300001048800093002820004706733000043710000350129001155064130009933000000100078000650635100000234000297005500053106103000876150,
    16500777007700831500111111000099015950003707938000177045001190007700045079020000196350020700315000460760300007245000197005910000607295000037824,
    300595002550953000004819500981011990023109226001435203004050045000065092410001755000014100297000110877000002326500045000350001008679000002100,
    1800077000771110300001155000063001330011411005000043092000410018300147108100000525210028500155001141022500010602000147007030005709622000132867,
    5000033000331246100000561001089008470037512086001715175000130059400351116650001312740008900267000061158500001174800033015180000111195000015180,
    60300603000671359800028280700270015870157313241004144140001050121500875130540012993750004501125000951299400014962500249005810024912734000434007,
    101401365009171505300464919000081000900001315079000007020000030009800081148850000056700022500289000071420200002320500030003450011513717000055200,
    300007000031692200000006300225002250002516822000039375001650027000055163370000643500008101225006251599000085837500039005070000515362000012675,
    15400957000351835100013398000322010350008118053000347760005810049800343177750008052660121800203000271736300012058200042008610020517093000198030,
    53901125003421978900131670000273018590049519346001756755000060012100009192490000017820001000135000051886100000180000238003990025518563000339150,
    136900618002752123100125763000161031050024320762001238895004050002500015208940000101250033800729005052039100106353000165008850029520294000535425,
    107100361000542242100024418800242006750004922341000152460002100016500005221570000115500002700270000312176900001674001025006750027021443001107000,
    41500249001052419000016558500363006750019923794000492525001890021900146236110001287720010500054000352322500001197000081000980007522643000028350,
    3500054000010054300000063000069000690000100334000001173000090004900027002420000024570000700055000110013800000115500005000150001500097000000525,
    16200085000510142900002754000075001830001301126000011895000010007800065009390000023400002500075000750083800001312500075000570004100638000011685,
    1500125001170233000002047500117001690005002127000035490000030011100014020350000015540012500245000450181800004462500135000550001501534000007425,
    9000605003810345500037719000375007220006303229000239400001700005100019030270000096900014700030000010292900000105000018001690010502627000024570,
    26700735005150473000096253500081003380021904405000153738003630019900018041050000394020000300245000540391900000756000325005070042603553000719940,
    16900081000090561400000807300071005070002505394000041535000210028600039053110000180180023700075000070511400000829500259002220001505009000031080,
    35100351000130739000005019300205001350005406905000044280003510016900006067990000182520004500250001590650500007155000175003450023006297000241500,
    24300575004140856700065205000135003550021308290000201285005750004500025080820000258750002500142000090780300000426000243000470000307502000003807,
    2100169000660979100001801800507006750052909542001305135000010064500258094690000296700029700209000210899000003950100066002450024308891000124740,
    101413009541125500014977800363007220000911255000079002001470123101125109580019388250010500845000151045400006142500047001410014109890000046389,
    8700915000611274200013267500041006150013812461000113160000100082500105119510000577500004501025004101182900039975000147006750028911558000412335,
    5401041003471392500038725200625001830002713754000068625006510031000153134510003320100026700050000091336900000801000033001100000913073000003960,
    36101083000301551700021660000095002850028515454000189525002070134100745151820016963650016200121001051456300006237000135003750003514062000055125,
    177901186006751720300448308000114006270038517233000438900005290022500063167420001231650010501005006701640900091455000333008730004915730000226107,
    24500081000091883800001039500735006700060318505001772820003630024500009182380000311850143001235000991774500105963000175006990057817523000831810,
    4501025004102030100039975000766016170027519851001769460003250014200117197310001107600016900162001311933500009196200181005430000319030000023349,
    60300981002892179000111735900041001950007821523000031980000090302500025212100000800250177801413013972075700921181800133010830072220787001152312,
    122500165000752298200020212500765000810001422903000032130002750126900297226780009073350196102725023312194202244364500375006270003822009000156750,
    19700591005912479000081498901917001950002624331000166140002450007500010242070000105000027501521007382374900211068000101003030030323210000214221,
    1400097000810073900001222200005000100000700477000000210000950019000133002310000758100003500014000010020100000021000007000270001100133000000693,
    7700033000220197500000508200018000350003501567000003570000290016200121012790000344520005300153000340114700001621800099000770002200877000010164,
    6500279000260319100002418000171000310002502926000008835000950031500091027740000778050001100343000630249800002102100109001250005502106000029975,
    5500529000810481000007969500053000090000204567000000318002450008100049041500000330750038500693000220394300012705000133003500024703585000224770,
    26500605004770656200079579500242005290003106039000094116000980004300009056570000036120058900434002170533100051125200161007130020704918000344379,
    46900201001340768500018853800154001310009907427000060522001450026100169072860001413750068301366000630685300057372000085003450016106874000123165,
    143800719000491002900046303600198002890000109469000007854000430013500035093380000135450154701014003610872900229265400018003770037708641000124410,
    176500706000091163900021180000729006970069711318002051271001850033300002111050000122100023500141000141069900001974000209021340106710011003122042,
    4301125000051338200002902500289002890008113150000122247011210082600413129390018518920108901141003261223300188265000269000810000212199000004842,
    27502450008911538900339570000081009250011915446000198135001330145800007151310000790020005000361000251437900002565000301005940047313541000834372,
    11700022000131751900000343201539000340001717041000040698000090028900073164260000186150072202997018131589501142656200098000390001315883000004368,
    408115741064130783423554307700367017550143018743004723290000070207301382183050006965280014501017004931830200083563501375014190008617819001064250,
    702523009472116600057672300265005300037121189000589890000070018900002209270000012600038501778010451986300371602000010015770009519227000094620,
    107001177004732373300253055000595020790067123546003593205003850112500077229420003984750058900434002172255100051125200539017820117721497004893966,
    72901645004702576900257607000009000070000225427000000084001430016900022250170000223080154102898001612425100297721200025007490021424051000142310,
    17100529002932787400038412300207001610016127334000122199000090285702197268220014484990041301829005312644600226613100107003430010726106000099617,
    51101971008032984600369299701615009690068629449003798480000550207901001292900014864850031500605000142869100007854002435048700340927831049805490,
    118301029001223152300093256801078013310009931379000950334024890142500961310060081016951058521170148191253194115469000605022090022630111001752630,
    27800529000493401100013427401287002420014333445000415272000770207900022331330001524601410310969031342715120626107600385006930002231825000127050]
  have mex : ∀ a ∈ ({7,39,47,95,191,239,327,439,871,1167,1199,1367,1487,1727,1751,2063,2351,2471,4647} : Finset ℕ),
      ∃ i : Fin 19, exceptions.getD i.val 0 = a := by
    unfold exceptions
    decide +kernel
  have pex : ∀ b ∈ (Finset.Icc 2 499).filter Nat.Prime,
      ∃ j : Fin 95, primes.getD j.val 0 = b := by
    unfold primes
    decide +kernel
  have cert : ∀ i : Fin 19, ∀ j : Fin 95,
      let m := exceptions.getD i.val 0
      let p := primes.getD j.val 0
      let r := (rows.getD ((19*5*i.val+j.val)/5) 0) / 100000000000000000000000000000 ^ ((19*5*i.val+j.val)%5) % 100000000000000000000000000000
      let (x,y,z,w,t) := (r / 1000000000000000000000000 % 100000,
        r / 10000000000000000000 % 100000,
        r / 100000000000000 % 100000,
        r / 1000000000 % 100000,
        r % 1000000000)
      0 < x ∧ z ≤ y ∧ p^2*m=x^2+y^2+z^2+w^2 ∧
      (x+3*y+13*z)*x*y*z=t*t ∧ ¬ (p ∣ x ∧ p ∣ y ∧ p ∣ z ∧ p ∣ w) := by
    unfold exceptions primes rows
    decide +kernel
  obtain ⟨i,hi⟩ := mex m hm
  obtain ⟨j,hj⟩ := pex p (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le,hle⟩,hp⟩)
  subst m p
  let r := (rows.getD ((19*5*i.val+j.val)/5) 0) / 100000000000000000000000000000 ^ ((19*5*i.val+j.val)%5) % 100000000000000000000000000000
  exact unpack_lift _ _
    (r / 1000000000000000000000000 % 100000,
        r / 10000000000000000000 % 100000,
        r / 100000000000000 % 100000,
        r / 1000000000 % 100000,
        r % 1000000000)
    (cert i j)

/-- The unbounded squarefree part of the three-square obstruction. -/
def H1 : Prop :=
  ∀ n : ℕ, 10000 < n → n % 8 = 7 → Squarefree n →
    ∃ u v, Represents n u ∧ Represents n v ∧ u ≠ v

/-- New representations of the nineteen possible singleton values
after multiplication by one large prime square. -/
def H2 : Prop :=
  ∀ m : ℕ, m ∈ ({7,39,47,95,191,239,327,439,871,1167,1199,1367,1487,1727,1751,2063,2351,2471,4647} : Finset ℕ) →
    ∀ p : ℕ, p.Prime → 499 < p →
    ∃ x y z w : ℕ, Represents (p^2*m) (x,y,z,w) ∧
      ¬ (p ∣ x ∧ p ∣ y ∧ p ∣ z ∧ p ∣ w)

/-- If the smaller singleton is listed, handle its prime-square lifts. -/
lemma listed_lift (h2 : H2) {m p : ℕ} (hm : Listed m) (hp : p.Prime)
    {x y z w : ℕ} (hv : Represents m (x,y,z,w)) (hu : ∃! u, Represents (p^2*m) u) :
    Listed (p^2*m) := by
  rcases hm with hex | ⟨a,b,hb,rfl⟩
  · exfalso
    have other : ∃ i j k l : ℕ, Represents (p^2*m) (i,j,k,l) ∧
        ¬ (p ∣ i ∧ p ∣ j ∧ p ∣ k ∧ p ∣ l) := by
      rcases le_or_gt p 499 with h|h
      · exact small_lift m p hex hp h
      · exact h2 m hex p hp h
    obtain ⟨i,j,k,l,hr,hd⟩ := other
    have e := hu.unique hr (dilate hp.pos hv)
    simp only [Prod.mk.injEq] at e
    rcases e with ⟨rfl,rfl,rfl,rfl⟩
    exact hd ⟨dvd_mul_right _ _,dvd_mul_right _ _,dvd_mul_right _ _,dvd_mul_right _ _⟩
  by_cases h : p=2
  · exact Or.inr ⟨a+1,b,hb,by rw [h,pow_succ];ring⟩
  · exfalso
    obtain ⟨u,v,hu',hv',hne⟩ := two_odd hp h hb
    have e : p^2*(4^a*b) = (2^a)^2*(p^2*b) := by
      rw [← pow_mul 2 a 2, Nat.mul_comm a 2, pow_mul]
      ring
    rw [e] at hu
    exact hne (descend (by positivity : 0 < 2^a) hu hu' hv')

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a260625_c2.main := by
  intro h1 h2 n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hs : Squarefree n
    · by_cases hr : n % 8 = 7
      · rcases le_or_gt n 10000 with hb|hb
        · have e : n = 8*(n/8)+7 := by omega
          rw [e]
          exact small_index _ (by omega)
        · obtain ⟨u,v,hu,hv,hne⟩ := h1 n hb hr hs
          exact ⟨⟨_,hu⟩,fun h => (hne (h.unique hu hv)).elim⟩
      · exact ordinary n hn hs hr
    · rw [Nat.squarefree_iff_prime_squarefree] at hs
      push Not at hs
      obtain ⟨p,hp,hdiv⟩ := hs
      rw [← sq] at hdiv
      obtain ⟨m,rfl⟩ := hdiv
      have hm : 0 < m := by
        by_contra! h
        rw [show m=0 by omega, mul_zero] at hn
        omega
      have hgt : 1 < p^2 := by nlinarith [hp.two_le]
      have hlt : m < p^2*m := by nlinarith
      obtain ⟨⟨⟨x,y,z,w⟩,hv⟩,hsingle⟩ := ih m hlt hm
      refine ⟨⟨_,dilate hp.pos hv⟩,fun hu => ?_⟩
      have hl : Listed m := hsingle ⟨_,hv,fun _ h => descend hp.pos hu h hv⟩
      exact listed_lift h2 hl hp hv hu

end OMA.R_oeis_a260625_c2_R2
