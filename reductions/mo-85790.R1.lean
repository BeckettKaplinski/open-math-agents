import OMAStatements.S_mo_85790
import Mathlib

/-!
# Reduction 1 of `mo-85790` (Exact Geometric Measure Transfer to Discrete Edge Fluctuations)

Source question: https://mathoverflow.net/questions/85790 (James Propp)

This reduction proves unconditionally all geometric measure-theoretic, affine-lattice, and
asymptotic exponent-transfer steps for both the Aztec diamond domino tiling model and the regular
hexagon lozenge tiling model:

1. **Exact 2D disk and annulus measure theory** on `ℝ × ℝ` via `Complex.measurableEquivRealProd`,
   yielding `volume {p | radius p < r} = volume {p | radius p ≤ r} = ENNReal.ofReal (π r²)`.
2. **Unconditional geometric annulus sandwich & reverse area-to-radius inequalities**:
   for any bounded set `Z ⊆ ℝ × ℝ` and `R > 0`, both `symmDiffArea Z R ≤ 4 π R (δ + 1)` and the
   reverse radial lower bounds `outerRadius Z - R ≥ outArea / (3 π R)` and
   `R - innerRadius Z ≥ inArea / (2 π R)` hold unconditionally without any star-shapedness or
   measurability assumption on `Z`.
3. **Aztec diamond combinatorial-to-continuous bridge**:
   every valid tiling `T ∈ aztecTilings n` partitions `aztec n` into `aztecNonFrozenCells n T`
   and `aztecFrozenCells n T`, with open unit squares of frozen cells completely disjoint from
   `aztecTemperate n T`, exact disk containment inside the tiled region, and exact unit-area
   lower bounds for `outArea` and `inArea`.
4. **Regular hexagon affine-lattice bridge**:
   using the explicit triangular-lattice linear equivalence `hexMap (u, v) = (u + v/2, v √3 / 2)`
   with `|det hexMap| = √3 / 2`, we prove `convexHull ℝ (embed '' t.vertices) = closedTri t`,
   pairwise disjointness of open unit triangles of exact Lebesgue measure `√3 / 4`, exact inscribed
   disk coverage `D(hexR n) ⊆ ⋃_{t ∈ hexagon n} triShape t`, and uniform centroid radius bounds.
5. **Exact KPZ exponent assembly**:
   all six `HasTypicalPowerOrder` claims (exponents `4/3`, `1/3`, `1/3` for each model) reduce to
   two purely discrete finite-combinatorial leaves `H1` (Aztec) and `H2` (Hexagon) free of
   Lebesgue measure, `symmDiffArea`, `sSup`, and `convexHull`.
-/

namespace OMA.R_mo_85790_R1

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology
open OMA.S_mo_85790

/-! ### Internal discrete definitions -/

/-- Euclidean distance from the origin to the centre of an Aztec unit square `[i, i+1] × [j, j+1]`. -/
private def cellRadius (c : Cell) : ℝ :=
  radius ((c.1 : ℝ) + 1 / 2, (c.2 : ℝ) + 1 / 2)

/-- Cells of the Aztec diamond covered by non-frozen dominoes in `T`. -/
private def aztecNonFrozenCells (n : ℕ) (T : Finset Domino) : Finset Cell :=
  (T.filter fun d => ¬ Frozen T (heading n) DominoAdj (DominoAtBoundary n) d).biUnion Domino.cells

/-- Cells of the Aztec diamond covered by frozen dominoes in `T`. -/
private def aztecFrozenCells (n : ℕ) (T : Finset Domino) : Finset Cell :=
  (T.filter fun d => Frozen T (heading n) DominoAdj (DominoAtBoundary n) d).biUnion Domino.cells

/-- Euclidean centroid of a unit triangle `t` of the triangular lattice. -/
private def triCenter (t : Tri) : ℝ × ℝ :=
  if t.2.2 then
    ((t.1 : ℝ) + 1 / 3 + ((t.2.1 : ℝ) + 1 / 3) / 2, ((t.2.1 : ℝ) + 1 / 3) * Real.sqrt 3 / 2)
  else
    ((t.1 : ℝ) + 2 / 3 + ((t.2.1 : ℝ) + 2 / 3) / 2, ((t.2.1 : ℝ) + 2 / 3) * Real.sqrt 3 / 2)

/-- Euclidean distance from the origin to the centroid of unit triangle `t`. -/
private def triRadius (t : Tri) : ℝ :=
  radius (triCenter t)

/-- Unit triangles of the regular hexagon covered by non-frozen lozenges in `T`. -/
private def hexNonFrozenTris (n : ℕ) (T : Finset Lozenge) : Finset Tri :=
  (T.filter fun d =>
    ¬ Frozen T (fun e : Lozenge => e.2.2) LozengeAdj (LozengeAtBoundary n) d).biUnion Lozenge.tris

/-- Unit triangles of the regular hexagon covered by frozen lozenges in `T`. -/
private def hexFrozenTris (n : ℕ) (T : Finset Lozenge) : Finset Tri :=
  (T.filter fun d =>
    Frozen T (fun e : Lozenge => e.2.2) LozengeAdj (LozengeAtBoundary n) d).biUnion Lozenge.tris

/-! ### Section 1: Euclidean radius and exact 2D disk / annulus Lebesgue measure -/

private def openDisk (r : ℝ) : Set (ℝ × ℝ) := {p : ℝ × ℝ | radius p < r}
private def closedDisk (r : ℝ) : Set (ℝ × ℝ) := {p : ℝ × ℝ | radius p ≤ r}

private lemma radius_eq_norm_complex (p : ℝ × ℝ) :
    radius p = ‖Complex.measurableEquivRealProd.symm p‖ := by
  rw [radius, Complex.norm_def, Complex.normSq_apply]
  simp only [Complex.measurableEquivRealProd_symm_apply, sq]

private lemma radius_nonneg (p : ℝ × ℝ) : 0 ≤ radius p :=
  Real.sqrt_nonneg _

private lemma radius_zero : radius (0, 0) = 0 := by
  simp [radius]

private lemma abs_radius_sub_le (p q : ℝ × ℝ) :
    |radius p - radius q| ≤ radius (p.1 - q.1, p.2 - q.2) := by
  rw [radius_eq_norm_complex p, radius_eq_norm_complex q, radius_eq_norm_complex]
  have hsub : Complex.measurableEquivRealProd.symm (p.1 - q.1, p.2 - q.2) =
      Complex.measurableEquivRealProd.symm p - Complex.measurableEquivRealProd.symm q := by
    apply Complex.ext <;> simp
  rw [hsub]
  exact abs_norm_sub_norm_le _ _

private lemma preimage_openDisk (r : ℝ) :
    Complex.measurableEquivRealProd ⁻¹' openDisk r = Metric.ball (0 : ℂ) r := by
  ext z
  simp only [Set.mem_preimage, openDisk, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right,
    radius_eq_norm_complex, MeasurableEquiv.symm_apply_apply]

private lemma preimage_closedDisk (r : ℝ) :
    Complex.measurableEquivRealProd ⁻¹' closedDisk r = Metric.closedBall (0 : ℂ) r := by
  ext z
  simp only [Set.mem_preimage, closedDisk, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right,
    radius_eq_norm_complex, MeasurableEquiv.symm_apply_apply]

private lemma measurableSet_openDisk (r : ℝ) : MeasurableSet (openDisk r) := by
  have h : openDisk r = Complex.measurableEquivRealProd.symm ⁻¹' Metric.ball (0 : ℂ) r := by
    ext p
    simp only [openDisk, Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_ball, dist_zero_right,
      radius_eq_norm_complex]
  rw [h]
  exact Complex.measurableEquivRealProd.symm.measurable measurableSet_ball

private lemma measurableSet_closedDisk (r : ℝ) : MeasurableSet (closedDisk r) := by
  have h : closedDisk r = Complex.measurableEquivRealProd.symm ⁻¹' Metric.closedBall (0 : ℂ) r := by
    ext p
    simp only [closedDisk, Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_closedBall,
      dist_zero_right, radius_eq_norm_complex]
  rw [h]
  exact Complex.measurableEquivRealProd.symm.measurable measurableSet_closedBall

private lemma volume_openDisk {r : ℝ} (hr : 0 ≤ r) :
    volume (openDisk r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  have h := Complex.volume_preserving_equiv_real_prod.measure_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding (openDisk r)
  rw [← h, preimage_openDisk, Complex.volume_ball]
  rw [ENNReal.ofReal_mul (le_of_lt Real.pi_pos), ENNReal.ofReal_pow hr, mul_comm]
  congr 1
  exact (ENNReal.ofReal_coe_nnreal).symm

private lemma volume_closedDisk {r : ℝ} (hr : 0 ≤ r) :
    volume (closedDisk r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  have h := Complex.volume_preserving_equiv_real_prod.measure_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding (closedDisk r)
  rw [← h, preimage_closedDisk, Complex.volume_closedBall]
  rw [ENNReal.ofReal_mul (le_of_lt Real.pi_pos), ENNReal.ofReal_pow hr, mul_comm]
  congr 1
  exact (ENNReal.ofReal_coe_nnreal).symm

private lemma volume_annulus {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂) :
    volume (closedDisk r₂ \ openDisk r₁) = ENNReal.ofReal (Real.pi * (r₂ ^ 2 - r₁ ^ 2)) := by
  have hr₂ : 0 ≤ r₂ := le_trans hr₁ h12
  have hsub : openDisk r₁ ⊆ closedDisk r₂ := fun p hp => le_trans (le_of_lt hp) h12
  rw [measure_sdiff hsub (measurableSet_openDisk r₁).nullMeasurableSet
      (by rw [volume_openDisk hr₁]; exact ENNReal.ofReal_ne_top)]
  rw [volume_closedDisk hr₂, volume_openDisk hr₁, ← ENNReal.ofReal_sub _ (by positivity)]
  ring_nf

/-! ### Section 2: Unconditional geometric annulus sandwich & reverse area-to-radius bounds -/

private lemma geom_sandwich_of_discrete
    {Z : Set (ℝ × ℝ)} {R δ A_out A_in : ℝ}
    (hR : 0 < R) (hδ : 0 ≤ δ) (hδR : δ + 1 < R)
    (hA_out : 0 < A_out) (hA_in : 0 < A_in)
    (hZ_sub : ∀ p ∈ Z, radius p ≤ R + δ + 1)
    (hZ_sup : ∀ p, radius p < R - δ - 1 → p ∈ Z)
    (h_out : A_out ≤ (volume (Z \ openDisk R)).toReal)
    (h_in : A_in ≤ (volume (openDisk R \ Z)).toReal) :
    A_out ≤ symmDiffArea Z R ∧
    symmDiffArea Z R ≤ 4 * Real.pi * R * (δ + 1) ∧
    A_out / (3 * Real.pi * R) ≤ outerRadius Z - R ∧
    outerRadius Z - R ≤ δ + 1 ∧
    A_in / (2 * Real.pi * R) ≤ R - innerRadius Z ∧
    R - innerRadius Z ≤ δ + 1 := by
  have h0_mem : (0, 0) ∈ Z := hZ_sup (0, 0) (by rw [radius_zero]; linarith)
  have hZ_ne : Z.Nonempty := ⟨(0, 0), h0_mem⟩
  have hZ_bdd : BddAbove (radius '' Z) := ⟨R + δ + 1, by rintro _ ⟨p, hp, rfl⟩; exact hZ_sub p hp⟩
  have hRplus_le : outerRadius Z ≤ R + δ + 1 := by
    refine csSup_le (hZ_ne.image radius) ?_
    rintro _ ⟨p, hp, rfl⟩
    exact hZ_sub p hp
  have h_inner_bdd : BddAbove {r : ℝ | 0 ≤ r ∧ ∀ p : ℝ × ℝ, radius p < r → p ∈ Z} := by
    refine ⟨R + δ + 1, fun r hr => ?_⟩
    by_contra hlt
    push Not at hlt
    let t : ℝ := (R + δ + 1 + r) / 2
    have ht_pos : 0 < t := by dsimp only [t]; linarith
    have ht_lt : t < r := by dsimp only [t]; linarith
    have ht_gt : R + δ + 1 < t := by dsimp only [t]; linarith
    have hrad : radius (t, 0) = t := by
      simp only [radius, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (le_of_lt ht_pos)]
    have hmem : (t, 0) ∈ Z := hr.2 (t, 0) (by rw [hrad]; exact ht_lt)
    have hle := hZ_sub (t, 0) hmem
    linarith
  have hRminus_ge : R - δ - 1 ≤ innerRadius Z :=
    le_csSup h_inner_bdd ⟨by linarith, hZ_sup⟩
  have hRminus_nonneg : 0 ≤ innerRadius Z := le_trans (by linarith) hRminus_ge
  have hZ_le_Rplus : ∀ p ∈ Z, radius p ≤ outerRadius Z :=
    fun p hp => le_csSup hZ_bdd ⟨p, hp, rfl⟩
  have hRminus_mem : ∀ p, radius p < innerRadius Z → p ∈ Z := by
    intro p hp
    have hS_ne : {r : ℝ | 0 ≤ r ∧ ∀ q : ℝ × ℝ, radius q < r → q ∈ Z}.Nonempty :=
      ⟨0, le_rfl, fun q hq => absurd hq (not_lt_of_ge (radius_nonneg q))⟩
    obtain ⟨r, hr, hpr⟩ := exists_lt_of_lt_csSup hS_ne hp
    exact hr.2 p hpr
  -- Upper bound on symmDiffArea via annulus [R - δ - 1, R + δ + 1]
  have hsd_sub : symmDiff Z (openDisk R) ⊆ closedDisk (R + δ + 1) \ openDisk (R - δ - 1) := by
    intro p hp
    rcases hp with ⟨hpZ, hpD⟩ | ⟨hpD, hpZ⟩
    · refine ⟨hZ_sub p hpZ, fun hlt => hpD ?_⟩
      change radius p < R
      change radius p < R - δ - 1 at hlt
      linarith
    · refine ⟨?_, fun hlt => hpZ (hZ_sup p hlt)⟩
      change radius p ≤ R + δ + 1
      change radius p < R at hpD
      linarith
  have hsd_vol_le : volume (symmDiff Z (openDisk R)) ≤
      ENNReal.ofReal (4 * Real.pi * R * (δ + 1)) := by
    have h1 : volume (symmDiff Z (openDisk R)) ≤
        volume (closedDisk (R + δ + 1) \ openDisk (R - δ - 1)) := measure_mono hsd_sub
    rw [volume_annulus (by linarith) (by linarith)] at h1
    have h_eq : Real.pi * ((R + δ + 1) ^ 2 - (R - δ - 1) ^ 2) = 4 * Real.pi * R * (δ + 1) := by
      ring
    rwa [h_eq] at h1
  have hsd_ne_top : volume (symmDiff Z (openDisk R)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsd_vol_le
  have hsd_upper : symmDiffArea Z R ≤ 4 * Real.pi * R * (δ + 1) := by
    unfold symmDiffArea
    change (volume (symmDiff Z (openDisk R))).toReal ≤ _
    calc (volume (symmDiff Z (openDisk R))).toReal
        ≤ (ENNReal.ofReal (4 * Real.pi * R * (δ + 1))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hsd_vol_le
      _ = 4 * Real.pi * R * (δ + 1) := ENNReal.toReal_ofReal (by positivity)
  have hsd_lower : A_out ≤ symmDiffArea Z R := by
    unfold symmDiffArea
    change A_out ≤ (volume (symmDiff Z (openDisk R))).toReal
    exact le_trans h_out (ENNReal.toReal_mono hsd_ne_top (measure_mono subset_union_left))
  -- Reverse lower bound for outerRadius Z - R from outArea
  have hout_sub : Z \ openDisk R ⊆ closedDisk (max R (outerRadius Z)) \ openDisk R := by
    intro p ⟨hpZ, hpD⟩
    exact ⟨le_trans (hZ_le_Rplus p hpZ) (le_max_right _ _), hpD⟩
  have hout_vol_le : volume (Z \ openDisk R) ≤
      ENNReal.ofReal (Real.pi * ((max R (outerRadius Z)) ^ 2 - R ^ 2)) := by
    have h1 : volume (Z \ openDisk R) ≤
        volume (closedDisk (max R (outerRadius Z)) \ openDisk R) := measure_mono hout_sub
    rwa [volume_annulus (le_of_lt hR) (le_max_left _ _)] at h1
  have hout_real_le : A_out ≤ Real.pi * ((max R (outerRadius Z)) ^ 2 - R ^ 2) := by
    have hnn : 0 ≤ Real.pi * ((max R (outerRadius Z)) ^ 2 - R ^ 2) := by
      have hm : R ≤ max R (outerRadius Z) := le_max_left _ _
      have hsq : R ^ 2 ≤ (max R (outerRadius Z)) ^ 2 := by nlinarith
      exact mul_nonneg (le_of_lt Real.pi_pos) (sub_nonneg.mpr hsq)
    calc A_out ≤ (volume (Z \ openDisk R)).toReal := h_out
      _ ≤ (ENNReal.ofReal (Real.pi * ((max R (outerRadius Z)) ^ 2 - R ^ 2))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hout_vol_le
      _ = Real.pi * ((max R (outerRadius Z)) ^ 2 - R ^ 2) := ENNReal.toReal_ofReal hnn
  have hR_lt_Rplus : R < outerRadius Z := by
    by_contra hle
    push Not at hle
    rw [max_eq_left hle] at hout_real_le
    simp only [sub_self, mul_zero] at hout_real_le
    linarith
  have hRplus_lower : A_out / (3 * Real.pi * R) ≤ outerRadius Z - R := by
    rw [max_eq_right (le_of_lt hR_lt_Rplus)] at hout_real_le
    have hstep : Real.pi * ((outerRadius Z) ^ 2 - R ^ 2) ≤
        3 * Real.pi * R * (outerRadius Z - R) := by
      have hfac : (outerRadius Z) ^ 2 - R ^ 2 = (outerRadius Z + R) * (outerRadius Z - R) := by
        ring
      rw [hfac]
      have hpi : 0 < Real.pi := Real.pi_pos
      nlinarith
    rw [div_le_iff₀ (by positivity)]
    linarith
  -- Reverse lower bound for R - innerRadius Z from inArea
  have hin_sub : openDisk R \ Z ⊆ closedDisk R \ openDisk (min R (innerRadius Z)) := by
    intro p ⟨hpD, hpZ⟩
    change radius p < R at hpD
    refine ⟨le_of_lt hpD, fun hlt => hpZ (hRminus_mem p (lt_of_lt_of_le hlt (min_le_right _ _)))⟩
  have hin_vol_le : volume (openDisk R \ Z) ≤
      ENNReal.ofReal (Real.pi * (R ^ 2 - (min R (innerRadius Z)) ^ 2)) := by
    have h1 : volume (openDisk R \ Z) ≤
        volume (closedDisk R \ openDisk (min R (innerRadius Z))) := measure_mono hin_sub
    have hmin_nn : 0 ≤ min R (innerRadius Z) := le_min (le_of_lt hR) hRminus_nonneg
    rwa [volume_annulus hmin_nn (min_le_left _ _)] at h1
  have hin_real_le : A_in ≤ Real.pi * (R ^ 2 - (min R (innerRadius Z)) ^ 2) := by
    have hmin_nn : 0 ≤ min R (innerRadius Z) := le_min (le_of_lt hR) hRminus_nonneg
    have hmin_le : min R (innerRadius Z) ≤ R := min_le_left _ _
    have hnn : 0 ≤ Real.pi * (R ^ 2 - (min R (innerRadius Z)) ^ 2) := by
      have hsq : (min R (innerRadius Z)) ^ 2 ≤ R ^ 2 := by nlinarith
      exact mul_nonneg (le_of_lt Real.pi_pos) (sub_nonneg.mpr hsq)
    calc A_in ≤ (volume (openDisk R \ Z)).toReal := h_in
      _ ≤ (ENNReal.ofReal (Real.pi * (R ^ 2 - (min R (innerRadius Z)) ^ 2))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hin_vol_le
      _ = Real.pi * (R ^ 2 - (min R (innerRadius Z)) ^ 2) := ENNReal.toReal_ofReal hnn
  have hRminus_lt_R : innerRadius Z < R := by
    by_contra hle
    push Not at hle
    rw [min_eq_left hle] at hin_real_le
    simp only [sub_self, mul_zero] at hin_real_le
    linarith
  have hRminus_lower : A_in / (2 * Real.pi * R) ≤ R - innerRadius Z := by
    rw [min_eq_right (le_of_lt hRminus_lt_R)] at hin_real_le
    have hstep : Real.pi * (R ^ 2 - (innerRadius Z) ^ 2) ≤
        2 * Real.pi * R * (R - innerRadius Z) := by
      have hfac : R ^ 2 - (innerRadius Z) ^ 2 = (R + innerRadius Z) * (R - innerRadius Z) := by
        ring
      rw [hfac]
      have hpi : 0 < Real.pi := Real.pi_pos
      nlinarith
    rw [div_le_iff₀ (by positivity)]
    linarith
  exact ⟨hsd_lower, hsd_upper, hRplus_lower, by linarith, hRminus_lower, by linarith⟩

/-! ### Section 3: Aztec diamond combinatorial-to-continuous bridge -/

private def openCellSquare (c : Cell) : Set (ℝ × ℝ) :=
  Set.Ioo (c.1 : ℝ) (c.1 + 1) ×ˢ Set.Ioo (c.2 : ℝ) (c.2 + 1)

private def closedCellSquare (c : Cell) : Set (ℝ × ℝ) :=
  Set.Icc (c.1 : ℝ) (c.1 + 1) ×ˢ Set.Icc (c.2 : ℝ) (c.2 + 1)

private lemma openCellSquare_subset_closed (c : Cell) :
    openCellSquare c ⊆ closedCellSquare c :=
  Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self

private lemma measurableSet_openCellSquare (c : Cell) : MeasurableSet (openCellSquare c) :=
  measurableSet_Ioo.prod measurableSet_Ioo

private lemma volume_openCellSquare (c : Cell) : volume (openCellSquare c) = 1 := by
  rw [openCellSquare, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
  norm_num

private lemma disjoint_open_closedCellSquare {c₁ c₂ : Cell} (h : c₁ ≠ c₂) :
    Disjoint (openCellSquare c₁) (closedCellSquare c₂) := by
  rw [Set.disjoint_left]
  intro p hp1 hp2
  rcases hp1 with ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩
  rcases hp2 with ⟨⟨h3l, h3u⟩, ⟨h4l, h4u⟩⟩
  have hx1 : c₁.1 < c₂.1 + 1 := by exact_mod_cast (lt_of_lt_of_le h1l h3u)
  have hx2 : c₂.1 < c₁.1 + 1 := by exact_mod_cast (lt_of_le_of_lt h3l h1u)
  have hy1 : c₁.2 < c₂.2 + 1 := by exact_mod_cast (lt_of_lt_of_le h2l h4u)
  have hy2 : c₂.2 < c₁.2 + 1 := by exact_mod_cast (lt_of_le_of_lt h4l h2u)
  apply h
  exact Prod.ext (by omega) (by omega)

private lemma abs_radius_sub_cellRadius_le {c : Cell} {p : ℝ × ℝ} (hp : p ∈ closedCellSquare c) :
    |radius p - cellRadius c| ≤ 1 := by
  rcases hp with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  have h1 := abs_radius_sub_le p ((c.1 : ℝ) + 1 / 2, (c.2 : ℝ) + 1 / 2)
  refine le_trans h1 ?_
  unfold radius
  rw [Real.sqrt_le_one]
  nlinarith

private lemma abs_radius_sub_cellRadius_lt {c : Cell} {p : ℝ × ℝ} (hp : p ∈ openCellSquare c) :
    |radius p - cellRadius c| < 1 := by
  rcases hp with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  have h1 := abs_radius_sub_le p ((c.1 : ℝ) + 1 / 2, (c.2 : ℝ) + 1 / 2)
  refine lt_of_le_of_lt h1 ?_
  unfold radius
  rw [Real.sqrt_lt' one_pos]
  nlinarith

private lemma mem_aztec_of_cellRadius_lt {n : ℕ} {c : Cell} (hc : cellRadius c < aztecR n) :
    c ∈ aztec n := by
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hrad_nn : 0 ≤ cellRadius c := radius_nonneg _
  have hlt_sq : (cellRadius c) ^ 2 < ((n : ℝ) / Real.sqrt 2) ^ 2 := by
    have : aztecR n = (n : ℝ) / Real.sqrt 2 := rfl
    rw [this] at hc
    nlinarith
  have hcr_sq : (cellRadius c) ^ 2 = ((c.1 : ℝ) + 1 / 2) ^ 2 + ((c.2 : ℝ) + 1 / 2) ^ 2 := by
    unfold cellRadius radius
    exact Real.sq_sqrt (by positivity)
  have h2sum : 2 * (((c.1 : ℝ) + 1 / 2) ^ 2 + ((c.2 : ℝ) + 1 / 2) ^ 2) < (n : ℝ) ^ 2 := by
    rw [hcr_sq, div_pow, hsq2] at hlt_sq
    linarith
  have habs_sq : (|(c.1 : ℝ) + 1 / 2| + |(c.2 : ℝ) + 1 / 2|) ^ 2 < (n : ℝ) ^ 2 := by
    have hcs : (|(c.1 : ℝ) + 1 / 2| + |(c.2 : ℝ) + 1 / 2|) ^ 2 ≤
        2 * (((c.1 : ℝ) + 1 / 2) ^ 2 + ((c.2 : ℝ) + 1 / 2) ^ 2) := by
      have h1 : (|(c.1 : ℝ) + 1 / 2|) ^ 2 = ((c.1 : ℝ) + 1 / 2) ^ 2 := sq_abs _
      have h2 : (|(c.2 : ℝ) + 1 / 2|) ^ 2 = ((c.2 : ℝ) + 1 / 2) ^ 2 := sq_abs _
      nlinarith [sq_nonneg (|(c.1 : ℝ) + 1 / 2| - |(c.2 : ℝ) + 1 / 2|)]
    linarith
  have habs_lt : |(c.1 : ℝ) + 1 / 2| + |(c.2 : ℝ) + 1 / 2| < (n : ℝ) := by
    nlinarith [abs_nonneg ((c.1 : ℝ) + 1 / 2), abs_nonneg ((c.2 : ℝ) + 1 / 2), Nat.cast_nonneg (α := ℝ) n]
  have h2abs : |(2 * (c.1 : ℝ) + 1)| + |(2 * (c.2 : ℝ) + 1)| < 2 * (n : ℝ) := by
    have e1 : |(2 * (c.1 : ℝ) + 1)| = 2 * |(c.1 : ℝ) + 1 / 2| := by
      rw [show (2 * (c.1 : ℝ) + 1) = 2 * ((c.1 : ℝ) + 1 / 2) by ring, abs_mul, abs_of_pos (by norm_num)]
    have e2 : |(2 * (c.2 : ℝ) + 1)| = 2 * |(c.2 : ℝ) + 1 / 2| := by
      rw [show (2 * (c.2 : ℝ) + 1) = 2 * ((c.2 : ℝ) + 1 / 2) by ring, abs_mul, abs_of_pos (by norm_num)]
    linarith
  have hint : |2 * c.1 + 1| + |2 * c.2 + 1| ≤ 2 * (n : ℤ) := by
    have hlt_int : |2 * c.1 + 1| + |2 * c.2 + 1| < 2 * (n : ℤ) := by exact_mod_cast h2abs
    omega
  have hc1_abs : |2 * c.1 + 1| ≤ 2 * (n : ℤ) := by linarith [abs_nonneg (2 * c.2 + 1)]
  have hc2_abs : |2 * c.2 + 1| ≤ 2 * (n : ℤ) := by linarith [abs_nonneg (2 * c.1 + 1)]
  rw [abs_le] at hc1_abs hc2_abs
  rw [aztec, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, hint⟩ <;> omega

private lemma aztec_tiling_unique_domino {n : ℕ} {T : Finset Domino}
    (hT : T ∈ aztecTilings n) {c : Cell} (hc : c ∈ aztec n) :
    ∃! d ∈ T, c ∈ d.cells := by
  rw [aztecTilings, Finset.mem_filter] at hT
  have hcard := hT.2 c hc
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hcard
  refine ⟨d, ?_, ?_⟩
  · have hmem : d ∈ T.filter fun e => c ∈ e.cells := by rw [hd]; simp
    exact (Finset.mem_filter.mp hmem)
  · intro e he
    have hmem : e ∈ T.filter fun d' => c ∈ d'.cells := Finset.mem_filter.mpr he
    rw [hd, Finset.mem_singleton] at hmem
    exact hmem

private lemma aztec_domino_cells_subset {n : ℕ} {T : Finset Domino}
    (hT : T ∈ aztecTilings n) {d : Domino} (hd : d ∈ T) :
    d.cells ⊆ aztec n := by
  rw [aztecTilings, Finset.mem_filter, Finset.mem_powerset] at hT
  have hd_az : d ∈ aztecDominoes n := hT.1 hd
  rw [aztecDominoes, Finset.mem_filter] at hd_az
  exact hd_az.2

private lemma aztec_nonFrozen_or_frozen {n : ℕ} {T : Finset Domino}
    (hT : T ∈ aztecTilings n) {c : Cell} (hc : c ∈ aztec n) :
    c ∈ aztecNonFrozenCells n T ∨ c ∈ aztecFrozenCells n T := by
  obtain ⟨d, ⟨hdT, hcd⟩, _⟩ := aztec_tiling_unique_domino hT hc
  by_cases hf : Frozen T (heading n) DominoAdj (DominoAtBoundary n) d
  · right
    rw [aztecFrozenCells, Finset.mem_biUnion]
    exact ⟨d, Finset.mem_filter.mpr ⟨hdT, hf⟩, hcd⟩
  · left
    rw [aztecNonFrozenCells, Finset.mem_biUnion]
    exact ⟨d, Finset.mem_filter.mpr ⟨hdT, hf⟩, hcd⟩

private lemma closedCellSquare_subset_aztecTemperate {n : ℕ} {T : Finset Domino} {c : Cell}
    (hc : c ∈ aztecNonFrozenCells n T) :
    closedCellSquare c ⊆ aztecTemperate n T := by
  rw [aztecNonFrozenCells, Finset.mem_biUnion] at hc
  obtain ⟨d, hd, hcd⟩ := hc
  rw [Finset.mem_filter] at hd
  intro p hp
  rw [aztecTemperate, temperate]
  refine Set.mem_iUnion₂.mpr ⟨d, hd.1, ?_⟩
  refine Set.mem_iUnion.mpr ⟨hd.2, ?_⟩
  rw [Domino.shape]
  exact Set.mem_iUnion₂.mpr ⟨c, hcd, hp⟩

private lemma disjoint_openCellSquare_aztecTemperate {n : ℕ} {T : Finset Domino}
    (hT : T ∈ aztecTilings n) {c : Cell} (hc : c ∈ aztecFrozenCells n T) :
    Disjoint (openCellSquare c) (aztecTemperate n T) := by
  rw [aztecFrozenCells, Finset.mem_biUnion] at hc
  obtain ⟨d₀, hd₀, hcd₀⟩ := hc
  rw [Finset.mem_filter] at hd₀
  have hc_az : c ∈ aztec n := aztec_domino_cells_subset hT hd₀.1 hcd₀
  obtain ⟨d_uniq, _, huniq⟩ := aztec_tiling_unique_domino hT hc_az
  have hd₀_eq : d₀ = d_uniq := huniq d₀ ⟨hd₀.1, hcd₀⟩
  rw [Set.disjoint_left]
  intro p hp_open hp_temp
  rw [aztecTemperate, temperate] at hp_temp
  rcases Set.mem_iUnion₂.mp hp_temp with ⟨d, hdT, hp_d⟩
  rcases Set.mem_iUnion.mp hp_d with ⟨hnf, hp_shape⟩
  rw [Domino.shape] at hp_shape
  rcases Set.mem_iUnion₂.mp hp_shape with ⟨c', hc'd, hp_c'⟩
  have hne : c ≠ c' := by
    rintro rfl
    have heq : d = d_uniq := huniq d ⟨hdT, hc'd⟩
    rw [← hd₀_eq] at heq
    exact hnf (heq ▸ hd₀.2)
  exact Set.disjoint_left.mp (disjoint_open_closedCellSquare hne) hp_open hp_c'

private lemma aztec_bridge {n : ℕ} {T : Finset Domino} (hT : T ∈ aztecTilings n) {δ : ℝ}
    (hδ : 0 ≤ δ)
    (h_out_ub : ∀ c ∈ aztecNonFrozenCells n T, cellRadius c ≤ aztecR n + δ)
    (h_in_ub : ∀ c ∈ aztecFrozenCells n T, aztecR n - δ ≤ cellRadius c) :
    (∀ p ∈ aztecTemperate n T, radius p ≤ aztecR n + δ + 1) ∧
    (∀ p, radius p < aztecR n - δ - 1 → p ∈ aztecTemperate n T) ∧
    (((aztecNonFrozenCells n T).filter fun c => aztecR n + 1 ≤ cellRadius c).card : ℝ) ≤
      (volume (aztecTemperate n T \ openDisk (aztecR n))).toReal ∧
    (((aztecFrozenCells n T).filter fun c => cellRadius c ≤ aztecR n - 1).card : ℝ) ≤
      (volume (openDisk (aztecR n) \ aztecTemperate n T)).toReal := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Upper bound on radius of points in aztecTemperate
    intro p hp
    rw [aztecTemperate, temperate] at hp
    rcases Set.mem_iUnion₂.mp hp with ⟨d, hdT, hp_d⟩
    rcases Set.mem_iUnion.mp hp_d with ⟨hnf, hp_shape⟩
    rw [Domino.shape] at hp_shape
    rcases Set.mem_iUnion₂.mp hp_shape with ⟨c, hcd, hp_c⟩
    have hc_nf : c ∈ aztecNonFrozenCells n T := by
      rw [aztecNonFrozenCells, Finset.mem_biUnion]
      exact ⟨d, Finset.mem_filter.mpr ⟨hdT, hnf⟩, hcd⟩
    have hrad := abs_radius_sub_cellRadius_le hp_c
    have hcr := h_out_ub c hc_nf
    linarith [(abs_le.mp hrad).2]
  · -- Inner disk contained in aztecTemperate
    intro p hp
    let c : Cell := (⌊p.1⌋, ⌊p.2⌋)
    have hp_sq : p ∈ closedCellSquare c := by
      exact ⟨⟨Int.floor_le p.1, le_of_lt (Int.lt_floor_add_one p.1)⟩,
        ⟨Int.floor_le p.2, le_of_lt (Int.lt_floor_add_one p.2)⟩⟩
    have hrad := abs_radius_sub_cellRadius_le hp_sq
    have hcr_lt : cellRadius c < aztecR n - δ := by linarith [(abs_le.mp hrad).1]
    have hc_az : c ∈ aztec n := mem_aztec_of_cellRadius_lt (by linarith)
    rcases aztec_nonFrozen_or_frozen hT hc_az with hnf | hf
    · exact closedCellSquare_subset_aztecTemperate hnf hp_sq
    · linarith [h_in_ub c hf]
  · -- Lower bound on outArea by non-frozen cells outside aztecR n + 1
    let F := (aztecNonFrozenCells n T).filter fun c => aztecR n + 1 ≤ cellRadius c
    have hsub : (⋃ c ∈ F, openCellSquare c) ⊆ aztecTemperate n T \ openDisk (aztecR n) := by
      intro p hp
      rcases Set.mem_iUnion₂.mp hp with ⟨c, hcF, hp_open⟩
      rw [Finset.mem_filter] at hcF
      refine ⟨closedCellSquare_subset_aztecTemperate hcF.1 (openCellSquare_subset_closed c hp_open),
        ?_⟩
      change ¬ radius p < aztecR n
      have hrad := abs_radius_sub_cellRadius_lt hp_open
      linarith [(abs_le.mp (le_of_lt hrad)).1]
    have hdisj : (F : Set Cell).PairwiseDisjoint openCellSquare := fun c₁ _ c₂ _ hne =>
      Disjoint.mono_right (openCellSquare_subset_closed c₂) (disjoint_open_closedCellSquare hne)
    have hvol_eq : volume (⋃ c ∈ F, openCellSquare c) = (F.card : ENNReal) := by
      rw [measure_biUnion_finset hdisj (fun c _ => measurableSet_openCellSquare c)]
      simp [volume_openCellSquare]
    have hfin : volume (aztecTemperate n T \ openDisk (aztecR n)) ≠ ⊤ := by
      have hsub_disk : aztecTemperate n T \ openDisk (aztecR n) ⊆
          closedDisk (aztecR n + δ + 1) := by
        intro p ⟨hp, _⟩
        rw [aztecTemperate, temperate] at hp
        rcases Set.mem_iUnion₂.mp hp with ⟨d, hdT, hp_d⟩
        rcases Set.mem_iUnion.mp hp_d with ⟨hnf, hp_shape⟩
        rw [Domino.shape] at hp_shape
        rcases Set.mem_iUnion₂.mp hp_shape with ⟨c, hcd, hp_c⟩
        have hc_nf : c ∈ aztecNonFrozenCells n T := by
          rw [aztecNonFrozenCells, Finset.mem_biUnion]
          exact ⟨d, Finset.mem_filter.mpr ⟨hdT, hnf⟩, hcd⟩
        have hrad := abs_radius_sub_cellRadius_le hp_c
        have hcr := h_out_ub c hc_nf
        change radius p ≤ aztecR n + δ + 1
        linarith [(abs_le.mp hrad).2]
      have hR_nn : 0 ≤ aztecR n + δ + 1 := by
        have : 0 ≤ aztecR n := div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
        linarith
      exact ne_top_of_le_ne_top (by rw [volume_closedDisk hR_nn]; exact ENNReal.ofReal_ne_top)
        (measure_mono hsub_disk)
    have hmono := ENNReal.toReal_mono hfin (measure_mono hsub)
    rw [hvol_eq, ENNReal.toReal_natCast] at hmono
    exact hmono
  · -- Lower bound on inArea by frozen cells inside aztecR n - 1
    let F := (aztecFrozenCells n T).filter fun c => cellRadius c ≤ aztecR n - 1
    have hsub : (⋃ c ∈ F, openCellSquare c) ⊆ openDisk (aztecR n) \ aztecTemperate n T := by
      intro p hp
      rcases Set.mem_iUnion₂.mp hp with ⟨c, hcF, hp_open⟩
      rw [Finset.mem_filter] at hcF
      refine ⟨?_, Set.disjoint_left.mp (disjoint_openCellSquare_aztecTemperate hT hcF.1) hp_open⟩
      change radius p < aztecR n
      have hrad := abs_radius_sub_cellRadius_lt hp_open
      linarith [(abs_lt.mp hrad).2]
    have hdisj : (F : Set Cell).PairwiseDisjoint openCellSquare := fun c₁ _ c₂ _ hne =>
      Disjoint.mono_right (openCellSquare_subset_closed c₂) (disjoint_open_closedCellSquare hne)
    have hvol_eq : volume (⋃ c ∈ F, openCellSquare c) = (F.card : ENNReal) := by
      rw [measure_biUnion_finset hdisj (fun c _ => measurableSet_openCellSquare c)]
      simp [volume_openCellSquare]
    have hfin : volume (openDisk (aztecR n) \ aztecTemperate n T) ≠ ⊤ := by
      have hR_nn : 0 ≤ aztecR n := div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
      exact ne_top_of_le_ne_top (by rw [volume_openDisk hR_nn]; exact ENNReal.ofReal_ne_top)
        (measure_mono Set.sdiff_subset)
    have hmono := ENNReal.toReal_mono hfin (measure_mono hsub)
    rw [hvol_eq, ENNReal.toReal_natCast] at hmono
    exact hmono

/-! ### Section 4: Regular hexagon affine-lattice geometry & combinatorial bridge -/

private def hexLinearEquiv : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun q := (q.1 + q.2 / 2, q.2 * Real.sqrt 3 / 2)
  map_add' x y := by ext <;> dsimp <;> ring
  map_smul' c x := by ext <;> dsimp <;> ring
  invFun p := (p.1 - p.2 / Real.sqrt 3, 2 * p.2 / Real.sqrt 3)
  left_inv q := by
    have h3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    ext
    · dsimp; field_simp; ring
    · dsimp; field_simp
  right_inv p := by
    have h3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    ext
    · dsimp; field_simp; ring
    · dsimp; field_simp

private lemma hexLinearEquiv_embed (v : ℤ × ℤ) :
    hexLinearEquiv ((v.1 : ℝ), (v.2 : ℝ)) = embed v := rfl

private lemma det_hexLinearEquiv :
    LinearMap.det hexLinearEquiv.toLinearMap = Real.sqrt 3 / 2 := by
  let e := LinearEquiv.finTwoArrow ℝ ℝ
  have hdet : LinearMap.det hexLinearEquiv.toLinearMap =
      Matrix.det (LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
        (e.symm.toLinearMap.comp (hexLinearEquiv.toLinearMap.comp e.toLinearMap))) := by
    rw [LinearMap.det_toMatrix]
    exact (LinearMap.det_conj hexLinearEquiv.toLinearMap e.symm).symm
  rw [hdet, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, Pi.basisFun_apply,
    Pi.basisFun_repr, e, LinearEquiv.finTwoArrow_apply, LinearEquiv.finTwoArrow_symm_apply,
    hexLinearEquiv, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, Fin.isValue,
    Fin.one_eq_zero_iff, Fin.zero_eq_one_iff, Nat.reduceEqDiff, ↓reduceIte,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private def openUnitTri (t : Tri) : Set (ℝ × ℝ) :=
  if t.2.2 then
    {q : ℝ × ℝ | (t.1 : ℝ) < q.1 ∧ (t.2.1 : ℝ) < q.2 ∧ q.1 + q.2 < (t.1 : ℝ) + (t.2.1 : ℝ) + 1}
  else
    {q : ℝ × ℝ | q.1 < (t.1 : ℝ) + 1 ∧ q.2 < (t.2.1 : ℝ) + 1 ∧
      (t.1 : ℝ) + (t.2.1 : ℝ) + 1 < q.1 + q.2}

private def closedUnitTri (t : Tri) : Set (ℝ × ℝ) :=
  if t.2.2 then
    {q : ℝ × ℝ | (t.1 : ℝ) ≤ q.1 ∧ (t.2.1 : ℝ) ≤ q.2 ∧ q.1 + q.2 ≤ (t.1 : ℝ) + (t.2.1 : ℝ) + 1}
  else
    {q : ℝ × ℝ | q.1 ≤ (t.1 : ℝ) + 1 ∧ q.2 ≤ (t.2.1 : ℝ) + 1 ∧
      (t.1 : ℝ) + (t.2.1 : ℝ) + 1 ≤ q.1 + q.2}

private def openTri (t : Tri) : Set (ℝ × ℝ) := hexLinearEquiv '' openUnitTri t
private def closedTri (t : Tri) : Set (ℝ × ℝ) := hexLinearEquiv '' closedUnitTri t
private def triShape (t : Tri) : Set (ℝ × ℝ) :=
  convexHull ℝ (embed '' (t.vertices : Set (ℤ × ℤ)))

private lemma openUnitTri_subset_closed (t : Tri) : openUnitTri t ⊆ closedUnitTri t := by
  intro q hq
  unfold openUnitTri at hq
  unfold closedUnitTri
  split_ifs at hq ⊢
  · exact ⟨le_of_lt hq.1, le_of_lt hq.2.1, le_of_lt hq.2.2⟩
  · exact ⟨le_of_lt hq.1, le_of_lt hq.2.1, le_of_lt hq.2.2⟩

private lemma openTri_subset_closed (t : Tri) : openTri t ⊆ closedTri t :=
  Set.image_mono (openUnitTri_subset_closed t)

private lemma measurableSet_openUnitTri (t : Tri) : MeasurableSet (openUnitTri t) := by
  unfold openUnitTri
  split_ifs
  · exact (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const))
  · exact (measurableSet_lt measurable_fst measurable_const).inter
      ((measurableSet_lt measurable_snd measurable_const).inter
        (measurableSet_lt measurable_const (measurable_fst.add measurable_snd)))

private lemma measurableSet_openTri (t : Tri) : MeasurableSet (openTri t) := by
  have heq : openTri t = hexLinearEquiv.symm ⁻¹' openUnitTri t := by
    ext p
    simp only [openTri, Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨q, hq, hqp⟩ => by rw [← hqp, LinearEquiv.symm_apply_apply]; exact hq,
      fun hp => ⟨hexLinearEquiv.symm p, hp, hexLinearEquiv.apply_symm_apply p⟩⟩
  rw [heq]
  exact (hexLinearEquiv.symm.toContinuousLinearEquiv.continuous.measurable)
    (measurableSet_openUnitTri t)

private lemma volume_openUnitTri_base :
    volume {q : ℝ × ℝ | (0 : ℝ) < q.1 ∧ (0 : ℝ) < q.2 ∧ q.1 + q.2 < 1} =
      ENNReal.ofReal (1 / 2) := by
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | (0 : ℝ) < q.1 ∧ (0 : ℝ) < q.2 ∧ q.1 + q.2 < 1}
  have hS_meas : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const))
  rw [Measure.volume_eq_prod, Measure.prod_apply hS_meas]
  have hfiber : ∀ x : ℝ, volume (Prod.mk x ⁻¹' S) =
      Set.indicator (Set.Ioo (0 : ℝ) 1) (fun x => ENNReal.ofReal (1 - x)) x := by
    intro x
    by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
      have hpre : Prod.mk x ⁻¹' S = Set.Ioo (0 : ℝ) (1 - x) := by
        ext y
        simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, Set.mem_Ioo]
        exact ⟨fun h => ⟨h.2.1, by linarith⟩, fun h => ⟨hx.1, h.1, by linarith⟩⟩
      rw [hpre, Real.volume_Ioo, sub_zero]
    · rw [Set.indicator_of_notMem hx]
      have hpre : Prod.mk x ⁻¹' S = ∅ := by
        ext y
        simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h
        apply hx
        exact ⟨h.1, by linarith⟩
      rw [hpre, measure_empty]
  simp_rw [hfiber]
  rw [lintegral_indicator measurableSet_Ioo]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num)]
    have hint : ∫ x in (0 : ℝ)..1, (1 - x) = 1 / 2 := by
      have hid : IntervalIntegrable (fun x : ℝ => x) volume 0 1 :=
        continuous_id.intervalIntegrable 0 1
      rw [intervalIntegral.integral_sub intervalIntegrable_const hid]
      simp [integral_id]
      norm_num
    rw [hint]
  · exact (continuous_const.sub continuous_id).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    dsimp only [Pi.zero_apply]
    linarith [hx.2]

private lemma volume_openUnitTri (t : Tri) :
    volume (openUnitTri t) = ENNReal.ofReal (1 / 2) := by
  let S₀ : Set (ℝ × ℝ) := {q : ℝ × ℝ | (0 : ℝ) < q.1 ∧ (0 : ℝ) < q.2 ∧ q.1 + q.2 < 1}
  unfold openUnitTri
  split_ifs
  · have heq : {q : ℝ × ℝ | (t.1 : ℝ) < q.1 ∧ (t.2.1 : ℝ) < q.2 ∧
        q.1 + q.2 < (t.1 : ℝ) + (t.2.1 : ℝ) + 1} =
        ((fun q : ℝ × ℝ => (q.1 - (t.1 : ℝ), q.2 - (t.2.1 : ℝ))) ⁻¹' S₀) := by
      ext q; simp only [Set.mem_preimage, S₀, Set.mem_ofPred_eq]
      constructor <;> intro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩
    rw [heq]
    have hpre : (fun q : ℝ × ℝ => (q.1 - (t.1 : ℝ), q.2 - (t.2.1 : ℝ))) =
        fun q => q + (-((t.1 : ℝ), (t.2.1 : ℝ))) := by
      ext q <;> simp [sub_eq_add_neg]
    rw [hpre, measure_preimage_add_right, volume_openUnitTri_base]
  · have heq : {q : ℝ × ℝ | q.1 < (t.1 : ℝ) + 1 ∧ q.2 < (t.2.1 : ℝ) + 1 ∧
        (t.1 : ℝ) + (t.2.1 : ℝ) + 1 < q.1 + q.2} =
        ((fun q : ℝ × ℝ => ((t.1 : ℝ) + 1, (t.2.1 : ℝ) + 1) + (-q)) ⁻¹' S₀) := by
      ext q; simp only [Set.mem_preimage, S₀, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add,
        Prod.fst_neg, Prod.snd_neg]
      constructor <;> intro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩
    rw [heq]
    have hcomp : (fun q : ℝ × ℝ => ((t.1 : ℝ) + 1, (t.2.1 : ℝ) + 1) + (-q)) =
        (fun q => ((t.1 : ℝ) + 1, (t.2.1 : ℝ) + 1) + q) ∘ Neg.neg := rfl
    rw [hcomp, Set.preimage_comp, Measure.measure_preimage_neg, measure_preimage_add,
      volume_openUnitTri_base]

private lemma volume_openTri (t : Tri) :
    volume (openTri t) = ENNReal.ofReal (Real.sqrt 3 / 4) := by
  have himg : openTri t = ⇑hexLinearEquiv.toLinearMap '' openUnitTri t := rfl
  rw [himg, Measure.addHaar_image_linearMap volume hexLinearEquiv.toLinearMap,
    det_hexLinearEquiv, abs_of_pos (by positivity), volume_openUnitTri,
    ← ENNReal.ofReal_mul (by positivity)]
  ring_nf

private lemma disjoint_open_closedUnitTri {t₁ t₂ : Tri} (h : t₁ ≠ t₂) :
    Disjoint (openUnitTri t₁) (closedUnitTri t₂) := by
  rw [Set.disjoint_left]
  intro q h1 h2
  rcases t₁ with ⟨a₁, b₁, u₁⟩
  rcases t₂ with ⟨a₂, b₂, u₂⟩
  cases u₁ <;> cases u₂
  · simp only [openUnitTri, closedUnitTri, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at h1 h2
    have ha1 : a₁ < a₂ + 1 := by exact_mod_cast (lt_of_lt_of_le (by linarith : (a₁ : ℝ) < q.1) h2.1)
    have ha2 : a₂ < a₁ + 1 := by exact_mod_cast (lt_of_le_of_lt (by linarith : (a₂ : ℝ) ≤ q.1) h1.1)
    have hb1 : b₁ < b₂ + 1 := by exact_mod_cast (lt_of_lt_of_le (by linarith : (b₁ : ℝ) < q.2) h2.2.1)
    have hb2 : b₂ < b₁ + 1 := by exact_mod_cast (lt_of_le_of_lt (by linarith : (b₂ : ℝ) ≤ q.2) h1.2.1)
    apply h; congr 1 <;> [omega; exact Prod.ext (by omega) rfl]
  · simp only [openUnitTri, closedUnitTri, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at h1 h2
    have ha1 : a₁ < a₂ + 1 := by exact_mod_cast (lt_of_lt_of_le (by linarith : (a₁ : ℝ) < q.1) (by linarith : q.1 ≤ a₂ + 1))
    have ha2 : a₂ < a₁ + 1 := by exact_mod_cast (lt_of_le_of_lt h2.1 h1.1)
    have hb1 : b₁ < b₂ + 1 := by exact_mod_cast (lt_of_lt_of_le (by linarith : (b₁ : ℝ) < q.2) (by linarith : q.2 ≤ b₂ + 1))
    have hb2 : b₂ < b₁ + 1 := by exact_mod_cast (lt_of_le_of_lt h2.2.1 h1.2.1)
    have hEqA : a₁ = a₂ := by omega
    have hEqB : b₁ = b₂ := by omega
    subst hEqA; subst hEqB; linarith
  · simp only [openUnitTri, closedUnitTri, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at h1 h2
    have ha1 : a₁ < a₂ + 1 := by exact_mod_cast (lt_of_lt_of_le h1.1 h2.1)
    have ha2 : a₂ < a₁ + 1 := by exact_mod_cast (lt_of_le_of_lt (by linarith : (a₂ : ℝ) ≤ q.1) (by linarith : q.1 < a₁ + 1))
    have hb1 : b₁ < b₂ + 1 := by exact_mod_cast (lt_of_lt_of_le h1.2.1 h2.2.1)
    have hb2 : b₂ < b₁ + 1 := by exact_mod_cast (lt_of_le_of_lt (by linarith : (b₂ : ℝ) ≤ q.2) (by linarith : q.2 < b₁ + 1))
    have hEqA : a₁ = a₂ := by omega
    have hEqB : b₁ = b₂ := by omega
    subst hEqA; subst hEqB; linarith
  · simp only [openUnitTri, closedUnitTri, ↓reduceIte, Set.mem_ofPred_eq] at h1 h2
    have ha1 : a₁ < a₂ + 1 := by exact_mod_cast (lt_of_lt_of_le h1.1 (by linarith : q.1 ≤ a₂ + 1))
    have ha2 : a₂ < a₁ + 1 := by exact_mod_cast (lt_of_le_of_lt h2.1 (by linarith : q.1 < a₁ + 1))
    have hb1 : b₁ < b₂ + 1 := by exact_mod_cast (lt_of_lt_of_le h1.2.1 (by linarith : q.2 ≤ b₂ + 1))
    have hb2 : b₂ < b₁ + 1 := by exact_mod_cast (lt_of_le_of_lt h2.2.1 (by linarith : q.2 < b₁ + 1))
    apply h; congr 1 <;> [omega; exact Prod.ext (by omega) rfl]

private lemma disjoint_open_closedTri {t₁ t₂ : Tri} (h : t₁ ≠ t₂) :
    Disjoint (openTri t₁) (closedTri t₂) :=
  Set.disjoint_image_of_injective hexLinearEquiv.injective (disjoint_open_closedUnitTri h)

private lemma convex_closedUnitTri (t : Tri) : Convex ℝ (closedUnitTri t) := by
  unfold closedUnitTri
  split_ifs
  · intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hx hy ⊢
    refine ⟨?_, ?_, ?_⟩
    · calc (t.1 : ℝ) = a * (t.1 : ℝ) + b * (t.1 : ℝ) := by linear_combination -(t.1 : ℝ) * hab
        _ ≤ a * x.1 + b * y.1 := add_le_add (mul_le_mul_of_nonneg_left hx.1 ha)
            (mul_le_mul_of_nonneg_left hy.1 hb)
    · calc (t.2.1 : ℝ) = a * (t.2.1 : ℝ) + b * (t.2.1 : ℝ) := by
            linear_combination -(t.2.1 : ℝ) * hab
        _ ≤ a * x.2 + b * y.2 := add_le_add (mul_le_mul_of_nonneg_left hx.2.1 ha)
            (mul_le_mul_of_nonneg_left hy.2.1 hb)
    · calc a * x.1 + b * y.1 + (a * x.2 + b * y.2)
          = a * (x.1 + x.2) + b * (y.1 + y.2) := by ring
        _ ≤ a * ((t.1 : ℝ) + (t.2.1 : ℝ) + 1) + b * ((t.1 : ℝ) + (t.2.1 : ℝ) + 1) :=
            add_le_add (mul_le_mul_of_nonneg_left hx.2.2 ha) (mul_le_mul_of_nonneg_left hy.2.2 hb)
        _ = (t.1 : ℝ) + (t.2.1 : ℝ) + 1 := by linear_combination ((t.1 : ℝ) + (t.2.1 : ℝ) + 1) * hab
  · intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hx hy ⊢
    refine ⟨?_, ?_, ?_⟩
    · calc a * x.1 + b * y.1
          ≤ a * ((t.1 : ℝ) + 1) + b * ((t.1 : ℝ) + 1) :=
            add_le_add (mul_le_mul_of_nonneg_left hx.1 ha) (mul_le_mul_of_nonneg_left hy.1 hb)
        _ = (t.1 : ℝ) + 1 := by linear_combination ((t.1 : ℝ) + 1) * hab
    · calc a * x.2 + b * y.2
          ≤ a * ((t.2.1 : ℝ) + 1) + b * ((t.2.1 : ℝ) + 1) :=
            add_le_add (mul_le_mul_of_nonneg_left hx.2.1 ha) (mul_le_mul_of_nonneg_left hy.2.1 hb)
        _ = (t.2.1 : ℝ) + 1 := by linear_combination ((t.2.1 : ℝ) + 1) * hab
    · calc (t.1 : ℝ) + (t.2.1 : ℝ) + 1
          = a * ((t.1 : ℝ) + (t.2.1 : ℝ) + 1) + b * ((t.1 : ℝ) + (t.2.1 : ℝ) + 1) := by
            linear_combination -((t.1 : ℝ) + (t.2.1 : ℝ) + 1) * hab
        _ ≤ a * (x.1 + x.2) + b * (y.1 + y.2) :=
            add_le_add (mul_le_mul_of_nonneg_left hx.2.2 ha) (mul_le_mul_of_nonneg_left hy.2.2 hb)
        _ = a * x.1 + b * y.1 + (a * x.2 + b * y.2) := by ring

private lemma convex_closedTri (t : Tri) : Convex ℝ (closedTri t) :=
  (convex_closedUnitTri t).linear_image hexLinearEquiv.toLinearMap

private lemma triShape_eq_closedTri (t : Tri) : triShape t = closedTri t := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ (convex_closedTri t)
    rintro p ⟨v, hv, rfl⟩
    rw [Finset.mem_coe, Tri.vertices] at hv
    refine ⟨((v.1 : ℝ), (v.2 : ℝ)), ?_, hexLinearEquiv_embed v⟩
    rcases t with ⟨a, b, u⟩
    cases u
    · simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hv
      simp only [closedUnitTri, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq]
      rcases hv with rfl | rfl | rfl <;> push_cast <;> exact ⟨by linarith, by linarith, by linarith⟩
    · simp only [↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hv
      simp only [closedUnitTri, ↓reduceIte, Set.mem_ofPred_eq]
      rcases hv with rfl | rfl | rfl <;> push_cast <;> exact ⟨by linarith, by linarith, by linarith⟩
  · rintro _ ⟨q, hq, rfl⟩
    rcases t with ⟨a, b, u⟩
    have hconv := convex_convexHull ℝ (embed '' (Tri.vertices (a, b, u) : Set (ℤ × ℤ)))
    have hmem : ∀ v ∈ Tri.vertices (a, b, u), embed v ∈ triShape (a, b, u) :=
      fun v hv => subset_convexHull ℝ _ ⟨v, hv, rfl⟩
    cases u
    · simp only [closedUnitTri, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at hq
      let w₁ : ℝ := (b : ℝ) + 1 - q.2
      let w₂ : ℝ := (a : ℝ) + 1 - q.1
      let w₃ : ℝ := q.1 + q.2 - ((a : ℝ) + (b : ℝ) + 1)
      have hw1 : 0 ≤ w₁ := by linarith [hq.2.1]
      have hw2 : 0 ≤ w₂ := by linarith [hq.1]
      have hw3 : 0 ≤ w₃ := by linarith [hq.2.2]
      have hsum : w₁ + w₂ + w₃ = 1 := by simp only [w₁, w₂, w₃]; ring
      have hv1 : embed (a + 1, b) ∈ triShape (a, b, false) :=
        hmem (a + 1, b) (by simp [Tri.vertices])
      have hv2 : embed (a, b + 1) ∈ triShape (a, b, false) :=
        hmem (a, b + 1) (by simp [Tri.vertices])
      have hv3 : embed (a + 1, b + 1) ∈ triShape (a, b, false) :=
        hmem (a + 1, b + 1) (by simp [Tri.vertices])
      have heq : hexLinearEquiv q =
          w₁ • embed (a + 1, b) + w₂ • embed (a, b + 1) + w₃ • embed (a + 1, b + 1) := by
        ext <;> simp only [hexLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          embed, Prod.smul_mk, smul_eq_mul, Prod.fst_add, Prod.snd_add, w₁, w₂, w₃] <;>
          push_cast <;> ring
      rw [heq]
      by_cases h12 : w₁ + w₂ = 0
      · have hw10 : w₁ = 0 := by linarith
        have hw20 : w₂ = 0 := by linarith
        have hw31 : w₃ = 1 := by linarith
        rw [hw10, hw20, hw31, zero_smul, zero_smul, one_smul, zero_add, zero_add]
        exact hv3
      · have h12_pos : 0 < w₁ + w₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
        have hmid : (w₁ / (w₁ + w₂)) • embed (a + 1, b) +
            (w₂ / (w₁ + w₂)) • embed (a, b + 1) ∈ triShape (a, b, false) :=
          hconv hv1 hv2 (div_nonneg hw1 (le_of_lt h12_pos))
            (div_nonneg hw2 (le_of_lt h12_pos)) (by field_simp)
        have hfull := hconv hmid hv3 (le_of_lt h12_pos) hw3 (by linarith)
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h12, mul_div_cancel₀ _ h12] at hfull
        exact hfull
    · simp only [closedUnitTri, ↓reduceIte, Set.mem_ofPred_eq] at hq
      let w₁ : ℝ := (a : ℝ) + (b : ℝ) + 1 - q.1 - q.2
      let w₂ : ℝ := q.1 - (a : ℝ)
      let w₃ : ℝ := q.2 - (b : ℝ)
      have hw1 : 0 ≤ w₁ := by linarith [hq.2.2]
      have hw2 : 0 ≤ w₂ := by linarith [hq.1]
      have hw3 : 0 ≤ w₃ := by linarith [hq.2.1]
      have hsum : w₁ + w₂ + w₃ = 1 := by simp only [w₁, w₂, w₃]; ring
      have hv1 : embed (a, b) ∈ triShape (a, b, true) :=
        hmem (a, b) (by simp [Tri.vertices])
      have hv2 : embed (a + 1, b) ∈ triShape (a, b, true) :=
        hmem (a + 1, b) (by simp [Tri.vertices])
      have hv3 : embed (a, b + 1) ∈ triShape (a, b, true) :=
        hmem (a, b + 1) (by simp [Tri.vertices])
      have heq : hexLinearEquiv q =
          w₁ • embed (a, b) + w₂ • embed (a + 1, b) + w₃ • embed (a, b + 1) := by
        ext <;> simp only [hexLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          embed, Prod.smul_mk, smul_eq_mul, Prod.fst_add, Prod.snd_add, w₁, w₂, w₃] <;>
          push_cast <;> ring
      rw [heq]
      by_cases h12 : w₁ + w₂ = 0
      · have hw10 : w₁ = 0 := by linarith
        have hw20 : w₂ = 0 := by linarith
        have hw31 : w₃ = 1 := by linarith
        rw [hw10, hw20, hw31, zero_smul, zero_smul, one_smul, zero_add, zero_add]
        exact hv3
      · have h12_pos : 0 < w₁ + w₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
        have hmid : (w₁ / (w₁ + w₂)) • embed (a, b) +
            (w₂ / (w₁ + w₂)) • embed (a + 1, b) ∈ triShape (a, b, true) :=
          hconv hv1 hv2 (div_nonneg hw1 (le_of_lt h12_pos))
            (div_nonneg hw2 (le_of_lt h12_pos)) (by field_simp)
        have hfull := hconv hmid hv3 (le_of_lt h12_pos) hw3 (by linarith)
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h12, mul_div_cancel₀ _ h12] at hfull
        exact hfull

private lemma abs_radius_sub_triRadius_lt {t : Tri} {p : ℝ × ℝ} (hp : p ∈ closedTri t) :
    |radius p - triRadius t| < 1 := by
  rcases hp with ⟨q, hq, rfl⟩
  have h1 := abs_radius_sub_le (hexLinearEquiv q) (triCenter t)
  refine lt_of_le_of_lt h1 ?_
  unfold radius
  rw [Real.sqrt_lt' one_pos]
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rcases t with ⟨a, b, u⟩
  cases u
  · simp only [closedUnitTri, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at hq
    simp only [hexLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      triCenter, Bool.false_eq_true, ↓reduceIte]
    set dx : ℝ := q.1 - ((a : ℝ) + 2 / 3)
    set dy : ℝ := q.2 - ((b : ℝ) + 2 / 3)
    have hdx_le : dx ≤ 1 / 3 := by dsimp [dx]; linarith [hq.1]
    have hdy_le : dy ≤ 1 / 3 := by dsimp [dy]; linarith [hq.2.1]
    have hsum_ge : -(1 / 3) ≤ dx + dy := by dsimp [dx, dy]; linarith [hq.2.2]
    have hdx_ge : -(2 / 3) ≤ dx := by linarith
    have hdy_ge : -(2 / 3) ≤ dy := by linarith
    have hnorm : (q.1 + q.2 / 2 - ((a : ℝ) + 2 / 3 + ((b : ℝ) + 2 / 3) / 2)) ^ 2 +
        (q.2 * Real.sqrt 3 / 2 - ((b : ℝ) + 2 / 3) * Real.sqrt 3 / 2) ^ 2 =
        dx ^ 2 + dx * dy + dy ^ 2 := by
      have h1' : q.1 + q.2 / 2 - ((a : ℝ) + 2 / 3 + ((b : ℝ) + 2 / 3) / 2) = dx + dy / 2 := by
        dsimp [dx, dy]; ring
      have h2' : q.2 * Real.sqrt 3 / 2 - ((b : ℝ) + 2 / 3) * Real.sqrt 3 / 2 =
          dy * Real.sqrt 3 / 2 := by dsimp [dy]; ring
      rw [h1', h2']
      nlinarith [hsq3]
    rw [hnorm]
    have hquad : dx ^ 2 + dx * dy + dy ^ 2 =
        1 / 3 - (1 / 3 - dx) * (1 / 3 - dy) - (1 / 3 + dx + dy) * (1 / 3 - dx) -
        (1 / 3 + dx + dy) * (1 / 3 - dy) := by ring
    nlinarith [mul_nonneg (show 0 ≤ 1 / 3 - dx by linarith) (show 0 ≤ 1 / 3 - dy by linarith),
      mul_nonneg (show 0 ≤ 1 / 3 + dx + dy by linarith) (show 0 ≤ 1 / 3 - dx by linarith),
      mul_nonneg (show 0 ≤ 1 / 3 + dx + dy by linarith) (show 0 ≤ 1 / 3 - dy by linarith)]
  · simp only [closedUnitTri, ↓reduceIte, Set.mem_ofPred_eq] at hq
    simp only [hexLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      triCenter, ↓reduceIte]
    set dx : ℝ := q.1 - ((a : ℝ) + 1 / 3)
    set dy : ℝ := q.2 - ((b : ℝ) + 1 / 3)
    have hdx_ge : -(1 / 3) ≤ dx := by dsimp [dx]; linarith [hq.1]
    have hdy_ge : -(1 / 3) ≤ dy := by dsimp [dy]; linarith [hq.2.1]
    have hsum_le : dx + dy ≤ 1 / 3 := by dsimp [dx, dy]; linarith [hq.2.2]
    have hnorm : (q.1 + q.2 / 2 - ((a : ℝ) + 1 / 3 + ((b : ℝ) + 1 / 3) / 2)) ^ 2 +
        (q.2 * Real.sqrt 3 / 2 - ((b : ℝ) + 1 / 3) * Real.sqrt 3 / 2) ^ 2 =
        dx ^ 2 + dx * dy + dy ^ 2 := by
      have h1' : q.1 + q.2 / 2 - ((a : ℝ) + 1 / 3 + ((b : ℝ) + 1 / 3) / 2) = dx + dy / 2 := by
        dsimp [dx, dy]; ring
      have h2' : q.2 * Real.sqrt 3 / 2 - ((b : ℝ) + 1 / 3) * Real.sqrt 3 / 2 =
          dy * Real.sqrt 3 / 2 := by dsimp [dy]; ring
      rw [h1', h2']
      nlinarith [hsq3]
    rw [hnorm]
    have hquad : dx ^ 2 + dx * dy + dy ^ 2 =
        1 / 3 - (dx + 1 / 3) * (dy + 1 / 3) - (1 / 3 - dx - dy) * (dx + 1 / 3) -
        (1 / 3 - dx - dy) * (dy + 1 / 3) := by ring
    nlinarith [mul_nonneg (show 0 ≤ dx + 1 / 3 by linarith) (show 0 ≤ dy + 1 / 3 by linarith),
      mul_nonneg (show 0 ≤ 1 / 3 - dx - dy by linarith) (show 0 ≤ dx + 1 / 3 by linarith),
      mul_nonneg (show 0 ≤ 1 / 3 - dx - dy by linarith) (show 0 ≤ dy + 1 / 3 by linarith)]

private lemma exists_tri_in_hexagon_of_radius_lt {n : ℕ} {p : ℝ × ℝ}
    (hp : radius p < hexR n) :
    ∃ t ∈ hexagon n, p ∈ closedTri t := by
  let q := hexLinearEquiv.symm p
  have hp_eq : hexLinearEquiv q = p := hexLinearEquiv.apply_symm_apply p
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrad_sq : p.1 ^ 2 + p.2 ^ 2 < (n : ℝ) ^ 2 * 3 / 4 := by
    have hrad_nn : 0 ≤ radius p := radius_nonneg p
    have hlt_sq : (radius p) ^ 2 < (hexR n) ^ 2 := by nlinarith
    have h1 : (radius p) ^ 2 = p.1 ^ 2 + p.2 ^ 2 := Real.sq_sqrt (by positivity)
    have h2 : (hexR n) ^ 2 = (n : ℝ) ^ 2 * 3 / 4 := by
      unfold hexR; rw [div_pow, mul_pow, hsq3]; ring
    linarith
  have hp1 : p.1 = q.1 + q.2 / 2 := congrArg Prod.fst hp_eq.symm
  have hp2 : p.2 = q.2 * Real.sqrt 3 / 2 := congrArg Prod.snd hp_eq.symm
  have hq_norm : q.1 ^ 2 + q.1 * q.2 + q.2 ^ 2 < (n : ℝ) ^ 2 * 3 / 4 := by
    have : p.1 ^ 2 + p.2 ^ 2 = q.1 ^ 2 + q.1 * q.2 + q.2 ^ 2 := by
      rw [hp1, hp2]; nlinarith [hsq3]
    linarith
  have hu_sq : q.1 ^ 2 < (n : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (q.1 / 2 + q.2)]
  have hv_sq : q.2 ^ 2 < (n : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (q.1 + q.2 / 2)]
  have huv_sq : (q.1 + q.2) ^ 2 < (n : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (q.1 - q.2)]
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hu_lt : |q.1| < n := by
    rw [abs_lt]; constructor <;> nlinarith
  have hv_lt : |q.2| < n := by
    rw [abs_lt]; constructor <;> nlinarith
  have huv_lt : |q.1 + q.2| < n := by
    rw [abs_lt]; constructor <;> nlinarith
  let a : ℤ := ⌊q.1⌋
  let b : ℤ := ⌊q.2⌋
  have ha_le : (a : ℝ) ≤ q.1 := Int.floor_le q.1
  have ha_lt : q.1 < (a : ℝ) + 1 := Int.lt_floor_add_one q.1
  have hb_le : (b : ℝ) ≤ q.2 := Int.floor_le q.2
  have hb_lt : q.2 < (b : ℝ) + 1 := Int.lt_floor_add_one q.2
  have ha_ge_neg : -(n : ℤ) ≤ a := by
    exact Int.le_floor.mpr (by push_cast; linarith [(abs_lt.mp hu_lt).1])
  have ha_le_pred : a + 1 ≤ (n : ℤ) := by
    have : (a : ℝ) < (n : ℝ) := lt_of_le_of_lt ha_le (abs_lt.mp hu_lt).2
    have : a < (n : ℤ) := by exact_mod_cast this
    omega
  have hb_ge_neg : -(n : ℤ) ≤ b := by
    exact Int.le_floor.mpr (by push_cast; linarith [(abs_lt.mp hv_lt).1])
  have hb_le_pred : b + 1 ≤ (n : ℤ) := by
    have : (b : ℝ) < (n : ℝ) := lt_of_le_of_lt hb_le (abs_lt.mp hv_lt).2
    have : b < (n : ℤ) := by exact_mod_cast this
    omega
  by_cases hsum : q.1 + q.2 ≤ (a : ℝ) + (b : ℝ) + 1
  · refine ⟨(a, b, true), ?_, ⟨q, ?_, hp_eq⟩⟩
    · have hab_ge : -(n : ℤ) ≤ a + b := by
        have : (-(n : ℤ) : ℝ) < (a : ℝ) + (b : ℝ) + 1 := by
          push_cast; linarith [(abs_lt.mp huv_lt).1]
        have : -(n : ℤ) < a + b + 1 := by exact_mod_cast this
        omega
      have hab_le : a + b + 1 ≤ (n : ℤ) := by
        have : (a : ℝ) + (b : ℝ) < (n : ℝ) := by linarith [(abs_lt.mp huv_lt).2]
        have : a + b < (n : ℤ) := by exact_mod_cast this
        omega
      rw [hexagon, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_product,
        Finset.mem_Icc]
      refine ⟨⟨⟨by dsimp only; omega, by dsimp only; omega⟩,
        ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, by simp⟩⟩, ?_⟩
      intro v hv
      simp only [Tri.vertices, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;>
        simp only [InHexagon, abs_le] <;> exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    · exact ⟨ha_le, hb_le, hsum⟩
  · push Not at hsum
    refine ⟨(a, b, false), ?_, ⟨q, ?_, hp_eq⟩⟩
    · have hab_ge : -(n : ℤ) ≤ a + b + 1 := by
        have : (-(n : ℤ) : ℝ) < (a : ℝ) + (b : ℝ) + 2 := by
          push_cast; linarith [(abs_lt.mp huv_lt).1]
        have : -(n : ℤ) < a + b + 2 := by exact_mod_cast this
        omega
      have hab_le : a + b + 2 ≤ (n : ℤ) := by
        have : (a : ℝ) + (b : ℝ) + 1 < (n : ℝ) := lt_trans hsum (abs_lt.mp huv_lt).2
        have : a + b + 1 < (n : ℤ) := by exact_mod_cast this
        omega
      rw [hexagon, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_product,
        Finset.mem_Icc]
      refine ⟨⟨⟨by dsimp only; omega, by dsimp only; omega⟩,
        ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, by simp⟩⟩, ?_⟩
      intro v hv
      simp only [Tri.vertices, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert,
        Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;>
        simp only [InHexagon, abs_le] <;> exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    · exact ⟨le_of_lt ha_lt, le_of_lt hb_lt, le_of_lt hsum⟩

private lemma hex_tiling_unique_lozenge {n : ℕ} {T : Finset Lozenge}
    (hT : T ∈ hexTilings n) {t : Tri} (ht : t ∈ hexagon n) :
    ∃! d ∈ T, t ∈ d.tris := by
  rw [hexTilings, Finset.mem_filter] at hT
  have hcard := hT.2 t ht
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hcard
  refine ⟨d, ?_, ?_⟩
  · have hmem : d ∈ T.filter fun e => t ∈ e.tris := by rw [hd]; simp
    exact Finset.mem_filter.mp hmem
  · intro e he
    have hmem : e ∈ T.filter fun d' => t ∈ d'.tris := Finset.mem_filter.mpr he
    rw [hd, Finset.mem_singleton] at hmem
    exact hmem

private lemma hex_lozenge_tris_subset {n : ℕ} {T : Finset Lozenge}
    (hT : T ∈ hexTilings n) {d : Lozenge} (hd : d ∈ T) :
    d.tris ⊆ hexagon n := by
  rw [hexTilings, Finset.mem_filter, Finset.mem_powerset] at hT
  have hd_hex : d ∈ hexLozenges n := hT.1 hd
  rw [hexLozenges, Finset.mem_filter] at hd_hex
  exact hd_hex.2

private lemma hex_nonFrozen_or_frozen {n : ℕ} {T : Finset Lozenge}
    (hT : T ∈ hexTilings n) {t : Tri} (ht : t ∈ hexagon n) :
    t ∈ hexNonFrozenTris n T ∨ t ∈ hexFrozenTris n T := by
  obtain ⟨d, ⟨hdT, htd⟩, _⟩ := hex_tiling_unique_lozenge hT ht
  by_cases hf : Frozen T (fun e : Lozenge => e.2.2) LozengeAdj (LozengeAtBoundary n) d
  · right
    rw [hexFrozenTris, Finset.mem_biUnion]
    exact ⟨d, Finset.mem_filter.mpr ⟨hdT, hf⟩, htd⟩
  · left
    rw [hexNonFrozenTris, Finset.mem_biUnion]
    exact ⟨d, Finset.mem_filter.mpr ⟨hdT, hf⟩, htd⟩

private lemma closedTri_subset_hexTemperate {n : ℕ} {T : Finset Lozenge} {t : Tri}
    (ht : t ∈ hexNonFrozenTris n T) :
    closedTri t ⊆ hexTemperate n T := by
  rw [hexNonFrozenTris, Finset.mem_biUnion] at ht
  obtain ⟨d, hd, htd⟩ := ht
  rw [Finset.mem_filter] at hd
  intro p hp
  rw [hexTemperate, temperate]
  refine Set.mem_iUnion₂.mpr ⟨d, hd.1, ?_⟩
  refine Set.mem_iUnion.mpr ⟨hd.2, ?_⟩
  rw [Lozenge.shape]
  refine Set.mem_iUnion₂.mpr ⟨t, htd, ?_⟩
  change p ∈ triShape t
  rwa [triShape_eq_closedTri]

private lemma disjoint_openTri_hexTemperate {n : ℕ} {T : Finset Lozenge}
    (hT : T ∈ hexTilings n) {t : Tri} (ht : t ∈ hexFrozenTris n T) :
    Disjoint (openTri t) (hexTemperate n T) := by
  rw [hexFrozenTris, Finset.mem_biUnion] at ht
  obtain ⟨d₀, hd₀, htd₀⟩ := ht
  rw [Finset.mem_filter] at hd₀
  have ht_hex : t ∈ hexagon n := hex_lozenge_tris_subset hT hd₀.1 htd₀
  obtain ⟨d_uniq, _, huniq⟩ := hex_tiling_unique_lozenge hT ht_hex
  have hd₀_eq : d₀ = d_uniq := huniq d₀ ⟨hd₀.1, htd₀⟩
  rw [Set.disjoint_left]
  intro p hp_open hp_temp
  rw [hexTemperate, temperate] at hp_temp
  rcases Set.mem_iUnion₂.mp hp_temp with ⟨d, hdT, hp_d⟩
  rcases Set.mem_iUnion.mp hp_d with ⟨hnf, hp_shape⟩
  rw [Lozenge.shape] at hp_shape
  rcases Set.mem_iUnion₂.mp hp_shape with ⟨t', ht'd, hp_t'⟩
  have hp_cl : p ∈ closedTri t' := by
    rw [← triShape_eq_closedTri]
    exact hp_t'
  have hne : t ≠ t' := by
    rintro rfl
    have heq : d = d_uniq := huniq d ⟨hdT, ht'd⟩
    rw [← hd₀_eq] at heq
    exact hnf (heq ▸ hd₀.2)
  exact Set.disjoint_left.mp (disjoint_open_closedTri hne) hp_open hp_cl

private lemma hex_bridge {n : ℕ} {T : Finset Lozenge} (hT : T ∈ hexTilings n) {δ : ℝ}
    (hδ : 0 ≤ δ)
    (h_out_ub : ∀ t ∈ hexNonFrozenTris n T, triRadius t ≤ hexR n + δ)
    (h_in_ub : ∀ t ∈ hexFrozenTris n T, hexR n - δ ≤ triRadius t) :
    (∀ p ∈ hexTemperate n T, radius p ≤ hexR n + δ + 1) ∧
    (∀ p, radius p < hexR n - δ - 1 → p ∈ hexTemperate n T) ∧
    (Real.sqrt 3 / 4) *
        (((hexNonFrozenTris n T).filter fun t => hexR n + 1 ≤ triRadius t).card : ℝ) ≤
      (volume (hexTemperate n T \ openDisk (hexR n))).toReal ∧
    (Real.sqrt 3 / 4) *
        (((hexFrozenTris n T).filter fun t => triRadius t ≤ hexR n - 1).card : ℝ) ≤
      (volume (openDisk (hexR n) \ hexTemperate n T)).toReal := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [hexTemperate, temperate] at hp
    rcases Set.mem_iUnion₂.mp hp with ⟨d, hdT, hp_d⟩
    rcases Set.mem_iUnion.mp hp_d with ⟨hnf, hp_shape⟩
    rw [Lozenge.shape] at hp_shape
    rcases Set.mem_iUnion₂.mp hp_shape with ⟨t, htd, hp_t⟩
    have ht_nf : t ∈ hexNonFrozenTris n T := by
      rw [hexNonFrozenTris, Finset.mem_biUnion]
      exact ⟨d, Finset.mem_filter.mpr ⟨hdT, hnf⟩, htd⟩
    have hp_cl : p ∈ closedTri t := by rw [← triShape_eq_closedTri]; exact hp_t
    have hrad := abs_radius_sub_triRadius_lt hp_cl
    have htr := h_out_ub t ht_nf
    linarith [(abs_lt.mp hrad).2]
  · intro p hp
    have hp_lt : radius p < hexR n := by linarith
    obtain ⟨t, ht_hex, hp_cl⟩ := exists_tri_in_hexagon_of_radius_lt hp_lt
    have hrad := abs_radius_sub_triRadius_lt hp_cl
    have htr_lt : triRadius t < hexR n - δ := by linarith [(abs_lt.mp hrad).1]
    rcases hex_nonFrozen_or_frozen hT ht_hex with hnf | hf
    · exact closedTri_subset_hexTemperate hnf hp_cl
    · linarith [h_in_ub t hf]
  · let F := (hexNonFrozenTris n T).filter fun t => hexR n + 1 ≤ triRadius t
    have hsub : (⋃ t ∈ F, openTri t) ⊆ hexTemperate n T \ openDisk (hexR n) := by
      intro p hp
      rcases Set.mem_iUnion₂.mp hp with ⟨t, htF, hp_open⟩
      rw [Finset.mem_filter] at htF
      have hp_cl := openTri_subset_closed t hp_open
      refine ⟨closedTri_subset_hexTemperate htF.1 hp_cl, ?_⟩
      change ¬ radius p < hexR n
      have hrad := abs_radius_sub_triRadius_lt hp_cl
      linarith [(abs_lt.mp hrad).1]
    have hdisj : (F : Set Tri).PairwiseDisjoint openTri := fun t₁ _ t₂ _ hne =>
      Disjoint.mono_right (openTri_subset_closed t₂) (disjoint_open_closedTri hne)
    have hvol_eq : volume (⋃ t ∈ F, openTri t) =
        ENNReal.ofReal ((Real.sqrt 3 / 4) * (F.card : ℝ)) := by
      rw [measure_biUnion_finset hdisj (fun t _ => measurableSet_openTri t)]
      simp only [volume_openTri, Finset.sum_const, nsmul_eq_mul]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, mul_comm]
    have hfin : volume (hexTemperate n T \ openDisk (hexR n)) ≠ ⊤ := by
      have hsub_disk : hexTemperate n T \ openDisk (hexR n) ⊆ closedDisk (hexR n + δ + 1) := by
        intro p ⟨hp, _⟩
        rw [hexTemperate, temperate] at hp
        rcases Set.mem_iUnion₂.mp hp with ⟨d, hdT, hp_d⟩
        rcases Set.mem_iUnion.mp hp_d with ⟨hnf, hp_shape⟩
        rw [Lozenge.shape] at hp_shape
        rcases Set.mem_iUnion₂.mp hp_shape with ⟨t, htd, hp_t⟩
        have ht_nf : t ∈ hexNonFrozenTris n T := by
          rw [hexNonFrozenTris, Finset.mem_biUnion]
          exact ⟨d, Finset.mem_filter.mpr ⟨hdT, hnf⟩, htd⟩
        have hp_cl : p ∈ closedTri t := by rw [← triShape_eq_closedTri]; exact hp_t
        have hrad := abs_radius_sub_triRadius_lt hp_cl
        have htr := h_out_ub t ht_nf
        change radius p ≤ hexR n + δ + 1
        linarith [(abs_lt.mp hrad).2]
      have hR_nn : 0 ≤ hexR n + δ + 1 := by
        have : 0 ≤ hexR n := by unfold hexR; positivity
        linarith
      exact ne_top_of_le_ne_top (by rw [volume_closedDisk hR_nn]; exact ENNReal.ofReal_ne_top)
        (measure_mono hsub_disk)
    have hmono := ENNReal.toReal_mono hfin (measure_mono hsub)
    rw [hvol_eq, ENNReal.toReal_ofReal (by positivity)] at hmono
    exact hmono
  · let F := (hexFrozenTris n T).filter fun t => triRadius t ≤ hexR n - 1
    have hsub : (⋃ t ∈ F, openTri t) ⊆ openDisk (hexR n) \ hexTemperate n T := by
      intro p hp
      rcases Set.mem_iUnion₂.mp hp with ⟨t, htF, hp_open⟩
      rw [Finset.mem_filter] at htF
      have hp_cl := openTri_subset_closed t hp_open
      refine ⟨?_, Set.disjoint_left.mp (disjoint_openTri_hexTemperate hT htF.1) hp_open⟩
      change radius p < hexR n
      have hrad := abs_radius_sub_triRadius_lt hp_cl
      linarith [(abs_lt.mp hrad).2]
    have hdisj : (F : Set Tri).PairwiseDisjoint openTri := fun t₁ _ t₂ _ hne =>
      Disjoint.mono_right (openTri_subset_closed t₂) (disjoint_open_closedTri hne)
    have hvol_eq : volume (⋃ t ∈ F, openTri t) =
        ENNReal.ofReal ((Real.sqrt 3 / 4) * (F.card : ℝ)) := by
      rw [measure_biUnion_finset hdisj (fun t _ => measurableSet_openTri t)]
      simp only [volume_openTri, Finset.sum_const, nsmul_eq_mul]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, mul_comm]
    have hfin : volume (openDisk (hexR n) \ hexTemperate n T) ≠ ⊤ := by
      have hR_nn : 0 ≤ hexR n := by unfold hexR; positivity
      exact ne_top_of_le_ne_top (by rw [volume_openDisk hR_nn]; exact ENNReal.ofReal_ne_top)
        (measure_mono Set.sdiff_subset)
    have hmono := ENNReal.toReal_mono hfin (measure_mono hsub)
    rw [hvol_eq, ENNReal.toReal_ofReal (by positivity)] at hmono
    exact hmono

/-! ### Section 5: Asymptotic power-order transfer and main reduction theorem -/

private lemma eventually_mul_rpow_le {c a b : ℝ} (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ a ≤ (n : ℝ) ^ b := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (b - a)) atTop atTop :=
    (tendsto_rpow_atTop hba).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (max c 1), eventually_ge_atTop 1] with n hn hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hc_le : c ≤ (n : ℝ) ^ (b - a) := le_trans (le_max_left c 1) hn
  calc c * (n : ℝ) ^ a
      ≤ (n : ℝ) ^ (b - a) * (n : ℝ) ^ a := by
        exact mul_le_mul_of_nonneg_right hc_le (Real.rpow_nonneg (le_of_lt hn_pos) a)
    _ = (n : ℝ) ^ b := by
        rw [← Real.rpow_add hn_pos, sub_add_cancel]

private lemma tendsto_prob_mono {σ : Type*} {S : ℕ → Finset σ} {P Q : ℕ → σ → Prop}
    [∀ n, DecidablePred (P n)] [∀ n, DecidablePred (Q n)]
    (hP : Tendsto (fun n : ℕ => (((S n).filter (P n)).card : ℝ) / ((S n).card : ℝ)) atTop (𝓝 1))
    (himp : ∀ᶠ n : ℕ in atTop, ∀ s ∈ S n, P n s → Q n s) :
    Tendsto (fun n : ℕ => (((S n).filter (Q n)).card : ℝ) / ((S n).card : ℝ)) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hP tendsto_const_nhds ?_ ?_
  · filter_upwards [himp] with n hn
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast Finset.card_le_card (fun s hs => by
      rw [Finset.mem_filter] at hs ⊢
      exact ⟨hs.1, hn s hs.1 hs.2⟩)
  · filter_upwards [hP.eventually (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with n hn
    have hcard_pos : (0 : ℝ) < ((S n).card : ℝ) := by
      by_contra hle
      push Not at hle
      have h0 : ((S n).card : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
      rw [h0, div_zero] at hn
      exact lt_irrefl 0 hn
    rw [div_le_one hcard_pos]
    exact_mod_cast Finset.card_filter_le (S n) (Q n)

private lemma rpow_window_of_geom_sandwich
    {Z : Set (ℝ × ℝ)} {R c κ ε δ : ℝ} {n : ℕ}
    (hc : 0 < c) (hκ : 0 < κ) (hn2 : 2 ≤ n) (hRn_eq : R = c * (n : ℝ))
    (hδ_pos : 0 < δ)
    (hb1 : (2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3 + δ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3 + ε))
    (hb2 : (2 / c) * (n : ℝ) ^ ((1 : ℝ) / 3 + δ) ≤ (n : ℝ) ^ (1 : ℝ))
    (hb3 : (8 * Real.pi * c) * (n : ℝ) ^ ((4 : ℝ) / 3 + δ) ≤ (n : ℝ) ^ ((4 : ℝ) / 3 + ε))
    (hb4 : (1 / κ) * (n : ℝ) ^ ((4 : ℝ) / 3 - ε) ≤ (n : ℝ) ^ ((4 : ℝ) / 3 - δ))
    (hb5 : ((3 * Real.pi * c) / κ) * (n : ℝ) ^ ((4 : ℝ) / 3 - ε) ≤ (n : ℝ) ^ ((4 : ℝ) / 3 - δ))
    (hZ_sub : ∀ p ∈ Z, radius p ≤ R + (n : ℝ) ^ ((1 : ℝ) / 3 + δ) + 1)
    (hZ_sup : ∀ p, radius p < R - (n : ℝ) ^ ((1 : ℝ) / 3 + δ) - 1 → p ∈ Z)
    (h_out : κ * (n : ℝ) ^ ((4 : ℝ) / 3 - δ) ≤ (volume (Z \ openDisk R)).toReal)
    (h_in : κ * (n : ℝ) ^ ((4 : ℝ) / 3 - δ) ≤ (volume (openDisk R \ Z)).toReal) :
    ((n : ℝ) ^ ((4 : ℝ) / 3 - ε) ≤ symmDiffArea Z R ∧
      symmDiffArea Z R ≤ (n : ℝ) ^ ((4 : ℝ) / 3 + ε)) ∧
    ((n : ℝ) ^ ((1 : ℝ) / 3 - ε) ≤ outerRadius Z - R ∧
      outerRadius Z - R ≤ (n : ℝ) ^ ((1 : ℝ) / 3 + ε)) ∧
    ((n : ℝ) ^ ((1 : ℝ) / 3 - ε) ≤ R - innerRadius Z ∧
      R - innerRadius Z ≤ (n : ℝ) ^ ((1 : ℝ) / 3 + ε)) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hRn_pos : 0 < R := by rw [hRn_eq]; positivity
  have hpow_ge1 : 1 ≤ (n : ℝ) ^ ((1 : ℝ) / 3 + δ) :=
    Real.one_le_rpow hn_ge1 (by linarith)
  have hpow_nn : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 3 + δ) := by linarith
  have hδ1_lt_R : (n : ℝ) ^ ((1 : ℝ) / 3 + δ) + 1 < R := by
    have h2' : 2 * (n : ℝ) ^ ((1 : ℝ) / 3 + δ) ≤ c * (n : ℝ) := by
      rw [Real.rpow_one] at hb2
      have hmul := mul_le_mul_of_nonneg_left hb2 (le_of_lt hc)
      have hcancel : c * (2 / c * (n : ℝ) ^ ((1 : ℝ) / 3 + δ)) =
          2 * (n : ℝ) ^ ((1 : ℝ) / 3 + δ) := by field_simp
      linarith
    have hpow_gt1 : 1 < (n : ℝ) ^ ((1 : ℝ) / 3 + δ) :=
      Real.one_lt_rpow (by exact_mod_cast hn2) (by linarith)
    linarith
  have hA_pos : 0 < κ * (n : ℝ) ^ ((4 : ℝ) / 3 - δ) :=
    mul_pos hκ (Real.rpow_pos_of_pos hn_pos _)
  obtain ⟨hsd_lo, hsd_hi, hrp_lo, hrp_hi, hrm_lo, hrm_hi⟩ :=
    geom_sandwich_of_discrete hRn_pos hpow_nn hδ1_lt_R hA_pos hA_pos hZ_sub hZ_sup h_out h_in
  have hmul_pow : (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3 + δ) = (n : ℝ) ^ ((4 : ℝ) / 3 + δ) := by
    symm
    rw [show (4 : ℝ) / 3 + δ = 1 + ((1 : ℝ) / 3 + δ) by ring,
      Real.rpow_add hn_pos, Real.rpow_one]
  have hmul_pow_lo : (n : ℝ) ^ ((1 : ℝ) / 3 - ε) * (n : ℝ) = (n : ℝ) ^ ((4 : ℝ) / 3 - ε) := by
    symm
    rw [show (4 : ℝ) / 3 - ε = ((1 : ℝ) / 3 - ε) + 1 by ring,
      Real.rpow_add hn_pos, Real.rpow_one]
  have hκ_lo : (n : ℝ) ^ ((4 : ℝ) / 3 - ε) ≤ κ * (n : ℝ) ^ ((4 : ℝ) / 3 - δ) := by
    have hmul := mul_le_mul_of_nonneg_left hb4 (le_of_lt hκ)
    have hcancel : κ * (1 / κ * (n : ℝ) ^ ((4 : ℝ) / 3 - ε)) = (n : ℝ) ^ ((4 : ℝ) / 3 - ε) := by
      field_simp
    linarith
  have h3pi_lo : (n : ℝ) ^ ((1 : ℝ) / 3 - ε) ≤
      κ * (n : ℝ) ^ ((4 : ℝ) / 3 - δ) / (3 * Real.pi * R) := by
    rw [le_div_iff₀ (by positivity), hRn_eq]
    have hmul := mul_le_mul_of_nonneg_left hb5 (le_of_lt hκ)
    have hcancel : κ * ((3 * Real.pi * c) / κ * (n : ℝ) ^ ((4 : ℝ) / 3 - ε)) =
        (3 * Real.pi * c) * (n : ℝ) ^ ((4 : ℝ) / 3 - ε) := by field_simp
    have hrew : (n : ℝ) ^ ((1 : ℝ) / 3 - ε) * (3 * Real.pi * (c * (n : ℝ))) =
        (3 * Real.pi * c) * (n : ℝ) ^ ((4 : ℝ) / 3 - ε) := by
      calc (n : ℝ) ^ ((1 : ℝ) / 3 - ε) * (3 * Real.pi * (c * (n : ℝ)))
          = (3 * Real.pi * c) * ((n : ℝ) ^ ((1 : ℝ) / 3 - ε) * (n : ℝ)) := by ring
        _ = (3 * Real.pi * c) * (n : ℝ) ^ ((4 : ℝ) / 3 - ε) := by rw [hmul_pow_lo]
    linarith
  have h2pi_lo : (n : ℝ) ^ ((1 : ℝ) / 3 - ε) ≤
      κ * (n : ℝ) ^ ((4 : ℝ) / 3 - δ) / (2 * Real.pi * R) := by
    refine le_trans h3pi_lo ?_
    exact div_le_div_of_nonneg_left (le_of_lt hA_pos) (by positivity) (by nlinarith [Real.pi_pos])
  have hsd_hi' : 4 * Real.pi * R * ((n : ℝ) ^ ((1 : ℝ) / 3 + δ) + 1) ≤
      (n : ℝ) ^ ((4 : ℝ) / 3 + ε) := by
    calc 4 * Real.pi * R * ((n : ℝ) ^ ((1 : ℝ) / 3 + δ) + 1)
        ≤ 4 * Real.pi * (c * (n : ℝ)) * (2 * (n : ℝ) ^ ((1 : ℝ) / 3 + δ)) := by
          rw [hRn_eq]
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (8 * Real.pi * c) * ((n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3 + δ)) := by ring
      _ = (8 * Real.pi * c) * (n : ℝ) ^ ((4 : ℝ) / 3 + δ) := by rw [hmul_pow]
      _ ≤ (n : ℝ) ^ ((4 : ℝ) / 3 + ε) := hb3
  exact ⟨⟨le_trans hκ_lo hsd_lo, le_trans hsd_hi hsd_hi'⟩,
    ⟨le_trans h3pi_lo hrp_lo, le_trans hrp_hi (by linarith)⟩,
    ⟨le_trans h2pi_lo hrm_lo, le_trans hrm_hi (by linarith)⟩⟩

private lemma model_three_power_orders
    {σ : Type*} {S : ℕ → Finset σ} {Z : ℕ → σ → Set (ℝ × ℝ)} {R : ℕ → ℝ}
    {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) (hR : ∀ n, R n = c * (n : ℝ))
    {P : ℝ → ℕ → σ → Prop} [∀ δ n, DecidablePred (P δ n)]
    (hP : ∀ δ > 0, Tendsto (fun n : ℕ => (((S n).filter (P δ n)).card : ℝ) / ((S n).card : ℝ))
      atTop (𝓝 1))
    (hbridge : ∀ δ > 0, ∀ n, ∀ s ∈ S n, P δ n s →
      (∀ p ∈ Z n s, radius p ≤ R n + (n : ℝ) ^ ((1 : ℝ) / 3 + δ) + 1) ∧
      (∀ p, radius p < R n - (n : ℝ) ^ ((1 : ℝ) / 3 + δ) - 1 → p ∈ Z n s) ∧
      κ * (n : ℝ) ^ ((4 : ℝ) / 3 - δ) ≤ (volume (Z n s \ openDisk (R n))).toReal ∧
      κ * (n : ℝ) ^ ((4 : ℝ) / 3 - δ) ≤ (volume (openDisk (R n) \ Z n s)).toReal) :
    HasTypicalPowerOrder S (fun n s => symmDiffArea (Z n s) (R n)) ∧
    HasTypicalPowerOrder S (fun n s => outerRadius (Z n s) - R n) ∧
    HasTypicalPowerOrder S (fun n s => R n - innerRadius (Z n s)) := by
  have hmain : ∀ ε > 0,
      ∀ᶠ n : ℕ in atTop, ∀ s ∈ S n, P (min (ε / 2) (1 / 6)) n s →
        ((n : ℝ) ^ ((4 : ℝ) / 3 - ε) ≤ symmDiffArea (Z n s) (R n) ∧
          symmDiffArea (Z n s) (R n) ≤ (n : ℝ) ^ ((4 : ℝ) / 3 + ε)) ∧
        ((n : ℝ) ^ ((1 : ℝ) / 3 - ε) ≤ outerRadius (Z n s) - R n ∧
          outerRadius (Z n s) - R n ≤ (n : ℝ) ^ ((1 : ℝ) / 3 + ε)) ∧
        ((n : ℝ) ^ ((1 : ℝ) / 3 - ε) ≤ R n - innerRadius (Z n s) ∧
          R n - innerRadius (Z n s) ≤ (n : ℝ) ^ ((1 : ℝ) / 3 + ε)) := by
    intro ε hε
    let δ : ℝ := min (ε / 2) (1 / 6)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hδ_le_sixth : δ ≤ 1 / 6 := min_le_right _ _
    have h1 : ∀ᶠ n : ℕ in atTop, (2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3 + δ) ≤
        (n : ℝ) ^ ((1 : ℝ) / 3 + ε) :=
      eventually_mul_rpow_le (by linarith)
    have h2 : ∀ᶠ n : ℕ in atTop, (2 / c) * (n : ℝ) ^ ((1 : ℝ) / 3 + δ) ≤ (n : ℝ) ^ (1 : ℝ) :=
      eventually_mul_rpow_le (by linarith)
    have h3 : ∀ᶠ n : ℕ in atTop, (8 * Real.pi * c) * (n : ℝ) ^ ((4 : ℝ) / 3 + δ) ≤
        (n : ℝ) ^ ((4 : ℝ) / 3 + ε) :=
      eventually_mul_rpow_le (by linarith)
    have h4 : ∀ᶠ n : ℕ in atTop, (1 / κ) * (n : ℝ) ^ ((4 : ℝ) / 3 - ε) ≤
        (n : ℝ) ^ ((4 : ℝ) / 3 - δ) :=
      eventually_mul_rpow_le (by linarith)
    have h5 : ∀ᶠ n : ℕ in atTop, ((3 * Real.pi * c) / κ) * (n : ℝ) ^ ((4 : ℝ) / 3 - ε) ≤
        (n : ℝ) ^ ((4 : ℝ) / 3 - δ) :=
      eventually_mul_rpow_le (by linarith)
    filter_upwards [eventually_ge_atTop 2, h1, h2, h3, h4, h5] with n hn2 hb1 hb2 hb3 hb4 hb5 s hs hPs
    obtain ⟨hZ_sub, hZ_sup, h_out, h_in⟩ := hbridge δ hδ_pos n s hs hPs
    exact rpow_window_of_geom_sandwich hc hκ hn2 (hR n) hδ_pos hb1 hb2 hb3 hb4 hb5
      hZ_sub hZ_sup h_out h_in
  refine ⟨⟨(4 : ℝ) / 3, fun ε hε => ?_⟩, ⟨(1 : ℝ) / 3, fun ε hε => ?_⟩,
    ⟨(1 : ℝ) / 3, fun ε hε => ?_⟩⟩
  · exact tendsto_prob_mono (hP (min (ε / 2) (1 / 6)) (lt_min (half_pos hε) (by norm_num)))
      ((hmain ε hε).mono fun n hn s hs hPs => (hn s hs hPs).1)
  · exact tendsto_prob_mono (hP (min (ε / 2) (1 / 6)) (lt_min (half_pos hε) (by norm_num)))
      ((hmain ε hε).mono fun n hn s hs hPs => (hn s hs hPs).2.1)
  · exact tendsto_prob_mono (hP (min (ε / 2) (1 / 6)) (lt_min (half_pos hε) (by norm_num)))
      ((hmain ε hε).mono fun n hn s hs hPs => (hn s hs hPs).2.2)

/-! ### The two discrete combinatorial leaves and main reduction theorem -/

/-- Discrete KPZ edge-fluctuation profile for uniformly random domino tilings of the Aztec diamond
of order `n`: with probability tending to `1`, all non-frozen cells lie within `n^{1/3 + ε}` outside
the inscribed circle, all frozen cells lie within `n^{1/3 + ε}` inside it, and at least
`n^{4/3 - ε}` cells on each side lie at distance `≥ 1` across the circle. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n : ℕ =>
      let cellRad : Cell → ℝ := fun c => radius ((c.1 : ℝ) + 1 / 2, (c.2 : ℝ) + 1 / 2)
      (((aztecTilings n).filter fun T =>
        let nf := (T.filter fun d =>
          ¬ Frozen T (heading n) DominoAdj (DominoAtBoundary n) d).biUnion Domino.cells
        let fr := (T.filter fun d =>
          Frozen T (heading n) DominoAdj (DominoAtBoundary n) d).biUnion Domino.cells
        (∀ c ∈ nf, cellRad c ≤ aztecR n + (n : ℝ) ^ ((1 : ℝ) / 3 + ε)) ∧
        (∀ c ∈ fr, aztecR n - (n : ℝ) ^ ((1 : ℝ) / 3 + ε) ≤ cellRad c) ∧
        (n : ℝ) ^ ((4 : ℝ) / 3 - ε) ≤ ((nf.filter fun c => aztecR n + 1 ≤ cellRad c).card : ℝ) ∧
        (n : ℝ) ^ ((4 : ℝ) / 3 - ε) ≤ ((fr.filter fun c => cellRad c ≤ aztecR n - 1).card : ℝ)
      ).card : ℝ) / (aztecTilings n).card) atTop (𝓝 1)

/-- Discrete KPZ edge-fluctuation profile for uniformly random lozenge tilings of the regular
hexagon of order `n`: with probability tending to `1`, all non-frozen triangles lie within
`n^{1/3 + ε}` outside the inscribed circle, all frozen triangles lie within `n^{1/3 + ε}` inside
it, and at least `n^{4/3 - ε}` triangles on each side lie at distance `≥ 1` across the circle. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n : ℕ =>
      let triRad : Tri → ℝ := fun t => radius (if t.2.2 then
        ((t.1 : ℝ) + 1 / 3 + ((t.2.1 : ℝ) + 1 / 3) / 2, ((t.2.1 : ℝ) + 1 / 3) * Real.sqrt 3 / 2)
        else
        ((t.1 : ℝ) + 2 / 3 + ((t.2.1 : ℝ) + 2 / 3) / 2, ((t.2.1 : ℝ) + 2 / 3) * Real.sqrt 3 / 2))
      (((hexTilings n).filter fun T =>
        let nf := (T.filter fun d =>
          ¬ Frozen T (fun e : Lozenge => e.2.2) LozengeAdj (LozengeAtBoundary n) d).biUnion
            Lozenge.tris
        let fr := (T.filter fun d =>
          Frozen T (fun e : Lozenge => e.2.2) LozengeAdj (LozengeAtBoundary n) d).biUnion
            Lozenge.tris
        (∀ t ∈ nf, triRad t ≤ hexR n + (n : ℝ) ^ ((1 : ℝ) / 3 + ε)) ∧
        (∀ t ∈ fr, hexR n - (n : ℝ) ^ ((1 : ℝ) / 3 + ε) ≤ triRad t) ∧
        (n : ℝ) ^ ((4 : ℝ) / 3 - ε) ≤ ((nf.filter fun t => hexR n + 1 ≤ triRad t).card : ℝ) ∧
        (n : ℝ) ^ ((4 : ℝ) / 3 - ε) ≤ ((fr.filter fun t => triRad t ≤ hexR n - 1).card : ℝ)
      ).card : ℝ) / (hexTilings n).card) atTop (𝓝 1)

/-- Main reduction theorem for `mo-85790`: the discrete combinatorial KPZ edge-fluctuation profiles
`H1` (Aztec diamond) and `H2` (regular hexagon) imply all six typical-power-order claims of
`OMA.S_mo_85790.main` with exponents `4/3` for the symmetric difference area and `1/3` for the
maximal outward and inward radial fluctuations. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_85790.main := by
  intro h1 h2
  refine ⟨?_, ?_⟩
  · refine model_three_power_orders
      (P := fun δ n T =>
        (∀ c ∈ aztecNonFrozenCells n T, cellRadius c ≤ aztecR n + (n : ℝ) ^ ((1 : ℝ) / 3 + δ)) ∧
        (∀ c ∈ aztecFrozenCells n T, aztecR n - (n : ℝ) ^ ((1 : ℝ) / 3 + δ) ≤ cellRadius c) ∧
        (n : ℝ) ^ ((4 : ℝ) / 3 - δ) ≤
          (((aztecNonFrozenCells n T).filter fun c => aztecR n + 1 ≤ cellRadius c).card : ℝ) ∧
        (n : ℝ) ^ ((4 : ℝ) / 3 - δ) ≤
          (((aztecFrozenCells n T).filter fun c => cellRadius c ≤ aztecR n - 1).card : ℝ))
      (c := 1 / Real.sqrt 2) (κ := 1)
      (by positivity) one_pos (fun n => by unfold aztecR; ring)
      (fun δ hδ => by
        refine (h1 δ hδ).congr fun n => ?_
        congr 2)
      (fun δ _ n T hT hPT => ?_)
    have hpow_nn : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 3 + δ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    obtain ⟨hb1, hb2, hb3, hb4⟩ := aztec_bridge hT hpow_nn hPT.1 hPT.2.1
    exact ⟨hb1, hb2, by simpa using le_trans hPT.2.2.1 hb3,
      by simpa using le_trans hPT.2.2.2 hb4⟩
  · refine model_three_power_orders
      (P := fun δ n T =>
        (∀ t ∈ hexNonFrozenTris n T, triRadius t ≤ hexR n + (n : ℝ) ^ ((1 : ℝ) / 3 + δ)) ∧
        (∀ t ∈ hexFrozenTris n T, hexR n - (n : ℝ) ^ ((1 : ℝ) / 3 + δ) ≤ triRadius t) ∧
        (n : ℝ) ^ ((4 : ℝ) / 3 - δ) ≤
          (((hexNonFrozenTris n T).filter fun t => hexR n + 1 ≤ triRadius t).card : ℝ) ∧
        (n : ℝ) ^ ((4 : ℝ) / 3 - δ) ≤
          (((hexFrozenTris n T).filter fun t => triRadius t ≤ hexR n - 1).card : ℝ))
      (c := Real.sqrt 3 / 2) (κ := Real.sqrt 3 / 4)
      (by positivity) (by positivity) (fun n => by unfold hexR; ring)
      (fun δ hδ => by
        refine (h2 δ hδ).congr fun n => ?_
        congr 2)
      (fun δ _ n T hT hPT => ?_)
    have hpow_nn : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 3 + δ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    obtain ⟨hb1, hb2, hb3, hb4⟩ := hex_bridge hT hpow_nn hPT.1 hPT.2.1
    exact ⟨hb1, hb2,
      le_trans (mul_le_mul_of_nonneg_left hPT.2.2.1 (by positivity)) hb3,
      le_trans (mul_le_mul_of_nonneg_left hPT.2.2.2 (by positivity)) hb4⟩

end

end OMA.R_mo_85790_R1
