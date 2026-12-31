import OMAStatements.S_mo_257283_c2

open OMA.S_mo_257283_c2

section ConvexPrograms

variable {X : Type} [AddCommGroup X] [Module ℝ X] {S : Set X} {f : X → ℝ}

private lemma convex_minimizers (hf : ConvexOn ℝ S f) :
    Convex ℝ (minimizers S f) := by
  intro x hx y hy a d ha hd had
  refine ⟨hf.1 hx.1 hy.1 ha hd had, fun z hz => ?_⟩
  have hxz : x ∈ {w ∈ S | f w ≤ f z} := ⟨hx.1, hx.2 z hz⟩
  have hyz : y ∈ {w ∈ S | f w ≤ f z} := ⟨hy.1, hy.2 z hz⟩
  exact (hf.convex_le (f z) hxz hyz ha hd had).2

private lemma identity_reformulation (hf : ConvexOn ℝ S f) :
    HasConvexReformulation S f := by
  refine ⟨X, inferInstance, inferInstance, S, f, AffineMap.id ℝ X, hf, ?_, ?_, fun _ _ => rfl⟩
  · exact Set.image_id S
  · exact Set.image_id _

private lemma convex_of_reformulation (h : HasConvexReformulation S f) :
    Convex ℝ (minimizers S f) := by
  obtain ⟨Y, instG, instM, D, g, P, hg, _, hsol, _⟩ := h
  rw [← hsol]
  exact (convex_minimizers hg).affine_image P

end ConvexPrograms

section MatrixProblem

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)

private lemma inputBall_eq (n : ℕ) (b : ℝ) :
    inputBall n b = Metric.closedBall 0 b := by
  ext x
  simp [inputBall, Metric.mem_closedBall]

private lemma has_minimizer {b : ℝ} (c : ℝ) (hb : 0 ≤ b) :
    (minimizers (inputBall n b) (objective A c)).Nonempty := by
  have hc : Continuous (objective A c) := by
    unfold objective outputNorm
    fun_prop
  rw [inputBall_eq]
  obtain ⟨x, hx, hmin⟩ := (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin n)) b).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hb⟩ hc.continuousOn
  exact ⟨x, hx, isMinOn_iff.mp hmin⟩

private lemma outputNorm_smul (x : EuclideanSpace ℂ (Fin n)) {r : ℝ} (hr : 0 ≤ r) :
    outputNorm A (r • x) = r * outputNorm A x := by
  simp only [outputNorm, WithLp.ofLp_smul, Matrix.mulVec_smul, Pi.smul_apply,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, Finset.mul_sum]

private lemma outputNorm_add_le (x y : EuclideanSpace ℂ (Fin n)) :
    outputNorm A (x + y) ≤ outputNorm A x + outputNorm A y := by
  simp only [outputNorm, WithLp.ofLp_add, Matrix.mulVec_add, Pi.add_apply,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => norm_add_le _ _

private lemma convex_cases {b c : ℝ} (h : c ≤ 0 ∨ b ≤ 0 ∨ A = 0) :
    ConvexOn ℝ (inputBall n b) (objective A c) := by
  have hball : Convex ℝ (inputBall n b) := by
    rw [inputBall_eq]
    exact convex_closedBall _ _
  rcases h with hc | hb | hA
  · have hout : ConvexOn ℝ (inputBall n b) (outputNorm A) := by
      refine ⟨hball, ?_⟩
      intro x _ y _ a d ha hd _
      apply (outputNorm_add_le A (a • x) (d • y)).trans
      rw [outputNorm_smul A x ha, outputNorm_smul A y hd, smul_eq_mul, smul_eq_mul]
    apply (hout.sub (concaveOn_const c hball)).congr
    intro x _
    have hn : 0 ≤ outputNorm A x := Finset.sum_nonneg fun _ _ => norm_nonneg _
    exact (abs_of_nonneg (sub_nonneg.mpr (hc.trans hn))).symm
  · apply (convexOn_const (objective A c 0) hball).congr
    intro x hx
    have hx0 : x = 0 := norm_le_zero_iff.mp (le_trans (show ‖x‖ ≤ b from hx) hb)
    rw [hx0]
  · subst A
    apply (convexOn_const |(0 : ℝ) - c| hball).congr
    intro x _
    simp [objective, outputNorm]

/-- 取非零列对应的单位向量，在该射线上同时控制输入的二范数和输出的一范数。 -/
private lemma improves_zero {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (hA : A ≠ 0) :
    ∃ x ∈ inputBall n b, objective A c x < objective A c 0 := by
  have hentry : ∃ i j, A i j ≠ 0 := by
    by_contra! h
    exact hA (Matrix.ext fun i j => h i j)
  obtain ⟨i, j, hij⟩ := hentry
  let e : EuclideanSpace ℂ (Fin n) := PiLp.single 2 j (1 : ℂ)
  have he : ‖e‖ = 1 := by simp [e]
  have hp : 0 < outputNorm A e := by
    unfold outputNorm
    rw [show WithLp.ofLp e = Pi.single j (1 : ℂ) from rfl, Matrix.mulVec_single_one]
    exact Finset.sum_pos' (fun _ _ => norm_nonneg _)
      ⟨i, Finset.mem_univ i, norm_pos_iff.mpr hij⟩
  let r := min b (c / outputNorm A e)
  have hr : 0 < r := lt_min hb (div_pos hc hp)
  have hrc : r * outputNorm A e ≤ c := (le_div_iff₀ hp).mp (min_le_right _ _)
  refine ⟨r • e, ?_, ?_⟩
  · change ‖r • e‖ ≤ b
    rw [norm_smul, he, Real.norm_eq_abs, abs_of_pos hr, mul_one]
    exact min_le_left _ _
  · have hzero : objective A c 0 = c := by
      simp [objective, outputNorm, abs_of_pos hc]
    rw [hzero, objective, outputNorm_smul A e hr.le, abs_of_nonpos (sub_nonpos.mpr hrc)]
    linarith only [mul_pos hr hp]

private lemma necessary_cases {b c : ℝ}
    (h : Convex ℝ (minimizers (inputBall n b) (objective A c))) :
    c ≤ 0 ∨ b ≤ 0 ∨ A = 0 := by
  by_contra! hbad
  obtain ⟨hc, hb, hA⟩ := hbad
  obtain ⟨x, hx⟩ := has_minimizer A c hb.le
  have hneg : -x ∈ minimizers (inputBall n b) (objective A c) := by
    refine ⟨?_, fun y hy => ?_⟩
    · change ‖-x‖ ≤ b
      rw [norm_neg]
      exact hx.1
    · have heven : objective A c (-x) = objective A c x := by
        simp [objective, outputNorm, Matrix.mulVec_neg]
      rw [heven]
      exact hx.2 y hy
  have hzero := h.midpoint_mem hx hneg
  rw [midpoint_self_neg] at hzero
  obtain ⟨y, hy, hlt⟩ := improves_zero A hb hc hA
  exact hlt.not_ge (hzero.2 y hy)

end MatrixProblem

theorem OMA.solution : type_of% @OMA.S_mo_257283_c2.main := by
  intro m n A b c
  have hconv : c ≤ 0 ∨ b ≤ 0 ∨ A = 0 → ConvexOn ℝ (inputBall n b) (objective A c) :=
    convex_cases A
  have hmin : Convex ℝ (minimizers (inputBall n b) (objective A c)) → c ≤ 0 ∨ b ≤ 0 ∨ A = 0 :=
    necessary_cases A
  exact ⟨has_minimizer A c,
    ⟨fun h => hmin (convex_minimizers h), hconv⟩,
    ⟨fun h => hmin (convex_of_reformulation h), fun h => identity_reformulation (hconv h)⟩,
    ⟨hmin, fun h => convex_minimizers (hconv h)⟩⟩
