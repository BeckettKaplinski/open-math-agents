import OMAReductions.R_arxiv_2609_34958_c2_R1
import Mathlib

-- Credit: @Qwert-ly
-- Preserves upstream credits: @para1lel (reduction R1)
-- Reduction arxiv-2609.34958-c2.R1 of Another sharp criterion for Dirac zero modes
-- Credit: @para1lel
-- Source: Guofang Wang and Mingwei Zhang, *Another sharp criterion for Dirac zero modes*, https://arxiv.org/abs/2609.34958,
-- Formalization: AI-generated, corrected version.
-- Credit: the original statement names no author; corrected version by the Left to Solve team.

namespace TwoBubble

open MeasureTheory Filter Set OMA.S_arxiv_2609_34958_c2
open scoped ContDiff Pointwise Topology InnerProductSpace
noncomputable section

variable {n : ℕ}

private def T (x : Sphere n) : ℝ := x.val 0

private lemma coord (i : Fin (n + 1)) : Continuous (fun x : Sphere n => x.val i) := by
  fun_prop

private lemma cT : Continuous (T (n := n)) := coord 0

private lemma coordBound (x : Sphere n) (i : Fin (n + 1)) : |x.val i| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le x.val i).trans_eq (mem_sphere_zero_iff_norm.mp x.property)

private lemma finiteSurf (n : ℕ) : IsFiniteMeasure (surface n) := by
  unfold surface
  infer_instance

private lemma compactSphere (n : ℕ) : CompactSpace (Sphere n) :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space n) 1)

private lemma intC {f : Sphere n → ℝ} (hf : Continuous f) : Integrable f (surface n) := by
  let := finiteSurf n
  let := compactSphere n
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma param (F G : ℝ → Sphere n → ℝ)
    (hf : ∀ s, Continuous (F s))
    (hg : Continuous (fun z : ℝ × Sphere n => G z.1 z.2))
    (hd : ∀ s x, HasDerivAt (fun r => F r x) (G s x) s) (s : ℝ) :
    HasDerivAt (fun r => ∫ x, F r x ∂(surface n)) (∫ x, G s x ∂(surface n)) s := by
  let := finiteSurf n
  let := compactSphere n
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := s - 1) (b := s + 1)).prod
    (show IsCompact (univ : Set (Sphere n)) from isCompact_univ)).exists_bound_of_continuousOn hg.continuousOn
  have hgs : Continuous (G s) := hg.comp (Continuous.prodMk_right s)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (bound := fun _ => C)
    (Icc_mem_nhds (show s - 1 < s by linarith) (show s < s + 1 by linarith))
    (Eventually.of_forall fun r => (hf r).aestronglyMeasurable) (intC (hf s))
    hgs.aestronglyMeasurable
    (Eventually.of_forall fun x r hr => hC (r, x) ⟨hr, mem_univ _⟩)
    (integrable_const C) (Eventually.of_forall fun x r _ => hd r x)).2

-- Orthogonal changes of variables preserve the cones defining surface measure.
private lemma invariant (e : Space n ≃ₗᵢ[ℝ] Space n) (f : Space n → ℝ) :
    (∫ x : Sphere n, f (e x.val) ∂(surface n)) =
      ∫ x : Sphere n, f x.val ∂(surface n) := by
  let u : Sphere n ≃ₜ Sphere n :=
    { toFun := fun x => ⟨e x.val, mem_sphere_zero_iff_norm.mpr
        ((e.norm_map _).trans (mem_sphere_zero_iff_norm.mp x.property))⟩
      invFun := fun x => ⟨e.symm x.val, mem_sphere_zero_iff_norm.mpr
        ((e.symm.norm_map _).trans (mem_sphere_zero_iff_norm.mp x.property))⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun x => Subtype.ext (e.apply_symm_apply x.val)
      continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  have hu : MeasurePreserving u (surface n) (surface n) := by
    refine ⟨u.continuous.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply u.continuous.measurable hs]
    unfold surface
    rw [Measure.toSphere_apply' _ (u.continuous.measurable hs), Measure.toSphere_apply' _ hs]
    have hset : Ioo (0 : ℝ) 1 • (Subtype.val '' (u ⁻¹' s)) =
        e ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
      ext y
      constructor
      · rintro ⟨r, hr, v, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨r, hr, _, ⟨u x, hx, rfl⟩, (map_smul e r x.val).symm⟩
      · rintro ⟨r, hr, v, ⟨x, hx, rfl⟩, hy⟩
        refine ⟨r, hr, _, ⟨u.symm x, ?_, rfl⟩, ?_⟩
        · change u (u.symm x) ∈ s
          simpa using hx
        · change r • e.symm x.val = y
          dsimp only at hy
          rw [← map_smul, hy, e.symm_apply_apply]
    rw [hset, e.measurePreserving.measure_preimage_emb e.toHomeomorph.measurableEmbedding]
  exact hu.integral_comp u.measurableEmbedding (fun x => f x.val)

private def P (s t y : ℝ) := Real.cos s * t + Real.sin s * y
private def Q (s t y : ℝ) := Real.sin s * t - Real.cos s * y

-- Reflect in the line at angle s/2 in the coordinate plane.
private lemma reflect (i : Fin (n + 1)) (hi : i ≠ 0) (s : ℝ) :
    ∃ e : Space n ≃ₗᵢ[ℝ] Space n, ∀ x : Space n,
      e x 0 = P s (x 0) (x i) ∧ e x i = Q s (x 0) (x i) := by
  let a := Real.cos (s / 2)
  let b := Real.sin (s / 2)
  let v : Space n := EuclideanSpace.single 0 a + EuclideanSpace.single i b
  have hv : ∀ x : Space n, inner ℝ v x = a * x 0 + b * x i := by
    intro x
    simp [v, inner_add_left, EuclideanSpace.inner_single_left]
  have h0 : v 0 = a := by simp [v, Ne.symm hi]
  have hi' : v i = b := by simp [v, hi]
  have hn : ‖v‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, hv, h0, hi', ← sq, ← sq, add_comm]
    exact Real.sin_sq_add_cos_sq _
  have hc : Real.cos s = a ^ 2 - b ^ 2 := by
    simpa only [a, b, show 2 * (s / 2) = s by ring] using Real.cos_two_mul' (s / 2)
  have hs : Real.sin s = 2 * b * a := by
    simpa only [a, b, show 2 * (s / 2) = s by ring] using Real.sin_two_mul (s / 2)
  have hab : a ^ 2 + b ^ 2 = 1 := by
    rw [add_comm]
    exact Real.sin_sq_add_cos_sq _
  refine ⟨(Submodule.span ℝ ({v} : Set (Space n))).reflection, fun x => ?_⟩
  rw [Submodule.reflection_singleton_apply, hv, RCLike.ofReal_real_eq_id, id_eq,
    hn, div_one, two_smul]
  simp only [PiLp.sub_apply, PiLp.add_apply, P, Q, hc, hs, PiLp.smul_apply, smul_eq_mul, h0, hi']
  constructor
  · linear_combination (x 0) * hab
  · linear_combination (x i) * hab

private lemma plane (i : Fin (n + 1)) (hi : i ≠ 0)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    (∫ x : Sphere n, T x * f (T x) - (x.val i) ^ 2 * deriv f (T x) ∂(surface n)) = 0 := by
  let F := fun (s : ℝ) (x : Sphere n) =>
    Q s (T x) (x.val i) * f (P s (T x) (x.val i))
  let G := fun (s : ℝ) (x : Sphere n) =>
    P s (T x) (x.val i) * f (P s (T x) (x.val i)) -
      Q s (T x) (x.val i) ^ 2 * deriv f (P s (T x) (x.val i))
  have cf := hf.continuous
  have cg : Continuous (deriv f) := hf.continuous_deriv (by simp)
  have hd : ∀ s x, HasDerivAt (fun r => F r x) (G s x) s := by
    intro s x
    let t := T x
    let y := x.val i
    have hp : HasDerivAt (fun r => P r t y) (-Q s t y) s := by
      convert! ((Real.hasDerivAt_cos s).mul_const t).add
        ((Real.hasDerivAt_sin s).mul_const y) using 1
      unfold Q
      ring
    have hq : HasDerivAt (fun r => Q r t y) (P s t y) s := by
      convert! ((Real.hasDerivAt_sin s).mul_const t).sub
        ((Real.hasDerivAt_cos s).mul_const y) using 1
      unfold P
      ring
    have df := (hf.differentiable (by simp) (P s t y)).hasDerivAt
    convert! hq.mul (df.comp s hp) using 1
    change P s t y * f (P s t y) - Q s t y ^ 2 * deriv f (P s t y) =
      P s t y * f (P s t y) + Q s t y * (deriv f (P s t y) * -Q s t y)
    ring
  have h := param F G (by intro s; unfold F Q P T; fun_prop)
    (by unfold G Q P T; fun_prop) hd 0
  have hconst : (fun s => ∫ x, F s x ∂(surface n)) =
      fun _ : ℝ => ∫ x : Sphere n, x.val i * f (T x) ∂(surface n) := by
    funext s
    obtain ⟨e, he⟩ := reflect i hi s
    refine Eq.trans ?_ (invariant e (fun v => v i * f (v 0)))
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only [F, T]
    rw [(he x.val).1, (he x.val).2]
  rw [hconst] at h
  simpa [G, P, Q, neg_sq] using h.unique (hasDerivAt_const (0 : ℝ)
    (∫ x : Sphere n, x.val i * f (T x) ∂(surface n)))

-- The one-dimensional spherical integration by parts formula.
private lemma parts {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    (∫ x : Sphere n, (n : ℝ) * T x * f (T x) -
      (1 - T x ^ 2) * deriv f (T x) ∂(surface n)) = 0 := by
  let H := fun (i : Fin n) (x : Sphere n) =>
    T x * f (T x) - (x.val i.succ) ^ 2 * deriv f (T x)
  have hsum (x : Sphere n) : (∑ i : Fin n, (x.val i.succ) ^ 2) = 1 - T x ^ 2 := by
    have he := EuclideanSpace.real_norm_sq_eq x.val
    rw [mem_sphere_zero_iff_norm.mp x.property, Fin.sum_univ_succ] at he
    unfold T
    linarith
  have hH : ∀ i, Integrable (H i) (surface n) := by
    intro i
    have cf := hf.continuous
    have cg : Continuous (deriv f) := hf.continuous_deriv (by simp)
    apply intC
    unfold H T
    fun_prop
  have he (x : Sphere n) : (n : ℝ) * T x * f (T x) -
      (1 - T x ^ 2) * deriv f (T x) = ∑ i, H i x := by
    simp only [H, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, hsum, mul_assoc]
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => hH i)]
  exact Finset.sum_eq_zero fun i _ => plane i.succ (Fin.succ_ne_zero i) hf

private def D (s t : ℝ) := Real.cosh s - Real.sinh s * t

private lemma gap (s : ℝ) : |Real.sinh s| < Real.cosh s := by
  rw [abs_lt]
  constructor
  · have h := Real.exp_pos s
    rw [← Real.cosh_add_sinh] at h
    linarith
  · exact sub_pos.mp (by rw [Real.cosh_sub_sinh]; exact Real.exp_pos _)

private lemma posD (s : ℝ) {t : ℝ} (ht : |t| ≤ 1) : 0 < D s t := by
  apply sub_pos.mpr
  refine lt_of_le_of_lt (le_abs_self _) ?_
  rw [abs_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) ht) (gap s)

private lemma dp (s : ℝ) (x : Sphere n) : 0 < D s (T x) := posD s (coordBound x 0)

-- Extend a power smoothly, retaining its derivative even at the two poles.
private lemma extendPower (s p : ℝ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ∀ t : ℝ, |t| ≤ 1 →
      f t = D s t ^ p ∧ HasDerivAt f (-Real.sinh s * p * D s t ^ (p - 1)) t := by
  obtain ⟨R, hR, hlt⟩ : ∃ R : ℝ, 1 < R ∧ |Real.sinh s| * R < Real.cosh s := by
    have h : ∀ᶠ r : ℝ in 𝓝 1, |Real.sinh s| * r < Real.cosh s :=
      (show Continuous (fun r : ℝ => |Real.sinh s| * r) by fun_prop).continuousAt.eventually
        (gt_mem_nhds (by simpa using gap s))
    have h' : ∀ᶠ r : ℝ in 𝓝[>] 1, |Real.sinh s| * r < Real.cosh s :=
      h.filter_mono nhdsWithin_le_nhds
    exact ((show ∀ᶠ r : ℝ in 𝓝[>] 1, 1 < r from self_mem_nhdsWithin).and h').exists
  obtain ⟨r, hr, hrR⟩ := exists_between hR
  let b : ContDiffBump (0 : ℝ) := ⟨r, R, by linarith, hrR⟩
  let f := fun t : ℝ => D s (t * b t) ^ p
  have hn (t : ℝ) : D s (t * b t) ≠ 0 := by
    have hb : |t * b t| ≤ R := by
      rcases le_total |t| R with h | h
      · rw [abs_mul, abs_of_nonneg b.nonneg]
        exact (mul_le_of_le_one_right (abs_nonneg _) b.le_one).trans h
      · have hz : b t = 0 := b.zero_of_le_dist (by rw [dist_zero_right, Real.norm_eq_abs]; exact h)
        rw [hz, mul_zero, abs_zero]
        linarith
    apply ne_of_gt
    apply sub_pos.mpr
    refine lt_of_le_of_lt (le_abs_self _) ?_
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb (abs_nonneg _)) hlt
  refine ⟨f, ?_, ?_⟩
  · have hb : ContDiff ℝ ∞ (fun t => D s (t * b t)) := by
      have cb : ContDiff ℝ ∞ b := b.contDiff
      unfold D
      fun_prop
    exact hb.rpow_const_of_ne hn
  intro t ht
  have he : f =ᶠ[𝓝 t] fun u => D s u ^ p := by
    have hm : t ∈ Metric.ball (0 : ℝ) b.rIn := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      exact ht.trans_lt hr
    filter_upwards [b.eventuallyEq_one_of_mem_ball hm] with u hu
    change b u = 1 at hu
    simp only [f, hu, mul_one]
  have hd : HasDerivAt (D s) (-Real.sinh s) t := by
    have h := ((hasDerivAt_id' t).const_mul (Real.sinh s)).const_sub (Real.cosh s)
    rw [mul_one] at h
    exact h
  exact ⟨he.eq_of_nhds, (hd.rpow_const (p := p) (Or.inl (posD s ht).ne')).congr_of_eventuallyEq he⟩

private def area (n : ℕ) := ((surface n) univ).toReal

private lemma area_pos (n : ℕ) : 0 < area n := by
  let := finiteSurf n
  unfold area
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  rw [Ne, Measure.measure_univ_eq_zero]
  exact Measure.toSphere_ne_zero (volume : Measure (Space n))

private def W (n : ℕ) (s t : ℝ) := D s t ^ (-(n : ℝ))

private lemma cw (n : ℕ) (s : ℝ) : Continuous (fun x : Sphere n => W n s (T x)) := by
  unfold W
  exact (show Continuous (fun x : Sphere n => D s (T x)) by unfold D T; fun_prop).rpow_const
    (fun x => Or.inl (dp s x).ne')

-- The parameter derivative of the critical density is a spherical divergence.
private lemma mass_deriv (n : ℕ) (s : ℝ) :
    HasDerivAt (fun r => ∫ x : Sphere n, W n r (T x) ∂(surface n)) 0 s := by
  let G := fun (r : ℝ) (x : Sphere n) =>
    (Real.sinh r - Real.cosh r * T x) * (-(n : ℝ)) * D r (T x) ^ (-(n : ℝ) - 1)
  have cg : Continuous (fun z : ℝ × Sphere n => G z.1 z.2) := by
    have cd : Continuous (fun z : ℝ × Sphere n => D z.1 (T z.2)) := by
      unfold D T
      fun_prop
    have cp : Continuous (fun z : ℝ × Sphere n =>
        (Real.sinh z.1 - Real.cosh z.1 * T z.2) * (-(n : ℝ))) := by
      unfold T
      fun_prop
    exact cp.mul (cd.rpow_const (p := -(n : ℝ) - 1) (fun z => Or.inl (dp z.1 z.2).ne'))
  have hd (r : ℝ) (x : Sphere n) :
      HasDerivAt (fun u => W n u (T x)) (G r x) r :=
    ((Real.hasDerivAt_cosh r).sub ((Real.hasDerivAt_sinh r).mul_const (T x))).rpow_const
      (p := -(n : ℝ)) (Or.inl (dp r x).ne')
  have h := param (fun r x => W n r (T x)) G (cw n) cg hd s
  obtain ⟨f, hf, he⟩ := extendPower s (-(n : ℝ))
  have hz : (∫ x, G s x ∂(surface n)) = 0 := by
    refine Eq.trans ?_ (parts hf n)
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    obtain ⟨h1, h2⟩ := he (T x) (coordBound x 0)
    have hpow : D s (T x) ^ (-(n : ℝ)) =
        D s (T x) ^ (-(n : ℝ) - 1) * D s (T x) := by
      rw [← Real.rpow_add_one (dp s x).ne', sub_add_cancel]
    dsimp only [G]
    rw [h1, h2.deriv, hpow]
    unfold D
    ring
  rwa [hz] at h

private lemma mass (n : ℕ) (s : ℝ) :
    (∫ x : Sphere n, W n s (T x) ∂(surface n)) = area n := by
  have he := is_const_of_deriv_eq_zero
    (f := fun r => ∫ x : Sphere n, W n r (T x) ∂(surface n))
    (fun r => (mass_deriv n r).differentiableAt) (fun r => (mass_deriv n r).deriv) s 0
  simpa [W, D, area, Measure.real] using he

private def E (n : ℕ) (s t : ℝ) := Real.sinh s ^ 2 * (1 - t ^ 2) * W n s t
private def L (n : ℕ) (s t : ℝ) := D s t ^ 2 * W n s t
private def B (n : ℕ) (s t : ℝ) := Real.cosh s * D s t * W n s t

private lemma ce (n : ℕ) (s : ℝ) : Continuous (fun x : Sphere n => E n s (T x)) :=
  (show Continuous (fun x : Sphere n => Real.sinh s ^ 2 * (1 - T x ^ 2)) by
    unfold T; fun_prop).mul (cw n s)

private lemma cl (n : ℕ) (s : ℝ) : Continuous (fun x : Sphere n => L n s (T x)) :=
  (show Continuous (fun x : Sphere n => D s (T x) ^ 2) by
    unfold D T; fun_prop).mul (cw n s)

private lemma cb (n : ℕ) (s : ℝ) : Continuous (fun x : Sphere n => B n s (T x)) :=
  (show Continuous (fun x : Sphere n => Real.cosh s * D s (T x)) by
    unfold D T; fun_prop).mul (cw n s)

private lemma moments (n : ℕ) (s : ℝ) :
    ((n : ℝ) - 2) * (∫ x : Sphere n, B n s (T x) ∂(surface n)) +
      (∫ x : Sphere n, L n s (T x) ∂(surface n)) = ((n : ℝ) - 1) * area n ∧
    (∫ x : Sphere n, E n s (T x) ∂(surface n)) =
      2 * (∫ x : Sphere n, B n s (T x) ∂(surface n)) - area n -
        (∫ x : Sphere n, L n s (T x) ∂(surface n)) := by
  obtain ⟨f, hf, he⟩ := extendPower s (1 - (n : ℝ))
  have ib := intC (cb n s)
  have il := intC (cl n s)
  have iw := intC (cw n s)
  constructor
  · have hz : (∫ x : Sphere n, ((n : ℝ) - 2) * B n s (T x) + L n s (T x) -
        ((n : ℝ) - 1) * W n s (T x) ∂(surface n)) = 0 := by
      calc
        _ = ∫ x : Sphere n, -Real.sinh s * ((n : ℝ) * T x * f (T x) -
              (1 - T x ^ 2) * deriv f (T x)) ∂(surface n) := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          obtain ⟨h1, h2⟩ := he (T x) (coordBound x 0)
          have hp : D s (T x) ^ (1 - (n : ℝ)) = W n s (T x) * D s (T x) := by
            unfold W
            rw [show 1 - (n : ℝ) = -(n : ℝ) + 1 by ring, Real.rpow_add_one (dp s x).ne']
          dsimp only
          rw [h1, h2.deriv, hp, show 1 - (n : ℝ) - 1 = -(n : ℝ) by ring]
          unfold B L W
          generalize D s (T x) ^ (-(n : ℝ)) = w
          unfold D
          linear_combination ((n : ℝ) - 1) * w *
            Real.cosh_sq_sub_sinh_sq s
        _ = 0 := by rw [integral_const_mul, parts hf, mul_zero]
    have isum : Integrable (fun x : Sphere n =>
        ((n : ℝ) - 2) * B n s (T x) + L n s (T x)) (surface n) :=
      (ib.const_mul ((n : ℝ) - 2)).add il
    rw [integral_sub isum (iw.const_mul ((n : ℝ) - 1)),
      integral_add (ib.const_mul ((n : ℝ) - 2)) il,
      integral_const_mul, integral_const_mul, mass] at hz
    exact sub_eq_zero.mp hz
  · have heq (t : ℝ) : E n s t = 2 * B n s t - W n s t - L n s t := by
      unfold E B L D
      linear_combination (-W n s t) * Real.cosh_sq_sub_sinh_sq s
    simp_rw [heq]
    have idiff : Integrable (fun x : Sphere n =>
        2 * B n s (T x) - W n s (T x)) (surface n) := (ib.const_mul 2).sub iw
    rw [integral_sub idiff il, integral_sub (ib.const_mul 2) iw, integral_const_mul, mass]

private def a (n : ℕ) : ℝ := ((n : ℝ) - 2) / 2
private def A (n : ℕ) : ℝ := (n : ℝ) * ((n : ℝ) - 2) / 4

private lemma lnneg (n : ℕ) (s : ℝ) :
    0 ≤ ∫ x : Sphere n, L n s (T x) ∂(surface n) :=
  integral_nonneg fun x => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (dp s x).le _)

private lemma energy (hn : (3 : ℝ) ≤ n) (s : ℝ) :
    a n ^ 2 * (∫ x : Sphere n, E n s (T x) ∂(surface n)) ≤ A n * area n := by
  obtain ⟨h1, h2⟩ := moments n s
  have ha : 0 ≤ A n := by
    unfold A
    have : 0 < (n : ℝ) - 2 := by linarith
    positivity
  refine le_trans (le_of_eq ?_) (sub_le_self (A n * area n)
    (mul_nonneg ha (lnneg n s)))
  rw [h2]
  unfold a A
  linear_combination ((n : ℝ) - 2) / 2 * h1

-- If D is large, the square density is at most 1/D. Otherwise use the B moment.
private lemma low_point (hn : (3 : ℝ) ≤ n) {η s : ℝ} (hη : 0 < η)
    (hs : 1 + η⁻¹ ≤ η * Real.cosh s) (x : Sphere n) :
    L n s (T x) ≤ η + η * B n s (T x) := by
  have hd := dp s x
  have hw : 0 < W n s (T x) := Real.rpow_pos_of_pos hd _
  rcases le_total (D s (T x)) (1 + η⁻¹) with h | h
  · refine le_trans ?_ (le_add_of_nonneg_left hη.le)
    calc
      L n s (T x) = D s (T x) * (D s (T x) * W n s (T x)) := by unfold L; ring
      _ ≤ η * Real.cosh s * (D s (T x) * W n s (T x)) :=
        mul_le_mul_of_nonneg_right (h.trans hs) (mul_pos hd hw).le
      _ = η * B n s (T x) := by unfold B; ring
  · have hb : 0 ≤ B n s (T x) := (mul_pos (mul_pos (Real.cosh_pos _) hd) hw).le
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hη.le hb))
    calc
      L n s (T x) = D s (T x) ^ (2 - (n : ℝ)) := by
        unfold L W
        rw [show 2 - (n : ℝ) = 2 + -(n : ℝ) by ring, Real.rpow_add hd, Real.rpow_two]
      _ ≤ D s (T x) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le
        (by linarith [inv_pos.mpr hη]) (by linarith)
      _ ≤ η := by
        rw [Real.rpow_neg_one, inv_le_comm₀ hd hη]
        linarith

private lemma low (hn : (3 : ℝ) ≤ n) {η s : ℝ} (hη : 0 < η)
    (hs : 1 + η⁻¹ ≤ η * Real.cosh s) :
    (∫ x : Sphere n, L n s (T x) ∂(surface n)) ≤ 3 * η * area n := by
  let := finiteSurf n
  have hb : (∫ x : Sphere n, B n s (T x) ∂(surface n)) ≤ 2 * area n := by
    refine le_of_mul_le_mul_left ?_ (show 0 < (n : ℝ) - 2 by linarith)
    linarith only [(moments n s).1, lnneg n s,
      mul_nonneg (sub_nonneg.mpr hn) (area_pos n).le]
  have h := integral_mono (intC (cl n s))
    ((integrable_const η).add ((intC (cb n s)).const_mul η)) (low_point hn hη hs)
  rw [integral_add' (integrable_const η) ((intC (cb n s)).const_mul η),
    integral_const_mul, integral_const, smul_eq_mul, measureReal_def] at h
  unfold area at hb ⊢
  linarith only [h, mul_le_mul_of_nonneg_left hb hη.le]

private lemma expFacts (hn : (3 : ℝ) ≤ n) :
    1 ≤ exponent n ∧ -a n * exponent n = -(n : ℝ) ∧
    2 / (n : ℝ) + 2 / exponent n = 1 := by
  have h : 0 < (n : ℝ) - 2 := by linarith
  have hn' : 0 < (n : ℝ) := by linarith
  unfold exponent a
  refine ⟨(le_div_iff₀ h).mpr (by linarith), ?_, ?_⟩
  · field_simp
  · field_simp
    ring

private def U (n : ℕ) (s t : ℝ) := D s t ^ (-a n)
private def V (n : ℕ) (s t : ℝ) := -Real.sinh s * -a n * D s t ^ (-a n - 1)

private lemma squares (n : ℕ) (s t : ℝ) (ht : |t| ≤ 1) :
    U n s t ^ 2 = L n s t ∧ V n s t ^ 2 * (1 - t ^ 2) = a n ^ 2 * E n s t := by
  have hd := posD s ht
  constructor
  · unfold U L W
    rw [← Real.rpow_mul_natCast hd.le, show -a n * ((2 : ℕ) : ℝ) = 2 + -(n : ℝ) by
      unfold a; push_cast; ring, Real.rpow_add hd, Real.rpow_two]
  · unfold V E W
    rw [mul_pow, ← Real.rpow_mul_natCast hd.le,
      show (-a n - 1) * ((2 : ℕ) : ℝ) = -(n : ℝ) by unfold a; push_cast; ring]
    ring

private lemma paired (hn : (3 : ℝ) ≤ n) (s : ℝ) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t : ℝ, φ (-t) = φ t) ∧
      ∀ t : ℝ, |t| ≤ 1 →
        W n s t + W n (-s) t ≤ |φ t| ^ exponent n ∧
        φ t ^ 2 ≤ 2 * L n s t + 2 * L n (-s) t ∧
        deriv φ t ^ 2 * (1 - t ^ 2) ≤ a n ^ 2 * E n s t + a n ^ 2 * E n (-s) t := by
  obtain ⟨f, hf, he⟩ := extendPower s (-a n)
  refine ⟨fun t => f t + f (-t), hf.add (hf.comp (contDiff_id.neg)), ?_, ?_⟩
  · intro t
    dsimp only
    rw [neg_neg, add_comm]
  intro t ht
  have hD : D s (-t) = D (-s) t := by simp [D]
  obtain ⟨hf1, hd1⟩ := he t ht
  obtain ⟨hf2, hd2⟩ := he (-t) (by rwa [abs_neg])
  rw [hD] at hf2 hd2
  have hv : deriv (fun u => f u + f (-u)) t = V n s t + V n (-s) t := by
    have hh := (hd1.add (hd2.comp t (hasDerivAt_id' t).neg)).deriv
    refine hh.trans ?_
    unfold V
    rw [Real.sinh_neg]
    ring
  have hu (r : ℝ) : 0 < U n r t := Real.rpow_pos_of_pos (posD r ht) _
  have hw (r : ℝ) : U n r t ^ exponent n = W n r t := by
    unfold U W
    rw [← Real.rpow_mul (posD r ht).le, (expFacts hn).2.1]
  change W n s t + W n (-s) t ≤ |f t + f (-t)| ^ exponent n ∧
    (f t + f (-t)) ^ 2 ≤ _ ∧ deriv (fun u => f u + f (-u)) t ^ 2 * (1 - t ^ 2) ≤ _
  rw [hv, hf1, hf2]
  change W n s t + W n (-s) t ≤ |U n s t + U n (-s) t| ^ exponent n ∧
    (U n s t + U n (-s) t) ^ 2 ≤ _ ∧ _
  obtain ⟨hl, hg⟩ := squares n s t ht
  obtain ⟨hl', hg'⟩ := squares n (-s) t ht
  refine ⟨?_, ?_, ?_⟩
  · rw [← hw, ← hw, abs_of_pos (add_pos (hu _) (hu _))]
    exact Real.add_rpow_le_rpow_add (hu _).le (hu _).le (expFacts hn).1
  · rw [← hl, ← hl']
    linarith only [sq_nonneg (U n s t - U n (-s) t)]
  · rw [← hg, ← hg', ← add_mul]
    have ht' : 0 ≤ 1 - t ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg t) ht 2
      rw [sq_abs, one_pow] at h
      exact sub_nonneg.mpr h
    refine mul_le_mul_of_nonneg_right ?_ ht'
    have hcross : V n s t * V n (-s) t ≤ 0 := by
      have h := mul_nonneg (sq_nonneg (-Real.sinh s * -a n))
        (mul_nonneg (Real.rpow_pos_of_pos (posD s ht) (-a n - 1)).le
          (Real.rpow_pos_of_pos (posD (-s) ht) (-a n - 1)).le)
      unfold V
      rw [Real.sinh_neg]
      linarith only [h]
    linarith only [hcross]

private def scale (n : ℕ) : ℝ := (2 : ℝ) ^ (2 / (n : ℝ))
private def leading (n : ℕ) : ℝ :=
  area n ^ (2 / (n : ℝ)) * (2 * area n) ^ (2 / exponent n)

private lemma normalize (hn : (3 : ℝ) ≤ n) : scale n * leading n = 2 * area n := by
  have hm := area_pos n
  unfold scale leading
  rw [← mul_assoc, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hm.le,
    ← Real.rpow_add (show 0 < 2 * area n by positivity), (expFacts hn).2.2, Real.rpow_one]

private lemma estimates (hn : (3 : ℝ) ≤ n) {η s : ℝ} (hη : 0 < η)
    (hs : 1 + η⁻¹ ≤ η * Real.cosh s) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t : ℝ, φ (-t) = φ t) ∧
      leading n - 12 * η * area n ≤ defect (fun x : Sphere n => φ (T x)) ∧
      (∫ x : Sphere n, deriv φ (T x) ^ 2 * (1 - T x ^ 2) ∂(surface n)) ≤
        2 * A n * area n := by
  obtain ⟨φ, hf, hev, hp⟩ := paired hn s
  have cf := hf.continuous
  have cd : Continuous (deriv φ) := hf.continuous_deriv (by simp)
  have h1 : 0 < exponent n := lt_of_lt_of_le zero_lt_one (expFacts hn).1
  have hm := area_pos n
  refine ⟨φ, hf, hev, ?_, ?_⟩
  · have hi : Integrable (fun x : Sphere n => |φ (T x)| ^ exponent n) (surface n) :=
      intC ((cf.comp cT).abs.rpow_const (fun _ => Or.inr h1.le))
    have hcrit := integral_mono ((intC (cw n s)).add (intC (cw n (-s)))) hi
      (fun x => (hp (T x) (coordBound x 0)).1)
    rw [integral_add' (intC (cw n s)) (intC (cw n (-s))), mass, mass, ← two_mul] at hcrit
    have hsq : Integrable (fun x : Sphere n => φ (T x) ^ 2) (surface n) :=
      intC ((cf.comp cT).pow 2)
    have hl := integral_mono hsq
      (((intC (cl n s)).const_mul 2).add ((intC (cl n (-s))).const_mul 2))
      (fun x => (hp (T x) (coordBound x 0)).2.1)
    rw [integral_add' ((intC (cl n s)).const_mul 2) ((intC (cl n (-s))).const_mul 2),
      integral_const_mul, integral_const_mul] at hl
    have hs' : 1 + η⁻¹ ≤ η * Real.cosh (-s) := by rwa [Real.cosh_neg]
    unfold defect leading
    apply sub_le_sub
    · exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hcrit (by positivity))
        (Real.rpow_nonneg hm.le _)
    · linarith only [hl, low hn hη hs, low hn hη hs']
  · have hi : Integrable (fun x : Sphere n => deriv φ (T x) ^ 2 * (1 - T x ^ 2))
        (surface n) := intC (((cd.comp cT).pow 2).mul (continuous_const.sub (cT.pow 2)))
    have hg := integral_mono hi
      (((intC (ce n s)).const_mul (a n ^ 2)).add ((intC (ce n (-s))).const_mul (a n ^ 2)))
      (fun x => (hp (T x) (coordBound x 0)).2.2)
    rw [integral_add' ((intC (ce n s)).const_mul (a n ^ 2))
      ((intC (ce n (-s))).const_mul (a n ^ 2)), integral_const_mul, integral_const_mul] at hg
    linarith only [hg, energy hn s, energy hn (-s)]

private theorem upper : OMA.R_arxiv_2609_34958_c2_R1.H2 := by
  intro n hn ε hε
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hnr : 0 < (n : ℝ) := by linarith
  have hn0 : 0 < (n : ℝ) - 2 := by linarith
  have ha : 0 < A n := by unfold A; positivity
  have hm := area_pos n
  have hq : 0 < scale n := by unfold scale; positivity
  have hl : 0 < leading n := by unfold leading; positivity
  let K := A n * scale n + ε
  have hk : 0 < K := by unfold K; positivity
  let η := ε * leading n / (24 * K * area n)
  have hη : 0 < η := by unfold η; positivity
  let s := Real.log (2 * ((1 + η⁻¹) / η))
  have hs : 1 + η⁻¹ ≤ η * Real.cosh s := by
    rw [← div_le_iff₀' hη, Real.cosh_eq]
    have h : Real.exp s = 2 * ((1 + η⁻¹) / η) := Real.exp_log (by positivity)
    linarith [Real.exp_pos (-s)]
  obtain ⟨φ, hf, hev, hd, hg⟩ := estimates hn' hη hs
  have hsmall : 24 * K * area n * η = ε * leading n :=
    mul_div_cancel₀ _ (by positivity : 24 * K * area n ≠ 0)
  have hstrict : 2 * A n * area n < K * (leading n - 12 * η * area n) := by
    have he : K * leading n = A n * (2 * area n) + ε * leading n := by
      unfold K
      rw [add_mul, mul_assoc, normalize hn']
    linarith only [he, hsmall, mul_pos hε hl]
  have hu := hstrict.trans_le (mul_le_mul_of_nonneg_left hd hk.le)
  refine ⟨φ, hf, hev, ?_, hg.trans_lt hu⟩
  exact pos_of_mul_pos_right (lt_trans (by positivity) hu) hk.le

end
end TwoBubble

theorem OMA.solution : OMA.R_arxiv_2609_34958_c2_R1.H2 := by
  exact TwoBubble.upper
