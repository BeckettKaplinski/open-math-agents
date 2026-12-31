import OMAStatements.S_mo_46692_c2

open scoped ContDiff Topology
open Metric Filter Set OMA.S_mo_46692_c2

noncomputable section
namespace SphereHessian

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {q : V}

lemma smoothL (h : SmoothNorm V) (hq : q ≠ 0) : ContDiffAt ℝ ∞ L q :=
  ((h q hq).pow 2).div_const 2

lemma smoothP (h : SmoothNorm V) (hq : q ≠ 0) : ContDiffAt ℝ ∞ legendre q :=
  (smoothL h hq).fderiv_right (by simp)

lemma smoothG (h : SmoothNorm V) (hq : q ≠ 0) : ContDiffAt ℝ ∞ g q :=
  (smoothP h hq).fderiv_right (by simp)

lemma dL (h : SmoothNorm V) (hq : q ≠ 0) : HasFDerivAt L (legendre q) q :=
  ((smoothL h hq).differentiableAt (by simp)).hasFDerivAt

lemma dP (h : SmoothNorm V) (hq : q ≠ 0) : HasFDerivAt legendre (g q) q :=
  ((smoothP h hq).differentiableAt (by simp)).hasFDerivAt

lemma dG (h : SmoothNorm V) (hq : q ≠ 0) : HasFDerivAt g (fderiv ℝ g q) q :=
  ((smoothG h hq).differentiableAt (by simp)).hasFDerivAt

lemma symmG (h : SmoothNorm V) (hq : q ≠ 0) (u v : V) : g q u v = g q v u :=
  ((smoothL h hq).isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top)).eq u v

omit [NormedSpace ℝ V] in
lemma sphere_ne (hq : q ∈ sphere (0 : V) 1) : q ≠ 0 :=
  norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hq).trans_ne one_ne_zero)

/- 沿射线求导，再对 Euler 恒等式求导。 -/
lemma euler (h : SmoothNorm V) (hq : q ≠ 0) : legendre q q = 2 * L q := by
  have hr : HasDerivAt (fun s : ℝ => s • q) q 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).smul_const q
  have hd := (dL h hq).comp_hasDerivAt_of_eq 1 hr (one_smul ℝ q).symm
  have he : HasDerivAt (fun s : ℝ => s ^ 2 * L q) (legendre q q) 1 := by
    apply hd.congr_of_eventuallyEq
    filter_upwards with s
    simp only [Function.comp_apply, L, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  simpa using he.unique (((hasDerivAt_id' (1 : ℝ)).pow 2).mul_const (L q))

lemma radial (h : SmoothNorm V) (hq : q ≠ 0) (v : V) : g q v q = legendre q v := by
  have hd := (dP h hq).clm_apply (hasFDerivAt_id (𝕜 := ℝ) q)
  have he : (fun x : V => legendre x x) =ᶠ[𝓝 q] (2 : ℝ) • (L : V → ℝ) := by
    filter_upwards [isOpen_ne.mem_nhds hq] with x hx
    exact euler h hx
  have hm := congrArg (fun f : V →L[ℝ] ℝ => f v)
    ((hd.congr_of_eventuallyEq he.symm).unique ((dL h hq).const_smul (2 : ℝ)))
  simp at hm
  linarith

lemma unitP (h : SmoothNorm V) (hq : q ∈ sphere (0 : V) 1) :
    legendre q q = 1 := by
  rw [euler h (sphere_ne hq), L, mem_sphere_zero_iff_norm.mp hq]
  norm_num

lemma lineD (x v : V) (t : ℝ) :
    HasDerivAt (fun s : ℝ => x + s • v) v t := by
  simpa using ((hasDerivAt_id' t).smul_const v).const_add x

/- 沿任意直线限制 L，在避开原点处其导数单调。 -/
lemma nonnegG (h : SmoothNorm V) (hq : q ≠ 0) (v : V) : 0 ≤ g q v v := by
  let c : ℝ → V := fun t => q + t • v
  let S := {t : ℝ | c t ≠ 0}
  have c0 : c 0 = q := by simp [c]
  have hS : S ∈ 𝓝 (0 : ℝ) :=
    (lineD q v 0).continuousAt.eventually_ne (c0.trans_ne hq)
  have conv : ConvexOn ℝ (univ : Set V) L := by
    have hc := (convexOn_univ_norm (E := V)).pow (fun x _ => norm_nonneg x) 2
    unfold L
    simpa only [Pi.pow_apply, smul_eq_mul, div_eq_inv_mul] using
      hc.smul (show (0 : ℝ) ≤ 2⁻¹ by norm_num)
  have cv : ConvexOn ℝ univ (L ∘ c) := by
    let A : ℝ →ᵃ[ℝ] V := ⟨c, LinearMap.toSpanSingleton ℝ V v, by
      intro x y
      simp [c, add_smul]
      abel⟩
    exact conv.comp_affineMap A
  have D : ∀ t ∈ S, HasDerivAt (L ∘ c) (legendre (c t) v) t :=
    fun t ht => (dL h (q := c t) ht).comp_hasDerivAt t (lineD q v t)
  have hm : MonotoneOn (fun t => legendre (c t) v) S := by
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl | hlt
    · exact le_rfl
    dsimp only
    rw [← (D x hx).deriv, ← (D y hy).deriv]
    exact (cv.deriv_le_slope trivial trivial hlt (D x hx).differentiableAt).trans
      (cv.slope_le_deriv trivial trivial hlt (D y hy).differentiableAt)
  have hd := ((dP h hq).comp_hasDerivAt_of_eq 0 (lineD q v 0) c0.symm).clm_apply
    (hasDerivAt_const 0 v)
  have hn := hm.derivWithin_nonneg (x := 0)
  rw [derivWithin_of_mem_nhds hS] at hn
  simp only [Function.comp_apply, map_zero, add_zero] at hd
  unfold c at hn
  rw [hd.deriv] at hn
  simpa using hn

lemma positive_iff (h : SmoothNorm V) (hq : q ≠ 0) :
    (∀ v ∈ tangent q, v ≠ 0 → 0 < g q v v) ↔ Function.Injective (g q) := by
  constructor
  · intro hp u v huv
    have hz : g q (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have ht : u - v ∈ tangent q := by
      change legendre q (u - v) = 0
      rw [← radial h hq, hz]; rfl
    by_contra hne
    have := hp _ ht (sub_ne_zero.mpr hne)
    simp [hz] at this
  · intro hi v _ hv
    apply (nonnegG h hq v).lt_of_ne
    intro he
    apply hv
    apply hi
    rw [map_zero]
    apply ContinuousLinearMap.ext
    intro w
    have hmin : IsLocalMin (fun t : ℝ => g q (v + t • w) (v + t • w)) 0 := by
      filter_upwards with t
      simp only [zero_smul, add_zero, ← he]
      exact nonnegG h hq _
    have hd := ((g q).hasFDerivAt.comp_hasDerivAt 0 (lineD v w 0)).clm_apply (lineD v w 0)
    have hh := hmin.hasDerivAt_eq_zero hd
    simp [symmG h hq w v] at hh
    change g q v w = 0
    linarith

/- 二维 ℓ⁴ 的范数、严格凸性和光滑性。 -/
lemma fourth (x : FourPlane) : ‖x‖ ^ 4 = x 0 ^ 4 + x 1 ^ 4 := by
  rw [PiLp.norm_eq_of_nat 4 (by norm_num) x, one_div,
    Real.rpow_inv_natCast_pow (by positivity) (by decide)]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, (show Even 4 by decide).pow_abs]

lemma strictFour : StrictConvexSpace ℝ FourPlane := by
  apply StrictConvexSpace.of_norm_add_ne_two
  intro x y hx hy hxy hz
  have h₁ := fourth x
  have h₂ := fourth y
  have h₃ := fourth (x + y)
  rw [hx] at h₁
  rw [hy] at h₂
  rw [hz, PiLp.add_apply, PiLp.add_apply] at h₃
  have ha (a b : ℝ) : (a + b) ^ 4 + (a - b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
    nlinarith only [sq_nonneg ((a + b) * (a - b))]
  have he : (x 0 - y 0) ^ 4 + (x 1 - y 1) ^ 4 ≤ 0 := by
    linarith only [h₁, h₂, h₃, ha (x 0) (y 0), ha (x 1) (y 1)]
  apply hxy
  apply PiLp.ext
  intro i
  fin_cases i
  · change x 0 = y 0
    apply sub_eq_zero.mp
    apply eq_zero_of_pow_eq_zero (n := 4)
    exact le_antisymm (by linarith only [he, show 0 ≤ (x 1 - y 1) ^ 4 by positivity])
      (by positivity)
  · change x 1 = y 1
    apply sub_eq_zero.mp
    apply eq_zero_of_pow_eq_zero (n := 4)
    exact le_antisymm (by linarith only [he, show 0 ≤ (x 0 - y 0) ^ 4 by positivity])
      (by positivity)

lemma smoothFour : SmoothNorm FourPlane := by
  intro q hq
  have hc (i : Fin 2) : ContDiffAt ℝ ∞ (fun x : FourPlane => x i) q :=
    (PiLp.proj 4 (𝕜 := ℝ) (fun _ : Fin 2 => ℝ) i).contDiff.contDiffAt
  have hd : ContDiffAt ℝ ∞ (fun x : FourPlane => ‖x‖ ^ 4) q := by
    simp_rw [fourth]
    exact ((hc 0).pow 4).add ((hc 1).pow 4)
  have hp : 0 < ‖q‖ ^ 4 := pow_pos (norm_pos_iff.mpr hq) _
  have hs := (hd.sqrt hp.ne').sqrt (Real.sqrt_pos.2 hp).ne'
  have he (x : FourPlane) : √(√(‖x‖ ^ 4)) = ‖x‖ := by
    rw [show ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _),
      Real.sqrt_sq (norm_nonneg _)]
  simpa only [he] using hs

/- 在坐标轴处取横向切向量。对 4 L(1,t)² = 1 + t⁴ 求两次导数。 -/
lemma degenerate :
    ∃ q ∈ sphere (0 : FourPlane) 1, ∃ v ∈ tangent q, v ≠ 0 ∧ g q v v = 0 := by
  let x : FourPlane := WithLp.toLp 4 ![1, 0]
  let v : FourPlane := WithLp.toLp 4 ![0, 1]
  let c (t : ℝ) := x + t • v
  have c0 : c 0 = x := by simp [c]
  have cn (t : ℝ) : c t ≠ 0 := by
    intro he
    have := congrArg (fun y : FourPlane => y 0) he
    norm_num [c, x, v] at this
  have hn : ‖x‖ = 1 := by
    rw [PiLp.norm_eq_of_nat 4 (by norm_num) x]
    norm_num [Fin.sum_univ_two, x]
  have hl : L x = 1 / 2 := by rw [L, hn]; norm_num
  have hc (t : ℝ) : 4 * (L (c t)) ^ 2 = 1 + t ^ 4 := by
    calc
      _ = ‖c t‖ ^ 4 := by unfold L; ring
      _ = _ := by rw [fourth]; norm_num [c, x, v]
  have hd (t : ℝ) : HasDerivAt (L ∘ c) (legendre (c t) v) t :=
    (dL smoothFour (cn t)).comp_hasDerivAt t (lineD x v t)
  have hp (t : ℝ) : 8 * L (c t) * legendre (c t) v = 4 * t ^ 3 := by
    have he : HasDerivAt (fun s : ℝ => 1 + s ^ 4)
        (4 * (↑(2 : ℕ) * (L ∘ c) t ^ (2 - 1 : ℕ) * legendre (c t) v)) t := by
      apply (((hd t).pow 2).const_mul 4).congr_of_eventuallyEq
      filter_upwards with s using (hc s).symm
    have hh := he.unique ((hasDerivAt_pow 4 t).const_add 1)
    norm_num [Function.comp_apply] at hh
    linarith
  have ht : legendre x v = 0 := by
    have h0 := hp 0
    rw [c0, hl] at h0
    linarith
  refine ⟨x, mem_sphere_zero_iff_norm.mpr hn, v, ht, ?_, ?_⟩
  · intro he
    have := congrArg (fun y : FourPlane => y 1) he
    norm_num [v] at this
  · have dp : HasDerivAt (fun t => legendre (c t) v) (g (c 0) v v) 0 := by
      have hd' := ((dP smoothFour (cn 0)).comp_hasDerivAt 0 (lineD x v 0)).clm_apply
        (hasDerivAt_const 0 v)
      simpa only [Function.comp_apply, map_zero, add_zero, c] using hd'
    have hzero : HasDerivAt (fun t => 8 * L (c t) * legendre (c t) v) 0 0 := by
      have hd' : HasDerivAt (fun t : ℝ => 4 * t ^ 3) 0 0 := by
        simpa using (hasDerivAt_pow 3 (0 : ℝ)).const_mul 4
      exact hd'.congr_of_eventuallyEq (Eventually.of_forall hp)
    have hh := hzero.unique (((hd 0).const_mul 8).mul dp)
    simp only [Function.comp_apply, c0, ht, hl] at hh
    linarith

/- 动能的两个偏微分。位置微分的计算用到三阶导数的对称性。 -/
lemma halfD {f : V → ℝ} {f' : V →L[ℝ] ℝ} (hd : HasFDerivAt f f' q) (u : V) :
    fderiv ℝ (fun x => f x / 2) q u = f' u / 2 := by
  rw [show (fun x => f x / 2) = (2 : ℝ)⁻¹ • f by
        funext x; simp [div_eq_inv_mul], (hd.const_smul (2 : ℝ)⁻¹).fderiv]
  simp [div_eq_inv_mul]

lemma momentum (h : SmoothNorm V) (hq : q ≠ 0) (v : V) :
    fderiv ℝ (kinetic q) v = g q v := by
  apply ContinuousLinearMap.ext
  intro u
  have hd : HasFDerivAt (fun w => g q w w) _ v :=
    (g q).hasFDerivAt.clm_apply (hasFDerivAt_id (𝕜 := ℝ) v)
  exact (halfD hd u).trans (by simp [symmG h hq u v])

lemma position (h : SmoothNorm V) (hq : q ≠ 0) (v u : V) :
    fderiv ℝ (fun x => kinetic x v) q u = fderiv ℝ g q v v u / 2 := by
  have hd (a b : V) := ((dG h hq).clm_apply (hasFDerivAt_const a q)).clm_apply
    (hasFDerivAt_const b q)
  have he : (fun x => g x u v) =ᶠ[𝓝 q] fun x => g x v u := by
    filter_upwards [isOpen_ne.mem_nhds hq] with x hx using symmG h hx u v
  have hlast := congrArg (fun f : V →L[ℝ] ℝ => f v)
    (((hd u v).congr_of_eventuallyEq he.symm).unique (hd v u))
  simp at hlast
  have hfirst : fderiv ℝ g q u v = fderiv ℝ g q v u :=
    ((smoothP h hq).isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top)).eq u v
  exact (halfD (hd v v) u).trans (by simp [hfirst, hlast])

variable {I : Set ℝ} {γ : ℝ → V} {t : ℝ}

lemma velocity (ho : IsOpen I) (hc : ContDiffOn ℝ 2 γ I) (ht : t ∈ I) :
    HasDerivAt γ (deriv γ t) t :=
  ((hc.contDiffAt (ho.mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt

lemma acceleration (ho : IsOpen I) (hc : ContDiffOn ℝ 2 γ I) (ht : t ∈ I) :
    HasDerivAt (deriv γ) (deriv (deriv γ) t) t :=
  (((hc.contDiffAt (ho.mem_nhds ht)).derivWithin (m := 1) (by norm_num)).differentiableAt
    one_ne_zero).hasDerivAt

variable (h : SmoothNorm V) (ho : IsOpen I) (hc : ContDiffOn ℝ 2 γ I)
  (hs : MapsTo γ I (sphere 0 1))

include h ho hc hs

lemma tangency (ht : t ∈ I) : legendre (γ t) (deriv γ t) = 0 := by
  have hd := (dL h (sphere_ne (hs ht))).comp_hasDerivAt t (velocity ho hc ht)
  have he : (fun _ : ℝ => (1 : ℝ) / 2) =ᶠ[𝓝 t] L ∘ γ := by
    filter_upwards [ho.mem_nhds ht] with s hs'
    simp [L, mem_sphere_zero_iff_norm.mp (hs hs')]
  exact (hd.congr_of_eventuallyEq he).unique (hasDerivAt_const _ _)

lemma dualVelocity (ht : t ∈ I) :
    HasDerivAt (legendre ∘ γ) (g (γ t) (deriv γ t)) t :=
  (dP h (sphere_ne (hs ht))).comp_hasDerivAt t (velocity ho hc ht)

set_option maxHeartbeats 600000 in
/-- 对偶曲线的加速度。 -/
lemma dualAcceleration (ht : t ∈ I) :
    HasDerivAt (deriv (legendre ∘ γ))
      (fderiv ℝ g (γ t) (deriv γ t) (deriv γ t) + g (γ t) (deriv (deriv γ) t)) t := by
  have hg : HasDerivAt (g ∘ γ) (fderiv ℝ g (γ t) (deriv γ t)) t :=
    HasFDerivAt.comp_hasDerivAt (f := γ) (l := g) (l' := fderiv ℝ g (γ t)) t
      (dG h (sphere_ne (hs ht))) (velocity ho hc ht)
  have hd := hg.clm_apply (acceleration ho hc ht)
  apply hd.congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds ht] with s hsi using (dualVelocity h ho hc hs hsi).deriv

lemma momentumD (ht : t ∈ I) :
    deriv (fun s => fderiv ℝ (kinetic (γ s)) (deriv γ s)) t =
      deriv (deriv (legendre ∘ γ)) t := by
  have he : (fun s => fderiv ℝ (kinetic (γ s)) (deriv γ s)) =ᶠ[𝓝 t]
      deriv (legendre ∘ γ) := by
    filter_upwards [ho.mem_nhds ht] with s hsi
    exact (momentum h (sphere_ne (hs hsi)) _).trans (dualVelocity h ho hc hs hsi).deriv.symm
  exact he.deriv_eq

/- 分别微分 p(γ') = 0 和 p'(γ) = 0，得到两个加速度的径向分量。
这里 p = dL ∘ γ。 -/
lemma normal (ht : t ∈ I) :
    (deriv (deriv (legendre ∘ γ)) t + g (γ t) (deriv (deriv γ) t)) (γ t) =
      -2 * speedSq γ t := by
  have ha := (dualVelocity h ho hc hs ht).clm_apply (acceleration ho hc ht)
  have ea : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 t]
      fun s => (legendre ∘ γ) s (deriv γ s) := by
    filter_upwards [ho.mem_nhds ht] with s hsi using (tangency h ho hc hs hsi).symm
  have a := (ha.congr_of_eventuallyEq ea).unique (hasDerivAt_const _ _)
  have hb := (dualAcceleration h ho hc hs ht).differentiableAt.hasDerivAt.clm_apply
    (velocity ho hc ht)
  have eb : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 t]
      fun s => deriv (legendre ∘ γ) s (γ s) := by
    filter_upwards [ho.mem_nhds ht] with s hsi
    rw [(dualVelocity h ho hc hs hsi).deriv, radial h (sphere_ne (hs hsi)), tangency h ho hc hs hsi]
  have b := (hb.congr_of_eventuallyEq eb).unique (hasDerivAt_const _ _)
  rw [(dualVelocity h ho hc hs ht).deriv] at b
  simp only [Function.comp_apply] at a
  rw [add_apply, radial h (sphere_ne (hs ht)), speedSq]
  linarith only [a, b]

lemma tangentEq (ht : t ∈ I) (u : V) :
    (deriv (fun s => fderiv ℝ (kinetic (γ s)) (deriv γ s)) t u =
      fderiv ℝ (fun x => kinetic x (deriv γ t)) (γ t) u) ↔
    (deriv (deriv (legendre ∘ γ)) t + g (γ t) (deriv (deriv γ) t)) u = 0 := by
  rw [momentumD h ho hc hs ht, position h (sphere_ne (hs ht)), (dualAcceleration h ho hc hs ht).deriv]
  simp only [add_apply]
  constructor <;> intro he <;> linarith only [he]

/-- 把试向量分成切向部分与径向部分，消去约束乘子。 -/
lemma equation :
    IsGeodesic γ I ↔ ∀ t ∈ I,
      deriv (deriv (legendre ∘ γ)) t + g (γ t) (deriv (deriv γ) t) =
        (-2 * speedSq γ t) • legendre (γ t) := by
  constructor
  · intro hg t ht
    apply ContinuousLinearMap.ext
    intro u
    have hu : u - legendre (γ t) u • γ t ∈ tangent (γ t) := by
      change legendre (γ t) _ = 0
      rw [map_sub, map_smul, unitP h (hs ht), smul_eq_mul, mul_one, sub_self]
    have hz := (tangentEq h ho hc hs ht _).mp (hg t ht _ hu)
    rw [map_sub, map_smul, normal h ho hc hs ht, smul_eq_mul, sub_eq_zero] at hz
    rw [smul_apply, smul_eq_mul, hz, mul_comm]
  · intro he t ht u hu
    apply (tangentEq h ho hc hs ht u).mpr
    change legendre (γ t) u = 0 at hu
    rw [he t ht, smul_apply, hu, smul_zero]

lemma speedD (hg : IsGeodesic γ I) (ht : t ∈ I) : HasDerivAt (speedSq γ) 0 t := by
  have hd := (dualAcceleration h ho hc hs ht).differentiableAt.hasDerivAt.clm_apply
    (acceleration ho hc ht)
  have hd' : HasDerivAt (speedSq γ)
      (deriv (deriv (legendre ∘ γ)) t (deriv γ t) +
       deriv (legendre ∘ γ) t (deriv (deriv γ) t)) t := by
    apply hd.congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds ht] with s hsi
    rw [(dualVelocity h ho hc hs hsi).deriv]
    rfl
  have he := (tangentEq h ho hc hs ht _).mp (hg t ht _ (tangency h ho hc hs ht))
  rw [add_apply, symmG h (sphere_ne (hs ht)) (deriv (deriv γ) t)] at he
  rw [(dualVelocity h ho hc hs ht).deriv, he] at hd'
  exact hd'

lemma length_eq (hI : Convex ℝ I) (hg : IsGeodesic γ I) (a : ℝ) (ha : a ∈ I)
    (b : ℝ) (hb : b ∈ I) (hab : a ≤ b) :
    arcLength γ a b = (b - a) * Real.sqrt (speedSq γ a) := by
  have hd {s : ℝ} (hsi : s ∈ I) := speedD h ho hc hs hg hsi
  have he (t : ℝ) (ht : t ∈ I) : speedSq γ t = speedSq γ a :=
    ho.is_const_of_deriv_eq_zero hI.isPreconnected
      (fun s hsi => (hd hsi).differentiableAt.differentiableWithinAt)
      (fun _ hsi => (hd hsi).deriv) ht ha
  have hi : uIcc a b ⊆ I := by
    rw [uIcc_of_le hab]
    exact hI.ordConnected.out ha hb
  unfold arcLength
  rw [intervalIntegral.integral_congr (g := fun _ => Real.sqrt (speedSq γ a))
    (fun t ht => congrArg Real.sqrt (he t (hi ht))), intervalIntegral.integral_const, smul_eq_mul]

omit h ho hc hs

open NormedSpace

/- 将 Legendre 映射写成范数乘范数的微分。 -/
lemma pFormula (hn : SmoothNorm V) (hq : q ≠ 0) :
    legendre q = ‖q‖ • fderiv ℝ (fun x : V => ‖x‖) q := by
  apply ContinuousLinearMap.ext
  intro v
  have hd := ((hn q hq).differentiableAt (by simp)).hasFDerivAt
  have he := ((hd.comp_hasDerivAt_of_eq 0 (lineD q v 0) (by simp)).pow 2).div_const 2
  have h' := ((dL hn hq).comp_hasDerivAt_of_eq 0 (lineD q v 0) (by simp)).unique he
  simp only [Function.comp_apply, zero_smul, add_zero, smul_apply, smul_eq_mul] at h' ⊢
  rw [h']
  norm_num
  ring

lemma normP (hn : SmoothNorm V) (hq : q ≠ 0) : ‖legendre q‖ = ‖q‖ := by
  let : Nontrivial V := ⟨q, 0, hq⟩
  rw [pFormula hn hq, norm_smul, norm_fderiv_norm ((hn q hq).differentiableAt (by simp)),
    Real.norm_of_nonneg (norm_nonneg _), mul_one]

lemma scaleP (hn : SmoothNorm V) (hq : q ≠ 0) {r : ℝ} (hr : r ≠ 0) :
    legendre (r • q) = r • legendre q := by
  rw [pFormula hn (smul_ne_zero hr hq), pFormula hn hq, norm_smul, Real.norm_eq_abs]
  rcases hr.lt_or_gt with hr | hr
  · rw [fderiv_norm_smul_neg hr, abs_of_neg hr, neg_mul, neg_smul, smul_neg, neg_neg, mul_smul]
  · rw [fderiv_norm_smul_pos hr, abs_of_pos hr, mul_smul]

lemma scaleG (hn : SmoothNorm V) (hq : q ≠ 0) {r : ℝ} (hr : r ≠ 0) :
    g (r • q) = g q := by
  have hscale : HasFDerivAt (fun x : V => r • x) (r • ContinuousLinearMap.id ℝ V) q :=
    (hasFDerivAt_id (𝕜 := ℝ) q).const_smul r
  have he : (r • (legendre : V → V →L[ℝ] ℝ)) =ᶠ[𝓝 q] legendre ∘ (fun x => r • x) := by
    filter_upwards [isOpen_ne.mem_nhds hq] with x hx using (scaleP hn hx hr).symm
  have hd := (dP hn (smul_ne_zero hr hq)).comp q hscale
  have hh := (hd.congr_of_eventuallyEq he).unique ((dP hn hq).const_smul r)
  apply ContinuousLinearMap.ext
  intro u
  have hu := congrArg (fun f : V →L[ℝ] V →L[ℝ] ℝ => f u) hh
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    map_smul] at hu
  exact smul_right_injective _ hr hu

/-- 径向投影到单位球面，初速度恰为原向量的切向部分。 -/
lemma variation (hn : SmoothNorm V) (hq : q ∈ sphere (0 : V) 1) (v : V) :
    ∃ c : ℝ → V, c 0 = q ∧ HasDerivAt c (v - legendre q v • q) 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ sphere 0 1 := by
  have hq' := sphere_ne hq
  have hu := mem_sphere_zero_iff_norm.mp hq
  refine ⟨fun t => NormedSpace.normalize (q + t • v), ?_, ?_, ?_⟩
  · simp [NormedSpace.normalize, hu]
  · have dn : HasDerivAt (fun t : ℝ => ‖q + t • v‖) (legendre q v) 0 := by
      rw [pFormula hn hq', hu, one_smul]
      exact ((hn q hq').differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
        0 (lineD q v 0) (by simp)
    have hd := (dn.inv (by simp [hu])).smul (lineD q v 0)
    simpa [hu, sub_eq_add_neg, add_comm] using! hd
  · filter_upwards [(lineD q v 0).continuousAt.eventually_ne (by simpa using hq')] with t ht
    exact mem_sphere_zero_iff_norm.mpr (norm_normalize ht)

lemma tangent_iff (hn : SmoothNorm V) (hq : q ∈ sphere (0 : V) 1) (v : V) :
    v ∈ tangent q ↔ ∃ c : ℝ → V, c 0 = q ∧ HasDerivAt c v 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ sphere 0 1 := by
  constructor
  · intro hv
    change legendre q v = 0 at hv
    simpa only [hv, zero_smul, sub_zero] using variation hn hq v
  · rintro ⟨c, he, hd, hm⟩
    have hl := (dL hn (sphere_ne hq)).comp_hasDerivAt_of_eq 0 hd he.symm
    have hh : (fun _ : ℝ => (1 : ℝ) / 2) =ᶠ[𝓝 0] L ∘ c := by
      filter_upwards [hm] with t ht
      simp [L, mem_sphere_zero_iff_norm.mp ht]
    exact (hl.congr_of_eventuallyEq hh).unique (hasDerivAt_const _ _)

/- 同一个支撑泛函不能在严格凸球面上的两个不同点取到最大值。 -/
lemma injP [StrictConvexSpace ℝ V] (hn : SmoothNorm V) :
    InjOn legendre {x : V | x ≠ 0} := by
  intro x hx y hy he
  change x ≠ 0 at hx
  change y ≠ 0 at hy
  have hxy : ‖x‖ = ‖y‖ := by rw [← normP hn hx, he, normP hn hy]
  by_contra hne
  let z := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hz : ‖z‖ < ‖x‖ :=
    norm_combo_lt_of_ne le_rfl hxy.ge hne one_half_pos one_half_pos (add_halves _)
  have hx' : legendre x x = ‖x‖ ^ 2 := by rw [euler hn hx, L]; ring
  have hy' : legendre x y = ‖x‖ ^ 2 := by rw [he, euler hn hy, L, hxy]; ring
  have ht : legendre x z = ‖x‖ ^ 2 := by
    simp only [z, map_add, map_smul, smul_eq_mul, hx', hy']
    ring
  have hl := (legendre x).le_opNorm z
  rw [ht, Real.norm_of_nonneg (sq_nonneg _), normP hn hx] at hl
  nlinarith only [hl, mul_lt_mul_of_pos_left hz (norm_pos_iff.mpr hx)]

/- 任意非零泛函在紧球面上取到最大值。在这个点对径向投影曲线求导。 -/
lemma surjP [FiniteDimensional ℝ V] (hn : SmoothNorm V) :
    SurjOn legendre {x : V | x ≠ 0} {p | p ≠ 0} := by
  intro p hp
  change p ≠ 0 at hp
  obtain ⟨z, hz⟩ : ∃ z : V, z ≠ 0 := by
    by_contra! he
    apply hp
    exact ContinuousLinearMap.ext fun x => by simp [he x]
  have hne : (sphere (0 : V) 1).Nonempty :=
    ⟨NormedSpace.normalize z, mem_sphere_zero_iff_norm.mpr (norm_normalize hz)⟩
  obtain ⟨x, hx, hmax⟩ := (isCompact_sphere (0 : V) 1).exists_isMaxOn hne p.continuous.continuousOn
  have he : p = p x • legendre x := by
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨c, hc0, hd, hm⟩ := variation hn hx v
    have hlocal : IsLocalMax (p ∘ c) 0 := by
      filter_upwards [hm] with t ht
      simp only [Function.comp_apply, hc0]
      exact hmax ht
    have hh := hlocal.hasDerivAt_eq_zero (p.hasFDerivAt.comp_hasDerivAt 0 hd)
    rw [map_sub, map_smul, smul_eq_mul] at hh
    rw [smul_apply, smul_eq_mul, mul_comm]
    exact sub_eq_zero.mp hh
  have hpx : p x ≠ 0 := by
    intro hh
    rw [hh, zero_smul] at he
    exact hp he
  exact ⟨p x • x, smul_ne_zero hpx (sphere_ne hx), (scaleP hn (sphere_ne hx) hpx).trans he.symm⟩

lemma bijP [FiniteDimensional ℝ V] [StrictConvexSpace ℝ V] (hn : SmoothNorm V) :
    BijOn legendre {x : V | x ≠ 0} {p | p ≠ 0} := by
  refine BijOn.mk ?_ (injP hn) (surjP hn)
  intro x hx
  exact norm_ne_zero_iff.mp ((normP hn hx).trans_ne (norm_ne_zero_iff.mpr hx))

/- 光滑逆的微分给出 Hessian 的左逆。 -/
lemma positive_of_diffeo (hn : SmoothNorm V) (hf : LegendreDiffeo V)
    (x : V) (hx : x ∈ sphere (0 : V) 1) : ∀ v ∈ tangent x, v ≠ 0 → 0 < g x v v := by
  obtain ⟨hm, _, F, _, hF, hsmooth⟩ := hf
  have hx' := sphere_ne hx
  have hF' : ContDiffAt ℝ ∞ F (legendre x) := hsmooth.contDiffAt (isOpen_ne.mem_nhds (hm hx'))
  have hd := (hF'.differentiableAt (by simp)).hasFDerivAt.comp x (dP hn hx')
  have he : (id : V → V) =ᶠ[𝓝 x] F ∘ legendre := by
    filter_upwards [isOpen_ne.mem_nhds hx'] with y hy using (hF.1 hy).symm
  have hh := (hd.congr_of_eventuallyEq he).unique (hasFDerivAt_id (𝕜 := ℝ) x)
  apply (positive_iff hn hx').mpr
  intro u v huv
  have hr (w : V) : fderiv ℝ F (legendre x) (g x w) = w :=
    congrArg (fun A : V →L[ℝ] V => A w) hh
  exact (hr u).symm.trans ((congrArg (fderiv ℝ F (legendre x)) huv).trans (hr v))

lemma smoothInverse [CompleteSpace V] [FiniteDimensional ℝ V]
    (hn : SmoothNorm V) (hx : q ≠ 0) (hi : Function.Injective (g q))
    (F : (V →L[ℝ] ℝ) → V) (hF : LeftInvOn F legendre {x : V | x ≠ 0}) :
    ContDiffAt ℝ ∞ F (legendre q) := by
  have dim : Module.finrank ℝ V = Module.finrank ℝ (V →L[ℝ] ℝ) := by
    have e : (V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (V →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
    exact Subspace.dual_finrank_eq.symm.trans e.finrank_eq
  let A : V ≃L[ℝ] (V →L[ℝ] ℝ) :=
    ((g q).toLinearMap.linearEquivOfInjective hi dim).toContinuousLinearEquiv
  have hd : HasFDerivAt legendre (A : V →L[ℝ] V →L[ℝ] ℝ) q := dP hn hx
  have hs := smoothP hn hx
  have he : ∀ᶠ y in 𝓝 q, F (legendre y) = y := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy using hF hy
  exact (hs.to_localInverse (f' := A) hd (by simp)).congr_of_eventuallyEq
    (HasStrictFDerivAt.localInverse_unique (f' := A) (hs.hasStrictFDerivAt' hd (by simp)) he)

lemma diffeo_iff [CompleteSpace V] [FiniteDimensional ℝ V]
    (hn : SmoothNorm V) (hb : BijOn legendre {x : V | x ≠ 0} {p | p ≠ 0}) :
    LegendreDiffeo V ↔ ∀ x ∈ sphere (0 : V) 1, ∀ v ∈ tangent x, v ≠ 0 → 0 < g x v v := by
  refine ⟨positive_of_diffeo hn, ?_⟩
  intro hp
  let F := Function.invFunOn legendre {x : V | x ≠ 0}
  refine ⟨hb.mapsTo, fun x hx => (smoothP hn hx).contDiffWithinAt, F,
    hb.surjOn.mapsTo_invFunOn, hb.invOn_invFunOn, ?_⟩
  intro p hp'
  obtain ⟨x, hx, rfl⟩ := hb.surjOn hp'
  change x ≠ 0 at hx
  have hx' : NormedSpace.normalize x ∈ sphere (0 : V) 1 :=
    mem_sphere_zero_iff_norm.mpr (norm_normalize hx)
  have hi := (positive_iff hn (sphere_ne hx')).mp (hp _ hx')
  rw [NormedSpace.normalize, scaleG hn hx (inv_ne_zero (norm_ne_zero_iff.mpr hx))] at hi
  exact (smoothInverse hn hx hi F hb.invOn_invFunOn.1).contDiffWithinAt

end SphereHessian
end

open SphereHessian in
theorem OMA.solution : type_of% @OMA.S_mo_46692_c2.main := by
  have hbad : ¬ LegendreDiffeo FourPlane := by
    intro hf
    obtain ⟨q, hq, v, ht, hv, hz⟩ := degenerate
    exact (positive_of_diffeo smoothFour hf q hq v ht hv).ne' hz
  refine ⟨⟨strictFour, smoothFour, hbad, degenerate⟩, ?_⟩
  intro E _ _ _ _ _ h
  have hb := bijP h
  refine ⟨hb, diffeo_iff h hb, ?_, ?_⟩
  · intro q hq
    have hn := sphere_ne hq
    exact ⟨smoothG h hn, unitP h hq, tangent_iff h hq, symmG h hn, nonnegG h hn, positive_iff h hn⟩
  · intro I ho hI γ hc hs
    exact ⟨equation h ho hc hs, length_eq h ho hc hs hI⟩
