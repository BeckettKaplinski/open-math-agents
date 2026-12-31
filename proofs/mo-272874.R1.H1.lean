import OMAReductions.R_mo_272874_R1
import Mathlib

-- Credit: @Qwert-ly
-- Preserves upstream credits: @qadmium (statement), @kkvirani (reduction)
-- Source: https://mathoverflow.net/questions/272874
-- Credit: @qadmium
-- Credit: @kkvirani

noncomputable section
open Classical Filter Set Function
open scoped Topology ContDiff Manifold
open OMA.S_mo_272874

namespace OMA.Darboux

variable {G F : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F]



private lemma invNear [CompleteSpace G] {L : G →L[ℝ] F} (h : L.IsInvertible) :
    ∀ᶠ M in 𝓝 L, M.IsInvertible :=
  ContinuousLinearEquiv.isOpen.mem_nhds h

-- Work on a full time interval at once. The inverse function theorem below
-- is applied to the residual of the integral equation on this Banach space.
abbrev J := Icc (0 : ℝ) 1
abbrev Paths (B : Type) [TopologicalSpace B] := C(J, B)
def clamp := projIcc (0 : ℝ) 1 zero_le_one

private lemma tube {B : Type} [TopologicalSpace B] {b : B} {P : B → J → Prop}
    (h : ∀ t, ∀ᶠ z : B × J in 𝓝 (b,t), P z.1 z.2) :
    ∀ᶠ x in 𝓝 b, ∀ t, P x t := by
  simpa using (isCompact_univ.eventually_forall_of_forall_eventually
    (P := P) (x₀ := b) fun t _ => h t)

def Regular (f : ℝ → G → F) (q : Paths G) :=
  ∀ t : J, ∀ᶠ z in 𝓝 ((t : ℝ), q t), ContDiffAt ℝ ∞ (uncurry f) z

def subPath (f : ℝ → G → F) (q : Paths G) : Paths F :=
  ContinuousMap.mkD (fun t => f t (q t)) 0

def spatial (f : ℝ → G → F) (t : ℝ) := fderiv ℝ (f t)

variable {f : ℝ → G → F} {q : Paths G}

private lemma Regular.near (h : Regular f q) : ∀ᶠ r in 𝓝 q, Regular f r := by
  unfold Regular
  apply tube
  intro t
  have hc : Continuous (fun z : Paths G × J => ((z.2 : ℝ), z.1 z.2)) := by fun_prop
  exact (hc.tendsto (q,t)).eventually (eventually_eventually_nhds.mpr (h t))

private lemma Regular.space (h : Regular f q) : Regular (spatial f) q := by
  intro t
  filter_upwards [h t] with z hz
  have hd : ContDiffAt ℝ ∞ (fun p : (ℝ × G) × G => f p.1.1 p.2) (z,z.2) :=
    hz.comp (z,z.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact ContDiffAt.fderiv (f := fun p : ℝ × G => f p.1) (g := Prod.snd)
    hd contDiffAt_snd (by simp)

private lemma Regular.eval (h : Regular f q) (t : J) : subPath f q t = f t (q t) := by
  unfold subPath
  apply ContinuousMap.mkD_apply_of_continuous
  refine continuous_iff_continuousAt.mpr fun s => ?_
  have hc : ContinuousAt (fun x : J => ((x : ℝ), q x)) s :=
    (continuous_subtype_val.prodMk q.continuous).continuousAt
  exact ContinuousAt.comp (f := fun x : J => ((x : ℝ), q x)) (x := s)
    (h s).self_of_nhds.continuousAt hc

def pointwise : Paths (G →L[ℝ] F) →L[ℝ] Paths G →L[ℝ] Paths F :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (a : Paths (G →L[ℝ] F)) (r : Paths G) =>
      (⟨fun t => a t (r t), a.continuous.clm_apply r.continuous⟩ : Paths F))
      (by intros; apply ContinuousMap.ext; intro t; simp) (by intros; apply ContinuousMap.ext; intro t; simp)
      (by intros; apply ContinuousMap.ext; intro t; simp) (by intros; apply ContinuousMap.ext; intro t; simp)) 1 (by
        intro a r
        rw [one_mul]
        exact (ContinuousMap.norm_le _ (by positivity)).mpr fun t =>
          ((a t).le_opNorm (r t)).trans
            (mul_le_mul (a.norm_coe_le_norm t) (r.norm_coe_le_norm t)
              (norm_nonneg (r t)) (norm_nonneg a)))

private lemma Regular.der (h : Regular f q) :
    HasFDerivAt (subPath f) (pointwise (subPath (spatial f) q)) q := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have ht : ∀ᶠ d in 𝓝 (0 : G), ∀ t : J,
      DifferentiableAt ℝ (f t) (q t + d) ∧
      ‖spatial f t (q t + d) - spatial f t (q t)‖ < ε := by
    apply tube
    intro t
    have hc : Tendsto (fun z : G × J => ((z.2 : ℝ), q z.2 + z.1))
        (𝓝 (0,t)) (𝓝 ((t : ℝ), q t)) := by
      simpa using (show Continuous (fun z : G × J =>
        ((z.2 : ℝ), q z.2 + z.1)) by fun_prop).tendsto (0,t)
    have hc' : Tendsto (fun z : G × J => ((z.2 : ℝ), q z.2))
        (𝓝 (0,t)) (𝓝 ((t : ℝ), q t)) :=
      (show Continuous (fun z : G × J => ((z.2 : ℝ), q z.2)) by fun_prop).tendsto (0,t)
    have hd := ((h.space t).self_of_nhds.continuousAt.tendsto.comp hc).sub
      ((h.space t).self_of_nhds.continuousAt.tendsto.comp hc')
    have hε' : ‖spatial f t (q t) - spatial f t (q t)‖ < ε := by simpa using hε
    filter_upwards [hc.eventually (h t), hd.norm.eventually (gt_mem_nhds hε')] with z hz he
    exact ⟨(hz.differentiableAt (by simp)).comp (q z.2 + z.1)
      ((differentiableAt_const (z.2 : ℝ)).prodMk differentiableAt_id), he⟩
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff_ball.mp ht
  filter_upwards [Metric.ball_mem_nhds q hδ, h.near] with r hr hr'
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
  change ‖subPath f r t - subPath f q t - subPath (spatial f) q t (r t - q t)‖ ≤ _
  rw [hr'.eval, h.eval, h.space.eval]
  have H (x) (hx : x ∈ Metric.ball (q t) δ) :
      DifferentiableAt ℝ (f t) x ∧ ‖fderiv ℝ (f t) x - spatial f t (q t)‖ < ε := by
    have he := hb (x - q t) (by simpa [Metric.mem_ball, dist_eq_norm] using hx) t
    rw [add_sub_cancel] at he
    exact he
  have hs : r t ∈ Metric.ball (q t) δ := by
    rw [Metric.mem_ball, dist_eq_norm] at hr ⊢
    exact lt_of_le_of_lt ((r - q).norm_coe_le_norm t) hr
  exact ((convex_ball (q t) δ).norm_image_sub_le_of_norm_fderiv_le'
    (fun x hx => (H x hx).1) (fun x hx => (H x hx).2.le)
      (Metric.mem_ball_self hδ) hs).trans
        (mul_le_mul_of_nonneg_left ((r - q).norm_coe_le_norm t) hε.le)

private lemma Regular.smooth (h : Regular f q) : ContDiffAt ℝ ∞ (subPath f) q := by
  apply contDiffAt_infty.mpr
  intro n
  induction n generalizing F with
  | zero =>
    change ContDiffAt ℝ 0 (subPath f) q
    rw [contDiffAt_zero]
    exact ⟨{r | Regular f r}, h.near, fun _ hr =>
      (Regular.der hr).continuousAt.continuousWithinAt⟩
  | succ n ih =>
    rw [Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt]
    have hd : ContDiffAt ℝ n (subPath (spatial f)) q := by
      apply ih
      exact h.space
    exact ⟨pointwise ∘ subPath (spatial f),
      ⟨{r | Regular f r}, h.near, fun _ hr => Regular.der hr⟩,
      (ContinuousLinearMap.contDiff (n := (n : WithTop ℕ∞)) (𝕜 := ℝ)
        (E := Paths (G →L[ℝ] F)) (F := Paths G →L[ℝ] Paths F) pointwise).comp_contDiffAt q hd⟩

def run (q : Paths G) (t : ℝ) := q (clamp t)

omit [NormedSpace ℝ G] in
private lemma runCont (q : Paths G) : Continuous (run q) :=
  q.continuous.comp continuous_projIcc

def integrate [CompleteSpace G] : Paths G →L[ℝ] Paths G :=
  LinearMap.mkContinuous
    ({ toFun := fun q => ⟨fun t => ∫ s in (0 : ℝ)..(t : ℝ), run q s,
         (intervalIntegral.continuous_primitive
           (fun a b => (runCont q).intervalIntegrable a b) 0).comp continuous_subtype_val⟩
       map_add' := by
         intro q r
         apply ContinuousMap.ext
         intro t
         exact intervalIntegral.integral_add ((runCont q).intervalIntegrable _ _)
           ((runCont r).intervalIntegrable _ _)
       map_smul' := by
         intro c q
         apply ContinuousMap.ext
         intro t
         exact intervalIntegral.integral_smul c (run q) } : Paths G →ₗ[ℝ] Paths G) 1 (by
      intro q
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t => ?_
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := (t : ℝ)) (f := run q) (fun s _ => q.norm_coe_le_norm (clamp s))).trans ?_
      rw [sub_zero, abs_of_nonneg t.property.1]
      exact mul_le_of_le_one_right (norm_nonneg _) t.property.2)

variable [CompleteSpace G]

private lemma integralODE {r a : Paths G} {x : G}
    (he : r - integrate a = ContinuousMap.const J x) :
    run r 0 = x ∧ ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (run r) (run a t) t := by
  have hh (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      run r t = x + ∫ s in (0 : ℝ)..t, run a s := by
    unfold run clamp
    rw [projIcc_of_mem _ ht]
    exact sub_eq_iff_eq_add.mp (congrArg (fun p : Paths G => p ⟨t,ht⟩) he)
  refine ⟨by simpa using hh 0 (left_mem_Icc.mpr zero_le_one), ?_⟩
  intro t ht
  have hd := intervalIntegral.integral_hasDerivAt_right
    ((runCont a).intervalIntegrable 0 t) ((runCont a).stronglyMeasurableAtFilter _ _)
      (runCont a).continuousAt
  exact (hd.const_add x).congr_of_eventuallyEq
    (by filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using hh s (Ioo_subset_Icc_self hs))

private lemma localMap {g : G → F} {x : G}
    (hs : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y) (hi : (fderiv ℝ g x).IsInvertible) :
    ∃ e : OpenPartialHomeomorph G F, (⇑e) = g ∧ x ∈ e.source ∧
      ∀ᶠ z in 𝓝 (g x), ContDiffAt ℝ ∞ e.symm z := by
  obtain ⟨L,hL⟩ := hi
  have h := hs.self_of_nhds
  have hd : HasFDerivAt g (L : G →L[ℝ] F) x := by
    rw [hL]
    exact (h.differentiableAt (by simp)).hasFDerivAt
  let e := h.toOpenPartialHomeomorph g hd (by simp)
  have hx : x ∈ e.source := h.mem_toOpenPartialHomeomorph_source hd (by simp)
  have ht : g x ∈ e.target := e.map_source hx
  have he : e.symm (g x) = x := e.left_inv hx
  have hn : Tendsto e.symm (𝓝 (g x)) (𝓝 x) := by
    simpa only [he] using (e.symm.continuousAt ht).tendsto
  have hu : ∀ᶠ y in 𝓝 x, (fderiv ℝ g y).IsInvertible :=
    (h.continuousAt_fderiv (by simp)).tendsto.eventually (invNear ⟨L,hL⟩)
  refine ⟨e,rfl,hx,?_⟩
  filter_upwards [e.open_target.mem_nhds ht, hn.eventually hs, hn.eventually hu]
    with z hz hsz hiz
  obtain ⟨A,hA⟩ := hiz
  refine e.contDiffAt_symm (f₀' := A) hz ?_ hsz
  rw [hA]
  exact (hsz.differentiableAt (by simp)).hasFDerivAt

def residual (v : ℝ → G → G) (p : Paths G) := p - integrate (subPath v p)

private lemma residualDer {v : ℝ → G → G} {p : Paths G} (h : Regular v p) :
    HasFDerivAt (residual v) (ContinuousLinearMap.id ℝ (Paths G) -
      integrate.comp (pointwise (subPath (spatial v) p))) p :=
  (hasFDerivAt_id p).sub
    ((ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := Paths G) (F := Paths G) integrate).comp p h.der)

private lemma flow {v : ℝ → G → G} (hs : Regular v 0)
    (h0 : ∀ t, v t 0 = 0) (h1 : ∀ t, spatial v t 0 = 0) :
    ∃ p : G → Paths G, p 0 = 0 ∧ ∀ᶠ x in 𝓝 (0 : G),
      ContDiffAt ℝ ∞ p x ∧ Regular v (p x) ∧
      run (p x) 0 = x ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (run (p x)) (v t (run (p x) t)) t) ∧
      ∀ u, run (fderiv ℝ p x u) 0 = u ∧ ∀ t ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (run (fderiv ℝ p x u))
          (spatial v t (run (p x) t) (run (fderiv ℝ p x u) t)) t := by
  have hq : subPath v 0 = 0 := ContinuousMap.ext fun t => (hs.eval t).trans (h0 t)
  have hd : subPath (spatial v) 0 = 0 :=
    ContinuousMap.ext fun t => (hs.space.eval t).trans (h1 t)
  have hr : residual v 0 = 0 := by simp [residual, hq]
  have hr' : (fderiv ℝ (residual v) 0).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.refl ℝ _, ?_⟩
    rw [(residualDer hs).fderiv, hd, map_zero]
    apply ContinuousLinearMap.ext
    intro y
    simp
  have smooth : ∀ᶠ r in 𝓝 (0 : Paths G), ContDiffAt ℝ ∞ (residual v) r := by
    filter_upwards [hs.near] with r h
    exact contDiffAt_id.sub
      ((ContinuousLinearMap.contDiff (n := ∞) (𝕜 := ℝ) (E := Paths G) (F := Paths G)
        integrate).comp_contDiffAt r h.smooth)
  obtain ⟨e,he,hz,hg⟩ := localMap smooth hr'
  rw [hr] at hg
  let c : G →L[ℝ] Paths G := ContinuousLinearMap.const ℝ J
  let p := e.symm ∘ c
  have ez : e 0 = 0 := by rw [he,hr]
  have ep : p 0 = 0 := by
    simp only [p, comp_apply, map_zero]
    simpa only [ez] using e.left_inv hz
  have ct : Tendsto c (𝓝 0) (𝓝 0) := by simpa using c.continuous.tendsto 0
  have hp : ∀ᶠ x in 𝓝 (0 : G), ContDiffAt ℝ ∞ p x :=
    (ct.eventually hg).mono fun x hx => hx.comp x c.contDiff.contDiffAt
  have pt : Tendsto p (𝓝 0) (𝓝 0) := by simpa [ep] using hp.self_of_nhds.continuousAt.tendsto
  have eq : residual v ∘ p =ᶠ[𝓝 (0 : G)] c := by
    have htz := e.map_source hz
    rw [ez] at htz
    filter_upwards [ct.eventually (e.open_target.eventually_mem htz)] with x hx
    rw [← he]
    exact e.right_inv hx
  refine ⟨p,ep,?_⟩
  filter_upwards [hp, pt.eventually hs.near, eventually_eventually_nhds.mpr eq]
    with x hx hpx heq
  obtain ⟨ini,ode⟩ := integralODE (r := p x) (a := subPath v (p x)) (x := x) heq.self_of_nhds
  refine ⟨hx,hpx,ini,?_,?_⟩
  · intro t ht
    have heval : run (subPath v (p x)) t = v t (run (p x) t) := by
      unfold run
      rw [hpx.eval, show (clamp t : ℝ) = t by
        simp [clamp, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht)]]
    rw [← heval]
    exact ode t ht
  · intro u
    have dh := ((residualDer hpx).comp x
      (hx.differentiableAt (by simp)).hasFDerivAt).unique
        (c.hasFDerivAt.congr_of_eventuallyEq heq)
    obtain ⟨start,dvar⟩ := integralODE (r := fderiv ℝ p x u)
      (a := pointwise (subPath (spatial v) (p x)) (fderiv ℝ p x u)) (x := u)
      (DFunLike.congr_fun dh u)
    refine ⟨start, fun t ht => ?_⟩
    have hh := dvar t ht
    change HasDerivAt _ (subPath (spatial v) (p x) (clamp t)
      (run (fderiv ℝ p x u) t)) t at hh
    rw [hpx.space.eval, show (clamp t : ℝ) = t by
      simp [clamp, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht)]] at hh
    exact hh

abbrev DualR (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B] := B →L[ℝ] ℝ
abbrev Two (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B] := B →L[ℝ] DualR B

private instance twoIsBoundedSMul (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B] :
    IsBoundedSMul ℝ (Two B) :=
  @NormedSpace.toIsBoundedSMul ℝ (Two B) _ _ _

def mix (b : G → Two G) (t : ℝ) (x : G) := b 0 + t • (b x - b 0)
def field (b : G → Two G) (a : G → DualR G) (t : ℝ) (x : G) :=
  (mix b t x).inverse (a x)

structure DataAt (b : G → Two G) (a : G → DualR G) (x : G) : Prop where
  sb : ContDiffAt ℝ ∞ b x
  sa : ContDiffAt ℝ ∞ a x
  skew : ∀ u w, b x u w = -b x w u
  closed : ∀ v u w, fderiv ℝ b x v u w - fderiv ℝ b x u v w +
    fderiv ℝ b x w v u = 0
  primitive : ∀ u w, fderiv ℝ a x u w - fderiv ℝ a x w u = b 0 u w - b x u w

variable {b : G → Two G} {a : G → DualR G} {x : G} {t : ℝ}

omit [CompleteSpace G] in
private lemma mixSmooth (hb : ContDiffAt ℝ ∞ b x) (t : ℝ) :
    ContDiffAt ℝ ∞ (uncurry (mix b)) (t,x) :=
  (contDiffAt_const (c := b 0)).add (contDiffAt_fst.smul
    ((hb.comp (t,x) contDiffAt_snd).sub (contDiffAt_const (c := b 0))))

private lemma fieldSmooth (h : DataAt b a x) (hi : (mix b t x).IsInvertible) :
    ContDiffAt ℝ ∞ (uncurry (field b a)) (t,x) := by
  have hinv : ContDiffAt ℝ ∞ (fun L : Two G => L.inverse) (mix b t x) :=
    hi.contDiffAt_map_inverse
  have h1 : ContDiffAt ℝ ∞ ((fun L : Two G => L.inverse) ∘ uncurry (mix b)) (t, x) :=
    hinv.comp (t, x) (mixSmooth h.sb t)
  have h2 : ContDiffAt ℝ ∞ (fun p : ℝ × G => a p.2) (t, x) :=
    h.sa.comp (t, x) contDiffAt_snd
  exact h1.clm_apply h2

omit [CompleteSpace G] in
private lemma mixDer (hb : ContDiffAt ℝ ∞ b x) (t : ℝ) :
    HasFDerivAt (mix b t) (t • fderiv ℝ b x) x := by
  have h := (hasFDerivAt_const (b 0) x (𝕜 := ℝ)).add
    ((((hb.differentiableAt (by simp)).hasFDerivAt).sub_const (b 0)).const_smul t)
  rw [zero_add] at h
  exact h

private lemma contractDer (h : DataAt b a x) (hi : (mix b t x).IsInvertible) (u w : G) :
    mix b t x (spatial (field b a) t x u) w +
      t * fderiv ℝ b x u (field b a t x) w = fderiv ℝ a x u w := by
  have hm := mixDer h.sb t
  have hv : DifferentiableAt ℝ (field b a t) x :=
    ((fieldSmooth h hi).differentiableAt (by simp)).comp x
      ((differentiableAt_const t).prodMk differentiableAt_id)
  have eq : (fun y => mix b t y (field b a t y)) =ᶠ[𝓝 x] a := by
    filter_upwards [hm.continuousAt.tendsto.eventually (invNear hi)] with y hy
    exact hy.self_apply_inverse _
  have he := (hm.clm_apply hv.hasFDerivAt).unique
    ((h.sa.differentiableAt (by simp)).hasFDerivAt.congr_of_eventuallyEq eq)
  exact DFunLike.congr_fun (DFunLike.congr_fun he u) w

private lemma cancel (h : DataAt b a x) (h₀ : DataAt b a 0)
    (hi : (mix b t x).IsInvertible) (u w : G) :
    (t • fderiv ℝ b x (field b a t x) + (1 : ℝ) • (b x - b 0)) u w +
      mix b t x (spatial (field b a) t x u) w +
      mix b t x u (spatial (field b a) t x w) = 0 := by
  have sk (v : G) : mix b t x u v = -mix b t x v u := by
    simp only [mix, _root_.add_apply, _root_.smul_apply,
      _root_.sub_apply, smul_eq_mul]
    rw [h.skew u v, h₀.skew u v]
    ring
  rw [sk (spatial (field b a) t x w)]
  simp only [one_smul, _root_.add_apply, _root_.smul_apply,
    _root_.sub_apply, smul_eq_mul]
  linear_combination contractDer h hi u w - contractDer h hi w u + h.primitive u w +
    t * h.closed (field b a t x) u w

private lemma conserve (h₀ : DataAt b a 0) (r U W : ℝ → G)
    (hc : Continuous r) (hu : Continuous U) (hw : Continuous W)
    (good : ∀ t ∈ Icc (0 : ℝ) 1, DataAt b a (r t) ∧ (mix b t (r t)).IsInvertible)
    (dr : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt r (field b a t (r t)) t)
    (du : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt U (spatial (field b a) t (r t) (U t)) t)
    (dw : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt W (spatial (field b a) t (r t) (W t)) t) :
    b (r 1) (U 1) (W 1) = b 0 (U 0) (W 0) := by
  let k := fun t => mix b t (r t) (U t) (W t)
  have hk : ContinuousOn k (Icc 0 1) := by
    intro t ht
    have hpair : ContinuousAt (fun s : ℝ => (s, r s)) t :=
      (continuous_id.prodMk hc).continuousAt
    have hm : ContinuousAt (fun s => mix b s (r s)) t :=
      ContinuousAt.comp (f := fun s : ℝ => (s, r s)) (x := t)
        (mixSmooth (good t ht).1.sb t).continuousAt hpair
    exact ((hm.clm_apply hu.continuousAt).clm_apply hw.continuousAt).continuousWithinAt
  have dk (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : HasDerivAt k 0 s := by
    obtain ⟨h,hi⟩ := good s (Ioo_subset_Icc_self hs)
    have db := (h.sb.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s (dr s hs)
    have dm : HasDerivAt (fun t => mix b t (r t))
        (s • fderiv ℝ b (r s) (field b a s (r s)) + (1 : ℝ) • (b (r s) - b 0)) s :=
      ((hasDerivAt_id s).smul (db.sub_const (b 0))).const_add (b 0)
    have d := (dm.clm_apply (du s hs)).clm_apply (dw s hs)
    rw [_root_.add_apply, cancel h h₀ hi] at d
    exact d
  obtain ⟨s,_,he⟩ := exists_hasDerivAt_eq_slope k (fun _ => 0) zero_lt_one hk dk
  have hk' : k 1 - k 0 = 0 := by simpa using he.symm
  simpa [k, mix] using sub_eq_zero.mp hk'

private lemma moser (h : ∀ᶠ y in 𝓝 (0 : G), DataAt b a y)
    (hb : (b 0).IsInvertible) (ha : a 0 = 0) (da : fderiv ℝ a 0 = 0) :
    ∃ g : G → G, g 0 = 0 ∧ ∀ᶠ y in 𝓝 (0 : G), ContDiffAt ℝ ∞ g y ∧
      ∀ u w, b (g y) (fderiv ℝ g y u) (fderiv ℝ g y w) = b 0 u w := by
  -- The negative primitive and its first derivative vanish at the center.
  -- Thus the derivative of the residual at the zero path is the identity.
  have h₀ := h.self_of_nhds
  have hi (s : ℝ) : (mix b s 0).IsInvertible := by
    have hmix : mix b s 0 = b 0 := by ext u w; simp [mix]
    rwa [hmix]
  have good (s : ℝ) : ∀ᶠ z : ℝ × G in 𝓝 (s,0),
      DataAt b a z.2 ∧ (mix b z.1 z.2).IsInvertible :=
    ((continuous_snd.tendsto (s,(0 : G))).eventually h).and
      ((mixSmooth h₀.sb s).continuousAt.tendsto.eventually (invNear (hi s)))
  have reg : Regular (field b a) 0 := fun t =>
    (good t).mono fun _ hz => fieldSmooth hz.1 hz.2
  have df (s) : spatial (field b a) s 0 = 0 := by
    have ha' := (h₀.sa.differentiableAt (by simp)).hasFDerivAt
    have hm := ((hi s).contDiffAt_map_inverse (n := ∞)).differentiableAt (by simp)
    have he := (hm.hasFDerivAt.comp 0 (mixDer h₀.sb s)).clm_apply ha'
    change fderiv ℝ (fun y => ((ContinuousLinearMap.inverse ∘ mix b s) y) (a y)) 0 = 0
    rw [he.fderiv, da, ha]
    ext v
    simp [ContinuousLinearMap.flip_apply]
  obtain ⟨p,hp,hsol⟩ := flow reg (by intro s; simp [field,ha]) df
  let ev : Paths G →L[ℝ] G := ContinuousMap.evalCLM ℝ (clamp 1)
  have pc := hsol.self_of_nhds.1.continuousAt
  have tubeP : ∀ᶠ y in 𝓝 (0 : G), ∀ s : J, DataAt b a (p y s) ∧
      (mix b s (p y s)).IsInvertible := by
    apply tube
    intro s
    have hc : ContinuousAt (fun z : G × J => ((z.2 : ℝ), p z.1 z.2)) (0,s) := by
      have hj : Continuous (fun z : Paths G × J => z.1 z.2) := by fun_prop
      have hfst : ContinuousAt (fun z : G × J => z.1) (0,s) := continuous_fst.continuousAt
      have hsnd : ContinuousAt (fun z : G × J => z.2) (0,s) := continuous_snd.continuousAt
      have hpc : ContinuousAt (fun z : G × J => p z.1) (0,s) :=
        ContinuousAt.comp (f := fun z : G × J => z.1) (x := (0, s)) pc hfst
      have hpair : ContinuousAt (fun z : G × J => (p z.1, z.2)) (0,s) := hpc.prodMk hsnd
      have hval : ContinuousAt (fun z : G × J => p z.1 z.2) (0,s) :=
        hj.continuousAt.comp hpair
      have hsub : ContinuousAt (fun z : G × J => (z.2 : ℝ)) (0,s) :=
        continuous_subtype_val.continuousAt.comp hsnd
      exact hsub.prodMk hval
    have ht : Tendsto (fun z : G × J => ((z.2 : ℝ), p z.1 z.2))
        (𝓝 (0,s)) (𝓝 ((s : ℝ), (0 : G))) := by simpa [hp] using hc.tendsto
    exact ht.eventually (good s)
  refine ⟨ev ∘ p, by simp [hp], ?_⟩
  filter_upwards [hsol,tubeP] with y hy hg
  obtain ⟨hs,_,_,dr,du⟩ := hy
  refine ⟨ev.contDiff.comp_contDiffAt y hs, fun u w => ?_⟩
  have hh (s) (hs : s ∈ Icc (0 : ℝ) 1) : DataAt b a (run (p y) s) ∧
      (mix b s (run (p y) s)).IsInvertible := by
    simpa [run,clamp,projIcc_of_mem zero_le_one hs] using hg ⟨s,hs⟩
  have he := conserve h₀ (run (p y)) (run (fderiv ℝ p y u)) (run (fderiv ℝ p y w))
    (runCont _) (runCont _) (runCont _) hh dr (du u).2 (du w).2
  rw [(du u).1, (du w).1] at he
  rw [(ev.hasFDerivAt.comp y (hs.differentiableAt (by simp)).hasFDerivAt).fderiv]
  exact he

-- A translated Liouville primitive has exactly the required first jet.
def pull (B : Two F) (g : G → F) (x : G) : Two G :=
  ((ContinuousLinearMap.compL ℝ G F ℝ).flip (fderiv ℝ g x)).comp
    (B.comp (fderiv ℝ g x))

def theta (B : Two F) (g : G → F) (x : G) : DualR G :=
  (B (g x - g 0)).comp (fderiv ℝ g x)

def correction (B : Two F) (g : G → F) (x : G) : DualR G :=
  (2 : ℝ)⁻¹ • (pull B g 0 x - theta B g x)

variable {g : G → F} {B : Two F}

omit [CompleteSpace G] in
private lemma pullSmooth (h : ContDiffAt ℝ ∞ g x) (B : Two F) :
    ContDiffAt ℝ ∞ (pull B g) x := by
  have hd := h.fderiv_right (m := ∞) (by simp)
  exact ((ContinuousLinearMap.compL ℝ G F ℝ).flip.contDiff.comp_contDiffAt x hd).clm_comp
    ((contDiffAt_const (c := B)).clm_comp hd)

omit [CompleteSpace G] in
private lemma thetaSmooth (h : ContDiffAt ℝ ∞ g x) (B : Two F) :
    ContDiffAt ℝ ∞ (theta B g) x :=
  (B.contDiff.comp_contDiffAt x (h.sub (contDiffAt_const (c := g 0)))).clm_comp
    (h.fderiv_right (by simp))

omit [CompleteSpace G] in
private lemma dPull (h : ContDiffAt ℝ ∞ g x) (B : Two F) (v u w : G) :
    fderiv ℝ (pull B g) x v u w =
      B (fderiv ℝ (fderiv ℝ g) x v u) (fderiv ℝ g x w) +
      B (fderiv ℝ g x u) (fderiv ℝ (fderiv ℝ g) x v w) := by
  have hd := ((h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hu := hd.clm_apply (hasFDerivAt_const u x)
  have hw := hd.clm_apply (hasFDerivAt_const w x)
  have hp := (((pullSmooth h B).differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hasFDerivAt_const u x)).clm_apply (hasFDerivAt_const w x)
  have he := hp.unique ((B.hasFDerivAt.comp x hu).clm_apply hw)
  simpa [add_comm] using DFunLike.congr_fun he v

omit [CompleteSpace G] in
private lemma dCorrection (h : ContDiffAt ℝ ∞ g x) (B : Two F) (u w : G) :
    fderiv ℝ (correction B g) x u w = (2 : ℝ)⁻¹ *
      (pull B g 0 u w - (pull B g x u w +
        B (g x - g 0) (fderiv ℝ (fderiv ℝ g) x u w))) := by
  have hd := ((h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have he := (B.hasFDerivAt.comp x
    ((h.differentiableAt (by simp)).hasFDerivAt.sub_const (g 0))).clm_comp hd
  have hc := ((pull B g 0).hasFDerivAt.sub he).const_smul (2 : ℝ)⁻¹
  have heq := DFunLike.congr_fun (DFunLike.congr_fun hc.fderiv u) w
  change fderiv ℝ (correction B g) x u w = _ at heq
  rw [heq]
  simp [pull, add_comm]

private lemma pullData (sk : ∀ u w, B u w = -B w u) (h : ContDiffAt ℝ ∞ g x) :
    DataAt (pull B g) (correction B g) x := by
  have sym := h.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top)
  have alt (y u w : G) : pull B g y u w = -pull B g y w u := sk _ _
  refine ⟨pullSmooth h B, (contDiffAt_const (c := (2 : ℝ)⁻¹)).smul
    ((pull B g 0).contDiff.contDiffAt.sub (thetaSmooth h B)), alt x, ?_, ?_⟩
  · intro v u w
    rw [dPull h, dPull h, dPull h, sym u v, sym w v, sym w u,
      sk (fderiv ℝ g x u) (fderiv ℝ (fderiv ℝ g) x v w)]
    ring
  · intro u w
    rw [dCorrection h, dCorrection h, sym w u, alt 0 w u, alt x w u]
    ring

omit [CompleteSpace G] in
private lemma invertibleOfInj [FiniteDimensional ℝ G] [FiniteDimensional ℝ F]
    (L : G →L[ℝ] F) (hd : Module.finrank ℝ G = Module.finrank ℝ F)
    (h : ∀ u, L u = 0 → u = 0) : L.IsInvertible := by
  have hi : Injective L := fun u w he => sub_eq_zero.mp
    (h _ (by rw [map_sub, he, sub_self]))
  exact ⟨(L.toLinearMap.linearEquivOfInjective hi hd).toContinuousLinearEquiv, rfl⟩

private lemma stdRadical {u : E} (h : ∀ w, standardForm u w = 0) : u = 0 := by
  have hz := h (-u.2, u.1)
  simp only [standardForm, Pi.neg_apply, mul_neg, sub_neg_eq_add, ← sq] at hz
  have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => add_nonneg
    (sq_nonneg (u.1 i)) (sq_nonneg (u.2 i)))).mp hz
  apply Prod.ext <;> funext i <;> change _ = (0 : ℝ) <;>
    nlinarith [hh i (Finset.mem_univ i), sq_nonneg (u.1 i), sq_nonneg (u.2 i)]

private lemma flatten {l : E → F} (sk : ∀ u w, B u w = -B w u)
    (h : ∀ᶠ y in 𝓝 (0 : E), ContDiffAt ℝ ∞ l y)
    (hn : ∀ u w, B (fderiv ℝ l 0 u) (fderiv ℝ l 0 w) = standardForm u w) :
    ∃ m : E → E, m 0 = 0 ∧ ∀ᶠ y in 𝓝 (0 : E), ContDiffAt ℝ ∞ m y ∧
      ∀ u w, B (fderiv ℝ (l ∘ m) y u) (fderiv ℝ (l ∘ m) y w) = standardForm u w := by
  have hi : (pull B l 0).IsInvertible := by
    apply invertibleOfInj
    · rw [← (LinearMap.toContinuousLinearMap :
        (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] DualR E).finrank_eq, Module.finrank_linearMap_self]
    · intro u hu
      apply stdRadical
      intro w
      rw [← hn]
      exact DFunLike.congr_fun hu w
  have hc : correction B l 0 = 0 := by simp [correction, theta]
  have hd : fderiv ℝ (correction B l) 0 = 0 := by
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro w
    simp [dCorrection h.self_of_nhds]
  obtain ⟨m,hm,hs⟩ := moser (h.mono fun _ hy => pullData sk hy) hi hc hd
  have ht : Tendsto m (𝓝 0) (𝓝 0) := by simpa [hm] using hs.self_of_nhds.1.continuousAt.tendsto
  refine ⟨m,hm,?_⟩
  filter_upwards [hs,ht.eventually h] with y hy hl
  refine ⟨hy.1, fun u w => ?_⟩
  rw [fderiv_comp y (hl.differentiableAt (by simp)) (hy.1.differentiableAt (by simp)), ← hn]
  exact hy.2 u w

open scoped ComplexConjugate
abbrev H (n : ℕ) := EuclideanSpace ℂ (Fin n)
variable {n : ℕ}

def area : Two (H n) :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ
    (fun u v : H n => (inner ℂ u v).im)
    (by intros; simp)
    (by
      intro r u v
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r u, inner_smul_real_left]
      exact Complex.smul_im _ _)
    (by intros; simp)
    (by
      intro r u v
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r v, inner_smul_real_right]
      exact Complex.smul_im _ _)) 1 (by
        intro u v
        rw [one_mul, Real.norm_eq_abs]
        exact (Complex.abs_im_le_norm _).trans (norm_inner_le_norm _ _))

private lemma areaSkew (u v : H n) : area u v = -area v u :=
  inner_im_symm (𝕜 := ℂ) u v

def hor (q : H n) : H n →L[ℂ] H n :=
  ContinuousLinearMap.id ℂ _ - (innerSL ℂ q).smulRight q

private lemma horEq (q u : H n) : hor q u = u - inner ℂ q u • q := rfl

private lemma horZero {q : H n} (hq : inner ℂ q q = 1) : hor q q = 0 := by
  rw [horEq,hq,one_smul,sub_self]

private lemma horPair {q : H n} (hq : inner ℂ q q = 1) (u w : H n) :
    inner ℂ (hor q u) (hor q w) =
      inner ℂ u w - conj (inner ℂ q u) * inner ℂ q w := by
  rw [horEq,horEq,inner_sub_left,inner_sub_right,inner_sub_right,
    inner_smul_right,inner_smul_left,inner_smul_right,inner_smul_left,hq,
    ← inner_conj_symm (𝕜 := ℂ) u q]
  ring

private lemma unitArea {l : G → H n} (hl : DifferentiableAt ℝ l x)
    (hu : ∀ᶠ y in 𝓝 x, inner ℂ (l y) (l y) = 1) (u w : G) :
    area (fderiv ℝ l x u) (fderiv ℝ l x w) =
      area (hor (l x) (fderiv ℝ l x u)) (hor (l x) (fderiv ℝ l x w)) := by
  have ht (v : G) : (inner ℂ (l x) (fderiv ℝ l x v)).re = 0 := by
    have h : (fun y => inner ℂ (l y) (l y)) =ᶠ[𝓝 x] fun _ => 1 := hu
    have he := DFunLike.congr_fun (h.fderiv_eq (𝕜 := ℝ)) v
    rw [fderiv_inner_apply ℂ hl hl, fderiv_const_apply] at he
    have he2 : inner ℂ (l x) (fderiv ℝ l x v) +
        inner ℂ (fderiv ℝ l x v) (l x) = 0 := by
      simpa using he
    have hr := congrArg Complex.re he2
    simp only [Complex.add_re, Complex.zero_re] at hr
    have hcomm : (inner ℂ (fderiv ℝ l x v) (l x)).re =
        (inner ℂ (l x) (fderiv ℝ l x v)).re := by
      rw [← inner_conj_symm (𝕜 := ℂ) (fderiv ℝ l x v) (l x)]
      exact Complex.conj_re _
    linarith
  change (inner ℂ (fderiv ℝ l x u) (fderiv ℝ l x w)).im =
    (inner ℂ (hor (l x) (fderiv ℝ l x u)) (hor (l x) (fderiv ℝ l x w))).im
  rw [horPair hu.self_of_nhds, Complex.sub_im, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, ht, ht]
  ring

-- Only the line is significant. The derivative of a change of phase
-- disappears after horizontal projection.
private lemma phase {l k : G → H n} (hl : DifferentiableAt ℝ l x)
    (hk : DifferentiableAt ℝ k x)
    (hp : ∀ᶠ y in 𝓝 x, inner ℂ (l y) (l y) = 1 ∧ inner ℂ (k y) (k y) = 1 ∧
      ∃ c : ℂ, k y = c • l y) (u w : G) :
    area (fderiv ℝ k x u) (fderiv ℝ k x w) =
      area (fderiv ℝ l x u) (fderiv ℝ l x w) := by
  let c := fun y => inner ℂ (l y) (k y)
  have he : k =ᶠ[𝓝 x] c • l := by
    filter_upwards [hp] with y hy
    obtain ⟨a,ha⟩ := hy.2.2
    have hc : c y = a := by
      rw [show c y = inner ℂ (l y) (k y) from rfl, ha, inner_smul_right, hy.1, mul_one]
    change k y = c y • l y
    rw [hc, ha]
  have hl1 := hp.self_of_nhds.1
  have hk1 := hp.self_of_nhds.2.1
  have ex : k x = c x • l x := he.self_of_nhds
  have hc : conj (c x) * c x = 1 := by
    rw [ex,inner_smul_left,inner_smul_right,hl1,mul_one] at hk1
    exact hk1
  have hh : hor (k x) = hor (l x) := by
    apply ContinuousLinearMap.ext
    intro v
    rw [ex,horEq,horEq,inner_smul_left,smul_smul,mul_right_comm,hc,one_mul]
  have d := ((hl.inner ℂ hk).hasFDerivAt.smul hl.hasFDerivAt).congr_of_eventuallyEq he
  have hd (v : G) : hor (l x) (fderiv ℝ k x v) = c x • hor (l x) (fderiv ℝ l x v) := by
    rw [d.fderiv]
    simp [horZero hl1,c]
  rw [unitArea hk (hp.mono fun _ h => h.2.1), unitArea hl (hp.mono fun _ h => h.1),
    hh, hd, hd]
  let U := hor (l x) (fderiv ℝ l x u)
  let W := hor (l x) (fderiv ℝ l x w)
  change (inner ℂ (c x • U) (c x • W)).im = (inner ℂ U W).im
  rw [inner_smul_left,inner_smul_right,← mul_assoc,hc,one_mul]

def complexify : E ≃ₗ[ℝ] H 3 where
  toFun x := WithLp.toLp 2 (fun i => ⟨x.1 i,x.2 i⟩)
  invFun z := (fun i => (z i).re, fun i => (z i).im)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := by
    apply PiLp.ext
    intro i
    change (⟨r * x.1 i, r * x.2 i⟩ : ℂ) = (r : ℂ) * (⟨x.1 i, x.2 i⟩ : ℂ)
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

private lemma complexifyArea (u w : E) : area (complexify u) (complexify w) = standardForm u w := by
  change (inner ℂ (complexify u) (complexify w)).im = _
  rw [PiLp.inner_apply, Complex.im_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [RCLike.inner_apply', Complex.mul_im, Complex.conj_re, Complex.conj_im]
  have hu : (complexify u).ofLp i = (⟨u.1 i, u.2 i⟩ : ℂ) := rfl
  have hw : (complexify w).ofLp i = (⟨w.1 i, w.2 i⟩ : ℂ) := rfl
  rw [hu, hw]
  ring

-- Orthonormalize in the image of the horizontal derivative.
private lemma frame (T : V →L[ℂ] H n) (ht : Injective T) :
    ∃ L : E ≃L[ℝ] V, ∀ u w, area (T (L u)) (T (L w)) = standardForm u w := by
  let R := LinearMap.range T.toLinearMap
  let A : V ≃ₗ[ℂ] R := LinearEquiv.ofInjective T.toLinearMap ht
  have dim : Module.finrank ℂ R = 3 := by
    rw [← A.finrank_eq]
    simp [V]
  let U : R ≃ₗᵢ[ℂ] H 3 := ((stdOrthonormalBasis ℂ R).reindex (finCongr dim)).repr
  let L := (complexify.trans ((U.symm.toLinearEquiv.trans A.symm).restrictScalars ℝ))
  refine ⟨L.toContinuousLinearEquiv, fun u w => ?_⟩
  have he (v : E) : T (L v) = (U.symm (complexify v) : H n) :=
    congrArg Subtype.val (A.apply_symm_apply _)
  have hin : inner ℂ (U.symm (complexify u) : H n) (U.symm (complexify w) : H n) =
      inner ℂ (complexify u) (complexify w) := by
    rw [inner_eq_sum_norm_sq_div_four, inner_eq_sum_norm_sq_div_four]
    have hnorm (z : H 3) : ‖(U.symm z : H n)‖ = ‖z‖ :=
      (Submodule.norm_coe (U.symm z)).trans (U.symm.norm_map z)
    simp only [← Submodule.coe_add, ← Submodule.coe_sub, ← Submodule.coe_smul,
      ← map_add, ← map_sub, ← map_smul, hnorm]
  change (inner ℂ (T (L u)) (T (L w))).im = _
  rw [he, he, hin]
  exact complexifyArea u w

def scale (z : H n) := (‖z‖ : ℂ)⁻¹
def unitVec (z : H n) := scale z • z

private lemma unitOne {z : H n} (hz : z ≠ 0) : inner ℂ (unitVec z) (unitVec z) = 1 := by
  have hn := norm_ne_zero_iff.mpr hz
  rw [inner_self_eq_norm_sq_to_K]
  simp [unitVec,scale,norm_smul, hn]

private lemma scaleSmooth {z : H n} (hz : z ≠ 0) : ContDiffAt ℝ ∞ scale z :=
  (Complex.ofRealCLM.contDiff.comp_contDiffAt z (contDiffAt_norm ℂ hz)).inv
    (by simp [hz])

-- In an affine gauge, the distinguished coordinate is constantly one.
-- Consequently a derivative parallel to the lift must vanish.
private lemma normalize {z : V} {r : V → H n} {i : Fin n}
    (hr : DifferentiableAt ℂ r z) (hi : Injective (fderiv ℂ r z))
    (hc : ∀ᶠ y in 𝓝 z, r y i = 1) :
    ∃ L : E ≃L[ℝ] V, ∀ u w,
      area (fderiv ℝ (unitVec ∘ r) z (L u)) (fderiv ℝ (unitVec ∘ r) z (L w)) =
        standardForm u w := by
  have nz (y) (hy : r y i = 1) : r y ≠ 0 := by
    intro h
    rw [h] at hy
    exact zero_ne_one hy
  have h0 := nz z hc.self_of_nhds
  let q := unitVec (r z)
  have hq := unitOne h0
  have hs : scale (r z) ≠ 0 := by simp [scale,h0]
  have kill : hor q (r z) = 0 := by
    have h : hor q (scale (r z) • r z) = 0 := horZero hq
    rw [map_smul] at h
    exact (smul_eq_zero.mp h).resolve_left hs
  let T := scale (r z) • (hor q).comp (fderiv ℂ r z)
  have hi0 (v : V) : fderiv ℂ r z v i = 0 := by
    let pr := (ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℂ] ℂ).comp
      (EuclideanSpace.equiv (Fin n) ℂ).toContinuousLinearMap
    have he : pr ∘ r =ᶠ[𝓝 z] fun _ => 1 := hc
    exact DFunLike.congr_fun ((pr.hasFDerivAt.comp z hr.hasFDerivAt).unique
      ((hasFDerivAt_const (1 : ℂ) z).congr_of_eventuallyEq he)) v
  have inj : Injective T := by
    suffices h : ∀ v, T v = 0 → v = 0 from
      fun u w he => sub_eq_zero.mp (h (u-w) (by rw [map_sub,he,sub_self]))
    intro v hv
    have hv' := (smul_eq_zero.mp (show scale (r z) • hor q (fderiv ℂ r z v) = 0 from hv)).resolve_left hs
    rw [horEq,sub_eq_zero] at hv'
    have hqi : q i ≠ 0 := by
      change scale (r z) * r z i ≠ 0
      rwa [hc.self_of_nhds,mul_one]
    have hz := hi0 v
    rw [hv'] at hz
    have hz' := (mul_eq_zero.mp (show inner ℂ q (fderiv ℂ r z v) * q i = 0 from hz)).resolve_right hqi
    apply hi
    rw [map_zero,hv',hz',zero_smul]
  obtain ⟨L,hL⟩ := frame T inj
  have dr := hr.hasFDerivAt.restrictScalars ℝ
  have ds := ((scaleSmooth h0).differentiableAt (by simp)).hasFDerivAt.comp z dr
  have dl := ds.smul dr
  have hd (v : V) : hor q (fderiv ℝ (unitVec ∘ r) z v) = T v := by
    change hor q (fderiv ℝ ((scale ∘ r) • r) z v) = _
    rw [dl.fderiv]
    simp [kill,T]
  have one : ∀ᶠ y in 𝓝 z, inner ℂ ((unitVec ∘ r) y) ((unitVec ∘ r) y) = 1 :=
    hc.mono fun y hy => unitOne (nz y hy)
  refine ⟨L,fun u w => ?_⟩
  rw [unitArea (l := unitVec ∘ r) dl.differentiableAt one]
  exact (congrArg₂ (fun v v' => area v v') (hd (L u)) (hd (L w))).trans (hL u w)

-- Parametrizations take standard real coordinates to the old complex chart.
private lemma parametrization {z : V} {r : V → H n}
    (hr : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ r y)
    (hn : ∃ L : E ≃L[ℝ] V, ∀ u w, area (fderiv ℝ r z (L u))
      (fderiv ℝ r z (L w)) = standardForm u w) :
    ∃ d : OpenPartialHomeomorph E V, 0 ∈ d.source ∧ d 0 = z ∧
      ∀ᶠ y in 𝓝 (0 : E), ContDiffAt ℝ ∞ d y ∧ ContDiffAt ℝ ∞ d.symm (d y) ∧
        ∀ u w, area (fderiv ℝ (r ∘ d) y u) (fderiv ℝ (r ∘ d) y w) = standardForm u w := by
  obtain ⟨L,hL⟩ := hn
  let j := fun x => z + L x
  have hj : ContDiff ℝ ∞ j := (contDiff_const (c := z)).add L.contDiff
  have j0 : j 0 = z := by simp [j]
  have jt : Tendsto j (𝓝 0) (𝓝 z) := hj.continuous.tendsto' 0 z j0
  have hl : ∀ᶠ y in 𝓝 (0 : E), ContDiffAt ℝ ∞ (r ∘ j) y :=
    (jt.eventually hr).mono fun y hy => hy.comp y hj.contDiffAt
  have dn : ∀ u w, area (fderiv ℝ (r ∘ j) 0 u)
      (fderiv ℝ (r ∘ j) 0 w) = standardForm u w := by
    have dj : HasFDerivAt j (L : E →L[ℝ] V) 0 := L.hasFDerivAt.const_add z
    have h : ContDiffAt ℝ ∞ r (j 0) := by rw [j0]; exact hr.self_of_nhds
    rw [((h.differentiableAt (by simp)).hasFDerivAt.comp 0 dj).fderiv, j0]
    exact hL
  obtain ⟨m,hm,hs⟩ := flatten areaSkew hl dn
  let d := j ∘ m
  have dz : d 0 = z := by simp [d,hm,j0]
  have hd : ∀ᶠ y in 𝓝 (0 : E), ContDiffAt ℝ ∞ d y :=
    hs.mono fun y hy => hj.comp_contDiffAt y hy.1
  have dt : Tendsto d (𝓝 0) (𝓝 z) := by
    simpa only [dz] using hd.self_of_nhds.continuousAt.tendsto
  have di : (fderiv ℝ d 0).IsInvertible := by
    apply invertibleOfInj _ L.toLinearEquiv.finrank_eq
    intro u hu
    apply stdRadical
    intro w
    have h : area (fderiv ℝ (r ∘ d) 0 u) (fderiv ℝ (r ∘ d) 0 w) = standardForm u w :=
      hs.self_of_nhds.2 u w
    rw [fderiv_comp 0 ((dt.eventually hr).self_of_nhds.differentiableAt (by simp))
      (hd.self_of_nhds.differentiableAt (by simp))] at h
    simpa [hu] using h.symm
  obtain ⟨e,he,he₀,he'⟩ := localMap hd di
  refine ⟨e,he₀,(congrFun he 0).trans dz,?_⟩
  filter_upwards [hd,hs,hd.self_of_nhds.continuousAt.tendsto.eventually he'] with y hy hm' hi
  rw [he]
  exact ⟨hy,hi,hm'.2⟩

variable {X : Type} [TopologicalSpace X] [ChartedSpace V X]

structure Patch (p : X → H n) where
  old : OpenPartialHomeomorph X V
  mem : old ∈ atlas V X
  param : OpenPartialHomeomorph E V
  chart : OpenPartialHomeomorph X E
  forward : (⇑chart) = param.symm ∘ old
  back : (⇑chart.symm) = old.symm ∘ param
  src : ∀ x ∈ chart.source, x ∈ old.source ∧ ContDiffAt ℝ ∞ param.symm (old x)
  tgt : ∀ y ∈ chart.target, param y ∈ old.target ∧ ContDiffAt ℝ ∞ param y
  lift : E → H n
  smooth : ∀ y ∈ chart.target, ContDiffAt ℝ ∞ lift y
  unit : ∀ y ∈ chart.target, inner ℂ (lift y) (lift y) = 1
  line : ∀ y ∈ chart.target, ∃ a : ℂ, a ≠ 0 ∧ lift y = a • p (chart.symm y)
  flat : ∀ y ∈ chart.target, ∀ u w,
    area (fderiv ℝ lift y u) (fderiv ℝ lift y w) = standardForm u w

private lemma patches (hp : IsProjective X) :
    ∃ n, ∃ p : X → H n, ∀ x : X, ∃ P : Patch p, x ∈ P.chart.source := by
  obtain ⟨N,p,hp,_,hc⟩ := hp
  let n := N + 1
  let A := (EuclideanSpace.equiv (Fin n) ℂ).symm
  refine ⟨n,A ∘ p,fun x => ?_⟩
  let e := chartAt V x
  let z := e x
  have hx : x ∈ e.source := mem_chart_source V x
  have hzx : e.symm z = x := e.left_inv hx
  obtain ⟨i,hi⟩ : ∃ i, p x i ≠ 0 := by
    by_contra! h
    exact hp x (funext h)
  let U := {y ∈ e.target | p (e.symm y) i ≠ 0}
  let g := fun y => (p (e.symm y) i)⁻¹ • p (e.symm y)
  let r := A ∘ g
  obtain ⟨ho,hg,hj⟩ := hc e (chart_mem_atlas V x) i
  have hz : z ∈ U := ⟨e.map_source hx,by rwa [hzx]⟩
  have hU : U ∈ 𝓝 z := ho.mem_nhds hz
  have hs (y) (hy : y ∈ U) : ContDiffAt ℂ ω r y :=
    A.contDiff.comp_contDiffAt y (hg.contDiffAt (ho.mem_nhds hy))
  have one (y) (hy : y ∈ U) : r y i = 1 := inv_mul_cancel₀ hy.2
  have nz (y) (hy : y ∈ U) : r y ≠ 0 := by
    intro he
    have h := one y hy
    rw [he] at h
    exact zero_ne_one h
  have smooth (y) (hy : y ∈ U) : ContDiffAt ℝ ∞ (unitVec ∘ r) y := by
    have hr : ContDiffAt ℝ ∞ r y := ((hs y hy).restrict_scalars ℝ).of_le (by simp)
    exact ((scaleSmooth (nz y hy)).comp y hr).smul hr
  have inj : Injective (fderiv ℂ r z) := by
    have dg := (hg.contDiffAt hU).differentiableAt (by simp)
    change Injective (fderiv ℂ (A ∘ g) z)
    rw [(A.hasFDerivAt.comp z dg.hasFDerivAt).fderiv]
    exact A.injective.comp (hj z hz)
  have hnorm := normalize ((hs z hz).differentiableAt (by simp)) inj
    (i := i) (by filter_upwards [hU] with y hy using one y hy)
  obtain ⟨d,h0,hd,hd'⟩ := parametrization (r := unitVec ∘ r)
    (by filter_upwards [hU] with y hy using smooth y hy) hnorm
  have dt : Tendsto d (𝓝 0) (𝓝 z) := by
    simpa only [hd] using (d.continuousAt h0).tendsto
  let S₀ := {y | ContDiffAt ℝ ∞ d y ∧ ContDiffAt ℝ ∞ d.symm (d y) ∧
    ∀ u w, area (fderiv ℝ ((unitVec ∘ r) ∘ d) y u)
      (fderiv ℝ ((unitVec ∘ r) ∘ d) y w) = standardForm u w}
  have hnear : S₀ ∩ d ⁻¹' U ∈ 𝓝 (0 : E) := inter_mem hd' (dt hU)
  obtain ⟨S,hS,oS,hS0⟩ := mem_nhds_iff.mp hnear
  let c := e.trans (d.restrOpen S oS).symm
  have ct (y) (hy : y ∈ c.target) : (y ∈ d.source ∧ y ∈ S) ∧ d y ∈ e.target := hy
  have hs' (y) (hy : y ∈ c.target) : y ∈ S₀ ∧ d y ∈ U := hS (ct y hy).1.2
  have cs (w) (hw : w ∈ c.source) : w ∈ e.source ∧ ContDiffAt ℝ ∞ d.symm (e w) := by
    have hm := hs' (c w) (c.map_source hw)
    have hwd : e w ∈ d.target := hw.2.1
    have hh : d (c w) = e w := d.right_inv hwd
    exact ⟨hw.1, by simpa only [hh] using hm.1.2.1⟩
  have line (y) (hy : y ∈ c.target) :
      ∃ a : ℂ, a ≠ 0 ∧ unitVec (r (d y)) = a • (A ∘ p) (c.symm y) := by
    have hu : d y ∈ U := (hs' y hy).2
    refine ⟨scale (r (d y)) * (p (e.symm (d y)) i)⁻¹,
      mul_ne_zero (by simp [scale,nz _ hu]) (inv_ne_zero hu.2), ?_⟩
    unfold unitVec
    rw [mul_smul]
    exact congrArg (fun v => scale (r (d y)) • v) (map_smul A _ _)
  refine ⟨⟨e,chart_mem_atlas V x,d,c,rfl,rfl,cs,
    fun y hy => ⟨(ct y hy).2,(hs' y hy).1.1⟩, (unitVec ∘ r) ∘ d,
    fun y hy => (smooth _ (hs' y hy).2).comp y (hs' y hy).1.1,
    fun y hy => unitOne (nz _ (hs' y hy).2), line, fun y hy => (hs' y hy).1.2.2⟩, ?_⟩
  change x ∈ c.source
  have hdz : d.symm z = 0 := by simpa only [hd] using d.left_inv h0
  have hzt : z ∈ d.target := by simpa only [hd] using d.map_source h0
  change x ∈ e.source ∧ z ∈ d.target ∩ d.symm ⁻¹' S
  exact ⟨hx,hzt,show d.symm z ∈ S by rwa [hdz]⟩

variable [IsManifold 𝓘(ℂ, V) ω X] {p : X → H n}

private lemma transition (P Q : Patch p) {y : E}
    (hy : y ∈ P.chart.target) (hx : P.chart.symm y ∈ Q.chart.source) :
    ContDiffAt ℝ ∞ (Q.chart ∘ P.chart.symm) y := by
  obtain ⟨ht,hd⟩ := P.tgt y hy
  obtain ⟨hs,he⟩ := Q.src _ hx
  rw [P.back] at hs he
  have hm := (contDiffGroupoid ω 𝓘(ℂ, V)).compatible P.mem Q.mem
  have hc : ContDiffOn ℂ ω (Q.old ∘ P.old.symm)
      ((P.old.symm.trans Q.old).source ∩ range (id : V → V)) := hm.1
  have ho : (P.old.symm.trans Q.old).source ∈ 𝓝 (P.param y) :=
    (P.old.symm.trans Q.old).open_source.mem_nhds ⟨ht,hs⟩
  rw [range_id,inter_univ] at hc
  have h : ContDiffAt ℝ ∞ (Q.old ∘ P.old.symm) (P.param y) :=
    ((hc.contDiffAt ho).restrict_scalars ℝ).of_le (by simp)
  rw [Q.forward,P.back]
  exact he.comp (f := (Q.old ∘ P.old.symm) ∘ P.param) y (h.comp y hd)

private lemma symplectic (P Q : Patch p) {y : E}
    (hy : y ∈ P.chart.target) (hx : P.chart.symm y ∈ Q.chart.source) (u w : E) :
    let L := fderiv ℝ (Q.chart ∘ P.chart.symm) y
    standardForm (L u) (L w) = standardForm u w := by
  let T := Q.chart ∘ P.chart.symm
  have ht : DifferentiableAt ℝ T y := (transition P Q hy hx).differentiableAt (by simp)
  have hq : T y ∈ Q.chart.target := Q.chart.map_source hx
  have hl := (P.smooth y hy).differentiableAt (by simp)
  have hk : DifferentiableAt ℝ Q.lift (T y) := (Q.smooth _ hq).differentiableAt (by simp)
  have hp : ∀ᶠ z in 𝓝 y, inner ℂ (P.lift z) (P.lift z) = 1 ∧
      inner ℂ (Q.lift (T z)) (Q.lift (T z)) = 1 ∧ ∃ c : ℂ, Q.lift (T z) = c • P.lift z := by
    filter_upwards [P.chart.open_target.mem_nhds hy,
      (P.chart.continuousAt_symm hy).preimage_mem_nhds (Q.chart.open_source.mem_nhds hx)]
      with z hz h
    have h' : P.chart.symm z ∈ Q.chart.source := h
    have hz' : T z ∈ Q.chart.target := Q.chart.map_source h'
    obtain ⟨a,ha,ea⟩ := P.line z hz
    obtain ⟨b,_,eb⟩ := Q.line _ hz'
    have he : Q.chart.symm (T z) = P.chart.symm z := Q.chart.left_inv h'
    refine ⟨P.unit _ hz,Q.unit _ hz',b / a,?_⟩
    rw [eb,he,ea,smul_smul,div_mul_cancel₀ _ ha]
  have he := phase (k := Q.lift ∘ T) hl (hk.comp y ht) hp u w
  rw [fderiv_comp y hk ht, P.flat y hy] at he
  exact (Q.flat (T y) hq (fderiv ℝ T y u) (fderiv ℝ T y w)).symm.trans he

theorem atlasExists (hp : IsProjective X) :
    ∃ _ : ChartedSpace E X, IsManifold 𝓘(ℝ, E) ∞ X ∧ DarbouxAtlas X := by
  obtain ⟨n,p,h⟩ := patches hp
  choose P hP using h
  letI : ChartedSpace E X := {
    atlas := range (fun x => (P x).chart)
    chartAt := fun x => (P x).chart
    mem_chart_source := hP
    chart_mem_atlas := fun x => ⟨x,rfl⟩ }
  refine ⟨inferInstance,?_,?_⟩
  · apply isManifold_of_contDiffOn
    rintro _ _ ⟨x,rfl⟩ ⟨w,rfl⟩ y hy
    exact (transition (P x) (P w) hy.1.1 hy.1.2).contDiffWithinAt
  · rintro _ ⟨x,rfl⟩ _ ⟨w,rfl⟩ y hy hx
    exact symplectic (P x) (P w) hy hx

end OMA.Darboux

theorem OMA.solution : OMA.R_mo_272874_R1.H1 := by
  intro A _ h
  obtain ⟨X,top,ch,man,hp,hr⟩ := h
  obtain ⟨realCharts,hm,hd⟩ := OMA.Darboux.atlasExists hp
  exact ⟨X,top,realCharts,hm,hd,hr⟩

end
