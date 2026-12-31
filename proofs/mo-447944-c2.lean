import OMAStatements.S_mo_447944_c2

open Filter Metric Set OMA.S_mo_447944_c2
open scoped Topology Manifold

namespace DiscDetection

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

lemma zero_mem : (0 : ℂ) ∈ disc := mem_ball_self one_pos

lemma rot_mem {c z : ℂ} (hc : ‖c‖ = 1) (hz : z ∈ disc) : c * z ∈ disc := by
  rw [mem_ball_zero_iff, norm_mul, hc, one_mul]
  exact mem_ball_zero_iff.mp hz

def origin : disc := ⟨0, zero_mem⟩

/-- 仅使用函数在开圆盘上的限制。 -/
noncomputable def plane (F : C(disc, disc)) : ℂ → ℂ :=
  Function.extend (fun z : disc => (z : ℂ)) (fun z => (F z : ℂ)) id

lemma plane_apply (F : C(disc, disc)) (z : disc) : plane F z = (F z : ℂ) :=
  Subtype.val_injective.extend_apply _ _ _

lemma plane_maps (F : C(disc, disc)) : MapsTo (plane F) disc disc := by
  intro z hz
  rw [plane_apply F ⟨z, hz⟩]
  exact (F ⟨z, hz⟩).property

lemma plane_zero {F : C(disc, disc)} (hF : F origin = origin) : plane F 0 = 0 :=
  (plane_apply F origin).trans (congrArg Subtype.val hF)

lemma plane_cont (F : C(disc, disc)) : ContinuousOn (plane F) disc := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h : disc.domRestrict (plane F) = fun z : disc => (F z : ℂ) := funext (plane_apply F)
  rw [h]
  exact continuous_subtype_val.comp F.continuous

lemma getLift (P : Uniformization X) (x y : X) (f : X ≃ₜ X) (hy : f x = y) :
    ∃ F : C(disc, disc), F origin = origin ∧ ∀ z : disc, P.p y (F z) = f (P.p x z) := by
  let _ : ContractibleSpace disc :=
    (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, zero_mem⟩
  let _ : LocallyPathConnectedSpace disc := isOpen_ball.locallyPathConnectedSpace
  let g : C(disc, X) := ⟨fun z => f (P.p x z), f.continuous.comp (P.cover x).continuous⟩
  have h : P.p y origin = g origin := by
    change P.p y 0 = f (P.p x 0)
    rw [P.center, P.center, hy]
  obtain ⟨F, ⟨h₀, hF⟩, _⟩ :=
    (P.cover y).existsUnique_continuousMap_lifts g origin origin h
  exact ⟨F, h₀, fun z => congrFun hF z⟩

lemma liftHol (P : Uniformization X) (x y : X) (f : X ≃ₜ X)
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (F : C(disc, disc)) (hF : ∀ z : disc, P.p y (F z) = f (P.p x z)) :
    DifferentiableOn ℂ (plane F) disc := by
  intro z hz
  have he : ∀ w ∈ disc, P.p y (plane F w) = f (P.p x w) := by
    intro w hw
    rw [plane_apply F ⟨w, hw⟩]
    exact hF ⟨w, hw⟩
  obtain ⟨q, hq, hl, _⟩ := P.branch y _ (plane_maps F hz)
  rw [he z hz] at hq
  have hd := hq.comp z ((hf _).comp z (P.hol x z hz))
  have hcont := (plane_cont F).continuousAt (isOpen_ball.mem_nhds hz)
  apply DifferentiableAt.differentiableWithinAt
  apply (hd.differentiableAt).congr_of_eventuallyEq
  filter_upwards [hcont.eventually hl, isOpen_ball.mem_nhds hz] with w hw hw'
  change plane F w = q (f (P.p x w))
  rw [← he w hw', hw]

lemma inverse_lifts (P : Uniformization X) (x y : X) (f : X ≃ₜ X)
    (F G : C(disc, disc)) (hf₀ : F origin = origin) (hg₀ : G origin = origin)
    (hF : ∀ z : disc, P.p y (F z) = f (P.p x z))
    (hG : ∀ z : disc, P.p x (G z) = f.symm (P.p y z)) :
    ∀ z ∈ disc, plane G (plane F z) = z := by
  let _ : ContractibleSpace disc :=
    (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, zero_mem⟩
  have he : (fun z : disc => P.p x z) ∘ (G ∘ F) = (fun z : disc => P.p x z) ∘ id := by
    funext z
    change P.p x (G (F z)) = P.p x z
    rw [hG, hF, f.symm_apply_apply]
  have hi : (G ∘ F) origin = id origin := by
    rw [Function.comp_apply, hf₀, hg₀]; rfl
  have h := (P.cover x).eq_of_comp_eq (G.continuous.comp F.continuous) continuous_id
    he origin hi
  intro z hz
  rw [plane_apply F ⟨z, hz⟩, plane_apply G (F ⟨z, hz⟩)]
  exact congrArg Subtype.val (congrFun h ⟨z, hz⟩)

/-- 对正逆映射分别使用 Schwarz 引理，得到在 1/2 处取等。 -/
lemma rotation {F G : ℂ → ℂ} (hF : DifferentiableOn ℂ F disc)
    (hG : DifferentiableOn ℂ G disc) (mF : MapsTo F disc disc) (mG : MapsTo G disc disc)
    (f₀ : F 0 = 0) (g₀ : G 0 = 0) (hi : ∀ z ∈ disc, G (F z) = z) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ disc, F z = c * z := by
  let a : ℂ := 1 / 2
  have ha : a ∈ disc := by
    rw [mem_ball_zero_iff]
    norm_num [a, norm_div]
  have hn : a ≠ 0 := by norm_num [a]
  have mF' : MapsTo F disc (closedBall 0 1) := mF.mono_right ball_subset_closedBall
  have mG' : MapsTo G disc (closedBall 0 1) := mG.mono_right ball_subset_closedBall
  have hnorm : ‖F a‖ = ‖a‖ := by
    refine le_antisymm (Complex.norm_le_norm_of_mapsTo_ball hF mF' f₀
      (mem_ball_zero_iff.mp ha)) ?_
    have h := Complex.norm_le_norm_of_mapsTo_ball hG mG' g₀ (mem_ball_zero_iff.mp (mF ha))
    rwa [hi a ha] at h
  have hs : ‖dslope F 0 a‖ = (1 : ℝ) / 1 := by
    rw [dslope_of_ne F hn, slope_def_field, f₀, sub_zero, sub_zero, norm_div,
      hnorm, div_self (norm_ne_zero_iff.mpr hn), one_div, inv_one]
  have hm : MapsTo F disc (closedBall (F 0) 1) := by rwa [f₀]
  have h := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hF hm ha hs
  refine ⟨dslope F 0 a, by simpa using hs, ?_⟩
  intro z hz
  simpa only [f₀, sub_zero, zero_add, smul_eq_mul, mul_comm] using h hz

lemma lift_rotation (P : Uniformization X) (x : X) (f : X ≃ₜ X) (hf : Bihol f) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ disc, f (P.p x z) = P.p (f x) (c * z) := by
  obtain ⟨F, h₀, hF⟩ := getLift P x (f x) f rfl
  obtain ⟨G, k₀, hG⟩ := getLift P (f x) x f.symm (f.symm_apply_apply x)
  obtain ⟨c, hc, h⟩ := rotation (liftHol P x (f x) f hf.1 F hF)
    (liftHol P (f x) x f.symm hf.2 G hG) (plane_maps F) (plane_maps G)
    (plane_zero h₀) (plane_zero k₀) (inverse_lifts P x (f x) f F G h₀ k₀ hF hG)
  refine ⟨c, hc, fun z hz => ?_⟩
  rw [← h z hz, plane_apply F ⟨z, hz⟩]
  exact (hF ⟨z, hz⟩).symm

lemma inv_rot {c : ℂ} (hc : ‖c‖ = 1) : ‖c⁻¹‖ = 1 := by
  rw [norm_inv, hc, inv_one]

lemma rot_ne {c : ℂ} (hc : ‖c‖ = 1) : c ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)

lemma inverse_match {P : Uniformization X} {x y : X} {c : ℂ} (h : Matches P x y c) :
    Matches P y x c⁻¹ := by
  have hi := inv_rot h.1
  refine ⟨hi, fun z hz w hw => ?_⟩
  have he := h.2 _ (rot_mem hi hz) _ (rot_mem hi hw)
  rw [mul_inv_cancel_left₀ (rot_ne h.1), mul_inv_cancel_left₀ (rot_ne h.1)] at he
  exact he.symm

/-- 先逐点定义旋转的下降映射，再用源覆盖的局部逆分支写出其局部表达式。 -/
lemma descend_map {P : Uniformization X} {x y : X} {c : ℂ} (h : Matches P x y c) :
    ∃ f : X → X, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f ∧
      ∀ z ∈ disc, f (P.p x z) = P.p y (c * z) := by
  choose r hr hr' using P.onto x
  let f := fun t => P.p y (c * r t)
  have he : ∀ z ∈ disc, f (P.p x z) = P.p y (c * z) :=
    fun z hz => (h.2 _ (hr _) z hz).mp (hr' _)
  refine ⟨f, ?_, he⟩
  intro t
  obtain ⟨z, hz, rfl⟩ := P.onto x t
  obtain ⟨q, hq, hl, hrq⟩ := P.branch x z hz
  have hqz : q (P.p x z) = z := hl.self_of_nhds
  have hin : ∀ᶠ u in 𝓝 (P.p x z), q u ∈ disc :=
    hq.continuousAt.eventually (isOpen_ball.eventually_mem (hqz.symm ▸ hz))
  have hd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w : ℂ => c * w) z :=
    (differentiableAt_const c |>.mul differentiableAt_id).mdifferentiableAt
  have hd' := (P.hol y _ (rot_mem h.1 hz)).comp z hd
  apply (hd'.comp_of_eq _ hq hqz).congr_of_eventuallyEq
  filter_upwards [hin, hrq] with u hu hu'
  change f u = P.p y (c * q u)
  exact (congrArg f hu'.symm).trans (he _ hu)

lemma descend {P : Uniformization X} {x y : X} {c : ℂ} (h : Matches P x y c) :
    ∃ f : X ≃ₜ X, Bihol f ∧ ∀ z ∈ disc, f (P.p x z) = P.p y (c * z) := by
  obtain ⟨f, hf, he⟩ := descend_map h
  obtain ⟨g, hg, he'⟩ := descend_map (inverse_match h)
  have hl : Function.LeftInverse g f := by
    intro t
    obtain ⟨z, hz, rfl⟩ := P.onto x t
    rw [he z hz, he' _ (rot_mem h.1 hz), inv_mul_cancel_left₀ (rot_ne h.1)]
  have hr : Function.RightInverse g f := by
    intro t
    obtain ⟨z, hz, rfl⟩ := P.onto y t
    rw [he' z hz, he _ (rot_mem (inv_rot h.1) hz), mul_inv_cancel_left₀ (rot_ne h.1)]
  let e : X ≃ₜ X := ⟨⟨f, g, hl, hr⟩, hf.continuous, hg.continuous⟩
  exact ⟨e, ⟨hf, hg⟩, he⟩

lemma match_of_formula {P : Uniformization X} {x y : X} {c : ℂ} {f : X ≃ₜ X}
    (hc : ‖c‖ = 1) (he : ∀ z ∈ disc, f (P.p x z) = P.p y (c * z)) :
    Matches P x y c := by
  refine ⟨hc, ?_⟩
  intro z hz w hw
  rw [← he z hz, ← he w hw, f.injective.eq_iff]

lemma reconstruct (P : Uniformization X) (x y : X) (c : ℂ) :
    Matches P x y c ↔ ‖c‖ = 1 ∧
      ∃! f : X ≃ₜ X, Bihol f ∧ ∀ z ∈ disc, f (P.p x z) = P.p y (c * z) := by
  constructor
  · intro hm
    obtain ⟨f, hf, he⟩ := descend hm
    refine ⟨hm.1, f, ⟨hf, he⟩, ?_⟩
    rintro g ⟨_, hg⟩
    ext t
    obtain ⟨z, hz, rfl⟩ := P.onto x t
    exact (hg z hz).trans (he z hz).symm
  · rintro ⟨hc, f, ⟨_, he⟩, _⟩
    exact match_of_formula hc he

lemma lifted_match (P : Uniformization X) (x : X) (f : X ≃ₜ X) (hf : Bihol f) :
    ∃ c, Matches P x (f x) c ∧ ∀ z ∈ disc, f (P.p x z) = P.p (f x) (c * z) := by
  obtain ⟨c, hc, he⟩ := lift_rotation P x f hf
  exact ⟨c, match_of_formula hc he, he⟩

/-- 在圆盘上比较两组拉回的平坦坐标。 -/
def FlatTest (P : Uniformization X) (ω : Differential X) (x y : X)
    (c : ℂ) (A : ℂ → ℂ) : Prop :=
  ∀ z ∈ disc, ∀ᶠ w in 𝓝 z,
    ω.W (P.p y (c * z)) (P.p y (c * w)) = A (ω.W (P.p x z) (P.p x w))

lemma flat_iff {P : Uniformization X} {x y : X} {c : ℂ} {f : X ≃ₜ X}
    (he : ∀ z ∈ disc, f (P.p x z) = P.p y (c * z))
    (ω : Differential X) (A : ℂ → ℂ) :
    FlatLaw ω f A ↔ FlatTest P ω x y c A := by
  constructor
  · intro h z hz
    have ht := (P.hol x z hz).continuousAt.eventually (h (P.p x z))
    filter_upwards [ht, isOpen_ball.mem_nhds hz] with w hw hw'
    rw [← he z hz, ← he w hw']
    exact hw
  · intro h t
    obtain ⟨z, hz, rfl⟩ := P.onto x t
    obtain ⟨q, hq, hl, hr⟩ := P.branch x z hz
    have hqz : q (P.p x z) = z := hl.self_of_nhds
    have ht := hq.continuousAt.tendsto
    rw [hqz] at ht
    filter_upwards [hr, ht.eventually (h z hz), ht.eventually (isOpen_ball.eventually_mem hz)]
      with u hu hv hw
    rw [← he z hz, ← he (q u) hw, hu] at hv
    exact hv

lemma preserves_zeros {ω : Differential X} {f : X ≃ₜ X} {A : ℂ ≃ₗ[ℝ] ℂ}
    (h : FlatLaw ω f A) (t : X) : ZeroAt ω (f t) ↔ ZeroAt ω t := by
  let E := {u | ω.W (f t) (f u) = A (ω.W t u)}
  have hE : E ∈ 𝓝 t := h t
  apply not_congr
  constructor
  · rintro ⟨U, hU, hi⟩
    refine ⟨f ⁻¹' U ∩ E, inter_mem (f.continuous.continuousAt hU) hE, ?_⟩
    rintro a ⟨ha, ea⟩ b ⟨hb, eb⟩ hab
    exact f.injective (hi ha hb (ea.trans ((congrArg A hab).trans eb.symm)))
  · rintro ⟨U, hU, hi⟩
    refine ⟨f '' (U ∩ E), f.isOpenMap.image_mem_nhds (inter_mem hU hE), ?_⟩
    rintro _ ⟨a, ⟨ha, ea⟩, rfl⟩ _ ⟨b, ⟨hb, eb⟩, rfl⟩ hab
    exact congrArg f (hi ha hb (A.injective (ea.symm.trans (hab.trans eb))))

/-- 固定一个局部原函数。重叠区域内的原函数局部相差常数，故在邻近点求导也得到相应的微分系数。 -/
lemma nearby_deriv (P : Uniformization X) (ω : Differential X) (x : X)
    {z : ℂ} (hz : z ∈ disc) :
    ∀ᶠ w in 𝓝 z, HasDerivAt (ω.W (P.p x z) ∘ P.p x) (coeff P ω x w) w := by
  have ho := (P.hol x z hz).continuousAt.eventually (ω.overlap (P.p x z))
  filter_upwards [isOpen_ball.mem_nhds hz, ho] with w hw he
  have hd := ((ω.hol (P.p x w)).self_of_nhds.comp w (P.hol x w hw)).differentiableAt
  apply (hd.hasDerivAt.add_const (ω.W (P.p x z) (P.p x w))).congr_of_eventuallyEq
  filter_upwards [(P.hol x w hw).continuousAt.eventually he] with u hu
  simp only [Function.comp_apply, hu, sub_add_cancel]

lemma rotated_deriv (P : Uniformization X) (ω : Differential X) (y : X)
    {z c : ℂ} (hc : ‖c‖ = 1) (hz : z ∈ disc) :
    ∀ᶠ w in 𝓝 z, HasDerivAt (fun u => ω.W (P.p y (c * z)) (P.p y (c * u)))
      (coeff P ω y (c * w) * c) w := by
  have hcont : ContinuousAt (fun u : ℂ => c * u) z := continuousAt_const.mul continuousAt_id
  filter_upwards [hcont.eventually (nearby_deriv P ω y (rot_mem hc hz))] with w hw
  have hm : HasDerivAt (fun u : ℂ => c * u) c w := by
    simpa using (hasDerivAt_id' w).const_mul c
  exact hw.comp w hm

lemma some_coeff (P : Uniformization X) (ω : Differential X) (x : X) :
    ∃ z ∈ disc, coeff P ω x z ≠ 0 := by
  obtain ⟨t, ht⟩ := ω.nonzero
  obtain ⟨z, hz, rfl⟩ := P.onto x t
  obtain ⟨q, hq, hl, hr⟩ := P.branch x z hz
  have hqz : q (P.p x z) = z := hl.self_of_nhds
  have hd := (ω.hol (P.p x z)).self_of_nhds.comp z (P.hol x z hz)
  have he : ω.W (P.p x z) =ᶠ[𝓝 (P.p x z)] (ω.W (P.p x z) ∘ P.p x) ∘ q := by
    filter_upwards [hr] with u hu
    simp only [Function.comp_apply, hu]
  refine ⟨z, hz, fun h => ht ?_⟩
  unfold coeff at h
  rw [he.mfderiv_eq (I := 𝓘(ℂ)) (I' := 𝓘(ℂ)), mfderiv_comp_of_eq hd hq hqz, hqz,
    mfderiv_eq_fderiv, ← toSpanSingleton_deriv, h]
  simp
  exact ContinuousLinearMap.ext fun _ => rfl

lemma scalar_test {P : Uniformization X} {ω : Differential X} {x y : X} {c : ℂ}
    (hc : ‖c‖ = 1) (k : ℂ) :
    FlatTest P ω x y c (fun u => k * u) ↔
      ∀ z ∈ disc, coeff P ω y (c * z) * c = k * coeff P ω x z := by
  constructor
  · intro h z hz
    have h₁ := (nearby_deriv P ω x hz).self_of_nhds.const_mul k
    have h₂ := (rotated_deriv P ω y hc hz).self_of_nhds
    exact h₂.unique (h₁.congr_of_eventuallyEq (h z hz))
  · intro h z hz
    let F := fun w => ω.W (P.p y (c * z)) (P.p y (c * w))
    let G := fun w => k * ω.W (P.p x z) (P.p x w)
    have hd : ∀ᶠ w in 𝓝 z, HasDerivAt F (k * coeff P ω x w) w ∧
        HasDerivAt G (k * coeff P ω x w) w := by
      filter_upwards [isOpen_ball.mem_nhds hz, nearby_deriv P ω x hz, rotated_deriv P ω y hc hz]
        with w hw h₁ h₂
      rw [h w hw] at h₂
      exact ⟨h₂, h₁.const_mul k⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hd
    have hfg : F z = G z := by simp [F, G, ω.base]
    have he := isOpen_ball.eqOn_of_deriv_eq (convex_ball z r).isPreconnected
      (show DifferentiableOn ℂ F (ball z r) from
        fun _ hw => (hball hw).1.differentiableAt.differentiableWithinAt)
      (show DifferentiableOn ℂ G (ball z r) from
        fun _ hw => (hball hw).2.differentiableAt.differentiableWithinAt)
      (fun _ hw => (hball hw).1.deriv.trans (hball hw).2.deriv.symm) (mem_ball_self hr) hfg
    filter_upwards [ball_mem_nhds z hr] with w hw
    exact he hw

/-- 沿任意复方向比较 A ∘ F 与 G 的实导数。 -/
lemma compare_deriv {F G : ℂ → ℂ} {a b z : ℂ} (hf : HasDerivAt F a z)
    (hg : HasDerivAt G b z) (A : ℂ ≃ₗ[ℝ] ℂ) (he : G =ᶠ[𝓝 z] A ∘ F) (u : ℂ) :
    A (u * a) = u * b := by
  let L := A.toLinearMap.toContinuousLinearMap
  have h := (L.hasFDerivAt.comp z (hf.hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq
    (f₁ := G) he
  have ee := h.unique (hg.hasFDerivAt.restrictScalars ℝ)
  exact congrArg (fun M : ℂ →L[ℝ] ℂ => M u) ee

lemma scalar_equiv (k : ℂ) (hk : k ≠ 0) :
    ∃ A : ℂ ≃ₗ[ℝ] ℂ, 0 < A.toLinearMap.det ∧ ∀ z, A z = k * z := by
  let A : ℂ ≃ₗ[ℝ] ℂ :=
    { Algebra.lmul ℝ ℂ k with
      invFun := fun z => k⁻¹ * z
      left_inv := fun z => inv_mul_cancel_left₀ hk z
      right_inv := fun z => mul_inv_cancel_left₀ hk z }
  refine ⟨A, ?_, fun _ => rfl⟩
  change 0 < Algebra.norm ℝ k
  rw [Algebra.norm_complex_apply]
  exact Complex.normSq_pos.mpr hk

lemma trans_iff {P : Uniformization X} {x y : X} {c : ℂ} {f : X ≃ₜ X}
    (hc : ‖c‖ = 1) (he : ∀ z ∈ disc, f (P.p x z) = P.p y (c * z)) (ω : Differential X) :
    FlatLaw ω f id ↔ SameForm P ω x y c := by
  rw [flat_iff he ω id]
  have h := scalar_test (P := P) (ω := ω) (x := x) (y := y) hc 1
  have hid : (fun u : ℂ => 1 * u) = id := funext fun u => one_mul u
  rw [hid] at h
  simpa only [one_mul, SameForm] using h

lemma proportional_scalar {P : Uniformization X} {x y : X} {c : ℂ}
    {ω : Differential X} (hc : ‖c‖ = 1) (h : Proportional P ω x y c) :
    ∃ k : ℂ, k ≠ 0 ∧ ∀ z ∈ disc, coeff P ω y (c * z) * c = k * coeff P ω x z := by
  obtain ⟨a, ha, h₁⟩ := some_coeff P ω x
  let k := coeff P ω y (c * a) * c / coeff P ω x a
  have he : ∀ z ∈ disc, coeff P ω y (c * z) * c = k * coeff P ω x z := by
    intro z hz
    unfold k
    rw [div_mul_eq_mul_div, eq_div_iff h₁]
    calc
      _ = coeff P ω y (c * z) * coeff P ω x a * c := by ac_rfl
      _ = _ := by rw [h z hz a ha]; ac_rfl
  refine ⟨k, ?_, he⟩
  intro hk
  obtain ⟨b, hb, h₂⟩ := some_coeff P ω y
  have ht := he _ (rot_mem (inv_rot hc) hb)
  rw [mul_inv_cancel_left₀ (rot_ne hc), hk, zero_mul] at ht
  exact mul_ne_zero h₂ (rot_ne hc) ht

lemma affine_iff {P : Uniformization X} {x y : X} {c : ℂ} {f : X ≃ₜ X}
    (hc : ‖c‖ = 1) (he : ∀ z ∈ disc, f (P.p x z) = P.p y (c * z)) (ω : Differential X) :
    AffinePlus ω f ↔ Proportional P ω x y c := by
  constructor
  · rintro ⟨_, A, _, hl⟩
    have ht := (flat_iff he ω A).mp hl
    have hs (z : ℂ) (hz : z ∈ disc) (u : ℂ) :
        A (u * coeff P ω x z) = u * (coeff P ω y (c * z) * c) :=
      compare_deriv (nearby_deriv P ω x hz).self_of_nhds
        (rotated_deriv P ω y hc hz).self_of_nhds A (ht z hz) u
    intro z hz w hw
    apply mul_right_cancel₀ (rot_ne hc)
    calc
      _ = coeff P ω x w * (coeff P ω y (c * z) * c) := by ac_rfl
      _ = A (coeff P ω x w * coeff P ω x z) := (hs z hz _).symm
      _ = A (coeff P ω x z * coeff P ω x w) := by rw [mul_comm]
      _ = coeff P ω x z * (coeff P ω y (c * w) * c) := hs w hw _
      _ = _ := by ac_rfl
  · intro h
    obtain ⟨k, hk, h₁⟩ := proportional_scalar hc h
    obtain ⟨A, hA, h₂⟩ := scalar_equiv k hk
    have ht : FlatTest P ω x y c A := by
      rw [show (A : ℂ → ℂ) = (fun u => k * u) from funext h₂]
      exact (scalar_test hc k).mpr h₁
    have hl := (flat_iff he ω A).mpr ht
    exact ⟨preserves_zeros hl, A, hA, hl⟩

lemma detect (P : Uniformization X) (x : X)
    (law : (X ≃ₜ X) → Prop) (test : X → ℂ → Prop)
    (bridge : ∀ (f : X ≃ₜ X) y c, ‖c‖ = 1 → (∀ z ∈ disc, f (P.p x z) = P.p y (c * z)) →
      (law f ↔ test y c)) :
    (∃ f : X ≃ₜ X, Bihol f ∧ ¬ law f) ↔ ∃ y c, Matches P x y c ∧ ¬ test y c := by
  constructor
  · rintro ⟨f, hf, hn⟩
    obtain ⟨c, hm, he⟩ := lifted_match P x f hf
    exact ⟨f x, c, hm, mt (bridge f _ _ hm.1 he).mpr hn⟩
  · rintro ⟨y, c, hm, hn⟩
    obtain ⟨f, hf, he⟩ := descend hm
    exact ⟨f, hf, mt (bridge f _ _ hm.1 he).mp hn⟩

/-- 同一纤维内任意两点都可通过提升覆盖映射本身联系起来。若中心纤维只有一点，
由提升唯一性可知整个覆盖是单射，这与开圆盘非紧致矛盾。 -/
lemma compact_return [CompactSpace X] (P : Uniformization X) (x : X) :
    ∃ z ∈ disc, z ≠ 0 ∧ P.p x z = x := by
  by_contra hn
  let _ : ContractibleSpace disc :=
    (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, zero_mem⟩
  let _ : LocallyPathConnectedSpace disc := isOpen_ball.locallyPathConnectedSpace
  let p : C(disc, X) := ⟨fun z => P.p x z, (P.cover x).continuous⟩
  have hinj : Function.Injective p := by
    intro a b hab
    obtain ⟨F, ⟨ha, he⟩, _⟩ :=
      (P.cover x).existsUnique_continuousMap_lifts p a b hab.symm
    have h₀ : F origin = origin := by
      apply Subtype.ext
      by_contra hne
      exact hn ⟨_, (F origin).property, hne, (congrFun he origin).trans (P.center x)⟩
    have hF : (F : disc → disc) = id :=
      (P.cover x).eq_of_comp_eq F.continuous continuous_id he origin h₀
    exact (congrFun hF a).symm.trans ha
  have hsur : Function.Surjective p := by
    intro t
    obtain ⟨z, hz, he⟩ := P.onto x t
    exact ⟨⟨z, hz⟩, he⟩
  let e := (P.cover x).isLocalHomeomorph.toHomeomorphOfBijective ⟨hinj, hsur⟩
  have hc : IsCompact disc := isCompact_iff_compactSpace.mpr e.symm.compactSpace
  have hcl : IsClopen disc := ⟨hc.isClosed, isOpen_ball⟩
  have h1 : (1 : ℂ) ∈ disc := (hcl.eq_univ ⟨0, zero_mem⟩).symm ▸ mem_univ _
  simpa using mem_ball_zero_iff.mp h1

lemma return_of_match {P : Uniformization X} {x y : X} {c z : ℂ}
    (hm : Matches P x y c) (hz : z ∈ disc) (hx : P.p x z = x) :
    P.p y (c * z) = y := by
  have h := (hm.2 _ hz 0 zero_mem).mp (hx.trans (P.center x).symm)
  rwa [mul_zero, P.center] at h

/-- 当 z 非零时，单位圆上的映射 c ↦ cz 是单射。纤维的原像既闭又离散。 -/
lemma finite_angles [T2Space X] (P : Uniformization X) (y : X) {z : ℂ}
    (hz : z ∈ disc) (hne : z ≠ 0) :
    {c : ℂ | ‖c‖ = 1 ∧ P.p y (c * z) = y}.Finite := by
  let S := sphere (0 : ℂ) 1
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let g : S → disc := fun c => ⟨c.val * z, rot_mem (mem_sphere_zero_iff_norm.mp c.property) hz⟩
  have hg : Continuous g := (continuous_subtype_val.mul continuous_const).subtype_mk _
  have hi : Function.Injective g := by
    intro a b h
    apply Subtype.ext
    exact mul_right_cancel₀ hne (congrArg Subtype.val h)
  let p : disc → X := fun w => P.p y w
  have hd : IsDiscrete (p ⁻¹' {y}) := ⟨(P.cover y y).discreteTopology_fiber⟩
  have hc : IsClosed (p ⁻¹' {y}) := isClosed_singleton.preimage (P.cover y).continuous
  have hfin := (hc.preimage hg).isCompact.finite (hd.preimage hg.continuousOn hi)
  apply (hfin.image (fun c : S => c.val)).subset
  intro c hc'
  exact ⟨⟨c, mem_sphere_zero_iff_norm.mpr hc'.1⟩, hc'.2, rfl⟩

lemma finite_certificate (P : Uniformization X) (x : X) (S : Finset ℂ)
    (hs : ∀ z ∈ S, z ∈ disc ∧ P.p x z = x)
    (hu : ∀ y c, ‖c‖ = 1 → (∀ z ∈ S, P.p y (c * z) = y) → y = x ∧ c = 1)
    (f : X ≃ₜ X) (hf : Bihol f) : f = Homeomorph.refl X := by
  obtain ⟨c, hm, he⟩ := lifted_match P x f hf
  obtain ⟨hx, hc⟩ := hu (f x) c hm.1 fun z hz =>
    return_of_match hm (hs z hz).1 (hs z hz).2
  ext t
  obtain ⟨z, hz, rfl⟩ := P.onto x t
  rw [he _ hz, hx, hc, one_mul]
  rfl

lemma identity_affine (ω : Differential X) : AffinePlus ω (Homeomorph.refl X) := by
  refine ⟨fun _ => Iff.rfl, LinearEquiv.refl ℝ ℂ, ?_, fun _ => Eventually.of_forall fun _ => rfl⟩
  simp

end DiscDetection

open DiscDetection

theorem OMA.solution : type_of% @OMA.S_mo_447944_c2.main := by
  intro X top sep count conn charts manifold ω P x
  have transDetect := detect P x (fun f => FlatLaw ω f id)
    (SameForm P ω x) (fun _ _ _ hc he => trans_iff hc he ω)
  have affDetect := detect P x (AffinePlus ω)
    (Proportional P ω x) (fun _ _ _ hc he => affine_iff hc he ω)
  refine ⟨reconstruct P x, lifted_match P x, transDetect, affDetect, ?_, ?_,
    fun _ => compact_return P x, ?_, finite_certificate P x⟩
  · intro htrans
    constructor
    · intro hall y c hm
      obtain ⟨f, hf, he⟩ := descend hm
      apply (trans_iff hm.1 he ω).mp
      rw [hall f hf]
      exact fun _ => Eventually.of_forall fun _ => rfl
    · intro htest f hf
      obtain ⟨c, hm, he⟩ := lifted_match P x f hf
      exact htrans f hf ((trans_iff hm.1 he ω).mpr (htest _ _ hm))
  · intro haff
    constructor
    · intro hall y c hm
      obtain ⟨f, hf, he⟩ := descend hm
      apply (affine_iff hm.1 he ω).mp
      rw [hall f (.inl hf)]
      exact identity_affine ω
    · intro htest f hf
      apply haff
      rcases hf with hf | hf
      · obtain ⟨c, hm, he⟩ := lifted_match P x f hf
        exact (affine_iff hm.1 he ω).mpr (htest _ _ hm)
      · exact hf
  · intro z hz hn hx y
    exact ⟨finite_angles P y hz hn, fun _ hm => return_of_match hm hz hx⟩
