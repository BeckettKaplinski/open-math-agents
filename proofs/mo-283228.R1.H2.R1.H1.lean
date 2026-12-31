import OMAReductions.R_mo_283228_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- A fiberwise covering TS^n → S^n × T^n gives an H-space structure on S^n.
-- 1. Homotopy lifting along ℝ → ℝ/ℤ lifts the fiber maps to a continuous F : TS^n → ℝ^n with F(x, 0) = 0.
-- 2. On each fiber F is a homeomorphism, by uniqueness of lifts. The inverse G(x, w) is continuous in both variables.
-- 3. With stereographic projections, x * y = tau_x (G (x, F (e, sig_e y))) and x * (-e) = -x is a continuous product on S^n
--    with the strict unit e.

namespace OMA.P_mo_283228_R1_H2_R1_H1

open OMA.S_mo_283228 Topology Metric Filter

variable {n : ℕ}

abbrev Sp (n : ℕ) := Metric.sphere (0 : E n) 1

theorem sp_norm (x : Sp n) : ‖(x : E n)‖ = 1 := by simpa using x.2

/-- The point of the tangent bundle over `x` with vector `v`. -/
def tp (x : Sp n) (v : E n) (h : inner ℝ (x : E n) v = 0) : TS n := ⟨(x, v), sp_norm x, h⟩

theorem isClosed_TS : IsClosed (TS n) := by
  have h1 : IsClosed {p : E n × E n | ‖p.1‖ = 1} := isClosed_eq (by fun_prop) (by fun_prop)
  have h2 : IsClosed {p : E n × E n | inner ℝ p.1 p.2 = 0} := isClosed_eq (by fun_prop) (by fun_prop)
  exact h1.inter h2

theorem compact_TS (R : ℝ) : IsCompact {p : TS n | ‖p.1.2‖ ≤ R} := by
  have h := isClosed_TS (n := n)
  have hc : IsCompact (closedBall (0 : E n) 1 ×ˢ closedBall (0 : E n) R) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have := h.isClosedEmbedding_subtypeVal.isCompact_preimage hc
  convert this using 1
  ext p
  have : ‖p.1.1‖ = 1 := p.2.1
  simp [this]

/-- Scale a tangent vector. -/
def scl (t : ℝ) (p : TS n) : TS n := ⟨(p.1.1, t • p.1.2), p.2.1, by
  have := p.2.2
  simp [inner_smul_right, this]⟩

theorem scl_cont : Continuous (fun q : ℝ × TS n => scl q.1 q.2) := by
  unfold scl
  fun_prop

theorem lift_exists (φ : TS n → Metric.sphere (0 : E n) 1 × Torus n) (hφ : Continuous φ) :
    ∃ F : TS n → (Fin n → ℝ), Continuous F ∧ (∀ p, p.1.2 = 0 → F p = 0) ∧
      ∀ p i, ((F p i : ℝ) : UnitAddCircle) = (φ p).2 i - (φ (scl 0 p)).2 i := by
  have key : ∀ i : Fin n, ∃ f : TS n → ℝ, Continuous f ∧ (∀ p, p.1.2 = 0 → f p = 0) ∧
      ∀ p, ((f p : ℝ) : UnitAddCircle) = (φ p).2 i - (φ (scl 0 p)).2 i := by
    intro i
    have cov : IsCoveringMap ((↑) : ℝ → UnitAddCircle) := AddCircle.isCoveringMap_coe 1
    have hs := scl_cont (n := n)
    let H : C(unitInterval × TS n, UnitAddCircle) :=
      ⟨fun q => (φ (scl (q.1 : ℝ) q.2)).2 i - (φ (scl 0 q.2)).2 i, by
        have h1 : Continuous fun q : unitInterval × TS n => scl (q.1 : ℝ) q.2 :=
          hs.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
        have h2 : Continuous fun q : unitInterval × TS n => scl 0 q.2 :=
          hs.comp (continuous_const.prodMk continuous_snd)
        exact ((continuous_apply i).comp (continuous_snd.comp (hφ.comp h1))).sub
          ((continuous_apply i).comp (continuous_snd.comp (hφ.comp h2)))⟩
    have H0 : ∀ a, H (0, a) = (((ContinuousMap.const (TS n) (0 : ℝ)) a : ℝ) : UnitAddCircle) := by
      intro a; simp [H]
    let L := cov.liftHomotopy H (ContinuousMap.const (TS n) (0 : ℝ)) H0
    have hL : ∀ q, ((L q : ℝ) : UnitAddCircle) = H q :=
      fun q => congrFun (cov.liftHomotopy_lifts H (ContinuousMap.const (TS n) (0 : ℝ)) H0) q
    have hL0 : ∀ a, L (0, a) = 0 := fun a =>
      cov.liftHomotopy_zero H (ContinuousMap.const (TS n) (0 : ℝ)) H0 a
    refine ⟨fun p => L (1, p), by fun_prop, ?_, ?_⟩
    · intro p hp
      have hconst : ∀ t : ℝ, scl t p = scl 0 p := by
        intro t; apply Subtype.ext; simp [scl, hp]
      have := cov.eq_of_comp_eq (g₁ := fun t : unitInterval => L (t, p)) (g₂ := fun _ => (0 : ℝ))
        (by fun_prop) (by fun_prop) (by
          funext t
          have := hL (t, p)
          simp only [Function.comp]
          rw [this]
          simp [H, hconst]) 0 (hL0 p)
      exact congrFun this 1
    · intro p
      rw [hL]
      have : scl 1 p = p := by apply Subtype.ext; simp [scl]
      simp [H, this]
  choose f hf h0 h1 using key
  exact ⟨fun p i => f i p, continuous_pi hf, fun p hp => funext fun i => h0 i p hp,
    fun p i => h1 i p⟩

theorem hyper_preconnected (x : E n) : PreconnectedSpace {v : E n // inner ℝ x v = 0} := by
  have : Convex ℝ {v : E n | inner ℝ x v = 0} := by
    intro a ha b hb s t _ _ _
    simp only [Set.mem_ofPred_eq] at *
    simp [inner_add_right, inner_smul_right, ha, hb]
  exact isPreconnected_iff_preconnectedSpace.1 this.isPreconnected

set_option maxHeartbeats 1000000 in
/-- The fibrewise inverse of the lift. -/
theorem inv_exists (φ : TS n → Metric.sphere (0 : E n) 1 × Torus n) (hφ : IsFiberwiseCovering φ)
    (F : TS n → (Fin n → ℝ)) (hF : Continuous F) (hF0 : ∀ p, p.1.2 = 0 → F p = 0)
    (hF1 : ∀ p i, ((F p i : ℝ) : UnitAddCircle) = (φ p).2 i - (φ (scl 0 p)).2 i) (x : Sp n) :
    ∃ g : (Fin n → ℝ) → {v : E n // inner ℝ (x : E n) v = 0}, Continuous g ∧ (g 0).1 = 0 ∧
      (∀ w, F (tp x (g w).1 (g w).2) = w) ∧
      ∀ v (h : inner ℝ (x : E n) v = 0), (g (F (tp x v h))).1 = v := by
  have cov := hφ.2.2 x (sp_norm x)
  set p : {v : E n // inner ℝ (x : E n) v = 0} → Torus n :=
    fun v => (φ ⟨(x, v.1), sp_norm x, v.2⟩).2 with hp
  let z : {v : E n // inner ℝ (x : E n) v = 0} := ⟨0, by simp⟩
  have hz : ∀ v h, scl 0 (tp x v h) = tp x 0 (by simp) := by
    intro v h; apply Subtype.ext; simp [scl, tp]
  have hco : Continuous ((↑) : ℝ → UnitAddCircle) := AddCircle.continuous_mk' 1
  let f : C(Fin n → ℝ, Torus n) := ⟨fun w i => p z i + ((w i : ℝ) : UnitAddCircle), by
    refine continuous_pi fun i => continuous_const.add (hco.comp (continuous_apply i))⟩
  obtain ⟨g, ⟨hg0, hg1⟩, -⟩ := cov.existsUnique_continuousMap_lifts f 0 z (by
    funext i; simp [f])
  have hg1' : ∀ w i, p (g w) i = p z i + ((w i : ℝ) : UnitAddCircle) := fun w i =>
    congrFun (congrFun hg1 w) i
  have htp : Continuous fun v : {v : E n // inner ℝ (x : E n) v = 0} => tp x v.1 v.2 := by
    unfold tp; fun_prop
  have hFp : ∀ v : {v : E n // inner ℝ (x : E n) v = 0}, ∀ i,
      ((F (tp x v.1 v.2) i : ℝ) : UnitAddCircle) = p v i - p z i := by
    intro v i
    rw [hF1, hz]
    rfl
  have c1 : IsCoveringMap ((↑) : ℝ → UnitAddCircle) := AddCircle.isCoveringMap_coe 1
  refine ⟨g, g.continuous, by rw [hg0], ?_, ?_⟩
  · intro w
    funext i
    have := c1.eq_of_comp_eq (g₁ := fun w => F (tp x (g w).1 (g w).2) i) (g₂ := fun w => w i)
      ((continuous_apply i).comp (hF.comp (htp.comp g.continuous))) (continuous_apply i) (by
        funext w
        simp only [Function.comp]
        rw [hFp, hg1']; abel) 0 (by
        have : F (tp x (g 0).1 (g 0).2) = 0 := hF0 _ (by simp [tp, hg0, z])
        simp [this])
    exact congrFun this w
  · intro v h
    haveI := hyper_preconnected (x : E n)
    have := cov.eq_of_comp_eq (g₁ := fun v : {v : E n // inner ℝ (x : E n) v = 0} =>
      g (F (tp x v.1 v.2))) (g₂ := id) (g.continuous.comp (hF.comp htp)) continuous_id (by
        funext v i
        simp only [Function.comp]
        change p (g (F (tp x v.1 v.2))) i = p v i
        rw [hg1', hFp]; abel) z (by
        have : F (tp x z.1 z.2) = 0 := hF0 _ rfl
        change g (F (tp x z.1 z.2)) = z
        rw [this, hg0])
    exact congrArg Subtype.val (congrFun this ⟨v, h⟩)

theorem loc_bdd
    (F : TS n → (Fin n → ℝ)) (hF : Continuous F)
    (g : (x : Sp n) → (Fin n → ℝ) → {v : E n // inner ℝ (x : E n) v = 0})
    (hgc : ∀ x, Continuous (g x)) (hg1 : ∀ (x : Sp n) w, F (tp x (g x w).1 (g x w).2) = w)
    (hg2 : ∀ (x : Sp n) v (h : inner ℝ (x : E n) v = 0), (g x (F (tp x v h))).1 = v)
    (x0 : Sp n) (w0 : Fin n → ℝ) : ∀ᶠ q : Sp n × (Fin n → ℝ) in 𝓝 (x0, w0),
      ‖(g q.1 q.2).1‖ ≤ ‖(g x0 w0).1‖ + 1 := by
  set v0 : E n := (g x0 w0).1 with hv0
  -- local boundedness
  have hb : ∀ᶠ q : Sp n × (Fin n → ℝ) in 𝓝 (x0, w0), ‖(g q.1 q.2).1‖ ≤ ‖v0‖ + 1 := by
    let Ψ : TS n → E n × (Fin n → ℝ) := fun p => (p.1.1, F p)
    have hΨ : Continuous Ψ := by fun_prop
    have hK : IsCompact {p : TS n | ‖p.1.2‖ = ‖v0‖ + 1} := by
      refine (compact_TS (‖v0‖ + 1)).of_isClosed_subset (isClosed_eq (by fun_prop) (by fun_prop)) ?_
      intro p hp; exact le_of_eq hp
    have hcl := (hK.image hΨ).isClosed
    have hnot : ((x0 : E n), w0) ∉ Ψ '' {p : TS n | ‖p.1.2‖ = ‖v0‖ + 1} := by
      rintro ⟨⟨⟨a, b⟩, h1, h2⟩, hp, he⟩
      simp only [Ψ, Prod.mk.injEq] at he
      obtain ⟨rfl, he⟩ := he
      have := hg2 x0 b h2
      have e2 : F (tp x0 b h2) = w0 := he
      rw [e2] at this
      simp only [Set.mem_ofPred_eq] at hp
      rw [← this] at hp
      linarith
    have hopen := hcl.isOpen_compl.mem_nhds hnot
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hopen
    obtain ⟨U, hU, W, hW, hUW⟩ := hopen
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hW
    -- projection of v0
    let P : Sp n → TS n := fun x => tp x (v0 - (inner ℝ (x : E n) v0 : ℝ) • (x : E n)) (by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, sp_norm]; ring)
    have hP : Continuous P := by unfold P tp; fun_prop
    have hPn : ∀ x, ‖(P x).1.2‖ ≤ ‖v0‖ := by
      intro x
      have h1 : ‖(P x).1.2‖ ^ 2 = ‖v0‖ ^ 2 - (inner ℝ (x : E n) v0 : ℝ) ^ 2 := by
        change ‖v0 - (inner ℝ (x : E n) v0 : ℝ) • (x : E n)‖ ^ 2 = _
        rw [norm_sub_sq_real, inner_smul_right, norm_smul, sp_norm, real_inner_comm,
          Real.norm_eq_abs, mul_one, sq_abs]
        ring
      exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (inner ℝ (x : E n) v0 : ℝ)])
        (norm_nonneg _) |>.trans' (le_abs_self _)
    have hP0 : F (P x0) = w0 := by
      have h2 : inner ℝ (x0 : E n) v0 = 0 := (g x0 w0).2
      have : P x0 = tp x0 v0 h2 := by apply Subtype.ext; simp [P, tp, h2]
      rw [this]; exact hg1 x0 w0
    have hU' : ∀ᶠ x : Sp n in 𝓝 x0, (x : E n) ∈ U :=
      (continuous_subtype_val.tendsto x0).eventually hU
    have hP' : ∀ᶠ x : Sp n in 𝓝 x0, F (P x) ∈ ball w0 ε := by
      have := (hF.comp hP).tendsto x0
      simp only [Function.comp, hP0] at this
      exact this.eventually (ball_mem_nhds _ hε)
    have hW' : ∀ᶠ w : Fin n → ℝ in 𝓝 w0, w ∈ ball w0 ε := ball_mem_nhds _ hε
    rw [nhds_prod_eq]
    filter_upwards [(hU'.and hP').prod_mk hW'] with ⟨x, w⟩ ⟨⟨hx1, hx2⟩, hw⟩
    by_contra hcon
    simp only [not_le] at hcon hx1 hx2 hw
    have hpre : IsPreconnected ((fun w => ‖(g x w).1‖) '' ball w0 ε) := by
      refine (convex_ball w0 ε).isPreconnected.image _ (Continuous.continuousOn ?_)
      have := hgc x
      fun_prop
    have m1 : ‖(P x).1.2‖ ∈ (fun w => ‖(g x w).1‖) '' ball w0 ε :=
      ⟨F (P x), hx2, by
        change ‖(g x (F (P x))).1‖ = _
        exact congrArg norm (hg2 x _ _)⟩
    have m2 : ‖(g x w).1‖ ∈ (fun w => ‖(g x w).1‖) '' ball w0 ε := ⟨w, hw, rfl⟩
    obtain ⟨w', hw', he⟩ := hpre.Icc_subset m1 m2 ⟨(hPn x).trans (by linarith), hcon.le⟩
    refine hUW (⟨hx1, hball hw'⟩ : ((x : E n), w') ∈ U ×ˢ W) ⟨tp x (g x w').1 (g x w').2, he, ?_⟩
    simp only [Ψ, hg1]
    rfl
  exact hb

theorem cont_of_cpt {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} {x0 : X}
    {K : Set Y} (hK : IsCompact K) (hb : ∀ᶠ x in 𝓝 x0, f x ∈ K)
    (huniq : ∀ (u : Ultrafilter X) (v : Y), (u : Filter X) ≤ 𝓝 x0 → Tendsto f u (𝓝 v) → v = f x0) :
    ContinuousAt f x0 := by
  rw [continuousAt_iff_ultrafilter]
  intro u hu
  obtain ⟨v, -, hv⟩ := hK.ultrafilter_le_nhds (u.map f) (le_principal_iff.2 (hu hb))
  have hv' : Tendsto f u (𝓝 v) := hv
  exact huniq u v hu hv' ▸ hv'

theorem inv_cont
    (F : TS n → (Fin n → ℝ)) (hF : Continuous F)
    (g : (x : Sp n) → (Fin n → ℝ) → {v : E n // inner ℝ (x : E n) v = 0})
    (hg1 : ∀ (x : Sp n) w, F (tp x (g x w).1 (g x w).2) = w)
    (hg2 : ∀ (x : Sp n) v (h : inner ℝ (x : E n) v = 0), (g x (F (tp x v h))).1 = v)
    (x0 : Sp n) (w0 : Fin n → ℝ) (hb : ∀ᶠ q : Sp n × (Fin n → ℝ) in 𝓝 (x0, w0),
      ‖(g q.1 q.2).1‖ ≤ ‖(g x0 w0).1‖ + 1) :
    ContinuousAt (fun q : Sp n × (Fin n → ℝ) => (g q.1 q.2).1) (x0, w0) := by
  refine cont_of_cpt (isCompact_closedBall (0 : E n) (‖(g x0 w0).1‖ + 1))
    (hb.mono fun q hq => mem_closedBall_zero_iff.2 hq) ?_
  intro u v hu hv'
  have hx' : Tendsto (fun q : Sp n × (Fin n → ℝ) => (q.1 : E n)) u (𝓝 (x0 : E n)) :=
    ((continuous_subtype_val.comp continuous_fst).tendsto (x0, w0)).mono_left hu
  have hw' : Tendsto (fun q : Sp n × (Fin n → ℝ) => q.2) u (𝓝 w0) :=
    (continuous_snd.tendsto (x0, w0)).mono_left hu
  have hperp : inner ℝ (x0 : E n) v = 0 := by
    have h1 := hx'.inner (𝕜 := ℝ) hv'
    have h2 : (fun q : Sp n × (Fin n → ℝ) => (inner ℝ (q.1 : E n) (g q.1 q.2).1 : ℝ)) = fun _ => 0 :=
      funext fun q => (g q.1 q.2).2
    rw [h2] at h1
    exact (tendsto_nhds_unique h1 tendsto_const_nhds)
  have hT : Tendsto (fun q : Sp n × (Fin n → ℝ) => tp q.1 (g q.1 q.2).1 (g q.1 q.2).2) u
      (𝓝 (tp x0 v hperp)) := by
    rw [tendsto_subtype_rng]
    exact hx'.prodMk_nhds hv'
  have h3 := (hF.tendsto _).comp hT
  have h4 : (F ∘ fun q : Sp n × (Fin n → ℝ) => tp q.1 (g q.1 q.2).1 (g q.1 q.2).2) = fun q => q.2 :=
    funext fun q => hg1 q.1 q.2
  rw [h4] at h3
  have h5 : w0 = F (tp x0 v hperp) := tendsto_nhds_unique hw' h3
  have h6 := hg2 x0 v hperp
  rw [← h5] at h6
  exact h6.symm

/-- A trivialisation (up to homeomorphism) of the tangent bundle. -/
theorem triv_exists (φ : TS n → Metric.sphere (0 : E n) 1 × Torus n) (hφ : IsFiberwiseCovering φ) :
    ∃ (F : TS n → (Fin n → ℝ)) (G : Sp n × (Fin n → ℝ) → E n)
      (hG : ∀ q, inner ℝ (q.1 : E n) (G q) = 0), Continuous F ∧ Continuous G ∧
      (∀ x, G (x, 0) = 0) ∧ (∀ x v h, G (x, F (tp x v h)) = v) ∧
      (∀ q, F (tp q.1 (G q) (hG q)) = q.2) := by
  obtain ⟨F, hF, hF0, hF1⟩ := lift_exists φ hφ.1
  choose g hgc hg0 hg1 hg2 using inv_exists φ hφ F hF hF0 hF1
  refine ⟨F, fun q => (g q.1 q.2).1, fun q => (g q.1 q.2).2, hF, ?_, hg0, hg2,
    fun q => hg1 q.1 q.2⟩
  rw [continuous_iff_continuousAt]
  rintro ⟨x0, w0⟩
  exact inv_cont F hF g hg1 hg2 x0 w0 (loc_bdd F hF g hgc hg1 hg2 x0 w0)

/-- Inverse stereographic projection from `-x`. -/
noncomputable def tau (x v : E n) : E n := (1 + ‖v‖ ^ 2)⁻¹ • ((1 - ‖v‖ ^ 2) • x + (2 : ℝ) • v)

theorem tau_norm {x v : E n} (hx : ‖x‖ = 1) (h : inner ℝ x v = 0) : ‖tau x v‖ = 1 := by
  have hp : 0 < 1 + ‖v‖ ^ 2 := by positivity
  have h2 : ‖(1 - ‖v‖ ^ 2) • x + (2 : ℝ) • v‖ ^ 2 = (1 + ‖v‖ ^ 2) ^ 2 := by
    rw [norm_add_sq_real, inner_smul_left, inner_smul_right, h, norm_smul, norm_smul, hx]
    simp only [Real.norm_eq_abs, mul_pow, sq_abs]
    norm_num
    ring
  have h3 : ‖(1 - ‖v‖ ^ 2) • x + (2 : ℝ) • v‖ = 1 + ‖v‖ ^ 2 :=
    (sq_eq_sq₀ (norm_nonneg _) hp.le).1 h2
  rw [tau, norm_smul, h3, norm_inv, Real.norm_of_nonneg hp.le, inv_mul_cancel₀ hp.ne']

theorem tau_add {x v : E n} (hx : ‖x‖ = 1) (h : inner ℝ x v = 0) :
    ‖tau x v + x‖ ^ 2 = 4 / (1 + ‖v‖ ^ 2) := by
  have hp : 0 < 1 + ‖v‖ ^ 2 := by positivity
  have h1 : inner ℝ (tau x v) x = (1 + ‖v‖ ^ 2)⁻¹ * (1 - ‖v‖ ^ 2) := by
    rw [real_inner_comm, tau, inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right,
      h, real_inner_self_eq_norm_sq, hx]
    ring
  rw [norm_add_sq_real, tau_norm hx h, h1, hx]
  field_simp
  ring

theorem tau_cont : Continuous fun q : E n × E n => tau q.1 q.2 := by
  unfold tau
  have : ∀ q : E n × E n, 1 + ‖q.2‖ ^ 2 ≠ 0 := fun q => by positivity
  exact ((by fun_prop : Continuous fun q : E n × E n => 1 + ‖q.2‖ ^ 2).inv₀ this).smul
    (by fun_prop)

/-- Stereographic projection from `-e`. -/
noncomputable def sig (e y : E n) : E n :=
  (1 + (inner ℝ e y : ℝ))⁻¹ • (y - (inner ℝ e y : ℝ) • e)

theorem sig_perp {e : E n} (he : ‖e‖ = 1) (y : E n) : inner ℝ e (sig e y) = 0 := by
  rw [sig, inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he]
  ring

theorem inner_pos {e y : E n} (he : ‖e‖ = 1) (hy : ‖y‖ = 1) (h : y ≠ -e) :
    0 < 1 + (inner ℝ e y : ℝ) := by
  have h1 : ‖y + e‖ ^ 2 = 2 * (1 + (inner ℝ e y : ℝ)) := by
    rw [norm_add_sq_real, he, hy, real_inner_comm]; ring
  have h2 : 0 < ‖y + e‖ := norm_pos_iff.2 fun h' => h (eq_neg_of_add_eq_zero_left h')
  nlinarith [pow_pos h2 2]

theorem sig_norm {e y : E n} (he : ‖e‖ = 1) (hy : ‖y‖ = 1) (h : y ≠ -e) :
    1 + ‖sig e y‖ ^ 2 = 2 / (1 + (inner ℝ e y : ℝ)) := by
  have hp := inner_pos he hy h
  have h1 : ‖y - (inner ℝ e y : ℝ) • e‖ ^ 2 = 1 - (inner ℝ e y : ℝ) ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, he, hy, real_inner_comm,
      Real.norm_eq_abs, mul_one, sq_abs]
    ring
  rw [sig, norm_smul, mul_pow, h1, norm_inv, Real.norm_of_nonneg hp.le]
  field_simp
  ring

theorem tau_sig {e y : E n} (he : ‖e‖ = 1) (hy : ‖y‖ = 1) (h : y ≠ -e) : tau e (sig e y) = y := by
  have hp := inner_pos he hy h
  have hs := sig_norm he hy h
  have h1 : 1 - ‖sig e y‖ ^ 2 = 2 * (inner ℝ e y : ℝ) / (1 + (inner ℝ e y : ℝ)) := by
    have : ‖sig e y‖ ^ 2 = 2 / (1 + (inner ℝ e y : ℝ)) - 1 := by linarith
    rw [this]; field_simp; ring
  rw [tau, hs, h1, sig]
  generalize (inner ℝ e y : ℝ) = c at *
  have hc : 1 + c ≠ 0 := hp.ne'
  match_scalars <;> field_simp <;> ring

/-- The bridge: a fibrewise covering gives an H-space structure on the sphere. -/
theorem bridge (φ : TS n → Metric.sphere (0 : E n) 1 × Torus n) (hφ : IsFiberwiseCovering φ) :
    Nonempty (HSpace (Metric.sphere (0 : E n) 1)) := by
  classical
  obtain ⟨F, G, hG, hF, hGc, hG0, hGF, hFG⟩ := triv_exists φ hφ
  let e : Sp n := ⟨EuclideanSpace.single 0 1, by simp⟩
  have he := sp_norm e
  let T : Sp n → (Fin n → ℝ) := fun y => F (tp e (sig e y) (sig_perp he _))
  let m : Sp n × Sp n → E n := fun q =>
    if (q.2 : E n) = -(e : E n) then -(q.1 : E n) else tau (q.1 : E n) (G (q.1, T q.2))
  have hmn : ∀ q, ‖m q‖ = 1 := by
    intro q
    by_cases h : (q.2 : E n) = -(e : E n)
    · simp only [m, if_pos h, norm_neg, sp_norm]
    · simp only [m, if_neg h]
      exact tau_norm (sp_norm _) (hG (q.1, T q.2))
  have hmc : Continuous m := by
    rw [continuous_iff_continuousAt]
    rintro ⟨x0, y0⟩
    by_cases h : (y0 : E n) = -(e : E n)
    · -- at the pole
      have hm0 : m (x0, y0) = -(x0 : E n) := by simp only [m, if_pos h]
      have hsmall : Tendsto (fun q : Sp n × Sp n => m q + (q.1 : E n)) (𝓝 (x0, y0)) (𝓝 0) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        -- if the value is far from the pole then `y` is far from the pole
        let R : ℝ := 2 / ε
        have hR : 0 < R := by positivity
        obtain ⟨C, hC⟩ := ((compact_TS (n := n) R).image hF).isBounded.subset_closedBall 0
        obtain ⟨D, hD⟩ := ((isCompact_closedBall (0 : Fin n → ℝ) C).image
          (hGc.comp (Continuous.prodMk_right e))).isBounded.subset_closedBall 0
        have hc : Tendsto (fun q : Sp n × Sp n => (1 + (inner ℝ (e : E n) (q.2 : E n) : ℝ)) * (1 + D ^ 2))
            (𝓝 (x0, y0)) (𝓝 0) := by
          have h1 : Continuous fun q : Sp n × Sp n =>
            (1 + (inner ℝ (e : E n) (q.2 : E n) : ℝ)) * (1 + D ^ 2) := by fun_prop
          have h2 := h1.tendsto (x0, y0)
          have h3 : (1 + (inner ℝ (e : E n) (y0 : E n) : ℝ)) * (1 + D ^ 2) = 0 := by
            rw [h, inner_neg_right, real_inner_self_eq_norm_sq, he]; ring
          simpa only [h3] using h2
        filter_upwards [hc.eventually (gt_mem_nhds (zero_lt_two))] with q hq
        rw [dist_zero_right]
        by_cases h' : (q.2 : E n) = -(e : E n)
        · simp only [m, if_pos h']; simpa using hε
        · simp only [m, if_neg h']
          by_contra hcon
          push Not at hcon
          have hx := sp_norm q.1
          have h1 := tau_add hx (hG (q.1, T q.2))
          have hGR : ‖G (q.1, T q.2)‖ ≤ R := by
            by_contra hgt
            push Not at hgt
            have h2 : ε ^ 2 ≤ 4 / (1 + ‖G (q.1, T q.2)‖ ^ 2) := by
              rw [← h1]; exact pow_le_pow_left₀ hε.le hcon 2
            rw [le_div_iff₀ (by positivity)] at h2
            have h3 : 2 < ‖G (q.1, T q.2)‖ * ε := (div_lt_iff₀ hε).1 hgt
            nlinarith [sq_nonneg ε, pow_pos hε 2]
          have hTC : T q.2 ∈ closedBall (0 : Fin n → ℝ) C :=
            hC ⟨tp q.1 (G (q.1, T q.2)) (hG _), hGR, hFG (q.1, T q.2)⟩
          have hsD : sig (e : E n) (q.2 : E n) ∈ closedBall (0 : E n) D :=
            hD ⟨T q.2, hTC, hGF e _ _⟩
          rw [mem_closedBall_zero_iff] at hsD
          have h4 := sig_norm he (sp_norm q.2) h'
          have h5 := inner_pos he (sp_norm q.2) h'
          have h6 : 1 + ‖sig (e : E n) (q.2 : E n)‖ ^ 2 ≤ 1 + D ^ 2 := by
            have := pow_le_pow_left₀ (norm_nonneg _) hsD 2
            linarith
          rw [h4, div_le_iff₀ h5] at h6
          linarith [mul_comm (1 + D ^ 2) (1 + (inner ℝ (e : E n) (q.2 : E n) : ℝ))]
      have h1 : Tendsto (fun q : Sp n × Sp n => (q.1 : E n)) (𝓝 (x0, y0)) (𝓝 (x0 : E n)) :=
        (continuous_subtype_val.comp continuous_fst).tendsto (x0, y0)
      have h2 := hsmall.sub h1
      simp only [add_sub_cancel_right, zero_sub] at h2
      rw [ContinuousAt, hm0]
      exact h2
    · have hop : ∀ᶠ q : Sp n × Sp n in 𝓝 (x0, y0), (q.2 : E n) ≠ -(e : E n) :=
        ((continuous_subtype_val.comp continuous_snd).tendsto (x0, y0)).eventually
          (isOpen_ne.mem_nhds h)
      have hpos := (inner_pos he (sp_norm y0) h).ne'
      have hsig : ContinuousAt (fun y : Sp n => sig (e : E n) (y : E n)) y0 := by
        unfold sig
        exact ((by fun_prop : Continuous fun y : Sp n =>
          1 + (inner ℝ (e : E n) (y : E n) : ℝ)).continuousAt.inv₀ hpos).smul
          (by fun_prop : Continuous fun y : Sp n =>
            (y : E n) - (inner ℝ (e : E n) (y : E n) : ℝ) • (e : E n)).continuousAt
      have hT : ContinuousAt T y0 := by
        refine hF.continuousAt.comp (f := fun y : Sp n => tp e (sig e y) (sig_perp he _)) ?_
        rw [ContinuousAt, tendsto_subtype_rng]
        exact tendsto_const_nhds.prodMk_nhds hsig
      have hGT : ContinuousAt (fun q : Sp n × Sp n => G (q.1, T q.2)) (x0, y0) := by
        refine hGc.continuousAt.comp (f := fun q : Sp n × Sp n => (q.1, T q.2)) ?_
        exact continuousAt_fst.prodMk (ContinuousAt.comp (f := Prod.snd) (x := (x0, y0)) hT
          continuousAt_snd)
      have hfin : ContinuousAt (fun q : Sp n × Sp n => tau (q.1 : E n) (G (q.1, T q.2))) (x0, y0) :=
        tau_cont.continuousAt.comp
          (f := fun q : Sp n × Sp n => ((q.1 : E n), G (q.1, T q.2)))
          ((continuous_subtype_val.comp continuous_fst).continuousAt.prodMk hGT)
      refine hfin.congr ?_
      filter_upwards [hop] with q hq
      simp only [m, if_neg hq]
  have hmS : ∀ q, m q ∈ Metric.sphere (0 : E n) 1 := fun q => mem_sphere_zero_iff_norm.2 (hmn q)
  let μ : C(Sp n × Sp n, Sp n) := ⟨fun q => ⟨m q, hmS q⟩, hmc.subtype_mk hmS⟩
  have hne : (e : E n) ≠ -(e : E n) := by
    intro h
    have h1 : inner ℝ (e : E n) (e : E n) = -inner ℝ (e : E n) (e : E n) := by
      conv_lhs => rw [h]
      rw [inner_neg_left, ← h]
    rw [real_inner_self_eq_norm_sq, he] at h1
    norm_num at h1
  have hl : ∀ y, μ (e, y) = y := by
    intro y
    apply Subtype.ext
    change m (e, y) = y
    by_cases h : (y : E n) = -(e : E n)
    · simp only [m, if_pos h, h]
    · simp only [m, if_neg h, T]
      rw [hGF]; exact tau_sig he (sp_norm y) h
  have hr : ∀ x, μ (x, e) = x := by
    intro x
    apply Subtype.ext
    change m (x, e) = x
    simp only [m, if_neg hne]
    have hs : sig (e : E n) (e : E n) = 0 := by
      simp [sig, he]
    have hT0 : T e = 0 := by
      have h0 := hFG (e, 0)
      have : tp e (sig (e : E n) (e : E n)) (sig_perp he _) = tp e (G (e, 0)) (hG (e, 0)) := by
        apply Subtype.ext; simp [tp, hs, hG0]
      simp only [T, this]; exact h0
    rw [hT0, hG0]; simp [tau]
  refine ⟨@HSpace.mk (Sp n) _ μ e (hl e) ?_ ?_⟩
  · have h1 : μ.comp ((ContinuousMap.const (Sp n) e).prodMk (ContinuousMap.id (Sp n))) =
        ContinuousMap.id (Sp n) := ContinuousMap.ext fun y => hl y
    rw [h1]; exact ContinuousMap.HomotopyRel.refl _ _
  · have h1 : μ.comp ((ContinuousMap.id (Sp n)).prodMk (ContinuousMap.const (Sp n) e)) =
        ContinuousMap.id (Sp n) := ContinuousMap.ext fun y => hr y
    rw [h1]; exact ContinuousMap.HomotopyRel.refl _ _

end OMA.P_mo_283228_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_283228_R1_H2_R1.H1 := by
  rintro n ⟨φ, hφ⟩
  exact OMA.P_mo_283228_R1_H2_R1_H1.bridge φ hφ
