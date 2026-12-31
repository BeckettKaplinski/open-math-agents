import OMAReductions.R_mo_283228_R1
import Mathlib

-- Credit: @bigdegenenergy
-- A fiberwise covering TS^n → S^n × T^n does not exist for even n ≥ 1.
-- 1. Homotopy lifting along ℝ → ℝ/ℤ gives a continuous family of homeomorphisms from the tangent spaces to ℝ^n that
--    maps 0 to 0. This part is the same as in the merged step proof mo-283228.R1.H2.R1.H1.
-- 2. The inverse image of (1, ..., 1) is a continuous tangent field without zeros on S^n.
-- 3. The space ℝ^(n+1) has odd dimension, so the hairy ball theorem (Milnor's volume argument) gives a contradiction.
--    This part is the helper exists_radial from the merged proof of mo-501037.

namespace OMA.P_mo_283228_R1_H1

section lifting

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

end lifting

namespace HairyBall

open Polynomial Module MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace

theorem det_poly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (A : E →L[ℝ] E) : ∃ p : ℝ[X], p.degree < ((finrank ℝ E + 1 : ℕ) : WithBot ℕ) ∧
      ∀ t : ℝ, p.eval t = (1 + t • A).det := by
  classical
  let b := finBasis ℝ E
  let M := LinearMap.toMatrix b b (A : E →ₗ[ℝ] E)
  refine ⟨(-M).charpolyRev, ?_, fun t => ?_⟩
  · rw [← Matrix.reverse_charpoly]
    refine lt_of_le_of_lt degree_le_natDegree ?_
    have h1 := Polynomial.reverse_natDegree_le (-M).charpoly
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at h1
    exact_mod_cast Nat.lt_succ_of_le h1
  · rw [Matrix.charpolyRev, ← coe_evalRingHom, RingHom.map_det]
    have h2 : (1 + t • A).det = LinearMap.det ((1 : E →ₗ[ℝ] E) + t • (A : E →ₗ[ℝ] E)) := rfl
    rw [h2, ← LinearMap.det_toMatrix b]
    congr 1
    ext i j
    simp [M, Matrix.one_apply, LinearMap.toMatrix_apply, Matrix.map_apply, Finsupp.single_apply,
      eq_comm, apply_ite]
    ring

section core

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem det_pos {A : E →L[ℝ] E} {K : ℝ} (hA : ‖A‖ ≤ K) {t : ℝ} (ht : |t| * K < 1) :
    0 < (1 + t • A).det := by
  obtain ⟨p, -, hp⟩ := det_poly A
  have hK : 0 ≤ K := (norm_nonneg _).trans hA
  have hne : ∀ s : ℝ, |s| ≤ |t| → p.eval s ≠ 0 := by
    intro s hs h0
    rw [hp] at h0
    obtain ⟨x, hx, hx0⟩ := (LinearMap.bot_lt_ker_of_det_eq_zero
      (f := ((1 + s • A : E →L[ℝ] E) : E →ₗ[ℝ] E)) h0).ne'.symm |> fun h =>
        (Submodule.ne_bot_iff _).1 h.symm
    have h1 : x + s • A x = 0 := by simpa using hx
    have h2 : ‖x‖ = |s| * ‖A x‖ := by
      rw [eq_neg_of_add_eq_zero_left h1, norm_neg, norm_smul, Real.norm_eq_abs]
      congr 2
      rw [← eq_neg_of_add_eq_zero_left h1]
    have h3 : ‖A x‖ ≤ K * ‖x‖ := (A.le_opNorm x).trans (by gcongr)
    have h4 : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have h5 : |s| * ‖A x‖ ≤ |t| * (K * ‖x‖) := by gcongr
    nlinarith
  rw [← hp]
  by_contra hneg
  have h0 : p.eval 0 = 1 := by rw [hp]; simp [ContinuousLinearMap.det]
  have : (0 : ℝ) ∈ (fun s => p.eval s) '' uIcc 0 t := by
    apply intermediate_value_uIcc p.continuous.continuousOn
    rw [h0]
    exact ⟨inf_le_right.trans (not_lt.1 hneg), le_sup_left.trans' zero_le_one⟩
  obtain ⟨s, hs, hs0⟩ := this
  refine hne s ?_ hs0
  have := abs_sub_left_of_mem_uIcc hs
  simpa using this

theorem volume_formula {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v)
    (hd : ∀ x ≠ 0, DifferentiableAt ℝ v x) (ho : ∀ x, ⟪x, v x⟫ = 0) (hn : ∀ x, ‖v x‖ = ‖x‖)
    {t : ℝ} (ht : |t| * K < 1) :
    IntegrableOn (fun x => (1 + t • fderiv ℝ v x).det) (ball (0 : E) 1 \ {0}) ∧
    ∫ x in ball (0 : E) 1 \ {0}, (1 + t • fderiv ℝ v x).det =
      √(1 + t ^ 2) ^ finrank ℝ E * volume.real (ball (0 : E) 1) := by
  set f : E → E := fun x => x + t • v x with hf
  set r : ℝ := √(1 + t ^ 2) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hnorm : ∀ x, ‖f x‖ = r * ‖x‖ := by
    intro x
    have h1 : ‖f x‖ ^ 2 = (r * ‖x‖) ^ 2 := by
      rw [hf, norm_add_sq_real, inner_smul_right, ho, norm_smul, hn, mul_pow, mul_pow, hr,
        Real.sq_sqrt (by positivity), Real.norm_eq_abs, sq_abs]
      ring
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1
  have hap : ApproximatesLinearOn f ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E)
      univ (‖t‖₊ * K) := by
    intro x _ y _
    have : f x - f y - (x - y) = t • (v x - v y) := by simp only [hf, smul_sub]; abel
    simp only [ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.id_apply]
    rw [this, norm_smul]
    have := hv.dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm] at this
    push_cast
    rw [mul_assoc]
    gcongr
  have hc : Subsingleton E ∨ ‖t‖₊ * K <
      ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊⁻¹ := by
    right
    have : ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊ = 1 := by
      ext; simpa using ContinuousLinearMap.norm_id (𝕜 := ℝ) (E := E)
    rw [this, inv_one, ← NNReal.coe_lt_coe]
    simpa using ht
  have hinj : Function.Injective f := fun x y h =>
    hap.injOn hc (mem_univ x) (mem_univ y) h
  have hsurj : Function.Surjective f := hap.surjective hc
  have himg : f '' (ball (0 : E) 1 \ {0}) = ball 0 r \ {0} := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
      have hx0' : 0 < ‖x‖ := norm_pos_iff.2 hx0
      rw [mem_ball_zero_iff] at hx
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff, hnorm]; nlinarith
      · rw [mem_singleton_iff, ← ne_eq, ← norm_pos_iff, hnorm]; positivity
    · rintro ⟨hy, hy0⟩
      obtain ⟨x, rfl⟩ := hsurj y
      have hy0' : 0 < ‖f x‖ := norm_pos_iff.2 hy0
      rw [mem_ball_zero_iff] at hy
      rw [hnorm] at hy hy0'
      refine ⟨x, ⟨?_, ?_⟩, rfl⟩
      · rw [mem_ball_zero_iff]; nlinarith
      · rintro rfl; simp at hy0'
  have hms : MeasurableSet (ball (0 : E) 1 \ {0}) := measurableSet_ball.diff (measurableSet_singleton _)
  have hder : ∀ x ∈ ball (0 : E) 1 \ {0},
      HasFDerivWithinAt f (1 + t • fderiv ℝ v x) (ball (0 : E) 1 \ {0}) x := by
    intro x hx
    exact ((hasFDerivAt_id x).add ((hd x hx.2).hasFDerivAt.const_smul t)).hasFDerivWithinAt
  have hpos : ∀ x, 0 < (1 + t • fderiv ℝ v x).det := fun x =>
    det_pos (norm_fderiv_le_of_lipschitz ℝ hv) ht
  have hvol := lintegral_abs_det_fderiv_eq_addHaar_image volume hms hder hinj.injOn
  have hball : volume (ball (0 : E) r \ {0}) =
      ENNReal.ofReal (r ^ finrank ℝ E) * volume (ball (0 : E) 1) := by
    rw [measure_sdiff_null (measure_singleton _), Measure.addHaar_ball _ _ hr0.le]
  rw [himg, hball] at hvol
  have hmeas : Measurable fun x => (1 + t • fderiv ℝ v x).det :=
    ContinuousLinearMap.continuous_det.measurable.comp
      (((measurable_fderiv ℝ v).const_smul t).const_add 1)
  have hint : IntegrableOn (fun x => (1 + t • fderiv ℝ v x).det) (ball (0 : E) 1 \ {0}) := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    simp_rw [Real.enorm_eq_ofReal_abs]
    rw [hvol]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => (hpos x).le)
    hmeas.aestronglyMeasurable]
  simp_rw [abs_of_pos (hpos _)] at hvol
  rw [hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  rfl

/-- No unit tangent field, Lipschitz and homogeneous form (Milnor's volume argument). -/
theorem even_of_field {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v)
    (hd : ∀ x ≠ 0, DifferentiableAt ℝ v x) (ho : ∀ x, ⟪x, v x⟫ = 0) (hn : ∀ x, ‖v x‖ = ‖x‖) :
    Even (finrank ℝ E) := by
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  set d := finrank ℝ E with hddef
  set s := ball (0 : E) 1 \ {0}
  set V := volume.real (ball (0 : E) 1) with hV
  have hV0 : 0 < V := ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  let g : ℝ → ℝ := fun t => ∫ x in s, (1 + t • fderiv ℝ v x).det
  let D : ℝ := (d + 1) * (K + 1)
  have hD : 0 < D := by positivity
  let node : ℕ → ℝ := fun i => i / D
  have hnode : ∀ i ∈ Finset.range (d + 1), |node i| * K < 1 := by
    intro i hi
    have hi' : (i : ℝ) < d + 1 := by exact_mod_cast Finset.mem_range.1 hi
    have hK : (0 : ℝ) ≤ K := K.2
    have : |node i| = i / D := abs_of_nonneg (by positivity)
    rw [this, div_mul_eq_mul_div, div_lt_one hD]
    have h0 : (0 : ℝ) ≤ i := by positivity
    simp only [D]
    nlinarith
  have hinj : Set.InjOn node (Finset.range (d + 1)) := by
    intro i _ j _ h
    have := (div_left_inj' hD.ne').1 h
    exact_mod_cast this
  let q : ℝ[X] := Lagrange.interpolate (Finset.range (d + 1)) node (fun i => g (node i))
  have hq : ∀ t : ℝ, |t| * K < 1 → q.eval t = √(1 + t ^ 2) ^ d * V := by
    intro t ht
    rw [← (volume_formula hv hd ho hn ht).2]
    have h1 : ∀ x, (1 + t • fderiv ℝ v x).det = ∑ i ∈ Finset.range (d + 1),
        (1 + node i • fderiv ℝ v x).det * (Lagrange.basis (Finset.range (d + 1)) node i).eval t := by
      intro x
      obtain ⟨p, hp, hpe⟩ := det_poly (fderiv ℝ v x)
      have h2 := Lagrange.eq_interpolate (f := p) hinj (by simpa using hp)
      rw [← hpe, h2, Lagrange.interpolate_apply, eval_finsetSum]
      simp [hpe]
    simp_rw [h1]
    rw [integral_finsetSum _ fun i hi =>
      ((volume_formula hv hd ho hn (hnode i hi)).1.mul_const _)]
    simp only [q, Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C, g]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_mul_const]
  have hsq : q ^ 2 = C (V ^ 2) * (1 + X ^ 2) ^ d := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
    refine (Ioo_infinite (show (0 : ℝ) < 1 / (K + 1) by positivity)).mono ?_
    intro t ht
    have hK : (0 : ℝ) ≤ K := K.2
    have h3 : |t| * K < 1 := by
      rw [abs_of_pos ht.1]
      have := (lt_div_iff₀ (by positivity)).1 ht.2
      nlinarith [ht.1]
    have h4 : √(1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
    simp only [mem_ofPred_eq, eval_pow, eval_mul, eval_C, eval_add, eval_one, eval_X, hq t h3]
    rw [mul_pow, ← pow_mul, mul_comm d 2, pow_mul, h4]
    ring
  have hdeg : (1 + X ^ 2 : ℝ[X]).natDegree = 2 := by compute_degree!
  obtain ⟨k, hk⟩ := hodd
  have hne : (1 + X ^ 2 : ℝ[X]) ≠ 0 := by
    intro h; rw [h] at hdeg; simp at hdeg
  have hdvd : (1 + X ^ 2 : ℝ[X]) ^ k ∣ q := by
    refine (IsIntegrallyClosed.pow_dvd_pow_iff two_ne_zero).1 ?_
    rw [hsq, hk]
    exact ⟨C (V ^ 2) * (1 + X ^ 2), by ring⟩
  obtain ⟨r, hr⟩ := hdvd
  have hr2 : r ^ 2 = C (V ^ 2) * (1 + X ^ 2) := by
    have h1 : ((1 + X ^ 2 : ℝ[X]) ^ k) ^ 2 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hne)
    refine mul_left_cancel₀ h1 ?_
    rw [← mul_pow, ← hr, hsq, hk]; ring
  have hdr : r.natDegree = 1 := by
    have := congrArg natDegree hr2
    rw [natDegree_pow, natDegree_C_mul (by positivity), hdeg] at this
    omega
  obtain ⟨x, hx⟩ := exists_root_of_degree_eq_one
    ((degree_eq_iff_natDegree_eq_of_pos one_pos).2 hdr)
  have h5 := congrArg (eval x) hr2
  simp only [eval_pow, eval_mul, eval_C, eval_add, eval_one, eval_X, hx.eq_zero] at h5
  have : 0 < V ^ 2 * (1 + x ^ 2) := by positivity
  nlinarith

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem tangential_le {x : E} (hx : ‖x‖ = 1) (z : E) : ‖z - ⟪x, z⟫ • x‖ ≤ ‖z‖ := by
  have h : ‖z - ⟪x, z⟫ • x‖ ^ 2 = ‖z‖ ^ 2 - ⟪x, z⟫ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, real_inner_comm x z, norm_smul, hx, Real.norm_eq_abs,
      mul_one, sq_abs]
    ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
    (by rw [h]; nlinarith [sq_nonneg ⟪x, z⟫])

/-- Hairy ball theorem: in odd dimension a continuous map on the sphere is radial somewhere. -/
theorem exists_radial (hodd : Odd (finrank ℝ E)) {J : E → E} (hJ : ContinuousOn J (sphere 0 1)) :
    ∃ x ∈ sphere (0 : E) 1, ∃ c : ℝ, J x = c • x := by
  by_contra! hno
  have hS : IsCompact (sphere (0 : E) 1) := isCompact_sphere _ _
  have hSn : (sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one
  have hcont : ContinuousOn (fun x => ‖J x - ⟪x, J x⟫ • x‖) (sphere (0 : E) 1) :=
    (hJ.sub ((continuousOn_id.inner hJ).smul continuousOn_id)).norm
  obtain ⟨x₀, hx₀, hmin⟩ := hS.exists_isMinOn hSn hcont
  set δ := ‖J x₀ - ⟪x₀, J x₀⟫ • x₀‖ with hδ
  have hδ0 : 0 < δ := norm_pos_iff.2 (sub_ne_zero.2 (hno x₀ hx₀ _))
  classical
  let T : E → Set E := fun x => {z | x ∈ sphere (0 : E) 1 → ‖z - J x‖ < δ}
  have hTc : ∀ x, Convex ℝ (T x) := by
    intro x
    by_cases hx : x ∈ sphere (0 : E) 1
    · have : T x = ball (J x) δ := by ext z; simp only [T, mem_ofPred_eq, hx, true_imp_iff, mem_ball, dist_eq_norm]
      rw [this]; exact convex_ball _ _
    · have : T x = univ := by ext z; simp only [T, mem_ofPred_eq, hx, false_imp_iff, mem_univ]
      rw [this]; exact convex_univ
  have hTl : ∀ x, ∃ c : E, ∀ᶠ y in nhds x, c ∈ T y := by
    intro x
    by_cases hx : x ∈ sphere (0 : E) 1
    · refine ⟨J x, ?_⟩
      have h1 : ∀ᶠ y in nhdsWithin x (sphere (0 : E) 1), ‖J x - J y‖ < δ := by
        have := (continuousWithinAt_const (b := J x)).sub (hJ x hx) |>.norm
        refine this.eventually_lt_const ?_
        simpa using hδ0
      exact eventually_nhdsWithin_iff.1 h1
    · refine ⟨0, ?_⟩
      filter_upwards [isClosed_sphere.isOpen_compl.mem_nhds hx] with y hy hy'
      exact absurd hy' hy
  obtain ⟨J', hJ'⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const
    (n := 1) (modelWithCornersSelf ℝ E) hTc hTl
  have hJs : ContDiff ℝ 1 J' := J'.contMDiff.contDiff
  let w : E → E := fun x => J' x - ⟪x, J' x⟫ • x
  have hws : ContDiff ℝ 1 w := hJs.sub ((contDiff_id.inner ℝ hJs).smul contDiff_id)
  have hw0 : ∀ x ∈ sphere (0 : E) 1, w x ≠ 0 := by
    intro x hx h0
    have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
    have h1 := tangential_le hx1 (J' x - J x)
    have h2 : J' x - J x - ⟪x, J' x - J x⟫ • x = w x - (J x - ⟪x, J x⟫ • x) := by
      simp only [w, inner_sub_right, sub_smul]; abel
    rw [h2, h0, zero_sub, norm_neg] at h1
    have h3 : δ ≤ ‖J x - ⟪x, J x⟫ • x‖ := hmin hx
    have h4 : ‖J' x - J x‖ < δ := hJ' x hx
    linarith
  have hwo : ∀ x ∈ sphere (0 : E) 1, ⟪x, w x⟫ = 0 := by
    intro x hx
    have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
    simp only [w, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hx1]
    ring
  let u : E → E := fun x => ‖w x‖⁻¹ • w x
  have hus : ∀ x ∈ sphere (0 : E) 1, ContDiffAt ℝ 1 u x := fun x hx =>
    ((hws.contDiffAt.norm ℝ (hw0 x hx)).inv (norm_ne_zero_iff.2 (hw0 x hx))).smul hws.contDiffAt
  have hu1 : ∀ x ∈ sphere (0 : E) 1, ‖u x‖ = 1 := by
    intro x hx
    simp only [u, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 (hw0 x hx))
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (f := u) hS (by
    intro x hx
    obtain ⟨K, t, ht, h⟩ := (hus x hx).exists_lipschitzOnWith
    exact ⟨K, t, nhdsWithin_le_nhds ht, h⟩)
  let v : E → E := fun x => ‖x‖ • u (‖x‖⁻¹ • x)
  have hmem : ∀ x : E, x ≠ 0 → ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by
    intro x hx
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
  have hself : ∀ x : E, x ≠ 0 → ‖x‖ • ‖x‖⁻¹ • x = x := fun x hx =>
    smul_inv_smul₀ (norm_ne_zero_iff.2 hx) x
  have hvn : ∀ x, ‖v x‖ = ‖x‖ := by
    intro x
    by_cases hx : x = 0
    · simp [v, hx]
    · simp only [v, norm_smul, norm_norm]; rw [hu1 _ (hmem x hx), mul_one]
  have hvo : ∀ x, ⟪x, v x⟫ = 0 := by
    intro x
    by_cases hx : x = 0
    · simp [v, hx]
    · have h1 := hwo _ (hmem x hx)
      rw [real_inner_smul_left] at h1
      have h2 := (mul_eq_zero.1 h1).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 hx))
      simp only [v, u, inner_smul_right, h2, mul_zero]
  have hvd : ∀ x ≠ 0, DifferentiableAt ℝ v x := by
    intro x hx
    have h1 : DifferentiableAt ℝ (fun x : E => ‖x‖) x := differentiableAt_id.norm ℝ hx
    have h2 : DifferentiableAt ℝ (fun x : E => ‖x‖⁻¹ • x) x :=
      (h1.inv (norm_ne_zero_iff.2 hx)).smul differentiableAt_id
    have h3 : DifferentiableAt ℝ u ((fun x : E => ‖x‖⁻¹ • x) x) :=
      (hus _ (hmem x hx)).differentiableAt one_ne_zero
    exact h1.smul (DifferentiableAt.comp (f := fun x : E => ‖x‖⁻¹ • x) x h3 h2)
  have hvl : LipschitzWith (2 * K + 1) v := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm]
    push_cast
    have hK0 : (0 : ℝ) ≤ K := K.2
    by_cases hx : x = 0
    · have : v x = 0 := by simp [v, hx]
      rw [this, hx, zero_sub, zero_sub, norm_neg, norm_neg, hvn]
      nlinarith [norm_nonneg y, mul_nonneg hK0 (norm_nonneg y)]
    by_cases hy : y = 0
    · have : v y = 0 := by simp [v, hy]
      rw [this, hy, sub_zero, sub_zero, hvn]
      nlinarith [norm_nonneg x, mul_nonneg hK0 (norm_nonneg x)]
    set p := ‖x‖⁻¹ • x with hp
    set q := ‖y‖⁻¹ • y with hq
    have hq1 : ‖q‖ = 1 := mem_sphere_zero_iff_norm.1 (hmem y hy)
    have h1 : v x - v y = ‖x‖ • (u p - u q) + (‖x‖ - ‖y‖) • u q := by
      simp only [v, smul_sub, sub_smul]; abel
    have h2 : ‖u p - u q‖ ≤ K * ‖p - q‖ := by
      have := hK.dist_le_mul p (hmem x hx) q (hmem y hy)
      rwa [dist_eq_norm, dist_eq_norm] at this
    have h3 : ‖x‖ • (p - q) = (x - y) - (‖x‖ - ‖y‖) • q := by
      rw [smul_sub, hself x hx, sub_smul, hself y hy]; abel
    have h4 : |‖x‖ - ‖y‖| ≤ ‖x - y‖ := abs_norm_sub_norm_le x y
    have h5 : ‖x‖ * ‖p - q‖ ≤ 2 * ‖x - y‖ := by
      calc ‖x‖ * ‖p - q‖ = ‖‖x‖ • (p - q)‖ := by rw [norm_smul, norm_norm]
        _ ≤ ‖x - y‖ + ‖(‖x‖ - ‖y‖) • q‖ := by rw [h3]; exact norm_sub_le _ _
        _ ≤ _ := by rw [norm_smul, hq1, Real.norm_eq_abs]; linarith
    calc ‖v x - v y‖ ≤ ‖x‖ * ‖u p - u q‖ + |‖x‖ - ‖y‖| * ‖u q‖ := by
          rw [h1]
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, norm_norm, Real.norm_eq_abs]
      _ ≤ ‖x‖ * (K * ‖p - q‖) + ‖x - y‖ * 1 := by
          rw [hu1 q (hmem y hy)]; gcongr
      _ = K * (‖x‖ * ‖p - q‖) + ‖x - y‖ := by ring
      _ ≤ K * (2 * ‖x - y‖) + ‖x - y‖ := by gcongr
      _ = _ := by ring
  exact (Nat.not_even_iff_odd.2 hodd) (even_of_field hvl hvd hvo hvn)

end core

end HairyBall

open OMA.S_mo_283228 Metric in
theorem even_case (n : ℕ) (hn : n % 2 = 0) (h1 : 1 ≤ n)
    (φ : TS n → Metric.sphere (0 : E n) 1 × Torus n) (hφ : IsFiberwiseCovering φ) : False := by
  obtain ⟨F, G, hG, hF, hGc, hG0, hGF, hFG⟩ := triv_exists φ hφ
  let w : Fin n → ℝ := fun _ => 1
  have hw : w ≠ 0 := fun h => one_ne_zero (congrFun h ⟨0, h1⟩)
  have hne : ∀ x : Metric.sphere (0 : E n) 1, G (x, w) ≠ 0 := by
    intro x h
    have a := hFG (x, w)
    have b := hFG (x, 0)
    have e : tp x (G (x, w)) (hG (x, w)) = tp x (G (x, 0)) (hG (x, 0)) := by
      apply Subtype.ext
      simp only [tp, h, hG0 x]
    apply hw
    calc w = F (tp x (G (x, w)) (hG (x, w))) := a.symm
      _ = F (tp x (G (x, 0)) (hG (x, 0))) := by rw [e]
      _ = 0 := b
  classical
  let J : E n → E n := fun x => if h : x ∈ Metric.sphere (0 : E n) 1 then G (⟨x, h⟩, w) else 0
  have hJ : ContinuousOn J (Metric.sphere (0 : E n) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous fun x : Metric.sphere (0 : E n) 1 => G (x, w) := hGc.comp (by fun_prop)
    refine hc.congr fun x => ?_
    have hx : J x.1 = G (x, w) := by
      simp only [J]
      rw [dif_pos x.2]
    exact hx.symm
  have hodd : Odd (Module.finrank ℝ (E n)) := by
    rw [finrank_euclideanSpace, Fintype.card_fin, Nat.odd_iff]
    omega
  obtain ⟨x, hx, c, hc⟩ := HairyBall.exists_radial hodd hJ
  have hJx : J x = G (⟨x, hx⟩, w) := dif_pos hx
  have hp : inner ℝ x (J x) = 0 := by rw [hJx]; exact hG (⟨x, hx⟩, w)
  have hxn : ‖x‖ = 1 := by simpa using hx
  rw [hc, inner_smul_right, real_inner_self_eq_norm_sq, hxn] at hp
  have hc0 : c = 0 := by simpa using hp
  apply hne ⟨x, hx⟩
  rw [← hJx, hc, hc0, zero_smul]

end OMA.P_mo_283228_R1_H1

theorem OMA.solution : OMA.R_mo_283228_R1.H1 := by
  rintro n hn h1 ⟨φ, hφ⟩
  exact (OMA.P_mo_283228_R1_H1.even_case n hn h1 φ hφ).elim
