import OMAStatements.S_mo_434888
import Mathlib

-- Reduction mo-434888.R1 of Representing homotopy classes of Kähler manifolds by harmonic maps
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_434888_R1

/-!
Use the heat equation on the open time interval (0,3), observing slices at 1 and 2.
All three hypotheses use the same local coordinate formula for velocity.

* H1 concerns one short evolution for one continuous function of finitely many point
  evaluations. The evolution may depend on this test. Its slices must stay in one
  compact set of continuous maps chosen before the tests. Only this step uses curvature.
* H2 is interior compactness in the form of closedness of the relation on the two slices.
* H3 asks for a lower semicontinuous Lyapunov function. The intended candidate is
  a bounded increasing transform of the relaxed Dirichlet energy.

The proof eliminates edges without successors in each finite projection. A continuous
penalty shows that this operation preserves the test condition. Compactness recovers
a family of successive edges with exact agreement on the entire domain. Minimizing
the Lyapunov function over their initial slices forces a stationary segment.

Finite chart covers give small copies of both compact manifolds. We transport the
charts, inner products and homotopy explicitly, so the three hypotheses can all be
stated in Type while the conclusion holds in arbitrary independent universes.
-/

open OMA.S_mo_434888 Bundle Manifold Filter Topology
open scoped BigOperators ContDiff Manifold
universe u v
noncomputable section

variable {m n : ℕ} {S : Type u} {X : Type v}
  [TopologicalSpace S] [ChartedSpace (DomainCoordinates m) S]
  [IsManifold (domainModel m) ∞ S]
  [TopologicalSpace X] [ChartedSpace (Coordinates n) X]
  [IsManifold (realModel n) ∞ X]
  (g : SmoothDomainMetric (m := m) (S := S))
  (h : SmoothTargetMetric (n := n) (X := X))

lemma component_zero (a : Fin n ⊕ Fin n) : targetComponent 0 a = 0 := by
  cases a <;> simp [targetComponent]

-- The coordinate map is constant as a germ. Differentiate this equality twice.
lemma harmonic_local (f : S → X) (hf : ∀ p, f =ᶠ[𝓝 p] (fun _ => f p)) :
    IsHarmonic g h f := by
  refine ⟨fun p => contMDiffAt_const.congr_of_eventuallyEq (hf p), ?_⟩
  intro p
  let e := chartAt (DomainCoordinates m) p
  let d := chartAt (Coordinates n) (f p)
  let F := fun z => d (f (e.symm z))
  have hp : p ∈ e.source := mem_chart_source _ _
  have he : Tendsto e.symm (𝓝 (e p)) (𝓝 p) := by
    simpa only [e.left_inv hp] using (e.continuousAt_symm (e.map_source hp)).tendsto
  have hF : F =ᶠ[𝓝 (e p)] (fun _ => d (f p)) := by
    filter_upwards [he.eventually (hf p)] with z hz
    exact congrArg d hz
  have hd : fderiv ℝ F =ᶠ[𝓝 (e p)] 0 := by
    simpa using hF.fderiv (𝕜 := ℝ)
  have hd2 (j : Fin m) :
      fderiv ℝ (fun z => fderiv ℝ F z (domainBasis j)) (e p) = 0 := by
    have hj : (fun z => fderiv ℝ F z (domainBasis j)) =ᶠ[𝓝 (e p)] (fun _ => 0) := by
      filter_upwards [hd] with z hz
      simp [hz]
    simpa using hj.fderiv_eq (𝕜 := ℝ)
  have first (i : Fin m) : fderiv ℝ F (e p) (domainBasis i) = 0 := by
    rw [hd.eq_of_nhds]
    rfl
  have second (i j : Fin m) :
      fderiv ℝ (fun z => fderiv ℝ F z (domainBasis j)) (e p) (domainBasis i) = 0 := by
    rw [hd2 j]
    rfl
  dsimp only
  intro a
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  refine mul_eq_zero_of_right _ ?_
  have aux (i : Fin m) (b : Fin n ⊕ Fin n) :
      targetComponent (fderiv ℝ F (e p) (domainBasis i)) b = 0 := by
    rw [first, component_zero]
  have aux2 : targetComponent
      (fderiv ℝ (fun z => fderiv ℝ F z (domainBasis j)) (e p) (domainBasis i)) a = 0 := by
    rw [second, component_zero]
  rw [aux2, Finset.sum_eq_zero (f := fun k => christoffel domainBasis (domainCoefficients g p)
    (e p) k i j * targetComponent (fderiv ℝ F (e p) (domainBasis k)) a)
    (fun k _ => mul_eq_zero_of_right _ (aux k a)), sub_zero, zero_add]
  apply Finset.sum_eq_zero
  intro b _
  apply Finset.sum_eq_zero
  intro c _
  exact mul_eq_zero_of_right _ (aux j c)

section Diagonal
include n
omit [IsManifold (realModel n) ∞ X]
variable [T2Space X] [CompactSpace X]

-- Interpolate in a convex coordinate ball with a cutoff on the product.
set_option maxHeartbeats 800000 in
lemma local_move (x : X) :
    ∃ P : C(X × X, X), (ContinuousMap.fst : C(X × X, X)).Homotopic P ∧
      (∀ y, P (y,y) = y) ∧ ∀ᶠ z : X × X in 𝓝 (x,x), P z = z.2 := by
  classical
  let e := chartAt (Coordinates n) x
  have hx : x ∈ e.source := mem_chart_source _ _
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds (e.map_source hx))
  let U := e.source ∩ e ⁻¹' Metric.ball (e x) r
  have hu : IsOpen U := e.isOpen_inter_preimage Metric.isOpen_ball
  have hxu : x ∈ U := ⟨hx, Metric.mem_ball_self hr⟩
  obtain ⟨D, hd, hdc, hdu⟩ := exists_mem_nhds_isClosed_subset
    ((hu.prod hu).mem_nhds (show (x,x) ∈ U ×ˢ U from ⟨hxu,hxu⟩))
  obtain ⟨K, hk, hkc, hkd⟩ := exists_mem_nhds_isClosed_subset (interior_mem_nhds.mpr hd)
  obtain ⟨ρ, h0, h1, hρ⟩ := exists_continuous_zero_one_of_isClosed
    isOpen_interior.isClosed_compl hkc (Set.disjoint_left.mpr fun _ hz hzK => hz (hkd hzK))
  let L := fun (t : ℝ) (z : X × X) =>
    (1 - t * ρ z) • e z.1 + (t * ρ z) • e z.2
  let A := fun (t : ℝ) (z : X × X) => if z ∈ U ×ˢ U then e.symm (L t z) else z.1
  have outside (t : ℝ) (z : X × X) (hz : z ∉ D) : A t z = z.1 := by
    have hρz : ρ z = 0 := h0 (show z ∈ (interior D)ᶜ from fun h => hz (interior_subset h))
    by_cases hu' : z ∈ U ×ˢ U
    · simp only [A, if_pos hu']
      simp [L, hρz, e.left_inv hu'.1.1]
    · exact if_neg hu'
  have ca : Continuous (fun w : unitInterval × (X × X) => A w.1 w.2) := by
    refine continuous_iff_continuousAt.mpr fun w => ?_
    by_cases hw : w.2 ∈ U ×ˢ U
    · have hc : ContinuousAt (fun w : unitInterval × (X × X) => L w.1 w.2) w := by
        have ca := (e.continuousAt hw.1.1).comp (x := w)
          (f := fun v : unitInterval × (X × X) => v.2.1) (continuous_fst.comp continuous_snd).continuousAt
        have cb := (e.continuousAt hw.2.1).comp (x := w)
          (f := fun v : unitInterval × (X × X) => v.2.2) (continuous_snd.comp continuous_snd).continuousAt
        have ct : ContinuousAt (fun v : unitInterval × (X × X) => (v.1 : ℝ) * ρ v.2) w := by
          fun_prop
        exact ((continuousAt_const.sub ct).smul ca).add (ct.smul cb)
      have ht : L w.1 w.2 ∈ e.target := by
        have hle := mul_le_one₀ w.1.2.2 (hρ w.2).1 (hρ w.2).2
        exact hball ((convex_ball (e x) r) hw.1.2 hw.2.2 (sub_nonneg.mpr hle)
          (mul_nonneg w.1.2.1 (hρ w.2).1) (sub_add_cancel ..))
      apply ((e.continuousAt_symm ht).comp (x := w)
        (f := fun v : unitInterval × (X × X) => L v.1 v.2) hc).congr
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        ((hu.prod hu).mem_nhds hw)] with v hv
      exact (if_pos hv).symm
    · apply (continuous_fst.comp continuous_snd).continuousAt.congr
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (hdc.isOpen_compl.mem_nhds (show w.2 ∈ Dᶜ from fun a => hw (hdu a)))] with v hv
      exact (outside v.1 v.2 hv).symm
  let P : C(X × X, X) := ⟨fun z => A (1 : unitInterval) z,
    ca.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨P, ⟨⟨⟨_, ca⟩, ?_, fun _ => rfl⟩⟩, ?_, ?_⟩
  · intro z
    change A (0 : unitInterval) z = z.1
    by_cases hz : z ∈ U ×ˢ U
    · simp only [A, if_pos hz]
      simp [L, e.left_inv hz.1.1]
    · exact if_neg hz
  · intro y
    change A (1 : unitInterval) (y,y) = y
    by_cases hy : (y,y) ∈ U ×ˢ U
    · simp only [A, if_pos hy]
      simp [L, ← add_smul, e.left_inv hy.1.1]
    · exact if_neg hy
  · filter_upwards [hk] with z hz
    have hu' := hdu (interior_subset (hkd hz))
    have hρz : ρ z = 1 := h1 hz
    change A (1 : unitInterval) z = z.2
    simp only [A, if_pos hu']
    simp [L, hρz, e.left_inv hu'.2.1]

-- Compose finitely many local moves. They fix the diagonal, so earlier agreements persist.
lemma diagonal_move :
    ∃ P : C(X × X, X), (ContinuousMap.fst : C(X × X, X)).Homotopic P ∧
      ∀ x : X, ∀ᶠ z : X × X in 𝓝 (x,x), P z = z.2 := by
  let R := fun s : Set X => ∃ P : C(X × X, X),
    (ContinuousMap.fst : C(X × X, X)).Homotopic P ∧
    (∀ x, P (x,x) = x) ∧ ∀ x ∈ s, ∀ᶠ z : X × X in 𝓝 (x,x), P z = z.2
  suffices R Set.univ by
    obtain ⟨P, hP, _, hp⟩ := this
    exact ⟨P, hP, fun x => hp x (Set.mem_univ x)⟩
  refine isCompact_univ.induction_on (p := R) ?_ ?_ ?_ ?_
  · exact ⟨ContinuousMap.fst, .refl _, fun _ => rfl, by simp⟩
  · rintro s t hst ⟨P,hP,hp,hs⟩
    exact ⟨P, hP, hp, fun x hx => hs x (hst hx)⟩
  · rintro s t ⟨P,hP,hp,hs⟩ ⟨Q,hQ,hq,ht⟩
    let T := P.prodMk (ContinuousMap.snd : C(X × X, X))
    refine ⟨Q.comp T, hP.trans (hQ.comp (.refl T)), ?_, ?_⟩
    · intro x
      change Q (P (x,x), x) = x
      rw [hp, hq]
    · rintro x (hx|hx)
      · filter_upwards [hs x hx] with z hz
        change Q (P z,z.2) = z.2
        rw [hz, hq]
      · have he := T.continuous.continuousAt (x := (x,x))
        have hT : T (x,x) = (x,x) := Prod.ext (hp x) rfl
        have hl : Tendsto T (𝓝 (x,x)) (𝓝 (x,x)) := by
          simpa only [hT] using he.tendsto
        exact hl.eventually (ht x hx)
  · intro x _
    obtain ⟨P,hP,hp,hn⟩ := local_move (n := n) x
    refine ⟨{y | ∀ᶠ z : X × X in 𝓝 (y,y), P z = z.2}, ?_, P, hP, hp, fun _ h => h⟩
    exact mem_nhdsWithin_of_mem_nhds ((continuous_id.prodMk continuous_id).continuousAt
      (x := x) |>.tendsto |>.eventually hn.eventually_nhds)

-- Compactness of the source makes one neighborhood work at all points.
lemma class_closed [T2Space S] [CompactSpace S] (α : C(S,X)) :
    IsClosed {f : C(S,X) | α.Homotopic f} := by
  obtain ⟨P, hp, he⟩ := diagonal_move (n := n) (X := X)
  refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun f hf => ?_)
  have ev : Continuous (fun z : C(S,X) × S => (z.1 z.2, f z.2)) :=
    continuous_eval.prodMk (f.continuous.comp continuous_snd)
  have hnear : ∀ᶠ g : C(S,X) in 𝓝 f, ∀ x ∈ (Set.univ : Set S), P (g x, f x) = f x :=
    isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun (g : C(S,X)) (x : S) => P (g x, f x) = f x) fun x _ =>
      (ev.continuousAt (x := (f,x))).tendsto.eventually (he (f x))
  filter_upwards [hnear] with g hg
  intro hag
  have heq : P.comp (g.prodMk f) = f := ContinuousMap.ext fun x => hg x (Set.mem_univ _)
  exact hf (hag.trans (heq ▸ (hp.comp (.refl (g.prodMk f)) : g.Homotopic _)))

end Diagonal

section Recurrence
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {ι : Type*}

lemma finite_intersection {W : Type*} [TopologicalSpace W] [T2Space W]
    (L : Finset ι → Set W) (hc : ∀ i, IsCompact (L i))
    (hm : Antitone L) (hn : ∀ i, (L i).Nonempty) : (⋂ i, L i).Nonempty := by
  classical
  exact IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed L
    (fun i j => ⟨i ∪ j, hm Finset.subset_union_left, hm Finset.subset_union_right⟩)
    hn hc (fun i => (hc i).isClosed)

-- A test may require a different collection of edges. Take closures of the unions
-- over all refinements, then intersect. Successors pass to the limit by compact projection.
lemma match_limit (B : Set (Y × Y)) (hb : IsCompact B)
    (Q : ι → Y → Y → Prop) (hq : ∀ i, IsClosed {p : Y × Y | Q i p.1 p.2})
    (sep : ∀ y z, (∀ i, Q i y z) → y = z)
    (runs : ∀ D : Finset ι, ∃ A : Set (Y × Y), A.Nonempty ∧ A ⊆ B ∧
      ∀ a ∈ A, ∃ b ∈ A, ∀ i ∈ D, Q i a.2 b.1) :
    ∃ L : Set (Y × Y), L.Nonempty ∧ L ⊆ B ∧ IsCompact L ∧
      ∀ a ∈ L, ∃ b ∈ L, a.2 = b.1 := by
  classical
  choose A ha using runs
  let U := fun D : Finset ι => {a | ∃ J, D ⊆ J ∧ a ∈ A J}
  let L := fun D => closure (U D)
  have sub (D) : L D ⊆ B := by
    apply closure_minimal _ hb.isClosed
    rintro a ⟨J, -, hj⟩
    exact (ha J).2.1 hj
  have hc (D) : IsCompact (L D) := hb.of_isClosed_subset isClosed_closure (sub D)
  have hm : Antitone L := by
    intro D J hd
    apply closure_mono
    rintro a ⟨I, hi, h⟩
    exact ⟨I, hd.trans hi, h⟩
  have hn (D) : (L D).Nonempty := by
    obtain ⟨a,h⟩ := (ha D).1
    exact ⟨a, subset_closure (show a ∈ U D from ⟨D, le_rfl, h⟩)⟩
  have sub' : (⋂ D, L D) ⊆ B := (Set.iInter_subset L ∅).trans (sub _)
  refine ⟨⋂ D, L D, finite_intersection L hc hm hn, sub',
    hb.of_isClosed_subset (isClosed_iInter fun D => (hc D).isClosed) sub', ?_⟩
  intro a ha'
  let N := fun D : Finset ι => L D ∩ ⋂ i ∈ D, {b : Y × Y | Q i a.2 b.1}
  have nc (D) : IsCompact (N D) :=
    (hc D).inter_right (isClosed_iInter fun i => isClosed_iInter fun _ =>
      (hq i).preimage (continuous_const.prodMk continuous_fst))
  have nm : Antitone N := by
    intro D J hd b h
    refine ⟨hm hd h.1, Set.mem_iInter₂.mpr fun i hi => ?_⟩
    exact Set.mem_iInter₂.mp h.2 i (hd hi)
  have nn (D) : (N D).Nonempty := by
    let R := (B ×ˢ L D) ∩ ⋂ i ∈ D, {p : (Y × Y) × (Y × Y) | Q i p.1.2 p.2.1}
    have rc : IsCompact R :=
      (hb.prod (hc D)).inter_right (isClosed_iInter fun i => isClosed_iInter fun _ =>
        (hq i).preimage ((continuous_snd.comp continuous_fst).prodMk
          (continuous_fst.comp continuous_snd)))
    have hu : U D ⊆ Prod.fst '' R := by
      rintro x ⟨J, hd, hx⟩
      obtain ⟨y,hy,hq'⟩ := (ha J).2.2 x hx
      have hyl : y ∈ L D := subset_closure (show y ∈ U D from ⟨J, hd, hy⟩)
      exact ⟨(x,y), ⟨⟨(ha J).2.1 hx,hyl⟩,
        Set.mem_iInter₂.mpr fun i hi => hq' i (hd hi)⟩, rfl⟩
    have haD : a ∈ L D := Set.mem_iInter.mp ha' D
    obtain ⟨⟨x,y⟩, hxy, rfl⟩ := closure_minimal hu (rc.image continuous_fst).isClosed haD
    exact ⟨y, hxy.1.2, Set.mem_iInter₂.mpr fun i hi => Set.mem_iInter₂.mp hxy.2 i hi⟩
  obtain ⟨b,hb'⟩ := finite_intersection N nc nm nn
  have h (D) := Set.mem_iInter.mp hb' D
  exact ⟨b, Set.mem_iInter.mpr fun D => (h D).1,
    sep _ _ fun i => Set.mem_iInter₂.mp (h {i}).2 i (Finset.mem_singleton_self i)⟩

end Recurrence

section Pruning
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [NormalSpace Y]

-- Penalize the ends of the nondecreasing edges if none of them can be followed.
-- The penalty vanishes on every possible start and makes every edge decreasing.
lemma prune_once (R : Set (Y × Y)) (hr : IsCompact R)
    (ht : ∀ f : C(Y,ℝ), ∃ a ∈ R, f a.1 ≤ f a.2) (f : C(Y,ℝ)) :
    ∃ a ∈ R ∩ Prod.snd ⁻¹' (Prod.fst '' R), f a.1 ≤ f a.2 := by
  classical
  let D := R ∩ {a : Y × Y | f a.1 ≤ f a.2}
  have hc : IsCompact D := hr.inter_right (isClosed_le (by fun_prop) (by fun_prop))
  by_contra hn
  have hd : Disjoint (Prod.fst '' R) (Prod.snd '' D) := by
    apply Set.disjoint_left.mpr
    rintro _ h ⟨a,ha,rfl⟩
    exact hn ⟨a, ⟨ha.1,h⟩, ha.2⟩
  obtain ⟨w,hw0,hw1,hw⟩ := exists_continuous_zero_one_of_isClosed
    (hr.image continuous_fst).isClosed (hc.image continuous_snd).isClosed hd
  obtain ⟨b,hb,-⟩ := ht f
  obtain ⟨c,-,hm⟩ := hr.exists_isMaxOn ⟨b,hb⟩
    (f := fun a => f a.2 - f a.1) (by fun_prop)
  let M := |f c.2 - f c.1| + 1
  let g : C(Y,ℝ) := ⟨fun x => f x - M * w x, by fun_prop⟩
  obtain ⟨a,ha,hg⟩ := ht g
  have h0 : w a.1 = 0 := hw0 ⟨a,ha,rfl⟩
  change f a.1 - M * w a.1 ≤ f a.2 - M * w a.2 at hg
  rw [h0, mul_zero, sub_zero] at hg
  have hpos : 0 ≤ M := by unfold M; positivity
  have haD : a ∈ D := ⟨ha,hg.trans (sub_le_self _ (mul_nonneg hpos (hw a.2).1))⟩
  have h1 : w a.2 = 1 := hw1 ⟨a,haD,rfl⟩
  rw [h1,mul_one] at hg
  have hbound : f a.2 - f a.1 ≤ |f c.2 - f c.1| :=
    le_trans (show f a.2 - f a.1 ≤ f c.2 - f c.1 from hm ha) (le_abs_self _)
  unfold M at hg
  linarith

-- Keep deleting edges without successors, then use compactness on each fiber.
lemma prune_limit (R : Set (Y × Y)) (hr : IsCompact R)
    (ht : ∀ f : C(Y,ℝ), ∃ a ∈ R, f a.1 ≤ f a.2) :
    ∃ L : Set (Y × Y), L.Nonempty ∧ L ⊆ R ∧ ∀ a ∈ L, ∃ b ∈ L, b.1 = a.2 := by
  let U : ℕ → Set (Y × Y) := Nat.rec R (fun _ s => s ∩ Prod.snd ⁻¹' (Prod.fst '' s))
  have mono (i) : U (i+1) ⊆ U i := Set.inter_subset_left
  have hc (i) : IsCompact (U i) := by
    induction i with
    | zero => exact hr
    | succ i ih =>
      exact ih.inter_right ((ih.image continuous_fst).isClosed.preimage continuous_snd)
  have hp (i) : ∀ f : C(Y,ℝ), ∃ a ∈ U i, f a.1 ≤ f a.2 := by
    induction i with
    | zero => exact ht
    | succ i ih => exact prune_once (U i) (hc i) ih
  have hn (i) : (U i).Nonempty := by
    obtain ⟨a,h,-⟩ := hp i 0
    exact ⟨a,h⟩
  refine ⟨⋂ i, U i, IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    U mono hn hr (fun i => (hc i).isClosed), Set.iInter_subset U 0, ?_⟩
  intro a ha
  let V := fun i => U i ∩ {b : Y × Y | b.1 = a.2}
  have vc (i) : IsCompact (V i) :=
    (hc i).inter_right (isClosed_eq continuous_fst continuous_const)
  have vn (i) : (V i).Nonempty := by
    have h : a ∈ U i ∩ Prod.snd ⁻¹' (Prod.fst '' U i) := Set.mem_iInter.mp ha (i+1)
    obtain ⟨b,hb,he⟩ := h.2
    exact ⟨b,hb,he⟩
  obtain ⟨b,hb⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed V
    (fun i _ h => ⟨mono i h.1,h.2⟩) vn (vc 0) fun i => (vc i).isClosed
  exact ⟨b, Set.mem_iInter.mpr fun i => (Set.mem_iInter.mp hb i).1,
    (Set.mem_iInter.mp hb 0).2⟩

end Pruning

-- Project onto finitely many points, get exact successors there and lift back.
-- Lower semicontinuity suffices for the final minimization.
lemma match_maps [CompactSpace S] [T2Space S] [CompactSpace X] [T2Space X]
    (B : Set (C(S,X) × C(S,X))) (hb : IsCompact B)
    (E : C(S,X) → ℝ) (he : LowerSemicontinuous E)
    (runs : ∀ (D : Finset S) (φ : C((↥D → X),ℝ)), ∃ a ∈ B,
      φ (fun p => a.1 p) ≤ φ (fun p => a.2 p)) :
    ∃ a ∈ B, E a.1 ≤ E a.2 := by
  let Q := fun (p : S) (x y : C(S,X)) => x p = y p
  have hq (p) : IsClosed {a : C(S,X) × C(S,X) | Q p a.1 a.2} := by
    unfold Q
    exact isClosed_eq (by fun_prop) (by fun_prop)
  have sep (x y) (hxy : ∀ p, Q p x y) : x = y := ContinuousMap.ext hxy
  have runs' : ∀ D : Finset S, ∃ A : Set (C(S,X) × C(S,X)), A.Nonempty ∧ A ⊆ B ∧
      ∀ a ∈ A, ∃ b ∈ A, ∀ p ∈ D, Q p a.2 b.1 := by
    intro D
    let r := fun f : C(S,X) => fun p : ↥D => f p
    let samples := fun a : C(S,X) × C(S,X) => (r a.1, r a.2)
    have hc : Continuous samples := by unfold samples r; fun_prop
    have ht : ∀ φ : C((↥D → X),ℝ), ∃ a ∈ samples '' B, φ a.1 ≤ φ a.2 := by
      intro φ
      obtain ⟨a,ha,hle⟩ := runs D φ
      exact ⟨samples a, ⟨a,ha,rfl⟩, hle⟩
    obtain ⟨T,⟨z,hz⟩,htb,hnext⟩ := prune_limit _ (hb.image hc) ht
    obtain ⟨a,ha,rfl⟩ := htb hz
    refine ⟨B ∩ samples ⁻¹' T, ⟨a,ha,hz⟩, Set.inter_subset_left, ?_⟩
    rintro x ⟨hx,hxt⟩
    obtain ⟨y,hy,heq⟩ := hnext (samples x) hxt
    obtain ⟨b,hb',rfl⟩ := htb hy
    exact ⟨b, ⟨hb',hy⟩, fun p hp => congrFun heq.symm ⟨p,hp⟩⟩
  obtain ⟨L,hn,hb',hc,step⟩ := match_limit B hb Q hq sep runs'
  obtain ⟨a,ha,hm⟩ := LowerSemicontinuousOn.exists_isMinOn hn hc
    ((he.comp continuous_fst).lowerSemicontinuousOn L)
  obtain ⟨b,hy,hab⟩ := step a ha
  exact ⟨a, hb' ha, hab.symm ▸ (show E a.1 ≤ E b.1 from hm hy)⟩

-- A short heat solution for one prescribed finite observation.
section Resize
variable {E : Type} [NormedAddCommGroup E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
  {N : Type v} [TopologicalSpace N]

-- A point is determined by its chart index in a finite cover and its coordinates.
include E in
lemma small_charted [CompactSpace M] : Small.{0} M := by
  classical
  obtain ⟨t,ht⟩ := (isCompact_univ : IsCompact (Set.univ : Set M)).elim_finite_subcover
    (fun x : M => (chartAt E x).source) (fun x => (chartAt E x).open_source)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, mem_chart_source E x⟩)
  have hx (x : M) : ∃ i : ↥t, x ∈ (chartAt E (i : M)).source := by
    obtain ⟨i,hi,h⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    exact ⟨⟨i,hi⟩,h⟩
  choose i hi using hx
  let j := Fintype.equivFin ↥t
  apply small_of_injective.{0} (f := fun x => (j (i x), chartAt E (i x : M) x))
  intro x y h
  have hxy : i x = i y := j.injective (congrArg Prod.fst h)
  have he : chartAt E (i x : M) x = chartAt E (i y : M) y := congrArg Prod.snd h
  rw [← hxy] at he
  exact (chartAt E (i x : M)).injOn (hi x) (by rw [hxy]; exact hi y) he

-- Transport the preferred charts as well as the topology.
lemma copy_charts (e : N ≃ₜ M) :
    ∃ _c : ChartedSpace E N,
      (∀ x, chartAt E x = e.toOpenPartialHomeomorph.trans (chartAt E (e x))) ∧
      atlas E N = Set.range (chartAt E : N → _) := by
  let d := fun x : N => e.toOpenPartialHomeomorph.trans (chartAt E (e x))
  let c : ChartedSpace E N := ⟨Set.range d, d, fun x =>
    ⟨Set.mem_univ x, mem_chart_source E (e x)⟩, fun x => ⟨x,rfl⟩⟩
  exact ⟨c, fun _ => rfl, rfl⟩

variable [ChartedSpace E N] (e : N ≃ₜ M)
  (hc : ∀ x, chartAt E x = e.toOpenPartialHomeomorph.trans (chartAt E (e x)))

include hc in
lemma chart_change (x y : N) :
    (chartAt E x).symm.trans (chartAt E y) =
      (chartAt E (e x)).symm.trans (chartAt E (e y)) := by
  rw [hc x, hc y]
  refine OpenPartialHomeomorph.ext _ _ ?_ ?_ ?_
  · intro z
    change chartAt E (e y) (e (e.symm ((chartAt E (e x)).symm z))) = _
    rw [e.apply_symm_apply]
    rfl
  · intro z
    change chartAt E (e x) (e (e.symm ((chartAt E (e y)).symm z))) = _
    rw [e.apply_symm_apply]
    rfl
  · ext z
    simp

include hc in
lemma copy_manifold {𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
    (I : ModelWithCorners 𝕜 E E) (k : ℕ∞ω) [IsManifold I k M]
    (ha : atlas E N = Set.range (chartAt E : N → _)) : IsManifold I k N := by
  refine IsManifold.mk' I k N (gr := ?_)
  constructor
  intro a b h₁ h₂
  rw [ha] at h₁ h₂
  obtain ⟨x,rfl⟩ := h₁
  obtain ⟨y,rfl⟩ := h₂
  rw [chart_change e hc]
  exact HasGroupoid.compatible (chart_mem_atlas E (e x)) (chart_mem_atlas E (e y))

variable [NormedSpace ℝ E]

include hc in
lemma copy_smooth :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e ∧ ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm := by
  constructor
  · intro x
    refine contMDiffAt_iff.mpr ⟨e.continuous.continuousAt, ?_⟩
    have hi := (contMDiffAt_iff.mp
      (contMDiff_id (I := 𝓘(ℝ,E)) (n := ∞) (e x))).2
    have he : (extChartAt 𝓘(ℝ,E) (e x)) ∘ e ∘ (extChartAt 𝓘(ℝ,E) x).symm =
        (extChartAt 𝓘(ℝ,E) (e x)) ∘ id ∘ (extChartAt 𝓘(ℝ,E) (e x)).symm := by
      change (chartAt E (e x)) ∘ e ∘ (chartAt E x).symm = _
      rw [hc x]
      ext1 z
      change chartAt E (e x) (e (e.symm ((chartAt E (e x)).symm z))) = _
      rw [e.apply_symm_apply]
      rfl
    rw [he]
    have hx : extChartAt 𝓘(ℝ,E) x x = extChartAt 𝓘(ℝ,E) (e x) (e x) := by
      change chartAt E x x = _
      rw [hc x]
      rfl
    rw [hx]
    exact hi
  · intro x
    refine contMDiffAt_iff.mpr ⟨e.symm.continuous.continuousAt, ?_⟩
    have hi := (contMDiffAt_iff.mp
      (contMDiff_id (I := 𝓘(ℝ,E)) (n := ∞) x)).2
    have he : (extChartAt 𝓘(ℝ,E) (e.symm x)) ∘ e.symm ∘ (extChartAt 𝓘(ℝ,E) x).symm =
        (extChartAt 𝓘(ℝ,E) x) ∘ id ∘ (extChartAt 𝓘(ℝ,E) x).symm := by
      change (chartAt E (e.symm x)) ∘ e.symm ∘ (chartAt E x).symm = _
      rw [hc, e.apply_symm_apply]
      ext1 z
      change chartAt E x (e (e.symm _)) = _
      rw [e.apply_symm_apply]
      rfl
    rw [he]
    exact hi

variable [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,E) ∞ N]

-- Express a bilinear form in the local trivialization of the double Hom bundle.
set_option maxHeartbeats 600000 in
lemma local_inner (g : ∀ x : M, TangentSpace 𝓘(ℝ,E) x →L[ℝ] TangentSpace 𝓘(ℝ,E) x →L[ℝ] ℝ)
    (x : M) :
    ∀ᶠ y in 𝓝 x, ∀ a b : E,
      ((trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
        (fun p : M => TangentSpace 𝓘(ℝ,E) p →L[ℝ] TangentSpace 𝓘(ℝ,E) p →L[ℝ] ℝ) x)
        ⟨y,g y⟩).2 a b =
      g y ((tangentBundleCore 𝓘(ℝ,E) M).coordChange (achart E x) (achart E y) y a)
        ((tangentBundleCore 𝓘(ℝ,E) M).coordChange (achart E x) (achart E y) y b) := by
  let T := fun p : M => TangentSpace 𝓘(ℝ,E) p
  let D := fun p : M => T p →L[ℝ] ℝ
  let d := trivializationAt (E →L[ℝ] ℝ) D x
  let z := trivializationAt ℝ (fun _ : M => ℝ) x
  have hd : d.baseSet ∈ 𝓝 x :=
    d.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt _ _ _)
  have hz : z.baseSet ∈ 𝓝 x :=
    z.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt _ _ _)
  filter_upwards [(chartAt E x).open_source.mem_nhds (mem_chart_source E x),hd,hz]
    with y hy hyd hyz
  intro a b
  rw [hom_trivializationAt, Trivialization.continuousLinearMap_apply]
  dsimp only [ContinuousLinearMap.comp_apply]
  rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ d hyd]
  unfold d D T
  rw [hom_trivializationAt, Trivialization.continuousLinearMap_apply]
  dsimp only [ContinuousLinearMap.comp_apply]
  rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ z hyz]
  simp only [TangentBundle.symmL_trivializationAt_eq_core (I := 𝓘(ℝ,E)) hy]
  rfl

include hc in
lemma copy_change (x y : N) :
    (tangentBundleCore 𝓘(ℝ,E) N).coordChange (achart E x) (achart E y) y =
    (tangentBundleCore 𝓘(ℝ,E) M).coordChange (achart E (e x)) (achart E (e y)) (e y) := by
  rw [tangentBundleCore_coordChange_achart, tangentBundleCore_coordChange_achart]
  have hf : (extChartAt 𝓘(ℝ,E) y) ∘ (extChartAt 𝓘(ℝ,E) x).symm =
      (extChartAt 𝓘(ℝ,E) (e y)) ∘ (extChartAt 𝓘(ℝ,E) (e x)).symm :=
    congrArg (fun f : OpenPartialHomeomorph E E => (f : E → E)) (chart_change e hc x y)
  have hx : extChartAt 𝓘(ℝ,E) x y = extChartAt 𝓘(ℝ,E) (e x) (e y) := by
    change chartAt E x y = _
    rw [hc]
    rfl
  rw [hf, hx]

-- The tangent transition maps agree, so smoothness of the inner product transfers.
include hc in
set_option maxHeartbeats 900000 in
lemma copy_inner (g : ContMDiffRiemannianMetric 𝓘(ℝ,E) ∞ E (TangentSpace 𝓘(ℝ,E) (M := M))) :
    ∃ k : ContMDiffRiemannianMetric 𝓘(ℝ,E) ∞ E (TangentSpace 𝓘(ℝ,E) (M := N)),
      ∀ x a b, k.inner x a b = g.inner (e x) a b := by
  let g' : ∀ x : N, TangentSpace 𝓘(ℝ,E) x →L[ℝ] TangentSpace 𝓘(ℝ,E) x →L[ℝ] ℝ :=
    fun x => g.inner (e x)
  refine ⟨⟨g', fun x => g.symm (e x), fun x => g.pos (e x),
    fun x => g.isVonNBounded (e x), ?_⟩, fun _ _ _ => rfl⟩
  intro x
  rw [contMDiffAt_section]
  have hg := (contMDiffAt_section (e x)).mp (g.contMDiff (e x))
  apply (hg.comp x ((copy_smooth e hc).1 x)).congr_of_eventuallyEq
  filter_upwards [local_inner g' x,
    e.continuous.continuousAt.eventually (local_inner g.inner (e x))] with y h₁ h₂
  ext a b
  dsimp only [Function.comp_apply]
  rw [h₁ a b, h₂ a b, copy_change e hc]
  rfl

omit [NormedSpace ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,E) ∞ N] in
include hc in
lemma copy_inv (x : N) (z : E) :
    e ((chartAt E x).symm z) = (chartAt E (e x)).symm z := by
  rw [hc x]
  exact e.apply_symm_apply _

-- Equality also holds outside the chart target, including the zero fallback.
omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,E) ∞ N] in
include hc in
lemma copy_deriv (x : N) (z a : E) :
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E x).symm z a : E) =
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E (e x)).symm z a : E) := by
  let f := (chartAt E x).symm
  let d := (chartAt E (e x)).symm
  have hd : ∀ y, e (f y) = d y := copy_inv e hc x
  have hcomp : e ∘ f = (d : E → M) := funext hd
  have hcont : ContinuousAt f z ↔ ContinuousAt d z := by
    have h := e.isInducing.continuousAt_iff (f := (f : E → N)) (x := z)
    rw [hcomp] at h
    exact h
  have he : writtenInExtChartAt 𝓘(ℝ,E) 𝓘(ℝ,E) z f =
      writtenInExtChartAt 𝓘(ℝ,E) 𝓘(ℝ,E) z d := by
    ext1 v
    change chartAt E (f z) (f v) = chartAt E (d z) (d v)
    rw [hc]
    change chartAt E (e (f z)) (e (f v)) = _
    rw [hd, hd]
  have hiff : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) f z ↔
      MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) d z := by
    rw [mdifferentiableAt_iff, mdifferentiableAt_iff, he, hcont]
  classical
  change (if MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) f z then
    fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ,E) 𝓘(ℝ,E) z f) (Set.range (𝓘(ℝ,E) : E → E)) z
    else (0 : E →L[ℝ] E)) a =
    (if MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) d z then
    fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ,E) 𝓘(ℝ,E) z d) (Set.range (𝓘(ℝ,E) : E → E)) z
    else (0 : E →L[ℝ] E)) a
  simp only [hiff, he]

include hc in
lemma copy_metric_components
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,E) ∞ E (TangentSpace 𝓘(ℝ,E) (M := M)))
    (k : ContMDiffRiemannianMetric 𝓘(ℝ,E) ∞ E (TangentSpace 𝓘(ℝ,E) (M := N)))
    (hk : ∀ p a b, k.inner p a b = g.inner (e p) a b) (x : N) (z a b : E) :
    k.inner ((chartAt E x).symm z)
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E x).symm z a)
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E x).symm z b) =
    g.inner ((chartAt E (e x)).symm z)
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E (e x)).symm z a)
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E (e x)).symm z b) := by
  rw [hk]
  let B : M → E → E → ℝ := fun p a b => g.inner p a b
  exact congrArg₂ (B _) (copy_deriv e hc x z a) (copy_deriv e hc x z b) |>.trans
    (congrArg (fun p => B p
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E (e x)).symm z a)
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E (e x)).symm z b)) (copy_inv e hc x z))

end Resize

section Transfer
variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
  [ChartedSpace (DomainCoordinates m) A] [IsManifold (domainModel m) ∞ A]
  [ChartedSpace (Coordinates n) B] [IsManifold (realModel n) ∞ B]
  (j : A ≃ₜ S) (k : B ≃ₜ X)
  (cj : ∀ x, chartAt (DomainCoordinates m) x =
    j.toOpenPartialHomeomorph.trans (chartAt (DomainCoordinates m) (j x)))
  (ck : ∀ x, chartAt (Coordinates n) x =
    k.toOpenPartialHomeomorph.trans (chartAt (Coordinates n) (k x)))
  (g' : SmoothDomainMetric (m := m) (S := A))
  (h' : SmoothTargetMetric (n := n) (X := B))
  (cg : ∀ p, domainCoefficients g' p = domainCoefficients g (j p))
  (ch : ∀ p, metricInChart h' p = metricInChart h (k p))

include ck ch in
lemma lift_curvature (hk : IsKahler h) (hn : HasNegativeBisectionalCurvature h) :
    IsKahler h' ∧ HasNegativeBisectionalCurvature h' := by
  have hem (p : B) : hermitianCoefficients h' p = hermitianCoefficients h (k p) := by
    unfold hermitianCoefficients
    rw [ch]
  have src (p : B) : (chartAt (Coordinates n) p).target =
      (chartAt (Coordinates n) (k p)).target := by
    rw [ck]
    simp
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro p z hz
    rw [ch]
    exact hk.1 (k p) z ((src p) ▸ hz)
  · intro p z hz
    rw [hem]
    exact hk.2 (k p) z ((src p) ▸ hz)
  · intro p z hz
    rw [hem]
    exact hn (k p) z ((src p) ▸ hz)

include cj ck cg ch in
set_option maxHeartbeats 1200000 in
lemma lift_harmonic (f : A → B) (hf : IsHarmonic g' h' f) :
    IsHarmonic g h (fun p => k (f (j.symm p))) := by
  refine ⟨(copy_smooth k ck).1.comp (hf.1.comp (copy_smooth j cj).2), ?_⟩
  intro p
  obtain ⟨q,rfl⟩ := j.surjective p
  have hj : chartAt (DomainCoordinates m) q q =
      chartAt (DomainCoordinates m) (j q) (j q) := by rw [cj]; rfl
  have hk (y : B) : chartAt (Coordinates n) (f q) y =
      chartAt (Coordinates n) (k (f q)) (k y) := by rw [ck]; rfl
  have hi (z : DomainCoordinates m) : (chartAt (DomainCoordinates m) q).symm z =
      j.symm ((chartAt (DomainCoordinates m) (j q)).symm z) := by rw [cj]; rfl
  have hq := hf.2 q
  dsimp only at hq ⊢
  simp only [cg, ch, hj, hk, hi] at hq
  simpa only [j.symm_apply_apply] using hq

end Transfer

def H1 : Prop :=
  ∀ (m n : ℕ) (S : Type) [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [SecondCountableTopology S] [ChartedSpace (DomainCoordinates m) S] [IsManifold (domainModel m) ∞ S]
    (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (Coordinates n) X] [IsManifold (complexModel n) ω X] [IsManifold (realModel n) ∞ X]
    (g : SmoothDomainMetric (m := m) (S := S)) (h : SmoothTargetMetric (n := n) (X := X)),
  let P := fun F : ℝ → C(S,X) =>
    ContMDiffOn ((𝓘(ℝ, ℝ)).prod (domainModel m)) (realModel n) ∞
      (fun z : ℝ × S => F z.1 z.2) (Set.Ioo 0 3 ×ˢ Set.univ) ∧
    ∀ t ∈ Set.Ioo (0:ℝ) 3, ∀ p : S,
      let c := chartAt (DomainCoordinates m) p
      let d := chartAt (Coordinates n) (F t p)
      let x := c p
      let G := domainCoefficients g p
      let H := fun w a b => metricInChart h (F t p) w (targetBasis a) (targetBasis b)
      let D := fun i z => fderiv ℝ (fun v => d (F t (c.symm v))) z (domainBasis i)
      ∀ a, HasDerivAt (fun s => targetComponent (d (F s p)) a)
        (∑ i, ∑ j, ((G x)⁻¹) i j *
          (targetComponent (fderiv ℝ (D j) x (domainBasis i)) a -
            (∑ k, christoffel domainBasis G x k i j * targetComponent (D k x) a) +
            ∑ b, ∑ l, christoffel targetBasis H (d (F t p)) a b l *
              targetComponent (D i x) b * targetComponent (D j x) l)) t
  IsKahler h → HasNegativeBisectionalCurvature h → ∀ α : C(S,X),
    (¬ ∃ f : C(S,X), α.Homotopic f ∧ IsLocallyConstant f) →
    ∃ K : Set C(S,X), IsCompact K ∧
      ∀ (D : Finset S) (φ : C((↥D → X),ℝ)), ∃ F, P F ∧
        (∀ t ∈ Set.Ioo (0:ℝ) 3, F t ∈ K) ∧ α.Homotopic (F 1) ∧
        φ (fun p => F 1 p) ≤ φ (fun p => F 2 p)

-- Interior closedness under a common compact bound on spatial slices.
def H2 : Prop :=
  ∀ (m n : ℕ) (S : Type) [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [SecondCountableTopology S] [ChartedSpace (DomainCoordinates m) S] [IsManifold (domainModel m) ∞ S]
    (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (Coordinates n) X] [IsManifold (realModel n) ∞ X]
    (g : SmoothDomainMetric (m := m) (S := S)) (h : SmoothTargetMetric (n := n) (X := X)),
  let P := fun F : ℝ → C(S,X) =>
    ContMDiffOn ((𝓘(ℝ, ℝ)).prod (domainModel m)) (realModel n) ∞
      (fun z : ℝ × S => F z.1 z.2) (Set.Ioo 0 3 ×ˢ Set.univ) ∧
    ∀ t ∈ Set.Ioo (0:ℝ) 3, ∀ p : S,
      let c := chartAt (DomainCoordinates m) p
      let d := chartAt (Coordinates n) (F t p)
      let x := c p
      let G := domainCoefficients g p
      let H := fun w a b => metricInChart h (F t p) w (targetBasis a) (targetBasis b)
      let D := fun i z => fderiv ℝ (fun v => d (F t (c.symm v))) z (domainBasis i)
      ∀ a, HasDerivAt (fun s => targetComponent (d (F s p)) a)
        (∑ i, ∑ j, ((G x)⁻¹) i j *
          (targetComponent (fderiv ℝ (D j) x (domainBasis i)) a -
            (∑ k, christoffel domainBasis G x k i j * targetComponent (D k x) a) +
            ∑ b, ∑ l, christoffel targetBasis H (d (F t p)) a b l *
              targetComponent (D i x) b * targetComponent (D j x) l)) t
  ∀ K : Set C(S,X), IsCompact K →
    IsClosed {z : C(S,X) × C(S,X) | ∃ F, P F ∧
      (∀ t ∈ Set.Ioo (0:ℝ) 3, F t ∈ K) ∧ (F 1, F 2) = z}

-- Strict energy descent on any segment that moves between the observation times.
def H3 : Prop :=
  ∀ (m n : ℕ) (S : Type) [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [SecondCountableTopology S] [ChartedSpace (DomainCoordinates m) S] [IsManifold (domainModel m) ∞ S]
    (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (Coordinates n) X] [IsManifold (realModel n) ∞ X]
    (g : SmoothDomainMetric (m := m) (S := S)) (h : SmoothTargetMetric (n := n) (X := X)),
  let P := fun F : ℝ → C(S,X) =>
    ContMDiffOn ((𝓘(ℝ, ℝ)).prod (domainModel m)) (realModel n) ∞
      (fun z : ℝ × S => F z.1 z.2) (Set.Ioo 0 3 ×ˢ Set.univ) ∧
    ∀ t ∈ Set.Ioo (0:ℝ) 3, ∀ p : S,
      let c := chartAt (DomainCoordinates m) p
      let d := chartAt (Coordinates n) (F t p)
      let x := c p
      let G := domainCoefficients g p
      let H := fun w a b => metricInChart h (F t p) w (targetBasis a) (targetBasis b)
      let D := fun i z => fderiv ℝ (fun v => d (F t (c.symm v))) z (domainBasis i)
      ∀ a, HasDerivAt (fun s => targetComponent (d (F s p)) a)
        (∑ i, ∑ j, ((G x)⁻¹) i j *
          (targetComponent (fderiv ℝ (D j) x (domainBasis i)) a -
            (∑ k, christoffel domainBasis G x k i j * targetComponent (D k x) a) +
            ∑ b, ∑ l, christoffel targetBasis H (d (F t p)) a b l *
              targetComponent (D i x) b * targetComponent (D j x) l)) t
  ∃ E : C(S,X) → ℝ, LowerSemicontinuous E ∧
    ∀ F, P F → E (F 2) < E (F 1) ∨ Set.EqOn F (fun _ => F 1) (Set.Ioo 1 2)

set_option maxHeartbeats 1600000 in
lemma small_case : H1 → H2 → H3 → type_of% @OMA.S_mo_434888.main.{0,0} := by
  intro h1 h2 h3 m n S _ _ _ _ _ _ X _ _ _ _ _ _ _ g h hk hneg α
  by_cases hl : ∃ f : C(S,X), α.Homotopic f ∧ IsLocallyConstant f
  · obtain ⟨f, haf, hf⟩ := hl
    refine ⟨f, haf, harmonic_local g h f fun p => ?_⟩
    obtain ⟨U,hu,hp,he⟩ := hf.exists_open p
    exact Filter.eventually_of_mem (hu.mem_nhds hp) he
  obtain ⟨K,hk',hr⟩ := h1 m n S X g h hk hneg α hl
  obtain ⟨E,he,hd⟩ := h3 m n S X g h
  let P := fun F : ℝ → C(S,X) =>
    ContMDiffOn ((𝓘(ℝ, ℝ)).prod (domainModel m)) (realModel n) ∞
      (fun z : ℝ × S => F z.1 z.2) (Set.Ioo 0 3 ×ˢ Set.univ) ∧
    ∀ t ∈ Set.Ioo (0:ℝ) 3, ∀ p : S,
      let c := chartAt (DomainCoordinates m) p
      let d := chartAt (Coordinates n) (F t p)
      let x := c p
      let G := domainCoefficients g p
      let H := fun w a b => metricInChart h (F t p) w (targetBasis a) (targetBasis b)
      let D := fun i z => fderiv ℝ (fun v => d (F t (c.symm v))) z (domainBasis i)
      ∀ a, HasDerivAt (fun s => targetComponent (d (F s p)) a)
        (∑ i, ∑ j, ((G x)⁻¹) i j *
          (targetComponent (fderiv ℝ (D j) x (domainBasis i)) a -
            (∑ k, christoffel domainBasis G x k i j * targetComponent (D k x) a) +
            ∑ b, ∑ l, christoffel targetBasis H (d (F t p)) a b l *
              targetComponent (D i x) b * targetComponent (D j x) l)) t
  let B := {z : C(S,X) × C(S,X) | ∃ F, P F ∧
    (∀ t ∈ Set.Ioo (0:ℝ) 3, F t ∈ K) ∧ (F 1,F 2) = z}
  have hB : IsClosed B := h2 m n S X g h K hk'
  have hkB : B ⊆ K ×ˢ K := by
    rintro _ ⟨F,-,hF,rfl⟩
    exact ⟨hF 1 (by norm_num), hF 2 (by norm_num)⟩
  let C₀ := B ∩ Prod.fst ⁻¹' {f : C(S,X) | α.Homotopic f}
  have hc : IsCompact C₀ := ((hk'.prod hk').of_isClosed_subset hB hkB).inter_right
    ((class_closed (n := n) α).preimage continuous_fst)
  have hle : ∃ a ∈ C₀, E a.1 ≤ E a.2 := by
    apply match_maps C₀ hc E he
    intro D φ
    obtain ⟨F,hp,hrange,hα,hle⟩ := hr D φ
    exact ⟨(F 1,F 2), ⟨⟨F,hp,hrange,rfl⟩,hα⟩,hle⟩
  obtain ⟨_,⟨⟨F,hp,-,rfl⟩,hα⟩,hle⟩ := hle
  have hs := (hd F hp).resolve_left (not_lt.mpr hle)
  -- Inside the stationary interval the time derivative vanishes in each target coordinate.
  let t : ℝ := 3/2
  have ht : t ∈ Set.Ioo (1:ℝ) 2 := by norm_num [t]
  have ht' : t ∈ Set.Ioo (0:ℝ) 3 := by norm_num [t]
  have hft : F t = F 1 := hs ht
  refine ⟨F t, hft.symm ▸ (show α.Homotopic (F 1) from hα), ?_, ?_⟩
  · intro p
    have hmf := hp.1.contMDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds (show (t,p) ∈ Set.Ioo (0:ℝ) 3 ×ˢ
        (Set.univ : Set S) from ⟨ht',Set.mem_univ _⟩))
    have hi : ContMDiffAt (domainModel m) ((𝓘(ℝ, ℝ)).prod (domainModel m)) ∞
        (fun x : S => (t,x)) p := contMDiffAt_const.prodMk contMDiffAt_id
    exact hmf.comp (f := fun x : S => (t,x)) p hi
  · intro p
    dsimp only
    intro a
    let d := chartAt (Coordinates n) (F t p)
    have hf : (fun s => targetComponent (d (F s p)) a) =ᶠ[𝓝 t]
        (fun _ => targetComponent (d (F 1 p)) a) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hst
      rw [show F s = F 1 from hs hst]
    exact (hp.2 t ht' p a).unique ((hasDerivAt_const t _).congr_of_eventuallyEq hf)

set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_434888.main := by
  intro h1 h2 h3 m n S _ _ _ _ _ _ X _ _ _ _ _ _ _ g h hk hn α
  have hs := small_case h1 h2 h3
  let _ : Small.{0} S := small_charted (E := DomainCoordinates m)
  let _ : Small.{0} X := small_charted (E := Coordinates n)
  let A := Shrink.{0} S
  let B := Shrink.{0} X
  let _ : TopologicalSpace A := (equivShrink.{0} S).symm.topologicalSpace
  let _ : TopologicalSpace B := (equivShrink.{0} X).symm.topologicalSpace
  let j : A ≃ₜ S := (equivShrink.{0} S).symm.homeomorph
  let k : B ≃ₜ X := (equivShrink.{0} X).symm.homeomorph
  let _ : CompactSpace A := j.symm.compactSpace
  let _ : CompactSpace B := k.symm.compactSpace
  let _ : T2Space A := j.symm.t2Space
  let _ : T2Space B := k.symm.t2Space
  let _ : SecondCountableTopology A := j.secondCountableTopology
  let _ : SecondCountableTopology B := k.secondCountableTopology
  obtain ⟨a, cj, aj⟩ := copy_charts (E := DomainCoordinates m) j
  obtain ⟨b, ck, ak⟩ := copy_charts (E := Coordinates n) k
  let _ : IsManifold (domainModel m) ∞ A := copy_manifold j cj (domainModel m) ∞ aj
  let _ : IsManifold (complexModel n) ω B := copy_manifold k ck (complexModel n) ω ak
  let _ : IsManifold (realModel n) ∞ B := copy_manifold k ck (realModel n) ∞ ak
  obtain ⟨g',hg'⟩ := copy_inner j cj g
  obtain ⟨h',hh'⟩ := copy_inner k ck h
  have cg (p : A) : domainCoefficients g' p = domainCoefficients g (j p) := by
    funext z
    apply Matrix.ext
    intro i l
    exact copy_metric_components j cj g g' hg' p z (domainBasis i) (domainBasis l)
  have ch (p : B) : metricInChart h' p = metricInChart h (k p) :=
    funext fun z => funext fun v => funext fun w => copy_metric_components k ck h h' hh' p z v w
  obtain ⟨hk',hn'⟩ := lift_curvature h k ck h' ch hk hn
  let α' : C(A,B) := ⟨fun x => k.symm (α (j x)), by fun_prop⟩
  obtain ⟨f,haf,hf⟩ := hs m n A B g' h' hk' hn' α'
  let l : C(S,A) := ⟨j.symm,j.symm.continuous⟩
  let r : C(B,X) := ⟨k,k.continuous⟩
  have he : r.comp (α'.comp l) = α := by
    ext p
    change k (k.symm (α (j (j.symm p)))) = α p
    rw [k.apply_symm_apply,j.apply_symm_apply]
  have hom := (ContinuousMap.Homotopic.refl r).comp (haf.comp (.refl l))
  rw [he] at hom
  exact ⟨r.comp (f.comp l), hom, lift_harmonic g h j k cj ck g' h' cg ch f hf⟩

end

end OMA.R_mo_434888_R1
