import OMAReductions.R_mo_239909_R1
import Mathlib

namespace OMA.P_mo_239909_R1_H1

open scoped Manifold ContDiff Topology InnerProductSpace
open Set Metric OMA.S_mo_239909

/-! ### Section 1: Connected-to-countable constancy and leaf-plaque countability -/

private lemma const_of_countable_image_real {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsPreconnected s) {f : X → ℝ} (hf : ContinuousOn f s)
    (hc : (f '' s).Countable) {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    f x = f y := by
  by_contra hne
  have hpre : IsPreconnected (f '' s) := hs.image f hf
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : Icc (f x) (f y) ⊆ f '' s :=
      hpre.Icc_subset (mem_image_of_mem f hx) (mem_image_of_mem f hy)
    have hcnt : (Icc (f x) (f y)).Countable := hc.mono hsub
    have hunc : ¬ (Icc (f x) (f y)).Countable := by
      rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Icc_real hlt, not_le]
      exact Cardinal.aleph0_lt_continuum
    exact hunc hcnt
  · have hsub : Icc (f y) (f x) ⊆ f '' s :=
      hpre.Icc_subset (mem_image_of_mem f hy) (mem_image_of_mem f hx)
    have hcnt : (Icc (f y) (f x)).Countable := hc.mono hsub
    have hunc : ¬ (Icc (f y) (f x)).Countable := by
      rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Icc_real hgt, not_le]
      exact Cardinal.aleph0_lt_continuum
    exact hunc hcnt

private lemma const_of_countable_image_E {X : Type*} [TopologicalSpace X] {k : ℕ} {s : Set X}
    (hs : IsPreconnected s) {f : X → E k} (hf : ContinuousOn f s)
    (hc : (f '' s).Countable) {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    f x = f y := by
  ext i
  have hfi : ContinuousOn (fun p => f p i) s :=
    (EuclideanSpace.proj i).continuous.comp_continuousOn hf
  have hci : ((fun p => f p i) '' s).Countable := by
    have hsub : (fun p => f p i) '' s = (fun v : E k => v i) '' (f '' s) := by
      ext r; simp
    rw [hsub]
    exact hc.image _
  exact const_of_countable_image_real hs hfi hci hx hy

private lemma countable_transverse_transition {n k : ℕ} {M : Type} [TopologicalSpace M]
    {b a : OpenPartialHomeomorph (E k × E (n - k)) M}
    (hcompat : ∀ v z, b (v, z) ∈ a.target →
      ∃ W : Set (E k), IsOpen W ∧ v ∈ W ∧
        ∀ w ∈ W, b (w, z) ∈ a.target ∧ (a.symm (b (w, z))).2 = (a.symm (b (v, z))).2)
    (z : E (n - k)) :
    { z' : E (n - k) | ∃ v : E k, b (v, z) ∈ a.target ∧ (a.symm (b (v, z))).2 = z' }.Countable := by
  let U : Set (E k) := { v | b (v, z) ∈ a.target }
  let g : E k → E (n - k) := fun v => (a.symm (b (v, z))).2
  have hcov : ∀ v ∈ U, ∃ W : Set (E k), IsOpen W ∧ v ∈ W ∧ W ⊆ U ∧ ∀ w ∈ W, g w = g v := by
    intro v hv
    obtain ⟨W, hWo, hvW, hW⟩ := hcompat v z hv
    exact ⟨W, hWo, hvW, fun w hw => (hW w hw).1, fun w hw => (hW w hw).2⟩
  choose W hWo hvW hWU hWconst using hcov
  have hU_eq : U = ⋃ (v : U), W v.1 v.2 := by
    ext v
    constructor
    · intro hv; exact mem_iUnion.mpr ⟨⟨v, hv⟩, hvW v hv⟩
    · intro hv; rcases mem_iUnion.mp hv with ⟨⟨u, hu⟩, hvu⟩; exact hWU u hu hvu
  obtain ⟨S, hScnt, hS_eq⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun v : U => W v.1 v.2) (fun v => hWo v.1 v.2)
  have hsub : { z' : E (n - k) | ∃ v : E k, b (v, z) ∈ a.target ∧ g v = z' } ⊆
      (fun v : U => g v.1) '' S := by
    rintro z' ⟨v, hv, rfl⟩
    have hvU : v ∈ ⋃ i ∈ S, W i.1 i.2 := by rw [hS_eq, ← hU_eq]; exact hv
    rcases mem_iUnion₂.mp hvU with ⟨i, hiS, hvi⟩
    exact ⟨i, hiS, (hWconst i.1 i.2 v hvi).symm⟩
  exact (hScnt.image _).mono hsub

private lemma eqvGen_finset_subcover {n k : ℕ} {M : Type} [TopologicalSpace M] [CompactSpace M]
    (boxes : Set (OpenPartialHomeomorph (E k × E (n - k)) M))
    (hcov : ∀ x : M, ∃ b ∈ boxes, x ∈ b.target)
    (hcompat : ∀ b ∈ boxes, ∀ a ∈ boxes, ∀ v z, b (v, z) ∈ a.target →
      ∃ W : Set (E k), IsOpen W ∧ v ∈ W ∧
        ∀ w ∈ W, b (w, z) ∈ a.target ∧ (a.symm (b (w, z))).2 = (a.symm (b (v, z))).2) :
    ∃ F : Finset (OpenPartialHomeomorph (E k × E (n - k)) M),
      (↑F : Set _) ⊆ boxes ∧
      (∀ x : M, ∃ b ∈ F, x ∈ b.target) ∧
      ∀ x y : M,
        Relation.EqvGen (fun p q : M => ∃ b ∈ boxes, ∃ v w z, b (v, z) = p ∧ b (w, z) = q) x y ↔
        Relation.EqvGen (fun p q : M => ∃ b ∈ F, ∃ v w z, b (v, z) = p ∧ b (w, z) = q) x y := by
  have huniv : (univ : Set M) ⊆ ⋃ b ∈ boxes, b.target := by
    intro x _
    obtain ⟨b, hb, hx⟩ := hcov x
    exact mem_iUnion₂.mpr ⟨b, hb, hx⟩
  obtain ⟨Fset, hFsub', hFfin, hFcov'⟩ := isCompact_univ.elim_finite_subcover_image
    (fun b _ => b.open_target) huniv
  let F : Finset (OpenPartialHomeomorph (E k × E (n - k)) M) := hFfin.toFinset
  have hFsub : (↑F : Set _) ⊆ boxes := by
    intro b hb
    exact hFsub' ((Set.Finite.mem_toFinset hFfin).mp hb)
  have hFcov : ∀ x : M, ∃ b ∈ F, x ∈ b.target := by
    intro x
    have hx := hFcov' (mem_univ x)
    rcases mem_iUnion₂.mp hx with ⟨b, hbF, hxb⟩
    exact ⟨b, (Set.Finite.mem_toFinset hFfin).mpr hbF, hxb⟩
  refine ⟨F, hFsub, hFcov, ?_⟩
  · intro x y
    let relF : M → M → Prop := fun p q => ∃ b ∈ F, ∃ v w z, b (v, z) = p ∧ b (w, z) = q
    constructor
    · intro h
      induction h with
      | rel p q hpq =>
        rcases hpq with ⟨b, hb, v, w, z, rfl, rfl⟩
        let S : Set (E k) := { u | Relation.EqvGen relF (b (v, z)) (b (u, z)) }
        have hopen : ∀ u : E k, ∃ W : Set (E k), IsOpen W ∧ u ∈ W ∧
            ∀ u' ∈ W, Relation.EqvGen relF (b (u, z)) (b (u', z)) := by
          intro u
          obtain ⟨a, haF, hua⟩ := hFcov (b (u, z))
          obtain ⟨W, hWo, huW, hW⟩ := hcompat b hb a (hFsub haF) u z hua
          refine ⟨W, hWo, huW, fun u' hu' => ?_⟩
          apply Relation.EqvGen.rel
          refine ⟨a, haF, (a.symm (b (u, z))).1, (a.symm (b (u', z))).1, (a.symm (b (u, z))).2, ?_, ?_⟩
          · exact a.right_inv hua
          · rw [← (hW u' hu').2]
            exact a.right_inv (hW u' hu').1
        have hSopen : IsOpen S := by
          rw [isOpen_iff_mem_nhds]
          intro u hu
          obtain ⟨W, hWo, huW, hW⟩ := hopen u
          exact Filter.mem_of_superset (hWo.mem_nhds huW) fun u' hu' =>
            Relation.EqvGen.trans _ _ _ hu (hW u' hu')
        have hSclosed : IsClosed S := by
          rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
          intro u hu
          obtain ⟨W, hWo, huW, hW⟩ := hopen u
          exact Filter.mem_of_superset (hWo.mem_nhds huW) fun u' hu' hmem =>
            hu (Relation.EqvGen.trans _ _ _ hmem (Relation.EqvGen.symm _ _ (hW u' hu')))
        have hclopen : IsClopen S := ⟨hSclosed, hSopen⟩
        have hne : S.Nonempty := ⟨v, Relation.EqvGen.refl _⟩
        have hSuniv : S = univ := hclopen.eq_univ hne
        exact show w ∈ S from hSuniv.symm ▸ mem_univ w
      | refl p => exact Relation.EqvGen.refl p
      | symm p q _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans p q r _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    · intro h
      induction h with
      | rel p q hpq =>
        rcases hpq with ⟨b, hbF, v, w, z, rfl, rfl⟩
        exact Relation.EqvGen.rel _ _ ⟨b, hFsub hbF, v, w, z, rfl, rfl⟩
      | refl p => exact Relation.EqvGen.refl p
      | symm p q _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans p q r _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

private lemma countable_leaf_plaques {n k : ℕ} {M : Type} [TopologicalSpace M] [CompactSpace M]
    {R : M → M → Prop}
    (boxes : Set (OpenPartialHomeomorph (E k × E (n - k)) M))
    (hcov : ∀ x : M, ∃ b ∈ boxes, x ∈ b.target)
    (hb_src : ∀ b ∈ boxes, b.source = univ)
    (hcompat : ∀ b ∈ boxes, ∀ a ∈ boxes, ∀ v z, b (v, z) ∈ a.target →
      ∃ W : Set (E k), IsOpen W ∧ v ∈ W ∧
        ∀ w ∈ W, b (w, z) ∈ a.target ∧ (a.symm (b (w, z))).2 = (a.symm (b (v, z))).2)
    (hEqv : ∀ x y, R x y ↔ Relation.EqvGen (fun p q : M =>
      ∃ b ∈ boxes, ∃ v w z, b (v, z) = p ∧ b (w, z) = q) x y)
    {a : OpenPartialHomeomorph (E k × E (n - k)) M} (ha : a ∈ boxes) (y₀ : M) :
    { z : E (n - k) | ∃ v : E k, R y₀ (a (v, z)) }.Countable := by
  classical
  obtain ⟨F₀, hF₀sub, _, hF₀eqv⟩ := eqvGen_finset_subcover boxes hcov hcompat
  let F : Finset (OpenPartialHomeomorph (E k × E (n - k)) M) := insert a F₀
  have hFsub : (↑F : Set _) ⊆ boxes := by
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb₀
    · exact ha
    · exact hF₀sub hb₀
  let relF : M → M → Prop := fun p q => ∃ b ∈ F, ∃ v w z, b (v, z) = p ∧ b (w, z) = q
  have hrelF_symm : ∀ p q, relF p q → relF q p := by
    rintro p q ⟨b, hb, v, w, z, rfl, rfl⟩
    exact ⟨b, hb, w, v, z, rfl, rfl⟩
  have hrt_symm : ∀ p q, Relation.ReflTransGen relF p q → Relation.ReflTransGen relF q p := by
    intro p q h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact (Relation.ReflTransGen.single (hrelF_symm _ _ hstep)).trans ih
  have hrelF_iff : ∀ x y, R x y ↔ Relation.ReflTransGen relF x y := by
    intro x y
    rw [hEqv, hF₀eqv]
    constructor
    · intro h
      induction h with
      | rel p q hpq =>
        rcases hpq with ⟨b, hb, v, w, z, rfl, rfl⟩
        exact Relation.ReflTransGen.single ⟨b, Finset.mem_insert_of_mem hb, v, w, z, rfl, rfl⟩
      | refl p => exact Relation.ReflTransGen.refl
      | symm p q _ ih =>
        exact hrt_symm _ _ ih
      | trans p q r _ _ ih1 ih2 => exact ih1.trans ih2
    · intro h
      rw [← hF₀eqv]
      induction h with
      | refl => exact Relation.EqvGen.refl _
      | tail _ hstep ih =>
        rcases hstep with ⟨b, hbF, v, w, z, rfl, rfl⟩
        exact Relation.EqvGen.trans _ _ _ ih
          (Relation.EqvGen.rel _ _ ⟨b, hFsub hbF, v, w, z, rfl, rfl⟩)
  -- Track reachable plaque parameters (b ∈ F, z : E (n - k)) by number of steps m : ℕ
  let stepSet : ℕ → Set (F × E (n - k)) := Nat.rec
    { p | y₀ ∈ p.1.1.target ∧ (p.1.1.symm y₀).2 = p.2 }
    (fun _ prev => prev ∪ { q | ∃ p ∈ prev, ∃ v : E k,
      p.1.1 (v, p.2) ∈ q.1.1.target ∧ (q.1.1.symm (p.1.1 (v, p.2))).2 = q.2 })
  have hstep_cnt : ∀ m, (stepSet m).Countable := by
    intro m
    induction m with
    | zero =>
      have hsub : stepSet 0 ⊆ Set.range (fun b : F => (b, (b.1.symm y₀).2)) := by
        rintro ⟨b, z⟩ ⟨_, hz⟩
        exact ⟨b, Prod.ext rfl hz⟩
      exact (Set.countable_range _).mono hsub
    | succ m ih =>
      refine ih.union ?_
      have hEq : { q : F × E (n - k) | ∃ p ∈ stepSet m, ∃ v : E k,
          p.1.1 (v, p.2) ∈ q.1.1.target ∧ (q.1.1.symm (p.1.1 (v, p.2))).2 = q.2 } =
          ⋃ p ∈ stepSet m, ⋃ b : F, (fun z' => (b, z')) ''
            { z' : E (n - k) | ∃ v : E k,
              p.1.1 (v, p.2) ∈ b.1.target ∧ (b.1.symm (p.1.1 (v, p.2))).2 = z' } := by
        ext ⟨b, z'⟩
        simp
      rw [hEq]
      refine ih.biUnion fun p _ => Set.countable_iUnion fun b => ?_
      exact (countable_transverse_transition
        (hcompat p.1.1 (hFsub p.1.2) b.1 (hFsub b.2)) p.2).image _
  have hreach : ∀ y, Relation.ReflTransGen relF y₀ y →
      ∀ (b : F), y ∈ b.1.target → ∃ m, (b, (b.1.symm y).2) ∈ stepSet m := by
    intro y hy
    induction hy with
    | refl =>
      intro b hb
      exact ⟨0, hb, rfl⟩
    | tail _ hstep ih =>
      rename_i x y'
      rcases hstep with ⟨c, hcF, v, w, z, rfl, rfl⟩
      have hx_in : c (v, z) ∈ c.target := c.map_source (by rw [hb_src c (hFsub hcF)]; exact mem_univ _)
      obtain ⟨m, hm⟩ := ih ⟨c, hcF⟩ hx_in
      have hcz : (c.symm (c (v, z))).2 = z := by
        rw [c.left_inv (by rw [hb_src c (hFsub hcF)]; exact mem_univ _)]
      rw [hcz] at hm
      intro b hb
      refine ⟨m + 1, Or.inr ⟨⟨⟨c, hcF⟩, z⟩, hm, w, hb, rfl⟩⟩
  let aF : F := ⟨a, Finset.mem_insert_self a F₀⟩
  have hsub : { z : E (n - k) | ∃ v : E k, R y₀ (a (v, z)) } ⊆
      Prod.snd '' (⋃ m : ℕ, stepSet m) := by
    rintro z ⟨v, hR⟩
    have hrt := (hrelF_iff y₀ (a (v, z))).mp hR
    have hav : a (v, z) ∈ a.target := a.map_source (by rw [hb_src a ha]; exact mem_univ _)
    obtain ⟨m, hm⟩ := hreach (a (v, z)) hrt aF hav
    have haz : (a.symm (a (v, z))).2 = z := by
      rw [a.left_inv (by rw [hb_src a ha]; exact mem_univ _)]
    rw [haz] at hm
    exact ⟨(aF, z), mem_iUnion.mpr ⟨m, hm⟩, rfl⟩
  exact ((Set.countable_iUnion hstep_cnt).image Prod.snd).mono hsub

private lemma plaque_transverse_const_of_leaf {n k : ℕ} {M : Type} [TopologicalSpace M]
    [CompactSpace M] {R : M → M → Prop}
    (boxes : Set (OpenPartialHomeomorph (E k × E (n - k)) M))
    (hcov : ∀ x : M, ∃ b ∈ boxes, x ∈ b.target)
    (hb_src : ∀ b ∈ boxes, b.source = univ)
    (hcompat : ∀ b ∈ boxes, ∀ a ∈ boxes, ∀ v z, b (v, z) ∈ a.target →
      ∃ W : Set (E k), IsOpen W ∧ v ∈ W ∧
        ∀ w ∈ W, b (w, z) ∈ a.target ∧ (a.symm (b (w, z))).2 = (a.symm (b (v, z))).2)
    (hEqv : ∀ x y, R x y ↔ Relation.EqvGen (fun p q : M =>
      ∃ b ∈ boxes, ∃ v w z, b (v, z) = p ∧ b (w, z) = q) x y)
    {a : OpenPartialHomeomorph (E k × E (n - k)) M} (ha : a ∈ boxes)
    {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsPreconnected s)
    {γ : X → M} (hγc : ContinuousOn γ s) (hγt : ∀ x ∈ s, γ x ∈ a.target)
    {x₀ : X} (hx₀ : x₀ ∈ s) (hR : ∀ x ∈ s, R (γ x₀) (γ x)) :
    ∀ x ∈ s, (a.symm (γ x)).2 = (a.symm (γ x₀)).2 := by
  let g : X → E (n - k) := fun x => (a.symm (γ x)).2
  have hg_cont : ContinuousOn g s :=
    continuous_snd.comp_continuousOn (a.continuousOn_symm.comp hγc fun x hx => hγt x hx)
  have hg_cnt : (g '' s).Countable := by
    have hsub : g '' s ⊆ { z : E (n - k) | ∃ v : E k, R (γ x₀) (a (v, z)) } := by
      rintro z ⟨x, hx, rfl⟩
      refine ⟨(a.symm (γ x)).1, ?_⟩
      rw [a.right_inv (hγt x hx)]
      exact hR x hx
    exact (countable_leaf_plaques boxes hcov hb_src hcompat hEqv ha (γ x₀)).mono hsub
  intro x hx
  exact const_of_countable_image_E hs hg_cont hg_cnt hx hx₀

/-! ### Section 2: Smooth radial diffeomorphism `E k ≃ ball 0 r` -/

private noncomputable def radialToBall {k : ℕ} (r : ℝ) (v : E k) : E k :=
  (r / Real.sqrt (1 + ‖v‖ ^ 2)) • v

private noncomputable def radialFromBall {k : ℕ} (r : ℝ) (w : E k) : E k :=
  (1 / Real.sqrt (r ^ 2 - ‖w‖ ^ 2)) • w

private lemma radialToBall_mem_ball {k : ℕ} {r : ℝ} (hr : 0 < r) (v : E k) :
    radialToBall r v ∈ ball (0 : E k) r := by
  rw [mem_ball_zero_iff, radialToBall, norm_smul, Real.norm_eq_abs]
  have h1 : 0 < 1 + ‖v‖ ^ 2 := by positivity
  have hsqrt : 0 < Real.sqrt (1 + ‖v‖ ^ 2) := Real.sqrt_pos.mpr h1
  rw [abs_of_pos (div_pos hr hsqrt), div_mul_eq_mul_div, div_lt_iff₀ hsqrt]
  have hlt : ‖v‖ < Real.sqrt (1 + ‖v‖ ^ 2) :=
    calc ‖v‖ = Real.sqrt (‖v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg v)).symm
      _ < Real.sqrt (1 + ‖v‖ ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  exact mul_lt_mul_of_pos_left hlt hr

private lemma radialFromBall_radialToBall {k : ℕ} {r : ℝ} (hr : 0 < r) (v : E k) :
    radialFromBall r (radialToBall r v) = v := by
  unfold radialFromBall radialToBall
  have h1 : 0 < 1 + ‖v‖ ^ 2 := by positivity
  have hsqrt : 0 < Real.sqrt (1 + ‖v‖ ^ 2) := Real.sqrt_pos.mpr h1
  rw [smul_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hsqrt)]
  have hsub : r ^ 2 - (r / Real.sqrt (1 + ‖v‖ ^ 2) * ‖v‖) ^ 2 = r ^ 2 / (1 + ‖v‖ ^ 2) := by
    rw [mul_pow, div_pow, Real.sq_sqrt h1.le]
    field_simp
    ring
  rw [hsub, Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr.le]
  have hmul : 1 / (r / Real.sqrt (1 + ‖v‖ ^ 2)) * (r / Real.sqrt (1 + ‖v‖ ^ 2)) = 1 := by
    field_simp
  rw [hmul, one_smul]

private lemma radialToBall_radialFromBall {k : ℕ} {r : ℝ} (hr : 0 < r) {w : E k}
    (hw : w ∈ ball (0 : E k) r) :
    radialToBall r (radialFromBall r w) = w := by
  rw [mem_ball_zero_iff] at hw
  unfold radialToBall radialFromBall
  have hpos : 0 < r ^ 2 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hsqrt : 0 < Real.sqrt (r ^ 2 - ‖w‖ ^ 2) := Real.sqrt_pos.mpr hpos
  rw [smul_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hsqrt)]
  have hadd : 1 + (1 / Real.sqrt (r ^ 2 - ‖w‖ ^ 2) * ‖w‖) ^ 2 = r ^ 2 / (r ^ 2 - ‖w‖ ^ 2) := by
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hpos.le]
    field_simp
    ring
  rw [hadd, Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr.le]
  have hmul : r / (r / Real.sqrt (r ^ 2 - ‖w‖ ^ 2)) * (1 / Real.sqrt (r ^ 2 - ‖w‖ ^ 2)) = 1 := by
    field_simp
  rw [hmul, one_smul]

private lemma contDiff_radialToBall {k : ℕ} (r : ℝ) :
    ContDiff ℝ 1 (radialToBall (k := k) r) := by
  unfold radialToBall
  have hnorm_sq : ContDiff ℝ 1 (fun v : E k => ‖v‖ ^ 2) := by
    have : (fun v : E k => ‖v‖ ^ 2) = fun v => ⟪v, v⟫_ℝ := by
      funext v; exact (real_inner_self_eq_norm_sq v).symm
    rw [this]
    exact contDiff_id.inner ℝ contDiff_id
  have hden : ContDiff ℝ 1 (fun v : E k => Real.sqrt (1 + ‖v‖ ^ 2)) :=
    (contDiff_const.add hnorm_sq).sqrt fun v => by positivity
  have hcoef : ContDiff ℝ 1 (fun v : E k => r / Real.sqrt (1 + ‖v‖ ^ 2)) :=
    contDiff_const.div hden fun v => (Real.sqrt_pos.mpr (by positivity)).ne'
  exact hcoef.smul contDiff_id

private lemma contDiffAt_radialFromBall {k : ℕ} {r : ℝ} {w : E k} (hw : w ∈ ball (0 : E k) r) :
    ContDiffAt ℝ 1 (radialFromBall (k := k) r) w := by
  rw [mem_ball_zero_iff] at hw
  unfold radialFromBall
  have hpos : 0 < r ^ 2 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hnorm_sq : ContDiffAt ℝ 1 (fun v : E k => ‖v‖ ^ 2) w := by
    have : (fun v : E k => ‖v‖ ^ 2) = fun v => ⟪v, v⟫_ℝ := by
      funext v; exact (real_inner_self_eq_norm_sq v).symm
    rw [this]
    exact (contDiff_id.inner ℝ contDiff_id).contDiffAt
  have hden : ContDiffAt ℝ 1 (fun v : E k => Real.sqrt (r ^ 2 - ‖v‖ ^ 2)) w :=
    (contDiffAt_const.sub hnorm_sq).sqrt hpos.ne'
  have hcoef : ContDiffAt ℝ 1 (fun v : E k => 1 / Real.sqrt (r ^ 2 - ‖v‖ ^ 2)) w :=
    contDiffAt_const.div hden (Real.sqrt_pos.mpr hpos).ne'
  exact hcoef.smul contDiffAt_id

private lemma fderiv_radialToBall_surjective {k : ℕ} {r : ℝ} (hr : 0 < r) (v : E k) :
    Function.Surjective (fderiv ℝ (radialToBall (k := k) r) v) := by
  have h1 : DifferentiableAt ℝ (radialToBall r) v :=
    (contDiff_radialToBall r).differentiable one_ne_zero v
  have h2 : DifferentiableAt ℝ (radialFromBall r) (radialToBall r v) :=
    (contDiffAt_radialFromBall (radialToBall_mem_ball hr v)).differentiableAt one_ne_zero
  have hcomp : (fderiv ℝ (radialFromBall r) (radialToBall r v)).comp
      (fderiv ℝ (radialToBall r) v) = ContinuousLinearMap.id ℝ (E k) := by
    rw [← fderiv_comp v h2 h1]
    have heq : radialFromBall (k := k) r ∘ radialToBall (k := k) r = id :=
      funext (radialFromBall_radialToBall hr)
    rw [heq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ (radialToBall r) v) := by
    intro a b hab
    have := congrArg (fderiv ℝ (radialFromBall r) (radialToBall r v)) hab
    simpa [ContinuousLinearMap.comp_apply] using
      (congrArg (fun L : E k →L[ℝ] E k => L a) hcomp).symm.trans
        (this.trans (congrArg (fun L : E k →L[ℝ] E k => L b) hcomp))
  exact LinearMap.injective_iff_surjective.mp hinj

/-! ### Section 3: Hadamard–monodromy global `C^1` diffeomorphism on a convex ball -/

private lemma local_diffeo_of_contDiffAt_bijective {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {F : V → V} {x : V}
    (hF : ContDiffAt ℝ 1 F x) (hinj : Function.Injective (fderiv ℝ F x)) :
    ∃ e : V ≃L[ℝ] V, HasStrictFDerivAt F (e : V →L[ℝ] V) x := by
  have hsurj : Function.Surjective (fderiv ℝ F x) :=
    LinearMap.injective_iff_surjective.mp hinj
  let e : V ≃L[ℝ] V :=
    (LinearEquiv.ofBijective (fderiv ℝ F x).toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  have he : (e : V →L[ℝ] V) = fderiv ℝ F x := by
    ext v; rfl
  refine ⟨e, ?_⟩
  rw [he]
  exact hF.hasStrictFDerivAt one_ne_zero

private lemma lift_unique_on_interval {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {F : V → V} {U : Set (V)}
    (hloc : ∀ x ∈ U, ∃ N : Set (V), IsOpen N ∧ x ∈ N ∧ Set.InjOn F N)
    {I : Set ℝ} (hI : IsPreconnected I) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    {α₁ α₂ : ℝ → V} (h1c : ContinuousOn α₁ I) (h2c : ContinuousOn α₂ I)
    (h1U : ∀ t ∈ I, α₁ t ∈ U)
    (hF : ∀ t ∈ I, F (α₁ t) = F (α₂ t)) (h0 : α₁ t₀ = α₂ t₀) :
    ∀ t ∈ I, α₁ t = α₂ t := by
  let S : Set I := { t | α₁ t.1 = α₂ t.1 }
  have hSclosed : IsClosed S :=
    isClosed_eq h1c.domRestrict h2c.domRestrict
  have hSopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    obtain ⟨N, hNo, hmem, hinj⟩ := hloc (α₁ t.1) (h1U t.1 t.2)
    have h1n : (fun u : I => α₁ u.1) ⁻¹' N ∈ 𝓝 t :=
      (h1c.domRestrict.continuousAt).preimage_mem_nhds (hNo.mem_nhds hmem)
    have heq : α₁ t.1 = α₂ t.1 := ht
    have hmem2 : α₂ t.1 ∈ N := heq ▸ hmem
    have h2n : (fun u : I => α₂ u.1) ⁻¹' N ∈ 𝓝 t :=
      (h2c.domRestrict.continuousAt).preimage_mem_nhds (hNo.mem_nhds hmem2)
    refine Filter.mem_of_superset (Filter.inter_mem h1n h2n) fun u ⟨hu1, hu2⟩ => ?_
    exact hinj hu1 hu2 (hF u.1 u.2)
  have hclopen : IsClopen S := ⟨hSclosed, hSopen⟩
  have : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp hI
  have hSuniv : S = univ := hclopen.eq_univ ⟨⟨t₀, ht₀⟩, h0⟩
  intro t ht
  exact show (⟨t, ht⟩ : I) ∈ S from hSuniv.symm ▸ mem_univ _

private lemma hadamard_local_ift {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {F : V → V} {R : ℝ}
    (hF : ContDiffOn ℝ 1 F (ball 0 R))
    (hinv : ∀ x ∈ ball (0 : V) R, Function.Injective (fderiv ℝ F x))
    {x : V} (hxU : x ∈ ball (0 : V) R ∩ F ⁻¹' ball (0 : V) (R / 2)) :
    ∃ φ : OpenPartialHomeomorph (V) (V),
      x ∈ φ.source ∧ φ.source ⊆ ball (0 : V) R ∩ F ⁻¹' ball (0 : V) (R / 2) ∧
      φ.target ⊆ ball (0 : V) (R / 2) ∧
      (∀ z ∈ φ.source, φ z = F z) ∧
      ContDiffOn ℝ 1 φ.symm φ.target := by
  let B : Set (V) := ball 0 (R / 2)
  let U : Set (V) := ball 0 R ∩ F ⁻¹' B
  have hUopen : IsOpen U := hF.continuousOn.isOpen_inter_preimage isOpen_ball isOpen_ball
  have hxR : x ∈ ball (0 : V) R := hxU.1
  have hFat : ContDiffAt ℝ 1 F x := hF.contDiffAt (isOpen_ball.mem_nhds hxR)
  obtain ⟨e, hstrict⟩ := local_diffeo_of_contDiffAt_bijective hFat (hinv x hxR)
  let ψ := hFat.toOpenPartialHomeomorph F hstrict.hasFDerivAt one_ne_zero
  have hxψ : x ∈ ψ.source := hFat.mem_toOpenPartialHomeomorph_source hstrict.hasFDerivAt one_ne_zero
  have hloc_inv : ContDiffAt ℝ 1 ψ.symm (F x) :=
    hFat.to_localInverse hstrict.hasFDerivAt one_ne_zero
  have hopen_cd : IsOpen { y | ContDiffAt ℝ 1 ψ.symm y } := by
    rw [isOpen_iff_mem_nhds]
    intro y (hy : ContDiffAt ℝ 1 ψ.symm y)
    exact hy.eventually (by simp)
  let V := ψ.source ∩ U ∩ ψ ⁻¹' (B ∩ { y | ContDiffAt ℝ 1 ψ.symm y })
  have hVopen : IsOpen V := by
    have h1 : IsOpen (ψ.source ∩ U) := ψ.open_source.inter hUopen
    have h2 : IsOpen (B ∩ { y | ContDiffAt ℝ 1 ψ.symm y }) := isOpen_ball.inter hopen_cd
    have hcont : ContinuousOn ψ (ψ.source ∩ U) := ψ.continuousOn.mono inter_subset_left
    simpa [V, Set.inter_assoc] using hcont.isOpen_inter_preimage h1 h2
  have hxV : x ∈ V := ⟨⟨hxψ, hxU⟩, hxU.2, hloc_inv⟩
  let φ := ψ.restrOpen V hVopen
  have hφsrc : φ.source = V := by
    simp [φ, V, inter_eq_right.mpr (inter_subset_left.trans inter_subset_left)]
  refine ⟨φ, hφsrc ▸ hxV, ?_, ?_, fun _ _ => rfl, ?_⟩
  · rw [hφsrc]; exact inter_subset_left.trans inter_subset_right
  · intro y hy
    have hy' : φ.symm y ∈ φ.source := φ.map_target hy
    rw [hφsrc] at hy'
    have heq : ψ (φ.symm y) = y := φ.right_inv hy
    have hmemB : ψ (φ.symm y) ∈ B := hy'.2.1
    rw [heq] at hmemB
    exact hmemB
  · intro y hy
    have hy' : φ.symm y ∈ φ.source := φ.map_target hy
    rw [hφsrc] at hy'
    have heq : ψ (φ.symm y) = y := φ.right_inv hy
    have hcd : ContDiffAt ℝ 1 ψ.symm (ψ (φ.symm y)) := hy'.2.2
    rw [heq] at hcd
    exact hcd.contDiffWithinAt

private lemma hadamard_ray_lift {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {F : V → V} {R : ℝ} (hR : 0 < R)
    (hF : ContDiffOn ℝ 1 F (ball 0 R))
    (hFc : ContinuousOn F (closedBall 0 R))
    (hinv : ∀ x ∈ ball (0 : V) R, Function.Injective (fderiv ℝ F x))
    (hclose : ∀ x ∈ closedBall (0 : V) R, ‖F x - x‖ < R / 8)
    {y : V} (hy : y ∈ ball (0 : V) (R / 2)) :
    ∃ α : ℝ → V, ContinuousOn α (Icc 0 1) ∧ α 0 = 0 ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        α t ∈ connectedComponentIn (ball 0 R ∩ F ⁻¹' ball 0 (R / 2)) 0 ∧
        F (α t) = (1 - t) • F 0 + t • y := by
  let B : Set (V) := ball 0 (R / 2)
  let U : Set (V) := ball 0 R ∩ F ⁻¹' B
  let U₀ : Set (V) := connectedComponentIn U 0
  let ray : ℝ → V := fun t => (1 - t) • F 0 + t • y
  have hF0 : F 0 ∈ B := by
    have h0 := hclose 0 (mem_closedBall_self hR.le)
    rw [mem_ball_zero_iff]
    simpa using lt_trans h0 (by linarith)
  have h0U : (0 : V) ∈ U := ⟨mem_ball_self hR, hF0⟩
  have hU₀sub : U₀ ⊆ U := connectedComponentIn_subset U 0
  have hUbound : ∀ x ∈ U, ‖x‖ < 5 * R / 8 := by
    intro x ⟨hxR, hxB⟩
    have hxB' : F x ∈ ball (0 : V) (R / 2) := hxB
    rw [mem_ball_zero_iff] at hxB'
    have hcl := hclose x (ball_subset_closedBall hxR)
    have htri : ‖x‖ ≤ ‖F x‖ + ‖F x - x‖ := by
      have : x = F x - (F x - x) := by abel
      calc ‖x‖ = ‖F x - (F x - x)‖ := by rw [← this]
        _ ≤ ‖F x‖ + ‖F x - x‖ := norm_sub_le _ _
    linarith
  have hloc_inj : ∀ x ∈ U, ∃ N : Set (V), IsOpen N ∧ x ∈ N ∧ Set.InjOn F N := by
    intro x hx
    obtain ⟨φ, hxφ, _, _, hφF, _⟩ := hadamard_local_ift hF hinv hx
    refine ⟨φ.source, φ.open_source, hxφ, fun a ha b hb hab => ?_⟩
    rw [← hφF a ha, ← hφF b hb] at hab
    exact φ.injOn ha hb hab
  have hray_mem : ∀ t ∈ Icc (0 : ℝ) 1, ray t ∈ B := fun t ht =>
    convex_ball (0 : V) (R / 2) hF0 hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hray_cont : Continuous ray :=
    ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
  let good : Set ℝ := { τ ∈ Icc (0 : ℝ) 1 | ∃ α : ℝ → V,
    ContinuousOn α (Icc 0 τ) ∧ α 0 = 0 ∧
    ∀ t ∈ Icc 0 τ, α t ∈ U₀ ∧ F (α t) = ray t }
  have h0good : (0 : ℝ) ∈ good := by
    refine ⟨⟨le_rfl, zero_le_one⟩, fun _ => 0, continuousOn_const, rfl, fun t ht => ?_⟩
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst ht0
    exact ⟨mem_connectedComponentIn h0U, by simp [ray]⟩
  have hbdd : BddAbove good := ⟨1, fun _ h => h.1.2⟩
  let T : ℝ := sSup good
  have hT0 : 0 ≤ T := le_csSup hbdd h0good
  have hT1 : T ≤ 1 := csSup_le ⟨0, h0good⟩ fun _ h => h.1.2
  have hTgood : T ∈ good := by
    by_cases hTzero : T = 0
    · rwa [hTzero]
    have hTpos : 0 < T := lt_of_le_of_ne hT0 (Ne.symm hTzero)
    have hseq : ∀ m : ℕ, ∃ τ ∈ good, max 0 (T - 1 / ((m : ℝ) + 1)) < τ := by
      intro m
      have hlt : max 0 (T - 1 / ((m : ℝ) + 1)) < T := by
        rw [max_lt_iff]
        exact ⟨hTpos, by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]⟩
      exact exists_lt_of_lt_csSup ⟨0, h0good⟩ hlt
    choose τ hτgood hτgt using hseq
    choose αm hαmc hαm0 hαmU using fun m => (hτgood m).2
    have hmemK : ∀ m, αm m (τ m) ∈ closedBall (0 : V) (5 * R / 8) := fun m => by
      rw [mem_closedBall_zero_iff]
      exact (hUbound _ (hU₀sub (hαmU m (τ m) ⟨(hτgood m).1.1, le_rfl⟩).1)).le
    obtain ⟨xstar, hxstarK, φsub, hφmono, hφtend⟩ :=
      (isCompact_closedBall (0 : V) (5 * R / 8)).tendsto_subseq hmemK
    have hτtend : Filter.Tendsto (fun m => τ (φsub m)) Filter.atTop (𝓝 T) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun m => T - 1 / ((φsub m : ℝ) + 1)) (h := fun _ => T) ?_ tendsto_const_nhds
        (fun m => (le_max_right _ _).trans (hτgt (φsub m)).le)
        (fun m => le_csSup hbdd (hτgood (φsub m)))
      have hinv0 : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / ((φsub m : ℝ) + 1)) Filter.atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφmono.tendsto_atTop
      simpa using tendsto_const_nhds.sub hinv0
    have hxstarR : xstar ∈ ball (0 : V) R := by
      rw [mem_closedBall_zero_iff] at hxstarK
      rw [mem_ball_zero_iff]
      linarith
    have hFxstar : F xstar = ray T := by
      have h1 : Filter.Tendsto (fun m => F (αm (φsub m) (τ (φsub m)))) Filter.atTop (𝓝 (F xstar)) :=
        (hFc xstar (ball_subset_closedBall hxstarR)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφtend
            (Filter.Eventually.of_forall fun m =>
              ball_subset_closedBall (hU₀sub (hαmU _ _ ⟨(hτgood _).1.1, le_rfl⟩).1).1))
      have h2 : Filter.Tendsto (fun m => ray (τ (φsub m))) Filter.atTop (𝓝 (ray T)) :=
        (hray_cont.tendsto T).comp hτtend
      have heq : (fun m => F (αm (φsub m) (τ (φsub m)))) = fun m => ray (τ (φsub m)) :=
        funext fun m => (hαmU (φsub m) (τ (φsub m)) ⟨(hτgood (φsub m)).1.1, le_rfl⟩).2
      rw [heq] at h1
      exact tendsto_nhds_unique h1 h2
    have hxstarU : xstar ∈ U :=
      ⟨hxstarR, show F xstar ∈ B from hFxstar.symm ▸ hray_mem T ⟨hT0, hT1⟩⟩
    obtain ⟨φ, hxstarφ, hφU, _, hφF, _⟩ := hadamard_local_ift hF hinv hxstarU
    have hray_pre : ray ⁻¹' φ.target ∈ 𝓝 T :=
      hray_cont.continuousAt.preimage_mem_nhds
        (φ.open_target.mem_nhds (by rw [← hFxstar, ← hφF xstar hxstarφ]; exact φ.map_source hxstarφ))
    obtain ⟨ε, hε, hεball⟩ := Metric.mem_nhds_iff.mp hray_pre
    have hev1 : ∀ᶠ m in Filter.atTop, αm (φsub m) (τ (φsub m)) ∈ φ.source :=
      hφtend.eventually (φ.open_source.mem_nhds hxstarφ)
    have hev2 : ∀ᶠ m in Filter.atTop, T - ε < τ (φsub m) :=
      hτtend.eventually (Ioi_mem_nhds (by linarith))
    obtain ⟨m₀, hm₀1, hm₀2⟩ := (hev1.and hev2).exists
    let t₁ := τ (φsub m₀)
    have ht₁T : t₁ ≤ T := le_csSup hbdd (hτgood (φsub m₀))
    have ht₁0 : 0 ≤ t₁ := (hτgood (φsub m₀)).1.1
    have hseg : ∀ t ∈ Icc t₁ T, ray t ∈ φ.target := by
      intro t ht
      apply hεball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2, hm₀2]
    let α : ℝ → V := fun t => if t ≤ t₁ then αm (φsub m₀) t else φ.symm (ray t)
    have hglue : αm (φsub m₀) t₁ = φ.symm (ray t₁) := by
      have hF1 : φ (αm (φsub m₀) t₁) = ray t₁ := by
        rw [hφF _ hm₀1]
        exact (hαmU (φsub m₀) t₁ ⟨ht₁0, le_rfl⟩).2
      rw [← hF1, φ.left_inv hm₀1]
    have hα_cont : ContinuousOn α (Icc 0 T) := by
      have h1 : ContinuousOn α (Icc 0 t₁) :=
        (hαmc (φsub m₀)).congr fun t ht => if_pos ht.2
      have h2 : ContinuousOn α (Icc t₁ T) :=
        (φ.continuousOn_symm.comp hray_cont.continuousOn hseg).congr fun t ht => by
          by_cases hle : t ≤ t₁
          · have heq : t = t₁ := le_antisymm hle ht.1
            subst heq; simp [α, hglue]
          · simp [α, hle]
      rw [(Icc_union_Icc_eq_Icc ht₁0 ht₁T).symm]
      exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
    have hα_inU : ∀ t ∈ Icc 0 T, α t ∈ U ∧ F (α t) = ray t := by
      intro t ht
      by_cases hle : t ≤ t₁
      · simp only [α, if_pos hle]
        have h := hαmU (φsub m₀) t ⟨ht.1, hle⟩
        exact ⟨hU₀sub h.1, h.2⟩
      · simp only [α, if_neg hle]
        have htseg := hseg t ⟨le_of_not_ge hle, ht.2⟩
        have hsrc := φ.map_target htseg
        exact ⟨hφU hsrc, by rw [← hφF _ hsrc, φ.right_inv htseg]⟩
    have hα0 : α 0 = 0 := by simp [α, ht₁0, hαm0]
    have hα_inU₀ : ∀ t ∈ Icc 0 T, α t ∈ U₀ := by
      have hsub_img : α '' Icc 0 T ⊆ U₀ :=
        (isPreconnected_Icc.image α hα_cont).subset_connectedComponentIn
          ⟨0, ⟨le_rfl, hT0⟩, hα0⟩
          (by rintro _ ⟨t, ht, rfl⟩; exact (hα_inU t ht).1)
      intro t ht; exact hsub_img ⟨t, ht, rfl⟩
    exact ⟨⟨hT0, hT1⟩, α, hα_cont, hα0, fun t ht => ⟨hα_inU₀ t ht, (hα_inU t ht).2⟩⟩
  by_cases hTlt : T < 1
  · exfalso
    obtain ⟨_, α, hαc, hα0, hαU⟩ := hTgood
    obtain ⟨φ, hTφ, hφU, _, hφF, _⟩ := hadamard_local_ift hF hinv (hU₀sub (hαU T ⟨hT0, le_rfl⟩).1)
    have hray_pre : ray ⁻¹' φ.target ∈ 𝓝 T :=
      hray_cont.continuousAt.preimage_mem_nhds
        (φ.open_target.mem_nhds (by
          rw [← (hαU T ⟨hT0, le_rfl⟩).2, ← hφF _ hTφ]
          exact φ.map_source hTφ))
    obtain ⟨ε, hε, hεball⟩ := Metric.mem_nhds_iff.mp hray_pre
    let T' := min 1 (T + ε / 2)
    have hTT' : T < T' := lt_min hTlt (by linarith)
    have hT'1 : T' ≤ 1 := min_le_left _ _
    have hseg : ∀ t ∈ Icc T T', ray t ∈ φ.target := by
      intro t ht
      apply hεball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2, min_le_right 1 (T + ε / 2)]
    let α' : ℝ → V := fun t => if t ≤ T then α t else φ.symm (ray t)
    have hglue : α T = φ.symm (ray T) := by
      have hF1 : φ (α T) = ray T := by rw [hφF _ hTφ]; exact (hαU T ⟨hT0, le_rfl⟩).2
      rw [← hF1, φ.left_inv hTφ]
    have hα'c : ContinuousOn α' (Icc 0 T') := by
      have h1 : ContinuousOn α' (Icc 0 T) := hαc.congr fun t ht => if_pos ht.2
      have h2 : ContinuousOn α' (Icc T T') :=
        (φ.continuousOn_symm.comp hray_cont.continuousOn hseg).congr fun t ht => by
          by_cases hle : t ≤ T
          · have heq : t = T := le_antisymm hle ht.1
            subst heq; simp [α', hglue]
          · simp [α', hle]
      rw [(Icc_union_Icc_eq_Icc hT0 hTT'.le).symm]
      exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
    have hα'U : ∀ t ∈ Icc 0 T', α' t ∈ U ∧ F (α' t) = ray t := by
      intro t ht
      by_cases hle : t ≤ T
      · simp only [α', if_pos hle]
        exact ⟨hU₀sub (hαU t ⟨ht.1, hle⟩).1, (hαU t ⟨ht.1, hle⟩).2⟩
      · simp only [α', if_neg hle]
        have htseg := hseg t ⟨le_of_not_ge hle, ht.2⟩
        have hsrc := φ.map_target htseg
        exact ⟨hφU hsrc, by rw [← hφF _ hsrc, φ.right_inv htseg]⟩
    have hα'0 : α' 0 = 0 := by simp [α', hT0, hα0]
    have hα'U₀ : ∀ t ∈ Icc 0 T', α' t ∈ U₀ := by
      have hsub_img : α' '' Icc 0 T' ⊆ U₀ :=
        (isPreconnected_Icc.image α' hα'c).subset_connectedComponentIn
          ⟨0, ⟨le_rfl, hT0.trans hTT'.le⟩, hα'0⟩
          (by rintro _ ⟨t, ht, rfl⟩; exact (hα'U t ht).1)
      intro t ht; exact hsub_img ⟨t, ht, rfl⟩
    have hT'good : T' ∈ good :=
      ⟨⟨hT0.trans hTT'.le, hT'1⟩, α', hα'c, hα'0, fun t ht => ⟨hα'U₀ t ht, (hα'U t ht).2⟩⟩
    exact not_lt_of_ge (le_csSup hbdd hT'good) hTT'
  · have hTeq : T = 1 := le_antisymm hT1 (le_of_not_gt hTlt)
    rw [hTeq] at hTgood
    exact hTgood.2

private lemma hadamard_section_loc_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {F : V → V} {R : ℝ}
    (hF : ContDiffOn ℝ 1 F (ball 0 R))
    (hinv : ∀ x ∈ ball (0 : V) R, Function.Injective (fderiv ℝ F x))
    (αy : ∀ y ∈ ball (0 : V) (R / 2), ℝ → V)
    (hαyc : ∀ y (hy : y ∈ ball (0 : V) (R / 2)), ContinuousOn (αy y hy) (Icc 0 1))
    (hαy0 : ∀ y (hy : y ∈ ball (0 : V) (R / 2)), αy y hy 0 = 0)
    (hαyU : ∀ y (hy : y ∈ ball (0 : V) (R / 2)), ∀ t ∈ Icc (0 : ℝ) 1,
      αy y hy t ∈ connectedComponentIn (ball 0 R ∩ F ⁻¹' ball 0 (R / 2)) 0 ∧
      F (αy y hy t) = (1 - t) • F 0 + t • y)
    {y₀ : V} (hy₀ : y₀ ∈ ball (0 : V) (R / 2)) :
    ∃ φ : OpenPartialHomeomorph (V) (V),
      αy y₀ hy₀ 1 ∈ φ.source ∧ y₀ ∈ φ.target ∧
      φ.source ⊆ ball 0 R ∩ F ⁻¹' ball 0 (R / 2) ∧
      (∀ z ∈ φ.source, φ z = F z) ∧
      ContDiffOn ℝ 1 φ.symm φ.target ∧
      ∃ W : Set (V), IsOpen W ∧ y₀ ∈ W ∧
        ∃ hW : W ⊆ ball (0 : V) (R / 2) ∩ φ.target,
          ∀ y (hy : y ∈ W), αy y (hW hy).1 1 = φ.symm y := by
  let B : Set (V) := ball 0 (R / 2)
  let U : Set (V) := ball 0 R ∩ F ⁻¹' B
  let U₀ : Set (V) := connectedComponentIn U 0
  have hU₀sub : U₀ ⊆ U := connectedComponentIn_subset U 0
  let ray : V → ℝ → V := fun y t => (1 - t) • F 0 + t • y
  have hray_cont : ∀ y : V, Continuous (ray y) := fun y =>
    ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
  have hloc_inj : ∀ x ∈ U, ∃ N : Set (V), IsOpen N ∧ x ∈ N ∧ Set.InjOn F N := by
    intro x hx
    obtain ⟨φ, hxφ, _, _, hφF, _⟩ := hadamard_local_ift hF hinv hx
    refine ⟨φ.source, φ.open_source, hxφ, fun a ha b hb hab => ?_⟩
    rw [← hφF a ha, ← hφF b hb] at hab
    exact φ.injOn ha hb hab
  have hcov_t : ∀ t ∈ Icc (0 : ℝ) 1, ∃ (φ : OpenPartialHomeomorph (V) (V)) (δ : ℝ),
      0 < δ ∧
      αy y₀ hy₀ t ∈ φ.source ∧ φ.source ⊆ U ∧
      (∀ z ∈ φ.source, φ z = F z) ∧
      ContDiffOn ℝ 1 φ.symm φ.target ∧
      ∀ u ∈ Icc (0 : ℝ) 1, |u - t| < δ → αy y₀ hy₀ u ∈ φ.source := by
    intro t ht
    obtain ⟨φ, htφ, hφU, _, hφF, hφcd⟩ := hadamard_local_ift hF hinv (hU₀sub (hαyU y₀ hy₀ t ht).1)
    have hnhds : αy y₀ hy₀ ⁻¹' φ.source ∈ 𝓝[Icc 0 1] t :=
      (hαyc y₀ hy₀ t ht) (φ.open_source.mem_nhds htφ)
    obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
    exact ⟨φ, δ, hδ, htφ, hφU, hφF, hφcd, fun u hu hdist =>
      hδsub ⟨by simpa [Metric.mem_ball, Real.dist_eq] using hdist, hu⟩⟩
  have hlebesgue : ∃ N : ℕ, 0 < N ∧ ∀ i : Fin N,
      ∃ φ : OpenPartialHomeomorph (V) (V),
        φ.source ⊆ U ∧ (∀ z ∈ φ.source, φ z = F z) ∧ ContDiffOn ℝ 1 φ.symm φ.target ∧
        ∀ t ∈ Icc ((i.1 : ℝ) / N) (((i.1 : ℝ) + 1) / N), αy y₀ hy₀ t ∈ φ.source := by
    have hopen_cov : (Icc (0 : ℝ) 1) ⊆ ⋃ (p : { t // t ∈ Icc (0 : ℝ) 1 }),
        Metric.ball p.1 (Classical.choose (Classical.choose_spec (hcov_t p.1 p.2))) := by
      intro t ht
      refine mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self ?_⟩
      exact (Classical.choose_spec (Classical.choose_spec (hcov_t t ht))).1
    obtain ⟨ε, hε, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
      (fun _ => Metric.isOpen_ball) hopen_cov
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    have hNpos : 0 < N := by
      by_contra h0
      have hN0 : N = 0 := by omega
      subst hN0
      have : (0 : ℝ) < 2 / ε := by positivity
      linarith
    refine ⟨N, hNpos, fun i => ?_⟩
    let t_mid : ℝ := ((i.1 : ℝ) + 1 / 2) / N
    have ht_mid : t_mid ∈ Icc (0 : ℝ) 1 := by
      constructor
      · positivity
      · rw [div_le_one (Nat.cast_pos.mpr hNpos)]
        have hi : (i.1 : ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
        linarith
    obtain ⟨p, hp⟩ := hleb t_mid ht_mid
    let φ := Classical.choose (hcov_t p.1 p.2)
    let spec := Classical.choose_spec (Classical.choose_spec (hcov_t p.1 p.2))
    refine ⟨φ, spec.2.2.1, spec.2.2.2.1, spec.2.2.2.2.1, fun t ht => ?_⟩
    have ht01 : t ∈ Icc (0 : ℝ) 1 := by
      constructor
      · exact le_trans (by positivity) ht.1
      · exact ht.2.trans (by
          rw [div_le_one (Nat.cast_pos.mpr hNpos)]
          exact_mod_cast i.isLt)
    have hdist : dist t t_mid < ε := by
      rw [Real.dist_eq, abs_lt]
      have hNℝ : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
      have h1 : 1 / (N : ℝ) < ε / 2 := by
        rw [div_lt_div_iff₀ hNℝ (by norm_num : (0 : ℝ) < 2)]
        rw [div_lt_iff₀ hε] at hN
        linarith
      have hlo : -(1 / (2 * (N : ℝ))) ≤ t - t_mid := by
        dsimp [t_mid]
        have : (i.1 : ℝ) / N - ((i.1 : ℝ) + 1 / 2) / N = -(1 / (2 * (N : ℝ))) := by field_simp; ring
        linarith [ht.1]
      have hhi : t - t_mid ≤ 1 / (2 * (N : ℝ)) := by
        dsimp [t_mid]
        have : ((i.1 : ℝ) + 1) / N - ((i.1 : ℝ) + 1 / 2) / N = 1 / (2 * (N : ℝ)) := by field_simp; ring
        linarith [ht.2]
      have h2 : 1 / (2 * (N : ℝ)) < ε := by
        have : 1 / (2 * (N : ℝ)) ≤ 1 / (N : ℝ) :=
          one_div_le_one_div_of_le hNℝ (by linarith)
        linarith
      constructor <;> linarith
    have htball : t ∈ Metric.ball p.1 (Classical.choose (Classical.choose_spec (hcov_t p.1 p.2))) :=
      hp (Metric.mem_ball.mpr hdist)
    rw [Metric.mem_ball, Real.dist_eq] at htball
    exact spec.2.2.2.2.2 t ht01 htball
  obtain ⟨N, hNpos, hcharts⟩ := hlebesgue
  choose φi hφiU hφiF hφicd hφicov using hcharts
  have hstep_nbhd : ∀ i : Fin N, ∃ W : Set (V), IsOpen W ∧ y₀ ∈ W ∧
      ∀ y ∈ W, ∀ t ∈ Icc ((i.1 : ℝ) / N) (((i.1 : ℝ) + 1) / N), ray y t ∈ (φi i).target := by
    intro i
    let Ii := Icc ((i.1 : ℝ) / N) (((i.1 : ℝ) + 1) / N)
    have hopen : IsOpen { p : V × ℝ | ray p.1 p.2 ∈ (φi i).target } :=
      (φi i).open_target.preimage (by
        unfold ray
        exact ((continuous_const.sub continuous_snd).smul continuous_const).add
          (continuous_snd.smul continuous_fst))
    have hsub : {y₀} ×ˢ Ii ⊆ { p : V × ℝ | ray p.1 p.2 ∈ (φi i).target } := by
      rintro ⟨y', t⟩ ⟨hy', ht⟩
      change y' ∈ ({y₀} : Set (V)) at hy'
      rw [mem_singleton_iff] at hy'
      subst hy'
      change t ∈ Ii at ht
      change ray y' t ∈ (φi i).target
      have ht01 : t ∈ Icc (0 : ℝ) 1 := by
        constructor
        · exact le_trans (by positivity) ht.1
        · exact ht.2.trans (by
            rw [div_le_one (Nat.cast_pos.mpr hNpos)]; exact_mod_cast i.isLt)
      have hsrc := hφicov i t ht
      have hmap := (φi i).map_source hsrc
      rwa [hφiF i _ hsrc, (hαyU y' hy₀ t ht01).2] at hmap
    obtain ⟨W, _, hWo, _, hy₀W, hIiV, hWV⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_Icc hopen hsub
    exact ⟨W, hWo, hy₀W (mem_singleton y₀), fun y hy t ht => hWV (mk_mem_prod hy (hIiV ht))⟩
  choose Wi hWio hy₀Wi hWi using hstep_nbhd
  have hNℝ : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have hind : ∀ j : ℕ, j ≤ N → ∃ W : Set (V), IsOpen W ∧ y₀ ∈ W ∧
      ∃ hWB : W ⊆ B,
        ∀ y (hy : y ∈ W) (i : Fin N), i.1 < j →
          ∀ t ∈ Icc ((i.1 : ℝ) / N) (((i.1 : ℝ) + 1) / N),
            αy y (hWB hy) t = (φi i).symm (ray y t) := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨B, isOpen_ball, hy₀, Subset.rfl, fun _ _ i hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ j ih =>
      intro hjN
      obtain ⟨Wprev, hWpo, hy₀Wp, hWpB, hprev⟩ := ih (Nat.le_of_succ_le hjN)
      let i : Fin N := ⟨j, hjN⟩
      have hmatch_open : ∃ Wm : Set (V), IsOpen Wm ∧ y₀ ∈ Wm ∧
          ∀ y (hy : y ∈ Wprev ∩ Wm), αy y (hWpB hy.1) ((j : ℝ) / N) ∈ (φi i).source := by
        cases j with
        | zero =>
          refine ⟨univ, isOpen_univ, mem_univ _, fun y hy => ?_⟩
          have h0 : αy y (hWpB hy.1) 0 = αy y₀ hy₀ 0 := by rw [hαy0, hαy0]
          simpa [h0] using hφicov i 0 ⟨by simp [i], by positivity⟩
        | succ j' =>
          let i' : Fin N := ⟨j', by omega⟩
          let t_j : ℝ := ((j' : ℝ) + 1) / N
          let g : V → V := fun y => (φi i').symm (ray y t_j)
          have hray_t : Continuous (fun y : V => ray y t_j) :=
            continuous_const.add (continuous_const_smul t_j)
          have ht_j_in : t_j ∈ Icc ((i'.1 : ℝ) / N) (((i'.1 : ℝ) + 1) / N) :=
            ⟨div_le_div_of_nonneg_right (by linarith) hNℝ.le, le_rfl⟩
          have hg_cont : ContinuousOn g (Wi i') :=
            (φi i').continuousOn_symm.comp hray_t.continuousOn fun y hy => hWi i' y hy t_j ht_j_in
          let Wm : Set (V) := Wi i' ∩ g ⁻¹' (φi i).source
          have hWmo : IsOpen Wm := hg_cont.isOpen_inter_preimage (hWio i') (φi i).open_source
          have hy₀Wm : y₀ ∈ Wm := by
            refine ⟨hy₀Wi i', ?_⟩
            have hEq : g y₀ = αy y₀ hy₀ t_j := by
              have hsrc := hφicov i' t_j ht_j_in
              have ht01 : t_j ∈ Icc (0 : ℝ) 1 := by
                refine ⟨by positivity, ?_⟩
                rw [div_le_one hNℝ]
                exact_mod_cast (show j' + 1 ≤ N by omega)
              dsimp only [g]
              have hF0' : F (αy y₀ hy₀ t_j) = ray y₀ t_j := (hαyU y₀ hy₀ t_j ht01).2
              rw [← hF0', ← hφiF i' _ hsrc, (φi i').left_inv hsrc]
            change g y₀ ∈ (φi i).source
            rw [hEq]
            exact hφicov i t_j ⟨by simp only [i, t_j]; push_cast; rfl, by
              simp only [i, t_j]; push_cast
              apply div_le_div_of_nonneg_right _ hNℝ.le; linarith⟩
          refine ⟨Wm, hWmo, hy₀Wm, fun y hy => ?_⟩
          have hprev_eq := hprev y hy.1 i' (Nat.lt_succ_self j') t_j ht_j_in
          have hcast : ((j' + 1 : ℕ) : ℝ) / N = t_j := by dsimp [t_j]; push_cast; rfl
          rw [hcast, hprev_eq]
          exact hy.2.2
      obtain ⟨Wm, hWmo, hy₀Wm, hWm⟩ := hmatch_open
      let W := Wprev ∩ Wm ∩ Wi i
      have hWo : IsOpen W := (hWpo.inter hWmo).inter (hWio i)
      have hy₀W : y₀ ∈ W := ⟨⟨hy₀Wp, hy₀Wm⟩, hy₀Wi i⟩
      have hWB : W ⊆ B := fun y hy => hWpB hy.1.1
      refine ⟨W, hWo, hy₀W, hWB, fun y hy i₁ hi₁ t ht => ?_⟩
      by_cases hlt : i₁.1 < j
      · exact hprev y hy.1.1 i₁ hlt t ht
      · have heq : i₁ = i := Fin.ext (show i₁.1 = j by omega)
        subst heq
        have ht01 : ∀ u ∈ Icc ((i.1 : ℝ) / N) (((i.1 : ℝ) + 1) / N), u ∈ Icc (0 : ℝ) 1 := by
          intro u hu
          refine ⟨le_trans (by positivity) hu.1, hu.2.trans ?_⟩
          rw [div_le_one hNℝ]
          exact_mod_cast i.isLt
        have h0_in : (i.1 : ℝ) / N ∈ Icc ((i.1 : ℝ) / N) (((i.1 : ℝ) + 1) / N) :=
          ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) hNℝ.le⟩
        have h0_src : αy y (hWB hy) ((i.1 : ℝ) / N) ∈ (φi i).source := hWm y hy.1
        have h0_eq : αy y (hWB hy) ((i.1 : ℝ) / N) = (φi i).symm (ray y ((i.1 : ℝ) / N)) := by
          have hF0' : F (αy y (hWB hy) ((i.1 : ℝ) / N)) = ray y ((i.1 : ℝ) / N) :=
            (hαyU y (hWB hy) _ (ht01 _ h0_in)).2
          rw [← hF0', ← hφiF i _ h0_src, (φi i).left_inv h0_src]
        have hseg_c : ContinuousOn (fun u => (φi i).symm (ray y u))
            (Icc ((i.1 : ℝ) / N) (((i.1 : ℝ) + 1) / N)) :=
          (φi i).continuousOn_symm.comp (hray_cont y).continuousOn fun u hu => hWi i y hy.2 u hu
        exact lift_unique_on_interval hloc_inj isPreconnected_Icc h0_in
          ((hαyc y (hWB hy)).mono ht01) hseg_c
          (fun u hu => hU₀sub (hαyU y (hWB hy) u (ht01 u hu)).1)
          (fun u hu => by
            rw [(hαyU y (hWB hy) u (ht01 u hu)).2]
            have htgt := hWi i y hy.2 u hu
            have hsrc := (φi i).map_target htgt
            rw [← hφiF i _ hsrc, (φi i).right_inv htgt])
          h0_eq t ht
  obtain ⟨W, hWo, hy₀W, hWB, hWall⟩ := hind N le_rfl
  let ilast : Fin N := ⟨N - 1, Nat.sub_lt hNpos Nat.one_pos⟩
  have h1_in : (1 : ℝ) ∈ Icc ((ilast.1 : ℝ) / N) (((ilast.1 : ℝ) + 1) / N) := by
    have hcast : ((ilast.1 : ℝ) + 1) / N = 1 := by
      dsimp only [ilast]
      have h1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
        have : N - 1 + 1 = N := Nat.sub_add_cancel hNpos
        exact_mod_cast this
      rw [h1, div_self hNℝ.ne']
    rw [hcast]
    refine ⟨?_, le_rfl⟩
    rw [div_le_one hNℝ]
    exact_mod_cast Nat.sub_le N 1
  have hWsub : W ∩ Wi ilast ⊆ B ∩ (φi ilast).target := by
    intro y hy
    refine ⟨hWB hy.1, ?_⟩
    have h := hWi ilast y hy.2 1 h1_in
    simpa [ray] using h
  refine ⟨φi ilast, hφicov ilast 1 h1_in,
    (by simpa [ray] using hWi ilast y₀ (hy₀Wi ilast) 1 h1_in),
    hφiU ilast, hφiF ilast, hφicd ilast,
    W ∩ Wi ilast, hWo.inter (hWio ilast), ⟨hy₀W, hy₀Wi ilast⟩, hWsub, ?_⟩
  intro y hy
  have h := hWall y hy.1 ilast ilast.isLt 1 h1_in
  simpa [ray] using h

private lemma hadamard_ball_diffeo {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {F : V → V} {R : ℝ} (hR : 0 < R)
    (hF : ContDiffOn ℝ 1 F (ball 0 R))
    (hFc : ContinuousOn F (closedBall 0 R))
    (hinv : ∀ x ∈ ball (0 : V) R, Function.Injective (fderiv ℝ F x))
    (hclose : ∀ x ∈ closedBall (0 : V) R, ‖F x - x‖ < R / 8) :
    ∃ s : V → V,
      ContDiffOn ℝ 1 s (ball 0 (R / 2)) ∧
      (∀ y ∈ ball (0 : V) (R / 2), s y ∈ ball (0 : V) R ∧ F (s y) = y) ∧
      (∀ x ∈ ball (0 : V) R, F x ∈ ball (0 : V) (R / 4) → s (F x) = x) := by
  classical
  let B : Set (V) := ball 0 (R / 2)
  let U : Set (V) := ball 0 R ∩ F ⁻¹' B
  have hUopen : IsOpen U := hF.continuousOn.isOpen_inter_preimage isOpen_ball isOpen_ball
  have hF0 : F 0 ∈ B := by
    have h0 := hclose 0 (mem_closedBall_self hR.le)
    rw [mem_ball_zero_iff]
    simpa using lt_trans h0 (by linarith)
  have h0U : (0 : V) ∈ U := ⟨mem_ball_self hR, hF0⟩
  let U₀ : Set (V) := connectedComponentIn U 0
  have hU₀sub : U₀ ⊆ U := connectedComponentIn_subset U 0
  have hU₀conn : IsConnected U₀ :=
    ⟨⟨0, mem_connectedComponentIn h0U⟩, isPreconnected_connectedComponentIn⟩
  have hloc_inj : ∀ x ∈ U, ∃ N : Set (V), IsOpen N ∧ x ∈ N ∧ Set.InjOn F N := by
    intro x hx
    obtain ⟨φ, hxφ, _, _, hφF, _⟩ := hadamard_local_ift hF hinv hx
    refine ⟨φ.source, φ.open_source, hxφ, fun a ha b hb hab => ?_⟩
    rw [← hφF a ha, ← hφF b hb] at hab
    exact φ.injOn ha hb hab
  choose αy hαyc hαy0 hαyU using fun y hy => hadamard_ray_lift hR hF hFc hinv hclose hy
  let s : V → V := fun y => if hy : y ∈ B then αy y hy 1 else 0
  have hs_cd : ContDiffOn ℝ 1 s B := by
    intro y₀ hy₀
    obtain ⟨φ, _, hy₀t, _, _, hφcd, W, hWo, hy₀W, hWsub, hWeq⟩ :=
      hadamard_section_loc_eq hF hinv αy hαyc hαy0 hαyU hy₀
    have hφat : ContDiffAt ℝ 1 φ.symm y₀ := hφcd.contDiffAt (φ.open_target.mem_nhds hy₀t)
    refine (hφat.congr_of_eventuallyEq
      (Filter.mem_of_superset (hWo.mem_nhds hy₀W) fun y hy => ?_)).contDiffWithinAt
    have hyB : y ∈ B := (hWsub hy).1
    change s y = φ.symm y
    simp only [s, dif_pos hyB]
    exact hWeq y hy
  have hs_cont : ContinuousOn s B := hs_cd.continuousOn
  have hs_inU₀ : ∀ y ∈ B, s y ∈ U₀ := by
    intro y hy
    simp only [s, dif_pos hy]
    exact (hαyU y hy 1 ⟨zero_le_one, le_rfl⟩).1
  have hs_right : ∀ y ∈ B, F (s y) = y := by
    intro y hy
    simp only [s, dif_pos hy]
    simpa using (hαyU y hy 1 ⟨zero_le_one, le_rfl⟩).2
  have hs_F0 : s (F 0) = 0 := by
    simp only [s, dif_pos hF0]
    exact lift_unique_on_interval hloc_inj isPreconnected_Icc ⟨le_rfl, zero_le_one⟩
      (hαyc (F 0) hF0) continuousOn_const
      (fun t ht => hU₀sub (hαyU (F 0) hF0 t ht).1)
      (fun t ht => by
        rw [(hαyU (F 0) hF0 t ht).2]
        simp [← add_smul])
      (hαy0 (F 0) hF0) 1 ⟨zero_le_one, le_rfl⟩
  have hs_surj : s '' B = U₀ := by
    let S : Set U₀ := { x | x.1 ∈ s '' B }
    have hSne : S.Nonempty := ⟨⟨0, mem_connectedComponentIn h0U⟩, F 0, hF0, hs_F0⟩
    have hSopen : IsOpen S := by
      rw [isOpen_iff_mem_nhds]
      rintro ⟨x, hxU₀⟩ ⟨y, hyB, hxy⟩
      change s y = x at hxy
      obtain ⟨φ, hsφ, _, _, hφF, _, W, hWo, hyW, hWsub, hWeq⟩ :=
        hadamard_section_loc_eq hF hinv αy hαyc hαy0 hαyU hyB
      have hxφ : x ∈ φ.source := by
        have hsy : s y = αy y hyB 1 := dif_pos hyB
        rw [← hxy, hsy]; exact hsφ
      have hFx : F x = y := hxy ▸ hs_right y hyB
      let V₀ : Set V := φ.source ∩ U ∩ F ⁻¹' W
      have hVo : IsOpen V₀ := by
        have h1 : IsOpen (φ.source ∩ U) := φ.open_source.inter hUopen
        have hFcU : ContinuousOn F (φ.source ∩ U) :=
          hF.continuousOn.mono (fun z hz => hz.2.1)
        simpa [V₀, Set.inter_assoc] using hFcU.isOpen_inter_preimage h1 hWo
      have hxV : x ∈ V₀ := ⟨⟨hxφ, hU₀sub hxU₀⟩, show F x ∈ W from hFx.symm ▸ hyW⟩
      have hpre : (Subtype.val : U₀ → V) ⁻¹' V₀ ∈ 𝓝 (⟨x, hxU₀⟩ : U₀) :=
        (continuous_subtype_val.continuousAt).preimage_mem_nhds (hVo.mem_nhds hxV)
      refine Filter.mem_of_superset hpre fun z hz => ?_
      refine ⟨F z.1, (hWsub hz.2).1, ?_⟩
      have hzB : F z.1 ∈ B := (hWsub hz.2).1
      simp only [s, dif_pos hzB]
      rw [hWeq (F z.1) hz.2, ← hφF z.1 hz.1.1, φ.left_inv hz.1.1]
    have hSclosed : IsClosed S := by
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      rintro ⟨x, hxU₀⟩ hnot
      have hFxB : F x ∈ B := (hU₀sub hxU₀).2
      let x' := s (F x)
      have hne : x ≠ x' := fun h => hnot ⟨F x, hFxB, h.symm⟩
      obtain ⟨V₁, V₂, hVo, hV'o, hxV, hx'V', hdisj⟩ := t2_separation hne
      have hsF_cont : ContinuousAt (fun z : V => s (F z)) x :=
        (hs_cont.continuousAt (isOpen_ball.mem_nhds hFxB)).comp
          (hF.continuousOn.continuousAt (isOpen_ball.mem_nhds (hU₀sub hxU₀).1))
      have hnhds : V₁ ∩ (fun z => s (F z)) ⁻¹' V₂ ∈ 𝓝 x :=
        Filter.inter_mem (hVo.mem_nhds hxV) (hsF_cont.preimage_mem_nhds (hV'o.mem_nhds hx'V'))
      have hpre : (Subtype.val : U₀ → V) ⁻¹' (V₁ ∩ (fun z => s (F z)) ⁻¹' V₂) ∈
          𝓝 (⟨x, hxU₀⟩ : U₀) :=
        (continuous_subtype_val.continuousAt).preimage_mem_nhds hnhds
      refine Filter.mem_of_superset hpre fun z ⟨hzV, hzsV'⟩ hzS => ?_
      rcases hzS with ⟨y, hyB, hyz⟩
      have hFz : F z.1 = y := hyz ▸ hs_right y hyB
      have hsz : s (F z.1) = z.1 := by rw [hFz, hyz]
      change s (F z.1) ∈ V₂ at hzsV'
      rw [hsz] at hzsV'
      exact Set.disjoint_left.mp hdisj hzV hzsV'
    have : PreconnectedSpace U₀ := isPreconnected_iff_preconnectedSpace.mp hU₀conn.2
    have hclopen : IsClopen S := ⟨hSclosed, hSopen⟩
    have hSuniv : S = univ := hclopen.eq_univ hSne
    ext x
    constructor
    · rintro ⟨y, hyB, rfl⟩; exact hs_inU₀ y hyB
    · intro hxU₀
      exact show (⟨x, hxU₀⟩ : U₀) ∈ S from hSuniv.symm ▸ mem_univ _
  have hs_left_U₀ : ∀ x ∈ U₀, s (F x) = x := by
    intro x hxU₀
    have hximg : x ∈ s '' B := hs_surj.symm ▸ hxU₀
    rcases hximg with ⟨y, hyB, rfl⟩
    rw [hs_right y hyB]
  refine ⟨s, hs_cd, fun y hy => ⟨(hU₀sub (hs_inU₀ y hy)).1, hs_right y hy⟩, ?_⟩
  intro x hxR hFx4
  rw [mem_ball_zero_iff] at hFx4
  have hclx := hclose x (ball_subset_closedBall hxR)
  have hxnorm : ‖x‖ < 3 * R / 8 := by
    have htri : ‖x‖ ≤ ‖F x‖ + ‖F x - x‖ := by
      have : x = F x - (F x - x) := by abel
      calc ‖x‖ = ‖F x - (F x - x)‖ := by rw [← this]
        _ ≤ ‖F x‖ + ‖F x - x‖ := norm_sub_le _ _
    linarith
  have hseg_U : ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ U := by
    intro t ht
    have htnorm : ‖t • x‖ < 3 * R / 8 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      calc t * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg x)
        _ = ‖x‖ := one_mul _
        _ < 3 * R / 8 := hxnorm
    have htR : t • x ∈ ball (0 : V) R := by rw [mem_ball_zero_iff]; linarith
    have hFt : F (t • x) ∈ B := by
      rw [mem_ball_zero_iff]
      have hcl := hclose (t • x) (ball_subset_closedBall htR)
      have htri : ‖F (t • x)‖ ≤ ‖t • x‖ + ‖F (t • x) - t • x‖ := by
        have : F (t • x) = t • x + (F (t • x) - t • x) := by abel
        calc ‖F (t • x)‖ = ‖t • x + (F (t • x) - t • x)‖ := by rw [← this]
          _ ≤ ‖t • x‖ + ‖F (t • x) - t • x‖ := norm_add_le _ _
      linarith
    exact ⟨htR, hFt⟩
  have hxU₀ : x ∈ U₀ := by
    have hsub : (fun t : ℝ => t • x) '' Icc (0 : ℝ) 1 ⊆ U₀ :=
      (isPreconnected_Icc.image (fun t : ℝ => t • x) (continuous_id.smul continuous_const).continuousOn).subset_connectedComponentIn
        ⟨0, ⟨le_rfl, zero_le_one⟩, zero_smul ℝ x⟩
        (by rintro _ ⟨t, ht, rfl⟩; exact hseg_U t ht)
    exact hsub ⟨1, ⟨zero_le_one, le_rfl⟩, one_smul ℝ x⟩
  exact hs_left_U₀ x hxU₀


/-! ### Section 4: Adapted smooth chart and continuous slope operators -/

private lemma disjoint_CU_aux {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
    {S C U : Distribution n M} {x : M}
    (hsplit : Disjoint (S x) (C x) ∧ IsCompl (S x ⊔ C x) (U x)) :
    Disjoint (C x) (U x) :=
  hsplit.2.disjoint.mono_left le_sup_right

private lemma cs_inf_cu_eq_c_aux {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
    {S C U : Distribution n M} {x : M}
    (hsplit : Disjoint (S x) (C x) ∧ IsCompl (S x ⊔ C x) (U x)) :
    (S x ⊔ C x) ⊓ (C x ⊔ U x) = C x := by
  apply le_antisymm
  · intro v ⟨hvSC, hvCU⟩
    rcases Submodule.mem_sup.mp hvCU with ⟨c₁, hc₁, u₁, hu₁, rfl⟩
    have hu_in_SC : u₁ ∈ S x ⊔ C x := by
      have hc₁_in : c₁ ∈ S x ⊔ C x := Submodule.mem_sup_right hc₁
      simpa [add_sub_cancel_left] using (S x ⊔ C x).sub_mem hvSC hc₁_in
    have hu_zero : u₁ = 0 := by
      have hmem : u₁ ∈ (S x ⊔ C x) ⊓ U x := ⟨hu_in_SC, hu₁⟩
      rw [hsplit.2.inf_eq_bot] at hmem
      exact (Submodule.mem_bot ℝ).mp hmem
    simpa [hu_zero] using hc₁
  · exact le_inf le_sup_right le_sup_left

private lemma finrank_invariantBundle_aux {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    {f : Dynamics n M} {k : ℕ} {D : Distribution n M}
    (hD : InvariantBundle f k D) (x : M) :
    Module.finrank ℝ (D x) = k := by
  obtain ⟨U, _, hxU, v, _, hframe⟩ := hD.2 x
  obtain ⟨hlin, hspan⟩ := hframe x hxU
  rw [← hspan, finrank_span_eq_card hlin, Fintype.card_fin]

private lemma finrank_sup_disjoint_aux {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (A B : Submodule ℝ V) (h : Disjoint A B) :
    Module.finrank ℝ (A ⊔ B : Submodule ℝ V) = Module.finrank ℝ A + Module.finrank ℝ B := by
  have heq := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [h.eq_bot, finrank_bot, add_zero] at heq
  exact heq

private lemma chart_comp_contDiffAt {n k : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    {x₀ : M} {p : E k → M} (hp : ContMDiff 𝓘(ℝ, E k) 𝓘(ℝ, E n) 1 p)
    {v : E k} (hv : p v ∈ (chartAt (E n) x₀).source) :
    ContDiffAt ℝ 1 (chartAt (E n) x₀ ∘ p) v ∧
    fderiv ℝ (chartAt (E n) x₀ ∘ p) v =
      (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) (chartAt (E n) x₀) (p v)).comp
        (mfderiv 𝓘(ℝ, E k) 𝓘(ℝ, E n) p v) := by
  have hchart_cd : ContMDiffAt 𝓘(ℝ, E n) 𝓘(ℝ, E n) 1 (chartAt (E n) x₀) (p v) :=
    ((contMDiffOn_chart (I := 𝓘(ℝ, E n)) (n := ∞) (x := x₀)).contMDiffAt
      ((chartAt (E n) x₀).open_source.mem_nhds hv)).of_le (by simp)
  have hcomp_md : ContMDiffAt 𝓘(ℝ, E k) 𝓘(ℝ, E n) 1 (chartAt (E n) x₀ ∘ p) v :=
    hchart_cd.comp v (hp v)
  have hcomp_cd : ContDiffAt ℝ 1 (chartAt (E n) x₀ ∘ p) v :=
    (contMDiffAt_iff_contDiffAt (f := chartAt (E n) x₀ ∘ p)).mp hcomp_md
  have hfderiv : fderiv ℝ (chartAt (E n) x₀ ∘ p) v =
      (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) (chartAt (E n) x₀) (p v)).comp
        (mfderiv 𝓘(ℝ, E k) 𝓘(ℝ, E n) p v) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp v (hchart_cd.mdifferentiableAt one_ne_zero)
      ((hp v).mdifferentiableAt one_ne_zero)
  exact ⟨hcomp_cd, hfderiv⟩

private lemma chart_symm_comp_contMDiffAt {n k : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    {x₀ : M} {q : E k → E n} {v : E k} (hq : ContDiffAt ℝ 1 q v)
    (hqt : q v ∈ (chartAt (E n) x₀).target) :
    ContMDiffAt 𝓘(ℝ, E k) 𝓘(ℝ, E n) 1 ((chartAt (E n) x₀).symm ∘ q) v ∧
    ∀ w : E k,
      (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) (chartAt (E n) x₀) ((chartAt (E n) x₀).symm (q v)))
        (mfderiv 𝓘(ℝ, E k) 𝓘(ℝ, E n) ((chartAt (E n) x₀).symm ∘ q) v w) =
      fderiv ℝ q v w := by
  have hsymm_cd : ContMDiffAt 𝓘(ℝ, E n) 𝓘(ℝ, E n) 1 (chartAt (E n) x₀).symm (q v) :=
    ((contMDiffOn_chart_symm (I := 𝓘(ℝ, E n)) (n := ∞) (x := x₀)).contMDiffAt
      ((chartAt (E n) x₀).open_target.mem_nhds hqt)).of_le (by simp)
  have hq_md : ContMDiffAt 𝓘(ℝ, E k) 𝓘(ℝ, E n) 1 q v :=
    (contMDiffAt_iff_contDiffAt (f := q)).mpr hq
  have hcomp_md : ContMDiffAt 𝓘(ℝ, E k) 𝓘(ℝ, E n) 1 ((chartAt (E n) x₀).symm ∘ q) v :=
    hsymm_cd.comp v hq_md
  have hsrc : (chartAt (E n) x₀).symm (q v) ∈ (chartAt (E n) x₀).source :=
    (chartAt (E n) x₀).map_target hqt
  have hchart_md : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E n) (chartAt (E n) x₀)
      ((chartAt (E n) x₀).symm (q v)) :=
    (((contMDiffOn_chart (I := 𝓘(ℝ, E n)) (n := ∞) (x := x₀)).contMDiffAt
      ((chartAt (E n) x₀).open_source.mem_nhds hsrc)).of_le (by simp)).mdifferentiableAt one_ne_zero
  refine ⟨hcomp_md, fun w => ?_⟩
  have hcomp := mfderiv_comp (I := 𝓘(ℝ, E k)) (I' := 𝓘(ℝ, E n)) (I'' := 𝓘(ℝ, E n))
    (g := chartAt (E n) x₀) (f := (chartAt (E n) x₀).symm ∘ q) v hchart_md
    (hcomp_md.mdifferentiableAt one_ne_zero)
  have hev : (chartAt (E n) x₀ ∘ (chartAt (E n) x₀).symm ∘ q) =ᶠ[𝓝 v] q := by
    have hnhds : q ⁻¹' (chartAt (E n) x₀).target ∈ 𝓝 v :=
      hq.continuousAt.preimage_mem_nhds ((chartAt (E n) x₀).open_target.mem_nhds hqt)
    filter_upwards [hnhds] with u hu
    exact (chartAt (E n) x₀).right_inv hu
  have h1 := congrArg (fun L : E k →L[ℝ] E n => L w) hcomp
  have h2 := congrArg (fun L : E k →L[ℝ] E n => L w) (hev.mfderiv_eq.trans mfderiv_eq_fderiv)
  exact h1.symm.trans h2

private lemma mfderiv_chartAt_injective {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    {x₀ y : M} (hy : y ∈ (chartAt (E n) x₀).source) :
    Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) (chartAt (E n) x₀) y) := by
  rw [mfderiv_chartAt_eq_tangentCoordChange hy]
  have hy_ext : y ∈ (extChartAt 𝓘(ℝ, E n) x₀).source := by simpa [extChartAt_source] using hy
  have hcomp : (tangentCoordChange 𝓘(ℝ, E n) x₀ y y).comp
      (tangentCoordChange 𝓘(ℝ, E n) y x₀ y) = ContinuousLinearMap.id ℝ (E n) := by
    ext v
    rw [ContinuousLinearMap.comp_apply,
      tangentCoordChange_comp ⟨⟨mem_extChartAt_source y, hy_ext⟩, mem_extChartAt_source y⟩,
      tangentCoordChange_self (mem_extChartAt_source y)]
    rfl
  intro a b hab
  have h := congrArg (tangentCoordChange 𝓘(ℝ, E n) x₀ y y) hab
  have ha := congrArg (fun T : E n →L[ℝ] E n => T a) hcomp
  have hb := congrArg (fun T : E n →L[ℝ] E n => T b) hcomp
  exact ha.symm.trans (h.trans hb)

private lemma inv_of_norm_sub_one_le_half {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (T : V →L[ℝ] V) (hT : ‖T - 1‖ ≤ 1 / 2) :
    ∃ S : V →L[ℝ] V, S.comp T = ContinuousLinearMap.id ℝ V ∧
      T.comp S = ContinuousLinearMap.id ℝ V ∧ ‖S‖ ≤ 2 := by
  have hlb : ∀ v : V, (1 / 2) * ‖v‖ ≤ ‖T v‖ := by
    intro v
    have h1 : ‖(T - 1) v‖ ≤ (1 / 2) * ‖v‖ :=
      (ContinuousLinearMap.le_opNorm (T - 1) v).trans
        (mul_le_mul_of_nonneg_right hT (norm_nonneg v))
    have h2 : ‖v‖ - ‖T v‖ ≤ ‖(T - 1) v‖ := by
      have : (T - 1) v = T v - v := rfl
      rw [this, norm_sub_rev]
      exact norm_sub_norm_le v (T v)
    linarith
  have hinj : Function.Injective T := by
    intro a b hab
    have hsub : T (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have h0 := hlb (a - b)
    rw [hsub, norm_zero] at h0
    have hn : ‖a - b‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hn)
  have hsurj : Function.Surjective T := LinearMap.injective_iff_surjective.mp hinj
  let e : V ≃L[ℝ] V := (LinearEquiv.ofBijective T.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  refine ⟨e.symm.toContinuousLinearMap, ?_, ?_, ?_⟩
  · ext v; exact e.symm_apply_apply v
  · ext v; exact e.apply_symm_apply v
  · refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
    have h := hlb (e.symm v)
    have hev : T (e.symm v) = v := e.apply_symm_apply v
    rw [hev] at h
    change ‖e.symm v‖ ≤ 2 * ‖v‖
    linarith

private lemma clm_sum_smulRight_apply {ι : Type*} [Fintype ι] {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (f : ι → A →L[ℝ] ℝ) (w : ι → B) (a : A) :
    (∑ i : ι, (f i).smulRight (w i)) a = ∑ i : ι, f i a • w i := by
  have : ∀ s : Finset ι, (∑ i ∈ s, (f i).smulRight (w i)) a = ∑ i ∈ s, f i a • w i := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simp [Finset.sum_insert hi, ih]
  exact this Finset.univ

private structure AdaptedChartData {n : ℕ} (s c u : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (S C U : Distribution n M) (x₀ : M) where
  L : (E s × E c × E u) ≃L[ℝ] E n
  φ : OpenPartialHomeomorph M (E s × E c × E u)
  V₁ : Set M
  A_cs : M → (E s × E c →L[ℝ] E u)
  A_cu : M → (E c × E u →L[ℝ] E s)
  φ_def : ∀ y, φ y = L.symm (chartAt (E n) x₀ y - chartAt (E n) x₀ x₀)
  φ_symm_def : ∀ p, φ.symm p = (chartAt (E n) x₀).symm (L p + chartAt (E n) x₀ x₀)
  φ_source : φ.source = (chartAt (E n) x₀).source
  φ_x₀ : φ x₀ = (0, 0, 0)
  V₁_open : IsOpen V₁
  x₀_mem_V₁ : x₀ ∈ V₁
  V₁_sub : V₁ ⊆ φ.source
  norm_A_cs : ∀ y ∈ V₁, ‖A_cs y‖ ≤ 1 / 4
  norm_A_cu : ∀ y ∈ V₁, ‖A_cu y‖ ≤ 1 / 4
  mem_cs_iff : ∀ y ∈ V₁, ∀ w : TangentSpace 𝓘(ℝ, E n) y,
    let w' := L.symm (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) (chartAt (E n) x₀) y w)
    w ∈ S y ⊔ C y ↔ w'.2.2 = A_cs y (w'.1, w'.2.1)
  mem_cu_iff : ∀ y ∈ V₁, ∀ w : TangentSpace 𝓘(ℝ, E n) y,
    let w' := L.symm (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) (chartAt (E n) x₀) y w)
    w ∈ C y ⊔ U y ↔ w'.1 = A_cu y (w'.2.1, w'.2.2)

set_option maxHeartbeats 800000 in
private lemma exists_adaptedChartData {n s c u : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    {f : Dynamics n M} {S C U : Distribution n M}
    (hdim : s + c + u = n)
    (hS : InvariantBundle f s S) (hC : InvariantBundle f c C) (hU : InvariantBundle f u U)
    (hsplit : ∀ x, Disjoint (S x) (C x) ∧ IsCompl (S x ⊔ C x) (U x))
    (x₀ : M) :
    Nonempty (AdaptedChartData s c u S C U x₀) := by
  obtain ⟨U_S, hUSo, hx₀S, vS, hvSc, hvSf⟩ := hS.2 x₀
  obtain ⟨U_C, hUCo, hx₀C, vC, hvCc, hvCf⟩ := hC.2 x₀
  obtain ⟨U_U, hUUo, hx₀U, vU, hvUc, hvUf⟩ := hU.2 x₀
  let U₀ : Set M := U_S ∩ U_C ∩ U_U ∩ (chartAt (E n) x₀).source
  have hU₀o : IsOpen U₀ := ((hUSo.inter hUCo).inter hUUo).inter (chartAt (E n) x₀).open_source
  have hx₀U₀ : x₀ ∈ U₀ := ⟨⟨⟨hx₀S, hx₀C⟩, hx₀U⟩, mem_chart_source (E n) x₀⟩
  -- Construct L : E s × E c × E u ≃L[ℝ] E n from the frame at x₀
  let vS0 : Fin s → E n := fun i => vS i x₀
  let vC0 : Fin c → E n := fun j => vC j x₀
  let vU0 : Fin u → E n := fun k => vU k x₀
  let L_lin : (E s × E c × E u) →ₗ[ℝ] E n :=
    { toFun := fun p =>
        (∑ i : Fin s, p.1 i • vS0 i) +
        (∑ j : Fin c, p.2.1 j • vC0 j) +
        (∑ k : Fin u, p.2.2 k • vU0 k)
      map_add' := fun p q => by
        simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun r p => by
        simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, mul_smul,
          ← Finset.smul_sum, RingHom.id_apply, smul_add] }
  have hL_inj : Function.Injective L_lin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨a, b, d⟩ hzero
    change (∑ i : Fin s, a i • vS i x₀) + (∑ j : Fin c, b j • vC j x₀) +
        (∑ k : Fin u, d k • vU k x₀) = 0 at hzero
    have haS : (∑ i : Fin s, a i • vS i x₀) ∈ S x₀ := by
      rw [← (hvSf x₀ hx₀S).2]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hbC : (∑ j : Fin c, b j • vC j x₀) ∈ C x₀ := by
      rw [← (hvCf x₀ hx₀C).2]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hdU : (∑ k : Fin u, d k • vU k x₀) ∈ U x₀ := by
      rw [← (hvUf x₀ hx₀U).2]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    have hSC : (∑ i : Fin s, a i • vS i x₀) + (∑ j : Fin c, b j • vC j x₀) ∈ S x₀ ⊔ C x₀ :=
      Submodule.add_mem_sup haS hbC
    have hd_neg : (∑ k : Fin u, d k • vU k x₀) =
        -((∑ i : Fin s, a i • vS i x₀) + (∑ j : Fin c, b j • vC j x₀)) :=
      eq_neg_of_add_eq_zero_right hzero
    have hd_in_SC : (∑ k : Fin u, d k • vU k x₀) ∈ S x₀ ⊔ C x₀ := by
      rw [hd_neg]; exact (S x₀ ⊔ C x₀).neg_mem hSC
    have hd0 : (∑ k : Fin u, d k • vU k x₀) = 0 := by
      have hmem : (∑ k : Fin u, d k • vU k x₀) ∈ (S x₀ ⊔ C x₀) ⊓ U x₀ := ⟨hd_in_SC, hdU⟩
      rw [(hsplit x₀).2.inf_eq_bot] at hmem
      exact (Submodule.mem_bot ℝ).mp hmem
    have hab0 : (∑ i : Fin s, a i • vS i x₀) + (∑ j : Fin c, b j • vC j x₀) = 0 := by
      rw [hd0, add_zero] at hzero; exact hzero
    have hb_in_S : (∑ j : Fin c, b j • vC j x₀) ∈ S x₀ := by
      have : (∑ j : Fin c, b j • vC j x₀) = -(∑ i : Fin s, a i • vS i x₀) :=
        eq_neg_of_add_eq_zero_right hab0
      rw [this]; exact (S x₀).neg_mem haS
    have hb0 : (∑ j : Fin c, b j • vC j x₀) = 0 := by
      have hmem : (∑ j : Fin c, b j • vC j x₀) ∈ S x₀ ⊓ C x₀ := ⟨hb_in_S, hbC⟩
      rw [(hsplit x₀).1.eq_bot] at hmem
      exact (Submodule.mem_bot ℝ).mp hmem
    have ha0 : (∑ i : Fin s, a i • vS i x₀) = 0 := by
      rw [hb0, add_zero] at hab0; exact hab0
    have ha_eq : a = 0 := by
      ext i
      exact Fintype.linearIndependent_iff.mp (hvSf x₀ hx₀S).1 (fun j => a j) ha0 i
    have hb_eq : b = 0 := by
      ext j
      exact Fintype.linearIndependent_iff.mp (hvCf x₀ hx₀C).1 (fun k => b k) hb0 j
    have hd_eq : d = 0 := by
      ext k
      exact Fintype.linearIndependent_iff.mp (hvUf x₀ hx₀U).1 (fun l => d l) hd0 k
    ext <;> simp [ha_eq, hb_eq, hd_eq]
  have hfin_eq : Module.finrank ℝ (E s × E c × E u) = Module.finrank ℝ (E n) := by
    simp only [Module.finrank_prod, E, finrank_euclideanSpace_fin]
    omega
  have hL_surj : Function.Surjective L_lin :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hL_inj
  have hL_ex : ∃ L : (E s × E c × E u) ≃L[ℝ] E n, ∀ p, L p = L_lin p :=
    ⟨(LinearEquiv.ofBijective L_lin ⟨hL_inj, hL_surj⟩).toContinuousLinearEquiv, fun _ => rfl⟩
  obtain ⟨L, hL_eq⟩ := hL_ex
  let shiftHomeo : E n ≃ₜ E s × E c × E u :=
    (Homeomorph.addRight (-chartAt (E n) x₀ x₀)).trans L.symm.toHomeomorph
  let φ : OpenPartialHomeomorph M (E s × E c × E u) :=
    (chartAt (E n) x₀).transHomeomorph shiftHomeo
  -- Pushed-forward continuous frame vectors in E s × E c × E u
  let triv := trivializationAt (E n) (TangentSpace 𝓘(ℝ, E n)) x₀
  let wS : Fin s → M → E s × E c × E u := fun i y => L.symm (triv ⟨y, vS i y⟩).2
  let wC : Fin c → M → E s × E c × E u := fun j y => L.symm (triv ⟨y, vC j y⟩).2
  let wU : Fin u → M → E s × E c × E u := fun k y => L.symm (triv ⟨y, vU k y⟩).2
  have hw_cont : (∀ i, ContinuousOn (wS i) U₀) ∧ (∀ j, ContinuousOn (wC j) U₀) ∧
      (∀ k, ContinuousOn (wU k) U₀) := by
    refine ⟨fun i => ?_, fun j => ?_, fun k => ?_⟩
    · exact L.symm.continuous.comp_continuousOn <|
        continuous_snd.comp_continuousOn <|
          triv.continuousOn_toFun.comp ((hvSc i).mono (fun y hy => hy.1.1.1))
            (fun y hy => by
              change y ∈ (chartAt (E n) x₀).source
              exact hy.2)
    · exact L.symm.continuous.comp_continuousOn <|
        continuous_snd.comp_continuousOn <|
          triv.continuousOn_toFun.comp ((hvCc j).mono (fun y hy => hy.1.1.2))
            (fun y hy => by
              change y ∈ (chartAt (E n) x₀).source
              exact hy.2)
    · exact L.symm.continuous.comp_continuousOn <|
        continuous_snd.comp_continuousOn <|
          triv.continuousOn_toFun.comp ((hvUc k).mono (fun y hy => hy.1.2))
            (fun y hy => by
              change y ∈ (chartAt (E n) x₀).source
              exact hy.2)
  have htriv_eq : ∀ y ∈ (chartAt (E n) x₀).source, ∀ w : TangentSpace 𝓘(ℝ, E n) y,
      (triv ⟨y, w⟩).2 = mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) (chartAt (E n) x₀) y w := by
    intro y hy w
    rw [mfderiv_chartAt_eq_tangentCoordChange hy]
    rfl
  -- Linear maps M_cs, N_cs, M_cu, N_cu built continuously from wS, wC, wU
  let π_sc : (E s × E c × E u) →L[ℝ] E s × E c :=
    (ContinuousLinearMap.fst ℝ (E s) (E c × E u)).prod
      ((ContinuousLinearMap.fst ℝ (E c) (E u)).comp (ContinuousLinearMap.snd ℝ (E s) (E c × E u)))
  let π_u : (E s × E c × E u) →L[ℝ] E u :=
    (ContinuousLinearMap.snd ℝ (E c) (E u)).comp (ContinuousLinearMap.snd ℝ (E s) (E c × E u))
  let π_cu : (E s × E c × E u) →L[ℝ] E c × E u :=
    ContinuousLinearMap.snd ℝ (E s) (E c × E u)
  let π_s : (E s × E c × E u) →L[ℝ] E s :=
    ContinuousLinearMap.fst ℝ (E s) (E c × E u)
  let F_cs : M → (E s × E c →L[ℝ] E s × E c × E u) := fun y =>
    (∑ i : Fin s, ((EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ (E s) (E c))).smulRight
      (wS i y)) +
    (∑ j : Fin c, ((EuclideanSpace.proj j).comp (ContinuousLinearMap.snd ℝ (E s) (E c))).smulRight
      (wC j y))
  let F_cu : M → (E c × E u →L[ℝ] E s × E c × E u) := fun y =>
    (∑ j : Fin c, ((EuclideanSpace.proj j).comp (ContinuousLinearMap.fst ℝ (E c) (E u))).smulRight
      (wC j y)) +
    (∑ k : Fin u, ((EuclideanSpace.proj k).comp (ContinuousLinearMap.snd ℝ (E c) (E u))).smulRight
      (wU k y))
  let M_cs : M → (E s × E c →L[ℝ] E s × E c) := fun y => π_sc.comp (F_cs y)
  let N_cs : M → (E s × E c →L[ℝ] E u) := fun y => π_u.comp (F_cs y)
  let M_cu : M → (E c × E u →L[ℝ] E c × E u) := fun y => π_cu.comp (F_cu y)
  let N_cu : M → (E c × E u →L[ℝ] E s) := fun y => π_s.comp (F_cu y)
  have hFcs_cont : ContinuousOn F_cs U₀ := by
    refine ContinuousOn.add ?_ ?_
    · exact continuousOn_finsetSum _ fun i _ =>
        (ContinuousLinearMap.smulRightL ℝ (E s × E c) (E s × E c × E u) _).continuous.comp_continuousOn
          (hw_cont.1 i)
    · exact continuousOn_finsetSum _ fun j _ =>
        (ContinuousLinearMap.smulRightL ℝ (E s × E c) (E s × E c × E u) _).continuous.comp_continuousOn
          (hw_cont.2.1 j)
  have hFcu_cont : ContinuousOn F_cu U₀ := by
    refine ContinuousOn.add ?_ ?_
    · exact continuousOn_finsetSum _ fun j _ =>
        (ContinuousLinearMap.smulRightL ℝ (E c × E u) (E s × E c × E u) _).continuous.comp_continuousOn
          (hw_cont.2.1 j)
    · exact continuousOn_finsetSum _ fun k _ =>
        (ContinuousLinearMap.smulRightL ℝ (E c × E u) (E s × E c × E u) _).continuous.comp_continuousOn
          (hw_cont.2.2 k)
  have hMcs_cont : ContinuousOn M_cs U₀ :=
    (ContinuousLinearMap.compL ℝ (E s × E c) (E s × E c × E u) (E s × E c) π_sc).continuous.comp_continuousOn hFcs_cont
  have hNcs_cont : ContinuousOn N_cs U₀ :=
    (ContinuousLinearMap.compL ℝ (E s × E c) (E s × E c × E u) (E u) π_u).continuous.comp_continuousOn hFcs_cont
  have hMcu_cont : ContinuousOn M_cu U₀ :=
    (ContinuousLinearMap.compL ℝ (E c × E u) (E s × E c × E u) (E c × E u) π_cu).continuous.comp_continuousOn hFcu_cont
  have hNcu_cont : ContinuousOn N_cu U₀ :=
    (ContinuousLinearMap.compL ℝ (E c × E u) (E s × E c × E u) (E s) π_s).continuous.comp_continuousOn hFcu_cont
  -- At x₀: F_cs x₀ (a, b) = (a, b, 0) and F_cu x₀ (b, d) = (0, b, d)
  have hFcs_x₀ : ∀ p : E s × E c, F_cs x₀ p = (p.1, p.2, 0) := by
    intro ⟨a, b⟩
    have hLval : L (a, b, 0) =
        (∑ i : Fin s, a i • vS0 i) + (∑ j : Fin c, b j • vC0 j) := by
      rw [hL_eq]
      change (∑ i, a i • vS0 i) + (∑ j, b j • vC0 j) + (∑ k, (0 : E u) k • vU0 k) = _
      simp only [PiLp.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
    have htriv0 : ∀ w : TangentSpace 𝓘(ℝ, E n) x₀, (triv ⟨x₀, w⟩).2 = (w : E n) := by
      intro w
      change tangentCoordChange 𝓘(ℝ, E n) x₀ x₀ x₀ w = w
      exact tangentCoordChange_self (mem_extChartAt_source x₀)
    have hsum : F_cs x₀ (a, b) =
        (∑ i : Fin s, a i • L.symm (vS0 i)) + (∑ j : Fin c, b j • L.symm (vC0 j)) := by
      dsimp only [F_cs]
      rw [add_apply, clm_sum_smulRight_apply, clm_sum_smulRight_apply]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        change a i • wS i x₀ = a i • L.symm (vS0 i)
        dsimp only [wS, vS0]; rw [htriv0]
      · refine Finset.sum_congr rfl fun j _ => ?_
        change b j • wC j x₀ = b j • L.symm (vC0 j)
        dsimp only [wC, vC0]; rw [htriv0]
    rw [hsum]
    have hmap : L.symm ((∑ i : Fin s, a i • vS0 i) + (∑ j : Fin c, b j • vC0 j)) =
        (∑ i : Fin s, a i • L.symm (vS0 i)) + (∑ j : Fin c, b j • L.symm (vC0 j)) := by
      rw [map_add, map_sum, map_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ => map_smul L.symm _ _
    rw [← hmap, ← hLval, L.symm_apply_apply]
  have hFcu_x₀ : ∀ p : E c × E u, F_cu x₀ p = (0, p.1, p.2) := by
    intro ⟨b, d⟩
    have hLval : L (0, b, d) =
        (∑ j : Fin c, b j • vC0 j) + (∑ k : Fin u, d k • vU0 k) := by
      rw [hL_eq]
      change (∑ i, (0 : E s) i • vS0 i) + (∑ j, b j • vC0 j) + (∑ k, d k • vU0 k) = _
      simp only [PiLp.zero_apply, zero_smul, Finset.sum_const_zero, zero_add]
    have htriv0 : ∀ w : TangentSpace 𝓘(ℝ, E n) x₀, (triv ⟨x₀, w⟩).2 = (w : E n) := by
      intro w
      change tangentCoordChange 𝓘(ℝ, E n) x₀ x₀ x₀ w = w
      exact tangentCoordChange_self (mem_extChartAt_source x₀)
    have hsum : F_cu x₀ (b, d) =
        (∑ j : Fin c, b j • L.symm (vC0 j)) + (∑ k : Fin u, d k • L.symm (vU0 k)) := by
      dsimp only [F_cu]
      rw [add_apply, clm_sum_smulRight_apply, clm_sum_smulRight_apply]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        change b j • wC j x₀ = b j • L.symm (vC0 j)
        dsimp only [wC, vC0]; rw [htriv0]
      · refine Finset.sum_congr rfl fun k _ => ?_
        change d k • wU k x₀ = d k • L.symm (vU0 k)
        dsimp only [wU, vU0]; rw [htriv0]
    rw [hsum]
    have hmap : L.symm ((∑ j : Fin c, b j • vC0 j) + (∑ k : Fin u, d k • vU0 k)) =
        (∑ j : Fin c, b j • L.symm (vC0 j)) + (∑ k : Fin u, d k • L.symm (vU0 k)) := by
      rw [map_add, map_sum, map_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ => map_smul L.symm _ _
    rw [← hmap, ← hLval, L.symm_apply_apply]
  have hMcs_x₀ : M_cs x₀ = 1 := by
    apply ContinuousLinearMap.ext; intro p; simp [M_cs, π_sc, hFcs_x₀]
  have hNcs_x₀ : N_cs x₀ = 0 := by
    apply ContinuousLinearMap.ext; intro p; simp [N_cs, π_u, hFcs_x₀]
  have hMcu_x₀ : M_cu x₀ = 1 := by
    apply ContinuousLinearMap.ext; intro p; simp [M_cu, π_cu, hFcu_x₀]
  have hNcu_x₀ : N_cu x₀ = 0 := by
    apply ContinuousLinearMap.ext; intro p; simp [N_cu, π_s, hFcu_x₀]
  -- Open neighborhood V₁ ⊆ U₀ where ‖M_cs - 1‖ < 1/2, ‖N_cs‖ < 1/8, ‖M_cu - 1‖ < 1/2, ‖N_cu‖ < 1/8
  have hopen_Mcs : IsOpen (U₀ ∩ { y | ‖M_cs y - 1‖ < 1 / 2 }) :=
    (continuous_norm.comp_continuousOn (hMcs_cont.sub continuousOn_const)).isOpen_inter_preimage
      hU₀o (isOpen_Iio (a := (1 / 2 : ℝ)))
  have hopen_Ncs : IsOpen (U₀ ∩ { y | ‖N_cs y‖ < 1 / 8 }) :=
    (continuous_norm.comp_continuousOn hNcs_cont).isOpen_inter_preimage
      hU₀o (isOpen_Iio (a := (1 / 8 : ℝ)))
  have hopen_Mcu : IsOpen (U₀ ∩ { y | ‖M_cu y - 1‖ < 1 / 2 }) :=
    (continuous_norm.comp_continuousOn (hMcu_cont.sub continuousOn_const)).isOpen_inter_preimage
      hU₀o (isOpen_Iio (a := (1 / 2 : ℝ)))
  have hopen_Ncu : IsOpen (U₀ ∩ { y | ‖N_cu y‖ < 1 / 8 }) :=
    (continuous_norm.comp_continuousOn hNcu_cont).isOpen_inter_preimage
      hU₀o (isOpen_Iio (a := (1 / 8 : ℝ)))
  let V₁ : Set M := (U₀ ∩ { y | ‖M_cs y - 1‖ < 1 / 2 }) ∩ (U₀ ∩ { y | ‖N_cs y‖ < 1 / 8 }) ∩
    (U₀ ∩ { y | ‖M_cu y - 1‖ < 1 / 2 }) ∩ (U₀ ∩ { y | ‖N_cu y‖ < 1 / 8 })
  have hV₁o : IsOpen V₁ := ((hopen_Mcs.inter hopen_Ncs).inter hopen_Mcu).inter hopen_Ncu
  have hx₀V₁ : x₀ ∈ V₁ := by
    refine ⟨⟨⟨⟨hx₀U₀, ?_⟩, ⟨hx₀U₀, ?_⟩⟩, ⟨hx₀U₀, ?_⟩⟩, ⟨hx₀U₀, ?_⟩⟩
    · change ‖M_cs x₀ - 1‖ < 1 / 2; rw [hMcs_x₀, sub_self, norm_zero]; norm_num
    · change ‖N_cs x₀‖ < 1 / 8; rw [hNcs_x₀, norm_zero]; norm_num
    · change ‖M_cu x₀ - 1‖ < 1 / 2; rw [hMcu_x₀, sub_self, norm_zero]; norm_num
    · change ‖N_cu x₀‖ < 1 / 8; rw [hNcu_x₀, norm_zero]; norm_num
  have hV₁U₀ : V₁ ⊆ U₀ := fun y hy => hy.1.1.1.1
  -- Construct inverse maps S_cs, S_cu on V₁ and slope operators A_cs, A_cu
  classical
  have hS_cs_ex : ∀ y, y ∈ V₁ → ∃ S : (E s × E c) →L[ℝ] (E s × E c),
      S.comp (M_cs y) = ContinuousLinearMap.id ℝ (E s × E c) ∧
      (M_cs y).comp S = ContinuousLinearMap.id ℝ (E s × E c) ∧ ‖S‖ ≤ 2 :=
    fun y hy => inv_of_norm_sub_one_le_half (M_cs y) hy.1.1.1.2.le
  have hS_cu_ex : ∀ y, y ∈ V₁ → ∃ S : (E c × E u) →L[ℝ] (E c × E u),
      S.comp (M_cu y) = ContinuousLinearMap.id ℝ (E c × E u) ∧
      (M_cu y).comp S = ContinuousLinearMap.id ℝ (E c × E u) ∧ ‖S‖ ≤ 2 :=
    fun y hy => inv_of_norm_sub_one_le_half (M_cu y) hy.1.2.2.le
  let S_cs : M → ((E s × E c) →L[ℝ] (E s × E c)) := fun y =>
    if hy : y ∈ V₁ then Classical.choose (hS_cs_ex y hy) else 0
  let S_cu : M → ((E c × E u) →L[ℝ] (E c × E u)) := fun y =>
    if hy : y ∈ V₁ then Classical.choose (hS_cu_ex y hy) else 0
  let A_cs : M → (E s × E c →L[ℝ] E u) := fun y => (N_cs y).comp (S_cs y)
  let A_cu : M → (E c × E u →L[ℝ] E s) := fun y => (N_cu y).comp (S_cu y)
  have hnorm_A_cs : ∀ y ∈ V₁, ‖A_cs y‖ ≤ 1 / 4 := by
    intro y hy
    have hsp := Classical.choose_spec (hS_cs_ex y hy)
    have hS : ‖S_cs y‖ ≤ 2 := by simpa [S_cs, dif_pos hy] using hsp.2.2
    have hN : ‖N_cs y‖ ≤ 1 / 8 := hy.1.1.2.2.le
    calc ‖A_cs y‖ ≤ ‖N_cs y‖ * ‖S_cs y‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (1 / 8) * 2 := mul_le_mul hN hS (norm_nonneg _) (by norm_num)
      _ = 1 / 4 := by norm_num
  have hnorm_A_cu : ∀ y ∈ V₁, ‖A_cu y‖ ≤ 1 / 4 := by
    intro y hy
    have hsp := Classical.choose_spec (hS_cu_ex y hy)
    have hS : ‖S_cu y‖ ≤ 2 := by simpa [S_cu, dif_pos hy] using hsp.2.2
    have hN : ‖N_cu y‖ ≤ 1 / 8 := hy.2.2.le
    calc ‖A_cu y‖ ≤ ‖N_cu y‖ * ‖S_cu y‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (1 / 8) * 2 := mul_le_mul hN hS (norm_nonneg _) (by norm_num)
      _ = 1 / 4 := by norm_num
  -- Pushforward isomorphism at y ∈ V₁
  have hmem_cs_iff : ∀ y ∈ V₁, ∀ w : TangentSpace 𝓘(ℝ, E n) y,
      let w' := L.symm (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) (chartAt (E n) x₀) y w)
      w ∈ S y ⊔ C y ↔ w'.2.2 = A_cs y (w'.1, w'.2.1) := by
    intro y hy w
    have hyU₀ : y ∈ U₀ := hV₁U₀ hy
    have hychart : y ∈ (chartAt (E n) x₀).source := hyU₀.2
    have hMinvL : (S_cs y).comp (M_cs y) = ContinuousLinearMap.id ℝ (E s × E c) := by
      simpa [S_cs, dif_pos hy] using (Classical.choose_spec (hS_cs_ex y hy)).1
    let Φ : TangentSpace 𝓘(ℝ, E n) y →ₗ[ℝ] E s × E c × E u :=
      (L.symm.toContinuousLinearMap.comp
        (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) (chartAt (E n) x₀) y)).toLinearMap
    have hΦ_inj : Function.Injective Φ :=
      L.symm.injective.comp (mfderiv_chartAt_injective hychart)
    let G : Submodule ℝ (E s × E c × E u) :=
      { carrier := { v | v.2.2 = A_cs y (v.1, v.2.1) }
        add_mem' := fun {a b} ha hb => by
          change a.2.2 + b.2.2 = A_cs y (a.1 + b.1, a.2.1 + b.2.1)
          rw [ha, hb, ← map_add]; rfl
        zero_mem' := by change (0 : E u) = A_cs y (0 : E s × E c); rw [map_zero]
        smul_mem' := fun r {a} ha => by
          change r • a.2.2 = A_cs y (r • a.1, r • a.2.1)
          rw [ha, ← map_smul]; rfl }
    have hmap_le : (S y ⊔ C y).map Φ ≤ G := by
      rintro _ ⟨v, hv, rfl⟩
      rcases Submodule.mem_sup.mp hv with ⟨vs, hvs, vc, hvc, rfl⟩
      rw [← (hvSf y hyU₀.1.1.1).2, Finsupp.mem_span_range_iff_exists_finsupp] at hvs
      rw [← (hvCf y hyU₀.1.1.2).2, Finsupp.mem_span_range_iff_exists_finsupp] at hvc
      rcases hvs with ⟨cs_coef, rfl⟩
      rcases hvc with ⟨cc_coef, rfl⟩
      let a : E s := WithLp.toLp 2 (fun i => cs_coef i)
      let b : E c := WithLp.toLp 2 (fun j => cc_coef j)
      have hΦeq : Φ ((cs_coef.sum fun i r => r • vS i y) + (cc_coef.sum fun j r => r • vC j y)) =
          F_cs y (a, b) := by
        rw [cs_coef.sum_fintype (fun i r => r • vS i y) (fun i => zero_smul ℝ (vS i y)),
          cc_coef.sum_fintype (fun j r => r • vC j y) (fun j => zero_smul ℝ (vC j y)),
          map_add, map_sum, map_sum]
        dsimp only [F_cs]
        rw [add_apply, clm_sum_smulRight_apply, clm_sum_smulRight_apply]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul]
          change cs_coef i • Φ (vS i y) = cs_coef i • wS i y
          exact congrArg (fun z : E s × E c × E u => cs_coef i • z)
            (congrArg L.symm (htriv_eq y hychart (vS i y)).symm)
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul]
          change cc_coef j • Φ (vC j y) = cc_coef j • wC j y
          exact congrArg (fun z : E s × E c × E u => cc_coef j • z)
            (congrArg L.symm (htriv_eq y hychart (vC j y)).symm)
      change (Φ _).2.2 = A_cs y ((Φ _).1, (Φ _).2.1)
      rw [hΦeq]
      have h1 : ((F_cs y (a, b)).1, (F_cs y (a, b)).2.1) = M_cs y (a, b) := rfl
      have h2 : (F_cs y (a, b)).2.2 = N_cs y (a, b) := rfl
      rw [h1, h2]
      change N_cs y (a, b) = N_cs y (S_cs y (M_cs y (a, b)))
      have h3 : S_cs y (M_cs y (a, b)) = (a, b) :=
        congrArg (fun T : E s × E c →L[ℝ] E s × E c => T (a, b)) hMinvL
      rw [h3]
    have hfin_G : Module.finrank ℝ G = s + c := by
      let eG : (E s × E c) ≃ₗ[ℝ] G :=
        { toFun := fun p => ⟨(p.1, p.2, A_cs y p), rfl⟩
          map_add' := fun _ _ => by ext <;> simp [map_add]
          map_smul' := fun _ _ => by ext <;> simp [map_smul]
          invFun := fun v => (v.1.1, v.1.2.1)
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨⟨_, _, _⟩, hv⟩ => Subtype.ext (Prod.ext rfl (Prod.ext rfl hv.symm)) }
      rw [← eG.finrank_eq, Module.finrank_prod]
      simp [E]
    have hfin_map : Module.finrank ℝ ((S y ⊔ C y).map Φ) = s + c := by
      have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E n) y) := inferInstanceAs (FiniteDimensional ℝ (E n))
      rw [← (Submodule.equivMapOfInjective Φ hΦ_inj (S y ⊔ C y)).finrank_eq,
        finrank_sup_disjoint_aux (S y) (C y) (hsplit y).1,
        finrank_invariantBundle_aux hS y, finrank_invariantBundle_aux hC y]
    have heq_sub : (S y ⊔ C y).map Φ = G :=
      Submodule.eq_of_le_of_finrank_eq hmap_le (hfin_map.trans hfin_G.symm)
    change w ∈ S y ⊔ C y ↔ Φ w ∈ G
    rw [← heq_sub]
    exact ⟨fun hw => ⟨w, hw, rfl⟩, fun ⟨u, hu, huw⟩ => (hΦ_inj huw) ▸ hu⟩
  have hmem_cu_iff : ∀ y ∈ V₁, ∀ w : TangentSpace 𝓘(ℝ, E n) y,
      let w' := L.symm (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) (chartAt (E n) x₀) y w)
      w ∈ C y ⊔ U y ↔ w'.1 = A_cu y (w'.2.1, w'.2.2) := by
    intro y hy w
    have hyU₀ : y ∈ U₀ := hV₁U₀ hy
    have hychart : y ∈ (chartAt (E n) x₀).source := hyU₀.2
    have hMinvL : (S_cu y).comp (M_cu y) = ContinuousLinearMap.id ℝ (E c × E u) := by
      simpa [S_cu, dif_pos hy] using (Classical.choose_spec (hS_cu_ex y hy)).1
    let Φ : TangentSpace 𝓘(ℝ, E n) y →ₗ[ℝ] E s × E c × E u :=
      (L.symm.toContinuousLinearMap.comp
        (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) (chartAt (E n) x₀) y)).toLinearMap
    have hΦ_inj : Function.Injective Φ :=
      L.symm.injective.comp (mfderiv_chartAt_injective hychart)
    let G : Submodule ℝ (E s × E c × E u) :=
      { carrier := { v | v.1 = A_cu y (v.2.1, v.2.2) }
        add_mem' := fun {a b} ha hb => by
          change a.1 + b.1 = A_cu y (a.2.1 + b.2.1, a.2.2 + b.2.2)
          rw [ha, hb, ← map_add]; rfl
        zero_mem' := by change (0 : E s) = A_cu y (0 : E c × E u); rw [map_zero]
        smul_mem' := fun r {a} ha => by
          change r • a.1 = A_cu y (r • a.2.1, r • a.2.2)
          rw [ha, ← map_smul]; rfl }
    have hmap_le : (C y ⊔ U y).map Φ ≤ G := by
      rintro _ ⟨v, hv, rfl⟩
      rcases Submodule.mem_sup.mp hv with ⟨vc, hvc, vu, hvu, rfl⟩
      rw [← (hvCf y hyU₀.1.1.2).2, Finsupp.mem_span_range_iff_exists_finsupp] at hvc
      rw [← (hvUf y hyU₀.1.2).2, Finsupp.mem_span_range_iff_exists_finsupp] at hvu
      rcases hvc with ⟨cc_coef, rfl⟩
      rcases hvu with ⟨cu_coef, rfl⟩
      let b : E c := WithLp.toLp 2 (fun j => cc_coef j)
      let d : E u := WithLp.toLp 2 (fun k => cu_coef k)
      have hΦeq : Φ ((cc_coef.sum fun j r => r • vC j y) + (cu_coef.sum fun k r => r • vU k y)) =
          F_cu y (b, d) := by
        rw [cc_coef.sum_fintype (fun j r => r • vC j y) (fun j => zero_smul ℝ (vC j y)),
          cu_coef.sum_fintype (fun k r => r • vU k y) (fun k => zero_smul ℝ (vU k y)),
          map_add, map_sum, map_sum]
        dsimp only [F_cu]
        rw [add_apply, clm_sum_smulRight_apply, clm_sum_smulRight_apply]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul]
          change cc_coef j • Φ (vC j y) = cc_coef j • wC j y
          exact congrArg (fun z : E s × E c × E u => cc_coef j • z)
            (congrArg L.symm (htriv_eq y hychart (vC j y)).symm)
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_smul]
          change cu_coef k • Φ (vU k y) = cu_coef k • wU k y
          exact congrArg (fun z : E s × E c × E u => cu_coef k • z)
            (congrArg L.symm (htriv_eq y hychart (vU k y)).symm)
      change (Φ _).1 = A_cu y ((Φ _).2.1, (Φ _).2.2)
      rw [hΦeq]
      have h1 : ((F_cu y (b, d)).2.1, (F_cu y (b, d)).2.2) = M_cu y (b, d) := rfl
      have h2 : (F_cu y (b, d)).1 = N_cu y (b, d) := rfl
      rw [h1, h2]
      change N_cu y (b, d) = N_cu y (S_cu y (M_cu y (b, d)))
      have h3 : S_cu y (M_cu y (b, d)) = (b, d) :=
        congrArg (fun T : E c × E u →L[ℝ] E c × E u => T (b, d)) hMinvL
      rw [h3]
    have hfin_G : Module.finrank ℝ G = c + u := by
      let eG : (E c × E u) ≃ₗ[ℝ] G :=
        { toFun := fun p => ⟨(A_cu y p, p.1, p.2), rfl⟩
          map_add' := fun _ _ => by ext <;> simp [map_add]
          map_smul' := fun _ _ => by ext <;> simp [map_smul]
          invFun := fun v => (v.1.2.1, v.1.2.2)
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨⟨_, _, _⟩, hv⟩ => Subtype.ext (Prod.ext hv.symm (Prod.ext rfl rfl)) }
      rw [← eG.finrank_eq, Module.finrank_prod]
      simp [E]
    have hfin_map : Module.finrank ℝ ((C y ⊔ U y).map Φ) = c + u := by
      have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E n) y) := inferInstanceAs (FiniteDimensional ℝ (E n))
      rw [← (Submodule.equivMapOfInjective Φ hΦ_inj (C y ⊔ U y)).finrank_eq,
        finrank_sup_disjoint_aux (C y) (U y) (disjoint_CU_aux (hsplit y)),
        finrank_invariantBundle_aux hC y, finrank_invariantBundle_aux hU y]
    have heq_sub : (C y ⊔ U y).map Φ = G :=
      Submodule.eq_of_le_of_finrank_eq hmap_le (hfin_map.trans hfin_G.symm)
    change w ∈ C y ⊔ U y ↔ Φ w ∈ G
    rw [← heq_sub]
    exact ⟨fun hw => ⟨w, hw, rfl⟩, fun ⟨u, hu, huw⟩ => (hΦ_inj huw) ▸ hu⟩
  refine ⟨⟨L, φ, V₁, A_cs, A_cu, ?_, ?_, ?_, ?_, hV₁o, hx₀V₁, fun y hy => (hV₁U₀ hy).2,
    hnorm_A_cs, hnorm_A_cu, hmem_cs_iff, hmem_cu_iff⟩⟩
  · intro y
    simp [φ, shiftHomeo, sub_eq_add_neg]
  · intro p
    simp [φ, shiftHomeo]
    congr 1
    rw [Homeomorph.symm_apply_eq]
    change L p = L p + chartAt (E n) x₀ x₀ + -chartAt (E n) x₀ x₀
    abel
  · simp [φ]
  · simp [φ, shiftHomeo]; rfl

/-! ### Section 5: Unified `C^1` graph extraction for transverse foliation plaques -/

private lemma foliation_graph_sz_cont {l : ℕ} {W₁ : Type*}
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [FiniteDimensional ℝ W₁]
    {z₀ : E l} {δ₁ δ_z R : ℝ} (hδle : δ_z ≤ δ₁)
    {F_rep : E l → W₁ → W₁}
    (hF_joint_cont : ContinuousOn (fun q : E l × W₁ => F_rep q.1 q.2)
      (ball z₀ δ₁ ×ˢ closedBall 0 R))
    (hclose : ∀ z ∈ ball z₀ δ_z, ∀ y ∈ closedBall (0 : W₁) R, ‖F_rep z y - y‖ < R / 8)
    (Sfun : E l × W₁ → W₁)
    (hS_right : ∀ z ∈ ball z₀ δ_z, ∀ y ∈ ball (0 : W₁) (R / 2),
      Sfun (z, y) ∈ ball (0 : W₁) R ∧ F_rep z (Sfun (z, y)) = y)
    (hS_left : ∀ z ∈ ball z₀ δ_z, ∀ x ∈ ball (0 : W₁) R,
      F_rep z x ∈ ball (0 : W₁) (R / 4) → Sfun (z, F_rep z x) = x) :
    ContinuousOn Sfun (ball z₀ δ_z ×ˢ ball 0 (R / 4)) := by
  rw [Metric.continuousOn_iff]
  rintro ⟨z, y⟩ ⟨hz, hy⟩ ε hε
  by_contra hnot
  push Not at hnot
  have hseq : ∀ m : ℕ, ∃ q ∈ ball z₀ δ_z ×ˢ ball (0 : W₁) (R / 4),
      dist q (z, y) < 1 / ((m : ℝ) + 1) ∧ ε ≤ dist (Sfun q) (Sfun (z, y)) := fun m =>
    hnot (1 / ((m : ℝ) + 1)) (by positivity)
  choose qm hqm_in hqm_dist hqm_far using hseq
  have hqm_tend : Filter.Tendsto qm Filter.atTop (𝓝 (z, y)) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
    refine ⟨N, fun m hm => lt_trans (hqm_dist m) ?_⟩
    have hm1 : 1 / η < (m : ℝ) + 1 := lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hm)
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hη] at hm1
    linarith
  have hRpos : 0 < R := by
    have : ‖y‖ < R / 4 := by simpa [mem_ball_zero_iff] using hy
    linarith [norm_nonneg y]
  have hqm_K : ∀ m, Sfun (qm m) ∈ closedBall (0 : W₁) (5 * R / 8) := fun m => by
    have hzm := (hqm_in m).1
    have hym : (qm m).2 ∈ ball (0 : W₁) (R / 2) :=
      Metric.ball_subset_ball (by linarith) (hqm_in m).2
    have hsp := hS_right (qm m).1 hzm (qm m).2 hym
    have hcl := hclose (qm m).1 hzm _ (ball_subset_closedBall hsp.1)
    rw [hsp.2] at hcl
    have hym' : ‖(qm m).2‖ < R / 2 := by simpa [mem_ball_zero_iff] using hym
    have htri : ‖Sfun (qm m)‖ ≤ ‖(qm m).2‖ + ‖(qm m).2 - Sfun (qm m)‖ := by
      have : Sfun (qm m) = (qm m).2 - ((qm m).2 - Sfun (qm m)) := by abel
      calc ‖Sfun (qm m)‖ = ‖(qm m).2 - ((qm m).2 - Sfun (qm m))‖ := by rw [← this]
        _ ≤ ‖(qm m).2‖ + ‖(qm m).2 - Sfun (qm m)‖ := norm_sub_le _ _
    rw [mem_closedBall_zero_iff]
    linarith
  obtain ⟨ustar, hustarK, φsub, hφmono, hφtend⟩ :=
    (isCompact_closedBall (0 : W₁) (5 * R / 8)).tendsto_subseq hqm_K
  have hustarR : ustar ∈ ball (0 : W₁) R := by
    rw [mem_closedBall_zero_iff] at hustarK
    rw [mem_ball_zero_iff]; linarith
  have hz1 : z ∈ ball z₀ δ₁ := Metric.ball_subset_ball hδle hz
  have hpair_tend : Filter.Tendsto (fun m => ((qm (φsub m)).1, Sfun (qm (φsub m))))
      Filter.atTop (𝓝 (z, ustar)) :=
    (continuous_fst.tendsto _ |>.comp (hqm_tend.comp hφmono.tendsto_atTop)).prodMk_nhds hφtend
  have hF_tend : Filter.Tendsto (fun m => F_rep (qm (φsub m)).1 (Sfun (qm (φsub m))))
      Filter.atTop (𝓝 (F_rep z ustar)) :=
    (hF_joint_cont (z, ustar) ⟨hz1, ball_subset_closedBall hustarR⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpair_tend
        (Filter.Eventually.of_forall fun m =>
          ⟨Metric.ball_subset_ball hδle (hqm_in (φsub m)).1,
            Metric.closedBall_subset_closedBall (by linarith) (hqm_K (φsub m))⟩))
  have hF_eq : (fun m => F_rep (qm (φsub m)).1 (Sfun (qm (φsub m)))) =
      fun m => (qm (φsub m)).2 := by
    funext m
    have hzm := (hqm_in (φsub m)).1
    have hym : (qm (φsub m)).2 ∈ ball (0 : W₁) (R / 2) :=
      Metric.ball_subset_ball (by linarith) (hqm_in (φsub m)).2
    exact (hS_right _ hzm _ hym).2
  rw [hF_eq] at hF_tend
  have hy_tend : Filter.Tendsto (fun m => (qm (φsub m)).2) Filter.atTop (𝓝 y) :=
    (continuous_snd.tendsto _).comp (hqm_tend.comp hφmono.tendsto_atTop)
  have hFustar : F_rep z ustar = y := tendsto_nhds_unique hF_tend hy_tend
  have hustar_eq : ustar = Sfun (z, y) := by
    have h := hS_left z hz ustar hustarR (hFustar.symm ▸ hy)
    rw [hFustar] at h
    exact h.symm
  rw [hustar_eq] at hφtend
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp hφtend ε hε
  exact not_lt_of_ge (hqm_far (φsub m)) (hm m le_rfl)

set_option maxHeartbeats 1200000 in
private lemma foliation_graph_exists {n k l : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    {W₁ W₂ : Type*} [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [FiniteDimensional ℝ W₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [FiniteDimensional ℝ W₂]
    (hdimW₁ : Module.finrank ℝ W₁ = k)
    (φ : OpenPartialHomeomorph M (W₁ × W₂)) (V₁ : Set M)
    (A : M → (W₁ →L[ℝ] W₂))
    {x₀ : M} (hx₀V₁ : x₀ ∈ V₁) (hV₁o : IsOpen V₁) (hV₁sub : V₁ ⊆ φ.source)
    (hφx₀ : φ x₀ = (0, 0))
    (hAnorm : ∀ y ∈ V₁, ‖A y‖ ≤ 1 / 4)
    (b : OpenPartialHomeomorph (E k × E l) M)
    (hb_src : b.source = univ) (hx₀b : x₀ ∈ b.target)
    (hplaque : ∀ z : E l, ∀ v : E k, b (v, z) ∈ V₁ →
      ContDiffAt ℝ 1 (fun u => φ (b (u, z))) v ∧
      Function.Injective (fderiv ℝ (fun u => (φ (b (u, z))).1) v) ∧
      ∀ w : E k, (fderiv ℝ (fun u => φ (b (u, z))) v w).2 =
        A (b (v, z)) (fderiv ℝ (fun u => (φ (b (u, z))).1) v w)) :
    let z₀ := (b.symm x₀).2
    ∃ (r δ_z : ℝ) (W_in : Set M) (g : E l → W₁ → W₂),
      0 < r ∧ 0 < δ_z ∧ IsOpen W_in ∧ x₀ ∈ W_in ∧ W_in ⊆ V₁ ∩ b.target ∧
      g z₀ 0 = 0 ∧
      ContinuousOn (fun p : E l × W₁ => g p.1 p.2) (ball z₀ δ_z ×ˢ ball 0 r) ∧
      (∀ z ∈ ball z₀ δ_z,
        ContDiffOn ℝ 1 (g z) (ball 0 r) ∧
        (∀ y ∈ ball (0 : W₁) r,
          (y, g z y) ∈ φ.target ∧ φ.symm (y, g z y) ∈ V₁ ∩ b.target ∧
          (b.symm (φ.symm (y, g z y))).2 = z ∧
          fderiv ℝ (g z) y = A (φ.symm (y, g z y))) ∧
        (∀ y₁ ∈ ball (0 : W₁) r, ∀ y₂ ∈ ball (0 : W₁) r,
          ‖g z y₁ - g z y₂‖ ≤ (1 / 4) * ‖y₁ - y₂‖)) ∧
      (∀ x ∈ W_in, (φ x).1 ∈ ball (0 : W₁) r → (b.symm x).2 ∈ ball z₀ δ_z →
        (φ x).2 = g (b.symm x).2 (φ x).1) := by
  classical
  dsimp only
  let v₀ : E k := (b.symm x₀).1
  let z₀ : E l := (b.symm x₀).2
  have hbv₀z₀ : b (v₀, z₀) = x₀ := b.right_inv hx₀b
  have h0_spec := hplaque z₀ v₀ (hbv₀z₀.symm ▸ hx₀V₁)
  let L₀ : E k →L[ℝ] W₁ := fderiv ℝ (fun u => (φ (b (u, z₀))).1) v₀
  have hL₀_inj : Function.Injective L₀ := h0_spec.2.1
  have hfin_k : Module.finrank ℝ (E k) = Module.finrank ℝ W₁ := by
    rw [hdimW₁]; simp [E]
  have hL₀_surj : Function.Surjective L₀ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L₀.toLinearMap) hfin_k).mp hL₀_inj
  have he₀_ex : ∃ e : E k ≃L[ℝ] W₁, ∀ v, e v = L₀ v :=
    ⟨(LinearEquiv.ofBijective L₀.toLinearMap ⟨hL₀_inj, hL₀_surj⟩).toContinuousLinearEquiv, fun _ => rfl⟩
  obtain ⟨e₀, he₀_eq⟩ := he₀_ex
  let p_rep : E l → W₁ → M := fun z y => b (v₀ + e₀.symm y, z)
  let F_rep : E l → W₁ → W₁ := fun z y => (φ (p_rep z y)).1
  have hp_rep_0 : p_rep z₀ 0 = x₀ := by simp [p_rep, hbv₀z₀]
  have hF_rep_0 : F_rep z₀ 0 = 0 := by simp [F_rep, hp_rep_0, hφx₀]
  -- Derivative of F_rep z₀ at 0 is id
  have hF_rep_deriv0 : HasFDerivAt (F_rep z₀) (ContinuousLinearMap.id ℝ W₁) 0 := by
    have h1 : HasFDerivAt (fun u : E k => (φ (b (u, z₀))).1) L₀ v₀ :=
      (contDiff_fst.contDiffAt.comp v₀ h0_spec.1).differentiableAt one_ne_zero |>.hasFDerivAt
    have h2 : HasFDerivAt (fun y : W₁ => v₀ + e₀.symm y) (e₀.symm : W₁ →L[ℝ] E k) 0 :=
      ((hasFDerivAt_const v₀ 0).add e₀.symm.hasFDerivAt).congr_fderiv (by simp)
    have hv0eq : v₀ + e₀.symm 0 = v₀ := by simp
    have h1' : HasFDerivAt (fun u : E k => (φ (b (u, z₀))).1) L₀ (v₀ + e₀.symm 0) :=
      hv0eq.symm ▸ h1
    have hcomp := h1'.comp (0 : W₁) h2
    have hLcomp : L₀.comp (e₀.symm : W₁ →L[ℝ] E k) = ContinuousLinearMap.id ℝ W₁ := by
      ext y
      change L₀ (e₀.symm y) = y
      rw [← he₀_eq, e₀.apply_symm_apply]
    exact hcomp.congr_fderiv hLcomp
  have hb_cont : Continuous b := continuousOn_univ.mp (hb_src ▸ b.continuousOn)
  -- Choose R > 0 such that p_rep z₀ (closedBall 0 R) ⊆ V₁ and ‖F_rep z₀ y - y‖ < R / 16 on closedBall 0 R
  have hsmall_R : ∃ R > 0, (∀ y ∈ closedBall (0 : W₁) R, p_rep z₀ y ∈ V₁) ∧
      ∀ y ∈ closedBall (0 : W₁) R, ‖F_rep z₀ y - y‖ < R / 16 := by
    have hp_cont0 : ContinuousAt (p_rep z₀) 0 :=
      (hb_cont.comp ((continuous_const.add e₀.symm.continuous).prodMk continuous_const)).continuousAt
    obtain ⟨R₁, hR₁, hR₁sub⟩ := Metric.mem_nhds_iff.mp
      (hp_cont0.preimage_mem_nhds (hV₁o.mem_nhds (hp_rep_0.symm ▸ hx₀V₁)))
    have ho := hF_rep_deriv0.isLittleO
    have hev := (Asymptotics.isLittleO_iff.mp ho) (show (0 : ℝ) < 1 / 32 by norm_num)
    obtain ⟨R₂, hR₂, hR₂sub⟩ := Metric.mem_nhds_iff.mp hev
    let R := min (R₁ / 2) (R₂ / 2)
    have hR : 0 < R := lt_min (by linarith) (by linarith)
    refine ⟨R, hR, fun y hy => ?_, fun y hy => ?_⟩
    · apply hR₁sub
      rw [mem_closedBall_zero_iff] at hy
      rw [mem_ball_zero_iff]
      exact lt_of_le_of_lt hy (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    · rw [mem_closedBall_zero_iff] at hy
      have hy2 : y ∈ ball (0 : W₁) R₂ := by
        rw [mem_ball_zero_iff]
        exact lt_of_le_of_lt hy (lt_of_le_of_lt (min_le_right _ _) (by linarith))
      have hbd := hR₂sub hy2
      simp only [hF_rep_0, sub_zero, ContinuousLinearMap.id_apply] at hbd
      calc ‖F_rep z₀ y - y‖ ≤ 1 / 32 * ‖y‖ := hbd
        _ ≤ 1 / 32 * R := mul_le_mul_of_nonneg_left hy (by norm_num)
        _ < R / 16 := by linarith
  obtain ⟨R, hR, hR_V₁, hR_close⟩ := hsmall_R
  -- By compactness of closedBall 0 R, pick δ_z > 0 so p_rep z y ∈ V₁ and ‖F_rep z y - y‖ < R / 8
  -- for all z ∈ ball z₀ δ_z and y ∈ closedBall 0 R
  have hp_joint_cont : Continuous (fun q : E l × W₁ => p_rep q.1 q.2) :=
    hb_cont.comp ((continuous_const.add (e₀.symm.continuous.comp continuous_snd)).prodMk continuous_fst)
  have hopen_V₁ : IsOpen { q : E l × W₁ | p_rep q.1 q.2 ∈ V₁ } :=
    hV₁o.preimage hp_joint_cont
  have hsub_V₁ : {z₀} ×ˢ closedBall (0 : W₁) R ⊆ { q : E l × W₁ | p_rep q.1 q.2 ∈ V₁ } := by
    rintro ⟨z', y⟩ ⟨hz', hy⟩
    change z' ∈ ({z₀} : Set (E l)) at hz'
    rw [mem_singleton_iff] at hz'; subst hz'
    exact hR_V₁ y hy
  obtain ⟨U₁, _, hU₁o, _, hz₀U₁, hKU₁, hU₁V₁⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall 0 R) hopen_V₁ hsub_V₁
  obtain ⟨δ₁, hδ₁, hδ₁sub⟩ := Metric.mem_nhds_iff.mp (hU₁o.mem_nhds (hz₀U₁ (mem_singleton z₀)))
  -- Joint continuity of F_rep on ball z₀ δ₁ ×ˢ closedBall 0 R
  have hF_joint_cont : ContinuousOn (fun q : E l × W₁ => F_rep q.1 q.2)
      (ball z₀ δ₁ ×ˢ closedBall 0 R) := by
    refine continuous_fst.comp_continuousOn (φ.continuousOn.comp hp_joint_cont.continuousOn ?_)
    rintro ⟨z, y⟩ ⟨hz, hy⟩
    exact hV₁sub (hU₁V₁ (mk_mem_prod (hδ₁sub hz) (hKU₁ hy)))
  have hopen_close : IsOpen ((ball z₀ δ₁ ×ˢ univ) ∩
      { q : E l × W₁ | p_rep q.1 q.2 ∈ V₁ ∧ ‖F_rep q.1 q.2 - q.2‖ < R / 8 }) := by
    have hdom : IsOpen (ball z₀ δ₁ ×ˢ (univ : Set W₁) ∩ { q : E l × W₁ | p_rep q.1 q.2 ∈ V₁ }) :=
      (isOpen_ball.prod isOpen_univ).inter hopen_V₁
    have hcont : ContinuousOn (fun q : E l × W₁ => ‖F_rep q.1 q.2 - q.2‖)
        (ball z₀ δ₁ ×ˢ univ ∩ { q : E l × W₁ | p_rep q.1 q.2 ∈ V₁ }) := by
      refine continuous_norm.comp_continuousOn ?_
      refine ContinuousOn.sub ?_ continuous_snd.continuousOn
      exact continuous_fst.comp_continuousOn
        (φ.continuousOn.comp hp_joint_cont.continuousOn fun q hq => hV₁sub hq.2)
    have hopen2 := hcont.isOpen_inter_preimage hdom (isOpen_Iio (a := R / 8))
    convert hopen2 using 1
    ext ⟨z, y⟩
    simp [and_assoc]
  have hsub_close : {z₀} ×ˢ closedBall (0 : W₁) R ⊆
      (ball z₀ δ₁ ×ˢ univ) ∩ { q : E l × W₁ | p_rep q.1 q.2 ∈ V₁ ∧ ‖F_rep q.1 q.2 - q.2‖ < R / 8 } := by
    rintro ⟨z', y⟩ ⟨hz', hy⟩
    change z' ∈ ({z₀} : Set (E l)) at hz'
    rw [mem_singleton_iff] at hz'; subst hz'
    exact ⟨⟨mem_ball_self hδ₁, mem_univ _⟩, hR_V₁ y hy, lt_trans (hR_close y hy) (by linarith)⟩
  obtain ⟨U₂, _, hU₂o, _, hz₀U₂, hKU₂, hU₂close⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall 0 R) hopen_close hsub_close
  obtain ⟨δ₂, hδ₂, hδ₂sub⟩ := Metric.mem_nhds_iff.mp (hU₂o.mem_nhds (hz₀U₂ (mem_singleton z₀)))
  let δ_z := min δ₁ δ₂
  have hδ_z : 0 < δ_z := lt_min hδ₁ hδ₂
  -- For every z ∈ ball z₀ δ_z, apply hadamard_ball_diffeo to F_rep z
  have hF_rep_props : ∀ z ∈ ball z₀ δ_z,
      ContDiffOn ℝ 1 (F_rep z) (ball 0 R) ∧
      ContinuousOn (F_rep z) (closedBall 0 R) ∧
      (∀ y ∈ ball (0 : W₁) R, Function.Injective (fderiv ℝ (F_rep z) y)) ∧
      (∀ y ∈ closedBall (0 : W₁) R, ‖F_rep z y - y‖ < R / 8) := by
    intro z hz
    have hz1 : z ∈ ball z₀ δ₁ := Metric.ball_subset_ball (min_le_left _ _) hz
    have hz2 : z ∈ ball z₀ δ₂ := Metric.ball_subset_ball (min_le_right _ _) hz
    have hmemV₁ : ∀ y ∈ closedBall (0 : W₁) R, p_rep z y ∈ V₁ := fun y hy =>
      hU₁V₁ (mk_mem_prod (hδ₁sub hz1) (hKU₁ hy))
    have hcl : ∀ y ∈ closedBall (0 : W₁) R, ‖F_rep z y - y‖ < R / 8 := fun y hy =>
      (hU₂close (mk_mem_prod (hδ₂sub hz2) (hKU₂ hy))).2.2
    have hcd_all : ∀ y ∈ ball (0 : W₁) R,
        ContDiffAt ℝ 1 (F_rep z) y ∧ Function.Injective (fderiv ℝ (F_rep z) y) := by
      intro y hy
      have hspec := hplaque z (v₀ + e₀.symm y) (hmemV₁ y (ball_subset_closedBall hy))
      have haff : ContDiffAt ℝ 1 (fun u : W₁ => v₀ + e₀.symm u) y :=
        contDiffAt_const.add e₀.symm.contDiff.contDiffAt
      have h1 : ContDiffAt ℝ 1 (fun u : E k => (φ (b (u, z))).1) (v₀ + e₀.symm y) :=
        contDiff_fst.contDiffAt.comp (v₀ + e₀.symm y) hspec.1
      have hcomp_cd : ContDiffAt ℝ 1 (F_rep z) y := by
        change ContDiffAt ℝ 1 ((fun u : E k => (φ (b (u, z))).1) ∘ (fun u : W₁ => v₀ + e₀.symm u)) y
        exact h1.comp y haff
      have hfd : fderiv ℝ (F_rep z) y =
          (fderiv ℝ (fun u => (φ (b (u, z))).1) (v₀ + e₀.symm y)).comp (e₀.symm : W₁ →L[ℝ] E k) := by
        have hda : DifferentiableAt ℝ (fun u : W₁ => v₀ + e₀.symm u) y :=
          haff.differentiableAt one_ne_zero
        have hd1 : DifferentiableAt ℝ (fun u : E k => (φ (b (u, z))).1) (v₀ + e₀.symm y) :=
          h1.differentiableAt one_ne_zero
        have hfa : fderiv ℝ (fun u : W₁ => v₀ + e₀.symm u) y = (e₀.symm : W₁ →L[ℝ] E k) :=
          (((hasFDerivAt_const v₀ y).add e₀.symm.hasFDerivAt).congr_fderiv (by simp)).fderiv
        rw [← hfa]
        exact fderiv_comp y hd1 hda
      refine ⟨hcomp_cd, ?_⟩
      rw [hfd]
      exact hspec.2.1.comp e₀.symm.injective
    refine ⟨fun y hy => (hcd_all y hy).1.contDiffWithinAt, ?_, fun y hy => (hcd_all y hy).2, hcl⟩
    exact hF_joint_cont.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨hz1, hy⟩
  have hex_sz : ∀ z ∈ ball z₀ δ_z, ∃ s : W₁ → W₁,
      ContDiffOn ℝ 1 s (ball 0 (R / 2)) ∧
      (∀ y ∈ ball (0 : W₁) (R / 2), s y ∈ ball (0 : W₁) R ∧ F_rep z (s y) = y) ∧
      (∀ x ∈ ball (0 : W₁) R, F_rep z x ∈ ball (0 : W₁) (R / 4) → s (F_rep z x) = x) := by
    intro z hz
    obtain ⟨h1, h2, h3, h4⟩ := hF_rep_props z hz
    exact hadamard_ball_diffeo hR h1 h2 h3 h4
  have hex_Sfun : ∃ Sfun : E l → W₁ → W₁,
      (∀ z ∈ ball z₀ δ_z, ContDiffOn ℝ 1 (Sfun z) (ball 0 (R / 2))) ∧
      (∀ z ∈ ball z₀ δ_z, ∀ y ∈ ball (0 : W₁) (R / 2), Sfun z y ∈ ball (0 : W₁) R ∧ F_rep z (Sfun z y) = y) ∧
      (∀ z ∈ ball z₀ δ_z, ∀ x ∈ ball (0 : W₁) R, F_rep z x ∈ ball (0 : W₁) (R / 4) → Sfun z (F_rep z x) = x) := by
    choose sz hsz_cd hsz_right hsz_left using hex_sz
    refine ⟨fun z y => if hz : z ∈ ball z₀ δ_z then sz z hz y else 0, ?_, ?_, ?_⟩
    · intro z hz
      have heq : (fun y => if h : z ∈ ball z₀ δ_z then sz z h y else 0) = sz z hz := by
        funext y; exact dif_pos hz
      dsimp only; rw [heq]; exact hsz_cd z hz
    · intro z hz y hy; dsimp only; rw [dif_pos hz]; exact hsz_right z hz y hy
    · intro z hz x hx hFx; dsimp only; rw [dif_pos hz]; exact hsz_left z hz x hx hFx
  obtain ⟨Sfun, hSfun_cd, hSfun_right, hSfun_left⟩ := hex_Sfun
  let r : ℝ := R / 4
  have hr : 0 < r := by positivity
  let g : E l → W₁ → W₂ := fun z y => (φ (p_rep z (Sfun z y))).2
  -- Key helper: Sfun z₀ 0 = 0
  have hsz0 : Sfun z₀ 0 = 0 := by
    have h := hSfun_left z₀ (mem_ball_self hδ_z) 0 (mem_ball_self hR)
      (by rw [hF_rep_0]; exact mem_ball_self hr)
    rwa [hF_rep_0] at h
  have hgz₀ : g z₀ 0 = 0 := by
    dsimp only [g]; rw [hsz0, hp_rep_0, hφx₀]
  -- Joint continuity of Sfun (hence g) on ball z₀ δ_z ×ˢ ball 0 r
  have hsz_cont : ContinuousOn (fun q : E l × W₁ => Sfun q.1 q.2) (ball z₀ δ_z ×ˢ ball 0 r) :=
    foliation_graph_sz_cont (min_le_left δ₁ δ₂) hF_joint_cont
      (fun z hz => (hF_rep_props z hz).2.2.2) (fun q : E l × W₁ => Sfun q.1 q.2)
      hSfun_right hSfun_left
  have hg_cont : ContinuousOn (fun q : E l × W₁ => g q.1 q.2) (ball z₀ δ_z ×ˢ ball 0 r) := by
    have h1 : ContinuousOn (fun q : E l × W₁ => (q.1, Sfun q.1 q.2)) (ball z₀ δ_z ×ˢ ball 0 r) :=
      continuousOn_fst.prodMk hsz_cont
    have h2 : ContinuousOn (fun q : E l × W₁ => p_rep q.1 (Sfun q.1 q.2)) (ball z₀ δ_z ×ˢ ball 0 r) :=
      hp_joint_cont.comp_continuousOn h1
    have h3 : ContinuousOn (fun q : E l × W₁ => φ (p_rep q.1 (Sfun q.1 q.2))) (ball z₀ δ_z ×ˢ ball 0 r) :=
      φ.continuousOn.comp h2 fun q hq => by
        rcases q with ⟨z, y⟩
        have hz1 : z ∈ ball z₀ δ₁ := Metric.ball_subset_ball (min_le_left _ _) hq.1
        have hy2 : y ∈ ball (0 : W₁) (R / 2) := Metric.ball_subset_ball (by dsimp [r]; linarith) hq.2
        have hsr : Sfun z y ∈ closedBall (0 : W₁) R :=
          ball_subset_closedBall (hSfun_right z hq.1 y hy2).1
        exact hV₁sub (hU₁V₁ (mk_mem_prod (hδ₁sub hz1) (hKU₁ hsr)))
    exact continuous_snd.comp_continuousOn h3
  -- Construct W_in and verify all properties
  let W_in : Set M := V₁ ∩ b '' (((fun y : W₁ => v₀ + e₀.symm y) '' ball 0 R) ×ˢ ball z₀ δ_z)
  have hW_in_open : IsOpen W_in := by
    have hmap : IsOpen (((fun y : W₁ => v₀ + e₀.symm y) '' ball 0 R) ×ˢ ball z₀ δ_z) := by
      have haff_open : IsOpen ((fun y : W₁ => v₀ + e₀.symm y) '' ball 0 R) :=
        (e₀.symm.toHomeomorph.trans (Homeomorph.addLeft v₀)).isOpenMap _ isOpen_ball
      exact haff_open.prod isOpen_ball
    have hb_img : IsOpen (b '' (((fun y : W₁ => v₀ + e₀.symm y) '' ball 0 R) ×ˢ ball z₀ δ_z)) := by
      have hsub : ((fun y : W₁ => v₀ + e₀.symm y) '' ball 0 R) ×ˢ ball z₀ δ_z ⊆ b.source := by
        rw [hb_src]; exact subset_univ _
      exact b.isOpen_image_of_subset_source hmap hsub
    exact hV₁o.inter hb_img
  have hx₀_W_in : x₀ ∈ W_in :=
    ⟨hx₀V₁, ⟨(v₀ + e₀.symm 0, z₀), ⟨⟨0, mem_ball_self hR, rfl⟩, mem_ball_self hδ_z⟩,
      by simp [hbv₀z₀]⟩⟩
  have hW_in_sub : W_in ⊆ V₁ ∩ b.target := fun x hx =>
    ⟨hx.1, by
      rcases hx.2 with ⟨p, _, rfl⟩
      exact b.map_source (by rw [hb_src]; exact mem_univ _)⟩
  refine ⟨r, δ_z, W_in, g, hr, hδ_z, hW_in_open, hx₀_W_in, hW_in_sub, hgz₀, hg_cont, ?_, ?_⟩
  · intro z hz
    have hz1 : z ∈ ball z₀ δ₁ := Metric.ball_subset_ball (min_le_left _ _) hz
    have hmemV₁ : ∀ y ∈ closedBall (0 : W₁) R, p_rep z y ∈ V₁ := fun y hy =>
      hU₁V₁ (mk_mem_prod (hδ₁sub hz1) (hKU₁ hy))
    have hcd_all : ∀ y ∈ ball (0 : W₁) r,
        ContDiffAt ℝ 1 (g z) y ∧
        (y, g z y) ∈ φ.target ∧ φ.symm (y, g z y) ∈ V₁ ∩ b.target ∧
        (b.symm (φ.symm (y, g z y))).2 = z ∧
        fderiv ℝ (g z) y = A (φ.symm (y, g z y)) := by
      intro y hy
      have hy2 : y ∈ ball (0 : W₁) (R / 2) := Metric.ball_subset_ball (by dsimp [r]; linarith) hy
      have hsp := hSfun_right z hz y hy2
      have hpV₁ : p_rep z (Sfun z y) ∈ V₁ := hmemV₁ _ (ball_subset_closedBall hsp.1)
      have hpsrc : p_rep z (Sfun z y) ∈ φ.source := hV₁sub hpV₁
      have hφeq : φ (p_rep z (Sfun z y)) = (y, g z y) :=
        Prod.ext hsp.2 rfl
      have hpair_tgt : (y, g z y) ∈ φ.target := hφeq ▸ φ.map_source hpsrc
      have hsymm_eq : φ.symm (y, g z y) = p_rep z (Sfun z y) := by
        rw [← hφeq, φ.left_inv hpsrc]
      have hsymm_mem : φ.symm (y, g z y) ∈ V₁ ∩ b.target := by
        rw [hsymm_eq]
        exact ⟨hpV₁, b.map_source (by rw [hb_src]; exact mem_univ _)⟩
      have hbz : (b.symm (φ.symm (y, g z y))).2 = z := by
        rw [hsymm_eq]
        dsimp only [p_rep]
        rw [b.left_inv (by rw [hb_src]; exact mem_univ _)]
      -- C^1 and fderiv ℝ (g z) y = A (φ.symm (y, g z y))
      have hpl := hplaque z (v₀ + e₀.symm (Sfun z y)) hpV₁
      have hsz_at : ContDiffAt ℝ 1 (Sfun z) y :=
        (hSfun_cd z hz).contDiffAt (isOpen_ball.mem_nhds hy2)
      have hcomp_p : ContDiffAt ℝ 1 (fun u : W₁ => φ (p_rep z (Sfun z u))) y := by
        have haff : ContDiffAt ℝ 1 (fun u : W₁ => v₀ + e₀.symm (Sfun z u)) y :=
          contDiffAt_const.add (e₀.symm.contDiff.contDiffAt.comp y hsz_at)
        exact ContDiffAt.comp y (g := fun u : E k => φ (b (u, z))) hpl.1 haff
      have hg_at : ContDiffAt ℝ 1 (g z) y :=
        contDiff_snd.contDiffAt.comp y hcomp_p
      have hfd_g : fderiv ℝ (g z) y = A (φ.symm (y, g z y)) := by
        rw [hsymm_eq]
        let u_fn : W₁ → E k := fun t => v₀ + e₀.symm (Sfun z t)
        have hu_da : DifferentiableAt ℝ u_fn y :=
          (contDiffAt_const.add (e₀.symm.contDiff.contDiffAt.comp y hsz_at)).differentiableAt one_ne_zero
        have hφb_da : DifferentiableAt ℝ (fun u => φ (b (u, z))) (u_fn y) :=
          hpl.1.differentiableAt one_ne_zero
        have hfst_id : (fderiv ℝ (fun u => (φ (b (u, z))).1) (u_fn y)).comp (fderiv ℝ u_fn y) =
            ContinuousLinearMap.id ℝ W₁ := by
          have h1 : DifferentiableAt ℝ (fun u => (φ (b (u, z))).1) (u_fn y) := hφb_da.fst
          rw [← fderiv_comp y h1 hu_da]
          have hev : ((fun u => (φ (b (u, z))).1) ∘ u_fn) =ᶠ[𝓝 y] id := by
            filter_upwards [isOpen_ball.mem_nhds hy2] with t ht
            exact (hSfun_right z hz t ht).2
          rw [hev.fderiv_eq, fderiv_id]
        ext w
        have hsnd_da : DifferentiableAt ℝ (fun u => (φ (b (u, z))).2) (u_fn y) := hφb_da.snd
        change fderiv ℝ ((fun u => (φ (b (u, z))).2) ∘ u_fn) y w = _
        rw [fderiv_comp y hsnd_da hu_da, ContinuousLinearMap.comp_apply]
        have h2 : fderiv ℝ (fun u => (φ (b (u, z))).2) (u_fn y) (fderiv ℝ u_fn y w) =
            (fderiv ℝ (fun u => φ (b (u, z))) (u_fn y) (fderiv ℝ u_fn y w)).2 := by
          have h := (hφb_da.hasFDerivAt.snd).fderiv
          rw [h]; rfl
        rw [h2, hpl.2.2 (fderiv ℝ u_fn y w)]
        congr 1
        exact congrArg (fun T : W₁ →L[ℝ] W₁ => T w) hfst_id
      exact ⟨hg_at, hpair_tgt, hsymm_mem, hbz, hfd_g⟩
    have hlip : ∀ y₁ ∈ ball (0 : W₁) r, ∀ y₂ ∈ ball (0 : W₁) r,
        ‖g z y₁ - g z y₂‖ ≤ (1 / 4) * ‖y₁ - y₂‖ := by
      have hconv : Convex ℝ (ball (0 : W₁) r) := convex_ball 0 r
      have hdiff : DifferentiableOn ℝ (g z) (ball (0 : W₁) r) :=
        fun y hy => (hcd_all y hy).1.differentiableAt one_ne_zero |>.differentiableWithinAt
      have hbd : ∀ y ∈ ball (0 : W₁) r, ‖fderivWithin ℝ (g z) (ball (0 : W₁) r) y‖ ≤ 1 / 4 := by
        intro y hy
        rw [fderivWithin_of_isOpen isOpen_ball hy, (hcd_all y hy).2.2.2.2]
        exact hAnorm _ (hcd_all y hy).2.2.1.1
      intro y₁ hy₁ y₂ hy₂
      exact hconv.norm_image_sub_le_of_norm_fderivWithin_le hdiff hbd hy₂ hy₁
    exact ⟨fun y hy => (hcd_all y hy).1.contDiffWithinAt,
      fun y hy => (hcd_all y hy).2, hlip⟩
  · intro x hx hy_ball hz_ball
    rcases hx.2 with ⟨⟨v, z⟩, ⟨⟨y₀, hy₀R, rfl⟩, hz'⟩, rfl⟩
    have hbz : (b.symm (b (v₀ + e₀.symm y₀, z))).2 = z := by
      rw [b.left_inv (by rw [hb_src]; exact mem_univ _)]
    rw [hbz] at hz_ball ⊢
    have hleft := hSfun_left z hz_ball y₀ hy₀R hy_ball
    have hF_eq : F_rep z y₀ = (φ (b (v₀ + e₀.symm y₀, z))).1 := rfl
    dsimp only [g]
    rw [← hF_eq, hleft]

/-! ### Section 6: Contraction graph intersection, center boxes, and invariant center foliation -/

set_option maxHeartbeats 1200000 in
private lemma contraction_graph_c1 {s c u : ℕ}
    {z₀_s : E s} {z₀_u : E u} {r_g r_h δ_u δ_s r_box r_c δ_s' δ_u' : ℝ}
    (hδs'_le : δ_s' ≤ δ_s) (hδu'_le : δ_u' ≤ δ_u)
    (g : E u → (E s × E c) → E u) (h : E s → (E c × E u) → E s)
    (hg_cd : ∀ z_u ∈ ball z₀_u δ_u, ContDiffOn ℝ 1 (g z_u) (ball 0 r_g))
    (hh_cd : ∀ z_s ∈ ball z₀_s δ_s, ContDiffOn ℝ 1 (h z_s) (ball 0 r_h))
    (hg_fderiv_le : ∀ z_u ∈ ball z₀_u δ_u, ∀ y ∈ ball (0 : E s × E c) r_g, ‖fderiv ℝ (g z_u) y‖ ≤ 1 / 4)
    (hh_fderiv_le : ∀ z_s ∈ ball z₀_s δ_s, ∀ y ∈ ball (0 : E c × E u) r_h, ‖fderiv ℝ (h z_s) y‖ ≤ 1 / 4)
    (sStar : E c → E s → E u → E s) (uStar : E c → E s → E u → E u)
    (hmem_balls : ∀ x_c ∈ ball (0 : E c) r_c, ∀ z_s ∈ ball z₀_s δ_s', ∀ z_u ∈ ball z₀_u δ_u',
      sStar x_c z_s z_u ∈ ball (0 : E s) r_box ∧ uStar x_c z_s z_u ∈ ball (0 : E u) r_box ∧
      sStar x_c z_s z_u = h z_s (x_c, uStar x_c z_s z_u) ∧
      uStar x_c z_s z_u = g z_u (sStar x_c z_s z_u, x_c))
    (hh_in : ∀ x_c ∈ ball (0 : E c) r_c, ∀ z_s ∈ ball z₀_s δ_s', ∀ x_u ∈ closedBall (0 : E u) r_box,
      (x_c, x_u) ∈ ball (0 : E c × E u) r_h)
    (hg_in : ∀ x_c ∈ ball (0 : E c) r_c, ∀ z_s ∈ ball z₀_s δ_s', ∀ z_u ∈ ball z₀_u δ_u',
      ∀ x_u ∈ closedBall (0 : E u) r_box, (h z_s (x_c, x_u), x_c) ∈ ball (0 : E s × E c) r_g)
    (hjoint_cont : ContinuousOn (fun p : E c × E s × E u => (sStar p.1 p.2.1 p.2.2, p.1, uStar p.1 p.2.1 p.2.2))
      (ball 0 r_c ×ˢ ball z₀_s δ_s' ×ˢ ball z₀_u δ_u'))
    {z_s : E s} (hzs : z_s ∈ ball z₀_s δ_s') {z_u : E u} (hzu : z_u ∈ ball z₀_u δ_u') :
    ContDiffOn ℝ 1 (fun x_c => (sStar x_c z_s z_u, x_c, uStar x_c z_s z_u)) (ball 0 r_c) ∧
    ∀ x_c ∈ ball (0 : E c) r_c, ∀ dc : E c,
      let w := fderiv ℝ (fun t => (sStar t z_s z_u, t, uStar t z_s z_u)) x_c dc
      w.2.1 = dc ∧
      w.1 = fderiv ℝ (h z_s) (x_c, uStar x_c z_s z_u) (w.2.1, w.2.2) ∧
      w.2.2 = fderiv ℝ (g z_u) (sStar x_c z_s z_u, x_c) (w.1, w.2.1) := by
  have hzs0 : z_s ∈ ball z₀_s δ_s := Metric.ball_subset_ball hδs'_le hzs
  have hzu0 : z_u ∈ ball z₀_u δ_u := Metric.ball_subset_ball hδu'_le hzu
  let γ : E c → E s × E c × E u := fun t => (sStar t z_s z_u, t, uStar t z_s z_u)
  let Ψ : (E s × E c × E u) → (E s × E c × E u) :=
    fun p => (p.1 - h z_s (p.2.1, p.2.2), p.2.1, p.2.2 - g z_u (p.1, p.2.1))
  have hγ_cd_at : ∀ x_c ∈ ball (0 : E c) r_c, ContDiffAt ℝ 1 γ x_c := by
    intro x_c hxc
    have hmb := hmem_balls x_c hxc z_s hzs z_u hzu
    have hp_cu : (x_c, uStar x_c z_s z_u) ∈ ball (0 : E c × E u) r_h :=
      hh_in x_c hxc z_s hzs _ (ball_subset_closedBall hmb.2.1)
    have hp_sc : (sStar x_c z_s z_u, x_c) ∈ ball (0 : E s × E c) r_g := by
      rw [hmb.2.2.1]
      exact hg_in x_c hxc z_s hzs z_u hzu _ (ball_subset_closedBall hmb.2.1)
    have hh_at : ContDiffAt ℝ 1 (h z_s) (x_c, uStar x_c z_s z_u) :=
      (hh_cd z_s hzs0).contDiffAt (isOpen_ball.mem_nhds hp_cu)
    have hg_at : ContDiffAt ℝ 1 (g z_u) (sStar x_c z_s z_u, x_c) :=
      (hg_cd z_u hzu0).contDiffAt (isOpen_ball.mem_nhds hp_sc)
    have hΨ_at : ContDiffAt ℝ 1 Ψ (γ x_c) := by
      have h1 : ContDiffAt ℝ 1 (fun p : E s × E c × E u => p.1 - h z_s (p.2.1, p.2.2)) (γ x_c) :=
        contDiff_fst.contDiffAt.sub (hh_at.comp (γ x_c) contDiff_snd.contDiffAt)
      have h2 : ContDiffAt ℝ 1 (fun p : E s × E c × E u => p.2.1) (γ x_c) :=
        contDiff_fst.contDiffAt.comp (γ x_c) contDiff_snd.contDiffAt
      have h3 : ContDiffAt ℝ 1 (fun p : E s × E c × E u => p.2.2 - g z_u (p.1, p.2.1)) (γ x_c) :=
        (contDiff_snd.contDiffAt.comp (γ x_c) contDiff_snd.contDiffAt).sub
          (hg_at.comp (γ x_c) (contDiff_fst.contDiffAt.prodMk
            (contDiff_fst.contDiffAt.comp (γ x_c) contDiff_snd.contDiffAt)))
      exact h1.prodMk (h2.prodMk h3)
    let Ah := fderiv ℝ (h z_s) (x_c, uStar x_c z_s z_u)
    let Ag := fderiv ℝ (g z_u) (sStar x_c z_s z_u, x_c)
    have hΨ_has : HasFDerivAt Ψ
        (((ContinuousLinearMap.fst ℝ (E s) (E c × E u)) -
            Ah.comp (ContinuousLinearMap.snd ℝ (E s) (E c × E u))).prod
          (((ContinuousLinearMap.fst ℝ (E c) (E u)).comp (ContinuousLinearMap.snd ℝ (E s) (E c × E u))).prod
            ((ContinuousLinearMap.snd ℝ (E c) (E u)).comp (ContinuousLinearMap.snd ℝ (E s) (E c × E u)) -
              Ag.comp ((ContinuousLinearMap.fst ℝ (E s) (E c × E u)).prod
                ((ContinuousLinearMap.fst ℝ (E c) (E u)).comp (ContinuousLinearMap.snd ℝ (E s) (E c × E u)))))))
        (γ x_c) := by
      have hfst : HasFDerivAt (fun p : E s × E c × E u => p.1)
          (ContinuousLinearMap.fst ℝ (E s) (E c × E u)) (γ x_c) := hasFDerivAt_fst
      have hsnd : HasFDerivAt (fun p : E s × E c × E u => p.2)
          (ContinuousLinearMap.snd ℝ (E s) (E c × E u)) (γ x_c) := hasFDerivAt_snd
      have h2c : HasFDerivAt (fun p : E s × E c × E u => p.2.1)
          ((ContinuousLinearMap.fst ℝ (E c) (E u)).comp (ContinuousLinearMap.snd ℝ (E s) (E c × E u))) (γ x_c) :=
        (hasFDerivAt_fst (𝕜 := ℝ) (p := (γ x_c).2)).comp (γ x_c) hsnd
      have h2u : HasFDerivAt (fun p : E s × E c × E u => p.2.2)
          ((ContinuousLinearMap.snd ℝ (E c) (E u)).comp (ContinuousLinearMap.snd ℝ (E s) (E c × E u))) (γ x_c) :=
        (hasFDerivAt_snd (𝕜 := ℝ) (p := (γ x_c).2)).comp (γ x_c) hsnd
      have hd1 : HasFDerivAt (fun p : E s × E c × E u => p.1 - h z_s (p.2.1, p.2.2)) _ (γ x_c) :=
        hfst.sub ((hh_at.differentiableAt one_ne_zero).hasFDerivAt.comp (γ x_c) hsnd)
      have hd3 : HasFDerivAt (fun p : E s × E c × E u => p.2.2 - g z_u (p.1, p.2.1)) _ (γ x_c) :=
        h2u.sub ((hg_at.differentiableAt one_ne_zero).hasFDerivAt.comp (γ x_c) (hfst.prodMk h2c))
      exact hd1.prodMk (h2c.prodMk hd3)
    have hΨ_inj : Function.Injective (fderiv ℝ Ψ (γ x_c)) := by
      rw [hΨ_has.fderiv]
      intro p₁ p₂ hp
      have hzero : ((ContinuousLinearMap.fst ℝ (E s) (E c × E u) -
            Ah.comp (ContinuousLinearMap.snd ℝ (E s) (E c × E u))).prod
          (((ContinuousLinearMap.fst ℝ (E c) (E u)).comp (ContinuousLinearMap.snd ℝ (E s) (E c × E u))).prod
            ((ContinuousLinearMap.snd ℝ (E c) (E u)).comp (ContinuousLinearMap.snd ℝ (E s) (E c × E u)) -
              Ag.comp ((ContinuousLinearMap.fst ℝ (E s) (E c × E u)).prod
                ((ContinuousLinearMap.fst ℝ (E c) (E u)).comp (ContinuousLinearMap.snd ℝ (E s) (E c × E u)))))))
          (p₁ - p₂) = 0 := by
        rw [map_sub, hp, sub_self]
      rcases hdiff : p₁ - p₂ with ⟨ds, dc, du⟩
      rw [hdiff] at hzero
      have h1 : ds - Ah (dc, du) = 0 := congrArg Prod.fst hzero
      have h2 : dc = 0 := congrArg (fun p => p.2.1) hzero
      have h3 : du - Ag (ds, dc) = 0 := congrArg (fun p => p.2.2) hzero
      rw [h2] at h1 h3
      have hds : ds = Ah (0, du) := sub_eq_zero.mp h1
      have hdu : du = Ag (ds, 0) := sub_eq_zero.mp h3
      have hAh : ‖Ah‖ ≤ 1 / 4 := hh_fderiv_le z_s hzs0 _ hp_cu
      have hAg : ‖Ag‖ ≤ 1 / 4 := hg_fderiv_le z_u hzu0 _ hp_sc
      have hnds : ‖ds‖ ≤ (1 / 4) * ‖du‖ := by
        rw [hds]
        calc ‖Ah (0, du)‖ ≤ ‖Ah‖ * ‖((0 : E c), du)‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (1 / 4) * ‖((0 : E c), du)‖ := mul_le_mul_of_nonneg_right hAh (norm_nonneg _)
          _ = (1 / 4) * ‖du‖ := by
            rw [Prod.norm_def]; dsimp only; rw [norm_zero, max_eq_right (norm_nonneg _)]
      have hndu : ‖du‖ ≤ (1 / 4) * ‖ds‖ := by
        rw [hdu]
        calc ‖Ag (ds, 0)‖ ≤ ‖Ag‖ * ‖(ds, (0 : E c))‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (1 / 4) * ‖(ds, (0 : E c))‖ := mul_le_mul_of_nonneg_right hAg (norm_nonneg _)
          _ = (1 / 4) * ‖ds‖ := by
            rw [Prod.norm_def]; dsimp only; rw [norm_zero, max_eq_left (norm_nonneg _)]
      have hds0 : ds = 0 := norm_eq_zero.mp (le_antisymm (by linarith [norm_nonneg ds, norm_nonneg du]) (norm_nonneg _))
      have hdu0 : du = 0 := norm_eq_zero.mp (le_antisymm (by linarith [norm_nonneg ds, norm_nonneg du]) (norm_nonneg _))
      have hsub0 : p₁ - p₂ = 0 := by
        rw [hdiff]; exact Prod.ext hds0 (Prod.ext h2 hdu0)
      exact sub_eq_zero.mp hsub0
    obtain ⟨eΨ, hstrictΨ⟩ := local_diffeo_of_contDiffAt_bijective hΨ_at hΨ_inj
    let φΨ := hΨ_at.toOpenPartialHomeomorph Ψ hstrictΨ.hasFDerivAt one_ne_zero
    have hcd_inv : ContDiffAt ℝ 1 φΨ.symm (Ψ (γ x_c)) :=
      hΨ_at.to_localInverse hstrictΨ.hasFDerivAt one_ne_zero
    have hΨγ : ∀ t ∈ ball (0 : E c) r_c, Ψ (γ t) = (0, t, 0) := by
      intro t ht
      have hmt := hmem_balls t ht z_s hzs z_u hzu
      exact Prod.ext (sub_eq_zero.mpr hmt.2.2.1) (Prod.ext rfl (sub_eq_zero.mpr hmt.2.2.2))
    have hγ_contAt : ContinuousAt γ x_c := by
      have hopenD : IsOpen (ball (0 : E c) r_c ×ˢ ball z₀_s δ_s' ×ˢ ball z₀_u δ_u') :=
        isOpen_ball.prod (isOpen_ball.prod isOpen_ball)
      have hmemD : (x_c, z_s, z_u) ∈ ball (0 : E c) r_c ×ˢ ball z₀_s δ_s' ×ˢ ball z₀_u δ_u' :=
        ⟨hxc, hzs, hzu⟩
      have hca : ContinuousAt (fun p : E c × E s × E u => (sStar p.1 p.2.1 p.2.2, p.1, uStar p.1 p.2.1 p.2.2))
          (x_c, z_s, z_u) := hjoint_cont.continuousAt (hopenD.mem_nhds hmemD)
      have hmap : ContinuousAt (fun t : E c => (t, z_s, z_u)) x_c :=
        (continuous_id.prodMk continuous_const).continuousAt
      exact ContinuousAt.comp
        (g := fun p : E c × E s × E u => (sStar p.1 p.2.1 p.2.2, p.1, uStar p.1 p.2.1 p.2.2))
        (f := fun t : E c => (t, z_s, z_u)) hca hmap
    have hev : γ =ᶠ[𝓝 x_c] fun t => φΨ.symm (0, t, 0) := by
      have h1 : ball (0 : E c) r_c ∈ 𝓝 x_c := isOpen_ball.mem_nhds hxc
      have h2 : γ ⁻¹' φΨ.source ∈ 𝓝 x_c :=
        hγ_contAt.preimage_mem_nhds (φΨ.open_source.mem_nhds
          (hΨ_at.mem_toOpenPartialHomeomorph_source hstrictΨ.hasFDerivAt one_ne_zero))
      filter_upwards [Filter.inter_mem h1 h2] with t ⟨htb, htsrc⟩
      have hleft : φΨ.symm (φΨ (γ t)) = γ t := φΨ.left_inv htsrc
      have hcoe : φΨ (γ t) = Ψ (γ t) := rfl
      rw [hcoe, hΨγ t htb] at hleft
      exact hleft.symm
    have hcd_rhs : ContDiffAt ℝ 1 (fun t : E c => φΨ.symm (0, t, 0)) x_c := by
      have hlin : ContDiffAt ℝ 1 (fun t : E c => ((0 : E s), t, (0 : E u))) x_c :=
        contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const)
      have hpt : ((0 : E s), x_c, (0 : E u)) = Ψ (γ x_c) := (hΨγ x_c hxc).symm
      exact (hpt ▸ hcd_inv).comp x_c hlin
    exact hcd_rhs.congr_of_eventuallyEq hev
  refine ⟨fun x_c hxc => (hγ_cd_at x_c hxc).contDiffWithinAt, fun x_c hxc dc => ?_⟩
  have hγ_da : DifferentiableAt ℝ γ x_c := (hγ_cd_at x_c hxc).differentiableAt one_ne_zero
  have hmb := hmem_balls x_c hxc z_s hzs z_u hzu
  have hp_cu : (x_c, uStar x_c z_s z_u) ∈ ball (0 : E c × E u) r_h :=
    hh_in x_c hxc z_s hzs _ (ball_subset_closedBall hmb.2.1)
  have hp_sc : (sStar x_c z_s z_u, x_c) ∈ ball (0 : E s × E c) r_g := by
    rw [hmb.2.2.1]
    exact hg_in x_c hxc z_s hzs z_u hzu _ (ball_subset_closedBall hmb.2.1)
  have hh_da : DifferentiableAt ℝ (h z_s) (x_c, uStar x_c z_s z_u) :=
    ((hh_cd z_s hzs0).contDiffAt (isOpen_ball.mem_nhds hp_cu)).differentiableAt one_ne_zero
  have hg_da : DifferentiableAt ℝ (g z_u) (sStar x_c z_s z_u, x_c) :=
    ((hg_cd z_u hzu0).contDiffAt (isOpen_ball.mem_nhds hp_sc)).differentiableAt one_ne_zero
  have hw_c : (fderiv ℝ γ x_c dc).2.1 = dc := by
    have h1 := ((hγ_da.hasFDerivAt.snd).fst).fderiv
    have heq : (fun t => (γ t).2.1) = id := rfl
    rw [heq, fderiv_id] at h1
    exact congrArg (fun L : E c →L[ℝ] E c => L dc) h1.symm
  have hw_s : (fderiv ℝ γ x_c dc).1 = fderiv ℝ (h z_s) (x_c, uStar x_c z_s z_u)
      ((fderiv ℝ γ x_c dc).2.1, (fderiv ℝ γ x_c dc).2.2) := by
    have h1 := (hγ_da.hasFDerivAt.fst).fderiv
    have h2 := (hh_da.hasFDerivAt.comp x_c hγ_da.hasFDerivAt.snd).fderiv
    have hev : (fun t => (γ t).1) =ᶠ[𝓝 x_c] (h z_s ∘ fun t => (γ t).2) := by
      filter_upwards [isOpen_ball.mem_nhds hxc] with t ht
      exact (hmem_balls t ht z_s hzs z_u hzu).2.2.1
    have hfd_eq := hev.fderiv_eq (𝕜 := ℝ)
    rw [h1, h2] at hfd_eq
    exact congrArg (fun L : E c →L[ℝ] E s => L dc) hfd_eq
  have hw_u : (fderiv ℝ γ x_c dc).2.2 = fderiv ℝ (g z_u) (sStar x_c z_s z_u, x_c)
      ((fderiv ℝ γ x_c dc).1, (fderiv ℝ γ x_c dc).2.1) := by
    have h1 := ((hγ_da.hasFDerivAt.snd).snd).fderiv
    have h2 := (HasFDerivAt.comp (𝕜 := ℝ) x_c (g := g z_u) (f := fun t : E c => ((γ t).1, (γ t).2.1))
      hg_da.hasFDerivAt (hγ_da.hasFDerivAt.fst.prodMk (hγ_da.hasFDerivAt.snd).fst)).fderiv
    have hev : (fun t => (γ t).2.2) =ᶠ[𝓝 x_c] (g z_u ∘ fun t => ((γ t).1, (γ t).2.1)) := by
      filter_upwards [isOpen_ball.mem_nhds hxc] with t ht
      exact (hmem_balls t ht z_s hzs z_u hzu).2.2.2
    have hfd_eq := hev.fderiv_eq (𝕜 := ℝ)
    rw [h1, h2] at hfd_eq
    exact congrArg (fun L : E c →L[ℝ] E u => L dc) hfd_eq
  exact ⟨hw_c, hw_s, hw_u⟩

set_option maxHeartbeats 800000 in
private lemma contraction_graph_intersection {s c u : ℕ}
    {z₀_s : E s} {z₀_u : E u} {r_g r_h δ_u δ_s : ℝ}
    (hrg : 0 < r_g) (hrh : 0 < r_h) (hδu : 0 < δ_u) (hδs : 0 < δ_s)
    (g : E u → (E s × E c) → E u) (h : E s → (E c × E u) → E s)
    (hg0 : g z₀_u (0, 0) = 0) (hh0 : h z₀_s (0, 0) = 0)
    (hg_cont : ContinuousOn (fun p : E u × (E s × E c) => g p.1 p.2) (ball z₀_u δ_u ×ˢ ball 0 r_g))
    (hh_cont : ContinuousOn (fun p : E s × (E c × E u) => h p.1 p.2) (ball z₀_s δ_s ×ˢ ball 0 r_h))
    (hg_cd : ∀ z_u ∈ ball z₀_u δ_u, ContDiffOn ℝ 1 (g z_u) (ball 0 r_g))
    (hh_cd : ∀ z_s ∈ ball z₀_s δ_s, ContDiffOn ℝ 1 (h z_s) (ball 0 r_h))
    (hg_fderiv_le : ∀ z_u ∈ ball z₀_u δ_u, ∀ y ∈ ball (0 : E s × E c) r_g, ‖fderiv ℝ (g z_u) y‖ ≤ 1 / 4)
    (hh_fderiv_le : ∀ z_s ∈ ball z₀_s δ_s, ∀ y ∈ ball (0 : E c × E u) r_h, ‖fderiv ℝ (h z_s) y‖ ≤ 1 / 4)
    (hg_lip : ∀ z_u ∈ ball z₀_u δ_u, ∀ y₁ ∈ ball (0 : E s × E c) r_g, ∀ y₂ ∈ ball (0 : E s × E c) r_g,
      ‖g z_u y₁ - g z_u y₂‖ ≤ (1 / 4) * ‖y₁ - y₂‖)
    (hh_lip : ∀ z_s ∈ ball z₀_s δ_s, ∀ y₁ ∈ ball (0 : E c × E u) r_h, ∀ y₂ ∈ ball (0 : E c × E u) r_h,
      ‖h z_s y₁ - h z_s y₂‖ ≤ (1 / 4) * ‖y₁ - y₂‖) :
    ∃ (r_box r_c δ_s' δ_u' : ℝ) (sStar : E c → E s → E u → E s) (uStar : E c → E s → E u → E u),
      0 < r_box ∧ 0 < r_c ∧ 0 < δ_s' ∧ 0 < δ_u' ∧
      r_box ≤ r_g / 2 ∧ r_box ≤ r_h / 2 ∧ r_c ≤ r_box / 2 ∧ δ_s' ≤ δ_s ∧ δ_u' ≤ δ_u ∧
      sStar 0 z₀_s z₀_u = 0 ∧ uStar 0 z₀_s z₀_u = 0 ∧
      (∀ x_c ∈ ball (0 : E c) r_c, ∀ z_s ∈ ball z₀_s δ_s', ∀ z_u ∈ ball z₀_u δ_u',
        sStar x_c z_s z_u ∈ ball (0 : E s) r_box ∧ uStar x_c z_s z_u ∈ ball (0 : E u) r_box ∧
        sStar x_c z_s z_u = h z_s (x_c, uStar x_c z_s z_u) ∧
        uStar x_c z_s z_u = g z_u (sStar x_c z_s z_u, x_c)) ∧
      (∀ x_c ∈ ball (0 : E c) r_c, ∀ z_s ∈ ball z₀_s δ_s', ∀ z_u ∈ ball z₀_u δ_u',
        ∀ x_s ∈ closedBall (0 : E s) r_box, ∀ x_u ∈ closedBall (0 : E u) r_box,
          x_s = h z_s (x_c, x_u) → x_u = g z_u (x_s, x_c) →
          x_s = sStar x_c z_s z_u ∧ x_u = uStar x_c z_s z_u) ∧
      ContinuousOn (fun p : E c × E s × E u => (sStar p.1 p.2.1 p.2.2, p.1, uStar p.1 p.2.1 p.2.2))
        (ball 0 r_c ×ˢ ball z₀_s δ_s' ×ˢ ball z₀_u δ_u') ∧
      (∀ z_s ∈ ball z₀_s δ_s', ∀ z_u ∈ ball z₀_u δ_u',
        ContDiffOn ℝ 1 (fun x_c => (sStar x_c z_s z_u, x_c, uStar x_c z_s z_u)) (ball 0 r_c) ∧
        ∀ x_c ∈ ball (0 : E c) r_c, ∀ dc : E c,
          let w := fderiv ℝ (fun t => (sStar t z_s z_u, t, uStar t z_s z_u)) x_c dc
          w.2.1 = dc ∧
          w.1 = fderiv ℝ (h z_s) (x_c, uStar x_c z_s z_u) (w.2.1, w.2.2) ∧
          w.2.2 = fderiv ℝ (g z_u) (sStar x_c z_s z_u, x_c) (w.1, w.2.1)) := by
  classical
  let r_box : ℝ := min (r_g / 2) (r_h / 2)
  have hr_box : 0 < r_box := lt_min (by positivity) (by positivity)
  have hr_box_g : r_box ≤ r_g / 2 := min_le_left _ _
  have hr_box_h : r_box ≤ r_h / 2 := min_le_right _ _
  let r_c : ℝ := r_box / 2
  have hr_c_eq : r_c = r_box / 2 := rfl
  have hr_c : 0 < r_c := by positivity
  -- Shrink δ_u' and δ_s' so ‖g z_u (0, 0)‖ < r_box / 4 and ‖h z_s (0, 0)‖ < r_box / 4
  have hg0_cont : ContinuousAt (fun z_u => g z_u (0, 0)) z₀_u :=
    (hg_cont.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds
      ⟨mem_ball_self hδu, mem_ball_self hrg⟩)).comp (continuous_id.prodMk continuous_const).continuousAt
  have hh0_cont : ContinuousAt (fun z_s => h z_s (0, 0)) z₀_s :=
    (hh_cont.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds
      ⟨mem_ball_self hδs, mem_ball_self hrh⟩)).comp (continuous_id.prodMk continuous_const).continuousAt
  obtain ⟨δ_u1, hδu1, hδu1_sub⟩ := Metric.mem_nhds_iff.mp <|
    (continuous_norm.continuousAt.comp hg0_cont).preimage_mem_nhds
      (isOpen_Iio.mem_nhds (by rw [hg0, norm_zero]; positivity : ‖g z₀_u (0, 0)‖ < r_box / 4))
  obtain ⟨δ_s1, hδs1, hδs1_sub⟩ := Metric.mem_nhds_iff.mp <|
    (continuous_norm.continuousAt.comp hh0_cont).preimage_mem_nhds
      (isOpen_Iio.mem_nhds (by rw [hh0, norm_zero]; positivity : ‖h z₀_s (0, 0)‖ < r_box / 4))
  let δ_u' : ℝ := min δ_u δ_u1
  let δ_s' : ℝ := min δ_s δ_s1
  have hδu' : 0 < δ_u' := lt_min hδu hδu1
  have hδs' : 0 < δ_s' := lt_min hδs hδs1
  -- Self-mapping & contraction estimates for T(x_u) = g z_u (h z_s (x_c, x_u), x_c)
  have hh_bound : ∀ x_c ∈ ball (0 : E c) r_c, ∀ z_s ∈ ball z₀_s δ_s', ∀ x_u ∈ closedBall (0 : E u) r_box,
      (x_c, x_u) ∈ ball (0 : E c × E u) r_h ∧ ‖h z_s (x_c, x_u)‖ < r_box / 2 := by
    intro x_c hxc z_s hzs x_u hxu
    rw [mem_ball_zero_iff] at hxc
    rw [mem_closedBall_zero_iff] at hxu
    have hpair : (x_c, x_u) ∈ ball (0 : E c × E u) r_h := by
      rw [mem_ball_zero_iff, Prod.norm_def]; dsimp only
      exact max_lt (by linarith) (by linarith)
    have hlip := hh_lip z_s (Metric.ball_subset_ball (min_le_left _ _) hzs)
      (x_c, x_u) hpair (0, 0) (mem_ball_self hrh)
    have h0 : ‖h z_s (0, 0)‖ < r_box / 4 := hδs1_sub (Metric.ball_subset_ball (min_le_right _ _) hzs)
    have hnorm : ‖(x_c, x_u) - ((0 : E c), (0 : E u))‖ ≤ r_box := by
      change ‖(x_c, x_u) - (0 : E c × E u)‖ ≤ r_box
      rw [sub_zero, Prod.norm_def]; dsimp only
      exact max_le (by linarith) hxu
    have htri : ‖h z_s (x_c, x_u)‖ ≤ ‖h z_s (0, 0)‖ + ‖h z_s (x_c, x_u) - h z_s (0, 0)‖ := by
      have : h z_s (x_c, x_u) = h z_s (0, 0) + (h z_s (x_c, x_u) - h z_s (0, 0)) := by abel
      calc ‖h z_s (x_c, x_u)‖ = ‖h z_s (0, 0) + (h z_s (x_c, x_u) - h z_s (0, 0))‖ := by rw [← this]
        _ ≤ ‖h z_s (0, 0)‖ + ‖h z_s (x_c, x_u) - h z_s (0, 0)‖ := norm_add_le _ _
    exact ⟨hpair, by linarith⟩
  have hT_bound : ∀ x_c ∈ ball (0 : E c) r_c, ∀ z_s ∈ ball z₀_s δ_s', ∀ z_u ∈ ball z₀_u δ_u',
      ∀ x_u ∈ closedBall (0 : E u) r_box,
        (h z_s (x_c, x_u), x_c) ∈ ball (0 : E s × E c) r_g ∧
        ‖g z_u (h z_s (x_c, x_u), x_c)‖ < r_box / 2 := by
    intro x_c hxc z_s hzs z_u hzu x_u hxu
    have hhb := hh_bound x_c hxc z_s hzs x_u hxu
    rw [mem_ball_zero_iff] at hxc
    have hpair : (h z_s (x_c, x_u), x_c) ∈ ball (0 : E s × E c) r_g := by
      rw [mem_ball_zero_iff, Prod.norm_def]; dsimp only
      exact max_lt (by linarith) (by linarith)
    have hlip := hg_lip z_u (Metric.ball_subset_ball (min_le_left _ _) hzu)
      (h z_s (x_c, x_u), x_c) hpair (0, 0) (mem_ball_self hrg)
    have h0 : ‖g z_u (0, 0)‖ < r_box / 4 := hδu1_sub (Metric.ball_subset_ball (min_le_right _ _) hzu)
    have hnorm : ‖(h z_s (x_c, x_u), x_c) - ((0 : E s), (0 : E c))‖ ≤ r_box / 2 := by
      change ‖(h z_s (x_c, x_u), x_c) - (0 : E s × E c)‖ ≤ r_box / 2
      rw [sub_zero, Prod.norm_def]; dsimp only
      exact max_le hhb.2.le hxc.le
    have htri : ‖g z_u (h z_s (x_c, x_u), x_c)‖ ≤
        ‖g z_u (0, 0)‖ + ‖g z_u (h z_s (x_c, x_u), x_c) - g z_u (0, 0)‖ := by
      have : g z_u (h z_s (x_c, x_u), x_c) = g z_u (0, 0) + (g z_u (h z_s (x_c, x_u), x_c) - g z_u (0, 0)) := by abel
      calc ‖g z_u (h z_s (x_c, x_u), x_c)‖ = _ := by rw [← this]
        _ ≤ _ := norm_add_le _ _
    exact ⟨hpair, by linarith⟩
  have hT_lip : ∀ x_c ∈ ball (0 : E c) r_c, ∀ z_s ∈ ball z₀_s δ_s', ∀ z_u ∈ ball z₀_u δ_u',
      ∀ u₁ ∈ closedBall (0 : E u) r_box, ∀ u₂ ∈ closedBall (0 : E u) r_box,
        ‖g z_u (h z_s (x_c, u₁), x_c) - g z_u (h z_s (x_c, u₂), x_c)‖ ≤ (1 / 16) * ‖u₁ - u₂‖ := by
    intro x_c hxc z_s hzs z_u hzu u₁ hu₁ u₂ hu₂
    have h1 := hh_bound x_c hxc z_s hzs u₁ hu₁
    have h2 := hh_bound x_c hxc z_s hzs u₂ hu₂
    have h3 := hT_bound x_c hxc z_s hzs z_u hzu u₁ hu₁
    have h4 := hT_bound x_c hxc z_s hzs z_u hzu u₂ hu₂
    have hl_h := hh_lip z_s (Metric.ball_subset_ball (min_le_left _ _) hzs) _ h1.1 _ h2.1
    have hl_g := hg_lip z_u (Metric.ball_subset_ball (min_le_left _ _) hzu) _ h3.1 _ h4.1
    have hnorm1 : ‖((x_c, u₁) : E c × E u) - (x_c, u₂)‖ = ‖u₁ - u₂‖ := by
      rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero, max_eq_right (norm_nonneg _)]
    have hnorm2 : ‖((h z_s (x_c, u₁), x_c) : E s × E c) - (h z_s (x_c, u₂), x_c)‖ =
        ‖h z_s (x_c, u₁) - h z_s (x_c, u₂)‖ := by
      rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero, max_eq_left (norm_nonneg _)]
    rw [hnorm1] at hl_h
    rw [hnorm2] at hl_g
    linarith
  -- Construct Banach fixed point on closedBall 0 r_box
  let K := closedBall (0 : E u) r_box
  have : CompleteSpace K := isClosed_closedBall.completeSpace_coe
  have : Nonempty K := ⟨⟨0, mem_closedBall_self hr_box.le⟩⟩
  have hex_fp : ∀ x_c ∈ ball (0 : E c) r_c, ∀ z_s ∈ ball z₀_s δ_s', ∀ z_u ∈ ball z₀_u δ_u',
      ∃ u_fp ∈ closedBall (0 : E u) r_box,
        u_fp = g z_u (h z_s (x_c, u_fp), x_c) ∧
        ∀ u' ∈ closedBall (0 : E u) r_box, u' = g z_u (h z_s (x_c, u'), x_c) → u' = u_fp := by
    intro x_c hxc z_s hzs z_u hzu
    let T : K → K := fun u => ⟨g z_u (h z_s (x_c, u.1), x_c), by
      rw [mem_closedBall_zero_iff]
      exact (hT_bound x_c hxc z_s hzs z_u hzu u.1 u.2).2.le.trans (by linarith)⟩
    have hcontr : ContractingWith (1 / 16 : NNReal) T := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
      change dist (g z_u (h z_s (x_c, a.1), x_c)) (g z_u (h z_s (x_c, b.1), x_c)) ≤
        ((1 / 16 : NNReal) : ℝ) * dist a.1 b.1
      rw [dist_eq_norm, dist_eq_norm]
      have hcoef : ((1 / 16 : NNReal) : ℝ) = 1 / 16 := by norm_num
      rw [hcoef]
      exact hT_lip x_c hxc z_s hzs z_u hzu a.1 a.2 b.1 b.2
    let u_fp : K := hcontr.fixedPoint T
    refine ⟨u_fp.1, u_fp.2, ?_, ?_⟩
    · exact (congrArg Subtype.val (hcontr.fixedPoint_isFixedPt)).symm
    · intro u' hu' heq
      have hfp' : Function.IsFixedPt T ⟨u', hu'⟩ := Subtype.ext heq.symm
      exact congrArg Subtype.val (hcontr.fixedPoint_unique hfp')
  let uStar : E c → E s → E u → E u := fun x_c z_s z_u =>
    if hmem : x_c ∈ ball (0 : E c) r_c ∧ z_s ∈ ball z₀_s δ_s' ∧ z_u ∈ ball z₀_u δ_u' then
      Classical.choose (hex_fp x_c hmem.1 z_s hmem.2.1 z_u hmem.2.2)
    else 0
  let sStar : E c → E s → E u → E s := fun x_c z_s z_u => h z_s (x_c, uStar x_c z_s z_u)
  have hspec : ∀ x_c ∈ ball (0 : E c) r_c, ∀ z_s ∈ ball z₀_s δ_s', ∀ z_u ∈ ball z₀_u δ_u',
      uStar x_c z_s z_u ∈ closedBall (0 : E u) r_box ∧
      uStar x_c z_s z_u = g z_u (sStar x_c z_s z_u, x_c) ∧
      ∀ u' ∈ closedBall (0 : E u) r_box, u' = g z_u (h z_s (x_c, u'), x_c) →
        u' = uStar x_c z_s z_u := by
    intro x_c hxc z_s hzs z_u hzu
    have hmem : x_c ∈ ball (0 : E c) r_c ∧ z_s ∈ ball z₀_s δ_s' ∧ z_u ∈ ball z₀_u δ_u' :=
      ⟨hxc, hzs, hzu⟩
    simpa only [uStar, sStar, dif_pos hmem] using Classical.choose_spec (hex_fp x_c hxc z_s hzs z_u hzu)
  have h0_u : uStar 0 z₀_s z₀_u = 0 := by
    have h := (hspec 0 (mem_ball_self hr_c) z₀_s (mem_ball_self hδs') z₀_u (mem_ball_self hδu')).2.2
      0 (mem_closedBall_self hr_box.le) (by simp [hh0, hg0])
    exact h.symm
  have h0_s : sStar 0 z₀_s z₀_u = 0 := by simp [sStar, h0_u, hh0]
  have hmem_balls : ∀ x_c ∈ ball (0 : E c) r_c, ∀ z_s ∈ ball z₀_s δ_s', ∀ z_u ∈ ball z₀_u δ_u',
      sStar x_c z_s z_u ∈ ball (0 : E s) r_box ∧ uStar x_c z_s z_u ∈ ball (0 : E u) r_box ∧
      sStar x_c z_s z_u = h z_s (x_c, uStar x_c z_s z_u) ∧
      uStar x_c z_s z_u = g z_u (sStar x_c z_s z_u, x_c) := by
    intro x_c hxc z_s hzs z_u hzu
    have hsp := hspec x_c hxc z_s hzs z_u hzu
    have hsb := hh_bound x_c hxc z_s hzs _ hsp.1
    have htb := hT_bound x_c hxc z_s hzs z_u hzu _ hsp.1
    refine ⟨?_, ?_, rfl, hsp.2.1⟩
    · rw [mem_ball_zero_iff]; exact lt_trans hsb.2 (by linarith)
    · rw [mem_ball_zero_iff, hsp.2.1]; exact lt_trans htb.2 (by linarith)
  have huniq : ∀ x_c ∈ ball (0 : E c) r_c, ∀ z_s ∈ ball z₀_s δ_s', ∀ z_u ∈ ball z₀_u δ_u',
      ∀ x_s ∈ closedBall (0 : E s) r_box, ∀ x_u ∈ closedBall (0 : E u) r_box,
        x_s = h z_s (x_c, x_u) → x_u = g z_u (x_s, x_c) →
        x_s = sStar x_c z_s z_u ∧ x_u = uStar x_c z_s z_u := by
    intro x_c hxc z_s hzs z_u hzu x_s _ x_u hxu hxs_eq hxu_eq
    have hu_eq : x_u = uStar x_c z_s z_u :=
      (hspec x_c hxc z_s hzs z_u hzu).2.2 x_u hxu (by rwa [← hxs_eq])
    exact ⟨by rw [hxs_eq, hu_eq], hu_eq⟩
  -- Joint continuity of uStar (hence (sStar, x_c, uStar)) on D
  let D : Set (E c × E s × E u) := ball 0 r_c ×ˢ ball z₀_s δ_s' ×ˢ ball z₀_u δ_u'
  have huStar_cont : ContinuousOn (fun p : E c × E s × E u => uStar p.1 p.2.1 p.2.2) D := by
    rw [Metric.continuousOn_iff]
    rintro ⟨x_c, z_s, z_u⟩ ⟨hxc, hzs, hzu⟩ ε hε
    let u₀ := uStar x_c z_s z_u
    have hu₀K : u₀ ∈ closedBall (0 : E u) r_box := (hspec x_c hxc z_s hzs z_u hzu).1
    -- Map p ↦ g p.2.2 (h p.2.1 (p.1, u₀), p.1) is continuous on D at (x_c, z_s, z_u)
    have hT_p_cont : ContinuousOn (fun p : E c × E s × E u => g p.2.2 (h p.2.1 (p.1, u₀), p.1)) D := by
      have hh_p : ContinuousOn (fun p : E c × E s × E u => h p.2.1 (p.1, u₀)) D := by
        refine hh_cont.comp (continuous_fst.comp continuous_snd |>.prodMk
          (continuous_fst.prodMk continuous_const)).continuousOn ?_
        rintro ⟨xc', zs', _⟩ ⟨hxc', hzs', _⟩
        exact ⟨Metric.ball_subset_ball (min_le_left _ _) hzs',
          (hh_bound xc' hxc' zs' hzs' u₀ hu₀K).1⟩
      refine hg_cont.comp ((continuous_snd.comp continuous_snd).continuousOn.prodMk
        (hh_p.prodMk continuousOn_fst)) ?_
      rintro ⟨xc', zs', zu'⟩ ⟨hxc', hzs', hzu'⟩
      exact ⟨Metric.ball_subset_ball (min_le_left _ _) hzu',
        (hT_bound xc' hxc' zs' hzs' zu' hzu' u₀ hu₀K).1⟩
    obtain ⟨δ, hδ, hδball⟩ := Metric.continuousOn_iff.mp hT_p_cont (x_c, z_s, z_u)
      ⟨hxc, hzs, hzu⟩ (15 * ε / 16) (by positivity)
    refine ⟨δ, hδ, fun p hp hdist => ?_⟩
    have h1 := hδball p hp hdist
    have hsp_p := hspec p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2
    have hsp_0 := hspec x_c hxc z_s hzs z_u hzu
    have hlip_p := hT_lip p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2 _ hsp_p.1 u₀ hu₀K
    rw [dist_eq_norm] at h1 ⊢
    have heq_p : uStar p.1 p.2.1 p.2.2 = g p.2.2 (h p.2.1 (p.1, uStar p.1 p.2.1 p.2.2), p.1) := hsp_p.2.1
    have heq_0 : u₀ = g z_u (h z_s (x_c, u₀), x_c) := hsp_0.2.1
    have htri : ‖uStar p.1 p.2.1 p.2.2 - u₀‖ ≤
        ‖g p.2.2 (h p.2.1 (p.1, uStar p.1 p.2.1 p.2.2), p.1) - g p.2.2 (h p.2.1 (p.1, u₀), p.1)‖ +
        ‖g p.2.2 (h p.2.1 (p.1, u₀), p.1) - g z_u (h z_s (x_c, u₀), x_c)‖ := by
      conv_lhs => rw [heq_p, heq_0]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    linarith
  have hjoint_cont : ContinuousOn
      (fun p : E c × E s × E u => (sStar p.1 p.2.1 p.2.2, p.1, uStar p.1 p.2.1 p.2.2)) D := by
    have hs_cont : ContinuousOn (fun p : E c × E s × E u => sStar p.1 p.2.1 p.2.2) D := by
      refine hh_cont.comp ((continuous_fst.comp continuous_snd).continuousOn.prodMk
        (continuousOn_fst.prodMk huStar_cont)) ?_
      rintro ⟨xc', zs', zu'⟩ ⟨hxc', hzs', hzu'⟩
      exact ⟨Metric.ball_subset_ball (min_le_left _ _) hzs',
        (hh_bound xc' hxc' zs' hzs' _ (hspec xc' hxc' zs' hzs' zu' hzu').1).1⟩
    exact hs_cont.prodMk (continuousOn_fst.prodMk huStar_cont)
  have hC1 : ∀ z_s ∈ ball z₀_s δ_s', ∀ z_u ∈ ball z₀_u δ_u',
      ContDiffOn ℝ 1 (fun x_c => (sStar x_c z_s z_u, x_c, uStar x_c z_s z_u)) (ball 0 r_c) ∧
      ∀ x_c ∈ ball (0 : E c) r_c, ∀ dc : E c,
        let w := fderiv ℝ (fun t => (sStar t z_s z_u, t, uStar t z_s z_u)) x_c dc
        w.2.1 = dc ∧
        w.1 = fderiv ℝ (h z_s) (x_c, uStar x_c z_s z_u) (w.2.1, w.2.2) ∧
        w.2.2 = fderiv ℝ (g z_u) (sStar x_c z_s z_u, x_c) (w.1, w.2.1) :=
    fun z_s hzs z_u hzu =>
      contraction_graph_c1 (min_le_left _ _) (min_le_left _ _) g h hg_cd hh_cd
        hg_fderiv_le hh_fderiv_le sStar uStar hmem_balls
        (fun x_c hxc z_s' hzs' x_u hxu => (hh_bound x_c hxc z_s' hzs' x_u hxu).1)
        (fun x_c hxc z_s' hzs' z_u' hzu' x_u hxu => (hT_bound x_c hxc z_s' hzs' z_u' hzu' x_u hxu).1)
        hjoint_cont hzs hzu
  exact ⟨r_box, r_c, δ_s', δ_u', sStar, uStar, hr_box, hr_c, hδs', hδu',
    hr_box_g, hr_box_h, le_rfl, min_le_left _ _, min_le_left _ _, h0_s, h0_u,
    hmem_balls, huniq, hjoint_cont, hC1⟩

private def finCongrE {a b : ℕ} (h : a = b) : E a ≃ₜ E b := by
  subst h
  exact Homeomorph.refl _

private noncomputable def splitEHomeo {n s c u : ℕ} (hdim : s + c + u = n) :
    E (n - c) ≃ₜ E s × E u := by
  have hnc : n - c = s + u := by omega
  let eFin : Fin (n - c) ≃ Fin s ⊕ Fin u := (finCongr hnc).trans finSumFinEquiv.symm
  exact
    { toFun := fun v => (WithLp.toLp 2 (fun i => v (eFin.symm (Sum.inl i))),
        WithLp.toLp 2 (fun j => v (eFin.symm (Sum.inr j))))
      invFun := fun p => WithLp.toLp 2 (fun k => Sum.elim (fun i => p.1 i) (fun j => p.2 j) (eFin k))
      left_inv := fun v => by
        ext k
        change Sum.elim (fun i => v (eFin.symm (Sum.inl i))) (fun j => v (eFin.symm (Sum.inr j))) (eFin k) = v k
        cases hk : eFin k with
        | inl i =>
          have h1 : eFin.symm (Sum.inl i) = k := by rw [← hk, Equiv.symm_apply_apply]
          simp [h1]
        | inr j =>
          have h1 : eFin.symm (Sum.inr j) = k := by rw [← hk, Equiv.symm_apply_apply]
          simp [h1]
      right_inv := fun ⟨a, b⟩ => by
        ext i <;> simp
      continuous_toFun :=
        ((EuclideanSpace.equiv (Fin s) ℝ).symm.continuous.comp
          (continuous_pi fun i => (EuclideanSpace.proj (eFin.symm (Sum.inl i))).continuous)).prodMk
        ((EuclideanSpace.equiv (Fin u) ℝ).symm.continuous.comp
          (continuous_pi fun j => (EuclideanSpace.proj (eFin.symm (Sum.inr j))).continuous))
      continuous_invFun :=
        (EuclideanSpace.equiv (Fin (n - c)) ℝ).symm.continuous.comp <|
          continuous_pi fun k => by
            cases eFin k with
            | inl i => exact (EuclideanSpace.proj i).continuous.comp continuous_fst
            | inr j => exact (EuclideanSpace.proj j).continuous.comp continuous_snd }

private structure CenterBox {n s c u : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (C : Distribution n M)
    (boxes_cs : Set (OpenPartialHomeomorph (E (s + c) × E (n - (s + c))) M))
    (boxes_cu : Set (OpenPartialHomeomorph (E (c + u) × E (n - (c + u))) M))
    (x₀ : M) where
  box : OpenPartialHomeomorph (E c × E (n - c)) M
  b_cs : OpenPartialHomeomorph (E (s + c) × E (n - (s + c))) M
  b_cu : OpenPartialHomeomorph (E (c + u) × E (n - (c + u))) M
  hb_cs : b_cs ∈ boxes_cs
  hb_cu : b_cu ∈ boxes_cu
  x₀_mem : x₀ ∈ box.target
  src_univ : box.source = univ
  tgt_sub_cs : box.target ⊆ b_cs.target
  tgt_sub_cu : box.target ⊆ b_cu.target
  plaque_cd : ∀ z : E (n - c), ContMDiff 𝓘(ℝ, E c) 𝓘(ℝ, E n) 1 (fun v : E c => box (v, z))
  plaque_range : ∀ z : E (n - c), ∀ v : E c,
    LinearMap.range (mfderiv 𝓘(ℝ, E c) 𝓘(ℝ, E n) (fun w : E c => box (w, z)) v).toLinearMap =
      C (box (v, z))
  transverse_iff : ∀ x ∈ box.target, ∀ y ∈ box.target,
    (box.symm x).2 = (box.symm y).2 ↔
      (b_cu.symm x).2 = (b_cu.symm y).2 ∧ (b_cs.symm x).2 = (b_cs.symm y).2

set_option maxHeartbeats 800000 in
private lemma exists_centerBox {n s c u : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    {f : Dynamics n M} {S C U : Distribution n M}
    (hdim : s + c + u = n)
    (hS : InvariantBundle f s S) (hC : InvariantBundle f c C) (hU : InvariantBundle f u U)
    (hsplit : ∀ x, Disjoint (S x) (C x) ∧ IsCompl (S x ⊔ C x) (U x))
    (boxes_cs : Set (OpenPartialHomeomorph (E (s + c) × E (n - (s + c))) M))
    (hcs_cov : ∀ x : M, ∃ b ∈ boxes_cs, x ∈ b.target)
    (hcs_pl : ∀ b ∈ boxes_cs, b.source = univ ∧ ∀ z,
      ContMDiff 𝓘(ℝ, E (s + c)) 𝓘(ℝ, E n) 1 (fun v => b (v, z)) ∧
      ∀ v, LinearMap.range (mfderiv 𝓘(ℝ, E (s + c)) 𝓘(ℝ, E n) (fun w => b (w, z)) v).toLinearMap =
        S (b (v, z)) ⊔ C (b (v, z)))
    (boxes_cu : Set (OpenPartialHomeomorph (E (c + u) × E (n - (c + u))) M))
    (hcu_cov : ∀ x : M, ∃ b ∈ boxes_cu, x ∈ b.target)
    (hcu_pl : ∀ b ∈ boxes_cu, b.source = univ ∧ ∀ z,
      ContMDiff 𝓘(ℝ, E (c + u)) 𝓘(ℝ, E n) 1 (fun v => b (v, z)) ∧
      ∀ v, LinearMap.range (mfderiv 𝓘(ℝ, E (c + u)) 𝓘(ℝ, E n) (fun w => b (w, z)) v).toLinearMap =
        C (b (v, z)) ⊔ U (b (v, z)))
    (x₀ : M) :
    Nonempty (CenterBox C boxes_cs boxes_cu x₀) := by
  classical
  obtain ⟨ac⟩ := exists_adaptedChartData hdim hS hC hU hsplit x₀
  obtain ⟨b_cs, hb_cs, hx₀_cs⟩ := hcs_cov x₀
  obtain ⟨b_cu, hb_cu, hx₀_cu⟩ := hcu_cov x₀
  have hnc_u : n - (s + c) = u := by omega
  have hnc_s : n - (c + u) = s := by omega
  -- Reindex b_cs and b_cu transverse coordinates to E u and E s
  let eu : E u ≃ₜ E (n - (s + c)) := finCongrE hnc_u.symm
  let es : E s ≃ₜ E (n - (c + u)) := finCongrE hnc_s.symm
  let b_cs' : OpenPartialHomeomorph (E (s + c) × E u) M :=
    (Homeomorph.prodCongr (Homeomorph.refl _) eu).toOpenPartialHomeomorph.trans b_cs
  let b_cu' : OpenPartialHomeomorph (E (c + u) × E s) M :=
    (Homeomorph.prodCongr (Homeomorph.refl _) es).toOpenPartialHomeomorph.trans b_cu
  have hbcs'_src : b_cs'.source = univ := by simp [b_cs', (hcs_pl b_cs hb_cs).1]
  have hbcu'_src : b_cu'.source = univ := by simp [b_cu', (hcu_pl b_cu hb_cu).1]
  have hbcs'_tgt : b_cs'.target = b_cs.target := by simp [b_cs']
  have hbcu'_tgt : b_cu'.target = b_cu.target := by simp [b_cu']
  -- Two regroupings of ac.φ : M → (E s × E c) × E u and M → (E c × E u) × E s
  let assoc_cs : (E s × E c × E u) ≃L[ℝ] ((E s × E c) × E u) :=
    { toFun := fun p => ((p.1, p.2.1), p.2.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun p => (p.1.1, p.1.2, p.2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      continuous_toFun := (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd)
      continuous_invFun := (continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd) }
  let assoc_cu : (E s × E c × E u) ≃L[ℝ] ((E c × E u) × E s) :=
    { toFun := fun p => ((p.2.1, p.2.2), p.1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun p => (p.2, p.1.1, p.1.2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      continuous_toFun := continuous_snd.prodMk continuous_fst
      continuous_invFun := continuous_snd.prodMk continuous_fst }
  let φ_cs : OpenPartialHomeomorph M ((E s × E c) × E u) :=
    ac.φ.transHomeomorph assoc_cs.toHomeomorph
  let φ_cu : OpenPartialHomeomorph M ((E c × E u) × E s) :=
    ac.φ.transHomeomorph assoc_cu.toHomeomorph
  -- Helper: compute ContDiffAt and fderiv of ac.φ ∘ p for any C^1 plaque p
  have hφ_comp : ∀ {k : ℕ} {p : E k → M}, ContMDiff 𝓘(ℝ, E k) 𝓘(ℝ, E n) 1 p →
      ∀ v : E k, p v ∈ ac.V₁ →
        ContDiffAt ℝ 1 (ac.φ ∘ p) v ∧
        ∀ w : E k, fderiv ℝ (ac.φ ∘ p) v w =
          ac.L.symm ((mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) (chartAt (E n) x₀) (p v))
            ((mfderiv 𝓘(ℝ, E k) 𝓘(ℝ, E n) p v) w)) := by
    intro k p hp v hv
    have hv_src : p v ∈ (chartAt (E n) x₀).source := ac.φ_source ▸ ac.V₁_sub hv
    obtain ⟨hcd, hfd⟩ := chart_comp_contDiffAt (x₀ := x₀) hp hv_src
    have haff : ContDiff ℝ 1 (fun q : E n => ac.L.symm (q - chartAt (E n) x₀ x₀)) :=
      ac.L.symm.contDiff.comp (contDiff_id.sub contDiff_const)
    have heq : ac.φ ∘ p = (fun q : E n => ac.L.symm (q - chartAt (E n) x₀ x₀)) ∘
        (chartAt (E n) x₀ ∘ p) := by
      funext u; exact ac.φ_def (p u)
    refine ⟨by rw [heq]; exact haff.contDiffAt.comp v hcd, fun w => ?_⟩
    rw [heq]
    have hfa : HasFDerivAt (fun q : E n => ac.L.symm (q - chartAt (E n) x₀ x₀))
        ac.L.symm.toContinuousLinearMap (chartAt (E n) x₀ (p v)) := by
      have hsub : HasFDerivAt (fun q : E n => q - chartAt (E n) x₀ x₀)
          (ContinuousLinearMap.id ℝ (E n)) (chartAt (E n) x₀ (p v)) :=
        (hasFDerivAt_id _).sub (hasFDerivAt_const _ _) |>.congr_fderiv (by simp)
      exact (ac.L.symm.hasFDerivAt.comp (chartAt (E n) x₀ (p v)) hsub).congr_fderiv
        (ContinuousLinearMap.comp_id _)
    have h1 : fderiv ℝ ((fun q : E n => ac.L.symm (q - chartAt (E n) x₀ x₀)) ∘
          (chartAt (E n) x₀ ∘ p)) v w =
        fderiv ℝ (fun q : E n => ac.L.symm (q - chartAt (E n) x₀ x₀)) (chartAt (E n) x₀ (p v))
          (fderiv ℝ (chartAt (E n) x₀ ∘ p) v w) :=
      congrArg (fun T : E k →L[ℝ] E s × E c × E u => T w)
        (fderiv_comp v hfa.differentiableAt (hcd.differentiableAt one_ne_zero))
    have h2 : fderiv ℝ (fun q : E n => ac.L.symm (q - chartAt (E n) x₀ x₀)) (chartAt (E n) x₀ (p v))
          (fderiv ℝ (chartAt (E n) x₀ ∘ p) v w) =
        ac.L.symm (fderiv ℝ (chartAt (E n) x₀ ∘ p) v w) :=
      congrArg (fun T : E n →L[ℝ] E s × E c × E u => T (fderiv ℝ (chartAt (E n) x₀ ∘ p) v w))
        hfa.fderiv
    have h3 : fderiv ℝ (chartAt (E n) x₀ ∘ p) v w =
        (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) (chartAt (E n) x₀) (p v))
          ((mfderiv 𝓘(ℝ, E k) 𝓘(ℝ, E n) p v) w) :=
      congrArg (fun T : E k →L[ℝ] E n => T w) hfd
    exact h1.trans (h2.trans (congrArg ac.L.symm h3))
  -- Extract cs-graph g and cu-graph h via foliation_graph_exists
  have hcs_graph := foliation_graph_exists (n := n) (W₁ := E s × E c) (W₂ := E u)
    (by simp [Module.finrank_prod, E]) φ_cs ac.V₁ ac.A_cs ac.x₀_mem_V₁ ac.V₁_open
    (by simpa [φ_cs] using ac.V₁_sub) (by simp [φ_cs, ac.φ_x₀, assoc_cs])
    ac.norm_A_cs b_cs' hbcs'_src (hbcs'_tgt.symm ▸ hx₀_cs) (by
      intro z v hv
      have hpl := (hcs_pl b_cs hb_cs).2 (eu z)
      obtain ⟨hcd, hfd⟩ := hφ_comp hpl.1 v hv
      have hcd' : ContDiffAt ℝ 1 (fun u => φ_cs (b_cs' (u, z))) v :=
        assoc_cs.contDiff.contDiffAt.comp v hcd
      have hfd' : ∀ w : E (s + c), fderiv ℝ (fun u => φ_cs (b_cs' (u, z))) v w =
          assoc_cs (ac.L.symm ((mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) (chartAt (E n) x₀) (b_cs (v, eu z)))
            ((mfderiv 𝓘(ℝ, E (s + c)) 𝓘(ℝ, E n) (fun u => b_cs (u, eu z)) v) w))) := by
        intro w
        have hcomp := fderiv_comp v assoc_cs.differentiableAt (hcd.differentiableAt one_ne_zero)
        have h1 := congrArg (fun L : E (s + c) →L[ℝ] ((E s × E c) × E u) => L w) hcomp
        have h2 : ((fderiv ℝ (⇑assoc_cs) ((ac.φ ∘ fun v => b_cs (v, eu z)) v)).comp
            (fderiv ℝ (ac.φ ∘ fun v => b_cs (v, eu z)) v)) w =
            assoc_cs (fderiv ℝ (ac.φ ∘ fun v => b_cs (v, eu z)) v w) := by
          rw [ContinuousLinearMap.comp_apply, assoc_cs.hasFDerivAt.fderiv]; rfl
        exact h1.trans (h2.trans (congrArg assoc_cs (hfd w)))
      have hfd_fst : fderiv ℝ (fun u => (φ_cs (b_cs' (u, z))).1) v =
          (ContinuousLinearMap.fst ℝ (E s × E c) (E u)).comp
            (fderiv ℝ (fun u => φ_cs (b_cs' (u, z))) v) :=
        ((hcd'.differentiableAt one_ne_zero).hasFDerivAt.fst).fderiv
      have hslope : ∀ w : E (s + c), (fderiv ℝ (fun u => φ_cs (b_cs' (u, z))) v w).2 =
          ac.A_cs (b_cs' (v, z)) (fderiv ℝ (fun u => (φ_cs (b_cs' (u, z))).1) v w) := by
        intro w
        have hw_mem : mfderiv 𝓘(ℝ, E (s + c)) 𝓘(ℝ, E n) (fun u => b_cs (u, eu z)) v w ∈
            S (b_cs (v, eu z)) ⊔ C (b_cs (v, eu z)) := by
          rw [← hpl.2 v]; exact ⟨w, rfl⟩
        have hiff := (ac.mem_cs_iff (b_cs' (v, z)) hv _).mp hw_mem
        rw [hfd_fst, ContinuousLinearMap.comp_apply]
        change (fderiv ℝ (fun u => φ_cs (b_cs' (u, z))) v w).2 =
          ac.A_cs (b_cs' (v, z)) (fderiv ℝ (fun u => φ_cs (b_cs' (u, z))) v w).1
        rw [hfd' w]
        exact hiff
      have hinj_fst : Function.Injective (fderiv ℝ (fun u => (φ_cs (b_cs' (u, z))).1) v) := by
        intro w₁ w₂ heq
        have h0 : fderiv ℝ (fun u => (φ_cs (b_cs' (u, z))).1) v (w₁ - w₂) = 0 := by
          rw [map_sub, heq, sub_self]
        have h2 : (fderiv ℝ (fun u => φ_cs (b_cs' (u, z))) v (w₁ - w₂)).2 = 0 := by
          rw [hslope, h0, map_zero]
        have h1 : (fderiv ℝ (fun u => φ_cs (b_cs' (u, z))) v (w₁ - w₂)).1 = 0 := by
          rw [hfd_fst] at h0; exact h0
        have hall : fderiv ℝ (fun u => φ_cs (b_cs' (u, z))) v (w₁ - w₂) = 0 :=
          Prod.ext h1 h2
        rw [hfd' (w₁ - w₂)] at hall
        have hm0 : mfderiv 𝓘(ℝ, E (s + c)) 𝓘(ℝ, E n) (fun u => b_cs (u, eu z)) v (w₁ - w₂) = 0 := by
          have h0b := assoc_cs.injective (hall.trans (map_zero assoc_cs).symm)
          have h0c := ac.L.symm.injective (h0b.trans (map_zero ac.L.symm).symm)
          exact mfderiv_chartAt_injective (ac.φ_source ▸ ac.V₁_sub hv) (h0c.trans (map_zero _).symm)
        have hm_inj : Function.Injective
            (mfderiv 𝓘(ℝ, E (s + c)) 𝓘(ℝ, E n) (fun u => b_cs (u, eu z)) v).toLinearMap := by
          set T := (mfderiv 𝓘(ℝ, E (s + c)) 𝓘(ℝ, E n) (fun u => b_cs (u, eu z)) v).toLinearMap
          have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E (s + c)) v) :=
            inferInstanceAs (FiniteDimensional ℝ (E (s + c)))
          have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E n) (b_cs (v, eu z))) :=
            inferInstanceAs (FiniteDimensional ℝ (E n))
          have hrk := LinearMap.finrank_range_add_finrank_ker T
          have hdom : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E (s + c)) v) = s + c := by
            change Module.finrank ℝ (E (s + c)) = s + c; simp [E]
          have hran : Module.finrank ℝ (LinearMap.range T) = s + c := by
            rw [hpl.2 v, finrank_sup_disjoint_aux _ _ (hsplit _).1,
              finrank_invariantBundle_aux hS, finrank_invariantBundle_aux hC]
          have hker : Module.finrank ℝ (LinearMap.ker T) = 0 := by omega
          exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker)
        exact sub_eq_zero.mp (hm_inj (hm0.trans (map_zero _).symm))
      exact ⟨hcd', hinj_fst, hslope⟩)
  have hcu_graph := foliation_graph_exists (n := n) (W₁ := E c × E u) (W₂ := E s)
    (by simp [Module.finrank_prod, E]) φ_cu ac.V₁ ac.A_cu ac.x₀_mem_V₁ ac.V₁_open
    (by simpa [φ_cu] using ac.V₁_sub) (by simp [φ_cu, ac.φ_x₀, assoc_cu])
    ac.norm_A_cu b_cu' hbcu'_src (hbcu'_tgt.symm ▸ hx₀_cu) (by
      intro z v hv
      have hpl := (hcu_pl b_cu hb_cu).2 (es z)
      obtain ⟨hcd, hfd⟩ := hφ_comp hpl.1 v hv
      have hcd' : ContDiffAt ℝ 1 (fun u => φ_cu (b_cu' (u, z))) v :=
        assoc_cu.contDiff.contDiffAt.comp v hcd
      have hfd' : ∀ w : E (c + u), fderiv ℝ (fun u => φ_cu (b_cu' (u, z))) v w =
          assoc_cu (ac.L.symm ((mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) (chartAt (E n) x₀) (b_cu (v, es z)))
            ((mfderiv 𝓘(ℝ, E (c + u)) 𝓘(ℝ, E n) (fun u => b_cu (u, es z)) v) w))) := by
        intro w
        have hcomp := fderiv_comp v assoc_cu.differentiableAt (hcd.differentiableAt one_ne_zero)
        have h1 := congrArg (fun L : E (c + u) →L[ℝ] ((E c × E u) × E s) => L w) hcomp
        have h2 : ((fderiv ℝ (⇑assoc_cu) ((ac.φ ∘ fun v => b_cu (v, es z)) v)).comp
            (fderiv ℝ (ac.φ ∘ fun v => b_cu (v, es z)) v)) w =
            assoc_cu (fderiv ℝ (ac.φ ∘ fun v => b_cu (v, es z)) v w) := by
          rw [ContinuousLinearMap.comp_apply, assoc_cu.hasFDerivAt.fderiv]; rfl
        exact h1.trans (h2.trans (congrArg assoc_cu (hfd w)))
      have hfd_fst : fderiv ℝ (fun u => (φ_cu (b_cu' (u, z))).1) v =
          (ContinuousLinearMap.fst ℝ (E c × E u) (E s)).comp
            (fderiv ℝ (fun u => φ_cu (b_cu' (u, z))) v) :=
        ((hcd'.differentiableAt one_ne_zero).hasFDerivAt.fst).fderiv
      have hslope : ∀ w : E (c + u), (fderiv ℝ (fun u => φ_cu (b_cu' (u, z))) v w).2 =
          ac.A_cu (b_cu' (v, z)) (fderiv ℝ (fun u => (φ_cu (b_cu' (u, z))).1) v w) := by
        intro w
        have hw_mem : mfderiv 𝓘(ℝ, E (c + u)) 𝓘(ℝ, E n) (fun u => b_cu (u, es z)) v w ∈
            C (b_cu (v, es z)) ⊔ U (b_cu (v, es z)) := by
          rw [← hpl.2 v]; exact ⟨w, rfl⟩
        have hiff := (ac.mem_cu_iff (b_cu' (v, z)) hv _).mp hw_mem
        rw [hfd_fst, ContinuousLinearMap.comp_apply]
        change (fderiv ℝ (fun u => φ_cu (b_cu' (u, z))) v w).2 =
          ac.A_cu (b_cu' (v, z)) (fderiv ℝ (fun u => φ_cu (b_cu' (u, z))) v w).1
        rw [hfd' w]
        exact hiff
      have hinj_fst : Function.Injective (fderiv ℝ (fun u => (φ_cu (b_cu' (u, z))).1) v) := by
        intro w₁ w₂ heq
        have h0 : fderiv ℝ (fun u => (φ_cu (b_cu' (u, z))).1) v (w₁ - w₂) = 0 := by
          rw [map_sub, heq, sub_self]
        have h2 : (fderiv ℝ (fun u => φ_cu (b_cu' (u, z))) v (w₁ - w₂)).2 = 0 := by
          rw [hslope, h0, map_zero]
        have h1 : (fderiv ℝ (fun u => φ_cu (b_cu' (u, z))) v (w₁ - w₂)).1 = 0 := by
          rw [hfd_fst] at h0; exact h0
        have hall : fderiv ℝ (fun u => φ_cu (b_cu' (u, z))) v (w₁ - w₂) = 0 :=
          Prod.ext h1 h2
        rw [hfd' (w₁ - w₂)] at hall
        have hm0 : mfderiv 𝓘(ℝ, E (c + u)) 𝓘(ℝ, E n) (fun u => b_cu (u, es z)) v (w₁ - w₂) = 0 := by
          have h0b := assoc_cu.injective (hall.trans (map_zero assoc_cu).symm)
          have h0c := ac.L.symm.injective (h0b.trans (map_zero ac.L.symm).symm)
          exact mfderiv_chartAt_injective (ac.φ_source ▸ ac.V₁_sub hv) (h0c.trans (map_zero _).symm)
        have hm_inj : Function.Injective
            (mfderiv 𝓘(ℝ, E (c + u)) 𝓘(ℝ, E n) (fun u => b_cu (u, es z)) v).toLinearMap := by
          set T := (mfderiv 𝓘(ℝ, E (c + u)) 𝓘(ℝ, E n) (fun u => b_cu (u, es z)) v).toLinearMap
          have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E (c + u)) v) :=
            inferInstanceAs (FiniteDimensional ℝ (E (c + u)))
          have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E n) (b_cu (v, es z))) :=
            inferInstanceAs (FiniteDimensional ℝ (E n))
          have hrk := LinearMap.finrank_range_add_finrank_ker T
          have hdom : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E (c + u)) v) = c + u := by
            change Module.finrank ℝ (E (c + u)) = c + u; simp [E]
          have hran : Module.finrank ℝ (LinearMap.range T) = c + u := by
            rw [hpl.2 v, finrank_sup_disjoint_aux _ _ (disjoint_CU_aux (hsplit _)),
              finrank_invariantBundle_aux hC, finrank_invariantBundle_aux hU]
          have hker : Module.finrank ℝ (LinearMap.ker T) = 0 := by omega
          exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker)
        exact sub_eq_zero.mp (hm_inj (hm0.trans (map_zero _).symm))
      exact ⟨hcd', hinj_fst, hslope⟩)
  obtain ⟨r_g, δ_u, W_g, g, hrg, hδu, hWgo, hx₀Wg, hWgsub, hg0, hg_cont, hg_all, hg_uniq⟩ := hcs_graph
  obtain ⟨r_h, δ_s, W_h, h, hrh, hδs, hWho, hx₀Wh, hWhsub, hh0, hh_cont, hh_all, hh_uniq⟩ := hcu_graph
  -- Intersect graphs g and h via contraction_graph_intersection
  let z₀_u : E u := (b_cs'.symm x₀).2
  let z₀_s : E s := (b_cu'.symm x₀).2
  obtain ⟨r_box, r_c, δ_s', δ_u', sStar, uStar, hr_box, hr_c, hδs', hδu',
      hr_box_g, hr_box_h, hr_c_le, hδs'_le, hδu'_le, h0_s, h0_u,
      hmem_balls, huniq, hjoint_cont, hC1⟩ :=
    contraction_graph_intersection hrg hrh hδu hδs g h hg0 hh0 hg_cont hh_cont
      (fun z hz => (hg_all z hz).1) (fun z hz => (hh_all z hz).1)
      (fun z hz y hy => by
        rw [(hg_all z hz).2.1 y hy |>.2.2.2]
        exact ac.norm_A_cs _ ((hg_all z hz).2.1 y hy).2.1.1)
      (fun z hz y hy => by
        rw [(hh_all z hz).2.1 y hy |>.2.2.2]
        exact ac.norm_A_cu _ ((hh_all z hz).2.1 y hy).2.1.1)
      (fun z hz => (hg_all z hz).2.2) (fun z hz => (hh_all z hz).2.2)
  -- Local map F_loc(x_c, z_s, z_u) = ac.φ.symm (sStar, x_c, uStar)
  let F_loc : E c × E s × E u → M :=
    fun p => ac.φ.symm (sStar p.1 p.2.1 p.2.2, p.1, uStar p.1 p.2.1 p.2.2)
  let D_big : Set (E c × E s × E u) := ball 0 r_c ×ˢ ball z₀_s δ_s' ×ˢ ball z₀_u δ_u'
  have hF_loc_in_tgt : ∀ p ∈ D_big,
      (sStar p.1 p.2.1 p.2.2, p.1, uStar p.1 p.2.1 p.2.2) ∈ ac.φ.target ∧
      F_loc p ∈ ac.V₁ ∩ b_cs'.target ∩ b_cu'.target ∧
      (b_cs'.symm (F_loc p)).2 = p.2.2 ∧
      (b_cu'.symm (F_loc p)).2 = p.2.1 := by
    rintro ⟨xc, zs, zu⟩ ⟨hxc, hzs, hzu⟩
    have hmb := hmem_balls xc hxc zs hzs zu hzu
    have hzu0 : zu ∈ ball z₀_u δ_u := Metric.ball_subset_ball hδu'_le hzu
    have hzs0 : zs ∈ ball z₀_s δ_s := Metric.ball_subset_ball hδs'_le hzs
    have hsc_in : (sStar xc zs zu, xc) ∈ ball (0 : E s × E c) r_g := by
      rw [mem_ball_zero_iff, Prod.norm_def]; dsimp only
      exact max_lt (lt_of_lt_of_le (by simpa [mem_ball_zero_iff] using hmb.1) (by linarith))
        (lt_of_lt_of_le (by simpa [mem_ball_zero_iff] using hxc) (by linarith))
    have hcu_in : (xc, uStar xc zs zu) ∈ ball (0 : E c × E u) r_h := by
      rw [mem_ball_zero_iff, Prod.norm_def]; dsimp only
      exact max_lt (lt_of_lt_of_le (by simpa [mem_ball_zero_iff] using hxc) (by linarith))
        (lt_of_lt_of_le (by simpa [mem_ball_zero_iff] using hmb.2.1) (by linarith))
    have hgp := (hg_all zu hzu0).2.1 (sStar xc zs zu, xc) hsc_in
    have hhp := (hh_all zs hzs0).2.1 (xc, uStar xc zs zu) hcu_in
    have hφcs_symm : φ_cs.symm ((sStar xc zs zu, xc), g zu (sStar xc zs zu, xc)) =
        F_loc (xc, zs, zu) := by
      change ac.φ.symm (assoc_cs.symm ((sStar xc zs zu, xc), g zu (sStar xc zs zu, xc))) = _
      rw [← hmb.2.2.2]; rfl
    have hφcu_symm : φ_cu.symm ((xc, uStar xc zs zu), h zs (xc, uStar xc zs zu)) =
        F_loc (xc, zs, zu) := by
      change ac.φ.symm (assoc_cu.symm ((xc, uStar xc zs zu), h zs (xc, uStar xc zs zu))) = _
      rw [← hmb.2.2.1]; rfl
    have htgt : (sStar xc zs zu, xc, uStar xc zs zu) ∈ ac.φ.target := by
      have h1 : ((sStar xc zs zu, xc), uStar xc zs zu) ∈ φ_cs.target := hmb.2.2.2 ▸ hgp.1
      exact h1
    refine ⟨htgt, ?_, ?_, ?_⟩
    · refine ⟨⟨?_, ?_⟩, ?_⟩
      · exact hφcs_symm ▸ hgp.2.1.1
      · exact hφcs_symm ▸ hgp.2.1.2
      · exact hφcu_symm ▸ hhp.2.1.2
    · exact hφcs_symm ▸ hgp.2.2.1
    · exact hφcu_symm ▸ hhp.2.2.1
  have hF_loc_cont : ContinuousOn F_loc D_big :=
    ac.φ.continuousOn_symm.comp hjoint_cont fun p hp => (hF_loc_in_tgt p hp).1
  have hF_loc_0 : F_loc (0, z₀_s, z₀_u) = x₀ := by
    dsimp only [F_loc]
    rw [h0_s, h0_u, ← ac.φ_x₀]
    exact ac.φ.left_inv (ac.V₁_sub ac.x₀_mem_V₁)
  -- Open neighborhood W_open ⊆ W_g ∩ W_h where φ(x) ∈ ball r_box × ball r_c × ball r_box
  let W_open : Set M := W_g ∩ W_h ∩ ac.φ ⁻¹' (ball 0 r_box ×ˢ ball 0 r_c ×ˢ ball 0 r_box)
  have hW_open_o : IsOpen W_open := by
    have h1 : IsOpen (W_g ∩ W_h) := hWgo.inter hWho
    have h2 : IsOpen (ball (0 : E s) r_box ×ˢ ball (0 : E c) r_c ×ˢ ball (0 : E u) r_box) :=
      isOpen_ball.prod (isOpen_ball.prod isOpen_ball)
    have hsub : W_g ∩ W_h ⊆ ac.φ.source := fun x hx => ac.V₁_sub (hWgsub hx.1).1
    exact (ac.φ.continuousOn.mono hsub).isOpen_inter_preimage h1 h2
  have hx₀_W_open : x₀ ∈ W_open :=
    ⟨⟨hx₀Wg, hx₀Wh⟩, by simp [ac.φ_x₀, mem_ball_self hr_box, mem_ball_self hr_c]⟩
  -- Shrink radii r_c1, δ_s1, δ_u1 so F_loc maps ball r_c1 × ball δ_s1 × ball δ_u1 into W_open
  have hnhds_0 : F_loc ⁻¹' W_open ∈ 𝓝 (0, z₀_s, z₀_u) :=
    (hF_loc_cont.continuousAt ((isOpen_ball.prod (isOpen_ball.prod isOpen_ball)).mem_nhds
      ⟨mem_ball_self hr_c, mem_ball_self hδs', mem_ball_self hδu'⟩)).preimage_mem_nhds
      (hW_open_o.mem_nhds (hF_loc_0.symm ▸ hx₀_W_open))
  obtain ⟨η, hη, hη_sub⟩ := Metric.mem_nhds_iff.mp hnhds_0
  let r_c1 : ℝ := min r_c η
  let δ_s1 : ℝ := min δ_s' η
  let δ_u1 : ℝ := min δ_u' η
  have hr_c1 : 0 < r_c1 := lt_min hr_c hη
  have hδ_s1 : 0 < δ_s1 := lt_min hδs' hη
  have hδ_u1 : 0 < δ_u1 := lt_min hδu' hη
  let D_small : Set (E c × E s × E u) := ball 0 r_c1 ×ˢ ball z₀_s δ_s1 ×ˢ ball z₀_u δ_u1
  have hD_sub : D_small ⊆ D_big :=
    Set.prod_mono (Metric.ball_subset_ball (min_le_left _ _))
      (Set.prod_mono (Metric.ball_subset_ball (min_le_left _ _))
        (Metric.ball_subset_ball (min_le_left _ _)))
  have hF_loc_W : ∀ p ∈ D_small, F_loc p ∈ W_open := by
    rintro ⟨xc, zs, zu⟩ ⟨hxc, hzs, hzu⟩
    apply hη_sub
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
    have hxc' : dist xc 0 < r_c1 := Metric.mem_ball.mp hxc
    have hzs' : dist zs z₀_s < δ_s1 := Metric.mem_ball.mp hzs
    have hzu' : dist zu z₀_u < δ_u1 := Metric.mem_ball.mp hzu
    exact max_lt (lt_of_lt_of_le hxc' (min_le_right r_c η))
      (max_lt (lt_of_lt_of_le hzs' (min_le_right δ_s' η))
        (lt_of_lt_of_le hzu' (min_le_right δ_u' η)))
  -- Explicit inverse G_loc(x) = ((ac.φ x).2.1, (b_cu'.symm x).2, (b_cs'.symm x).2) on open U_box
  let G_loc : M → E c × E s × E u :=
    fun x => ((ac.φ x).2.1, (b_cu'.symm x).2, (b_cs'.symm x).2)
  have hG_loc_cont : ContinuousOn G_loc W_open := by
    have h1 : ContinuousOn (fun x => (ac.φ x).2.1) W_open :=
      (continuous_fst.comp continuous_snd).comp_continuousOn
        (ac.φ.continuousOn.mono fun x hx => ac.V₁_sub (hWgsub hx.1.1).1)
    have h2 : ContinuousOn (fun x => (b_cu'.symm x).2) W_open :=
      continuous_snd.comp_continuousOn
        (b_cu'.continuousOn_symm.mono fun x hx => (hWhsub hx.1.2).2)
    have h3 : ContinuousOn (fun x => (b_cs'.symm x).2) W_open :=
      continuous_snd.comp_continuousOn
        (b_cs'.continuousOn_symm.mono fun x hx => (hWgsub hx.1.1).2)
    exact h1.prodMk (h2.prodMk h3)
  let U_box : Set M := W_open ∩ G_loc ⁻¹' D_small
  have hU_box_open : IsOpen U_box :=
    hG_loc_cont.isOpen_inter_preimage hW_open_o (isOpen_ball.prod (isOpen_ball.prod isOpen_ball))
  have hG_F : ∀ p ∈ D_small, G_loc (F_loc p) = p := by
    intro p hp
    have hlt := hF_loc_in_tgt p (hD_sub hp)
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change (ac.φ (ac.φ.symm _)).2.1 = p.1
      rw [ac.φ.right_inv hlt.1]
    · exact hlt.2.2.2
    · exact hlt.2.2.1
  have hF_G : ∀ x ∈ U_box, F_loc (G_loc x) = x := by
    intro x ⟨hxW, hxD⟩
    have hxD_big := hD_sub hxD
    have hφx := hxW.2
    have hxc : (ac.φ x).2.1 ∈ ball (0 : E c) r_c := hxD_big.1
    have hzs : (b_cu'.symm x).2 ∈ ball z₀_s δ_s' := hxD_big.2.1
    have hzu : (b_cs'.symm x).2 ∈ ball z₀_u δ_u' := hxD_big.2.2
    have hxs_b : (ac.φ x).1 ∈ ball (0 : E s) r_box := hφx.1
    have hxu_b : (ac.φ x).2.2 ∈ ball (0 : E u) r_box := hφx.2.2
    have hsc_rg : (φ_cs x).1 ∈ ball (0 : E s × E c) r_g := by
      change ((ac.φ x).1, (ac.φ x).2.1) ∈ ball 0 r_g
      rw [mem_ball_zero_iff, Prod.norm_def]; dsimp only
      exact max_lt (lt_of_lt_of_le (by simpa [mem_ball_zero_iff] using hxs_b) (by linarith))
        (lt_of_lt_of_le (by simpa [mem_ball_zero_iff] using hxc) (by linarith))
    have hcu_rh : (φ_cu x).1 ∈ ball (0 : E c × E u) r_h := by
      change ((ac.φ x).2.1, (ac.φ x).2.2) ∈ ball 0 r_h
      rw [mem_ball_zero_iff, Prod.norm_def]; dsimp only
      exact max_lt (lt_of_lt_of_le (by simpa [mem_ball_zero_iff] using hxc) (by linarith))
        (lt_of_lt_of_le (by simpa [mem_ball_zero_iff] using hxu_b) (by linarith))
    have heq_u : (ac.φ x).2.2 = g (b_cs'.symm x).2 ((ac.φ x).1, (ac.φ x).2.1) :=
      hg_uniq x hxW.1.1 hsc_rg (Metric.ball_subset_ball hδu'_le hzu)
    have heq_s : (ac.φ x).1 = h (b_cu'.symm x).2 ((ac.φ x).2.1, (ac.φ x).2.2) :=
      hh_uniq x hxW.1.2 hcu_rh (Metric.ball_subset_ball hδs'_le hzs)
    have hun := huniq _ hxc _ hzs _ hzu _ (ball_subset_closedBall hxs_b)
      _ (ball_subset_closedBall hxu_b) heq_s heq_u
    dsimp only [F_loc, G_loc]
    rw [← hun.1, ← hun.2]
    exact ac.φ.left_inv (ac.V₁_sub (hWgsub hxW.1.1).1)
  -- Build OpenPartialHomeomorph D_small → U_box, then reparametrize domain to univ = E c × E (n - c)
  let box_small : OpenPartialHomeomorph (E c × E s × E u) M :=
    { toFun := F_loc
      invFun := G_loc
      source := D_small
      target := U_box
      map_source' := fun p hp => ⟨hF_loc_W p hp, show G_loc (F_loc p) ∈ D_small by rw [hG_F p hp]; exact hp⟩
      map_target' := fun x hx => hx.2
      left_inv' := hG_F
      right_inv' := hF_G
      open_source := isOpen_ball.prod (isOpen_ball.prod isOpen_ball)
      open_target := hU_box_open
      continuousOn_toFun := hF_loc_cont.mono hD_sub
      continuousOn_invFun := hG_loc_cont.mono inter_subset_left }
  -- Domain OpenPartialHomeomorph param : E c × E (n - c) → D_small
  let hsplitE : E (n - c) ≃ₜ E s × E u := splitEHomeo hdim
  let param : OpenPartialHomeomorph (E c × E (n - c)) (E c × E s × E u) :=
    { toFun := fun p =>
        (radialToBall r_c1 p.1,
          z₀_s + radialToBall δ_s1 (hsplitE p.2).1,
          z₀_u + radialToBall δ_u1 (hsplitE p.2).2)
      invFun := fun q =>
        (radialFromBall r_c1 q.1,
          hsplitE.symm (radialFromBall δ_s1 (q.2.1 - z₀_s), radialFromBall δ_u1 (q.2.2 - z₀_u)))
      source := univ
      target := D_small
      map_source' := fun p _ => by
        refine ⟨radialToBall_mem_ball hr_c1 p.1, ?_, ?_⟩
        · simpa [Metric.mem_ball, dist_eq_norm] using radialToBall_mem_ball hδ_s1 (hsplitE p.2).1
        · simpa [Metric.mem_ball, dist_eq_norm] using radialToBall_mem_ball hδ_u1 (hsplitE p.2).2
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun p _ => by
        refine Prod.ext ?_ ?_
        · exact radialFromBall_radialToBall hr_c1 p.1
        · simp only [add_sub_cancel_left, radialFromBall_radialToBall hδ_s1,
            radialFromBall_radialToBall hδ_u1, Prod.mk.eta, Homeomorph.symm_apply_apply]
      right_inv' := fun q hq => by
        have hqs : q.2.1 - z₀_s ∈ ball (0 : E s) δ_s1 := by
          simpa [Metric.mem_ball, dist_eq_norm] using hq.2.1
        have hqu : q.2.2 - z₀_u ∈ ball (0 : E u) δ_u1 := by
          simpa [Metric.mem_ball, dist_eq_norm] using hq.2.2
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · exact radialToBall_radialFromBall hr_c1 hq.1
        · simp only [Homeomorph.apply_symm_apply, radialToBall_radialFromBall hδ_s1 hqs, add_sub_cancel]
        · simp only [Homeomorph.apply_symm_apply, radialToBall_radialFromBall hδ_u1 hqu, add_sub_cancel]
      open_source := isOpen_univ
      open_target := isOpen_ball.prod (isOpen_ball.prod isOpen_ball)
      continuousOn_toFun := by
        refine ((contDiff_radialToBall r_c1).continuous.comp continuous_fst).continuousOn.prodMk ?_
        exact ((continuous_const.add ((contDiff_radialToBall δ_s1).continuous.comp
          (continuous_fst.comp (hsplitE.continuous.comp continuous_snd)))).prodMk
          (continuous_const.add ((contDiff_radialToBall δ_u1).continuous.comp
            (continuous_snd.comp (hsplitE.continuous.comp continuous_snd))))).continuousOn
      continuousOn_invFun := by
        have h1 : ContinuousOn (fun q : E c × E s × E u => radialFromBall r_c1 q.1) D_small :=
          fun q hq => ((contDiffAt_radialFromBall hq.1).continuousAt.comp continuous_fst.continuousAt).continuousWithinAt
        have h2 : ContinuousOn (fun q : E c × E s × E u => radialFromBall δ_s1 (q.2.1 - z₀_s)) D_small := by
          intro q hq
          have hqs : q.2.1 - z₀_s ∈ ball (0 : E s) δ_s1 := by
            simpa [Metric.mem_ball, dist_eq_norm] using hq.2.1
          exact ((contDiffAt_radialFromBall hqs).continuousAt.comp
            (f := fun q : E c × E s × E u => q.2.1 - z₀_s)
            ((continuous_fst.comp continuous_snd).sub continuous_const).continuousAt).continuousWithinAt
        have h3 : ContinuousOn (fun q : E c × E s × E u => radialFromBall δ_u1 (q.2.2 - z₀_u)) D_small := by
          intro q hq
          have hqu : q.2.2 - z₀_u ∈ ball (0 : E u) δ_u1 := by
            simpa [Metric.mem_ball, dist_eq_norm] using hq.2.2
          exact ((contDiffAt_radialFromBall hqu).continuousAt.comp
            (f := fun q : E c × E s × E u => q.2.2 - z₀_u)
            ((continuous_snd.comp continuous_snd).sub continuous_const).continuousAt).continuousWithinAt
        exact h1.prodMk (hsplitE.symm.continuous.comp_continuousOn (h2.prodMk h3)) }
  let box : OpenPartialHomeomorph (E c × E (n - c)) M := param.trans box_small
  have hbox_src : box.source = univ := by
    ext p
    simp only [box, OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage, mem_univ,
      iff_true]
    exact ⟨mem_univ p, param.map_source (mem_univ p)⟩
  have hbox_tgt : box.target = U_box := by
    ext x
    simp only [box, OpenPartialHomeomorph.trans_target, mem_inter_iff, mem_preimage]
    exact ⟨fun h => h.1, fun h => ⟨h, box_small.map_target h⟩⟩
  have hx₀_Ubox : x₀ ∈ U_box := by
    refine ⟨hx₀_W_open, ?_, ?_, ?_⟩
    · simp [G_loc, ac.φ_x₀, mem_ball_self hr_c1]
    · simp [G_loc, z₀_s, mem_ball_self hδ_s1]
    · simp [G_loc, z₀_u, mem_ball_self hδ_u1]
  -- Check C^1 plaques and tangent space = C
  have hplaque_props : ∀ z : E (n - c),
      ContMDiff 𝓘(ℝ, E c) 𝓘(ℝ, E n) 1 (fun v : E c => box (v, z)) ∧
      ∀ v : E c,
        LinearMap.range (mfderiv 𝓘(ℝ, E c) 𝓘(ℝ, E n) (fun w : E c => box (w, z)) v).toLinearMap =
          C (box (v, z)) := by
    intro z
    let zs : E s := z₀_s + radialToBall δ_s1 (hsplitE z).1
    let zu : E u := z₀_u + radialToBall δ_u1 (hsplitE z).2
    have hzs1 : zs ∈ ball z₀_s δ_s1 := by
      rw [Metric.mem_ball, dist_eq_norm]
      dsimp only [zs]
      rw [add_sub_cancel_left]
      exact mem_ball_zero_iff.mp (radialToBall_mem_ball hδ_s1 (hsplitE z).1)
    have hzu1 : zu ∈ ball z₀_u δ_u1 := by
      rw [Metric.mem_ball, dist_eq_norm]
      dsimp only [zu]
      rw [add_sub_cancel_left]
      exact mem_ball_zero_iff.mp (radialToBall_mem_ball hδ_u1 (hsplitE z).2)
    have hzs : zs ∈ ball z₀_s δ_s' := Metric.ball_subset_ball (min_le_left δ_s' η) hzs1
    have hzu : zu ∈ ball z₀_u δ_u' := Metric.ball_subset_ball (min_le_left δ_u' η) hzu1
    have hzs0 : zs ∈ ball z₀_s δ_s := Metric.ball_subset_ball hδs'_le hzs
    have hzu0 : zu ∈ ball z₀_u δ_u := Metric.ball_subset_ball hδu'_le hzu
    let γ : E c → E s × E c × E u := fun xc => (sStar xc zs zu, xc, uStar xc zs zu)
    let q : E c → E n := fun v => ac.L (γ (radialToBall r_c1 v)) + chartAt (E n) x₀ x₀
    have hbox_eq : (fun v : E c => box (v, z)) = (chartAt (E n) x₀).symm ∘ q := by
      funext v
      change F_loc (radialToBall r_c1 v, zs, zu) = _
      exact ac.φ_symm_def (γ (radialToBall r_c1 v))
    have hq_at : ∀ v : E c, ContDiffAt ℝ 1 q v ∧ q v ∈ (chartAt (E n) x₀).target ∧
        (∀ w : E c,
          ac.L.symm (fderiv ℝ q v w) = fderiv ℝ γ (radialToBall r_c1 v) (fderiv ℝ (radialToBall r_c1) v w)) := by
      intro v
      have hrv : radialToBall r_c1 v ∈ ball (0 : E c) r_c :=
        Metric.ball_subset_ball (min_le_left _ _) (radialToBall_mem_ball hr_c1 v)
      have hγ_at : ContDiffAt ℝ 1 γ (radialToBall r_c1 v) :=
        (hC1 zs hzs zu hzu).1.contDiffAt (isOpen_ball.mem_nhds hrv)
      have hrad_at : ContDiffAt ℝ 1 (radialToBall r_c1) v := (contDiff_radialToBall r_c1).contDiffAt
      have hcomp_cd : ContDiffAt ℝ 1 (γ ∘ radialToBall r_c1) v := hγ_at.comp v hrad_at
      have hq_cd : ContDiffAt ℝ 1 q v :=
        (ac.L.contDiff.contDiffAt.comp v hcomp_cd).add contDiffAt_const
      have hφ_tgt : γ (radialToBall r_c1 v) ∈ ac.φ.target :=
        (hF_loc_in_tgt (radialToBall r_c1 v, zs, zu) ⟨hrv, hzs, hzu⟩).1
      have hq_tgt : q v ∈ (chartAt (E n) x₀).target := by
        have hmem_src : ac.φ.symm (γ (radialToBall r_c1 v)) ∈ ac.φ.source := ac.φ.map_target hφ_tgt
        rw [ac.φ_source] at hmem_src
        have hright : chartAt (E n) x₀ (ac.φ.symm (γ (radialToBall r_c1 v))) = q v := by
          have h1 := ac.φ.right_inv hφ_tgt
          rw [ac.φ_def] at h1
          have h2 := congrArg ac.L h1
          rw [ac.L.apply_symm_apply] at h2
          exact eq_add_of_sub_eq h2
        rw [← hright]
        exact (chartAt (E n) x₀).map_source hmem_src
      refine ⟨hq_cd, hq_tgt, fun w => ?_⟩
      have hda_rad : DifferentiableAt ℝ (radialToBall r_c1) v := hrad_at.differentiableAt one_ne_zero
      have hda_γ : DifferentiableAt ℝ γ (radialToBall r_c1 v) := hγ_at.differentiableAt one_ne_zero
      have hda_comp : DifferentiableAt ℝ (γ ∘ radialToBall r_c1) v := hda_γ.comp v hda_rad
      have hfd_q : fderiv ℝ q v = ac.L.toContinuousLinearMap.comp
          ((fderiv ℝ γ (radialToBall r_c1 v)).comp (fderiv ℝ (radialToBall r_c1) v)) := by
        have h1 : HasFDerivAt q (ac.L.toContinuousLinearMap.comp (fderiv ℝ (γ ∘ radialToBall r_c1) v)) v :=
          (ac.L.hasFDerivAt.comp v hda_comp.hasFDerivAt).add_const (chartAt (E n) x₀ x₀)
        rw [h1.fderiv, fderiv_comp v hda_γ hda_rad]
      rw [hfd_q]
      change ac.L.symm (ac.L (fderiv ℝ γ (radialToBall r_c1 v) (fderiv ℝ (radialToBall r_c1) v w))) = _
      exact ac.L.symm_apply_apply _
    refine ⟨fun v => (by rw [hbox_eq]; exact (chart_symm_comp_contMDiffAt (hq_at v).1 (hq_at v).2.1).1), fun v => ?_⟩
    have hrv : radialToBall r_c1 v ∈ ball (0 : E c) r_c :=
      Metric.ball_subset_ball (min_le_left _ _) (radialToBall_mem_ball hr_c1 v)
    have hyV₁ : box (v, z) ∈ ac.V₁ :=
      (hF_loc_in_tgt (radialToBall r_c1 v, zs, zu) ⟨hrv, hzs, hzu⟩).2.1.1.1
    have hderiv := (chart_symm_comp_contMDiffAt (hq_at v).1 (hq_at v).2.1).2
    have hderiv_box : ∀ w : E c,
        (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) (chartAt (E n) x₀) (box (v, z)))
          (mfderiv 𝓘(ℝ, E c) 𝓘(ℝ, E n) (fun u : E c => box (u, z)) v w) = fderiv ℝ q v w := by
      have hgen : ∀ (p : E c → M), p = (chartAt (E n) x₀).symm ∘ q →
          ∀ w : E c,
            (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) (chartAt (E n) x₀) (p v))
              (mfderiv 𝓘(ℝ, E c) 𝓘(ℝ, E n) p v w) = fderiv ℝ q v w := by
        rintro p rfl w; exact hderiv w
      exact hgen (fun u : E c => box (u, z)) hbox_eq
    -- Show range ≤ C (box (v, z)) and finrank (range) = c = finrank (C (box (v, z)))
    let T := (mfderiv 𝓘(ℝ, E c) 𝓘(ℝ, E n) (fun w : E c => box (w, z)) v).toLinearMap
    have hle : LinearMap.range T ≤ C (box (v, z)) := by
      rintro _ ⟨w, rfl⟩
      rw [← cs_inf_cu_eq_c_aux (hsplit (box (v, z)))]
      have hw_img : ac.L.symm (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) (chartAt (E n) x₀) (box (v, z)) (T w)) =
          fderiv ℝ γ (radialToBall r_c1 v) (fderiv ℝ (radialToBall r_c1) v w) :=
        (congrArg ac.L.symm (hderiv_box w)).trans ((hq_at v).2.2 w)
      have hmb := hmem_balls (radialToBall r_c1 v) hrv zs hzs zu hzu
      have hsc_rg : (sStar (radialToBall r_c1 v) zs zu, radialToBall r_c1 v) ∈ ball (0 : E s × E c) r_g := by
        rw [mem_ball_zero_iff, Prod.norm_def]; dsimp only
        exact max_lt (lt_of_lt_of_le (by simpa [mem_ball_zero_iff] using hmb.1) (by linarith))
          (lt_of_lt_of_le (by simpa [mem_ball_zero_iff] using hrv) (by linarith))
      have hcu_rh : (radialToBall r_c1 v, uStar (radialToBall r_c1 v) zs zu) ∈ ball (0 : E c × E u) r_h := by
        rw [mem_ball_zero_iff, Prod.norm_def]; dsimp only
        exact max_lt (lt_of_lt_of_le (by simpa [mem_ball_zero_iff] using hrv) (by linarith))
          (lt_of_lt_of_le (by simpa [mem_ball_zero_iff] using hmb.2.1) (by linarith))
      have hC1w := (hC1 zs hzs zu hzu).2 (radialToBall r_c1 v) hrv (fderiv ℝ (radialToBall r_c1) v w)
      have hfd_g := (hg_all zu hzu0).2.1 _ hsc_rg |>.2.2.2
      have hfd_h := (hh_all zs hzs0).2.1 _ hcu_rh |>.2.2.2
      have hsymm_g : φ_cs.symm ((sStar (radialToBall r_c1 v) zs zu, radialToBall r_c1 v),
          g zu (sStar (radialToBall r_c1 v) zs zu, radialToBall r_c1 v)) = box (v, z) := by
        change ac.φ.symm (assoc_cs.symm ((sStar (radialToBall r_c1 v) zs zu, radialToBall r_c1 v),
          g zu (sStar (radialToBall r_c1 v) zs zu, radialToBall r_c1 v))) = F_loc (radialToBall r_c1 v, zs, zu)
        rw [← hmb.2.2.2]; rfl
      have hsymm_h : φ_cu.symm ((radialToBall r_c1 v, uStar (radialToBall r_c1 v) zs zu),
          h zs (radialToBall r_c1 v, uStar (radialToBall r_c1 v) zs zu)) = box (v, z) := by
        change ac.φ.symm (assoc_cu.symm ((radialToBall r_c1 v, uStar (radialToBall r_c1 v) zs zu),
          h zs (radialToBall r_c1 v, uStar (radialToBall r_c1 v) zs zu))) = F_loc (radialToBall r_c1 v, zs, zu)
        rw [← hmb.2.2.1]; rfl
      refine ⟨(ac.mem_cs_iff (box (v, z)) hyV₁ (T w)).mpr ?_,
        (ac.mem_cu_iff (box (v, z)) hyV₁ (T w)).mpr ?_⟩
      · refine (congrArg (fun p : E s × E c × E u => p.2.2) hw_img).trans ?_
        rw [hC1w.2.2, hfd_g, hsymm_g]
        exact congrArg (ac.A_cs (box (v, z)))
          (congrArg (fun p : E s × E c × E u => (p.1, p.2.1)) hw_img.symm)
      · refine (congrArg (fun p : E s × E c × E u => p.1) hw_img).trans ?_
        rw [hC1w.2.1, hfd_h, hsymm_h]
        exact congrArg (ac.A_cu (box (v, z)))
          (congrArg (fun p : E s × E c × E u => (p.2.1, p.2.2)) hw_img.symm)
    have hT_inj : Function.Injective T := by
      intro w₁ w₂ heq
      have hsub : T (w₁ - w₂) = 0 := by rw [map_sub, heq, sub_self]
      have hw_img : fderiv ℝ γ (radialToBall r_c1 v) (fderiv ℝ (radialToBall r_c1) v (w₁ - w₂)) = 0 := by
        have h1 : mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) (chartAt (E n) x₀) (box (v, z)) (T (w₁ - w₂)) =
            fderiv ℝ q v (w₁ - w₂) := hderiv_box (w₁ - w₂)
        rw [hsub, map_zero] at h1
        have h1' : fderiv ℝ q v (w₁ - w₂) = (0 : E n) := h1.symm
        exact ((hq_at v).2.2 (w₁ - w₂)).symm.trans (by rw [h1', map_zero])
      have hC1w := (hC1 zs hzs zu hzu).2 (radialToBall r_c1 v) hrv (fderiv ℝ (radialToBall r_c1) v (w₁ - w₂))
      have hrad0 : fderiv ℝ (radialToBall r_c1) v (w₁ - w₂) = 0 := by
        rw [← hC1w.1, hw_img]; rfl
      have hrad_inj : Function.Injective (fderiv ℝ (radialToBall r_c1) v).toLinearMap :=
        LinearMap.injective_iff_surjective.mpr (fderiv_radialToBall_surjective hr_c1 v)
      have hdiff0 : (w₁ - w₂ : E c) = 0 :=
        hrad_inj (hrad0.trans (map_zero (fderiv ℝ (radialToBall r_c1) v).toLinearMap).symm)
      exact sub_eq_zero.mp hdiff0
    have hfin_ran : Module.finrank ℝ (LinearMap.range T) = Module.finrank ℝ (C (box (v, z))) := by
      have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E c) v) := inferInstanceAs (FiniteDimensional ℝ (E c))
      rw [LinearMap.finrank_range_of_inj hT_inj, finrank_invariantBundle_aux hC]
      change Module.finrank ℝ (E c) = c
      simp [E]
    have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E n) (box (v, z))) :=
      inferInstanceAs (FiniteDimensional ℝ (E n))
    exact Submodule.eq_of_le_of_finrank_eq hle hfin_ran
  -- Transverse coordinate equivalence
  have htrans_iff : ∀ x ∈ box.target, ∀ y ∈ box.target,
      (box.symm x).2 = (box.symm y).2 ↔
        (b_cu.symm x).2 = (b_cu.symm y).2 ∧ (b_cs.symm x).2 = (b_cs.symm y).2 := by
    intro x hx y hy
    rw [hbox_tgt] at hx hy
    have hsymm_eq : ∀ p ∈ U_box, (box.symm p).2 =
        hsplitE.symm (radialFromBall δ_s1 ((b_cu'.symm p).2 - z₀_s),
          radialFromBall δ_u1 ((b_cs'.symm p).2 - z₀_u)) := fun _ _ => rfl
    rw [hsymm_eq x hx, hsymm_eq y hy, hsplitE.symm.injective.eq_iff, Prod.mk.injEq]
    have hxs : (b_cu'.symm x).2 - z₀_s ∈ ball (0 : E s) δ_s1 := by
      simpa [G_loc, Metric.mem_ball, dist_eq_norm] using hx.2.2.1
    have hys : (b_cu'.symm y).2 - z₀_s ∈ ball (0 : E s) δ_s1 := by
      simpa [G_loc, Metric.mem_ball, dist_eq_norm] using hy.2.2.1
    have hxu : (b_cs'.symm x).2 - z₀_u ∈ ball (0 : E u) δ_u1 := by
      simpa [G_loc, Metric.mem_ball, dist_eq_norm] using hx.2.2.2
    have hyu : (b_cs'.symm y).2 - z₀_u ∈ ball (0 : E u) δ_u1 := by
      simpa [G_loc, Metric.mem_ball, dist_eq_norm] using hy.2.2.2
    have hrad_s : radialFromBall δ_s1 ((b_cu'.symm x).2 - z₀_s) =
        radialFromBall δ_s1 ((b_cu'.symm y).2 - z₀_s) ↔ (b_cu'.symm x).2 = (b_cu'.symm y).2 := by
      constructor
      · intro h
        have h1 := congrArg (radialToBall δ_s1) h
        rw [radialToBall_radialFromBall hδ_s1 hxs, radialToBall_radialFromBall hδ_s1 hys] at h1
        exact sub_left_inj.mp h1
      · intro h; rw [h]
    have hrad_u : radialFromBall δ_u1 ((b_cs'.symm x).2 - z₀_u) =
        radialFromBall δ_u1 ((b_cs'.symm y).2 - z₀_u) ↔ (b_cs'.symm x).2 = (b_cs'.symm y).2 := by
      constructor
      · intro h
        have h1 := congrArg (radialToBall δ_u1) h
        rw [radialToBall_radialFromBall hδ_u1 hxu, radialToBall_radialFromBall hδ_u1 hyu] at h1
        exact sub_left_inj.mp h1
      · intro h; rw [h]
    rw [hrad_s, hrad_u]
    have hbcu_eq : (b_cu'.symm x).2 = (b_cu'.symm y).2 ↔ (b_cu.symm x).2 = (b_cu.symm y).2 := by
      change es.symm (b_cu.symm x).2 = es.symm (b_cu.symm y).2 ↔ _
      exact es.symm.injective.eq_iff
    have hbcs_eq : (b_cs'.symm x).2 = (b_cs'.symm y).2 ↔ (b_cs.symm x).2 = (b_cs.symm y).2 := by
      change eu.symm (b_cs.symm x).2 = eu.symm (b_cs.symm y).2 ↔ _
      exact eu.symm.injective.eq_iff
    rw [hbcu_eq, hbcs_eq]
  refine ⟨⟨box, b_cs, b_cu, hb_cs, hb_cu, hbox_tgt.symm ▸ hx₀_Ubox, hbox_src,
    fun x hx => hbcs'_tgt ▸ (hWgsub (hbox_tgt ▸ hx).1.1.1).2,
    fun x hx => hbcu'_tgt ▸ (hWhsub (hbox_tgt ▸ hx).1.1.2).2,
    fun z => (hplaque_props z).1, fun z v => (hplaque_props z).2 v, htrans_iff⟩⟩

private lemma center_foliation_exists : OMA.R_mo_239909_R1.H1 := by
  classical
  intro n M _ _ _ _ _ _ f s c u S C U _ _ _ hdim hS hC hU hsplit _ hFcs hFcu
  obtain ⟨R_cs, boxes_cs, hcs_cov, hcs_pl, hcs_compat, hcs_eqv, hcs_inv⟩ := hFcs
  obtain ⟨R_cu, boxes_cu, hcu_cov, hcu_pl, hcu_compat, hcu_eqv, hcu_inv⟩ := hFcu
  have hcs_src : ∀ b ∈ boxes_cs, b.source = univ := fun b hb => (hcs_pl b hb).1
  have hcu_src : ∀ b ∈ boxes_cu, b.source = univ := fun b hb => (hcu_pl b hb).1
  let cb : ∀ x₀ : M, CenterBox C boxes_cs boxes_cu x₀ := fun x₀ =>
    Classical.choice (exists_centerBox hdim hS hC hU hsplit boxes_cs hcs_cov
      (fun b hb => ⟨(hcs_pl b hb).1, fun z => (hcs_pl b hb).2 z⟩)
      boxes_cu hcu_cov (fun b hb => ⟨(hcu_pl b hb).1, fun z => (hcu_pl b hb).2 z⟩) x₀)
  let boxes_c : Set (OpenPartialHomeomorph (E c × E (n - c)) M) :=
    Set.range (fun x₀ : M => (cb x₀).box)
  let rel_c : M → M → Prop := fun p q =>
    ∃ b ∈ boxes_c, ∃ v w z, b (v, z) = p ∧ b (w, z) = q
  let R_c : M → M → Prop := Relation.EqvGen rel_c
  -- Every plaque of (cb x₀).box lies inside a single R_cs-leaf and a single R_cu-leaf
  have hplaque_Rcs : ∀ (x₀ : M) (v w : E c) (z : E (n - c)),
      R_cs ((cb x₀).box (v, z)) ((cb x₀).box (w, z)) := by
    intro x₀ v w z
    let B := cb x₀
    have hv_tgt : B.box (v, z) ∈ B.box.target := B.box.map_source (B.src_univ.symm ▸ mem_univ _)
    have hw_tgt : B.box (w, z) ∈ B.box.target := B.box.map_source (B.src_univ.symm ▸ mem_univ _)
    have htr : (B.box.symm (B.box (v, z))).2 = (B.box.symm (B.box (w, z))).2 := by
      rw [B.box.left_inv (B.src_univ.symm ▸ mem_univ _), B.box.left_inv (B.src_univ.symm ▸ mem_univ _)]
    have hcs_eq := ((B.transverse_iff _ hv_tgt _ hw_tgt).mp htr).2
    rw [hcs_eqv]
    apply Relation.EqvGen.rel
    refine ⟨B.b_cs, B.hb_cs, (B.b_cs.symm (B.box (v, z))).1, (B.b_cs.symm (B.box (w, z))).1,
      (B.b_cs.symm (B.box (v, z))).2, ?_, ?_⟩
    · exact B.b_cs.right_inv (B.tgt_sub_cs hv_tgt)
    · rw [hcs_eq]; exact B.b_cs.right_inv (B.tgt_sub_cs hw_tgt)
  have hplaque_Rcu : ∀ (x₀ : M) (v w : E c) (z : E (n - c)),
      R_cu ((cb x₀).box (v, z)) ((cb x₀).box (w, z)) := by
    intro x₀ v w z
    let B := cb x₀
    have hv_tgt : B.box (v, z) ∈ B.box.target := B.box.map_source (B.src_univ.symm ▸ mem_univ _)
    have hw_tgt : B.box (w, z) ∈ B.box.target := B.box.map_source (B.src_univ.symm ▸ mem_univ _)
    have htr : (B.box.symm (B.box (v, z))).2 = (B.box.symm (B.box (w, z))).2 := by
      rw [B.box.left_inv (B.src_univ.symm ▸ mem_univ _), B.box.left_inv (B.src_univ.symm ▸ mem_univ _)]
    have hcu_eq := ((B.transverse_iff _ hv_tgt _ hw_tgt).mp htr).1
    rw [hcu_eqv]
    apply Relation.EqvGen.rel
    refine ⟨B.b_cu, B.hb_cu, (B.b_cu.symm (B.box (v, z))).1, (B.b_cu.symm (B.box (w, z))).1,
      (B.b_cu.symm (B.box (v, z))).2, ?_, ?_⟩
    · exact B.b_cu.right_inv (B.tgt_sub_cu hv_tgt)
    · rw [hcu_eq]; exact B.b_cu.right_inv (B.tgt_sub_cu hw_tgt)
  -- Helper: any continuous map γ : E c → M preserving R_cs and R_cu leaves is locally in a single center plaque
  have hloc_plaque : ∀ (γ : E c → M), Continuous γ →
      (∀ v w : E c, R_cs (γ v) (γ w)) → (∀ v w : E c, R_cu (γ v) (γ w)) →
      ∀ (x₁ : M) (v : E c), γ v ∈ (cb x₁).box.target →
        ∃ W : Set (E c), IsOpen W ∧ v ∈ W ∧
          ∀ w ∈ W, γ w ∈ (cb x₁).box.target ∧
            ((cb x₁).box.symm (γ w)).2 = ((cb x₁).box.symm (γ v)).2 := by
    intro γ hγc hγcs hγcu x₁ v hv
    let A := cb x₁
    obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp
      (hγc.continuousAt.preimage_mem_nhds (A.box.open_target.mem_nhds hv))
    refine ⟨ball v δ, isOpen_ball, mem_ball_self hδ, fun w hw => ⟨hδsub hw, ?_⟩⟩
    have hcs_c := plaque_transverse_const_of_leaf boxes_cs hcs_cov hcs_src hcs_compat hcs_eqv
      A.hb_cs (convex_ball v δ).isPreconnected hγc.continuousOn
      (fun u hu => A.tgt_sub_cs (hδsub hu)) (mem_ball_self hδ) (fun u _ => hγcs v u) w hw
    have hcu_c := plaque_transverse_const_of_leaf boxes_cu hcu_cov hcu_src hcu_compat hcu_eqv
      A.hb_cu (convex_ball v δ).isPreconnected hγc.continuousOn
      (fun u hu => A.tgt_sub_cu (hδsub hu)) (mem_ball_self hδ) (fun u _ => hγcu v u) w hw
    exact (A.transverse_iff _ (hδsub hw) _ hv).mpr ⟨hcu_c, hcs_c⟩
  -- Helper: any continuous map γ : E c → M preserving R_cs and R_cu leaves maps into a single R_c-leaf
  have hleaf_of_Rcs_Rcu : ∀ (γ : E c → M), Continuous γ →
      (∀ v w : E c, R_cs (γ v) (γ w)) → (∀ v w : E c, R_cu (γ v) (γ w)) →
      ∀ v w : E c, R_c (γ v) (γ w) := by
    intro γ hγc hγcs hγcu v w
    let S_set : Set (E c) := { u | R_c (γ v) (γ u) }
    have hloc : ∀ u : E c, ∃ W : Set (E c), IsOpen W ∧ u ∈ W ∧ ∀ u' ∈ W, R_c (γ u) (γ u') := by
      intro u
      obtain ⟨W, hWo, huW, hW⟩ := hloc_plaque γ hγc hγcs hγcu (γ u) u (cb (γ u)).x₀_mem
      refine ⟨W, hWo, huW, fun u' hu' => ?_⟩
      apply Relation.EqvGen.rel
      let A := cb (γ u)
      refine ⟨A.box, ⟨γ u, rfl⟩, (A.box.symm (γ u)).1, (A.box.symm (γ u')).1,
        (A.box.symm (γ u)).2, ?_, ?_⟩
      · exact A.box.right_inv A.x₀_mem
      · rw [← (hW u' hu').2]; exact A.box.right_inv (hW u' hu').1
    have hSopen : IsOpen S_set := by
      rw [isOpen_iff_mem_nhds]
      intro u hu
      obtain ⟨W, hWo, huW, hW⟩ := hloc u
      exact Filter.mem_of_superset (hWo.mem_nhds huW) fun u' hu' =>
        Relation.EqvGen.trans _ _ _ hu (hW u' hu')
    have hSclosed : IsClosed S_set := by
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro u hu
      obtain ⟨W, hWo, huW, hW⟩ := hloc u
      exact Filter.mem_of_superset (hWo.mem_nhds huW) fun u' hu' hmem =>
        hu (Relation.EqvGen.trans _ _ _ hmem (Relation.EqvGen.symm _ _ (hW u' hu')))
    have hclopen : IsClopen S_set := ⟨hSclosed, hSopen⟩
    have hSuniv : S_set = univ := hclopen.eq_univ ⟨v, Relation.EqvGen.refl _⟩
    exact show w ∈ S_set from hSuniv.symm ▸ mem_univ w
  refine ⟨R_c, boxes_c, ?_, ?_, ?_, fun _ _ => Iff.rfl, ?_⟩
  · intro x; exact ⟨(cb x).box, ⟨x, rfl⟩, (cb x).x₀_mem⟩
  · rintro _ ⟨x₀, rfl⟩
    exact ⟨(cb x₀).src_univ, fun z => ⟨(cb x₀).plaque_cd z, (cb x₀).plaque_range z⟩⟩
  · rintro _ ⟨x₀, rfl⟩ _ ⟨x₁, rfl⟩ v z hv
    have hγc : Continuous (fun w : E c => (cb x₀).box (w, z)) :=
      ((cb x₀).plaque_cd z).continuous
    exact hloc_plaque _ hγc (fun u₁ u₂ => hplaque_Rcs x₀ u₁ u₂ z)
      (fun u₁ u₂ => hplaque_Rcu x₀ u₁ u₂ z) x₁ v hv
  · intro x y
    have hsymm_inv : ∀ a b : M, R_c a b → R_c (f.symm a) (f.symm b) := by
      intro a b hab
      induction hab with
      | rel p q hpq =>
        rcases hpq with ⟨_, ⟨x₀, rfl⟩, v, w, z, rfl, rfl⟩
        exact hleaf_of_Rcs_Rcu (fun u => f.symm ((cb x₀).box (u, z)))
          (f.symm.continuous.comp ((cb x₀).plaque_cd z).continuous)
          (fun u₁ u₂ => by
            rw [← hcs_inv, f.apply_symm_apply, f.apply_symm_apply]
            exact hplaque_Rcs x₀ u₁ u₂ z)
          (fun u₁ u₂ => by
            rw [← hcu_inv, f.apply_symm_apply, f.apply_symm_apply]
            exact hplaque_Rcu x₀ u₁ u₂ z) v w
      | refl p => exact Relation.EqvGen.refl _
      | symm p q _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans p q r _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    constructor
    · intro h
      simpa [f.symm_apply_apply] using hsymm_inv (f x) (f y) h
    · intro h
      induction h with
      | rel p q hpq =>
        rcases hpq with ⟨_, ⟨x₀, rfl⟩, v, w, z, rfl, rfl⟩
        exact hleaf_of_Rcs_Rcu (fun u => f ((cb x₀).box (u, z)))
          (f.continuous.comp ((cb x₀).plaque_cd z).continuous)
          (fun u₁ u₂ => (hcs_inv _ _).mpr (hplaque_Rcs x₀ u₁ u₂ z))
          (fun u₁ u₂ => (hcu_inv _ _).mpr (hplaque_Rcu x₀ u₁ u₂ z)) v w
      | refl p => exact Relation.EqvGen.refl _
      | symm p q _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans p q r _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

end OMA.P_mo_239909_R1_H1

theorem OMA.solution : OMA.R_mo_239909_R1.H1 := OMA.P_mo_239909_R1_H1.center_foliation_exists
