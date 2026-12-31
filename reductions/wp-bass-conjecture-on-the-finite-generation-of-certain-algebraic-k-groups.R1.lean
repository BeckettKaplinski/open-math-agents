import OMAStatements.S_wp_bass_conjecture_on_the_finite_generation_of_certain_algebraic_k_groups

-- Reduction wp-bass-conjecture-on-the-finite-generation-of-certain-algebraic-k-groups.R1
-- Credit: @para1lel
-- Exact-equivalence 4-step reduction in Type 0 overcoming the universe-polymorphism barrier:
--   1. Full homotopy-equivalence invariance of higher homotopy groups pi_{n+1} (free homotopy
--      collar basepoint change).
--   2. TopCat.uliftFunctor left Kan extension homeomorphism for geometric realizations of nerves
--      across universes, plus Quillen natural-transformation prism homotopy theorem.
--   3. Full universe lowering (Type u -> Type 0) and ring-isomorphism invariance for Quillen
--      G-groups via equivalence of Q-categories (ULift / Shrink on FGModuleCat).
--   4. Unconditional discharge of Subsingleton rings (contractible Q-category nerve).
--   5. Full Noetherian induction on ideals of MvPolynomial (Fin k) Z reducing general finite-type
--      Z-algebras to integral domains via closed-union excision H1, splitting domains cleanly
--      into Krull dim <= 1 (H2, Quillen/Harder/Grayson), CharZero dim >= 2 (H3), and prime
--      CharP dim >= 2 (H4).

namespace OMA.R_wp_bass_conjecture_on_the_finite_generation_of_certain_algebraic_k_groups_R1

open CategoryTheory
open scoped Topology Topology.Homotopy
open OMA.S_wp_bass_conjecture_on_the_finite_generation_of_certain_algebraic_k_groups

-- ============================================================================
-- Part 1: Basepoint change and homotopy-equivalence invariance of pi_{n+1}
-- ============================================================================

private noncomputable def cubeRadius {n : ℕ} (y : Fin (n + 1) → unitInterval) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (n + 1) => |2 * (y i : ℝ) - 1|)

private lemma continuous_cubeRadius {n : ℕ} : Continuous (cubeRadius (n := n)) := by
  unfold cubeRadius
  have hgen : ∀ (s : Finset (Fin (n + 1))) (hs : s.Nonempty),
      Continuous (fun y : Fin (n + 1) → unitInterval =>
        s.sup' hs (fun i => |2 * (y i : ℝ) - 1|)) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => intro hs; exact False.elim (Finset.not_nonempty_empty hs)
    | cons a s ha ih =>
      intro _
      by_cases hse : s.Nonempty
      · have heq : (fun y : Fin (n + 1) → unitInterval =>
            (Finset.cons a s ha).sup' (Finset.cons_nonempty _) (fun i => |2 * (y i : ℝ) - 1|)) =
            fun y => max |2 * (y a : ℝ) - 1| (s.sup' hse (fun i => |2 * (y i : ℝ) - 1|)) := by
          funext y
          exact Finset.sup'_cons hse _
        rw [heq]
        exact (((continuous_const.mul (continuous_subtype_val.comp (continuous_apply a))).sub
          continuous_const).abs).max (ih hse)
      · rw [Finset.not_nonempty_iff_eq_empty] at hse
        subst hse
        simpa using ((continuous_const.mul (continuous_subtype_val.comp (continuous_apply a))).sub
          continuous_const).abs
  exact hgen Finset.univ Finset.univ_nonempty

private lemma cubeRadius_nonneg {n : ℕ} (y : Fin (n + 1) → unitInterval) : 0 ≤ cubeRadius y := by
  have h0 : (0 : Fin (n + 1)) ∈ Finset.univ := Finset.mem_univ 0
  exact le_trans (abs_nonneg _) (Finset.le_sup' (fun i : Fin (n + 1) => |2 * (y i : ℝ) - 1|) h0)

private lemma cubeRadius_le_one {n : ℕ} (y : Fin (n + 1) → unitInterval) : cubeRadius y ≤ 1 := by
  unfold cubeRadius
  rw [Finset.sup'_le_iff]
  intro i _
  rw [abs_le]
  have h0 : (0 : ℝ) ≤ (y i : ℝ) := (y i).2.1
  have h1 : (y i : ℝ) ≤ 1 := (y i).2.2
  constructor <;> linarith

private lemma cubeRadius_eq_one_iff {n : ℕ} (y : Fin (n + 1) → unitInterval) :
    cubeRadius y = 1 ↔ y ∈ Cube.boundary (Fin (n + 1)) := by
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i : Fin (n + 1) => |2 * (y i : ℝ) - 1|)
    have habs : |2 * (y i : ℝ) - 1| = 1 := hi.symm.trans h
    rcases eq_or_eq_neg_of_abs_eq habs with hpos | hneg
    · have h1 : (y i : ℝ) = 1 := by linarith
      exact ⟨i, Or.inr (Subtype.ext h1)⟩
    · have h0 : (y i : ℝ) = 0 := by linarith
      exact ⟨i, Or.inl (Subtype.ext h0)⟩
  · rintro ⟨i, hi | hi⟩
    · apply le_antisymm (cubeRadius_le_one y)
      have hge : |2 * (y i : ℝ) - 1| ≤ cubeRadius y :=
        Finset.le_sup' (fun j : Fin (n + 1) => |2 * (y j : ℝ) - 1|) (Finset.mem_univ i)
      have hval : (y i : ℝ) = 0 := congrArg Subtype.val hi
      rw [hval] at hge
      norm_num at hge
      exact hge
    · apply le_antisymm (cubeRadius_le_one y)
      have hge : |2 * (y i : ℝ) - 1| ≤ cubeRadius y :=
        Finset.le_sup' (fun j : Fin (n + 1) => |2 * (y j : ℝ) - 1|) (Finset.mem_univ i)
      have hval : (y i : ℝ) = 1 := congrArg Subtype.val hi
      rw [hval] at hge
      norm_num at hge
      exact hge

private lemma projIcc_eq_zero_or_one_of_abs {a c : ℝ} (hc : 0 < c) (ha : |2 * a - 1| = c) :
    Set.projIcc (0 : ℝ) 1 zero_le_one ((a - 1 / 2) / c + 1 / 2) = (0 : unitInterval) ∨
    Set.projIcc (0 : ℝ) 1 zero_le_one ((a - 1 / 2) / c + 1 / 2) = (1 : unitInterval) := by
  have hc0 : c ≠ 0 := ne_of_gt hc
  rcases eq_or_eq_neg_of_abs_eq ha with hpos | hneg
  · right
    have hv : (a - 1 / 2) / c + 1 / 2 = 1 := by
      have : a - 1 / 2 = c / 2 := by linarith
      rw [this]
      field_simp [hc0]
      ring
    rw [hv]
    exact Set.projIcc_right (a := (0 : ℝ)) (b := 1) zero_le_one
  · left
    have hv : (a - 1 / 2) / c + 1 / 2 = 0 := by
      have : a - 1 / 2 = -(c / 2) := by linarith
      rw [this]
      field_simp [hc0]
      ring
    rw [hv]
    exact Set.projIcc_left (a := (0 : ℝ)) (b := 1) zero_le_one

private noncomputable def baseChange.{u} {X : Type u} [TopologicalSpace X] {n : ℕ}
    {x₀ x₁ : X} (γ : Path x₀ x₁) (p : Ω^ (Fin (n + 1)) X x₀) : Ω^ (Fin (n + 1)) X x₁ :=
  ⟨⟨fun y =>
      if cubeRadius y ≤ 1 / 2 then
        p (fun i => Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (y i : ℝ) - 1 / 2))
      else
        γ (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * cubeRadius y - 1)),
    by
      refine Continuous.if_le ?_ ?_ continuous_cubeRadius continuous_const ?_
      · refine p.1.continuous.comp (continuous_pi fun i => ?_)
        exact continuous_projIcc.comp
          ((continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))).sub
            continuous_const)
      · exact γ.continuous.comp (continuous_projIcc.comp
          ((continuous_const.mul continuous_cubeRadius).sub continuous_const))
      · intro y hy
        obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun j : Fin (n + 1) => |2 * (y j : ℝ) - 1|)
        have habs : |2 * (y i : ℝ) - 1| = 1 / 2 := hi.symm.trans hy
        have hmem : (fun j : Fin (n + 1) =>
            Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (y j : ℝ) - 1 / 2)) ∈
            Cube.boundary (Fin (n + 1)) := by
          refine ⟨i, ?_⟩
          dsimp only
          have hlin : 2 * (y i : ℝ) - 1 / 2 = ((y i : ℝ) - 1 / 2) / (1 / 2) + 1 / 2 := by ring
          rw [hlin]
          exact projIcc_eq_zero_or_one_of_abs (by norm_num) habs
        have hp0 : p (fun j : Fin (n + 1) =>
            Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (y j : ℝ) - 1 / 2)) = x₀ := p.2 _ hmem
        rw [hp0, hy]
        have hz : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (1 / 2 : ℝ) - 1) = (0 : unitInterval) := by
          norm_num
        rw [hz, γ.source]⟩,
    by
      intro y hy
      have hr : cubeRadius y = 1 := (cubeRadius_eq_one_iff y).mpr hy
      change (if cubeRadius y ≤ 1 / 2 then _ else _) = x₁
      rw [hr, if_neg (by norm_num)]
      have h1 : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (1 : ℝ) - 1) = (1 : unitInterval) := by
        norm_num
      rw [h1, γ.target]⟩

private lemma freeHomotopy_baseChange.{u} {Y : Type u} [TopologicalSpace Y] {n : ℕ}
    {y₀ y₁ : Y} (γ : Path y₀ y₁) (p₀ : Ω^ (Fin (n + 1)) Y y₀) (p₁ : Ω^ (Fin (n + 1)) Y y₁)
    (H : C(unitInterval × (Fin (n + 1) → unitInterval), Y))
    (h0 : ∀ y, H (0, y) = p₀ y) (h1 : ∀ y, H (1, y) = p₁ y)
    (hb : ∀ (t : unitInterval), ∀ y ∈ Cube.boundary (Fin (n + 1)), H (t, y) = γ t) :
    GenLoop.Homotopic (baseChange γ p₀) p₁ := by
  refine ⟨⟨⟨⟨fun sy =>
      if cubeRadius sy.2 ≤ (1 + (sy.1 : ℝ)) / 2 then
        H (sy.1, fun i => Set.projIcc (0 : ℝ) 1 zero_le_one
          (((sy.2 i : ℝ) - 1 / 2) / ((1 + (sy.1 : ℝ)) / 2) + 1 / 2))
      else
        γ (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * cubeRadius sy.2 - 1)),
    by
      refine Continuous.if_le ?_ ?_ (continuous_cubeRadius.comp continuous_snd)
        ((continuous_const.add (continuous_subtype_val.comp continuous_fst)).div_const 2) ?_
      · refine H.continuous.comp (continuous_fst.prodMk (continuous_pi fun i => ?_))
        refine continuous_projIcc.comp (Continuous.add ?_ continuous_const)
        refine Continuous.div ?_ ?_ (fun sy => by have := sy.1.2.1; linarith)
        · exact (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)).sub
            continuous_const
        · exact (continuous_const.add (continuous_subtype_val.comp continuous_fst)).div_const 2
      · exact γ.continuous.comp (continuous_projIcc.comp
          ((continuous_const.mul (continuous_cubeRadius.comp continuous_snd)).sub continuous_const))
      · rintro ⟨s, y⟩ hsy
        dsimp only at hsy ⊢
        obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun j : Fin (n + 1) => |2 * (y j : ℝ) - 1|)
        have habs : |2 * (y i : ℝ) - 1| = (1 + (s : ℝ)) / 2 := hi.symm.trans hsy
        have hcpos : (0 : ℝ) < (1 + (s : ℝ)) / 2 := by have := s.2.1; linarith
        have hmem : (fun j : Fin (n + 1) => Set.projIcc (0 : ℝ) 1 zero_le_one
            (((y j : ℝ) - 1 / 2) / ((1 + (s : ℝ)) / 2) + 1 / 2)) ∈
            Cube.boundary (Fin (n + 1)) :=
          ⟨i, projIcc_eq_zero_or_one_of_abs hcpos habs⟩
        rw [hb s _ hmem, hsy]
        have hs : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * ((1 + (s : ℝ)) / 2) - 1) = s := by
          have : 2 * ((1 + (s : ℝ)) / 2) - 1 = (s : ℝ) := by ring
          rw [this]
          exact Set.projIcc_of_mem zero_le_one s.2
        rw [hs]⟩,
    by
      intro y
      change (if cubeRadius y ≤ (1 + (0 : ℝ)) / 2 then _ else _) = (baseChange γ p₀) y
      have hhalf : (1 + (0 : ℝ)) / 2 = 1 / 2 := by norm_num
      rw [hhalf]
      change (if cubeRadius y ≤ 1 / 2 then _ else _) = if cubeRadius y ≤ 1 / 2 then _ else _
      split_ifs with h
      · rw [h0]
        congr 1
        funext i
        congr 1
        dsimp only
        norm_num
        ring
      · rfl,
    by
      intro y
      change (if cubeRadius y ≤ (1 + (1 : ℝ)) / 2 then _ else _) = p₁ y
      have hone : (1 + (1 : ℝ)) / 2 = 1 := by norm_num
      rw [hone, if_pos (cubeRadius_le_one y), h1]
      congr 1
      funext i
      dsimp only
      have hlin : ((y i : ℝ) - 1 / 2) / ((1 + ((1 : unitInterval) : ℝ)) / 2) + 1 / 2 = (y i : ℝ) := by
        norm_num
      rw [hlin]
      exact Set.projIcc_of_mem zero_le_one (y i).2⟩,
    by
      intro s y hy
      have hr : cubeRadius y = 1 := (cubeRadius_eq_one_iff y).mpr hy
      have hbc : (baseChange γ p₀) y = y₁ := (baseChange γ p₀).2 y hy
      change (if cubeRadius y ≤ (1 + (s : ℝ)) / 2 then _ else _) = (baseChange γ p₀) y
      rw [hbc, hr]
      split_ifs with hs
      · have hs1 : s = 1 := Subtype.ext (show (s : ℝ) = 1 by have := s.2.2; linarith)
        subst hs1
        have hmem : (fun i : Fin (n + 1) => Set.projIcc (0 : ℝ) 1 zero_le_one
            (((y i : ℝ) - 1 / 2) / ((1 + ((1 : unitInterval) : ℝ)) / 2) + 1 / 2)) = y := by
          funext i
          have hlin : ((y i : ℝ) - 1 / 2) / ((1 + ((1 : unitInterval) : ℝ)) / 2) + 1 / 2 =
              (y i : ℝ) := by norm_num
          rw [hlin]
          exact Set.projIcc_of_mem zero_le_one (y i).2
        dsimp only
        rw [hmem, hb 1 y hy, γ.target]
      · have h1 : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (1 : ℝ) - 1) = (1 : unitInterval) := by
          norm_num
        rw [h1, γ.target]⟩⟩

private noncomputable def pathTrunc.{u} {X : Type u} [TopologicalSpace X] {x₀ x₁ : X}
    (γ : Path x₀ x₁) (t : unitInterval) : Path x₀ (γ t) where
  toFun u := γ ⟨(t : ℝ) * (u : ℝ), mul_nonneg t.2.1 u.2.1,
    mul_le_one₀ t.2.2 u.2.1 u.2.2⟩
  continuous_toFun := γ.continuous.comp (Continuous.subtype_mk
    (continuous_const.mul continuous_subtype_val) _)
  source' := by
    have h0 : (⟨(t : ℝ) * ((0 : unitInterval) : ℝ),
        mul_nonneg t.2.1 (0 : unitInterval).2.1,
        mul_le_one₀ t.2.2 (0 : unitInterval).2.1 (0 : unitInterval).2.2⟩ : unitInterval) = 0 :=
      Subtype.ext (by simp)
    exact (congrArg γ h0).trans γ.source
  target' := by
    have h1 : (⟨(t : ℝ) * ((1 : unitInterval) : ℝ),
        mul_nonneg t.2.1 (1 : unitInterval).2.1,
        mul_le_one₀ t.2.2 (1 : unitInterval).2.1 (1 : unitInterval).2.2⟩ : unitInterval) = t :=
      Subtype.ext (by simp)
    exact congrArg γ h1

private lemma continuous_baseChange_pathTrunc.{u} {X : Type u} [TopologicalSpace X] {n : ℕ}
    {x₀ x₁ : X} (γ : Path x₀ x₁) (p : Ω^ (Fin (n + 1)) X x₀) :
    Continuous (fun ty : unitInterval × (Fin (n + 1) → unitInterval) =>
      baseChange (pathTrunc γ ty.1) p ty.2) := by
  refine Continuous.if_le ?_ ?_ (continuous_cubeRadius.comp continuous_snd) continuous_const ?_
  · refine p.1.continuous.comp (continuous_pi fun i => ?_)
    exact continuous_projIcc.comp
      ((continuous_const.mul
        (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))).sub
        continuous_const)
  · refine γ.continuous.comp (Continuous.subtype_mk ?_ _)
    exact (continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp (continuous_projIcc.comp
        ((continuous_const.mul (continuous_cubeRadius.comp continuous_snd)).sub continuous_const)))
  · rintro ⟨t, y⟩ hy
    dsimp only at hy ⊢
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j : Fin (n + 1) => |2 * (y j : ℝ) - 1|)
    have habs : |2 * (y i : ℝ) - 1| = 1 / 2 := hi.symm.trans hy
    have hmem : (fun j : Fin (n + 1) =>
        Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (y j : ℝ) - 1 / 2)) ∈
        Cube.boundary (Fin (n + 1)) := by
      refine ⟨i, ?_⟩
      dsimp only
      have hlin : 2 * (y i : ℝ) - 1 / 2 = ((y i : ℝ) - 1 / 2) / (1 / 2) + 1 / 2 := by ring
      rw [hlin]
      exact projIcc_eq_zero_or_one_of_abs (by norm_num) habs
    have hp0 : p (fun j : Fin (n + 1) =>
        Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (y j : ℝ) - 1 / 2)) = x₀ := p.2 _ hmem
    rw [hp0, hy]
    have hz : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (1 / 2 : ℝ) - 1) = (0 : unitInterval) := by
      norm_num
    rw [hz]
    exact (pathTrunc γ t).source.symm

private lemma baseChange_homotopic.{u} {X : Type u} [TopologicalSpace X] {n : ℕ}
    {x₀ x₁ : X} (γ : Path x₀ x₁) {p q : Ω^ (Fin (n + 1)) X x₀} (h : GenLoop.Homotopic p q) :
    GenLoop.Homotopic (baseChange γ p) (baseChange γ q) := by
  obtain ⟨H⟩ := h
  refine ⟨⟨⟨⟨fun sy =>
      if cubeRadius sy.2 ≤ 1 / 2 then
        H (sy.1, fun i => Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (sy.2 i : ℝ) - 1 / 2))
      else
        γ (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * cubeRadius sy.2 - 1)),
    by
      refine Continuous.if_le ?_ ?_ (continuous_cubeRadius.comp continuous_snd) continuous_const ?_
      · refine H.continuous.comp (continuous_fst.prodMk (continuous_pi fun i => ?_))
        exact continuous_projIcc.comp
          ((continuous_const.mul
            (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))).sub
            continuous_const)
      · exact γ.continuous.comp (continuous_projIcc.comp
          ((continuous_const.mul (continuous_cubeRadius.comp continuous_snd)).sub continuous_const))
      · rintro ⟨s, y⟩ hy
        dsimp only at hy ⊢
        obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun j : Fin (n + 1) => |2 * (y j : ℝ) - 1|)
        have habs : |2 * (y i : ℝ) - 1| = 1 / 2 := hi.symm.trans hy
        have hmem : (fun j : Fin (n + 1) =>
            Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (y j : ℝ) - 1 / 2)) ∈
            Cube.boundary (Fin (n + 1)) := by
          refine ⟨i, ?_⟩
          dsimp only
          have hlin : 2 * (y i : ℝ) - 1 / 2 = ((y i : ℝ) - 1 / 2) / (1 / 2) + 1 / 2 := by ring
          rw [hlin]
          exact projIcc_eq_zero_or_one_of_abs (by norm_num) habs
        rw [H.eq_fst s hmem, p.2 _ hmem, hy]
        have hz : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (1 / 2 : ℝ) - 1) = (0 : unitInterval) := by
          norm_num
        rw [hz, γ.source]⟩,
    fun y => by
      change (if cubeRadius y ≤ 1 / 2 then _ else _) = if cubeRadius y ≤ 1 / 2 then _ else _
      split_ifs with hle
      · exact H.apply_zero _
      · rfl,
    fun y => by
      change (if cubeRadius y ≤ 1 / 2 then _ else _) = if cubeRadius y ≤ 1 / 2 then _ else _
      split_ifs with hle
      · exact H.apply_one _
      · rfl⟩,
    fun s y hy => by
      have hr : cubeRadius y = 1 := (cubeRadius_eq_one_iff y).mpr hy
      change (if cubeRadius y ≤ 1 / 2 then _ else _) = if cubeRadius y ≤ 1 / 2 then _ else _
      rw [hr, if_neg (by norm_num), if_neg (by norm_num)]⟩⟩

private lemma baseChange_refl.{u} {X : Type u} [TopologicalSpace X] {n : ℕ}
    {x₀ : X} (p : Ω^ (Fin (n + 1)) X x₀) :
    GenLoop.Homotopic (baseChange (Path.refl x₀) p) p :=
  freeHomotopy_baseChange (Path.refl x₀) p p
    ⟨fun ty => p ty.2, p.1.continuous.comp continuous_snd⟩
    (fun _ => rfl) (fun _ => rfl) (fun _ y hy => p.2 y hy)

private lemma baseChange_symm_cancel.{u} {X : Type u} [TopologicalSpace X] {n : ℕ}
    {x₀ x₁ : X} (γ : Path x₀ x₁) (p : Ω^ (Fin (n + 1)) X x₀) :
    GenLoop.Homotopic (baseChange γ.symm (baseChange γ p)) p := by
  have h1 : GenLoop.Homotopic (baseChange γ.symm (baseChange γ p))
      (baseChange (Path.refl x₀) p) := by
    refine freeHomotopy_baseChange γ.symm (baseChange γ p) (baseChange (Path.refl x₀) p)
      ⟨fun ty => baseChange (pathTrunc γ (unitInterval.symm ty.1)) p ty.2,
        (continuous_baseChange_pathTrunc γ p).comp
          ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)⟩
      ?_ ?_ ?_
    · intro y
      change (if cubeRadius y ≤ 1 / 2 then _ else _) = if cubeRadius y ≤ 1 / 2 then _ else _
      split_ifs
      · rfl
      · exact congrArg γ (Subtype.ext (by simp))
    · intro y
      change (if cubeRadius y ≤ 1 / 2 then _ else _) = if cubeRadius y ≤ 1 / 2 then _ else _
      split_ifs
      · rfl
      · let u := Set.projIcc (0 : ℝ) 1 zero_le_one (2 * cubeRadius y - 1)
        have h0 : (⟨((unitInterval.symm (1 : unitInterval)) : ℝ) * (u : ℝ),
            mul_nonneg (unitInterval.symm 1).2.1 u.2.1,
            mul_le_one₀ (unitInterval.symm 1).2.2 u.2.1 u.2.2⟩ : unitInterval) = 0 :=
          Subtype.ext (by simp)
        exact (congrArg γ h0).trans γ.source
    · intro t y hy
      exact (baseChange (pathTrunc γ (unitInterval.symm t)) p).2 y hy
  exact h1.trans (baseChange_refl p)

private noncomputable def leftCubePt {n : ℕ} (y : Fin (n + 1) → unitInterval) :
    Fin (n + 1) → unitInterval :=
  fun j => if j = 0 then Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (y 0 : ℝ)) else y j

private noncomputable def rightCubePt {n : ℕ} (y : Fin (n + 1) → unitInterval) :
    Fin (n + 1) → unitInterval :=
  fun j => if j = 0 then Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (y 0 : ℝ) - 1) else y j

private lemma continuous_leftCubePt {n : ℕ} :
    Continuous (leftCubePt (n := n)) := by
  refine continuous_pi (fun j => ?_)
  by_cases hj : j = 0
  · subst hj
    simp only [leftCubePt, ite_true]
    exact continuous_projIcc.comp
      (continuous_const.mul (continuous_subtype_val.comp (continuous_apply 0)))
  · simp only [leftCubePt, hj, ite_false]
    exact continuous_apply j

private lemma continuous_rightCubePt {n : ℕ} :
    Continuous (rightCubePt (n := n)) := by
  refine continuous_pi (fun j => ?_)
  by_cases hj : j = 0
  · subst hj
    simp only [rightCubePt, ite_true]
    exact continuous_projIcc.comp
      ((continuous_const.mul (continuous_subtype_val.comp (continuous_apply 0))).sub
        continuous_const)
  · simp only [rightCubePt, hj, ite_false]
    exact continuous_apply j

private lemma leftCubePt_eq_update {n : ℕ} (y : Fin (n + 1) → unitInterval) :
    leftCubePt y = Function.update y 0 (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (y 0 : ℝ))) := by
  funext j; by_cases hj : j = 0 <;> simp [leftCubePt, hj]

private lemma rightCubePt_eq_update {n : ℕ} (y : Fin (n + 1) → unitInterval) :
    rightCubePt y = Function.update y 0 (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (y 0 : ℝ) - 1)) := by
  funext j; by_cases hj : j = 0 <;> simp [rightCubePt, hj]

private lemma continuous_baseChange_pathTrunc_comp.{u} {X : Type u} [TopologicalSpace X] {n : ℕ}
    {x₀ x₁ : X} (γ : Path x₀ x₁) (p : Ω^ (Fin (n + 1)) X x₀)
    (g : (Fin (n + 1) → unitInterval) → (Fin (n + 1) → unitInterval)) (hg : Continuous g) :
    Continuous (fun ty : unitInterval × (Fin (n + 1) → unitInterval) =>
      baseChange (pathTrunc γ ty.1) p (g ty.2)) := by
  refine Continuous.if_le ?_ ?_ (continuous_cubeRadius.comp (hg.comp continuous_snd)) continuous_const ?_
  · refine p.1.continuous.comp (continuous_pi fun i => ?_)
    exact continuous_projIcc.comp
      ((continuous_const.mul
        (continuous_subtype_val.comp ((continuous_apply i).comp (hg.comp continuous_snd)))).sub
        continuous_const)
  · refine γ.continuous.comp (Continuous.subtype_mk ?_ _)
    exact (continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp (continuous_projIcc.comp
        ((continuous_const.mul (continuous_cubeRadius.comp (hg.comp continuous_snd))).sub
          continuous_const)))
  · rintro ⟨t, y⟩ hy
    dsimp only at hy ⊢
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j : Fin (n + 1) => |2 * (g y j : ℝ) - 1|)
    have habs : |2 * (g y i : ℝ) - 1| = 1 / 2 := hi.symm.trans hy
    have hmem : (fun j : Fin (n + 1) =>
        Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (g y j : ℝ) - 1 / 2)) ∈
        Cube.boundary (Fin (n + 1)) := by
      refine ⟨i, ?_⟩
      dsimp only
      have hlin : 2 * (g y i : ℝ) - 1 / 2 = ((g y i : ℝ) - 1 / 2) / (1 / 2) + 1 / 2 := by ring
      rw [hlin]
      exact projIcc_eq_zero_or_one_of_abs (by norm_num) habs
    have hp0 : p (fun j : Fin (n + 1) =>
        Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (g y j : ℝ) - 1 / 2)) = x₀ := p.2 _ hmem
    rw [hp0, hy]
    have hz : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (1 / 2 : ℝ) - 1) = (0 : unitInterval) := by
      norm_num
    rw [hz]
    exact (pathTrunc γ t).source.symm

private noncomputable def transAtFreeHomotopy.{u} {X : Type u} [TopologicalSpace X] {n : ℕ}
    {x₀ x₁ : X} (γ : Path x₀ x₁) (q p : Ω^ (Fin (n + 1)) X x₀) :
    C(unitInterval × (Fin (n + 1) → unitInterval), X) :=
  let fL : unitInterval × (Fin (n + 1) → unitInterval) → X :=
    fun ty => baseChange (pathTrunc γ ty.1) q (leftCubePt ty.2)
  let fR : unitInterval × (Fin (n + 1) → unitInterval) → X :=
    fun ty => baseChange (pathTrunc γ ty.1) p (rightCubePt ty.2)
  have hfL : Continuous fL :=
    continuous_baseChange_pathTrunc_comp γ q leftCubePt continuous_leftCubePt
  have hfR : Continuous fR :=
    continuous_baseChange_pathTrunc_comp γ p rightCubePt continuous_rightCubePt
  ⟨fun ty => if (ty.2 0 : ℝ) ≤ 1 / 2 then fL ty else fR ty,
    Continuous.if_le hfL hfR
      (continuous_subtype_val.comp ((continuous_apply (0 : Fin (n + 1))).comp continuous_snd))
      continuous_const (by
        rintro ⟨t, y⟩ hy
        dsimp only [fL, fR] at hy ⊢
        have hmem1 : leftCubePt y ∈ Cube.boundary (Fin (n + 1)) := by
          refine ⟨0, Or.inr ?_⟩
          simp only [leftCubePt, ite_true]
          have h1 : 2 * (y 0 : ℝ) = 1 := by linarith
          rw [h1]
          exact Set.projIcc_right zero_le_one
        have hmem2 : rightCubePt y ∈ Cube.boundary (Fin (n + 1)) := by
          refine ⟨0, Or.inl ?_⟩
          simp only [rightCubePt, ite_true]
          have h0 : 2 * (y 0 : ℝ) - 1 = 0 := by linarith
          rw [h0]
          exact Set.projIcc_left zero_le_one
        have hq_bd := (baseChange (pathTrunc γ t) q).2 _ hmem1
        have hp_bd := (baseChange (pathTrunc γ t) p).2 _ hmem2
        exact hq_bd.trans hp_bd.symm)⟩

private lemma transAt_apply_eq.{u} {X : Type u} [TopologicalSpace X] {n : ℕ} {x : X}
    (r₁ r₂ : Ω^ (Fin (n + 1)) X x) (y : Fin (n + 1) → unitInterval) :
    (GenLoop.transAt 0 r₁ r₂) y =
      if (y 0 : ℝ) ≤ 1 / 2 then r₁ (leftCubePt y) else r₂ (rightCubePt y) := by
  rw [leftCubePt_eq_update y, rightCubePt_eq_update y]
  rfl

private lemma baseChange_transAt.{u} {X : Type u} [TopologicalSpace X] {n : ℕ}
    {x₀ x₁ : X} (γ : Path x₀ x₁) (q p : Ω^ (Fin (n + 1)) X x₀) :
    GenLoop.Homotopic (baseChange γ (GenLoop.transAt 0 q p))
      (GenLoop.transAt 0 (baseChange γ q) (baseChange γ p)) := by
  let q₀ := baseChange (Path.refl x₀) q
  let p₀ := baseChange (Path.refl x₀) p
  have h1 : GenLoop.Homotopic (baseChange γ (GenLoop.transAt 0 q₀ p₀))
      (GenLoop.transAt 0 (baseChange γ q) (baseChange γ p)) := by
    refine freeHomotopy_baseChange γ (GenLoop.transAt 0 q₀ p₀)
      (GenLoop.transAt 0 (baseChange γ q) (baseChange γ p))
      (transAtFreeHomotopy γ q p) ?_ ?_ ?_
    · intro y
      have h0eq : ∀ (r : Ω^ (Fin (n + 1)) X x₀) (z : Fin (n + 1) → unitInterval),
          baseChange (pathTrunc γ 0) r z = baseChange (Path.refl x₀) r z := by
        intro r z
        change (if cubeRadius z ≤ 1 / 2 then _ else _) = if cubeRadius z ≤ 1 / 2 then _ else _
        split_ifs
        · rfl
        · let u := Set.projIcc (0 : ℝ) 1 zero_le_one (2 * cubeRadius z - 1)
          have h0 : (⟨((0 : unitInterval) : ℝ) * (u : ℝ),
              mul_nonneg (0 : unitInterval).2.1 u.2.1,
              mul_le_one₀ (0 : unitInterval).2.2 u.2.1 u.2.2⟩ : unitInterval) = 0 :=
            Subtype.ext (by simp)
          exact (congrArg γ h0).trans γ.source
      rw [transAt_apply_eq q₀ p₀ y]
      change (if (y 0 : ℝ) ≤ 1 / 2 then _ else _) = _
      split_ifs
      · exact h0eq q _
      · exact h0eq p _
    · intro y
      have h1eq : ∀ (r : Ω^ (Fin (n + 1)) X x₀) (z : Fin (n + 1) → unitInterval),
          baseChange (pathTrunc γ 1) r z = baseChange γ r z := by
        intro r z
        change (if cubeRadius z ≤ 1 / 2 then _ else _) = if cubeRadius z ≤ 1 / 2 then _ else _
        split_ifs
        · rfl
        · exact congrArg γ (Subtype.ext (by simp))
      rw [transAt_apply_eq (baseChange γ q) (baseChange γ p) y]
      change (if (y 0 : ℝ) ≤ 1 / 2 then _ else _) = _
      split_ifs
      · exact h1eq q _
      · exact h1eq p _
    · intro t y hy
      have hbd : (GenLoop.transAt 0 (baseChange (pathTrunc γ t) q)
          (baseChange (pathTrunc γ t) p)) y = γ t :=
        (GenLoop.transAt 0 (baseChange (pathTrunc γ t) q)
          (baseChange (pathTrunc γ t) p)).2 y hy
      rw [transAt_apply_eq] at hbd
      exact hbd
  have hqp : GenLoop.Homotopic (GenLoop.transAt 0 q p) (GenLoop.transAt 0 q₀ p₀) := by
    let mk0 : Ω^ (Fin (n + 1)) X x₀ → HomotopyGroup.Pi (n + 1) X x₀ := Quotient.mk _
    have hq : mk0 q = mk0 q₀ := Quotient.sound (baseChange_refl q).symm
    have hp : mk0 p = mk0 p₀ := Quotient.sound (baseChange_refl p).symm
    have hmul : mk0 p * mk0 q = mk0 p₀ * mk0 q₀ := by rw [hp, hq]
    have hm1 : mk0 p * mk0 q = mk0 (GenLoop.transAt 0 q p) :=
      HomotopyGroup.mul_spec (i := (0 : Fin (n + 1)))
    have hm2 : mk0 p₀ * mk0 q₀ = mk0 (GenLoop.transAt 0 q₀ p₀) :=
      HomotopyGroup.mul_spec (i := (0 : Fin (n + 1)))
    rw [hm1, hm2] at hmul
    exact Quotient.exact hmul
  exact (baseChange_homotopic γ hqp).trans h1

private noncomputable def baseChangeMulEquiv.{u} {X : Type u} [TopologicalSpace X] {n : ℕ}
    {x₀ x₁ : X} (γ : Path x₀ x₁) :
    HomotopyGroup.Pi (n + 1) X x₀ ≃* HomotopyGroup.Pi (n + 1) X x₁ where
  toFun := Quotient.lift (fun p => (⟦baseChange γ p⟧ : HomotopyGroup.Pi (n + 1) X x₁))
    (fun _ _ h => Quotient.sound (baseChange_homotopic γ h))
  invFun := Quotient.lift (fun p => (⟦baseChange γ.symm p⟧ : HomotopyGroup.Pi (n + 1) X x₀))
    (fun _ _ h => Quotient.sound (baseChange_homotopic γ.symm h))
  left_inv a := Quotient.inductionOn a (fun p => Quotient.sound (baseChange_symm_cancel γ p))
  right_inv a := Quotient.inductionOn a (fun p => by
    have h := baseChange_symm_cancel γ.symm p
    rw [Path.symm_symm] at h
    exact Quotient.sound h)
  map_mul' a b := Quotient.inductionOn₂ a b (fun p q => by
    let mk0 : Ω^ (Fin (n + 1)) X x₀ → HomotopyGroup.Pi (n + 1) X x₀ := Quotient.mk _
    let mk1 : Ω^ (Fin (n + 1)) X x₁ → HomotopyGroup.Pi (n + 1) X x₁ := Quotient.mk _
    let fLift : HomotopyGroup.Pi (n + 1) X x₀ → HomotopyGroup.Pi (n + 1) X x₁ :=
      Quotient.lift (fun r => mk1 (baseChange γ r))
        (fun _ _ h => Quotient.sound (baseChange_homotopic γ h))
    change fLift (mk0 p * mk0 q) = mk1 (baseChange γ p) * mk1 (baseChange γ q)
    have hm0 : mk0 p * mk0 q = mk0 (GenLoop.transAt 0 q p) :=
      HomotopyGroup.mul_spec (i := (0 : Fin (n + 1)))
    have hm1 : mk1 (baseChange γ p) * mk1 (baseChange γ q) =
        mk1 (GenLoop.transAt 0 (baseChange γ q) (baseChange γ p)) :=
      HomotopyGroup.mul_spec (i := (0 : Fin (n + 1)))
    rw [hm0, hm1]
    exact Quotient.sound (baseChange_transAt γ q p))

private noncomputable def genLoopMap.{u, v} {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ} {x₀ : X}
    (f : C(X, Y)) (p : Ω^ (Fin (n + 1)) X x₀) : Ω^ (Fin (n + 1)) Y (f x₀) :=
  ⟨f.comp p.1, fun y hy => congrArg f (p.2 y hy)⟩

private noncomputable def piMap.{u, v} {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
    (f : C(X, Y)) (x₀ : X) :
    HomotopyGroup.Pi (n + 1) X x₀ →* HomotopyGroup.Pi (n + 1) Y (f x₀) where
  toFun := Quotient.lift (fun p => (⟦genLoopMap f p⟧ : HomotopyGroup.Pi (n + 1) Y (f x₀)))
    (fun p q h => by
      obtain ⟨H⟩ := h
      exact Quotient.sound ⟨⟨⟨⟨fun sy => f (H sy), f.continuous.comp H.continuous⟩,
        fun y => congrArg f (H.apply_zero y),
        fun y => congrArg f (H.apply_one y)⟩,
        fun s y hy => congrArg f (H.eq_fst s hy)⟩⟩)
  map_one' := by
    change ⟦genLoopMap f GenLoop.const⟧ = ⟦GenLoop.const⟧
    apply Quotient.sound
    rfl
  map_mul' a b := Quotient.inductionOn₂ a b (fun p q => by
    let mkX : Ω^ (Fin (n + 1)) X x₀ → HomotopyGroup.Pi (n + 1) X x₀ := Quotient.mk _
    let mkY : Ω^ (Fin (n + 1)) Y (f x₀) → HomotopyGroup.Pi (n + 1) Y (f x₀) := Quotient.mk _
    let fLift : HomotopyGroup.Pi (n + 1) X x₀ → HomotopyGroup.Pi (n + 1) Y (f x₀) :=
      Quotient.lift (fun r => mkY (genLoopMap f r))
        (fun r₁ r₂ h => by
          obtain ⟨H⟩ := h
          exact Quotient.sound ⟨⟨⟨⟨fun sy => f (H sy), f.continuous.comp H.continuous⟩,
            fun y => congrArg f (H.apply_zero y),
            fun y => congrArg f (H.apply_one y)⟩,
            fun s y hy => congrArg f (H.eq_fst s hy)⟩⟩)
    change fLift (mkX p * mkX q) = mkY (genLoopMap f p) * mkY (genLoopMap f q)
    have hmX : mkX p * mkX q = mkX (GenLoop.transAt 0 q p) :=
      HomotopyGroup.mul_spec (i := (0 : Fin (n + 1)))
    have hmY : mkY (genLoopMap f p) * mkY (genLoopMap f q) =
        mkY (GenLoop.transAt 0 (genLoopMap f q) (genLoopMap f p)) :=
      HomotopyGroup.mul_spec (i := (0 : Fin (n + 1)))
    rw [hmX, hmY]
    apply Quotient.sound
    have heq : genLoopMap f (GenLoop.transAt 0 q p) =
        GenLoop.transAt 0 (genLoopMap f q) (genLoopMap f p) := by
      ext y
      change f (if (y 0 : ℝ) ≤ 1 / 2 then _ else _) = if (y 0 : ℝ) ≤ 1 / 2 then _ else _
      split_ifs <;> rfl
    rw [heq])

private lemma piMap_id.{u} {X : Type u} [TopologicalSpace X] {n : ℕ} (x₀ : X)
    (a : HomotopyGroup.Pi (n + 1) X x₀) :
    piMap (ContinuousMap.id X) x₀ a = a :=
  Quotient.inductionOn a (fun _ => rfl)

private lemma piMap_comp.{u, v, w} {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {n : ℕ}
    (g : C(Y, Z)) (f : C(X, Y)) (x₀ : X) (a : HomotopyGroup.Pi (n + 1) X x₀) :
    piMap (g.comp f) x₀ a = piMap g (f x₀) (piMap f x₀ a) :=
  Quotient.inductionOn a (fun _ => rfl)

private lemma piMap_homotopic.{u, v} {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
    {f g : C(X, Y)} (H : ContinuousMap.Homotopy f g) (x₀ : X)
    (a : HomotopyGroup.Pi (n + 1) X x₀) :
    baseChangeMulEquiv (H.evalAt x₀) (piMap f x₀ a) = piMap g x₀ a :=
  Quotient.inductionOn a (fun p => Quotient.sound (freeHomotopy_baseChange (H.evalAt x₀)
    (genLoopMap f p) (genLoopMap g p)
    ⟨fun ty => H (ty.1, p ty.2),
      H.continuous.comp (continuous_fst.prodMk (p.1.continuous.comp continuous_snd))⟩
    (fun y => H.apply_zero (p y))
    (fun y => H.apply_one (p y))
    (fun t y hy => congrArg (fun x => H (t, x)) (p.2 y hy))))

private lemma piMap_baseChange.{u, v} {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
    (f : C(X, Y)) {x₀ x₁ : X} (γ : Path x₀ x₁) (z : HomotopyGroup.Pi (n + 1) X x₀) :
    piMap f x₁ (baseChangeMulEquiv γ z) =
      baseChangeMulEquiv (γ.map f.continuous) (piMap f x₀ z) := by
  refine Quotient.inductionOn z (fun p => ?_)
  apply Quotient.sound
  have heq : genLoopMap f (baseChange γ p) =
      baseChange (γ.map f.continuous) (genLoopMap f p) := by
    ext y
    change f (if cubeRadius y ≤ 1 / 2 then _ else _) = if cubeRadius y ≤ 1 / 2 then _ else _
    split_ifs <;> rfl
  rw [heq]

private noncomputable def piEquivOfHomotopyEquiv.{u, v} {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
    (f : C(X, Y)) (g : C(Y, X))
    (H₁ : ContinuousMap.Homotopy (g.comp f) (ContinuousMap.id X))
    (H₂ : ContinuousMap.Homotopy (f.comp g) (ContinuousMap.id Y))
    {x₀ : X} {y₀ : Y} (α : Path (f x₀) y₀) :
    HomotopyGroup.Pi (n + 1) X x₀ ≃* HomotopyGroup.Pi (n + 1) Y y₀ := by
  have hgf_inj : Function.Injective (piMap (n := n) f x₀) := by
    intro a b hab
    have h1 := piMap_homotopic H₁ x₀ a
    have h2 := piMap_homotopic H₁ x₀ b
    rw [piMap_id, piMap_comp] at h1 h2
    have h3 : piMap (n := n) g (f x₀) (piMap (n := n) f x₀ a) =
        piMap (n := n) g (f x₀) (piMap (n := n) f x₀ b) :=
      congrArg (piMap (n := n) g (f x₀)) hab
    rw [← h1, ← h2, h3]
  have hfg_surj : Function.Surjective (piMap (n := n) f x₀) := by
    intro b
    have hsurj1 : Function.Surjective (piMap (n := n) f (g (f x₀))) := by
      intro w
      let b0 : HomotopyGroup.Pi (n + 1) Y (f x₀) := baseChangeMulEquiv (H₂.evalAt (f x₀)) w
      refine ⟨piMap (n := n) g (f x₀) b0, ?_⟩
      have hw := piMap_homotopic H₂ (f x₀) b0
      rw [piMap_id, piMap_comp] at hw
      exact (baseChangeMulEquiv (H₂.evalAt (f x₀))).injective hw
    let γx : Path (g (f x₀)) x₀ := H₁.evalAt x₀
    let target := (baseChangeMulEquiv (γx.map f.continuous)).symm b
    obtain ⟨u, hu⟩ := hsurj1 target
    refine ⟨baseChangeMulEquiv γx u, ?_⟩
    rw [piMap_baseChange, hu]
    exact (baseChangeMulEquiv (γx.map f.continuous)).apply_symm_apply b
  exact (MulEquiv.ofBijective (piMap (n := n) f x₀) ⟨hgf_inj, hfg_surj⟩).trans
    (baseChangeMulEquiv α)

private lemma piSubsingletonOfContractible.{u} {X : Type u} [TopologicalSpace X] {n : ℕ}
    (x₀ : X) (H : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X x₀)) :
    Subsingleton (HomotopyGroup.Pi (n + 1) X x₀) := by
  refine ⟨fun a b => ?_⟩
  have ha := piMap_homotopic H x₀ a
  have hb := piMap_homotopic H x₀ b
  rw [piMap_id] at ha hb
  have hconst : ∀ z : HomotopyGroup.Pi (n + 1) X x₀,
      piMap (ContinuousMap.const X x₀) x₀ z = 1 := by
    intro z
    exact Quotient.inductionOn z (fun _ => Quotient.sound (GenLoop.Homotopic.refl _))
  rw [hconst a] at ha
  rw [hconst b] at hb
  exact (baseChangeMulEquiv (H.evalAt x₀)).injective (ha.trans hb.symm)

-- ============================================================================
-- Part 2: Geometric realization, universe lifting, and Quillen prism homotopy
-- ============================================================================

private lemma stdSimplex_map_apply {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (s : stdSimplex ℝ α) (j : β) :
    (stdSimplex.map f s).1 j = ∑ i ∈ Finset.univ.filter (fun i => f i = j), s.1 i := by
  change FunOnFinite.linearMap ℝ ℝ f s.1 j = _
  rw [FunOnFinite.linearMap_apply_apply]

private lemma stdSimplex_map_coe {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (s : stdSimplex ℝ α) (j : β) :
    (stdSimplex.map f s) j = ∑ i ∈ Finset.univ.filter (fun i => f i = j), s.1 i :=
  stdSimplex_map_apply f s j

private noncomputable def realizeMap.{u} (X : SSet.{u}) (m : SimplexCategory)
    (σ : X.obj (Opposite.op m)) : C(stdSimplex ℝ (Fin (m.len + 1)), SSet.toTop.obj X) :=
  TopCat.toSSetObjEquiv (SSet.toTop.obj X) (Opposite.op m)
    ((sSetTopAdj.unit.app X).app (Opposite.op m) σ)

private lemma realizeMap_natural.{u} (X : SSet.{u}) {n m : SimplexCategory} (φ : n ⟶ m)
    (σ : X.obj (Opposite.op m)) (x : stdSimplex ℝ (Fin (n.len + 1))) :
    realizeMap X n (X.map φ.op σ) x = realizeMap X m σ (stdSimplex.map φ x) := by
  dsimp only [realizeMap]
  have hnat := CategoryTheory.congr_fun ((sSetTopAdj.unit.app X).naturality φ.op) σ
  dsimp only [types_comp_apply, Functor.id_obj, Functor.id_map, Functor.comp_obj,
    Functor.comp_map] at hnat
  rw [hnat]
  exact TopCat.toSSetObjEquiv_naturality_apply φ _ x

private lemma sSetTop_hom_ext.{u} {X : SSet.{u}} {Y : TopCat.{u}}
    (F₁ F₂ : SSet.toTop.obj X ⟶ Y)
    (h : ∀ (m : SimplexCategory) (σ : X.obj (Opposite.op m))
      (x : stdSimplex ℝ (Fin (m.len + 1))),
      F₁ (realizeMap X m σ x) = F₂ (realizeMap X m σ x)) :
    F₁ = F₂ := by
  apply (sSetTopAdj.homEquiv X Y).injective
  ext m σ
  apply (TopCat.toSSetObjEquiv Y m).injective
  ext x
  have h1 : TopCat.toSSetObjEquiv Y m ((sSetTopAdj.homEquiv X Y F₁).app m σ) x =
      F₁ (realizeMap X m.unop σ x) := rfl
  have h2 : TopCat.toSSetObjEquiv Y m ((sSetTopAdj.homEquiv X Y F₂).app m σ) x =
      F₂ (realizeMap X m.unop σ x) := rfl
  exact (h1.trans (h m.unop σ x)).trans h2.symm

private lemma sSetTop_desc.{u} (X : SSet.{u}) (Y : TopCat.{u})
    (g : ∀ (m : SimplexCategory), X.obj (Opposite.op m) →
      C(stdSimplex ℝ (Fin (m.len + 1)), Y))
    (hnat : ∀ {n m : SimplexCategory} (φ : n ⟶ m) (σ : X.obj (Opposite.op m))
      (x : stdSimplex ℝ (Fin (n.len + 1))),
      g n (X.map φ.op σ) x = g m σ (stdSimplex.map φ x)) :
    ∃ F : SSet.toTop.obj X ⟶ Y,
      ∀ (m : SimplexCategory) (σ : X.obj (Opposite.op m))
        (x : stdSimplex ℝ (Fin (m.len + 1))),
        F (realizeMap X m σ x) = g m σ x := by
  let α : X ⟶ TopCat.toSSet.obj Y :=
    { app := fun m => TypeCat.ofHom (fun σ => (TopCat.toSSetObjEquiv Y m).symm (g m.unop σ))
      naturality := fun {m n} φ => by
        rcases m with ⟨m⟩
        rcases n with ⟨n⟩
        rcases φ with ⟨φ⟩
        ext σ
        apply (TopCat.toSSetObjEquiv Y (Opposite.op n)).injective
        ext x
        change TopCat.toSSetObjEquiv Y (Opposite.op n)
            ((TopCat.toSSetObjEquiv Y (Opposite.op n)).symm (g n (X.map φ.op σ))) x =
          TopCat.toSSetObjEquiv Y (Opposite.op n)
            ((TopCat.toSSet.obj Y).map φ.op
              ((TopCat.toSSetObjEquiv Y (Opposite.op m)).symm (g m σ))) x
        rw [Equiv.apply_symm_apply, TopCat.toSSetObjEquiv_naturality_apply,
          Equiv.apply_symm_apply]
        exact hnat φ σ x }
  let F : SSet.toTop.obj X ⟶ Y := (sSetTopAdj.homEquiv X Y).symm α
  refine ⟨F, ?_⟩
  intro m σ x
  have hα : sSetTopAdj.homEquiv X Y F = α := (sSetTopAdj.homEquiv X Y).apply_symm_apply α
  have h2 : F (realizeMap X m σ x) =
      TopCat.toSSetObjEquiv Y (Opposite.op m)
        ((sSetTopAdj.homEquiv X Y F).app (Opposite.op m) σ) x := rfl
  rw [h2, hα]
  change TopCat.toSSetObjEquiv Y (Opposite.op m)
    ((TopCat.toSSetObjEquiv Y (Opposite.op m)).symm (g m σ)) x = g m σ x
  rw [Equiv.apply_symm_apply]

private def IndiscreteProp.{u} : Type u := ULift.{u} Prop

private def IndiscreteProp.mk.{u} (p : Prop) : IndiscreteProp.{u} := ULift.up p

private def IndiscreteProp.val.{u} (x : IndiscreteProp.{u}) : Prop := x.down

private lemma realize_surjective.{u} (X : SSet.{u}) (y : SSet.toTop.obj X) :
    ∃ (m : SimplexCategory) (σ : X.obj (Opposite.op m)) (x : stdSimplex ℝ (Fin (m.len + 1))),
      realizeMap X m σ x = y := by
  let _ : TopologicalSpace IndiscreteProp.{u} := ⊤
  let Y : TopCat.{u} := TopCat.of IndiscreteProp.{u}
  let F₁ : SSet.toTop.obj X ⟶ Y := TopCat.ofHom
    ⟨fun z => IndiscreteProp.mk (∃ m σ x, realizeMap X m σ x = z), continuous_top⟩
  let F₂ : SSet.toTop.obj X ⟶ Y := TopCat.ofHom
    ⟨fun _ => IndiscreteProp.mk True, continuous_top⟩
  have heq : F₁ = F₂ := sSetTop_hom_ext F₁ F₂ (fun m σ x => by
    apply congrArg IndiscreteProp.mk
    exact propext ⟨fun _ => trivial, fun _ => ⟨m, σ, x, rfl⟩⟩)
  have hy := congrArg (fun f : SSet.toTop.obj X ⟶ Y => IndiscreteProp.val (f y)) heq
  exact hy.mpr trivial

private lemma sSetMap_realize.{u} {X Y : SSet.{u}} (f : X ⟶ Y)
    (m : SimplexCategory) (σ : X.obj (Opposite.op m)) (x : stdSimplex ℝ (Fin (m.len + 1))) :
    (SSet.toTop.{u}.map f) (realizeMap X m σ x) =
      realizeMap Y m (f.app (Opposite.op m) σ) x := by
  have hnat := CategoryTheory.congr_fun
    (NatTrans.congr_app (sSetTopAdj.unit.naturality f) (Opposite.op m)) σ
  have h2 := congrArg (fun s => (TopCat.toSSetObjEquiv (SSet.toTop.obj Y) (Opposite.op m) s) x) hnat
  exact h2.symm

private lemma sset_ulift_homeo.{u, v} (X : SSet.{v}) :
    ∃ (eFwd : C(SSet.toTop.{v}.obj X, SSet.toTop.{max u v}.obj (SSet.uliftFunctor.{u, v}.obj X)))
      (eBack : C(SSet.toTop.{max u v}.obj (SSet.uliftFunctor.{u, v}.obj X), SSet.toTop.{v}.obj X)),
      eFwd.comp eBack = ContinuousMap.id _ ∧
      eBack.comp eFwd = ContinuousMap.id _ ∧
      (∀ m σ x, eFwd (realizeMap X m σ x) =
        realizeMap (SSet.uliftFunctor.{u, v}.obj X) m (ULift.up σ) x) := by
  let Xu : SSet.{max u v} := SSet.uliftFunctor.{u, v}.obj X
  let Yv : TopCat.{max u v} := TopCat.of (ULift.{u, v} (SSet.toTop.{v}.obj X))
  obtain ⟨FBack, hFBack⟩ := sSetTop_desc Xu Yv
    (fun m σ => ⟨fun x => ULift.up (realizeMap X m σ.down x),
      Homeomorph.ulift.symm.continuous.comp (realizeMap X m σ.down).continuous⟩)
    (fun {n m} φ σ x => congrArg ULift.up (realizeMap_natural X φ σ.down x))
  let eBack : C(SSet.toTop.{max u v}.obj Xu, SSet.toTop.{v}.obj X) :=
    ⟨fun y => (FBack y).down, Homeomorph.ulift.continuous.comp FBack.hom.continuous⟩
  have heBack_real : ∀ m σ x, eBack (realizeMap Xu m σ x) = realizeMap X m σ.down x :=
    fun m σ x => congrArg ULift.down (hFBack m σ x)
  let LStd : SimplexCategory ⥤ SSet.{v} := SSet.stdSimplex.{v}
  let G1 : SSet.{v} ⥤ TopCat.{max u v} := SSet.toTop.{v} ⋙ TopCat.uliftFunctor.{u, v}
  let G2 : SSet.{v} ⥤ TopCat.{max u v} := SSet.uliftFunctor.{u, v} ⋙ SSet.toTop.{max u v}
  let isoSimpTop : SimplexCategory.toTop.{v} ⋙ TopCat.uliftFunctor.{u, v} ⟶
      SimplexCategory.toTop.{max u v} :=
    { app := fun m => TopCat.ofHom
        ⟨fun x => ULift.up x.down.down,
          continuous_uliftUp.comp (continuous_uliftDown.comp continuous_uliftDown)⟩
      naturality := fun _ _ _ => rfl }
  let liftStd : ∀ (m : SimplexCategory),
      SSet.stdSimplex.{max u v}.obj m ⟶
        SSet.uliftFunctor.{u, v}.obj (SSet.stdSimplex.{v}.obj m) := fun m =>
    { app := fun n => TypeCat.ofHom
        (fun f : (SSet.stdSimplex.{max u v}.obj m).obj n => ULift.up.{u} (ULift.up.{v} f.down))
      naturality := fun _ _ _ => rfl }
  let β : SimplexCategory.toTop.{v} ⋙ TopCat.uliftFunctor.{u, v} ⟶ LStd ⋙ G2 :=
    { app := fun m =>
        isoSimpTop.app m ≫ SSet.toTopSimplex.{max u v}.inv.app m ≫
          SSet.toTop.{max u v}.map (liftStd m)
      naturality := fun {n m} φ => by
        have h1 := SSet.toTopSimplex.{max u v}.inv.naturality φ
        have hnat_iso := isoSimpTop.naturality φ
        dsimp only [G2, LStd, Functor.comp_obj, Functor.comp_map] at hnat_iso ⊢
        rw [← Category.assoc, ← Category.assoc, hnat_iso, Category.assoc, Category.assoc,
          Category.assoc]
        apply congrArg (isoSimpTop.app n ≫ ·)
        rw [← Category.assoc, h1, Category.assoc, Category.assoc]
        apply congrArg (SSet.toTopSimplex.{max u v}.inv.app n ≫ ·)
        change SSet.toTop.{max u v}.map (SSet.stdSimplex.{max u v}.map φ) ≫
            SSet.toTop.{max u v}.map (liftStd m) =
          SSet.toTop.{max u v}.map (liftStd n) ≫
            SSet.toTop.{max u v}.map (SSet.uliftFunctor.{u, v}.map (SSet.stdSimplex.{v}.map φ))
        rw [← SSet.toTop.{max u v}.map_comp, ← SSet.toTop.{max u v}.map_comp]
        rfl }
  let α : SimplexCategory.toTop.{v} ⋙ TopCat.uliftFunctor.{u, v} ⟶ LStd ⋙ G1 :=
    Functor.whiskerRight SSet.toTopSimplex.{v}.inv TopCat.uliftFunctor.{u, v} ≫
      (Functor.associator LStd SSet.toTop.{v} TopCat.uliftFunctor.{u, v}).hom
  let _ : LStd.HasPointwiseLeftKanExtension SimplexCategory.toTop.{v} := fun _ => inferInstance
  let _ : TopCat.uliftFunctor.{u, v}.PreservesPointwiseLeftKanExtension
      SimplexCategory.toTop.{v} LStd := fun Y =>
    Functor.preservesPointwiseLeftKanExtensionAtOfPreservesColimit
      TopCat.uliftFunctor.{u, v} SimplexCategory.toTop.{v} LStd Y
  let _ : TopCat.uliftFunctor.{u, v}.PreservesLeftKanExtension SimplexCategory.toTop.{v} LStd :=
    Functor.preservesPointwiseLKEOfHasPointwiseAndPreservesPointwise
      TopCat.uliftFunctor.{u, v} SimplexCategory.toTop.{v} LStd
  have : G1.IsLeftKanExtension α :=
    Functor.PreservesLeftKanExtension.preserves (G := TopCat.uliftFunctor.{u, v})
      SSet.toTop.{v} SSet.toTopSimplex.{v}.inv
  let natFwd : G1 ⟶ G2 := G1.descOfIsLeftKanExtension α G2 β
  let FFwd : TopCat.uliftFunctor.{u, v}.obj (SSet.toTop.{v}.obj X) ⟶ SSet.toTop.{max u v}.obj Xu :=
    natFwd.app X
  let eFwd : C(SSet.toTop.{v}.obj X, SSet.toTop.{max u v}.obj Xu) :=
    ⟨fun y => FFwd (ULift.up y), FFwd.hom.continuous.comp Homeomorph.ulift.symm.continuous⟩
  have heFwd_real : ∀ m σ x, eFwd (realizeMap X m σ x) = realizeMap Xu m (ULift.up σ) x := by
    intro m σ x
    have hfac : α.app m ≫ natFwd.app (LStd.obj m) = β.app m :=
      Functor.descOfIsLeftKanExtension_fac_app (F' := G1) α G2 β m
    have hnatX : G1.map (SSet.yonedaEquiv.symm σ) ≫ natFwd.app X =
        natFwd.app (LStd.obj m) ≫ G2.map (SSet.yonedaEquiv.symm σ) :=
      natFwd.naturality (SSet.yonedaEquiv.symm σ)
    have hmor : liftStd m ≫ SSet.uliftFunctor.{u, v}.map (SSet.yonedaEquiv.symm σ) =
        SSet.yonedaEquiv.symm (ULift.up σ : Xu.obj (Opposite.op m)) := by
      ext n f
      rfl
    have hmor_top : α.app m ≫ G1.map (SSet.yonedaEquiv.symm σ) ≫ FFwd =
        isoSimpTop.app m ≫ SSet.toTopSimplex.{max u v}.inv.app m ≫
          SSet.toTop.{max u v}.map (SSet.yonedaEquiv.symm (ULift.up σ : Xu.obj (Opposite.op m))) := by
      dsimp only [FFwd]
      rw [hnatX, ← Category.assoc (α.app m), hfac]
      dsimp only [β, G2, Functor.comp_map]
      rw [Category.assoc, Category.assoc, ← SSet.toTop.{max u v}.map_comp, hmor]
    have hunit : realizeMap X m σ x =
        (SSet.toTop.{v}.map (SSet.yonedaEquiv.symm σ))
          (SSet.toTopSimplex.{v}.inv.app m (ULift.up.{v} x)) := by
      dsimp only [realizeMap]
      have hd := sSetTopAdj_unit_app_app_down X (Opposite.op m) σ
      change (((sSetTopAdj.unit.app X).app (Opposite.op m) σ).down.hom) (ULift.up.{v} x) = _
      rw [hd]
      rfl
    have hunitU : realizeMap Xu m (ULift.up σ) x =
        (SSet.toTop.{max u v}.map (SSet.yonedaEquiv.symm (ULift.up σ : Xu.obj (Opposite.op m))))
          (SSet.toTopSimplex.{max u v}.inv.app m (ULift.up.{max u v} x)) := by
      dsimp only [realizeMap]
      have hd := sSetTopAdj_unit_app_app_down Xu (Opposite.op m) (ULift.up σ)
      change (((sSetTopAdj.unit.app Xu).app (Opposite.op m) (ULift.up σ)).down.hom)
        (ULift.up.{max u v} x) = _
      rw [hd]
      rfl
    rw [hunit, hunitU]
    exact congrArg (fun k : (SimplexCategory.toTop.{v} ⋙ TopCat.uliftFunctor.{u, v}).obj m ⟶
        SSet.toTop.{max u v}.obj Xu => k (ULift.up.{u} (ULift.up.{v} x))) hmor_top
  refine ⟨eFwd, eBack, ?_, ?_, heFwd_real⟩
  · ext y
    obtain ⟨m, σ, x, rfl⟩ := realize_surjective Xu y
    change eFwd (eBack (realizeMap Xu m σ x)) = realizeMap Xu m σ x
    rw [heBack_real, heFwd_real]
    rfl
  · ext y
    obtain ⟨m, σ, x, rfl⟩ := realize_surjective X y
    change eBack (eFwd (realizeMap X m σ x)) = realizeMap X m σ x
    rw [heFwd_real]
    exact heBack_real m (ULift.up σ) x

private lemma simplex_δ_apply {m : ℕ} (k : Fin (m + 2)) (j : Fin (m + 1)) :
    (SimplexCategory.δ k : SimplexCategory.mk m ⟶ SimplexCategory.mk (m + 1)) j =
      k.succAbove j := rfl

private lemma simplex_mkHom_apply {n m : SimplexCategory} (f : Fin (n.len + 1) →o Fin (m.len + 1))
    (j : Fin (n.len + 1)) :
    (SimplexCategory.mkHom f : n ⟶ m) j = f j := rfl

-- Quillen's prism homotopy theorem for natural transformations of functors

private def twoBranch.{u} {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D]
    (F₁ F₂ : C ⥤ D) (b : Bool) (c : C) : D :=
  match b with
  | false => F₁.obj c
  | true => F₂.obj c

private def twoBranchMap.{u} {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D]
    {F₁ F₂ : C ⥤ D} (η : F₁ ⟶ F₂) {b₁ b₂ : Bool} (hb : b₁ ≤ b₂) {c₁ c₂ : C} (f : c₁ ⟶ c₂) :
    twoBranch F₁ F₂ b₁ c₁ ⟶ twoBranch F₁ F₂ b₂ c₂ :=
  match b₁, b₂, hb with
  | false, false, _ => F₁.map f
  | false, true, _ => F₁.map f ≫ η.app c₂
  | true, true, _ => F₂.map f

private lemma twoBranchMap_id.{u} {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D]
    {F₁ F₂ : C ⥤ D} (η : F₁ ⟶ F₂) (b : Bool) (c : C) :
    twoBranchMap η (le_refl b) (𝟙 c) = 𝟙 (twoBranch F₁ F₂ b c) := by
  cases b <;> simp [twoBranchMap, twoBranch]

private lemma twoBranchMap_comp.{u} {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D]
    {F₁ F₂ : C ⥤ D} (η : F₁ ⟶ F₂) {b₁ b₂ b₃ : Bool} (h₁₂ : b₁ ≤ b₂) (h₂₃ : b₂ ≤ b₃)
    {c₁ c₂ c₃ : C} (f : c₁ ⟶ c₂) (g : c₂ ⟶ c₃) :
    twoBranchMap η (le_trans h₁₂ h₂₃) (f ≫ g) =
      twoBranchMap η h₁₂ f ≫ twoBranchMap η h₂₃ g := by
  cases b₁ <;> cases b₂ <;> cases b₃
  · exact F₁.map_comp f g
  · dsimp only [twoBranchMap, twoBranch]; rw [F₁.map_comp, Category.assoc]
  · exact absurd h₂₃ (by decide)
  · dsimp only [twoBranchMap, twoBranch]; rw [F₁.map_comp, Category.assoc, η.naturality, ← Category.assoc]
  · exact absurd h₁₂ (by decide)
  · exact absurd h₁₂ (by decide)
  · exact absurd h₂₃ (by decide)
  · exact F₂.map_comp f g

private def prismIdx {m : ℕ} (k : Fin (m + 1)) (j : Fin (m + 2)) : Fin (m + 1) :=
  if h : j.val ≤ k.val then ⟨j.val, by omega⟩ else ⟨j.val - 1, by omega⟩

private lemma prismIdx_mono {m : ℕ} (k : Fin (m + 1)) : Monotone (prismIdx k) := by
  intro a b hab
  simp only [prismIdx, Fin.le_def] at hab ⊢
  split_ifs <;> simp <;> omega

private lemma prismFlag_mono {m : ℕ} (k : Fin (m + 1)) :
    Monotone (fun j : Fin (m + 2) => decide (k.val < j.val)) := by
  intro a b hab
  simp only [Fin.le_def] at hab
  by_cases ha : k.val < a.val
  · simp [ha, show k.val < b.val by omega]
  · simp [ha]

private def prismSimplex.{u} {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D]
    {F₁ F₂ : C ⥤ D} (η : F₁ ⟶ F₂) {m : SimplexCategory}
    (σ : (CategoryTheory.nerve C).obj (Opposite.op m)) (k : Fin (m.len + 1)) :
    (CategoryTheory.nerve D).obj (Opposite.op (SimplexCategory.mk (m.len + 1))) where
  obj j := twoBranch F₁ F₂ (decide (k.val < j.val)) (σ.obj (prismIdx k j))
  map {a b} f :=
    twoBranchMap η (prismFlag_mono k (leOfHom f)) (σ.map (homOfLE (prismIdx_mono k (leOfHom f))))
  map_id a := by
    change twoBranchMap η _ (σ.map (𝟙 (prismIdx k a))) = _
    rw [σ.map_id]
    exact twoBranchMap_id η _ _
  map_comp {a b c} f g := by
    have hcomp : σ.map (homOfLE (prismIdx_mono k (leOfHom (f ≫ g)))) =
        σ.map (homOfLE (prismIdx_mono k (leOfHom f))) ≫
          σ.map (homOfLE (prismIdx_mono k (leOfHom g))) := by
      rw [← σ.map_comp]; rfl
    rw [hcomp]
    exact twoBranchMap_comp η _ _ _ _

private lemma composableArrows_ext_twoBranch.{u} {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D]
    {F₁ F₂ : C ⥤ D} (η : F₁ ⟶ F₂) {p : SimplexCategory}
    {τ₁ τ₂ : (CategoryTheory.nerve D).obj (Opposite.op p)}
    (b₁ b₂ : Fin (p.len + 1) → Bool)
    (c₁ c₂ : Fin (p.len + 1) → C)
    (f₁ : ∀ {i j : Fin (p.len + 1)}, i ≤ j → (c₁ i ⟶ c₁ j))
    (f₂ : ∀ {i j : Fin (p.len + 1)}, i ≤ j → (c₂ i ⟶ c₂ j))
    (hb₁ : Monotone b₁) (hb₂ : Monotone b₂)
    (hobj₁ : ∀ j, τ₁.obj j = twoBranch F₁ F₂ (b₁ j) (c₁ j))
    (hobj₂ : ∀ j, τ₂.obj j = twoBranch F₁ F₂ (b₂ j) (c₂ j))
    (hmap₁ : ∀ {i j} (h : i ≤ j), τ₁.map (homOfLE h) =
      eqToHom (hobj₁ i) ≫ twoBranchMap η (hb₁ h) (f₁ h) ≫ eqToHom (hobj₁ j).symm)
    (hmap₂ : ∀ {i j} (h : i ≤ j), τ₂.map (homOfLE h) =
      eqToHom (hobj₂ i) ≫ twoBranchMap η (hb₂ h) (f₂ h) ≫ eqToHom (hobj₂ j).symm)
    (hb : b₁ = b₂) (hc : c₁ = c₂)
    (hf : ∀ {i j} (h : i ≤ j),
      f₁ h = eqToHom (congrFun hc i) ≫ f₂ h ≫ eqToHom (congrFun hc j).symm) :
    τ₁ = τ₂ := by
  subst hb; subst hc
  apply CategoryTheory.Functor.ext
  · intro i j g
    have hle : i ≤ j := leOfHom g
    have hg : g = homOfLE hle := Subsingleton.elim _ _
    subst hg
    rw [hmap₁ hle, hmap₂ hle]
    have hfeq : f₁ hle = f₂ hle := by simpa using hf hle
    rw [hfeq]
    simp
  · intro j
    exact (hobj₁ j).trans (hobj₂ j).symm

private def tailSum {m : ℕ} (x : stdSimplex ℝ (Fin (m + 1))) (r : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => r ≤ i.val), x.1 i

private lemma continuous_tailSum {m : ℕ} (r : ℕ) :
    Continuous (fun x : stdSimplex ℝ (Fin (m + 1)) => tailSum x r) :=
  continuous_finsetSum _ (fun i _ => (continuous_apply i).comp continuous_subtype_val)

private lemma tailSum_zero {m : ℕ} (x : stdSimplex ℝ (Fin (m + 1))) : tailSum x 0 = 1 := by
  unfold tailSum
  have hfilt : Finset.univ.filter (fun i : Fin (m + 1) => 0 ≤ i.val) = Finset.univ := by
    ext i; simp
  rw [hfilt]
  exact x.2.2

private lemma tailSum_end {m : ℕ} (x : stdSimplex ℝ (Fin (m + 1))) : tailSum x (m + 1) = 0 := by
  unfold tailSum
  have hfilt : Finset.univ.filter (fun i : Fin (m + 1) => m + 1 ≤ i.val) = ∅ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    omega
  rw [hfilt, Finset.sum_empty]

private lemma tailSum_succ {m : ℕ} (x : stdSimplex ℝ (Fin (m + 1))) (k : Fin (m + 1)) :
    tailSum x k.val = x.1 k + tailSum x (k.val + 1) := by
  unfold tailSum
  have hfilt : Finset.univ.filter (fun i : Fin (m + 1) => k.val ≤ i.val) =
      insert k (Finset.univ.filter (fun i : Fin (m + 1) => k.val + 1 ≤ i.val)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hfilt, Finset.sum_insert]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  omega

private lemma tailSum_antitone {m : ℕ} (x : stdSimplex ℝ (Fin (m + 1))) {r s : ℕ} (h : r ≤ s) :
    tailSum x s ≤ tailSum x r := by
  unfold tailSum
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) (fun i _ _ => x.2.1 i)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  omega

private lemma exists_prism_piece {m : ℕ} (x : stdSimplex ℝ (Fin (m + 1))) (t : unitInterval) :
    ∃ k : Fin (m + 1), tailSum x (k.val + 1) ≤ (t : ℝ) ∧ (t : ℝ) ≤ tailSum x k.val := by
  have hbase : ∀ r : ℕ, r ≤ m → (t : ℝ) ≤ tailSum x r →
      ∃ k : Fin (m + 1), tailSum x (k.val + 1) ≤ (t : ℝ) ∧ (t : ℝ) ≤ tailSum x k.val := by
    intro r
    induction hd : (m - r) generalizing r with
    | zero =>
      intro hr hle
      have hrm : r = m := by omega
      rw [hrm] at hle
      refine ⟨Fin.last m, ?_, ?_⟩
      · rw [Fin.val_last, tailSum_end]; exact t.2.1
      · rw [Fin.val_last]; exact hle
    | succ d ih =>
      intro hr hle
      by_cases hnext : tailSum x (r + 1) ≤ (t : ℝ)
      · exact ⟨⟨r, by omega⟩, hnext, hle⟩
      · push Not at hnext
        exact ih (r + 1) (by omega) (by omega) (le_of_lt hnext)
  exact hbase 0 (Nat.zero_le _) (by rw [tailSum_zero]; exact t.2.2)

private def prismPt {m : ℕ} (k : Fin (m + 1)) (t : unitInterval) (x : stdSimplex ℝ (Fin (m + 1)))
    (h1 : tailSum x (k.val + 1) ≤ (t : ℝ)) (h2 : (t : ℝ) ≤ tailSum x k.val) :
    stdSimplex ℝ (Fin (m + 2)) :=
  ⟨fun j =>
      if hlt : j.val < k.val then x.1 ⟨j.val, by omega⟩
      else if heq : j.val = k.val then tailSum x k.val - (t : ℝ)
      else if heq1 : j.val = k.val + 1 then (t : ℝ) - tailSum x (k.val + 1)
      else x.1 ⟨j.val - 1, by omega⟩,
    by
      intro j
      dsimp only
      split_ifs
      · exact x.2.1 _
      · linarith
      · linarith
      · exact x.2.1 _,
    by
      have hklt : k.val < m + 1 := k.isLt
      have hsplit : (∑ j : Fin (m + 2),
          (if hlt : j.val < k.val then x.1 ⟨j.val, by omega⟩
           else if heq : j.val = k.val then tailSum x k.val - (t : ℝ)
           else if heq1 : j.val = k.val + 1 then (t : ℝ) - tailSum x (k.val + 1)
           else x.1 ⟨j.val - 1, by omega⟩)) =
          (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i.val < k.val), x.1 i) +
          (tailSum x k.val - (t : ℝ)) + ((t : ℝ) - tailSum x (k.val + 1)) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => k.val + 1 ≤ i.val), x.1 i) := by
        let f : Fin (m + 2) → ℝ := fun j =>
          if hlt : j.val < k.val then x.1 ⟨j.val, by omega⟩
          else if heq : j.val = k.val then tailSum x k.val - (t : ℝ)
          else if heq1 : j.val = k.val + 1 then (t : ℝ) - tailSum x (k.val + 1)
          else x.1 ⟨j.val - 1, by omega⟩
        change ∑ j : Fin (m + 2), f j = _
        have hunion : (Finset.univ : Finset (Fin (m + 2))) =
            (Finset.univ.filter (fun j : Fin (m + 2) => j.val < k.val)) ∪
            ({⟨k.val, by omega⟩, ⟨k.val + 1, by omega⟩} ∪
              Finset.univ.filter (fun j : Fin (m + 2) => k.val + 1 < j.val)) := by
          ext j
          simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff, true_and, true_iff]
          omega
        rw [hunion, Finset.sum_union, Finset.sum_union, Finset.sum_pair]
        · have hs1 : (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => j.val < k.val), f j) =
              ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i.val < k.val), x.1 i := by
            refine Finset.sum_bij
              (fun j hj => ⟨j.val, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega⟩)
              ?_ ?_ ?_ ?_
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
            · intro j₁ _ j₂ _ heq
              exact Fin.ext (congrArg (Fin.val (n := m + 1)) heq)
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              exact ⟨⟨i.val, by omega⟩, by simp [hi], Fin.ext rfl⟩
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              simp [f, hj]
          have hs2 : (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => k.val + 1 < j.val), f j) =
              ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => k.val + 1 ≤ i.val), x.1 i := by
            refine Finset.sum_bij (fun j _ => ⟨j.val - 1, by omega⟩) ?_ ?_ ?_ ?_
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
            · intro j₁ hj₁ j₂ hj₂ heq
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
              have hval : j₁.val - 1 = j₂.val - 1 := congrArg (Fin.val (n := m + 1)) heq
              exact Fin.ext (by omega)
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              exact ⟨⟨i.val + 1, by omega⟩, by simp; omega, Fin.ext (by simp)⟩
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              have h1' : ¬ j.val < k.val := by omega
              have h2' : ¬ j.val = k.val := by omega
              have h3' : ¬ j.val = k.val + 1 := by omega
              simp [f, h1', h2', h3']
          have fk : f ⟨k.val, by omega⟩ = tailSum x k.val - (t : ℝ) := by simp [f]
          have fk1 : f ⟨k.val + 1, by omega⟩ = (t : ℝ) - tailSum x (k.val + 1) := by
            have h1' : ¬ k.val + 1 < k.val := by omega
            simp [f, h1']
          rw [hs1, hs2, fk, fk1]
          ring
        · intro heq; have := congrArg Fin.val heq; simp at this
        · rw [Finset.disjoint_left]
          intro j hj1 hj2
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
            true_and, Fin.ext_iff] at hj1 hj2
          omega
        · rw [Finset.disjoint_left]
          intro j hj1 hj2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hj1 hj2
          omega
      rw [hsplit]
      have htot : (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i.val < k.val), x.1 i) +
          tailSum x k.val = 1 := by
        unfold tailSum
        rw [← Finset.sum_union]
        · have hun : Finset.univ.filter (fun i : Fin (m + 1) => i.val < k.val) ∪
              Finset.univ.filter (fun i : Fin (m + 1) => k.val ≤ i.val) = Finset.univ := by
            ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              iff_true]; omega
          rw [hun]
          exact x.2.2
        · rw [Finset.disjoint_left]
          intro i hi1 hi2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
          omega
      have htail1 : ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => k.val + 1 ≤ i.val), x.1 i =
          tailSum x (k.val + 1) := rfl
      rw [htail1]
      linarith⟩

private lemma continuous_of_finite_closed_cover.{u, v} {Z : Type u} {W : Type v}
    [TopologicalSpace Z] [TopologicalSpace W] {ι : Type} [Fintype ι]
    (R : ι → Set Z) (hclosed : ∀ i, IsClosed (R i)) (hcov : ∀ z : Z, ∃ i, z ∈ R i)
    (h : Z → W) (hcont : ∀ i, ContinuousOn h (R i)) : Continuous h := by
  rw [continuous_iff_isClosed]
  intro C hC
  have heq : h ⁻¹' C = ⋃ i : ι, (R i ∩ h ⁻¹' C) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hz
      obtain ⟨i, hi⟩ := hcov z
      exact ⟨i, hi, hz⟩
    · rintro ⟨_, _, hz⟩
      exact hz
  rw [heq]
  refine isClosed_iUnion_of_finite (fun i => ?_)
  obtain ⟨U, hU, hpre⟩ := (continuousOn_iff_isClosed.mp (hcont i)) C hC
  rw [Set.inter_comm]
  rw [hpre]
  exact hU.inter (hclosed i)

private noncomputable def natTrans_homotopy.{u} {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D]
    {F₁ F₂ : C ⥤ D} (η : F₁ ⟶ F₂) :
    ContinuousMap.Homotopy
      (SSet.toTop.{u + 1}.map (CategoryTheory.nerveMap F₁)).hom
      (SSet.toTop.{u + 1}.map (CategoryTheory.nerveMap F₂)).hom := by
  classical
  let X : SSet.{u + 1} := CategoryTheory.nerve C
  let Y : SSet.{u + 1} := CategoryTheory.nerve D
  let piece : ∀ (m : SimplexCategory) (σ : X.obj (Opposite.op m)) (k : Fin (m.len + 1))
      (t : unitInterval) (x : stdSimplex ℝ (Fin (m.len + 1))),
      tailSum x (k.val + 1) ≤ (t : ℝ) → (t : ℝ) ≤ tailSum x k.val → SSet.toTop.obj Y :=
    fun m σ k t x h1 h2 =>
      realizeMap Y (SimplexCategory.mk (m.len + 1)) (prismSimplex η σ k) (prismPt k t x h1 h2)
  have hadj : ∀ (m : SimplexCategory) (σ : X.obj (Opposite.op m))
      (k : Fin (m.len + 1)) (hk : k.val + 1 < m.len + 1)
      (t : unitInterval) (x : stdSimplex ℝ (Fin (m.len + 1)))
      (ht : (t : ℝ) = tailSum x (k.val + 1)),
      piece m σ k t x (le_of_eq ht.symm)
        (by rw [ht]; exact tailSum_antitone x (Nat.le_succ _)) =
      piece m σ ⟨k.val + 1, hk⟩ t x
        (by rw [ht]; exact tailSum_antitone x (Nat.le_succ _))
        (le_of_eq ht) := by
    intro m σ k hk t x ht
    dsimp only [piece]
    have hlen_m : (SimplexCategory.mk (m.len + 1)).len = m.len + 1 := rfl
    let face : m ⟶ SimplexCategory.mk (m.len + 1) :=
      SimplexCategory.δ (⟨k.val + 1, by omega⟩ : Fin (m.len + 2))
    have hsimp : Y.map face.op (prismSimplex η σ k) =
        Y.map face.op (prismSimplex η σ ⟨k.val + 1, hk⟩) := by
      let b₁ : Fin (m.len + 1) → Bool := fun j => decide (k.val < (face j).val)
      let b₂ : Fin (m.len + 1) → Bool := fun j => decide (k.val + 1 < (face j).val)
      let c₁ : Fin (m.len + 1) → C := fun j => σ.obj (prismIdx k (face j))
      let c₂ : Fin (m.len + 1) → C := fun j => σ.obj (prismIdx ⟨k.val + 1, hk⟩ (face j))
      have hb_eq : b₁ = b₂ := by
        funext j
        simp only [b₁, b₂, face, simplex_δ_apply, Fin.succAbove]
        split_ifs with hlt
        · simp only [Fin.lt_def, Fin.val_castSucc] at hlt ⊢
          have : ¬ k.val < j.val := by omega
          have : ¬ k.val + 1 < j.val := by omega
          simp [*]
        · simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hlt ⊢
          have : k.val < j.val + 1 := by omega
          have : k.val + 1 < j.val + 1 := by omega
          simp [*]
      have hidx_eq : ∀ j : Fin (m.len + 1),
          prismIdx k (face j) = prismIdx ⟨k.val + 1, hk⟩ (face j) := by
        intro j
        apply Fin.ext
        by_cases hj : j.val < k.val + 1
        · have hfj : (face j).val = j.val := by
            simp only [face, simplex_δ_apply, Fin.succAbove]
            rw [if_pos (by simp only [Fin.lt_def, Fin.val_castSucc]; omega)]
            rfl
          simp only [prismIdx, hfj, dif_pos (show j.val ≤ k.val by omega),
            dif_pos (show j.val ≤ (⟨k.val + 1, hk⟩ : Fin (m.len + 1)).val by simp; omega)]
        · have hfj : (face j).val = j.val + 1 := by
            simp only [face, simplex_δ_apply, Fin.succAbove]
            rw [if_neg (by simp only [Fin.lt_def, Fin.val_castSucc]; omega)]
            rfl
          simp only [prismIdx, hfj, dif_neg (show ¬ j.val + 1 ≤ k.val by omega),
            dif_neg (show ¬ j.val + 1 ≤ (⟨k.val + 1, hk⟩ : Fin (m.len + 1)).val by simp; omega)]
      have hc_eq : c₁ = c₂ := funext (fun j => congrArg σ.obj (hidx_eq j))
      exact composableArrows_ext_twoBranch η b₁ b₂ c₁ c₂
        (fun h => σ.map (homOfLE (prismIdx_mono k (face.toOrderHom.monotone h))))
        (fun h => σ.map (homOfLE (prismIdx_mono ⟨k.val + 1, hk⟩ (face.toOrderHom.monotone h))))
        (fun _ _ h => prismFlag_mono k (face.toOrderHom.monotone h))
        (fun _ _ h => prismFlag_mono ⟨k.val + 1, hk⟩ (face.toOrderHom.monotone h))
        (fun _ => rfl) (fun _ => rfl)
        (fun _ => by change _ = eqToHom rfl ≫ _ ≫ eqToHom rfl; rw [eqToHom_refl, eqToHom_refl, Category.id_comp]; exact (Category.comp_id _).symm)
        (fun _ => by change _ = eqToHom rfl ≫ _ ≫ eqToHom rfl; rw [eqToHom_refl, eqToHom_refl, Category.id_comp]; exact (Category.comp_id _).symm)
        hb_eq hc_eq (fun {i j} h => by
          have hi := hidx_eq i
          have hj := hidx_eq j
          have hgeneral : ∀ (u₁ u₂ v₁ v₂ : Fin (m.len + 1)) (hu : u₁ = u₂) (hv : v₁ = v₂)
              (h1 : u₁ ≤ v₁) (h2 : u₂ ≤ v₂),
              σ.map (homOfLE h1) = eqToHom (congrArg σ.obj hu) ≫ σ.map (homOfLE h2) ≫
                eqToHom (congrArg σ.obj hv).symm := by
            intro u₁ u₂ v₁ v₂ hu hv h1 h2
            subst hu; subst hv; simp
          exact hgeneral _ _ _ _ hi hj _ _)
    have hpt1 : stdSimplex.map face x = prismPt k t x (le_of_eq ht.symm)
        (by rw [ht]; exact tailSum_antitone x (Nat.le_succ _)) := by
      ext j
      have hjlt_max : j.val < m.len + 2 := j.isLt
      rw [stdSimplex_map_coe]
      change _ = (prismPt k t x _ _).1 j
      simp only [prismPt]
      by_cases hj : j.val = k.val + 1
      · have hfilt : Finset.univ.filter (fun i : Fin (m.len + 1) => face i = j) = ∅ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro hfeq
          have hne := Fin.succAbove_ne (⟨k.val + 1, by omega⟩ : Fin (m.len + 2)) i
          apply hne
          exact hfeq.trans (Fin.ext hj)
        rw [hfilt, Finset.sum_empty]
        simp [hj, ht]
      · by_cases hjlt : j.val < k.val + 1
        · let i₀ : Fin (m.len + 1) := ⟨j.val, by omega⟩
          have hi₀ : face i₀ = j := by
            apply Fin.ext
            simp only [face, simplex_δ_apply, Fin.succAbove, i₀]
            rw [if_pos]
            · simp
            · simp only [Fin.lt_def, Fin.castSucc_mk]; omega
          have hfilt : Finset.univ.filter (fun i : Fin (m.len + 1) => face i = j) = {i₀} := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h => Fin.succAbove_right_injective (h.trans hi₀.symm),
              fun h => h ▸ hi₀⟩
          rw [hfilt, Finset.sum_singleton]
          by_cases hstrict : j.val < k.val
          · simp [hstrict, i₀]
          · have hjeq : j.val = k.val := by omega
            have hik : i₀ = k := Fin.ext hjeq
            simp [hjeq, ht, hik, tailSum_succ]
        · let i₀ : Fin (m.len + 1) := ⟨j.val - 1, by omega⟩
          have hi₀ : face i₀ = j := by
            apply Fin.ext
            simp only [face, simplex_δ_apply, Fin.succAbove, i₀]
            rw [if_neg]
            · simp; omega
            · simp only [Fin.lt_def, Fin.castSucc_mk]; omega
          have hfilt : Finset.univ.filter (fun i : Fin (m.len + 1) => face i = j) = {i₀} := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h => Fin.succAbove_right_injective (h.trans hi₀.symm),
              fun h => h ▸ hi₀⟩
          rw [hfilt, Finset.sum_singleton]
          have h1' : ¬ j.val < k.val := by omega
          have h2' : ¬ j.val = k.val := by omega
          simp [h1', h2', hj, i₀]
    have hpt2 : stdSimplex.map face x = prismPt ⟨k.val + 1, hk⟩ t x
        (by rw [ht]; exact tailSum_antitone x (Nat.le_succ _)) (le_of_eq ht) := by
      ext j
      have hjlt_max : j.val < m.len + 2 := j.isLt
      rw [stdSimplex_map_coe]
      change _ = (prismPt ⟨k.val + 1, hk⟩ t x _ _).1 j
      simp only [prismPt]
      by_cases hj : j.val = k.val + 1
      · have hfilt : Finset.univ.filter (fun i : Fin (m.len + 1) => face i = j) = ∅ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro hfeq
          have hne := Fin.succAbove_ne (⟨k.val + 1, by omega⟩ : Fin (m.len + 2)) i
          apply hne
          exact hfeq.trans (Fin.ext hj)
        rw [hfilt, Finset.sum_empty]
        simp [hj, ht]
      · by_cases hjlt : j.val < k.val + 1
        · let i₀ : Fin (m.len + 1) := ⟨j.val, by omega⟩
          have hi₀ : face i₀ = j := by
            apply Fin.ext
            simp only [face, simplex_δ_apply, Fin.succAbove, i₀]
            rw [if_pos]
            · simp
            · simp only [Fin.lt_def, Fin.castSucc_mk]; omega
          have hfilt : Finset.univ.filter (fun i : Fin (m.len + 1) => face i = j) = {i₀} := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h => Fin.succAbove_right_injective (h.trans hi₀.symm),
              fun h => h ▸ hi₀⟩
          rw [hfilt, Finset.sum_singleton]
          simp [hjlt, i₀]
        · let i₀ : Fin (m.len + 1) := ⟨j.val - 1, by omega⟩
          have hi₀ : face i₀ = j := by
            apply Fin.ext
            simp only [face, simplex_δ_apply, Fin.succAbove, i₀]
            rw [if_neg]
            · simp; omega
            · simp only [Fin.lt_def, Fin.castSucc_mk]; omega
          have hfilt : Finset.univ.filter (fun i : Fin (m.len + 1) => face i = j) = {i₀} := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h => Fin.succAbove_right_injective (h.trans hi₀.symm),
              fun h => h ▸ hi₀⟩
          rw [hfilt, Finset.sum_singleton]
          by_cases hjeq2 : j.val = k.val + 1 + 1
          · have hi₀k : i₀ = ⟨k.val + 1, hk⟩ := Fin.ext (by simp only [i₀]; omega)
            have hs := tailSum_succ x ⟨k.val + 1, hk⟩
            rw [hi₀k]
            simp only [dif_neg hjlt, dif_neg hj, dif_pos hjeq2, ht]
            linarith
          · simp [hjlt, hj, hjeq2, i₀]
    rw [← hpt1, ← realizeMap_natural Y face, hsimp, realizeMap_natural Y face, hpt2]
  have hagree : ∀ (m : SimplexCategory) (σ : X.obj (Opposite.op m))
      (k l : Fin (m.len + 1)) (t : unitInterval) (x : stdSimplex ℝ (Fin (m.len + 1)))
      (hk1 : tailSum x (k.val + 1) ≤ (t : ℝ)) (hk2 : (t : ℝ) ≤ tailSum x k.val)
      (hl1 : tailSum x (l.val + 1) ≤ (t : ℝ)) (hl2 : (t : ℝ) ≤ tailSum x l.val),
      piece m σ k t x hk1 hk2 = piece m σ l t x hl1 hl2 := by
    have hle : ∀ (m : SimplexCategory) (σ : X.obj (Opposite.op m))
        (d : ℕ) (k l : Fin (m.len + 1)) (hd : l.val = k.val + d)
        (t : unitInterval) (x : stdSimplex ℝ (Fin (m.len + 1)))
        (hk1 : tailSum x (k.val + 1) ≤ (t : ℝ)) (hk2 : (t : ℝ) ≤ tailSum x k.val)
        (hl1 : tailSum x (l.val + 1) ≤ (t : ℝ)) (hl2 : (t : ℝ) ≤ tailSum x l.val),
        piece m σ k t x hk1 hk2 = piece m σ l t x hl1 hl2 := by
      intro m σ d
      induction d with
      | zero =>
        intro k l hd t x hk1 hk2 hl1 hl2
        have hkl : k = l := Fin.ext (by omega)
        subst hkl
        rfl
      | succ d ih =>
        intro k l hd t x hk1 hk2 hl1 hl2
        have hklt : k.val + 1 < m.len + 1 := by omega
        have ht_eq : (t : ℝ) = tailSum x (k.val + 1) := by
          apply le_antisymm
          · exact le_trans hl2 (tailSum_antitone x (by omega))
          · exact hk1
        have hstep1 := hadj m σ k hklt t x ht_eq
        have hstep2 := ih ⟨k.val + 1, hklt⟩ l
          (by change l.val = (k.val + 1) + d; omega) t x
          (by rw [ht_eq]; exact tailSum_antitone x (Nat.le_succ _)) (le_of_eq ht_eq) hl1 hl2
        exact hstep1.trans hstep2
    intro m σ k l t x hk1 hk2 hl1 hl2
    rcases le_total k.val l.val with hkl | hlk
    · exact hle m σ (l.val - k.val) k l (by omega) t x hk1 hk2 hl1 hl2
    · exact (hle m σ (k.val - l.val) l k (by omega) t x hl1 hl2 hk1 hk2).symm
  let gRaw : ∀ (m : SimplexCategory) (σ : X.obj (Opposite.op m)),
      unitInterval × stdSimplex ℝ (Fin (m.len + 1)) → SSet.toTop.obj Y :=
    fun m σ tx =>
      let h := exists_prism_piece tx.2 tx.1
      piece m σ (Classical.choose h) tx.1 tx.2 (Classical.choose_spec h).1 (Classical.choose_spec h).2
  have hgRaw_eq : ∀ (m : SimplexCategory) (σ : X.obj (Opposite.op m)) (k : Fin (m.len + 1))
      (t : unitInterval) (x : stdSimplex ℝ (Fin (m.len + 1)))
      (h1 : tailSum x (k.val + 1) ≤ (t : ℝ)) (h2 : (t : ℝ) ≤ tailSum x k.val),
      gRaw m σ (t, x) = piece m σ k t x h1 h2 := by
    intro m σ k t x h1 h2
    dsimp only [gRaw]
    exact hagree m σ _ k t x _ _ h1 h2
  have hgRaw_cont : ∀ (m : SimplexCategory) (σ : X.obj (Opposite.op m)),
      Continuous (gRaw m σ) := by
    intro m σ
    let R : Fin (m.len + 1) → Set (unitInterval × stdSimplex ℝ (Fin (m.len + 1))) :=
      fun k => {tx | tailSum tx.2 (k.val + 1) ≤ (tx.1 : ℝ) ∧ (tx.1 : ℝ) ≤ tailSum tx.2 k.val}
    refine continuous_of_finite_closed_cover R ?_ (fun tx => exists_prism_piece tx.2 tx.1) _ ?_
    · intro k
      exact (isClosed_le ((continuous_tailSum (k.val + 1)).comp continuous_snd)
        (continuous_subtype_val.comp continuous_fst)).inter
        (isClosed_le (continuous_subtype_val.comp continuous_fst)
          ((continuous_tailSum k.val).comp continuous_snd))
    · intro k
      let f_k : R k → SSet.toTop.obj Y :=
        fun z => piece m σ k z.1.1 z.1.2 z.2.1 z.2.2
      have hf_k_cont : Continuous f_k := by
        refine (realizeMap Y (SimplexCategory.mk (m.len + 1)) (prismSimplex η σ k)).continuous.comp ?_
        refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
        by_cases h1 : j.val < k.val
        · simp only [dif_pos h1]
          exact ((continuous_apply _).comp continuous_subtype_val).comp
            (continuous_snd.comp continuous_subtype_val)
        · by_cases h2 : j.val = k.val
          · simp only [dif_neg h1, dif_pos h2]
            exact ((continuous_tailSum k.val).comp (continuous_snd.comp continuous_subtype_val)).sub
              (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
          · by_cases h3 : j.val = k.val + 1
            · simp only [dif_neg h1, dif_neg h2, dif_pos h3]
              exact (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).sub
                ((continuous_tailSum (k.val + 1)).comp (continuous_snd.comp continuous_subtype_val))
            · simp only [dif_neg h1, dif_neg h2, dif_neg h3]
              exact ((continuous_apply _).comp continuous_subtype_val).comp
                (continuous_snd.comp continuous_subtype_val)
      rw [continuousOn_iff_continuous_domRestrict]
      have hrestrict : (R k).domRestrict (gRaw m σ) = f_k := by
        funext z
        exact hgRaw_eq m σ k z.1.1 z.1.2 z.2.1 z.2.2
      rw [hrestrict]
      exact hf_k_cont
  let gMap : ∀ (m : SimplexCategory) (σ : X.obj (Opposite.op m)),
      C(stdSimplex ℝ (Fin (m.len + 1)), C(unitInterval, SSet.toTop.obj Y)) :=
    fun m σ => (⟨fun xt => gRaw m σ (xt.2, xt.1),
      (hgRaw_cont m σ).comp (continuous_snd.prodMk continuous_fst)⟩ :
        C(stdSimplex ℝ (Fin (m.len + 1)) × unitInterval, SSet.toTop.obj Y)).curry
  have hgMap_nat : ∀ {n m : SimplexCategory} (φ : n ⟶ m) (σ : X.obj (Opposite.op m))
      (x : stdSimplex ℝ (Fin (n.len + 1))),
      gMap n (X.map φ.op σ) x = gMap m σ (stdSimplex.map φ x) := by
    intro n m φ σ x
    ext t
    change gRaw n (X.map φ.op σ) (t, x) = gRaw m σ (t, stdSimplex.map φ x)
    obtain ⟨k, hk1, hk2⟩ := exists_prism_piece x t
    let x' := stdSimplex.map φ x
    have htail_le : ∀ r : Fin (m.len + 1),
        tailSum x' r.val = ∑ i ∈ Finset.univ.filter (fun i : Fin (n.len + 1) => r ≤ φ i), x.1 i := by
      intro r
      unfold tailSum
      have hrew : ∀ j : Fin (m.len + 1),
          x'.1 j = ∑ i ∈ Finset.univ.filter (fun i : Fin (n.len + 1) => φ i = j), x.1 i :=
        fun j => stdSimplex_map_apply φ x j
      simp_rw [hrew]
      rw [← Finset.sum_biUnion]
      · congr 1
        ext i
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
        exact ⟨fun ⟨j, hj, hij⟩ => hij ▸ hj, fun h => ⟨φ i, h, rfl⟩⟩
      · intro j₁ _ j₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
        exact hne (hi1.symm.trans hi2)
    have htail_lt : ∀ r : Fin (m.len + 1),
        tailSum x' (r.val + 1) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (n.len + 1) => r < φ i), x.1 i := by
      intro r
      unfold tailSum
      have hrew : ∀ j : Fin (m.len + 1),
          x'.1 j = ∑ i ∈ Finset.univ.filter (fun i : Fin (n.len + 1) => φ i = j), x.1 i :=
        fun j => stdSimplex_map_apply φ x j
      simp_rw [hrew]
      rw [← Finset.sum_biUnion]
      · congr 1
        ext i
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
        exact ⟨fun ⟨j, hj, hij⟩ => by omega, fun h => ⟨φ i, by omega, rfl⟩⟩
      · intro j₁ _ j₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
        exact hne (hi1.symm.trans hi2)
    have hk'1 : tailSum x' ((φ k).val + 1) ≤ (t : ℝ) := by
      refine le_trans ?_ hk1
      rw [htail_lt (φ k)]
      unfold tailSum
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) (fun i _ _ => x.2.1 i)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_contra hnot
      have hle : i ≤ k := by rw [Fin.le_def]; omega
      exact not_lt_of_ge (φ.toOrderHom.monotone hle) hi
    have hk'2 : (t : ℝ) ≤ tailSum x' (φ k).val := by
      refine le_trans hk2 ?_
      rw [htail_le (φ k)]
      unfold tailSum
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) (fun i _ _ => x.2.1 i)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact φ.toOrderHom.monotone (by rw [Fin.le_def]; exact hi)
    rw [hgRaw_eq n (X.map φ.op σ) k t x hk1 hk2,
      hgRaw_eq m σ (φ k) t x' hk'1 hk'2]
    dsimp only [piece]
    let φpFun : Fin (n.len + 2) → Fin (m.len + 2) := fun j =>
      if h : j.val ≤ k.val then ⟨(φ ⟨j.val, by omega⟩).val, by omega⟩
      else ⟨(φ ⟨j.val - 1, by omega⟩).val + 1, by omega⟩
    have hφp_mono : Monotone φpFun := by
      intro a b hab
      simp only [φpFun, Fin.le_def] at hab ⊢
      split_ifs with ha hb hb
      · exact φ.toOrderHom.monotone (by rw [Fin.le_def]; exact hab)
      · have : φ ⟨a.val, by omega⟩ ≤ φ ⟨b.val - 1, by omega⟩ :=
          φ.toOrderHom.monotone (by rw [Fin.le_def]; simp; omega)
        simp only [Fin.le_def] at this
        change (φ ⟨a.val, by omega⟩).val ≤ (φ ⟨b.val - 1, by omega⟩).val + 1
        omega
      · omega
      · have : φ ⟨a.val - 1, by omega⟩ ≤ φ ⟨b.val - 1, by omega⟩ :=
          φ.toOrderHom.monotone (by rw [Fin.le_def]; simp; omega)
        simp only [Fin.le_def] at this
        change (φ ⟨a.val - 1, by omega⟩).val + 1 ≤ (φ ⟨b.val - 1, by omega⟩).val + 1
        omega
    let φp : SimplexCategory.mk (n.len + 1) ⟶ SimplexCategory.mk (m.len + 1) :=
      SimplexCategory.mkHom ⟨φpFun, hφp_mono⟩
    have hsimp_nat : Y.map φp.op (prismSimplex η σ (φ k)) =
        prismSimplex η (X.map φ.op σ) k := by
      let b₁ : Fin (n.len + 2) → Bool := fun j => decide ((φ k).val < (φpFun j).val)
      let b₂ : Fin (n.len + 2) → Bool := fun j => decide (k.val < j.val)
      let c₁ : Fin (n.len + 2) → C := fun j => σ.obj (prismIdx (φ k) (φpFun j))
      let c₂ : Fin (n.len + 2) → C := fun j => σ.obj (φ (prismIdx k j))
      have hb_eq : b₁ = b₂ := by
        funext j
        simp only [b₁, b₂, φpFun]
        split_ifs with hjk
        · have hle : φ ⟨j.val, by omega⟩ ≤ φ k :=
            φ.toOrderHom.monotone (by rw [Fin.le_def]; exact hjk)
          simp only [Fin.le_def] at hle
          have h1 : ¬ (φ k).val < (φ ⟨j.val, by omega⟩).val := by omega
          have h2 : ¬ k.val < j.val := by omega
          simp [h1, h2]
        · have hle : φ k ≤ φ ⟨j.val - 1, by omega⟩ :=
            φ.toOrderHom.monotone (by rw [Fin.le_def]; simp; omega)
          simp only [Fin.le_def] at hle
          have h1 : (φ k).val < (φ ⟨j.val - 1, by omega⟩).val + 1 := by omega
          have h2 : k.val < j.val := by omega
          simp [h1, h2]
      have hidx_eq : ∀ j : Fin (n.len + 2),
          prismIdx (φ k) (φpFun j) = φ (prismIdx k j) := by
        intro j
        apply Fin.ext
        simp only [prismIdx, φpFun]
        split_ifs with h1 h2 h2
        · rfl
        · have hle : φ ⟨j.val, by omega⟩ ≤ φ k :=
            φ.toOrderHom.monotone (by rw [Fin.le_def]; exact h1)
          simp only [Fin.le_def] at hle
          have h2' : ¬ (φ ⟨j.val, by omega⟩).val ≤ (φ k).val := h2
          omega
        · have hle : φ k ≤ φ ⟨j.val - 1, by omega⟩ :=
            φ.toOrderHom.monotone (by rw [Fin.le_def]; simp; omega)
          simp only [Fin.le_def] at hle
          have h2' : (φ ⟨j.val - 1, by omega⟩).val + 1 ≤ (φ k).val := h2
          omega
        · simp
      have hc_eq : c₁ = c₂ := funext (fun j => congrArg σ.obj (hidx_eq j))
      exact composableArrows_ext_twoBranch η b₁ b₂ c₁ c₂
        (fun h => σ.map (homOfLE (prismIdx_mono (φ k) (φp.toOrderHom.monotone h))))
        (fun h => σ.map (homOfLE (φ.toOrderHom.monotone (prismIdx_mono k h))))
        (fun _ _ h => prismFlag_mono (φ k) (φp.toOrderHom.monotone h))
        (fun _ _ h => prismFlag_mono k h)
        (fun _ => rfl) (fun _ => rfl)
        (fun _ => by change _ = eqToHom rfl ≫ _ ≫ eqToHom rfl; rw [eqToHom_refl, eqToHom_refl, Category.id_comp]; exact (Category.comp_id _).symm)
        (fun _ => by change _ = eqToHom rfl ≫ _ ≫ eqToHom rfl; rw [eqToHom_refl, eqToHom_refl, Category.id_comp]; exact (Category.comp_id _).symm)
        hb_eq hc_eq (fun {i j} h => by
          have hi := hidx_eq i
          have hj := hidx_eq j
          have hgeneral : ∀ (u₁ u₂ v₁ v₂ : Fin (m.len + 1)) (hu : u₁ = u₂) (hv : v₁ = v₂)
              (h1 : u₁ ≤ v₁) (h2 : u₂ ≤ v₂),
              σ.map (homOfLE h1) = eqToHom (congrArg σ.obj hu) ≫ σ.map (homOfLE h2) ≫
                eqToHom (congrArg σ.obj hv).symm := by
            intro u₁ u₂ v₁ v₂ hu hv h1 h2
            subst hu; subst hv; simp
          exact hgeneral _ _ _ _ hi hj _ _)
    have hpt_nat : stdSimplex.map φp (prismPt k t x hk1 hk2) =
        prismPt (φ k) t x' hk'1 hk'2 := by
      have hlen_m : (SimplexCategory.mk (m.len + 1)).len = m.len + 1 := rfl
      have hlen_n : (SimplexCategory.mk (n.len + 1)).len = n.len + 1 := rfl
      ext r
      have hrlt_max : r.val < m.len + 2 := r.isLt
      rw [stdSimplex_map_coe]
      change _ = (prismPt (φ k) t x' hk'1 hk'2).1 r
      simp only [prismPt]
      by_cases hrlt : r.val < (φ k).val
      · simp only [dif_pos hrlt]
        have hx'r : x'.1 ⟨r.val, by omega⟩ =
            ∑ i ∈ Finset.univ.filter (fun i : Fin (n.len + 1) => φ i = ⟨r.val, by omega⟩), x.1 i :=
          stdSimplex_map_apply φ x ⟨r.val, by omega⟩
        rw [hx'r]
        refine Finset.sum_bij
          (fun j hj => ⟨j.val, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            have hjle : j.val ≤ k.val := by
              by_contra hnot
              have hge : φ k ≤ φ ⟨j.val - 1, by omega⟩ :=
                φ.toOrderHom.monotone (by rw [Fin.le_def]; simp; omega)
              have hval := congrArg Fin.val hj
              simp only [φp, simplex_mkHom_apply, OrderHom.coe_mk, φpFun, dif_neg hnot] at hval
              simp only [Fin.le_def] at hge; omega
            omega⟩) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          have hjle : j.val ≤ k.val := by
            by_contra hnot
            have hge : φ k ≤ φ ⟨j.val - 1, by omega⟩ :=
              φ.toOrderHom.monotone (by rw [Fin.le_def]; simp; omega)
            have hval := congrArg Fin.val hj
            simp only [φp, simplex_mkHom_apply, OrderHom.coe_mk, φpFun, dif_neg hnot] at hval
            simp only [Fin.le_def] at hge
            omega
          apply Fin.ext
          have hval := congrArg Fin.val hj
          simp only [φp, simplex_mkHom_apply, OrderHom.coe_mk, φpFun, dif_pos hjle] at hval
          exact hval
        · intro j₁ _ j₂ _ heq; exact Fin.ext (congrArg (Fin.val (n := n.len + 1)) heq)
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hilt : i.val < k.val := by
            by_contra hnot
            have hge : φ k ≤ φ i := φ.toOrderHom.monotone (by rw [Fin.le_def]; omega)
            rw [hi] at hge; simp only [Fin.le_def] at hge; omega
          refine ⟨⟨i.val, by omega⟩, ?_, Fin.ext rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          apply Fin.ext
          simp only [φp, simplex_mkHom_apply, OrderHom.coe_mk, φpFun, dif_pos (le_of_lt hilt)]
          exact congrArg Fin.val hi
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hjlt : j.val < k.val := by
            by_contra hnot
            by_cases hjk : j.val = k.val
            · have hval := congrArg Fin.val hj
              simp only [φp, simplex_mkHom_apply, OrderHom.coe_mk, φpFun, dif_pos (le_of_eq hjk)] at hval
              have hk' : (⟨j.val, by omega⟩ : Fin (n.len + 1)) = k := Fin.ext hjk
              rw [hk'] at hval; omega
            · have hgt : ¬ j.val ≤ k.val := by omega
              have hge : φ k ≤ φ ⟨j.val - 1, by omega⟩ :=
                φ.toOrderHom.monotone (by rw [Fin.le_def]; simp; omega)
              have hval := congrArg Fin.val hj
              simp only [φp, simplex_mkHom_apply, OrderHom.coe_mk, φpFun, dif_neg hgt] at hval
              simp only [Fin.le_def] at hge; omega
          simp [hjlt]
      · by_cases hreq : r.val = (φ k).val
        · simp only [dif_neg hrlt, dif_pos hreq]
          rw [htail_le (φ k)]
          let S_lt := Finset.univ.filter (fun j : Fin (n.len + 2) => φp j = r ∧ j.val < k.val)
          have hfk : φp ⟨k.val, by omega⟩ = r := by
            apply Fin.ext
            simp only [φp, simplex_mkHom_apply, OrderHom.coe_mk, φpFun, dif_pos (le_refl k.val)]
            exact hreq.symm
          have hfilt_eq : Finset.univ.filter (fun j : Fin (n.len + 2) => φp j = r) =
              insert ⟨k.val, by omega⟩ S_lt := by
            ext j
            simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]
            constructor
            · intro hj
              by_cases hjk : j.val = k.val
              · exact Or.inl hjk
              · refine Or.inr ⟨hj, ?_⟩
                by_contra hnot
                have hgt : ¬ j.val ≤ k.val := by omega
                have hge : φ k ≤ φ ⟨j.val - 1, by omega⟩ :=
                  φ.toOrderHom.monotone (by rw [Fin.le_def]; simp; omega)
                have hval := hj
                simp only [φp, simplex_mkHom_apply, OrderHom.coe_mk, φpFun, dif_neg hgt] at hval
                simp only [Fin.le_def] at hge; omega
            · rintro (hjk | ⟨hj, _⟩)
              · have : j = ⟨k.val, by omega⟩ := Fin.ext hjk
                rw [this]; exact congrArg Fin.val hfk
              · exact hj
          rw [hfilt_eq, Finset.sum_insert]
          · have hterm_k : (if hlt : k.val < k.val then x.1 ⟨k.val, by omega⟩
                else if heq : k.val = k.val then tailSum x k.val - (t : ℝ)
                else if heq1 : k.val = k.val + 1 then (t : ℝ) - tailSum x (k.val + 1)
                else x.1 ⟨k.val - 1, by omega⟩) = tailSum x k.val - (t : ℝ) := by simp
            rw [hterm_k]
            have hSlt_eq : (∑ j ∈ S_lt,
                (if hlt : j.val < k.val then x.1 ⟨j.val, by omega⟩
                 else if heq : j.val = k.val then tailSum x k.val - (t : ℝ)
                 else if heq1 : j.val = k.val + 1 then (t : ℝ) - tailSum x (k.val + 1)
                 else x.1 ⟨j.val - 1, by omega⟩)) =
                ∑ i ∈ Finset.univ.filter (fun i : Fin (n.len + 1) => φ i = φ k ∧ i.val < k.val),
                  x.1 i := by
              refine Finset.sum_bij
                (fun j hj => ⟨j.val, by
                  simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega⟩)
                ?_ ?_ ?_ ?_
              · intro j hj
                simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
                refine ⟨?_, hj.2⟩
                apply Fin.ext
                have hval := congrArg Fin.val hj.1
                simp only [φp, simplex_mkHom_apply, OrderHom.coe_mk, φpFun, dif_pos (le_of_lt hj.2)] at hval
                exact hval.trans hreq
              · intro j₁ _ j₂ _ heq
                exact Fin.ext (congrArg (Fin.val (n := n.len + 1)) heq)
              · intro i hi
                simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                refine ⟨⟨i.val, by omega⟩, ⟨?_, hi.2⟩, Fin.ext rfl⟩
                apply Fin.ext
                simp only [φp, simplex_mkHom_apply, OrderHom.coe_mk, φpFun, dif_pos (le_of_lt hi.2)]
                exact (congrArg Fin.val hi.1).trans hreq.symm
              · intro j hj
                simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hj
                simp [hj.2]
            rw [hSlt_eq]
            have hpart : (∑ i ∈ Finset.univ.filter (fun i : Fin (n.len + 1) => φ k ≤ φ i), x.1 i) =
                tailSum x k.val +
                ∑ i ∈ Finset.univ.filter (fun i : Fin (n.len + 1) => φ i = φ k ∧ i.val < k.val),
                  x.1 i := by
              unfold tailSum
              rw [← Finset.sum_union]
              · congr 1
                ext i
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
                constructor
                · intro hge
                  by_cases hik : k.val ≤ i.val
                  · exact Or.inl hik
                  · refine Or.inr ⟨le_antisymm ?_ hge, by omega⟩
                    exact φ.toOrderHom.monotone (by rw [Fin.le_def]; omega)
                · rintro (hik | ⟨heq, _⟩)
                  · exact φ.toOrderHom.monotone (by rw [Fin.le_def]; exact hik)
                  · exact le_of_eq heq.symm
              · rw [Finset.disjoint_left]
                intro i hi1 hi2
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
                omega
            linarith
          · simp [S_lt]
        · by_cases hreq1 : r.val = (φ k).val + 1
          · simp only [dif_neg hrlt, dif_neg hreq, dif_pos hreq1]
            rw [htail_lt (φ k)]
            let S_gt := Finset.univ.filter
              (fun j : Fin (n.len + 2) => φp j = r ∧ k.val + 1 < j.val)
            have hfk1 : φp ⟨k.val + 1, by omega⟩ = r := by
              apply Fin.ext
              have hnot : ¬ k.val + 1 ≤ k.val := by omega
              simp only [φp, simplex_mkHom_apply, OrderHom.coe_mk, φpFun, dif_neg hnot]
              exact hreq1.symm
            have hfilt_eq : Finset.univ.filter (fun j : Fin (n.len + 2) => φp j = r) =
                insert ⟨k.val + 1, by omega⟩ S_gt := by
              ext j
              simp only [S_gt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.ext_iff]
              constructor
              · intro hj
                by_cases hjk : j.val = k.val + 1
                · exact Or.inl hjk
                · refine Or.inr ⟨hj, ?_⟩
                  by_contra hnot
                  have hjle : j.val ≤ k.val := by omega
                  have hle : φ ⟨j.val, by omega⟩ ≤ φ k :=
                    φ.toOrderHom.monotone (by rw [Fin.le_def]; exact hjle)
                  have hval := hj
                  simp only [φp, simplex_mkHom_apply, OrderHom.coe_mk, φpFun, dif_pos hjle] at hval
                  simp only [Fin.le_def] at hle; omega
              · rintro (hjk | ⟨hj, _⟩)
                · have : j = ⟨k.val + 1, by omega⟩ := Fin.ext hjk
                  rw [this]; exact congrArg Fin.val hfk1
                · exact hj
            rw [hfilt_eq, Finset.sum_insert]
            · have hterm_k1 : (if hlt : k.val + 1 < k.val then x.1 ⟨k.val + 1, by omega⟩
                  else if heq : k.val + 1 = k.val then tailSum x k.val - (t : ℝ)
                  else if heq1 : k.val + 1 = k.val + 1 then (t : ℝ) - tailSum x (k.val + 1)
                  else x.1 ⟨k.val + 1 - 1, by omega⟩) = (t : ℝ) - tailSum x (k.val + 1) := by
                have h1 : ¬ k.val + 1 < k.val := by omega
                simp [h1]
              rw [hterm_k1]
              have hSgt_eq : (∑ j ∈ S_gt,
                  (if hlt : j.val < k.val then x.1 ⟨j.val, by omega⟩
                   else if heq : j.val = k.val then tailSum x k.val - (t : ℝ)
                   else if heq1 : j.val = k.val + 1 then (t : ℝ) - tailSum x (k.val + 1)
                   else x.1 ⟨j.val - 1, by omega⟩)) =
                  ∑ i ∈ Finset.univ.filter
                    (fun i : Fin (n.len + 1) => φ i = φ k ∧ k.val + 1 ≤ i.val), x.1 i := by
                refine Finset.sum_bij (fun j _ => ⟨j.val - 1, by omega⟩) ?_ ?_ ?_ ?_
                · intro j hj
                  simp only [S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
                  refine ⟨?_, by omega⟩
                  apply Fin.ext
                  have hnot : ¬ j.val ≤ k.val := by omega
                  have hval := congrArg Fin.val hj.1
                  simp only [φp, simplex_mkHom_apply, OrderHom.coe_mk, φpFun, dif_neg hnot] at hval
                  omega
                · intro j₁ hj₁ j₂ hj₂ heq
                  simp only [S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
                  have hval : j₁.val - 1 = j₂.val - 1 := congrArg (Fin.val (n := n.len + 1)) heq
                  exact Fin.ext (by omega)
                · intro i hi
                  simp only [S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                  refine ⟨⟨i.val + 1, by omega⟩, ⟨?_, by change k.val + 1 < i.val + 1; omega⟩, Fin.ext (by simp)⟩
                  apply Fin.ext
                  have hnot : ¬ i.val + 1 ≤ k.val := by omega
                  simp only [φp, simplex_mkHom_apply, OrderHom.coe_mk, φpFun, dif_neg hnot]
                  have hi_eq : (⟨i.val + 1 - 1, by omega⟩ : Fin (n.len + 1)) = i := Fin.ext (by simp)
                  rw [hi_eq]
                  have hv := congrArg Fin.val hi.1
                  omega
                · intro j hj
                  simp only [S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hj
                  have h1' : ¬ j.val < k.val := by omega
                  have h2' : ¬ j.val = k.val := by omega
                  have h3' : ¬ j.val = k.val + 1 := by omega
                  simp [h1', h2', h3']
              rw [hSgt_eq]
              have hpart : tailSum x (k.val + 1) =
                  (∑ i ∈ Finset.univ.filter (fun i : Fin (n.len + 1) => φ k < φ i), x.1 i) +
                  ∑ i ∈ Finset.univ.filter
                    (fun i : Fin (n.len + 1) => φ i = φ k ∧ k.val + 1 ≤ i.val), x.1 i := by
                unfold tailSum
                rw [← Finset.sum_union]
                · congr 1
                  ext i
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
                  constructor
                  · intro hik
                    have hle : φ k ≤ φ i := φ.toOrderHom.monotone (by rw [Fin.le_def]; omega)
                    rcases lt_or_eq_of_le hle with hlt | heq
                    · exact Or.inl hlt
                    · exact Or.inr ⟨heq.symm, hik⟩
                  · rintro (hlt | ⟨_, hik⟩)
                    · by_contra hnot
                      have hle : φ i ≤ φ k := φ.toOrderHom.monotone (by rw [Fin.le_def]; omega)
                      exact not_lt_of_ge hle hlt
                    · exact hik
                · rw [Finset.disjoint_left]
                  intro i hi1 hi2
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
                  rw [hi2.1] at hi1
                  exact lt_irrefl _ hi1
              linarith
            · simp [S_gt]
          · simp only [dif_neg hrlt, dif_neg hreq, dif_neg hreq1]
            have hx'r : x'.1 ⟨r.val - 1, by omega⟩ =
                ∑ i ∈ Finset.univ.filter
                  (fun i : Fin (n.len + 1) => φ i = ⟨r.val - 1, by omega⟩), x.1 i :=
              stdSimplex_map_apply φ x ⟨r.val - 1, by omega⟩
            rw [hx'r]
            refine Finset.sum_bij (fun j _ => ⟨j.val - 1, by omega⟩) ?_ ?_ ?_ ?_
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              have hjgt : ¬ j.val ≤ k.val := by
                intro hle
                have hφle : φ ⟨j.val, by omega⟩ ≤ φ k :=
                  φ.toOrderHom.monotone (by rw [Fin.le_def]; exact hle)
                have hval := congrArg Fin.val hj
                simp only [φp, simplex_mkHom_apply, OrderHom.coe_mk, φpFun, dif_pos hle] at hval
                simp only [Fin.le_def] at hφle; omega
              apply Fin.ext
              have hval := congrArg Fin.val hj
              simp only [φp, simplex_mkHom_apply, OrderHom.coe_mk, φpFun, dif_neg hjgt] at hval
              change (φ ⟨j.val - 1, by omega⟩).val = r.val - 1
              omega
            · intro j₁ hj₁ j₂ hj₂ heq
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
              have hgt1 : ¬ j₁.val ≤ k.val := by
                intro hle
                have hφle : φ ⟨j₁.val, by omega⟩ ≤ φ k :=
                  φ.toOrderHom.monotone (by rw [Fin.le_def]; exact hle)
                have hval := congrArg Fin.val hj₁
                simp only [φp, simplex_mkHom_apply, OrderHom.coe_mk, φpFun, dif_pos hle] at hval
                simp only [Fin.le_def] at hφle; omega
              have hgt2 : ¬ j₂.val ≤ k.val := by
                intro hle
                have hφle : φ ⟨j₂.val, by omega⟩ ≤ φ k :=
                  φ.toOrderHom.monotone (by rw [Fin.le_def]; exact hle)
                have hval := congrArg Fin.val hj₂
                simp only [φp, simplex_mkHom_apply, OrderHom.coe_mk, φpFun, dif_pos hle] at hval
                simp only [Fin.le_def] at hφle; omega
              have hv : j₁.val - 1 = j₂.val - 1 := congrArg (Fin.val (n := n.len + 1)) heq
              exact Fin.ext (by omega)
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              have higt : k.val < i.val := by
                by_contra hnot
                have hle : φ i ≤ φ k := φ.toOrderHom.monotone (by rw [Fin.le_def]; omega)
                rw [hi] at hle; simp only [Fin.le_def] at hle; omega
              refine ⟨⟨i.val + 1, by omega⟩, ?_, Fin.ext (by simp)⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              apply Fin.ext
              have hnot : ¬ i.val + 1 ≤ k.val := by omega
              simp only [φp, simplex_mkHom_apply, OrderHom.coe_mk, φpFun, dif_neg hnot]
              have hi_eq : (⟨i.val + 1 - 1, by omega⟩ : Fin (n.len + 1)) = i := Fin.ext (by simp)
              rw [hi_eq]
              have hv : (φ i).val = r.val - 1 := congrArg Fin.val hi
              change (φ i).val + 1 = r.val
              omega
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              have hjgt : k.val + 1 < j.val := by
                by_contra hnot
                by_cases hle : j.val ≤ k.val
                · have hφle : φ ⟨j.val, by omega⟩ ≤ φ k :=
                    φ.toOrderHom.monotone (by rw [Fin.le_def]; exact hle)
                  have hval := congrArg Fin.val hj
                  simp only [φp, simplex_mkHom_apply, OrderHom.coe_mk, φpFun, dif_pos hle] at hval
                  simp only [Fin.le_def] at hφle; omega
                · have hjk1 : j.val = k.val + 1 := by omega
                  have hval := congrArg Fin.val hj
                  simp only [φp, simplex_mkHom_apply, OrderHom.coe_mk, φpFun, dif_neg hle] at hval
                  have hk' : (⟨j.val - 1, by omega⟩ : Fin (n.len + 1)) = k :=
                    Fin.ext (by change j.val - 1 = k.val; omega)
                  rw [hk'] at hval; omega
              have h1' : ¬ j.val < k.val := by omega
              have h2' : ¬ j.val = k.val := by omega
              have h3' : ¬ j.val = k.val + 1 := by omega
              simp [h1', h2', h3']
    rw [← hsimp_nat, realizeMap_natural Y φp, hpt_nat]
  have hDesc := sSetTop_desc X (TopCat.of C(unitInterval, SSet.toTop.obj Y)) gMap hgMap_nat
  let FDesc := Classical.choose hDesc
  have hFDesc := Classical.choose_spec hDesc
  let Hfun : C(unitInterval × SSet.toTop.obj X, SSet.toTop.obj Y) :=
    (ContinuousMap.uncurry FDesc.hom).comp
      ⟨fun tx => (tx.2, tx.1), continuous_snd.prodMk continuous_fst⟩
  refine ⟨Hfun, ?_, ?_⟩
  · intro y
    obtain ⟨m, σ, x, rfl⟩ := realize_surjective X y
    change (FDesc (realizeMap X m σ x)) 0 =
      (SSet.toTop.{u + 1}.map (CategoryTheory.nerveMap F₁)) (realizeMap X m σ x)
    rw [hFDesc, sSetMap_realize]
    change gRaw m σ (0, x) = _
    have h1 : tailSum x (m.len + 1) ≤ ((0 : unitInterval) : ℝ) := by rw [tailSum_end]; rfl
    have h2 : ((0 : unitInterval) : ℝ) ≤ tailSum x m.len := by
      exact Finset.sum_nonneg (fun i _ => x.2.1 i)
    rw [hgRaw_eq m σ (Fin.last m.len) 0 x h1 h2]
    dsimp only [piece]
    let face : m ⟶ SimplexCategory.mk (m.len + 1) :=
      SimplexCategory.δ (Fin.last (m.len + 1))
    have hsimp0 : Y.map face.op (prismSimplex η σ (Fin.last m.len)) =
        (CategoryTheory.nerveMap F₁).app (Opposite.op m) σ := by
      have hface_val : ∀ u : Fin (m.len + 1), (face u).val = u.val := by
        intro u
        simp only [face, simplex_δ_apply, Fin.succAbove]
        rw [if_pos (by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_last]; omega)]
        rfl
      apply CategoryTheory.Functor.ext
      · intro i j f
        have hle : i ≤ j := leOfHom f
        have hf : f = homOfLE hle := Subsingleton.elim _ _
        subst hf
        have hfi : (face i).val = i.val := hface_val i
        have hfj : (face j).val = j.val := hface_val j
        have hi : (face i).val ≤ m.len := by rw [hfi]; exact Nat.le_of_lt_succ i.isLt
        have hj : (face j).val ≤ m.len := by rw [hfj]; exact Nat.le_of_lt_succ j.isLt
        have hbi : decide (m.len < (face i).val) = false := by simp; omega
        have hbj : decide (m.len < (face j).val) = false := by simp; omega
        have hidxi : prismIdx (Fin.last m.len) (face i) = i := by
          apply Fin.ext
          simp only [prismIdx, Fin.val_last, hfi, dif_pos (Nat.le_of_lt_succ i.isLt)]
        have hidxj : prismIdx (Fin.last m.len) (face j) = j := by
          apply Fin.ext
          simp only [prismIdx, Fin.val_last, hfj, dif_pos (Nat.le_of_lt_succ j.isLt)]
        have hgen : ∀ (b₁ b₂ : Bool) (hb : b₁ ≤ b₂) (hb₁ : b₁ = false) (hb₂ : b₂ = false)
            (u v : Fin (m.len + 1)) (hu : u = i) (hv : v = j) (huv : u ≤ v),
            twoBranchMap η hb (σ.map (homOfLE huv)) =
              eqToHom (by rw [hb₁, hu]; rfl) ≫ F₁.map (σ.map (homOfLE hle)) ≫
                eqToHom (by rw [hb₂, hv]; rfl) := by
          intro b₁ b₂ hb hb₁ hb₂ u v hu hv huv
          subst hb₁; subst hb₂; subst hu; subst hv
          change F₁.map (σ.map (homOfLE huv)) = eqToHom rfl ≫ F₁.map (σ.map (homOfLE hle)) ≫ eqToHom rfl
          rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
        exact hgen _ _ _ hbi hbj _ _ hidxi hidxj _
      · intro i
        have hfi : (face i).val = i.val := hface_val i
        have hi : (face i).val ≤ m.len := by rw [hfi]; exact Nat.le_of_lt_succ i.isLt
        have hbi : decide (m.len < (face i).val) = false := by simp; omega
        have hidxi : prismIdx (Fin.last m.len) (face i) = i := by
          apply Fin.ext
          simp only [prismIdx, Fin.val_last, hfi, dif_pos (Nat.le_of_lt_succ i.isLt)]
        change twoBranch F₁ F₂ (decide (m.len < (face i).val))
          (σ.obj (prismIdx (Fin.last m.len) (face i))) = F₁.obj (σ.obj i)
        rw [hbi, hidxi]
        rfl
    have hpt0 : stdSimplex.map face x = prismPt (Fin.last m.len) 0 x h1 h2 := by
      ext j
      have hjlt_max : j.val < m.len + 2 := j.isLt
      rw [stdSimplex_map_coe]
      change _ = (prismPt (Fin.last m.len) 0 x h1 h2).1 j
      simp only [prismPt, Fin.val_last]
      by_cases hj : j.val = m.len + 1
      · have hfilt : Finset.univ.filter (fun i : Fin (m.len + 1) => face i = j) = ∅ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro hfeq
          exact Fin.succAbove_ne (Fin.last (m.len + 1)) i (hfeq.trans (Fin.ext hj))
        rw [hfilt, Finset.sum_empty]
        simp [hj, tailSum_end]
      · let i₀ : Fin (m.len + 1) := ⟨j.val, by omega⟩
        have hi₀ : face i₀ = j := by
          apply Fin.ext
          simp only [face, simplex_δ_apply, Fin.succAbove, i₀]
          rw [if_pos (by simp [Fin.lt_def]; omega)]
          simp
        have hfilt : Finset.univ.filter (fun i : Fin (m.len + 1) => face i = j) = {i₀} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => Fin.succAbove_right_injective (h.trans hi₀.symm), fun h => h ▸ hi₀⟩
        rw [hfilt, Finset.sum_singleton]
        by_cases hjlt : j.val < m.len
        · simp [hjlt, i₀]
        · have hjeq : j.val = m.len := by omega
          have hi₀m : i₀ = Fin.last m.len := Fin.ext hjeq
          have hs := tailSum_succ x (Fin.last m.len)
          simp only [Fin.val_last, tailSum_end, add_zero] at hs
          rw [hi₀m]
          simp [hjeq, hs]
    rw [← hpt0, ← realizeMap_natural Y face, hsimp0]
  · intro y
    obtain ⟨m, σ, x, rfl⟩ := realize_surjective X y
    change (FDesc (realizeMap X m σ x)) 1 =
      (SSet.toTop.{u + 1}.map (CategoryTheory.nerveMap F₂)) (realizeMap X m σ x)
    rw [hFDesc, sSetMap_realize]
    change gRaw m σ (1, x) = _
    have h1 : tailSum x 1 ≤ ((1 : unitInterval) : ℝ) := by
      have : tailSum x 1 ≤ tailSum x 0 := tailSum_antitone x (Nat.zero_le 1)
      rw [tailSum_zero] at this
      exact this
    have h2 : ((1 : unitInterval) : ℝ) ≤ tailSum x 0 := by rw [tailSum_zero]; rfl
    rw [hgRaw_eq m σ 0 1 x h1 h2]
    dsimp only [piece]
    let face : m ⟶ SimplexCategory.mk (m.len + 1) := SimplexCategory.δ 0
    have hsimp1 : Y.map face.op (prismSimplex η σ 0) =
        (CategoryTheory.nerveMap F₂).app (Opposite.op m) σ := by
      have hface_val : ∀ u : Fin (m.len + 1), (face u).val = u.val + 1 := by
        intro u
        simp [face, simplex_δ_apply, Fin.succAbove]
      refine CategoryTheory.Functor.ext (fun i => ?_) (fun i j f => ?_)
      · have hfi : (face i).val = i.val + 1 := hface_val i
        have hi : 0 < (face i).val := by omega
        have hbi : decide (0 < (face i).val) = true := by simp [hi]
        have hidxi : prismIdx 0 (face i) = i := by
          apply Fin.ext
          have hnot : ¬ (face i).val ≤ 0 := by omega
          simp only [prismIdx, Fin.val_zero, dif_neg hnot, hfi]; omega
        change twoBranch F₁ F₂ (decide (0 < (face i).val))
          (σ.obj (prismIdx 0 (face i))) = F₂.obj (σ.obj i)
        rw [hbi, hidxi]
        rfl
      · have hle : i ≤ j := leOfHom f
        have hf : f = homOfLE hle := Subsingleton.elim _ _
        subst hf
        have hfi : (face i).val = i.val + 1 := hface_val i
        have hfj : (face j).val = j.val + 1 := hface_val j
        have hi : 0 < (face i).val := by omega
        have hj : 0 < (face j).val := by omega
        have hbi : decide (0 < (face i).val) = true := by simp [hi]
        have hbj : decide (0 < (face j).val) = true := by simp [hj]
        have hidxi : prismIdx 0 (face i) = i := by
          apply Fin.ext
          have hnot : ¬ (face i).val ≤ 0 := by omega
          simp only [prismIdx, Fin.val_zero, dif_neg hnot, hfi]; omega
        have hidxj : prismIdx 0 (face j) = j := by
          apply Fin.ext
          have hnot : ¬ (face j).val ≤ 0 := by omega
          simp only [prismIdx, Fin.val_zero, dif_neg hnot, hfj]; omega
        have hgen : ∀ (b₁ b₂ : Bool) (hb : b₁ ≤ b₂) (hb₁ : b₁ = true) (hb₂ : b₂ = true)
            (u v : Fin (m.len + 1)) (hu : u = i) (hv : v = j) (huv : u ≤ v),
            twoBranchMap η hb (σ.map (homOfLE huv)) =
              eqToHom (by rw [hb₁, hu]; rfl) ≫ F₂.map (σ.map (homOfLE hle)) ≫
                eqToHom (by rw [hb₂, hv]; rfl) := by
          intro b₁ b₂ hb hb₁ hb₂ u v hu hv huv
          subst hb₁; subst hb₂; subst hu; subst hv
          change F₂.map (σ.map (homOfLE huv)) = eqToHom rfl ≫ F₂.map (σ.map (homOfLE hle)) ≫ eqToHom rfl
          rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
        exact hgen _ _ (prismFlag_mono 0 (face.toOrderHom.monotone hle)) hbi hbj _ _ hidxi hidxj _
    have hpt1 : stdSimplex.map face x = prismPt 0 1 x h1 h2 := by
      ext j
      have hjlt_max : j.val < m.len + 2 := j.isLt
      rw [stdSimplex_map_coe]
      change _ = (prismPt 0 1 x h1 h2).1 j
      simp only [prismPt, Fin.val_zero]
      by_cases hj : j.val = 0
      · have hfilt : Finset.univ.filter (fun i : Fin (m.len + 1) => face i = j) = ∅ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro hfeq
          exact Fin.succAbove_ne 0 i (hfeq.trans (Fin.ext hj))
        rw [hfilt, Finset.sum_empty]
        simp [hj, tailSum_zero]
      · let i₀ : Fin (m.len + 1) := ⟨j.val - 1, by omega⟩
        have hi₀ : face i₀ = j := by
          apply Fin.ext
          simp only [face, simplex_δ_apply, Fin.succAbove, i₀]
          simp; omega
        have hfilt : Finset.univ.filter (fun i : Fin (m.len + 1) => face i = j) = {i₀} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => Fin.succAbove_right_injective (p := (0 : Fin (m.len + 2))) (h.trans hi₀.symm),
            fun h => h ▸ hi₀⟩
        rw [hfilt, Finset.sum_singleton]
        by_cases hj1 : j.val = 1
        · have hi₀0 : i₀ = 0 := Fin.ext (by change j.val - 1 = 0; omega)
          have hts : (1 : ℝ) - tailSum x 1 = x.1 0 := by
            have h0 := tailSum_succ x 0
            simp only [Fin.val_zero, tailSum_zero] at h0
            linarith
          simp [hj1, hi₀0, hts]
        · simp [hj, hj1, i₀]
    rw [← hpt1, ← realizeMap_natural Y face, hsimp1]

-- ============================================================================
-- Part 3: QObj equivalence, universe lowering, ring-iso invariance, Subsingleton
-- ============================================================================

private lemma small_of_fg_module.{u} {R₀ : Type} [CommRing R₀] {R : Type u} [CommRing R]
    (e : R₀ ≃+* R) (M : FGModuleCat.{u} R) : Small.{0} M.obj := by
  have hsmallR : Small.{0} R := Small.mk ⟨R₀, ⟨e.toEquiv.symm⟩⟩
  obtain ⟨s, hs⟩ := M.property.fg_top
  let f : (s →₀ R) →ₗ[R] M.obj := Finsupp.linearCombination R (fun x : s => x.1)
  have hsurj : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination]
    have hrg : Set.range (fun x : s => x.1) = (s : Set M.obj) := Subtype.range_coe
    rw [hrg]
    exact hs
  have hsmallDom : Small.{0} (s →₀ R) := by
    have hsmallS : Small.{0} s := small_of_surjective (Fintype.equivFin s).symm.surjective
    exact small_of_injective (f := fun g : s →₀ R => (g : s → R)) DFunLike.coe_injective
  exact small_of_surjective hsurj

private noncomputable def qobjOfEquiv.{u, v} {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] (eR : R ≃+* S)
    {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
    {N : Type v} (eM : M ≃ N) : QObj.{v} S :=
  letI : AddCommGroup N := eM.symm.addCommGroup
  letI : Module S N :=
    { smul := fun s y => eM (eR.symm s • eM.symm y)
      one_smul := fun y => by
        change eM (eR.symm 1 • eM.symm y) = y
        simp
      mul_smul := fun s₁ s₂ y => by
        change eM (eR.symm (s₁ * s₂) • eM.symm y) =
          eM (eR.symm s₁ • eM.symm (eM (eR.symm s₂ • eM.symm y)))
        simp [mul_smul]
      smul_zero := fun s => by
        change eM (eR.symm s • eM.symm (eM 0)) = eM 0
        simp
      smul_add := fun s y₁ y₂ => by
        change eM (eR.symm s • eM.symm (eM (eM.symm y₁ + eM.symm y₂))) =
          eM (eM.symm (eM (eR.symm s • eM.symm y₁)) + eM.symm (eM (eR.symm s • eM.symm y₂)))
        simp [smul_add]
      add_smul := fun s₁ s₂ y => by
        change eM (eR.symm (s₁ + s₂) • eM.symm y) =
          eM (eM.symm (eM (eR.symm s₁ • eM.symm y)) + eM.symm (eM (eR.symm s₂ • eM.symm y)))
        simp [add_smul]
      zero_smul := fun y => by
        change eM (eR.symm 0 • eM.symm y) = eM 0
        simp }
  letI : Module.Finite S N := by
    classical
    obtain ⟨s, hs⟩ := ‹Module.Finite R M›.fg_top
    refine ⟨⟨s.image eM, ?_⟩⟩
    rw [eq_top_iff]
    intro y _
    have hmem : ∀ z : M, z ∈ Submodule.span R (s : Set M) →
        eM z ∈ Submodule.span S (s.image eM : Set N) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem x hx =>
        have : eM x ∈ (s.image eM : Set N) := by
          simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
          exact ⟨x, hx, rfl⟩
        exact Submodule.subset_span this
      | zero =>
        change (0 : N) ∈ Submodule.span S (s.image eM : Set N)
        exact (Submodule.span S (s.image eM : Set N)).zero_mem
      | add x₁ x₂ _ _ ih₁ ih₂ =>
        have hadd : eM (x₁ + x₂) = eM x₁ + eM x₂ := by
          change eM (x₁ + x₂) = eM (eM.symm (eM x₁) + eM.symm (eM x₂))
          simp
        rw [hadd]
        exact (Submodule.span S (s.image eM : Set N)).add_mem ih₁ ih₂
      | smul r x _ ih =>
        have hsm : eM (r • x) = eR r • eM x := by
          change eM (r • x) = eM (eR.symm (eR r) • eM.symm (eM x))
          simp
        rw [hsm]
        exact (Submodule.span S (s.image eM : Set N)).smul_mem (eR r) ih
    have hy := hmem (eM.symm y) (by rw [hs]; trivial)
    rwa [eM.apply_symm_apply] at hy
  ⟨FGModuleCat.of S N⟩

private lemma gGroup_equiv_of_ringEquiv.{u} {R₀ : Type} [CommRing R₀]
    {R : Type u} [CommRing R] (e : R₀ ≃+* R) (n : ℕ) :
    Nonempty (gGroup R₀ n ≃* gGroup R n) := by
  -- Step 1: lift QObj.{0} R0 to Type (u + 1) with Category.{u}
  let C0 := QObj.{0} R₀
  let Cu := QObj.{u} R
  let LC : Type (u + 1) := ULift.{u + 1, 1} C0
  let : Category.{u} LC :=
    { Hom := fun A B => ULift.{u, 0} (QHom A.down B.down)
      id := fun A => ULift.up (QHom.identity A.down)
      comp := fun f g => ULift.up (QHom.compose f.down g.down)
      id_comp := fun f => congrArg ULift.up (@Category.id_comp C0 _ _ _ f.down)
      comp_id := fun f => congrArg ULift.up (@Category.comp_id C0 _ _ _ f.down)
      assoc := fun f g h => congrArg ULift.up (@Category.assoc C0 _ _ _ _ _ f.down g.down h.down) }
  -- Nerve of LC is isomorphic to SSet.uliftFunctor.{u+1, 1}.obj (nerve C0)
  let X0 : SSet.{1} := CategoryTheory.nerve C0
  let Xl : SSet.{u + 1} := CategoryTheory.nerve LC
  let Xu : SSet.{u + 1} := SSet.uliftFunctor.{u + 1, 1}.obj X0
  let isoNerve : Xu ≅ Xl :=
    NatIso.ofComponents (fun m =>
      { hom := TypeCat.ofHom (fun σ : Xu.obj m =>
          { obj := fun i => ULift.up (σ.down.obj i)
            map := fun f => ULift.up (σ.down.map f)
            map_id := fun i => congrArg ULift.up (σ.down.map_id i)
            map_comp := fun f g => congrArg ULift.up (σ.down.map_comp f g) })
        inv := TypeCat.ofHom (fun τ : Xl.obj m =>
          ULift.up
            { obj := fun i => (τ.obj i).down
              map := fun f => (τ.map f).down
              map_id := fun i => congrArg ULift.down (τ.map_id i)
              map_comp := fun f g => congrArg ULift.down (τ.map_comp f g) })
        hom_inv_id := by ext σ; rfl
        inv_hom_id := by ext τ; rfl })
      (fun _ => by ext σ; rfl)
  -- Step 2: Build equivalence F : LC ⥤ Cu and G : Cu ⥤ LC
  let eqF : ∀ A : LC, A.down.moduleObj ≃ ULift.{u, 0} A.down.moduleObj :=
    fun _ => Equiv.ulift.symm
  let Fobj : LC → Cu := fun A => qobjOfEquiv e (eqF A)
  let F : LC ⥤ Cu :=
    { obj := Fobj
      map := fun {A B} f =>
        ⟨{ carrier := {p | (p.1.down, p.2.down) ∈ f.down.val}
           zero_mem' := f.down.val.zero_mem
           add_mem' := fun h1 h2 => f.down.val.add_mem h1 h2
           smul_mem' := fun r _ h => f.down.val.smul_mem (e.symm r) h },
          fun x => let ⟨y, hy⟩ := f.down.property.1 x.down; ⟨ULift.up y, hy⟩,
          fun h1 h2 => ULift.ext _ _ (f.down.property.2 h1 h2)⟩
      map_id := fun A => by
        apply Subtype.ext; apply SetLike.ext; rintro ⟨⟨x⟩, ⟨y⟩⟩
        change y = x ↔ ULift.up y = ULift.up x
        exact ⟨congrArg ULift.up, ULift.up.inj⟩
      map_comp := fun f g => by
        apply Subtype.ext; apply SetLike.ext; rintro ⟨⟨x⟩, ⟨z⟩⟩
        change (∃ y, (x, y) ∈ f.down.val ∧ (y, z) ∈ g.down.val) ↔
          ∃ y : ULift.{u} _, (x, y.down) ∈ f.down.val ∧ (y.down, z) ∈ g.down.val
        exact ⟨fun ⟨y, h1, h2⟩ => ⟨ULift.up y, h1, h2⟩, fun ⟨⟨y⟩, h1, h2⟩ => ⟨y, h1, h2⟩⟩ }
  let eqG : ∀ M : Cu, M.moduleObj ≃ @Shrink.{0} M.moduleObj (small_of_fg_module e M.moduleObj) :=
    fun M => @equivShrink.{0} M.moduleObj (small_of_fg_module e M.moduleObj)
  let Gobj : Cu → LC := fun M => ULift.up (qobjOfEquiv e.symm (eqG M))
  let G : Cu ⥤ LC :=
    { obj := Gobj
      map := fun {M N} f => ULift.up
        ⟨{ carrier := {p | ((eqG M).symm p.1, (eqG N).symm p.2) ∈ f.val}
           zero_mem' := by
             have hm : (eqG M).symm (0 : (Gobj M).down.moduleObj) = 0 := (eqG M).symm_apply_apply 0
             have hn : (eqG N).symm (0 : (Gobj N).down.moduleObj) = 0 := (eqG N).symm_apply_apply 0
             change ((eqG M).symm (0 : (Gobj M).down.moduleObj),
               (eqG N).symm (0 : (Gobj N).down.moduleObj)) ∈ f.val
             rw [hm, hn]; exact f.val.zero_mem
           add_mem' := fun {p₁ p₂} h1 h2 => by
             change ((eqG M).symm (p₁.1 + p₂.1), (eqG N).symm (p₁.2 + p₂.2)) ∈ f.val
             have hm : (eqG M).symm (p₁.1 + p₂.1) = (eqG M).symm p₁.1 + (eqG M).symm p₂.1 :=
               (eqG M).symm_apply_apply _
             have hn : (eqG N).symm (p₁.2 + p₂.2) = (eqG N).symm p₁.2 + (eqG N).symm p₂.2 :=
               (eqG N).symm_apply_apply _
             rw [hm, hn]
             exact f.val.add_mem h1 h2
           smul_mem' := fun r {p} h => by
             change ((eqG M).symm (r • p.1), (eqG N).symm (r • p.2)) ∈ f.val
             have hm : (eqG M).symm (r • p.1) = e r • (eqG M).symm p.1 :=
               (eqG M).symm_apply_apply _
             have hn : (eqG N).symm (r • p.2) = e r • (eqG N).symm p.2 :=
               (eqG N).symm_apply_apply _
             rw [hm, hn]
             exact f.val.smul_mem (e r) h },
          fun x => let ⟨y, hy⟩ := f.property.1 ((eqG M).symm x)
            ⟨eqG N y, by change ((eqG M).symm x, (eqG N).symm (eqG N y)) ∈ f.val
                         rw [(eqG N).symm_apply_apply]; exact hy⟩,
          fun h1 h2 => (eqG M).symm.injective (f.property.2 h1 h2)⟩
      map_id := fun M => by
        apply congrArg ULift.up; apply Subtype.ext; apply SetLike.ext; rintro ⟨x, y⟩
        change (eqG M).symm y = (eqG M).symm x ↔ y = x
        exact (eqG M).symm.injective.eq_iff
      map_comp := fun f g => by
        apply congrArg ULift.up; apply Subtype.ext; apply SetLike.ext; rintro ⟨x, z⟩
        change (∃ y, ((eqG _).symm x, y) ∈ f.val ∧ (y, (eqG _).symm z) ∈ g.val) ↔
          ∃ y, ((eqG _).symm x, (eqG _).symm y) ∈ f.val ∧ ((eqG _).symm y, (eqG _).symm z) ∈ g.val
        constructor
        · rintro ⟨y, h1, h2⟩
          exact ⟨eqG _ y, by rwa [(eqG _).symm_apply_apply], by rwa [(eqG _).symm_apply_apply]⟩
        · rintro ⟨y, h1, h2⟩
          exact ⟨(eqG _).symm y, h1, h2⟩ }
  -- Step 3: Natural transformations η : F ⋙ G ⟶ 𝟭 LC and ε : G ⋙ F ⟶ 𝟭 Cu
  let η : F ⋙ G ⟶ 𝟭 LC :=
    { app := fun A => ULift.up
        ⟨{ carrier := {p | ((eqG (F.obj A)).symm p.1).down = p.2}
           zero_mem' := by
             have h0 : (eqG (F.obj A)).symm (0 : (G.obj (F.obj A)).down.moduleObj) = 0 :=
               (eqG (F.obj A)).symm_apply_apply 0
             exact congrArg ULift.down h0
           add_mem' := fun {p₁ p₂} h1 h2 => by
             change ((eqG (F.obj A)).symm (p₁.1 + p₂.1)).down = p₁.2 + p₂.2
             have ha : (eqG (F.obj A)).symm (p₁.1 + p₂.1) =
                 (eqG (F.obj A)).symm p₁.1 + (eqG (F.obj A)).symm p₂.1 :=
               (eqG (F.obj A)).symm_apply_apply _
             rw [ha]
             exact congrArg₂ (· + ·) h1 h2
           smul_mem' := fun r {p} h => by
             change ((eqG (F.obj A)).symm (r • p.1)).down = r • p.2
             have hs : (eqG (F.obj A)).symm (r • p.1) = e r • (eqG (F.obj A)).symm p.1 :=
               (eqG (F.obj A)).symm_apply_apply _
             rw [hs]
             change e.symm (e r) • ((eqG (F.obj A)).symm p.1).down = r • p.2
             rw [e.symm_apply_apply, h] },
          fun x => ⟨((eqG (F.obj A)).symm x).down, rfl⟩,
          fun h1 h2 => (eqG (F.obj A)).symm.injective (ULift.ext _ _ (h1.trans h2.symm))⟩
      naturality := fun {A B} f => by
        apply congrArg ULift.up; apply Subtype.ext; apply SetLike.ext; rintro ⟨x, z⟩
        change (∃ y, (((eqG (F.obj A)).symm x).down, ((eqG (F.obj B)).symm y).down) ∈ f.down.val ∧
            ((eqG (F.obj B)).symm y).down = z) ↔
          ∃ y, ((eqG (F.obj A)).symm x).down = y ∧ (y, z) ∈ f.down.val
        constructor
        · rintro ⟨y, hf, rfl⟩
          exact ⟨((eqG (F.obj A)).symm x).down, rfl, hf⟩
        · rintro ⟨w, hw, hf⟩
          rw [← hw] at hf
          let z' : (F.obj B).moduleObj := ULift.up z
          have hz' : (eqG (F.obj B)).symm (eqG (F.obj B) z') = z' :=
            (eqG (F.obj B)).symm_apply_apply z'
          refine ⟨eqG (F.obj B) z', ?_, ?_⟩
          · exact (congrArg
              (fun p : (F.obj B).moduleObj => (((eqG (F.obj A)).symm x).down, p.down) ∈ f.down.val)
              hz').mpr hf
          · exact congrArg ULift.down hz' }
  let ε : G ⋙ F ⟶ 𝟭 Cu :=
    { app := fun M =>
        ⟨{ carrier := {p | (eqG M).symm p.1.down = p.2}
           zero_mem' := by
             have h0 : (eqG M).symm (0 : (G.obj M).down.moduleObj) = 0 :=
               (eqG M).symm_apply_apply 0
             change (eqG M).symm 0 = 0
             exact h0
           add_mem' := fun {p₁ p₂} h1 h2 => by
             change (eqG M).symm (p₁.1.down + p₂.1.down) = p₁.2 + p₂.2
             have ha : (eqG M).symm (p₁.1.down + p₂.1.down) =
                 (eqG M).symm p₁.1.down + (eqG M).symm p₂.1.down :=
               (eqG M).symm_apply_apply _
             rw [ha, h1, h2]
           smul_mem' := fun r {p} h => by
             change (eqG M).symm (e.symm r • p.1.down) = r • p.2
             have hs : (eqG M).symm (e.symm r • p.1.down) =
                 e (e.symm r) • (eqG M).symm p.1.down :=
               (eqG M).symm_apply_apply _
             rw [hs, e.apply_symm_apply, h] },
          fun x => ⟨(eqG M).symm x.down, rfl⟩,
          fun h1 h2 => ULift.ext _ _ ((eqG M).symm.injective (h1.trans h2.symm))⟩
      naturality := fun {M N} f => by
        apply Subtype.ext; apply SetLike.ext; rintro ⟨⟨x⟩, z⟩
        change (∃ y : ULift.{u} _, ((eqG M).symm x, (eqG N).symm y.down) ∈ f.val ∧
            (eqG N).symm y.down = z) ↔
          ∃ y, (eqG M).symm x = y ∧ (y, z) ∈ f.val
        constructor
        · rintro ⟨⟨y⟩, hf, rfl⟩
          exact ⟨(eqG M).symm x, rfl, hf⟩
        · rintro ⟨w, hw, hf⟩
          rw [← hw] at hf
          refine ⟨ULift.up (eqG N z), ?_, ?_⟩
          · rw [(eqG N).symm_apply_apply]; exact hf
          · rw [(eqG N).symm_apply_apply] }
  -- Step 4: Homotopy equivalence |Xl| ≃ₕ |nerve Cu| and basepoint path
  let fTop : C(SSet.toTop.{u + 1}.obj Xl, SSet.toTop.{u + 1}.obj (CategoryTheory.nerve Cu)) :=
    (SSet.toTop.{u + 1}.map (CategoryTheory.nerveMap F)).hom
  let gTop : C(SSet.toTop.{u + 1}.obj (CategoryTheory.nerve Cu), SSet.toTop.{u + 1}.obj Xl) :=
    (SSet.toTop.{u + 1}.map (CategoryTheory.nerveMap G)).hom
  have H₁_raw := natTrans_homotopy η
  have H₂_raw := natTrans_homotopy ε
  have hcomp_gf : gTop.comp fTop =
      (SSet.toTop.{u + 1}.map (CategoryTheory.nerveMap (F ⋙ G))).hom := by
    ext y
    change (SSet.toTop.{u + 1}.map (CategoryTheory.nerveMap F) ≫
      SSet.toTop.{u + 1}.map (CategoryTheory.nerveMap G)) y = _
    rw [← SSet.toTop.{u + 1}.map_comp]
    rfl
  have hcomp_fg : fTop.comp gTop =
      (SSet.toTop.{u + 1}.map (CategoryTheory.nerveMap (G ⋙ F))).hom := by
    ext y
    change (SSet.toTop.{u + 1}.map (CategoryTheory.nerveMap G) ≫
      SSet.toTop.{u + 1}.map (CategoryTheory.nerveMap F)) y = _
    rw [← SSet.toTop.{u + 1}.map_comp]
    rfl
  have hid_l : ContinuousMap.id (SSet.toTop.{u + 1}.obj Xl) =
      (SSet.toTop.{u + 1}.map (CategoryTheory.nerveMap (𝟭 LC))).hom := by
    ext y
    have hmap : CategoryTheory.nerveMap (𝟭 LC) = 𝟙 Xl := rfl
    rw [hmap, SSet.toTop.{u + 1}.map_id]
    rfl
  have hid_u : ContinuousMap.id (SSet.toTop.{u + 1}.obj (CategoryTheory.nerve Cu)) =
      (SSet.toTop.{u + 1}.map (CategoryTheory.nerveMap (𝟭 Cu))).hom := by
    ext y
    have hmap : CategoryTheory.nerveMap (𝟭 Cu) = 𝟙 (CategoryTheory.nerve Cu) := rfl
    rw [hmap, SSet.toTop.{u + 1}.map_id]
    rfl
  let H₁ : ContinuousMap.Homotopy (gTop.comp fTop) (ContinuousMap.id _) :=
    { toFun := H₁_raw
      continuous_toFun := H₁_raw.continuous
      map_zero_left := fun y =>
        (H₁_raw.apply_zero y).trans (congrArg (fun k : C(_, _) => k y) hcomp_gf.symm)
      map_one_left := fun y =>
        (H₁_raw.apply_one y).trans (congrArg (fun k : C(_, _) => k y) hid_l.symm) }
  let H₂ : ContinuousMap.Homotopy (fTop.comp gTop) (ContinuousMap.id _) :=
    { toFun := H₂_raw
      continuous_toFun := H₂_raw.continuous
      map_zero_left := fun y =>
        (H₂_raw.apply_zero y).trans (congrArg (fun k : C(_, _) => k y) hcomp_fg.symm)
      map_one_left := fun y =>
        (H₂_raw.apply_one y).trans (congrArg (fun k : C(_, _) => k y) hid_u.symm) }
  -- Step 5: Combine with sset_ulift_homeo + isoNerve homeo + path between zero vertices
  obtain ⟨eFwd, eBack, hFB, hBF, heFwd_real⟩ := sset_ulift_homeo.{u + 1, 1} X0
  let iFwd : C(SSet.toTop.{u + 1}.obj Xu, SSet.toTop.{u + 1}.obj Xl) :=
    (SSet.toTop.{u + 1}.map isoNerve.hom).hom
  let iBack : C(SSet.toTop.{u + 1}.obj Xl, SSet.toTop.{u + 1}.obj Xu) :=
    (SSet.toTop.{u + 1}.map isoNerve.inv).hom
  have hiFB : iFwd.comp iBack = ContinuousMap.id _ := by
    ext y
    change (SSet.toTop.{u + 1}.map isoNerve.inv ≫ SSet.toTop.{u + 1}.map isoNerve.hom) y = y
    rw [← SSet.toTop.{u + 1}.map_comp, isoNerve.inv_hom_id, SSet.toTop.{u + 1}.map_id]
    rfl
  have hiBF : iBack.comp iFwd = ContinuousMap.id _ := by
    ext y
    change (SSet.toTop.{u + 1}.map isoNerve.hom ≫ SSet.toTop.{u + 1}.map isoNerve.inv) y = y
    rw [← SSet.toTop.{u + 1}.map_comp, isoNerve.hom_inv_id, SSet.toTop.{u + 1}.map_id]
    rfl
  let totF : C(SSet.toTop.{1}.obj X0, SSet.toTop.{u + 1}.obj (CategoryTheory.nerve Cu)) :=
    fTop.comp (iFwd.comp eFwd)
  let totG : C(SSet.toTop.{u + 1}.obj (CategoryTheory.nerve Cu), SSet.toTop.{1}.obj X0) :=
    (eBack.comp iBack).comp gTop
  have hHomeoInvL : (eBack.comp iBack).comp (iFwd.comp eFwd) = ContinuousMap.id _ := by
    ext y
    change eBack ((iBack.comp iFwd) (eFwd y)) = y
    rw [hiBF]
    exact congrArg (fun k : C(_, _) => k y) hBF
  have hHomeoInvR : (iFwd.comp eFwd).comp (eBack.comp iBack) = ContinuousMap.id _ := by
    ext y
    change iFwd ((eFwd.comp eBack) (iBack y)) = y
    rw [hFB]
    exact congrArg (fun k : C(_, _) => k y) hiFB
  let HTot₁ : ContinuousMap.Homotopy (totG.comp totF) (ContinuousMap.id _) :=
    { toFun := fun ty => (eBack.comp iBack) (H₁ (ty.1, (iFwd.comp eFwd) ty.2))
      continuous_toFun := (eBack.comp iBack).continuous.comp
        (H₁.continuous.comp (continuous_fst.prodMk ((iFwd.comp eFwd).continuous.comp continuous_snd)))
      map_zero_left := fun y => by
        change (eBack.comp iBack) (H₁ (0, (iFwd.comp eFwd) y)) = _
        rw [H₁.apply_zero]
        rfl
      map_one_left := fun y => by
        change (eBack.comp iBack) (H₁ (1, (iFwd.comp eFwd) y)) = y
        rw [H₁.apply_one]
        exact congrArg (fun k : C(_, _) => k y) hHomeoInvL }
  let HTot₂ : ContinuousMap.Homotopy (totF.comp totG) (ContinuousMap.id _) :=
    { toFun := fun ty => H₂ ty
      continuous_toFun := H₂.continuous
      map_zero_left := fun y => by
        change H₂ (0, y) = fTop (((iFwd.comp eFwd).comp (eBack.comp iBack)) (gTop y))
        rw [hHomeoInvR, H₂.apply_zero]
        rfl
      map_one_left := fun y => H₂.apply_one y }
  -- Path from totF (zeroVertex R0) to zeroVertex R via the 1-simplex F(0) -> 0 in QObj R
  let z0 : C0 := ⟨FGModuleCat.of R₀ PUnit⟩
  let zu : Cu := ⟨FGModuleCat.of R PUnit⟩
  let f0u : QHom (F.obj (ULift.up z0)) zu :=
    ⟨⊤, fun _ => ⟨PUnit.unit, trivial⟩,
      fun {a b _} _ _ => ULift.ext _ _ (Subsingleton.elim a.down b.down)⟩
  let edge1 : (CategoryTheory.nerve Cu).obj (Opposite.op (SimplexCategory.mk 1)) :=
    ComposableArrows.mk₁ f0u
  let edgePt : unitInterval → stdSimplex ℝ (Fin 2) := fun t =>
    ⟨fun i => if i = 0 then 1 - (t : ℝ) else (t : ℝ),
      fun i => by
        dsimp only
        split_ifs
        · exact sub_nonneg.mpr t.2.2
        · exact t.2.1,
      by rw [Fin.sum_univ_two]; simp⟩
  let α : Path (totF (zeroVertex R₀)) (zeroVertex R) :=
    { toFun := fun t => realizeMap (CategoryTheory.nerve Cu) (SimplexCategory.mk 1) edge1 (edgePt t)
      continuous_toFun := (realizeMap (CategoryTheory.nerve Cu) (SimplexCategory.mk 1) edge1).continuous.comp
        (Continuous.subtype_mk (continuous_pi fun i => by
          by_cases hi : i = 0
          · subst hi
            exact continuous_const.sub continuous_subtype_val
          · simp only [hi, ite_false]
            exact continuous_subtype_val) _)
      source' := by
        let x0 : stdSimplex ℝ (Fin 1) := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
        have hzv0 : zeroVertex R₀ = realizeMap X0 (SimplexCategory.mk 0) (ComposableArrows.mk₀ z0) x0 := by
          change TopCat.toSSetObj₀Equiv _ = _
          rfl
        have hpt : edgePt 0 = stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) x0 := by
          ext i
          rw [stdSimplex_map_coe]
          fin_cases i
          · change (1 - ((0 : unitInterval) : ℝ)) = _
            rw [Finset.sum_filter, Fin.sum_univ_one]
            simp [x0, simplex_δ_apply, Fin.succAbove]
          · change ((0 : unitInterval) : ℝ) = _
            rw [Finset.sum_filter, Fin.sum_univ_one]
            simp [simplex_δ_apply, Fin.succAbove]
        have hface : (CategoryTheory.nerve Cu).map (SimplexCategory.δ (1 : Fin 2)).op edge1 =
            (ComposableArrows.mk₀ (F.obj (ULift.up z0)) :
              (CategoryTheory.nerve Cu).obj (Opposite.op (SimplexCategory.mk 0))) := by
          let τ : Fin 1 ⥤ Cu := (CategoryTheory.nerve Cu).map (SimplexCategory.δ (1 : Fin 2)).op edge1
          change τ = ComposableArrows.mk₀ (F.obj (ULift.up z0))
          apply CategoryTheory.Functor.ext
          · intro i j f
            have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
            have hj : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
            subst hi; subst hj
            have hf : f = 𝟙 0 := Subsingleton.elim _ _
            subst hf
            rw [τ.map_id]
            change 𝟙 _ = eqToHom rfl ≫ 𝟙 _ ≫ eqToHom rfl
            rw [eqToHom_refl, Category.id_comp, Category.comp_id]
          · intro i
            have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
            subst hi
            rfl
        rw [hpt, ← realizeMap_natural (CategoryTheory.nerve Cu) (SimplexCategory.δ (1 : Fin 2)) edge1 x0,
          hface, hzv0]
        let v0 : X0.obj (Opposite.op (SimplexCategory.mk 0)) := ComposableArrows.mk₀ z0
        let vu : (CategoryTheory.nerve Cu).obj (Opposite.op (SimplexCategory.mk 0)) :=
          ComposableArrows.mk₀ (F.obj (ULift.up z0))
        change realizeMap (CategoryTheory.nerve Cu) (SimplexCategory.mk 0) vu x0 =
          fTop (iFwd (eFwd (realizeMap X0 (SimplexCategory.mk 0) v0 x0)))
        rw [heFwd_real (SimplexCategory.mk 0) v0 x0]
        change realizeMap (CategoryTheory.nerve Cu) (SimplexCategory.mk 0) vu x0 =
          fTop ((SSet.toTop.{u + 1}.map isoNerve.hom)
            (realizeMap Xu (SimplexCategory.mk 0) (ULift.up v0) x0))
        rw [sSetMap_realize isoNerve.hom (SimplexCategory.mk 0) (ULift.up v0) x0]
        change realizeMap (CategoryTheory.nerve Cu) (SimplexCategory.mk 0) vu x0 =
          (SSet.toTop.{u + 1}.map (CategoryTheory.nerveMap F)) _
        rw [sSetMap_realize (CategoryTheory.nerveMap F)]
        congr 2
        let τ₂ : Fin 1 ⥤ Cu :=
          (CategoryTheory.nerveMap F).app (Opposite.op (SimplexCategory.mk 0))
            (isoNerve.hom.app (Opposite.op (SimplexCategory.mk 0)) (ULift.up v0))
        change vu = τ₂
        apply CategoryTheory.Functor.ext
        · intro i j f
          have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
          have hj : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
          subst hi; subst hj
          have hf : f = 𝟙 0 := Subsingleton.elim _ _
          subst hf
          rw [τ₂.map_id]
          change 𝟙 _ = eqToHom rfl ≫ 𝟙 _ ≫ eqToHom rfl
          rw [eqToHom_refl, Category.id_comp, Category.comp_id]
        · intro i
          have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
          subst hi
          rfl
      target' := by
        let x0 : stdSimplex ℝ (Fin 1) := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
        have hzvu : zeroVertex R =
            realizeMap (CategoryTheory.nerve Cu) (SimplexCategory.mk 0)
              (ComposableArrows.mk₀ zu : (CategoryTheory.nerve Cu).obj (Opposite.op (SimplexCategory.mk 0)))
              x0 := rfl
        have hpt : edgePt 1 = stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) x0 := by
          ext i
          rw [stdSimplex_map_coe]
          fin_cases i
          · change (1 - ((1 : unitInterval) : ℝ)) = _
            rw [Finset.sum_filter, Fin.sum_univ_one]
            simp [simplex_δ_apply, Fin.succAbove]
          · change ((1 : unitInterval) : ℝ) = _
            rw [Finset.sum_filter, Fin.sum_univ_one]
            simp [x0, simplex_δ_apply, Fin.succAbove]
        have hface : (CategoryTheory.nerve Cu).map (SimplexCategory.δ (0 : Fin 2)).op edge1 =
            (ComposableArrows.mk₀ zu :
              (CategoryTheory.nerve Cu).obj (Opposite.op (SimplexCategory.mk 0))) := by
          let τ : Fin 1 ⥤ Cu := (CategoryTheory.nerve Cu).map (SimplexCategory.δ (0 : Fin 2)).op edge1
          change τ = ComposableArrows.mk₀ zu
          apply CategoryTheory.Functor.ext
          · intro i j f
            have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
            have hj : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
            subst hi; subst hj
            have hf : f = 𝟙 0 := Subsingleton.elim _ _
            subst hf
            rw [τ.map_id]
            change 𝟙 _ = eqToHom rfl ≫ 𝟙 _ ≫ eqToHom rfl
            rw [eqToHom_refl, Category.id_comp, Category.comp_id]
          · intro i
            have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
            subst hi
            rfl
        rw [hpt, ← realizeMap_natural (CategoryTheory.nerve Cu) (SimplexCategory.δ (0 : Fin 2)) edge1 x0,
          hface, hzvu] }
  exact ⟨piEquivOfHomotopyEquiv totF totG HTot₁ HTot₂ α⟩

private lemma gGroup_fg_of_ringEquiv.{u} {R₀ : Type} [CommRing R₀]
    {R : Type u} [CommRing R] (e : R₀ ≃+* R) (n : ℕ)
    (h : Group.FG (gGroup R₀ n)) : Group.FG (gGroup R n) := by
  obtain ⟨φ⟩ := gGroup_equiv_of_ringEquiv e n
  exact Group.fg_of_surjective (f := φ.toMonoidHom) φ.surjective

private lemma gGroup_fg_of_subsingleton.{u} (R : Type u) [CommRing R] [Subsingleton R] (n : ℕ) :
    Group.FG (gGroup R n) := by
  let C := QObj.{u} R
  let zu : C := ⟨FGModuleCat.of R PUnit⟩
  let constZ : C ⥤ C :=
    { obj := fun _ => zu
      map := fun _ => QHom.identity zu
      map_id := fun _ => rfl
      map_comp := fun _ _ => (@Category.id_comp C _ zu zu (QHom.identity zu)).symm }
  let η : 𝟭 C ⟶ constZ :=
    { app := fun M =>
        ⟨⊤, fun _ => ⟨PUnit.unit, trivial⟩, fun {x x' _} _ _ => by
          have : Subsingleton ((𝟭 C).obj M).moduleObj := Module.subsingleton R M.moduleObj
          exact Subsingleton.elim x x'⟩
      naturality := fun {M N} f => by
        apply Subtype.ext; apply SetLike.ext; rintro ⟨x, y⟩
        have : Subsingleton M.moduleObj := Module.subsingleton R M.moduleObj
        have : Subsingleton N.moduleObj := Module.subsingleton R N.moduleObj
        change (∃ z, (x, z) ∈ f.val ∧ True) ↔ ∃ z, True ∧ z = y
        constructor
        · intro _; exact ⟨y, trivial, rfl⟩
        · intro _; obtain ⟨z, hz⟩ := f.property.1 x; exact ⟨z, hz, trivial⟩ }
  have Hraw := natTrans_homotopy η
  have h1 : (SSet.toTop.{u + 1}.map (CategoryTheory.nerveMap (𝟭 C))).hom =
      ContinuousMap.id (SSet.toTop.{u + 1}.obj (CategoryTheory.nerve C)) := by
    ext y
    have hmap : CategoryTheory.nerveMap (𝟭 C) = 𝟙 (CategoryTheory.nerve C) := rfl
    rw [hmap, SSet.toTop.{u + 1}.map_id]
    rfl
  have h2 : (SSet.toTop.{u + 1}.map (CategoryTheory.nerveMap constZ)).hom =
      ContinuousMap.const _ (zeroVertex R) := by
    ext y
    obtain ⟨m, σ, x, rfl⟩ := realize_surjective (CategoryTheory.nerve C) y
    change (SSet.toTop.{u + 1}.map (CategoryTheory.nerveMap constZ))
      (realizeMap (CategoryTheory.nerve C) m σ x) = zeroVertex R
    rw [sSetMap_realize]
    let φ0 : m ⟶ SimplexCategory.mk 0 := SimplexCategory.const m (SimplexCategory.mk 0) 0
    have huniq : ∀ g₁ g₂ : QHom zu zu, g₁ = g₂ := by
      intro g₁ g₂
      apply Subtype.ext; apply SetLike.ext; rintro ⟨a, b⟩
      rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
      exact ⟨fun _ => g₂.val.zero_mem, fun _ => g₁.val.zero_mem⟩
    have hsimp : (CategoryTheory.nerveMap constZ).app (Opposite.op m) σ =
        (CategoryTheory.nerve C).map φ0.op
          (ComposableArrows.mk₀ zu : (CategoryTheory.nerve C).obj (Opposite.op (SimplexCategory.mk 0))) := by
      apply CategoryTheory.Functor.ext
      · intro i j f
        exact huniq _ _
      · intro _
        rfl
    rw [hsimp, realizeMap_natural (CategoryTheory.nerve C) φ0
      (ComposableArrows.mk₀ zu : (CategoryTheory.nerve C).obj (Opposite.op (SimplexCategory.mk 0))) x]
    let x0 : stdSimplex ℝ (Fin 1) := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
    have hpt : stdSimplex.map φ0 x = x0 := by
      ext i
      have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      subst hi
      have hsum := (stdSimplex.map φ0 x).2.2
      rw [Fin.sum_univ_one] at hsum
      exact hsum
    rw [hpt]
    rfl
  let H : ContinuousMap.Homotopy (ContinuousMap.id _) (ContinuousMap.const _ (zeroVertex R)) :=
    { toFun := Hraw
      continuous_toFun := Hraw.continuous
      map_zero_left := fun y =>
        (Hraw.apply_zero y).trans (congrArg (fun k : C(_, _) => k y) h1)
      map_one_left := fun y =>
        (Hraw.apply_one y).trans (congrArg (fun k : C(_, _) => k y) h2) }
  have : Subsingleton (gGroup R n) := piSubsingletonOfContractible (zeroVertex R) H
  refine ⟨⟨∅, ?_⟩⟩
  rw [eq_top_iff]
  intro g _
  rw [Subsingleton.elim g 1]
  exact Subgroup.one_mem _

-- ============================================================================
-- Part 4: Exact-equivalence 4-step reduction via Noetherian induction
-- ============================================================================

/-- Closed-union excision (Quillen localization): for a finite-type Z-algebra R with nonzero
    zero-divisors a * b = 0, finite generation of G_n on R/(a), R/(b), and R/(a, b) implies
    finite generation of G_n on R. -/
def H1 : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra.FiniteType ℤ R] (a b : R),
    a ≠ 0 → b ≠ 0 → a * b = 0 →
    (∀ n : ℕ, Group.FG (gGroup (R ⧸ Ideal.span ({a} : Set R)) n)) →
    (∀ n : ℕ, Group.FG (gGroup (R ⧸ Ideal.span ({b} : Set R)) n)) →
    (∀ n : ℕ, Group.FG (gGroup (R ⧸ Ideal.span ({a, b} : Set R)) n)) →
    ∀ n : ℕ, Group.FG (gGroup R n)

/-- Settled dimension <= 1 integral domains (Quillen 1973, Harder 1977, Grayson 1982). -/
def H2 : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra.FiniteType ℤ R],
    ringKrullDim R ≤ 1 →
    ∀ n : ℕ, Group.FG (gGroup R n)

/-- Open characteristic-zero integral domains of Krull dimension at least 2. -/
def H3 : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra.FiniteType ℤ R] [CharZero R],
    2 ≤ ringKrullDim R →
    ∀ n : ℕ, Group.FG (gGroup R n)

/-- Open prime-characteristic integral domains of Krull dimension at least 2. -/
def H4 : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra.FiniteType ℤ R] (p : ℕ),
    Nat.Prime p → CharP R p →
    2 ≤ ringKrullDim R →
    ∀ n : ℕ, Group.FG (gGroup R n)

theorem main : H1 → H2 → H3 → H4 →
    type_of% @OMA.S_wp_bass_conjecture_on_the_finite_generation_of_certain_algebraic_k_groups.main := by
  intro h1 h2 h3 h4 R _ hft n
  obtain ⟨k, f, hf⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := ℤ) (S := R)).mp hft
  let A := MvPolynomial (Fin k) ℤ
  let eR : A ⧸ RingHom.ker f.toRingHom ≃+* R :=
    Ideal.quotientKerAlgEquivOfSurjective hf |>.toRingEquiv
  suffices hAll : ∀ (I : Ideal A) (m : ℕ), Group.FG (gGroup (A ⧸ I) m) by
    exact gGroup_fg_of_ringEquiv eR n (hAll (RingHom.ker f.toRingHom) n)
  have : IsNoetherianRing A := inferInstance
  intro I
  induction I using WellFoundedGT.induction with
  | ind I ih =>
    have hftI_quot : @Algebra.FiniteType ℤ (A ⧸ I) _ _ (Ideal.Quotient.algebra ℤ) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℤ I) Ideal.Quotient.mk_surjective
    have hftI : @Algebra.FiniteType ℤ (A ⧸ I) _ _ (Ring.toIntAlgebra (A ⧸ I)) := by
      have hsub : (Ideal.Quotient.algebra ℤ : Algebra ℤ (A ⧸ I)) = Ring.toIntAlgebra (A ⧸ I) :=
        Subsingleton.elim _ _
      exact hsub ▸ hftI_quot
    by_cases htop : I = ⊤
    · subst htop
      have : Subsingleton (A ⧸ (⊤ : Ideal A)) := Ideal.Quotient.subsingleton_iff.mpr rfl
      intro m
      exact gGroup_fg_of_subsingleton (A ⧸ (⊤ : Ideal A)) m
    · by_cases hprime : I.IsPrime
      · have : IsDomain (A ⧸ I) := Ideal.Quotient.isDomain I
        have hdim : ringKrullDim (A ⧸ I) ≤ 1 ∨ 2 ≤ ringKrullDim (A ⧸ I) := by
          have hnn : 0 ≤ ringKrullDim (A ⧸ I) := ringKrullDim_nonneg_of_nontrivial
          cases hd : ringKrullDim (A ⧸ I) with
          | bot =>
            rw [hd] at hnn
            exact False.elim (not_le_of_gt (WithBot.bot_lt_coe (0 : ℕ∞)) hnn)
          | coe d =>
            cases d with
            | top => exact Or.inr (WithBot.coe_le_coe.mpr le_top)
            | coe c =>
              rcases le_or_gt c 1 with hc | hc
              · left
                exact WithBot.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr hc)
              · right
                exact WithBot.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (show (2 : ℕ) ≤ c by omega))
        rcases hdim with hle1 | hge2
        · exact @h2 (A ⧸ I) _ _ hftI hle1
        · rcases CharP.char_is_prime_or_zero (A ⧸ I) (ringChar (A ⧸ I)) with hpr | hz
          · exact @h4 (A ⧸ I) _ _ hftI (ringChar (A ⧸ I)) hpr (ringChar.charP (A ⧸ I)) hge2
          · have : CharP (A ⧸ I) 0 := hz ▸ ringChar.charP (A ⧸ I)
            have : CharZero (A ⧸ I) := CharP.charP_to_charZero (A ⧸ I)
            exact @h3 (A ⧸ I) _ _ hftI _ hge2
      · have hex : ∃ x y : A, x * y ∈ I ∧ x ∉ I ∧ y ∉ I := by
          rw [Ideal.isPrime_iff] at hprime
          push Not at hprime
          exact hprime htop
        obtain ⟨x, y, hxy, hx, hy⟩ := hex
        let Q := A ⧸ I
        let a : Q := Ideal.Quotient.mk I x
        let b : Q := Ideal.Quotient.mk I y
        have ha : a ≠ 0 := fun h => hx ((Ideal.Quotient.eq_zero_iff_mem).mp h)
        have hb : b ≠ 0 := fun h => hy ((Ideal.Quotient.eq_zero_iff_mem).mp h)
        have hab : a * b = 0 := by
          change Ideal.Quotient.mk I x * Ideal.Quotient.mk I y = 0
          rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
          exact hxy
        have hstep : ∀ (J : Ideal A), I < J →
            ∀ (K : Ideal Q), K = Ideal.map (Ideal.Quotient.mk I) J →
              ∀ m : ℕ, Group.FG (gGroup (Q ⧸ K) m) := by
          intro J hIJ K hK m
          have hle : I ≤ J := le_of_lt hIJ
          have eQ : A ⧸ J ≃+* Q ⧸ K := by
            rw [hK]
            exact (DoubleQuot.quotQuotEquivQuotOfLE hle).symm
          exact gGroup_fg_of_ringEquiv eQ m (ih J hIJ m)
        have hQa : ∀ m : ℕ, Group.FG (gGroup (Q ⧸ Ideal.span ({a} : Set Q)) m) := by
          have hlt : I < I ⊔ Ideal.span ({x} : Set A) := lt_of_le_of_ne le_sup_left (fun h =>
            hx (h.symm ▸ Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton x))))
          refine hstep (I ⊔ Ideal.span ({x} : Set A)) hlt _ ?_
          rw [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_span,
            Set.image_singleton]
        have hQb : ∀ m : ℕ, Group.FG (gGroup (Q ⧸ Ideal.span ({b} : Set Q)) m) := by
          have hlt : I < I ⊔ Ideal.span ({y} : Set A) := lt_of_le_of_ne le_sup_left (fun h =>
            hy (h.symm ▸ Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton y))))
          refine hstep (I ⊔ Ideal.span ({y} : Set A)) hlt _ ?_
          rw [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_span,
            Set.image_singleton]
        have hQab : ∀ m : ℕ, Group.FG (gGroup (Q ⧸ Ideal.span ({a, b} : Set Q)) m) := by
          have hlt : I < I ⊔ Ideal.span ({x, y} : Set A) := lt_of_le_of_ne le_sup_left (fun h =>
            hx (h.symm ▸ Ideal.mem_sup_right (Ideal.subset_span (Set.mem_insert x {y}))))
          refine hstep (I ⊔ Ideal.span ({x, y} : Set A)) hlt _ ?_
          rw [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_span,
            Set.image_pair]
        exact @h1 Q _ hftI a b ha hb hab hQa hQb hQab

private theorem main_implies :
    type_of% @OMA.S_wp_bass_conjecture_on_the_finite_generation_of_certain_algebraic_k_groups.main.{0} →
    H1 ∧ H2 ∧ H3 ∧ H4 := by
  intro hm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ _ _ _ _ _ _ _ _ _ n
    exact hm R n
  · intro R _ _ _ _ n
    exact hm R n
  · intro R _ _ _ _ _ n
    exact hm R n
  · intro R _ _ _ _ _ _ _ n
    exact hm R n

end OMA.R_wp_bass_conjecture_on_the_finite_generation_of_certain_algebraic_k_groups_R1

