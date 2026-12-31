import OMAReductions.R_mo_275675_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_275675_R1_H3

open OMA.S_mo_275675 Set
open scoped BigOperators Classical

/-! ### Section 1: Basic determinant and geometry helpers -/

private def cross (a b c d : Point) : ℝ :=
  (b.1 - a.1) * (d.2 - c.2) - (b.2 - a.2) * (d.1 - c.1)

private def concurPoly (a b c d e f : Point) : ℝ :=
  let D := cross a b c d
  let N := areaDet c d a
  (f.1 - e.1) * (D * (a.2 - e.2) + N * (b.2 - a.2)) -
  (f.2 - e.2) * (D * (a.1 - e.1) + N * (b.1 - a.1))

private noncomputable def lineInter (a b c d : Point) : Point :=
  let t := areaDet c d a / cross a b c d
  (a.1 + t * (b.1 - a.1), a.2 + t * (b.2 - a.2))

private lemma areaDet_swap12 (a b c : Point) : areaDet b a c = -areaDet a b c := by
  unfold areaDet; ring

private lemma areaDet_swap23 (a b c : Point) : areaDet a c b = -areaDet a b c := by
  unfold areaDet; ring

private lemma areaDet_self_left (a b : Point) : areaDet a b a = 0 := by
  unfold areaDet; ring

private lemma areaDet_self_right (a b : Point) : areaDet a b b = 0 := by
  unfold areaDet; ring

private lemma areaDet_eq_cross (a b c : Point) : areaDet a b c = cross a b a c := by
  unfold areaDet cross; ring

private lemma areaDet_lineInter_left {a b c d : Point} :
    areaDet a b (lineInter a b c d) = 0 := by
  unfold areaDet lineInter; ring

private lemma areaDet_lineInter_right {a b c d : Point} (hD : cross a b c d ≠ 0) :
    areaDet c d (lineInter a b c d) = 0 := by
  simp only [areaDet, lineInter]
  field_simp [hD]
  unfold cross
  ring

private lemma concurPoly_eq_mul_areaDet {a b c d e f : Point} (hD : cross a b c d ≠ 0) :
    concurPoly a b c d e f = cross a b c d * areaDet e f (lineInter a b c d) := by
  simp only [concurPoly, areaDet, lineInter]
  field_simp [hD]
  unfold cross
  ring

private lemma generalPosition_ne_zero {n : ℕ} {p : Fin n → Point} (hp : GeneralPosition p)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    areaDet (p i) (p j) (p k) ≠ 0 := by
  rcases lt_or_gt_of_ne hij with h1 | h1
  · rcases lt_or_gt_of_ne hjk with h2 | h2
    · exact hp ⟨⟨i, j, k⟩, h1, h2⟩
    · rcases lt_or_gt_of_ne hik with h3 | h3
      · rw [areaDet_swap23]; exact neg_ne_zero.mpr (hp ⟨⟨i, k, j⟩, h3, h2⟩)
      · rw [areaDet_swap23, areaDet_swap12, neg_neg]
        exact hp ⟨⟨k, i, j⟩, h3, h1⟩
  · rcases lt_or_gt_of_ne hik with h2 | h2
    · rw [areaDet_swap12]; exact neg_ne_zero.mpr (hp ⟨⟨j, i, k⟩, h1, h2⟩)
    · rcases lt_or_gt_of_ne hjk with h3 | h3
      · rw [areaDet_swap12, areaDet_swap23, neg_neg]
        exact hp ⟨⟨j, k, i⟩, h3, h2⟩
      · rw [areaDet_swap12, areaDet_swap23, neg_neg, areaDet_swap12]
        exact neg_ne_zero.mpr (hp ⟨⟨k, j, i⟩, h3, h1⟩)

/-! ### Section 2: Perturbation into super-general position -/

private structure SuperGeneral {n : ℕ} (p : Fin n → Point) : Prop where
  gp : GeneralPosition p
  distinct_x : ∀ i j : Fin n, i ≠ j → (p i).1 ≠ (p j).1
  no_parallel : ∀ q : Fin 4 ↪ Fin n, cross (p (q 0)) (p (q 1)) (p (q 2)) (p (q 3)) ≠ 0
  no_concur : ∀ q : Fin 6 ↪ Fin n,
    concurPoly (p (q 0)) (p (q 1)) (p (q 2)) (p (q 3)) (p (q 4)) (p (q 5)) ≠ 0

private lemma isOpen_realization {n : ℕ} (s : OrientationPattern n) :
    IsOpen (realization s) := by
  have heq : realization s = ⋂ t : IncreasingTriple n,
      if s t then {p : Fin n → Point | 0 < areaDet (p t.1.1) (p t.1.2.1) (p t.1.2.2)}
      else {p : Fin n → Point | areaDet (p t.1.1) (p t.1.2.1) (p t.1.2.2) < 0} := by
    ext p
    simp only [realization, mem_setOf_eq, mem_iInter]
    constructor
    · rintro ⟨hgp, hpat⟩ t
      have hne := hgp t
      have ht : decide (0 < areaDet (p t.1.1) (p t.1.2.1) (p t.1.2.2)) = s t := congrFun hpat t
      by_cases hst : s t = true
      · rw [if_pos hst]
        rw [hst, decide_eq_true_eq] at ht
        exact ht
      · rw [if_neg hst]
        have hsf : s t = false := Bool.eq_false_iff.mpr hst
        rw [hsf, decide_eq_false_iff_not] at ht
        exact lt_of_le_of_ne (le_of_not_gt ht) hne
    · intro h
      refine ⟨fun t => ?_, funext fun t => ?_⟩
      · have ht := h t
        by_cases hst : s t = true
        · rw [if_pos hst] at ht; exact ne_of_gt ht
        · rw [if_neg hst] at ht; exact ne_of_lt ht
      · have ht := h t
        simp only [orientationPattern]
        by_cases hst : s t = true
        · rw [if_pos hst] at ht; rw [hst, decide_eq_true_eq]; exact ht
        · rw [if_neg hst] at ht
          have hsf : s t = false := Bool.eq_false_iff.mpr hst
          rw [hsf, decide_eq_false_iff_not]; exact not_lt_of_gt ht
  rw [heq]
  apply isOpen_iInter_of_finite
  intro t
  have hcont : Continuous (fun p : Fin n → Point => areaDet (p t.1.1) (p t.1.2.1) (p t.1.2.2)) := by
    unfold areaDet
    have h1 : Continuous (fun p : Fin n → Point => p t.1.1) := continuous_apply _
    have h2 : Continuous (fun p : Fin n → Point => p t.1.2.1) := continuous_apply _
    have h3 : Continuous (fun p : Fin n → Point => p t.1.2.2) := continuous_apply _
    fun_prop
  by_cases hst : s t = true
  · rw [if_pos hst]; exact isOpen_lt continuous_const hcont
  · rw [if_neg hst]; exact isOpen_lt hcont continuous_const

private lemma open_iInter_nonempty {α X : Type*} [Fintype α] [TopologicalSpace X]
    {U : Set X} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (V : α → Set X) (hV_open : ∀ a, IsOpen (V a))
    (hV_dense : ∀ a, ∀ W : Set X, IsOpen W → W ⊆ U → W.Nonempty → (W ∩ V a).Nonempty) :
    IsOpen (U ∩ ⋂ a, V a) ∧ (U ∩ ⋂ a, V a).Nonempty := by
  suffices h : ∀ S : Finset α, IsOpen (U ∩ ⋂ a ∈ S, V a) ∧ (U ∩ ⋂ a ∈ S, V a).Nonempty by
    simpa only [Finset.mem_univ, iInter_true] using h Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    simpa using ⟨hU_open, hU_ne⟩
  | @insert a S ha ih =>
    have heq : U ∩ ⋂ b ∈ insert a S, V b = (U ∩ ⋂ b ∈ S, V b) ∩ V a := by
      ext x; simp [and_left_comm, and_comm]
    rw [heq]
    exact ⟨ih.1.inter (hV_open a), hV_dense a _ ih.1 inter_subset_left ih.2⟩

private lemma exists_shift_mem_open {n : ℕ} {W : Set (Fin n → Point)} (hW : IsOpen W)
    {p : Fin n → Point} (hp : p ∈ W) (k : Fin n) (v : Point) :
    ∃ δ : ℝ, 0 < δ ∧ Function.update p k ((p k).1 + δ * v.1, (p k).2 + δ * v.2) ∈ W := by
  let γ : ℝ → (Fin n → Point) := fun t =>
    Function.update p k ((p k).1 + t * v.1, (p k).2 + t * v.2)
  have hcont : Continuous γ := by
    apply continuous_pi
    intro i
    by_cases hi : i = k
    · subst hi
      simp only [γ, Function.update_self]
      fun_prop
    · simp only [γ, Function.update_of_ne hi]
      exact continuous_const
  have h0 : (0 : ℝ) ∈ γ ⁻¹' W := by
    change γ 0 ∈ W
    have hγ0 : γ 0 = p := by
      ext i
      · by_cases hi : i = k
        · subst hi; simp [γ]
        · simp [γ, hi]
      · by_cases hi : i = k
        · subst hi; simp [γ]
        · simp [γ, hi]
    rwa [hγ0]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hW.preimage hcont) 0 h0
  refine ⟨ε / 2, half_pos hε, hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
  exact half_lt_self hε

private lemma exists_superGeneral {n : ℕ} {s : OrientationPattern n}
    (hs : (realization s).Nonempty) :
    ∃ p ∈ realization s, SuperGeneral p := by
  -- Step 1: distinct x-coordinates
  let V₁ : {ij : Fin n × Fin n // ij.1 ≠ ij.2} → Set (Fin n → Point) :=
    fun ij => {p | (p ij.1.1).1 ≠ (p ij.1.2).1}
  have h1 := open_iInter_nonempty (isOpen_realization s) hs V₁
    (fun ij => by
      have ha : Continuous (fun p : Fin n → Point => (p ij.1.1).1) :=
        continuous_fst.comp (continuous_apply ij.1.1)
      have hb : Continuous (fun p : Fin n → Point => (p ij.1.2).1) :=
        continuous_fst.comp (continuous_apply ij.1.2)
      exact isOpen_ne_fun ha hb)
    (fun ij W hW _ ⟨p, hp⟩ => by
      by_cases hne : (p ij.1.1).1 ≠ (p ij.1.2).1
      · exact ⟨p, hp, hne⟩
      · push_neg at hne
        obtain ⟨δ, hδ, hmem⟩ := exists_shift_mem_open hW hp ij.1.1 (1, 0)
        refine ⟨_, hmem, ?_⟩
        simp only [V₁, mem_setOf_eq, Function.update_self, Function.update_of_ne ij.2.symm, mul_one]
        linarith)
  set U₁ := realization s ∩ ⋂ ij, V₁ ij
  -- Step 2: no parallel disjoint edges
  let V₂ : (Fin 4 ↪ Fin n) → Set (Fin n → Point) :=
    fun q => {p | cross (p (q 0)) (p (q 1)) (p (q 2)) (p (q 3)) ≠ 0}
  have h2 := open_iInter_nonempty h1.1 h1.2 V₂
    (fun q => by
      have hc : Continuous (fun p : Fin n → Point =>
          cross (p (q 0)) (p (q 1)) (p (q 2)) (p (q 3))) := by
        unfold cross
        have h0 : Continuous (fun p : Fin n → Point => p (q 0)) := continuous_apply _
        have h1 : Continuous (fun p : Fin n → Point => p (q 1)) := continuous_apply _
        have h2 : Continuous (fun p : Fin n → Point => p (q 2)) := continuous_apply _
        have h3 : Continuous (fun p : Fin n → Point => p (q 3)) := continuous_apply _
        fun_prop
      exact isOpen_ne_fun hc continuous_const)
    (fun q W hW hWU ⟨p, hp⟩ => by
      by_cases hne : cross (p (q 0)) (p (q 1)) (p (q 2)) (p (q 3)) ≠ 0
      · exact ⟨p, hp, hne⟩
      · push_neg at hne
        have hpU₁ : p ∈ U₁ := hWU hp
        have hx01 : (p (q 0)).1 ≠ (p (q 1)).1 := by
          have := mem_iInter.mp hpU₁.2 ⟨(q 0, q 1), q.injective.ne (by decide)⟩
          exact this
        let v : Point := (-((p (q 1)).2 - (p (q 0)).2), (p (q 1)).1 - (p (q 0)).1)
        obtain ⟨δ, hδ, hmem⟩ := exists_shift_mem_open hW hp (q 3) v
        refine ⟨_, hmem, ?_⟩
        simp only [V₂, mem_setOf_eq]
        have h03 : q 0 ≠ q 3 := q.injective.ne (by decide)
        have h13 : q 1 ≠ q 3 := q.injective.ne (by decide)
        have h23 : q 2 ≠ q 3 := q.injective.ne (by decide)
        simp only [Function.update_self, Function.update_of_ne h03,
          Function.update_of_ne h13, Function.update_of_ne h23]
        have hcalc : cross (p (q 0)) (p (q 1)) (p (q 2))
            ((p (q 3)).1 + δ * v.1, (p (q 3)).2 + δ * v.2) =
            cross (p (q 0)) (p (q 1)) (p (q 2)) (p (q 3)) +
            δ * (((p (q 1)).1 - (p (q 0)).1) ^ 2 + ((p (q 1)).2 - (p (q 0)).2) ^ 2) := by
          unfold cross; dsimp only [v]; ring
        rw [hcalc, hne, zero_add]
        have hpos : 0 < ((p (q 1)).1 - (p (q 0)).1) ^ 2 + ((p (q 1)).2 - (p (q 0)).2) ^ 2 := by
          have hsq : 0 < ((p (q 1)).1 - (p (q 0)).1) ^ 2 :=
            sq_pos_of_ne_zero (sub_ne_zero.mpr hx01.symm)
          linarith [sq_nonneg ((p (q 1)).2 - (p (q 0)).2)]
        exact (mul_pos hδ hpos).ne')
  set U₂ := U₁ ∩ ⋂ q, V₂ q
  -- Step 3: no three pairwise disjoint edges concurrent
  let V₃ : (Fin 6 ↪ Fin n) → Set (Fin n → Point) :=
    fun q => {p | concurPoly (p (q 0)) (p (q 1)) (p (q 2)) (p (q 3)) (p (q 4)) (p (q 5)) ≠ 0}
  have h3 := open_iInter_nonempty h2.1 h2.2 V₃
    (fun q => by
      have hc : Continuous (fun p : Fin n → Point =>
          concurPoly (p (q 0)) (p (q 1)) (p (q 2)) (p (q 3)) (p (q 4)) (p (q 5))) := by
        unfold concurPoly cross areaDet
        have h0 : Continuous (fun p : Fin n → Point => p (q 0)) := continuous_apply _
        have h1 : Continuous (fun p : Fin n → Point => p (q 1)) := continuous_apply _
        have h2 : Continuous (fun p : Fin n → Point => p (q 2)) := continuous_apply _
        have h3 : Continuous (fun p : Fin n → Point => p (q 3)) := continuous_apply _
        have h4 : Continuous (fun p : Fin n → Point => p (q 4)) := continuous_apply _
        have h5 : Continuous (fun p : Fin n → Point => p (q 5)) := continuous_apply _
        fun_prop
      exact isOpen_ne_fun hc continuous_const)
    (fun q W hW hWU ⟨p, hp⟩ => by
      by_cases hne : concurPoly (p (q 0)) (p (q 1)) (p (q 2)) (p (q 3)) (p (q 4)) (p (q 5)) ≠ 0
      · exact ⟨p, hp, hne⟩
      · push_neg at hne
        have hpU₂ : p ∈ U₂ := hWU hp
        have hgp : GeneralPosition p := hpU₂.1.1.1
        let q4 : Fin 4 ↪ Fin n := ⟨fun i => q ⟨i.1, by omega⟩, fun i j hij => by
          have := q.injective hij; ext; simpa using congrArg Fin.val this⟩
        have hD : cross (p (q 0)) (p (q 1)) (p (q 2)) (p (q 3)) ≠ 0 :=
          mem_iInter.mp hpU₂.2 q4
        set w := lineInter (p (q 0)) (p (q 1)) (p (q 2)) (p (q 3))
        have hw_ne : w ≠ p (q 4) := by
          intro heq
          have h0 : areaDet (p (q 0)) (p (q 1)) (p (q 4)) = 0 := by
            rw [← heq]; exact areaDet_lineInter_left
          exact generalPosition_ne_zero hgp (q.injective.ne (by decide))
            (q.injective.ne (by decide)) (q.injective.ne (by decide)) h0
        let v : Point := (w.2 - (p (q 4)).2, -(w.1 - (p (q 4)).1))
        obtain ⟨δ, hδ, hmem⟩ := exists_shift_mem_open hW hp (q 5) v
        refine ⟨_, hmem, ?_⟩
        simp only [V₃, mem_setOf_eq]
        have h05 : q 0 ≠ q 5 := q.injective.ne (by decide)
        have h15 : q 1 ≠ q 5 := q.injective.ne (by decide)
        have h25 : q 2 ≠ q 5 := q.injective.ne (by decide)
        have h35 : q 3 ≠ q 5 := q.injective.ne (by decide)
        have h45 : q 4 ≠ q 5 := q.injective.ne (by decide)
        simp only [Function.update_self, Function.update_of_ne h05, Function.update_of_ne h15,
          Function.update_of_ne h25, Function.update_of_ne h35, Function.update_of_ne h45]
        rw [concurPoly_eq_mul_areaDet hD]
        have hdet0 : areaDet (p (q 4)) (p (q 5)) w = 0 := by
          have := concurPoly_eq_mul_areaDet (e := p (q 4)) (f := p (q 5)) hD
          rw [hne] at this
          exact (mul_eq_zero.mp this.symm).resolve_left hD
        have hcalc : areaDet (p (q 4)) ((p (q 5)).1 + δ * v.1, (p (q 5)).2 + δ * v.2) w =
            areaDet (p (q 4)) (p (q 5)) w +
            δ * ((w.2 - (p (q 4)).2) ^ 2 + (w.1 - (p (q 4)).1) ^ 2) := by
          unfold areaDet; dsimp only [v]; ring
        rw [hcalc, hdet0, zero_add]
        have hpos : 0 < (w.2 - (p (q 4)).2) ^ 2 + (w.1 - (p (q 4)).1) ^ 2 := by
          by_cases hx : w.1 ≠ (p (q 4)).1
          · linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hx), sq_nonneg (w.2 - (p (q 4)).2)]
          · push_neg at hx
            have hy : w.2 ≠ (p (q 4)).2 := fun hy => hw_ne (Prod.ext hx hy)
            linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hy), sq_nonneg (w.1 - (p (q 4)).1)]
        exact mul_ne_zero hD (mul_pos hδ hpos).ne')
  obtain ⟨p, ⟨⟨⟨hp_real, hp_x⟩, hp_par⟩, hp_con⟩⟩ := h3.2
  refine ⟨p, hp_real, ⟨hp_real.1, ?_, ?_, ?_⟩⟩
  · intro i j hij; exact mem_iInter.mp hp_x ⟨(i, j), hij⟩
  · intro q; exact mem_iInter.mp hp_par q
  · intro q; exact mem_iInter.mp hp_con q

/-! ### Section 3: Edges, lines, slopes, and intersection points -/

private abbrev Edge (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}

private abbrev FourSet (n : ℕ) := {s : Finset (Fin n) // s.card = 4}

private def edgeToPair {n : ℕ} (e : Edge n) : Finset (Fin n) := {e.1.1, e.1.2}

private lemma card_edge (n : ℕ) : Fintype.card (Edge n) = n.choose 2 := by
  let e : Edge n ≃ {s : Finset (Fin n) // s.card = 2} :=
    { toFun := fun x => ⟨{x.1.1, x.1.2}, Finset.card_pair x.2.ne⟩
      invFun := fun s =>
        let u := s.1.orderEmbOfFin s.2
        ⟨(u 0, u 1), u.strictMono (by decide)⟩
      left_inv := fun ⟨⟨a, b⟩, hab⟩ => by
        ext1
        dsimp only
        set s : Finset (Fin n) := {a, b}
        have hs : s.card = 2 := Finset.card_pair hab.ne
        set u := s.orderEmbOfFin hs
        have h0 : u 0 ∈ s := Finset.orderEmbOfFin_mem s hs 0
        have h1 : u 1 ∈ s := Finset.orderEmbOfFin_mem s hs 1
        have hlt : u 0 < u 1 := u.strictMono (by decide)
        simp only [s, Finset.mem_insert, Finset.mem_singleton] at h0 h1
        rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
        · exact absurd (h0.trans h1.symm) hlt.ne
        · exact Prod.ext h0 h1
        · rw [h0, h1] at hlt; exact absurd hab (not_lt.mpr hlt.le)
        · exact absurd (h0.trans h1.symm) hlt.ne
      right_inv := fun ⟨s, hs⟩ => by
        ext1
        dsimp only
        set u := s.orderEmbOfFin hs
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.orderEmbOfFin_mem s hs 0
          · exact Finset.orderEmbOfFin_mem s hs 1
        · rw [hs, Finset.card_pair (u.strictMono (by decide)).ne] }
  rw [Fintype.card_congr e]
  have h2 : Fintype.card {s : Finset (Fin n) // s.card = 2} =
      ((Finset.univ : Finset (Fin n)).powersetCard 2).card := by
    rw [← Fintype.card_coe]
    apply Fintype.card_congr
    exact
      { toFun := fun s => ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩
        invFun := fun s => ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [h2, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma card_fourSet (n : ℕ) : Fintype.card (FourSet n) = n.choose 4 := by
  have h4 : Fintype.card (FourSet n) =
      ((Finset.univ : Finset (Fin n)).powersetCard 4).card := by
    rw [← Fintype.card_coe]
    apply Fintype.card_congr
    exact
      { toFun := fun s => ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩
        invFun := fun s => ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [h4, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private noncomputable def slope {n : ℕ} (p : Fin n → Point) (e : Edge n) : ℝ :=
  ((p e.1.2).2 - (p e.1.1).2) / ((p e.1.2).1 - (p e.1.1).1)

private noncomputable def evalLine {n : ℕ} (p : Fin n → Point) (e : Edge n) (x : ℝ) : ℝ :=
  (p e.1.1).2 + slope p e * (x - (p e.1.1).1)

private lemma areaDet_eq_evalLine {n : ℕ} {p : Fin n → Point} (hp : SuperGeneral p)
    (e : Edge n) (q : Point) :
    areaDet (p e.1.1) (p e.1.2) q =
      ((p e.1.2).1 - (p e.1.1).1) * (q.2 - evalLine p e q.1) := by
  have hx : (p e.1.2).1 - (p e.1.1).1 ≠ 0 :=
    sub_ne_zero.mpr (hp.distinct_x e.1.2 e.1.1 e.2.ne')
  unfold areaDet evalLine slope
  field_simp [hx]
  ring

private lemma evalLine_eq_iff_areaDet {n : ℕ} {p : Fin n → Point} (hp : SuperGeneral p)
    (e : Edge n) (q : Point) :
    evalLine p e q.1 = q.2 ↔ areaDet (p e.1.1) (p e.1.2) q = 0 := by
  rw [areaDet_eq_evalLine hp, mul_eq_zero]
  have hx : (p e.1.2).1 - (p e.1.1).1 ≠ 0 :=
    sub_ne_zero.mpr (hp.distinct_x e.1.2 e.1.1 e.2.ne')
  constructor
  · intro h; right; linarith
  · rintro (h | h)
    · exact absurd h hx
    · linarith

private lemma evalLine_sub_eq {n : ℕ} (p : Fin n → Point) (e : Edge n) (x₁ x₂ : ℝ) :
    evalLine p e x₁ - evalLine p e x₂ = slope p e * (x₁ - x₂) := by
  unfold evalLine; ring

private lemma evalLine_eq_of_on {n : ℕ} {p : Fin n → Point} {e : Edge n} {v : Point}
    (hv : evalLine p e v.1 = v.2) (x : ℝ) :
    evalLine p e x = v.2 + slope p e * (x - v.1) := by
  have := evalLine_sub_eq p e x v.1
  linarith

private lemma cross_ne_zero_of_ne_edges {n : ℕ} {p : Fin n → Point} (hp : SuperGeneral p)
    {e₁ e₂ : Edge n} (hne : e₁ ≠ e₂) :
    cross (p e₁.1.1) (p e₁.1.2) (p e₂.1.1) (p e₂.1.2) ≠ 0 := by
  rcases e₁ with ⟨⟨a, b⟩, hab⟩
  rcases e₂ with ⟨⟨c, d⟩, hcd⟩
  have hne' : (a, b) ≠ (c, d) := fun h => hne (Subtype.ext h)
  by_cases hac : a = c
  · subst hac
    have hbd : b ≠ d := fun h => hne' (by rw [h])
    rw [← areaDet_eq_cross]
    exact generalPosition_ne_zero hp.gp hab.ne hcd.ne hbd
  · by_cases had : a = d
    · subst had
      have hbc : b ≠ c := fun h => by subst h; exact hab.not_gt hcd
      have hcr : cross (p a) (p b) (p c) (p a) = -areaDet (p a) (p b) (p c) := by
        unfold cross areaDet; ring
      rw [hcr]
      exact neg_ne_zero.mpr (generalPosition_ne_zero hp.gp hab.ne hcd.ne' hbc)
    · by_cases hbc : b = c
      · subst hbc
        have hcr : cross (p a) (p b) (p b) (p d) = areaDet (p a) (p b) (p d) := by
          unfold cross areaDet; ring
        rw [hcr]
        exact generalPosition_ne_zero hp.gp hab.ne (hab.trans hcd).ne hcd.ne
      · by_cases hbd : b = d
        · subst hbd
          have hcr : cross (p a) (p b) (p c) (p b) = -areaDet (p a) (p b) (p c) := by
            unfold cross areaDet; ring
          rw [hcr]
          exact neg_ne_zero.mpr (generalPosition_ne_zero hp.gp hab.ne hac hbc)
        · let q : Fin 4 ↪ Fin n :=
            ⟨![a, b, c, d], by
              intro i j hij
              fin_cases i <;> fin_cases j <;> simp at hij ⊢
              all_goals first
                | exact absurd hij hab.ne
                | exact absurd hij hab.ne'
                | exact absurd hij hac
                | exact absurd hij (Ne.symm hac)
                | exact absurd hij had
                | exact absurd hij (Ne.symm had)
                | exact absurd hij hbc
                | exact absurd hij (Ne.symm hbc)
                | exact absurd hij hbd
                | exact absurd hij (Ne.symm hbd)
                | exact absurd hij hcd.ne
                | exact absurd hij hcd.ne'⟩
          exact hp.no_parallel q

private lemma slope_injective {n : ℕ} {p : Fin n → Point} (hp : SuperGeneral p) :
    Function.Injective (slope p) := by
  intro e₁ e₂ hslope
  by_contra hne
  have hcr := cross_ne_zero_of_ne_edges hp hne
  have hx₁ : (p e₁.1.2).1 - (p e₁.1.1).1 ≠ 0 :=
    sub_ne_zero.mpr (hp.distinct_x _ _ e₁.2.ne')
  have hx₂ : (p e₂.1.2).1 - (p e₂.1.1).1 ≠ 0 :=
    sub_ne_zero.mpr (hp.distinct_x _ _ e₂.2.ne')
  unfold slope at hslope
  rw [div_eq_div_iff hx₁ hx₂] at hslope
  apply hcr
  unfold cross
  linarith

private lemma exists_orderEmbOfFin_eq {α : Type*} [LinearOrder α] (s : Finset α) {k : ℕ}
    (hs : s.card = k) {x : α} (hx : x ∈ s) :
    ∃ i : Fin k, s.orderEmbOfFin hs i = x := by
  have h : x ∈ Set.range (s.orderEmbOfFin hs) := by
    rw [Finset.range_orderEmbOfFin]
    exact hx
  exact h

private lemma disjoint_edge_ne {n : ℕ} {e₁ e₂ : Edge n}
    (hd : Disjoint (edgeToPair e₁) (edgeToPair e₂)) :
    e₁.1.1 ≠ e₂.1.1 ∧ e₁.1.1 ≠ e₂.1.2 ∧ e₁.1.2 ≠ e₂.1.1 ∧ e₁.1.2 ≠ e₂.1.2 := by
  have h := Finset.disjoint_left.mp hd
  refine ⟨fun heq => h (a := e₁.1.1) (by simp [edgeToPair]) (by rw [heq]; simp [edgeToPair]),
          fun heq => h (a := e₁.1.1) (by simp [edgeToPair]) (by rw [heq]; simp [edgeToPair]),
          fun heq => h (a := e₁.1.2) (by simp [edgeToPair]) (by rw [heq]; simp [edgeToPair]),
          fun heq => h (a := e₁.1.2) (by simp [edgeToPair]) (by rw [heq]; simp [edgeToPair])⟩

private def fin6Emb {α : Type*} (a b c d e f : α)
    (h : ([a, b, c, d, e, f] : List α).Nodup) : Fin 6 ↪ α :=
  ⟨fun i => [a, b, c, d, e, f].get i, fun _ _ hij => List.nodup_iff_injective_get.mp h hij⟩

private def pairOfFour {n : ℕ} (r : Fin 3) (s : FourSet n) : Edge n × Edge n :=
  let u := s.1.orderEmbOfFin s.2
  match r with
  | ⟨0, _⟩ => (⟨(u 0, u 1), u.strictMono (by decide)⟩, ⟨(u 2, u 3), u.strictMono (by decide)⟩)
  | ⟨1, _⟩ => (⟨(u 0, u 2), u.strictMono (by decide)⟩, ⟨(u 1, u 3), u.strictMono (by decide)⟩)
  | ⟨2, _⟩ => (⟨(u 0, u 3), u.strictMono (by decide)⟩, ⟨(u 1, u 2), u.strictMono (by decide)⟩)

private lemma pairOfFour_disjoint {n : ℕ} (r : Fin 3) (s : FourSet n) :
    Disjoint (edgeToPair (pairOfFour r s).1) (edgeToPair (pairOfFour r s).2) := by
  set u := s.1.orderEmbOfFin s.2
  fin_cases r <;>
    simp only [pairOfFour, edgeToPair, Finset.disjoint_left, Finset.mem_insert,
      Finset.mem_singleton] <;>
    rintro x (rfl | rfl) (h | h) <;>
    exact absurd (u.injective h) (by decide)

private lemma pairOfFour_union {n : ℕ} (r : Fin 3) (s : FourSet n) :
    edgeToPair (pairOfFour r s).1 ∪ edgeToPair (pairOfFour r s).2 = s.1 := by
  set u := s.1.orderEmbOfFin s.2
  apply Finset.eq_of_subset_of_card_le
  · fin_cases r <;>
      simp only [pairOfFour, edgeToPair, Finset.union_subset_iff, Finset.insert_subset_iff,
        Finset.singleton_subset_iff] <;>
      exact ⟨⟨Finset.orderEmbOfFin_mem s.1 s.2 _, Finset.orderEmbOfFin_mem s.1 s.2 _⟩,
             ⟨Finset.orderEmbOfFin_mem s.1 s.2 _, Finset.orderEmbOfFin_mem s.1 s.2 _⟩⟩
  · rw [Finset.card_union_of_disjoint (pairOfFour_disjoint r s), s.2]
    fin_cases r <;> simp only [pairOfFour, edgeToPair]
    · rw [Finset.card_pair (u.strictMono (by decide : (0 : Fin 4) < 1)).ne,
          Finset.card_pair (u.strictMono (by decide : (2 : Fin 4) < 3)).ne]
    · rw [Finset.card_pair (u.strictMono (by decide : (0 : Fin 4) < 2)).ne,
          Finset.card_pair (u.strictMono (by decide : (1 : Fin 4) < 3)).ne]
    · rw [Finset.card_pair (u.strictMono (by decide : (0 : Fin 4) < 3)).ne,
          Finset.card_pair (u.strictMono (by decide : (1 : Fin 4) < 2)).ne]

private abbrev InterIdx (n : ℕ) := Fin n ⊕ (Fin 3 × FourSet n)

private noncomputable def ptOfIdx {n : ℕ} (p : Fin n → Point) : InterIdx n → Point
  | Sum.inl i => p i
  | Sum.inr (r, s) =>
      let e := pairOfFour r s
      lineInter (p e.1.1.1) (p e.1.1.2) (p e.2.1.1) (p e.2.1.2)

private noncomputable def incidentEdges {n : ℕ} (p : Fin n → Point) (v : Point) :
    Finset (Edge n) :=
  Finset.univ.filter (fun e => evalLine p e v.1 = v.2)

private lemma mem_incidentEdges_vertex {n : ℕ} {p : Fin n → Point} (hp : SuperGeneral p)
    (i : Fin n) (e : Edge n) :
    e ∈ incidentEdges p (p i) ↔ i ∈ edgeToPair e := by
  simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and,
    evalLine_eq_iff_areaDet hp, edgeToPair, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    by_contra hni
    push_neg at hni
    exact generalPosition_ne_zero hp.gp e.2.ne hni.1.symm hni.2.symm h
  · rintro (rfl | rfl)
    · exact areaDet_self_left _ _
    · exact areaDet_self_right _ _

private lemma card_incidentEdges_vertex {n : ℕ} {p : Fin n → Point} (hp : SuperGeneral p)
    (i : Fin n) :
    (incidentEdges p (p i)).card = n - 1 := by
  have heq : (incidentEdges p (p i)).card = Fintype.card {j : Fin n // j ≠ i} := by
    rw [← Fintype.card_coe]
    apply Fintype.card_congr
    exact
      { toFun := fun ⟨e, he⟩ =>
          have hmem := (mem_incidentEdges_vertex hp i e).mp he
          if h1 : e.1.1 = i then ⟨e.1.2, by rw [← h1]; exact e.2.ne'⟩
          else ⟨e.1.1, h1⟩
        invFun := fun ⟨j, hj⟩ =>
          if hlt : j < i then
            ⟨⟨(j, i), hlt⟩, (mem_incidentEdges_vertex hp i _).mpr (by simp [edgeToPair])⟩
          else
            ⟨⟨(i, j), lt_of_le_of_ne (not_lt.mp hlt) hj.symm⟩,
              (mem_incidentEdges_vertex hp i _).mpr (by simp [edgeToPair])⟩
        left_inv := fun ⟨⟨⟨a, b⟩, hab⟩, he⟩ => by
          have hmem := (mem_incidentEdges_vertex hp i ⟨(a, b), hab⟩).mp he
          simp only [edgeToPair, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl
          · simp [hab.not_gt]
          · simp [hab.ne, hab]
        right_inv := fun ⟨j, hj⟩ => by
          by_cases hlt : j < i
          · simp [hlt, hlt.ne]
          · simp [hlt] }
  rw [heq, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]

private lemma eq_of_two_lines_inter {n : ℕ} {p : Fin n → Point} (hp : SuperGeneral p)
    {e₁ e₂ : Edge n} (hne : e₁ ≠ e₂) {v w : Point}
    (hv1 : evalLine p e₁ v.1 = v.2) (hv2 : evalLine p e₂ v.1 = v.2)
    (hw1 : evalLine p e₁ w.1 = w.2) (hw2 : evalLine p e₂ w.1 = w.2) :
    v = w := by
  have h1 := evalLine_sub_eq p e₁ v.1 w.1
  have h2 := evalLine_sub_eq p e₂ v.1 w.1
  rw [hv1, hw1] at h1
  rw [hv2, hw2] at h2
  have hmul : (slope p e₁ - slope p e₂) * (v.1 - w.1) = 0 := by linarith
  have hsne : slope p e₁ - slope p e₂ ≠ 0 :=
    sub_ne_zero.mpr (fun h => hne (slope_injective hp h))
  have hx : v.1 = w.1 := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hsne)
  have hy : v.2 = w.2 := by rw [← hv1, ← hw1, hx]
  exact Prod.ext hx hy

private lemma incidentEdges_inter {n : ℕ} {p : Fin n → Point} (hp : SuperGeneral p)
    (r : Fin 3) (s : FourSet n) :
    incidentEdges p (ptOfIdx p (Sum.inr (r, s))) =
      {(pairOfFour r s).1, (pairOfFour r s).2} := by
  set e₁ := (pairOfFour r s).1
  set e₂ := (pairOfFour r s).2
  set w := ptOfIdx p (Sum.inr (r, s))
  have hdisj : Disjoint (edgeToPair e₁) (edgeToPair e₂) := pairOfFour_disjoint r s
  have hne12 : e₁ ≠ e₂ := by
    intro heq
    have hmem1 : e₁.1.1 ∈ edgeToPair e₁ := by simp [edgeToPair]
    have hmem2 : e₁.1.1 ∈ edgeToPair e₂ := by rw [← heq]; exact hmem1
    exact Finset.disjoint_left.mp hdisj hmem1 hmem2
  have hD : cross (p e₁.1.1) (p e₁.1.2) (p e₂.1.1) (p e₂.1.2) ≠ 0 :=
    cross_ne_zero_of_ne_edges hp hne12
  have hw1 : evalLine p e₁ w.1 = w.2 :=
    (evalLine_eq_iff_areaDet hp e₁ w).mpr areaDet_lineInter_left
  have hw2 : evalLine p e₂ w.1 = w.2 :=
    (evalLine_eq_iff_areaDet hp e₂ w).mpr (areaDet_lineInter_right hD)
  ext e₃
  simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hw3
    by_contra hnot
    push_neg at hnot
    rcases hnot with ⟨hne31, hne32⟩
    -- Check if e₃ shares a vertex with e₁ or e₂
    by_cases hd1 : Disjoint (edgeToPair e₃) (edgeToPair e₁)
    · by_cases hd2 : Disjoint (edgeToPair e₃) (edgeToPair e₂)
      · -- e₁, e₂, e₃ are pairwise disjoint -> contradicts no_concur
        have h12 := disjoint_edge_ne hdisj
        have h13 := disjoint_edge_ne hd1.symm
        have h23 := disjoint_edge_ne hd2.symm
        have hnodup : ([e₁.1.1, e₁.1.2, e₂.1.1, e₂.1.2, e₃.1.1, e₃.1.2] : List (Fin n)).Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, not_false_eq_true, and_true]
          exact ⟨⟨e₁.2.ne, h12.1, h12.2.1, h13.1, h13.2.1⟩,
                 ⟨h12.2.2.1, h12.2.2.2, h13.2.2.1, h13.2.2.2⟩,
                 ⟨e₂.2.ne, h23.1, h23.2.1⟩,
                 ⟨h23.2.2.1, h23.2.2.2⟩,
                 e₃.2.ne⟩
        let q : Fin 6 ↪ Fin n := fin6Emb e₁.1.1 e₁.1.2 e₂.1.1 e₂.1.2 e₃.1.1 e₃.1.2 hnodup
        have hcon := hp.no_concur q
        have hdet : areaDet (p e₃.1.1) (p e₃.1.2) w = 0 :=
          (evalLine_eq_iff_areaDet hp e₃ w).mp hw3
        have hdet' : areaDet (p e₃.1.1) (p e₃.1.2)
            (lineInter (p e₁.1.1) (p e₁.1.2) (p e₂.1.1) (p e₂.1.2)) = 0 := hdet
        have hzero : concurPoly (p e₁.1.1) (p e₁.1.2) (p e₂.1.1) (p e₂.1.2)
            (p e₃.1.1) (p e₃.1.2) = 0 := by
          rw [concurPoly_eq_mul_areaDet hD, hdet', mul_zero]
        exact hcon hzero
      · rw [Finset.not_disjoint_iff] at hd2
        obtain ⟨i, hi3, hi2⟩ := hd2
        have hp3 : evalLine p e₃ (p i).1 = (p i).2 := by
          have := (mem_incidentEdges_vertex hp i e₃).mpr hi3
          simpa [incidentEdges] using this
        have hp2 : evalLine p e₂ (p i).1 = (p i).2 := by
          have := (mem_incidentEdges_vertex hp i e₂).mpr hi2
          simpa [incidentEdges] using this
        have hwi : w = p i := eq_of_two_lines_inter hp hne32 hw3 hw2 hp3 hp2
        have hi1 : i ∈ edgeToPair e₁ := by
          rw [← mem_incidentEdges_vertex hp]
          simpa [incidentEdges, hwi] using hw1
        exact Finset.disjoint_left.mp hdisj hi1 hi2
    · rw [Finset.not_disjoint_iff] at hd1
      obtain ⟨i, hi3, hi1⟩ := hd1
      have hp3 : evalLine p e₃ (p i).1 = (p i).2 := by
        have := (mem_incidentEdges_vertex hp i e₃).mpr hi3
        simpa [incidentEdges] using this
      have hp1 : evalLine p e₁ (p i).1 = (p i).2 := by
        have := (mem_incidentEdges_vertex hp i e₁).mpr hi1
        simpa [incidentEdges] using this
      have hwi : w = p i := eq_of_two_lines_inter hp hne31 hw3 hw1 hp3 hp1
      have hi2 : i ∈ edgeToPair e₂ := by
        rw [← mem_incidentEdges_vertex hp]
        simpa [incidentEdges, hwi] using hw2
      exact Finset.disjoint_left.mp hdisj hi1 hi2
  · rintro (rfl | rfl)
    · exact hw1
    · exact hw2

private lemma card_incidentEdges_inter {n : ℕ} {p : Fin n → Point} (hp : SuperGeneral p)
    (r : Fin 3) (s : FourSet n) :
    (incidentEdges p (ptOfIdx p (Sum.inr (r, s)))).card = 2 := by
  rw [incidentEdges_inter hp r s]
  apply Finset.card_pair
  intro heq
  have hdisj := pairOfFour_disjoint r s
  have hmem : (pairOfFour r s).1.1.1 ∈ edgeToPair (pairOfFour r s).1 := by simp [edgeToPair]
  exact Finset.disjoint_left.mp hdisj hmem (heq ▸ hmem)

private lemma exists_interIdx_of_evalLine_eq {n : ℕ} {p : Fin n → Point} (hp : SuperGeneral p)
    {e₁ e₂ : Edge n} (hne : e₁ ≠ e₂) {x : ℝ}
    (heq : evalLine p e₁ x = evalLine p e₂ x) :
    ∃ idx : InterIdx n, ptOfIdx p idx = (x, evalLine p e₁ x) := by
  by_cases hd : Disjoint (edgeToPair e₁) (edgeToPair e₂)
  · set S : Finset (Fin n) := edgeToPair e₁ ∪ edgeToPair e₂
    have hcard : S.card = 4 := by
      rw [Finset.card_union_of_disjoint hd]
      simp [edgeToPair, Finset.card_pair e₁.2.ne, Finset.card_pair e₂.2.ne]
    let s : FourSet n := ⟨S, hcard⟩
    set u := s.1.orderEmbOfFin s.2
    have hu0 : u 0 ∈ S := Finset.orderEmbOfFin_mem s.1 s.2 0
    have hmin : ∀ z ∈ S, u 0 ≤ z := by
      intro z hz
      obtain ⟨k, hk⟩ := exists_orderEmbOfFin_eq s.1 s.2 hz
      rw [← hk]
      exact u.monotone (Fin.zero_le k)
    have hpair_eq : ∃ r : Fin 3,
        ({e₁, e₂} : Finset (Edge n)) = {(pairOfFour r s).1, (pairOfFour r s).2} := by
      have aux : ∀ (ea eb : Edge n), edgeToPair ea ∪ edgeToPair eb = S →
          Disjoint (edgeToPair ea) (edgeToPair eb) → u 0 ∈ edgeToPair ea →
          ∃ r : Fin 3, ({ea, eb} : Finset (Edge n)) =
            {(pairOfFour r s).1, (pairOfFour r s).2} := by
        intro ea eb hunion hdj h0a
        have ha1 : ea.1.1 = u 0 := by
          have h1 : ea.1.1 ∈ S := hunion ▸ Finset.mem_union_left _ (by simp [edgeToPair])
          have hle : u 0 ≤ ea.1.1 := hmin _ h1
          simp only [edgeToPair, Finset.mem_insert, Finset.mem_singleton] at h0a
          rcases h0a with h0a | h0a
          · exact h0a.symm
          · exact absurd (h0a ▸ hle) ea.2.not_ge
        have ha2_mem : ea.1.2 ∈ S := hunion ▸ Finset.mem_union_left _ (by simp [edgeToPair])
        obtain ⟨k, hk⟩ := exists_orderEmbOfFin_eq s.1 s.2 ha2_mem
        have hk0 : k ≠ 0 := by
          intro hk0; subst hk0
          exact ea.2.ne (ha1.trans (show u 0 = ea.1.2 from hk))
        have hcomp : ∀ (r : Fin 3), (pairOfFour r s).1 = ea →
            (pairOfFour r s).2 = eb := by
          intro r hr1
          have hsets : edgeToPair (pairOfFour r s).2 = edgeToPair eb := by
            have hu1 := pairOfFour_union r s
            have hd1 := pairOfFour_disjoint r s
            rw [hr1] at hu1 hd1
            change edgeToPair ea ∪ edgeToPair (pairOfFour r s).2 = S at hu1
            ext z
            constructor
            · intro hz
              have hzS : z ∈ S := hu1 ▸ Finset.mem_union_right _ hz
              rw [← hunion, Finset.mem_union] at hzS
              exact hzS.resolve_left (Finset.disjoint_right.mp hd1 hz)
            · intro hz
              have hzS : z ∈ S := hunion ▸ Finset.mem_union_right _ hz
              rw [← hu1, Finset.mem_union] at hzS
              exact hzS.resolve_left (Finset.disjoint_right.mp hdj hz)
          ext1
          have hm1 : (pairOfFour r s).2.1.1 ∈ edgeToPair eb := hsets ▸ by simp [edgeToPair]
          have hm2 : (pairOfFour r s).2.1.2 ∈ edgeToPair eb := hsets ▸ by simp [edgeToPair]
          simp only [edgeToPair, Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
          rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
          · exact absurd (h1.trans h2.symm) (pairOfFour r s).2.2.ne
          · exact Prod.ext h1 h2
          · have hlt := (pairOfFour r s).2.2
            rw [h1, h2] at hlt
            exact absurd eb.2 (not_lt.mpr hlt.le)
          · exact absurd (h1.trans h2.symm) (pairOfFour r s).2.2.ne
        fin_cases k
        · exact absurd rfl hk0
        · refine ⟨0, ?_⟩
          have hr1 : (pairOfFour 0 s).1 = ea := Subtype.ext (Prod.ext ha1.symm hk)
          rw [hr1, hcomp 0 hr1]
        · refine ⟨1, ?_⟩
          have hr1 : (pairOfFour 1 s).1 = ea := Subtype.ext (Prod.ext ha1.symm hk)
          rw [hr1, hcomp 1 hr1]
        · refine ⟨2, ?_⟩
          have hr1 : (pairOfFour 2 s).1 = ea := Subtype.ext (Prod.ext ha1.symm hk)
          rw [hr1, hcomp 2 hr1]
      rcases Finset.mem_union.mp hu0 with h01 | h02
      · exact aux e₁ e₂ rfl hd h01
      · obtain ⟨r, hr⟩ := aux e₂ e₁ (Finset.union_comm _ _) hd.symm h02
        exact ⟨r, by rw [Finset.pair_comm]; exact hr⟩
    obtain ⟨r, hr⟩ := hpair_eq
    refine ⟨Sum.inr (r, s), ?_⟩
    set w := ptOfIdx p (Sum.inr (r, s))
    have hinc := incidentEdges_inter hp r s
    have hw1 : evalLine p e₁ w.1 = w.2 := by
      have hm : e₁ ∈ incidentEdges p w := by
        rw [hinc, ← hr]; simp
      simpa [incidentEdges] using hm
    have hw2 : evalLine p e₂ w.1 = w.2 := by
      have hm : e₂ ∈ incidentEdges p w := by
        rw [hinc, ← hr]; simp
      simpa [incidentEdges] using hm
    exact eq_of_two_lines_inter hp hne hw1 hw2 rfl heq.symm
  · rw [Finset.not_disjoint_iff] at hd
    obtain ⟨i, hi1, hi2⟩ := hd
    refine ⟨Sum.inl i, ?_⟩
    have hp1 : evalLine p e₁ (p i).1 = (p i).2 := by
      simpa [incidentEdges] using (mem_incidentEdges_vertex hp i e₁).mpr hi1
    have hp2 : evalLine p e₂ (p i).1 = (p i).2 := by
      simpa [incidentEdges] using (mem_incidentEdges_vertex hp i e₂).mpr hi2
    exact eq_of_two_lines_inter hp hne hp1 hp2 rfl heq.symm

private lemma ptOfIdx_injective {n : ℕ} {p : Fin n → Point} (hp : SuperGeneral p) :
    Function.Injective (ptOfIdx p) := by
  intro a b hab
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      by_contra hij
      have hne : i ≠ j := fun h => hij (congrArg Sum.inl h)
      exact hp.distinct_x i j hne (congrArg Prod.fst hab)
    | inr rs =>
      rcases rs with ⟨r, s⟩
      exfalso
      have hinc : incidentEdges p (p i) = {(pairOfFour r s).1, (pairOfFour r s).2} := by
        change incidentEdges p (ptOfIdx p (Sum.inl i)) = _
        rw [hab]; exact incidentEdges_inter hp r s
      have h1 : i ∈ edgeToPair (pairOfFour r s).1 := by
        rw [← mem_incidentEdges_vertex hp, hinc]; simp
      have h2 : i ∈ edgeToPair (pairOfFour r s).2 := by
        rw [← mem_incidentEdges_vertex hp, hinc]; simp
      exact Finset.disjoint_left.mp (pairOfFour_disjoint r s) h1 h2
  | inr rs =>
    cases b with
    | inl j =>
      rcases rs with ⟨r, s⟩
      exfalso
      have hinc : incidentEdges p (p j) = {(pairOfFour r s).1, (pairOfFour r s).2} := by
        change incidentEdges p (ptOfIdx p (Sum.inl j)) = _
        rw [← hab]; exact incidentEdges_inter hp r s
      have h1 : j ∈ edgeToPair (pairOfFour r s).1 := by
        rw [← mem_incidentEdges_vertex hp, hinc]; simp
      have h2 : j ∈ edgeToPair (pairOfFour r s).2 := by
        rw [← mem_incidentEdges_vertex hp, hinc]; simp
      exact Finset.disjoint_left.mp (pairOfFour_disjoint r s) h1 h2
    | inr rs' =>
      rcases rs with ⟨r₁, s₁⟩
      rcases rs' with ⟨r₂, s₂⟩
      have hinc : ({(pairOfFour r₁ s₁).1, (pairOfFour r₁ s₁).2} : Finset (Edge n)) =
          {(pairOfFour r₂ s₂).1, (pairOfFour r₂ s₂).2} := by
        rw [← incidentEdges_inter hp r₁ s₁, ← incidentEdges_inter hp r₂ s₂, hab]
      have hs : s₁ = s₂ := by
        ext1
        rw [← pairOfFour_union r₁ s₁, ← pairOfFour_union r₂ s₂]
        have h1 : (pairOfFour r₁ s₁).1 = (pairOfFour r₂ s₂).1 ∧
            (pairOfFour r₁ s₁).2 = (pairOfFour r₂ s₂).2 ∨
            (pairOfFour r₁ s₁).1 = (pairOfFour r₂ s₂).2 ∧
            (pairOfFour r₁ s₁).2 = (pairOfFour r₂ s₂).1 := by
          have hm1 : (pairOfFour r₁ s₁).1 ∈ ({(pairOfFour r₂ s₂).1, (pairOfFour r₂ s₂).2} : Finset _) :=
            hinc ▸ by simp
          have hm2 : (pairOfFour r₁ s₁).2 ∈ ({(pairOfFour r₂ s₂).1, (pairOfFour r₂ s₂).2} : Finset _) :=
            hinc ▸ by simp
          have hne1 : (pairOfFour r₁ s₁).1 ≠ (pairOfFour r₁ s₁).2 := by
            intro heq
            have hm : (pairOfFour r₁ s₁).1.1.1 ∈ edgeToPair (pairOfFour r₁ s₁).1 := by
              simp [edgeToPair]
            exact Finset.disjoint_left.mp (pairOfFour_disjoint r₁ s₁) hm (heq ▸ hm)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
          rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
          · exact absurd (h1.trans h2.symm) hne1
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ⟨h1, h2⟩
          · exact absurd (h1.trans h2.symm) hne1
        rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [ha, hb]
        · rw [ha, hb, Finset.union_comm]
      subst hs
      congr 1
      have hr : r₁ = r₂ := by
        set u := s₁.1.orderEmbOfFin s₁.2
        have hmem : (pairOfFour r₁ s₁).1 ∈
            ({(pairOfFour r₂ s₁).1, (pairOfFour r₂ s₁).2} : Finset (Edge n)) :=
          hinc ▸ by simp
        have hfst : ∀ r : Fin 3, (pairOfFour r s₁).1.1.1 = u 0 := fun r => by
          fin_cases r <;> rfl
        have heq1 : (pairOfFour r₁ s₁).1 = (pairOfFour r₂ s₁).1 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          refine hmem.resolve_right fun h => ?_
          have hm1 : u 0 ∈ edgeToPair (pairOfFour r₂ s₁).1 := by
            rw [← hfst r₂]; simp [edgeToPair]
          have hm2 : u 0 ∈ edgeToPair (pairOfFour r₂ s₁).2 := by
            rw [← h, ← hfst r₁]; simp [edgeToPair]
          exact Finset.disjoint_left.mp (pairOfFour_disjoint r₂ s₁) hm1 hm2
        have hsnd : (pairOfFour r₁ s₁).1.1.2 = (pairOfFour r₂ s₁).1.1.2 :=
          congrArg (fun e => e.1.2) heq1
        fin_cases r₁ <;> fin_cases r₂
        all_goals first
          | rfl
          | exact absurd (u.injective hsnd) (by decide)
      rw [hr]

/-! ### Section 4: Sweep sample points and distinct sign sets -/

private noncomputable def xCoords {n : ℕ} (p : Fin n → Point) : Finset ℝ :=
  Finset.univ.image (fun idx : InterIdx n => (ptOfIdx p idx).1)

private lemma xCoords_nonempty {n : ℕ} (hn : 2 ≤ n) (p : Fin n → Point) :
    (xCoords p).Nonempty :=
  ⟨(ptOfIdx p (Sum.inl ⟨0, by omega⟩)).1, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

private noncomputable def tInit {n : ℕ} (hn : 2 ≤ n) (p : Fin n → Point) : ℝ :=
  (xCoords p).min' (xCoords_nonempty hn p) - 1

private lemma tInit_lt {n : ℕ} (hn : 2 ≤ n) (p : Fin n → Point) (idx : InterIdx n) :
    tInit hn p < (ptOfIdx p idx).1 := by
  have hm : (xCoords p).min' (xCoords_nonempty hn p) ≤ (ptOfIdx p idx).1 :=
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  unfold tInit
  linarith

private noncomputable def tAfter {n : ℕ} (p : Fin n → Point) (x₀ : ℝ) : ℝ :=
  let above := (xCoords p).filter (fun x => x₀ < x)
  if h : above.Nonempty then (x₀ + above.min' h) / 2 else x₀ + 1

private lemma lt_tAfter {n : ℕ} (p : Fin n → Point) (x₀ : ℝ) :
    x₀ < tAfter p x₀ := by
  unfold tAfter
  dsimp only
  split_ifs with h
  · have hlt : x₀ < ((xCoords p).filter (fun x => x₀ < x)).min' h :=
      (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
    linarith
  · linarith

private lemma tAfter_lt_of_gt {n : ℕ} (p : Fin n → Point) {x₀ x : ℝ}
    (hx : x ∈ xCoords p) (hgt : x₀ < x) :
    tAfter p x₀ < x := by
  unfold tAfter
  have hmem : x ∈ (xCoords p).filter (fun y => x₀ < y) := Finset.mem_filter.mpr ⟨hx, hgt⟩
  have hne : ((xCoords p).filter (fun y => x₀ < y)).Nonempty := ⟨x, hmem⟩
  rw [dif_pos hne]
  have hle : ((xCoords p).filter (fun y => x₀ < y)).min' hne ≤ x := Finset.min'_le _ _ hmem
  linarith

private lemma no_inter_in_interval {n : ℕ} {p : Fin n → Point} (hp : SuperGeneral p)
    {e₁ e₂ : Edge n} (hne : e₁ ≠ e₂) {x₀ x : ℝ}
    (h1 : x₀ < x) (h2 : x ≤ tAfter p x₀) :
    evalLine p e₁ x ≠ evalLine p e₂ x := by
  intro heq
  obtain ⟨idx, hidx⟩ := exists_interIdx_of_evalLine_eq hp hne heq
  have hxmem : x ∈ xCoords p := by
    have : x = (ptOfIdx p idx).1 := by rw [hidx]
    rw [this]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  linarith [tAfter_lt_of_gt p hxmem h1]

private lemma order_preserved_on_tAfter {n : ℕ} {p : Fin n → Point} (hp : SuperGeneral p)
    {e₁ e₂ : Edge n} {x₀ : ℝ}
    (hlt : evalLine p e₁ x₀ < evalLine p e₂ x₀) :
    evalLine p e₁ (tAfter p x₀) < evalLine p e₂ (tAfter p x₀) := by
  have hne : e₁ ≠ e₂ := fun h => by subst h; exact lt_irrefl _ hlt
  by_contra hge
  push_neg at hge
  set a := evalLine p e₂ x₀ - evalLine p e₁ x₀
  set b := evalLine p e₁ (tAfter p x₀) - evalLine p e₂ (tAfter p x₀)
  have ha : 0 < a := sub_pos.mpr hlt
  have hb : 0 ≤ b := sub_nonneg.mpr hge
  have hab : 0 < a + b := by linarith
  have htx : 0 < tAfter p x₀ - x₀ := sub_pos.mpr (lt_tAfter p x₀)
  set xstar := x₀ + (a / (a + b)) * (tAfter p x₀ - x₀)
  have hx1 : x₀ < xstar := by
    have : 0 < (a / (a + b)) * (tAfter p x₀ - x₀) := mul_pos (div_pos ha hab) htx
    linarith
  have hx2 : xstar ≤ tAfter p x₀ := by
    have hle1 : a / (a + b) ≤ 1 := (div_le_one hab).mpr (by linarith)
    have : (a / (a + b)) * (tAfter p x₀ - x₀) ≤ 1 * (tAfter p x₀ - x₀) :=
      mul_le_mul_of_nonneg_right hle1 htx.le
    linarith
  have heq : evalLine p e₁ xstar = evalLine p e₂ xstar := by
    have h1 := evalLine_sub_eq p e₁ xstar x₀
    have h2 := evalLine_sub_eq p e₂ xstar x₀
    have h3 := evalLine_sub_eq p e₁ (tAfter p x₀) x₀
    have h4 := evalLine_sub_eq p e₂ (tAfter p x₀) x₀
    have hslope : (slope p e₁ - slope p e₂) * (tAfter p x₀ - x₀) = a + b := by
      dsimp only [a, b]; linarith
    have hdiff : evalLine p e₁ xstar - evalLine p e₂ xstar =
        (slope p e₁ - slope p e₂) * (xstar - x₀) - a := by
      dsimp only [a]; linarith
    have hxs : xstar - x₀ = (a / (a + b)) * (tAfter p x₀ - x₀) := by
      dsimp only [xstar]; ring
    rw [hxs] at hdiff
    have hprod : (slope p e₁ - slope p e₂) * ((a / (a + b)) * (tAfter p x₀ - x₀)) = a := by
      calc (slope p e₁ - slope p e₂) * ((a / (a + b)) * (tAfter p x₀ - x₀))
          = (a / (a + b)) * ((slope p e₁ - slope p e₂) * (tAfter p x₀ - x₀)) := by ring
        _ = (a / (a + b)) * (a + b) := by rw [hslope]
        _ = a := div_mul_cancel₀ a hab.ne'
    linarith
  exact no_inter_in_interval hp hne hx1 hx2 heq

private abbrev SampleIdx (n : ℕ) (p : Fin n → Point) :=
  Fin (Fintype.card (Edge n) + 1) ⊕
  (Σ idx : InterIdx n, Fin ((incidentEdges p (ptOfIdx p idx)).card - 1))

private lemma card_sampleIdx {n : ℕ} (hn : 2 ≤ n) {p : Fin n → Point} (hp : SuperGeneral p) :
    Fintype.card (SampleIdx n p) = 1 + n.choose 2 + n * (n - 2) + 3 * n.choose 4 := by
  rw [Fintype.card_sum, Fintype.card_fin, card_edge, Fintype.card_sigma]
  have hsum : (∑ idx : InterIdx n, Fintype.card (Fin ((incidentEdges p (ptOfIdx p idx)).card - 1))) =
      n * (n - 2) + 3 * n.choose 4 := by
    simp only [Fintype.card_fin, Fintype.sum_sum_type]
    have hleft : (∑ i : Fin n, ((incidentEdges p (ptOfIdx p (Sum.inl i))).card - 1)) = n * (n - 2) := by
      have : ∀ i : Fin n, (incidentEdges p (ptOfIdx p (Sum.inl i))).card - 1 = n - 2 := fun i => by
        change (incidentEdges p (p i)).card - 1 = n - 2
        rw [card_incidentEdges_vertex hp i]
        omega
      simp [this]
    have hright : (∑ rs : Fin 3 × FourSet n,
        ((incidentEdges p (ptOfIdx p (Sum.inr rs))).card - 1)) = 3 * n.choose 4 := by
      have : ∀ rs : Fin 3 × FourSet n,
          (incidentEdges p (ptOfIdx p (Sum.inr rs))).card - 1 = 1 := fun ⟨r, s⟩ => by
        rw [card_incidentEdges_inter hp r s]
      simp [this, card_fourSet]
    rw [hleft, hright]
  rw [hsum]
  omega

private lemma evalLine_tInit_injective {n : ℕ} (hn : 2 ≤ n) {p : Fin n → Point} (hp : SuperGeneral p) :
    Function.Injective (fun e : Edge n => evalLine p e (tInit hn p)) := by
  intro e₁ e₂ heq
  by_contra hne
  obtain ⟨idx, hidx⟩ := exists_interIdx_of_evalLine_eq hp hne heq
  have hx : (ptOfIdx p idx).1 = tInit hn p := by rw [hidx]
  linarith [tInit_lt hn p idx]

private noncomputable def initYs {n : ℕ} (hn : 2 ≤ n) (p : Fin n → Point) : Finset ℝ :=
  Finset.univ.image (fun e : Edge n => evalLine p e (tInit hn p))

private lemma card_initYs {n : ℕ} (hn : 2 ≤ n) {p : Fin n → Point} (hp : SuperGeneral p) :
    (initYs hn p).card = Fintype.card (Edge n) := by
  rw [initYs, Finset.card_image_of_injective _ (evalLine_tInit_injective hn hp), Finset.card_univ]

private noncomputable def slopeSet {n : ℕ} (p : Fin n → Point) (v : Point) : Finset ℝ :=
  (incidentEdges p v).image (slope p)

private lemma card_slopeSet {n : ℕ} {p : Fin n → Point} (hp : SuperGeneral p) (v : Point) :
    (slopeSet p v).card = (incidentEdges p v).card :=
  Finset.card_image_of_injective _ (slope_injective hp)

private noncomputable def samplePt {n : ℕ} (hn : 2 ≤ n) {p : Fin n → Point} (hp : SuperGeneral p) :
    SampleIdx n p → Point
  | Sum.inl k =>
      let m := Fintype.card (Edge n)
      have hm : 0 < m := by
        change 0 < Fintype.card (Edge n)
        rw [card_edge]
        exact Nat.lt_of_lt_of_le (by decide : 0 < (2 : ℕ).choose 2) (Nat.choose_le_choose 2 hn)
      let yEmb : Fin m ↪o ℝ := (initYs hn p).orderEmbOfFin (card_initYs hn hp)
      let yVal : ℝ :=
        if h0 : k.1 = 0 then yEmb ⟨0, hm⟩ - 1
        else if hm' : k.1 = m then yEmb ⟨m - 1, by omega⟩ + 1
        else (yEmb ⟨k.1 - 1, by omega⟩ + yEmb ⟨k.1, by omega⟩) / 2
      (tInit hn p, yVal)
  | Sum.inr ⟨idx, j⟩ =>
      let v := ptOfIdx p idx
      let tv := tAfter p v.1
      let sEmb : Fin (incidentEdges p v).card ↪o ℝ :=
        (slopeSet p v).orderEmbOfFin (card_slopeSet hp v)
      have hj0 : j.1 < (incidentEdges p v).card := by dsimp only [v]; omega
      have hj1 : j.1 + 1 < (incidentEdges p v).card := by dsimp only [v]; omega
      let sMid := (sEmb ⟨j.1, hj0⟩ + sEmb ⟨j.1 + 1, hj1⟩) / 2
      (tv, v.2 + sMid * (tv - v.1))

private noncomputable def aboveSet {n : ℕ} (p : Fin n → Point) (q : Point) : Finset (Edge n) :=
  Finset.univ.filter (fun e => evalLine p e q.1 < q.2)

private lemma samplePt_inl_spec {n : ℕ} (hn : 2 ≤ n) {p : Fin n → Point} (hp : SuperGeneral p)
    (k : Fin (Fintype.card (Edge n) + 1)) :
    (∀ e : Edge n, evalLine p e (samplePt hn hp (Sum.inl k)).1 ≠ (samplePt hn hp (Sum.inl k)).2) ∧
    (aboveSet p (samplePt hn hp (Sum.inl k))).card = k.1 := by
  let m := Fintype.card (Edge n)
  have hm : 0 < m := by
    change 0 < Fintype.card (Edge n)
    rw [card_edge]
    exact Nat.lt_of_lt_of_le (by decide : 0 < (2 : ℕ).choose 2) (Nat.choose_le_choose 2 hn)
  have hk_lt : k.1 < m + 1 := k.isLt
  let yEmb : Fin m ↪o ℝ := (initYs hn p).orderEmbOfFin (card_initYs hn hp)
  let yVal := (samplePt hn hp (Sum.inl k)).2
  have hcomp : ∀ r : Fin m, (r.1 < k.1 → yEmb r < yVal) ∧ (k.1 ≤ r.1 → yVal < yEmb r) := by
    intro r
    dsimp only [yVal, samplePt]
    split_ifs with h0 hm'
    · refine ⟨fun h => by omega, fun _ => ?_⟩
      have hle : yEmb ⟨0, hm⟩ ≤ yEmb r := yEmb.monotone (Fin.mk_le_mk.mpr (Nat.zero_le r.1))
      linarith
    · refine ⟨fun _ => ?_, fun h => by omega⟩
      have hle : yEmb r ≤ yEmb ⟨m - 1, by omega⟩ :=
        yEmb.monotone (Fin.mk_le_mk.mpr (by omega))
      linarith
    · constructor
      · intro hr
        have h1 : yEmb r ≤ yEmb ⟨k.1 - 1, by omega⟩ :=
          yEmb.monotone (Fin.mk_le_mk.mpr (by omega))
        have h2 : yEmb ⟨k.1 - 1, by omega⟩ < yEmb ⟨k.1, by omega⟩ :=
          yEmb.strictMono (Fin.mk_lt_mk.mpr (by omega))
        linarith
      · intro hr
        have h1 : yEmb ⟨k.1, by omega⟩ ≤ yEmb r :=
          yEmb.monotone (Fin.mk_le_mk.mpr hr)
        have h2 : yEmb ⟨k.1 - 1, by omega⟩ < yEmb ⟨k.1, by omega⟩ :=
          yEmb.strictMono (Fin.mk_lt_mk.mpr (by omega))
        linarith
  have hx : (samplePt hn hp (Sum.inl k)).1 = tInit hn p := rfl
  constructor
  · intro e
    rw [hx]
    have hmem : evalLine p e (tInit hn p) ∈ initYs hn p :=
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    obtain ⟨r, hr⟩ := exists_orderEmbOfFin_eq (initYs hn p) (card_initYs hn hp) hmem
    rw [← hr]
    by_cases hlt : r.1 < k.1
    · exact ne_of_lt ((hcomp r).1 hlt)
    · exact ne_of_gt ((hcomp r).2 (not_lt.mp hlt))
  · have himg : ((aboveSet p (samplePt hn hp (Sum.inl k))).image
        (fun e => evalLine p e (tInit hn p))) =
        (Finset.univ.filter (fun r : Fin m => r.1 < k.1)).image yEmb := by
      ext y
      simp only [Finset.mem_image, aboveSet, Finset.mem_filter, Finset.mem_univ, true_and, hx]
      constructor
      · rintro ⟨e, he, rfl⟩
        have hmem : evalLine p e (tInit hn p) ∈ initYs hn p :=
          Finset.mem_image_of_mem _ (Finset.mem_univ _)
        obtain ⟨r, hr⟩ := exists_orderEmbOfFin_eq (initYs hn p) (card_initYs hn hp) hmem
        refine ⟨r, ?_, hr⟩
        by_contra hge
        have := (hcomp r).2 (not_lt.mp hge)
        rw [hr] at this
        linarith
      · rintro ⟨r, hr, rfl⟩
        have hmem : yEmb r ∈ initYs hn p := Finset.orderEmbOfFin_mem _ _ r
        obtain ⟨e, _, he⟩ := Finset.mem_image.mp hmem
        refine ⟨e, ?_, he⟩
        rw [he]
        exact (hcomp r).1 hr
    have hc1 := Finset.card_image_of_injective (aboveSet p (samplePt hn hp (Sum.inl k)))
      (evalLine_tInit_injective hn hp)
    rw [← hc1, himg, Finset.card_image_of_injective _ yEmb.injective]
    have hfilt : (Finset.univ.filter (fun r : Fin m => r.1 < k.1)).card = k.1 := by
      rw [← Fintype.card_coe]
      have e : ↥(Finset.univ.filter (fun r : Fin m => r.1 < k.1)) ≃ Fin k.1 :=
        { toFun := fun ⟨r, hr⟩ => ⟨r.1, (Finset.mem_filter.mp hr).2⟩
          invFun := fun ⟨x, hx⟩ => ⟨⟨x, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr e, Fintype.card_fin]
    exact hfilt

private lemma samplePt_inr_spec {n : ℕ} (hn : 2 ≤ n) {p : Fin n → Point} (hp : SuperGeneral p)
    (idx : InterIdx n) (j : Fin ((incidentEdges p (ptOfIdx p idx)).card - 1)) :
    (∀ e : Edge n, evalLine p e (samplePt hn hp (Sum.inr ⟨idx, j⟩)).1 ≠
      (samplePt hn hp (Sum.inr ⟨idx, j⟩)).2) ∧
    (∀ e : Edge n, e ∈ aboveSet p (samplePt hn hp (Sum.inr ⟨idx, j⟩)) ↔
      evalLine p e (ptOfIdx p idx).1 < (ptOfIdx p idx).2 ∨
      (evalLine p e (ptOfIdx p idx).1 = (ptOfIdx p idx).2 ∧
        slope p e ≤ ((slopeSet p (ptOfIdx p idx)).orderEmbOfFin (card_slopeSet hp _))
          ⟨j.1, by omega⟩)) := by
  let v := ptOfIdx p idx
  let q := samplePt hn hp (Sum.inr ⟨idx, j⟩)
  let sEmb := (slopeSet p v).orderEmbOfFin (card_slopeSet hp v)
  have hj_lt0 : j.1 < (incidentEdges p v).card := by dsimp only [v]; omega
  have hj_lt1 : j.1 + 1 < (incidentEdges p v).card := by dsimp only [v]; omega
  let tv := tAfter p v.1
  have htv : v.1 < tv := lt_tAfter p v.1
  have htv_pos : 0 < tv - v.1 := sub_pos.mpr htv
  let s0 := sEmb ⟨j.1, hj_lt0⟩
  let s1 := sEmb ⟨j.1 + 1, hj_lt1⟩
  have hs01 : s0 < s1 := sEmb.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have hs0_mem : s0 ∈ slopeSet p v := Finset.orderEmbOfFin_mem _ _ _
  have hs1_mem : s1 ∈ slopeSet p v := Finset.orderEmbOfFin_mem _ _ _
  obtain ⟨e0, he0_inc, he0_s⟩ := Finset.mem_image.mp hs0_mem
  obtain ⟨e1, he1_inc, he1_s⟩ := Finset.mem_image.mp hs1_mem
  have he0_on : evalLine p e0 v.1 = v.2 := (Finset.mem_filter.mp he0_inc).2
  have he1_on : evalLine p e1 v.1 = v.2 := (Finset.mem_filter.mp he1_inc).2
  have hq1 : q.1 = tv := rfl
  have hq2 : q.2 = v.2 + ((s0 + s1) / 2) * (tv - v.1) := rfl
  have he0_lt : evalLine p e0 tv < q.2 := by
    rw [evalLine_eq_of_on he0_on tv, he0_s, hq2]
    nlinarith
  have hq_lt_e1 : q.2 < evalLine p e1 tv := by
    rw [evalLine_eq_of_on he1_on tv, he1_s, hq2]
    nlinarith
  have hclass : ∀ e : Edge n,
      (evalLine p e v.1 < v.2 ∨ (evalLine p e v.1 = v.2 ∧ slope p e ≤ s0)) →
        evalLine p e tv < q.2 := by
    intro e h
    rcases h with hlt | ⟨hon, hle⟩
    · have hlt0 : evalLine p e v.1 < evalLine p e0 v.1 := by linarith
      exact (order_preserved_on_tAfter hp hlt0).trans he0_lt
    · rw [evalLine_eq_of_on hon tv, hq2]
      nlinarith
  have hclass_gt : ∀ e : Edge n,
      ¬(evalLine p e v.1 < v.2 ∨ (evalLine p e v.1 = v.2 ∧ slope p e ≤ s0)) →
        q.2 < evalLine p e tv := by
    intro e h
    push_neg at h
    rcases lt_or_eq_of_le h.1 with hgt | hon
    · have hlt1 : evalLine p e1 v.1 < evalLine p e v.1 := by linarith
      exact hq_lt_e1.trans (order_preserved_on_tAfter hp hlt1)
    · have hon' : evalLine p e v.1 = v.2 := hon.symm
      have hgt0 : s0 < slope p e := h.2 hon'
      have hmem : slope p e ∈ slopeSet p v :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hon'⟩)
      obtain ⟨r, hr⟩ := exists_orderEmbOfFin_eq (slopeSet p v) (card_slopeSet hp v) hmem
      have hrj : j.1 < r.1 := by
        by_contra hle
        have : sEmb r ≤ s0 := sEmb.monotone (Fin.mk_le_mk.mpr (not_lt.mp hle))
        linarith
      have hs1_le : s1 ≤ slope p e := by
        rw [← hr]
        exact sEmb.monotone (Fin.mk_le_mk.mpr (by omega))
      rw [evalLine_eq_of_on hon' tv, hq2]
      nlinarith
  constructor
  · intro e
    change evalLine p e tv ≠ q.2
    by_cases hc : evalLine p e v.1 < v.2 ∨ (evalLine p e v.1 = v.2 ∧ slope p e ≤ s0)
    · exact ne_of_lt (hclass e hc)
    · exact ne_of_gt (hclass_gt e hc)
  · intro e
    simp only [aboveSet, Finset.mem_filter, Finset.mem_univ, true_and]
    change evalLine p e tv < q.2 ↔ _
    constructor
    · intro hlt
      by_contra hc
      linarith [hclass_gt e hc]
    · exact hclass e

private lemma aboveSet_samplePt_injective {n : ℕ} (hn : 2 ≤ n) {p : Fin n → Point}
    (hp : SuperGeneral p) :
    Function.Injective (fun u : SampleIdx n p => aboveSet p (samplePt hn hp u)) := by
  -- Key separation lemma: any point at x < v.1 cannot match (idx, j)
  have hsep_x : ∀ (q : Point) (idx : InterIdx n)
      (j : Fin ((incidentEdges p (ptOfIdx p idx)).card - 1)),
      q.1 < (ptOfIdx p idx).1 →
      aboveSet p q ≠ aboveSet p (samplePt hn hp (Sum.inr ⟨idx, j⟩)) := by
    intro q idx j hqx heq
    let v := ptOfIdx p idx
    let sEmb := (slopeSet p v).orderEmbOfFin (card_slopeSet hp v)
    have hj_lt0 : j.1 < (incidentEdges p v).card := by dsimp only [v]; omega
    have hj_lt1 : j.1 + 1 < (incidentEdges p v).card := by dsimp only [v]; omega
    obtain ⟨e0, he0_inc, he0_s⟩ :=
      Finset.mem_image.mp (Finset.orderEmbOfFin_mem (slopeSet p v) (card_slopeSet hp v) ⟨j.1, hj_lt0⟩)
    obtain ⟨e1, he1_inc, he1_s⟩ :=
      Finset.mem_image.mp (Finset.orderEmbOfFin_mem (slopeSet p v) (card_slopeSet hp v) ⟨j.1 + 1, hj_lt1⟩)
    have he0_on : evalLine p e0 v.1 = v.2 := (Finset.mem_filter.mp he0_inc).2
    have he1_on : evalLine p e1 v.1 = v.2 := (Finset.mem_filter.mp he1_inc).2
    have hs01 : slope p e0 < slope p e1 := by
      rw [he0_s, he1_s]; exact sEmb.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hspec := (samplePt_inr_spec hn hp idx j).2
    have he0_in : e0 ∈ aboveSet p (samplePt hn hp (Sum.inr ⟨idx, j⟩)) :=
      (hspec e0).mpr (Or.inr ⟨he0_on, le_of_eq he0_s⟩)
    have he1_out : e1 ∉ aboveSet p (samplePt hn hp (Sum.inr ⟨idx, j⟩)) := by
      rw [hspec e1]
      rintro (hlt | ⟨_, hle⟩)
      · linarith
      · linarith
    rw [← heq] at he0_in he1_out
    have hq_gt : evalLine p e0 q.1 < q.2 := (Finset.mem_filter.mp he0_in).2
    have hcmp : evalLine p e1 q.1 < evalLine p e0 q.1 := by
      rw [evalLine_eq_of_on he0_on q.1, evalLine_eq_of_on he1_on q.1]
      nlinarith
    exact he1_out (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcmp.trans hq_gt⟩)
  intro u₁ u₂ heq
  dsimp only at heq
  cases u₁ with
  | inl k₁ =>
    cases u₂ with
    | inl k₂ =>
      have hc1 := (samplePt_inl_spec hn hp k₁).2
      have hc2 := (samplePt_inl_spec hn hp k₂).2
      rw [heq] at hc1
      exact congrArg Sum.inl (Fin.ext (hc1.symm.trans hc2))
    | inr ij₂ =>
      rcases ij₂ with ⟨idx₂, j₂⟩
      exact absurd heq (hsep_x _ idx₂ j₂ (tInit_lt hn p idx₂))
  | inr ij₁ =>
    rcases ij₁ with ⟨idx₁, j₁⟩
    cases u₂ with
    | inl k₂ =>
      exact absurd heq.symm (hsep_x _ idx₁ j₁ (tInit_lt hn p idx₁))
    | inr ij₂ =>
      rcases ij₂ with ⟨idx₂, j₂⟩
      let v₁ := ptOfIdx p idx₁
      let v₂ := ptOfIdx p idx₂
      rcases lt_trichotomy v₁.1 v₂.1 with hxlt | hxeq | hxgt
      · have hv2x : v₂.1 ∈ xCoords p := Finset.mem_image_of_mem _ (Finset.mem_univ _)
        exact absurd heq (hsep_x _ idx₂ j₂ (tAfter_lt_of_gt p hv2x hxlt))
      · rcases lt_trichotomy v₁.2 v₂.2 with hylt | hyeq | hygt
        · exfalso
          have hj₂_lt : j₂.1 < (incidentEdges p v₂).card := by dsimp only [v₂]; omega
          obtain ⟨e0, he0_inc, he0_s⟩ :=
            Finset.mem_image.mp (Finset.orderEmbOfFin_mem (slopeSet p v₂) (card_slopeSet hp v₂) ⟨j₂.1, hj₂_lt⟩)
          have he0_on : evalLine p e0 v₂.1 = v₂.2 := (Finset.mem_filter.mp he0_inc).2
          have hin₂ : e0 ∈ aboveSet p (samplePt hn hp (Sum.inr ⟨idx₂, j₂⟩)) :=
            ((samplePt_inr_spec hn hp idx₂ j₂).2 e0).mpr (Or.inr ⟨he0_on, le_of_eq he0_s⟩)
          rw [← heq, (samplePt_inr_spec hn hp idx₁ j₁).2 e0] at hin₂
          rw [hxeq, he0_on] at hin₂
          rcases hin₂ with h | ⟨h, _⟩ <;> linarith
        · have hv : v₁ = v₂ := Prod.ext hxeq hyeq
          have hidx : idx₁ = idx₂ := ptOfIdx_injective hp hv
          subst hidx
          congr 1
          have hj : j₁ = j₂ := by
            by_contra hjne
            have hspec₁ := (samplePt_inr_spec hn hp idx₁ j₁).2
            have hspec₂ := (samplePt_inr_spec hn hp idx₁ j₂).2
            set sEmb := (slopeSet p (ptOfIdx p idx₁)).orderEmbOfFin (card_slopeSet hp _)
            rcases lt_or_gt_of_ne (fun h => hjne (Fin.ext h)) with hlt | hgt
            · obtain ⟨e, he_inc, he_s⟩ := Finset.mem_image.mp
                (Finset.orderEmbOfFin_mem (slopeSet p (ptOfIdx p idx₁)) (card_slopeSet hp _) ⟨j₂.1, by omega⟩)
              have hon : evalLine p e (ptOfIdx p idx₁).1 = (ptOfIdx p idx₁).2 :=
                (Finset.mem_filter.mp he_inc).2
              have hin₂ : e ∈ aboveSet p (samplePt hn hp (Sum.inr ⟨idx₁, j₂⟩)) :=
                (hspec₂ e).mpr (Or.inr ⟨hon, le_of_eq he_s⟩)
              rw [← heq, hspec₁ e] at hin₂
              have hlt_s : sEmb ⟨j₁.1, by omega⟩ < sEmb ⟨j₂.1, by omega⟩ :=
                sEmb.strictMono (Fin.mk_lt_mk.mpr hlt)
              rcases hin₂ with h | ⟨_, hle⟩ <;> linarith
            · obtain ⟨e, he_inc, he_s⟩ := Finset.mem_image.mp
                (Finset.orderEmbOfFin_mem (slopeSet p (ptOfIdx p idx₁)) (card_slopeSet hp _) ⟨j₁.1, by omega⟩)
              have hon : evalLine p e (ptOfIdx p idx₁).1 = (ptOfIdx p idx₁).2 :=
                (Finset.mem_filter.mp he_inc).2
              have hin₁ : e ∈ aboveSet p (samplePt hn hp (Sum.inr ⟨idx₁, j₁⟩)) :=
                (hspec₁ e).mpr (Or.inr ⟨hon, le_of_eq he_s⟩)
              rw [heq, hspec₂ e] at hin₁
              have hlt_s : sEmb ⟨j₂.1, by omega⟩ < sEmb ⟨j₁.1, by omega⟩ :=
                sEmb.strictMono (Fin.mk_lt_mk.mpr hgt)
              rcases hin₁ with h | ⟨_, hle⟩ <;> linarith
          subst hj; rfl
        · exfalso
          have hj₁_lt : j₁.1 < (incidentEdges p v₁).card := by dsimp only [v₁]; omega
          obtain ⟨e0, he0_inc, he0_s⟩ :=
            Finset.mem_image.mp (Finset.orderEmbOfFin_mem (slopeSet p v₁) (card_slopeSet hp v₁) ⟨j₁.1, hj₁_lt⟩)
          have he0_on : evalLine p e0 v₁.1 = v₁.2 := (Finset.mem_filter.mp he0_inc).2
          have hin₁ : e0 ∈ aboveSet p (samplePt hn hp (Sum.inr ⟨idx₁, j₁⟩)) :=
            ((samplePt_inr_spec hn hp idx₁ j₁).2 e0).mpr (Or.inr ⟨he0_on, le_of_eq he0_s⟩)
          rw [heq, (samplePt_inr_spec hn hp idx₂ j₂).2 e0] at hin₁
          rw [← hxeq, he0_on] at hin₁
          rcases hin₁ with h | ⟨h, _⟩ <;> linarith
      · have hv1x : v₁.1 ∈ xCoords p := Finset.mem_image_of_mem _ (Finset.mem_univ _)
        exact absurd heq.symm (hsep_x _ idx₁ j₁ (tAfter_lt_of_gt p hv1x hxgt))

/-! ### Section 5: Extending configurations and counting realized patterns -/

private def snocPt {n : ℕ} (p : Fin n → Point) (q : Point) (i : Fin (n + 1)) : Point :=
  if h : i.1 < n then p ⟨i.1, h⟩ else q

private lemma snocPt_castSucc {n : ℕ} (p : Fin n → Point) (q : Point) (i : Fin n) :
    snocPt p q i.castSucc = p i := by
  simp [snocPt, i.isLt]

private lemma snocPt_last {n : ℕ} (p : Fin n → Point) (q : Point) :
    snocPt p q (Fin.last n) = q := by
  simp [snocPt]

private lemma generalPosition_snocPt {n : ℕ} {p : Fin n → Point} (hp : SuperGeneral p)
    {q : Point} (hq : ∀ e : Edge n, evalLine p e q.1 ≠ q.2) :
    GeneralPosition (snocPt p q) := by
  rintro ⟨⟨i, j, k⟩, hij, hjk⟩
  change i < j at hij
  change j < k at hjk
  have hi : i.1 < n := by omega
  have hj : j.1 < n := by omega
  change areaDet (snocPt p q i) (snocPt p q j) (snocPt p q k) ≠ 0
  by_cases hk : k.1 < n
  · simp only [snocPt, hi, hj, hk, dite_true]
    exact hp.gp ⟨⟨⟨i.1, hi⟩, ⟨j.1, hj⟩, ⟨k.1, hk⟩⟩, hij, hjk⟩
  · simp only [snocPt, hi, hj, hk, dite_true, dite_false]
    let e : Edge n := ⟨(⟨i.1, hi⟩, ⟨j.1, hj⟩), hij⟩
    intro h0
    exact hq e ((evalLine_eq_iff_areaDet hp e q).mpr h0)

private lemma orientationPattern_snocPt_restrict {n : ℕ} (p : Fin n → Point) (q : Point)
    (t : IncreasingTriple n) :
    orientationPattern (snocPt p q)
      ⟨⟨t.1.1.castSucc, t.1.2.1.castSucc, t.1.2.2.castSucc⟩, t.2.1, t.2.2⟩ =
    orientationPattern p t := by
  simp only [orientationPattern, snocPt_castSucc]

private lemma orientationPattern_snocPt_ne {n : ℕ} {p : Fin n → Point} (hp : SuperGeneral p)
    {q₁ q₂ : Point}
    (hq₁ : ∀ e : Edge n, evalLine p e q₁.1 ≠ q₁.2)
    (hq₂ : ∀ e : Edge n, evalLine p e q₂.1 ≠ q₂.2)
    (hne : aboveSet p q₁ ≠ aboveSet p q₂) :
    orientationPattern (snocPt p q₁) ≠ orientationPattern (snocPt p q₂) := by
  intro heq
  apply hne
  ext e
  simp only [aboveSet, Finset.mem_filter, Finset.mem_univ, true_and]
  let t : IncreasingTriple (n + 1) :=
    ⟨⟨e.1.1.castSucc, e.1.2.castSucc, Fin.last n⟩, e.2, e.1.2.isLt⟩
  have ht := congrFun heq t
  simp only [orientationPattern, t, snocPt_castSucc, snocPt_last,
    areaDet_eq_evalLine hp e] at ht
  have hx : (p e.1.2).1 - (p e.1.1).1 ≠ 0 :=
    sub_ne_zero.mpr (hp.distinct_x _ _ e.2.ne')
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have h1 : (0 < ((p e.1.2).1 - (p e.1.1).1) * (q₁.2 - evalLine p e q₁.1)) ↔
        q₁.2 < evalLine p e q₁.1 :=
      ⟨fun h => by nlinarith, fun h => by nlinarith⟩
    have h2 : (0 < ((p e.1.2).1 - (p e.1.1).1) * (q₂.2 - evalLine p e q₂.1)) ↔
        q₂.2 < evalLine p e q₂.1 :=
      ⟨fun h => by nlinarith, fun h => by nlinarith⟩
    have hiff : (q₁.2 < evalLine p e q₁.1) ↔ (q₂.2 < evalLine p e q₂.1) := by
      simpa only [h1, h2, decide_eq_decide] using ht
    have h1' : (evalLine p e q₁.1 < q₁.2) ↔ ¬(q₁.2 < evalLine p e q₁.1) :=
      ⟨not_lt_of_gt, fun h => lt_of_le_of_ne (le_of_not_gt h) (hq₁ e)⟩
    have h2' : (evalLine p e q₂.1 < q₂.2) ↔ ¬(q₂.2 < evalLine p e q₂.1) :=
      ⟨not_lt_of_gt, fun h => lt_of_le_of_ne (le_of_not_gt h) (hq₂ e)⟩
    rw [h1', h2', hiff]
  · have h1 : (0 < ((p e.1.2).1 - (p e.1.1).1) * (q₁.2 - evalLine p e q₁.1)) ↔
        evalLine p e q₁.1 < q₁.2 := by
      rw [mul_pos_iff_of_pos_left hpos, sub_pos]
    have h2 : (0 < ((p e.1.2).1 - (p e.1.1).1) * (q₂.2 - evalLine p e q₂.1)) ↔
        evalLine p e q₂.1 < q₂.2 := by
      rw [mul_pos_iff_of_pos_left hpos, sub_pos]
    simpa only [h1, h2, decide_eq_decide] using ht

private lemma samplePt_off_lines {n : ℕ} (hn : 2 ≤ n) {p : Fin n → Point} (hp : SuperGeneral p)
    (u : SampleIdx n p) (e : Edge n) :
    evalLine p e (samplePt hn hp u).1 ≠ (samplePt hn hp u).2 := by
  cases u with
  | inl k => exact (samplePt_inl_spec hn hp k).1 e
  | inr ij => exact (samplePt_inr_spec hn hp ij.1 ij.2).1 e

theorem h3_proof : OMA.R_mo_275675_R1.H3 := by
  intro n hn
  let Realized (k : ℕ) := {s : OrientationPattern k // (realization s).Nonempty}
  -- For each realized n-pattern, choose a super-general realization
  let chosenP : Realized n → (Fin n → Point) :=
    fun s => (exists_superGeneral s.2).choose
  have hP_real : ∀ s : Realized n, chosenP s ∈ realization s.1 :=
    fun s => (exists_superGeneral s.2).choose_spec.1
  have hP_sg : ∀ s : Realized n, SuperGeneral (chosenP s) :=
    fun s => (exists_superGeneral s.2).choose_spec.2
  -- Define the injective map from (Σ s, SampleIdx n (chosenP s)) to Realized (n + 1)
  let extMap : (Σ s : Realized n, SampleIdx n (chosenP s)) → Realized (n + 1) :=
    fun ⟨s, u⟩ =>
      let q := samplePt hn (hP_sg s) u
      let p' := snocPt (chosenP s) q
      ⟨orientationPattern p', p',
        generalPosition_snocPt (hP_sg s) (samplePt_off_lines hn (hP_sg s) u), rfl⟩
  have hinj : Function.Injective extMap := by
    rintro ⟨s₁, u₁⟩ ⟨s₂, u₂⟩ heq
    have hpat : orientationPattern (snocPt (chosenP s₁) (samplePt hn (hP_sg s₁) u₁)) =
        orientationPattern (snocPt (chosenP s₂) (samplePt hn (hP_sg s₂) u₂)) :=
      congrArg Subtype.val heq
    have hs : s₁ = s₂ := by
      ext t
      have ht := congrFun hpat ⟨⟨t.1.1.castSucc, t.1.2.1.castSucc, t.1.2.2.castSucc⟩, t.2.1, t.2.2⟩
      rw [orientationPattern_snocPt_restrict, orientationPattern_snocPt_restrict,
        (hP_real s₁).2, (hP_real s₂).2] at ht
      exact ht
    subst hs
    congr 1
    by_contra hne
    have habove_ne : aboveSet (chosenP s₁) (samplePt hn (hP_sg s₁) u₁) ≠
        aboveSet (chosenP s₁) (samplePt hn (hP_sg s₁) u₂) :=
      fun h => hne (aboveSet_samplePt_injective hn (hP_sg s₁) h)
    exact orientationPattern_snocPt_ne (hP_sg s₁)
      (samplePt_off_lines hn (hP_sg s₁) u₁)
      (samplePt_off_lines hn (hP_sg s₁) u₂)
      habove_ne hpat
  rw [labeledTypeCount, labeledTypeCount, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hle := Fintype.card_le_of_injective extMap hinj
  rw [Fintype.card_sigma] at hle
  have hsum : (∑ s : Realized n, Fintype.card (SampleIdx n (chosenP s))) =
      (1 + n.choose 2 + n * (n - 2) + 3 * n.choose 4) * Fintype.card (Realized n) := by
    simp_rw [card_sampleIdx hn (hP_sg _)]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  rw [hsum] at hle
  exact hle

end OMA.P_mo_275675_R1_H3

theorem OMA.solution : OMA.R_mo_275675_R1.H3 :=
  OMA.P_mo_275675_R1_H3.h3_proof
