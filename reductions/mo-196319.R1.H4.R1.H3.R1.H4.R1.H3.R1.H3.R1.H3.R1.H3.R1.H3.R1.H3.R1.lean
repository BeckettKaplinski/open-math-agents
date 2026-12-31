import OMAReductions.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of mo-196319.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3 (elimination of
K_3 * Q_8 and K_2 * Q_9 joins inside no-join unit-diameter spherical sets in Space 6):
- For K_3 * Q_8: proves isometric embedding onto S^2(r_Q), degree bounds 3 <= deg <= 5,
  no K_4, no K_{2,3}, no Graph1, complete elementary Brooks elimination of 3-regular Q_8,
  and complete pure linear-algebra Cone-Polarity elimination of K_3 * Q8_7 (quartic
  c^4 + 4*c^3 + 4*c^2 - 3*c - 5 = 0, exact 2-case nonnegative quadratic decomposition),
  reducing K_3 * Q_8 purely to the finite 8-vertex graph classification H1.
- For K_2 * Q_9: proves isometric embedding onto S^3(r_Q) and eliminates K_{3,3},
  K_1 * K_{2,3}, and K_1 * Graph1, reducing K_2 * Q_9 to H2 (K_2 * M(K_4)),
  H3 (K_2 * Q9_187), and H4 (the 41 remaining unrealizable 5-critical 9-vertex graphs).
-/

namespace OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

open Metric Finset OMA.S_mo_196319
open scoped RealInnerProductSpace Classical

private def SubColorable {d : ℕ} (F : Finset (Space d)) (k : ℕ) : Prop :=
  ∃ c : F → Fin k, ∀ x y : F, dist x.1 y.1 = 1 → c x ≠ c y

private def IsCrit {d : ℕ} (F : Finset (Space d)) (k : ℕ) : Prop :=
  1 ≤ k ∧ ¬ SubColorable F (k - 1) ∧ ∀ F' ⊂ F, SubColorable F' (k - 1)

private lemma subColorable_iff_ext {d : ℕ} {F : Finset (Space d)} {k : ℕ} (hk : 1 ≤ k) :
    SubColorable F k ↔ ∃ c : Space d → Fin k, ∀ x ∈ F, ∀ y ∈ F, dist x y = 1 → c x ≠ c y := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun x => if hx : x ∈ F then c ⟨x, hx⟩ else ⟨0, by omega⟩, ?_⟩
    intro x hx y hy hd
    simp only [dif_pos hx, dif_pos hy]
    exact hc ⟨x, hx⟩ ⟨y, hy⟩ hd
  · rintro ⟨c, hc⟩
    exact ⟨fun x => c x.1, fun x y hd => hc x.1 x.2 y.1 y.2 hd⟩

private lemma subColorable_le {d : ℕ} {F : Finset (Space d)} {m n : ℕ}
    (hmn : m ≤ n) (h : SubColorable F m) : SubColorable F n := by
  rcases h with ⟨c, hc⟩
  refine ⟨fun x => ⟨(c x).1, lt_of_lt_of_le (c x).2 hmn⟩, ?_⟩
  intro x y hd heq
  exact hc x y hd (Fin.ext (Fin.mk.inj heq))

private lemma subColorable_of_card_le {d : ℕ} {F : Finset (Space d)} {k : ℕ}
    (hk : F.card ≤ k) : SubColorable F k := by
  let e : F ≃ Fin F.card := F.equivFin
  refine ⟨fun x => ⟨(e x).1, lt_of_lt_of_le (e x).2 hk⟩, ?_⟩
  intro x y hd heq
  have hne : x ≠ y := by
    intro h; rw [h] at hd; simp at hd
  exact hne (e.injective (Fin.ext (Fin.mk.inj heq)))

private lemma subColorable_join {d : ℕ} {A B F : Finset (Space d)} {kA kB : ℕ}
    (hU : A ∪ B = F) (hA : SubColorable A kA) (hB : SubColorable B kB) :
    SubColorable F (kA + kB) := by
  rcases hA with ⟨cA, hcA⟩
  rcases hB with ⟨cB, hcB⟩
  refine ⟨fun x => if hx : x.1 ∈ A then Fin.castAdd kB (cA ⟨x.1, hx⟩)
    else Fin.natAdd kA (cB ⟨x.1, (Finset.mem_union.mp (hU.symm ▸ x.2)).resolve_left hx⟩), ?_⟩
  intro x y hd
  by_cases hx : x.1 ∈ A <;> by_cases hy : y.1 ∈ A
  · simp only [dif_pos hx, dif_pos hy]
    intro heq
    exact hcA ⟨x.1, hx⟩ ⟨y.1, hy⟩ hd (Fin.ext (by simpa [Fin.ext_iff] using heq))
  · simp only [dif_pos hx, dif_neg hy]
    intro heq
    have h1 := congrArg Fin.val heq
    simp only [Fin.val_castAdd, Fin.val_natAdd] at h1
    omega
  · simp only [dif_neg hx, dif_pos hy]
    intro heq
    have h1 := congrArg Fin.val heq
    simp only [Fin.val_castAdd, Fin.val_natAdd] at h1
    omega
  · simp only [dif_neg hx, dif_neg hy]
    intro heq
    have h1 := congrArg Fin.val heq
    simp only [Fin.val_natAdd] at h1
    exact hcB ⟨x.1, (Finset.mem_union.mp (hU.symm ▸ x.2)).resolve_left hx⟩
      ⟨y.1, (Finset.mem_union.mp (hU.symm ▸ y.2)).resolve_left hy⟩ hd (Fin.ext (by omega))

private lemma subColorable_of_image_card {d : ℕ} {F : Finset (Space d)} {k : ℕ}
    (c : F → Fin k) (hc : ∀ x y : F, dist x.1 y.1 = 1 → c x ≠ c y) :
    SubColorable F (Finset.univ.image c).card := by
  let S : Finset (Fin k) := Finset.univ.image c
  let e : S ≃ Fin S.card := S.equivFin
  refine ⟨fun x => e ⟨c x, Finset.mem_image_of_mem c (Finset.mem_univ x)⟩, ?_⟩
  intro x y hd heq
  exact hc x y hd (congrArg Subtype.val (e.injective heq))

private lemma subColorable_of_isom_image {d1 d2 : ℕ} {F : Finset (Space d1)} {k : ℕ}
    (φ : Space d1 → Space d2)
    (hdist : ∀ x ∈ F, ∀ y ∈ F, dist (φ x) (φ y) = dist x y)
    (hcol : SubColorable (F.image φ) k) :
    SubColorable F k := by
  rcases hcol with ⟨c, hc⟩
  refine ⟨fun x => c ⟨φ x.1, Finset.mem_image_of_mem φ x.2⟩, ?_⟩
  intro x y hd
  exact hc ⟨φ x.1, Finset.mem_image_of_mem φ x.2⟩ ⟨φ y.1, Finset.mem_image_of_mem φ y.2⟩
    (by rw [hdist x.1 x.2 y.1 y.2]; exact hd)


private lemma crit_deg_ge {d : ℕ} {F : Finset (Space d)} {k : ℕ}
    (hk : 2 ≤ k) (hF : IsCrit F k) :
    ∀ x ∈ F, k - 1 ≤ (F.filter (fun y => dist x y = 1)).card := by
  intro x hx
  by_contra hlt
  obtain ⟨c', hc'⟩ := hF.2.2 (F.erase x) (Finset.erase_ssubset hx)
  let Nx : Finset (Space d) := F.filter (fun y => dist x y = 1)
  have hNx_sub : Nx ⊆ F.erase x := by
    intro y hy
    have hy1 := Finset.mem_filter.mp hy
    refine Finset.mem_erase.mpr ⟨?_, hy1.1⟩
    intro heq; rw [heq] at hy1; simp at hy1
  let used : Finset (Fin (k - 1)) := Nx.attach.image (fun y => c' ⟨y.1, hNx_sub y.2⟩)
  have hused_lt : used.card < (Finset.univ : Finset (Fin (k - 1))).card := by
    calc
      used.card ≤ Nx.attach.card := Finset.card_image_le
      _ = Nx.card := Finset.card_attach
      _ < k - 1 := by dsimp only [Nx]; omega
      _ = (Finset.univ : Finset (Fin (k - 1))).card := by simp
  obtain ⟨col, -, hcol⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
  apply hF.2.1
  refine ⟨fun u => if hu : u.1 = x then col else c' ⟨u.1, Finset.mem_erase.mpr ⟨hu, u.2⟩⟩, ?_⟩
  intro u v hd
  by_cases hux : u.1 = x <;> by_cases hvx : v.1 = x
  · rw [hux, hvx] at hd; simp at hd
  · simp only [dif_pos hux, dif_neg hvx]
    intro heq
    apply hcol
    rw [heq]
    exact Finset.mem_image_of_mem _ (Finset.mem_attach Nx ⟨v.1, Finset.mem_filter.mpr ⟨v.2, by rwa [← hux]⟩⟩)
  · simp only [dif_neg hux, dif_pos hvx]
    intro heq
    apply hcol
    rw [← heq]
    exact Finset.mem_image_of_mem _
      (Finset.mem_attach Nx ⟨u.1, Finset.mem_filter.mpr ⟨u.2, by rw [dist_comm, ← hvx]; exact hd⟩⟩)
  · simp only [dif_neg hux, dif_neg hvx]
    exact hc' ⟨u.1, Finset.mem_erase.mpr ⟨hux, u.2⟩⟩ ⟨v.1, Finset.mem_erase.mpr ⟨hvx, v.2⟩⟩ hd

private lemma crit_card_ge {d : ℕ} {F : Finset (Space d)} {k : ℕ} (hF : IsCrit F k) :
    k ≤ F.card := by
  by_contra hlt
  exact hF.2.1 (subColorable_of_card_le (by omega))

private lemma subColorable_of_r2_lt_quarter {d : ℕ} {r2 : ℝ} {X : Finset (Space d)}
    (hr2 : r2 < (1 : ℝ) / 4) (hnorm : ∀ x ∈ X, ‖x‖ ^ 2 = r2) :
    SubColorable X 1 := by
  refine ⟨fun _ => ⟨0, by omega⟩, ?_⟩
  intro x y hd
  exfalso
  have h1 : ‖x.1 - y.1‖ ^ 2 = 1 := by rw [← dist_eq_norm, hd]; norm_num
  have h2 := norm_sub_sq_real x.1 y.1
  have h3 := norm_add_sq_real x.1 y.1
  have hnn : 0 ≤ ‖x.1 + y.1‖ ^ 2 := sq_nonneg _
  have hnx := hnorm x.1 x.2
  have hny := hnorm y.1 y.2
  linarith

private lemma space1_norm_sq (x : Space 1) : ‖x‖ ^ 2 = (x 0) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp

private lemma space2_norm_sq (x : Space 2) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]

private lemma space2_inner (x y : Space 2) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply]; simp [Fin.sum_univ_two, mul_comm]

private lemma sphere1_card_le_two {r2 : ℝ} {X : Finset (Space 1)}
    (hnorm : ∀ x ∈ X, ‖x‖ ^ 2 = r2) : X.card ≤ 2 := by
  by_cases hne : X.Nonempty
  · obtain ⟨x0, hx0⟩ := hne
    have hsub : X ⊆ ({x0, -x0} : Finset (Space 1)) := by
      intro y hy
      have hsq : (y 0) ^ 2 = (x0 0) ^ 2 := by
        rw [← space1_norm_sq y, ← space1_norm_sq x0, hnorm y hy, hnorm x0 hx0]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h2
      · have heq : y = x0 := by ext i; fin_cases i; exact h1
        rw [heq]; simp
      · have heq : y = -x0 := by ext i; fin_cases i; simpa using h2
        rw [heq]; simp
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp


private lemma euclid_symm_apply {n : ℕ} (f : Fin n → ℝ) (i : Fin n) :
    ((EuclideanSpace.equiv (Fin n) ℝ).symm f) i = f i := rfl

private noncomputable def embed9 {d : ℕ} (x : Space d) : Space 9 :=
  (EuclideanSpace.equiv (Fin 9) ℝ).symm (fun i => if h : i.1 < d then x ⟨i.1, h⟩ else 0)

private lemma embed9_dist {d : ℕ} (hd : d ≤ 9) (x y : Space d) :
    dist (embed9 x) (embed9 y) = dist x y := by
  have hsq : ‖embed9 x - embed9 y‖ ^ 2 = ‖x - y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hL :
        (∑ i : Fin 9, ‖(embed9 x - embed9 y) i‖ ^ 2) =
        ∑ i : Fin 9, if h : i.1 < d then ‖(x - y) ⟨i.1, h⟩‖ ^ 2 else 0 := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [PiLp.sub_apply, embed9, euclid_symm_apply]
      split_ifs with h
      · rfl
      · simp
    rw [hL]
    have hsub : (∑ i : Fin 9, if h : i.1 < d then ‖(x - y) ⟨i.1, h⟩‖ ^ 2 else 0) =
        ∑ i ∈ (Finset.univ : Finset (Fin 9)).filter (fun i => i.1 < d),
          if h : i.1 < d then ‖(x - y) ⟨i.1, h⟩‖ ^ 2 else 0 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) (fun i _ hiNot => ?_)
      have hlt : ¬ i.1 < d := fun h => hiNot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [hlt]
    rw [hsub]
    refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i1 _ i2 _ heq; exact Fin.ext (Fin.mk.inj heq)
    · intro j _
      exact ⟨⟨j.1, lt_of_lt_of_le j.2 hd⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
    · intro i hi; simp only [dif_pos (Finset.mem_filter.mp hi).2]
  rw [dist_eq_norm, dist_eq_norm]
  nlinarith [norm_nonneg (embed9 x - embed9 y), norm_nonneg (x - y)]

private lemma spherical_orthogonal_join_geometry {d : ℕ} {r2 : ℝ} (A B : Finset (Space d))
    (hr2 : r2 < (1 : ℝ) / 2)
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty)
    (hnormA : ∀ a ∈ A, ‖a‖ ^ 2 = r2)
    (hnormB : ∀ b ∈ B, ‖b‖ ^ 2 = r2)
    (hjoin : ∀ a ∈ A, ∀ b ∈ B, dist a b = 1) :
    ∃ (dA dB : ℕ) (rA2 rB2 : ℝ) (φA : Space d → Space dA) (φB : Space d → Space dB),
      0 ≤ rA2 ∧ rA2 ≤ r2 ∧ 0 ≤ rB2 ∧ rB2 ≤ r2 ∧
      dA + dB + 1 ≤ d ∧
      (∀ a ∈ A, ‖φA a‖ ^ 2 = rA2) ∧
      (∀ a1 ∈ A, ∀ a2 ∈ A, dist (φA a1) (φA a2) = dist a1 a2) ∧
      (∀ b ∈ B, ‖φB b‖ ^ 2 = rB2) ∧
      (∀ b1 ∈ B, ∀ b2 ∈ B, dist (φB b1) (φB b2) = dist b1 b2) := by
  let VA : Submodule ℝ (Space d) :=
    Submodule.span ℝ {v : Space d | ∃ a1 ∈ A, ∃ a2 ∈ A, v = a1 - a2}
  let VB : Submodule ℝ (Space d) :=
    Submodule.span ℝ {v : Space d | ∃ b1 ∈ B, ∃ b2 ∈ B, v = b1 - b2}
  have hinner_ab : ∀ a ∈ A, ∀ b ∈ B, ⟪a, b⟫ = r2 - (1 : ℝ) / 2 := by
    intro a ha b hb
    have h1 : ‖a - b‖ ^ 2 = 1 := by rw [← dist_eq_norm, hjoin a ha b hb]; norm_num
    have h2 := norm_sub_sq_real a b
    rw [hnormA a ha, hnormB b hb] at h2
    linarith
  have hgen_orth_b : ∀ a1 ∈ A, ∀ a2 ∈ A, ∀ b ∈ B, ⟪a1 - a2, b⟫ = 0 := by
    intro a1 ha1 a2 ha2 b hb
    rw [inner_sub_left, hinner_ab a1 ha1 b hb, hinner_ab a2 ha2 b hb, sub_self]
  have hgen_orth_a : ∀ a ∈ A, ∀ b1 ∈ B, ∀ b2 ∈ B, ⟪a, b1 - b2⟫ = 0 := by
    intro a ha b1 hb1 b2 hb2
    rw [inner_sub_right, hinner_ab a ha b1 hb1, hinner_ab a ha b2 hb2, sub_self]
  have hVA_orth_b : ∀ u ∈ VA, ∀ b ∈ B, ⟪u, b⟫ = 0 := by
    intro u hu b hb
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro x ⟨a1, ha1, a2, ha2, rfl⟩; exact hgen_orth_b a1 ha1 a2 ha2 b hb
    · simp
    · intro x1 x2 _ _ h1 h2; rw [inner_add_left, h1, h2, add_zero]
    · intro r x _ h1; rw [real_inner_smul_left, h1, mul_zero]
  have hVB_orth_a : ∀ a ∈ A, ∀ v ∈ VB, ⟪a, v⟫ = 0 := by
    intro a ha v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro y ⟨b1, hb1, b2, hb2, rfl⟩; exact hgen_orth_a a ha b1 hb1 b2 hb2
    · simp
    · intro y1 y2 _ _ h1 h2; rw [inner_add_right, h1, h2, add_zero]
    · intro r y _ h1; rw [real_inner_smul_right, h1, mul_zero]
  have hVA_VB_orth : ∀ u ∈ VA, ∀ v ∈ VB, ⟪u, v⟫ = 0 := by
    intro u hu v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro y ⟨b1, hb1, b2, hb2, rfl⟩
      rw [inner_sub_right, hVA_orth_b u hu b1 hb1, hVA_orth_b u hu b2 hb2, sub_self]
    · simp
    · intro y1 y2 _ _ h1 h2; rw [inner_add_right, h1, h2, add_zero]
    · intro r y _ h1; rw [real_inner_smul_right, h1, mul_zero]
  obtain ⟨a0, ha0⟩ := hA_ne
  obtain ⟨b0, hb0⟩ := hB_ne
  let qA : VA := VA.orthogonalProjectionOnto a0
  let cA : Space d := a0 - (qA : Space d)
  let qB : VB := VB.orthogonalProjectionOnto b0
  let cB : Space d := b0 - (qB : Space d)
  have hcA_orth_VA : cA ∈ VAᗮ := VA.sub_starProjection_mem_orthogonal a0
  have hcB_orth_VB : cB ∈ VBᗮ := VB.sub_starProjection_mem_orthogonal b0
  have hcB_orth_VA : cB ∈ VAᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [inner_sub_right, hVA_orth_b u hu b0 hb0, hVA_VB_orth u hu (qB : Space d) qB.2, sub_self]
  have hcA_orth_VB : cA ∈ VBᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    rw [real_inner_comm, inner_sub_left, hVB_orth_a a0 ha0 v hv,
      hVA_VB_orth (qA : Space d) qA.2 v hv, sub_self]
  have hw_orth_VA : cA - cB ∈ VAᗮ := VAᗮ.sub_mem hcA_orth_VA hcB_orth_VA
  have hw_orth_VB : cA - cB ∈ VBᗮ := VBᗮ.sub_mem hcA_orth_VB hcB_orth_VB
  have ha_sub_VA : ∀ a ∈ A, a - cA ∈ VA := by
    intro a ha
    have hsub : a - cA = (a - a0) + (qA : Space d) := by simp only [cA]; abel
    rw [hsub]
    exact VA.add_mem (Submodule.subset_span ⟨a, ha, a0, ha0, rfl⟩) qA.2
  have hb_sub_VB : ∀ b ∈ B, b - cB ∈ VB := by
    intro b hb
    have hsub : b - cB = (b - b0) + (qB : Space d) := by simp only [cB]; abel
    rw [hsub]
    exact VB.add_mem (Submodule.subset_span ⟨b, hb, b0, hb0, rfl⟩) qB.2
  let rA2 : ℝ := r2 - ‖cA‖ ^ 2
  let rB2 : ℝ := r2 - ‖cB‖ ^ 2
  have hrA_eq : ∀ a ∈ A, ‖a - cA‖ ^ 2 = rA2 := by
    intro a ha
    have h0 : ⟪a - cA, cA⟫ = 0 := (Submodule.mem_orthogonal VA _).mp hcA_orth_VA (a - cA) (ha_sub_VA a ha)
    have hn : ‖a‖ ^ 2 = ‖a - cA‖ ^ 2 + ‖cA‖ ^ 2 := by
      conv_lhs => rw [show a = (a - cA) + cA by abel]
      rw [norm_add_sq_real, h0]; ring
    rw [hnormA a ha] at hn; simp only [rA2]; linarith
  have hrB_eq : ∀ b ∈ B, ‖b - cB‖ ^ 2 = rB2 := by
    intro b hb
    have h0 : ⟪b - cB, cB⟫ = 0 := (Submodule.mem_orthogonal VB _).mp hcB_orth_VB (b - cB) (hb_sub_VB b hb)
    have hn : ‖b‖ ^ 2 = ‖b - cB‖ ^ 2 + ‖cB‖ ^ 2 := by
      conv_lhs => rw [show b = (b - cB) + cB by abel]
      rw [norm_add_sq_real, h0]; ring
    rw [hnormB b hb] at hn; simp only [rB2]; linarith
  have hrA_nonneg : 0 ≤ rA2 := by rw [← hrA_eq a0 ha0]; exact sq_nonneg _
  have hrB_nonneg : 0 ≤ rB2 := by rw [← hrB_eq b0 hb0]; exact sq_nonneg _
  have hrA_le : rA2 ≤ r2 := by simp only [rA2]; nlinarith [sq_nonneg ‖cA‖]
  have hrB_le : rB2 ≤ r2 := by simp only [rB2]; nlinarith [sq_nonneg ‖cB‖]
  have hpyth : rA2 + rB2 + ‖cA - cB‖ ^ 2 = 1 := by
    have hu : a0 - cA ∈ VA := ha_sub_VA a0 ha0
    have hv : b0 - cB ∈ VB := hb_sub_VB b0 hb0
    have h1 : ⟪a0 - cA, cA - cB⟫ = 0 := (Submodule.mem_orthogonal VA _).mp hw_orth_VA (a0 - cA) hu
    have h2 : ⟪b0 - cB, cA - cB⟫ = 0 := (Submodule.mem_orthogonal VB _).mp hw_orth_VB (b0 - cB) hv
    have h2' : ⟪cA - cB, b0 - cB⟫ = 0 := by rw [real_inner_comm]; exact h2
    have h3 : ⟪a0 - cA, b0 - cB⟫ = 0 := hVA_VB_orth (a0 - cA) hu (b0 - cB) hv
    have hdecomp : a0 - b0 = ((a0 - cA) + (cA - cB)) - (b0 - cB) := by abel
    have hd1 : ‖a0 - b0‖ ^ 2 = 1 := by rw [← dist_eq_norm, hjoin a0 ha0 b0 hb0]; norm_num
    rw [hdecomp, norm_sub_sq_real, norm_add_sq_real, inner_add_left, h1, h3, h2',
      hrA_eq a0 ha0, hrB_eq b0 hb0] at hd1
    linarith
  have hw_ne : cA - cB ≠ 0 := by
    intro hz; rw [hz, norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero] at hpyth; linarith
  have hdisj_AB : Disjoint VA VB := by
    rw [Submodule.disjoint_def]
    intro x hxA hxB; exact inner_self_eq_zero.mp (hVA_VB_orth x hxA x hxB)
  have hdim_sup : Module.finrank ℝ ↥(VA ⊔ VB) = Module.finrank ℝ VA + Module.finrank ℝ VB := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq VA VB
    rw [disjoint_iff.mp hdisj_AB, finrank_bot, add_zero] at h; exact h
  have hw_orth_sup : ∀ u ∈ VA ⊔ VB, ⟪u, cA - cB⟫ = 0 := by
    intro u hu
    rcases Submodule.mem_sup.mp hu with ⟨x, hx, y, hy, rfl⟩
    rw [inner_add_left, (Submodule.mem_orthogonal VA _).mp hw_orth_VA x hx,
      (Submodule.mem_orthogonal VB _).mp hw_orth_VB y hy, add_zero]
  let W : Submodule ℝ (Space d) := ℝ ∙ (cA - cB)
  have hdisj_W : Disjoint (VA ⊔ VB) W := by
    rw [Submodule.disjoint_def]
    intro u hu huW
    rcases Submodule.mem_span_singleton.mp huW with ⟨t, rfl⟩
    have h0 := hw_orth_sup (t • (cA - cB)) hu
    rw [real_inner_smul_left] at h0
    have hne0 : ⟪cA - cB, cA - cB⟫ ≠ 0 := fun h => hw_ne (inner_self_eq_zero.mp h)
    have ht : t = 0 := (mul_eq_zero.mp h0).resolve_right hne0
    simp [ht]
  have hfinW : Module.finrank ℝ W = 1 := finrank_span_singleton hw_ne
  have hsupW : Module.finrank ℝ ↥((VA ⊔ VB) ⊔ W) =
      Module.finrank ℝ ↥(VA ⊔ VB) + Module.finrank ℝ W := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (VA ⊔ VB) W
    rw [disjoint_iff.mp hdisj_W, finrank_bot, add_zero] at h; exact h
  have hdim_drop : Module.finrank ℝ VA + Module.finrank ℝ VB + 1 ≤ d := by
    have hle := Submodule.finrank_le ((VA ⊔ VB) ⊔ W)
    rw [finrank_euclideanSpace_fin, hsupW, hdim_sup, hfinW] at hle; exact hle
  let bA := stdOrthonormalBasis ℝ VA
  let bB := stdOrthonormalBasis ℝ VB
  let φA : Space d → Space (Module.finrank ℝ VA) := fun x =>
    if hx : x - cA ∈ VA then bA.repr ⟨x - cA, hx⟩ else 0
  let φB : Space d → Space (Module.finrank ℝ VB) := fun x =>
    if hx : x - cB ∈ VB then bB.repr ⟨x - cB, hx⟩ else 0
  refine ⟨Module.finrank ℝ VA, Module.finrank ℝ VB, rA2, rB2, φA, φB,
    hrA_nonneg, hrA_le, hrB_nonneg, hrB_le, hdim_drop, ?_, ?_, ?_, ?_⟩
  · intro a ha; simp only [φA, dif_pos (ha_sub_VA a ha)]; rw [bA.repr.norm_map]; exact hrA_eq a ha
  · intro a1 ha1 a2 ha2
    simp only [φA, dif_pos (ha_sub_VA a1 ha1), dif_pos (ha_sub_VA a2 ha2)]
    rw [dist_eq_norm, ← map_sub, bA.repr.norm_map]
    change ‖(a1 - cA) - (a2 - cA)‖ = dist a1 a2
    rw [← dist_eq_norm, dist_sub_right]
  · intro b hb; simp only [φB, dif_pos (hb_sub_VB b hb)]; rw [bB.repr.norm_map]; exact hrB_eq b hb
  · intro b1 hb1 b2 hb2
    simp only [φB, dif_pos (hb_sub_VB b1 hb1), dif_pos (hb_sub_VB b2 hb2)]
    rw [dist_eq_norm, ← map_sub, bB.repr.norm_map]
    change ‖(b1 - cB) - (b2 - cB)‖ = dist b1 b2
    rw [← dist_eq_norm, dist_sub_right]

private lemma neighborhood_sphere_embed {d : ℕ} {r2 : ℝ} {X : Finset (Space d)} {x : Space d}
    (hd : 1 ≤ d) (hr2_pos : 0 < r2) (hr2_lt : r2 < (1 : ℝ) / 2)
    (hx : x ∈ X) (hnorm : ∀ y ∈ X, ‖y‖ ^ 2 = r2) :
    ∃ (rN2 : ℝ) (φ : Space d → Space (d - 1)),
      rN2 < (1 : ℝ) / 2 ∧
      (∀ y ∈ X.filter (fun z => dist x z = 1), ‖φ y‖ ^ 2 = rN2) ∧
      (∀ y1 ∈ X.filter (fun z => dist x z = 1),
       ∀ y2 ∈ X.filter (fun z => dist x z = 1), dist (φ y1) (φ y2) = dist y1 y2) := by
  let L : Submodule ℝ (Space d) := ℝ ∙ x
  let H : Submodule ℝ (Space d) := Lᗮ
  have hx_ne : x ≠ 0 := by
    intro h0; have := hnorm x hx; rw [h0, norm_zero] at this; linarith
  have hfinL : Module.finrank ℝ L = 1 := finrank_span_singleton hx_ne
  have hfinH : Module.finrank ℝ H = d - 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal L
    change Module.finrank ℝ L + Module.finrank ℝ H = Module.finrank ℝ (Space d) at hsum
    rw [finrank_euclideanSpace_fin, hfinL] at hsum; omega
  let cN : Space d := ((r2 - (1 : ℝ) / 2) / r2) • x
  let rN2 : ℝ := 1 - 1 / (4 * r2)
  have hrN2_lt : rN2 < (1 : ℝ) / 2 := by
    simp only [rN2]
    have h4 : 0 < 4 * r2 := by linarith
    have hdiff : (1 : ℝ) / 2 - (1 - 1 / (4 * r2)) = (1 - 2 * r2) / (4 * r2) := by
      field_simp [hr2_pos.ne']; ring
    have hpos : 0 < (1 - 2 * r2) / (4 * r2) := div_pos (by linarith) h4
    linarith
  have hy_memH : ∀ y ∈ X.filter (fun z => dist x z = 1), y - cN ∈ H := by
    intro y hy
    have hyX := (Finset.mem_filter.mp hy).1
    have hd1 := (Finset.mem_filter.mp hy).2
    have hxy : ⟪x, y⟫ = r2 - (1 : ℝ) / 2 := by
      have h1 : ‖x - y‖ ^ 2 = 1 := by rw [← dist_eq_norm, hd1]; norm_num
      have h2 := norm_sub_sq_real x y
      rw [hnorm x hx, hnorm y hyX] at h2; linarith
    rw [Submodule.mem_orthogonal]
    intro u hu
    rcases Submodule.mem_span_singleton.mp hu with ⟨t, rfl⟩
    rw [real_inner_smul_left, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hnorm x hx, hxy]
    field_simp [hr2_pos.ne']; ring
  have hy_norm : ∀ y ∈ X.filter (fun z => dist x z = 1), ‖y - cN‖ ^ 2 = rN2 := by
    intro y hy
    have hyX := (Finset.mem_filter.mp hy).1
    have h0 : ⟪cN, y - cN⟫ = 0 := by
      have hcL : cN ∈ L := Submodule.mem_span_singleton.mpr ⟨(r2 - (1 : ℝ) / 2) / r2, rfl⟩
      exact (Submodule.mem_orthogonal L _).mp (hy_memH y hy) cN hcL
    have hn : ‖y‖ ^ 2 = ‖cN‖ ^ 2 + ‖y - cN‖ ^ 2 := by
      conv_lhs => rw [show y = cN + (y - cN) by abel]
      rw [norm_add_sq_real, h0]; ring
    have hcN_sq : ‖cN‖ ^ 2 = (r2 - (1 : ℝ) / 2) ^ 2 / r2 := by
      simp only [cN, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hnorm x hx]
      field_simp [hr2_pos.ne']
    rw [hnorm y hyX, hcN_sq] at hn
    simp only [rN2]; field_simp [hr2_pos.ne'] at hn ⊢; linarith
  let bH := stdOrthonormalBasis ℝ H
  let eFin : Fin (Module.finrank ℝ H) ≃ Fin (d - 1) := finCongr hfinH
  let φ : Space d → Space (d - 1) := fun y =>
    if hy : y - cN ∈ H then
      (EuclideanSpace.equiv (Fin (d - 1)) ℝ).symm (fun i => bH.repr ⟨y - cN, hy⟩ (eFin.symm i))
    else 0
  have hφ_norm : ∀ y (hy : y - cN ∈ H), ‖φ y‖ ^ 2 = ‖y - cN‖ ^ 2 := by
    intro y hy
    simp only [φ, dif_pos hy]
    have h1 : ‖(EuclideanSpace.equiv (Fin (d - 1)) ℝ).symm
        (fun i => bH.repr ⟨y - cN, hy⟩ (eFin.symm i))‖ ^ 2 =
        ‖bH.repr ⟨y - cN, hy⟩‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [euclid_symm_apply]
      exact Equiv.sum_comp eFin.symm (fun j => ‖bH.repr ⟨y - cN, hy⟩ j‖ ^ 2)
    rw [h1, bH.repr.norm_map]; rfl
  refine ⟨rN2, φ, hrN2_lt, ?_, ?_⟩
  · intro y hy; rw [hφ_norm y (hy_memH y hy), hy_norm y hy]
  · intro y1 hy1 y2 hy2
    have h1 := hy_memH y1 hy1
    have h2 := hy_memH y2 hy2
    have hsq : ‖φ y1 - φ y2‖ ^ 2 = ‖y1 - y2‖ ^ 2 := by
      simp only [φ, dif_pos h1, dif_pos h2]
      have hL :
          ‖(EuclideanSpace.equiv (Fin (d - 1)) ℝ).symm
            (fun i => bH.repr ⟨y1 - cN, h1⟩ (eFin.symm i)) -
           (EuclideanSpace.equiv (Fin (d - 1)) ℝ).symm
            (fun i => bH.repr ⟨y2 - cN, h2⟩ (eFin.symm i))‖ ^ 2 =
          ‖bH.repr ⟨y1 - cN, h1⟩ - bH.repr ⟨y2 - cN, h2⟩‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp only [PiLp.sub_apply, euclid_symm_apply]
        exact Equiv.sum_comp eFin.symm
          (fun j => ‖bH.repr ⟨y1 - cN, h1⟩ j - bH.repr ⟨y2 - cN, h2⟩ j‖ ^ 2)
      rw [hL, ← map_sub, bH.repr.norm_map]
      change ‖(y1 - cN) - (y2 - cN)‖ ^ 2 = ‖y1 - y2‖ ^ 2
      have : (y1 - cN) - (y2 - cN) = y1 - y2 := by abel
      rw [this]
    rw [dist_eq_norm, dist_eq_norm]
    nlinarith [norm_nonneg (φ y1 - φ y2), norm_nonneg (y1 - y2)]

-- =========================================================================
-- LIFTED ORTHOGONAL Representation AND CONE-POLAR JOIN Saturation THEOREM
-- =========================================================================

private noncomputable def liftVec {d : ℕ} (r2 : ℝ) (x : Space d) : Space (d + 1) :=
  (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm
    (fun i => if h : i.1 < d then Real.sqrt 2 * x ⟨i.1, h⟩ else Real.sqrt (1 - 2 * r2))

private noncomputable def eLast (d : ℕ) : Space (d + 1) :=
  EuclideanSpace.single (Fin.last d) (1 : ℝ)

private lemma liftVec_inner {d : ℕ} {r2 : ℝ} (hr2 : r2 < (1 : ℝ) / 2) (x y : Space d) :
    ⟪liftVec r2 x, liftVec r2 y⟫ = 2 * ⟪x, y⟫ + (1 - 2 * r2) := by
  have ht_sq : Real.sqrt (1 - 2 * r2) ^ 2 = 1 - 2 * r2 := Real.sq_sqrt (by linarith)
  rw [PiLp.inner_apply, PiLp.inner_apply]
  have hsplit :
      (∑ i : Fin (d + 1), liftVec r2 y i * liftVec r2 x i) =
      (∑ i : Fin d, (Real.sqrt 2 * y i) * (Real.sqrt 2 * x i)) +
      Real.sqrt (1 - 2 * r2) * Real.sqrt (1 - 2 * r2) := by
    rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [liftVec, euclid_symm_apply, Fin.val_castSucc, dif_pos i.2, Fin.eta]
    · simp only [liftVec, euclid_symm_apply, Fin.val_last, lt_self_iff_false, dif_neg,
        not_false_eq_true]
  have hR : (∑ i : Fin d, (Real.sqrt 2 * y i) * (Real.sqrt 2 * x i)) =
      2 * ∑ i : Fin d, y i * x i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc
      Real.sqrt 2 * y i * (Real.sqrt 2 * x i) = (Real.sqrt 2 * Real.sqrt 2) * (y i * x i) := by ring
      _ = 2 * (y i * x i) := by rw [h2]
  have htt : Real.sqrt (1 - 2 * r2) * Real.sqrt (1 - 2 * r2) = 1 - 2 * r2 := by
    rw [← sq]; exact ht_sq
  simpa only [RCLike.inner_apply, conj_trivial] using by rw [hsplit, hR, htt]

private lemma liftVec_norm_sq {d : ℕ} {r2 : ℝ} (hr2 : r2 < (1 : ℝ) / 2) {x : Space d}
    (hx : ‖x‖ ^ 2 = r2) : ‖liftVec r2 x‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, liftVec_inner hr2, real_inner_self_eq_norm_sq, hx]; ring

private lemma liftVec_inner_eq_one_sub_dist_sq {d : ℕ} {r2 : ℝ} (hr2 : r2 < (1 : ℝ) / 2)
    {x y : Space d} (hx : ‖x‖ ^ 2 = r2) (hy : ‖y‖ ^ 2 = r2) :
    ⟪liftVec r2 x, liftVec r2 y⟫ = 1 - dist x y ^ 2 := by
  rw [liftVec_inner hr2, dist_eq_norm, norm_sub_sq_real, hx, hy]; ring

private lemma liftVec_inner_eLast {d : ℕ} (r2 : ℝ) (x : Space d) :
    ⟪liftVec r2 x, eLast d⟫ = Real.sqrt (1 - 2 * r2) := by
  rw [real_inner_comm, eLast, EuclideanSpace.inner_single_left]
  simp only [liftVec, euclid_symm_apply, Fin.val_last, lt_self_iff_false, dif_neg,
    not_false_eq_true, one_mul, RCLike.conj_to_real]

private def IsConePolar {d : ℕ} (r2 : ℝ) (S : Finset (Space d)) : Prop :=
  ∀ w ∈ Submodule.span ℝ ((liftVec r2) '' (S : Set (Space d))),
    (∀ s ∈ S, 0 ≤ ⟪w, liftVec r2 s⟫) →
    0 ≤ ⟪w, eLast d⟫ ∧ (1 - 2 * r2) * ‖w‖ ^ 2 ≤ ⟪w, eLast d⟫ ^ 2

-- General Cone-Polar Orthogonal Join Saturation Theorem
private lemma cone_polar_join_saturation {d : ℕ} {r2 : ℝ} {X A B : Finset (Space d)}
    (hr2 : r2 < (1 : ℝ) / 2)
    (hAX : A ⊆ X) (hBX : B ⊆ X) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hnorm : ∀ x ∈ X, ‖x‖ ^ 2 = r2)
    (hdiam : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ 1)
    (hjoin : ∀ a ∈ A, ∀ b ∈ B, dist a b = 1)
    (hdim : Module.finrank ℝ (Submodule.span ℝ ((liftVec r2) '' (A : Set (Space d)))) +
            Module.finrank ℝ (Submodule.span ℝ ((liftVec r2) '' (B : Set (Space d)))) = d + 1)
    (hpolA : IsConePolar r2 A) (hpolB : IsConePolar r2 B) :
    ∃ XA XB : Finset (Space d),
      XA.Nonempty ∧ XB.Nonempty ∧ Disjoint XA XB ∧ XA ∪ XB = X ∧
      ∀ a ∈ XA, ∀ b ∈ XB, dist a b = 1 := by
  let UA : Submodule ℝ (Space (d + 1)) := Submodule.span ℝ ((liftVec r2) '' (A : Set (Space d)))
  let UB : Submodule ℝ (Space (d + 1)) := Submodule.span ℝ ((liftVec r2) '' (B : Set (Space d)))
  have ht_pos : 0 < Real.sqrt (1 - 2 * r2) := Real.sqrt_pos.mpr (by linarith)
  have ht_sq : Real.sqrt (1 - 2 * r2) ^ 2 = 1 - 2 * r2 := Real.sq_sqrt (by linarith)
  have h12r2_pos : 0 < 1 - 2 * r2 := by linarith
  have hUA_UB_orth : ∀ u ∈ UA, ∀ v ∈ UB, ⟪u, v⟫ = 0 := by
    intro u hu v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨a, ha, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨b, hb, rfl⟩
        rw [liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm a (hAX ha)) (hnorm b (hBX hb)),
          hjoin a ha b hb]; norm_num
      · simp
      · intro y1 y2 _ _ h1 h2; rw [inner_add_right, h1, h2, add_zero]
      · intro r y _ h1; rw [real_inner_smul_right, h1, mul_zero]
    · simp
    · intro x1 x2 _ _ h1 h2; rw [inner_add_left, h1, h2, add_zero]
    · intro r x _ h1; rw [real_inner_smul_left, h1, mul_zero]
  have hdisj_U : Disjoint UA UB := by
    rw [Submodule.disjoint_def]
    intro z hzA hzB; exact inner_self_eq_zero.mp (hUA_UB_orth z hzA z hzB)
  have hsup_top : UA ⊔ UB = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h := Submodule.finrank_sup_add_finrank_inf_eq UA UB
    rw [disjoint_iff.mp hdisj_U, finrank_bot, add_zero] at h
    rw [h, hdim, finrank_euclideanSpace_fin]
  have hdecomp : ∀ z : Space (d + 1), ∃ uA ∈ UA, ∃ uB ∈ UB, z = uA + uB := by
    intro z
    have hz : z ∈ UA ⊔ UB := hsup_top ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hz with ⟨uA, huA, uB, huB, hEq⟩
    exact ⟨uA, huA, uB, huB, hEq.symm⟩
  have hsplit_pt : ∀ p ∈ X, liftVec r2 p ∈ UA ∨ liftVec r2 p ∈ UB := by
    intro p hp
    obtain ⟨uA, huA, uB, huB, hpEq⟩ := hdecomp (liftVec r2 p)
    have hA_ge : ∀ a ∈ A, 0 ≤ ⟪uA, liftVec r2 a⟫ := by
      intro a ha
      have h0 : ⟪uB, liftVec r2 a⟫ = 0 := by
        rw [real_inner_comm]; exact hUA_UB_orth (liftVec r2 a) (Submodule.subset_span ⟨a, ha, rfl⟩) uB huB
      have hEq : ⟪uA, liftVec r2 a⟫ = ⟪liftVec r2 p, liftVec r2 a⟫ := by
        rw [hpEq, inner_add_left, h0, add_zero]
      rw [hEq, liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm p hp) (hnorm a (hAX ha))]
      have hd := hdiam p hp a (hAX ha)
      nlinarith [dist_nonneg (x := p) (y := a)]
    have hB_ge : ∀ b ∈ B, 0 ≤ ⟪uB, liftVec r2 b⟫ := by
      intro b hb
      have h0 : ⟪uA, liftVec r2 b⟫ = 0 :=
        hUA_UB_orth uA huA (liftVec r2 b) (Submodule.subset_span ⟨b, hb, rfl⟩)
      have hEq : ⟪uB, liftVec r2 b⟫ = ⟪liftVec r2 p, liftVec r2 b⟫ := by
        rw [hpEq, inner_add_left, h0, zero_add]
      rw [hEq, liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm p hp) (hnorm b (hBX hb))]
      have hd := hdiam p hp b (hBX hb)
      nlinarith [dist_nonneg (x := p) (y := b)]
    obtain ⟨hxA_nn, hnormA_le⟩ := hpolA uA huA hA_ge
    obtain ⟨hxB_nn, hnormB_le⟩ := hpolB uB huB hB_ge
    have hsum_e : ⟪uA, eLast d⟫ + ⟪uB, eLast d⟫ = Real.sqrt (1 - 2 * r2) := by
      rw [← inner_add_left, ← hpEq, liftVec_inner_eLast]
    have hnorm_sum : ‖uA‖ ^ 2 + ‖uB‖ ^ 2 = 1 := by
      have h1 : ‖liftVec r2 p‖ ^ 2 = 1 := liftVec_norm_sq hr2 (hnorm p hp)
      rw [hpEq, norm_add_sq_real, hUA_UB_orth uA huA uB huB] at h1
      linarith
    have hprod : ⟪uA, eLast d⟫ * ⟪uB, eLast d⟫ = 0 := by
      have hsq : (⟪uA, eLast d⟫ + ⟪uB, eLast d⟫) ^ 2 = 1 - 2 * r2 := by rw [hsum_e, ht_sq]
      nlinarith
    rcases mul_eq_zero.mp hprod with hA0 | hB0
    · rw [hA0] at hnormA_le
      have huA0 : uA = 0 := by
        have hle0 : ‖uA‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖uA‖]
        have h0 : ‖uA‖ = 0 := by nlinarith [norm_nonneg uA]
        exact norm_eq_zero.mp h0
      right
      rw [hpEq, huA0, zero_add]; exact huB
    · rw [hB0] at hnormB_le
      have huB0 : uB = 0 := by
        have hle0 : ‖uB‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖uB‖]
        have h0 : ‖uB‖ = 0 := by nlinarith [norm_nonneg uB]
        exact norm_eq_zero.mp h0
      left
      rw [hpEq, huB0, add_zero]; exact huA
  let XA : Finset (Space d) := X.filter (fun p => liftVec r2 p ∈ UA)
  let XB : Finset (Space d) := X.filter (fun p => liftVec r2 p ∈ UB)
  refine ⟨XA, XB, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hAne
    exact ⟨a, Finset.mem_filter.mpr ⟨hAX ha, Submodule.subset_span ⟨a, ha, rfl⟩⟩⟩
  · obtain ⟨b, hb⟩ := hBne
    exact ⟨b, Finset.mem_filter.mpr ⟨hBX hb, Submodule.subset_span ⟨b, hb, rfl⟩⟩⟩
  · rw [Finset.disjoint_left]
    intro p hpA hpB
    have hpX : p ∈ X := (Finset.mem_filter.mp hpA).1
    have h0 : liftVec r2 p = 0 :=
      (Submodule.disjoint_def.mp hdisj_U) (liftVec r2 p) (Finset.mem_filter.mp hpA).2 (Finset.mem_filter.mp hpB).2
    have h1 := liftVec_norm_sq hr2 (hnorm p hpX)
    rw [h0, norm_zero] at h1; norm_num at h1
  · ext p
    simp only [Finset.mem_union, XA, XB, Finset.mem_filter]
    constructor
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    · intro hp
      rcases hsplit_pt p hp with hA | hB
      · exact Or.inl ⟨hp, hA⟩
      · exact Or.inr ⟨hp, hB⟩
  · intro a ha b hb
    have haX := (Finset.mem_filter.mp ha).1
    have hbX := (Finset.mem_filter.mp hb).1
    have horth := hUA_UB_orth (liftVec r2 a) (Finset.mem_filter.mp ha).2 (liftVec r2 b) (Finset.mem_filter.mp hb).2
    rw [liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm a haX) (hnorm b hbX)] at horth
    nlinarith [dist_nonneg (x := a) (y := b)]

-- Cone-polarity and lifted dimension of any unit m-clique
private lemma clique_lift_dim_and_conePolar {d : ℕ} {r2 : ℝ} {K : Finset (Space d)}
    (hr2 : r2 < (1 : ℝ) / 2)
    (hnorm : ∀ x ∈ K, ‖x‖ ^ 2 = r2)
    (hclique : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist x y = 1) :
    Module.finrank ℝ (Submodule.span ℝ ((liftVec r2) '' (K : Set (Space d)))) = K.card ∧
    IsConePolar r2 K := by
  have horth : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → ⟪liftVec r2 x, liftVec r2 y⟫ = 0 := by
    intro x hx y hy hne
    rw [liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm x hx) (hnorm y hy), hclique x hx y hy hne]
    norm_num
  have hli : LinearIndependent ℝ (fun x : K => liftVec r2 x.1) := by
    rw [Fintype.linearIndependent_iff]
    intro α hα
    intro x
    have h0 : ⟪∑ y : K, α y • liftVec r2 y.1, liftVec r2 x.1⟫ = 0 := by rw [hα, inner_zero_left]
    rw [sum_inner] at h0
    rw [Finset.sum_eq_single x] at h0
    · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, liftVec_norm_sq hr2 (hnorm x.1 x.2),
        mul_one] at h0
      exact h0
    · intro y _ hyx
      rw [real_inner_smul_left, horth y.1 y.2 x.1 x.2 (fun h => hyx (Subtype.ext h)), mul_zero]
    · intro hxNot; exact False.elim (hxNot (Finset.mem_univ x))
  have hrange : Set.range (fun x : K => liftVec r2 x.1) = (liftVec r2) '' (K : Set (Space d)) := by
    ext z; simp [Set.mem_range, Set.mem_image]
  have hdim : Module.finrank ℝ (Submodule.span ℝ ((liftVec r2) '' (K : Set (Space d)))) = K.card := by
    rw [← hrange, finrank_span_eq_card hli, Fintype.card_coe]
  refine ⟨hdim, ?_⟩
  intro w hw hge
  have hw_span : w ∈ Submodule.span ℝ (Set.range (fun x : K => liftVec r2 x.1)) := hrange ▸ hw
  rw [Submodule.mem_span_range_iff_exists_fun] at hw_span
  rcases hw_span with ⟨α, hα⟩
  have hα_eq : ∀ x : K, α x = ⟪w, liftVec r2 x.1⟫ := by
    intro x
    rw [← hα, sum_inner, Finset.sum_eq_single x]
    · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, liftVec_norm_sq hr2 (hnorm x.1 x.2), mul_one]
    · intro y _ hyx
      rw [real_inner_smul_left, horth y.1 y.2 x.1 x.2 (fun h => hyx (Subtype.ext h)), mul_zero]
    · intro hxNot; exact False.elim (hxNot (Finset.mem_univ x))
  have hα_nn : ∀ x : K, 0 ≤ α x := fun x => by rw [hα_eq x]; exact hge x.1 x.2
  have ht_nn : 0 ≤ Real.sqrt (1 - 2 * r2) := Real.sqrt_nonneg _
  have ht_sq : Real.sqrt (1 - 2 * r2) ^ 2 = 1 - 2 * r2 := Real.sq_sqrt (by linarith)
  have hwe : ⟪w, eLast d⟫ = (∑ x : K, α x) * Real.sqrt (1 - 2 * r2) := by
    rw [← hα, sum_inner, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [real_inner_smul_left, liftVec_inner_eLast]
  have hwnorm : ‖w‖ ^ 2 = ∑ x : K, (α x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← hα, sum_inner]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [real_inner_smul_left, inner_sum, Finset.sum_eq_single x]
    · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, liftVec_norm_sq hr2 (hnorm x.1 x.2)]
      ring
    · intro y _ hyx
      rw [real_inner_smul_right, horth x.1 x.2 y.1 y.2 (fun h => hyx (Subtype.ext h.symm)),
        mul_zero]
    · intro hxNot; exact False.elim (hxNot (Finset.mem_univ x))
  have hsum_sq_le : (∑ x : K, (α x) ^ 2) ≤ (∑ x : K, α x) ^ 2 := by
    have hsub : (∑ x : K, α x) ^ 2 - (∑ x : K, (α x) ^ 2) =
        ∑ x : K, ∑ y ∈ (Finset.univ : Finset K).erase x, α x * α y := by
      rw [sq, Finset.sum_mul]
      have h1 : (∑ x : K, α x * ∑ y : K, α y) =
          ∑ x : K, ((α x) ^ 2 + ∑ y ∈ (Finset.univ : Finset K).erase x, α x * α y) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ (fun y => α x * α y) (Finset.mem_univ x), sq]
      rw [h1, Finset.sum_add_distrib]; ring
    have hnn : 0 ≤ ∑ x : K, ∑ y ∈ (Finset.univ : Finset K).erase x, α x * α y :=
      Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun y _ => mul_nonneg (hα_nn x) (hα_nn y)))
    linarith
  refine ⟨?_, ?_⟩
  · rw [hwe]; exact mul_nonneg (Finset.sum_nonneg (fun x _ => hα_nn x)) ht_nn
  · rw [hwe, hwnorm, mul_pow, ht_sq]
    nlinarith [show 0 ≤ 1 - 2 * r2 by linarith]


private lemma no_K23_sphere3 {r2 : ℝ} (hr2 : r2 < (1 : ℝ) / 2)
    {x y z1 z2 z3 : Space 3}
    (hxy : x ≠ y) (h12 : z1 ≠ z2) (h13 : z1 ≠ z3) (h23 : z2 ≠ z3)
    (hnx : ‖x‖ ^ 2 = r2) (hny : ‖y‖ ^ 2 = r2)
    (hn1 : ‖z1‖ ^ 2 = r2) (hn2 : ‖z2‖ ^ 2 = r2) (hn3 : ‖z3‖ ^ 2 = r2)
    (hx1 : dist x z1 = 1) (hx2 : dist x z2 = 1) (hx3 : dist x z3 = 1)
    (hy1 : dist y z1 = 1) (hy2 : dist y z2 = 1) (hy3 : dist y z3 = 1) : False := by
  have hip : ∀ a b : Space 3, ‖a‖ ^ 2 = r2 → ‖b‖ ^ 2 = r2 → dist a b = 1 → ⟪a, b⟫ = r2 - (1 : ℝ) / 2 := by
    intro a b ha hb hd
    have h1 : ‖a - b‖ ^ 2 = 1 := by rw [← dist_eq_norm, hd]; norm_num
    have h2 := norm_sub_sq_real a b; linarith only [h1, h2, ha, hb]
  have ix1 := hip x z1 hnx hn1 hx1
  have ix2 := hip x z2 hnx hn2 hx2
  have ix3 := hip x z3 hnx hn3 hx3
  have iy1 := hip y z1 hny hn1 hy1
  have iy2 := hip y z2 hny hn2 hy2
  have iy3 := hip y z3 hny hn3 hy3
  have hli_xy : LinearIndependent ℝ ![x, y] := by
    rw [Fintype.linearIndependent_iff]
    intro α hα
    have hsum : α 0 • x + α 1 • y = 0 := by simpa [Fin.sum_univ_two] using hα
    have hdot : α 0 * ⟪x, z1⟫ + α 1 * ⟪y, z1⟫ = 0 := by
      have h0 := congrArg (fun v => ⟪v, z1⟫) hsum
      simp only [inner_add_left, real_inner_smul_left, inner_zero_left] at h0; exact h0
    rw [ix1, iy1] at hdot
    have ha01 : α 0 + α 1 = 0 := by
      have h' : (α 0 + α 1) * (r2 - (1 : ℝ) / 2) = 0 := by linarith only [hdot]
      exact (mul_eq_zero.mp h').resolve_right (by linarith only [hr2])
    have ha1 : α 1 = -α 0 := by linarith only [ha01]
    rw [ha1, neg_smul, ← sub_eq_add_neg, ← smul_sub] at hsum
    have ha0 : α 0 = 0 := (smul_eq_zero.mp hsum).resolve_right (sub_ne_zero.mpr hxy)
    have ha1' : α 1 = 0 := by linarith only [ha0, ha1]
    intro i; fin_cases i
    · exact ha0
    · exact ha1'
  let L : Submodule ℝ (Space 3) := Submodule.span ℝ (Set.range ![x, y])
  have hfinL : Module.finrank ℝ L = 2 := by rw [finrank_span_eq_card hli_xy]; simp
  have hfinO : Module.finrank ℝ (Lᗮ) = 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal L
    rw [finrank_euclideanSpace_fin, hfinL] at hsum; omega
  have hmemO : ∀ z : Space 3, ⟪x, z⟫ = r2 - (1 : ℝ) / 2 → ⟪y, z⟫ = r2 - (1 : ℝ) / 2 → z - z1 ∈ Lᗮ := by
    intro z hxz hyz
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [Submodule.mem_span_range_iff_exists_fun] at hu
    rcases hu with ⟨β, rfl⟩
    simp only [Fin.sum_univ_two, inner_add_left, inner_sub_right, real_inner_smul_left]
    change β 0 * ⟪x, z⟫ + β 1 * ⟪y, z⟫ - (β 0 * ⟪x, z1⟫ + β 1 * ⟪y, z1⟫) = 0
    rw [hxz, ix1, hyz, iy1]; ring
  have hv2 : z2 - z1 ∈ Lᗮ := hmemO z2 ix2 iy2
  have hv3 : z3 - z1 ∈ Lᗮ := hmemO z3 ix3 iy3
  have hv2_ne : (⟨z2 - z1, hv2⟩ : Lᗮ) ≠ 0 := fun h0 => h12 (sub_eq_zero.mp (congrArg Subtype.val h0)).symm
  have hspanO : Submodule.span ℝ ({(⟨z2 - z1, hv2⟩ : Lᗮ)} : Set (Lᗮ)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_singleton hv2_ne, hfinO]
  have hmem_span : (⟨z3 - z1, hv3⟩ : Lᗮ) ∈ Submodule.span ℝ ({(⟨z2 - z1, hv2⟩ : Lᗮ)} : Set (Lᗮ)) :=
    hspanO ▸ Submodule.mem_top
  rcases Submodule.mem_span_singleton.mp hmem_span with ⟨t, ht⟩
  have hcol : z3 - z1 = t • (z2 - z1) := (congrArg Subtype.val ht).symm
  have hnorm_v : 0 < ‖z2 - z1‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr h12.symm)
  have hq1 : 2 * ⟪z1, z2 - z1⟫ + ‖z2 - z1‖ ^ 2 = 0 := by
    have h : ‖z1 + (z2 - z1)‖ ^ 2 = r2 := by rw [add_sub_cancel]; exact hn2
    rw [norm_add_sq_real, hn1] at h; linarith only [h]
  have hqt : 2 * t * ⟪z1, z2 - z1⟫ + t ^ 2 * ‖z2 - z1‖ ^ 2 = 0 := by
    have h : ‖z1 + t • (z2 - z1)‖ ^ 2 = r2 := by rw [← hcol, add_sub_cancel]; exact hn3
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right, hn1] at h
    linarith only [h]
  have hfac : t * (t - 1) * ‖z2 - z1‖ ^ 2 = 0 := by
    have h1 : 2 * t * ⟪z1, z2 - z1⟫ = -(t * ‖z2 - z1‖ ^ 2) := by
      have := congrArg (t * ·) hq1; linarith only [this]
    linarith only [hqt, h1]
  have ht01 : t = 0 ∨ t = 1 := by
    have h1 := (mul_eq_zero.mp hfac).resolve_right hnorm_v.ne'
    rcases mul_eq_zero.mp h1 with h0 | h1'
    · exact Or.inl h0
    · exact Or.inr (by linarith only [h1'])
  rcases ht01 with rfl | rfl
  · simp only [zero_smul] at hcol; exact h13 (sub_eq_zero.mp hcol).symm
  · simp only [one_smul] at hcol
    have heq : z3 = z2 := by rw [← sub_add_cancel z3 z1, hcol, sub_add_cancel]
    exact h23 heq.symm

private lemma diamond_linear_id {r2 : ℝ} (hr2 : r2 < (1 : ℝ) / 2)
    {a b c d : Space 3}
    (hcd : c ≠ d)
    (hna : ‖a‖ ^ 2 = r2) (hnb : ‖b‖ ^ 2 = r2) (hnc : ‖c‖ ^ 2 = r2) (hnd : ‖d‖ ^ 2 = r2)
    (hab : dist a b = 1) (hac : dist a c = 1) (hbc : dist b c = 1)
    (had : dist a d = 1) (hbd : dist b d = 1) :
    (1 : ℝ) / 3 < r2 ∧
    c + d = (2 * (2 * r2 - 1) / (4 * r2 - 1)) • (a + b) ∧
    ⟪c, d⟫ = (4 * r2 ^ 2 - 7 * r2 + 2) / (4 * r2 - 1) := by
  have hip : ∀ u v : Space 3, ‖u‖ ^ 2 = r2 → ‖v‖ ^ 2 = r2 → dist u v = 1 → ⟪u, v⟫ = r2 - (1 : ℝ) / 2 := by
    intro u v hu hv hd
    have h1 : ‖u - v‖ ^ 2 = 1 := by rw [← dist_eq_norm, hd]; norm_num
    have h2 := norm_sub_sq_real u v; linarith only [h1, h2, hu, hv]
  have iab := hip a b hna hnb hab
  have iac := hip a c hna hnc hac
  have ibc := hip b c hnb hnc hbc
  have iad := hip a d hna hnd had
  have ibd := hip b d hnb hnd hbd
  have iba : ⟪b, a⟫ = r2 - (1 : ℝ) / 2 := by rw [real_inner_comm]; exact iab
  have ica : ⟪c, a⟫ = r2 - (1 : ℝ) / 2 := by rw [real_inner_comm]; exact iac
  have icb : ⟪c, b⟫ = r2 - (1 : ℝ) / 2 := by rw [real_inner_comm]; exact ibc
  have ida : ⟪d, a⟫ = r2 - (1 : ℝ) / 2 := by rw [real_inner_comm]; exact iad
  have idb : ⟪d, b⟫ = r2 - (1 : ℝ) / 2 := by rw [real_inner_comm]; exact ibd
  have hr2_ge_third : (1 : ℝ) / 3 ≤ r2 := by
    have hnn : 0 ≤ ‖a + b + c‖ ^ 2 := sq_nonneg _
    have hexp : ‖a + b + c‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + 2 * ⟪a, b⟫ + 2 * ⟪a, c⟫ + 2 * ⟪b, c⟫ := by
      rw [norm_add_sq_real, norm_add_sq_real, inner_add_left]; ring
    rw [hna, hnb, hnc, iab, iac, ibc] at hexp; linarith only [hnn, hexp]
  have h4r_pos : 0 < 4 * r2 - 1 := by linarith only [hr2_ge_third]
  have h4r_ne : 4 * r2 - 1 ≠ 0 := h4r_pos.ne'
  have hcd_orth_a : ⟪a, c - d⟫ = 0 := by rw [inner_sub_right, iac, iad, sub_self]
  have hcd_orth_b : ⟪b, c - d⟫ = 0 := by rw [inner_sub_right, ibc, ibd, sub_self]
  have hcd_sq_pos : 0 < ‖c - d‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hcd)
  have hli : LinearIndependent ℝ ![a, b, c - d] := by
    rw [Fintype.linearIndependent_iff]
    intro α hα
    have hsum : α 0 • a + α 1 • b + α 2 • (c - d) = 0 := by simpa [Fin.sum_univ_three] using hα
    have dcd : ⟪α 0 • a + α 1 • b + α 2 • (c - d), c - d⟫ = 0 := by rw [hsum, inner_zero_left]
    simp only [inner_add_left, real_inner_smul_left, hcd_orth_a, hcd_orth_b,
      real_inner_self_eq_norm_sq] at dcd
    have ha2 : α 2 = 0 := by
      have : α 2 * ‖c - d‖ ^ 2 = 0 := by linarith only [dcd]
      exact (mul_eq_zero.mp this).resolve_right hcd_sq_pos.ne'
    rw [ha2, zero_smul, add_zero] at hsum
    have da : α 0 * r2 + α 1 * (r2 - (1 : ℝ) / 2) = 0 := by
      have h0 := congrArg (fun v => ⟪v, a⟫) hsum
      simp only [inner_add_left, real_inner_smul_left, inner_zero_left, real_inner_self_eq_norm_sq,
        hna, iba] at h0; exact h0
    have db : α 0 * (r2 - (1 : ℝ) / 2) + α 1 * r2 = 0 := by
      have h0 := congrArg (fun v => ⟪v, b⟫) hsum
      simp only [inner_add_left, real_inner_smul_left, inner_zero_left, real_inner_self_eq_norm_sq,
        hnb, iab] at h0; exact h0
    have ha01 : (α 0 + α 1) * (2 * r2 - (1 : ℝ) / 2) = 0 := by linarith only [da, db]
    have ha01' : α 0 + α 1 = 0 :=
      (mul_eq_zero.mp ha01).resolve_right (by linarith only [hr2_ge_third] : (0 : ℝ) < 2 * r2 - 1 / 2).ne'
    have ha0 : α 0 = 0 := by
      have h1 : α 1 = -α 0 := by linarith only [ha01']
      rw [h1] at da; linarith only [da]
    have ha1 : α 1 = 0 := by linarith only [ha0, ha01']
    intro i; fin_cases i <;> assumption
  have hspan_top : Submodule.span ℝ (Set.range ![a, b, c - d]) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, finrank_euclideanSpace_fin]; simp
  let lam : ℝ := 2 * (2 * r2 - 1) / (4 * r2 - 1)
  have hlam_m : lam * (4 * r2 - 1) = 2 * (2 * r2 - 1) := div_mul_cancel₀ _ h4r_ne
  let w : Space 3 := (c + d) - lam • (a + b)
  have hwa : ⟪w, a⟫ = 0 := by
    simp only [w, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hna, ica, ida, iba]
    have hmul : (r2 - (1 : ℝ) / 2 + (r2 - 1 / 2) - lam * (r2 + (r2 - 1 / 2))) * (4 * r2 - 1) = 0 := by
      have h1 : (r2 - (1 : ℝ) / 2 + (r2 - 1 / 2) - lam * (r2 + (r2 - 1 / 2))) * (4 * r2 - 1) =
          (2 * r2 - 1) * (4 * r2 - 1) - (lam * (4 * r2 - 1)) * (2 * r2 - 1 / 2) := by ring
      rw [h1, hlam_m]; ring
    exact (mul_eq_zero.mp hmul).resolve_right h4r_ne
  have hwb : ⟪w, b⟫ = 0 := by
    simp only [w, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hnb, icb, idb, iab]
    have hmul : (r2 - (1 : ℝ) / 2 + (r2 - 1 / 2) - lam * (r2 - 1 / 2 + r2)) * (4 * r2 - 1) = 0 := by
      have h1 : (r2 - (1 : ℝ) / 2 + (r2 - 1 / 2) - lam * (r2 - 1 / 2 + r2)) * (4 * r2 - 1) =
          (2 * r2 - 1) * (4 * r2 - 1) - (lam * (4 * r2 - 1)) * (2 * r2 - 1 / 2) := by ring
      rw [h1, hlam_m]; ring
    exact (mul_eq_zero.mp hmul).resolve_right h4r_ne
  have hwcd : ⟪w, c - d⟫ = 0 := by
    have hcd0 : ⟪c + d, c - d⟫ = 0 := by
      rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, real_inner_comm c d, hnc, hnd]; ring
    simp only [w, inner_sub_left, real_inner_smul_left, inner_add_left, hcd0, hcd_orth_a, hcd_orth_b]
    ring
  have hw_orth : ∀ u ∈ Submodule.span ℝ (Set.range ![a, b, c - d]), ⟪w, u⟫ = 0 := by
    intro u hu
    rw [Submodule.mem_span_range_iff_exists_fun] at hu
    rcases hu with ⟨β, rfl⟩
    simp only [Fin.sum_univ_three, inner_add_right, real_inner_smul_right]
    change β 0 * ⟪w, a⟫ + β 1 * ⟪w, b⟫ + β 2 * ⟪w, c - d⟫ = 0
    rw [hwa, hwb, hwcd]; ring
  have hw0 : w = 0 := inner_self_eq_zero.mp (hw_orth w (hspan_top ▸ Submodule.mem_top))
  have hlin : c + d = lam • (a + b) := sub_eq_zero.mp hw0
  have hip_cd : ⟪c, d⟫ = (4 * r2 ^ 2 - 7 * r2 + 2) / (4 * r2 - 1) := by
    have hsq : ‖c + d‖ ^ 2 = lam ^ 2 * ‖a + b‖ ^ 2 := by
      rw [hlin, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [norm_add_sq_real, norm_add_sq_real, hnc, hnd, hna, hnb, iab] at hsq
    have hmul : (r2 + 2 * ⟪c, d⟫ + r2) * (4 * r2 - 1) ^ 2 =
        4 * (2 * r2 - 1) ^ 2 * (4 * r2 - 1) := by
      have h1 := congrArg (· * (4 * r2 - 1) ^ 2) hsq
      have h2 : (lam ^ 2 * (r2 + 2 * (r2 - (1 : ℝ) / 2) + r2)) * (4 * r2 - 1) ^ 2 =
          (lam * (4 * r2 - 1)) ^ 2 * (4 * r2 - 1) := by ring
      rw [h2, hlam_m] at h1; linarith only [h1]
    have h3 : (4 * r2 ^ 2 - 7 * r2 + 2) / (4 * r2 - 1) * (4 * r2 - 1) = 4 * r2 ^ 2 - 7 * r2 + 2 :=
      div_mul_cancel₀ _ h4r_ne
    have h2 : (⟪c, d⟫ - (4 * r2 ^ 2 - 7 * r2 + 2) / (4 * r2 - 1)) * (4 * r2 - 1) ^ 2 = 0 := by
      have h4 : (⟪c, d⟫ - (4 * r2 ^ 2 - 7 * r2 + 2) / (4 * r2 - 1)) * (4 * r2 - 1) ^ 2 =
          ⟪c, d⟫ * (4 * r2 - 1) ^ 2 - ((4 * r2 ^ 2 - 7 * r2 + 2) / (4 * r2 - 1) * (4 * r2 - 1)) * (4 * r2 - 1) := by ring
      rw [h4, h3]; linarith only [hmul]
    linarith only [(mul_eq_zero.mp h2).resolve_right (sq_pos_of_pos h4r_pos).ne']
  have hr2_gt_third : (1 : ℝ) / 3 < r2 := by
    have hcd_eq : ‖c - d‖ ^ 2 = 2 * r2 - 2 * ⟪c, d⟫ := by rw [norm_sub_sq_real, hnc, hnd]; ring
    rw [hip_cd] at hcd_eq
    have h3 : (4 * r2 ^ 2 - 7 * r2 + 2) / (4 * r2 - 1) * (4 * r2 - 1) = 4 * r2 ^ 2 - 7 * r2 + 2 :=
      div_mul_cancel₀ _ h4r_ne
    have hmul : (2 * r2 - 2 * ((4 * r2 ^ 2 - 7 * r2 + 2) / (4 * r2 - 1))) * (4 * r2 - 1) = 4 * (3 * r2 - 1) := by
      have h1 : (2 * r2 - 2 * ((4 * r2 ^ 2 - 7 * r2 + 2) / (4 * r2 - 1))) * (4 * r2 - 1) =
          2 * r2 * (4 * r2 - 1) - 2 * ((4 * r2 ^ 2 - 7 * r2 + 2) / (4 * r2 - 1) * (4 * r2 - 1)) := by ring
      rw [h1, h3]; ring
    have hpos_m : 0 < (2 * r2 - 2 * ((4 * r2 ^ 2 - 7 * r2 + 2) / (4 * r2 - 1))) * (4 * r2 - 1) :=
      mul_pos (by linarith only [hcd_sq_pos, hcd_eq]) h4r_pos
    linarith only [hmul, hpos_m]
  exact ⟨hr2_gt_third, hlin, hip_cd⟩

private lemma no_graph1_sphere3 {r2 : ℝ} (hr2 : r2 < (1 : ℝ) / 2)
    {v0 v1 v2 v3 v4 v6 : Space 3}
    (h02 : v0 ≠ v2) (h13 : v1 ≠ v3) (h46 : v4 ≠ v6)
    (hn0 : ‖v0‖ ^ 2 = r2) (hn1 : ‖v1‖ ^ 2 = r2) (hn2 : ‖v2‖ ^ 2 = r2)
    (hn3 : ‖v3‖ ^ 2 = r2) (hn4 : ‖v4‖ ^ 2 = r2) (hn6 : ‖v6‖ ^ 2 = r2)
    (he34 : dist v3 v4 = 1) (he23 : dist v2 v3 = 1) (he24 : dist v2 v4 = 1)
    (he03 : dist v0 v3 = 1) (he04 : dist v0 v4 = 1) (he12 : dist v1 v2 = 1)
    (he14 : dist v1 v4 = 1) (he06 : dist v0 v6 = 1) (he36 : dist v3 v6 = 1)
    (hnoK4 : dist v0 v2 < 1)
    (hd16 : dist v1 v6 ≤ 1) : False := by
  have hip : ∀ u v : Space 3, ‖u‖ ^ 2 = r2 → ‖v‖ ^ 2 = r2 → dist u v = 1 → ⟪u, v⟫ = r2 - (1 : ℝ) / 2 := by
    intro u v hu hv hd
    have h1 : ‖u - v‖ ^ 2 = 1 := by rw [← dist_eq_norm, hd]; norm_num
    have h2 := norm_sub_sq_real u v; linarith only [h1, h2, hu, hv]
  have hip_le : ∀ u v : Space 3, ‖u‖ ^ 2 = r2 → ‖v‖ ^ 2 = r2 → dist u v ≤ 1 → r2 - (1 : ℝ) / 2 ≤ ⟪u, v⟫ := by
    intro u v hu hv hd
    have h1 : ‖u - v‖ ^ 2 ≤ 1 := by rw [← dist_eq_norm]; nlinarith only [hd, dist_nonneg (x := u) (y := v)]
    have h2 := norm_sub_sq_real u v; linarith only [h1, h2, hu, hv]
  obtain ⟨hr2_third, _, htip02⟩ := diamond_linear_id hr2 h02 hn3 hn4 hn0 hn2 he34
    (by rw [dist_comm]; exact he03) (by rw [dist_comm]; exact he04)
    (by rw [dist_comm]; exact he23) (by rw [dist_comm]; exact he24)
  obtain ⟨_, hD2, _⟩ := diamond_linear_id hr2 h13 hn2 hn4 hn1 hn3 he24
    (by rw [dist_comm]; exact he12) (by rw [dist_comm]; exact he14)
    he23 (by rw [dist_comm]; exact he34)
  obtain ⟨_, hD3, htip46⟩ := diamond_linear_id hr2 h46 hn0 hn3 hn4 hn6 he03
    he04 he34 he06 he36
  have h4r_pos : 0 < 4 * r2 - 1 := by linarith only [hr2_third]
  have h4r_ne : 4 * r2 - 1 ≠ 0 := h4r_pos.ne'
  let lam : ℝ := 2 * (2 * r2 - 1) / (4 * r2 - 1)
  let e : ℝ := r2 - (1 : ℝ) / 2
  let dtip : ℝ := (4 * r2 ^ 2 - 7 * r2 + 2) / (4 * r2 - 1)
  have hlam_m : lam * (4 * r2 - 1) = 2 * (2 * r2 - 1) := div_mul_cancel₀ _ h4r_ne
  have hdtip_m : dtip * (4 * r2 - 1) = 4 * r2 ^ 2 - 7 * r2 + 2 := div_mul_cancel₀ _ h4r_ne
  have hr2_lt_38 : r2 < (3 : ℝ) / 8 := by
    have hlt : e < ⟪v0, v2⟫ := by
      have h1 : ‖v0 - v2‖ ^ 2 < 1 := by rw [← dist_eq_norm]; nlinarith only [hnoK4, dist_nonneg (x := v0) (y := v2)]
      have h2 := norm_sub_sq_real v0 v2; dsimp only [e]; linarith only [h1, h2, hn0, hn2]
    rw [htip02] at hlt
    have hmul : (dtip - e) * (4 * r2 - 1) = (3 - 8 * r2) / 2 := by
      have h1 : (dtip - e) * (4 * r2 - 1) = dtip * (4 * r2 - 1) - e * (4 * r2 - 1) := by ring
      rw [h1, hdtip_m]; dsimp only [e]; ring
    have hpos : 0 < (dtip - e) * (4 * r2 - 1) :=
      mul_pos (by dsimp only [dtip]; linarith only [hlt]) h4r_pos
    linarith only [hmul, hpos]
  have i42 : ⟪v4, v2⟫ = e := by rw [real_inner_comm]; exact hip v2 v4 hn2 hn4 he24
  have i32 : ⟪v3, v2⟫ = e := by rw [real_inner_comm]; exact hip v2 v3 hn2 hn3 he23
  have i26 : ⟪v2, v6⟫ = lam * (dtip + e) - e := by
    have h := congrArg (fun z => ⟪z, v2⟫) hD3
    simp only [inner_add_left, real_inner_smul_left] at h
    rw [i42, i32, htip02, real_inner_comm v2 v6] at h
    dsimp only [lam, e, dtip] at h ⊢; linarith only [h]
  have i16 : ⟪v1, v6⟫ = lam * (⟪v2, v6⟫ + dtip) - e := by
    have h := congrArg (fun z => ⟪z, v6⟫) hD2
    simp only [inner_add_left, real_inner_smul_left] at h
    rw [hip v3 v6 hn3 hn6 he36, htip46] at h
    dsimp only [lam, e, dtip]; linarith only [h]
  have hge16 : e ≤ ⟪v1, v6⟫ := hip_le v1 v6 hn1 hn6 hd16
  rw [i16, i26] at hge16
  have hmul : (lam * (lam * (dtip + e) - e + dtip) - e - e) * (4 * r2 - 1) ^ 3 =
      -4 * (2 * r2 - 1) * (3 * r2 - 1) * (8 * r2 - 3) := by
    have h1 : (lam * (lam * (dtip + e) - e + dtip) - e - e) * (4 * r2 - 1) ^ 3 =
        (lam * (4 * r2 - 1)) * ((lam * (4 * r2 - 1)) * (dtip * (4 * r2 - 1) + e * (4 * r2 - 1)) -
          e * (4 * r2 - 1) ^ 2 + dtip * (4 * r2 - 1) * (4 * r2 - 1)) - 2 * e * (4 * r2 - 1) ^ 3 := by ring
    rw [h1, hlam_m, hdtip_m]; dsimp only [e]; ring
  have hnn : 0 ≤ (lam * (lam * (dtip + e) - e + dtip) - e - e) * (4 * r2 - 1) ^ 3 :=
    mul_nonneg (by linarith only [hge16]) (pow_nonneg h4r_pos.le 3)
  have hneg : -4 * (2 * r2 - 1) * (3 * r2 - 1) * (8 * r2 - 3) < 0 := by
    have h1 : 2 * r2 - 1 < 0 := by linarith only [hr2]
    have h2 : 0 < 3 * r2 - 1 := by linarith only [hr2_third]
    have h3 : 8 * r2 - 3 < 0 := by linarith only [hr2_lt_38]
    have h13 : 0 < (2 * r2 - 1) * (8 * r2 - 3) := mul_pos_of_neg_of_neg h1 h3
    have h123 : 0 < (2 * r2 - 1) * (8 * r2 - 3) * (3 * r2 - 1) := mul_pos h13 h2
    linarith only [h123]
  linarith only [hmul, hnn, hneg]


-- =========================================================================
-- EMBEDDING Space d1 -> Space d2 FOR d1 <= d2
-- =========================================================================

private noncomputable def embedDim {d1 d2 : ℕ} (x : Space d1) : Space d2 :=
  (EuclideanSpace.equiv (Fin d2) ℝ).symm (fun i => if h : i.1 < d1 then x ⟨i.1, h⟩ else 0)

private lemma embedDim_norm_sq {d1 d2 : ℕ} (hd : d1 ≤ d2) (x : Space d1) :
    ‖embedDim (d2 := d2) x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hL : (∑ i : Fin d2, ‖(embedDim (d2 := d2) x) i‖ ^ 2) =
      ∑ i : Fin d2, if h : i.1 < d1 then ‖x ⟨i.1, h⟩‖ ^ 2 else 0 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [embedDim, euclid_symm_apply]
    split_ifs with h
    · rfl
    · simp
  rw [hL]
  have hsub : (∑ i : Fin d2, if h : i.1 < d1 then ‖x ⟨i.1, h⟩‖ ^ 2 else 0) =
      ∑ i ∈ (Finset.univ : Finset (Fin d2)).filter (fun i => i.1 < d1),
        if h : i.1 < d1 then ‖x ⟨i.1, h⟩‖ ^ 2 else 0 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun i _ hiNot => ?_)
    have hlt : ¬ i.1 < d1 := fun h => hiNot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    simp [hlt]
  rw [hsub]
  refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro i1 _ i2 _ heq; exact Fin.ext (Fin.mk.inj heq)
  · intro j _
    exact ⟨⟨j.1, lt_of_lt_of_le j.2 hd⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
  · intro i hi; simp only [dif_pos (Finset.mem_filter.mp hi).2]

private lemma embedDim_dist {d1 d2 : ℕ} (hd : d1 ≤ d2) (x y : Space d1) :
    dist (embedDim (d2 := d2) x) (embedDim (d2 := d2) y) = dist x y := by
  have hsub : embedDim (d2 := d2) x - embedDim (d2 := d2) y = embedDim (d2 := d2) (x - y) := by
    ext i
    simp only [PiLp.sub_apply, embedDim, euclid_symm_apply]
    split_ifs <;> simp
  have hsq : ‖embedDim (d2 := d2) x - embedDim (d2 := d2) y‖ ^ 2 = ‖x - y‖ ^ 2 := by
    rw [hsub, embedDim_norm_sq hd]
  rw [dist_eq_norm, dist_eq_norm]
  nlinarith [norm_nonneg (embedDim (d2 := d2) x - embedDim (d2 := d2) y), norm_nonneg (x - y)]

-- =========================================================================
-- PURE LINEAR ALGEBRA CONE-POLARITY OF Q8_7 (EXACT 2-CASE IDENTITY)
-- =========================================================================

private lemma q8_7_cone_alg {c s k p q w1 w2 w3 w4 : ℝ}
    (hc_pos : 0 < c) (hc_lt1 : c < 1) (hs_pos : 0 < s) (hs_sq : s ^ 2 = 1 - c ^ 2)
    (hk_pos : 0 < k) (hk_mul : k * s = 1 - c) (hp_pos : 0 < p) (hc2c1_pos : 0 < c ^ 2 + c - 1)
    (hq_rel : q = (s + k) * (1 + c) * p)
    (hL1 : 0 ≤ w1) (hL2 : 0 ≤ w2) (hL3 : 0 ≤ w3)
    (hL0 : 0 ≤ s * p * w1 + s * p * w2 + q * w3 - c * p * w4)
    (hL4 : 0 ≤ s ^ 2 * w1 + c * w2 - s * c * w4)
    (hL5 : 0 ≤ c * w1 + s * w4)
    (hL6 : 0 ≤ s * p * w2 + q * w3 + p * w4)
    (hL7 : 0 ≤ c * w2 + s * w4) :
    0 ≤ w1 + w2 + w3 + k * w4 ∧
    w1 ^ 2 + w2 ^ 2 + w3 ^ 2 + w4 ^ 2 ≤ (w1 + w2 + w3 + k * w4) ^ 2 := by
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hc1_pos : 0 < 1 + c := by linarith only [hc_pos]
  have hlin_nn : 0 ≤ w1 + w2 + w3 + k * w4 := by
    by_cases h4 : 0 ≤ w4
    · nlinarith only [hL1, hL2, hL3, hk_pos, h4]
    · push Not at h4
      have hks : k * c ≤ s := by
        have h1 : (k * c) * s = c * (1 - c) := by
          calc (k * c) * s = c * (k * s) := by ring
            _ = c * (1 - c) := by rw [hk_mul]
        have h2 : c * (1 - c) ≤ s ^ 2 := by rw [hs_sq]; nlinarith only [hc_pos, hc_lt1]
        nlinarith only [h1, h2, hs_pos]
      have h1 : 0 ≤ c * (w1 + k * w4) := by nlinarith only [hL5, hks, h4]
      nlinarith only [h1, hc_pos, hL2, hL3]
  have hquad : w1 ^ 2 + w2 ^ 2 + w3 ^ 2 + w4 ^ 2 ≤ (w1 + w2 + w3 + k * w4) ^ 2 := by
    have h1k2_c : 1 - k ^ 2 = 2 * c / (1 + c) := by
      have h1 : (1 - k ^ 2) * (s ^ 2 * (1 + c)) = (2 * c) * s ^ 2 := by
        have : (1 - k ^ 2) * (s ^ 2 * (1 + c)) = (s ^ 2 - (k * s) ^ 2) * (1 + c) := by ring
        rw [this, hk_mul, hs_sq]; ring
      have h2 : (1 - k ^ 2) * (1 + c) = 2 * c := mul_left_cancel₀ (sq_pos_of_pos hs_pos).ne' (by linarith only [h1])
      exact eq_div_of_mul_eq hc1_pos.ne' h2
    have hks1 : s / (1 + c) = k := by
      have h1 : s = k * (1 + c) := by
        have h2 : s * s = (k * (1 + c)) * s := by
          calc s * s = s ^ 2 := by ring
            _ = (1 - c) * (1 + c) := by rw [hs_sq]; ring
            _ = (k * s) * (1 + c) := by rw [hk_mul]
            _ = (k * (1 + c)) * s := by ring
        exact mul_right_cancel₀ hs_ne h2
      exact div_eq_of_eq_mul hc1_pos.ne' h1
    by_cases h4 : 0 ≤ w4
    · let a1 : ℝ := 2 * (c - s ^ 2) / c
      let a2 : ℝ := 2 / c
      let a3 : ℝ := 2 / ((1 + c) * p)
      have ha1_nn : 0 ≤ a1 := div_nonneg (by rw [hs_sq]; linarith only [hc2c1_pos]) hc_pos.le
      have ha2_nn : 0 ≤ a2 := div_nonneg (by norm_num) hc_pos.le
      have ha3_nn : 0 ≤ a3 := div_nonneg (by norm_num) (mul_pos hc1_pos hp_pos).le
      have hid1 : (w1 + w2 + w3 + k * w4) ^ 2 - (w1 ^ 2 + w2 ^ 2 + w3 ^ 2 + w4 ^ 2) =
          2 * w1 * w2 + a1 * w1 * w3 + a2 * w3 * (s ^ 2 * w1 + c * w2 - s * c * w4) +
          a3 * (s * p * w1 + s * p * w2 + q * w3 - c * p * w4) * w4 := by
        have hcp_ne : ((1 + c) * p : ℝ) ≠ 0 := (mul_pos hc1_pos hp_pos).ne'
        have h_c1 : a1 * c = 2 * (c - s ^ 2) := div_mul_cancel₀ _ hc_ne
        have h_c2 : a2 * c = 2 := div_mul_cancel₀ _ hc_ne
        have h_c3 : a3 * ((1 + c) * p) = 2 := div_mul_cancel₀ _ hcp_ne
        have h_w4sq : a3 * (c * p) = 1 - k ^ 2 := by
          rw [h1k2_c]; dsimp only [a3]; field_simp [hc1_pos.ne', hp_pos.ne']
        have h_w14 : a3 * (s * p) = 2 * k := by
          rw [← hks1]; dsimp only [a3]; field_simp [hc1_pos.ne', hp_pos.ne']
        have h_w34 : a3 * q - a2 * (s * c) = 2 * k := by
          rw [hq_rel]
          have hA : a3 * ((s + k) * (1 + c) * p) = 2 * (s + k) := by
            calc a3 * ((s + k) * (1 + c) * p) = (a3 * ((1 + c) * p)) * (s + k) := by ring
              _ = 2 * (s + k) := by rw [h_c3]
          have hB : a2 * (s * c) = 2 * s := by
            calc a2 * (s * c) = (a2 * c) * s := by ring
              _ = 2 * s := by rw [h_c2]
          linarith only [hA, hB]
        have h_w13 : a1 + a2 * s ^ 2 = 2 := by
          have : (a1 + a2 * s ^ 2) * c = 2 * c := by
            calc (a1 + a2 * s ^ 2) * c = a1 * c + (a2 * c) * s ^ 2 := by ring
              _ = 2 * (c - s ^ 2) + 2 * s ^ 2 := by rw [h_c1, h_c2]
              _ = 2 * c := by ring
          exact mul_right_cancel₀ hc_ne this
        linear_combination
          (w1 * w3) * (-h_w13) + (w2 * w3) * (-h_c2) + (w1 * w4) * (-h_w14) +
          (w2 * w4) * (-h_w14) + (w3 * w4) * (-h_w34) + (w4 ^ 2) * h_w4sq
      have hterm1 : 0 ≤ 2 * w1 * w2 := by nlinarith only [hL1, hL2]
      have hterm2 : 0 ≤ a1 * w1 * w3 := mul_nonneg (mul_nonneg ha1_nn hL1) hL3
      have hterm3 : 0 ≤ a2 * w3 * (s ^ 2 * w1 + c * w2 - s * c * w4) :=
        mul_nonneg (mul_nonneg ha2_nn hL3) hL4
      have hterm4 : 0 ≤ a3 * (s * p * w1 + s * p * w2 + q * w3 - c * p * w4) * w4 :=
        mul_nonneg (mul_nonneg ha3_nn hL0) h4
      linarith only [hid1, hterm1, hterm2, hterm3, hterm4]
    · push Not at h4
      let b0 : ℝ := 2 * k / p
      let b1 : ℝ := 2 * (c - s ^ 2) / c
      let b2 : ℝ := 2 / c
      let b3 : ℝ := 2 * c / ((1 + c) * p)
      have hb0_nn : 0 ≤ b0 := div_nonneg (by linarith only [hk_pos]) hp_pos.le
      have hb1_nn : 0 ≤ b1 := div_nonneg (by rw [hs_sq]; linarith only [hc2c1_pos]) hc_pos.le
      have hb2_nn : 0 ≤ b2 := div_nonneg (by norm_num) hc_pos.le
      have hb3_nn : 0 ≤ b3 := div_nonneg (by linarith only [hc_pos]) (mul_pos hc1_pos hp_pos).le
      have hid2 : (w1 + w2 + w3 + k * w4) ^ 2 - (w1 ^ 2 + w2 ^ 2 + w3 ^ 2 + w4 ^ 2) =
          b0 * w1 * (s * p * w2 + q * w3 + p * w4) +
          2 * w2 * (c * w1 + s * w4) +
          b1 * w3 * (c * w1 + s * w4) +
          b2 * w3 * (c * w2 + s * w4) +
          b3 * (s * p * w2 + q * w3 + p * w4) * (-w4) := by
        have hcp_ne : ((1 + c) * p : ℝ) ≠ 0 := (mul_pos hc1_pos hp_pos).ne'
        have h_b0p : b0 * p = 2 * k := div_mul_cancel₀ _ hp_pos.ne'
        have h_b1c : b1 * c = 2 * (c - s ^ 2) := div_mul_cancel₀ _ hc_ne
        have h_b2c : b2 * c = 2 := div_mul_cancel₀ _ hc_ne
        have h_b3cp : b3 * ((1 + c) * p) = 2 * c := div_mul_cancel₀ _ hcp_ne
        have h_w12 : b0 * (s * p) + 2 * c = 2 := by
          calc b0 * (s * p) + 2 * c = (b0 * p) * s + 2 * c := by ring
            _ = 2 * (k * s) + 2 * c := by rw [h_b0p]; ring
            _ = 2 * (1 - c) + 2 * c := by rw [hk_mul]
            _ = 2 := by ring
        have h_w13 : b0 * q + b1 * c = 2 := by
          rw [hq_rel, h_b1c]
          have h1 : b0 * ((s + k) * (1 + c) * p) = 2 * s ^ 2 + 2 * (1 - c) := by
            calc b0 * ((s + k) * (1 + c) * p) = (b0 * p) * ((s + k) * (1 + c)) := by ring
              _ = 2 * k * ((s + k) * (1 + c)) := by rw [h_b0p]
              _ = 2 * (k * (1 + c)) * (s + k) := by ring
              _ = 2 * s * (s + k) := by rw [← hks1, div_mul_cancel₀ _ hc1_pos.ne']
              _ = 2 * s ^ 2 + 2 * (k * s) := by ring
              _ = 2 * s ^ 2 + 2 * (1 - c) := by rw [hk_mul]
          linarith only [h1]
        have h_w24 : 2 * s - b3 * (s * p) = 2 * k := by
          have h1 : b3 * (s * p) = 2 * c * k := by
            rw [← hks1]; dsimp only [b3]; field_simp [hc1_pos.ne', hp_pos.ne']
          rw [h1]
          have h2 : (2 * s - 2 * c * k) * s = (2 * k) * s := by
            linear_combination 2 * hs_sq - 2 * (1 + c) * hk_mul
          exact mul_right_cancel₀ hs_ne h2
        have h_w34 : b1 * s + b2 * s - b3 * q = 2 * k := by
          rw [hq_rel]
          have hA : b3 * ((s + k) * (1 + c) * p) = 2 * c * (s + k) := by
            calc b3 * ((s + k) * (1 + c) * p) = (b3 * ((1 + c) * p)) * (s + k) := by ring
              _ = 2 * c * (s + k) := by rw [h_b3cp]
          rw [hA]
          have hB : (b1 * s + b2 * s - 2 * c * (s + k)) * c = (2 * k) * c := by
            have hC : (b1 * s + b2 * s - 2 * c * (s + k)) * c =
                (b1 * c + b2 * c) * s - 2 * c ^ 2 * (s + k) := by ring
            rw [hC, h_b1c, h_b2c]
            have hD : ((2 * (c - s ^ 2) + 2) * s - 2 * c ^ 2 * (s + k)) * s = (2 * k * c) * s := by
              linear_combination 2 * (c - s ^ 2) * hs_sq - 2 * c * (c + 1) * hk_mul
            exact mul_right_cancel₀ hs_ne hD
          exact mul_right_cancel₀ hc_ne hB
        have h_w4sq : b3 * p = 1 - k ^ 2 := by
          rw [h1k2_c]; dsimp only [b3]; field_simp [hc1_pos.ne', hp_pos.ne']
        linear_combination
          (w1 * w2) * (-h_w12) + (w1 * w3) * (-h_w13) + (w2 * w3) * (-h_b2c) +
          (w1 * w4) * (-h_b0p) + (w2 * w4) * (-h_w24) + (w3 * w4) * (-h_w34) +
          (w4 ^ 2) * h_w4sq
      have ht0 : 0 ≤ b0 * w1 * (s * p * w2 + q * w3 + p * w4) := mul_nonneg (mul_nonneg hb0_nn hL1) hL6
      have ht1 : 0 ≤ 2 * w2 * (c * w1 + s * w4) := by nlinarith only [hL2, hL5]
      have ht2 : 0 ≤ b1 * w3 * (c * w1 + s * w4) := mul_nonneg (mul_nonneg hb1_nn hL3) hL5
      have ht3 : 0 ≤ b2 * w3 * (c * w2 + s * w4) := mul_nonneg (mul_nonneg hb2_nn hL3) hL7
      have ht4 : 0 ≤ b3 * (s * p * w2 + q * w3 + p * w4) * (-w4) :=
        mul_nonneg (mul_nonneg hb3_nn hL6) (by linarith only [h4])
      linarith only [hid2, ht0, ht1, ht2, ht3, ht4]
  exact ⟨hlin_nn, hquad⟩

private lemma q8_7_lift_dim_and_conePolar {d : ℕ} {r2 : ℝ} {v : Fin 8 → Space d}
    (hr2 : r2 < (1 : ℝ) / 2)
    (hinj : Function.Injective v)
    (hnorm : ∀ i : Fin 8, ‖v i‖ ^ 2 = r2)
    (he05 : dist (v 0) (v 5) = 1) (he06 : dist (v 0) (v 6) = 1) (he07 : dist (v 0) (v 7) = 1)
    (he12 : dist (v 1) (v 2) = 1) (he13 : dist (v 1) (v 3) = 1) (he16 : dist (v 1) (v 6) = 1)
    (he17 : dist (v 1) (v 7) = 1) (he23 : dist (v 2) (v 3) = 1) (he25 : dist (v 2) (v 5) = 1)
    (he34 : dist (v 3) (v 4) = 1) (he35 : dist (v 3) (v 5) = 1) (he37 : dist (v 3) (v 7) = 1)
    (he45 : dist (v 4) (v 5) = 1) (he46 : dist (v 4) (v 6) = 1)
    (hn15 : dist (v 1) (v 5) < 1) (hn47 : dist (v 4) (v 7) < 1)
    (hn01 : dist (v 0) (v 1) < 1) (hn26 : dist (v 2) (v 6) < 1)
    (hdim_le : Module.finrank ℝ
      (Submodule.span ℝ ((liftVec r2) '' ((Finset.univ.image v : Finset (Space d)) : Set (Space d)))) ≤ 4) :
    Module.finrank ℝ
      (Submodule.span ℝ ((liftVec r2) '' ((Finset.univ.image v : Finset (Space d)) : Set (Space d)))) = 4 ∧
    IsConePolar r2 (Finset.univ.image v) := by
  let S : Finset (Space d) := Finset.univ.image v
  let U : Submodule ℝ (Space (d + 1)) := Submodule.span ℝ ((liftVec r2) '' (S : Set (Space d)))
  let u : Fin 8 → Space (d + 1) := fun i => liftVec r2 (v i)
  have hu_mem : ∀ i : Fin 8, u i ∈ U := fun i =>
    Submodule.subset_span ⟨v i, Finset.mem_image_of_mem v (Finset.mem_univ i), rfl⟩
  have hu_sq : ∀ i : Fin 8, ⟪u i, u i⟫ = 1 := fun i => by
    rw [real_inner_self_eq_norm_sq, liftVec_norm_sq hr2 (hnorm i)]
  have horth : ∀ i j : Fin 8, dist (v i) (v j) = 1 → ⟪u i, u j⟫ = 0 := fun i j hd => by
    rw [liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm i) (hnorm j), hd]; norm_num
  have hpos : ∀ i j : Fin 8, dist (v i) (v j) < 1 → 0 < ⟪u i, u j⟫ := fun i j hd => by
    rw [liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm i) (hnorm j)]
    nlinarith only [hd, dist_nonneg (x := v i) (y := v j)]
  have hlt1 : ∀ i j : Fin 8, i ≠ j → ⟪u i, u j⟫ < 1 := fun i j hij => by
    rw [liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm i) (hnorm j)]
    have hdp : 0 < dist (v i) (v j) := dist_pos.mpr (fun h => hij (hinj h))
    nlinarith only [hdp]
  have o05 : ⟪u 0, u 5⟫ = 0 := horth 0 5 he05
  have o06 : ⟪u 0, u 6⟫ = 0 := horth 0 6 he06
  have o07 : ⟪u 0, u 7⟫ = 0 := horth 0 7 he07
  have o12 : ⟪u 1, u 2⟫ = 0 := horth 1 2 he12
  have o13 : ⟪u 1, u 3⟫ = 0 := horth 1 3 he13
  have o16 : ⟪u 1, u 6⟫ = 0 := horth 1 6 he16
  have o17 : ⟪u 1, u 7⟫ = 0 := horth 1 7 he17
  have o23 : ⟪u 2, u 3⟫ = 0 := horth 2 3 he23
  have o25 : ⟪u 2, u 5⟫ = 0 := horth 2 5 he25
  have o34 : ⟪u 3, u 4⟫ = 0 := horth 3 4 he34
  have o35 : ⟪u 3, u 5⟫ = 0 := horth 3 5 he35
  have o37 : ⟪u 3, u 7⟫ = 0 := horth 3 7 he37
  have o45 : ⟪u 4, u 5⟫ = 0 := horth 4 5 he45
  have o46 : ⟪u 4, u 6⟫ = 0 := horth 4 6 he46
  let c : ℝ := ⟪u 1, u 5⟫
  have hc_pos : 0 < c := hpos 1 5 hn15
  have hc_lt1 : c < 1 := hlt1 1 5 (by decide)
  let s : ℝ := Real.sqrt (1 - c ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith only [hc_pos, hc_lt1])
  have hs_sq : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by nlinarith only [hc_pos, hc_lt1])
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hc1_pos : 0 < 1 + c := by linarith only [hc_pos]
  let e4 : Space (d + 1) := s⁻¹ • (u 5 - c • u 1)
  have he4_mem : e4 ∈ U := U.smul_mem _ (U.sub_mem (hu_mem 5) (U.smul_mem _ (hu_mem 1)))
  have h51 : ⟪u 5, u 1⟫ = c := real_inner_comm _ _
  have h52 : ⟪u 5, u 2⟫ = 0 := by rw [real_inner_comm]; exact o25
  have h53 : ⟪u 5, u 3⟫ = 0 := by rw [real_inner_comm]; exact o35
  have h21 : ⟪u 2, u 1⟫ = 0 := by rw [real_inner_comm]; exact o12
  have h31 : ⟪u 3, u 1⟫ = 0 := by rw [real_inner_comm]; exact o13
  have h32 : ⟪u 3, u 2⟫ = 0 := by rw [real_inner_comm]; exact o23
  have oe41 : ⟪e4, u 1⟫ = 0 := by
    simp only [e4, real_inner_smul_left, inner_sub_left, h51, hu_sq]
    ring
  have oe42 : ⟪e4, u 2⟫ = 0 := by
    simp only [e4, real_inner_smul_left, inner_sub_left, h52, o12]
    ring
  have oe43 : ⟪e4, u 3⟫ = 0 := by
    simp only [e4, real_inner_smul_left, inner_sub_left, h53, o13]
    ring
  have he4_sq : ⟪e4, e4⟫ = 1 := by
    simp only [e4, real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
      hu_sq, h51, show ⟪u 1, u 5⟫ = c from rfl]
    calc s⁻¹ * (s⁻¹ * (1 - c * c) - c * (s⁻¹ * (c - c * 1)))
        = (s⁻¹) ^ 2 * (1 - c ^ 2) := by ring
      _ = (s⁻¹) ^ 2 * s ^ 2 := by rw [← hs_sq]
      _ = (s⁻¹ * s) ^ 2 := by ring
      _ = 1 := by rw [inv_mul_cancel₀ hs_ne, one_pow]
  have o1e4 : ⟪u 1, e4⟫ = 0 := by rw [real_inner_comm]; exact oe41
  have o2e4 : ⟪u 2, e4⟫ = 0 := by rw [real_inner_comm]; exact oe42
  have o3e4 : ⟪u 3, e4⟫ = 0 := by rw [real_inner_comm]; exact oe43
  have hu5_eq : u 5 = c • u 1 + s • e4 := by
    simp only [e4, smul_smul, mul_inv_cancel₀ hs_ne, one_smul]; abel
  have hli : LinearIndependent ℝ ![u 1, u 2, u 3, e4] := by
    rw [Fintype.linearIndependent_iff]
    intro α hα
    have hsum : α 0 • u 1 + α 1 • u 2 + α 2 • u 3 + α 3 • e4 = 0 := by
      simpa [Fin.sum_univ_four] using hα
    have d0 : ⟪α 0 • u 1 + α 1 • u 2 + α 2 • u 3 + α 3 • e4, u 1⟫ = 0 := by rw [hsum, inner_zero_left]
    have d1 : ⟪α 0 • u 1 + α 1 • u 2 + α 2 • u 3 + α 3 • e4, u 2⟫ = 0 := by rw [hsum, inner_zero_left]
    have d2 : ⟪α 0 • u 1 + α 1 • u 2 + α 2 • u 3 + α 3 • e4, u 3⟫ = 0 := by rw [hsum, inner_zero_left]
    have d3 : ⟪α 0 • u 1 + α 1 • u 2 + α 2 • u 3 + α 3 • e4, e4⟫ = 0 := by rw [hsum, inner_zero_left]
    simp only [inner_add_left, real_inner_smul_left, hu_sq, he4_sq, o12, o13, o23, h21, h31, h32,
      oe41, oe42, oe43, o1e4, o2e4, o3e4] at d0 d1 d2 d3
    have ha0 : α 0 = 0 := by linarith only [d0]
    have ha1 : α 1 = 0 := by linarith only [d1]
    have ha2 : α 2 = 0 := by linarith only [d2]
    have ha3 : α 3 = 0 := by linarith only [d3]
    intro i; fin_cases i
    · exact ha0
    · exact ha1
    · exact ha2
    · exact ha3
  let V4 : Submodule ℝ (Space (d + 1)) := Submodule.span ℝ (Set.range ![u 1, u 2, u 3, e4])
  have hV4_le : V4 ≤ U := by
    rw [Submodule.span_le]; rintro z ⟨i, rfl⟩
    fin_cases i
    · exact hu_mem 1
    · exact hu_mem 2
    · exact hu_mem 3
    · exact he4_mem
  have hfinV4 : Module.finrank ℝ V4 = 4 := by rw [finrank_span_eq_card hli]; simp
  have hdim_ge : 4 ≤ Module.finrank ℝ U := hfinV4 ▸ Submodule.finrank_mono hV4_le
  have hdim_eq : Module.finrank ℝ U = 4 := by dsimp only [U, S] at hdim_ge ⊢; omega
  have hV4_eq : V4 = U := Submodule.eq_of_le_of_finrank_eq hV4_le (by rw [hfinV4, hdim_eq])
  have hexpand : ∀ z ∈ U,
      z = ⟪z, u 1⟫ • u 1 + ⟪z, u 2⟫ • u 2 + ⟪z, u 3⟫ • u 3 + ⟪z, e4⟫ • e4 := by
    intro z hz
    have hz' : z ∈ V4 := hV4_eq.symm ▸ hz
    rw [Submodule.mem_span_range_iff_exists_fun] at hz'
    rcases hz' with ⟨α, hα⟩
    have hz_eq : z = α 0 • u 1 + α 1 • u 2 + α 2 • u 3 + α 3 • e4 := by
      simpa [Fin.sum_univ_four] using hα.symm
    have c0 : ⟪z, u 1⟫ = α 0 := by
      rw [hz_eq]; simp only [inner_add_left, real_inner_smul_left, hu_sq, h21, h31, oe41]; ring
    have c1 : ⟪z, u 2⟫ = α 1 := by
      rw [hz_eq]; simp only [inner_add_left, real_inner_smul_left, hu_sq, o12, h32, oe42]; ring
    have c2 : ⟪z, u 3⟫ = α 2 := by
      rw [hz_eq]; simp only [inner_add_left, real_inner_smul_left, hu_sq, o13, o23, oe43]; ring
    have c3 : ⟪z, e4⟫ = α 3 := by
      rw [hz_eq]; simp only [inner_add_left, real_inner_smul_left, he4_sq, o1e4, o2e4, o3e4]; ring
    rw [c0, c1, c2, c3]; exact hz_eq
  have hinner_onb : ∀ x y : Space (d + 1), x ∈ U → y ∈ U →
      ⟪x, y⟫ = ⟪x, u 1⟫ * ⟪y, u 1⟫ + ⟪x, u 2⟫ * ⟪y, u 2⟫ +
               ⟪x, u 3⟫ * ⟪y, u 3⟫ + ⟪x, e4⟫ * ⟪y, e4⟫ := by
    intro x y hx hy
    conv_lhs => rw [hexpand x hx, hexpand y hy]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hu_sq, he4_sq, o12, o13, o23, h21, h31, h32, oe41, oe42, oe43, o1e4, o2e4, o3e4]
    ring
  let t : ℝ := Real.sqrt (1 - 2 * r2)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by linarith only [hr2])
  have ht_sq : t ^ 2 = 1 - 2 * r2 := Real.sq_sqrt (by linarith only [hr2])
  have hue : ∀ i : Fin 8, ⟪u i, eLast d⟫ = t := fun i => liftVec_inner_eLast r2 (v i)
  let k : ℝ := (1 - c) / s
  have hk_pos : 0 < k := div_pos (by linarith only [hc_lt1]) hs_pos
  have hk_mul : k * s = 1 - c := div_mul_cancel₀ _ hs_ne
  have he4e : ⟪e4, eLast d⟫ = k * t := by
    simp only [e4, real_inner_smul_left, inner_sub_left, hue, k]
    field_simp [hs_ne]
  have hz_e : ∀ z ∈ U, ⟪z, eLast d⟫ = (⟪z, u 1⟫ + ⟪z, u 2⟫ + ⟪z, u 3⟫ + k * ⟪z, e4⟫) * t := by
    intro z hz
    conv_lhs => rw [hexpand z hz]
    simp only [inner_add_left, real_inner_smul_left, hue, he4e]
    ring
  have h1k2 : (1 + k ^ 2) * s ^ 2 = 2 * (1 - c) := by
    have h1 : (1 + k ^ 2) * s ^ 2 = s ^ 2 + (k * s) ^ 2 := by ring
    rw [h1, hk_mul, hs_sq]; ring
  have hsolve_ab : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → a + k * b = 1 → b ≠ 0 → a = c ∧ b = s := by
    intro a b hsq hlin hbne
    have hq : b * ((1 + k ^ 2) * b - 2 * k) = 0 := by
      have ha : a = 1 - k * b := by linarith only [hlin]
      rw [ha] at hsq; linarith only [hsq]
    have hkb : (1 + k ^ 2) * b = 2 * k := by
      have h1 := (mul_eq_zero.mp hq).resolve_left hbne; linarith only [h1]
    have hbs : b = s := by
      have h1 : 2 * (1 - c) * b = 2 * (1 - c) * s := by
        calc 2 * (1 - c) * b = ((1 + k ^ 2) * s ^ 2) * b := by rw [h1k2]
          _ = ((1 + k ^ 2) * b) * s ^ 2 := by ring
          _ = (2 * k) * s ^ 2 := by rw [hkb]
          _ = 2 * (k * s) * s := by ring
          _ = 2 * (1 - c) * s := by rw [hk_mul]
      exact mul_left_cancel₀ (by linarith only [hc_lt1] : (2 * (1 - c) : ℝ) ≠ 0) h1
    have hac : a = c := by rw [hbs, hk_mul] at hlin; linarith only [hlin]
    exact ⟨hac, hbs⟩
  have hu7_1 : ⟪u 7, u 1⟫ = 0 := by rw [real_inner_comm]; exact o17
  have hu7_3 : ⟪u 7, u 3⟫ = 0 := by rw [real_inner_comm]; exact o37
  have hu7_sq : ⟪u 7, u 2⟫ ^ 2 + ⟪u 7, e4⟫ ^ 2 = 1 := by
    have h := hinner_onb (u 7) (u 7) (hu_mem 7) (hu_mem 7)
    rw [hu_sq 7, hu7_1, hu7_3] at h; linarith only [h]
  have hu7_lin : ⟪u 7, u 2⟫ + k * ⟪u 7, e4⟫ = 1 := by
    have h := hz_e (u 7) (hu_mem 7)
    rw [hue 7, hu7_1, hu7_3] at h
    have h1 : (⟪u 7, u 2⟫ + k * ⟪u 7, e4⟫) * t = 1 * t := by linarith only [h]
    exact mul_right_cancel₀ ht_pos.ne' h1
  have hu7_4_ne : ⟪u 7, e4⟫ ≠ 0 := by
    intro h0
    have hy : ⟪u 7, u 2⟫ = 1 := by rw [h0] at hu7_lin; linarith only [hu7_lin]
    have hlt := hlt1 7 2 (by decide)
    linarith only [hy, hlt]
  obtain ⟨hu7_2, hu7_4⟩ := hsolve_ab ⟪u 7, u 2⟫ ⟪u 7, e4⟫ hu7_sq hu7_lin hu7_4_ne
  have hu4_3 : ⟪u 4, u 3⟫ = 0 := by rw [real_inner_comm]; exact o34
  have hu4_orth5 : c * ⟪u 4, u 1⟫ + s * ⟪u 4, e4⟫ = 0 := by
    have h : ⟪u 4, c • u 1 + s • e4⟫ = 0 := by rw [← hu5_eq]; exact o45
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at h; exact h
  let beta : ℝ := ⟪u 4, u 1⟫ / s
  have hu4_1_eq : ⟪u 4, u 1⟫ = beta * s := (div_mul_cancel₀ _ hs_ne).symm
  have hu4_4_eq : ⟪u 4, e4⟫ = -(beta * c) := by
    rw [hu4_1_eq] at hu4_orth5
    have h1 : s * (⟪u 4, e4⟫ + beta * c) = 0 := by linarith only [hu4_orth5]
    linarith only [(mul_eq_zero.mp h1).resolve_left hs_ne]
  have hu4_sq : ⟪u 4, u 2⟫ ^ 2 + beta ^ 2 = 1 := by
    have h := hinner_onb (u 4) (u 4) (hu_mem 4) (hu_mem 4)
    rw [hu_sq 4, hu4_3, hu4_1_eq, hu4_4_eq] at h
    have h1 : (beta * s) ^ 2 + (-(beta * c)) ^ 2 = beta ^ 2 * (s ^ 2 + c ^ 2) := by ring
    rw [hs_sq] at h1; linarith only [h, h1]
  have hu4_lin : ⟪u 4, u 2⟫ + k * beta = 1 := by
    have h := hz_e (u 4) (hu_mem 4)
    rw [hue 4, hu4_3, hu4_1_eq, hu4_4_eq] at h
    have h1 : (beta * s + ⟪u 4, u 2⟫ + k * -(beta * c)) * t = 1 * t := by linarith only [h]
    have h2 : beta * s + ⟪u 4, u 2⟫ - k * c * beta = 1 := by
      have := mul_right_cancel₀ ht_pos.ne' h1; linarith only [this]
    have hsk : (s - k * c) * s = k * s := by
      have : (s - k * c) * s = s ^ 2 - (k * s) * c := by ring
      rw [this, hs_sq, hk_mul]; ring
    have hsk' : s - k * c = k := mul_right_cancel₀ hs_ne hsk
    linear_combination h2 - beta * hsk'
  have hbeta_ne : beta ≠ 0 := by
    intro h0
    have hy : ⟪u 4, u 2⟫ = 1 := by rw [h0] at hu4_lin; linarith only [hu4_lin]
    have hlt := hlt1 4 2 (by decide)
    linarith only [hy, hlt]
  obtain ⟨hu4_2, hbeta_s⟩ := hsolve_ab ⟪u 4, u 2⟫ beta hu4_sq hu4_lin hbeta_ne
  have hu4_1 : ⟪u 4, u 1⟫ = s ^ 2 := by rw [hu4_1_eq, hbeta_s, sq]
  have hu4_4 : ⟪u 4, e4⟫ = -(s * c) := by rw [hu4_4_eq, hbeta_s]
  have hc2c1_pos : 0 < c ^ 2 + c - 1 := by
    have h47 := hpos 4 7 hn47
    rw [hinner_onb (u 4) (u 7) (hu_mem 4) (hu_mem 7), hu4_1, hu4_2, hu4_3, hu4_4,
      hu7_1, hu7_2, hu7_3, hu7_4] at h47
    have h1 : s ^ 2 * 0 + c * c + 0 * 0 + -(s * c) * s = c * (c - s ^ 2) := by ring
    rw [h1, hs_sq] at h47
    nlinarith only [h47, hc_pos]
  let M : ℝ := s * (2 + c) / (1 + c)
  have hM_pos : 0 < M := div_pos (mul_pos hs_pos (by linarith only [hc_pos])) hc1_pos
  have hM_mul : M * (1 + c) = s * (2 + c) := div_mul_cancel₀ _ hc1_pos.ne'
  have hM_eq1 : 2 * s - c * k = M := by
    have h1 : (2 * s - c * k) * (s * (1 + c)) = M * (s * (1 + c)) := by
      have ha : (2 * s - c * k) * (s * (1 + c)) = (2 * s ^ 2 - c * (k * s)) * (1 + c) := by ring
      have hb : M * (s * (1 + c)) = (M * (1 + c)) * s := by ring
      rw [ha, hb, hM_mul, hk_mul]; linear_combination c * hs_sq
    exact mul_right_cancel₀ (mul_pos hs_pos hc1_pos).ne' h1
  have hM_eq2 : s + k = M := by
    have h1 : (s + k) * (s * (1 + c)) = M * (s * (1 + c)) := by
      have ha : (s + k) * (s * (1 + c)) = (s ^ 2 + k * s) * (1 + c) := by ring
      have hb : M * (s * (1 + c)) = (M * (1 + c)) * s := by ring
      rw [ha, hb, hM_mul, hk_mul]; linear_combination -hs_sq
    exact mul_right_cancel₀ (mul_pos hs_pos hc1_pos).ne' h1
  have hdenom_pos : 0 < 1 + s ^ 2 + M ^ 2 := by positivity
  let p : ℝ := 2 * M / (1 + s ^ 2 + M ^ 2)
  let q : ℝ := 1 - M * p
  have hp_pos : 0 < p := div_pos (by linarith only [hM_pos]) hdenom_pos
  have hp_mul : p * (1 + s ^ 2 + M ^ 2) = 2 * M := div_mul_cancel₀ _ hdenom_pos.ne'
  have hsolve_pq : ∀ x y : ℝ, (1 + s ^ 2) * x ^ 2 + y ^ 2 = 1 → y + M * x = 1 → 0 < x →
      x = p ∧ y = q := by
    intro x y hsq hlin hxpos
    have hy : y = 1 - M * x := by linarith only [hlin]
    rw [hy] at hsq
    have h1 : x * ((1 + s ^ 2 + M ^ 2) * x - 2 * M) = 0 := by linarith only [hsq]
    have h2 : (1 + s ^ 2 + M ^ 2) * x = 2 * M := by
      linarith only [(mul_eq_zero.mp h1).resolve_left hxpos.ne']
    have hxp : x = p := mul_left_cancel₀ hdenom_pos.ne' (by linarith only [h2, hp_mul])
    have hyq : y = q := by rw [hy, hxp]
    exact ⟨hxp, hyq⟩
  have hu0_orth5 : c * ⟪u 0, u 1⟫ + s * ⟪u 0, e4⟫ = 0 := by
    have h : ⟪u 0, c • u 1 + s • e4⟫ = 0 := by rw [← hu5_eq]; exact o05
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at h; exact h
  have hu0_orth7 : c * ⟪u 0, u 2⟫ + s * ⟪u 0, e4⟫ = 0 := by
    have h : ⟪u 0, u 7⟫ = 0 := o07
    rw [hinner_onb (u 0) (u 7) (hu_mem 0) (hu_mem 7), hu7_1, hu7_2, hu7_3, hu7_4] at h
    linarith only [h]
  let p0 : ℝ := -⟪u 0, e4⟫ / c
  have hu0_4_eq : ⟪u 0, e4⟫ = -(c * p0) := by
    have : p0 * c = -⟪u 0, e4⟫ := div_mul_cancel₀ _ hc_ne; linarith only [this]
  have hu0_1_eq : ⟪u 0, u 1⟫ = s * p0 := by
    rw [hu0_4_eq] at hu0_orth5
    have h1 : c * (⟪u 0, u 1⟫ - s * p0) = 0 := by linarith only [hu0_orth5]
    linarith only [(mul_eq_zero.mp h1).resolve_left hc_ne]
  have hu0_2_eq : ⟪u 0, u 2⟫ = s * p0 := by
    rw [hu0_4_eq] at hu0_orth7
    have h1 : c * (⟪u 0, u 2⟫ - s * p0) = 0 := by linarith only [hu0_orth7]
    linarith only [(mul_eq_zero.mp h1).resolve_left hc_ne]
  have hp0_pos : 0 < p0 := by
    have h01 := hpos 0 1 hn01
    rw [hu0_1_eq] at h01; nlinarith only [h01, hs_pos]
  have hu0_sq : (1 + s ^ 2) * p0 ^ 2 + ⟪u 0, u 3⟫ ^ 2 = 1 := by
    have h := hinner_onb (u 0) (u 0) (hu_mem 0) (hu_mem 0)
    rw [hu_sq 0, hu0_1_eq, hu0_2_eq, hu0_4_eq] at h
    have h1 : (s * p0) ^ 2 + (s * p0) ^ 2 + (-(c * p0)) ^ 2 = (s ^ 2 + (s ^ 2 + c ^ 2)) * p0 ^ 2 := by ring
    rw [hs_sq] at h1; linarith only [h, h1]
  have hu0_lin : ⟪u 0, u 3⟫ + M * p0 = 1 := by
    have h := hz_e (u 0) (hu_mem 0)
    rw [hue 0, hu0_1_eq, hu0_2_eq, hu0_4_eq] at h
    have h1 : (s * p0 + s * p0 + ⟪u 0, u 3⟫ + k * -(c * p0)) * t = 1 * t := by linarith only [h]
    have h2 := mul_right_cancel₀ ht_pos.ne' h1
    linear_combination h2 - p0 * hM_eq1
  obtain ⟨hp0_eq, hu0_3⟩ := hsolve_pq p0 ⟪u 0, u 3⟫ hu0_sq hu0_lin hp0_pos
  have hu0_1 : ⟪u 0, u 1⟫ = s * p := by rw [hu0_1_eq, hp0_eq]
  have hu0_2 : ⟪u 0, u 2⟫ = s * p := by rw [hu0_2_eq, hp0_eq]
  have hu0_4 : ⟪u 0, e4⟫ = -(c * p) := by rw [hu0_4_eq, hp0_eq]
  have hu6_1 : ⟪u 6, u 1⟫ = 0 := by rw [real_inner_comm]; exact o16
  have hu6_orth4 : c * ⟪u 6, u 2⟫ - s * c * ⟪u 6, e4⟫ = 0 := by
    have h : ⟪u 6, u 4⟫ = 0 := by rw [real_inner_comm]; exact o46
    rw [hinner_onb (u 6) (u 4) (hu_mem 6) (hu_mem 4), hu6_1, hu4_1, hu4_2, hu4_3, hu4_4] at h
    linarith only [h]
  let p6 : ℝ := ⟪u 6, e4⟫
  have hu6_2_eq : ⟪u 6, u 2⟫ = s * p6 := by
    have h1 : c * (⟪u 6, u 2⟫ - s * p6) = 0 := by dsimp only [p6]; linarith only [hu6_orth4]
    linarith only [(mul_eq_zero.mp h1).resolve_left hc_ne]
  have hp6_pos : 0 < p6 := by
    have h26 := hpos 2 6 hn26
    rw [real_inner_comm, hu6_2_eq] at h26; nlinarith only [h26, hs_pos]
  have hu6_sq : (1 + s ^ 2) * p6 ^ 2 + ⟪u 6, u 3⟫ ^ 2 = 1 := by
    have h := hinner_onb (u 6) (u 6) (hu_mem 6) (hu_mem 6)
    rw [hu_sq 6, hu6_1, hu6_2_eq] at h; dsimp only [p6]; linarith only [h]
  have hu6_lin : ⟪u 6, u 3⟫ + M * p6 = 1 := by
    have h := hz_e (u 6) (hu_mem 6)
    rw [hue 6, hu6_1, hu6_2_eq] at h
    have h1 : (0 + s * p6 + ⟪u 6, u 3⟫ + k * p6) * t = 1 * t := by dsimp only [p6]; linarith only [h]
    have h2 := mul_right_cancel₀ ht_pos.ne' h1
    linear_combination h2 - p6 * hM_eq2
  obtain ⟨hp6_eq, hu6_3⟩ := hsolve_pq p6 ⟪u 6, u 3⟫ hu6_sq hu6_lin hp6_pos
  have hu6_2 : ⟪u 6, u 2⟫ = s * p := by rw [hu6_2_eq, hp6_eq]
  have hu6_4 : ⟪u 6, e4⟫ = p := hp6_eq
  have h06_eq : (s ^ 2 - c) * p ^ 2 + q ^ 2 = 0 := by
    have h := o06
    rw [hinner_onb (u 0) (u 6) (hu_mem 0) (hu_mem 6),
      hu0_1, hu0_2, hu0_3, hu0_4, hu6_1, hu6_2, hu6_3, hu6_4] at h
    linarith only [h]
  have hM2_eq : M ^ 2 * (1 + c) = (1 - c) * (2 + c) ^ 2 := by
    have h1 : M ^ 2 * (1 + c) ^ 2 = s ^ 2 * (2 + c) ^ 2 := by
      calc M ^ 2 * (1 + c) ^ 2 = (M * (1 + c)) ^ 2 := by ring
        _ = (s * (2 + c)) ^ 2 := by rw [hM_mul]
        _ = s ^ 2 * (2 + c) ^ 2 := by ring
    rw [hs_sq] at h1
    have h2 : (1 + c) * (M ^ 2 * (1 + c) - (1 - c) * (2 + c) ^ 2) = 0 := by linarith only [h1]
    linarith only [(mul_eq_zero.mp h2).resolve_left hc1_pos.ne']
  have hquartic : c ^ 4 + 4 * c ^ 3 + 4 * c ^ 2 - 3 * c - 5 = 0 := by
    have hq_mul : q * (1 + s ^ 2 + M ^ 2) = 1 + s ^ 2 - M ^ 2 := by
      dsimp only [q]
      have : (1 - M * p) * (1 + s ^ 2 + M ^ 2) = (1 + s ^ 2 + M ^ 2) - M * (p * (1 + s ^ 2 + M ^ 2)) := by ring
      rw [this, hp_mul]; ring
    have hpoly0 : 4 * M ^ 2 * (s ^ 2 - c) + (1 + s ^ 2 - M ^ 2) ^ 2 = 0 := by
      have h1 : ((s ^ 2 - c) * p ^ 2 + q ^ 2) * (1 + s ^ 2 + M ^ 2) ^ 2 = 0 := by rw [h06_eq, zero_mul]
      have h2 : ((s ^ 2 - c) * p ^ 2 + q ^ 2) * (1 + s ^ 2 + M ^ 2) ^ 2 =
          (s ^ 2 - c) * (p * (1 + s ^ 2 + M ^ 2)) ^ 2 + (q * (1 + s ^ 2 + M ^ 2)) ^ 2 := by ring
      rw [h2, hp_mul, hq_mul] at h1; linarith only [h1]
    have hpoly1 : (4 * M ^ 2 * (s ^ 2 - c) + (1 + s ^ 2 - M ^ 2) ^ 2) * (1 + c) ^ 2 =
        4 * (c ^ 2 + c - 1) * (c ^ 4 + 4 * c ^ 3 + 4 * c ^ 2 - 3 * c - 5) := by
      have h3 : (4 * M ^ 2 * (s ^ 2 - c) + (1 + s ^ 2 - M ^ 2) ^ 2) * (1 + c) ^ 2 =
          4 * (M ^ 2 * (1 + c)) * (1 + c) * (s ^ 2 - c) +
          ((1 + s ^ 2) * (1 + c) - (M ^ 2 * (1 + c))) ^ 2 := by ring
      rw [h3, hM2_eq, hs_sq]; ring
    rw [hpoly0, zero_mul] at hpoly1
    have h4ne : (4 * (c ^ 2 + c - 1) : ℝ) ≠ 0 := by linarith only [hc2c1_pos]
    have hmul0 : (4 * (c ^ 2 + c - 1)) * (c ^ 4 + 4 * c ^ 3 + 4 * c ^ 2 - 3 * c - 5) = 0 := by
      linarith only [hpoly1]
    exact (mul_eq_zero.mp hmul0).resolve_left h4ne
  have hq_rel : q = (s + k) * (1 + c) * p := by
    have h1 : (q - M * (1 + c) * p) * (1 + s ^ 2 + M ^ 2) * (1 + c) =
        2 * (c ^ 4 + 4 * c ^ 3 + 4 * c ^ 2 - 3 * c - 5) := by
      have hq_mul : q * (1 + s ^ 2 + M ^ 2) = 1 + s ^ 2 - M ^ 2 := by
        dsimp only [q]
        have : (1 - M * p) * (1 + s ^ 2 + M ^ 2) = (1 + s ^ 2 + M ^ 2) - M * (p * (1 + s ^ 2 + M ^ 2)) := by ring
        rw [this, hp_mul]; ring
      have h2 : (q - M * (1 + c) * p) * (1 + s ^ 2 + M ^ 2) * (1 + c) =
          (q * (1 + s ^ 2 + M ^ 2)) * (1 + c) - (M * (1 + c)) * (p * (1 + s ^ 2 + M ^ 2)) * (1 + c) := by ring
      rw [h2, hq_mul, hp_mul]
      have h3 : (1 + s ^ 2 - M ^ 2) * (1 + c) - M * (1 + c) * (2 * M) * (1 + c) =
          (1 + s ^ 2) * (1 + c) - (M ^ 2 * (1 + c)) * (1 + 2 * (1 + c)) := by ring
      rw [h3, hM2_eq, hs_sq]; ring
    rw [hquartic] at h1
    have hne : ((1 + s ^ 2 + M ^ 2) * (1 + c) : ℝ) ≠ 0 := (mul_pos hdenom_pos hc1_pos).ne'
    have h0 : (q - M * (1 + c) * p) * ((1 + s ^ 2 + M ^ 2) * (1 + c)) = 0 := by linarith only [h1]
    have hqM : q = M * (1 + c) * p := by linarith only [(mul_eq_zero.mp h0).resolve_right hne]
    rw [hqM, hM_eq2]
  refine ⟨hdim_eq, ?_⟩
  intro w hw hge
  let w1 : ℝ := ⟪w, u 1⟫
  let w2 : ℝ := ⟪w, u 2⟫
  let w3 : ℝ := ⟪w, u 3⟫
  let w4 : ℝ := ⟪w, e4⟫
  have hw_L : ∀ i : Fin 8, 0 ≤ ⟪w, u i⟫ := fun i =>
    hge (v i) (Finset.mem_image_of_mem v (Finset.mem_univ i))
  have hL1 : 0 ≤ w1 := hw_L 1
  have hL2 : 0 ≤ w2 := hw_L 2
  have hL3 : 0 ≤ w3 := hw_L 3
  have hL0 : 0 ≤ s * p * w1 + s * p * w2 + q * w3 - c * p * w4 := by
    have h := hw_L 0
    rw [hinner_onb w (u 0) hw (hu_mem 0), hu0_1, hu0_2, hu0_3, hu0_4] at h
    dsimp only [w1, w2, w3, w4]; linarith only [h]
  have hL4 : 0 ≤ s ^ 2 * w1 + c * w2 - s * c * w4 := by
    have h := hw_L 4
    rw [hinner_onb w (u 4) hw (hu_mem 4), hu4_1, hu4_2, hu4_3, hu4_4] at h
    dsimp only [w1, w2, w3, w4]; linarith only [h]
  have hL5 : 0 ≤ c * w1 + s * w4 := by
    have h := hw_L 5
    rw [hu5_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right] at h
    dsimp only [w1, w4]; linarith only [h]
  have hL6 : 0 ≤ s * p * w2 + q * w3 + p * w4 := by
    have h := hw_L 6
    rw [hinner_onb w (u 6) hw (hu_mem 6), hu6_1, hu6_2, hu6_3, hu6_4] at h
    dsimp only [w1, w2, w3, w4]; linarith only [h]
  have hL7 : 0 ≤ c * w2 + s * w4 := by
    have h := hw_L 7
    rw [hinner_onb w (u 7) hw (hu_mem 7), hu7_1, hu7_2, hu7_3, hu7_4] at h
    dsimp only [w1, w2, w3, w4]; linarith only [h]
  have hwe : ⟪w, eLast d⟫ = (w1 + w2 + w3 + k * w4) * t := hz_e w hw
  have hwnorm : ‖w‖ ^ 2 = w1 ^ 2 + w2 ^ 2 + w3 ^ 2 + w4 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hinner_onb w w hw hw]; dsimp only [w1, w2, w3, w4]; ring
  obtain ⟨hlin_nn, hquad⟩ := q8_7_cone_alg hc_pos hc_lt1 hs_pos hs_sq hk_pos hk_mul hp_pos hc2c1_pos hq_rel
    hL1 hL2 hL3 hL0 hL4 hL5 hL6 hL7
  refine ⟨?_, ?_⟩
  · rw [hwe]; exact mul_nonneg hlin_nn ht_pos.le
  · rw [hwe, hwnorm, mul_pow, ht_sq]
    nlinarith only [hquad, show (0 : ℝ) < 1 - 2 * r2 by linarith only [hr2]]


-- =========================================================================
-- ELEMENTARY BROOKS FOR 3-REGULAR 4-CRITICAL FINSETS
-- =========================================================================

private lemma exists_greedy_peel_finset {d : ℕ} (S : Finset (Space d)) (v : Space d)
    (hv : v ∈ S) (hcard2 : 2 ≤ S.card)
    (hconn : ∀ A ⊆ S, v ∈ A → A ⊂ S → ∃ a ∈ A, ∃ b ∈ S \ A, dist a b = 1) :
    ∃ w ∈ S, w ≠ v ∧
      (∀ A ⊆ S.erase w, v ∈ A → A ⊂ S.erase w →
        ∃ a ∈ A, ∃ b ∈ (S.erase w) \ A, dist a b = 1) := by
  let step : Finset (Space d) → Finset (Space d) := fun A =>
    A ∪ S.filter (fun b => ∃ a ∈ A, dist a b = 1)
  let R : ℕ → Finset (Space d) := fun n => Nat.iterate step n {v}
  have hR_sub : ∀ n, R n ⊆ S := by
    intro n; induction n with
    | zero => simpa [R] using Finset.singleton_subset_iff.mpr hv
    | succ n ih =>
      simp only [R, Function.iterate_succ_apply']
      exact Finset.union_subset ih (Finset.filter_subset _ _)
  have hR_mono : ∀ n, R n ⊆ R (n + 1) := fun n => by
    simp only [R, Function.iterate_succ_apply']; exact Finset.subset_union_left
  have hv_R : ∀ n, v ∈ R n := by
    intro n; induction n with
    | zero => simp [R]
    | succ n ih => exact hR_mono n ih
  have hR_step_strict : ∀ n, R n ⊂ S → (R n).card < (R (n + 1)).card := by
    intro n hss
    obtain ⟨a, ha, b, hb, hab⟩ := hconn (R n) (hR_sub n) (hv_R n) hss
    have hbS : b ∈ S := (Finset.mem_sdiff.mp hb).1
    have hbnot : b ∉ R n := (Finset.mem_sdiff.mp hb).2
    have hb_next : b ∈ R (n + 1) := by
      simp only [R, Function.iterate_succ_apply', step, Finset.mem_union, Finset.mem_filter]
      exact Or.inr ⟨hbS, a, ha, hab⟩
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hR_mono n, fun heq => hbnot (heq ▸ hb_next)⟩)
  have hR_full : R S.card = S := by
    by_contra hne
    have hss : ∀ k ≤ S.card, R k ⊂ S := by
      intro k hk
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hR_sub k, fun heq => hne ?_⟩
      have hge : ∀ m, R k ⊆ R (k + m) := by
        intro m; induction m with
        | zero => exact Subset.rfl
        | succ m ihm => exact ihm.trans (hR_mono (k + m))
      have h1 : S ⊆ R S.card := by
        conv_lhs => rw [← heq]
        rw [show S.card = k + (S.card - k) by omega]; exact hge (S.card - k)
      exact Finset.Subset.antisymm (hR_sub S.card) h1
    have hcard_ge : ∀ k ≤ S.card, k + 1 ≤ (R k).card := by
      intro k; induction k with
      | zero => intro _; simp [R]
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 := hR_step_strict k (hss k (by omega))
        omega
    have hbig := hcard_ge S.card le_rfl
    have hle := Finset.card_le_card (hR_sub S.card)
    omega
  let bad : Finset ℕ := (Finset.range (S.card + 1)).filter (fun m => R m = S)
  have hbad_ne : bad.Nonempty := ⟨S.card, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hR_full⟩⟩
  let m0 : ℕ := bad.min' hbad_ne
  have hm0_mem : m0 ∈ bad := Finset.min'_mem bad hbad_ne
  have hm0_eq : R m0 = S := (Finset.mem_filter.mp hm0_mem).2
  have hm0_pos : 0 < m0 := by
    by_contra h0
    have hm00 : m0 = 0 := by omega
    rw [hm00] at hm0_eq
    have : S.card = 1 := by rw [← hm0_eq]; simp [R]
    omega
  have hprev_ne : R (m0 - 1) ≠ S := by
    intro heq
    have hmem : m0 - 1 ∈ bad :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp (Finset.mem_filter.mp hm0_mem).1; omega), heq⟩
    have hle := Finset.min'_le bad (m0 - 1) hmem
    omega
  have hdiff_ne : (S \ R (m0 - 1)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    exact hprev_ne (Finset.Subset.antisymm (hR_sub (m0 - 1)) (Finset.sdiff_eq_empty_iff_subset.mp hemp))
  obtain ⟨w, hw_sdiff⟩ := hdiff_ne
  have hwS : w ∈ S := (Finset.mem_sdiff.mp hw_sdiff).1
  have hwnot : w ∉ R (m0 - 1) := (Finset.mem_sdiff.mp hw_sdiff).2
  have hw_ne_v : w ≠ v := fun heq => hwnot (heq ▸ hv_R (m0 - 1))
  refine ⟨w, hwS, hw_ne_v, ?_⟩
  intro A hAsub hvA hAss
  by_cases hRprev_sub : R (m0 - 1) ⊆ A
  · obtain ⟨b, hb⟩ := Finset.exists_of_ssubset hAss
    have hb_notA : b ∉ A := hb.2
    have hb_er : b ∈ S.erase w := hb.1
    have hbS : b ∈ S := Finset.mem_of_mem_erase hb_er
    have hb_Rm0 : b ∈ R ((m0 - 1) + 1) := by
      rw [show (m0 - 1) + 1 = m0 by omega, hm0_eq]; exact hbS
    simp only [R, Function.iterate_succ_apply', step, Finset.mem_union, Finset.mem_filter] at hb_Rm0
    rcases hb_Rm0 with hb_prev | ⟨_, a, ha_prev, hab⟩
    · exact False.elim (hb_notA (hRprev_sub hb_prev))
    · exact ⟨a, hRprev_sub ha_prev, b, Finset.mem_sdiff.mpr ⟨hb_er, hb_notA⟩, hab⟩
  · let badk : Finset ℕ := (Finset.range m0).filter (fun k => ¬ R k ⊆ A)
    have hbadk_ne : badk.Nonempty :=
      ⟨m0 - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hRprev_sub⟩⟩
    let k0 : ℕ := badk.min' hbadk_ne
    have hk0_mem : k0 ∈ badk := Finset.min'_mem badk hbadk_ne
    have hk0_lt : k0 < m0 := Finset.mem_range.mp (Finset.mem_filter.mp hk0_mem).1
    have hk0_notsub : ¬ R k0 ⊆ A := (Finset.mem_filter.mp hk0_mem).2
    have hk0_pos : 0 < k0 := by
      by_contra h0
      have hk00 : k0 = 0 := by omega
      rw [hk00] at hk0_notsub
      exact hk0_notsub (by simpa [R] using Finset.singleton_subset_iff.mpr hvA)
    have hprev_sub : R (k0 - 1) ⊆ A := by
      by_contra hns
      have hmem : k0 - 1 ∈ badk :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hns⟩
      have hle := Finset.min'_le badk (k0 - 1) hmem
      omega
    obtain ⟨b, hb_Rk0, hb_notA⟩ := Finset.not_subset.mp hk0_notsub
    have hb_step : b ∈ R ((k0 - 1) + 1) := by rwa [show (k0 - 1) + 1 = k0 by omega]
    simp only [R, Function.iterate_succ_apply', step, Finset.mem_union, Finset.mem_filter] at hb_step
    rcases hb_step with hb_prev | ⟨hbS, a, ha_prev, hab⟩
    · exact False.elim (hb_notA (hprev_sub hb_prev))
    · have hbw : b ≠ w := by
        intro heq; subst heq
        have hmono_k : ∀ t, R k0 ⊆ R (k0 + t) := by
          intro t; induction t with
          | zero => exact Subset.rfl
          | succ t iht => exact iht.trans (hR_mono (k0 + t))
        have hsub_prev : R k0 ⊆ R (m0 - 1) := by
          rw [show m0 - 1 = k0 + ((m0 - 1) - k0) by omega]; exact hmono_k ((m0 - 1) - k0)
        exact hwnot (hsub_prev hb_Rk0)
      exact ⟨a, hprev_sub ha_prev, b, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hbw, hbS⟩, hb_notA⟩, hab⟩

private lemma crit4_not_deg_eq_3 {d : ℕ} {Q : Finset (Space d)}
    (hcrit : IsCrit Q 4) (hcard : 5 ≤ Q.card)
    (hdeg3 : ∀ x ∈ Q, (Q.filter (fun y => dist x y = 1)).card = 3) : False := by
  obtain ⟨v, hvQ⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
  let Nv : Finset (Space d) := Q.filter (fun y => dist v y = 1)
  have hNv_card : Nv.card = 3 := hdeg3 v hvQ
  have hNv_not_cl : ∃ x ∈ Nv, ∃ y ∈ Nv, x ≠ y ∧ dist x y ≠ 1 := by
    by_contra hall; push Not at hall
    let K4 : Finset (Space d) := insert v Nv
    have hv_notNv : v ∉ Nv := fun h => by have := (Finset.mem_filter.mp h).2; simp at this
    have hK4_sub : K4 ⊆ Q := Finset.insert_subset_iff.mpr ⟨hvQ, Finset.filter_subset _ _⟩
    have hK4_card : K4.card = 4 := by rw [Finset.card_insert_of_notMem hv_notNv, hNv_card]
    have hK4_ss : K4 ⊂ Q := Finset.ssubset_iff_subset_ne.mpr ⟨hK4_sub, fun heq => by rw [heq] at hK4_card; omega⟩
    obtain ⟨c, hc⟩ := hcrit.2.2 K4 hK4_ss
    have hK4_cl : ∀ a ∈ K4, ∀ b ∈ K4, a ≠ b → dist a b = 1 := by
      intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | haN <;> rcases Finset.mem_insert.mp hb with rfl | hbN
      · exact False.elim (hab rfl)
      · exact (Finset.mem_filter.mp hbN).2
      · rw [dist_comm]; exact (Finset.mem_filter.mp haN).2
      · exact hall a haN b hbN hab
    have hinj : Function.Injective c := by
      intro a b heq; by_contra hne
      exact hc a b (hK4_cl a.1 a.2 b.1 b.2 (fun h => hne (Subtype.ext h))) heq
    have hle := Fintype.card_le_of_injective c hinj
    simp only [Fintype.card_coe, Fintype.card_fin, hK4_card] at hle; omega
  obtain ⟨x, hxN, y, hyN, hxy, hxy_ne1⟩ := hNv_not_cl
  have hxQ : x ∈ Q := (Finset.mem_filter.mp hxN).1
  have hyQ : y ∈ Q := (Finset.mem_filter.mp hyN).1
  have hdvx : dist v x = 1 := (Finset.mem_filter.mp hxN).2
  have hdvy : dist v y = 1 := (Finset.mem_filter.mp hyN).2
  have hvx : v ≠ x := fun h => by rw [h] at hdvx; simp at hdvx
  have hvy : v ≠ y := fun h => by rw [h] at hdvy; simp at hdvy
  let H : Finset (Space d) := (Q.erase x).erase y
  have hvH : v ∈ H := Finset.mem_erase.mpr ⟨hvy, Finset.mem_erase.mpr ⟨hvx, hvQ⟩⟩
  have hH_sub : H ⊆ Q := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hpeel : ∀ n : ℕ, ∀ S ⊆ H, S.card = n → v ∈ S →
      (∀ A ⊆ S, v ∈ A → A ⊂ S → ∃ a ∈ A, ∃ b ∈ S \ A, dist a b = 1) →
      ∀ c : Space d → Fin 3,
        (∀ a ∈ Q \ S, ∀ b ∈ Q \ S, dist a b = 1 → c a ≠ c b) →
        c x = c y → SubColorable Q 3 := by
    intro n; induction n with
    | zero => intro S _ hS0 hvS _ _ _ _; have := Finset.card_pos.mpr ⟨v, hvS⟩; omega
    | succ m ih =>
      intro S hSH hSc hvS hconn c hc hcxcy
      by_cases hm0 : m = 0
      · have hSv : S = {v} := by
          apply Finset.eq_singleton_iff_unique_mem.mpr
          refine ⟨hvS, fun z hz => ?_⟩
          have h1 : S.card = 1 := by omega
          obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
          have hvu : v = u := Finset.mem_singleton.mp (hu ▸ hvS)
          have hzu : z = u := Finset.mem_singleton.mp (hu ▸ hz)
          exact hzu.trans hvu.symm
        let used : Finset (Fin 3) := (Nv.erase y).image c
        have hused_le : used.card ≤ 2 := by
          calc used.card ≤ (Nv.erase y).card := Finset.card_image_le
            _ = 2 := by rw [Finset.card_erase_of_mem hyN, hNv_card]
        have hlt : used.card < (Finset.univ : Finset (Fin 3)).card := by simp; omega
        obtain ⟨col, -, hcol⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        apply (subColorable_iff_ext (by omega)).mpr
        refine ⟨fun z => if z = v then col else c z, ?_⟩
        intro a ha b hb hab
        have hcol_ne : ∀ u ∈ Nv, c u ≠ col := by
          intro u hu heq
          apply hcol
          by_cases huy : u = y
          · rw [← heq, huy, ← hcxcy]
            exact Finset.mem_image_of_mem c (Finset.mem_erase.mpr ⟨hxy, hxN⟩)
          · rw [← heq]
            exact Finset.mem_image_of_mem c (Finset.mem_erase.mpr ⟨huy, hu⟩)
        by_cases hav : a = v <;> by_cases hbv : b = v
        · rw [hav, hbv] at hab; simp at hab
        · subst hav; simp only [ite_true, if_neg hbv]
          exact (hcol_ne b (Finset.mem_filter.mpr ⟨hb, hab⟩)).symm
        · subst hbv; simp only [if_neg hav, ite_true]
          exact hcol_ne a (Finset.mem_filter.mpr ⟨ha, by rw [dist_comm]; exact hab⟩)
        · simp only [if_neg hav, if_neg hbv]
          exact hc a (Finset.mem_sdiff.mpr ⟨ha, by rw [hSv]; simp [hav]⟩)
            b (Finset.mem_sdiff.mpr ⟨hb, by rw [hSv]; simp [hbv]⟩) hab
      · obtain ⟨w, hwS, hwv, hconn'⟩ := exists_greedy_peel_finset S v hvS (by omega) hconn
        let S' : Finset (Space d) := S.erase w
        have hvS' : v ∈ S' := Finset.mem_erase.mpr ⟨hwv.symm, hvS⟩
        have hS'sub : S' ⊆ H := (Finset.erase_subset _ _).trans hSH
        have hS'card : S'.card = m := by rw [Finset.card_erase_of_mem hwS, hSc]; omega
        have hw_has_nb : ∃ u ∈ S', dist w u = 1 := by
          have hS'ss : S' ⊂ S := Finset.erase_ssubset hwS
          obtain ⟨a, ha, b, hb, hab⟩ := hconn S' (Finset.erase_subset _ _) hvS' hS'ss
          have hbw : b = w := by
            have hbS := (Finset.mem_sdiff.mp hb).1
            have hbnot := (Finset.mem_sdiff.mp hb).2
            by_contra hne; exact hbnot (Finset.mem_erase.mpr ⟨hne, hbS⟩)
          exact ⟨a, ha, by rw [dist_comm, ← hbw]; exact hab⟩
        obtain ⟨u, huS', hdwu⟩ := hw_has_nb
        have hwQ : w ∈ Q := hH_sub (hSH hwS)
        have huQ : u ∈ Q := hH_sub (hS'sub huS')
        let Nw_out : Finset (Space d) := (Q \ S).filter (fun z => dist w z = 1)
        have hNw_sub : Nw_out ⊆ (Q.filter (fun z => dist w z = 1)).erase u := by
          intro z hz
          have hz1 := Finset.mem_filter.mp hz
          have hzQ := (Finset.mem_sdiff.mp hz1.1).1
          have hznotS := (Finset.mem_sdiff.mp hz1.1).2
          have hzu : z ≠ u := fun h => hznotS (h ▸ Finset.mem_of_mem_erase huS')
          exact Finset.mem_erase.mpr ⟨hzu, Finset.mem_filter.mpr ⟨hzQ, hz1.2⟩⟩
        have hNw_le : Nw_out.card ≤ 2 := by
          have hu_in : u ∈ Q.filter (fun z => dist w z = 1) := Finset.mem_filter.mpr ⟨huQ, hdwu⟩
          calc Nw_out.card ≤ ((Q.filter (fun z => dist w z = 1)).erase u).card := Finset.card_le_card hNw_sub
            _ = 2 := by rw [Finset.card_erase_of_mem hu_in, hdeg3 w hwQ]
        let used : Finset (Fin 3) := Nw_out.image c
        have hlt : used.card < (Finset.univ : Finset (Fin 3)).card := by
          have := Finset.card_image_le (f := c) (s := Nw_out); dsimp only [used]; simp; omega
        obtain ⟨col, -, hcol⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        let c' : Space d → Fin 3 := fun z => if z = w then col else c z
        have hwx : w ≠ x := fun heq => by
          have h1 := hSH (heq ▸ hwS); simp only [H, Finset.mem_erase] at h1; exact h1.2.1 rfl
        have hwy : w ≠ y := fun heq => by
          have h1 := hSH (heq ▸ hwS); simp only [H, Finset.mem_erase] at h1; exact h1.1 rfl
        have hc'xy : c' x = c' y := by simp only [c', if_neg hwx.symm, if_neg hwy.symm, hcxcy]
        have hc'_ok : ∀ a ∈ Q \ S', ∀ b ∈ Q \ S', dist a b = 1 → c' a ≠ c' b := by
          intro a ha b hb hab
          have haQ := (Finset.mem_sdiff.mp ha).1
          have hbQ := (Finset.mem_sdiff.mp hb).1
          have ha_notS' := (Finset.mem_sdiff.mp ha).2
          have hb_notS' := (Finset.mem_sdiff.mp hb).2
          by_cases haw : a = w <;> by_cases hbw : b = w
          · rw [haw, hbw] at hab; simp at hab
          · subst haw; simp only [c', ite_true, if_neg hbw]
            have hb_notS : b ∉ S := fun hbS => hb_notS' (Finset.mem_erase.mpr ⟨hbw, hbS⟩)
            intro heq; apply hcol; rw [heq]
            exact Finset.mem_image_of_mem c (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hbQ, hb_notS⟩, hab⟩)
          · subst hbw; simp only [c', if_neg haw, ite_true]
            have ha_notS : a ∉ S := fun haS => ha_notS' (Finset.mem_erase.mpr ⟨haw, haS⟩)
            intro heq; apply hcol; rw [← heq]
            exact Finset.mem_image_of_mem c (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨haQ, ha_notS⟩, by rw [dist_comm]; exact hab⟩)
          · simp only [c', if_neg haw, if_neg hbw]
            have ha_notS : a ∉ S := fun haS => ha_notS' (Finset.mem_erase.mpr ⟨haw, haS⟩)
            have hb_notS : b ∉ S := fun hbS => hb_notS' (Finset.mem_erase.mpr ⟨hbw, hbS⟩)
            exact hc a (Finset.mem_sdiff.mpr ⟨haQ, ha_notS⟩) b (Finset.mem_sdiff.mpr ⟨hbQ, hb_notS⟩) hab
        exact ih S' hS'sub hS'card hvS' hconn' c' hc'_ok hc'xy
  by_cases hH_conn : ∀ A ⊆ H, v ∈ A → A ⊂ H → ∃ a ∈ A, ∃ b ∈ H \ A, dist a b = 1
  · apply hcrit.2.1
    refine hpeel H.card H Subset.rfl rfl hvH hH_conn (fun _ => 0) ?_ rfl
    intro a ha b hb hab
    exfalso
    have haQ := (Finset.mem_sdiff.mp ha).1; have haH := (Finset.mem_sdiff.mp ha).2
    have hbQ := (Finset.mem_sdiff.mp hb).1; have hbH := (Finset.mem_sdiff.mp hb).2
    have hax : a = x ∨ a = y := by
      by_contra h; push Not at h
      exact haH (Finset.mem_erase.mpr ⟨h.2, Finset.mem_erase.mpr ⟨h.1, haQ⟩⟩)
    have hbx : b = x ∨ b = y := by
      by_contra h; push Not at h
      exact hbH (Finset.mem_erase.mpr ⟨h.2, Finset.mem_erase.mpr ⟨h.1, hbQ⟩⟩)
    rcases hax with rfl | rfl <;> rcases hbx with rfl | rfl
    · simp at hab
    · exact hxy_ne1 hab
    · rw [dist_comm] at hab; exact hxy_ne1 hab
    · simp at hab
  · push Not at hH_conn
    obtain ⟨C, hCH, hvC, hCss, hnoCD⟩ := hH_conn
    let D : Finset (Space d) := H \ C
    have hD_ne : D.Nonempty := by
      obtain ⟨d0, hd0⟩ := Finset.exists_of_ssubset hCss
      exact ⟨d0, Finset.mem_sdiff.mpr hd0⟩
    let A : Finset (Space d) := insert x (insert y C)
    let B : Finset (Space d) := insert x (insert y D)
    have hx_notH : x ∉ H := fun h => by simp only [H, Finset.mem_erase] at h; exact h.2.1 rfl
    have hy_notH : y ∉ H := fun h => by simp only [H, Finset.mem_erase] at h; exact h.1 rfl
    have hA_sub : A ⊆ Q := Finset.insert_subset_iff.mpr ⟨hxQ, Finset.insert_subset_iff.mpr ⟨hyQ, hCH.trans hH_sub⟩⟩
    have hB_sub : B ⊆ Q := Finset.insert_subset_iff.mpr ⟨hxQ, Finset.insert_subset_iff.mpr ⟨hyQ, (Finset.sdiff_subset).trans hH_sub⟩⟩
    have hA_ss : A ⊂ Q := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hA_sub, fun heq => ?_⟩
      obtain ⟨d0, hd0⟩ := hD_ne
      have hd0H := (Finset.mem_sdiff.mp hd0).1
      have hd0notC := (Finset.mem_sdiff.mp hd0).2
      have hd0A : d0 ∈ A := heq.symm ▸ hH_sub hd0H
      rcases Finset.mem_insert.mp hd0A with rfl | h1
      · exact hx_notH hd0H
      · rcases Finset.mem_insert.mp h1 with rfl | h2
        · exact hy_notH hd0H
        · exact hd0notC h2
    have hB_ss : B ⊂ Q := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hB_sub, fun heq => ?_⟩
      have hvB : v ∈ B := heq.symm ▸ hvQ
      rcases Finset.mem_insert.mp hvB with h1 | h1
      · exact hvx h1
      · rcases Finset.mem_insert.mp h1 with h2 | h2
        · exact hvy h2
        · exact (Finset.mem_sdiff.mp h2).2 hvC
    have hglue : ∀ (cA cB : Space d → Fin 3),
        (∀ a ∈ A, ∀ b ∈ A, dist a b = 1 → cA a ≠ cA b) →
        (∀ a ∈ B, ∀ b ∈ B, dist a b = 1 → cB a ≠ cB b) →
        (cA x = cA y ↔ cB x = cB y) → False := by
      intro cA cB hcA hcB hiff
      have hperm : ∃ σ : Fin 3 → Fin 3, Function.Injective σ ∧ σ (cB x) = cA x ∧ σ (cB y) = cA y := by
        by_cases hAeq : cA x = cA y
        · have hBeq : cB x = cB y := hiff.mp hAeq
          let e : Fin 3 ≃ Fin 3 := Equiv.swap (cB x) (cA x)
          refine ⟨e, e.injective, Equiv.swap_apply_left _ _, ?_⟩
          rw [← hBeq, Equiv.swap_apply_left, hAeq]
        · have hBne : cB x ≠ cB y := fun h => hAeq (hiff.mpr h)
          let e1 : Fin 3 ≃ Fin 3 := Equiv.swap (cB x) (cA x)
          have h1x : e1 (cB x) = cA x := Equiv.swap_apply_left _ _
          have h1y_ne : e1 (cB y) ≠ cA x := by rw [← h1x]; exact fun h => hBne (e1.injective h.symm)
          let e2 : Fin 3 ≃ Fin 3 := Equiv.swap (e1 (cB y)) (cA y)
          refine ⟨fun i => e2 (e1 i), e2.injective.comp e1.injective, ?_, ?_⟩
          · dsimp only; rw [h1x]; exact Equiv.swap_apply_of_ne_of_ne h1y_ne.symm hAeq
          · exact Equiv.swap_apply_left _ _
      obtain ⟨σ, hσ_inj, hσx, hσy⟩ := hperm
      apply hcrit.2.1
      apply (subColorable_iff_ext (by omega)).mpr
      refine ⟨fun z => if z ∈ A then cA z else σ (cB z), ?_⟩
      intro a ha b hb hab
      have hmem : ∀ z ∈ Q, z ∈ A ∨ z ∈ D := by
        intro z hz
        by_cases hzx : z = x; · exact Or.inl (by rw [hzx]; exact Finset.mem_insert_self _ _)
        by_cases hzy : z = y; · exact Or.inl (by rw [hzy]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        have hzH : z ∈ H := Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzx, hz⟩⟩
        by_cases hzC : z ∈ C
        · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hzC))
        · exact Or.inr (Finset.mem_sdiff.mpr ⟨hzH, hzC⟩)
      by_cases haA : a ∈ A <;> by_cases hbA : b ∈ A
      · simp only [if_pos haA, if_pos hbA]; exact hcA a haA b hbA hab
      · simp only [if_pos haA, if_neg hbA]
        have hbD : b ∈ D := (hmem b hb).resolve_left hbA
        have hbB : b ∈ B := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hbD)
        rcases Finset.mem_insert.mp haA with rfl | h1
        · rw [← hσx]; exact fun h => hcB a (Finset.mem_insert_self _ _) b hbB hab (hσ_inj h)
        · rcases Finset.mem_insert.mp h1 with rfl | haC
          · rw [← hσy]; exact fun h => hcB a (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) b hbB hab (hσ_inj h)
          · exact False.elim (hnoCD a haC b hbD hab)
      · simp only [if_neg haA, if_pos hbA]
        have haD : a ∈ D := (hmem a ha).resolve_left haA
        have haB : a ∈ B := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem haD)
        rcases Finset.mem_insert.mp hbA with rfl | h1
        · rw [← hσx]; exact fun h => hcB a haB b (Finset.mem_insert_self _ _) hab (hσ_inj h)
        · rcases Finset.mem_insert.mp h1 with rfl | hbC
          · rw [← hσy]; exact fun h => hcB a haB b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hab (hσ_inj h)
          · exact False.elim (hnoCD b hbC a haD (by rw [dist_comm]; exact hab))
      · simp only [if_neg haA, if_neg hbA]
        have haB : a ∈ B := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((hmem a ha).resolve_left haA))
        have hbB : b ∈ B := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((hmem b hb).resolve_left hbA))
        exact fun h => hcB a haB b hbB hab (hσ_inj h)
    obtain ⟨cA, hcA⟩ := (subColorable_iff_ext (by omega)).mp (hcrit.2.2 A hA_ss)
    obtain ⟨cB, hcB⟩ := (subColorable_iff_ext (by omega)).mp (hcrit.2.2 B hB_ss)
    have hrecol_A : ∀ u w : Space d, ({u, w} : Finset (Space d)) = {x, y} → u ≠ w →
        (C.filter (fun z => dist u z = 1)).card = 1 →
        (∃ c1 : Space d → Fin 3, (∀ a ∈ A, ∀ b ∈ A, dist a b = 1 → c1 a ≠ c1 b) ∧ c1 x = c1 y) ∧
        (∃ c2 : Space d → Fin 3, (∀ a ∈ A, ∀ b ∈ A, dist a b = 1 → c2 a ≠ c2 b) ∧ c2 x ≠ c2 y) := by
      intro u w huw hne hcard1
      have hu_mem : u = x ∨ u = y := by
        have h : u ∈ ({x, y} : Finset (Space d)) := huw ▸ Finset.mem_insert_self u {w}; simpa using h
      have hw_mem : w = x ∨ w = y := by
        have h : w ∈ ({x, y} : Finset (Space d)) := huw ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w); simpa using h
      have hduv : dist u v = 1 := by
        rcases hu_mem with rfl | rfl <;> rw [dist_comm] <;> assumption
      have hdwv : dist w v = 1 := by
        rcases hw_mem with rfl | rfl <;> rw [dist_comm] <;> assumption
      have hduw : dist u w ≠ 1 := by
        rcases hu_mem with rfl | rfl <;> rcases hw_mem with rfl | rfl
        · exact False.elim (hne rfl)
        · exact hxy_ne1
        · rw [dist_comm]; exact hxy_ne1
        · exact False.elim (hne rfl)
      have hv_in : v ∈ C.filter (fun z => dist u z = 1) := Finset.mem_filter.mpr ⟨hvC, hduv⟩
      have hfilt_eq : C.filter (fun z => dist u z = 1) = {v} := by
        obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcard1
        have hvq : v = q := Finset.mem_singleton.mp (hq ▸ hv_in)
        rw [hq, hvq]
      have hu_only_v : ∀ z ∈ A, dist u z = 1 → z = v := by
        intro z hz hduz
        rcases Finset.mem_insert.mp hz with rfl | h1
        · rcases hu_mem with rfl | rfl
          · simp at hduz
          · rw [dist_comm] at hduz; exact False.elim (hxy_ne1 hduz)
        · rcases Finset.mem_insert.mp h1 with rfl | hzC
          · rcases hu_mem with rfl | rfl
            · exact False.elim (hxy_ne1 hduz)
            · simp at hduz
          · exact Finset.mem_singleton.mp (hfilt_eq ▸ Finset.mem_filter.mpr ⟨hzC, hduz⟩)
      have hwA : w ∈ A := by
        rcases hw_mem with rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have hvA : v ∈ A := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvC)
      have hcwv : cA w ≠ cA v := hcA w hwA v hvA hdwv
      have hthird : ∃ col : Fin 3, col ≠ cA v ∧ col ≠ cA w := by
        have hlt : ({cA v, cA w} : Finset (Fin 3)).card < (Finset.univ : Finset (Fin 3)).card := by
          have := Finset.card_le_two (a := cA v) (b := cA w); simp; omega
        obtain ⟨col, -, hcol⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        exact ⟨col, fun h => hcol (by simp [h]), fun h => hcol (by simp [h])⟩
      obtain ⟨col, hcolv, hcolw⟩ := hthird
      have hvalid : ∀ cnew : Fin 3, cnew ≠ cA v →
          ∀ a ∈ A, ∀ b ∈ A, dist a b = 1 →
            (if a = u then cnew else cA a) ≠ (if b = u then cnew else cA b) := by
        intro cnew hcnew a ha b hb hab
        by_cases hau : a = u <;> by_cases hbu : b = u
        · rw [hau, hbu] at hab; simp at hab
        · subst hau; simp only [ite_true, if_neg hbu]; rw [hu_only_v b hb hab]; exact hcnew
        · subst hbu; simp only [if_neg hau, ite_true]
          rw [hu_only_v a ha (by rw [dist_comm]; exact hab)]; exact hcnew.symm
        · simp only [if_neg hau, if_neg hbu]; exact hcA a ha b hb hab
      refine ⟨⟨fun z => if z = u then cA w else cA z, hvalid (cA w) hcwv, ?_⟩,
              ⟨fun z => if z = u then col else cA z, hvalid col hcolv, ?_⟩⟩
      · rcases hu_mem with rfl | rfl <;> rcases hw_mem with rfl | rfl
        · exact False.elim (hne rfl)
        · simp [hne.symm]
        · simp [hne.symm]
        · exact False.elim (hne rfl)
      · rcases hu_mem with rfl | rfl <;> rcases hw_mem with rfl | rfl
        · exact False.elim (hne rfl)
        · simp [hne.symm, hcolw]
        · simp [hne.symm, hcolw.symm]
        · exact False.elim (hne rfl)
    have hdeg_split : ∀ u : Space d, u = x ∨ u = y →
        (C.filter (fun z => dist u z = 1)).card + (D.filter (fun z => dist u z = 1)).card = 3 := by
      intro u hu
      have huQ : u ∈ Q := by rcases hu with rfl | rfl <;> assumption
      have hdisj : Disjoint (C.filter (fun z => dist u z = 1)) (D.filter (fun z => dist u z = 1)) :=
        Finset.disjoint_filter_filter Finset.disjoint_sdiff
      rw [← Finset.card_union_of_disjoint hdisj]
      have heq : C.filter (fun z => dist u z = 1) ∪ D.filter (fun z => dist u z = 1) =
          Q.filter (fun z => dist u z = 1) := by
        ext z; simp only [Finset.mem_union, Finset.mem_filter, D, Finset.mem_sdiff]
        constructor
        · rintro (⟨hzC, hd⟩ | ⟨⟨hzH, _⟩, hd⟩)
          · exact ⟨hH_sub (hCH hzC), hd⟩
          · exact ⟨hH_sub hzH, hd⟩
        · rintro ⟨hzQ, hd⟩
          have hzx : z ≠ x := by
            intro h; subst h; rcases hu with rfl | rfl
            · simp at hd
            · rw [dist_comm] at hd; exact hxy_ne1 hd
          have hzy : z ≠ y := by
            intro h; subst h; rcases hu with rfl | rfl
            · exact hxy_ne1 hd
            · simp at hd
          have hzH : z ∈ H := Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzx, hzQ⟩⟩
          by_cases hzC : z ∈ C
          · exact Or.inl ⟨hzC, hd⟩
          · exact Or.inr ⟨⟨hzH, hzC⟩, hd⟩
      rw [heq]; exact hdeg3 u huQ
    have hCx_pos : 1 ≤ (C.filter (fun z => dist x z = 1)).card :=
      Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvC, by rw [dist_comm]; exact hdvx⟩⟩
    have hCy_pos : 1 ≤ (C.filter (fun z => dist y z = 1)).card :=
      Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvC, by rw [dist_comm]; exact hdvy⟩⟩
    by_cases hCx1 : (C.filter (fun z => dist x z = 1)).card = 1
    · obtain ⟨⟨c1, hc1, h1eq⟩, ⟨c2, hc2, h2ne⟩⟩ := hrecol_A x y rfl hxy hCx1
      by_cases hBeq : cB x = cB y
      · exact hglue c1 cB hc1 hcB (by simp [h1eq, hBeq])
      · exact hglue c2 cB hc2 hcB (by simp [h2ne, hBeq])
    by_cases hCy1 : (C.filter (fun z => dist y z = 1)).card = 1
    · obtain ⟨⟨c1, hc1, h1eq⟩, ⟨c2, hc2, h2ne⟩⟩ := hrecol_A y x (Finset.pair_comm y x) hxy.symm hCy1
      by_cases hBeq : cB x = cB y
      · exact hglue c1 cB hc1 hcB (by simp [h1eq, hBeq])
      · exact hglue c2 cB hc2 hcB (by simp [h2ne, hBeq])
    · have hDx_le1 : (D.filter (fun z => dist x z = 1)).card ≤ 1 := by
        have := hdeg_split x (Or.inl rfl); omega
      have hDy_le1 : (D.filter (fun z => dist y z = 1)).card ≤ 1 := by
        have := hdeg_split y (Or.inr rfl); omega
      let fx : Finset (Fin 3) := (D.filter (fun z => dist x z = 1)).image cB
      let fy : Finset (Fin 3) := (D.filter (fun z => dist y z = 1)).image cB
      have hfx_le1 : fx.card ≤ 1 := Finset.card_image_le.trans hDx_le1
      have hfy_le1 : fy.card ≤ 1 := Finset.card_image_le.trans hDy_le1
      have hB_ext : ∀ cx cy : Fin 3, cx ∉ fx → cy ∉ fy →
          ∀ a ∈ B, ∀ b ∈ B, dist a b = 1 →
            (if a = x then cx else if a = y then cy else cB a) ≠
            (if b = x then cx else if b = y then cy else cB b) := by
        intro cx cy hcx hcy a ha b hb hab
        have hmemB : ∀ z ∈ B, z ≠ x → z ≠ y → z ∈ D := fun z hz hzx hzy => by
          rcases Finset.mem_insert.mp hz with h1 | h1
          · exact False.elim (hzx h1)
          · rcases Finset.mem_insert.mp h1 with h2 | h2
            · exact False.elim (hzy h2)
            · exact h2
        by_cases hax : a = x <;> by_cases hbx : b = x
        · rw [hax, hbx] at hab; simp at hab
        · subst hax; simp only [ite_true, if_neg hbx]
          by_cases hby : b = y
          · subst hby; exact False.elim (hxy_ne1 hab)
          · simp only [if_neg hby]
            intro heq; apply hcx; rw [heq]
            exact Finset.mem_image_of_mem cB (Finset.mem_filter.mpr ⟨hmemB b hb hbx hby, hab⟩)
        · subst hbx; simp only [if_neg hax, ite_true]
          by_cases hay : a = y
          · subst hay; rw [dist_comm] at hab; exact False.elim (hxy_ne1 hab)
          · simp only [if_neg hay]
            intro heq; apply hcx; rw [← heq]
            exact Finset.mem_image_of_mem cB (Finset.mem_filter.mpr ⟨hmemB a ha hax hay, by rw [dist_comm]; exact hab⟩)
        · simp only [if_neg hax, if_neg hbx]
          by_cases hay : a = y <;> by_cases hby : b = y
          · rw [hay, hby] at hab; simp at hab
          · subst hay; simp only [ite_true, if_neg hby]
            intro heq; apply hcy; rw [heq]
            exact Finset.mem_image_of_mem cB (Finset.mem_filter.mpr ⟨hmemB b hb hbx hby, hab⟩)
          · subst hby; simp only [if_neg hay, ite_true]
            intro heq; apply hcy; rw [← heq]
            exact Finset.mem_image_of_mem cB (Finset.mem_filter.mpr ⟨hmemB a ha hax hay, by rw [dist_comm]; exact hab⟩)
          · simp only [if_neg hay, if_neg hby]; exact hcB a ha b hb hab
      by_cases hAeq : cA x = cA y
      · have hlt : (fx ∪ fy).card < (Finset.univ : Finset (Fin 3)).card := by
          have := Finset.card_union_le fx fy; simp; omega
        obtain ⟨col, -, hcol⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        exact hglue cA (fun z => if z = x then col else if z = y then col else cB z) hcA
          (hB_ext col col (fun h => hcol (Finset.mem_union_left _ h)) (fun h => hcol (Finset.mem_union_right _ h)))
          (by simp [hAeq, hxy.symm])
      · have hlt1 : fx.card < (Finset.univ : Finset (Fin 3)).card := by simp; omega
        obtain ⟨cx, -, hcx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt1
        have hlt2 : (insert cx fy).card < (Finset.univ : Finset (Fin 3)).card := by
          have := Finset.card_insert_le cx fy; simp; omega
        obtain ⟨cy, -, hcy⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt2
        have hcxcy : cx ≠ cy := fun h => hcy (h ▸ Finset.mem_insert_self cx fy)
        have hcy_fy : cy ∉ fy := fun h => hcy (Finset.mem_insert_of_mem h)
        exact hglue cA (fun z => if z = x then cx else if z = y then cy else cB z) hcA
          (hB_ext cx cy hcx hcy_fy) (by simp [hAeq, hxy.symm, hcxcy])


-- =========================================================================
-- 4D SPHERICAL OBSTRUCTION: NO K_{3,3} ON S^3(r) (r^2 < 1/2)
-- =========================================================================

private lemma no_K33_sphere4 {r2 : ℝ} (hr2 : r2 < (1 : ℝ) / 2)
    {P R : Finset (Space 4)} (hP3 : P.card = 3) (hR3 : R.card = 3)
    (hnormP : ∀ p ∈ P, ‖p‖ ^ 2 = r2) (hnormR : ∀ r ∈ R, ‖r‖ ^ 2 = r2)
    (hjoin : ∀ p ∈ P, ∀ r ∈ R, dist p r = 1) : False := by
  have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
  have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨dP, dR, rP2, rR2, φP, φR, _, _, _, _, hdim4, hφPn, hφPd, hφRn, hφRd⟩ :=
    spherical_orthogonal_join_geometry P R hr2 hPne hRne hnormP hnormR hjoin
  have hle2 : ∀ (d0 : ℕ) (r0 : ℝ) (S : Finset (Space 4)) (φ : Space 4 → Space d0),
      d0 ≤ 1 → (∀ s ∈ S, ‖φ s‖ ^ 2 = r0) → (∀ s1 ∈ S, ∀ s2 ∈ S, dist (φ s1) (φ s2) = dist s1 s2) →
      S.card ≤ 2 := by
    intro d0 r0 S φ hd0 hφn hφd
    have hinj : Set.InjOn φ (S : Set (Space 4)) := fun x hx y hy hxy =>
      dist_eq_zero.mp (by rw [← hφd x hx y hy, hxy, dist_self])
    by_cases h0 : d0 = 0
    · subst h0
      have h1 := Finset.card_le_univ (S.image φ)
      have hc1 : Fintype.card (Space 0) = 1 := Fintype.card_unique
      rw [Finset.card_image_of_injOn hinj] at h1; omega
    · have h1 : d0 = 1 := by omega
      subst h1
      have hle := sphere1_card_le_two (X := S.image φ) (r2 := r0)
        (fun z hz => by rcases Finset.mem_image.mp hz with ⟨s, hs, rfl⟩; exact hφn s hs)
      rw [Finset.card_image_of_injOn hinj] at hle; exact hle
  by_cases hP1 : dP ≤ 1
  · have := hle2 dP rP2 P φP hP1 hφPn hφPd; omega
  · have hR1 : dR ≤ 1 := by omega
    have := hle2 dR rR2 R φR hR1 hφRn hφRd; omega

-- =========================================================================
-- SUB-REDUCTION HYPOTHESES (H1..H4, EACH < 1600 CHARS)
-- =========================================================================

def H1 : Prop :=
  ∀ (adj : Fin 8 → Fin 8 → Prop),
    (∀ i j, adj i j → adj j i) → (∀ i, ¬ adj i i) →
    (∀ i, 3 ≤ (Finset.univ.filter (fun j => adj i j)).card) →
    (∀ i, (Finset.univ.filter (fun j => adj i j)).card ≤ 5) →
    (∃ i, 4 ≤ (Finset.univ.filter (fun j => adj i j)).card) →
    (∀ a b c d : Fin 8, adj a b → adj a c → adj a d → adj b c → adj b d → adj c d → False) →
    (∀ a b : Fin 8, a ≠ b → (Finset.univ.filter (fun c => adj a c ∧ adj b c)).card ≤ 2) →
    (¬ ∃ c : Fin 8 → Fin 3, ∀ i j, adj i j → c i ≠ c j) →
    (∀ del : Fin 8, ∃ c : Fin 8 → Fin 3, ∀ i j, i ≠ del → j ≠ del → adj i j → c i ≠ c j) →
    (∃ v0 v1 v2 v3 v4 v6 : Fin 8,
      v0 ≠ v2 ∧ v1 ≠ v3 ∧ v4 ≠ v6 ∧
      adj v3 v4 ∧ adj v2 v3 ∧ adj v2 v4 ∧ adj v0 v3 ∧ adj v0 v4 ∧
      adj v1 v2 ∧ adj v1 v4 ∧ adj v0 v6 ∧ adj v3 v6 ∧ ¬ adj v0 v2) ∨
    (∃ p : Fin 8 ≃ Fin 8,
      (∀ q ∈ ([(0,5),(0,6),(0,7),(1,2),(1,3),(1,6),(1,7),(2,3),(2,5),(3,4),(3,5),(3,7),(4,5),(4,6)] : List (Fin 8 × Fin 8)),
        adj (p q.1) (p q.2)) ∧
      ¬ adj (p 1) (p 5) ∧ ¬ adj (p 4) (p 7) ∧ ¬ adj (p 0) (p 1) ∧ ¬ adj (p 2) (p 6))

def H2 : Prop :=
  ∀ (r2 : ℝ) (X A Q : Finset (Space 6)) (v : Fin 9 → Space 6),
    (1 : ℝ) / 3 ≤ r2 → r2 < (1 : ℝ) / 2 →
    A ⊆ X → Q ⊆ X → Disjoint A Q → A.card = 2 → Q.card = 9 →
    (∀ x ∈ X, ‖x‖ ^ 2 = r2) → (∀ x ∈ X, ∀ y ∈ X, dist x y ≤ 1) →
    (∀ x ∈ A, ∀ y ∈ A, x ≠ y → dist x y = 1) → (∀ a ∈ A, ∀ q ∈ Q, dist a q = 1) →
    Function.Injective v → (∀ i : Fin 9, v i ∈ Q) →
    (∀ i j : Fin 4, i ≠ j → dist (v ⟨i.1 + 1, by omega⟩) (v ⟨j.1 + 1, by omega⟩) = 1) →
    (∀ i : Fin 4, dist (v 0) (v ⟨i.1 + 5, by omega⟩) = 1 ∧ dist (v 0) (v ⟨i.1 + 1, by omega⟩) < 1) →
    (∀ i j : Fin 4, if i = j then dist (v ⟨i.1 + 5, by omega⟩) (v ⟨j.1 + 1, by omega⟩) < 1
      else dist (v ⟨i.1 + 5, by omega⟩) (v ⟨j.1 + 1, by omega⟩) = 1) →
    (¬ ∃ P R : Finset (Space 6), P.Nonempty ∧ R.Nonempty ∧ Disjoint P R ∧ P ∪ R = X ∧ ∀ p ∈ P, ∀ r ∈ R, dist p r = 1) →
    False

def H3 : Prop :=
  ∀ (r2 : ℝ) (X A Q : Finset (Space 6)) (v : Fin 9 → Space 6),
    (1 : ℝ) / 3 ≤ r2 → r2 < (1 : ℝ) / 2 →
    A ⊆ X → Q ⊆ X → Disjoint A Q → A.card = 2 → Q.card = 9 →
    (∀ x ∈ X, ‖x‖ ^ 2 = r2) → (∀ x ∈ X, ∀ y ∈ X, dist x y ≤ 1) →
    (∀ x ∈ A, ∀ y ∈ A, x ≠ y → dist x y = 1) → (∀ a ∈ A, ∀ q ∈ Q, dist a q = 1) →
    Function.Injective v → (∀ i : Fin 9, v i ∈ Q) →
    (∀ q ∈ ([(0,5),(0,6),(0,7),(0,8),(1,2),(1,3),(1,6),(1,7),(1,8),(2,3),(2,4),(2,5),(2,7),(2,8),(3,4),(3,5),(3,6),(3,8),(4,5),(4,6),(4,7),(5,8)] : List (Fin 9 × Fin 9)),
      dist (v q.1) (v q.2) = 1) →
    (∀ q ∈ ([(1,4),(1,5),(4,8),(6,7),(6,8),(5,7),(0,1),(0,2),(0,3),(0,4)] : List (Fin 9 × Fin 9)),
      dist (v q.1) (v q.2) < 1) →
    (¬ ∃ P R : Finset (Space 6), P.Nonempty ∧ R.Nonempty ∧ Disjoint P R ∧ P ∪ R = X ∧ ∀ p ∈ P, ∀ r ∈ R, dist p r = 1) →
    False

def H4 : Prop :=
  ∀ (rQ2 : ℝ) (Q : Finset (Space 4)),
    0 ≤ rQ2 → rQ2 < (1 : ℝ) / 2 → Q.card = 9 →
    (∀ x ∈ Q, ‖x‖ ^ 2 = rQ2) → (∀ x ∈ Q, ∀ y ∈ Q, dist x y ≤ 1) →
    (¬ ∃ c : Space 4 → Fin 4, ∀ x ∈ Q, ∀ y ∈ Q, dist x y = 1 → c x ≠ c y) →
    (∀ Q' ⊂ Q, ∃ c : Space 4 → Fin 4, ∀ x ∈ Q', ∀ y ∈ Q', dist x y = 1 → c x ≠ c y) →
    (¬ ∃ P R : Finset (Space 4), P.Nonempty ∧ R.Nonempty ∧ Disjoint P R ∧ P ∪ R = Q ∧ ∀ p ∈ P, ∀ r ∈ R, dist p r = 1) →
    (¬ ∃ P R : Finset (Space 4), P ⊆ Q ∧ R ⊆ Q ∧ P.card = 3 ∧ R.card = 3 ∧ ∀ p ∈ P, ∀ r ∈ R, dist p r = 1) →
    (¬ ∃ u : Space 4, u ∈ Q ∧ ∃ P R : Finset (Space 4), P ⊆ Q ∧ R ⊆ Q ∧ P.card = 2 ∧ R.card = 3 ∧
      (∀ p ∈ P, dist u p = 1) ∧ (∀ r ∈ R, dist u r = 1) ∧ ∀ p ∈ P, ∀ r ∈ R, dist p r = 1) →
    (¬ ∃ (u : Space 4) (g : Fin 6 → Space 4), u ∈ Q ∧ Function.Injective g ∧ (∀ i, g i ∈ Q ∧ dist u (g i) = 1) ∧
      (∀ q ∈ ([(3,4),(2,3),(2,4),(0,3),(0,4),(1,2),(1,4),(0,5),(3,5)] : List (Fin 6 × Fin 6)), dist (g q.1) (g q.2) = 1) ∧
      dist (g 0) (g 2) < 1) →
    (¬ ∃ v : Fin 9 → Space 4, Function.Injective v ∧ (∀ i : Fin 9, v i ∈ Q) ∧
      (∀ i j : Fin 4, i ≠ j → dist (v ⟨i.1 + 1, by omega⟩) (v ⟨j.1 + 1, by omega⟩) = 1) ∧
      (∀ i : Fin 4, dist (v 0) (v ⟨i.1 + 5, by omega⟩) = 1 ∧ dist (v 0) (v ⟨i.1 + 1, by omega⟩) < 1) ∧
      (∀ i j : Fin 4, if i = j then dist (v ⟨i.1 + 5, by omega⟩) (v ⟨j.1 + 1, by omega⟩) < 1
        else dist (v ⟨i.1 + 5, by omega⟩) (v ⟨j.1 + 1, by omega⟩) = 1)) →
    (¬ ∃ v : Fin 9 → Space 4, Function.Injective v ∧ (∀ i : Fin 9, v i ∈ Q) ∧
      (∀ q ∈ ([(0,5),(0,6),(0,7),(0,8),(1,2),(1,3),(1,6),(1,7),(1,8),(2,3),(2,4),(2,5),(2,7),(2,8),(3,4),(3,5),(3,6),(3,8),(4,5),(4,6),(4,7),(5,8)] : List (Fin 9 × Fin 9)),
        dist (v q.1) (v q.2) = 1) ∧
      (∀ q ∈ ([(1,4),(1,5),(4,8),(6,7),(6,8),(5,7),(0,1),(0,2),(0,3),(0,4)] : List (Fin 9 × Fin 9)),
        dist (v q.1) (v q.2) < 1)) →
    False

-- =========================================================================
-- MAIN SUB-REDUCTION THEOREM
-- =========================================================================

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4
  constructor
  · -- CONJUNCT 1: K_3 * Q_8 -> False (proved modulo H1!)
    intro r2 X A Q hr2_third hr2_lt hAX hQX hdisj hA3 hQ8 hnorm hdiam hAcl hAQ hQnot3 hQcrit hQnojoin hXnojoin
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    have hQne : Q.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨dA, dQ, rA2, rQ2, φA, φQ, hrA0, hrAle, hrQ0, hrQle, hdim6, hφAn, hφAd, hφQn, hφQd⟩ :=
      spherical_orthogonal_join_geometry A Q hr2_lt hAne hQne
        (fun a ha => hnorm a (hAX ha)) (fun q hq => hnorm q (hQX hq)) hAQ
    have hφA_inj : Set.InjOn φA (A : Set (Space 6)) := fun x hx y hy hxy =>
      dist_eq_zero.mp (by rw [← hφAd x hx y hy, hxy, dist_self])
    have hdA_ge2 : 2 ≤ dA := by
      by_contra hlt
      by_cases h0 : dA = 0
      · subst h0
        have h1' := Finset.card_le_univ (A.image φA)
        have hc1 : Fintype.card (Space 0) = 1 := Fintype.card_unique
        rw [Finset.card_image_of_injOn hφA_inj, hA3] at h1'; omega
      · have h1' : dA = 1 := by omega
        subst h1'
        have hle := sphere1_card_le_two (X := A.image φA) (r2 := rA2)
          (fun z hz => by rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩; exact hφAn a ha)
        rw [Finset.card_image_of_injOn hφA_inj, hA3] at hle; omega
    have hdQ_le3 : dQ ≤ 3 := by omega
    let ψ : Space 6 → Space 3 := fun q => embedDim (d2 := 3) (φQ q)
    have hψ_norm : ∀ q ∈ Q, ‖ψ q‖ ^ 2 = rQ2 := fun q hq => by
      dsimp only [ψ]; rw [embedDim_norm_sq hdQ_le3]; exact hφQn q hq
    have hψ_dist : ∀ q1 ∈ Q, ∀ q2 ∈ Q, dist (ψ q1) (ψ q2) = dist q1 q2 := fun q1 hq1 q2 hq2 => by
      dsimp only [ψ]; rw [embedDim_dist hdQ_le3]; exact hφQd q1 hq1 q2 hq2
    have hrQ_lt : rQ2 < (1 : ℝ) / 2 := by linarith only [hrQle, hr2_lt]
    have hcritQ : IsCrit Q 4 :=
      ⟨by omega, fun h => hQnot3 ((subColorable_iff_ext (by omega)).mp h),
       fun Q' hss => (subColorable_iff_ext (by omega)).mpr (hQcrit Q' hss)⟩
    have hdeg_ge3 : ∀ x ∈ Q, 3 ≤ (Q.filter (fun y => dist x y = 1)).card := crit_deg_ge (by omega) hcritQ
    have hnoK23 : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y →
        (Q.filter (fun z => dist x z = 1 ∧ dist y z = 1)).card ≤ 2 := by
      intro x hx y hy hxy
      by_contra hgt
      have hge3 : 3 ≤ (Q.filter (fun z => dist x z = 1 ∧ dist y z = 1)).card := by omega
      obtain ⟨S3, hS3sub, hS3card⟩ := Finset.exists_subset_card_eq hge3
      obtain ⟨z1, z2, z3, h12, h13, h23, hS3eq⟩ := Finset.card_eq_three.mp hS3card
      have hz1 : z1 ∈ Q ∧ dist x z1 = 1 ∧ dist y z1 = 1 := Finset.mem_filter.mp (hS3sub (hS3eq ▸ by simp))
      have hz2 : z2 ∈ Q ∧ dist x z2 = 1 ∧ dist y z2 = 1 := Finset.mem_filter.mp (hS3sub (hS3eq ▸ by simp))
      have hz3 : z3 ∈ Q ∧ dist x z3 = 1 ∧ dist y z3 = 1 := Finset.mem_filter.mp (hS3sub (hS3eq ▸ by simp))
      have hψ_inj : ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → ψ a ≠ ψ b := fun a ha b hb hab heq =>
        hab (dist_eq_zero.mp (by rw [← hψ_dist a ha b hb, heq, dist_self]))
      exact no_K23_sphere3 hrQ_lt (hψ_inj x hx y hy hxy) (hψ_inj z1 hz1.1 z2 hz2.1 h12)
        (hψ_inj z1 hz1.1 z3 hz3.1 h13) (hψ_inj z2 hz2.1 z3 hz3.1 h23)
        (hψ_norm x hx) (hψ_norm y hy) (hψ_norm z1 hz1.1) (hψ_norm z2 hz2.1) (hψ_norm z3 hz3.1)
        (by rw [hψ_dist x hx z1 hz1.1]; exact hz1.2.1) (by rw [hψ_dist x hx z2 hz2.1]; exact hz2.2.1)
        (by rw [hψ_dist x hx z3 hz3.1]; exact hz3.2.1) (by rw [hψ_dist y hy z1 hz1.1]; exact hz1.2.2)
        (by rw [hψ_dist y hy z2 hz2.1]; exact hz2.2.2) (by rw [hψ_dist y hy z3 hz3.1]; exact hz3.2.2)
    have hnoK4 : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, ∀ d ∈ Q,
        dist a b = 1 → dist a c = 1 → dist a d = 1 → dist b c = 1 → dist b d = 1 → dist c d = 1 → False := by
      intro a ha b hb c hc d hd hab hac had hbc hbd hcd
      let K : Finset (Space 6) := {a, b, c, d}
      have hne : ∀ u v : Space 6, dist u v = 1 → u ≠ v := fun u v h heq => by rw [heq] at h; simp at h
      have hKsub : K ⊆ Q := by
        intro z hz; simp only [K, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> assumption
      have hKcard : K.card = 4 := by
        have h1' := hne a b hab; have h2' := hne a c hac; have h3' := hne a d had
        have h4' := hne b c hbc; have h5' := hne b d hbd; have h6' := hne c d hcd
        simp only [K, Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton,
          Finset.card_singleton, h1', h2', h3', h4', h5', h6', or_self, not_false_eq_true]
      have hKss : K ⊂ Q := Finset.ssubset_iff_subset_ne.mpr ⟨hKsub, fun heq => by rw [heq] at hKcard; omega⟩
      obtain ⟨col, hcol⟩ := hQcrit K hKss
      have hcol_ne : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → col u ≠ col v := by
        intro u hu v hv huv
        have hu' := hu; have hv' := hv
        simp only [K, Finset.mem_insert, Finset.mem_singleton] at hu' hv'
        rcases hu' with rfl | rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl | rfl
        · exact False.elim (huv rfl)
        · exact hcol _ hu _ hv hab
        · exact hcol _ hu _ hv hac
        · exact hcol _ hu _ hv had
        · exact hcol _ hu _ hv (by rw [dist_comm]; exact hab)
        · exact False.elim (huv rfl)
        · exact hcol _ hu _ hv hbc
        · exact hcol _ hu _ hv hbd
        · exact hcol _ hu _ hv (by rw [dist_comm]; exact hac)
        · exact hcol _ hu _ hv (by rw [dist_comm]; exact hbc)
        · exact False.elim (huv rfl)
        · exact hcol _ hu _ hv hcd
        · exact hcol _ hu _ hv (by rw [dist_comm]; exact had)
        · exact hcol _ hu _ hv (by rw [dist_comm]; exact hbd)
        · exact hcol _ hu _ hv (by rw [dist_comm]; exact hcd)
        · exact False.elim (huv rfl)
      have hinj : Function.Injective (fun x : K => col x.1) := fun x y h => by
        by_contra hne'; exact hcol_ne x.1 x.2 y.1 y.2 (fun h0 => hne' (Subtype.ext h0)) h
      have hle := Fintype.card_le_of_injective _ hinj
      simp only [Fintype.card_coe, Fintype.card_fin, hKcard] at hle; omega
    have hdeg_le5 : ∀ x ∈ Q, (Q.filter (fun y => dist x y = 1)).card ≤ 5 := by
      intro x hx
      let Nx := Q.filter (fun y => dist x y = 1)
      have hNx_sub : Nx ⊆ Q.erase x := fun y hy => by
        have hy1 := Finset.mem_filter.mp hy
        exact Finset.mem_erase.mpr ⟨fun h => by rw [h] at hy1; simp at hy1, hy1.1⟩
      have hNx_le7 : Nx.card ≤ 7 := by
        have := Finset.card_le_card hNx_sub; rw [Finset.card_erase_of_mem hx, hQ8] at this; exact this
      by_contra hgt
      change ¬ Nx.card ≤ 5 at hgt
      by_cases h7 : Nx.card = 7
      · have hEq : Nx = Q.erase x :=
          Finset.eq_of_subset_of_card_le hNx_sub (by rw [Finset.card_erase_of_mem hx, hQ8, h7])
        apply hQnojoin
        refine ⟨{x}, Nx, Finset.singleton_nonempty x, Finset.card_pos.mp (by omega), ?_, ?_, ?_⟩
        · rw [hEq]; simp
        · rw [hEq, Finset.singleton_union, Finset.insert_erase hx]
        · intro a ha b hb; rw [Finset.mem_singleton.mp ha]; exact (Finset.mem_filter.mp hb).2
      · have h6 : Nx.card = 6 := by omega
        have hrem_card : ((Q.erase x) \ Nx).card = 1 := by
          have h1' := Finset.card_sdiff_add_card_eq_card hNx_sub
          rw [Finset.card_erase_of_mem hx, hQ8, h6] at h1'; omega
        obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hrem_card
        have hw_mem : w ∈ (Q.erase x) \ Nx := hw_eq ▸ Finset.mem_singleton_self w
        have hwQ : w ∈ Q := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hw_mem).1
        have hwx : w ≠ x := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw_mem).1).1
        have hw_notNx : w ∉ Nx := (Finset.mem_sdiff.mp hw_mem).2
        have hdw_sub : Q.filter (fun z => dist w z = 1) ⊆ Q.filter (fun z => dist x z = 1 ∧ dist w z = 1) := by
          intro z hz
          have hz1 := Finset.mem_filter.mp hz
          refine Finset.mem_filter.mpr ⟨hz1.1, ?_, hz1.2⟩
          have hzx : z ≠ x := by
            intro heq; subst heq; apply hw_notNx
            exact Finset.mem_filter.mpr ⟨hwQ, by rw [dist_comm]; exact hz1.2⟩
          have hzw : z ≠ w := fun heq => by rw [heq] at hz1; simp at hz1
          have hz_er : z ∈ Q.erase x := Finset.mem_erase.mpr ⟨hzx, hz1.1⟩
          by_contra hnot
          have hz_sdiff : z ∈ (Q.erase x) \ Nx := Finset.mem_sdiff.mpr ⟨hz_er, fun h => hnot (Finset.mem_filter.mp h).2⟩
          exact hzw (Finset.mem_singleton.mp (hw_eq ▸ hz_sdiff))
        have hle2 := (Finset.card_le_card hdw_sub).trans (hnoK23 x hx w hwQ hwx.symm)
        have hge3 := hdeg_ge3 w hwQ
        omega
    have hex4 : ∃ x ∈ Q, 4 ≤ (Q.filter (fun y => dist x y = 1)).card := by
      by_contra hno4; push Not at hno4
      exact crit4_not_deg_eq_3 hcritQ (by omega) (fun x hx => by have := hdeg_ge3 x hx; have := hno4 x hx; omega)
    let eQ : Q ≃ Fin 8 := Q.equivFin.trans (finCongr hQ8)
    let f : Fin 8 → Space 6 := fun i => (eQ.symm i).1
    have hf_inj : Function.Injective f := fun a b h => eQ.symm.injective (Subtype.ext h)
    have hf_Q : ∀ i, f i ∈ Q := fun i => (eQ.symm i).2
    have hf_surj : ∀ q ∈ Q, ∃ i : Fin 8, f i = q := fun q hq => ⟨eQ ⟨q, hq⟩, by simp [f]⟩
    let adj : Fin 8 → Fin 8 → Prop := fun i j => dist (f i) (f j) = 1
    have hdeg_eq : ∀ i : Fin 8, (Finset.univ.filter (fun j => adj i j)).card = (Q.filter (fun y => dist (f i) y = 1)).card := by
      intro i
      have hbij : (Finset.univ.filter (fun j => adj i j)).image f = Q.filter (fun y => dist (f i) y = 1) := by
        ext y; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, adj]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨hf_Q j, hj⟩
        · rintro ⟨hyQ, hdy⟩; obtain ⟨j, rfl⟩ := hf_surj y hyQ; exact ⟨j, hdy, rfl⟩
      rw [← Finset.card_image_of_injective _ hf_inj, hbij]
    have hres := h1 adj (fun i j h => by dsimp only [adj] at h ⊢; rw [dist_comm]; exact h) (fun i h => by simp [adj] at h)
      (fun i => by rw [hdeg_eq]; exact hdeg_ge3 (f i) (hf_Q i))
      (fun i => by rw [hdeg_eq]; exact hdeg_le5 (f i) (hf_Q i))
      (by rcases hex4 with ⟨x, hx, h4'⟩; obtain ⟨i, rfl⟩ := hf_surj x hx; exact ⟨i, by rw [hdeg_eq]; exact h4'⟩)
      (fun a b c d => hnoK4 (f a) (hf_Q a) (f b) (hf_Q b) (f c) (hf_Q c) (f d) (hf_Q d))
      (fun a b hab => by
        have hsub : (Finset.univ.filter (fun c : Fin 8 => adj a c ∧ adj b c)).image f ⊆
            Q.filter (fun z => dist (f a) z = 1 ∧ dist (f b) z = 1) := by
          intro z hz; rcases Finset.mem_image.mp hz with ⟨c, hc, rfl⟩
          exact Finset.mem_filter.mpr ⟨hf_Q c, (Finset.mem_filter.mp hc).2⟩
        rw [← Finset.card_image_of_injective _ hf_inj]
        exact (Finset.card_le_card hsub).trans (hnoK23 (f a) (hf_Q a) (f b) (hf_Q b) (fun h => hab (hf_inj h))))
      (by rintro ⟨c, hc⟩; apply hQnot3
          refine ⟨fun q => if hq : q ∈ Q then c (eQ ⟨q, hq⟩) else 0, fun x hx y hy hd => ?_⟩
          simp only [dif_pos hx, dif_pos hy]
          exact hc (eQ ⟨x, hx⟩) (eQ ⟨y, hy⟩) (by simpa [adj, f] using hd))
      (by intro del
          obtain ⟨c, hc⟩ := hQcrit (Q.erase (f del)) (Finset.erase_ssubset (hf_Q del))
          refine ⟨fun i => c (f i), fun i j hi hj hij => ?_⟩
          exact hc (f i) (Finset.mem_erase.mpr ⟨fun h => hi (hf_inj h), hf_Q i⟩)
            (f j) (Finset.mem_erase.mpr ⟨fun h => hj (hf_inj h), hf_Q j⟩) hij)
    rcases hres with ⟨v0, v1, v2, v3, v4, v6, h02, h13, h46, e34, e23, e24, e03, e04, e12, e14, e06, e36, n02⟩ |
      ⟨p, hedges, n15, n47, n01, n26⟩
    · have hψ_inj : ∀ i j : Fin 8, i ≠ j → ψ (f i) ≠ ψ (f j) := fun i j hij heq =>
        hij (hf_inj (dist_eq_zero.mp (by rw [← hψ_dist (f i) (hf_Q i) (f j) (hf_Q j), heq, dist_self])))
      exact no_graph1_sphere3 hrQ_lt (hψ_inj v0 v2 h02) (hψ_inj v1 v3 h13) (hψ_inj v4 v6 h46)
        (hψ_norm (f v0) (hf_Q v0)) (hψ_norm (f v1) (hf_Q v1)) (hψ_norm (f v2) (hf_Q v2))
        (hψ_norm (f v3) (hf_Q v3)) (hψ_norm (f v4) (hf_Q v4)) (hψ_norm (f v6) (hf_Q v6))
        (by rw [hψ_dist _ (hf_Q _) _ (hf_Q _)]; exact e34)
        (by rw [hψ_dist _ (hf_Q _) _ (hf_Q _)]; exact e23)
        (by rw [hψ_dist _ (hf_Q _) _ (hf_Q _)]; exact e24)
        (by rw [hψ_dist _ (hf_Q _) _ (hf_Q _)]; exact e03)
        (by rw [hψ_dist _ (hf_Q _) _ (hf_Q _)]; exact e04)
        (by rw [hψ_dist _ (hf_Q _) _ (hf_Q _)]; exact e12)
        (by rw [hψ_dist _ (hf_Q _) _ (hf_Q _)]; exact e14)
        (by rw [hψ_dist _ (hf_Q _) _ (hf_Q _)]; exact e06)
        (by rw [hψ_dist _ (hf_Q _) _ (hf_Q _)]; exact e36)
        (by rw [hψ_dist _ (hf_Q _) _ (hf_Q _)]; exact lt_of_le_of_ne (hdiam _ (hQX (hf_Q _)) _ (hQX (hf_Q _))) n02)
        (by rw [hψ_dist _ (hf_Q _) _ (hf_Q _)]; exact hdiam _ (hQX (hf_Q _)) _ (hQX (hf_Q _)))
    · let v : Fin 8 → Space 6 := fun i => f (p i)
      have hv_inj : Function.Injective v := hf_inj.comp p.injective
      have hv_Q : ∀ i : Fin 8, v i ∈ Q := fun i => hf_Q (p i)
      obtain ⟨hdimA, hpolA⟩ := clique_lift_dim_and_conePolar hr2_lt (fun a ha => hnorm a (hAX ha)) hAcl
      rw [hA3] at hdimA
      let S : Finset (Space 6) := Finset.univ.image v
      have hSQ : S ⊆ Q := fun z hz => by rcases Finset.mem_image.mp hz with ⟨i, -, rfl⟩; exact hv_Q i
      let UA : Submodule ℝ (Space 7) := Submodule.span ℝ ((liftVec r2) '' (A : Set (Space 6)))
      let US : Submodule ℝ (Space 7) := Submodule.span ℝ ((liftVec r2) '' (S : Set (Space 6)))
      have hUA_US_orth : ∀ u ∈ UA, ∀ w ∈ US, ⟪u, w⟫ = 0 := by
        intro u hu w hw
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
        · rintro _ ⟨a, ha, rfl⟩
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
          · rintro _ ⟨q, hq, rfl⟩
            rw [liftVec_inner_eq_one_sub_dist_sq hr2_lt (hnorm a (hAX ha)) (hnorm q (hQX (hSQ hq))),
              hAQ a ha q (hSQ hq)]; norm_num
          · simp
          · intro y1 y2 _ _ h1' h2'; rw [inner_add_right, h1', h2', add_zero]
          · intro r y _ h1'; rw [real_inner_smul_right, h1', mul_zero]
        · simp
        · intro x1 x2 _ _ h1' h2'; rw [inner_add_left, h1', h2', add_zero]
        · intro r x _ h1'; rw [real_inner_smul_left, h1', mul_zero]
      have hUS_le : US ≤ UAᗮ := fun w hw => (Submodule.mem_orthogonal UA w).mpr (fun u hu => hUA_US_orth u hu w hw)
      have hdimS_le4 : Module.finrank ℝ US ≤ 4 := by
        have h1' := Submodule.finrank_mono hUS_le
        have h2' := Submodule.finrank_add_finrank_orthogonal UA
        rw [finrank_euclideanSpace_fin, hdimA] at h2'; omega
      obtain ⟨hdimS, hpolS⟩ := q8_7_lift_dim_and_conePolar (v := v) hr2_lt hv_inj
        (fun i => hnorm (v i) (hQX (hv_Q i)))
        (hedges (0,5) (by decide)) (hedges (0,6) (by decide)) (hedges (0,7) (by decide))
        (hedges (1,2) (by decide)) (hedges (1,3) (by decide)) (hedges (1,6) (by decide))
        (hedges (1,7) (by decide)) (hedges (2,3) (by decide)) (hedges (2,5) (by decide))
        (hedges (3,4) (by decide)) (hedges (3,5) (by decide)) (hedges (3,7) (by decide))
        (hedges (4,5) (by decide)) (hedges (4,6) (by decide))
        (lt_of_le_of_ne (hdiam _ (hQX (hv_Q _)) _ (hQX (hv_Q _))) n15)
        (lt_of_le_of_ne (hdiam _ (hQX (hv_Q _)) _ (hQX (hv_Q _))) n47)
        (lt_of_le_of_ne (hdiam _ (hQX (hv_Q _)) _ (hQX (hv_Q _))) n01)
        (lt_of_le_of_ne (hdiam _ (hQX (hv_Q _)) _ (hQX (hv_Q _))) n26)
        hdimS_le4
      have hSne : S.Nonempty := ⟨v 0, Finset.mem_image_of_mem v (Finset.mem_univ 0)⟩
      exact hXnojoin (cone_polar_join_saturation hr2_lt hAX (hSQ.trans hQX) hAne hSne
        hnorm hdiam (fun a ha s hs => hAQ a ha s (hSQ hs)) (by rw [hdimA, hdimS]) hpolA hpolS)
  · -- CONJUNCT 2: K_2 * Q_9 -> False
    intro r2 X A Q hr2_third hr2_lt hAX hQX hdisj hA2 hQ9 hnorm hdiam hAcl hAQ hQnot4 hQcrit hQnojoin hXnojoin
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    have hQne : Q.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨dA, dQ, rA2, rQ2, φA, φQ, hrA0, hrAle, hrQ0, hrQle, hdim6, hφAn, hφAd, hφQn, hφQd⟩ :=
      spherical_orthogonal_join_geometry A Q hr2_lt hAne hQne
        (fun a ha => hnorm a (hAX ha)) (fun q hq => hnorm q (hQX hq)) hAQ
    have hφA_inj : Set.InjOn φA (A : Set (Space 6)) := fun x hx y hy hxy =>
      dist_eq_zero.mp (by rw [← hφAd x hx y hy, hxy, dist_self])
    have hdA_ge1 : 1 ≤ dA := by
      by_contra hlt
      have h0 : dA = 0 := by omega
      subst h0
      have h1' := Finset.card_le_univ (A.image φA)
      have hc1 : Fintype.card (Space 0) = 1 := Fintype.card_unique
      rw [Finset.card_image_of_injOn hφA_inj, hA2] at h1'; omega
    have hdQ_le4 : dQ ≤ 4 := by omega
    let ψ : Space 6 → Space 4 := fun q => embedDim (d2 := 4) (φQ q)
    have hψ_norm : ∀ q ∈ Q, ‖ψ q‖ ^ 2 = rQ2 := fun q hq => by
      dsimp only [ψ]; rw [embedDim_norm_sq hdQ_le4]; exact hφQn q hq
    have hψ_dist : ∀ q1 ∈ Q, ∀ q2 ∈ Q, dist (ψ q1) (ψ q2) = dist q1 q2 := fun q1 hq1 q2 hq2 => by
      dsimp only [ψ]; rw [embedDim_dist hdQ_le4]; exact hφQd q1 hq1 q2 hq2
    have hψ_inj : Set.InjOn ψ (Q : Set (Space 6)) := fun x hx y hy hxy =>
      dist_eq_zero.mp (by rw [← hψ_dist x hx y hy, hxy, dist_self])
    let Q4 : Finset (Space 4) := Q.image ψ
    have hQ4_card : Q4.card = 9 := by rw [Finset.card_image_of_injOn hψ_inj, hQ9]
    have hrQ_lt : rQ2 < (1 : ℝ) / 2 := by linarith only [hrQle, hr2_lt]
    have hQ4_norm : ∀ x ∈ Q4, ‖x‖ ^ 2 = rQ2 := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩; exact hψ_norm q hq
    have hQ4_diam : ∀ x ∈ Q4, ∀ y ∈ Q4, dist x y ≤ 1 := by
      intro x hx y hy
      rcases Finset.mem_image.mp hx with ⟨q1, hq1, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨q2, hq2, rfl⟩
      rw [hψ_dist q1 hq1 q2 hq2]; exact hdiam q1 (hQX hq1) q2 (hQX hq2)
    have hQ4_not4 : ¬ ∃ c : Space 4 → Fin 4, ∀ x ∈ Q4, ∀ y ∈ Q4, dist x y = 1 → c x ≠ c y := by
      rintro ⟨c, hc⟩
      apply hQnot4
      refine ⟨fun q => c (ψ q), fun q1 hq1 q2 hq2 hd => ?_⟩
      exact hc (ψ q1) (Finset.mem_image_of_mem ψ hq1) (ψ q2) (Finset.mem_image_of_mem ψ hq2)
        (by rw [hψ_dist q1 hq1 q2 hq2]; exact hd)
    have hQ4_crit : ∀ S ⊂ Q4, ∃ c : Space 4 → Fin 4, ∀ x ∈ S, ∀ y ∈ S, dist x y = 1 → c x ≠ c y := by
      intro S hss
      let Q1 : Finset (Space 6) := Q.filter (fun q => ψ q ∈ S)
      have hQ1_sub : Q1 ⊆ Q := Finset.filter_subset _ _
      have hQ1_img : Q1.image ψ = S := by
        ext z; simp only [Finset.mem_image, Q1, Finset.mem_filter]
        constructor
        · rintro ⟨q, ⟨_, hqz⟩, rfl⟩; exact hqz
        · intro hz; rcases Finset.mem_image.mp (hss.subset hz) with ⟨q, hq, rfl⟩; exact ⟨q, ⟨hq, hz⟩, rfl⟩
      have hQ1_ss : Q1 ⊂ Q := Finset.ssubset_iff_subset_ne.mpr ⟨hQ1_sub, fun heq => hss.ne (by rw [← hQ1_img, heq])⟩
      obtain ⟨c, hc⟩ := hQcrit Q1 hQ1_ss
      have hmem : ∀ z ∈ S, ∃ q ∈ Q1, ψ q = z := fun z hz => Finset.mem_image.mp (hQ1_img.symm ▸ hz)
      refine ⟨fun z => if hz : z ∈ S then c (Classical.choose (hmem z hz)) else 0, ?_⟩
      intro x hx y hy hd
      simp only [dif_pos hx, dif_pos hy]
      set q1 := Classical.choose (hmem x hx)
      set q2 := Classical.choose (hmem y hy)
      have hq1 := Classical.choose_spec (hmem x hx)
      have hq2 := Classical.choose_spec (hmem y hy)
      exact hc q1 hq1.1 q2 hq2.1 (by rw [← hψ_dist q1 (hQ1_sub hq1.1) q2 (hQ1_sub hq2.1), hq1.2, hq2.2]; exact hd)
    have hQ4_nojoin : ¬ ∃ P R : Finset (Space 4), P.Nonempty ∧ R.Nonempty ∧ Disjoint P R ∧ P ∪ R = Q4 ∧ ∀ p ∈ P, ∀ r ∈ R, dist p r = 1 := by
      rintro ⟨P, R, hPne, hRne, hPRdisj, hPRU, hPRjoin⟩
      let P6 : Finset (Space 6) := Q.filter (fun q => ψ q ∈ P)
      let R6 : Finset (Space 6) := Q.filter (fun q => ψ q ∈ R)
      apply hQnojoin
      refine ⟨P6, R6, ?_, ?_, ?_, ?_, ?_⟩
      · obtain ⟨p, hp⟩ := hPne
        rcases Finset.mem_image.mp (hPRU ▸ Finset.mem_union_left R hp) with ⟨q, hq, rfl⟩
        exact ⟨q, Finset.mem_filter.mpr ⟨hq, hp⟩⟩
      · obtain ⟨r, hr⟩ := hRne
        rcases Finset.mem_image.mp (hPRU ▸ Finset.mem_union_right P hr) with ⟨q, hq, rfl⟩
        exact ⟨q, Finset.mem_filter.mpr ⟨hq, hr⟩⟩
      · rw [Finset.disjoint_left]; intro q hqP hqR
        exact Finset.disjoint_left.mp hPRdisj (Finset.mem_filter.mp hqP).2 (Finset.mem_filter.mp hqR).2
      · ext q; simp only [Finset.mem_union, P6, R6, Finset.mem_filter]
        constructor
        · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
        · intro hq
          rcases Finset.mem_union.mp (hPRU.symm ▸ (show ψ q ∈ Q4 from Finset.mem_image_of_mem ψ hq)) with hP | hR
          · exact Or.inl ⟨hq, hP⟩
          · exact Or.inr ⟨hq, hR⟩
      · intro p hp r hr
        have hp1 := Finset.mem_filter.mp hp; have hr1 := Finset.mem_filter.mp hr
        rw [← hψ_dist p hp1.1 r hr1.1]; exact hPRjoin _ hp1.2 _ hr1.2
    have hrQ_pos : 0 < rQ2 := by
      by_contra hle
      have hr0 : rQ2 = 0 := by linarith only [hrQ0, not_lt.mp hle]
      apply hQ4_not4
      refine ⟨fun _ => 0, fun x hx y hy hd => ?_⟩
      exfalso
      have hx0 : x = 0 := norm_eq_zero.mp (by have := hQ4_norm x hx; rw [hr0] at this; nlinarith [norm_nonneg x])
      have hy0 : y = 0 := norm_eq_zero.mp (by have := hQ4_norm y hy; rw [hr0] at this; nlinarith [norm_nonneg y])
      rw [hx0, hy0] at hd; simp at hd
    have hpre : ∀ (v : Fin 9 → Space 4), Function.Injective v → (∀ i, v i ∈ Q4) →
        ∃ w : Fin 9 → Space 6, Function.Injective w ∧ (∀ i, w i ∈ Q) ∧ ∀ i j, dist (w i) (w j) = dist (v i) (v j) := by
      intro v hvinj hvQ4
      have hmem : ∀ i : Fin 9, ∃ q ∈ Q, ψ q = v i := fun i => Finset.mem_image.mp (hvQ4 i)
      let w : Fin 9 → Space 6 := fun i => Classical.choose (hmem i)
      have hwQ : ∀ i, w i ∈ Q := fun i => (Classical.choose_spec (hmem i)).1
      have hwψ : ∀ i, ψ (w i) = v i := fun i => (Classical.choose_spec (hmem i)).2
      refine ⟨w, fun i j hij => hvinj (by rw [← hwψ i, ← hwψ j, hij]), hwQ, fun i j => ?_⟩
      rw [← hψ_dist (w i) (hwQ i) (w j) (hwQ j), hwψ i, hwψ j]
    refine h4 rQ2 Q4 hrQ0 hrQ_lt hQ4_card hQ4_norm hQ4_diam hQ4_not4 hQ4_crit hQ4_nojoin ?_ ?_ ?_ ?_ ?_
    · rintro ⟨P, R, hPQ, hRQ, hP3, hR3, hPR⟩
      exact no_K33_sphere4 hrQ_lt hP3 hR3 (fun p hp => hQ4_norm p (hPQ hp)) (fun r hr => hQ4_norm r (hRQ hr)) hPR
    · rintro ⟨u, hu, P, R, hPQ, hRQ, hP2, hR3, huP, huR, hPR⟩
      obtain ⟨x, y, hxy, hPeq⟩ := Finset.card_eq_two.mp hP2
      obtain ⟨z1, z2, z3, h12, h13, h23, hReq⟩ := Finset.card_eq_three.mp hR3
      have hxP : x ∈ P := hPeq ▸ by simp
      have hyP : y ∈ P := hPeq ▸ by simp
      have hz1R : z1 ∈ R := hReq ▸ by simp
      have hz2R : z2 ∈ R := hReq ▸ by simp
      have hz3R : z3 ∈ R := hReq ▸ by simp
      obtain ⟨rN2, φN, hrN2_lt, hφNn, hφNd⟩ :=
        neighborhood_sphere_embed (d := 4) (by omega) hrQ_pos hrQ_lt hu hQ4_norm
      have hmemN : ∀ z ∈ Q4, dist u z = 1 → z ∈ Q4.filter (fun w => dist u w = 1) :=
        fun z hz hd => Finset.mem_filter.mpr ⟨hz, hd⟩
      have hxN := hmemN x (hPQ hxP) (huP x hxP); have hyN := hmemN y (hPQ hyP) (huP y hyP)
      have hz1N := hmemN z1 (hRQ hz1R) (huR z1 hz1R)
      have hz2N := hmemN z2 (hRQ hz2R) (huR z2 hz2R)
      have hz3N := hmemN z3 (hRQ hz3R) (huR z3 hz3R)
      have hinjN : ∀ a ∈ Q4.filter (fun w => dist u w = 1), ∀ b ∈ Q4.filter (fun w => dist u w = 1),
          a ≠ b → φN a ≠ φN b := fun a ha b hb hab heq =>
        hab (dist_eq_zero.mp (by rw [← hφNd a ha b hb, heq, dist_self]))
      exact no_K23_sphere3 hrN2_lt (hinjN x hxN y hyN hxy) (hinjN z1 hz1N z2 hz2N h12)
        (hinjN z1 hz1N z3 hz3N h13) (hinjN z2 hz2N z3 hz3N h23)
        (hφNn x hxN) (hφNn y hyN) (hφNn z1 hz1N) (hφNn z2 hz2N) (hφNn z3 hz3N)
        (by rw [hφNd x hxN z1 hz1N]; exact hPR x hxP z1 hz1R)
        (by rw [hφNd x hxN z2 hz2N]; exact hPR x hxP z2 hz2R)
        (by rw [hφNd x hxN z3 hz3N]; exact hPR x hxP z3 hz3R)
        (by rw [hφNd y hyN z1 hz1N]; exact hPR y hyP z1 hz1R)
        (by rw [hφNd y hyN z2 hz2N]; exact hPR y hyP z2 hz2R)
        (by rw [hφNd y hyN z3 hz3N]; exact hPR y hyP z3 hz3R)
    · rintro ⟨u, g, hu, hginj, hgQ, hgE, hn02⟩
      obtain ⟨rN2, φN, hrN2_lt, hφNn, hφNd⟩ :=
        neighborhood_sphere_embed (d := 4) (by omega) hrQ_pos hrQ_lt hu hQ4_norm
      have hgN : ∀ i : Fin 6, g i ∈ Q4.filter (fun w => dist u w = 1) :=
        fun i => Finset.mem_filter.mpr (hgQ i)
      have hinjN : ∀ i j : Fin 6, i ≠ j → φN (g i) ≠ φN (g j) := fun i j hij heq =>
        hij (hginj (dist_eq_zero.mp (by rw [← hφNd (g i) (hgN i) (g j) (hgN j), heq, dist_self])))
      exact no_graph1_sphere3 hrN2_lt (hinjN 0 2 (by decide)) (hinjN 1 3 (by decide)) (hinjN 4 5 (by decide))
        (hφNn (g 0) (hgN 0)) (hφNn (g 1) (hgN 1)) (hφNn (g 2) (hgN 2))
        (hφNn (g 3) (hgN 3)) (hφNn (g 4) (hgN 4)) (hφNn (g 5) (hgN 5))
        (by rw [hφNd _ (hgN _) _ (hgN _)]; exact hgE (3,4) (by decide))
        (by rw [hφNd _ (hgN _) _ (hgN _)]; exact hgE (2,3) (by decide))
        (by rw [hφNd _ (hgN _) _ (hgN _)]; exact hgE (2,4) (by decide))
        (by rw [hφNd _ (hgN _) _ (hgN _)]; exact hgE (0,3) (by decide))
        (by rw [hφNd _ (hgN _) _ (hgN _)]; exact hgE (0,4) (by decide))
        (by rw [hφNd _ (hgN _) _ (hgN _)]; exact hgE (1,2) (by decide))
        (by rw [hφNd _ (hgN _) _ (hgN _)]; exact hgE (1,4) (by decide))
        (by rw [hφNd _ (hgN _) _ (hgN _)]; exact hgE (0,5) (by decide))
        (by rw [hφNd _ (hgN _) _ (hgN _)]; exact hgE (3,5) (by decide))
        (by rw [hφNd _ (hgN _) _ (hgN _)]; exact hn02)
        (by rw [hφNd _ (hgN _) _ (hgN _)]; exact hQ4_diam (g 1) (hgQ 1).1 (g 5) (hgQ 5).1)
    · rintro ⟨v, hvinj, hvQ4, hcl, h0, hsh⟩
      obtain ⟨w, hwinj, hwQ, hwd⟩ := hpre v hvinj hvQ4
      exact h2 r2 X A Q w hr2_third hr2_lt hAX hQX hdisj hA2 hQ9 hnorm hdiam hAcl hAQ hwinj hwQ
        (fun i j hij => by rw [hwd]; exact hcl i j hij)
        (fun i => by rw [hwd, hwd]; exact h0 i)
        (fun i j => by split_ifs with h <;> rw [hwd] <;> simpa [h] using hsh i j)
        hXnojoin
    · rintro ⟨v, hvinj, hvQ4, hE, hN⟩
      obtain ⟨w, hwinj, hwQ, hwd⟩ := hpre v hvinj hvQ4
      exact h3 r2 X A Q w hr2_third hr2_lt hAX hQX hdisj hA2 hQ9 hnorm hdiam hAcl hAQ hwinj hwQ
        (fun q hq => by rw [hwd]; exact hE q hq)
        (fun q hq => by rw [hwd]; exact hN q hq)
        hXnojoin

end OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
