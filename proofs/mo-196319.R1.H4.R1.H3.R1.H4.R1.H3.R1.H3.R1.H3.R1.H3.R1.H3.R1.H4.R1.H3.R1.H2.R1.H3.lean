import OMAReductions.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1
import Mathlib


-- Credit: @bigdegenenergy

open Metric Finset OMA.S_mo_196319 SimpleGraph
open scoped RealInnerProductSpace Classical

namespace OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3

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

private lemma exists_minimal_noncolorable {d : ℕ} (F : Finset (Space d)) (k : ℕ)
    (hnot : ¬ SubColorable F k) :
    ∃ F0 ⊆ F, ¬ SubColorable F0 k ∧ ∀ F' ⊂ F0, SubColorable F' k := by
  let bad : Finset (Finset (Space d)) := F.powerset.filter (fun S => ¬ SubColorable S k)
  have hF_mem : F ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl F), hnot⟩
  obtain ⟨F0, hF0_mem, hF0_min⟩ := Finset.exists_min_image bad Finset.card ⟨F, hF_mem⟩
  refine ⟨F0, Finset.mem_powerset.mp (Finset.mem_filter.mp hF0_mem).1,
    (Finset.mem_filter.mp hF0_mem).2, ?_⟩
  intro F' hss
  by_contra hnc
  have hmem : F' ∈ bad := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (hss.subset.trans (Finset.mem_powerset.mp (Finset.mem_filter.mp hF0_mem).1)), hnc⟩
  have hle := hF0_min F' hmem
  have hlt := Finset.card_lt_card hss
  omega

private lemma subColorable_of_deg_le {d : ℕ} (m : ℕ) (F : Finset (Space d))
    (hdeg : ∀ x ∈ F, (F.filter (fun y => dist x y = 1)).card ≤ m) :
    SubColorable F (m + 1) := by
  induction hN : F.card using Nat.strong_induction_on generalizing F with
  | _ n ih =>
    by_cases hne : F.Nonempty
    · obtain ⟨x, hx⟩ := hne
      have hlt : (F.erase x).card < n := by rw [← hN]; exact Finset.card_erase_lt_of_mem hx
      have hdeg' : ∀ u ∈ F.erase x, ((F.erase x).filter (fun y => dist u y = 1)).card ≤ m := by
        intro u hu
        have hsub : (F.erase x).filter (fun y => dist u y = 1) ⊆ F.filter (fun y => dist u y = 1) :=
          Finset.filter_subset_filter _ (Finset.erase_subset x F)
        exact (Finset.card_le_card hsub).trans (hdeg u (Finset.mem_of_mem_erase hu))
      obtain ⟨c', hc'⟩ := ih (F.erase x).card hlt (F.erase x) hdeg' rfl
      let Nx : Finset (Space d) := F.filter (fun y => dist x y = 1)
      have hNx_sub : Nx ⊆ F.erase x := by
        intro y hy
        have hy1 := Finset.mem_filter.mp hy
        refine Finset.mem_erase.mpr ⟨?_, hy1.1⟩
        intro heq; rw [heq] at hy1; simp at hy1
      let used : Finset (Fin (m + 1)) :=
        Nx.attach.image (fun y => c' ⟨y.1, hNx_sub y.2⟩)
      have hused_lt : used.card < (Finset.univ : Finset (Fin (m + 1))).card := by
        calc
          used.card ≤ Nx.attach.card := Finset.card_image_le
          _ = Nx.card := Finset.card_attach
          _ ≤ m := hdeg x hx
          _ < m + 1 := by omega
          _ = (Finset.univ : Finset (Fin (m + 1))).card := by simp
      obtain ⟨col, -, hcol⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
      refine ⟨fun u => if hu : u.1 = x then col else c' ⟨u.1, Finset.mem_erase.mpr ⟨hu, u.2⟩⟩, ?_⟩
      intro u v hd
      by_cases hux : u.1 = x <;> by_cases hvx : v.1 = x
      · rw [hux, hvx] at hd; simp at hd
      · simp only [dif_pos hux, dif_neg hvx]
        intro heq
        apply hcol
        have hvNx : v.1 ∈ Nx := Finset.mem_filter.mpr ⟨v.2, by rwa [← hux]⟩
        rw [heq]
        exact Finset.mem_image_of_mem _ (Finset.mem_attach Nx ⟨v.1, hvNx⟩)
      · simp only [dif_neg hux, dif_pos hvx]
        intro heq
        apply hcol
        have huNx : u.1 ∈ Nx := Finset.mem_filter.mpr ⟨u.2, by rw [_root_.dist_comm, ← hvx]; exact hd⟩
        rw [← heq]
        exact Finset.mem_image_of_mem _ (Finset.mem_attach Nx ⟨u.1, huNx⟩)
      · simp only [dif_neg hux, dif_neg hvx]
        exact hc' ⟨u.1, Finset.mem_erase.mpr ⟨hux, u.2⟩⟩ ⟨v.1, Finset.mem_erase.mpr ⟨hvx, v.2⟩⟩ hd
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      exact subColorable_of_card_le (by simp)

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
      (Finset.mem_attach Nx ⟨u.1, Finset.mem_filter.mpr ⟨u.2, by rw [_root_.dist_comm, ← hvx]; exact hd⟩⟩)
  · simp only [dif_neg hux, dif_neg hvx]
    exact hc' ⟨u.1, Finset.mem_erase.mpr ⟨hux, u.2⟩⟩ ⟨v.1, Finset.mem_erase.mpr ⟨hvx, v.2⟩⟩ hd

private lemma crit_card_ge {d : ℕ} {F : Finset (Space d)} {k : ℕ} (hF : IsCrit F k) :
    k ≤ F.card := by
  by_contra hlt
  exact hF.2.1 (subColorable_of_card_le (by omega))

private lemma euclid_symm_apply {n : ℕ} (f : Fin n → ℝ) (i : Fin n) :
    ((EuclideanSpace.equiv (Fin n) ℝ).symm f) i = f i := rfl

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
      nlinarith [_root_.dist_nonneg (x := p) (y := a)]
    have hB_ge : ∀ b ∈ B, 0 ≤ ⟪uB, liftVec r2 b⟫ := by
      intro b hb
      have h0 : ⟪uA, liftVec r2 b⟫ = 0 :=
        hUA_UB_orth uA huA (liftVec r2 b) (Submodule.subset_span ⟨b, hb, rfl⟩)
      have hEq : ⟪uB, liftVec r2 b⟫ = ⟪liftVec r2 p, liftVec r2 b⟫ := by
        rw [hpEq, inner_add_left, h0, zero_add]
      rw [hEq, liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm p hp) (hnorm b (hBX hb))]
      have hd := hdiam p hp b (hBX hb)
      nlinarith [_root_.dist_nonneg (x := p) (y := b)]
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
    nlinarith [_root_.dist_nonneg (x := a) (y := b)]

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

private lemma exists_c5_of_crit3_card5 {d : ℕ} {B : Finset (Space d)}
    (hcard : B.card = 5)
    (hdiam : ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ 1)
    (hdeg2 : ∀ x ∈ B, (B.filter (fun y => dist x y = 1)).card = 2)
    (hcrit : IsCrit B 3) :
    ∃ b : Fin 5 → Space d,
      Function.Injective b ∧
      Finset.univ.image b = B ∧
      (∀ i : Fin 5, dist (b i) (b (i + 1)) = 1) ∧
      (∀ i : Fin 5, dist (b i) (b (i + 2)) < 1) := by
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v0, hv0⟩ := hBne
  obtain ⟨v1, v4, hv14, hN0⟩ := Finset.card_eq_two.mp (hdeg2 v0 hv0)
  have hv1_m : v1 ∈ B ∧ dist v0 v1 = 1 :=
    Finset.mem_filter.mp (hN0.symm ▸ Finset.mem_insert_self v1 _)
  have hv4_m : v4 ∈ B ∧ dist v0 v4 = 1 :=
    Finset.mem_filter.mp (hN0.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v4))
  have hv01 : v0 ≠ v1 := by intro h; rw [h] at hv1_m; simp at hv1_m
  have hv04 : v0 ≠ v4 := by intro h; rw [h] at hv4_m; simp at hv4_m
  
  have hv14_nadj : dist v1 v4 ≠ 1 := by
    intro hd14
    have hsub : ({v0, v1, v4} : Finset (Space d)) ⊂ B := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hv0
        · exact hv1_m.1
        · exact hv4_m.1
      · intro hEq
        have hc := congrArg Finset.card hEq
        have hc3 : ({v0, v1, v4} : Finset (Space d)).card ≤ 3 := by
          exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
        omega
    obtain ⟨c, hc⟩ := hcrit.2.2 {v0, v1, v4} hsub
    have h01 := hc ⟨v0, by simp⟩ ⟨v1, by simp⟩ hv1_m.2
    have h04 := hc ⟨v0, by simp⟩ ⟨v4, by simp⟩ hv4_m.2
    have h14 := hc ⟨v1, by simp⟩ ⟨v4, by simp⟩ hd14
    have := (c ⟨v0, by simp⟩).2
    have := (c ⟨v1, by simp⟩).2
    have := (c ⟨v4, by simp⟩).2
    have hne01 : (c ⟨v0, by simp⟩).1 ≠ (c ⟨v1, by simp⟩).1 := fun h => h01 (Fin.ext h)
    have hne04 : (c ⟨v0, by simp⟩).1 ≠ (c ⟨v4, by simp⟩).1 := fun h => h04 (Fin.ext h)
    have hne14 : (c ⟨v1, by simp⟩).1 ≠ (c ⟨v4, by simp⟩).1 := fun h => h14 (Fin.ext h)
    omega
  
  have hv0_N1 : v0 ∈ B.filter (fun y => dist v1 y = 1) :=
    Finset.mem_filter.mpr ⟨hv0, by rw [_root_.dist_comm]; exact hv1_m.2⟩
  have hN1_er : ((B.filter (fun y => dist v1 y = 1)).erase v0).card = 1 := by
    rw [Finset.card_erase_of_mem hv0_N1, hdeg2 v1 hv1_m.1]
  obtain ⟨v2, hv2_eq⟩ := Finset.card_eq_one.mp hN1_er
  have hv2_er : v2 ∈ (B.filter (fun y => dist v1 y = 1)).erase v0 := hv2_eq ▸ Finset.mem_singleton_self v2
  have hv20 : v2 ≠ v0 := (Finset.mem_erase.mp hv2_er).1
  have hv2_m : v2 ∈ B ∧ dist v1 v2 = 1 := Finset.mem_filter.mp (Finset.mem_erase.mp hv2_er).2
  have hv21 : v2 ≠ v1 := by intro h; rw [h] at hv2_m; simp at hv2_m
  have hv24 : v2 ≠ v4 := fun h => hv14_nadj (h ▸ hv2_m.2)
  have hv02_nadj : dist v0 v2 ≠ 1 := by
    intro hd02
    have hm : v2 ∈ ({v1, v4} : Finset (Space d)) := hN0 ▸ Finset.mem_filter.mpr ⟨hv2_m.1, hd02⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h
    · exact hv21 h
    · exact hv24 h
  
  have hv0_N4 : v0 ∈ B.filter (fun y => dist v4 y = 1) :=
    Finset.mem_filter.mpr ⟨hv0, by rw [_root_.dist_comm]; exact hv4_m.2⟩
  have hN4_er : ((B.filter (fun y => dist v4 y = 1)).erase v0).card = 1 := by
    rw [Finset.card_erase_of_mem hv0_N4, hdeg2 v4 hv4_m.1]
  obtain ⟨v3, hv3_eq⟩ := Finset.card_eq_one.mp hN4_er
  have hv3_er : v3 ∈ (B.filter (fun y => dist v4 y = 1)).erase v0 := hv3_eq ▸ Finset.mem_singleton_self v3
  have hv30 : v3 ≠ v0 := (Finset.mem_erase.mp hv3_er).1
  have hv3_m : v3 ∈ B ∧ dist v4 v3 = 1 := Finset.mem_filter.mp (Finset.mem_erase.mp hv3_er).2
  have hv34 : v3 ≠ v4 := by intro h; rw [h] at hv3_m; simp at hv3_m
  have hv31 : v3 ≠ v1 := fun h => hv14_nadj (by rw [_root_.dist_comm, ← h]; exact hv3_m.2)
  have hv03_nadj : dist v0 v3 ≠ 1 := by
    intro hd03
    have hm : v3 ∈ ({v1, v4} : Finset (Space d)) := hN0 ▸ Finset.mem_filter.mpr ⟨hv3_m.1, hd03⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h
    · exact hv31 h
    · exact hv34 h
  
  have hv32 : v3 ≠ v2 := by
    intro hEq
    subst hEq
    
    have hsub : ({v0, v1, v3, v4} : Finset (Space d)) ⊂ B := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact hv0
        · exact hv1_m.1
        · exact hv3_m.1
        · exact hv4_m.1
      · intro hEqB
        have hc := congrArg Finset.card hEqB
        have hc4 : ({v0, v1, v3, v4} : Finset (Space d)).card ≤ 4 := by
          exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
            ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)))
        omega
    obtain ⟨w, hwB, hwnot⟩ := Finset.exists_of_ssubset hsub
    have hw_deg : (B.filter (fun y => dist w y = 1)).card = 2 := hdeg2 w hwB
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (B.filter (fun y => dist w y = 1)).card)
    have huB := (Finset.mem_filter.mp hu).1
    have hdwu := (Finset.mem_filter.mp hu).2
    have hwu : w ≠ u := by intro h; rw [h] at hdwu; simp at hdwu
    have hB_eq : B = insert w {v0, v1, v3, v4} := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        by_contra hnot
        have : ({w, v0, v1, v3, v4} : Finset (Space d)) ⊆ B := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl | rfl | rfl
          · exact hwB
          · exact hv0
          · exact hv1_m.1
          · exact hv3_m.1
          · exact hv4_m.1
        have hcard5 : ({w, v0, v1, v3, v4} : Finset (Space d)).card = 5 := by
          have hw0 : w ≠ v0 := fun h => hwnot (h ▸ by simp)
          have hw1 : w ≠ v1 := fun h => hwnot (h ▸ by simp)
          have hw3 : w ≠ v3 := fun h => hwnot (h ▸ by simp)
          have hw4 : w ≠ v4 := fun h => hwnot (h ▸ by simp)
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hv34]
          · simp [hv31.symm, hv14]
          · simp [hv01, hv30.symm, hv04]
          · simp [hw0, hw1, hw3, hw4]
        have hEq5 := Finset.eq_of_subset_of_card_le this (by omega)
        exact hnot (hEq5 ▸ hz)
      · rw [Finset.card_insert_of_notMem hwnot]
        have hcard4 : ({v0, v1, v3, v4} : Finset (Space d)).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hv34]
          · simp [hv31.symm, hv14]
          · simp [hv01, hv30.symm, hv04]
        omega
    have hu_in4 : u ∈ ({v0, v1, v3, v4} : Finset (Space d)) := by
      have hu' : u ∈ insert w {v0, v1, v3, v4} := hB_eq ▸ huB
      exact (Finset.mem_insert.mp hu').resolve_left hwu.symm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in4
    rcases hu_in4 with h | h | h | h
    · rw [h] at hdwu
      have hwN0 : w ∈ ({v1, v4} : Finset (Space d)) :=
        hN0 ▸ Finset.mem_filter.mpr ⟨hwB, by rw [_root_.dist_comm]; exact hdwu⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwN0
      rcases hwN0 with rfl | rfl <;> exact hwnot (by simp)
    · rw [h] at hdwu
      have hwN1 : w ∈ (B.filter (fun y => dist v1 y = 1)).erase v0 :=
        Finset.mem_erase.mpr ⟨fun h' => hwnot (h' ▸ by simp),
          Finset.mem_filter.mpr ⟨hwB, by rw [_root_.dist_comm]; exact hdwu⟩⟩
      rw [hv2_eq, Finset.mem_singleton] at hwN1
      exact hwnot (hwN1 ▸ by simp)
    · rw [h] at hdwu
      have hN3_sub : ({v1, v4} : Finset (Space d)) ⊆ B.filter (fun y => dist v3 y = 1) := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hv1_m.1, by rw [_root_.dist_comm]; exact hv2_m.2⟩
        · exact Finset.mem_filter.mpr ⟨hv4_m.1, by rw [_root_.dist_comm]; exact hv3_m.2⟩
      have hN3_eq : ({v1, v4} : Finset (Space d)) = B.filter (fun y => dist v3 y = 1) :=
        Finset.eq_of_subset_of_card_le hN3_sub (by rw [Finset.card_pair hv14, hdeg2 v3 hv3_m.1])
      have hwN3 : w ∈ ({v1, v4} : Finset (Space d)) :=
        hN3_eq.symm ▸ Finset.mem_filter.mpr ⟨hwB, by rw [_root_.dist_comm]; exact hdwu⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwN3
      rcases hwN3 with rfl | rfl <;> exact hwnot (by simp)
    · rw [h] at hdwu
      have hwN4 : w ∈ (B.filter (fun y => dist v4 y = 1)).erase v0 :=
        Finset.mem_erase.mpr ⟨fun h' => hwnot (h' ▸ by simp),
          Finset.mem_filter.mpr ⟨hwB, by rw [_root_.dist_comm]; exact hdwu⟩⟩
      rw [hv3_eq, Finset.mem_singleton] at hwN4
      exact hwnot (hwN4 ▸ by simp)
  
  let b : Fin 5 → Space d := ![v0, v1, v2, v3, v4]
  have hinj : Function.Injective b := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [b] at hij ⊢
    all_goals first
      | exact hv01 hij | exact hv20 hij.symm | exact hv30 hij.symm | exact hv04 hij
      | exact hv01 hij.symm | exact hv21 hij.symm | exact hv31 hij.symm | exact hv14 hij
      | exact hv20 hij | exact hv21 hij | exact hv32 hij.symm | exact hv24 hij
      | exact hv30 hij | exact hv31 hij | exact hv32 hij | exact hv34 hij
      | exact hv04 hij.symm | exact hv14 hij.symm | exact hv24 hij.symm | exact hv34 hij.symm
  have himg_sub : Finset.univ.image b ⊆ B := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨i, -, rfl⟩
    fin_cases i
    · exact hv0
    · exact hv1_m.1
    · exact hv2_m.1
    · exact hv3_m.1
    · exact hv4_m.1
  have himg_eq : Finset.univ.image b = B := by
    apply Finset.eq_of_subset_of_card_le himg_sub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hcard]
  
  have hv24_nadj : dist v2 v4 ≠ 1 := by
    intro hd24
    have hm : v2 ∈ (B.filter (fun y => dist v4 y = 1)).erase v0 :=
      Finset.mem_erase.mpr ⟨hv20, Finset.mem_filter.mpr ⟨hv2_m.1, by rw [_root_.dist_comm]; exact hd24⟩⟩
    rw [hv3_eq, Finset.mem_singleton] at hm
    exact hv32 hm.symm
  have hv13_nadj : dist v1 v3 ≠ 1 := by
    intro hd13
    have hm : v3 ∈ (B.filter (fun y => dist v1 y = 1)).erase v0 :=
      Finset.mem_erase.mpr ⟨hv30, Finset.mem_filter.mpr ⟨hv3_m.1, hd13⟩⟩
    rw [hv2_eq, Finset.mem_singleton] at hm
    exact hv32 hm
  have hv23_adj : dist v2 v3 = 1 := by
    have hv1_N2 : v1 ∈ B.filter (fun y => dist v2 y = 1) :=
      Finset.mem_filter.mpr ⟨hv1_m.1, by rw [_root_.dist_comm]; exact hv2_m.2⟩
    have hN2_er : ((B.filter (fun y => dist v2 y = 1)).erase v1).card = 1 := by
      rw [Finset.card_erase_of_mem hv1_N2, hdeg2 v2 hv2_m.1]
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hN2_er
    have hw_er : w ∈ (B.filter (fun y => dist v2 y = 1)).erase v1 := hw_eq ▸ Finset.mem_singleton_self w
    have hw1 : w ≠ v1 := (Finset.mem_erase.mp hw_er).1
    have hw_m : w ∈ B ∧ dist v2 w = 1 := Finset.mem_filter.mp (Finset.mem_erase.mp hw_er).2
    have hw_in : w ∈ Finset.univ.image b := himg_eq.symm ▸ hw_m.1
    rcases Finset.mem_image.mp hw_in with ⟨i, -, rfl⟩
    fin_cases i
    · exact False.elim (hv02_nadj (by rw [_root_.dist_comm]; exact hw_m.2))
    · exact False.elim (hw1 rfl)
    · simp [b] at hw_m
    · exact hw_m.2
    · exact False.elim (hv24_nadj hw_m.2)
  refine ⟨b, hinj, himg_eq, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hv1_m.2
    · exact hv2_m.2
    · exact hv23_adj
    · rw [_root_.dist_comm]; exact hv3_m.2
    · rw [_root_.dist_comm]; exact hv4_m.2
  · intro i
    fin_cases i
    · exact lt_of_le_of_ne (hdiam v0 hv0 v2 hv2_m.1) hv02_nadj
    · exact lt_of_le_of_ne (hdiam v1 hv1_m.1 v3 hv3_m.1) hv13_nadj
    · exact lt_of_le_of_ne (hdiam v2 hv2_m.1 v4 hv4_m.1) hv24_nadj
    · exact lt_of_le_of_ne (hdiam v3 hv3_m.1 v0 hv0) (fun h => hv03_nadj (by rw [_root_.dist_comm]; exact h))
    · exact lt_of_le_of_ne (hdiam v4 hv4_m.1 v1 hv1_m.1) (fun h => hv14_nadj (by rw [_root_.dist_comm]; exact h))

private lemma crit3_deg2_card_ne_six {d : ℕ} {B : Finset (Space d)}
    (hB6 : B.card = 6)
    (hB_deg2 : ∀ x ∈ B, (B.filter (fun y => dist x y = 1)).card = 2)
    (hcritB : IsCrit B 3) : False := by
  have hnotri : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, dist x y = 1 → dist y z = 1 → dist x z ≠ 1 := by
    intro x hx y hy z hz hxy hyz hxz
    have hsub : ({x, y, z} : Finset (Space d)) ⊂ B := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · exact hx
        · exact hy
        · exact hz
      · intro hEq
        have hc := congrArg Finset.card hEq
        have hc3 : ({x, y, z} : Finset (Space d)).card ≤ 3 :=
          (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
        omega
    obtain ⟨c, hc⟩ := hcritB.2.2 {x, y, z} hsub
    have c1 := hc ⟨x, by simp⟩ ⟨y, by simp⟩ hxy
    have c2 := hc ⟨y, by simp⟩ ⟨z, by simp⟩ hyz
    have c3 := hc ⟨x, by simp⟩ ⟨z, by simp⟩ hxz
    have := (c ⟨x, by simp⟩).2
    have := (c ⟨y, by simp⟩).2
    have := (c ⟨z, by simp⟩).2
    have n1 : (c ⟨x, by simp⟩).1 ≠ (c ⟨y, by simp⟩).1 := fun h => c1 (Fin.ext h)
    have n2 : (c ⟨y, by simp⟩).1 ≠ (c ⟨z, by simp⟩).1 := fun h => c2 (Fin.ext h)
    have n3 : (c ⟨x, by simp⟩).1 ≠ (c ⟨z, by simp⟩).1 := fun h => c3 (Fin.ext h)
    omega
  obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  obtain ⟨v1, v5, hv15, hN0⟩ := Finset.card_eq_two.mp (hB_deg2 v0 hv0)
  have hv1_m : v1 ∈ B ∧ dist v0 v1 = 1 :=
    Finset.mem_filter.mp (hN0.symm ▸ Finset.mem_insert_self v1 _)
  have hv5_m : v5 ∈ B ∧ dist v0 v5 = 1 :=
    Finset.mem_filter.mp (hN0.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v5))
  have hv01 : v0 ≠ v1 := by intro h; rw [h] at hv1_m; simp at hv1_m
  have hv05 : v0 ≠ v5 := by intro h; rw [h] at hv5_m; simp at hv5_m
  have hv15_nadj : dist v1 v5 ≠ 1 :=
    hnotri v1 hv1_m.1 v0 hv0 v5 hv5_m.1 (by rw [_root_.dist_comm]; exact hv1_m.2) hv5_m.2
  have hv0_N1 : v0 ∈ B.filter (fun y => dist v1 y = 1) := Finset.mem_filter.mpr ⟨hv0, by rw [_root_.dist_comm]; exact hv1_m.2⟩
  obtain ⟨v2, hv2_eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hv0_N1, hB_deg2 v1 hv1_m.1])
  have hv2_er : v2 ∈ (B.filter (fun y => dist v1 y = 1)).erase v0 := hv2_eq ▸ Finset.mem_singleton_self v2
  have hv20 : v2 ≠ v0 := (Finset.mem_erase.mp hv2_er).1
  have hv2_m : v2 ∈ B ∧ dist v1 v2 = 1 := Finset.mem_filter.mp (Finset.mem_erase.mp hv2_er).2
  have hv21 : v2 ≠ v1 := by intro h; rw [h] at hv2_m; simp at hv2_m
  have hv25 : v2 ≠ v5 := fun h => hv15_nadj (h ▸ hv2_m.2)
  have hv02_nadj : dist v0 v2 ≠ 1 := fun hd => by
    have hm : v2 ∈ ({v1, v5} : Finset (Space d)) := hN0 ▸ Finset.mem_filter.mpr ⟨hv2_m.1, hd⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h
    · exact hv21 h
    · exact hv25 h
  have hv0_N5 : v0 ∈ B.filter (fun y => dist v5 y = 1) := Finset.mem_filter.mpr ⟨hv0, by rw [_root_.dist_comm]; exact hv5_m.2⟩
  obtain ⟨v4, hv4_eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hv0_N5, hB_deg2 v5 hv5_m.1])
  have hv4_er : v4 ∈ (B.filter (fun y => dist v5 y = 1)).erase v0 := hv4_eq ▸ Finset.mem_singleton_self v4
  have hv40 : v4 ≠ v0 := (Finset.mem_erase.mp hv4_er).1
  have hv4_m : v4 ∈ B ∧ dist v5 v4 = 1 := Finset.mem_filter.mp (Finset.mem_erase.mp hv4_er).2
  have hv45 : v4 ≠ v5 := by intro h; rw [h] at hv4_m; simp at hv4_m
  have hv41 : v4 ≠ v1 := fun h => hv15_nadj (by rw [_root_.dist_comm, ← h]; exact hv4_m.2)
  have hv04_nadj : dist v0 v4 ≠ 1 := fun hd => by
    have hm : v4 ∈ ({v1, v5} : Finset (Space d)) := hN0 ▸ Finset.mem_filter.mpr ⟨hv4_m.1, hd⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h
    · exact hv41 h
    · exact hv45 h
  have hv42 : v4 ≠ v2 := by
    intro hEq; subst hEq
    let C4 : Finset (Space d) := {v0, v1, v4, v5}
    have hC4_sub : C4 ⊆ B := by
      intro z hz; simp only [C4, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact hv0
      · exact hv1_m.1
      · exact hv4_m.1
      · exact hv5_m.1
    have hC4_card : C4.card = 4 := by
      simp only [C4]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hv45]
      · simp [hv41.symm, hv15]
      · simp [hv01, hv40.symm, hv05]
    have hRest_card : (B \ C4).card = 2 := by
      have := Finset.card_sdiff_add_card_eq_card hC4_sub; omega
    obtain ⟨u, huRest⟩ := Finset.card_pos.mp (by omega : 0 < (B \ C4).card)
    have huB := (Finset.mem_sdiff.mp huRest).1
    have hunot := (Finset.mem_sdiff.mp huRest).2
    have hNu_sub : B.filter (fun y => dist u y = 1) ⊆ (B \ C4).erase u := by
      intro w hw
      have hwB := (Finset.mem_filter.mp hw).1
      have hduw := (Finset.mem_filter.mp hw).2
      have hwu : w ≠ u := by intro h; rw [h] at hduw; simp at hduw
      refine Finset.mem_erase.mpr ⟨hwu, Finset.mem_sdiff.mpr ⟨hwB, ?_⟩⟩
      intro hwC4
      simp only [C4, Finset.mem_insert, Finset.mem_singleton] at hwC4
      rcases hwC4 with h | h | h | h
      · rw [h] at hduw
        have hm : u ∈ ({v1, v5} : Finset (Space d)) :=
          hN0 ▸ Finset.mem_filter.mpr ⟨huB, by rw [_root_.dist_comm]; exact hduw⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl <;> exact hunot (by simp [C4])
      · rw [h] at hduw
        have hm : u ∈ (B.filter (fun y => dist v1 y = 1)).erase v0 :=
          Finset.mem_erase.mpr ⟨fun h' => hunot (h' ▸ by simp [C4]),
            Finset.mem_filter.mpr ⟨huB, by rw [_root_.dist_comm]; exact hduw⟩⟩
        rw [hv2_eq, Finset.mem_singleton] at hm
        exact hunot (hm ▸ by simp [C4])
      · rw [h] at hduw
        have hN4_sub : ({v1, v5} : Finset (Space d)) ⊆ B.filter (fun y => dist v4 y = 1) := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hv1_m.1, by rw [_root_.dist_comm]; exact hv2_m.2⟩
          · exact Finset.mem_filter.mpr ⟨hv5_m.1, by rw [_root_.dist_comm]; exact hv4_m.2⟩
        have hN4_eq := Finset.eq_of_subset_of_card_le hN4_sub (by rw [Finset.card_pair hv15, hB_deg2 v4 hv4_m.1])
        have hm : u ∈ ({v1, v5} : Finset (Space d)) :=
          hN4_eq.symm ▸ Finset.mem_filter.mpr ⟨huB, by rw [_root_.dist_comm]; exact hduw⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl <;> exact hunot (by simp [C4])
      · rw [h] at hduw
        have hm : u ∈ (B.filter (fun y => dist v5 y = 1)).erase v0 :=
          Finset.mem_erase.mpr ⟨fun h' => hunot (h' ▸ by simp [C4]),
            Finset.mem_filter.mpr ⟨huB, by rw [_root_.dist_comm]; exact hduw⟩⟩
        rw [hv4_eq, Finset.mem_singleton] at hm
        exact hunot (hm ▸ by simp [C4])
    have hle1 := Finset.card_le_card hNu_sub
    rw [hB_deg2 u huB, Finset.card_erase_of_mem huRest, hRest_card] at hle1
    omega
  have hv24_nadj : dist v2 v4 ≠ 1 := by
    intro hd24
    let C5 : Finset (Space d) := {v0, v1, v2, v4, v5}
    have hC5_sub : C5 ⊆ B := by
      intro z hz; simp only [C5, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · exact hv0
      · exact hv1_m.1
      · exact hv2_m.1
      · exact hv4_m.1
      · exact hv5_m.1
    have hC5_card : C5.card = 5 := by
      simp only [C5]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hv45]
      · simp [hv42.symm, hv25]
      · simp [hv21.symm, hv41.symm, hv15]
      · simp [hv01, hv20.symm, hv40.symm, hv05]
    have hC5_ss : C5 ⊂ B := Finset.ssubset_iff_subset_ne.mpr ⟨hC5_sub, fun h => by rw [h, hB6] at hC5_card; omega⟩
    obtain ⟨c, hc⟩ := hcritB.2.2 C5 hC5_ss
    have c01 := hc ⟨v0, by simp [C5]⟩ ⟨v1, by simp [C5]⟩ hv1_m.2
    have c12 := hc ⟨v1, by simp [C5]⟩ ⟨v2, by simp [C5]⟩ hv2_m.2
    have c24 := hc ⟨v2, by simp [C5]⟩ ⟨v4, by simp [C5]⟩ hd24
    have c45 := hc ⟨v4, by simp [C5]⟩ ⟨v5, by simp [C5]⟩ (by rw [_root_.dist_comm]; exact hv4_m.2)
    have c50 := hc ⟨v5, by simp [C5]⟩ ⟨v0, by simp [C5]⟩ (by rw [_root_.dist_comm]; exact hv5_m.2)
    have := (c ⟨v0, by simp [C5]⟩).2; have := (c ⟨v1, by simp [C5]⟩).2
    have := (c ⟨v2, by simp [C5]⟩).2; have := (c ⟨v4, by simp [C5]⟩).2
    have := (c ⟨v5, by simp [C5]⟩).2
    have n01 : (c ⟨v0, by simp [C5]⟩).1 ≠ (c ⟨v1, by simp [C5]⟩).1 := fun h => c01 (Fin.ext h)
    have n12 : (c ⟨v1, by simp [C5]⟩).1 ≠ (c ⟨v2, by simp [C5]⟩).1 := fun h => c12 (Fin.ext h)
    have n24 : (c ⟨v2, by simp [C5]⟩).1 ≠ (c ⟨v4, by simp [C5]⟩).1 := fun h => c24 (Fin.ext h)
    have n45 : (c ⟨v4, by simp [C5]⟩).1 ≠ (c ⟨v5, by simp [C5]⟩).1 := fun h => c45 (Fin.ext h)
    have n50 : (c ⟨v5, by simp [C5]⟩).1 ≠ (c ⟨v0, by simp [C5]⟩).1 := fun h => c50 (Fin.ext h)
    omega
  let S5 : Finset (Space d) := {v0, v1, v2, v4, v5}
  have hS5_sub : S5 ⊆ B := by
    intro z hz; simp only [S5, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact hv0
    · exact hv1_m.1
    · exact hv2_m.1
    · exact hv4_m.1
    · exact hv5_m.1
  have hS5_card : S5.card = 5 := by
    simp only [S5]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hv45]
    · simp [hv42.symm, hv25]
    · simp [hv21.symm, hv41.symm, hv15]
    · simp [hv01, hv20.symm, hv40.symm, hv05]
  have hRest1 : (B \ S5).card = 1 := by
    have := Finset.card_sdiff_add_card_eq_card hS5_sub; omega
  obtain ⟨v3, hv3_eq⟩ := Finset.card_eq_one.mp hRest1
  have hv3_sdiff : v3 ∈ B \ S5 := hv3_eq ▸ Finset.mem_singleton_self v3
  have hv3B : v3 ∈ B := (Finset.mem_sdiff.mp hv3_sdiff).1
  have hv3not : v3 ∉ S5 := (Finset.mem_sdiff.mp hv3_sdiff).2
  have hBeq : B = insert v3 S5 := by
    have hU : (B \ S5) ∪ S5 = B := Finset.sdiff_union_of_subset hS5_sub
    rw [hv3_eq, Finset.singleton_union] at hU; exact hU.symm
  have hv13_nadj : dist v1 v3 ≠ 1 := fun hd => by
    have hm : v3 ∈ (B.filter (fun y => dist v1 y = 1)).erase v0 :=
      Finset.mem_erase.mpr ⟨fun h => hv3not (h ▸ by simp [S5]), Finset.mem_filter.mpr ⟨hv3B, hd⟩⟩
    rw [hv2_eq, Finset.mem_singleton] at hm; exact hv3not (hm ▸ by simp [S5])
  have hv53_nadj : dist v5 v3 ≠ 1 := fun hd => by
    have hm : v3 ∈ (B.filter (fun y => dist v5 y = 1)).erase v0 :=
      Finset.mem_erase.mpr ⟨fun h => hv3not (h ▸ by simp [S5]), Finset.mem_filter.mpr ⟨hv3B, hd⟩⟩
    rw [hv4_eq, Finset.mem_singleton] at hm; exact hv3not (hm ▸ by simp [S5])
  apply hcritB.2.1
  refine ⟨fun x => if x.1 = v0 ∨ x.1 = v2 ∨ x.1 = v4 then ⟨0, by omega⟩ else ⟨1, by omega⟩, ?_⟩
  intro u v hd
  by_cases hu : u.1 = v0 ∨ u.1 = v2 ∨ u.1 = v4 <;> by_cases hv : v.1 = v0 ∨ v.1 = v2 ∨ v.1 = v4
  · exfalso
    rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv
    · rw [hu, hv] at hd; simp at hd
    · rw [hu, hv] at hd; exact hv02_nadj hd
    · rw [hu, hv] at hd; exact hv04_nadj hd
    · rw [hu, hv, _root_.dist_comm] at hd; exact hv02_nadj hd
    · rw [hu, hv] at hd; simp at hd
    · rw [hu, hv] at hd; exact hv24_nadj hd
    · rw [hu, hv, _root_.dist_comm] at hd; exact hv04_nadj hd
    · rw [hu, hv, _root_.dist_comm] at hd; exact hv24_nadj hd
    · rw [hu, hv] at hd; simp at hd
  · simp [hu, hv]
  · simp [hu, hv]
  · exfalso
    have hu6 : u.1 ∈ insert v3 S5 := hBeq ▸ u.2
    have hv6 : v.1 ∈ insert v3 S5 := hBeq ▸ v.2
    simp only [S5, Finset.mem_insert, Finset.mem_singleton] at hu6 hv6
    have hu135 : u.1 = v1 ∨ u.1 = v3 ∨ u.1 = v5 := by
      rcases hu6 with h | h | h | h | h | h
      · exact Or.inr (Or.inl h)
      · exact False.elim (hu (Or.inl h))
      · exact Or.inl h
      · exact False.elim (hu (Or.inr (Or.inl h)))
      · exact False.elim (hu (Or.inr (Or.inr h)))
      · exact Or.inr (Or.inr h)
    have hv135 : v.1 = v1 ∨ v.1 = v3 ∨ v.1 = v5 := by
      rcases hv6 with h | h | h | h | h | h
      · exact Or.inr (Or.inl h)
      · exact False.elim (hv (Or.inl h))
      · exact Or.inl h
      · exact False.elim (hv (Or.inr (Or.inl h)))
      · exact False.elim (hv (Or.inr (Or.inr h)))
      · exact Or.inr (Or.inr h)
    rcases hu135 with hu' | hu' | hu' <;> rcases hv135 with hv' | hv' | hv'
    · rw [hu', hv'] at hd; simp at hd
    · rw [hu', hv'] at hd; exact hv13_nadj hd
    · rw [hu', hv'] at hd; exact hv15_nadj hd
    · rw [hu', hv', _root_.dist_comm] at hd; exact hv13_nadj hd
    · rw [hu', hv'] at hd; simp at hd
    · rw [hu', hv', _root_.dist_comm] at hd; exact hv53_nadj hd
    · rw [hu', hv', _root_.dist_comm] at hd; exact hv15_nadj hd
    · rw [hu', hv'] at hd; exact hv53_nadj hd
    · rw [hu', hv'] at hd; simp at hd

private lemma c5_triple_li {d : ℕ} {r2 : ℝ} {b : Fin 5 → Space d}
    (hr2 : r2 < (1 : ℝ) / 2)
    (hinj : Function.Injective b)
    (hnorm : ∀ i : Fin 5, ‖b i‖ ^ 2 = r2)
    (hedge : ∀ i : Fin 5, dist (b i) (b (i + 1)) = 1)
    (hnonedge : ∀ i : Fin 5, dist (b i) (b (i + 2)) < 1)
    (k : Fin 5) :
    LinearIndependent ℝ ![liftVec r2 (b k), liftVec r2 (b (k + 1)), liftVec r2 (b (k + 2))] := by
  let u : Fin 5 → Space (d + 1) := fun i => liftVec r2 (b i)
  have hu_norm : ∀ i : Fin 5, ‖u i‖ = 1 := fun i => by
    have h1 := liftVec_norm_sq hr2 (hnorm i); nlinarith [norm_nonneg (u i)]
  have hu_orth : ∀ i : Fin 5, ⟪u i, u (i + 1)⟫ = 0 := fun i => by
    rw [liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm i) (hnorm (i + 1)), hedge i]; norm_num
  have hu_pos : ∀ i : Fin 5, 0 < ⟪u i, u (i + 2)⟫ := fun i => by
    rw [liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm i) (hnorm (i + 2))]
    nlinarith [hnonedge i, _root_.dist_nonneg (x := b i) (y := b (i + 2))]
  rw [Fintype.linearIndependent_iff]
  intro α hα
  have hsum : α 0 • u k + α 1 • u (k + 1) + α 2 • u (k + 2) = 0 := by
    simpa [Fin.sum_univ_three] using hα
  have h1 : α 1 = 0 := by
    have h0 : ⟪α 0 • u k + α 1 • u (k + 1) + α 2 • u (k + 2), u (k + 1)⟫ = 0 := by
      rw [hsum, inner_zero_left]
    have h23 : ⟪u (k + 2), u (k + 1)⟫ = 0 := by
      rw [real_inner_comm, show k + 2 = (k + 1) + 1 by rw [add_assoc]; rfl]; exact hu_orth (k + 1)
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, hu_orth k, h23, real_inner_self_eq_norm_sq, hu_norm (k + 1)] at h0
    linarith
  have h02 : α 0 • u k + α 2 • u (k + 2) = 0 := by rw [h1, zero_smul, add_zero] at hsum; exact hsum
  have hsq0 : ‖α 0 • u k + α 2 • u (k + 2)‖ ^ 2 = 0 := by rw [h02, norm_zero]; norm_num
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    hu_norm k, hu_norm (k + 2), mul_one, mul_one, sq_abs, sq_abs,
    real_inner_smul_left, real_inner_smul_right] at hsq0
  have hlt1 : ⟪u k, u (k + 2)⟫ < 1 := by
    rw [liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm k) (hnorm (k + 2))]
    have hne : b k ≠ b (k + 2) := fun h => by
      have h' := hinj h
      have h20 : (2 : Fin 5) = 0 := by
        have := congrArg (fun x => x - k) h'
        simpa using this.symm
      exact absurd h20 (by decide)
    nlinarith [_root_.dist_pos.mpr hne]
  have h0 : α 0 = 0 := by
    by_contra hne0
    have h2 := sq_nonneg (α 0 * ⟪u k, u (k + 2)⟫ + α 2)
    have hpos1 : 0 < 1 - ⟪u k, u (k + 2)⟫ ^ 2 := by nlinarith [hu_pos k, hlt1]
    have hpos2 : 0 < α 0 ^ 2 * (1 - ⟪u k, u (k + 2)⟫ ^ 2) := mul_pos (sq_pos_of_ne_zero hne0) hpos1
    nlinarith
  have h2 : α 2 = 0 := by rw [h0] at hsq0; nlinarith
  intro i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma c5_lift_dim_ge_three_and_conePolar {d : ℕ} {r2 : ℝ} {b : Fin 5 → Space d}
    (hr2 : r2 < (1 : ℝ) / 2)
    (hinj : Function.Injective b)
    (hnorm : ∀ i : Fin 5, ‖b i‖ ^ 2 = r2)
    (hedge : ∀ i : Fin 5, dist (b i) (b (i + 1)) = 1)
    (hnonedge : ∀ i : Fin 5, dist (b i) (b (i + 2)) < 1)
    (hdim_le : Module.finrank ℝ
      (Submodule.span ℝ ((liftVec r2) '' ((Finset.univ.image b : Finset (Space d)) : Set (Space d)))) ≤ 3) :
    Module.finrank ℝ
      (Submodule.span ℝ ((liftVec r2) '' ((Finset.univ.image b : Finset (Space d)) : Set (Space d)))) = 3 ∧
    IsConePolar r2 (Finset.univ.image b) := by
  let S : Finset (Space d) := Finset.univ.image b
  let U : Submodule ℝ (Space (d + 1)) := Submodule.span ℝ ((liftVec r2) '' (S : Set (Space d)))
  let u : Fin 5 → Space (d + 1) := fun i => liftVec r2 (b i)
  have hu_mem : ∀ i : Fin 5, u i ∈ U := fun i =>
    Submodule.subset_span ⟨b i, Finset.mem_image_of_mem b (Finset.mem_univ i), rfl⟩
  have hu_norm : ∀ i : Fin 5, ‖u i‖ = 1 := fun i => by
    have h1 := liftVec_norm_sq hr2 (hnorm i); nlinarith [norm_nonneg (u i)]
  have hu_orth : ∀ i : Fin 5, ⟪u i, u (i + 1)⟫ = 0 := fun i => by
    rw [liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm i) (hnorm (i + 1)), hedge i]; norm_num
  have hu_orth_symm : ∀ i : Fin 5, ⟪u (i + 1), u i⟫ = 0 := fun i => by rw [real_inner_comm]; exact hu_orth i
  have hu_pos : ∀ i : Fin 5, 0 < ⟪u i, u (i + 2)⟫ := fun i => by
    rw [liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm i) (hnorm (i + 2))]
    nlinarith [hnonedge i, _root_.dist_nonneg (x := b i) (y := b (i + 2))]
  have hu_le_one : ∀ i j : Fin 5, ⟪u i, u j⟫ ≤ 1 := fun i j => by
    have hcs := real_inner_le_norm (u i) (u j); rw [hu_norm i, hu_norm j, mul_one] at hcs; exact hcs
  have htriple_li : ∀ k : Fin 5, LinearIndependent ℝ ![u k, u (k + 1), u (k + 2)] :=
    fun k => c5_triple_li hr2 hinj hnorm hedge hnonedge k
  have hdim_ge : 3 ≤ Module.finrank ℝ U := by
    let V0 : Submodule ℝ (Space (d + 1)) := Submodule.span ℝ (Set.range ![u 0, u (0 + 1), u (0 + 2)])
    have hV0_le : V0 ≤ U := by
      rw [Submodule.span_le]; rintro z ⟨i, rfl⟩; fin_cases i <;> exact hu_mem _
    have hfinV0 : Module.finrank ℝ V0 = 3 := by rw [finrank_span_eq_card (htriple_li 0)]; simp
    rw [← hfinV0]; exact Submodule.finrank_mono hV0_le
  have hdim_eq : Module.finrank ℝ U = 3 := by dsimp only [U, S] at hdim_ge ⊢; omega
  refine ⟨hdim_eq, ?_⟩
  intro w hw hge
  have hge_u : ∀ i : Fin 5, 0 ≤ ⟪w, u i⟫ := fun i =>
    hge (b i) (Finset.mem_image_of_mem b (Finset.mem_univ i))
  obtain ⟨j, -, hj_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 5)) (fun i => ⟪w, u i⟫)
    ⟨0, Finset.mem_univ 0⟩
  let k : Fin 5 := j - 1
  have hk1 : k + 1 = j := sub_add_cancel j 1
  let Vk : Submodule ℝ (Space (d + 1)) := Submodule.span ℝ (Set.range ![u k, u (k + 1), u (k + 2)])
  have hVk_le : Vk ≤ U := by
    rw [Submodule.span_le]; rintro z ⟨i, rfl⟩; fin_cases i <;> exact hu_mem _
  have hVk_eq : Vk = U := by
    apply Submodule.eq_of_le_of_finrank_eq hVk_le
    rw [finrank_span_eq_card (htriple_li k), hdim_eq]; simp
  have hw_Vk : w ∈ Vk := hVk_eq.symm ▸ hw
  rw [Submodule.mem_span_range_iff_exists_fun] at hw_Vk
  rcases hw_Vk with ⟨α, hα⟩
  have hw_eq : w = α 0 • u k + α 1 • u (k + 1) + α 2 • u (k + 2) := by
    simpa [Fin.sum_univ_three] using hα.symm
  have hα1_eq : α 1 = ⟪w, u (k + 1)⟫ := by
    have h23 : ⟪u (k + 2), u (k + 1)⟫ = 0 := by
      rw [show k + 2 = (k + 1) + 1 by rw [add_assoc]; rfl]; exact hu_orth_symm (k + 1)
    rw [hw_eq, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, hu_orth k, h23, real_inner_self_eq_norm_sq, hu_norm (k + 1)]
    ring
  have hα1_nn : 0 ≤ α 1 := by rw [hα1_eq]; exact hge_u (k + 1)
  have hα0_nn : 0 ≤ α 0 := by
    have h23 : ⟪u (k + 2), u (k + 3)⟫ = 0 := by
      rw [show k + 3 = (k + 2) + 1 by rw [add_assoc]; rfl]; exact hu_orth (k + 2)
    have hdot : ⟪w, u (k + 3)⟫ = α 0 * ⟪u k, u (k + 3)⟫ + α 1 * ⟪u (k + 1), u (k + 3)⟫ := by
      rw [hw_eq, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, h23]; ring
    have hmin : α 1 ≤ ⟪w, u (k + 3)⟫ := by
      rw [hα1_eq, hk1]; exact hj_min (k + 3) (Finset.mem_univ _)
    have hpos03 : 0 < ⟪u k, u (k + 3)⟫ := by
      rw [real_inner_comm]
      have h03 : (k + 3) + 2 = k := by rw [add_assoc]; simp
      have h' := hu_pos (k + 3)
      rwa [h03] at h'
    have hle1 : ⟪u (k + 1), u (k + 3)⟫ ≤ 1 := hu_le_one (k + 1) (k + 3)
    nlinarith
  have hα2_nn : 0 ≤ α 2 := by
    have h04 : ⟪u k, u (k + 4)⟫ = 0 := by
      have h41 : (k + 4) + 1 = k := by rw [add_assoc]; simp
      have h' := hu_orth_symm (k + 4)
      rwa [h41] at h'
    have hdot : ⟪w, u (k + 4)⟫ = α 1 * ⟪u (k + 1), u (k + 4)⟫ + α 2 * ⟪u (k + 2), u (k + 4)⟫ := by
      rw [hw_eq, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, h04]; ring
    have hmin : α 1 ≤ ⟪w, u (k + 4)⟫ := by
      rw [hα1_eq, hk1]; exact hj_min (k + 4) (Finset.mem_univ _)
    have hpos24 : 0 < ⟪u (k + 2), u (k + 4)⟫ := by
      rw [show k + 4 = (k + 2) + 2 by rw [add_assoc]; rfl]
      exact hu_pos (k + 2)
    have hle1 : ⟪u (k + 1), u (k + 4)⟫ ≤ 1 := hu_le_one (k + 1) (k + 4)
    nlinarith
  have ht_nn : 0 ≤ Real.sqrt (1 - 2 * r2) := Real.sqrt_nonneg _
  have ht_sq : Real.sqrt (1 - 2 * r2) ^ 2 = 1 - 2 * r2 := Real.sq_sqrt (by linarith)
  have hwe : ⟪w, eLast d⟫ = (α 0 + α 1 + α 2) * Real.sqrt (1 - 2 * r2) := by
    rw [hw_eq, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, liftVec_inner_eLast, liftVec_inner_eLast, liftVec_inner_eLast]
    ring
  have hnorm_le : ‖w‖ ≤ α 0 + α 1 + α 2 := by
    calc
      ‖w‖ = ‖(α 0 • u k + α 1 • u (k + 1)) + α 2 • u (k + 2)‖ := by rw [hw_eq]
      _ ≤ ‖α 0 • u k + α 1 • u (k + 1)‖ + ‖α 2 • u (k + 2)‖ := norm_add_le _ _
      _ ≤ (‖α 0 • u k‖ + ‖α 1 • u (k + 1)‖) + ‖α 2 • u (k + 2)‖ := by linarith [norm_add_le (α 0 • u k) (α 1 • u (k + 1))]
      _ = α 0 + α 1 + α 2 := by
        simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα0_nn, abs_of_nonneg hα1_nn,
          abs_of_nonneg hα2_nn, hu_norm, mul_one]
  refine ⟨?_, ?_⟩
  · rw [hwe]; exact mul_nonneg (by linarith) ht_nn
  · rw [hwe, mul_pow, ht_sq]
    have hsq : ‖w‖ ^ 2 ≤ (α 0 + α 1 + α 2) ^ 2 := by nlinarith [norm_nonneg w]
    nlinarith [show 0 ≤ 1 - 2 * r2 by linarith]

private lemma clique_saturation {d : ℕ} {r2 : ℝ} {X K : Finset (Space d)}
    (hd_pos : 1 ≤ d)
    (hKsub : K ⊆ X) (hKcard : K.card = d + 1)
    (hnorm : ∀ x ∈ X, ‖x‖ ^ 2 = r2)
    (hdiam : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ 1)
    (hclique : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist x y = 1) :
    X = K := by
  have hd1_pos : (0 : ℝ) < (d + 1 : ℝ) := by positivity
  have hinner_eq : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → ⟪u, v⟫ = r2 - (1 : ℝ) / 2 := by
    intro u hu v hv huv
    have h1 : ‖u - v‖ ^ 2 = 1 := by rw [← dist_eq_norm, hclique u hu v hv huv]; norm_num
    have h2 := norm_sub_sq_real u v
    rw [hnorm u (hKsub hu), hnorm v (hKsub hv)] at h2
    linarith
  have hKne : K.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u0, hu0⟩ := hKne
  let S : Finset (Space d) := K.erase u0
  have hScard : S.card = d := by rw [Finset.card_erase_of_mem hu0, hKcard]; omega
  let W : Submodule ℝ (Space d) := Submodule.span ℝ (Set.range (fun u : S => u.1 - u0))
  have hli : LinearIndependent ℝ (fun u : S => u.1 - u0) := by
    rw [Fintype.linearIndependent_iff]
    intro α hα
    have hinner_diff : ∀ u v : S,
        ⟪u.1 - u0, v.1 - u0⟫ = if u = v then (1 : ℝ) else (1 : ℝ) / 2 := by
      intro u v
      have huK : u.1 ∈ K := Finset.mem_of_mem_erase u.2
      have hvK : v.1 ∈ K := Finset.mem_of_mem_erase v.2
      have hu0' : u.1 ≠ u0 := (Finset.mem_erase.mp u.2).1
      have hv0' : v.1 ≠ u0 := (Finset.mem_erase.mp v.2).1
      by_cases huv : u = v
      · subst huv
        simp only [ite_true, real_inner_self_eq_norm_sq]
        rw [← dist_eq_norm, hclique u.1 huK u0 hu0 hu0']; norm_num
      · simp only [if_neg huv]
        have huv' : u.1 ≠ v.1 := fun h => huv (Subtype.ext h)
        have h1 : ‖u.1 - u0‖ ^ 2 = 1 := by rw [← dist_eq_norm, hclique u.1 huK u0 hu0 hu0']; norm_num
        have h2 : ‖v.1 - u0‖ ^ 2 = 1 := by rw [← dist_eq_norm, hclique v.1 hvK u0 hu0 hv0']; norm_num
        have h3 : ‖(u.1 - u0) - (v.1 - u0)‖ ^ 2 = 1 := by
          have : (u.1 - u0) - (v.1 - u0) = u.1 - v.1 := by abel
          rw [this, ← dist_eq_norm, hclique u.1 huK v.1 hvK huv']; norm_num
        have h4 := norm_sub_sq_real (u.1 - u0) (v.1 - u0)
        linarith
    have hzero : ‖∑ u : S, α u • (u.1 - u0)‖ ^ 2 = 0 := by rw [hα, norm_zero]; norm_num
    rw [← real_inner_self_eq_norm_sq, sum_inner] at hzero
    have hexp :
        (∑ u : S, ⟪α u • (u.1 - u0), ∑ v : S, α v • (v.1 - u0)⟫) =
        ((1 : ℝ) / 2) * (∑ u : S, (α u) ^ 2) + ((1 : ℝ) / 2) * (∑ u : S, α u) ^ 2 := by
      have h1 :
          (∑ u : S, ⟪α u • (u.1 - u0), ∑ v : S, α v • (v.1 - u0)⟫) =
          ∑ u : S, ∑ v : S, α u * α v * (if u = v then (1 : ℝ) else (1 : ℝ) / 2) := by
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [inner_sum]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [real_inner_smul_left, real_inner_smul_right, hinner_diff u v]
        ring
      rw [h1]
      have h2 :
          (∑ u : S, ∑ v : S, α u * α v * (if u = v then (1 : ℝ) else (1 : ℝ) / 2)) =
          ∑ u : S, ∑ v : S,
            (((1 : ℝ) / 2) * (if u = v then (α u) ^ 2 else 0) + ((1 : ℝ) / 2) * (α u * α v)) := by
        refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
        by_cases huv : u = v
        · subst huv; simp; ring
        · simp [if_neg huv]; ring
      rw [h2]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl (fun u _ => ?_)
        simp
      · congr 1
        rw [sq, Finset.sum_mul]
    rw [hexp] at hzero
    have hsum_sq_zero : ∑ u : S, (α u) ^ 2 = 0 := by
      have hnn1 : 0 ≤ ∑ u : S, (α u) ^ 2 := Finset.sum_nonneg (fun u _ => sq_nonneg _)
      have hnn2 : 0 ≤ (∑ u : S, α u) ^ 2 := sq_nonneg _
      linarith
    intro u
    have hle : (α u) ^ 2 ≤ ∑ v : S, (α v) ^ 2 :=
      Finset.single_le_sum (f := fun v => (α v) ^ 2) (fun v _ => sq_nonneg _) (Finset.mem_univ u)
    have hsq0 : (α u) ^ 2 = 0 := le_antisymm (hle.trans hsum_sq_zero.le) (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq0
  have hW_top : W = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hfin : Module.finrank ℝ W = Fintype.card S := finrank_span_eq_card hli
    rw [hfin, Fintype.card_coe, hScard, finrank_euclideanSpace_fin]
  let c : Space d := ∑ v ∈ K, v
  have hc_inner : ∀ u ∈ K, ⟪u, c⟫ = (d + 1 : ℝ) * r2 - (d : ℝ) / 2 := by
    intro u hu
    simp only [c, inner_sum]
    rw [← Finset.add_sum_erase K (fun v => ⟪u, v⟫) hu, real_inner_self_eq_norm_sq, hnorm u (hKsub hu)]
    have hrest : ∑ v ∈ K.erase u, ⟪u, v⟫ = (d : ℝ) * (r2 - (1 : ℝ) / 2) := by
      calc
        ∑ v ∈ K.erase u, ⟪u, v⟫ = ∑ _v ∈ K.erase u, (r2 - (1 : ℝ) / 2) :=
          Finset.sum_congr rfl (fun v hv => hinner_eq u hu v (Finset.mem_of_mem_erase hv)
            (Finset.mem_erase.mp hv).1.symm)
        _ = ((K.erase u).card : ℝ) * (r2 - (1 : ℝ) / 2) := by simp; ring
        _ = (d : ℝ) * (r2 - (1 : ℝ) / 2) := by
          rw [Finset.card_erase_of_mem hu, hKcard]; norm_num
    rw [hrest]
    ring
  have hc_orth_W : ∀ w ∈ W, ⟪w, c⟫ = 0 := by
    intro w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨u, rfl⟩
      rw [inner_sub_left, hc_inner u.1 (Finset.mem_of_mem_erase u.2), hc_inner u0 hu0, sub_self]
    · simp
    · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
    · intro r x _ hx; rw [real_inner_smul_left, hx, mul_zero]
  have hc_zero : c = 0 := by
    have hcc : ⟪c, c⟫ = 0 := hc_orth_W c (hW_top.symm ▸ Submodule.mem_top)
    exact inner_self_eq_zero.mp hcc
  have hr2_eq : r2 = (d : ℝ) / (2 * (d + 1 : ℝ)) := by
    have h0 := hc_inner u0 hu0
    rw [hc_zero, inner_zero_right] at h0
    field_simp [hd1_pos.ne']
    linarith
  have hinner_val : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → ⟪u, v⟫ = -((1 : ℝ) / (2 * (d + 1 : ℝ))) := by
    intro u hu v hv huv
    rw [hinner_eq u hu v hv huv, hr2_eq]
    field_simp [hd1_pos.ne']
    ring
  have hframe_vec : ∀ z : Space d, ∑ v ∈ K, ⟪z, v⟫ • v = ((1 : ℝ) / 2) • z := by
    have honK : ∀ u ∈ K, ∑ v ∈ K, ⟪u, v⟫ • v = ((1 : ℝ) / 2) • u := by
      intro u hu
      rw [← Finset.add_sum_erase K (fun v => ⟪u, v⟫ • v) hu,
        real_inner_self_eq_norm_sq, hnorm u (hKsub hu), hr2_eq]
      have hrest :
          ∑ v ∈ K.erase u, ⟪u, v⟫ • v = (-((1 : ℝ) / (2 * (d + 1 : ℝ)))) • ∑ v ∈ K.erase u, v := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl (fun v hv => ?_)
        rw [hinner_val u hu v (Finset.mem_of_mem_erase hv) (Finset.mem_erase.mp hv).1.symm]
      have hsum_er : ∑ v ∈ K.erase u, v = -u := by
        have hadd := Finset.add_sum_erase K (fun v => v) hu
        change u + ∑ v ∈ K.erase u, v = c at hadd
        rw [hc_zero] at hadd
        exact eq_neg_of_add_eq_zero_right hadd
      rw [hrest, hsum_er, smul_neg, ← sub_eq_add_neg, ← sub_smul]
      congr 1
      field_simp [hd1_pos.ne']
      ring
    intro z
    have hzW : z ∈ W := hW_top.symm ▸ Submodule.mem_top
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hzW
    · rintro _ ⟨u, rfl⟩
      have huK := Finset.mem_of_mem_erase u.2
      have h1 := honK u.1 huK
      have h2 := honK u0 hu0
      calc
        ∑ v ∈ K, ⟪u.1 - u0, v⟫ • v = ∑ v ∈ K, (⟪u.1, v⟫ • v - ⟪u0, v⟫ • v) := by
          refine Finset.sum_congr rfl (fun v _ => ?_)
          rw [inner_sub_left, sub_smul]
        _ = (∑ v ∈ K, ⟪u.1, v⟫ • v) - (∑ v ∈ K, ⟪u0, v⟫ • v) := by rw [Finset.sum_sub_distrib]
        _ = ((1 : ℝ) / 2) • u.1 - ((1 : ℝ) / 2) • u0 := by rw [h1, h2]
        _ = ((1 : ℝ) / 2) • (u.1 - u0) := (smul_sub _ _ _).symm
    · simp
    · intro x y _ _ hx hy
      calc
        ∑ v ∈ K, ⟪x + y, v⟫ • v = ∑ v ∈ K, (⟪x, v⟫ • v + ⟪y, v⟫ • v) := by
          refine Finset.sum_congr rfl (fun v _ => ?_)
          rw [inner_add_left, add_smul]
        _ = (∑ v ∈ K, ⟪x, v⟫ • v) + (∑ v ∈ K, ⟪y, v⟫ • v) := by rw [Finset.sum_add_distrib]
        _ = ((1 : ℝ) / 2) • x + ((1 : ℝ) / 2) • y := by rw [hx, hy]
        _ = ((1 : ℝ) / 2) • (x + y) := (smul_add _ _ _).symm
    · intro r x _ hx
      calc
        ∑ v ∈ K, ⟪r • x, v⟫ • v = ∑ v ∈ K, r • (⟪x, v⟫ • v) := by
          refine Finset.sum_congr rfl (fun v _ => ?_)
          rw [real_inner_smul_left, mul_smul]
        _ = r • ∑ v ∈ K, ⟪x, v⟫ • v := by rw [Finset.smul_sum]
        _ = r • (((1 : ℝ) / 2) • x) := by rw [hx]
        _ = ((1 : ℝ) / 2) • (r • x) := smul_comm r ((1 : ℝ) / 2) x
  have hframe_sq : ∀ z : Space d, ∑ v ∈ K, ⟪z, v⟫ ^ 2 = ((1 : ℝ) / 2) * ‖z‖ ^ 2 := by
    intro z
    have h1 := congrArg (fun w => ⟪z, w⟫) (hframe_vec z)
    simp only [inner_sum, real_inner_smul_right, real_inner_self_eq_norm_sq] at h1
    simpa only [sq] using h1
  apply Finset.Subset.antisymm _ hKsub
  intro z hz
  let a : Space d → ℝ := fun v => ⟪z, v⟫ + 1 / (2 * (d + 1 : ℝ))
  have ha_nonneg : ∀ v ∈ K, 0 ≤ a v := by
    intro v hv
    have hdle : ‖z - v‖ ^ 2 ≤ 1 := by
      rw [← dist_eq_norm]
      nlinarith [hdiam z hz v (hKsub hv), _root_.dist_nonneg (x := z) (y := v)]
    have h2 := norm_sub_sq_real z v
    rw [hnorm z hz, hnorm v (hKsub hv), hr2_eq] at h2
    simp only [a]
    have hfrac : (d : ℝ) / (2 * (d + 1 : ℝ)) - 1 / 2 = -(1 / (2 * (d + 1 : ℝ))) := by
      field_simp [hd1_pos.ne']; ring
    linarith
  have ha_sum : ∑ v ∈ K, a v = (1 : ℝ) / 2 := by
    simp only [a, Finset.sum_add_distrib]
    have h1 : ∑ v ∈ K, ⟪z, v⟫ = 0 := by rw [← inner_sum]; change ⟪z, c⟫ = 0; rw [hc_zero, inner_zero_right]
    rw [h1, zero_add, Finset.sum_const, nsmul_eq_mul, hKcard]
    push_cast
    field_simp [hd1_pos.ne']
  have ha_sq : ∑ v ∈ K, (a v) ^ 2 = (1 : ℝ) / 4 := by
    have hexp : ∑ v ∈ K, (a v) ^ 2 =
        (∑ v ∈ K, ⟪z, v⟫ ^ 2) + (1 / (d + 1 : ℝ)) * (∑ v ∈ K, ⟪z, v⟫) +
        (K.card : ℝ) * (1 / (2 * (d + 1 : ℝ))) ^ 2 := by
      have h1 : ∑ v ∈ K, (a v) ^ 2 =
          ∑ v ∈ K, (⟪z, v⟫ ^ 2 + (1 / (d + 1 : ℝ)) * ⟪z, v⟫ + (1 / (2 * (d + 1 : ℝ))) ^ 2) := by
        refine Finset.sum_congr rfl (fun v _ => ?_)
        simp only [a]; field_simp [hd1_pos.ne']; ring
      rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul]
    rw [hexp, hframe_sq z, hnorm z hz, hr2_eq, hKcard]
    have h1 : ∑ v ∈ K, ⟪z, v⟫ = 0 := by rw [← inner_sum]; change ⟪z, c⟫ = 0; rw [hc_zero, inner_zero_right]
    rw [h1, mul_zero, add_zero]
    push_cast
    field_simp [hd1_pos.ne']
    ring
  have hcross_zero : ∑ v ∈ K, ∑ w ∈ K.erase v, a v * a w = 0 := by
    have hsq_sum : (∑ v ∈ K, a v) ^ 2 = (∑ v ∈ K, (a v) ^ 2) + ∑ v ∈ K, ∑ w ∈ K.erase v, a v * a w := by
      rw [sq, Finset.sum_mul]
      calc
        ∑ v ∈ K, a v * ∑ w ∈ K, a w = ∑ v ∈ K, ((a v) ^ 2 + ∑ w ∈ K.erase v, a v * a w) := by
          refine Finset.sum_congr rfl (fun v hv => ?_)
          rw [Finset.mul_sum, ← Finset.add_sum_erase K (fun w => a v * a w) hv, sq]
        _ = (∑ v ∈ K, (a v) ^ 2) + ∑ v ∈ K, ∑ w ∈ K.erase v, a v * a w := Finset.sum_add_distrib
    rw [ha_sum, ha_sq] at hsq_sum
    linarith
  have hex_pos : ∃ v0 ∈ K, 0 < a v0 := by
    by_contra hall
    push Not at hall
    have hle0 : ∑ v ∈ K, a v ≤ 0 := Finset.sum_nonpos (fun v hv => hall v hv)
    linarith
  obtain ⟨v0, hv0, hv0_pos⟩ := hex_pos
  have hother_zero : ∀ w ∈ K.erase v0, a w = 0 := by
    intro w hw
    have hwK := Finset.mem_of_mem_erase hw
    have hterm_le : a v0 * a w ≤ ∑ v ∈ K, ∑ u ∈ K.erase v, a v * a u := by
      have h1 : a v0 * a w ≤ ∑ u ∈ K.erase v0, a v0 * a u :=
        Finset.single_le_sum (f := fun u => a v0 * a u)
          (fun u hu => mul_nonneg (ha_nonneg v0 hv0) (ha_nonneg u (Finset.mem_of_mem_erase hu))) hw
      have h2 : ∑ u ∈ K.erase v0, a v0 * a u ≤ ∑ v ∈ K, ∑ u ∈ K.erase v, a v * a u :=
        Finset.single_le_sum (f := fun v => ∑ u ∈ K.erase v, a v * a u)
          (fun v hv => Finset.sum_nonneg (fun u hu =>
            mul_nonneg (ha_nonneg v hv) (ha_nonneg u (Finset.mem_of_mem_erase hu)))) hv0
      exact h1.trans h2
    have hmul0 : a v0 * a w = 0 :=
      le_antisymm (hterm_le.trans hcross_zero.le) (mul_nonneg (ha_nonneg v0 hv0) (ha_nonneg w hwK))
    exact (mul_eq_zero.mp hmul0).resolve_left hv0_pos.ne'
  have hav0 : a v0 = (1 : ℝ) / 2 := by
    have h1 := Finset.add_sum_erase K a hv0
    rw [ha_sum] at h1
    have h2 : ∑ w ∈ K.erase v0, a w = 0 := Finset.sum_eq_zero hother_zero
    linarith
  have hzv0 : ⟪z, v0⟫ = r2 := by
    simp only [a] at hav0
    rw [hr2_eq]
    field_simp [hd1_pos.ne'] at hav0 ⊢
    linarith
  have hdist0 : ‖z - v0‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hnorm z hz, hnorm v0 (hKsub hv0), hzv0]
    ring
  have hzeq : z = v0 := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdist0))
  rw [hzeq]
  exact hv0

private lemma isConePolar_join {d : ℕ} {r2 : ℝ} {A B : Finset (Space d)}
    (hr2 : r2 < (1 : ℝ) / 2)
    (hnormA : ∀ a ∈ A, ‖a‖ ^ 2 = r2) (hnormB : ∀ b ∈ B, ‖b‖ ^ 2 = r2)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, dist a b = 1)
    (hpolA : IsConePolar r2 A) (hpolB : IsConePolar r2 B) :
    IsConePolar r2 (A ∪ B) := by
  let UA : Submodule ℝ (Space (d + 1)) := Submodule.span ℝ ((liftVec r2) '' (A : Set (Space d)))
  let UB : Submodule ℝ (Space (d + 1)) := Submodule.span ℝ ((liftVec r2) '' (B : Set (Space d)))
  have hUA_UB_orth : ∀ u ∈ UA, ∀ v ∈ UB, ⟪u, v⟫ = 0 := by
    intro u hu v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨a, ha, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨b, hb, rfl⟩
        rw [liftVec_inner_eq_one_sub_dist_sq hr2 (hnormA a ha) (hnormB b hb), hAB a ha b hb]
        norm_num
      · simp
      · intro y1 y2 _ _ h1 h2; rw [inner_add_right, h1, h2, add_zero]
      · intro r y _ h1; rw [real_inner_smul_right, h1, mul_zero]
    · simp
    · intro x1 x2 _ _ h1 h2; rw [inner_add_left, h1, h2, add_zero]
    · intro r x _ h1; rw [real_inner_smul_left, h1, mul_zero]
  intro w hw hge
  have hspan_eq : Submodule.span ℝ ((liftVec r2) '' ((A ∪ B : Finset (Space d)) : Set (Space d))) = UA ⊔ UB := by
    rw [Finset.coe_union, Set.image_union, Submodule.span_union]
  rw [hspan_eq] at hw
  rcases Submodule.mem_sup.mp hw with ⟨wA, hwA, wB, hwB, hwEq⟩
  have hA_ge : ∀ a ∈ A, 0 ≤ ⟪wA, liftVec r2 a⟫ := by
    intro a ha
    have h0 : ⟪wB, liftVec r2 a⟫ = 0 := by
      rw [real_inner_comm]
      exact hUA_UB_orth (liftVec r2 a) (Submodule.subset_span ⟨a, ha, rfl⟩) wB hwB
    have h1 := hge a (Finset.mem_union_left B ha)
    rw [← hwEq, inner_add_left, h0, add_zero] at h1
    exact h1
  have hB_ge : ∀ b ∈ B, 0 ≤ ⟪wB, liftVec r2 b⟫ := by
    intro b hb
    have h0 : ⟪wA, liftVec r2 b⟫ = 0 :=
      hUA_UB_orth wA hwA (liftVec r2 b) (Submodule.subset_span ⟨b, hb, rfl⟩)
    have h1 := hge b (Finset.mem_union_right A hb)
    rw [← hwEq, inner_add_left, h0, zero_add] at h1
    exact h1
  obtain ⟨hAe_nn, hAnorm⟩ := hpolA wA hwA hA_ge
  obtain ⟨hBe_nn, hBnorm⟩ := hpolB wB hwB hB_ge
  have hwe : ⟪w, eLast d⟫ = ⟪wA, eLast d⟫ + ⟪wB, eLast d⟫ := by
    rw [← hwEq, inner_add_left]
  have hwnorm : ‖w‖ ^ 2 = ‖wA‖ ^ 2 + ‖wB‖ ^ 2 := by
    rw [← hwEq, norm_add_sq_real, hUA_UB_orth wA hwA wB hwB]; ring
  refine ⟨by rw [hwe]; linarith, ?_⟩
  rw [hwe, hwnorm]
  nlinarith

private lemma lift_dim_join {d : ℕ} {r2 : ℝ} {A B : Finset (Space d)}
    (hr2 : r2 < (1 : ℝ) / 2)
    (hnormA : ∀ a ∈ A, ‖a‖ ^ 2 = r2) (hnormB : ∀ b ∈ B, ‖b‖ ^ 2 = r2)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, dist a b = 1) :
    Module.finrank ℝ (Submodule.span ℝ ((liftVec r2) '' ((A ∪ B : Finset (Space d)) : Set (Space d)))) =
    Module.finrank ℝ (Submodule.span ℝ ((liftVec r2) '' (A : Set (Space d)))) +
    Module.finrank ℝ (Submodule.span ℝ ((liftVec r2) '' (B : Set (Space d)))) := by
  let UA : Submodule ℝ (Space (d + 1)) := Submodule.span ℝ ((liftVec r2) '' (A : Set (Space d)))
  let UB : Submodule ℝ (Space (d + 1)) := Submodule.span ℝ ((liftVec r2) '' (B : Set (Space d)))
  have hUA_UB_orth : ∀ u ∈ UA, ∀ v ∈ UB, ⟪u, v⟫ = 0 := by
    intro u hu v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨a, ha, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨b, hb, rfl⟩
        rw [liftVec_inner_eq_one_sub_dist_sq hr2 (hnormA a ha) (hnormB b hb), hAB a ha b hb]
        norm_num
      · simp
      · intro y1 y2 _ _ h1 h2; rw [inner_add_right, h1, h2, add_zero]
      · intro r y _ h1; rw [real_inner_smul_right, h1, mul_zero]
    · simp
    · intro x1 x2 _ _ h1 h2; rw [inner_add_left, h1, h2, add_zero]
    · intro r x _ h1; rw [real_inner_smul_left, h1, mul_zero]
  have hdisj : Disjoint UA UB := by
    rw [Submodule.disjoint_def]
    intro z hzA hzB; exact inner_self_eq_zero.mp (hUA_UB_orth z hzA z hzB)
  have hspan_eq : Submodule.span ℝ ((liftVec r2) '' ((A ∪ B : Finset (Space d)) : Set (Space d))) = UA ⊔ UB := by
    rw [Finset.coe_union, Set.image_union, Submodule.span_union]
  rw [hspan_eq]
  have h := Submodule.finrank_sup_add_finrank_inf_eq UA UB
  rw [disjoint_iff.mp hdisj, finrank_bot, add_zero] at h
  exact h

private lemma unit_on_line {u v w : Space 8} (hu : ‖u‖ ^ 2 = 1)
    (hv : ‖v‖ ^ 2 = 1) (hw : ‖w‖ ^ 2 = 1) (hvw : v ≠ w)
    {t : ℝ} (hline : u - w = t • (v - w)) : u = w ∨ u = v := by
  have hu' : ‖u - w‖ ^ 2 = -2 * ⟪u - w, w⟫ := by
    rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, hu, hw]
    ring
  have hv' : ‖v - w‖ ^ 2 = -2 * ⟪v - w, w⟫ := by
    rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, hv, hw]
    ring
  rw [hline, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left] at hu'
  have ht : t ^ 2 = t := by
    apply mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hvw)))
    calc
      t ^ 2 * ‖v - w‖ ^ 2 = -2 * (t * ⟪v - w, w⟫) := hu'
      _ = t * ‖v - w‖ ^ 2 := by rw [hv']; ring
  have ht' : t * (t - 1) = 0 := by nlinarith only [ht]
  rcases mul_eq_zero.mp ht' with rfl | heq
  · left
    rw [zero_smul, sub_eq_zero] at hline
    exact hline
  · right
    have ht1 : t = 1 := sub_eq_zero.mp heq
    rw [ht1, one_smul] at hline
    exact sub_left_inj.mp hline

private lemma affine_relation_three {u v w : Space 8}
    (hu : ‖u‖ ^ 2 = 1) (hv : ‖v‖ ^ 2 = 1) (hw : ‖w‖ ^ 2 = 1)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (a b c : ℝ) (habc : a + b + c = 0) (h : a • u + b • v + c • w = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hc : c = -(a + b) := by linarith
  have hdiff : a • (u - w) + b • (v - w) = 0 := by
    rw [hc] at h
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, sub_eq_add_neg, ← neg_smul]
    exact h
  have ha : a = 0 := by
    by_contra hane
    have hline : u - w = (a⁻¹ * -b) • (v - w) := by
      have hswap : a • (u - w) = (-b) • (v - w) := by
        rw [neg_smul]
        exact eq_neg_of_add_eq_zero_left hdiff
      calc
        u - w = a⁻¹ • (a • (u - w)) := by rw [smul_smul, inv_mul_cancel₀ hane, one_smul]
        _ = (a⁻¹ * -b) • (v - w) := by rw [hswap, smul_smul]
    exact (unit_on_line hu hv hw hvw hline).elim huw huv
  have hb : b = 0 := by
    rw [ha, zero_smul, zero_add] at hdiff
    exact (smul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hvw)
  exact ⟨ha, hb, by linarith⟩

private lemma small_block_li {m : ℕ} (hm : m ≤ 3) {u : Fin m → Space 8}
    (hn : ∀ i, ‖u i‖ ^ 2 = 1) (hinj : Function.Injective u)
    (p : Space 8) {t : ℝ} (ht : t ≠ 0) (hp : ∀ i, ⟪u i, p⟫ = t) :
    LinearIndependent ℝ u := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have hsum : ∑ i, a i = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_right ht
    rw [Finset.sum_mul]
    simpa only [sum_inner, real_inner_smul_left, hp, inner_zero_left] using
      congrArg (fun z : Space 8 => ⟪z, p⟫) ha
  interval_cases m
  · intro i
    exact Fin.elim0 i
  · intro i
    fin_cases i
    simpa using hsum
  · rw [Fin.sum_univ_two] at hsum ha
    have h1 : a 1 = -a 0 := by linarith
    rw [h1, neg_smul, ← sub_eq_add_neg, ← smul_sub] at ha
    have hne : u 0 - u 1 ≠ 0 := sub_ne_zero.mpr (fun h => (by decide +kernel : (0 : Fin 2) ≠ 1) (hinj h))
    have h0 := (smul_eq_zero.mp ha).resolve_right hne
    intro i
    fin_cases i
    · exact h0
    · change a 1 = 0; linarith
  · rw [Fin.sum_univ_three] at hsum ha
    have h := affine_relation_three (hn 0) (hn 1) (hn 2)
      (fun h => (by decide +kernel : (0 : Fin 3) ≠ 1) (hinj h))
      (fun h => (by decide +kernel : (0 : Fin 3) ≠ 2) (hinj h))
      (fun h => (by decide +kernel : (1 : Fin 3) ≠ 2) (hinj h)) _ _ _ hsum ha
    intro i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2

private lemma lift_injective (r2 : ℝ) : Function.Injective (liftVec (d := 7) r2) := by
  intro x y h
  ext i
  have hxy := congrArg (fun z : Space 8 => z i.castSucc) h
  simp only [liftVec, euclid_symm_apply, Fin.val_castSucc, dif_pos i.2, Fin.eta] at hxy
  exact mul_left_cancel₀ (ne_of_gt (Real.sqrt_pos.2 (by norm_num))) hxy

private noncomputable def blockSpan (r : ℝ) (B : Finset (Space 7)) : Submodule ℝ (Space 8) :=
  Submodule.span ℝ (liftVec r '' (B : Set (Space 7)))

private noncomputable abbrev blockRank (r : ℝ) (B : Finset (Space 7)) :=
  Module.finrank ℝ (blockSpan r B)

private lemma lift_mem_block {r : ℝ} {B : Finset (Space 7)} {b : Space 7} (hb : b ∈ B) :
    liftVec r b ∈ blockSpan r B := Submodule.subset_span ⟨b, hb, rfl⟩

private lemma blockRank_mono {r : ℝ} {A B : Finset (Space 7)} (h : A ⊆ B) :
    blockRank r A ≤ blockRank r B :=
  Submodule.finrank_mono (Submodule.span_mono (Set.image_mono h))

private lemma blockRank_ge {r : ℝ} {B : Finset (Space 7)} (hr : r < 1 / 2)
    (hn : ∀ b ∈ B, ‖b‖ ^ 2 = r) :
    min 3 B.card ≤ blockRank r B := by
  obtain ⟨A, hA, hc⟩ := Finset.exists_subset_card_eq (min_le_right 3 B.card)
  let e : Fin (min 3 B.card) ≃ A := (finCongr hc.symm).trans A.equivFin.symm
  let v (i : Fin (min 3 B.card)) : blockSpan r B :=
    ⟨liftVec r (e i).1, lift_mem_block (hA (e i).2)⟩
  have hli : LinearIndependent ℝ (fun i => (v i : Space 8)) :=
    small_block_li (min_le_left _ _) (fun i => liftVec_norm_sq hr (hn _ (hA (e i).2)))
      ((lift_injective r).comp (Subtype.val_injective.comp e.injective))
      (eLast 7) (ne_of_gt (Real.sqrt_pos.2 (by linarith))) (fun i => liftVec_inner_eLast _ _)
  have hv : LinearIndependent ℝ v := LinearIndependent.of_comp (blockSpan r B).subtype hli
  simpa using hv.fintype_card_le_finrank

private lemma blockRank_cross {r : ℝ} {A B : Finset (Space 7)}
    (hr : r < 1 / 2) (hnA : ∀ a ∈ A, ‖a‖ ^ 2 = r) (hnB : ∀ b ∈ B, ‖b‖ ^ 2 = r)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, dist a b = 1) :
    blockRank r A + blockRank r B ≤ 8 := by
  have he := lift_dim_join hr hnA hnB hAB
  change blockRank r (A ∪ B) = blockRank r A + blockRank r B at he
  rw [← he]
  simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le (blockSpan r (A ∪ B))

private lemma full_contacts {r : ℝ} {X B : Finset (Space 7)} (hBX : B ⊆ X)
    (hr : r < 1 / 2) (hn : ∀ b ∈ X, ‖b‖ ^ 2 = r)
    {x : Space 7} (hx : x ∈ X) (hB : blockRank r B ≤ 3)
    (hc : 3 ≤ (B.filter (fun y => dist x y = 1)).card) :
    ∀ b ∈ B, dist x b = 1 := by
  let A := B.filter (fun y => dist x y = 1)
  have hAB : A ⊆ B := Finset.filter_subset _ _
  have hk := blockRank_ge (B := A) hr (fun z hz => hn _ (hBX (hAB hz)))
  have he : blockSpan r A = blockSpan r B := by
    apply Submodule.eq_of_le_of_finrank_le (Submodule.span_mono (Set.image_mono hAB))
    change blockRank r B ≤ blockRank r A
    change 3 ≤ A.card at hc
    omega
  intro b hb
  have hzero : ⟪liftVec r x, liftVec r b⟫ = 0 := by
    have hm := lift_mem_block (r := r) hb
    rw [← he] at hm
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
    · rintro _ ⟨a, ha, rfl⟩
      rw [liftVec_inner_eq_one_sub_dist_sq hr (hn x hx) (hn _ (hBX (hAB ha))),
        (Finset.mem_filter.mp ha).2]
      norm_num
    · simp
    · intro u v _ _ hu hv
      rw [inner_add_right, hu, hv, add_zero]
    · intro a u _ hu
      rw [real_inner_smul_right, hu, mul_zero]
  rw [liftVec_inner_eq_one_sub_dist_sq hr (hn x hx) (hn b (hBX hb))] at hzero
  nlinarith [_root_.dist_nonneg (x := x) (y := b)]

private lemma rank_model {r : ℝ} {B : Finset (Space 7)} {d : ℕ}
    (hr : r < 1 / 2) (hn : ∀ b ∈ B, ‖b‖ ^ 2 = r)
    (hne : B.Nonempty) (hk : blockRank r B = d + 1) :
    ∃ s : ℝ, ∃ f : Space 7 → Space d, 0 ≤ s ∧ s ≤ r ∧
      (∀ b ∈ B, ‖f b‖ ^ 2 = s) ∧
      ∀ a ∈ B, ∀ b ∈ B, dist (f a) (f b) = dist a b := by
  let U := blockSpan r B
  let h : U →ₗ[ℝ] ℝ := ((innerSL ℝ (eLast 7)).toLinearMap).comp U.subtype
  let D := h.ker
  let u (b : Space 7) (hb : b ∈ B) : U := ⟨liftVec r b, lift_mem_block hb⟩
  have hh (b) (hb : b ∈ B) : h (u b hb) = Real.sqrt (1 - 2 * r) := by
    change ⟪eLast 7, liftVec r b⟫ = _
    rw [real_inner_comm, liftVec_inner_eLast]
  obtain ⟨b, hb⟩ := hne
  have ht : 0 < Real.sqrt (1 - 2 * r) := Real.sqrt_pos.mpr (by linarith)
  have hsurj : Function.Surjective h := by
    intro y
    refine ⟨(y / Real.sqrt (1 - 2 * r)) • u b hb, ?_⟩
    rw [map_smul, hh b hb, smul_eq_mul, div_mul_cancel₀ _ ht.ne']
  have hD : Module.finrank ℝ D = d := by
    have heq := h.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at heq
    change 1 + Module.finrank ℝ D = blockRank r B at heq
    omega
  let c : U := u b hb - D.starProjection (u b hb)
  have hcD : c ∈ Dᗮ := D.sub_starProjection_mem_orthogonal (u b hb)
  have hc : h c = Real.sqrt (1 - 2 * r) := by
    have hz : h (D.starProjection (u b hb)) = 0 :=
      (D.orthogonalProjectionOnto (u b hb)).2
    rw [show c = _ from rfl, map_sub, hh b hb, hz, sub_zero]
  have hc_sq : 1 - 2 * r ≤ ‖c‖ ^ 2 := by
    have he : ‖eLast 7‖ = 1 := by simp [eLast]
    have hle := real_inner_le_norm (eLast 7) (c : Space 8)
    change ⟪eLast 7, (c : Space 8)⟫ ≤ ‖eLast 7‖ * ‖c‖ at hle
    rw [he, one_mul, show ⟪eLast 7, (c : Space 8)⟫ = h c from rfl, hc] at hle
    nlinarith [Real.sq_sqrt (show 0 ≤ 1 - 2 * r by linarith), norm_nonneg c]
  have huD (a) (ha : a ∈ B) : u a ha - c ∈ D := by
    change h (u a ha - c) = 0
    rw [map_sub, hh a ha, hc, sub_self]
  let w (a) (ha : a ∈ B) : D := ⟨u a ha - c, huD a ha⟩
  have hw_sq (a) (ha : a ∈ B) : ‖w a ha‖ ^ 2 = 1 - ‖c‖ ^ 2 := by
    have ho := (Submodule.mem_orthogonal _ _).mp hcD _ (huD a ha)
    have he : (w a ha : U) + c = u a ha := sub_add_cancel _ _
    have hh := norm_add_sq_real (w a ha : U) c
    rw [he, ho, mul_zero, add_zero] at hh
    change ‖liftVec r a‖ ^ 2 = ‖w a ha‖ ^ 2 + ‖c‖ ^ 2 at hh
    rw [liftVec_norm_sq hr (hn a ha)] at hh
    linarith
  let e := ((stdOrthonormalBasis ℝ D).reindex (finCongr hD)).repr
  let f (a : Space 7) : Space d :=
    if ha : a ∈ B then (Real.sqrt 2)⁻¹ • e (w a ha) else 0
  have hsq : ((Real.sqrt 2)⁻¹) ^ 2 = (1 : ℝ) / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hf (a) (ha : a ∈ B) : ‖f a‖ ^ 2 = (1 - ‖c‖ ^ 2) / 2 := by
    change ‖(if h : a ∈ B then (Real.sqrt 2)⁻¹ • e (w a h) else 0)‖ ^ 2 = _
    rw [dif_pos ha, norm_smul, e.norm_map, mul_pow,
      Real.norm_eq_abs, sq_abs, hsq, hw_sq a ha]
    ring
  refine ⟨(1 - ‖c‖ ^ 2) / 2, f, ?_, by linarith, hf, ?_⟩
  · rw [← hf b hb]
    positivity
  · intro a ha a' ha'
    have hl : ‖liftVec r a - liftVec r a'‖ ^ 2 = 2 * dist a a' ^ 2 := by
      rw [norm_sub_sq_real, liftVec_norm_sq hr (hn a ha), liftVec_norm_sq hr (hn a' ha'),
        liftVec_inner_eq_one_sub_dist_sq hr (hn a ha) (hn a' ha')]
      ring
    have he : dist (f a) (f a') ^ 2 = dist a a' ^ 2 := by
      rw [dist_eq_norm (f a) (f a')]
      change ‖(if h : a ∈ B then (Real.sqrt 2)⁻¹ • e (w a h) else 0) -
        (if h : a' ∈ B then (Real.sqrt 2)⁻¹ • e (w a' h) else 0)‖ ^ 2 = _
      rw [dif_pos ha, dif_pos ha', ← smul_sub, ← e.map_sub, norm_smul, e.norm_map, mul_pow, Real.norm_eq_abs, sq_abs, hsq]
      change (1 / 2 : ℝ) * ‖(liftVec r a - (c : Space 8)) -
        (liftVec r a' - (c : Space 8))‖ ^ 2 = _
      rw [sub_sub_sub_cancel_right, hl]
      ring
    nlinarith [_root_.dist_nonneg (x := f a) (y := f a'), _root_.dist_nonneg (x := a) (y := a')]

private lemma block_deg_le_two {r : ℝ} {B : Finset (Space 7)}
    (hr : r < 1 / 2) (hn : ∀ b ∈ B, ‖b‖ ^ 2 = r) (hB : blockRank r B ≤ 3) :
    ∀ b ∈ B, (B.filter (fun y => dist b y = 1)).card ≤ 2 := by
  intro b hb
  by_contra! hd
  have he := full_contacts Subset.rfl hr hn hb hB (by omega) b hb
  simpa using he

private def UnitClique (K : Finset (Space 7)) : Prop :=
  ∀ a ∈ K, ∀ b ∈ K, a ≠ b → dist a b = 1

private lemma unitClique_union {A B : Finset (Space 7)}
    (hA : UnitClique A) (hB : UnitClique B)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, dist a b = 1) : UnitClique (A ∪ B) := by
  intro x hx y hy hxy
  rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
  · exact hA x hx y hy hxy
  · exact hAB x hx y hy
  · rw [_root_.dist_comm]
    exact hAB y hy x hx
  · exact hB x hx y hy hxy

private lemma short_color {B : Finset (Space 7)}
    (h : ∀ a ∈ B, ∀ b ∈ B, dist a b < 1) : SubColorable B 1 :=
  ⟨fun _ => 0, fun a b hab => ((h a a.2 b b.2).ne hab).elim⟩

private lemma clique_card_le_colors {B : Finset (Space 7)} {k : ℕ}
    (hB : UnitClique B) (hc : SubColorable B k) : B.card ≤ k := by
  obtain ⟨c, hc⟩ := hc
  have hh : Function.Injective c := by
    intro a b he
    by_contra hn
    exact hc a b (hB a a.2 b b.2 (fun h => hn (Subtype.ext h))) he
  simpa using Fintype.card_le_of_injective c hh

private lemma crit_is_clique {Q : Finset (Space 7)} {k : ℕ} (hc : IsCrit Q k)
    {K : Finset (Space 7)} (hK : K ⊆ Q) (hk : K.card = k) (hcl : UnitClique K) :
    Q = K := by
  by_contra hne
  have hs : K ⊂ Q := Finset.ssubset_iff_subset_ne.mpr ⟨hK, Ne.symm hne⟩
  have h := clique_card_le_colors hcl (hc.2.2 K hs)
  have := hc.1
  omega

private lemma crit_deg_eq_two {r : ℝ} {Q : Finset (Space 7)}
    (hr : r < 1 / 2) (hn : ∀ b ∈ Q, ‖b‖ ^ 2 = r)
    (hk : blockRank r Q ≤ 3) (hc : IsCrit Q 3) :
    ∀ x ∈ Q, (Q.filter (fun y => dist x y = 1)).card = 2 := by
  intro x hx
  have hlo := crit_deg_ge (by decide +kernel : 2 ≤ 3) hc x hx
  have hhi := block_deg_le_two hr hn hk x hx
  omega

private def ShortGraph (Y : Finset (Space 7)) : SimpleGraph Y where
  Adj x y := x ≠ y ∧ dist x.1 y.1 < 1
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [_root_.dist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private def HasNoShortTriangle {d : ℕ} (X : Finset (Space d)) : Prop :=
  ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X,
    a ≠ b → a ≠ c → b ≠ c → dist a b = 1 ∨ dist a c = 1 ∨ dist b c = 1

private def HasSmallOrthogonalBlock {d : ℕ} (X : Finset (Space d)) : Prop :=
  ∃ A B : Finset (Space d), A ⊆ X ∧ B ⊆ X ∧ 1 ≤ A.card ∧ 14 - 5 ≤ A.card ∧
    3 ≤ B.card ∧ HasNoShortTriangle A ∧ HasNoShortTriangle B ∧
    (∀ a ∈ A, ∀ b ∈ B, dist a b = 1) ∧
    (∀ x ∈ X \ B, 3 ≤ (B.filter (fun y => dist x y = 1)).card)

private def IsShortSet {d : ℕ} (I : Finset (Space d)) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, dist x y < 1

private def HasCliqueCycle {d : ℕ} (X : Finset (Space d)) : Prop :=
  ∃ (K : Finset (Space d)) (b : Fin 5 → Space d),
    K ⊆ X ∧ K.card = d - 2 ∧
    (∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist x y = 1) ∧
    Function.Injective b ∧
    (∀ i : Fin 5, b i ∈ X) ∧
    (∀ i : Fin 5, dist (b i) (b (i + 1)) = 1) ∧
    (∀ i : Fin 5, dist (b i) (b (i + 2)) < 1) ∧
    (∀ x ∈ K, ∀ i : Fin 5, dist x (b i) = 1)

private def IsShortTriple {d : ℕ} (X I : Finset (Space d)) : Prop :=
  I ⊆ X ∧ I.card = 3 ∧ ∀ x ∈ I, ∀ y ∈ I, dist x y < 1

private structure Residual (r2 : ℝ) (X : Finset (Space 7)) : Prop where
  radius_ge : (1 : ℝ) / 3 ≤ r2
  radius_lt : r2 < (1 : ℝ) / 2
  card_eq : X.card = 17
  norm_sq : ∀ x ∈ X, ‖x‖ ^ 2 = r2
  diam_le : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ 1
  degree_bounds : ∀ x ∈ X, 8 ≤ (X.filter (fun y => dist x y = 1)).card ∧
    (X.filter (fun y => dist x y = 1)).card ≤ 14
  no_dominated : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ¬ (∀ z ∈ X, dist x z = 1 → dist y z = 1)
  small_cliques : ∀ K ⊆ X, (∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist x y = 1) → K.card < 7
  small_short_sets : ∀ I ⊆ X, IsShortSet I → I.card < 7
  short_triple : ∃ I, IsShortTriple X I
  no_join : ¬ ∃ A B : Finset (Space 7),
    A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = X ∧
      ∀ a ∈ A, ∀ b ∈ B, dist a b = 1
  deletions_colorable : ∀ X' ⊂ X,
    ∃ c : Space 7 → Fin 8, ∀ x ∈ X', ∀ y ∈ X', dist x y = 1 → c x ≠ c y
  no_clique_cycle : ¬ HasCliqueCycle X
  no_small_block : ¬ HasSmallOrthogonalBlock X
  tutte_obstructions : ∀ I, IsShortTriple X I →
    ∃ S : Set ↥(X \ I), (ShortGraph (X \ I)).IsTutteViolator S
  triple_deletions_hard : ∀ I, IsShortTriple X I →
    ¬ ∃ c : Space 7 → Fin 7, ∀ x ∈ X \ I, ∀ y ∈ X \ I, dist x y = 1 → c x ≠ c y

private abbrev Remainder {Y : Finset (Space 7)} (S : Set Y) :=
  ((⊤ : (ShortGraph Y).Subgraph).deleteVerts S).coe

private lemma across_components {Y : Finset (Space 7)} {S : Set Y}
    (hdiam : ∀ a ∈ Y, ∀ b ∈ Y, dist a b ≤ 1)
    {C D : (Remainder S).ConnectedComponent} (hCD : C ≠ D)
    {x y} (hx : x ∈ C.supp) (hy : y ∈ D.supp) :
    dist x.val.val y.val.val = 1 := by
  have hxy : x.val ≠ y.val := fun h =>
    hCD (SimpleGraph.ConnectedComponent.eq_of_common_vertex hx (by rw [Subtype.ext h]; exact hy))
  refine le_antisymm (hdiam x.val.val x.val.prop y.val.val y.val.prop) (le_of_not_gt ?_)
  intro hd
  have hsx : x.val ∉ S := x.prop.2
  have hsy : y.val ∉ S := y.prop.2
  have hadj : (Remainder S).Adj x y :=
    SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
      ⟨x.prop.1, hsx, y.prop.1, hsy, hxy, hd⟩)
  exact hCD (SimpleGraph.ConnectedComponent.eq_of_common_vertex hx
    ((D.mem_supp_congr_adj hadj).mpr hy))

private def Cross (A B : Finset (Space 7)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, dist a b = 1

private lemma Cross.symm {A B : Finset (Space 7)} (h : Cross A B) : Cross B A :=
  fun b hb a ha => by rw [_root_.dist_comm]; exact h a ha b hb

private lemma Cross.disjoint {A B : Finset (Space 7)} (h : Cross A B) : Disjoint A B := by
  exact Finset.disjoint_left.mpr (fun x hx hy => by simpa using h x hx x hy)

private lemma Cross.union_left {A B C : Finset (Space 7)} (hA : Cross A C) (hB : Cross B C) :
    Cross (A ∪ B) C := by
  intro x hx y hy
  rcases Finset.mem_union.mp hx with hx | hx
  · exact hA x hx y hy
  · exact hB x hx y hy

private def HasShortPair (A : Finset (Space 7)) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ dist a b < 1

private lemma short_pair_color {A : Finset (Space 7)} (hA : HasShortPair A) :
    SubColorable A (1 + (A.card - 2)) := by
  obtain ⟨a, ha, b, hb, hab, hdist⟩ := hA
  let P : Finset (Space 7) := {a,b}
  have hP : P ⊆ A := by simp [P, Finset.insert_subset_iff, Finset.singleton_subset_iff, ha, hb]
  have hPc : P.card = 2 := Finset.card_pair hab
  refine subColorable_join (Finset.union_sdiff_of_subset hP) (short_color ?_)
    (subColorable_of_card_le (by rw [Finset.card_sdiff_of_subset hP, hPc]))
  intro x hx y hy
  simp only [P, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    first | exact hdist | rwa [_root_.dist_comm] | simp

private lemma rank_full_clique {r : ℝ} {A K : Finset (Space 7)} {d : ℕ}
    (hd : 1 ≤ d) (hr : r < 1 / 2)
    (hn : ∀ a ∈ A, ‖a‖ ^ 2 = r) (hdiam : ∀ a ∈ A, ∀ b ∈ A, dist a b ≤ 1)
    (hA : A.Nonempty) (hrank : blockRank r A = d + 1) (hK : K ⊆ A)
    (hKc : K.card = d + 1) (hcl : UnitClique K) :
    A = K := by
  obtain ⟨s, f, _, hs, hfn, hfd⟩ := rank_model hr hn hA hrank
  have hfi : Set.InjOn f (A : Set (Space 7)) := fun a ha b hb he =>
    _root_.dist_eq_zero.mp (by rw [← hfd a ha b hb, he, _root_.dist_self])
  have hh := clique_saturation (X := A.image f) (K := K.image f) hd
    (Finset.image_subset_image hK) (by rwa [Finset.card_image_of_injOn (hfi.mono hK)])
    (fun _ hx => by obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp hx; exact hfn x hxA)
    (by
      intro z hz y hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      rw [hfd a ha b hb]
      exact hdiam a ha b hb)
    (by
      intro z hz y hy hne
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      rw [hfd a (hK ha) b (hK hb)]
      exact hcl a ha b hb (fun h => hne (congrArg f h)))
  apply Finset.Subset.antisymm _ hK
  intro a ha
  obtain ⟨b, hb, he⟩ := Finset.mem_image.mp (hh ▸ Finset.mem_image_of_mem f ha)
  exact hfi (hK hb) ha he ▸ hb

private lemma list_lift_multiset_map {α β : Type} [DecidableEq α]
    (f : α → β) (l : List β) (m : Multiset α) (h : m.map f = (l : Multiset β)) :
    ∃ a : List α, (a : Multiset α) = m ∧ a.map f = l := by
  induction l generalizing m with
  | nil =>
    have he : m = 0 := Multiset.map_eq_zero.mp h
    exact ⟨[], he.symm, rfl⟩
  | cons b l ih =>
    change m.map f = b ::ₘ (l : Multiset β) at h
    obtain ⟨x, hx, hfx, htail⟩ := (Multiset.map_eq_cons f m _ b).mpr h
    obtain ⟨a, ha, hfa⟩ := ih _ htail
    refine ⟨x :: a, ?_, by simp [hfx, hfa]⟩
    change x ::ₘ (a : Multiset α) = m
    rw [ha, Multiset.cons_erase hx]

set_option maxHeartbeats 1000000 in
private lemma singleton_near_separator {X I : Finset (Space 7)} {r2 : ℝ}
    (hX : Residual r2 X) (hI : I ⊆ X) (hshort : ∀ x ∈ I, ∀ y ∈ I, dist x y < 1)
    {S : Set ↥(X \ I)} (C : (Remainder S).ConnectedComponent)
    {a : ((⊤ : (ShortGraph (X \ I)).Subgraph).deleteVerts S).verts} (ha : C.supp = {a}) :
    ∃ s ∈ S, dist a.val.val s.val < 1 := by
  by_contra! hS
  let v : Space 7 := a.val.val
  have hv : v ∈ X \ I := a.val.prop
  have hvX := (Finset.mem_sdiff.mp hv).1
  have hvI := (Finset.mem_sdiff.mp hv).2
  have hcross (z : Space 7) (hz : z ∈ X \ I) (hzS : (⟨z, hz⟩ : ↥(X \ I)) ∉ S) (hne : z ≠ v) : dist v z = 1 := by
    let b : ((⊤ : (ShortGraph (X \ I)).Subgraph).deleteVerts S).verts :=
      ⟨⟨z, hz⟩, ⟨by trivial, hzS⟩⟩
    have hba : b ≠ a := fun e => hne (congrArg (fun t => t.val.val) e)
    have hb : b ∉ C.supp := by
      rw [ha]
      exact fun h => hba (Set.mem_singleton_iff.mp h)
    have hd : C ≠ (Remainder S).connectedComponentMk b := fun h =>
      hb (by rw [h]; exact ConnectedComponent.connectedComponentMk_mem (G := Remainder S) (v := b))
    have hxa : a ∈ C.supp := by rw [ha]; exact Set.mem_singleton _
    have hyb : b ∈ ((Remainder S).connectedComponentMk b).supp :=
      ConnectedComponent.connectedComponentMk_mem
    have hdist : ∀ x ∈ X \ I, ∀ y ∈ X \ I, dist x y ≤ 1 :=
      fun x hx y hy => hX.diam_le x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1
    change dist a.val.val b.val.val = 1
    exact across_components (Y := X \ I) (S := S) (C := C)
      (D := (Remainder S).connectedComponentMk b) (x := a) (y := b) hdist hd hxa hyb
  have hcrossY (y : Space 7) (hy : y ∈ X \ I) (hne : y ≠ v) : dist v y = 1 := by
    let y' : ↥(X \ I) := ⟨y, hy⟩
    by_cases hys : y' ∈ S
    · have hlow := hS y' hys
      change 1 ≤ dist v y at hlow
      exact le_antisymm (hX.diam_le v hvX y (Finset.mem_sdiff.mp hy).1) hlow
    · exact hcross y hy hys hne
  have ht : ∃ t ∈ I, dist v t < 1 := by
    by_contra! habs
    have hsub : X.erase v ⊆ X.filter (fun y => dist v y = 1) := by
      intro y hy
      obtain ⟨hyv, hyX⟩ := Finset.mem_erase.mp hy
      refine Finset.mem_filter.mpr ⟨hyX, ?_⟩
      by_cases hyI : y ∈ I
      · exact le_antisymm (hX.diam_le v hvX y hyX) (habs y hyI)
      · exact hcrossY y (Finset.mem_sdiff.mpr ⟨hyX, hyI⟩) hyv
    have hupper := (hX.degree_bounds v hvX).2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hvX, hX.card_eq] at hle
    omega
  obtain ⟨t, htI, ht⟩ := ht
  apply hX.no_dominated t (hI htI) v hvX (fun h => hvI (h ▸ htI))
  intro z hz htz
  have hzI : z ∉ I := fun h => (hshort t htI z h).ne htz
  have hzv : z ≠ v := by
    rintro rfl
    rw [_root_.dist_comm] at htz
    exact ht.ne htz
  exact hcrossY z (Finset.mem_sdiff.mpr ⟨hz, hzI⟩) hzv

private def UnitGraph (F : Finset (Space 7)) : SimpleGraph F where
  Adj x y := dist x.val y.val = 1
  symm := ⟨fun _ _ h => by rwa [_root_.dist_comm]⟩
  loopless := ⟨fun _ h => by simpa using h⟩

private lemma unitGraph_degree (F : Finset (Space 7)) (x : F) :
    (UnitGraph F).degree x = (F.filter (fun y => dist x.val y = 1)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← Finset.card_image_of_injective ((UnitGraph F).neighborFinset x) Subtype.val_injective]
  congr 1
  ext y
  constructor
  · intro hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_filter.mpr ⟨v.prop, (SimpleGraph.mem_neighborFinset _ _ _).mp hv⟩
  · intro hy
    obtain ⟨hyF, hd⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_image.mpr ⟨⟨y,hyF⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hd, rfl⟩

private lemma neighbor_split {F : Finset (Space 7)} {x : Space 7} (hx : x ∈ F)
    (htri : ∀ K ⊆ F, UnitClique K → K.card ≤ 2) {k : ℕ} (hk : 1 ≤ k)
    (hcol : SubColorable (F \ insert x (F.filter (fun y => dist x y = 1))) k) :
    SubColorable F (k + 1) := by
  let N := F.filter (fun y => dist x y = 1)
  let R := F \ insert x N
  have hN : N ⊆ F := Finset.filter_subset _ _
  have hNX : insert x N ⊆ F := Finset.insert_subset hx hN
  have hNcol : SubColorable N 1 := by
    refine ⟨fun _ => 0, ?_⟩
    intro a b hab
    have ha := (Finset.mem_filter.mp a.2).2
    have hb := (Finset.mem_filter.mp b.2).2
    have hxa : x ≠ a.val := by intro h; simpa [h] using ha
    have hxb : x ≠ b.val := by intro h; simpa [h] using hb
    have hab' : a.val ≠ b.val := by intro h; simpa [h] using hab
    let T : Finset (Space 7) := {a.val, b.val}
    have hT : UnitClique T := by
      intro u hu v hv hne
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact (hne rfl).elim
      · exact hab
      · rwa [_root_.dist_comm]
      · exact (hne rfl).elim
    have hh : UnitClique (insert x T) := by
      rw [← Finset.singleton_union]
      apply unitClique_union (by simp [UnitClique]) hT
      intro u hu v hv
      rw [Finset.mem_singleton.mp hu]
      rcases Finset.mem_insert.mp hv with h | h
      · rwa [h]
      · rwa [Finset.mem_singleton.mp h]
    have hcard : (insert x T).card = 3 := Finset.card_eq_three.mpr ⟨x, a.val, b.val, hxa, hxb, hab', rfl⟩
    have hsub : insert x T ⊆ F := by simp [T, Finset.insert_subset_iff, hx, hN a.2, hN b.2]
    have := htri _ hsub hh
    omega
  obtain ⟨c, hc⟩ := (subColorable_iff_ext hk).mp hcol
  have hRcol : SubColorable (insert x R) k := by
    apply (subColorable_iff_ext hk).mpr
    refine ⟨c, ?_⟩
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | ha <;> rcases Finset.mem_insert.mp hb with rfl | hb
    · simp at hab
    · exact ((Finset.mem_sdiff.mp hb).2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨(Finset.mem_sdiff.mp hb).1, hab⟩))).elim
    · rw [_root_.dist_comm] at hab
      exact ((Finset.mem_sdiff.mp ha).2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨(Finset.mem_sdiff.mp ha).1, hab⟩))).elim
    · exact hc a ha b hb hab
  apply subColorable_join _ hRcol hNcol
  rw [Finset.insert_union, Finset.union_comm R N, ← Finset.insert_union,
    Finset.union_sdiff_of_subset hNX]

private lemma triangle_free_four {F : Finset (Space 7)} (hF : F.card ≤ 4)
    (htri : ∀ K ⊆ F, UnitClique K → K.card ≤ 2) : SubColorable F 2 := by
  by_cases hdeg : ∀ x ∈ F, (F.filter (fun y => dist x y = 1)).card ≤ 1
  · exact subColorable_of_deg_le 1 F hdeg
  push Not at hdeg
  obtain ⟨x, hx, hd⟩ := hdeg
  apply neighbor_split hx htri (k := 1) (by omega)
  apply subColorable_of_card_le
  rw [Finset.card_sdiff_of_subset (Finset.insert_subset hx (Finset.filter_subset _ _)),
    Finset.card_insert_of_notMem (by simp)]
  omega

private lemma triangle_free_nine {F : Finset (Space 7)} (hF : F.card ≤ 9)
    (htri : ∀ K ⊆ F, UnitClique K → K.card ≤ 2) : SubColorable F 3 := by
  by_contra hno
  obtain ⟨Q, hQ, hn, hc⟩ := exists_minimal_noncolorable F 3 hno
  have hcrit : IsCrit Q 4 := ⟨by omega, hn, hc⟩
  have hQcard : Q.card ≤ 9 := (Finset.card_le_card hQ).trans hF
  have hnon : Q.Nonempty := Finset.card_pos.mp (by have := crit_card_ge hcrit; omega)
  have hlo (x : Q) : 3 ≤ (UnitGraph Q).degree x := by
    rw [unitGraph_degree]
    exact crit_deg_ge (by decide +kernel : 2 ≤ 4) hcrit x.val x.prop
  have hx : ∃ x : Q, Q.card ≤ (Q.filter (fun y => dist x.val y = 1)).card + 5 := by
    by_contra! habs
    have h9 : Q.card = 9 := by
      obtain ⟨x, hx⟩ := hnon
      have hd := hlo ⟨x, hx⟩
      rw [unitGraph_degree] at hd
      specialize habs ⟨x, hx⟩
      omega
    have he (x : Q) : (UnitGraph Q).degree x = 3 := by
      have hd := hlo x
      rw [unitGraph_degree] at hd ⊢
      specialize habs x
      omega
    have hsum := (UnitGraph Q).sum_degrees_eq_twice_card_edges
    simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, h9] at hsum
    omega
  obtain ⟨x, hx⟩ := hx
  apply hn
  apply neighbor_split x.prop (fun K hK => htri K (hK.trans hQ)) (k := 2) (by omega)
  apply triangle_free_four _ (fun K hK => htri K (hK.trans (Finset.sdiff_subset.trans hQ)))
  rw [Finset.card_sdiff_of_subset (Finset.insert_subset x.prop (Finset.filter_subset _ _)),
    Finset.card_insert_of_notMem (by simp)]
  omega

private lemma clique_bound {X K B : Finset (Space 7)} {m : ℕ}
    (hcl : ∀ W ⊆ X, UnitClique W → W.card ≤ m)
    (hK : K ⊆ X) (hB : B ⊆ X) (hk : UnitClique K) (hcross : Cross K B) :
    ∀ W ⊆ B, UnitClique W → W.card + K.card ≤ m := by
  intro W hW hw
  have hp := hcl (W ∪ K) (Finset.union_subset (hW.trans hB) hK)
    (unitClique_union hw hk (fun x hx y hy => hcross.symm x (hW hx) y hy))
  rwa [Finset.card_union_of_disjoint (hcross.disjoint.mono_right hW).symm] at hp

private lemma absorb_separator {K : Finset (Space 7)} {s : Space 7}
    (hK : UnitClique K) (h : ∃ x ∈ K, dist x s < 1) :
    SubColorable (insert s K) K.card := by
  obtain ⟨x, hx, hs⟩ := h
  have hp : 1 ≤ K.card := Finset.card_pos.mpr ⟨x, hx⟩
  obtain ⟨c, hc⟩ := (subColorable_iff_ext hp).mp (subColorable_of_card_le (F := K) (Nat.le_refl K.card))
  apply (subColorable_iff_ext hp).mpr
  refine ⟨fun a => if a = s then c x else c a, ?_⟩
  intro a ha b hb hd hcol
  change (if a = s then c x else c a) = (if b = s then c x else c b) at hcol
  split at hcol <;> split at hcol
  · subst a b
    simp at hd
  · rename_i he hne
    subst a
    have hbK := (Finset.mem_insert.mp hb).resolve_left hne
    by_cases hbx : b = x
    · subst b
      rw [_root_.dist_comm] at hd
      exact hs.ne hd
    · exact hc x hx b hbK (hK x hx b hbK (Ne.symm hbx)) hcol
  · rename_i hne he
    subst b
    have haK := (Finset.mem_insert.mp ha).resolve_left hne
    by_cases hax : a = x
    · subst a
      exact hs.ne hd
    · exact hc a haK x hx (hK a haK x hx hax) hcol
  · rename_i ha' hb'
    exact hc a ((Finset.mem_insert.mp ha).resolve_left ha')
      b ((Finset.mem_insert.mp hb).resolve_left hb') hd hcol

private lemma rsum_three {r : ℝ} {X K B C : Finset (Space 7)} (hX : Residual r X)
    (hK : K ⊆ X) (hB : B ⊆ X) (hC : C ⊆ X)
    (hKB : Cross K B) (hKC : Cross K C) (hBC : Cross B C) :
    blockRank r K + blockRank r B + blockRank r C ≤ 8 := by
  have hsum := blockRank_cross hX.radius_lt
    (fun x hx => hX.norm_sq x (Finset.union_subset hK hB hx))
    (fun x hx => hX.norm_sq x (hC hx)) (hKC.union_left hBC)
  have hj := lift_dim_join hX.radius_lt (fun x hx => hX.norm_sq x (hK hx))
    (fun x hx => hX.norm_sq x (hB hx)) hKB
  change blockRank r (K ∪ B) = blockRank r K + blockRank r B at hj
  rwa [hj] at hsum

private lemma polar_three {r : ℝ} {X K B C : Finset (Space 7)} (hX : Residual r X)
    (hK : K ⊆ X) (hB : B ⊆ X) (hC : C ⊆ X) (hKn : K.Nonempty) (hBn : B.Nonempty)
    (hKB : Cross K B) (hKC : Cross K C) (hBC : Cross B C) (hk : UnitClique K)
    (hpB : IsConePolar r B) (hpC : IsConePolar r C)
    (hrank : K.card + (blockRank r B + blockRank r C) = 8) : False := by
  have hnK x hx := hX.norm_sq x (hK hx)
  have hnB x hx := hX.norm_sq x (hB hx)
  have hnC x hx := hX.norm_sq x (hC hx)
  obtain ⟨hrK, hpK⟩ := clique_lift_dim_and_conePolar hX.radius_lt hnK hk
  change blockRank r K = K.card at hrK
  have hsum := lift_dim_join hX.radius_lt hnB hnC hBC
  change blockRank r (B ∪ C) = blockRank r B + blockRank r C at hsum
  apply hX.no_join
  apply cone_polar_join_saturation hX.radius_lt hK (Finset.union_subset hB hC) hKn
    (hBn.mono Finset.subset_union_left) hX.norm_sq hX.diam_le
    (hKB.symm.union_left hKC.symm).symm _ hpK
    (isConePolar_join hX.radius_lt hnB hnC hBC hpB hpC)
  change blockRank r K + blockRank r (B ∪ C) = 8
  rwa [hrK, hsum]

private lemma mem_fold_blocks (L : List (Finset (Space 7))) (z : Space 7) :
    z ∈ L.foldr (· ∪ ·) ∅ ↔ ∃ B ∈ L, z ∈ B := by
  induction L with
  | nil => simp
  | cons B L ih => simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons]; aesop

private lemma split_singletons (n : ℕ) (L : List (Finset (Space 7))) (t : List ℕ) (Near : Space 7 → Prop)
    (hL : L.map Finset.card = List.replicate n 1 ++ t) (hcross : L.Pairwise Cross)
    (hs : ∀ A ∈ L, A.card = 1 → ∀ x ∈ A, Near x) :
    ∃ K : Finset (Space 7), ∃ T : List (Finset (Space 7)),
      K.card = n ∧ UnitClique K ∧ (∀ x ∈ K, Near x) ∧
      T.map Finset.card = t ∧ T.Pairwise Cross ∧ T ⊆ L ∧
      (∀ B ∈ T, Cross K B) ∧ K ∪ T.foldr (· ∪ ·) ∅ = L.foldr (· ∪ ·) ∅ := by
  induction n generalizing L with
  | zero =>
    exact ⟨∅, L, rfl, by simp [UnitClique], by simp, by simpa using hL, hcross,
      fun _ h => h, by simp [Cross], by simp⟩
  | succ n ih =>
    cases L with
    | nil => simp at hL
    | cons A L =>
      have ⟨hA, ht⟩ : A.card = 1 ∧ L.map Finset.card = List.replicate n 1 ++ t := by
        simpa [List.replicate_succ] using hL
      obtain ⟨hAc, hLc⟩ := List.pairwise_cons.mp hcross
      obtain ⟨K, T, hk, hkc, hsk, htc, hT, hTL, hKT, hU⟩ := ih L ht hLc
        (fun B hB => hs B (List.mem_cons_of_mem _ hB))
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hA
      have hAK : Cross {x} K := by
        intro y hy z hz
        have hzL : z ∈ L.foldr (· ∪ ·) ∅ := hU ▸ Finset.mem_union_left _ hz
        obtain ⟨B, hB, hzB⟩ := (mem_fold_blocks L z).mp hzL
        exact hAc B hB y hy z hzB
      refine ⟨{x} ∪ K, T, ?_, unitClique_union (by simp [UnitClique]) hkc hAK, ?_, htc, hT,
        fun B hB => List.mem_cons_of_mem _ (hTL hB), ?_, ?_⟩
      · rw [Finset.card_union_of_disjoint hAK.disjoint, Finset.card_singleton, hk]
        omega
      · intro y hy
        rcases Finset.mem_union.mp hy with hy | hy
        · exact hs {x} (by simp) (by simp) y hy
        · exact hsk y hy
      · intro B hB
        exact (hAc B (hTL hB)).union_left (hKT B hB)
      · rw [Finset.union_assoc, hU, List.foldr_cons]

private lemma profile_lists_two {r : ℝ} {X I : Finset (Space 7)} (hX : Residual r X)
    (hI : IsShortTriple X I) (s t : ↥(X \ I)) (l : List ℕ)
    (he : (l : Multiset ℕ) = (letI := Fintype.ofFinite (Remainder ({s,t} : Set ↥(X \ I))).ConnectedComponent;
      (univ : Finset (Remainder ({s,t} : Set ↥(X \ I))).ConnectedComponent).val.map (fun C => C.supp.ncard))) :
    ∃ L : List (Finset (Space 7)), L.map Finset.card = l ∧ L.Pairwise Cross ∧
      L.foldr (· ∪ ·) ∅ = (X \ I) \ {s.val,t.val} ∧
      (∀ A ∈ L, 2 ≤ A.card → HasShortPair A) ∧
      ∀ A ∈ L, A.card = 1 → ∀ x ∈ A, dist x s.val < 1 ∨ dist x t.val < 1 := by
  let Y := X \ I
  let S : Set Y := {s,t}
  let G := Remainder S
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let V := ↥(((⊤ : (ShortGraph Y).Subgraph).deleteVerts S).verts)
  let f (x : V) : Space 7 := x.val.val
  have hfi : Function.Injective f := fun _ _ h => Subtype.ext (Subtype.ext h)
  let block (C : G.ConnectedComponent) : Finset (Space 7) := (Set.toFinite C.supp).toFinset.image f
  have hmem (C : G.ConnectedComponent) (z : Space 7) :
      z ∈ block C ↔ ∃ v : V, v ∈ C.supp ∧ f v = z := by
    change z ∈ (Set.toFinite C.supp).toFinset.image f ↔ _
    simp only [Finset.mem_image, Set.Finite.mem_toFinset] <;> rfl
  have hc (C : G.ConnectedComponent) : (block C).card = C.supp.ncard := by
    change ((Set.toFinite C.supp).toFinset.image f).card = C.supp.ncard
    rw [Finset.card_image_of_injective _ hfi, ← Set.ncard_eq_toFinset_card]
  obtain ⟨K, hK, hKc⟩ := list_lift_multiset_map (fun C : G.ConnectedComponent => C.supp.ncard)
    l (univ : Finset G.ConnectedComponent).val he.symm
  have hKnd : K.Nodup := by
    change (K : Multiset G.ConnectedComponent).Nodup
    rw [hK]
    exact Finset.nodup _
  have hKm (C : G.ConnectedComponent) : C ∈ K := by
    change C ∈ (K : Multiset G.ConnectedComponent)
    rw [hK]
    simp
  refine ⟨K.map block, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [List.map_map, Function.comp_def, hc] using hKc
  · rw [List.pairwise_map]
    apply hKnd.imp
    intro C D hCD x hx y hy
    obtain ⟨v, hv, rfl⟩ := (hmem C x).mp hx
    obtain ⟨w, hw, rfl⟩ := (hmem D y).mp hy
    exact across_components (fun a ha b hb => hX.diam_le a (Finset.mem_sdiff.mp ha).1 b (Finset.mem_sdiff.mp hb).1) hCD hv hw
  · ext z
    rw [mem_fold_blocks]
    constructor
    · rintro ⟨B,hB,hz⟩
      obtain ⟨C, -, rfl⟩ := List.mem_map.mp hB
      obtain ⟨v, -, rfl⟩ := (hmem C z).mp hz
      refine Finset.mem_sdiff.mpr ⟨v.val.prop, ?_⟩
      have hv : v.val ∉ S := v.prop.2
      intro hh
      apply hv
      change v.val ∈ ({s,t} : Set Y)
      rcases Finset.mem_insert.mp hh with hh | hh
      · exact Set.mem_insert_iff.mpr (Or.inl (Subtype.ext hh))
      · exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr (Subtype.ext (Finset.mem_singleton.mp hh))))
    · intro hz
      obtain ⟨hy, hs⟩ := Finset.mem_sdiff.mp hz
      have hvS : (⟨z,hy⟩ : Y) ∉ S := by
        intro h
        change (⟨z,hy⟩ : Y) ∈ ({s,t} : Set Y) at h
        apply hs
        rcases Set.mem_insert_iff.mp h with h | h
        · exact Finset.mem_insert.mpr (Or.inl (congrArg Subtype.val h))
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
            (congrArg Subtype.val (Set.mem_singleton_iff.mp h))))
      let v : V := ⟨⟨z,hy⟩, ⟨by trivial,hvS⟩⟩
      let C := G.connectedComponentMk v
      exact ⟨block C, List.mem_map.mpr ⟨C, hKm C, rfl⟩,
        (hmem C z).mpr ⟨v, ConnectedComponent.connectedComponentMk_mem, rfl⟩⟩
  · intro B hB hBc
    obtain ⟨C, -, rfl⟩ := List.mem_map.mp hB
    obtain ⟨P, hP, hPc⟩ := Finset.exists_subset_card_eq hBc
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hPc
    obtain ⟨u, hu, rfl⟩ := (hmem C a).mp (hP (by simp))
    obtain ⟨v, hv, rfl⟩ := (hmem C b).mp (hP (by simp))
    have hne : u ≠ v := fun h => hab (congrArg f h)
    have hreach : G.Reachable u v := ConnectedComponent.exact (hu.trans hv.symm)
    obtain ⟨p⟩ := hreach
    cases p with
    | nil => exact (hne rfl).elim
    | cons h _ =>
      have hw := (C.mem_supp_congr_adj h).mp hu
      have hshort := SimpleGraph.Subgraph.coe_adj_sub
        (((⊤ : (ShortGraph Y).Subgraph).deleteVerts S)) _ _ h
      refine ⟨_, (hmem C _).mpr ⟨_, hu, rfl⟩, _, (hmem C _).mpr ⟨_, hw, rfl⟩,
        fun heq => hshort.1 (Subtype.ext heq), hshort.2⟩
  · intro B hB hBc x hx
    obtain ⟨C, -, rfl⟩ := List.mem_map.mp hB
    obtain ⟨v, hv, rfl⟩ := (hmem C x).mp hx
    rw [hc] at hBc
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hBc
    have hva : v = a := Set.mem_singleton_iff.mp (ha ▸ hv)
    subst v
    obtain ⟨u, hu, hd⟩ := singleton_near_separator hX hI.1 hI.2.2 C ha
    change u ∈ ({s,t} : Set Y) at hu
    rcases Set.mem_insert_iff.mp hu with rfl | hu
    · exact Or.inl hd
    · rw [Set.mem_singleton_iff] at hu
      exact Or.inr (hu ▸ hd)

private lemma color_mono {A B : Finset (Space 7)} {k : ℕ} (h : A ⊆ B)
    (hc : SubColorable B k) : SubColorable A k := by
  obtain ⟨f,hf⟩ := hc
  exact ⟨fun a => f ⟨a.val,h a.prop⟩, fun a b => hf ⟨a.val,h a.prop⟩ ⟨b.val,h b.prop⟩⟩

private lemma color_insert_of_contacts {B : Finset (Space 7)} {x : Space 7} {k : ℕ}
    (hk : 1 ≤ k) (hB : SubColorable B k)
    (hcontact : (B.filter (fun y => dist x y = 1)).card < k) :
    SubColorable (insert x B) k := by
  obtain ⟨f,hf⟩ := (subColorable_iff_ext hk).mp hB
  let used := (B.filter (fun y => dist x y = 1)).image f
  have hlt : used.card < (univ : Finset (Fin k)).card := by
    simpa using Finset.card_image_le.trans_lt hcontact
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  apply (subColorable_iff_ext hk).mpr
  refine ⟨fun z => if z = x then c else f z, ?_⟩
  intro a ha b hb hd he
  by_cases ha' : a = x
  · subst a
    have hb' : b ≠ x := by rintro rfl; simp at hd
    simp [hb'] at he
    exact hc (he.symm ▸ Finset.mem_image_of_mem f
      (Finset.mem_filter.mpr ⟨(Finset.mem_insert.mp hb).resolve_left hb', hd⟩))
  · by_cases hb' : b = x
    · subst b
      simp [ha'] at he
      exact hc (he ▸ Finset.mem_image_of_mem f
        (Finset.mem_filter.mpr ⟨(Finset.mem_insert.mp ha).resolve_left ha', by rwa [_root_.dist_comm]⟩))
    · exact hf a ((Finset.mem_insert.mp ha).resolve_left ha')
        b ((Finset.mem_insert.mp hb).resolve_left hb') hd (by simpa [ha',hb'] using he)

private lemma rank_three_colors {r : ℝ} {X B : Finset (Space 7)} (hX : Residual r X)
    (hBX : B ⊆ X) (hr : blockRank r B ≤ 3) : SubColorable B 3 :=
  subColorable_of_deg_le 2 B (block_deg_le_two hX.radius_lt (fun x hx => hX.norm_sq x (hBX hx)) hr)

private lemma absorb_rank_three {r : ℝ} {X B : Finset (Space 7)} {v : Space 7}
    (hX : Residual r X) (hBX : B ⊆ X) (hvX : v ∈ X) (hr : blockRank r B ≤ 3)
    (h : ¬ Cross {v} B) : SubColorable (insert v B) 3 := by
  apply color_insert_of_contacts (by omega) (rank_three_colors hX hBX hr)
  by_contra! hc
  apply h
  intro x hx
  rw [Finset.mem_singleton.mp hx]
  exact full_contacts hBX hX.radius_lt hX.norm_sq hvX hr hc

private lemma critical_polar_56 {r : ℝ} {X Q : Finset (Space 7)}
    (hX : Residual r X) (hQX : Q ⊆ X) (hQc : Q.card ≤ 6) (hR : blockRank r Q ≤ 3)
    (hc : IsCrit Q 3) : blockRank r Q = 3 ∧ IsConePolar r Q := by
  have hn x hx := hX.norm_sq x (hQX hx)
  have hd x hx y hy := hX.diam_le x (hQX hx) y (hQX hy)
  have hq := crit_card_ge hc
  have hr := blockRank_ge hX.radius_lt hn
  refine ⟨by omega, ?_⟩
  by_cases hsmall : Q.card ≤ 4
  · by_cases hcl : ∃ K ⊆ Q, K.card = 3 ∧ UnitClique K
    · obtain ⟨K,hK,hKc,hKl⟩ := hcl
      have hEq := crit_is_clique hc hK hKc hKl
      exact (clique_lift_dim_and_conePolar hX.radius_lt hn (hEq.symm ▸ hKl)).2
    · exfalso
      apply hc.2.1 (triangle_free_four hsmall ?_)
      intro K hK hKl
      by_contra! hKc
      obtain ⟨L,hLK,hLc⟩ := Finset.exists_subset_card_eq (show 3 ≤ K.card by omega)
      exact hcl ⟨L,hLK.trans hK,hLc,fun a ha b hb => hKl a (hLK ha) b (hLK hb)⟩
  have hdeg := crit_deg_eq_two hX.radius_lt hn hR hc
  have h5 : Q.card = 5 := by
    by_contra hh
    exact crit3_deg2_card_ne_six (by omega) hdeg hc
  obtain ⟨b,hbi,hb,he,hs⟩ := exists_c5_of_crit3_card5 h5 hd hdeg hc
  have hpolar := (c5_lift_dim_ge_three_and_conePolar hX.radius_lt hbi
    (fun i => hn _ (hb ▸ Finset.mem_image_of_mem b (Finset.mem_univ i))) he hs
    (by rwa [hb])).2
  rwa [hb] at hpolar

private lemma color_two_fives {r : ℝ} {X K B C : Finset (Space 7)} (hX : Residual r X)
    (hK : K ⊆ X) (hB : B ⊆ X) (hC : C ⊆ X) (hk : UnitClique K)
    (hKc : K.card = 2) (hBc : 5 ≤ B.card ∧ B.card ≤ 6) (hCc : 5 ≤ C.card ∧ C.card ≤ 6)
    (hKB : Cross K B) (hKC : Cross K C) (hBC : Cross B C) :
    SubColorable B 2 ∨ SubColorable C 2 := by
  have hnK x hx := hX.norm_sq x (hK hx)
  have hnB x hx := hX.norm_sq x (hB hx)
  have hnC x hx := hX.norm_sq x (hC hx)
  have hrK := (clique_lift_dim_and_conePolar hX.radius_lt hnK hk).1
  change blockRank r K = K.card at hrK
  have hsum := rsum_three hX hK hB hC hKB hKC hBC
  have hb := blockRank_ge hX.radius_lt hnB
  have hc := blockRank_ge hX.radius_lt hnC
  by_contra! hno
  obtain ⟨P,hPB,hPn,hPdel⟩ := exists_minimal_noncolorable B 2 hno.1
  obtain ⟨Q,hQC,hQn,hQdel⟩ := exists_minimal_noncolorable C 2 hno.2
  have hrP := blockRank_mono (r := r) hPB
  have hrQ := blockRank_mono (r := r) hQC
  obtain ⟨hPr,hPp⟩ := critical_polar_56 hX (hPB.trans hB)
    ((Finset.card_le_card hPB).trans hBc.2) (by omega) ⟨by omega,hPn,hPdel⟩
  obtain ⟨hQr,hQp⟩ := critical_polar_56 hX (hQC.trans hC)
    ((Finset.card_le_card hQC).trans hCc.2) (by omega) ⟨by omega,hQn,hQdel⟩
  have hPc := crit_card_ge (show IsCrit P 3 from ⟨by omega,hPn,hPdel⟩)
  exact polar_three hX hK (hPB.trans hB) (hQC.trans hC) (Finset.card_pos.mp (by omega))
    (Finset.card_pos.mp (by omega)) (fun x hx y hy => hKB x hx y (hPB hy))
    (fun x hx y hy => hKC x hx y (hQC hy)) (fun x hx y hy => hBC x (hPB hx) y (hQC hy))
    hk hPp hQp (by omega)

private lemma separator_options {K : Finset (Space 7)} {s t : Space 7}
    (hK : 2 ≤ K.card) (hnear : ∀ x ∈ K, dist x s < 1 ∨ dist x t < 1) :
    (∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ dist a s < 1 ∧ dist b t < 1) ∨
    ((∀ x ∈ K, dist x s < 1) ∧ (∀ x ∈ K, ¬ dist x t < 1)) ∨
    ((∀ x ∈ K, dist x t < 1) ∧ (∀ x ∈ K, ¬ dist x s < 1)) := by
  by_cases h : ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ dist a s < 1 ∧ dist b t < 1
  · exact Or.inl h
  refine Or.inr ?_
  push Not at h
  by_cases hsn : ∃ a ∈ K, dist a s < 1
  · obtain ⟨a,ha,has⟩ := hsn
    left
    have hnt : ∀ x ∈ K, ¬ dist x t < 1 := by
      intro x hx hxt
      have hxa : a = x := by
        by_contra hne
        exact (not_lt_of_ge (h a ha x hx hne has)) hxt
      subst x
      obtain ⟨b,hb,hba⟩ := Finset.exists_mem_ne (by omega : 1 < K.card) a
      rcases hnear b hb with hbs | hbt
      · exact (not_lt_of_ge (h b hb a ha hba hbs)) hxt
      · exact (not_lt_of_ge (h a ha b hb hba.symm has)) hbt
    exact ⟨fun x hx => (hnear x hx).resolve_right (hnt x hx), hnt⟩
  · push Not at hsn
    exact Or.inr ⟨fun x hx => (hnear x hx).resolve_left (not_lt_of_ge (hsn x hx)),fun x hx => not_lt_of_ge (hsn x hx)⟩

private lemma matched_separator {K : Finset (Space 7)} {s t a b : Space 7}
    (ha : a ∈ K) (hb : b ∈ K) (hab : a ≠ b) (has : dist a s < 1) (hbt : dist b t < 1) :
    SubColorable (insert s (insert t K)) K.card := by
  have hb' : b ∈ K.erase a := Finset.mem_erase.mpr ⟨hab.symm,hb⟩
  let R := (K.erase a).erase b
  have hR : R.card + 2 = K.card := by
    dsimp [R]
    rw [Finset.card_erase_of_mem hb',Finset.card_erase_of_mem ha]
    have hpos := Finset.card_pos.mpr (show (K.erase a).Nonempty from ⟨b,hb'⟩)
    rw [Finset.card_erase_of_mem ha] at hpos
    omega
  have hset : ({a,s} : Finset (Space 7)) ∪ ({b,t} ∪ R) = insert s (insert t K) := by
    ext x
    simp only [R,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_erase]
    constructor
    · rintro ((rfl | rfl) | (rfl | rfl) | ⟨_,_,hx⟩)
      · exact Or.inr (Or.inr ha)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hb)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hx)
    · rintro (rfl | rfl | hx)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (Or.inl (Or.inr rfl))
      · by_cases hxa : x = a
        · exact Or.inl (Or.inl hxa)
        · by_cases hxb : x = b
          · exact Or.inr (Or.inl (Or.inl hxb))
          · exact Or.inr (Or.inr ⟨hxb,hxa,hx⟩)
  have pair (a b : Space 7) (h : dist a b < 1) : SubColorable {a,b} 1 := by
    apply short_color
    intro x hx y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | exact h | rwa [_root_.dist_comm] | simp
  exact subColorable_le (by omega) (subColorable_join hset (pair a s has)
    (subColorable_join rfl (pair b t hbt) (subColorable_of_card_le (Nat.le_refl R.card))))

private lemma color_one_block {r : ℝ} {X K B : Finset (Space 7)} (hX : Residual r X)
    (hK : K ⊆ X) (hB : B ⊆ X) (hk : UnitClique K) (hKB : Cross K B)
    (hfour : ∀ P : Finset (Space 7), P.card ≤ 10 →
      (∀ T ⊆ P, UnitClique T → T.card ≤ 3) → SubColorable P 4)
    (hp : (K.card = 4 ∧ B.card ≤ 9) ∨ (K.card = 3 ∧ B.card ≤ 10)) :
    SubColorable B (7 - K.card) := by
  have hclX (T : Finset (Space 7)) (hT : T ⊆ X) (hc : UnitClique T) : T.card ≤ 6 := by
    have := hX.small_cliques T hT hc
    omega
  have hcl := clique_bound hclX hK hB hk hKB
  rcases hp with ⟨hk4,hb⟩ | ⟨hk3,hb⟩
  · rw [hk4]
    apply triangle_free_nine hb
    intro T hT hc
    have := hcl T hT hc
    omega
  · rw [hk3]
    apply hfour B hb
    intro T hT hc
    have := hcl T hT hc
    omega

private lemma color_two_block {r : ℝ} {X K B C : Finset (Space 7)} (hX : Residual r X)
    (hK : K ⊆ X) (hB : B ⊆ X) (hC : C ⊆ X) (hk : UnitClique K)
    (hKB : Cross K B) (hKC : Cross K C) (hBC : Cross B C) (hBs : HasShortPair B)
    (hp : (K.card = 3 ∧ B.card = 2 ∧ C.card = 7) ∨
      (K.card = 2 ∧ B.card = 3 ∧ C.card = 7) ∨ (K.card = 2 ∧ B.card = 5 ∧ C.card = 5)) :
    SubColorable (B ∪ C) (7 - K.card) := by
  have hnB x hx := hX.norm_sq x (hB hx)
  have hnC x hx := hX.norm_sq x (hC hx)
  have hrK := (clique_lift_dim_and_conePolar hX.radius_lt (fun x hx => hX.norm_sq x (hK hx)) hk).1
  change blockRank r K = K.card at hrK
  have hsum := rsum_three hX hK hB hC hKB hKC hBC
  have hrB := blockRank_ge hX.radius_lt hnB
  have hrC := blockRank_ge hX.radius_lt hnC
  have hc3 : SubColorable C 3 := rank_three_colors hX hC (by rcases hp with h | h | h <;> omega)
  rcases hp with ⟨hk3,hb,hc⟩ | ⟨hk2,hb,hc⟩ | ⟨hk2,hb,hc⟩
  · have hb1 : SubColorable B 1 := by simpa [hb] using short_pair_color hBs
    simpa [hk3] using subColorable_join rfl hb1 hc3
  · have hb2 : SubColorable B 2 := by simpa [hb] using short_pair_color hBs
    simpa [hk2] using subColorable_join rfl hb2 hc3
  · have hb3 : SubColorable B 3 := rank_three_colors hX hB (by omega)
    rcases color_two_fives hX hK hB hC hk hk2 (by omega) (by omega) hKB hKC hBC with hb2 | hc2
    · simpa [hk2] using subColorable_join rfl hb2 hc3
    · simpa [hk2] using subColorable_join rfl hb3 hc2

private lemma color_two_with_extra {r : ℝ} {X K B C : Finset (Space 7)} {v : Space 7}
    (hX : Residual r X) (hK : K ⊆ X) (hB : B ⊆ X) (hC : C ⊆ X) (hvX : v ∈ X)
    (hvB : v ∉ B) (hvC : v ∉ C) (hk : UnitClique K)
    (hKB : Cross K B) (hKC : Cross K C) (hBC : Cross B C)
    (hKv : Cross K {v}) (hBs : HasShortPair B)
    (hp : (K.card = 3 ∧ B.card = 2 ∧ C.card = 7) ∨
      (K.card = 2 ∧ B.card = 3 ∧ C.card = 7) ∨ (K.card = 2 ∧ B.card = 5 ∧ C.card = 5)) :
    SubColorable (insert v (B ∪ C)) (7 - K.card) := by
  have hnB x hx := hX.norm_sq x (hB hx)
  have hnC x hx := hX.norm_sq x (hC hx)
  have hrK := (clique_lift_dim_and_conePolar hX.radius_lt (fun x hx => hX.norm_sq x (hK hx)) hk).1
  change blockRank r K = K.card at hrK
  have hsum := rsum_three hX hK hB hC hKB hKC hBC
  have hrB := blockRank_ge hX.radius_lt hnB
  have hrC := blockRank_ge hX.radius_lt hnC
  have hcR : blockRank r C ≤ 3 := by rcases hp with h | h | h <;> omega
  have hBv : insert v B ⊆ X := Finset.insert_subset hvX hB
  have hCv : insert v C ⊆ X := Finset.insert_subset hvX hC
  have hKBv : Cross K (insert v B) := by
    rw [← Finset.singleton_union]
    exact (hKv.symm.union_left hKB.symm).symm
  have hKCv : Cross K (insert v C) := by
    rw [← Finset.singleton_union]
    exact (hKv.symm.union_left hKC.symm).symm
  have hbvc := Finset.card_insert_of_notMem hvB
  have hcvc := Finset.card_insert_of_notMem hvC
  have hsetB : insert v B ∪ C = insert v (B ∪ C) := by rw [Finset.insert_union]
  have hsetC : B ∪ insert v C = insert v (B ∪ C) := by rw [Finset.union_insert]
  by_cases hvCd : Cross {v} C
  · have hBvC : Cross (insert v B) C := by rw [← Finset.singleton_union]; exact hvCd.union_left hBC
    have hsumv := rsum_three hX hK hBv hC hKBv hKC hBvC
    have hrBv := blockRank_ge hX.radius_lt (fun x hx => hX.norm_sq x (hBv hx))
    rcases hp with ⟨hk3,hb,hc⟩ | ⟨hk2,hb,hc⟩ | ⟨hk2,hb,hc⟩
    · omega
    · have hBvcol : SubColorable (insert v B) 2 := by
        apply triangle_free_four (by omega)
        intro D hD hDc
        by_contra! hcard
        obtain ⟨P,hPD,hPc⟩ := Finset.exists_subset_card_eq (show 3 ≤ D.card by omega)
        have hcl : UnitClique P := fun a ha b hb => hDc a (hPD ha) b (hPD hb)
        have hh := rank_full_clique (d := 2) (by omega) hX.radius_lt
          (fun x hx => hX.norm_sq x (hBv hx)) (fun x hx y hy => hX.diam_le x (hBv hx) y (hBv hy))
          (Finset.insert_nonempty _ _) (by omega) (hPD.trans hD) hPc hcl
        rw [hh,hPc] at hbvc
        omega
      simpa [hk2] using subColorable_join hsetB hBvcol (rank_three_colors hX hC hcR)
    · rcases color_two_fives hX hK hBv hC hk hk2 (by omega) (by omega) hKBv hKC hBvC with hb2 | hc2
      · simpa [hk2] using subColorable_join hsetB hb2 (rank_three_colors hX hC hcR)
      · simpa [hk2] using subColorable_join hsetB (rank_three_colors hX hBv (by omega)) hc2
  · have hc3 := absorb_rank_three hX hC hvX hcR hvCd
    rcases hp with ⟨hk3,hb,hc⟩ | ⟨hk2,hb,hc⟩ | ⟨hk2,hb,hc⟩
    · have hb1 : SubColorable B 1 := by simpa [hb] using short_pair_color hBs
      simpa [hk3] using subColorable_join hsetC hb1 hc3
    · have hb2 : SubColorable B 2 := by simpa [hb] using short_pair_color hBs
      simpa [hk2] using subColorable_join hsetC hb2 hc3
    · rcases color_two_fives hX hK hB hC hk hk2 (by omega) (by omega) hKB hKC hBC with hb2 | hc2
      · simpa [hk2] using subColorable_join hsetC hb2 hc3
      by_cases hvBd : Cross {v} B
      · have hBCv : Cross B (insert v C) := by
          rw [← Finset.singleton_union]
          exact (hvBd.union_left hBC.symm).symm
        rcases color_two_fives hX hK hB hCv hk hk2 (by omega) (by omega) hKB hKCv hBCv with hb2 | hcv2
        · simpa [hk2] using subColorable_join hsetC hb2 hc3
        · simpa [hk2] using subColorable_join hsetC (rank_three_colors hX hB (by omega)) hcv2
      · have hb3 := absorb_rank_three hX hB hvX (by omega) hvBd
        simpa [hk2] using subColorable_join hsetB hb3 hc2

private lemma color_after_cut {r : ℝ} {X I K D : Finset (Space 7)} {s t : Space 7}
    (hX : Residual r X) (hI : IsShortTriple X I) (hk : UnitClique K)
    (hKc : 2 ≤ K.card ∧ K.card ≤ 4)
    (hnear : ∀ x ∈ K, dist x s < 1 ∨ dist x t < 1)
    (hU : insert s (insert t (K ∪ D)) = X \ I)
    (hD : SubColorable D (7 - K.card))
    (hExtra : ∀ v ∈ ({s,t} : Finset (Space 7)), Cross K {v} →
      SubColorable (insert v D) (7 - K.card)) : False := by
  have hY : (K ∪ D) ⊆ X \ I := by
    rw [← hU]
    exact (Finset.subset_insert t (K ∪ D)).trans (Finset.subset_insert s _)
  have hKX : K ⊆ X := Finset.subset_union_left.trans (hY.trans Finset.sdiff_subset)
  have hsX : s ∈ X := (Finset.mem_sdiff.mp (hU ▸ Finset.mem_insert_self _ _)).1
  have htX : t ∈ X :=
    (Finset.mem_sdiff.mp (hU ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).1
  have finish : SubColorable (X \ I) 7 → False :=
    fun h => hX.triple_deletions_hard I hI ((subColorable_iff_ext (by omega)).mp h)
  have append (u v : Space 7) (hvX : v ∈ X) (hv : v ∈ ({s,t} : Finset (Space 7)))
      (hUv : insert u (insert v (K ∪ D)) = X \ I)
      (hu : ∀ x ∈ K, dist x u < 1) (hvn : ∀ x ∈ K, ¬ dist x v < 1) : False := by
    have hc : Cross K {v} := by
      intro x hx y hy
      rw [Finset.mem_singleton.mp hy]
      exact le_antisymm (hX.diam_le x (hKX hx) v hvX) (le_of_not_gt (hvn x hx))
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < K.card by omega)
    apply finish
    have hset : insert u K ∪ insert v D = X \ I := by
      rw [Finset.insert_union, Finset.union_insert, hUv]
    exact subColorable_le (by omega) (subColorable_join hset
      (absorb_separator hk ⟨a,ha,hu a ha⟩) (hExtra v hv hc))
  rcases separator_options hKc.1 hnear with ⟨a,ha,b,hb,hab,has,hbt⟩ | ⟨hs,ht⟩ | ⟨ht,hs⟩
  · apply finish
    have hset : insert s (insert t K) ∪ D = X \ I := by
      rw [Finset.insert_union,Finset.insert_union,hU]
    exact subColorable_le (by omega) (subColorable_join hset
      (matched_separator ha hb hab has hbt) hD)
  · exact append s t htX (by simp) hU hs ht
  · exact append t s hsX (by simp) (by rwa [Finset.insert_comm]) ht hs

private def FourColorBound : Prop :=
  ∀ P : Finset (Space 7), P.card ≤ 10 →
    (∀ T ⊆ P, UnitClique T → T.card ≤ 3) → SubColorable P 4

private lemma solve_one_layout {r : ℝ} {X I K B : Finset (Space 7)} {s t : Space 7}
    (hfour : FourColorBound) (hX : Residual r X) (hI : IsShortTriple X I)
    (hs : s ∈ X) (ht : t ∈ X) (hk : UnitClique K) (hKB : Cross K B)
    (hnear : ∀ x ∈ K, dist x s < 1 ∨ dist x t < 1)
    (hU : insert s (insert t (K ∪ B)) = X \ I)
    (hp : (K.card = 4 ∧ B.card = 8) ∨ (K.card = 3 ∧ B.card = 9)) : False := by
  have hKX : K ⊆ X := by
    intro x hx
    exact (Finset.mem_sdiff.mp (hU ▸ (by simp [hx] : x ∈ insert s (insert t (K ∪ B))))).1
  have hBX : B ⊆ X := by
    intro x hx
    exact (Finset.mem_sdiff.mp (hU ▸ (by simp [hx] : x ∈ insert s (insert t (K ∪ B))))).1
  apply color_after_cut hX hI hk (by rcases hp with h | h <;> omega) hnear hU
  · exact color_one_block hX hKX hBX hk hKB hfour (by rcases hp with h | h <;> simp [h.1,h.2])
  · intro v hv hvd
    have hvX : v ∈ X := by
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact hs
      · rwa [Finset.mem_singleton.mp hv]
    have hvB : (insert v B).card ≤ B.card + 1 := Finset.card_insert_le _ _
    have hcross : Cross K (insert v B) := by
      rw [← Finset.singleton_union]
      exact (hvd.symm.union_left hKB.symm).symm
    apply color_one_block hX hKX (Finset.insert_subset hvX hBX) hk hcross hfour
    rcases hp with h | h
    · left; omega
    · right; omega

private lemma insert_two_sdiff {Y : Finset (Space 7)} {s t : Space 7}
    (hs : s ∈ Y) (ht : t ∈ Y) : insert s (insert t (Y \ {s,t})) = Y := by
  ext x
  constructor
  · intro hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hs
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ht
      · exact (Finset.mem_sdiff.mp hx).1
  · intro hx
    by_cases hxs : x = s
    · exact Finset.mem_insert.mpr (Or.inl hxs)
    · by_cases hxt : x = t
      · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl hxt))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_sdiff.mpr ⟨hx,by simp [hxs,hxt]⟩))

private lemma solve_two_layout {r : ℝ} {X I K B C : Finset (Space 7)} {s t : Space 7}
    (hX : Residual r X) (hI : IsShortTriple X I)
    (hs : s ∈ X) (ht : t ∈ X) (hk : UnitClique K) (hKB : Cross K B) (hKC : Cross K C)
    (hBC : Cross B C) (hBs : HasShortPair B)
    (hnear : ∀ x ∈ K, dist x s < 1 ∨ dist x t < 1)
    (hU : K ∪ (B ∪ C) = (X \ I) \ {s,t})
    (hsY : s ∈ X \ I) (htY : t ∈ X \ I)
    (hp : (K.card = 3 ∧ B.card = 2 ∧ C.card = 7) ∨
      (K.card = 2 ∧ B.card = 3 ∧ C.card = 7) ∨ (K.card = 2 ∧ B.card = 5 ∧ C.card = 5)) : False := by
  have hD := (show (X \ I) \ {s,t} ⊆ X from Finset.sdiff_subset.trans Finset.sdiff_subset)
  rw [← hU] at hD
  have hKX : K ⊆ X := Finset.subset_union_left.trans hD
  have hBX : B ⊆ X := Finset.subset_union_left.trans (Finset.subset_union_right.trans hD)
  have hCX : C ⊆ X := Finset.subset_union_right.trans (Finset.subset_union_right.trans hD)
  have hUi : insert s (insert t (K ∪ (B ∪ C))) = X \ I := by
    rw [hU]
    exact insert_two_sdiff hsY htY
  apply color_after_cut hX hI hk (by rcases hp with h | h | h <;> omega) hnear hUi
    (color_two_block hX hKX hBX hCX hk hKB hKC hBC hBs hp)
  intro v hv hKv
  have hvX : v ∈ X := by
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hs
    · rwa [Finset.mem_singleton.mp hv]
  have hn : v ∉ K ∪ (B ∪ C) := by
    rw [hU]
    exact fun hm => (Finset.mem_sdiff.mp hm).2 hv
  exact color_two_with_extra hX hKX hBX hCX hvX
    (fun h => hn (Finset.mem_union_right _ (Finset.mem_union_left _ h)))
    (fun h => hn (Finset.mem_union_right _ (Finset.mem_union_right _ h)))
    hk hKB hKC hBC hKv hBs hp

private def profiles2 : List (List ℕ) :=
  [[1,1,1,1,8], [1,1,1,2,7], [1,1,1,9], [1,1,3,7], [1,1,5,5]]

set_option maxHeartbeats 1000000 in
private theorem finish_profiles (hfour : FourColorBound) {r : ℝ} {X I : Finset (Space 7)}
    (hX : Residual r X) (hI : IsShortTriple X I)
    (S : Set ↥(X \ I)) (hs : S.ncard = 2) (l : List ℕ) (hl : l ∈ profiles2)
    (he : (l : Multiset ℕ) = (letI := Fintype.ofFinite (Remainder S).ConnectedComponent;
      (univ : Finset (Remainder S).ConnectedComponent).val.map (fun C => C.supp.ncard))) : False := by
  obtain ⟨s,t,_,rfl⟩ := Set.ncard_eq_two.mp hs
  obtain ⟨L,hL,hcross,hfold,hshort,hnear⟩ := profile_lists_two hX hI s t l he
  have hsX := (Finset.mem_sdiff.mp s.prop).1
  have htX := (Finset.mem_sdiff.mp t.prop).1
  have hshape : (∃ k b, l = List.replicate k 1 ++ [b] ∧ ((k = 4 ∧ b = 8) ∨ (k = 3 ∧ b = 9))) ∨
    (∃ k b c, l = List.replicate k 1 ++ [b,c] ∧ ((k = 3 ∧ b = 2 ∧ c = 7) ∨
      (k = 2 ∧ b = 3 ∧ c = 7) ∨ (k = 2 ∧ b = 5 ∧ c = 5))) := by
    simp only [profiles2,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨4,8,rfl,Or.inl ⟨rfl,rfl⟩⟩
    · exact Or.inr ⟨3,2,7,rfl,Or.inl ⟨rfl,rfl,rfl⟩⟩
    · exact Or.inl ⟨3,9,rfl,Or.inr ⟨rfl,rfl⟩⟩
    · exact Or.inr ⟨2,3,7,rfl,Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)⟩
    · exact Or.inr ⟨2,5,5,rfl,Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)⟩
  rcases hshape with ⟨k,b,hl,hshape⟩ | ⟨k,b,c,hl,hshape⟩
  · obtain ⟨K,T,hKc,hKl,hKn,hT,_,_,hKT,hU⟩ :=
      split_singletons k L [b] _ (hL.trans hl) hcross hnear
    cases T with
    | nil => simp at hT
    | cons B T =>
      cases T with
      | nil =>
        have hb : B.card = b := by simpa using hT
        have hKB := hKT B (by simp)
        have hset : K ∪ B = (X \ I) \ {s.val,t.val} := by simpa [hfold] using hU
        have hUi : insert s.val (insert t.val (K ∪ B)) = X \ I := by
          rw [hset]
          exact insert_two_sdiff s.prop t.prop
        exact solve_one_layout hfour hX hI hsX htX hKl hKB hKn hUi (by rwa [hKc,hb])
      | cons _ _ => simp at hT
  · obtain ⟨K,T,hKc,hKl,hKn,hT,hTc,hTL,hKT,hU⟩ :=
      split_singletons k L [b,c] _ (hL.trans hl) hcross hnear
    cases T with
    | nil => simp at hT
    | cons B T =>
      cases T with
      | nil => simp at hT
      | cons C T =>
        cases T with
        | nil =>
          have ⟨hb,hc⟩ : B.card = b ∧ C.card = c := by simpa using hT
          have hKB := hKT B (by simp)
          have hKC := hKT C (by simp)
          have hBC := (List.pairwise_cons.mp hTc).1 C (by simp)
          have hBs := hshort B (hTL (by simp)) (by rcases hshape with h | h | h <;> omega)
          have hset : K ∪ (B ∪ C) = (X \ I) \ {s.val,t.val} := by simpa [hfold] using hU
          exact solve_two_layout hX hI hsX htX hKl hKB hKC hBC hBs hKn hset s.prop t.prop
            (by rwa [hKc,hb,hc])
        | cons _ _ => simp at hT

private abbrev Clause := List Nat
private abbrev RupAssignment := Nat → Bool
private abbrev BlockDB := Nat → List Clause
private abbrev Step := Clause × List Nat

private def flipLit (x : Nat) : Nat := if x % 2 = 0 then x + 1 else x - 1

private def valLit (v : RupAssignment) (x : Nat) : Bool :=
  v (x / 2) == (x % 2 == 1)

private lemma val_flip (v : RupAssignment) (x : Nat) :
    valLit v (flipLit x) = !(valLit v x) := by
  unfold flipLit
  rcases Nat.mod_two_eq_zero_or_one x with hm | hm
  · simp [hm, valLit, show (x + 1) / 2 = x / 2 by omega,
      show (x + 1) % 2 = 1 by omega]
  · simp [hm, valLit, show (x - 1) / 2 = x / 2 by omega,
      show (x - 1) % 2 = 0 by omega]

private def clauseTrue (v : RupAssignment) (c : Clause) : Prop :=
  ∃ x ∈ c, valLit v x = true

private def pushLit (env x : Nat) : Nat := env ||| (1 <<< x)

private lemma test_pushLit (env x y : Nat) :
    (pushLit env x).testBit y = (env.testBit y || (x == y)) := by
  simp [pushLit,Nat.shiftLeft_eq, Nat.testBit_two_pow, Bool.beq_eq_decide_eq]

private def litBits : List Nat → Nat
  | [] => 0
  | x :: xs => pushLit (litBits xs) x

private lemma has_litBits {l : List Nat} {x : Nat} :
    (litBits l).testBit x = true → x ∈ l := by
  induction l with
  | nil => simp [litBits]
  | cons a l ih =>
    simp only [litBits,test_pushLit,Bool.or_eq_true,beq_iff_eq,List.mem_cons]
    rintro (h | h)
    · exact Or.inr (ih h)
    · exact Or.inl h.symm

private def propagate (env : Nat) : List Clause → Bool
  | [] => false
  | c :: cs =>
    match c.filter (fun x => !(env.testBit (flipLit x))) with
    | [] => true
    | [x] => propagate (pushLit env x) cs
    | _ => false

private lemma propagate_sound (v : RupAssignment) (env : Nat) (steps : List Clause)
    (hev : ∀ x, env.testBit x = true → valLit v x = true)
    (hs : ∀ c ∈ steps, clauseTrue v c) (h : propagate env steps = true) : False := by
  induction steps generalizing env with
  | nil => simp [propagate] at h
  | cons c cs ih =>
    obtain ⟨x,hx,hv⟩ := hs c (by simp)
    have hf : x ∈ c.filter (fun y => !(env.testBit (flipLit y))) := by
      refine List.mem_filter.mpr ⟨hx, ?_⟩
      cases he : env.testBit (flipLit x)
      · rfl
      · have hh := hev _ he
        simp [val_flip,hv] at hh
    unfold propagate at h
    split at h
    · rename_i he
      rw [he] at hf
      simp at hf
    · rename_i y he
      rw [he,List.mem_singleton] at hf
      subst y
      apply ih (pushLit env x) _ (fun d hd => hs d (by simp [hd])) h
      intro z hz
      rw [test_pushLit,Bool.or_eq_true,beq_iff_eq] at hz
      rcases hz with hz | rfl
      · exact hev z hz
      · exact hv
    · contradiction

private lemma rup_sound (v : RupAssignment) (clauses : List Clause) (goal : Clause)
    (h : propagate (litBits (goal.map flipLit)) clauses = true)
    (hv : ∀ c ∈ clauses, clauseTrue v c) : clauseTrue v goal := by
  classical
  by_contra hno
  apply propagate_sound v (litBits (goal.map flipLit)) clauses _ hv h
  intro l hl
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (has_litBits hl)
  rw [val_flip]
  cases he : valLit v j
  · rfl
  · exact (hno ⟨j,hj,he⟩).elim

private def dbLookup (db : BlockDB) (bucket : Nat) (cur : Array Clause) (i : Nat) : Option Clause :=
  if i / 64 = bucket then cur[i % 64]? else (db (i / 64))[i % 64]?

private def dbTrue (v : RupAssignment) (db : BlockDB) : Prop :=
  ∀ a c, c ∈ db a → clauseTrue v c

private def dbPush (db : BlockDB) (bucket : Nat) (l : List Clause) : BlockDB :=
  fun i => if i = bucket then l else db i

private lemma selected_clause {v : RupAssignment} {db : BlockDB} {bucket : Nat} {cur : Array Clause}
    (hdb : dbTrue v db) (hcur : ∀ c ∈ cur, clauseTrue v c)
    {i : Nat} {c : Clause} (h : dbLookup db bucket cur i = some c) : clauseTrue v c := by
  unfold dbLookup at h
  split at h
  · exact hcur c (Array.mem_of_getElem? h)
  · exact hdb _ _ (List.mem_of_getElem? h)

private def runRup (db : BlockDB) (bucket : Nat) (cur : Array Clause) : List Step → Option (Array Clause)
  | [] => some cur
  | (goal, ids) :: steps =>
    match ids.mapM (dbLookup db bucket cur) with
    | none => none
    | some hints =>
      if propagate (litBits (goal.map flipLit)) hints then runRup db bucket (cur.push goal) steps
      else none

private lemma mapM_hints {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) {y : β} (hy : y ∈ ys) : ∃ x ∈ xs, f x = some y := by
  induction xs generalizing ys with
  | nil =>
    simp at h
    subst ys
    simp at hy
  | cons x xs ih =>
    cases hx : f x with
    | none => simp [hx,List.mapM_cons] at h
    | some z =>
      cases hxs : xs.mapM f with
      | none => simp [hx,hxs,List.mapM_cons] at h
      | some zs =>
        have he : z :: zs = ys := by simpa [hx,hxs,List.mapM_cons] using h
        subst ys
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨x,by simp,hx⟩
        · obtain ⟨x',hx',he'⟩ := ih hxs hy
          exact ⟨x',by simp [hx'],he'⟩

private lemma runRup_sound (v : RupAssignment) (db : BlockDB) (bucket : Nat) (todo : List Step)
    (cur out : Array Clause) (hdb : dbTrue v db) (hc : ∀ c ∈ cur, clauseTrue v c)
    (h : runRup db bucket cur todo = some out) : ∀ c ∈ out, clauseTrue v c := by
  induction todo generalizing cur with
  | nil =>
    obtain rfl : cur = out := by simpa [runRup] using h
    exact hc
  | cons step todo ih =>
    obtain ⟨goal,ids⟩ := step
    simp only [runRup] at h
    split at h
    · contradiction
    · rename_i hints hh
      split at h
      · rename_i hp
        have hg := rup_sound v hints goal hp (by
          intro c hc'
          obtain ⟨i,_,hi⟩ := mapM_hints hh hc'
          exact selected_clause hdb hc hi)
        apply ih _ _ h
        intro c hm
        rcases Array.mem_push.mp hm with hmem | rfl
        · exact hc c hmem
        · exact hg
      · contradiction

private lemma runRup_output (db : BlockDB) (bucket : Nat) (todo : List Step) (cur out : Array Clause)
    (h : runRup db bucket cur todo = some out) : out = cur ++ (todo.map Prod.fst).toArray := by
  induction todo generalizing cur with
  | nil => simpa [runRup] using h.symm
  | cons step todo ih =>
    obtain ⟨goal,ids⟩ := step
    simp only [runRup] at h
    split at h
    · contradiction
    · split at h
      · rw [ih (cur.push goal) h]
        apply Array.toList_inj.mp
        simp
      · contradiction

private lemma runRup_bucket_sound (v : RupAssignment) (todo : List Step) (db : BlockDB) (bucket : Nat)
    (hb : dbTrue v db) (h : (runRup db bucket #[] todo).isSome = true) :
    dbTrue v (dbPush db bucket (todo.map Prod.fst)) := by
  obtain ⟨out,ho⟩ := Option.isSome_iff_exists.mp h
  have hc := runRup_sound v db bucket todo #[] out hb (by simp) ho
  rw [runRup_output _ _ _ _ _ ho,Array.empty_append] at hc
  intro a c hmem
  unfold dbPush at hmem
  split at hmem
  · exact hc c (List.mem_toArray.mpr hmem)
  · exact hb a c hmem

private def unpackHints (offset : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, v =>
    if v = 0 then []
    else if v % 2 = 1 then (v % 16384 / 2) :: unpackHints offset fuel (v / 16384)
    else if v % 4 = 2 then (offset - (v % 256 / 4 + 1)) :: unpackHints offset fuel (v / 256)
    else (v % 256 / 4 - 1) :: unpackHints offset fuel (v / 256)

private def unpackClause : Nat → Nat → Clause
  | 0, _ => []
  | fuel + 1, v => if v = 0 then [] else (v % 256 - 1) :: unpackClause fuel (v / 256)

private def packedSteps (offset : Nat) : List (Nat × Nat) → List Step
  | [] => []
  | (c,v) :: l => (unpackClause 64 c, unpackHints offset 256 v) :: packedSteps (offset + 1) l

-- Credit: @bigdegenenergy

private abbrev GClause := List Nat
private abbrev Short := Nat → Nat → Bool

private def orderedEdges : List Nat → List (Nat × Nat)
  | [] => []
  | x :: xs => xs.map (x, ·) ++ orderedEdges xs

private def edgeVar (n x y : Nat) : Nat := n * min x y + max x y

private def satVal (n : Nat) (g : Short) (v : Nat) : Bool :=
  g (v / n) (v % n)

private def graphLit (n : Nat) (p : Nat × Nat) (truth : Bool) : Nat :=
  2 * edgeVar n p.1 p.2 + if truth then 1 else 0

private def graphTrue (n : Nat) (g : Short) (c : GClause) : Prop :=
  ∃ x ∈ c, (satVal n g (x / 2) == (x % 2 == 1)) = true

private lemma satVal_edgeVar {n x y : Nat} (g : Short) (hg : ∀ x y, g x y = g y x)
    (hx : x < n) (hy : y < n) :
    satVal n g (edgeVar n x y) = g x y := by
  have hm : max x y < n := max_lt hx hy
  have hn : 0 < n := Nat.zero_lt_of_lt hx
  unfold satVal edgeVar
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
  have hq : (n * min x y + max x y) / n = min x y := by
    rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hm, Nat.add_zero]
  rw [hq]
  rcases le_total x y with h | h
  · simp [min_eq_left h, max_eq_right h]
  · simpa [min_eq_right h, max_eq_left h] using hg y x

private lemma graphLit_true {n x y : Nat} (g : Short) (hg : ∀ x y, g x y = g y x)
    (hx : x < n) (hy : y < n) {truth : Bool} (h : g x y = truth) :
    (satVal n g (graphLit n (x,y) truth / 2) ==
      (graphLit n (x,y) truth % 2 == 1)) = true := by
  cases truth <;>
    simp [graphLit, show (2 * edgeVar n x y + 1) / 2 = edgeVar n x y by omega,
      show (2 * edgeVar n x y + 1) % 2 = 1 by omega, satVal_edgeVar g hg hx hy, h]

private lemma orderedEdges_bounds {L : List Nat} {p : Nat × Nat} (h : p ∈ orderedEdges L) :
    p.1 ∈ L ∧ p.2 ∈ L := by
  induction L with
  | nil => simp [orderedEdges] at h
  | cons x L ih =>
    rw [orderedEdges, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
      simp [hy]
    · obtain ⟨h₁,h₂⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ h₁, List.mem_cons_of_mem _ h₂⟩

private inductive GraphPremise
  | fixed (a b : Nat) (short : Bool)
  | noClique (vertices : List Nat)
  | noShort (vertices : List Nat)
  | minimumDegree (v : Nat) (shortNeighbors : List Nat)
  | forbiddenColoring (classes : List (List Nat))
  deriving DecidableEq

private def encodePremise (n : Nat) : GraphPremise → GClause
  | .fixed a b s => [graphLit n (a,b) s]
  | .noClique L => (orderedEdges L).map (graphLit n · true)
  | .noShort L => (orderedEdges L).map (graphLit n · false)
  | .minimumDegree v L => L.map (fun w => graphLit n (v,w) false)
  | .forbiddenColoring C => C.flatMap (fun L => (orderedEdges L).map (graphLit n · false))

private structure GraphFacts (g : Short) (n k omega alpha : Nat) : Prop where
  symmetric : ∀ x y, g x y = g y x
  noClique : ∀ L : List Nat, L.Nodup → L.length = omega → (∀ x ∈ L, x < n) →
    ∃ p ∈ orderedEdges L, g p.1 p.2 = true
  noShort : ∀ L : List Nat, L.Nodup → L.length = alpha + 1 → (∀ x ∈ L, x < n) →
    ∃ p ∈ orderedEdges L, g p.1 p.2 = false
  minimumDegree : ∀ v < n, ∀ L : List Nat, L.Nodup → v ∉ L →
    L.length = n-k → (∀ w ∈ L, w < n) → ∃ w ∈ L, g v w = false
  forbiddenColoring : ∀ C : List (List Nat), C.length = k →
    C.flatten.Perm (List.range n) → ∃ L ∈ C, ∃ p ∈ orderedEdges L, g p.1 p.2 = false

private def validPremise (g : Short) (n k omega alpha : Nat) : GraphPremise → Prop
  | .fixed a b s => a < n ∧ b < n ∧ g a b = s
  | .noClique L => L.Nodup ∧ L.length = omega ∧ ∀ x ∈ L, x < n
  | .noShort L => L.Nodup ∧ L.length = alpha + 1 ∧ ∀ x ∈ L, x < n
  | .minimumDegree v L => v < n ∧ L.Nodup ∧ v ∉ L ∧ L.length = n-k ∧ ∀ w ∈ L, w < n
  | .forbiddenColoring C => C.length = k ∧ C.flatten.Perm (List.range n)

private lemma graphPremise_sound {g : Short} {n k omega alpha : Nat} (h : GraphFacts g n k omega alpha)
    {p : GraphPremise} (hp : validPremise g n k omega alpha p) :
    graphTrue n g (encodePremise n p) := by
  cases p with
  | fixed a b s =>
    obtain ⟨ha,hb,hg⟩ := hp
    exact ⟨_, by simp [encodePremise], graphLit_true g h.symmetric ha hb hg⟩
  | noClique L =>
    obtain ⟨hd,hl,hm⟩ := hp
    obtain ⟨p,hp,hg⟩ := h.noClique L hd hl hm
    obtain ⟨h₁,h₂⟩ := orderedEdges_bounds hp
    exact ⟨_, List.mem_map.mpr ⟨p,hp,rfl⟩, graphLit_true g h.symmetric (hm _ h₁) (hm _ h₂) hg⟩
  | noShort L =>
    obtain ⟨hd,hl,hm⟩ := hp
    obtain ⟨p,hp,hg⟩ := h.noShort L hd hl hm
    obtain ⟨h₁,h₂⟩ := orderedEdges_bounds hp
    exact ⟨_, List.mem_map.mpr ⟨p,hp,rfl⟩, graphLit_true g h.symmetric (hm _ h₁) (hm _ h₂) hg⟩
  | minimumDegree v L =>
    obtain ⟨hv,hd,hn,hl,hm⟩ := hp
    obtain ⟨w,hw,hg⟩ := h.minimumDegree v hv L hd hn hl hm
    exact ⟨_, List.mem_map.mpr ⟨w,hw,rfl⟩, graphLit_true g h.symmetric hv (hm _ hw) hg⟩
  | forbiddenColoring C =>
    obtain ⟨hl,hperm⟩ := hp
    obtain ⟨L,hL,p,hp,hg⟩ := h.forbiddenColoring C hl hperm
    obtain ⟨h₁,h₂⟩ := orderedEdges_bounds hp
    have hbound (x) (hx : x ∈ L) : x < n :=
      List.mem_range.mp (hperm.mem_iff.mp (List.mem_flatten.mpr ⟨L,hL,hx⟩))
    refine ⟨_, List.mem_flatMap.mpr ⟨L,hL,List.mem_map.mpr ⟨p,hp,rfl⟩⟩, ?_⟩
    exact graphLit_true g h.symmetric (hbound _ h₁) (hbound _ h₂) hg

private lemma orderedEdges_either {L : List Nat} {x y : Nat}
    (hx : x ∈ L) (hy : y ∈ L) (hne : x ≠ y) :
    (x,y) ∈ orderedEdges L ∨ (y,x) ∈ orderedEdges L := by
  induction L with
  | nil => simp at hx
  | cons a L ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · have hy := (List.mem_cons.mp hy).resolve_left hne.symm
      exact Or.inl (List.mem_append_left _ (List.mem_map.mpr ⟨y,hy,rfl⟩))
    · rcases List.mem_cons.mp hy with hya | hy
      · exact Or.inr (List.mem_append_left _ (List.mem_map.mpr ⟨x,hx,by simp [hya]⟩))
      · exact (ih hx hy).imp (List.mem_append_right _) (List.mem_append_right _)

private lemma listClassAt {n k : Nat} {C : List (List Nat)}
    (hs : C.length = k) (hc : C.flatten.Perm (List.range n))
    (x : Fin n) : ∃ i : Fin k, x.val ∈ C[i.val]'(by rw [hs]; exact i.isLt) := by
  have hx : x.val ∈ C.flatten := hc.mem_iff.mpr (List.mem_range.mpr x.isLt)
  obtain ⟨L,hL,hxL⟩ := List.mem_flatten.mp hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hL
  exact ⟨⟨i,hs ▸ hi⟩,hxL⟩

private lemma noColor_clauses {n k : Nat} {g : Short} (hg : ∀ x y, g x y = g y x)
    (hnc : ¬ ∃ c : Fin n → Fin k, ∀ i j, i ≠ j → c i = c j → g i.val j.val = true)
    (C : List (List Nat)) (hs : C.length = k) (hc : C.flatten.Perm (List.range n)) :
    ∃ L ∈ C, ∃ p ∈ orderedEdges L, g p.1 p.2 = false := by
  classical
  by_contra! hh
  apply hnc
  let c (x : Fin n) := (listClassAt hs hc x).choose
  refine ⟨c, ?_⟩
  intro x y hxy he
  have hxm := (listClassAt hs hc x).choose_spec
  have hym := (listClassAt hs hc y).choose_spec
  change x.val ∈ C[(c x).val]'(by rw [hs]; exact (c x).isLt) at hxm
  change y.val ∈ C[(c y).val]'(by rw [hs]; exact (c y).isLt) at hym
  simp only [← he] at hym
  let L := C[(c x).val]'(by rw [hs]; exact (c x).isLt)
  have hLC : L ∈ C := List.getElem_mem _
  rcases orderedEdges_either hxm hym (fun h => hxy (Fin.ext h)) with h | h
  · have := hh L hLC (x.val,y.val) h
    simpa using this
  · have := hh L hLC (y.val,x.val) h
    simpa [hg y.val x.val] using this

private lemma noClique_clauses {g : Short} {n q : Nat} (hg : ∀ x y, g x y = g y x)
    (h : ∀ S : Finset Nat, S.card = q → (∀ i ∈ S, i < n) →
      ¬ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → g i j = false)
    (L : List Nat) (hL : L.Nodup) (hlen : L.length = q) (hn : ∀ x ∈ L, x < n) :
    ∃ p ∈ orderedEdges L, g p.1 p.2 = true := by
  classical
  by_contra! hh
  apply h L.toFinset (by simpa [List.toFinset_card_of_nodup hL] using hlen)
    (fun i hi => hn i (List.mem_toFinset.mp hi))
  intro i hi j hj hij
  rcases orderedEdges_either (List.mem_toFinset.mp hi) (List.mem_toFinset.mp hj) hij with he | he
  · simpa using hh (i,j) he
  · simpa [hg j i] using hh (j,i) he

private lemma minDegree_clauses {g : Short} {n k : Nat}
    (h : ∀ v < n, k ≤ ((Finset.range n).filter (fun j => j ≠ v ∧ g v j = false)).card)
    (v : Nat) (hv : v < n) (L : List Nat) (hL : L.Nodup) (hnm : v ∉ L)
    (hlen : L.length = n-k) (hn : ∀ x ∈ L, x < n) :
    ∃ w ∈ L, g v w = false := by
  classical
  by_contra! hh
  let A := (Finset.range n).filter (fun j => j ≠ v ∧ g v j = false)
  have hA : k ≤ A.card := h v hv
  have hdisj : Disjoint (insert v L.toFinset) A := by
    apply Finset.disjoint_left.mpr
    intro x hx hxA
    have hxA' := (Finset.mem_filter.mp hxA).2
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hxA'.1 rfl
    · have hx' := hh x (List.mem_toFinset.mp hx)
      simp [hxA'.2] at hx'
  have hsub : insert v L.toFinset ∪ A ⊆ Finset.range n := by
    apply Finset.union_subset _ (Finset.filter_subset _ _)
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_range.mpr hv
    · exact Finset.mem_range.mpr (hn x (List.mem_toFinset.mp hx))
  have hsum := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem
    (by simpa using hnm), List.toFinset_card_of_nodup hL, hlen, Finset.card_range] at hsum
  omega

open Finset Metric

private noncomputable def diameterShort {E : Type*} [PseudoMetricSpace E] {P : Finset E} {n : Nat}
    (e : Fin n ≃ P) (i j : Nat) : Bool :=
  if hi : i < n then if hj : j < n then decide (dist (e ⟨i,hi⟩).val (e ⟨j,hj⟩).val ≠ 1)
  else false else false

private lemma diameterShort_eq {E : Type*} [PseudoMetricSpace E] {P : Finset E} {n : Nat}
    (e : Fin n ≃ P) (i j : Fin n) :
    diameterShort e i.val j.val = decide (dist (e i).val (e j).val ≠ 1) := by
  simp only [diameterShort, dif_pos i.isLt, dif_pos j.isLt, Fin.eta]

private lemma diameterShort_symm {E : Type*} [PseudoMetricSpace E] {P : Finset E} {n : Nat}
    (e : Fin n ≃ P) (i j : Nat) : diameterShort e i j = diameterShort e j i := by
  by_cases hi : i < n <;> by_cases hj : j < n <;>
    simp [diameterShort, hi, hj, _root_.dist_comm]

private lemma diameter_list_witness {E : Type*} [PseudoMetricSpace E] {P : Finset E} {n q : Nat}
    (e : Fin n ≃ P) (sign : Bool)
    (h : ∀ K ⊆ P, K.card = q → ¬ ∀ x ∈ K, ∀ y ∈ K, x ≠ y →
      decide (dist x y ≠ 1) = !sign)
    (L : List Nat) (hd : L.Nodup) (hc : L.length = q) (hn : ∀ i ∈ L, i < n) :
    ∃ p ∈ orderedEdges L, diameterShort e p.1 p.2 = sign := by
  classical
  by_contra! hnot
  let s : Finset Nat := L.toFinset
  have hs (i : s) : i.val < n := hn _ (List.mem_toFinset.mp i.prop)
  let f : s → E := fun i => (e ⟨i.val,hs i⟩).val
  have hf : Function.Injective f := fun i j h => Subtype.ext
    (congrArg Fin.val (e.injective (Subtype.ext h)))
  let K := s.attach.image f
  have hKP : K ⊆ P := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact (e ⟨i.val,hs i⟩).prop
  have hKq : K.card = q := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_attach]
    exact (List.toFinset_card_of_nodup hd).trans hc
  apply h K hKP hKq
  intro x hx y hy hxy
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
  have hij : i.val ≠ j.val := fun he => hxy (congrArg f (Subtype.ext he))
  rcases orderedEdges_either (List.mem_toFinset.mp i.prop) (List.mem_toFinset.mp j.prop) hij with h | h
  · have hb := hnot (i.val,j.val) h
    rw [show diameterShort e i.val j.val = decide (dist (f i) (f j) ≠ 1) from
      diameterShort_eq e ⟨i.val,hs i⟩ ⟨j.val,hs j⟩] at hb
    cases sign <;> cases hdij : decide (dist (f i) (f j) ≠ 1) <;> simp_all
  · have hb := hnot (j.val,i.val) h
    rw [diameterShort_symm e j.val i.val,
      show diameterShort e i.val j.val = decide (dist (f i) (f j) ≠ 1) from
      diameterShort_eq e ⟨i.val,hs i⟩ ⟨j.val,hs j⟩] at hb
    cases sign <;> cases hdij : decide (dist (f i) (f j) ≠ 1) <;> simp_all

private lemma diameter_minDegree {E : Type*} [PseudoMetricSpace E] {P : Finset E} {n k : Nat}
    (e : Fin n ≃ P)
    (hdeg : ∀ x ∈ P, k ≤ (P.filter (fun y => dist x y = 1)).card) :
    ∀ v < n, k ≤ ((Finset.range n).filter (fun i => i ≠ v ∧ diameterShort e v i = false)).card := by
  classical
  intro v hv
  let x := e ⟨v,hv⟩
  have hx := hdeg x.val x.prop
  apply hx.trans
  refine Finset.card_le_card_of_injOn (fun y => if hy : y ∈ P then (e.symm ⟨y,hy⟩).val else 0) ?_ ?_
  · intro y hy
    obtain ⟨hyP,hxy⟩ := Finset.mem_filter.mp hy
    change (if hy : y ∈ P then (e.symm ⟨y,hy⟩).val else 0) ∈
      (Finset.range n).filter (fun i => i ≠ v ∧ diameterShort e v i = false)
    rw [dif_pos hyP, Finset.mem_filter, Finset.mem_range]
    let j := e.symm ⟨y,hyP⟩
    refine ⟨j.isLt, ?_, ?_⟩
    · intro hj
      have hh : j = ⟨v,hv⟩ := Fin.ext hj
      have he := congrArg e hh
      have hey : y = x.val := by simpa [j,x] using congrArg Subtype.val he
      simp [hey] at hxy
    · change diameterShort e (⟨v,hv⟩ : Fin n).val j.val = false
      rw [diameterShort_eq]
      simpa [j,x] using hxy
  · intro a ha b hb he
    obtain ⟨haP,_⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbP,_⟩ := Finset.mem_filter.mp hb
    simp only [dif_pos haP,dif_pos hbP] at he
    exact congrArg Subtype.val (e.symm.injective (Fin.ext he))

private lemma diameter_graph_facts {E : Type*} [PseudoMetricSpace E] {P : Finset E}
    {n k q a : Nat} (e : Fin n ≃ P)
    (hcl : ∀ K ⊆ P, K.card = q → ¬ ∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist x y = 1)
    (hs : ∀ K ⊆ P, K.card = a+1 → ¬ ∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist x y ≠ 1)
    (hdeg : ∀ x ∈ P, k ≤ (P.filter (fun y => dist x y = 1)).card)
    (hcol : ¬ ∃ c : P → Fin k, ∀ u v : P, dist u.val v.val = 1 → c u ≠ c v) :
    GraphFacts (diameterShort e) n k q a := by
  refine ⟨diameterShort_symm e, ?_, ?_, ?_, ?_⟩
  · exact diameter_list_witness e true (by simpa using hcl)
  · exact diameter_list_witness e false (by simpa using hs)
  · exact minDegree_clauses (diameter_minDegree e hdeg)
  · apply noColor_clauses (diameterShort_symm e)
    rintro ⟨c,hc⟩
    apply hcol
    refine ⟨fun x => c (e.symm x), ?_⟩
    intro x y hxy hce
    have hne : e.symm x ≠ e.symm y := by
      intro hh
      have he := e.symm.injective hh
      simp [he] at hxy
    have h := hc (e.symm x) (e.symm y) hne hce
    rw [diameterShort_eq, decide_eq_true_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    exact h hxy

open Finset

-- Credit: @bigdegenenergy

private lemma ordered_labels {V : Type*} [Fintype V] (f : V → Nat) :
    ∃ e : Fin (Fintype.card V) ≃ V, Monotone (f ∘ e) := by
  classical
  let n := Fintype.card V
  let e₀ : V ≃ Fin n := Fintype.equivFin V
  let tag (x : V) := n * f x + (e₀ x).val
  have hmod (x : V) : tag x % n = (e₀ x).val := by
    change (n * f x + (e₀ x).val) % n = (e₀ x).val
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (e₀ x).isLt]
  have hdiv (x : V) : tag x / n = f x := by
    have hn : 0 < n := Nat.zero_lt_of_lt (e₀ x).isLt
    change (n * f x + (e₀ x).val) / n = f x
    rw [Nat.mul_add_div hn,Nat.div_eq_of_lt (e₀ x).isLt,Nat.add_zero]
  have hinj : Function.Injective tag := by
    intro x y h
    apply e₀.injective
    apply Fin.ext
    simpa only [hmod] using congrArg (· % n) h
  let T := (univ : Finset V).image tag
  have hc : T.card = n := by rw [Finset.card_image_of_injective _ hinj]; exact Finset.card_univ
  let e₁ : V ≃ T := Equiv.ofBijective (fun x => ⟨tag x,Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩)
    ⟨fun _ _ h => hinj (congrArg Subtype.val h),fun t => by
      obtain ⟨x,_,h⟩ := Finset.mem_image.mp t.prop
      exact ⟨x,Subtype.ext h⟩⟩
  let e : Fin n ≃ V := (T.orderIsoOfFin hc).toEquiv.trans e₁.symm
  refine ⟨e, ?_⟩
  have he (i : Fin n) : tag (e i) = (T.orderIsoOfFin hc i).val := by
    change (e₁ (e₁.symm ((T.orderIsoOfFin hc) i))).val = _
    rw [e₁.apply_symm_apply]
  intro i j hij
  have hm : tag (e i) ≤ tag (e j) := by
    rw [he,he]
    exact (T.orderIsoOfFin hc).monotone hij
  simpa only [Function.comp_apply,hdiv] using Nat.div_le_div_right (c := n) hm

private def rowCode (g : Short) (x : Nat) : Nat :=
  (!g 0 x).toNat + 2 * (!g 1 x).toNat + 4 * (!g 2 x).toNat

private def sortedClause (n x y p q : Nat) : Clause :=
  (List.range 3).map (fun i => graphLit n (i,x) (p.testBit i)) ++
  (List.range 3).map (fun i => graphLit n (i,y) (q.testBit i))

private lemma three_bit_value (p : Fin 8) :
    (p.val.testBit 0).toNat + 2 * (p.val.testBit 1).toNat +
      4 * (p.val.testBit 2).toNat = p.val := by
  revert p
  decide +kernel

private lemma sortedClause_sound {g : Short} {n x y p q : Nat}
    (hs : ∀ x y, g x y = g y x) (hn : 3 ≤ n) (hx : x < n) (hy : y < n)
    (hp : p < 8) (hq : q < 8) (hpq : q < p) (hxy : rowCode g x ≤ rowCode g y) :
    clauseTrue (satVal n g) (sortedClause n x y p q) := by
  classical
  by_contra hno
  have test (z a : Nat) (hz : z < n)
      (hmem : ∀ i < 3, graphLit n (i,z) (a.testBit i) ∈ sortedClause n x y p q)
      (i : Nat) (hi : i < 3) :
      (!g i z) = a.testBit i := by
    by_contra hm
    have he : g i z = a.testBit i := by cases h1 : g i z <;> cases h2 : a.testBit i <;> simp_all
    exact hno ⟨_,hmem i hi,graphLit_true g hs (by omega) hz he⟩
  have ex (i : Nat) (hi : i < 3) : (!g i x) = p.testBit i := by
    apply test x p hx _ i hi
    intro j hj
    exact List.mem_append_left _ (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩)
  have ey (i : Nat) (hi : i < 3) : (!g i y) = q.testBit i := by
    apply test y q hy _ i hi
    intro j hj
    exact List.mem_append_right _ (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩)
  have hpx := three_bit_value ⟨p,hp⟩
  have hqy := three_bit_value ⟨q,hq⟩
  change (p.testBit 0).toNat + 2*(p.testBit 1).toNat + 4*(p.testBit 2).toNat = p at hpx
  change (q.testBit 0).toNat + 2*(q.testBit 1).toNat + 4*(q.testBit 2).toNat = q at hqy
  dsimp [rowCode] at hxy
  rw [ex 0 (by decide +kernel),ex 1 (by decide +kernel),ex 2 (by decide +kernel),
    ey 0 (by decide +kernel),ey 1 (by decide +kernel),ey 2 (by decide +kernel)] at hxy
  omega

private def crossCount (g : Short) (n i : Nat) : Nat :=
  ∑ k : Fin 3, (g i (n - 3 + k.val)).toNat

private def shortMaskCount (p : Nat) : Nat :=
  ∑ k : Fin 3, (p.testBit k.val).toNat

private def crossClause (n i j p q : Nat) : Clause :=
  (List.range 3).map (fun k => graphLit n (i,n-3+k) (!p.testBit k)) ++
  (List.range 3).map (fun k => graphLit n (j,n-3+k) (!q.testBit k))

private lemma crossClause_sound {g : Short} {n i j p q : Nat}
    (hs : ∀ x y, g x y = g y x) (hn : 7 ≤ n) (hi : i < 3) (hj : j < 3)
    (hpq : shortMaskCount q < shortMaskCount p) (hij : crossCount g n i ≤ crossCount g n j) :
    clauseTrue (satVal n g) (crossClause n i j p q) := by
  classical
  by_contra hno
  have test (z a : Nat) (hz : z < 3)
      (hmem : ∀ k < 3, graphLit n (z,n-3+k) (!a.testBit k) ∈ crossClause n i j p q)
      (k : Fin 3) : g z (n-3+k.val) = a.testBit k.val := by
    by_contra hm
    have he : g z (n-3+k.val) = !a.testBit k.val := by
      cases h1 : g z (n-3+k.val) <;> cases h2 : a.testBit k.val <;> simp_all
    exact hno ⟨_,hmem k.val k.isLt,graphLit_true g hs (by omega) (by omega) he⟩
  have ex : crossCount g n i = shortMaskCount p := by
    unfold crossCount shortMaskCount
    apply Finset.sum_congr rfl
    intro k _
    rw [test i p hi (fun l hl => List.mem_append_left _
      (List.mem_map.mpr ⟨l,List.mem_range.mpr hl,rfl⟩)) k]
  have ey : crossCount g n j = shortMaskCount q := by
    unfold crossCount shortMaskCount
    apply Finset.sum_congr rfl
    intro k _
    rw [test j q hj (fun l hl => List.mem_append_right _
      (List.mem_map.mpr ⟨l,List.mem_range.mpr hl,rfl⟩)) k]
  omega

private inductive ColorInput
  | ordinary (p : GraphPremise)
  | sorted (x y p q : Nat)
  | coloring (bits : Nat)
  | crossOrder (i j p q : Nat)

private def colorPartition (n bits : Nat) : List (List Nat) :=
  (List.range 4).map (fun c => (List.range n).filter (fun a => (bits >>> (2*a)) % 4 == c))

private def colorInputClause (n : Nat) : ColorInput → Clause
  | .ordinary p => encodePremise n p
  | .sorted x y p q => sortedClause n x y p q
  | .crossOrder i j p q => crossClause n i j p q
  | .coloring bits => encodePremise n (.forbiddenColoring (colorPartition n bits))

private def colorInputShape (n : Nat) : ColorInput → Prop
  | .ordinary (.fixed x y s) =>
    x < n ∧ y < n ∧ x < y ∧ (if s then 9 ≤ n ∧ n - 3 ≤ x else 7 ≤ n ∧ y < 3)
  | .ordinary (.noShort _) => False
  | .ordinary p => validPremise (fun _ _ => false) n 4 4 10 p
  | .coloring bits => (colorPartition n bits).flatten.Perm (List.range n)
  | .crossOrder i j p q =>
    7 ≤ n ∧ i < j ∧ j < 3 ∧ p < 8 ∧ q < 8 ∧ shortMaskCount q < shortMaskCount p
  | .sorted x y p q =>
    7 ≤ n ∧ 3 ≤ x ∧ x < y ∧ y < n ∧ (y < n - 3 ∨ n - 3 ≤ x) ∧ p < 8 ∧ q < p

private instance (n : Nat) (p : ColorInput) : Decidable (colorInputShape n p) := by
  cases p with
  | ordinary p => cases p <;> unfold colorInputShape validPremise <;> infer_instance
  | sorted | coloring | crossOrder => unfold colorInputShape; infer_instance

private structure ColorLabels (g : Short) (n : Nat) : Prop where
  triangle : 7 ≤ n → ∀ i j, i < j → j < 3 → g i j = false
  triple : 9 ≤ n → ∀ i j, n - 3 ≤ i → i < j → j < n → g i j = true
  sorted : 7 ≤ n → ∀ x y, 3 ≤ x → x < y → y < n → (y < n - 3 ∨ n - 3 ≤ x) →
    rowCode g x ≤ rowCode g y
  cross : 7 ≤ n → ∀ i j, i < j → j < 3 → crossCount g n i ≤ crossCount g n j

private lemma colorInput_sound {g : Short} {n : Nat} (hn : 3 ≤ n)
    (h : GraphFacts g n 4 4 10) (hl : ColorLabels g n)
    {p : ColorInput} (hp : colorInputShape n p) :
    clauseTrue (satVal n g) (colorInputClause n p) := by
  cases p with
  | coloring bits =>
    change graphTrue n g (encodePremise n (.forbiddenColoring (colorPartition n bits)))
    exact graphPremise_sound h (p := .forbiddenColoring (colorPartition n bits))
      ⟨by simp [colorPartition],hp⟩
  | crossOrder i j p q =>
    obtain ⟨hn9,hij,hj,_,_,hpq⟩ := hp
    exact crossClause_sound h.symmetric hn9 (hij.trans hj) hj hpq (hl.cross hn9 i j hij hj)
  | sorted x y p q =>
    obtain ⟨hn8,hx,hxy,hy,hside,hp,hq⟩ := hp
    exact sortedClause_sound h.symmetric hn (hxy.trans hy) hy hp (hq.trans hp) hq
      (hl.sorted hn8 x y hx hxy hy hside)
  | ordinary p =>
    change graphTrue n g (encodePremise n p)
    apply graphPremise_sound h
    cases p with
    | fixed x y s =>
      obtain ⟨hx,hy,hxy,hh⟩ := hp
      refine ⟨hx,hy,?_⟩
      cases s
      · exact hl.triangle hh.1 x y hxy hh.2
      · exact hl.triple hh.1 x y hh.2 hxy hy
    | noShort => exact False.elim hp
    | noClique | minimumDegree | forbiddenColoring => exact hp

private lemma color_DB_sound {g : Short} {n : Nat} (hn : 3 ≤ n)
    (h : GraphFacts g n 4 4 10) (hl : ColorLabels g n) (input : List (List ColorInput))
    (hshape : input.all (fun ps => ps.all (fun p => decide (colorInputShape n p))) = true) :
    dbTrue (satVal n g) (fun j => ((input[j]?).getD []).map (colorInputClause n)) := by
  intro j c hc
  cases hj : input[j]? with
  | none => simp [hj] at hc
  | some ps =>
    have hps := List.mem_of_getElem? hj
    simp only [hj,Option.getD_some] at hc
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hc
    have hps' := List.all_eq_true.mp hshape ps hps
    exact colorInput_sound hn h hl (of_decide_eq_true (List.all_eq_true.mp hps' p hp))

private lemma emptyColorLabels {g : Short} {n : Nat} (hn : n < 7) : ColorLabels g n := by
  constructor <;> intro h <;> omega

private def color5Input0 : List ColorInput :=
  [.ordinary (.noClique [0,1,2,3]),
   .ordinary (.minimumDegree 0 [1]),
   .ordinary (.minimumDegree 0 [2]),
   .ordinary (.minimumDegree 0 [3]),
   .ordinary (.minimumDegree 1 [2]),
   .ordinary (.minimumDegree 1 [3]),
   .ordinary (.minimumDegree 2 [3])]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private theorem color5Input0OK : color5Input0.all (fun p => decide (colorInputShape 5 p)) = true := by
  decide +kernel

private def color5Inputs : List (List ColorInput) := [color5Input0]
private theorem color5InputOK : color5Inputs.all (fun ps => ps.all (fun p => decide (colorInputShape 5 p))) = true := by
  simp [color5Inputs, color5Input0OK]

private def color5DB0 : BlockDB :=
  fun j => ((color5Inputs[j]?).getD []).map (colorInputClause 5)

private def color5Steps1 : List Step :=
  packedSteps 64 [(0x1c,0x414100c0818),(0x0,0x1c02)]
private def color5DB1 : BlockDB :=
  dbPush color5DB0 1 (color5Steps1.map Prod.fst)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
private theorem color5Check1 : (runRup color5DB0 1 #[] color5Steps1).isSome = true := by
  decide +kernel

private theorem color5Impossible {g : Short} (hf : GraphFacts g 5 4 4 10)
    (hl : ColorLabels g 5) : False := by
  have h0 := color_DB_sound (by decide +kernel : 3 ≤ 5) hf hl color5Inputs color5InputOK
  have h1 := runRup_bucket_sound (satVal 5 g) color5Steps1 color5DB0 1 h0 color5Check1
  have hm : ([] : Clause) ∈ color5DB1 1 := by decide +kernel
  have h := h1 _ [] hm
  simpa [clauseTrue] using h

private def color6Input0 : List ColorInput :=
  [.ordinary (.noClique [0,1,2,3]),
   .ordinary (.noClique [0,1,3,4]),
   .ordinary (.noClique [0,1,2,4]),
   .ordinary (.noClique [0,2,3,4]),
   .ordinary (.minimumDegree 0 [1,2]),
   .ordinary (.minimumDegree 0 [1,3]),
   .ordinary (.minimumDegree 0 [1,4]),
   .ordinary (.minimumDegree 0 [2,3]),
   .ordinary (.minimumDegree 0 [2,4]),
   .ordinary (.minimumDegree 0 [3,4]),
   .ordinary (.minimumDegree 1 [0,2]),
   .ordinary (.minimumDegree 1 [0,4]),
   .ordinary (.minimumDegree 1 [2,3]),
   .ordinary (.minimumDegree 1 [2,4]),
   .ordinary (.minimumDegree 1 [3,4]),
   .ordinary (.minimumDegree 2 [0,4]),
   .ordinary (.minimumDegree 2 [1,4]),
   .ordinary (.minimumDegree 3 [0,2]),
   .ordinary (.minimumDegree 3 [1,2]),
   .ordinary (.minimumDegree 3 [2,4]),
   .coloring 0xe50,
   .coloring 0xd90,
   .coloring 0xe90,
   .coloring 0xda4,
   .coloring 0xe24,
   .coloring 0xe64,
   .coloring 0xc94,
   .coloring 0xd84,
   .coloring 0xd24,
   .coloring 0xc64,
   .coloring 0xe94,
   .coloring 0xe84,
   .coloring 0xca4,
   .coloring 0xe44,
   .coloring 0xe14]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private theorem color6Input0OK : color6Input0.all (fun p => decide (colorInputShape 6 p)) = true := by
  decide +kernel

private def color6Inputs : List (List ColorInput) := [color6Input0]
private theorem color6InputOK : color6Inputs.all (fun ps => ps.all (fun p => decide (colorInputShape 6 p))) = true := by
  simp [color6Inputs, color6Input0OK]

private def color6DB0 : BlockDB :=
  fun j => ((color6Inputs[j]?).getD []).map (colorInputClause 6)

private def color6Steps1 : List Step :=
  packedSteps 64 [(0x1611,0x88c7c6c342c),(0x2212160a04,0x88880200c),(0x22160a04,0x206),(0x2220160a,0x105c181402),
   (0x222016,0x47828241c020e),(0x2220,0x474703c383002),(0x1f,0x8846054504c48),(0x22,0x602),
   (0x5,0x4002),(0x11,0x4406),(0x3,0x580a),(0x7,0x640e),
   (0x13,0x6812),(0x0,0x41a06120e0a02)]
private def color6DB1 : BlockDB :=
  dbPush color6DB0 1 (color6Steps1.map Prod.fst)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
private theorem color6Check1 : (runRup color6DB0 1 #[] color6Steps1).isSome = true := by
  decide +kernel

private theorem color6Impossible {g : Short} (hf : GraphFacts g 6 4 4 10)
    (hl : ColorLabels g 6) : False := by
  have h0 := color_DB_sound (by decide +kernel : 3 ≤ 6) hf hl color6Inputs color6InputOK
  have h1 := runRup_bucket_sound (satVal 6 g) color6Steps1 color6DB0 1 h0 color6Check1
  have hm : ([] : Clause) ∈ color6DB1 1 := by decide +kernel
  have h := h1 _ [] hm
  simpa [clauseTrue] using h

private def color7Input0 : List ColorInput :=
  [.ordinary (.fixed 0 2 false),
   .ordinary (.fixed 0 1 false),
   .ordinary (.fixed 1 2 false),
   .ordinary (.noClique [0,1,2,5]),
   .ordinary (.noClique [0,1,2,3]),
   .ordinary (.noClique [0,1,2,4]),
   .ordinary (.noClique [0,1,2,6]),
   .coloring 0xe58,
   .coloring 0xd98,
   .ordinary (.minimumDegree 0 [3,5,6]),
   .ordinary (.minimumDegree 2 [3,4,5]),
   .coloring 0x31a1,
   .coloring 0x1e24,
   .ordinary (.noClique [0,1,3,4]),
   .ordinary (.noClique [0,2,3,5]),
   .ordinary (.noClique [1,2,3,6]),
   .ordinary (.minimumDegree 0 [4,5,6]),
   .ordinary (.minimumDegree 1 [4,5,6]),
   .ordinary (.minimumDegree 2 [4,5,6]),
   .ordinary (.minimumDegree 5 [1,2,6]),
   .coloring 0x36a4,
   .coloring 0x3849,
   .ordinary (.noClique [0,2,4,6]),
   .ordinary (.noClique [0,2,5,6]),
   .ordinary (.minimumDegree 5 [0,1,2]),
   .ordinary (.minimumDegree 5 [0,1,6]),
   .ordinary (.minimumDegree 5 [0,2,6]),
   .ordinary (.minimumDegree 5 [1,3,6]),
   .ordinary (.minimumDegree 6 [0,1,5]),
   .ordinary (.minimumDegree 6 [0,2,5]),
   .ordinary (.minimumDegree 6 [1,2,5]),
   .sorted 4 5 6 3,
   .sorted 4 5 6 5,
   .sorted 5 6 5 3,
   .sorted 5 6 6 3,
   .coloring 0x36a1,
   .ordinary (.noClique [0,2,3,4]),
   .ordinary (.noClique [0,2,3,6]),
   .ordinary (.noClique [0,2,4,5]),
   .ordinary (.noClique [0,3,4,5]),
   .ordinary (.noClique [1,2,4,6]),
   .ordinary (.minimumDegree 0 [3,4,6]),
   .ordinary (.minimumDegree 1 [3,4,5]),
   .ordinary (.minimumDegree 1 [3,5,6]),
   .ordinary (.minimumDegree 5 [0,4,6]),
   .ordinary (.minimumDegree 5 [1,4,6]),
   .ordinary (.minimumDegree 5 [2,4,6]),
   .ordinary (.minimumDegree 6 [0,1,2]),
   .ordinary (.minimumDegree 6 [0,3,5]),
   .ordinary (.minimumDegree 6 [0,4,5]),
   .ordinary (.minimumDegree 6 [1,3,5]),
   .ordinary (.minimumDegree 6 [1,4,5]),
   .ordinary (.minimumDegree 6 [2,4,5]),
   .sorted 4 5 4 1,
   .sorted 4 5 4 2,
   .sorted 4 5 4 3,
   .sorted 4 5 5 1,
   .sorted 4 5 5 2,
   .sorted 4 5 5 3,
   .sorted 4 5 6 1,
   .sorted 4 5 6 2,
   .sorted 4 5 6 4,
   .sorted 5 6 4 1,
   .sorted 5 6 4 3]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private theorem color7Input0OK : color7Input0.all (fun p => decide (colorInputShape 7 p)) = true := by
  decide +kernel

private def color7Input1 : List ColorInput :=
  [.sorted 5 6 5 1,
   .sorted 5 6 5 2,
   .sorted 5 6 5 4,
   .sorted 5 6 6 1,
   .sorted 5 6 6 5,
   .coloring 0x1e64,
   .coloring 0x3689,
   .coloring 0x1e49,
   .coloring 0x1e61]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private theorem color7Input1OK : color7Input1.all (fun p => decide (colorInputShape 7 p)) = true := by
  decide +kernel

private def color7Inputs : List (List ColorInput) := [color7Input0,color7Input1]
private theorem color7InputOK : color7Inputs.all (fun ps => ps.all (fun p => decide (colorInputShape 7 p))) = true := by
  simp [color7Inputs, color7Input0OK, color7Input1OK]

private def color7DB0 : BlockDB :=
  fun j => ((color7Inputs[j]?).getD []).map (colorInputClause 7)

private def color7Steps1 : List Step :=
  packedSteps 128 [(0x5345,0x1cd4d0c80c0408),(0x5345,0x2),(0x5343,0x10bcb8b40c0408),(0x5343,0x2),
   (0xd0b3325,0x1490242808040c),(0xd0b33,0x14fa201802284408040c),(0xd0b26,0x20941828440204080c),(0xd0b,0x20381424020644280c0408),
   (0xd0b,0x2),(0x440c28363408,0x303ca01004080c),(0x440d2807,0x9c58a8100604080c),(0x530d28,0x18305420063c0270101e0a08040c),
   (0x1a0c272617,0xe0ec),(0x462a1c271a26,0x2a4121c0c0804),(0x532a1c,0x40242c02500ac41c320c0804),(0x2a1b0e382725,0x98342c04),
   (0x532a27,0x800e5c02506c3a74cc0604),(0x2a1b0e281a,0x891008040c),(0x462a0e2819180c26,0x845c04),(0x532a,0x54263c5802706848060a7412463e04),
   (0x532819,0x8868787c02),(0x5328,0x8c1002787c0608040c),(0xc271a26,0x8018260c0408),(0x53,0x2506c4c060e),
   (0x1a27260b17,0xdce8),(0x27261a0b,0xf418020c0408),(0x27261a,0x20e),(0x27261a,0x2),
   (0x272618,0xf018640208040c),(0x260c271917,0xe4d8),(0x2726,0x206640a),(0x2726,0x2),
   (0x270e,0x8b1442341c2c4c0208040c),(0x2725,0x100d00911424024c2c04080c),(0x27,0x20a),(0x250d,0x38305420145810246e08040c02),
   (0x2a25,0x38309014b0484a34601c0208040c0632),(0x2a0e,0xf818484e601c020a08040c36),(0x2a18,0x841806107a020e08040c),(0xc0d2a19,0x23d005082b0080851204080c),
   (0x2a,0x210820a08040c16),(0x190c1c,0x220083021a),(0x190c,0x81c002061e),(0x190c,0x2),
   (0x190b0e,0x7ffc0e26),(0x19,0x29606),(0xc,0x102e0c040802),(0xd,0x9e02),
   (0x1b,0x871e0a023606),(0x0,0x8c22020e3a060a)]
private def color7DB1 : BlockDB :=
  dbPush color7DB0 2 (color7Steps1.map Prod.fst)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
private theorem color7Check1 : (runRup color7DB0 2 #[] color7Steps1).isSome = true := by
  decide +kernel

private theorem color7Impossible {g : Short} (hf : GraphFacts g 7 4 4 10)
    (hl : ColorLabels g 7) : False := by
  have h0 := color_DB_sound (by decide +kernel : 3 ≤ 7) hf hl color7Inputs color7InputOK
  have h1 := runRup_bucket_sound (satVal 7 g) color7Steps1 color7DB0 2 h0 color7Check1
  have hm : ([] : Clause) ∈ color7DB1 2 := by decide +kernel
  have h := h1 _ [] hm
  simpa [clauseTrue] using h

private def color8Input0 : List ColorInput :=
  [.ordinary (.fixed 0 1 false),
   .ordinary (.fixed 0 2 false),
   .ordinary (.fixed 1 2 false),
   .ordinary (.noClique [0,1,2,7]),
   .ordinary (.noClique [0,1,2,3]),
   .ordinary (.noClique [0,1,2,6]),
   .ordinary (.minimumDegree 2 [3,4,5,6]),
   .coloring 0x538e,
   .coloring 0x7878,
   .ordinary (.noClique [0,1,2,4]),
   .coloring 0xf498,
   .coloring 0x3798,
   .ordinary (.noClique [3,5,6,7]),
   .ordinary (.minimumDegree 2 [3,5,6,7]),
   .ordinary (.minimumDegree 5 [1,2,4,7]),
   .coloring 0x7e09,
   .coloring 0x2de1,
   .coloring 0xb1c9,
   .ordinary (.noClique [0,1,5,6]),
   .ordinary (.noClique [0,3,5,6]),
   .ordinary (.noClique [0,4,5,6]),
   .coloring 0xb452,
   .ordinary (.noClique [0,2,4,7]),
   .ordinary (.noClique [1,2,4,7]),
   .ordinary (.noClique [3,4,5,6]),
   .ordinary (.minimumDegree 7 [1,2,5,6]),
   .ordinary (.noClique [0,1,3,6]),
   .ordinary (.noClique [0,3,5,7]),
   .ordinary (.noClique [4,5,6,7]),
   .ordinary (.minimumDegree 7 [0,2,5,6]),
   .coloring 0x8f49,
   .coloring 0xe349,
   .coloring 0xc6d8,
   .ordinary (.noClique [0,1,3,5]),
   .ordinary (.noClique [0,2,3,7]),
   .ordinary (.noClique [1,2,3,7]),
   .ordinary (.minimumDegree 1 [3,4,5,7]),
   .ordinary (.minimumDegree 2 [4,5,6,7]),
   .ordinary (.minimumDegree 5 [1,2,3,7]),
   .coloring 0x3961,
   .coloring 0xe921,
   .ordinary (.noClique [0,1,2,5]),
   .ordinary (.minimumDegree 5 [0,1,2,7]),
   .coloring 0x19e4,
   .ordinary (.noClique [0,1,3,7]),
   .ordinary (.noClique [0,1,4,5]),
   .ordinary (.noClique [0,2,3,4]),
   .ordinary (.noClique [0,3,4,5]),
   .ordinary (.noClique [0,3,4,6]),
   .ordinary (.noClique [1,2,3,4]),
   .ordinary (.minimumDegree 5 [1,2,6,7]),
   .sorted 3 4 5 1,
   .crossOrder 0 1 5 4,
   .coloring 0x87c9,
   .coloring 0xed24,
   .coloring 0x1da3,
   .coloring 0xb161,
   .coloring 0xed09,
   .coloring 0x85d2,
   .coloring 0xf1a1,
   .coloring 0xe924,
   .coloring 0x35a4,
   .coloring 0x27a4,
   .ordinary (.noClique [0,1,4,6])]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private theorem color8Input0OK : color8Input0.all (fun p => decide (colorInputShape 8 p)) = true := by
  decide +kernel

private def color8Input1 : List ColorInput :=
  [.ordinary (.noClique [0,1,6,7]),
   .ordinary (.noClique [1,3,4,7]),
   .ordinary (.noClique [3,4,5,7]),
   .ordinary (.minimumDegree 5 [1,2,3,4]),
   .ordinary (.minimumDegree 6 [0,2,5,7]),
   .ordinary (.minimumDegree 6 [1,2,5,7]),
   .ordinary (.minimumDegree 6 [2,3,4,7]),
   .ordinary (.minimumDegree 7 [0,1,5,6]),
   .sorted 5 6 5 3,
   .coloring 0xcd89,
   .coloring 0x2172,
   .coloring 0xf258,
   .coloring 0xd698,
   .ordinary (.noClique [0,4,5,7]),
   .ordinary (.noClique [3,4,6,7]),
   .ordinary (.minimumDegree 5 [2,3,6,7]),
   .ordinary (.minimumDegree 5 [2,4,6,7]),
   .ordinary (.minimumDegree 6 [0,1,2,7]),
   .ordinary (.minimumDegree 6 [0,2,3,7]),
   .ordinary (.minimumDegree 6 [0,2,4,7]),
   .ordinary (.minimumDegree 7 [0,1,2,6]),
   .ordinary (.minimumDegree 7 [0,3,5,6]),
   .sorted 6 7 3 2,
   .sorted 6 7 5 3,
   .crossOrder 0 1 3 1,
   .crossOrder 0 2 5 1,
   .coloring 0xb492,
   .coloring 0x2271,
   .coloring 0x3698,
   .coloring 0xe189,
   .coloring 0x79a1,
   .coloring 0x79a4,
   .ordinary (.noClique [0,2,4,6]),
   .ordinary (.noClique [0,5,6,7]),
   .ordinary (.noClique [1,3,6,7]),
   .ordinary (.noClique [1,4,5,7]),
   .ordinary (.minimumDegree 4 [1,3,6,7]),
   .ordinary (.minimumDegree 5 [0,1,2,3]),
   .ordinary (.minimumDegree 7 [1,3,4,6]),
   .ordinary (.minimumDegree 7 [1,3,5,6]),
   .sorted 3 4 5 3,
   .sorted 3 4 6 2,
   .sorted 3 4 6 5,
   .sorted 5 6 5 2,
   .sorted 6 7 2 1,
   .sorted 6 7 3 1,
   .sorted 6 7 6 3,
   .sorted 6 7 6 5,
   .crossOrder 0 1 1 0,
   .crossOrder 1 2 5 2,
   .crossOrder 1 2 7 0,
   .coloring 0x24b1,
   .coloring 0x9e12,
   .coloring 0xb1e1,
   .coloring 0x6132,
   .coloring 0x86d8,
   .coloring 0xda18,
   .coloring 0xe606,
   .ordinary (.noClique [0,1,5,7]),
   .ordinary (.noClique [0,2,3,6]),
   .ordinary (.noClique [1,2,6,7]),
   .ordinary (.noClique [1,3,4,5]),
   .ordinary (.noClique [1,3,5,6]),
   .ordinary (.noClique [1,4,6,7])]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private theorem color8Input1OK : color8Input1.all (fun p => decide (colorInputShape 8 p)) = true := by
  decide +kernel

private def color8Input2 : List ColorInput :=
  [.ordinary (.noClique [2,3,6,7]),
   .ordinary (.minimumDegree 0 [3,4,6,7]),
   .ordinary (.minimumDegree 1 [3,4,5,6]),
   .ordinary (.minimumDegree 1 [3,4,6,7]),
   .ordinary (.minimumDegree 1 [4,5,6,7]),
   .ordinary (.minimumDegree 3 [1,2,6,7]),
   .ordinary (.minimumDegree 5 [0,1,6,7]),
   .ordinary (.minimumDegree 6 [0,1,5,7]),
   .ordinary (.minimumDegree 6 [1,2,3,7]),
   .ordinary (.minimumDegree 6 [2,3,5,7]),
   .ordinary (.minimumDegree 7 [2,3,5,6]),
   .sorted 3 4 4 1,
   .sorted 3 4 5 4,
   .sorted 5 6 1 0,
   .sorted 5 6 4 3,
   .sorted 5 6 5 0,
   .sorted 5 6 6 2,
   .sorted 6 7 4 3,
   .sorted 6 7 6 0,
   .sorted 6 7 6 1,
   .crossOrder 0 1 5 1,
   .crossOrder 0 1 5 2,
   .crossOrder 1 2 3 0,
   .crossOrder 1 2 3 1,
   .crossOrder 1 2 7 1,
   .coloring 0xc6c9,
   .coloring 0xc789,
   .coloring 0x1e12,
   .coloring 0xe1a1,
   .coloring 0xb252,
   .coloring 0x3646,
   .coloring 0xe961,
   .coloring 0x978,
   .coloring 0x3e52,
   .coloring 0xb964,
   .coloring 0x2874,
   .ordinary (.noClique [0,1,3,4]),
   .ordinary (.noClique [0,2,5,6]),
   .ordinary (.noClique [0,3,4,7]),
   .ordinary (.noClique [0,3,6,7]),
   .ordinary (.noClique [1,3,4,6]),
   .ordinary (.noClique [1,3,5,7]),
   .ordinary (.noClique [1,4,5,6]),
   .ordinary (.noClique [2,4,6,7]),
   .ordinary (.minimumDegree 1 [3,5,6,7]),
   .ordinary (.minimumDegree 3 [1,2,4,5]),
   .ordinary (.minimumDegree 3 [1,4,6,7]),
   .ordinary (.minimumDegree 3 [2,4,6,7]),
   .ordinary (.minimumDegree 4 [0,1,2,5]),
   .ordinary (.minimumDegree 4 [0,2,3,5]),
   .ordinary (.minimumDegree 4 [0,2,3,6]),
   .ordinary (.minimumDegree 4 [1,5,6,7]),
   .ordinary (.minimumDegree 4 [2,3,5,6]),
   .ordinary (.minimumDegree 5 [0,1,2,4]),
   .ordinary (.minimumDegree 5 [0,1,2,6]),
   .ordinary (.minimumDegree 5 [0,2,3,7]),
   .ordinary (.minimumDegree 5 [0,2,4,7]),
   .ordinary (.minimumDegree 5 [0,2,6,7]),
   .ordinary (.minimumDegree 5 [1,2,4,6]),
   .ordinary (.minimumDegree 6 [0,2,3,4]),
   .ordinary (.minimumDegree 6 [0,4,5,7]),
   .ordinary (.minimumDegree 6 [1,2,4,5]),
   .ordinary (.minimumDegree 6 [1,2,4,7]),
   .ordinary (.minimumDegree 6 [1,3,5,7])]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private theorem color8Input2OK : color8Input2.all (fun p => decide (colorInputShape 8 p)) = true := by
  decide +kernel

private def color8Input3 : List ColorInput :=
  [.ordinary (.minimumDegree 6 [1,4,5,7]),
   .ordinary (.minimumDegree 6 [2,4,5,7]),
   .ordinary (.minimumDegree 7 [0,1,3,6]),
   .ordinary (.minimumDegree 7 [0,1,4,6]),
   .ordinary (.minimumDegree 7 [0,4,5,6]),
   .ordinary (.minimumDegree 7 [1,4,5,6]),
   .ordinary (.minimumDegree 7 [2,4,5,6]),
   .sorted 3 4 1 0,
   .sorted 3 4 3 2,
   .sorted 3 4 4 2,
   .sorted 3 4 4 3,
   .sorted 3 4 5 0,
   .sorted 3 4 6 1,
   .sorted 3 4 6 3,
   .sorted 3 4 6 4,
   .sorted 5 6 2 0,
   .sorted 5 6 2 1,
   .sorted 5 6 3 0,
   .sorted 5 6 3 1,
   .sorted 5 6 3 2,
   .sorted 5 6 4 0,
   .sorted 5 6 4 1,
   .sorted 5 6 4 2,
   .sorted 5 6 5 1,
   .sorted 5 6 6 0,
   .sorted 5 6 6 1,
   .sorted 5 6 6 3,
   .sorted 5 6 6 5,
   .sorted 6 7 2 0,
   .sorted 6 7 3 0,
   .sorted 6 7 4 0,
   .sorted 6 7 4 1,
   .sorted 6 7 4 2,
   .sorted 6 7 5 0,
   .sorted 6 7 5 1,
   .sorted 6 7 5 2,
   .sorted 6 7 6 2,
   .sorted 6 7 6 4,
   .crossOrder 0 1 2 0,
   .crossOrder 0 1 3 0,
   .crossOrder 0 1 3 2,
   .crossOrder 0 1 3 4,
   .crossOrder 0 1 4 0,
   .crossOrder 0 1 5 0,
   .crossOrder 0 1 6 0,
   .crossOrder 0 1 6 1,
   .crossOrder 0 1 6 2,
   .crossOrder 0 1 7 0,
   .crossOrder 0 1 7 1,
   .crossOrder 0 1 7 2,
   .crossOrder 0 1 7 3,
   .crossOrder 1 2 1 0,
   .crossOrder 1 2 2 0,
   .crossOrder 1 2 3 2,
   .crossOrder 1 2 3 4,
   .crossOrder 1 2 4 0,
   .crossOrder 1 2 5 0,
   .crossOrder 1 2 5 4,
   .crossOrder 1 2 6 0,
   .crossOrder 1 2 6 1,
   .crossOrder 1 2 6 2,
   .crossOrder 1 2 6 4,
   .crossOrder 1 2 7 2,
   .crossOrder 1 2 7 3]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private theorem color8Input3OK : color8Input3.all (fun p => decide (colorInputShape 8 p)) = true := by
  decide +kernel

private def color8Input4 : List ColorInput :=
  [.crossOrder 1 2 7 4,
   .crossOrder 0 2 4 0,
   .crossOrder 0 2 5 0,
   .crossOrder 0 2 6 0,
   .crossOrder 0 2 6 1,
   .crossOrder 0 2 7 0,
   .crossOrder 0 2 7 1,
   .crossOrder 0 2 7 3,
   .coloring 0x789,
   .coloring 0x824d,
   .coloring 0xd892,
   .coloring 0xb921,
   .coloring 0xb618,
   .coloring 0x4938]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private theorem color8Input4OK : color8Input4.all (fun p => decide (colorInputShape 8 p)) = true := by
  decide +kernel

private def color8Inputs : List (List ColorInput) := [color8Input0,color8Input1,color8Input2,color8Input3,color8Input4]
private theorem color8InputOK : color8Inputs.all (fun ps => ps.all (fun p => decide (colorInputShape 8 p))) = true := by
  simp [color8Inputs, color8Input0OK, color8Input1OK, color8Input2OK, color8Input3OK, color8Input4OK]

private def color8DB0 : BlockDB :=
  fun j => ((color8Inputs[j]?).getD []).map (colorInputClause 8)

private def color8Steps1 : List Step :=
  packedSteps 320 [(0x6f5f4f,0x4018d062c1890c0804),(0x6f5f4f,0x2),(0x6f5d4d,0x6018306041790c0804),(0x6f5d4d,0x2),
   (0x1e0f200d1c,0x7641df),(0x5f5d30202e1e,0x1e7cc02181004080c),(0x5f5d30202e1b,0x12dcc02),(0x5f5d0f1d1c0c4c27,0xb8e84004),
   (0x1a28070a17,0xa01950c0804),(0x6f5f5d30202e,0x8b082400f70602841e904ac2817f043c380ab100c0804),(0x1e0f0e201c,0x75c1d5),(0x6f5f5d3020,0x2473010d02022c089061004080c),
   (0x5f5d301f2d1e1b,0xe3cc),(0x1e0e1c2d2c,0x2a01b50c0804),(0x2d0e1e1c2c,0x2),(0x6f5d2d1c3c4c07,0xfb04fcb007f202e02022408b04),
   (0x6f5f5d302d,0x17070b23220080a1027c173060e022c0893a023c0cf120804),(0x301f102e1e,0xdf1804080c),(0x2e1d1f301c,0x7d41f7),(0x5f6f5d30,0x3973008182808f1e),
   (0x6f5f5d30,0x2),(0x6f5d2f10202e1d,0x2bc10f),(0x5d2f106f202e,0xdd18020c0804),(0x6f5d2f10202e,0x2),
   (0x5f5d2d0e1e1b,0x2473010d),(0x6f5f5d,0x26702e0b05098e00a1027ca80e102022c089066878120c0804),(0x6f5f5d,0x2),(0x5e1e10200e1c,0x1300e104),
   (0x6f5e2d0e0c2b3c4c2a0a,0x14008d20542804080c),(0x6f5f2d1e2f0e0c,0x20f9019d142c0298383c9c0245b8115060a786804080c),(0x6f5f2d1e2f0e,0x11dac020a0e7868),(0x6f2f1b2b283909,0x14e42c04080c),
   (0x6f5f2d1e2f1b,0xb4051480a0099260e0f2700d702c459e1a011502940a70604080c),(0x1e0d10201c,0x73c1cd),(0x6f5f2d1e2f,0x2060e6878),(0x2d1e300d1c0b,0x1d310083c12104080c),
   (0x1e302d0d1c,0x1a7a8020c0804),(0x2d1e300d1c,0x2),(0x6f5f300d1b39,0x10025414104080c),(0x1e0d1b200f,0x76c1e1),
   (0x1e300d1b20,0x21004080c),(0x6f5f2d1e0d,0x190f2700e3020a0e029c0a53a1a),(0x5e0e1f2b3c4c0c3a4e,0x486454),(0x6f5f2d0e1b1f3c0c4d,0x5002340b742),
   (0x6f5f2d1e1b1f,0x23283c019500ab0f2700e3033c08f46260a08),(0x6f301b20402b09,0x902cf00c),(0x180a282907,0x66419b),(0x6f5f2d1e1b,0x2501c300235295018f27009104a40ab100a52321604080c),
   (0x1e300e1c20,0x961004080c),(0x6f5e2d1e301c0b2b3c1f10404d,0x20a22c8c03f78008d08),(0x6f5f2d1e,0x8c025c8015502033c08f0605bc1718e4c0a223e5e0804),(0x1d0e2d1c2b,0x6941a1),
   (0x1d0e2d1c2c,0x2a01b30c0804),(0xe2d1d1c,0x206),(0x2d1d0e1c,0x2),(0x1d0e1b2d2c,0x6bc1ab),
   (0x6f5f2d,0xa8928391514192b0f270081817d04440a31676),(0x6f5f1d0e1b2b20,0x2bde012f02),(0x6f5f1d0e1b2b,0x131680206),(0x6f5f1d1b2c1f,0xe5680a),
   (0x2e1d2c1b20,0x7b412d),(0x6f5f1d0e1b,0x2060a12),(0x5e2e1d0e1c2c,0x52c1b708),(0x6f5f1d0e202f,0xaf781a)]
private def color8DB1 : BlockDB :=
  dbPush color8DB0 5 (color8Steps1.map Prod.fst)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
private theorem color8Check1 : (runRup color8DB0 5 #[] color8Steps1).isSome = true := by
  decide +kernel

private def color8Steps2 : List Step :=
  packedSteps 384 [(0x5e2e1d0e2b0c0f4e0a,0x3b1500c108),(0x6f5f1d2b203009,0x240b3a00ab100c0408),(0x6f5f1d0e0c20,0x5a6e180083b030060202ac40282830e9e2612040c08),(0x6f5f1d1c1f,0xc2682a),
   (0x6f5f1d0e,0xb310061202161aa62e04080c),(0x2e0d0f300b,0x82c20d),(0x2e0d0f300c,0x824207),(0xd2e0f30,0x206),
   (0x2e0d2030,0x21004080c),(0x6f5f1d20,0x12378024212),(0x2e1d1f1b30,0x4c40e5),(0x6f5f1d,0x21e68064a),
   (0x6f5f1f,0x37da008f184e0204080c),(0x6f5f,0x1e00dd12021806520c0804),(0x6f5f,0x2),(0x201e2f0d2e,0x3741c9),
   (0x1e202f2e,0x21804080c),(0x6f200d101b0c2b2a0a,0x9b03b408770b48420280a04080c),(0x6f1e202f0d10,0x20c8b424ca2c029838035c0b1c2060c04),(0x1e200d0f,0x2b8289),
   (0x1e206f2f0d,0x206),(0x6f1e202f0d,0x2),(0x6f202f2d101b2b09,0x20c8b424da2c38980c04),(0x600e100a19395e0c4c,0x3255009b),
   (0x600e101b2b0a190817395e0c,0x57541c008702),(0x6f202f2d0e101b2b,0x84408099bc1420280a98382a08040c),(0x1e0e2d1b2c,0x24411d),(0x6f1e202f1b,0x8180ad2a16),
   (0x6f1e202f,0xe103d4080ad1a2e3604),(0x6f1e200a17,0x2f343f3100b92001fcc0286029526100208040c),(0x1e0f0e1b1808,0xfc6c141804080c),(0x6f1e200a,0x30870a080081848602952e100a04080c),
   (0x6f1e20,0x3289008586029532100e0c0804),(0x6f1e20,0x2),(0x6f1f2d0f1b2b09,0x85a07c14442cf04e061418704080c),(0x6f1e0e0f1b18,0xd21c2820120206221804080c),
   (0x6f1e0e0f1b,0x7f94300206260a1804080c),(0x6f1e0e0f0a,0xb9c46c2001fc29d0a14113184cd40e0204080c),(0x6f1e0e0f,0x29f7c6c442c02044d335029d06121804080c),(0x6f1e0e2b09,0xc8034fc00fba07c206c48442c16180c0408),
   (0x6f2d2b0a1807,0xe61c282004080c),(0x6f1e0e2b18,0x7003340bf025d7007f1c023451b009a80db181e0a0608040c),(0x6f1f2d10302b0a081927,0x1c00bf0335700971c6e08),(0x6f1f2d10302b0a170819,0x1700cdd08c0208),
   (0x1f2d10302b0a6f1708,0xd11c28020c0804),(0x6f1f2d10302b0a1708,0x2),(0x1f2d10302b6f0a17,0x702912820020c0804),(0x6f1e0e2b,0x858780db18362204080c),
   (0xe1e2d2c,0x29b56),(0x6f1e0e,0x2061804080c),(0x1e0d2c2d1c,0x121a804080c),(0x1e2c0d2d1b,0x35c1ad),
   (0xd1e2c2d,0x206),(0x2c1e1f2e1b,0x7cc1f1),(0x6f1e2c,0x12702a41ef02065212),(0x1e0d1f2e10,0x49c0df),
   (0x6f1e2e,0x72c0a9025a1a),(0x6f1e0a07,0x702912842200a0204080c),(0x2b2d3a0a081a,0x344701492804080c),(0x6f1e0f,0x64f858149402066205042cb02a5984808902940a7260a04080c),
   (0x6f1e0a,0xa118705028d8580d96a2a0e0204080c),(0x6f1e,0x151a0208c24f02c020b2c0d906029c0a5121a2e6e08),(0x6f1e,0x2),(0x1d2d1b2b1f,0x39320a05260e01ff04241590c0408)]
private def color8DB2 : BlockDB :=
  dbPush color8DB1 6 (color8Steps2.map Prod.fst)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
private theorem color8Check2 : (runRup color8DB1 6 #[] color8Steps2).isSome = true := by
  decide +kernel

private def color8Steps3 : List Step :=
  packedSteps 448 [(0x6f2d09,0x8320800afc524093c0b0082ef0bac0a30604080c),(0x6f2d07,0x1c280a4588802ef0bac0a30a0204080c),(0x2d2b0a081a,0xd1141c2804080c),(0x1d6f2d,0x161404009738140414081828382ef0bac111028c08b0c0804),
   (0x6f2d,0x216),(0x2e2f1d200e,0x71c0af),(0x201d2e2f0d,0x48c1c1),(0x2e1d2f20,0x206),
   (0x2e1d2b1b20,0x812f),(0x6f2b191b,0x81092a12),(0x101d2e1f2f,0x7141bf),(0x6f1c0c10,0x20a940f5f2321a04),
   (0x6f2b0a081927,0x7741070c0622c1610008097361e0a04),(0x6f2b0a0819,0x1002e45af0107d014023a2204080c),(0x6f2b0a1a20,0xb8ec02cc311101a163e262804080c),(0x1d2e1f30,0xc542a5),
   (0x6f1f,0x580a902462e),(0x6f2b1a08,0x6002f419188142202cc3111026324a2c0a020c0408),(0x6f2b1a,0xec60031e000831d102a26364e060c0408),(0x6f2b,0x5888142c16200202cca8403112e3a520a04080c),
   (0x2e0e302c0f,0x80c205),(0x6f,0x818311103612425a04080c),(0x2c20301b1d,0x7ac2f9),(0x202c301b,0x9a0b440f902060c),
   (0x2c20301b,0x2),(0x200f1c1e,0xa54327),(0xb200f1c1d,0x4ac1e3),(0x2c200f1c,0x206a804080c),
   (0x2c200f1d,0x1e5047c2ef520e02),(0x2c200f,0xad0c9c321021206),(0x2c200f,0x2),(0x2c201e,0xaa020432110020426080c),
   (0x1d0d2c1b2d,0x6a411f),(0x1d2c1b2d,0x82ef),(0x2c20,0x746a02eb026a0a100e0c0804),(0x2c20,0x2),
   (0x1d2d2c1c0b,0xbac1b1),(0x2c1e0e,0xd21804080c),(0x2c301e,0x2e830fc6020a),(0x2d2c1f301d,0x7e41fd),
   (0x2c30,0x2620612),(0x2c1d2d,0x12a81e0c0804),(0x2c1d2d,0x2),(0x2f2c1f1d2e,0x8041fb),
   (0x2c1d,0x206220e),(0x2c,0x125d6e21e021226),(0x1e2e0d1f2f,0x368125),(0x1e2e2f,0x83211804080c),
   (0x1e2e,0x2a30c3c0f9021808046a0c),(0x1e2e,0x2),(0x2d1f1b0b09,0x342448ac05b40cb7212),(0x2d0a1a,0xb742911cc2281604080c),
   (0x2d1f0d1b0b,0x216100ef020605ac0cbd8ac1a),(0x2d301050180a,0x2dd141c5c04080c1e),(0x2d1f1950400907,0x85a07cdc4422),(0x1e301f0d1019,0x1900f33c02542998c7002484406948403bc282cb162608),
   (0x1e301f0d1008,0x6403ccf00950a6631c0391120902cb121a022a08),(0x1f1b3c3e40074c3a50,0xb702740858e),(0x1e301f0d10,0xb76434084c0a81f01891211068282cb229232),(0x1e301f0d095f,0x3cc51900933c02542990b2d1099201030204080c36),
   (0x1e301f0d09,0x52901433402040c9121102cb2a0604080c3a9a),(0x2d1f0d1b0f0a08,0x95c034fcf8584014228494269e3e04080c),(0x1e301f0d,0xd50b7560d017774f47cdc02948403bca818382cb3242a2),(0x2d0e0a074d3b,0x3542dd5830030c215dcf42e46a6)]
private def color8DB3 : BlockDB :=
  dbPush color8DB2 7 (color8Steps3.map Prod.fst)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
private theorem color8Check3 : (runRup color8DB2 7 #[] color8Steps3).isSome = true := by
  decide +kernel

private def color8Steps4 : List Step :=
  packedSteps 512 [(0xa19072818,0x3542dd),(0x300a1907504d28,0x1701173002084e),(0x1e301f0a07,0x34fc02d5317380700829d0219f47cdc0e3a42b2520408),(0x1e1f0e08275e0f4d,0x33d4c30e00456),
   (0x1e1f0e0a08605e0f4e4c,0xcf75013554744aba),(0x1e1f0e0a0827605e0f,0xd44cf80206464e04),(0x1e301f0a27605e,0xc4039f8361700c3021e4a0e1c5208c262),(0x2d1f0e0a084f4e0b,0x3100e7d84e),
   (0x1e0e0a085d4e3e,0x99c46c525a6a04),(0x1e1f0e0a0827605d4f4e,0x5d7022015f042c09c019000bf565e6e04),(0x1e301f0a2760,0x3000c9e0059c080bf5c400e2e5a1e1c627208),(0xa085f0c3a5d,0xc0028409f76),
   (0x1e0e0a085f0c3a,0xc03c9c4c027a04),(0x1e301f0a274d,0x9901700c902e03a662a1c6e0a087e),(0x1e0e0a5f4e0c5e,0x3c544c8204),(0x1e1f0e0a085f4e39,0x220099027c2b102d86e760486),
   (0x1e301f0a27,0x14dd4039c133ac0ec4020a1646727a368a),(0x1e301f0a,0x130099d8bcd09414023a767e4a048e080c),(0x1e1f0e0939,0xa46c50a0d84482489204),(0x1e0e093c3e0c08,0xa46c50869604),
   (0x2d1f093a075d,0x34f2293d01430c9a),(0x1e1f0e090c,0xd00b724644c027c06448e480afe049e),(0x1e1f093a0b07,0x8504d4137024c0fd067c44488e92a2),(0x1e301f,0x137053db00b5248184920598a583ab04a6),
   (0x1e300908,0x464161f803fdd0c00e9a4024c33d9a0c9fe840083abaa04080c),(0x1e300917,0xf103fdd0c00e9a4024e7bf84018083abae04080c),(0x1e3009,0x4e6400c50224a20ecc4028303ab0408),(0x1e3018,0x317f00b56a0cf43270ecc403a7a98083abb604080c),
   (0xf0e1b0c0a194e27,0x54f840),(0xa19173a2808,0xbcd008),(0x1e30,0x1500f1f4020602e4c02aa8381290ecc327101ab2c204080c),(0x1e200f,0x2b4327b602),
   (0x2d0a1b17100d0c4c07,0x34086c0ed026fd37212c83abca),(0x1e0a1b174c,0x3b409b700516f008e2602a100b102041a52dafb3820103ab),(0x1e0a1b17,0x1c008703c4f0080b18402042a52eb0b48103ab),(0x28190a18,0x148a0c0804),
   (0x280a1918,0x2),(0x2d1e2f101f,0x36c0d9),(0x1e2d2f1f0f,0x6e41bb),(0x1e2f2d1f,0x206),
   (0x1e17,0x3404f690900eb085c582c3020488089b683abea04),(0x1e09,0xc52403ac2c302049818ab78083ab04),(0x1e,0x1ada0206382ee2f2),(0x2d1b193c5e3e5f,0x11b50acdcf602),
   (0x2d1b180a,0x1421013380347402fcf84058b010381ee20dffe8183ab04080c),(0x18605e3b4c0f19,0x20051d162c02bf81020303ab),(0x1b20180940605e4c1a07,0x60e4059408374800c0eac383db),(0x2d1b183e605e,0x6004ece0705008180c3046c087032cd037f240a0c0f6c10203ab12),
   (0x2d1b181a08,0x18013b381c14b40dfc9038303db040816),(0x2d09403e5d07,0x9d04fe0017b0eac3db1a),(0x2d1b183e5d,0x400614b4020dfc90581020303db1e),(0x2d1b183e,0xc8e4981e90149ce80e020dfc9068303db040822),
   (0x2d1b18,0x9004e40eb02241e0dfc303db26),(0x2d1b,0x7403a4c04013d021cd00bba4024c903e704140837f2a0c08040f6c3ab),(0x2d1b,0x2),(0xd2d1c,0x1a3067cc83db),
   (0x2d1c,0x82ed36),(0x2d,0x20a),(0x401709203b,0x2740bd056c10102ecc04038f0eac3db3e0204080c),(0x1c09206050391a,0x16360031c38f0c4206),
   (0x1c40170920,0x1000809d051cd01ba0c0101100e3c0bb0ead183db0a04080c),(0x2f1f0f,0x6f41c34a0e),(0x2f1f,0x8395124e),(0x1f,0x839f1652)]
private def color8DB4 : BlockDB :=
  dbPush color8DB3 8 (color8Steps4.map Prod.fst)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
private theorem color8Check4 : (runRup color8DB3 8 #[] color8Steps4).isSome = true := by
  decide +kernel

private def color8Steps5 : List Step :=
  packedSteps 576 [(0x2f,0x38f1a5602),(0x10,0x10060c080402),(0xd,0x311220a06),(0x2829170a19,0x117d0),
   (0x1c4017,0x240b8ec0304301301e0ed42811983db08062a12),(0x1c0c0a1a,0x3b0a2e03020103db6a0e),(0x1c0a1a,0x83b5121a6e),(0x1c270a,0x30140b0020ed4583db1272361e),
   (0x1c40,0x32020d600bd054fa00a40387831d83db1a22),(0x1c40,0x2),(0x1c601a50,0xec60031c98a8303db7e22),(0x1c09274f,0x14010b051e200bd800ed4188898103db822e),
   (0x1c0927,0x63e2015702d562c0180ba03b50a042e4a0eaca83db8632),(0x1709281908,0x464197),(0x3f092819,0x21402d4102030c83db),(0x9281a17,0x60064e000f702ec30f8ea483db083256),
   (0x28091a,0x60034e00500820103db963e420c),(0x3f0928,0x20a),(0x1c09,0x21622),(0x280a19,0x304fac2e83db46a2664208),
   (0xc1c0a,0x2323a),(0x1c,0x8283b54e56aa),(0x0,0xe45cab83db025a)]
private def color8DB5 : BlockDB :=
  dbPush color8DB4 9 (color8Steps5.map Prod.fst)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
private theorem color8Check5 : (runRup color8DB4 9 #[] color8Steps5).isSome = true := by
  decide +kernel

private theorem color8Impossible {g : Short} (hf : GraphFacts g 8 4 4 10)
    (hl : ColorLabels g 8) : False := by
  have h0 := color_DB_sound (by decide +kernel : 3 ≤ 8) hf hl color8Inputs color8InputOK
  have h1 := runRup_bucket_sound (satVal 8 g) color8Steps1 color8DB0 5 h0 color8Check1
  have h2 := runRup_bucket_sound (satVal 8 g) color8Steps2 color8DB1 6 h1 color8Check2
  have h3 := runRup_bucket_sound (satVal 8 g) color8Steps3 color8DB2 7 h2 color8Check3
  have h4 := runRup_bucket_sound (satVal 8 g) color8Steps4 color8DB3 8 h3 color8Check4
  have h5 := runRup_bucket_sound (satVal 8 g) color8Steps5 color8DB4 9 h4 color8Check5
  have hm : ([] : Clause) ∈ color8DB5 9 := by decide +kernel
  have h := h5 _ [] hm
  simpa [clauseTrue] using h

private def color9Input0 : List ColorInput :=
  [.ordinary (.fixed 0 2 false),
   .ordinary (.fixed 0 1 false),
   .ordinary (.fixed 1 2 false),
   .ordinary (.fixed 6 8 true),
   .ordinary (.fixed 7 8 true),
   .ordinary (.fixed 6 7 true),
   .ordinary (.noClique [0,1,2,8]),
   .ordinary (.noClique [0,1,2,5]),
   .ordinary (.noClique [0,1,2,7]),
   .ordinary (.minimumDegree 8 [0,3,5,6,7]),
   .ordinary (.noClique [1,2,3,8]),
   .ordinary (.minimumDegree 2 [3,4,5,6,7]),
   .ordinary (.minimumDegree 7 [0,2,5,6,8]),
   .ordinary (.minimumDegree 8 [0,1,5,6,7]),
   .ordinary (.minimumDegree 8 [1,2,5,6,7]),
   .crossOrder 0 2 5 1,
   .ordinary (.noClique [0,1,5,6]),
   .ordinary (.minimumDegree 2 [3,4,6,7,8]),
   .ordinary (.minimumDegree 7 [1,2,5,6,8]),
   .crossOrder 1 2 3 1,
   .ordinary (.noClique [0,1,3,8]),
   .ordinary (.noClique [1,2,4,5]),
   .ordinary (.noClique [0,1,2,6]),
   .ordinary (.minimumDegree 8 [0,2,5,6,7]),
   .ordinary (.noClique [0,2,4,8]),
   .ordinary (.minimumDegree 6 [1,2,5,7,8]),
   .ordinary (.minimumDegree 7 [0,1,2,6,8]),
   .ordinary (.noClique [0,1,3,7]),
   .ordinary (.noClique [0,1,4,7]),
   .ordinary (.noClique [0,2,4,5]),
   .ordinary (.noClique [0,2,5,7]),
   .ordinary (.noClique [0,2,5,8]),
   .ordinary (.noClique [1,2,5,8]),
   .ordinary (.noClique [1,3,4,8]),
   .ordinary (.noClique [1,2,4,8]),
   .ordinary (.noClique [2,3,4,8]),
   .ordinary (.minimumDegree 8 [1,3,5,6,7]),
   .ordinary (.minimumDegree 8 [2,3,5,6,7]),
   .sorted 6 7 3 2,
   .ordinary (.noClique [0,1,4,8]),
   .ordinary (.noClique [0,2,3,8]),
   .ordinary (.noClique [1,3,4,7]),
   .ordinary (.minimumDegree 7 [2,3,5,6,8]),
   .sorted 3 4 3 2,
   .ordinary (.noClique [0,1,2,3]),
   .ordinary (.noClique [0,1,2,4]),
   .ordinary (.noClique [0,1,4,6]),
   .ordinary (.noClique [0,2,3,7]),
   .ordinary (.noClique [0,4,5,6]),
   .ordinary (.noClique [1,2,3,5]),
   .sorted 3 4 5 1,
   .sorted 4 5 6 2,
   .ordinary (.noClique [0,2,3,5]),
   .ordinary (.noClique [0,3,4,5]),
   .ordinary (.noClique [0,3,4,6]),
   .ordinary (.noClique [0,3,4,7]),
   .ordinary (.noClique [1,3,5,6]),
   .ordinary (.noClique [1,3,5,7]),
   .ordinary (.minimumDegree 6 [0,1,2,7,8]),
   .ordinary (.minimumDegree 6 [1,2,4,7,8]),
   .ordinary (.minimumDegree 6 [2,3,5,7,8]),
   .ordinary (.minimumDegree 7 [2,3,4,6,8]),
   .ordinary (.minimumDegree 8 [0,1,2,6,7]),
   .sorted 3 4 5 4]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private theorem color9Input0OK : color9Input0.all (fun p => decide (colorInputShape 9 p)) = true := by
  decide +kernel

private def color9Input1 : List ColorInput :=
  [.crossOrder 0 2 7 3,
   .coloring 0x2c946,
   .coloring 0xe664,
   .ordinary (.noClique [0,1,3,6]),
   .ordinary (.noClique [0,2,4,7]),
   .ordinary (.noClique [0,3,5,6]),
   .ordinary (.noClique [1,3,4,5]),
   .ordinary (.noClique [1,4,5,7]),
   .ordinary (.noClique [2,3,4,5]),
   .ordinary (.noClique [2,4,5,8]),
   .ordinary (.minimumDegree 6 [0,2,5,7,8]),
   .ordinary (.minimumDegree 6 [1,2,3,7,8]),
   .ordinary (.minimumDegree 6 [2,3,4,7,8]),
   .ordinary (.minimumDegree 7 [1,3,5,6,8]),
   .ordinary (.minimumDegree 8 [0,3,4,6,7]),
   .sorted 3 4 5 0,
   .sorted 3 4 6 4,
   .crossOrder 0 1 4 0,
   .crossOrder 1 2 5 2,
   .coloring 0xbd58,
   .coloring 0x2c586,
   .coloring 0xb661,
   .ordinary (.noClique [0,1,3,4]),
   .ordinary (.noClique [0,3,4,8]),
   .ordinary (.noClique [2,3,5,8]),
   .ordinary (.minimumDegree 2 [3,4,5,6,8]),
   .ordinary (.minimumDegree 2 [4,5,6,7,8]),
   .ordinary (.minimumDegree 5 [0,3,6,7,8]),
   .ordinary (.minimumDegree 7 [0,2,3,6,8]),
   .sorted 3 4 3 0,
   .sorted 6 7 5 3,
   .crossOrder 0 1 6 1,
   .crossOrder 0 2 3 2,
   .coloring 0x6be4,
   .coloring 0x2c589,
   .coloring 0xd2a4,
   .ordinary (.noClique [0,1,5,7]),
   .ordinary (.noClique [0,1,5,8]),
   .ordinary (.noClique [0,4,5,7]),
   .ordinary (.noClique [1,3,4,6]),
   .ordinary (.noClique [1,3,5,8]),
   .ordinary (.minimumDegree 0 [3,4,5,6,8]),
   .ordinary (.minimumDegree 1 [3,4,5,6,7]),
   .ordinary (.minimumDegree 2 [3,4,5,7,8]),
   .ordinary (.minimumDegree 5 [0,3,4,7,8]),
   .ordinary (.minimumDegree 5 [1,2,6,7,8]),
   .ordinary (.minimumDegree 5 [1,3,4,7,8]),
   .ordinary (.minimumDegree 5 [1,3,6,7,8]),
   .ordinary (.minimumDegree 7 [0,2,4,6,8]),
   .ordinary (.minimumDegree 7 [1,2,4,6,8]),
   .sorted 3 4 3 1,
   .sorted 3 4 5 2,
   .sorted 3 4 5 3,
   .sorted 4 5 2 1,
   .sorted 4 5 3 1,
   .sorted 4 5 3 2,
   .sorted 4 5 4 0,
   .sorted 4 5 4 1,
   .sorted 4 5 5 3,
   .sorted 6 7 6 3,
   .sorted 7 8 5 3,
   .sorted 7 8 6 3,
   .crossOrder 0 1 1 0,
   .crossOrder 0 1 3 1]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private theorem color9Input1OK : color9Input1.all (fun p => decide (colorInputShape 9 p)) = true := by
  decide +kernel

private def color9Input2 : List ColorInput :=
  [.crossOrder 0 1 3 4,
   .crossOrder 0 2 6 1,
   .crossOrder 0 2 6 2,
   .coloring 0x38949,
   .ordinary (.noClique [0,1,4,5]),
   .ordinary (.noClique [0,2,3,4]),
   .ordinary (.noClique [0,3,5,7]),
   .ordinary (.noClique [0,3,5,8]),
   .ordinary (.noClique [1,2,3,4]),
   .ordinary (.noClique [1,2,5,6]),
   .ordinary (.noClique [1,4,5,6]),
   .ordinary (.noClique [1,4,5,8]),
   .ordinary (.noClique [2,3,4,7]),
   .ordinary (.noClique [3,4,5,6]),
   .ordinary (.minimumDegree 0 [3,4,5,7,8]),
   .ordinary (.minimumDegree 0 [3,4,6,7,8]),
   .ordinary (.minimumDegree 1 [4,5,6,7,8]),
   .ordinary (.minimumDegree 2 [3,5,6,7,8]),
   .ordinary (.minimumDegree 3 [0,2,4,6,7]),
   .ordinary (.minimumDegree 4 [0,5,6,7,8]),
   .ordinary (.minimumDegree 4 [1,5,6,7,8]),
   .ordinary (.minimumDegree 5 [0,1,6,7,8]),
   .ordinary (.minimumDegree 5 [0,2,6,7,8]),
   .ordinary (.minimumDegree 5 [0,3,4,6,8]),
   .ordinary (.minimumDegree 5 [0,4,6,7,8]),
   .ordinary (.minimumDegree 5 [1,4,6,7,8]),
   .ordinary (.minimumDegree 5 [2,3,6,7,8]),
   .ordinary (.minimumDegree 5 [2,4,6,7,8]),
   .ordinary (.minimumDegree 6 [0,1,5,7,8]),
   .ordinary (.minimumDegree 6 [0,4,5,7,8]),
   .ordinary (.minimumDegree 6 [1,4,5,7,8]),
   .ordinary (.minimumDegree 6 [2,4,5,7,8]),
   .ordinary (.minimumDegree 7 [0,1,5,6,8]),
   .ordinary (.minimumDegree 7 [0,4,5,6,8]),
   .ordinary (.minimumDegree 7 [1,2,3,6,8]),
   .ordinary (.minimumDegree 7 [1,4,5,6,8]),
   .ordinary (.minimumDegree 7 [2,4,5,6,8]),
   .ordinary (.minimumDegree 8 [0,4,5,6,7]),
   .ordinary (.minimumDegree 8 [1,4,5,6,7]),
   .ordinary (.minimumDegree 8 [2,4,5,6,7]),
   .sorted 3 4 1 0,
   .sorted 3 4 2 0,
   .sorted 3 4 4 0,
   .sorted 3 4 4 1,
   .sorted 3 4 4 2,
   .sorted 3 4 4 3,
   .sorted 3 4 6 0,
   .sorted 3 4 6 1,
   .sorted 3 4 6 2,
   .sorted 3 4 6 3,
   .sorted 3 4 6 5,
   .sorted 4 5 3 0,
   .sorted 4 5 4 2,
   .sorted 4 5 4 3,
   .sorted 4 5 5 0,
   .sorted 4 5 5 1,
   .sorted 4 5 5 2,
   .sorted 4 5 5 4,
   .sorted 4 5 6 0,
   .sorted 4 5 6 1,
   .sorted 4 5 6 3,
   .sorted 4 5 6 4,
   .sorted 4 5 6 5,
   .sorted 6 7 2 1]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private theorem color9Input2OK : color9Input2.all (fun p => decide (colorInputShape 9 p)) = true := by
  decide +kernel

private def color9Input3 : List ColorInput :=
  [.sorted 6 7 3 1,
   .sorted 6 7 4 1,
   .sorted 6 7 4 3,
   .sorted 6 7 5 1,
   .sorted 6 7 5 2,
   .sorted 6 7 6 1,
   .sorted 6 7 6 2,
   .sorted 7 8 2 1,
   .sorted 7 8 3 1,
   .sorted 7 8 3 2,
   .sorted 7 8 4 1,
   .sorted 7 8 4 2,
   .sorted 7 8 4 3,
   .sorted 7 8 5 1,
   .sorted 7 8 5 2,
   .sorted 7 8 5 4,
   .sorted 7 8 6 1,
   .sorted 7 8 6 2,
   .sorted 7 8 6 5,
   .crossOrder 0 1 3 0,
   .crossOrder 0 1 5 0,
   .crossOrder 0 1 5 1,
   .crossOrder 0 1 5 2,
   .crossOrder 0 1 5 4,
   .crossOrder 0 1 6 0,
   .crossOrder 0 1 7 0,
   .crossOrder 1 2 3 2,
   .crossOrder 1 2 6 0,
   .crossOrder 1 2 6 1,
   .crossOrder 1 2 6 2,
   .crossOrder 1 2 7 0,
   .crossOrder 1 2 7 1,
   .crossOrder 1 2 7 2,
   .crossOrder 1 2 7 3,
   .crossOrder 0 2 4 0,
   .crossOrder 0 2 5 0,
   .crossOrder 0 2 5 2,
   .crossOrder 0 2 6 0,
   .crossOrder 0 2 7 0,
   .crossOrder 0 2 7 1,
   .crossOrder 0 2 7 2,
   .crossOrder 0 2 7 6,
   .coloring 0x378a4,
   .coloring 0x335a1,
   .coloring 0x2ad1c,
   .coloring 0x3b449,
   .coloring 0x3e464,
   .coloring 0x79a4,
   .coloring 0x3f264,
   .coloring 0x3e921,
   .coloring 0x3e924,
   .coloring 0x2e561,
   .coloring 0x2e521,
   .coloring 0x3b5a1,
   .coloring 0x2f5a1,
   .coloring 0x2a4e1,
   .coloring 0x2a724,
   .coloring 0x20d49,
   .coloring 0xfa58,
   .coloring 0x1af21,
   .coloring 0x2f058,
   .coloring 0x3a364,
   .coloring 0x3ac64,
   .coloring 0x3f852]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private theorem color9Input3OK : color9Input3.all (fun p => decide (colorInputShape 9 p)) = true := by
  decide +kernel

private def color9Input4 : List ColorInput :=
  [.coloring 0x1f4a4,
   .coloring 0x2e564,
   .coloring 0x2f5a4,
   .coloring 0x3b5a4,
   .coloring 0x2f958,
   .coloring 0xf958,
   .coloring 0x3a161,
   .coloring 0x3f858,
   .coloring 0x3e5a4,
   .coloring 0x3e5a1,
   .coloring 0x3c5a1,
   .coloring 0xc661,
   .coloring 0xc6a1]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private theorem color9Input4OK : color9Input4.all (fun p => decide (colorInputShape 9 p)) = true := by
  decide +kernel

private def color9Inputs : List (List ColorInput) := [color9Input0,color9Input1,color9Input2,color9Input3,color9Input4]
private theorem color9InputOK : color9Inputs.all (fun ps => ps.all (fun p => decide (colorInputShape 9 p))) = true := by
  simp [color9Inputs, color9Input0OK, color9Input1OK, color9Input2OK, color9Input3OK, color9Input4OK]

private def color9DB0 : BlockDB :=
  fun j => ((color9Inputs[j]?).getD []).map (colorInputClause 9)

private def color9Steps1 : List Step :=
  packedSteps 320 [(0x412f2b2109,0x1d510),(0x532b210b09,0x1d710),(0x2d1d07,0x1d9141018),(0x412d210b07,0x1db10),
   (0x41311d1909,0x1dd14),(0x2d190b,0x1e1141018),(0x67312f1909,0x1e314),(0x67312f1b07,0x1e514),
   (0x53413f35310b0907,0x1e710),(0x533531190b09,0x1e910),(0x5345332b0b09,0x1eb10),(0x5347352b0b09,0x1ed18),
   (0x3533311b0b,0x1ef141018),(0x3533311d07,0x1f1141018),(0x3f3331230907,0x1f318),(0x532b1d1b11,0x1f518),
   (0x5333311911,0x1f718),(0x532b230b09,0x1f918),(0x593331190b,0x1fb18),(0x6b33311909,0x1fd18),
   (0x2b1b0b,0x1ff141018),(0x6b2b231d09,0x20118),(0x53413f35311d1b19,0x20310),(0x5347352b1d1b,0x20518),
   (0x5345332b1d1b,0x20710),(0x6b3f2d2b231d,0x20918),(0x3f2d2b1d11,0x20b18),(0x3f33311d0907,0x20d18),
   (0x2b1d09,0x20f141018),(0x5343312b1d1b,0x21114),(0x5343312b0b09,0x21314),(0x532b1f0b09,0x21514),
   (0x412d231f0b07,0x21710),(0x3f2d2b231f0b,0x21910),(0x6b59,0x7014f053414b14100c0408),(0x6b59,0x2),
   (0x6957,0x90149051c14314180c0408),(0x6957,0x2),(0x6755,0x17013f04f413b10180c0408),(0x6755,0x2),
   (0x3436110f32,0x72c1cd),(0x673611340f,0x40c095021810),(0x696b6753,0x8013704cc1310c0408),(0x6b696753,0x2),
   (0x67362448210b3f2d,0xb00a79a1c0c0804),(0x6b5867543624344631301e3f,0x3000a1020d89600890228240e1c20040c081014),(0x54301e42402e,0x19809158200c0804),(0x6b696736243431301e,0x1a808d2ca6020602dc809838a009b24161c0c0804181410),
   (0x583410461d4008,0x4ec0e004),(0x5854341046301d0c4240,0x14809178ba0204),(0x692131301d0c423f09,0x3501075604),(0x6b69673624343130,0xc062c2022408180df04ac38d87809b24261c04080c1814),
   (0x67312f400a,0x2cb72f0c809568f4081810),(0x6b696736243431,0xb60234087ba02030c135036c1bd1a009526242e1c081810040c),(0x3411361032,0x71c1c5),(0x6b6967362434,0x206361c08040c),
   (0x361133102232,0x2f5701c908040c),(0x6b69673624,0x28da0095024c34061c18101408040c),(0x58672333102246312f09,0xa8aeca70ce08),(0x5a58673623124833102246312f,0xa430ce6474020408),
   (0x6b583623102246300a08,0x208adaa4e0709464623808040c1014),(0x6b69673633300a,0x3237a880b720ea026474665e380e344cac0c0804181410),(0x91b1a072d,0x574153),(0x6b6967363331,0x20a6aa9002a8c270ae060e6e66389416344cac08040c181410)]
private def color9DB1 : BlockDB :=
  dbPush color9DB0 5 (color9Steps1.map Prod.fst)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
private theorem color9Check1 : (runRup color9DB0 5 #[] color9Steps1).isSome = true := by
  decide +kernel

private def color9Steps2 : List Step :=
  packedSteps 384 [(0x6b69673633,0x3dd700a5024c341a08040c1814),(0x3436233221,0x6f41b7),(0x3623123422,0x1a52408040c),(0x3431233621,0x6fc1b9),
   (0x36233421,0x20a),(0x23123634,0x20a),(0x696b6736,0x21638321410),(0x6b696736,0x2),
   (0x693512243421,0x3e41411814),(0x3512692434,0xfb24020c0408),(0x6935122434,0x2),(0x6b696731301a,0x1216323e80b720f6547e9802603c0e0c08041014),
   (0x6b69673130,0x35123e80df7820fea0e202a28206603c1204080c1014),(0x5a12242f0c1e2e0a,0xf5a008),(0x2e0c1e2f09,0x5e416b),(0x12242f0c5a1e2e,0x206),
   (0x6b696731,0x80b5036c12d0eb216603c221014),(0x1224482d2c091c08,0xe75408),(0x2c092d1c07,0x564161),(0x24482d2c12091c,0x206),
   (0x1224482d2c091c,0x2),(0x2c092d1b07,0x168155),(0x2d2c091b07,0x2),(0x24482d122c09,0x9f54020a08),
   (0x1224482d2c09,0x2),(0x1224482d2c1b08,0xcc540208),(0x1b2c2d0a07,0x57c157),(0x3310223220,0xf75c08040c),
   (0x6b6967,0x2f4139022e4c34463c6052141018),(0x6b6967,0x2),(0x221033321f,0x6140bd),(0x10223332,0x20e),
   (0x6b6924121f300a,0x8b037429bc4200a6683c828097f0ec02344c561c08040c181410),(0x3533311f30091e2b,0x58480afc299200c0804),(0x6b6924121f30,0x5803649b2008299200a6d502a706980a344c5e1c0c0804181410),(0x6b241233312f09,0x341380a10a6d502a7fe98048c0b51c08040c1014),
   (0x2e1b0a2f0c,0x5bc0f5),(0x6b241233312f,0x8299a00602d42c71c08040c),(0x6b6931300e1b0c0853,0x2bbd4022c0dd222004080c),(0x6b6924120a,0x364878020a6c80299a00b1e600fd12061e344c721c04080c181410),
   (0x2412334831092d,0x3e481c08040c),(0x6b692412,0x2bdc8e403656008299200a6d502a7061a0e264c34987a1c2e0c0804181410),(0x5a2436092b2e,0x6e200aa6302b908040c),(0x6b24113310224609,0x28c0c7034e2082c8c0082b92c700a9c2c760282e08040c1014),
   (0x5811331046310a1b2d2b,0x3802b50a1480c02a908040c),(0x5824113648331046310a1b2d,0xcc4a2c020c),(0x6b241133310a1b2e2c,0x1e0980830a8640b02c76028040c1014),(0x241133310a6b1b2e,0xa7de080a82a9020c0804),
   (0x6b692433,0x829d0490ab130d02cb60281a08181410),(0x343611310f,0x73c103),(0x3611340f,0x82d1),(0x581110460a2d2b1d,0xe00ad4285),
   (0x586811102131460e200a2d2b,0x287021f90099bc0aa428b4402081810),(0xa19072d2c,0x1a815b),(0x58682411364834460a,0x8b30018089405024fe0e0c0408),(0x92d072c,0x8692),
   (0x341046092d2c,0x2c004),(0x68341031460e20092d,0x3900990a1c115b00a0c2a90a2d102b90224181008040c),(0x6b6924,0x110083041c1192cc03e8c020e5040026c2ed241e262860420b1c2cb72080c04181410),(0x92e1e0c,0x20b20c0408),
   (0x6b6909,0x20aa42ab0287daa029d700a9c2cbac72344cda383c0608101418),(0x6b692b,0x285200be42a930ac76640b1dd02cb344cde383c0a0208040c101418),(0x6b69,0x8ea4027464064c34e2943c380e0b2c2c70408181410),(0x2d0a2c07,0x1632692)]
private def color9DB2 : BlockDB :=
  dbPush color9DB1 6 (color9Steps2.map Prod.fst)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
private theorem color9Check2 : (runRup color9DB1 6 #[] color9Steps2).isSome = true := by
  decide +kernel

private def color9Steps3 : List Step :=
  packedSteps 448 [(0x1236480a2d2c,0x2a404),(0x6a23330a2d071c1a2210,0x3a00abf80325d0285181408),(0x6b230a071c220f410b,0x1019c044c12f0b040ef023c38285640b1c0e1f2383c0c10141804),(0x6b230a071c1a22,0x1700c10294c0800ba00b90612f60a940a15902c73c3808040c181410),
   (0x3336232132,0x7041bb),(0x2110333120,0x60417f),(0x23363321,0x81c3066c1814),(0x6a2312362d2b1e0c,0x5c03040a5300324800830b08040c),
   (0x6b230a07,0x482a90a2c0828526060c2c7a51902c73c38041014),(0x23123322200f,0x2717010108040c),(0x6b230a,0x3e1c1d0082c30aa428b0a0acc0af0626640b1cba503830b383c1814080410),(0x6b232d0b2b,0x3a00abf8023ec02a30aa42ab32120c2ce0f00828b181410),
   (0x123648092d2c,0x52a404),(0x6b232d,0x58182ab023a383c940a1014),(0x23123632,0x1700c1ba02947830b08040c),(0x6b232b,0x163402a30aa5382ab12060c),
   (0x6b23,0x29d90a402060a160c2e50f0e02c7041014),(0x2436333221,0x5c06b41b56c1c08040c1814),(0x6b09362e33,0x41411f0bc4082a701fe30b0a072782c7060c08041014),(0x6b09363f2e,0x3cd79f00830bb60808b28a302c752281c0a040c081014),
   (0x6a09113f2d3410310e2019,0x27c0eb0ad428544030df028b2408040c),(0x6b09363f34,0xe40494287b00aa5b9100a70ae4b00941002ed248a5a281c1206080c041014),(0x6b09363f31,0xa342034c11db00aa40c720300ae4b02a7281c160a0208040c1014),(0x333611320f,0x4141d1),
   (0x1133363222,0x82f1),(0x6b09363f,0x21e0a0e1c2208040c),(0x24363332,0x6221c08040c),(0x6b093633,0x2ec2fd882c0a9c08882c7281c2a060c08041014),
   (0x6b09361a,0xbb0bf71a20b02c7281c2e0a0c08041014),(0x6a093410310e20192d,0x27c0eb0ae4285440a35f028b0804),(0x6b0936,0x90ce020650400bb492b82848a0702c77e3608040c1014),(0x2412353421,0x3e4199),
   (0x12243534,0xfb24020c0408),(0x24351234,0x2),(0x3332220e,0x6257033f08040c),(0x2412333222,0xff06340833f),
   (0x211033320d,0x60c18b),(0x10332132,0x1875c020c0408),(0x12243332,0x26c0a1418),(0x24123332,0x2),
   (0x6b09,0xe80a54283c80a462160299b20a6d53f82a70d2c086a6180982c7a65e0c081014),(0x33310c082242440f0e,0x1a008b9c1810),(0x2224120f0d,0x3fc1a7),(0x6b352253,0x81810d0ac42bbd40ab6c9500af980a6c8034b0a6438aa802c70a6a60041014080c),
   (0x243512481b082d,0x33348122e),(0x6b35,0xd59e6c067802540a6c8034b0a645a80ca61802c77212181404080c10),(0x6b331b1d53,0x2c0a7c2a1281c4e76020c08041014),(0x6b1b2d081a,0xe52c1a281c7a060c08041014),
   (0x33311b191d21,0xd5aa6c1814),(0x6b310c545622101f,0x3101ab68221c820e181008040c),(0x2224111020,0x28c1a9),(0x6b310c54562210,0x2061c8a1608040c),
   (0x6b331b080c1d,0x2700bf02040838085d80ad45b304835f1c668e1a2e08040c),(0x6b331b080c,0x8008c3305835f1c6a921e3208040c),(0x6b331b08,0xa2c086835f1c6e96223608040c),(0x1133240a6b311b,0x802a9300a17780835f0c0408),
   (0x6b331b,0x23e1c769e2a08040c),(0xa33312d0c07,0x80c0285e608040c),(0x6b330c1e,0x2c0a84c010920281c7ea632b846060c08041014),(0x6b1c082c,0xe92c281caa36b84a0c08041014),
   (0x6b330c22,0x9c02fc081220217602a1880b1ca02b5061c020a86ae3ab84e0e08040c1014),(0x6b330c,0xcd038db0082a1880ad41828382c7fa281c8ab23eb85212181408040c10),(0x33312021,0xe26c1814),(0x6b33,0x1b10204c8080c7882c0a2c1ae06a482c75a281cba460c08041014)]
private def color9DB3 : BlockDB :=
  dbPush color9DB2 7 (color9Steps3.map Prod.fst)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
private theorem color9Check3 : (runRup color9DB2 7 #[] color9Steps3).isSome = true := by
  decide +kernel

private def color9Steps4 : List Step :=
  packedSteps 512 [(0x6b0b2d,0xa1c087e40ad40990b3622f02a92c0a2c2c75e2840500bb4903651cbe4a020818100c0414),(0x6b0b,0x83902c0aa630082c7280bb43651cc24e060c08041014),(0x6b2e,0xd26302c7667c0df43651cc6520a020c0408),(0x6b1b2c,0x33037f2c6a281cca56020c08041014),
   (0x6b2b3f,0x1100c30ad501402ed247c0df43651cce5a120a0608040c),(0x6b1b,0x77f60285033429f440ba40819c901402ed247c0df43651cd25e160e0a08040c),(0x6b,0x1102cd03b6f00839f04941002ed240d94687189db5837d08040c),(0x1c2f31204067,0x33c28df40ba42cd1810),
   (0x2d1c2b0c2f1d,0x3b42b9),(0x2d1c2b0c2f3111,0x6029d114019f40240d94080b33008040c),(0x2d1c2b0c2f31,0x30b032c08c00b306080e),(0x11323634,0xd942ed),
   (0x32361134,0x2),(0x322336,0x34838d02fa),(0x322336,0x2),(0x23353422,0x1a124fc08040c1014),
   (0x2312343521,0x66c195),(0x2d2b2f3223,0x8180d7fc0a1014),(0x2411343521,0x674197),(0x11243435,0x1a324020c0408),
   (0x2d2b2f241135,0x80d7),(0x1c2b2d0c2f,0x9ba8080cb0e2a323a08),(0x2d1c2b0c2f,0x2),(0xc30322436,0x2e80f20442),
   (0x243534,0x12de),(0x32243522,0x74f68193c602),(0x300c3224,0xd26c02060a1418),(0xc303224,0x2),
   (0x323321,0xda6c1814),(0x2312353322,0x63c191),(0x322333,0x206fc421014),(0x3223,0x3a3e02fc461410),
   (0x300c32,0x212),(0xc3032,0x2),(0x342123,0x11bf03091410),(0x342123,0x2),
   (0x2d1c2b0c3421,0xda42cd026c2c9bc7c40500d9600b8082b9200a3618140804760c),(0xc30340f36,0x36580047a),(0x2d1c2b0c34,0x5a360224063e08040c),(0xc0a313336115456220f,0x1a312700811810),
   (0x1c0c0a3154560e,0x68c4bc181008),(0xd20112210,0x3681af),(0xc0a3133361154560d22,0x20aec1810),(0x1c2d2b0c,0xb202ec0a0217602a102b42b5804812260ae428520520c9204081018),
   (0x2d1c2b0c,0x2),(0x331131360d,0x3ae8081ec1810),(0x2d1c1a332210230a,0x700e0fe02c974081814),(0x2d1c2b33113120,0x2b2a008f02ac08d0a742a30ae6c00bca730828b0a06481814),
   (0x2d1c2b30361f68445609,0x46c2c10b0e102bf0ae6c028b0e0ca6),(0x2d1c1a3330360a2210,0x2857084f80a74080caa1814),(0x2d1c2b3330113122,0xb0ea00bf03840b9020a2c58481921a0097f00a181410),(0x2d1c2b33301131,0x2103670e340e30515b0082bc0097680e480cb2181410),
   (0x3332,0x3b56a5e52),(0x2d1c2b33301f,0xe802e4d02c10a14680ad120b0fc0097680a2c8838d1c48060218140810040c),(0x2d1c2b3330,0x2b008fa802ac08d0a742a30ae6c048393020e34702828b264806181408040c),(0x2d1c2b33,0x30020a),
   (0x343623,0xd949030b5608040c),(0x1c2b0b1a2f24112109,0x2740d1045c2810a0c2b91014ca),(0x1c2d0b2f0a,0x59c0ef),(0x2d1c2b312f,0x818903651c0a02cc28b3a0e08040c),
   (0x2d1c2b3024,0xad0ad42b90a1610723828b3e12080cd604),(0x3423,0xb6126a),(0x3423,0x2),(0x2d1c2b,0xece0a1c9a021e0c0408)]
private def color9DB4 : BlockDB :=
  dbPush color9DB3 8 (color9Steps4.map Prod.fst)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
private theorem color9Check4 : (runRup color9DB3 8 #[] color9Steps4).isSome = true := by
  decide +kernel

private def color9Steps5 : List Step :=
  packedSteps 576 [(0x2d1c2b,0x2),(0x2d2c1c0908,0x2d00e70c0408),(0x2d1c09,0x836f06),(0x82c2d1c0a,0x2d00e90c0408),
   (0x2d1c,0x837f060e),(0x2d1c,0x2),(0x2d0a2c,0x332d037f0208040c),(0x2d0a190833,0x3d37310085d8660ad429f802048304a0aa4180860401040d080c),
   (0x1b0a2b345668,0x29f44c40aa50143c8903651cbe2a08040c),(0x2d0a083456,0xdcf4029c0838289103d83651cc22e181008040c),(0x2d0a1908,0x21408b4402642cd025040240d97e87318c8282a9120e081810040c),(0x1b0c071e34,0x504440240a3c365fe1cca362008040c),
   (0x2d0a07,0x3f35e020a142a91a16),(0x1b0a2d2b08,0x280e5),(0x2d0a,0x2061e22),(0x1b092d1908,0x54409f),
   (0x2d19,0xc1b848802850cb40828b2a0608040c),(0x2d1b091a,0x2eed02fd0c0408),(0x2d,0x2060e32),(0x91a08,0x6cc08770540af42950a5f9baa102bf0a0c2a358d00aa43770ae6d0203040d0204),
   (0x91a1c2b,0x127a8033e2029103442bd0a54297eaee840afc2830a8d63403770ae40840d0c06),(0x91a1c33,0xa47221163403770a742b782060444083040d0a),(0x91a1c,0x9d1c8c2cf66202060e0c04081410),(0x91a1c,0x2),
   (0x1a09071b,0xddc2a90ae40a116),(0x91a,0x20616),(0x91a,0x2),(0x91b2b,0x3770aa42b922),
   (0x1e3034,0x8410c5e83040d),(0x91b1e,0x2400c50a74093840a642a5a20205a437701fc2818a840d0c),(0x91b0b33,0x700a90314091900a242990a942b7a601fc38280f10208040c2e),(0x91b0b,0x24c0a902740b10a244171c10c618080f101fc483818c840d101408040c),
   (0x1b2c071d30314234,0x24c0a902740b11c10c628d840d101408040c),(0x9191b2c,0xa902c6000910a6c2b7020a27f80f3060e01fce81040d),(0x91b,0x21a1e),(0x91c1d0c,0x5f417742),
   (0x1c091d0b,0x5d417b46),(0x1c091d,0x206),(0x9,0x29da49003142a38c0a842930a9718996340377020e2e044e0c),(0x1c,0xb8520c040802),
   (0xb303319,0x2a1024d902a50a67395840d040602),(0x2c1a,0x2d01655a060a0c0408),(0x1e0b,0x2063605c42a90e5e0a),(0x1e,0x803490208040c12620e),
   (0xc331a,0x1210ff443b540abc29b800a7c29e04430d244808201040d1666),(0x310844401f,0xdcecf01a1810),(0x221224200d,0x3f43d5),(0xc332b,0x4a783727008180af0ab410f0abc2b10aec29b10ec3e1800a85e04430d242878883840d7204),
   (0xc33,0x2ad042f500829b800a8439e04430d2488481099d840d),(0x30340c36,0x2c97c022444b7a2a04),(0xc,0x210c748183492e7e2a),(0x30,0x1732e32821e02),
   (0x0,0x16d323686220206)]
private def color9DB5 : BlockDB :=
  dbPush color9DB4 9 (color9Steps5.map Prod.fst)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
private theorem color9Check5 : (runRup color9DB4 9 #[] color9Steps5).isSome = true := by
  decide +kernel

private theorem color9Impossible {g : Short} (hf : GraphFacts g 9 4 4 10)
    (hl : ColorLabels g 9) : False := by
  have h0 := color_DB_sound (by decide +kernel : 3 ≤ 9) hf hl color9Inputs color9InputOK
  have h1 := runRup_bucket_sound (satVal 9 g) color9Steps1 color9DB0 5 h0 color9Check1
  have h2 := runRup_bucket_sound (satVal 9 g) color9Steps2 color9DB1 6 h1 color9Check2
  have h3 := runRup_bucket_sound (satVal 9 g) color9Steps3 color9DB2 7 h2 color9Check3
  have h4 := runRup_bucket_sound (satVal 9 g) color9Steps4 color9DB3 8 h3 color9Check4
  have h5 := runRup_bucket_sound (satVal 9 g) color9Steps5 color9DB4 9 h4 color9Check5
  have hm : ([] : Clause) ∈ color9DB5 9 := by decide +kernel
  have h := h5 _ [] hm
  simpa [clauseTrue] using h

private def color10Input0 : List ColorInput :=
  [.ordinary (.fixed 7 8 true),
   .ordinary (.fixed 7 9 true),
   .ordinary (.fixed 8 9 true),
   .ordinary (.noClique [3,4,5,6]),
   .ordinary (.noClique [2,5,6,9]),
   .ordinary (.noClique [3,4,5,7]),
   .ordinary (.minimumDegree 2 [3,4,5,7,8,9]),
   .ordinary (.noClique [3,4,5,8]),
   .ordinary (.noClique [0,3,4,7]),
   .crossOrder 0 2 5 1,
   .sorted 5 6 5 4,
   .ordinary (.noClique [0,3,4,9]),
   .ordinary (.noClique [3,4,5,9]),
   .ordinary (.noClique [3,4,6,7]),
   .ordinary (.noClique [0,3,4,8]),
   .ordinary (.noClique [1,3,4,7]),
   .ordinary (.noClique [3,4,6,9]),
   .ordinary (.noClique [1,3,4,8]),
   .ordinary (.noClique [3,5,6,7]),
   .sorted 5 6 6 5,
   .sorted 3 4 1 0,
   .ordinary (.noClique [0,3,4,6]),
   .ordinary (.noClique [1,4,6,7]),
   .sorted 4 5 3 2,
   .ordinary (.noClique [1,3,4,9]),
   .ordinary (.noClique [1,3,4,5]),
   .ordinary (.noClique [0,3,6,7]),
   .ordinary (.noClique [0,3,4,5]),
   .ordinary (.noClique [0,4,5,7]),
   .sorted 4 5 5 4,
   .ordinary (.noClique [0,3,6,8]),
   .ordinary (.noClique [2,4,5,6]),
   .ordinary (.noClique [1,4,5,9]),
   .sorted 3 4 5 4,
   .ordinary (.noClique [0,4,5,8]),
   .sorted 4 5 3 1,
   .sorted 4 5 2 1,
   .ordinary (.noClique [1,4,5,6]),
   .ordinary (.noClique [0,3,5,7]),
   .ordinary (.noClique [1,4,6,8]),
   .ordinary (.noClique [1,3,4,6]),
   .sorted 3 4 3 2,
   .ordinary (.noClique [3,4,6,8]),
   .ordinary (.fixed 0 1 false),
   .ordinary (.noClique [3,5,6,8]),
   .ordinary (.noClique [0,4,6,7]),
   .ordinary (.noClique [0,4,5,6]),
   .ordinary (.fixed 0 2 false),
   .ordinary (.noClique [0,4,5,9]),
   .ordinary (.noClique [2,3,4,9]),
   .ordinary (.noClique [0,4,6,8]),
   .crossOrder 0 2 7 3,
   .ordinary (.noClique [2,5,6,8]),
   .ordinary (.noClique [1,3,6,7]),
   .ordinary (.noClique [1,3,6,8]),
   .ordinary (.noClique [3,5,6,9]),
   .ordinary (.minimumDegree 2 [3,4,5,6,7,8]),
   .ordinary (.noClique [0,3,5,6]),
   .ordinary (.noClique [4,5,6,7]),
   .ordinary (.noClique [1,4,5,8]),
   .ordinary (.noClique [0,3,5,8]),
   .crossOrder 0 1 5 4,
   .sorted 5 6 3 1,
   .ordinary (.fixed 1 2 false)]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private theorem color10Input0OK : color10Input0.all (fun p => decide (colorInputShape 10 p)) = true := by
  decide +kernel

private def color10Input1 : List ColorInput :=
  [.ordinary (.noClique [1,4,5,7]),
   .ordinary (.noClique [1,5,6,7]),
   .ordinary (.noClique [2,3,4,6]),
   .ordinary (.noClique [1,5,6,9]),
   .ordinary (.noClique [1,5,6,8]),
   .ordinary (.noClique [4,5,6,9]),
   .coloring 0xe260d,
   .ordinary (.noClique [2,4,5,9]),
   .ordinary (.noClique [2,3,6,9]),
   .crossOrder 1 2 7 3,
   .ordinary (.noClique [0,5,6,8]),
   .ordinary (.noClique [1,4,6,9]),
   .coloring 0x6eb31,
   .ordinary (.noClique [2,3,4,5]),
   .ordinary (.noClique [2,4,6,9]),
   .coloring 0x27d98,
   .ordinary (.noClique [4,5,6,8]),
   .ordinary (.noClique [0,3,5,9]),
   .ordinary (.noClique [1,3,6,9]),
   .ordinary (.noClique [1,3,5,9]),
   .coloring 0x267d8,
   .coloring 0xd2613,
   .coloring 0xd260e,
   .coloring 0x8f652,
   .coloring 0x9c636,
   .coloring 0x787a4,
   .coloring 0xe3964,
   .coloring 0x9e432,
   .sorted 5 6 2 1,
   .sorted 7 8 1 0,
   .ordinary (.noClique [1,3,5,6]),
   .sorted 5 6 3 2,
   .ordinary (.noClique [2,4,5,8]),
   .coloring 0x6ed09,
   .coloring 0xcad61,
   .coloring 0x38e64,
   .coloring 0x784ad,
   .coloring 0x19fa4,
   .coloring 0x92dc6,
   .coloring 0x6d3a4,
   .ordinary (.noClique [1,3,5,7]),
   .ordinary (.noClique [2,3,5,9]),
   .crossOrder 0 1 1 0,
   .crossOrder 0 1 5 1,
   .coloring 0x6c7a4,
   .coloring 0xc5ad2,
   .coloring 0x2e9f4,
   .coloring 0x8e752,
   .coloring 0x9d832,
   .coloring 0x37998,
   .coloring 0xe7624,
   .coloring 0x8ef52,
   .coloring 0x91f86,
   .coloring 0x2db61,
   .coloring 0xe4e64,
   .coloring 0x8ed52,
   .ordinary (.minimumDegree 1 [3,5,6,7,8,9]),
   .ordinary (.noClique [0,5,6,7]),
   .coloring 0xcb261,
   .coloring 0x636e1,
   .coloring 0xb6352,
   .coloring 0x61ee1,
   .coloring 0x6d0b9,
   .coloring 0xe790b]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private theorem color10Input1OK : color10Input1.all (fun p => decide (colorInputShape 10 p)) = true := by
  decide +kernel

private def color10Input2 : List ColorInput :=
  [.coloring 0x8e5d2,
   .coloring 0xe360d,
   .coloring 0xb16e4,
   .coloring 0x7a721,
   .coloring 0x9ed32,
   .coloring 0xb64ce,
   .coloring 0xe74a4,
   .coloring 0xb2586,
   .coloring 0xc6652,
   .ordinary (.noClique [0,3,6,9]),
   .ordinary (.noClique [2,3,5,8]),
   .ordinary (.noClique [2,3,4,8]),
   .ordinary (.noClique [2,4,6,8]),
   .sorted 8 9 6 5,
   .ordinary (.minimumDegree 3 [1,2,6,7,8,9]),
   .sorted 5 6 6 4,
   .coloring 0x2d9f8,
   .coloring 0x93786,
   .coloring 0x6f3a4,
   .coloring 0xd92e4,
   .coloring 0x61fa1,
   .coloring 0x93e46,
   .coloring 0xe4a5c,
   .coloring 0x6c7a1,
   .coloring 0x9e436,
   .coloring 0xc5f92,
   .coloring 0x27da4,
   .coloring 0xe390d,
   .coloring 0xe64cb,
   .coloring 0xb17a1,
   .coloring 0x789ec,
   .coloring 0xc5a12,
   .coloring 0x4e5a1,
   .coloring 0x8e558,
   .sorted 4 5 1 0,
   .sorted 7 8 3 2,
   .ordinary (.noClique [2,3,6,8]),
   .ordinary (.minimumDegree 3 [0,1,2,7,8,9]),
   .coloring 0xc95b8,
   .coloring 0xd89e3,
   .coloring 0x2c6e4,
   .coloring 0x9e40e,
   .coloring 0x2f658,
   .coloring 0x3a9dc,
   .coloring 0x791ac,
   .coloring 0x6f4a4,
   .coloring 0xe160d,
   .coloring 0x8e5d8,
   .coloring 0x397b8,
   .coloring 0x7b624,
   .coloring 0xe2674,
   .coloring 0xe619c,
   .coloring 0x2c9d8,
   .coloring 0x36798,
   .coloring 0x9e4f2,
   .coloring 0x6de23,
   .coloring 0xe5a13,
   .coloring 0x6ce64,
   .coloring 0x909d8,
   .coloring 0xd3a86,
   .coloring 0x1e652,
   .crossOrder 0 1 3 4,
   .ordinary (.noClique [1,3,5,8]),
   .crossOrder 1 2 6 0]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private theorem color10Input2OK : color10Input2.all (fun p => decide (colorInputShape 10 p)) = true := by
  decide +kernel

private def color10Input3 : List ColorInput :=
  [.sorted 5 6 6 2,
   .crossOrder 0 1 7 0,
   .sorted 3 4 5 0,
   .sorted 4 5 5 1,
   .crossOrder 1 2 7 0,
   .sorted 3 4 3 1,
   .ordinary (.minimumDegree 6 [1,4,5,7,8,9]),
   .coloring 0x637a1,
   .coloring 0xc69d2,
   .coloring 0x713a1,
   .coloring 0x9da34,
   .coloring 0x60bc9,
   .coloring 0xe5cd8,
   .coloring 0x789e4,
   .coloring 0xdb60e,
   .coloring 0x269f1,
   .coloring 0xb16e1,
   .coloring 0x6fca4,
   .coloring 0x39fa4,
   .coloring 0x8e271,
   .coloring 0x72a74,
   .coloring 0xb64d2,
   .coloring 0x6c26d,
   .coloring 0xb61d2,
   .coloring 0x39e64,
   .coloring 0x6de09,
   .coloring 0xe16e4,
   .coloring 0xe16c9,
   .coloring 0xd8639,
   .coloring 0xe290d,
   .coloring 0x787a1,
   .coloring 0xc79a4,
   .coloring 0x399f8,
   .coloring 0x7b4a4,
   .coloring 0x93b46,
   .coloring 0xc4b52,
   .coloring 0xd849e,
   .coloring 0x7ab31,
   .coloring 0x7b3a1,
   .coloring 0xb2671,
   .coloring 0x606e1,
   .coloring 0x4ba61,
   .coloring 0xc9961,
   .coloring 0x4e961,
   .coloring 0xe2649,
   .coloring 0x92b46,
   .ordinary (.minimumDegree 9 [0,2,3,5,7,8]),
   .sorted 7 8 4 0,
   .sorted 3 4 4 3,
   .ordinary (.minimumDegree 9 [0,2,5,6,7,8]),
   .ordinary (.minimumDegree 7 [1,2,5,6,8,9]),
   .ordinary (.minimumDegree 9 [0,1,5,6,7,8]),
   .crossOrder 0 1 2 0,
   .ordinary (.noClique [0,2,4,6]),
   .ordinary (.noClique [0,1,6,7]),
   .sorted 7 8 5 2,
   .sorted 7 8 4 3,
   .crossOrder 0 1 3 0,
   .ordinary (.minimumDegree 7 [2,3,5,6,8,9]),
   .sorted 8 9 5 3,
   .ordinary (.noClique [0,2,5,8]),
   .ordinary (.minimumDegree 7 [0,2,3,6,8,9]),
   .sorted 3 4 4 1,
   .crossOrder 0 2 5 0]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private theorem color10Input3OK : color10Input3.all (fun p => decide (colorInputShape 10 p)) = true := by
  decide +kernel

private def color10Input4 : List ColorInput :=
  [.ordinary (.noClique [1,2,5,9]),
   .sorted 3 4 2 0,
   .ordinary (.noClique [0,1,4,9]),
   .ordinary (.minimumDegree 9 [0,1,4,5,7,8]),
   .ordinary (.noClique [0,1,2,4]),
   .ordinary (.noClique [1,2,3,4]),
   .sorted 7 8 3 0,
   .sorted 3 4 2 1,
   .crossOrder 0 2 6 0,
   .ordinary (.noClique [0,1,4,5]),
   .sorted 4 5 6 2,
   .sorted 3 4 6 0,
   .ordinary (.minimumDegree 8 [0,2,5,6,7,9]),
   .ordinary (.minimumDegree 1 [3,4,5,6,7,9]),
   .sorted 4 5 6 0,
   .ordinary (.noClique [0,1,5,8]),
   .ordinary (.noClique [0,1,3,7]),
   .sorted 3 4 5 2,
   .sorted 8 9 3 1,
   .ordinary (.minimumDegree 7 [0,1,2,3,8,9]),
   .ordinary (.noClique [0,1,3,9]),
   .ordinary (.minimumDegree 8 [1,3,5,6,7,9]),
   .ordinary (.noClique [0,1,2,5]),
   .sorted 8 9 4 1,
   .ordinary (.noClique [0,1,2,8]),
   .ordinary (.minimumDegree 7 [1,2,3,5,8,9]),
   .ordinary (.minimumDegree 9 [0,1,3,6,7,8]),
   .ordinary (.noClique [0,1,2,6]),
   .ordinary (.minimumDegree 9 [0,3,4,6,7,8]),
   .sorted 4 5 5 0,
   .sorted 5 6 6 1,
   .sorted 7 8 4 2,
   .sorted 3 4 6 3,
   .ordinary (.noClique [0,1,4,8]),
   .ordinary (.noClique [0,1,2,9]),
   .ordinary (.minimumDegree 8 [1,2,3,5,7,9]),
   .ordinary (.noClique [0,2,4,5]),
   .ordinary (.minimumDegree 7 [1,2,4,5,8,9]),
   .sorted 8 9 5 1,
   .sorted 5 6 4 1,
   .sorted 4 5 4 0,
   .sorted 8 9 6 3,
   .sorted 7 8 5 1,
   .sorted 3 4 4 0,
   .ordinary (.minimumDegree 7 [1,2,4,6,8,9]),
   .sorted 4 5 6 5,
   .sorted 7 8 6 0,
   .ordinary (.minimumDegree 7 [2,3,4,6,8,9]),
   .ordinary (.noClique [1,2,4,9]),
   .ordinary (.minimumDegree 9 [0,4,5,6,7,8]),
   .crossOrder 0 2 7 1,
   .sorted 5 6 5 3,
   .ordinary (.noClique [1,2,4,6]),
   .ordinary (.minimumDegree 8 [2,3,4,6,7,9]),
   .sorted 7 8 5 0,
   .sorted 7 8 4 1,
   .crossOrder 0 1 5 0,
   .sorted 4 5 5 3,
   .ordinary (.minimumDegree 8 [0,2,3,4,7,9]),
   .sorted 8 9 4 0,
   .sorted 8 9 6 1,
   .ordinary (.minimumDegree 9 [1,3,5,6,7,8]),
   .sorted 3 4 5 1,
   .ordinary (.noClique [0,2,6,9])]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private theorem color10Input4OK : color10Input4.all (fun p => decide (colorInputShape 10 p)) = true := by
  decide +kernel

private def color10Input5 : List ColorInput :=
  [.ordinary (.noClique [0,2,3,6]),
   .ordinary (.noClique [0,4,6,9]),
   .crossOrder 1 2 7 1,
   .crossOrder 0 2 7 0,
   .crossOrder 1 2 3 1,
   .ordinary (.minimumDegree 8 [1,2,3,6,7,9]),
   .sorted 5 6 6 3,
   .crossOrder 0 1 7 4,
   .crossOrder 0 2 4 0,
   .ordinary (.minimumDegree 1 [4,5,6,7,8,9]),
   .ordinary (.noClique [0,1,3,8]),
   .sorted 5 6 4 0,
   .ordinary (.minimumDegree 7 [2,4,5,6,8,9]),
   .ordinary (.noClique [1,2,3,5]),
   .sorted 5 6 4 3,
   .sorted 7 8 3 1,
   .sorted 4 5 3 0,
   .sorted 5 6 6 0,
   .sorted 3 4 5 3,
   .ordinary (.minimumDegree 4 [0,2,6,7,8,9]),
   .sorted 3 4 6 5,
   .sorted 4 5 6 4,
   .sorted 8 9 6 0,
   .sorted 8 9 5 0,
   .ordinary (.noClique [1,2,5,6]),
   .ordinary (.minimumDegree 8 [2,4,5,6,7,9]),
   .sorted 8 9 4 2,
   .sorted 8 9 2 0,
   .ordinary (.noClique [0,2,4,9]),
   .sorted 5 6 5 0,
   .sorted 8 9 3 2,
   .ordinary (.minimumDegree 7 [1,2,3,6,8,9]),
   .ordinary (.noClique [0,2,3,5]),
   .sorted 3 4 6 1,
   .crossOrder 0 1 7 1,
   .ordinary (.noClique [2,3,5,6]),
   .ordinary (.minimumDegree 7 [0,1,2,4,8,9]),
   .crossOrder 1 2 6 1,
   .sorted 7 8 5 3,
   .ordinary (.noClique [1,2,6,9]),
   .ordinary (.minimumDegree 1 [3,4,5,7,8,9]),
   .ordinary (.minimumDegree 5 [1,4,6,7,8,9]),
   .ordinary (.minimumDegree 8 [2,3,5,6,7,9]),
   .sorted 7 8 6 1,
   .crossOrder 0 1 7 3,
   .ordinary (.minimumDegree 5 [0,3,6,7,8,9]),
   .ordinary (.noClique [0,1,3,5]),
   .ordinary (.noClique [0,1,4,7]),
   .sorted 8 9 4 3,
   .sorted 4 5 5 2,
   .ordinary (.minimumDegree 9 [0,2,3,6,7,8]),
   .sorted 7 8 6 3,
   .ordinary (.minimumDegree 9 [0,3,5,6,7,8]),
   .ordinary (.minimumDegree 9 [0,1,3,5,7,8]),
   .sorted 8 9 2 1,
   .sorted 4 5 2 0,
   .crossOrder 0 1 6 0,
   .sorted 7 8 2 1,
   .ordinary (.noClique [0,2,3,4]),
   .ordinary (.noClique [0,1,4,6]),
   .ordinary (.minimumDegree 8 [0,2,3,6,7,9]),
   .sorted 8 9 3 0,
   .ordinary (.minimumDegree 8 [1,4,5,6,7,9]),
   .ordinary (.minimumDegree 9 [0,1,4,6,7,8])]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private theorem color10Input5OK : color10Input5.all (fun p => decide (colorInputShape 10 p)) = true := by
  decide +kernel

private def color10Input6 : List ColorInput :=
  [.ordinary (.minimumDegree 3 [0,2,6,7,8,9]),
   .ordinary (.noClique [0,1,2,3]),
   .sorted 4 5 4 2,
   .crossOrder 0 2 6 1,
   .ordinary (.minimumDegree 8 [0,2,3,5,7,9]),
   .ordinary (.minimumDegree 9 [1,4,5,6,7,8]),
   .ordinary (.noClique [0,2,5,9]),
   .ordinary (.minimumDegree 8 [1,2,3,4,7,9]),
   .sorted 7 8 2 0,
   .ordinary (.noClique [1,2,4,5]),
   .sorted 3 4 4 2,
   .ordinary (.noClique [0,2,6,8]),
   .ordinary (.minimumDegree 7 [0,1,2,5,8,9]),
   .ordinary (.noClique [0,1,5,6]),
   .sorted 4 5 6 1,
   .ordinary (.minimumDegree 5 [1,3,6,7,8,9]),
   .crossOrder 0 1 4 0,
   .sorted 3 4 6 2,
   .sorted 8 9 5 2,
   .ordinary (.noClique [0,1,3,4]),
   .sorted 5 6 5 1,
   .ordinary (.minimumDegree 7 [1,2,3,4,8,9]),
   .ordinary (.noClique [0,1,2,7]),
   .ordinary (.minimumDegree 8 [0,2,4,6,7,9]),
   .ordinary (.noClique [0,2,4,8]),
   .sorted 3 4 3 0,
   .sorted 4 5 6 3,
   .ordinary (.minimumDegree 8 [1,2,5,6,7,9]),
   .crossOrder 0 1 6 1,
   .ordinary (.noClique [0,2,5,6]),
   .sorted 5 6 5 2,
   .sorted 4 5 4 1,
   .sorted 5 6 4 2,
   .sorted 4 5 4 3,
   .ordinary (.minimumDegree 8 [2,3,4,5,7,9]),
   .sorted 3 4 6 4,
   .ordinary (.noClique [0,1,5,7]),
   .ordinary (.minimumDegree 8 [1,2,4,6,7,9]),
   .ordinary (.minimumDegree 7 [0,1,2,6,8,9]),
   .coloring 0xfb858,
   .coloring 0xbdb09,
   .coloring 0xa3947,
   .coloring 0xfc9a1,
   .coloring 0xc3a64,
   .coloring 0x3c9d8,
   .coloring 0xa970d,
   .coloring 0xfd286,
   .coloring 0xfa421,
   .coloring 0x9a3f4,
   .coloring 0xfca61,
   .coloring 0x7f621,
   .coloring 0xbe50e,
   .coloring 0xdcb58,
   .coloring 0xe9d2c,
   .coloring 0xece64,
   .coloring 0x56c8e,
   .coloring 0x7c7a1,
   .coloring 0x41f8b,
   .coloring 0xb6c49,
   .coloring 0xb7252,
   .coloring 0xbbd09,
   .coloring 0x6f3a1,
   .coloring 0x8a5f1,
   .coloring 0x329b4]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private theorem color10Input6OK : color10Input6.all (fun p => decide (colorInputShape 10 p)) = true := by
  decide +kernel

private def color10Input7 : List ColorInput :=
  [.coloring 0x1eb52,
   .coloring 0xf1686,
   .coloring 0xfd264,
   .coloring 0xecda4,
   .coloring 0xc2a74,
   .coloring 0xbd8c9,
   .coloring 0xc3964,
   .coloring 0xbd632,
   .coloring 0xfe186,
   .coloring 0x67e24,
   .coloring 0xfd624,
   .coloring 0xbec52,
   .coloring 0xbd0b6,
   .coloring 0xede24,
   .coloring 0xfd2a1,
   .coloring 0x6970b,
   .coloring 0xe91ec,
   .coloring 0xf3989,
   .coloring 0x8c9d2,
   .coloring 0xec6e4,
   .coloring 0x2799c,
   .coloring 0xf39a1,
   .coloring 0x9de09,
   .coloring 0xeb724,
   .coloring 0xeb52c,
   .coloring 0xb7192,
   .coloring 0xfb198,
   .coloring 0x36b58,
   .coloring 0x7d84e,
   .coloring 0x2bc58,
   .coloring 0xad871,
   .coloring 0xf8e61,
   .coloring 0x32a74,
   .coloring 0x76a34,
   .coloring 0xd5a23,
   .coloring 0x84bd8,
   .coloring 0xbce64,
   .coloring 0xc25b8,
   .coloring 0xc258d,
   .coloring 0x6a707,
   .coloring 0x981f9,
   .coloring 0xbe172,
   .coloring 0x29f64,
   .coloring 0x1bb64,
   .coloring 0xa8c74,
   .coloring 0xfe618,
   .coloring 0xef264,
   .coloring 0x3d6b8,
   .coloring 0x3dba1,
   .coloring 0xbd98,
   .coloring 0x7e874,
   .coloring 0x3dae4,
   .coloring 0x96cd2,
   .coloring 0xadcb4,
   .coloring 0x299f4,
   .coloring 0xfda21,
   .coloring 0xfb918,
   .coloring 0x67c86,
   .coloring 0xfe846,
   .coloring 0xb94f8,
   .coloring 0xfb264,
   .coloring 0xf926c,
   .coloring 0xbd278,
   .coloring 0x15eb2]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private theorem color10Input7OK : color10Input7.all (fun p => decide (colorInputShape 10 p)) = true := by
  decide +kernel

private def color10Input8 : List ColorInput :=
  [.coloring 0xb85f8,
   .coloring 0xf9623,
   .coloring 0xe972c,
   .coloring 0x23e64,
   .coloring 0x691ec,
   .coloring 0xa25c7,
   .coloring 0x9e874,
   .coloring 0xc19b8,
   .coloring 0x94ed8,
   .coloring 0xd9f8,
   .coloring 0xfe498,
   .coloring 0xa3953,
   .coloring 0xedb21,
   .coloring 0x2ad74,
   .coloring 0xee1d8,
   .coloring 0xe8f64,
   .coloring 0xb8736,
   .coloring 0x836c6,
   .coloring 0xf2592,
   .coloring 0xfd8a1,
   .coloring 0xd8798,
   .coloring 0xb6d06,
   .coloring 0xe5ca4,
   .coloring 0x6f264,
   .coloring 0x6b3e4,
   .coloring 0xef624,
   .coloring 0xfe909,
   .coloring 0xef1a1,
   .coloring 0x8b671,
   .coloring 0xedca4,
   .coloring 0x568ec,
   .coloring 0xa8771,
   .coloring 0x89db1,
   .coloring 0x8ad71,
   .coloring 0xbd1b2,
   .coloring 0xee358,
   .coloring 0xfb4a4,
   .coloring 0xf86e1,
   .coloring 0x3b6e4,
   .coloring 0x9db09,
   .coloring 0xfda06,
   .coloring 0xfe621,
   .coloring 0x7e631,
   .coloring 0xdb924,
   .coloring 0xed1ac,
   .coloring 0xac631,
   .coloring 0xbd412,
   .coloring 0xeca5c,
   .coloring 0x21dac,
   .coloring 0xfe924,
   .coloring 0xecb61,
   .coloring 0x7c279,
   .coloring 0xbed12,
   .coloring 0xe8d64,
   .coloring 0xbe352,
   .coloring 0xee50b,
   .coloring 0xf4698,
   .coloring 0x54ea3,
   .coloring 0xde40e,
   .coloring 0xfc5a4,
   .coloring 0xe5c86,
   .coloring 0xec6e1,
   .coloring 0xf93a1,
   .coloring 0xeb60d]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private theorem color10Input8OK : color10Input8.all (fun p => decide (colorInputShape 10 p)) = true := by
  decide +kernel

private def color10Input9 : List ColorInput :=
  [.coloring 0xf8e64,
   .coloring 0xfd909,
   .coloring 0xbf4a4,
   .coloring 0xbe346,
   .coloring 0xbe1b4,
   .coloring 0xa7d24,
   .coloring 0xfa461,
   .coloring 0xd7298,
   .coloring 0xe95c,
   .coloring 0xfe4a1,
   .coloring 0xf86e4,
   .coloring 0xf8da1,
   .coloring 0x26b74,
   .coloring 0xf8b61,
   .coloring 0xcce61,
   .coloring 0x64ee4,
   .coloring 0x42bc6,
   .coloring 0xf990b,
   .coloring 0xbc6e4,
   .coloring 0xb1678,
   .coloring 0x3da58,
   .coloring 0xf2652,
   .coloring 0x68f64,
   .coloring 0xfe624,
   .coloring 0xcf252,
   .coloring 0xed26c,
   .coloring 0xeb523,
   .coloring 0xef864,
   .coloring 0x3dca4,
   .coloring 0xeb90d,
   .coloring 0x3d998,
   .coloring 0xfc664,
   .coloring 0xef918,
   .coloring 0xbd26c,
   .coloring 0xee50e,
   .coloring 0x89e71,
   .coloring 0x683e7,
   .coloring 0xe98cd,
   .coloring 0xf8da4,
   .coloring 0xe8f61,
   .coloring 0xb9d0b,
   .coloring 0xd7898,
   .coloring 0xfd906,
   .coloring 0x1c9e4,
   .coloring 0xe940b,
   .coloring 0xc2671,
   .coloring 0xfe4a4,
   .coloring 0x7cea4,
   .coloring 0xbe874,
   .coloring 0xae507,
   .coloring 0x152e3,
   .coloring 0xef198,
   .coloring 0xeb149,
   .coloring 0xe8d2d,
   .coloring 0xdce64,
   .coloring 0x9c91b,
   .coloring 0xbe934,
   .coloring 0xa8de4,
   .coloring 0xdea24,
   .coloring 0xc1989,
   .coloring 0xfe598,
   .coloring 0xeb864,
   .coloring 0xf79a4,
   .coloring 0xe9c89]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private theorem color10Input9OK : color10Input9.all (fun p => decide (colorInputShape 10 p)) = true := by
  decide +kernel

private def color10Input10 : List ColorInput :=
  [.coloring 0xa6113,
   .coloring 0xe9b21,
   .coloring 0xa89d3,
   .coloring 0xeb264,
   .coloring 0xaad0d,
   .coloring 0xaa4cd,
   .coloring 0x29be4,
   .coloring 0xbb624,
   .coloring 0xf2a58,
   .coloring 0xbd289,
   .coloring 0xfe658,
   .coloring 0xf7a64,
   .coloring 0xeb1a4,
   .coloring 0xaf4a4,
   .coloring 0xfe172,
   .coloring 0x70a49,
   .coloring 0xa9ce4,
   .coloring 0x2ae5c,
   .coloring 0x43a49,
   .coloring 0xd46d2,
   .coloring 0x7e4f8,
   .coloring 0xa94ec,
   .coloring 0xfd0b6,
   .coloring 0xaa1d3,
   .coloring 0xab724,
   .coloring 0xcea58,
   .coloring 0xe91ac,
   .coloring 0xfc7a4,
   .coloring 0xfe4d8,
   .coloring 0xd7858,
   .coloring 0xab364,
   .coloring 0x2be64,
   .coloring 0xaf624,
   .coloring 0x8ae53,
   .coloring 0x42d86,
   .coloring 0xac1ad,
   .coloring 0xe87a4,
   .coloring 0xba90d,
   .coloring 0xe94ac,
   .coloring 0xfc7a1,
   .coloring 0x29dac,
   .coloring 0xce9a1,
   .coloring 0xa98cd,
   .coloring 0xeb261,
   .coloring 0xb81ad,
   .coloring 0x23964,
   .coloring 0x6b8e4,
   .coloring 0xbb4a4,
   .coloring 0xd7624,
   .coloring 0x23664,
   .coloring 0xda8e4,
   .coloring 0xa8b5c,
   .coloring 0x6ab31,
   .coloring 0xfd60e,
   .coloring 0xe8e64,
   .coloring 0xa8f64,
   .coloring 0xfd6a1,
   .coloring 0xab4e4,
   .coloring 0x3daa4,
   .coloring 0xa8153,
   .coloring 0xc6698,
   .coloring 0x54aac,
   .coloring 0x69fa4,
   .coloring 0xb96e1]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private theorem color10Input10OK : color10Input10.all (fun p => decide (colorInputShape 10 p)) = true := by
  decide +kernel

private def color10Input11 : List ColorInput :=
  [.coloring 0xa1e64,
   .coloring 0x29674,
   .coloring 0x560b6,
   .coloring 0x56c92,
   .coloring 0xb96e4,
   .coloring 0xa950d,
   .coloring 0xe1589,
   .coloring 0x29d64,
   .coloring 0xad7a4,
   .coloring 0xe96e1,
   .coloring 0xaa44d,
   .coloring 0x69ee4,
   .coloring 0xa1da4,
   .coloring 0xe96e4,
   .coloring 0xe9e64,
   .coloring 0xad6e1,
   .coloring 0xe998,
   .coloring 0xed5a4,
   .coloring 0xa1507,
   .coloring 0xe97a4,
   .coloring 0xb97a1,
   .coloring 0x56a1c,
   .coloring 0xad6e4,
   .coloring 0x1e89,
   .coloring 0xeb964,
   .coloring 0x16ad8,
   .coloring 0x1ea64,
   .coloring 0xb97a4,
   .coloring 0xe97a1,
   .coloring 0xde998,
   .coloring 0xbd5a4,
   .coloring 0x4b661,
   .coloring 0xad7a1,
   .coloring 0x32992,
   .coloring 0x296e1,
   .coloring 0xa1e61,
   .coloring 0xaa574,
   .coloring 0xa926c,
   .coloring 0xa9764,
   .coloring 0xab1a1,
   .coloring 0xba558]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private theorem color10Input11OK : color10Input11.all (fun p => decide (colorInputShape 10 p)) = true := by
  decide +kernel

private def color10Inputs : List (List ColorInput) := [color10Input0,color10Input1,color10Input2,color10Input3,color10Input4,color10Input5,color10Input6,color10Input7,color10Input8,color10Input9,color10Input10,color10Input11]
private theorem color10InputOK : color10Inputs.all (fun ps => ps.all (fun p => decide (colorInputShape 10 p))) = true := by
  simp [color10Inputs, color10Input0OK, color10Input1OK, color10Input2OK, color10Input3OK, color10Input4OK, color10Input5OK, color10Input6OK, color10Input7OK, color10Input8OK, color10Input9OK, color10Input10OK, color10Input11OK]

private def color10DB0 : BlockDB :=
  fun j => ((color10Inputs[j]?).getD []).map (colorInputClause 10)

private def color10Steps1 : List Step :=
  packedSteps 768 [(0x774f3b13,0x1dd0c08),(0x8b773b13,0x1e30c08),(0x87733723,0x1e50804),(0x8b772713,0x1e70c08),
   (0x5e36320e0a,0x1ebc0),(0x882422100e,0x1edb0),(0x87734b37,0x1f50804),(0x763a34120c,0x1f9c0),
   (0x874b370f,0x1fb0804),(0x783c342820,0x80407f),(0x64281e140a,0x205b0),(0x77632713,0x2070c08),
   (0x321e0a,0x82407fc0b0),(0x4632301e1c,0x82c07f),(0x5c201e0c0a,0x213b0),(0x89753911,0x2190c04),
   (0x762620120c,0x21fb0),(0x4c241c1008,0x221b0),(0x4b37230f,0x2270804),(0x50281c1408,0x229b0),
   (0x89754d25,0x22b0c04),(0x34200c,0x8b407fc0b0),(0x3a2612,0x8c407fc0b0),(0x734b3723,0x2330804),
   (0x8b4f2713,0x2350c08),(0x36220e,0x8dc07fc0b0),(0x8b634f13,0x2390c08),(0x62261e120a,0x243b0),
   (0x3c2814,0x91407fc0b0),(0x754d3925,0x2470c04),(0x5c34320c0a,0x249c0),(0x735f3723,0x24b0804),
   (0x875f3723,0x2590804),(0x875f4b37,0x25f0804),(0x643c32281e,0x98407f),(0x8b776313,0x2630c08),
   (0x5e3632221e,0x9a407f),(0x89614d39,0x26b0c04),(0x614d3911,0x2750c04),(0x8b774f27,0x27b0c08),
   (0x8c3c36140e,0x27fc0),(0x4a36300e08,0x281c0),(0x894d3925,0x28b0c04),(0x4e261c1208,0x295b0),
   (0x87735f37,0x2990804),(0x483430201c,0xa6c07f),(0x7236342220,0xac407f),(0x89756139,0x2b30c04),
   (0x643c32140a,0x2b9c0),(0x874b3723,0x2bf0804),(0x4834300c08,0x2c1c0),(0x5f37230f,0x2c90804),
   (0x8c3c362822,0xb3c07f),(0x89754d39,0x2d50c04),(0x48201c0c08,0x2ddb0),(0x60241e100a,0x2dfb0),
   (0x8b4f3b13,0x2e50c08),(0x8b774f13,0x2e90c08),(0x774f2713,0x2eb0c08),(0x4632300a08,0x2f5c0),
   (0x5e221e0e0a,0x2f7b0),(0x894d3911,0x2f90c04),(0x89756125,0x2fd0c04),(0x8b632713,0x2ff0c08)]
private def color10DB1 : BlockDB :=
  dbPush color10DB0 12 (color10Steps1.map Prod.fst)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
private theorem color10Check1 : (runRup color10DB0 12 #[] color10Steps1).isSome = true := by
  decide +kernel

private def color10Steps2 : List Step :=
  packedSteps 832 [(0x301c08,0xc0c07fc0b0),(0x754d3911,0x3090c04),(0x8b776327,0x30b0c08),(0x783c34140c,0x30dc0),
   (0x614d3925,0x30f0c04),(0x5c3432201e,0xc4c07f),(0x8a3a36120e,0x317c0),(0x7337230f,0x3190804),
   (0x7222200e0c,0x31bb0),(0x461e1c0a08,0x327b0),(0x5f4b3723,0x32b0804),(0x382410,0xcb407fc0b0),
   (0x89613911,0x32f0c04),(0x623a32120a,0x331c0),(0x89753925,0x3370c04),(0x7236340e0c,0x33bc0),
   (0x75614d39,0x3450c04),(0x742420100c,0x349b0),(0x89613925,0x34b0c04),(0x8737230f,0x34d0804),
   (0x8b89732f231f09,0x34f0c),(0x77615f2f271f0d,0x35104),(0x777545371d1b0d,0x3530c),(0x47332f2109,0x3550c0804),
   (0x8b5b33311b110f,0x35704),(0x8b4d4b311f130d,0x35904),(0x712f1d0d0b,0x35b0c0804),(0x4533210907,0x35d0c0804),
   (0x874537351d1b0b,0x35f0c),(0x8b8745312f250b,0x36108),(0x5b33312107,0x3630c0804),(0x898777311b130b,0x36504),
   (0x8b5b2f2523130d,0x36704),(0x635f4d392f1f0d,0x36908),(0x775d3937271f07,0x36b04),(0x77736139311b0d,0x36d08),
   (0x49311f0d07,0x36f0c0804),(0x77615f2f21130b,0x37104),(0x8b5b39371b0b09,0x37304),(0x8975712f272309,0x37908),
   (0x8b875b2f250b09,0x37d08),(0x714947391d130f,0x37f08),(0x714537211f0907,0x3830c),(0x4931211b0b,0x3850c0804),
   (0x77734d392f1d0d,0x38708),(0x715d5b3b1b110f,0x38904),(0x774d4b31271f0d,0x38b04),(0x8b45331d1b110f,0x38d04),
   (0x716339371b1309,0x38f04),(0x49331d0d07,0x3910c0804),(0x71613931272307,0x39308),(0x7131211f07,0x3950c0804),
   (0x8b75732f1d130d,0x39704),(0x5b4f3937211307,0x39904),(0x77736139312107,0x39b08),(0x45312f1f0d,0x39d0c0804),
   (0x8b77712f252309,0x39f04),(0x5d4f3937271b0b,0x3a104),(0x8b8947371f1b09,0x3a30c),(0x614f4b39311f0d,0x3a708),
   (0x8b8947332f2309,0x3ab0c),(0x8b635d39371f07,0x3af04),(0x8b5b3937272107,0x3b104),(0x8b894b31231b0b,0x3b50c)]
private def color10DB2 : BlockDB :=
  dbPush color10DB1 13 (color10Steps2.map Prod.fst)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
private theorem color10Check2 : (runRup color10DB1 13 #[] color10Steps2).isSome = true := by
  decide +kernel

private def color10Steps3 : List Step :=
  packedSteps 896 [(0x8b4f493125230b,0x3b904),(0x71632f25231309,0x3bb04),(0x777549371d0d07,0x3bd0c),(0x77755f37312107,0x3bf0c),
   (0x715d5b391b130f,0x3c108),(0x715d5b39272307,0x3c308),(0x89875b33311b13,0x3c504),(0x7573633b311b0d,0x3c904),
   (0x5b493b211b110f,0x3cb04),(0x5b493937270b09,0x3cd04),(0x8987772f271f09,0x3cf04),(0x71612f27231109,0x3d108),
   (0x8b4539371f130d,0x3d304),(0x5b493937211b13,0x3d504),(0x5d331b0d09,0x3d90c0804),(0x5d33211d07,0x3db0c0804),
   (0x8b876139311b0b,0x3dd08),(0x714539371d1b13,0x3df04),(0x615f47332f270d,0x3e104),(0x714b31231b1311,0x3e30c),
   (0x714f3937271b09,0x3e504),(0x5b4d4b33312113,0x3e704),(0x8b4739371d130d,0x3e904),(0x734f4d37332109,0x3eb0c),
   (0x75735d2f211d13,0x3ed04),(0x5b33311b0d,0x3ef0c0804),(0x8b897331231f07,0x3f10c),(0x714d3127231107,0x3f308),
   (0x71311b0d0b,0x3f50c0804),(0x714d392f272309,0x3f708),(0x8b895f37311b0b,0x3f90c),(0x5f49373127250b,0x3fb0c),
   (0x63493937271d0b,0x3fd04),(0x89874533270907,0x3ff04),(0x5b4d392f27230d,0x40108),(0x715f37311b1311,0x4030c),
   (0x71633937271d07,0x40504),(0x716139311b130f,0x40708),(0x8b635d39371b0b,0x40904),(0x8b895b371f1d07,0x40b0c),
   (0x5d473b1f1b110f,0x40f04),(0x63473937271d0d,0x41104),(0x5d4b372f1f1311,0x4130c),(0x4933211b09,0x4150c0804),
   (0x777545312f230d,0x4170c),(0x75635f39331b0d,0x41908),(0x898745331d1b13,0x41b04),(0x894f4b3125210b,0x41d08),
   (0x77635b39371b0d,0x41f04),(0x614939311f130f,0x42108),(0x634939371f1309,0x42304),(0x5b493331230d07,0x4250c),
   (0x47332f1d0d,0x4270c0804),(0x5d49453937270b,0x43104),(0x8b876139311f07,0x43308),(0x712f211f09,0x4350c0804),
   (0x8b874d392f1f09,0x43708),(0x635f4735250b07,0x43908),(0x77734d392f2109,0x43b08),(0x7135331b09,0x43d0c0804),
   (0x4731210b07,0x43f0c0804),(0x5d4f4b33250d09,0x44108),(0x8b874533250907,0x44308),(0x5d4f39371f1307,0x44504)]
private def color10DB3 : BlockDB :=
  dbPush color10DB2 14 (color10Steps3.map Prod.fst)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
private theorem color10Check3 : (runRup color10DB2 14 #[] color10Steps3).isSome = true := by
  decide +kernel

private def color10Steps4 : List Step :=
  packedSteps 960 [(0x89635f2f25210b,0x44708),(0x8b894b372f1f09,0x4490c),(0x5f4f4d3731210b,0x44b0c),(0x5b2f210b09,0x4510c0804),
   (0x5d35311b0b,0x4530c0804),(0x775d39371b130b,0x45504),(0x5d4d392f27230b,0x45908),(0x63614937211b0b,0x45b0c),
   (0x714535331d1b13,0x45d04),(0x75615b2f27230d,0x45f08),(0x5d4d392f1f130f,0x46108),(0x7135331d07,0x4630c0804),
   (0x75635f39332107,0x46508),(0x714f39371d1307,0x46704),(0x8b7573311b130d,0x46904),(0x774539371d1b0d,0x46b04),
   (0x8b615f2f1f130d,0x46d04),(0x895b2f2521130f,0x46f08),(0x734537331d1b0d,0x4710c),(0x45312f210b,0x4730c0804),
   (0x7545312f27230d,0x47508),(0x5b2f1f1d0d,0x4770c0804),(0x614f4b3931210b,0x47b08),(0x63614b372f1f0d,0x47d0c),
   (0x8b615f2f27210b,0x47f04),(0x77755f37311b0d,0x4810c),(0x5d2f1f0d09,0x4830c0804),(0x89874f3b2f1f09,0x48504),
   (0x8b615f331b130d,0x48704),(0x8b4f4939371d0b,0x48904),(0x715f3b39231d07,0x48b0c),(0x874737351d0b07,0x48d0c),
   (0x8b4539371d1b0b,0x48f04),(0x7145312f231311,0x4910c),(0x49352f1d0b,0x4930c0804),(0x5f4f4d37311f0d,0x4950c),
   (0x77754b372f2109,0x4970c),(0x73636137332107,0x49b0c),(0x89777331252107,0x49d08),(0x6147393127230d,0x49f08),
   (0x71453937270d0b,0x4a104),(0x735d2f231f1311,0x4a30c),(0x634d4b3b311f0d,0x4a504),(0x5b49352f1f1d13,0x4a904),
   (0x5d47332f230d09,0x4ab0c),(0x5b4f3937271b0d,0x4ad04),(0x5d35311f07,0x4af0c0804),(0x8b87752f251f09,0x4b108),
   (0x6149393127230b,0x4b308),(0x8b5b39371b130d,0x4b504),(0x8b877539331b09,0x4b708),(0x7573632f211309,0x4b904),
   (0x8b75732f272109,0x4bb04),(0x5d4735311f1b13,0x4bd04),(0x47311f1b0d,0x4bf0c0804),(0x8b877531251f07,0x4c108),
   (0x63493b3125230b,0x4c304),(0x895b2f2723110d,0x4c508),(0x635f4933250d07,0x4c708),(0x71453937270907,0x4c904),
   (0x75734f31271b0d,0x4cb04),(0x77754b372f1d0d,0x4cd0c),(0x77635b39372107,0x4cf04),(0x755d2f2723110b,0x4d108)]
private def color10DB4 : BlockDB :=
  dbPush color10DB3 15 (color10Steps4.map Prod.fst)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
private theorem color10Check4 : (runRup color10DB3 15 #[] color10Steps4).isSome = true := by
  decide +kernel

private def color10Steps5 : List Step :=
  packedSteps 1024 [(0x8b4739371f1b09,0x4d304),(0x5d2f211d0b,0x4d50c0804),(0x7145312f252313,0x4d904),(0x5d473b25230b07,0x4db04),
   (0x49352f1f09,0x4dd0c0804),(0x757345312f270d,0x4df04),(0x8b777139371b09,0x4e104),(0x8b895b2f1f1d0f,0x4e30c),
   (0x89877731271f07,0x4e504),(0x8b874d31251b0b,0x4e708),(0x8b453325230907,0x4e904),(0x77493937271f09,0x4eb04),
   (0x77734d31251b0d,0x4ed08),(0x8b777139371d07,0x4f104),(0x473b39371d0d,0x4f30c0804),(0x715d5b3533312507,0x4f508),
   (0x5d4739371f1b0d09,0x4f704),(0x5b493331211b,0x4f90c0804),(0x8b75733937331b09,0x4fb04),(0x8b895f47332f231d,0x4fd0c),
   (0x774d4b3125231b0d,0x4ff04),(0x8b895f4737311f1b,0x5010c),(0x7573633937331b0d,0x50304),(0x777573312107,0x5050c0804),
   (0x8b615f3937311b0b,0x50704),(0x8b89872f1f09,0x5090c0804),(0x8b8987311b0b,0x50b0c0804),(0x7573453937332113,0x50d04),
   (0x89635f3b37311f07,0x50f08),(0x715d5b2f211f1d0f,0x5110c),(0x634f4533271d1b0d,0x51304),(0x5d47332f211d,0x5150c0804),
   (0x8b895b4b3331231b,0x5170c),(0x8b4d4b39372f1d0b,0x51904),(0x874f4d3b392f1f09,0x51b0c),(0x453b39371f0d,0x51d0c0804),
   (0x473b39372109,0x5210c0804),(0x8987615f5d2f1f13,0x52304),(0x5b4f39371f1d1307,0x52504),(0x75734f3937332109,0x52704),
   (0x774d4b39372f2109,0x52904),(0x713b39371b09,0x52b0c0804),(0x5b3b39372107,0x52d0c0804),(0x8b8987311f07,0x52f0c0804),
   (0x5d3b39371f07,0x5310c0804),(0x715d5b2f211f1d11,0x53308),(0x5d4d4b39372f270b,0x53504),(0x63615f2f1f0d,0x5370c0804),
   (0x4f4d4b332109,0x5390c0804),(0x8b4d4b39372f1f09,0x53b04),(0x5d3b39371b0b,0x53d0c0804),(0x71615f3937311b13,0x53f04),
   (0x8763613b39311f07,0x5410c),(0x8b87635f5d2f250b,0x54308),(0x63493937271d0d07,0x54504),(0x714f4d3b392f2309,0x5470c),
   (0x634d4b39372f1f0d,0x54904),(0x8b877773712f2509,0x54b08),(0x714d4b39372f2709,0x54d04),(0x63615f2f210b,0x54f0c0804),
   (0x5d4d4b39372f1f13,0x55104),(0x71494735332f2509,0x55308),(0x777573311b0d,0x5550c0804),(0x8b615f3937311f07,0x55704)]
private def color10DB5 : BlockDB :=
  dbPush color10DB4 16 (color10Steps5.map Prod.fst)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
private theorem color10Check5 : (runRup color10DB4 16 #[] color10Steps5).isSome = true := by
  decide +kernel

private def color10Steps6 : List Step :=
  packedSteps 1088 [(0x714f4b3b372f2509,0x55908),(0x754539331d1b130f,0x55b08),(0x7573493937332709,0x55d04),(0x894f4b3b372f1f09,0x55f08),
   (0x8b75733125231f07,0x56104),(0x614739311f1b130f,0x56308),(0x7775732f1d0d,0x5670c0804),(0x8987757371311b13,0x56904),
   (0x712f27252309,0x56b0c0804),(0x77615f3937311b0d,0x56d04),(0x5b3b39371b0d,0x56f0c0804),(0x7145312f0d0b,0x5710c0804),
   (0x493b39371f09,0x5730c0804),(0x5b474533312f2113,0x57504),(0x7145312f211f,0x5770c0804),(0x5b474533312f0d,0x57b0c0804),
   (0x8b5b4d4b39372f2721,0x57d04),(0x71635f4d3b37310d0b,0x57f08),(0x6361493b3931211b0f,0x5810c),(0x71615f4947211f1b13,0x58304),
   (0x5b492725230d07,0x5850c0804),(0x493b39371d0d07,0x5870c0804),(0x71635f4d3b3731211f,0x58908),(0x715d5b2f0d0b09,0x58b0c0804),
   (0x5d49453937211d1b13,0x58f04),(0x715f4f4d3b392f211f,0x5910c),(0x71615f4f3937310d0b,0x59304),(0x8b898747310b07,0x5950c0804),
   (0x8b615f473937312721,0x59704),(0x5d4f4d3b392f211d0f,0x5990c),(0x71615f4f393731211f,0x59b04),(0x77615f49393731211b,0x59d04),
   (0x7163614b3b39310d0b,0x59f0c),(0x71494731211f1b1311,0x5a10c),(0x715d5b4d392f211f1d,0x5a308),(0x715d5b4b372f211f1d,0x5a50c),
   (0x71634d4b39372f211f,0x5a704),(0x71614f4b3b372f0d0b,0x5a908),(0x715d5b3b393707,0x5ab0c0804),(0x7163614b3b3931211f,0x5ad0c),
   (0x453b39371d1b0d,0x5af0c0804),(0x8b7573453937331d1b,0x5b104),(0x715d5b3937211f1d13,0x5b304),(0x71614f4b3b372f211f,0x5b708),
   (0x71634d4b39372f0d0b,0x5b904),(0x716149473931211f1b,0x5bb08),(0x715d5b4f3b2f211f1d,0x5bd04),(0x715f4f4d3b392f0d0b,0x5c10c),
   (0x7149473127230d0b07,0x5c308),(0x71615f393731270d0b,0x5c504),(0x6361493b3931230d07,0x5c70c),(0x8b89875b47451f1d1b,0x5c90c0804),
   (0x63615f493b3937310b,0x5cb0c0804),(0x7149473b3937211f1b,0x5cd0c0804),(0x4f4d4b3b39372f1f09,0x5cf0c0804),(0x8b875b474533312f272321,0x5d108),
   (0x21350b3420,0xa8c23d),(0x21350b341f,0xa5c24f),(0x350b2134,0x206),(0x1d0b33320a,0xb8c23b),
   (0x7301c321d,0xd1c2a9),(0x1e0b333209,0x874215),(0x5b0b47211c31,0x62c6931e1c7a71a04779),(0x320b331d09,0xc14251)]
private def color10DB6 : BlockDB :=
  dbPush color10DB5 17 (color10Steps6.map Prod.fst)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
private theorem color10Check6 : (runRup color10DB5 17 #[] color10Steps6).isSome = true := by
  decide +kernel

private def color10Steps7 : List Step :=
  packedSteps 1152 [(0xb33321d,0x212),(0xb3332,0x3861902),(0xb3332,0x2),(0x1f0b31331e,0xa842ef),
   (0x5b0b354721,0x6147870514080b91ccc587790626),(0x1d311b0930,0x95c185),(0x3a143b2826,0x94c62d),(0x3b143a2825,0xb841f7),
   (0x143a3b28,0x206),(0x3a143b26,0x9e462d02),(0x27143a3b25,0x8bc24d),(0x3a143b,0x2060a),
   (0x3a37133c11,0x994307),(0x3a37253c23,0xa24285),(0x3722880e3a133c,0x2182c62d2806),(0x3b133a2825,0xad4325),
   (0x2613112823,0xce42c5),(0x22880e3a133b28,0x60b060c0862d06),(0x3a133b2726,0xab462d),(0x27133a3b25,0x9dc2af),
   (0x133a3b27,0x206),(0x880e3a22133b,0x20e),(0x22880e373a13,0x21e),(0x3722880e3a13,0x2),
   (0x3a37273c25,0xa82cb),(0x373a3c2725,0x2),(0x2288370e3a,0x11b18b4086393a0a),(0x375b35221b312f8833,0xb90733),
   (0xb3547221b31340d,0x6047ed),(0x22350b340e,0xa7428d),(0x3547221b0b3134,0x206),(0xb3547221b3134,0x2),
   (0x375b0b35471b311d2f,0x151607bf1ae4487c51e24733026e),(0x1d311b300a,0x9f41fd),(0x311b1d30,0x272),(0x5b0b35471b37311d,0x20a),
   (0x375b0b35471b311d,0x2),(0x1e091b3130,0x88c315),(0x373a14,0x11b18b4d86396a),(0x375b610b35471b31,0x364a021c6d10224171041c70d022ee4061ddc6798e0a1ccc787898a),
   (0x22350b340d,0xd04181),(0x350b2234,0x22e),(0x375b0b35471c2f3c1e4687,0x1900af036d1862d760ee4609aa20296),(0x4722332f132528241e0d88645e,0x37d70097),
   (0x375b0b4722331c2f132528241e0d8864,0x1d340020c77b22bc0992a1828889faa),(0x375b0b35471c2f3c1e0d,0x20c11122bd0170773020a227d49f862d821ae4a860a6ae0ea2),(0x375b0b35471c2f3c1e,0x87207c0c5025c380af1b45380aa182a95862d861ee4b212a6),(0x375b610b35472f3c,0x1481551da40862d8a1e22e4b616aa),
   (0x2613112824,0xbc4183),(0x13282611,0x282),(0x133a3b28,0x862d8a),(0x3a133b,0x27a),
   (0x375b610b35472f,0x21236e4ca2abe),(0x3b13392611,0x382b7),(0x133b2611,0x20a),(0x39133b2612,0xbec2bd),
   (0x133b26,0x20612),(0x2539371224,0xbcc29f),(0x7301c311d,0xb0c217),(0x7301c311e,0x904323),
   (0x301c0731,0x206),(0x5b610b35374731,0x86812256),(0x375b610b3547,0x2f252e6),(0x30311c,0x28681)]
private def color10DB7 : BlockDB :=
  dbPush color10DB6 18 (color10Steps7.map Prod.fst)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
private theorem color10Check7 : (runRup color10DB6 18 #[] color10Steps7).isSome = true := by
  decide +kernel

private def color10Steps8 : List Step :=
  packedSteps 1216 [(0xb3033,0x606af27602fa),(0xb3534,0x1788f5),(0x375b610b351b1e,0x21c6d1041c7779a6002e7ea9862dd63a6ee4061ccc90302),(0x375b610b351b09,0xe0036c6d1041e787771e1c4862dda3e72e4240c7c50a0602),
   (0x375b610b351b,0x204ed00871e5d60171041c70d1ae6880b90514087c5061e2473316ae18b77909db909030e0a),(0x330b310a1f,0x241c145),(0xb330a1f,0x8903),(0x312f1c0a1d,0x83c18b),
   (0xb331c0a,0x980189031e),(0x92f1c311d,0x80c333),(0x375b0b351c7287,0x1900c504cc087036c6d1c618b7d96a3b90787241ea008189890322),(0x375b0b351c72498c,0x1d3644003241d5025c141021f2aa308083241c1bd862dfa5e92e4240c7872a0a2602),
   (0x375b0b35481c72,0x1000e704040ef02020f18180bdfa18b7f98a5b90787241c2838b89032a),(0x375b0b48333a1c5e8b,0xd1039c1015cca1b47f862d24659a68787241c3848c8903),(0x375b0b35481c0d,0xdb029d701411fd690897246c907025c787d602207ea0485862d2465aa7b90903363206),(0x5b61370b35,0x29c133036f480809706207c2aa0907161e1c68ab6862d2465ba8b90e89033642),
   (0x375b610b35,0x2),(0x372f3331133b,0x761c),(0x375b0b2509493c27,0x713e2),(0x375b0b361c1e202f2225335e494813,0x39c0d15c04046d119a40818767a82a240c633),
   (0x375b0b2f33094914,0x6391c4c72d8903),(0x375b0b361c1e202f22712533,0x5c037c6d119a428183808767a422bea089732240c633),(0x361c1e2022344613283c,0x6419cc647184c669),(0x2539372411,0x834311),
   (0x25373924,0x27a),(0x375b610b1c1e202f227125311328,0x1fc5900a51b0413b02960a0e225c63322),(0x37611c1e2f712531462739,0x69322446e506),(0x375b610b1c1e202f2271253113,0x9319e0206225c6332a),
   (0x375b610b1c1e202f22712531,0x2907f123359062704ec639060ed602225c6332e),(0x5b0b361e2f227132,0x22bc6191924633),(0x375b610b1c1e2f0d71315d14,0x401b948e30574639233778693225c8af),(0x37610b1c1e0d31714607274c39,0x401b948e3),
   (0x3713273a3c,0x62d24c4919),(0x1337273a,0xb602),(0x37610b1c1e2f0d3171130727,0x20a0574897),(0x370b2f311c1e61710d283a075f,0xdf19a4c8773681a217c87764064489718b4919bef2),
   (0x372f1c1e610d46283a605c2236,0x1701111834d9a008103e46694019bc91b18b4a0919c2f6),(0x370b2f311c1e610d46283a605c22,0x5c044460d6802049078e024019bc91b18b4a0919c6fa),(0x370b2f311c1e61710d283a075c,0x1a076f1de40889719bc91b18b4a0919cafe0a),(0x370b2f311c1e61710d283a07,0xf92a19a47875a0219bd003889728246c62d24673894d),
   (0x2f311c1e4608,0x693a8),(0x370b2f311c1e61710d28365b221f,0x1bed906691dfc8cd2aa41b241808897),(0x1c1e4628343622202613,0xc64e),(0x370b2f311c1e61710d280a5b22,0x23a5008e523069061518e4c808e8183828897a68a),
   (0xb31710d073421,0x47c6e7aa),(0x370b311c1e610d4607393b634c49,0x4023948e9),(0xb2f1c61710d07283922473b634a5d23,0xa504ec1cf),(0x370b2f311c1e61710d2822470a14,0xdc5a22dc0a5228c8b5d84002a406230461518e47868897),
   (0xb2f311c1e61710d283922093b5d4a63,0x100182a7230479a089722bc7b5),(0x370b2f311c1e61710d393b4f,0x4004ec8cb22d4897),(0x370b2f311c1e61710d2822093b,0x6a41223059008a898897),(0x370b2f311c610d2839133c5022492023,0x66903ef900a7184c0f7),
   (0x2613282412,0x9c4321),(0x3728391324,0x896372),(0x311c610d283913235063208b,0xa703ec647),(0x370b2f311c610d0728391350632220,0xe23940a50206),
   (0x370b2f311c1e610d462839135022,0x6fb0296906c9023e64),(0xb311c1e710d460721,0x6bd68321b9c779),(0x370b2f311c1e61710d2813,0x6b41848092918897),(0x370b2f311c1e61710d28,0xa42164d9a08c13e2e64222618e409381928897),
   (0x370b2f311c1e61710d,0x94d726605740938897),(0x370b2f313935,0xe4ee),(0xb2f311c1e710e0736,0x1a07a71af5406e71de4633),(0x37273a,0x1d894d)]
private def color10DB8 : BlockDB :=
  dbPush color10DB7 19 (color10Steps8.map Prod.fst)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
private theorem color10Check8 : (runRup color10DB7 19 #[] color10Steps8).isSome = true := by
  decide +kernel

private def color10Steps9 : List Step :=
  packedSteps 1280 [(0xb2f311c1e710e36,0x693a81e9c18633),(0x372f1c1e35335c09201328258746,0x66611900af68),(0xb2f311c1e376171,0x29c1d702be100c50224d462d02e6a028919259c94d241f984b189830616),(0x370b2f311c1e6171,0x2),
   (0x370b2f1c1e723a355c20070e,0x21c77d03142893502e44862d24649672537b8983),(0x2f31132524330d2209200772458b,0x8303bc77d),(0x370b313a351c1e0746775f47,0x6416fc7731a18b4919259c94d),(0x370b2f313a351c46475d77,0xc94002246c62d24649672536a3dbe8983),
   (0x370b2f3a331c0745227788735d,0xd807540c9246c62d24649672537f8935),(0x370b2f313a351c4577,0x2577aa6008083225c935031491b18b4919259c94d241ea3f8991260c7a7),(0x370b2f3a351c1e2022785b,0x24d40dbee029c95d2a18b4919259c94d2644983),(0x370b2f3a351c1e20074522780e,0x29c0af075c9351a18b4919259c94d2644983842e02),
   (0x370b2f313a351c45,0x21c68897020a1e9cc891b18b4919259c94d241ea09932644983),(0x370b2f3a351c1e2007467822,0x111020571009351dce10b9a028d891b18b4919259c94d2644983),(0xb31331c1e074621,0x1a06bd1de4907),(0x370b2f313a351c5c,0x1707888d9a0f891b18b4919259c94d06241c0aa099326449830a),
   (0x370b2f313a351c,0x25c133266c935207c99d266495d020a060ea8241c99326450862d24649672534983),(0x370b2f313a354620771e22,0x506b009704fc6d11c349372686611862d246496725347891ddc0980983),(0x370b2f313a354620771e,0x101e1c6af1b5c0877760260c78906),(0xb2f31331b5e461d4a0d,0x407691ce4733),
   (0x370b2f313a35462077,0x1efc4013f541ddeb3306bf041c93502e4087c50618b4919259c94d260c7890e),(0xb2f31132825331b5e4620781d4a22875c72,0xac055481320d440087),(0x35331b5e461d4a0e71,0x581e5c777),(0x370b2f313a3546201d,0x3306d1268483506021c0893502e4387c55e18b4919259c94d260c7891a0a),
   (0x370b2f313a3520781e22,0x1b4493798021d8862d246496725347891ddc7980983),(0x370b2f313a354620,0x101e1c6af1b5c08777600612260c78922),(0xb2f335e46094a7221,0x101e1c6af),(0x370b2f313a3546,0x2b013f1c349a1101efc935021e541ddc7c526349070618b4919259c94d260c7892a),
   (0x370b2f313a351f,0x1ae4935241c6ef260cb87a702),(0x370b3a351b4522201d,0x7a5020c9351e446b9246c62d24649672534983),(0x370b2f313a35,0x505f0097031413f1b4470d24dc733981ddc598008187a70a1e24d89837a18b4919259c94d),(0xb2f31133c2825243645,0x20c0ef1aec6ef225c66918cc7a7),
   (0xb311b20220d331e,0x71d98601ce4733),(0x37311325461b0d8b334873,0x20042c79d0424733),(0x372f3113461b0d8b5c1d487475,0x1805b40c7),(0x370b2f313a1b2022,0x607b9135c8008813020c187690a1ccc65d1ce466918cc3a3891b18b4919259c94d12),
   (0xb2f31461b210d331d,0x42200c6d7),(0xb2f3136461b20210d,0x2a1c75800811f1ce46d7),(0x370b2f313a2189485c4b,0x341d7c3a5071c6a6891b18b4919259c94d1e),(0xb2f31132825461b2021891e09484c5e60,0x841afc0c338181b5c787),
   (0x370b2f313a1b201e5e,0x44049c7811cf4086d7061a346af1e1d8140288a8891b18b4919259c94d2612),(0x370b2f313a1b201e5f,0x1c1c81b06cb1afc1c5841e04a06d70a1a346af1e1d8140389a9891b18b4919259c94d2a1602),(0x370b2f313a1b201e,0x6c1f346bf84030c6008387871abd80a06d71a354048aaa891b18b4919259c94d2e1a),(0x2f31461b4a0e1d5e08,0x5854),
   (0x370b311325461b2189335e0748604c,0x1107cb04e48088f055c604070d20d4e06d7),(0x370b2f313a1b205f,0x1101271e0473d1b5c68d1e36b6246c62d24649672534e8803260a),(0x370b2f313a1b20,0x1e061de4086bd0a200c394068d221b5ca8eae891b18b4919259c94d3e),(0xb2f31461f214a7233,0x1488032634907),
   (0x372f3a36461f214a0772345e5b1d,0x195441403a474f1a347ab18b4919259c94d),(0x370b2f313a1b21075e89,0x1107811cf40e919bc787280206101b5c6e70a1de51b1891b18b4919259c94d4a),(0x370b2f313a1b21075e,0x1403d4707d40219bc1878710281de4292b2891b18b4919259c94d4e1b5c6e70e),(0x372f313a361f2107345d1e8a,0x500f51c1c66f1ed75068d28246c62d246496725346e7),
   (0x370b2f313a1b210777,0x4c1f346bf0324779021252d2246c62d24649672535586d71b9c5880306),(0x370b2f313a1b2107,0x34030c1394c1e0c78719bc73d215c5008188030a161de46e72856d6246c62d2464967253568686d7),(0x370b2f313a1b215d898b,0x6c1e0c7b519bc73d20d4a091b18b4919259c94d1e1b5c08803),(0x370b2f313a1b215d8c4c0d,0xf06cb071490507b51ce4a17b7891b18b4919259c94d6206241c88803),
   (0x370b2f313a1b215d894c,0x3c027c84b241dbc506bf6c022862e2246c62d24649672535986d70a241c9880306),(0x370b2f313a1b215d89,0x19bc0e31dbd28500cb03240828a091b18b4919259c94d6a241ca8803),(0x370b2f313a1b215d,0x280c7048466fd41ed47391a3408907200ca091b18b4919259c94d6e2e),(0x370b2f313a1b218a,0x141ecc0c719bc7ab1e1c4350b87ed1ce468d286eee246c62d24649672535c8c86d702),
   (0x370b2f313a214a5e898c5f,0x1101271e05cbc891b18b4919259c94d76),(0xb2f31133c1036461b1f21085e898c604c,0x522876f1afc90e06d7),(0x370b2f313a1b218c,0x441d7c1c70206287afa246c62d24649672535f8f86d7220e0a),(0x370b2f313a1b21,0x7ed58621e0c0cb381cf4835020e12261b5dfbf891b18b4919259c94d8242)]
private def color10DB9 : BlockDB :=
  dbPush color10DB8 20 (color10Steps9.map Prod.fst)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
private theorem color10Check9 : (runRup color10DB8 20 #[] color10Steps9).isSome = true := by
  decide +kernel

private def color10Steps10 : List Step :=
  packedSteps 1344 [(0x370b2f313a1b5e89,0x3c54042c1b31b27b0407ab5c1cf483582246c62d246466927fc96725347391fb5186338602),(0xb313a13102536461f0d8b728a60080a,0x5a7509098b),(0xb2f313a1310252436461b1f228b5e8a6008,0x1f7f517090754021ce4633),(0xb2f313a1310252436461b1f228b5e8a60,0x1f7d7066fd41eac733101b24087391fb4633),
   (0x370b2f313a1b5e,0x7330287507a1031c0838a24891b18b49195619a49ff259c94d1ce46339612),(0x372f3113102524461b1f0d8b5d75,0x7ab19bc600ff1e741211fb47b5),(0x2f311325461b0d8b48761d5c73,0x20042c1b3),(0x370b2f313a1b,0x806b3073460087ab19bc73dd406262c7b50a1fb473919a46331e62289e27fc91b18b4919259c94da2),
   (0x2f3110241c600a,0x19bc98f),(0x370b2f313a225d60,0x8404041590325009ad1ed49930228a6246c62d24641863319a49ffaa259c94d),(0x370b2f313a225f2009,0x831b440e726ada00df26b4993aa246c62d24642863319a49ffae259c94d),(0x370b2f313a225f20,0x9ad264498f02ae27fc91b18b4919259c94db20e),
   (0x370b2f313a225d89,0x15964d80ecc85719a46c91a4ec89ff246c62d2464967253498f121ed4633b6020a),(0x370b2f313a225d,0x36086b056590191d4021b24693264498f03fc7b5060eb6246c62d24645863319a49ffba259c94d),(0x2f31461c220d5e1f1e,0x1b26909d1),(0x2f311c1d,0x264c98f),
   (0x370b2f313a22,0x8118346d1405c1e12060a19a463328c227fc91b18b4919259c94dc60222),(0x370b2f313a5e60,0x1b244068d1b9ea9a07874022281de4089d1c627fc91b18b4919259c94dca0626),(0x372f31133c25360721345f1f0d75,0x5070703fc6e7),(0x370b2f313a5f89,0x64049c781ce27fc91b18b4919259c94dd20e2e0a),
   (0x372f313a360721345f8a1f,0x6d41b9c62d1a34919259c94d),(0x370b2f313a5f,0x47c0868d0628749d11636d627fc91b18b4919259c94dda12),(0x370b2f313a,0x8abe681e1c4900d808a1d1de4589d11a3adade246c62d2827fc919259c94d),(0x370b2f315d6021341f071c25,0x2020bc6ed181ff40c9063c506fb641dfc639024c9b127ec7a7200c7792164086e7),
   (0x370b2f315d6021341f07121c1328,0x606ed06f5207fd063c506fb6427a49fb1e9c8031de48591b9c0877f06),(0x370b2f315d6021341f07121c13,0xd06fd19fc506c5021dfc9fb1e9c7792164286e7),(0xb2f31395d60211f071c26278b5c4c,0x1200e51e3461007a7200c779),(0x370b2f315d6021341f07121c,0x4821747ad02341bec6fd141b14639060e27ec7a7200c7792164486e7),
   (0x370b39365d2146341f0748721b27,0xd06fb1bf4506f31b14859),(0x372f31395d218a1f07484a13238b5b61,0x2d01a521e5300e51db46e7),(0x372f395d8a1f48724a13254b,0xb40484879),(0x311f0748724a238b254c75,0x4c1fbc889),
   (0x370b2f315d60218a341f0712,0x4c0704813b4020618dc28787341bec5078b1dfc9eb18e4386d71227ec7a7200c7792164986e7),(0x37393c1128,0x2ef4096327ac639),(0x370b2f315d60218a341f07,0x12085d1eb4d0786fb1bf4a850586c502061b9c8591de49fb2e1e9c803),(0x37393c27112624,0x5ef40147),
   (0xb2f395d8a4a2748721123,0xb41ffc78d),(0x370b2f395d8a3c4a27487211,0x189b102),(0x370b2f315d60211f1b50484d4c1409,0x341d347751944607b51e1c9fb1e9c8653e),(0x370b2f315d6021341f0850487212264d4c14,0x181d846c714194474d18dcc0089fb2195089d1200c7a7),
   (0x370b2f315d6021341f082748721226244d,0x341e1c74d2414f81e2c0885d27ec8651bcc9d1200c7a746),(0x370b2f315d60218a341f2748722624,0x13087d05d4507af1d34c3e0f066f1ed6d1f0089fb1bcc388654a1b5c9d1200c7a71a),(0x370b2f315d1b2712262148728a754e141f,0x6087d1e4c50087af1d3485f303c1ed5f0d890727ec8651bcd387a7200c6d7),(0x370b2f315d1b2712262148728a754e14,0x4c04dc7e520958065150292c089fb2195487a7200c6d7),
   (0x370b2f315d1b2712262148728a754e,0x1f07e31bf4d074de01e2c086f3561e9c6d7),(0x370b395d1b50464a48725c78,0x74d34e0),(0x370b2f315d1b2712262148728a75,0x4946130775021e1c63721746a1061bcd787a7200c6d7),(0xb2f395d27464a48724d4c5c74,0x125184c),
   (0x370b2f315d1b501226214d7773,0x74d3019446ed1b1c6371dd49fb21947a7200c78b66),(0x370b2f315d1b2712262148724d77,0x175292c6511c8463719bc787049419300878b27ec8651bcc7a7200c6d7217478d6a),(0x370b2f315d1b2712262148724d,0xf83019bc7871bf40cf1d344b800878d1bcdb87a7200c6d7),(0x370b2f315d1b27214872788a,0x26c40878d7c3621947e3301d347871bf4587a7e01b5c6f372),
   (0x391e0a894d,0x18dc67b195464b),(0x370b2f395d27464a4872080a130e89884e12,0x68ff84c6c1a9408d3c),(0x370b2f315d1b2721487278,0x6ff19bc9340081873d20d4287e3301e1c6fd1d348b808651bcdf87a7200c6d7),(0x370b395d1b272146145b0a8b,0xc06fd1d346f3),
   (0x370b2f315d1b272148725b,0x306e1d84733292c651021e1c9fb21946f31e9c78b8606),(0x3946485c894e0a0862,0x61f203c),(0x370b2f315d1b274648775c894e0a08,0x608931b1c08d02194474d3027ec8651bcc78b8e),(0x370b2f315d1b27214872894e0a,0x14180a4b1b14089fb921e9c803120a),
   (0x370b2f315d27214a48077277898861,0x4c1bb408d96),(0x370b2f315d1b2721484e5c09077289,0x1307c920bc80088351b5c651219478b292c9fb1e9c6c59a1a),(0x37393c2725,0x24c9b1),(0x370b2f315d1b272148728a,0xb4324266022196886d7)]
private def color10DB10 : BlockDB :=
  dbPush color10DB9 21 (color10Steps10.map Prod.fst)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
private theorem color10Check10 : (runRup color10DB9 21 #[] color10Steps10).isSome = true := by
  decide +kernel

private def color10Steps11 : List Step :=
  packedSteps 1408 [(0x3731391b4a48727761084c2388,0x6c1b1c68f4c),(0x370b3139361b3c464a4872775c1489614c74,0x651224c835184c),(0x370b2f315d1b27214872764e,0x6c05bc83519446c70202344880689fb21947a71b5c9878bae2e0a),(0x370b2f315d1b272148724d,0x4219ec48865b20e),
   (0x370b31361b3c464a4872775c1489754c74,0x6511ecc835184c),(0x370b2f315d1b27214872,0x65121f47e9021f242898185878b323a27ec865ba1e9c6d7),(0x370b39365d1b710e0977,0x194478b2034865),(0x370b2f315d1b5021487109,0x19446e11d34d00878727ec865c21e9c739),
   (0x3731391b27461e710a1361,0x901611b9466f1d2c867),(0x370b2f315d1b27214813,0x1c2c90807271ffc78d96d01d1c637022a21947a7200c186f3ca0e),(0x370b2f315d1b272148,0x141806c530344a1d34651020a1ce4489fb21946f3ce1e9c803),(0x370b2f311b21470e8b09,0x1406af20049fbd2),
   (0x370b2f315d1b2721718b,0x1c9c928b4074718dc38c00874d1bccd8865d61e9c8031de418739),(0x3731391b3c27461e0871130a,0x72724a6d01d1c637123a),(0x370b2f315d1b272171,0x1406af1dbc08651061ce49fb2197787a7200c7790e),(0xb2f31211e4733,0x601abc907),
   (0xb2f31361b21470d,0x7ed292c7a7),(0x370b39365d1b72340e8c,0x78b194450865),(0x372f395d3c27464a080e1f0a1311,0x241905b0755bad04e),(0x370b2f315d1b2721,0x24222c10322e463702301e1d341940283848779221b5c8031e9c9fb1bcd48865f2),
   (0xb2f31361b2247,0x1da4a4119747ed1ce4633),(0x2f31391b0d485c1d467773,0x806d91b1c87d),(0x370b2f315d1b275c8b464a744c,0x7b3201c8462693073918ccd074d1bcc189fbfe0a),(0x370b2f315d1b27338b,0x234800891fec84302061b8cc078b341d347c11bcd888651ce428733290498d1c7463327ecaad0e),
   (0x370b2f311b480d331d46274b6177,0x54301b8c741101afc42f023408302240b303b47fb0a1ce473329259870aad),(0x370b3948725c1d8c4627785e,0x1d0408b10),(0x370b391b48725c1d8c462778,0x1d0780d06f302),(0x370b2f311b480d331d4627774b,0x6bf30ec54059c11d1b8c74102844085d200a1fec739162ab4733),
   (0x370b2f311b480d331d8c46,0x2c84016702240d9201ecc89318021a067619a4a4927ec7391c2ab4733),(0x370b391b48728c4578275d,0xe01dac6f3),(0x370b2f311b480d331d8c,0xe020f4741022c086691e7c7a70627ec7391c2ab4733),(0x370b2f311b480d331d5e13124c62,0x73d028460a4506acf1506e3101ccc7391f04aad02),
   (0x370b31391b0d338b5e1361,0x3b010920c47211ce4733),(0x370b2f311b480d331d785e,0x843063c02fe18e474134541eec6e3101ce4707331f04aad0a),(0x370b2f311b4872331d8b5d4a4b,0xb41bfc0ab210c9eb18e470aad2a),(0x370b31391b480d338b134a4c61,0x1301091c84739),
   (0x2f3137461b0d8b5c1d481375,0x1ba4a45),(0x372f311b480d5c1d8b461375,0x2),(0x370b2f311b480d331d5d,0x6414c1806ac800828387bb341e2c9eb18e4e874d1ce4707331f04aad1e),(0x370b2f311b480d331d13,0x210cf078ac31a181c7059506e3101ccc7391f04aad2202),
   (0x370b2f311b480d331d,0x1d04c063902541eec6e310061f04987391c2ab4733),(0x370b2f311b480d33,0x292c7a729049070227ecaad),(0x370b2f311b0d1e46218b275b4d,0x18dc7212b1ce0745033c8a11b5d68787ae2254aad),(0x372f390d1e464a275e5b0a3c4e62,0xac71fceb0637b2),
   (0x370b2f311b480d1e46218b27,0x3820c4721040c08188951e1c4188aad1ce46d7),(0x370b391b480d72464a3b,0x102254865),(0xb2f31391b480d211f8b13234f61,0x1301931c847ad1ce46d7),(0x370b2f311b480d1e46218b,0x4c042c8132af46553c18dc0877f341e2c7b51d34409eb1f8c6392b0c28a4b27ec18aad1ce46d7),
   (0x37311b480d72464a77230a084d6025,0x6a7244c20a4819),(0x370b31391b4872217713234f0861,0x1d1c21eb46d7),(0x370b2f311b480d1e462128,0x785063c18dc086eb441d84787101e2c9eb18e4ac31422121b5c73927ecaad0a),(0x370b2f311b480d1e4621,0x441d847db107e02140e161b5c9fb2ab473926),
   (0x370b2f311b0d34461f273c5b4a8c,0x301b1478b1ed5107611427ec7391f6caad),(0x372f390d4622273c5b1e4a0a5e62,0x19ec98637a0da),(0x370b2f311b0d4622273c5b4a5e,0x2d06ff1e4c745385c20c4721021eac6cd061974739328627ecaad),(0x370b2f390d7248275b4a5d614b,0x2d008d217412d),
   (0x370b2f311b0d22275b4a8b5d0761,0x66f039416f4c0220c47211eac65d1ce4ea389fb1b34aad),(0x370b2f311b0d4622273c5b4a,0x7f32b1cacb18dc08c074d0a1f8c6cd12ea1eac65d1ce4fa489fb1f6caad),(0x370b391b0d465b500a085d8b,0x301d347e3),(0x370b39361b0d7246343c5b500a085d,0x301e2c7611402),
   (0x372f390d22273c5b1e0a5e62,0xac71fcc637a0f6),(0x372f31391b0d461f27490a6177,0x2413bc89302cc6c9),(0x370b2f311b0d4622273c5b,0x1708311c8450087e1060a1b24713121f6c7ab197473952a627ecaad),(0x370b2f311b0d46275c495e0a3c61,0x341d041735cec20c472114061f8465d1ce55aa89fb2ab46d7)]
private def color10DB11 : BlockDB :=
  dbPush color10DB10 22 (color10Steps11.map Prod.fst)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
private theorem color10Check11 : (runRup color10DB10 22 #[] color10Steps11).isSome = true := by
  decide +kernel

private def color10Steps12 : List Step :=
  packedSteps 1472 [(0x370b3946275c4948080a1d8b,0x60730341eec741),(0x372f310d46275c481f621d774b,0x201b747fb),(0x370b2f311b0d46275c490a3c621d,0x2003647b31802b214061b2465d1ce58ad89fb2ab46d7),(0x370b2f311b0d46275c495e0a3c,0x2bcc67b18de800838afd1b2465d1ce59ae89fb2ab46d7),
   (0x370b313946275c492248080a1e5e624e,0x181a3c6251cfc0bb26c680af33c),(0x370b31397246275c492248080a1e5e62,0x63ba00284ae902),(0x1427393b26,0xbb4225),(0x370b2f311b0d46275c490a1e5e,0x897126c47e1060e1b2465d1ce5db289fb2ab46d7),
   (0x370b39361b72465c48345d5078,0x1d34d050865),(0x370b2f311b0d46275c490a1e,0x201ffc78d2b1c6372e022bf46f321941865d1ce5fb489fb2ab46d7),(0x370b2f311b0d46275c490a,0xe25c473f181e2232d2be26021b2465d1ce60b589fb2ab46d7),(0x370b2f311b725c221f091e5e8b89,0x6a9ec5c1cf4835),
   (0x370b2f311b0d46275c49,0x1708311c847e1a002142bf48991ed481754061b2465d8ade1b5c9fb2ab4739),(0x2f311b0d72465c4a091f,0x101ed47ed),(0x370b2f311b0d4620,0x24865de6292c9fb2ab4739),(0x372f31391b0d461f275c777461,0x6089302cc7ed),
   (0x370b2f311b0d46275c1d,0x807b32b7c60e80ba8adb1bccaad100e1ce47ed06),(0x370b2f39724648275c4a0a3c081e62,0xaf319ecacb18dc40afd),(0x370b2f311b0d46275c,0x286c702061b14adb1bcc42484858aad1ce47ed0e),(0x370b2f311b0d4627,0x527e22547ab022ab47ed12),
   (0x370b2f311b0d465b,0x1f8c66918e6088951eac9fb2ab47ed1602),(0x37311b0d461f5c138b625f,0x800c706bc7ed),(0x372f310d72461f485c1213238b08626074,0x7b5ec3c198c6b318),(0x372f31391b0d72461f5c1213238b0862,0x10d20241e7468f18bc08187ed),
   (0x2f31390d461f485c13238b61,0x601931e84151),(0x370b3139361b0d461f345c1307,0x77f421e2c406c91ce47ed),(0x372f31391b0d72461f5c121323088b,0x28187ed),(0x370b2f311b0d463c,0x101e2c6d71419a408189eb18e4ac327ecaad1ce7187ed321e1a),
   (0x39725c5e25624d,0xa118ec655),(0x370b31397246285c3b5e49080a8c13,0xbb0b64f0080f7022c7f125c49eb),(0x37311b0d7246485c5e237775,0x66318ec21f47b3),(0x397246485c5e117662,0x19ec0a120),
   (0x3731391b0d7246485c5e231177,0x600ed1b1c8930206),(0x372f0d461f485c080a236361,0x68f1824217c7af),(0x370b2f311b0d468c2311,0x663ec1806e68070f187c28087f1022c18d88651b5c6c9226748aad1fb5387391a),(0x372f31390d461f485c3b080a231263,0x68f18241b0c7d53c06),
   (0x372f311b0d461f5c494f744d,0x6011d1f1c7ed),(0x370b2f311b0d468c23,0x1803b48933c022cacc008b025c18286d71e464221946c9226778aad1fb56873926),(0x372f31391b0d461f5c080a147761,0xc06f71ebc606c7224c7ed),(0x2f311b0d461f3b490a144b4d,0xc011d1f546c9),
   (0x2624281411,0x7cc1e9),(0x372f31391b0d461f5c3b491426121077,0x30122cac6c324063c18dc287ed1b24899),(0x2f31391b0d461f3b490a1410634d,0x241b0c286c9),(0x370b2f311b0d468c,0x907af217cf00808b060354289b116365e5a21946c92267d8aad1fb5c87393e),
   (0x370b2f311b0d4661,0x301bdc0f91ebc9016fec20c47215e21946c92267e8aad1fb5d87394202),(0x370b39462849080a8b6414,0x1eec61530),(0x372f31391b0d72461f285c3b088b4b13,0x2ec6254e25c49eb),(0x37725c5e4b7423,0xec198c695),
   (0x370b2f311b0d464b,0x789b1021c3c80f0288819c9b88651b248992d6caad1fb61873952120e),(0x372f31391b0d461f283b49626324,0x68f00d52227ac9b11b24899),(0x370b2f311b0d4663,0x6e4628070f187d28e87f1027a7621946d71b248992d6caad1fb6387395a1606),(0x370b2f311b0d46,0x3419c460316021e22646c92d6d79e9f87ed922ab4739),
   (0x370b2f311b0d,0x2d4c65d2ca46ef1e9c0873927ecaad),(0xb2f310e214a2033080a,0x200d81607a7),(0x370b2f311b72206408,0x1e2e106392c9ca35541e1c087a71b5c714063327ecaad06),(0x370b2f311b72204864,0x1e2e10639200cb27101af4087a71b5c714063327ecaad0a),
   (0x37464a72485c234c74,0x6414c18),(0x372f31214a723348630713094f2573,0x2d01391cbc7e7),(0xb2f31391b213348075d13234f4b,0x7ad2002ac14b1e9c6bd),(0x370b2f311b72204807,0xf006053c7e70a022b6c78b27ad80639200cb27101af47a71b5c714063327ecaad1a0e),
   (0x370e464a7248085c234c,0x6c181468f0e),(0x370b2f311b722048,0x8086102ac7ad022b6c78b27ac6392c9ca351e1c78187a71b5c714063327ecaad22),(0x370b2f311b7220,0x221abc77902501b5c63327ecaad26),(0x370b2f311b1f085d8b4b,0x1f06ff21e46d72b0c9eb18e48652c9c63327ecaad2a)]
private def color10DB12 : BlockDB :=
  dbPush color10DB11 23 (color10Steps12.map Prod.fst)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
private theorem color10Check12 : (runRup color10DB11 23 #[] color10Steps12).isSome = true := by
  decide +kernel

private def color10Steps13 : List Step :=
  packedSteps 1536 [(0x3731391b0e464a1f08470a12134c4e,0x24222c0e33c7c),(0x370b2f311b7208470a,0x190491b0795020627ac6392b0cb232c9c86558297c7a71b5c63327ecaad320a),(0x370b2f3921721f09135e774d,0x27ac15b10b7b012f1dd4787),(0x370b311b464a1f47135e774c89,0x381afc0e3),
   (0x464a8c135e7727,0x4419d4617),(0x370b2f311b720847,0x18bfb0186bf038df09eb2b0c082850b2319448492c5c7870e297c7a71b5c63327ecaad421a),(0xb2f0e21464a7208485e,0x7875810),(0xb31391b0e464a08288b124c13230a4e,0xd76c1a947217c3c),
   (0x370b2f311b720813,0x190491b0795021e1cb89eb2b0c8652c9c88b23297c98187a71b5c63327ecaad4e0a),(0x370b2f311b7208,0x18e408b27219428387a71b5c63327ecaad52),(0x370b2f311b725d4d,0x6412b1530ae90704879200c9eb1e1cb911e2c779297c7a71b5c77f022e18e48652c9c63327ecaad56),(0x370b2f311b725d87,0x2b1464120d418b23297c7a71b5cc89eb18e48652c9c63327ecaad5a),
   (0xb311b4a721f07488b238889,0x4c1cd46ff),(0x370b2f311b725d,0x3d46372b16d0abb02060a1e1cb911e2c77f27ac6392b0cb23200cb272194a5f1e9c6d73a1de463327ecaad620e),(0x374a724888235f,0x4c1a5463f),(0x370e464a72485e0a8823,0x625b83802),
   (0x37393c2428,0x27ac639),(0x3739360e464a7234075e5b27,0x321419446fd2154633),(0x37393621464a7234075e5b508c,0x1ff51050855),(0x370b2f311b72,0xcc1c84835020e1bac286392b0c187872154405877926297d487a71b5c63327ecaad7a),
   (0x3746485c2387,0x60641198c605),(0x370b2f311b075e8b13232860,0x841b848432146e2b06ff1894161381b5c087a71de46bd501b9c63327ecaad8206),(0x370b2f311b075e8b132328,0x2106e104bc135ccac1cf4867022b0c7a71b5c706bd501b9c63327ecaad860a),(0x46485c8b135027,0x3419fc607),
   (0x370b2f311b075e8b1328,0x61e1c501b9c63327ecaad8e12),(0x370b2f311b075e8b13,0x618c4087a71de46bd501b9c63327ecaad9216),(0xb2f3139464a7120335c5e272623621e,0xac1b3c73bf060),(0x3739467107485c8b27501d,0x34206c749),
   (0xb2f3139464a710720335c5e27261e23,0x186e5),(0x372f3921460748335c8b27096375,0x6079904dc7e9),(0x370b2f311b075e8b50,0x2047cb20c7c00818d080d600a1e9c6d71de46bd2bf46391c501b9c63327ecaada62a12),(0x370b2f311b5e8b2761,0x38040c8311c847a71b5c63327ecaadaa),
   (0x370b31391b0e46483c5c5e8b270a6287,0xac7cc2e20d4afd),(0x370b2f311b075e8b60,0x20210c375b8381b5d80087a71de46bd1ca428186391c501b9c63327ecaadb2361e),(0x370b2f311b075e8b,0x2b073d033c0828639221e9c6d71c501b9c63327ecaadb63a),(0x37311b464a71485c5e13625f4e,0x9920ac),
   (0x370b31391b71072033132763,0x601b84749),(0x370b31391b464a710720335e8c1327,0x601e6c7294402),(0x372f31391b464a71485c5e13231d625f,0x1350a),(0x370e464a5e23880a60,0x625b838),
   (0x370b2f311b075e0a,0x13512219c0981387791af578287a71b5c6511c501b9c63327ecaad52ce16),(0x370b311b214671485c5e134f625f,0x1e14586d7),(0x370b2f311b075e,0x201f2414b38028406b479b441b84195998486511e1e9c6d71de4706bd501b9c63327ecaadd65a),(0x370b2f311b07,0x841b8478b6018e48032c9c086bd1c501b9c63327ecaadda5e),
   (0x370b2f311b5d5c33,0x6e184da241c6d76202200c78b18e48652c9c63327ecaadde),(0x372f31391b21467108131f61,0x240edc74b219c76f),(0x372f31391b214671085d1e12131f,0x9009f21e479518dcf00876f),(0x370b2f311b5d,0x1e1c298140086392b0c8032c9c8651e9c63327ecaadea6e0e),
   (0x370b2f311b132862,0x201f24861381a6e2c7d41f8853442036106e1295c7871dbdc9606d7121e9c63327ecaadee02),(0x370b2f311b1328,0xe01bd219c09ca12088531e1cb1f295d4076f1b85d9606d7161e9c63327efc818aad),(0x370b2f311b13,0x111a8729021b847872c7ca57501dbde9606d71a1e9c63327ecaadf60a),(0x370b2f311b,0x19d6c02047e504dc7e9f0622bf5386391944094076f1e1c853295d603879f86d71e9c633fa27ecaad),
   (0x370b31391c1e5e71620d460720275c,0x19ad23c2809b12385a2909f3),(0x370b2f315e147127,0x22a49b12e34b791c4c08a07a42a749f327448972804a9f0627ecaad),(0xb311c1e5e4622283b2325,0x701025d907f1a4),(0xb2f31391c5e71620d283b23,0x86f642ba41a148a00227cc9d12a7c897),
   (0xb2f391c1e710d4607493b244d4f,0x400c048df),(0x370b2f315e1471,0x40228c8d964024826c4186390ea427cc9d1225ca01281c9fb2ab4a9f16),(0x2f31361c5e72344622,0x1974a9d18cca9f),(0x370b2f311428210a24,0x87719bc6370354bd126c4aad1854a9f1e),
   (0x375e725c0a0e238860,0x68fb8ec),(0x370b2f315e142846,0x6834802873087720e4087f1a20618546c9226441a08551de4289d127eca9f260e1c2ab4639),(0x370b2f315e1428,0x6ef19746331e9c087063927ecaad12),(0x370b2f315e1445,0xbd1c4c89f26466065d1bbc6331e9c9fb2ab4a9f2e1602)]
private def color10DB13 : BlockDB :=
  dbPush color10DB12 24 (color10Steps13.map Prod.fst)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
private theorem color10Check13 : (runRup color10DB12 24 #[] color10Steps13).isSome = true := by
  decide +kernel

private def color10Steps14 : List Step :=
  packedSteps 1600 [(0x370b2f315e1422,0x9a926466058a9da418cc9fb2ab4a9f321a02),(0x21360b3420,0x11f50),(0x372f391c1e27461f0d3c0a7724,0x1006ab02cc6372b1cafd),(0x370b2f315e140d,0x2044e2d06ab1e4c0b3481d140850afd1bf47872154406c926121de4189fb2ab4a1d2744a9f3e0e0a),
   (0x373936142707210e5b,0x6511bf4855),(0x370b2f315e140a3c23,0xcf48221f8708407792e022744a9f4616122bf46865127ecaad06),(0x370b2f315e140a3c,0x10087f040c6372b1c086512bf478489fb2ab4a1d2744a9f4a1a160a),(0x370b2f315e140a,0x2aca1cfc9b12e340840779360a27ecaad222744a9f4e1e1a0e),
   (0x370b2f312746215c49098b23,0x18033c10d218d207e11de4afd2264689fb2ab4a1d2744a9f52),(0x370b2f3127462109268b4b,0x120863040c789fb2ab4a1d2744a9f56),(0x370b2f315e14,0x1207b1033d0008186512bf48990a10161a222874779262744a8b9089fb2ab4a9f5a),(0x370b2f395e13462172481f2709,0x631022cd08171d9440787),
   (0x37391346072148278b,0xd218c46fd),(0x370b2f311321270a3c7724,0x66f1b2fe06372b1ca9f662bf4aad),(0x370b2f315e460e273c,0xb811e74012f18dd207e102302450afd0a2804c8a1d060e1de49d12a7da863327ecaad),(0x370b2f315e460e27,0x4a1cffa8409b12154971020e1228047793628749d12a7db863327ecaad),
   (0x370b31391c1e5e1346072172283b,0x22c60119c5907f11021549711de49eb),(0x370b2f3113462123495c5f77,0x8070704bc0f72ab47792744a9f76),(0x370b2f315e460e0a25495c,0x2ee48087f03d450095bd87794228749eb061e27446332804a9f7a27ecaad0a),(0xb2f5e0e21120a25635f,0xcc1e04877),
   (0x2f315e13070e211f0a255b8b6089,0xb8215c7a3),(0x370b2f315e460e0a2549,0xb81db4763cc0206141ff5906eb0a4e2874ac3122a27446332804a9f8627ecaad16),(0x370b2f315e460e0a25,0x33076d0630946411bacc1f10021de548a1d27acac3162e27446332804a9f8a27ecaad1a),(0xb3139361307217234233c6187,0x141db41d156),
   (0x370b2f315e460e0a,0x5087f03dee0c1f02035c637061de568a1d27acac31e3627446332804a9f9227ecaad22),(0x370b2f3113462172233c5c494f5f,0x4821fc701141e1479789fb2ab4a1d2744a9f96),(0x370b2f315e217234233c09734d,0x140434c053e6227ecaad),(0xb31361c1e46072172233c5c494f734e62,0x1420bc70120481de4a1d),
   (0x370b2f315e460e,0x1403940f70206ec0a641d94c29101e1c38b89eb326a2874779280463327ecaad462744a9fa2),(0x370b2f315e4621,0xe05885f05446371b0590ac327ac6fd30946eb1e1c855101b25b8a1d1de49f327ecaad4a2744a9fa602),(0x370b2f315e460a3c,0x2de6989ad4e2744a071974a9d062a7c9fb2ab408991aa),(0x370b2f315e460a23,0xaa22a6789d1a4281c65d2a7428a9f27ecaad062646b89715202),
   (0x370b2f315e460a,0x9b10225c418aad56),(0x370b2f315e463b,0x2246a89b119749711c27ecaad5a2a7448a9fb60e02),(0x370b2f315e462325,0x70364981c0476719a49ad024c9fb2ab5789d1a42a7458a9fba120602),(0x370b2f315e462371,0x12919a7c073b19ad2280a0727ecaad622a7468a9fbe160a0602),
   (0x370b2f315e4623,0x1d9e6298089fb2ab49d1a42a7478a9fc21a),(0x370b2f315e46,0x308a07981c4cc21020e122a769078889d12ab4a9fc6),(0x370b2f315e,0x30847131d9c0bda8227c9911c9819746ef225c6331e9c089fb2ab4a9fca),(0x372f391c5d45220d33090724274a4775,0x1d0f736017902b49b1),
   (0x370b2f314524,0x3607430237c008902227c0bd1dacc2126c41872a0a9f26474865d1bbc89718cc9fb2ab47a7),(0x370b2f3145,0x192fc008905f4153205466918e47671dac0bd1f640aa09911c19746ef225c6331e9c9fb2ab4a9fd60a),(0xb2f31361c5d4623722022,0x1d9c0bd681f6499119746332744a9f),(0xb2f31361c5d46237220,0x298a1d022744a9f),
   (0x377248234a5f,0x1904c1d),(0x372372484a5f,0x2),(0x370b2f311f2160,0x12067b1a64ab72abcac52ab4789d112241ca9fea),(0x370b2f3123722128,0x7fd76141bed9077f18e49072164287792744a9f020e27ecaadee2216),
   (0x370b2f31237221,0x12078d1f84afd020e061de48592744a9f1227ecaadf2261a),(0xb2f31391c5d46230d472627,0x1207cf1e34a9f),(0x3739361c1e5d46071f2228,0x1906fb1dfc66918e4859),(0x370b2f312372,0x4c02340e51db4512370186c51e34afd021b246330a21649071e27ecaad322744a9ffe26),
   (0x372f39361c1e5d4623620d222628203c,0x1a07d904a463727546692b0c63948),(0x370b2f312326,0x86f1855901a125c4082878d483a281c9f328049fb2ab49d12a7cc672e06),(0x370b391c1e5d4607237125203b,0x68201c8cd),(0x370b2f312328,0x7d96826446c126b466918e40849089f328049fb2ab49d12a7cc67360e06),
   (0x370b2f3123,0x62164afd020a122ab5189d12a7cc673a),(0x370b2f317127,0x10085d0e0528a0127ed20f89b12ab408a072a7cc67),(0x370b2f31715f,0x64228c8df28049fb484226c4a072a7cc673084aad0602),(0x370b2f3171,0x840b6c8d90205000bc1a08cd22308419209f32804a0727ed489d12a7cc674626c4aad0a),
   (0x370b2f313b,0x65dea2164709fb2ab5589d12a7cc674a02),(0x370b2f3120224d,0x22416703af60125402175689d12a7cc674e26c4c21120218cc65d0627ecaad),(0x370b391c1e46722720220948,0x1c4c0bd68),(0x370b2f312022,0x8902340ad401c94092018991197463327eca9f319d89589b10e3084aad1a0a)]
private def color10DB14 : BlockDB :=
  dbPush color10DB13 25 (color10Steps14.map Prod.fst)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
private theorem color10Check14 : (runRup color10DB13 25 #[] color10Steps14).isSome = true := by
  decide +kernel

private def color10Steps15 : List Step :=
  packedSteps 1664 [(0x370b2f3120,0xfa2874089fb2ab49d12a7cc675a),(0x370b2f3121,0x1200cf1ec5289b114241c589fb1b15a89d12a7cc675e3084aad221202),(0xb2f373139,0xdc217408d4021fc6371b247b518cc08506c5241c18ac7308458689b126274589b8a9f319c9fb),(0xb372f31,0x8aad),
   (0x370b2f31,0x2),(0xb321f1e,0x2ab1864903),(0xb2f321f0d,0x2007b51ad47ab260de090302),(0xb2f321f,0x801dbc787200c633027806260c903),
   (0x370b2f,0x26ec68b1ad465d18ccc8302260c9030e),(0x370b2f,0x2),(0x370b32201e1c39,0x73c66930846451f448cd18cc65d1924c83260c68b1a0465b260461b02),(0x370b32201e1c,0x17719a462d27fc919259c94d02186c65b1a04c83260c6191a2c98106),
   (0x370b32201e3a,0x191c61319a464527fc9672534c83260c9810a),(0x370b32201e,0x911c4c6f319a46cd214c081868b18646491974c83260c9810e),(0x370b321d3927468c3c50,0x1d0720091260c98112),(0x30321d1c,0x23e4681),
   (0x370b322039275b,0xd31d84753c81f6c895020a1f4465d18ccc83260c9811a),(0x370b32203927,0x6611ca4675c8023c753207409b021f446331974c83260c981061e0e),(0x34362022284f3c,0x19cc61319a4639),(0x370b3220395c3b,0x9b234481d18ccc83260c9810e2616),
   (0x370b3220393c,0x3206471c8c1861319a46391974c83260c981122a1a0a),(0x370b322039,0x188950218ccc83260c981162e1e),(0x370b3220,0x5de2069b03040cd04540b7c8076c64718b43861319a49ff2464967253408688865d18ccc83260c98132),(0x370b323a5b0d8b45,0x11505dc131887826040fd18b4919259c94d1e364602),
   (0x370b323a5b0d508b,0x11502c40cdc8045c0814903f474f260e2089e09813a4a0618b4919259c94d),(0x370b323a5b508c46,0x654535012b045c0b11e3f222099e1382862d246466927fc091259c94d260c9813e),(0x370b323a5b0d50,0xd40384705141b540809119a418983882a78260509483896725349ff),(0x370b323a5b0d2145,0x6add4140e1b5498303a462d2464967882e7826051958480894d),
   (0x370b323a4f468c75,0x2c409d0214123260e20c9e09814a5a1618b4919259c94d),(0x370b323a5b0d2171,0x58d046411706dc98303a462d246496788367826053978682894d06),(0x370b323a5b0d21,0x43c08506048f5008280e9260e20e9e098152621e18b4919259c94d0e),(0x370b323a5b0d,0x5240fd043c74f19a40848983883e7826055998889ff18b4919259c94d),
   (0x370b323a5b,0x1403846d51a1d3c0e91a3463302260e2109e09815a6a2618b4919259c94d),(0x370b323a0e8c45,0x500e11b562119e1b8a86331a34983260578919259c94d),(0x370b323a0e508c,0xc102c478fc8020245e129c8b862d2464967253418633260c98162),(0x370b323a0e50,0x3840d3026c6f502784e76320a1a34983260598919259c94d),
   (0x3432133c5c4f8b,0x8f18d4673),(0x370b323a0e,0x1e3c09d02141d903048809b0e02061a34633260e2159e09816e7e3a18b4919259c94d12),(0x370b323a8c4f46,0x76603501b703049809b885a78823e18b4919160219a49ff260c98172259c94d),(0x370b323a8c45,0x3506ad0384506d5885e7886420619a49ff260c98176259c94d),
   (0x370b323a8c,0x3040b11e3f20091060219a498378260589ea29189ff18b4919259c94d1e),(0x370b323a46,0x69c11903046f503372009b260e2199e2392862d246438489817e259c94d2202),(0x370b323a,0x3501db0384115034c0cd0304131021606122618b4919259c94d260c9816a82924e),(0x370b328b,0x9b20046cd1f05e09816e86965202),
   (0x370b324650133c,0x1d9720091260de09818a9a560602),(0x370b32463b,0x852264865260de0981768e9e5a0a),(0xb321d398c3746503c,0x639067e),(0x370b324650,0x2a662120e06),
   (0x370b324f5c27,0x801bcc729260de0981829aaa6616),(0x370b32465c,0x20079b1dfc63902260e2219e09819eae6a1a0e06),(0x370b3246,0x1f6c65118e484d020a12260e2229e0981a2b26e1e1a),(0x370b324f143c,0x7db0a1944639260c9818ea6b672221e),
   (0x370b323b,0x85518ce008d1214c865260e2249e0981aaba762606),(0x370b324f,0x20084d1dfc72306260e2259e0981aebe7a2a0a02),(0x370b3213,0x78b0274507651c8de26b09f8b838091022a260c981b206),(0x370b32,0x14205c7f718e408091060a122e32889e78c682260c981b6),
   (0x1e301b310a,0x7842a5),(0x311e301b,0x894b),(0x30311b,0x8945),(0x3031,0x897f),
   (0x370b,0x212ca),(0x370b,0x2),(0xc3107364534,0x6e718cc69f1bbc62b0a),(0xc311b1e0a073633,0x18cc6bd1ccc61d90)]
private def color10DB15 : BlockDB :=
  dbPush color10DB14 26 (color10Steps15.map Prod.fst)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
private theorem color10Check15 : (runRup color10DB14 26 #[] color10Steps15).isSome = true := by
  decide +kernel

private def color10Steps16 : List Step :=
  packedSteps 1728 [(0xc310736340e,0x1b9c6331a7c62b),(0x37311b39271f77460d5c61,0x2e7c6c716),(0x37311b1e0a3927261f77465e0d225c,0x20187cae918de80087ed),(0x37311b1e0a0739143c36,0x3802cc76d224d10b791d847db022c1b24286c5121a1c62b0e161e2bf4639),
   (0x1f340c350d,0xcf42bb),(0x341f0c350e,0xca4267),(0x340c1f35,0x206),(0x37313935,0x862be4262e),
   (0x370a464a5e5c238860,0x74189462f382a),(0x37311b0a07391f460d143b7727,0x2b0163036408c2926c478b8d361b247ed2164895),(0x37311b07391f460d3b77635f,0x2b06c320e48933a1b24859),(0x371e0a464a225e5c6088,0xa5c),
   (0x37311b1e0a07391477,0xd519bcbd126c4c290206185428d86c91fb4b085918ac895222e323a12),(0x37311e0a07391f4648143b5c6387,0x2f446372e349b130a4869),(0x37311b1e0a073914,0xac1b0c85f20e4280b10188952164a928f86c91fb4b062b363a421a),(0x37311b0a07391f460d133b,0x27cc47219c68c291026c489525c48591b247ed),
   (0x37311b1e0a39464a48135c5e5f,0x63b8c18dcc47219c7474a10),(0x37311b1e0a39464a4822133c5c5e,0x3e066f2b1cc2126c4c291602),(0x371e0a39133c60261224,0xf819bcc21),(0x37311b1e0a07395c602612,0x141b95186692ec4086375e1fb4b03862b524a4e562e12),
   (0x37311b1e0a07395c6026,0x607d31d54ac72b0c0988286c91fb4b04862b564e525a3216),(0x37311b1e0a07395c60,0x60169222630bb119a4ac3024c9b102661fb4b05862b5a52565e361a),(0x37311b391f460d4a22133c5c5f25,0xbab219c669336409326c4e87ed),(0x37311b1e0a39135f2671,0x637219c747),
   (0x37311b1e0a07395c,0x141b14c2f3084cd902060a1dfc686c91fb4b08862b665e626a4226),(0x3707391f464a138c2777,0x30246c5),(0x37311b1e0a0739,0x2b1c70b18dcb792c445008afd19a47e3062a2e2c1b2599b862b6a4a727a),(0x37311b1e0a071f,0x19a40c72c183da94a41d89ff19bca091b18b4919259c94d02),
   (0x37311b1e0a07,0x93519646bd1ccc6a3187462b0219bc91b18b4a0919259c94d067a),(0x37311b1e0a203a,0xcb1a35b3f082324d46591a8c66f246c62d2824649672536180873318ac61d7e),(0x37080e4a5f23,0x1b0641199c695),(0x372f1e0a08200e393c214a13125f,0x6c069465918dc6211a8fe0c2126c40861d86),
   (0xc1e0a08200e394a1226,0x7c1a8465f18dc621),(0x80e394a122575,0x7c1a7463b),(0xc311b0a08335b392113126025238a,0x70924cc201472b1a240957c9a021ccc823),(0x37311b1e0a201312,0x1b07a3032c70d0226c4283868727882318cc73318ac61d966e16),
   (0x37311b080e4a1311102388,0xf31c9c62f6c9a),(0x37311b1e0a2013,0x89b9c24198c605021a051cafdd02b0c1888729882318cc73318ac61d9e761e),(0x37311b1e0a20,0x270605050db0907815f1ac4ac7162bf463919440882318cc71e888733187462ba2aa26),(0x372f1b0a081f340e465b5d11234b,0x30193c6851a1c639194414d1d5469f82a6),
   (0x371b0a083436390e465b5d110f,0x301a141a91a1c6512b0c7091b6c69faa),(0x372f1b0a081f34390e465b264a11,0x9018a8147028aae58),(0x37310a081f390e71214a121461104c,0x22b4c217c22e418d9c044cc065922f4b9b092c96089dba),(0xc310a081f34390e4a14614b50,0x1a1468718e48cf044cc089d18cef869f92),
   (0x37310a081f34390e4a14614b,0x64f1a1c63919448d702c21a7c63396ba),(0xc3414638b3c,0x6851a1c639),(0x37311b1e0a390e5b264a,0xf4059465f7c0414081133006d43818637317449611889d18cf2869f9e901ec2),(0x37311b081f3971214914615f,0x28c8bf22f7188db),
   (0xc34360e14633c,0x28651),(0xc311b0a081f34390e4914616063,0x908a5233c0889d18cf5869faa),(0xc1e0a083436390e46261464,0x64f1a1c6512e34c0615),(0x37311b0a081f34390e49146361,0x60e1a7c633b2d6),
   (0x371b0a080e71465b3b11102360,0xb8198c14d24),(0x37311b1e0a390e5b26,0x27063f1a5408bd11c44637062e348eb120a1c6c698889d18cf9869fba903ade),(0x370823485f,0x27063f199c695e2),(0x311b0a081f71215b493b63620f,0xf01051c4489dee),
   (0x37311b1e0a390e5b49,0x8c93c2402ec0818488eb18546391c6db889df21a7c0f118cf1a43a9189b10a),(0x37311b1e0a390e5b3b4b,0xf08c9321854c5d05340f126c43961c889d18cfd869fca904aee02),(0x37311b1e0a390e5b3b,0x1a95f0f010518547091b6c90080f1582274633fa1a7f3a413bc9b9d89b11206),(0x37311b1e0a390e5b,0x31746392b0c0960280f126c459e889d18cff869fd29052f6),
   (0x37311b1e0a390e5d3c13,0xac32c6cc5d7e227463335dc69fd69056fa),(0x37311b1e0a390e5d3c,0x30193cc868719446390282227463335dc69fda905afe),(0x371b1f39213b1427,0x9b103c4b8d),(0x371b1f39475d3b2511,0xbb1d449b1)]
private def color10DB16 : BlockDB :=
  dbPush color10DB15 27 (color10Steps16.map Prod.fst)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
private theorem color10Check16 : (runRup color10DB15 27 #[] color10Steps16).isSome = true := by
  decide +kernel

private def color10Steps17 : List Step :=
  packedSteps 1792 [(0x371b0a081f390e5c474a5d3b25,0x1f06a51a2631e808d7b),(0x37311b1e0a390e4a1412,0x1f01050595694863702701618542839624889d18ccd771a7faa41a8d7b),(0x37311b1e0a390e4a14,0x18bdd09238bd11d44083819c06849625889d18ccd771a7fba41b8d7b),(0x37311b1e0a390e4a,0x25c408285961c089d18ccd771a7fca41ca68d7b1e),
   (0xc311b1e0a081f390e47493c26,0x119388c318dc89d35dc8db1a7c633f690),(0x37311b1e0a390e,0x63b3c8c2b0c09326c4088eb236c19c09889d18cc69f35de8bea40d7b7a),(0x371b36390d225b28,0x1f8c66918e4895),(0x372f1e0a081f390d4648223c27231362,0x273407551f4cf0b791d15c0d7b),
   (0x37311b1e0a392313,0x343d09079302cc08507e32c6c8951d1418b0d8d90701bbcd7735ed1ab87ed860a),(0x371b0a0834390d465b5014,0x1d84c068735ec895),(0x37311b1e0a39,0x637224f78ac714061f8cb1b021f6cafd0e2255c0b07ed1bbc48d77b6363640d7b8e),(0x37311b1f34133c28755f0d,0x19a40c72c3634d7b),
   (0x37311b1e0a,0x991a3469f0219bc91b183c62d2827fc919259c94d0636364258d7b),(0xc311e090e1f,0x76f18cc69f363650d77),(0x311e282520337321896407,0x841f346bd),(0x37311b1e1328252073214664714d,0x21072b1034e1101571cbc3d7027c75718acd7b0a),
   (0x37311b1e13122810250e73218971,0x841f240cb6c223fd0087571abc0a90618ac28d7b030cd770e),(0x37311b1e3a12100e7336,0x3a008280c31abc7571a3463335dc94d27fc62d18ac38d7b12),(0x37311b1e3a1210240e,0x6911ddff0086a318ac48d7b16),(0x311b250d73724a488a77,0xb4206487d),
   (0x37311b1e1328250d207335,0xb404f47e7840202a4406af1d5c0bf1ddcd771c747873318acd7b),(0x37311b1e1328250d20732172,0xb404f47e7840602a44071d1ccc7571abc62b35ecd7722),(0x372f1b0913122533735e21718a63,0x2b07cb1adfd07e704acd7b1d5c6af),(0x37311b1e131228250d2073218a,0x53d12b0a431adfd081921f6100871d1ccc7571abc62b35ecd772a06),
   (0x37311b1e131228250d207321,0x21f7d21098880c302a408286af35dcb873318acd7b),(0x37311b1e3c3a20,0x2100af21cd700df2003bc10b1e741099819a408487331c746a318acd7b35dcc89ff1a28246c62d246494d),(0x37311b1e3c3a,0x1f7d706693a2c183c7b5363650087891b18b4a09ff246494d35ecd7736),(0x371b390d464827138b,0x341f8c60718c467f),
   (0x371b093c3936344648278c645c78,0x7293414),(0x3709391f465e27138c77,0x3024817),(0x372f1e090d5e222627715b754b,0xa006ec12d),(0x311b1e395e22261371757387,0xa0072c88f),
   (0x37311b1e390d1f24271310715b75,0xa002648675c029c062c363e50d7b26c46c944121bbc7ed1ed4d771b847294e),(0x37311b1e3c0d1f2413,0xa011348675c068e70875f4021b2510487291b8450385be06ef1fb47b535dcb0d8f945235ecac726c4c211a),(0x37311b1e390d1f2427127789,0x3d016303647b35c1c547ed1ed4d772c363e5158d7b),(0x37311b1e3c0d1f24,0x27076d4405d47611f6d700b31b1cd83224e80088171a1c18ac730849b11bbc7ed1ed4d772c363c8a5168d7b),
   (0x37311b09390d1f22237761,0x2d07152034e1108171d147931d847db761803b46c7224cd8f1bbc7ed1ed4d77),(0x2f093c361f22778987,0x66920cc715),(0x37311b093c390d1f2223628928,0x60bab1e0c6a97e19a4639363c6ef35dc7ed),(0x37311b093c390d1f22237789,0x58f08e01c3205c0818d8f1bbc7ed1ed4d770a),
   (0x37311b1e3c0d1f77,0xa12ef46f18619a4093a0020e1bbc7ed1ed4d772c363cda51b8d7b12),(0x3109390d1f4823138b5c604d,0x1804346b31bbcd77),(0x37311b093c390d1f2223136225,0x601691e748008bab8e19a4093363c6ef35dc7ed),(0x37311b1e3c0d1f62,0x3d06c91fcd10e86cf1cec7291b8450f84a80086ef1fb47b535dcb0d8f421e1a1e51e8d7b0a),
   (0x37311b093c390d34464823786127,0x793f43e1cec7171b946e1144235dcd8f1a1cd7b),(0x37311b1e3c0d1f,0x2ec66866902061a1c4898b07ed1bbe50d7b35de08d8f4a),(0x375e5c237248600874,0x6a79c2f7fb0d7b),(0x37311b1e3c0d7828,0x6211f9d68086b71033646af1d5e606e18418e4ac33084d77521c762873318acd7b06),
   (0xc2f1b1e0939205e5c272661234876,0x1d5ed26064d1a64717188462b),(0x37311b09395c78276123484671,0x6e1028cd06e51ca4d7b),(0x37311b1e390d207827266123,0x1d5c4260087a9061f3cd771c765873318acd7b),(0x1b1e0920335e5c484672,0x7571098),
   (0x371b1e390d205c247563,0x811d6c82d18acd7b),(0x371b1e0939205e5c7827644846,0x729340618acd7b),(0x2f1e09205e5c782775645f0f72,0x67408b98),(0x37311b1e390d20782726241248,0x28c7f71ca40be06a3020480b0635dc71daa0a1ccc62b1884d7b),
   (0x37311b1e3c0d7861,0x11080b22147e51ca40815c981c946af020e1884ac71635dc71dae1ccc62b35eca8afd7622),(0x37311b1e390d202775242260,0x44202c8851f940815c35dc48729981c76c873318acd7b),(0x37311b1e3c0d7824,0x44202c82522146a3067c08729a0981abc2858ac735dc71db6f01ccc62b35ecc818afd7e2a),(0x2f1e09205e5c2726622322,0x6cfa098f0),
   (0x37311b1e3c0d78,0x381d6c42930a4686af1d5c087a906f00e2bf4c8d77861c76f873318acd7b3a),(0x37311b1e390d20772726237548,0x2807c903b46cf18261c770873318acd7b1d64d7721f47b3),(0x311e09390d20335e5c27262347,0x287cf1abcd77),(0x37311b1e390d2077272623,0xebc01808d771c772873318acd7b)]
private def color10DB17 : BlockDB :=
  dbPush color10DB16 28 (color10Steps17.map Prod.fst)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
private theorem color10Check17 : (runRup color10DB16 28 #[] color10Steps17).isSome = true := by
  decide +kernel

private def color10Steps18 : List Step :=
  packedSteps 1856 [(0x37311b1e3c0d27,0x811ecc87d1884ac7022bf65873318acd7b4a0e),(0x37311b093c390d5e5c77287548,0x19a47c9203460bbd363c7593084d7721f47b3),(0x371b1e093c3936205e5c772822,0x203466998),(0x311b390d5c7723487625464b,0x2020a40ed),
   (0x37311b390d5e5c7723134a4876257471,0xc47224c09f18022014d77),(0x37311b1e3c0d,0x1add68cdb1002b21884386af1d5c286392b0cc2112221ccc71d18ad78d7b35df88d8faa),(0xc090e21334a485c5e72,0x6b710e8),(0x37310939202128231213777145,0x9c20dc7c918840d71adc8051abc62b35ecd77),
   (0x37311b093921485c23137771464b,0x2021447c90584d77),(0x37311b1e3c5c28775e,0x27fc0707311c86736f4e008c29060a1d5c6af18afb8d7b35dfc8633363c38c212b0ee8639),(0x37311b39485c13714676255f,0x20027c867),(0x37311b09390e205c23121377714676,0x1bb481b07751a3c60086211d5cc290a1abc62b35ecd7718ccd8f),
   (0x37310e214a2377884c7573,0x6c20bc68f),(0x37311b09390e205c282312137771,0x1c1cdbd1802061230a4587571abc62b35ecd7718ccd8f),(0x37311b390e334a482313775d728875,0x130180ab18ccd8f),(0x37311b1e3c5c2877,0x2019546a502546210230a46b7e806161d5c6af18ace1b35ecd773864633363c98c212b0f48639),
   (0xc390e20485c12724676,0x2019546a50254621),(0x37311b1e3c5c28,0x1307e702ac08c291adcaba06e1840618e4ac330847571abc62b386cd7b35dce1918ccd8fda2e),(0x37311b09390e335c7275138c23,0x213f8130380ab30a4b86b7e81abcd771d5c633363cd7b),(0x37311b09390e205c272672751213,0xe020bc84f1a8fe008c991adfa06af35dc75718ac633363cd7b),
   (0x372f1b093921332772758b,0x1307e504dc8251d5c6af),(0x37311b093c390e205c277275,0x2b1c18286510235dc633363c62b35ecafd),(0x37311b1e3c5c72,0x2d064d1a67c0621021d5c6af18ace1b35ecd773864633363d08afdee12),(0x372f1e093c39205c277176,0x7172b1fc062135ecafd),
   (0x37311b09390e4a485c715075112313,0x2e30a4d0607c31b847471c9cd7718ccd8f),(0x372f1b093c39360e335c27717514,0xd0c3b1adc0a3203465135ec6af18cc729),(0x37311b093c390e4a485c2771751311,0x18ac72bf4729),(0x37311b09390e335c277175131223,0x181c1ce80ab34ac30a46e51addf06cf1cec7571abcd7718ccd8f1ca46e1),
   (0x37311b1e3c5c,0x88f7c6c1dd482f1f24d08371a8fe008186e10a121ca458afd2a1d5c6af18ace1b35ecd773864633363ce355a),(0x311b09390e334a5b08712712137387,0x1f01a31c34d77),(0x372f09390e4a08717527124b,0x7c06ec875),(0x371b093c39360e4808715014,0x20340a31944d7b),
   (0x2f09390e4a087175271223,0x7c1b3c73b),(0x37311b09390e205b7527261312,0x39b06a3f8020ae81abcd771d5c6bd18ccd8f18acd7b),(0x37311b093c390e205b7527,0x181670dc9d01c9cac7020a1ca4afde81abcd771d5c6bd18ccd8f18acd7b),(0x370e4a480823104c,0x1815b270d7b),
   (0x37311b093c390e205b75,0x1f04991cac080d7370c6392b0cc2106e81abcd771d5c6bd18ccd8f18acd7b),(0x37311b1e3c28,0x381c246a79c1cace1f20146e1f41884ded18e4ac33087a06af35dc7571af4633363c62b0238d4e1b35ece197e22),(0x37311b1e3c,0xad01c9cac71a18847292bf4081ba06bd261abc75718ac633386e08d8f38d4d7b35dce19),(0x37311b1e5b39,0x69f22548531c363cd7b35dce1902),
   (0x373b3a,0x259c94d),(0x37311b1e,0x408991ed47ed1bbc69f18ac188531c363c0828e1935ecd77),(0x37311b3b5c09,0xb9b35f4d8122648535402363c62b35ec70d7706),(0x37311d3b5c0a72,0x408591b25c0847207469f363c62b35ec70d770a),
   (0x371b1d3b1f1427,0x2d126c4b8d0e),(0x371d3b5c0a7148464a5e23,0x3644c291ef449c0d7b),(0x37311b3b5c0d8860,0x8c1ebc70fc42cace1d00d52f4418d9f26c408286c92165c084718ac70d770e35ec81d1216),(0x37313b0d075f63,0x2b08391b0c85f211c6c9216462b35ec70d771a),
   (0x37311b3b5c0d5f,0x8c224c7b3c4022f4438d9f26c428486c92165c084718ac70d771635ec81d1a1e),(0x37311b3b5c0d,0x8c21a470fc42cac29d0080d52f449b10e12367c8591b25c0847207462b35ec70d7722161e1a),(0x37313b0a71210860634d,0x2404148c9227462b35ec70d7726),(0x37311b3b5c124e,0xdd537641653c7c25c4e015823adc089d1e2618ac633223604d7b1c35dcd8f2a06),
   (0x37311b3b5c5f,0xc08ad22cc08bd136f4b8d25c4e015823adc089d222a18ac633263604d7b1c35dcd8f2e0a),(0x37311b3b5c12,0x23031f3765d0908bbc4300a0625c4e015823adc089d262e18ac6332a3604d7b1c35dcd8f320e02),(0x37311b3b5c,0x18bdd090bd11d440818b8d25c4e015823adc089d3604633122a2e32363c62b35ec70d7736),(0x37311b3b6011,0xbd126c4de937f47111c6ca57216c89d1a7c633543604d8f1eacd862b35ec70d773a02),
   (0x37311b3b6014494b4d,0x3004745889d1a7c633543604d8f1eace862b35ec70d773e06),(0x37311b3b6014494b,0xc08d7233cf00889d1a7c633543604d8f1eacf862b35ec70d77420a06),(0xc311b39340e2108710a6014490f61,0xc0de306d489d35dc62b),(0x37311b3b601449,0x283203cdefcc0220ec901889d1a7c633543604d8f1ead1862b35ec70d774a120e),
   (0x372f1d1f5b210871460a605d,0x2420ec8c7),(0x37311b3b60,0x1871b295c0889d1a7c633543604d8f1ead3862b35ec70d77521a),(0x37311b3b49,0x3022b48b33c2f449b137b4ddf37f48eb1c6c89d1a7c633543604d8f1ead4862b35ec70d77561e02),(0x37311b3b,0xf0dd5231485b20ec8d5231d60095089d1a7cd8118cc7ab2218ac70d8f5a35ecd7756)]
private def color10DB18 : BlockDB :=
  dbPush color10DB17 29 (color10Steps18.map Prod.fst)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
private theorem color10Check18 : (runRup color10DB17 29 #[] color10Steps18).isSome = true := by
  decide +kernel

private def color10Steps19 : List Step :=
  packedSteps 1920 [(0xc3c0a08460e343614,0xc064f37846871944639),(0x37311b0a084671214a1f5b,0x1a340e3235408d8d20fe706596c12216c83b231d607ab35ecd775e06),(0x37311b0a08461f475d343a,0x2404840e328183c62d1a3491935dc18287ed3634d7b),(0x37311d0a0846211f5c5d13396212,0x1d07950ea47313c8c35ddc0d7b),
   (0x37311b0a084671214a1f,0x2c94ac302316c1838d8d20fd607ed700a35ecd776a12),(0x2f1d0a0846214a3347,0x5820fc769),(0x37311b0a0846714a0e13391011,0x3724663242b1cafd1d1cac31a),(0xc2f1b1d082120485d13391075,0x2ae706a31cc462b),
   (0x37311b0a084671214a1339,0x921cac9b1f418840818709581ccdc028d777a18acd7b0e),(0x37311b0a084671214a13,0x1b00cb1c34a062d1a349190226fc1ccdc038d777e18acd7b12),(0x370a08464a480e104c,0x196671b090d7b),(0xa08464a0e3912754e,0x65f3c7c),
   (0xc0a08464814278b50,0x1a140a330),(0x37311b0a084671214a,0x6f4057c8a10a06a40865118e494d0efc581ccdc07862b2235ecd778e36),(0x37311b0a084671215b,0x90099032ca060f18b468d246471b361eacd8d18ac82335ecd77923a02),(0x37311b0a0846710e34123a,0x24037409928183c68d35de58e8f8d8d18acd7b),
   (0x37311b0a084671210e34,0x66bcc3c8c32316c088c33e363462b35de690829c0d7b06),(0xc0a08465c0e5e391262,0x66bcc3c8c),(0x37311b0a7121495c3313391061,0x1d016b219cd7b),(0x37311b0a084671210e1339,0x7272b1c90afd1d1cac306021b4d385883f35de99c0d7b120a),
   (0xc0a08465c0e5e122562,0x629cc3c8c),(0x37311b0a084671210e13,0x8a71a8dd016b02246ca062d246419587883f35deb9c0d7b1a12),(0x370a08465c0e5e6010,0x1836e1d090d7b),(0xc0a08465c14278b64,0x64fc430),
   (0x37311b0a084671210e,0x6fcac71a22e4184a7021944afd363c63925342883f1e35dee988a9c0d7b26),(0x37311b0a08467121,0x62b1da47ed02702a35ecd77be),(0xc311b1d0d47,0x18ac7691fb4d77),(0xc311b1d0a08460d,0x18ac7ab1ccdc008d77),
   (0x370a0846108773,0x241834659),(0x311b1d0a08460e713513122587331f5b,0x16d5f1607d71c34d77),(0x37311b0a084671,0x3c055409f7074021a8c1891b3a24d4a062d246494d363c6331235dde828d7bd2),(0xc311b1d0a0846721f35135e,0x7d7bc295cd770e),
   (0x37311b0a08461f35,0x1f5fa1c07eb022534d8f35dc48d7bda06),(0xc311b0a08460e723648,0x823e87018cc69f),(0xc311b1d0a08467236,0x2f082320fdc80869f18ccd771a),(0x37311b0a0846,0x3f069118ac28084878d7be6),
   (0x37311b0a450e20217247,0x23bc0f31a8c8d302d4621050cafd1944639253489bbc20fcd77ea92fc18acd7b),(0x370a0820485c1074,0xded741a8cd7b),(0x371b1d452021495d398b2673,0x621234c57918acd7b),(0x371b1d3c0a08450e202148495c5d39,0x6211b7c0b506022bf465118e48b1fc18acd7b),
   (0x37311b0a080e202172,0x2a42868d2818b491925340af0823e80efaa212fc18acd7b),(0x373c0a08450e2021485c3a,0xa90e1a34a062d246494dfc18acd7b),(0x371b1d3c0a08450e2021485c278b10,0xab83b1c60518bcded2b1c621234c4862b35ecafd02),(0x371b1d3c0a08450e202171485c,0x6211b7c0b5022bf465118e472306fc18acd7b),
   (0xc311b1d45205b398b260f,0x18846b102d462b),(0x37311b08450e2021485b39278b12,0x1f08412286706a3234c62135dc82318ac08d7b3b4cafdb6),(0x37311b08450e202171485b39,0xec7057cac702062bf465118e47233b4eebf082318acd7b),(0x373c450e20213a,0x6a302a491b1a34a062d246494dfc18acd7b),
   (0x37311b0a080e202148,0x1848ed31e02c232),(0x37311b0a080e20215b,0xb823bcdbd1a8c8d3188414312208c651fc2bf46391c8c881b18d883f35dced318acd7b02),(0x37311b0a450e2021278b475c1012,0x3308b9209dd06a3234c6212bf42b2883f35dced318acd7b),(0x37311b0a450e2021278b475c10,0x605b87406fcac7022bf43b3883f35dced318acd7b),
   (0x37311b0a080e2021,0x18846df02d4082838afd19446391c8c48bbf0ed3d24218acd7b),(0x37311b0a080e20,0x2534791363c6331a440862b35eced346),(0x37311b450e1f22,0x951d741971e4493518b49192534d8d363c63335eced3da),(0x371b1d450e21721325103389,0x3cc0a91d74d7b),
   (0xc311b08450e217213335b,0x3a089b208cd77),(0x37311b0a080e3a33,0x1cc40f3bc065c68d02025418d7b3b4c89d35dc29583862d2824679894d),(0xc0e1f7234,0x1a7cd8d),(0x37311b0a080e13,0xe822c483fbc0a3b4c1808d7b2274d77125e16),
   (0x371b1d0a08450e7233398b5c4875,0x643749c03cc8d302d4d7b),(0x372f1b1d0a08450e217233398b125c,0x192fd2300950220fef0d7b),(0x37311b0a450e1f8b5b4789,0xb820ac8e7203c83f3b4c38d7b2274d771e),(0x37311b0a080e,0x1a8731f00950220ffa0823062b1c21b2bf465118e438d8f161222748898d7b35dced3fe6e)]
private def color10DB19 : BlockDB :=
  dbPush color10DB18 30 (color10Steps19.map Prod.fst)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
private theorem color10Check19 : (runRup color10DB18 30 #[] color10Steps19).isSome = true := by
  decide +kernel

private def color10Steps20 : List Step :=
  packedSteps 1984 [(0xc1b1d3c0a08450d48335c7814,0x83d028f10639),(0x371b1d3c0a08450d20485c39,0x6891887d23340883021e7db87a518acd7b),(0x37311b0a08,0x28246494d02721ccc7a518ae786ef0a7a35ecd773b4ceff),(0x373c20743a,0x1a8c91b2818b49192534d7b),
   (0x370a48204a745c7210,0xcdb741a8cd7b),(0xc0a48204a5c39727612,0x2d06a51a246218c),(0x371b1d3c0a4845204a745c13,0xd002220c1872318acd7b0a),(0x37311b0a0d45,0x6211b7c0b5e00a20f47492bf710639021e7c387331e946e318ac6ef35dceff12b235eced3),
   (0x37311b0a0d3933140f745d75,0xc41ecc75b1807245ad8d7b3b4c0873318e4eff),(0x37311b0a0d393314200f7472,0xbf11894ac718840842e8d7b061b8ced31a1cccafd18e4eff),(0x3748465c0f7423,0x181894667),(0x37311b0a0d393314200f74,0x181fec7b31884ac702c41d2418d7722c235eced30e1cccafd18e4eff),
   (0x37311b0a0d393314200f,0x20b4621c42b1cb2b1a3c08d77c635eced3121cccafd18e4eff),(0x37311b0a0d3933142073,0x1a6462120b420b419b1d2710b2b35df28d7b161b8ced32a1cccafd18e4eff),(0x37311b0a0d39331420,0x7372018847b3c41d246e526741a8c081b38d7b1a1b8ced32e1cccafd18e4eff),(0x37311b0a0d3933147411,0x7b320c41b947371d24cd974122b1f48d7b1e1b8ced3321cccafd18e4eff),
   (0x37311b0d46395c271f747577,0x181eccb83360cd77d635eced3),(0x37311b0a0d3933147475,0x2274101d6c749c402da35ec986e33b4ce873318e4eff0a),(0x37311b0a0d39331474,0x607af217f10b9f8c020a35df78d7b3b4ca873318e4eff0e),(0x37311b0a0d393314,0x3801731bec804082d066c749c42cac084863935dceffe235ecb86e33b4d08733),
   (0x37074846394a5c13788c1f72,0x77fe010),(0x371d074846395c13782771,0x341d2479b),(0xc4846395c267220226276,0x67b200224621),(0x37311b070d463933137327,0x1fe4081731c7c2b804018e372bf4eff1b8cb2b35dfc8d7b1ccced3),
   (0x37311b0a0d393373,0x8c0424b4919a471f3818fc62f30a4ac3308408d773bffd8d7b42363c6e33b4d5873312),(0x37311b0a0d393328,0x6692d2471f8c31348673365d0e8ac33084d773bffe8d7b46363c6e33b4d687331602),(0x37311b0a0d393375125f,0x3e158cdb16121ecc6e35e1ccc18afd3bfce374afe35eced31a02),(0xc0a07484639335c74275d7560,0x1c91874),
   (0x37311b0a0d39335d75,0x336cac71a061ecc08f3535ed486e33b4d98733220e2bf4eff0a),(0x37311b0a48394a5c13742711,0x1d1ccd9742b1f40d7b2bf4eff),(0x37311b0a0d39335d,0x8b806c51dfc621062bf4eff38dd6808f3535ec6e33b4db87332a1612),(0x37311b0a0d3933,0x98c09100238dc58b87331b8dc8f3535eced35e),
   (0x371b1d3c070d48463936345c4a2713,0x2a1436cce3718acd7b),(0x37311b070d46393427,0x364608108b83360cb2b1a1c08eff3cd4d8f1eaced335dc6c918acd7b),(0x37311b0a0d39,0x8c2ec4b4919a46392b0cc21022c1eac62b0a363cd773bfdf8f3535eced36a),(0x37311b0d463a34,0x19a4b492c1eac60f363462b35dcf3535eced32464eff25349ff),
   (0x311d074846334a5c1f21,0x101b9c71f),(0x37311b0a0d8b,0x1ee5d230a432d24d773cd4d7b3b4c62d282464eff253473306760a),(0x311d3c07484628334a5c8c1f,0x407971f7466906),(0xc1d070d4846335c2035,0x101c7c79702fc6e3),
   (0x37074613334a8c73215e61,0x44053c7cb),(0x37311b4846134a5c735e62754e,0xe088f0376b0c4735dced310),(0x37311b0a0d,0x14b3844055c09f04f40a30184071f19a42a6838487331b8c6862d27fc91925347a28f3535ecd773b4ceff9e),(0x37311b0a335c468c213a4a,0xe088f02640dd8c0a35de786e71a349191944eff1e5ef008d7b1c7ced3a2),
   (0x37311b0a335c468c213a,0xb8223c0998c05ac0868d28a224646e71944eff1e5ef018d7b1c7ced3a6),(0x37311b0a5c46215e133949758973,0xc215e1a3c6d3b8223c82f3b4ceffaabc0a35ec1b1),(0x37311b0a5c46215e1339497589,0x1b4c61d0080dd35dced3bc0e35ec1b1),(0x311b0a71215c373313394961,0x1d2cf25),
   (0x37311b0a5c5e133911,0x6052b1ee1d0afd1d1f40ac33bfef058d7b),(0x37311b0a5c468c215e133962,0x35cc21741d2488f44380a02640dd1a763330d773bfc79bbc1a35eced3ba02),(0x37311b0a335c468c21,0x74261d2c8670a02161944797bc1c7cd7b3b4ceffbe1e),(0xc311d0a070e335c22,0x1f76f06911e5c633),
   (0x37311b0a335c8b3a,0x2e088f0266304571a34a30862d246494d3bfc7971b9ef071f0235eced3c626),(0x37311b0a5c215e46391362,0x3087e06a774223ce0099037469d1a8ccc35dced33bfef0a8d7b12),(0x37311b0a5c215e463913,0x72dd2e074b219c0af0b8d7b),(0x37311b0a335c46,0x749c418e40881b0a123bfef071f0e35eced3d232),
   (0x37311b0a335c,0xc4206c74919446391c8cf5f021b9c797bc1c7c48d7b3b4ceffd636),(0x37311b0a33,0x5c7300951f7470d1a449192534797363c93718cc6bd0235ecd773b4ceffda3a),(0x37311b0a,0x3604d8d18ac08fb78d7b),(0x37311b34,0xd079b1b8480d18e46692e6d98b06c91eacf355e3604d7d363462b35eceff5435dced302),
   (0x371b1d0907484a5c5e46713913,0x80d34441e6c6e1),(0x371b1d3c0907484a5c5e467139,0x4430dc7491ca463902),(0x372f1b330d485c1f46138b7461,0x1803e47b9),(0x37311b0d1f,0x1acc6080bab022d24a436218b49ff246494d062e6c6ef3bfcf3535ec6e35435dced31ccc71d0e12)]
private def color10DB20 : BlockDB :=
  dbPush color10DB19 31 (color10Steps20.map Prod.fst)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
private theorem color10Check20 : (runRup color10DB19 31 #[] color10Steps20).isSome = true := by
  decide +kernel

private def color10Steps21 : List Step :=
  packedSteps 2048 [(0x371b09330d4a2573468c214d,0x11072f04f471d),(0x37311b0d363a,0x178800988669290c7a5f618b49ff246494d3bfcf3535ec6e35435dced31ccc71d161a06),(0x371b1d3c0907484a5c5e3946,0x1210),(0x1b1d3c330d484a5c5e36452278728c,0x83d022f80669),
   (0x371b1d3c33484a5c5e2039452274137627,0xec336c75d2b1c0891884afd35ec723),(0x371b1d3c0907330d485c20363913,0x18848152b0cc210202dc1872335ec6b71e9479f0a1b8c71d),(0x373c090733484a5c5e203945742776,0x3b0cdb1d0cac7022462135ec6b72bf47f7),(0x37311b0d36,0x1a8c7a902d408387f718e41879f1e946b712163bfcf3535ec6e35435dced31ccc71d2e321e),
   (0x37311b0d,0x6b78202fc08887333cd4d7b5435dced33632),(0x37311b45,0x1ddc6913db46331adcd7b5435dced33a3602),(0x3709465c357225874a5e648c,0x6651008b10),(0x37311b5c3522,0x951f7c8330202bc407dd20249351a44d7b5435dced30a061ddcf90862d2464eff2534d8f),
   (0x37311b5c35,0x3a347571abc71f021ddcd7b5435dced346420e),(0x37311b5c,0xd07cd04e40c31a34f8718b4919253688a87571abc71f18cc08eff5435dced34a46120e),(0x37311b,0x38013302bd107ef02547dd202451f1c3469118b49192534777363c93718cc6bd0212164a544e3bfced335ecd77),(0x373133070e0935,0x21ec0a702940c51df45654018b460d1964605246469124d4f873b449ff2537f0d8f386cd7b2a7cd7702),
   (0x373133070e09,0x681abc6b71af463302386cd7b2a7cd7706),(0x373133070e,0x258c62d27fc94d207cd8f19e469118cc6bd18764008d7b2a7cd770a),(0x37310d0a2022363a,0x2a440e7246c62d2824646693e1ced127fc94d1874a9f35dc38d7b),(0x372f0d5b2236393c1325,0x19a46c1024c9b1),
   (0x373133070a1328,0x197f7012918846371d9c6692b0cc21021c0602fc286bd187640a9f35dc58d7b),(0xc311c33070d0a39262723,0x1e4c62118dc7f3dc1d9c7451af461d902a7cd77),(0x373133070a13,0xd803ac65904b4da518846371a8fe0ac702060a1c0e02fc486bd187640a9f35dc78d7b),(0x373133070a,0x34489f202d000ebdc197c6a104b462118dcac7062bf4639021c1202fc6bd187640d7b2a7cd772216),
   (0x311c330d205b2474604c,0x227d000d12a7cd77),(0x37313307225b39272449,0x17061102b4086a303ac8851e188650a9f2a0635ecac72bf470d77),(0x37313307225b2724757460,0x5c18440ad06221a8e50a9f35dcb828d7b),(0x37310d0920225b27262475744b,0x20ce3d18440ad2a7cd77321a8cd7b),
   (0x37313307225b39272474,0x5e52290725227c0d102062a188650a9f361235ecac72bf470d770a),(0x37313307225b392724,0x659d84002b69080b020e1884ac72e942a7ce8d7b162bf470d77),(0x37313307225b3927,0x481e4c7a918847f3dc1d9c745022bf4ca50a9f3e35ec6870d77),(0x3731330736225b39,0x48197c153188770b81291d9c66918e4ac330840870da50a9f35dd08d7b1e),
   (0x3731330736225b,0x4004040ef039c91b18b491919a4f873b449ff253408ea50a9f35dd18d7b22),(0x373133073622282413,0x17060d0445000df6803bc62d3e1c66924649eb268cfa50a9f35dd28d7b2602),(0x3731332814,0x706392534d77),(0x2f1c1e33070d0920225c2813238b25,0x841bc4703981f65a0815),
   (0x37313307225c28238b39,0xa01f646f903eda01531884ac3268c092a50a9f35dd58d7b3206),(0x37313307362228,0x96318b408186690e268c293a50a9f35dd68d7b3612),(0x311e330d09205c2739262347,0x7d939f4d77),(0xc311c330d095c27392623,0x188464df005f47a96802942a7cd77),
   (0x37313307225c2745,0x333c0d103ac0ad02066080b1fdc621942a7cac70235ed996908afd1c35dc9ff),(0x37313307272446475d,0x1c95210017902b578621942a7da918d7b2b1cafd1c35dc9ff),(0x373133073622,0x20488503ae9009a0186212b1c28afd1c27fc48998a50a9f35ddb8d7b4a),(0x311c3307092021,0x1a06af1adc6bd2a7cd77),
   (0x37313307,0x602fc0a5149a8d7b2a7cd7776),(0x37313322,0xa9128196460524649353e1ced12534d8f18cc89f18749d119b640d7ba82a7cd777a02),(0x373133,0x1a846571884637050c6512bf470b894d226ff00889f19b461d90a8274418d7b2a7cd777e),(0xc311c3421,0x274489d360469f2c2a7cd77363462b),
   (0x37311361245f89,0xd8212c1cd2a746c92744a9f1bbcd7718ccd8d18ac08d7b8606),(0x3731713912,0x36037b21e77008da51b946371b247b52bf468721646c53394a9d2744a9f1bbcd7718ccd8d068a18acd7b0a),(0x37317139,0x1206e51cdcac7022bf485933949d12a74a9f1bbcd7718ccd8d18ac28d7b8e0e),(0x37313a,0x2a440f5246c60f18b4a06692464ed127fc94d27447b52a74a9f1bbcd7718ccd8d18ac38d7b9212),
   (0x373112,0x1300fb0394da51db47a105446371b247b52bf4687142164186c53394a9d2744a9f1bbcd7718ccd8d129618acd7b1602),(0x2f1c220d4a39272611235b,0xdc1d147f3),(0x3731,0x4806bc0fb7434021f4cac7d00619fc77f141a1cafd1b14388593394287b51b24a9d27446ef18cc68d8d18ac78a9f9e35dcd7b),(0x371f110a2f,0x216c6331a7c6091eacd8d18f418735ec61902),
   (0x3707393c271d36300d505e8c,0x86d027409106),(0x3707393c2709301d71,0xc81ca47491fdcd1f0a),(0x1f0c32091e,0xc7425b),(0xc1f09342f0e,0x1dbc6331a7cd8d),
   (0x3707393c1d36345e5c64,0x81b027408f8016),(0x1f392f1d0d71138b2346485f,0x2004d442b1e847ab),(0x371f07393c2f1d36345e09,0x2b08631e0c0f9380230a472d1d94719308466918e474906802c1eac28d7b1e),(0x371f07393c2f1d36345e,0x1eac60918f408d7b22)]
private def color10DB21 : BlockDB :=
  dbPush color10DB20 32 (color10Steps21.map Prod.fst)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
private theorem color10Check21 : (runRup color10DB20 32 #[] color10Steps21).isSome = true := by
  decide +kernel

private def color10Steps22 : List Step :=
  packedSteps 2112 [(0x371f2f1d345d0d,0x18f47b51eacd7b26),(0x371f07393c2f1d3634,0x63932248d518f4586331a7c0818d7b2a),(0x1f0c321d33,0xcfc187),(0x371f07393c2f1d,0x6363408d7b32),
   (0x371f1e,0x261864d7b36),(0x371f07393c095d0e,0x3206e11dfc6391b54b86331a7cd8d0a35ecd1f3a0602),(0x371f393c300d4828,0x1c6409b19a46393834d1f2c363438f818d7b),(0x371f07393c095d,0x77f034c6871b1408821061235ecd1f420e0a),
   (0x371f07393c090d27,0x205c0d30b1c8013e1f6e00e8d8d1635ecd1f46120e02),(0x371f07393c090d,0x1b84ca00639383408b0d8d1a35ecd1f4a161206),(0x371f07393c09,0x32079b1b846391b55086331a7c08d8d1e35ecd1f4e1a16),(0x371f07393c0e,0x63932248d518cc69f1824d8d18f4886948d7b02),
   (0x371d07393c300a275071,0x1c8c661c81d24d1f56),(0x371f07393c8c,0x6c55214021f6ce0d18f428d1f262c3634a96888d7b06),(0x371f07393c,0x1984ddb1f8c082863d0e347ca8b8d7b5e26),(0x371f07390d4f23,0x370881221ce0c2921bc7bd2c20748538018f47ab021485922acd8d3235ed88a884702),
   (0x371f3b224a2f091c4f2489,0xd8221c7b7),(0x371f07390d8b4f,0xd8218c771dc0226c418b08538018f47ab021485922acd8d3a35eda8c88470a),(0x371f390d4a2f1c8b63244d,0xd821c47712c363463d3e6e35ec7ab36),(0x371f390d4a2f1c8b6324,0x3608331e0f70089b12c363463d427235ec7ab3a),
   (0x371f07390d8b,0xac1ebc8631e0ce0c291ef408d02881b20748538018f47ab021485922acd8d4635edd8f884716),(0x371f07390d4f,0xd823b4845dc1226c458b08538018f47ab021485922acd8d4a35ede9088471a),(0x371f07390d,0x74902951008188538018f47ab021484722acb0d8d4e35edf9188591e),(0x371f0739,0xd1f214db869f18240885922363548d7b824a),
   (0x2539110f38,0x77c25d),(0x2511393810,0x1a5c26d),(0x25113938,0x206),(0x11253938,0x2),
   (0x91d714f25393727,0x8f91a048911ca6589b1),(0x91d714d114f2539,0x23e468121bc8532b0c089b19a06),(0x253a2337,0x246ced1),(0x3a3b,0x245c967),
   (0x3a3c113813,0x844287),(0x11253a23,0x218e41890a06),(0x113a37,0x246494d0a),(0x1d714d11094f25,0x18e417f0a02060e16),
   (0x91d714d114f25,0x2),(0x91d714d4f3937233b,0x23e468121bc853ba),(0x91d714d114f393723,0x8f91a0473b1ca4ac302be),(0x112639243b,0xbd12e34971),
   (0x91d714d114f3937,0x2b1cac302060e),(0x2611383923,0x8fc1ef),(0x26110f2427,0xa3c17b),(0x11263839,0x96318e4086970e06),
   (0x91d714d114f39,0x20e1e),(0x1d714d09114f,0x46c639322a360222),(0x91d714d114f,0x2),(0x91d3720,0x34318acd79e2),
   (0x95d1d372f,0x34afad8d79e602),(0x95d1d3937,0x220d1f026606ea),(0x113938,0x1a5e),(0x95d1d1139,0x206),
   (0x38253a3c27,0x62417f),(0x38113a3c,0x2046c63952),(0x5d091d11,0x24e5a0a),(0x95d1d11,0x2),
   (0x3912382523,0x9bc255),(0x12383925,0xb5c69702),(0x12393825,0x2),(0x3812263923,0xb341f1),
   (0x12263839,0xb9c69702),(0x123938,0x20a),(0x95d1d39,0x2321a),(0x95d1d714d37,0x19a41312cc81a3412318a62012b183cd8d347fc8e8f89ff253506d35e5f862d1e02)]
private def color10DB22 : BlockDB :=
  dbPush color10DB21 33 (color10Steps22.map Prod.fst)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
private theorem color10Check22 : (runRup color10DB21 33 #[] color10Steps22).isSome = true := by
  decide +kernel

private def color10Steps23 : List Step :=
  packedSteps 2176 [(0x3a3c123813,0x7fc291),(0x123a38,0x218e4ca1862d),(0x9123a1f30367507714e0e,0x11719f46d51a3463318b506d02),(0x5d1d3c253713281f3075070d,0x3201a702dc6692c347cd8d4214d7941b4123),
   (0x95d1d,0x12061a7c0a2060f3634d1f421539489ff253506d35e42862d921632),(0x95d1d,0x2),(0x91e37,0x33518ad08941b4d79),(0x3938,0x2652),
   (0x38,0x4a1aa202),(0xb,0xd7902),(0x31,0x106d06),(0x93988604c713b,0x211d07738347c899214c590856e120a0602),
   (0x3911253c,0x932b0c9b10e),(0x9391125,0x8473dd4e0188990218946671a9c0bb26c479085761a120e0a),(0x93911713b,0x3837b48871edc8472077710771dbdf8d1f189c853226668b8d25c489085da7a1e0216120e),(0x90830,0x220d1f22121a),
   (0x939111c77,0x38070c715113c3c7dc205cb073b2b1c28ac306802a36347ab41dd08502e282261e161a),(0x939111c,0x2703ad0ddf707651d4f4008f1a1c08b073b2b1c38ac30a802e36347ab41dd08506e6862a1e221a),(0x9391177,0x201d4c61f0276b080d1e7c8171cec7172b1c48ac30e803236347ab41dd0850aea8a2e02261e22),(0x93911,0x6e1023c687020612803636347ab41dd0850eee8e322a2226),
   (0x9393b25,0xd0703180c0a5189c8812230a4ded22449b12c2264853803a36347ab207484741dd08512f292362e262a),(0x9393b,0x3608ed21bc845189c6572e3497102214c8992c803e36347ab41dd08516f6963a06322a2e),(0x93925,0x8f1bc470319a463922449b12c804236347ab41dd0851afa9a3e022e3632),(0x939284d,0x9c0434863035c08c210e1cb463919a4b0d8d41dd0851efe9e4206363a32),
   (0x93928,0x8f1b8480d195c0866918e4b20128d8d1ead0774214890afa246120a06363e3a),(0x9391c,0xd8205c15b1a1fe062321d473b195cb20138d8d1ead0774214990afa64a160e0a02423e3a),(0x93913,0x607023c09d1b860148d8d1ead0774214a90afaa4e1206023e4642),(0x9394d,0xe00d9056c875805636347ab205c2879f41dcb90af061a1d085ae5216024a4642),
   (0x939,0x2b085f067c62707fb2237d008753027480d1e7c8171a1c182838688a007ab41dcc90af5a3635085b2564a4e46),(0x9711c,0x8f1c140b138188c16d03fc7df04c46691eac76f41dcd1f5e36349ff183d085b65a28f62537e862dea024a524e),(0x9712f,0x1191bd40cd181ba416d03fc0b719a47ab1dbd077623637e894d27fc62d183d085ba5eee06024e5652),(0x9714d,0x26c0cd02dc0fd046468d027462904ad98d8dfe253462d183d085be62f20a0602525a56),
   (0x971,0x43c08fc81c140b102140b719a4b1d80a201829a8d8d42fc94d27fc62d183d085c266f60e5e565a),(0x91d,0x32010f02c408502de20d1f19a47ab2c803dd40860f18b49ff2537e90bf123635085c66e5e625a),(0x9,0x26e66),(0x1e,0x6196202),
   (0x3971132f34,0x8d518cc6091eac63d363462b026e66066a),(0x33,0x4214273066a6e0a),(0x20,0x62b7202),(0x35,0xd8d027606),
   (0x5c,0x63d16767a0a),(0x397113,0x1c8c677347c490af16821a7a0e0a),(0x39143c,0x6651eac753378466118e50af82120e061a860a7e1e),(0x871143b281c,0x237463318247ab189cd1f120a1e0e8222),
   (0x8710e124c4e108b4a,0x18d7c6c1824633128626),(0x8711412504c4e1048,0xb4fd00a39c121a8e),(0x39711b2f,0x1811323ac0883b23148c7237506f42bc60918cc8950e12961e2a162e1a8e),(0x39711b,0x23ac65319940863322550af12169a221e96261a),
   (0x3971,0x29326c46332e347ab12347c0858690af32269e221e96),(0x39,0x1f8c506879f2254677347c7ab3dd4090afa222262e363a9a2a9e),(0x3b,0x10bf02),(0x11,0x10c5aa06),
   (0x14,0x94dae0a),(0x27,0x9ffb20e),(0x26,0x62d120a),(0x76,0x60f46b6160e),
   (0x62,0x69b561ab612),(0x89,0x67d0a0206),(0xe,0x68d4a1a2202),(0x21,0x2c564e52c602),
   (0x2f,0x7ab624e5606),(0x8c,0x669561e2a06),(0x1c,0xd1f6ace06),(0x4d,0xfd12225ada2a0206)]
private def color10DB23 : BlockDB :=
  dbPush color10DB22 34 (color10Steps23.map Prod.fst)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
private theorem color10Check23 : (runRup color10DB22 34 #[] color10Steps23).isSome = true := by
  decide +kernel

private def color10Steps24 : List Step :=
  packedSteps 2240 [(0x45,0xb7162e72de22060a),(0x47,0xcd76222ae2321a0e),(0x4a,0x14942166a220a),(0x8,0x6771ae2820a),
   (0x77,0x705320282ee2606),(0x4f,0x10f421e0672f27a862a0a),(0x0,0xd31282264e0206)]
private def color10DB24 : BlockDB :=
  dbPush color10DB23 35 (color10Steps24.map Prod.fst)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
private theorem color10Check24 : (runRup color10DB23 35 #[] color10Steps24).isSome = true := by
  decide +kernel

private theorem color10Impossible {g : Short} (hf : GraphFacts g 10 4 4 10)
    (hl : ColorLabels g 10) : False := by
  have h0 := color_DB_sound (by decide +kernel : 3 ≤ 10) hf hl color10Inputs color10InputOK
  have h1 := runRup_bucket_sound (satVal 10 g) color10Steps1 color10DB0 12 h0 color10Check1
  have h2 := runRup_bucket_sound (satVal 10 g) color10Steps2 color10DB1 13 h1 color10Check2
  have h3 := runRup_bucket_sound (satVal 10 g) color10Steps3 color10DB2 14 h2 color10Check3
  have h4 := runRup_bucket_sound (satVal 10 g) color10Steps4 color10DB3 15 h3 color10Check4
  have h5 := runRup_bucket_sound (satVal 10 g) color10Steps5 color10DB4 16 h4 color10Check5
  have h6 := runRup_bucket_sound (satVal 10 g) color10Steps6 color10DB5 17 h5 color10Check6
  have h7 := runRup_bucket_sound (satVal 10 g) color10Steps7 color10DB6 18 h6 color10Check7
  have h8 := runRup_bucket_sound (satVal 10 g) color10Steps8 color10DB7 19 h7 color10Check8
  have h9 := runRup_bucket_sound (satVal 10 g) color10Steps9 color10DB8 20 h8 color10Check9
  have h10 := runRup_bucket_sound (satVal 10 g) color10Steps10 color10DB9 21 h9 color10Check10
  have h11 := runRup_bucket_sound (satVal 10 g) color10Steps11 color10DB10 22 h10 color10Check11
  have h12 := runRup_bucket_sound (satVal 10 g) color10Steps12 color10DB11 23 h11 color10Check12
  have h13 := runRup_bucket_sound (satVal 10 g) color10Steps13 color10DB12 24 h12 color10Check13
  have h14 := runRup_bucket_sound (satVal 10 g) color10Steps14 color10DB13 25 h13 color10Check14
  have h15 := runRup_bucket_sound (satVal 10 g) color10Steps15 color10DB14 26 h14 color10Check15
  have h16 := runRup_bucket_sound (satVal 10 g) color10Steps16 color10DB15 27 h15 color10Check16
  have h17 := runRup_bucket_sound (satVal 10 g) color10Steps17 color10DB16 28 h16 color10Check17
  have h18 := runRup_bucket_sound (satVal 10 g) color10Steps18 color10DB17 29 h17 color10Check18
  have h19 := runRup_bucket_sound (satVal 10 g) color10Steps19 color10DB18 30 h18 color10Check19
  have h20 := runRup_bucket_sound (satVal 10 g) color10Steps20 color10DB19 31 h19 color10Check20
  have h21 := runRup_bucket_sound (satVal 10 g) color10Steps21 color10DB20 32 h20 color10Check21
  have h22 := runRup_bucket_sound (satVal 10 g) color10Steps22 color10DB21 33 h21 color10Check22
  have h23 := runRup_bucket_sound (satVal 10 g) color10Steps23 color10DB22 34 h22 color10Check23
  have h24 := runRup_bucket_sound (satVal 10 g) color10Steps24 color10DB23 35 h23 color10Check24
  have hm : ([] : Clause) ∈ color10DB24 35 := by decide +kernel
  have h := h24 _ [] hm
  simpa [clauseTrue] using h

private def UnitIndependent (F : Finset (Space 7)) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, dist x y ≠ 1

private lemma independent_color {F : Finset (Space 7)} (h : UnitIndependent F) :
    SubColorable F 1 :=
  ⟨fun _ => 0, fun x y hd => (h x x.prop y y.prop hd).elim⟩

private lemma triangle_or_small {F : Finset (Space 7)}
    (h : ¬ ∃ T ⊆ F, T.card = 3 ∧ UnitClique T) :
    ∀ T ⊆ F, UnitClique T → T.card ≤ 2 := by
  intro T hT ht
  by_contra! hc
  obtain ⟨U,hU,hUc⟩ := Finset.exists_subset_card_eq (show 3 ≤ T.card by omega)
  exact h ⟨U,hU.trans hT,hUc,fun x hx y hy => ht x (hU hx) y (hU hy)⟩

private lemma independent_pair {F : Finset (Space 7)} (h : ¬ UnitClique F) :
    ∃ x ∈ F, ∃ y ∈ F, x ≠ y ∧ dist x y ≠ 1 := by
  unfold UnitClique at h
  push Not at h
  exact h

private lemma independent_three_insert {x y z : Space 7}
    (hxy : dist x y ≠ 1) (hxz : dist x z ≠ 1) (hyz : dist y z ≠ 1) :
    UnitIndependent {x,y,z} := by
  intro a ha b hb
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first | exact hxy | exact hxz | exact hyz | rwa [_root_.dist_comm] | simp

private lemma triangle_free_six {F : Finset (Space 7)}
    (hF : 6 ≤ F.card) (htri : ∀ T ⊆ F, UnitClique T → T.card ≤ 2) :
    ∃ I ⊆ F, I.card = 3 ∧ UnitIndependent I := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < F.card by omega)
  let N := F.filter (fun y => dist x y = 1)
  have hN : N ⊆ F := Finset.filter_subset _ _
  have hxN : x ∉ N := by simp [N]
  have hs : insert x N ⊆ F := Finset.insert_subset hx hN
  by_cases hnc : 3 ≤ N.card
  · obtain ⟨I,hI,hIc⟩ := Finset.exists_subset_card_eq hnc
    refine ⟨I,hI.trans hN,hIc,?_⟩
    intro y hy z hz hd
    have hxy := (Finset.mem_filter.mp (hI hy)).2
    have hxz := (Finset.mem_filter.mp (hI hz)).2
    have hne : y ≠ z := by rintro rfl; simp at hd
    have hKc : ({x,y,z} : Finset (Space 7)).card = 3 :=
      Finset.card_eq_three.mpr ⟨x,y,z,by rintro rfl; simp at hxy,by rintro rfl; simp at hxz,hne,rfl⟩
    have hK : ({x,y,z} : Finset (Space 7)) ⊆ F := by simp [Finset.insert_subset_iff,hx,hN (hI hy),hN (hI hz)]
    have hcl : UnitClique {x,y,z} := by
      intro a ha b hb hab
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first | exact (hab rfl).elim | exact hxy | exact hxz | exact hd | rwa [_root_.dist_comm]
    have := htri _ hK hcl
    omega
  · let R := F \ insert x N
    have hRc : 3 ≤ R.card := by
      dsimp [R]
      rw [Finset.card_sdiff_of_subset hs,Finset.card_insert_of_notMem hxN]
      omega
    have hR : R ⊆ F := Finset.sdiff_subset
    have hnc : ¬ UnitClique R := fun h => (by omega : ¬ R.card ≤ 2) (htri R hR h)
    obtain ⟨a,ha,b,hb,hab,hd⟩ := independent_pair hnc
    have hax := (Finset.mem_sdiff.mp ha).2
    have hbx := (Finset.mem_sdiff.mp hb).2
    have hxa : x ≠ a := fun e => hax (by simp [e])
    have hxb : x ≠ b := fun e => hbx (by simp [e])
    have hda : dist x a ≠ 1 := fun h => hax (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hR ha,h⟩))
    have hdb : dist x b ≠ 1 := fun h => hbx (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hR hb,h⟩))
    exact ⟨{x,a,b},by simp [Finset.insert_subset_iff,hx,hR ha,hR hb],
      Finset.card_eq_three.mpr ⟨x,a,b,hxa,hxb,hab,rfl⟩,
      independent_three_insert hda hdb hd⟩

private lemma independent_three_large {F : Finset (Space 7)} (hF : 9 ≤ F.card)
    (hcl : ∀ T ⊆ F, UnitClique T → T.card ≤ 3) :
    ∃ I ⊆ F, I.card = 3 ∧ UnitIndependent I := by
  classical
  by_contra! hno
  have hbound (x : Space 7) (hx : x ∈ F) :
      F.card ≤ (F.filter (fun y => dist x y = 1)).card + 4 := by
    let N := F.filter (fun y => dist x y = 1)
    let R := F \ insert x N
    have hN : N ⊆ F := Finset.filter_subset _ _
    have hxN : x ∉ N := by simp [N]
    have hs : insert x N ⊆ F := Finset.insert_subset hx hN
    have hR : R ⊆ F := Finset.sdiff_subset
    have hRc : R.card ≤ 3 := by
      apply hcl R hR
      intro a ha b hb hab
      by_contra hd
      have hax := (Finset.mem_sdiff.mp ha).2
      have hbx := (Finset.mem_sdiff.mp hb).2
      have hxa : x ≠ a := fun e => hax (by simp [e])
      have hxb : x ≠ b := fun e => hbx (by simp [e])
      have hda : dist x a ≠ 1 := fun h => hax (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hR ha,h⟩))
      have hdb : dist x b ≠ 1 := fun h => hbx (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hR hb,h⟩))
      exact hno {x,a,b} (by simp [Finset.insert_subset_iff,hx,hR ha,hR hb])
        (Finset.card_eq_three.mpr ⟨x,a,b,hxa,hxb,hab,rfl⟩) (independent_three_insert hda hdb hd)
    dsimp [R] at hRc
    rw [Finset.card_sdiff_of_subset hs,Finset.card_insert_of_notMem hxN] at hRc
    change F.card ≤ N.card + 4
    omega
  have hu (x : Space 7) (hx : x ∈ F) :
      (F.filter (fun y => dist x y = 1)).card ≤ 5 := by
    let N := F.filter (fun y => dist x y = 1)
    have hN : N ⊆ F := Finset.filter_subset _ _
    by_contra! hn
    have htri (T : Finset (Space 7)) (hT : T ⊆ N) (ht : UnitClique T) : T.card ≤ 2 := by
      have hXT : x ∉ T := fun he => by simpa [N] using hT he
      have hset : insert x T ⊆ F := Finset.insert_subset hx (hT.trans hN)
      have hclt : UnitClique (insert x T) := by
        rw [← Finset.singleton_union]
        exact unitClique_union (by simp [UnitClique]) ht
          (fun a ha b hb => (Finset.mem_singleton.mp ha).symm ▸ (Finset.mem_filter.mp (hT hb)).2)
      have hh := hcl _ hset hclt
      rw [Finset.card_insert_of_notMem hXT] at hh
      omega
    obtain ⟨I,hI,hIc,hIs⟩ := triangle_free_six (show 6 ≤ N.card from hn) htri
    exact hno I (hI.trans hN) hIc hIs
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < F.card by omega)
  have h9 : F.card = 9 := by have := hbound a ha; have := hu a ha; omega
  have he (a : F) : (UnitGraph F).degree a = 5 := by
    rw [unitGraph_degree]
    have := hbound a a.prop
    have := hu a a.prop
    omega
  have hsum := (UnitGraph F).sum_degrees_eq_twice_card_edges
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_coe,smul_eq_mul,h9] at hsum
  omega

private lemma ordered_coloring_labels {F I T : Finset (Space 7)} {n : Nat}
    (hn : F.card = n) (hI : I ⊆ F) (hT : T ⊆ F \ I)
    (hIc : I.card = 3) (hTc : T.card = 3) (hInd : 9 ≤ n → UnitIndependent I) (hTri : UnitClique T) :
    ∃ e : Fin n ≃ F, ColorLabels (diameterShort e) n := by
  classical
  let B := (F \ I) \ T
  let m := B.card
  have hm : 3 + (m + 3) = n := by
    have hcard := Finset.card_sdiff_of_subset hT
    have hdiff := Finset.card_sdiff_of_subset hI
    have hTle := Finset.card_le_card hT
    have hIle := Finset.card_le_card hI
    change B.card = _ at hcard
    dsimp [m]
    omega
  let count (x : T) : Nat := ∑ y : I, (decide (dist x.val y.val ≠ 1)).toNat
  obtain ⟨a0,ha0⟩ := ordered_labels count
  let a : Fin 3 ≃ T := (finCongr (by simp [hTc])).trans a0
  have ha : Monotone (fun j : Fin 3 => count (a j)) := by
    intro i j hij
    apply ha0
    exact hij
  let f (x : Space 7) : Nat :=
    (decide (dist (a 0).val x = 1)).toNat +
      2 * (decide (dist (a 1).val x = 1)).toNat +
      4 * (decide (dist (a 2).val x = 1)).toNat
  obtain ⟨b,hb⟩ := ordered_labels (fun x : B => f x.val)
  obtain ⟨c,hc⟩ := ordered_labels (fun x : I => f x.val)
  let b' : Fin m ≃ B := (finCongr (by simp [m])).trans b
  let c' : Fin 3 ≃ I := (finCongr (by simp [hIc])).trans c
  have hb' : Monotone (fun j : Fin m => f (b' j).val) := by
    intro i j hij
    apply hb
    exact hij
  have hc' : Monotone (fun j : Fin 3 => f (c' j).val) := by
    intro i j hij
    apply hc
    exact hij
  have hTF : T ⊆ F := hT.trans Finset.sdiff_subset
  have hBF : B ⊆ F := Finset.sdiff_subset.trans Finset.sdiff_subset
  let pieces : T ⊕ (B ⊕ I) → F := fun x => match x with
    | .inl t => ⟨t.val,hTF t.prop⟩
    | .inr (.inl b) => ⟨b.val,hBF b.prop⟩
    | .inr (.inr i) => ⟨i.val,hI i.prop⟩
  have hinj : Function.Injective pieces := by
    intro x y h
    have hval := congrArg Subtype.val h
    rcases x with t | (b | i) <;> rcases y with t' | (b' | i')
    all_goals simp only [pieces] at hval
    · exact congrArg Sum.inl (Subtype.ext hval)
    · exact ((Finset.mem_sdiff.mp b'.prop).2 (hval ▸ t.prop)).elim
    · exact ((Finset.mem_sdiff.mp (hT t.prop)).2 (hval.symm ▸ i'.prop)).elim
    · exact ((Finset.mem_sdiff.mp b.prop).2 (hval.symm ▸ t'.prop)).elim
    · exact congrArg (fun x => Sum.inr (Sum.inl x)) (Subtype.ext hval)
    · exact ((Finset.mem_sdiff.mp (Finset.mem_sdiff.mp b.prop).1).2 (hval.symm ▸ i'.prop)).elim
    · exact ((Finset.mem_sdiff.mp (hT t'.prop)).2 (hval ▸ i.prop)).elim
    · exact ((Finset.mem_sdiff.mp (Finset.mem_sdiff.mp b'.prop).1).2 (hval ▸ i.prop)).elim
    · exact congrArg (fun x => Sum.inr (Sum.inr x)) (Subtype.ext hval)
  have hsurj : Function.Surjective pieces := by
    intro x
    by_cases hx : x.val ∈ I
    · exact ⟨Sum.inr (Sum.inr ⟨x.val,hx⟩),rfl⟩
    by_cases ht : x.val ∈ T
    · exact ⟨Sum.inl ⟨x.val,ht⟩,rfl⟩
    · exact ⟨Sum.inr (Sum.inl ⟨x.val,Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨x.prop,hx⟩,ht⟩⟩),rfl⟩
  let split : Fin 3 ⊕ (Fin m ⊕ Fin 3) ≃ Fin n :=
    ((Equiv.sumCongr (Equiv.refl (Fin 3)) finSumFinEquiv).trans finSumFinEquiv).trans (finCongr hm)
  let e : Fin n ≃ F :=
    split.symm.trans ((a.sumCongr (b'.sumCongr c')).trans (Equiv.ofBijective pieces ⟨hinj,hsurj⟩))
  have hfirst (j : Fin 3) : (e (split (.inl j))).val = (a j).val := by
    simp only [e,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.sumCongr_apply,Sum.map_inl,Sum.map_inr]
    rfl
  have hmid (j : Fin m) : (e (split (.inr (.inl j)))).val = (b' j).val := by
    simp only [e,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.sumCongr_apply,Sum.map_inl,Sum.map_inr]
    rfl
  have hlast (j : Fin 3) : (e (split (.inr (.inr j)))).val = (c' j).val := by
    simp only [e,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.sumCongr_apply,Sum.map_inl,Sum.map_inr]
    rfl
  have hval1 (j : Fin 3) : (split (.inl j)).val = j.val := rfl
  have hval2 (j : Fin m) : (split (.inr (.inl j))).val = 3 + j.val := by rfl
  have hval3 (j : Fin 3) : (split (.inr (.inr j))).val = 3 + (m + j.val) := by rfl
  have he1 (i : Nat) (hi : i < 3) : (e ⟨i,by omega⟩).val = (a ⟨i,hi⟩).val := by
    rw [← hfirst ⟨i,hi⟩]
    congr
  have he2 (i : Nat) (hi : 3 ≤ i) (hi' : i < n - 3) :
      (e ⟨i,by omega⟩).val = (b' ⟨i-3,by omega⟩).val := by
    rw [← hmid ⟨i-3,by omega⟩]
    apply congrArg (fun j : Fin n => (e j).val)
    apply Fin.ext
    rw [hval2]
    change i = 3 + (i-3)
    omega
  have he3 (i : Nat) (hi : n - 3 ≤ i) (hi' : i < n) :
      (e ⟨i,hi'⟩).val = (c' ⟨i-(n-3),by omega⟩).val := by
    rw [← hlast ⟨i-(n-3),by omega⟩]
    apply congrArg (fun j : Fin n => (e j).val)
    apply Fin.ext
    rw [hval3]
    change i = 3 + (m + (i - (n-3)))
    omega
  have hrow (i : Nat) (hi : i < n) : rowCode (diameterShort e) i = f (e ⟨i,hi⟩).val := by
    have hterm (j : Nat) (hj : j < 3) :
        (!diameterShort e j i) = decide (dist (a ⟨j,hj⟩).val (e ⟨i,hi⟩).val = 1) := by
      rw [diameterShort,dif_pos (by omega : j < n),dif_pos hi,he1 j hj,decide_not,Bool.not_not]
    unfold rowCode f
    rw [hterm 0 (by decide +kernel),hterm 1 (by decide +kernel),hterm 2 (by decide +kernel)]
    rfl
  refine ⟨e,⟨?_,?_,?_,?_⟩⟩
  · intro _ i j hij hj
    rw [diameterShort, dif_pos (by omega : i < n),dif_pos (by omega : j < n),
      he1 i (by omega),he1 j hj]
    apply decide_eq_false_iff_not.mpr
    apply not_not_intro
    apply hTri _ (a ⟨i,by omega⟩).prop _ (a ⟨j,hj⟩).prop
    intro h
    have hh : i = j := congrArg Fin.val (a.injective (Subtype.ext h))
    omega
  · intro h9 i j hi hij hj
    rw [diameterShort, dif_pos (by omega : i < n),dif_pos hj,he3 i hi (by omega),
      he3 j (by omega) hj,decide_eq_true_eq]
    exact hInd h9 _ (c' _).prop _ (c' _).prop
  · intro _ x y hx hxy hy hside
    rw [hrow x (hxy.trans hy),hrow y hy]
    rcases hside with hside | hside
    · rw [he2 x hx (by omega),he2 y (by omega) hside]
      exact hb' (by change x-3 ≤ y-3; omega)
    · rw [he3 x hside (hxy.trans hy),he3 y (by omega) hy]
      exact hc' (by change x-(n-3) ≤ y-(n-3); omega)
  · intro hn9 i j hij hj
    have hcount (z : Nat) (hz : z < 3) :
        crossCount (diameterShort e) n z = count (a ⟨z,hz⟩) := by
      unfold crossCount count
      apply Fintype.sum_equiv c' _ _
      intro k
      rw [diameterShort,dif_pos (by omega : z < n),
        dif_pos (by have := k.isLt; omega : n - 3 + k.val < n),he1 z hz,
        he3 (n-3+k.val) (by omega) (by have := k.isLt; omega)]
      congr 3
      exact congrArg (fun u : Fin 3 => dist (a ⟨z,hz⟩).val (c' u).val)
        (Fin.ext (by change n - 3 + k.val - (n - 3) = k.val; omega))
    rw [hcount i (hij.trans hj),hcount j hj]
    exact ha (show (⟨i,hij.trans hj⟩ : Fin 3) ≤ ⟨j,hj⟩ from hij.le)


private theorem four_color_bound : FourColorBound := by
  intro P hP hcl
  by_contra hno
  obtain ⟨Q,hQ,hQn,hQdel⟩ := exists_minimal_noncolorable P 4 hno
  have hcrit : IsCrit Q 5 := ⟨by omega,hQn,hQdel⟩
  have hQc := (Finset.card_le_card hQ).trans hP
  have hQcl (T : Finset (Space 7)) (hT : T ⊆ Q) : UnitClique T → T.card ≤ 3 :=
    hcl T (hT.trans hQ)
  have facts {n : Nat} (hn : Q.card = n) (e : Fin n ≃ Q) :
      GraphFacts (diameterShort e) n 4 4 10 := by
    apply diameter_graph_facts e _ _ (fun x hx => crit_deg_ge (by omega : 2 ≤ 5) hcrit x hx) hQn
    · intro K hK hKc hk
      have := hQcl K hK hk
      omega
    · intro K hK hKc _
      have hh := Finset.card_le_card hK
      omega
  have h9 : 9 ≤ Q.card := by
    by_contra! hs
    have hlo := crit_card_ge hcrit
    have hcases : Q.card = 5 ∨ Q.card = 6 ∨ (Q.card = 7 ∨ Q.card = 8) := by omega
    rcases hcases with hn | hn | hn
    · exact color5Impossible (facts hn ((finCongr hn.symm).trans Q.equivFin.symm))
        (emptyColorLabels (by decide +kernel))
    · exact color6Impossible (facts hn ((finCongr hn.symm).trans Q.equivFin.symm))
        (emptyColorLabels (by decide +kernel))
    · have hT : ∃ T ⊆ Q, T.card = 3 ∧ UnitClique T := by
        by_contra hT
        exact hQn (subColorable_le (by omega)
          (triangle_free_nine (by omega) (triangle_or_small hT)))
      obtain ⟨T,hT,hTc,hTri⟩ := hT
      have hcard : 3 ≤ (Q \ T).card := by
        rw [Finset.card_sdiff_of_subset hT]
        omega
      obtain ⟨I,hI,hIc⟩ := Finset.exists_subset_card_eq hcard
      have hTI : T ⊆ Q \ I := by
        intro x hx
        exact Finset.mem_sdiff.mpr ⟨hT hx,fun h => (Finset.mem_sdiff.mp (hI h)).2 hx⟩
      have hlabel {n : Nat} (hn : Q.card = n) :
          ∃ g : Short, GraphFacts g n 4 4 10 ∧ ColorLabels g n := by
        obtain ⟨e,hl⟩ := ordered_coloring_labels hn (hI.trans Finset.sdiff_subset) hTI hIc hTc
          (fun h => (by omega : False).elim) hTri
        exact ⟨diameterShort e,facts hn e,hl⟩
      rcases hn with hn | hn
      · obtain ⟨g,hf,hl⟩ := hlabel hn
        exact color7Impossible hf hl
      · obtain ⟨g,hf,hl⟩ := hlabel hn
        exact color8Impossible hf hl
  obtain ⟨I,hI,hIc,hInd⟩ := independent_three_large h9 hQcl
  have hT : ∃ T ⊆ Q \ I, T.card = 3 ∧ UnitClique T := by
    by_contra hnT
    have hc : SubColorable (Q \ I) 3 :=
      triangle_free_nine (by rw [Finset.card_sdiff_of_subset hI,hIc]; omega) (triangle_or_small hnT)
    exact hQn (subColorable_join (Finset.union_sdiff_of_subset hI) (independent_color hInd) hc)
  obtain ⟨T,hT,hTc,hTri⟩ := hT
  have label {n : Nat} (hn : Q.card = n) :
      ∃ g : Short, GraphFacts g n 4 4 10 ∧ ColorLabels g n := by
    obtain ⟨e,hl⟩ := ordered_coloring_labels hn hI hT hIc hTc (fun _ => hInd) hTri
    exact ⟨diameterShort e,facts hn e,hl⟩
  have hn : Q.card = 9 ∨ Q.card = 10 := by omega
  rcases hn with hn | hn
  · obtain ⟨g,hf,hl⟩ := label hn
    exact color9Impossible hf hl
  · obtain ⟨g,hf,hl⟩ := label hn
    exact color10Impossible hf hl

end OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3

theorem OMA.solution : OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1.H3 := by
  classical
  intro r X I hX hI S _ hs l hl he
  obtain ⟨a, b, c, d, e, f, g, h, i, j, k, m, n, p, q, u⟩ := hX
  exact OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3.finish_profiles OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3.four_color_bound
    ⟨a, b, c, d, e, f, g, h, i, j, k, m, n, p, q, u⟩ hI S hs l hl he
