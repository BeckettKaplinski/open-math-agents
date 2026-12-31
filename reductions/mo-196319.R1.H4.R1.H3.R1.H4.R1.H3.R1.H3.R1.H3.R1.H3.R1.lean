import OMAReductions.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of mo-196319.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H3 (residual exact Gallai-plus-one
boundary case, 5 <= d <= 8, 1/3 <= r^2 < 1/2, |X| = 2d + 3) into three standalone components:
- H1: Obtuse spherical 4-colorability in dimension 3 (1/4 <= r^2 < 1/2).
- H2: Gallai decomposition theorem for k-vertex-critical unit-distance graphs on at most
      2k - 2 vertices in 9-dimensional Euclidean space.
- H3: Residual boundary case for 6 <= d <= 8 with no K_{d-2} * C_5 subgraph.

The reduction main theorem proves:
1. Pure linear-algebra Cone-Polarity of the 7-vertex 4-critical graph M(K_3) spanning a
   4-dimensional lifted subspace (cubic symmetry identity 3*s^3 - 3*s + 1 = 0).
2. Elimination of K_{d-3} * M(K_3) for all 5 <= d <= 8 via Cone-Polar Join Saturation.
3. Zero-trigonometry spherical 3D obstructions (no K_{2,3}, diamond linear identity, no Graph 1,
   no Moser spindle) plus kernel-checked finite classification of 7-vertex 4-critical graphs.
4. Complete proof of the d = 5 case (|X| = 13 on S^4(r)).
-/

namespace OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1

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

private lemma subColorable_image_of_isom {d1 d2 : ℕ} {F : Finset (Space d1)} {k : ℕ}
    (φ : Space d1 → Space d2)
    (hdist : ∀ x ∈ F, ∀ y ∈ F, dist (φ x) (φ y) = dist x y)
    (hcol : SubColorable F k) :
    SubColorable (F.image φ) k := by
  rcases hcol with ⟨c, hc⟩
  have hmem : ∀ z : F.image φ, ∃ x ∈ F, φ x = z.1 := fun z => Finset.mem_image.mp z.2
  refine ⟨fun z => c ⟨Classical.choose (hmem z), (Classical.choose_spec (hmem z)).1⟩, ?_⟩
  intro u v hd
  set x1 := Classical.choose (hmem u)
  set x2 := Classical.choose (hmem v)
  have hx1 := Classical.choose_spec (hmem u)
  have hx2 := Classical.choose_spec (hmem v)
  have hd' : dist x1 x2 = 1 := by
    rw [← hdist x1 hx1.1 x2 hx2.1, hx1.2, hx2.2]
    exact hd
  exact hc ⟨x1, hx1.1⟩ ⟨x2, hx2.1⟩ hd'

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
        have huNx : u.1 ∈ Nx := Finset.mem_filter.mpr ⟨u.2, by rw [dist_comm, ← hvx]; exact hd⟩
        rw [← heq]
        exact Finset.mem_image_of_mem _ (Finset.mem_attach Nx ⟨u.1, huNx⟩)
      · simp only [dif_neg hux, dif_neg hvx]
        exact hc' ⟨u.1, Finset.mem_erase.mpr ⟨hux, u.2⟩⟩ ⟨v.1, Finset.mem_erase.mpr ⟨hvx, v.2⟩⟩ hd
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      exact subColorable_of_card_le (by simp)

private lemma crit_join_split {d : ℕ} {F A B : Finset (Space d)} {k : ℕ}
    (hF : IsCrit F k) (hA_ne : A.Nonempty) (hB_ne : B.Nonempty)
    (hdisj : Disjoint A B) (hU : A ∪ B = F) (hjoin : ∀ a ∈ A, ∀ b ∈ B, dist a b = 1) :
    ∃ kA kB : ℕ, kA + kB = k ∧ IsCrit A kA ∧ IsCrit B kB := by
  have hA_ss : A ⊂ F := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hU ▸ Finset.subset_union_left, ?_⟩
    intro hEq
    obtain ⟨b, hb⟩ := hB_ne
    have hbA : b ∈ A := hEq ▸ (hU ▸ Finset.mem_union_right A hb)
    exact Finset.disjoint_left.mp hdisj hbA hb
  have hB_ss : B ⊂ F := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hU ▸ Finset.subset_union_right, ?_⟩
    intro hEq
    obtain ⟨a, ha⟩ := hA_ne
    have haB : a ∈ B := hEq ▸ (hU ▸ Finset.mem_union_left B ha)
    exact Finset.disjoint_left.mp hdisj ha haB
  have hA_ex : ∃ m : ℕ, SubColorable A m := ⟨k - 1, hF.2.2 A hA_ss⟩
  have hB_ex : ∃ m : ℕ, SubColorable B m := ⟨k - 1, hF.2.2 B hB_ss⟩
  let kA : ℕ := Nat.find hA_ex
  let kB : ℕ := Nat.find hB_ex
  have hkA_col : SubColorable A kA := Nat.find_spec hA_ex
  have hkB_col : SubColorable B kB := Nat.find_spec hB_ex
  have hkA_pos : 1 ≤ kA := by
    by_contra h0
    have hz : kA = 0 := by omega
    rw [hz] at hkA_col
    rcases hkA_col with ⟨c, _⟩
    obtain ⟨a, ha⟩ := hA_ne
    exact Fin.elim0 (c ⟨a, ha⟩)
  have hkB_pos : 1 ≤ kB := by
    by_contra h0
    have hz : kB = 0 := by omega
    rw [hz] at hkB_col
    rcases hkB_col with ⟨c, _⟩
    obtain ⟨b, hb⟩ := hB_ne
    exact Fin.elim0 (c ⟨b, hb⟩)
  have hkA_not : ¬ SubColorable A (kA - 1) := Nat.find_min hA_ex (by omega)
  have hkB_not : ¬ SubColorable B (kB - 1) := Nat.find_min hB_ex (by omega)
  have hsum_ge : k ≤ kA + kB := by
    by_contra hlt
    exact hF.2.1 (subColorable_le (by omega) (subColorable_join hU hkA_col hkB_col))
  have hA_crit : ∀ A' ⊂ A, SubColorable A' (kA - 1) := by
    intro A' hA'ss
    have hAB'_ss : A' ∪ B ⊂ F := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨hU ▸ Finset.union_subset_union_left hA'ss.subset, ?_⟩
      intro hEq
      obtain ⟨x, hxA, hxnot⟩ := Finset.exists_of_ssubset hA'ss
      have hxU : x ∈ A' ∪ B := hEq.symm ▸ (hU ▸ Finset.mem_union_left B hxA)
      rcases Finset.mem_union.mp hxU with h1 | h2
      · exact hxnot h1
      · exact Finset.disjoint_left.mp hdisj hxA h2
    obtain ⟨c, hc⟩ := hF.2.2 (A' ∪ B) hAB'_ss
    let cA' : A' → Fin (k - 1) := fun x => c ⟨x.1, Finset.mem_union_left B x.2⟩
    let cB' : B → Fin (k - 1) := fun x => c ⟨x.1, Finset.mem_union_right A' x.2⟩
    have hcA' : ∀ x y : A', dist x.1 y.1 = 1 → cA' x ≠ cA' y :=
      fun x y hd => hc ⟨x.1, Finset.mem_union_left B x.2⟩ ⟨y.1, Finset.mem_union_left B y.2⟩ hd
    have hcB' : ∀ x y : B, dist x.1 y.1 = 1 → cB' x ≠ cB' y :=
      fun x y hd => hc ⟨x.1, Finset.mem_union_right A' x.2⟩ ⟨y.1, Finset.mem_union_right A' y.2⟩ hd
    let SA : Finset (Fin (k - 1)) := Finset.univ.image cA'
    let SB : Finset (Fin (k - 1)) := Finset.univ.image cB'
    have hdisjS : Disjoint SA SB := by
      rw [Finset.disjoint_left]
      intro col h1 h2
      rcases Finset.mem_image.mp h1 with ⟨x, -, hx⟩
      rcases Finset.mem_image.mp h2 with ⟨y, -, hy⟩
      exact hc ⟨x.1, Finset.mem_union_left B x.2⟩ ⟨y.1, Finset.mem_union_right A' y.2⟩
        (hjoin x.1 (hA'ss.subset x.2) y.1 y.2) (hx.trans hy.symm)
    have hcardU : SA.card + SB.card ≤ k - 1 := by
      rw [← Finset.card_union_of_disjoint hdisjS]
      have := Finset.card_le_univ (SA ∪ SB)
      simpa using this
    have hB_ge : kB ≤ SB.card := by
      by_contra hlt
      exact Nat.find_min hB_ex (by omega : SB.card < kB) (subColorable_of_image_card cB' hcB')
    exact subColorable_le (by dsimp only [SA, SB, kA, kB] at hcardU hB_ge hsum_ge ⊢; omega)
      (subColorable_of_image_card cA' hcA')
  have hB_crit : ∀ B' ⊂ B, SubColorable B' (kB - 1) := by
    intro B' hB'ss
    have hA_B'_ss : A ∪ B' ⊂ F := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨hU ▸ Finset.union_subset_union_right hB'ss.subset, ?_⟩
      intro hEq
      obtain ⟨x, hxB, hxnot⟩ := Finset.exists_of_ssubset hB'ss
      have hxU : x ∈ A ∪ B' := hEq.symm ▸ (hU ▸ Finset.mem_union_right A hxB)
      rcases Finset.mem_union.mp hxU with h1 | h2
      · exact Finset.disjoint_left.mp hdisj h1 hxB
      · exact hxnot h2
    obtain ⟨c, hc⟩ := hF.2.2 (A ∪ B') hA_B'_ss
    let cA' : A → Fin (k - 1) := fun x => c ⟨x.1, Finset.mem_union_left B' x.2⟩
    let cB' : B' → Fin (k - 1) := fun x => c ⟨x.1, Finset.mem_union_right A x.2⟩
    have hcA' : ∀ x y : A, dist x.1 y.1 = 1 → cA' x ≠ cA' y :=
      fun x y hd => hc ⟨x.1, Finset.mem_union_left B' x.2⟩ ⟨y.1, Finset.mem_union_left B' y.2⟩ hd
    have hcB' : ∀ x y : B', dist x.1 y.1 = 1 → cB' x ≠ cB' y :=
      fun x y hd => hc ⟨x.1, Finset.mem_union_right A x.2⟩ ⟨y.1, Finset.mem_union_right A y.2⟩ hd
    let SA : Finset (Fin (k - 1)) := Finset.univ.image cA'
    let SB : Finset (Fin (k - 1)) := Finset.univ.image cB'
    have hdisjS : Disjoint SA SB := by
      rw [Finset.disjoint_left]
      intro col h1 h2
      rcases Finset.mem_image.mp h1 with ⟨x, -, hx⟩
      rcases Finset.mem_image.mp h2 with ⟨y, -, hy⟩
      exact hc ⟨x.1, Finset.mem_union_left B' x.2⟩ ⟨y.1, Finset.mem_union_right A y.2⟩
        (hjoin x.1 x.2 y.1 (hB'ss.subset y.2)) (hx.trans hy.symm)
    have hcardU : SA.card + SB.card ≤ k - 1 := by
      rw [← Finset.card_union_of_disjoint hdisjS]
      have := Finset.card_le_univ (SA ∪ SB)
      simpa using this
    have hA_ge : kA ≤ SA.card := by
      by_contra hlt
      exact Nat.find_min hA_ex (by omega : SA.card < kA) (subColorable_of_image_card cA' hcA')
    exact subColorable_le (by dsimp only [SA, SB, kA, kB] at hcardU hA_ge hsum_ge ⊢; omega)
      (subColorable_of_image_card cB' hcB')
  have hsum_le : kA + kB ≤ k := by
    obtain ⟨a0, ha0⟩ := hA_ne
    have hcolA' : SubColorable (A.erase a0) (kA - 1) := hA_crit (A.erase a0) (Finset.erase_ssubset ha0)
    have hcolB : SubColorable B kB := hkB_col
    by_contra hgt
    have hcard_er : (A.erase a0 ∪ B) ⊂ F := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨hU ▸ Finset.union_subset_union_left (Finset.erase_subset a0 A), ?_⟩
      intro hEq
      have haU : a0 ∈ A.erase a0 ∪ B := hEq.symm ▸ (hU ▸ Finset.mem_union_left B ha0)
      rcases Finset.mem_union.mp haU with h1 | h2
      · exact (Finset.mem_erase.mp h1).1 rfl
      · exact Finset.disjoint_left.mp hdisj ha0 h2
    obtain ⟨c, hc⟩ := hF.2.2 (A.erase a0 ∪ B) hcard_er
    let cA' : A.erase a0 → Fin (k - 1) := fun x => c ⟨x.1, Finset.mem_union_left B x.2⟩
    let cB' : B → Fin (k - 1) := fun x => c ⟨x.1, Finset.mem_union_right (A.erase a0) x.2⟩
    have hcA' : ∀ x y : A.erase a0, dist x.1 y.1 = 1 → cA' x ≠ cA' y :=
      fun x y hd => hc ⟨x.1, Finset.mem_union_left B x.2⟩ ⟨y.1, Finset.mem_union_left B y.2⟩ hd
    have hcB' : ∀ x y : B, dist x.1 y.1 = 1 → cB' x ≠ cB' y :=
      fun x y hd => hc ⟨x.1, Finset.mem_union_right (A.erase a0) x.2⟩ ⟨y.1, Finset.mem_union_right (A.erase a0) y.2⟩ hd
    let SA : Finset (Fin (k - 1)) := Finset.univ.image cA'
    let SB : Finset (Fin (k - 1)) := Finset.univ.image cB'
    have hdisjS : Disjoint SA SB := by
      rw [Finset.disjoint_left]
      intro col h1 h2
      rcases Finset.mem_image.mp h1 with ⟨x, -, hx⟩
      rcases Finset.mem_image.mp h2 with ⟨y, -, hy⟩
      exact hc ⟨x.1, Finset.mem_union_left B x.2⟩ ⟨y.1, Finset.mem_union_right (A.erase a0) y.2⟩
        (hjoin x.1 (Finset.mem_of_mem_erase x.2) y.1 y.2) (hx.trans hy.symm)
    have hcardU : SA.card + SB.card ≤ k - 1 := by
      rw [← Finset.card_union_of_disjoint hdisjS]
      have := Finset.card_le_univ (SA ∪ SB)
      simpa using this
    have hB_ge : kB ≤ SB.card := by
      by_contra hlt
      exact Nat.find_min hB_ex (by omega : SB.card < kB) (subColorable_of_image_card cB' hcB')
    have hA'_col : SubColorable (A.erase a0) (kA - 2) :=
      subColorable_le (by dsimp only [SA, SB, kA, kB] at hcardU hB_ge hgt ⊢; omega)
        (subColorable_of_image_card cA' hcA')
    have hsing : SubColorable ({a0} : Finset (Space d)) 1 := subColorable_of_card_le (by simp)
    have hUA : ({a0} : Finset (Space d)) ∪ A.erase a0 = A := by
      rw [Finset.singleton_union, Finset.insert_erase ha0]
    exact hkA_not (subColorable_le (by omega) (subColorable_join hUA hsing hA'_col))
  exact ⟨kA, kB, by omega, ⟨hkA_pos, hkA_not, hA_crit⟩, ⟨hkB_pos, hkB_not, hB_crit⟩⟩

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

private lemma sphere2_deg_le_two {r2 : ℝ} {X : Finset (Space 2)}
    (hr2 : 0 < r2) (hnorm : ∀ x ∈ X, ‖x‖ ^ 2 = r2) :
    ∀ x ∈ X, (X.filter (fun y => dist x y = 1)).card ≤ 2 := by
  intro x hx
  by_contra hgt
  have hge3 : 3 ≤ (X.filter (fun y => dist x y = 1)).card := by omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hge3
  obtain ⟨y1, y2, y3, h12, h13, h23, hSeq⟩ := Finset.card_eq_three.mp hScard
  have hy1 : y1 ∈ X ∧ dist x y1 = 1 := Finset.mem_filter.mp (hSsub (hSeq ▸ by simp))
  have hy2 : y2 ∈ X ∧ dist x y2 = 1 := Finset.mem_filter.mp (hSsub (hSeq ▸ by simp))
  have hy3 : y3 ∈ X ∧ dist x y3 = 1 := Finset.mem_filter.mp (hSsub (hSeq ▸ by simp))
  have hinner : ∀ y ∈ X, dist x y = 1 → x 0 * y 0 + x 1 * y 1 = r2 - (1 : ℝ) / 2 := by
    intro y hy hd
    have h1 : ‖x - y‖ ^ 2 = 1 := by rw [← dist_eq_norm, hd]; norm_num
    have h2 := norm_sub_sq_real x y
    rw [hnorm x hx, hnorm y hy, space2_inner] at h2
    linarith
  have hcross_sq : ∀ y ∈ X, dist x y = 1 → (x 0 * y 1 - x 1 * y 0) ^ 2 = r2 - (1 : ℝ) / 4 := by
    intro y hy hd
    have hxsq : (x 0) ^ 2 + (x 1) ^ 2 = r2 := by rw [← space2_norm_sq, hnorm x hx]
    have hysq : (y 0) ^ 2 + (y 1) ^ 2 = r2 := by rw [← space2_norm_sq, hnorm y hy]
    have hin := hinner y hy hd
    have hlag :
        (x 0 * y 0 + x 1 * y 1) ^ 2 + (x 0 * y 1 - x 1 * y 0) ^ 2 =
        ((x 0) ^ 2 + (x 1) ^ 2) * ((y 0) ^ 2 + (y 1) ^ 2) := by ring
    rw [hxsq, hysq, hin] at hlag
    linarith
  have huniq : ∀ y ∈ X, ∀ z ∈ X, dist x y = 1 → dist x z = 1 →
      x 0 * y 1 - x 1 * y 0 = x 0 * z 1 - x 1 * z 0 → y = z := by
    intro y hy z hz hdy hdz hceq
    have h1 := hinner y hy hdy
    have h2 := hinner z hz hdz
    have hxsq : (x 0) ^ 2 + (x 1) ^ 2 = r2 := by rw [← space2_norm_sq, hnorm x hx]
    have hd0 : ((x 0) ^ 2 + (x 1) ^ 2) * (y 0 - z 0) = 0 := by
      have hid :
          ((x 0) ^ 2 + (x 1) ^ 2) * (y 0 - z 0) =
          x 0 * ((x 0 * y 0 + x 1 * y 1) - (x 0 * z 0 + x 1 * z 1)) -
          x 1 * ((x 0 * y 1 - x 1 * y 0) - (x 0 * z 1 - x 1 * z 0)) := by ring
      rw [hid, h1, h2, hceq]; ring
    have hd1 : ((x 0) ^ 2 + (x 1) ^ 2) * (y 1 - z 1) = 0 := by
      have hid :
          ((x 0) ^ 2 + (x 1) ^ 2) * (y 1 - z 1) =
          x 1 * ((x 0 * y 0 + x 1 * y 1) - (x 0 * z 0 + x 1 * z 1)) +
          x 0 * ((x 0 * y 1 - x 1 * y 0) - (x 0 * z 1 - x 1 * z 0)) := by ring
      rw [hid, h1, h2, hceq]; ring
    rw [hxsq] at hd0 hd1
    have h0 : y 0 = z 0 := by have := (mul_eq_zero.mp hd0).resolve_left hr2.ne'; linarith
    have h1' : y 1 = z 1 := by have := (mul_eq_zero.mp hd1).resolve_left hr2.ne'; linarith
    ext i; fin_cases i
    · exact h0
    · exact h1'
  let s1 := x 0 * y1 1 - x 1 * y1 0
  let s2 := x 0 * y2 1 - x 1 * y2 0
  let s3 := x 0 * y3 1 - x 1 * y3 0
  have hs1 : s1 ^ 2 = r2 - (1 : ℝ) / 4 := hcross_sq y1 hy1.1 hy1.2
  have hs2 : s2 ^ 2 = r2 - (1 : ℝ) / 4 := hcross_sq y2 hy2.1 hy2.2
  have hs3 : s3 ^ 2 = r2 - (1 : ℝ) / 4 := hcross_sq y3 hy3.1 hy3.2
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hs1.trans hs2.symm) with heq12 | hneg12
  · exact h12 (huniq y1 hy1.1 y2 hy2.1 hy1.2 hy2.2 heq12)
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hs1.trans hs3.symm) with heq13 | hneg13
    · exact h13 (huniq y1 hy1.1 y3 hy3.1 hy1.2 hy3.2 heq13)
    · exact h23 (huniq y2 hy2.1 y3 hy3.1 hy2.2 hy3.2 (by linarith))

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

-- Helper: three consecutive lifted vectors of an induced unit 5-cycle are linearly independent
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
  -- v1 and v4 cannot be adjacent, else {v0, v1, v4} is a triangle K_3 strictly inside B, contradicting IsCrit B 3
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
  -- v1 has degree 2, one neighbor is v0, let the other be v2
  have hv0_N1 : v0 ∈ B.filter (fun y => dist v1 y = 1) :=
    Finset.mem_filter.mpr ⟨hv0, by rw [dist_comm]; exact hv1_m.2⟩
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
  -- v4 has degree 2, one neighbor is v0, let the other be v3
  have hv0_N4 : v0 ∈ B.filter (fun y => dist v4 y = 1) :=
    Finset.mem_filter.mpr ⟨hv0, by rw [dist_comm]; exact hv4_m.2⟩
  have hN4_er : ((B.filter (fun y => dist v4 y = 1)).erase v0).card = 1 := by
    rw [Finset.card_erase_of_mem hv0_N4, hdeg2 v4 hv4_m.1]
  obtain ⟨v3, hv3_eq⟩ := Finset.card_eq_one.mp hN4_er
  have hv3_er : v3 ∈ (B.filter (fun y => dist v4 y = 1)).erase v0 := hv3_eq ▸ Finset.mem_singleton_self v3
  have hv30 : v3 ≠ v0 := (Finset.mem_erase.mp hv3_er).1
  have hv3_m : v3 ∈ B ∧ dist v4 v3 = 1 := Finset.mem_filter.mp (Finset.mem_erase.mp hv3_er).2
  have hv34 : v3 ≠ v4 := by intro h; rw [h] at hv3_m; simp at hv3_m
  have hv31 : v3 ≠ v1 := fun h => hv14_nadj (by rw [dist_comm, ← h]; exact hv3_m.2)
  have hv03_nadj : dist v0 v3 ≠ 1 := by
    intro hd03
    have hm : v3 ∈ ({v1, v4} : Finset (Space d)) := hN0 ▸ Finset.mem_filter.mpr ⟨hv3_m.1, hd03⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h
    · exact hv31 h
    · exact hv34 h
  -- Check v3 ≠ v2: if v3 = v2, then {v0, v1, v2, v4} is a 4-cycle C_4 (2-colorable), and the 5th vertex has deg 2 into C_4? Wait: v0,v1,v4 already used all 2 neighbors!
  have hv32 : v3 ≠ v2 := by
    intro hEq
    subst hEq
    -- v0 has neighbors v1,v4; v1 has neighbors v0,v3; v4 has neighbors v0,v3; v3 has neighbors v1,v4 -> component of size 4!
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
        hN0 ▸ Finset.mem_filter.mpr ⟨hwB, by rw [dist_comm]; exact hdwu⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwN0
      rcases hwN0 with rfl | rfl <;> exact hwnot (by simp)
    · rw [h] at hdwu
      have hwN1 : w ∈ (B.filter (fun y => dist v1 y = 1)).erase v0 :=
        Finset.mem_erase.mpr ⟨fun h' => hwnot (h' ▸ by simp),
          Finset.mem_filter.mpr ⟨hwB, by rw [dist_comm]; exact hdwu⟩⟩
      rw [hv2_eq, Finset.mem_singleton] at hwN1
      exact hwnot (hwN1 ▸ by simp)
    · rw [h] at hdwu
      have hN3_sub : ({v1, v4} : Finset (Space d)) ⊆ B.filter (fun y => dist v3 y = 1) := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hv1_m.1, by rw [dist_comm]; exact hv2_m.2⟩
        · exact Finset.mem_filter.mpr ⟨hv4_m.1, by rw [dist_comm]; exact hv3_m.2⟩
      have hN3_eq : ({v1, v4} : Finset (Space d)) = B.filter (fun y => dist v3 y = 1) :=
        Finset.eq_of_subset_of_card_le hN3_sub (by rw [Finset.card_pair hv14, hdeg2 v3 hv3_m.1])
      have hwN3 : w ∈ ({v1, v4} : Finset (Space d)) :=
        hN3_eq.symm ▸ Finset.mem_filter.mpr ⟨hwB, by rw [dist_comm]; exact hdwu⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwN3
      rcases hwN3 with rfl | rfl <;> exact hwnot (by simp)
    · rw [h] at hdwu
      have hwN4 : w ∈ (B.filter (fun y => dist v4 y = 1)).erase v0 :=
        Finset.mem_erase.mpr ⟨fun h' => hwnot (h' ▸ by simp),
          Finset.mem_filter.mpr ⟨hwB, by rw [dist_comm]; exact hdwu⟩⟩
      rw [hv3_eq, Finset.mem_singleton] at hwN4
      exact hwnot (hwN4 ▸ by simp)
  -- Now v0, v1, v2, v3, v4 are 5 distinct elements of B, so they equal B!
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
  -- Check dist v2 v3 = 1: v2 has deg 2, one neighbor is v1; can't be v0 (hv02_nadj), can't be v4 (else v1,v2,v4? wait: v4's neighbors are v0 and v3!)
  have hv24_nadj : dist v2 v4 ≠ 1 := by
    intro hd24
    have hm : v2 ∈ (B.filter (fun y => dist v4 y = 1)).erase v0 :=
      Finset.mem_erase.mpr ⟨hv20, Finset.mem_filter.mpr ⟨hv2_m.1, by rw [dist_comm]; exact hd24⟩⟩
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
      Finset.mem_filter.mpr ⟨hv1_m.1, by rw [dist_comm]; exact hv2_m.2⟩
    have hN2_er : ((B.filter (fun y => dist v2 y = 1)).erase v1).card = 1 := by
      rw [Finset.card_erase_of_mem hv1_N2, hdeg2 v2 hv2_m.1]
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hN2_er
    have hw_er : w ∈ (B.filter (fun y => dist v2 y = 1)).erase v1 := hw_eq ▸ Finset.mem_singleton_self w
    have hw1 : w ≠ v1 := (Finset.mem_erase.mp hw_er).1
    have hw_m : w ∈ B ∧ dist v2 w = 1 := Finset.mem_filter.mp (Finset.mem_erase.mp hw_er).2
    have hw_in : w ∈ Finset.univ.image b := himg_eq.symm ▸ hw_m.1
    rcases Finset.mem_image.mp hw_in with ⟨i, -, rfl⟩
    fin_cases i
    · exact False.elim (hv02_nadj (by rw [dist_comm]; exact hw_m.2))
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
    · rw [dist_comm]; exact hv3_m.2
    · rw [dist_comm]; exact hv4_m.2
  · intro i
    fin_cases i
    · exact lt_of_le_of_ne (hdiam v0 hv0 v2 hv2_m.1) hv02_nadj
    · exact lt_of_le_of_ne (hdiam v1 hv1_m.1 v3 hv3_m.1) hv13_nadj
    · exact lt_of_le_of_ne (hdiam v2 hv2_m.1 v4 hv4_m.1) hv24_nadj
    · exact lt_of_le_of_ne (hdiam v3 hv3_m.1 v0 hv0) (fun h => hv03_nadj (by rw [dist_comm]; exact h))
    · exact lt_of_le_of_ne (hdiam v4 hv4_m.1 v1 hv1_m.1) (fun h => hv14_nadj (by rw [dist_comm]; exact h))

-- General elimination of K_{d-2} * C_5 in any dimension d >= 4 (using Cone-Polar Join Saturation)
private lemma crit3_deg2_card_ne_four {d : ℕ} {B : Finset (Space d)}
    (hB4 : B.card = 4)
    (hB_deg2 : ∀ x ∈ B, (B.filter (fun y => dist x y = 1)).card = 2)
    (hcritB : IsCrit B 3) : False := by
  obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  obtain ⟨v1, v2, hv12, hN0⟩ := Finset.card_eq_two.mp (hB_deg2 v0 hv0)
  have hv1_m : v1 ∈ B ∧ dist v0 v1 = 1 :=
    Finset.mem_filter.mp (hN0.symm ▸ Finset.mem_insert_self v1 _)
  have hv2_m : v2 ∈ B ∧ dist v0 v2 = 1 :=
    Finset.mem_filter.mp (hN0.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v2))
  have hv01 : v0 ≠ v1 := by intro h; rw [h] at hv1_m; simp at hv1_m
  have hv02 : v0 ≠ v2 := by intro h; rw [h] at hv2_m; simp at hv2_m
  have hsub3 : ({v0, v1, v2} : Finset (Space d)) ⊂ B := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hv0
      · exact hv1_m.1
      · exact hv2_m.1
    · intro hEq
      have hc := congrArg Finset.card hEq
      have hc3 : ({v0, v1, v2} : Finset (Space d)).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
      omega
  obtain ⟨v3, hv3B, hv3not⟩ := Finset.exists_of_ssubset hsub3
  have hv30 : v3 ≠ v0 := fun h => hv3not (h ▸ by simp)
  have hv31 : v3 ≠ v1 := fun h => hv3not (h ▸ by simp)
  have hv32 : v3 ≠ v2 := fun h => hv3not (h ▸ by simp)
  have hBeq : B = {v3, v0, v1, v2} := by
    have hsub4 : ({v3, v0, v1, v2} : Finset (Space d)) ⊆ B := by
      intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · exact hv3B
      · exact hv0
      · exact hv1_m.1
      · exact hv2_m.1
    have hc4 : ({v3, v0, v1, v2} : Finset (Space d)).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hv12]
      · simp [hv01, hv02]
      · simp [hv30, hv31, hv32]
    exact (Finset.eq_of_subset_of_card_le hsub4 (by omega)).symm
  have hv03_nadj : dist v0 v3 ≠ 1 := by
    intro hd
    have hm : v3 ∈ ({v1, v2} : Finset (Space d)) := hN0 ▸ Finset.mem_filter.mpr ⟨hv3B, hd⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> exact hv3not (by simp)
  have hv12_nadj : dist v1 v2 ≠ 1 := by
    intro hd12
    have hN1_sub : ({v0, v2} : Finset (Space d)) ⊆ B.filter (fun y => dist v1 y = 1) := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hv0, by rw [dist_comm]; exact hv1_m.2⟩
      · exact Finset.mem_filter.mpr ⟨hv2_m.1, hd12⟩
    have hN1_eq := Finset.eq_of_subset_of_card_le hN1_sub (by rw [Finset.card_pair hv02, hB_deg2 v1 hv1_m.1])
    have hN3_sub : B.filter (fun y => dist v3 y = 1) ⊆ {v2} := by
      intro z hz
      have hzB := (Finset.mem_filter.mp hz).1
      have hdz := (Finset.mem_filter.mp hz).2
      have hz4 : z ∈ ({v3, v0, v1, v2} : Finset (Space d)) := hBeq ▸ hzB
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz4
      rcases hz4 with h | h | h | h
      · rw [h] at hdz; simp at hdz
      · rw [h] at hdz; exact False.elim (hv03_nadj (by rw [dist_comm]; exact hdz))
      · rw [h] at hdz
        have : v3 ∈ ({v0, v2} : Finset (Space d)) :=
          hN1_eq.symm ▸ Finset.mem_filter.mpr ⟨hv3B, by rw [dist_comm]; exact hdz⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> exact False.elim (hv3not (by simp))
      · rw [h]; exact Finset.mem_singleton_self v2
    have hle1 := Finset.card_le_card hN3_sub
    rw [hB_deg2 v3 hv3B, Finset.card_singleton] at hle1; omega
  apply hcritB.2.1
  refine ⟨fun x => if x.1 = v0 ∨ x.1 = v3 then ⟨0, by omega⟩ else ⟨1, by omega⟩, ?_⟩
  intro u v hd
  by_cases hu : u.1 = v0 ∨ u.1 = v3 <;> by_cases hv : v.1 = v0 ∨ v.1 = v3
  · exfalso
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · rw [hu, hv] at hd; simp at hd
    · rw [hu, hv] at hd; exact hv03_nadj hd
    · rw [hu, hv, dist_comm] at hd; exact hv03_nadj hd
    · rw [hu, hv] at hd; simp at hd
  · simp [hu, hv]
  · simp [hu, hv]
  · exfalso
    have hu4 : u.1 ∈ ({v3, v0, v1, v2} : Finset (Space d)) := hBeq ▸ u.2
    have hv4 : v.1 ∈ ({v3, v0, v1, v2} : Finset (Space d)) := hBeq ▸ v.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu4 hv4
    have hu12 : u.1 = v1 ∨ u.1 = v2 := by
      rcases hu4 with h | h | h | h
      · exact False.elim (hu (Or.inr h))
      · exact False.elim (hu (Or.inl h))
      · exact Or.inl h
      · exact Or.inr h
    have hv12' : v.1 = v1 ∨ v.1 = v2 := by
      rcases hv4 with h | h | h | h
      · exact False.elim (hv (Or.inr h))
      · exact False.elim (hv (Or.inl h))
      · exact Or.inl h
      · exact Or.inr h
    rcases hu12 with hu12 | hu12 <;> rcases hv12' with hv12' | hv12'
    · rw [hu12, hv12'] at hd; simp at hd
    · rw [hu12, hv12'] at hd; exact hv12_nadj hd
    · rw [hu12, hv12', dist_comm] at hd; exact hv12_nadj hd
    · rw [hu12, hv12'] at hd; simp at hd

-- Helper: a 2-regular 3-critical Finset cannot have cardinality 6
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
    hnotri v1 hv1_m.1 v0 hv0 v5 hv5_m.1 (by rw [dist_comm]; exact hv1_m.2) hv5_m.2
  have hv0_N1 : v0 ∈ B.filter (fun y => dist v1 y = 1) := Finset.mem_filter.mpr ⟨hv0, by rw [dist_comm]; exact hv1_m.2⟩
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
  have hv0_N5 : v0 ∈ B.filter (fun y => dist v5 y = 1) := Finset.mem_filter.mpr ⟨hv0, by rw [dist_comm]; exact hv5_m.2⟩
  obtain ⟨v4, hv4_eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hv0_N5, hB_deg2 v5 hv5_m.1])
  have hv4_er : v4 ∈ (B.filter (fun y => dist v5 y = 1)).erase v0 := hv4_eq ▸ Finset.mem_singleton_self v4
  have hv40 : v4 ≠ v0 := (Finset.mem_erase.mp hv4_er).1
  have hv4_m : v4 ∈ B ∧ dist v5 v4 = 1 := Finset.mem_filter.mp (Finset.mem_erase.mp hv4_er).2
  have hv45 : v4 ≠ v5 := by intro h; rw [h] at hv4_m; simp at hv4_m
  have hv41 : v4 ≠ v1 := fun h => hv15_nadj (by rw [dist_comm, ← h]; exact hv4_m.2)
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
          hN0 ▸ Finset.mem_filter.mpr ⟨huB, by rw [dist_comm]; exact hduw⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl <;> exact hunot (by simp [C4])
      · rw [h] at hduw
        have hm : u ∈ (B.filter (fun y => dist v1 y = 1)).erase v0 :=
          Finset.mem_erase.mpr ⟨fun h' => hunot (h' ▸ by simp [C4]),
            Finset.mem_filter.mpr ⟨huB, by rw [dist_comm]; exact hduw⟩⟩
        rw [hv2_eq, Finset.mem_singleton] at hm
        exact hunot (hm ▸ by simp [C4])
      · rw [h] at hduw
        have hN4_sub : ({v1, v5} : Finset (Space d)) ⊆ B.filter (fun y => dist v4 y = 1) := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hv1_m.1, by rw [dist_comm]; exact hv2_m.2⟩
          · exact Finset.mem_filter.mpr ⟨hv5_m.1, by rw [dist_comm]; exact hv4_m.2⟩
        have hN4_eq := Finset.eq_of_subset_of_card_le hN4_sub (by rw [Finset.card_pair hv15, hB_deg2 v4 hv4_m.1])
        have hm : u ∈ ({v1, v5} : Finset (Space d)) :=
          hN4_eq.symm ▸ Finset.mem_filter.mpr ⟨huB, by rw [dist_comm]; exact hduw⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl <;> exact hunot (by simp [C4])
      · rw [h] at hduw
        have hm : u ∈ (B.filter (fun y => dist v5 y = 1)).erase v0 :=
          Finset.mem_erase.mpr ⟨fun h' => hunot (h' ▸ by simp [C4]),
            Finset.mem_filter.mpr ⟨huB, by rw [dist_comm]; exact hduw⟩⟩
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
    have c45 := hc ⟨v4, by simp [C5]⟩ ⟨v5, by simp [C5]⟩ (by rw [dist_comm]; exact hv4_m.2)
    have c50 := hc ⟨v5, by simp [C5]⟩ ⟨v0, by simp [C5]⟩ (by rw [dist_comm]; exact hv5_m.2)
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
    · rw [hu, hv, dist_comm] at hd; exact hv02_nadj hd
    · rw [hu, hv] at hd; simp at hd
    · rw [hu, hv] at hd; exact hv24_nadj hd
    · rw [hu, hv, dist_comm] at hd; exact hv04_nadj hd
    · rw [hu, hv, dist_comm] at hd; exact hv24_nadj hd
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
    · rw [hu', hv', dist_comm] at hd; exact hv13_nadj hd
    · rw [hu', hv'] at hd; simp at hd
    · rw [hu', hv', dist_comm] at hd; exact hv53_nadj hd
    · rw [hu', hv', dist_comm] at hd; exact hv15_nadj hd
    · rw [hu', hv'] at hd; exact hv53_nadj hd
    · rw [hu', hv'] at hd; simp at hd

-- =========================================================================
-- SUB-Reduction HYPOTHESES
-- =========================================================================


private lemma mk3_lift_dim_and_conePolar {d : ℕ} {r2 : ℝ} {v : Fin 7 → Space d}
    (hr2 : r2 < (1 : ℝ) / 2)
    (hnorm : ∀ i : Fin 7, ‖v i‖ ^ 2 = r2)
    (he03 : dist (v 0) (v 3) = 1) (he04 : dist (v 0) (v 4) = 1) (he06 : dist (v 0) (v 6) = 1)
    (he13 : dist (v 1) (v 3) = 1) (he15 : dist (v 1) (v 5) = 1) (he16 : dist (v 1) (v 6) = 1)
    (he24 : dist (v 2) (v 4) = 1) (he25 : dist (v 2) (v 5) = 1) (he26 : dist (v 2) (v 6) = 1)
    (he34 : dist (v 3) (v 4) = 1) (he35 : dist (v 3) (v 5) = 1) (he45 : dist (v 4) (v 5) = 1)
    (hn05 : dist (v 0) (v 5) < 1) (hn14 : dist (v 1) (v 4) < 1) (hn23 : dist (v 2) (v 3) < 1)
    (hn36 : dist (v 3) (v 6) < 1) (hn46 : dist (v 4) (v 6) < 1) (hn56 : dist (v 5) (v 6) < 1)
    (hdim_le : Module.finrank ℝ
      (Submodule.span ℝ ((liftVec r2) '' ((Finset.univ.image v : Finset (Space d)) : Set (Space d)))) ≤ 4) :
    Module.finrank ℝ
      (Submodule.span ℝ ((liftVec r2) '' ((Finset.univ.image v : Finset (Space d)) : Set (Space d)))) = 4 ∧
    IsConePolar r2 (Finset.univ.image v) := by
  let S : Finset (Space d) := Finset.univ.image v
  let U : Submodule ℝ (Space (d + 1)) := Submodule.span ℝ ((liftVec r2) '' (S : Set (Space d)))
  let u : Fin 7 → Space (d + 1) := fun i => liftVec r2 (v i)
  have hu_mem : ∀ i : Fin 7, u i ∈ U := fun i =>
    Submodule.subset_span ⟨v i, Finset.mem_image_of_mem v (Finset.mem_univ i), rfl⟩
  have hu_norm : ∀ i : Fin 7, ‖u i‖ = 1 := fun i => by
    have h1 := liftVec_norm_sq hr2 (hnorm i); nlinarith only [h1, norm_nonneg (u i)]
  have hu_sq : ∀ i : Fin 7, ⟪u i, u i⟫ = 1 := fun i => by
    rw [real_inner_self_eq_norm_sq, liftVec_norm_sq hr2 (hnorm i)]
  have horth : ∀ i j : Fin 7, dist (v i) (v j) = 1 → ⟪u i, u j⟫ = 0 := fun i j hd => by
    rw [liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm i) (hnorm j), hd]; norm_num
  have hpos : ∀ i j : Fin 7, dist (v i) (v j) < 1 → 0 < ⟪u i, u j⟫ := fun i j hd => by
    rw [liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm i) (hnorm j)]
    nlinarith only [hd, dist_nonneg (x := v i) (y := v j)]
  have o03 : ⟪u 0, u 3⟫ = 0 := horth 0 3 he03
  have o04 : ⟪u 0, u 4⟫ = 0 := horth 0 4 he04
  have o06 : ⟪u 0, u 6⟫ = 0 := horth 0 6 he06
  have o13 : ⟪u 1, u 3⟫ = 0 := horth 1 3 he13
  have o15 : ⟪u 1, u 5⟫ = 0 := horth 1 5 he15
  have o16 : ⟪u 1, u 6⟫ = 0 := horth 1 6 he16
  have o24 : ⟪u 2, u 4⟫ = 0 := horth 2 4 he24
  have o25 : ⟪u 2, u 5⟫ = 0 := horth 2 5 he25
  have o26 : ⟪u 2, u 6⟫ = 0 := horth 2 6 he26
  have o34 : ⟪u 3, u 4⟫ = 0 := horth 3 4 he34
  have o35 : ⟪u 3, u 5⟫ = 0 := horth 3 5 he35
  have o45 : ⟪u 4, u 5⟫ = 0 := horth 4 5 he45
  have p05 : 0 < ⟪u 0, u 5⟫ := hpos 0 5 hn05
  have p14 : 0 < ⟪u 1, u 4⟫ := hpos 1 4 hn14
  have p23 : 0 < ⟪u 2, u 3⟫ := hpos 2 3 hn23
  let s3 : ℝ := ⟪u 6, u 3⟫
  let s4 : ℝ := ⟪u 6, u 4⟫
  let s5 : ℝ := ⟪u 6, u 5⟫
  have hs3_pos : 0 < s3 := by rw [show s3 = ⟪u 3, u 6⟫ from real_inner_comm _ _]; exact hpos 3 6 hn36
  have hs4_pos : 0 < s4 := by rw [show s4 = ⟪u 4, u 6⟫ from real_inner_comm _ _]; exact hpos 4 6 hn46
  have hs5_pos : 0 < s5 := by rw [show s5 = ⟪u 5, u 6⟫ from real_inner_comm _ _]; exact hpos 5 6 hn56
  let r6 : Space (d + 1) := u 6 - (s3 • u 3 + s4 • u 4 + s5 • u 5)
  have h43 : ⟪u 4, u 3⟫ = 0 := by rw [real_inner_comm]; exact o34
  have h53 : ⟪u 5, u 3⟫ = 0 := by rw [real_inner_comm]; exact o35
  have h54 : ⟪u 5, u 4⟫ = 0 := by rw [real_inner_comm]; exact o45
  have h36 : ⟪u 3, u 6⟫ = s3 := real_inner_comm _ _
  have h46 : ⟪u 4, u 6⟫ = s4 := real_inner_comm _ _
  have h56 : ⟪u 5, u 6⟫ = s5 := real_inner_comm _ _
  have hr6_sq : ‖r6‖ ^ 2 = 1 - (s3 ^ 2 + s4 ^ 2 + s5 ^ 2) := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [r6, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, hu_sq, o34, o35, o45, h43, h53, h54,
      h36, h46, h56]
    dsimp only [s3, s4, s5]
    ring
  have hr6_ne : r6 ≠ 0 := by
    intro hr0
    have h0 : ⟪u 0, r6⟫ = 0 := by rw [hr0, inner_zero_right]
    simp only [r6, inner_sub_right, inner_add_right, real_inner_smul_right, o06, o03, o04] at h0
    nlinarith only [h0, p05, hs5_pos]
  have hQ_lt : s3 ^ 2 + s4 ^ 2 + s5 ^ 2 < 1 := by
    have hpos_r : 0 < ‖r6‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hr6_ne)
    linarith only [hr6_sq, hpos_r]
  have hli : LinearIndependent ℝ ![u 3, u 4, u 5, u 6] := by
    rw [Fintype.linearIndependent_iff]
    intro α hα
    have hsum : α 0 • u 3 + α 1 • u 4 + α 2 • u 5 + α 3 • u 6 = 0 := by
      simpa [Fin.sum_univ_four] using hα
    have d3 : ⟪α 0 • u 3 + α 1 • u 4 + α 2 • u 5 + α 3 • u 6, u 3⟫ = 0 := by rw [hsum, inner_zero_left]
    have d4 : ⟪α 0 • u 3 + α 1 • u 4 + α 2 • u 5 + α 3 • u 6, u 4⟫ = 0 := by rw [hsum, inner_zero_left]
    have d5 : ⟪α 0 • u 3 + α 1 • u 4 + α 2 • u 5 + α 3 • u 6, u 5⟫ = 0 := by rw [hsum, inner_zero_left]
    have d6 : ⟪α 0 • u 3 + α 1 • u 4 + α 2 • u 5 + α 3 • u 6, u 6⟫ = 0 := by rw [hsum, inner_zero_left]
    simp only [inner_add_left, real_inner_smul_left, hu_sq, o34, o35, o45, h43, h53, h54,
      h36, h46, h56] at d3 d4 d5 d6
    have ha0 : α 0 = -(α 3 * s3) := by change α 0 * 1 + α 1 * 0 + α 2 * 0 + α 3 * s3 = 0 at d3; linarith only [d3]
    have ha1 : α 1 = -(α 3 * s4) := by change α 0 * 0 + α 1 * 1 + α 2 * 0 + α 3 * s4 = 0 at d4; linarith only [d4]
    have ha2 : α 2 = -(α 3 * s5) := by change α 0 * 0 + α 1 * 0 + α 2 * 1 + α 3 * s5 = 0 at d5; linarith only [d5]
    have ha3 : α 3 = 0 := by
      have h' : α 3 * (1 - (s3 ^ 2 + s4 ^ 2 + s5 ^ 2)) = 0 := by
        rw [ha0, ha1, ha2] at d6; linarith only [d6]
      exact (mul_eq_zero.mp h').resolve_right (by linarith only [hQ_lt])
    intro i; fin_cases i <;> simp [ha0, ha1, ha2, ha3]
  let V4 : Submodule ℝ (Space (d + 1)) := Submodule.span ℝ (Set.range ![u 3, u 4, u 5, u 6])
  have hV4_le : V4 ≤ U := by
    rw [Submodule.span_le]; rintro z ⟨i, rfl⟩; fin_cases i <;> exact hu_mem _
  have hfinV4 : Module.finrank ℝ V4 = 4 := by rw [finrank_span_eq_card hli]; simp
  have hdim_ge : 4 ≤ Module.finrank ℝ U := hfinV4 ▸ Submodule.finrank_mono hV4_le
  have hdim_eq : Module.finrank ℝ U = 4 := by dsimp only [U, S] at hdim_ge ⊢; omega
  have hV4_eq : V4 = U := Submodule.eq_of_le_of_finrank_eq hV4_le (by rw [hfinV4, hdim_eq])
  have hexpand : ∀ z ∈ U, ∃ a3 a4 a5 a6 : ℝ, z = a3 • u 3 + a4 • u 4 + a5 • u 5 + a6 • u 6 := by
    intro z hz
    have hz' : z ∈ V4 := hV4_eq.symm ▸ hz
    rw [Submodule.mem_span_range_iff_exists_fun] at hz'
    rcases hz' with ⟨α, hα⟩
    refine ⟨α 0, α 1, α 2, α 3, ?_⟩
    simpa [Fin.sum_univ_four] using hα.symm
  let Ssum : ℝ := s3 + s4 + s5
  let Qsum : ℝ := s3 ^ 2 + s4 ^ 2 + s5 ^ 2
  have ht_pos : 0 < Real.sqrt (1 - 2 * r2) := Real.sqrt_pos.mpr (by linarith only [hr2])
  have ht_sq : Real.sqrt (1 - 2 * r2) ^ 2 = 1 - 2 * r2 := Real.sq_sqrt (by linarith only [hr2])
  have hsym_eq : ∀ (x : Space (d + 1)) (hx1 : ⟪x, x⟫ = 1)
      (hxe : ⟪x, eLast d⟫ = Real.sqrt (1 - 2 * r2))
      (sc : ℝ) (hsc : 0 < sc)
      (hc_eq : ∃ a3 a4 a5 a6 : ℝ, x = a3 • u 3 + a4 • u 4 + a5 • u 5 + a6 • u 6 ∧
        a3 + a4 + a5 = -a6 * (Ssum - sc) + (-a6) * ((1 - Qsum) / sc + sc) ∧
        a3 * a3 + a4 * a4 + a5 * a5 + a6 * a6 + 2 * a6 * (a3 * s3 + a4 * s4 + a5 * s5) =
          a6 ^ 2 * ((1 - Qsum) / sc * ((1 - Qsum) / sc + sc))),
      ((1 - Qsum) - (Ssum - 1) ^ 2) * sc = 2 * (Ssum - 1) * (1 - Qsum) := by
    intro x hx1 hxe sc hsc ⟨a3, a4, a5, a6, hxeq, hsum_a, hnorm_a⟩
    have hxe' : (a3 + a4 + a5 + a6) * Real.sqrt (1 - 2 * r2) = Real.sqrt (1 - 2 * r2) := by
      calc (a3 + a4 + a5 + a6) * Real.sqrt (1 - 2 * r2)
          = ⟪x, eLast d⟫ := by
            rw [hxeq, inner_add_left, inner_add_left, inner_add_left,
              real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
              liftVec_inner_eLast, liftVec_inner_eLast, liftVec_inner_eLast, liftVec_inner_eLast]
            ring
        _ = Real.sqrt (1 - 2 * r2) := hxe
    have hsum1 : a3 + a4 + a5 + a6 = 1 :=
      mul_right_cancel₀ ht_pos.ne' (by linarith only [hxe'])
    have hxx : a3 * a3 + a4 * a4 + a5 * a5 + a6 * a6 + 2 * a6 * (a3 * s3 + a4 * s4 + a5 * s5) = 1 := by
      rw [← hx1, hxeq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hu_sq, o34, o35, o45, h43, h53, h54, h36, h46, h56]
      dsimp only [s3, s4, s5]
      ring
    have ha6_ne : a6 ≠ 0 := by intro h0; rw [h0] at hxx hnorm_a; linarith only [hxx, hnorm_a]
    have hsum_simp : -a6 * ((Ssum - 1) + (1 - Qsum) / sc) = 1 := by linarith only [hsum1, hsum_a]
    have hsq_eq : a6 ^ 2 * ((Ssum - 1) + (1 - Qsum) / sc) ^ 2 =
        a6 ^ 2 * ((1 - Qsum) / sc * ((1 - Qsum) / sc + sc)) := by
      have h1 : (-a6 * ((Ssum - 1) + (1 - Qsum) / sc)) ^ 2 = 1 ^ 2 := congrArg (· ^ 2) hsum_simp
      nlinarith only [h1, hxx, hnorm_a]
    have hcancel : ((Ssum - 1) + (1 - Qsum) / sc) ^ 2 = (1 - Qsum) / sc * ((1 - Qsum) / sc + sc) :=
      mul_left_cancel₀ (sq_pos_of_ne_zero ha6_ne).ne' hsq_eq
    have hsc_ne : sc ≠ 0 := hsc.ne'
    have hmul : (((Ssum - 1) + (1 - Qsum) / sc) ^ 2) * sc ^ 2 =
        ((1 - Qsum) / sc * ((1 - Qsum) / sc + sc)) * sc ^ 2 := congrArg (· * sc ^ 2) hcancel
    have h1 : (((Ssum - 1) + (1 - Qsum) / sc) ^ 2) * sc ^ 2 = ((Ssum - 1) * sc + (1 - Qsum)) ^ 2 := by
      field_simp [hsc_ne]
    have h2 : ((1 - Qsum) / sc * ((1 - Qsum) / sc + sc)) * sc ^ 2 = (1 - Qsum) * ((1 - Qsum) + sc ^ 2) := by
      field_simp [hsc_ne]
    rw [h1, h2] at hmul
    have h3 : sc * (((1 - Qsum) - (Ssum - 1) ^ 2) * sc - 2 * (Ssum - 1) * (1 - Qsum)) = 0 := by
      linarith only [hmul]
    linarith only [(mul_eq_zero.mp h3).resolve_left hsc_ne]
  have heq_s5 : ((1 - Qsum) - (Ssum - 1) ^ 2) * s5 = 2 * (Ssum - 1) * (1 - Qsum) := by
    obtain ⟨a3, a4, a5, a6, h0eq⟩ := hexpand (u 0) (hu_mem 0)
    have d3 : a3 + a6 * s3 = 0 := by
      have h := o03; rw [h0eq] at h
      simp only [inner_add_left, real_inner_smul_left, hu_sq, o34, o35, h43, h53] at h
      change a3 * 1 + a4 * 0 + a5 * 0 + a6 * s3 = 0 at h; linarith only [h]
    have d4 : a4 + a6 * s4 = 0 := by
      have h := o04; rw [h0eq] at h
      simp only [inner_add_left, real_inner_smul_left, hu_sq, o34, o45, h54] at h
      change a3 * 0 + a4 * 1 + a5 * 0 + a6 * s4 = 0 at h; linarith only [h]
    have d6 : a3 * s3 + a4 * s4 + a5 * s5 + a6 = 0 := by
      have h := o06; rw [h0eq] at h
      simp only [inner_add_left, real_inner_smul_left, hu_sq, h36, h46, h56] at h; linarith only [h]
    have hs5_ne : s5 ≠ 0 := hs5_pos.ne'
    have ha5 : a5 = -a6 * ((1 - Qsum) / s5 + s5) := by
      have h1 : a5 * s5 = -a6 * (1 - s3 ^ 2 - s4 ^ 2) := by
        rw [show a3 = -a6 * s3 by linarith only [d3], show a4 = -a6 * s4 by linarith only [d4]] at d6
        linarith only [d6]
      have h2 : (a5 - (-a6 * ((1 - Qsum) / s5 + s5))) * s5 = 0 := by
        have h3 : (-a6 * ((1 - Qsum) / s5 + s5)) * s5 = -a6 * (1 - s3 ^ 2 - s4 ^ 2) := by
          dsimp only [Qsum]; field_simp [hs5_ne]; ring
        linarith only [h1, h3]
      linarith only [(mul_eq_zero.mp h2).resolve_right hs5_ne]
    refine hsym_eq (u 0) (hu_sq 0) (liftVec_inner_eLast r2 (v 0)) s5 hs5_pos ⟨a3, a4, a5, a6, h0eq, ?_, ?_⟩
    · dsimp only [Ssum]; linarith only [d3, d4, ha5]
    · rw [show a3 = -a6 * s3 by linarith only [d3], show a4 = -a6 * s4 by linarith only [d4], ha5]
      have hmul : (-(a6 * s3) * -(a6 * s3) + -(a6 * s4) * -(a6 * s4) +
          -a6 * ((1 - Qsum) / s5 + s5) * (-a6 * ((1 - Qsum) / s5 + s5)) + a6 * a6 +
          2 * a6 * (-(a6 * s3) * s3 + -(a6 * s4) * s4 + -a6 * ((1 - Qsum) / s5 + s5) * s5) -
          a6 ^ 2 * ((1 - Qsum) / s5 * ((1 - Qsum) / s5 + s5))) * s5 ^ 2 = 0 := by
        dsimp only [Qsum]; field_simp [hs5_ne]; ring
      linarith only [(mul_eq_zero.mp hmul).resolve_right (sq_pos_of_pos hs5_pos).ne']
  have heq_s4 : ((1 - Qsum) - (Ssum - 1) ^ 2) * s4 = 2 * (Ssum - 1) * (1 - Qsum) := by
    obtain ⟨a3, a4, a5, a6, h1eq⟩ := hexpand (u 1) (hu_mem 1)
    have d3 : a3 + a6 * s3 = 0 := by
      have h := o13; rw [h1eq] at h
      simp only [inner_add_left, real_inner_smul_left, hu_sq, o34, o35, h43, h53] at h
      change a3 * 1 + a4 * 0 + a5 * 0 + a6 * s3 = 0 at h; linarith only [h]
    have d5 : a5 + a6 * s5 = 0 := by
      have h := o15; rw [h1eq] at h
      simp only [inner_add_left, real_inner_smul_left, hu_sq, o35, o45] at h
      change a3 * 0 + a4 * 0 + a5 * 1 + a6 * s5 = 0 at h; linarith only [h]
    have d6 : a3 * s3 + a4 * s4 + a5 * s5 + a6 = 0 := by
      have h := o16; rw [h1eq] at h
      simp only [inner_add_left, real_inner_smul_left, hu_sq, h36, h46, h56] at h; linarith only [h]
    have hs4_ne : s4 ≠ 0 := hs4_pos.ne'
    have ha4 : a4 = -a6 * ((1 - Qsum) / s4 + s4) := by
      have h1 : a4 * s4 = -a6 * (1 - s3 ^ 2 - s5 ^ 2) := by
        rw [show a3 = -a6 * s3 by linarith only [d3], show a5 = -a6 * s5 by linarith only [d5]] at d6
        linarith only [d6]
      have h2 : (a4 - (-a6 * ((1 - Qsum) / s4 + s4))) * s4 = 0 := by
        have h3 : (-a6 * ((1 - Qsum) / s4 + s4)) * s4 = -a6 * (1 - s3 ^ 2 - s5 ^ 2) := by
          dsimp only [Qsum]; field_simp [hs4_ne]; ring
        linarith only [h1, h3]
      linarith only [(mul_eq_zero.mp h2).resolve_right hs4_ne]
    refine hsym_eq (u 1) (hu_sq 1) (liftVec_inner_eLast r2 (v 1)) s4 hs4_pos ⟨a3, a4, a5, a6, h1eq, ?_, ?_⟩
    · dsimp only [Ssum]; linarith only [d3, d5, ha4]
    · rw [show a3 = -a6 * s3 by linarith only [d3], show a5 = -a6 * s5 by linarith only [d5], ha4]
      have hmul : (-(a6 * s3) * -(a6 * s3) + -a6 * ((1 - Qsum) / s4 + s4) * (-a6 * ((1 - Qsum) / s4 + s4)) +
          -(a6 * s5) * -(a6 * s5) + a6 * a6 +
          2 * a6 * (-(a6 * s3) * s3 + -a6 * ((1 - Qsum) / s4 + s4) * s4 + -(a6 * s5) * s5) -
          a6 ^ 2 * ((1 - Qsum) / s4 * ((1 - Qsum) / s4 + s4))) * s4 ^ 2 = 0 := by
        dsimp only [Qsum]; field_simp [hs4_ne]; ring
      linarith only [(mul_eq_zero.mp hmul).resolve_right (sq_pos_of_pos hs4_pos).ne']
  have heq_s3 : ((1 - Qsum) - (Ssum - 1) ^ 2) * s3 = 2 * (Ssum - 1) * (1 - Qsum) := by
    obtain ⟨a3, a4, a5, a6, h2eq⟩ := hexpand (u 2) (hu_mem 2)
    have d4 : a4 + a6 * s4 = 0 := by
      have h := o24; rw [h2eq] at h
      simp only [inner_add_left, real_inner_smul_left, hu_sq, o34, o45, h54] at h
      change a3 * 0 + a4 * 1 + a5 * 0 + a6 * s4 = 0 at h; linarith only [h]
    have d5 : a5 + a6 * s5 = 0 := by
      have h := o25; rw [h2eq] at h
      simp only [inner_add_left, real_inner_smul_left, hu_sq, o35, o45] at h
      change a3 * 0 + a4 * 0 + a5 * 1 + a6 * s5 = 0 at h; linarith only [h]
    have d6 : a3 * s3 + a4 * s4 + a5 * s5 + a6 = 0 := by
      have h := o26; rw [h2eq] at h
      simp only [inner_add_left, real_inner_smul_left, hu_sq, h36, h46, h56] at h; linarith only [h]
    have hs3_ne : s3 ≠ 0 := hs3_pos.ne'
    have ha3 : a3 = -a6 * ((1 - Qsum) / s3 + s3) := by
      have h1 : a3 * s3 = -a6 * (1 - s4 ^ 2 - s5 ^ 2) := by
        rw [show a4 = -a6 * s4 by linarith only [d4], show a5 = -a6 * s5 by linarith only [d5]] at d6
        linarith only [d6]
      have h2 : (a3 - (-a6 * ((1 - Qsum) / s3 + s3))) * s3 = 0 := by
        have h3 : (-a6 * ((1 - Qsum) / s3 + s3)) * s3 = -a6 * (1 - s4 ^ 2 - s5 ^ 2) := by
          dsimp only [Qsum]; field_simp [hs3_ne]; ring
        linarith only [h1, h3]
      linarith only [(mul_eq_zero.mp h2).resolve_right hs3_ne]
    refine hsym_eq (u 2) (hu_sq 2) (liftVec_inner_eLast r2 (v 2)) s3 hs3_pos ⟨a3, a4, a5, a6, h2eq, ?_, ?_⟩
    · dsimp only [Ssum]; linarith only [d4, d5, ha3]
    · rw [show a4 = -a6 * s4 by linarith only [d4], show a5 = -a6 * s5 by linarith only [d5], ha3]
      have hmul : (-a6 * ((1 - Qsum) / s3 + s3) * (-a6 * ((1 - Qsum) / s3 + s3)) +
          -(a6 * s4) * -(a6 * s4) + -(a6 * s5) * -(a6 * s5) + a6 * a6 +
          2 * a6 * (-a6 * ((1 - Qsum) / s3 + s3) * s3 + -(a6 * s4) * s4 + -(a6 * s5) * s5) -
          a6 ^ 2 * ((1 - Qsum) / s3 * ((1 - Qsum) / s3 + s3))) * s3 ^ 2 = 0 := by
        dsimp only [Qsum]; field_simp [hs3_ne]; ring
      linarith only [(mul_eq_zero.mp hmul).resolve_right (sq_pos_of_pos hs3_pos).ne']
  have hS_ne1 : Ssum - 1 ≠ 0 := by intro h0; rw [h0] at heq_s5; nlinarith only [heq_s5, hQ_lt, hs5_pos]
  have hcoeff_ne0 : (1 - Qsum) - (Ssum - 1) ^ 2 ≠ 0 := by
    intro h0; rw [h0, zero_mul] at heq_s5
    have h1 : (Ssum - 1) * (1 - Qsum) ≠ 0 := mul_ne_zero hS_ne1 (by linarith only [hQ_lt])
    apply h1; linarith only [heq_s5]
  have hs34 : s3 = s4 := by
    have hdiff : ((1 - Qsum) - (Ssum - 1) ^ 2) * (s3 - s4) = 0 := by linarith only [heq_s3, heq_s4]
    linarith only [(mul_eq_zero.mp hdiff).resolve_left hcoeff_ne0]
  have hs35 : s3 = s5 := by
    have hdiff : ((1 - Qsum) - (Ssum - 1) ^ 2) * (s3 - s5) = 0 := by linarith only [heq_s3, heq_s5]
    linarith only [(mul_eq_zero.mp hdiff).resolve_left hcoeff_ne0]
  have hcubic : 3 * s3 ^ 3 - 3 * s3 + 1 = 0 := by
    have hS : Ssum = 3 * s3 := by dsimp only [Ssum]; linarith only [hs34, hs35]
    have hQ : Qsum = 3 * s3 ^ 2 := by dsimp only [Qsum]; rw [← hs34, ← hs35]; ring
    rw [hS, hQ] at heq_s3; nlinarith only [heq_s3]
  have hs3_gt_third : (1 : ℝ) / 3 < s3 := by
    have hpos3 : 0 < s3 ^ 3 := pow_pos hs3_pos 3; linarith only [hcubic, hpos3]
  refine ⟨hdim_eq, ?_⟩
  intro w hw hge
  have hge_u : ∀ i : Fin 7, 0 ≤ ⟪w, u i⟫ := fun i =>
    hge (v i) (Finset.mem_image_of_mem v (Finset.mem_univ i))
  obtain ⟨a3, a4, a5, a6, hweq⟩ := hexpand w hw
  have h3_0 : ⟪u 3, u 0⟫ = 0 := by rw [real_inner_comm]; exact o03
  have h4_0 : ⟪u 4, u 0⟫ = 0 := by rw [real_inner_comm]; exact o04
  have h6_0 : ⟪u 6, u 0⟫ = 0 := by rw [real_inner_comm]; exact o06
  have h5_0 : 0 < ⟪u 5, u 0⟫ := by rw [real_inner_comm]; exact p05
  have h3_1 : ⟪u 3, u 1⟫ = 0 := by rw [real_inner_comm]; exact o13
  have h5_1 : ⟪u 5, u 1⟫ = 0 := by rw [real_inner_comm]; exact o15
  have h6_1 : ⟪u 6, u 1⟫ = 0 := by rw [real_inner_comm]; exact o16
  have h4_1 : 0 < ⟪u 4, u 1⟫ := by rw [real_inner_comm]; exact p14
  have h4_2 : ⟪u 4, u 2⟫ = 0 := by rw [real_inner_comm]; exact o24
  have h5_2 : ⟪u 5, u 2⟫ = 0 := by rw [real_inner_comm]; exact o25
  have h6_2 : ⟪u 6, u 2⟫ = 0 := by rw [real_inner_comm]; exact o26
  have h3_2 : 0 < ⟪u 3, u 2⟫ := by rw [real_inner_comm]; exact p23
  have ha5_nn : 0 ≤ a5 := by
    have h0 := hge_u 0
    rw [hweq, inner_add_left, inner_add_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      h3_0, h4_0, h6_0] at h0; nlinarith only [h0, h5_0]
  have ha4_nn : 0 ≤ a4 := by
    have h1 := hge_u 1
    rw [hweq, inner_add_left, inner_add_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      h3_1, h5_1, h6_1] at h1; nlinarith only [h1, h4_1]
  have ha3_nn : 0 ≤ a3 := by
    have h2 := hge_u 2
    rw [hweq, inner_add_left, inner_add_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      h4_2, h5_2, h6_2] at h2; nlinarith only [h2, h3_2]
  have hwe : ⟪w, eLast d⟫ = (a3 + a4 + a5 + a6) * Real.sqrt (1 - 2 * r2) := by
    rw [hweq, inner_add_left, inner_add_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      liftVec_inner_eLast, liftVec_inner_eLast, liftVec_inner_eLast, liftVec_inner_eLast]
    ring
  by_cases ha6_nn : 0 ≤ a6
  · have hnorm_le : ‖w‖ ≤ a3 + a4 + a5 + a6 := by
      calc
        ‖w‖ = ‖(a3 • u 3 + a4 • u 4 + a5 • u 5) + a6 • u 6‖ := by rw [hweq]
        _ ≤ ‖a3 • u 3 + a4 • u 4 + a5 • u 5‖ + ‖a6 • u 6‖ := norm_add_le _ _
        _ ≤ (‖a3 • u 3 + a4 • u 4‖ + ‖a5 • u 5‖) + ‖a6 • u 6‖ := by linarith only [norm_add_le (a3 • u 3 + a4 • u 4) (a5 • u 5)]
        _ ≤ ((‖a3 • u 3‖ + ‖a4 • u 4‖) + ‖a5 • u 5‖) + ‖a6 • u 6‖ := by linarith only [norm_add_le (a3 • u 3) (a4 • u 4)]
        _ = a3 + a4 + a5 + a6 := by
          simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha3_nn, abs_of_nonneg ha4_nn,
            abs_of_nonneg ha5_nn, abs_of_nonneg ha6_nn, hu_norm, mul_one]
    refine ⟨by rw [hwe]; exact mul_nonneg (by linarith only [ha3_nn, ha4_nn, ha5_nn, ha6_nn]) ht_pos.le, ?_⟩
    rw [hwe, mul_pow, ht_sq]
    have hsq : ‖w‖ ^ 2 ≤ (a3 + a4 + a5 + a6) ^ 2 := by nlinarith only [hnorm_le, norm_nonneg w]
    nlinarith only [hsq, hr2]
  · let β : ℝ := -a6
    have hβ_pos : 0 < β := by dsimp only [β]; linarith only [ha6_nn]
    have hw3 : 0 ≤ a3 - β * s3 := by
      have h := hge_u 3; rw [hweq] at h
      simp only [inner_add_left, real_inner_smul_left, hu_sq, o34, o35, h43, h53] at h
      change 0 ≤ a3 * 1 + a4 * 0 + a5 * 0 + a6 * s3 at h
      dsimp only [β]; linarith only [h]
    have hw4 : 0 ≤ a4 - β * s3 := by
      have h := hge_u 4; rw [hweq] at h
      simp only [inner_add_left, real_inner_smul_left, hu_sq, o34, o45, h54] at h
      change 0 ≤ a3 * 0 + a4 * 1 + a5 * 0 + a6 * s4 at h
      dsimp only [β]; rw [← hs34] at h; linarith only [h]
    have hw5 : 0 ≤ a5 - β * s3 := by
      have h := hge_u 5; rw [hweq] at h
      simp only [inner_add_left, real_inner_smul_left, hu_sq, o35, o45] at h
      change 0 ≤ a3 * 0 + a4 * 0 + a5 * 1 + a6 * s5 at h
      dsimp only [β]; rw [← hs35] at h; linarith only [h]
    have hw6 : 0 ≤ (a3 + a4 + a5) * s3 - β := by
      have h := hge_u 6; rw [hweq] at h
      simp only [inner_add_left, real_inner_smul_left, hu_sq, h36, h46, h56] at h
      rw [← hs34, ← hs35] at h; dsimp only [β]; linarith only [h]
    let d3 : ℝ := a3 - β * s3
    let d4 : ℝ := a4 - β * s3
    let d5 : ℝ := a5 - β * s3
    have hdsum : β * (1 - 3 * s3 ^ 2) ≤ s3 * (d3 + d4 + d5) := by
      have hid : s3 * (d3 + d4 + d5) - β * (1 - 3 * s3 ^ 2) = (a3 + a4 + a5) * s3 - β := by
        dsimp only [d3, d4, d5]; ring
      linarith only [hw6, hid]
    have hwnorm : ‖w‖ ^ 2 = a3 ^ 2 + a4 ^ 2 + a5 ^ 2 + β ^ 2 - 2 * β * s3 * (a3 + a4 + a5) := by
      rw [← real_inner_self_eq_norm_sq, hweq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hu_sq, o34, o35, o45, h43, h53, h54, h36, h46, h56]
      have h63 : ⟪u 6, u 3⟫ = s3 := rfl
      have h64 : ⟪u 6, u 4⟫ = s4 := rfl
      have h65 : ⟪u 6, u 5⟫ = s5 := rfl
      rw [h63, h64, h65, ← hs34, ← hs35]
      dsimp only [β]; ring
    have hsum_nn : 0 ≤ a3 + a4 + a5 - β := by
      have hid : a3 + a4 + a5 - β = d3 + d4 + d5 + β * (3 * s3 - 1) := by dsimp only [d3, d4, d5]; ring
      rw [hid]; nlinarith only [hw3, hw4, hw5, hβ_pos, hs3_gt_third]
    refine ⟨by rw [hwe]; dsimp only [β] at hsum_nn; exact mul_nonneg (by linarith only [hsum_nn]) ht_pos.le, ?_⟩
    rw [hwe, hwnorm, mul_pow, ht_sq]
    have hkey : a3 ^ 2 + a4 ^ 2 + a5 ^ 2 + β ^ 2 - 2 * β * s3 * (a3 + a4 + a5) ≤ (a3 + a4 + a5 - β) ^ 2 := by
      have hdiff : (a3 + a4 + a5 - β) ^ 2 - (a3 ^ 2 + a4 ^ 2 + a5 ^ 2 + β ^ 2 - 2 * β * s3 * (a3 + a4 + a5)) =
          2 * (d3 * d4 + d4 * d5 + d5 * d3 + β * (3 * s3 - 1) * (d3 + d4 + d5) + 3 * β ^ 2 * s3 * (2 * s3 - 1)) := by
        dsimp only [d3, d4, d5]; ring
      have hnonneg_s : 0 ≤ s3 * (β * (3 * s3 - 1) * (d3 + d4 + d5) + 3 * β ^ 2 * s3 * (2 * s3 - 1)) := by
        have h1 : β * (3 * s3 - 1) * (β * (1 - 3 * s3 ^ 2)) ≤ β * (3 * s3 - 1) * (s3 * (d3 + d4 + d5)) :=
          mul_le_mul_of_nonneg_left hdsum (by nlinarith only [hβ_pos, hs3_gt_third])
        have h2 : β * (3 * s3 - 1) * (β * (1 - 3 * s3 ^ 2)) + s3 * (3 * β ^ 2 * s3 * (2 * s3 - 1)) =
            -(β ^ 2 * (3 * s3 ^ 3 - 3 * s3 + 1)) := by ring
        rw [hcubic, mul_zero, neg_zero] at h2
        linarith only [h1, h2]
      have hnonneg2 : 0 ≤ β * (3 * s3 - 1) * (d3 + d4 + d5) + 3 * β ^ 2 * s3 * (2 * s3 - 1) := by
        nlinarith only [hnonneg_s, hs3_pos]
      have hdd : 0 ≤ d3 * d4 + d4 * d5 + d5 * d3 := by nlinarith only [hw3, hw4, hw5]
      linarith only [hdiff, hnonneg2, hdd]
    have hsum_eq : a3 + a4 + a5 + a6 = a3 + a4 + a5 - β := by dsimp only [β]; ring
    rw [hsum_eq]
    nlinarith only [hkey, hr2]

-- General elimination of K_{d-3} * M(K_3) in any dimension d >= 5
private lemma no_Km_MK3_of_nojoin {d : ℕ} {r2 : ℝ} {X : Finset (Space d)}
    (hd : 5 ≤ d) (hr2 : r2 < (1 : ℝ) / 2)
    (hnorm : ∀ x ∈ X, ‖x‖ ^ 2 = r2)
    (hdiam : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ 1)
    (hnojoin : ¬ ∃ A B : Finset (Space d),
      A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = X ∧
      ∀ a ∈ A, ∀ b ∈ B, dist a b = 1) :
    ¬ ∃ (K : Finset (Space d)) (v : Fin 7 → Space d),
      K ⊆ X ∧ K.card = d - 3 ∧
      (∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist x y = 1) ∧
      (∀ i : Fin 7, v i ∈ X) ∧
      dist (v 0) (v 3) = 1 ∧ dist (v 0) (v 4) = 1 ∧ dist (v 0) (v 6) = 1 ∧
      dist (v 1) (v 3) = 1 ∧ dist (v 1) (v 5) = 1 ∧ dist (v 1) (v 6) = 1 ∧
      dist (v 2) (v 4) = 1 ∧ dist (v 2) (v 5) = 1 ∧ dist (v 2) (v 6) = 1 ∧
      dist (v 3) (v 4) = 1 ∧ dist (v 3) (v 5) = 1 ∧ dist (v 4) (v 5) = 1 ∧
      dist (v 0) (v 5) < 1 ∧ dist (v 1) (v 4) < 1 ∧ dist (v 2) (v 3) < 1 ∧
      dist (v 3) (v 6) < 1 ∧ dist (v 4) (v 6) < 1 ∧ dist (v 5) (v 6) < 1 ∧
      (∀ x ∈ K, ∀ i : Fin 7, dist x (v i) = 1) := by
  rintro ⟨K, v, hKX, hKcard, hKcl, hvX, he03, he04, he06, he13, he15, he16, he24, he25, he26,
    he34, he35, he45, hn05, hn14, hn23, hn36, hn46, hn56, hjoin⟩
  let M : Finset (Space d) := Finset.univ.image v
  have hMX : M ⊆ X := by intro z hz; rcases Finset.mem_image.mp hz with ⟨i, -, rfl⟩; exact hvX i
  have hKne : K.Nonempty := Finset.card_pos.mp (by omega)
  have hMne : M.Nonempty := ⟨v 0, Finset.mem_image_of_mem v (Finset.mem_univ 0)⟩
  have hjoinKM : ∀ x ∈ K, ∀ y ∈ M, dist x y = 1 := by
    intro x hx y hy; rcases Finset.mem_image.mp hy with ⟨i, -, rfl⟩; exact hjoin x hx i
  obtain ⟨hKdim, hKpol⟩ := clique_lift_dim_and_conePolar hr2 (fun x hx => hnorm x (hKX hx)) hKcl
  let UK : Submodule ℝ (Space (d + 1)) := Submodule.span ℝ ((liftVec r2) '' (K : Set (Space d)))
  let UM : Submodule ℝ (Space (d + 1)) := Submodule.span ℝ ((liftVec r2) '' (M : Set (Space d)))
  have hUK_UM_orth : ∀ u ∈ UK, ∀ w ∈ UM, ⟪u, w⟫ = 0 := by
    intro u hu w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨a, ha, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨y, hy, rfl⟩
        rw [liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm a (hKX ha)) (hnorm y (hMX hy)),
          hjoinKM a ha y hy]; norm_num
      · simp
      · intro y1 y2 _ _ h1 h2; rw [inner_add_right, h1, h2, add_zero]
      · intro r y _ h1; rw [real_inner_smul_right, h1, mul_zero]
    · simp
    · intro x1 x2 _ _ h1 h2; rw [inner_add_left, h1, h2, add_zero]
    · intro r x _ h1; rw [real_inner_smul_left, h1, mul_zero]
  have hdisj_U : Disjoint UK UM := by
    rw [Submodule.disjoint_def]
    intro z hzK hzM; exact inner_self_eq_zero.mp (hUK_UM_orth z hzK z hzM)
  have hdim_sum_le : Module.finrank ℝ UK + Module.finrank ℝ UM ≤ d + 1 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq UK UM
    rw [disjoint_iff.mp hdisj_U, finrank_bot, add_zero] at h
    have hle := Submodule.finrank_le (UK ⊔ UM)
    rw [finrank_euclideanSpace_fin, h] at hle; exact hle
  have hUM_le4 : Module.finrank ℝ UM ≤ 4 := by rw [hKdim, hKcard] at hdim_sum_le; omega
  obtain ⟨hMdim, hMpol⟩ := mk3_lift_dim_and_conePolar hr2 (fun i => hnorm (v i) (hvX i))
    he03 he04 he06 he13 he15 he16 he24 he25 he26 he34 he35 he45
    hn05 hn14 hn23 hn36 hn46 hn56 hUM_le4
  have hdim_eq : Module.finrank ℝ UK + Module.finrank ℝ UM = d + 1 := by
    rw [hKdim, hKcard, hMdim]; omega
  exact hnojoin (cone_polar_join_saturation hr2 hKX hMX hKne hMne hnorm hdiam hjoinKM hdim_eq hKpol hMpol)

-- General elimination of K_{d-5} * C_5 * C_5 in any dimension d >= 6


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

private lemma moser_partB_alg {r2 S_ip : ℝ}
    (hr2_third : (1 : ℝ) / 3 < r2) (hr2_lt_38 : r2 < (3 : ℝ) / 8)
    (hS_eq : (2 * (2 * r2 - 1) / (4 * r2 - 1)) ^ 2 * S_ip =
      (4 * r2 - 3) * (8 * r2 - 3) / (2 * (4 * r2 - 1)))
    (hnn : 0 ≤ (2 * (2 * r2 - 1) / (4 * r2 - 1) * S_ip - 4 * (r2 - (1 : ℝ) / 2)) ^ 2 -
      (2 * (2 * r2 - 1) / (4 * r2 - 1)) ^ 2 *
        ((4 * (1 - 1 / (4 * r2)) - 1) -
          (S_ip - 4 * ((r2 - (1 : ℝ) / 2) / r2) ^ 2 * r2) ^ 2 / (4 * (1 - 1 / (4 * r2)) - 1))) :
    0 ≤ 16 * r2 ^ 2 - 20 * r2 + 5 := by
  let e : ℝ := r2 - (1 : ℝ) / 2
  let alpha : ℝ := e / r2
  let rN2 : ℝ := 1 - 1 / (4 * r2)
  let m2 : ℝ := 4 * rN2 - 1
  let lam : ℝ := 2 * (2 * r2 - 1) / (4 * r2 - 1)
  have hr2_pos : 0 < r2 := by linarith only [hr2_third]
  have hr2_ne : r2 ≠ 0 := hr2_pos.ne'
  have h4r_pos : 0 < 4 * r2 - 1 := by linarith only [hr2_third]
  have h4r_ne : 4 * r2 - 1 ≠ 0 := h4r_pos.ne'
  have h2r_ne : 2 * r2 - 1 ≠ 0 := by linarith only [hr2_lt_38]
  have h3r_ne : 3 * r2 - 1 ≠ 0 := by linarith only [hr2_third]
  have h2r2_ne : (2 * r2 - 1) ^ 2 ≠ 0 := pow_ne_zero 2 h2r_ne
  have h8_2r2_ne : 8 * (2 * r2 - 1) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) h2r2_ne
  have h8r_2r2_ne : 8 * r2 * (2 * r2 - 1) ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hr2_ne) h2r2_ne
  have h16_2r2_ne : 16 * (2 * r2 - 1) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) h2r2_ne
  have h16_den_ne : 16 * (2 * r2 - 1) ^ 2 * (3 * r2 - 1) ≠ 0 := mul_ne_zero h16_2r2_ne h3r_ne
  have h4_tot_ne : 4 * r2 * (4 * r2 - 1) ^ 2 * (2 * r2 - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hr2_ne) (pow_ne_zero 2 h4r_ne)) h2r2_ne
  have hlam_m : lam * (4 * r2 - 1) = 2 * (2 * r2 - 1) := div_mul_cancel₀ _ h4r_ne
  have halpha_m : alpha * r2 = e := div_mul_cancel₀ _ hr2_ne
  have hrN2_eq : rN2 = (4 * r2 - 1) / (4 * r2) := by
    dsimp only [rN2]; rw [eq_div_iff (by linarith only [hr2_pos] : 4 * r2 ≠ 0), sub_mul, one_mul,
      div_mul_cancel₀ _ (by linarith only [hr2_pos] : 4 * r2 ≠ 0)]
  have hm2_eq : m2 = (3 * r2 - 1) / r2 := by
    dsimp only [m2]; rw [hrN2_eq, eq_div_iff hr2_ne, sub_mul, one_mul, mul_div_assoc',
      show 4 * (4 * r2 - 1) / (4 * r2) * r2 = 4 * r2 - 1 by
        rw [div_mul_eq_mul_div, div_eq_iff (by linarith only [hr2_pos] : 4 * r2 ≠ 0)]; ring]
    ring
  have hS_val : S_ip = (4 * r2 - 3) * (4 * r2 - 1) * (8 * r2 - 3) / (8 * (2 * r2 - 1) ^ 2) := by
    rw [eq_div_iff h8_2r2_ne]
    have h2 := congrArg (· * (2 * (4 * r2 - 1) ^ 2)) hS_eq
    have hL : lam ^ 2 * S_ip * (2 * (4 * r2 - 1) ^ 2) = S_ip * (2 * (lam * (4 * r2 - 1)) ^ 2) := by ring
    have hR : (4 * r2 - 3) * (8 * r2 - 3) / (2 * (4 * r2 - 1)) * (2 * (4 * r2 - 1) ^ 2) =
        ((4 * r2 - 3) * (8 * r2 - 3) / (2 * (4 * r2 - 1)) * (2 * (4 * r2 - 1))) * (4 * r2 - 1) := by ring
    change lam ^ 2 * S_ip * (2 * (4 * r2 - 1) ^ 2) = _ at h2
    rw [hL, hR, hlam_m, div_mul_cancel₀ _ (by linarith only [h4r_pos] : 2 * (4 * r2 - 1) ≠ 0)] at h2
    linarith only [h2]
  have hu34 : S_ip - 4 * alpha ^ 2 * r2 =
      (80 * r2 ^ 3 - 120 * r2 ^ 2 + 55 * r2 - 8) / (8 * r2 * (2 * r2 - 1) ^ 2) := by
    rw [hS_val, eq_div_iff h8r_2r2_ne]
    have hstep : ((4 * r2 - 3) * (4 * r2 - 1) * (8 * r2 - 3) / (8 * (2 * r2 - 1) ^ 2) - 4 * alpha ^ 2 * r2) *
        (8 * r2 * (2 * r2 - 1) ^ 2) =
        ((4 * r2 - 3) * (4 * r2 - 1) * (8 * r2 - 3) / (8 * (2 * r2 - 1) ^ 2) * (8 * (2 * r2 - 1) ^ 2)) * r2 -
        32 * (alpha * r2) ^ 2 * (2 * r2 - 1) ^ 2 := by ring
    rw [hstep, div_mul_cancel₀ _ h8_2r2_ne, halpha_m]; dsimp only [e]; ring
  have htermS : lam * S_ip - 4 * e = -(4 * r2 - 1) / (4 * (2 * r2 - 1)) := by
    rw [hS_val, eq_div_iff (by linarith only [hr2_lt_38] : 4 * (2 * r2 - 1) ≠ 0)]
    have hstep : (lam * ((4 * r2 - 3) * (4 * r2 - 1) * (8 * r2 - 3) / (8 * (2 * r2 - 1) ^ 2)) - 4 * e) *
        (4 * (2 * r2 - 1)) * (2 * r2 - 1) =
        (lam * (4 * r2 - 1)) * ((4 * r2 - 3) * (8 * r2 - 3) / (8 * (2 * r2 - 1) ^ 2) * (8 * (2 * r2 - 1) ^ 2)) / 2 -
        16 * e * (2 * r2 - 1) ^ 2 := by ring
    have hstep2 : (lam * ((4 * r2 - 3) * (4 * r2 - 1) * (8 * r2 - 3) / (8 * (2 * r2 - 1) ^ 2)) - 4 * e) *
        (4 * (2 * r2 - 1)) * (2 * r2 - 1) = -(4 * r2 - 1) * (2 * r2 - 1) := by
      rw [hstep, hlam_m, div_mul_cancel₀ _ h8_2r2_ne]; dsimp only [e]; ring
    exact mul_right_cancel₀ h2r_ne hstep2
  have htermD2 : lam ^ 2 * (m2 - (S_ip - 4 * alpha ^ 2 * r2) ^ 2 / m2) =
      (176 * r2 ^ 3 - 248 * r2 ^ 2 + 111 * r2 - 16) / (16 * (2 * r2 - 1) ^ 2 * (3 * r2 - 1)) := by
    rw [hu34, hm2_eq, eq_div_iff h16_den_ne]
    have hinner_d : ((3 * r2 - 1) / r2 -
        ((80 * r2 ^ 3 - 120 * r2 ^ 2 + 55 * r2 - 8) / (8 * r2 * (2 * r2 - 1) ^ 2)) ^ 2 / ((3 * r2 - 1) / r2)) *
        (64 * r2 * (2 * r2 - 1) ^ 4 * (3 * r2 - 1)) =
        r2 * (4 * r2 - 1) ^ 2 * (176 * r2 ^ 3 - 248 * r2 ^ 2 + 111 * r2 - 16) := by
      have hstep1 : ((3 * r2 - 1) / r2) * (64 * r2 * (2 * r2 - 1) ^ 4 * (3 * r2 - 1)) =
          ((3 * r2 - 1) / r2 * r2) * (64 * (2 * r2 - 1) ^ 4 * (3 * r2 - 1)) := by ring
      have hstep2 : (((80 * r2 ^ 3 - 120 * r2 ^ 2 + 55 * r2 - 8) / (8 * r2 * (2 * r2 - 1) ^ 2)) ^ 2 / ((3 * r2 - 1) / r2)) *
          (64 * r2 * (2 * r2 - 1) ^ 4 * (3 * r2 - 1)) =
          (80 * r2 ^ 3 - 120 * r2 ^ 2 + 55 * r2 - 8) ^ 2 := by
        have hden2 : (3 * r2 - 1) / r2 ≠ 0 := div_ne_zero h3r_ne hr2_ne
        rw [div_mul_eq_mul_div, div_eq_iff hden2, div_pow]
        have hsub : (80 * r2 ^ 3 - 120 * r2 ^ 2 + 55 * r2 - 8) ^ 2 / (8 * r2 * (2 * r2 - 1) ^ 2) ^ 2 *
            (64 * r2 * (2 * r2 - 1) ^ 4 * (3 * r2 - 1)) * r2 =
            (80 * r2 ^ 3 - 120 * r2 ^ 2 + 55 * r2 - 8) ^ 2 / (8 * r2 * (2 * r2 - 1) ^ 2) ^ 2 *
            (8 * r2 * (2 * r2 - 1) ^ 2) ^ 2 * (3 * r2 - 1) := by ring
        have hsub2 : (80 * r2 ^ 3 - 120 * r2 ^ 2 + 55 * r2 - 8) ^ 2 * ((3 * r2 - 1) / r2) * r2 =
            (80 * r2 ^ 3 - 120 * r2 ^ 2 + 55 * r2 - 8) ^ 2 * ((3 * r2 - 1) / r2 * r2) := by ring
        apply mul_right_cancel₀ hr2_ne
        rw [hsub, div_mul_cancel₀ _ (pow_ne_zero 2 h8r_2r2_ne), hsub2, div_mul_cancel₀ _ hr2_ne]
      rw [sub_mul, hstep1, div_mul_cancel₀ _ hr2_ne, hstep2]; ring
    have hmul_tot : lam ^ 2 * ((3 * r2 - 1) / r2 -
        ((80 * r2 ^ 3 - 120 * r2 ^ 2 + 55 * r2 - 8) / (8 * r2 * (2 * r2 - 1) ^ 2)) ^ 2 / ((3 * r2 - 1) / r2)) *
        (16 * (2 * r2 - 1) ^ 2 * (3 * r2 - 1)) * (4 * r2 * (4 * r2 - 1) ^ 2 * (2 * r2 - 1) ^ 2) =
        (176 * r2 ^ 3 - 248 * r2 ^ 2 + 111 * r2 - 16) * (4 * r2 * (4 * r2 - 1) ^ 2 * (2 * r2 - 1) ^ 2) := by
      have hL : lam ^ 2 * ((3 * r2 - 1) / r2 -
          ((80 * r2 ^ 3 - 120 * r2 ^ 2 + 55 * r2 - 8) / (8 * r2 * (2 * r2 - 1) ^ 2)) ^ 2 / ((3 * r2 - 1) / r2)) *
          (16 * (2 * r2 - 1) ^ 2 * (3 * r2 - 1)) * (4 * r2 * (4 * r2 - 1) ^ 2 * (2 * r2 - 1) ^ 2) =
          (lam * (4 * r2 - 1)) ^ 2 * (((3 * r2 - 1) / r2 -
            ((80 * r2 ^ 3 - 120 * r2 ^ 2 + 55 * r2 - 8) / (8 * r2 * (2 * r2 - 1) ^ 2)) ^ 2 / ((3 * r2 - 1) / r2)) *
            (64 * r2 * (2 * r2 - 1) ^ 4 * (3 * r2 - 1))) := by ring
      rw [hL, hlam_m, hinner_d]; ring
    exact mul_right_cancel₀ h4_tot_ne hmul_tot
  have hnn' : 0 ≤ (lam * S_ip - 4 * e) ^ 2 - lam ^ 2 * (m2 - (S_ip - 4 * alpha ^ 2 * r2) ^ 2 / m2) := hnn
  rw [htermS, htermD2] at hnn'
  have hden_pos : 0 < 16 * (2 * r2 - 1) ^ 2 * (3 * r2 - 1) := by
    have h1 : 0 < (2 * r2 - 1) ^ 2 := sq_pos_of_ne_zero h2r_ne
    nlinarith only [h1, hr2_third]
  have hmul_final : ((-(4 * r2 - 1) / (4 * (2 * r2 - 1))) ^ 2 -
      (176 * r2 ^ 3 - 248 * r2 ^ 2 + 111 * r2 - 16) / (16 * (2 * r2 - 1) ^ 2 * (3 * r2 - 1))) *
      (16 * (2 * r2 - 1) ^ 2 * (3 * r2 - 1)) =
      -(8 * r2 - 3) * (16 * r2 ^ 2 - 20 * r2 + 5) := by
    rw [sub_mul, div_mul_cancel₀ _ hden_pos.ne', div_pow]
    have h1 : (-(4 * r2 - 1)) ^ 2 / (4 * (2 * r2 - 1)) ^ 2 * (16 * (2 * r2 - 1) ^ 2 * (3 * r2 - 1)) =
        ((-(4 * r2 - 1)) ^ 2 / (16 * (2 * r2 - 1) ^ 2) * (16 * (2 * r2 - 1) ^ 2)) * (3 * r2 - 1) := by
      have : (4 * (2 * r2 - 1)) ^ 2 = 16 * (2 * r2 - 1) ^ 2 := by ring
      rw [this]; ring
    rw [h1, div_mul_cancel₀ _ h16_2r2_ne]; ring
  have hnum_nn : 0 ≤ -(8 * r2 - 3) * (16 * r2 ^ 2 - 20 * r2 + 5) := by
    have := mul_nonneg hnn' hden_pos.le
    linarith only [hmul_final, this]
  have h83 : 0 < -(8 * r2 - 3) := by linarith only [hr2_lt_38]
  nlinarith only [hnum_nn, h83]

private lemma moser_partA_alg {r2 : ℝ}
    (hr2_third : (1 : ℝ) / 3 < r2) (hr2_lt_38 : r2 < (3 : ℝ) / 8)
    (h2 : (2 * (2 * r2 - 1) / (4 * r2 - 1)) ^ 2 *
      ((1 - 1 / (2 * (1 - 1 / (4 * r2)))) * (4 * (1 - 1 / (4 * r2)) - 1) +
        4 * ((r2 - (1 : ℝ) / 2) / r2) ^ 2 * r2) <
      (4 * r2 - 3) * (8 * r2 - 3) / (2 * (4 * r2 - 1))) :
    16 * r2 ^ 2 - 20 * r2 + 5 < 0 := by
  let e : ℝ := r2 - (1 : ℝ) / 2
  let alpha : ℝ := e / r2
  let rN2 : ℝ := 1 - 1 / (4 * r2)
  let m2 : ℝ := 4 * rN2 - 1
  let lam : ℝ := 2 * (2 * r2 - 1) / (4 * r2 - 1)
  have hr2_pos : 0 < r2 := by linarith only [hr2_third]
  have hr2_ne : r2 ≠ 0 := hr2_pos.ne'
  have h4r_pos : 0 < 4 * r2 - 1 := by linarith only [hr2_third]
  have h4r_ne : 4 * r2 - 1 ≠ 0 := h4r_pos.ne'
  have hlam_m : lam * (4 * r2 - 1) = 2 * (2 * r2 - 1) := div_mul_cancel₀ _ h4r_ne
  have halpha_m : alpha * r2 = e := div_mul_cancel₀ _ hr2_ne
  have hrN2_eq : rN2 = (4 * r2 - 1) / (4 * r2) := by
    dsimp only [rN2]; rw [eq_div_iff (by linarith only [hr2_pos] : 4 * r2 ≠ 0), sub_mul, one_mul,
      div_mul_cancel₀ _ (by linarith only [hr2_pos] : 4 * r2 ≠ 0)]
  have hm2_eq : m2 = (3 * r2 - 1) / r2 := by
    dsimp only [m2]; rw [hrN2_eq, eq_div_iff hr2_ne, sub_mul, one_mul, mul_div_assoc',
      show 4 * (4 * r2 - 1) / (4 * r2) * r2 = 4 * r2 - 1 by
        rw [div_mul_eq_mul_div, div_eq_iff (by linarith only [hr2_pos] : 4 * r2 ≠ 0)]; ring]
    ring
  have hinner : (1 - 1 / (2 * rN2)) * m2 + 4 * alpha ^ 2 * r2 = (2 * r2 - 1) * (8 * r2 - 3) / (4 * r2 - 1) := by
    have h2rN_m : (1 - 1 / (2 * rN2)) * (4 * r2 - 1) = 2 * r2 - 1 := by
      rw [hrN2_eq, sub_mul, one_mul]
      have hdiv : 1 / (2 * ((4 * r2 - 1) / (4 * r2))) * (4 * r2 - 1) = 2 * r2 := by
        have hden : 2 * ((4 * r2 - 1) / (4 * r2)) ≠ 0 := by
          rw [mul_div_assoc']; exact div_ne_zero (by linarith only [h4r_pos]) (by linarith only [hr2_pos])
        rw [one_div, inv_mul_eq_iff_eq_mul₀ hden]
        have : 2 * ((4 * r2 - 1) / (4 * r2)) * (2 * r2) = (4 * r2 - 1) / (4 * r2) * (4 * r2) := by ring
        rw [this, div_mul_cancel₀ _ (by linarith only [hr2_pos] : 4 * r2 ≠ 0)]
      rw [hdiv]; ring
    rw [eq_div_iff h4r_ne, add_mul, mul_comm _ m2, mul_assoc, h2rN_m, hm2_eq]
    have hmul_r2 : ((3 * r2 - 1) / r2 * (2 * r2 - 1) + 4 * alpha ^ 2 * r2 * (4 * r2 - 1) -
        (2 * r2 - 1) * (8 * r2 - 3)) * r2 = 0 := by
      have hstep : ((3 * r2 - 1) / r2 * (2 * r2 - 1) + 4 * alpha ^ 2 * r2 * (4 * r2 - 1) -
          (2 * r2 - 1) * (8 * r2 - 3)) * r2 =
          ((3 * r2 - 1) / r2 * r2) * (2 * r2 - 1) + 4 * (alpha * r2) ^ 2 * (4 * r2 - 1) -
          (2 * r2 - 1) * (8 * r2 - 3) * r2 := by ring
      rw [hstep, div_mul_cancel₀ _ hr2_ne, halpha_m]; dsimp only [e]; ring
    linarith only [(mul_eq_zero.mp hmul_r2).resolve_right hr2_ne]
  have h2_lt : lam ^ 2 * ((1 - 1 / (2 * rN2)) * m2 + 4 * alpha ^ 2 * r2) <
      (4 * r2 - 3) * (8 * r2 - 3) / (2 * (4 * r2 - 1)) := h2
  rw [hinner] at h2_lt
  have hdiff : ((4 * r2 - 3) * (8 * r2 - 3) / (2 * (4 * r2 - 1)) -
      lam ^ 2 * ((2 * r2 - 1) * (8 * r2 - 3) / (4 * r2 - 1))) * (2 * (4 * r2 - 1) ^ 3) =
      (8 * r2 - 3) * (16 * r2 ^ 2 - 20 * r2 + 5) := by
    have hstep : ((4 * r2 - 3) * (8 * r2 - 3) / (2 * (4 * r2 - 1)) -
        lam ^ 2 * ((2 * r2 - 1) * (8 * r2 - 3) / (4 * r2 - 1))) * (2 * (4 * r2 - 1) ^ 3) =
        ((4 * r2 - 3) * (8 * r2 - 3) / (2 * (4 * r2 - 1)) * (2 * (4 * r2 - 1))) * (4 * r2 - 1) ^ 2 -
        2 * (lam * (4 * r2 - 1)) ^ 2 * ((2 * r2 - 1) * (8 * r2 - 3) / (4 * r2 - 1) * (4 * r2 - 1)) := by ring
    rw [hstep, div_mul_cancel₀ _ (by linarith only [h4r_pos] : 2 * (4 * r2 - 1) ≠ 0),
      hlam_m, div_mul_cancel₀ _ h4r_ne]; ring
  have h2' : 0 < (4 * r2 - 3) * (8 * r2 - 3) / (2 * (4 * r2 - 1)) -
      lam ^ 2 * ((2 * r2 - 1) * (8 * r2 - 3) / (4 * r2 - 1)) := by linarith only [h2_lt]
  have hden : 0 < 2 * (4 * r2 - 1) ^ 3 := mul_pos two_pos (pow_pos h4r_pos 3)
  have hpos : 0 < (8 * r2 - 3) * (16 * r2 ^ 2 - 20 * r2 + 5) := by
    have := mul_pos h2' hden; linarith only [hdiff, this]
  have h83 : 8 * r2 - 3 < 0 := by linarith only [hr2_lt_38]
  nlinarith only [hpos, h83]

private lemma no_moser_sphere3 {r2 : ℝ} (hr2 : r2 < (1 : ℝ) / 2)
    {v0 v1 v2 v3 v4 v5 v6 : Space 3}
    (h05 : v0 ≠ v5) (h06 : v0 ≠ v6)
    (h13 : v1 ≠ v3) (h14 : v1 ≠ v4) (h23 : v2 ≠ v3) (h24 : v2 ≠ v4)
    (hn0 : ‖v0‖ ^ 2 = r2) (hn1 : ‖v1‖ ^ 2 = r2) (hn2 : ‖v2‖ ^ 2 = r2)
    (hn3 : ‖v3‖ ^ 2 = r2) (hn4 : ‖v4‖ ^ 2 = r2) (hn5 : ‖v5‖ ^ 2 = r2) (hn6 : ‖v6‖ ^ 2 = r2)
    (he01 : dist v0 v1 = 1) (he02 : dist v0 v2 = 1) (he03 : dist v0 v3 = 1) (he04 : dist v0 v4 = 1)
    (he12 : dist v1 v2 = 1) (he16 : dist v1 v6 = 1) (he26 : dist v2 v6 = 1)
    (he34 : dist v3 v4 = 1) (he35 : dist v3 v5 = 1) (he45 : dist v4 v5 = 1)
    (he56 : dist v5 v6 = 1)
    (hnoK4 : dist v0 v6 < 1)
    (hd13 : dist v1 v3 ≤ 1) (hd14 : dist v1 v4 ≤ 1) (hd23 : dist v2 v3 ≤ 1) (hd24 : dist v2 v4 ≤ 1)
    (hd15 : dist v1 v5 ≤ 1) (hd25 : dist v2 v5 ≤ 1) : False := by
  have hip : ∀ u v : Space 3, ‖u‖ ^ 2 = r2 → ‖v‖ ^ 2 = r2 → dist u v = 1 → ⟪u, v⟫ = r2 - (1 : ℝ) / 2 := by
    intro u v hu hv hd
    have h1 : ‖u - v‖ ^ 2 = 1 := by rw [← dist_eq_norm, hd]; norm_num
    have h2 := norm_sub_sq_real u v; linarith only [h1, h2, hu, hv]
  have hip_le : ∀ u v : Space 3, ‖u‖ ^ 2 = r2 → ‖v‖ ^ 2 = r2 → dist u v ≤ 1 → r2 - (1 : ℝ) / 2 ≤ ⟪u, v⟫ := by
    intro u v hu hv hd
    have h1 : ‖u - v‖ ^ 2 ≤ 1 := by rw [← dist_eq_norm]; nlinarith only [hd, dist_nonneg (x := u) (y := v)]
    have h2 := norm_sub_sq_real u v; linarith only [h1, h2, hu, hv]
  obtain ⟨hr2_third, hD1, htip06⟩ := diamond_linear_id hr2 h06 hn1 hn2 hn0 hn6 he12
    (by rw [dist_comm]; exact he01) (by rw [dist_comm]; exact he02) he16 he26
  obtain ⟨_, hD2, htip05⟩ := diamond_linear_id hr2 h05 hn3 hn4 hn0 hn5 he34
    (by rw [dist_comm]; exact he03) (by rw [dist_comm]; exact he04) he35 he45
  have hr2_pos : 0 < r2 := by linarith only [hr2_third]
  have hr2_ne : r2 ≠ 0 := hr2_pos.ne'
  have h4r_pos : 0 < 4 * r2 - 1 := by linarith only [hr2_third]
  have h4r_ne : 4 * r2 - 1 ≠ 0 := h4r_pos.ne'
  have hr2_lt_38 : r2 < (3 : ℝ) / 8 := by
    have hlt : r2 - (1 : ℝ) / 2 < ⟪v0, v6⟫ := by
      have h1 : ‖v0 - v6‖ ^ 2 < 1 := by rw [← dist_eq_norm]; nlinarith only [hnoK4, dist_nonneg (x := v0) (y := v6)]
      have h2 := norm_sub_sq_real v0 v6; linarith only [h1, h2, hn0, hn6]
    rw [htip06] at hlt
    have hmul : ((4 * r2 ^ 2 - 7 * r2 + 2) / (4 * r2 - 1) - (r2 - (1 : ℝ) / 2)) * (4 * r2 - 1) = (3 - 8 * r2) / 2 := by
      field_simp [h4r_ne]; ring
    have hpos : 0 < ((4 * r2 ^ 2 - 7 * r2 + 2) / (4 * r2 - 1) - (r2 - (1 : ℝ) / 2)) * (4 * r2 - 1) :=
      mul_pos (by linarith only [hlt]) h4r_pos
    linarith only [hmul, hpos]
  let e : ℝ := r2 - (1 : ℝ) / 2
  let alpha : ℝ := e / r2
  let rN2 : ℝ := 1 - 1 / (4 * r2)
  let m2 : ℝ := 4 * rN2 - 1
  let eN : ℝ := rN2 - (1 : ℝ) / 2
  let lam : ℝ := 2 * (2 * r2 - 1) / (4 * r2 - 1)
  have hrN2_gt : (1 : ℝ) / 4 < rN2 := by
    have hmul : (rN2 - (1 : ℝ) / 4) * (4 * r2) = 3 * r2 - 1 := by dsimp only [rN2]; field_simp [hr2_ne]; ring
    have hpos : 0 < (rN2 - (1 : ℝ) / 4) * (4 * r2) := by linarith only [hmul, hr2_third]
    nlinarith only [hpos, hr2_pos]
  have hrN2_lt : rN2 < (1 : ℝ) / 3 := by
    have hmul : ((1 : ℝ) / 3 - rN2) * (12 * r2) = 3 - 8 * r2 := by dsimp only [rN2]; field_simp [hr2_ne]; ring
    have hpos : 0 < ((1 : ℝ) / 3 - rN2) * (12 * r2) := by linarith only [hmul, hr2_lt_38]
    nlinarith only [hpos, hr2_pos]
  have hrN2_ne : rN2 ≠ 0 := by linarith only [hrN2_gt]
  have hm2_pos : 0 < m2 := by dsimp only [m2]; linarith only [hrN2_gt]
  have hm2_ne : m2 ≠ 0 := hm2_pos.ne'
  let y1 : Space 3 := v1 - alpha • v0
  let y2 : Space 3 := v2 - alpha • v0
  let y3 : Space 3 := v3 - alpha • v0
  let y4 : Space 3 := v4 - alpha • v0
  have hy_orth : ∀ x : Space 3, ‖x‖ ^ 2 = r2 → dist v0 x = 1 → ⟪x - alpha • v0, v0⟫ = 0 := by
    intro x hnx hd
    have hx0 : ⟪x, v0⟫ = r2 - (1 : ℝ) / 2 := by rw [real_inner_comm]; exact hip v0 x hn0 hnx hd
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn0, hx0]
    dsimp only [alpha, e]
    have hmul : (r2 - (1 : ℝ) / 2 - (r2 - 1 / 2) / r2 * r2) * r2 = 0 := by field_simp [hr2_ne]; ring
    exact (mul_eq_zero.mp hmul).resolve_right hr2_ne
  have hy_ip : ∀ x z : Space 3, ‖x‖ ^ 2 = r2 → ‖z‖ ^ 2 = r2 → dist v0 x = 1 → dist v0 z = 1 →
      ⟪x - alpha • v0, z - alpha • v0⟫ = ⟪x, z⟫ - alpha ^ 2 * r2 := by
    intro x z hnx hnz hdx hdz
    have hx0 : ⟪x, v0⟫ = r2 - (1 : ℝ) / 2 := by rw [real_inner_comm]; exact hip v0 x hn0 hnx hdx
    have hz0 : ⟪v0, z⟫ = r2 - (1 : ℝ) / 2 := hip v0 z hn0 hnz hdz
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hn0, hx0, hz0]
    dsimp only [alpha, e]
    have hmul : ((⟪x, z⟫ - (r2 - 1 / 2) / r2 * (r2 - 1 / 2) -
        ((r2 - 1 / 2) / r2 * (r2 - 1 / 2) - (r2 - 1 / 2) / r2 * ((r2 - 1 / 2) / r2 * r2))) -
        (⟪x, z⟫ - ((r2 - 1 / 2) / r2) ^ 2 * r2)) * r2 ^ 2 = 0 := by
      field_simp [hr2_ne]; ring
    linarith only [(mul_eq_zero.mp hmul).resolve_right (sq_pos_of_pos hr2_pos).ne']
  have hy_norm : ∀ x : Space 3, ‖x‖ ^ 2 = r2 → dist v0 x = 1 → ‖x - alpha • v0‖ ^ 2 = rN2 := by
    intro x hnx hdx
    rw [← real_inner_self_eq_norm_sq, hy_ip x x hnx hnx hdx hdx, real_inner_self_eq_norm_sq, hnx]
    dsimp only [alpha, e, rN2]
    have hmul : ((r2 - ((r2 - 1 / 2) / r2) ^ 2 * r2) - (1 - 1 / (4 * r2))) * (4 * r2 ^ 2) = 0 := by
      field_simp [hr2_ne]; ring
    linarith only [(mul_eq_zero.mp hmul).resolve_right (by positivity : (4 * r2 ^ 2) ≠ 0)]
  have hy_dist : ∀ x z : Space 3, ‖(x - alpha • v0) - (z - alpha • v0)‖ ^ 2 = dist x z ^ 2 := by
    intro x z; rw [show (x - alpha • v0) - (z - alpha • v0) = x - z by abel, dist_eq_norm]
  have hy1n : ‖y1‖ ^ 2 = rN2 := hy_norm v1 hn1 he01
  have hy2n : ‖y2‖ ^ 2 = rN2 := hy_norm v2 hn2 he02
  have hy3n : ‖y3‖ ^ 2 = rN2 := hy_norm v3 hn3 he03
  have hy4n : ‖y4‖ ^ 2 = rN2 := hy_norm v4 hn4 he04
  have hy12_ip : ⟪y1, y2⟫ = eN := by
    have h := hy_dist v1 v2; rw [he12, norm_sub_sq_real, hy1n, hy2n] at h; dsimp only [eN]; linarith only [h]
  have hy34_ip : ⟪y3, y4⟫ = eN := by
    have h := hy_dist v3 v4; rw [he34, norm_sub_sq_real, hy3n, hy4n] at h; dsimp only [eN]; linarith only [h]
  have hy_le : ∀ x z : Space 3, ‖x‖ ^ 2 = r2 → ‖z‖ ^ 2 = r2 → dist v0 x = 1 → dist v0 z = 1 →
      dist x z ≤ 1 → eN ≤ ⟪x - alpha • v0, z - alpha • v0⟫ := by
    intro x z hnx hnz hdx hdz hxz
    have h := hy_dist x z
    have hle1 : dist x z ^ 2 ≤ 1 := by nlinarith only [hxz, dist_nonneg (x := x) (y := z)]
    rw [norm_sub_sq_real, hy_norm x hnx hdx, hy_norm z hnz hdz] at h
    dsimp only [eN]; linarith only [h, hle1]
  let u : Space 3 := y1 + y2
  let w : Space 3 := y1 - y2
  have hu_sq : ‖u‖ ^ 2 = m2 := by
    dsimp only [u, m2]; rw [norm_add_sq_real, hy1n, hy2n, hy12_ip]; dsimp only [eN]; ring
  have hw_sq : ‖w‖ ^ 2 = 1 := by
    dsimp only [w]; rw [norm_sub_sq_real, hy1n, hy2n, hy12_ip]; dsimp only [eN]; ring
  have huw : ⟪u, w⟫ = 0 := by
    have hdiff_sq : ∀ p q : Space 3, ⟪p + q, p - q⟫ = ‖p‖ ^ 2 - ‖q‖ ^ 2 := fun p q => by
      rw [inner_add_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm p q]; ring
    dsimp only [u, w]; rw [hdiff_sq y1 y2, hy1n, hy2n, sub_self]
  have hwu : ⟪w, u⟫ = 0 := by rw [real_inner_comm]; exact huw
  have hu0 : ⟪u, v0⟫ = 0 := by dsimp only [u]; rw [inner_add_left, hy_orth v1 hn1 he01, hy_orth v2 hn2 he02, add_zero]
  have hw0 : ⟪w, v0⟫ = 0 := by dsimp only [w]; rw [inner_sub_left, hy_orth v1 hn1 he01, hy_orth v2 hn2 he02, sub_self]
  have h0u : ⟪v0, u⟫ = 0 := by rw [real_inner_comm]; exact hu0
  have h0w : ⟪v0, w⟫ = 0 := by rw [real_inner_comm]; exact hw0
  have hexp2 : ∀ z : Space 3, ⟪z, v0⟫ = 0 → z = (⟪z, u⟫ / m2) • u + ⟪z, w⟫ • w := by
    intro z hz0
    let r : Space 3 := z - ((⟪z, u⟫ / m2) • u + ⟪z, w⟫ • w)
    have hli : LinearIndependent ℝ ![u, w, v0] := by
      rw [Fintype.linearIndependent_iff]
      intro β hβ
      have hsum : β 0 • u + β 1 • w + β 2 • v0 = 0 := by simpa [Fin.sum_univ_three] using hβ
      have du : β 0 * m2 = 0 := by
        have h := congrArg (fun x => ⟪x, u⟫) hsum
        simp only [inner_add_left, real_inner_smul_left, inner_zero_left, real_inner_self_eq_norm_sq,
          hu_sq, hwu, h0u] at h; linarith only [h]
      have dw : β 1 = 0 := by
        have h := congrArg (fun x => ⟪x, w⟫) hsum
        simp only [inner_add_left, real_inner_smul_left, inner_zero_left, real_inner_self_eq_norm_sq,
          hw_sq, huw, h0w] at h; linarith only [h]
      have dv : β 2 * r2 = 0 := by
        have h := congrArg (fun x => ⟪x, v0⟫) hsum
        simp only [inner_add_left, real_inner_smul_left, inner_zero_left, real_inner_self_eq_norm_sq,
          hn0, hu0, hw0] at h; linarith only [h]
      intro i; fin_cases i
      · exact (mul_eq_zero.mp du).resolve_right hm2_ne
      · exact dw
      · exact (mul_eq_zero.mp dv).resolve_right hr2_ne
    have htop : Submodule.span ℝ (Set.range ![u, w, v0]) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq; rw [finrank_span_eq_card hli, finrank_euclideanSpace_fin]; simp
    have hru : ⟪r, u⟫ = 0 := by
      simp only [r, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        hu_sq, hwu]
      have hmul : (⟪z, u⟫ - (⟪z, u⟫ / m2 * m2 + ⟪z, w⟫ * 0)) * m2 = 0 := by field_simp [hm2_ne]; ring
      exact (mul_eq_zero.mp hmul).resolve_right hm2_ne
    have hrw : ⟪r, w⟫ = 0 := by
      simp only [r, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        hw_sq, huw]; ring
    have hr0 : ⟪r, v0⟫ = 0 := by
      simp only [r, inner_sub_left, inner_add_left, real_inner_smul_left, hz0, hu0, hw0]; ring
    have hr_orth : ∀ q ∈ Submodule.span ℝ (Set.range ![u, w, v0]), ⟪r, q⟫ = 0 := by
      intro q hq; rw [Submodule.mem_span_range_iff_exists_fun] at hq; rcases hq with ⟨β, rfl⟩
      simp only [Fin.sum_univ_three, inner_add_right, real_inner_smul_right]
      change β 0 * ⟪r, u⟫ + β 1 * ⟪r, w⟫ + β 2 * ⟪r, v0⟫ = 0; rw [hru, hrw, hr0]; ring
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (hr_orth r (htop ▸ Submodule.mem_top)))
  let a3 : ℝ := ⟪y3, u⟫ / m2
  let b3 : ℝ := ⟪y3, w⟫
  let a4 : ℝ := ⟪y4, u⟫ / m2
  let b4 : ℝ := ⟪y4, w⟫
  have hy3_eq : y3 = a3 • u + b3 • w := hexp2 y3 (hy_orth v3 hn3 he03)
  have hy4_eq : y4 = a4 • u + b4 • w := hexp2 y4 (hy_orth v4 hn4 he04)
  have hnorm3 : a3 ^ 2 * m2 + b3 ^ 2 = rN2 := by
    have h := hy3n; rw [hy3_eq, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, hu_sq, hw_sq, real_inner_smul_left, real_inner_smul_right, huw] at h
    linarith only [h]
  have hnorm4 : a4 ^ 2 * m2 + b4 ^ 2 = rN2 := by
    have h := hy4n; rw [hy4_eq, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, hu_sq, hw_sq, real_inner_smul_left, real_inner_smul_right, huw] at h
    linarith only [h]
  have hip34_ab : a3 * a4 * m2 + b3 * b4 = eN := by
    have h := hy34_ip; rw [hy3_eq, hy4_eq] at h
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu_sq, hw_sq, huw, hwu] at h
    linarith only [h]
  have hdich : ∀ (y x : Space 3) (a b : ℝ), y = x - alpha • v0 → y = a • u + b • w →
      a ^ 2 * m2 + b ^ 2 = rN2 → x ≠ v1 → x ≠ v2 →
      eN ≤ ⟪y, y1⟫ → eN ≤ ⟪y, y2⟫ →
      (1 : ℝ) / 2 < a ∨ a ≤ (rN2 - 1) / (2 * rN2) := by
    intro y x a b hyx hyab hnab hx1 hx2 h1 h2
    have hy1_eq : y1 = ((1 : ℝ) / 2) • u + ((1 : ℝ) / 2) • w := by
      dsimp only [u, w]; rw [smul_add, smul_sub]; module
    have hy2_eq : y2 = ((1 : ℝ) / 2) • u + (-((1 : ℝ) / 2)) • w := by
      dsimp only [u, w]; rw [smul_add, smul_sub]; module
    have hip1 : ⟪y, y1⟫ = (a * m2 + b) / 2 := by
      rw [hyab, hy1_eq]; simp only [inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hu_sq, hw_sq, huw, hwu]; ring
    have hip2 : ⟪y, y2⟫ = (a * m2 - b) / 2 := by
      rw [hyab, hy2_eq]; simp only [inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hu_sq, hw_sq, huw, hwu]; ring
    rw [hip1] at h1; rw [hip2] at h2
    have hQ : 0 ≤ (a * m2 - 2 * eN) ^ 2 - (rN2 - a ^ 2 * m2) := by
      have hsq : b ^ 2 ≤ (a * m2 - 2 * eN) ^ 2 := by nlinarith only [h1, h2]
      linarith only [hsq, hnab]
    have hfac : (a * m2 - 2 * eN) ^ 2 - (rN2 - a ^ 2 * m2) =
        (2 * a - 1) * (4 * rN2 - 1) * (2 * a * rN2 - rN2 + 1) := by
      dsimp only [m2, eN]; ring
    rw [hfac] at hQ
    have hne_half : a ≠ (1 : ℝ) / 2 := by
      intro ha; subst ha
      have hb2 : b ^ 2 = (1 : ℝ) / 4 := by dsimp only [m2] at hnab; linarith only [hnab]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show b ^ 2 = ((1 : ℝ) / 2) ^ 2 by linarith only [hb2]) with rfl | hbneg
      · have : y = y1 := by rw [hyab, hy1_eq]
        rw [hyx] at this; exact hx1 (sub_left_inj.mp this)
      · have : y = y2 := by rw [hyab, hbneg, hy2_eq]
        rw [hyx] at this; exact hx2 (sub_left_inj.mp this)
    by_cases hgt : (1 : ℝ) / 2 < a
    · exact Or.inl hgt
    · right
      have hlt : 2 * a - 1 < 0 := by
        have := lt_of_le_of_ne (not_lt.mp hgt) hne_half; linarith only [this]
      have hnonpos : 2 * a * rN2 - rN2 + 1 ≤ 0 := by
        have hm2' : 0 < 4 * rN2 - 1 := hm2_pos
        have hneg : (2 * a - 1) * (4 * rN2 - 1) < 0 := mul_neg_of_neg_of_pos hlt hm2'
        nlinarith only [hQ, hneg]
      rw [le_div_iff₀ (by linarith only [hrN2_gt] : 0 < 2 * rN2)]; linarith only [hnonpos]
  have hd3 := hdich y3 v3 a3 b3 rfl hy3_eq hnorm3 h13.symm h23.symm
    (by rw [real_inner_comm]; exact hy_le v1 v3 hn1 hn3 he01 he03 hd13)
    (by rw [real_inner_comm]; exact hy_le v2 v3 hn2 hn3 he02 he03 hd23)
  have hd4 := hdich y4 v4 a4 b4 rfl hy4_eq hnorm4 h14.symm h24.symm
    (by rw [real_inner_comm]; exact hy_le v1 v4 hn1 hn4 he01 he04 hd14)
    (by rw [real_inner_comm]; exact hy_le v2 v4 hn2 hn4 he02 he04 hd24)
  have hdiff_gt : 1 / (2 * rN2) < |a3 - a4| := by
    have h2rN_ne : 2 * rN2 ≠ 0 := (by linarith only [hrN2_gt] : 0 < 2 * rN2).ne'
    have h1_sub : (1 : ℝ) / 2 - (rN2 - 1) / (2 * rN2) = 1 / (2 * rN2) := by
      have hmul : (((1 : ℝ) / 2 - (rN2 - 1) / (2 * rN2)) - 1 / (2 * rN2)) * (2 * rN2) = 0 := by
        rw [sub_mul, sub_mul, div_mul_cancel₀ _ h2rN_ne, div_mul_cancel₀ _ h2rN_ne]; ring
      linarith only [(mul_eq_zero.mp hmul).resolve_right h2rN_ne]
    have ha2_lt_half : (rN2 - 1) / (2 * rN2) < (1 : ℝ) / 2 := by
      rw [div_lt_iff₀ (by linarith only [hrN2_gt] : 0 < 2 * rN2)]; linarith only [hrN2_lt]
    rcases hd3 with h3hi | h3lo <;> rcases hd4 with h4hi | h4lo
    · exfalso
      have h3sq : (1 : ℝ) / 4 < a3 ^ 2 := by nlinarith only [h3hi]
      have h4sq : (1 : ℝ) / 4 < a4 ^ 2 := by nlinarith only [h4hi]
      have h34 : (1 : ℝ) / 4 < a3 * a4 := by nlinarith only [h3hi, h4hi]
      have hb3 : b3 ^ 2 < (1 : ℝ) / 4 := by
        have h1 : (1 : ℝ) / 4 * m2 < a3 ^ 2 * m2 := by nlinarith only [h3sq, hm2_pos]
        dsimp only [m2] at h1 hnorm3; linarith only [h1, hnorm3]
      have hb4 : b4 ^ 2 < (1 : ℝ) / 4 := by
        have h1 : (1 : ℝ) / 4 * m2 < a4 ^ 2 * m2 := by nlinarith only [h4sq, hm2_pos]
        dsimp only [m2] at h1 hnorm4; linarith only [h1, hnorm4]
      have hbb : -((1 : ℝ) / 4) < b3 * b4 := by nlinarith only [hb3, hb4, sq_nonneg (b3 + b4)]
      have haa : (1 : ℝ) / 4 * m2 < a3 * a4 * m2 := by nlinarith only [h34, hm2_pos]
      dsimp only [m2, eN] at haa hip34_ab; linarith only [haa, hbb, hip34_ab]
    · rw [abs_of_pos (by linarith only [h3hi, h4lo, ha2_lt_half])]
      linarith only [h3hi, h4lo, h1_sub]
    · rw [abs_of_neg (by linarith only [h3lo, h4hi, ha2_lt_half])]
      linarith only [h3lo, h4hi, h1_sub]
    · exfalso
      let a2 : ℝ := (rN2 - 1) / (2 * rN2)
      have ha2_neg : a2 < 0 := div_neg_of_neg_of_pos (by linarith only [hrN2_lt]) (by linarith only [hrN2_gt])
      have h3sq : a2 ^ 2 ≤ a3 ^ 2 := by nlinarith only [h3lo, ha2_neg]
      have h4sq : a2 ^ 2 ≤ a4 ^ 2 := by nlinarith only [h4lo, ha2_neg]
      have h34 : a2 ^ 2 ≤ a3 * a4 := by nlinarith only [h3lo, h4lo, ha2_neg]
      have haa : a2 ^ 2 * m2 ≤ a3 * a4 * m2 := by nlinarith only [h34, hm2_pos]
      have hb3 : b3 ^ 2 ≤ rN2 - a2 ^ 2 * m2 := by nlinarith only [h3sq, hm2_pos, hnorm3]
      have hb4 : b4 ^ 2 ≤ rN2 - a2 ^ 2 * m2 := by nlinarith only [h4sq, hm2_pos, hnorm4]
      have hbb : -(rN2 - a2 ^ 2 * m2) ≤ b3 * b4 := by nlinarith only [hb3, hb4, sq_nonneg (b3 + b4)]
      have ha2_m : a2 * (2 * rN2) = rN2 - 1 := div_mul_cancel₀ _ h2rN_ne
      have hmul : (2 * a2 ^ 2 * m2 - rN2 - eN) * (2 * rN2 ^ 2) = -(2 * rN2 - 1) * (4 * rN2 - 1) := by
        have h1 : (2 * a2 ^ 2 * m2 - rN2 - eN) * (2 * rN2 ^ 2) =
            (a2 * (2 * rN2)) ^ 2 * m2 - (rN2 + eN) * (2 * rN2 ^ 2) := by ring
        rw [h1, ha2_m]; dsimp only [m2, eN]; ring
      have hpos : 0 < -(2 * rN2 - 1) * (4 * rN2 - 1) := by nlinarith only [hrN2_gt, hrN2_lt]
      have hgt : eN < 2 * a2 ^ 2 * m2 - rN2 := by
        have hden : 0 < 2 * rN2 ^ 2 := by nlinarith only [hrN2_gt]
        nlinarith only [hmul, hpos, hden]
      linarith only [haa, hbb, hip34_ab, hgt]
  have hpyth_ab : (a3 - a4) ^ 2 * m2 = 1 - (a3 + a4) ^ 2 := by
    have h1 : (a3 + a4) ^ 2 * m2 + (b3 + b4) ^ 2 = m2 := by
      have : (a3 + a4) ^ 2 * m2 + (b3 + b4) ^ 2 = (a3 ^ 2 * m2 + b3 ^ 2) + (a4 ^ 2 * m2 + b4 ^ 2) + 2 * (a3 * a4 * m2 + b3 * b4) := by ring
      rw [this, hnorm3, hnorm4, hip34_ab]; dsimp only [m2, eN]; ring
    have h2 : (a3 - a4) ^ 2 * m2 + (b3 - b4) ^ 2 = 1 := by
      have : (a3 - a4) ^ 2 * m2 + (b3 - b4) ^ 2 = (a3 ^ 2 * m2 + b3 ^ 2) + (a4 ^ 2 * m2 + b4 ^ 2) - 2 * (a3 * a4 * m2 + b3 * b4) := by ring
      rw [this, hnorm3, hnorm4, hip34_ab]; dsimp only [eN]; ring
    have h3 : (a3 + a4) * (a3 - a4) * m2 + (b3 + b4) * (b3 - b4) = 0 := by
      have : (a3 + a4) * (a3 - a4) * m2 + (b3 + b4) * (b3 - b4) = (a3 ^ 2 * m2 + b3 ^ 2) - (a4 ^ 2 * m2 + b4 ^ 2) := by ring
      rw [this, hnorm3, hnorm4]; ring
    have h4 : ((a3 + a4) * (a3 - a4) * m2) ^ 2 = ((b3 + b4) * (b3 - b4)) ^ 2 := by
      have h' : (a3 + a4) * (a3 - a4) * m2 = -((b3 + b4) * (b3 - b4)) := by linarith only [h3]
      rw [h']; ring
    have h5 : ((b3 + b4) * (b3 - b4)) ^ 2 = (b3 + b4) ^ 2 * (b3 - b4) ^ 2 := by ring
    rw [h5, show (b3 + b4) ^ 2 = m2 * (1 - (a3 + a4) ^ 2) by linarith only [h1],
      show (b3 - b4) ^ 2 = 1 - (a3 - a4) ^ 2 * m2 by linarith only [h2]] at h4
    have h6 : m2 * ((a3 - a4) ^ 2 * m2 - (1 - (a3 + a4) ^ 2)) = 0 := by linarith only [h4]
    linarith only [(mul_eq_zero.mp h6).resolve_left hm2_ne]
  have hsum_gt : 1 - 1 / (2 * rN2) < a3 + a4 := by
    have hpos : 0 < 1 / (2 * rN2) := div_pos zero_lt_one (by linarith only [hrN2_gt])
    have hsq1 : (1 / (2 * rN2)) ^ 2 < (a3 - a4) ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_pos hpos]; exact hdiff_gt)
    have hhid : (1 - (1 / (2 * rN2)) ^ 2 * m2 - ((2 * rN2 - 1) / (2 * rN2)) ^ 2) * (4 * rN2 ^ 2) = 0 := by
      dsimp only [m2]; field_simp [hrN2_ne]; ring
    have hid : 1 - (1 / (2 * rN2)) ^ 2 * m2 = ((2 * rN2 - 1) / (2 * rN2)) ^ 2 := by
      linarith only [(mul_eq_zero.mp hhid).resolve_right (by positivity : 4 * rN2 ^ 2 ≠ 0)]
    have hsq2 : (a3 + a4) ^ 2 < ((2 * rN2 - 1) / (2 * rN2)) ^ 2 := by
      nlinarith only [hsq1, hpyth_ab, hm2_pos, hid]
    have hneg_rhs : (2 * rN2 - 1) / (2 * rN2) < 0 :=
      div_neg_of_neg_of_pos (by linarith only [hrN2_lt]) (by linarith only [hrN2_gt])
    have hgt_neg : (2 * rN2 - 1) / (2 * rN2) < a3 + a4 := by nlinarith only [hsq2, hneg_rhs]
    have hheq : ((1 - 1 / (2 * rN2)) - (2 * rN2 - 1) / (2 * rN2)) * (2 * rN2) = 0 := by
      field_simp [hrN2_ne]; ring
    have heq_r : 1 - 1 / (2 * rN2) = (2 * rN2 - 1) / (2 * rN2) := by
      linarith only [(mul_eq_zero.mp hheq).resolve_right (by linarith only [hrN2_gt] : 2 * rN2 ≠ 0)]
    linarith only [hgt_neg, heq_r]
  have hip_x12_x34 : lam ^ 2 * ⟪v1 + v2, v3 + v4⟫ = e + 2 * ((4 * r2 ^ 2 - 7 * r2 + 2) / (4 * r2 - 1)) + r2 := by
    have h1 : ⟪v5 + v0, v6 + v0⟫ = lam ^ 2 * ⟪v3 + v4, v1 + v2⟫ := by
      have hD1' : v6 + v0 = lam • (v1 + v2) := by rw [add_comm]; exact hD1
      have hD2' : v5 + v0 = lam • (v3 + v4) := by rw [add_comm]; exact hD2
      rw [hD1', hD2', real_inner_smul_left, real_inner_smul_right]; ring
    rw [inner_add_left, inner_add_right, inner_add_right, hip v5 v6 hn5 hn6 he56,
      real_inner_comm v0 v5, htip05, htip06, real_inner_self_eq_norm_sq, hn0,
      real_inner_comm (v1 + v2) (v3 + v4)] at h1
    dsimp only [e]; linarith only [h1]
  have hlam_ne : lam ≠ 0 := div_ne_zero (by linarith only [hr2]) h4r_ne
  have hip_u_y34 : ⟪u, y3 + y4⟫ = (a3 + a4) * m2 := by
    rw [inner_add_right, real_inner_comm y3 u, real_inner_comm y4 u]
    dsimp only [a3, a4]
    rw [add_mul, div_mul_cancel₀ _ hm2_ne, div_mul_cancel₀ _ hm2_ne]
  have hip_u_y34_eq : ⟪u, y3 + y4⟫ = ⟪v1 + v2, v3 + v4⟫ - 4 * alpha ^ 2 * r2 := by
    dsimp only [u, y1, y2, y3, y4]
    have h1 : ⟪v1 - alpha • v0 + (v2 - alpha • v0), v3 - alpha • v0 + (v4 - alpha • v0)⟫ =
        ⟪v1 - alpha • v0, v3 - alpha • v0⟫ + ⟪v1 - alpha • v0, v4 - alpha • v0⟫ +
        ⟪v2 - alpha • v0, v3 - alpha • v0⟫ + ⟪v2 - alpha • v0, v4 - alpha • v0⟫ := by
      rw [inner_add_left, inner_add_right, inner_add_right]; ring
    rw [h1, hy_ip v1 v3 hn1 hn3 he01 he03, hy_ip v1 v4 hn1 hn4 he01 he04,
      hy_ip v2 v3 hn2 hn3 he02 he03, hy_ip v2 v4 hn2 hn4 he02 he04,
      inner_add_left, inner_add_right, inner_add_right]; ring
  have hdtip_m : (4 * r2 ^ 2 - 7 * r2 + 2) / (4 * r2 - 1) * (4 * r2 - 1) = 4 * r2 ^ 2 - 7 * r2 + 2 :=
    div_mul_cancel₀ _ h4r_ne
  have hrhs_x : e + 2 * ((4 * r2 ^ 2 - 7 * r2 + 2) / (4 * r2 - 1)) + r2 =
      (4 * r2 - 3) * (8 * r2 - 3) / (2 * (4 * r2 - 1)) := by
    rw [eq_div_iff (by linarith only [h4r_pos] : 2 * (4 * r2 - 1) ≠ 0)]
    have h1 : (e + 2 * ((4 * r2 ^ 2 - 7 * r2 + 2) / (4 * r2 - 1)) + r2) * (2 * (4 * r2 - 1)) =
        2 * (e + r2) * (4 * r2 - 1) + 4 * ((4 * r2 ^ 2 - 7 * r2 + 2) / (4 * r2 - 1) * (4 * r2 - 1)) := by ring
    rw [h1, hdtip_m]; dsimp only [e]; ring
  -- Part A: 16*r2^2 - 20*r2 + 5 < 0
  have hpoly_lt : 16 * r2 ^ 2 - 20 * r2 + 5 < 0 := by
    have h1 : (1 - 1 / (2 * rN2)) * m2 < ⟪v1 + v2, v3 + v4⟫ - 4 * alpha ^ 2 * r2 := by
      rw [← hip_u_y34_eq, hip_u_y34]; nlinarith only [hsum_gt, hm2_pos]
    have hlam2 : 0 < lam ^ 2 := sq_pos_of_ne_zero hlam_ne
    have h2 : lam ^ 2 * ((1 - 1 / (2 * rN2)) * m2 + 4 * alpha ^ 2 * r2) <
        (4 * r2 - 3) * (8 * r2 - 3) / (2 * (4 * r2 - 1)) := by
      rw [← hrhs_x]; nlinarith only [h1, hlam2, hip_x12_x34]
    exact moser_partA_alg hr2_third hr2_lt_38 h2
  -- Part B: 16*r2^2 - 20*r2 + 5 >= 0
  have hpoly_ge : 0 ≤ 16 * r2 ^ 2 - 20 * r2 + 5 := by
    have h15 : e ≤ ⟪v1, v5⟫ := hip_le v1 v5 hn1 hn5 hd15
    have h25 : e ≤ ⟪v2, v5⟫ := hip_le v2 v5 hn2 hn5 hd25
    have hprod_nn : 0 ≤ 4 * (⟪v1, v5⟫ - e) * (⟪v2, v5⟫ - e) := by nlinarith only [h15, h25]
    have h10 : ⟪v1, v0⟫ = e := by rw [real_inner_comm]; exact hip v0 v1 hn0 hn1 he01
    have h20 : ⟪v2, v0⟫ = e := by rw [real_inner_comm]; exact hip v0 v2 hn0 hn2 he02
    have hS : ⟪v1 + v2, v5⟫ - 2 * e = lam * ⟪v1 + v2, v3 + v4⟫ - 4 * e := by
      have h := congrArg (fun z => ⟪v1 + v2, z⟫) hD2
      rw [inner_add_right, real_inner_smul_right] at h
      have h120 : ⟪v1 + v2, v0⟫ = 2 * e := by rw [inner_add_left, h10, h20]; ring
      rw [h120] at h; linarith only [h]
    have hD : ⟪v1 - v2, v5⟫ = lam * ⟪w, y3 + y4⟫ := by
      have h := congrArg (fun z => ⟪v1 - v2, z⟫) hD2
      have h12_eq : v1 - v2 = w := by dsimp only [w, y1, y2]; abel
      have h34_eq : v3 + v4 = (y3 + y4) + (2 * alpha) • v0 := by dsimp only [y3, y4]; module
      rw [h12_eq, h34_eq, inner_add_right, real_inner_smul_right, inner_add_right,
        real_inner_smul_right, hw0, zero_add, mul_zero, add_zero] at h
      rw [h12_eq]; exact h
    have hDw_sq : ⟪w, y3 + y4⟫ ^ 2 = m2 - ⟪u, y3 + y4⟫ ^ 2 / m2 := by
      have h1 : ⟪w, y3 + y4⟫ = b3 + b4 := by rw [inner_add_right, real_inner_comm y3 w, real_inner_comm y4 w]
      have h2 : (a3 + a4) ^ 2 * m2 + (b3 + b4) ^ 2 = m2 := by
        have : (a3 + a4) ^ 2 * m2 + (b3 + b4) ^ 2 = (a3 ^ 2 * m2 + b3 ^ 2) + (a4 ^ 2 * m2 + b4 ^ 2) + 2 * (a3 * a4 * m2 + b3 * b4) := by ring
        rw [this, hnorm3, hnorm4, hip34_ab]; dsimp only [m2, eN]; ring
      rw [h1, hip_u_y34]
      have h3 : ((a3 + a4) * m2) ^ 2 / m2 = (a3 + a4) ^ 2 * m2 := by
        rw [mul_pow, sq m2, ← mul_assoc, mul_div_cancel_right₀ _ hm2_ne]
      rw [h3]; linarith only [h2]
    have hSD : (⟪v1 + v2, v5⟫ - 2 * e) ^ 2 - ⟪v1 - v2, v5⟫ ^ 2 =
        4 * (⟪v1, v5⟫ - e) * (⟪v2, v5⟫ - e) := by rw [inner_add_left, inner_sub_left]; ring
    rw [hS, hD, mul_pow, hDw_sq, hip_u_y34_eq] at hSD
    have hnn_sd : 0 ≤ (lam * ⟪v1 + v2, v3 + v4⟫ - 4 * e) ^ 2 -
        lam ^ 2 * (m2 - (⟪v1 + v2, v3 + v4⟫ - 4 * alpha ^ 2 * r2) ^ 2 / m2) := by
      linarith only [hSD, hprod_nn]
    exact moser_partB_alg hr2_third hr2_lt_38 (by rw [← hrhs_x]; exact hip_x12_x34) hnn_sd
  linarith only [hpoly_lt, hpoly_ge]

-- =========================================================================
-- FINITE Classification OF 7-VERTEX 4-CRITICAL K4-FREE K23-FREE GRAPHS
-- =========================================================================


private def bitOn (m : ℕ) (k : ℕ) : Bool := (m / (2 ^ k)) % 2 == 1

private def deg7 (adj : Fin 7 → Fin 7 → Bool) (u : Fin 7) : ℕ :=
  (List.finRange 7).countP (fun v => adj u v)

private def hasK4Bool (adj : Fin 7 → Fin 7 → Bool) : Bool :=
  (List.finRange 7).any (fun a =>
    (List.finRange 7).any (fun b => a.1 < b.1 && adj a b &&
      (List.finRange 7).any (fun c => b.1 < c.1 && adj a c && adj b c &&
        (List.finRange 7).any (fun d => c.1 < d.1 && adj a d && adj b d && adj c d))))

private def hasK23Bool (adj : Fin 7 → Fin 7 → Bool) : Bool :=
  (List.finRange 7).any (fun a =>
    (List.finRange 7).any (fun b => a.1 < b.1 &&
      3 ≤ (List.finRange 7).countP (fun z => adj a z && adj b z)))

private def is3ColBool (adj : Fin 7 → Fin 7 → Bool) : Bool :=
  let cols : List (Fin 3) := [0, 1, 2]
  cols.any (fun c1 => !(adj 0 1 && c1 == 0) &&
  cols.any (fun c2 => !(adj 0 2 && c2 == 0) && !(adj 1 2 && c2 == c1) &&
  cols.any (fun c3 => !(adj 0 3 && c3 == 0) && !(adj 1 3 && c3 == c1) && !(adj 2 3 && c3 == c2) &&
  cols.any (fun c4 => !(adj 0 4 && c4 == 0) && !(adj 1 4 && c4 == c1) && !(adj 2 4 && c4 == c2) && !(adj 3 4 && c4 == c3) &&
  cols.any (fun c5 => !(adj 0 5 && c5 == 0) && !(adj 1 5 && c5 == c1) && !(adj 2 5 && c5 == c2) && !(adj 3 5 && c5 == c3) && !(adj 4 5 && c5 == c4) &&
  cols.any (fun c6 => !(adj 0 6 && c6 == 0) && !(adj 1 6 && c6 == c1) && !(adj 2 6 && c6 == c2) && !(adj 3 6 && c6 == c3) && !(adj 4 6 && c6 == c4) && !(adj 5 6 && c6 == c5)))))))


private lemma is3ColBool_sound (adj : Fin 7 → Fin 7 → Bool)
    (hsym : ∀ i j, adj i j = adj j i) (hirr : ∀ i, adj i i = false)
    (h : is3ColBool adj = true) :
    ∃ c : Fin 7 → Fin 3, ∀ i j : Fin 7, adj i j = true → c i ≠ c j := by
  simp only [is3ColBool, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, beq_eq_false_iff_ne] at h
  rcases h with ⟨c1, -, h01, c2, -, ⟨h02, h12⟩, c3, -, ⟨⟨h03, h13⟩, h23⟩,
    c4, -, ⟨⟨⟨h04, h14⟩, h24⟩, h34⟩, c5, -, ⟨⟨⟨⟨h05, h15⟩, h25⟩, h35⟩, h45⟩,
    c6, -, ⟨⟨⟨⟨⟨h06, h16⟩, h26⟩, h36⟩, h46⟩, h56⟩⟩
  let c : Fin 7 → Fin 3
    | 0 => 0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | 5 => c5 | 6 => c6
  refine ⟨c, ?_⟩
  have chk : ∀ {a b : Fin 7} {ca cb : Fin 3},
      (adj a b = false ∨ cb ≠ ca) → adj a b = true → ca ≠ cb := by
    intro a b ca cb h1 h2; rcases h1 with h1 | h1
    · rw [h1] at h2; cases h2
    · exact h1.symm
  have chkr : ∀ {a b : Fin 7} {ca cb : Fin 3},
      (adj a b = false ∨ cb ≠ ca) → adj b a = true → cb ≠ ca := by
    intro a b ca cb h1 h2; rw [hsym] at h2; exact (chk h1 h2).symm
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp only at hij ⊢
  · exact False.elim (by rw [hirr] at hij; cases hij)
  · exact chk h01 hij
  · exact chk h02 hij
  · exact chk h03 hij
  · exact chk h04 hij
  · exact chk h05 hij
  · exact chk h06 hij
  · exact chkr h01 hij
  · exact False.elim (by rw [hirr] at hij; cases hij)
  · exact chk h12 hij
  · exact chk h13 hij
  · exact chk h14 hij
  · exact chk h15 hij
  · exact chk h16 hij
  · exact chkr h02 hij
  · exact chkr h12 hij
  · exact False.elim (by rw [hirr] at hij; cases hij)
  · exact chk h23 hij
  · exact chk h24 hij
  · exact chk h25 hij
  · exact chk h26 hij
  · exact chkr h03 hij
  · exact chkr h13 hij
  · exact chkr h23 hij
  · exact False.elim (by rw [hirr] at hij; cases hij)
  · exact chk h34 hij
  · exact chk h35 hij
  · exact chk h36 hij
  · exact chkr h04 hij
  · exact chkr h14 hij
  · exact chkr h24 hij
  · exact chkr h34 hij
  · exact False.elim (by rw [hirr] at hij; cases hij)
  · exact chk h45 hij
  · exact chk h46 hij
  · exact chkr h05 hij
  · exact chkr h15 hij
  · exact chkr h25 hij
  · exact chkr h35 hij
  · exact chkr h45 hij
  · exact False.elim (by rw [hirr] at hij; cases hij)
  · exact chk h56 hij
  · exact chkr h06 hij
  · exact chkr h16 hij
  · exact chkr h26 hij
  · exact chkr h36 hij
  · exact chkr h46 hij
  · exact chkr h56 hij
  · exact False.elim (by rw [hirr] at hij; cases hij)


private def mkCase1 (m5 m6 m14 : ℕ) (i j : Fin 7) : Bool :=
  if i == j then false else
  let a := min i.1 j.1
  let b := max i.1 j.1
  if a == 0 then b == 1 || b == 2 || b == 3 || b == 4
  else if a == 5 && b == 6 then true
  else if b == 5 then bitOn m5 (a - 1)
  else if b == 6 then bitOn m6 (a - 1)
  else if a == 1 && b == 2 then bitOn m14 0
  else if a == 1 && b == 3 then bitOn m14 1
  else if a == 1 && b == 4 then bitOn m14 2
  else if a == 2 && b == 3 then bitOn m14 3
  else if a == 2 && b == 4 then bitOn m14 4
  else if a == 3 && b == 4 then bitOn m14 5
  else false

private def isMoserCase1 (adj : Fin 7 → Fin 7 → Bool) : Bool :=
  ([1, 2, 3, 4] : List (Fin 7)).any (fun a =>
  ([1, 2, 3, 4] : List (Fin 7)).any (fun b => a != b && adj a b && adj 6 a && adj 6 b &&
  ([1, 2, 3, 4] : List (Fin 7)).any (fun c => c != a && c != b &&
  ([1, 2, 3, 4] : List (Fin 7)).any (fun d => d != a && d != b && d != c && adj c d && adj 5 c && adj 5 d))))

private def pairs4 : List ℕ := [3, 5, 6, 9, 10, 12]
private def pairs6_2 : List ℕ := [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48]
private def triples6_3 : List ℕ := [7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 35, 37, 38, 41, 42, 44, 49, 50, 52, 56]

private def checkCase1One (m5 : ℕ) : Bool :=
  pairs4.all (fun m6 =>
    pairs6_2.all (fun m14 =>
      let adj := mkCase1 m5 m6 m14
      if !(deg7 adj 1 == 3 && deg7 adj 2 == 3 && deg7 adj 3 == 3 && deg7 adj 4 == 3) then true
      else if hasK4Bool adj || hasK23Bool adj || is3ColBool adj then true
      else isMoserCase1 adj))

private theorem checkCase1_all : pairs4.all checkCase1One = true := by decide +kernel

private def idx4 (x : ℕ) : ℕ := if x == 6 then 3 else x

private def mkCase2 (m3 m4 m5 mIn : ℕ) (i j : Fin 7) : Bool :=
  if i == j then false else
  let a := min i.1 j.1
  let b := max i.1 j.1
  if (a == 3 && b == 4) || (a == 3 && b == 5) || (a == 4 && b == 5) then true
  else if a == 3 then bitOn m3 (idx4 b)
  else if b == 3 then bitOn m3 (idx4 a)
  else if a == 4 then bitOn m4 (idx4 b)
  else if b == 4 then bitOn m4 (idx4 a)
  else if a == 5 then bitOn m5 (idx4 b)
  else if b == 5 then bitOn m5 (idx4 a)
  else
    let ia := idx4 a
    let ib := idx4 b
    if ia == 0 && ib == 1 then bitOn mIn 0
    else if ia == 0 && ib == 2 then bitOn mIn 1
    else if ia == 0 && ib == 3 then bitOn mIn 2
    else if ia == 1 && ib == 2 then bitOn mIn 3
    else if ia == 1 && ib == 3 then bitOn mIn 4
    else if ia == 2 && ib == 3 then bitOn mIn 5
    else false

private def hasGraph1Bool (adj : Fin 7 → Fin 7 → Bool) : Bool :=
  (List.finRange 7).any (fun v3 =>
  (List.finRange 7).any (fun v4 => v3 != v4 && adj v3 v4 &&
  (List.finRange 7).any (fun v2 => v2 != v3 && v2 != v4 && adj v2 v3 && adj v2 v4 &&
  (List.finRange 7).any (fun v0 => v0 != v2 && v0 != v3 && v0 != v4 && adj v0 v3 && adj v0 v4 &&
  (List.finRange 7).any (fun v1 => v1 != v3 && v1 != v2 && v1 != v4 && adj v1 v2 && adj v1 v4 &&
  (List.finRange 7).any (fun v6 => v6 != v4 && v6 != v0 && v6 != v3 && adj v0 v6 && adj v3 v6))))))

private def hasMK3Bool (adj : Fin 7 → Fin 7 → Bool) : Bool :=
  ([0, 1, 2, 6] : List (Fin 7)).any (fun p =>
    let leaves := ([0, 1, 2, 6] : List (Fin 7)).filter (fun x => x != p)
    match leaves with
    | [x0, x1, x2] =>
      adj p x0 && adj p x1 && adj p x2 &&
      !adj p 3 && !adj p 4 && !adj p 5 &&
      !adj x0 x1 && !adj x0 x2 && !adj x1 x2 &&
      ([3, 4, 5] : List (Fin 7)).any (fun t3 =>
      ([3, 4, 5] : List (Fin 7)).any (fun t4 => t4 != t3 &&
      ([3, 4, 5] : List (Fin 7)).any (fun t5 => t5 != t3 && t5 != t4 &&
        adj x0 t3 && adj x0 t4 && !adj x0 t5 &&
        adj x1 t3 && adj x1 t5 && !adj x1 t4 &&
        adj x2 t4 && adj x2 t5 && !adj x2 t3)))
    | _ => false)

private def checkCase2One (m3 : ℕ) : Bool :=
  pairs4.all (fun m4 =>
    pairs4.all (fun m5 =>
      triples6_3.all (fun mIn =>
        let adj := mkCase2 m3 m4 m5 mIn
        if !(deg7 adj 0 == 3 && deg7 adj 1 == 3 && deg7 adj 2 == 3 && deg7 adj 6 == 3) then true
        else if hasK4Bool adj || hasK23Bool adj || is3ColBool adj then true
        else hasGraph1Bool adj || hasMK3Bool adj)))

private theorem checkCase2_3 : checkCase2One 3 = true := by decide +kernel
private theorem checkCase2_5 : checkCase2One 5 = true := by decide +kernel
private theorem checkCase2_6 : checkCase2One 6 = true := by decide +kernel
private theorem checkCase2_9 : checkCase2One 9 = true := by decide +kernel
private theorem checkCase2_10 : checkCase2One 10 = true := by decide +kernel
private theorem checkCase2_12 : checkCase2One 12 = true := by decide +kernel

private theorem checkCase2_all : ∀ m3 ∈ pairs4, checkCase2One m3 = true := by
  intro m3 hm3
  simp only [pairs4, List.mem_cons, List.not_mem_nil, or_false] at hm3
  rcases hm3 with rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkCase2_3
  · exact checkCase2_5
  · exact checkCase2_6
  · exact checkCase2_9
  · exact checkCase2_10
  · exact checkCase2_12

private lemma list_finRange7 : List.finRange 7 = [0, 1, 2, 3, 4, 5, 6] := by decide

private lemma countP_cons_eq {α : Type*} (p : α → Bool) (a : α) (l : List α) :
    (a :: l).countP p = l.countP p + (if p a then 1 else 0) := by
  rw [List.countP_cons]

private lemma sum_fin7 (f : Fin 7 → ℕ) :
    ∑ j : Fin 7, f j = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  have h : (Finset.univ : Finset (Fin 7)) = (List.finRange 7).toFinset := by
    ext x; simp [List.mem_finRange]
  rw [h, List.sum_toFinset _ (List.nodup_finRange 7), list_finRange7]
  simp [add_assoc]

private lemma mem_pairs4_of_sum2 : ∀ (b0 b1 b2 b3 : Bool),
    (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0) = 2 →
    (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0) ∈ pairs4 := by
  decide

private lemma mem_pairs6_2_of_sum2 : ∀ (b0 b1 b2 b3 b4 b5 : Bool),
    (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
    (if b3 then 1 else 0) + (if b4 then 1 else 0) + (if b5 then 1 else 0) = 2 →
    (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
    (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) ∈ pairs6_2 := by
  decide

private lemma mem_triples6_3_of_sum3 : ∀ (b0 b1 b2 b3 b4 b5 : Bool),
    (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
    (if b3 then 1 else 0) + (if b4 then 1 else 0) + (if b5 then 1 else 0) = 3 →
    (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
    (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) ∈ triples6_3 := by
  decide

private lemma bitOn_mask4 : ∀ (b0 b1 b2 b3 : Bool),
    let m := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0)
    bitOn m 0 = b0 ∧ bitOn m 1 = b1 ∧ bitOn m 2 = b2 ∧ bitOn m 3 = b3 := by
  decide

private lemma bitOn_mask6 : ∀ (b0 b1 b2 b3 b4 b5 : Bool),
    let m := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
             (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0)
    bitOn m 0 = b0 ∧ bitOn m 1 = b1 ∧ bitOn m 2 = b2 ∧
    bitOn m 3 = b3 ∧ bitOn m 4 = b4 ∧ bitOn m 5 = b5 := by
  decide

private lemma deg7_eq_sum (adj : Fin 7 → Fin 7 → Bool) (u : Fin 7) :
    deg7 adj u = (if adj u 0 then 1 else 0) + (if adj u 1 then 1 else 0) +
      (if adj u 2 then 1 else 0) + (if adj u 3 then 1 else 0) +
      (if adj u 4 then 1 else 0) + (if adj u 5 then 1 else 0) + (if adj u 6 then 1 else 0) := by
  simp only [deg7, list_finRange7, countP_cons_eq, List.countP_nil]
  omega

-- Helper: build a permutation of Fin 7 mapping a subset S to a subset T of the same cardinality
private lemma exists_perm_image_eq (S T : Finset (Fin 7)) (hcard : S.card = T.card) :
    ∃ σ : Equiv.Perm (Fin 7), S.image σ = T := by
  have h1 : Fintype.card S = Fintype.card T := by simp [hcard]
  have h2 : Fintype.card {x : Fin 7 // x ∉ S} = Fintype.card {y : Fin 7 // y ∉ T} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe, hcard]
  let e1 : S ≃ T := Fintype.equivOfCardEq h1
  let e2 : {x : Fin 7 // x ∉ S} ≃ {y : Fin 7 // y ∉ T} := Fintype.equivOfCardEq h2
  let f : Fin 7 → Fin 7 := fun x => if hx : x ∈ S then (e1 ⟨x, hx⟩).1 else (e2 ⟨x, hx⟩).1
  let g : Fin 7 → Fin 7 := fun y => if hy : y ∈ T then (e1.symm ⟨y, hy⟩).1 else (e2.symm ⟨y, hy⟩).1
  have hfg : Function.LeftInverse g f := by
    intro x
    by_cases hx : x ∈ S
    · simp only [f, dif_pos hx, g, dif_pos (e1 ⟨x, hx⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
    · simp only [f, dif_neg hx, g, dif_neg (e2 ⟨x, hx⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
  have hgf : Function.RightInverse g f := by
    intro y
    by_cases hy : y ∈ T
    · simp only [g, dif_pos hy, f, dif_pos (e1.symm ⟨y, hy⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply]
    · simp only [g, dif_neg hy, f, dif_neg (e2.symm ⟨y, hy⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply]
  refine ⟨⟨f, g, hfg, hgf⟩, ?_⟩
  ext y
  simp only [Finset.mem_image, Equiv.coe_fn_mk]
  constructor
  · rintro ⟨x, hx, rfl⟩; simp only [f, dif_pos hx]; exact (e1 ⟨x, hx⟩).2
  · intro hy
    refine ⟨(e1.symm ⟨y, hy⟩).1, (e1.symm ⟨y, hy⟩).2, ?_⟩
    simp only [f, dif_pos (e1.symm ⟨y, hy⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply]

-- =========================================================================
-- SUB-Reduction HYPOTHESES FOR 6 <= d <= 8
-- =========================================================================


private lemma eq_mkCase1 (adj : Fin 7 → Fin 7 → Bool)
    (hsym : ∀ i j, adj i j = adj j i) (hirr : ∀ i, adj i i = false)
    (h01 : adj 0 1 = true) (h02 : adj 0 2 = true) (h03 : adj 0 3 = true) (h04 : adj 0 4 = true)
    (h05 : adj 0 5 = false) (h06 : adj 0 6 = false) (h56 : adj 5 6 = true) :
    adj = mkCase1
      ((if adj 5 1 then 1 else 0) + (if adj 5 2 then 2 else 0) + (if adj 5 3 then 4 else 0) + (if adj 5 4 then 8 else 0))
      ((if adj 6 1 then 1 else 0) + (if adj 6 2 then 2 else 0) + (if adj 6 3 then 4 else 0) + (if adj 6 4 then 8 else 0))
      ((if adj 1 2 then 1 else 0) + (if adj 1 3 then 2 else 0) + (if adj 1 4 then 4 else 0) +
       (if adj 2 3 then 8 else 0) + (if adj 2 4 then 16 else 0) + (if adj 3 4 then 32 else 0)) := by
  have hb5 := bitOn_mask4 (adj 5 1) (adj 5 2) (adj 5 3) (adj 5 4)
  have hb6 := bitOn_mask4 (adj 6 1) (adj 6 2) (adj 6 3) (adj 6 4)
  have hb14 := bitOn_mask6 (adj 1 2) (adj 1 3) (adj 1 4) (adj 2 3) (adj 2 4) (adj 3 4)
  funext i j
  fin_cases i <;> fin_cases j <;> dsimp only
  · exact hirr 0
  · exact h01
  · exact h02
  · exact h03
  · exact h04
  · exact h05
  · exact h06
  · rw [hsym]; exact h01
  · exact hirr 1
  · exact hb14.1.symm
  · exact hb14.2.1.symm
  · exact hb14.2.2.1.symm
  · rw [hsym]; exact hb5.1.symm
  · rw [hsym]; exact hb6.1.symm
  · rw [hsym]; exact h02
  · rw [hsym]; exact hb14.1.symm
  · exact hirr 2
  · exact hb14.2.2.2.1.symm
  · exact hb14.2.2.2.2.1.symm
  · rw [hsym]; exact hb5.2.1.symm
  · rw [hsym]; exact hb6.2.1.symm
  · rw [hsym]; exact h03
  · rw [hsym]; exact hb14.2.1.symm
  · rw [hsym]; exact hb14.2.2.2.1.symm
  · exact hirr 3
  · exact hb14.2.2.2.2.2.symm
  · rw [hsym]; exact hb5.2.2.1.symm
  · rw [hsym]; exact hb6.2.2.1.symm
  · rw [hsym]; exact h04
  · rw [hsym]; exact hb14.2.2.1.symm
  · rw [hsym]; exact hb14.2.2.2.2.1.symm
  · rw [hsym]; exact hb14.2.2.2.2.2.symm
  · exact hirr 4
  · rw [hsym]; exact hb5.2.2.2.symm
  · rw [hsym]; exact hb6.2.2.2.symm
  · rw [hsym]; exact h05
  · exact hb5.1.symm
  · exact hb5.2.1.symm
  · exact hb5.2.2.1.symm
  · exact hb5.2.2.2.symm
  · exact hirr 5
  · exact h56
  · rw [hsym]; exact h06
  · exact hb6.1.symm
  · exact hb6.2.1.symm
  · exact hb6.2.2.1.symm
  · exact hb6.2.2.2.symm
  · rw [hsym]; exact h56
  · exact hirr 6

private lemma eq_mkCase2 (adj : Fin 7 → Fin 7 → Bool)
    (hsym : ∀ i j, adj i j = adj j i) (hirr : ∀ i, adj i i = false)
    (h34 : adj 3 4 = true) (h35 : adj 3 5 = true) (h45 : adj 4 5 = true) :
    adj = mkCase2
      ((if adj 3 0 then 1 else 0) + (if adj 3 1 then 2 else 0) + (if adj 3 2 then 4 else 0) + (if adj 3 6 then 8 else 0))
      ((if adj 4 0 then 1 else 0) + (if adj 4 1 then 2 else 0) + (if adj 4 2 then 4 else 0) + (if adj 4 6 then 8 else 0))
      ((if adj 5 0 then 1 else 0) + (if adj 5 1 then 2 else 0) + (if adj 5 2 then 4 else 0) + (if adj 5 6 then 8 else 0))
      ((if adj 0 1 then 1 else 0) + (if adj 0 2 then 2 else 0) + (if adj 0 6 then 4 else 0) +
       (if adj 1 2 then 8 else 0) + (if adj 1 6 then 16 else 0) + (if adj 2 6 then 32 else 0)) := by
  have hb3 := bitOn_mask4 (adj 3 0) (adj 3 1) (adj 3 2) (adj 3 6)
  have hb4 := bitOn_mask4 (adj 4 0) (adj 4 1) (adj 4 2) (adj 4 6)
  have hb5 := bitOn_mask4 (adj 5 0) (adj 5 1) (adj 5 2) (adj 5 6)
  have hbIn := bitOn_mask6 (adj 0 1) (adj 0 2) (adj 0 6) (adj 1 2) (adj 1 6) (adj 2 6)
  funext i j
  fin_cases i <;> fin_cases j <;> dsimp only
  · exact hirr 0
  · exact hbIn.1.symm
  · exact hbIn.2.1.symm
  · rw [hsym]; exact hb3.1.symm
  · rw [hsym]; exact hb4.1.symm
  · rw [hsym]; exact hb5.1.symm
  · exact hbIn.2.2.1.symm
  · rw [hsym]; exact hbIn.1.symm
  · exact hirr 1
  · exact hbIn.2.2.2.1.symm
  · rw [hsym]; exact hb3.2.1.symm
  · rw [hsym]; exact hb4.2.1.symm
  · rw [hsym]; exact hb5.2.1.symm
  · exact hbIn.2.2.2.2.1.symm
  · rw [hsym]; exact hbIn.2.1.symm
  · rw [hsym]; exact hbIn.2.2.2.1.symm
  · exact hirr 2
  · rw [hsym]; exact hb3.2.2.1.symm
  · rw [hsym]; exact hb4.2.2.1.symm
  · rw [hsym]; exact hb5.2.2.1.symm
  · exact hbIn.2.2.2.2.2.symm
  · exact hb3.1.symm
  · exact hb3.2.1.symm
  · exact hb3.2.2.1.symm
  · exact hirr 3
  · exact h34
  · exact h35
  · exact hb3.2.2.2.symm
  · exact hb4.1.symm
  · exact hb4.2.1.symm
  · exact hb4.2.2.1.symm
  · rw [hsym]; exact h34
  · exact hirr 4
  · exact h45
  · exact hb4.2.2.2.symm
  · exact hb5.1.symm
  · exact hb5.2.1.symm
  · exact hb5.2.2.1.symm
  · rw [hsym]; exact h35
  · rw [hsym]; exact h45
  · exact hirr 5
  · exact hb5.2.2.2.symm
  · rw [hsym]; exact hbIn.2.2.1.symm
  · rw [hsym]; exact hbIn.2.2.2.2.1.symm
  · rw [hsym]; exact hbIn.2.2.2.2.2.symm
  · rw [hsym]; exact hb3.2.2.2.symm
  · rw [hsym]; exact hb4.2.2.2.symm
  · rw [hsym]; exact hb5.2.2.2.symm
  · exact hirr 6


private lemma kill_K2_Q7 {X : Finset (Space 5)}
    (hdiam : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ 1)
    (hnoKmMK3 : ¬ ∃ (K : Finset (Space 5)) (v : Fin 7 → Space 5),
      K ⊆ X ∧ K.card = 5 - 3 ∧
      (∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist x y = 1) ∧
      (∀ i : Fin 7, v i ∈ X) ∧
      dist (v 0) (v 3) = 1 ∧ dist (v 0) (v 4) = 1 ∧ dist (v 0) (v 6) = 1 ∧
      dist (v 1) (v 3) = 1 ∧ dist (v 1) (v 5) = 1 ∧ dist (v 1) (v 6) = 1 ∧
      dist (v 2) (v 4) = 1 ∧ dist (v 2) (v 5) = 1 ∧ dist (v 2) (v 6) = 1 ∧
      dist (v 3) (v 4) = 1 ∧ dist (v 3) (v 5) = 1 ∧ dist (v 4) (v 5) = 1 ∧
      dist (v 0) (v 5) < 1 ∧ dist (v 1) (v 4) < 1 ∧ dist (v 2) (v 3) < 1 ∧
      dist (v 3) (v 6) < 1 ∧ dist (v 4) (v 6) < 1 ∧ dist (v 5) (v 6) < 1 ∧
      (∀ x ∈ K, ∀ i : Fin 7, dist x (v i) = 1)) :
    ∀ (A Q : Finset (Space 5)),
      A ⊆ X → Q ⊆ X → Disjoint A Q → A.card = 2 → Q.card = 7 →
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → dist x y = 1) →
      (∀ a ∈ A, ∀ q ∈ Q, dist a q = 1) →
      IsCrit Q 4 →
      (∃ (rQ2 : ℝ) (φQ : Space 5 → Space 3), 0 ≤ rQ2 ∧ rQ2 < (1 : ℝ) / 2 ∧
        (∀ q ∈ Q, ‖φQ q‖ ^ 2 = rQ2) ∧ (∀ q1 ∈ Q, ∀ q2 ∈ Q, dist (φQ q1) (φQ q2) = dist q1 q2)) →
      False := by
  intro A Q hAX hQX hdisj hA2 hQ7 hAcl hAQ hcritQ ⟨rQ2, φQ, _, hrQ_lt, hφQn, hφQd⟩
  have hrQ_pos : 0 < rQ2 := by
    by_contra hle0
    have hcol1 := subColorable_of_r2_lt_quarter (r2 := rQ2) (X := Q.image φQ) (by linarith [not_lt.mp hle0])
      (fun z hz => by rcases Finset.mem_image.mp hz with ⟨q, hq, rfl⟩; exact hφQn q hq)
    exact hcritQ.2.1 (subColorable_le (by omega) (subColorable_of_isom_image φQ hφQd hcol1))
  let eQ : Fin 7 ≃ Q := (Q.equivFin.trans (finCongr hQ7)).symm
  let f : Fin 7 → Space 5 := fun i => (eQ i).1
  let g : Fin 7 → Space 3 := fun i => φQ (f i)
  have hf_mem : ∀ i : Fin 7, f i ∈ Q := fun i => (eQ i).2
  have hf_inj : Function.Injective f := fun i j hij => eQ.injective (Subtype.ext hij)
  have hg_norm : ∀ i : Fin 7, ‖g i‖ ^ 2 = rQ2 := fun i => hφQn (f i) (hf_mem i)
  have hg_dist : ∀ i j : Fin 7, dist (g i) (g j) = dist (f i) (f j) := fun i j => hφQd (f i) (hf_mem i) (f j) (hf_mem j)
  have hg_inj : Function.Injective g := fun i j hij =>
    hf_inj (dist_eq_zero.mp (by rw [← hg_dist i j, hij, dist_self]))
  let adj : Fin 7 → Fin 7 → Bool := fun i j => decide (dist (f i) (f j) = 1)
  have hadj_iff : ∀ i j, adj i j = true ↔ dist (f i) (f j) = 1 := fun i j => by
    simp [adj]
  have hadj_sym : ∀ i j, adj i j = adj j i := fun i j => by
    simp only [adj, dist_comm]
  have hadj_irr : ∀ i, adj i i = false := fun i => by
    simp [adj]
  have hdeg_eq : ∀ i : Fin 7, deg7 adj i = (Q.filter (fun y => dist (f i) y = 1)).card := by
    intro i
    rw [deg7, List.countP_eq_length_filter]
    have hcard_f : ((Finset.univ : Finset (Fin 7)).filter (fun j => adj i j = true)).card =
        (Q.filter (fun y => dist (f i) y = 1)).card := by
      refine Finset.card_bij (fun j _ => f j) ?_ ?_ ?_
      · intro j hj
        have hj' := (Finset.mem_filter.mp hj).2
        exact Finset.mem_filter.mpr ⟨hf_mem j, (hadj_iff i j).mp hj'⟩
      · intro j1 _ j2 _ heq; exact hf_inj heq
      · intro y hy
        have hy' := Finset.mem_filter.mp hy
        refine ⟨eQ.symm ⟨y, hy'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hadj_iff _ _).mpr ?_⟩, ?_⟩
        · dsimp only [f]; simp only [Equiv.apply_symm_apply]; exact hy'.2
        · dsimp only [f]; simp only [Equiv.apply_symm_apply]
    rw [← hcard_f]
    have hnodup : (List.finRange 7).Nodup := List.nodup_finRange 7
    have hto : ((List.finRange 7).filter (fun j => adj i j)).toFinset =
        (Finset.univ : Finset (Fin 7)).filter (fun j => adj i j = true) := by
      ext j; simp [List.mem_filter, List.mem_finRange]
    rw [← hto, List.toFinset_card_of_nodup (hnodup.filter _)]
  have hdeg_ge3 : ∀ i : Fin 7, 3 ≤ deg7 adj i := fun i => by
    rw [hdeg_eq i]; exact crit_deg_ge (by omega) hcritQ (f i) (hf_mem i)
  have hno_K4 : ∀ a b c d : Fin 7, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ¬ (adj a b = true ∧ adj a c = true ∧ adj a d = true ∧ adj b c = true ∧ adj b d = true ∧ adj c d = true) := by
    intro a b c d hab hac had hbc hbd hcd ⟨e1, e2, e3, e4, e5, e6⟩
    let K4 : Finset (Space 5) := {f a, f b, f c, f d}
    have hK4_sub : K4 ⊆ Q := by
      intro z hz; simp only [K4, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> exact hf_mem _
    have hK4_ss : K4 ⊂ Q := by
      rw [Finset.ssubset_iff_subset_ne]; refine ⟨hK4_sub, fun hEq => ?_⟩
      have hc := congrArg Finset.card hEq
      have hle4 : K4.card ≤ 4 := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)))
      omega
    obtain ⟨col, hcol⟩ := hcritQ.2.2 K4 hK4_ss
    have c1 := hcol ⟨f a, by simp [K4]⟩ ⟨f b, by simp [K4]⟩ ((hadj_iff a b).mp e1)
    have c2 := hcol ⟨f a, by simp [K4]⟩ ⟨f c, by simp [K4]⟩ ((hadj_iff a c).mp e2)
    have c3 := hcol ⟨f a, by simp [K4]⟩ ⟨f d, by simp [K4]⟩ ((hadj_iff a d).mp e3)
    have c4 := hcol ⟨f b, by simp [K4]⟩ ⟨f c, by simp [K4]⟩ ((hadj_iff b c).mp e4)
    have c5 := hcol ⟨f b, by simp [K4]⟩ ⟨f d, by simp [K4]⟩ ((hadj_iff b d).mp e5)
    have c6 := hcol ⟨f c, by simp [K4]⟩ ⟨f d, by simp [K4]⟩ ((hadj_iff c d).mp e6)
    have := (col ⟨f a, by simp [K4]⟩).2; have := (col ⟨f b, by simp [K4]⟩).2
    have := (col ⟨f c, by simp [K4]⟩).2; have := (col ⟨f d, by simp [K4]⟩).2
    have n1 : (col ⟨f a, by simp [K4]⟩).1 ≠ (col ⟨f b, by simp [K4]⟩).1 := fun h => c1 (Fin.ext h)
    have n2 : (col ⟨f a, by simp [K4]⟩).1 ≠ (col ⟨f c, by simp [K4]⟩).1 := fun h => c2 (Fin.ext h)
    have n3 : (col ⟨f a, by simp [K4]⟩).1 ≠ (col ⟨f d, by simp [K4]⟩).1 := fun h => c3 (Fin.ext h)
    have n4 : (col ⟨f b, by simp [K4]⟩).1 ≠ (col ⟨f c, by simp [K4]⟩).1 := fun h => c4 (Fin.ext h)
    have n5 : (col ⟨f b, by simp [K4]⟩).1 ≠ (col ⟨f d, by simp [K4]⟩).1 := fun h => c5 (Fin.ext h)
    have n6 : (col ⟨f c, by simp [K4]⟩).1 ≠ (col ⟨f d, by simp [K4]⟩).1 := fun h => c6 (Fin.ext h)
    omega
  have hno_K23 : ∀ a b : Fin 7, a ≠ b →
      ((Finset.univ : Finset (Fin 7)).filter (fun z => adj a z = true ∧ adj b z = true)).card ≤ 2 := by
    intro a b hab
    by_contra hgt
    have hge3 : 3 ≤ ((Finset.univ : Finset (Fin 7)).filter (fun z => adj a z = true ∧ adj b z = true)).card := by omega
    obtain ⟨T, hTsub, hT3⟩ := Finset.exists_subset_card_eq hge3
    obtain ⟨z1, z2, z3, h12, h13, h23, hTeq⟩ := Finset.card_eq_three.mp hT3
    have hz1T : z1 ∈ T := by rw [hTeq]; simp
    have hz2T : z2 ∈ T := by rw [hTeq]; simp
    have hz3T : z3 ∈ T := by rw [hTeq]; simp
    have hz1 := (Finset.mem_filter.mp (hTsub hz1T)).2
    have hz2 := (Finset.mem_filter.mp (hTsub hz2T)).2
    have hz3 := (Finset.mem_filter.mp (hTsub hz3T)).2
    exact no_K23_sphere3 hrQ_lt (fun h => hab (hg_inj h))
      (fun h => h12 (hg_inj h)) (fun h => h13 (hg_inj h)) (fun h => h23 (hg_inj h))
      (hg_norm a) (hg_norm b) (hg_norm z1) (hg_norm z2) (hg_norm z3)
      (by rw [hg_dist]; exact (hadj_iff a z1).mp hz1.1)
      (by rw [hg_dist]; exact (hadj_iff a z2).mp hz2.1)
      (by rw [hg_dist]; exact (hadj_iff a z3).mp hz3.1)
      (by rw [hg_dist]; exact (hadj_iff b z1).mp hz1.2)
      (by rw [hg_dist]; exact (hadj_iff b z2).mp hz2.2)
      (by rw [hg_dist]; exact (hadj_iff b z3).mp hz3.2)
  have hnonadj_deg_sum : ∀ a b : Fin 7, a ≠ b → adj a b = false → deg7 adj a + deg7 adj b ≤ 7 := by
    intro a b hab hnab
    let Sa : Finset (Fin 7) := Finset.univ.filter (fun z => adj a z = true)
    let Sb : Finset (Fin 7) := Finset.univ.filter (fun z => adj b z = true)
    have hSa_card : Sa.card = deg7 adj a := by
      rw [deg7, List.countP_eq_length_filter]
      have hto : ((List.finRange 7).filter (fun j => adj a j)).toFinset = Sa := by
        ext j; simp [Sa, List.mem_filter, List.mem_finRange]
      rw [← hto, List.toFinset_card_of_nodup ((List.nodup_finRange 7).filter _)]
    have hSb_card : Sb.card = deg7 adj b := by
      rw [deg7, List.countP_eq_length_filter]
      have hto : ((List.finRange 7).filter (fun j => adj b j)).toFinset = Sb := by
        ext j; simp [Sb, List.mem_filter, List.mem_finRange]
      rw [← hto, List.toFinset_card_of_nodup ((List.nodup_finRange 7).filter _)]
    have hunion_sub : Sa ∪ Sb ⊆ (Finset.univ.erase a).erase b := by
      intro z hz
      have hza : z ≠ a := by
        rintro rfl
        rcases Finset.mem_union.mp hz with h1 | h2
        · simp [Sa, hadj_irr] at h1
        · rw [Finset.mem_filter] at h2; rw [hadj_sym b z, hnab] at h2; cases h2.2
      have hzb : z ≠ b := by
        rintro rfl
        rcases Finset.mem_union.mp hz with h1 | h2
        · simp [Sa, hnab] at h1
        · simp [Sb, hadj_irr] at h2
      exact Finset.mem_erase.mpr ⟨hzb, Finset.mem_erase.mpr ⟨hza, Finset.mem_univ z⟩⟩
    have hunion_le5 : (Sa ∪ Sb).card ≤ 5 := by
      have h1 := Finset.card_le_card hunion_sub
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin] at h1
      exact h1
    have hinter_eq : Sa ∩ Sb = Finset.univ.filter (fun z => adj a z = true ∧ adj b z = true) := by
      ext z; simp [Sa, Sb]
    have hinter_le2 : (Sa ∩ Sb).card ≤ 2 := by rw [hinter_eq]; exact hno_K23 a b hab
    have hcard_eq := Finset.card_union_add_card_inter Sa Sb
    omega
  have hdeg_ne6 : ∀ i : Fin 7, deg7 adj i ≠ 6 := by
    intro i h6
    have hQ_er_sub : Q.erase (f i) ⊆ Q.filter (fun y => dist (f i) y = 1) := by
      have hsub : Q.filter (fun y => dist (f i) y = 1) ⊆ Q.erase (f i) := by
        intro y hy; have hy1 := Finset.mem_filter.mp hy
        exact Finset.mem_erase.mpr ⟨fun h => by rw [h] at hy1; simp at hy1, hy1.1⟩
      have hEq := Finset.eq_of_subset_of_card_le hsub
        (by rw [Finset.card_erase_of_mem (hf_mem i), hQ7, ← hdeg_eq i, h6])
      exact hEq.symm.subset
    have hjoin_i : ∀ y ∈ Q.erase (f i), dist (f i) y = 1 := fun y hy => (Finset.mem_filter.mp (hQ_er_sub hy)).2
    have hnot2 : ¬ SubColorable (Q.erase (f i)) 2 := by
      intro hcol2
      have hU : ({f i} : Finset (Space 5)) ∪ Q.erase (f i) = Q := by
        rw [Finset.singleton_union, Finset.insert_erase (hf_mem i)]
      exact hcritQ.2.1 (subColorable_join hU (subColorable_of_card_le (by simp)) hcol2)
    obtain ⟨M, hMsub, hMnot, hMcrit⟩ := exists_minimal_noncolorable (Q.erase (f i)) 2 hnot2
    have hcritM : IsCrit M 3 := ⟨by omega, hMnot, hMcrit⟩
    -- Embed Q.erase (f i) on a circle via neighborhood_sphere_embed on φQ '' Q!
    obtain ⟨rN2, ψN, hrN_lt, hψNn, hψNd⟩ :=
      neighborhood_sphere_embed (d := 3) (by omega) hrQ_pos hrQ_lt (Finset.mem_image_of_mem φQ (hf_mem i))
        (fun z hz => by rcases Finset.mem_image.mp hz with ⟨q, hq, rfl⟩; exact hφQn q hq)
    have hM_in_N : ∀ m ∈ M, φQ m ∈ (Q.image φQ).filter (fun z => dist (φQ (f i)) z = 1) := by
      intro m hm
      have hm_er := hMsub hm
      have hmQ := Finset.mem_of_mem_erase hm_er
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem φQ hmQ, by rw [hφQd (f i) (hf_mem i) m hmQ]; exact hjoin_i m hm_er⟩
    have hψM_dist : ∀ m1 ∈ M, ∀ m2 ∈ M, dist (ψN (φQ m1)) (ψN (φQ m2)) = dist m1 m2 := by
      intro m1 hm1 m2 hm2
      rw [hψNd (φQ m1) (hM_in_N m1 hm1) (φQ m2) (hM_in_N m2 hm2),
        hφQd m1 (Finset.mem_of_mem_erase (hMsub hm1)) m2 (Finset.mem_of_mem_erase (hMsub hm2))]
    have hψM_inj : Set.InjOn (fun x => ψN (φQ x)) (M : Set (Space 5)) := by
      intro x hx y hy hxy
      dsimp only at hxy
      exact dist_eq_zero.mp (by rw [← hψM_dist x hx y hy, hxy, dist_self])
    have hrN_pos : 0 < rN2 := by
      by_contra hle0
      have hcol1 := subColorable_of_r2_lt_quarter (r2 := rN2) (X := M.image (fun x => ψN (φQ x))) (by linarith [not_lt.mp hle0])
        (fun z hz => by rcases Finset.mem_image.mp hz with ⟨m, hm, rfl⟩; exact hψNn (φQ m) (hM_in_N m hm))
      exact hcritM.2.1 (subColorable_le (by omega) (subColorable_of_isom_image (fun x => ψN (φQ x)) hψM_dist hcol1))
    have hM_deg2 : ∀ m ∈ M, (M.filter (fun y => dist m y = 1)).card = 2 := by
      intro m hm
      apply le_antisymm
      · have hsub : (M.filter (fun y => dist m y = 1)).image (fun x => ψN (φQ x)) ⊆
            (M.image (fun x => ψN (φQ x))).filter (fun z => dist (ψN (φQ m)) z = 1) := by
          intro z hz; rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
          have hy1 := Finset.mem_filter.mp hy
          exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hy1.1, by rw [hψM_dist m hm y hy1.1]; exact hy1.2⟩
        have h1 := sphere2_deg_le_two hrN_pos (X := M.image (fun x => ψN (φQ x)))
          (fun z hz => by rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩; exact hψNn (φQ y) (hM_in_N y hy))
          (ψN (φQ m)) (Finset.mem_image_of_mem _ hm)
        have h2 : (M.filter (fun y => dist m y = 1)).card = ((M.filter (fun y => dist m y = 1)).image (fun x => ψN (φQ x))).card :=
          (Finset.card_image_of_injOn (hψM_inj.mono (Finset.filter_subset _ _))).symm
        rw [h2]; exact (Finset.card_le_card hsub).trans h1
      · exact crit_deg_ge (by omega) hcritM m hm
    have hMge3 : 3 ≤ M.card := crit_card_ge hcritM
    have hMle6 : M.card ≤ 6 := by
      have := Finset.card_le_card hMsub; rw [Finset.card_erase_of_mem (hf_mem i), hQ7] at this; exact this
    by_cases hM4 : M.card = 4
    · exact crit3_deg2_card_ne_four hM4 hM_deg2 hcritM
    by_cases hM6 : M.card = 6
    · exact crit3_deg2_card_ne_six hM6 hM_deg2 hcritM
    -- M.card = 3 or 5 => insert (f i) M is a proper subset of Q of size 4 or 6, hence 3-colorable, contradicting M not 2-colorable!
    have hfi_notM : f i ∉ M := fun h => (Finset.mem_erase.mp (hMsub h)).1 rfl
    have hins_ss : insert (f i) M ⊂ Q := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.insert_subset (hf_mem i) (hMsub.trans (Finset.erase_subset _ _)), fun hEq => ?_⟩
      have hc := congrArg Finset.card hEq
      rw [Finset.card_insert_of_notMem hfi_notM, hQ7] at hc; omega
    obtain ⟨col, hcol⟩ := hcritQ.2.2 (insert (f i) M) hins_ss
    apply hcritM.2.1
    -- M only uses colors != col (f i), so at most 2 colors!
    let cM : M → Fin 3 := fun m => col ⟨m.1, Finset.mem_insert_of_mem m.2⟩
    have hcM : ∀ m1 m2 : M, dist m1.1 m2.1 = 1 → cM m1 ≠ cM m2 :=
      fun m1 m2 hd => hcol ⟨m1.1, Finset.mem_insert_of_mem m1.2⟩ ⟨m2.1, Finset.mem_insert_of_mem m2.2⟩ hd
    have himg_sub : Finset.univ.image cM ⊆ Finset.univ.erase (col ⟨f i, Finset.mem_insert_self _ _⟩) := by
      intro c hc; rcases Finset.mem_image.mp hc with ⟨m, -, rfl⟩
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      exact (hcol ⟨f i, Finset.mem_insert_self _ _⟩ ⟨m.1, Finset.mem_insert_of_mem m.2⟩ (hjoin_i m.1 (hMsub m.2))).symm
    have hcard_le2 : (Finset.univ.image cM).card ≤ 2 := by
      have h1 := Finset.card_le_card himg_sub
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h1; exact h1
    exact subColorable_le hcard_le2 (subColorable_of_image_card cM hcM)
  have hdeg_le4 : ∀ i : Fin 7, deg7 adj i ≤ 4 := by
    intro i
    have hle6 : deg7 adj i ≤ 6 := by
      rw [hdeg_eq i]
      have hsub : Q.filter (fun y => dist (f i) y = 1) ⊆ Q.erase (f i) := by
        intro y hy; have hy1 := Finset.mem_filter.mp hy
        exact Finset.mem_erase.mpr ⟨fun h => by rw [h] at hy1; simp at hy1, hy1.1⟩
      have := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem (hf_mem i), hQ7] at this; exact this
    by_contra hgt
    have h5 : deg7 adj i = 5 := by have := hdeg_ne6 i; omega
    -- Exists j != i with adj i j = false
    have hex_non : ∃ j : Fin 7, j ≠ i ∧ adj i j = false := by
      by_contra hall; push Not at hall
      have hsub : (Finset.univ : Finset (Fin 7)).erase i ⊆ Finset.univ.filter (fun j => adj i j = true) := by
        intro j hj
        have hji := (Finset.mem_erase.mp hj).1
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
        cases hb : adj i j
        · exact False.elim (hall j hji hb)
        · rfl
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hle
      have hcard_eq : (Finset.univ.filter (fun j => adj i j = true)).card = deg7 adj i := by
        rw [deg7, List.countP_eq_length_filter]
        have hto : ((List.finRange 7).filter (fun j => adj i j)).toFinset =
            Finset.univ.filter (fun j => adj i j = true) := by
          ext j; simp [List.mem_filter, List.mem_finRange]
        rw [← hto, List.toFinset_card_of_nodup ((List.nodup_finRange 7).filter _)]
      omega
    rcases hex_non with ⟨j, hji, hnij⟩
    have hsum := hnonadj_deg_sum i j hji.symm hnij
    have hj3 := hdeg_ge3 j
    omega
  -- Handshaking parity on Fin 7: ∑ deg7 adj i is even => D4.card is odd, and D4 is a clique => D4.card = 1 or 3!
  let D4 : Finset (Fin 7) := Finset.univ.filter (fun i => deg7 adj i = 4)
  have hD4_cl : ∀ a ∈ D4, ∀ b ∈ D4, a ≠ b → adj a b = true := by
    intro a ha b hb hab
    cases h : adj a b
    · exfalso
      have hda := (Finset.mem_filter.mp ha).2
      have hdb := (Finset.mem_filter.mp hb).2
      have := hnonadj_deg_sum a b hab h; omega
    · rfl
  have hD4_le3 : D4.card ≤ 3 := by
    by_contra hgt
    have hge4 : 4 ≤ D4.card := by omega
    obtain ⟨T, hTsub, hT4⟩ := Finset.exists_subset_card_eq hge4
    rcases Finset.card_eq_succ.mp hT4 with ⟨a, T1, haT1, hTeq1, hT1c⟩
    obtain ⟨b, c, d, hbc, hbd, hcd, hT1eq⟩ := Finset.card_eq_three.mp hT1c
    have haD : a ∈ D4 := hTsub (hTeq1 ▸ Finset.mem_insert_self _ _)
    have hbT1 : b ∈ T1 := by rw [hT1eq]; simp
    have hcT1 : c ∈ T1 := by rw [hT1eq]; simp
    have hdT1 : d ∈ T1 := by rw [hT1eq]; simp
    have hbD : b ∈ D4 := hTsub (by rw [← hTeq1]; exact Finset.mem_insert_of_mem hbT1)
    have hcD : c ∈ D4 := hTsub (by rw [← hTeq1]; exact Finset.mem_insert_of_mem hcT1)
    have hdD : d ∈ D4 := hTsub (by rw [← hTeq1]; exact Finset.mem_insert_of_mem hdT1)
    have hab : a ≠ b := fun h => haT1 (h ▸ hbT1)
    have hac : a ≠ c := fun h => haT1 (h ▸ hcT1)
    have had : a ≠ d := fun h => haT1 (h ▸ hdT1)
    exact hno_K4 a b c d hab hac had hbc hbd hcd
      ⟨hD4_cl a haD b hbD hab, hD4_cl a haD c hcD hac, hD4_cl a haD d hdD had,
       hD4_cl b hbD c hcD hbc, hD4_cl b hbD d hdD hbd, hD4_cl c hcD d hdD hcd⟩
  have hsum_deg : ∑ i : Fin 7, deg7 adj i = 21 + D4.card := by
    have h1 : ∀ i : Fin 7, deg7 adj i = 3 + if i ∈ D4 then 1 else 0 := by
      intro i
      have h3 := hdeg_ge3 i; have h4 := hdeg_le4 i
      by_cases hi : i ∈ D4
      · have := (Finset.mem_filter.mp hi).2; simp [hi]; omega
      · have hne4 : deg7 adj i ≠ 4 := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        simp [hi]; omega
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp
  have hsum_even : Even (∑ i : Fin 7, deg7 adj i) := by
    have h1 : ∑ i : Fin 7, deg7 adj i = ∑ i : Fin 7, ∑ j : Fin 7, if adj i j then 1 else 0 := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [deg7_eq_sum, sum_fin7]
    rw [h1]
    have hsplit : (∑ i : Fin 7, ∑ j : Fin 7, if adj i j then 1 else 0) =
        (∑ i : Fin 7, ∑ j : Fin 7, if i.1 < j.1 ∧ adj i j = true then 1 else 0) +
        (∑ i : Fin 7, ∑ j : Fin 7, if j.1 < i.1 ∧ adj i j = true then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases hij : i = j
      · subst hij; simp [hadj_irr]
      · have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hnot : ¬ j.1 < i.1 := not_lt.mpr hlt.le
          cases adj i j <;> simp [hlt, hnot]
        · have hnot : ¬ i.1 < j.1 := not_lt.mpr hgt.le
          cases adj i j <;> simp [hgt, hnot]
    have hsym_sum : (∑ i : Fin 7, ∑ j : Fin 7, if j.1 < i.1 ∧ adj i j = true then 1 else 0) =
        (∑ i : Fin 7, ∑ j : Fin 7, if i.1 < j.1 ∧ adj i j = true then 1 else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      rw [hadj_sym j i]
    rw [hsplit, hsym_sum]
    exact ⟨∑ i : Fin 7, ∑ j : Fin 7, if i.1 < j.1 ∧ adj i j = true then 1 else 0, rfl⟩
  have hD4_odd : D4.card = 1 ∨ D4.card = 3 := by
    rcases hsum_even with ⟨k, hk⟩; omega
  -- Helper: properties preserved under any permutation σ of Fin 7
  have hperm_props : ∀ (σ : Equiv.Perm (Fin 7)),
      let adj' : Fin 7 → Fin 7 → Bool := fun i j => adj (σ i) (σ j)
      (∀ i j, adj' i j = adj' j i) ∧ (∀ i, adj' i i = false) ∧
      (∀ i, deg7 adj' i = deg7 adj (σ i)) ∧
      hasK4Bool adj' = false ∧ hasK23Bool adj' = false ∧ is3ColBool adj' = false := by
    intro σ
    let adj' : Fin 7 → Fin 7 → Bool := fun i j => adj (σ i) (σ j)
    have hsym' : ∀ i j, adj' i j = adj' j i := fun i j => hadj_sym (σ i) (σ j)
    have hirr' : ∀ i, adj' i i = false := fun i => hadj_irr (σ i)
    have hdeg' : ∀ i, deg7 adj' i = deg7 adj (σ i) := by
      intro i
      have hL : deg7 adj' i = (Finset.univ.filter (fun j => adj' i j = true)).card := by
        rw [deg7, List.countP_eq_length_filter]
        have hto : ((List.finRange 7).filter (fun j => adj' i j)).toFinset =
            Finset.univ.filter (fun j => adj' i j = true) := by ext j; simp [List.mem_filter, List.mem_finRange]
        rw [← hto, List.toFinset_card_of_nodup ((List.nodup_finRange 7).filter _)]
      have hR : deg7 adj (σ i) = (Finset.univ.filter (fun j => adj (σ i) j = true)).card := by
        rw [deg7, List.countP_eq_length_filter]
        have hto : ((List.finRange 7).filter (fun j => adj (σ i) j)).toFinset =
            Finset.univ.filter (fun j => adj (σ i) j = true) := by ext j; simp [List.mem_filter, List.mem_finRange]
        rw [← hto, List.toFinset_card_of_nodup ((List.nodup_finRange 7).filter _)]
      rw [hL, hR]
      refine Finset.card_bij (fun j _ => σ j) ?_ ?_ ?_
      · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
      · intro j1 _ j2 _ h; exact σ.injective h
      · intro j hj
        exact ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [adj', (Finset.mem_filter.mp hj).2]⟩,
          Equiv.apply_symm_apply σ j⟩
    have hK4' : hasK4Bool adj' = false := by
      cases h : hasK4Bool adj'
      · rfl
      · exfalso
        simp only [hasK4Bool, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with ⟨a, -, b, -, ⟨hab, eab⟩, c, -, ⟨⟨hbc, eac⟩, ebc⟩, d, -, ⟨⟨⟨hcd, ead⟩, ebd⟩, ecd⟩⟩
        exact hno_K4 (σ a) (σ b) (σ c) (σ d)
          (fun h => by have := σ.injective h; omega) (fun h => by have := σ.injective h; omega)
          (fun h => by have := σ.injective h; omega) (fun h => by have := σ.injective h; omega)
          (fun h => by have := σ.injective h; omega) (fun h => by have := σ.injective h; omega)
          ⟨eab, eac, ead, ebc, ebd, ecd⟩
    have hK23' : hasK23Bool adj' = false := by
      cases h : hasK23Bool adj'
      · rfl
      · exfalso
        simp only [hasK23Bool, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with ⟨a, -, b, -, hab, hcnt⟩
        have hcard : 3 ≤ (Finset.univ.filter (fun z => adj (σ a) z = true ∧ adj (σ b) z = true)).card := by
          have hL : (List.finRange 7).countP (fun z => adj' a z && adj' b z) =
              (Finset.univ.filter (fun z => adj' a z = true ∧ adj' b z = true)).card := by
            rw [List.countP_eq_length_filter]
            have hto : ((List.finRange 7).filter (fun z => adj' a z && adj' b z)).toFinset =
                Finset.univ.filter (fun z => adj' a z = true ∧ adj' b z = true) := by
              ext z; simp [List.mem_filter, List.mem_finRange]
            rw [← hto, List.toFinset_card_of_nodup ((List.nodup_finRange 7).filter _)]
          rw [hL] at hcnt
          have heq : (Finset.univ.filter (fun z => adj' a z = true ∧ adj' b z = true)).card =
              (Finset.univ.filter (fun z => adj (σ a) z = true ∧ adj (σ b) z = true)).card := by
            refine Finset.card_bij (fun z _ => σ z) ?_ ?_ ?_
            · intro z hz; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩
            · intro z1 _ z2 _ he; exact σ.injective he
            · intro z hz; exact ⟨σ.symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [adj', (Finset.mem_filter.mp hz).2]⟩, Equiv.apply_symm_apply σ z⟩
          omega
        have hle2 := hno_K23 (σ a) (σ b) (fun h => by have := σ.injective h; omega)
        omega
    have h3col' : is3ColBool adj' = false := by
      cases h : is3ColBool adj'
      · rfl
      · exfalso
        obtain ⟨c, hc⟩ := is3ColBool_sound adj' hsym' hirr' h
        apply hcritQ.2.1
        refine ⟨fun q => c (σ.symm (eQ.symm q)), ?_⟩
        intro q1 q2 hd
        have hadj12 : adj' (σ.symm (eQ.symm q1)) (σ.symm (eQ.symm q2)) = true := by
          dsimp only [adj']; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, hadj_iff]
          dsimp only [f]; simp only [Equiv.apply_symm_apply]; exact hd
        exact hc _ _ hadj12
    exact ⟨hsym', hirr', hdeg', hK4', hK23', h3col'⟩
  -- Dispatch on D4.card = 1 vs D4.card = 3!
  rcases hD4_odd with hD4_1 | hD4_3
  · -- CASE 1: unique deg-4 vertex u0
    obtain ⟨u0, hu0_eq⟩ := Finset.card_eq_one.mp hD4_1
    have hu0_mem : u0 ∈ D4 := by rw [hu0_eq]; exact Finset.mem_singleton_self u0
    have hu0_deg4 : deg7 adj u0 = 4 := (Finset.mem_filter.mp hu0_mem).2
    let N0 : Finset (Fin 7) := Finset.univ.filter (fun j => adj u0 j = true)
    have hN0_card : N0.card = 4 := by
      rw [← hu0_deg4, deg7, List.countP_eq_length_filter]
      have hto : ((List.finRange 7).filter (fun j => adj u0 j)).toFinset = N0 := by
        ext j; simp [N0, List.mem_filter, List.mem_finRange]
      rw [← hto, List.toFinset_card_of_nodup ((List.nodup_finRange 7).filter _)]
    have hu0_notN0 : u0 ∉ N0 := by simp [N0, hadj_irr]
    -- Build permutation σ with σ 0 = u0 and σ '' {1,2,3,4} = N0
    have hcard_rest : (Finset.univ.erase u0).card = (Finset.univ.erase (0 : Fin 7)).card := by simp
    let τ0 : Equiv.Perm (Fin 7) := Equiv.swap 0 u0
    have hτ0_0 : τ0 0 = u0 := Equiv.swap_apply_left 0 u0
    let N0' : Finset (Fin 7) := N0.image τ0.symm
    have h0_notN0' : (0 : Fin 7) ∉ N0' := by
      intro hmem; rcases Finset.mem_image.mp hmem with ⟨x, hx, hx0⟩
      have : x = u0 := by rw [← hτ0_0, ← hx0, Equiv.apply_symm_apply]
      exact hu0_notN0 (this ▸ hx)
    let T14 : Finset (Fin 7) := {1, 2, 3, 4}
    have hN0'_card : N0'.card = T14.card := by
      rw [Finset.card_image_of_injective _ τ0.symm.injective, hN0_card]; decide
    -- Map T14 to N0' while fixing 0 (via subtype Finset.univ.erase 0)
    have hcard_S : (Finset.univ.filter (fun x : Fin 7 => x ∈ T14)).card =
        (Finset.univ.filter (fun x : Fin 7 => x ∈ N0')).card := by
      simp [hN0'_card]
    have h1_c : Fintype.card {x : Fin 7 // x ∈ T14} = Fintype.card {y : Fin 7 // y ∈ N0'} := by
      simp [hN0'_card]
    have h2_c : Fintype.card {x : Fin 7 // x ≠ 0 ∧ x ∉ T14} = Fintype.card {y : Fin 7 // y ≠ 0 ∧ y ∉ N0'} := by
      have hL : (Finset.univ.filter (fun x : Fin 7 => x ≠ 0 ∧ x ∉ T14)).card = 2 := by
        have : Finset.univ.filter (fun x : Fin 7 => x ≠ 0 ∧ x ∉ T14) = ({5, 6} : Finset (Fin 7)) := by decide
        rw [this]; decide
      have hR : (Finset.univ.filter (fun y : Fin 7 => y ≠ 0 ∧ y ∉ N0')).card = 2 := by
        have hsub : insert (0 : Fin 7) N0' ⊆ Finset.univ := Finset.subset_univ _
        have hcomp : Finset.univ.filter (fun y : Fin 7 => y ≠ 0 ∧ y ∉ N0') = Finset.univ \ insert 0 N0' := by
          ext y; simp [and_comm]
        rw [hcomp]
        have h1 := Finset.card_sdiff_add_card_eq_card hsub
        rw [Finset.card_insert_of_notMem h0_notN0', Finset.card_univ, Fintype.card_fin] at h1
        have hN0'4 : N0'.card = 4 := by rw [Finset.card_image_of_injective _ τ0.symm.injective, hN0_card]
        omega
      rw [Fintype.card_subtype, Fintype.card_subtype, hL, hR]
    let e1 : {x : Fin 7 // x ∈ T14} ≃ {y : Fin 7 // y ∈ N0'} := Fintype.equivOfCardEq h1_c
    let e2 : {x : Fin 7 // x ≠ 0 ∧ x ∉ T14} ≃ {y : Fin 7 // y ≠ 0 ∧ y ∉ N0'} := Fintype.equivOfCardEq h2_c
    let p1 : Fin 7 → Fin 7 := fun x =>
      if hx0 : x = 0 then 0
      else if hxT : x ∈ T14 then (e1 ⟨x, hxT⟩).1
      else (e2 ⟨x, ⟨hx0, hxT⟩⟩).1
    let q1 : Fin 7 → Fin 7 := fun y =>
      if hy0 : y = 0 then 0
      else if hyN : y ∈ N0' then (e1.symm ⟨y, hyN⟩).1
      else (e2.symm ⟨y, ⟨hy0, hyN⟩⟩).1
    have h0_notT14 : (0 : Fin 7) ∉ T14 := by decide
    have hpq : Function.LeftInverse q1 p1 := by
      intro x
      by_cases hx0 : x = 0
      · simp [p1, q1, hx0]
      · by_cases hxT : x ∈ T14
        · have hmem := (e1 ⟨x, hxT⟩).2
          have hne0 : (e1 ⟨x, hxT⟩).1 ≠ 0 := fun h => h0_notN0' (h ▸ hmem)
          simp only [p1, dif_neg hx0, dif_pos hxT, q1, dif_neg hne0, dif_pos hmem, Subtype.coe_eta, Equiv.symm_apply_apply]
        · have hspec := (e2 ⟨x, ⟨hx0, hxT⟩⟩).2
          simp only [p1, dif_neg hx0, dif_neg hxT, q1, dif_neg hspec.1, dif_neg hspec.2, Subtype.coe_eta, Equiv.symm_apply_apply]
    have hqp : Function.RightInverse q1 p1 := by
      intro y
      by_cases hy0 : y = 0
      · simp [p1, q1, hy0]
      · by_cases hyN : y ∈ N0'
        · have hmem := (e1.symm ⟨y, hyN⟩).2
          have hne0 : (e1.symm ⟨y, hyN⟩).1 ≠ 0 := fun h => h0_notT14 (h ▸ hmem)
          simp only [q1, dif_neg hy0, dif_pos hyN, p1, dif_neg hne0, dif_pos hmem, Subtype.coe_eta, Equiv.apply_symm_apply]
        · have hspec := (e2.symm ⟨y, ⟨hy0, hyN⟩⟩).2
          simp only [q1, dif_neg hy0, dif_neg hyN, p1, dif_neg hspec.1, dif_neg hspec.2, Subtype.coe_eta, Equiv.apply_symm_apply]
    let τ1 : Equiv.Perm (Fin 7) := ⟨p1, q1, hpq, hqp⟩
    let σ : Equiv.Perm (Fin 7) := τ1.trans τ0
    have hσ0 : σ 0 = u0 := by simp [σ, τ1, p1, hτ0_0]
    let adj' : Fin 7 → Fin 7 → Bool := fun i j => adj (σ i) (σ j)
    obtain ⟨hsym', hirr', hdeg', hK4', hK23', h3col'⟩ := hperm_props σ
    change ∀ i j, adj' i j = adj' j i at hsym'
    change ∀ i, adj' i i = false at hirr'
    change ∀ i, deg7 adj' i = deg7 adj (σ i) at hdeg'
    change hasK4Bool adj' = false at hK4'
    change hasK23Bool adj' = false at hK23'
    change is3ColBool adj' = false at h3col'
    have hadj'0 : ∀ j : Fin 7, adj' 0 j = (j == 1 || j == 2 || j == 3 || j == 4) := by
      intro j
      have hmem_iff : adj' 0 j = true ↔ j ∈ T14 := by
        dsimp only [adj']; rw [hσ0]
        constructor
        · intro h1
          have hN : σ j ∈ N0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
          have hN' : τ1 j ∈ N0' := by
            have : τ0.symm (σ j) = τ1 j := by simp [σ]
            rw [← this]; exact Finset.mem_image_of_mem _ hN
          by_contra hjnot
          by_cases hj0 : j = 0
          · subst hj0; exact h0_notN0' (by simpa [τ1, p1] using hN')
          · have := (e2 ⟨j, ⟨hj0, hjnot⟩⟩).2.2
            exact this (by simpa [τ1, p1, hj0, hjnot] using hN')
        · intro hjT
          have hj0 : j ≠ 0 := fun h => h0_notT14 (h ▸ hjT)
          have hN' : τ1 j ∈ N0' := by simpa [τ1, p1, hj0, hjT] using (e1 ⟨j, hjT⟩).2
          rcases Finset.mem_image.mp hN' with ⟨x, hx, hxeq⟩
          have hσj : σ j = x := by
            dsimp only [σ]; rw [Equiv.trans_apply, ← hxeq, Equiv.apply_symm_apply]
          rw [hσj]; exact (Finset.mem_filter.mp hx).2
      exact Bool.eq_iff_iff.mpr (hmem_iff.trans (by fin_cases j <;> decide))
    have hdeg'3 : ∀ i : Fin 7, i ≠ 0 → deg7 adj' i = 3 := by
      intro i hi0
      rw [hdeg' i]
      have hne_u0 : σ i ≠ u0 := fun h => hi0 (σ.injective (h.trans hσ0.symm))
      have hnotD4 : σ i ∉ D4 := by rw [hu0_eq, Finset.mem_singleton]; exact hne_u0
      have h3 := hdeg_ge3 (σ i); have h4 := hdeg_le4 (σ i)
      have hne4 : deg7 adj (σ i) ≠ 4 := fun h => hnotD4 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      omega
    -- Must have adj' 5 6 = true, else 0 and 5 share 3 common neighbors in {1,2,3,4} -> contradicts hK23'
    have hadj'56 : adj' 5 6 = true := by
      cases h56 : adj' 5 6
      · exfalso
        have h50 : adj' 5 0 = false := by rw [hsym']; exact hadj'0 5
        have h55 : adj' 5 5 = false := hirr' 5
        have hd5 : deg7 adj' 5 = 3 := hdeg'3 5 (by decide)
        rw [deg7_eq_sum, h50, h55, h56] at hd5
        have h00 : adj' 0 0 = false := by rw [hadj'0]; decide
        have h01 : adj' 0 1 = true := by rw [hadj'0]; decide
        have h02 : adj' 0 2 = true := by rw [hadj'0]; decide
        have h03 : adj' 0 3 = true := by rw [hadj'0]; decide
        have h04 : adj' 0 4 = true := by rw [hadj'0]; decide
        have h05 : adj' 0 5 = false := by rw [hadj'0]; decide
        have h06 : adj' 0 6 = false := by rw [hadj'0]; decide
        have hcnt : (List.finRange 7).countP (fun z => adj' 0 z && adj' 5 z) = 3 := by
          simp only [list_finRange7, countP_cons_eq, List.countP_nil,
            h00, h01, h02, h03, h04, h05, h06, Bool.false_and, Bool.true_and]
          omega
        have hK23_t : hasK23Bool adj' = true := by
          simp only [hasK23Bool, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨0, List.mem_finRange 0, 5, List.mem_finRange 5, by decide, by omega⟩
        rw [hK23'] at hK23_t; cases hK23_t
      · rfl
    -- Compute bitmasks m5, m6, m14
    let m5 : ℕ := (if adj' 5 1 then 1 else 0) + (if adj' 5 2 then 2 else 0) +
                  (if adj' 5 3 then 4 else 0) + (if adj' 5 4 then 8 else 0)
    let m6 : ℕ := (if adj' 6 1 then 1 else 0) + (if adj' 6 2 then 2 else 0) +
                  (if adj' 6 3 then 4 else 0) + (if adj' 6 4 then 8 else 0)
    let m14 : ℕ := (if adj' 1 2 then 1 else 0) + (if adj' 1 3 then 2 else 0) +
                   (if adj' 1 4 then 4 else 0) + (if adj' 2 3 then 8 else 0) +
                   (if adj' 2 4 then 16 else 0) + (if adj' 3 4 then 32 else 0)
    have h00' : adj' 0 0 = false := by rw [hadj'0]; decide
    have h01' : adj' 0 1 = true := by rw [hadj'0]; decide
    have h02' : adj' 0 2 = true := by rw [hadj'0]; decide
    have h03' : adj' 0 3 = true := by rw [hadj'0]; decide
    have h04' : adj' 0 4 = true := by rw [hadj'0]; decide
    have h05' : adj' 0 5 = false := by rw [hadj'0]; decide
    have h06' : adj' 0 6 = false := by rw [hadj'0]; decide
    have hm5 : m5 ∈ pairs4 := by
      apply mem_pairs4_of_sum2
      have hd5 := hdeg'3 5 (by decide)
      rw [deg7_eq_sum, hsym' 5 0, h05', hirr' 5, hadj'56] at hd5
      simp only [Bool.false_eq_true, ↓reduceIte] at hd5; omega
    have hm6 : m6 ∈ pairs4 := by
      apply mem_pairs4_of_sum2
      have hd6 := hdeg'3 6 (by decide)
      rw [deg7_eq_sum, hsym' 6 0, h06', hsym' 6 5, hadj'56, hirr' 6] at hd6
      simp only [Bool.false_eq_true, ↓reduceIte] at hd6; omega
    have hm14 : m14 ∈ pairs6_2 := by
      apply mem_pairs6_2_of_sum2
      have h1 := hdeg'3 1 (by decide); rw [deg7_eq_sum, hsym' 1 0, h01', hirr' 1, hsym' 1 5, hsym' 1 6] at h1
      have h2 := hdeg'3 2 (by decide); rw [deg7_eq_sum, hsym' 2 0, h02', hirr' 2, hsym' 2 1, hsym' 2 5, hsym' 2 6] at h2
      have h3 := hdeg'3 3 (by decide); rw [deg7_eq_sum, hsym' 3 0, h03', hirr' 3, hsym' 3 1, hsym' 3 2, hsym' 3 5, hsym' 3 6] at h3
      have h4 := hdeg'3 4 (by decide); rw [deg7_eq_sum, hsym' 4 0, h04', hirr' 4, hsym' 4 1, hsym' 4 2, hsym' 4 3, hsym' 4 5, hsym' 4 6] at h4
      have hd5 := hdeg'3 5 (by decide); rw [deg7_eq_sum, hsym' 5 0, h05', hirr' 5, hadj'56] at hd5
      have hd6 := hdeg'3 6 (by decide); rw [deg7_eq_sum, hsym' 6 0, h06', hsym' 6 5, hadj'56, hirr' 6] at hd6
      simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 h3 h4 hd5 hd6
      omega
    have hadj'_eq : adj' = mkCase1 m5 m6 m14 :=
      eq_mkCase1 adj' hsym' hirr' h01' h02' h03' h04' h05' h06' hadj'56
    have hmoser : isMoserCase1 adj' = true := by
      have hchk := List.all_eq_true.mp checkCase1_all m5 hm5
      have hchk2 := List.all_eq_true.mp (List.all_eq_true.mp hchk m6 hm6) m14 hm14
      rw [← hadj'_eq] at hchk2
      simp only [hdeg'3 1 (by decide), hdeg'3 2 (by decide), hdeg'3 3 (by decide), hdeg'3 4 (by decide),
        hK4', hK23', h3col', beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or,
        Bool.false_eq_true, ↓reduceIte] at hchk2
      exact hchk2
    simp only [isMoserCase1, List.any_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at hmoser
    rcases hmoser with ⟨a, haL, b, hbL, ⟨⟨⟨hab, eab⟩, e6a⟩, e6b⟩, c, hcL, ⟨hca, hcb⟩, d, hdL, ⟨⟨⟨⟨⟨hda, hdb⟩, hdc⟩, ecd⟩, e5c⟩, e5d⟩⟩
    have h0_of_mem : ∀ x : Fin 7, x ∈ ([1, 2, 3, 4] : List (Fin 7)) → adj' 0 x = true := by
      intro x hx; rw [hadj'0 x]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> decide
    have h0a : adj' 0 a = true := h0_of_mem a haL
    have h0b : adj' 0 b = true := h0_of_mem b hbL
    have h0c : adj' 0 c = true := h0_of_mem c hcL
    have h0d : adj' 0 d = true := h0_of_mem d hdL
    have h06_nadj : dist (g (σ 0)) (g (σ 6)) < 1 := by
      have hle := hdiam (f (σ 0)) (hQX (hf_mem _)) (f (σ 6)) (hQX (hf_mem _))
      rw [← hg_dist] at hle
      refine lt_of_le_of_ne hle (fun hd1 => ?_)
      have h1 : adj' 0 6 = true := (hadj_iff _ _).mpr (by rw [← hg_dist]; exact hd1)
      rw [h06'] at h1; cases h1
    exact no_moser_sphere3 (v0 := g (σ 0)) (v1 := g (σ a)) (v2 := g (σ b)) (v3 := g (σ c))
      (v4 := g (σ d)) (v5 := g (σ 5)) (v6 := g (σ 6)) hrQ_lt
      (fun h => by have := σ.injective (hg_inj h); exact absurd this (by decide))
      (fun h => by have := σ.injective (hg_inj h); exact absurd this (by decide))
      (fun h => hca (σ.injective (hg_inj h)).symm)
      (fun h => hda (σ.injective (hg_inj h)).symm)
      (fun h => hcb (σ.injective (hg_inj h)).symm)
      (fun h => hdb (σ.injective (hg_inj h)).symm)
      (hg_norm _) (hg_norm _) (hg_norm _) (hg_norm _) (hg_norm _) (hg_norm _) (hg_norm _)
      (by rw [hg_dist]; exact (hadj_iff _ _).mp h0a)
      (by rw [hg_dist]; exact (hadj_iff _ _).mp h0b)
      (by rw [hg_dist]; exact (hadj_iff _ _).mp h0c)
      (by rw [hg_dist]; exact (hadj_iff _ _).mp h0d)
      (by rw [hg_dist]; exact (hadj_iff _ _).mp eab)
      (by rw [hg_dist, dist_comm]; exact (hadj_iff _ _).mp e6a)
      (by rw [hg_dist, dist_comm]; exact (hadj_iff _ _).mp e6b)
      (by rw [hg_dist]; exact (hadj_iff _ _).mp ecd)
      (by rw [hg_dist, dist_comm]; exact (hadj_iff _ _).mp e5c)
      (by rw [hg_dist, dist_comm]; exact (hadj_iff _ _).mp e5d)
      (by rw [hg_dist]; exact (hadj_iff _ _).mp hadj'56)
      h06_nadj
      (by rw [hg_dist]; exact hdiam _ (hQX (hf_mem _)) _ (hQX (hf_mem _)))
      (by rw [hg_dist]; exact hdiam _ (hQX (hf_mem _)) _ (hQX (hf_mem _)))
      (by rw [hg_dist]; exact hdiam _ (hQX (hf_mem _)) _ (hQX (hf_mem _)))
      (by rw [hg_dist]; exact hdiam _ (hQX (hf_mem _)) _ (hQX (hf_mem _)))
      (by rw [hg_dist]; exact hdiam _ (hQX (hf_mem _)) _ (hQX (hf_mem _)))
      (by rw [hg_dist]; exact hdiam _ (hQX (hf_mem _)) _ (hQX (hf_mem _)))
  · -- CASE 2: D4.card = 3 -> permute {3,4,5} to D4
    let T35 : Finset (Fin 7) := {3, 4, 5}
    obtain ⟨σ, hσ_img⟩ := exists_perm_image_eq T35 D4 (by rw [hD4_3]; decide)
    let adj' : Fin 7 → Fin 7 → Bool := fun i j => adj (σ i) (σ j)
    obtain ⟨hsym', hirr', hdeg', hK4', hK23', h3col'⟩ := hperm_props σ
    change ∀ i j, adj' i j = adj' j i at hsym'
    change ∀ i, adj' i i = false at hirr'
    change ∀ i, deg7 adj' i = deg7 adj (σ i) at hdeg'
    change hasK4Bool adj' = false at hK4'
    change hasK23Bool adj' = false at hK23'
    change is3ColBool adj' = false at h3col'
    have hmemD4 : ∀ i : Fin 7, σ i ∈ D4 ↔ i ∈ T35 := by
      intro i; rw [← hσ_img, Finset.mem_image]
      exact ⟨fun ⟨j, hj, hjeq⟩ => σ.injective hjeq ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
    have hd4_3 : deg7 adj' 3 = 4 := by rw [hdeg' 3]; exact (Finset.mem_filter.mp ((hmemD4 3).mpr (by decide))).2
    have hd4_4 : deg7 adj' 4 = 4 := by rw [hdeg' 4]; exact (Finset.mem_filter.mp ((hmemD4 4).mpr (by decide))).2
    have hd4_5 : deg7 adj' 5 = 4 := by rw [hdeg' 5]; exact (Finset.mem_filter.mp ((hmemD4 5).mpr (by decide))).2
    have hdeg3_other : ∀ i : Fin 7, i ∉ T35 → deg7 adj' i = 3 := by
      intro i hi; rw [hdeg' i]
      have hnotD4 : σ i ∉ D4 := fun h => hi ((hmemD4 i).mp h)
      have h3 := hdeg_ge3 (σ i); have h4 := hdeg_le4 (σ i)
      have hne4 : deg7 adj (σ i) ≠ 4 := fun h => hnotD4 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      omega
    have hd3_0 : deg7 adj' 0 = 3 := hdeg3_other 0 (by decide)
    have hd3_1 : deg7 adj' 1 = 3 := hdeg3_other 1 (by decide)
    have hd3_2 : deg7 adj' 2 = 3 := hdeg3_other 2 (by decide)
    have hd3_6 : deg7 adj' 6 = 3 := hdeg3_other 6 (by decide)
    have he34 : adj' 3 4 = true := hD4_cl (σ 3) ((hmemD4 3).mpr (by decide)) (σ 4) ((hmemD4 4).mpr (by decide)) (fun h => by have := σ.injective h; exact absurd this (by decide))
    have he35 : adj' 3 5 = true := hD4_cl (σ 3) ((hmemD4 3).mpr (by decide)) (σ 5) ((hmemD4 5).mpr (by decide)) (fun h => by have := σ.injective h; exact absurd this (by decide))
    have he45 : adj' 4 5 = true := hD4_cl (σ 4) ((hmemD4 4).mpr (by decide)) (σ 5) ((hmemD4 5).mpr (by decide)) (fun h => by have := σ.injective h; exact absurd this (by decide))
    let m3 : ℕ := (if adj' 3 0 then 1 else 0) + (if adj' 3 1 then 2 else 0) + (if adj' 3 2 then 4 else 0) + (if adj' 3 6 then 8 else 0)
    let m4 : ℕ := (if adj' 4 0 then 1 else 0) + (if adj' 4 1 then 2 else 0) + (if adj' 4 2 then 4 else 0) + (if adj' 4 6 then 8 else 0)
    let m5 : ℕ := (if adj' 5 0 then 1 else 0) + (if adj' 5 1 then 2 else 0) + (if adj' 5 2 then 4 else 0) + (if adj' 5 6 then 8 else 0)
    let mIn : ℕ := (if adj' 0 1 then 1 else 0) + (if adj' 0 2 then 2 else 0) + (if adj' 0 6 then 4 else 0) +
                   (if adj' 1 2 then 8 else 0) + (if adj' 1 6 then 16 else 0) + (if adj' 2 6 then 32 else 0)
    have hm3 : m3 ∈ pairs4 := by
      apply mem_pairs4_of_sum2
      have h := hd4_3; rw [deg7_eq_sum, hirr' 3, he34, he35] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h; omega
    have hm4 : m4 ∈ pairs4 := by
      apply mem_pairs4_of_sum2
      have h := hd4_4; rw [deg7_eq_sum, hsym' 4 3, he34, hirr' 4, he45] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h; omega
    have hm5 : m5 ∈ pairs4 := by
      apply mem_pairs4_of_sum2
      have h := hd4_5; rw [deg7_eq_sum, hsym' 5 3, he35, hsym' 5 4, he45, hirr' 5] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h; omega
    have hmIn : mIn ∈ triples6_3 := by
      apply mem_triples6_3_of_sum3
      have h0 := hd3_0; rw [deg7_eq_sum, hirr' 0, hsym' 0 3, hsym' 0 4, hsym' 0 5] at h0
      have h1 := hd3_1; rw [deg7_eq_sum, hirr' 1, hsym' 1 0, hsym' 1 3, hsym' 1 4, hsym' 1 5] at h1
      have h2 := hd3_2; rw [deg7_eq_sum, hirr' 2, hsym' 2 0, hsym' 2 1, hsym' 2 3, hsym' 2 4, hsym' 2 5] at h2
      have h6 := hd3_6; rw [deg7_eq_sum, hirr' 6, hsym' 6 0, hsym' 6 1, hsym' 6 2, hsym' 6 3, hsym' 6 4, hsym' 6 5] at h6
      have h3 := hd4_3; rw [deg7_eq_sum, hirr' 3, he34, he35] at h3
      have h4 := hd4_4; rw [deg7_eq_sum, hsym' 4 3, he34, hirr' 4, he45] at h4
      have h5 := hd4_5; rw [deg7_eq_sum, hsym' 5 3, he35, hsym' 5 4, he45, hirr' 5] at h5
      simp only [Bool.false_eq_true, ↓reduceIte] at h0 h1 h2 h6 h3 h4 h5
      omega
    have hadj'_eq : adj' = mkCase2 m3 m4 m5 mIn :=
      eq_mkCase2 adj' hsym' hirr' he34 he35 he45
    have hdisj_res : hasGraph1Bool adj' = true ∨ hasMK3Bool adj' = true := by
      have hchk := checkCase2_all m3 hm3
      have hchk2 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hchk m4 hm4) m5 hm5) mIn hmIn
      rw [← hadj'_eq] at hchk2
      simp only [hd3_0, hd3_1, hd3_2, hd3_6, hK4', hK23', h3col', beq_self_eq_true, Bool.and_self,
        Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hchk2
      exact hchk2
    rcases hdisj_res with hG1 | hMK3
    · simp only [hasGraph1Bool, List.any_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at hG1
      rcases hG1 with ⟨v3, -, v4, -, ⟨h34, e34⟩, v2, -, ⟨⟨⟨h23, h24⟩, e23⟩, e24⟩,
        v0, -, ⟨⟨⟨⟨h02, h03⟩, h04⟩, e03⟩, e04⟩,
        v1, -, ⟨⟨⟨⟨h13, h12⟩, h14⟩, e12⟩, e14⟩,
        v6, -, ⟨⟨⟨⟨h64, h60⟩, h63⟩, e06⟩, e36⟩⟩
      have h02_lt : dist (g (σ v0)) (g (σ v2)) < 1 := by
        have hle := hdiam (f (σ v0)) (hQX (hf_mem _)) (f (σ v2)) (hQX (hf_mem _))
        rw [← hg_dist] at hle
        refine lt_of_le_of_ne hle (fun hd1 => ?_)
        have e02 : adj (σ v0) (σ v2) = true := (hadj_iff _ _).mpr (by rw [← hg_dist]; exact hd1)
        exact hno_K4 (σ v0) (σ v2) (σ v3) (σ v4)
          (fun h => h02 (σ.injective h)) (fun h => h03 (σ.injective h)) (fun h => h04 (σ.injective h))
          (fun h => h23 (σ.injective h)) (fun h => h24 (σ.injective h)) (fun h => h34 (σ.injective h))
          ⟨e02, e03, e04, e23, e24, e34⟩
      exact no_graph1_sphere3 hrQ_lt
        (fun h => h02 (σ.injective (hg_inj h)))
        (fun h => h13 (σ.injective (hg_inj h)))
        (fun h => h64 (σ.injective (hg_inj h)).symm)
        (hg_norm _) (hg_norm _) (hg_norm _) (hg_norm _) (hg_norm _) (hg_norm _)
        (by rw [hg_dist]; exact (hadj_iff _ _).mp e34)
        (by rw [hg_dist]; exact (hadj_iff _ _).mp e23)
        (by rw [hg_dist]; exact (hadj_iff _ _).mp e24)
        (by rw [hg_dist]; exact (hadj_iff _ _).mp e03)
        (by rw [hg_dist]; exact (hadj_iff _ _).mp e04)
        (by rw [hg_dist]; exact (hadj_iff _ _).mp e12)
        (by rw [hg_dist]; exact (hadj_iff _ _).mp e14)
        (by rw [hg_dist]; exact (hadj_iff _ _).mp e06)
        (by rw [hg_dist]; exact (hadj_iff _ _).mp e36)
        h02_lt
        (by rw [hg_dist]; exact hdiam _ (hQX (hf_mem _)) _ (hQX (hf_mem _)))
    · -- M(K_3) found inside Q, joined to A = K_2 -> contradicts hnoKmMK3!
      have hlt_of_false : ∀ i j : Fin 7, adj' i j = false → dist (f (σ i)) (f (σ j)) < 1 := by
        intro i j hf
        refine lt_of_le_of_ne (hdiam _ (hQX (hf_mem _)) _ (hQX (hf_mem _))) (fun hd1 => ?_)
        have ht : adj' i j = true := (hadj_iff _ _).mpr hd1
        rw [hf] at ht; cases ht
      simp only [hasMK3Bool, List.any_eq_true] at hMK3
      rcases hMK3 with ⟨p, hpL, hp_ok⟩
      have hkill_mk3 : ∀ (x0 x1 x2 : Fin 7),
          (adj' p x0 && adj' p x1 && adj' p x2 &&
          !adj' p 3 && !adj' p 4 && !adj' p 5 &&
          !adj' x0 x1 && !adj' x0 x2 && !adj' x1 x2 &&
          ([3, 4, 5] : List (Fin 7)).any (fun t3 =>
          ([3, 4, 5] : List (Fin 7)).any (fun t4 => t4 != t3 &&
          ([3, 4, 5] : List (Fin 7)).any (fun t5 => t5 != t3 && t5 != t4 &&
            adj' x0 t3 && adj' x0 t4 && !adj' x0 t5 &&
            adj' x1 t3 && adj' x1 t5 && !adj' x1 t4 &&
            adj' x2 t4 && adj' x2 t5 && !adj' x2 t3)))) = true → False := by
        intro x0 x1 x2 hcond
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, bne_iff_ne, ne_eq] at hcond
        rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨ep0, ep1⟩, ep2⟩, np3⟩, np4⟩, np5⟩, _⟩, _⟩, _⟩,
          t3, ht3L, t4, ht4L, ht43, t5, ht5L, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ht53, ht54⟩, e0t3⟩, e0t4⟩, n0t5⟩, e1t3⟩, e1t5⟩, n1t4⟩, e2t4⟩, e2t5⟩, n2t3⟩⟩
        have ht_adj : ∀ a b : Fin 7, a ∈ ([3, 4, 5] : List (Fin 7)) → b ∈ ([3, 4, 5] : List (Fin 7)) → a ≠ b → adj' a b = true := by
          intro a b ha hb hab
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          · exact absurd rfl hab
          · exact he34
          · exact he35
          · rw [hsym']; exact he34
          · exact absurd rfl hab
          · exact he45
          · rw [hsym']; exact he35
          · rw [hsym']; exact he45
          · exact absurd rfl hab
        have hp_nadj : ∀ t : Fin 7, t ∈ ([3, 4, 5] : List (Fin 7)) → adj' t p = false := by
          intro t ht; rw [hsym']
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl <;> assumption
        let v : Fin 7 → Space 5 := ![f (σ x0), f (σ x1), f (σ x2), f (σ t3), f (σ t4), f (σ t5), f (σ p)]
        exact hnoKmMK3 ⟨A, v, hAX, by omega, hAcl,
          fun i => by fin_cases i <;> exact hQX (hf_mem _),
          (hadj_iff _ _).mp e0t3, (hadj_iff _ _).mp e0t4, (hadj_iff _ _).mp (by rw [hadj_sym]; exact ep0),
          (hadj_iff _ _).mp e1t3, (hadj_iff _ _).mp e1t5, (hadj_iff _ _).mp (by rw [hadj_sym]; exact ep1),
          (hadj_iff _ _).mp e2t4, (hadj_iff _ _).mp e2t5, (hadj_iff _ _).mp (by rw [hadj_sym]; exact ep2),
          (hadj_iff _ _).mp (ht_adj t3 t4 ht3L ht4L (fun h => ht43 h.symm)),
          (hadj_iff _ _).mp (ht_adj t3 t5 ht3L ht5L (fun h => ht53 h.symm)),
          (hadj_iff _ _).mp (ht_adj t4 t5 ht4L ht5L (fun h => ht54 h.symm)),
          hlt_of_false x0 t5 n0t5, hlt_of_false x1 t4 n1t4, hlt_of_false x2 t3 n2t3,
          hlt_of_false t3 p (hp_nadj t3 ht3L), hlt_of_false t4 p (hp_nadj t4 ht4L), hlt_of_false t5 p (hp_nadj t5 ht5L),
          fun x hx i => by fin_cases i <;> exact hAQ x hx _ (hf_mem _)⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpL
      rcases hpL with rfl | rfl | rfl | rfl <;> exact hkill_mk3 _ _ _ hp_ok


def H1 : Prop :=
  ∀ (r2 : ℝ) (X : Finset (Space 3)),
    (1 : ℝ) / 4 ≤ r2 → r2 < (1 : ℝ) / 2 →
    (∀ x ∈ X, ‖x‖ ^ 2 = r2) →
    (∀ x ∈ X, ∀ y ∈ X, dist x y ≤ 1) →
    ∃ c : Space 3 → Fin 4, ∀ x ∈ X, ∀ y ∈ X, dist x y = 1 → c x ≠ c y

def H2 : Prop :=
  ∀ (k : ℕ) (F : Finset (Space 9)),
    2 ≤ k →
    F.card ≤ 2 * k - 2 →
    (¬ ∃ c : Space 9 → Fin (k - 1), ∀ x ∈ F, ∀ y ∈ F, dist x y = 1 → c x ≠ c y) →
    (∀ F' ⊂ F, ∃ c : Space 9 → Fin (k - 1), ∀ x ∈ F', ∀ y ∈ F', dist x y = 1 → c x ≠ c y) →
    ∃ A B : Finset (Space 9),
      A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = F ∧
      ∀ a ∈ A, ∀ b ∈ B, dist a b = 1

def H3 : Prop :=
  ∀ (d : ℕ) (r2 : ℝ) (X : Finset (Space d)),
    6 ≤ d → d ≤ 8 →
    (1 : ℝ) / 3 ≤ r2 → r2 < (1 : ℝ) / 2 →
    X.card = 2 * d + 3 →
    (∀ x ∈ X, ‖x‖ ^ 2 = r2) →
    (∀ x ∈ X, ∀ y ∈ X, dist x y ≤ 1) →
    (∀ x ∈ X, d + 1 ≤ (X.filter (fun y => dist x y = 1)).card ∧
      (X.filter (fun y => dist x y = 1)).card ≤ 2 * d) →
    (∀ x ∈ X, ∀ y ∈ X, x ≠ y → ¬ (∀ z ∈ X, dist x z = 1 → dist y z = 1)) →
    (∀ K ⊆ X, (∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist x y = 1) → K.card ≤ d) →
    (∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X,
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ dist a b < 1 ∧ dist a c < 1 ∧ dist b c < 1) →
    (¬ ∃ A B : Finset (Space d),
      A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = X ∧
      ∀ a ∈ A, ∀ b ∈ B, dist a b = 1) →
    (∀ X' ⊂ X, ∃ c : Space d → Fin (d + 1), ∀ x ∈ X', ∀ y ∈ X', dist x y = 1 → c x ≠ c y) →
    (¬ ∃ (K : Finset (Space d)) (b : Fin 5 → Space d),
      K ⊆ X ∧ K.card = d - 2 ∧
      (∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist x y = 1) ∧
      Function.Injective b ∧
      (∀ i : Fin 5, b i ∈ X) ∧
      (∀ i : Fin 5, dist (b i) (b (i + 1)) = 1) ∧
      (∀ i : Fin 5, dist (b i) (b (i + 2)) < 1) ∧
      (∀ x ∈ K, ∀ i : Fin 5, dist x (b i) = 1)) →
    ∃ c : Space d → Fin (d + 1), ∀ x ∈ X, ∀ y ∈ X, dist x y = 1 → c x ≠ c y

theorem main : H1 → H2 → H3 → OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3 d r2 X hd5 hd8 hr2_third hr2_lt hcard hnorm hdiam hdeg hndom hclique hind3 hnojoin hcrit hnoKmC5 hnoC5C5_5
  have hnoKmMK3 := no_Km_MK3_of_nojoin hd5 hr2_lt hnorm hdiam hnojoin
  by_cases hd6 : 6 ≤ d
  · exact h3 d r2 X hd6 hd8 hr2_third hr2_lt hcard hnorm hdiam hdeg hndom hclique hind3 hnojoin hcrit hnoKmC5
  -- Remaining case: d = 5, |X| = 13 on S^4(r) with 1/3 <= r^2 < 1/2
  have hd_eq5 : d = 5 := by omega
  subst hd_eq5
  have hnoC5C5 := hnoC5C5_5 rfl
  -- Gallai in any dimension dim <= 9
  have hgallai : ∀ (dim : ℕ) (hdim : dim ≤ 9) (k : ℕ) (F : Finset (Space dim)),
      2 ≤ k → F.card ≤ 2 * k - 2 → IsCrit F k →
      ∃ A B : Finset (Space dim),
        A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = F ∧
        ∀ a ∈ A, ∀ b ∈ B, dist a b = 1 := by
    intro dim hdim k F hk hFcard hFcrit
    have hinj : Function.Injective (embed9 (d := dim)) := fun x y hxy =>
      dist_eq_zero.mp (by rw [← embed9_dist hdim x y, hxy, dist_self])
    let F9 : Finset (Space 9) := F.image embed9
    have hF9_card : F9.card ≤ 2 * k - 2 := by rw [Finset.card_image_of_injective F hinj]; exact hFcard
    have hF9_not : ¬ ∃ c : Space 9 → Fin (k - 1), ∀ x ∈ F9, ∀ y ∈ F9, dist x y = 1 → c x ≠ c y :=
      fun hcol => hFcrit.2.1 (subColorable_of_isom_image embed9 (fun x _ y _ => embed9_dist hdim x y)
        ((subColorable_iff_ext (by omega)).mpr hcol))
    have hF9_crit : ∀ S ⊂ F9,
        ∃ c : Space 9 → Fin (k - 1), ∀ x ∈ S, ∀ y ∈ S, dist x y = 1 → c x ≠ c y := by
      intro S hss
      let F1 : Finset (Space dim) := F.filter (fun x => embed9 x ∈ S)
      have hF1_sub : F1 ⊆ F := Finset.filter_subset _ _
      have hF1_img : F1.image embed9 = S := by
        ext z; simp only [Finset.mem_image, F1, Finset.mem_filter]
        constructor
        · rintro ⟨a, ⟨_, haz⟩, rfl⟩; exact haz
        · intro hz; rcases Finset.mem_image.mp (hss.subset hz) with ⟨a, ha, rfl⟩; exact ⟨a, ⟨ha, hz⟩, rfl⟩
      have hF1_ss : F1 ⊂ F := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨hF1_sub, fun heq => hss.ne (by rw [← hF1_img, heq])⟩
      have hcolS := subColorable_image_of_isom embed9 (fun x _ y _ => embed9_dist hdim x y) (hFcrit.2.2 F1 hF1_ss)
      rw [hF1_img] at hcolS
      exact (subColorable_iff_ext (by omega)).mp hcolS
    obtain ⟨A9, B9, hA9_ne, hB9_ne, hdisj9, hU9, hjoin9⟩ := h2 k F9 hk hF9_card hF9_not hF9_crit
    let A : Finset (Space dim) := F.filter (fun x => embed9 x ∈ A9)
    let B : Finset (Space dim) := F.filter (fun x => embed9 x ∈ B9)
    refine ⟨A, B, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨z, hz⟩ := hA9_ne
      rcases Finset.mem_image.mp (hU9 ▸ Finset.mem_union_left B9 hz) with ⟨a, ha, rfl⟩
      exact ⟨a, Finset.mem_filter.mpr ⟨ha, hz⟩⟩
    · obtain ⟨z, hz⟩ := hB9_ne
      rcases Finset.mem_image.mp (hU9 ▸ Finset.mem_union_right A9 hz) with ⟨b, hb, rfl⟩
      exact ⟨b, Finset.mem_filter.mpr ⟨hb, hz⟩⟩
    · rw [Finset.disjoint_left]
      intro x hxA hxB
      exact Finset.disjoint_left.mp hdisj9 (Finset.mem_filter.mp hxA).2 (Finset.mem_filter.mp hxB).2
    · ext x; simp only [Finset.mem_union, A, B, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        have hmem : embed9 x ∈ A9 ∪ B9 := hU9.symm ▸ (Finset.mem_image_of_mem embed9 hx : embed9 x ∈ F9)
        rcases Finset.mem_union.mp hmem with hA | hB
        · exact Or.inl ⟨hx, hA⟩
        · exact Or.inr ⟨hx, hB⟩
    · intro a ha b hb
      rw [← embed9_dist hdim a b]
      exact hjoin9 (embed9 a) (Finset.mem_filter.mp ha).2 (embed9 b) (Finset.mem_filter.mp hb).2
  -- Spherical Borsuk in dimensions 0..3
  have hcol_dim_le3 : ∀ (dim : ℕ), dim ≤ 3 → ∀ (rf2 : ℝ) (Y : Finset (Space dim)),
      rf2 < (1 : ℝ) / 2 → (∀ y ∈ Y, ‖y‖ ^ 2 = rf2) → (∀ y1 ∈ Y, ∀ y2 ∈ Y, dist y1 y2 ≤ 1) →
      SubColorable Y (dim + 1) := by
    intro dim hdim rf2 Y hrf hYn hYd
    by_cases hq : rf2 < (1 : ℝ) / 4
    · exact subColorable_le (by omega) (subColorable_of_r2_lt_quarter hq hYn)
    · have hqge : (1 : ℝ) / 4 ≤ rf2 := by linarith
      match dim with
      | 0 =>
        have hle1 : Y.card ≤ 1 := by
          have := Finset.card_le_univ Y
          have hc1 : Fintype.card (Space 0) = 1 := Fintype.card_unique; omega
        exact subColorable_of_card_le hle1
      | 1 => exact subColorable_of_card_le (sphere1_card_le_two hYn)
      | 2 => exact subColorable_of_deg_le 2 Y (sphere2_deg_le_two (by linarith) hYn)
      | 3 => exact (subColorable_iff_ext (by omega)).mpr (h1 rf2 Y hqge hrf hYn hYd)
  -- Sub-Gallai Spherical Borsuk B(4, 10): any <= 10 points on S^3(r) (r^2 < 1/2) is 5-colorable
  have hcol_dim4_le10 : ∀ (rf2 : ℝ) (Y : Finset (Space 4)),
      rf2 < (1 : ℝ) / 2 → Y.card ≤ 10 →
      (∀ y ∈ Y, ‖y‖ ^ 2 = rf2) → (∀ y1 ∈ Y, ∀ y2 ∈ Y, dist y1 y2 ≤ 1) →
      SubColorable Y 5 := by
    intro rf2 Y hrf hYcard hYn hYd
    by_contra hnot
    obtain ⟨Y0, hY0sub, hY0not, hY0crit⟩ := exists_minimal_noncolorable Y 5 hnot
    have hY0card : Y0.card ≤ 10 := (Finset.card_le_card hY0sub).trans hYcard
    have hcritY0 : IsCrit Y0 6 := ⟨by omega, hY0not, hY0crit⟩
    obtain ⟨A, B, hAne, hBne, hdisj, hU, hAB⟩ := hgallai 4 (by omega) 6 Y0 (by omega) (by omega) hcritY0
    obtain ⟨kA, kB, hksum, hcritA, hcritB⟩ := crit_join_split hcritY0 hAne hBne hdisj hU hAB
    have hAY : A ⊆ Y := (hU ▸ Finset.subset_union_left).trans hY0sub
    have hBY : B ⊆ Y := (hU ▸ Finset.subset_union_right).trans hY0sub
    obtain ⟨dA, dB, rA2, rB2, φA, φB, _, hrAle, _, hrBle, hdim4, hφAn, hφAd, hφBn, hφBd⟩ :=
      spherical_orthogonal_join_geometry A B hrf hAne hBne
        (fun x hx => hYn x (hAY hx)) (fun y hy => hYn y (hBY hy)) hAB
    have hkA : kA ≤ dA + 1 := by
      by_contra hgt
      have hcol := hcol_dim_le3 dA (by omega) rA2 (A.image φA) (by linarith)
        (fun z hz => by rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩; exact hφAn x hx)
        (fun z1 hz1 z2 hz2 => by
          rcases Finset.mem_image.mp hz1 with ⟨x1, hx1, rfl⟩
          rcases Finset.mem_image.mp hz2 with ⟨x2, hx2, rfl⟩
          rw [hφAd x1 hx1 x2 hx2]; exact hYd x1 (hAY hx1) x2 (hAY hx2))
      exact hcritA.2.1 (subColorable_le (by omega) (subColorable_of_isom_image φA hφAd hcol))
    have hkB : kB ≤ dB + 1 := by
      by_contra hgt
      have hcol := hcol_dim_le3 dB (by omega) rB2 (B.image φB) (by linarith)
        (fun z hz => by rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩; exact hφBn x hx)
        (fun z1 hz1 z2 hz2 => by
          rcases Finset.mem_image.mp hz1 with ⟨x1, hx1, rfl⟩
          rcases Finset.mem_image.mp hz2 with ⟨x2, hx2, rfl⟩
          rw [hφBd x1 hx1 x2 hx2]; exact hYd x1 (hBY hx1) x2 (hBY hx2))
      exact hcritB.2.1 (subColorable_le (by omega) (subColorable_of_isom_image φB hφBd hcol))
    omega
  -- Helper: any 2-critical set of size 2 is a unit K_2
  have hcrit2_cl : ∀ (T : Finset (Space 5)), IsCrit T 2 → T.card = 2 →
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → dist x y = 1 := by
    intro T hT hTc
    obtain ⟨t1, t2, ht12, hTeq⟩ := Finset.card_eq_two.mp hTc
    have hd12 : dist t1 t2 = 1 := by
      by_contra hne1; apply hT.2.1
      refine ⟨fun _ => ⟨0, by omega⟩, ?_⟩
      intro x y hd
      have hx : x.1 = t1 ∨ x.1 = t2 := by simpa [hTeq] using x.2
      have hy : y.1 = t1 ∨ y.1 = t2 := by simpa [hTeq] using y.2
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · rw [hx, hy] at hd; simp at hd
      · rw [hx, hy] at hd; exact False.elim (hne1 hd)
      · rw [hx, hy, dist_comm] at hd; exact False.elim (hne1 hd)
      · rw [hx, hy] at hd; simp at hd
    intro x hx y hy hxy
    have hx' : x = t1 ∨ x = t2 := by simpa [hTeq] using hx
    have hy' : y = t1 ∨ y = t2 := by simpa [hTeq] using hy
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
    · exact False.elim (hxy rfl)
    · exact hd12
    · rw [dist_comm]; exact hd12
    · exact False.elim (hxy rfl)
  -- Helper: kill K_3 * B where B is 3-critical on S^1(r_B) with |B| <= 6 (forces K_6 or K_3 * C_5)
  have hkill_K3_C : ∀ (K B : Finset (Space 5)),
      K ⊆ X → B ⊆ X → Disjoint K B → K.card = 3 → B.card ≤ 6 →
      (∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist x y = 1) →
      (∀ x ∈ K, ∀ y ∈ B, dist x y = 1) →
      IsCrit B 3 →
      (∃ (rB2 : ℝ) (φB : Space 5 → Space 2), 0 ≤ rB2 ∧ rB2 < (1 : ℝ) / 2 ∧
        (∀ b ∈ B, ‖φB b‖ ^ 2 = rB2) ∧ (∀ b1 ∈ B, ∀ b2 ∈ B, dist (φB b1) (φB b2) = dist b1 b2)) →
      False := by
    intro K B hKX hBX hdisj hK3 hBle6 hKcl hKB hcritB hBemb
    rcases hBemb with ⟨rB2, φB, _, hrB_lt, hφBn, hφBd⟩
    have hφB_inj : Set.InjOn φB (B : Set (Space 5)) := fun x hx y hy hxy =>
      dist_eq_zero.mp (by rw [← hφBd x hx y hy, hxy, dist_self])
    have hrB_pos : 0 < rB2 := by
      by_contra hle0
      have hcol1 := subColorable_of_r2_lt_quarter (r2 := rB2) (X := B.image φB) (by linarith [not_lt.mp hle0])
        (fun z hz => by rcases Finset.mem_image.mp hz with ⟨b, hb, rfl⟩; exact hφBn b hb)
      exact hcritB.2.1 (subColorable_le (by omega) (subColorable_of_isom_image φB hφBd hcol1))
    have hB_deg2 : ∀ x ∈ B, (B.filter (fun y => dist x y = 1)).card = 2 := by
      intro x hx
      apply le_antisymm
      · have hsub : (B.filter (fun y => dist x y = 1)).image φB ⊆
            (B.image φB).filter (fun z => dist (φB x) z = 1) := by
          intro z hz; rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
          have hy1 := Finset.mem_filter.mp hy
          exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem φB hy1.1, by rw [hφBd x hx y hy1.1]; exact hy1.2⟩
        have h1 := sphere2_deg_le_two hrB_pos (X := B.image φB)
          (fun z hz => by rcases Finset.mem_image.mp hz with ⟨b, hb, rfl⟩; exact hφBn b hb)
          (φB x) (Finset.mem_image_of_mem φB hx)
        have h2 : (B.filter (fun y => dist x y = 1)).card = ((B.filter (fun y => dist x y = 1)).image φB).card :=
          (Finset.card_image_of_injOn (hφB_inj.mono (Finset.filter_subset _ _))).symm
        rw [h2]; exact (Finset.card_le_card hsub).trans h1
      · exact crit_deg_ge (by omega) hcritB x hx
    have hBge3 : 3 ≤ B.card := crit_card_ge hcritB
    by_cases hB3 : B.card = 3
    · have hB_cl : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → dist x y = 1 := by
        intro x hx y hy hxy
        have hsub : B.filter (fun z => dist x z = 1) ⊆ B.erase x := by
          intro z hz; have hz1 := Finset.mem_filter.mp hz
          exact Finset.mem_erase.mpr ⟨fun h => by rw [h] at hz1; simp at hz1, hz1.1⟩
        have hEq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem hx, hB_deg2 x hx, hB3])
        have hyf : y ∈ B.filter (fun z => dist x z = 1) := by rw [hEq]; exact Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
        exact (Finset.mem_filter.mp hyf).2
      have hKB_cl : ∀ x ∈ K ∪ B, ∀ y ∈ K ∪ B, x ≠ y → dist x y = 1 := by
        intro x hx y hy hxy
        rcases Finset.mem_union.mp hx with hxK | hxB <;> rcases Finset.mem_union.mp hy with hyK | hyB
        · exact hKcl x hxK y hyK hxy
        · exact hKB x hxK y hyB
        · rw [dist_comm]; exact hKB y hyK x hxB
        · exact hB_cl x hxB y hyB hxy
      have h6 := hclique (K ∪ B) (Finset.union_subset hKX hBX) hKB_cl
      rw [Finset.card_union_of_disjoint hdisj, hK3, hB3] at h6; omega
    by_cases hB5 : B.card = 5
    · obtain ⟨b, hbinj, hbimg, hbedge, hbnedge⟩ :=
        exists_c5_of_crit3_card5 hB5 (fun x hx y hy => hdiam x (hBX hx) y (hBX hy)) hB_deg2 hcritB
      exact hnoKmC5 ⟨K, b, hKX, by omega, hKcl, hbinj,
        fun i => hBX (hbimg ▸ Finset.mem_image_of_mem b (Finset.mem_univ i)),
        hbedge, hbnedge,
        fun x hx i => hKB x hx (b i) (hbimg ▸ Finset.mem_image_of_mem b (Finset.mem_univ i))⟩
    by_cases hB4 : B.card = 4
    · exact crit3_deg2_card_ne_four hB4 hB_deg2 hcritB
    · exact crit3_deg2_card_ne_six (by omega) hB_deg2 hcritB
  have hkill_K2_Q7 := kill_K2_Q7 hdiam hnoKmMK3
  -- Now prove d = 5 by contradiction!
  by_contra hnotcol
  have hXnot : ¬ SubColorable X 6 := fun h => hnotcol ((subColorable_iff_ext (by omega)).mp h)
  rcases hind3 with ⟨a, haX, b, hbX, c, hcX, hab, hac, hbc, hdab, hdac, hdbc⟩
  let I : Finset (Space 5) := {a, b, c}
  have hIX : I ⊆ X := by
    intro z hz; simp only [I, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hIcard : I.card = 3 := by
    simp only [I]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hbc]
    · simp [hab, hac]
  have hI_ind : SubColorable I 1 := by
    refine ⟨fun _ => ⟨0, by omega⟩, ?_⟩
    intro u v hd; exfalso
    have hu : u.1 = a ∨ u.1 = b ∨ u.1 = c := by have h := u.2; simp only [I, Finset.mem_insert, Finset.mem_singleton] at h; exact h
    have hv : v.1 = a ∨ v.1 = b ∨ v.1 = c := by have h := v.2; simp only [I, Finset.mem_insert, Finset.mem_singleton] at h; exact h
    rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv
    · rw [hu, hv] at hd; simp at hd
    · rw [hu, hv] at hd; linarith
    · rw [hu, hv] at hd; linarith
    · rw [hu, hv, dist_comm] at hd; linarith
    · rw [hu, hv] at hd; simp at hd
    · rw [hu, hv] at hd; linarith
    · rw [hu, hv, dist_comm] at hd; linarith
    · rw [hu, hv, dist_comm] at hd; linarith
    · rw [hu, hv] at hd; simp at hd
  let H : Finset (Space 5) := X \ I
  have hHcard : H.card = 10 := by dsimp only [H]; have := Finset.card_sdiff_add_card_eq_card hIX; omega
  have hHnot : ¬ SubColorable H 5 := by
    intro hHcol; exact hXnot (subColorable_join (Finset.sdiff_union_of_subset hIX) hHcol hI_ind)
  obtain ⟨H0, hH0sub, hH0not, hH0crit⟩ := exists_minimal_noncolorable H 5 hHnot
  have hH0X : H0 ⊆ X := hH0sub.trans Finset.sdiff_subset
  have hH0card : H0.card ≤ 10 := (Finset.card_le_card hH0sub).trans (by omega)
  have hcritH0 : IsCrit H0 6 := ⟨by omega, hH0not, hH0crit⟩
  -- Universal u-neighborhood killer: if H0.card = 10 and u ∈ H0 is adjacent to all of H0.erase u -> contradiction via B(4, 10)!
  have hkill_u_full : ∀ u ∈ H0, H0.card = 10 → (∀ z ∈ H0.erase u, dist u z = 1) → False := by
    intro u huH0 hH010 huadj
    have hH0_eq : H0 = H := Finset.eq_of_subset_of_card_le hH0sub (by omega)
    have huX : u ∈ X := hH0X huH0
    let Nu : Finset (Space 5) := X.filter (fun y => dist u y = 1)
    have hRest_sub : X \ Nu ⊆ insert u I := by
      intro z hz
      have hzX := (Finset.mem_sdiff.mp hz).1
      have hznot := (Finset.mem_sdiff.mp hz).2
      by_cases hzu : z = u
      · rw [hzu]; exact Finset.mem_insert_self u I
      · by_cases hzI : z ∈ I
        · exact Finset.mem_insert_of_mem hzI
        · exfalso
          have hzH0 : z ∈ H0 := hH0_eq ▸ Finset.mem_sdiff.mpr ⟨hzX, hzI⟩
          exact hznot (Finset.mem_filter.mpr ⟨hzX, huadj z (Finset.mem_erase.mpr ⟨hzu, hzH0⟩)⟩)
    have hRest_ind : SubColorable (X \ Nu) 1 := by
      refine ⟨fun _ => ⟨0, by omega⟩, ?_⟩
      intro x y hd; exfalso
      have hx' := Finset.mem_insert.mp (hRest_sub x.2)
      have hy' := Finset.mem_insert.mp (hRest_sub y.2)
      rcases hx' with hxu | hxI <;> rcases hy' with hyu | hyI
      · rw [hxu, hyu] at hd; simp at hd
      · rw [hxu] at hd; exact (Finset.mem_sdiff.mp y.2).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp y.2).1, hd⟩)
      · rw [hyu, dist_comm] at hd; exact (Finset.mem_sdiff.mp x.2).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp x.2).1, hd⟩)
      · rcases hI_ind with ⟨cI, hcI⟩
        have hne := hcI ⟨x.1, hxI⟩ ⟨y.1, hyI⟩ hd
        have := (cI ⟨x.1, hxI⟩).2; have := (cI ⟨y.1, hyI⟩).2
        exact hne (Fin.ext (by omega))
    obtain ⟨rN2, φN, hrN_lt, hφNn, hφNd⟩ :=
      neighborhood_sphere_embed (by omega) (by linarith) hr2_lt huX hnorm
    have hNu_le10 : (Nu.image φN).card ≤ 10 := (Finset.card_image_le).trans (hdeg u huX).2
    have hNu_col' : SubColorable (Nu.image φN) 5 :=
      hcol_dim4_le10 rN2 (Nu.image φN) hrN_lt hNu_le10
        (fun z hz => by rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩; exact hφNn y hy)
        (fun z1 hz1 z2 hz2 => by
          rcases Finset.mem_image.mp hz1 with ⟨y1, hy1, rfl⟩
          rcases Finset.mem_image.mp hz2 with ⟨y2, hy2, rfl⟩
          rw [hφNd y1 hy1 y2 hy2]
          exact hdiam y1 (Finset.mem_filter.mp hy1).1 y2 (Finset.mem_filter.mp hy2).1)
    have hNu_col : SubColorable Nu 5 := subColorable_of_isom_image φN hφNd hNu_col'
    exact hXnot (subColorable_join (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)) hNu_col hRest_ind)
  -- Helper: kill case (dA, dB) = (1, 3) with A = K_2, B 4-critical in Space 3, A ∪ B = H0 (or subset with |A|=2, |B|<=7)
  have hkill_13 : ∀ (A B : Finset (Space 5)),
      A ⊆ X → B ⊆ X → Disjoint A B → A.card = 2 → B.card ≤ 8 →
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → dist x y = 1) →
      (∀ a ∈ A, ∀ b ∈ B, dist a b = 1) →
      (B.card = 8 → A ∪ B = H0) →
      IsCrit B 4 →
      (∃ (rB2 : ℝ) (φB : Space 5 → Space 3), 0 ≤ rB2 ∧ rB2 < (1 : ℝ) / 2 ∧
        (∀ b ∈ B, ‖φB b‖ ^ 2 = rB2) ∧ (∀ b1 ∈ B, ∀ b2 ∈ B, dist (φB b1) (φB b2) = dist b1 b2)) →
      False := by
    intro A B hAX hBX hdisj hA2 hBle8 hAcl hAB hfull hcritB hBemb
    by_cases hB8 : B.card = 8
    · have hU := hfull hB8
      obtain ⟨a1, a2, ha12, hAeq⟩ := Finset.card_eq_two.mp hA2
      have ha1A : a1 ∈ A := by rw [hAeq]; simp
      have ha1H0 : a1 ∈ H0 := hU ▸ Finset.mem_union_left B ha1A
      refine hkill_u_full a1 ha1H0 (by rw [← hU, Finset.card_union_of_disjoint hdisj, hA2, hB8]) ?_
      intro z hz
      have hz1 := (Finset.mem_erase.mp hz).1
      have hzU : z ∈ A ∪ B := hU ▸ (Finset.mem_erase.mp hz).2
      rcases Finset.mem_union.mp hzU with hzA | hzB
      · exact hAcl a1 ha1A z hzA hz1.symm
      · exact hAB a1 ha1A z hzB
    by_cases hB7 : B.card = 7
    · exact hkill_K2_Q7 A B hAX hBX hdisj hA2 hB7 hAcl hAB hcritB hBemb
    · -- B.card <= 6 = 2*4 - 2 -> Gallai splits B = B1 * B2 in Space 3!
      have hBle6 : B.card ≤ 6 := by omega
      obtain ⟨B1, B2, hB1ne, hB2ne, hdisjB, hUB, hB12⟩ := hgallai 5 (by omega) 4 B (by omega) (by omega) hcritB
      obtain ⟨k1, k2, hk12, hcritB1, hcritB2⟩ := crit_join_split hcritB hB1ne hB2ne hdisjB hUB hB12
      rcases hBemb with ⟨rB2, φB, _, hrB_lt, hφBn, hφBd⟩
      have hφB_inj : Set.InjOn φB (B : Set (Space 5)) := fun x hx y hy hxy =>
        dist_eq_zero.mp (by rw [← hφBd x hx y hy, hxy, dist_self])
      have hB1sub : B1 ⊆ B := hUB ▸ Finset.subset_union_left
      have hB2sub : B2 ⊆ B := hUB ▸ Finset.subset_union_right
      obtain ⟨d1, d2, r12, r22, ψ1, ψ2, hr10, hr1le, hr20, hr2le, hdim3, hψ1n, hψ1d, hψ2n, hψ2d⟩ :=
        spherical_orthogonal_join_geometry (B1.image φB) (B2.image φB) hrB_lt
          (hB1ne.image φB) (hB2ne.image φB)
          (fun z hz => by rcases Finset.mem_image.mp hz with ⟨q, hq, rfl⟩; exact hφBn q (hB1sub hq))
          (fun z hz => by rcases Finset.mem_image.mp hz with ⟨q, hq, rfl⟩; exact hφBn q (hB2sub hq))
          (fun z1 hz1 z2 hz2 => by
            rcases Finset.mem_image.mp hz1 with ⟨q1, hq1, rfl⟩
            rcases Finset.mem_image.mp hz2 with ⟨q2, hq2, rfl⟩
            rw [hφBd q1 (hB1sub hq1) q2 (hB2sub hq2)]; exact hB12 q1 hq1 q2 hq2)
      have hk1_le : k1 ≤ d1 + 1 := by
        by_contra hgt
        have hcol := hcol_dim_le3 d1 (by omega) r12 ((B1.image φB).image ψ1) (by linarith)
          (fun z hz => by rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩; exact hψ1n w hw)
          (fun z1 hz1 z2 hz2 => by
            rcases Finset.mem_image.mp hz1 with ⟨w1, hw1, rfl⟩; rcases Finset.mem_image.mp hz2 with ⟨w2, hw2, rfl⟩
            rw [hψ1d w1 hw1 w2 hw2]
            rcases Finset.mem_image.mp hw1 with ⟨q1, hq1, rfl⟩; rcases Finset.mem_image.mp hw2 with ⟨q2, hq2, rfl⟩
            rw [hφBd q1 (hB1sub hq1) q2 (hB1sub hq2)]; exact hdiam q1 (hBX (hB1sub hq1)) q2 (hBX (hB1sub hq2)))
        exact hcritB1.2.1 (subColorable_le (by omega) (subColorable_of_isom_image φB
          (fun x hx y hy => hφBd x (hB1sub hx) y (hB1sub hy)) (subColorable_of_isom_image ψ1 hψ1d hcol)))
      have hk2_le : k2 ≤ d2 + 1 := by
        by_contra hgt
        have hcol := hcol_dim_le3 d2 (by omega) r22 ((B2.image φB).image ψ2) (by linarith)
          (fun z hz => by rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩; exact hψ2n w hw)
          (fun z1 hz1 z2 hz2 => by
            rcases Finset.mem_image.mp hz1 with ⟨w1, hw1, rfl⟩; rcases Finset.mem_image.mp hz2 with ⟨w2, hw2, rfl⟩
            rw [hψ2d w1 hw1 w2 hw2]
            rcases Finset.mem_image.mp hw1 with ⟨q1, hq1, rfl⟩; rcases Finset.mem_image.mp hw2 with ⟨q2, hq2, rfl⟩
            rw [hφBd q1 (hB2sub hq1) q2 (hB2sub hq2)]; exact hdiam q1 (hBX (hB2sub hq1)) q2 (hBX (hB2sub hq2)))
        exact hcritB2.2.1 (subColorable_le (by omega) (subColorable_of_isom_image φB
          (fun x hx y hy => hφBd x (hB2sub hx) y (hB2sub hy)) (subColorable_of_isom_image ψ2 hψ2d hcol)))
      -- (d1, d2) ∈ {(0, 2), (2, 0), (1, 1)}
      have hmerge02 : ∀ (R S : Finset (Space 5)) (rS2 : ℝ) (ψS : Space 5 → Space 2),
          R ⊆ B → S ⊆ B → Disjoint R S → R ∪ S = B →
          (∀ x ∈ R, ∀ y ∈ S, dist x y = 1) →
          IsCrit R 1 → IsCrit S 3 → R.card = 1 →
          0 ≤ rS2 → rS2 < (1 : ℝ) / 2 →
          (∀ s ∈ S, ‖ψS s‖ ^ 2 = rS2) →
          (∀ s1 ∈ S, ∀ s2 ∈ S, dist (ψS s1) (ψS s2) = dist s1 s2) →
          False := by
        intro R S rS2 ψS hRB hSB hdisjRS hURS hRS _ hcritS hR1 hrS0 hrSlt hψSn hψSd
        obtain ⟨u', hu'eq⟩ := Finset.card_eq_one.mp hR1
        have hu'R : u' ∈ R := hu'eq ▸ Finset.mem_singleton_self u'
        have hu'B : u' ∈ B := hRB hu'R
        let K : Finset (Space 5) := A ∪ R
        have hK3 : K.card = 3 := by rw [Finset.card_union_of_disjoint (hdisj.mono_right hRB), hA2, hR1]
        have hKcl : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist x y = 1 := by
          intro x hx y hy hxy
          rcases Finset.mem_union.mp hx with hxA | hxR <;> rcases Finset.mem_union.mp hy with hyA | hyR
          · exact hAcl x hxA y hyA hxy
          · exact hAB x hxA y (hRB hyR)
          · rw [dist_comm]; exact hAB y hyA x (hRB hxR)
          · exact False.elim (hxy ((Finset.mem_singleton.mp (hu'eq ▸ hxR)).trans (Finset.mem_singleton.mp (hu'eq ▸ hyR)).symm))
        have hKS : ∀ x ∈ K, ∀ y ∈ S, dist x y = 1 := by
          intro x hx y hy
          rcases Finset.mem_union.mp hx with hxA | hxR
          · exact hAB x hxA y (hSB hy)
          · exact hRS x hxR y hy
        have hSle6 : S.card ≤ 6 := (Finset.card_le_card hSB).trans hBle6
        exact hkill_K3_C K S (Finset.union_subset hAX (hRB.trans hBX)) (hSB.trans hBX)
          (Finset.disjoint_union_left.mpr ⟨hdisj.mono_right hSB, hdisjRS⟩) hK3 hSle6 hKcl hKS hcritS
          ⟨rS2, ψS, hrS0, hrSlt, hψSn, hψSd⟩
      by_cases hd1_0 : d1 = 0
      · subst hd1_0; have hd2_2 : d2 = 2 := by omega
        subst hd2_2; have hk1_1 : k1 = 1 := by have := hcritB1.1; omega
        have hk2_3 : k2 = 3 := by omega
        subst hk1_1; subst hk2_3
        have hB1_card1 : B1.card = 1 := by
          have hge1 := crit_card_ge hcritB1
          have hψ1_inj : Set.InjOn ψ1 ((B1.image φB) : Set (Space 3)) := fun x hx y hy hxy =>
            dist_eq_zero.mp (by rw [← hψ1d x hx y hy, hxy, dist_self])
          have h1 := Finset.card_le_univ ((B1.image φB).image ψ1)
          have hc1 : Fintype.card (Space 0) = 1 := Fintype.card_unique
          rw [Finset.card_image_of_injOn hψ1_inj, Finset.card_image_of_injOn (hφB_inj.mono hB1sub)] at h1; omega
        exact hmerge02 B1 B2 r22 (fun x => ψ2 (φB x)) hB1sub hB2sub hdisjB hUB hB12 hcritB1 hcritB2 hB1_card1
          hr20 (by linarith) (fun s hs => hψ2n (φB s) (Finset.mem_image_of_mem φB hs))
          (fun s1 hs1 s2 hs2 => by rw [hψ2d (φB s1) (Finset.mem_image_of_mem φB hs1) (φB s2) (Finset.mem_image_of_mem φB hs2), hφBd s1 (hB2sub hs1) s2 (hB2sub hs2)])
      by_cases hd2_0 : d2 = 0
      · subst hd2_0; have hd1_2 : d1 = 2 := by omega
        subst hd1_2; have hk2_1 : k2 = 1 := by have := hcritB2.1; omega
        have hk1_3 : k1 = 3 := by omega
        subst hk2_1; subst hk1_3
        have hB2_card1 : B2.card = 1 := by
          have hge1 := crit_card_ge hcritB2
          have hψ2_inj : Set.InjOn ψ2 ((B2.image φB) : Set (Space 3)) := fun x hx y hy hxy =>
            dist_eq_zero.mp (by rw [← hψ2d x hx y hy, hxy, dist_self])
          have h1 := Finset.card_le_univ ((B2.image φB).image ψ2)
          have hc1 : Fintype.card (Space 0) = 1 := Fintype.card_unique
          rw [Finset.card_image_of_injOn hψ2_inj, Finset.card_image_of_injOn (hφB_inj.mono hB2sub)] at h1; omega
        exact hmerge02 B2 B1 r12 (fun x => ψ1 (φB x)) hB2sub hB1sub hdisjB.symm (by rw [Finset.union_comm]; exact hUB)
          (fun x hx y hy => by rw [dist_comm]; exact hB12 y hy x hx) hcritB2 hcritB1 hB2_card1
          hr10 (by linarith) (fun s hs => hψ1n (φB s) (Finset.mem_image_of_mem φB hs))
          (fun s1 hs1 s2 hs2 => by rw [hψ1d (φB s1) (Finset.mem_image_of_mem φB hs1) (φB s2) (Finset.mem_image_of_mem φB hs2), hφBd s1 (hB1sub hs1) s2 (hB1sub hs2)])
      · -- (d1, d2) = (1, 1) -> K_2 * K_2 * K_2 = K_6 contradicts hclique!
        have hd1_1 : d1 = 1 := by omega
        have hd2_1 : d2 = 1 := by omega
        subst hd1_1; subst hd2_1
        have hk1_2 : k1 = 2 := by omega
        have hk2_2 : k2 = 2 := by omega
        subst hk1_2; subst hk2_2
        have hB1_card2 : B1.card = 2 := by
          have hge := crit_card_ge hcritB1
          have hψ1_inj : Set.InjOn ψ1 ((B1.image φB) : Set (Space 3)) := fun x hx y hy hxy =>
            dist_eq_zero.mp (by rw [← hψ1d x hx y hy, hxy, dist_self])
          have hle := sphere1_card_le_two (X := (B1.image φB).image ψ1)
            (fun z hz => by rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩; exact hψ1n w hw)
          rw [Finset.card_image_of_injOn hψ1_inj, Finset.card_image_of_injOn (hφB_inj.mono hB1sub)] at hle; omega
        have hB2_card2 : B2.card = 2 := by
          have hge := crit_card_ge hcritB2
          have hψ2_inj : Set.InjOn ψ2 ((B2.image φB) : Set (Space 3)) := fun x hx y hy hxy =>
            dist_eq_zero.mp (by rw [← hψ2d x hx y hy, hxy, dist_self])
          have hle := sphere1_card_le_two (X := (B2.image φB).image ψ2)
            (fun z hz => by rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩; exact hψ2n w hw)
          rw [Finset.card_image_of_injOn hψ2_inj, Finset.card_image_of_injOn (hφB_inj.mono hB2sub)] at hle; omega
        have hK6_cl : ∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, x ≠ y → dist x y = 1 := by
          intro x hx y hy hxy
          rcases Finset.mem_union.mp hx with hxA | hxB <;> rcases Finset.mem_union.mp hy with hyA | hyB
          · exact hAcl x hxA y hyA hxy
          · exact hAB x hxA y hyB
          · rw [dist_comm]; exact hAB y hyA x hxB
          · rcases Finset.mem_union.mp (hUB.symm ▸ hxB) with hx1 | hx2 <;>
            rcases Finset.mem_union.mp (hUB.symm ▸ hyB) with hy1 | hy2
            · exact hcrit2_cl B1 hcritB1 hB1_card2 x hx1 y hy1 hxy
            · exact hB12 x hx1 y hy2
            · rw [dist_comm]; exact hB12 y hy1 x hx2
            · exact hcrit2_cl B2 hcritB2 hB2_card2 x hx2 y hy2 hxy
        have h6 := hclique (A ∪ B) (Finset.union_subset hAX hBX) hK6_cl
        rw [Finset.card_union_of_disjoint hdisj, hA2, ← hUB, Finset.card_union_of_disjoint hdisjB, hB1_card2, hB2_card2] at h6
        omega
  -- Split H0 via Gallai: H0 = A * B
  obtain ⟨A, B, hAne, hBne, hdisjAB, hUAB, hAB⟩ := hgallai 5 (by omega) 6 H0 (by omega) (by omega) hcritH0
  obtain ⟨kA, kB, hksum, hcritA, hcritB⟩ := crit_join_split hcritH0 hAne hBne hdisjAB hUAB hAB
  have hAX : A ⊆ X := (hUAB ▸ Finset.subset_union_left).trans hH0X
  have hBX : B ⊆ X := (hUAB ▸ Finset.subset_union_right).trans hH0X
  obtain ⟨dA, dB, rA2, rB2, φA, φB, hrA0, hrAle, hrB0, hrBle, hdim5, hφAn, hφAd, hφBn, hφBd⟩ :=
    spherical_orthogonal_join_geometry A B hr2_lt hAne hBne
      (fun x hx => hnorm x (hAX hx)) (fun y hy => hnorm y (hBX hy)) hAB
  have hcardAB : A.card + B.card ≤ 10 := by rw [← Finset.card_union_of_disjoint hdisjAB, hUAB]; exact hH0card
  have hk_le_dim : ∀ (dim : ℕ) (hdim : dim ≤ 4) (rf2 : ℝ) (Y : Finset (Space 5)) (φ : Space 5 → Space dim) (k : ℕ),
      Y ⊆ X → Y.card ≤ 10 → rf2 < (1 : ℝ) / 2 →
      (∀ y ∈ Y, ‖φ y‖ ^ 2 = rf2) → (∀ y1 ∈ Y, ∀ y2 ∈ Y, dist (φ y1) (φ y2) = dist y1 y2) →
      IsCrit Y k → k ≤ dim + 1 := by
    intro dim hdim rf2 Y φ k hYX hYle10 hrf hφn hφd hcritY
    by_contra hgt
    have hcol : SubColorable (Y.image φ) (dim + 1) := by
      by_cases hle3 : dim ≤ 3
      · exact hcol_dim_le3 dim hle3 rf2 (Y.image φ) hrf
          (fun z hz => by rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩; exact hφn y hy)
          (fun z1 hz1 z2 hz2 => by
            rcases Finset.mem_image.mp hz1 with ⟨y1, hy1, rfl⟩; rcases Finset.mem_image.mp hz2 with ⟨y2, hy2, rfl⟩
            rw [hφd y1 hy1 y2 hy2]; exact hdiam y1 (hYX hy1) y2 (hYX hy2))
      · have hd4 : dim = 4 := by omega
        subst hd4
        exact hcol_dim4_le10 rf2 (Y.image φ) hrf (Finset.card_image_le.trans hYle10)
          (fun z hz => by rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩; exact hφn y hy)
          (fun z1 hz1 z2 hz2 => by
            rcases Finset.mem_image.mp hz1 with ⟨y1, hy1, rfl⟩; rcases Finset.mem_image.mp hz2 with ⟨y2, hy2, rfl⟩
            rw [hφd y1 hy1 y2 hy2]; exact hdiam y1 (hYX hy1) y2 (hYX hy2))
    exact hcritY.2.1 (subColorable_le (by omega) (subColorable_of_isom_image φ hφd hcol))
  have hkA_le : kA ≤ dA + 1 := hk_le_dim dA (by omega) rA2 A φA kA hAX (by omega) (by linarith) hφAn hφAd hcritA
  have hkB_le : kB ≤ dB + 1 := hk_le_dim dB (by omega) rB2 B φB kB hBX (by omega) (by linarith) hφBn hφBd hcritB
  -- Helper for (0, 4) case: P = {u}, Q is 5-critical in Space 4, |Q| <= 9
  have hkill_04 : ∀ (P Q : Finset (Space 5)),
      P ⊆ X → Q ⊆ X → P.Nonempty → Q.Nonempty → Disjoint P Q → P ∪ Q = H0 →
      (∀ p ∈ P, ∀ q ∈ Q, dist p q = 1) →
      IsCrit P 1 → IsCrit Q 5 → P.card = 1 →
      (∃ (rQ2 : ℝ) (φQ : Space 5 → Space 4), 0 ≤ rQ2 ∧ rQ2 < (1 : ℝ) / 2 ∧
        (∀ q ∈ Q, ‖φQ q‖ ^ 2 = rQ2) ∧ (∀ q1 ∈ Q, ∀ q2 ∈ Q, dist (φQ q1) (φQ q2) = dist q1 q2)) →
      False := by
    intro P Q hPX hQX _ _ hdisjPQ hUPQ hPQ _ hcritQ hP1 ⟨rQ2, φQ, _, hrQ_lt, hφQn, hφQd⟩
    obtain ⟨u, huP_eq⟩ := Finset.card_eq_one.mp hP1
    have huP : u ∈ P := huP_eq ▸ Finset.mem_singleton_self u
    have hQle9 : Q.card ≤ 9 := by have := Finset.card_union_of_disjoint hdisjPQ; rw [hUPQ, hP1] at this; omega
    by_cases hQ9 : Q.card = 9
    · refine hkill_u_full u (hUPQ ▸ Finset.mem_union_left Q huP)
        (by rw [← hUPQ, Finset.card_union_of_disjoint hdisjPQ, hP1, hQ9]) ?_
      intro z hz
      have hzu := (Finset.mem_erase.mp hz).1
      rcases Finset.mem_union.mp (hUPQ.symm ▸ (Finset.mem_erase.mp hz).2) with hzP | hzQ
      · exact False.elim (hzu (Finset.mem_singleton.mp (huP_eq ▸ hzP)))
      · exact hPQ u huP z hzQ
    · -- Q.card <= 8 = 2*5 - 2 -> Gallai splits Q = Q1 * Q2 in Space 4!
      have hQle8 : Q.card ≤ 8 := by omega
      obtain ⟨Q1, Q2, hQ1ne, hQ2ne, hdisjQ, hUQ, hQ12⟩ := hgallai 5 (by omega) 5 Q (by omega) (by omega) hcritQ
      obtain ⟨k1, k2, hk12, hcritQ1, hcritQ2⟩ := crit_join_split hcritQ hQ1ne hQ2ne hdisjQ hUQ hQ12
      have hφQ_inj : Set.InjOn φQ (Q : Set (Space 5)) := fun x hx y hy hxy =>
        dist_eq_zero.mp (by rw [← hφQd x hx y hy, hxy, dist_self])
      have hQ1sub : Q1 ⊆ Q := hUQ ▸ Finset.subset_union_left
      have hQ2sub : Q2 ⊆ Q := hUQ ▸ Finset.subset_union_right
      obtain ⟨d1, d2, r12, r22, ψ1, ψ2, hr10, hr1le, hr20, hr2le, hdim4, hψ1n, hψ1d, hψ2n, hψ2d⟩ :=
        spherical_orthogonal_join_geometry (Q1.image φQ) (Q2.image φQ) hrQ_lt
          (hQ1ne.image φQ) (hQ2ne.image φQ)
          (fun z hz => by rcases Finset.mem_image.mp hz with ⟨q, hq, rfl⟩; exact hφQn q (hQ1sub hq))
          (fun z hz => by rcases Finset.mem_image.mp hz with ⟨q, hq, rfl⟩; exact hφQn q (hQ2sub hq))
          (fun z1 hz1 z2 hz2 => by
            rcases Finset.mem_image.mp hz1 with ⟨q1, hq1, rfl⟩; rcases Finset.mem_image.mp hz2 with ⟨q2, hq2, rfl⟩
            rw [hφQd q1 (hQ1sub hq1) q2 (hQ2sub hq2)]; exact hQ12 q1 hq1 q2 hq2)
      have hk1_le : k1 ≤ d1 + 1 := by
        by_contra hgt
        have hcol := hcol_dim_le3 d1 (by omega) r12 ((Q1.image φQ).image ψ1) (by linarith)
          (fun z hz => by rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩; exact hψ1n w hw)
          (fun z1 hz1 z2 hz2 => by
            rcases Finset.mem_image.mp hz1 with ⟨w1, hw1, rfl⟩; rcases Finset.mem_image.mp hz2 with ⟨w2, hw2, rfl⟩
            rw [hψ1d w1 hw1 w2 hw2]
            rcases Finset.mem_image.mp hw1 with ⟨q1, hq1, rfl⟩; rcases Finset.mem_image.mp hw2 with ⟨q2, hq2, rfl⟩
            rw [hφQd q1 (hQ1sub hq1) q2 (hQ1sub hq2)]; exact hdiam q1 (hQX (hQ1sub hq1)) q2 (hQX (hQ1sub hq2)))
        exact hcritQ1.2.1 (subColorable_le (by omega) (subColorable_of_isom_image φQ
          (fun x hx y hy => hφQd x (hQ1sub hx) y (hQ1sub hy)) (subColorable_of_isom_image ψ1 hψ1d hcol)))
      have hk2_le : k2 ≤ d2 + 1 := by
        by_contra hgt
        have hcol := hcol_dim_le3 d2 (by omega) r22 ((Q2.image φQ).image ψ2) (by linarith)
          (fun z hz => by rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩; exact hψ2n w hw)
          (fun z1 hz1 z2 hz2 => by
            rcases Finset.mem_image.mp hz1 with ⟨w1, hw1, rfl⟩; rcases Finset.mem_image.mp hz2 with ⟨w2, hw2, rfl⟩
            rw [hψ2d w1 hw1 w2 hw2]
            rcases Finset.mem_image.mp hw1 with ⟨q1, hq1, rfl⟩; rcases Finset.mem_image.mp hw2 with ⟨q2, hq2, rfl⟩
            rw [hφQd q1 (hQ2sub hq1) q2 (hQ2sub hq2)]; exact hdiam q1 (hQX (hQ2sub hq1)) q2 (hQX (hQ2sub hq2)))
        exact hcritQ2.2.1 (subColorable_le (by omega) (subColorable_of_isom_image φQ
          (fun x hx y hy => hφQd x (hQ2sub hx) y (hQ2sub hy)) (subColorable_of_isom_image ψ2 hψ2d hcol)))
      -- (d1, d2) ∈ {(0, 3), (3, 0), (1, 2), (2, 1)}
      have hmerge03 : ∀ (R S : Finset (Space 5)) (rS2 : ℝ) (ψS : Space 5 → Space 3),
          R ⊆ Q → S ⊆ Q → Disjoint R S → R ∪ S = Q →
          (∀ x ∈ R, ∀ y ∈ S, dist x y = 1) →
          IsCrit R 1 → IsCrit S 4 → R.card = 1 →
          0 ≤ rS2 → rS2 < (1 : ℝ) / 2 →
          (∀ s ∈ S, ‖ψS s‖ ^ 2 = rS2) →
          (∀ s1 ∈ S, ∀ s2 ∈ S, dist (ψS s1) (ψS s2) = dist s1 s2) →
          False := by
        intro R S rS2 ψS hRQ hSQ hdisjRS hURS hRS _ hcritS hR1 hrS0 hrSlt hψSn hψSd
        obtain ⟨u', hu'eq⟩ := Finset.card_eq_one.mp hR1
        have hu'R : u' ∈ R := hu'eq ▸ Finset.mem_singleton_self u'
        let PR : Finset (Space 5) := P ∪ R
        have hPR2 : PR.card = 2 := by rw [Finset.card_union_of_disjoint (hdisjPQ.mono_right hRQ), hP1, hR1]
        have hPRcl : ∀ x ∈ PR, ∀ y ∈ PR, x ≠ y → dist x y = 1 := by
          intro x hx y hy hxy
          rcases Finset.mem_union.mp hx with hxP | hxR <;> rcases Finset.mem_union.mp hy with hyP | hyR
          · exact False.elim (hxy ((Finset.mem_singleton.mp (huP_eq ▸ hxP)).trans (Finset.mem_singleton.mp (huP_eq ▸ hyP)).symm))
          · exact hPQ x hxP y (hRQ hyR)
          · rw [dist_comm]; exact hPQ y hyP x (hRQ hxR)
          · exact False.elim (hxy ((Finset.mem_singleton.mp (hu'eq ▸ hxR)).trans (Finset.mem_singleton.mp (hu'eq ▸ hyR)).symm))
        have hPRS : ∀ x ∈ PR, ∀ y ∈ S, dist x y = 1 := by
          intro x hx y hy
          rcases Finset.mem_union.mp hx with hxP | hxR
          · exact hPQ x hxP y (hSQ hy)
          · exact hRS x hxR y hy
        have hSle7 : S.card ≤ 7 := by have := Finset.card_union_of_disjoint hdisjRS; rw [hURS, hR1] at this; omega
        exact hkill_13 PR S (Finset.union_subset hPX (hRQ.trans hQX)) (hSQ.trans hQX)
          (Finset.disjoint_union_left.mpr ⟨hdisjPQ.mono_right hSQ, hdisjRS⟩) hPR2 (by omega) hPRcl hPRS
          (fun h8 => by omega) hcritS ⟨rS2, ψS, hrS0, hrSlt, hψSn, hψSd⟩
      have hmerge12 : ∀ (R S : Finset (Space 5)) (rS2 : ℝ) (ψS : Space 5 → Space 2),
          R ⊆ Q → S ⊆ Q → Disjoint R S → R ∪ S = Q →
          (∀ x ∈ R, ∀ y ∈ S, dist x y = 1) →
          IsCrit R 2 → IsCrit S 3 → R.card = 2 →
          0 ≤ rS2 → rS2 < (1 : ℝ) / 2 →
          (∀ s ∈ S, ‖ψS s‖ ^ 2 = rS2) →
          (∀ s1 ∈ S, ∀ s2 ∈ S, dist (ψS s1) (ψS s2) = dist s1 s2) →
          False := by
        intro R S rS2 ψS hRQ hSQ hdisjRS hURS hRS hcritR hcritS hR2 hrS0 hrSlt hψSn hψSd
        let PR : Finset (Space 5) := P ∪ R
        have hPR3 : PR.card = 3 := by rw [Finset.card_union_of_disjoint (hdisjPQ.mono_right hRQ), hP1, hR2]
        have hPRcl : ∀ x ∈ PR, ∀ y ∈ PR, x ≠ y → dist x y = 1 := by
          intro x hx y hy hxy
          rcases Finset.mem_union.mp hx with hxP | hxR <;> rcases Finset.mem_union.mp hy with hyP | hyR
          · exact False.elim (hxy ((Finset.mem_singleton.mp (huP_eq ▸ hxP)).trans (Finset.mem_singleton.mp (huP_eq ▸ hyP)).symm))
          · exact hPQ x hxP y (hRQ hyR)
          · rw [dist_comm]; exact hPQ y hyP x (hRQ hxR)
          · exact hcrit2_cl R hcritR hR2 x hxR y hyR hxy
        have hPRS : ∀ x ∈ PR, ∀ y ∈ S, dist x y = 1 := by
          intro x hx y hy
          rcases Finset.mem_union.mp hx with hxP | hxR
          · exact hPQ x hxP y (hSQ hy)
          · exact hRS x hxR y hy
        have hSle6 : S.card ≤ 6 := by have := Finset.card_union_of_disjoint hdisjRS; rw [hURS, hR2] at this; omega
        exact hkill_K3_C PR S (Finset.union_subset hPX (hRQ.trans hQX)) (hSQ.trans hQX)
          (Finset.disjoint_union_left.mpr ⟨hdisjPQ.mono_right hSQ, hdisjRS⟩) hPR3 hSle6 hPRcl hPRS hcritS
          ⟨rS2, ψS, hrS0, hrSlt, hψSn, hψSd⟩
      by_cases hd1_0 : d1 = 0
      · subst hd1_0; have hd2_3 : d2 = 3 := by omega
        subst hd2_3; have hk1_1 : k1 = 1 := by have := hcritQ1.1; omega
        have hk2_4 : k2 = 4 := by omega
        subst hk1_1; subst hk2_4
        have hQ1_c1 : Q1.card = 1 := by
          have hge := crit_card_ge hcritQ1
          have hψ1_inj : Set.InjOn ψ1 ((Q1.image φQ) : Set (Space 4)) := fun x hx y hy hxy =>
            dist_eq_zero.mp (by rw [← hψ1d x hx y hy, hxy, dist_self])
          have h1 := Finset.card_le_univ ((Q1.image φQ).image ψ1)
          have hc1 : Fintype.card (Space 0) = 1 := Fintype.card_unique
          rw [Finset.card_image_of_injOn hψ1_inj, Finset.card_image_of_injOn (hφQ_inj.mono hQ1sub)] at h1; omega
        exact hmerge03 Q1 Q2 r22 (fun x => ψ2 (φQ x)) hQ1sub hQ2sub hdisjQ hUQ hQ12 hcritQ1 hcritQ2 hQ1_c1
          hr20 (by linarith) (fun s hs => hψ2n (φQ s) (Finset.mem_image_of_mem φQ hs))
          (fun s1 hs1 s2 hs2 => by rw [hψ2d (φQ s1) (Finset.mem_image_of_mem φQ hs1) (φQ s2) (Finset.mem_image_of_mem φQ hs2), hφQd s1 (hQ2sub hs1) s2 (hQ2sub hs2)])
      by_cases hd2_0 : d2 = 0
      · subst hd2_0; have hd1_3 : d1 = 3 := by omega
        subst hd1_3; have hk2_1 : k2 = 1 := by have := hcritQ2.1; omega
        have hk1_4 : k1 = 4 := by omega
        subst hk2_1; subst hk1_4
        have hQ2_c1 : Q2.card = 1 := by
          have hge := crit_card_ge hcritQ2
          have hψ2_inj : Set.InjOn ψ2 ((Q2.image φQ) : Set (Space 4)) := fun x hx y hy hxy =>
            dist_eq_zero.mp (by rw [← hψ2d x hx y hy, hxy, dist_self])
          have h1 := Finset.card_le_univ ((Q2.image φQ).image ψ2)
          have hc1 : Fintype.card (Space 0) = 1 := Fintype.card_unique
          rw [Finset.card_image_of_injOn hψ2_inj, Finset.card_image_of_injOn (hφQ_inj.mono hQ2sub)] at h1; omega
        exact hmerge03 Q2 Q1 r12 (fun x => ψ1 (φQ x)) hQ2sub hQ1sub hdisjQ.symm (by rw [Finset.union_comm]; exact hUQ)
          (fun x hx y hy => by rw [dist_comm]; exact hQ12 y hy x hx) hcritQ2 hcritQ1 hQ2_c1
          hr10 (by linarith) (fun s hs => hψ1n (φQ s) (Finset.mem_image_of_mem φQ hs))
          (fun s1 hs1 s2 hs2 => by rw [hψ1d (φQ s1) (Finset.mem_image_of_mem φQ hs1) (φQ s2) (Finset.mem_image_of_mem φQ hs2), hφQd s1 (hQ1sub hs1) s2 (hQ1sub hs2)])
      by_cases hd1_1 : d1 = 1
      · subst hd1_1; have hd2_2 : d2 = 2 := by omega
        subst hd2_2; have hk1_2 : k1 = 2 := by omega
        have hk2_3 : k2 = 3 := by omega
        subst hk1_2; subst hk2_3
        have hQ1_c2 : Q1.card = 2 := by
          have hge := crit_card_ge hcritQ1
          have hψ1_inj : Set.InjOn ψ1 ((Q1.image φQ) : Set (Space 4)) := fun x hx y hy hxy =>
            dist_eq_zero.mp (by rw [← hψ1d x hx y hy, hxy, dist_self])
          have hle := sphere1_card_le_two (X := (Q1.image φQ).image ψ1)
            (fun z hz => by rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩; exact hψ1n w hw)
          rw [Finset.card_image_of_injOn hψ1_inj, Finset.card_image_of_injOn (hφQ_inj.mono hQ1sub)] at hle; omega
        exact hmerge12 Q1 Q2 r22 (fun x => ψ2 (φQ x)) hQ1sub hQ2sub hdisjQ hUQ hQ12 hcritQ1 hcritQ2 hQ1_c2
          hr20 (by linarith) (fun s hs => hψ2n (φQ s) (Finset.mem_image_of_mem φQ hs))
          (fun s1 hs1 s2 hs2 => by rw [hψ2d (φQ s1) (Finset.mem_image_of_mem φQ hs1) (φQ s2) (Finset.mem_image_of_mem φQ hs2), hφQd s1 (hQ2sub hs1) s2 (hQ2sub hs2)])
      · have hd1_2 : d1 = 2 := by omega
        have hd2_1 : d2 = 1 := by omega
        subst hd1_2; subst hd2_1; have hk1_3 : k1 = 3 := by omega
        have hk2_2 : k2 = 2 := by omega
        subst hk1_3; subst hk2_2
        have hQ2_c2 : Q2.card = 2 := by
          have hge := crit_card_ge hcritQ2
          have hψ2_inj : Set.InjOn ψ2 ((Q2.image φQ) : Set (Space 4)) := fun x hx y hy hxy =>
            dist_eq_zero.mp (by rw [← hψ2d x hx y hy, hxy, dist_self])
          have hle := sphere1_card_le_two (X := (Q2.image φQ).image ψ2)
            (fun z hz => by rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩; exact hψ2n w hw)
          rw [Finset.card_image_of_injOn hψ2_inj, Finset.card_image_of_injOn (hφQ_inj.mono hQ2sub)] at hle; omega
        exact hmerge12 Q2 Q1 r12 (fun x => ψ1 (φQ x)) hQ2sub hQ1sub hdisjQ.symm (by rw [Finset.union_comm]; exact hUQ)
          (fun x hx y hy => by rw [dist_comm]; exact hQ12 y hy x hx) hcritQ2 hcritQ1 hQ2_c2
          hr10 (by linarith) (fun s hs => hψ1n (φQ s) (Finset.mem_image_of_mem φQ hs))
          (fun s1 hs1 s2 hs2 => by rw [hψ1d (φQ s1) (Finset.mem_image_of_mem φQ hs1) (φQ s2) (Finset.mem_image_of_mem φQ hs2), hφQd s1 (hQ1sub hs1) s2 (hQ1sub hs2)])
  -- Dispatch on (dA, dB) ∈ {(0, 4), (4, 0), (1, 3), (3, 1), (2, 2)}!
  by_cases hdA0 : dA = 0
  · subst hdA0; have hdB4 : dB = 4 := by omega
    subst hdB4; have hkA1 : kA = 1 := by have := hcritA.1; omega
    have hkB5 : kB = 5 := by omega
    subst hkA1; subst hkB5
    have hA_c1 : A.card = 1 := by
      have hge := crit_card_ge hcritA
      have hφA_inj : Set.InjOn φA (A : Set (Space 5)) := fun x hx y hy hxy =>
        dist_eq_zero.mp (by rw [← hφAd x hx y hy, hxy, dist_self])
      have h1 := Finset.card_le_univ (A.image φA); have hc1 : Fintype.card (Space 0) = 1 := Fintype.card_unique
      rw [Finset.card_image_of_injOn hφA_inj] at h1; omega
    exact hkill_04 A B hAX hBX hAne hBne hdisjAB hUAB hAB hcritA hcritB hA_c1 ⟨rB2, φB, hrB0, by linarith, hφBn, hφBd⟩
  by_cases hdB0 : dB = 0
  · subst hdB0; have hdA4 : dA = 4 := by omega
    subst hdA4; have hkB1 : kB = 1 := by have := hcritB.1; omega
    have hkA5 : kA = 5 := by omega
    subst hkB1; subst hkA5
    have hB_c1 : B.card = 1 := by
      have hge := crit_card_ge hcritB
      have hφB_inj : Set.InjOn φB (B : Set (Space 5)) := fun x hx y hy hxy =>
        dist_eq_zero.mp (by rw [← hφBd x hx y hy, hxy, dist_self])
      have h1 := Finset.card_le_univ (B.image φB); have hc1 : Fintype.card (Space 0) = 1 := Fintype.card_unique
      rw [Finset.card_image_of_injOn hφB_inj] at h1; omega
    exact hkill_04 B A hBX hAX hBne hAne hdisjAB.symm (by rw [Finset.union_comm]; exact hUAB)
      (fun b hb a ha => by rw [dist_comm]; exact hAB a ha b hb) hcritB hcritA hB_c1 ⟨rA2, φA, hrA0, by linarith, hφAn, hφAd⟩
  by_cases hdA1 : dA = 1
  · subst hdA1; have hdB3 : dB = 3 := by omega
    subst hdB3; have hkA2 : kA = 2 := by omega
    have hkB4 : kB = 4 := by omega
    subst hkA2; subst hkB4
    have hA_c2 : A.card = 2 := by
      have hge := crit_card_ge hcritA
      have hφA_inj : Set.InjOn φA (A : Set (Space 5)) := fun x hx y hy hxy =>
        dist_eq_zero.mp (by rw [← hφAd x hx y hy, hxy, dist_self])
      have hle := sphere1_card_le_two (X := A.image φA) (fun z hz => by rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩; exact hφAn a ha)
      rw [Finset.card_image_of_injOn hφA_inj] at hle; omega
    exact hkill_13 A B hAX hBX hdisjAB hA_c2 (by omega) (hcrit2_cl A hcritA hA_c2) hAB (fun _ => hUAB) hcritB
      ⟨rB2, φB, hrB0, by linarith, hφBn, hφBd⟩
  by_cases hdB1 : dB = 1
  · subst hdB1; have hdA3 : dA = 3 := by omega
    subst hdA3; have hkB2 : kB = 2 := by omega
    have hkA4 : kA = 4 := by omega
    subst hkB2; subst hkA4
    have hB_c2 : B.card = 2 := by
      have hge := crit_card_ge hcritB
      have hφB_inj : Set.InjOn φB (B : Set (Space 5)) := fun x hx y hy hxy =>
        dist_eq_zero.mp (by rw [← hφBd x hx y hy, hxy, dist_self])
      have hle := sphere1_card_le_two (X := B.image φB) (fun z hz => by rcases Finset.mem_image.mp hz with ⟨b, hb, rfl⟩; exact hφBn b hb)
      rw [Finset.card_image_of_injOn hφB_inj] at hle; omega
    exact hkill_13 B A hBX hAX hdisjAB.symm hB_c2 (by omega) (hcrit2_cl B hcritB hB_c2)
      (fun b hb a ha => by rw [dist_comm]; exact hAB a ha b hb) (fun _ => by rw [Finset.union_comm]; exact hUAB) hcritA
      ⟨rA2, φA, hrA0, by linarith, hφAn, hφAd⟩
  · -- Remaining case: (dA, dB) = (2, 2), kA = 3, kB = 3, |A| + |B| <= 10!
    have hdA2 : dA = 2 := by omega
    have hdB2 : dB = 2 := by omega
    subst hdA2; subst hdB2
    have hkA3 : kA = 3 := by omega
    have hkB3 : kB = 3 := by omega
    subst hkA3; subst hkB3
    have hdeg2_S1 : ∀ (Y : Finset (Space 5)) (rY2 : ℝ) (φY : Space 5 → Space 2),
        IsCrit Y 3 → (∀ y ∈ Y, ‖φY y‖ ^ 2 = rY2) → (∀ y1 ∈ Y, ∀ y2 ∈ Y, dist (φY y1) (φY y2) = dist y1 y2) →
        ∀ y ∈ Y, (Y.filter (fun z => dist y z = 1)).card = 2 := by
      intro Y rY2 φY hcritY hφYn hφYd y hy
      have hφY_inj : Set.InjOn φY (Y : Set (Space 5)) := fun x hx z hz hxz =>
        dist_eq_zero.mp (by rw [← hφYd x hx z hz, hxz, dist_self])
      have hrY_pos : 0 < rY2 := by
        by_contra hle0
        have hcol1 := subColorable_of_r2_lt_quarter (r2 := rY2) (X := Y.image φY) (by linarith [not_lt.mp hle0])
          (fun z hz => by rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩; exact hφYn w hw)
        exact hcritY.2.1 (subColorable_le (by omega) (subColorable_of_isom_image φY hφYd hcol1))
      apply le_antisymm
      · have hsub : (Y.filter (fun z => dist y z = 1)).image φY ⊆
            (Y.image φY).filter (fun z => dist (φY y) z = 1) := by
          intro z hz; rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
          have hw1 := Finset.mem_filter.mp hw
          exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem φY hw1.1, by rw [hφYd y hy w hw1.1]; exact hw1.2⟩
        have h1 := sphere2_deg_le_two hrY_pos (X := Y.image φY)
          (fun z hz => by rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩; exact hφYn w hw)
          (φY y) (Finset.mem_image_of_mem φY hy)
        have h2 : (Y.filter (fun z => dist y z = 1)).card = ((Y.filter (fun z => dist y z = 1)).image φY).card :=
          (Finset.card_image_of_injOn (hφY_inj.mono (Finset.filter_subset _ _))).symm
        rw [h2]; exact (Finset.card_le_card hsub).trans h1
      · exact crit_deg_ge (by omega) hcritY y hy
    have hA_deg2 := hdeg2_S1 A rA2 φA hcritA hφAn hφAd
    have hB_deg2 := hdeg2_S1 B rB2 φB hcritB hφBn hφBd
    have hA_ge3 : 3 ≤ A.card := crit_card_ge hcritA
    have hB_ge3 : 3 ≤ B.card := crit_card_ge hcritB
    have hA_ne4 : A.card ≠ 4 := fun h => crit3_deg2_card_ne_four h hA_deg2 hcritA
    have hB_ne4 : B.card ≠ 4 := fun h => crit3_deg2_card_ne_four h hB_deg2 hcritB
    have hA_ne6 : A.card ≠ 6 := fun h => crit3_deg2_card_ne_six h hA_deg2 hcritA
    have hB_ne6 : B.card ≠ 6 := fun h => crit3_deg2_card_ne_six h hB_deg2 hcritB
    -- Helper: if Y is 3-critical 2-regular of size 3, it's a K_3
    have hcl3 : ∀ (Y : Finset (Space 5)), Y.card = 3 → (∀ x ∈ Y, (Y.filter (fun z => dist x z = 1)).card = 2) →
        ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → dist x y = 1 := by
      intro Y hY3 hYd x hx y hy hxy
      have hsub : Y.filter (fun z => dist x z = 1) ⊆ Y.erase x := by
        intro z hz; have hz1 := Finset.mem_filter.mp hz
        exact Finset.mem_erase.mpr ⟨fun h => by rw [h] at hz1; simp at hz1, hz1.1⟩
      have hEq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem hx, hYd x hx, hY3])
      have hyf : y ∈ Y.filter (fun z => dist x z = 1) := by rw [hEq]; exact Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
      exact (Finset.mem_filter.mp hyf).2
    by_cases hA3 : A.card = 3
    · by_cases hB7 : B.card = 7
      · -- |A| = 3 (K_3), |B| = 7 => |H0| = 10 and any u ∈ A is adjacent to all of H0.erase u!
        obtain ⟨u, huA⟩ := hAne
        refine hkill_u_full u (hUAB ▸ Finset.mem_union_left B huA)
          (by rw [← hUAB, Finset.card_union_of_disjoint hdisjAB, hA3, hB7]) ?_
        intro z hz
        have hzu := (Finset.mem_erase.mp hz).1
        rcases Finset.mem_union.mp (hUAB.symm ▸ (Finset.mem_erase.mp hz).2) with hzA | hzB
        · exact hcl3 A hA3 hA_deg2 u huA z hzA hzu.symm
        · exact hAB u huA z hzB
      · exact hkill_K3_C A B hAX hBX hdisjAB hA3 (by omega) (hcl3 A hA3 hA_deg2) hAB hcritB
          ⟨rB2, φB, hrB0, by linarith, hφBn, hφBd⟩
    by_cases hB3 : B.card = 3
    · by_cases hA7 : A.card = 7
      · obtain ⟨u, huB⟩ := hBne
        refine hkill_u_full u (hUAB ▸ Finset.mem_union_right A huB)
          (by rw [← hUAB, Finset.card_union_of_disjoint hdisjAB, hA7, hB3]) ?_
        intro z hz
        have hzu := (Finset.mem_erase.mp hz).1
        rcases Finset.mem_union.mp (hUAB.symm ▸ (Finset.mem_erase.mp hz).2) with hzA | hzB
        · rw [dist_comm]; exact hAB z hzA u huB
        · exact hcl3 B hB3 hB_deg2 u huB z hzB hzu.symm
      · exact hkill_K3_C B A hBX hAX hdisjAB.symm hB3 (by omega) (hcl3 B hB3 hB_deg2)
          (fun b hb a ha => by rw [dist_comm]; exact hAB a ha b hb) hcritA
          ⟨rA2, φA, hrA0, by linarith, hφAn, hφAd⟩
    · -- Remaining: |A| = 5 and |B| = 5 -> C_5 * C_5 contradicts hnoC5C5!
      have hA5 : A.card = 5 := by omega
      have hB5 : B.card = 5 := by omega
      obtain ⟨b1, h1inj, h1img, h1e, h1ne⟩ :=
        exists_c5_of_crit3_card5 hA5 (fun x hx y hy => hdiam x (hAX hx) y (hAX hy)) hA_deg2 hcritA
      obtain ⟨b2, h2inj, h2img, h2e, h2ne⟩ :=
        exists_c5_of_crit3_card5 hB5 (fun x hx y hy => hdiam x (hBX hx) y (hBX hy)) hB_deg2 hcritB
      exact hnoC5C5 ⟨b1, b2, h1inj, h2inj,
        fun i => hAX (h1img ▸ Finset.mem_image_of_mem b1 (Finset.mem_univ i)),
        fun j => hBX (h2img ▸ Finset.mem_image_of_mem b2 (Finset.mem_univ j)),
        h1e, h1ne, h2e, h2ne,
        fun i j => hAB (b1 i) (h1img ▸ Finset.mem_image_of_mem b1 (Finset.mem_univ i))
          (b2 j) (h2img ▸ Finset.mem_image_of_mem b2 (Finset.mem_univ j))⟩

end OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1
