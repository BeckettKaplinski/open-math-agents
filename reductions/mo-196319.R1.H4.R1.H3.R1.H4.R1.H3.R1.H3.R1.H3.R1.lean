import OMAReductions.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of mo-196319.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3 (exact Gallai-plus-one boundary
case, 4 <= d <= 8, 1/3 <= r^2 < 1/2, |X| = 2d + 3) into three standalone components:
- H1: Obtuse spherical 4-colorability in dimension 3 (1/4 <= r^2 < 1/2).
- H2: Gallai decomposition theorem for k-vertex-critical unit-distance graphs on at most
      2k - 2 vertices in 9-dimensional Euclidean space.
- H3: Residual boundary case for 5 <= d <= 8 with no K_{d-2} * C_5 subgraph and (when d = 5)
      no C_5 * C_5 subgraph.

The reduction main theorem proves:
1. The general Cone-Polar Orthogonal Join Saturation Theorem in Space (d + 1): if A * B
   lies on a sphere S^{d-1}(r) (r^2 < 1/2) inside a unit-diameter set X, with orthogonal
   lifted spans U_A, U_B satisfying dim U_A + dim U_B = d + 1 and both A, B cone-polar,
   then the entire set X splits as a nontrivial unit-distance join X_A * X_B.
2. Cone-polarity of every unit m-clique K_m and every induced unit 5-cycle C_5 spanning a
   3-dimensional lifted subspace (pure linear algebra, zero trigonometry).
3. Elimination of K_{d-2} * C_5 in all dimensions 4 <= d <= 8 and C_5 * C_5 in d = 5.
4. Complete proof of the d = 4 case (|X| = 11 on S^3(r)).
-/

namespace OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1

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
-- LIFTED ORTHOGONAL REPRESENTATION AND CONE-POLAR JOIN SATURATION THEOREM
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
    nlinarith [hnonedge i, dist_nonneg (x := b i) (y := b (i + 2))]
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
    nlinarith [dist_pos.mpr hne]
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

-- Pure linear-algebra Cone-Polarity of an induced unit 5-cycle C_5 spanning a 3D lifted subspace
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
    nlinarith [hnonedge i, dist_nonneg (x := b i) (y := b (i + 2))]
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

-- Helper: any 3-critical 2-regular 5-vertex Finset is an induced 5-cycle C_5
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
private lemma no_Km_C5_of_nojoin {d : ℕ} {r2 : ℝ} {X : Finset (Space d)}
    (hd : 4 ≤ d) (hr2 : r2 < (1 : ℝ) / 2)
    (hnorm : ∀ x ∈ X, ‖x‖ ^ 2 = r2)
    (hdiam : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ 1)
    (hnojoin : ¬ ∃ A B : Finset (Space d),
      A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = X ∧
      ∀ a ∈ A, ∀ b ∈ B, dist a b = 1) :
    ¬ ∃ (K : Finset (Space d)) (b : Fin 5 → Space d),
      K ⊆ X ∧ K.card = d - 2 ∧
      (∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist x y = 1) ∧
      Function.Injective b ∧
      (∀ i : Fin 5, b i ∈ X) ∧
      (∀ i : Fin 5, dist (b i) (b (i + 1)) = 1) ∧
      (∀ i : Fin 5, dist (b i) (b (i + 2)) < 1) ∧
      (∀ x ∈ K, ∀ i : Fin 5, dist x (b i) = 1) := by
  rintro ⟨K, b, hKX, hKcard, hKcl, hbinj, hbX, hbedge, hbnedge, hjoin⟩
  let C : Finset (Space d) := Finset.univ.image b
  have hCX : C ⊆ X := by
    intro z hz; rcases Finset.mem_image.mp hz with ⟨i, -, rfl⟩; exact hbX i
  have hKne : K.Nonempty := Finset.card_pos.mp (by omega)
  have hCne : C.Nonempty := ⟨b 0, Finset.mem_image_of_mem b (Finset.mem_univ 0)⟩
  have hjoinKC : ∀ x ∈ K, ∀ y ∈ C, dist x y = 1 := by
    intro x hx y hy; rcases Finset.mem_image.mp hy with ⟨i, -, rfl⟩; exact hjoin x hx i
  obtain ⟨hKdim, hKpol⟩ := clique_lift_dim_and_conePolar hr2 (fun x hx => hnorm x (hKX hx)) hKcl
  let UK : Submodule ℝ (Space (d + 1)) := Submodule.span ℝ ((liftVec r2) '' (K : Set (Space d)))
  let UC : Submodule ℝ (Space (d + 1)) := Submodule.span ℝ ((liftVec r2) '' (C : Set (Space d)))
  have hUK_UC_orth : ∀ u ∈ UK, ∀ v ∈ UC, ⟪u, v⟫ = 0 := by
    intro u hu v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨a, ha, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨y, hy, rfl⟩
        rw [liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm a (hKX ha)) (hnorm y (hCX hy)),
          hjoinKC a ha y hy]; norm_num
      · simp
      · intro y1 y2 _ _ h1 h2; rw [inner_add_right, h1, h2, add_zero]
      · intro r y _ h1; rw [real_inner_smul_right, h1, mul_zero]
    · simp
    · intro x1 x2 _ _ h1 h2; rw [inner_add_left, h1, h2, add_zero]
    · intro r x _ h1; rw [real_inner_smul_left, h1, mul_zero]
  have hdisj_U : Disjoint UK UC := by
    rw [Submodule.disjoint_def]
    intro z hzK hzC; exact inner_self_eq_zero.mp (hUK_UC_orth z hzK z hzC)
  have hdim_sum_le : Module.finrank ℝ UK + Module.finrank ℝ UC ≤ d + 1 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq UK UC
    rw [disjoint_iff.mp hdisj_U, finrank_bot, add_zero] at h
    have hle := Submodule.finrank_le (UK ⊔ UC)
    rw [finrank_euclideanSpace_fin, h] at hle
    exact hle
  have hUC_le3 : Module.finrank ℝ UC ≤ 3 := by
    rw [hKdim, hKcard] at hdim_sum_le; omega
  obtain ⟨hCdim, hCpol⟩ := c5_lift_dim_ge_three_and_conePolar hr2 hbinj
    (fun i => hnorm (b i) (hbX i)) hbedge hbnedge hUC_le3
  have hdim_eq : Module.finrank ℝ UK + Module.finrank ℝ UC = d + 1 := by
    rw [hKdim, hKcard, hCdim]; omega
  exact hnojoin (cone_polar_join_saturation hr2 hKX hCX hKne hCne hnorm hdiam hjoinKC hdim_eq hKpol hCpol)

-- General elimination of C_5 * C_5 in dimension d = 5 (using Cone-Polar Join Saturation)
private lemma no_C5_C5_of_nojoin {r2 : ℝ} {X : Finset (Space 5)}
    (hr2 : r2 < (1 : ℝ) / 2)
    (hnorm : ∀ x ∈ X, ‖x‖ ^ 2 = r2)
    (hdiam : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ 1)
    (hnojoin : ¬ ∃ A B : Finset (Space 5),
      A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = X ∧
      ∀ a ∈ A, ∀ b ∈ B, dist a b = 1) :
    ¬ ∃ (b1 b2 : Fin 5 → Space 5),
      Function.Injective b1 ∧ Function.Injective b2 ∧
      (∀ i : Fin 5, b1 i ∈ X) ∧ (∀ i : Fin 5, b2 i ∈ X) ∧
      (∀ i : Fin 5, dist (b1 i) (b1 (i + 1)) = 1) ∧
      (∀ i : Fin 5, dist (b1 i) (b1 (i + 2)) < 1) ∧
      (∀ i : Fin 5, dist (b2 i) (b2 (i + 1)) = 1) ∧
      (∀ i : Fin 5, dist (b2 i) (b2 (i + 2)) < 1) ∧
      (∀ i j : Fin 5, dist (b1 i) (b2 j) = 1) := by
  rintro ⟨b1, b2, h1inj, h2inj, hb1X, hb2X, h1e, h1ne, h2e, h2ne, hjoin⟩
  let C1 : Finset (Space 5) := Finset.univ.image b1
  let C2 : Finset (Space 5) := Finset.univ.image b2
  have hC1X : C1 ⊆ X := by intro z hz; rcases Finset.mem_image.mp hz with ⟨i, -, rfl⟩; exact hb1X i
  have hC2X : C2 ⊆ X := by intro z hz; rcases Finset.mem_image.mp hz with ⟨i, -, rfl⟩; exact hb2X i
  have hC1ne : C1.Nonempty := ⟨b1 0, Finset.mem_image_of_mem b1 (Finset.mem_univ 0)⟩
  have hC2ne : C2.Nonempty := ⟨b2 0, Finset.mem_image_of_mem b2 (Finset.mem_univ 0)⟩
  have hjoin12 : ∀ x ∈ C1, ∀ y ∈ C2, dist x y = 1 := by
    intro x hx y hy
    rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, -, rfl⟩
    exact hjoin i j
  let U1 : Submodule ℝ (Space (5 + 1)) := Submodule.span ℝ ((liftVec r2) '' (C1 : Set (Space 5)))
  let U2 : Submodule ℝ (Space (5 + 1)) := Submodule.span ℝ ((liftVec r2) '' (C2 : Set (Space 5)))
  have hU12_orth : ∀ u ∈ U1, ∀ v ∈ U2, ⟪u, v⟫ = 0 := by
    intro u hu v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨a, ha, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨y, hy, rfl⟩
        rw [liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm a (hC1X ha)) (hnorm y (hC2X hy)),
          hjoin12 a ha y hy]; norm_num
      · simp
      · intro y1 y2 _ _ h1 h2; rw [inner_add_right, h1, h2, add_zero]
      · intro r y _ h1; rw [real_inner_smul_right, h1, mul_zero]
    · simp
    · intro x1 x2 _ _ h1 h2; rw [inner_add_left, h1, h2, add_zero]
    · intro r x _ h1; rw [real_inner_smul_left, h1, mul_zero]
  have hdisj_U : Disjoint U1 U2 := by
    rw [Submodule.disjoint_def]
    intro z hz1 hz2; exact inner_self_eq_zero.mp (hU12_orth z hz1 z hz2)
  have hdim_sum_le : Module.finrank ℝ U1 + Module.finrank ℝ U2 ≤ 6 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq U1 U2
    rw [disjoint_iff.mp hdisj_U, finrank_bot, add_zero] at h
    have hle := Submodule.finrank_le (U1 ⊔ U2)
    rw [finrank_euclideanSpace_fin, h] at hle
    exact hle
  -- Both U1 and U2 have dimension >= 3 via c5_triple_li
  have hdim_ge3 : ∀ (b : Fin 5 → Space 5), Function.Injective b → (∀ i, ‖b i‖ ^ 2 = r2) →
      (∀ i, dist (b i) (b (i + 1)) = 1) → (∀ i, dist (b i) (b (i + 2)) < 1) →
      3 ≤ Module.finrank ℝ (Submodule.span ℝ ((liftVec r2) '' ((Finset.univ.image b : Finset (Space 5)) : Set (Space 5)))) := by
    intro b hbinj hbn hbe hbne
    let U := Submodule.span ℝ ((liftVec r2) '' ((Finset.univ.image b : Finset (Space 5)) : Set (Space 5)))
    let u : Fin 5 → Space (5 + 1) := fun i => liftVec r2 (b i)
    have hli := c5_triple_li hr2 hbinj hbn hbe hbne 0
    let V0 := Submodule.span ℝ (Set.range ![liftVec r2 (b 0), liftVec r2 (b (0 + 1)), liftVec r2 (b (0 + 2))])
    have hV0_le : V0 ≤ U := by
      rw [Submodule.span_le]; rintro z ⟨i, rfl⟩
      fin_cases i <;> exact Submodule.subset_span ⟨b _, Finset.mem_image_of_mem b (Finset.mem_univ _), rfl⟩
    have hfin : Module.finrank ℝ V0 = 3 := by rw [finrank_span_eq_card hli]; simp
    rw [← hfin]; exact Submodule.finrank_mono hV0_le
  dsimp only [U1, U2, C1, C2] at hdim_sum_le
  have h1ge := hdim_ge3 b1 h1inj (fun i => hnorm (b1 i) (hb1X i)) h1e h1ne
  have h2ge := hdim_ge3 b2 h2inj (fun i => hnorm (b2 i) (hb2X i)) h2e h2ne
  obtain ⟨h1dim, h1pol⟩ := c5_lift_dim_ge_three_and_conePolar hr2 h1inj
    (fun i => hnorm (b1 i) (hb1X i)) h1e h1ne (by omega)
  obtain ⟨h2dim, h2pol⟩ := c5_lift_dim_ge_three_and_conePolar hr2 h2inj
    (fun i => hnorm (b2 i) (hb2X i)) h2e h2ne (by omega)
  exact hnojoin (cone_polar_join_saturation hr2 hC1X hC2X hC1ne hC2ne hnorm hdiam hjoin12
    (by dsimp only [C1, C2]; omega) h1pol h2pol)

-- Helper: a 2-regular 3-critical Finset cannot have cardinality 4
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
-- SUB-REDUCTION HYPOTHESES
-- =========================================================================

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
    5 ≤ d → d ≤ 8 →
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
    (d = 5 → ¬ ∃ (b1 b2 : Fin 5 → Space d),
      Function.Injective b1 ∧ Function.Injective b2 ∧
      (∀ i : Fin 5, b1 i ∈ X) ∧ (∀ i : Fin 5, b2 i ∈ X) ∧
      (∀ i : Fin 5, dist (b1 i) (b1 (i + 1)) = 1) ∧
      (∀ i : Fin 5, dist (b1 i) (b1 (i + 2)) < 1) ∧
      (∀ i : Fin 5, dist (b2 i) (b2 (i + 1)) = 1) ∧
      (∀ i : Fin 5, dist (b2 i) (b2 (i + 2)) < 1) ∧
      (∀ i j : Fin 5, dist (b1 i) (b2 j) = 1)) →
    ∃ c : Space d → Fin (d + 1), ∀ x ∈ X, ∀ y ∈ X, dist x y = 1 → c x ≠ c y

theorem main : H1 → H2 → H3 → OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3 d r2 X hd4 hd8 hr2_third hr2_lt hcard hnorm hdiam hdeg hndom hclique hind3 hnojoin hcrit
  have hnoKmC5 := no_Km_C5_of_nojoin hd4 hr2_lt hnorm hdiam hnojoin
  by_cases hd5 : 5 ≤ d
  · refine h3 d r2 X hd5 hd8 hr2_third hr2_lt hcard hnorm hdiam hdeg hndom hclique hind3 hnojoin hcrit
      hnoKmC5 ?_
    intro hEq5
    subst hEq5
    exact no_C5_C5_of_nojoin hr2_lt hnorm hdiam hnojoin
  -- Remaining case: d = 4, |X| = 11 on S^3(r) with 1/3 <= r^2 < 1/2
  have hd_eq4 : d = 4 := by omega
  subst hd_eq4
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
  -- Helper: spherical Borsuk in dimensions 0..3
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
          have hc1 : Fintype.card (Space 0) = 1 := Fintype.card_unique
          omega
        exact subColorable_of_card_le hle1
      | 1 => exact subColorable_of_card_le (sphere1_card_le_two hYn)
      | 2 => exact subColorable_of_deg_le 2 Y (sphere2_deg_le_two (by linarith) hYn)
      | 3 => exact (subColorable_iff_ext (by omega)).mpr (h1 rf2 Y hqge hrf hYn hYd)
  -- Helper: kill case (dA, dB) = (1, 2) with kA = 2, kB = 3, |A| + |B| <= 8
  have hkill_12 : ∀ (A B : Finset (Space 4)),
      A ⊆ X → B ⊆ X → Disjoint A B → A.card + B.card ≤ 8 →
      (∀ a ∈ A, ∀ b ∈ B, dist a b = 1) →
      IsCrit A 2 → IsCrit B 3 →
      (∃ (rA2 : ℝ) (φA : Space 4 → Space 1), 0 ≤ rA2 ∧ rA2 < (1 : ℝ) / 2 ∧
        (∀ a ∈ A, ‖φA a‖ ^ 2 = rA2) ∧ (∀ a1 ∈ A, ∀ a2 ∈ A, dist (φA a1) (φA a2) = dist a1 a2)) →
      (∃ (rB2 : ℝ) (φB : Space 4 → Space 2), 0 ≤ rB2 ∧ rB2 < (1 : ℝ) / 2 ∧
        (∀ b ∈ B, ‖φB b‖ ^ 2 = rB2) ∧ (∀ b1 ∈ B, ∀ b2 ∈ B, dist (φB b1) (φB b2) = dist b1 b2)) →
      False := by
    intro A B hAX hBX hdisj hsum8 hAB hcritA hcritB hAemb hBemb
    rcases hAemb with ⟨rA2, φA, _, hrA_lt, hφAn, hφAd⟩
    rcases hBemb with ⟨rB2, φB, _, hrB_lt, hφBn, hφBd⟩
    have hφA_inj : Set.InjOn φA (A : Set (Space 4)) := fun x hx y hy hxy =>
      dist_eq_zero.mp (by rw [← hφAd x hx y hy, hxy, dist_self])
    have hφB_inj : Set.InjOn φB (B : Set (Space 4)) := fun x hx y hy hxy =>
      dist_eq_zero.mp (by rw [← hφBd x hx y hy, hxy, dist_self])
    have hA_le2 : A.card ≤ 2 := by
      rw [← Finset.card_image_of_injOn hφA_inj]
      exact sphere1_card_le_two (fun z hz => by rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩; exact hφAn a ha)
    have hA_ge2 : 2 ≤ A.card := crit_card_ge hcritA
    have hA_card2 : A.card = 2 := by omega
    have hA_cl : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → dist x y = 1 := by
      obtain ⟨a1, a2, ha12, hAeq⟩ := Finset.card_eq_two.mp hA_card2
      have hd12 : dist a1 a2 = 1 := by
        by_contra hne1
        apply hcritA.2.1
        refine ⟨fun _ => ⟨0, by omega⟩, ?_⟩
        intro u v hd
        have hu : u.1 = a1 ∨ u.1 = a2 := by
          have : u.1 ∈ ({a1, a2} : Finset (Space 4)) := hAeq ▸ u.2; simpa using this
        have hv : v.1 = a1 ∨ v.1 = a2 := by
          have : v.1 ∈ ({a1, a2} : Finset (Space 4)) := hAeq ▸ v.2; simpa using this
        rcases hu with hu | hu <;> rcases hv with hv | hv
        · rw [hu, hv] at hd; simp at hd
        · rw [hu, hv] at hd; exact False.elim (hne1 hd)
        · rw [hu, hv, dist_comm] at hd; exact False.elim (hne1 hd)
        · rw [hu, hv] at hd; simp at hd
      intro x hx y hy hxy
      have hx' : x = a1 ∨ x = a2 := by have : x ∈ ({a1, a2} : Finset (Space 4)) := hAeq ▸ hx; simpa using this
      have hy' : y = a1 ∨ y = a2 := by have : y ∈ ({a1, a2} : Finset (Space 4)) := hAeq ▸ hy; simpa using this
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
      · exact False.elim (hxy rfl)
      · exact hd12
      · rw [dist_comm]; exact hd12
      · exact False.elim (hxy rfl)
    have hrB_pos : 0 < rB2 := by
      by_contra hle0
      have hq : rB2 < (1 : ℝ) / 4 := by linarith
      have hcol1 := subColorable_of_r2_lt_quarter (X := B.image φB) hq
        (fun z hz => by rcases Finset.mem_image.mp hz with ⟨b, hb, rfl⟩; exact hφBn b hb)
      exact hcritB.2.1 (subColorable_le (by omega) (subColorable_of_isom_image φB hφBd hcol1))
    have hB_deg_le2 : ∀ x ∈ B, (B.filter (fun y => dist x y = 1)).card ≤ 2 := by
      intro x hx
      have hsub : (B.filter (fun y => dist x y = 1)).image φB ⊆
          (B.image φB).filter (fun z => dist (φB x) z = 1) := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
        have hy1 := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem φB hy1.1, by rw [hφBd x hx y hy1.1]; exact hy1.2⟩
      have h1 := sphere2_deg_le_two hrB_pos (X := B.image φB)
        (fun z hz => by rcases Finset.mem_image.mp hz with ⟨b, hb, rfl⟩; exact hφBn b hb)
        (φB x) (Finset.mem_image_of_mem φB hx)
      have h2 : (B.filter (fun y => dist x y = 1)).card = ((B.filter (fun y => dist x y = 1)).image φB).card :=
        (Finset.card_image_of_injOn (hφB_inj.mono (Finset.filter_subset _ _))).symm
      rw [h2]
      exact (Finset.card_le_card hsub).trans h1
    have hB_deg_ge2 : ∀ x ∈ B, 2 ≤ (B.filter (fun y => dist x y = 1)).card := crit_deg_ge (by omega) hcritB
    have hB_deg2 : ∀ x ∈ B, (B.filter (fun y => dist x y = 1)).card = 2 := fun x hx =>
      le_antisymm (hB_deg_le2 x hx) (hB_deg_ge2 x hx)
    have hB_ge3 : 3 ≤ B.card := crit_card_ge hcritB
    have hB_le6 : B.card ≤ 6 := by omega
    by_cases hB3 : B.card = 3
    · -- B is K_3, so A ∪ B is K_5, contradicting hclique (K.card ≤ 4)
      have hB_cl : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → dist x y = 1 := by
        intro x hx y hy hxy
        have hsub : B.filter (fun z => dist x z = 1) ⊆ B.erase x := by
          intro z hz
          have hz1 := Finset.mem_filter.mp hz
          exact Finset.mem_erase.mpr ⟨fun h => by rw [h] at hz1; simp at hz1, hz1.1⟩
        have hEq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem hx, hB_deg2 x hx, hB3])
        have hyF : y ∈ B.filter (fun z => dist x z = 1) := hEq.symm ▸ Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
        exact (Finset.mem_filter.mp hyF).2
      have hAB_cl : ∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, x ≠ y → dist x y = 1 := by
        intro x hx y hy hxy
        rcases Finset.mem_union.mp hx with hxA | hxB <;> rcases Finset.mem_union.mp hy with hyA | hyB
        · exact hA_cl x hxA y hyA hxy
        · exact hAB x hxA y hyB
        · rw [dist_comm]; exact hAB y hyA x hxB
        · exact hB_cl x hxB y hyB hxy
      have h5 := hclique (A ∪ B) (Finset.union_subset hAX hBX) hAB_cl
      rw [Finset.card_union_of_disjoint hdisj, hA_card2, hB3] at h5
      omega
    by_cases hB5 : B.card = 5
    · obtain ⟨b, hbinj, hbimg, hbedge, hbnedge⟩ :=
        exists_c5_of_crit3_card5 hB5 (fun x hx y hy => hdiam x (hBX hx) y (hBX hy)) hB_deg2 hcritB
      apply hnoKmC5
      refine ⟨A, b, hAX, by omega, hA_cl, hbinj,
        fun i => hBX (hbimg ▸ Finset.mem_image_of_mem b (Finset.mem_univ i)),
        hbedge, hbnedge,
        fun x hx i => hAB x hx (b i) (hbimg ▸ Finset.mem_image_of_mem b (Finset.mem_univ i))⟩
    -- Remaining: B.card = 4 or B.card = 6 -> 2-regular 3-critical impossible
    by_cases hB4 : B.card = 4
    · exact crit3_deg2_card_ne_four hB4 hB_deg2 hcritB
    · exact crit3_deg2_card_ne_six (by omega) hB_deg2 hcritB
  -- Now prove d = 4 by contradiction!
  by_contra hnotcol
  have hXnot : ¬ SubColorable X 5 := fun h => hnotcol ((subColorable_iff_ext (by omega)).mp h)
  rcases hind3 with ⟨a, haX, b, hbX, c, hcX, hab, hac, hbc, hdab, hdac, hdbc⟩
  let I : Finset (Space 4) := {a, b, c}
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
    have hu : u.1 = a ∨ u.1 = b ∨ u.1 = c := by
      have h := u.2; simp only [I, Finset.mem_insert, Finset.mem_singleton] at h; exact h
    have hv : v.1 = a ∨ v.1 = b ∨ v.1 = c := by
      have h := v.2; simp only [I, Finset.mem_insert, Finset.mem_singleton] at h; exact h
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
  let H : Finset (Space 4) := X \ I
  have hHcard : H.card = 8 := by
    dsimp only [H]
    have := Finset.card_sdiff_add_card_eq_card hIX; omega
  have hHnot : ¬ SubColorable H 4 := by
    intro hHcol
    have hU : H ∪ I = X := Finset.sdiff_union_of_subset hIX
    exact hXnot (subColorable_join hU hHcol hI_ind)
  obtain ⟨H0, hH0sub, hH0not, hH0crit⟩ := exists_minimal_noncolorable H 4 hHnot
  have hH0X : H0 ⊆ X := hH0sub.trans Finset.sdiff_subset
  have hH0card : H0.card ≤ 8 := (Finset.card_le_card hH0sub).trans (by omega)
  have hcritH0 : IsCrit H0 5 := ⟨by omega, hH0not, hH0crit⟩
  obtain ⟨A, B, hAne, hBne, hdisjAB, hUAB, hAB⟩ := hgallai 4 (by omega) 5 H0 (by omega) (by omega) hcritH0
  obtain ⟨kA, kB, hksum, hcritA, hcritB⟩ := crit_join_split hcritH0 hAne hBne hdisjAB hUAB hAB
  have hAX : A ⊆ X := (hUAB ▸ Finset.subset_union_left).trans hH0X
  have hBX : B ⊆ X := (hUAB ▸ Finset.subset_union_right).trans hH0X
  obtain ⟨dA, dB, rA2, rB2, φA, φB, hrA0, hrAle, hrB0, hrBle, hdim4, hφAn, hφAd, hφBn, hφBd⟩ :=
    spherical_orthogonal_join_geometry A B hr2_lt hAne hBne
      (fun x hx => hnorm x (hAX hx)) (fun y hy => hnorm y (hBX hy)) hAB
  have hkA_le : kA ≤ dA + 1 := by
    by_contra hgt
    have hcolA' := hcol_dim_le3 dA (by omega) rA2 (A.image φA) (by linarith)
      (fun z hz => by rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩; exact hφAn x hx)
      (fun z1 hz1 z2 hz2 => by
        rcases Finset.mem_image.mp hz1 with ⟨x1, hx1, rfl⟩
        rcases Finset.mem_image.mp hz2 with ⟨x2, hx2, rfl⟩
        rw [hφAd x1 hx1 x2 hx2]; exact hdiam x1 (hAX hx1) x2 (hAX hx2))
    exact hcritA.2.1 (subColorable_le (by omega) (subColorable_of_isom_image φA hφAd hcolA'))
  have hkB_le : kB ≤ dB + 1 := by
    by_contra hgt
    have hcolB' := hcol_dim_le3 dB (by omega) rB2 (B.image φB) (by linarith)
      (fun z hz => by rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩; exact hφBn x hx)
      (fun z1 hz1 z2 hz2 => by
        rcases Finset.mem_image.mp hz1 with ⟨x1, hx1, rfl⟩
        rcases Finset.mem_image.mp hz2 with ⟨x2, hx2, rfl⟩
        rw [hφBd x1 hx1 x2 hx2]; exact hdiam x1 (hBX hx1) x2 (hBX hx2))
    exact hcritB.2.1 (subColorable_le (by omega) (subColorable_of_isom_image φB hφBd hcolB'))
  have hcardAB : A.card + B.card ≤ 8 := by rw [← Finset.card_union_of_disjoint hdisjAB, hUAB]; exact hH0card
  -- Helper for the (0, 3) case (symmetric in A and B)
  have hkill_03 : ∀ (P Q : Finset (Space 4)),
      P ⊆ X → Q ⊆ X → P.Nonempty → Q.Nonempty → Disjoint P Q → P ∪ Q = H0 →
      (∀ p ∈ P, ∀ q ∈ Q, dist p q = 1) →
      IsCrit P 1 → IsCrit Q 4 → P.card = 1 →
      (∃ (rQ2 : ℝ) (φQ : Space 4 → Space 3), 0 ≤ rQ2 ∧ rQ2 < (1 : ℝ) / 2 ∧
        (∀ q ∈ Q, ‖φQ q‖ ^ 2 = rQ2) ∧ (∀ q1 ∈ Q, ∀ q2 ∈ Q, dist (φQ q1) (φQ q2) = dist q1 q2)) →
      False := by
    intro P Q hPX hQX hPne hQne hdisjPQ hUPQ hPQ hcritP hcritQ hPcard1 hQemb
    obtain ⟨u, huP_eq⟩ := Finset.card_eq_one.mp hPcard1
    have huP : u ∈ P := huP_eq ▸ Finset.mem_singleton_self u
    have huX : u ∈ X := hPX huP
    have hQcard_le7 : Q.card ≤ 7 := by
      have := Finset.card_union_of_disjoint hdisjPQ; rw [hUPQ, hPcard1] at this; omega
    by_cases hQ7 : Q.card = 7
    · -- H0 = H, so u is adjacent to all of Q = X \ (I ∪ {u}) -> X \ N(u) is an independent set!
      have hH0_eq : H0 = H := Finset.eq_of_subset_of_card_le hH0sub (by
        have := Finset.card_union_of_disjoint hdisjPQ; rw [hUPQ, hPcard1, hQ7] at this; omega)
      let Nu : Finset (Space 4) := X.filter (fun y => dist u y = 1)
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
            rcases Finset.mem_union.mp (hUPQ.symm ▸ hzH0) with hzP | hzQ
            · exact hzu (Finset.mem_singleton.mp (huP_eq ▸ hzP))
            · exact hznot (Finset.mem_filter.mpr ⟨hzX, hPQ u huP z hzQ⟩)
      have hRest_ind : SubColorable (X \ Nu) 1 := by
        refine ⟨fun _ => ⟨0, by omega⟩, ?_⟩
        intro x y hd; exfalso
        have hx' := Finset.mem_insert.mp (hRest_sub x.2)
        have hy' := Finset.mem_insert.mp (hRest_sub y.2)
        rcases hx' with hxu | hxI <;> rcases hy' with hyu | hyI
        · rw [hxu, hyu] at hd; simp at hd
        · rw [hxu] at hd
          exact (Finset.mem_sdiff.mp y.2).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp y.2).1, hd⟩)
        · rw [hyu, dist_comm] at hd
          exact (Finset.mem_sdiff.mp x.2).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp x.2).1, hd⟩)
        · rcases hI_ind with ⟨cI, hcI⟩
          have hne := hcI ⟨x.1, hxI⟩ ⟨y.1, hyI⟩ hd
          have := (cI ⟨x.1, hxI⟩).2; have := (cI ⟨y.1, hyI⟩).2
          exact hne (Fin.ext (by omega))
      obtain ⟨rN2, φN, hrN_lt, hφNn, hφNd⟩ :=
        neighborhood_sphere_embed (by omega) (by linarith) hr2_lt huX hnorm
      have hNu_col' : SubColorable (Nu.image φN) 4 :=
        hcol_dim_le3 3 (by omega) rN2 (Nu.image φN) hrN_lt
          (fun z hz => by rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩; exact hφNn y hy)
          (fun z1 hz1 z2 hz2 => by
            rcases Finset.mem_image.mp hz1 with ⟨y1, hy1, rfl⟩
            rcases Finset.mem_image.mp hz2 with ⟨y2, hy2, rfl⟩
            rw [hφNd y1 hy1 y2 hy2]
            exact hdiam y1 (Finset.mem_filter.mp hy1).1 y2 (Finset.mem_filter.mp hy2).1)
      have hNu_col : SubColorable Nu 4 := subColorable_of_isom_image φN hφNd hNu_col'
      have hU : Nu ∪ (X \ Nu) = X := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
      exact hXnot (subColorable_join hU hNu_col hRest_ind)
    · -- Q.card <= 6 = 2*4 - 2 -> Gallai splits Q = Q1 * Q2!
      have hQle6 : Q.card ≤ 6 := by omega
      obtain ⟨Q1, Q2, hQ1ne, hQ2ne, hdisjQ, hUQ, hQ12⟩ := hgallai 4 (by omega) 4 Q (by omega) (by omega) hcritQ
      obtain ⟨k1, k2, hk12, hcritQ1, hcritQ2⟩ := crit_join_split hcritQ hQ1ne hQ2ne hdisjQ hUQ hQ12
      rcases hQemb with ⟨rQ2, φQ, _, hrQ_lt, hφQn, hφQd⟩
      have hφQ_inj : Set.InjOn φQ (Q : Set (Space 4)) := fun x hx y hy hxy =>
        dist_eq_zero.mp (by rw [← hφQd x hx y hy, hxy, dist_self])
      have hQ1sub : Q1 ⊆ Q := hUQ ▸ Finset.subset_union_left
      have hQ2sub : Q2 ⊆ Q := hUQ ▸ Finset.subset_union_right
      obtain ⟨d1, d2, r12, r22, ψ1, ψ2, hr10, hr1le, hr20, hr2le, hdim3, hψ1n, hψ1d, hψ2n, hψ2d⟩ :=
        spherical_orthogonal_join_geometry (Q1.image φQ) (Q2.image φQ) hrQ_lt
          (hQ1ne.image φQ) (hQ2ne.image φQ)
          (fun z hz => by rcases Finset.mem_image.mp hz with ⟨q, hq, rfl⟩; exact hφQn q (hQ1sub hq))
          (fun z hz => by rcases Finset.mem_image.mp hz with ⟨q, hq, rfl⟩; exact hφQn q (hQ2sub hq))
          (fun z1 hz1 z2 hz2 => by
            rcases Finset.mem_image.mp hz1 with ⟨q1, hq1, rfl⟩
            rcases Finset.mem_image.mp hz2 with ⟨q2, hq2, rfl⟩
            rw [hφQd q1 (hQ1sub hq1) q2 (hQ2sub hq2)]; exact hQ12 q1 hq1 q2 hq2)
      have hk1_le : k1 ≤ d1 + 1 := by
        by_contra hgt
        have hcol1 := hcol_dim_le3 d1 (by omega) r12 ((Q1.image φQ).image ψ1) (by linarith)
          (fun z hz => by rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩; exact hψ1n w hw)
          (fun z1 hz1 z2 hz2 => by
            rcases Finset.mem_image.mp hz1 with ⟨w1, hw1, rfl⟩
            rcases Finset.mem_image.mp hz2 with ⟨w2, hw2, rfl⟩
            rw [hψ1d w1 hw1 w2 hw2]
            rcases Finset.mem_image.mp hw1 with ⟨q1, hq1, rfl⟩
            rcases Finset.mem_image.mp hw2 with ⟨q2, hq2, rfl⟩
            rw [hφQd q1 (hQ1sub hq1) q2 (hQ1sub hq2)]
            exact hdiam q1 (hQX (hQ1sub hq1)) q2 (hQX (hQ1sub hq2)))
        have hcol1' := subColorable_of_isom_image ψ1 hψ1d hcol1
        have hcol1'' := subColorable_of_isom_image φQ (fun x hx y hy => hφQd x (hQ1sub hx) y (hQ1sub hy)) hcol1'
        exact hcritQ1.2.1 (subColorable_le (by omega) hcol1'')
      have hk2_le : k2 ≤ d2 + 1 := by
        by_contra hgt
        have hcol2 := hcol_dim_le3 d2 (by omega) r22 ((Q2.image φQ).image ψ2) (by linarith)
          (fun z hz => by rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩; exact hψ2n w hw)
          (fun z1 hz1 z2 hz2 => by
            rcases Finset.mem_image.mp hz1 with ⟨w1, hw1, rfl⟩
            rcases Finset.mem_image.mp hz2 with ⟨w2, hw2, rfl⟩
            rw [hψ2d w1 hw1 w2 hw2]
            rcases Finset.mem_image.mp hw1 with ⟨q1, hq1, rfl⟩
            rcases Finset.mem_image.mp hw2 with ⟨q2, hq2, rfl⟩
            rw [hφQd q1 (hQ2sub hq1) q2 (hQ2sub hq2)]
            exact hdiam q1 (hQX (hQ2sub hq1)) q2 (hQX (hQ2sub hq2)))
        have hcol2' := subColorable_of_isom_image ψ2 hψ2d hcol2
        have hcol2'' := subColorable_of_isom_image φQ (fun x hx y hy => hφQd x (hQ2sub hx) y (hQ2sub hy)) hcol2'
        exact hcritQ2.2.1 (subColorable_le (by omega) hcol2'')
      -- So d1 + d2 = 2, k1 = d1 + 1, k2 = d2 + 1 -> (d1, d2) ∈ {(0, 2), (1, 1), (2, 0)}
      -- Helper for (0, 2) / (2, 0): merge the K_1 with P={u} to get K_2 * B' and call hkill_12!
      have hmerge : ∀ (R S : Finset (Space 4)) (rS2 : ℝ) (ψS : Space 4 → Space 2),
          R ⊆ Q → S ⊆ Q → R.Nonempty → Disjoint R S → R ∪ S = Q →
          (∀ x ∈ R, ∀ y ∈ S, dist x y = 1) →
          IsCrit R 1 → IsCrit S 3 → R.card = 1 →
          0 ≤ rS2 → rS2 < (1 : ℝ) / 2 →
          (∀ s ∈ S, ‖ψS s‖ ^ 2 = rS2) →
          (∀ s1 ∈ S, ∀ s2 ∈ S, dist (ψS s1) (ψS s2) = dist s1 s2) →
          False := by
        intro R S rS2 ψS hRQ hSQ hRne hdisjRS hURS hRS hcritR hcritS hRcard1 hrS0 hrSlt hψSn hψSd
        obtain ⟨u', hu'R_eq⟩ := Finset.card_eq_one.mp hRcard1
        have hu'R : u' ∈ R := hu'R_eq ▸ Finset.mem_singleton_self u'
        have hu'Q : u' ∈ Q := hRQ hu'R
        have huu' : u ≠ u' := fun h => Finset.disjoint_left.mp hdisjPQ huP (h ▸ hu'Q)
        have hduu' : dist u u' = 1 := hPQ u huP u' hu'Q
        let PR : Finset (Space 4) := P ∪ R
        have hPR_eq : PR = {u, u'} := by simp [PR, huP_eq, hu'R_eq]
        have hPR_card : PR.card = 2 := by rw [hPR_eq, Finset.card_pair huu']
        have hdisj_PR_S : Disjoint PR S := Finset.disjoint_union_left.mpr
          ⟨hdisjPQ.mono_right hSQ, hdisjRS⟩
        have hPR_S_join : ∀ x ∈ PR, ∀ y ∈ S, dist x y = 1 := by
          intro x hx y hy
          rcases Finset.mem_union.mp hx with hxP | hxR
          · exact hPQ x hxP y (hSQ hy)
          · exact hRS x hxR y hy
        have hPR_crit : IsCrit PR 2 := by
          refine ⟨by omega, ?_, ?_⟩
          · rintro ⟨c, hc⟩
            have hne := hc ⟨u, hPR_eq ▸ by simp⟩ ⟨u', hPR_eq ▸ by simp⟩ hduu'
            have := (c ⟨u, hPR_eq ▸ by simp⟩).2; have := (c ⟨u', hPR_eq ▸ by simp⟩).2
            exact hne (Fin.ext (by omega))
          · intro T hTss
            have hTle : T.card ≤ 1 := by have := Finset.card_lt_card hTss; omega
            exact subColorable_of_card_le hTle
        let φPR : Space 4 → Space 1 := fun x =>
          (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => if x = u then (1 : ℝ) / 2 else -((1 : ℝ) / 2))
        have hPR_emb : ∃ (rA2 : ℝ) (φA : Space 4 → Space 1), 0 ≤ rA2 ∧ rA2 < (1 : ℝ) / 2 ∧
            (∀ a ∈ PR, ‖φA a‖ ^ 2 = rA2) ∧ (∀ a1 ∈ PR, ∀ a2 ∈ PR, dist (φA a1) (φA a2) = dist a1 a2) := by
          refine ⟨(1 : ℝ) / 4, φPR, by norm_num, by norm_num, ?_, ?_⟩
          · intro a ha; rw [space1_norm_sq]; simp only [φPR, euclid_symm_apply]; split_ifs <;> norm_num
          · intro a1 ha1 a2 ha2
            have h1 : a1 = u ∨ a1 = u' := by simpa [hPR_eq] using ha1
            have h2 : a2 = u ∨ a2 = u' := by simpa [hPR_eq] using ha2
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
            · rw [h1, h2]; simp
            · rw [h1, h2, hduu', dist_eq_norm]
              have hsq : ‖φPR u - φPR u'‖ ^ 2 = 1 := by
                rw [space1_norm_sq]; simp [φPR, huu'.symm]; norm_num
              nlinarith [norm_nonneg (φPR u - φPR u')]
            · rw [h1, h2, dist_comm u' u, hduu', dist_eq_norm]
              have hsq : ‖φPR u' - φPR u‖ ^ 2 = 1 := by
                rw [space1_norm_sq]; simp [φPR, huu'.symm]; norm_num
              nlinarith [norm_nonneg (φPR u' - φPR u)]
            · rw [h1, h2]; simp
        have hPR_S_card : PR.card + S.card ≤ 8 := by
          have := Finset.card_union_of_disjoint hdisjRS; rw [hURS, hRcard1] at this; omega
        exact hkill_12 PR S (Finset.union_subset hPX (hRQ.trans hQX)) (hSQ.trans hQX)
          hdisj_PR_S hPR_S_card hPR_S_join hPR_crit hcritS hPR_emb
          ⟨rS2, ψS, hrS0, hrSlt, hψSn, hψSd⟩
      by_cases hd1_0 : d1 = 0
      · subst hd1_0
        have hd2_2 : d2 = 2 := by omega
        subst hd2_2
        have hk1_1 : k1 = 1 := by have := hcritQ1.1; omega
        have hk2_3 : k2 = 3 := by omega
        subst hk1_1; subst hk2_3
        have hQ1_card1 : Q1.card = 1 := by
          have hge1 : 1 ≤ Q1.card := crit_card_ge hcritQ1
          have hle1 : Q1.card ≤ 1 := by
            have h1 := Finset.card_le_univ ((Q1.image φQ).image ψ1)
            have hc1 : Fintype.card (Space 0) = 1 := Fintype.card_unique
            have hψ1_inj : Set.InjOn ψ1 ((Q1.image φQ) : Set (Space 3)) := fun x hx y hy hxy =>
              dist_eq_zero.mp (by rw [← hψ1d x hx y hy, hxy, dist_self])
            rw [Finset.card_image_of_injOn hψ1_inj, Finset.card_image_of_injOn (hφQ_inj.mono hQ1sub)] at h1
            omega
          omega
        exact hmerge Q1 Q2 r22 (fun x => ψ2 (φQ x)) hQ1sub hQ2sub hQ1ne hdisjQ hUQ hQ12
          hcritQ1 hcritQ2 hQ1_card1 hr20 (by linarith)
          (fun s hs => hψ2n (φQ s) (Finset.mem_image_of_mem φQ hs))
          (fun s1 hs1 s2 hs2 => by
            rw [hψ2d (φQ s1) (Finset.mem_image_of_mem φQ hs1) (φQ s2) (Finset.mem_image_of_mem φQ hs2),
              hφQd s1 (hQ2sub hs1) s2 (hQ2sub hs2)])
      by_cases hd2_0 : d2 = 0
      · subst hd2_0
        have hd1_2 : d1 = 2 := by omega
        subst hd1_2
        have hk2_1 : k2 = 1 := by have := hcritQ2.1; omega
        have hk1_3 : k1 = 3 := by omega
        subst hk2_1; subst hk1_3
        have hQ2_card1 : Q2.card = 1 := by
          have hge1 : 1 ≤ Q2.card := crit_card_ge hcritQ2
          have hle1 : Q2.card ≤ 1 := by
            have h1 := Finset.card_le_univ ((Q2.image φQ).image ψ2)
            have hc1 : Fintype.card (Space 0) = 1 := Fintype.card_unique
            have hψ2_inj : Set.InjOn ψ2 ((Q2.image φQ) : Set (Space 3)) := fun x hx y hy hxy =>
              dist_eq_zero.mp (by rw [← hψ2d x hx y hy, hxy, dist_self])
            rw [Finset.card_image_of_injOn hψ2_inj, Finset.card_image_of_injOn (hφQ_inj.mono hQ2sub)] at h1
            omega
          omega
        exact hmerge Q2 Q1 r12 (fun x => ψ1 (φQ x)) hQ2sub hQ1sub hQ2ne hdisjQ.symm
          (by rw [Finset.union_comm]; exact hUQ) (fun x hx y hy => by rw [dist_comm]; exact hQ12 y hy x hx)
          hcritQ2 hcritQ1 hQ2_card1 hr10 (by linarith)
          (fun s hs => hψ1n (φQ s) (Finset.mem_image_of_mem φQ hs))
          (fun s1 hs1 s2 hs2 => by
            rw [hψ1d (φQ s1) (Finset.mem_image_of_mem φQ hs1) (φQ s2) (Finset.mem_image_of_mem φQ hs2),
              hφQd s1 (hQ1sub hs1) s2 (hQ1sub hs2)])
      · -- Remaining: d1 = 1, d2 = 1 -> Q1 = K_2, Q2 = K_2 -> P ∪ Q1 ∪ Q2 = K_5, contradicting hclique!
        have hd1_1 : d1 = 1 := by omega
        have hd2_1 : d2 = 1 := by omega
        subst hd1_1; subst hd2_1
        have hk1_2 : k1 = 2 := by omega
        have hk2_2 : k2 = 2 := by omega
        subst hk1_2; subst hk2_2
        have hQ1_card2 : Q1.card = 2 := by
          have hge := crit_card_ge hcritQ1
          have hψ1_inj : Set.InjOn ψ1 ((Q1.image φQ) : Set (Space 3)) := fun x hx y hy hxy =>
            dist_eq_zero.mp (by rw [← hψ1d x hx y hy, hxy, dist_self])
          have hle := sphere1_card_le_two (X := (Q1.image φQ).image ψ1)
            (fun z hz => by rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩; exact hψ1n w hw)
          rw [Finset.card_image_of_injOn hψ1_inj, Finset.card_image_of_injOn (hφQ_inj.mono hQ1sub)] at hle
          omega
        have hQ2_card2 : Q2.card = 2 := by
          have hge := crit_card_ge hcritQ2
          have hψ2_inj : Set.InjOn ψ2 ((Q2.image φQ) : Set (Space 3)) := fun x hx y hy hxy =>
            dist_eq_zero.mp (by rw [← hψ2d x hx y hy, hxy, dist_self])
          have hle := sphere1_card_le_two (X := (Q2.image φQ).image ψ2)
            (fun z hz => by rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩; exact hψ2n w hw)
          rw [Finset.card_image_of_injOn hψ2_inj, Finset.card_image_of_injOn (hφQ_inj.mono hQ2sub)] at hle
          omega
        have hcrit2_cl : ∀ (T : Finset (Space 4)), IsCrit T 2 → T.card = 2 →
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
        have hH0_cl : ∀ x ∈ H0, ∀ y ∈ H0, x ≠ y → dist x y = 1 := by
          intro x hx y hy hxy
          rcases Finset.mem_union.mp (hUPQ.symm ▸ hx) with hxP | hxQ <;>
          rcases Finset.mem_union.mp (hUPQ.symm ▸ hy) with hyP | hyQ
          · exact False.elim (hxy ((Finset.mem_singleton.mp (huP_eq ▸ hxP)).trans
              (Finset.mem_singleton.mp (huP_eq ▸ hyP)).symm))
          · exact hPQ x hxP y hyQ
          · rw [dist_comm]; exact hPQ y hyP x hxQ
          · rcases Finset.mem_union.mp (hUQ.symm ▸ hxQ) with hx1 | hx2 <;>
            rcases Finset.mem_union.mp (hUQ.symm ▸ hyQ) with hy1 | hy2
            · exact hcrit2_cl Q1 hcritQ1 hQ1_card2 x hx1 y hy1 hxy
            · exact hQ12 x hx1 y hy2
            · rw [dist_comm]; exact hQ12 y hy1 x hx2
            · exact hcrit2_cl Q2 hcritQ2 hQ2_card2 x hx2 y hy2 hxy
        have hH0_c5 : H0.card = 5 := by
          rw [← hUPQ, Finset.card_union_of_disjoint hdisjPQ, hPcard1, ← hUQ,
            Finset.card_union_of_disjoint hdisjQ, hQ1_card2, hQ2_card2]
        have hle4 := hclique H0 hH0X hH0_cl
        omega
  -- Dispatch on (dA, dB) ∈ {(0, 3), (3, 0), (1, 2), (2, 1)}
  by_cases hdA0 : dA = 0
  · subst hdA0
    have hdB3 : dB = 3 := by omega
    subst hdB3
    have hkA1 : kA = 1 := by have := hcritA.1; omega
    have hkB4 : kB = 4 := by omega
    subst hkA1; subst hkB4
    have hA_card1 : A.card = 1 := by
      have hge1 := crit_card_ge hcritA
      have hφA_inj : Set.InjOn φA (A : Set (Space 4)) := fun x hx y hy hxy =>
        dist_eq_zero.mp (by rw [← hφAd x hx y hy, hxy, dist_self])
      have hle1 : A.card ≤ 1 := by
        have h1 := Finset.card_le_univ (A.image φA)
        have hc1 : Fintype.card (Space 0) = 1 := Fintype.card_unique
        rw [Finset.card_image_of_injOn hφA_inj] at h1; omega
      omega
    exact hkill_03 A B hAX hBX hAne hBne hdisjAB hUAB hAB hcritA hcritB hA_card1
      ⟨rB2, φB, hrB0, by linarith, hφBn, hφBd⟩
  by_cases hdB0 : dB = 0
  · subst hdB0
    have hdA3 : dA = 3 := by omega
    subst hdA3
    have hkB1 : kB = 1 := by have := hcritB.1; omega
    have hkA4 : kA = 4 := by omega
    subst hkB1; subst hkA4
    have hB_card1 : B.card = 1 := by
      have hge1 := crit_card_ge hcritB
      have hφB_inj : Set.InjOn φB (B : Set (Space 4)) := fun x hx y hy hxy =>
        dist_eq_zero.mp (by rw [← hφBd x hx y hy, hxy, dist_self])
      have hle1 : B.card ≤ 1 := by
        have h1 := Finset.card_le_univ (B.image φB)
        have hc1 : Fintype.card (Space 0) = 1 := Fintype.card_unique
        rw [Finset.card_image_of_injOn hφB_inj] at h1; omega
      omega
    exact hkill_03 B A hBX hAX hBne hAne hdisjAB.symm (by rw [Finset.union_comm]; exact hUAB)
      (fun b hb a ha => by rw [dist_comm]; exact hAB a ha b hb) hcritB hcritA hB_card1
      ⟨rA2, φA, hrA0, by linarith, hφAn, hφAd⟩
  by_cases hdA1 : dA = 1
  · subst hdA1
    have hdB2 : dB = 2 := by omega
    subst hdB2
    have hkA2 : kA = 2 := by omega
    have hkB3 : kB = 3 := by omega
    subst hkA2; subst hkB3
    exact hkill_12 A B hAX hBX hdisjAB hcardAB hAB hcritA hcritB
      ⟨rA2, φA, hrA0, by linarith, hφAn, hφAd⟩
      ⟨rB2, φB, hrB0, by linarith, hφBn, hφBd⟩
  · have hdA2 : dA = 2 := by omega
    have hdB1 : dB = 1 := by omega
    subst hdA2; subst hdB1
    have hkA3 : kA = 3 := by omega
    have hkB2 : kB = 2 := by omega
    subst hkA3; subst hkB2
    exact hkill_12 B A hBX hAX hdisjAB.symm (by omega)
      (fun b hb a ha => by rw [dist_comm]; exact hAB a ha b hb) hcritB hcritA
      ⟨rB2, φB, hrB0, by linarith, hφBn, hφBd⟩
      ⟨rA2, φA, hrA0, by linarith, hφAn, hφAd⟩

end OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1
