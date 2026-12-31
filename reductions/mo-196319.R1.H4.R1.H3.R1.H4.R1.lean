import OMAReductions.R_mo_196319_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of mo-196319.R1.H4.R1.H3.R1.H4 (11-vertex-critical unit-diameter sets in
9-dimensional Euclidean space with at least 14 points) into four standalone components:
- H1: Geometric 7-clique join lemma in 9-dimensional Euclidean space (every unit-diameter
  set containing a unit 7-clique joined to all remaining points is 10-colorable, since the
  remaining points lie on a sphere of squared radius 4/7 in a 3-dimensional orthogonal
  complement, forcing a straight-line thrackle with chromatic number at most 3).
- H2: Gallai decomposition theorem for k-vertex-critical unit-distance graphs on at most
  2k - 2 vertices (complement is disconnected, i.e. nontrivial graph join).
- H3: Geometric join case for 15 to 20 vertices (every 11-vertex-critical unit-diameter
  set on 15 to 20 points with no 7-clique join that splits as a nontrivial unit-distance
  join is 10-colorable).
- H4: Residual large-cardinality case with at least 21 points and no 7-clique join.
-/

namespace OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1

open Metric Finset OMA.S_mo_196319
open scoped RealInnerProductSpace Classical

private def SubColorable (F : Finset (Space 9)) (k : ℕ) : Prop :=
  ∃ c : F → Fin k, ∀ x y : F, dist x.1 y.1 = 1 → c x ≠ c y

private def IsCrit (F : Finset (Space 9)) (k : ℕ) : Prop :=
  1 ≤ k ∧ ¬ SubColorable F (k - 1) ∧ ∀ F' ⊂ F, SubColorable F' (k - 1)

private def GallaiProp : Prop :=
  ∀ (k : ℕ) (F : Finset (Space 9)),
    2 ≤ k →
    F.card ≤ 2 * k - 2 →
    (¬ ∃ c : Space 9 → Fin (k - 1), ∀ x ∈ F, ∀ y ∈ F, dist x y = 1 → c x ≠ c y) →
    (∀ F' ⊂ F, ∃ c : Space 9 → Fin (k - 1), ∀ x ∈ F', ∀ y ∈ F', dist x y = 1 → c x ≠ c y) →
    ∃ A B : Finset (Space 9),
      A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = F ∧
      ∀ a ∈ A, ∀ b ∈ B, dist a b = 1

private lemma subColorable_iff_ext {F : Finset (Space 9)} {k : ℕ} (hk : 1 ≤ k) :
    SubColorable F k ↔ ∃ c : Space 9 → Fin k, ∀ x ∈ F, ∀ y ∈ F, dist x y = 1 → c x ≠ c y := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun x => if hx : x ∈ F then c ⟨x, hx⟩ else ⟨0, by omega⟩, ?_⟩
    intro x hx y hy hd
    simp only [dif_pos hx, dif_pos hy]
    exact hc ⟨x, hx⟩ ⟨y, hy⟩ hd
  · rintro ⟨c, hc⟩
    exact ⟨fun x => c x.1, fun x y hd => hc x.1 x.2 y.1 y.2 hd⟩

private lemma subColorable_zero_iff (F : Finset (Space 9)) :
    SubColorable F 0 ↔ F = ∅ := by
  constructor
  · rintro ⟨c, _⟩
    by_contra hne
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    exact Fin.elim0 (c ⟨x, hx⟩)
  · rintro rfl
    exact ⟨fun x => False.elim (Finset.notMem_empty x.1 x.2), fun x => False.elim (Finset.notMem_empty x.1 x.2)⟩

private lemma subColorable_le {F : Finset (Space 9)} {m n : ℕ}
    (hmn : m ≤ n) (h : SubColorable F m) : SubColorable F n := by
  rcases h with ⟨c, hc⟩
  refine ⟨fun x => ⟨(c x).1, lt_of_lt_of_le (c x).2 hmn⟩, ?_⟩
  intro x y hd heq
  exact hc x y hd (Fin.ext (Fin.mk.inj heq))

private lemma subColorable_of_card_le {F : Finset (Space 9)} {k : ℕ}
    (hk : F.card ≤ k) : SubColorable F k := by
  let e : F ≃ Fin F.card := F.equivFin
  refine ⟨fun x => ⟨(e x).1, lt_of_lt_of_le (e x).2 hk⟩, ?_⟩
  intro x y hd heq
  have hne : x ≠ y := by
    intro h
    rw [h] at hd
    simp at hd
  exact hne (e.injective (Fin.ext (Fin.mk.inj heq)))

private lemma subColorable_join {A B F : Finset (Space 9)} {kA kB : ℕ}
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

private lemma subColorable_of_image_card {F : Finset (Space 9)} {k : ℕ}
    (c : F → Fin k) (hc : ∀ x y : F, dist x.1 y.1 = 1 → c x ≠ c y) :
    SubColorable F (Finset.univ.image c).card := by
  let S : Finset (Fin k) := Finset.univ.image c
  let e : S ≃ Fin S.card := S.equivFin
  refine ⟨fun x => e ⟨c x, Finset.mem_image_of_mem c (Finset.mem_univ x)⟩, ?_⟩
  intro x y hd heq
  have hsub := e.injective heq
  exact hc x y hd (congrArg Subtype.val hsub)

private lemma crit_join_split {F A B : Finset (Space 9)} {k : ℕ}
    (hF : IsCrit F k) (hA_ne : A.Nonempty) (hB_ne : B.Nonempty)
    (hdisj : Disjoint A B) (hU : A ∪ B = F) (hjoin : ∀ a ∈ A, ∀ b ∈ B, dist a b = 1) :
    ∃ kA kB : ℕ, kA + kB = k ∧ IsCrit A kA ∧ IsCrit B kB := by
  have hA_ex : ∃ m, SubColorable A m := ⟨A.card, subColorable_of_card_le le_rfl⟩
  have hB_ex : ∃ m, SubColorable B m := ⟨B.card, subColorable_of_card_le le_rfl⟩
  let kA := Nat.find hA_ex
  let kB := Nat.find hB_ex
  have hkA_col : SubColorable A kA := Nat.find_spec hA_ex
  have hkB_col : SubColorable B kB := Nat.find_spec hB_ex
  have hkA_min : ∀ m < kA, ¬ SubColorable A m := fun m hm => Nat.find_min hA_ex hm
  have hkB_min : ∀ m < kB, ¬ SubColorable B m := fun m hm => Nat.find_min hB_ex hm
  have hkA_pos : 1 ≤ kA := by
    by_contra h0
    have hz : kA = 0 := by omega
    rw [hz, subColorable_zero_iff] at hkA_col
    exact hA_ne.ne_empty hkA_col
  have hkB_pos : 1 ≤ kB := by
    by_contra h0
    have hz : kB = 0 := by omega
    rw [hz, subColorable_zero_iff] at hkB_col
    exact hB_ne.ne_empty hkB_col
  have hsum_ge : k ≤ kA + kB := by
    by_contra hlt
    have hle : kA + kB ≤ k - 1 := by omega
    exact hF.2.1 (subColorable_le hle (subColorable_join hU hkA_col hkB_col))
  have hsplit_col : ∀ A' ⊆ A, ∀ B' ⊆ B, SubColorable (A' ∪ B') (k - 1) →
      ∃ mA mB : ℕ, mA + mB ≤ k - 1 ∧ SubColorable A' mA ∧ SubColorable B' mB := by
    intro A' hA' B' hB' ⟨c, hc⟩
    let cA : A' → Fin (k - 1) := fun x => c ⟨x.1, Finset.mem_union_left B' x.2⟩
    let cB : B' → Fin (k - 1) := fun y => c ⟨y.1, Finset.mem_union_right A' y.2⟩
    have hcA : ∀ x y : A', dist x.1 y.1 = 1 → cA x ≠ cA y :=
      fun x y hd => hc ⟨x.1, Finset.mem_union_left B' x.2⟩ ⟨y.1, Finset.mem_union_left B' y.2⟩ hd
    have hcB : ∀ x y : B', dist x.1 y.1 = 1 → cB x ≠ cB y :=
      fun x y hd => hc ⟨x.1, Finset.mem_union_right A' x.2⟩ ⟨y.1, Finset.mem_union_right A' y.2⟩ hd
    let SA : Finset (Fin (k - 1)) := Finset.univ.image cA
    let SB : Finset (Fin (k - 1)) := Finset.univ.image cB
    have hdisjS : Disjoint SA SB := by
      rw [Finset.disjoint_left]
      intro col hcolA hcolB
      rcases Finset.mem_image.mp hcolA with ⟨x, -, rfl⟩
      rcases Finset.mem_image.mp hcolB with ⟨y, -, heq⟩
      exact hc ⟨x.1, Finset.mem_union_left B' x.2⟩ ⟨y.1, Finset.mem_union_right A' y.2⟩
        (hjoin x.1 (hA' x.2) y.1 (hB' y.2)) heq.symm
    have hcard_le : SA.card + SB.card ≤ k - 1 := by
      calc
        SA.card + SB.card = (SA ∪ SB).card := (Finset.card_union_of_disjoint hdisjS).symm
        _ ≤ (Finset.univ : Finset (Fin (k - 1))).card := Finset.card_le_univ _
        _ = k - 1 := by simp
    exact ⟨SA.card, SB.card, hcard_le, subColorable_of_image_card cA hcA, subColorable_of_image_card cB hcB⟩
  have hsum_le : kA + kB ≤ k := by
    obtain ⟨a0, ha0⟩ := hA_ne
    have hss : (A.erase a0) ∪ B ⊂ F := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · rw [← hU]
        exact Finset.union_subset_union_left (Finset.erase_subset a0 A)
      · intro heq
        have hmem : a0 ∈ (A.erase a0) ∪ B := heq.symm ▸ (hU ▸ Finset.mem_union_left B ha0)
        rcases Finset.mem_union.mp hmem with h1 | h2
        · exact (Finset.mem_erase.mp h1).1 rfl
        · exact Finset.disjoint_left.mp hdisj ha0 h2
    obtain ⟨mA, mB, hle, hA'col, hBcol⟩ := hsplit_col (A.erase a0) (Finset.erase_subset a0 A) B Subset.rfl (hF.2.2 _ hss)
    have hmB : kB ≤ mB := by
      by_contra hlt
      exact hkB_min mB (by omega) hBcol
    have hAcol_plus : SubColorable A (mA + 1) := by
      have hU' : A.erase a0 ∪ {a0} = A := by
        ext z
        simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro (⟨_, hz⟩ | rfl)
          · exact hz
          · exact ha0
        · intro hz
          by_cases hza : z = a0
          · exact Or.inr hza
          · exact Or.inl ⟨hza, hz⟩
      exact subColorable_join hU' hA'col (subColorable_of_card_le (by simp))
    have hmA : kA ≤ mA + 1 := by
      by_contra hlt
      exact hkA_min (mA + 1) (by omega) hAcol_plus
    omega
  have hsum_eq : kA + kB = k := le_antisymm hsum_le hsum_ge
  refine ⟨kA, kB, hsum_eq, ?_, ?_⟩
  · refine ⟨hkA_pos, hkA_min (kA - 1) (by omega), ?_⟩
    intro A' hA'ss
    have hss : A' ∪ B ⊂ F := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨hU ▸ Finset.union_subset_union_left hA'ss.subset, ?_⟩
      intro heq
      obtain ⟨x, hxA, hxA'⟩ := Finset.exists_of_ssubset hA'ss
      have hmem : x ∈ A' ∪ B := heq.symm ▸ (hU ▸ Finset.mem_union_left B hxA)
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact hxA' h1
      · exact Finset.disjoint_left.mp hdisj hxA h2
    obtain ⟨mA, mB, hle, hA'col, hBcol⟩ := hsplit_col A' hA'ss.subset B Subset.rfl (hF.2.2 _ hss)
    have hmB : kB ≤ mB := by
      by_contra hlt
      exact hkB_min mB (by omega) hBcol
    exact subColorable_le (by omega) hA'col
  · refine ⟨hkB_pos, hkB_min (kB - 1) (by omega), ?_⟩
    intro B' hB'ss
    have hss : A ∪ B' ⊂ F := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨hU ▸ Finset.union_subset_union_right hB'ss.subset, ?_⟩
      intro heq
      obtain ⟨x, hxB, hxB'⟩ := Finset.exists_of_ssubset hB'ss
      have hmem : x ∈ A ∪ B' := heq.symm ▸ (hU ▸ Finset.mem_union_right A hxB)
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact Finset.disjoint_left.mp hdisj h1 hxB
      · exact hxB' h2
    obtain ⟨mA, mB, hle, hAcol, hB'col⟩ := hsplit_col A Subset.rfl B' hB'ss.subset (hF.2.2 _ hss)
    have hmA : kA ≤ mA := by
      by_contra hlt
      exact hkA_min mA (by omega) hAcol
    exact subColorable_le (by omega) hB'col

private lemma crit_card_ge {F : Finset (Space 9)} {k : ℕ} (hF : IsCrit F k) :
    k ≤ F.card := by
  by_contra hlt
  exact hF.2.1 (subColorable_of_card_le (by omega))

private lemma crit_card_eq_clique {F : Finset (Space 9)} {k : ℕ}
    (hF : IsCrit F k) (hcard : F.card = k) :
    ∀ x ∈ F, ∀ y ∈ F, x ≠ y → dist x y = 1 := by
  intro x hx y hy hxy
  by_contra hnd
  have hcard' : (F.erase x).card = k - 1 := by
    rw [Finset.card_erase_of_mem hx, hcard]
  have hy' : y ∈ F.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
  let e : ↥(F.erase x) ≃ Fin (k - 1) := (F.erase x).equivFin.trans (finCongr hcard')
  apply hF.2.1
  refine ⟨fun z => if hz : z.1 = x then e ⟨y, hy'⟩ else e ⟨z.1, Finset.mem_erase.mpr ⟨hz, z.2⟩⟩, ?_⟩
  intro u v hd heq
  by_cases hux : u.1 = x
  · by_cases hvx : v.1 = x
    · rw [hux, hvx] at hd; simp at hd
    · simp only [dif_pos hux, dif_neg hvx] at heq
      have hv_eq : y = v.1 := congrArg Subtype.val (e.injective heq)
      rw [hux, ← hv_eq] at hd
      exact hnd hd
  · by_cases hvx : v.1 = x
    · simp only [dif_neg hux, dif_pos hvx] at heq
      have hu_eq : u.1 = y := congrArg Subtype.val (e.injective heq)
      rw [hu_eq, hvx, dist_comm] at hd
      exact hnd hd
    · simp only [dif_neg hux, dif_neg hvx] at heq
      have huv : u.1 = v.1 := congrArg (Subtype.val : ↥(F.erase x) → Space 9) (e.injective heq)
      rw [huv] at hd
      simp at hd

private lemma crit_one_card {F : Finset (Space 9)} (hF : IsCrit F 1) : F.card = 1 := by
  have hne : F.Nonempty := by
    by_contra hemp
    exact hF.2.1 ((subColorable_zero_iff F).mpr (Finset.not_nonempty_iff_eq_empty.mp hemp))
  obtain ⟨x, hx⟩ := hne
  have her : F.erase x = ∅ := (subColorable_zero_iff _).mp (hF.2.2 _ (Finset.erase_ssubset hx))
  have hcard := Finset.card_erase_of_mem hx
  rw [her, Finset.card_empty] at hcard
  have hpos : 0 < F.card := Finset.card_pos.mpr ⟨x, hx⟩
  omega

private lemma crit_two_card {F : Finset (Space 9)} (hF : IsCrit F 2) : F.card = 2 := by
  have hedge : ∃ x ∈ F, ∃ y ∈ F, dist x y = 1 := by
    by_contra hno
    push_neg at hno
    apply hF.2.1
    exact ⟨fun _ => ⟨0, by omega⟩, fun x y hd => False.elim (hno x.1 x.2 y.1 y.2 hd)⟩
  obtain ⟨x, hx, y, hy, hd⟩ := hedge
  have hxy : x ≠ y := by intro h; subst h; simp at hd
  have hsub : ({x, y} : Finset (Space 9)) ⊆ F := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hx
    · rw [Finset.mem_singleton.mp hz']; exact hy
  have hnot1 : ¬ SubColorable ({x, y} : Finset (Space 9)) 1 := by
    rintro ⟨c, hc⟩
    have h1 := hc ⟨x, Finset.mem_insert_self x {y}⟩ ⟨y, Finset.mem_insert_of_mem (Finset.mem_singleton_self y)⟩ hd
    exact h1 (Subsingleton.elim _ _)
  have heq : ({x, y} : Finset (Space 9)) = F := by
    by_contra hne
    exact hnot1 (hF.2.2 {x, y} (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩))
  rw [← heq, Finset.card_pair hxy]

private lemma crit_card_ne_succ (h2 : GallaiProp) :
    ∀ k : ℕ, ∀ F : Finset (Space 9), IsCrit F k → F.card ≠ k + 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro F hF hcard
    by_cases hk1 : k = 1
    · subst hk1; have := crit_one_card hF; omega
    by_cases hk2 : k = 2
    · subst hk2; have := crit_two_card hF; omega
    have hk3 : 3 ≤ k := by have := hF.1; omega
    have hnot : ¬ ∃ c : Space 9 → Fin (k - 1), ∀ x ∈ F, ∀ y ∈ F, dist x y = 1 → c x ≠ c y :=
      fun h => hF.2.1 ((subColorable_iff_ext (by omega)).mpr h)
    have hcrit : ∀ F' ⊂ F, ∃ c : Space 9 → Fin (k - 1), ∀ x ∈ F', ∀ y ∈ F', dist x y = 1 → c x ≠ c y :=
      fun F' hss => (subColorable_iff_ext (by omega)).mp (hF.2.2 F' hss)
    obtain ⟨A, B, hA_ne, hB_ne, hdisj, hU, hjoin⟩ := h2 k F (by omega) (by omega) hnot hcrit
    obtain ⟨kA, kB, hsum, hcritA, hcritB⟩ := crit_join_split hF hA_ne hB_ne hdisj hU hjoin
    have hgeA : kA ≤ A.card := crit_card_ge hcritA
    have hgeB : kB ≤ B.card := crit_card_ge hcritB
    have hcardAB : A.card + B.card = k + 1 := by
      rw [← Finset.card_union_of_disjoint hdisj, hU, hcard]
    have hkA_lt : kA < k := by have := hcritB.1; omega
    have hkB_lt : kB < k := by have := hcritA.1; omega
    by_cases hAeq : A.card = kA + 1
    · exact ih kA hkA_lt A hcritA hAeq
    · exact ih kB hkB_lt B hcritB (by omega)

private lemma not_two_colorable_triangle {a b c : Space 9}
    (hab : dist a b = 1) (hbc : dist b c = 1) (hca : dist c a = 1) :
    ¬ SubColorable ({a, b, c} : Finset (Space 9)) 2 := by
  rintro ⟨col, hcol⟩
  have ha : a ∈ ({a, b, c} : Finset (Space 9)) := by simp
  have hb : b ∈ ({a, b, c} : Finset (Space 9)) := by simp
  have hc : c ∈ ({a, b, c} : Finset (Space 9)) := by simp
  have n1 : (col ⟨a, ha⟩).1 ≠ (col ⟨b, hb⟩).1 := fun h => hcol ⟨a, ha⟩ ⟨b, hb⟩ hab (Fin.ext h)
  have n2 : (col ⟨b, hb⟩).1 ≠ (col ⟨c, hc⟩).1 := fun h => hcol ⟨b, hb⟩ ⟨c, hc⟩ hbc (Fin.ext h)
  have n3 : (col ⟨c, hc⟩).1 ≠ (col ⟨a, ha⟩).1 := fun h => hcol ⟨c, hc⟩ ⟨a, ha⟩ hca (Fin.ext h)
  have v1 := (col ⟨a, ha⟩).2
  have v2 := (col ⟨b, hb⟩).2
  have v3 := (col ⟨c, hc⟩).2
  omega

private lemma not_two_colorable_c5 {a b c d e : Space 9}
    (h1 : dist a b = 1) (h2 : dist b c = 1) (h3 : dist c d = 1)
    (h4 : dist d e = 1) (h5 : dist e a = 1) :
    ¬ SubColorable ({a, b, c, d, e} : Finset (Space 9)) 2 := by
  rintro ⟨col, hcol⟩
  have ha : a ∈ ({a, b, c, d, e} : Finset (Space 9)) := by simp
  have hb : b ∈ ({a, b, c, d, e} : Finset (Space 9)) := by simp
  have hc : c ∈ ({a, b, c, d, e} : Finset (Space 9)) := by simp
  have hd : d ∈ ({a, b, c, d, e} : Finset (Space 9)) := by simp
  have he : e ∈ ({a, b, c, d, e} : Finset (Space 9)) := by simp
  have n1 : (col ⟨a, ha⟩).1 ≠ (col ⟨b, hb⟩).1 := fun h => hcol ⟨a, ha⟩ ⟨b, hb⟩ h1 (Fin.ext h)
  have n2 : (col ⟨b, hb⟩).1 ≠ (col ⟨c, hc⟩).1 := fun h => hcol ⟨b, hb⟩ ⟨c, hc⟩ h2 (Fin.ext h)
  have n3 : (col ⟨c, hc⟩).1 ≠ (col ⟨d, hd⟩).1 := fun h => hcol ⟨c, hc⟩ ⟨d, hd⟩ h3 (Fin.ext h)
  have n4 : (col ⟨d, hd⟩).1 ≠ (col ⟨e, he⟩).1 := fun h => hcol ⟨d, hd⟩ ⟨e, he⟩ h4 (Fin.ext h)
  have n5 : (col ⟨e, he⟩).1 ≠ (col ⟨a, ha⟩).1 := fun h => hcol ⟨e, he⟩ ⟨a, ha⟩ h5 (Fin.ext h)
  have v1 := (col ⟨a, ha⟩).2
  have v2 := (col ⟨b, hb⟩).2
  have v3 := (col ⟨c, hc⟩).2
  have v4 := (col ⟨d, hd⟩).2
  have v5 := (col ⟨e, he⟩).2
  omega

private lemma crit_three_card_ne_six {F : Finset (Space 9)}
    (hF : IsCrit F 3) (hcard : F.card = 6) : False := by
  have hdeg : ∀ x ∈ F, 2 ≤ (F.filter (fun y => dist x y = 1)).card := by
    intro x hx
    by_contra hlt
    have hle1 : (F.filter (fun y => dist x y = 1)).card < 2 := by omega
    obtain ⟨c', hc'⟩ := (subColorable_iff_ext (by omega)).mp (hF.2.2 (F.erase x) (Finset.erase_ssubset hx))
    let used : Finset (Fin 2) := (F.filter (fun y => dist x y = 1)).image c'
    have hult : used.card < (Finset.univ : Finset (Fin 2)).card := by
      calc
        used.card ≤ (F.filter (fun y => dist x y = 1)).card := Finset.card_image_le
        _ < 2 := hle1
        _ = (Finset.univ : Finset (Fin 2)).card := by simp
    obtain ⟨col, -, hcol⟩ := Finset.exists_mem_notMem_of_card_lt_card hult
    apply hF.2.1
    rw [subColorable_iff_ext (by omega)]
    refine ⟨fun z => if z = x then col else c' z, ?_⟩
    intro u hu v hv hd
    by_cases hux : u = x
    · subst hux
      by_cases hvx : v = u
      · subst hvx; simp at hd
      · simp only [ite_true, if_neg hvx]
        intro heq; apply hcol; rw [heq]
        exact Finset.mem_image_of_mem c' (Finset.mem_filter.mpr ⟨hv, hd⟩)
    · by_cases hvx : v = x
      · subst hvx
        simp only [if_neg hux, ite_true]
        intro heq; apply hcol; rw [← heq]
        exact Finset.mem_image_of_mem c' (Finset.mem_filter.mpr ⟨hu, by rw [dist_comm]; exact hd⟩)
      · simp only [if_neg hux, if_neg hvx]
        exact hc' u (Finset.mem_erase.mpr ⟨hux, hu⟩) v (Finset.mem_erase.mpr ⟨hvx, hv⟩) hd
  have hnotri : ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, dist a b = 1 → dist b c = 1 → dist c a = 1 → False := by
    intro a ha b hb c hc hab hbc hca
    have hsub : ({a, b, c} : Finset (Space 9)) ⊆ F := by
      intro z hz; simp at hz; rcases hz with rfl | rfl | rfl <;> assumption
    have hcard3 : ({a, b, c} : Finset (Space 9)).card ≤ 3 := by
      calc ({a, b, c} : Finset (Space 9)).card ≤ ({b, c} : Finset (Space 9)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({c} : Finset (Space 9)).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ = 3 := by simp
    have hss : ({a, b, c} : Finset (Space 9)) ⊂ F := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨hsub, fun heq => by rw [heq] at hcard3; omega⟩
    exact not_two_colorable_triangle hab hbc hca (hF.2.2 _ hss)
  have hnoc5 : ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ∀ d ∈ F, ∀ e ∈ F,
      dist a b = 1 → dist b c = 1 → dist c d = 1 → dist d e = 1 → dist e a = 1 → False := by
    intro a ha b hb c hc d hd e he h1 h2 h3 h4 h5
    have hsub : ({a, b, c, d, e} : Finset (Space 9)) ⊆ F := by
      intro z hz; simp at hz; rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption
    have hcard5 : ({a, b, c, d, e} : Finset (Space 9)).card ≤ 5 := by
      calc ({a, b, c, d, e} : Finset (Space 9)).card
          ≤ ({b, c, d, e} : Finset (Space 9)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({c, d, e} : Finset (Space 9)).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ ≤ ({d, e} : Finset (Space 9)).card + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ ≤ ({e} : Finset (Space 9)).card + 1 + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ = 5 := by simp
    have hss : ({a, b, c, d, e} : Finset (Space 9)) ⊂ F := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨hsub, fun heq => by rw [heq] at hcard5; omega⟩
    exact not_two_colorable_c5 h1 h2 h3 h4 h5 (hF.2.2 _ hss)
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
  obtain ⟨v, hv_filt⟩ := Finset.card_pos.mp (by have := hdeg u hu; omega : 0 < (F.filter (fun y => dist u y = 1)).card)
  have hv : v ∈ F := (Finset.mem_filter.mp hv_filt).1
  have huv : dist u v = 1 := (Finset.mem_filter.mp hv_filt).2
  let U1 : Finset (Space 9) := F.filter (fun y => dist u y = 1)
  let V1 : Finset (Space 9) := F.filter (fun y => dist v y = 1)
  have hU1_ind : ∀ x ∈ U1, ∀ y ∈ U1, dist x y ≠ 1 := by
    intro x hx y hy hd
    exact hnotri u hu x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
      (Finset.mem_filter.mp hx).2 hd (by rw [dist_comm]; exact (Finset.mem_filter.mp hy).2)
  have hV1_ind : ∀ x ∈ V1, ∀ y ∈ V1, dist x y ≠ 1 := by
    intro x hx y hy hd
    exact hnotri v hv x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
      (Finset.mem_filter.mp hx).2 hd (by rw [dist_comm]; exact (Finset.mem_filter.mp hy).2)
  have hdisjUV : Disjoint U1 V1 := by
    rw [Finset.disjoint_left]
    intro x hxU hxV
    exact hnotri u hu v hv x (Finset.mem_filter.mp hxU).1 huv
      (Finset.mem_filter.mp hxV).2 (by rw [dist_comm]; exact (Finset.mem_filter.mp hxU).2)
  have hUV_sub : U1 ∪ V1 ⊆ F := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hU1_ge : 2 ≤ U1.card := hdeg u hu
  have hV1_ge : 2 ≤ V1.card := hdeg v hv
  have hcardUV_ge : 4 ≤ (U1 ∪ V1).card := by
    rw [Finset.card_union_of_disjoint hdisjUV]
    omega
  have hcardUV_le : (U1 ∪ V1).card ≤ 6 := by
    calc (U1 ∪ V1).card ≤ F.card := Finset.card_le_card hUV_sub
      _ = 6 := hcard
  have h2col_of_part : ∀ A B : Finset (Space 9), A ∪ B = F →
      (∀ x ∈ A, ∀ y ∈ A, dist x y ≠ 1) → (∀ x ∈ B, ∀ y ∈ B, dist x y ≠ 1) → False := by
    intro A B hAB hAi hBi
    apply hF.2.1
    rw [subColorable_iff_ext (by omega)]
    refine ⟨fun z => if z ∈ A then ⟨0, by omega⟩ else ⟨1, by omega⟩, ?_⟩
    intro x hx y hy hd
    by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
    · exact False.elim (hAi x hxA y hyA hd)
    · simp [hxA, hyA]
    · simp [hxA, hyA]
    · have hxB : x ∈ B := (Finset.mem_union.mp (hAB.symm ▸ hx)).resolve_left hxA
      have hyB : y ∈ B := (Finset.mem_union.mp (hAB.symm ▸ hy)).resolve_left hyA
      exact False.elim (hBi x hxB y hyB hd)
  have hcard_rem : (F \ (U1 ∪ V1)).card = 6 - (U1 ∪ V1).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hUV_sub, hcard]
  have hnot_both : ∀ w ∈ F \ (U1 ∪ V1), ¬ ((∃ a ∈ U1, dist w a = 1) ∧ (∃ b ∈ V1, dist w b = 1)) := by
    intro w hw ⟨⟨a, ha, hwa⟩, ⟨b, hb, hwb⟩⟩
    have hwF : w ∈ F := (Finset.mem_sdiff.mp hw).1
    have haF : a ∈ F := (Finset.mem_filter.mp ha).1
    have hbF : b ∈ F := (Finset.mem_filter.mp hb).1
    have hua : dist u a = 1 := (Finset.mem_filter.mp ha).2
    have hvb : dist v b = 1 := (Finset.mem_filter.mp hb).2
    exact hnoc5 u hu v hv b hbF w hwF a haF huv hvb (by rw [dist_comm]; exact hwb) hwa (by rw [dist_comm]; exact hua)
  by_cases h6 : (U1 ∪ V1).card = 6
  · have hEq : U1 ∪ V1 = F := Finset.eq_of_subset_of_card_le hUV_sub (by omega)
    exact h2col_of_part U1 V1 hEq hU1_ind hV1_ind
  by_cases h5 : (U1 ∪ V1).card = 5
  · obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (by omega : (F \ (U1 ∪ V1)).card = 1)
    have hw_mem : w ∈ F \ (U1 ∪ V1) := hw ▸ Finset.mem_singleton_self w
    have hF_eq : insert w (U1 ∪ V1) = F := by
      ext z
      simp only [Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro (rfl | hz | hz)
        · exact (Finset.mem_sdiff.mp hw_mem).1
        · exact (Finset.mem_filter.mp hz).1
        · exact (Finset.mem_filter.mp hz).1
      · intro hz
        by_cases hzu : z ∈ U1 ∪ V1
        · rcases Finset.mem_union.mp hzu with h1 | h2
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h2)
        · left
          have : z ∈ ({w} : Finset (Space 9)) := hw ▸ Finset.mem_sdiff.mpr ⟨hz, hzu⟩
          exact Finset.mem_singleton.mp this
    by_cases hwU : ∃ a ∈ U1, dist w a = 1
    · have hwV : ∀ b ∈ V1, dist w b ≠ 1 := by
        intro b hb hwb
        exact hnot_both w hw_mem ⟨hwU, ⟨b, hb, hwb⟩⟩
      apply h2col_of_part U1 (insert w V1)
      · rw [← hF_eq]; ext z; simp [Finset.mem_insert, Finset.mem_union]
      · exact hU1_ind
      · intro x hx y hy hd
        rcases Finset.mem_insert.mp hx with rfl | hx' <;> rcases Finset.mem_insert.mp hy with rfl | hy'
        · simp at hd
        · exact hwV y hy' hd
        · exact hwV x hx' (by rw [dist_comm]; exact hd)
        · exact hV1_ind x hx' y hy' hd
    · push_neg at hwU
      apply h2col_of_part (insert w U1) V1
      · rw [← hF_eq]; ext z; simp [Finset.mem_insert, Finset.mem_union]
      · intro x hx y hy hd
        rcases Finset.mem_insert.mp hx with rfl | hx' <;> rcases Finset.mem_insert.mp hy with rfl | hy'
        · simp at hd
        · exact hwU y hy' hd
        · exact hwU x hx' (by rw [dist_comm]; exact hd)
        · exact hU1_ind x hx' y hy' hd
      · exact hV1_ind
  · have h4 : (U1 ∪ V1).card = 4 := by omega
    obtain ⟨w1, w2, hw12, hrem_eq⟩ := Finset.card_eq_two.mp (by omega : (F \ (U1 ∪ V1)).card = 2)
    have hw1_mem : w1 ∈ F \ (U1 ∪ V1) := hrem_eq ▸ Finset.mem_insert_self w1 {w2}
    have hw2_mem : w2 ∈ F \ (U1 ∪ V1) := hrem_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w2)
    have hw1F : w1 ∈ F := (Finset.mem_sdiff.mp hw1_mem).1
    have hw2F : w2 ∈ F := (Finset.mem_sdiff.mp hw2_mem).1
    have hU1_card2 : U1.card = 2 := by
      rw [Finset.card_union_of_disjoint hdisjUV] at h4; omega
    have hV1_card2 : V1.card = 2 := by
      rw [Finset.card_union_of_disjoint hdisjUV] at h4; omega
    have hvU1 : v ∈ U1 := Finset.mem_filter.mpr ⟨hv, huv⟩
    have huV1 : u ∈ V1 := Finset.mem_filter.mpr ⟨hu, by rw [dist_comm]; exact huv⟩
    have hw_not_u : ∀ w ∈ F \ (U1 ∪ V1), dist w u ≠ 1 := by
      intro w hw hwu
      exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_left V1
        (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hw).1, by rw [dist_comm]; exact hwu⟩))
    have hw_not_v : ∀ w ∈ F \ (U1 ∪ V1), dist w v ≠ 1 := by
      intro w hw hwv
      exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_right U1
        (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hw).1, by rw [dist_comm]; exact hwv⟩))
    have hnb_card_le1_U : ∀ w ∈ F \ (U1 ∪ V1), (U1.filter (fun y => dist w y = 1)).card ≤ 1 := by
      intro w hw
      have hsub : U1.filter (fun y => dist w y = 1) ⊆ U1.erase v := by
        intro z hz
        have hzU := (Finset.mem_filter.mp hz).1
        have hdwz := (Finset.mem_filter.mp hz).2
        refine Finset.mem_erase.mpr ⟨?_, hzU⟩
        intro hzv; subst hzv; exact hw_not_v w hw hdwz
      calc (U1.filter (fun y => dist w y = 1)).card ≤ (U1.erase v).card := Finset.card_le_card hsub
        _ = 1 := by rw [Finset.card_erase_of_mem hvU1, hU1_card2]
    have hnb_card_le1_V : ∀ w ∈ F \ (U1 ∪ V1), (V1.filter (fun y => dist w y = 1)).card ≤ 1 := by
      intro w hw
      have hsub : V1.filter (fun y => dist w y = 1) ⊆ V1.erase u := by
        intro z hz
        have hzV := (Finset.mem_filter.mp hz).1
        have hdwz := (Finset.mem_filter.mp hz).2
        refine Finset.mem_erase.mpr ⟨?_, hzV⟩
        intro hzu; subst hzu; exact hw_not_u w hw hdwz
      calc (V1.filter (fun y => dist w y = 1)).card ≤ (V1.erase u).card := Finset.card_le_card hsub
        _ = 1 := by rw [Finset.card_erase_of_mem huV1, hV1_card2]
    have hnb_in_UV_le1 : ∀ w ∈ F \ (U1 ∪ V1), ((U1 ∪ V1).filter (fun y => dist w y = 1)).card ≤ 1 := by
      intro w hw
      have hfilt_eq : (U1 ∪ V1).filter (fun y => dist w y = 1) =
          U1.filter (fun y => dist w y = 1) ∪ V1.filter (fun y => dist w y = 1) :=
        Finset.filter_union _ _ _
      rw [hfilt_eq, Finset.card_union_of_disjoint (hdisjUV.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
      by_cases hUpos : 0 < (U1.filter (fun y => dist w y = 1)).card
      · obtain ⟨a, ha⟩ := Finset.card_pos.mp hUpos
        have hVzero : (V1.filter (fun y => dist w y = 1)).card = 0 := by
          by_contra hVne
          obtain ⟨b, hb⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hVne)
          exact hnot_both w hw ⟨⟨a, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩,
            ⟨b, (Finset.mem_filter.mp hb).1, (Finset.mem_filter.mp hb).2⟩⟩
        have := hnb_card_le1_U w hw; omega
      · have := hnb_card_le1_V w hw; omega
    have hsplit_nb : ∀ w ∈ F \ (U1 ∪ V1),
        (F.filter (fun y => dist w y = 1)).card =
          ((U1 ∪ V1).filter (fun y => dist w y = 1)).card +
          ((F \ (U1 ∪ V1)).filter (fun y => dist w y = 1)).card := by
      intro w _
      have hunion : F = (U1 ∪ V1) ∪ (F \ (U1 ∪ V1)) := (Finset.union_sdiff_of_subset hUV_sub).symm
      conv_lhs => rw [hunion]
      rw [Finset.filter_union, Finset.card_union_of_disjoint]
      exact Finset.disjoint_sdiff.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hw1_rem_pos : 0 < ((F \ (U1 ∪ V1)).filter (fun y => dist w1 y = 1)).card := by
      have h1 := hdeg w1 hw1F
      have h2 := hnb_in_UV_le1 w1 hw1_mem
      have h3 := hsplit_nb w1 hw1_mem
      omega
    have hw12_edge : dist w1 w2 = 1 := by
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hw1_rem_pos
      have hz_mem : z ∈ ({w1, w2} : Finset (Space 9)) := hrem_eq ▸ (Finset.mem_filter.mp hz).1
      have hdw1z : dist w1 z = 1 := (Finset.mem_filter.mp hz).2
      rcases Finset.mem_insert.mp hz_mem with rfl | hz2
      · simp at hdw1z
      · rw [Finset.mem_singleton.mp hz2] at hdw1z; exact hdw1z
    have hw1_UV_pos : 0 < ((U1 ∪ V1).filter (fun y => dist w1 y = 1)).card := by
      have h1 := hdeg w1 hw1F
      have h3 := hsplit_nb w1 hw1_mem
      have hrem_le1 : ((F \ (U1 ∪ V1)).filter (fun y => dist w1 y = 1)).card ≤ 1 := by
        have hsub : (F \ (U1 ∪ V1)).filter (fun y => dist w1 y = 1) ⊆ {w2} := by
          intro z hz
          have hz_mem : z ∈ ({w1, w2} : Finset (Space 9)) := hrem_eq ▸ (Finset.mem_filter.mp hz).1
          rcases Finset.mem_insert.mp hz_mem with rfl | hz2
          · simp at hz
          · exact hz2
        calc _ ≤ ({w2} : Finset (Space 9)).card := Finset.card_le_card hsub
          _ = 1 := by simp
      omega
    have hw2_UV_pos : 0 < ((U1 ∪ V1).filter (fun y => dist w2 y = 1)).card := by
      have h1 := hdeg w2 hw2F
      have h3 := hsplit_nb w2 hw2_mem
      have hrem_le1 : ((F \ (U1 ∪ V1)).filter (fun y => dist w2 y = 1)).card ≤ 1 := by
        have hsub : (F \ (U1 ∪ V1)).filter (fun y => dist w2 y = 1) ⊆ {w1} := by
          intro z hz
          have hz_mem : z ∈ ({w1, w2} : Finset (Space 9)) := hrem_eq ▸ (Finset.mem_filter.mp hz).1
          rcases Finset.mem_insert.mp hz_mem with hz1' | hz2
          · rw [hz1']; exact Finset.mem_singleton_self w1
          · rw [Finset.mem_singleton.mp hz2] at hz; simp at hz
        calc _ ≤ ({w1} : Finset (Space 9)).card := Finset.card_le_card hsub
          _ = 1 := by simp
      omega
    obtain ⟨z1, hz1⟩ := Finset.card_pos.mp hw1_UV_pos
    obtain ⟨z2, hz2⟩ := Finset.card_pos.mp hw2_UV_pos
    have hz1UV := (Finset.mem_filter.mp hz1).1
    have hdw1z1 := (Finset.mem_filter.mp hz1).2
    have hz2UV := (Finset.mem_filter.mp hz2).1
    have hdw2z2 := (Finset.mem_filter.mp hz2).2
    have hF_eq4 : (U1 ∪ V1) ∪ {w1, w2} = F := by
      rw [← hrem_eq, Finset.union_sdiff_of_subset hUV_sub]
    rcases Finset.mem_union.mp hz1UV with hz1U | hz1V <;> rcases Finset.mem_union.mp hz2UV with hz2U | hz2V
    · have hz1_er : z1 ∈ U1.erase v := Finset.mem_erase.mpr ⟨fun h => hw_not_v w1 hw1_mem (h ▸ hdw1z1), hz1U⟩
      have hz2_er : z2 ∈ U1.erase v := Finset.mem_erase.mpr ⟨fun h => hw_not_v w2 hw2_mem (h ▸ hdw2z2), hz2U⟩
      have hcard_er : (U1.erase v).card = 1 := by rw [Finset.card_erase_of_mem hvU1, hU1_card2]
      obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hcard_er
      have hz1a : z1 = a := Finset.mem_singleton.mp (ha_eq ▸ hz1_er)
      have hz2a : z2 = a := Finset.mem_singleton.mp (ha_eq ▸ hz2_er)
      subst hz1a; rw [hz2a] at hdw2z2
      exact hnotri w1 hw1F w2 hw2F z1 (Finset.mem_filter.mp hz1U).1 hw12_edge hdw2z2 (by rw [dist_comm]; exact hdw1z1)
    · have hw1V : ∀ b ∈ V1, dist w1 b ≠ 1 := fun b hb hwb =>
        hnot_both w1 hw1_mem ⟨⟨z1, hz1U, hdw1z1⟩, ⟨b, hb, hwb⟩⟩
      have hw2U : ∀ a ∈ U1, dist w2 a ≠ 1 := fun a ha hwa =>
        hnot_both w2 hw2_mem ⟨⟨a, ha, hwa⟩, ⟨z2, hz2V, hdw2z2⟩⟩
      apply h2col_of_part (insert w2 U1) (insert w1 V1)
      · rw [← hF_eq4]; ext z; simp [Finset.mem_insert, Finset.mem_union]
      · intro x hx y hy hd
        rcases Finset.mem_insert.mp hx with rfl | hx' <;> rcases Finset.mem_insert.mp hy with rfl | hy'
        · simp at hd
        · exact hw2U y hy' hd
        · exact hw2U x hx' (by rw [dist_comm]; exact hd)
        · exact hU1_ind x hx' y hy' hd
      · intro x hx y hy hd
        rcases Finset.mem_insert.mp hx with rfl | hx' <;> rcases Finset.mem_insert.mp hy with rfl | hy'
        · simp at hd
        · exact hw1V y hy' hd
        · exact hw1V x hx' (by rw [dist_comm]; exact hd)
        · exact hV1_ind x hx' y hy' hd
    · have hw1U : ∀ a ∈ U1, dist w1 a ≠ 1 := fun a ha hwa =>
        hnot_both w1 hw1_mem ⟨⟨a, ha, hwa⟩, ⟨z1, hz1V, hdw1z1⟩⟩
      have hw2V : ∀ b ∈ V1, dist w2 b ≠ 1 := fun b hb hwb =>
        hnot_both w2 hw2_mem ⟨⟨z2, hz2U, hdw2z2⟩, ⟨b, hb, hwb⟩⟩
      apply h2col_of_part (insert w1 U1) (insert w2 V1)
      · rw [← hF_eq4]; ext z; simp [Finset.mem_insert, Finset.mem_union]; tauto
      · intro x hx y hy hd
        rcases Finset.mem_insert.mp hx with rfl | hx' <;> rcases Finset.mem_insert.mp hy with rfl | hy'
        · simp at hd
        · exact hw1U y hy' hd
        · exact hw1U x hx' (by rw [dist_comm]; exact hd)
        · exact hU1_ind x hx' y hy' hd
      · intro x hx y hy hd
        rcases Finset.mem_insert.mp hx with rfl | hx' <;> rcases Finset.mem_insert.mp hy with rfl | hy'
        · simp at hd
        · exact hw2V y hy' hd
        · exact hw2V x hx' (by rw [dist_comm]; exact hd)
        · exact hV1_ind x hx' y hy' hd
    · have hz1_er : z1 ∈ V1.erase u := Finset.mem_erase.mpr ⟨fun h => hw_not_u w1 hw1_mem (h ▸ hdw1z1), hz1V⟩
      have hz2_er : z2 ∈ V1.erase u := Finset.mem_erase.mpr ⟨fun h => hw_not_u w2 hw2_mem (h ▸ hdw2z2), hz2V⟩
      have hcard_er : (V1.erase u).card = 1 := by rw [Finset.card_erase_of_mem huV1, hV1_card2]
      obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hcard_er
      have hz1b : z1 = b := Finset.mem_singleton.mp (hb_eq ▸ hz1_er)
      have hz2b : z2 = b := Finset.mem_singleton.mp (hb_eq ▸ hz2_er)
      subst hz1b; rw [hz2b] at hdw2z2
      exact hnotri w1 hw1F w2 hw2F z1 (Finset.mem_filter.mp hz1V).1 hw12_edge hdw2z2 (by rw [dist_comm]; exact hdw1z1)

private lemma crit_card_plus_three_join (h2 : GallaiProp) :
    ∀ k : ℕ, 4 ≤ k → ∀ F : Finset (Space 9), IsCrit F k → F.card = k + 3 →
      ∃ K ⊆ F, K.card = k - 4 ∧
        (∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist x y = 1) ∧
        (∀ x ∈ F \ K, ∀ y ∈ K, dist x y = 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk4 F hF hcard
    by_cases heq4 : k = 4
    · subst heq4
      exact ⟨∅, Finset.empty_subset F, by simp, by simp, by simp⟩
    have hk5 : 5 ≤ k := by omega
    have hnot : ¬ ∃ c : Space 9 → Fin (k - 1), ∀ x ∈ F, ∀ y ∈ F, dist x y = 1 → c x ≠ c y :=
      fun h => hF.2.1 ((subColorable_iff_ext (by omega)).mpr h)
    have hcrit : ∀ F' ⊂ F, ∃ c : Space 9 → Fin (k - 1), ∀ x ∈ F', ∀ y ∈ F', dist x y = 1 → c x ≠ c y :=
      fun F' hss => (subColorable_iff_ext (by omega)).mp (hF.2.2 F' hss)
    obtain ⟨A, B, hA_ne, hB_ne, hdisj, hU, hjoin⟩ := h2 k F (by omega) (by omega) hnot hcrit
    obtain ⟨kA, kB, hsum, hcritA, hcritB⟩ := crit_join_split hF hA_ne hB_ne hdisj hU hjoin
    have hgeA : kA ≤ A.card := crit_card_ge hcritA
    have hgeB : kB ≤ B.card := crit_card_ge hcritB
    have hneA : A.card ≠ kA + 1 := crit_card_ne_succ h2 kA A hcritA
    have hneB : B.card ≠ kB + 1 := crit_card_ne_succ h2 kB B hcritB
    have hcardAB : A.card + B.card = k + 3 := by
      rw [← Finset.card_union_of_disjoint hdisj, hU, hcard]
    have hstep :
        ∀ (X Y : Finset (Space 9)) (kX kY : ℕ),
          kX + kY = k → IsCrit X kX → IsCrit Y kY →
          Disjoint X Y → X ∪ Y = F →
          (∀ x ∈ X, ∀ y ∈ Y, dist x y = 1) →
          X.card = kX → Y.card = kY + 3 →
          ∃ K ⊆ F, K.card = k - 4 ∧
            (∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist x y = 1) ∧
            (∀ x ∈ F \ K, ∀ y ∈ K, dist x y = 1) := by
      intro X Y kX kY hXY hcritX hcritY hdXY hUXY hjoinXY hXc hYc
      have hkY_lt : kY < k := by have := hcritX.1; omega
      have hkY4 : 4 ≤ kY := by
        have h1 := hcritY.1
        by_cases hY1 : kY = 1
        · subst hY1; have := crit_one_card hcritY; omega
        by_cases hY2 : kY = 2
        · subst hY2; have := crit_two_card hcritY; omega
        by_cases hY3 : kY = 3
        · subst hY3; exact False.elim (crit_three_card_ne_six hcritY (by omega))
        omega
      obtain ⟨KY, hKYsub, hKYcard, hKYcl, hKYjoin⟩ := ih kY hkY_lt hkY4 Y hcritY hYc
      have hXcl : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = 1 := crit_card_eq_clique hcritX hXc
      refine ⟨X ∪ KY, hUXY ▸ Finset.union_subset_union_right hKYsub, ?_, ?_, ?_⟩
      · rw [Finset.card_union_of_disjoint (hdXY.mono_right hKYsub), hXc, hKYcard]
        omega
      · intro x hx y hy hne
        rcases Finset.mem_union.mp hx with hxX | hxK <;> rcases Finset.mem_union.mp hy with hyX | hyK
        · exact hXcl x hxX y hyX hne
        · exact hjoinXY x hxX y (hKYsub hyK)
        · rw [dist_comm]; exact hjoinXY y hyX x (hKYsub hxK)
        · exact hKYcl x hxK y hyK hne
      · intro x hx y hy
        have hxF := (Finset.mem_sdiff.mp hx).1
        have hxnot := (Finset.mem_sdiff.mp hx).2
        have hxY : x ∈ Y := by
          rcases Finset.mem_union.mp (hUXY.symm ▸ hxF) with h1 | h2
          · exact False.elim (hxnot (Finset.mem_union_left KY h1))
          · exact h2
        have hxnotKY : x ∉ KY := fun h => hxnot (Finset.mem_union_right X h)
        rcases Finset.mem_union.mp hy with hyX | hyK
        · rw [dist_comm]; exact hjoinXY y hyX x hxY
        · exact hKYjoin x (Finset.mem_sdiff.mpr ⟨hxY, hxnotKY⟩) y hyK
    by_cases hA0 : A.card = kA
    · exact hstep A B kA kB hsum hcritA hcritB hdisj hU hjoin hA0 (by omega)
    · have hB0 : B.card = kB := by omega
      exact hstep B A kB kA (by omega) hcritB hcritA hdisj.symm
        (by rw [Finset.union_comm]; exact hU)
        (fun b hb a ha => by rw [dist_comm]; exact hjoin a ha b hb)
        hB0 (by omega)

def H1 : Prop :=
  ∀ F : Finset (Space 9),
    (∀ x ∈ F, ∀ y ∈ F, dist x y ≤ 1) →
    (∃ K ⊆ F, K.card = 7 ∧
      (∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist x y = 1) ∧
      (∀ x ∈ F \ K, ∀ y ∈ K, dist x y = 1)) →
    ∃ c : Space 9 → Fin 10, ∀ x ∈ F, ∀ y ∈ F, dist x y = 1 → c x ≠ c y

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
  ∀ F : Finset (Space 9),
    15 ≤ F.card → F.card ≤ 20 →
    (∀ x ∈ F, ∀ y ∈ F, dist x y ≤ 1) →
    (∀ x ∈ F, 10 ≤ (F.filter (fun y => dist x y = 1)).card) →
    (∃ x ∈ F, 11 ≤ (F.filter (fun y => dist x y = 1)).card) →
    (∀ x ∈ F, ∀ y ∈ F, x ≠ y → ¬ (∀ z ∈ F, dist x z = 1 → dist y z = 1)) →
    (∀ K ⊆ F, (∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist x y = 1) → K.card ≤ 10) →
    (∀ x ∈ F, (1 : ℝ) / 10 ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ (9 : ℝ) / 20) →
    (∀ x ∈ F, ∀ y ∈ F, dist x y = 1 → -((9 : ℝ) / 20) ≤ ⟪x, y⟫ ∧ ⟪x, y⟫ ≤ -((1 : ℝ) / 20)) →
    (∀ F' ⊂ F, ∃ c : Space 9 → Fin 10, ∀ x ∈ F', ∀ y ∈ F', dist x y = 1 → c x ≠ c y) →
    (∀ A ⊆ F, ∀ B ⊆ F, A ∪ B = F → A ⊂ F → B ⊂ F →
      (∀ x ∈ A ∩ B, ∀ y ∈ A ∩ B, x ≠ y → dist x y = 1) →
      ∃ x ∈ A \ B, ∃ y ∈ B \ A, dist x y = 1) →
    (¬ ∃ K ⊆ F, K.card = 7 ∧
      (∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist x y = 1) ∧
      (∀ x ∈ F \ K, ∀ y ∈ K, dist x y = 1)) →
    (∃ A B : Finset (Space 9),
      A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = F ∧
      ∀ a ∈ A, ∀ b ∈ B, dist a b = 1) →
    ∃ c : Space 9 → Fin 10, ∀ x ∈ F, ∀ y ∈ F, dist x y = 1 → c x ≠ c y

def H4 : Prop :=
  ∀ F : Finset (Space 9),
    21 ≤ F.card →
    (∀ x ∈ F, ∀ y ∈ F, dist x y ≤ 1) →
    (∀ x ∈ F, 10 ≤ (F.filter (fun y => dist x y = 1)).card) →
    (∃ x ∈ F, 11 ≤ (F.filter (fun y => dist x y = 1)).card) →
    (∀ x ∈ F, ∀ y ∈ F, x ≠ y → ¬ (∀ z ∈ F, dist x z = 1 → dist y z = 1)) →
    (∀ K ⊆ F, (∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist x y = 1) → K.card ≤ 10) →
    (∀ x ∈ F, (1 : ℝ) / 10 ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ (9 : ℝ) / 20) →
    (∀ x ∈ F, ∀ y ∈ F, dist x y = 1 → -((9 : ℝ) / 20) ≤ ⟪x, y⟫ ∧ ⟪x, y⟫ ≤ -((1 : ℝ) / 20)) →
    (∀ F' ⊂ F, ∃ c : Space 9 → Fin 10, ∀ x ∈ F', ∀ y ∈ F', dist x y = 1 → c x ≠ c y) →
    (∀ A ⊆ F, ∀ B ⊆ F, A ∪ B = F → A ⊂ F → B ⊂ F →
      (∀ x ∈ A ∩ B, ∀ y ∈ A ∩ B, x ≠ y → dist x y = 1) →
      ∃ x ∈ A \ B, ∃ y ∈ B \ A, dist x y = 1) →
    (¬ ∃ K ⊆ F, K.card = 7 ∧
      (∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist x y = 1) ∧
      (∀ x ∈ F \ K, ∀ y ∈ K, dist x y = 1)) →
    ∃ c : Space 9 → Fin 10, ∀ x ∈ F, ∀ y ∈ F, dist x y = 1 → c x ≠ c y

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_196319_R1_H4_R1_H3_R1.H4 := by
  intro h1 h2 h3 h4 F hcard14 hdiam hdeg hmaxdeg hndom hclique hshell hband hcrit hnocut
  by_contra hnotcol
  have hnoK7 : ¬ ∃ K ⊆ F, K.card = 7 ∧
      (∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist x y = 1) ∧
      (∀ x ∈ F \ K, ∀ y ∈ K, dist x y = 1) :=
    fun hK7 => hnotcol (h1 F hdiam hK7)
  by_cases h14 : F.card = 14
  · have hcrit11 : IsCrit F 11 :=
      ⟨by omega, fun h => hnotcol ((subColorable_iff_ext (by omega)).mp h),
       fun F' hss => (subColorable_iff_ext (by omega)).mpr (hcrit F' hss)⟩
    exact hnoK7 (crit_card_plus_three_join h2 11 (by omega) F hcrit11 (by omega))
  by_cases hle20 : F.card ≤ 20
  · have h15 : 15 ≤ F.card := by omega
    have hjoin := h2 11 F (by omega) (by omega) hnotcol hcrit
    exact hnotcol (h3 F h15 hle20 hdiam hdeg hmaxdeg hndom hclique hshell hband hcrit hnocut hnoK7 hjoin)
  · have h21 : 21 ≤ F.card := by omega
    exact hnotcol (h4 F h21 hdiam hdeg hmaxdeg hndom hclique hshell hband hcrit hnocut hnoK7)

end OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1
