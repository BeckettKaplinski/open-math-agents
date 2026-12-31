import OMAReductions.R_mo_196319_R1_H4_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of mo-196319.R1.H4.R1.H3.R1.H4.R1.H3 (proper 10-colorability of an
11-vertex-critical unit-diameter set on 15 to 20 points in 9-dimensional Euclidean
space that splits as a nontrivial unit-distance join A * B) into four standalone
spherical coloring components:
- H1: Hemispherical spherical 3-colorability in dimension 3 (r^2 >= 1/2).
- H2: Spherical Borsuk 4-colorability in dimension 3 (1/4 <= r^2 < 1/2).
- H3: Small-cardinality obtuse spherical Borsuk in dimensions 4 to 8
      (1/4 <= r^2 < 1/2, |X| <= d + 11).
- H4: Small-cardinality hemispherical spherical Borsuk in dimensions 4 to 9
      (1/2 <= r^2 <= 1, |X| <= d + 10).

The reduction main theorem proves the exact orthogonal affine join geometry in
9-dimensional Euclidean space (V_A orthogonal to V_B, circumcenters c_A and c_B,
Pythagorean identity r_A^2 + r_B^2 + ||c_A - c_B||^2 = 1, and dimension bounds
d_A + d_B <= 9 with d_A + d_B <= 8 whenever r_A^2 + r_B^2 < 1), proves all cases
in dimensions 0, 1, 2 and for r^2 < 1/4 directly, and tightens cardinality via
vertex deletion to reduce the remaining cases to H1..H4.
-/

namespace OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1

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

private lemma subColorable_zero_iff {d : ℕ} (F : Finset (Space d)) :
    SubColorable F 0 ↔ F = ∅ := by
  constructor
  · rintro ⟨c, _⟩
    by_contra hne
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    exact Fin.elim0 (c ⟨x, hx⟩)
  · rintro rfl
    exact ⟨fun x => False.elim (Finset.notMem_empty x.1 x.2),
      fun x => False.elim (Finset.notMem_empty x.1 x.2)⟩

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
    intro h
    rw [h] at hd
    simp at hd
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
  have hsub := e.injective heq
  exact hc x y hd (congrArg Subtype.val hsub)

private lemma crit_join_split {d : ℕ} {F A B : Finset (Space d)} {k : ℕ}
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
    exact ⟨SA.card, SB.card, hcard_le, subColorable_of_image_card cA hcA,
      subColorable_of_image_card cB hcB⟩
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
    obtain ⟨mA, mB, hle, hA'col, hBcol⟩ :=
      hsplit_col (A.erase a0) (Finset.erase_subset a0 A) B Subset.rfl (hF.2.2 _ hss)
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

private lemma crit_card_ge {d : ℕ} {F : Finset (Space d)} {k : ℕ} (hF : IsCrit F k) :
    k ≤ F.card := by
  by_contra hlt
  exact hF.2.1 (subColorable_of_card_le (by omega))

private lemma subColorable_of_isom_image {d1 d2 : ℕ} {F : Finset (Space d1)} {k : ℕ}
    (φ : Space d1 → Space d2)
    (hdist : ∀ x ∈ F, ∀ y ∈ F, dist (φ x) (φ y) = dist x y)
    (hcol : SubColorable (F.image φ) k) : SubColorable F k := by
  rcases hcol with ⟨c, hc⟩
  refine ⟨fun x => c ⟨φ x.1, Finset.mem_image_of_mem φ x.2⟩, ?_⟩
  intro x y hd
  exact hc ⟨φ x.1, Finset.mem_image_of_mem φ x.2⟩ ⟨φ y.1, Finset.mem_image_of_mem φ y.2⟩
    (by rw [hdist x.1 x.2 y.1 y.2]; exact hd)

private lemma exists_trim_noncolorable {d : ℕ} :
    ∀ (s : ℕ) (X : Finset (Space d)) (m : ℕ),
      ¬ SubColorable X (m + s) →
      ∃ X1 ⊆ X, X1.card = X.card - s ∧ ¬ SubColorable X1 m := by
  intro s
  induction s with
  | zero =>
    intro X m hnot
    exact ⟨X, Subset.rfl, by simp, hnot⟩
  | succ s ih =>
    intro X m hnot
    have hX_ne : X.Nonempty := by
      by_contra hemp
      have h0 : X = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
      apply hnot
      rw [h0]
      exact subColorable_of_card_le (by simp)
    obtain ⟨x, hx⟩ := hX_ne
    have hnot_er : ¬ SubColorable (X.erase x) (m + s) := by
      intro hcol
      apply hnot
      have hU : X.erase x ∪ {x} = X := by
        ext z
        simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro (⟨_, hz⟩ | rfl)
          · exact hz
          · exact hx
        · intro hz
          by_cases hzx : z = x
          · exact Or.inr hzx
          · exact Or.inl ⟨hzx, hz⟩
      exact subColorable_le (by omega)
        (subColorable_join hU hcol (subColorable_of_card_le (k := 1) (by simp)))
    obtain ⟨X1, hX1sub, hX1card, hX1not⟩ := ih (X.erase x) m hnot_er
    refine ⟨X1, hX1sub.trans (Finset.erase_subset x X), ?_, hX1not⟩
    rw [hX1card, Finset.card_erase_of_mem hx]
    omega

private lemma exists_minimal_noncolorable {d : ℕ} (X : Finset (Space d)) (m : ℕ)
    (hnot : ¬ SubColorable X m) :
    ∃ X0 ⊆ X, ¬ SubColorable X0 m ∧ ∀ X' ⊂ X0, SubColorable X' m := by
  let bad : Finset (Finset (Space d)) := X.powerset.filter (fun S => ¬ SubColorable S m)
  have hbad_ne : bad.Nonempty := ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Subset.rfl, hnot⟩⟩
  obtain ⟨X0, hX0_mem, hX0_min⟩ := Finset.exists_min_image bad Finset.card hbad_ne
  have hX0_sub : X0 ⊆ X := Finset.mem_powerset.mp (Finset.mem_filter.mp hX0_mem).1
  have hX0_not : ¬ SubColorable X0 m := (Finset.mem_filter.mp hX0_mem).2
  refine ⟨X0, hX0_sub, hX0_not, ?_⟩
  intro X' hss
  by_contra hnc
  have hmem : X' ∈ bad :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hss.subset.trans hX0_sub), hnc⟩
  have hle := hX0_min X' hmem
  have hlt := Finset.card_lt_card hss
  omega

private lemma subColorable_of_deg_le {d : ℕ} (m : ℕ) :
    ∀ X : Finset (Space d),
      (∀ x ∈ X, (X.filter (fun y => dist x y = 1)).card ≤ m) →
      SubColorable X (m + 1) := by
  intro X
  induction hN : X.card using Nat.strong_induction_on generalizing X with
  | _ n ih =>
    intro hdeg
    by_cases hne : X.Nonempty
    · obtain ⟨x, hx⟩ := hne
      have hcard_lt : (X.erase x).card < n := by
        rw [← hN]
        exact Finset.card_erase_lt_of_mem hx
      have hdeg' : ∀ u ∈ X.erase x, ((X.erase x).filter (fun y => dist u y = 1)).card ≤ m := by
        intro u hu
        have hsub : (X.erase x).filter (fun y => dist u y = 1) ⊆ X.filter (fun y => dist u y = 1) :=
          Finset.filter_subset_filter _ (Finset.erase_subset x X)
        exact (Finset.card_le_card hsub).trans (hdeg u (Finset.mem_of_mem_erase hu))
      obtain ⟨c', hc'⟩ := (subColorable_iff_ext (by omega)).mp
        (ih (X.erase x).card hcard_lt (X.erase x) rfl hdeg')
      let used : Finset (Fin (m + 1)) := (X.filter (fun y => dist x y = 1)).image c'
      have hused_lt : used.card < (Finset.univ : Finset (Fin (m + 1))).card := by
        calc
          used.card ≤ (X.filter (fun y => dist x y = 1)).card := Finset.card_image_le
          _ ≤ m := hdeg x hx
          _ < m + 1 := by omega
          _ = (Finset.univ : Finset (Fin (m + 1))).card := by simp
      obtain ⟨col, -, hcol⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
      rw [subColorable_iff_ext (by omega)]
      refine ⟨fun z => if z = x then col else c' z, ?_⟩
      intro u hu v hv hd
      by_cases hux : u = x
      · subst hux
        by_cases hvx : v = u
        · subst hvx; simp at hd
        · simp only [ite_true, if_neg hvx]
          intro heq
          apply hcol
          rw [heq]
          exact Finset.mem_image_of_mem c' (Finset.mem_filter.mpr ⟨hv, hd⟩)
      · by_cases hvx : v = x
        · subst hvx
          simp only [if_neg hux, ite_true]
          intro heq
          apply hcol
          rw [← heq]
          exact Finset.mem_image_of_mem c'
            (Finset.mem_filter.mpr ⟨hu, by rw [dist_comm]; exact hd⟩)
        · simp only [if_neg hux, if_neg hvx]
          exact hc' u (Finset.mem_erase.mpr ⟨hux, hu⟩) v (Finset.mem_erase.mpr ⟨hvx, hv⟩) hd
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      exact subColorable_of_card_le (by simp)

private lemma subColorable_of_r2_lt_quarter {d : ℕ} {r2 : ℝ} {X : Finset (Space d)}
    (hr2 : r2 < (1 : ℝ) / 4)
    (hnorm : ∀ x ∈ X, ‖x‖ ^ 2 = r2) : SubColorable X 1 := by
  refine ⟨fun _ => ⟨0, by omega⟩, ?_⟩
  intro x y hd
  exfalso
  have h1 : ‖x.1 - y.1‖ ^ 2 = 1 := by
    rw [← dist_eq_norm, hd]
    norm_num
  have h2 := norm_sub_sq_real x.1 y.1
  have h3 := norm_add_sq_real x.1 y.1
  have hnn : 0 ≤ ‖x.1 + y.1‖ ^ 2 := sq_nonneg _
  have hnx := hnorm x.1 x.2
  have hny := hnorm y.1 y.2
  linarith

private lemma space1_norm_sq (x : Space 1) : ‖x‖ ^ 2 = (x 0) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp

private lemma space2_norm_sq (x : Space 2) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

private lemma space2_inner (x y : Space 2) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply]
  simp [Fin.sum_univ_two, mul_comm]

private lemma sphere1_card_le_two {r2 : ℝ} {X : Finset (Space 1)}
    (hnorm : ∀ x ∈ X, ‖x‖ ^ 2 = r2) : X.card ≤ 2 := by
  by_cases hne : X.Nonempty
  · obtain ⟨x0, hx0⟩ := hne
    have hsub : X ⊆ ({x0, -x0} : Finset (Space 1)) := by
      intro y hy
      have hsq : (y 0) ^ 2 = (x0 0) ^ 2 := by
        rw [← space1_norm_sq y, ← space1_norm_sq x0, hnorm y hy, hnorm x0 hx0]
      have hor : y 0 = x0 0 ∨ y 0 = -(x0 0) := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
      rcases hor with h1 | h2
      · have heq : y = x0 := by
          ext i; fin_cases i; exact h1
        rw [heq]; simp
      · have heq : y = -x0 := by
          ext i; fin_cases i; simpa using h2
        rw [heq]; simp
    calc
      X.card ≤ ({x0, -x0} : Finset (Space 1)).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

private lemma sphere1_hemi_card_le_one {r2 : ℝ} {X : Finset (Space 1)}
    (hr2 : (1 : ℝ) / 2 ≤ r2)
    (hnorm : ∀ x ∈ X, ‖x‖ ^ 2 = r2)
    (hdiam : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ 1) : X.card ≤ 1 := by
  by_cases hne : X.Nonempty
  · obtain ⟨x0, hx0⟩ := hne
    have hsub : X ⊆ {x0} := by
      intro y hy
      have hsq : (y 0) ^ 2 = (x0 0) ^ 2 := by
        rw [← space1_norm_sq y, ← space1_norm_sq x0, hnorm y hy, hnorm x0 hx0]
      have hor : y 0 = x0 0 ∨ y 0 = -(x0 0) := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
      rcases hor with h1 | h2
      · have heq : y = x0 := by ext i; fin_cases i; exact h1
        rw [heq]; simp
      · exfalso
        have hd : dist x0 y ≤ 1 := hdiam x0 hx0 y hy
        have hdsq : ‖x0 - y‖ ^ 2 ≤ 1 := by
          rw [← dist_eq_norm]
          nlinarith [dist_nonneg (x := x0) (y := y)]
        have hnsq : ‖x0 - y‖ ^ 2 = 4 * r2 := by
          rw [space1_norm_sq]
          have hsub0 : (x0 - y) 0 = 2 * x0 0 := by
            change x0 0 - y 0 = 2 * x0 0
            linarith
          have hx0sq : (x0 0) ^ 2 = r2 := by
            rw [← space1_norm_sq x0, hnorm x0 hx0]
          rw [hsub0]
          nlinarith
        linarith
    calc
      X.card ≤ ({x0} : Finset (Space 1)).card := Finset.card_le_card hsub
      _ = 1 := by simp
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

private lemma sphere2_deg_le_two {r2 : ℝ} {X : Finset (Space 2)}
    (hr2 : 0 < r2)
    (hnorm : ∀ x ∈ X, ‖x‖ ^ 2 = r2) :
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
      rw [hid, h1, h2, hceq]
      ring
    have hd1 : ((x 0) ^ 2 + (x 1) ^ 2) * (y 1 - z 1) = 0 := by
      have hid :
          ((x 0) ^ 2 + (x 1) ^ 2) * (y 1 - z 1) =
          x 1 * ((x 0 * y 0 + x 1 * y 1) - (x 0 * z 0 + x 1 * z 1)) +
          x 0 * ((x 0 * y 1 - x 1 * y 0) - (x 0 * z 1 - x 1 * z 0)) := by ring
      rw [hid, h1, h2, hceq]
      ring
    rw [hxsq] at hd0 hd1
    have h0 : y 0 = z 0 := by
      have := (mul_eq_zero.mp hd0).resolve_left hr2.ne'
      linarith
    have h1' : y 1 = z 1 := by
      have := (mul_eq_zero.mp hd1).resolve_left hr2.ne'
      linarith
    ext i
    fin_cases i
    · exact h0
    · exact h1'
  let s1 := x 0 * y1 1 - x 1 * y1 0
  let s2 := x 0 * y2 1 - x 1 * y2 0
  let s3 := x 0 * y3 1 - x 1 * y3 0
  have hs1 : s1 ^ 2 = r2 - (1 : ℝ) / 4 := hcross_sq y1 hy1.1 hy1.2
  have hs2 : s2 ^ 2 = r2 - (1 : ℝ) / 4 := hcross_sq y2 hy2.1 hy2.2
  have hs3 : s3 ^ 2 = r2 - (1 : ℝ) / 4 := hcross_sq y3 hy3.1 hy3.2
  have h12_or : s1 = s2 ∨ s1 = -s2 := sq_eq_sq_iff_eq_or_eq_neg.mp (hs1.trans hs2.symm)
  have h13_or : s1 = s3 ∨ s1 = -s3 := sq_eq_sq_iff_eq_or_eq_neg.mp (hs1.trans hs3.symm)
  rcases h12_or with heq12 | hneg12
  · exact h12 (huniq y1 hy1.1 y2 hy2.1 hy1.2 hy2.2 heq12)
  · rcases h13_or with heq13 | hneg13
    · exact h13 (huniq y1 hy1.1 y3 hy3.1 hy1.2 hy3.2 heq13)
    · exact h23 (huniq y2 hy2.1 y3 hy3.1 hy2.2 hy3.2 (by linarith))

private lemma sphere2_hemi_deg_le_one {r2 : ℝ} {X : Finset (Space 2)}
    (hr2 : (1 : ℝ) / 2 ≤ r2)
    (hnorm : ∀ x ∈ X, ‖x‖ ^ 2 = r2)
    (hdiam : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ 1) :
    ∀ x ∈ X, (X.filter (fun y => dist x y = 1)).card ≤ 1 := by
  intro x hx
  by_contra hgt
  have hge2 : 2 ≤ (X.filter (fun y => dist x y = 1)).card := by omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hge2
  obtain ⟨y, z, hyz, hSeq⟩ := Finset.card_eq_two.mp hScard
  have hy : y ∈ X ∧ dist x y = 1 := Finset.mem_filter.mp (hSsub (hSeq ▸ by simp))
  have hz : z ∈ X ∧ dist x z = 1 := Finset.mem_filter.mp (hSsub (hSeq ▸ by simp))
  have hinner : ∀ u ∈ X, dist x u = 1 → x 0 * u 0 + x 1 * u 1 = r2 - (1 : ℝ) / 2 := by
    intro u hu hd
    have h1 : ‖x - u‖ ^ 2 = 1 := by rw [← dist_eq_norm, hd]; norm_num
    have h2 := norm_sub_sq_real x u
    rw [hnorm x hx, hnorm u hu, space2_inner] at h2
    linarith
  have hxsq : (x 0) ^ 2 + (x 1) ^ 2 = r2 := by rw [← space2_norm_sq, hnorm x hx]
  have hysq : (y 0) ^ 2 + (y 1) ^ 2 = r2 := by rw [← space2_norm_sq, hnorm y hy.1]
  have hzsq : (z 0) ^ 2 + (z 1) ^ 2 = r2 := by rw [← space2_norm_sq, hnorm z hz.1]
  have hiny := hinner y hy.1 hy.2
  have hinz := hinner z hz.1 hz.2
  let sy := x 0 * y 1 - x 1 * y 0
  let sz := x 0 * z 1 - x 1 * z 0
  have hsy_sq : sy ^ 2 = r2 - (1 : ℝ) / 4 := by
    have hlag : (x 0 * y 0 + x 1 * y 1) ^ 2 + sy ^ 2 =
        ((x 0) ^ 2 + (x 1) ^ 2) * ((y 0) ^ 2 + (y 1) ^ 2) := by simp only [sy]; ring
    rw [hxsq, hysq, hiny] at hlag
    linarith
  have hsz_sq : sz ^ 2 = r2 - (1 : ℝ) / 4 := by
    have hlag : (x 0 * z 0 + x 1 * z 1) ^ 2 + sz ^ 2 =
        ((x 0) ^ 2 + (x 1) ^ 2) * ((z 0) ^ 2 + (z 1) ^ 2) := by simp only [sz]; ring
    rw [hxsq, hzsq, hinz] at hlag
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsy_sq.trans hsz_sq.symm) with hsame | hneg
  · have hd0 : ((x 0) ^ 2 + (x 1) ^ 2) * (y 0 - z 0) = 0 := by
      have hid :
          ((x 0) ^ 2 + (x 1) ^ 2) * (y 0 - z 0) =
          x 0 * ((x 0 * y 0 + x 1 * y 1) - (x 0 * z 0 + x 1 * z 1)) -
          x 1 * (sy - sz) := by simp only [sy, sz]; ring
      rw [hid, hiny, hinz, hsame]; ring
    have hd1 : ((x 0) ^ 2 + (x 1) ^ 2) * (y 1 - z 1) = 0 := by
      have hid :
          ((x 0) ^ 2 + (x 1) ^ 2) * (y 1 - z 1) =
          x 1 * ((x 0 * y 0 + x 1 * y 1) - (x 0 * z 0 + x 1 * z 1)) +
          x 0 * (sy - sz) := by simp only [sy, sz]; ring
      rw [hid, hiny, hinz, hsame]; ring
    rw [hxsq] at hd0 hd1
    have hr2_pos : 0 < r2 := by linarith
    have h0 : y 0 = z 0 := by have := (mul_eq_zero.mp hd0).resolve_left hr2_pos.ne'; linarith
    have h1 : y 1 = z 1 := by have := (mul_eq_zero.mp hd1).resolve_left hr2_pos.ne'; linarith
    apply hyz
    ext i; fin_cases i
    · exact h0
    · exact h1
  · have hdyz : ‖y - z‖ ^ 2 ≤ 1 := by
      have h1 := hdiam y hy.1 z hz.1
      rw [dist_eq_norm] at h1
      nlinarith [norm_nonneg (y - z)]
    have hnsq : ‖y - z‖ ^ 2 = (y 0 - z 0) ^ 2 + (y 1 - z 1) ^ 2 := by
      rw [space2_norm_sq]
      rfl
    have hlag :
        ((x 0) ^ 2 + (x 1) ^ 2) * ((y 0 - z 0) ^ 2 + (y 1 - z 1) ^ 2) =
        (x 0 * (y 0 - z 0) + x 1 * (y 1 - z 1)) ^ 2 + (sy - sz) ^ 2 := by
      simp only [sy, sz]; ring
    have hdot0 : x 0 * (y 0 - z 0) + x 1 * (y 1 - z 1) = 0 := by linarith
    rw [hxsq, ← hnsq, hdot0, zero_pow (by norm_num : 2 ≠ 0), zero_add] at hlag
    have hdiff_sq : (sy - sz) ^ 2 = 4 * r2 - 1 := by
      have : sy - sz = 2 * sy := by linarith
      rw [this]
      nlinarith
    rw [hdiff_sq] at hlag
    nlinarith

private lemma orthogonal_join_geometry (A B : Finset (Space 9))
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty)
    (hjoin : ∀ a ∈ A, ∀ b ∈ B, dist a b = 1) :
    ∃ (dA dB : ℕ) (rA2 rB2 : ℝ) (φA : Space 9 → Space dA) (φB : Space 9 → Space dB),
      0 ≤ rA2 ∧ 0 ≤ rB2 ∧ rA2 + rB2 ≤ 1 ∧
      dA + dB ≤ 9 ∧
      (rA2 + rB2 < 1 → dA + dB ≤ 8) ∧
      (∀ a ∈ A, ‖φA a‖ ^ 2 = rA2) ∧
      (∀ a1 ∈ A, ∀ a2 ∈ A, dist (φA a1) (φA a2) = dist a1 a2) ∧
      (∀ b ∈ B, ‖φB b‖ ^ 2 = rB2) ∧
      (∀ b1 ∈ B, ∀ b2 ∈ B, dist (φB b1) (φB b2) = dist b1 b2) := by
  let VA : Submodule ℝ (Space 9) :=
    Submodule.span ℝ {v : Space 9 | ∃ a1 ∈ A, ∃ a2 ∈ A, v = a1 - a2}
  let VB : Submodule ℝ (Space 9) :=
    Submodule.span ℝ {v : Space 9 | ∃ b1 ∈ B, ∃ b2 ∈ B, v = b1 - b2}
  have hgen_orth : ∀ a1 ∈ A, ∀ a2 ∈ A, ∀ b1 ∈ B, ∀ b2 ∈ B, ⟪a1 - a2, b1 - b2⟫ = 0 := by
    intro a1 ha1 a2 ha2 b1 hb1 b2 hb2
    have h11 : ‖a1 - b1‖ ^ 2 = 1 := by rw [← dist_eq_norm, hjoin a1 ha1 b1 hb1]; norm_num
    have h12 : ‖a1 - b2‖ ^ 2 = 1 := by rw [← dist_eq_norm, hjoin a1 ha1 b2 hb2]; norm_num
    have h21 : ‖a2 - b1‖ ^ 2 = 1 := by rw [← dist_eq_norm, hjoin a2 ha2 b1 hb1]; norm_num
    have h22 : ‖a2 - b2‖ ^ 2 = 1 := by rw [← dist_eq_norm, hjoin a2 ha2 b2 hb2]; norm_num
    have e11 := norm_sub_sq_real a1 b1
    have e12 := norm_sub_sq_real a1 b2
    have e21 := norm_sub_sq_real a2 b1
    have e22 := norm_sub_sq_real a2 b2
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    linarith
  have hVA_VB_orth : ∀ u ∈ VA, ∀ v ∈ VB, ⟪u, v⟫ = 0 := by
    intro u hu v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro x ⟨a1, ha1, a2, ha2, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro y ⟨b1, hb1, b2, hb2, rfl⟩
        exact hgen_orth a1 ha1 a2 ha2 b1 hb1 b2 hb2
      · simp
      · intro y1 y2 _ _ h1 h2; rw [inner_add_right, h1, h2, add_zero]
      · intro r y _ h1; rw [real_inner_smul_right, h1, mul_zero]
    · simp
    · intro x1 x2 _ _ h1 h2; rw [inner_add_left, h1, h2, add_zero]
    · intro r x _ h1; rw [real_inner_smul_left, h1, mul_zero]
  obtain ⟨a0, ha0⟩ := hA_ne
  obtain ⟨b0, hb0⟩ := hB_ne
  let pA : VA := VA.orthogonalProjectionOnto (b0 - a0)
  let cA : Space 9 := a0 + (pA : Space 9)
  let pB : VB := VB.orthogonalProjectionOnto (cA - b0)
  let cB : Space 9 := b0 + (pB : Space 9)
  have hcA_mem : ∀ a ∈ A, a - cA ∈ VA := by
    intro a ha
    have hsub : a - cA = (a - a0) - (pA : Space 9) := by simp only [cA]; abel
    rw [hsub]
    exact VA.sub_mem (Submodule.subset_span ⟨a, ha, a0, ha0, rfl⟩) pA.2
  have hcB_mem : ∀ b ∈ B, b - cB ∈ VB := by
    intro b hb
    have hsub : b - cB = (b - b0) - (pB : Space 9) := by simp only [cB]; abel
    rw [hsub]
    exact VB.sub_mem (Submodule.subset_span ⟨b, hb, b0, hb0, rfl⟩) pB.2
  have hw_orth_VA : cA - cB ∈ VAᗮ := by
    have h1 : (b0 - a0) - (pA : Space 9) ∈ VAᗮ :=
      VA.sub_starProjection_mem_orthogonal (b0 - a0)
    have h2 : cA - b0 = -((b0 - a0) - (pA : Space 9)) := by simp only [cA]; abel
    have h3 : cA - b0 ∈ VAᗮ := h2 ▸ VAᗮ.neg_mem h1
    have h4 : (pB : Space 9) ∈ VAᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      exact hVA_VB_orth u hu (pB : Space 9) pB.2
    have h5 : cA - cB = (cA - b0) - (pB : Space 9) := by simp only [cB]; abel
    rw [h5]
    exact VAᗮ.sub_mem h3 h4
  have hw_orth_VB : cA - cB ∈ VBᗮ := by
    have h1 : (cA - b0) - (pB : Space 9) ∈ VBᗮ :=
      VB.sub_starProjection_mem_orthogonal (cA - b0)
    have h2 : cA - cB = (cA - b0) - (pB : Space 9) := by simp only [cB]; abel
    rwa [h2]
  have hpyth : ∀ a ∈ A, ∀ b ∈ B, ‖a - cA‖ ^ 2 + ‖b - cB‖ ^ 2 + ‖cA - cB‖ ^ 2 = 1 := by
    intro a ha b hb
    have hu : a - cA ∈ VA := hcA_mem a ha
    have hv : b - cB ∈ VB := hcB_mem b hb
    have h1 : ⟪a - cA, cA - cB⟫ = 0 := (Submodule.mem_orthogonal VA _).mp hw_orth_VA (a - cA) hu
    have h2 : ⟪b - cB, cA - cB⟫ = 0 := (Submodule.mem_orthogonal VB _).mp hw_orth_VB (b - cB) hv
    have h2' : ⟪cA - cB, b - cB⟫ = 0 := by rw [real_inner_comm]; exact h2
    have h3 : ⟪a - cA, b - cB⟫ = 0 := hVA_VB_orth (a - cA) hu (b - cB) hv
    have hdecomp : a - b = ((a - cA) + (cA - cB)) - (b - cB) := by abel
    have hd1 : ‖a - b‖ ^ 2 = 1 := by rw [← dist_eq_norm, hjoin a ha b hb]; norm_num
    rw [hdecomp, norm_sub_sq_real, norm_add_sq_real, inner_add_left, h1, h3, h2'] at hd1
    linarith
  let rA2 : ℝ := ‖a0 - cA‖ ^ 2
  let rB2 : ℝ := ‖b0 - cB‖ ^ 2
  have hrA_eq : ∀ a ∈ A, ‖a - cA‖ ^ 2 = rA2 := by
    intro a ha
    have h1 := hpyth a ha b0 hb0
    have h2 := hpyth a0 ha0 b0 hb0
    linarith
  have hrB_eq : ∀ b ∈ B, ‖b - cB‖ ^ 2 = rB2 := by
    intro b hb
    have h1 := hpyth a0 ha0 b hb
    have h2 := hpyth a0 ha0 b0 hb0
    linarith
  have hsum_eq : rA2 + rB2 + ‖cA - cB‖ ^ 2 = 1 := hpyth a0 ha0 b0 hb0
  have hdisj_AB : Disjoint VA VB := by
    rw [Submodule.disjoint_def]
    intro x hxA hxB
    have h0 : ⟪x, x⟫ = 0 := hVA_VB_orth x hxA x hxB
    exact inner_self_eq_zero.mp h0
  have hdim_sup : Module.finrank ℝ ↥(VA ⊔ VB) = Module.finrank ℝ VA + Module.finrank ℝ VB := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq VA VB
    have hinf : VA ⊓ VB = ⊥ := disjoint_iff.mp hdisj_AB
    rw [hinf, finrank_bot, add_zero] at h
    exact h
  have hdim9 : Module.finrank ℝ VA + Module.finrank ℝ VB ≤ 9 := by
    rw [← hdim_sup]
    have hle := Submodule.finrank_le (VA ⊔ VB)
    rw [finrank_euclideanSpace_fin] at hle
    exact hle
  have hdim8 : rA2 + rB2 < 1 → Module.finrank ℝ VA + Module.finrank ℝ VB ≤ 8 := by
    intro hlt
    have hw_ne : cA - cB ≠ 0 := by
      intro hz
      rw [hz, norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero] at hsum_eq
      linarith
    have hw_orth_sup : ∀ u ∈ VA ⊔ VB, ⟪u, cA - cB⟫ = 0 := by
      intro u hu
      rcases Submodule.mem_sup.mp hu with ⟨x, hx, y, hy, rfl⟩
      rw [inner_add_left,
        (Submodule.mem_orthogonal VA _).mp hw_orth_VA x hx,
        (Submodule.mem_orthogonal VB _).mp hw_orth_VB y hy, add_zero]
    let W : Submodule ℝ (Space 9) := ℝ ∙ (cA - cB)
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
      rw [disjoint_iff.mp hdisj_W, finrank_bot, add_zero] at h
      exact h
    have hle := Submodule.finrank_le ((VA ⊔ VB) ⊔ W)
    rw [finrank_euclideanSpace_fin, hsupW, hdim_sup, hfinW] at hle
    omega
  let bA := stdOrthonormalBasis ℝ VA
  let bB := stdOrthonormalBasis ℝ VB
  let φA : Space 9 → Space (Module.finrank ℝ VA) := fun x =>
    if hx : x - cA ∈ VA then bA.repr ⟨x - cA, hx⟩ else 0
  let φB : Space 9 → Space (Module.finrank ℝ VB) := fun x =>
    if hx : x - cB ∈ VB then bB.repr ⟨x - cB, hx⟩ else 0
  refine ⟨Module.finrank ℝ VA, Module.finrank ℝ VB, rA2, rB2, φA, φB,
    sq_nonneg _, sq_nonneg _, by nlinarith [sq_nonneg ‖cA - cB‖],
    hdim9, hdim8, ?_, ?_, ?_, ?_⟩
  · intro a ha
    simp only [φA, dif_pos (hcA_mem a ha)]
    rw [bA.repr.norm_map]
    exact hrA_eq a ha
  · intro a1 ha1 a2 ha2
    simp only [φA, dif_pos (hcA_mem a1 ha1), dif_pos (hcA_mem a2 ha2)]
    rw [dist_eq_norm, ← map_sub, bA.repr.norm_map]
    change ‖(a1 - cA) - (a2 - cA)‖ = dist a1 a2
    rw [← dist_eq_norm, dist_sub_right]
  · intro b hb
    simp only [φB, dif_pos (hcB_mem b hb)]
    rw [bB.repr.norm_map]
    exact hrB_eq b hb
  · intro b1 hb1 b2 hb2
    simp only [φB, dif_pos (hcB_mem b1 hb1), dif_pos (hcB_mem b2 hb2)]
    rw [dist_eq_norm, ← map_sub, bB.repr.norm_map]
    change ‖(b1 - cB) - (b2 - cB)‖ = dist b1 b2
    rw [← dist_eq_norm, dist_sub_right]

def H1 : Prop :=
  ∀ (r2 : ℝ) (X : Finset (Space 3)),
    (1 : ℝ) / 2 ≤ r2 →
    (∀ x ∈ X, ‖x‖ ^ 2 = r2) →
    (∀ x ∈ X, ∀ y ∈ X, dist x y ≤ 1) →
    ∃ c : Space 3 → Fin 3, ∀ x ∈ X, ∀ y ∈ X, dist x y = 1 → c x ≠ c y

def H2 : Prop :=
  ∀ (r2 : ℝ) (X : Finset (Space 3)),
    (1 : ℝ) / 4 ≤ r2 → r2 < (1 : ℝ) / 2 →
    (∀ x ∈ X, ‖x‖ ^ 2 = r2) →
    (∀ x ∈ X, ∀ y ∈ X, dist x y ≤ 1) →
    ∃ c : Space 3 → Fin 4, ∀ x ∈ X, ∀ y ∈ X, dist x y = 1 → c x ≠ c y

def H3 : Prop :=
  ∀ (d : ℕ) (r2 : ℝ) (X : Finset (Space d)),
    4 ≤ d → d ≤ 8 →
    (1 : ℝ) / 4 ≤ r2 → r2 < (1 : ℝ) / 2 →
    X.card ≤ d + 11 →
    (∀ x ∈ X, ‖x‖ ^ 2 = r2) →
    (∀ x ∈ X, ∀ y ∈ X, dist x y ≤ 1) →
    (∀ X' ⊂ X, ∃ c : Space d → Fin (d + 1), ∀ x ∈ X', ∀ y ∈ X', dist x y = 1 → c x ≠ c y) →
    ∃ c : Space d → Fin (d + 1), ∀ x ∈ X, ∀ y ∈ X, dist x y = 1 → c x ≠ c y

def H4 : Prop :=
  ∀ (d : ℕ) (r2 : ℝ) (X : Finset (Space d)),
    4 ≤ d → d ≤ 9 →
    (1 : ℝ) / 2 ≤ r2 → r2 ≤ 1 →
    X.card ≤ d + 10 →
    (∀ x ∈ X, ‖x‖ ^ 2 = r2) →
    (∀ x ∈ X, ∀ y ∈ X, dist x y ≤ 1) →
    (∀ X' ⊂ X, ∃ c : Space d → Fin d, ∀ x ∈ X', ∀ y ∈ X', dist x y = 1 → c x ≠ c y) →
    ∃ c : Space d → Fin d, ∀ x ∈ X, ∀ y ∈ X, dist x y = 1 → c x ≠ c y

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4 F hcard15 hcard20 hdiam _ _ _ _ _ _ hcrit _ _ hjoin
  by_contra hnotcol
  have hhemi :
      ∀ (d : ℕ) (r2 : ℝ) (X : Finset (Space d)) (k : ℕ),
        d ≤ 9 → (1 : ℝ) / 2 ≤ r2 → r2 ≤ 1 →
        (∀ x ∈ X, ‖x‖ ^ 2 = r2) →
        (∀ x ∈ X, ∀ y ∈ X, dist x y ≤ 1) →
        IsCrit X k → X.card ≤ k + 9 →
        k ≤ d := by
    intro d r2 X k hd9 hr2_lo hr2_hi hnormX hdiamX hcritX hcardX
    by_contra hgt
    have hk_ge : d + 1 ≤ k := by omega
    have hX_ne : X.Nonempty := Finset.card_pos.mp (by have := crit_card_ge hcritX; have := hcritX.1; omega)
    match d with
    | 0 =>
      obtain ⟨x, hx⟩ := hX_ne
      have h0 : ‖x‖ ^ 2 = 0 := by simp [EuclideanSpace.norm_sq_eq]
      have := hnormX x hx
      linarith
    | 1 =>
      have hle1 := sphere1_hemi_card_le_one hr2_lo hnormX hdiamX
      have hge := crit_card_ge hcritX
      omega
    | 2 =>
      have hdeg1 := sphere2_hemi_deg_le_one hr2_lo hnormX hdiamX
      have hcol2 := subColorable_of_deg_le 1 X hdeg1
      exact hcritX.2.1 (subColorable_le (by omega) hcol2)
    | 3 =>
      have hcol3 := (subColorable_iff_ext (by omega)).mpr (h1 r2 X hr2_lo hnormX hdiamX)
      exact hcritX.2.1 (subColorable_le (by omega) hcol3)
    | d' + 4 =>
      let s : ℕ := k - (d' + 5)
      have hnot_ms : ¬ SubColorable X ((d' + 4) + s) := by
        have heq : (d' + 4) + s = k - 1 := by omega
        rw [heq]
        exact hcritX.2.1
      obtain ⟨X1, hX1sub, hX1card, hX1not⟩ := exists_trim_noncolorable s X (d' + 4) hnot_ms
      obtain ⟨X0, hX0sub, hX0not, hX0crit⟩ := exists_minimal_noncolorable X1 (d' + 4) hX1not
      have hX0X : X0 ⊆ X := hX0sub.trans hX1sub
      have hX0card : X0.card ≤ (d' + 4) + 10 := by
        have hle := Finset.card_le_card hX0sub
        omega
      have hX0col := h4 (d' + 4) r2 X0 (by omega) hd9 hr2_lo hr2_hi hX0card
        (fun x hx => hnormX x (hX0X hx))
        (fun x hx y hy => hdiamX x (hX0X hx) y (hX0X hy))
        (fun X' hss => (subColorable_iff_ext (by omega)).mp (hX0crit X' hss))
      exact hX0not ((subColorable_iff_ext (by omega)).mpr hX0col)
  have hgen :
      ∀ (d : ℕ) (r2 : ℝ) (X : Finset (Space d)) (k : ℕ),
        d ≤ 8 → r2 < 1 →
        (∀ x ∈ X, ‖x‖ ^ 2 = r2) →
        (∀ x ∈ X, ∀ y ∈ X, dist x y ≤ 1) →
        IsCrit X k → X.card ≤ k + 9 →
        k ≤ d + 1 := by
    intro d r2 X k hd8 hr2_lt hnormX hdiamX hcritX hcardX
    by_cases hhemi_case : (1 : ℝ) / 2 ≤ r2
    · have hk_le := hhemi d r2 X k (by omega) hhemi_case (by linarith) hnormX hdiamX hcritX hcardX
      omega
    have hr2_lt_half : r2 < (1 : ℝ) / 2 := by linarith
    by_cases hquarter : r2 < (1 : ℝ) / 4
    · have hcol1 := subColorable_of_r2_lt_quarter hquarter hnormX
      by_contra hgt
      exact hcritX.2.1 (subColorable_le (by omega) hcol1)
    have hr2_ge_q : (1 : ℝ) / 4 ≤ r2 := by linarith
    by_contra hgt
    have hk_ge : d + 2 ≤ k := by omega
    match d with
    | 0 =>
      have hle1 : X.card ≤ 1 := by
        have hsub : X.card ≤ Fintype.card (Space 0) := Finset.card_le_univ X
        have hc1 : Fintype.card (Space 0) = 1 := Fintype.card_unique
        omega
      have hge := crit_card_ge hcritX
      omega
    | 1 =>
      have hle2 := sphere1_card_le_two hnormX
      have hge := crit_card_ge hcritX
      omega
    | 2 =>
      have hdeg2 := sphere2_deg_le_two (by linarith : 0 < r2) hnormX
      have hcol3 := subColorable_of_deg_le 2 X hdeg2
      exact hcritX.2.1 (subColorable_le (by omega) hcol3)
    | 3 =>
      have hcol4 := (subColorable_iff_ext (by omega)).mpr (h2 r2 X hr2_ge_q hr2_lt_half hnormX hdiamX)
      exact hcritX.2.1 (subColorable_le (by omega) hcol4)
    | d' + 4 =>
      let s : ℕ := k - (d' + 6)
      have hnot_ms : ¬ SubColorable X ((d' + 5) + s) := by
        have heq : (d' + 5) + s = k - 1 := by omega
        rw [heq]
        exact hcritX.2.1
      obtain ⟨X1, hX1sub, hX1card, hX1not⟩ := exists_trim_noncolorable s X (d' + 5) hnot_ms
      obtain ⟨X0, hX0sub, hX0not, hX0crit⟩ := exists_minimal_noncolorable X1 (d' + 5) hX1not
      have hX0X : X0 ⊆ X := hX0sub.trans hX1sub
      have hX0card : X0.card ≤ (d' + 4) + 11 := by
        have hle := Finset.card_le_card hX0sub
        omega
      have hX0col := h3 (d' + 4) r2 X0 (by omega) hd8 hr2_ge_q hr2_lt_half hX0card
        (fun x hx => hnormX x (hX0X hx))
        (fun x hx y hy => hdiamX x (hX0X hx) y (hX0X hy))
        (fun X' hss => (subColorable_iff_ext (by omega)).mp (hX0crit X' hss))
      exact hX0not ((subColorable_iff_ext (by omega)).mpr hX0col)
  have hcritF : IsCrit F 11 :=
    ⟨by omega, fun h => hnotcol ((subColorable_iff_ext (by omega)).mp h),
      fun F' hss => (subColorable_iff_ext (by omega)).mpr (hcrit F' hss)⟩
  obtain ⟨A, B, hA_ne, hB_ne, hdisj, hU, hAB⟩ := hjoin
  obtain ⟨kA, kB, hksum, hcritA, hcritB⟩ := crit_join_split hcritF hA_ne hB_ne hdisj hU hAB
  have hcardAB : A.card + B.card = F.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hU]
  have hA_le : A.card ≤ kA + 9 := by
    have := crit_card_ge hcritB
    omega
  have hB_le : B.card ≤ kB + 9 := by
    have := crit_card_ge hcritA
    omega
  obtain ⟨dA, dB, rA2, rB2, φA, φB, hrA0, hrB0, hrsum, hdim9, hdim8,
      hnormA, hdistA, hnormB, hdistB⟩ := orthogonal_join_geometry A B hA_ne hB_ne hAB
  have hφA_inj : Set.InjOn φA (A : Set (Space 9)) := by
    intro x hx y hy hxy
    have hd : dist x y = 0 := by
      rw [← hdistA x hx y hy, hxy, dist_self]
    exact dist_eq_zero.mp hd
  have hφB_inj : Set.InjOn φB (B : Set (Space 9)) := by
    intro x hx y hy hxy
    have hd : dist x y = 0 := by
      rw [← hdistB x hx y hy, hxy, dist_self]
    exact dist_eq_zero.mp hd
  let A' : Finset (Space dA) := A.image φA
  let B' : Finset (Space dB) := B.image φB
  have hA'_card : A'.card = A.card := Finset.card_image_of_injOn hφA_inj
  have hB'_card : B'.card = B.card := Finset.card_image_of_injOn hφB_inj
  have hA'_norm : ∀ x ∈ A', ‖x‖ ^ 2 = rA2 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    exact hnormA a ha
  have hB'_norm : ∀ x ∈ B', ‖x‖ ^ 2 = rB2 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
    exact hnormB b hb
  have hA_subF : A ⊆ F := hU ▸ Finset.subset_union_left
  have hB_subF : B ⊆ F := hU ▸ Finset.subset_union_right
  have hA'_diam : ∀ x ∈ A', ∀ y ∈ A', dist x y ≤ 1 := by
    intro x hx y hy
    rcases Finset.mem_image.mp hx with ⟨a1, ha1, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨a2, ha2, rfl⟩
    rw [hdistA a1 ha1 a2 ha2]
    exact hdiam a1 (hA_subF ha1) a2 (hA_subF ha2)
  have hB'_diam : ∀ x ∈ B', ∀ y ∈ B', dist x y ≤ 1 := by
    intro x hx y hy
    rcases Finset.mem_image.mp hx with ⟨b1, hb1, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b2, hb2, rfl⟩
    rw [hdistB b1 hb1 b2 hb2]
    exact hdiam b1 (hB_subF hb1) b2 (hB_subF hb2)
  have hA'_crit : IsCrit A' kA := by
    refine ⟨hcritA.1, ?_, ?_⟩
    · intro hcol
      exact hcritA.2.1 (subColorable_of_isom_image φA hdistA hcol)
    · intro S hss
      let A1 : Finset (Space 9) := A.filter (fun a => φA a ∈ S)
      have hA1_sub : A1 ⊆ A := Finset.filter_subset _ _
      have hA1_img : A1.image φA = S := by
        ext z
        simp only [Finset.mem_image, A1, Finset.mem_filter]
        constructor
        · rintro ⟨a, ⟨_, haz⟩, rfl⟩; exact haz
        · intro hz
          rcases Finset.mem_image.mp (hss.subset hz) with ⟨a, ha, rfl⟩
          exact ⟨a, ⟨ha, hz⟩, rfl⟩
      have hA1_ss : A1 ⊂ A := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨hA1_sub, fun heq => ?_⟩
        apply hss.ne
        rw [← hA1_img, heq]
      obtain ⟨c, hc⟩ := hcritA.2.2 A1 hA1_ss
      have hcolS : SubColorable S (kA - 1) := by
        have hmem_img : ∀ z : S, ∃ a ∈ A1, φA a = z.1 := fun z =>
          Finset.mem_image.mp (by rw [hA1_img]; exact z.2)
        refine ⟨fun z => c ⟨Classical.choose (hmem_img z),
          (Classical.choose_spec (hmem_img z)).1⟩, ?_⟩
        intro u v hd
        set a1 := Classical.choose (hmem_img u)
        set a2 := Classical.choose (hmem_img v)
        have ha1 := Classical.choose_spec (hmem_img u)
        have ha2 := Classical.choose_spec (hmem_img v)
        have hda : dist a1 a2 = 1 := by
          rw [← hdistA a1 (hA1_sub ha1.1) a2 (hA1_sub ha2.1), ha1.2, ha2.2]
          exact hd
        exact hc ⟨a1, ha1.1⟩ ⟨a2, ha2.1⟩ hda
      exact hcolS
  have hB'_crit : IsCrit B' kB := by
    refine ⟨hcritB.1, ?_, ?_⟩
    · intro hcol
      exact hcritB.2.1 (subColorable_of_isom_image φB hdistB hcol)
    · intro S hss
      let B1 : Finset (Space 9) := B.filter (fun b => φB b ∈ S)
      have hB1_sub : B1 ⊆ B := Finset.filter_subset _ _
      have hB1_img : B1.image φB = S := by
        ext z
        simp only [Finset.mem_image, B1, Finset.mem_filter]
        constructor
        · rintro ⟨b, ⟨_, hbz⟩, rfl⟩; exact hbz
        · intro hz
          rcases Finset.mem_image.mp (hss.subset hz) with ⟨b, hb, rfl⟩
          exact ⟨b, ⟨hb, hz⟩, rfl⟩
      have hB1_ss : B1 ⊂ B := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨hB1_sub, fun heq => ?_⟩
        apply hss.ne
        rw [← hB1_img, heq]
      obtain ⟨c, hc⟩ := hcritB.2.2 B1 hB1_ss
      have hmem_img : ∀ z : S, ∃ b ∈ B1, φB b = z.1 := fun z =>
        Finset.mem_image.mp (by rw [hB1_img]; exact z.2)
      refine ⟨fun z => c ⟨Classical.choose (hmem_img z),
        (Classical.choose_spec (hmem_img z)).1⟩, ?_⟩
      intro u v hd
      set b1 := Classical.choose (hmem_img u)
      set b2 := Classical.choose (hmem_img v)
      have hb1 := Classical.choose_spec (hmem_img u)
      have hb2 := Classical.choose_spec (hmem_img v)
      have hdb : dist b1 b2 = 1 := by
        rw [← hdistB b1 (hB1_sub hb1.1) b2 (hB1_sub hb2.1), hb1.2, hb2.2]
        exact hd
      exact hc ⟨b1, hb1.1⟩ ⟨b2, hb2.1⟩ hdb
  by_cases hlt : rA2 + rB2 < 1
  · have h8 := hdim8 hlt
    have hkA_le := hgen dA rA2 A' kA (by omega) (by linarith) hA'_norm hA'_diam hA'_crit (by omega)
    have hkB_le := hgen dB rB2 B' kB (by omega) (by linarith) hB'_norm hB'_diam hB'_crit (by omega)
    omega
  · have heq1 : rA2 + rB2 = 1 := by linarith
    by_cases hA_half : (1 : ℝ) / 2 ≤ rA2
    · have hkA_le := hhemi dA rA2 A' kA (by omega) hA_half (by linarith) hA'_norm hA'_diam hA'_crit (by omega)
      have hdA_pos : 1 ≤ dA := by have := hcritA.1; omega
      have hkB_le := hgen dB rB2 B' kB (by omega) (by linarith) hB'_norm hB'_diam hB'_crit (by omega)
      omega
    · have hB_half : (1 : ℝ) / 2 ≤ rB2 := by linarith
      have hkB_le := hhemi dB rB2 B' kB (by omega) hB_half (by linarith) hB'_norm hB'_diam hB'_crit (by omega)
      have hdB_pos : 1 ≤ dB := by have := hcritB.1; omega
      have hkA_le := hgen dA rA2 A' kA (by omega) (by linarith) hA'_norm hA'_diam hA'_crit (by omega)
      omega

end OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1
