import OMAReductions.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of mo-196319.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3 (small-cardinality obtuse
spherical Borsuk in dimensions 4 to 8, 1/4 <= r^2 < 1/2, |X| <= d + 11) into four
standalone components:
- H1: Obtuse spherical 4-colorability in dimension 3 (1/4 <= r^2 < 1/2).
- H2: Gallai decomposition theorem for k-vertex-critical unit-distance graphs on at most
      2k - 2 vertices in 9-dimensional Euclidean space.
- H3: Exact Gallai-plus-one boundary case (4 <= d <= 8, 1/3 <= r^2 < 1/2, |X| = 2d + 3,
      alpha(G) >= 3, omega(G) <= d, d + 1 <= deg <= 2d, non-dominated, no join).
- H4: Interior residual case (4 <= d <= 7, 1/3 <= r^2 < 1/2, 2d + 4 <= |X| <= d + 11,
      alpha(G) >= 3, omega(G) <= d, d + 1 <= deg <= |X| - 3, non-dominated, no join).

The reduction main theorem proves by strong induction on d:
- Exact spherical orthogonal join geometry in Space d for r^2 < 1/2, showing that every
  nontrivial join A * B keeps both factors in the obtuse spherical regime (r_A^2 <= r^2 < 1/2,
  r_B^2 <= r^2 < 1/2) with strict dimension drop d_A + d_B + 1 <= d;
- Elimination of all nontrivial joins and all cardinalities |X| <= 2d + 2 via Gallai;
- Rosenfeld's Bessel-Frobenius bound forcing an independent set of size 3 (alpha(G) >= 3);
- Triangle-free greedy independent-set peeling forcing r^2 >= 1/3;
- Regular simplex saturation forcing omega(G) <= d (no (d+1)-clique);
- Neighborhood spherical projection forcing deg(x) <= |X| - 3 alongside deg(x) >= d + 1
  and non-domination.
-/

namespace OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1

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

private lemma subColorable_of_isom_image {d1 d2 : ℕ} {F : Finset (Space d1)} {k : ℕ}
    (φ : Space d1 → Space d2)
    (hdist : ∀ x ∈ F, ∀ y ∈ F, dist (φ x) (φ y) = dist x y)
    (hcol : SubColorable (F.image φ) k) : SubColorable F k := by
  rcases hcol with ⟨c, hc⟩
  refine ⟨fun x => c ⟨φ x.1, Finset.mem_image_of_mem φ x.2⟩, ?_⟩
  intro x y hd
  exact hc ⟨φ x.1, Finset.mem_image_of_mem φ x.2⟩ ⟨φ y.1, Finset.mem_image_of_mem φ y.2⟩
    (by rw [hdist x.1 x.2 y.1 y.2]; exact hd)

private lemma subColorable_image_of_isom {d1 d2 : ℕ} {F : Finset (Space d1)} {k : ℕ}
    (φ : Space d1 → Space d2)
    (hdist : ∀ x ∈ F, ∀ y ∈ F, dist (φ x) (φ y) = dist x y)
    (hcol : SubColorable F k) : SubColorable (F.image φ) k := by
  rcases hcol with ⟨c, hc⟩
  have hmem : ∀ z : F.image φ, ∃ a ∈ F, φ a = z.1 := fun z => Finset.mem_image.mp z.2
  refine ⟨fun z => c ⟨Classical.choose (hmem z), (Classical.choose_spec (hmem z)).1⟩, ?_⟩
  intro u v hd
  set a1 := Classical.choose (hmem u)
  set a2 := Classical.choose (hmem v)
  have ha1 := Classical.choose_spec (hmem u)
  have ha2 := Classical.choose_spec (hmem v)
  have hda : dist a1 a2 = 1 := by
    rw [← hdist a1 ha1.1 a2 ha2.1, ha1.2, ha2.2]
    exact hd
  exact hc ⟨a1, ha1.1⟩ ⟨a2, ha2.1⟩ hda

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

private lemma crit_deg_ge {d : ℕ} {X : Finset (Space d)} {k : ℕ}
    (_hk : 2 ≤ k) (hcrit : IsCrit X k) :
    ∀ x ∈ X, k - 1 ≤ (X.filter (fun y => dist x y = 1)).card := by
  intro x hx
  by_contra hlt
  have hlt' : (X.filter (fun y => dist x y = 1)).card < k - 1 := by omega
  obtain ⟨c', hc'⟩ := (subColorable_iff_ext (by omega)).mp
    (hcrit.2.2 (X.erase x) (Finset.erase_ssubset hx))
  let used : Finset (Fin (k - 1)) := (X.filter (fun y => dist x y = 1)).image c'
  have hused_lt : used.card < (Finset.univ : Finset (Fin (k - 1))).card := by
    calc
      used.card ≤ (X.filter (fun y => dist x y = 1)).card := Finset.card_image_le
      _ < k - 1 := hlt'
      _ = (Finset.univ : Finset (Fin (k - 1))).card := by simp
  obtain ⟨col, -, hcol⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
  apply hcrit.2.1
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

private lemma crit_ndom {d : ℕ} {X : Finset (Space d)} {k : ℕ}
    (hk : 2 ≤ k) (hcrit : IsCrit X k) :
    ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ¬ (∀ z ∈ X, dist x z = 1 → dist y z = 1) := by
  intro x hx y hy hxy hdom
  obtain ⟨c', hc'⟩ := (subColorable_iff_ext (by omega)).mp
    (hcrit.2.2 (X.erase x) (Finset.erase_ssubset hx))
  apply hcrit.2.1
  rw [subColorable_iff_ext (by omega)]
  refine ⟨fun z => if z = x then c' y else c' z, ?_⟩
  intro u hu v hv hd
  have hy' : y ∈ X.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
  by_cases hux : u = x
  · subst hux
    by_cases hvx : v = u
    · subst hvx; simp at hd
    · simp only [ite_true, if_neg hvx]
      exact hc' y hy' v (Finset.mem_erase.mpr ⟨hvx, hv⟩) (hdom v hv hd)
  · by_cases hvx : v = x
    · subst hvx
      simp only [if_neg hux, ite_true]
      exact (hc' y hy' u (Finset.mem_erase.mpr ⟨hux, hu⟩)
        (hdom u hu (by rw [dist_comm]; exact hd))).symm
    · simp only [if_neg hux, if_neg hvx]
      exact hc' u (Finset.mem_erase.mpr ⟨hux, hu⟩) v (Finset.mem_erase.mpr ⟨hvx, hv⟩) hd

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
      · have heq : y = x0 := by ext i; fin_cases i; exact h1
        rw [heq]; simp
      · have heq : y = -x0 := by ext i; fin_cases i; simpa using h2
        rw [heq]; simp
    calc
      X.card ≤ ({x0, -x0} : Finset (Space 1)).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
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

private lemma euclid_symm_apply {n : ℕ} (f : Fin n → ℝ) (i : Fin n) :
    ((EuclideanSpace.equiv (Fin n) ℝ).symm f) i = f i := rfl

-- Isometric embedding from Space d into Space 9 for d <= 9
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
    · intro i1 _ i2 _ heq
      exact Fin.ext (Fin.mk.inj heq)
    · intro j _
      exact ⟨⟨j.1, lt_of_lt_of_le j.2 hd⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
    · intro i hi
      simp only [dif_pos (Finset.mem_filter.mp hi).2]
  rw [dist_eq_norm, dist_eq_norm]
  nlinarith [norm_nonneg (embed9 x - embed9 y), norm_nonneg (x - y)]

-- Exact spherical orthogonal join geometry in Space d for r^2 < 1/2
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
    · rintro x ⟨a1, ha1, a2, ha2, rfl⟩
      exact hgen_orth_b a1 ha1 a2 ha2 b hb
    · simp
    · intro x1 x2 _ _ h1 h2; rw [inner_add_left, h1, h2, add_zero]
    · intro r x _ h1; rw [real_inner_smul_left, h1, mul_zero]
  have hVB_orth_a : ∀ a ∈ A, ∀ v ∈ VB, ⟪a, v⟫ = 0 := by
    intro a ha v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro y ⟨b1, hb1, b2, hb2, rfl⟩
      exact hgen_orth_a a ha b1 hb1 b2 hb2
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
    have hsum : a = (a - cA) + cA := by abel
    have hn : ‖a‖ ^ 2 = ‖a - cA‖ ^ 2 + ‖cA‖ ^ 2 := by
      conv_lhs => rw [hsum]
      rw [norm_add_sq_real, h0]
      ring
    rw [hnormA a ha] at hn
    simp only [rA2]
    linarith
  have hrB_eq : ∀ b ∈ B, ‖b - cB‖ ^ 2 = rB2 := by
    intro b hb
    have h0 : ⟪b - cB, cB⟫ = 0 := (Submodule.mem_orthogonal VB _).mp hcB_orth_VB (b - cB) (hb_sub_VB b hb)
    have hsum : b = (b - cB) + cB := by abel
    have hn : ‖b‖ ^ 2 = ‖b - cB‖ ^ 2 + ‖cB‖ ^ 2 := by
      conv_lhs => rw [hsum]
      rw [norm_add_sq_real, h0]
      ring
    rw [hnormB b hb] at hn
    simp only [rB2]
    linarith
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
    intro hz
    rw [hz, norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero] at hpyth
    linarith
  have hdisj_AB : Disjoint VA VB := by
    rw [Submodule.disjoint_def]
    intro x hxA hxB
    exact inner_self_eq_zero.mp (hVA_VB_orth x hxA x hxB)
  have hdim_sup : Module.finrank ℝ ↥(VA ⊔ VB) = Module.finrank ℝ VA + Module.finrank ℝ VB := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq VA VB
    rw [disjoint_iff.mp hdisj_AB, finrank_bot, add_zero] at h
    exact h
  have hw_orth_sup : ∀ u ∈ VA ⊔ VB, ⟪u, cA - cB⟫ = 0 := by
    intro u hu
    rcases Submodule.mem_sup.mp hu with ⟨x, hx, y, hy, rfl⟩
    rw [inner_add_left,
      (Submodule.mem_orthogonal VA _).mp hw_orth_VA x hx,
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
    rw [disjoint_iff.mp hdisj_W, finrank_bot, add_zero] at h
    exact h
  have hdim_drop : Module.finrank ℝ VA + Module.finrank ℝ VB + 1 ≤ d := by
    have hle := Submodule.finrank_le ((VA ⊔ VB) ⊔ W)
    rw [finrank_euclideanSpace_fin, hsupW, hdim_sup, hfinW] at hle
    exact hle
  let bA := stdOrthonormalBasis ℝ VA
  let bB := stdOrthonormalBasis ℝ VB
  let φA : Space d → Space (Module.finrank ℝ VA) := fun x =>
    if hx : x - cA ∈ VA then bA.repr ⟨x - cA, hx⟩ else 0
  let φB : Space d → Space (Module.finrank ℝ VB) := fun x =>
    if hx : x - cB ∈ VB then bB.repr ⟨x - cB, hx⟩ else 0
  refine ⟨Module.finrank ℝ VA, Module.finrank ℝ VB, rA2, rB2, φA, φB,
    hrA_nonneg, hrA_le, hrB_nonneg, hrB_le, hdim_drop, ?_, ?_, ?_, ?_⟩
  · intro a ha
    simp only [φA, dif_pos (ha_sub_VA a ha)]
    rw [bA.repr.norm_map]
    exact hrA_eq a ha
  · intro a1 ha1 a2 ha2
    simp only [φA, dif_pos (ha_sub_VA a1 ha1), dif_pos (ha_sub_VA a2 ha2)]
    rw [dist_eq_norm, ← map_sub, bA.repr.norm_map]
    change ‖(a1 - cA) - (a2 - cA)‖ = dist a1 a2
    rw [← dist_eq_norm, dist_sub_right]
  · intro b hb
    simp only [φB, dif_pos (hb_sub_VB b hb)]
    rw [bB.repr.norm_map]
    exact hrB_eq b hb
  · intro b1 hb1 b2 hb2
    simp only [φB, dif_pos (hb_sub_VB b1 hb1), dif_pos (hb_sub_VB b2 hb2)]
    rw [dist_eq_norm, ← map_sub, bB.repr.norm_map]
    change ‖(b1 - cB) - (b2 - cB)‖ = dist b1 b2
    rw [← dist_eq_norm, dist_sub_right]

-- Rosenfeld Bessel-Frobenius bound: alpha(G) <= 2 forces |X| <= 2*(d + 1)
private lemma rosenfeld_no_indep3_card_le {d : ℕ} {r2 : ℝ} {X : Finset (Space d)}
    (hr2 : r2 < (1 : ℝ) / 2)
    (hnorm : ∀ x ∈ X, ‖x‖ ^ 2 = r2)
    (hno3 : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X,
      a ≠ b → a ≠ c → b ≠ c → dist a b = 1 ∨ dist a c = 1 ∨ dist b c = 1) :
    X.card ≤ 2 * (d + 1) := by
  by_cases hne : X.Nonempty
  · let t : ℝ := Real.sqrt (1 - 2 * r2)
    have ht_sq : t ^ 2 = 1 - 2 * r2 := Real.sq_sqrt (by linarith)
    let v : Space d → Space (d + 1) := fun x =>
      (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm
        (fun i => if h : i.1 < d then Real.sqrt 2 * x ⟨i.1, h⟩ else t)
    have hv_inner : ∀ x y : Space d, ⟪v x, v y⟫ = 2 * ⟪x, y⟫ + (1 - 2 * r2) := by
      intro x y
      rw [PiLp.inner_apply, PiLp.inner_apply]
      have hsplit :
          (∑ i : Fin (d + 1), v y i * v x i) =
          (∑ i : Fin d, (Real.sqrt 2 * y i) * (Real.sqrt 2 * x i)) + t * t := by
        rw [Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl (fun i _ => ?_)
          simp only [v, euclid_symm_apply, Fin.val_castSucc, dif_pos i.2, Fin.eta]
        · simp only [v, euclid_symm_apply, Fin.val_last, lt_self_iff_false, dif_neg,
            not_false_eq_true]
      have hR : (∑ i : Fin d, (Real.sqrt 2 * y i) * (Real.sqrt 2 * x i)) =
          2 * ∑ i : Fin d, y i * x i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        calc
          Real.sqrt 2 * y i * (Real.sqrt 2 * x i) = (Real.sqrt 2 * Real.sqrt 2) * (y i * x i) := by ring
          _ = 2 * (y i * x i) := by rw [h2]
      have htt : t * t = 1 - 2 * r2 := by rw [← sq]; exact ht_sq
      simpa only [RCLike.inner_apply, conj_trivial] using by rw [hsplit, hR, htt]
    have hv_norm : ∀ x ∈ X, ‖v x‖ ^ 2 = 1 := by
      intro x hx
      rw [← real_inner_self_eq_norm_sq, hv_inner, real_inner_self_eq_norm_sq, hnorm x hx]
      ring
    have hv_orth : ∀ x ∈ X, ∀ y ∈ X, dist x y = 1 → ⟪v x, v y⟫ = 0 := by
      intro x hx y hy hd
      have h1 : ‖x - y‖ ^ 2 = 1 := by rw [← dist_eq_norm, hd]; norm_num
      have h2 := norm_sub_sq_real x y
      rw [hnorm x hx, hnorm y hy] at h2
      rw [hv_inner]
      linarith
    let S : Fin (d + 1) → Fin (d + 1) → ℝ := fun a b => ∑ x ∈ X, v x a * v x b
    have hFrob_eq :
        (∑ a : Fin (d + 1), ∑ b : Fin (d + 1), (S a b) ^ 2) =
        ∑ x ∈ X, ∑ y ∈ X, ⟪v x, v y⟫ ^ 2 := by
      have hL :
          (∑ a : Fin (d + 1), ∑ b : Fin (d + 1), (S a b) ^ 2) =
          ∑ a : Fin (d + 1), ∑ b : Fin (d + 1),
            ∑ x ∈ X, ∑ y ∈ X, (v x a * v y a) * (v x b * v y b) := by
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
        simp only [S, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
        ring
      rw [hL]
      calc
        (∑ a : Fin (d + 1), ∑ b : Fin (d + 1),
            ∑ x ∈ X, ∑ y ∈ X, (v x a * v y a) * (v x b * v y b))
          = ∑ a : Fin (d + 1), ∑ x ∈ X, ∑ y ∈ X,
              ∑ b : Fin (d + 1), (v x a * v y a) * (v x b * v y b) := by
            refine Finset.sum_congr rfl (fun a _ => ?_)
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
        _ = ∑ x ∈ X, ∑ y ∈ X,
              ∑ a : Fin (d + 1), ∑ b : Fin (d + 1), (v x a * v y a) * (v x b * v y b) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
        _ = ∑ x ∈ X, ∑ y ∈ X, ⟪v x, v y⟫ ^ 2 := by
            refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
            have hfac :
                (∑ a : Fin (d + 1), ∑ b : Fin (d + 1), (v x a * v y a) * (v x b * v y b)) =
                (∑ a : Fin (d + 1), v x a * v y a) ^ 2 := by
              rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl (fun a _ => ?_)
              rw [Finset.mul_sum]
            rw [hfac, PiLp.inner_apply]
            congr 1
            refine Finset.sum_congr rfl (fun a _ => ?_)
            simp only [RCLike.inner_apply, conj_trivial, mul_comm]
    have hTr : (∑ a : Fin (d + 1), S a a) = (X.card : ℝ) := by
      simp only [S]
      rw [Finset.sum_comm]
      calc
        (∑ x ∈ X, ∑ a : Fin (d + 1), v x a * v x a) = ∑ x ∈ X, ‖v x‖ ^ 2 := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          simp [Real.norm_eq_abs, sq]
        _ = ∑ _x ∈ X, (1 : ℝ) := Finset.sum_congr rfl (fun x hx => hv_norm x hx)
        _ = (X.card : ℝ) := by simp
    have hdiag_le : (∑ a : Fin (d + 1), (S a a) ^ 2) ≤
        ∑ a : Fin (d + 1), ∑ b : Fin (d + 1), (S a b) ^ 2 := by
      refine Finset.sum_le_sum (fun a _ => ?_)
      exact Finset.single_le_sum (f := fun b => (S a b) ^ 2)
        (fun b _ => sq_nonneg _) (Finset.mem_univ a)
    have hcs : ((X.card : ℝ) ^ 2) ≤ ((d + 1 : ℕ) : ℝ) * ∑ a : Fin (d + 1), (S a a) ^ 2 := by
      rw [← hTr]
      simpa using (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (d + 1)))) (f := fun a => S a a))
    have hlower : ((X.card : ℝ) ^ 2) ≤ ((d + 1 : ℕ) : ℝ) * ∑ x ∈ X, ∑ y ∈ X, ⟪v x, v y⟫ ^ 2 := by
      rw [← hFrob_eq]
      exact hcs.trans (mul_le_mul_of_nonneg_left hdiag_le (Nat.cast_nonneg _))
    have hrow : ∀ x ∈ X, ∑ y ∈ X, ⟪v x, v y⟫ ^ 2 ≤ 2 := by
      intro x hx
      let Ax : Finset (Space d) := (X.erase x).filter (fun y => dist x y ≠ 1)
      have hAx_orth : ∀ y ∈ Ax, ∀ z ∈ Ax, y ≠ z → ⟪v y, v z⟫ = 0 := by
        intro y hy z hz hyz
        have hy1 := Finset.mem_filter.mp hy
        have hz1 := Finset.mem_filter.mp hz
        have hyX := Finset.mem_erase.mp hy1.1
        have hzX := Finset.mem_erase.mp hz1.1
        have hor := hno3 x hx y hyX.2 z hzX.2 hyX.1.symm hzX.1.symm hyz
        rcases hor with h1 | h2 | h3
        · exact False.elim (hy1.2 h1)
        · exact False.elim (hz1.2 h2)
        · exact hv_orth y hyX.2 z hzX.2 h3
      let w : Space (d + 1) := ∑ y ∈ Ax, ⟪v x, v y⟫ • v y
      have hxw : ⟪v x, w⟫ = ∑ y ∈ Ax, ⟪v x, v y⟫ ^ 2 := by
        simp only [w, inner_sum, real_inner_smul_right, sq]
      have hww : ‖w‖ ^ 2 = ∑ y ∈ Ax, ⟪v x, v y⟫ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [w, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
        refine Finset.sum_congr rfl (fun y hy => ?_)
        have hyX : y ∈ X := (Finset.mem_erase.mp (Finset.mem_filter.mp hy).1).2
        rw [Finset.sum_eq_single y]
        · rw [real_inner_self_eq_norm_sq, hv_norm y hyX]; ring
        · intro z hz hzy
          rw [hAx_orth z hz y hy hzy, mul_zero, mul_zero]
        · intro hyNot; exact False.elim (hyNot hy)
      have hbessel : ∑ y ∈ Ax, ⟪v x, v y⟫ ^ 2 ≤ 1 := by
        have hnn : 0 ≤ ‖v x - w‖ ^ 2 := sq_nonneg _
        rw [norm_sub_sq_real, hv_norm x hx, hxw, hww] at hnn
        linarith
      have hsum_split : ∑ y ∈ X, ⟪v x, v y⟫ ^ 2 = 1 + ∑ y ∈ Ax, ⟪v x, v y⟫ ^ 2 := by
        rw [← Finset.add_sum_erase X (fun y => ⟪v x, v y⟫ ^ 2) hx]
        have hxx : ⟪v x, v x⟫ ^ 2 = 1 := by
          rw [real_inner_self_eq_norm_sq, hv_norm x hx]; norm_num
        rw [hxx]
        congr 1
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) (fun y hy hyNot => ?_)
        have hyX : y ∈ X := Finset.mem_of_mem_erase hy
        have hdist : dist x y = 1 := by
          by_contra hne1
          exact hyNot (Finset.mem_filter.mpr ⟨hy, hne1⟩)
        rw [hv_orth x hx y hyX hdist]
        norm_num
      linarith
    have hupper : ∑ x ∈ X, ∑ y ∈ X, ⟪v x, v y⟫ ^ 2 ≤ 2 * (X.card : ℝ) := by
      calc
        ∑ x ∈ X, ∑ y ∈ X, ⟪v x, v y⟫ ^ 2 ≤ ∑ _x ∈ X, (2 : ℝ) :=
          Finset.sum_le_sum (fun x hx => hrow x hx)
        _ = 2 * (X.card : ℝ) := by simp [mul_comm]
    have hcomb : ((X.card : ℝ) ^ 2) ≤ ((d + 1 : ℕ) : ℝ) * (2 * (X.card : ℝ)) :=
      hlower.trans (mul_le_mul_of_nonneg_left hupper (Nat.cast_nonneg _))
    have hpos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    have hle_real : (X.card : ℝ) ≤ (2 * (d + 1) : ℕ) := by
      push_cast at hcomb ⊢
      nlinarith
    exact Nat.cast_le.mp hle_real
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

-- Triangle-free check when r^2 < 1/3
private lemma triangle_free_of_r2_lt_third {d : ℕ} {r2 : ℝ} {X : Finset (Space d)}
    (hr2 : r2 < (1 : ℝ) / 3)
    (hnorm : ∀ x ∈ X, ‖x‖ ^ 2 = r2) :
    ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, dist a b = 1 → dist a c = 1 → dist b c ≠ 1 := by
  intro a ha b hb c hc hab hac hbc
  have hinner : ∀ u ∈ X, ∀ v ∈ X, dist u v = 1 → ⟪u, v⟫ = r2 - (1 : ℝ) / 2 := by
    intro u hu v hv hd
    have h1 : ‖u - v‖ ^ 2 = 1 := by rw [← dist_eq_norm, hd]; norm_num
    have h2 := norm_sub_sq_real u v
    rw [hnorm u hu, hnorm v hv] at h2
    linarith
  have hnn : 0 ≤ ‖a + b + c‖ ^ 2 := sq_nonneg _
  have hexp : ‖a + b + c‖ ^ 2 =
      ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + 2 * ⟪a, b⟫ + 2 * ⟪a, c⟫ + 2 * ⟪b, c⟫ := by
    rw [norm_add_sq_real (a + b) c, norm_add_sq_real a b, inner_add_left]
    ring
  rw [hexp, hnorm a ha, hnorm b hb, hnorm c hc,
    hinner a ha b hb hab, hinner a ha c hc hac, hinner b hb c hc hbc] at hnn
  linarith

-- Greedy independent-set peeling lower bound for triangle-free graphs
private lemma triangle_free_card_lower {d : ℕ} :
    ∀ (m : ℕ), 2 ≤ m →
      ∀ F : Finset (Space d),
        (∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, dist a b = 1 → dist a c = 1 → dist b c ≠ 1) →
        ¬ SubColorable F m →
        m * (m + 1) / 2 + 2 ≤ F.card := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro F htf hnot
    obtain ⟨F0, hF0sub, hF0not, hF0crit⟩ := exists_minimal_noncolorable F 2 hnot
    have hcrit3 : IsCrit F0 3 := ⟨by omega, hF0not, hF0crit⟩
    have hF0ne : F0.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty.mp hemp] at hF0not
      exact hF0not (subColorable_of_card_le (by simp))
    obtain ⟨x, hx⟩ := hF0ne
    let Nx : Finset (Space d) := F0.filter (fun y => dist x y = 1)
    have hdeg : 2 ≤ Nx.card := crit_deg_ge (by omega) hcrit3 x hx
    have hNx_ind : SubColorable Nx 1 := by
      refine ⟨fun _ => ⟨0, by omega⟩, ?_⟩
      intro u v hd
      exfalso
      have hu := Finset.mem_filter.mp u.2
      have hv := Finset.mem_filter.mp v.2
      exact htf x (hF0sub hx) u.1 (hF0sub hu.1) v.1 (hF0sub hv.1) hu.2 hv.2 hd
    by_contra hlt
    have hF0le4 : F0.card ≤ 4 := by
      have := Finset.card_le_card hF0sub
      omega
    have hRest_le2 : (F0 \ Nx).card ≤ 2 := by
      have hsum : (F0 \ Nx).card + Nx.card = F0.card :=
        Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
      omega
    have hx_rest : x ∈ F0 \ Nx := by
      rw [Finset.mem_sdiff, Finset.mem_filter]
      exact ⟨hx, fun h => by simp at h⟩
    have hRest_ind : SubColorable (F0 \ Nx) 1 := by
      refine ⟨fun _ => ⟨0, by omega⟩, ?_⟩
      intro u v hd
      exfalso
      have hu_ne_v : u.1 ≠ v.1 := by intro h; rw [h] at hd; simp at hd
      by_cases hux : u.1 = x
      · rw [hux] at hd
        have hvF0 : v.1 ∈ F0 := (Finset.mem_sdiff.mp v.2).1
        have hvNot : v.1 ∉ Nx := (Finset.mem_sdiff.mp v.2).2
        exact hvNot (Finset.mem_filter.mpr ⟨hvF0, hd⟩)
      · by_cases hvx : v.1 = x
        · rw [hvx, dist_comm] at hd
          have huF0 : u.1 ∈ F0 := (Finset.mem_sdiff.mp u.2).1
          have huNot : u.1 ∉ Nx := (Finset.mem_sdiff.mp u.2).2
          exact huNot (Finset.mem_filter.mpr ⟨huF0, hd⟩)
        · have hsub3 : ({x, u.1, v.1} : Finset (Space d)) ⊆ F0 \ Nx := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · exact hx_rest
            · exact u.2
            · exact v.2
          have hcard3 : ({x, u.1, v.1} : Finset (Space d)).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hu_ne_v]
            · simp [Ne.symm hux, Ne.symm hvx]
          have hle := Finset.card_le_card hsub3
          omega
    have hU : Nx ∪ (F0 \ Nx) = F0 := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
    exact hF0not (subColorable_join hU hNx_ind hRest_ind)
  | succ m hm ih =>
    intro F htf hnot
    obtain ⟨F0, hF0sub, hF0not, hF0crit⟩ := exists_minimal_noncolorable F (m + 1) hnot
    have hcrit : IsCrit F0 (m + 2) := ⟨by omega, hF0not, hF0crit⟩
    have hF0ne : F0.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty.mp hemp] at hF0not
      exact hF0not (subColorable_of_card_le (by simp))
    obtain ⟨x, hx⟩ := hF0ne
    let Nx : Finset (Space d) := F0.filter (fun y => dist x y = 1)
    have hdeg : m + 1 ≤ Nx.card := crit_deg_ge (by omega) hcrit x hx
    have hNx_ind : SubColorable Nx 1 := by
      refine ⟨fun _ => ⟨0, by omega⟩, ?_⟩
      intro u v hd
      exfalso
      have hu := Finset.mem_filter.mp u.2
      have hv := Finset.mem_filter.mp v.2
      exact htf x (hF0sub hx) u.1 (hF0sub hu.1) v.1 (hF0sub hv.1) hu.2 hv.2 hd
    have hRest_not : ¬ SubColorable (F0 \ Nx) m := by
      intro hcol
      have hU : (F0 \ Nx) ∪ Nx = F0 := Finset.sdiff_union_of_subset (Finset.filter_subset _ _)
      exact hF0not (subColorable_join hU hcol hNx_ind)
    have hRest_tf : ∀ a ∈ F0 \ Nx, ∀ b ∈ F0 \ Nx, ∀ c ∈ F0 \ Nx,
        dist a b = 1 → dist a c = 1 → dist b c ≠ 1 :=
      fun a ha b hb c hc => htf a (hF0sub (Finset.mem_sdiff.mp ha).1)
        b (hF0sub (Finset.mem_sdiff.mp hb).1) c (hF0sub (Finset.mem_sdiff.mp hc).1)
    have hRest_card : m * (m + 1) / 2 + 2 ≤ (F0 \ Nx).card := ih (F0 \ Nx) hRest_tf hRest_not
    have hsum : (F0 \ Nx).card + Nx.card = F0.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have hF0_le : F0.card ≤ F.card := Finset.card_le_card hF0sub
    have hdiv : (m + 1) * (m + 1 + 1) / 2 = m * (m + 1) / 2 + (m + 1) := by
      have heven : 2 ∣ m * (m + 1) := Nat.even_mul_succ_self m |>.two_dvd
      rcases heven with ⟨q, hq⟩
      have h1 : (m + 1) * (m + 1 + 1) = 2 * (q + (m + 1)) := by linarith
      rw [hq, h1]
      omega
    omega

-- Regular simplex saturation: a (d+1)-clique on a sphere in Space d with diam <= 1 equals X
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
      nlinarith [hdiam z hz v (hKsub hv), dist_nonneg (x := z) (y := v)]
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

-- Neighborhood of a vertex on a sphere lies on a smaller-radius sphere in Space (d - 1)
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
    intro h0
    have := hnorm x hx
    rw [h0, norm_zero] at this
    linarith
  have hfinL : Module.finrank ℝ L = 1 := finrank_span_singleton hx_ne
  have hfinH : Module.finrank ℝ H = d - 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal L
    change Module.finrank ℝ L + Module.finrank ℝ H = Module.finrank ℝ (Space d) at hsum
    rw [finrank_euclideanSpace_fin, hfinL] at hsum
    omega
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
      rw [hnorm x hx, hnorm y hyX] at h2
      linarith
    rw [Submodule.mem_orthogonal]
    intro u hu
    rcases Submodule.mem_span_singleton.mp hu with ⟨t, rfl⟩
    rw [real_inner_smul_left, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hnorm x hx, hxy]
    field_simp [hr2_pos.ne']
    ring
  have hy_norm : ∀ y ∈ X.filter (fun z => dist x z = 1), ‖y - cN‖ ^ 2 = rN2 := by
    intro y hy
    have hyX := (Finset.mem_filter.mp hy).1
    have h0 : ⟪cN, y - cN⟫ = 0 := by
      have hcL : cN ∈ L := Submodule.mem_span_singleton.mpr ⟨(r2 - (1 : ℝ) / 2) / r2, rfl⟩
      exact (Submodule.mem_orthogonal L _).mp (hy_memH y hy) cN hcL
    have hsum : y = cN + (y - cN) := by abel
    have hn : ‖y‖ ^ 2 = ‖cN‖ ^ 2 + ‖y - cN‖ ^ 2 := by
      conv_lhs => rw [hsum]
      rw [norm_add_sq_real, h0]
      ring
    have hcN_sq : ‖cN‖ ^ 2 = (r2 - (1 : ℝ) / 2) ^ 2 / r2 := by
      simp only [cN, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hnorm x hx]
      field_simp [hr2_pos.ne']
    rw [hnorm y hyX, hcN_sq] at hn
    simp only [rN2]
    field_simp [hr2_pos.ne'] at hn ⊢
    linarith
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
    rw [h1, bH.repr.norm_map]
    rfl
  refine ⟨rN2, φ, hrN2_lt, ?_, ?_⟩
  · intro y hy
    rw [hφ_norm y (hy_memH y hy), hy_norm y hy]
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
    4 ≤ d → d ≤ 8 →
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
    ∃ c : Space d → Fin (d + 1), ∀ x ∈ X, ∀ y ∈ X, dist x y = 1 → c x ≠ c y

def H4 : Prop :=
  ∀ (d : ℕ) (r2 : ℝ) (X : Finset (Space d)),
    4 ≤ d → d ≤ 7 →
    (1 : ℝ) / 3 ≤ r2 → r2 < (1 : ℝ) / 2 →
    2 * d + 4 ≤ X.card → X.card ≤ d + 11 →
    (∀ x ∈ X, ‖x‖ ^ 2 = r2) →
    (∀ x ∈ X, ∀ y ∈ X, dist x y ≤ 1) →
    (∀ x ∈ X, d + 1 ≤ (X.filter (fun y => dist x y = 1)).card ∧
      (X.filter (fun y => dist x y = 1)).card ≤ X.card - 3) →
    (∀ x ∈ X, ∀ y ∈ X, x ≠ y → ¬ (∀ z ∈ X, dist x z = 1 → dist y z = 1)) →
    (∀ K ⊆ X, (∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist x y = 1) → K.card ≤ d) →
    (∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X,
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ dist a b < 1 ∧ dist a c < 1 ∧ dist b c < 1) →
    (¬ ∃ A B : Finset (Space d),
      A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = X ∧
      ∀ a ∈ A, ∀ b ∈ B, dist a b = 1) →
    (∀ X' ⊂ X, ∃ c : Space d → Fin (d + 1), ∀ x ∈ X', ∀ y ∈ X', dist x y = 1 → c x ≠ c y) →
    ∃ c : Space d → Fin (d + 1), ∀ x ∈ X, ∀ y ∈ X, dist x y = 1 → c x ≠ c y

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4
  have hgallai : ∀ (d : ℕ) (hd : d ≤ 9) (k : ℕ) (F : Finset (Space d)),
      2 ≤ k → F.card ≤ 2 * k - 2 → IsCrit F k →
      ∃ A B : Finset (Space d),
        A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = F ∧
        ∀ a ∈ A, ∀ b ∈ B, dist a b = 1 := by
    intro d hd k F hk hcard hcrit
    have hinj : Function.Injective (embed9 (d := d)) := by
      intro x y hxy
      exact dist_eq_zero.mp (by rw [← embed9_dist hd x y, hxy, dist_self])
    let F9 : Finset (Space 9) := F.image embed9
    have hF9_card : F9.card ≤ 2 * k - 2 := by
      rw [Finset.card_image_of_injective F hinj]; exact hcard
    have hF9_not : ¬ ∃ c : Space 9 → Fin (k - 1), ∀ x ∈ F9, ∀ y ∈ F9, dist x y = 1 → c x ≠ c y := by
      intro hcol
      apply hcrit.2.1
      exact subColorable_of_isom_image embed9 (fun x _ y _ => embed9_dist hd x y)
        ((subColorable_iff_ext (by omega)).mpr hcol)
    have hF9_crit : ∀ S ⊂ F9,
        ∃ c : Space 9 → Fin (k - 1), ∀ x ∈ S, ∀ y ∈ S, dist x y = 1 → c x ≠ c y := by
      intro S hss
      let F1 : Finset (Space d) := F.filter (fun x => embed9 x ∈ S)
      have hF1_sub : F1 ⊆ F := Finset.filter_subset _ _
      have hF1_img : F1.image embed9 = S := by
        ext z
        simp only [Finset.mem_image, F1, Finset.mem_filter]
        constructor
        · rintro ⟨a, ⟨_, haz⟩, rfl⟩; exact haz
        · intro hz
          rcases Finset.mem_image.mp (hss.subset hz) with ⟨a, ha, rfl⟩
          exact ⟨a, ⟨ha, hz⟩, rfl⟩
      have hF1_ss : F1 ⊂ F := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨hF1_sub, fun heq => ?_⟩
        apply hss.ne
        rw [← hF1_img, heq]
      have hcol1 : SubColorable F1 (k - 1) := hcrit.2.2 F1 hF1_ss
      have hcolS : SubColorable S (k - 1) := by
        rw [← hF1_img]
        exact subColorable_image_of_isom embed9 (fun x _ y _ => embed9_dist hd x y) hcol1
      exact (subColorable_iff_ext (by omega)).mp hcolS
    obtain ⟨A9, B9, hA9_ne, hB9_ne, hdisj9, hU9, hjoin9⟩ := h2 k F9 hk hF9_card hF9_not hF9_crit
    let A : Finset (Space d) := F.filter (fun x => embed9 x ∈ A9)
    let B : Finset (Space d) := F.filter (fun x => embed9 x ∈ B9)
    refine ⟨A, B, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨z, hz⟩ := hA9_ne
      have hzF9 : z ∈ F9 := hU9 ▸ Finset.mem_union_left B9 hz
      rcases Finset.mem_image.mp hzF9 with ⟨a, ha, rfl⟩
      exact ⟨a, Finset.mem_filter.mpr ⟨ha, hz⟩⟩
    · obtain ⟨z, hz⟩ := hB9_ne
      have hzF9 : z ∈ F9 := hU9 ▸ Finset.mem_union_right A9 hz
      rcases Finset.mem_image.mp hzF9 with ⟨b, hb, rfl⟩
      exact ⟨b, Finset.mem_filter.mpr ⟨hb, hz⟩⟩
    · rw [Finset.disjoint_left]
      intro x hxA hxB
      exact Finset.disjoint_left.mp hdisj9 (Finset.mem_filter.mp hxA).2 (Finset.mem_filter.mp hxB).2
    · ext x
      simp only [Finset.mem_union, A, B, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        have hmem : embed9 x ∈ A9 ∪ B9 := hU9.symm ▸ Finset.mem_image_of_mem embed9 hx
        rcases Finset.mem_union.mp hmem with hA | hB
        · exact Or.inl ⟨hx, hA⟩
        · exact Or.inr ⟨hx, hB⟩
    · intro a ha b hb
      rw [← embed9_dist hd a b]
      exact hjoin9 (embed9 a) (Finset.mem_filter.mp ha).2 (embed9 b) (Finset.mem_filter.mp hb).2
  have hmain_ind :
      ∀ d : ℕ, d ≤ 8 →
        ∀ (r2 : ℝ) (X : Finset (Space d)),
          r2 < (1 : ℝ) / 2 →
          X.card ≤ d + 11 →
          (∀ x ∈ X, ‖x‖ ^ 2 = r2) →
          (∀ x ∈ X, ∀ y ∈ X, dist x y ≤ 1) →
          SubColorable X (d + 1) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro hd8 r2 X hr2_lt hcard hnorm hdiam
      by_cases hr2_q : r2 < (1 : ℝ) / 4
      · exact subColorable_le (by omega) (subColorable_of_r2_lt_quarter hr2_q hnorm)
      have hr2_ge_q : (1 : ℝ) / 4 ≤ r2 := by linarith
      match d with
      | 0 =>
        have hle1 : X.card ≤ 1 := by
          have hsub : X.card ≤ Fintype.card (Space 0) := Finset.card_le_univ X
          have hc1 : Fintype.card (Space 0) = 1 := Fintype.card_unique
          omega
        exact subColorable_of_card_le hle1
      | 1 =>
        exact subColorable_of_card_le (sphere1_card_le_two hnorm)
      | 2 =>
        exact subColorable_of_deg_le 2 X (sphere2_deg_le_two (by linarith) hnorm)
      | 3 =>
        exact (subColorable_iff_ext (by omega)).mpr (h1 r2 X hr2_ge_q hr2_lt hnorm hdiam)
      | d' + 4 =>
        let dim : ℕ := d' + 4
        by_contra hnot
        obtain ⟨X0, hX0sub, hX0not, hX0crit⟩ := exists_minimal_noncolorable X (dim + 1) hnot
        have hX0_card_le : X0.card ≤ dim + 11 := (Finset.card_le_card hX0sub).trans hcard
        have hX0_norm : ∀ x ∈ X0, ‖x‖ ^ 2 = r2 := fun x hx => hnorm x (hX0sub hx)
        have hX0_diam : ∀ x ∈ X0, ∀ y ∈ X0, dist x y ≤ 1 :=
          fun x hx y hy => hdiam x (hX0sub hx) y (hX0sub hy)
        have hcrit : IsCrit X0 (dim + 2) := ⟨by omega, hX0not, hX0crit⟩
        have hnojoin : ¬ ∃ A B : Finset (Space dim),
            A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = X0 ∧
            ∀ a ∈ A, ∀ b ∈ B, dist a b = 1 := by
          rintro ⟨A, B, hA_ne, hB_ne, hdisj, hU, hAB⟩
          obtain ⟨kA, kB, hksum, hcritA, hcritB⟩ := crit_join_split hcrit hA_ne hB_ne hdisj hU hAB
          have hcardAB : A.card + B.card = X0.card := by
            rw [← Finset.card_union_of_disjoint hdisj, hU]
          have hA_le : A.card ≤ kA + 9 := by
            have := crit_card_ge hcritB; omega
          have hB_le : B.card ≤ kB + 9 := by
            have := crit_card_ge hcritA; omega
          have hA_sub : A ⊆ X0 := hU ▸ Finset.subset_union_left
          have hB_sub : B ⊆ X0 := hU ▸ Finset.subset_union_right
          obtain ⟨dA, dB, rA2, rB2, φA, φB, _, hrA_le, _, hrB_le, hdim_drop,
              hnormA', hdistA', hnormB', hdistB'⟩ :=
            spherical_orthogonal_join_geometry A B hr2_lt hA_ne hB_ne
              (fun a ha => hX0_norm a (hA_sub ha))
              (fun b hb => hX0_norm b (hB_sub hb)) hAB
          have hbound_fac :
              ∀ (df : ℕ) (rf2 : ℝ) (Y : Finset (Space dim)) (kf : ℕ) (φ : Space dim → Space df),
                df < dim → rf2 < (1 : ℝ) / 2 → Y ⊆ X0 → IsCrit Y kf → Y.card ≤ kf + 9 →
                (∀ y ∈ Y, ‖φ y‖ ^ 2 = rf2) →
                (∀ y1 ∈ Y, ∀ y2 ∈ Y, dist (φ y1) (φ y2) = dist y1 y2) →
                kf ≤ df + 1 := by
            intro df rf2 Y kf φ hdf hrf hYsub hcritY hYle hφn hφd
            have hφ_inj : Set.InjOn φ (Y : Set (Space dim)) := by
              intro x hx y hy hxy
              exact dist_eq_zero.mp (by rw [← hφd x hx y hy, hxy, dist_self])
            let Y' : Finset (Space df) := Y.image φ
            have hY'_card : Y'.card = Y.card := Finset.card_image_of_injOn hφ_inj
            have hY'_norm : ∀ z ∈ Y', ‖z‖ ^ 2 = rf2 := by
              intro z hz; rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩; exact hφn y hy
            have hY'_diam : ∀ z1 ∈ Y', ∀ z2 ∈ Y', dist z1 z2 ≤ 1 := by
              intro z1 hz1 z2 hz2
              rcases Finset.mem_image.mp hz1 with ⟨y1, hy1, rfl⟩
              rcases Finset.mem_image.mp hz2 with ⟨y2, hy2, rfl⟩
              rw [hφd y1 hy1 y2 hy2]
              exact hX0_diam y1 (hYsub hy1) y2 (hYsub hy2)
            by_contra hgt
            let s : ℕ := kf - (df + 2)
            have hnot_ms : ¬ SubColorable Y' ((df + 1) + s) := by
              have heq : (df + 1) + s = kf - 1 := by omega
              rw [heq]
              intro hcol
              exact hcritY.2.1 (subColorable_of_isom_image φ hφd hcol)
            obtain ⟨Y1, hY1sub, hY1card, hY1not⟩ := exists_trim_noncolorable s Y' (df + 1) hnot_ms
            have hY1_le : Y1.card ≤ df + 11 := by omega
            have hcolY1 : SubColorable Y1 (df + 1) :=
              ih df hdf (by omega) rf2 Y1 hrf hY1_le
                (fun z hz => hY'_norm z (hY1sub hz))
                (fun z1 hz1 z2 hz2 => hY'_diam z1 (hY1sub hz1) z2 (hY1sub hz2))
            exact hY1not hcolY1
          have hkA_le := hbound_fac dA rA2 A kA φA (by omega) (by linarith) hA_sub hcritA hA_le hnormA' hdistA'
          have hkB_le := hbound_fac dB rB2 B kB φB (by omega) (by linarith) hB_sub hcritB hB_le hnormB' hdistB'
          omega
        have hcard_ge : 2 * dim + 3 ≤ X0.card := by
          by_contra hlt
          exact hnojoin (hgallai dim (by omega) (dim + 2) X0 (by omega) (by omega) hcrit)
        have hind3 : ∃ a ∈ X0, ∃ b ∈ X0, ∃ c ∈ X0,
            a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ dist a b < 1 ∧ dist a c < 1 ∧ dist b c < 1 := by
          by_contra hno3
          have hno3' : ∀ a ∈ X0, ∀ b ∈ X0, ∀ c ∈ X0,
              a ≠ b → a ≠ c → b ≠ c → dist a b = 1 ∨ dist a c = 1 ∨ dist b c = 1 := by
            intro a ha b hb c hc hab hac hbc
            by_contra hall
            push Not at hall
            exact hno3 ⟨a, ha, b, hb, c, hc, hab, hac, hbc,
              lt_of_le_of_ne (hX0_diam a ha b hb) hall.1,
              lt_of_le_of_ne (hX0_diam a ha c hc) hall.2.1,
              lt_of_le_of_ne (hX0_diam b hb c hc) hall.2.2⟩
          have hle := rosenfeld_no_indep3_card_le hr2_lt hX0_norm hno3'
          omega
        have hr2_third : (1 : ℝ) / 3 ≤ r2 := by
          by_contra hlt
          push Not at hlt
          have htf := triangle_free_of_r2_lt_third hlt hX0_norm
          have hlb := triangle_free_card_lower (dim + 1) (by omega) X0 htf hX0not
          have hbig : dim + 12 ≤ (dim + 1) * (dim + 1 + 1) / 2 + 2 := by
            have h1 : 2 * (dim + 10) ≤ (dim + 1) * (dim + 1 + 1) := by
              have h4 : 4 ≤ dim := by omega
              nlinarith
            omega
          omega
        have hclique_le : ∀ K ⊆ X0, (∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist x y = 1) → K.card ≤ dim := by
          intro K hKsub hKcl
          by_contra hgt
          have hge : dim + 1 ≤ K.card := by omega
          obtain ⟨K0, hK0sub, hK0card⟩ := Finset.exists_subset_card_eq hge
          have hEq := clique_saturation (by omega) (hK0sub.trans hKsub) hK0card hX0_norm hX0_diam
            (fun x hx y hy => hKcl x (hK0sub hx) y (hK0sub hy))
          rw [hEq, hK0card] at hcard_ge
          omega
        have hdeg_ge : ∀ x ∈ X0, dim + 1 ≤ (X0.filter (fun y => dist x y = 1)).card :=
          crit_deg_ge (by omega) hcrit
        have hdeg_le : ∀ x ∈ X0, (X0.filter (fun y => dist x y = 1)).card ≤ X0.card - 3 := by
          intro x hx
          let Nx : Finset (Space dim) := X0.filter (fun y => dist x y = 1)
          have hNx_sub : Nx ⊆ X0.erase x := by
            intro y hy
            have hy1 := Finset.mem_filter.mp hy
            refine Finset.mem_erase.mpr ⟨?_, hy1.1⟩
            intro heq; rw [heq] at hy1; simp at hy1
          have hNx_le1 : Nx.card ≤ X0.card - 1 := by
            have := Finset.card_le_card hNx_sub
            rw [Finset.card_erase_of_mem hx] at this
            exact this
          by_contra hgt
          change ¬ Nx.card ≤ X0.card - 3 at hgt
          by_cases h1 : Nx.card = X0.card - 1
          · have hNx_eq : Nx = X0.erase x :=
              Finset.eq_of_subset_of_card_le hNx_sub (by rw [Finset.card_erase_of_mem hx]; omega)
            apply hnojoin
            refine ⟨{x}, Nx, Finset.singleton_nonempty x,
              Finset.card_pos.mp (by have := hdeg_ge x hx; omega), ?_, ?_, ?_⟩
            · rw [hNx_eq]; simp
            · rw [hNx_eq, Finset.singleton_union, Finset.insert_erase hx]
            · intro a ha b hb
              rw [Finset.mem_singleton.mp ha]
              exact (Finset.mem_filter.mp hb).2
          · have h2 : Nx.card = X0.card - 2 := by omega
            have hRest_card : (X0 \ Nx).card = 2 := by
              have hsum := Finset.card_sdiff_add_card_eq_card (show Nx ⊆ X0 from Finset.filter_subset _ _)
              omega
            obtain ⟨u, v, huv, hRest_eq⟩ := Finset.card_eq_two.mp hRest_card
            have hx_rest : x ∈ X0 \ Nx := by
              rw [Finset.mem_sdiff, Finset.mem_filter]; exact ⟨hx, fun h => by simp at h⟩
            have hRest_ind : SubColorable (X0 \ Nx) 1 := by
              refine ⟨fun _ => ⟨0, by omega⟩, ?_⟩
              rintro ⟨a, ha⟩ ⟨b, hb⟩ hd
              dsimp only at hd
              exfalso
              have ha_mem : a = u ∨ a = v := by
                have h' : a ∈ ({u, v} : Finset (Space dim)) := hRest_eq ▸ ha
                simpa only [Finset.mem_insert, Finset.mem_singleton] using h'
              have hb_mem : b = u ∨ b = v := by
                have h' : b ∈ ({u, v} : Finset (Space dim)) := hRest_eq ▸ hb
                simpa only [Finset.mem_insert, Finset.mem_singleton] using h'
              have hx_mem : x = u ∨ x = v := by
                have h' : x ∈ ({u, v} : Finset (Space dim)) := hRest_eq ▸ hx_rest
                simpa only [Finset.mem_insert, Finset.mem_singleton] using h'
              have hab_ne : a ≠ b := by intro h; rw [h] at hd; simp at hd
              have haux : ∀ y ∈ X0 \ Nx, dist x y ≠ 1 := by
                intro y hy hdy
                exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hy).1, hdy⟩)
              rcases hx_mem with rfl | rfl
              · rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl
                · exact hab_ne rfl
                · exact haux b hb hd
                · exact haux a ha (by rw [dist_comm]; exact hd)
                · exact hab_ne rfl
              · rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl
                · exact hab_ne rfl
                · exact haux a ha (by rw [dist_comm]; exact hd)
                · exact haux b hb hd
                · exact hab_ne rfl
            obtain ⟨rN2, φN, hrN2_lt, hφN_norm, hφN_dist⟩ :=
              neighborhood_sphere_embed (by omega) (by linarith) hr2_lt hx hX0_norm
            have hφN_inj : Set.InjOn φN (Nx : Set (Space dim)) := by
              intro a ha b hb hEq
              exact dist_eq_zero.mp (by rw [← hφN_dist a ha b hb, hEq, dist_self])
            let Nx' : Finset (Space (dim - 1)) := Nx.image φN
            have hNx'_card : Nx'.card ≤ (dim - 1) + 11 := by
              rw [Finset.card_image_of_injOn hφN_inj]; omega
            have hNx'_norm : ∀ z ∈ Nx', ‖z‖ ^ 2 = rN2 := by
              intro z hz; rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩; exact hφN_norm y hy
            have hNx'_diam : ∀ z1 ∈ Nx', ∀ z2 ∈ Nx', dist z1 z2 ≤ 1 := by
              intro z1 hz1 z2 hz2
              rcases Finset.mem_image.mp hz1 with ⟨y1, hy1, rfl⟩
              rcases Finset.mem_image.mp hz2 with ⟨y2, hy2, rfl⟩
              rw [hφN_dist y1 hy1 y2 hy2]
              exact hX0_diam y1 (Finset.mem_filter.mp hy1).1 y2 (Finset.mem_filter.mp hy2).1
            have hNx'_col : SubColorable Nx' ((dim - 1) + 1) :=
              ih (dim - 1) (by omega) (by omega) rN2 Nx' hrN2_lt hNx'_card hNx'_norm hNx'_diam
            have hNx_col : SubColorable Nx dim := by
              have h1 := subColorable_of_isom_image φN hφN_dist hNx'_col
              have heq : (dim - 1) + 1 = dim := by omega
              rwa [heq] at h1
            have hU : Nx ∪ (X0 \ Nx) = X0 :=
              Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
            exact hX0not (subColorable_join hU hNx_col hRest_ind)
        have hndom := crit_ndom (by omega) hcrit
        have hcrit_ext : ∀ X' ⊂ X0,
            ∃ c : Space dim → Fin (dim + 1), ∀ x ∈ X', ∀ y ∈ X', dist x y = 1 → c x ≠ c y :=
          fun X' hss => (subColorable_iff_ext (by omega)).mp (hX0crit X' hss)
        by_cases hbdry : X0.card = 2 * dim + 3
        · have hdeg_bdry : ∀ x ∈ X0, dim + 1 ≤ (X0.filter (fun y => dist x y = 1)).card ∧
              (X0.filter (fun y => dist x y = 1)).card ≤ 2 * dim := by
            intro x hx
            exact ⟨hdeg_ge x hx, by have := hdeg_le x hx; omega⟩
          have hcol := h3 dim r2 X0 (by omega) hd8 hr2_third hr2_lt hbdry hX0_norm hX0_diam
            hdeg_bdry hndom hclique_le hind3 hnojoin hcrit_ext
          exact hX0not ((subColorable_iff_ext (by omega)).mpr hcol)
        · have hge24 : 2 * dim + 4 ≤ X0.card := by omega
          have hdim7 : dim ≤ 7 := by omega
          have hdeg_int : ∀ x ∈ X0, dim + 1 ≤ (X0.filter (fun y => dist x y = 1)).card ∧
              (X0.filter (fun y => dist x y = 1)).card ≤ X0.card - 3 :=
            fun x hx => ⟨hdeg_ge x hx, hdeg_le x hx⟩
          have hcol := h4 dim r2 X0 (by omega) hdim7 hr2_third hr2_lt hge24 hX0_card_le
            hX0_norm hX0_diam hdeg_int hndom hclique_le hind3 hnojoin hcrit_ext
          exact hX0not ((subColorable_iff_ext (by omega)).mpr hcol)
  intro d r2 X hd4 hd8 _ hr2_lt hcard hnorm hdiam _
  exact (subColorable_iff_ext (by omega)).mp (hmain_ind d hd8 r2 X hr2_lt hcard hnorm hdiam)

end OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1
