import OMAReductions.R_Erdos64_erdos_64_R3_H1_R1_H1_R3_H2_R1
import Mathlib

/-!
# Erdős 64, step `Erdos64.erdos_64.R3.H1.R1.H1.R3.H2.R1.H1`

Direct structural proof (no cap-split or certificate needed):
1. Let `x` be a degree-3 vertex whose neighbours all have degree > 3, and let `(z, S)` be the
   separator guaranteed by the hypothesis, with `T = V \ (S ∪ {x, z})`.
2. Let `u` be the unique neighbour of `x` in `S`. Then `deg(u) ≥ 4` and `N(u) ⊆ S ∪ {x, z}`.
   - If `¬ G.Adj u z`, then `N(u) ⊆ (S \ {u}) ∪ {x}`, so `4 ≤ |S|`.
   - If `G.Adj u z`, then `4 ≤ |S| + 1` so `|S| ≥ 3`. If `|S| = 3`, then since `|N(z) ∩ S| = 2`,
     the unique vertex `w ∈ S \ N(z)` satisfies `w ≠ u`, hence `¬ G.Adj w x` and `¬ G.Adj w z`,
     so `N(w) ⊆ S \ {w}` gives `deg(w) ≤ 2`, contradicting `minDegree ≥ 3`. Thus `|S| ≥ 4`.
3. Every neighbour of a vertex in `T` lies in `T ∪ {x, z}`. Since `deg(x) = 3` and `|N(x) ∩ S| = 1`:
   - If `G.Adj x z`, then `x` has a neighbour `v ∈ T`. Both `deg(v) ≥ 4` and `deg(z) ≥ 4`, so
     `¬ G.Adj v z` (every edge has a degree-3 endpoint). Hence `N(v) ⊆ (T \ {v}) ∪ {x}`, giving `|T| ≥ 4`.
   - If `¬ G.Adj x z`, then `x` has two distinct neighbours `v₁, v₂ ∈ T`. Both have degree ≥ 4,
     so `¬ G.Adj v₁ v₂`. Hence `N(v₁) ⊆ (T \ {v₁, v₂}) ∪ {x, z}`, giving `|T| ≥ 4`.
4. Thus `|V| = |S| + |T| + 2 ≥ 10`. Together with `|V| ≤ 10`, this forces `|S| = 4` (and `|V| = 10`,
   so `n ≤ 9` is vacuous).
5. With `|S| = 4`, a 4-cycle is forced directly inside `S ∪ {z}`:
   - If `¬ G.Adj u z`, then `N(u) ⊆ (S \ {u}) ∪ {x}` of size 4 forces `S \ {u} ⊆ N(u)`.
     Since `|N(z) ∩ S| = 2` and `u ∉ N(z)`, two distinct vertices `a, b ∈ N(z) ∩ S` form the
     4-cycle `u - a - z - b - u`.
   - If `G.Adj u z`, then `S \ (N(z) ∩ S)` has size 2 (say `w₁ ≠ w₂`) and `(N(z) ∩ S) \ {u}`
     has a vertex `w₃`. Neither `w₁` nor `w₂` is adjacent to `x` or `z`, so each has
     `N(wᵢ) ⊆ S \ {wᵢ}` of size 3, forcing `N(wᵢ) = S \ {wᵢ}`. Thus `u - w₁ - w₃ - w₂ - u` is a 4-cycle.
-/

-- PROVENANCE by Grace

open SimpleGraph Finset

private lemma mk_c4_walk {V : Type} (G : SimpleGraph V) {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) :
    ∃ (k : ℕ) (v : V) (w : G.Walk v v), 2 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k := by
  refine ⟨2, a,
    SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc
      (SimpleGraph.Walk.cons hcd (SimpleGraph.Walk.cons hda SimpleGraph.Walk.nil))),
    le_rfl, ?_, rfl⟩
  have h1 : a ≠ b := hab.ne
  have h2 : b ≠ c := hbc.ne
  have h3 : c ≠ d := hcd.ne
  have h4 : d ≠ a := hda.ne
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp [SimpleGraph.Walk.edges, h1, h2, h3, h4, hac, hbd, h1.symm, h4.symm, hac.symm]
  · simp
  · simp [SimpleGraph.Walk.support, List.nodup_cons]
    exact ⟨⟨h2, hbd, h1.symm⟩, ⟨h3, hac.symm⟩, h4⟩

theorem OMA.solution :
    OMA.R_Erdos64_erdos_64_R3_H1_R1_H1_R3_H2_R1.H1 := by
  intro V G _ _ hcard hmin _ hdeg3 ⟨x, hxdeg, hxnbr⟩ hsep
  classical
  have hdeg_ge3 : ∀ v : V, 3 ≤ G.degree v := fun v => le_trans hmin (G.minDegree_le_degree v)
  obtain ⟨z, S, hzx, _, hxS, hzS, _, hSclosed, hxScard, hzScard⟩ := hsep x hxdeg hxnbr
  let Sf : Finset V := S.toFinset
  let Tf : Finset V := Finset.univ \ (Sf ∪ {x, z})
  have hxSf : x ∉ Sf := by simp [Sf, hxS]
  have hzSf : z ∉ Sf := by simp [Sf, hzS]
  have hxz_disj : Disjoint Sf ({x, z} : Finset V) := by
    rw [Finset.disjoint_right]
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> assumption
  have hcard_xz : ({x, z} : Finset V).card = 2 :=
    Finset.card_pair hzx.symm
  have hcard_union : (Sf ∪ {x, z}).card = Sf.card + 2 := by
    rw [Finset.card_union_of_disjoint hxz_disj, hcard_xz]
  have hVcard : Fintype.card V = Sf.card + Tf.card + 2 := by
    have hsub : Sf ∪ {x, z} ⊆ Finset.univ := Finset.subset_univ _
    have hTf : Tf.card = Fintype.card V - (Sf ∪ {x, z}).card := by
      simp only [Tf, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have hle : (Sf ∪ {x, z}).card ≤ Fintype.card V := by
      simpa [Finset.card_univ] using Finset.card_le_card hsub
    omega
  -- Helper: adjacency of a ∈ Sf stays in Sf ∪ {x, z}
  have hSadj : ∀ a ∈ Sf, ∀ b, G.Adj a b → b ∈ Sf ∨ b = x ∨ b = z := by
    intro a ha b hab
    have := hSclosed a (Set.mem_toFinset.mp ha) b hab
    simpa [Sf] using this
  -- Unique neighbour u of x in Sf
  have hxScard' : ((G.neighborFinset x).filter (· ∈ Sf)).card = 1 := by
    convert hxScard using 2
    ext v; simp [Sf]
  obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hxScard'
  have hu_mem : u ∈ (G.neighborFinset x).filter (· ∈ Sf) := by rw [hu_eq]; simp
  have hxu : G.Adj x u := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_filter.mp hu_mem).1
  have huSf : u ∈ Sf := (Finset.mem_filter.mp hu_mem).2
  have hudeg : 4 ≤ G.degree u := hxnbr u hxu
  have hx_only_u : ∀ w ∈ Sf, G.Adj x w → w = u := by
    intro w hw hxw
    have : w ∈ (G.neighborFinset x).filter (· ∈ Sf) :=
      Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hxw, hw⟩
    rw [hu_eq, Finset.mem_singleton] at this
    exact this
  -- Neighbours of z in Sf
  let NzS : Finset V := (G.neighborFinset z).filter (· ∈ Sf)
  have hNzScard : NzS.card = 2 := by
    convert hzScard using 2
    ext v; simp [NzS, Sf]
  have hNzS_sub : NzS ⊆ Sf := fun v hv => (Finset.mem_filter.mp hv).2
  -- Step 1: |Sf| ≥ 4
  have hSf_ge4 : 4 ≤ Sf.card := by
    by_cases huz : G.Adj u z
    · -- First |Sf| ≥ 3
      have hNu_sub : G.neighborFinset u ⊆ insert x (insert z (Sf.erase u)) := by
        intro b hb
        have hub : G.Adj u b := (SimpleGraph.mem_neighborFinset _ _ _).mp hb
        rcases hSadj u huSf b hub with hbS | rfl | rfl
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨hub.ne.symm, hbS⟩))
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have hle1 : G.degree u ≤ (insert x (insert z (Sf.erase u))).card := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_le_card hNu_sub
      have hle2 : (insert x (insert z (Sf.erase u))).card ≤ Sf.card + 1 := by
        have h1 : (insert x (insert z (Sf.erase u))).card ≤ (insert z (Sf.erase u)).card + 1 :=
          Finset.card_insert_le _ _
        have h2 : (insert z (Sf.erase u)).card ≤ (Sf.erase u).card + 1 :=
          Finset.card_insert_le _ _
        have h3 : (Sf.erase u).card = Sf.card - 1 := Finset.card_erase_of_mem huSf
        have h4 : 1 ≤ Sf.card := Finset.card_pos.mpr ⟨u, huSf⟩
        omega
      have hSf_ge3 : 3 ≤ Sf.card := by omega
      by_contra hlt
      have hSf_eq3 : Sf.card = 3 := by omega
      have hdiff_pos : 0 < (Sf \ NzS).card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hNzS_sub, hSf_eq3, hNzScard]; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hdiff_pos
      have hwSf : w ∈ Sf := (Finset.mem_sdiff.mp hw).1
      have hwNz : w ∉ NzS := (Finset.mem_sdiff.mp hw).2
      have hwz : ¬ G.Adj w z := by
        intro h
        exact hwNz (Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h.symm, hwSf⟩)
      have hwu : w ≠ u := fun h => hwz (h ▸ huz)
      have hwx : ¬ G.Adj w x := fun h => hwu (hx_only_u w hwSf h.symm)
      have hNw_sub : G.neighborFinset w ⊆ Sf.erase w := by
        intro b hb
        have hwb : G.Adj w b := (SimpleGraph.mem_neighborFinset _ _ _).mp hb
        rcases hSadj w hwSf b hwb with hbS | rfl | rfl
        · exact Finset.mem_erase.mpr ⟨hwb.ne.symm, hbS⟩
        · exact False.elim (hwx hwb)
        · exact False.elim (hwz hwb)
      have hdegw : G.degree w ≤ 2 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        calc (G.neighborFinset w).card ≤ (Sf.erase w).card := Finset.card_le_card hNw_sub
          _ = Sf.card - 1 := Finset.card_erase_of_mem hwSf
          _ = 2 := by omega
      have := hdeg_ge3 w
      omega
    · have hNu_sub : G.neighborFinset u ⊆ insert x (Sf.erase u) := by
        intro b hb
        have hub : G.Adj u b := (SimpleGraph.mem_neighborFinset _ _ _).mp hb
        rcases hSadj u huSf b hub with hbS | rfl | rfl
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hub.ne.symm, hbS⟩)
        · exact Finset.mem_insert_self _ _
        · exact False.elim (huz hub)
      have hle1 : G.degree u ≤ (insert x (Sf.erase u)).card := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_le_card hNu_sub
      have hle2 : (insert x (Sf.erase u)).card ≤ Sf.card := by
        have h1 : (insert x (Sf.erase u)).card ≤ (Sf.erase u).card + 1 := Finset.card_insert_le _ _
        have h2 : (Sf.erase u).card = Sf.card - 1 := Finset.card_erase_of_mem huSf
        have h3 : 1 ≤ Sf.card := Finset.card_pos.mpr ⟨u, huSf⟩
        omega
      omega
  -- Helper: adjacency of a ∈ Tf stays in Tf ∪ {x, z}
  have hTadj : ∀ a ∈ Tf, ∀ b, G.Adj a b → b ∈ Tf ∨ b = x ∨ b = z := by
    intro a ha b hab
    by_cases hbS : b ∈ Sf
    · exfalso
      have ha_not : a ∉ Sf ∪ {x, z} := (Finset.mem_sdiff.mp ha).2
      rcases hSadj b hbS a hab.symm with haS | rfl | rfl
      · exact ha_not (Finset.mem_union_left _ haS)
      · exact ha_not (Finset.mem_union_right _ (by simp))
      · exact ha_not (Finset.mem_union_right _ (by simp))
    · by_cases hbx : b = x
      · exact Or.inr (Or.inl hbx)
      · by_cases hbz : b = z
        · exact Or.inr (Or.inr hbz)
        · left
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
          simp [hbS, hbx, hbz]
  -- Step 2: |Tf| ≥ 4
  have hNx_out_card : ((G.neighborFinset x).filter (· ∉ Sf)).card = 2 := by
    have hdisj : Disjoint ((G.neighborFinset x).filter (· ∈ Sf)) ((G.neighborFinset x).filter (· ∉ Sf)) :=
      Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
    have hunion : (G.neighborFinset x).filter (· ∈ Sf) ∪ (G.neighborFinset x).filter (· ∉ Sf) = G.neighborFinset x := by
      ext v; simp; tauto
    have hsum : ((G.neighborFinset x).filter (· ∈ Sf)).card + ((G.neighborFinset x).filter (· ∉ Sf)).card =
        (G.neighborFinset x).card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    rw [SimpleGraph.card_neighborFinset_eq_degree, hxdeg, hxScard'] at hsum
    omega
  have hTf_ge4 : 4 ≤ Tf.card := by
    by_cases hxz : G.Adj x z
    · -- x has a neighbour v ∈ Tf
      have hz_in : z ∈ (G.neighborFinset x).filter (· ∉ Sf) :=
        Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hxz, hzSf⟩
      have herase_pos : 0 < (((G.neighborFinset x).filter (· ∉ Sf)).erase z).card := by
        rw [Finset.card_erase_of_mem hz_in, hNx_out_card]; omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp herase_pos
      have hvz : v ≠ z := (Finset.mem_erase.mp hv).1
      have hv_f := Finset.mem_filter.mp (Finset.mem_erase.mp hv).2
      have hxv : G.Adj x v := (SimpleGraph.mem_neighborFinset _ _ _).mp hv_f.1
      have hvSf : v ∉ Sf := hv_f.2
      have hvTf : v ∈ Tf := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
        simp [hvSf, hxv.ne.symm, hvz]
      have hvdeg : 4 ≤ G.degree v := hxnbr v hxv
      have hzdeg : 4 ≤ G.degree z := hxnbr z hxz
      have hvz_nadj : ¬ G.Adj v z := by
        intro h
        rcases hdeg3 v z h with h3 | h3 <;> omega
      have hNv_sub : G.neighborFinset v ⊆ insert x (Tf.erase v) := by
        intro b hb
        have hvb : G.Adj v b := (SimpleGraph.mem_neighborFinset _ _ _).mp hb
        rcases hTadj v hvTf b hvb with hbT | rfl | rfl
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hvb.ne.symm, hbT⟩)
        · exact Finset.mem_insert_self _ _
        · exact False.elim (hvz_nadj hvb)
      have hle1 : G.degree v ≤ (insert x (Tf.erase v)).card := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_le_card hNv_sub
      have hle2 : (insert x (Tf.erase v)).card ≤ Tf.card := by
        have h1 : (insert x (Tf.erase v)).card ≤ (Tf.erase v).card + 1 := Finset.card_insert_le _ _
        have h2 : (Tf.erase v).card = Tf.card - 1 := Finset.card_erase_of_mem hvTf
        have h3 : 1 ≤ Tf.card := Finset.card_pos.mpr ⟨v, hvTf⟩
        omega
      omega
    · -- x has two distinct neighbours v₁, v₂ ∈ Tf
      obtain ⟨v₁, v₂, hv12, hv_eq⟩ := Finset.card_eq_two.mp hNx_out_card
      have hv1_f : v₁ ∈ (G.neighborFinset x).filter (· ∉ Sf) := by rw [hv_eq]; simp
      have hv2_f : v₂ ∈ (G.neighborFinset x).filter (· ∉ Sf) := by rw [hv_eq]; simp
      have hxv1 : G.Adj x v₁ := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_filter.mp hv1_f).1
      have hxv2 : G.Adj x v₂ := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_filter.mp hv2_f).1
      have hv1Sf : v₁ ∉ Sf := (Finset.mem_filter.mp hv1_f).2
      have hv2Sf : v₂ ∉ Sf := (Finset.mem_filter.mp hv2_f).2
      have hv1z : v₁ ≠ z := fun h => hxz (h ▸ hxv1)
      have hv2z : v₂ ≠ z := fun h => hxz (h ▸ hxv2)
      have hv1Tf : v₁ ∈ Tf := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hv1Sf, hxv1.ne.symm, hv1z]⟩
      have hv2Tf : v₂ ∈ Tf := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hv2Sf, hxv2.ne.symm, hv2z]⟩
      have hv1deg : 4 ≤ G.degree v₁ := hxnbr v₁ hxv1
      have hv2deg : 4 ≤ G.degree v₂ := hxnbr v₂ hxv2
      have hv12_nadj : ¬ G.Adj v₁ v₂ := by
        intro h
        rcases hdeg3 v₁ v₂ h with h3 | h3 <;> omega
      have hNv1_sub : G.neighborFinset v₁ ⊆ insert x (insert z ((Tf.erase v₁).erase v₂)) := by
        intro b hb
        have hvb : G.Adj v₁ b := (SimpleGraph.mem_neighborFinset _ _ _).mp hb
        rcases hTadj v₁ hv1Tf b hvb with hbT | rfl | rfl
        · have hbv2 : b ≠ v₂ := fun h => hv12_nadj (h ▸ hvb)
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨hbv2, Finset.mem_erase.mpr ⟨hvb.ne.symm, hbT⟩⟩))
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have hle1 : G.degree v₁ ≤ (insert x (insert z ((Tf.erase v₁).erase v₂))).card := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_le_card hNv1_sub
      have hv2_in_e : v₂ ∈ Tf.erase v₁ := Finset.mem_erase.mpr ⟨hv12.symm, hv2Tf⟩
      have hle2 : (insert x (insert z ((Tf.erase v₁).erase v₂))).card ≤ Tf.card := by
        have h1 : (insert x (insert z ((Tf.erase v₁).erase v₂))).card ≤
            (insert z ((Tf.erase v₁).erase v₂)).card + 1 := Finset.card_insert_le _ _
        have h2 : (insert z ((Tf.erase v₁).erase v₂)).card ≤ ((Tf.erase v₁).erase v₂).card + 1 :=
          Finset.card_insert_le _ _
        have h3 : ((Tf.erase v₁).erase v₂).card = (Tf.erase v₁).card - 1 :=
          Finset.card_erase_of_mem hv2_in_e
        have h4 : (Tf.erase v₁).card = Tf.card - 1 := Finset.card_erase_of_mem hv1Tf
        have h5 : 2 ≤ Tf.card := by
          have : ({v₁, v₂} : Finset V) ⊆ Tf := by
            intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl <;> assumption
          simpa [Finset.card_pair hv12] using Finset.card_le_card this
        omega
      omega
  -- Step 3: Force |Sf| = 4
  have hSf_eq4 : Sf.card = 4 := by omega
  -- Step 4: Construct a 4-cycle inside Sf ∪ {z}
  by_cases huz : G.Adj u z
  · -- Case u ~ z: W = Sf  NzS has size 2, and (NzS  {u}) has size 1
    have hWcard : (Sf \ NzS).card = 2 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hNzS_sub, hSf_eq4, hNzScard]
    obtain ⟨w₁, w₂, hw12, hW_eq⟩ := Finset.card_eq_two.mp hWcard
    have hu_NzS : u ∈ NzS :=
      Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr huz.symm, huSf⟩
    have hNzS_e : (NzS.erase u).card = 1 := by
      rw [Finset.card_erase_of_mem hu_NzS, hNzScard]
    obtain ⟨w₃, hw3_eq⟩ := Finset.card_eq_one.mp hNzS_e
    have hw3_mem : w₃ ∈ NzS.erase u := by rw [hw3_eq]; simp
    have hw3u : w₃ ≠ u := (Finset.mem_erase.mp hw3_mem).1
    have hw3Sf : w₃ ∈ Sf := hNzS_sub (Finset.mem_erase.mp hw3_mem).2
    -- For any w ∈ Sf  NzS, N(w) = Sf.erase w
    have hW_full : ∀ w ∈ Sf \ NzS, ∀ y ∈ Sf, y ≠ w → G.Adj w y := by
      intro w hw y hy hyw
      have hwSf : w ∈ Sf := (Finset.mem_sdiff.mp hw).1
      have hwNz : w ∉ NzS := (Finset.mem_sdiff.mp hw).2
      have hwz : ¬ G.Adj w z := fun h =>
        hwNz (Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h.symm, hwSf⟩)
      have hwu : w ≠ u := fun h => hwz (h ▸ huz)
      have hwx : ¬ G.Adj w x := fun h => hwu (hx_only_u w hwSf h.symm)
      have hNw_sub : G.neighborFinset w ⊆ Sf.erase w := by
        intro b hb
        have hwb : G.Adj w b := (SimpleGraph.mem_neighborFinset _ _ _).mp hb
        rcases hSadj w hwSf b hwb with hbS | rfl | rfl
        · exact Finset.mem_erase.mpr ⟨hwb.ne.symm, hbS⟩
        · exact False.elim (hwx hwb)
        · exact False.elim (hwz hwb)
      have hNw_eq : G.neighborFinset w = Sf.erase w := by
        apply Finset.eq_of_subset_of_card_le hNw_sub
        rw [Finset.card_erase_of_mem hwSf, hSf_eq4, SimpleGraph.card_neighborFinset_eq_degree]
        exact hdeg_ge3 w
      have hy_in : y ∈ G.neighborFinset w := by
        rw [hNw_eq]; exact Finset.mem_erase.mpr ⟨hyw, hy⟩
      exact (SimpleGraph.mem_neighborFinset _ _ _).mp hy_in
    have hw1_W : w₁ ∈ Sf \ NzS := by rw [hW_eq]; simp
    have hw2_W : w₂ ∈ Sf \ NzS := by rw [hW_eq]; simp
    have hw1_ne_u : u ≠ w₁ := fun h => (Finset.mem_sdiff.mp hw1_W).2 (h ▸ hu_NzS)
    have hw2_ne_u : u ≠ w₂ := fun h => (Finset.mem_sdiff.mp hw2_W).2 (h ▸ hu_NzS)
    have hw3_NzS : w₃ ∈ NzS := (Finset.mem_erase.mp hw3_mem).2
    have hw3_ne_w1 : w₃ ≠ w₁ := fun h => (Finset.mem_sdiff.mp hw1_W).2 (h ▸ hw3_NzS)
    have hw3_ne_w2 : w₃ ≠ w₂ := fun h => (Finset.mem_sdiff.mp hw2_W).2 (h ▸ hw3_NzS)
    exact mk_c4_walk G
      (hW_full w₁ hw1_W u huSf hw1_ne_u).symm
      (hW_full w₁ hw1_W w₃ hw3Sf hw3_ne_w1)
      (hW_full w₂ hw2_W w₃ hw3Sf hw3_ne_w2).symm
      (hW_full w₂ hw2_W u huSf hw2_ne_u)
      hw3u.symm hw12
  · -- Case ¬ u ~ z: N(u) = insert x (Sf.erase u), and NzS = {a, b} ⊆ Sf.erase u
    have hNu_sub : G.neighborFinset u ⊆ insert x (Sf.erase u) := by
      intro b hb
      have hub : G.Adj u b := (SimpleGraph.mem_neighborFinset _ _ _).mp hb
      rcases hSadj u huSf b hub with hbS | rfl | rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hub.ne.symm, hbS⟩)
      · exact Finset.mem_insert_self _ _
      · exact False.elim (huz hub)
    have hNu_eq : G.neighborFinset u = insert x (Sf.erase u) := by
      apply Finset.eq_of_subset_of_card_le hNu_sub
      have hx_not : x ∉ Sf.erase u := fun h => hxSf (Finset.mem_erase.mp h).2
      rw [Finset.card_insert_of_notMem hx_not, Finset.card_erase_of_mem huSf, hSf_eq4,
        SimpleGraph.card_neighborFinset_eq_degree]
      exact hudeg
    obtain ⟨a, b, hab, hNzS_eq⟩ := Finset.card_eq_two.mp hNzScard
    have ha_Nz : a ∈ NzS := by rw [hNzS_eq]; simp
    have hb_Nz : b ∈ NzS := by rw [hNzS_eq]; simp
    have hza : G.Adj z a := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_filter.mp ha_Nz).1
    have hzb : G.Adj z b := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_filter.mp hb_Nz).1
    have haSf : a ∈ Sf := (Finset.mem_filter.mp ha_Nz).2
    have hbSf : b ∈ Sf := (Finset.mem_filter.mp hb_Nz).2
    have hau : a ≠ u := fun h => huz (h ▸ hza.symm)
    have hbu : b ≠ u := fun h => huz (h ▸ hzb.symm)
    have hua : G.Adj u a := by
      have : a ∈ G.neighborFinset u := by
        rw [hNu_eq]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hau, haSf⟩)
      exact (SimpleGraph.mem_neighborFinset _ _ _).mp this
    have hub : G.Adj u b := by
      have : b ∈ G.neighborFinset u := by
        rw [hNu_eq]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hbu, hbSf⟩)
      exact (SimpleGraph.mem_neighborFinset _ _ _).mp this
    have huz_ne : u ≠ z := fun h => hzSf (h ▸ huSf)
    exact mk_c4_walk G hua hza.symm hzb hub.symm huz_ne hab
