import OMAReductions.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3

open Metric Finset OMA.S_mo_196319
open scoped Classical

private def Assignment (α β : Type) [DecidableEq β]
    (N : α → Finset β) (R : α → α → Prop) : Prop :=
  ∃ f : α → Option (Option β),
    (∀ a b, f a = some (some b) → b ∈ N a) ∧
    (∀ a, f a = some none → N a = ∅) ∧
    (∀ a b c, f a = some (some c) → f b = some (some c) → a = b) ∧
    (∀ a b, a ≠ b → f a = none → f b = none → R a b)

private lemma finish_assignment {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (N : α → Finset β) (R : α → α → Prop)
    (hα : Fintype.card α ≤ 4) (hβ : Fintype.card β = 5)
    (hcover : ∀ b, ∃ a, b ∈ N a)
    {T : Finset α} {b : β} (hN : T.biUnion N = {b})
    {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hT : T = {x, y, z})
    (hx : b ∈ N x) (hy : N y = ∅ ∨ R y z ∧ R z y) :
    Assignment α β N R := by
  have hTcard : T.card = 3 := card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, hT⟩
  obtain ⟨b', _, hbb'⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({b} : Finset β).card < (univ : Finset β).card by simp [hβ])
  have hne : b' ≠ b := fun h => hbb' (mem_singleton.mpr h)
  obtain ⟨a', ha'⟩ := hcover b'
  have haT : a' ∉ T := fun h => hbb' (hN ▸ mem_biUnion.mpr ⟨a', h, ha'⟩)
  have huniq (a : α) (ha : a ∉ T) : a = a' := by
    have hc : Tᶜ.card ≤ 1 := by rw [Finset.card_compl, hTcard]; omega
    exact (Finset.card_le_one.mp hc) _ (by simpa using ha) _ (by simpa using haT)
  let f (a : α) : Option (Option β) :=
    if a ∉ T then some (some b')
    else if a = x then some (some b)
    else if a = y ∧ N y = ∅ then some none else none
  have fout (u : α) (h : u ∉ T) : f u = some (some b') := by
    simp only [f, if_pos h]
  have ffirst (u : α) (hu : u ∈ T) (he : u = x) : f u = some (some b) := by
    simp only [f, if_neg (not_not_intro hu), if_pos he]
  have fother (u : α) (hu : u ∈ T) (he : u ≠ x) :
      f u = if u = y ∧ N y = ∅ then some none else none := by
    simp only [f, if_neg (not_not_intro hu), if_neg he]
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro a c hc
    by_cases h : a ∈ T
    · by_cases hax : a = x
      · rw [ffirst a h hax] at hc
        rw [hax, ← Option.some.inj (Option.some.inj hc)]
        exact hx
      · rw [fother a h hax] at hc
        split at hc <;> simp at hc
    · rw [fout a h] at hc
      rw [huniq a h, ← Option.some.inj (Option.some.inj hc)]
      exact ha'
  · intro a hc
    by_cases h : a ∈ T
    · by_cases hax : a = x
      · rw [ffirst a h hax] at hc
        simp at hc
      · rw [fother a h hax] at hc
        split at hc
        · rename_i happ
          exact happ.1.symm ▸ happ.2
        · contradiction
    · rw [fout a h] at hc
      simp at hc
  · intro a d c hac hdc
    have helper (u : α) (huc : f u = some (some c)) :
        (u = a' ∧ c = b') ∨ (u = x ∧ c = b) := by
      by_cases h : u ∈ T
      · by_cases hux : u = x
        · rw [ffirst u h hux] at huc
          exact Or.inr ⟨hux, (Option.some.inj (Option.some.inj huc)).symm⟩
        · rw [fother u h hux] at huc
          split at huc <;> simp at huc
      · rw [fout u h] at huc
        exact Or.inl ⟨huniq u h, (Option.some.inj (Option.some.inj huc)).symm⟩
    rcases helper a hac with ha | ha <;> rcases helper d hdc with hd | hd
    · exact ha.1.trans hd.1.symm
    · exact False.elim (hne (ha.2.symm.trans hd.2))
    · exact False.elim (hne (hd.2.symm.trans ha.2))
    · exact ha.1.trans hd.1.symm
  · intro a d had ha hd
    have helper (u : α) (hu : f u = none) : u = y ∧ N y ≠ ∅ ∨ u = z := by
      have h : u ∈ T := by
        by_contra hh
        simp [f, hh] at hu
      have h' : u ≠ x := by
        rintro rfl
        simp [f, h] at hu
      rcases (show u = x ∨ u = y ∨ u = z from by simpa [hT] using h) with hu' | hu' | hu'
      · exact False.elim (h' hu')
      · left
        refine ⟨hu', fun he => ?_⟩
        rw [fother u h h', if_pos ⟨hu', he⟩] at hu
        contradiction
      · exact Or.inr hu'
    rcases helper a ha with ⟨rfl, hn⟩ | rfl <;> rcases helper d hd with ⟨rfl, hn'⟩ | rfl
    · exact False.elim (had rfl)
    · exact (hy.resolve_left hn).1
    · exact (hy.resolve_left hn').2
    · exact False.elim (had rfl)

private theorem assignment {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (N : α → Finset β) (R : α → α → Prop)
    (hα : Fintype.card α ≤ 4) (hβ : Fintype.card β = 5)
    (hcover : ∀ b, ∃ a, b ∈ N a)
    (hzero : ∀ a d, N a = ∅ → N d = ∅ → a = d)
    (hsym : ∀ a d, R a d → R d a)
    (hshort : ∀ a d c, a ≠ d → a ≠ c → d ≠ c →
      ((N a ∪ N d) ∪ N c).card ≤ 1 → R a d ∨ R a c ∨ R d c) :
    Assignment α β N R := by
  let P (a : α) : Finset (Option β) := insert none ((N a).image some)
  by_cases hall : ∀ T : Finset α, T.card ≤ (T.biUnion P).card
  · obtain ⟨f, hf, hm⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' P).mp hall
    have hmap : Function.Injective (Option.map (fun b : β => some b)) := by
      intro a b hab
      cases a <;> cases b <;> simpa using hab
    refine ⟨fun a => (f a).map some, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      cases h : f a with
      | none => simp [h] at hab
      | some c =>
        have hc : c = b := by simpa [h] using hab
        subst c
        simpa [P, h] using hm a
    · intro a h
      cases he : f a <;> simp [he] at h
    · intro a d c ha hd
      exact hf (hmap (ha.trans hd.symm))
    · intro a d had ha hd
      exact False.elim (had (hf (hmap (ha.trans hd.symm))))
  · push Not at hall
    obtain ⟨T, hT⟩ := hall
    have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    have hP : T.biUnion P = insert none ((T.biUnion N).image some) := by
      ext o
      cases o
      · obtain ⟨a, ha⟩ := hTne
        exact iff_of_true (mem_biUnion.mpr ⟨a, ha, by simp [P]⟩) (by simp)
      · simp [P, Finset.mem_biUnion]
    rw [hP, Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ (Option.some_injective _)] at hT
    have hTle : T.card ≤ 4 := (Finset.card_le_univ T).trans (by simpa using hα)
    have hNne : (T.biUnion N).Nonempty := by
      by_contra! hn
      have hh := hn
      have hsub (a) (ha : a ∈ T) : N a = ∅ :=
        Finset.subset_empty.mp (hh ▸ Finset.subset_biUnion_of_mem N ha)
      have hle : T.card ≤ 1 := Finset.card_le_one.mpr (fun a ha d hd => hzero a d (hsub a ha) (hsub d hd))
      omega
    have hNpos := Finset.card_pos.mpr hNne
    have hlt : T.card < Fintype.card α := by
      apply lt_of_le_of_ne
      · simpa using Finset.card_le_univ T
      · intro he
        have hU : T = univ := Finset.eq_univ_of_card T he
        have hN : T.biUnion N = univ := by
          ext b
          obtain ⟨a, ha⟩ := hcover b
          simp only [Finset.mem_univ, iff_true]
          exact mem_biUnion.mpr ⟨a, hU ▸ mem_univ a, ha⟩
        rw [hN, Finset.card_univ, hβ] at hT
        omega
    have hTcard : T.card = 3 := by omega
    have hUcard : (T.biUnion N).card = 1 := by omega
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hUcard
    obtain ⟨a, d, c, had, hac, hdc, hT'⟩ := Finset.card_eq_three.mp hTcard
    have hval (v) (hv : v ∈ T) (hne : N v ≠ ∅) : b ∈ N v := by
      obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have he := Finset.mem_singleton.mp (hb ▸ mem_biUnion.mpr ⟨v, hv, hz⟩)
      exact he ▸ hz
    have haT : a ∈ T := by simp [hT']
    have hdT : d ∈ T := by simp [hT']
    have hcT : c ∈ T := by simp [hT']
    by_cases ha : N a = ∅
    · exact finish_assignment N R hα hβ hcover hb had.symm hdc hac (by rw [hT']; ext i; simp; tauto)
        (hval d hdT (fun hd => had (hzero a d ha hd))) (Or.inl ha)
    by_cases hd : N d = ∅
    · exact finish_assignment N R hα hβ hcover hb had hac hdc hT'
        (hval a haT ha) (Or.inl hd)
    by_cases hc : N c = ∅
    · exact finish_assignment N R hα hβ hcover hb hac had hdc.symm (by rw [hT']; ext i; simp; tauto)
        (hval a haT ha) (Or.inl hc)
    have hUc : ((N a ∪ N d) ∪ N c).card ≤ 1 := by
      rw [← hUcard]
      apply Finset.card_le_card
      intro b' hb'
      simp only [Finset.mem_union] at hb'
      rcases hb' with (h | h) | h
      · exact Finset.mem_biUnion.mpr ⟨a, haT, h⟩
      · exact Finset.mem_biUnion.mpr ⟨d, hdT, h⟩
      · exact Finset.mem_biUnion.mpr ⟨c, hcT, h⟩
    rcases hshort a d c had hac hdc hUc with h | h | h
    · exact finish_assignment N R hα hβ hcover hb hac.symm hdc.symm had (by rw [hT']; ext i; simp; tauto)
        (hval c hcT hc) (Or.inr ⟨h, hsym a d h⟩)
    · exact finish_assignment N R hα hβ hcover hb had.symm hdc hac (by rw [hT']; ext i; simp; tauto)
        (hval d hdT hd) (Or.inr ⟨h, hsym a c h⟩)
    · exact finish_assignment N R hα hβ hcover hb had hac hdc hT'
        (hval a haT ha) (Or.inr ⟨h, hsym d c h⟩)

private def FiveBlockColoring : Prop :=
  ∀ X B C U : Finset (Space 7),
    B ⊆ X → C ⊆ X → U ⊆ X → Disjoint B U → Disjoint C U →
    B.card = 5 → 5 ≤ C.card → U.card ≤ 4 →
    (∀ a ∈ X, ∀ b ∈ X, dist a b ≤ 1) →
    (∀ K ⊆ X, (∀ a ∈ K, ∀ b ∈ K, a ≠ b → dist a b = 1) → K.card < 7) →
    (∀ K ⊆ X, (∀ a ∈ K, ∀ b ∈ K, dist a b < 1) → K.card < 7) →
    (∀ a ∈ B, ∀ b ∈ B, a ≠ b → dist a b = 1) →
    (∀ a ∈ B, ∀ c ∈ C, dist a c = 1) →
    (∀ b ∈ B, ∃ u ∈ U, dist u b < 1) →
    ∃ f : Space 7 → Fin 7, ∀ a ∈ (B ∪ C) ∪ U, ∀ b ∈ (B ∪ C) ∪ U, dist a b = 1 → f a ≠ f b

private theorem five_block_coloring : FiveBlockColoring := by
  intro X B C U hB hC hU hBU hCU hBc hCc hUc hd hcl hs hBB hBC hcover
  let N (u : U) : Finset B := Finset.univ.filter (fun b => dist u.val b.val < 1)
  have hN (u : U) (b : B) : b ∈ N u ↔ dist u.val b.val < 1 := by simp [N]
  let Z := X.filter (fun z => ∀ b ∈ B, dist b z = 1)
  have hZshort (x) (hx : x ∈ Z) (y) (hy : y ∈ Z) : dist x y < 1 := by
    have hx' := Finset.mem_filter.mp hx
    have hy' := Finset.mem_filter.mp hy
    apply lt_of_le_of_ne (hd x hx'.1 y hy'.1)
    intro hxy
    have hne : x ≠ y := by rintro rfl; simp at hxy
    have hxn : x ∉ B := by intro hh; simpa using hx'.2 x hh
    have hyn : y ∉ B := by intro hh; simpa using hy'.2 y hh
    let K := insert x (insert y B)
    have hK : K ⊆ X := by simp [K, Finset.insert_subset_iff, hx'.1, hy'.1, hB]
    have hkk := hcl K hK (by
      intro a ha b hb hab
      simp only [K, Finset.mem_insert] at ha hb
      rcases ha with rfl | rfl | ha <;> rcases hb with rfl | rfl | hb
      · exact (hab rfl).elim
      · exact hxy
      · rw [_root_.dist_comm]; exact hx'.2 _ hb
      · rwa [_root_.dist_comm]
      · exact (hab rfl).elim
      · rw [_root_.dist_comm]; exact hy'.2 _ hb
      · exact hx'.2 _ ha
      · exact hy'.2 _ ha
      · exact hBB _ ha _ hb hab)
    have hc : K.card = 7 := by
      rw [Finset.card_insert_of_notMem (by simp [hne, hxn]), Finset.card_insert_of_notMem hyn, hBc]
    omega
  have hCZ : C ⊆ Z := fun x hx => Finset.mem_filter.mpr ⟨hC hx, fun b hb => hBC b hb x hx⟩
  have hzeroZ (u : U) (hu : N u = ∅) : u.val ∈ Z := by
    refine Finset.mem_filter.mpr ⟨hU u.prop, ?_⟩
    intro b hb
    rw [_root_.dist_comm]
    refine le_antisymm (hd _ (hU u.prop) _ (hB hb)) (le_of_not_gt (fun h => ?_))
    have hm := (hN u ⟨b, hb⟩).mpr h
    rw [hu] at hm
    exact notMem_empty _ hm
  have hzero (u v : U) (hu : N u = ∅) (hv : N v = ∅) : u = v := by
    apply Subtype.ext
    by_contra hne
    have huC : u.val ∉ C := fun h => Finset.disjoint_left.mp hCU h u.prop
    have hvC : v.val ∉ C := fun h => Finset.disjoint_left.mp hCU h v.prop
    let K := insert u.val (insert v.val C)
    have hKZ : K ⊆ Z := by
      simp [K, Finset.insert_subset_iff, hzeroZ u hu, hzeroZ v hv, hCZ]
    have hbound := hs K (hKZ.trans (Finset.filter_subset _ _))
      (fun x hx y hy => hZshort x (hKZ hx) y (hKZ hy))
    have hc : K.card = C.card + 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hne, huC]), Finset.card_insert_of_notMem hvC]
    omega
  have htri (u v w : U) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
      (hn : ((N u ∪ N v) ∪ N w).card ≤ 1) :
      dist u.val v.val < 1 ∨ dist u.val w.val < 1 ∨ dist v.val w.val < 1 := by
    by_contra! h
    let L := ((N u ∪ N v) ∪ N w).image Subtype.val
    let B' := B \ L
    have hL : L ⊆ B := by
      rintro x hx
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hx
      exact b.prop
    have hLc : L.card ≤ 1 := Finset.card_image_le.trans hn
    have hB'c : 4 ≤ B'.card := by
      rw [Finset.card_sdiff_of_subset hL, hBc]
      omega
    have hcross (a : U) (ha : a = u ∨ a = v ∨ a = w) (b : Space 7) (hb : b ∈ B') :
        dist a.val b = 1 := by
      have hbb := Finset.mem_sdiff.mp hb
      apply le_antisymm (hd _ (hU a.prop) _ (hB hbb.1))
      apply le_of_not_gt
      intro hh
      have hm := (hN a ⟨b, hbb.1⟩).mpr hh
      apply hbb.2
      apply Finset.mem_image.mpr
      refine ⟨⟨b, hbb.1⟩, ?_, rfl⟩
      rcases ha with rfl | rfl | rfl <;> simp [hm]
    let Q : Finset (Space 7) := {u.val, v.val, w.val}
    have hQU : Q ⊆ U := by simp [Q, insert_subset_iff, u.prop, v.prop, w.prop]
    have hQcard : Q.card = 3 := Finset.card_eq_three.mpr ⟨_, _, _,
      fun he => huv (Subtype.ext he), fun he => huw (Subtype.ext he),
      fun he => hvw (Subtype.ext he), rfl⟩
    have hQQ (a : Space 7) (ha : a ∈ Q) (b : Space 7) (hb : b ∈ Q) (hab : a ≠ b) : dist a b = 1 := by
      have hUV := le_antisymm (hd _ (hU u.prop) _ (hU v.prop)) h.1
      have hUW := le_antisymm (hd _ (hU u.prop) _ (hU w.prop)) h.2.1
      have hVW := le_antisymm (hd _ (hU v.prop) _ (hU w.prop)) h.2.2
      simp only [Q, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      all_goals first | exact (hab rfl).elim | assumption | (rw [_root_.dist_comm]; assumption)
    have hdis : Disjoint B' Q := hBU.mono Finset.sdiff_subset hQU
    have hmax := hcl (B' ∪ Q) (Finset.union_subset (Finset.sdiff_subset.trans hB) (hQU.trans hU)) (by
      intro a ha b hb hab
      rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
      · exact hBB _ (Finset.mem_sdiff.mp ha).1 _ (Finset.mem_sdiff.mp hb).1 hab
      · rw [_root_.dist_comm]
        simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl | rfl
        · exact hcross u (Or.inl rfl) _ ha
        · exact hcross v (Or.inr (Or.inl rfl)) _ ha
        · exact hcross w (Or.inr (Or.inr rfl)) _ ha
      · simp only [Q, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl
        · exact hcross u (Or.inl rfl) _ hb
        · exact hcross v (Or.inr (Or.inl rfl)) _ hb
        · exact hcross w (Or.inr (Or.inr rfl)) _ hb
      · exact hQQ _ ha _ hb hab)
    rw [Finset.card_union_of_disjoint hdis, hQcard] at hmax
    omega
  obtain ⟨assign, hassign, hnone, hinj, hpair⟩ :=
    assignment N (fun a b => dist a.val b.val < 1) (by simpa) (by simpa)
      (fun b => by
        obtain ⟨u, hu, hr⟩ := hcover b.val b.prop
        exact ⟨⟨u, hu⟩, (hN _ _).mpr hr⟩)
      hzero (fun a b h => by rwa [_root_.dist_comm]) htri
  let f (a : Space 7) : Option (Option B) :=
    if hb : a ∈ B then some (some ⟨a, hb⟩)
    else if hu : a ∈ U then assign ⟨a, hu⟩ else some none
  have hc : Fintype.card (Option (Option B)) = 7 := by simp [Fintype.card_option, hBc]
  let e := (Fintype.equivFin (Option (Option B))).trans (finCongr hc)
  have hmatch (a : Space 7) (ha : a ∈ (B ∪ C) ∪ U) (b : B)
      (he : f a = some (some b)) : a = b.val ∨ dist a b.val < 1 := by
    by_cases hb : a ∈ B
    · exact Or.inl (congrArg Subtype.val (by simpa [f, hb] using he : (⟨a, hb⟩ : B) = b))
    · by_cases hu : a ∈ U
      · exact Or.inr ((hN ⟨a, hu⟩ b).mp (hassign _ _ (by simpa [f, hb, hu] using he)))
      · simp [f, hb, hu] at he
  have hCcol (a : Space 7) (ha : a ∈ (B ∪ C) ∪ U) (he : f a = some none) : a ∈ Z := by
    by_cases hb : a ∈ B
    · simp [f, hb] at he
    · by_cases hu : a ∈ U
      · exact hzeroZ ⟨a, hu⟩ (hnone _ (by simpa [f, hb, hu] using he))
      · exact hCZ (by simpa [hb, hu] using ha)
  refine ⟨fun a => e (f a), fun a ha b hb hh he => ?_⟩
  have heq := e.injective he
  cases hfb : f b with
  | none =>
    have hfa := heq.trans hfb
    have hmem (z : Space 7) (h : f z = none) : ∃ hz : z ∈ U, assign ⟨z, hz⟩ = none := by
      by_cases hzB : z ∈ B
      · simp [f, hzB] at h
      · by_cases hzU : z ∈ U
        · exact ⟨hzU, by simpa [f, hzB, hzU] using h⟩
        · simp [f, hzB, hzU] at h
    obtain ⟨haU, hfaU⟩ := hmem a hfa
    obtain ⟨hbU, hfbU⟩ := hmem b hfb
    have hne : (⟨a, haU⟩ : U) ≠ ⟨b, hbU⟩ := by
      intro h
      have hab : a = b := congrArg Subtype.val h
      rw [hab, _root_.dist_self] at hh
      norm_num at hh
    exact (hpair _ _ hne hfaU hfbU).ne hh
  | some col =>
    have hfa := heq.trans hfb
    cases col with
    | none => exact (hZshort _ (hCcol _ ha hfa) _ (hCcol _ hb hfb)).ne hh
    | some c =>
      by_cases haB : a ∈ B
      · have ha' : a = c.val := congrArg Subtype.val (by simpa [f, haB] using hfa : (⟨a, haB⟩ : B) = c)
        rcases hmatch b hb c hfb with hb' | hb'
        · rw [ha', hb', _root_.dist_self] at hh; norm_num at hh
        · rw [ha', _root_.dist_comm] at hh; exact hb'.ne hh
      by_cases hbB : b ∈ B
      · have hb' : b = c.val := congrArg Subtype.val (by simpa [f, hbB] using hfb : (⟨b, hbB⟩ : B) = c)
        rcases hmatch a ha c hfa with ha' | ha'
        · rw [ha', hb', _root_.dist_self] at hh; norm_num at hh
        · rw [hb'] at hh; exact ha'.ne hh
      have haU : a ∈ U := by
        by_contra hn
        simp [f, haB, hn] at hfa
      have hbU : b ∈ U := by
        by_contra hn
        simp [f, hbB, hn] at hfb
      have hEq := hinj ⟨a, haU⟩ ⟨b, hbU⟩ c
        (by simpa [f, haB, haU] using hfa) (by simpa [f, hbB, hbU] using hfb)
      have hab : a = b := congrArg Subtype.val hEq
      rw [hab, _root_.dist_self] at hh
      norm_num at hh

end OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3

theorem OMA.solution : OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1.H3 :=
  OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3.five_block_coloring
