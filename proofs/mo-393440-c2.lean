import OMAStatements.S_mo_393440_c2

open Finset

section Helpers

private def segSet {m n : ℕ} (s : Fin n → Fin m) (p : ℕ × ℕ) : Finset (Fin m) :=
  univ.filter fun a : Fin m => ∃ k : Fin n, p.1 ≤ k.val ∧ k.val < p.2 ∧ s k = a

private def nonEmptyPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (range (n + 1) ×ˢ range (n + 1)).filter fun p => p.1 < p.2

private lemma subsets_eq_insert_empty {m n : ℕ} (s : Fin n → Fin m) :
    OMA.S_mo_393440_c2.subsets s = insert ∅ ((nonEmptyPairs n).image (segSet s)) := by
  ext A
  simp only [OMA.S_mo_393440_c2.subsets, nonEmptyPairs, segSet, mem_image, mem_filter,
    mem_product, mem_range, mem_insert]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hab⟩, rfl⟩
    by_cases hlt : a < b
    · right; exact ⟨(a, b), ⟨⟨ha, hb⟩, hlt⟩, rfl⟩
    · left
      have hab_eq : a = b := by omega
      subst hab_eq
      ext x; simp
      intro k hk1 hk2; omega
  · rintro (rfl | ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hlt⟩, rfl⟩)
    · refine ⟨(0, 0), ⟨⟨by omega, by omega⟩, le_rfl⟩, ?_⟩
      ext x; simp
    · exact ⟨(a, b), ⟨⟨ha, hb⟩, hlt.le⟩, rfl⟩

private lemma empty_notMem_nonEmpty_image {m n : ℕ} (s : Fin n → Fin m) :
    (∅ : Finset (Fin m)) ∉ (nonEmptyPairs n).image (segSet s) := by
  simp only [nonEmptyPairs, segSet, mem_image, mem_filter, mem_product, mem_range]
  rintro ⟨⟨a, b⟩, ⟨⟨_, hb⟩, hlt⟩, heq⟩
  have hmem : s ⟨a, by omega⟩ ∈ (univ.filter fun x : Fin m =>
      ∃ k : Fin n, a ≤ k.val ∧ k.val < b ∧ s k = x) := by
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨⟨a, by omega⟩, le_rfl, hlt, rfl⟩
  rw [heq] at hmem
  exact notMem_empty _ hmem

private lemma subsets_card_eq {m n : ℕ} (s : Fin n → Fin m) :
    (OMA.S_mo_393440_c2.subsets s).card = 1 + ((nonEmptyPairs n).image (segSet s)).card := by
  rw [subsets_eq_insert_empty, card_insert_of_notMem (empty_notMem_nonEmpty_image s), add_comm]

private lemma card_nonEmptyPairs (n : ℕ) : (nonEmptyPairs n).card = n * (n + 1) / 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hsplit : nonEmptyPairs (n + 1) =
        nonEmptyPairs n ∪ (range (n + 1)).image (fun a => (a, n + 1)) := by
      ext ⟨a, b⟩
      simp only [nonEmptyPairs, mem_union, mem_filter, mem_product, mem_range, mem_image,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hb⟩, hlt⟩
        by_cases hbn : b = n + 1
        · right; exact ⟨a, by omega, rfl, hbn.symm⟩
        · left; exact ⟨⟨by omega, by omega⟩, hlt⟩
      · rintro (⟨⟨ha, hb⟩, hlt⟩ | ⟨a', ha', rfl, rfl⟩)
        · exact ⟨⟨by omega, by omega⟩, hlt⟩
        · exact ⟨⟨by omega, by omega⟩, ha'⟩
    have hdisj : Disjoint (nonEmptyPairs n) ((range (n + 1)).image (fun a => (a, n + 1))) := by
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      simp only [nonEmptyPairs, mem_filter, mem_product, mem_range] at h1
      simp only [mem_image, mem_range, Prod.mk.injEq] at h2
      rcases h2 with ⟨a', _, _, rfl⟩
      omega
    rw [hsplit, card_union_of_disjoint hdisj, ih]
    have hcard_img : ((range (n + 1)).image (fun a => (a, n + 1))).card = n + 1 := by
      rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), card_range]
    rw [hcard_img]
    have heq : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
    rw [heq, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

private lemma best_le_two_pow (m n : ℕ) : OMA.S_mo_393440_c2.best m n ≤ 2 ^ m := by
  unfold OMA.S_mo_393440_c2.best
  refine Finset.sup_le fun s _ => ?_
  calc (OMA.S_mo_393440_c2.subsets s).card
      ≤ (univ : Finset (Finset (Fin m))).card := card_le_univ _
    _ = 2 ^ m := by simp

private lemma best_le_tri (m n : ℕ) : OMA.S_mo_393440_c2.best m n ≤ 1 + n * (n + 1) / 2 := by
  unfold OMA.S_mo_393440_c2.best
  refine Finset.sup_le fun s _ => ?_
  rw [subsets_card_eq]
  calc 1 + ((nonEmptyPairs n).image (segSet s)).card
      ≤ 1 + (nonEmptyPairs n).card := Nat.add_le_add_left card_image_le 1
    _ = 1 + n * (n + 1) / 2 := by rw [card_nonEmptyPairs]

private lemma best_mono {m n n' : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hnn' : n ≤ n') :
    OMA.S_mo_393440_c2.best m n ≤ OMA.S_mo_393440_c2.best m n' := by
  unfold OMA.S_mo_393440_c2.best
  refine Finset.sup_le fun s hs => ?_
  simp only [mem_filter, mem_univ, true_and] at hs
  have hn_pos : 0 < n := by omega
  let s' : Fin n' → Fin m := fun k =>
    if hk : k.val < n then s ⟨k.val, hk⟩ else s ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩
  have hs'_surj : ∀ a : Fin m, ∃ k : Fin n', s' k = a := by
    intro a
    obtain ⟨k, hk⟩ := hs a
    exact ⟨⟨k.val, by omega⟩, by simp [s', k.isLt, hk]⟩
  have hsub : OMA.S_mo_393440_c2.subsets s ⊆ OMA.S_mo_393440_c2.subsets s' := by
    intro A hA
    simp only [OMA.S_mo_393440_c2.subsets, mem_image, mem_filter, mem_product, mem_range] at hA ⊢
    rcases hA with ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hab⟩, rfl⟩
    refine ⟨(a, b), ⟨⟨by omega, by omega⟩, hab⟩, ?_⟩
    ext x
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨k, hk1, hk2, hkx⟩
      have hkn : k.val < n := by omega
      refine ⟨⟨k.val, hkn⟩, hk1, hk2, ?_⟩
      have : s' k = s ⟨k.val, hkn⟩ := by simp [s', hkn]
      exact this.symm.trans hkx
    · rintro ⟨k, hk1, hk2, hkx⟩
      refine ⟨⟨k.val, by omega⟩, hk1, hk2, ?_⟩
      have : s' ⟨k.val, by omega⟩ = s k := by simp [s', k.isLt]
      exact this.trans hkx
  calc (OMA.S_mo_393440_c2.subsets s).card
      ≤ (OMA.S_mo_393440_c2.subsets s').card := card_le_card hsub
    _ ≤ (univ.filter fun t : Fin n' → Fin m => ∀ a : Fin m, ∃ k, t k = a).sup
          (fun t => (OMA.S_mo_393440_c2.subsets t).card) :=
        Finset.le_sup (f := fun t => (OMA.S_mo_393440_c2.subsets t).card)
          (by simp [hs'_surj])

private lemma best_diag (m : ℕ) : OMA.S_mo_393440_c2.best m m = 1 + m * (m + 1) / 2 := by
  refine le_antisymm (best_le_tri m m) ?_
  have hid_surj : ∀ a : Fin m, ∃ k : Fin m, (id : Fin m → Fin m) k = a := fun a => ⟨a, rfl⟩
  have hinj : Set.InjOn (segSet (id : Fin m → Fin m)) (nonEmptyPairs m : Set (ℕ × ℕ)) := by
    intro ⟨a, b⟩ hab ⟨a', b'⟩ hab' heq
    simp only [mem_coe, nonEmptyPairs, mem_filter, mem_product, mem_range] at hab hab'
    have hmem_iff : ∀ x : Fin m, (a ≤ x.val ∧ x.val < b) ↔ (a' ≤ x.val ∧ x.val < b') := by
      intro x
      have hx := Finset.ext_iff.mp heq x
      simp only [segSet, mem_filter, mem_univ, true_and, id_eq] at hx
      constructor
      · intro h; obtain ⟨k, hk1, hk2, rfl⟩ := hx.mp ⟨x, h.1, h.2, rfl⟩; exact ⟨hk1, hk2⟩
      · intro h; obtain ⟨k, hk1, hk2, rfl⟩ := hx.mpr ⟨x, h.1, h.2, rfl⟩; exact ⟨hk1, hk2⟩
    have ha : a = a' := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have := (hmem_iff ⟨a, by omega⟩).mp ⟨le_rfl, hab.2⟩; dsimp only at this; omega
      · have := (hmem_iff ⟨a', by omega⟩).mpr ⟨le_rfl, hab'.2⟩; dsimp only at this; omega
    have hb : b = b' := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have := (hmem_iff ⟨b' - 1, by omega⟩).mpr ⟨by dsimp only; omega, by dsimp only; omega⟩
        dsimp only at this; omega
      · have := (hmem_iff ⟨b - 1, by omega⟩).mp ⟨by dsimp only; omega, by dsimp only; omega⟩
        dsimp only at this; omega
    exact Prod.ext ha hb
  have hcard : (OMA.S_mo_393440_c2.subsets (id : Fin m → Fin m)).card = 1 + m * (m + 1) / 2 := by
    rw [subsets_card_eq, card_image_of_injOn hinj, card_nonEmptyPairs]
  rw [← hcard]
  unfold OMA.S_mo_393440_c2.best
  exact Finset.le_sup (f := fun t => (OMA.S_mo_393440_c2.subsets t).card) (by simp)

-- For surjective s : Fin (m + 1) → Fin m with s i = s j (i < j), s is injective off {i, j}
-- and s k ≠ s i for every k ∉ {i, j}.
private lemma unique_dup_of_surj {m : ℕ} (s : Fin (m + 1) → Fin m)
    (hsurj : ∀ a : Fin m, ∃ k, s k = a) (i j : Fin (m + 1)) (hij : i < j) (hsij : s i = s j) :
    ∀ x y : Fin (m + 1), s x = s y → x = y ∨ (x = i ∧ y = j) ∨ (x = j ∧ y = i) := by
  have hcard_fib : ∀ a : Fin m, 1 ≤ (univ.filter fun k : Fin (m + 1) => s k = a).card := by
    intro a; obtain ⟨k, hk⟩ := hsurj a
    exact Finset.card_pos.mpr ⟨k, by simp [hk]⟩
  have hsum : ∑ a : Fin m, (univ.filter fun k : Fin (m + 1) => s k = a).card = m + 1 := by
    have := Finset.card_eq_sum_card_fiberwise (f := s) (s := (univ : Finset (Fin (m + 1))))
      (t := (univ : Finset (Fin m))) (fun _ _ => mem_univ _)
    simpa using this.symm
  have hq_ge2 : 2 ≤ (univ.filter fun k : Fin (m + 1) => s k = s i).card := by
    have hsub : ({i, j} : Finset (Fin (m + 1))) ⊆ univ.filter fun k => s k = s i := by
      intro k hk; simp only [mem_insert, mem_singleton] at hk
      simp only [mem_filter, mem_univ, true_and]
      rcases hk with rfl | rfl
      · rfl
      · exact hsij.symm
    calc 2 = ({i, j} : Finset (Fin (m + 1))).card := (card_pair (ne_of_lt hij)).symm
      _ ≤ _ := card_le_card hsub
  have hall_le : ∀ a : Fin m,
      (univ.filter fun k : Fin (m + 1) => s k = a).card = if a = s i then 2 else 1 := by
    have hsum_ge : ∑ a : Fin m, (if a = s i then 2 else 1) ≤
        ∑ a : Fin m, (univ.filter fun k : Fin (m + 1) => s k = a).card := by
      refine Finset.sum_le_sum fun a _ => ?_
      by_cases ha : a = s i
      · subst ha; simpa using hq_ge2
      · simpa [ha] using hcard_fib a
    have htarget : ∑ a : Fin m, (if a = s i then 2 else 1) = m + 1 := by
      have : ∀ a : Fin m, (if a = s i then 2 else 1) = 1 + (if a = s i then 1 else 0) := by
        intro a; split_ifs <;> omega
      simp_rw [this]
      rw [Finset.sum_add_distrib]
      simp
    have hsum_eq : ∑ a : Fin m, (univ.filter fun k : Fin (m + 1) => s k = a).card =
        ∑ a : Fin m, (if a = s i then 2 else 1) := by rw [hsum, htarget]
    have hpt := (Finset.sum_eq_sum_iff_of_le fun a _ => by
      by_cases ha : a = s i
      · subst ha; simpa using hq_ge2
      · simpa [ha] using hcard_fib a).mp hsum_eq.symm
    intro a; exact (hpt a (mem_univ a)).symm
  intro x y hxy
  by_cases hxq : s x = s i
  · have hyq : s y = s i := hxy.symm.trans hxq
    have hfib : (univ.filter fun k : Fin (m + 1) => s k = s i) = {i, j} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro k hk; simp only [mem_insert, mem_singleton] at hk
        simp only [mem_filter, mem_univ, true_and]
        rcases hk with rfl | rfl <;> [rfl; exact hsij.symm]
      · rw [hall_le (s i), if_pos rfl, card_pair (ne_of_lt hij)]
    have hxm : x ∈ ({i, j} : Finset (Fin (m + 1))) := by rw [← hfib]; simp [hxq]
    have hym : y ∈ ({i, j} : Finset (Fin (m + 1))) := by rw [← hfib]; simp [hyq]
    simp only [mem_insert, mem_singleton] at hxm hym
    rcases hxm with rfl | rfl <;> rcases hym with rfl | rfl
    · left; rfl
    · right; left; exact ⟨rfl, rfl⟩
    · right; right; exact ⟨rfl, rfl⟩
    · left; rfl
  · left
    have h1 := hall_le (s x)
    rw [if_neg hxq] at h1
    have hx_mem : x ∈ univ.filter fun k : Fin (m + 1) => s k = s x := by simp
    have hy_mem : y ∈ univ.filter fun k : Fin (m + 1) => s k = s x := by simp [hxy]
    exact Finset.card_le_one.mp h1.le x hx_mem y hy_mem

private lemma superdiag_string_card (m : ℕ) (s : Fin (m + 1) → Fin m)
    (hsurj : ∀ a : Fin m, ∃ k, s k = a) (i j : Fin (m + 1)) (hij : i < j) (hsij : s i = s j) :
    (OMA.S_mo_393440_c2.subsets s).card =
      if i.val + 1 = j.val then 1 + m * (m + 1) / 2
      else m * (m + 1) / 2 + (j.val - i.val - 1) := by
  have huniq := unique_dup_of_surj s hsurj i j hij hsij
  have hmem_iff_eq : ∀ {a b a' b' : ℕ}, segSet s (a, b) = segSet s (a', b') →
      ∀ k : Fin (m + 1), (a ≤ k.val ∧ k.val < b) →
        ∃ k' : Fin (m + 1), a' ≤ k'.val ∧ k'.val < b' ∧ s k' = s k := by
    intro a b a' b' heq k hk
    have hm : s k ∈ segSet s (a, b) := by
      simp only [segSet, mem_filter, mem_univ, true_and]; exact ⟨k, hk.1, hk.2, rfl⟩
    rw [heq] at hm
    simpa [segSet] using hm
  rw [subsets_card_eq]
  have hi_lt : i.val < j.val := hij
  have hj_lt : j.val < m + 1 := j.isLt
  by_cases hadj : i.val + 1 = j.val
  · rw [if_pos hadj]
    congr 1
    let Q := (nonEmptyPairs (m + 1)).filter fun p => p.1 ≠ j.val ∧ p.2 ≠ j.val + 1
    have hQ_img : Q.image (segSet s) = (nonEmptyPairs (m + 1)).image (segSet s) := by
      refine subset_antisymm (image_subset_image (filter_subset _ _)) ?_
      intro A hA
      simp only [mem_image, nonEmptyPairs, mem_filter, mem_product, mem_range] at hA ⊢
      rcases hA with ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hlt⟩, rfl⟩
      by_cases ha1 : a = j.val
      · subst ha1
        by_cases hb1 : b = j.val + 1
        · subst hb1
          refine ⟨(i.val, j.val), by simp only [Q, nonEmptyPairs, mem_filter, mem_product, mem_range]; exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega, by omega⟩, ?_⟩
          ext x; simp only [segSet, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨k, hk1, hk2, hkx⟩
            have hki : k = i := Fin.ext (by omega)
            exact ⟨j, le_rfl, by omega, by rw [← hsij, ← hki, hkx]⟩
          · rintro ⟨k, hk1, hk2, hkx⟩
            have hkj : k = j := Fin.ext (by omega)
            exact ⟨i, le_rfl, by omega, by rw [hsij, ← hkj, hkx]⟩
        · refine ⟨(i.val, b), by simp only [Q, nonEmptyPairs, mem_filter, mem_product, mem_range]; exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega, by omega⟩, ?_⟩
          ext x; simp only [segSet, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨k, hk1, hk2, hkx⟩
            by_cases hki : k = i
            · exact ⟨j, le_rfl, by omega, by rw [← hsij, ← hki, hkx]⟩
            · have : k.val ≠ i.val := fun h => hki (Fin.ext h)
              exact ⟨k, by omega, hk2, hkx⟩
          · rintro ⟨k, hk1, hk2, hkx⟩
            exact ⟨k, by omega, hk2, hkx⟩
      · by_cases hb1 : b = j.val + 1
        · subst hb1
          refine ⟨(a, j.val), by simp only [Q, nonEmptyPairs, mem_filter, mem_product, mem_range]; exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, ha1, by omega⟩, ?_⟩
          ext x; simp only [segSet, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨k, hk1, hk2, hkx⟩
            exact ⟨k, hk1, by omega, hkx⟩
          · rintro ⟨k, hk1, hk2, hkx⟩
            by_cases hkj : k = j
            · exact ⟨i, by omega, by omega, by rw [hsij, ← hkj, hkx]⟩
            · have : k.val ≠ j.val := fun h => hkj (Fin.ext h)
              exact ⟨k, hk1, by omega, hkx⟩
        · exact ⟨(a, b), by simp only [Q, nonEmptyPairs, mem_filter, mem_product, mem_range]; exact ⟨⟨⟨ha, hb⟩, hlt⟩, ha1, hb1⟩, rfl⟩
    have hQ_inj : Set.InjOn (segSet s) (Q : Set (ℕ × ℕ)) := by
      intro ⟨a, b⟩ hp ⟨a', b'⟩ hp' heq
      simp only [mem_coe, Q, nonEmptyPairs, mem_filter, mem_product, mem_range] at hp hp'
      have hsub_eq : ∀ {x y x' y' : ℕ}, x < y → y ≤ m + 1 → x ≠ j.val → y ≠ j.val + 1 →
          x' ≠ j.val → segSet s (x, y) = segSet s (x', y') → x' ≤ x := by
        intro x y x' y' hxy hy hxj hyj hx'j hse
        by_contra hlt; push Not at hlt
        obtain ⟨k', hk1, hk2, hks⟩ := hmem_iff_eq hse ⟨x, by omega⟩ ⟨le_rfl, hxy⟩
        rcases huniq k' ⟨x, by omega⟩ hks with h1 | ⟨_, h2⟩ | ⟨hk'j, h2⟩
        · have := congrArg Fin.val h1; dsimp only at this; omega
        · exact hxj (by simpa using congrArg Fin.val h2)
        · have hxi : x = i.val := by simpa using congrArg Fin.val h2
          have hk'v : k'.val = j.val := congrArg Fin.val hk'j
          omega
      have hsub_eq2 : ∀ {x y x' y' : ℕ}, x < y → y ≤ m + 1 → x ≠ j.val → y ≠ j.val + 1 →
          y' ≠ j.val + 1 → segSet s (x, y) = segSet s (x', y') → y ≤ y' := by
        intro x y x' y' hxy hy hxj hyj hy'j hse
        by_contra hlt; push Not at hlt
        obtain ⟨k', hk1, hk2, hks⟩ := hmem_iff_eq hse ⟨y - 1, by omega⟩ ⟨by dsimp only; omega, by dsimp only; omega⟩
        rcases huniq k' ⟨y - 1, by omega⟩ hks with h1 | ⟨_, h2⟩ | ⟨hk'j, h2⟩
        · have := congrArg Fin.val h1; dsimp only at this; omega
        · have h2v : y - 1 = j.val := by simpa using congrArg Fin.val h2
          exact hyj (by omega)
        · have h2v : y - 1 = i.val := by simpa using congrArg Fin.val h2
          have hk'v : k'.val = j.val := congrArg Fin.val hk'j
          omega
      have ha1 := hsub_eq hp.1.2 (Nat.lt_succ_iff.mp hp.1.1.2) hp.2.1 hp.2.2 hp'.2.1 heq
      have ha2 := hsub_eq hp'.1.2 (Nat.lt_succ_iff.mp hp'.1.1.2) hp'.2.1 hp'.2.2 hp.2.1 heq.symm
      have hb1 := hsub_eq2 hp.1.2 (Nat.lt_succ_iff.mp hp.1.1.2) hp.2.1 hp.2.2 hp'.2.2 heq
      have hb2 := hsub_eq2 hp'.1.2 (Nat.lt_succ_iff.mp hp'.1.1.2) hp'.2.1 hp'.2.2 hp.2.2 heq.symm
      exact Prod.ext (le_antisymm ha2 ha1) (le_antisymm hb1 hb2)
    have hQ_card : Q.card = m * (m + 1) / 2 := by
      let drop (t : ℕ) : ℕ := if t < j.val then t else t - 1
      have hbij : Q.card = (nonEmptyPairs m).card := by
        refine Finset.card_bij (fun p _ => (drop p.1, drop (p.2 - 1) + 1)) ?_ ?_ ?_
        · intro ⟨a, b⟩ hp
          simp only [Q, nonEmptyPairs, mem_filter, mem_product, mem_range, drop] at hp ⊢
          split_ifs <;> omega
        · intro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
          simp only [Q, nonEmptyPairs, mem_filter, mem_product, mem_range] at hp₁ hp₂
          simp only [Prod.mk.injEq, drop] at heq
          ext <;> dsimp only <;> split_ifs at heq <;> omega
        · intro ⟨u, v⟩ huv
          simp only [nonEmptyPairs, mem_filter, mem_product, mem_range] at huv
          let a := if u < j.val then u else u + 1
          let b := if v ≤ j.val then v else v + 1
          refine ⟨(a, b), ?_, ?_⟩
          · simp only [Q, nonEmptyPairs, mem_filter, mem_product, mem_range, a, b]
            split_ifs <;> omega
          · simp only [Prod.mk.injEq, drop, a, b]
            split_ifs <;> omega
      rw [hbij, card_nonEmptyPairs]
    rw [← hQ_img, card_image_of_injOn hQ_inj, hQ_card]
  · rw [if_neg hadj]
    have hgap : i.val + 1 < j.val := by omega
    let B1 : Finset (ℕ × ℕ) := {(j.val, j.val + 1)}
    let B2 : Finset (ℕ × ℕ) := (range (i.val + 1)).image fun a => (a, j.val + 1)
    let B3 : Finset (ℕ × ℕ) := (Ico (j.val + 2) (m + 2)).image fun b => (i.val, b)
    let B4 : Finset (ℕ × ℕ) := {(i.val + 1, j.val + 1)}
    let B : Finset (ℕ × ℕ) := B1 ∪ B2 ∪ B3 ∪ B4
    let Q : Finset (ℕ × ℕ) := nonEmptyPairs (m + 1) \ B
    have hB_sub : B ⊆ nonEmptyPairs (m + 1) := by
      intro ⟨a, b⟩ h
      simp only [B, B1, B2, B3, B4, nonEmptyPairs, mem_union, mem_singleton, mem_image, mem_range,
        mem_Ico, mem_filter, mem_product, Prod.mk.injEq] at h ⊢
      rcases h with ((⟨rfl, rfl⟩ | ⟨a', ha', rfl, rfl⟩) | ⟨b', hb', rfl, rfl⟩) | ⟨rfl, rfl⟩
      · exact ⟨⟨by omega, by omega⟩, by omega⟩
      · exact ⟨⟨by omega, by omega⟩, by omega⟩
      · exact ⟨⟨by omega, by omega⟩, by omega⟩
      · exact ⟨⟨by omega, by omega⟩, by omega⟩
    have hQ_img : Q.image (segSet s) = (nonEmptyPairs (m + 1)).image (segSet s) := by
      refine subset_antisymm (image_subset_image sdiff_subset) ?_
      intro A hA
      simp only [mem_image] at hA ⊢
      rcases hA with ⟨p, hp, rfl⟩
      by_cases hpB : p ∈ B
      · simp only [B, B1, B2, B3, B4, mem_union, mem_singleton, mem_image, mem_range, mem_Ico] at hpB
        rcases hpB with ((rfl | ⟨a, ha, rfl⟩) | ⟨b, hb, rfl⟩) | rfl
        · refine ⟨(i.val, i.val + 1), ?_, ?_⟩
          · simp only [Q, mem_sdiff, B, B1, B2, B3, B4, nonEmptyPairs, mem_filter, mem_product,
              mem_range, mem_union, mem_singleton, mem_image, mem_Ico, Prod.mk.injEq]
            refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, ?_⟩
            push Not; refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
          · ext x; simp only [segSet, mem_filter, mem_univ, true_and]
            constructor
            · rintro ⟨k, hk1, hk2, hkx⟩
              have hki : k = i := Fin.ext (by omega)
              exact ⟨j, le_rfl, by omega, by rw [← hsij, ← hki, hkx]⟩
            · rintro ⟨k, hk1, hk2, hkx⟩
              have hkj : k = j := Fin.ext (by omega)
              exact ⟨i, le_rfl, by omega, by rw [hsij, ← hkj, hkx]⟩
        · refine ⟨(a, j.val), ?_, ?_⟩
          · simp only [Q, mem_sdiff, B, B1, B2, B3, B4, nonEmptyPairs, mem_filter, mem_product,
              mem_range, mem_union, mem_singleton, mem_image, mem_Ico, Prod.mk.injEq]
            refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, ?_⟩
            push Not; refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
          · ext x; simp only [segSet, mem_filter, mem_univ, true_and]
            constructor
            · rintro ⟨k, hk1, hk2, hkx⟩
              exact ⟨k, hk1, by omega, hkx⟩
            · rintro ⟨k, hk1, hk2, hkx⟩
              by_cases hkj : k = j
              · exact ⟨i, by omega, by omega, by rw [hsij, ← hkj, hkx]⟩
              · have : k.val ≠ j.val := fun h => hkj (Fin.ext h)
                exact ⟨k, hk1, by omega, hkx⟩
        · refine ⟨(i.val + 1, b), ?_, ?_⟩
          · simp only [Q, mem_sdiff, B, B1, B2, B3, B4, nonEmptyPairs, mem_filter, mem_product,
              mem_range, mem_union, mem_singleton, mem_image, mem_Ico, Prod.mk.injEq]
            refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, ?_⟩
            push Not; refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
          · ext x; simp only [segSet, mem_filter, mem_univ, true_and]
            constructor
            · rintro ⟨k, hk1, hk2, hkx⟩
              exact ⟨k, by omega, hk2, hkx⟩
            · rintro ⟨k, hk1, hk2, hkx⟩
              by_cases hki : k = i
              · exact ⟨j, by omega, by omega, by rw [← hsij, ← hki, hkx]⟩
              · have : k.val ≠ i.val := fun h => hki (Fin.ext h)
                exact ⟨k, by omega, hk2, hkx⟩
        · refine ⟨(i.val, j.val), ?_, ?_⟩
          · simp only [Q, mem_sdiff, B, B1, B2, B3, B4, nonEmptyPairs, mem_filter, mem_product,
              mem_range, mem_union, mem_singleton, mem_image, mem_Ico, Prod.mk.injEq]
            refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, ?_⟩
            push Not; refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
          · ext x; simp only [segSet, mem_filter, mem_univ, true_and]
            constructor
            · rintro ⟨k, hk1, hk2, hkx⟩
              by_cases hki : k = i
              · exact ⟨j, by omega, by omega, by rw [← hsij, ← hki, hkx]⟩
              · have : k.val ≠ i.val := fun h => hki (Fin.ext h)
                exact ⟨k, by omega, by omega, hkx⟩
            · rintro ⟨k, hk1, hk2, hkx⟩
              by_cases hkj : k = j
              · exact ⟨i, le_rfl, by omega, by rw [hsij, ← hkj, hkx]⟩
              · have : k.val ≠ j.val := fun h => hkj (Fin.ext h)
                exact ⟨k, by omega, by omega, hkx⟩
      · exact ⟨p, mem_sdiff.mpr ⟨hp, hpB⟩, rfl⟩
    have hQ_inj : Set.InjOn (segSet s) (Q : Set (ℕ × ℕ)) := by
      intro ⟨a, b⟩ hp ⟨a', b'⟩ hp' heq
      have hnotB : ∀ x y, (x, y) ∈ Q → x < y ∧ y ≤ m + 1 ∧
          (x, y) ≠ (j.val, j.val + 1) ∧
          ¬ (x ≤ i.val ∧ y = j.val + 1) ∧
          ¬ (x = i.val ∧ j.val + 2 ≤ y) ∧
          (x, y) ≠ (i.val + 1, j.val + 1) := by
        intro x y hxy
        simp only [Q, mem_sdiff, B, B1, B2, B3, B4, nonEmptyPairs, mem_filter, mem_product,
          mem_range, mem_union, mem_singleton, mem_image, mem_Ico, Prod.mk.injEq] at hxy
        refine ⟨hxy.1.2, by omega, ?_, ?_, ?_, ?_⟩
        · intro h; exact hxy.2 (Or.inl (Or.inl (Or.inl (Prod.mk.inj h))))
        · rintro ⟨hx, hy⟩; exact hxy.2 (Or.inl (Or.inl (Or.inr ⟨x, by omega, rfl, hy.symm⟩)))
        · rintro ⟨hx, hy⟩; exact hxy.2 (Or.inl (Or.inr ⟨y, ⟨hy, by omega⟩, hx.symm, rfl⟩))
        · intro h; exact hxy.2 (Or.inr (Prod.mk.inj h))
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hnotB a b hp
      obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := hnotB a' b' hp'
      have hlt_a_abs : ∀ {x y x' y' : ℕ}, x < y → y ≤ m + 1 →
          ¬ (x = i.val ∧ j.val + 2 ≤ y) →
          (x', y') ≠ (j.val, j.val + 1) →
          ¬ (x' ≤ i.val ∧ y' = j.val + 1) →
          (x', y') ≠ (i.val + 1, j.val + 1) →
          x' < y' → y' ≤ m + 1 →
          segSet s (x, y) = segSet s (x', y') → x < x' → False := by
        intro x y x' y' hxy hy h5x h3y h4y h6y hx'y' hy' hse hlt
        obtain ⟨k', hk1, hk2, hks⟩ := hmem_iff_eq hse ⟨x, by omega⟩ ⟨le_rfl, hxy⟩
        have hx_eq_i : x = i.val ∧ k' = j := by
          rcases huniq k' ⟨x, by omega⟩ hks with he | ⟨_, hxj⟩ | ⟨hkj, hxi⟩
          · have := congrArg Fin.val he; dsimp only at this; omega
          · have := congrArg Fin.val hxj; dsimp only at this; omega
          · exact ⟨by simpa using congrArg Fin.val hxi, hkj⟩
        rcases hx_eq_i with ⟨rfl, hk'j⟩
        have hk'v : k'.val = j.val := congrArg Fin.val hk'j
        have hby : y' = j.val + 1 ∨ j.val + 2 ≤ y' := by omega
        rcases hby with rfl | hbig
        · have hi1_lt_j : i.val + 1 < j.val := hgap
          have hx'_lt_j : x' < j.val := by
            by_contra hxge
            exact h3y (Prod.ext (by omega) rfl)
          have hjm1_mem : s ⟨j.val - 1, by omega⟩ ∈ segSet s (i.val, y) := by
            rw [hse]; simp only [segSet, mem_filter, mem_univ, true_and]
            exact ⟨⟨j.val - 1, by omega⟩, by dsimp only; omega, by dsimp only; omega, rfl⟩
          simp only [segSet, mem_filter, mem_univ, true_and] at hjm1_mem
          obtain ⟨k2, hk2l, hk2r, hk2s⟩ := hjm1_mem
          have hk2v : k2.val = j.val - 1 := by
            rcases huniq k2 ⟨j.val - 1, by omega⟩ hk2s with he | ⟨_, hbad⟩ | ⟨_, hbad⟩
            · simpa using congrArg Fin.val he
            · have := congrArg Fin.val hbad; dsimp only at this; omega
            · have := congrArg Fin.val hbad; dsimp only at this; omega
          have hy_ge_j : j.val ≤ y := by omega
          have hx'_gt : i.val + 1 < x' := by
            by_cases hx'1 : x' = i.val + 1
            · exact (h6y (Prod.ext hx'1 rfl)).elim
            · omega
          obtain ⟨k3, hk3l, hk3r, hk3s⟩ := hmem_iff_eq hse ⟨i.val + 1, by omega⟩ ⟨by dsimp only; omega, by dsimp only; omega⟩
          rcases huniq k3 ⟨i.val + 1, by omega⟩ hk3s with he | ⟨_, hbad⟩ | ⟨_, hbad⟩
          · have := congrArg Fin.val he; dsimp only at this; omega
          · have := congrArg Fin.val hbad; dsimp only at this; omega
          · have := congrArg Fin.val hbad; dsimp only at this; omega
        · obtain ⟨k3, hk3l, hk3r, hk3s⟩ := hmem_iff_eq hse.symm ⟨j.val + 1, by omega⟩ ⟨by dsimp only; omega, by dsimp only; omega⟩
          have hk3v : k3.val = j.val + 1 := by
            rcases huniq k3 ⟨j.val + 1, by omega⟩ hk3s with he | ⟨_, hbad⟩ | ⟨_, hbad⟩
            · simpa using congrArg Fin.val he
            · have := congrArg Fin.val hbad; dsimp only at this; omega
            · have := congrArg Fin.val hbad; dsimp only at this; omega
          exact h5x ⟨rfl, by omega⟩
      have ha_eq : a = a' := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · exact hlt_a_abs h1 h2 h5 h3' h4' h6' h1' h2' heq h
        · exact hlt_a_abs h1' h2' h5' h3 h4 h6 h1 h2 heq.symm h
      subst ha_eq
      have hlt_b_abs : ∀ {y y' : ℕ}, a < y → y ≤ m + 1 → a < y' → y' ≤ m + 1 →
          ¬ (a ≤ i.val ∧ y' = j.val + 1) →
          segSet s (a, y) = segSet s (a, y') → y < y' → False := by
        intro y y' hy1 hy2 hy1' hy2' h4y' hse hlt
        obtain ⟨k', hk1, hk2, hks⟩ := hmem_iff_eq hse.symm ⟨y' - 1, by omega⟩
          ⟨by dsimp only; omega, by dsimp only; omega⟩
        rcases huniq k' ⟨y' - 1, by omega⟩ hks with he | ⟨hki, hbj⟩ | ⟨_, hbi⟩
        · have := congrArg Fin.val he; dsimp only at this; omega
        · have hbv : y' = j.val + 1 := by have := congrArg Fin.val hbj; dsimp only at this; omega
          have hkv : k'.val = i.val := congrArg Fin.val hki
          exact h4y' ⟨by omega, hbv⟩
        · have hbv : y' - 1 = i.val := congrArg Fin.val hbi
          omega
      have hb_eq : b = b' := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · exact hlt_b_abs h1 h2 h1' h2' h4' heq h
        · exact hlt_b_abs h1' h2' h1 h2 h4 heq.symm h
      exact Prod.ext rfl hb_eq
    have hB_card : B.card = m + 3 + i.val - j.val := by
      have hd12 : Disjoint B1 B2 := by
        rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
        simp only [B1, mem_singleton, Prod.mk.injEq] at h1
        simp only [B2, mem_image, mem_range, Prod.mk.injEq] at h2
        rcases h2 with ⟨a', ha', rfl, rfl⟩; omega
      have hd12_3 : Disjoint (B1 ∪ B2) B3 := by
        rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
        simp only [B1, B2, mem_union, mem_singleton, mem_image, mem_range, Prod.mk.injEq] at h1
        simp only [B3, mem_image, mem_Ico, Prod.mk.injEq] at h2
        rcases h2 with ⟨b', hb', rfl, rfl⟩
        rcases h1 with ⟨_, rfl⟩ | ⟨a', ha', _, rfl⟩ <;> omega
      have hd123_4 : Disjoint (B1 ∪ B2 ∪ B3) B4 := by
        rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
        simp only [B1, B2, B3, mem_union, mem_singleton, mem_image, mem_range, mem_Ico,
          Prod.mk.injEq] at h1
        simp only [B4, mem_singleton, Prod.mk.injEq] at h2
        rcases h2 with ⟨rfl, rfl⟩
        rcases h1 with (⟨h, _⟩ | ⟨a', ha', h, _⟩) | ⟨b', hb', _, h⟩ <;> omega
      have c1 : B1.card = 1 := card_singleton _
      have c2 : B2.card = i.val + 1 := by
        rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), card_range]
      have c3 : B3.card = m - j.val := by
        rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Nat.card_Ico]; omega
      have c4 : B4.card = 1 := card_singleton _
      rw [show B = B1 ∪ B2 ∪ B3 ∪ B4 from rfl,
        card_union_of_disjoint hd123_4, card_union_of_disjoint hd12_3,
        card_union_of_disjoint hd12, c1, c2, c3, c4]
      omega
    have hQ_card : Q.card = (m + 1) * (m + 2) / 2 - (m + 3 + i.val - j.val) := by
      rw [card_sdiff, Finset.inter_eq_left.mpr hB_sub, card_nonEmptyPairs, hB_card]
    rw [← hQ_img, card_image_of_injOn hQ_inj, hQ_card]
    have htri : (m + 1) * (m + 2) / 2 = m * (m + 1) / 2 + (m + 1) := by
      have : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by ring
      omega
    omega

private lemma best_superdiag (m : ℕ) (hm : 2 ≤ m) :
    OMA.S_mo_393440_c2.best m (m + 1) = m * (m + 3) / 2 - 1 := by
  have htarget : m * (m + 3) / 2 - 1 = m * (m + 1) / 2 + (m - 1) := by
    have h1 : m * (m + 3) = m * (m + 1) + 2 * m := by ring
    omega
  rw [htarget]
  refine le_antisymm ?_ ?_
  · unfold OMA.S_mo_393440_c2.best
    refine Finset.sup_le fun s hs => ?_
    simp only [mem_filter, mem_univ, true_and] at hs
    have hnot_inj : ¬ Function.Injective s := by
      intro hinj
      have hle := Fintype.card_le_of_injective s hinj
      simp at hle
    unfold Function.Injective at hnot_inj
    push Not at hnot_inj
    obtain ⟨x, y, hxy, hne⟩ := hnot_inj
    obtain ⟨i, j, hij, hsij⟩ : ∃ i j : Fin (m + 1), i < j ∧ s i = s j := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨x, y, h, hxy⟩
      · exact ⟨y, x, h, hxy.symm⟩
    rw [superdiag_string_card m s hs i j hij hsij]
    split_ifs <;> omega
  · let w : Fin (m + 1) → Fin m := fun k =>
      if hk : k.val < m then ⟨k.val, hk⟩ else ⟨0, by omega⟩
    have hw_surj : ∀ a : Fin m, ∃ k : Fin (m + 1), w k = a := by
      intro a; exact ⟨⟨a.val, by omega⟩, by simp [w, a.isLt]⟩
    have hcard := superdiag_string_card m w hw_surj ⟨0, by omega⟩ ⟨m, by omega⟩
      (by simp only [Fin.lt_def]; omega) (by simp [w, show 0 < m by omega])
    have hne_adj : ¬ ((⟨0, by omega⟩ : Fin (m + 1)).val + 1 = (⟨m, by omega⟩ : Fin (m + 1)).val) := by
      change ¬ (0 + 1 = m); omega
    rw [if_neg hne_adj] at hcard
    have hcard' : (OMA.S_mo_393440_c2.subsets w).card = m * (m + 1) / 2 + (m - 1) := by
      simpa using hcard
    rw [← hcard']
    unfold OMA.S_mo_393440_c2.best
    exact Finset.le_sup (f := fun t => (OMA.S_mo_393440_c2.subsets t).card) (by simp [hw_surj])

-- Fast bitmask verifier for full-power-set saturation witnesses (m ≤ 5)
private def maskOfRange (w : List ℕ) (a b : ℕ) : ℕ :=
  ((w.drop a).take (b - a)).foldl (fun acc x => acc ||| (1 <<< x)) 0

private def coversAll (m : ℕ) (w : List ℕ) : Bool :=
  (List.range (2 ^ m)).all fun mask =>
    (List.range (w.length + 1)).any fun a =>
      (List.range (w.length + 1)).any fun b =>
        a ≤ b && maskOfRange w a b == mask

private lemma add_eq_or_of_and_zero : ∀ (a b : ℕ), a &&& b = 0 → a + b = a ||| b := by
  intro a
  induction a using Nat.binaryRec with
  | zero => intro b _; simp
  | bit ba a' ih =>
    intro b h
    cases b using Nat.binaryRec with
    | zero => simp
    | bit bb b' =>
      have hlsb : (ba && bb) = false := by
        have := congrArg (fun x => x.testBit 0) h
        simpa [Nat.testBit_and, Nat.testBit_bit_zero] using this
      have hhi : a' &&& b' = 0 := by
        apply Nat.eq_of_testBit_eq
        intro t
        have := congrArg (fun x => x.testBit (t + 1)) h
        simpa [Nat.testBit_and, Nat.testBit_bit_succ] using this
      have hstep := ih b' hhi
      have hbit_or : Nat.bit ba a' ||| Nat.bit bb b' = Nat.bit (ba || bb) (a' ||| b') := by
        apply Nat.eq_of_testBit_eq
        intro t
        cases t with
        | zero => simp
        | succ t => simp [Nat.testBit_or, Nat.testBit_bit_succ]
      rw [hbit_or]
      cases ba <;> cases bb
      · simp [Nat.bit_val, ← hstep]; omega
      · simp [Nat.bit_val, ← hstep]; omega
      · simp [Nat.bit_val, ← hstep]; omega
      · simp at hlsb

private lemma maskOfRange_eq_bitmask {m n : ℕ} (s : Fin n → Fin m) (a b : ℕ) (hab : a ≤ b) :
    maskOfRange (List.ofFn fun k => (s k).val) a b =
      ∑ x ∈ segSet s (a, b), (2 ^ x.val : ℕ) := by
  have hfold : ∀ (l : List ℕ) (acc : ℕ),
      (∀ x ∈ l, x < m) →
      l.foldl (fun acc x => acc ||| (1 <<< x)) acc =
        acc ||| (∑ x ∈ (univ.filter fun x : Fin m => x.val ∈ l), 2 ^ x.val) := by
    intro l
    induction l with
    | nil => intro acc _; simp
    | cons hd tl ih =>
      intro acc hlt
      simp only [List.foldl_cons]
      have hhd : hd < m := hlt hd (by simp)
      have htl : ∀ x ∈ tl, x < m := fun x hx => hlt x (by simp [hx])
      rw [ih _ htl, Nat.or_assoc]
      congr 1
      have hset : (univ.filter fun x : Fin m => x.val ∈ hd :: tl) =
          insert ⟨hd, hhd⟩ (univ.filter fun x : Fin m => x.val ∈ tl) := by
        ext x; simp only [mem_filter, mem_univ, true_and, List.mem_cons, mem_insert, Fin.ext_iff]
      rw [hset]
      by_cases hmem : hd ∈ tl
      · have hmemF : (⟨hd, hhd⟩ : Fin m) ∈ univ.filter fun x : Fin m => x.val ∈ tl := by simp [hmem]
        rw [Finset.insert_eq_of_mem hmemF]
        have hbit : ∀ (S : Finset (Fin m)), (⟨hd, hhd⟩ : Fin m) ∈ S →
            (1 <<< hd) ||| (∑ x ∈ S, 2 ^ x.val) = ∑ x ∈ S, 2 ^ x.val := by
          intro S hS
          apply Nat.eq_of_testBit_eq
          intro t
          rw [Nat.testBit_or]
          have hpow : ∀ (T : Finset (Fin m)) (j : ℕ),
              (∑ x ∈ T, 2 ^ x.val).testBit j = decide (∃ x ∈ T, x.val = j) := by
            intro T
            induction T using Finset.cons_induction with
            | empty => intro j; simp
            | cons y T hy ihT =>
              intro j
              rw [Finset.sum_cons]
              have hdisj : (2 ^ y.val) &&& (∑ x ∈ T, 2 ^ x.val) = 0 := by
                apply Nat.eq_of_testBit_eq
                intro r
                rw [Nat.testBit_and, ihT r, Nat.testBit_two_pow]
                by_cases hry : r = y.val
                · subst hry
                  have : ¬ ∃ x ∈ T, x.val = y.val := by
                    rintro ⟨x, hx, hxv⟩; exact hy (Fin.ext hxv ▸ hx)
                  simp [this]
                · simp [Ne.symm hry]
              rw [add_eq_or_of_and_zero _ _ hdisj, Nat.testBit_or, ihT j, Nat.testBit_two_pow]
              by_cases hjy : y.val = j
              · simp [hjy]
              · simp [hjy]
          rw [hpow S t]
          have h1 : (1 <<< hd).testBit t = decide (hd = t) := by
            simp [Nat.shiftLeft_eq, Nat.testBit_two_pow]
          rw [h1]
          by_cases hdt : hd = t
          · subst hdt; simp [show ∃ x ∈ S, x.val = hd from ⟨⟨hd, hhd⟩, hS, rfl⟩]
          · simp [hdt]
        exact hbit _ hmemF
      · have hnotF : (⟨hd, hhd⟩ : Fin m) ∉ univ.filter fun x : Fin m => x.val ∈ tl := by simp [hmem]
        rw [Finset.sum_insert hnotF]
        have hdisj : (2 ^ hd) &&& (∑ x ∈ univ.filter fun x : Fin m => x.val ∈ tl, 2 ^ x.val) = 0 := by
          apply Nat.eq_of_testBit_eq
          intro r
          rw [Nat.testBit_and, Nat.testBit_two_pow]
          have hpow : (∑ x ∈ univ.filter fun x : Fin m => x.val ∈ tl, 2 ^ x.val).testBit r =
              decide (∃ x ∈ univ.filter fun x : Fin m => x.val ∈ tl, x.val = r) := by
            have hgen : ∀ (T : Finset (Fin m)) (j : ℕ),
                (∑ x ∈ T, 2 ^ x.val).testBit j = decide (∃ x ∈ T, x.val = j) := by
              intro T
              induction T using Finset.cons_induction with
              | empty => intro j; simp
              | cons y T hy ihT =>
                intro j
                rw [Finset.sum_cons]
                have hd0 : (2 ^ y.val) &&& (∑ x ∈ T, 2 ^ x.val) = 0 := by
                  apply Nat.eq_of_testBit_eq
                  intro q
                  rw [Nat.testBit_and, ihT q, Nat.testBit_two_pow]
                  by_cases hqy : q = y.val
                  · subst hqy
                    have : ¬ ∃ x ∈ T, x.val = y.val := by
                      rintro ⟨x, hx, hxv⟩; exact hy (Fin.ext hxv ▸ hx)
                    simp [this]
                  · simp [Ne.symm hqy]
                rw [add_eq_or_of_and_zero _ _ hd0, Nat.testBit_or, ihT j, Nat.testBit_two_pow]
                by_cases hqy : y.val = j <;> simp [hqy]
            exact hgen _ r
          rw [hpow]
          by_cases hrd : hd = r
          · subst hrd
            have : ¬ ∃ x : Fin m, x.val ∈ tl ∧ x.val = hd := by
              rintro ⟨x, hx, hxv⟩; exact hmem (hxv ▸ hx)
            simp [this]
          · simp [hrd]
        rw [Nat.shiftLeft_eq, one_mul, ← add_eq_or_of_and_zero _ _ hdisj]
  unfold maskOfRange
  have hlt : ∀ x ∈ ((List.ofFn fun k : Fin n => (s k).val).drop a).take (b - a), x < m := by
    intro x hx
    have hx1 := List.mem_of_mem_take hx
    have hx2 := List.mem_of_mem_drop hx1
    rw [List.mem_ofFn] at hx2
    obtain ⟨k, rfl⟩ := hx2
    exact (s k).isLt
  rw [hfold _ 0 hlt, Nat.zero_or]
  congr 1; ext x
  simp only [segSet, mem_filter, mem_univ, true_and]
  constructor
  · intro hx
    rw [List.mem_iff_getElem] at hx
    obtain ⟨idx, hidx, hget⟩ := hx
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, List.length_take,
      List.length_drop, List.length_ofFn] at hidx hget
    have hidx1 : idx < b - a := lt_of_lt_of_le hidx (Nat.min_le_left _ _)
    have hidx2 : idx < n - a := lt_of_lt_of_le hidx (Nat.min_le_right _ _)
    exact ⟨⟨a + idx, by omega⟩, by dsimp only; omega, by dsimp only; omega, Fin.ext hget⟩
  · rintro ⟨k, hk1, hk2, hks⟩
    rw [List.mem_iff_getElem]
    have hidx : k.val - a < (((List.ofFn fun t : Fin n => (s t).val).drop a).take (b - a)).length := by
      simp only [List.length_take, List.length_drop, List.length_ofFn]
      have := k.isLt; omega
    refine ⟨k.val - a, hidx, ?_⟩
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    have heq : a + (k.val - a) = k.val := by omega
    have hfin : (⟨a + (k.val - a), by have := k.isLt; omega⟩ : Fin n) = k := Fin.ext heq
    rw [hfin, hks]

private lemma best_full_of_coversAll {m n : ℕ} (w : List ℕ) (hlen : w.length = n)
    (hlt : ∀ x ∈ w, x < m) (hcov : coversAll m w = true) :
    OMA.S_mo_393440_c2.best m n = 2 ^ m := by
  let s : Fin n → Fin m := fun k => ⟨w[k.val]'(by omega), hlt _ (List.getElem_mem _)⟩
  have hlist_eq : (List.ofFn fun k : Fin n => (s k).val) = w := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2; simp [s]
  have hmask_lt : ∀ A : Finset (Fin m), ∑ x ∈ A, (2 ^ x.val : ℕ) < 2 ^ m := by
    intro A
    calc ∑ x ∈ A, (2 ^ x.val : ℕ)
        ≤ ∑ x : Fin m, (2 ^ x.val : ℕ) := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = ∑ i ∈ range m, 2 ^ i := by
            rw [← Fin.sum_univ_eq_sum_range]
      _ = 2 ^ m - 1 := by
            have hgeom : ∀ k : ℕ, ∑ i ∈ range k, 2 ^ i = 2 ^ k - 1 := by
              intro k; induction k with
              | zero => simp
              | succ k ih =>
                rw [Finset.sum_range_succ, ih]; have := Nat.one_le_two_pow (n := k); omega
            exact hgeom m
      _ < 2 ^ m := by have := Nat.one_le_two_pow (n := m); omega
  have hmask_inj : Function.Injective (fun A : Finset (Fin m) => ∑ x ∈ A, (2 ^ x.val : ℕ)) := by
    intro A B hAB
    have hpow : ∀ (T : Finset (Fin m)) (j : ℕ),
        (∑ x ∈ T, 2 ^ x.val).testBit j = decide (∃ x ∈ T, x.val = j) := by
      intro T
      induction T using Finset.cons_induction with
      | empty => intro j; simp
      | cons y T hy ihT =>
        intro j
        rw [Finset.sum_cons]
        have hd0 : (2 ^ y.val) &&& (∑ x ∈ T, 2 ^ x.val) = 0 := by
          apply Nat.eq_of_testBit_eq
          intro q
          rw [Nat.testBit_and, ihT q, Nat.testBit_two_pow]
          by_cases hqy : q = y.val
          · subst hqy
            have : ¬ ∃ x ∈ T, x.val = y.val := by
              rintro ⟨x, hx, hxv⟩; exact hy (Fin.ext hxv ▸ hx)
            simp [this]
          · simp [Ne.symm hqy]
        rw [add_eq_or_of_and_zero _ _ hd0, Nat.testBit_or, ihT j, Nat.testBit_two_pow]
        by_cases hqy : y.val = j <;> simp [hqy]
    ext x
    have hb := congrArg (fun k => k.testBit x.val) hAB
    rw [hpow A x.val, hpow B x.val] at hb
    simp only [decide_eq_decide] at hb
    constructor
    · intro hx; obtain ⟨y, hy, hyv⟩ := hb.mp ⟨x, hx, rfl⟩; exact (Fin.ext hyv) ▸ hy
    · intro hx; obtain ⟨y, hy, hyv⟩ := hb.mpr ⟨x, hx, rfl⟩; exact (Fin.ext hyv) ▸ hy
  have hsub_univ : OMA.S_mo_393440_c2.subsets s = univ := by
    ext A
    simp only [mem_univ, iff_true]
    have hcov' := List.all_eq_true.mp hcov (∑ x ∈ A, 2 ^ x.val)
      (List.mem_range.mpr (hmask_lt A))
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq, hlen] at hcov'
    obtain ⟨a, ha, b, hb, hab, heq⟩ := hcov'
    rw [← hlist_eq, maskOfRange_eq_bitmask s a b hab] at heq
    have hAeq : segSet s (a, b) = A := hmask_inj heq
    rw [← hAeq]
    simp only [OMA.S_mo_393440_c2.subsets, segSet, mem_image, mem_filter, mem_product, mem_range]
    exact ⟨(a, b), ⟨⟨ha, hb⟩, hab⟩, rfl⟩
  have hsurj : ∀ x : Fin m, ∃ k : Fin n, s k = x := by
    intro x
    have hx : ({x} : Finset (Fin m)) ∈ OMA.S_mo_393440_c2.subsets s := by
      rw [hsub_univ]; exact mem_univ _
    simp only [OMA.S_mo_393440_c2.subsets, mem_image, mem_filter, mem_product, mem_range] at hx
    obtain ⟨⟨a, b⟩, _, heq⟩ := hx
    have hxm : x ∈ Finset.univ.filter fun c : Fin m => ∃ k : Fin n, a ≤ k.val ∧ k.val < b ∧ s k = c := by
      rw [heq]; exact mem_singleton_self x
    simp only [mem_filter, mem_univ, true_and] at hxm
    obtain ⟨k, _, _, hkx⟩ := hxm
    exact ⟨k, hkx⟩
  refine le_antisymm (best_le_two_pow m n) ?_
  have hcard : (OMA.S_mo_393440_c2.subsets s).card = 2 ^ m := by
    rw [hsub_univ]; simp
  rw [← hcard]
  unfold OMA.S_mo_393440_c2.best
  exact Finset.le_sup (f := fun t => (OMA.S_mo_393440_c2.subsets t).card) (by simp [hsurj])

private lemma best_ge_of_sat {m n0 n : ℕ} (hm : 1 ≤ m) (hmn0 : m ≤ n0) (hn0n : n0 ≤ n)
    (hsat : OMA.S_mo_393440_c2.best m n0 = 2 ^ m) :
    OMA.S_mo_393440_c2.best m n = 2 ^ m := by
  refine le_antisymm (best_le_two_pow m n) ?_
  calc 2 ^ m = OMA.S_mo_393440_c2.best m n0 := hsat.symm
    _ ≤ OMA.S_mo_393440_c2.best m n := best_mono hm hmn0 hn0n

private lemma cov1 : coversAll 1 [0] = true := by decide
private lemma cov2 : coversAll 2 [0, 1] = true := by decide
private lemma cov3 : coversAll 3 [0, 1, 2, 0] = true := by decide
private lemma cov4 : coversAll 4 [0, 1, 2, 0, 3, 1, 2, 3] = true := by decide
private lemma cov5 : coversAll 5 [0, 1, 2, 3, 4, 0, 1, 3, 0, 2, 4, 1, 3] = true := by decide +kernel

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_393440_c2.main := by
  have hb1 : ∀ n : ℕ, 1 ≤ n → OMA.S_mo_393440_c2.best 1 n = 2 := fun n hn =>
    best_ge_of_sat (by omega) (by omega) hn
      (best_full_of_coversAll [0] rfl (by decide) cov1)
  have hb2 : ∀ n : ℕ, 2 ≤ n → OMA.S_mo_393440_c2.best 2 n = 4 := fun n hn =>
    best_ge_of_sat (by omega) (by omega) hn
      (best_full_of_coversAll [0, 1] rfl (by decide) cov2)
  have hb3 : ∀ n : ℕ, 4 ≤ n → OMA.S_mo_393440_c2.best 3 n = 8 := fun n hn =>
    best_ge_of_sat (by omega) (by omega) hn
      (best_full_of_coversAll [0, 1, 2, 0] rfl (by decide) cov3)
  have hb4 : ∀ n : ℕ, 8 ≤ n → OMA.S_mo_393440_c2.best 4 n = 16 := fun n hn =>
    best_ge_of_sat (by omega) (by omega) hn
      (best_full_of_coversAll [0, 1, 2, 0, 3, 1, 2, 3] rfl (by decide) cov4)
  have hb5 : ∀ n : ℕ, 13 ≤ n → OMA.S_mo_393440_c2.best 5 n = 32 := fun n hn =>
    best_ge_of_sat (by omega) (by omega) hn
      (best_full_of_coversAll [0, 1, 2, 3, 4, 0, 1, 3, 0, 2, 4, 1, 3] rfl (by decide) cov5)
  refine ⟨⟨best_le_two_pow, best_le_tri, fun _ _ _ hm hmn hnn' => best_mono hm hmn hnn'⟩,
    best_diag, ⟨superdiag_string_card, best_superdiag⟩, ⟨hb1, hb2, hb3, hb4, hb5⟩, ?_⟩
  refine ⟨⟨hb1 1 le_rfl, hb1 2 (by omega), hb1 3 (by omega), hb1 4 (by omega)⟩,
    ⟨hb2 2 le_rfl, hb2 3 (by omega), hb2 4 (by omega)⟩,
    ⟨by rw [best_diag 3], hb3 4 le_rfl⟩, by rw [best_diag 4]⟩
