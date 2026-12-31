import OMAStatements.S_arxiv_2003_14233_c2

open OMA.S_arxiv_2003_14233_c2 Finset

namespace Zaker

universe u

variable {V : Type u} {G : SimpleGraph V} {k m : ℕ}

private lemma b_le_from_coloring [Finite V] (d : G.Coloring (Fin k))
    (hd : IsBColoring d) : k ≤ bChromaticNumber G := by
  classical
  let _ := Fintype.ofFinite V
  unfold bChromaticNumber
  refine le_csSup ?_ (show k ∈ {n : ℕ | ∃ c : G.Coloring (Fin n), IsBColoring c} from ⟨d, hd⟩)
  refine ⟨Fintype.card V, ?_⟩
  rintro n ⟨c, hc⟩
  have hsur : Function.Surjective c := fun i => (hc i).imp fun _ h => h.1
  simpa using Fintype.card_le_of_surjective c hsur

-- 只需在所选颜色类的并集上定义着色。
private lemma core [Finite V] (hm : BMonotone G) (R : Fin k → V → Prop)
    (disj : ∀ i j v, R i v → R j v → i = j)
    (indep : ∀ i v w, R i v → R i w → ¬G.Adj v w)
    (dom : ∀ i, ∃ v, R i v ∧ ∀ j, j ≠ i → ∃ w, G.Adj v w ∧ R j w) :
    k ≤ bChromaticNumber G := by
  classical
  let S : Set V := {v | ∃ i, R i v}
  have hs (v : S) : ∃ i, R i v.val := v.property
  choose f hf using hs
  let d : (G.induce S).Coloring (Fin k) := SimpleGraph.Coloring.mk f (by
    intro v w hvw he
    exact indep (f w) v w (he ▸ hf v) (hf w) hvw)
  have hd (v : S) (i) (hi : R i v.val) : d v = i := disj _ _ _ (hf v) hi
  refine (b_le_from_coloring d ?_).trans (hm S)
  intro i
  obtain ⟨v, hv, h⟩ := dom i
  refine ⟨⟨v, i, hv⟩, hd _ i hv, ?_⟩
  intro j hji
  obtain ⟨w, hvw, hw⟩ := h j hji
  exact ⟨⟨w, j, hw⟩, hvw, hd _ j hw⟩

-- 在出度至多 d 的有向图中，双计数给出一个入度也至多 d 的点。
-- 每次删去这个点及其双向邻居，得到互不相连的 k 个点。
private lemma select {α : Type} [DecidableEq α] (bad : α → Finset α) (d : ℕ)
    (s : Finset α) (hbad : ∀ a ∈ s, (bad a).card ≤ d)
    (k : ℕ) (hs : k * (2 * d + 1) ≤ s.card) :
    ∃ t ⊆ s, t.card = k ∧ ∀ a ∈ t, ∀ b ∈ t, a ≠ b → b ∉ bad a := by
  induction k generalizing s with
  | zero => exact ⟨∅, empty_subset _, rfl, by simp⟩
  | succ k ih =>
    rw [Nat.succ_mul] at hs
    let r := fun a b => b ∈ bad a
    have hx : ∃ x ∈ s, (s.bipartiteBelow r x).card ≤ d := by
      by_contra! h
      have hc : s.card * (d+1) ≤ s.card * d :=
        card_mul_le_card_mul' (s := s) (t := s) r h fun a ha =>
          le_trans (card_le_card (show s.bipartiteAbove r a ⊆ bad a from
            fun _ hb => (mem_filter.mp hb).2)) (hbad a ha)
      rw [Nat.mul_succ] at hc
      omega
    obtain ⟨x, hx, hin⟩ := hx
    let del := insert x (bad x ∪ s.bipartiteBelow r x)
    have hdel : del.card ≤ 2*d+1 := by
      apply (card_insert_le _ _).trans
      have := card_union_le (bad x) (s.bipartiteBelow r x)
      have := hbad x hx
      omega
    have hrest : k * (2*d+1) ≤ (s \ del).card := by
      apply le_trans _ (le_card_sdiff del s)
      omega
    obtain ⟨t, ht, htk, htbad⟩ := ih (s \ del)
      (fun a ha => hbad a (mem_sdiff.mp ha).1) hrest
    have ht' : t ⊆ s := fun _ ha => (mem_sdiff.mp (ht ha)).1
    have hout (a) (ha : a ∈ t) : a ∉ del := (mem_sdiff.mp (ht ha)).2
    have hn : x ∉ t := fun h => hout x h (mem_insert_self _ _)
    refine ⟨insert x t, insert_subset hx ht', by rw [card_insert_of_notMem hn, htk], ?_⟩
    intro a ha b hb hne
    rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
    · exact (hne rfl).elim
    · exact fun h => hout b hb' (mem_insert_of_mem (mem_union_left _ h))
    · exact fun h => hout a ha' (mem_insert_of_mem
        (mem_union_right _ (mem_filter.mpr ⟨ht' ha', h⟩)))
    · exact htbad a ha' b hb' hne

-- 从按大小排列的颜色中截取前 k 个及其后的 n 个。
private lemma splitColors (s : Finset (Fin m)) (k n : ℕ) (hs : k + n ≤ s.card) :
    ∃ l : Fin k → Fin m, Function.Injective l ∧ (∀ i, l i ∈ s) ∧
      ∃ H ⊆ s, n ≤ H.card ∧ ∀ i, ∀ a ∈ H, l i < a := by
  let e := s.orderEmbOfFin rfl
  let l := fun i : Fin k => e ⟨i.val, by omega⟩
  let h := fun j : Fin n => e ⟨k + j.val, by omega⟩
  have hl : Function.Injective l := by
    intro i j hij
    exact Fin.ext (congrArg (@Fin.val s.card) (e.injective hij))
  have hh : Function.Injective h := by
    intro i j hij
    exact Fin.ext (Nat.add_left_cancel (congrArg (@Fin.val s.card) (e.injective hij)))
  refine ⟨l, hl, fun _ => s.orderEmbOfFin_mem _ _, univ.image h, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨j, _, rfl⟩ := mem_image.mp ha
    exact s.orderEmbOfFin_mem _ _
  · rw [card_image_of_injective _ hh, card_univ, Fintype.card_fin]
  · intro i a ha
    obtain ⟨j, _, rfl⟩ := mem_image.mp ha
    exact e.strictMono (Fin.mk_lt_mk.mpr (by omega))

private noncomputable def seen (c : G.Coloring (Fin m)) (H : Finset (Fin m)) (v : V) :
    Finset (Fin m) := by
  classical
  exact H.filter fun a => ∃ w, G.Adj v w ∧ c w = a

private lemma mem_seen {c : G.Coloring (Fin m)} {H : Finset (Fin m)} {v : V} {a : Fin m} :
    a ∈ seen c H v ↔ a ∈ H ∧ ∃ w, G.Adj v w ∧ c w = a := by
  classical
  exact mem_filter

-- 低色顶点只能看到少量高色时，为每个高色代表选定各低色的邻点。
-- 从 a 指向这些邻点能看到的全部高色，以便选出不冲突的代表。
private lemma sparse [Finite V] (hm : BMonotone G) (c : G.Coloring (Fin m))
    (hc : IsGrundyColoring c) (l : Fin k → Fin m) (hl : Function.Injective l)
    (H : Finset (Fin m)) (n : ℕ) (hsize : k * (2 * (k * n) + 1) ≤ H.card)
    (hlo : ∀ i, ∀ a ∈ H, l i < a)
    (hsmall : ∀ i v, c v = l i → (seen c H v).card ≤ n) :
    k ≤ bChromaticNumber G := by
  classical
  choose x hx using hc.1
  have hw (a : Fin m) (i : Fin k) : ∃ w, a ∈ H → G.Adj (x a) w ∧ c w = l i := by
    by_cases ha : a ∈ H
    · obtain ⟨w, hw⟩ := hc.2 (x a) (l i) (by rw [hx]; exact hlo i a ha)
      exact ⟨w, fun _ => hw⟩
    · exact ⟨x a, fun ha' => (ha ha').elim⟩
  choose y hy using hw
  let bad := fun a => univ.biUnion fun i => seen c H (y a i)
  have hbad (a) (ha : a ∈ H) : (bad a).card ≤ k * n := by
    have h := card_biUnion_le_card_mul univ (fun i => seen c H (y a i)) n
      (fun i _ => hsmall i _ (hy a i ha).2)
    simpa only [card_univ, Fintype.card_fin] using h
  obtain ⟨T, hT, ht, hfree⟩ := select bad (k * n) H hbad k hsize
  let a := T.orderEmbOfFin ht
  have ha (i : Fin k) : a i ∈ T := T.orderEmbOfFin_mem ht i
  have hax (i) : a i ∈ H := hT (ha i)
  let R := fun (i : Fin k) (v : V) => v = x (a i) ∨ (c v = l i ∧ ¬G.Adj (x (a i)) v)
  refine core hm R ?_ ?_ ?_
  · intro i j v hi hj
    rcases hi with rfl | ⟨hi, _⟩ <;> rcases hj with hj | ⟨hj, _⟩
    · exact a.injective ((hx _).symm.trans ((congrArg c hj).trans (hx _)))
    · exact ((hlo j _ (hax i)).ne (hj.symm.trans (hx _))).elim
    · exact ((hlo i _ (hax j)).ne (hi.symm.trans ((congrArg c hj).trans (hx _)))).elim
    · exact hl (hi.symm.trans hj)
  · intro i v w hv hw h
    rcases hv with rfl | ⟨hv, hnv⟩ <;> rcases hw with rfl | ⟨hw, hnw⟩
    · exact G.ne_of_adj h rfl
    · exact hnw h
    · exact hnv h.symm
    · exact c.valid h (hv.trans hw.symm)
  · intro i
    refine ⟨x (a i), Or.inl rfl, ?_⟩
    intro j hji
    obtain ⟨hxy, hcy⟩ := hy (a i) j (hax i)
    refine ⟨y (a i) j, hxy, Or.inr ⟨hcy, ?_⟩⟩
    intro h
    apply hfree (a i) (ha i) (a j) (ha j) (a.injective.ne hji.symm)
    exact mem_biUnion.mpr ⟨j, mem_univ _, mem_seen.mpr ⟨hax j, x (a j), h.symm, hx _⟩⟩

-- 保留原色的情形，每个所选颜色都有一个代表能看到其余所有所选颜色。
private def Dominated (c : G.Coloring (Fin m)) (T : Finset (Fin m)) : Prop :=
  ∀ i ∈ T, ∃ v, c v = i ∧ ∀ j ∈ T, j ≠ i → ∃ w, G.Adj v w ∧ c w = j

private lemma dense [Finite V] (hm : BMonotone G) (c : G.Coloring (Fin m))
    (T : Finset (Fin m)) (ht : T.card = k) (h : Dominated c T) :
    k ≤ bChromaticNumber G := by
  let e := T.orderEmbOfFin ht
  have he (i) : e i ∈ T := T.orderEmbOfFin_mem ht i
  refine core hm (fun i v => c v = e i) ?_ ?_ ?_
  · exact fun _ _ _ hi hj => e.injective (hi.symm.trans hj)
  · exact fun _ _ _ hv hw hadj => c.valid hadj (hv.trans hw.symm)
  · intro i
    obtain ⟨v, hv, hseen⟩ := h (e i) (he i)
    exact ⟨v, hv, fun j hji => hseen _ (he j) (e.injective.ne hji)⟩

private def threshold (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => k + k * (2 * (k * threshold k r) + 1)

-- 若不存在 k 色的诱导 b-着色，稀疏情形不可能发生。
-- 因此能选出一个低色代表，在它看到的高色中递归，再由 Grundy 条件补上该低色。
private lemma extract [Finite V] (hm : BMonotone G) (c : G.Coloring (Fin m))
    (hc : IsGrundyColoring c) (hb : bChromaticNumber G < k) (r : ℕ)
    (s : Finset (Fin m)) (hs : threshold k r ≤ s.card) :
    ∃ T ⊆ s, T.card = r ∧ Dominated c T := by
  classical
  induction r generalizing s with
  | zero => exact ⟨∅, empty_subset _, rfl, by simp [Dominated]⟩
  | succ r ih =>
    rw [threshold] at hs
    obtain ⟨l, hl, hls, H, hH, hn, hlo⟩ := splitColors s k _ hs
    have rich : ∃ i v, c v = l i ∧ threshold k r ≤ (seen c H v).card := by
      by_contra! h
      exact hb.not_ge (sparse hm c hc l hl H (threshold k r) hn hlo
        (fun i v hv => (h i v hv).le))
    obtain ⟨i, v, hv, hsize⟩ := rich
    obtain ⟨T, hT, ht, hd⟩ := ih (seen c H v) hsize
    have hTH : T ⊆ H := fun _ ha => (mem_seen.mp (hT ha)).1
    have ltT (a) (ha : a ∈ T) := hlo i a (hTH ha)
    have hnot : l i ∉ T := fun h => lt_irrefl _ (ltT _ h)
    refine ⟨insert (l i) T, insert_subset (hls i) (hTH.trans hH),
      by rw [card_insert_of_notMem hnot, ht], ?_⟩
    intro a ha
    rcases mem_insert.mp ha with rfl | ha'
    · refine ⟨v, hv, ?_⟩
      intro b hb' hne
      exact (mem_seen.mp (hT ((mem_insert.mp hb').resolve_left hne))).2
    · obtain ⟨w, hw, hw'⟩ := hd a ha'
      refine ⟨w, hw, ?_⟩
      intro b hb' hne
      rcases mem_insert.mp hb' with rfl | hb''
      · exact hc.2 w _ (by rw [hw]; exact ltT a ha')
      · exact hw' b hb'' hne

end Zaker

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_14233_c2.main := by
  refine ⟨fun b => Zaker.threshold (b+1) (b+1), ?_⟩
  intro V _ G hm
  apply csSup_le'
  rintro m ⟨c, hc⟩
  by_contra! h
  let k := bChromaticNumber G + 1
  have hs : Zaker.threshold k k ≤ (univ : Finset (Fin m)).card := by
    rw [card_univ, Fintype.card_fin]
    exact h.le
  obtain ⟨T, _, ht, hd⟩ := Zaker.extract hm c hc (Nat.lt_succ_self _) k univ hs
  exact (Nat.lt_succ_self _).not_ge (Zaker.dense hm c T ht hd)
