import OMAStatements.S_mo_386735_c2

open OMA.S_mo_386735_c2

namespace Naming40

variable {G H : Graph} [DecidableRel G.Adj] [DecidableRel H.Adj]
variable {k l m d d' : ℕ} {p q : List V} {x y : V}

@[simp] lemma unused_iff : x ∈ unused p ↔ x ∉ p := by simp [unused]

lemma unused_cons (x : V) (p : List V) : unused (x :: p) = (unused p).erase x := by
  ext
  simp

lemma same_col (h : column G p x = column G p y) (z : V) (hz : z ∈ p) :
    G.Adj x z ↔ G.Adj y z := by
  have e := List.map_eq_map_iff.mp h z (List.mem_reverse.mpr hz)
  simpa using e

/- 两列若相同，邻域的对称差只能落在未选的点中。
   若两点不相邻，还要给这两点本身各留一个位置。 -/
def Valid (G : Graph) [DecidableRel G.Adj] (d : ℕ) : Prop :=
  ∀ p : List V, (unused p).card ≤ d → Set.InjOn (column G p) ↑(unused p)

lemma valid_cut (h : G.IsSRGWith 40 k l m) : Valid G (cutoff k l m) := by
  intro p hp x hx y hy he
  change x ∈ unused p at hx
  change y ∈ unused p at hy
  by_contra ne
  let A := G.neighborFinset x
  let B := G.neighborFinset y
  let D := (A ∪ B) \ (A ∩ B)
  have sub : D ⊆ unused p := by
    intro z hz
    rw [unused_iff]
    intro hz'
    have eq := same_col he z hz'
    simp only [D, A, B, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter,
      SimpleGraph.mem_neighborFinset, eq] at hz
    tauto
  have hu : (A ∪ B).card + (A ∩ B).card = k + k := by
    rw [Finset.card_union_add_card_inter]
    simp [A, B, h.regular.degree_eq]
  have hd : D.card + (A ∩ B).card = (A ∪ B).card :=
    Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left.trans Finset.subset_union_left)
  have hl := Finset.card_le_card sub
  unfold cutoff at hp
  by_cases adj : G.Adj x y
  · have ha : (A ∪ B).card = 2 * k - l := h.card_neighborFinset_union_of_adj adj
    have pos : 0 < (unused p).card := Finset.card_pos.mpr ⟨x, hx⟩
    have hk : k ≤ (A ∪ B).card := by
      simpa [A, h.regular.degree_eq] using
        (Finset.card_le_card (show A ⊆ A ∪ B from Finset.subset_union_left))
    omega
  · have ha : (A ∪ B).card = 2 * k - m :=
      h.card_neighborFinset_union_of_not_adj ne adj
    have nx : x ∉ D := by simp [D, A, B, show ¬ G.Adj y x from fun e => adj e.symm]
    have ny : y ∉ D := by simp [D, A, B, adj]
    have hh := Finset.card_le_card
      (show insert x (insert y D) ⊆ unused p from
        Finset.insert_subset hx (Finset.insert_subset hy sub))
    rw [Finset.card_insert_of_notMem (by simp [ne, nx]), Finset.card_insert_of_notMem ny] at hh
    have hk : k ≤ (A ∪ B).card := by
      simpa [A, h.regular.degree_eq] using
        (Finset.card_le_card (show A ⊆ A ∪ B from Finset.subset_union_left))
    omega

def cell (G : Graph) [DecidableRel G.Adj] (p : List V) (v : V) : Finset V :=
  (unused p).filter fun w => column G p v = column G p w

lemma priority_spec (hd : Valid G d) (hx : x ∈ unused p) :
    priority G d p x = toLex ((cell G p x).card, (column G p x).map Bool.not) := by
  unfold priority
  dsimp only
  split
  next hc =>
    have he : cell G p x = {x} := by
      ext w
      simp only [cell, Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => (hd p hc hx h.1 h.2).symm, by rintro rfl; exact ⟨hx, rfl⟩⟩
    rw [he, Finset.card_singleton]
  next =>
    dsimp only
    rw [Multiset.count_map]
    rfl

lemma mem_target : x ∈ target G d p ↔
    x ∈ unused p ∧ ∀ y ∈ unused p, priority G d p x ≤ priority G d p y := by
  unfold target
  dsimp only
  split
  next h =>
    rw [Finset.mem_filter]
    refine and_congr_right fun hx => ⟨fun he y hy => ?_, fun hm => ?_⟩
    · rw [he]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hy)
    · apply le_antisymm
      · apply Finset.le_min'
        intro a ha
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
        exact hm v hv
      · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hx)
  next h =>
    simp [Finset.not_nonempty_iff_eq_empty.mp h]

lemma target_nonempty (hs : (unused p).Nonempty) : (target G d p).Nonempty := by
  obtain ⟨v, hv, hm⟩ := Finset.exists_min_image _ (priority G d p) hs
  exact ⟨v, mem_target.mpr ⟨hv, hm⟩⟩

lemma target_same (hx : x ∈ target G d p) (hy : y ∈ target G d p) :
    column G p x = column G p y := by
  obtain ⟨ax, bx⟩ := mem_target.mp hx
  obtain ⟨ay, by'⟩ := mem_target.mp hy
  have e := le_antisymm (bx y ay) (by' x ax)
  exact (List.map_injective_iff.mpr Bool.not_injective)
    (congrArg Prod.snd (toLex_inj.mp e))

lemma choice_sub : choices G d p ⊆ target G d p := by
  unfold choices
  dsimp only
  split
  · exact Finset.filter_subset _ _
  · exact Finset.Subset.refl _

lemma choice_unused (hx : x ∈ choices G d p) : x ∈ unused p :=
  (mem_target.mp (choice_sub hx)).1

lemma first_choice (h : (target G d p).Nonempty) :
    (target G d p).min' h ∈ choices G d p := by
  unfold choices
  dsimp only
  split
  · exact Finset.mem_filter.mpr ⟨Finset.min'_mem _ h, fun y hy => Finset.min'_le _ _ hy⟩
  · exact Finset.min'_mem _ h

lemma choice_nonempty (h : (unused p).Nonempty) : (choices G d p).Nonempty :=
  ⟨_, first_choice (target_nonempty h)⟩

lemma col_map (e : G ≃g H) (p : List V) (v : V) :
    column H (p.map e) (e v) = column G p v := by
  simp [column, ← List.map_reverse, List.map_map, Function.comp_def, e.map_adj_iff]

omit [DecidableRel G.Adj] [DecidableRel H.Adj] in
lemma unused_map (e : G ≃g H) (p : List V) (v : V) :
    e v ∈ unused (p.map e) ↔ v ∈ unused p := by
  simp [e.injective.eq_iff]

lemma priority_map (hg : Valid G d) (hh : Valid H d') (e : G ≃g H)
    (p : List V) (v : V) (hv : v ∈ unused p) :
    priority H d' (p.map e) (e v) = priority G d p v := by
  have hc : ∀ w, e w ∈ cell H (p.map e) (e v) ↔ w ∈ cell G p v := by
    intro w
    simp only [cell, Finset.mem_filter, unused_map, col_map]
  have cnt : (cell G p v).card = (cell H (p.map e) (e v)).card := by
    refine Finset.card_bij (fun w _ => e w) (fun w hw => (hc w).mpr hw)
      (fun _ _ _ _ he => e.injective he) ?_
    intro w hw
    obtain ⟨z, rfl⟩ := e.surjective w
    exact ⟨z, (hc z).mp hw, rfl⟩
  rw [priority_spec hg hv, priority_spec hh ((unused_map e p v).mpr hv), cnt, col_map]

lemma target_map (hg : Valid G d) (hh : Valid H d') (e : G ≃g H) (hx : x ∈ target G d p) :
    e x ∈ target H d' (p.map e) := by
  obtain ⟨h, hm⟩ := mem_target.mp hx
  refine mem_target.mpr ⟨(unused_map e p x).mpr h, ?_⟩
  intro w hw
  obtain ⟨z, rfl⟩ := e.surjective w
  have hz := (unused_map e p z).mp hw
  rw [priority_map hg hh e p x h, priority_map hg hh e p z hz]
  exact hm z hz

/- 如果同构所指向的候选点被剪掉，就把它与保留的点互换。
   参数界保证在尾段不可能剪掉另一个具有相同模式的点。 -/
lemma represent (h : Valid H d') (hy : y ∈ target H d' q) :
    ∃ f : H ≃g H, q.map f = q ∧ f y ∈ choices H d' q := by
  by_cases he : y ∈ choices H d' q
  · exact ⟨RelIso.refl _, List.map_id _, he⟩
  have ht : (target H d' q).Nonempty := ⟨y, hy⟩
  let z := (target H d' q).min' ht
  have hz : z ∈ choices H d' q := first_choice ht
  have hzt := choice_sub hz
  have hn : y ≠ z := by rintro rfl; exact he hz
  have ay := (mem_target.mp hy).1
  have az := (mem_target.mp hzt).1
  have hs : ∀ a b, H.Adj (Equiv.swap y z a) (Equiv.swap y z b) ↔ H.Adj a b := by
    unfold choices at he
    dsimp only at he
    split at he
    next hr =>
      rcases hr with hc | hs
      · exact (hn (h q hc ay az (target_same hy hzt))).elim
      · exact hs y hy z hzt hn
    next => exact (he hy).elim
  let f : H ≃g H := { toEquiv := Equiv.swap y z, map_rel_iff' := @hs }
  refine ⟨f, ?_, ?_⟩
  · change q.map (Equiv.swap y z) = q
    apply List.map_congr_left _ |>.trans (List.map_id _)
    intro v hv
    exact Equiv.swap_apply_of_ne_of_ne
      (fun e => unused_iff.mp ay (e ▸ hv)) (fun e => unused_iff.mp az (e ▸ hv))
  · change Equiv.swap y z y ∈ _
    rwa [Equiv.swap_apply_left]

lemma branch_eq (n : ℕ) (h : (choices G d p).Nonempty) :
    ∃ x ∈ choices G d p,
      search G d (n+1) p = column G p x :: search G d n (x :: p) := by
  rw [search]
  rw [dif_pos h]
  exact (Finset.mem_image.mp (Finset.min'_mem _ _)).imp fun _ a => ⟨a.1, a.2.symm⟩

lemma branch_le (n : ℕ) (hx : x ∈ choices G d p) :
    search G d (n+1) p ≤ column G p x :: search G d n (x :: p) := by
  rw [search]
  rw [dif_pos (show (choices G d p).Nonempty from ⟨x, hx⟩)]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hx)

lemma search_le (hs : Valid G d) (h : Valid H d') (n : ℕ) (p : List V) (e : G ≃g H) :
    search H d' n (p.map e) ≤ search G d n p := by
  induction n generalizing p e with
  | zero => simp [search]
  | succ n ih =>
    by_cases hc : (choices G d p).Nonempty
    · obtain ⟨v, hv, he⟩ := branch_eq n hc
      obtain ⟨f, hf, ha⟩ := represent h (target_map hs h e (choice_sub hv))
      let g : G ≃g H := e.trans f
      have hg : p.map g = p.map e := by
        rw [List.map_map] at hf
        exact hf
      have hb : g v ∈ choices H d' (p.map e) := ha
      have hw := ih (v :: p) g
      rw [List.map_cons, hg] at hw
      rw [he]
      apply (branch_le n hb).trans
      have heq : column H (p.map e) (g v) = column G p v := by
        rw [← hg, col_map]
      rw [heq]
      exact List.cons_le_cons _ hw
    · have hh : ¬ (choices H d' (p.map e)).Nonempty := by
        rintro ⟨w, hw⟩
        obtain ⟨v, rfl⟩ := e.surjective w
        exact hc (choice_nonempty ⟨v, (unused_map e p v).mp (choice_unused hw)⟩)
      simp only [search, dif_neg hc, dif_neg hh, le_refl]

/- 每条被选中的路径确实给出全体顶点的一种无重复排列。 -/
def columns (G : Graph) [DecidableRel G.Adj] : List V → List V → Code
  | _, [] => []
  | p, x :: xs => column G p x :: columns G (x :: p) xs

lemma realize (d n : ℕ) (p : List V) (hp : p.Nodup) (hn : (unused p).card = n) :
    ∃ xs : List V, xs.Nodup ∧ (∀ v ∈ xs, v ∉ p) ∧ (∀ v : V, v ∈ p ∨ v ∈ xs) ∧
      search G d n p = columns G p xs := by
  induction n generalizing p with
  | zero =>
    refine ⟨[], List.nodup_nil, by simp, fun v => Or.inl ?_, rfl⟩
    by_contra hv
    have hm : v ∈ unused p := unused_iff.mpr hv
    rw [Finset.card_eq_zero.mp hn] at hm
    exact Finset.notMem_empty _ hm
  | succ n ih =>
    have hs : (unused p).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hx, he⟩ := branch_eq n (choice_nonempty (G := G) (d := d) hs)
    have ha := choice_unused hx
    have hq : (unused (x :: p)).card = n := by
      rw [unused_cons, Finset.card_erase_of_mem ha, hn, Nat.add_sub_cancel]
    obtain ⟨xs, hnd, hdis, hall, hc⟩ :=
      ih (x :: p) (List.nodup_cons.mpr ⟨unused_iff.mp ha, hp⟩) hq
    refine ⟨x :: xs, ?_, ?_, ?_, ?_⟩
    · exact List.nodup_cons.mpr ⟨fun h => hdis x h (List.mem_cons_self), hnd⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hm
      · exact unused_iff.mp ha
      · exact fun hw => hdis v hm (List.mem_cons_of_mem _ hw)
    · intro v
      specialize hall v
      simp only [List.mem_cons] at hall ⊢
      tauto
    · rw [he, hc, columns]

lemma order_exists (G : Graph) [DecidableRel G.Adj] (d : ℕ) :
    ∃ xs : List V, xs.Nodup ∧ (∀ v : V, v ∈ xs) ∧
      search G d 40 [] = columns G [] xs := by
  obtain ⟨xs, hn, _, hall, hc⟩ :=
    realize (G := G) d 40 [] List.nodup_nil (by simp [unused, V])
  exact ⟨xs, hn, by simpa using hall, hc⟩

lemma width (G : Graph) [DecidableRel G.Adj] (p xs : List V) :
    2 * (columns G p xs).flatten.length + xs.length =
      2 * p.length * xs.length + xs.length * xs.length := by
  induction xs generalizing p with
  | nil => simp [columns]
  | cons v vs ih =>
    have h := ih (v :: p)
    simp only [columns, List.flatten_cons, List.length_append, column, List.length_map,
      List.length_reverse, List.length_cons] at h ⊢
    nlinarith

lemma name_length (G : Graph) [DecidableRel G.Adj] (k l m : ℕ) :
    (name G k l m).length = 780 := by
  obtain ⟨xs, hx, ax, cx⟩ := order_exists G (cutoff k l m)
  have len : xs.length = 40 := by
    simpa [V] using Fintype.card_congr (List.Nodup.getEquivOfForallMemList xs hx ax)
  have h := width G [] xs
  rw [len, List.length_nil] at h
  rw [name, cx]
  omega

lemma match_orders (xs ys : List V) (hx : xs.Nodup) (hy : ys.Nodup)
    (ax : ∀ v, v ∈ xs) (ay : ∀ v, v ∈ ys) :
    ∃ e : V ≃ V, xs.map e = ys := by
  let a := List.Nodup.getEquivOfForallMemList xs hx ax
  let b := List.Nodup.getEquivOfForallMemList ys hy ay
  have len : xs.length = ys.length := by
    simpa using Fintype.card_congr (a.trans b.symm)
  let e := a.symm.trans ((finCongr len).trans b)
  refine ⟨e, List.ext_get (by simp [len]) ?_⟩
  intro i hi hj
  have hi' : i < xs.length := by simpa using hi
  simp only [List.get_eq_getElem, List.getElem_map]
  change b (finCongr len (a.symm (a ⟨i, hi'⟩))) = b ⟨i, hj⟩
  rw [a.symm_apply_apply]
  rfl

/- 按列读取上三角。在加入新点时，新的一列给出它与所有旧点的邻接关系。 -/
lemma read_columns (e : V ≃ V) (p xs : List V)
    (hp : ∀ a ∈ p, ∀ b ∈ p, H.Adj (e a) (e b) ↔ G.Adj a b)
    (hc : (columns G p xs).flatten = (columns H (p.map e) (xs.map e)).flatten) :
    ∀ a, a ∈ p ∨ a ∈ xs → ∀ b, b ∈ p ∨ b ∈ xs → (H.Adj (e a) (e b) ↔ G.Adj a b) := by
  induction xs generalizing p with
  | nil => simpa using hp
  | cons v xs ih =>
    simp only [List.map_cons, columns, List.flatten_cons] at hc
    have hlen : (column G p v).length = (column H (p.map e) (e v)).length := by
      simp [column]
    have heq := List.append_inj_left hc hlen
    have htail := List.append_inj_right hc hlen
    have hv : ∀ w ∈ p, H.Adj (e v) (e w) ↔ G.Adj v w := by
      have t := heq.symm
      simp only [column, ← List.map_reverse, List.map_map, Function.comp_def] at t
      intro w hw
      simpa using List.map_eq_map_iff.mp t w (List.mem_reverse.mpr hw)
    have hq : ∀ a ∈ v :: p, ∀ b ∈ v :: p, H.Adj (e a) (e b) ↔ G.Adj a b := by
      intro a ha b hb
      rcases List.mem_cons.mp ha with rfl | hau <;>
        rcases List.mem_cons.mp hb with rfl | hbu
      · simp
      · exact hv _ hbu
      · rw [H.adj_comm, G.adj_comm]; exact hv _ hau
      · exact hp a hau b hbu
    intro a ha b hb
    apply ih (v :: p) hq htail a _ b _
    · simp only [List.mem_cons] at ha ⊢
      tauto
    · simp only [List.mem_cons] at hb ⊢
      tauto

lemma recover (hc : (search G d 40 []).flatten = (search H d' 40 []).flatten) : Nonempty (G ≃g H) := by
  obtain ⟨xs, hx, ax, cx⟩ := order_exists G d
  obtain ⟨ys, hy, ay, cy⟩ := order_exists H d'
  obtain ⟨e, he⟩ := match_orders xs ys hx hy ax ay
  rw [cx, cy, ← he] at hc
  have h := read_columns (G := G) (H := H) e [] xs (by simp) hc
  exact ⟨{ toEquiv := e, map_rel_iff' := fun {a b} => h a (Or.inr (ax a)) b (Or.inr (ax b)) }⟩

lemma complete {k' l' m' : ℕ} (hg : G.IsSRGWith 40 k l m)
    (hh : H.IsSRGWith 40 k' l' m') :
    name G k l m = name H k' l' m' ↔ Nonempty (G ≃g H) := by
  refine ⟨fun h => recover h, ?_⟩
  rintro ⟨e⟩
  apply congrArg List.flatten
  exact le_antisymm (search_le (valid_cut hh) (valid_cut hg) 40 [] e.symm)
    (search_le (valid_cut hg) (valid_cut hh) 40 [] e)

/- 对于表中的参数，任何一对不同的顶点都不能单独互换。
   对其余 38 点使用已证明的列分离性质即可。 -/
lemma separated (h : G.IsSRGWith 40 12 2 4)
    (hs : ∀ a b, G.Adj (Equiv.swap x y a) (Equiv.swap x y b) ↔ G.Adj a b) :
    x = y := by
  by_contra hn
  let r := (({x, y} : Finset V)ᶜ).toList
  have hu : unused r = {x, y} := by
    ext z
    simp only [unused_iff, r, Finset.mem_toList, Finset.mem_compl, not_not]
  have hr : (unused r).card ≤ 17 := by rw [hu, Finset.card_pair hn]; decide
  apply hn
  apply valid_cut h r hr (show x ∈ unused r by simp [hu]) (show y ∈ unused r by simp [hu])
  apply List.map_eq_map_iff.mpr
  intro z hz
  have hz' : z ≠ x ∧ z ≠ y := by simpa [r] using hz
  have hh := hs x z
  rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hz'.1 hz'.2] at hh
  simp [hh]

lemma keep_target (h : G.IsSRGWith 40 12 2 4) (p : List V) :
    choices G 17 p = target G 17 p := by
  apply Finset.Subset.antisymm choice_sub
  intro x hx
  unfold choices
  dsimp only
  split
  next hc =>
    refine Finset.mem_filter.mpr ⟨hx, fun y hy => le_of_eq ?_⟩
    rcases hc with hc | hs
    · exact valid_cut h p hc (mem_target.mp hx).1 (mem_target.mp hy).1 (target_same hx hy)
    · by_contra hn
      exact hn (separated h (hs x hx y hy hn))
  next => exact hx

lemma start (h : G.IsSRGWith 40 12 2 4) : choices G 17 [] = Finset.univ := by
  rw [keep_target h]
  ext v
  simp [mem_target, priority, column]

/- 一个非空类若严格小于所有其他类，则恰好选中这个类。 -/
lemma smallest (h : G.IsSRGWith 40 12 2 4) (hx : x ∈ unused p)
    (lt : ∀ y ∈ unused p, y ∉ cell G p x → (cell G p x).card < (cell G p y).card) :
    choices G 17 p = cell G p x := by
  rw [keep_target h]
  have hx' : x ∈ target G 17 p := by
    refine mem_target.mpr ⟨hx, ?_⟩
    intro y hy
    by_cases hc : y ∈ cell G p x
    · have he := (Finset.mem_filter.mp hc).2
      unfold priority
      dsimp only
      rw [he]
    · have hd : Valid G 17 := valid_cut h
      rw [priority_spec hd hx, priority_spec hd hy]
      exact Prod.Lex.le_iff.mpr (Or.inl (lt y hy hc))
  ext y
  constructor
  · exact fun hy => Finset.mem_filter.mpr ⟨(mem_target.mp hy).1, target_same hx' hy⟩
  · intro hy
    obtain ⟨hy', he⟩ := Finset.mem_filter.mp hy
    have heq : priority G 17 p x = priority G 17 p y := by
      unfold priority
      dsimp only
      rw [he]
    refine mem_target.mpr ⟨hy', ?_⟩
    rw [← heq]
    exact (mem_target.mp hx').2

lemma first (h : G.IsSRGWith 40 12 2 4) (a : V) :
    choices G 17 [a] = G.neighborFinset a := by
  have ha : (G.neighborFinset a).card = 12 := by simp [h.regular.degree_eq]
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (G.neighborFinset a).card by omega)
  have ax := (G.mem_neighborFinset _ _).mp hx
  have hu : x ∈ unused [a] := by simp [ax.ne.symm]
  have he : cell G [a] x = G.neighborFinset a := by
    ext z
    simp [cell, column, ax.symm, G.adj_comm z a]
    exact fun hz => hz.ne.symm
  refine (smallest h hu ?_).trans he
  intro y _ hy
  rw [he] at hy ⊢
  have hay : ¬ G.Adj y a := fun e => hy ((G.mem_neighborFinset _ _).mpr e.symm)
  have eq : cell G [a] y = (G.neighborFinset a)ᶜ.erase a := by
    ext z
    simp [cell, column, hay, G.adj_comm z a]
  rw [eq, ha, Finset.card_erase_of_mem (by simp), Finset.card_compl, ha]
  simp [V]

lemma second (h : G.IsSRGWith 40 12 2 4) (a b : V) (hab : G.Adj a b) :
    choices G 17 [b, a] = G.neighborFinset a ∩ G.neighborFinset b := by
  let A := G.neighborFinset a
  let B := G.neighborFinset b
  have ha : A.card = 12 := by simp [A, h.regular.degree_eq]
  have hb : B.card = 12 := by simp [B, h.regular.degree_eq]
  have hu : (A ∪ B).card = 22 := h.card_neighborFinset_union_of_adj hab
  have ht : (A ∩ B).card = 2 := by
    have hi := Finset.card_union_add_card_inter A B
    omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (A ∩ B).card by omega)
  simp only [A, B, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hx
  have hux : x ∈ unused [b, a] := by simp [hx.1.ne.symm, hx.2.ne.symm]
  have spec (y z : V) : z ∈ cell G [b, a] y ↔
      (z ≠ b ∧ z ≠ a) ∧ ((G.Adj a y ↔ G.Adj a z) ∧ (G.Adj b y ↔ G.Adj b z)) := by
    simp [cell, column, G.adj_comm y a, G.adj_comm y b, G.adj_comm z a, G.adj_comm z b]
  have he : cell G [b, a] x = A ∩ B := by
    ext z
    rw [spec]
    simp only [hx.1, hx.2, true_iff, A, B, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
    exact and_iff_right_of_imp fun hz => ⟨hz.2.ne.symm, hz.1.ne.symm⟩
  refine (smallest h hux ?_).trans he
  intro y _ hy
  rw [he] at hy ⊢
  rw [ht]
  have hy' : ¬(G.Adj a y ∧ G.Adj b y) := by
    simpa only [A, B, Finset.mem_inter, SimpleGraph.mem_neighborFinset] using hy
  by_cases ay : G.Adj a y
  · have by' : ¬ G.Adj b y := fun e => hy' ⟨ay, e⟩
    have eq : cell G [b, a] y = ((A ∪ B) \ B).erase b := by
      ext z
      rw [spec]
      simp only [A, B, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_union,
        SimpleGraph.mem_neighborFinset, ay, by']
      have ne : G.Adj a z → z ≠ a := fun e => e.ne.symm
      tauto
    rw [eq, Finset.card_erase_of_mem (by simp [A, B, hab]),
      Finset.card_sdiff_of_subset Finset.subset_union_right, hu, hb]
    decide
  by_cases by' : G.Adj b y
  · have eq : cell G [b, a] y = ((A ∪ B) \ A).erase a := by
      ext z
      rw [spec]
      simp only [A, B, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_union,
        SimpleGraph.mem_neighborFinset, ay, by']
      have ne : G.Adj b z → z ≠ b := fun e => e.ne.symm
      tauto
    rw [eq, Finset.card_erase_of_mem (by simp [A, B, hab.symm]),
      Finset.card_sdiff_of_subset Finset.subset_union_left, hu, ha]
    decide
  have eq : cell G [b, a] y = (A ∪ B)ᶜ := by
    ext z
    rw [spec]
    simp only [A, B, Finset.mem_compl, Finset.mem_union, SimpleGraph.mem_neighborFinset,
      ay, by']
    have nz : ¬G.Adj a z → z ≠ b := by rintro hn rfl; exact hn hab
    have nw : ¬G.Adj b z → z ≠ a := by rintro hn rfl; exact hn hab.symm
    tauto
  rw [eq, Finset.card_compl, hu]
  simp [V]

end Naming40

theorem OMA.solution : type_of% @OMA.S_mo_386735_c2.main := by
  refine ⟨fun G _ => Naming40.name_length G, ?_, ?_⟩
  · intro G H _ _ k l m k' l' m' _ _ hg _ _ hh
    exact Naming40.complete hg hh
  · intro G _ hg
    refine ⟨Naming40.start hg, Naming40.first hg, Naming40.second hg, ?_⟩
    intro p hp
    have hinj := Naming40.valid_cut hg p hp
    refine ⟨hinj, Finset.card_le_one.mpr ?_⟩
    intro x hx y hy
    exact hinj (Naming40.choice_unused hx) (Naming40.choice_unused hy)
      (Naming40.target_same (Naming40.choice_sub hx) (Naming40.choice_sub hy))
