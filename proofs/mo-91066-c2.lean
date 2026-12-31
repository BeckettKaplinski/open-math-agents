import OMAStatements.S_mo_91066_c2

namespace OMA.S_mo_91066_c2

local instance : Fintype AB where
  elems := {.a, .b}
  complete x := by cases x <;> simp

private def avoid {α : Type} (F : Finset (List α)) : Language α :=
  {x | ∀ f ∈ F, ¬ f <:+: x}

/- 一个左商只需记录是否已经遇到禁词，以及当前后缀匹配了哪些禁词前缀。 -/
private theorem regular_avoid {α : Type} (F : Finset (List α)) : (avoid F).IsRegular := by
  classical
  let P := F.biUnion fun f => f.inits.toFinset
  let readout (s : Prop × Set ↥P) : Language α :=
    {y | s.1 ∧ ∀ f ∈ F, ¬ f <:+: y ∧
      ¬ ∃ (l : ↥P) (r : List α), f = l.val ++ r ∧ l ∈ s.2 ∧ r <+: y}
  apply Language.IsRegular.of_finite_range_leftQuotient
  apply (Set.finite_range readout).subset
  rintro _ ⟨x, rfl⟩
  refine ⟨(x ∈ avoid F, {l | l.val <:+ x}), ?_⟩
  apply Language.ext
  intro y
  rw [Language.mem_leftQuotient]
  constructor
  · rintro ⟨hx, hy⟩ f hf h
    rcases List.infix_append_iff.mp h with h | h | ⟨l, r, he, hl, hr⟩
    · exact hx f hf h
    · exact (hy f hf).1 h
    · have hp : l ∈ P := Finset.mem_biUnion.mpr
        ⟨f, hf, List.mem_toFinset.mpr ((List.mem_inits l f).mpr ⟨r, he.symm⟩)⟩
      exact (hy f hf).2 ⟨⟨l, hp⟩, r, he, hl, hr⟩
  · intro h
    refine ⟨fun f hf hi => h f hf (List.infix_append_iff.mpr (.inl hi)), ?_⟩
    intro f hf
    refine ⟨fun hi => h f hf (List.infix_append_iff.mpr (.inr (.inl hi))), ?_⟩
    rintro ⟨l, r, he, hl, hr⟩
    exact h f hf (List.infix_append_iff.mpr (.inr (.inr ⟨l.val, r, he, hl, hr⟩)))

/- 在同态像的任意切点，向右移到下一个字母像的边界，余下的片段长度有界。 -/
private theorem cut_image {α : Type} (g : α → List AB) (k : ℕ)
    (hg : ∀ a, (g a).length ≤ k) (u : List α) (x y : List AB)
    (he : u.flatMap g = x ++ y) :
    ∃ (p t : List α) (b : List AB), u = p ++ t ∧ p.flatMap g = x ++ b ∧
      y = b ++ t.flatMap g ∧ b.length ≤ k := by
  induction u generalizing x with
  | nil =>
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp he.symm
    exact ⟨[], [], [], rfl, rfl, rfl, Nat.zero_le _⟩
  | cons a u ih =>
    rw [List.flatMap_cons] at he
    rcases List.append_eq_append_iff.mp he with ⟨v, rfl, hv⟩ | ⟨b, hb, hy⟩
    · obtain ⟨p, t, b, hu, hp, ht, hk⟩ := ih v hv
      exact ⟨a :: p, t, b, by rw [hu, List.cons_append],
        by rw [List.flatMap_cons, hp, List.append_assoc], ht, hk⟩
    · have h := hg a
      rw [hb, List.length_append] at h
      exact ⟨[a], u, b, rfl, by simpa using hb, hy, by omega⟩

/- 同态像的每个左商都是有限多个语言的并。每一项由余下片段和原语言的左商确定。 -/
private theorem regular_image {α : Type} [Fintype α] (g : α → List AB)
    (K : Language α) (hK : K.IsRegular) :
    Language.IsRegular ((fun u : List α => u.flatMap g) '' (K : Set (List α))) := by
  classical
  let k := Finset.univ.sup fun a => (g a).length
  let B := {b : List AB | b.length ≤ k}
  let : Fintype ↥B := (List.finite_length_le AB k).fintype
  let Q := Set.range K.leftQuotient
  let : Fintype ↥Q := hK.finite_range_leftQuotient.fintype
  let readout (P : Set (↥B × ↥Q)) : Language AB :=
    {y | ∃ i ∈ P, ∃ t ∈ i.2.val, y = i.1.val ++ t.flatMap g}
  apply Language.IsRegular.of_finite_range_leftQuotient
  apply (Set.finite_range readout).subset
  rintro _ ⟨x, rfl⟩
  refine ⟨{i | ∃ p : List α, p.flatMap g = x ++ i.1.val ∧ K.leftQuotient p = i.2.val}, ?_⟩
  apply Language.ext
  intro y
  change _ ↔ ∃ u : List α, u ∈ K ∧ u.flatMap g = x ++ y
  constructor
  · rintro ⟨i, ⟨p, hp, hq⟩, t, ht, hy⟩
    rw [← hq, Language.mem_leftQuotient] at ht
    exact ⟨p ++ t, ht, by rw [List.flatMap_append, hp, hy, List.append_assoc]⟩
  · rintro ⟨u, hu, he⟩
    have hg : ∀ a, (g a).length ≤ k :=
      fun a => Finset.le_sup (f := fun c => (g c).length) (Finset.mem_univ a)
    obtain ⟨p, t, b, rfl, hp, hy, hb⟩ := cut_image g k hg u x y he
    exact ⟨(⟨b, hb⟩, ⟨K.leftQuotient p, p, rfl⟩), ⟨p, hp, rfl⟩, t, hu, hy⟩

private theorem necessary (L : Language AB) (h : Generated L) :
    L.IsRegular ∧ BoundedBlocks L := by
  obtain ⟨n, w, F, rfl⟩ := h
  let g : AB ⊕ Fin n → List AB := Sum.elim (fun c => [c]) w
  refine ⟨regular_image g (avoid F) (regular_avoid F), ?_⟩
  refine ⟨Finset.univ.sup (fun a => (g a).length), ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  refine ⟨(u.map g).filter (fun l => l ≠ []), List.flatten_filter_ne_nil, ?_, ?_⟩
  · intro b hb
    obtain ⟨hm, hn⟩ := List.mem_filter.mp hb
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hm
    exact ⟨of_decide_eq_true hn, Finset.le_sup (f := fun c => (g c).length) (Finset.mem_univ a)⟩
  · intro t ht
    obtain ⟨v, hv, rfl⟩ := List.infix_filter_iff.mp ht
    obtain ⟨s, hs, rfl⟩ := List.infix_map_iff.mp hv
    rw [List.flatten_filter_ne_nil]
    exact ⟨s, fun f hf hi => hu f hf (hi.trans hs), rfl⟩

/- 单个字母和相邻字母对上的约束都可用有限禁词集表达。 -/
private def Legal {α : Type} (ok : α → Prop) (link : α → α → Prop) (u : List α) : Prop :=
  (∀ a ∈ u, ok a) ∧ ∀ a b, [a, b] <:+: u → link a b

private theorem legal_cons {α : Type} {ok : α → Prop} {link : α → α → Prop}
    {a : α} {u : List α} :
    Legal ok link (a :: u) ↔
      ok a ∧ Legal ok link u ∧ ∀ b v, u = b :: v → link a b := by
  constructor
  · rintro ⟨hs, hp⟩
    refine ⟨hs a List.mem_cons_self,
      ⟨fun b hb => hs b (List.mem_cons_of_mem a hb), fun b c h => hp b c (List.infix_cons h)⟩,
      ?_⟩
    rintro b v rfl
    exact hp a b (List.prefix_append [a, b] v).isInfix
  · rintro ⟨ha, ⟨hs, hp⟩, hlink⟩
    constructor
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | h
      · exact ha
      · exact hs b h
    · intro b c h
      rcases List.infix_cons_iff.mp h with h | h
      · obtain ⟨rfl, hc⟩ := List.cons_prefix_cons.mp h
        obtain ⟨v, hv, _⟩ := List.cons_prefix_iff.mp hc
        exact hlink c v hv
      · exact hp b c h

private theorem finite_rules {α : Type} [Fintype α] (ok : α → Prop) (link : α → α → Prop) :
    ∃ F : Finset (List α), ∀ u, u ∈ avoid F ↔ Legal ok link u := by
  classical
  let singles := (Finset.univ.filter fun a => ¬ ok a).image fun a => [a]
  let pairs := (Finset.univ.filter fun p : α × α => ¬ link p.1 p.2).image fun p => [p.1, p.2]
  refine ⟨singles ∪ pairs, fun u => ?_⟩
  constructor
  · intro h
    constructor
    · intro a ha
      by_contra hn
      exact h [a] (Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩, rfl⟩))
        ((List.singleton_infix_iff a u).mpr ha)
    · intro a b hab
      by_contra hn
      exact h [a, b] (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩, rfl⟩)) hab
  · rintro ⟨hs, hp⟩ f hf hi
    rcases Finset.mem_union.mp hf with h | h
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp ha).2 (hs a ((List.singleton_infix_iff a u).mp hi))
    · obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hab).2 (hp a b hi)

section Encoding

variable {σ α : Type} (M : DFA AB σ) (g : α → List AB) (src : α → Set σ)

/- 每个编码字母标记一个块和读块前的状态集。允许从起点重新读任意一段。
   块结束时须接受，且所有所得状态都必须传给下一块。 -/
private def good (a : α) : Prop :=
  M.start ∈ src a ∧ ∀ q ∈ src a, M.evalFrom q (g a) ∈ M.accept

private def follows (a b : α) : Prop :=
  ∀ q ∈ src a, M.evalFrom q (g a) ∈ src b

private theorem sound_from (a : α) (u : List α)
    (hu : Legal (good M g src) (follows M g src) (a :: u)) :
    ∀ q ∈ src a, M.evalFrom q ((a :: u).flatMap g) ∈ M.accept := by
  induction u generalizing a with
  | nil =>
    intro q hq
    simpa using (legal_cons.mp hu).1.2 q hq
  | cons b u ih =>
    obtain ⟨_, ht, hl⟩ := legal_cons.mp hu
    intro q hq
    rw [List.flatMap_cons, DFA.evalFrom_of_append]
    exact ih b ht _ (hl b u rfl q hq)

/- 编码时维持如下不变量：从 S 中任一状态出发，读完剩余任一整块前缀都能接受。
   读过一个块后，把起点加入所得状态集，代表从下一块开始的新区间。 -/
private theorem encode (k : ℕ)
    (supply : ∀ (S : Set σ) (b : List AB), b ≠ [] → b.length ≤ k →
      ∃ a, src a = S ∧ g a = b)
    (bs : List (List AB)) (hb : ∀ b ∈ bs, b ≠ [] ∧ b.length ≤ k)
    (hi : ∀ t : List (List AB), t <:+: bs → t.flatten ∈ M.accepts)
    (S : Set σ) (hs : M.start ∈ S)
    (hp : ∀ q ∈ S, ∀ t : List (List AB), t <+: bs → M.evalFrom q t.flatten ∈ M.accept) :
    ∃ u : List α, u.flatMap g = bs.flatten ∧ Legal (good M g src) (follows M g src) u ∧
      ∀ a v, u = a :: v → src a = S := by
  induction bs generalizing S with
  | nil => exact ⟨[], rfl, by simp [Legal], by simp⟩
  | cons b bs ih =>
    obtain ⟨hne, hle⟩ := hb b List.mem_cons_self
    obtain ⟨a, hsa, hga⟩ := supply S b hne hle
    let T := insert M.start ((fun q => M.evalFrom q b) '' S)
    have hstep : ∀ q ∈ S, ∀ t : List (List AB), t <+: bs →
        M.evalFrom (M.evalFrom q b) t.flatten ∈ M.accept := by
      intro q hq t ht
      rw [← DFA.evalFrom_of_append]
      exact hp q hq (b :: t) (List.cons_prefix_cons.mpr ⟨rfl, ht⟩)
    have hnext : ∀ q ∈ T, ∀ t : List (List AB), t <+: bs →
        M.evalFrom q t.flatten ∈ M.accept := by
      intro q hq t ht
      rcases hq with rfl | ⟨r, hr, rfl⟩
      · exact hi t (List.infix_cons ht.isInfix)
      · exact hstep r hr t ht
    obtain ⟨u, hu, hl, hsrc⟩ := ih
      (fun c hc => hb c (List.mem_cons_of_mem b hc))
      (fun t ht => hi t (List.infix_cons ht)) T (Set.mem_insert _ _) hnext
    refine ⟨a :: u, by rw [List.flatMap_cons, hu, hga, List.flatten_cons],
      legal_cons.mpr ⟨?_, hl, ?_⟩, ?_⟩
    · unfold good
      rw [hsa, hga]
      exact ⟨hs, fun q hq => hstep q hq [] List.nil_prefix⟩
    · intro c v hv
      unfold follows
      rw [hsa, hga, hsrc c v hv]
      exact fun q hq => Or.inr ⟨q, hq, rfl⟩
    · intro c v hc
      rw [← (List.cons.inj hc).1]
      exact hsa

end Encoding

private theorem sufficient (L : Language AB) (hr : L.IsRegular) (h : BoundedBlocks L) :
    Generated L := by
  classical
  obtain ⟨k, hk⟩ := h
  by_cases he : [] ∈ L
  · obtain ⟨σ, inst, M, rfl⟩ := hr
    let B := {b : List AB | b ≠ [] ∧ b.length ≤ k}
    let : Fintype ↥B :=
      ((List.finite_length_le AB k).subset (show B ⊆ _ from fun _ hb => hb.2)).fintype
    let n := Fintype.card (Set σ × ↥B)
    let e : Fin n ≃ Set σ × ↥B := (Fintype.equivFin _).symm
    let w : Fin n → List AB := fun i => (e i).2.val
    let g : AB ⊕ Fin n → List AB := Sum.elim (fun c => [c]) w
    let src : AB ⊕ Fin n → Set σ := Sum.elim (fun _ => ∅) (fun i => (e i).1)
    have supply : ∀ (S : Set σ) (b : List AB), b ≠ [] → b.length ≤ k →
        ∃ a, src a = S ∧ g a = b := by
      intro S b hne hle
      obtain ⟨i, hi⟩ := e.surjective (S, ⟨b, hne, hle⟩)
      refine ⟨Sum.inr i, ?_⟩
      change (e i).1 = S ∧ (e i).2.val = b
      rw [hi]
      exact ⟨rfl, rfl⟩
    obtain ⟨F, hF⟩ := finite_rules (good M g src) (follows M g src)
    refine ⟨n, w, F, ?_⟩
    apply Language.ext
    intro x
    constructor
    · intro hx
      obtain ⟨bs, hbs, hb, hi⟩ := hk x hx
      obtain ⟨u, hu, hl, _⟩ := encode M g src k supply bs hb hi {M.start} rfl (by
        intro q hq t ht
        obtain rfl : q = M.start := hq
        exact hi t ht.isInfix)
      exact ⟨u, (hF u).mpr hl, hu.trans hbs⟩
    · rintro ⟨u, hu, rfl⟩
      have hl := (hF u).mp hu
      cases u with
      | nil => exact he
      | cons a u =>
        exact sound_from M g src a u hl M.start (legal_cons.mp hl).1.1
  · refine ⟨0, fun _ => [], {[]}, ?_⟩
    apply Language.ext
    intro x
    constructor
    · intro hx
      obtain ⟨bs, _, _, hi⟩ := hk x hx
      exact (he (hi [] List.nil_infix)).elim
    · rintro ⟨u, hu, _⟩
      exact (hu [] (Finset.mem_singleton_self _) List.nil_infix).elim

end OMA.S_mo_91066_c2

open OMA.S_mo_91066_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_91066_c2.main := by
  intro L
  exact ⟨necessary L, fun h => sufficient L h.1 h.2⟩
