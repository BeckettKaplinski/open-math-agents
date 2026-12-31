import OMAStatements.S_mo_137843_c2

namespace OMA.S_mo_137843_c2

variable {n m : ℕ} {D : Type} {r : D → D → Prop}

/- 处理量词时只须避开其余 n - 1 个变量的像，可重用原来的名字。 -/
theorem rename_exists (h : n ≤ m) (σ : Fin n → Fin m) (a : F n) :
    ∃ b, Rename σ a b := by
  induction a generalizing σ with
  | rel x y => exact ⟨_, .rel x y⟩
  | bot => exact ⟨_, .bot⟩
  | imp a b ha hb =>
    obtain ⟨c, hc⟩ := ha σ
    obtain ⟨d, hd⟩ := hb σ
    exact ⟨_, .imp hc hd⟩
  | all x a ha =>
    have less : ((Finset.univ.erase x).image σ).card < (Finset.univ : Finset (Fin m)).card := by
      apply lt_of_le_of_lt Finset.card_image_le
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Finset.card_univ,
        Fintype.card_fin, Fintype.card_fin]
      have hx := x.isLt
      omega
    obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card less
    obtain ⟨b, hb⟩ := ha (Function.update σ x z)
    refine ⟨_, .all (fun y hy he => hz ?_) hb⟩
    exact Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨hy, Finset.mem_univ _⟩, he⟩

theorem Rename.holds {σ : Fin n → Fin m} {a : F n} {b : F m}
    (h : Rename σ a b) (r : D → D → Prop) (e : Fin m → D) :
    Holds r e b ↔ Holds r (e ∘ σ) a := by
  induction h generalizing e with
  | rel => rfl
  | bot => rfl
  | imp _ _ ih ik => simp only [Holds, ih, ik]
  | @all σ a b x z fresh _ ih =>
    simp only [Holds]
    apply forall_congr'
    intro d
    rw [ih]
    have eq : Function.update e z d ∘ Function.update σ x z =
        Function.update (e ∘ σ) x d := by
      funext y
      by_cases hxy : y = x
      · subst y
        simp
      · simp only [Function.comp_apply, Function.update_of_ne hxy,
          Function.update_of_ne (fresh y hxy)]
    rw [eq]

/- 可靠性。用同一结构中逐行的赋值解释一张表。 -/
def Signed (s : Bool) (p : Prop) : Prop := if s then p else ¬p

def Fits (r : D → D → Prop) (E : ℕ → Fin n → D) (t : List (Row n)) : Prop :=
  ∀ ⦃i b s a⦄, t[i]? = some (b, s, a) →
    Signed s (Holds r (E i) a) ∧
    ∀ ⦃x j y⦄, b.link x = some (j, y) → j < i ∧ E i x = E j y

def CanAdd (r : D → D → Prop) (E : ℕ → Fin n → D)
    (t : List (Row n)) (p : Row n) : Prop :=
  ∃ d : Fin n → D, Signed p.2.1 (Holds r d p.2.2) ∧
    ∀ ⦃x j y⦄, p.1.link x = some (j, y) → j < t.length ∧ d x = E j y

variable {t u : List (Row n)} {E : ℕ → Fin n → D} {i j : ℕ}
  {s : Bool} {a b : F n} {p q : Row n} {Γ : Set (F n)}

theorem idx_lt {α : Type} {l : List α} {x : α} (h : l[i]? = some x) : i < l.length :=
  (List.getElem?_eq_some_iff.mp h).choose

theorem Entry.lt (h : Entry t i s a) : i < t.length := idx_lt h.choose_spec

theorem Fits.read (h : Fits r E t) (ha : Entry t i s a) :
    Signed s (Holds r (E i) a) := (h ha.choose_spec).1

theorem Fits.agree (h : Fits r E t) {v w} (hl : Joined t v w) :
    E v.1 v.2 = E w.1 w.2 := by
  induction hl with
  | refl => rfl
  | @edge i b s a x v hi hv =>
    obtain ⟨j, y⟩ := v
    exact ((h hi).2 hv).2
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik

theorem Fits.extend (h : Fits r E t) (ht : 0 < t.length) (hp : CanAdd r E t p) :
    ∃ E', E' 0 = E 0 ∧ Fits r E' (t ++ [p]) := by
  obtain ⟨d, hd, hl⟩ := hp
  refine ⟨Function.update E t.length d, Function.update_of_ne ht.ne d E, ?_⟩
  intro i b s a hi
  have il := idx_lt hi
  simp only [List.length_append, List.length_cons, List.length_nil] at il
  by_cases hi' : i < t.length
  · rw [List.getElem?_append_left hi'] at hi
    rw [Function.update_of_ne hi'.ne]
    refine ⟨(h hi).1, ?_⟩
    intro x j y hj
    obtain ⟨hj', eq⟩ := (h hi).2 hj
    rw [Function.update_of_ne (hj'.trans hi').ne]
    exact ⟨hj', eq⟩
  · have eq : i = t.length := by omega
    subst i
    rw [List.getElem?_concat_length] at hi
    cases Option.some.inj hi
    rw [Function.update_self]
    refine ⟨hd, ?_⟩
    intro x j y hj
    obtain ⟨hj', eq⟩ := hl hj
    rw [Function.update_of_ne hj'.ne]
    exact ⟨hj', eq⟩

theorem add_copy (hi : i < t.length) (ha : Signed s (Holds r (E i) a)) :
    CanAdd r E t (.copy i, s, a) := by
  refine ⟨E i, ha, ?_⟩
  intro x j y he
  change some (i, x) = some (j, y) at he
  cases Option.some.inj he
  exact ⟨hi, rfl⟩

theorem Expand.sound (h : Fits r E t) (ex : Expand t p q) :
    CanAdd r E t p ∨ CanAdd r E t q := by
  cases ex with
  | @posImp i a b hi =>
    have f : Holds r (E i) a → Holds r (E i) b := h.read hi
    by_cases ha : Holds r (E i) a
    · exact .inr (add_copy hi.lt (f ha))
    · exact .inl (add_copy hi.lt ha)
  | @negLeft i a b hi =>
    have f : ¬(Holds r (E i) a → Holds r (E i) b) := h.read hi
    exact .inl (add_copy hi.lt (Classical.byContradiction fun hn => f fun ha => (hn ha).elim))
  | @negRight i a b hi =>
    have f : ¬(Holds r (E i) a → Holds r (E i) b) := h.read hi
    exact .inl (add_copy hi.lt (show ¬Holds r (E i) b from fun hb => f fun _ => hb))
  | @posAll i x a j y hi hj =>
    have f : ∀ d, Holds r (Function.update (E i) x d) a := h.read hi
    left
    refine ⟨_, f (E j y), ?_⟩
    intro z k w he
    by_cases hz : z = x
    · subst z
      simp only [Back.link, Function.update_self] at he
      cases Option.some.inj he
      exact ⟨hj, Function.update_self ..⟩
    · simp only [Back.link, Function.update_of_ne hz] at he
      cases Option.some.inj he
      exact ⟨hi.lt, Function.update_of_ne hz _ _⟩
  | @negAll i x a hi =>
    have f : ¬∀ d, Holds r (Function.update (E i) x d) a := h.read hi
    obtain ⟨d, hd⟩ := not_forall.mp f
    left
    refine ⟨_, hd, ?_⟩
    intro z k w he
    by_cases hz : z = x
    · subst z
      simp [Back.link] at he
    · simp only [Back.link, Function.update_of_ne hz] at he
      cases Option.some.inj he
      exact ⟨hi.lt, Function.update_of_ne hz _ _⟩

theorem Closed.sound {l : List (F n)} (hc : Closed t l) (ht : 0 < t.length)
    (h : Fits r E t) (hl : ∀ a ∈ l, Holds r (E 0) a) : False := by
  induction hc generalizing E with
  | falsum hi => exact h.read hi
  | @clash t i j x y u v hi hj hx hy =>
    have pos : r (E i x) (E i y) := h.read hi
    have neg : ¬r (E j u) (E j v) := h.read hj
    apply neg
    rw [← show E i x = E j u from h.agree hx, ← show E i y = E j v from h.agree hy]
    exact pos
  | @premise t a l ht' _ ih =>
    have hp : CanAdd r E t (.copy 0, true, a) := add_copy ht' (hl a (by simp))
    obtain ⟨E', h0, h'⟩ := h.extend ht hp
    refine ih (by simp) h' ?_
    rw [h0]
    exact fun b hb => hl b (List.mem_cons_of_mem _ hb)
  | split ex _ _ ih ik =>
    rcases ex.sound h with hp | hq
    · obtain ⟨E', h0, h'⟩ := h.extend ht hp
      refine ih (by simp) h' ?_
      rw [h0]
      exact fun b hb => hl b (List.mem_append_left _ hb)
    · obtain ⟨E', h0, h'⟩ := h.extend ht hq
      refine ik (by simp) h' ?_
      rw [h0]
      exact fun b hb => hl b (List.mem_append_right _ hb)

theorem tab_sound {l : List (F n)} (hc : Closed [(.start, false, a)] l)
    (r : D → D → Prop) (e : Fin n → D) : Holds r e (l.foldr F.imp a) := by
  suffices (∀ b ∈ l, Holds r e b) → Holds r e a by
    clear hc
    induction l with
    | nil => exact this (by simp)
    | cons b l ih =>
      simp only [List.foldr_cons, Holds]
      intro hb
      apply ih
      exact fun hl => this (by simpa using And.intro hb hl)
  intro hl
  by_contra hn
  refine hc.sound (by simp) (E := fun _ => e) (r := r) ?_ hl
  intro i b s c hi
  have il := idx_lt hi
  simp at il
  subst i
  simp only [List.getElem?_cons_zero] at hi
  cases Option.some.inj hi
  exact ⟨hn, by simp [Back.link]⟩

theorem Derives.sound (h : Derives Γ a) : Entails Γ a := by
  intro D _ r e hΓ
  induction h with
  | hyp ha => exact hΓ _ ha
  | mp _ _ ih ik => exact ih ik
  | @spec x a b y hr =>
    simp only [Holds, hr.holds r e]
    intro ha
    have he : e ∘ Function.update id x y = Function.update e x (e y) := by
      funext z
      by_cases hz : z = x
      · subst z
        simp
      · simp [Function.update_of_ne hz]
    rw [he]
    exact ha _
  | tab hc => exact tab_sound hc r e

/- 完备性。开放性只排除有限的闭表证明，Γ 本身可以无限。 -/
def Refuted (Γ : Set (F n)) (t : List (Row n)) : Prop :=
  ∃ l, Closed t l ∧ ∀ b ∈ l, b ∈ Γ

def Live (Γ : Set (F n)) (t : List (Row n)) : Prop :=
  0 < t.length ∧ ¬Refuted Γ t

theorem init_live (hn : ¬Derives Γ a) : Live Γ [(.start, false, a)] := by
  refine ⟨by simp, ?_⟩
  rintro ⟨l, hc, hl⟩
  apply hn
  have h := Derives.tab (Γ := Γ) hc
  clear hc
  induction l with
  | nil => exact h
  | cons b l ih =>
    exact ih (fun c he => hl c (List.mem_cons_of_mem _ he))
      (.mp h (.hyp (hl b (by simp))))

theorem Live.assumeAtRoot (h : Live Γ t) (ha : a ∈ Γ) :
    Live Γ (t ++ [(.copy 0, true, a)]) := by
  refine ⟨by simp, ?_⟩
  rintro ⟨l, hc, hl⟩
  exact h.2 ⟨a :: l, .premise h.1 hc, by simpa using And.intro ha hl⟩

theorem Live.branch (h : Live Γ t) (he : Expand t p q) :
    Live Γ (t ++ [p]) ∨ Live Γ (t ++ [q]) := by
  by_cases hp : Refuted Γ (t ++ [p])
  · right
    refine ⟨by simp, ?_⟩
    obtain ⟨l, hc, hl⟩ := hp
    rintro ⟨k, hd, hk⟩
    refine h.2 ⟨l ++ k, .split he hc hd, ?_⟩
    intro b hb
    exact (List.mem_append.mp hb).elim (hl b) (hk b)
  · exact .inl ⟨by simp, hp⟩

def Extends (t u : List (Row n)) : Prop := ∃ w, u = t ++ w

theorem Extends.trans {v : List (Row n)} (h : Extends t u) (g : Extends u v) :
    Extends t v := by
  obtain ⟨w, rfl⟩ := h
  obtain ⟨z, rfl⟩ := g
  exact ⟨w ++ z, List.append_assoc ..⟩

theorem Extends.le (h : Extends t u) : t.length ≤ u.length := by
  obtain ⟨w, rfl⟩ := h
  simp

theorem Extends.get (h : Extends t u) (hi : t[i]? = some p) : u[i]? = some p := by
  obtain ⟨w, rfl⟩ := h
  exact (List.getElem?_append_left (idx_lt hi)).trans hi

theorem Extends.entry (h : Extends t u) (hi : Entry t i s a) : Entry u i s a :=
  ⟨_, h.get hi.choose_spec⟩

theorem Extends.joined (h : Extends t u) {v w} (hj : Joined t v w) : Joined u v w := by
  induction hj with
  | refl v => exact .refl v
  | edge hi he => exact .edge (h.get hi) he
  | symm _ ih => exact .symm ih
  | trans _ _ ih ik => exact .trans ih ik

theorem Extends.expand (h : Extends t u) (he : Expand t p q) : Expand u p q := by
  cases he with
  | posImp hi => exact .posImp (h.entry hi)
  | negLeft hi => exact .negLeft (h.entry hi)
  | negRight hi => exact .negRight (h.entry hi)
  | posAll y hi hj => exact .posAll y (h.entry hi) (lt_of_lt_of_le hj h.le)
  | negAll hi => exact .negAll (h.entry hi)

/- 将每个可能的请求排入无穷多个阶段。单步只在前件已出现时行动。 -/
abbrev Request (n : ℕ) := F n ⊕ (Row n × Row n)

def Present (t : List (Row n)) (p : Row n) : Prop := ∃ i : ℕ, t[i]? = some p

def Meets (Γ : Set (F n)) (t u : List (Row n)) : Request n → Prop
  | .inl a => a ∈ Γ → Present u (.copy 0, true, a)
  | .inr (p, q) => Expand t p q → Present u p ∨ Present u q

theorem advance (h : Live Γ t) (z : Request n) :
    ∃ u, Live Γ u ∧ Extends t u ∧ Meets Γ t u z := by
  rcases z with a | ⟨p, q⟩
  · by_cases ha : a ∈ Γ
    · exact ⟨_, h.assumeAtRoot ha, ⟨_, rfl⟩, fun _ => ⟨_, List.getElem?_concat_length⟩⟩
    · exact ⟨t, h, ⟨[], by simp⟩, fun ha' => (ha ha').elim⟩
  · by_cases he : Expand t p q
    · rcases h.branch he with hp | hq
      · exact ⟨_, hp, ⟨_, rfl⟩, fun _ => .inl ⟨_, List.getElem?_concat_length⟩⟩
      · exact ⟨_, hq, ⟨_, rfl⟩, fun _ => .inr ⟨_, List.getElem?_concat_length⟩⟩
    · exact ⟨t, h, ⟨[], by simp⟩, fun he' => (he he').elim⟩

structure Chain (Γ : Set (F n)) (a : F n) where
  stage : ℕ → List (Row n)
  first : stage 0 = [(.start, false, a)]
  live : ∀ k, Live Γ (stage k)
  grows : ∀ {k l}, k ≤ l → Extends (stage k) (stage l)
  fair : ∀ z : Request n, ∀ k : ℕ, ∃ l ≥ k, Meets Γ (stage l) (stage (l+1)) z

theorem chain_exists (h : ¬Derives Γ a) : Nonempty (Chain Γ a) := by
  let : Nonempty (Request n) := ⟨.inl .bot⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat (Request n)
  let task := fun k : ℕ => f (Nat.unpair k).1
  let B := {t : List (Row n) // Live Γ t}
  have step : ∀ (k : ℕ) (t : B), ∃ u : B, Extends t.val u.val ∧ Meets Γ t.val u.val (task k) := by
    intro k t
    obtain ⟨u, hu, htu, hm⟩ := advance t.property (task k)
    exact ⟨⟨u, hu⟩, htu, hm⟩
  choose next hnext using step
  let c : ℕ → B := Nat.rec (motive := fun _ => B) ⟨_, init_live h⟩ next
  have one : ∀ k, Extends (c k).val (c (k+1)).val ∧
      Meets Γ (c k).val (c (k+1)).val (task k) := fun k => hnext k (c k)
  refine ⟨⟨fun k => (c k).val, rfl, fun k => (c k).property, ?_, ?_⟩⟩
  · intro k l hkl
    induction l, hkl using Nat.le_induction with
    | base => exact ⟨[], by simp⟩
    | succ l _ ih => exact ih.trans (one l).1
  · intro z k
    obtain ⟨i, rfl⟩ := hf z
    refine ⟨Nat.pair i k, Nat.right_le_pair .., ?_⟩
    simpa only [task, Nat.unpair_pair] using (one (Nat.pair i k)).2

namespace Chain

variable (c : Chain Γ a) {k l : ℕ} {v w : ℕ × Fin n}

def Occurs (p : Row n) : Prop := ∃ k, Present (c.stage k) p

theorem assumeRow (hb : b ∈ Γ) : c.Occurs (.copy 0, true, b) := by
  obtain ⟨l, _, hm⟩ := c.fair (.inl b) 0
  exact ⟨_, hm hb⟩

theorem fire (he : Expand (c.stage k) p q) : c.Occurs p ∨ c.Occurs q := by
  obtain ⟨l, hkl, hm⟩ := c.fair (.inr (p, q)) k
  rcases hm ((c.grows hkl).expand he) with hp | hq
  · exact .inl ⟨_, hp⟩
  · exact .inr ⟨_, hq⟩

theorem fireOne (he : Expand (c.stage k) p p) : c.Occurs p :=
  (c.fire he).elim id id

/- 等价类只在反模型中使用。每条有限的连接路径都已出现于某一阶段。 -/
def Related (v w : ℕ × Fin n) : Prop := ∃ k, Joined (c.stage k) v w

theorem flip (h : c.Related v w) : c.Related w v := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, .symm hk⟩

theorem compose {z : ℕ × Fin n} (h : c.Related v w) (g : c.Related w z) :
    c.Related v z := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨l, hl⟩ := g
  exact ⟨max k l, .trans ((c.grows (le_max_left ..)).joined hk)
    ((c.grows (le_max_right ..)).joined hl)⟩

def block (v : ℕ × Fin n) : Set (ℕ × Fin n) := {w | c.Related v w}

theorem same_block : c.block v = c.block w ↔ c.Related v w := by
  constructor
  · intro he
    have hw : w ∈ c.block w := ⟨0, .refl _⟩
    rw [← he] at hw
    exact hw
  · intro h
    ext z
    exact ⟨fun hz => c.compose (c.flip h) hz, fun hz => c.compose h hz⟩

/-- 有变量时取所有已出现的等价类。零变量时空集也能提供非空论域。 -/
def Dom := {d : Set (ℕ × Fin n) // ∀ _ : Fin n, ∃ (l j : ℕ) (y : Fin n),
  j < (c.stage l).length ∧ c.block (j, y) = d}

def env (hi : i < (c.stage k).length) (x : Fin n) : c.Dom :=
  ⟨c.block (i, x), fun _ => ⟨k, i, x, hi, rfl⟩⟩

theorem inhabitedDom : Nonempty c.Dom := by
  by_cases h : Nonempty (Fin n)
  · exact ⟨c.env (c.live 0).1 h.some⟩
  · exact ⟨⟨∅, fun x => (h ⟨x⟩).elim⟩⟩

theorem env_eq {hi : i < (c.stage k).length} {hj : j < (c.stage l).length}
    {x y : Fin n} : c.env hi x = c.env hj y ↔ c.Related (i, x) (j, y) := by
  exact Subtype.ext_iff.trans c.same_block

theorem linked {z : Back n} {x y : Fin n} (hr : (c.stage k)[i]? = some (z, s, b))
    (hj : j < (c.stage l).length) (hl : z.link x = some (j, y)) :
    c.env (idx_lt hr) x = c.env hj y :=
  c.env_eq.mpr ⟨k, .edge hr hl⟩

def Fact (s : Bool) (b : F n) (e : Fin n → c.Dom) : Prop :=
  ∃ (k i : ℕ) (h : Entry (c.stage k) i s b), c.env h.lt = e

theorem copied (hi : i < (c.stage k).length) (hp : c.Occurs (.copy i, s, b)) :
    c.Fact s b (c.env hi) := by
  obtain ⟨l, j, hj⟩ := hp
  refine ⟨l, j, ⟨_, hj⟩, ?_⟩
  funext y
  exact c.linked hj hi rfl

theorem used {x y : Fin n} (hi : i < (c.stage k).length) (hj : j < (c.stage l).length)
    (hp : c.Occurs (.use i x j y, true, b)) :
    c.Fact true b (Function.update (c.env hi) x (c.env hj y)) := by
  obtain ⟨m, u, hu⟩ := hp
  refine ⟨m, u, ⟨_, hu⟩, ?_⟩
  funext z
  by_cases hz : z = x
  · subst z
    rw [Function.update_self]
    exact c.linked hu hj (by simp [Back.link])
  · rw [Function.update_of_ne hz]
    exact c.linked hu hi (by simp [Back.link, hz])

theorem freed {x : Fin n} (hi : i < (c.stage k).length)
    (hp : c.Occurs (.free i x, false, b)) :
    ∃ d, c.Fact false b (Function.update (c.env hi) x d) := by
  obtain ⟨l, j, hj⟩ := hp
  refine ⟨c.env (idx_lt hj) x, l, j, ⟨_, hj⟩, ?_⟩
  funext z
  by_cases hz : z = x
  · subst z
    rw [Function.update_self]
  · rw [Function.update_of_ne hz]
    exact c.linked hj hi (by simp [Back.link, hz])

def relation (d e : c.Dom) : Prop :=
  ∃ (k i : ℕ) (x y : Fin n) (h : Entry (c.stage k) i true (.rel x y)),
    c.env h.lt x = d ∧ c.env h.lt y = e

theorem no_clash {x y : Fin n} (h : Entry (c.stage k) i false (.rel x y)) :
    ¬c.relation (c.env h.lt x) (c.env h.lt y) := by
  rintro ⟨l, j, u, v, g, hx, hy⟩
  obtain ⟨m, hm⟩ := c.env_eq.mp hx
  obtain ⟨p, hp⟩ := c.env_eq.mp hy
  let L := max (max k l) (max m p)
  apply (c.live L).2
  have ek := c.grows (show k ≤ L by unfold L; omega)
  have el := c.grows (show l ≤ L by unfold L; omega)
  have em := c.grows (show m ≤ L by unfold L; omega)
  have ep := c.grows (show p ≤ L by unfold L; omega)
  exact ⟨[], .clash (el.entry g) (ek.entry h) (em.joined hm) (ep.joined hp), by simp⟩

/- 真值引理同时处理两种符号。全称正例遍历每个已有变量位置，
   全称反例只需要去掉 x 的连接，其余变量的赋值保持不变。 -/
theorem truth {e : Fin n → c.Dom} (hf : c.Fact s b e) :
    Signed s (Holds c.relation e b) := by
  induction b generalizing s e with
  | rel x y =>
    obtain ⟨k, i, hi, rfl⟩ := hf
    cases s
    · exact c.no_clash hi
    · change c.relation (c.env hi.lt x) (c.env hi.lt y)
      exact ⟨k, i, x, y, hi, rfl, rfl⟩
  | bot =>
    obtain ⟨k, i, hi, rfl⟩ := hf
    cases s
    · exact id
    · exact (c.live k).2 ⟨[], .falsum hi, by simp⟩
  | imp b d hb hd =>
    obtain ⟨k, i, hi, rfl⟩ := hf
    cases s
    · have pos : Holds c.relation (c.env hi.lt) b :=
        hb (c.copied hi.lt (c.fireOne (.negLeft hi)))
      have neg : ¬Holds c.relation (c.env hi.lt) d :=
        hd (c.copied hi.lt (c.fireOne (.negRight hi)))
      exact fun h => neg (h pos)
    · rcases c.fire (.posImp hi) with h | h
      · have neg : ¬Holds c.relation (c.env hi.lt) b := hb (c.copied hi.lt h)
        exact fun pos => (neg pos).elim
      · exact fun _ => hd (c.copied hi.lt h)
  | all x b ih =>
    obtain ⟨k, i, hi, rfl⟩ := hf
    cases s
    · obtain ⟨d, h⟩ := c.freed hi.lt (c.fireOne (.negAll hi))
      have neg : ¬Holds c.relation (Function.update (c.env hi.lt) x d) b := ih h
      exact fun g => neg (g d)
    · change ∀ d, Holds c.relation (Function.update (c.env hi.lt) x d) b
      intro d
      obtain ⟨l, j, y, hj, eq⟩ := d.property x
      have hy : c.env hj y = d := Subtype.ext eq
      rw [← hy]
      have hi' := (c.grows (le_max_left k l)).entry hi
      have hj' := lt_of_lt_of_le hj (c.grows (le_max_right k l)).le
      exact ih (c.used hi.lt hj (c.fireOne (.posAll y hi' hj')))

end Chain

theorem complete (h : Entails Γ a) : Derives Γ a := by
  by_contra hn
  obtain ⟨c⟩ := chain_exists hn
  have hi : Entry (c.stage 0) 0 false a := by
    rw [c.first]
    exact ⟨.start, rfl⟩
  have neg : ¬Holds c.relation (c.env hi.lt) a :=
    c.truth (s := false) ⟨0, 0, hi, rfl⟩
  apply neg
  apply h c.Dom c.inhabitedDom
  intro b hb
  exact c.truth (c.copied hi.lt (c.assumeRow hb))

theorem correct : Derives Γ a ↔ Entails Γ a := ⟨Derives.sound, complete⟩

theorem deduction : Derives (insert a Γ) b ↔ Derives Γ (.imp a b) := by
  rw [correct, correct]
  constructor
  · intro h D hD r e hΓ
    change Holds r e a → Holds r e b
    intro ha
    apply h D hD r e
    intro d hd
    rcases Set.mem_insert_iff.mp hd with rfl | hd'
    · exact ha
    · exact hΓ d hd'
  · intro h D hD r e hi
    have f : Holds r e a → Holds r e b :=
      h D hD r e (fun d hd => hi d (Set.mem_insert_of_mem _ hd))
    exact f (hi a (Set.mem_insert _ _))

end OMA.S_mo_137843_c2

open OMA.S_mo_137843_c2

theorem OMA.solution : type_of% @OMA.S_mo_137843_c2.main := by
  intro n
  refine ⟨fun Γ a => ⟨correct, fun b => deduction⟩, ?_⟩
  intro m h σ
  choose S hS using rename_exists h σ
  refine ⟨S, hS, fun D r e a => (hS a).holds r e, ?_⟩
  intro Γ a ha
  apply OMA.S_mo_137843_c2.complete
  intro D hD r e hi
  apply ((hS a).holds r e).mpr
  apply ha.sound D hD
  intro b hb
  exact ((hS b).holds r e).mp (hi (S b) ⟨b, hb, rfl⟩)
