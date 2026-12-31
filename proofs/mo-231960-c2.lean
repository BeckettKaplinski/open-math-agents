import OMAStatements.S_mo_231960_c2

namespace OMA.S_mo_231960_c2

variable {n : ℕ} {W : Type}
variable {e : MatrixOf n W} {T : W} {s : Fin n} {a b : Label n W} {l : List (Label n W)}

variable [LinearOrder W]

lemma pick_cost (T : W) (l : List (Label n W)) : (pick T l).2 = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [pick, List.length_cons, ih]

variable [AddCommMonoid W]

lemma advance_cost (e : MatrixOf n W) (a : Label n W) (l : List (Label n W)) :
    (advance e a l).2 = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [advance, List.length_cons, ih]

def Selection (T : W) (l : List (Label n W)) : Option (Label n W) → Prop
  | none => ∀ b ∈ l, T ≤ b.d
  | some a => a ∈ l ∧ a.d < T ∧ ∀ b ∈ l, a.d ≤ b.d

omit [AddCommMonoid W] in
lemma pick_spec (T : W) (l : List (Label n W)) : Selection T l (pick T l).1 := by
  induction l with
  | nil => simp [pick, Selection]
  | cons b l ih =>
    simp only [pick]
    cases hp : (pick T l).1 with
    | none =>
      rw [hp] at ih
      change ∀ c ∈ l, T ≤ c.d at ih
      by_cases hb : b.d < T
      · simp only [if_pos hb, Selection]
        refine ⟨List.mem_cons_self, hb, ?_⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact le_rfl
        · exact hb.le.trans (ih c hc)
      · simp only [if_neg hb, Selection]
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact le_of_not_gt hb
        · exact ih c hc
    | some a =>
      rw [hp] at ih
      obtain ⟨ha, ht, hm⟩ := ih
      by_cases hb : b.d < a.d
      · simp only [if_pos hb, Selection]
        refine ⟨List.mem_cons_self, hb.trans ht, ?_⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact le_rfl
        · exact hb.le.trans (hm c hc)
      · simp only [if_neg hb, Selection]
        refine ⟨List.mem_cons_of_mem _ ha, ht, ?_⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact le_of_not_gt hb
        · exact hm c hc

lemma relax_vertex : (relax e a b).v = b.v := by
  unfold relax
  split
  · rfl
  · split <;> rfl

lemma relax_le : (relax e a b).d ≤ b.d := by
  unfold relax
  split
  · exact le_rfl
  · split
    · next h => exact h.le
    · exact le_rfl

lemma relax_edge {w : W} (h : e a.v b.v = some w) : (relax e a b).d ≤ a.d + w := by
  simp only [relax, h]
  split
  · exact le_rfl
  · next h' => exact le_of_not_gt h'

lemma advance_mem {c : Label n W} :
    c ∈ (advance e a l).1 ↔ ∃ b ∈ l, b.v ≠ a.v ∧ relax e a b = c := by
  induction l with
  | nil => simp [advance]
  | cons b l ih =>
    simp only [advance, List.mem_cons]
    by_cases h : b.v = a.v
    · rw [if_pos h, ih]
      constructor
      · rintro ⟨x, hx, hne, he⟩
        exact ⟨x, Or.inr hx, hne, he⟩
      · rintro ⟨x, rfl | hx, hne, he⟩
        · exact (hne h).elim
        · exact ⟨x, hx, hne, he⟩
    · rw [if_neg h, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨x, hx, hne, he⟩)
        · exact ⟨b, Or.inl rfl, h, rfl⟩
        · exact ⟨x, Or.inr hx, hne, he⟩
      · rintro ⟨x, rfl | hx, hne, he⟩
        · exact Or.inl he.symm
        · exact Or.inr ⟨x, hx, hne, he⟩

lemma advance_size (e : MatrixOf n W) (a : Label n W) (l : List (Label n W)) :
    (advance e a l).1.length ≤ l.length ∧
    (a ∈ l → (advance e a l).1.length < l.length) := by
  induction l with
  | nil => simp [advance]
  | cons b l ih =>
    simp only [advance, List.length_cons, List.mem_cons]
    by_cases h : b.v = a.v
    · rw [if_pos h]
      exact ⟨Nat.le_succ_of_le ih.1, fun _ => Nat.lt_succ_of_le ih.1⟩
    · rw [if_neg h, List.length_cons]
      refine ⟨Nat.succ_le_succ ih.1, ?_⟩
      rintro (rfl | ha)
      · exact (h rfl).elim
      · exact Nat.succ_lt_succ (ih.2 ha)

def Active (l : List (Label n W)) (v : Fin n) : Prop := ∃ b ∈ l, b.v = v

lemma active_advance {v : Fin n} :
    Active (advance e a l).1 v ↔ Active l v ∧ v ≠ a.v := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨b, hb, hne, rfl⟩ := advance_mem.mp hc
    rw [relax_vertex]
    exact ⟨⟨b, hb, rfl⟩, hne⟩
  · rintro ⟨⟨b, hb, rfl⟩, hne⟩
    exact ⟨_, advance_mem.mpr ⟨b, hb, hne, rfl⟩, relax_vertex⟩

omit [LinearOrder W] in
lemma initial_active (T : W) (s v : Fin n) : Active (initial T s) v := by
  refine ⟨⟨v, [], if v = s then 0 else T⟩, ?_, rfl⟩
  exact List.mem_ofFn.mpr ⟨v, rfl⟩

/-- 暂定路径上的前驱都已确定。 -/
def ValidPath (e : MatrixOf n W) (s : Fin n) (l : List (Label n W)) (a : Label n W) : Prop :=
  Walk e s a.v a.via a.d ∧ (a.v :: a.via).Nodup ∧ ∀ x ∈ a.via, ¬ Active l x

/-- 对任意从已确定区域进入剩余区域的走法，最后一条边已经松弛过。 -/
structure Frontier (e : MatrixOf n W) (T : W) (s : Fin n) (l : List (Label n W)) : Prop where
  valid : ∀ b ∈ l, b.d < T → ValidPath e s l b
  seed : ∀ b ∈ l, b.v = s → b.d ≤ 0
  crossing : ∀ b ∈ l, ∀ x p d w, ¬ Active l x → Walk e s x p d →
    e x b.v = some w → d + w < T → b.d ≤ d + w

lemma initial_frontier (e : MatrixOf n W) (T : W) (s : Fin n) :
    Frontier e T s (initial T s) := by
  constructor
  · intro b hb ht
    unfold initial at hb
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hb
    by_cases hv : v = s
    · subst v
      simp [ValidPath, Walk.start]
    · simp [hv] at ht
  · intro b hb he
    unfold initial at hb
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hb
    change v = s at he
    simp [he]
  · intro b hb x p d w hx
    exact (hx (initial_active T s x)).elim

lemma advance_valid (I : Frontier e T s l) (ha : a ∈ l) (ht : a.d < T)
    (hb : b ∈ l) (hne : b.v ≠ a.v) (hd : (relax e a b).d < T) :
    ValidPath e s (advance e a l).1 (relax e a b) := by
  have keep : b.d < T → ValidPath e s (advance e a l).1 b := by
    intro h
    obtain ⟨hw, hn, hp⟩ := I.valid b hb h
    exact ⟨hw, hn, fun x hx hact => hp x hx (active_advance.mp hact).1⟩
  cases he : e a.v b.v with
  | none =>
    simp only [relax, he] at hd ⊢
    exact keep hd
  | some w =>
    by_cases hw : a.d + w < b.d
    · simp only [relax, he, if_pos hw]
      obtain ⟨hp, hn, hx⟩ := I.valid a ha ht
      refine ⟨Walk.step hp he, List.nodup_cons.mpr ⟨?_, hn⟩, ?_⟩
      · intro hm
        rcases List.mem_cons.mp hm with h | h
        · exact hne h
        · exact hx b.v h ⟨b, hb, rfl⟩
      · intro x h hact
        obtain ⟨hx', hne'⟩ := active_advance.mp hact
        rcases List.mem_cons.mp h with h | h
        · exact hne' h
        · exact hx x h hx'
    · simp only [relax, he, if_neg hw] at hd ⊢
      exact keep hd

def Shortest (e : MatrixOf n W) (s : Fin n) (a : Label n W) : Prop :=
  ∀ p d, Walk e s a.v p d → a.d ≤ d

variable [IsOrderedAddMonoid W]

/-- 沿任意低于阈值且终点尚未确定的走法，找到一个不比该走法长的候选。 -/
lemma candidate (hpos : ∀ x y w, e x y = some w → 0 ≤ w) (I : Frontier e T s l)
    {t : Fin n} {p : List (Fin n)} {d : W} (hw : Walk e s t p d)
    (ha : Active l t) (ht : d < T) : ∃ b ∈ l, b.d ≤ d := by
  induction hw with
  | start =>
    obtain ⟨b, hb, he⟩ := ha
    exact ⟨b, hb, I.seed b hb he⟩
  | @step x y p d w prev edge ih =>
    have hle : d ≤ d + w := le_add_of_nonneg_right (hpos x y w edge)
    by_cases hx : Active l x
    · obtain ⟨b, hb, hbd⟩ := ih hx (hle.trans_lt ht)
      exact ⟨b, hb, hbd.trans hle⟩
    · obtain ⟨b, hb, he⟩ := ha
      subst y
      exact ⟨b, hb, I.crossing b hb x p d w hx prev edge ht⟩

lemma best_shortest (hpos : ∀ x y w, e x y = some w → 0 ≤ w) (I : Frontier e T s l)
    (ha : a ∈ l) (ht : a.d < T) (hm : ∀ b ∈ l, a.d ≤ b.d) : Shortest e s a := by
  intro p d hw
  by_cases hd : d < T
  · obtain ⟨b, hb, hbd⟩ := candidate hpos I hw ⟨a, ha, rfl⟩ hd
    exact (hm b hb).trans hbd
  · exact ht.le.trans (le_of_not_gt hd)

lemma advance_frontier (I : Frontier e T s l) (ha : a ∈ l) (ht : a.d < T)
    (hs : Shortest e s a) : Frontier e T s (advance e a l).1 := by
  constructor
  · intro c hc
    obtain ⟨b, hb, hne, rfl⟩ := advance_mem.mp hc
    exact advance_valid I ha ht hb hne
  · intro c hc he
    obtain ⟨b, hb, _, rfl⟩ := advance_mem.mp hc
    rw [relax_vertex] at he
    exact relax_le.trans (I.seed b hb he)
  · intro c hc x p d w hx hw he hd
    obtain ⟨b, hb, _, rfl⟩ := advance_mem.mp hc
    rw [relax_vertex] at he
    by_cases h : x = a.v
    · subst x
      exact (relax_edge he).trans (add_le_add_left (hs p d hw) w)
    · have old : ¬ Active l x := fun hact => hx (active_advance.mpr ⟨hact, h⟩)
      exact relax_le.trans (I.crossing b hb x p d w old hw he hd)

structure LoopSpec (e : MatrixOf n W) (T : W) (s : Fin n) (l : List (Label n W))
    (k : ℕ) (r : List (Label n W) × ℕ) : Prop where
  unique : (r.1.map Label.v).Nodup
  domain : ∀ t, t ∈ r.1.map Label.v ↔ Active l t ∧ ∃ p d, Walk e s t p d ∧ d < T
  sound : ∀ a ∈ r.1, Walk e s a.v a.via a.d ∧ (a.v :: a.via).Nodup ∧
    a.d < T ∧ Shortest e s a
  size : r.1.length ≤ k
  work : r.2 ≤ (2 * r.1.length + 1) * (n + 1)

omit [IsOrderedAddMonoid W] in
lemma prepend_spec (I : Frontier e T s l) (hl : l.length ≤ n)
    (ha : a ∈ l) (ht : a.d < T) (hs : Shortest e s a) {k : ℕ}
    {r : List (Label n W) × ℕ} (recSpec : LoopSpec e T s (advance e a l).1 k r) :
    LoopSpec e T s l (k + 1) (a :: r.1, (pick T l).2 + (advance e a l).2 + r.2) := by
  obtain ⟨hw, hn, _⟩ := I.valid a ha ht
  constructor
  · refine List.nodup_cons.mpr ⟨?_, recSpec.unique⟩
    intro hm
    have hact := ((recSpec.domain a.v).mp hm).1
    exact (active_advance.mp hact).2 rfl
  · intro t
    simp only [List.map_cons, List.mem_cons, recSpec.domain, active_advance]
    constructor
    · rintro (rfl | ⟨⟨hact, _⟩, hnear⟩)
      · exact ⟨⟨a, ha, rfl⟩, a.via, a.d, hw, ht⟩
      · exact ⟨hact, hnear⟩
    · rintro ⟨hact, hnear⟩
      by_cases h : t = a.v
      · exact Or.inl h
      · exact Or.inr ⟨⟨hact, h⟩, hnear⟩
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨hw, hn, ht, hs⟩
    · exact recSpec.sound b hb
  · exact Nat.succ_le_succ recSpec.size
  · simp only [List.length_cons, pick_cost, advance_cost]
    have h := Nat.succ_le_succ hl
    calc
      _ ≤ (n + 1) + (n + 1) + (2 * r.1.length + 1) * (n + 1) :=
        Nat.add_le_add (Nat.add_le_add h h) recSpec.work
      _ = _ := by ring

lemma loop_spec (hpos : ∀ x y w, e x y = some w → 0 ≤ w)
    (k : ℕ) (hkn : k ≤ n) (hl : l.length ≤ k) (I : Frontier e T s l) :
    LoopSpec e T s l k (loop e T k l) := by
  induction k generalizing l with
  | zero =>
    have hnil : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l
    simp only [loop]
    constructor <;> simp [Active]
  | succ k ih =>
    have H := pick_spec T l
    have hln : l.length ≤ n := hl.trans hkn
    simp only [loop]
    cases hp : (pick T l).1 with
    | none =>
      rw [hp] at H
      change ∀ b ∈ l, T ≤ b.d at H
      constructor
      · simp
      · intro t
        constructor
        · simp
        · rintro ⟨hact, p, d, hw, hd⟩
          obtain ⟨b, hb, hbd⟩ := candidate hpos I hw hact hd
          exact (not_le.mpr hd ((H b hb).trans hbd)).elim
      · simp
      · simp
      · simpa [pick_cost] using hln
    | some a =>
      rw [hp] at H
      obtain ⟨ha, ht, hm⟩ := H
      have hs := best_shortest hpos I ha ht hm
      have hlt := (advance_size e a l).2 ha
      exact prepend_spec I hln ha ht hs
        (ih (by omega) (by omega) (advance_frontier I ha ht hs))

def CorrectRow (e : MatrixOf n W) (T : W) (s : Fin n) (row : List (Label n W)) : Prop :=
  (row.map Label.v).Nodup ∧
  (∀ t, t ∈ row.map Label.v ↔ ∃ p d, Walk e s t p d ∧ d < T) ∧
  ∀ a ∈ row, Walk e s a.v a.via a.d ∧ (a.v :: a.via).Nodup ∧ a.d < T ∧ Shortest e s a

structure BatchSpec (e : MatrixOf n W) (T : W) (ss : List (Fin n))
    (r : List (Fin n × List (Label n W)) × ℕ) : Prop where
  keys : r.1.map Prod.fst = ss
  rows : ∀ s row, (s, row) ∈ r.1 → CorrectRow e T s row
  size : pairCount r.1 ≤ ss.length * n
  work : r.2 ≤ 2 + 2 * ss.length + 2 * (n + 1) * (ss.length + pairCount r.1)

omit [LinearOrder W] [AddCommMonoid W] [IsOrderedAddMonoid W] in
lemma pairCount_cons (s : Fin n) (row : List (Label n W)) (rows : List (Fin n × List (Label n W))) :
    pairCount ((s, row) :: rows) = row.length + pairCount rows := by
  simp [pairCount]

omit [IsOrderedAddMonoid W] in
lemma batch_cons {ss : List (Fin n)} {r : List (Fin n × List (Label n W)) × ℕ}
    {z : List (Label n W) × ℕ} (hz : LoopSpec e T s (initial T s) n z) (hr : BatchSpec e T ss r) :
    BatchSpec e T (s :: ss) ((s, z.1) :: r.1, (n + 1) + z.2 + 2 + r.2) := by
  constructor
  · simp only [List.map_cons, hr.keys]
  · intro t row h
    rcases List.mem_cons.mp h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      refine ⟨hz.unique, ?_, hz.sound⟩
      intro v
      exact (hz.domain v).trans (and_iff_right (initial_active _ _ _))
    · exact hr.rows t row h
  · simp only [pairCount_cons, List.length_cons, Nat.succ_mul]
    rw [Nat.add_comm (ss.length * n)]
    exact Nat.add_le_add hz.size hr.size
  · simp only [List.length_cons, pairCount_cons]
    calc
      _ ≤ (n + 1) + (2 * z.1.length + 1) * (n + 1) + 2 +
          (2 + 2 * ss.length + 2 * (n + 1) * (ss.length + pairCount r.1)) :=
        Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left hz.work _) _) hr.work
      _ = _ := by ring

lemma batch_spec (hpos : ∀ x y w, e x y = some w → 0 ≤ w) (T : W) (ss : List (Fin n)) :
    BatchSpec e T ss (batch e T ss) := by
  induction ss with
  | nil =>
    simp only [batch]
    constructor <;> simp [pairCount]
  | cons s ss ih =>
    have hl : (initial T s).length ≤ n := by simp [initial]
    exact batch_cons (loop_spec hpos n le_rfl hl (initial_frontier e T s)) ih

end OMA.S_mo_231960_c2

open OMA.S_mo_231960_c2

theorem OMA.solution : type_of% @OMA.S_mo_231960_c2.main := by
  intro n W _ _ _ e T _ hpos
  have h := batch_spec hpos T (List.finRange n)
  refine ⟨h.keys, h.rows, ?_, ?_⟩
  · simpa only [allPairs, List.length_finRange, pow_two] using h.size
  · unfold allPairs
    apply h.work.trans
    rw [List.length_finRange]
    exact le_of_eq (by ring)
