import OMAStatements.S_mo_231671_c2

open OMA.S_mo_231671_c2
namespace Construction

/- 从高处顶点剪开巡回。水平间距为 10，每列高度差为 2，而高处顶点
到各列的距离变化不超过 3。若访问顺序有回折，反转一段路径即可省下
超过 2 的长度。因此只需比较从左至右逐列访问的巡回。
每列的进入点确定离开点。沿同一行进入下一列时费用最低，反之增加
√104 - 10。所有列同时交换进入点，恰有第一段多付这笔费用，且更换
全部 k 条列间边。这样就得到小于 k 次换边无法改进的次短巡回。 -/

section Basic
variable {V : Type}

lemma split_walk (a x b : V) (l r : List V) :
    walk a (l ++ x :: r) b = walk a l x + walk x r b := by
  induction l generalizing a with
  | nil => simp [walk]
  | cons y ys ih => simp only [List.cons_append, walk, ih, Multiset.cons_add]

lemma rev_walk (a b : V) (l : List V) : walk a l.reverse b = walk b l a := by
  induction l generalizing a b with
  | nil => simp [walk, Sym2.eq_swap]
  | cons x xs ih =>
    rw [List.reverse_cons, split_walk, ih, walk, walk, Sym2.eq_swap (a := x)]
    simp [add_comm]

lemma cost_add (p : V → Point) (s t : Tour V) :
    cost p (s+t) = cost p s + cost p t := by simp [cost]

lemma cost_one (p : V → Point) (x y : V) :
    cost p {s(x,y)} = distance (p x) (p y) := by simp [cost]

lemma cost_cons (p : V → Point) (x y : V) (t : Tour V) :
    cost p (s(x,y) ::ₘ t) = distance (p x) (p y) + cost p t := by simp [cost]

variable [DecidableEq V]

lemma cancel (a b c : Tour V) : a + b - (a + c) = b - c := by
  ext e
  simp only [Multiset.count_sub, Multiset.count_add]
  omega

lemma cancelEdge (e : Sym2 V) (b c : Tour V) : (e ::ₘ b) - (e ::ₘ c) = b - c := by
  simp

lemma mem_tours {a : V} {xs : List V} {t : Tour V} :
    t ∈ tours a xs ↔ ∃ l, l.Perm xs ∧ walk a l a = t := by
  simp [tours, List.mem_permutations]

lemma minimum (p : V → Point) (a : V) (xs : List V) :
    ∃ t ∈ tours a xs, ∀ u ∈ tours a xs, cost p t ≤ cost p u :=
  Finset.exists_min_image _ _ ⟨_, mem_tours.mpr ⟨xs, .refl _, rfl⟩⟩

lemma check_ok (p : V → Point) (a : V) (xs : List V) (k : ℕ)
    (le : Tour V → Tour V → Bool)
    (hc : ∀ t ∈ tours a xs, ∀ u ∈ tours a xs, le t u = true ↔ cost p t ≤ cost p u) :
    verify a xs k le = true ↔ ∃! t, localOpt p a xs k t := by
  let F := (tours a xs).filter (fun t =>
    ∀ u ∈ tours a xs, (t-u).card ≤ k → le t u = true)
  have hf (t) : t ∈ F ↔ localOpt p a xs k t := by
    rw [Finset.mem_filter]
    exact ⟨fun ⟨ht,h⟩ => ⟨ht, fun u hu hd => (hc t ht u hu).mp (h u hu hd)⟩,
      fun ⟨ht,h⟩ => ⟨ht, fun u hu hd => (hc t ht u hu).mpr (h u hu hd)⟩⟩
  unfold verify
  rw [decide_eq_true_eq, Finset.card_eq_one]
  change (∃ t, F = {t}) ↔ _
  constructor
  · rintro ⟨t,ht⟩
    simp_rw [← hf, ht, Finset.mem_singleton]
    exact ⟨t, rfl, fun _ h => h⟩
  · rintro ⟨t,ht,h⟩
    refine ⟨t, Finset.ext fun u => ?_⟩
    rw [hf, Finset.mem_singleton]
    exact ⟨h u, fun e => e.symm ▸ ht⟩

lemma final_part (p : V → Point) (a : V) (xs : List V) (k : ℕ)
    (h : ∃! t, localOpt p a xs k t) :
    ∀ t, localOpt p a xs k t → ∀ u ∈ tours a xs, cost p t ≤ cost p u := by
  obtain ⟨m,hm,hmin⟩ := minimum p a xs
  intro t ht
  rw [h.unique ht (show localOpt p a xs k m from ⟨hm,fun u hu _ => hmin u hu⟩)]
  exact hmin
end Basic

abbrev X := List City
abbrev T := Tour City
noncomputable abbrev d (k : ℕ) (x y : City) := distance (position k x) (position k y)
noncomputable abbrev C (k : ℕ) := cost (position k)
def InRow (k : ℕ) (v : City) : Prop :=
  v ≠ apex ∧ v.1 ≤ k ∧ (v.1 = k → v.2 = false)

variable {k i n : ℕ} {x y z : City}

lemma rows_mem {b : Bool} (hv : x ∈ rows i n b) : i < x.1 ∧ x.1 ≤ i+n := by
  induction n generalizing i b with
  | zero => simp [rows] at hv
  | succ n ih =>
    simp only [rows, List.mem_cons] at hv
    rcases hv with rfl | rfl | h
    · simp
    · simp
    · have := ih h
      omega

lemma rows_length (i n : ℕ) (b : Bool) : (rows i n b).length = 2*n := by
  induction n generalizing i b with
  | zero => simp [rows]
  | succ n ih => simp [rows, ih]; omega

lemma rows_nodup (i n : ℕ) (b : Bool) : (rows i n b).Nodup := by
  induction n generalizing i b with
  | zero => simp [rows]
  | succ n ih =>
    have hm (c : Bool) : (i+1,c) ∉ rows (i+1) n (!b) := fun h =>
      (lt_irrefl _ (rows_mem h).1)
    simp [rows, ih, hm]

lemma rows_perm (i n : ℕ) (b c : Bool) : (rows i n b).Perm (rows i n c) := by
  induction n generalizing i b c with
  | zero => simp [rows]
  | succ n ih =>
    by_cases e : b = c
    · subst c; exact .refl _
    have hb : c = !b := by cases b <;> cases c <;> simp_all
    subst c
    rw [rows, rows]
    rw [Bool.not_not]
    exact (List.Perm.swap _ _ _).trans ((ih (i+1) (!b) b).cons _ |>.cons _)

lemma in_cities (hk : 2 ≤ k) (hx : x ∈ cities k) : InRow k x := by
  simp [cities] at hx
  rcases hx with rfl | h | rfl
  · simp [InRow, leftEnd, apex, show 0 ≠ k by omega]
  · have hh := rows_mem h
    have hx0 : x ≠ apex := by rintro rfl; simp [apex] at hh
    exact ⟨hx0, by omega, by omega⟩
  · simp [InRow, rightEnd, apex, show k ≠ 0 by omega]

lemma nodup (hk : 2 ≤ k) : (apex :: cities k).Nodup := by
  have ha : apex ∉ cities k := fun h => (in_cities hk h).1 rfl
  rw [List.nodup_cons]
  refine ⟨ha, ?_⟩
  have hl : leftEnd ∉ rows 0 (k-1) true := fun h => lt_irrefl 0 (rows_mem h).1
  rw [cities, List.nodup_cons, List.mem_append, List.nodup_append]
  refine ⟨not_or.mpr ⟨hl,by simp [leftEnd, rightEnd]⟩, rows_nodup _ _ _, by simp, ?_⟩
  intro a ha b hb
  simp only [List.mem_singleton] at hb
  subst b
  rintro rfl
  have h := (rows_mem ha).2
  simp only [rightEnd] at h
  omega

lemma xpos (k : ℕ) (x : City) : (position k x).1 = 10 * (x.1 : ℝ) := by
  simp [position,grid]

lemma ypos (hx : x ≠ apex) (k : ℕ) : (position k x).2 =
    if x.1 = k then 0 else if x.2 then 1 else -1 := by
  simp only [position, grid, if_neg hx]
  split_ifs <;> norm_num

lemma apex_pos (k : ℕ) : position k apex = (0,(height k : ℝ)) := by
  simp [position, grid, apex]

lemma magnitude (k : ℕ) : 10 ≤ (height k : ℝ) := by
  simp [height]

lemma bounded (hx : InRow k x) : -1 ≤ (position k x).2 ∧ (position k x).2 ≤ 1 := by
  rw [ypos hx.1]
  split_ifs <;> norm_num

lemma width (hx : InRow k x) (hy : InRow k y) (h : x.1 ≤ y.1) :
    10 * ((y.1:ℝ) - x.1) ≤ d k x y ∧ d k x y ≤ 10 * ((y.1:ℝ) - x.1) + 2 := by
  have ht : (x.1:ℝ) ≤ y.1 := by exact_mod_cast h
  obtain ⟨xa,xb⟩ := bounded hx
  obtain ⟨ya,yb⟩ := bounded hy
  unfold d distance
  rw [xpos,xpos]
  constructor
  · apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg ((position k x).2 - (position k y).2)]
  · rw [Real.sqrt_le_iff]
    constructor
    · linarith
    · nlinarith [mul_nonneg (show 0 ≤ 2 + (position k x).2 - (position k y).2 by linarith)
        (show 0 ≤ 2 - (position k x).2 + (position k y).2 by linarith)]

lemma high (hx : InRow k x) :
    (height k : ℝ) - 1 ≤ d k apex x ∧ d k apex x ≤ (height k : ℝ) + 2 := by
  have ht : (x.1:ℝ) ≤ k := by exact_mod_cast hx.2.1
  have hq : 100 * (x.1 : ℝ)^2 ≤ (height k : ℝ) := by
    simp only [height, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    nlinarith [sq_le_sq' (show -(k:ℝ) ≤ x.1 by linarith [Nat.cast_nonneg (α := ℝ) x.1]) ht]
  have hH := magnitude k
  obtain ⟨ha,hb⟩ := bounded hx
  unfold d distance
  rw [apex_pos, xpos]
  dsimp only
  constructor
  · apply Real.le_sqrt_of_sq_le
    nlinarith [sq_le_sq' (show -((height k:ℝ) - (position k x).2) ≤ (height k:ℝ)-1 by linarith)
      (show (height k:ℝ)-1 ≤ (height k:ℝ) - (position k x).2 by linarith)]
  · rw [Real.sqrt_le_iff]
    constructor
    · linarith
    · nlinarith [sq_le_sq' (show -((height k:ℝ) + 1) ≤ (height k:ℝ) - (position k x).2 by linarith)
        (show (height k:ℝ) - (position k x).2 ≤ (height k:ℝ) + 1 by linarith)]


lemma injective_on (hk : 2 ≤ k) :
    Set.InjOn (position k) {v | v ∈ apex :: cities k} := by
  have ha (v : City) (hv : v ∈ cities k) : position k apex ≠ position k v := by
    intro h
    have := congrArg Prod.snd h
    rw [apex_pos] at this
    dsimp at this
    linarith [(bounded (in_cities hk hv)).2, magnitude k]
  intro u hu v hv huv
  change u ∈ apex :: cities k at hu
  change v ∈ apex :: cities k at hv
  rcases List.mem_cons.mp hu with rfl | hu <;> rcases List.mem_cons.mp hv with rfl | hv
  · rfl
  · exact (ha v hv huv).elim
  · exact (ha u hu huv.symm).elim
  have h₁ := congrArg Prod.fst huv
  have h₂ := congrArg Prod.snd huv
  rw [xpos,xpos] at h₁
  have eq : u.1 = v.1 := by exact_mod_cast (show (u.1:ℝ) = v.1 by linarith)
  have U := in_cities hk hu
  have V := in_cities hk hv
  apply Prod.ext eq
  by_cases e : v.1 = k
  · rw [U.2.2 (eq.trans e), V.2.2 e]
  rw [ypos U.1, ypos V.1, eq, if_neg e, if_neg e] at h₂
  cases h : u.2 <;> cases g : v.2 <;> simp_all only [Bool.false_eq_true, ↓reduceIte] <;> norm_num at *

lemma interior (hk : 2 ≤ k) : hasInteriorCity (position k) (apex :: cities k) := by
  have hm : (1,true) ∈ rows 0 (k-1) true := by
    rw [show k-1 = (k-2)+1 by omega, rows]
    simp
  refine ⟨(1,true), by simp [cities, hm], leftEnd, by simp [cities],
    rightEnd k, by simp [cities], apex, by simp, ?_⟩
  have pl : position k leftEnd = (0,1) := by
    simp [leftEnd, position, grid, apex, show 0 ≠ k by omega]
  have pr : position k (rightEnd k) = (10*(k:ℝ),0) := by
    simp [rightEnd, position, grid, apex, show k ≠ 0 by omega]
  have pw : position k (1,true) = (10,1) := by
    simp [position, grid, apex, show 1 ≠ k by omega]
  rw [pl,pr,pw,apex_pos]
  dsimp only
  have k2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have k0 : (0:ℝ) < k := by linarith
  have H := magnitude k
  have hp : (0:ℝ) < (height k:ℝ)-1 := by linarith
  constructor
  · nlinarith [mul_pos k0 hp]
  · let q : ℝ := 1 / (k:ℝ)
    let r : ℝ := q / ((height k:ℝ) - 1)
    have hq : 0 < q := by unfold q; positivity
    have hq' : q ≤ 1/2 := by unfold q; rw [div_le_iff₀ k0]; linarith
    have hr : 0 < r := div_pos hq hp
    have hr' : r < q := by
      unfold r
      rw [div_lt_iff₀ hp]
      nlinarith
    refine ⟨1-q-r, q, r, by linarith, hq, hr, by ring, ?_⟩
    have eq₁ : q * (k:ℝ) = 1 := div_mul_cancel₀ _ k0.ne'
    have eq₂ : r * ((height k:ℝ)-1) = q := div_mul_cancel₀ _ hp.ne'
    apply Prod.ext <;> simp <;> nlinarith

/- 允许长度至多再缩短 2 的宽松局部条件。这使次短巡回也能使用同一排序论证。 -/
def Mild (k : ℕ) (a : City) (l : X) : Prop :=
  ∀ r : X, r.Perm l → (walk a l apex - walk a r apex).card ≤ 2 →
    C k (walk a l apex) ≤ C k (walk a r apex) + 2

variable {a u v : City} {l : X}

lemma mild_tail (h : Mild k a (x::l)) : Mild k x l := by
  intro r hr hd
  have h' := h (x::r) (hr.cons x) (by simp only [walk, cancelEdge]; exact hd)
  simp only [walk, C, cost_cons] at h'
  unfold C
  linarith

lemma mild_rev (h : Mild k apex l) : Mild k apex l.reverse := by
  intro r hr hd
  rw [rev_walk] at hd ⊢
  exact h r (hr.trans (List.reverse_perm l)) hd

/- 把 x 到 u 的子路径反向，内部无向边原样保留。 -/
lemma flip (p q : X) (h : Mild k a (x :: (p ++ u :: v :: q))) :
    d k a x + d k u v ≤ d k a u + d k x v + 2 := by
  let r := u :: (p.reverse ++ x :: v :: q)
  have hr : r.Perm (x :: (p ++ u :: v :: q)) := by
    have e := List.reverse_perm (x :: (p ++ [u]))
    have e' := e.append_right (v :: q)
    simpa [r] using e'
  let B := walk x p u + walk v q apex
  have h₁ : walk a (x :: (p ++ u :: v :: q)) apex =
      B + ({s(a,x)} + {s(u,v)} : T) := by
    rw [walk, split_walk, walk]
    simp only [B, ← Multiset.singleton_add]
    ac_rfl
  have h₂ : walk a r apex = B + ({s(a,u)} + {s(x,v)} : T) := by
    unfold r
    rw [walk, split_walk, rev_walk, walk]
    simp only [B, ← Multiset.singleton_add]
    ac_rfl
  have he := h r hr (by
    rw [h₁, h₂, cancel]
    exact (Multiset.card_le_card (Multiset.sub_le_self _ _)).trans (by simp))
  rw [h₁,h₂] at he
  simp only [C, cost_add, cost_one] at he
  unfold d
  linarith

lemma crossing (P : City → Prop) (z : City) (l : X) (hz : ¬ P z)
    (hl : ∃ y ∈ l, P y) :
    ∃ p u v q, l ++ [z] = p ++ u :: v :: q ∧ P u ∧ ¬ P v := by
  induction l with
  | nil => simp at hl
  | cons y l ih =>
    by_cases h : ∃ w ∈ l, P w
    · obtain ⟨p,u,v,q,e,h₁,h₂⟩ := ih h
      exact ⟨y::p,u,v,q,by simp [e],h₁,h₂⟩
    have hy : P y := by
      obtain ⟨w,hw,hw'⟩ := hl
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hw'
      · exact (h ⟨w,hw,hw'⟩).elim
    cases l with
    | nil => exact ⟨[],y,z,[],rfl,hy,hz⟩
    | cons v q =>
      exact ⟨[],y,v,q ++ [z],rfl,hy, fun hv => h ⟨v,by simp,hv⟩⟩

def Lower (k : ℕ) (a : City) (xs : X) : Prop :=
  a = apex ∨ (InRow k a ∧ ∀ v ∈ xs, a.1 ≤ v.1)

lemma first_min (h : Mild k a (x :: (l ++ [z])))
    (hl : Lower k a (x :: (l ++ [z])))
    (hr : ∀ w ∈ x :: (l ++ [z]), InRow k w)
    (hz : x.1 ≤ z.1) : ∀ w ∈ l ++ [z], x.1 ≤ w.1 := by
  intro y hy
  by_contra! hlt
  have hy' : y ∈ l := by
    rcases List.mem_append.mp hy with h' | h'
    · exact h'
    · obtain rfl := List.mem_singleton.mp h'
      omega
  obtain ⟨p,u,v,q,e,hu,hv⟩ :=
    crossing (fun w => w.1 < x.1) z l (not_lt.mpr hz) ⟨y,hy',hlt⟩
  replace hv := le_of_not_gt hv
  rw [e] at h hr hl
  have he := flip p q h
  have hx := hr x (by simp)
  have um : u ∈ x :: (p ++ u :: v :: q) := by simp
  have hr₁ := hr u um
  have hr₂ := hr v (by simp)
  have dxv := (width hx hr₂ hv).2
  have duv := (width hr₁ hr₂ (by omega)).1
  have dxu : (u.1:ℝ) + 1 ≤ x.1 := by exact_mod_cast hu
  rcases hl with rfl | ⟨ha,hlo⟩
  · linarith [(high hx).1, (high hr₁).2]
  · linarith [(width ha hx (hlo x (by simp))).1, (width ha hr₁ (hlo u um)).2]


lemma d_comm (k : ℕ) (x y : City) : d k x y = d k y x := by
  unfold d distance
  congr 1
  ring

lemma first_max (h : Mild k apex (x :: (l ++ [z])))
    (hr : ∀ w ∈ x :: (l ++ [z]), InRow k w)
    (hz : z.1 ≤ x.1) : ∀ w ∈ l, w.1 ≤ x.1 := by
  intro y hy
  by_contra! hlt
  obtain ⟨p,u,v,q,e,hu,hv⟩ :=
    crossing (fun w => x.1 < w.1) z l (not_lt.mpr hz) ⟨y,hy,hlt⟩
  replace hv := le_of_not_gt hv
  rw [e] at h hr
  have he := flip p q h
  rw [d_comm k u v, d_comm k x v] at he
  have hx := hr x (by simp)
  have hr₁ := hr u (by simp)
  have hr₂ := hr v (by simp)
  have dxv := (width hr₂ hx hv).2
  have duv := (width hr₂ hr₁ (by omega)).1
  have dxu : (x.1:ℝ) + 1 ≤ u.1 := by exact_mod_cast hu
  linarith [(high hx).1, (high hr₁).2]

abbrev Ordered (l : X) := l.Pairwise (fun x y => x.1 ≤ y.1)

lemma ordered (h : Mild k a (l ++ [z]))
    (hl : Lower k a (l ++ [z]))
    (hr : ∀ w ∈ l ++ [z], InRow k w)
    (hz : ∀ w ∈ l, w.1 ≤ z.1) : Ordered l := by
  induction l generalizing a with
  | nil => simp [Ordered]
  | cons x l ih =>
    rw [List.cons_append] at h hl hr
    have hm := first_min h hl hr (hz x (by simp))
    rw [Ordered, List.pairwise_cons]
    refine ⟨fun y hy => hm y (List.mem_append_left _ hy), ?_⟩
    exact ih (mild_tail h) (.inr ⟨hr x (by simp),hm⟩)
      (fun y hy => hr y (List.mem_cons_of_mem _ hy))
      (fun y hy => hz y (List.mem_cons_of_mem _ hy))

lemma orient (hl : l.Perm (cities k)) :
    ∃ x z m, (x :: (m ++ [z])).Perm (cities k) ∧
      walk apex (x :: (m ++ [z])) apex = walk apex l apex ∧ x.1 ≤ z.1 := by
  have hn : 2 ≤ l.length := by
    rw [hl.length_eq, cities]
    simp
  cases l with
  | nil => simp at hn
  | cons x xs =>
    cases e : xs.reverse with
    | nil => simp at e; simp [e] at hn
    | cons z m =>
      have e' : xs = m.reverse ++ [z] := by simpa using congrArg List.reverse e
      subst xs
      rcases le_total x.1 z.1 with h | h
      · exact ⟨x,z,m.reverse,hl,rfl,h⟩
      · refine ⟨z,x,m,?_,?_,h⟩
        · simpa using (List.reverse_perm _).trans hl
        · simpa using rev_walk apex apex (x :: (m.reverse ++ [z]))

def frame (k : ℕ) (l : X) : T := walk apex (leftEnd :: (l ++ [rightEnd k])) apex

/- 先选取首列不在末列右侧的方向，确定左右端点，再对内部逐项应用 first_min。 -/
lemma straighten (hk : 2 ≤ k) (hl : l.Perm (cities k)) (h : Mild k apex l) :
    ∃ m, m.Perm (rows 0 (k-1) true) ∧ Ordered m ∧ walk apex l apex = frame k m := by
  obtain ⟨x,z,m,hperm,he,hxz⟩ := orient hl
  have hm : Mild k apex (x :: (m ++ [z])) := by
    intro r hr hd
    rw [he] at hd ⊢
    exact h r (hr.trans (hperm.trans hl.symm)) hd
  have hall : ∀ w ∈ x :: (m ++ [z]), InRow k w :=
    fun _ hw => in_cities hk (hperm.mem_iff.mp hw)
  have hmin := first_min hm (.inl rfl) hall hxz
  have hrev : Mild k apex (z :: (m.reverse ++ [x])) := by simpa using mild_rev hm
  have hrev' : ∀ w ∈ z :: (m.reverse ++ [x]), InRow k w := by
    intro w hw
    apply hall w
    simp at hw ⊢
    tauto
  have hmax := first_max hrev hrev' hxz
  have hmax' (w : City) (hw : w ∈ m) : w.1 ≤ z.1 :=
    hmax w (List.mem_reverse.mpr hw)
  have hx : x = leftEnd := by
    have hmem : leftEnd ∈ x :: (m ++ [z]) := hperm.mem_iff.mpr (by simp [cities])
    have h0 : x.1 = 0 := by
      rcases List.mem_cons.mp hmem with rfl | e'
      · rfl
      · exact Nat.eq_zero_of_le_zero (hmin _ e')
    have hn := (hall x (by simp)).1
    apply Prod.ext h0
    change x.2 = true
    cases h2 : x.2
    · exact (hn (Prod.ext h0 h2)).elim
    · rfl
  have hz : z = rightEnd k := by
    have hmem : rightEnd k ∈ x :: (m ++ [z]) := hperm.mem_iff.mpr (by simp [cities])
    have hR := hall z (by simp)
    have hkz : k ≤ z.1 := by
      rcases List.mem_cons.mp hmem with rfl | h'
      · exact hxz
      rcases List.mem_append.mp h' with h' | h'
      · exact hmax' _ h'
      obtain rfl := List.mem_singleton.mp h'
      exact le_rfl
    have eq := le_antisymm hR.2.1 hkz
    exact Prod.ext eq (hR.2.2 eq)
  subst x z
  have ho := ordered (mild_tail hm)
    (Or.inr ⟨hall _ (by simp),hmin⟩)
    (fun w hw => hall w (List.mem_cons_of_mem _ hw)) hmax'
  refine ⟨m,?_,ho,he.symm⟩
  unfold cities at hperm
  have hh := hperm.cons_inv
  exact (List.perm_append_comm.trans (hh.trans List.perm_append_comm)).cons_inv


lemma head_low (ho : Ordered (x :: l)) (h : y ∈ x :: l) : x.1 ≤ y.1 := by
  rcases List.mem_cons.mp h with rfl | h
  · exact le_rfl
  · exact (List.pairwise_cons.mp ho).1 _ h

lemma peel {b : Bool} (hp : l.Perm (rows i (n+1) b)) (ho : Ordered l) :
    ∃ c r, l = (i+1,c) :: (i+1,!c) :: r ∧
      r.Perm (rows (i+1) n (!c)) ∧ Ordered r := by
  cases l with
  | nil => simp [rows] at hp
  | cons x l =>
    have h₁ := rows_mem (hp.mem_iff.mp (List.mem_cons_self ..))
    have h₂ := head_low (y := (i+1,b)) ho (hp.mem_iff.mpr (by simp [rows]))
    have he : x.1 = i+1 := by dsimp only at h₂; omega
    obtain ⟨j,c⟩ := x
    change j = i+1 at he
    subst j
    have h' := hp.trans (rows_perm i (n+1) b c)
    rw [rows] at h'
    have h'' := h'.cons_inv
    have hO := (List.pairwise_cons.mp ho).2
    cases l with
    | nil => simp at h''
    | cons y l =>
      have hy := head_low (y := (i+1,!c)) hO (h''.mem_iff.mpr (by simp))
      have eq : y = (i+1,!c) := by
        rcases List.mem_cons.mp (h''.mem_iff.mp (List.mem_cons_self ..)) with h | h
        · exact h
        · exact (not_lt.mpr hy (rows_mem h).1).elim
      subst y
      exact ⟨c,l,rfl,h''.cons_inv,(List.pairwise_cons.mp hO).2⟩


/- 竖边在所有按列排列的巡回中相同。其余边每个列间隙恰有一条。 -/
def vertical (i : ℕ) : ℕ → T
  | 0 => 0
  | n+1 => s((i+1,true),(i+1,false)) ::ₘ vertical (i+1) n

def links (i : ℕ) : ℕ → Bool → Bool → T
  | 0, a, _ => {s((i,a),(i+1,false))}
  | n+1, a, b => s((i,a),(i+1,b)) ::ₘ links (i+1) n (!b) (!b)

def sectionWalk (k i : ℕ) (a : Bool) (l : X) := walk (i,a) l (rightEnd k)

lemma vertical_eq (i : ℕ) (b : Bool) :
    s((i,b),(i,!b)) = s((i,true),(i,false)) := by
  cases b
  · exact Sym2.eq_swap
  · rfl

lemma decompose (i n : ℕ) (a b : Bool) (hk : i+n+1 = k) :
    sectionWalk k i a (rows i n b) = vertical i n + links i n a b := by
  induction n generalizing i a b with
  | zero =>
    subst k
    simp [sectionWalk, rightEnd, rows, walk, vertical, links]
  | succ n ih =>
    unfold sectionWalk at *
    rw [rows, walk, walk, ih _ _ _ (by omega), vertical, links, vertical_eq]
    simp only [← Multiset.singleton_add]
    ac_rfl

lemma common {b : Bool} (hk : i+n+1 = k) (a : Bool) (hp : l.Perm (rows i n b))
    (ho : Ordered l) :
    ∃ r : T, sectionWalk k i a l = vertical i n + r ∧ r.card = n+1 := by
  induction n generalizing i a b l with
  | zero =>
    simp [rows] at hp
    subst l
    exact ⟨{s((i,a),rightEnd k)}, by simp [sectionWalk, walk, vertical], by simp⟩
  | succ n ih =>
    obtain ⟨c,r,rfl,hr,hor⟩ := peel hp ho
    obtain ⟨t,ht,hc⟩ := ih (i := i+1) (by omega) (!c) hr hor
    refine ⟨s((i,a),(i+1,c)) ::ₘ t, ?_, by simp [hc]⟩
    unfold sectionWalk at ht ⊢
    rw [walk,walk,ht,vertical,vertical_eq]
    simp only [← Multiset.singleton_add]
    ac_rfl

lemma links_card (i n : ℕ) (a b : Bool) : (links i n a b).card = n+1 := by
  induction n generalizing i a b with
  | zero => simp [links]
  | succ n ih => simp [links, ih]

lemma no_earlier (i n : ℕ) (a b : Bool) (hx : x.1 < i) :
    s(x,y) ∉ links i n a b := by
  induction n generalizing i a b with
  | zero =>
    rw [links, Multiset.mem_singleton, Sym2.eq_iff]
    rintro (⟨rfl,_⟩ | ⟨rfl,_⟩) <;> simp at hx
  | succ n ih =>
    rw [links, Multiset.mem_cons, Sym2.eq_iff]
    rintro ((⟨rfl,_⟩ | ⟨rfl,_⟩) | h)
    · simp at hx
    · simp at hx
    · exact ih _ _ _ (by omega) h

lemma separated (i n : ℕ) (a b c f : Bool)
    (h : b ≠ f) (h' : n = 0 → a ≠ c) :
    Disjoint (links i n a b) (links i n c f) := by
  induction n generalizing i a b c f with
  | zero =>
    rw [Multiset.disjoint_left]
    intro e he he'
    rw [links, Multiset.mem_singleton] at he he'
    have eq := he.symm.trans he'
    simp [h' rfl] at eq
  | succ n ih =>
    rw [links, links, Multiset.disjoint_left]
    intro e he he'
    rcases Multiset.mem_cons.mp he with rfl | he <;>
      rcases Multiset.mem_cons.mp he' with e' | he'
    · simp [h] at e'
    · exact no_earlier _ _ _ _ (Nat.lt_succ_self i) he'
    · subst e
      exact no_earlier _ _ _ _ (Nat.lt_succ_self i) he
    · have hn : (!b) ≠ (!f) := by simpa
      exact Multiset.disjoint_left.mp (ih (i+1) (!b) (!b) (!f) (!f) hn (fun _ => hn)) he he'

def outside (k : ℕ) : T := {s(apex,leftEnd)} + {s(rightEnd k,apex)}

lemma frame_eq (k : ℕ) (l : X) : frame k l = outside k + sectionWalk k 0 true l := by
  unfold frame outside sectionWalk
  rw [walk, split_walk, walk]
  change s(apex,leftEnd) ::ₘ (walk leftEnd l (rightEnd k) + {s(rightEnd k,apex)}) =
    _ + walk leftEnd l (rightEnd k)
  simp only [← Multiset.singleton_add]
  ac_rfl

def zig (k : ℕ) (b : Bool) := frame k (rows 0 (k-1) b)

lemma zig_mem (k : ℕ) (b : Bool) : zig k b ∈ tours apex (cities k) := by
  apply mem_tours.mpr
  exact ⟨_, ((rows_perm 0 (k-1) b true).append_right [rightEnd k]).cons leftEnd, rfl⟩

lemma zig_eq (hk : 2 ≤ k) (b : Bool) :
    zig k b = outside k + (vertical 0 (k-1) + links 0 (k-1) true b) := by
  rw [zig, frame_eq, decompose _ _ _ _ (by omega)]

lemma exact_change (hk : 2 ≤ k) :
    (zig k false - zig k true).card = k := by
  rw [zig_eq hk, zig_eq hk, cancel, cancel]
  have h := separated 0 (k-1) true false true true (by decide) (by omega)
  have e : links 0 (k-1) true false - links 0 (k-1) true true = links 0 (k-1) true false := by
    ext x
    rw [Multiset.count_sub]
    by_cases hx : x ∈ links 0 (k-1) true false
    · rw [Multiset.count_eq_zero_of_notMem (Multiset.disjoint_left.mp h hx), Nat.sub_zero]
    · rw [Multiset.count_eq_zero_of_notMem hx, Nat.zero_sub]
  rw [e, links_card]
  omega

lemma close (hk : 2 ≤ k) (hp : l.Perm (rows 0 (k-1) true)) (ho : Ordered l) :
    (frame k l - zig k true).card ≤ k := by
  obtain ⟨t,ht,hc⟩ := common (k := k) (by omega) true hp ho
  rw [frame_eq, ht, zig_eq hk, cancel, cancel]
  exact (Multiset.card_le_card (Multiset.sub_le_self _ _)).trans (by omega)


/- 每次从错误的一行进入下一列，长度增加同一个正数。 -/
noncomputable def gap : ℝ := Real.sqrt 104 - 10
noncomputable def base (n : ℕ) : ℝ := 12 * (n:ℝ) + Real.sqrt 101

lemma gap_bounds : 0 < gap ∧ gap ≤ 2 := by
  unfold gap
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 104)
  have hn := Real.sqrt_nonneg 104
  constructor <;> nlinarith

lemma cost_step (k i : ℕ) (a b : Bool) (r : X) :
    C k (sectionWalk k i a ((i+1,b) :: (i+1,!b) :: r)) =
    d k (i,a) (i+1,b) + (d k (i+1,b) (i+1,!b) + C k (sectionWalk k (i+1) (!b) r)) := by
  simp only [C, sectionWalk, walk, cost_cons, d]


lemma row_y {a : Bool} (hi : i < k) (ha : (i,a) ≠ apex) :
    (position k (i,a)).2 = if a then 1 else -1 := by
  rw [ypos ha]
  simp [hi.ne]

lemma enter {a : Bool} (hi : i+1 < k) (ha : (i,a) ≠ apex) (b : Bool) :
    d k (i,a) (i+1,b) = 10 + (if a = b then 0 else gap) := by
  unfold d distance
  rw [xpos, xpos, row_y (by omega) ha, row_y hi (by simp [apex])]
  have he : (10 * (i:ℝ) - 10 * ((↑(i+1 : ℕ)):ℝ))^2 = 100 := by
    push_cast
    ring
  dsimp only
  rw [he]
  have h : Real.sqrt 100 = 10 := by
    rw [show (100:ℝ) = 10^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 10)]
  cases a <;> cases b <;> norm_num [gap, h]

lemma between (hi : i+1 < k) (b : Bool) : d k (i+1,b) (i+1,!b) = 2 := by
  unfold d distance
  rw [xpos, xpos, row_y hi (by simp [apex]), row_y hi (by simp [apex])]
  have h : Real.sqrt 4 = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  cases b <;> norm_num [h]

lemma last_step {a : Bool} (hi : i+1 = k) (ha : (i,a) ≠ apex) :
    C k (sectionWalk k i a []) = base 0 := by
  subst k
  unfold C sectionWalk
  rw [walk, cost_one]
  unfold distance base
  have he : (position (i+1) (rightEnd (i+1))).2 = 0 := by
    rw [ypos (by simp [rightEnd,apex])]
    simp [rightEnd]
  rw [xpos, xpos, row_y (by omega) ha, he]
  simp only [rightEnd, Nat.cast_zero, mul_zero, zero_add, sub_zero, Nat.cast_add, Nat.cast_one]
  cases a <;> norm_num <;> congr 1 <;> ring

lemma zig_cost_aux (n i : ℕ) (a b : Bool) (hk : i+n+1 = k) (ha : (i,a) ≠ apex) :
    C k (sectionWalk k i a (rows i n b)) =
    base n + if n = 0 ∨ a = b then 0 else gap := by
  induction n generalizing i a b with
  | zero => simpa [rows] using last_step (by omega : i+1 = k) ha
  | succ n ih =>
    have hi : i+1 < k := by omega
    rw [rows,cost_step,enter hi ha,between hi,ih _ _ _ (by omega) (by simp [apex])]
    simp [base]
    ring

lemma bound_sorted {b : Bool} (hp : l.Perm (rows i n b)) (ho : Ordered l)
    (hk : i+n+1 = k) (a : Bool) (ha : (i,a) ≠ apex) :
    l = rows i n a ∨ base n + gap ≤ C k (sectionWalk k i a l) := by
  induction n generalizing i a b l with
  | zero =>
    simp [rows] at hp
    exact Or.inl hp
  | succ n ih =>
    obtain ⟨c,r,rfl,hr,hor⟩ := peel hp ho
    have hi : i+1 < k := by omega
    have ht := ih hr hor (by omega) (!c) (by simp [apex])
    rw [cost_step, enter hi ha, between hi]
    have hbase : base (n+1) = base n + 12 := by simp [base]; ring
    rw [hbase]
    rcases ht with rfl | ht
    · by_cases he : a = c
      · subst c
        left
        rw [rows]
      · right
        rw [zig_cost_aux n (i+1) (!c) (!c) (by omega) (by simp [apex])]
        simp [he]
        linarith
    · right
      split <;> linarith [gap_bounds.1]

lemma C_add (k : ℕ) (s t : T) : C k (s+t) = C k s + C k t :=
  cost_add (position k) s t

lemma zig_cost (hk : 2 ≤ k) (b : Bool) :
    C k (zig k b) = C k (outside k) + (base (k-1) + if b then 0 else gap) := by
  rw [zig,frame_eq,C_add,zig_cost_aux _ _ _ _ (by omega) (by simp [apex])]
  cases b <;> simp [show k-1 ≠ 0 by omega, C]

lemma cost_diff (hk : 2 ≤ k) : C k (zig k false) = C k (zig k true) + gap := by
  rw [zig_cost hk,zig_cost hk]
  simp [add_assoc]

lemma ordered_bound (hk : 2 ≤ k) (hp : l.Perm (rows 0 (k-1) true)) (ho : Ordered l) :
    frame k l = zig k true ∨ C k (zig k false) ≤ C k (frame k l) := by
  rcases bound_sorted hp ho (by omega : 0+(k-1)+1=k) true (by simp [apex]) with rfl | hb
  · exact Or.inl rfl
  · right
    rw [zig_cost hk,frame_eq,C_add]
    exact add_le_add le_rfl hb

lemma classify {t : T} (hk : 2 ≤ k) (ht : t ∈ tours apex (cities k))
    (hs : ∀ u ∈ tours apex (cities k), (t - u).card ≤ 2 → C k t ≤ C k u + 2) :
    (t - zig k true).card ≤ k ∧ (t = zig k true ∨ C k (zig k false) ≤ C k t) := by
  obtain ⟨l,hp,rfl⟩ := mem_tours.mp ht
  have hm : Mild k apex l := fun r hr => hs _ (mem_tours.mpr ⟨r,hr.trans hp,rfl⟩)
  obtain ⟨m,hp',ho,e⟩ := straighten hk hp hm
  rw [e]
  exact ⟨close hk hp' ho,ordered_bound hk hp' ho⟩

lemma unique_if_local (hk : 2 ≤ k) {t : T}
    (ht : localOpt (position k) apex (cities k) k t) : t = zig k true := by
  obtain ⟨hd,hc⟩ := classify hk ht.1 (fun u hu h =>
    (ht.2 u hu (h.trans hk)).trans (le_add_of_nonneg_right (by norm_num)))
  rcases hc with h | h
  · exact h
  · have he : C k t ≤ C k (zig k true) := ht.2 _ (zig_mem k true) hd
    linarith [gap_bounds.1,cost_diff hk]

lemma optimum (hk : 2 ≤ k) (t : T) (ht : t ∈ tours apex (cities k)) :
    C k (zig k true) ≤ C k t := by
  obtain ⟨m,hm,hmin⟩ := minimum (position k) apex (cities k)
  have e : m = zig k true := unique_if_local hk ⟨hm,fun u hu _ => hmin u hu⟩
  rw [← e]
  exact hmin t ht

lemma local_best (hk : 2 ≤ k) (h : ℕ) :
    localOpt (position k) apex (cities k) h (zig k true) :=
  ⟨zig_mem _ _,fun t ht _ => optimum hk t ht⟩

/- 若有更短的近邻，它与最短长度的差也小于 2，故可用 classify。
这样的巡回只能是最短巡回本身，与精确换边数矛盾。 -/
lemma local_second (hk : 2 ≤ k) (h : ℕ) (hh : h < k) :
    localOpt (position k) apex (cities k) h (zig k false) := by
  refine ⟨zig_mem _ _, ?_⟩
  intro u hu hd
  change C k (zig k false) ≤ C k u
  by_contra! hlt
  have hs : ∀ v ∈ tours apex (cities k), (u - v).card ≤ 2 → C k u ≤ C k v + 2 := by
    intro v hv _
    linarith [optimum hk v hv,cost_diff hk,gap_bounds.2]
  rcases (classify hk hu hs).2 with rfl | h'
  · rw [exact_change hk] at hd
    omega
  · exact hlt.not_ge h'

lemma coordinates (hk : 2 ≤ k) (v : City) (hv : v ∈ apex :: cities k) :
    (grid k v).1.natAbs ≤ 10*k ∧ (grid k v).2.natAbs ≤ 100*k^2+10 := by
  have h : v.1 ≤ k := by
    rcases List.mem_cons.mp hv with rfl | hm
    · simp [apex]
    · exact (in_cities hk hm).2.1
  constructor
  · simp only [grid, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ h
  · simp only [grid, height]
    split
    · exact le_of_eq (Int.natAbs_natCast _)
    · split_ifs <;> norm_num

/- 端点多重集记录各顶点的度数。一条被删边的两个端点唯一决定补回的边。 -/
section One
variable {V : Type}

def ends (t : Tour V) : Multiset V :=
  (t.map (Sym2.lift ⟨fun a b => ({a} + {b} : Multiset V), fun _ _ => add_comm _ _⟩)).sum

lemma ends_add (s t : Tour V) : ends (s+t) = ends s + ends t := by simp [ends]

lemma ends_walk (a : V) (l : List V) (b : V) :
    ends (walk a l b) = {a} + {b} + (l : Multiset V) + (l : Multiset V) := by
  induction l generalizing a with
  | nil => simp [walk,ends]
  | cons x xs ih =>
    rw [walk, ← Multiset.singleton_add, ends_add, ih]
    have he : ends {s(a,x)} = {a} + {x} := by simp [ends]
    have hl : ((x::xs : List V) : Multiset V) = {x} + (xs : Multiset V) := rfl
    rw [he,hl]
    ac_rfl

lemma size_walk (a : V) (l : List V) (b : V) : (walk a l b).card = l.length+1 := by
  induction l generalizing a with
  | nil => simp [walk]
  | cons x xs ih => simp [walk,ih]

lemma recover (x y : Sym2 V) (h : ends {x} = ends {y}) : x = y := by
  induction x using Sym2.inductionOn with
  | _ a b =>
    induction y using Sym2.inductionOn with
    | _ c d =>
      have e : ({a} + {b} : Multiset V) = {c} + {d} := by
        simpa [ends] using h
      have hm : a ∈ ({c} + {d} : Multiset V) := by rw [← e]; simp
      simp at hm
      rcases hm with rfl | rfl
      · have hb : b = d := by simpa using add_left_cancel e
        rw [hb]
      · rw [add_comm ({c} : Multiset V) {a}] at e
        have hb : b = c := by simpa using add_left_cancel e
        rw [hb, Sym2.eq_swap (a := a)]

variable [DecidableEq V]

lemma single_change {a : V} {xs : List V} {s t : Tour V}
    (hs : s ∈ tours a xs) (ht : t ∈ tours a xs) (hd : (s-t).card ≤ 1) : s = t := by
  have he : ends s = ends t ∧ s.card = t.card := by
    obtain ⟨l,hl,rfl⟩ := mem_tours.mp hs
    obtain ⟨r,hr,rfl⟩ := mem_tours.mp ht
    rw [ends_walk,ends_walk,Multiset.coe_eq_coe.mpr (hl.trans hr.symm),
      size_walk,size_walk,hl.length_eq,hr.length_eq]
    exact ⟨rfl,rfl⟩
  have hb : s-t+t = t-s+s := by
    ext e
    simp only [Multiset.count_add,Multiset.count_sub]
    omega
  have hc := congrArg Multiset.card hb
  rw [Multiset.card_add,Multiset.card_add,he.2] at hc
  have hi := congrArg ends hb
  rw [ends_add,ends_add,he.1] at hi
  have hi' := add_right_cancel hi
  have hdiff : s-t = t-s := by
    rcases Nat.eq_zero_or_pos (s-t).card with h0 | h1
    · rw [Multiset.card_eq_zero.mp h0,Multiset.card_eq_zero.mp (show (t-s).card = 0 by omega)]
    · obtain ⟨x,hx⟩ := Multiset.card_eq_one.mp (show (s-t).card = 1 by omega)
      obtain ⟨y,hy⟩ := Multiset.card_eq_one.mp (show (t-s).card = 1 by omega)
      rw [hx,hy] at hi' ⊢
      rw [recover x y hi']
  rw [hdiff] at hb
  exact (add_left_cancel hb).symm

lemma one_zero (p : V → Point) (a : V) (xs : List V) (t : Tour V) :
    localOpt p a xs 1 t ↔ localOpt p a xs 0 t := by
  constructor
  · exact fun h => ⟨h.1,fun u hu hd => h.2 u hu (by omega)⟩
  · intro h
    refine ⟨h.1,fun u hu hd => ?_⟩
    rw [single_change h.1 hu hd]
end One

end Construction

open Construction in
theorem OMA.solution : type_of% @OMA.S_mo_231671_c2.main := by
  refine ⟨?_,fun V _ => one_zero,fun V _ => check_ok,fun V _ => final_part⟩
  intro k hk
  refine ⟨?_,nodup hk,injective_on hk,coordinates hk,interior hk,?_,?_⟩
  · simp [cities,rows_length]
    omega
  · exact ⟨_,local_best hk k,fun _ => unique_if_local hk⟩
  · intro h hh he
    have e := he.unique (local_second hk h hh) (local_best hk h)
    have eq := congrArg (C k) e
    linarith [cost_diff hk,gap_bounds.1]

