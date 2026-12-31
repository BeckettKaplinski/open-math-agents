import OMAStatements.S_oeis_a181477_c2

/-!
用 Fomin 增长图的局部规则构造对称矩阵与半标准杨表之间的 RSK 双射，
证明五变量的 Littlewood 恒等式在所有变量相等时的系数公式。
局部规则参见 https://www.symmetricfunctions.com/rsk.htm 。
-/

namespace OMA.S_oeis_a181477_c2

/-- 水平带链的第 k 步以后各行均为零。 -/
theorem tail_zero (k : ℕ) (t : (tableaux k).Tab) (i : ℕ) (hi : k ≤ i) :
    (tableaux k).shape t i = 0 := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    change (extend (tableaux k)).Tab at t
    rcases t with ⟨⟨u, y⟩, h⟩
    cases i with
    | zero => omega
    | succ i =>
      change y (i+1) = 0
      exact Nat.eq_zero_of_le_zero ((h i).1.trans (le_of_eq (ih u i (by omega))))

/- 增长图的一个方格。相邻的两个形状 x, y 固定，西南角为 w，
矩阵元素为 d，东北角为 z。相邻形状之间均为水平带。 -/

def grow (x y w : Rows) (d : ℕ) : Rows
  | 0 => max (x 0) (y 0) + d
  | i+1 => max (x (i+1)) (y (i+1)) + (min (x i) (y i) - w i)

def shrink (x y z : Rows) : Rows :=
  fun i => min (x i) (y i) - (z (i+1) - max (x (i+1)) (y (i+1)))

def entry (x y z : Rows) : ℕ := z 0 - max (x 0) (y 0)

variable {x y w z : Rows}

theorem grow_valid (hx : Strip w x) (hy : Strip w y) (d : ℕ) :
    Strip x (grow x y w d) ∧ Strip y (grow x y w d) := by
  have aux (i : ℕ) :
      max (x i) (y i) ≤ grow x y w d i ∧ grow x y w d (i+1) ≤ min (x i) (y i) := by
    constructor
    · cases i <;> simp [grow]
    · have := hx i
      have := hy i
      rw [grow]
      omega
  constructor <;> intro i <;> have := aux i <;> omega

theorem shrink_valid (hx : Strip x z) (hy : Strip y z) :
    Strip (shrink x y z) x ∧ Strip (shrink x y z) y := by
  constructor <;> intro i <;> have := hx i <;> have := hy i <;>
    have := hx (i+1) <;> have := hy (i+1) <;> unfold shrink <;> omega

theorem shrink_grow (hx : Strip w x) (hy : Strip w y) (d : ℕ) :
    shrink x y (grow x y w d) = w := by
  funext i
  have := hx i
  have := hy i
  simp only [shrink, grow]
  omega

theorem entry_grow (x y w : Rows) (d : ℕ) :
    entry x y (grow x y w d) = d := by
  simp [entry, grow]

theorem grow_shrink (hx : Strip x z) (hy : Strip y z) :
    grow x y (shrink x y z) (entry x y z) = z := by
  funext i
  cases i with
  | zero =>
    have := hx 0
    have := hy 0
    simp only [grow, entry]
    omega
  | succ i =>
    have := hx i
    have := hy i
    have := hx (i+1)
    have := hy (i+1)
    simp only [grow, shrink]
    omega

theorem boxes_succ (k : ℕ) (s : Rows) :
    boxes (k+1) s = boxes k s + s k := Finset.sum_range_succ _ _

theorem grow_size (hx : Strip w x) (hy : Strip w y) (d k : ℕ) :
    boxes (k+1) (grow x y w d) + boxes k w =
      boxes k x + boxes k y + max (x k) (y k) + d := by
  induction k with
  | zero => simp [boxes, grow]
  | succ k ih =>
    have := hx k
    have := hy k
    rw [boxes_succ (k+1), boxes_succ k w, boxes_succ k x, boxes_succ k y, grow]
    omega

/-- 边界由一张表和从其形状删去一条水平带后所得的形状组成。 -/
abbrev Lower (F : Family) :=
  {p : F.Tab × Rows // Strip p.2 (F.shape p.1)}

/-- 处理一个非对角格之前，已知前三个角和矩阵元素。 -/
abbrev Corner (F : Family) :=
  {p : Lower F × Rows × ℕ // Strip p.1.val.2 p.2.1}

/-- 在边界上用东北角替换西南角和矩阵元素。 -/
def turn (F : Family) : Corner F ≃ Lower (extend F) where
  toFun p :=
    let x := F.shape p.val.1.val.1
    let y := p.val.2.1
    let z := grow x y p.val.1.val.2 p.val.2.2
    let h := grow_valid p.val.1.property p.property p.val.2.2
    ⟨(⟨(p.val.1.val.1, z), h.1⟩, y), h.2⟩
  invFun q :=
    let u := q.val.1.val.1
    let x := F.shape u
    let y := q.val.2
    let z := q.val.1.val.2
    let h := shrink_valid q.val.1.property q.property
    ⟨(⟨(u, shrink x y z), h.1⟩, y, entry x y z), h.2⟩
  left_inv := by
    rintro ⟨⟨⟨⟨u,w⟩, hw⟩, y, d⟩, hy⟩
    apply Subtype.ext
    exact Prod.ext (Subtype.ext (Prod.ext rfl (shrink_grow hw hy d)))
      (Prod.ext rfl (entry_grow (F.shape u) y w d))
  right_inv := by
    rintro ⟨⟨⟨⟨u,z⟩, hx⟩, y⟩, hy⟩
    apply Subtype.ext
    exact Prod.ext (Subtype.ext (Prod.ext rfl (grow_shrink hx hy))) rfl

/-- 在对角格上，两个相邻形状相同。只需保留一条边界链。 -/
def diagonal (F : Family) : Lower F × ℕ ≃ (extend F).Tab where
  toFun p :=
    let u := p.1.val.1
    let x := F.shape u
    ⟨(u, grow x x p.1.val.2 p.2), (grow_valid p.1.property p.1.property p.2).1⟩
  invFun q :=
    let u := q.val.1
    let x := F.shape u
    ⟨⟨(u, shrink x x q.val.2), (shrink_valid q.property q.property).1⟩, entry x x q.val.2⟩
  left_inv := by
    rintro ⟨⟨⟨u,w⟩, h⟩, d⟩
    exact Prod.ext (Subtype.ext (Prod.ext rfl (shrink_grow h h d)))
      (entry_grow (F.shape u) (F.shape u) w d)
  right_inv := by
    rintro ⟨⟨u,z⟩, h⟩
    exact Subtype.ext (Prod.ext rfl (grow_shrink h h))

/-- 将已处理的行段延长一格，保留旧边界的最后一条水平带。 -/
def appendCell {A : Type} (F : Family) (e : F.Tab × A ≃ Lower F)
    (he : ∀ t v, (e (t,v)).val.2 = F.shape t) :
    (extend F).Tab × (A × ℕ) ≃ Corner F where
  toFun p :=
    ⟨(e (p.1.val.1,p.2.1), p.1.val.2, p.2.2), by
      change Strip (e (p.1.val.1,p.2.1)).val.2 p.1.val.2
      rw [he]
      exact p.1.property⟩
  invFun q :=
    let tv := e.symm q.val.1
    (⟨(tv.1,q.val.2.1), by
      change Strip (F.shape tv.1) q.val.2.1
      rw [← he tv.1 tv.2]
      change Strip (e (e.symm q.val.1)).val.2 q.val.2.1
      rw [e.apply_symm_apply]
      exact q.property⟩, tv.2, q.val.2.2)
  left_inv := by
    rintro ⟨⟨⟨t,y⟩, h⟩, v, d⟩
    simp only [Equiv.symm_apply_apply]
  right_inv := by
    rintro ⟨⟨q,y,d⟩, h⟩
    exact Subtype.ext (Prod.ext (e.apply_symm_apply q) rfl)

/-- 一行中对角线左侧的 k 个元素。 -/
def Row : ℕ → Type
  | 0 => Unit
  | k+1 => Row k × ℕ

def rowSum : (k : ℕ) → Row k → ℕ
  | 0, _ => 0
  | k+1, v => rowSum k v.1 + v.2

/-- 扫过 k 个非对角格。下边界终点保留，上边界终点的大小增加行和。 -/
structure Sweep (k : ℕ) where
  e : (tableaux k).Tab × Row k ≃ Lower (tableaux k)
  keep : ∀ t v, (e (t,v)).val.2 = (tableaux k).shape t
  size : ∀ t v, boxes k ((tableaux k).shape (e (t,v)).val.1) =
    boxes k ((tableaux k).shape t) + rowSum k v

def emptySweep : Sweep 0 where
  e := {
    toFun := fun _ => ⟨((), fun _ => 0), fun _ => ⟨le_rfl, le_rfl⟩⟩
    invFun := fun _ => ((), ())
    left_inv := by rintro ⟨⟨⟩, ⟨⟩⟩; rfl
    right_inv := by
      rintro ⟨⟨⟨⟩, s⟩, h⟩
      apply Subtype.ext
      refine Prod.ext rfl (funext fun i => ?_)
      exact (Nat.eq_zero_of_le_zero (h i).2).symm
  }
  keep := by intros; rfl
  size := by intros; simp [boxes, rowSum]

def nextSweep (k : ℕ) (s : Sweep k) : Sweep (k+1) where
  e := (appendCell (tableaux k) s.e s.keep).trans (turn (tableaux k))
  keep := by intros; rfl
  size := by
    rintro ⟨⟨t,y⟩, hy⟩ ⟨v,d⟩
    let u := (s.e (t,v)).val.1
    let x := (tableaux k).shape u
    let w := (s.e (t,v)).val.2
    change boxes (k+1) (grow x y w d) = boxes (k+1) y + (rowSum k v + d)
    have hw : w = (tableaux k).shape t := s.keep t v
    have hx : Strip w x := (s.e (t,v)).property
    have hy' : Strip w y := hw.symm ▸ (show Strip ((tableaux k).shape t) y from hy)
    have zero : x k = 0 := tail_zero k u k le_rfl
    have hsize : boxes k x = boxes k ((tableaux k).shape t) + rowSum k v := s.size t v
    have mass := grow_size hx hy' d k
    rw [boxes_succ k y]
    rw [hw] at mass ⊢
    omega

def sweep : (k : ℕ) → Sweep k
  | 0 => emptySweep
  | k+1 => nextSweep k (sweep k)

/-- 加入一整行和由对称性确定的一整列。 -/
def addRow (k : ℕ) :
    ((tableaux k).Tab × Row k) × ℕ ≃ (tableaux (k+1)).Tab :=
  (Equiv.prodCongr (sweep k).e (Equiv.refl ℕ)).trans (diagonal (tableaux k))

theorem addRow_size (k : ℕ) (t : (tableaux k).Tab) (v : Row k) (d : ℕ) :
    boxes (k+1) ((tableaux (k+1)).shape (addRow k ((t,v),d))) =
      boxes k ((tableaux k).shape t) + 2 * rowSum k v + d := by
  let q := (sweep k).e (t,v)
  let x := (tableaux k).shape q.val.1
  let w := q.val.2
  change boxes (k+1) (grow x x w d) = _
  have hw : w = (tableaux k).shape t := (sweep k).keep t v
  have hx : Strip w x := q.property
  have zero : x k = 0 := tail_zero k q.val.1 k le_rfl
  have hsize : boxes k x = boxes k ((tableaux k).shape t) + rowSum k v :=
    (sweep k).size t v
  have mass := grow_size hx hx d k
  rw [hw] at mass ⊢
  omega

/-- 对称非负整数矩阵由其下三角部分确定，包括主对角线。 -/
def Triangle : ℕ → Type
  | 0 => Unit
  | k+1 => (Triangle k × Row k) × ℕ

def weight : (k : ℕ) → Triangle k → ℕ
  | 0, _ => 0
  | k+1, p => weight k p.1.1 + 2 * rowSum k p.1.2 + p.2

def rsk : (k : ℕ) → Triangle k ≃ (tableaux k).Tab
  | 0 => Equiv.refl Unit
  | k+1 =>
    (Equiv.prodCongr (Equiv.prodCongr (rsk k) (Equiv.refl (Row k)))
      (Equiv.refl ℕ)).trans (addRow k)

theorem rsk_size (k : ℕ) (m : Triangle k) :
    boxes k ((tableaux k).shape (rsk k m)) = weight k m := by
  induction k with
  | zero => simp [boxes, weight]
  | succ k ih =>
    rcases m with ⟨⟨m,v⟩,d⟩
    change boxes (k+1) ((tableaux (k+1)).shape (addRow k ((rsk k m,v),d))) =
      weight k m + 2 * rowSum k v + d
    rw [addRow_size, ih]

/- 五个一次因子对应对角线，十个二次因子按行对应严格下三角。 -/

abbrev Choices := (Fin 5 → ℕ) × (Fin 10 → ℕ)

def degree (p : Choices) : ℕ := (∑ i, p.1 i) + 2 * (∑ j, p.2 j)

def pack (p : Choices) : Triangle 5 :=
  let m1 : Triangle 1 := (((), ()), p.1 0)
  let m2 : Triangle 2 := ((m1, ((), p.2 0)), p.1 1)
  let m3 : Triangle 3 := ((m2, (((), p.2 1), p.2 2)), p.1 2)
  let m4 : Triangle 4 := ((m3, ((((), p.2 3), p.2 4), p.2 5)), p.1 3)
  ((m4, (((((), p.2 6), p.2 7), p.2 8), p.2 9)), p.1 4)

def unpack (m5 : Triangle 5) : Choices :=
  let m4 := m5.1.1
  let m3 := m4.1.1
  let m2 := m3.1.1
  let m1 := m2.1.1
  let v4 := m5.1.2
  let v3 := m4.1.2
  let v2 := m3.1.2
  let v1 := m2.1.2
  (![m1.2, m2.2, m3.2, m4.2, m5.2],
   ![v1.2, v2.1.2, v2.2, v3.1.1.2, v3.1.2, v3.2,
      v4.1.1.1.2, v4.1.1.2, v4.1.2, v4.2])

def positions : Choices ≃ Triangle 5 where
  toFun := pack
  invFun := unpack
  left_inv := by
    intro p
    apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
  right_inv := by intro m; rfl

theorem pack_weight (p : Choices) : weight 5 (pack p) = degree p := by
  simp [pack, degree, weight, rowSum, Fin.sum_univ_succ]
  ring

/-- 取 n 次项时，每个指数自动不超过 n。 -/
def removeBounds (n : ℕ) :
    {p : (Fin 5 → Fin (n+1)) × (Fin 10 → Fin (n+1)) //
      (∑ i, (p.1 i).val) + 2 * (∑ j, (p.2 j).val) = n} ≃
    {p : Choices // degree p = n} where
  toFun p := ⟨((fun i => (p.val.1 i).val), fun j => (p.val.2 j).val), p.property⟩
  invFun q := by
    have h := q.property
    unfold degree at h
    have ha (i : Fin 5) : q.val.1 i < n+1 := by
      have hi : q.val.1 i ≤ ∑ l, q.val.1 l :=
        Finset.single_le_sum (f := q.val.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    have hb (j : Fin 10) : q.val.2 j < n+1 := by
      have hj : q.val.2 j ≤ ∑ l, q.val.2 l :=
        Finset.single_le_sum (f := q.val.2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega
    exact ⟨((fun i => ⟨q.val.1 i, ha i⟩), fun j => ⟨q.val.2 j, hb j⟩), h⟩
  left_inv := by intro p; rfl
  right_inv := by intro q; rfl

theorem coefficient_eq (n : ℕ) : a n = monomials n := by
  unfold a monomials
  apply Nat.card_congr
  refine (removeBounds n).trans (Equiv.subtypeEquiv (positions.trans (rsk 5)) ?_)
  intro p
  change degree p = n ↔ boxes 5 ((tableaux 5).shape (rsk 5 (pack p))) = n
  rw [rsk_size, pack_weight]

end OMA.S_oeis_a181477_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a181477_c2.main :=
  OMA.S_oeis_a181477_c2.coefficient_eq
