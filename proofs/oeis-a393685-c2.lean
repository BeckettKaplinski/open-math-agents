import OMAStatements.S_oeis_a393685_c2

/-!
# A393685 的正输入记录定理

正输入解答及两种后续计算的时间估计来自 @Coglizer 的公开证明
https://github.com/lefttosolve2/open-math-agents/issues/336431 。

这里直接在原机器的任意纸带上组合首次越界过程。用归纳类型 Cap
描述输出纸带，先对它归纳估计附加 1 后的运行，再估计普通运行。
全 1 输入的时间和输出长度都用递推式表示。
-/

open OMA.S_oeis_a393685_c2

namespace TritRecords

abbrev Tape := ℤ → Fin 3

def Reads (w : Tape) (p : ℤ) (x : ℕ) : Prop :=
  ∀ k : ℕ, w (p - k) = Fin.ofNat 3 (x / 3 ^ k)

variable {w : Tape} {p : ℤ} {x y z t u : ℕ} {s q r l : Bool} {a b : Fin 3}

lemma splitDigit : Reads w p (3*x + a.val) ↔ w p = a ∧ Reads w (p-1) x := by
  have d : (3*x + a.val) / 3 = x := by omega
  have h : Fin.ofNat 3 (3*x + a.val) = a := by
    apply Fin.ext
    change (3*x + a.val) % 3 = a.val
    omega
  constructor
  · intro hw
    refine ⟨by simpa only [Nat.cast_zero, sub_zero, pow_zero, Nat.div_one, h] using hw 0, ?_⟩
    intro k
    have e := hw (k+1)
    rw [pow_succ', ← Nat.div_div_eq_div_mul, d] at e
    rw [show p-1-(k : ℤ) = p-↑(k+1 : ℕ) by omega]
    exact e
  · rintro ⟨hp, hw⟩ (_ | k)
    · simpa only [Nat.cast_zero, sub_zero, pow_zero, Nat.div_one, h] using hp
    · rw [pow_succ', ← Nat.div_div_eq_div_mul, d,
        show p-↑(k+1 : ℕ) = p-1-(k : ℤ) by omega]
      exact hw k

def put (w : Tape) (p : ℤ) (b : Fin 3) : Tape :=
  fun i => if i = p then b else w i

lemma put_left (h : Reads w (p-1) x) : Reads (put w p b) (p-1) x := by
  intro k
  rw [put, if_neg (by omega)]
  exact h k

lemma move {i : ℤ} (hw : w p = a) (h : rule s a = (q,b,i)) :
    step ⟨s,p,w⟩ = ⟨q,p+i,put w p b⟩ := by
  simp only [step, hw, h]
  rfl

/-- 从 p 出发首次到达 p+1，且 p 右边的纸带没有改变。 -/
def Cross (s : Bool) (x : ℕ) (r : Bool) (y t : ℕ) : Prop :=
  ∀ (p : ℤ) (w : Tape), Reads w p x → ∃ v : Tape,
    step^[t] ⟨s,p,w⟩ = ⟨r,p+1,v⟩ ∧
    (∀ i < t, (step^[i] ⟨s,p,w⟩).head ≤ p) ∧
    Reads v p y ∧ ∀ i > p, v i = w i

lemma direct (h : rule s a = (r,b,1)) (x : ℕ) :
    Cross s (3*x+a.val) r (3*x+b.val) 1 := by
  intro p w hw
  obtain ⟨hp,hl⟩ := splitDigit.mp hw
  refine ⟨put w p b, move hp h, ?_, splitDigit.mpr ⟨?_, put_left hl⟩, ?_⟩
  · intro i hi
    obtain rfl : i = 0 := by omega
    exact le_rfl
  · simp [put]
  · intro i hi
    simp [put, ne_of_gt hi]

lemma excursion (h : rule s a = (q,b,-1)) (outward : Cross q x l y t)
    (inward : Cross l (3*y+b.val) r z u) :
    Cross s (3*x+a.val) r z (t+u+1) := by
  intro p w hw
  obtain ⟨hp,hl⟩ := splitDigit.mp hw
  obtain ⟨v, hv, bv, rv, fv⟩ := outward (p-1) (put w p b) (put_left hl)
  rw [sub_add_cancel] at hv
  have vp : v p = b := by rw [fv p (by omega)]; simp [put]
  obtain ⟨f, hf, bf, rf, ff⟩ := inward p v (splitDigit.mpr ⟨vp,rv⟩)
  have hm : step ⟨s,p,w⟩ = ⟨q,p-1,put w p b⟩ := move hp h
  refine ⟨f, ?_, ?_, rf, ?_⟩
  · rw [Function.iterate_succ_apply, hm, Nat.add_comm t u,
      Function.iterate_add_apply, hv, hf]
  · rintro (_ | k) hk
    · exact le_rfl
    rw [Function.iterate_succ_apply, hm]
    rcases lt_or_ge k t with lt | ge
    · exact (bv k lt).trans (by omega)
    · rw [← Nat.sub_add_cancel ge, Function.iterate_add_apply, hv]
      exact bf (k-t) (by omega)
  · intro i hi
    rw [ff i hi, fv i (by omega), put, if_neg (ne_of_gt hi)]

lemma firstTime (h : Cross false x r y t) : IsLeast {k | HaltedAfter x k} t := by
  have init : Reads (initial x).tape 0 x := by
    intro k
    change (if (0 : ℤ) - k ≤ 0 then Fin.ofNat 3
      ((Nat.digits 3 x).getD ((0 : ℤ) - k).natAbs 0) else 0) = _
    rw [if_pos (by omega), show ((0 : ℤ) - k).natAbs = k by omega,
      Nat.getD_digits x k (by decide : 2 ≤ 3)]
    simp [Fin.ext_iff]
  obtain ⟨v,hv,early,_⟩ := h 0 _ init
  constructor
  · change 0 < (step^[t] ⟨false,0,(initial x).tape⟩).head
    rw [hv]
    exact zero_lt_one
  · intro i hi
    by_contra! he
    exact (not_lt_of_ge (early i he)) hi

/-! 按当前状态和最低位拆分越界过程。 -/

lemma f2 (x : ℕ) : Cross false (3*x+2) false (3*x+1) 1 :=
  direct (s := false) (r := false) (a := 2) (b := 1) rfl x

lemma g0 (x : ℕ) : Cross true (3*x) true (3*x+2) 1 :=
  direct (s := true) (r := true) (a := 0) (b := 2) rfl x

lemma f0 (h : Cross true x true y t) : Cross false (3*x) true (3*y+2) (t+2) :=
  excursion (s := false) (a := 0) (b := 0) rfl h (g0 y)

lemma f1short (h : Cross false x false y t) :
    Cross false (3*x+1) false (3*y+1) (t+2) :=
  excursion (s := false) (a := 1) (b := 2) rfl h (f2 y)

lemma f1 (h : Cross false x true y t) (k : Cross true (3*y+2) true z u) :
    Cross false (3*x+1) true z (t+u+1) :=
  excursion (s := false) (a := 1) (b := 2) rfl h k

lemma g1 (h : Cross false x true y t) : Cross true (3*x+1) true (3*y+2) (t+2) :=
  excursion (s := true) (a := 1) (b := 0) rfl h (g0 y)

lemma g1long (h : Cross false x false y t) (k : Cross true y true z u) :
    Cross true (3*x+1) true (3*z+2) (t+(u+2)+1) :=
  excursion (s := true) (a := 1) (b := 0) rfl h (f0 k)

lemma g2 (h : Cross true x true y t) (k : Cross true (3*y+1) true z u) :
    Cross true (3*x+2) true z (t+u+1) :=
  excursion (s := true) (a := 2) (b := 1) rfl h k

/-! 全 2 纸带的两种运行。多附加一个低位 1 时，输出恰好多三个 2。 -/

def twos : ℕ → ℕ
  | 0 => 0
  | k+1 => 3 * twos k + 2

def delay (k : ℕ) := 4*k+5

def sweep : ℕ → ℕ
  | 0 => 1
  | k+1 => sweep k + delay (3*k+1) + 1

lemma withOne (k : ℕ) :
    Cross true (3*twos k+1) true (twos (k+3)) (delay k) := by
  induction k with
  | zero => exact g1 (f0 (g0 0))
  | succ k ih =>
    rw [show delay (k+1) = 1 + (delay k+2) + 1 by unfold delay; omega]
    exact g1long (f2 (twos k)) ih

lemma sweepTwos (k : ℕ) :
    Cross true (twos k) true (twos (3*k+1)) (sweep k) := by
  induction k with
  | zero => exact g0 0
  | succ k ih =>
    rw [show 3*(k+1)+1 = 3*k+1+3 by omega]
    exact g2 ih (withOne (3*k+1))

lemma sweep_mono : Monotone sweep :=
  monotone_nat_of_le_succ fun k => by
    change sweep k ≤ sweep k + delay (3*k+1) + 1
    omega

/-! 全 1 输入的精确时间。每加一个低位 1，先算原输入，再处理末尾多了一个 2 的纸带。 -/

def ones : ℕ → ℕ
  | 0 => 0
  | j+1 => 3 * ones j + 1

def width : ℕ → ℕ
  | 0 => 2
  | j+1 => 3 * (width j + 1) + 1

def recordTime : ℕ → ℕ
  | 0 => 3
  | j+1 => recordTime j + sweep (width j + 1) + 1

lemma recordCross (j : ℕ) :
    Cross false (ones j) true (twos (width j)) (recordTime j) := by
  induction j with
  | zero => exact f0 (g0 0)
  | succ j ih => exact f1 ih (sweepTwos (width j+1))

lemma growth (j : ℕ) :
    recordTime j + 12 * width j + 11 ≤ recordTime (j+1) := by
  rw [recordTime, sweep]
  unfold delay
  omega

lemma width_le (j : ℕ) : width j ≤ recordTime j := by
  cases j with
  | zero => decide
  | succ j => rw [width]; have := growth j; omega

lemma increasing : StrictMono recordTime :=
  strictMono_nat_of_lt_succ fun j => by have := growth j; omega

/-!
Cap x p d 表示对纸带 x 的后续运行，可按 p 个 2 估算，另加 d 步。
push 在末端写入一个 2。join 分别提供两种运行的结果和剩余额度。
每个构造子只需要有限个更小的证明。
-/

inductive Cap : ℕ → ℕ → ℕ → Prop where
  | solid (k : ℕ) : Cap (twos k) k 0
  | grow {x p d q : ℕ} (h : Cap x p d) (le : p ≤ q) : Cap x q d
  | push {x p d : ℕ} (h : Cap x p d) : Cap (3*x+2) (p+1) d
  | join {x p d y t e z u f : ℕ}
      (g : Cross true x true y t) (gy : Cap y (3*p+1) e) (gt : t+e ≤ sweep p+d)
      (k : Cross true (3*x+1) true z u) (kz : Cap z (p+3) f) (kt : u+f ≤ delay p+d) :
      Cap x p d

def Done (s : Bool) (x p budget : ℕ) : Prop :=
  ∃ y t d, Cross s x true y t ∧ Cap y p d ∧ t+d ≤ budget

variable {m d j : ℕ}

lemma Done.enlarge {b n c : ℕ} (h : Done s x m b) (hm : m ≤ n) (hb : b ≤ c) :
    Done s x n c := by
  obtain ⟨y,t,e,hy,hc,he⟩ := h
  exact ⟨y,t,e,hy,hc.grow hm,he.trans hb⟩

lemma Cap.extra (h : Cap x m d) : Done true (3*x+1) (m+3) (delay m+d) := by
  induction h with
  | solid k => exact ⟨_,_,0,withOne k,.solid _,le_rfl⟩
  | grow _ le ih =>
    exact ih.enlarge (by omega) (by unfold delay; omega)
  | @push x m d _ ih =>
    obtain ⟨y,t,e,hy,hc,he⟩ := ih
    exact ⟨_,_,e,g1long (f2 x) hy,hc.push,by unfold delay at *; omega⟩
  | join _ _ _ k kz kt _ _ => exact ⟨_,_,_,k,kz,kt⟩

lemma Cap.plain (h : Cap x m d) : Done true x (3*m+1) (sweep m+d) := by
  induction h with
  | solid k => exact ⟨_,_,0,sweepTwos k,.solid _,le_rfl⟩
  | grow _ le ih =>
    exact ih.enlarge (by omega) (Nat.add_le_add_right (sweep_mono le) _)
  | @push x m d _ ih =>
    obtain ⟨y,t,e,hy,hc,he⟩ := ih
    obtain ⟨z,u,f,hz,hd,hf⟩ := hc.extra
    refine ⟨z,_,f,g2 hy hz,hd.grow (by omega),?_⟩
    rw [sweep]
    omega
  | join g gy gt _ _ _ _ _ => exact ⟨_,_,_,g,gy,gt⟩

lemma capOf (hg : Done true x (3*m+1) (sweep m+d))
    (hk : Done true (3*x+1) (m+3) (delay m+d)) : Cap x m d := by
  obtain ⟨_,_,_,g,gy,gt⟩ := hg
  obtain ⟨_,_,_,k,kz,kt⟩ := hk
  exact .join g gy gt k kz kt

/-!
同时估计两种初态在区间 [0, ones (j+1)) 上的运行。
若从 false 出发又以 false 返回，纸带数值没有增大，且用时至多 width j。
于是可以对返回的纸带再次使用同一区间内 true 初态的估计。
-/

def Bounds (j x : ℕ) : Prop :=
  Done true x (width j) (recordTime j) ∧
    (Done false x (width j) (recordTime j) ∨
      ∃ y t, Cross false x false y t ∧ y ≤ x ∧ t ≤ width j)

lemma extraBound (h : Bounds j x) (prev : ∀ y ≤ x, Bounds j y) :
    Done true (3*x+1) (width j+3) (delay (width j) + recordTime j) := by
  unfold delay
  rcases h.2 with ⟨y,t,e,run,cap,ht⟩ | ⟨y,t,run,hy,ht⟩
  · exact ⟨_,_,e,g1 run,cap.push.grow (by omega),by omega⟩
  · obtain ⟨z,u,e,gs,cz,hu⟩ := (prev y hy).1
    exact ⟨_,_,e,g1long run gs,cz.push.grow (by omega),by omega⟩

lemma children (h : Bounds j x)
    (he : Done true (3*x+1) (width j+3) (delay (width j) + recordTime j)) :
    Bounds (j+1) (3*x) ∧ Bounds (j+1) (3*x+1) ∧ Bounds (j+1) (3*x+2) := by
  have hw : width (j+1) = 3*(width j+1)+1 := rfl
  have ht := growth j
  have cx : Cap x (width j) (recordTime j) :=
    capOf (h.1.enlarge (by omega) (by omega)) he
  obtain ⟨y,t,e,gy,cy,ty⟩ := h.1
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨⟨_,_,_,g0 x,cx.push.grow (by omega),by omega⟩,
      Or.inl ⟨_,_,_,f0 gy,cy.push.grow (by omega),by omega⟩⟩
  · refine ⟨he.enlarge (by omega) (by unfold delay; omega), ?_⟩
    rcases h.2 with ⟨v,i,d,run,cv,ti⟩ | ⟨v,i,run,hv,ti⟩
    · obtain ⟨w,k,f,gw,cw,tk⟩ := cv.push.plain
      have eq : recordTime (j+1) = recordTime j + sweep (width j+1) + 1 := rfl
      exact Or.inl ⟨w,_,f,f1 run gw,cw,by omega⟩
    · exact Or.inr ⟨_,_,f1short run,by omega,by omega⟩
  · obtain ⟨z,u,d,gz,cz,tz⟩ := cy.extra
    unfold delay at tz
    exact ⟨⟨z,_,d,g2 gy gz,cz.grow (by omega),by omega⟩,
      Or.inr ⟨_,_,f2 x,by omega,by omega⟩⟩

/-- 区间最后一个数的高位恰好是下一条记录，需单独估计。 -/
lemma endpoint (j : ℕ) : Bounds (j+1) (3*ones (j+1)) := by
  have hw : width (j+1) = 3*(width j+1)+1 := rfl
  have ht := growth j
  have c : Cap (ones (j+1)) (3*(width j+1)) (recordTime (j+1)-1) := by
    apply capOf
    · refine ⟨_,_,0,g1 (recordCross j),(Cap.solid (width j+1)).grow ?_,?_⟩ <;> omega
    · refine ⟨_,_,0,g1 (recordCross (j+1)),(Cap.solid (width (j+1)+1)).grow ?_,?_⟩
      · omega
      · unfold delay
        omega
  exact ⟨⟨_,_,_,g0 _,c.push,by omega⟩,
    Or.inl ⟨_,_,0,f0 (g1 (recordCross j)),(Cap.solid (width j+2)).grow (by omega),by omega⟩⟩

lemma allBounds (j : ℕ) : ∀ x < ones (j+1), Bounds j x := by
  induction j with
  | zero =>
    intro x hx
    change x < 1 at hx
    obtain rfl : x = 0 := by omega
    exact ⟨⟨_,_,0,g0 0,(Cap.solid 1).grow (by decide),by decide⟩,
      Or.inl ⟨_,_,0,recordCross 0,.solid _,le_rfl⟩⟩
  | succ j ih =>
    intro x hx
    change x < 3 * ones (j+1) + 1 at hx
    by_cases e : x = 3 * ones (j+1)
    · rw [e]
      exact endpoint j
    have lt : x / 3 < ones (j+1) := by omega
    have a := ih _ lt
    obtain ⟨h0,h1,h2⟩ := children a (extraBound a fun y hy => ih y (hy.trans_lt lt))
    have cases3 : x = 3*(x/3) ∨ x = 3*(x/3)+1 ∨ x = 3*(x/3)+2 := by omega
    rcases cases3 with h | h | h
    · rw [h]; exact h0
    · rw [h]; exact h1
    · rw [h]; exact h2

lemma timeBound (hx : x < ones (j+1)) :
    ∃ t, IsLeast {k | HaltedAfter x k} t ∧ t ≤ recordTime j := by
  rcases (allBounds j x hx).2 with ⟨_,_,_,h,_,ht⟩ | ⟨_,_,h,_,ht⟩
  · exact ⟨_,firstTime h,by omega⟩
  · exact ⟨_,firstTime h,ht.trans (width_le j)⟩

lemma ones_value (j : ℕ) : ones j = (3^j-1)/2 := by
  have h : 2 * ones j + 1 = 3^j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [ones, pow_succ, ← ih]; omega
  omega

lemma bracket (x : ℕ) : ∃ j, ones j ≤ x ∧ x < ones (j+1) := by
  have big : ∀ n, n ≤ ones n := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [ones]; omega
  have ex : ∃ j, x < ones (j+1) := ⟨x, big (x+1)⟩
  refine ⟨Nat.find ex, ?_, Nat.find_spec ex⟩
  generalize eq : Nat.find ex = j
  cases j with
  | zero => exact Nat.zero_le _
  | succ j => exact le_of_not_gt (Nat.find_min ex (show j < Nat.find ex by omega))

lemma total (x : ℕ) : ∃ t, IsLeast {k | HaltedAfter x k} t := by
  obtain ⟨_,_,hi⟩ := bracket x
  obtain ⟨t,h,_⟩ := timeBound hi
  exact ⟨t,h⟩

end TritRecords

open TritRecords

theorem OMA.solution : type_of% @OMA.S_oeis_a393685_c2.main := by
  choose runtime ht using total
  have onOnes (j : ℕ) : runtime (ones j) = recordTime j :=
    (ht _).unique (firstTime (recordCross j))
  have upper {n j : ℕ} (h : n < ones (j+1)) : runtime n ≤ recordTime j := by
    obtain ⟨t,hmin,hle⟩ := timeBound h
    exact ((ht n).unique hmin).le.trans hle
  refine ⟨runtime, fun n _ => ht n, ?_⟩
  intro n hn
  constructor
  · intro isRecord
    obtain ⟨j,lo,hi⟩ := bracket n
    have hj : 0 < j := by
      by_contra! hz
      obtain rfl : j = 0 := by omega
      change n < 1 at hi
      omega
    have hp : 0 < ones j := by
      cases j with
      | zero => omega
      | succ j => rw [ones]; omega
    refine ⟨j,hj,?_⟩
    rw [← ones_value]
    refine le_antisymm (le_of_not_gt fun h => ?_) lo
    have lt := isRecord (ones j) hp h
    rw [onOnes] at lt
    exact (upper hi).not_gt lt
  · rintro ⟨j,hj,eq⟩
    rw [← ones_value] at eq
    subst n
    cases j with
    | zero => omega
    | succ j =>
      intro m _ hm
      rw [onOnes]
      exact (upper hm).trans_lt (increasing (Nat.lt_succ_self j))
