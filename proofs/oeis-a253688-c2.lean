import OMAStatements.S_oeis_a253688_c2

/-!
外圈由相邻连接射线的相对位置组成。先核验沿圈移动一步的几何计算，
再把首尾游标相同的路径任意重复。第 8、9 层给出两种环形排列的起点。
由两种排列相互变换推出每层个数，最后在整数形式幂级数中逐项比较。
-/

open OMA.S_oeis_a253688_c2

namespace Pentagon

/- 各个字母都是位移和转角。A 表示一对同源的子射线，C 表示平行射线，
F 和 I 都是终点重合，分别对应相邻接点和非相邻接点。
J 对应第七层相交的两个五边形。K、O 是平行交叠行内的两种横向间距。
E 仅在首遍巡圈中出现，不进入下一层。 -/
def gA : Ray := ((-1, 0, 1, 0), 2)
def gB : Ray := ((-2, 1, -1, 1), 4)
def gC : Ray := ((-1, 2, -1, 1), 0)
def gD : Ray := ((-2, 1, 0, 2), 2)
def gE : Ray := ((-1, 1, 1, 0), 1)
def gF : Ray := ((0, 0, 0, 0), 8)
def gG : Ray := ((-1, 2, 0, 2), 0)
def gH : Ray := ((0, 1, 1, 0), 8)
def gI : Ray := ((0, 0, 0, 0), 6)
def gJ : Ray := ((-1, 1, 1, -1), 8)
def gK : Ray := ((1, -2, 2, 0), 0)
def gL : Ray := ((0, 1, -2, 2), 0)
def gM : Ray := ((-1, -1, 3, -2), 2)
def gN : Ray := ((-1, 1, 1, -1), 0)
def gO : Ray := ((-2, 4, -3, 1), 0)
def gP : Ray := ((0, 1, -2, 2), 2)

def s0 : Cursor := (localFrame, localFrame)
def s1 : Cursor := (gA, ((-1, 0, 0, -1), 8))
def s2 : Cursor := (gB, ((-1, -1, -1, 0), 7))
def s3 : Cursor := (gA, ((0, -1, 1, -2), 9))
def s4 : Cursor := (gC, ((1, -1, 1, -1), 1))
def s5 : Cursor := (gD, ((0, -2, 0, -2), 9))
def s6 : Cursor := (gF, ((0, 1, 0, 0), 1))
def s7 : Cursor := (gG, ((1, -1, 0, -2), 1))
def s8 : Cursor := (gH, ((1, -1, 1, -1), 3))
def s9 : Cursor := (gI, ((1, -1, 2, 0), 3))
def s10 : Cursor := (gA, ((0, 1, -1, -1), 1))
def s11 : Cursor := (gJ, ((0, 0, 2, -2), 1))
def s12 : Cursor := (gK, ((1, -1, 1, -1), 9))
def s13 : Cursor := (gL, ((0, 0, 2, -2), 1))
def s14 : Cursor := (gM, ((-1, 0, 2, -3), 9))
def s15 : Cursor := (gN, ((2, -2, 0, 0), 9))
def s16 : Cursor := (gO, ((1, -1, 1, -1), 9))
def s17 : Cursor := (gP, ((2, -2, 0, 0), 9))

def emit (xs : List Ray) (r : Cursor × List Ray) : Cursor × List Ray :=
  (r.1, xs ++ r.2)

lemma transition (s t : Cursor) (g : Ray) (out : List Ray)
    (h : advance s g = (t, out)) (xs : List Ray) :
    sweep s (g :: xs) = emit out (sweep t xs) := by
  rw [sweep, h]
  rfl

/- 每个等式都由坐标定义直接计算。 -/
set_option synthInstance.maxSize 1024 in
@[local simp] lemma step0A (xs : List Ray) :
    sweep s0 (gA :: xs) = emit [] (sweep s1 xs) :=
  transition _ _ _ _ (by decide +kernel) xs

set_option synthInstance.maxSize 1024 in
@[local simp] lemma step1B (xs : List Ray) :
    sweep s1 (gB :: xs) = emit [gE, gA] (sweep s2 xs) :=
  transition _ _ _ _ (by decide +kernel) xs

set_option synthInstance.maxSize 1024 in
@[local simp] lemma step1C (xs : List Ray) :
    sweep s1 (gC :: xs) = emit [gE, gA] (sweep s4 xs) :=
  transition _ _ _ _ (by decide +kernel) xs

set_option synthInstance.maxSize 1024 in
@[local simp] lemma step1F (xs : List Ray) :
    sweep s1 (gF :: xs) = emit [gE] (sweep s6 xs) :=
  transition _ _ _ _ (by decide +kernel) xs

set_option synthInstance.maxSize 1024 in
@[local simp] lemma step2A (xs : List Ray) :
    sweep s2 (gA :: xs) = emit [gD, gA] (sweep s3 xs) :=
  transition _ _ _ _ (by decide +kernel) xs

set_option synthInstance.maxSize 1024 in
@[local simp] lemma step2B (xs : List Ray) :
    sweep s2 (gB :: xs) = emit [gD, gA] (sweep s2 xs) :=
  transition _ _ _ _ (by decide +kernel) xs

set_option synthInstance.maxSize 1024 in
@[local simp] lemma step3B (xs : List Ray) :
    sweep s3 (gB :: xs) = emit [gC, gA] (sweep s2 xs) :=
  transition _ _ _ _ (by decide +kernel) xs

set_option synthInstance.maxSize 1024 in
@[local simp] lemma step3C (xs : List Ray) :
    sweep s3 (gC :: xs) = emit [gC, gA] (sweep s4 xs) :=
  transition _ _ _ _ (by decide +kernel) xs

set_option synthInstance.maxSize 1024 in
@[local simp] lemma step3D (xs : List Ray) :
    sweep s3 (gD :: xs) = emit [gC, gA] (sweep s5 xs) :=
  transition _ _ _ _ (by decide +kernel) xs

set_option synthInstance.maxSize 1024 in
@[local simp] lemma step3F (xs : List Ray) :
    sweep s3 (gF :: xs) = emit [gC] (sweep s6 xs) :=
  transition _ _ _ _ (by decide +kernel) xs

set_option synthInstance.maxSize 1024 in
@[local simp] lemma step3G (xs : List Ray) :
    sweep s3 (gG :: xs) = emit [gC, gA] (sweep s7 xs) :=
  transition _ _ _ _ (by decide +kernel) xs

set_option synthInstance.maxSize 1024 in
@[local simp] lemma step3H (xs : List Ray) :
    sweep s3 (gH :: xs) = emit [gC, gA] (sweep s8 xs) :=
  transition _ _ _ _ (by decide +kernel) xs

set_option synthInstance.maxSize 1024 in
@[local simp] lemma step3I (xs : List Ray) :
    sweep s3 (gI :: xs) = emit [] (sweep s9 xs) :=
  transition _ _ _ _ (by decide +kernel) xs

set_option synthInstance.maxSize 1024 in
@[local simp] lemma step3J (xs : List Ray) :
    sweep s3 (gJ :: xs) = emit [gC] (sweep s11 xs) :=
  transition _ _ _ _ (by decide +kernel) xs

set_option synthInstance.maxSize 1024 in
@[local simp] lemma step4A (xs : List Ray) :
    sweep s4 (gA :: xs) = emit [gF, gA] (sweep s3 xs) :=
  transition _ _ _ _ (by decide +kernel) xs

set_option synthInstance.maxSize 1024 in
@[local simp] lemma step4C (xs : List Ray) :
    sweep s4 (gC :: xs) = emit [gF, gA] (sweep s4 xs) :=
  transition _ _ _ _ (by decide +kernel) xs

set_option synthInstance.maxSize 1024 in
@[local simp] lemma step4K (xs : List Ray) :
    sweep s4 (gK :: xs) = emit [gF, gL] (sweep s12 xs) :=
  transition _ _ _ _ (by decide +kernel) xs

set_option synthInstance.maxSize 1024 in
@[local simp] lemma step5A (xs : List Ray) :
    sweep s5 (gA :: xs) = emit [gG, gA] (sweep s3 xs) :=
  transition _ _ _ _ (by decide +kernel) xs

set_option synthInstance.maxSize 1024 in
@[local simp] lemma step6A (xs : List Ray) :
    sweep s6 (gA :: xs) = emit [] (sweep s3 xs) :=
  transition _ _ _ _ (by decide +kernel) xs

set_option synthInstance.maxSize 1024 in
@[local simp] lemma step6L (xs : List Ray) :
    sweep s6 (gL :: xs) = emit [] (sweep s13 xs) :=
  transition _ _ _ _ (by decide +kernel) xs

set_option synthInstance.maxSize 1024 in
@[local simp] lemma step6M (xs : List Ray) :
    sweep s6 (gM :: xs) = emit [] (sweep s14 xs) :=
  transition _ _ _ _ (by decide +kernel) xs

set_option synthInstance.maxSize 1024 in
@[local simp] lemma step6P (xs : List Ray) :
    sweep s6 (gP :: xs) = emit [] (sweep s17 xs) :=
  transition _ _ _ _ (by decide +kernel) xs

set_option synthInstance.maxSize 1024 in
@[local simp] lemma step7A (xs : List Ray) :
    sweep s7 (gA :: xs) = emit [gH, gA] (sweep s3 xs) :=
  transition _ _ _ _ (by decide +kernel) xs

set_option synthInstance.maxSize 1024 in
@[local simp] lemma step8A (xs : List Ray) :
    sweep s8 (gA :: xs) = emit [gI, gA] (sweep s3 xs) :=
  transition _ _ _ _ (by decide +kernel) xs

set_option synthInstance.maxSize 1024 in
@[local simp] lemma step9A (xs : List Ray) :
    sweep s9 (gA :: xs) = emit [] (sweep s10 xs) :=
  transition _ _ _ _ (by decide +kernel) xs

set_option synthInstance.maxSize 1024 in
@[local simp] lemma step10C (xs : List Ray) :
    sweep s10 (gC :: xs) = emit [gJ, gA] (sweep s4 xs) :=
  transition _ _ _ _ (by decide +kernel) xs

set_option synthInstance.maxSize 1024 in
@[local simp] lemma step11A (xs : List Ray) :
    sweep s11 (gA :: xs) = emit [gK] (sweep s3 xs) :=
  transition _ _ _ _ (by decide +kernel) xs

set_option synthInstance.maxSize 1024 in
@[local simp] lemma step12C (xs : List Ray) :
    sweep s12 (gC :: xs) = emit [gM, gN] (sweep s4 xs) :=
  transition _ _ _ _ (by decide +kernel) xs

set_option synthInstance.maxSize 1024 in
@[local simp] lemma step12O (xs : List Ray) :
    sweep s12 (gO :: xs) = emit [gM, gF] (sweep s16 xs) :=
  transition _ _ _ _ (by decide +kernel) xs

set_option synthInstance.maxSize 1024 in
@[local simp] lemma step13M (xs : List Ray) :
    sweep s13 (gM :: xs) = emit [gK] (sweep s14 xs) :=
  transition _ _ _ _ (by decide +kernel) xs

set_option synthInstance.maxSize 1024 in
@[local simp] lemma step14F (xs : List Ray) :
    sweep s14 (gF :: xs) = emit [gO] (sweep s6 xs) :=
  transition _ _ _ _ (by decide +kernel) xs

set_option synthInstance.maxSize 1024 in
@[local simp] lemma step14N (xs : List Ray) :
    sweep s14 (gN :: xs) = emit [gO] (sweep s15 xs) :=
  transition _ _ _ _ (by decide +kernel) xs

set_option synthInstance.maxSize 1024 in
@[local simp] lemma step15F (xs : List Ray) :
    sweep s15 (gF :: xs) = emit [gK] (sweep s6 xs) :=
  transition _ _ _ _ (by decide +kernel) xs

set_option synthInstance.maxSize 1024 in
@[local simp] lemma step16K (xs : List Ray) :
    sweep s16 (gK :: xs) = emit [gP, gF] (sweep s12 xs) :=
  transition _ _ _ _ (by decide +kernel) xs

set_option synthInstance.maxSize 1024 in
@[local simp] lemma step17F (xs : List Ray) :
    sweep s17 (gF :: xs) = emit [gK] (sweep s6 xs) :=
  transition _ _ _ _ (by decide +kernel) xs

@[local simp] lemma sweepNil (s : Cursor) : sweep s [] = (s, []) := rfl

@[local simp] lemma emitPair (xs ys : List Ray) (s : Cursor) :
    emit xs (s, ys) = (s, xs ++ ys) := rfl

lemma reindex (x : Ray) (xs : List Ray) (hx : x ≠ gA) :
    align (x :: gA :: xs) = (gA :: xs) ++ [x] := by
  unfold align
  change List.dropWhile (fun g => g != gA) (x :: gA :: xs) ++
    List.takeWhile (fun g => g != gA) (x :: gA :: xs) = _
  simp [hx]

@[local simp] lemma alignC (xs : List Ray) :
    align (gC :: gA :: xs) = (gA :: xs) ++ [gC] :=
  reindex _ _ (by decide +kernel)

@[local simp] lemma alignF (xs : List Ray) :
    align (gF :: gA :: xs) = (gA :: xs) ++ [gF] :=
  reindex _ _ (by decide +kernel)

/- 从初始三条射线出发逐层验证。第六层的两个 I 及第七层的两个 J
分别由 grow5、grow6 得到。 -/
def w2 : List Ray := [gA, gB, gB]
def w3 : List Ray := [gA, gC, gA, gD, gA, gD]
def w4 : List Ray := [gA, gC, gA, gF, gA, gC, gA, gG, gA, gC, gA, gG]
def w5 : List Ray := [gA, gC, gA, gF, gA, gC, gC, gA, gF, gA, gC, gA, gH, gA, gC, gA, gF, gA,
  gC, gA, gH]
def w6 : List Ray := [gA, gC, gA, gF, gA, gC, gC, gA, gF, gA, gF, gA, gC, gC, gA, gF, gA, gC,
  gA, gI, gA, gC, gA, gF, gA, gC, gC, gA, gF, gA, gC, gA, gI]
def w7 : List Ray := [gA, gF, gA, gC, gC, gA, gF, gA, gF, gA, gC, gC, gC, gA, gF, gA, gF, gA,
  gC, gC, gA, gF, gA, gJ, gA, gF, gA, gC, gC, gA, gF, gA, gF, gA, gC, gC, gA, gF, gA, gJ]
def w8 : List Ray := [gA, gF, gA, gF, gA, gC, gC, gC, gA, gF, gA, gF, gA, gF, gA, gC, gC, gC,
  gA, gF, gA, gF, gA, gC, gC, gK, gC, gC, gA, gF, gA, gF, gA, gC, gC, gC, gA, gF, gA, gF, gA,
  gC, gC, gK, gC, gC]

lemma first : front 0 = w2 := by decide +kernel

lemma grow2 : expand w2 = w3 := by
  change align (sweep (sweep s0 w2).1 w2).2 = _
  unfold w2
  simp
  decide +kernel

lemma grow3 : expand w3 = w4 := by
  change align (sweep (sweep s0 w3).1 w3).2 = _
  unfold w3
  simp
  decide +kernel

lemma grow4 : expand w4 = w5 := by
  change align (sweep (sweep s0 w4).1 w4).2 = _
  unfold w4
  simp
  decide +kernel

lemma grow5 : expand w5 = w6 := by
  change align (sweep (sweep s0 w5).1 w5).2 = _
  unfold w5
  simp
  decide +kernel

lemma grow6 : expand w6 = w7 := by
  change align (sweep (sweep s0 w6).1 w6).2 = _
  unfold w6
  simp
  decide +kernel

lemma grow7 : expand w7 = w8 := by
  change align (sweep (sweep s0 w7).1 w7).2 = _
  unfold w7
  simp
  decide +kernel

/- 环形排列中可以任意重复的片段。每次走完都回到原游标。 -/
def copies (w : List Ray) : ℕ → List Ray
  | 0 => []
  | n + 1 => w ++ copies w n

lemma sweepLoop (s : Cursor) (u v : List Ray)
    (h : ∀ ys, sweep s (u ++ ys) = emit v (sweep s ys)) (n : ℕ) (xs : List Ray) :
    sweep s (copies u n ++ xs) = emit (copies v n) (sweep s xs) := by
  induction n with
  | zero => simp [copies, emit]
  | succ n ih =>
    rw [copies, copies, List.append_assoc, h, ih]
    simp [emit, List.append_assoc]

@[local simp] lemma doubleRow (k : ℕ) (xs : List Ray) :
    sweep s3 (copies [gF, gA] k ++ xs) = emit (copies [gC] k) (sweep s3 xs) := by
  apply sweepLoop
  intro ys
  simp [emit]

@[local simp] lemma singleRow (k : ℕ) (xs : List Ray) :
    sweep s4 (copies [gC] k ++ xs) = emit (copies [gF, gA] k) (sweep s4 xs) := by
  apply sweepLoop
  intro ys
  simp

@[local simp] lemma overlapEven (k : ℕ) (xs : List Ray) :
    sweep s12 (copies [gO, gK] k ++ xs) =
    emit (copies [gM, gF, gP, gF] k) (sweep s12 xs) := by
  apply sweepLoop
  intro ys
  simp [emit]

@[local simp] lemma overlapOdd (k : ℕ) (xs : List Ray) :
    sweep s14 (copies [gF, gP, gF, gM] k ++ xs) =
    emit (copies [gO, gK] k) (sweep s14 xs) := by
  apply sweepLoop
  intro ys
  simp [emit]

lemma slide (w xs : List Ray) (k : ℕ) :
    copies w k ++ (w ++ xs) = w ++ (copies w k ++ xs) := by
  induction k with
  | zero => simp [copies]
  | succ k ih => rw [copies, List.append_assoc, ih, List.append_assoc]

lemma slideC (k : ℕ) (xs : List Ray) :
    copies [gC] k ++ (gC :: xs) = gC :: (copies [gC] k ++ xs) :=
  slide [gC] xs k

lemma slideFA (k : ℕ) (xs : List Ray) :
    copies [gF, gA] k ++ (gF :: gA :: xs) = gF :: gA :: (copies [gF, gA] k ++ xs) :=
  slide [gF, gA] xs k

lemma shiftOverlap (k : ℕ) (xs : List Ray) :
    copies [gM, gF, gP, gF] k ++ (gM :: xs) =
    gM :: (copies [gF, gP, gF, gM] k ++ xs) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [copies, ih]

lemma slideOK (k : ℕ) (xs : List Ray) :
    copies [gO, gK] k ++ (gO :: gK :: xs) = gO :: gK :: (copies [gO, gK] k ++ xs) :=
  slide [gO, gK] xs k

/- 参数 k 表示从第 8 或 9 层起，连续进行的两步扩张次数。
八段普通的直排在 C 和 FA 之间变换，另两段交叠行在 OK 和 FPFM 之间
变换。下面两个等式同时核验段内变换、段间的接合以及首尾衔接。 -/
def evenRing (k : ℕ) : List Ray :=
  gA :: gF :: gA :: (copies [gF, gA] k ++
  gF :: gA :: gC :: (copies [gC] k ++
  gC :: gC :: gA :: gF :: gA :: (copies [gF, gA] k ++
  gF :: gA :: gF :: gA :: gC :: (copies [gC] k ++
  gC :: gC :: gA :: gF :: gA :: (copies [gF, gA] k ++
  gF :: gA :: gC :: gC :: gK :: (copies [gO, gK] k ++
  gC :: gC :: gA :: gF :: gA :: (copies [gF, gA] k ++
  gF :: gA :: gC :: (copies [gC] k ++
  gC :: gC :: gA :: gF :: gA :: (copies [gF, gA] k ++
  gF :: gA :: gC :: gC :: gK :: (copies [gO, gK] k ++
  [gC, gC]))))))))))

def oddRing (k : ℕ) : List Ray :=
  gA :: gC :: (copies [gC] k ++
  gC :: gC :: gA :: gF :: gA :: (copies [gF, gA] k ++
  gF :: gA :: gF :: gA :: gC :: (copies [gC] k ++
  gC :: gC :: gC :: gA :: gF :: gA :: (copies [gF, gA] k ++
  gF :: gA :: gF :: gA :: gC :: (copies [gC] k ++
  gC :: gC :: gA :: gF :: gA :: gF :: gL :: gM :: (copies [gF, gP, gF, gM] k ++
  gN :: gF :: gA :: gF :: gA :: gC :: (copies [gC] k ++
  gC :: gC :: gA :: gF :: gA :: (copies [gF, gA] k ++
  gF :: gA :: gF :: gA :: gC :: (copies [gC] k ++
  gC :: gC :: gA :: gF :: gA :: gF :: gL :: gM :: (copies [gF, gP, gF, gM] k ++
  [gN, gF, gA, gF]))))))))))

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
lemma nextEvenRing (k : ℕ) : expand (evenRing k) = oddRing k := by
  change align (sweep (sweep s0 (evenRing k)).1 (evenRing k)).2 = _
  simp [evenRing, List.append_assoc]
  simp only [oddRing, slideC, slideFA, shiftOverlap]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
lemma nextOddRing (k : ℕ) : expand (oddRing k) = evenRing (k + 1) := by
  change align (sweep (sweep s0 (oddRing k)).1 (oddRing k)).2 = _
  simp [oddRing, List.append_assoc]
  simp only [evenRing, copies, List.cons_append, List.nil_append, slideC, slideFA, slideOK]

lemma initialRing : front 6 = evenRing 0 := by
  rw [front, front, front, front, front, front, first, grow2, grow3, grow4,
    grow5, grow6, grow7]
  rfl

lemma frontEven (k : ℕ) : front (2 * k + 6) = evenRing k := by
  induction k with
  | zero => exact initialRing
  | succ k ih =>
    rw [show 2 * (k + 1) + 6 = 2 * k + 6 + 1 + 1 by omega, front, front,
      ih, nextEvenRing, nextOddRing]

lemma frontOdd (k : ℕ) : front (2 * k + 7) = oddRing k := by
  rw [front, frontEven, nextEvenRing]

lemma countAppend (u v : List Ray) : count (u ++ v) = count u + count v := by
  induction u with
  | nil => simp [count]
  | cons g gs ih => simp [count, ih, Nat.add_assoc]

lemma countCopies (w : List Ray) (k : ℕ) : count (copies w k) = k * count w := by
  induction k with
  | zero => simp [copies, count]
  | succ k ih => rw [copies, countAppend, ih, Nat.succ_mul, Nat.add_comm]

lemma weightA (xs : List Ray) : count (gA :: xs) = 1 + count xs := rfl
lemma weightC (xs : List Ray) : count (gC :: xs) = 1 + count xs := rfl
lemma weightF (xs : List Ray) : count (gF :: xs) = 0 + count xs := rfl
lemma weightK (xs : List Ray) : count (gK :: xs) = 1 + count xs := rfl
lemma weightL (xs : List Ray) : count (gL :: xs) = 1 + count xs := rfl
lemma weightM (xs : List Ray) : count (gM :: xs) = 1 + count xs := rfl
lemma weightN (xs : List Ray) : count (gN :: xs) = 1 + count xs := rfl
lemma weightO (xs : List Ray) : count (gO :: xs) = 1 + count xs := rfl
lemma weightP (xs : List Ray) : count (gP :: xs) = 1 + count xs := rfl
lemma weightNil : count [] = 0 := rfl

set_option maxHeartbeats 500000 in
lemma numberEven (k : ℕ) : count (front (2 * k + 6)) = 35 + 12 * k := by
  rw [frontEven]
  simp only [evenRing, countAppend, countCopies, weightA, weightC, weightF,
    weightK, weightO, weightNil]
  omega

set_option maxHeartbeats 500000 in
lemma numberOdd (k : ℕ) : count (front (2 * k + 7)) = 42 + 12 * k := by
  rw [frontOdd]
  simp only [oddRing, countAppend, countCopies, weightA, weightC, weightF,
    weightL, weightM, weightN, weightP, weightNil]
  omega

/- 前几层的总数，使用上面从初始五边形算出的外圈。 -/
lemma a0 : a 0 = 0 := rfl
lemma a1 : a 1 = 1 := rfl
lemma a2 : a 2 = 4 := by
  rw [a, first, a1]
  decide +kernel

lemma a3 : a 3 = 10 := by
  rw [a, a2, front, first, grow2]
  decide +kernel

lemma a4 : a 4 = 21 := by
  rw [a, a3, front, front, first, grow2, grow3]
  decide +kernel

lemma a5 : a 5 = 39 := by
  rw [a, a4, front, front, front, first, grow2, grow3, grow4]
  decide +kernel

lemma a6 : a 6 = 64 := by
  rw [a, a5, front, front, front, front, first, grow2, grow3, grow4, grow5]
  decide +kernel

lemma a7 : a 7 = 94 := by
  rw [a, a6, front, front, front, front, front, first, grow2, grow3, grow4,
    grow5, grow6]
  decide +kernel

lemma totals (k : ℕ) :
    a (2 * k + 6) = 12 * k ^ 2 + 53 * k + 64 ∧
    a (2 * k + 7) = 12 * k ^ 2 + 65 * k + 94 := by
  induction k with
  | zero => exact ⟨a6, a7⟩
  | succ k ih =>
    have he : a (2 * (k + 1) + 6) = 12 * (k + 1) ^ 2 + 53 * (k + 1) + 64 := by
      rw [show 2 * (k + 1) + 6 = 2 * k + 6 + 2 by omega, a, numberEven, ih.2]
      ring
    refine ⟨he, ?_⟩
    rw [show 2 * (k + 1) + 7 = 2 * k + 7 + 2 by omega, a, numberOdd,
      show 2 * k + 7 + 1 = 2 * (k + 1) + 6 by omega, he]
    ring

lemma closed (n : ℕ) (hn : 5 < n) :
    4 * (a n : ℤ) = 53 - (-1) ^ n - 38 * n + 12 * n ^ 2 := by
  let k := (n - 6) / 2
  have h : n = 2 * k + 6 ∨ n = 2 * k + 7 := by
    dsimp [k]
    omega
  rcases h with e | e
  · rw [e, (totals k).1, pow_add, pow_mul]
    push_cast
    norm_num
    ring
  · rw [e, (totals k).2, pow_add, pow_mul]
    push_cast
    norm_num
    ring

lemma recurrence (n : ℕ) (hn : 9 < n) :
    (a n : ℤ) = 2 * a (n - 1) - 2 * a (n - 3) + a (n - 4) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have h0 := closed m (by omega)
  have h1 := closed (m + 1) (by omega)
  have h3 := closed (m + 3) (by omega)
  have h4 := closed (m + 4) (by omega)
  simp only [pow_add, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at h1 h3 h4
  change (a (m + 4) : ℤ) = 2 * a (m + 3) - 2 * a (m + 1) + a m
  have h : 4 * (a (m + 4) : ℤ) = 4 * (2 * a (m + 3) - 2 * a (m + 1) + a m) := by
    linear_combination h4 - 2 * h3 + 2 * h1 - h0
  omega

lemma a8 : a 8 = 129 := (totals 1).1
lemma a9 : a 9 = 171 := (totals 1).2

/- 将生成函数等式按幂次拆开。分母的常数项为 -1。 -/
open PowerSeries

noncomputable def numerator : PowerSeries ℤ :=
  -(X * (2 * X ^ 8 - 2 * X ^ 7 - 2 * X ^ 6 + 2 * X ^ 5 + 4 * X ^ 4 + 3 * X ^ 3 +
    2 * X ^ 2 + 2 * X + 1))

def numCoeff (n : ℕ) : ℤ :=
  -(if n = 9 then 2 else 0) + (if n = 8 then 2 else 0) + (if n = 7 then 2 else 0) -
    (if n = 6 then 2 else 0) - (if n = 5 then 4 else 0) - (if n = 4 then 3 else 0) -
    (if n = 3 then 2 else 0) - (if n = 2 then 2 else 0) - (if n = 1 then 1 else 0)

lemma numeratorCoeff (n : ℕ) : coeff n numerator = numCoeff n := by
  have h : numerator =
      -(C 2 * X ^ 9) + C 2 * X ^ 8 + C 2 * X ^ 7 - C 2 * X ^ 6 -
      C 4 * X ^ 5 - C 3 * X ^ 4 - C 2 * X ^ 3 - C 2 * X ^ 2 - X ^ 1 := by
    unfold numerator
    norm_num
    ring
  rw [h]
  simp only [map_sub, map_neg, map_add, coeff_C_mul, coeff_X_pow, numCoeff,
    mul_ite, mul_one, mul_zero]

def shifted (f : ℕ → ℤ) (n d : ℕ) : ℤ := if d ≤ n then f (n - d) else 0

lemma productCoeff (f : ℕ → ℤ) (n : ℕ) :
    coeff n (PowerSeries.mk f * ((X - 1) ^ 3 * (X + 1))) =
    shifted f n 4 - 2 * shifted f n 3 + 2 * shifted f n 1 - f n := by
  let p := PowerSeries.mk f
  have h : p * ((X - 1) ^ 3 * (X + 1)) =
      p * X ^ 4 - (p * X ^ 3 + p * X ^ 3) + (p * X ^ 1 + p * X ^ 1) - p := by ring
  rw [h]
  simp only [p, map_sub, map_add, coeff_mul_X_pow', coeff_mk, shifted, two_mul]

def terms (n : ℕ) : ℤ := a n

lemma equation (n : ℕ) :
    shifted terms n 4 - 2 * shifted terms n 3 + 2 * shifted terms n 1 - terms n =
      numCoeff n := by
  by_cases hn : 9 < n
  · have hz : numCoeff n = 0 := by
      unfold numCoeff
      split_ifs <;> omega
    rw [hz]
    simp only [shifted, if_pos (show 4 ≤ n by omega), if_pos (show 3 ≤ n by omega),
      if_pos (show 1 ≤ n by omega), terms]
    linear_combination -recurrence n hn
  · interval_cases n <;>
      norm_num [shifted, terms, numCoeff, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]

lemma generating :
    PowerSeries.mk terms * ((X - 1) ^ 3 * (X + 1)) = numerator := by
  apply PowerSeries.ext
  intro n
  rw [productCoeff, numeratorCoeff, equation]

end Pentagon

theorem OMA.solution : type_of% @OMA.S_oeis_a253688_c2.main :=
  ⟨Pentagon.closed, Pentagon.recurrence, Pentagon.generating⟩
