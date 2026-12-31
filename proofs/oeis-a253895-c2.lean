import OMAStatements.S_oeis_a253895_c2

namespace Octagon
open OMA.S_oeis_a253895_c2

/- 将已合并的中心展开为逐条入射记录。 -/
def hits (t : Tile) : List Hit := t.2.map (fun d => (t.1, d))

def Valid (L : List Tile) : Prop :=
  (L.map Prod.fst).Nodup ∧ ∀ t ∈ L, t.2 ≠ []

lemma keys (L : List Tile) (h : Valid L) :
    ((L.flatMap hits).map Prod.fst).dedup = L.map Prod.fst := by
  induction L with
  | nil => rfl
  | cons t L ih =>
    rcases t with ⟨p,ds⟩
    simp only [Valid, List.map_cons, List.nodup_cons, List.forall_mem_cons] at h
    have hi := ih ⟨h.1.2,h.2.2⟩
    rw [List.flatMap_cons, List.map_append, List.map_cons]
    have hp : p ∉ (L.flatMap hits).map Prod.fst := by
      rw [← List.mem_dedup, hi]
      exact h.1.1
    have hn : ds ≠ [] := h.2.1
    generalize (L.flatMap hits).map Prod.fst = r at *
    change (((ds.map (fun d => (p,d))).map Prod.fst) ++ r).dedup = p :: _
    clear h
    induction ds with
    | nil => contradiction
    | cons d ds id =>
      cases ds with
      | nil => simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.dedup_cons_of_notMem hp, hi]
      | cons e es =>
        rw [List.map_cons, List.map_cons, List.cons_append, List.dedup_cons_of_mem]
        · exact id (by simp)
        · simp

def atPoint (p : Pt) (l : List Hit) :=
  (l.filter fun h => decide (h.1 = p)).map Prod.snd

lemma at_append (p : Pt) (l r : List Hit) :
    atPoint p (l ++ r) = atPoint p l ++ atPoint p r := by
  simp [atPoint]

lemma at_none (p : Pt) (l : List Tile) (h : p ∉ l.map Prod.fst) :
    atPoint p (l.flatMap hits) = [] := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [List.flatMap_cons, at_append, ih h.2]
    simp [atPoint, hits, List.filter_map, Function.comp_def, Ne.symm h.1]

lemma at_mem (t : Tile) (L : List Tile) (h : (L.map Prod.fst).Nodup)
    (ht : t ∈ L) : atPoint t.1 (L.flatMap hits) = t.2 := by
  induction L with
  | nil => contradiction
  | cons u L ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rw [List.flatMap_cons, at_append]
    rcases List.mem_cons.mp ht with rfl | ht
    · rw [at_none _ _ h.1]
      simp [atPoint, hits, List.filter_map, Function.comp_def]
    · have hu : u.1 ≠ t.1 := by
        intro e
        apply h.1
        rw [e]
        exact List.mem_map_of_mem ht
      rw [ih h.2 ht]
      simp [atPoint, hits, List.filter_map, Function.comp_def, hu]

lemma pack (L : List Tile) (h : Valid L) : gather (L.flatMap hits) = L := by
  unfold gather
  rw [keys L h, List.map_map]
  change L.map (fun t => (t.1, atPoint t.1 (L.flatMap hits))) = L
  conv_rhs => rw [← List.map_id L]
  apply List.map_congr_left
  intro t ht
  simp [at_mem t L h.1 ht]

def row {α : Type} (n : ℕ) (f : ℕ → α) := (List.range n).map f

lemma row_end {α : Type} (n : ℕ) (f : ℕ → α) :
    row (n+1) f = row n f ++ [f n] := by simp [row, List.range_succ]

lemma row_start {α : Type} (n : ℕ) (f : ℕ → α) :
    row (n+1) f = f 0 :: row n (fun i => f (i+1)) := by
  simp [row, List.range_succ_eq_map, Function.comp_def]

lemma single (n : ℕ) (f g : ℕ → Tile)
    (h : ∀ i < n, emit (f i) = hits (g i)) :
    (row n f).flatMap emit = (row n g).flatMap hits := by
  simp only [row, List.flatMap_map]
  exact List.flatMap_congr fun i hi => h i (List.mem_range.mp hi)

/- 同一直线上相邻的两个父中心各向中间发出一条分支。
   两端各有一次入射，内部每个中心的两次入射相邻，方向依次为 b、a。 -/
lemma double (n : ℕ) (f : ℕ → Tile) (g : ℕ → Pt) (a b : ℕ)
    (h : ∀ i ≤ n, emit (f i) = [(g i, a), (g (i+1), b)]) :
    (row (n+1) f).flatMap emit =
      [(g 0, a)] ++ (row n (fun i => (g (i+1), [b,a]))).flatMap hits ++ [(g (n+1), b)] := by
  induction n with
  | zero => simpa [row] using h 0 le_rfl
  | succ n ih =>
    rw [row_end (n+1) f, List.flatMap_append, ih (fun i hi => h i (by omega)),
      List.flatMap_cons, h _ (by omega), row_end n]
    simp [List.flatMap_append, hits, List.append_assoc]

lemma two_weight (n : ℕ) (f : ℕ → Tile)
    (h : ∀ i < n, ¬axis (f i).1) : ((row n f).map weight).sum = n*2 := by
  unfold row
  rw [List.map_map]
  have e : (List.range n).map (weight ∘ f) = (List.range n).map (fun _ => 2) := by
    apply List.map_congr_left
    intro i hi
    simp [weight, h i (List.mem_range.mp hi)]
  rw [e, List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]


/- 沿右半边从上到下给五条直线上的中心编号。
   m 是已走过的斜向步数，s 是水平或竖直步数。 -/
def north (m s u : ℤ) : Pt := ⟨0, u, s, m⟩
def upper (m s i : ℤ) : Pt := ⟨i, m, s-i, m⟩
def east (m s i : ℤ) : Pt := ⟨s, m, 0, m-2*i⟩
def lower (m s i : ℤ) : Pt := ⟨s-i, m, -i, 2-m⟩
def south (m s i : ℤ) : Pt := ⟨1, m-2*i, 1-s, 2-m⟩

/- n = 4k + 10, 11, 12, 13。每个列表元素都带有全部入射方向。
   下面的 seed 和 advanceA 至 advanceD 通过比较逐条入射记录证明这四种形状。 -/
def A (k : ℕ) : List Tile :=
  let m : ℤ := 2*k+5
  row (k+2) (fun i => (north m (m-1) (2*i+1), [1,7])) ++
  row (2*k+5) (fun i => (upper m (m-1) i, [1])) ++
  row (2*k+3) (fun i => (east m (m-1) (i+1), [3,1])) ++
  row (2*k+4) (fun i => (lower m (m-1) i, [3])) ++
  row (k+2) (fun i => (south m (m-1) (i+1), [5,3])) ++
  [(south m (m-1) (k+3), [5])]

def B (k : ℕ) : List Tile :=
  let m : ℤ := 2*k+5
  row (k+3) (fun i => (north m m (2*i+1), [0])) ++
  row (2*k+4) (fun i => (upper m m (i+1), [2,0])) ++
  row (2*k+5) (fun i => (east m m i, [2])) ++
  row (2*k+3) (fun i => (lower m m (i+1), [4,2])) ++
  row (k+4) (fun i => (south m m i, [4]))

def C (k : ℕ) : List Tile :=
  let m : ℤ := 2*k+6
  [(north m (m-1) 0, [7])] ++
  row (k+2) (fun i => (north m (m-1) (2*i+2), [1,7])) ++
  row (2*k+6) (fun i => (upper m (m-1) i, [1])) ++
  row (2*k+4) (fun i => (east m (m-1) (i+1), [3,1])) ++
  row (2*k+5) (fun i => (lower m (m-1) i, [3])) ++
  row (k+3) (fun i => (south m (m-1) (i+1), [5,3]))

def D (k : ℕ) : List Tile :=
  let m : ℤ := 2*k+6
  [(north m m 0, [0])] ++
  row (k+3) (fun i => (north m m (2*i+2), [0])) ++
  row (2*k+5) (fun i => (upper m m (i+1), [2,0])) ++
  row (2*k+6) (fun i => (east m m i, [2])) ++
  row (2*k+4) (fun i => (lower m m (i+1), [4,2])) ++
  row (k+4) (fun i => (south m m i, [4]))

set_option maxHeartbeats 2000000 in
lemma validA (k : ℕ) : Valid (A k) := by
  unfold A
  simp only [Valid, List.map_append, List.nodup_append, List.forall_mem_append]
  simp [row, List.nodup_map_iff_inj_on List.nodup_range,
    Function.comp_def, north, upper, east, lower, south]
  repeat' apply And.intro
  all_goals intros; omega

set_option maxHeartbeats 2000000 in
lemma validB (k : ℕ) : Valid (B k) := by
  unfold B
  simp only [Valid, List.map_append, List.nodup_append, List.forall_mem_append]
  simp [row, List.nodup_map_iff_inj_on List.nodup_range,
    Function.comp_def, north, upper, east, lower, south]
  repeat' apply And.intro
  all_goals intros; omega

set_option maxHeartbeats 2000000 in
lemma validC (k : ℕ) : Valid (C k) := by
  unfold C
  simp only [Valid, List.map_append, List.nodup_append, List.forall_mem_append]
  simp [row, List.nodup_map_iff_inj_on List.nodup_range,
    Function.comp_def, north, upper, east, lower, south]
  repeat' apply And.intro
  all_goals intros; omega

set_option maxHeartbeats 2000000 in
lemma validD (k : ℕ) : Valid (D k) := by
  unfold D
  simp only [Valid, List.map_append, List.nodup_append, List.forall_mem_append]
  simp [row, List.nodup_map_iff_inj_on List.nodup_range,
    Function.comp_def, north, upper, east, lower, south]
  repeat' apply And.intro
  all_goals intros; omega


set_option maxHeartbeats 2000000 in
lemma countA (k : ℕ) : ((A k).map weight).sum = 16*k+34 := by
  unfold A
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  repeat' rw [two_weight]
  all_goals try simp [axis, north, upper, east, lower, south, weight]
  all_goals intros; omega

set_option maxHeartbeats 2000000 in
lemma countB (k : ℕ) : ((B k).map weight).sum = 16*k+38 := by
  unfold B
  simp only [List.map_append, List.sum_append]
  repeat' rw [two_weight]
  all_goals try simp [axis, north, upper, east, lower, south]
  all_goals intros; omega

set_option maxHeartbeats 2000000 in
lemma countC (k : ℕ) : ((C k).map weight).sum = 16*k+41 := by
  unfold C
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  repeat' rw [two_weight]
  all_goals try simp [axis, north, upper, east, lower, south, weight]
  all_goals intros; omega

set_option maxHeartbeats 2000000 in
lemma countD (k : ℕ) : ((D k).map weight).sum = 16*k+45 := by
  unfold D
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  repeat' rw [two_weight]
  all_goals try simp [axis, north, upper, east, lower, south, weight]
  all_goals intros; omega


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma seed : front 9 = A 0 := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma initial : a 9 = 120 := by decide +kernel



/- 双入射的交集只给出一个出口。单入射给出两个出口，
   但要在对称轴以及最靠近下方中缝的中心单独检查。 -/
lemma turnN (m u : ℤ) (hm : 4 ≤ m) (hu : 1 ≤ u) :
    emit (north m (m-1) u, [1,7]) = hits (north m m u, [0]) := by
  have z0 : u ≠ 0 := by omega
  have z1 : m ≠ 0 := by omega
  simp only [emit, turns, List.filter_cons, List.filter_nil, north, axis,
    Nat.reduceAdd, Nat.reduceMod, hits, List.map_cons, List.map_nil]
  simp (disch := omega) [move, rightHalf, origin, List.contains, List.elem, z0, z1]

lemma turnU (m i : ℤ) (hm : 4 ≤ m) (hi : 0 ≤ i) :
    emit (upper m (m-1) i, [1]) = [(upper m m i, 0), (upper m m (i+1), 2)] := by
  have z0 : m ≠ 0 := by omega
  simp only [emit, turns, List.filter_cons, List.filter_nil, upper, axis,
    Nat.reduceAdd, Nat.reduceMod, List.map_cons, List.map_nil]
  simp (disch := omega) [move, rightHalf, origin, List.contains, List.elem, z0]
  omega

lemma turnE (m i : ℤ) (hm : 4 ≤ m) :
    emit (east m (m-1) i, [3,1]) = hits (east m m i, [2]) := by
  have z0 : m-1 ≠ 0 := by omega
  have z1 : m ≠ 0 := by omega
  simp only [emit, turns, List.filter_cons, List.filter_nil, east, axis,
    Nat.reduceAdd, Nat.reduceMod, hits, List.map_cons, List.map_nil]
  simp (disch := omega) [move, rightHalf, origin, List.contains, List.elem, z0, z1]

lemma turnL (m i : ℤ) (hm : 4 ≤ m) (hi : i < m-1) :
    emit (lower m (m-1) i, [3]) = [(lower m m i, 2), (lower m m (i+1), 4)] := by
  have z0 : m ≠ 0 := by omega
  have z1 : m-1-i ≠ 0 := by omega
  have z2 : m-1-i+1 ≠ 0 := by omega
  simp only [emit, turns, List.filter_cons, List.filter_nil, lower, axis,
    Nat.reduceAdd, Nat.reduceMod, List.map_cons, List.map_nil]
  simp (disch := omega) [move, rightHalf, origin, List.contains, List.elem, z0, z1, z2]
  omega

lemma turnS (m i : ℤ) (_hm : 4 ≤ m) (hi : 0 ≤ m-2*i) :
    emit (south m (m-1) i, [5,3]) = hits (south m m i, [4]) := by
  simp only [emit, turns, List.filter_cons, List.filter_nil, south, axis,
    Nat.reduceAdd, Nat.reduceMod, hits, List.map_cons, List.map_nil]
  simp (disch := omega) [move, rightHalf, origin, List.contains, List.elem]

lemma turnTop (m : ℤ) (hm : 4 ≤ m) :
    emit (north m (m-1) 0, [7]) = hits (north m m 0, [0]) := by
  simp only [emit, turns, List.filter_cons, List.filter_nil, north, axis,
    Nat.reduceAdd, Nat.reduceMod, hits, List.map_cons, List.map_nil]
  simp (disch := omega) [move, rightHalf, origin, List.contains, List.elem]
  omega

lemma turnBottom (m i : ℤ) (hi : m-2*i = -1) :
    emit (south m (m-1) i, [5]) = hits (south m m i, [4]) := by
  simp only [emit, turns, List.filter_cons, List.filter_nil, south, axis,
    Nat.reduceAdd, Nat.reduceMod, hits, List.map_cons, List.map_nil]
  simp (disch := omega) [move, rightHalf, origin, List.contains, List.elem, hi]

lemma diagN (m u : ℤ) (hm : 4 ≤ m) (hu : 1 ≤ u) :
    emit (north m m u, [0]) = [(north (m+1) m (u-1), 7), (north (m+1) m (u+1), 1)] := by
  simp only [emit, turns, List.filter_cons, List.filter_nil, north, axis,
    Nat.reduceAdd, Nat.reduceMod, List.map_cons, List.map_nil]
  simp (disch := omega) [move, rightHalf, origin, List.contains, List.elem]

lemma diagU (m i : ℤ) (hm : 4 ≤ m) (hi : 0 ≤ i) :
    emit (upper m m i, [2,0]) = hits (upper (m+1) m i, [1]) := by
  have z0 : m ≠ 0 := by omega
  have z1 : m+1 ≠ 0 := by omega
  simp only [emit, turns, List.filter_cons, List.filter_nil, upper, axis,
    Nat.reduceAdd, Nat.reduceMod, hits, List.map_cons, List.map_nil]
  simp (disch := omega) [move, rightHalf, origin, List.contains, List.elem, z0, z1]

lemma diagE (m i : ℤ) (hm : 4 ≤ m) :
    emit (east m m i, [2]) = [(east (m+1) m i, 1), (east (m+1) m (i+1), 3)] := by
  simp only [emit, turns, List.filter_cons, List.filter_nil, east, axis,
    Nat.reduceAdd, Nat.reduceMod, List.map_cons, List.map_nil]
  simp (disch := omega) [move, rightHalf, origin, List.contains, List.elem]
  omega

lemma diagL (m i : ℤ) (hm : 4 ≤ m) (hi : i < m) :
    emit (lower m m i, [4,2]) = hits (lower (m+1) m i, [3]) := by
  have z0 : m ≠ 0 := by omega
  have z1 : m-i ≠ 0 := by omega
  have z2 : m+1 ≠ 0 := by omega
  simp only [emit, turns, List.filter_cons, List.filter_nil, lower, axis,
    Nat.reduceAdd, Nat.reduceMod, hits, List.map_cons, List.map_nil]
  simp (disch := omega) [move, rightHalf, origin, List.contains, List.elem, z0, z1, z2]
  omega

lemma diagS (m i : ℤ) (hi : 0 ≤ m-2*i) :
    emit (south m m i, [4]) = [(south (m+1) m i, 3), (south (m+1) m (i+1), 5)] := by
  simp only [emit, turns, List.filter_cons, List.filter_nil, south, axis,
    Nat.reduceAdd, Nat.reduceMod, List.map_cons, List.map_nil]
  simp (disch := omega) [move, rightHalf, origin, List.contains, List.elem]
  refine ⟨by omega, ?_, by omega⟩
  intro h
  rw [show m - 2*i = 0 by omega]
  norm_num

lemma diagTop (m : ℤ) :
    emit (north m m 0, [0]) = [(north (m+1) m 1, 1)] := by
  simp only [emit, turns, List.filter_cons, List.filter_nil, north, axis,
    Nat.reduceAdd, Nat.reduceMod, List.map_cons, List.map_nil]
  simp (disch := omega) [move, rightHalf, origin, List.contains, List.elem]

lemma diagBottom (m i : ℤ) (hi : m-2*i = -1) :
    emit (south m m i, [4]) = [(south (m+1) m i, 3)] := by
  simp only [emit, turns, List.filter_cons, List.filter_nil, south, axis,
    Nat.reduceAdd, Nat.reduceMod, List.map_cons, List.map_nil]
  simp (disch := omega) [move, rightHalf, origin, List.contains, List.elem, hi]
  omega

set_option maxHeartbeats 2500000 in
lemma advanceA (k : ℕ) : step (A k) = B k := by
  let m : ℤ := 2*k+5
  have hm : 4 ≤ m := by omega
  unfold step
  rw [← pack (B k) (validB k)]
  apply congrArg gather
  unfold A B
  dsimp only
  rw [row_end (k+2) (fun i => (north m m (2*i+1), [0])),
      row_end (2*k+4) (fun i => (east m m i, [2])),
      row_start (2*k+3) (fun i => (east m m i, [2])),
      row_end (k+3) (fun i => (south m m i, [4])),
      row_start (k+2) (fun i => (south m m i, [4]))]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil]
  rw [single (k+2) (fun i => (north m (m-1) (2*i+1), [1,7])) (fun i => (north m m (2*i+1), [0]))
        (fun i _ => turnN m (2*i+1) hm (by omega)),
      double (2*k+4) (fun i => (upper m (m-1) i, [1])) (fun i => upper m m i) 0 2
        (fun i _ => turnU m i hm (by omega)),
      single (2*k+3) (fun i => (east m (m-1) (i+1), [3,1])) (fun i => (east m m (i+1), [2]))
        (fun i _ => turnE m (i+1) hm),
      double (2*k+3) (fun i => (lower m (m-1) i, [3])) (fun i => lower m m i) 2 4
        (fun i hi => turnL m i hm (by omega)),
      single (k+2) (fun i => (south m (m-1) (i+1), [5,3])) (fun i => (south m m (i+1), [4]))
        (fun i hi => turnS m (i+1) hm (by omega)),
      turnBottom m (k+3) (by omega)]
  simp [hits, north, east, south, upper, lower, List.append_assoc, m]
  ring_nf
  simp

set_option maxHeartbeats 2500000 in
lemma advanceB (k : ℕ) : step (B k) = C k := by
  let m : ℤ := 2*k+5
  have hm : 4 ≤ m := by omega
  unfold step
  rw [← pack (C k) (validC k)]
  apply congrArg gather
  unfold B C
  dsimp only
  rw [show (2*(k:ℤ)+6) = m+1 by omega, add_sub_cancel_right,
      row_end (2*k+5) (fun i => (upper (m+1) m i, [1])),
      row_start (2*k+4) (fun i => (upper (m+1) m i, [1])),
      row_end (2*k+4) (fun i => (lower (m+1) m i, [3])),
      row_start (2*k+3) (fun i => (lower (m+1) m i, [3])),
      row_end (k+3) (fun i => (south m m i, [4]))]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil]
  rw [double (k+2) (fun i => (north m m (2*i+1), [0])) (fun i => north (m+1) m (2*i)) 7 1
        (by
          intro i hi
          rw [diagN m (2*i+1) hm (by omega)]
          simp only [north, Nat.cast_add, Nat.cast_one]
          ring_nf),
      single (2*k+4) (fun i => (upper m m (i+1), [2,0])) (fun i => (upper (m+1) m (i+1), [1]))
        (fun i _ => diagU m (i+1) hm (by omega)),
      double (2*k+4) (fun i => (east m m i, [2])) (fun i => east (m+1) m i) 1 3
        (fun i _ => diagE m i hm),
      single (2*k+3) (fun i => (lower m m (i+1), [4,2])) (fun i => (lower (m+1) m (i+1), [3]))
        (fun i hi => diagL m (i+1) hm (by omega)),
      double (k+2) (fun i => (south m m i, [4])) (fun i => south (m+1) m i) 3 5
        (fun i hi => diagS m i (by omega)),
      diagBottom m ((k+3 : ℕ) : ℤ) (by omega)]
  rw [row_end (k+2) (fun i => (south (m+1) m (i+1), [5,3]))]
  simp [hits, north, east, south, upper, lower, List.append_assoc, m]
  ring_nf

set_option maxHeartbeats 2500000 in
lemma advanceC (k : ℕ) : step (C k) = D k := by
  let m : ℤ := 2*k+6
  have hm : 4 ≤ m := by omega
  unfold step
  rw [← pack (D k) (validD k)]
  apply congrArg gather
  unfold C D
  dsimp only
  rw [row_end (k+2) (fun i => (north m m (2*i+2), [0])),
      row_end (2*k+5) (fun i => (east m m i, [2])),
      row_start (2*k+4) (fun i => (east m m i, [2])),
      row_start (k+3) (fun i => (south m m i, [4]))]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil]
  rw [single (k+2) (fun i => (north m (m-1) (2*i+2), [1,7])) (fun i => (north m m (2*i+2), [0]))
        (fun i _ => turnN m (2*i+2) hm (by omega)),
      double (2*k+5) (fun i => (upper m (m-1) i, [1])) (fun i => upper m m i) 0 2
        (fun i _ => turnU m i hm (by omega)),
      single (2*k+4) (fun i => (east m (m-1) (i+1), [3,1])) (fun i => (east m m (i+1), [2]))
        (fun i _ => turnE m (i+1) hm),
      double (2*k+4) (fun i => (lower m (m-1) i, [3])) (fun i => lower m m i) 2 4
        (fun i hi => turnL m i hm (by omega)),
      single (k+3) (fun i => (south m (m-1) (i+1), [5,3])) (fun i => (south m m (i+1), [4]))
        (fun i hi => turnS m (i+1) hm (by omega)),
      turnTop m hm]
  simp [hits, north, east, south, upper, lower, List.append_assoc, m]
  ring_nf
  simp

set_option maxHeartbeats 2500000 in
lemma advanceD (k : ℕ) : step (D k) = A (k+1) := by
  let m : ℤ := 2*k+6
  have hm : 4 ≤ m := by omega
  unfold step
  rw [← pack (A (k+1)) (validA (k+1))]
  apply congrArg gather
  unfold D A
  dsimp only
  rw [show 2*((↑(k+1 : ℕ)) : ℤ)+5 = m+1 by omega, add_sub_cancel_right,
      show 2*(k+1)+5 = 2*k+7 by omega, show 2*(k+1)+4 = 2*k+6 by omega,
      show 2*(k+1)+3 = 2*k+5 by omega,
      row_start (k+2) (fun i => (north (m+1) m (2*i+1), [1,7])),
      row_end (2*k+6) (fun i => (upper (m+1) m i, [1])),
      row_start (2*k+5) (fun i => (upper (m+1) m i, [1])),
      row_end (2*k+5) (fun i => (lower (m+1) m i, [3])),
      row_start (2*k+4) (fun i => (lower (m+1) m i, [3]))]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil]
  rw [double (k+2) (fun i => (north m m (2*i+2), [0])) (fun i => north (m+1) m (2*i+1)) 7 1
        (by
          intro i hi
          rw [diagN m (2*i+2) hm (by omega)]
          simp only [north, Nat.cast_add, Nat.cast_one]
          ring_nf),
      single (2*k+5) (fun i => (upper m m (i+1), [2,0])) (fun i => (upper (m+1) m (i+1), [1]))
        (fun i _ => diagU m (i+1) hm (by omega)),
      double (2*k+5) (fun i => (east m m i, [2])) (fun i => east (m+1) m i) 1 3
        (fun i _ => diagE m i hm),
      single (2*k+4) (fun i => (lower m m (i+1), [4,2])) (fun i => (lower (m+1) m (i+1), [3]))
        (fun i hi => diagL m (i+1) hm (by omega)),
      double (k+3) (fun i => (south m m i, [4])) (fun i => south (m+1) m i) 3 5
        (fun i hi => diagS m i (by omega)),
      diagTop m]
  simp [hits, north, east, south, upper, lower, List.append_assoc, m]
  ring_nf
  simp

/- 与图中旧八边形阻挡方式的几何对照，供读者核查建模。
   令 t = 1/√2，(X,Y) 为实际中心。上面五段各自在下列一个界上取等号，
   左半边由反射得到，全部中心满足所有的界。
     Y ≤ s+mt， |X|+Y ≤ s+2mt， |X| ≤ s+mt，
     |X|-Y ≤ s+2(m-1)t， -Y ≤ s-1+(m-2)t。
   第 9 轮及以前的中心也全在 m=s=4 的界内。间隔两轮时 m,s 各增一，
   故沿相应法线至少隔开一个单位。相邻两轮若法线方向正好沿该步方向，
   界也增大一个单位。其余情况只需比较同一段上的点，前一轮偏离该段
   所在直线的点在相应线性式上至少少 1。水平和竖直段前后两排间距为 t，
   沿段错开至少 t（底边跨轴的一对横距至少为 1+(1-t)）。斜段前后两排
   的 m 相同，坐标差都是整数且不全为零。因此总有一个接触方向的投影差
   至少为 1，两种画法都不会切入旧轮。中缝处反过来，轴外能越轴的起点
   横坐标只有 t 或 1-t。横向越轴会距镜像中心仅 2t-1，斜向越轴则距离为
   √((2-3t)²+t²)，都会被挡住。这里的几何说明不作为以下归纳的假设。 -/

/- 以上转换决定每一轮的完整前沿，因而也决定每轮的实际增量。 -/
lemma cycle (k : ℕ) : front (4*k+9) = A k := by
  induction k with
  | zero => exact seed
  | succ k ih =>
    rw [show 4*(k+1)+9 = 4*k+9+1+1+1+1 by omega, front, front, front, front,
        ih, advanceA, advanceB, advanceC, advanceD]

lemma increments (k : ℕ) :
    a (4*k+10) = a (4*k+9) + (16*k+34) ∧
    a (4*k+11) = a (4*k+10) + (16*k+38) ∧
    a (4*k+12) = a (4*k+11) + (16*k+41) ∧
    a (4*k+13) = a (4*k+12) + (16*k+45) := by
  have hB : front (4*k+10) = B k := by rw [front, cycle, advanceA]
  have hC : front (4*k+11) = C k := by rw [front, hB, advanceB]
  have hD : front (4*k+12) = D k := by rw [front, hC, advanceC]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [a, cycle, countA]
  · rw [a, hB, countB]
  · rw [a, hC, countC]
  · rw [a, hD, countD]

lemma four (n : ℕ) (hn : 8 < n) : a (n+4) = a n + 16*n + 14 := by
  obtain ⟨k,hk⟩ : ∃ k, n = 4*k+9 ∨ n = 4*k+10 ∨ n = 4*k+11 ∨ n = 4*k+12 :=
    ⟨(n-9)/4, by omega⟩
  have h := increments k
  have h' := increments (k+1)
  simp only [Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.reduceAdd] at h'
  rcases hk with rfl | rfl | rfl | rfl <;> simp only [Nat.add_assoc, Nat.reduceAdd] <;> omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma early :
    a 0 = 0 ∧ a 1 = 1 ∧ a 2 = 3 ∧ a 3 = 7 ∧ a 4 = 14 ∧ a 5 = 25 ∧
    a 6 = 41 ∧ a 7 = 63 ∧ a 8 = 90 := by decide +kernel

lemma later :
    a 10 = 154 ∧ a 11 = 192 ∧ a 12 = 233 ∧ a 13 = 278 ∧ a 14 = 328 := by
  have h := increments 0
  have h' := four 10 (by decide)
  have h0 := initial
  norm_num at h h'
  omega

open Complex

lemma closed (n : ℕ) (hn : 8 < n) :
    (a n : ℂ) = (-4 - I * (-I) ^ n + I * I ^ n - 18 * (n : ℂ) + 8 * (n : ℂ) ^ 2) / 4 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ 12
    · obtain ⟨h10,h11,h12,_⟩ := later
      have hi : I ^ 2 = -1 := I_sq
      interval_cases n <;> simp only [initial, h10, h11, h12]
        <;> norm_num [show I ^ 9 = I by rw [show 9 = 2 * 4 + 1 by decide, pow_succ, pow_mul, hi]; norm_num,
          show I ^ 10 = -1 by rw [show 10 = 2 * 5 by decide, pow_mul, hi]; norm_num,
          show I ^ 11 = -I by rw [show 11 = 2 * 5 + 1 by decide, pow_succ, pow_mul, hi]; norm_num,
          show I ^ 12 = 1 by rw [show 12 = 2 * 6 by decide, pow_mul, hi]; norm_num, neg_pow]
    · obtain ⟨m,rfl⟩ : ∃ m, n = m+4 := ⟨n-4, by omega⟩
      have hi : I ^ 4 = 1 := by rw [show 4 = 2*2 by decide, pow_mul, I_sq]; norm_num
      have hj : (-I) ^ 4 = 1 := by rw [neg_pow, hi]; norm_num
      rw [four m (by omega), pow_add (-I), pow_add I, hj, hi]
      push_cast
      rw [ih m (by omega) (by omega)]
      ring

open PowerSeries

def series : PowerSeries ℤ := mk (fun n => (a n : ℤ))

lemma int_four (n : ℕ) (h : 8 < n) : (a (n+4) : ℤ) = a n + 16*(n:ℤ) + 14 := by
  exact_mod_cast four n h

/- 乘以 X+1 后，分母等于 (X^4-1)(X-1)^2。
   从 15 次起，系数是线性函数的二阶差分。 -/
set_option maxHeartbeats 5000000 in
lemma gf :
    series * ((X - 1) ^ 3 * (X ^ 2 + 1)) =
      -X * (X ^ 12 - 2 * X ^ 10 - X ^ 8 + 2 * X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 * X ^ 2 + 1) := by
  have hne : (X + 1 : PowerSeries ℤ) ≠ 0 := by
    intro h
    have h0 := congrArg (coeff 0) h
    simp at h0
  apply mul_right_cancel₀ hne
  rw [show series * ((X-1)^3 * (X^2+1)) * (X+1) =
        series * X^6 - 2 * (series * X^5) + series * X^4 -
        series * X^2 + 2 * (series * X^1) - series by ring,
      show -X * (X^12 - 2*X^10 - X^8 + 2*X^6 + 2*X^5 + 2*X^4 + X^3 + 2*X^2 + 1) * (X+1 : PowerSeries ℤ) =
        -X^14 - X^13 + 2*X^12 + 2*X^11 + X^10 + X^9 - 2*X^8 - 4*X^7 -
        4*X^6 - 3*X^5 - 3*X^4 - 2*X^3 - X^2 - X^1 by ring]
  ext n
  simp only [show (4 : PowerSeries ℤ) = 2+2 by norm_num,
    show (3 : PowerSeries ℤ) = 2+1 by norm_num, add_mul, one_mul, two_mul,
    map_neg, map_add, map_sub, coeff_mul_X_pow', coeff_X_pow, series, coeff_mk]
  by_cases h : n ≤ 14
  · obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := early
    obtain ⟨h10,h11,h12,h13,h14⟩ := later
    interval_cases n <;> norm_num [h0,h1,h2,h3,h4,h5,h6,h7,h8,initial,h10,h11,h12,h13,h14]
  · simp (disch := omega) only [if_pos, if_neg]
    have e₀ := int_four (n-6) (by omega)
    have e₁ := int_four (n-5) (by omega)
    have e₂ := int_four (n-4) (by omega)
    rw [show n-6+4 = n-2 by omega] at e₀
    rw [show n-5+4 = n-1 by omega] at e₁
    rw [show n-4+4 = n by omega] at e₂
    omega

end Octagon

theorem OMA.solution : type_of% @OMA.S_oeis_a253895_c2.main :=
  ⟨Octagon.closed, Octagon.gf⟩

