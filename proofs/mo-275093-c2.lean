import OMAStatements.S_mo_275093_c2

open OMA.S_mo_275093_c2 Matrix Finset

namespace SignedWalks

variable {V : Type} {G : SimpleGraph V}

private theorem sign_cases (s : Signing G) {u v : V} (w : G.Walk u v) :
    walkSign s w = 1 ∨ walkSign s w = -1 := by
  induction w with
  | nil => exact .inl rfl
  | cons h w ih =>
    rcases s.onEdge _ _ h with he | he <;> rcases ih with hw | hw <;>
      simp [walkSign, he, hw]

private theorem entry_symm (s : Signing G) (u v : V) : s.mat v u = s.mat u v :=
  congrArg (fun A : Matrix V V ℤ => A u v) s.symm

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- 按第一步分拆游走，并保留这一步的符号因子。 -/
private theorem signed_walk_sum (s : Signing G) (k : ℕ) (u v : V) :
    (s.mat ^ k) u v = ∑ w ∈ G.finsetWalkLength k u v, walkSign s w := by
  induction k generalizing u with
  | zero =>
    obtain rfl | h := eq_or_ne u v <;>
      simp [SimpleGraph.finsetWalkLength, walkSign, *]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply, SimpleGraph.finsetWalkLength, Finset.sum_biUnion]
    · calc
        _ = ∑ w ∈ G.neighborFinset u, s.mat u w * (s.mat ^ k) w v := by
          rw [G.neighborFinset_eq_filter, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro w _
          by_cases h : G.Adj u w
          · simp [h]
          · simp [h, s.offEdge u w h]
        _ = ∑ w : G.neighborSet u, s.mat u w * (s.mat ^ k) w v := by
          rw [G.neighborFinset_def]
          exact Finset.sum_toFinset_eq_subtype (G.Adj u) (fun w => s.mat u w * (s.mat ^ k) w v)
        _ = _ := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [ih, Finset.mul_sum, Finset.sum_map]
          rfl
    · rintro ⟨x, hx⟩ - ⟨y, hy⟩ - hxy
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp hq
      obtain ⟨px, _, rfl⟩ := Finset.mem_map.mp hp
      obtain ⟨py, _, he⟩ := Finset.mem_map.mp hq
      cases he
      exact hxy rfl

private theorem excess_eq_trace (s : Signing G) (k : ℕ) :
    excess s k = (s.mat ^ k).trace := by
  simp only [excess, signCount, Nat.cast_sum, Matrix.trace, Matrix.diag_apply,
    signed_walk_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_boole, ← Finset.sum_boole, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rcases sign_cases s w with h | h <;> norm_num [h]

private theorem square_diag (s : Signing G) (u : V) :
    (s.mat ^ 2) u u = G.degree u := by
  rw [pow_two, Matrix.mul_apply, ← G.card_neighborFinset_eq_degree,
    G.neighborFinset_eq_filter, ← Finset.sum_boole]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [entry_symm s u w]
  by_cases h : G.Adj u w
  · rcases s.onEdge u w h with he | he <;> simp [he, h]
  · simp [h, s.offEdge u w h]

private theorem trace_two (s : Signing G) {d : ℕ} (hd : G.IsRegularOfDegree d) :
    (s.mat ^ 2).trace = Fintype.card V * (d : ℤ) := by
  simp [Matrix.trace, square_diag, hd.degree_eq]

private theorem negative_two (s : Signing G) : signCount s 2 (-1) = 0 := by
  unfold signCount
  apply Finset.sum_eq_zero
  intro v _
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨hlen, hneg⟩ := Finset.mem_filter.mp hw
  rw [SimpleGraph.mem_finsetWalkLength_iff] at hlen
  cases w with
  | nil => simp at hlen
  | cons h w =>
    cases w with
    | nil => simp at hlen
    | cons h' w =>
      cases w with
      | nil =>
        simp only [walkSign, mul_one] at hneg
        rw [entry_symm s _ _] at hneg
        exact (mul_self_nonneg _).not_gt (show _ < (0 : ℤ) from hneg.trans_lt (by decide))
      | cons => simp at hlen

omit [DecidableEq V] in
private theorem trace_square_nonneg (B : Matrix V V ℤ) (hb : Bᵀ = B) :
    0 ≤ (B * B).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_
  have h : B v u = B u v := congrArg (fun M : Matrix V V ℤ => M u v) hb
  rw [h]
  exact mul_self_nonneg _

/-- 令 aₖ 为 2k 次幂的迹。aₖ₊₂ − 2d aₖ₊₁ + d² aₖ 是平方和。 -/
private theorem moment_step (s : Signing G) {d : ℕ} (hd : G.IsRegularOfDegree d) (k : ℕ) :
    (d : ℤ) * (s.mat ^ (2 * k)).trace ≤ (s.mat ^ (2 * (k + 1))).trace := by
  induction k with
  | zero => simp [trace_two s hd, mul_comm]
  | succ k ih =>
    have h := trace_square_nonneg (s.mat ^ (k + 2) - (d : ℤ) • s.mat ^ k)
      (by simp only [transpose_sub, transpose_pow, transpose_smul, s.symm])
    simp only [sub_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul, ← pow_add,
      trace_sub, trace_smul, smul_eq_mul] at h
    rw [show k + 2 + (k + 2) = 2 * (k + 1 + 1) by omega,
        show k + 2 + k = 2 * (k + 1) by omega,
        show k + (k + 2) = 2 * (k + 1) by omega, ← two_mul k] at h
    linarith only [h, mul_le_mul_of_nonneg_left ih (Int.natCast_nonneg d)]

private theorem even_lower (s : Signing G) {d : ℕ} (hd : G.IsRegularOfDegree d) (k : ℕ) :
    Fintype.card V * (d : ℤ) ^ k ≤ excess s (2 * k) := by
  rw [excess_eq_trace]
  induction k with
  | zero => simp
  | succ k ih =>
    apply le_trans _ (moment_step s hd k)
    rw [pow_succ, ← mul_assoc, mul_comm _ (d : ℤ)]
    exact mul_le_mul_of_nonneg_left ih (Int.natCast_nonneg d)

private theorem no_walk (s : Signing G) (h : G = ⊥) {k : ℕ} (hk : 0 < k) (a : ℤ) :
    signCount s k a = 0 := by
  refine Finset.sum_eq_zero fun v _ => Finset.card_eq_zero.mpr ?_
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  have hlen := SimpleGraph.mem_finsetWalkLength_iff.mp (Finset.mem_filter.mp hw).1
  cases w with
  | nil => exact hk.ne hlen
  | cons he => exact SimpleGraph.eq_bot_iff_forall_not_adj.mp h _ _ he

private theorem positive_two (s : Signing G) (h : G ≠ ⊥) : 0 < signCount s 2 1 := by
  obtain ⟨u, v, huv⟩ := SimpleGraph.ne_bot_iff_exists_adj.mp h
  have hp : 0 < G.degree u := (G.degree_pos_iff_exists_adj u).mpr ⟨v, huv⟩
  have he : 0 < excess s 2 := by
    rw [excess_eq_trace, Matrix.trace]
    refine Finset.sum_pos' (fun i _ => ?_) ⟨u, Finset.mem_univ _, ?_⟩
    · rw [Matrix.diag_apply, square_diag]
      positivity
    · rw [Matrix.diag_apply, square_diag]
      exact_mod_cast hp
  simpa [excess, negative_two] using he

private theorem exact_iff (s : Signing G) : horriblyImbalanced s ↔ G = ⊥ := by
  constructor
  · intro h
    by_contra hn
    have hpos := positive_two s hn
    rw [h 2 (by decide), negative_two] at hpos
    exact lt_irrefl _ hpos
  · intro h k hk
    rw [no_walk s h hk, no_walk s h hk]

private theorem error_iff (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) :
    (∃ s : Signing G, withinError s ε) ↔ G = ⊥ ∨ 1 ≤ ε := by
  constructor
  · rintro ⟨s, hs⟩
    refine or_iff_not_imp_left.mpr fun hn => ?_
    have he := hs 2 (by decide)
    have hpos : 0 < (signCount s 2 1 : ℝ) := by exact_mod_cast positive_two s hn
    simp only [excess, negative_two, Nat.cast_zero, sub_zero, Int.cast_natCast,
      add_zero, abs_of_pos hpos] at he
    exact le_of_mul_le_mul_right (by simpa only [one_mul] using he) hpos
  · intro h
    let s : Signing G := {
      mat := G.adjMatrix ℤ
      symm := G.transpose_adjMatrix
      onEdge := fun u v h => Or.inl (by simp [h])
      offEdge := fun u v h => by simp [h] }
    refine ⟨s, fun k hk => ?_⟩
    rcases h with hG | hε
    · simp [excess, no_walk s hG hk]
    unfold excess
    push_cast
    apply le_trans _ (le_mul_of_one_le_left (by positivity) hε)
    exact abs_sub_le_iff.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) (signCount s k (-1))],
      by linarith [Nat.cast_nonneg (α := ℝ) (signCount s k 1)]⟩

/-- 在无序顶点对上独立选符号，非边上的取值不影响签名。 -/
private def randomSigning (H : SimpleGraph V) [DecidableRel H.Adj]
    (r : Sym2 V → Bool) : Signing H where
  mat := Matrix.of fun i j => H.adjMatrix ℤ i j * (if r s(i, j) then 1 else -1)
  symm := by
    ext i j
    simp only [transpose_apply, of_apply, SimpleGraph.adjMatrix_apply]
    simp only [@SimpleGraph.adj_comm _ H j i, @Sym2.eq_swap _ j i]
  onEdge := by
    intro i j hij
    cases h : r s(i, j) <;> simp [hij, h]
  offEdge := by
    intro i j hij
    simp [hij]

private def toggle (e : Sym2 V) : Equiv.Perm (Sym2 V → Bool) :=
  let f := fun (r : Sym2 V → Bool) (a : Sym2 V) => if a = e then !(r a) else r a
  have h : Function.Involutive f := by
    intro r
    funext a
    by_cases ha : a = e <;> simp [f, ha]
  ⟨f, f, h, h⟩

/-- 两条长度为 2 的游走有相同的起点和终点。若起终点不同且中间点不同，
翻转第一条游走的首边会使两条游走的符号乘积变号。 -/
private theorem cancel_cross (H : SimpleGraph V) [DecidableRel H.Adj]
    {u v x y : V} (huv : u ≠ v) (hxy : x ≠ y) :
    ∑ r : Sym2 V → Bool,
      ((randomSigning H r).mat u x * (randomSigning H r).mat x v) *
      ((randomSigning H r).mat u y * (randomSigning H r).mat y v) = 0 := by
  let f := fun r : Sym2 V → Bool =>
      ((randomSigning H r).mat u x * (randomSigning H r).mat x v) *
      ((randomSigning H r).mat u y * (randomSigning H r).mat y v)
  by_cases hux : H.Adj u x
  · have h1 : s(x, v) ≠ s(u, x) := by
      rw [Ne, Sym2.eq_iff]
      grind
    have h2 : s(u, y) ≠ s(u, x) := by
      rw [Ne, Sym2.eq_iff]
      grind
    by_cases huy : H.Adj u y
    · have h3 : s(y, v) ≠ s(u, x) := by
        have := huy.ne
        rw [Ne, Sym2.eq_iff]
        grind
      have hflip (r : Sym2 V → Bool) : f (toggle s(u, x) r) = -f r := by
        simp only [f, randomSigning, of_apply, toggle, Equiv.coe_fn_mk, if_true,
          if_neg h1, if_neg h2, if_neg h3]
        have hneg (b : Bool) : (if !b then (1 : ℤ) else -1) = -(if b then 1 else -1) := by
          cases b <;> decide
        simp only [hneg, mul_neg, neg_mul]
      have hh := Equiv.sum_comp (toggle s(u, x)) f
      simp_rw [hflip, Finset.sum_neg_distrib] at hh
      change ∑ r, f r = 0
      omega
    · simp [fun r => (randomSigning H r).offEdge u y huy]
  · simp [fun r => (randomSigning H r).offEdge u x hux]

private theorem sum_of_squares {ι κ : Type} [Fintype ι] [Fintype κ] (f : ι → κ → ℤ)
    (h : ∀ x y, x ≠ y → ∑ r, f r x * f r y = 0) :
    ∑ r, (∑ x, f r x) ^ 2 = ∑ r, ∑ x, (f r x) ^ 2 := by
  classical
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun r x => f r x * f r x)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_eq_single_of_mem x (Finset.mem_univ _) (fun y _ hy => h y x hy)

omit [Fintype V] [DecidableEq V] in
private theorem entry_sq (s : Signing G) (i j : V) :
    s.mat i j ^ 2 = G.adjMatrix ℤ i j := by
  by_cases h : G.Adj i j
  · rcases s.onEdge i j h with he | he <;> simp [he, h]
  · simp [h, s.offEdge i j h]

private theorem mean_two_sq {u v : V} (huv : u ≠ v) :
    ∑ r : Sym2 V → Bool, (((randomSigning G r).mat ^ 2) u v) ^ 2 =
      ∑ _r : Sym2 V → Bool, (G.adjMatrix ℤ ^ 2) u v := by
  simp only [pow_two (randomSigning G _).mat, pow_two (G.adjMatrix ℤ), Matrix.mul_apply]
  rw [sum_of_squares (fun r x => (randomSigning G r).mat u x * (randomSigning G r).mat x v)
    (fun _ _ h => cancel_cross G huv h)]
  simp only [mul_pow, entry_sq]

omit [DecidableEq V] in
private theorem adj_row (H : SimpleGraph V) [DecidableRel H.Adj] (i : V) :
    ∑ j, H.adjMatrix ℤ i j = H.degree i := by
  simp only [SimpleGraph.adjMatrix_apply, Finset.sum_boole, ← H.neighborFinset_eq_filter,
    H.card_neighborFinset_eq_degree]

private theorem adj_row_two {d : ℕ} (hd : G.IsRegularOfDegree d) (i : V) :
    ∑ j, (G.adjMatrix ℤ ^ 2) i j = (d : ℤ) ^ 2 := by
  simp only [pow_two, Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, adj_row, hd.degree_eq, ← Finset.sum_mul]

omit [DecidableRel G.Adj] in
private theorem pow_symm (s : Signing G) (k : ℕ) (u v : V) :
    (s.mat ^ k) v u = (s.mat ^ k) u v :=
  congrArg (fun M : Matrix V V ℤ => M u v) (show (s.mat ^ k)ᵀ = s.mat ^ k by
    rw [transpose_pow, s.symm])

omit [DecidableRel G.Adj] in
private theorem even_trace (s : Signing G) (k : ℕ) :
    (s.mat ^ (2 * k)).trace = ∑ i, ∑ j, ((s.mat ^ k) i j) ^ 2 := by
  rw [two_mul, pow_add]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [pow_symm s k i j, pow_two]

private theorem mean_row {d : ℕ} (hd : G.IsRegularOfDegree d) (i : V) :
    ∑ r : Sym2 V → Bool, ∑ j, (((randomSigning G r).mat ^ 2) i j) ^ 2 =
      ∑ _r : Sym2 V → Bool, (d : ℤ) * (2 * d - 1) := by
  calc
    _ = ∑ r : Sym2 V → Bool, ∑ j, ((G.adjMatrix ℤ ^ 2) i j +
        if i = j then (d : ℤ) ^ 2 - d else 0) := by
      rw [Finset.sum_comm, Finset.sum_comm (s := (univ : Finset (Sym2 V → Bool)))]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i = j
      · subst j
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [square_diag, pow_two (G.adjMatrix ℤ), G.adjMatrix_mul_self_apply_self, hd i, if_pos rfl]
        ring
      · simp only [if_neg h, add_zero]
        exact mean_two_sq h
    _ = _ := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_add_distrib, adj_row_two hd]
      simp
      ring

/-- 选取一个签名，使其四次幂的迹不超过所有签名的平均值。 -/
private theorem small_fourth {d : ℕ} (hd : G.IsRegularOfDegree d) :
    ∃ s : Signing G, (s.mat ^ 4).trace ≤ Fintype.card V * (d : ℤ) * (2 * d - 1) := by
  have h : (∑ r : Sym2 V → Bool, ((randomSigning G r).mat ^ 4).trace) =
      ∑ _r : Sym2 V → Bool, Fintype.card V * (d : ℤ) * (2 * d - 1) := by
    simp_rw [show (4 : ℕ) = 2 * 2 by decide, even_trace]
    rw [Finset.sum_comm]
    simp_rw [mean_row hd]
    rw [Finset.sum_comm]
    simp [mul_assoc]
  obtain ⟨r, _, hr⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty h.le
  exact ⟨randomSigning G r, hr⟩

omit [DecidableEq V] in
private theorem trace_cs (A B : Matrix V V ℤ) (ha : Aᵀ = A) (hb : Bᵀ = B) :
    (A * B).trace ^ 2 ≤ (A * A).trace * (B * B).trace := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ
    (fun p : V × V => A p.1 p.2) (fun p : V × V => B p.1 p.2)
  have key (M N : Matrix V V ℤ) (hn : Nᵀ = N) :
      (M * N).trace = ∑ p : V × V, M p.1 p.2 * N p.1 p.2 := by
    rw [Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show N j i = N i j from congrArg (fun P : Matrix V V ℤ => P i j) hn]
  rw [key A B hb, key A A ha, key B B hb]
  simpa only [pow_two] using h

omit [DecidableRel G.Adj] in
private theorem moment_cs (s : Signing G) (a b : ℕ) :
    (s.mat ^ (a + b)).trace ^ 2 ≤
      (s.mat ^ (2 * a)).trace * (s.mat ^ (2 * b)).trace := by
  rw [two_mul a, two_mul b, pow_add, pow_add, pow_add]
  exact trace_cs _ _ (by rw [transpose_pow, s.symm]) (by rw [transpose_pow, s.symm])

omit [DecidableRel G.Adj] in
private theorem moment_nonneg (s : Signing G) (k : ℕ) :
    0 ≤ (s.mat ^ (2 * k)).trace := by
  rw [even_trace]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- 图无自环，所以计算三次幂的迹时，可以先从平方矩阵中减去对角部分，
再应用 Cauchy–Schwarz。 -/
private theorem third_bound (s : Signing G) {d : ℕ} (hd : G.IsRegularOfDegree d)
    (h4 : (s.mat ^ 4).trace ≤ Fintype.card V * (d : ℤ) * (2 * d - 1)) :
    excess s 3 ^ 2 ≤ (Fintype.card V * (d : ℤ)) ^ 2 * (d - 1 : ℤ) := by
  have h0 : s.mat.trace = 0 := by
    exact Finset.sum_eq_zero (fun i _ => s.offEdge i i (G.loopless.irrefl i))
  have h := trace_cs s.mat (s.mat ^ 2 - (d : ℤ) • (1 : Matrix V V ℤ)) s.symm
    (by rw [transpose_sub, transpose_pow, transpose_smul, transpose_one, s.symm])
  simp only [sub_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul, one_mul, mul_one] at h
  simp only [← pow_add s.mat, ← pow_two s.mat, ← pow_succ' s.mat, Nat.reduceAdd, trace_sub,
    trace_smul, trace_one, smul_eq_mul, h0, mul_zero, sub_zero, trace_two s hd] at h
  rw [excess_eq_trace]
  have hn := mul_le_mul_of_nonneg_left h4 (show 0 ≤ (Fintype.card V : ℤ) * d by positivity)
  linarith only [h, hn]

omit [DecidableEq V] in
private theorem adj_col {d : ℕ} (hd : G.IsRegularOfDegree d) (j : V) :
    ∑ i, G.adjMatrix ℤ i j = (d : ℤ) := by
  have h : (G.adjMatrix ℤ)ᵀ = G.adjMatrix ℤ := G.transpose_adjMatrix
  calc
    _ = ∑ i, (G.adjMatrix ℤ)ᵀ j i := rfl
    _ = _ := by rw [h, adj_row, hd j]

omit [DecidableEq V] in
/-- 左乘带符号邻接矩阵后，每列的 Euclidean 范数平方至多变为原来的 d² 倍。 -/
private theorem column_step (s : Signing G) {d : ℕ} (hd : G.IsRegularOfDegree d)
    (B : Matrix V V ℤ) (j : V) :
    ∑ i, ((s.mat * B) i j) ^ 2 ≤ (d : ℤ) ^ 2 * ∑ i, (B i j) ^ 2 := by
  calc
    _ ≤ ∑ i, (d : ℤ) * ∑ w, G.adjMatrix ℤ i w * (B w j) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Matrix.mul_apply, ← hd i, ← adj_row G i]
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      · intro w _
        rw [← entry_sq s]
        exact sq_nonneg _
      · intro w _
        rw [← entry_sq s]
        exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
      · intro w _
        rw [mul_pow, entry_sq s]
        by_cases h : G.Adj i w <;> simp [h]
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [← Finset.sum_mul, adj_col hd, ← Finset.mul_sum, pow_two, mul_assoc]

private theorem even_upper_step (s : Signing G) {d : ℕ} (hd : G.IsRegularOfDegree d)
    (k : ℕ) :
    (s.mat ^ (2 * (k + 1))).trace ≤ (d : ℤ) ^ 2 * (s.mat ^ (2 * k)).trace := by
  rw [even_trace, even_trace, pow_succ', Finset.sum_comm, Finset.sum_comm
    (f := fun i j => ((s.mat ^ k) i j) ^ 2), Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => column_step s hd (s.mat ^ k) j

omit [DecidableRel G.Adj] in
/-- 矩阵各项的平方和具有次乘性。 -/
private theorem moment_product (s : Signing G) (a b : ℕ) :
    (s.mat ^ (2 * (a + b))).trace ≤
      (s.mat ^ (2 * a)).trace * (s.mat ^ (2 * b)).trace := by
  rw [even_trace, even_trace, even_trace, pow_add]
  calc
    _ ≤ ∑ i, ∑ j, (∑ l, ((s.mat ^ a) i l) ^ 2) * ∑ l, ((s.mat ^ b) l j) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [Matrix.mul_apply]
      exact Finset.sum_mul_sq_le_sq_mul_sq univ _ _
    _ = _ := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
      rw [Finset.sum_comm (f := fun j l => ((s.mat ^ b) l j) ^ 2)]

omit [DecidableRel G.Adj] in
private theorem fourth_step (s : Signing G) {K : ℤ} (h4 : (s.mat ^ 4).trace ≤ K) (a : ℕ) :
    (s.mat ^ (2 * (a + 1))).trace ^ 2 ≤ (s.mat ^ (2 * a)).trace ^ 2 * K := by
  have h := moment_cs s a (a + 2)
  rw [show a + (a + 2) = 2 * (a + 1) by omega] at h
  calc
    _ ≤ _ := h
    _ ≤ (s.mat ^ (2 * a)).trace * ((s.mat ^ (2 * a)).trace * K) := by
      apply mul_le_mul_of_nonneg_left _ (moment_nonneg s a)
      exact le_trans (moment_product s a 2) (mul_le_mul_of_nonneg_left h4 (moment_nonneg s a))
    _ = _ := by ring

private theorem tail_bound (s : Signing G) {d : ℕ} (hd : G.IsRegularOfDegree d)
    {K : ℤ} (h4 : (s.mat ^ 4).trace ≤ K) (k : ℕ) :
    |excess s (k + 4)| ≤ K * (d : ℤ) ^ k ∧ excess s (k + 4) ^ 4 ≤ K ^ (k + 4) := by
  have hp : 0 ≤ K := (moment_nonneg s 2).trans h4
  have h : (s.mat ^ (2 * (k + 2))).trace ≤ K * (d : ℤ) ^ (2 * k) ∧
      (s.mat ^ (2 * (k + 2))).trace ^ 2 ≤ K ^ (k + 2) := by
    induction k with
    | zero =>
      exact ⟨by simpa using h4, pow_le_pow_left₀ (moment_nonneg s 2) h4 2⟩
    | succ k ih =>
      constructor
      · apply le_trans (even_upper_step s hd (k + 2))
        calc
          _ ≤ (d : ℤ) ^ 2 * (K * (d : ℤ) ^ (2 * k)) :=
            mul_le_mul_of_nonneg_left ih.1 (sq_nonneg _)
          _ = _ := by rw [Nat.mul_succ, pow_add]; ring
      · apply le_trans (fourth_step s h4 (k + 2))
        rw [show k + 1 + 2 = k + 2 + 1 by omega, pow_succ K (k + 2)]
        exact mul_le_mul_of_nonneg_right ih.2 hp
  have hc := moment_cs s (k + 2) 2
  have h2 : (s.mat ^ (k + 4)).trace ^ 2 ≤ (s.mat ^ (2 * (k + 2))).trace * K :=
    hc.trans (mul_le_mul_of_nonneg_left h4 (moment_nonneg s (k + 2)))
  rw [excess_eq_trace]
  constructor
  · have hle : (s.mat ^ (k + 4)).trace ^ 2 ≤ (K * (d : ℤ) ^ k) ^ 2 := by
      apply h2.trans
      apply (mul_le_mul_of_nonneg_right h.1 hp).trans
      exact le_of_eq (by ring)
    simpa only [abs_of_nonneg (show 0 ≤ K * (d : ℤ) ^ k by positivity)] using sq_le_sq.mp hle
  · calc
      _ = ((s.mat ^ (k + 4)).trace ^ 2) ^ 2 := by rw [← pow_mul]
      _ ≤ ((s.mat ^ (2 * (k + 2))).trace * K) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h2 2
      _ ≤ K ^ (k + 2) * K ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right h.2 (sq_nonneg _)
      _ = _ := by rw [← pow_add]

/-- 复制带符号的超立方体，将一个副本的边全部反号，再连接对应顶点。
所得分块矩阵的平方中，两个非对角块都等于零。 -/
private theorem cube_matrix (d : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : Matrix W W ℤ),
      Fintype.card W = 2 ^ d ∧ Aᵀ = A ∧ (∀ i, A i i = 0) ∧
      (∀ i j, A i j = 0 ∨ A i j = 1 ∨ A i j = -1) ∧
      A * A = (d : ℤ) • (1 : Matrix W W ℤ) := by
  induction d with
  | zero =>
    refine ⟨Unit, inferInstance, inferInstance, 0, ?_⟩
    simp
  | succ d ih =>
    obtain ⟨W, f, e, A, hcard, hsym, hdiag, hentry, hsq⟩ := ih
    refine ⟨W ⊕ W, inferInstance, inferInstance, fromBlocks A 1 1 (-A), ?_, ?_, ?_, ?_, ?_⟩
    · rw [Fintype.card_sum, hcard, pow_succ, mul_two]
    · simp [fromBlocks_transpose, hsym]
    · rintro (i | i) <;> simp [hdiag]
    · rintro (i | i) (j | j)
      · exact hentry i j
      · by_cases hij : i = j <;> simp [hij]
      · by_cases hij : i = j <;> simp [hij]
      · rcases hentry i j with h | h | h <;> simp [h]
    · calc
        _ = ((d + 1 : ℕ) : ℤ) •
            fromBlocks (1 : Matrix W W ℤ) 0 0 (1 : Matrix W W ℤ) := by
          rw [fromBlocks_smul]
          simp [fromBlocks_multiply, hsq, add_smul, add_comm]
        _ = _ := by rw [fromBlocks_one]

private theorem attain (d : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
        (H : SimpleGraph W) (_ : DecidableRel H.Adj) (s : Signing H),
      Fintype.card W = 2 ^ d ∧ H.IsRegularOfDegree d ∧
      ∀ k : ℕ, excess s (2 * k) = Fintype.card W * (d : ℤ) ^ k ∧
        excess s (2 * k + 1) = 0 := by
  obtain ⟨W, f, e, A, hcard, hsym, hdiag, hentry, hsq⟩ := cube_matrix d
  let H : SimpleGraph W := {
    Adj := fun i j => A i j ≠ 0
    symm := ⟨fun i j hij => by
      have h : A j i = A i j := congrArg (fun M : Matrix W W ℤ => M i j) hsym
      exact h.symm ▸ hij⟩
    loopless := ⟨fun i hi => hi (hdiag i)⟩ }
  let : DecidableRel H.Adj := fun i j => inferInstanceAs (Decidable (A i j ≠ 0))
  let s : Signing H := {
    mat := A
    symm := hsym
    onEdge := fun i j h => (hentry i j).resolve_left h
    offEdge := fun _ _ h => not_not.mp h }
  refine ⟨W, f, e, H, inferInstance, s, hcard, ?_, ?_⟩
  · intro i
    have h := square_diag s i
    change (A ^ 2) i i = (H.degree i : ℤ) at h
    rw [pow_two, hsq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
    exact_mod_cast h.symm
  · intro k
    have heven : s.mat ^ (2 * k) = (d : ℤ) ^ k • (1 : Matrix W W ℤ) := by
      change A ^ (2 * k) = _
      rw [pow_mul, pow_two, hsq, smul_pow, one_pow]
    have hzero : s.mat.trace = 0 := by
      change A.trace = 0
      simp [Matrix.trace, hdiag]
    rw [excess_eq_trace, excess_eq_trace, pow_succ, heven, Matrix.smul_mul, one_mul,
      trace_smul, trace_smul, trace_one, hzero, smul_zero, smul_eq_mul, mul_comm]
    exact ⟨rfl, rfl⟩

end SignedWalks

open SignedWalks in
theorem OMA.solution : type_of% @OMA.S_mo_275093_c2.main := by
  refine ⟨?_, attain⟩
  intro V f e G dec
  refine ⟨exact_iff, error_iff G, ?_⟩
  intro d hd
  obtain ⟨t, ht⟩ := small_fourth hd
  refine ⟨fun s => ⟨?_, ?_, even_lower s hd⟩, t, third_bound t hd ht, tail_bound t hd ht⟩
  · rw [excess_eq_trace, pow_one]
    exact Finset.sum_eq_zero (fun i _ => s.offEdge i i (G.loopless.irrefl i))
  · rw [excess_eq_trace, trace_two s hd]
