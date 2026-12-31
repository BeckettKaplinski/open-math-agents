import OMAStatements.S_arxiv_2207_11200_c2

open OMA.S_arxiv_2207_11200_c2 Finset

namespace CircuitProof

/-! 在均匀区域，单条对角线只需记录左边电阻 L 与其余两边的共同电阻 B。
两条等臂为 x = LB/(L+2B)，第三臂的两倍为 B-x。 -/

abbrev Profile := ℕ → ℚ × ℚ

def arm (g : Profile) (i : ℕ) : ℚ :=
  (g i).1 * (g i).2 / ((g i).1 + 2 * (g i).2)

def twiceThird (g : Profile) (i : ℕ) : ℚ := (g i).2 - arm g i

def reduceRow (g : Profile) : Profile
  | 0 => (2 * arm g 0, twiceThird g 0 + arm g 1)
  | i + 1 => (2 * arm g (i+1) + 2 * arm g (i+1) ^ 2 / twiceThird g i,
              twiceThird g (i+1) + arm g (i+2))

def circuit : ℕ → Profile
  | 0 => fun _ => (1, 1)
  | s + 1 => reduceRow (circuit s)

def Positive (g : Profile) : Prop := ∀ i, 0 < (g i).1 ∧ 0 < (g i).2

variable {g : Profile}

lemma axPos (h : Positive g) (i : ℕ) : 0 < arm g i := by
  have ⟨hl,hb⟩ := h i
  unfold arm
  positivity

lemma gapPos (h : Positive g) (i : ℕ) : 0 < twiceThird g i := by
  have ⟨hl,hb⟩ := h i
  unfold twiceThird arm
  rw [sub_pos, div_lt_iff₀ (by positivity)]
  nlinarith [sq_pos_of_pos hb]

lemma rowPos (h : Positive g) : Positive (reduceRow g) := by
  intro i
  cases i with
  | zero =>
    exact ⟨mul_pos (by norm_num) (axPos h 0), add_pos (gapPos h 0) (axPos h 1)⟩
  | succ i =>
    have h₁ := axPos h (i+1)
    have h₂ := gapPos h i
    refine ⟨?_, add_pos (gapPos h (i+1)) (axPos h (i+2))⟩
    rw [reduceRow]
    dsimp
    positivity

lemma circuitPos (s : ℕ) : Positive (circuit s) := by
  induction s with
  | zero => intro i; exact ⟨by norm_num [circuit], by norm_num [circuit]⟩
  | succ s hs => exact rowPos hs

def isoTri (g : Profile) (i : ℕ) : Triangle :=
  ⟨(g i).1, (g i).2, (g i).2⟩

lemma top_eq (g : Profile) (i : ℕ) : topArm (isoTri g i) = arm g i := by
  simp only [topArm, isoTri, arm, two_mul, add_assoc]

lemma left_eq (g : Profile) (i : ℕ) : leftArm (isoTri g i) = arm g i :=
  top_eq g i

lemma right_eq (hp : Positive g) (i : ℕ) :
    rightArm (isoTri g i) = twiceThird g i / 2 := by
  obtain ⟨hl,hb⟩ := hp i
  simp only [rightArm, isoTri, twiceThird, arm, add_assoc, ← two_mul]
  field_simp
  ring

lemma left_link (g : Profile) (i : ℕ) :
    link i (arm g i) (arm g i) (twiceThird g (i-1) / 2) = (reduceRow g i).1 := by
  cases i <;> simp [link, reduceRow] <;> ring

lemma rowB (g : Profile) (i : ℕ) :
    (reduceRow g i).2 = twiceThird g i + arm g (i+1) := by
  cases i <;> rfl

lemma other_link (hp : Positive g) (i r : ℕ) (hr : 0 < r) :
    link r (twiceThird g i / 2) (arm g (i+1)) (arm g (i+1)) = (reduceRow g i).2 := by
  rw [link, if_neg (Nat.ne_of_gt hr), rowB, mul_div_cancel_right₀ _ (axPos hp (i+1)).ne']
  ring

/-- 离右边和底边都至少 s 格时，约化 s 次所得三角形只依赖于左边距离 i。
归纳中显式追踪原网格的六个三角形。 -/
lemma uniform (s i k h : ℕ) (hk : s ≤ k) (hh : s ≤ h) :
    grid s i k h = isoTri (circuit s) i := by
  induction s generalizing i k h with
  | zero => rfl
  | succ s ih =>
    have hp := circuitPos s
    simp only [grid, contract,
      ih i k (h+1) (by omega) (by omega),
      ih i (k+1) h (by omega) (by omega),
      ih (i+1) k h (by omega) (by omega),
      ih (i-1) (k+1) (h+1) (by omega) (by omega),
      ih (i+1) (k-1) (h+1) (by omega) (by omega),
      ih (i+1) (k+1) (h-1) (by omega) (by omega),
      top_eq, left_eq, right_eq hp, left_link,
      other_link hp i k (by omega), other_link hp i h (by omega)]
    rfl

lemma diagonal_eq (s : ℕ) : leftDiagonal (s+1) = (circuit (s+1) 0).1 := by
  cases s with
  | zero => norm_num [leftDiagonal, grid, contract, link, leftArm, topArm, circuit, reduceRow, arm]
  | succ s =>
    unfold leftDiagonal
    rw [uniform _ _ _ _ (by omega) (by omega)]
    rfl

/-! 对角线 i 上的等臂占公共边阻的比例记为 a。其与相邻对角线
耦合的系数记为 b。u 是先后使用 a、b 两次加权后留在原位置的系数。
下面三条代数关系说明约化一轮后这些权重如何变化。 -/

def a (g : Profile) (i : ℕ) : ℚ := arm g i / (g i).2
def b (g : Profile) (i : ℕ) : ℚ := arm g (i+1) / ((g i).2 + arm g (i+1))
def u (g : Profile) (i : ℕ) : ℚ :=
  (reduceRow g i).2 / ((g i).2 + arm g (i+1))

lemma u_eq (h : Positive g) (i : ℕ) : u g i = 1 - a g i * (1 - b g i) := by
  have hb := (h i).2
  have hx := axPos h (i+1)
  unfold u a b
  rw [rowB]
  unfold twiceThird
  field_simp
  ring

lemma u_alt (g : Profile) (i : ℕ) :
    u g i = (reduceRow g i).2 / (arm g i + (reduceRow g i).2) := by
  unfold u
  congr 1
  rw [rowB, twiceThird]
  ring

lemma boundary (h : Positive g) :
    arm (reduceRow g) 0 = u g 0 * arm g 0 ∧
    a (reduceRow g) 0 = 1 - u g 0 := by
  have hx := axPos h 0
  have hw := (rowPos h 0).2
  rw [u_alt]
  unfold a
  rw [show arm (reduceRow g) 0 = 2 * arm g 0 * (reduceRow g 0).2 /
      (2 * arm g 0 + 2 * (reduceRow g 0).2) from rfl]
  constructor <;> field_simp
  ring

lemma innerCalc (z w t : ℚ) (hz : 0 < z) (hw : 0 < w) (ht : 0 < t) :
    let l := 2*z + 2*z^2/t
    let x := l*w/(l+2*w)
    x / (t+z+x) * (t+z) = w / (z+w) * z ∧
    x / w * (1 - x / (t+z+x)) = 1 - w / (z+w) := by
  dsimp
  constructor <;> field_simp <;> ring

lemma innerStep (h : Positive g) (i : ℕ) :
    b (reduceRow g) i * u g i = u g (i+1) * b g i ∧
    a (reduceRow g) (i+1) * (1 - b (reduceRow g) i) = 1 - u g (i+1) := by
  have H := innerCalc _ _ _ (axPos h (i+1)) ((rowPos h (i+1)).2) (gapPos h i)
  rw [← rowB g i] at H
  change b (reduceRow g) i * (reduceRow g i).2 =
      (reduceRow g (i+1)).2 / (arm g (i+1) + (reduceRow g (i+1)).2) * arm g (i+1) ∧
      a (reduceRow g) (i+1) * (1 - b (reduceRow g) i) =
      1 - (reduceRow g (i+1)).2 / (arm g (i+1) + (reduceRow g (i+1)).2) at H
  rw [u_alt g (i+1)]
  refine ⟨?_, H.2⟩
  change b (reduceRow g) i * ((reduceRow g i).2 / ((g i).2 + arm g (i+1))) = _
  rw [← mul_div_assoc, H.1, mul_div_assoc]
  rfl

/-! 对每一列系数 p(n,·) 做一次相邻加权平均 q。
若 p 满足下面的边界和内部关系，q 就满足约化后电路上的相同关系。
在边界处这恰好把 n 平移一位。 -/

abbrev Table := ℕ → ℕ → ℚ

def avg (g : Profile) (p : Table) (n i : ℕ) : ℚ :=
  (1 - a g i) * p n i + a g i * p n (i+1)

structure Waves (g : Profile) (p : Table) : Prop where
  start : p 0 0 = 2 * arm g 0
  init : ∀ i, p 0 (i+1) = b g i * p 0 i
  edge : ∀ n, p (n+1) 0 = avg g p n 0
  step : ∀ n i, p (n+1) (i+1) =
    b g i * p (n+1) i + (1 - b g i) * avg g p n (i+1)

variable {p : Table}

lemma avg_zero (h : Positive g) (w : Waves g p) (i : ℕ) :
    avg g p 0 i = u g i * p 0 i := by
  unfold avg
  rw [w.init i, u_eq h]
  ring

lemma avg_succ (h : Positive g) (w : Waves g p) (n i : ℕ) :
    avg g p (n+1) i =
    u g i * p (n+1) i + (1 - u g i) * avg g p n (i+1) := by
  rw [avg, w.step, u_eq h]
  ring

lemma transfer (h : Positive g) (w : Waves g p) :
    Waves (reduceRow g) (avg g p) := by
  constructor
  · rw [avg_zero h w, w.start, (boundary h).1]
    ring
  · intro i
    rw [avg_zero h w, avg_zero h w, w.init, ← mul_assoc, ← mul_assoc, (innerStep h i).1]
  · intro n
    rw [avg_succ h w, w.edge]
    conv_rhs => rw [avg, (boundary h).2]
    ring
  · intro n i
    rw [avg_succ h w n (i+1), avg_succ h w n i, w.step]
    conv_rhs => enter [2, 2]; rw [avg]
    obtain ⟨h₁,h₂⟩ := innerStep h i
    linear_combination -p (n+1) i * h₁ + avg g p n (i+1) * h₁ +
      (avg g p n (i+1) - avg g p n (i+2)) * h₂

lemma read_edge (s n : ℕ) (w : Waves (circuit s) p) :
    p n 0 = leftDiagonal (s + n + 1) := by
  induction n generalizing s p with
  | zero => rw [Nat.add_zero, diagonal_eq]; exact w.start
  | succ n ih =>
    have hp := circuitPos s
    rw [w.edge, ih (s+1) (transfer hp w)]
    congr 1
    omega

/-! 第一次约化后，先把第 (n,i) 项乘以 2·16^n·4^i，
使内部递推只用到整数系数。这也正好消去了边界项的指定分母。 -/

def advance (v : ℕ → ℚ) : ℕ → ℚ
  | 0 => 12 * v 0 + v 1
  | i+1 => advance v i + 8 * v (i+1) + v (i+2)

def f : Table
  | 0 => fun _ => 1
  | n+1 => advance (f n)

def wave (n i : ℕ) : ℚ := f n i / (2 * 16 ^ n * 4 ^ i)

lemma firstArm : arm (circuit 1) 0 = 1/4 := by
  norm_num [arm, circuit, reduceRow, twiceThird]

lemma firstA : a (circuit 1) 0 = 1/4 := by
  norm_num [a, arm, circuit, reduceRow, twiceThird]

lemma otherA (i : ℕ) : a (circuit 1) (i+1) = 1/3 := by
  norm_num [a, arm, circuit, reduceRow, twiceThird]

lemma firstB (i : ℕ) : b (circuit 1) i = 1/4 := by
  cases i <;> norm_num [b, arm, circuit, reduceRow, twiceThird]

lemma firstWaves : Waves (circuit 1) wave := by
  constructor
  · rw [firstArm]
    norm_num [wave, f]
  · intro i
    rw [firstB]
    simp only [wave, f, pow_succ]
    field_simp
  · intro n
    rw [avg, firstA]
    simp only [wave, f, advance, pow_succ, pow_zero]
    field_simp
    ring
  · intro n i
    rw [avg, firstB, otherA]
    simp only [wave, f, advance, pow_succ]
    field_simp
    ring

lemma num_eq (n : ℕ) : numerator (2 + n) = f n 0 := by
  have hh := read_edge 1 n firstWaves
  rw [show 1 + n + 1 = 2 + n by omega] at hh
  rw [numerator, ← hh, wave, show 4 * (2 + n) - 7 = 1 + 4*n by omega, pow_add,
    pow_mul, pow_one, pow_zero, mul_one, show (2 : ℚ)^4 = 16 by norm_num]
  field_simp

lemma f_nat (n i : ℕ) : ∃ z : ℕ, f n i = z := by
  induction n generalizing i with
  | zero => exact ⟨1, by simp [f]⟩
  | succ n ih =>
    induction i with
    | zero =>
      obtain ⟨p,hp⟩ := ih 0
      obtain ⟨q,hq⟩ := ih 1
      exact ⟨12 * p + q, by simp [f, advance, hp, hq]⟩
    | succ i hi =>
      obtain ⟨p,hp⟩ := ih (i+1)
      obtain ⟨q,hq⟩ := ih (i+2)
      obtain ⟨z,hz⟩ := hi
      refine ⟨z + 8 * p + q, ?_⟩
      change f (n+1) i + 8 * f n (i+1) + f n (i+2) = _
      simp [hz, hp, hq]

lemma num_nat (s : ℕ) (hs : 2 ≤ s) : ∃ z : ℕ, numerator s = z := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [num_eq]
  exact f_nat n 0

/-! 沿空间指标取前向差分。差分阶数满足一个三对角递推。 -/

def diff (n : ℕ) : ℕ → ℕ → ℚ
  | 0 => f n
  | k+1 => fun i => diff n k (i+1) - diff n k i

lemma diff_step (n k i : ℕ) : diff (n+1) (k+1) i =
    9 * diff n k i + 10 * diff n (k+1) i + diff n (k+2) i := by
  induction k generalizing i with
  | zero =>
    simp only [diff, f, advance]
    ring
  | succ k ih =>
    change diff (n+1) (k+1) (i+1) - diff (n+1) (k+1) i = _
    rw [ih, ih]
    simp only [diff]
    ring

def d (n k : ℕ) : ℚ := diff n k 0

lemma d_step (n k : ℕ) : d (n+1) (k+1) =
    9 * d n k + 10 * d n (k+1) + d n (k+2) :=
  diff_step n k 0

lemma d_edge (n : ℕ) : d (n+1) 0 = 13 * d n 0 + d n 1 := by
  simp only [d, diff, f, advance]
  ring

lemma diff_init (k i : ℕ) : diff 0 (k+1) i = 0 := by
  induction k generalizing i with
  | zero => simp [diff, f]
  | succ k ih =>
    change diff 0 (k+1) (i+1) - diff 0 (k+1) i = 0
    rw [ih, ih, sub_zero]

lemma d_above {n k : ℕ} (h : n < k) : d n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => exact diff_init k 0
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [d_step, ih (by omega), ih (by omega), ih (by omega)]
      ring

lemma d_diag (n : ℕ) : d n n = 9 ^ n := by
  induction n with
  | zero => simp [d, diff, f]
  | succ n ih =>
    rw [d_step, ih, d_above (show n < n + 1 by omega), d_above (show n < n + 2 by omega)]
    ring

/-! 两个差分行的加权内积。交换时间推进作用的行时，各项相消，
只留下截断处的边界项。 -/

def gram (m n size : ℕ) : ℚ :=
  ∑ k ∈ range size, d m k * d n k / 9 ^ k

lemma gram_succ (m n k : ℕ) :
    gram m n (k+1) = gram m n k + d m k * d n k / 9 ^ k :=
  sum_range_succ _ _

lemma balance (m n k : ℕ) :
    gram (m+1) n (k+1) - gram m (n+1) (k+1) =
    (d m (k+1) * d n k - d m k * d n (k+1)) / 9 ^ k := by
  induction k with
  | zero =>
    simp [gram, d_edge]
    ring
  | succ k ih =>
    rw [gram_succ _ _ (k+1), gram_succ _ _ (k+1), add_sub_add_comm, ih, d_step, d_step,
      pow_succ]
    ring

lemma gram_eq (m n size : ℕ) (hm : m < size) :
    gram m n size = d (m+n) 0 := by
  induction m generalizing n with
  | zero =>
    rw [zero_add, gram, sum_eq_single 0]
    · rw [d_diag]
      simp
    · intro k _ hk
      rw [d_above (Nat.pos_of_ne_zero hk), zero_mul, zero_div]
    · simp [hm]
  | succ m ih =>
    cases size with
    | zero => omega
    | succ k =>
      have he := balance m n k
      rw [d_above (show m < k + 1 by omega), d_above (show m < k by omega),
        zero_mul, zero_mul, sub_zero, zero_div, sub_eq_zero] at he
      rw [he, ih (n+1) (by omega), show m + 1 + n = m + (n+1) by omega]

/-! 由加权内积公式，Hankel 矩阵分解成一个下三角矩阵与一个单位
上三角矩阵的乘积。前者的第 i 个对角元为 9^i。 -/

def lower (j : ℕ) : Matrix (Fin j) (Fin j) ℚ :=
  Matrix.of fun i k => d i.val k.val

def unitLower (j : ℕ) : Matrix (Fin j) (Fin j) ℚ :=
  Matrix.of fun i k => d i.val k.val / 9 ^ k.val

lemma factor (j : ℕ) : hankel j = lower j * (unitLower j).transpose := by
  ext i k
  simp only [hankel, lower, unitLower, Matrix.mul_apply, Matrix.of_apply,
    Matrix.transpose_apply, ← mul_div_assoc]
  rw [Fin.sum_univ_eq_sum_range (fun t => d i.val t * d k.val t / 9 ^ t),
      Nat.add_assoc, num_eq]
  exact (gram_eq i.val k.val j i.isLt).symm

lemma hankel_det (j : ℕ) : (hankel j).det = 9 ^ ((j - 1) * j / 2) := by
  have h₁ : (lower j).IsLowerTriangular := by
    intro i k h
    exact d_above h
  have h₂ : (unitLower j).IsLowerTriangular := by
    intro i k h
    change d i.val k.val / 9 ^ k.val = 0
    rw [d_above (show i.val < k.val from h), zero_div]
  rw [factor, Matrix.det_mul, Matrix.det_transpose, Matrix.det_of_isLowerTriangular _ h₁,
    Matrix.det_of_isLowerTriangular _ h₂]
  simp only [lower, unitLower, Matrix.of_apply, d_diag, div_self (by positivity : (9:ℚ) ^ _ ≠ 0),
    prod_const_one, mul_one]
  rw [Finset.prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id,
      Nat.mul_comm]

lemma printed_false : ¬ ∀ j : ℕ, 2 ≤ j →
    (hankel (j + 1)).det = 9 ^ ((j - 1) * j / 2) := by
  intro h
  have h₂ := h 2 le_rfl
  rw [hankel_det] at h₂
  norm_num at h₂

/-! 递推若从 m 开始，则在足够大的矩阵中，第 m+r 列是前面若干列
的线性组合。用复数上的可逆性排除这种关系。 -/

lemma no_rec : ¬ HasLHRCC := by
  rintro ⟨m, r, _, _, c, hc⟩
  let N := m + r + 1
  let F := algebraMap ℚ ℂ
  let A : Matrix (Fin N) (Fin N) ℂ := F.mapMatrix (hankel N)
  have hdet : A.det ≠ 0 := by
    unfold A
    rw [← RingHom.map_det, hankel_det, map_pow, map_ofNat]
    exact pow_ne_zero _ (by norm_num)
  let t : Fin N := ⟨m + r, by unfold N; omega⟩
  let idx : Fin r → Fin N := fun k => ⟨m + k.val, by unfold N; omega⟩
  have he : A.mulVec (Pi.single t 1) =
      A.mulVec (∑ k : Fin r, c k • Pi.single (idx k) 1) := by
    rw [Matrix.mulVec_single_one, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, Matrix.mulVec_single_one]
    funext i
    rw [Finset.sum_apply]
    change (numerator (2 + i.val + (m + r)) : ℂ) =
      ∑ k : Fin r, c k * (numerator (2 + i.val + (m + k.val)) : ℂ)
    simp only [← Nat.add_assoc]
    exact hc (2 + i.val + m) (by omega)
  have inj := Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdet))
  have ht := congrFun (inj he) t
  have hne (k : Fin r) : t ≠ idx k := by
    intro h
    have h' := congrArg Fin.val h
    change m + r = m + k.val at h'
    omega
  rw [Pi.single_eq_same, Finset.sum_apply] at ht
  simp [Pi.single_eq_of_ne, hne] at ht

end CircuitProof

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_11200_c2.main := by
  exact ⟨CircuitProof.hankel_det, CircuitProof.printed_false,
    CircuitProof.num_nat, CircuitProof.no_rec⟩
