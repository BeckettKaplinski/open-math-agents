import OMAStatements.S_oeis_a226917_c2

/-!
# A226917

下列计数证明改编自 Philipp Hungerländer, The k-page crossing number of the
complete graph, arXiv:2612.44632, Theorem 20(b).
https://github.com/philipphungerlaender-coder/k-page-crossing-number
v14 (ae20df0), Apache License 2.0，许可全文附于文件末尾。
这里选取并合并 Orbits 所需的证明，共用题面中的画法定义，并为 Mathlib 环境
调整证明。最后单独处理五个顶点的情形，从计数推导递推式和生成函数。
-/

namespace OMA.S_oeis_a226917_c2

/-! ### Sums -/

/-! Sums over `i < n`, over pairs `a < b < n`, triples and quadruples. -/
namespace KPageCrossing

/-! ## Sums over `i < n` -/
/-- `∑ i < n, F i` for natural numbers -/
def sumN : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, F => sumN n F + F n

theorem sumN_congr {n : Nat} {F G : Nat → Nat} (h : ∀ i, i < n → F i = G i) : sumN n F = sumN n G := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumN]; rw [ih fun i hi => h i (by omega), h n (by omega)]
theorem sumN_add (n : Nat) (F G : Nat → Nat) : sumN n (fun i => F i + G i) = sumN n F + sumN n G := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumN, ih]; omega
theorem sumN_zero (n : Nat) : sumN n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumN, ih]
theorem sumN_mul (n c : Nat) (F : Nat → Nat) : sumN n (fun i => c * F i) = c * sumN n F := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumN, ih, Nat.mul_add]
theorem sumN_comm (m n : Nat) (F : Nat → Nat → Nat) : sumN m (fun i => sumN n fun j => F i j) = sumN n fun j => sumN m fun i => F i j := by
  induction m with
  | zero => exact (sumN_zero n).symm
  | succ m ih => simp only [sumN, ih, sumN_add]
theorem sumN_le {n : Nat} {F G : Nat → Nat} (h : ∀ i, i < n → F i ≤ G i) : sumN n F ≤ sumN n G := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add (ih fun i hi => h i (by omega)) (h n (by omega))
theorem sumN_const (n c : Nat) : sumN n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => simp only [sumN, ih, Nat.succ_mul]
theorem sumN_first (F : Nat → Nat) : ∀ n, sumN (n + 1) F = F 0 + sumN n fun i => F (i + 1)
  | 0 => by simp [sumN]
  | n + 1 => by
    rw [show sumN (n + 1 + 1) F = sumN (n + 1) F + F (n + 1) from rfl, sumN_first F n]
    simp only [sumN]; omega
theorem sumN_rev (F : Nat → Nat) : ∀ n, sumN n (fun i => F (n - 1 - i)) = sumN n F
  | 0 => rfl
  | n + 1 => by
    rw [sumN_first, show sumN (n + 1) F = sumN n F + F n from rfl, ← sumN_rev F n, Nat.add_comm]
    congr 1
    exact sumN_congr fun i hi => by congr 1; omega
theorem sumN_split (F : Nat → Nat) (a : Nat) : ∀ b, sumN (a + b) F = sumN a F + sumN b fun i => F (a + i)
  | 0 => by simp [sumN]
  | b + 1 => by
    rw [show sumN (a + (b + 1)) F = sumN (a + b) F + F (a + b) from rfl, sumN_split F a b]
    simp only [sumN]; omega
theorem sumN_mul_right (n c : Nat) (F : Nat → Nat) : sumN n (fun i => F i * c) = sumN n F * c := by
  rw [Nat.mul_comm, ← sumN_mul]; exact sumN_congr fun i _ => Nat.mul_comm _ _

/-! ## Sums over pairs `a < b < n` -/
def t2 (n : Nat) (F : Nat → Nat → Nat) : Nat := sumN n fun b => sumN b fun a => F a b
theorem t2_congr {n : Nat} {F G : Nat → Nat → Nat} (h : ∀ a b, a < b → b < n → F a b = G a b) : t2 n F = t2 n G :=
  sumN_congr fun b hb => sumN_congr fun a ha => h a b ha hb
theorem t2_le {n : Nat} {F G : Nat → Nat → Nat} (h : ∀ a b, a < b → b < n → F a b ≤ G a b) : t2 n F ≤ t2 n G :=
  sumN_le fun b hb => sumN_le fun a ha => h a b ha hb
theorem t2_add (n : Nat) (F G : Nat → Nat → Nat) : t2 n (fun a b => F a b + G a b) = t2 n F + t2 n G := by simp only [t2, sumN_add]
theorem t2_mul (n c : Nat) (F : Nat → Nat → Nat) : t2 n (fun a b => c * F a b) = c * t2 n F := by simp only [t2, sumN_mul]
theorem t2_succ (n : Nat) (F : Nat → Nat → Nat) : t2 (n + 1) F = t2 n F + sumN n fun a => F a n := rfl
/-- summation by rows -/
theorem t2_rows (F : Nat → Nat → Nat) : ∀ n, t2 n F = sumN n fun a => sumN (n - 1 - a) fun j => F a (a + 1 + j)
  | 0 => rfl
  | n + 1 => by
    rw [t2_succ, t2_rows F n, show (sumN (n + 1) fun a => sumN (n + 1 - 1 - a) fun j => F a (a + 1 + j)) =
      (sumN n fun a => sumN (n + 1 - 1 - a) fun j => F a (a + 1 + j)) + sumN (n + 1 - 1 - n) fun j => F n (n + 1 + j) from rfl, show n + 1 - 1 - n = 0 by omega, ← sumN_add]
    show _ = _ + 0
    rw [Nat.add_zero]
    refine sumN_congr fun a ha => ?_
    rw [show n + 1 - 1 - a = (n - 1 - a) + 1 by omega]
    show _ = _ + F a (a + 1 + (n - 1 - a))
    rw [show a + 1 + (n - 1 - a) = n by omega]
theorem t2_fst (φ : Nat → Nat) (n : Nat) : t2 n (fun a _ => φ a) = sumN n fun a => φ a * (n - 1 - a) := by
  rw [t2_rows]
  exact sumN_congr fun a _ => by rw [sumN_const, Nat.mul_comm]
theorem t2_snd (φ : Nat → Nat) (n : Nat) : t2 n (fun _ b => φ b) = sumN n fun b => φ b * b :=
  sumN_congr fun b _ => by rw [sumN_const, Nat.mul_comm]
theorem t2_sumN (k n : Nat) (F : Nat → Nat → Nat → Nat) : t2 n (fun a b => sumN k fun i => F i a b) = sumN k fun i => t2 n (F i) := by
  unfold t2
  rw [sumN_comm]
  exact sumN_congr fun b _ => sumN_comm _ _ _

/-! ## Sums over triples and quadruples -/
def t3 (n : Nat) (F : Nat → Nat → Nat → Nat) : Nat := sumN n fun c => t2 c fun a b => F a b c
def t4 (n : Nat) (F : Nat → Nat → Nat → Nat → Nat) : Nat := sumN n fun d => t3 d fun a b c => F a b c d
theorem t3_congr {n : Nat} {F G : Nat → Nat → Nat → Nat} (h : ∀ a b c, a < b → b < c → c < n → F a b c = G a b c) : t3 n F = t3 n G :=
  sumN_congr fun c hc => t2_congr fun a b hab hb => h a b c hab hb hc
theorem t3_add (n : Nat) (F G : Nat → Nat → Nat → Nat) : t3 n (fun a b c => F a b c + G a b c) = t3 n F + t3 n G := by simp only [t3, t2_add, sumN_add]
theorem t3_mul (n k : Nat) (F : Nat → Nat → Nat → Nat) : t3 n (fun a b c => k * F a b c) = k * t3 n F := by simp only [t3, t2_mul, sumN_mul]
theorem t3_succ (n : Nat) (F : Nat → Nat → Nat → Nat) : t3 (n + 1) F = t3 n F + t2 n fun a b => F a b n := rfl
theorem t3_sumN (k n : Nat) (F : Nat → Nat → Nat → Nat → Nat) : t3 n (fun a b c => sumN k fun i => F i a b c) = sumN k fun i => t3 n (F i) := by
  unfold t3
  rw [sumN_comm]
  exact sumN_congr fun c _ => t2_sumN _ _ _
theorem t4_congr {n : Nat} {F G : Nat → Nat → Nat → Nat → Nat} (h : ∀ a b c d, a < b → b < c → c < d → d < n → F a b c d = G a b c d) : t4 n F = t4 n G :=
  sumN_congr fun d hd => t3_congr fun a b c hab hbc hc => h a b c d hab hbc hc hd
theorem t4_add (n : Nat) (F G : Nat → Nat → Nat → Nat → Nat) : t4 n (fun a b c d => F a b c d + G a b c d) = t4 n F + t4 n G := by simp only [t4, t3_add, sumN_add]
theorem t4_succ (n : Nat) (F : Nat → Nat → Nat → Nat → Nat) : t4 (n + 1) F = t4 n F + t3 n fun a b c => F a b c n := rfl
theorem t4_sumN (k n : Nat) (F : Nat → Nat → Nat → Nat → Nat → Nat) : t4 n (fun a b c d => sumN k fun i => F i a b c d) = sumN k fun i => t4 n (F i) := by
  unfold t4
  rw [sumN_comm]
  exact sumN_congr fun d _ => t3_sumN _ _ _
/-- a function of the first and the last of three elements -/
theorem t3_outer (F : Nat → Nat → Nat) (n : Nat) : t3 n (fun a _ c => F a c) = t2 n fun a c => F a c * (c - 1 - a) :=
  sumN_congr fun c _ => by rw [t2_fst fun a => F a c]
/-- a function of the element in the middle -/
theorem t3_mid (φ : Nat → Nat) : ∀ n, t3 n (fun _ b _ => φ b) = sumN n fun b => φ b * (b * (n - 1 - b))
  | 0 => rfl
  | n + 1 => by
    rw [t3_succ, t3_mid φ n, t2_snd]
    show _ = (sumN n fun b => φ b * (b * (n + 1 - 1 - b))) + φ n * (n * (n + 1 - 1 - n))
    rw [show n + 1 - 1 - n = 0 by omega, Nat.mul_zero, Nat.mul_zero, Nat.add_zero, ← sumN_add]
    refine sumN_congr fun b hb => ?_
    rw [show n + 1 - 1 - b = (n - 1 - b) + 1 by omega, Nat.mul_add, Nat.mul_add, Nat.mul_one]
end KPageCrossing

/-! ### Levels -/

/-! One page of a drawing of `K_n` with the vertices `0, …, n - 1` in this order: `g a b = 1` if the edge between `a < b` is on this page, and `0` otherwise.
The numbers `L g n a b` count the vertices on the left side of the edge `a b` if the page `g` is drawn above the spine and all other edges below. -/
namespace KPageCrossing

/-- edges from `a` to vertices behind `b` -/
def R (g : Nat → Nat → Nat) (n a b : Nat) : Nat := sumN (n - 1 - b) fun j => g a (b + 1 + j)
/-- edges from `b` to vertices before `a` -/
def U (g : Nat → Nat → Nat) (a b : Nat) : Nat := sumN a fun r => g r b
def L (g : Nat → Nat → Nat) (n a b : Nat) : Nat := R g n a b + U g a b + (1 - g a b) * (b - a - 1)
/-- number of vertices outside the interval from `a` to `b` -/
def out (n a b : Nat) : Nat := a + (n - 1 - b)

theorem bit_cases {x : Nat} (h : x ≤ 1) : x = 0 ∨ x = 1 := by omega

/-! ## Two rearrangements -/
/-- For a sequence of zeros and ones, the numbers `ones behind j` for the ones and `j + ones behind j` for the zeros are `0, …, l - 1` in some order. -/
theorem row_bij (s : Nat → Nat) (hs : ∀ j, s j ≤ 1) : ∀ (l : Nat) (f : Nat → Nat), sumN l (fun j => f (sumN (l - 1 - j) (fun t => s (j + 1 + t)) + (1 - s j) * j)) = sumN l f
  | 0, _ => rfl
  | l + 1, f => by
    have e : ∀ j, j < l → sumN (l + 1 - 1 - j) (fun t => s (j + 1 + t)) = sumN (l - 1 - j) (fun t => s (j + 1 + t)) + s l := by
      intro j hj
      rw [show l + 1 - 1 - j = (l - 1 - j) + 1 by omega]
      show _ + s (j + 1 + (l - 1 - j)) = _
      rw [show j + 1 + (l - 1 - j) = l by omega]
    show (sumN l fun j => f (sumN (l + 1 - 1 - j) (fun t => s (j + 1 + t)) + (1 - s j) * j)) + f (sumN (l + 1 - 1 - l) (fun t => s (l + 1 + t)) + (1 - s l) * l) = _
    rw [show l + 1 - 1 - l = 0 by omega, sumN_congr fun j hj => by rw [e j hj]]
    rcases bit_cases (hs l) with h | h
    · rw [h]
      have := row_bij s hs l f
      simp only [Nat.add_zero, sumN, Nat.zero_add, Nat.sub_zero, Nat.one_mul]
      rw [this]
    · rw [h, sumN_first]
      have := row_bij s hs l fun x => f (x + 1)
      rw [← this]
      simp only [sumN, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
      rw [Nat.add_comm]
      congr 1
      exact sumN_congr fun j _ => by congr 1; omega
/-- The numbers `ones before j` for the ones and `ones before j + entries behind j` for the zeros are `0, …, l - 1` in some order. -/
theorem col_bij : ∀ (l : Nat) (s : Nat → Nat) (f : Nat → Nat), (∀ j, s j ≤ 1) → sumN l (fun j => f (sumN j s + (1 - s j) * (l - 1 - j))) = sumN l f
  | 0, _, _, _ => rfl
  | l + 1, s, f, hs => by
    rw [sumN_first]
    have e : ∀ j, f (sumN (j + 1) s + (1 - s (j + 1)) * (l + 1 - 1 - (j + 1))) = f (s 0 + (sumN j (fun i => s (i + 1)) + (1 - s (j + 1)) * (l - 1 - j))) := by
      intro j
      rw [sumN_first, show l + 1 - 1 - (j + 1) = l - 1 - j by omega, Nat.add_assoc]
    rw [sumN_congr fun j _ => e j]
    have ih := col_bij l (fun i => s (i + 1)) (fun x => f (s 0 + x)) fun j => hs _
    rw [ih]
    rcases bit_cases (hs 0) with h | h
    · rw [h]
      simp only [sumN, Nat.zero_add, Nat.sub_zero, Nat.one_mul, Nat.add_sub_cancel]
      rw [Nat.add_comm]
    · rw [h, sumN_first]
      simp only [sumN, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
      congr 1
      exact sumN_congr fun j _ => by rw [Nat.add_comm]
theorem count_lt (i : Nat) : ∀ l, sumN l (fun j => if j < i then 1 else 0) = min l i
  | 0 => by simp [sumN]
  | l + 1 => by
    simp only [sumN, count_lt i l]
    split <;> omega

/-! ## Two inequalities -/
/-- one column of the first inequality -/
theorem col_loss (i : Nat) : ∀ (l : Nat) (s : Nat → Nat), (∀ j, s j ≤ 1) → sumN l (fun a => min (sumN a s) (i - (1 - s a) * (l - 1 - a))) ≤ sumN l fun a => s a * min (l - 1 - a) i
  | 0, _, _ => Nat.le_refl _
  | l + 1, s, hs => by
    rw [sumN_first, sumN_first]
    have ih := col_loss i l (fun j => s (j + 1)) fun j => hs _
    have hb := col_bij l (fun j => s (j + 1)) (fun x => if x < i then 1 else 0) fun j => hs _
    rw [count_lt] at hb
    have e1 : sumN l (fun a => min (sumN (a + 1) s) (i - (1 - s (a + 1)) * (l + 1 - 1 - (a + 1)))) =
        sumN l fun a => min (s 0 + sumN a fun j => s (j + 1)) (i - (1 - s (a + 1)) * (l - 1 - a)) := by
      refine sumN_congr fun a _ => ?_
      rw [sumN_first, show l + 1 - 1 - (a + 1) = l - 1 - a by omega]
    have e2 : sumN l (fun a => s (a + 1) * min (l + 1 - 1 - (a + 1)) i) = sumN l fun a => s (a + 1) * min (l - 1 - a) i := by
      refine sumN_congr fun a _ => ?_
      rw [show l + 1 - 1 - (a + 1) = l - 1 - a by omega]
    rw [e1, e2]
    show min 0 _ + _ ≤ _
    rw [Nat.zero_min, Nat.zero_add]
    rcases bit_cases (hs 0) with h | h
    · rw [h]
      simp only [Nat.zero_add, Nat.zero_mul]
      exact ih
    · rw [h]
      have h1 : sumN l (fun a => min (1 + sumN a fun j => s (j + 1)) (i - (1 - s (a + 1)) * (l - 1 - a))) ≤
          sumN l (fun a => min (sumN a fun j => s (j + 1)) (i - (1 - s (a + 1)) * (l - 1 - a))) + sumN l fun a => if (sumN a fun j => s (j + 1)) + (1 - s (a + 1)) * (l - 1 - a) < i then 1 else 0 := by
        rw [← sumN_add]
        refine sumN_le fun a _ => ?_
        generalize (sumN a fun j => s (j + 1)) = u
        generalize (1 - s (a + 1)) * (l - 1 - a) = v
        split <;> omega
      rw [hb] at h1
      rw [show l + 1 - 1 - 0 = l by omega, Nat.one_mul]
      omega

section
variable {g : Nat → Nat → Nat} (hg : ∀ a b, g a b ≤ 1) (n i : Nat)
include hg
/-- summation over a row of `R + [no edge] (b - a - 1)` instead of the length -/
theorem rows (f : Nat → Nat → Nat) : t2 n (fun a b => f a (R g n a b + (1 - g a b) * (b - a - 1))) = t2 n fun a b => f a (b - a - 1) := by
  rw [t2_rows, t2_rows]
  refine sumN_congr fun a ha => ?_
  have h := row_bij (fun j => g a (a + 1 + j)) (fun j => hg _ _) (n - 1 - a) (f a)
  rw [show (sumN (n - 1 - a) fun j => f a (a + 1 + j - a - 1)) = sumN (n - 1 - a) (f a) from sumN_congr fun j _ => by congr 1; omega, ← h]
  refine sumN_congr fun j hj => ?_
  congr 2
  · unfold R
    rw [show n - 1 - (a + 1 + j) = n - 1 - a - 1 - j by omega]
    exact sumN_congr fun t _ => by congr 1; omega
  · congr 1; omega
/-- summation over a column -/
theorem cols (f : Nat → Nat → Nat) : t2 n (fun a b => f b (U g a b + (1 - g a b) * (b - a - 1))) = t2 n fun a b => f b a := by
  refine sumN_congr fun b _ => ?_
  rw [← col_bij b (fun a => g a b) (f b) fun a => hg _ _]
  refine sumN_congr fun a _ => ?_
  show f b (U g a b + (1 - g a b) * (b - a - 1)) = f b (U g a b + (1 - g a b) * (b - 1 - a))
  rw [show b - a - 1 = b - 1 - a by omega]

/-- First inequality: compared with the empty page, the levels below `i` lose at most `min (b - a - 1) i` for every edge. -/
theorem first_bound : t2 n (fun a b => i - (b - a - 1)) ≤ t2 n (fun a b => i - L g n a b) + t2 n fun a b => g a b * min (b - a - 1) i := by
  rw [← rows hg n fun _ x => i - x]
  have h1 : t2 n (fun a b => i - (R g n a b + (1 - g a b) * (b - a - 1))) ≤ t2 n (fun a b => i - L g n a b) + t2 n fun a b => min (U g a b) (i - (1 - g a b) * (b - a - 1)) := by
    rw [← t2_add]
    refine t2_le fun a b _ _ => ?_
    unfold L
    generalize R g n a b = x
    generalize U g a b = y
    generalize (1 - g a b) * (b - a - 1) = z
    omega
  have h2 : t2 n (fun a b => min (U g a b) (i - (1 - g a b) * (b - a - 1))) ≤ t2 n fun a b => g a b * min (b - a - 1) i := by
    refine sumN_le fun b _ => ?_
    have h := col_loss i b (fun a => g a b) fun a => hg _ _
    have e1 : (sumN b fun a => min (U g a b) (i - (1 - g a b) * (b - a - 1))) = sumN b fun a => min (sumN a fun r => g r b) (i - (1 - g a b) * (b - 1 - a)) :=
      sumN_congr fun a _ => by rw [show b - a - 1 = b - 1 - a by omega]; rfl
    have e2 : (sumN b fun a => g a b * min (b - a - 1) i) = sumN b fun a => g a b * min (b - 1 - a) i := sumN_congr fun a _ => by rw [show b - a - 1 = b - 1 - a by omega]
    rw [e1, e2]; exact h
  omega

theorem R_le (a b : Nat) : R g n a b ≤ n - 1 - b := by
  have h := sumN_le (n := n - 1 - b) (F := fun j => g a (b + 1 + j)) (G := fun _ => 1) fun j _ => hg _ _
  rw [sumN_const, Nat.mul_one] at h; exact h
theorem U_le (a b : Nat) : U g a b ≤ a := by
  have h := sumN_le (n := a) (F := fun r => g r b) (G := fun _ => 1) fun j _ => hg _ _
  rw [sumN_const, Nat.mul_one] at h; exact h

omit hg in
/-- the sum for the full page, in two ways -/
theorem full_rows : t2 n (fun a b => i - (b - a - 1 + a)) = t2 n fun a b => i - out n a b := by
  rw [t2_rows, t2_rows]
  refine sumN_congr fun a _ => ?_
  rw [← sumN_rev]
  refine sumN_congr fun j hj => ?_
  unfold out; omega
/-- Second inequality: every edge that is missing in the page increases the levels below `i`. -/
theorem second_bound (hi : i + 2 ≤ n) : t2 n (fun a b => i - out n a b) + t2 n (fun a b => (1 - g a b) * (i - out n a b)) ≤ t2 n fun a b => i - L g n a b := by
  have h1 := rows hg n fun a x => i - (x + a)
  have h2 := cols hg n fun b x => i - (n - 1 - b) - x
  rw [full_rows] at h1
  have e : t2 n (fun a b => i - (n - 1 - b) - a) = t2 n fun a b => i - out n a b := t2_congr fun a b _ _ => by unfold out; omega
  rw [e] at h2
  have h3 : t2 n (fun a b => i - (R g n a b + (1 - g a b) * (b - a - 1) + a)) + t2 n (fun a b => i - (n - 1 - b) - (U g a b + (1 - g a b) * (b - a - 1))) ≤
      t2 n (fun a b => i - L g n a b) + t2 n fun a b => g a b * (i - out n a b) := by
    rw [← t2_add, ← t2_add]
    refine t2_le fun a b hab hb => ?_
    have hR := R_le hg n a b
    have hU := U_le hg a b
    unfold L out
    generalize R g n a b = x at *
    generalize U g a b = y at *
    rcases bit_cases (hg a b) with h | h
    · rw [h]; simp only [Nat.sub_zero, Nat.one_mul, Nat.zero_mul]; omega
    · rw [h]; simp only [Nat.sub_self, Nat.zero_mul, Nat.one_mul]; omega
  have h4 : t2 n (fun a b => i - out n a b) = t2 n (fun a b => (1 - g a b) * (i - out n a b)) + t2 n fun a b => g a b * (i - out n a b) := by
    rw [← t2_add]
    refine t2_congr fun a b _ _ => ?_
    rcases bit_cases (hg a b) with h | h <;> rw [h] <;> simp
  rw [h1, h2] at h3
  omega
end
end KPageCrossing

/-! ### Identity -/

/-! The number of crossings on one page in terms of the numbers `L`. -/
namespace KPageCrossing

/-- the other edges -/
def co (g : Nat → Nat → Nat) (a b : Nat) : Nat := 1 - g a b
theorem co_le (g : Nat → Nat → Nat) (a b : Nat) : co g a b ≤ 1 := by unfold co; omega
/-- number of crossings on the page `g` -/
def X (g : Nat → Nat → Nat) (n : Nat) : Nat := t4 n fun a b c d => g a c * g b d

section
variable {g : Nat → Nat → Nat} (hg : ∀ a b, g a b ≤ 1)
theorem L_succ (n a b : Nat) (hb : b < n) : L g (n + 1) a b = L g n a b + g a n := by
  unfold L R
  rw [show n + 1 - 1 - b = (n - 1 - b) + 1 by omega]
  simp only [sumN]
  rw [show b + 1 + (n - 1 - b) = n by omega]; omega
theorem L_last (n a : Nat) : L g (n + 1) a n = U g a n + (1 - g a n) * (n - 1 - a) := by
  unfold L R
  rw [show n + 1 - 1 - n = 0 by omega, show n - a - 1 = n - 1 - a by omega]
  simp only [sumN]; omega
include hg
/-- the two sides of an edge -/
theorem L_co : ∀ (n a b : Nat), a < b → b < n → L g n a b + L (co g) n a b = n - 2
  | n + 1, a, b, hab, hb => by
    have hU : ∀ a b, U g a b + U (co g) a b = a := by
      intro a b
      unfold U
      rw [← sumN_add, sumN_congr (G := fun _ => 1) fun r _ => by have := hg r b; unfold co; omega, sumN_const, Nat.mul_one]
    rcases Nat.lt_or_ge b n with h | h
    · have ih := L_co n a b hab h
      rw [L_succ n a b h, L_succ n a b h]
      have := hg a n
      unfold co at *; omega
    · have e : b = n := by omega
      subst e
      rw [L_last, L_last]
      have := hU a b
      rcases bit_cases (hg a b) with h1 | h1
      · unfold co at *; rw [h1]; simp only [Nat.sub_zero, Nat.one_mul, Nat.sub_self, Nat.zero_mul]; omega
      · unfold co at *; rw [h1]; simp only [Nat.sub_zero, Nat.one_mul, Nat.sub_self, Nat.zero_mul]; omega
omit hg in
/-- a weighted sum of the numbers `L` as a sum over triples of vertices -/
theorem triple (w : Nat → Nat → Nat) : ∀ n, t2 n (fun a b => w a b * L g n a b) = t3 n fun a b c => w a b * g a c + w a c * (1 - g a c) + w b c * g a c
  | 0 => rfl
  | n + 1 => by
    rw [t2_succ, t3_succ, ← triple w n, t2_congr (G := fun a b => w a b * L g n a b + w a b * g a n) fun a b _ hb => by rw [L_succ n a b hb, Nat.mul_add], t2_add, t2_add, t2_add,
      t2_fst fun a => w a n * (1 - g a n)]
    have e1 : t2 n (fun a b => w b n * g a n) = sumN n fun b => w b n * U g b n := sumN_congr fun b _ => sumN_mul _ _ _
    have e2 : (sumN n fun a => w a n * L g (n + 1) a n) = (sumN n fun b => w b n * U g b n) + sumN n fun a => w a n * (1 - g a n) * (n - 1 - a) := by
      rw [← sumN_add]
      exact sumN_congr fun a _ => by rw [L_last, Nat.mul_add, Nat.mul_assoc]
    rw [e1, e2]; omega
/-- every quadruple of vertices has three pairs of edges `e`, `f` such that `e` separates the ends of `f`, up to the crossings on the page and among the other edges -/
theorem level_sum : ∀ n, t2 n (fun a b => L g n a b * L (co g) n a b) + X g n + X (co g) n = 3 * t4 n fun _ _ _ _ => 1
  | 0 => rfl
  | n + 1 => by
    have ih := level_sum n
    have e1 : t2 n (fun a b => L g (n + 1) a b * L (co g) (n + 1) a b) = t2 n (fun a b => L g n a b * L (co g) n a b) + t2 n (fun a b => co g a n * L g n a b) + t2 n fun a b => g a n * L (co g) n a b := by
      rw [← t2_add, ← t2_add]
      refine t2_congr fun a b _ hb => ?_
      rw [L_succ n a b hb, L_succ n a b hb]
      rcases bit_cases (hg a n) with h | h <;> unfold co <;> rw [h] <;> grind
    have e2 : (sumN n fun a => L g (n + 1) a n * L (co g) (n + 1) a n) = t3 n fun _ _ _ => 1 := by
      rw [t3_mid fun _ => 1, ← col_bij n (fun a => g a n) (fun x => 1 * (x * (n - 1 - x))) fun a => hg _ _]
      refine sumN_congr fun a ha => ?_
      have h := L_co hg (n + 1) a n ha (Nat.lt_succ_self n)
      rw [L_last] at h ⊢
      show _ = 1 * ((U g a n + (1 - g a n) * (n - 1 - a)) * _)
      rw [Nat.one_mul]
      congr 1; unfold U at *; omega
    have e3 : t2 n (fun a b => co g a n * L g n a b) + t2 n (fun a b => g a n * L (co g) n a b) + t3 n (fun _ _ _ => 1) + t3 n (fun a b c => g a c * g b n) + t3 n (fun a b c => co g a c * co g b n) =
        3 * t3 n fun _ _ _ => 1 := by
      rw [triple fun a _ => co g a n, triple fun a _ => g a n, ← t3_add, ← t3_add, ← t3_add, ← t3_add, ← t3_mul]
      refine t3_congr fun a b c _ _ _ => ?_
      rcases bit_cases (hg a n) with h | h <;> rcases bit_cases (hg a c) with h1 | h1 <;> rcases bit_cases (hg b n) with h2 | h2 <;> unfold co <;> rw [h, h1, h2]
    rw [t2_succ, e1, e2, show X g (n + 1) = X g n + t3 n fun a b c => g a c * g b n from rfl, show X (co g) (n + 1) = X (co g) n + t3 n fun a b c => co g a c * co g b n from rfl, t4_succ]
    omega
/-- crossings between the other edges -/
theorem outer_sum : ∀ n, X (co g) n + t2 n (fun a b => g a b * ((b - a - 1) * out n a b)) = t4 n (fun _ _ _ _ => 1) + X g n
  | 0 => rfl
  | n + 1 => by
    have ih := outer_sum n
    have e1 : t2 n (fun a b => g a b * ((b - a - 1) * out (n + 1) a b)) = t2 n (fun a b => g a b * ((b - a - 1) * out n a b)) + t3 n fun a _ c => g a c := by
      rw [t3_outer, ← t2_add]
      refine t2_congr fun a b _ hb => ?_
      rw [show out (n + 1) a b = out n a b + 1 by unfold out; omega, show b - 1 - a = b - a - 1 by omega, Nat.mul_add, Nat.mul_add, Nat.mul_one]
    have e2 : (sumN n fun a => g a n * ((n - a - 1) * out (n + 1) a n)) = t3 n fun _ b _ => g b n := by
      rw [t3_mid fun b => g b n]
      refine sumN_congr fun a _ => ?_
      rw [show out (n + 1) a n = a by unfold out; omega, show n - a - 1 = n - 1 - a by omega, Nat.mul_comm (n - 1 - a)]
    have e3 : t3 n (fun a b c => co g a c * co g b n) + t3 n (fun a _ c => g a c) + t3 n (fun _ b _ => g b n) = t3 n (fun _ _ _ => 1) + t3 n fun a b c => g a c * g b n := by
      rw [← t3_add, ← t3_add, ← t3_add]
      refine t3_congr fun a b c _ _ _ => ?_
      rcases bit_cases (hg a c) with h1 | h1 <;> rcases bit_cases (hg b n) with h2 | h2 <;> unfold co <;> rw [h1, h2]
    rw [t2_succ, e1, e2, t4_succ, show X g (n + 1) = X g n + t3 n fun a b c => g a c * g b n from rfl, show X (co g) (n + 1) = X (co g) n + t3 n fun a b c => co g a c * co g b n from rfl]
    omega
omit hg in
theorem product_sum (n : Nat) : t2 n (fun a b => (b - a - 1) * out n a b) = 2 * t4 n fun _ _ _ _ => 1 := by
  have h := outer_sum (g := fun _ _ => 1) (fun _ _ => Nat.le_refl 1) n
  have e1 : X (co fun _ _ => 1) n = 0 := by
    have : ∀ n, t4 n (fun _ _ _ _ => 0) = 0 := by
      intro n; unfold t4 t3 t2; simp only [sumN_zero]
    exact this n
  have e2 : t2 n (fun a b => 1 * ((b - a - 1) * out n a b)) = t2 n fun a b => (b - a - 1) * out n a b := t2_congr fun a b _ _ => Nat.one_mul _
  have e3 : X (fun _ _ => 1) n = t4 n fun _ _ _ _ => 1 := rfl
  rw [e1, e2, e3] at h; omega
/-- the number of crossings on one page -/
theorem crossing_identity (n : Nat) : 2 * X g n + t2 n (fun a b => L g n a b * L (co g) n a b) = t2 n (fun a b => (b - a - 1) * out n a b) + t2 n fun a b => g a b * ((b - a - 1) * out n a b) := by
  have h1 := level_sum hg n
  have h2 := outer_sum hg n
  have h3 := product_sum n
  omega
end
end KPageCrossing

/-! ### OnePage -/

/-! A lower bound for the number of crossings on one page with weights that only depend on the lengths of the edges. -/
namespace KPageCrossing

/-- a product as a sum of minima -/
theorem prod_min : ∀ x y : Nat, sumN (x + y + 1) (fun i => min (min x y) (min i (x + y - i))) = x * y
  | 0, y => by
    rw [sumN_congr (G := fun _ => 0) fun i _ => by omega, sumN_zero]; simp
  | x + 1, 0 => by
    rw [sumN_congr (G := fun _ => 0) fun i _ => by omega, sumN_zero]; simp
  | x + 1, y + 1 => by
    rw [show x + 1 + (y + 1) + 1 = (x + y + 1) + 1 + 1 by omega, sumN_first]
    show _ + (sumN (x + y + 1) (fun i => min (min (x + 1) (y + 1)) (min (i + 1) (x + 1 + (y + 1) - (i + 1)))) + min (min (x + 1) (y + 1)) (min (x + y + 1 + 1) (x + 1 + (y + 1) - (x + y + 1 + 1)))) = _
    rw [sumN_congr (G := fun i => 1 + min (min x y) (min i (x + y - i))) fun i hi => by omega, sumN_add, sumN_const, prod_min x y,
      show min (min (x + 1) (y + 1)) (min 0 (x + 1 + (y + 1) - 0)) = 0 by omega, show min (min (x + 1) (y + 1)) (min (x + y + 1 + 1) (x + 1 + (y + 1) - (x + y + 1 + 1))) = 0 by omega]
    grind
/-- a sum over `i ≤ N` of a function of `min i (N - i)` -/
theorem sym_split (F : Nat → Nat) (N q : Nat) (h : 2 * q < N) :
    sumN (N + 1) (fun i => F (min i (N - i))) = 2 * sumN (q + 1) F + sumN (N - 1 - 2 * q) fun t => F (min (q + 1 + t) (N - (q + 1 + t))) := by
  rw [show N + 1 = (q + 1) + ((N - 1 - 2 * q) + (q + 1)) by omega, sumN_split, sumN_split (fun i => F (min (q + 1 + i) (N - (q + 1 + i)))),
    sumN_congr (n := q + 1) (F := fun i => F (min i (N - i))) (G := F) fun i hi => by congr 1; omega,
    sumN_congr (n := q + 1) (F := fun i => F (min (q + 1 + (N - 1 - 2 * q + i)) (N - (q + 1 + (N - 1 - 2 * q + i))))) (G := fun i => F (q + 1 - 1 - i)) fun i hi => by congr 1; omega, sumN_rev]
  omega

/-- sums over all edges -/
def SP (n i : Nat) : Nat := t2 n fun a b => i - (b - a - 1)
def SQ (n i : Nat) : Nat := t2 n fun a b => i - out n a b
def SL (g : Nat → Nat → Nat) (n i : Nat) : Nat := t2 n fun a b => i - L g n a b
/-- the weight of an edge at level `i` -/
def lev (n i a b : Nat) : Nat := min (min (b - a - 1) (out n a b)) i
def Y (g : Nat → Nat → Nat) (n i : Nat) : Nat := t2 n fun a b => g a b * lev n i a b

section
variable {g : Nat → Nat → Nat} (hg : ∀ a b, g a b ≤ 1) {n i : Nat}
include hg
/-- the inequality for the levels in the middle -/
theorem levels_middle (hi : 2 * i + 2 ≤ n) : SP n i + SQ n i ≤ SL g n i + SL (co g) n i + Y g n i := by
  have h1 := first_bound hg n i
  have h2 := second_bound (co_le g) n i (by omega)
  have h3 : t2 n (fun a b => g a b * min (b - a - 1) i) = Y g n i + t2 n fun a b => (1 - co g a b) * (i - out n a b) := by
    unfold Y
    rw [← t2_add]
    refine t2_congr fun a b hab hb => ?_
    rw [show 1 - co g a b = g a b by have := hg a b; unfold co; omega, ← Nat.mul_add]
    congr 1
    unfold lev out; omega
  unfold SP SQ SL
  omega
/-- the inequality for the levels close to 0 -/
theorem levels_low (hi : i + 2 ≤ n) : 3 * SQ n i ≤ SL g n i + SL (co g) n i := by
  have h1 := second_bound hg n i hi
  have h2 := second_bound (co_le g) n i hi
  have h3 : t2 n (fun a b => (1 - g a b) * (i - out n a b)) + t2 n (fun a b => (1 - co g a b) * (i - out n a b)) = t2 n fun a b => i - out n a b := by
    rw [← t2_add]
    refine t2_congr fun a b _ _ => ?_
    rcases bit_cases (hg a b) with h | h <;> unfold co <;> rw [h] <;> simp
  unfold SQ SL
  omega

/-- A lower bound for the crossings on one page. There is equality if the page consists of `q + 1` or `q + 2` consecutive classes of parallel edges. -/
theorem one_page (n q : Nat) (hq : 2 * q + 3 ≤ n) : sumN (q + 1) (fun i => Y g n i + 2 * SQ n i) ≤ X g n + sumN (q + 1) (SP n) := by
  have hid := crossing_identity hg n
  let A : Nat → Nat := fun j => t2 n fun a b => min (min (L g n a b) (L (co g) n a b)) j
  let B : Nat → Nat := fun j => t2 n fun a b => lev n j a b
  have e1 : t2 n (fun a b => L g n a b * L (co g) n a b) = sumN (n - 2 + 1) fun i => A (min i (n - 2 - i)) := by
    show _ = sumN (n - 2 + 1) fun i => t2 n fun a b => min (min (L g n a b) (L (co g) n a b)) (min i (n - 2 - i))
    rw [← t2_sumN]
    refine t2_congr fun a b hab hb => ?_
    rw [← prod_min, L_co hg n a b hab hb]
  have hs : ∀ a b, a < b → b < n → (b - a - 1) + out n a b = n - 2 := fun a b _ _ => by unfold out; omega
  have e2 : t2 n (fun a b => (b - a - 1) * out n a b) = sumN (n - 2 + 1) fun i => B (min i (n - 2 - i)) := by
    show _ = sumN (n - 2 + 1) fun i => t2 n fun a b => min (min (b - a - 1) (out n a b)) (min i (n - 2 - i))
    rw [← t2_sumN]
    refine t2_congr fun a b hab hb => ?_
    rw [← prod_min, hs a b hab hb]
  have e3 : t2 n (fun a b => g a b * ((b - a - 1) * out n a b)) = sumN (n - 2 + 1) fun i => Y g n (min i (n - 2 - i)) := by
    show _ = sumN (n - 2 + 1) fun i => t2 n fun a b => g a b * min (min (b - a - 1) (out n a b)) (min i (n - 2 - i))
    rw [← t2_sumN]
    refine t2_congr fun a b hab hb => ?_
    rw [sumN_mul, ← prod_min (b - a - 1), hs a b hab hb]
  rw [e1, e2, e3, sym_split A (n - 2) q (by omega), sym_split B (n - 2) q (by omega), sym_split (Y g n) (n - 2) q (by omega)] at hid
  -- the sums at level `j`
  have hA : ∀ j, 2 * j + 2 ≤ n → A j + (SL g n j + SL (co g) n j) = t2 n fun _ _ => j := by
    intro j hj
    show t2 n _ + (t2 n _ + t2 n _) = _
    rw [← t2_add, ← t2_add]
    refine t2_congr fun a b hab hb => ?_
    have := L_co hg n a b hab hb
    omega
  have hB : ∀ j, 2 * j + 2 ≤ n → B j + (SP n j + SQ n j) = t2 n fun _ _ => j := by
    intro j hj
    show t2 n _ + (t2 n _ + t2 n _) = _
    rw [← t2_add, ← t2_add]
    refine t2_congr fun a b hab hb => ?_
    have := hs a b hab hb
    unfold lev; omega
  have h1 : sumN (n - 2 - 1 - 2 * q) (fun t => A (min (q + 1 + t) (n - 2 - (q + 1 + t)))) ≤
      sumN (n - 2 - 1 - 2 * q) (fun t => B (min (q + 1 + t) (n - 2 - (q + 1 + t)))) + sumN (n - 2 - 1 - 2 * q) fun t => Y g n (min (q + 1 + t) (n - 2 - (q + 1 + t))) := by
    rw [← sumN_add]
    refine sumN_le fun t ht => ?_
    have a1 := hA (min (q + 1 + t) (n - 2 - (q + 1 + t))) (by omega)
    have a2 := hB (min (q + 1 + t) (n - 2 - (q + 1 + t))) (by omega)
    have a3 := levels_middle hg (n := n) (i := min (q + 1 + t) (n - 2 - (q + 1 + t))) (by omega)
    omega
  have h2 : sumN (q + 1) A + 2 * sumN (q + 1) (SQ n) ≤ sumN (q + 1) B + sumN (q + 1) (SP n) := by
    rw [← sumN_mul, ← sumN_add, ← sumN_add]
    refine sumN_le fun j hj => ?_
    have a1 := hA j (by omega)
    have a2 := hB j (by omega)
    have a3 := levels_low hg (n := n) (i := j) (by omega)
    omega
  rw [sumN_add, sumN_mul]
  omega
end
end KPageCrossing

/-! ### Lower -/

/-! The lower bound for `k` pages: closed forms and summation over the pages. The vertices are `0, …, n - 1` in this order. -/
namespace KPageCrossing

/-! ## Closed forms -/
theorem tri_sum (i : Nat) : ∀ m, 2 * sumN m (fun j => i - j) + (i - m) * (i - m + 1) = i * (i + 1)
  | 0 => by simp [sumN]
  | m + 1 => by
    have ih := tri_sum i m
    simp only [sumN]
    rcases Nat.lt_or_ge m i with h | h
    · obtain ⟨x, hx⟩ : ∃ x, i - m = x + 1 := ⟨i - m - 1, by omega⟩
      rw [show i - (m + 1) = x by omega, hx]
      rw [hx] at ih
      grind
    · rw [show i - (m + 1) = 0 by omega]
      rw [show i - m = 0 by omega] at ih ⊢
      omega
theorem tet_sum (i : Nat) : ∀ n, 3 * sumN n (fun m => (i - m) * (i - m + 1)) + (i - n) * (i - n + 1) * (i - n + 2) = i * (i + 1) * (i + 2)
  | 0 => by simp [sumN]
  | n + 1 => by
    have ih := tet_sum i n
    simp only [sumN]
    rcases Nat.lt_or_ge n i with h | h
    · obtain ⟨x, hx⟩ : ∃ x, i - n = x + 1 := ⟨i - n - 1, by omega⟩
      rw [show i - (n + 1) = x by omega, hx]
      rw [hx] at ih
      grind
    · rw [show i - (n + 1) = 0 by omega]
      rw [show i - n = 0 by omega] at ih ⊢
      omega
theorem SP_closed (n i : Nat) (hi : i ≤ n) : 6 * SP n i + i * (i + 1) * (i + 2) = 3 * (n * (i * (i + 1))) := by
  have h1 : 2 * SP n i + sumN n (fun m => (i - m) * (i - m + 1)) = n * (i * (i + 1)) := by
    unfold SP
    rw [t2_rows, ← sumN_mul, ← sumN_rev fun m => (i - m) * (i - m + 1), ← sumN_add, ← sumN_const]
    refine sumN_congr fun a _ => ?_
    rw [← tri_sum i (n - 1 - a)]
    congr 2
    exact sumN_congr fun j _ => by congr 1; omega
  have h2 := tet_sum i n
  rw [show i - n = 0 by omega] at h2
  omega
theorem SQ_closed (n i : Nat) (hi : i + 1 ≤ n) : 6 * SQ n i = i * (i + 1) * (i + 2) := by
  have h1 : 2 * SQ n i = sumN n fun m => (i - m) * (i - m + 1) := by
    unfold SQ
    rw [← full_rows, t2_rows, ← sumN_mul]
    refine sumN_congr fun a _ => ?_
    have h := tri_sum (i - a) (n - 1 - a)
    rw [show i - a - (n - 1 - a) = 0 by omega] at h
    rw [← h, Nat.zero_mul, Nat.add_zero]
    congr 1
    exact sumN_congr fun j _ => by omega
  have h2 := tet_sum i n
  rw [show i - n = 0 by omega] at h2
  omega
theorem edge_count (j : Nat) : ∀ n, 2 * t2 n (fun _ _ => j) = j * (n * (n - 1))
  | 0 => rfl
  | 1 => by simp [t2, sumN]
  | n + 2 => by
    rw [t2_succ, sumN_const, Nat.mul_add, edge_count j (n + 1), show n + 1 - 1 = n from rfl, show n + 2 - 1 = n + 1 from rfl]
    grind
/-- the sum of the weights of all edges at level `j` -/
theorem lev_sum (n j : Nat) (hj : 2 * j + 2 ≤ n) : t2 n (lev n j) + (SP n j + SQ n j) = t2 n fun _ _ => j := by
  unfold SP SQ
  rw [← t2_add, ← t2_add]
  refine t2_congr fun a b hab hb => ?_
  unfold lev out; omega

/-! ## `k` pages -/
theorem sum_single (F : Nat → Nat) (x : Nat) : ∀ k, sumN k (fun p => if x = p then F p else 0) = if x < k then F x else 0
  | 0 => rfl
  | k + 1 => by
    simp only [sumN, sum_single F x k]
    by_cases h : x = k
    · subst h; simp
    · by_cases h1 : x < k
      · simp [h, h1, Nat.lt_succ_of_lt h1]
      · simp [h, h1, show ¬ x < k + 1 by omega]
/-- the edges on page `p`; `col a b` is the page of the edge between `a < b` -/
def pg (col : Nat → Nat → Nat) (p a b : Nat) : Nat := if col a b = p then 1 else 0
theorem pg_le (col : Nat → Nat → Nat) (p a b : Nat) : pg col p a b ≤ 1 := by unfold pg; split <;> omega
/-- number of crossings: the edges `a c` and `b d` with `a < b < c < d` are on the same page -/
def T (col : Nat → Nat → Nat) (n : Nat) : Nat := t4 n fun a b c d => if col a c = col b d then 1 else 0

section
variable {k : Nat} (col : Nat → Nat → Nat) (hcol : ∀ a b, col a b < k)
include hcol
theorem T_pages (n : Nat) : T col n = sumN k fun p => X (pg col p) n := by
  unfold T X
  rw [← t4_sumN]
  refine t4_congr fun a b c d _ _ _ _ => ?_
  have h := sum_single (fun p => pg col p b d) (col a c) k
  rw [if_pos (hcol a c)] at h
  have e : (sumN k fun p => pg col p a c * pg col p b d) = sumN k fun p => if col a c = p then pg col p b d else 0 := by
    refine sumN_congr fun p _ => ?_
    unfold pg
    by_cases h : col a c = p <;> simp [h]
  rw [e, h]
  unfold pg
  by_cases h : col a c = col b d
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg fun h' => h h'.symm]
theorem Y_pages (n i : Nat) : (sumN k fun p => Y (pg col p) n i) = t2 n (lev n i) := by
  unfold Y
  rw [← t2_sumN]
  refine t2_congr fun a b _ _ => ?_
  have h := sum_single (fun _ => lev n i a b) (col a b) k
  rw [if_pos (hcol a b)] at h
  refine Eq.trans (sumN_congr fun p _ => ?_) h
  unfold pg
  by_cases h : col a b = p <;> simp [h]
/-- the one-page inequality, summed over the pages -/
theorem all_pages (n q : Nat) (hq : 2 * q + 3 ≤ n) : sumN (q + 1) (fun i => t2 n (lev n i) + 2 * k * SQ n i) ≤ T col n + k * sumN (q + 1) (SP n) := by
  have h := sumN_le (n := k) fun p _ => one_page (pg_le col p) n q hq
  rw [sumN_add, sumN_const, ← T_pages col hcol, sumN_comm] at h
  refine Nat.le_trans (Nat.le_of_eq ?_) h
  refine sumN_congr fun i _ => ?_
  rw [sumN_add, sumN_const, Y_pages col hcol]
  grind

/-- the bound as a polynomial in `n`, `k` and `m = q + 1` -/
theorem poly_bound (n q : Nat) (hq : 2 * q + 3 ≤ n) :
    6 * (n : Int) * (n - 1) * (q + 1) * q - 4 * (k + 1) * n * (q + 2) * (q + 1) * q + 3 * k * (q + 3) * (q + 2) * (q + 1) * q ≤ 24 * (T col n : Int) := by
  have h := all_pages col hcol n q hq
  have key : ∀ m, m ≤ q + 1 → 24 * ((sumN m (fun i => t2 n (lev n i) + 2 * k * SQ n i) : Nat) : Int) - 24 * k * ((sumN m (SP n) : Nat) : Int) =
      6 * (n : Int) * (n - 1) * m * (m - 1) - 4 * (k + 1) * n * (m + 1) * m * (m - 1) + 3 * k * (m + 2) * (m + 1) * m * (m - 1) := by
    intro m hm
    induction m with
    | zero => simp [sumN]
    | succ m ih =>
      have ih := ih (by omega)
      have a1 := SP_closed n m (by omega)
      have a2 := SQ_closed n m (by omega)
      have a3 := lev_sum n m (by omega)
      have a4 := edge_count m n
      have a5 : 2 * ((t2 n fun _ _ => m : Nat) : Int) = m * (n * (n - 1)) := by
        have : ((n - 1 : Nat) : Int) = (n : Int) - 1 := by omega
        rw [← this]; exact_mod_cast a4
      have b1 : 6 * (SP n m : Int) + m * (m + 1) * (m + 2) = 3 * (n * (m * (m + 1))) := by exact_mod_cast a1
      have b2 : 6 * (SQ n m : Int) = m * (m + 1) * (m + 2) := by exact_mod_cast a2
      have b3 : (t2 n (lev n m) : Int) + ((SP n m : Int) + SQ n m) = (t2 n fun _ _ => m : Nat) := by exact_mod_cast a3
      simp only [sumN, Int.natCast_add, Int.natCast_mul]
      generalize ((sumN m fun i => t2 n (lev n i) + 2 * k * SQ n i : Nat) : Int) = s1 at *
      generalize ((sumN m (SP n) : Nat) : Int) = s2 at *
      generalize (t2 n (lev n m) : Int) = y at *
      generalize (SP n m : Int) = p at *
      generalize (SQ n m : Int) = r at *
      generalize ((t2 n fun _ _ => m : Nat) : Int) = e at *
      generalize (n : Int) = N at *
      generalize (m : Int) = M at *
      generalize (k : Int) = K at *
      have c1 : 6 * (K * p) = K * (3 * (N * (M * (M + 1))) - M * (M + 1) * (M + 2)) := by rw [← b1]; grind
      have c2 : 6 * (K * r) = K * (M * (M + 1) * (M + 2)) := by rw [← b2]; grind
      grind
  have h1 := key (q + 1) (Nat.le_refl _)
  have h2 : ((sumN (q + 1) (fun i => t2 n (lev n i) + 2 * k * SQ n i) : Nat) : Int) ≤ (T col n : Int) + k * ((sumN (q + 1) (SP n) : Nat) : Int) := by exact_mod_cast h
  have h3 : ((q + 1 : Nat) : Int) = (q : Int) + 1 := by omega
  rw [h3] at h1
  have e : 6 * (n : Int) * (n - 1) * (q + 1) * (q + 1 - 1) - 4 * (k + 1) * n * (q + 1 + 1) * (q + 1) * (q + 1 - 1) + 3 * k * (q + 1 + 2) * (q + 1 + 1) * (q + 1) * (q + 1 - 1) =
      6 * (n : Int) * (n - 1) * (q + 1) * q - 4 * (k + 1) * n * (q + 2) * (q + 1) * q + 3 * k * (q + 3) * (q + 2) * (q + 1) * q := by grind
  rw [e] at h1
  rw [← h1]
  generalize ((sumN (q + 1) (fun i => t2 n (lev n i) + 2 * k * SQ n i) : Nat) : Int) = s1 at *
  generalize ((sumN (q + 1) (SP n) : Nat) : Int) = s2 at *
  have : 24 * (k : Int) * s2 = 24 * (k * s2) := by rw [Int.mul_assoc]
  rw [this]; omega
end
end KPageCrossing

/-! ### Formula -/

/-! The formula `Z k n` of de Klerk, Pasechnik and Salazar, and the lower bound for every `k`. -/
namespace KPageCrossing

/-- 24 times the average number of crossings of `r` consecutive classes of parallel edges -/
def strip (n r : Nat) : Nat := r * (r - 1) * (r - 2) * (2 * n - 3 - r)
def Z24 (k n : Nat) : Nat := (n % k) * strip n (n / k + 1) + (k - n % k) * strip n (n / k)

theorem strip_int (n r : Nat) (h : r ≤ n) : (strip n r : Int) = r * (r - 1) * (r - 2) * (2 * n - 3 - r) := by
  unfold strip
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ 3 ≤ r) with h1 | h1 | h1 | h1
  · subst h1; simp
  · subst h1; simp
  · subst h1; simp
  · simp only [Int.natCast_mul]
    rw [show ((r - 1 : Nat) : Int) = (r : Int) - 1 by omega, show ((r - 2 : Nat) : Int) = (r : Int) - 2 by omega, show ((2 * n - 3 - r : Nat) : Int) = 2 * (n : Int) - 3 - r by omega]

/-! ## One page -/
theorem count3 : ∀ n, 6 * t3 n (fun _ _ _ => 1) = n * (n - 1) * (n - 2)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    have h := edge_count 1 (n + 1)
    rw [t3_succ, Nat.mul_add, count3 (n + 1)]
    rw [show n + 1 - 1 = n from rfl] at h ⊢
    rw [show n + 2 - 1 = n + 1 from rfl, show n + 2 - 2 = n from rfl]
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; rfl
    · obtain ⟨x, rfl⟩ : ∃ x, n = x + 1 := ⟨n - 1, by omega⟩
      rw [show x + 1 + 1 - 2 = x by omega]
      grind
theorem count4 : ∀ n, 24 * t4 n (fun _ _ _ _ => 1) = n * (n - 1) * (n - 2) * (n - 3)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    have h := count3 (n + 1)
    rw [t4_succ, Nat.mul_add, count4 (n + 1)]
    rw [show n + 1 - 1 = n from rfl] at h ⊢
    rw [show n + 2 - 1 = n + 1 from rfl, show n + 2 - 2 = n from rfl]
    rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with h0 | h0 | h0
    · subst h0; rfl
    · subst h0; rfl
    · obtain ⟨x, rfl⟩ : ∃ x, n = x + 2 := ⟨n - 2, by omega⟩
      rw [show x + 2 + 1 - 2 = x + 1 by omega] at h ⊢
      rw [show x + 2 + 1 - 3 = x by omega, show x + 2 + 2 - 3 = x + 1 by omega]
      grind

/-! ## The lower bound -/
/-- Every drawing of `K_n` on `k` pages has at least `Z24 k n / 24` crossings. -/
theorem lower_ordered {k : Nat} (hk : 1 ≤ k) (col : Nat → Nat → Nat) (hcol : ∀ a b, col a b < k) (n : Nat) : Z24 k n ≤ 24 * T col n := by
  rcases (by omega : k = 1 ∨ 2 ≤ k) with h1 | h2
  · subst h1
    have e : T col n = t4 n fun _ _ _ _ => 1 := t4_congr fun a b c d _ _ _ _ => by
      have h1 := hcol a c
      have h2 := hcol b d
      exact if_pos (by omega)
    rw [e, count4]
    unfold Z24 strip
    rw [Nat.mod_one, Nat.div_one, Nat.zero_mul, Nat.zero_add, Nat.sub_zero, Nat.one_mul, show 2 * n - 3 - n = n - 3 by omega]
  · have hdiv := Nat.div_add_mod n k
    have hr := Nat.mod_lt n (show 0 < k by omega)
    unfold Z24
    generalize n / k = m at *
    generalize n % k = r at *
    have hmn : m ≤ n := by
      have : 1 * m ≤ k * m := Nat.mul_le_mul_right m (by omega)
      omega
    have hN : (n : Int) = k * m + r := by rw [← hdiv]; simp only [Int.natCast_add, Int.natCast_mul]
    rcases (by omega : m = 0 ∨ 1 ≤ m) with h0 | h0
    · subst h0; simp [strip]
    · rcases Nat.eq_zero_or_pos r with h3 | h3
      · subst h3
        rcases (by omega : m = 1 ∨ 2 ≤ m) with h4 | h4
        · subst h4; simp [strip]
        · obtain ⟨q, rfl⟩ : ∃ q, m = q + 2 := ⟨m - 2, by omega⟩
          have h5 : 2 * (q + 2) ≤ k * (q + 2) := Nat.mul_le_mul_right _ h2
          have h := poly_bound col hcol n q (by omega)
          have hs := strip_int n (q + 2) hmn
          apply Int.ofNat_le.1
          rw [Nat.zero_mul, Nat.zero_add, Nat.sub_zero, Int.natCast_mul, Int.natCast_mul, hs]
          refine Int.le_trans (Int.le_of_eq ?_) h
          rw [hN]
          simp only [Int.natCast_add]
          show (k : Int) * (((q : Int) + 2) * ((q : Int) + 2 - 1) * ((q : Int) + 2 - 2) * (2 * ((k : Int) * ((q : Int) + 2) + 0) - 3 - ((q : Int) + 2))) = _
          show _ = 6 * ((k : Int) * ((q : Int) + 2) + 0) * ((k : Int) * ((q : Int) + 2) + 0 - 1) * (q + 1) * q - 4 * (k + 1) * ((k : Int) * ((q : Int) + 2) + 0) * (q + 2) * (q + 1) * q + 3 * k * (q + 3) * (q + 2) * (q + 1) * q
          grind
      · obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
        have h5 : 2 * (q + 1) ≤ k * (q + 1) := Nat.mul_le_mul_right _ h2
        have h := poly_bound col hcol n q (by omega)
        have hs := strip_int n (q + 1) hmn
        have hs' := strip_int n (q + 1 + 1) (by omega)
        apply Int.ofNat_le.1
        rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, hs, hs', show ((k - r : Nat) : Int) = (k : Int) - r by omega]
        refine Int.le_trans (Int.le_of_eq ?_) h
        rw [hN]
        simp only [Int.natCast_add]
        show (r : Int) * (((q : Int) + 1 + 1) * ((q : Int) + 1 + 1 - 1) * ((q : Int) + 1 + 1 - 2) * (2 * ((k : Int) * ((q : Int) + 1) + r) - 3 - ((q : Int) + 1 + 1))) +
          ((k : Int) - r) * (((q : Int) + 1) * ((q : Int) + 1 - 1) * ((q : Int) + 1 - 2) * (2 * ((k : Int) * ((q : Int) + 1) + r) - 3 - ((q : Int) + 1))) = _
        show _ = 6 * ((k : Int) * ((q : Int) + 1) + r) * ((k : Int) * ((q : Int) + 1) + r - 1) * (q + 1) * q - 4 * (k + 1) * ((k : Int) * ((q : Int) + 1) + r) * (q + 2) * (q + 1) * q + 3 * k * (q + 3) * (q + 2) * (q + 1) * q
        grind
end KPageCrossing

/-! ### Upper -/

/-! The drawings of Damiani, D'Antona and Salemi and of de Klerk, Pasechnik and Salazar: the classes of parallel edges `a + b = s (mod n)` are divided into `k` intervals of almost equal size.
The average number of crossings over all rotations is `Z24 k n / 24`. By the lower bound every rotation has this number of crossings. -/
namespace KPageCrossing

/-! ## Counting quadruples `a < b < c < d` with `b + d = a + c + e` -/
theorem diag (F : Nat → Nat → Nat) (n e : Nat) (he : 1 ≤ e) : t2 n (fun u v => if v = u + e then F u v else 0) = sumN (n - e) fun u => F u (u + e) := by
  rw [t2_rows]
  have h : ∀ u, u < n → (sumN (n - 1 - u) fun j => if u + 1 + j = u + e then F u (u + 1 + j) else 0) = if u < n - e then F u (u + e) else 0 := by
    intro u hu
    have h1 := sum_single (fun j => F u (u + 1 + j)) (e - 1) (n - 1 - u)
    rw [show (sumN (n - 1 - u) fun j => if u + 1 + j = u + e then F u (u + 1 + j) else 0) = sumN (n - 1 - u) fun p => if e - 1 = p then F u (u + 1 + p) else 0 from
      sumN_congr fun j _ => by
        by_cases h : e - 1 = j
        · rw [if_pos h, if_pos (by omega)]
        · rw [if_neg h, if_neg (by omega)], h1, show u + 1 + (e - 1) = u + e by omega]
    by_cases h : u < n - e
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  rw [sumN_congr h]
  rcases Nat.lt_or_ge n e with h2 | h2
  · rw [show n - e = 0 by omega, sumN_congr (G := fun _ => 0) fun u _ => if_neg (Nat.not_lt_zero u), sumN_zero]; rfl
  · have h3 := sumN_split (fun u => if u < n - e then F u (u + e) else 0) (n - e) e
    rw [show n - e + e = n by omega] at h3
    rw [h3, sumN_congr (G := fun u => F u (u + e)) fun u hu => if_pos hu, sumN_congr (n := e) (G := fun _ => 0) fun u _ => if_neg (by omega), sumN_zero, Nat.add_zero]
theorem count_gt (x : Nat) : ∀ n, sumN n (fun c => if x < c then 1 else 0) = n - 1 - x
  | 0 => by simp [sumN]
  | n + 1 => by
    simp only [sumN, count_gt x n]
    split <;> omega
theorem quad3 (n e : Nat) (he : 1 ≤ e) (hn : e ≤ n) : t3 n (fun a b c => if b + n = a + c + e then 1 else 0) = (e - 1) * (n - e) := by
  have h : ∀ c, c < n → t2 c (fun a b => if b + n = a + c + e then 1 else 0) = (if n - e < c then 1 else 0) * (n - e) := by
    intro c hc
    by_cases h : n - e < c
    · have h1 := diag (fun _ _ => 1) c (c + e - n) (by omega)
      rw [sumN_const, Nat.mul_one] at h1
      rw [if_pos h, Nat.one_mul, show n - e = c - (c + e - n) by omega, ← h1]
      refine t2_congr fun a b _ _ => ?_
      by_cases h2 : b = a + (c + e - n)
      · rw [if_pos h2, if_pos (by omega)]
      · rw [if_neg h2, if_neg (by omega)]
    · rw [if_neg h, Nat.zero_mul, t2_congr (G := fun _ _ => 0) fun a b hab hb => if_neg (by omega)]
      unfold t2; simp only [sumN_zero]
  unfold t3
  rw [sumN_congr h, sumN_mul_right, count_gt]
  congr 1; omega
theorem quad4 (e : Nat) (he : 1 ≤ e) : ∀ n, 2 * t4 n (fun a b c d => if b + d = a + c + e then 1 else 0) = (e - 1) * (n - e) * (n - e - 1)
  | 0 => by simp [t4, sumN]
  | n + 1 => by
    rw [t4_succ, Nat.mul_add, quad4 e he n]
    rcases Nat.lt_or_ge n e with h | h
    · rw [t3_congr (G := fun _ _ _ => 0) fun a b c hab hbc hc => if_neg (by omega)]
      have h0 : t3 n (fun _ _ _ => 0) = 0 := by unfold t3 t2; simp only [sumN_zero]
      rw [h0, show n - e = 0 by omega, show n + 1 - e - 1 = 0 by omega]; simp
    · rw [quad3 n e he h]
      obtain ⟨x, rfl⟩ : ∃ x, n = e + x := ⟨n - e, by omega⟩
      rw [show e + x - e = x by omega, show e + x + 1 - e = x + 1 by omega, show x + 1 - 1 = x from rfl]
      rcases Nat.eq_zero_or_pos x with h1 | h1
      · subst h1; simp
      · obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
        rw [show y + 1 - 1 = y from rfl]
        generalize e - 1 = z
        grind

/-! ## Rotations -/
theorem sumN_shift (H : Nat → Nat) (n : Nat) (hn : 0 < n) : ∀ s, sumN n (fun t => H ((s + t) % n)) = sumN n H
  | 0 => sumN_congr fun t ht => by rw [Nat.zero_add, Nat.mod_eq_of_lt ht]
  | s + 1 => by
    rw [← sumN_shift H n hn s]
    have h1 := sumN_first (fun t => H ((s + t) % n)) n
    have h2 : sumN (n + 1) (fun t => H ((s + t) % n)) = sumN n (fun t => H ((s + t) % n)) + H ((s + n) % n) := rfl
    have h3 : (s + n) % n = (s + 0) % n := by rw [Nat.add_mod_right, Nat.add_zero]
    rw [h3] at h2
    have h4 : sumN n (fun t => H ((s + 1 + t) % n)) = sumN n fun i => H ((s + (i + 1)) % n) := sumN_congr fun t _ => by rw [show s + 1 + t = s + (t + 1) by omega]
    omega
section
variable (B : Nat → Nat)
/-- `u` and `v` have the same value -/
def same (u v : Nat) : Nat := if B u = B v then 1 else 0
theorem same_symm (u v : Nat) : same B u v = same B v u := by
  unfold same
  by_cases h : B u = B v
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg fun h' => h h'.symm]
theorem mul_ite_add (s : Nat) (P Q : Prop) [Decidable P] [Decidable Q] : s * ((if P then 1 else 0) + if Q then 1 else 0) = (if P then s else 0) + if Q then s else 0 := by
  split <;> split <;> omega
theorem cyclic_pairs (n e : Nat) (h0 : 0 < e) (h1 : e < n) :
    sumN n (fun u => same B u ((u + e) % n)) = t2 n fun u v => same B u v * ((if v = u + e then 1 else 0) + if v = u + (n - e) then 1 else 0) := by
  have e1 : t2 n (fun u v => same B u v * ((if v = u + e then 1 else 0) + if v = u + (n - e) then 1 else 0)) =
      t2 n (fun u v => if v = u + e then same B u v else 0) + t2 n fun u v => if v = u + (n - e) then same B u v else 0 := by
    rw [← t2_add]
    exact t2_congr fun u v _ _ => mul_ite_add _ _ _
  rw [e1, diag _ _ _ h0, diag _ _ _ (by omega), show n - (n - e) = e by omega]
  have h2 := sumN_split (fun u => same B u ((u + e) % n)) (n - e) e
  rw [show n - e + e = n by omega] at h2
  rw [h2]
  congr 1
  · exact sumN_congr fun u hu => by rw [Nat.mod_eq_of_lt (by omega)]
  · refine sumN_congr fun u hu => ?_
    rw [show n - e + u + e = u + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), same_symm, show n - e + u = u + (n - e) by omega]
/-- the rotated drawing -/
def rotd (n t a b : Nat) : Nat := B ((a + b + t) % n)
theorem t4_t2 (n m : Nat) (F : Nat → Nat → Nat → Nat → Nat → Nat → Nat) : t4 n (fun a b c d => t2 m fun u v => F u v a b c d) = t2 m fun u v => t4 n (F u v) := by
  show t4 n (fun a b c d => sumN m fun v => sumN v fun u => F u v a b c d) = sumN m fun v => sumN v fun u => t4 n (F u v)
  rw [t4_sumN]
  exact sumN_congr fun v _ => t4_sumN _ _ _
theorem t4_mul (n c : Nat) (F : Nat → Nat → Nat → Nat → Nat) : t4 n (fun a b c' d => c * F a b c' d) = c * t4 n F := by simp only [t4, t3_mul, sumN_mul]
/-- the sum of the numbers of crossings over all rotations -/
theorem rotations (n : Nat) : 2 * sumN n (fun t => T (rotd B n t) n) = n * t2 n fun u v => same B u v * ((v - u - 1) * (n - 1 - (v - u))) := by
  have h1 : sumN n (fun t => T (rotd B n t) n) = t4 n fun a b c d => t2 n fun u v => same B u v * ((if v = u + (b + d - (a + c)) then 1 else 0) + if v = u + (n - (b + d - (a + c))) then 1 else 0) := by
    show sumN n (fun t => t4 n fun a b c d => if rotd B n t a c = rotd B n t b d then 1 else 0) = _
    rw [← t4_sumN]
    refine t4_congr fun a b c d hab hbc hcd hd => ?_
    rw [← cyclic_pairs B n _ (by omega) (by omega), ← sumN_shift (fun u => same B u ((u + (b + d - (a + c))) % n)) n (by omega) (a + c)]
    refine sumN_congr fun t _ => ?_
    unfold rotd same
    rw [show (b + d + t) % n = ((a + c + t) % n + (b + d - (a + c))) % n by rw [Nat.mod_add_mod]; congr 1; omega]
  rw [h1, t4_t2, ← t2_mul, ← t2_mul]
  refine t2_congr fun u v huv hv => ?_
  rw [t4_mul, t4_add]
  have a1 : t4 n (fun a b c d => if v = u + (b + d - (a + c)) then 1 else 0) = t4 n fun a b c d => if b + d = a + c + (v - u) then 1 else 0 := by
    refine t4_congr fun a b c d hab hbc hcd hd => ?_
    by_cases h : v = u + (b + d - (a + c))
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  have a2 : t4 n (fun a b c d => if v = u + (n - (b + d - (a + c))) then 1 else 0) = t4 n fun a b c d => if b + d = a + c + (n - (v - u)) then 1 else 0 := by
    refine t4_congr fun a b c d hab hbc hcd hd => ?_
    by_cases h : v = u + (n - (b + d - (a + c)))
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  have q1 := quad4 (v - u) (by omega) n
  have q2 := quad4 (n - (v - u)) (by omega) n
  rw [a1, a2]
  generalize t4 n (fun a b c d => if b + d = a + c + (v - u) then 1 else 0) = x at *
  generalize t4 n (fun a b c d => if b + d = a + c + (n - (v - u)) then 1 else 0) = y at *
  obtain ⟨p, hp⟩ : ∃ p, v - u = p + 1 := ⟨v - u - 1, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q, n - (v - u) = q + 1 := ⟨n - (v - u) - 1, by omega⟩
  rw [show n - (n - (v - u)) = v - u by omega, hq, hp] at q2
  rw [hp, show n - (p + 1) = q + 1 by omega] at q1
  rw [hp, show n - 1 - (p + 1) = q by omega, show n = p + q + 2 by omega]
  simp only [Nat.add_sub_cancel] at q1 q2 ⊢
  generalize same B u v = s
  have : 2 * (x + y) = (p + q + 2) * (p * q) := by grind
  rw [Nat.mul_left_comm, this]; grind
end

/-! ## The blocks -/
/-- the pairs inside one block of size `r` -/
theorem one_block (n : Nat) : ∀ r, r ≤ n → 12 * t2 r (fun u v => (v - u - 1) * (n - 1 - (v - u))) = strip n r := by
  have h1 : ∀ r, r + 1 ≤ n → 6 * ((sumN r (fun j => j * (n - 2 - j)) : Nat) : Int) = r * (r - 1) * (3 * n - 5 - 2 * r) := by
    intro r hr
    induction r with
    | zero => simp [sumN]
    | succ r ih =>
      have ih := ih (by omega)
      simp only [sumN, Int.natCast_add, Int.natCast_mul]
      rw [show ((n - 2 - r : Nat) : Int) = (n : Int) - 2 - r by omega]
      show 6 * (((sumN r fun j => j * (n - 2 - j) : Nat) : Int) + r * ((n : Int) - 2 - r)) = ((r : Int) + 1) * ((r : Int) + 1 - 1) * (3 * n - 5 - 2 * ((r : Int) + 1))
      generalize ((sumN r fun j => j * (n - 2 - j) : Nat) : Int) = s at *
      grind
  intro r hr
  apply Int.ofNat_inj.1
  induction r with
  | zero => simp [t2, sumN, strip]
  | succ r ih =>
    have ih := ih (by omega)
    have h2 := h1 r hr
    have e : (sumN r fun u => (r - u - 1) * (n - 1 - (r - u))) = sumN r fun j => j * (n - 2 - j) := by
      rw [← sumN_rev fun j => j * (n - 2 - j)]
      exact sumN_congr fun u hu => by congr 1 <;> omega
    rw [t2_succ, e]
    rw [strip_int n r (by omega)] at ih
    rw [strip_int n (r + 1) hr]
    simp only [Int.natCast_mul, Int.natCast_add] at ih ⊢
    show (12 : Int) * _ = ((r : Int) + 1) * ((r : Int) + 1 - 1) * ((r : Int) + 1 - 2) * (2 * n - 3 - ((r : Int) + 1))
    have ih' : (12 : Int) * ((t2 r fun u v => (v - u - 1) * (n - 1 - (v - u)) : Nat) : Int) = r * (r - 1) * (r - 2) * (2 * n - 3 - r) := ih
    generalize ((t2 r fun u v => (v - u - 1) * (n - 1 - (v - u)) : Nat) : Int) = x at *
    generalize ((sumN r fun j => j * (n - 2 - j) : Nat) : Int) = y at *
    grind

section
variable (k n : Nat)
/-- first element of block `p` -/
def start (p : Nat) : Nat := p * (n / k) + min p (n % k)
def size (p : Nat) : Nat := if p < n % k then n / k + 1 else n / k
theorem start_succ (p : Nat) : start k n (p + 1) = start k n p + size k n p := by
  unfold start size
  rw [Nat.succ_mul]
  split <;> omega
theorem start_mono {p q : Nat} (h : p ≤ q) : start k n p ≤ start k n q := by
  unfold start
  have := Nat.mul_le_mul_right (n / k) h
  omega
theorem start_last (hk : 0 < k) : start k n k = n := by
  unfold start
  have h1 := Nat.div_add_mod n k
  have h2 := Nat.mod_lt n hk
  omega
/-- number of the block that contains `u` -/
def blk (u : Nat) : Nat := sumN k fun p => if start k n (p + 1) ≤ u then 1 else 0
theorem blk_eq {p u : Nat} (hp : p < k) (h1 : start k n p ≤ u) (h2 : u < start k n (p + 1)) : blk k n u = p := by
  unfold blk
  rw [sumN_congr (G := fun q => if q < p then 1 else 0) fun q _ => ?_, count_lt]
  · omega
  · by_cases h : q < p
    · have := start_mono k n (show q + 1 ≤ p by omega)
      rw [if_pos h, if_pos (by omega)]
    · have := start_mono k n (show p + 1 ≤ q + 1 by omega)
      rw [if_neg h, if_neg (by omega)]
theorem blk_lt {p u : Nat} (h : u < start k n p) : blk k n u < p := by
  have h0 : 0 < p := by
    rcases Nat.eq_zero_or_pos p with h1 | h1
    · subst h1; simp [start] at h
    · exact h1
  have h1 : blk k n u ≤ sumN k fun q => if q < p - 1 then 1 else 0 := by
    refine sumN_le fun q _ => ?_
    by_cases h2 : q < p - 1
    · rw [if_pos h2]; split <;> omega
    · have := start_mono k n (show p ≤ q + 1 by omega)
      rw [if_neg h2, if_neg (by omega)]
  rw [count_lt] at h1; omega
/-- the pairs in the same block, for the first `p` blocks -/
theorem blocks (w : Nat → Nat) : ∀ p, p ≤ k → t2 (start k n p) (fun u v => same (blk k n) u v * w (v - u)) = sumN p fun q => t2 (size k n q) fun u v => w (v - u)
  | 0, _ => by simp [start, t2, sumN]
  | p + 1, hp => by
    have ih := blocks w p (by omega)
    have h : ∀ m, m ≤ size k n p → t2 (start k n p + m) (fun u v => same (blk k n) u v * w (v - u)) = t2 (start k n p) (fun u v => same (blk k n) u v * w (v - u)) + t2 m fun u v => w (v - u) := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ihm =>
        have hs := start_succ k n p
        have b1 : blk k n (start k n p + m) = p := blk_eq k n (by omega) (by omega) (by omega)
        rw [← Nat.add_assoc, t2_succ, ihm (by omega), t2_succ, sumN_split, sumN_congr (n := start k n p) (G := fun _ => 0) fun u hu => ?_, sumN_zero, Nat.zero_add, Nat.add_assoc]
        · congr 2
          refine sumN_congr fun u hu => ?_
          have b2 : blk k n (start k n p + u) = p := blk_eq k n (by omega) (by omega) (by omega)
          unfold same
          rw [b1, b2, if_pos rfl, Nat.one_mul]
          congr 1; omega
        · have b2 := blk_lt k n hu
          unfold same
          rw [b1, if_neg (by omega), Nat.zero_mul]
    rw [start_succ, h _ (Nat.le_refl _), ih]; rfl
theorem size_sum (F : Nat → Nat) (hk : 0 < k) : sumN k (fun p => F (size k n p)) = n % k * F (n / k + 1) + (k - n % k) * F (n / k) := by
  have hr := Nat.mod_lt n hk
  have h := sumN_split (fun p => F (size k n p)) (n % k) (k - n % k)
  rw [show n % k + (k - n % k) = k by omega] at h
  rw [h, sumN_congr (n := n % k) (G := fun _ => F (n / k + 1)) fun p hp => by unfold size; rw [if_pos hp],
    sumN_congr (n := k - n % k) (G := fun _ => F (n / k)) fun p _ => by unfold size; rw [if_neg (by omega)], sumN_const, sumN_const]
theorem size_le (hk : 0 < k) {p : Nat} (hp : p < k) : size k n p ≤ n := by
  have h1 := start_succ k n p
  have h2 := start_mono k n (show p + 1 ≤ k by omega)
  rw [start_last k n hk] at h2; omega

/-- all rotations together have `n * Z24 k n / 24` crossings -/
theorem rotations_sum (hk : 0 < k) : 24 * sumN n (fun t => T (rotd (blk k n) n t) n) = n * Z24 k n := by
  have h1 := rotations (blk k n) n
  have h2 := blocks k n (fun x => (x - 1) * (n - 1 - x)) k (Nat.le_refl k)
  rw [start_last k n hk] at h2
  have h3 : 12 * (sumN k fun q => t2 (size k n q) fun u v => (v - u - 1) * (n - 1 - (v - u))) = Z24 k n := by
    unfold Z24
    rw [← size_sum k n (strip n) hk, ← sumN_mul]
    exact sumN_congr fun p hp => one_block n _ (size_le k n hk hp)
  rw [← h3, show (24 : Nat) = 12 * 2 from rfl, Nat.mul_assoc, h1]
  have h4 : t2 n (fun u v => same (blk k n) u v * ((v - u - 1) * (n - 1 - (v - u)))) = sumN k fun q => t2 (size k n q) fun u v => (v - u - 1) * (n - 1 - (v - u)) := h2
  rw [h4, Nat.mul_left_comm]
/-- the drawing has the number of crossings of the lower bound -/
theorem upper_ordered (hk : 0 < k) : 24 * T (rotd (blk k n) n 0) n = Z24 k n := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; simp [T, t4, sumN, Z24, strip, Nat.zero_div, Nat.zero_mod]
  · have hb : ∀ t a b, rotd (blk k n) n t a b < k := fun t a b => blk_lt k n (by rw [start_last k n hk]; exact Nat.mod_lt _ h0)
    have h1 := rotations_sum k n hk
    have h2 : ∀ t, Z24 k n ≤ 24 * T (rotd (blk k n) n t) n := fun t => lower_ordered hk _ (hb t) n
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h3 := sumN_first (fun t => 24 * T (rotd (blk k (m + 1)) (m + 1) t) (m + 1)) m
    rw [sumN_mul, h1] at h3
    have h4 := sumN_le (n := m) (F := fun _ => Z24 k (m + 1)) (G := fun i => 24 * T (rotd (blk k (m + 1)) (m + 1) (i + 1)) (m + 1)) fun i _ => h2 (i + 1)
    rw [sumN_const] at h4
    rw [Nat.succ_mul] at h3
    have h5 := h2 0
    omega
end
end KPageCrossing

/-! ### Order -/

/-! Drawings with arbitrary positions of the vertices: sorted by their positions, the vertices become `0, …, n - 1`. -/
namespace KPageCrossing

/-! ## The full sum over four vertices -/
theorem sumN_ite (n : Nat) (P : Prop) [Decidable P] (F : Nat → Nat) : sumN n (fun i => if P then F i else 0) = if P then sumN n F else 0 := by
  by_cases h : P
  · simp only [h, ite_true]
  · simp only [h, ite_false, sumN_zero]
theorem sumN_lt (F : Nat → Nat) (b n : Nat) (h : b ≤ n) : sumN n (fun a => if a < b then F a else 0) = sumN b F := by
  have h1 := sumN_split (fun a => if a < b then F a else 0) b (n - b)
  rw [show b + (n - b) = n by omega] at h1
  rw [h1, sumN_congr (n := b) (G := F) fun a ha => if_pos ha, sumN_congr (n := n - b) (G := fun _ => 0) fun a _ => if_neg (by omega), sumN_zero, Nat.add_zero]
theorem swap3 (n : Nat) (G : Nat → Nat → Nat → Nat) : (sumN n fun a => sumN n fun b => sumN n fun c => G a b c) = sumN n fun c => sumN n fun b => sumN n fun a => G a b c := by
  rw [sumN_congr fun a _ => sumN_comm n n (G a), sumN_comm]
  exact sumN_congr fun c _ => sumN_comm n n fun a b => G a b c
theorem swap4 (n : Nat) (G : Nat → Nat → Nat → Nat → Nat) : (sumN n fun a => sumN n fun b => sumN n fun c => sumN n fun d => G a b c d) = sumN n fun d => sumN n fun c => sumN n fun b => sumN n fun a => G a b c d := by
  rw [sumN_congr fun a _ => swap3 n (G a), sumN_comm]
  refine sumN_congr fun d _ => ?_
  rw [sumN_comm]
  exact sumN_congr fun c _ => sumN_comm n n fun a b => G a b c d
theorem full4 (n : Nat) (F : Nat → Nat → Nat → Nat → Nat) :
    (sumN n fun a => sumN n fun b => sumN n fun c => sumN n fun d => if a < b ∧ b < c ∧ c < d then F a b c d else 0) = t4 n F := by
  rw [swap4 n fun a b c d => if a < b ∧ b < c ∧ c < d then F a b c d else 0]
  unfold t4 t3 t2
  refine sumN_congr fun d hd => ?_
  rw [← sumN_lt _ d n (by omega)]
  refine sumN_congr fun c hc => ?_
  rw [← sumN_lt _ c n (by omega), ← sumN_ite]
  refine sumN_congr fun b hb => ?_
  rw [← sumN_lt _ b n (by omega), ← sumN_ite, ← sumN_ite]
  refine sumN_congr fun a ha => ?_
  by_cases h1 : a < b <;> by_cases h2 : b < c <;> by_cases h3 : c < d <;> simp [h1, h2, h3]

/-! ## Sorting -/
theorem sum_list {α : Type} (x : α) (F : α → Nat) : ∀ l : List α, (l.map F).sum = sumN l.length fun i => F (l.getD i x)
  | [] => rfl
  | a :: l => by
    rw [List.map_cons, List.sum_cons, sum_list x F l, List.length_cons, sumN_first]
    rfl
theorem sumFin_val (n : Nat) (F : Nat → Nat) : (sumFin n fun i => F i.val) = sumN n F := by
  unfold sumFin
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; rfl
  · rw [sum_list (⟨0, h⟩ : Fin n), List.length_finRange]
    refine sumN_congr fun i hi => ?_
    simp [List.getD, hi]
/-- the vertices in the order of their positions -/
theorem sorted {n : Nat} (h0 : 0 < n) (pos : Fin n → Nat) (inj : ∀ i j, pos i = pos j → i = j) :
    ∃ s : Nat → Fin n, (∀ F : Fin n → Nat, sumFin n F = sumN n fun i => F (s i)) ∧ ∀ i j, i < n → j < n → (pos (s i) < pos (s j) ↔ i < j) := by
  let le : Fin n → Fin n → Bool := fun i j => decide (pos i ≤ pos j)
  have hp : ((List.finRange n).mergeSort le).Perm (List.finRange n) := List.mergeSort_perm _ _
  have hs : ((List.finRange n).mergeSort le).Pairwise fun i j => le i j = true := List.pairwise_mergeSort
    (fun a b c h1 h2 => by simp only [le, decide_eq_true_eq] at *; omega) (fun a b => by simp only [le, Bool.or_eq_true, decide_eq_true_eq]; omega) _
  have hn : ((List.finRange n).mergeSort le).Nodup := hp.nodup_iff.2 (List.nodup_finRange n)
  generalize (List.finRange n).mergeSort le = l at *
  have hlen : l.length = n := by rw [hp.length_eq, List.length_finRange]
  have get : ∀ i (h : i < l.length), l.getD i ⟨0, h0⟩ = l[i] := fun i h => by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
  have lt : ∀ i j, i < j → j < n → pos (l.getD i ⟨0, h0⟩) < pos (l.getD j ⟨0, h0⟩) := by
    intro i j hij hj
    have hi' : i < l.length := by omega
    have hj' : j < l.length := by omega
    rw [get i hi', get j hj']
    have h1 := List.pairwise_iff_getElem.1 hs i j hi' hj' hij
    have h2 := List.pairwise_iff_getElem.1 hn i j hi' hj' hij
    simp only [le, decide_eq_true_eq] at h1
    rcases Nat.lt_or_eq_of_le h1 with h3 | h3
    · exact h3
    · exact absurd (inj _ _ h3) h2
  refine ⟨fun i => l.getD i ⟨0, h0⟩, fun F => ?_, fun i j hi hj => ⟨fun h => ?_, fun h => lt i j h hj⟩⟩
  · unfold sumFin
    rw [← (hp.map F).sum_nat, sum_list ⟨0, h0⟩, hlen]
  · rcases (by omega : i < j ∨ i = j ∨ j < i) with h1 | h1 | h1
    · exact h1
    · subst h1; exact absurd h (Nat.lt_irrefl _)
    · exact absurd h (Nat.lt_asymm (lt j i h1 hi))

/-- the number of crossings of a drawing after sorting -/
theorem ordered {n k : Nat} (D : BookDrawing n k) (s : Nat → Fin n) (h1 : ∀ F : Fin n → Nat, sumFin n F = sumN n fun i => F (s i))
    (h2 : ∀ i j, i < n → j < n → (D.pos (s i) < D.pos (s j) ↔ i < j)) : crossings D = T (fun a b => (D.page (s a) (s b)).val) n := by
  unfold crossings T
  simp only [h1]
  rw [← full4]
  refine sumN_congr fun a ha => sumN_congr fun b hb => sumN_congr fun c hc => sumN_congr fun d hd => ?_
  have e : (D.pos (s a) < D.pos (s b) ∧ D.pos (s b) < D.pos (s c) ∧ D.pos (s c) < D.pos (s d)) ↔ a < b ∧ b < c ∧ c < d := by
    rw [h2 a b ha hb, h2 b c hb hc, h2 c d hc hd]
  by_cases h3 : a < b ∧ b < c ∧ c < d
  · rw [if_pos h3]
    by_cases h4 : D.page (s a) (s c) = D.page (s b) (s d)
    · rw [if_pos ⟨e.2 h3, h4⟩, if_pos (congrArg Fin.val h4)]
    · rw [if_neg fun h => h4 h.2, if_neg fun h => h4 (Fin.ext h)]
  · rw [if_neg h3, if_neg fun h => h3 (e.1 h.1)]
end KPageCrossing

/-! ### Weights -/

namespace KPageCrossing

/-- closed forms of the constants in `one_page` -/
theorem constants (n : Nat) : ∀ m, m ≤ n → 24 * sumN m (SP n) + 3 * ((m + 2) * (m + 1) * m * (m - 1)) = 4 * n * ((m + 1) * m * (m - 1)) + 48 * sumN m (SQ n) := by
  intro m hm
  induction m with
  | zero => simp [sumN]
  | succ m ih =>
    have ih := ih (by omega)
    have a1 := SP_closed n m (by omega)
    have a2 := SQ_closed n m (by omega)
    simp only [sumN, Nat.add_sub_cancel]
    generalize sumN m (SP n) = s1 at *
    generalize sumN m (SQ n) = s2 at *
    generalize SP n m = p at *
    generalize SQ n m = r at *
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; grind
    · obtain ⟨x, rfl⟩ : ∃ x, m = x + 1 := ⟨m - 1, by omega⟩
      rw [Nat.add_sub_cancel] at ih
      grind
/-! ## Equality for consecutive classes of parallel edges -/
/-- the classes `0, …, r - 1` get the number `0`, all other classes get different numbers -/
def mark (r u : Nat) : Nat := if u < r then 0 else u
/-- the graph with the classes `a + b + t = 0, …, r - 1 (mod n)` -/
def cls (n r t a b : Nat) : Nat := if (a + b + t) % n < r then 1 else 0
theorem add_mod_ne {n x e : Nat} (h0 : 0 < e) (h1 : e < n) : x % n ≠ (x + e) % n := by
  intro h
  have h2 := Nat.mod_lt x (show 0 < n by omega)
  rw [Nat.add_mod, Nat.mod_eq_of_lt h1] at h
  generalize x % n = y at *
  rcases Nat.lt_or_ge (y + e) n with h3 | h3
  · rw [Nat.mod_eq_of_lt h3] at h; omega
  · rw [Nat.mod_eq_sub_mod h3, Nat.mod_eq_of_lt (by omega)] at h; omega
theorem cls_crossings (n r t : Nat) : X (cls n r t) n = T (rotd (mark r) n t) n := by
  unfold X T
  refine t4_congr fun a b c d hab hbc hcd hd => ?_
  unfold cls rotd mark
  have hne := add_mod_ne (n := n) (x := a + c + t) (e := b + d - (a + c)) (by omega) (by omega)
  rw [show a + c + t + (b + d - (a + c)) = b + d + t by omega] at hne
  generalize (a + c + t) % n = x at *
  generalize (b + d + t) % n = y at *
  by_cases h1 : x < r
  · by_cases h2 : y < r
    · rw [if_pos h1, if_pos h2, if_pos h1, if_pos h2, if_pos rfl]
    · rw [if_pos h1, if_neg h2, if_pos h1, if_neg h2, if_neg (by omega)]
  · by_cases h2 : y < r
    · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2, if_neg (by omega)]
    · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2, if_neg hne]
/-- the numbers of crossings of all rotations together -/
theorem cls_crossings_sum (n r : Nat) (hr : r ≤ n) : 24 * sumN n (fun t => X (cls n r t) n) = n * strip n r := by
  have h := rotations (mark r) n
  have e : t2 n (fun u v => same (mark r) u v * ((v - u - 1) * (n - 1 - (v - u)))) = t2 r fun u v => (v - u - 1) * (n - 1 - (v - u)) := by
    have e1 : ∀ m, t2 (r + m) (fun u v => same (mark r) u v * ((v - u - 1) * (n - 1 - (v - u)))) = t2 r fun u v => (v - u - 1) * (n - 1 - (v - u)) := by
      intro m
      induction m with
      | zero =>
        refine t2_congr fun u v huv hv => ?_
        unfold same mark
        rw [if_pos (show u < r by omega), if_pos (show v < r from hv), if_pos rfl, Nat.one_mul]
      | succ m ih =>
        rw [← Nat.add_assoc, t2_succ, ih, sumN_congr (G := fun _ => 0) fun u hu => ?_, sumN_zero, Nat.add_zero]
        unfold same mark
        rw [if_neg (show ¬ r + m < r by omega)]
        by_cases h1 : u < r
        · rw [if_pos h1, if_neg (by omega), Nat.zero_mul]
        · rw [if_neg h1, if_neg (by omega), Nat.zero_mul]
    have := e1 (n - r)
    rwa [show r + (n - r) = n by omega] at this
  rw [e] at h
  rw [sumN_congr fun t _ => cls_crossings n r t, ← one_block n r hr, show (24 : Nat) = 12 * 2 from rfl, Nat.mul_assoc, h, Nat.mul_left_comm]
/-- the weights of all rotations together -/
theorem cls_weight_sum (n r i : Nat) (hr : r ≤ n) : sumN n (fun t => Y (cls n r t) n i) = r * t2 n (lev n i) := by
  unfold Y
  rw [← t2_sumN, ← t2_mul]
  refine t2_congr fun a b hab hb => ?_
  rw [sumN_mul_right]
  congr 1
  unfold cls
  rw [sumN_shift (fun u => if u < r then 1 else 0) n (by omega) (a + b), count_lt]; omega
/-- the sum of the weights of all edges of the complete graph -/
theorem all_weights (n : Nat) : ∀ m, 2 * m ≤ n → 24 * (sumN m fun i => t2 n (lev n i)) + 4 * n * ((m + 1) * m * (m - 1)) = 6 * (n * (n - 1)) * (m * (m - 1)) := by
  intro m hm
  induction m with
  | zero => simp [sumN]
  | succ m ih =>
    have ih := ih (by omega)
    have a1 := SP_closed n m (by omega)
    have a2 := SQ_closed n m (by omega)
    have a3 := lev_sum n m (by omega)
    have a4 := edge_count m n
    simp only [sumN, Nat.add_sub_cancel]
    generalize sumN m (fun i => t2 n (lev n i)) = s1 at *
    generalize t2 n (lev n m) = l at *
    generalize (t2 n fun _ _ => m) = c at *
    generalize SP n m = p at *
    generalize SQ n m = r at *
    generalize n * (n - 1) = w at *
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; grind
    · obtain ⟨x, rfl⟩ : ∃ x, m = x + 1 := ⟨m - 1, by omega⟩
      rw [Nat.add_sub_cancel] at ih
      grind
theorem eq_of_sum_eq {F G : Nat → Nat} : ∀ n, (∀ i, i < n → F i ≤ G i) → sumN n F = sumN n G → ∀ i, i < n → F i = G i
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, h, h', i, hi => by
    have h1 := sumN_le (n := n) fun i hi => h i (by omega)
    have h2 := h n (by omega)
    have h3 : sumN n F + F n = sumN n G + G n := h'
    rcases Nat.lt_or_ge i n with h4 | h4
    · exact eq_of_sum_eq n (fun i hi => h i (by omega)) (by omega) i h4
    · rw [show i = n by omega]; omega
theorem sharp_identity (n m r : Int) (h : r = m ∨ r = m + 1) : r * (6 * (n * (n - 1)) * (m * (m - 1)) - 4 * n * ((m + 1) * m * (m - 1))) + n * (3 * ((m + 2) * (m + 1) * m * (m - 1))) =
    n * (r * (r - 1) * (r - 2) * (2 * n - 3 - r)) + n * (4 * n * ((m + 1) * m * (m - 1))) := by
  rcases h with rfl | rfl <;> grind
theorem cls_equal {n m r : Nat} (h1 : 1 ≤ m) (h2 : 2 * m + 1 ≤ n) (hr : r = m ∨ r = m + 1) {t : Nat} (ht : t < n) :
    24 * sumN m (Y (cls n r t) n) + 3 * ((m + 2) * (m + 1) * m * (m - 1)) = 24 * X (cls n r t) n + 4 * n * ((m + 1) * m * (m - 1)) := by
  refine eq_of_sum_eq (F := fun t => 24 * sumN m (Y (cls n r t) n) + 3 * ((m + 2) * (m + 1) * m * (m - 1))) (G := fun t => 24 * X (cls n r t) n + 4 * n * ((m + 1) * m * (m - 1))) n ?_ ?_ t ht
  · intro t _
    obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
    have h := one_page (g := cls n r t) (fun a b => by unfold cls; split <;> omega) n q (by omega)
    have c := constants n (q + 1) (by omega)
    rw [sumN_add, sumN_mul] at h
    show 24 * sumN (q + 1) (Y (cls n r t) n) + _ ≤ _
    have e : (sumN (q + 1) fun i => Y (cls n r t) n i) = sumN (q + 1) (Y (cls n r t) n) := rfl
    omega
  · have b1 := cls_crossings_sum n r (by omega)
    have b2 : (sumN n fun t => sumN m (Y (cls n r t) n)) = r * sumN m fun i => t2 n (lev n i) := by
      rw [sumN_comm, ← sumN_mul]
      exact sumN_congr fun i _ => cls_weight_sum n r i (by omega)
    have b3 := all_weights n m (by omega)
    have d1 : (sumN n fun t => 24 * sumN m (Y (cls n r t) n) + 3 * ((m + 2) * (m + 1) * m * (m - 1))) = 24 * (sumN n fun t => sumN m (Y (cls n r t) n)) + n * (3 * ((m + 2) * (m + 1) * m * (m - 1))) := by
      rw [sumN_add, sumN_const]; congr 1; exact sumN_mul n 24 _
    have d2 : (sumN n fun t => 24 * X (cls n r t) n + 4 * n * ((m + 1) * m * (m - 1))) = 24 * (sumN n fun t => X (cls n r t) n) + n * (4 * n * ((m + 1) * m * (m - 1))) := by
      rw [sumN_add, sumN_const]; congr 1; exact sumN_mul n 24 _
    rw [d1, d2, b1, b2]
    generalize (sumN m fun i => t2 n (lev n i)) = x at *
    have b4 := sharp_identity n m r (by omega)
    have b5 := strip_int n r (by omega)
    have c1 : ((m - 1 : Nat) : Int) = (m : Int) - 1 := by omega
    have c2 : ((n - 1 : Nat) : Int) = (n : Int) - 1 := by omega
    have b3' : 24 * (x : Int) + 4 * n * ((m + 1) * m * (m - 1)) = 6 * (n * (n - 1)) * (m * (m - 1)) := by rw [← c1, ← c2]; exact_mod_cast b3
    apply Int.ofNat_inj.1
    simp only [Int.natCast_add, Int.natCast_mul, b5, c1]
    rw [← b3'] at b4
    show 24 * ((r : Int) * x) + n * (3 * (((m : Int) + 2) * (m + 1) * m * (m - 1))) = n * ((r : Int) * (r - 1) * (r - 2) * (2 * n - 3 - r)) + n * (4 * n * (((m : Int) + 1) * m * (m - 1)))
    grind
end KPageCrossing

/-! ### Rotate -/

/-! Rotating a drawing on the circle changes neither the number of crossings nor the weights.
A page is now a symmetric function `h` with period `n` in both arguments, and the vertices `a` and `a + n` are the same. -/
namespace KPageCrossing

/-! ## The first element of a sum -/
theorem t2_first (F : Nat → Nat → Nat) : ∀ n, t2 (n + 1) F = t2 n (fun a b => F (a + 1) (b + 1)) + sumN n fun b => F 0 (b + 1)
  | 0 => by simp [t2, sumN]
  | n + 1 => by
    rw [t2_succ, t2_first F n, t2_succ, sumN_first fun a => F a (n + 1)]
    simp only [sumN]; omega
theorem t3_first (F : Nat → Nat → Nat → Nat) : ∀ n, t3 (n + 1) F = t3 n (fun a b c => F (a + 1) (b + 1) (c + 1)) + t2 n fun b c => F 0 (b + 1) (c + 1)
  | 0 => by simp [t3, t2, sumN]
  | n + 1 => by
    rw [t3_succ, t3_first F n, t3_succ, t2_first fun a b => F a b (n + 1), t2_succ]
    omega
theorem t4_first (F : Nat → Nat → Nat → Nat → Nat) : ∀ n, t4 (n + 1) F = t4 n (fun a b c d => F (a + 1) (b + 1) (c + 1) (d + 1)) + t3 n fun b c d => F 0 (b + 1) (c + 1) (d + 1)
  | 0 => by simp [t4, t3, sumN]
  | n + 1 => by
    rw [t4_succ, t4_first F n, t4_succ, t3_first fun a b c => F a b c (n + 1), t3_succ]
    omega

/-- a page on the circle: `h a b = 1` if the vertices `a` and `b` are joined by a diagonal on this page, and `0` otherwise -/
structure Cyc (h : Nat → Nat → Nat) (n : Nat) : Prop where
  le : ∀ a b, h a b ≤ 1
  symm : ∀ a b, h a b = h b a
  per : ∀ a b, h (a + n) b = h a b
  next : ∀ a, h a (a + 1) = 0

section
variable {h : Nat → Nat → Nat} {n : Nat} (H : Cyc h n)
include H
theorem Cyc.per' (a b : Nat) : h a (b + n) = h a b := by rw [H.symm, H.per, H.symm]
theorem X_shift_one : X (fun a b => h (a + 1) (b + 1)) n = X h n := by
  cases n with
  | zero => rfl
  | succ n =>
    refine Eq.trans ?_ (t4_first (fun a b c d => h a c * h b d) n).symm
    refine Eq.trans (t4_succ n fun a b c d => h (a + 1) (c + 1) * h (b + 1) (d + 1)) ?_
    congr 1
    refine t3_congr fun a b c _ _ _ => ?_
    have e := H.per' (b + 1) 0
    rw [Nat.zero_add] at e
    rw [e, H.symm (b + 1) 0, Nat.mul_comm]
theorem Y_shift_one (i : Nat) : Y (fun a b => h (a + 1) (b + 1)) n i = Y h n i := by
  cases n with
  | zero => rfl
  | succ n =>
    refine Eq.trans ?_ (t2_first (fun a b => h a b * lev (n + 1) i a b) n).symm
    refine Eq.trans (t2_succ n fun a b => h (a + 1) (b + 1) * lev (n + 1) i a b) ?_
    congr 1
    · refine t2_congr fun a b hab hb => ?_
      rw [show lev (n + 1) i (a + 1) (b + 1) = lev (n + 1) i a b by unfold lev out; omega]
    · refine sumN_congr fun b hb => ?_
      have e := H.per' (b + 1) 0
      rw [Nat.zero_add] at e
      rw [e, H.symm (b + 1) 0, show lev (n + 1) i 0 (b + 1) = lev (n + 1) i b n by unfold lev out; omega]
theorem Cyc.shift (s : Nat) : Cyc (fun a b => h (a + s) (b + s)) n where
  le a b := H.le _ _
  symm a b := H.symm _ _
  per a b := by show h (a + n + s) (b + s) = _; rw [Nat.add_right_comm]; exact H.per _ _
  next a := by show h (a + s) (a + 1 + s) = 0; rw [Nat.add_right_comm]; exact H.next _
theorem X_shift (s : Nat) : X (fun a b => h (a + s) (b + s)) n = X h n := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [← ih, ← X_shift_one (H.shift s)]
    unfold X
    refine t4_congr fun a b c d _ _ _ _ => ?_
    simp only [Nat.add_right_comm _ s 1, ← Nat.add_assoc]
theorem Y_shift (i s : Nat) : Y (fun a b => h (a + s) (b + s)) n i = Y h n i := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [← ih, ← Y_shift_one (H.shift s)]
    unfold Y
    refine t2_congr fun a b _ _ => ?_
    simp only [Nat.add_right_comm _ s 1, ← Nat.add_assoc]
end
end KPageCrossing

/-! ### Equality -/

/-! Equality in the one-page inequality: conditions for every pair of vertices and every way to cut the circle. -/
namespace KPageCrossing

theorem eq_of_t2_eq {n : Nat} {F G : Nat → Nat → Nat} (h : ∀ a b, a < b → b < n → F a b ≤ G a b) (h' : t2 n F = t2 n G) {a b : Nat} (hab : a < b) (hb : b < n) :
    F a b = G a b := by
  have h1 := eq_of_sum_eq n (fun b hb => sumN_le (n := b) fun a ha => h a b ha hb) h' b hb
  exact eq_of_sum_eq b (fun a ha => h a b ha hb) h1 a hab

section
variable {g : Nat → Nat → Nat} (hg : ∀ a b, g a b ≤ 1) {n : Nat}
include hg
/-- equality in `second_bound` -/
theorem second_eq {i : Nat} (hi : i + 2 ≤ n) (h : SQ n i + t2 n (fun a b => (1 - g a b) * (i - out n a b)) = SL g n i) {a b : Nat} (hab : a < b) (hb : b < n) :
    (i - (R g n a b + (1 - g a b) * (b - a - 1) + a)) + (i - (n - 1 - b) - (U g a b + (1 - g a b) * (b - a - 1))) = (i - L g n a b) + g a b * (i - out n a b) := by
  have h1 := rows hg n fun a x => i - (x + a)
  have h2 := cols hg n fun b x => i - (n - 1 - b) - x
  rw [full_rows] at h1
  have e : t2 n (fun a b => i - (n - 1 - b) - a) = t2 n fun a b => i - out n a b := t2_congr fun a b _ _ => by unfold out; omega
  rw [e] at h2
  have h4 : t2 n (fun a b => i - out n a b) = t2 n (fun a b => (1 - g a b) * (i - out n a b)) + t2 n fun a b => g a b * (i - out n a b) := by
    rw [← t2_add]
    refine t2_congr fun a b _ _ => ?_
    rcases bit_cases (hg a b) with h | h <;> rw [h] <;> simp
  refine eq_of_t2_eq (F := fun a b => (i - (R g n a b + (1 - g a b) * (b - a - 1) + a)) + (i - (n - 1 - b) - (U g a b + (1 - g a b) * (b - a - 1))))
    (G := fun a b => (i - L g n a b) + g a b * (i - out n a b)) (fun a b hab hb => ?_) ?_ hab hb
  · have hR := R_le hg n a b
    have hU := U_le hg a b
    unfold L out
    generalize R g n a b = x at *
    generalize U g a b = y at *
    rcases bit_cases (hg a b) with h | h
    · rw [h]; simp only [Nat.sub_zero, Nat.one_mul, Nat.zero_mul]; omega
    · rw [h]; simp only [Nat.sub_self, Nat.zero_mul, Nat.one_mul]; omega
  · rw [t2_add, t2_add, h1, h2]
    unfold SQ SL at h
    omega
/-- equality in `first_bound` -/
theorem first_eq {i : Nat} (h : SP n i = SL g n i + t2 n fun a b => g a b * min (b - a - 1) i) {a b : Nat} (hab : a < b) (hb : b < n) :
    i - (R g n a b + (1 - g a b) * (b - a - 1)) = (i - L g n a b) + min (U g a b) (i - (1 - g a b) * (b - a - 1)) := by
  have h0 := rows hg n fun _ x => i - x
  have h2 : t2 n (fun a b => min (U g a b) (i - (1 - g a b) * (b - a - 1))) ≤ t2 n fun a b => g a b * min (b - a - 1) i := by
    refine sumN_le fun b _ => ?_
    have h := col_loss i b (fun a => g a b) fun a => hg _ _
    have e1 : (sumN b fun a => min (U g a b) (i - (1 - g a b) * (b - a - 1))) = sumN b fun a => min (sumN a fun r => g r b) (i - (1 - g a b) * (b - 1 - a)) :=
      sumN_congr fun a _ => by rw [show b - a - 1 = b - 1 - a by omega]; rfl
    have e2 : (sumN b fun a => g a b * min (b - a - 1) i) = sumN b fun a => g a b * min (b - 1 - a) i := sumN_congr fun a _ => by rw [show b - a - 1 = b - 1 - a by omega]
    rw [e1, e2]; exact h
  have h1 : ∀ a b, a < b → b < n → i - (R g n a b + (1 - g a b) * (b - a - 1)) ≤ (i - L g n a b) + min (U g a b) (i - (1 - g a b) * (b - a - 1)) := by
    intro a b _ _
    unfold L
    generalize R g n a b = x
    generalize U g a b = y
    generalize (1 - g a b) * (b - a - 1) = z
    omega
  refine eq_of_t2_eq (F := fun a b => i - (R g n a b + (1 - g a b) * (b - a - 1))) (G := fun a b => (i - L g n a b) + min (U g a b) (i - (1 - g a b) * (b - a - 1))) h1 ?_ hab hb
  have h3 := t2_le h1
  rw [t2_add] at h3 ⊢
  unfold SP SL at h
  omega

/-- equality in `one_page` gives equality on every level -/
theorem levels_eq {q : Nat} (hq : 2 * q + 4 ≤ n) (h : sumN (q + 1) (fun i => Y g n i + 2 * SQ n i) = X g n + sumN (q + 1) (SP n)) :
    (∀ j, j ≤ q → 3 * SQ n j = SL g n j + SL (co g) n j) ∧ SP n (q + 1) + SQ n (q + 1) = SL g n (q + 1) + SL (co g) n (q + 1) + Y g n (q + 1) := by
  have hid := crossing_identity hg n
  let A : Nat → Nat := fun j => t2 n fun a b => min (min (L g n a b) (L (co g) n a b)) j
  let B : Nat → Nat := fun j => t2 n fun a b => lev n j a b
  have e1 : t2 n (fun a b => L g n a b * L (co g) n a b) = sumN (n - 2 + 1) fun i => A (min i (n - 2 - i)) := by
    show _ = sumN (n - 2 + 1) fun i => t2 n fun a b => min (min (L g n a b) (L (co g) n a b)) (min i (n - 2 - i))
    rw [← t2_sumN]
    refine t2_congr fun a b hab hb => ?_
    rw [← prod_min, L_co hg n a b hab hb]
  have hs : ∀ a b, a < b → b < n → (b - a - 1) + out n a b = n - 2 := fun a b _ _ => by unfold out; omega
  have e2 : t2 n (fun a b => (b - a - 1) * out n a b) = sumN (n - 2 + 1) fun i => B (min i (n - 2 - i)) := by
    show _ = sumN (n - 2 + 1) fun i => t2 n fun a b => min (min (b - a - 1) (out n a b)) (min i (n - 2 - i))
    rw [← t2_sumN]
    refine t2_congr fun a b hab hb => ?_
    rw [← prod_min, hs a b hab hb]
  have e3 : t2 n (fun a b => g a b * ((b - a - 1) * out n a b)) = sumN (n - 2 + 1) fun i => Y g n (min i (n - 2 - i)) := by
    show _ = sumN (n - 2 + 1) fun i => t2 n fun a b => g a b * min (min (b - a - 1) (out n a b)) (min i (n - 2 - i))
    rw [← t2_sumN]
    refine t2_congr fun a b hab hb => ?_
    rw [sumN_mul, ← prod_min (b - a - 1), hs a b hab hb]
  rw [e1, e2, e3, sym_split A (n - 2) q (by omega), sym_split B (n - 2) q (by omega), sym_split (Y g n) (n - 2) q (by omega)] at hid
  have hA : ∀ j, 2 * j + 2 ≤ n → A j + (SL g n j + SL (co g) n j) = t2 n fun _ _ => j := by
    intro j hj
    show t2 n _ + (t2 n _ + t2 n _) = _
    rw [← t2_add, ← t2_add]
    refine t2_congr fun a b hab hb => ?_
    have := L_co hg n a b hab hb
    omega
  have hB : ∀ j, 2 * j + 2 ≤ n → B j + (SP n j + SQ n j) = t2 n fun _ _ => j := by
    intro j hj
    show t2 n _ + (t2 n _ + t2 n _) = _
    rw [← t2_add, ← t2_add]
    refine t2_congr fun a b hab hb => ?_
    have := hs a b hab hb
    unfold lev; omega
  have h1' : ∀ t, t < n - 2 - 1 - 2 * q → A (min (q + 1 + t) (n - 2 - (q + 1 + t))) ≤ B (min (q + 1 + t) (n - 2 - (q + 1 + t))) + Y g n (min (q + 1 + t) (n - 2 - (q + 1 + t))) := by
    intro t ht
    have a1 := hA (min (q + 1 + t) (n - 2 - (q + 1 + t))) (by omega)
    have a2 := hB (min (q + 1 + t) (n - 2 - (q + 1 + t))) (by omega)
    have a3 := levels_middle hg (n := n) (i := min (q + 1 + t) (n - 2 - (q + 1 + t))) (by omega)
    omega
  have h2' : ∀ j, j < q + 1 → A j + 2 * SQ n j ≤ B j + SP n j := by
    intro j hj
    have a1 := hA j (by omega)
    have a2 := hB j (by omega)
    have a3 := levels_low hg (n := n) (i := j) (by omega)
    omega
  have h1 := sumN_le h1'
  have h2 := sumN_le h2'
  have c1 : sumN (n - 2 - 1 - 2 * q) (fun t => A (min (q + 1 + t) (n - 2 - (q + 1 + t)))) =
      sumN (n - 2 - 1 - 2 * q) fun t => B (min (q + 1 + t) (n - 2 - (q + 1 + t))) + Y g n (min (q + 1 + t) (n - 2 - (q + 1 + t))) := by
    rw [sumN_add] at h1 h2 h ⊢
    rw [sumN_add, sumN_mul] at h2
    rw [sumN_mul] at h
    omega
  have c2 : sumN (q + 1) (fun j => A j + 2 * SQ n j) = sumN (q + 1) fun j => B j + SP n j := by
    rw [sumN_add] at h1 h2 h ⊢
    rw [sumN_add, sumN_mul] at h2 ⊢
    rw [sumN_mul] at h
    omega
  constructor
  · intro j hj
    have a0 := eq_of_sum_eq _ h2' c2 j (by omega)
    have a1 := hA j (by omega)
    have a2 := hB j (by omega)
    omega
  · have a0 := eq_of_sum_eq _ h1' c1 0 (by omega)
    rw [show min (q + 1 + 0) (n - 2 - (q + 1 + 0)) = q + 1 by omega] at a0
    have a1 := hA (q + 1) (by omega)
    have a2 := hB (q + 1) (by omega)
    omega
end

/-- A page with equality in the one-page inequality for `m`, and with the least possible weight on level `m`. -/
structure Tight (g : Nat → Nat → Nat) (n m : Nat) : Prop where
  low : sumN m (fun i => Y g n i + 2 * SQ n i) = X g n + sumN m (SP n)
  weight : Y g n m + 2 * SQ n m = SP n m

section
variable {g : Nat → Nat → Nat} (hg : ∀ a b, g a b ≤ 1) {n m : Nat} (hm : 1 ≤ m) (hn : 2 * m + 2 ≤ n) (h : Tight g n m)
include hg hm hn h
theorem low_levels {j : Nat} (hj : j ≤ m) : 3 * SQ n j = SL g n j + SL (co g) n j := by
  obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
  have h1 := levels_eq hg (q := q) (by omega) h.low
  have h2 := h.weight
  rcases Nat.lt_or_ge q j with h3 | h3
  · rw [show j = q + 1 by omega]; omega
  · exact h1.1 j h3
/-- An edge has at least `m` vertices on its left side, or one of the two arms is full. -/
theorem tight_lower {a b : Nat} (hab : a < b) (hb : b < n) : U g a b = a ∨ R g n a b = n - 1 - b ∨ m ≤ L g n a b := by
  rcases Nat.lt_or_ge (L g n a b) m with h1 | h1
  · have h2 := low_levels hg hm hn h (j := L g n a b + 1) (by omega)
    have h3 := second_bound hg n (L g n a b + 1) (by omega)
    have h4 := second_bound (co_le g) n (L g n a b + 1) (by omega)
    have h5 : t2 n (fun x y => (1 - g x y) * (L g n a b + 1 - out n x y)) + t2 n (fun x y => (1 - co g x y) * (L g n a b + 1 - out n x y)) = t2 n fun x y => L g n a b + 1 - out n x y := by
      rw [← t2_add]
      refine t2_congr fun a b _ _ => ?_
      rcases bit_cases (hg a b) with h | h <;> unfold co <;> rw [h] <;> simp
    have h6 := second_eq hg (n := n) (i := L g n a b + 1) (by omega) (by unfold SQ SL at *; omega) hab hb
    have hR := R_le hg n a b
    have hU := U_le hg a b
    have e : L g n a b = R g n a b + U g a b + (1 - g a b) * (b - a - 1) := rfl
    omega
  · exact Or.inr (Or.inr h1)
/-- An edge has at most `m` vertices on its left side, or one of the two arms is empty. -/
theorem tight_upper {a b : Nat} (hab : a < b) (hb : b < n) : U g a b = 0 ∨ R g n a b = 0 ∨ m ≤ (1 - g a b) * (b - a - 1) ∨ L g n a b ≤ m := by
  have h1 := low_levels hg hm hn h (Nat.le_refl m)
  have h2 := h.weight
  have h3 := first_bound hg n m
  have h4 := second_bound (co_le g) n m (by omega)
  have h5 : t2 n (fun a b => g a b * min (b - a - 1) m) = Y g n m + t2 n fun a b => (1 - co g a b) * (m - out n a b) := by
    unfold Y
    rw [← t2_add]
    refine t2_congr fun a b hab hb => ?_
    rw [show 1 - co g a b = g a b by have := hg a b; unfold co; omega, ← Nat.mul_add]
    congr 1
    unfold lev out; omega
  have h6 := first_eq hg (n := n) (i := m) (by unfold SP SQ SL at *; omega) hab hb
  have e : L g n a b = R g n a b + U g a b + (1 - g a b) * (b - a - 1) := rfl
  omega
end
end KPageCrossing

/-! ### Cyclic -/

/-! The conditions for equality on the circle. The vertices are the natural numbers modulo `n`, and arcs are intervals of natural numbers. -/
namespace KPageCrossing

/-- number of neighbours of `a` among the vertices `p, …, p + l - 1` -/
def cnt (h : Nat → Nat → Nat) (a p l : Nat) : Nat := sumN l fun t => h a (p + t)

section
variable {h : Nat → Nat → Nat}
theorem cnt_add (a p l l' : Nat) : cnt h a p (l + l') = cnt h a p l + cnt h a (p + l) l' := by
  unfold cnt
  rw [sumN_split]
  congr 1
  exact sumN_congr fun t _ => by rw [Nat.add_assoc]
theorem cnt_one (a p : Nat) : cnt h a p 1 = h a p := by simp [cnt, sumN]
theorem cnt_zero_of {a p l : Nat} (H : ∀ t, p ≤ t → t < p + l → h a t = 0) : cnt h a p l = 0 := by
  unfold cnt
  rw [sumN_congr (G := fun _ => 0) fun t ht => H (p + t) (by omega) (by omega), sumN_zero]
theorem cnt_full_of {a p l : Nat} (H : ∀ t, p ≤ t → t < p + l → h a t = 1) : cnt h a p l = l := by
  unfold cnt
  rw [sumN_congr (G := fun _ => 1) fun t ht => H (p + t) (by omega) (by omega), sumN_const, Nat.mul_one]
/-- one summand -/
theorem cnt_split (a p l t : Nat) (h1 : p ≤ t) (h2 : t < p + l) : cnt h a p l = cnt h a p (t - p) + h a t + cnt h a (t + 1) (p + l - t - 1) := by
  have e : l = (t - p) + (1 + (p + l - t - 1)) := by omega
  have e1 := cnt_add (h := h) a p (t - p) (1 + (p + l - t - 1))
  rw [← e, cnt_add, cnt_one, show p + (t - p) = t by omega] at e1
  omega
end

section
variable {h : Nat → Nat → Nat} {n : Nat} (H : Cyc h n)
include H
theorem cnt_le (a p l : Nat) : cnt h a p l ≤ l := by
  have h1 := sumN_le (n := l) (F := fun t => h a (p + t)) (G := fun _ => 1) fun t _ => H.le _ _
  rw [sumN_const, Nat.mul_one] at h1
  exact h1
theorem cnt_lt {a p l t : Nat} (h1 : p ≤ t) (h2 : t < p + l) (h3 : h a t = 0) : cnt h a p l < l := by
  have e1 := cnt_le H a p (t - p)
  have e2 := cnt_le H a (t + 1) (p + l - t - 1)
  rw [cnt_split a p l t h1 h2]; omega
theorem of_cnt_full {a p l t : Nat} (h0 : l ≤ cnt h a p l) (h1 : p ≤ t) (h2 : t < p + l) : h a t = 1 := by
  rcases bit_cases (H.le a t) with h3 | h3
  · have := cnt_lt H h1 h2 h3; omega
  · exact h3
theorem cnt_per (a p l : Nat) : cnt h (a + n) p l = cnt h a p l := sumN_congr fun _ _ => H.per _ _
theorem cnt_per' (a p l : Nat) : cnt h a (p + n) l = cnt h a p l := sumN_congr fun t _ => by rw [Nat.add_right_comm]; exact H.per' _ _

variable {m : Nat} (T : Tight h n m)
include T
theorem Tight.shift (s : Nat) : Tight (fun a b => h (a + s) (b + s)) n m where
  low := by
    rw [X_shift H, ← T.low]
    exact sumN_congr fun i _ => by rw [Y_shift H]
  weight := by rw [Y_shift H]; exact T.weight
/-- The conditions for the vertices `a < b < a + n`. The arc from `b` to `a + n` is cut into a part with `s` vertices next to `b` and a part with `t` vertices next to `a`.
The first number counts the neighbours of `a` in the first part, the second number counts the neighbours of `b` in the second part. -/
theorem cut (hm : 1 ≤ m) (hn : 2 * m + 2 ≤ n) {a b s t : Nat} (hab : a < b) (e : b + 1 + s + t = a + n) :
    (cnt h a (b + 1) s = s ∨ cnt h b (b + 1 + s) t = t ∨ m ≤ cnt h a (b + 1) s + cnt h b (b + 1 + s) t + (1 - h a b) * (b - a - 1)) ∧
    (cnt h a (b + 1) s = 0 ∨ cnt h b (b + 1 + s) t = 0 ∨ m ≤ (1 - h a b) * (b - a - 1) ∨ cnt h a (b + 1) s + cnt h b (b + 1 + s) t + (1 - h a b) * (b - a - 1) ≤ m) := by
  have T' := T.shift H (b + 1 + s)
  have hg : ∀ x y, (fun x y => h (x + (b + 1 + s)) (y + (b + 1 + s))) x y ≤ 1 := fun x y => H.le _ _
  have h1 := tight_lower hg hm hn T' (a := t) (b := n - 1 - s) (by omega) (by omega)
  have h2 := tight_upper hg hm hn T' (a := t) (b := n - 1 - s) (by omega) (by omega)
  have e1 : R (fun x y => h (x + (b + 1 + s)) (y + (b + 1 + s))) n t (n - 1 - s) = cnt h a (b + 1) s := by
    unfold R cnt
    rw [show n - 1 - (n - 1 - s) = s by omega]
    refine sumN_congr fun j _ => ?_
    show h (t + (b + 1 + s)) (n - 1 - s + 1 + j + (b + 1 + s)) = h a (b + 1 + j)
    rw [show t + (b + 1 + s) = a + n by omega, show n - 1 - s + 1 + j + (b + 1 + s) = b + 1 + j + n by omega, H.per, H.per']
  have e2 : U (fun x y => h (x + (b + 1 + s)) (y + (b + 1 + s))) t (n - 1 - s) = cnt h b (b + 1 + s) t := by
    unfold U cnt
    refine sumN_congr fun j _ => ?_
    show h (j + (b + 1 + s)) (n - 1 - s + (b + 1 + s)) = h b (b + 1 + s + j)
    rw [show n - 1 - s + (b + 1 + s) = b + n by omega, H.per', H.symm, Nat.add_comm j]
  have e3 : h (t + (b + 1 + s)) (n - 1 - s + (b + 1 + s)) = h a b := by
    rw [show t + (b + 1 + s) = a + n by omega, show n - 1 - s + (b + 1 + s) = b + n by omega, H.per, H.per']
  unfold L at h1 h2
  rw [e1, e2] at h1 h2
  simp only [e3] at h1 h2
  rw [show n - 1 - s - t - 1 = b - a - 1 by omega] at h1 h2
  constructor
  · rcases h1 with h1 | h1 | h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inr h1)
  · rcases h2 with h2 | h2 | h2 | h2
    · exact Or.inr (Or.inl h2)
    · exact Or.inl h2
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr h2))
end
end KPageCrossing

/-! ### Unique -/

/-! A page with equality for `m` and on level `m` consists of `m + 1` consecutive classes of parallel edges. -/
namespace KPageCrossing

/-- number of neighbours of `a` among the vertices `p, …, q - 1` -/
def nb (h : Nat → Nat → Nat) (a p q : Nat) : Nat := cnt h a p (q - p)

section
variable {h : Nat → Nat → Nat}
theorem nb_add {a p r q : Nat} (h1 : p ≤ r) (h2 : r ≤ q) : nb h a p q = nb h a p r + nb h a r q := by
  unfold nb
  rw [show q - p = (r - p) + (q - r) by omega, cnt_add, show p + (r - p) = r by omega]
theorem nb_one (a p : Nat) : nb h a p (p + 1) = h a p := by
  unfold nb
  rw [show p + 1 - p = 1 by omega, cnt_one]
theorem nb_zero {a p q : Nat} (H : ∀ t, p ≤ t → t < q → h a t = 0) : nb h a p q = 0 := cnt_zero_of fun t h1 h2 => H t h1 (by omega)
theorem nb_full {a p q : Nat} (H : ∀ t, p ≤ t → t < q → h a t = 1) : nb h a p q = q - p := cnt_full_of fun t h1 h2 => H t h1 (by omega)
theorem of_nb_zero {a p q t : Nat} (h0 : nb h a p q = 0) (h1 : p ≤ t) (h2 : t < q) : h a t = 0 := by
  rw [nb_add h1 (Nat.le_of_lt h2), nb_add (Nat.le_succ t) h2, nb_one] at h0; omega
theorem first_one {a q : Nat} : ∀ (l p : Nat), p + l = q → nb h a p q ≠ 0 → (∀ t, h a t ≤ 1) → ∃ t, p ≤ t ∧ t < q ∧ h a t = 1 ∧ ∀ s, p ≤ s → s < t → h a s = 0
  | 0, p, e, h0, _ => absurd (nb_zero fun t h1 h2 => by omega) h0
  | l + 1, p, e, h0, hh => by
    rcases bit_cases (hh p) with h1 | h1
    · have e1 := nb_add (h := h) (a := a) (p := p) (r := p + 1) (q := q) (by omega) (by omega)
      rw [nb_one, h1] at e1
      obtain ⟨t, h2, h3, h4, h5⟩ := first_one (a := a) (q := q) l (p + 1) (by omega) (by omega) hh
      refine ⟨t, by omega, h3, h4, fun s h6 h7 => ?_⟩
      rcases Nat.eq_or_lt_of_le h6 with h8 | h8
      · rw [← h8]; exact h1
      · exact h5 s h8 h7
    · exact ⟨p, Nat.le_refl p, by omega, h1, fun s h2 h3 => by omega⟩
theorem last_one {a p : Nat} : ∀ (l q : Nat), p + l = q → nb h a p q ≠ 0 → (∀ t, h a t ≤ 1) → ∃ t, p ≤ t ∧ t < q ∧ h a t = 1 ∧ ∀ s, t < s → s < q → h a s = 0
  | 0, q, e, h0, _ => absurd (nb_zero fun t h1 h2 => by omega) h0
  | l + 1, q, e, h0, hh => by
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    rcases bit_cases (hh r) with h1 | h1
    · have e1 := nb_add (h := h) (a := a) (p := p) (r := r) (q := r + 1) (by omega) (by omega)
      rw [nb_one, h1] at e1
      obtain ⟨t, h2, h3, h4, h5⟩ := last_one (a := a) (p := p) l r (by omega) (by omega) hh
      refine ⟨t, h2, by omega, h4, fun s h6 h7 => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h7) with h8 | h8
      · rw [h8]; exact h1
      · exact h5 s h6 h8
    · exact ⟨r, by omega, by omega, h1, fun s h2 h3 => by omega⟩
theorem nb_pos {a p q t : Nat} (h1 : p ≤ t) (h2 : t < q) (h3 : h a t = 1) : 1 ≤ nb h a p q := by
  rw [nb_add h1 (Nat.le_of_lt h2), nb_add (Nat.le_succ t) h2, nb_one]; omega
end

section
variable {h : Nat → Nat → Nat} {n : Nat} (H : Cyc h n)
include H
theorem nb_le (a p q : Nat) : nb h a p q ≤ q - p := cnt_le H _ _ _
theorem nb_lt {a p q t : Nat} (h1 : p ≤ t) (h2 : t < q) (h3 : h a t = 0) : nb h a p q < q - p := cnt_lt H h1 (by omega) h3
theorem of_nb_full {a p q t : Nat} (h0 : q - p ≤ nb h a p q) (h1 : p ≤ t) (h2 : t < q) : h a t = 1 := of_cnt_full H h0 h1 (by omega)
theorem nb_per (a p q : Nat) : nb h (a + n) p q = nb h a p q := cnt_per H _ _ _
theorem nb_per' (a p q : Nat) : nb h a (p + n) (q + n) = nb h a p q := by
  unfold nb
  rw [show q + n - (p + n) = q - p by omega]; exact cnt_per' H _ _ _
/-- the edges between consecutive vertices -/
theorem Cyc.prev {a t : Nat} (h1 : t + 1 = a + n) : h a t = 0 := by
  rw [← H.per, ← h1, H.symm]; exact H.next t

variable {m : Nat} (hm : 2 ≤ m) (hn : 2 * m + 2 ≤ n) (T : Tight h n m)
include hm hn T
/-- the conditions for an edge, or for two consecutive vertices -/
theorem cut_edge {a b p : Nat} (hab : a < b) (hb : h a b = 1 ∨ b = a + 1) (h1 : b < p) (h2 : p ≤ a + n) :
    (nb h a (b + 1) p = p - b - 1 ∨ nb h b p (a + n) = a + n - p ∨ m ≤ nb h a (b + 1) p + nb h b p (a + n)) ∧
    (nb h a (b + 1) p = 0 ∨ nb h b p (a + n) = 0 ∨ nb h a (b + 1) p + nb h b p (a + n) ≤ m) := by
  have h3 := cut H T (by omega) hn (a := a) (b := b) (s := p - (b + 1)) (t := a + n - p) hab (by omega)
  have e : (1 - h a b) * (b - a - 1) = 0 := by
    rcases hb with hb | hb
    · rw [hb, Nat.sub_self, Nat.zero_mul]
    · rw [show b - a - 1 = 0 by omega, Nat.mul_zero]
  rw [e, show b + 1 + (p - (b + 1)) = p by omega] at h3
  unfold nb
  omega
/-- the conditions for two vertices at distance 2 that are not joined by an edge -/
theorem cut_two {a p : Nat} (hb : h a (a + 2) = 0) (h1 : a + 2 < p) (h2 : p ≤ a + n) :
    (nb h a (a + 3) p = p - a - 3 ∨ nb h (a + 2) p (a + n) = a + n - p ∨ m ≤ nb h a (a + 3) p + nb h (a + 2) p (a + n) + 1) ∧
    (nb h a (a + 3) p = 0 ∨ nb h (a + 2) p (a + n) = 0 ∨ nb h a (a + 3) p + nb h (a + 2) p (a + n) + 1 ≤ m) := by
  have h3 := cut H T (by omega) hn (a := a) (b := a + 2) (s := p - (a + 3)) (t := a + n - p) (by omega) (by omega)
  rw [hb, show (1 - 0) * (a + 2 - a - 1) = 1 by omega, show a + 2 + 1 + (p - (a + 3)) = p by omega] at h3
  unfold nb
  rw [show a + 2 + 1 = a + 3 from rfl] at h3
  omega

/-- If the neighbours of `a` have a gap between `b` and `c`, then the other vertices are close to `a`. -/
theorem gap {a b c : Nat} (h1 : a < b) (h2 : b + 2 ≤ c) (h3 : c < a + n) (hb : h a b = 1) (hc : h a c = 1) (h0 : ∀ t, b < t → t < c → h a t = 0) :
    (∀ t, a < t → t < b → h c t = 1) ∧ (b - a - 1) + (a + n - c - 1) + 1 ≤ m := by
  have hb2 : b ≠ a + 1 := by rintro rfl; have := H.next a; omega
  have hc2 : c + 1 ≠ a + n := fun e => by have := H.prev e; omega
  have hc' : h c (a + n) = 1 := by rw [H.per', H.symm]; exact hc
  -- the vertices `a` and `b`
  have p1 := (cut_edge H hm hn T (a := a) (b := b) (p := c) h1 (Or.inl hb) (by omega) (by omega)).1
  have p2 := (cut_edge H hm hn T (a := a) (b := b) (p := c + 1) h1 (Or.inl hb) (by omega) (by omega)).2
  have e1 : nb h a (b + 1) c = 0 := nb_zero fun t h4 h5 => h0 t (by omega) h5
  have e2 : nb h a (b + 1) (c + 1) = 1 := by rw [nb_add (r := c) (by omega) (by omega), e1, nb_one, hc]
  have e3 : nb h b c (a + n) = h b c + nb h b (c + 1) (a + n) := by rw [nb_add (r := c + 1) (by omega) (by omega), nb_one]
  have e4 := nb_le H b (c + 1) (a + n)
  have e5 := H.le b c
  -- the vertices `c` and `a`
  have p3 := (cut_edge H hm hn T (a := c) (b := a + n) (p := b + n + 1) h3 (Or.inl hc') (by omega) (by omega)).1
  have p4 := (cut_edge H hm hn T (a := c) (b := a + n) (p := b + n) h3 (Or.inl hc') (by omega) (by omega)).2
  have f1 : nb h (a + n) (b + n + 1) (c + n) = 0 := by rw [nb_per H, show b + n + 1 = b + 1 + n by omega, nb_per' H]; exact e1
  have f2 : nb h (a + n) (b + n) (c + n) = 1 := by rw [nb_per H, nb_per' H, nb_add (r := b + 1) (by omega) (by omega), nb_one, e1, hb]
  have f3 : nb h c (a + n + 1) (b + n + 1) = nb h c (a + n + 1) (b + n) + h c b := by rw [nb_add (r := b + n) (by omega) (by omega), nb_one, H.per']
  have f4 := nb_le H c (a + n + 1) (b + n)
  have f5 : h c b = h b c := H.symm _ _
  -- the vertices `b` and `c`
  have hbc : h b c = 1 := by omega
  have p5 := (cut_edge H hm hn T (a := b) (b := c) (p := a + n + 1) (by omega) (Or.inl hbc) (by omega) (by omega)).2
  have g1 : nb h b (c + 1) (a + n + 1) = nb h b (c + 1) (a + n) + 1 := by rw [nb_add (r := a + n) (by omega) (by omega), nb_one, H.per', H.symm b a, hb]
  have g2 : nb h c (a + n + 1) (b + n) = nb h c (a + 1) b := by rw [show a + n + 1 = a + 1 + n by omega, nb_per' H]
  constructor
  · intro t h4 h5
    exact of_nb_full H (a := c) (p := a + 1) (q := b) (by omega) (by omega) h5
  · omega

/-- Let `b` be the last neighbour of `a = e + 2`. Then `b + 1` is the last neighbour of `a - 1`. -/
theorem step {e b : Nat} (h1 : e + 2 < b) (hb : h (e + 2) b = 1) (h0 : ∀ t, b < t → t < e + 2 + n → h (e + 2) t = 0) (h2 : b + 4 ≤ e + 2 + n) (h3 : m + e + 1 ≤ b) :
    h (e + 1) (b + 1) = 1 ∧ ∀ t, b + 1 < t → t < e + 1 + n → h (e + 1) t = 0 := by
  have hb1 : b ≠ e + 3 := by
    intro h4
    have h5 : h (e + 2) (e + 3) = 0 := H.next (e + 2)
    rw [h4] at hb; omega
  have he : h e (e + 2) = 0 := by rw [H.symm, ← H.per']; exact h0 _ (by omega) (by omega)
  -- `b` is a neighbour of `e + 1`
  have p1 := (cut_edge H hm hn T (a := e + 2) (b := b) (p := e + 1 + n) h1 (Or.inl hb) (by omega) (by omega)).1
  have a1 : nb h (e + 2) (b + 1) (e + 1 + n) = 0 := nb_zero fun t h4 h5 => h0 t (by omega) (by omega)
  have a2 : nb h b (e + 1 + n) (e + 2 + n) = h (e + 1) b := by rw [show e + 2 + n = e + 1 + n + 1 by omega, nb_one, H.per', H.symm]
  have hb' : h (e + 1) b = 1 := by have := H.le (e + 1) b; omega
  -- exactly one neighbour of `e + 1` lies behind `b`
  have p2 := (cut_two H hm hn T (a := e) (p := b) he h1 (by omega)).2
  have p3 := (cut_two H hm hn T (a := e) (p := b + 1) he (by omega) (by omega)).1
  have p4 := cut_edge H hm hn T (a := e) (b := e + 1) (p := b + 1) (by omega) (Or.inr rfl) (by omega) (by omega)
  have a3 : nb h (e + 2) (b + 1) (e + n) = 0 := nb_zero fun t h4 h5 => h0 t (by omega) (by omega)
  have a4 : nb h (e + 2) b (e + n) = 1 := by rw [nb_add (r := b + 1) (by omega) (by omega), nb_one, a3, hb]
  have a5 : nb h e (e + 3) (b + 1) = nb h e (e + 3) b + h e b := by rw [nb_add (r := b) (by omega) (by omega), nb_one]
  have a6 : nb h e (e + 1 + 1) (b + 1) = nb h e (e + 3) (b + 1) := by rw [nb_add (r := e + 3) (by omega) (by omega), nb_one, he, Nat.zero_add]
  have a7 := H.le e b
  have a8 := nb_le H e (e + 3) (b + 1)
  have a9 : nb h (e + 1) (b + 1) (e + n) = 1 := by omega
  -- it is `b + 1`
  have hb2 : h (e + 1) (b + 1) = 1 := by
    obtain ⟨c, c1, c2, c3, c4⟩ := first_one (h := h) (a := e + 1) (q := e + n) (e + n - (b + 1)) (b + 1) (by omega) (by omega) (H.le _)
    rcases Nat.eq_or_lt_of_le c1 with h4 | h4
    · rw [h4]; exact c3
    · have g := (gap H hm hn T (a := e + 1) (b := b) (c := c) (by omega) (by omega) (by omega) hb' c3 fun t h5 h6 => c4 t (by omega) h6).1 (e + 2) (by omega) h1
      rw [H.symm, h0 c (by omega) (by omega)] at g
      omega
  refine ⟨hb2, fun t h4 h5 => ?_⟩
  rcases Nat.lt_or_ge t (e + n) with h6 | h6
  · rw [nb_add (r := b + 2) (by omega) (by omega), nb_one, hb2] at a9
    exact of_nb_zero (p := b + 2) (q := e + n) (by omega) (by omega) h6
  · exact H.prev (by omega)
/-- the last neighbours of the vertices `a, a - 1, a - 2, …` -/
theorem steps {a b : Nat} (h1 : a < b) (hb : h a b = 1) (h0 : ∀ t, b < t → t < a + n → h a t = 0) (h3 : m + a ≤ b + 1) :
    ∀ j, j < a → b + 2 * j + 2 ≤ a + n → h (a - j) (b + j) = 1 ∧ ∀ t, b + j < t → t < a - j + n → h (a - j) t = 0
  | 0, _, _ => ⟨hb, h0⟩
  | j + 1, h4, h5 => by
    obtain ⟨h6, h7⟩ := steps h1 hb h0 h3 j (by omega) (by omega)
    obtain ⟨e, he⟩ : ∃ e, a - j = e + 2 := ⟨a - j - 2, by omega⟩
    rw [he] at h6 h7
    rw [show a - (j + 1) = e + 1 by omega]
    exact step H hm hn T (e := e) (b := b + j) (by omega) h6 h7 (by omega) (by omega)
/-- The last neighbour `b` of `a` is also joined to `a - 1, …, a - m`, as long as these vertices lie behind `b + 1`. -/
theorem column {a b i : Nat} (h1 : a < b) (hb : h a b = 1) (h0 : ∀ t, b < t → t < a + n → h a t = 0) (h2 : 1 ≤ i) (h3 : i ≤ m) (h4 : b + i + 2 ≤ a + n) : h b (a + n - i) = 1 := by
  have p1 := (cut_edge H hm hn T (a := a) (b := b) (p := a + n - i) h1 (Or.inl hb) (by omega) (by omega)).1
  have a1 : nb h a (b + 1) (a + n - i) = 0 := nb_zero fun t h4 h5 => h0 t (by omega) (by omega)
  rcases bit_cases (H.le b (a + n - i)) with h5 | h5
  · have a2 := nb_lt H (a := b) (p := a + n - i) (q := a + n) (Nat.le_refl _) (by omega) h5
    omega
  · exact h5
/-- the edges between the vertices before `a` and the vertices before `b` -/
theorem corner {a b i j : Nat} (h1 : a < b) (hb : h a b = 1) (h0 : ∀ t, b < t → t < a + n → h a t = 0) (h0' : ∀ t, a < t → t < b → h b t = 0)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i + j ≤ m) (h2 : b + j + 2 ≤ a + n) (h3 : a + i + 2 ≤ b) (h4 : j ≤ a) : h (a - j) (b - i) = 1 := by
  have e1 := column H hm hn T h1 hb h0 hj (by omega) h2
  have p1 := (cut_edge H hm hn T (a := b) (b := a + n - j) (p := b + n - i) (by omega) (Or.inl e1) (by omega) (by omega)).1
  have a1 : nb h b (a + n - j + 1) (b + n - i) ≤ j := by
    have a2 := nb_le H b (a + n - j + 1) (a + n + 1)
    have a3 : nb h b (a + n + 1) (b + n - i) = 0 := nb_zero fun t h5 h6 => by
      have := h0' (t - n) (by omega) (by omega)
      rw [← H.per', show t - n + n = t by omega] at this
      exact this
    rw [nb_add (r := a + n + 1) (by omega) (by omega), a3]
    omega
  have e2 : h (a + n - j) (b + n - i) = h (a - j) (b - i) := by rw [show a + n - j = a - j + n by omega, show b + n - i = b - i + n by omega, H.per, H.per']
  rcases bit_cases (H.le (a - j) (b - i)) with h5 | h5
  · have a2 := nb_lt H (a := a + n - j) (p := b + n - i) (q := b + n) (Nat.le_refl _) (by omega) (by rw [e2]; exact h5)
    omega
  · exact h5
end
end KPageCrossing

/-! ### Classes -/

/-! Every page with equality consists of `m + 1` consecutive classes of parallel edges, up to edges between consecutive vertices on the circle. -/
namespace KPageCrossing

section
variable {h : Nat → Nat → Nat} {n : Nat} (H : Cyc h n) {m : Nat} (hm : 2 ≤ m) (hn : 2 * m + 2 ≤ n) (T : Tight h n m)
include H hm hn T

/-! ## A first edge -/
/-- A shortest edge has exactly one vertex on one side. -/
theorem exists_short : ∃ v, h v (v + 2) = 1 := by
  refine Classical.byContradiction fun hc => ?_
  have h2 : ∀ v, h v (v + 2) = 0 := fun v => by
    rcases bit_cases (H.le v (v + 2)) with h1 | h1
    · exact h1
    · exact absurd ⟨v, h1⟩ hc
  have key : ∀ d, 2 ≤ d → d + 2 ≤ n → ∀ a, h a (a + d) = 0 := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro hd hd' a
      rcases Nat.eq_or_lt_of_le hd with h3 | h3
      · rw [← h3]; exact h2 a
      · rcases bit_cases (H.le a (a + d)) with h4 | h4
        · exact h4
        · have h5 : h (a + d) (a + n) = 1 := by rw [H.per', H.symm]; exact h4
          have p1 := (cut_edge H hm hn T (a := a + d) (b := a + n) (p := a + n + 2) (by omega) (Or.inl h5) (by omega) (by omega)).1
          have a1 : nb h (a + d) (a + n + 1) (a + n + 2) = 0 := by
            rw [nb_one, show a + n + 1 = a + 1 + n by omega, H.per', H.symm]
            have := ih (d - 1) (by omega) (by omega) (by omega) (a + 1)
            rw [show a + 1 + (d - 1) = a + d by omega] at this
            exact this
          have a2 : nb h (a + n) (a + n + 2) (a + d + n) = 0 := by
            rw [nb_per H, show a + n + 2 = a + 2 + n by omega, nb_per' H]
            refine nb_zero fun t h6 h7 => ?_
            have := ih (t - a) (by omega) (by omega) (by omega) a
            rw [show a + (t - a) = t by omega] at this
            exact this
          omega
  have p1 := (cut_edge H hm hn T (a := 0) (b := 1) (p := 3) (by omega) (Or.inr rfl) (by omega) (by omega)).1
  have a1 : nb h 0 (1 + 1) 3 = 0 := by rw [nb_one]; exact h2 0
  have a2 : nb h 1 3 (0 + n) = 0 := nb_zero fun t h6 h7 => by
    have := key (t - 1) (by omega) (by omega) 1
    rw [show 1 + (t - 1) = t by omega] at this
    exact this
  omega
/-- Not all vertices have joined neighbours on the circle. -/
theorem not_all_short : ∃ v, h v (v + 2) = 0 := by
  refine Classical.byContradiction fun hc => ?_
  have h2 : ∀ v, h v (v + 2) = 1 := fun v => by
    rcases bit_cases (H.le v (v + 2)) with h1 | h1
    · exact absurd ⟨v, h1⟩ hc
    · exact h1
  have key : ∀ e, nb h (e + 1) (e + m + 2) (e + 1 + n) + 1 ≤ nb h (e + 2) (e + m + 3) (e + 2 + n) := by
    intro e
    have p1 := (cut_edge H hm hn T (a := e) (b := e + 1) (p := e + m + 2) (by omega) (Or.inr rfl) (by omega) (by omega)).2
    have p2 := (cut_edge H hm hn T (a := e) (b := e + 2) (p := e + m + 2) (by omega) (Or.inl (h2 e)) (by omega) (by omega)).1
    have a1 : nb h e (e + 1 + 1) (e + m + 2) = 1 + nb h e (e + 2 + 1) (e + m + 2) := by rw [nb_add (r := e + 2 + 1) (by omega) (by omega), nb_one, h2]
    have a2 : 1 ≤ nb h (e + 1) (e + m + 2) (e + n) := by
      refine nb_pos (t := e + n - 1) (by omega) (by omega) ?_
      have := h2 (e + n - 1)
      rw [show e + n - 1 + 2 = e + 1 + n by omega, H.per', H.symm] at this
      exact this
    have a3 : nb h (e + 1) (e + m + 2) (e + 1 + n) = nb h (e + 1) (e + m + 2) (e + n) := by
      rw [show e + 1 + n = e + n + 1 by omega, nb_add (r := e + n) (by omega) (by omega), nb_one, H.prev (by omega)]; rfl
    have a4 : nb h (e + 2) (e + m + 2) (e + 2 + n) = nb h (e + 2) (e + m + 2) (e + n) + 1 := by
      rw [nb_add (r := e + n) (by omega) (by omega), nb_add (p := e + n) (r := e + n + 1) (by omega) (by omega), show e + 2 + n = e + n + 1 + 1 by omega, nb_one, nb_one,
        H.prev (a := e + 2) (t := e + n + 1) (by omega), H.per', H.symm, h2]
    have a5 : nb h (e + 2) (e + m + 2) (e + 2 + n) = h (e + 2) (e + m + 2) + nb h (e + 2) (e + m + 3) (e + 2 + n) := by
      rw [nb_add (r := e + m + 3) (by omega) (by omega)]; congr 1; exact nb_one _ _
    have a6 := H.le (e + 2) (e + m + 2)
    omega
  have grow : ∀ i, nb h 1 (m + 2) (1 + n) + i ≤ nb h (1 + i) (m + 2 + i) (1 + i + n) := by
    intro i
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih =>
      have := key i
      rw [show i + 1 = 1 + i by omega, show i + m + 2 = m + 2 + i by omega, show i + 2 = 1 + (i + 1) by omega, show i + m + 3 = m + 2 + (i + 1) by omega] at this
      omega
  have h3 := grow n
  rw [nb_per H, nb_per' H] at h3
  omega
/-- There is a vertex `e + 1` whose neighbours on the circle are not joined, while those of `e + 2` are joined. -/
theorem exists_boundary : ∃ e, 2 * n ≤ e ∧ h e (e + 2) = 0 ∧ h (e + 1) (e + 3) = 1 := by
  obtain ⟨v, hv⟩ := exists_short H hm hn T
  obtain ⟨w, hw⟩ := not_all_short H hm hn T
  refine Classical.byContradiction fun hc => ?_
  have up : ∀ (a i : Nat), h (a + i * n) (a + i * n + 2) = h a (a + 2) := by
    intro a i
    induction i with
    | zero => rw [Nat.zero_mul]; rfl
    | succ i ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, show a + i * n + n + 2 = a + i * n + 2 + n by omega, H.per, H.per']
      exact ih
  have h1 : ∀ i, h (w + 2 * n + i) (w + 2 * n + i + 2) = 0 := by
    intro i
    induction i with
    | zero => have := up w 2; rw [hw] at this; exact this
    | succ i ih =>
      rcases bit_cases (H.le (w + 2 * n + (i + 1)) (w + 2 * n + (i + 1) + 2)) with h2 | h2
      · exact h2
      · exact absurd ⟨w + 2 * n + i, by omega, ih, h2⟩ hc
  have h2 := up v (w + 2)
  have h3 : w ≤ w * n := Nat.le_mul_of_pos_right w (by omega)
  have h4 := h1 (v + (w + 2) * n - (w + 2 * n))
  have h5 : (w + 2) * n = w * n + 2 * n := Nat.add_mul _ _ _
  rw [show w + 2 * n + (v + (w + 2) * n - (w + 2 * n)) = v + (w + 2) * n by omega, h2, hv] at h4
  omega
/-- Two vertices `a` and `b` such that `b` is the last neighbour of `a` in one direction and `a` is the last neighbour of `b` in the other direction. -/
theorem exists_first : ∃ a b, 2 * n ≤ a ∧ a + m + 1 ≤ b ∧ b ≤ a + m + 2 ∧ b + 2 ≤ a + n ∧ h a b = 1 ∧ (∀ t, b < t → t < a + n → h a t = 0) ∧ ∀ t, a < t → t < b → h b t = 0 := by
  obtain ⟨e, he, h0, h1⟩ := exists_boundary H hm hn T
  -- the last neighbour of `a = e + 1`
  have a1 := nb_pos (h := h) (a := e + 1) (p := e + 3) (q := e + 1 + n) (t := e + 3) (by omega) (by omega) h1
  obtain ⟨b, b1, b2, b3, b4⟩ := last_one (h := h) (a := e + 1) (p := e + 3) (e + 1 + n - (e + 3)) (e + 1 + n) (by omega) (by omega) (H.le _)
  have b5 : b + 1 ≠ e + 1 + n := fun h2 => by have := H.prev h2; omega
  -- `a` has at least `m` neighbours
  have p1 := (cut_edge H hm hn T (a := e) (b := e + 1) (p := e + 3) (by omega) (Or.inr rfl) (by omega) (by omega)).1
  have a2 : nb h e (e + 1 + 1) (e + 3) = 0 := by rw [show e + 3 = e + 1 + 1 + 1 by omega, nb_one]; exact h0
  -- they are consecutive
  have full : ∀ t, e + 3 ≤ t → t ≤ b → h (e + 1) t = 1 := by
    intro t0 h2 h3
    rcases bit_cases (H.le (e + 1) t0) with h4 | h4
    · exfalso
      have c0 : t0 ≠ e + 3 := by rintro rfl; omega
      have c0' : t0 ≠ b := by rintro rfl; omega
      have n1 := nb_pos (h := h) (a := e + 1) (p := t0 + 1) (q := b + 1) (t := b) (by omega) (by omega) b3
      have n2 := nb_pos (h := h) (a := e + 1) (p := e + 3) (q := t0) (t := e + 3) (by omega) (by omega) h1
      obtain ⟨c, c1, c2, c3, c4⟩ := first_one (h := h) (a := e + 1) (q := b + 1) (b + 1 - (t0 + 1)) (t0 + 1) (by omega) (by omega) (H.le _)
      obtain ⟨d, d1, d2, d3, d4⟩ := last_one (h := h) (a := e + 1) (p := e + 3) (t0 - (e + 3)) t0 (by omega) (by omega) (H.le _)
      have z : ∀ t, d < t → t < c → h (e + 1) t = 0 := fun t h5 h6 => by
        rcases (by omega : t < t0 ∨ t = t0 ∨ t0 < t) with h7 | h7 | h7
        · exact d4 t h5 h7
        · rw [h7]; exact h4
        · exact c4 t (by omega) h6
      have g := (gap H hm hn T (a := e + 1) (b := d) (c := c) (by omega) (by omega) (by omega) d3 c3 z).2
      have n3 : nb h (e + 1) (e + 3) (e + n) = nb h (e + 1) (e + 3) (d + 1) + (nb h (e + 1) (d + 1) c + nb h (e + 1) c (e + n)) := by
        rw [nb_add (r := d + 1) (by omega) (by omega), nb_add (p := d + 1) (r := c) (by omega) (by omega)]
      have n4 : nb h (e + 1) (d + 1) c = 0 := nb_zero fun t h5 h6 => z t (by omega) h6
      have n5 := nb_le H (e + 1) (e + 3) (d + 1)
      have n6 := nb_le H (e + 1) c (e + n)
      omega
    · exact h4
  have a3 : nb h (e + 1) (e + 3) (e + n) = b - e - 2 := by
    rw [nb_add (r := b + 1) (by omega) (by omega), nb_full fun t h2 h3 => full t h2 (by omega), nb_zero fun t h2 h3 => b4 t (by omega) (by omega)]; omega
  have low : e + 1 + m + 1 ≤ b := by omega
  -- there are at most `m + 1` neighbours
  have up : b ≤ e + 1 + m + 2 := by
    refine Classical.byContradiction fun hc => ?_
    have q1 := (cut_edge H hm hn T (a := e + 1) (b := e + 1 + 1) (p := e + m + 3) (by omega) (Or.inr rfl) (by omega) (by omega)).2
    have c1 : nb h (e + 1) (e + 1 + 1 + 1) (e + m + 3) = m := by rw [nb_full fun t h2 h3 => full t (by omega) (by omega)]; omega
    have c2 : nb h (e + 1 + 1) (e + m + 3) (e + 1 + n) = nb h (e + 2) (e + m + 3) (e + n) + h (e + 2) (e + n) := by
      rw [show e + 1 + n = e + n + 1 by omega, nb_add (r := e + n) (by omega) (by omega), nb_one]
    have q2 := (cut_two H hm hn T (a := e) (p := e + m + 3) h0 (by omega) (by omega)).1
    have q3 := (cut_edge H hm hn T (a := e) (b := e + 1) (p := e + m + 3) (by omega) (Or.inr rfl) (by omega) (by omega)).2
    have c3 : nb h e (e + 1 + 1) (e + m + 3) = nb h e (e + 3) (e + m + 3) := by rw [nb_add (r := e + 1 + 1 + 1) (by omega) (by omega), nb_one, h0]; exact Nat.zero_add _
    have c4 : 2 ≤ nb h (e + 1) (e + m + 3) (e + n) := by
      rw [nb_add (r := e + m + 5) (by omega) (by omega), nb_full (q := e + m + 5) fun t h2 h3 => full t (by omega) (by omega)]; omega
    omega
  -- `b` is not joined to `a + 1`
  have a4 : h (e + 2) b = 0 := by
    rcases (by omega : b = e + 1 + m + 2 ∨ b = e + 1 + m + 1) with h2 | h2
    · have q1 := (cut_edge H hm hn T (a := e + 1) (b := e + 1 + 1) (p := b) (by omega) (Or.inr rfl) (by omega) (by omega)).2
      have c1 : nb h (e + 1) (e + 1 + 1 + 1) b = m := by rw [nb_full fun t h2 h3 => full t (by omega) (by omega)]; omega
      have c2 : nb h (e + 1 + 1) b (e + 1 + n) = 0 := by omega
      exact of_nb_zero c2 (Nat.le_refl b) (by omega)
    · have r1 := (cut_edge H hm hn T (a := e) (b := e + 1) (p := b + 1) (by omega) (Or.inr rfl) (by omega) (by omega)).1
      have c1 : nb h (e + 1) (b + 1) (e + n) = 0 := nb_zero fun t h3 h4 => b4 t (by omega) (by omega)
      have c2 : nb h e (e + 1 + 1) (b + 1) = nb h e (e + 3) b + h e b := by
        rw [nb_add (r := e + 1 + 1 + 1) (by omega) (by omega), nb_one, h0, Nat.zero_add, nb_add (r := b) (by omega) (by omega), nb_one]
      have c3 := H.le e b
      have c4 := nb_le H e (e + 3) b
      have r2 := (cut_two H hm hn T (a := e) (p := b) h0 (by omega) (by omega)).2
      have c5 : nb h (e + 2) b (e + n) = 0 := by omega
      exact of_nb_zero c5 (Nat.le_refl b) (by omega)
  refine ⟨e + 1, b, by omega, low, up, by omega, b3, b4, fun t h2 h3 => ?_⟩
  rcases bit_cases (H.le b t) with h4 | h4
  · exact h4
  · exfalso
    have n1 := nb_pos (h := h) (a := b) (p := e + 2) (q := b) (t := t) (by omega) h3 h4
    obtain ⟨c, c1, c2, c3, c4⟩ := first_one (h := h) (a := b) (q := b) (b - (e + 2)) (e + 2) (by omega) (by omega) (H.le _)
    have c5 : c ≠ e + 2 := by rintro rfl; rw [H.symm] at c3; omega
    have c6 : c + 1 ≠ b := by rintro rfl; rw [H.symm, H.next] at c3; omega
    have g := (gap H hm hn T (a := b) (b := e + 1 + n) (c := c + n) (by omega) (by omega) (by omega) (by rw [H.per', H.symm]; exact b3) (by rw [H.per']; exact c3) fun t h5 h6 => by
      have := c4 (t - n) (by omega) (by omega)
      rw [← H.per', show t - n + n = t by omega] at this
      exact this).2
    omega

/-! ## All edges of `m + 1` consecutive classes -/
theorem classes {a b : Nat} (ha : n ≤ a) (h1 : a + m + 1 ≤ b) (h2 : b ≤ a + m + 2) (h3 : b + 2 ≤ a + n) (hb : h a b = 1) (h0 : ∀ t, b < t → t < a + n → h a t = 0)
    (h0' : ∀ t, a < t → t < b → h b t = 0) {i u v : Nat} (hi : i ≤ m) (e : u + v + i = a + b) (h4 : u + 2 ≤ v) (h5 : v + 2 ≤ u + n) : h u v = 1 := by
  have hb' : h b (a + n) = 1 := by rw [H.per', H.symm]; exact hb
  have h0n : ∀ t, a + n < t → t < b + n → h b t = 0 := fun t h6 h7 => by
    have := h0' (t - n) (by omega) (by omega)
    rw [← H.per', show t - n + n = t by omega] at this
    exact this
  rcases (by omega : a ≤ u ∨ u + i ≤ a ∨ (u < a ∧ a < u + i)) with h6 | h6 | h6
  · obtain ⟨t, rfl⟩ : ∃ t, u = a + t := ⟨u - a, by omega⟩
    obtain ⟨s1, s2⟩ := steps H hm hn T (a := b) (b := a + n) (by omega) hb' h0n (by omega) t (by omega) (by omega)
    rcases Nat.eq_zero_or_pos i with h7 | h7
    · rw [show a + n + t = a + t + n by omega, H.per', H.symm, show b - t = v by omega] at s1
      exact s1
    · have c := column H hm hn T (a := b - t) (b := a + n + t) (i := i) (by omega) s1 s2 h7 hi (by omega)
      rw [show a + n + t = a + t + n by omega, H.per, show b - t + n - i = v + n by omega, H.per'] at c
      exact c
  · obtain ⟨j, hj⟩ : ∃ j, a = u + i + j := ⟨a - (u + i), by omega⟩
    obtain ⟨s1, s2⟩ := steps H hm hn T (a := a) (b := b) (by omega) hb h0 (by omega) j (by omega) (by omega)
    rcases Nat.eq_zero_or_pos i with h7 | h7
    · rw [show a - j = u by omega, show b + j = v by omega] at s1
      exact s1
    · have c := column H hm hn T (a := a - j) (b := b + j) (i := i) (by omega) s1 s2 h7 hi (by omega)
      rw [show b + j = v by omega, show a - j + n - i = u + n by omega, H.per', H.symm] at c
      exact c
  · rcases Nat.lt_or_ge (a + n) (b + (a - u) + 2) with h7 | h7
    · -- the edge between the two neighbours of `b`
      have e1 : v = b - 1 := by omega
      have e2 : u + n = b + 1 := by omega
      rw [H.symm, ← H.per', e1, e2]
      have p1 := (cut_edge H hm hn T (a := b - 1) (b := b) (p := b + 2) (by omega) (Or.inr (by omega)) (by omega) (by omega)).1
      have a1 : nb h (b - 1) (b + 1) (b + 2) = h (b - 1) (b + 1) := nb_one _ _
      have a2 := H.le (b - 1) (b + 1)
      have a3 : nb h b (b + 2) (b - 1 + n) = nb h b (b + 2) (a + n + 1) + nb h b (a + n + 1) (b - 1 + n) := nb_add (by omega) (by omega)
      have a4 : nb h b (a + n + 1) (b - 1 + n) = 0 := nb_zero fun t h8 h9 => h0n t (by omega) (by omega)
      have a5 := nb_le H b (b + 2) (a + n + 1)
      omega
    · have c := corner H hm hn T (a := a) (b := b) (i := i - (a - u)) (j := a - u) (by omega) hb h0 h0' (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [show a - (a - u) = u by omega, show b - (i - (a - u)) = v by omega] at c
      exact c
/-- the edges of `m + 1` consecutive classes belong to the page -/
theorem exists_classes : ∃ t, ∀ u v, u + 2 ≤ v → v + 2 ≤ u + n → v < n → (u + v + t) % n < m + 1 → h u v = 1 := by
  obtain ⟨a, b, a1, a2, a3, a4, a5, a6, a7⟩ := exists_first H hm hn T
  -- `a + b + t` is `m` modulo `n`
  refine ⟨m + (a + b) * (n - 1), fun u v h1 h2 h3 h4 => ?_⟩
  have e1 : (a + b) * (n - 1) + (a + b) = (a + b) * n := by
    obtain ⟨x, rfl⟩ : ∃ x, n = x + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.mul_succ]
  have hd := Nat.div_add_mod (u + v + (m + (a + b) * (n - 1))) n
  generalize (u + v + (m + (a + b) * (n - 1))) % n = r at *
  generalize (u + v + (m + (a + b) * (n - 1))) / n = w at *
  generalize hs : a + b = s at *
  -- the difference of the sums is a multiple of `n`
  have e2 : u + v + (m - r) + s * n = n * w + s := by omega
  have e3 : w ≤ s := by
    rcases Nat.lt_or_ge s w with h5 | h5
    · have h6 : n * (s + 1) ≤ n * w := Nat.mul_le_mul_left n h5
      rw [Nat.mul_succ, Nat.mul_comm n s] at h6
      omega
    · exact h5
  obtain ⟨d, rfl⟩ : ∃ d, s = w + d := ⟨s - w, by omega⟩
  have e4 : u + v + (m - r) + d * n = a + b := by
    rw [Nat.add_mul, Nat.mul_comm w n] at e2; omega
  -- shift the edge to the sum `a + b - (m - r)`
  have move : ∀ (d u v : Nat), u + 2 ≤ v → v + 2 ≤ u + n → ∃ u' v', u' + 2 ≤ v' ∧ v' + 2 ≤ u' + n ∧ u' + v' = u + v + d * n ∧ h u' v' = h u v := by
    intro d
    induction d with
    | zero => intro u v h1 h2; exact ⟨u, v, h1, h2, by omega, rfl⟩
    | succ d ih =>
      intro u v h1 h2
      obtain ⟨u', v', b1, b2, b3, b4⟩ := ih v (u + n) h2 (by omega)
      exact ⟨u', v', b1, b2, by rw [Nat.succ_mul]; omega, by rw [b4, H.per', H.symm]⟩
  obtain ⟨u', v', b1, b2, b3, b4⟩ := move d u v h1 h2
  rw [← b4]
  exact classes H hm hn T (by omega) a2 a3 a4 a5 a6 a7 (i := m - r) (by omega) (by omega) b1 b2
end
end KPageCrossing

/-! ### Strip -/

/-! The weight on level `m` shows that a page with equality has no other edges. -/
namespace KPageCrossing

/-! ## Consecutive classes of parallel edges -/
theorem cls_le (n r t a b : Nat) : cls n r t a b ≤ 1 := by unfold cls; split <;> omega
theorem cls_mod (n r t a b : Nat) : cls n r (t % n) a b = cls n r t a b := by unfold cls; rw [Nat.add_mod_mod]
/-- equality in `one_page` for `m` or `m + 1` consecutive classes -/
theorem cls_sharp {n m r : Nat} (h1 : 1 ≤ m) (h2 : 2 * m + 1 ≤ n) (hr : r = m ∨ r = m + 1) (t : Nat) :
    sumN m (fun i => Y (cls n r t) n i + 2 * SQ n i) = X (cls n r t) n + sumN m (SP n) := by
  have h3 := cls_equal h1 h2 hr (Nat.mod_lt t (show 0 < n by omega))
  have h4 := constants n m (by omega)
  have e : cls n r (t % n) = cls n r t := funext fun a => funext fun b => cls_mod n r t a b
  rw [e] at h3
  rw [sumN_add, sumN_mul]
  have e' : (sumN m fun i => Y (cls n r t) n i) = sumN m (Y (cls n r t) n) := rfl
  omega
/-- the weight of all edges on level `m` -/
theorem level_weight (n m : Nat) (hn : 2 * m + 2 ≤ n) : (m + 1) * t2 n (lev n m) + n * (2 * SQ n m) = n * SP n m := by
  have a1 := SP_closed n m (by omega)
  have a2 := SQ_closed n m (by omega)
  have a3 := lev_sum n m hn
  have a4 := edge_count m n
  generalize t2 n (lev n m) = l at *
  generalize (t2 n fun _ _ => m) = c at *
  generalize SP n m = p at *
  generalize SQ n m = q at *
  obtain ⟨x, rfl⟩ : ∃ x, n = x + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel] at a4
  grind
/-- On level `m` every `m + 1` consecutive classes have the least possible weight. -/
theorem cls_level {n m : Nat} (hm : 1 ≤ m) (hn : 2 * m + 2 ≤ n) (t : Nat) : Y (cls n (m + 1) t) n m + 2 * SQ n m = SP n m := by
  have e : cls n (m + 1) (t % n) = cls n (m + 1) t := funext fun a => funext fun b => cls_mod n (m + 1) t a b
  rw [← e]
  refine eq_of_sum_eq (F := fun t => Y (cls n (m + 1) t) n m + 2 * SQ n m) (G := fun _ => SP n m) n (fun t _ => ?_) ?_ (t % n) (Nat.mod_lt t (by omega))
  · obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
    have h1 := (levels_eq (cls_le n (q + 1 + 1) t) (n := n) (q := q) (by omega) (cls_sharp (by omega) (by omega) (Or.inr rfl) t)).2
    have h2 := levels_low (cls_le n (q + 1 + 1) t) (n := n) (i := q + 1) (by omega)
    show Y (cls n (q + 1 + 1) t) n (q + 1) + 2 * SQ n (q + 1) ≤ SP n (q + 1)
    omega
  · rw [sumN_add, sumN_const, sumN_const, cls_weight_sum n (m + 1) m (by omega)]
    exact level_weight n m hn
theorem lev_edge {n i a b : Nat} (hb : b < n) (h : ¬ (a + 2 ≤ b ∧ b + 2 ≤ a + n)) : lev n i a b = 0 := by unfold lev out; omega

/-- A page with equality for `m` and on level `m` consists of `m + 1` consecutive classes, up to edges between consecutive vertices on the circle. -/
theorem exists_strip {h : Nat → Nat → Nat} {n : Nat} (H : Cyc h n) {m : Nat} (hm : 2 ≤ m) (hn : 2 * m + 2 ≤ n) (T : Tight h n m) :
    ∃ t, ∀ u v, u + 2 ≤ v → v + 2 ≤ u + n → v < n → (h u v = 1 ↔ (u + v + t) % n < m + 1) := by
  obtain ⟨t, ht⟩ := exists_classes H hm hn T
  refine ⟨t, fun u v h1 h2 h3 => ⟨fun h4 => ?_, ht u v h1 h2 h3⟩⟩
  have e : cls n (m + 1) t u v * lev n m u v = h u v * lev n m u v := by
    refine eq_of_t2_eq (F := fun a b => cls n (m + 1) t a b * lev n m a b) (G := fun a b => h a b * lev n m a b) (fun a b hab hb => ?_) ?_ (by omega) h3
    · rcases Classical.em (a + 2 ≤ b ∧ b + 2 ≤ a + n) with h5 | h5
      · refine Nat.mul_le_mul_right _ ?_
        show cls n (m + 1) t a b ≤ h a b
        by_cases h6 : (a + b + t) % n < m + 1
        · rw [ht a b h5.1 h5.2 hb h6]; exact cls_le _ _ _ _ _
        · unfold cls; rw [if_neg h6]; exact Nat.zero_le _
      · rw [lev_edge hb h5]; exact Nat.le_refl _
    · have h5 := T.weight
      have h6 := cls_level (n := n) (m := m) (by omega) hn t
      unfold Y at h5 h6
      omega
  have h5 : 1 ≤ lev n m u v := by unfold lev out; omega
  rw [h4, Nat.one_mul] at e
  by_cases h6 : (u + v + t) % n < m + 1
  · exact h6
  · unfold cls at e
    rw [if_neg h6, Nat.zero_mul] at e; omega

/-! ## From the line to the circle -/
/-- the page `g`, without edges between consecutive vertices, as a function on the circle -/
def onCircle (g : Nat → Nat → Nat) (n a b : Nat) : Nat :=
  if min (a % n) (b % n) + 2 ≤ max (a % n) (b % n) ∧ max (a % n) (b % n) + 2 ≤ min (a % n) (b % n) + n then g (min (a % n) (b % n)) (max (a % n) (b % n)) else 0
theorem onCircle_cyc {g : Nat → Nat → Nat} (hg : ∀ a b, g a b ≤ 1) (n : Nat) : Cyc (onCircle g n) n where
  le a b := by unfold onCircle; split; exact hg _ _; omega
  symm a b := by unfold onCircle; rw [Nat.min_comm, Nat.max_comm]
  per a b := by unfold onCircle; rw [Nat.add_mod_right]
  next a := by
    unfold onCircle
    refine if_neg fun h => ?_
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp only [Nat.mod_zero] at h; omega
    · have h1 := Nat.mod_lt a h0
      rw [show (a + 1) % n = (a % n + 1) % n by rw [Nat.mod_add_mod]] at h
      rcases (by omega : a % n + 1 < n ∨ a % n + 1 = n) with h2 | h2
      · rw [Nat.mod_eq_of_lt h2] at h; omega
      · rw [h2, Nat.mod_self] at h; omega
theorem onCircle_eq (g : Nat → Nat → Nat) {n a b : Nat} (h1 : a + 2 ≤ b) (h2 : b + 2 ≤ a + n) (h3 : b < n) : onCircle g n a b = g a b := by
  unfold onCircle
  rw [Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt (show a < n by omega), show min a b = a by omega, show max a b = b by omega, if_pos ⟨h1, h2⟩]
theorem onCircle_X (g : Nat → Nat → Nat) (n : Nat) : X (onCircle g n) n = X g n :=
  t4_congr fun a b c d _ _ _ _ => by rw [onCircle_eq g (by omega) (by omega) (by omega), onCircle_eq g (by omega) (by omega) (by omega)]
theorem onCircle_Y (g : Nat → Nat → Nat) (n i : Nat) : Y (onCircle g n) n i = Y g n i :=
  t2_congr fun a b _ hb => by
    rcases Classical.em (a + 2 ≤ b ∧ b + 2 ≤ a + n) with h | h
    · rw [onCircle_eq g h.1 h.2 hb]
    · rw [lev_edge hb h, Nat.mul_zero, Nat.mul_zero]
theorem onCircle_tight {g : Nat → Nat → Nat} {n m : Nat} (T : Tight g n m) : Tight (onCircle g n) n m where
  low := by rw [onCircle_X, ← T.low]; exact sumN_congr fun i _ => by rw [onCircle_Y]
  weight := by rw [onCircle_Y]; exact T.weight

/-- One page, with the vertices `0, …, n - 1` in this order: the bound is attained for `m` and on level `m` only by `m + 1` consecutive classes of parallel edges. -/
theorem page_strip {g : Nat → Nat → Nat} (hg : ∀ a b, g a b ≤ 1) {n m : Nat} (hm : 2 ≤ m) (hn : 2 * m + 2 ≤ n) (T : Tight g n m) :
    ∃ t, ∀ u v, u + 2 ≤ v → v + 2 ≤ u + n → v < n → (g u v = 1 ↔ (u + v + t) % n < m + 1) := by
  obtain ⟨t, ht⟩ := exists_strip (onCircle_cyc hg n) hm hn (onCircle_tight T)
  exact ⟨t, fun u v h1 h2 h3 => by rw [← ht u v h1 h2 h3, onCircle_eq g h1 h2 h3]⟩
end KPageCrossing

/-! ### Pages -/

/-! Drawings of `K_n` on `k` pages with `Z_k(n)` crossings: every page satisfies the one-page inequality with equality. -/
namespace KPageCrossing

section
variable (k n : Nat)
theorem le_blk {p u : Nat} (hp : p < k) (h : start k n (p + 1) ≤ u) : p + 1 ≤ blk k n u := by
  have h1 : (sumN k fun q => if q < p + 1 then 1 else 0) ≤ blk k n u := by
    refine sumN_le fun q _ => ?_
    by_cases h2 : q < p + 1
    · have := start_mono k n (show q + 1 ≤ p + 1 by omega)
      rw [if_pos h2, if_pos (by omega)]
    · rw [if_neg h2]; exact Nat.zero_le _
  rw [count_lt] at h1; omega
theorem blk_iff {p u : Nat} (hp : p < k) : blk k n u = p ↔ start k n p ≤ u ∧ u < start k n p + size k n p := by
  rw [← start_succ]
  constructor
  · intro h
    constructor
    · rcases Nat.lt_or_ge u (start k n p) with h1 | h1
      · have := blk_lt k n h1; omega
      · exact h1
    · rcases Nat.lt_or_ge u (start k n (p + 1)) with h1 | h1
      · exact h1
      · have := le_blk k n hp h1; omega
  · intro h; exact blk_eq k n hp h.1 h.2
/-- the pages of the standard drawing and its rotations -/
theorem rotd_page (hk : 0 < k) (h0 : 0 < n) {p : Nat} (hp : p < k) (t : Nat) : pg (rotd (blk k n) n t) p = cls n (size k n p) (t + (n - start k n p)) := by
  funext a b
  have h1 := start_succ k n p
  have h2 := start_mono k n (show p + 1 ≤ k by omega)
  rw [start_last k n hk] at h2
  have h3 := blk_iff k n (u := (a + b + t) % n) hp
  have h4 := Nat.mod_lt (a + b + t) h0
  have e : (a + b + (t + (n - start k n p))) % n = ((a + b + t) % n + (n - start k n p)) % n := by rw [Nat.mod_add_mod, ← Nat.add_assoc]
  unfold pg rotd cls
  rw [e]
  generalize (a + b + t) % n = x at *
  have h5 : (x + (n - start k n p)) % n < size k n p ↔ blk k n x = p := by
    rw [h3]
    rcases Nat.lt_or_ge x (start k n p) with h6 | h6
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [show x + (n - start k n p) = x - start k n p + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  by_cases h6 : blk k n x = p
  · rw [if_pos h6, if_pos (h5.2 h6)]
  · rw [if_neg h6, if_neg fun h7 => h6 (h5.1 h7)]
/-- all rotations of the standard drawing have the number of crossings of the lower bound -/
theorem rotd_crossings (hk : 0 < k) (h0 : 0 < n) (t : Nat) : 24 * T (rotd (blk k n) n t) n = Z24 k n := by
  have hb : ∀ t a b, rotd (blk k n) n t a b < k := fun t a b => blk_lt k n (by rw [start_last k n hk]; exact Nat.mod_lt _ h0)
  have h1 := rotations_sum k n hk
  have h2 := eq_of_sum_eq (F := fun _ => Z24 k n) (G := fun t => 24 * T (rotd (blk k n) n t) n) n (fun t _ => lower_ordered hk _ (hb t) n) (by rw [sumN_const, sumN_mul, h1]) (t % n) (Nat.mod_lt t h0)
  have e : rotd (blk k n) n (t % n) = rotd (blk k n) n t := funext fun a => funext fun b => by unfold rotd; rw [Nat.add_mod_mod]
  rw [e] at h2
  exact h2.symm
end

section
variable {k n m : Nat} (hm : 1 ≤ m) (hn : 2 * m + 1 ≤ n) (hk : 0 < k)
include hm hn
/-- the sum of the one-page inequalities over the pages of a drawing -/
theorem sum_pages (col : Nat → Nat → Nat) (hcol : ∀ a b, col a b < k) :
    (∀ p, p < k → sumN m (fun i => Y (pg col p) n i + 2 * SQ n i) ≤ X (pg col p) n + sumN m (SP n)) ∧
    (sumN k fun p => sumN m fun i => Y (pg col p) n i + 2 * SQ n i) = sumN m (fun i => t2 n (lev n i) + k * (2 * SQ n i)) ∧
    (sumN k fun p => X (pg col p) n + sumN m (SP n)) = T col n + k * sumN m (SP n) := by
  refine ⟨fun p _ => ?_, ?_, ?_⟩
  · obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
    exact one_page (pg_le col p) n q (by omega)
  · rw [sumN_comm]
    exact sumN_congr fun i _ => by rw [sumN_add, sumN_const, Y_pages col hcol]
  · rw [sumN_add, sumN_const, ← T_pages col hcol]
include hk
/-- the value of the bound -/
theorem bound_value (hs : ∀ p, p < k → size k n p = m ∨ size k n p = m + 1) :
    24 * sumN m (fun i => t2 n (lev n i) + k * (2 * SQ n i)) = Z24 k n + 24 * (k * sumN m (SP n)) := by
  have hb : ∀ a b, rotd (blk k n) n 0 a b < k := fun a b => blk_lt k n (by rw [start_last k n hk]; exact Nat.mod_lt _ (by omega))
  obtain ⟨_, h2, h3⟩ := sum_pages hm hn _ hb
  have h4 : (sumN k fun p => sumN m fun i => Y (pg (rotd (blk k n) n 0) p) n i + 2 * SQ n i) = sumN k fun p => X (pg (rotd (blk k n) n 0) p) n + sumN m (SP n) := by
    refine sumN_congr fun p hp => ?_
    rw [rotd_page k n hk (by omega) hp]
    exact cls_sharp hm hn (hs p hp) _
  have h5 := rotd_crossings k n hk (by omega) 0
  omega
/-- A drawing has `Z_k(n)` crossings if and only if every page satisfies the one-page inequality with equality. -/
theorem optimal_iff (hs : ∀ p, p < k → size k n p = m ∨ size k n p = m + 1) (col : Nat → Nat → Nat) (hcol : ∀ a b, col a b < k) :
    24 * T col n = Z24 k n ↔ ∀ p, p < k → sumN m (fun i => Y (pg col p) n i + 2 * SQ n i) = X (pg col p) n + sumN m (SP n) := by
  obtain ⟨h1, h2, h3⟩ := sum_pages hm hn col hcol
  have h4 := bound_value hm hn hk hs
  constructor
  · intro h
    exact eq_of_sum_eq k h1 (by omega)
  · intro h
    have := sumN_congr h
    omega
end

end KPageCrossing

/-! ### Main -/

/-! The `k`-page crossing number of the complete graph `K_n`, for all `k ≥ 1` and all `n`. -/
namespace KPageCrossing

/-- Every `k`-page drawing of `K_n` has at least `Z24 k n / 24` crossings. -/
theorem lower_bound {n k : Nat} (hk : 1 ≤ k) (D : BookDrawing n k) : Z24 k n ≤ 24 * crossings D := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; simp [Z24, strip, Nat.zero_div, Nat.zero_mod]
  · obtain ⟨s, h1, h2⟩ := sorted h0 D.pos D.pos_inj
    rw [ordered D s h1 h2]
    exact lower_ordered hk _ (fun a b => (D.page (s a) (s b)).isLt) n

/-- The drawing of Damiani, D'Antona and Salemi: the page of the edge between `i` and `j` is the block that contains `(i + j) mod n`. -/
def blockDrawing (n k : Nat) (hk : 1 ≤ k) : BookDrawing n k where
  pos i := i.val
  pos_inj _ _ h := Fin.ext h
  page i j := ⟨blk k n ((i.val + j.val) % n), blk_lt k n (by rw [start_last k n hk]; exact Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))⟩
  page_symm i j := Fin.ext (by dsimp only; rw [Nat.add_comm])

theorem upper_bound (n k : Nat) (hk : 1 ≤ k) : 24 * crossings (blockDrawing n k hk) = Z24 k n := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; simp [crossings, sumFin, Z24, strip, Nat.zero_div, Nat.zero_mod]
  · have h1 : ∀ F : Fin n → Nat, sumFin n F = sumN n fun i => F ⟨i % n, Nat.mod_lt _ h0⟩ := by
      intro F
      unfold sumFin
      rw [sum_list ⟨0, h0⟩, List.length_finRange]
      refine sumN_congr fun i hi => congrArg F (Fin.ext ?_)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_finRange]; exact hi)]
      simp [Nat.mod_eq_of_lt hi]
    rw [ordered (blockDrawing n k hk) (fun i => ⟨i % n, Nat.mod_lt _ h0⟩) h1 (fun i j hi hj => by
      show i % n < j % n ↔ _
      rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]), ← upper_ordered k n hk]
    congr 1
    refine t4_congr fun a b c d hab hbc hcd hd => ?_
    show (if blk k n ((a % n + c % n) % n) = blk k n ((b % n + d % n) % n) then 1 else 0) = if rotd (blk k n) n 0 a c = rotd (blk k n) n 0 b d then 1 else 0
    unfold rotd
    rw [← Nat.add_mod, ← Nat.add_mod, Nat.add_zero, Nat.add_zero]

/-! ## Two pages -/
theorem Z24_two (n : Nat) : Z24 2 n = 6 * (n / 2 * ((n - 1) / 2) * ((n - 2) / 2) * ((n - 3) / 2)) := by
  unfold Z24 strip
  obtain ⟨m, hm⟩ : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := ⟨n / 2, by omega⟩
  rcases hm with h | h
  · subst h
    rw [show 2 * m % 2 = 0 by omega, show 2 * m / 2 = m by omega, show (2 * m - 1) / 2 = m - 1 by omega, show (2 * m - 2) / 2 = m - 1 by omega, show (2 * m - 3) / 2 = m - 2 by omega]
    rcases (by omega : m = 0 ∨ m = 1 ∨ 2 ≤ m) with h1 | h1 | h1
    · subst h1; rfl
    · subst h1; rfl
    · obtain ⟨x, rfl⟩ : ∃ x, m = x + 2 := ⟨m - 2, by omega⟩
      rw [show 2 * (2 * (x + 2)) - 3 - (x + 2) = 3 * x + 3 by omega, show x + 2 - 1 = x + 1 by omega, show x + 2 - 2 = x by omega]
      grind
  · subst h
    rw [show (2 * m + 1) % 2 = 1 by omega, show (2 * m + 1) / 2 = m by omega, show (2 * m + 1 - 1) / 2 = m by omega, show (2 * m + 1 - 2) / 2 = m - 1 by omega, show (2 * m + 1 - 3) / 2 = m - 1 by omega]
    rcases (by omega : m = 0 ∨ m = 1 ∨ 2 ≤ m) with h1 | h1 | h1
    · subst h1; rfl
    · subst h1; rfl
    · obtain ⟨x, rfl⟩ : ∃ x, m = x + 2 := ⟨m - 2, by omega⟩
      rw [show 2 * (2 * (x + 2) + 1) - 3 - (x + 2 + 1) = 3 * x + 4 by omega, show 2 * (2 * (x + 2) + 1) - 3 - (x + 2) = 3 * x + 5 by omega,
        show x + 2 + 1 - 1 = x + 2 by omega, show x + 2 + 1 - 2 = x + 1 by omega, show x + 2 - 1 = x + 1 by omega, show x + 2 - 2 = x by omega]
      grind
/-- For two pages the formula is the number `Z(n)` of the Harary–Hill conjecture. This case was proved by Ábrego, Aichholzer, Fernández-Merchant, Ramos and Salazar. -/
theorem crossing_number_two (n c : Nat) : IsCrossingNumber n 2 c ↔ 4 * c = n / 2 * ((n - 1) / 2) * ((n - 2) / 2) * ((n - 3) / 2) := by
  have h1 := Z24_two n
  have h2 := upper_bound n 2 (by omega)
  constructor
  · intro ⟨⟨D, hD⟩, h⟩
    have h3 := lower_bound (by omega) D
    have h4 := h (blockDrawing n 2 (by omega))
    omega
  · intro h
    refine ⟨⟨blockDrawing n 2 (by omega), by omega⟩, fun D => ?_⟩
    have h3 := lower_bound (by omega) D
    omega
/-! ## Arbitrary positions of the vertices -/
theorem isCrossingNumber_iff {n k : Nat} (hk : 1 ≤ k) (D : BookDrawing n k) : IsCrossingNumber n k (crossings D) ↔ 24 * crossings D = Z24 k n := by
  have h1 := upper_bound n k hk
  have h2 := lower_bound hk D
  constructor
  · intro h
    have := h.2 (blockDrawing n k hk)
    omega
  · intro h
    refine ⟨⟨D, rfl⟩, fun D' => ?_⟩
    have := lower_bound hk D'
    omega
end KPageCrossing

/-! ### Split -/

namespace KPageCrossing

/-- equality in the one-page inequality for `m` -/
def Sharp (g : Nat → Nat → Nat) (n m : Nat) : Prop := sumN m (fun i => Y g n i + 2 * SQ n i) = X g n + sumN m (SP n)
theorem Sharp.congr {g g' : Nat → Nat → Nat} {n m : Nat} (h : ∀ a b, a < b → b < n → g a b = g' a b) (hs : Sharp g n m) : Sharp g' n m := by
  unfold Sharp at *
  have e1 : ∀ i, Y g' n i = Y g n i := fun i => t2_congr fun a b hab hb => by rw [h a b hab hb]
  have e2 : X g' n = X g n := t4_congr fun a b c d hab hbc hcd hd => by rw [h a c (by omega) (by omega), h b d (by omega) hd]
  rw [e2, ← hs]
  exact sumN_congr fun i _ => by rw [e1]
/-- crossings between the edges of `g` and the edges of `s` -/
def between (g s : Nat → Nat → Nat) (n : Nat) : Nat := t4 n fun a b c d => g a c * s b d + s a c * g b d
theorem X_add (g s : Nat → Nat → Nat) (n : Nat) : X (fun a b => g a b + s a b) n = X g n + between g s n + X s n := by
  unfold X between
  rw [← t4_add, ← t4_add]
  exact t4_congr fun a b c d _ _ _ _ => by grind
theorem Y_add (g s : Nat → Nat → Nat) (n i : Nat) : Y (fun a b => g a b + s a b) n i = Y g n i + Y s n i := by
  unfold Y
  rw [← t2_add]
  exact t2_congr fun a b _ _ => Nat.add_mul _ _ _

/-- Let the edges of `c` be pairwise non-crossing. If `g` and `g + c` satisfy the one-page inequality with equality, then so does `g` with an arbitrary part of the edges of `c`. -/
theorem split_sharp {g c s : Nat → Nat → Nat} {n m : Nat} (hm : 1 ≤ m) (hn : 2 * m + 1 ≤ n) (h1 : ∀ a b, g a b + c a b ≤ 1) (h2 : ∀ a b, s a b ≤ c a b)
    (hc : ∀ a b x y, a < b → b < x → x < y → y < n → c a x * c b y = 0) (hg : Sharp g n m) (hgc : Sharp (fun a b => g a b + c a b) n m) : Sharp (fun a b => g a b + s a b) n m := by
  -- the inequality for every part of `c`
  have part : ∀ s : Nat → Nat → Nat, (∀ a b, s a b ≤ c a b) → X s n = 0 ∧ sumN m (Y s n) ≤ between g s n := by
    intro s hs
    have e1 : X s n = 0 := by
      unfold X
      rw [t4_congr (G := fun _ _ _ _ => 0) fun a b x y h3 h4 h5 h6 => ?_]
      · unfold t4 t3 t2; simp only [sumN_zero]
      · have a1 := Nat.mul_le_mul (hs a x) (hs b y)
        rw [hc a b x y h3 h4 h5 h6] at a1
        exact Nat.le_zero.1 a1
    refine ⟨e1, ?_⟩
    obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
    have h3 := one_page (g := fun a b => g a b + s a b) (fun a b => by have := h1 a b; have := hs a b; show g a b + s a b ≤ 1; omega) n q (by omega)
    rw [X_add, e1] at h3
    simp only [Y_add] at h3
    unfold Sharp at hg
    rw [sumN_add] at h3 hg
    rw [sumN_add] at h3
    have e2 : (sumN (q + 1) fun i => Y s n i) = sumN (q + 1) (Y s n) := rfl
    omega
  have hs' : ∀ a b, c a b - s a b ≤ c a b := fun a b => Nat.sub_le _ _
  obtain ⟨a1, a2⟩ := part s h2
  obtain ⟨b1, b2⟩ := part (fun a b => c a b - s a b) hs'
  obtain ⟨c1, _⟩ := part c fun a b => Nat.le_refl _
  have e1 : between g c n = between g s n + between g (fun a b => c a b - s a b) n := by
    unfold between
    rw [← t4_add]
    refine t4_congr fun a b x y _ _ _ _ => ?_
    have := h2 a x
    have := h2 b y
    show g a x * c b y + c a x * g b y = (g a x * s b y + s a x * g b y) + (g a x * (c b y - s b y) + (c a x - s a x) * g b y)
    have e3 : c b y = s b y + (c b y - s b y) := by omega
    have e4 : c a x = s a x + (c a x - s a x) := by omega
    generalize c b y - s b y = u at *
    generalize c a x - s a x = v at *
    rw [e3, e4]; grind
  have e2 : sumN m (Y c n) = sumN m (Y s n) + sumN m (Y (fun a b => c a b - s a b) n) := by
    rw [← sumN_add]
    refine sumN_congr fun i _ => ?_
    unfold Y
    rw [← t2_add]
    refine t2_congr fun a b _ _ => ?_
    have := h2 a b
    show c a b * lev n i a b = s a b * lev n i a b + (c a b - s a b) * lev n i a b
    rw [← Nat.add_mul]
    congr 1; omega
  unfold Sharp at hg hgc ⊢
  rw [X_add, c1] at hgc
  rw [X_add, a1]
  simp only [Y_add] at hgc ⊢
  rw [sumN_add] at hg hgc ⊢
  rw [sumN_add] at hgc ⊢
  have e3 : (sumN m fun i => Y s n i) = sumN m (Y s n) := rfl
  have e4 : (sumN m fun i => Y c n i) = sumN m (Y c n) := rfl
  have e5 : (sumN m fun i => Y g n i) = sumN m (Y g n) := rfl
  omega

end KPageCrossing

/-! ### Arms -/

/-! Two pages and an odd number `n = 2 m + 1` of vertices: the conditions for equality for every pair of vertices and every way to cut the circle, for both pages. -/
namespace KPageCrossing

section
variable {g : Nat → Nat → Nat} (hg : ∀ a b, g a b ≤ 1) {n : Nat}
include hg
/-- equality in `one_page` gives equality on every level below `m` -/
theorem levels_eq_low {q : Nat} (hq : 2 * q + 3 ≤ n) (h : Sharp g n (q + 1)) {j : Nat} (hj : j ≤ q) : 3 * SQ n j = SL g n j + SL (co g) n j := by
  unfold Sharp at h
  have hid := crossing_identity hg n
  let A : Nat → Nat := fun j => t2 n fun a b => min (min (L g n a b) (L (co g) n a b)) j
  let B : Nat → Nat := fun j => t2 n fun a b => lev n j a b
  have e1 : t2 n (fun a b => L g n a b * L (co g) n a b) = sumN (n - 2 + 1) fun i => A (min i (n - 2 - i)) := by
    show _ = sumN (n - 2 + 1) fun i => t2 n fun a b => min (min (L g n a b) (L (co g) n a b)) (min i (n - 2 - i))
    rw [← t2_sumN]
    refine t2_congr fun a b hab hb => ?_
    rw [← prod_min, L_co hg n a b hab hb]
  have hs : ∀ a b, a < b → b < n → (b - a - 1) + out n a b = n - 2 := fun a b _ _ => by unfold out; omega
  have e2 : t2 n (fun a b => (b - a - 1) * out n a b) = sumN (n - 2 + 1) fun i => B (min i (n - 2 - i)) := by
    show _ = sumN (n - 2 + 1) fun i => t2 n fun a b => min (min (b - a - 1) (out n a b)) (min i (n - 2 - i))
    rw [← t2_sumN]
    refine t2_congr fun a b hab hb => ?_
    rw [← prod_min, hs a b hab hb]
  have e3 : t2 n (fun a b => g a b * ((b - a - 1) * out n a b)) = sumN (n - 2 + 1) fun i => Y g n (min i (n - 2 - i)) := by
    show _ = sumN (n - 2 + 1) fun i => t2 n fun a b => g a b * min (min (b - a - 1) (out n a b)) (min i (n - 2 - i))
    rw [← t2_sumN]
    refine t2_congr fun a b hab hb => ?_
    rw [sumN_mul, ← prod_min (b - a - 1), hs a b hab hb]
  rw [e1, e2, e3, sym_split A (n - 2) q (by omega), sym_split B (n - 2) q (by omega), sym_split (Y g n) (n - 2) q (by omega)] at hid
  have hA : ∀ j, 2 * j + 2 ≤ n → A j + (SL g n j + SL (co g) n j) = t2 n fun _ _ => j := by
    intro j hj
    show t2 n _ + (t2 n _ + t2 n _) = _
    rw [← t2_add, ← t2_add]
    refine t2_congr fun a b hab hb => ?_
    have := L_co hg n a b hab hb
    omega
  have hB : ∀ j, 2 * j + 2 ≤ n → B j + (SP n j + SQ n j) = t2 n fun _ _ => j := by
    intro j hj
    show t2 n _ + (t2 n _ + t2 n _) = _
    rw [← t2_add, ← t2_add]
    refine t2_congr fun a b hab hb => ?_
    have := hs a b hab hb
    unfold lev; omega
  have h1 := sumN_le (n := n - 2 - 1 - 2 * q) (F := fun t => A (min (q + 1 + t) (n - 2 - (q + 1 + t))))
    (G := fun t => B (min (q + 1 + t) (n - 2 - (q + 1 + t))) + Y g n (min (q + 1 + t) (n - 2 - (q + 1 + t)))) fun t ht => by
      have a1 := hA (min (q + 1 + t) (n - 2 - (q + 1 + t))) (by omega)
      have a2 := hB (min (q + 1 + t) (n - 2 - (q + 1 + t))) (by omega)
      have a3 := levels_middle hg (n := n) (i := min (q + 1 + t) (n - 2 - (q + 1 + t))) (by omega)
      show A _ ≤ _
      omega
  have h2' : ∀ j, j < q + 1 → A j + 2 * SQ n j ≤ B j + SP n j := by
    intro j hj
    have a1 := hA j (by omega)
    have a2 := hB j (by omega)
    have a3 := levels_low hg (n := n) (i := j) (by omega)
    omega
  have h2 := sumN_le h2'
  have c2 : sumN (q + 1) (fun j => A j + 2 * SQ n j) = sumN (q + 1) fun j => B j + SP n j := by
    rw [sumN_add] at h1 h2 h ⊢
    rw [sumN_add, sumN_mul] at h2 ⊢
    rw [sumN_mul] at h
    omega
  have a0 := eq_of_sum_eq _ h2' c2 j (by omega)
  have a1 := hA j (by omega)
  have a2 := hB j (by omega)
  omega
/-- The condition for an edge: it has at least `m - 1` vertices on its left side, or one of the two arms is full. It holds for the page and for its complement. -/
theorem arms_full {q : Nat} (hq : 2 * q + 3 ≤ n) (h : Sharp g n (q + 1)) {a b : Nat} (hab : a < b) (hb : b < n) :
    (U g a b = a ∨ R g n a b = n - 1 - b ∨ q ≤ L g n a b) ∧ (U (co g) a b = a ∨ R (co g) n a b = n - 1 - b ∨ q ≤ L (co g) n a b) := by
  have main : ∀ {f : Nat → Nat → Nat}, (∀ a b, f a b ≤ 1) → (∀ j, j ≤ q → 3 * SQ n j = SL f n j + SL (co f) n j) → U f a b = a ∨ R f n a b = n - 1 - b ∨ q ≤ L f n a b := by
    intro f hf hl
    rcases Nat.lt_or_ge (L f n a b) q with h1 | h1
    · have h2 := hl (L f n a b + 1) (by omega)
      have h3 := second_bound hf n (L f n a b + 1) (by omega)
      have h4 := second_bound (co_le f) n (L f n a b + 1) (by omega)
      have h5 : t2 n (fun x y => (1 - f x y) * (L f n a b + 1 - out n x y)) + t2 n (fun x y => (1 - co f x y) * (L f n a b + 1 - out n x y)) = t2 n fun x y => L f n a b + 1 - out n x y := by
        rw [← t2_add]
        refine t2_congr fun a b _ _ => ?_
        rcases bit_cases (hf a b) with h | h <;> unfold co <;> rw [h] <;> simp
      have h6 := second_eq hf (n := n) (i := L f n a b + 1) (by omega) (by unfold SQ SL at *; omega) hab hb
      have hR := R_le hf n a b
      have hU := U_le hf a b
      have e : L f n a b = R f n a b + U f a b + (1 - f a b) * (b - a - 1) := rfl
      omega
    · exact Or.inr (Or.inr h1)
  refine ⟨main hg fun j hj => levels_eq_low hg hq h hj, main (co_le g) fun j hj => ?_⟩
  rw [levels_eq_low hg hq h hj, show co (co g) = g from funext fun a => funext fun b => by have := hg a b; unfold co; omega, Nat.add_comm]
end

/-- the two pages of a drawing of `K_n` on two pages, as functions on the circle, together with the conditions for equality -/
structure Pair (h h' : Nat → Nat → Nat) (n m : Nat) : Prop where
  H : Cyc h n
  H' : Cyc h' n
  sum : ∀ a b, a + 2 ≤ b → b + 2 ≤ a + n → h a b + h' a b = 1
  arms : ∀ a b p, a < b → b < p → p ≤ a + n → nb h a (b + 1) p = 0 ∨ nb h b p (a + n) = 0 ∨ nb h a (b + 1) p + nb h b p (a + n) + h' a b * (b - a - 1) ≤ m
  arms' : ∀ a b p, a < b → b < p → p ≤ a + n → nb h' a (b + 1) p = 0 ∨ nb h' b p (a + n) = 0 ∨ nb h' a (b + 1) p + nb h' b p (a + n) + h a b * (b - a - 1) ≤ m

theorem nb_sum_le {h h' : Nat → Nat → Nat} (hs : ∀ a b, h a b + h' a b ≤ 1) (a p q : Nat) : nb h a p q + nb h' a p q ≤ q - p := by
  unfold nb cnt
  rw [← sumN_add]
  have h1 := sumN_le (n := q - p) (F := fun t => h a (p + t) + h' a (p + t)) (G := fun _ => 1) fun t _ => hs _ _
  rw [sumN_const, Nat.mul_one] at h1
  exact h1

/-- A page with equality for `m`, where `n = 2 m + 1`, and its complement -/
theorem pair_of_sharp {h h' : Nat → Nat → Nat} {n m : Nat} (hm : 1 ≤ m) (hn : n = 2 * m + 1) (H : Cyc h n) (H' : Cyc h' n) (hs : ∀ a b, a + 2 ≤ b → b + 2 ≤ a + n → h a b + h' a b = 1)
    (hs' : ∀ a b, h a b + h' a b ≤ 1) (S : Sharp h n m) : Pair h h' n m := by
  obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
  have key : ∀ a b p, a < b → b < p → p ≤ a + n → (nb h b p (a + n) = a + n - p ∨ nb h a (b + 1) p = p - b - 1 ∨ q ≤ nb h a (b + 1) p + nb h b p (a + n) + (1 - h a b) * (b - a - 1)) ∧
      (nb h b p (a + n) = 0 ∨ nb h a (b + 1) p = 0 ∨ nb h a (b + 1) p + nb h b p (a + n) + (1 - h a b) * (b - a - 1) ≤ q + 1) := by
    intro a b p hab hbp hp
    have S' : Sharp (fun x y => h (x + p) (y + p)) n (q + 1) := by
      unfold Sharp at S ⊢
      rw [X_shift H, ← S]
      exact sumN_congr fun i _ => by rw [Y_shift H]
    have hg : ∀ x y, (fun x y => h (x + p) (y + p)) x y ≤ 1 := fun x y => H.le _ _
    obtain ⟨h1, h2⟩ := arms_full hg (by omega) S' (a := a + n - p) (b := b + n - p) (by omega) (by omega)
    have h3 := L_co hg n (a + n - p) (b + n - p) (by omega) (by omega)
    have e1 : R (fun x y => h (x + p) (y + p)) n (a + n - p) (b + n - p) = nb h a (b + 1) p := by
      unfold R nb cnt
      rw [show n - 1 - (b + n - p) = p - (b + 1) by omega]
      refine sumN_congr fun j _ => ?_
      show h (a + n - p + p) (b + n - p + 1 + j + p) = h a (b + 1 + j)
      rw [show a + n - p + p = a + n by omega, show b + n - p + 1 + j + p = b + 1 + j + n by omega, H.per, H.per']
    have e2 : U (fun x y => h (x + p) (y + p)) (a + n - p) (b + n - p) = nb h b p (a + n) := by
      unfold U nb cnt
      refine sumN_congr fun j _ => ?_
      show h (j + p) (b + n - p + p) = h b (p + j)
      rw [show b + n - p + p = b + n by omega, H.per', H.symm, Nat.add_comm j]
    have e3 : h (a + n - p + p) (b + n - p + p) = h a b := by
      rw [show a + n - p + p = a + n by omega, show b + n - p + p = b + n by omega, H.per, H.per']
    have e4 : L (fun x y => h (x + p) (y + p)) n (a + n - p) (b + n - p) = nb h a (b + 1) p + nb h b p (a + n) + (1 - h a b) * (b - a - 1) := by
      unfold L
      rw [e1, e2]
      show _ + (1 - h (a + n - p + p) (b + n - p + p)) * _ = _
      rw [e3, show b + n - p - (a + n - p) - 1 = b - a - 1 by omega]
    have e5 : U (co fun x y => h (x + p) (y + p)) (a + n - p) (b + n - p) + nb h b p (a + n) = a + n - p := by
      rw [← e2]
      unfold U
      rw [← sumN_add, sumN_congr (G := fun _ => 1) fun r _ => by have := hg r (b + n - p); unfold co; omega, sumN_const, Nat.mul_one]
    have e6 : R (co fun x y => h (x + p) (y + p)) n (a + n - p) (b + n - p) + nb h a (b + 1) p = p - b - 1 := by
      rw [← e1]
      unfold R
      rw [← sumN_add, sumN_congr (G := fun _ => 1) fun r _ => by have := hg (a + n - p) (b + n - p + 1 + r); unfold co; omega, sumN_const, Nat.mul_one]
      omega
    rw [e1, e2, e4] at h1
    rw [e4] at h3
    constructor
    · rcases h1 with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr h1)
    · rcases h2 with h2 | h2 | h2
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (by omega))
  refine ⟨H, H', hs, fun a b p h1 h2 h3 => ?_, fun a b p h1 h2 h3 => ?_⟩
  · have h4 := (key a b p h1 h2 h3).2
    have h5 : h' a b * (b - a - 1) ≤ (1 - h a b) * (b - a - 1) := Nat.mul_le_mul_right _ (by have := hs' a b; omega)
    omega
  · have h4 := (key a b p h1 h2 h3).1
    have h5 := nb_sum_le hs' a (b + 1) p
    have h6 := nb_sum_le hs' b p (a + n)
    have h7 : h a b * (b - a - 1) + (1 - h a b) * (b - a - 1) = b - a - 1 := by rw [← Nat.add_mul, show h a b + (1 - h a b) = 1 by have := H.le a b; omega, Nat.one_mul]
    omega

namespace Pair
variable {h h' : Nat → Nat → Nat} {n m : Nat} (P : Pair h h' n m)
include P
/-- the two pages can be exchanged -/
theorem swap : Pair h' h n m := ⟨P.H', P.H, fun a b h1 h2 => by have := P.sum a b h1 h2; omega, P.arms', P.arms⟩
/-- a rotation -/
theorem shift (s : Nat) : Pair (fun a b => h (a + s) (b + s)) (fun a b => h' (a + s) (b + s)) n m where
  H := P.H.shift s
  H' := P.H'.shift s
  sum a b h1 h2 := P.sum _ _ (by omega) (by omega)
  arms a b p h1 h2 h3 := by
    have h4 := P.arms (a + s) (b + s) (p + s) (by omega) (by omega) (by omega)
    have e : ∀ x y z, nb (fun a b => h (a + s) (b + s)) x y z = nb h (x + s) (y + s) (z + s) := fun x y z => by
      unfold nb cnt
      rw [show z + s - (y + s) = z - y by omega]
      exact sumN_congr fun t _ => by show h (x + s) (y + t + s) = _; rw [Nat.add_right_comm]
    rw [e, e, show b + 1 + s = b + s + 1 by omega, show a + n + s = a + s + n by omega, show b - a - 1 = b + s - (a + s) - 1 by omega]
    exact h4
  arms' a b p h1 h2 h3 := by
    have h4 := P.arms' (a + s) (b + s) (p + s) (by omega) (by omega) (by omega)
    have e : ∀ x y z, nb (fun a b => h' (a + s) (b + s)) x y z = nb h' (x + s) (y + s) (z + s) := fun x y z => by
      unfold nb cnt
      rw [show z + s - (y + s) = z - y by omega]
      exact sumN_congr fun t _ => by show h' (x + s) (y + t + s) = _; rw [Nat.add_right_comm]
    rw [e, e, show b + 1 + s = b + s + 1 by omega, show a + n + s = a + s + n by omega, show b - a - 1 = b + s - (a + s) - 1 by omega]
    exact h4
end Pair
end KPageCrossing

/-! ### Axis -/

/-! Two pages and `n = 2 m + 1` vertices. If the page of the edge between `a` and its opposite vertices changes between `a + m` and `a + m + 1`, then the pages of all edges
that cross the axis through `a` are determined, except for the edges in the class of `2 a`. Here `a = 0`, and the vertex `-t` is `n - t`. -/
namespace KPageCrossing

theorem nb_sub {h : Nat → Nat → Nat} {a p l r q : Nat} (h1 : p ≤ l) (h2 : l ≤ r) (h3 : r ≤ q) : nb h a l r ≤ nb h a p q := by
  rw [nb_add (r := l) h1 (by omega), nb_add (p := l) (r := r) h2 h3]; omega

namespace Pair
variable {h h' : Nat → Nat → Nat} {n m : Nat} (P : Pair h h' n m)
include P
theorem other {a b : Nat} (h1 : a + 2 ≤ b) (h2 : b + 2 ≤ a + n) (h3 : h a b ≠ 1) : h' a b = 1 := by
  have := P.sum a b h1 h2
  have := P.H.le a b
  omega
theorem not {a b : Nat} (h1 : a + 2 ≤ b) (h2 : b + 2 ≤ a + n) (h3 : h' a b = 1) : h a b = 0 := by
  have := P.sum a b h1 h2
  omega
/-- the condition for `x < y` if we know enough edges of the page `h` at `x` and at `y` -/
theorem count {x y p l1 r1 l2 r2 c1 c2 : Nat} (hxy : x < y) (a1 : 1 ≤ c1) (a2 : 1 ≤ c2) (b1 : c1 ≤ nb h x l1 r1) (b2 : c2 ≤ nb h y l2 r2)
    (h1 : y < l1) (h2 : l1 ≤ r1) (h3 : r1 ≤ p) (h4 : p ≤ l2) (h5 : l2 ≤ r2) (h6 : r2 ≤ x + n) : c1 + c2 + h' x y * (y - x - 1) ≤ m := by
  rcases Nat.lt_or_ge y p with h7 | h7
  · have h8 := P.arms x y p hxy h7 (by omega)
    have h9 := nb_sub (h := h) (a := x) (p := y + 1) (l := l1) (r := r1) (q := p) (by omega) h2 h3
    have h10 := nb_sub (h := h) (a := y) (p := p) (l := l2) (r := r2) (q := x + n) h4 h5 h6
    omega
  · have := nb_le P.H x l1 r1; omega
/-- the same for intervals of neighbours -/
theorem arm {x y : Nat} (p l1 r1 l2 r2 : Nat) (hxy : x < y) (b1 : ∀ z, l1 ≤ z → z < r1 → h x z = 1) (b2 : ∀ z, l2 ≤ z → z < r2 → h y z = 1)
    (h1 : y < l1) (h2 : l1 < r1) (h3 : r1 ≤ p) (h4 : p ≤ l2) (h5 : l2 < r2) (h6 : r2 ≤ x + n) : (r1 - l1) + (r2 - l2) + h' x y * (y - x - 1) ≤ m :=
  P.count hxy (by omega) (by omega) (Nat.le_of_eq (nb_full b1).symm) (Nat.le_of_eq (nb_full b2).symm) h1 (by omega) h3 h4 (by omega) h6
/-- all edges between `a` and an interval lie on one of the two pages -/
theorem nb_both {a p q : Nat} (h1 : a + 2 ≤ p) (h2 : q + 1 ≤ a + n) (h3 : p ≤ q) : nb h a p q + nb h' a p q = q - p := by
  unfold nb cnt
  rw [← sumN_add, sumN_congr (G := fun _ => 1) fun t ht => P.sum _ _ (by omega) (by omega), sumN_const, Nat.mul_one]
end Pair

/-- the pages of the edges that cross the axis through the vertex `0` -/
structure Axis (h h' : Nat → Nat → Nat) (n m : Nat) : Prop where
  red : ∀ i t, 1 ≤ t → t < i → i ≤ m → h i (n - t) = 1
  blue : ∀ i t, 1 ≤ i → i < t → t ≤ m → h' i (n - t) = 1
  red0 : ∀ i, 3 ≤ i → i ≤ m → h 0 i = 1
  blue0 : ∀ t, 3 ≤ t → t ≤ m → h' 0 (n - t) = 1

theorem Pair.axis {h h' : Nat → Nat → Nat} {n m : Nat} (P : Pair h h' n m) (hm : 3 ≤ m) (hn : n = 2 * m + 1) (h1 : h 0 m = 1) (h2 : h' 0 (m + 1) = 1) : Axis h h' n m := by
  have H := P.H
  have H' := P.H'
  have Q := P.swap
  have per : ∀ a b, h a (b + n) = h a b := H.per'
  have per' : ∀ a b, h' a (b + n) = h' a b := H'.per'
  have z : ∀ a, h a n = h a 0 := fun a => by have := per a 0; rwa [Nat.zero_add] at this
  have z' : ∀ a, h' a n = h' a 0 := fun a => by have := per' a 0; rwa [Nat.zero_add] at this
  -- the two opposite vertices `m` and `-m`
  have a1 : ∀ t, 1 ≤ t → t + 1 ≤ m → h m (n - t) = 1 := by
    intro t ht1 ht2
    refine Classical.byContradiction fun h3 => ?_
    have h4 := P.other (a := m) (b := n - t) (by omega) (by omega) h3
    have h5 := Q.arm (x := 0) (y := m) (m + 2) (m + 1) (m + 2) (n - t) (n - t + 1) (by omega) (fun s h6 h7 => by rw [show s = m + 1 by omega]; exact h2)
      (fun s h6 h7 => by rw [show s = n - t by omega]; exact h4) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [h1, Nat.one_mul] at h5
    omega
  have a2 : ∀ i, 1 ≤ i → i + 1 ≤ m → h' i (m + 1) = 1 := by
    intro i hi1 hi2
    refine Classical.byContradiction fun h3 => ?_
    have h4 := Q.other (a := i) (b := m + 1) (by omega) (by omega) h3
    have h5 := P.arm (x := m + 1) (y := n) (n + m) (n + i) (n + i + 1) (n + m) (n + m + 1) (by omega) (fun s h6 h7 => by rw [show s = i + n by omega, per, H.symm]; exact h4)
      (fun s h6 h7 => by rw [show s = m + n by omega, per, H.symm, z, H.symm]; exact h1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [show h' (m + 1) n = 1 by rw [z', H'.symm]; exact h2, Nat.one_mul] at h5
    omega
  -- numbers of neighbours on the other side
  have b1 : ∀ i, 1 ≤ i → i + 1 ≤ m → i - 1 ≤ nb h i (m + 2) n := by
    intro i hi1 hi2
    have h3 := P.nb_both (a := i) (p := m + 2) (q := n) (by omega) (by omega) (by omega)
    rcases Nat.eq_zero_or_pos (nb h' i (m + 2) n) with h4 | h4
    · omega
    · have h5 := Q.count (x := i) (y := m + 1) (p := n) (l1 := m + 2) (r1 := n) (l2 := n) (r2 := n + i) (c1 := nb h' i (m + 2) n) (c2 := i) (by omega) h4 hi1 (Nat.le_refl _)
        (by rw [nb_full fun s h6 h7 => ?_]
            · omega
            · rw [show s = (s - n) + n by omega, per', H'.symm]
              rcases Nat.eq_zero_or_pos (s - n) with h8 | h8
              · rw [h8]; exact h2
              · exact a2 _ h8 (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      omega
  have b2 : ∀ t, 1 ≤ t → t + 1 ≤ m → t - 1 ≤ nb h' (n - t) (n + 1) (n + m) := by
    intro t ht1 ht2
    have h3 := P.nb_both (a := n - t) (p := n + 1) (q := n + m) (by omega) (by omega) (by omega)
    rcases Nat.eq_zero_or_pos (nb h (n - t) (n + 1) (n + m)) with h4 | h4
    · omega
    · have h5 := P.count (x := m) (y := n - t) (p := n + 1) (l1 := n - t + 1) (r1 := n + 1) (l2 := n + 1) (r2 := n + m) (c1 := t) (c2 := nb h (n - t) (n + 1) (n + m)) (by omega) ht1 h4
        (by rw [nb_full fun s h6 h7 => ?_]
            · omega
            · rcases Nat.lt_or_ge s n with h8 | h8
              · rw [show s = n - (n - s) by omega]; exact a1 _ (by omega) (by omega)
              · rw [show s = n by omega, z, H.symm]; exact h1) (Nat.le_refl _) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      omega
  -- the vertex `0`
  have c1 : ∀ i, 3 ≤ i → i ≤ m → h 0 i = 1 := by
    intro i hi1 hi2
    rcases Nat.eq_or_lt_of_le hi2 with h3 | h3
    · rw [h3]; exact h1
    refine Classical.byContradiction fun h4 => ?_
    have h5 := P.other (a := 0) (b := i) (by omega) (by omega) h4
    obtain ⟨y, h6, h7, h8, h9⟩ := last_one (h := h') (a := 0) (p := 3) (m - 3) m (by omega) (by have := nb_pos (h := h') (a := 0) (p := 3) (q := m) hi1 h3 h5; omega) (fun s => H'.le _ _)
    have h10 := b1 y (by omega) (by omega)
    have h11 := P.count (x := 0) (y := y) (p := m + 1) (l1 := y + 1) (r1 := m + 1) (l2 := m + 2) (r2 := n) (c1 := m - y) (c2 := y - 1) (by omega) (by omega) (by omega)
      (by rw [nb_full fun s h12 h13 => ?_]
          · omega
          · rcases Nat.eq_or_lt_of_le (show s ≤ m by omega) with h14 | h14
            · rw [h14]; exact h1
            · exact Q.other (by omega) (by omega) (by rw [h9 s (by omega) h14]; omega)) h10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [h8, Nat.one_mul] at h11
    omega
  have c2 : ∀ t, 3 ≤ t → t ≤ m → h' 0 (n - t) = 1 := by
    intro t ht1 ht2
    rcases Nat.eq_or_lt_of_le ht2 with h3 | h3
    · rw [show n - t = m + 1 by omega]; exact h2
    refine Classical.byContradiction fun h4 => ?_
    have h5 := Q.other (a := 0) (b := n - t) (by omega) (by omega) h4
    obtain ⟨y, h6, h7, h8, h9⟩ := first_one (h := h) (a := 0) (q := n - 2) (m - 3) (m + 2) (by omega) (by have := nb_pos (h := h) (a := 0) (p := m + 2) (q := n - 2) (t := n - t) (by omega) (by omega) h5; omega) (fun s => H.le _ _)
    have h10 := b2 (n - y) (by omega) (by omega)
    rw [show n - (n - y) = y by omega] at h10
    have h11 := Q.count (x := y) (y := n) (p := n + m) (l1 := n + 1) (r1 := n + m) (l2 := n + m + 1) (r2 := y + n) (c1 := n - y - 1) (c2 := y - m - 1) (by omega) (by omega) (by omega) h10
      (by rw [nb_full fun s h12 h13 => ?_]
          · omega
          · rw [show s = (s - n) + n by omega, per', H'.symm, z', H'.symm]
            rcases Nat.eq_or_lt_of_le (show m + 1 ≤ s - n by omega) with h14 | h14
            · rw [← h14]; exact h2
            · exact P.other (by omega) (by omega) (by rw [h9 (s - n) (by omega) (by omega)]; omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [show h y n = 1 by rw [z, H.symm]; exact h8, Nat.one_mul] at h11
    omega
  -- the edges between the two sides
  have d1 : ∀ i t, 3 ≤ i → i + 1 ≤ m → 1 ≤ t → t < i → h i (n - t) = 1 := by
    intro i t hi1 hi2 ht1 ht2
    refine Classical.byContradiction fun h3 => ?_
    have h4 := P.other (a := i) (b := n - t) (by omega) (by omega) h3
    have h5 := Q.arm (x := 0) (y := i) (n - i + 1) (m + 1) (n - i + 1) (n - t) (n - t + 1) (by omega) (fun s h6 h7 => by rw [show s = n - (n - s) by omega]; exact c2 _ (by omega) (by omega))
      (fun s h6 h7 => by rw [show s = n - t by omega]; exact h4) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [c1 i hi1 (by omega), Nat.one_mul] at h5
    omega
  have d2 : ∀ i t, 3 ≤ t → t + 1 ≤ m → 1 ≤ i → i < t → h' i (n - t) = 1 := by
    intro i t ht1 ht2 hi1 hi2
    refine Classical.byContradiction fun h3 => ?_
    have h4 := Q.other (a := i) (b := n - t) (by omega) (by omega) h3
    have h5 := P.arm (x := n - t) (y := n) (n + t) (n + i) (n + i + 1) (n + t) (n + m + 1) (by omega) (fun s h6 h7 => by rw [show s = i + n by omega, per, H.symm]; exact h4)
      (fun s h6 h7 => by rw [show s = (s - n) + n by omega, per, H.symm, z, H.symm]; exact c1 _ (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [show h' (n - t) n = 1 by rw [z', H'.symm]; exact c2 t ht1 (by omega), Nat.one_mul] at h5
    omega
  -- the edges `{-1, 2}` and `{-2, 1}`
  have e1 : h 2 (n - 1) = 1 := by
    refine Classical.byContradiction fun h3 => ?_
    have h4 := P.other (a := 2) (b := n - 1) (by omega) (by omega) h3
    have h5 := b1 2 (by omega) (by omega)
    have h6 : h 2 (n - 2) = 1 := by
      refine Classical.byContradiction fun h7 => ?_
      rw [nb_zero fun s h8 h9 => ?_] at h5
      · omega
      · rcases (by omega : s = n - 1 ∨ s = n - 2 ∨ s < n - 2) with h10 | h10 | h10
        · rw [h10]; exact P.not (by omega) (by omega) h4
        · have := H.le 2 (n - 2); rw [h10]; omega
        · rw [show s = n - (n - s) by omega]; exact P.not (by omega) (by omega) (d2 2 _ (by omega) (by omega) (by omega) (by omega))
    have h7 := P.arm (x := n - 1) (y := n + 2) (n + m + 1) (n + 3) (n + m + 1) (n + (n - 2)) (n + (n - 1)) (by omega)
      (fun s h8 h9 => by
        rw [show s = (s - n) + n by omega, per, H.symm]
        rcases Nat.eq_or_lt_of_le (show s - n ≤ m by omega) with h10 | h10
        · rw [h10]; exact a1 1 (by omega) (by omega)
        · exact d1 _ 1 (by omega) (by omega) (by omega) (by omega))
      (fun s h8 h9 => by rw [show s = (n - 2) + n by omega, per, H.symm, show n + 2 = 2 + n by omega, per, H.symm]; exact h6) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [show h' (n - 1) (n + 2) = 1 by rw [show n + 2 = 2 + n by omega, per', H'.symm]; exact h4, Nat.one_mul] at h7
    omega
  have e2 : h' 1 (n - 2) = 1 := by
    refine Classical.byContradiction fun h3 => ?_
    have h4 := Q.other (a := 1) (b := n - 2) (by omega) (by omega) h3
    have h5 := b2 2 (by omega) (by omega)
    have h6 : h' 2 (n - 2) = 1 := by
      refine Classical.byContradiction fun h7 => ?_
      rw [nb_zero fun s h8 h9 => ?_] at h5
      · omega
      · rw [show s = (s - n) + n by omega, per', H'.symm]
        rcases (by omega : s - n = 1 ∨ s - n = 2 ∨ 2 < s - n) with h10 | h10 | h10
        · rw [h10]; exact Q.not (by omega) (by omega) h4
        · have := H'.le 2 (n - 2); rw [h10]; omega
        · exact Q.not (by omega) (by omega) (d1 _ 2 (by omega) (by omega) (by omega) (by omega))
    have h7 := Q.arm (x := n - 2) (y := n + 1) (n + m + 1) (n + 2) (n + 3) (n + m + 1) (n + (n - 2)) (by omega)
      (fun s h8 h9 => by rw [show s = 2 + n by omega, per', H'.symm]; exact h6)
      (fun s h8 h9 => by
        rw [show s = (s - n) + n by omega, per', H'.symm, show n + 1 = 1 + n by omega, per', H'.symm]
        rcases Nat.eq_or_lt_of_le (show m + 1 ≤ s - n by omega) with h10 | h10
        · rw [← h10]; exact a2 1 (by omega) (by omega)
        · rw [show s - n = n - (n - (s - n)) by omega]; exact d2 1 _ (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [show h (n - 2) (n + 1) = 1 by rw [show n + 1 = 1 + n by omega, per, H.symm]; exact h4, Nat.one_mul] at h7
    omega
  refine ⟨fun i t h3 h4 h5 => ?_, fun i t h3 h4 h5 => ?_, c1, c2⟩
  · rcases (by omega : i = m ∨ (3 ≤ i ∧ i + 1 ≤ m) ∨ (i = 2 ∧ t = 1)) with h6 | h6 | h6
    · rw [h6]; exact a1 t h3 (by omega)
    · exact d1 i t h6.1 h6.2 h3 h4
    · rw [h6.1, h6.2]; exact e1
  · rcases (by omega : t = m ∨ (3 ≤ t ∧ t + 1 ≤ m) ∨ (t = 2 ∧ i = 1)) with h6 | h6 | h6
    · rw [show n - t = m + 1 by omega]; exact a2 i h3 (by omega)
    · exact d2 i t h6.1 h6.2 h3 h4
    · rw [h6.1, h6.2]; exact e2
end KPageCrossing

/-! ### Change -/

/-! Two pages and `n = 2 m + 1` vertices: the edges between opposite vertices do not all lie on the same page. So there are vertices to which the results on the axis apply. -/
namespace KPageCrossing
namespace Pair
variable {h h' : Nat → Nat → Nat} {n m : Nat} (P : Pair h h' n m) (hm : 3 ≤ m) (hn : n = 2 * m + 1)
include P hm hn
theorem not_all : ∃ v, h v (v + m) ≠ 1 := by
  refine Classical.byContradiction fun h0 => ?_
  have h1 : ∀ v, h v (v + m) = 1 := fun v => Classical.byContradiction fun h2 => h0 ⟨v, h2⟩
  have h2 : ∀ d, d + 2 ≤ m → ∀ v w, m - d ≤ w → w ≤ m + 1 + d → h v (v + w) = 1 := by
    intro d
    induction d with
    | zero =>
      intro _ v w h3 h4
      rcases (by omega : w = m ∨ w = m + 1) with h5 | h5
      · rw [h5]; exact h1 v
      · rw [h5, P.H.symm, ← P.H.per', show v + n = v + (m + 1) + m by omega]; exact h1 _
    | succ d ih =>
      intro hd v w h3 h4
      have ih := ih (by omega)
      have key : ∀ x, h x (x + (m - d - 1)) = 1 := by
        intro x
        refine Classical.byContradiction fun h5 => ?_
        have h6 := P.other (a := x) (b := x + (m - d - 1)) (by omega) (by omega) h5
        have h7 := P.arm (x := x) (y := x + (m - d - 1)) (x + m + 2 + d) (x + (m - d)) (x + m + 2 + d) (x + max (m + 2 + d) (2 * m - 2 * d - 1)) (x + n) (by omega)
          (fun z h8 h9 => by rw [show z = x + (z - x) by omega]; exact ih x _ (by omega) (by omega))
          (fun z h8 h9 => by rw [show z = x + (m - d - 1) + (z - (x + (m - d - 1))) by omega]; exact ih _ _ (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        rw [h6, Nat.one_mul] at h7
        omega
      rcases (by omega : w = m - d - 1 ∨ w = m + 2 + d ∨ (m - d ≤ w ∧ w ≤ m + 1 + d)) with h5 | h5 | h5
      · rw [h5]; exact key v
      · rw [h5, P.H.symm, ← P.H.per', show v + n = v + (m + 2 + d) + (m - d - 1) by omega]; exact key _
      · exact ih v w h5.1 h5.2
  have h3 := h2 (m - 2) (by omega)
  have h4 := P.arm (x := 0) (y := 1) (m + 1) 2 (m + 1) (m + 1) n (by omega) (fun z h5 h6 => by rw [show z = 0 + z by omega]; exact h3 0 z (by omega) (by omega))
    (fun z h5 h6 => by rw [show z = 1 + (z - 1) by omega]; exact h3 1 _ (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  omega
/-- a vertex where the page changes between the two opposite vertices -/
theorem exists_change : ∃ a, h a (a + m) = 1 ∧ h' a (a + m + 1) = 1 := by
  refine Classical.byContradiction fun h0 => ?_
  have h1 : ∀ a, h a (a + m) = 1 → h (a + 1) (a + 1 + m) = 1 := by
    have step : ∀ a, h a (a + m) = 1 → h (a + m + 1) (a + m + 1 + m) = 1 := by
      intro a h2
      have h3 : h a (a + m + 1) = 1 := Classical.byContradiction fun h4 => h0 ⟨a, h2, P.other (by omega) (by omega) h4⟩
      rw [show a + m + 1 + m = a + n by omega, P.H.per', P.H.symm]; exact h3
    intro a h2
    have h3 := step _ (step a h2)
    rw [show a + m + 1 + m + 1 = a + 1 + n by omega, show a + 1 + n + m = a + 1 + m + n by omega, P.H.per, P.H.per'] at h3
    exact h3
  obtain ⟨v, hv⟩ := P.swap.not_all hm hn
  have hv' := P.swap.other (a := v) (b := v + m) (by omega) (by omega) hv
  have h2 : ∀ d, h (v + d) (v + d + m) = 1 := by
    intro d
    induction d with
    | zero => exact hv'
    | succ d ih => exact h1 _ ih
  obtain ⟨u, hu⟩ := P.not_all hm hn
  refine hu ?_
  have h3 := h2 (u + v * (n - 1))
  have e : v + (u + v * (n - 1)) = u + v * n := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.mul_succ]; omega
  have p1 : ∀ k a b, h (a + k * n) b = h a b := by
    intro k
    induction k with
    | zero => intro a b; rw [Nat.zero_mul]; rfl
    | succ k ih => intro a b; rw [Nat.succ_mul, ← Nat.add_assoc, P.H.per, ih]
  rw [e, p1, show u + v * n + m = u + m + v * n by omega, P.H.symm, p1, P.H.symm] at h3
  exact h3
end Pair
end KPageCrossing

/-! ### Frame -/

/-! Two pages and `n = 2 m + 1` vertices. There is an axis for each of the two pages, and the two axes are almost orthogonal. Together they determine the pages of all edges
except for two classes of parallel edges and for the edges inside the four arcs between the axes. -/
namespace KPageCrossing

theorem Cyc.move {h : Nat → Nat → Nat} {n : Nat} (H : Cyc h n) {a b a' b' : Nat} (h1 : a' = a ∨ a' = a + n) (h2 : b' = b ∨ b' = b + n) : h a' b' = h a b := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2]
  · exact H.per' _ _
  · exact H.per _ _
  · rw [H.per, H.per']
theorem Cyc.mul {h : Nat → Nat → Nat} {n : Nat} (H : Cyc h n) (k a b : Nat) : h (a + k * n) b = h a b := by
  induction k with
  | zero => rw [Nat.zero_mul]; rfl
  | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, H.per, ih]
theorem Cyc.mod {h : Nat → Nat → Nat} {n : Nat} (H : Cyc h n) (a d : Nat) : h (a % n) (a % n + d) = h a (a + d) := by
  have e : a = a % n + a / n * n := by have := Nat.div_add_mod a n; rw [Nat.mul_comm]; omega
  have h1 := H.mul (a / n) (a % n) (a + d)
  rw [← e] at h1
  have h2 := H.mul (a / n) (a % n + d) (a % n)
  rw [show a % n + d + a / n * n = a + d by omega] at h2
  rw [h1, H.symm (a % n) (a + d), h2, H.symm]

/-- The pages of the edges outside the four arcs. The edges between two vertices in `0, …, m` have the classes `1, …, 2 m - 1`, and those between two vertices `-p` and `-q` have the class `-(p + q)`.
The classes `1, …, m` belong to the page `h`, and `m + 2, …, 2 m` to the page `h'`. -/
structure Frame (h h' : Nat → Nat → Nat) (n m : Nat) : Prop where
  axis : Axis h h' n m
  posRed : ∀ x y, 2 * x ≤ m → m + 1 ≤ 2 * y → x + 2 ≤ y → x + y ≤ m → (2 * y = m + 1 → y ≠ x + 2) → h x y = 1
  posBlue : ∀ x y, 2 * x ≤ m → y ≤ m → m + 2 ≤ x + y → h' x y = 1
  negRed : ∀ p q, 2 * p + 1 ≤ m → q ≤ m → m + 1 ≤ p + q → h (n - q) (n - p) = 1
  negBlue : ∀ p q, 2 * p + 1 ≤ m → m ≤ 2 * q → p + 2 ≤ q → p + q + 1 ≤ m → (2 * q = m → q ≠ p + 2) → h' (n - q) (n - p) = 1

namespace Pair
variable {h h' : Nat → Nat → Nat} {n m : Nat} (P : Pair h h' n m) (hm : 3 ≤ m) (hn : n = 2 * m + 1)
include P hm hn
theorem frame_of {b : Nat} (h1 : h 0 m = 1) (h2 : h' 0 (m + 1) = 1) (h3 : h' b (b + m) = 1) (h4 : h b (b + m + 1) = 1) (hb : 2 * b = m + 1 ∨ (b < n ∧ 2 * (n - b) = m)) : Frame h h' n m := by
  have H := P.H
  have H' := P.H'
  have B := (P.swap.shift b).axis hm hn (by show h' (0 + b) (m + b) = 1; rw [Nat.zero_add, Nat.add_comm]; exact h3)
    (by show h (0 + b) (m + 1 + b) = 1; rw [Nat.zero_add, show m + 1 + b = b + m + 1 by omega]; exact h4)
  have B1 : ∀ i t, 1 ≤ t → t < i → i ≤ m → h' (i + b) (n - t + b) = 1 := B.red
  have B2 : ∀ i t, 1 ≤ i → i < t → t ≤ m → h (i + b) (n - t + b) = 1 := B.blue
  have B3 : ∀ i, 3 ≤ i → i ≤ m → h' (0 + b) (i + b) = 1 := B.red0
  have B4 : ∀ t, 3 ≤ t → t ≤ m → h (0 + b) (n - t + b) = 1 := B.blue0
  refine ⟨P.axis hm hn h1 h2, fun x y a1 a2 a3 a4 a5 => ?_, fun x y a1 a2 a3 => ?_, fun p q a1 a2 a3 => ?_, fun p q a1 a2 a3 a4 a5 => ?_⟩
  · rcases hb with hb | hb
    · rw [H.symm]
      rcases Nat.lt_or_ge b y with h5 | h5
      · exact (H.move (Or.inl (by omega)) (Or.inr (by omega))).symm.trans (B2 (y - b) (b - x) (by omega) (by omega) (by omega))
      · exact (H.move (Or.inl (by omega)) (Or.inr (by omega))).symm.trans (B4 (b - x) (by omega) (by omega))
    · exact (H.move (Or.inr (by omega)) (Or.inr (by omega))).symm.trans (B2 (x + (n - b)) (b - y) (by omega) (by omega) (by omega))
  · rcases hb with hb | hb
    · rw [H'.symm]
      exact (H'.move (Or.inl (by omega)) (Or.inr (by omega))).symm.trans (B1 (y - b) (b - x) (by omega) (by omega) (by omega))
    · exact (H'.move (Or.inr (by omega)) (Or.inr (by omega))).symm.trans (B1 (x + (n - b)) (b - y) (by omega) (by omega) (by omega))
  · rcases hb with hb | hb
    · exact (H.move (Or.inl (by omega)) (Or.inl (by omega))).symm.trans (B2 (n - q - b) (b + p) (by omega) (by omega) (by omega))
    · rw [H.symm]
      exact (H.move (Or.inl (by omega)) (Or.inr (by omega))).symm.trans (B2 (n - b - p) (q - (n - b)) (by omega) (by omega) (by omega))
  · rcases hb with hb | hb
    · exact (H'.move (Or.inl (by omega)) (Or.inl (by omega))).symm.trans (B1 (n - q - b) (b + p) (by omega) (by omega) (by omega))
    · rcases Nat.lt_or_ge (n - b) q with h5 | h5
      · rw [H'.symm]
        exact (H'.move (Or.inl (by omega)) (Or.inr (by omega))).symm.trans (B1 (n - b - p) (q - (n - b)) (by omega) (by omega) (by omega))
      · exact (H'.move (Or.inl (by omega)) (Or.inl (by omega))).symm.trans (B3 (n - b - p) (by omega) (by omega))
/-- After a rotation and an exchange of the pages, both axes are in the standard position. -/
theorem exists_frame : ∃ s, Frame (fun a b => h (a + s) (b + s)) (fun a b => h' (a + s) (b + s)) n m ∨ Frame (fun a b => h' (a + s) (b + s)) (fun a b => h (a + s) (b + s)) n m := by
  obtain ⟨a, a1, a2⟩ := P.exists_change hm hn
  obtain ⟨a', a3, a4⟩ := P.swap.exists_change hm hn
  -- the second vertex relative to the first
  let b := (a' + a * (n - 1)) % n
  have hb : b < n := Nat.mod_lt _ (by omega)
  have e : a' + a * (n - 1) + a = a' + a * n := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.mul_succ]; omega
  have P0 := P.shift a
  have b0 : ∀ (f : Nat → Nat → Nat), Cyc f n → ∀ d, f (b + a) (b + d + a) = f a' (a' + d) := by
    intro f F d
    have h1 := (F.shift a).mod (a' + a * (n - 1)) d
    have h2 : f (b + a) (b + d + a) = f (a' + a * (n - 1) + a) (a' + a * (n - 1) + d + a) := h1
    rw [h2, e, show a' + a * (n - 1) + d + a = a' + d + a * n by omega, F.mul, F.symm, F.mul, F.symm]
  have b1 : h' (b + a) (b + m + a) = 1 := by rw [b0 h' P.H']; exact a3
  have b2 : h (b + a) (b + m + 1 + a) = 1 := by rw [show b + m + 1 = b + (m + 1) by omega, b0 h P.H]; exact a4
  have c1 : (fun x y => h (x + a) (y + a)) 0 m = 1 := by show h (0 + a) (m + a) = 1; rw [Nat.zero_add, Nat.add_comm]; exact a1
  have c2 : (fun x y => h' (x + a) (y + a)) 0 (m + 1) = 1 := by show h' (0 + a) (m + 1 + a) = 1; rw [Nat.zero_add, show m + 1 + a = a + m + 1 by omega]; exact a2
  have A := P0.axis hm hn c1 c2
  have hpos : 2 * b = m ∨ 2 * b = m + 1 ∨ 2 * (n - b) = m ∨ 2 * (n - b) = m + 1 := by
    have clash : ∀ x y, h (x + a) (y + a) = 1 → h' (x + a) (y + a) = 1 → x + 2 ≤ y → y + 2 ≤ x + n → False := fun x y h1 h2 h3 h4 => by have := P.sum (x + a) (y + a) (by omega) (by omega); omega
    rcases (by omega : b = 0 ∨ (1 ≤ b ∧ b ≤ m) ∨ m + 1 ≤ b) with h1 | h1 | h1
    · exfalso
      rw [h1, Nat.zero_add m] at b1
      exact clash 0 m c1 b1 (by omega) (by omega)
    · have d1 : 2 * b ≤ m + 1 := by
        refine Classical.byContradiction fun h2 => ?_
        have h3 := A.red b (m + 1 - b) (by omega) (by omega) h1.2
        rw [show n - (m + 1 - b) = b + m by omega] at h3
        exact clash _ _ h3 b1 (by omega) (by omega)
      have d2 : m ≤ 2 * b := by
        refine Classical.byContradiction fun h2 => ?_
        have h3 := A.blue b (m - b) h1.1 (by omega) (by omega)
        rw [show n - (m - b) = b + m + 1 by omega] at h3
        exact clash _ _ b2 h3 (by omega) (by omega)
      omega
    · have d1 : m ≤ 2 * (n - b) := by
        refine Classical.byContradiction fun h2 => ?_
        have h3 := A.red (m - (n - b)) (n - b) (by omega) (by omega) (by omega)
        rw [show n - (n - b) = b by omega] at h3
        have h4 : h' (m - (n - b) + a) (b + a) = 1 := by rw [P.H'.symm, ← P.H'.per', show m - (n - b) + a + n = b + m + a by omega]; exact b1
        exact clash _ _ h3 h4 (by omega) (by omega)
      have d2 : 2 * (n - b) ≤ m + 1 := by
        refine Classical.byContradiction fun h2 => ?_
        have h3 := A.blue (m + 1 - (n - b)) (n - b) (by omega) (by omega) (by omega)
        rw [show n - (n - b) = b by omega] at h3
        have h4 : h (m + 1 - (n - b) + a) (b + a) = 1 := by rw [P.H.symm, ← P.H.per', show m + 1 - (n - b) + a + n = b + m + 1 + a by omega]; exact b2
        exact clash _ _ h4 h3 (by omega) (by omega)
      omega
  rcases (by omega : (2 * b = m + 1 ∨ (b < n ∧ 2 * (n - b) = m)) ∨ (2 * (n - b) = m + 1 ∨ (n - b < n ∧ 2 * (n - (n - b)) = m))) with h1 | h1
  · exact ⟨a, Or.inl (P0.frame_of hm hn c1 c2 b1 b2 h1)⟩
  · refine ⟨b + a, Or.inr ((P.swap.shift (b + a)).frame_of hm hn (b := n - b) ?_ ?_ ?_ ?_ h1)⟩
    · show h' (0 + (b + a)) (m + (b + a)) = 1
      rw [Nat.zero_add, show m + (b + a) = b + m + a by omega]; exact b1
    · show h (0 + (b + a)) (m + 1 + (b + a)) = 1
      rw [Nat.zero_add, show m + 1 + (b + a) = b + m + 1 + a by omega]; exact b2
    · show h (n - b + (b + a)) (n - b + m + (b + a)) = 1
      rw [show n - b + (b + a) = a + n by omega, show n - b + m + (b + a) = a + m + n by omega, P.H.per, P.H.per']; exact a1
    · show h' (n - b + (b + a)) (n - b + m + 1 + (b + a)) = 1
      rw [show n - b + (b + a) = a + n by omega, show n - b + m + 1 + (b + a) = a + m + 1 + n by omega, P.H'.per, P.H'.per']; exact a2
end Pair
end KPageCrossing

/-! ### Arcs -/

/-! Two pages and `n = 2 m + 1` vertices: the edges inside the four arcs between the two axes, and the edges in the two divided classes. -/
namespace KPageCrossing

/-- If an edge of the page `h` separates `v` from an arc, then `v` has at most `m - 1` neighbours in this arc. -/
theorem Pair.enclosed {h h' : Nat → Nat → Nat} {n m : Nat} (P : Pair h h' n m) (hm : 1 ≤ m) {x v y l r c : Nat} (h1 : x < v) (h2 : v < y) (h3 : h x y = 1) (h4 : y < l) (h5 : l ≤ r) (h6 : r ≤ x + n)
    (h7 : c ≤ nb h v l r) : c + 1 ≤ m := by
  rcases Nat.eq_zero_or_pos c with h8 | h8
  · omega
  · have h9 := P.count (x := v) (y := y) (p := x + n) (l1 := l) (r1 := r) (l2 := x + n) (r2 := x + n + 1) (c1 := c) (c2 := 1) h2 h8 (Nat.le_refl 1) h7
      (by rw [nb_one, P.H.per', P.H.symm, h3]) h4 h5 h6 (Nat.le_refl _) (by omega) (by omega)
    omega

namespace Frame
variable {h h' : Nat → Nat → Nat} {n m : Nat} (P : Pair h h' n m) (F : Frame h h' n m) (hm : 3 ≤ m) (hn : n = 2 * m + 1)
include P F hm hn

/-! ## The page with `m - 1` classes -/
theorem blue_pos {x y : Nat} (h1 : x + 2 ≤ y) (h2 : y ≤ m) (h3 : m + 2 ≤ x + y) : h' x y = 1 := by
  have H := P.H
  rcases Nat.lt_or_ge m (2 * x) with h4 | h4
  · refine Classical.byContradiction fun h5 => ?_
    have h6 := P.swap.other h1 (by omega) h5
    have h7 := P.enclosed (by omega) (x := x) (v := x + 1) (y := y) (l := n - x) (r := n + m - x) (c := m) (by omega) (by omega) h6 (by omega) (by omega) (by omega)
      (by rw [nb_full fun z h7 h8 => ?_]
          · omega
          · rcases (by omega : z < n ∨ z = n ∨ n < z) with h9 | h9 | h9
            · rw [show z = n - (n - z) by omega]; exact F.axis.red _ _ (by omega) (by omega) (by omega)
            · rw [H.symm]; exact (H.move (Or.inr (by omega)) (Or.inl rfl)).trans (F.axis.red0 (x + 1) (by omega) (by omega))
            · rw [H.symm]; exact (H.move (Or.inr (by omega)) (Or.inl rfl)).trans (F.posRed (z - n) (x + 1) (by omega) (by omega) (by omega) (by omega) (by omega)))
    omega
  · exact F.posBlue x y h4 h2 h3
theorem blue_neg {p q : Nat} (h1 : p + 2 ≤ q) (h2 : p + q + 1 ≤ m) : h' (n - q) (n - p) = 1 := by
  have H := P.H
  rcases (by omega : (m ≤ 2 * q ∧ (2 * q = m → q ≠ p + 2)) ∨ 2 * q ≤ m) with h4 | h4
  · exact F.negBlue p q (by omega) h4.1 h1 h2 h4.2
  · refine Classical.byContradiction fun h5 => ?_
    have h6 := P.swap.other (by omega) (by omega) h5
    have h7 := P.enclosed (by omega) (x := n - q) (v := n - (p + 1)) (y := n - p) (l := n + p + 2) (r := n + p + 2 + m) (c := m) (by omega) (by omega) h6 (by omega) (by omega) (by omega)
      (by rw [nb_full fun z h7 h8 => ?_]
          · omega
          · rw [H.symm]
            rcases Nat.lt_or_ge (n + m) z with h9 | h9
            · exact (H.move (a := n - (2 * n - z)) (b := n - (p + 1)) (Or.inr (by omega)) (Or.inl rfl)).trans (F.negRed (p + 1) (2 * n - z) (by omega) (by omega) (by omega))
            · exact (H.move (a := z - n) (b := n - (p + 1)) (Or.inr (by omega)) (Or.inl rfl)).trans (F.axis.red (z - n) (p + 1) (by omega) (by omega) (by omega)))
    omega

/-! ## The page with `m` classes, edges that cut off more than one vertex -/
theorem red_pos : ∀ d x y, m ≤ y - x + d → x + 3 ≤ y → x + y ≤ m → h x y = 1 := by
  have H := P.H
  intro d
  induction d with
  | zero => intro x y h1 h2 h3; rw [show x = 0 by omega]; exact F.axis.red0 y (by omega) (by omega)
  | succ d ih =>
    intro x y h1 h2 h3
    rcases Nat.eq_zero_or_pos x with h4 | h4
    · rw [h4]; exact F.axis.red0 y (by omega) (by omega)
    rcases Nat.lt_or_ge m (2 * y) with h5 | h5
    · exact F.posRed x y (by omega) h5 (by omega) h3 (by omega)
    refine Classical.byContradiction fun h6 => ?_
    have h7 := P.other (a := x) (b := y) (by omega) (by omega) h6
    have h8 := P.arm (x := x) (y := y) (m + 1) (y + 1) (m - x + 1) (n - y + 1) (x + n) (by omega) (fun z h8 h9 => ih x z (by omega) (by omega) (by omega))
      (fun z h8 h9 => by
        rcases (by omega : z < n ∨ z = n ∨ n < z) with h10 | h10 | h10
        · rw [show z = n - (n - z) by omega]; exact F.axis.red _ _ (by omega) (by omega) (by omega)
        · rw [H.symm]; exact (H.move (Or.inr (by omega)) (Or.inl rfl)).trans (F.axis.red0 y (by omega) (by omega))
        · rw [H.symm]; exact (H.move (Or.inr (by omega)) (Or.inl rfl)).trans (ih (z - n) y (by omega) (by omega) (by omega)))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [h7, Nat.one_mul] at h8
    omega
theorem red_neg : ∀ d p q, m ≤ q - p + d → p + 3 ≤ q → q ≤ m → m + 1 ≤ p + q → h (n - q) (n - p) = 1 := by
  have H := P.H
  intro d
  induction d with
  | zero => intro p q h1 h2 h3 h4; omega
  | succ d ih =>
    intro p q h1 h2 h3 h4
    rcases Nat.lt_or_ge (2 * p) m with h5 | h5
    · exact F.negRed p q (by omega) h3 h4
    refine Classical.byContradiction fun h6 => ?_
    have h7 := P.other (a := n - q) (b := n - p) (by omega) (by omega) h6
    have h8 := P.arm (x := n - q) (y := n - p) (n + 1) (n - p + 1) (n + q - m) (n + p + 1) (n - q + n) (by omega)
      (fun z h8 h9 => by rw [show z = n - (n - z) by omega]; exact ih (n - z) q (by omega) (by omega) (by omega) (by omega))
      (fun z h8 h9 => by
        rw [H.symm]
        rcases Nat.lt_or_ge (n + m) z with h10 | h10
        · exact (H.move (a := n - (2 * n - z)) (Or.inr (by omega)) (Or.inl rfl)).trans (ih p (2 * n - z) (by omega) (by omega) (by omega) (by omega))
        · exact (H.move (a := z - n) (Or.inr (by omega)) (Or.inl rfl)).trans (F.axis.red (z - n) p (by omega) (by omega) (by omega)))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [h7, Nat.one_mul] at h8
    omega

/-! ## Edges that cut off one vertex `v` -/
theorem short_pos {v : Nat} (h1 : 1 ≤ v) (h2 : 2 * v ≤ m) (h3 : h (v - 1) (v + 1) ≠ 1) : 2 * v + 1 ≤ m ∧ h v (n - v) = 1 ∧ h v (m + 1 - v) = 1 := by
  have h4 := P.other (a := v - 1) (b := v + 1) (by omega) (by omega) h3
  have h5 : 2 * v + 1 ≤ m := by
    refine Classical.byContradiction fun h5 => h3 (F.posRed _ _ (by omega) (by omega) (by omega) (by omega) (by omega))
  have h6 : ∀ z, m + 2 - v ≤ z → z < n - v → h' v z = 1 := by
    intro z h6 h7
    rcases Nat.lt_or_ge m z with h8 | h8
    · rw [show z = n - (n - z) by omega]; exact F.axis.blue _ _ h1 (by omega) (by omega)
    · exact F.posBlue v z h2 h8 (by omega)
  refine ⟨h5, ?_, ?_⟩
  · refine Classical.byContradiction fun h7 => ?_
    have h8 := P.other (a := v) (b := n - v) (by omega) (by omega) h7
    have h9 := P.swap.enclosed (by omega) (x := v - 1) (v := v) (y := v + 1) (l := m + 2 - v) (r := n - v + 1) (c := m) (by omega) (by omega) h4 (by omega) (by omega) (by omega)
      (by rw [nb_full fun z h9 h10 => ?_]
          · omega
          · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h10) with h11 | h11
            · rw [h11]; exact h8
            · exact h6 z h9 h11)
    omega
  · refine Classical.byContradiction fun h7 => ?_
    have h8 := P.other (a := v) (b := m + 1 - v) (by omega) (by omega) h7
    have h9 := P.swap.enclosed (by omega) (x := v - 1) (v := v) (y := v + 1) (l := m + 1 - v) (r := n - v) (c := m) (by omega) (by omega) h4 (by omega) (by omega) (by omega)
      (by rw [nb_full fun z h9 h10 => ?_]
          · omega
          · rcases Nat.eq_or_lt_of_le h9 with h11 | h11
            · rw [← h11]; exact h8
            · exact h6 z (by omega) h10)
    omega
theorem short_neg {r : Nat} (h1 : r + 1 ≤ m) (h2 : m + 1 ≤ 2 * r) (h3 : h (n - r - 1) (n - r + 1) ≠ 1) : m + 2 ≤ 2 * r ∧ h r (n - r) = 1 ∧ h (n - r) (n - (m - r)) = 1 := by
  have H' := P.H'
  have h4 := P.other (a := n - r - 1) (b := n - r + 1) (by omega) (by omega) h3
  have h5 : m + 2 ≤ 2 * r := by
    refine Classical.byContradiction fun h5 => h3 ?_
    have h6 := F.negRed (r - 1) (r + 1) (by omega) (by omega) (by omega)
    rw [show n - (r + 1) = n - r - 1 by omega, show n - (r - 1) = n - r + 1 by omega] at h6
    exact h6
  have h6 : ∀ z, n + r + 1 - m ≤ z → z < n + r → h' (n - r) z = 1 := by
    intro z h6 h7
    rcases Nat.lt_or_ge n z with h8 | h8
    · rw [H'.symm]; exact (H'.move (a := z - n) (Or.inr (by omega)) (Or.inl rfl)).trans (F.axis.blue (z - n) r (by omega) (by omega) (by omega))
    · rw [show z = n - (n - z) by omega]; exact blue_neg P F hm hn (by omega) (by omega)
  refine ⟨h5, ?_, ?_⟩
  · refine Classical.byContradiction fun h7 => ?_
    have h8 := P.other (a := r) (b := n - r) (by omega) (by omega) h7
    have h9 := P.swap.enclosed (by omega) (x := n - r - 1) (v := n - r) (y := n - r + 1) (l := n + r + 1 - m) (r := n + r + 1) (c := m) (by omega) (by omega) h4 (by omega) (by omega) (by omega)
      (by rw [nb_full fun z h9 h10 => ?_]
          · omega
          · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h10) with h11 | h11
            · rw [H'.symm]; exact (H'.move (a := r) (Or.inr (by omega)) (Or.inl rfl)).trans h8
            · exact h6 z h9 h11)
    omega
  · refine Classical.byContradiction fun h7 => ?_
    have h8 := P.other (a := n - r) (b := n - (m - r)) (by omega) (by omega) h7
    have h9 := P.swap.enclosed (by omega) (x := n - r - 1) (v := n - r) (y := n - r + 1) (l := n + r - m) (r := n + r) (c := m) (by omega) (by omega) h4 (by omega) (by omega) (by omega)
      (by rw [nb_full fun z h9 h10 => ?_]
          · omega
          · rcases Nat.eq_or_lt_of_le h9 with h11 | h11
            · rw [← h11, show n + r - m = n - (m - r) by omega]; exact h8
            · exact h6 z (by omega) h10)
    omega

/-! ## Crossing edges in the two divided classes -/
theorem cross_pos {x i y : Nat} (h1 : 1 ≤ x) (h2 : x < i) (h3 : i < y) (h4 : x + y = m + 1) (h5 : h i (n - i) = 1) (h6 : h x y = 1) : False := by
  have H := P.H
  have red := red_pos P F hm hn m
  -- the edges that cut off one vertex
  have s1 : i = x + 1 → h x (x + 2) = 1 := by
    intro e
    rcases Nat.eq_or_lt_of_le (show x + 2 ≤ y by omega) with h7 | h7
    · rw [h7]; exact h6
    refine Classical.byContradiction fun h8 => ?_
    have h9 := P.other (a := x) (b := x + 2) (by omega) (by omega) h8
    have h10 := P.arm (x := x) (y := x + 2) (m + 1) (x + 3) (y + 1) (n - x - 1) (x + n) (by omega)
      (fun z h10 h11 => by
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h11) with h12 | h12
        · rw [h12]; exact h6
        · exact red x z (by omega) h10 (by omega))
      (fun z h10 h11 => by
        rcases (by omega : z < n ∨ z = n ∨ n < z) with h12 | h12 | h12
        · rw [show z = n - (n - z) by omega]; exact F.axis.red _ _ (by omega) (by omega) (by omega)
        · rw [H.symm]; exact (H.move (Or.inr (by omega)) (Or.inl rfl)).trans (F.axis.red0 (x + 2) (by omega) (by omega))
        · rw [H.symm]; exact (H.move (Or.inr (by omega)) (Or.inl rfl)).trans (red (z - n) (x + 2) (by omega) (by omega) (by omega)))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [h9, Nat.one_mul] at h10
    omega
  have s2 : i = x + 1 → h (x - 1) (x + 1) = 1 := by
    intro e
    refine Classical.byContradiction fun h8 => ?_
    have h9 := P.other (a := x - 1) (b := x + 1) (by omega) (by omega) h8
    have h10 := P.arm (x := x - 1) (y := x + 1) (m + 1) (x + 2) (y + 1) (n - x - 1) (x - 1 + n) (by omega)
      (fun z h10 h11 => red (x - 1) z (by omega) (by omega) (by omega))
      (fun z h10 h11 => by
        rcases (by omega : z = n - (x + 1) ∨ (n - (x + 1) < z ∧ z < n) ∨ z = n ∨ n < z) with h12 | h12 | h12 | h12
        · rw [h12, ← e]; exact h5
        · rw [show z = n - (n - z) by omega]; exact F.axis.red _ _ (by omega) (by omega) (by omega)
        · rw [H.symm]; exact (H.move (Or.inr (by omega)) (Or.inl rfl)).trans (F.axis.red0 (x + 1) (by omega) (by omega))
        · rw [H.symm]; exact (H.move (Or.inr (by omega)) (Or.inl rfl)).trans (red (z - n) (x + 1) (by omega) (by omega) (by omega)))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [h9, Nat.one_mul] at h10
    omega
  have h7 := P.arm (x := x) (y := i) (m + 1) (i + 1) (y + 1) (n - i) (x + n) h2
    (fun z h7 h8 => by
      rcases (by omega : z = y ∨ (z < y ∧ x + 3 ≤ z) ∨ (i = x + 1 ∧ z = x + 2)) with h9 | h9 | h9
      · rw [h9]; exact h6
      · exact red x z (by omega) h9.2 (by omega)
      · rw [h9.2]; exact s1 h9.1)
    (fun z h7 h8 => by
      rcases (by omega : z = n - i ∨ (n - i < z ∧ z < n) ∨ n ≤ z) with h9 | h9 | h9
      · rw [h9]; exact h5
      · rw [show z = n - (n - z) by omega]; exact F.axis.red _ _ (by omega) (by omega) (by omega)
      · rw [H.symm]
        refine (H.move (a := z - n) (Or.inr (by omega)) (Or.inl rfl)).trans ?_
        rcases (by omega : z - n + 3 ≤ i ∨ (i = x + 1 ∧ z - n = x - 1)) with h10 | h10
        · exact red _ i (by omega) h10 (by omega)
        · rw [h10.2, h10.1]; exact s2 h10.1)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  omega
theorem cross_neg {p i q : Nat} (h2 : p < i) (h3 : i < q) (h4 : p + q = m) (h5 : h i (n - i) = 1) (h6 : h (n - q) (n - p) = 1) : False := by
  have H := P.H
  have red := red_neg P F hm hn m
  have h5' : ∀ z, z = n + i → h (n - i) z = 1 := fun z hz => by rw [H.symm]; exact (H.move (a := i) (Or.inr (by omega)) (Or.inl rfl)).trans h5
  have s1 : i + 1 = q → h (n - q) (n - q + 2) = 1 := by
    intro e
    rcases Nat.eq_or_lt_of_le (show p + 2 ≤ q by omega) with h7 | h7
    · rw [show n - q + 2 = n - p by omega]; exact h6
    refine Classical.byContradiction fun h8 => ?_
    have h9 := P.other (a := n - q) (b := n - q + 2) (by omega) (by omega) h8
    have h10 := P.arm (x := n - q) (y := n - q + 2) (n + 1) (n - q + 3) (n - p + 1) (n + (q - 1)) (n - q + n) (by omega)
      (fun z h10 h11 => by
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h11) with h12 | h12
        · rw [h12]; exact h6
        · rw [show z = n - (n - z) by omega]; exact red (n - z) q (by omega) (by omega) (by omega) (by omega))
      (fun z h10 h11 => by
        rw [H.symm, show n - q + 2 = n - (q - 2) by omega]
        rcases Nat.lt_or_ge (n + m) z with h12 | h12
        · exact (H.move (a := n - (2 * n - z)) (Or.inr (by omega)) (Or.inl rfl)).trans (red (q - 2) (2 * n - z) (by omega) (by omega) (by omega) (by omega))
        · exact (H.move (a := z - n) (Or.inr (by omega)) (Or.inl rfl)).trans (F.axis.red (z - n) (q - 2) (by omega) (by omega) (by omega)))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [h9, Nat.one_mul] at h10
    omega
  have s2 : i + 1 = q → q + 1 ≤ m → h (n - (q + 1)) (n - i) = 1 := by
    intro e e'
    refine Classical.byContradiction fun h8 => ?_
    have h9 := P.other (a := n - (q + 1)) (b := n - i) (by omega) (by omega) h8
    have h10 := P.arm (x := n - (q + 1)) (y := n - i) (n + 1) (n - i + 1) (n - p + 1) (n + i) (n - (q + 1) + n) (by omega)
      (fun z h10 h11 => by rw [show z = n - (n - z) by omega]; exact red (n - z) (q + 1) (by omega) (by omega) (by omega) (by omega))
      (fun z h10 h11 => by
        rcases (by omega : z = n + i ∨ (n + i < z ∧ z ≤ n + m) ∨ n + m < z) with h12 | h12 | h12
        · exact h5' z h12
        · rw [H.symm]; exact (H.move (a := z - n) (Or.inr (by omega)) (Or.inl rfl)).trans (F.axis.red (z - n) i (by omega) (by omega) (by omega))
        · rw [H.symm]; exact (H.move (a := n - (2 * n - z)) (Or.inr (by omega)) (Or.inl rfl)).trans (red i (2 * n - z) (by omega) (by omega) (by omega) (by omega)))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [h9, Nat.one_mul] at h10
    omega
  have h7 := P.arm (x := n - q) (y := n - i) (n + 1) (n - i + 1) (n - p + 1) (n + i) (n - q + n) (by omega)
    (fun z h7 h8 => by
      rcases (by omega : z = n - p ∨ (n - q + 3 ≤ z ∧ z < n - p) ∨ (i + 1 = q ∧ z = n - q + 2)) with h9 | h9 | h9
      · rw [h9]; exact h6
      · rw [show z = n - (n - z) by omega]; exact red (n - z) q (by omega) (by omega) (by omega) (by omega)
      · rw [h9.2]; exact s1 h9.1)
    (fun z h7 h8 => by
      rcases (by omega : z = n + i ∨ (n + i < z ∧ z ≤ n + m) ∨ n + m < z) with h9 | h9 | h9
      · exact h5' z h9
      · rw [H.symm]; exact (H.move (a := z - n) (Or.inr (by omega)) (Or.inl rfl)).trans (F.axis.red (z - n) i (by omega) (by omega) (by omega))
      · rw [H.symm]
        refine (H.move (a := n - (2 * n - z)) (Or.inr (by omega)) (Or.inl rfl)).trans ?_
        rcases (by omega : i + 3 ≤ 2 * n - z ∨ (i + 1 = q ∧ 2 * n - z = q + 1)) with h10 | h10
        · exact red i _ (by omega) h10 (by omega) (by omega)
        · rw [h10.2]; exact s2 h10.1 (by omega))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  omega
end Frame
end KPageCrossing

/-! ### Form -/

/-! Two pages and `n = 2 m + 1` vertices: the shape of all drawings with the least possible number of crossings, for pages on the circle. -/
namespace KPageCrossing

/-- The classes of parallel edges are counted by `(a + b + t) mod n`. The classes `1, …, m` lie on the page `h` and the classes `m + 2, …, 2 m` on the page `h'`.
The edges of the classes `0` and `m + 1` can lie on both pages, but on `h` they do not cross each other. There is one exception: an edge of the classes `2, …, m - 1` that cuts off only one vertex `v`
can lie on `h'` if the edges from `v` in the classes `0` and `m + 1` lie on `h`. -/
structure Form (h h' : Nat → Nat → Nat) (n m t : Nat) : Prop where
  blue : ∀ a b, a + 2 ≤ b → b + 2 ≤ a + n → m + 2 ≤ (a + b + t) % n → h' a b = 1
  red : ∀ a b, a + 2 ≤ b → b + 2 ≤ a + n → 1 ≤ (a + b + t) % n → (a + b + t) % n ≤ m → h a b = 1 ∨ (2 ≤ (a + b + t) % n ∧ (a + b + t) % n + 1 ≤ m ∧
    ∃ v u w, ((a + 2 = b ∧ v = a + 1) ∨ (b + 2 = a + n ∧ v = b + 1)) ∧ (v + u + t) % n = 0 ∧ (v + w + t) % n = m + 1 ∧ h v u = 1 ∧ h v w = 1)
  cross : ∀ a a' b b', a < a' → a' < b → b < b' → b' < a + n → (((a + b + t) % n = 0 ∧ (a' + b' + t) % n = m + 1) ∨ ((a + b + t) % n = m + 1 ∧ (a' + b' + t) % n = 0)) →
    h a b = 0 ∨ h a' b' = 0

theorem mod_sub {x n : Nat} (h1 : n ≤ x) (h2 : x < 2 * n) : x % n = x - n := by
  rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]

/-- It is enough to check the conditions for `b < n`. -/
theorem Form.of_lt {h h' : Nat → Nat → Nat} {n m t : Nat} (H : Cyc h n) (H' : Cyc h' n) (b1 : ∀ a b, b < n → a + 2 ≤ b → b + 2 ≤ a + n → m + 2 ≤ (a + b + t) % n → h' a b = 1)
    (b2 : ∀ a b, b < n → a + 2 ≤ b → b + 2 ≤ a + n → 1 ≤ (a + b + t) % n → (a + b + t) % n ≤ m → h a b = 1 ∨ (2 ≤ (a + b + t) % n ∧ (a + b + t) % n + 1 ≤ m ∧
      ∃ v u w, ((a + 2 = b ∧ v = a + 1) ∨ (b + 2 = a + n ∧ v = b + 1)) ∧ (v + u + t) % n = 0 ∧ (v + w + t) % n = m + 1 ∧ h v u = 1 ∧ h v w = 1))
    (b3 : ∀ a a' b b', b' < n → a < a' → a' < b → b < b' → (((a + b + t) % n = 0 ∧ (a' + b' + t) % n = m + 1) ∨ ((a + b + t) % n = m + 1 ∧ (a' + b' + t) % n = 0)) → h a b = 0 ∨ h a' b' = 0) :
    Form h h' n m t := by
  have cl : ∀ a b, n ≤ b → (b - n + a + t) % n = (a + b + t) % n := fun a b h1 => by rw [← Nat.add_mod_right, show b - n + a + t + n = a + b + t by omega]
  have sw : ∀ (f : Nat → Nat → Nat), Cyc f n → ∀ a b, n ≤ b → f (b - n) a = f a b := fun f C a b h1 => by rw [C.symm a b]; exact (C.move (Or.inr (by omega)) (Or.inl rfl)).symm
  refine ⟨?_, ?_, ?_⟩
  · have main : ∀ s a b, a + b ≤ s → a + 2 ≤ b → b + 2 ≤ a + n → m + 2 ≤ (a + b + t) % n → h' a b = 1 := by
      intro s
      induction s with
      | zero => intro a b h1 h2; omega
      | succ s ih =>
        intro a b h1 h2 h3 h4
        rcases Nat.lt_or_ge b n with h5 | h5
        · exact b1 a b h5 h2 h3 h4
        · rw [← sw h' H' a b h5]
          exact ih (b - n) a (by omega) (by omega) (by omega) (by rw [cl a b h5]; exact h4)
    exact fun a b => main (a + b) a b (Nat.le_refl _)
  · have main : ∀ s a b, a + b ≤ s → a + 2 ≤ b → b + 2 ≤ a + n → 1 ≤ (a + b + t) % n → (a + b + t) % n ≤ m → h a b = 1 ∨ (2 ≤ (a + b + t) % n ∧ (a + b + t) % n + 1 ≤ m ∧
        ∃ v u w, ((a + 2 = b ∧ v = a + 1) ∨ (b + 2 = a + n ∧ v = b + 1)) ∧ (v + u + t) % n = 0 ∧ (v + w + t) % n = m + 1 ∧ h v u = 1 ∧ h v w = 1) := by
      intro s
      induction s with
      | zero => intro a b h1 h2; omega
      | succ s ih =>
        intro a b h1 h2 h3 h4 h4'
        rcases Nat.lt_or_ge b n with h5 | h5
        · exact b2 a b h5 h2 h3 h4 h4'
        · have h6 := ih (b - n) a (by omega) (by omega) (by omega) (by rw [cl a b h5]; exact h4) (by rw [cl a b h5]; exact h4')
          rw [cl a b h5, sw h H a b h5] at h6
          rcases h6 with h6 | ⟨h6, h7, v, u, w, h8, h9, h10, h11, h12⟩
          · exact Or.inl h6
          · right
            rcases h8 with h8 | h8
            · exact ⟨h6, h7, v + n, u, w, Or.inr (by omega), by rw [show v + n + u + t = v + u + t + n by omega, Nat.add_mod_right]; exact h9,
                by rw [show v + n + w + t = v + w + t + n by omega, Nat.add_mod_right]; exact h10, by rw [H.per]; exact h11, by rw [H.per]; exact h12⟩
            · exact ⟨h6, h7, v, u, w, Or.inl (by omega), h9, h10, h11, h12⟩
    exact fun a b => main (a + b) a b (Nat.le_refl _)
  · have main : ∀ s a a' b b', a + a' + b + b' ≤ s → a < a' → a' < b → b < b' → b' < a + n → (((a + b + t) % n = 0 ∧ (a' + b' + t) % n = m + 1) ∨ ((a + b + t) % n = m + 1 ∧ (a' + b' + t) % n = 0)) →
        h a b = 0 ∨ h a' b' = 0 := by
      intro s
      induction s with
      | zero => intro a a' b b' h1 h2; omega
      | succ s ih =>
        intro a a' b b' h1 h2 h3 h4 h5 h6
        rcases Nat.lt_or_ge b' n with h7 | h7
        · exact b3 a a' b b' h7 h2 h3 h4 h6
        · have h8 := ih (b' - n) a a' b (by omega) (by omega) h2 h3 (by omega) (by rw [cl a' b' h7]; omega)
          rw [sw h H a' b' h7] at h8
          exact h8.symm
    exact fun a a' b b' => main (a + a' + b + b') a a' b b' (Nat.le_refl _)

/-- The frame determines all pages. -/
theorem Frame.form {h h' : Nat → Nat → Nat} {n m : Nat} (P : Pair h h' n m) (hm : 3 ≤ m) (hn : n = 2 * m + 1) (F : Frame h h' n m) : Form h h' n m 0 := by
  have H := P.H
  have H' := P.H'
  refine Form.of_lt H H' (fun a b h5 h2 h3 h4 => ?_) (fun a b h5 h2 h3 h4 h4' => ?_) fun a a' b b' h7 h2 h3 h4 h6 => ?_
  · rcases (by omega : b ≤ m ∨ (a ≤ m ∧ m < b) ∨ m < a) with h6 | h6 | h6
    · rw [Nat.mod_eq_of_lt (by omega)] at h4
      exact F.blue_pos P hm hn h2 h6 (by omega)
    · rcases Nat.lt_or_ge (a + b) n with h7 | h7
      · rw [Nat.mod_eq_of_lt (by omega)] at h4
        rw [show b = n - (n - b) by omega]
        rcases Nat.eq_zero_or_pos a with h8 | h8
        · rw [h8, H'.symm]
          exact (H'.move (Or.inl rfl) (Or.inr (by omega))).symm.trans (F.blue_neg P hm hn (p := 0) (q := n - b) (by omega) (by omega))
        · exact F.axis.blue a (n - b) h8 (by omega) (by omega)
      · rw [mod_sub (by omega) (by omega)] at h4; omega
    · rw [mod_sub (by omega) (by omega)] at h4
      have := F.blue_neg P hm hn (p := n - b) (q := n - a) (by omega) (by omega)
      rw [show n - (n - a) = a by omega, show n - (n - b) = b by omega] at this
      exact this
  · rcases (by omega : b ≤ m ∨ (a ≤ m ∧ m < b) ∨ m < a) with h6 | h6 | h6
    · have e : (a + b + 0) % n = a + b := Nat.mod_eq_of_lt (by omega)
      rw [e] at h4 h4' ⊢
      rcases Nat.eq_or_lt_of_le h2 with h7 | h7
      · rcases Classical.em (h a b = 1) with h8 | h8
        · exact Or.inl h8
        · have h9 := F.short_pos P hm hn (v := a + 1) (by omega) (by omega) (by rw [show a + 1 - 1 = a by omega, show a + 1 + 1 = b by omega]; exact h8)
          exact Or.inr ⟨by omega, by omega, a + 1, n - (a + 1), m + 1 - (a + 1), Or.inl ⟨h7, rfl⟩, by rw [show a + 1 + (n - (a + 1)) + 0 = n by omega]; exact Nat.mod_self n,
            by rw [show a + 1 + (m + 1 - (a + 1)) + 0 = m + 1 by omega]; exact Nat.mod_eq_of_lt (by omega), h9.2⟩
      · exact Or.inl (F.red_pos P hm hn m a b (by omega) (by omega) h4')
    · left
      rcases Nat.lt_or_ge (a + b) n with h7 | h7
      · rw [Nat.mod_eq_of_lt (by omega)] at h4'; omega
      · rw [mod_sub (by omega) (by omega)] at h4
        rw [show b = n - (n - b) by omega]
        exact F.axis.red a (n - b) (by omega) (by omega) h6.1
    · have e : (a + b + 0) % n = a + b - n := mod_sub (by omega) (by omega)
      rw [e] at h4 h4' ⊢
      rcases Nat.eq_or_lt_of_le h2 with h7 | h7
      · rcases Classical.em (h a b = 1) with h8 | h8
        · exact Or.inl h8
        · have h9 := F.short_neg P hm hn (r := n - (a + 1)) (by omega) (by omega) (by rw [show n - (n - (a + 1)) - 1 = a by omega, show n - (n - (a + 1)) + 1 = b by omega]; exact h8)
          rw [show n - (n - (a + 1)) = a + 1 by omega] at h9
          exact Or.inr ⟨by omega, by omega, a + 1, n - (a + 1), n - (m - (n - (a + 1))), Or.inl ⟨h7, rfl⟩, by rw [show a + 1 + (n - (a + 1)) + 0 = n by omega]; exact Nat.mod_self n,
            by rw [show a + 1 + (n - (m - (n - (a + 1)))) + 0 = m + 1 + n by omega, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega), by rw [H.symm]; exact h9.2.1, h9.2.2⟩
      · left
        have := F.red_neg P hm hn m (n - b) (n - a) (by omega) (by omega) (by omega) (by omega)
        rw [show n - (n - a) = a by omega, show n - (n - b) = b by omega] at this
        exact this
  · refine Classical.byContradiction fun h8 => ?_
    have h9 : h a b = 1 := by have := H.le a b; omega
    have h10 : h a' b' = 1 := by have := H.le a' b'; omega
    -- an edge of the class `0` is `{i, -i}`
    have c0 : ∀ x y, x < y → y < n → (x + y + 0) % n = 0 → x + y = n := fun x y h1 h2 h3 => by
      rcases Nat.lt_or_ge (x + y) n with h4 | h4
      · rw [Nat.mod_eq_of_lt (by omega)] at h3; omega
      · rw [mod_sub (by omega) (by omega)] at h3; omega
    have c1 : ∀ x y, x < y → y < n → (x + y + 0) % n = m + 1 → x + y = m + 1 ∨ x + y = n + (m + 1) := fun x y h1 h2 h3 => by
      rcases Nat.lt_or_ge (x + y) n with h4 | h4
      · rw [Nat.mod_eq_of_lt (by omega)] at h3; omega
      · rw [mod_sub (by omega) (by omega)] at h3; omega
    -- the edge `{0, m + 1}` lies on the other page
    have c2 : h 0 (m + 1) = 0 := P.not (by omega) (by omega) (by have := F.axis.blue0 m hm (Nat.le_refl m); rwa [show n - m = m + 1 by omega] at this)
    have key : ∀ i x y, 1 ≤ i → i ≤ m → x < y → y < n → h i (n - i) = 1 → h x y = 1 → (x + y = m + 1 ∨ x + y = n + (m + 1)) → (x < i ∧ i < y ∧ y < n - i) ∨ (i < x ∧ x < n - i ∧ n - i < y) → False := by
      intro i x y k1 k1' k2 k3 k4 k5 k6 k7
      rcases k6 with k6 | k6
      · rcases Nat.eq_zero_or_pos x with k8 | k8
        · rw [k8, show y = m + 1 by omega, c2] at k5; omega
        · exact F.cross_pos P hm hn k8 (by omega) (by omega) k6 k4 k5
      · exact F.cross_neg P hm hn (p := n - y) (i := i) (q := n - x) (by omega) (by omega) (by omega) k4 (by rw [show n - (n - x) = x by omega, show n - (n - y) = y by omega]; exact k5)
    rcases h6 with h6 | h6
    · have e := c0 a b (by omega) (by omega) h6.1
      exact key a a' b' (by omega) (by omega) (by omega) h7 (by rw [show n - a = b by omega]; exact h9) h10 (c1 a' b' (by omega) h7 h6.2) (Or.inr (by omega))
    · have e := c0 a' b' (by omega) (by omega) h6.2
      exact key a' a b (by omega) (by omega) (by omega) (by omega) (by rw [show n - a' = b' by omega]; exact h10) h9 (c1 a b (by omega) (by omega) h6.1) (Or.inl (by omega))

/-- the same after a rotation -/
theorem Form.unshift {h h' : Nat → Nat → Nat} {n m s : Nat} (H : Cyc h n) (H' : Cyc h' n) (h0 : 0 < n) (F : Form (fun a b => h (a + s) (b + s)) (fun a b => h' (a + s) (b + s)) n m 0) :
    Form h h' n m (2 * (s * (n - 1))) := by
  have e : s * (n - 1) + s = s * n := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.mul_succ]
  have e1 : ∀ (f : Nat → Nat → Nat), Cyc f n → ∀ a b, f (a + s * (n - 1) + s) (b + s * (n - 1) + s) = f a b := fun f C a b => by
    rw [Nat.add_assoc, Nat.add_assoc, e, C.mul, C.symm, C.mul, C.symm]
  have e2 : ∀ a b, a + b + 2 * (s * (n - 1)) = a + s * (n - 1) + (b + s * (n - 1)) + 0 := fun a b => by omega
  have F1 := F.blue
  have F2 := F.red
  have F3 := F.cross
  refine ⟨fun a b h1 h2 h3 => ?_, fun a b h1 h2 h3 h4 => ?_, fun a a' b b' h1 h2 h3 h4 h5 => ?_⟩
  · rw [e2] at h3
    exact (e1 h' H' a b).symm.trans (F1 _ _ (by omega) (by omega) h3)
  · rw [e2] at h3 h4 ⊢
    rcases F2 _ _ (by omega) (by omega) h3 h4 with h5 | ⟨h5, h6, v, u, w, h7, h8, h9, h10, h11⟩
    · exact Or.inl ((e1 h H a b).symm.trans h5)
    · refine Or.inr ⟨h5, h6, v - s * (n - 1), u + s, w + s, by omega, ?_, ?_, ?_, ?_⟩
      · rw [show v - s * (n - 1) + (u + s) + 2 * (s * (n - 1)) = v + u + 0 + s * n by omega, Nat.add_mul_mod_self_right]; exact h8
      · rw [show v - s * (n - 1) + (w + s) + 2 * (s * (n - 1)) = v + w + 0 + s * n by omega, Nat.add_mul_mod_self_right]; exact h9
      · rw [← H.mul s, show v - s * (n - 1) + s * n = v + s by omega]; exact h10
      · rw [← H.mul s, show v - s * (n - 1) + s * n = v + s by omega]; exact h11
  · rw [e2, e2] at h5
    rcases F3 _ _ _ _ (by omega) (by omega) (by omega) (by omega) h5 with h6 | h6
    · exact Or.inl ((e1 h H a b).symm.trans h6)
    · exact Or.inr ((e1 h H a' b').symm.trans h6)

/-- All pairs of pages with the conditions for equality have this shape. -/
theorem Pair.exists_form {h h' : Nat → Nat → Nat} {n m : Nat} (P : Pair h h' n m) (hm : 3 ≤ m) (hn : n = 2 * m + 1) : ∃ t, Form h h' n m t ∨ Form h' h n m t := by
  obtain ⟨s, h1 | h1⟩ := P.exists_frame hm hn
  · exact ⟨_, Or.inl (Form.unshift P.H P.H' (by omega) (Frame.form (P.shift s) hm hn h1))⟩
  · exact ⟨_, Or.inr (Form.unshift P.H' P.H (by omega) (Frame.form (P.swap.shift s) hm hn h1))⟩
end KPageCrossing

/-! ### Many -/

namespace KPageCrossing

/-- a drawing with the vertices in their natural order -/
theorem natural_order {n k : Nat} (h0 : 0 < n) (D : BookDrawing n k) (hpos : ∀ i, D.pos i = i.val) : crossings D = T (fun a b => (D.page ⟨a % n, Nat.mod_lt _ h0⟩ ⟨b % n, Nat.mod_lt _ h0⟩).val) n := by
  refine ordered D (fun i => ⟨i % n, Nat.mod_lt _ h0⟩) (fun F => ?_) fun i j hi hj => ?_
  · unfold sumFin
    rw [sum_list ⟨0, h0⟩, List.length_finRange]
    refine sumN_congr fun i hi => congrArg F (Fin.ext ?_)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_finRange]; exact hi)]
    simp [Nat.mod_eq_of_lt hi]
  · rw [hpos, hpos]
    show i % n < j % n ↔ _
    rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]

end KPageCrossing

/-! ### Divided -/

/-! Drawings of `K_n` in which every page consists of consecutive classes of parallel edges, except that the first and the last class of a page may be divided between this page and the neighbouring pages.
Such a drawing has the least possible number of crossings if and only if a simple condition on the divided classes holds for every page. -/
namespace KPageCrossing

/-! ## Sums that are zero -/
theorem sumN_eq_zero {F : Nat → Nat} : ∀ {n : Nat}, sumN n F = 0 ↔ ∀ i, i < n → F i = 0
  | 0 => ⟨fun _ i h => absurd h (Nat.not_lt_zero i), fun _ => rfl⟩
  | n + 1 => by
    simp only [sumN]
    constructor
    · intro h i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h1 | h1
      · rw [h1]; omega
      · exact sumN_eq_zero.1 (show sumN n F = 0 by omega) i h1
    · intro h
      rw [sumN_eq_zero.2 fun i hi => h i (by omega), h n (by omega)]
theorem t4_eq_zero {F : Nat → Nat → Nat → Nat → Nat} {n : Nat} : t4 n F = 0 ↔ ∀ a b c d, a < b → b < c → c < d → d < n → F a b c d = 0 := by
  unfold t4 t3 t2
  constructor
  · intro h a b c d h1 h2 h3 h4
    exact sumN_eq_zero.1 (sumN_eq_zero.1 (sumN_eq_zero.1 (sumN_eq_zero.1 h d h4) c h3) b h2) a h1
  · intro h
    exact sumN_eq_zero.2 fun d hd => sumN_eq_zero.2 fun c hc => sumN_eq_zero.2 fun b hb => sumN_eq_zero.2 fun a ha => h a b c d ha hb hc hd

/-! ## Two divided classes -/
theorem between_add_left (g g' s : Nat → Nat → Nat) (n : Nat) : between (fun a b => g a b + g' a b) s n = between g s n + between g' s n := by
  unfold between
  rw [← t4_add]
  exact t4_congr fun a b c d _ _ _ _ => by grind
theorem between_add_right (g s s' : Nat → Nat → Nat) (n : Nat) : between g (fun a b => s a b + s' a b) n = between g s n + between g s' n := by
  unfold between
  rw [← t4_add]
  exact t4_congr fun a b c d _ _ _ _ => by grind
theorem X_zero {c s : Nat → Nat → Nat} {n : Nat} (hc : ∀ a b x y, a < b → b < x → x < y → y < n → c a x * c b y = 0) (hs : ∀ a b, s a b ≤ c a b) : X s n = 0 :=
  t4_eq_zero.2 fun a b x y h1 h2 h3 h4 => by
    have := Nat.mul_le_mul (hs a x) (hs b y)
    rw [hc a b x y h1 h2 h3 h4] at this
    exact Nat.le_zero.1 this
/-- `Sharp` as an equation between sums -/
theorem sharp_iff (g : Nat → Nat → Nat) (n m : Nat) : Sharp g n m ↔ sumN m (Y g n) + 2 * sumN m (SQ n) = X g n + sumN m (SP n) := by
  unfold Sharp
  rw [sumN_add, sumN_mul]
theorem sumY_add (g s : Nat → Nat → Nat) (n m : Nat) : sumN m (Y (fun a b => g a b + s a b) n) = sumN m (Y g n) + sumN m (Y s n) := by
  rw [← sumN_add]
  exact sumN_congr fun i _ => Y_add g s n i

section
variable {A C C' F F' E E' : Nat → Nat → Nat} {n m : Nat} (hm : 1 ≤ m) (hn : 2 * m + 1 ≤ n)
  (hC : ∀ a b x y, a < b → b < x → x < y → y < n → C a x * C b y = 0) (hC' : ∀ a b x y, a < b → b < x → x < y → y < n → C' a x * C' b y = 0)
include hm hn hC hC'
/-- If `A`, `A + C` and `A + C'` satisfy the one-page inequality with equality, then a part of `C` and a part of `C'` can be added to `A` if and only if they do not cross. -/
theorem sharp_add (h1 : ∀ a b, A a b + C a b ≤ 1) (h2 : ∀ a b, A a b + C' a b ≤ 1) (hF : ∀ a b, F a b ≤ C a b) (hE : ∀ a b, E a b ≤ C' a b)
    (s0 : Sharp A n m) (s1 : Sharp (fun a b => A a b + C a b) n m) (s2 : Sharp (fun a b => A a b + C' a b) n m) :
    Sharp (fun a b => A a b + F a b + E a b) n m ↔ between F E n = 0 := by
  have s3 := split_sharp hm hn h1 hF hC s0 s1
  have s4 := split_sharp hm hn h2 hE hC' s0 s2
  rw [sharp_iff] at s0 s3 s4 ⊢
  rw [X_add, sumY_add] at s3 s4
  rw [X_add (fun a b => A a b + F a b) E, sumY_add (fun a b => A a b + F a b) E, X_add A F, sumY_add A F, between_add_left A F E]
  rw [X_zero hC hF] at s3 ⊢
  rw [X_zero hC' hE] at s4 ⊢
  omega
/-- If `A + C`, `A + C'` and `A + C + C'` satisfy the one-page inequality with equality, then a part `F'` of `C` and a part `E'` of `C'` can be deleted from `A + C + C'` if and only if they do not cross. -/
theorem sharp_delete (h1 : ∀ a b, A a b + C a b + C' a b ≤ 1) (hF : ∀ a b, F a b + F' a b = C a b) (hE : ∀ a b, E a b + E' a b = C' a b)
    (s1 : Sharp (fun a b => A a b + C a b) n m) (s2 : Sharp (fun a b => A a b + C' a b) n m) (s3 : Sharp (fun a b => A a b + C a b + C' a b) n m) :
    Sharp (fun a b => A a b + F a b + E a b) n m ↔ between F' E' n = 0 := by
  have s4 := split_sharp (s := E) hm hn h1 (fun a b => by have := hE a b; omega) hC' s1 s3
  have s5 := split_sharp (g := fun a b => A a b + C' a b) (c := C) (s := F) hm hn (fun a b => by have := h1 a b; omega) (fun a b => by have := hF a b; omega) hC s2
    (by rw [show (fun a b => A a b + C' a b + C a b) = fun a b => A a b + C a b + C' a b from funext fun a => funext fun b => by omega]; exact s3)
  have eC : C = fun a b => F a b + F' a b := funext fun a => funext fun b => (hF a b).symm
  have eC' : C' = fun a b => E a b + E' a b := funext fun a => funext fun b => (hE a b).symm
  have z1 := X_zero (s := F) hC fun a b => by have := hF a b; omega
  have z2 := X_zero (s := F') hC fun a b => by have := hF a b; omega
  have z3 := X_zero (s := E) hC' fun a b => by have := hE a b; omega
  have z4 := X_zero (s := E') hC' fun a b => by have := hE a b; omega
  have z5 := X_zero (s := C) hC fun a b => Nat.le_refl _
  have z6 := X_zero (s := C') hC' fun a b => Nat.le_refl _
  rw [sharp_iff] at s3 s4 s5 ⊢
  rw [X_add (fun a b => A a b + C a b) C', sumY_add (fun a b => A a b + C a b) C', X_add A C, sumY_add A C, between_add_left A C C', z5, z6] at s3
  rw [X_add (fun a b => A a b + C a b) E, sumY_add (fun a b => A a b + C a b) E, X_add A C, sumY_add A C, between_add_left A C E, z5, z3] at s4
  rw [X_add (fun a b => A a b + C' a b) F, sumY_add (fun a b => A a b + C' a b) F, X_add A C', sumY_add A C', between_add_left A C' F, z6, z1] at s5
  rw [X_add (fun a b => A a b + F a b) E, sumY_add (fun a b => A a b + F a b) E, X_add A F, sumY_add A F, between_add_left A F E, z1, z3]
  have b1 : between C C' n = between F E n + between F E' n + (between F' E n + between F' E' n) := by rw [eC, eC', between_add_left, between_add_right, between_add_right]
  have b2 : between C E n = between F E n + between F' E n := by rw [eC, between_add_left]
  have b3 : between C' F n = between F E n + between F E' n := by
    rw [eC', between_add_left]
    have comm : ∀ g s : Nat → Nat → Nat, between g s n = between s g n := fun g s => t4_congr fun a b c d _ _ _ _ => by grind
    rw [comm E F, comm E' F]
  have b4 : between A C n = between A F n + between A F' n := by rw [eC, between_add_right]
  have b5 : between A C' n = between A E n + between A E' n := by rw [eC', between_add_right]
  have y1 : sumN m (Y C n) = sumN m (Y F n) + sumN m (Y F' n) := by rw [eC, sumY_add]
  have y2 : sumN m (Y C' n) = sumN m (Y E n) + sumN m (Y E' n) := by rw [eC', sumY_add]
  omega
end

/-! ## One page -/
/-- Edges between consecutive vertices on the circle do not matter. -/
theorem Sharp.diagonals {g g' : Nat → Nat → Nat} {n m : Nat} (h : ∀ a b, a + 2 ≤ b → b + 2 ≤ a + n → b < n → g a b = g' a b) : Sharp g n m ↔ Sharp g' n m := by
  have e1 : ∀ i, Y g n i = Y g' n i := fun i => t2_congr fun a b _ hb => by
    rcases Classical.em (a + 2 ≤ b ∧ b + 2 ≤ a + n) with h1 | h1
    · rw [h a b h1.1 h1.2 hb]
    · rw [lev_edge hb h1, Nat.mul_zero, Nat.mul_zero]
  have e2 : X g n = X g' n := t4_congr fun a b c d _ _ _ _ => by rw [h a c (by omega) (by omega) (by omega), h b d (by omega) (by omega) (by omega)]
  have e3 : Y g n = Y g' n := funext e1
  rw [sharp_iff, sharp_iff, e2, e3]
/-- the class with the number `j` -/
def one (n t j a b : Nat) : Nat := if (a + b + t) % n = j then 1 else 0
theorem one_cross (n t j a b x y : Nat) (h1 : a < b) (h2 : b < x) (h3 : x < y) (h4 : y < n) : one n t j a x * one n t j b y = 0 := by
  have h5 := add_mod_ne (n := n) (x := a + x + t) (e := b + y - (a + x)) (by omega) (by omega)
  rw [show a + x + t + (b + y - (a + x)) = b + y + t by omega] at h5
  unfold one
  by_cases h6 : (a + x + t) % n = j
  · rw [if_neg (c := (b + y + t) % n = j) (by omega), Nat.mul_zero]
  · rw [if_neg h6, Nat.zero_mul]
/-- the classes with the numbers `1, …, r` -/
def inner (n t r a b : Nat) : Nat := if 1 ≤ (a + b + t) % n ∧ (a + b + t) % n ≤ r then 1 else 0
theorem inner_cls {n t r : Nat} (h0 : 0 < n) (hr : r < n) : inner n t r = cls n r (t + (n - 1)) := by
  funext a b
  have h1 := Nat.mod_lt (a + b + t) h0
  have e : (a + b + (t + (n - 1))) % n = ((a + b + t) % n + (n - 1)) % n := by rw [Nat.mod_add_mod, ← Nat.add_assoc]
  unfold inner cls
  rw [e]
  generalize (a + b + t) % n = x at *
  rcases Nat.eq_zero_or_pos x with h2 | h2
  · subst h2
    rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [if_neg (by omega), if_neg (by omega)]
  · rw [show x + (n - 1) = x - 1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    by_cases h3 : x ≤ r
    · rw [if_pos ⟨h2, h3⟩, if_pos (by omega)]
    · rw [if_neg fun h => h3 h.2, if_neg (by omega)]
/-- the inner classes together with the class `0` -/
theorem inner_zero {n t r : Nat} : (fun a b => inner n t r a b + one n t 0 a b) = cls n (r + 1) t := by
  funext a b
  unfold inner one cls
  generalize (a + b + t) % n = x
  split <;> split <;> split <;> omega
/-- the inner classes together with the class `r + 1` -/
theorem inner_last {n t r : Nat} : (fun a b => inner n t r a b + one n t (r + 1) a b) = inner n t (r + 1) := by
  funext a b
  unfold inner one
  generalize (a + b + t) % n = x
  split <;> split <;> split <;> omega
/-- two divided classes without crossings -/
theorem no_crossings (u : Nat → Nat → Nat) (n t i j : Nat) : between (fun a b => u a b * one n t i a b) (fun a b => u a b * one n t j a b) n = 0 ↔ ∀ a b x y, a < b → b < x → x < y → y < n →
    (((a + x + t) % n = i ∧ (b + y + t) % n = j) ∨ ((a + x + t) % n = j ∧ (b + y + t) % n = i)) → u a x = 0 ∨ u b y = 0 := by
  unfold between
  rw [t4_eq_zero]
  constructor
  · intro h a b x y h1 h2 h3 h4 h5
    have h6 : u a x * one n t i a x * (u b y * one n t j b y) + u a x * one n t j a x * (u b y * one n t i b y) = 0 := h a b x y h1 h2 h3 h4
    unfold one at h6
    rcases h5 with h5 | h5
    · rw [if_pos h5.1, if_pos h5.2, Nat.mul_one, Nat.mul_one] at h6
      exact Nat.mul_eq_zero.1 (show u a x * u b y = 0 by omega)
    · rw [if_pos (c := (a + x + t) % n = j) h5.1, if_pos (c := (b + y + t) % n = i) h5.2, Nat.mul_one, Nat.mul_one] at h6
      exact Nat.mul_eq_zero.1 (show u a x * u b y = 0 by omega)
  · intro h a b x y h1 h2 h3 h4
    have h5 := h a b x y h1 h2 h3 h4
    have e1 : u a x * one n t i a x * (u b y * one n t j b y) = 0 := by
      by_cases h6 : (a + x + t) % n = i ∧ (b + y + t) % n = j
      · rcases h5 (Or.inl h6) with h7 | h7 <;> rw [h7] <;> simp
      · unfold one
        by_cases h7 : (a + x + t) % n = i
        · rw [if_neg (c := (b + y + t) % n = j) fun h8 => h6 ⟨h7, h8⟩, Nat.mul_zero, Nat.mul_zero]
        · rw [if_neg h7, Nat.mul_zero, Nat.zero_mul]
    have e2 : u a x * one n t j a x * (u b y * one n t i b y) = 0 := by
      by_cases h6 : (a + x + t) % n = j ∧ (b + y + t) % n = i
      · rcases h5 (Or.inr h6) with h7 | h7 <;> rw [h7] <;> simp
      · unfold one
        by_cases h7 : (a + x + t) % n = j
        · rw [if_neg (c := (b + y + t) % n = i) fun h8 => h6 ⟨h7, h8⟩, Nat.mul_zero, Nat.mul_zero]
        · rw [if_neg h7, Nat.mul_zero, Nat.zero_mul]
    show u a x * one n t i a x * (u b y * one n t j b y) + u a x * one n t j a x * (u b y * one n t i b y) = 0
    rw [e1, e2]
section
variable {g : Nat → Nat → Nat} {n m r t : Nat}
  (h1 : ∀ a b, a + 2 ≤ b → b + 2 ≤ a + n → b < n → 1 ≤ (a + b + t) % n → (a + b + t) % n ≤ r → g a b = 1)
  (h2 : ∀ a b, a + 2 ≤ b → b + 2 ≤ a + n → b < n → r + 1 < (a + b + t) % n → g a b = 0)
include h1 h2
/-- the page consists of the inner classes and parts of the two outer classes -/
theorem page_parts : ∀ a b, a + 2 ≤ b → b + 2 ≤ a + n → b < n → g a b = inner n t r a b + g a b * one n t 0 a b + g a b * one n t (r + 1) a b := by
  intro a b h3 h4 h5
  have h6 := h1 a b h3 h4 h5
  have h7 := h2 a b h3 h4 h5
  have h8 := Nat.mod_lt (a + b + t) (show 0 < n by omega)
  unfold inner one
  generalize (a + b + t) % n = x at *
  rcases (by omega : x = 0 ∨ (1 ≤ x ∧ x ≤ r) ∨ x = r + 1 ∨ r + 1 < x) with h9 | h9 | h9 | h9
  · rw [if_neg (by omega), if_pos h9, if_neg (by omega)]; omega
  · rw [if_pos h9, if_neg (by omega), if_neg (by omega), h6 h9.1 h9.2]
  · rw [if_neg (by omega), if_neg (by omega), if_pos h9]; omega
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), h7 h9]
variable (hg : ∀ a b, g a b ≤ 1) (hm : 1 ≤ m) (hn : 2 * m + 1 ≤ n)
include hg hm hn
/-- A page with `m` complete classes satisfies the one-page inequality with equality if and only if its edges in the two divided classes do not cross. -/
theorem page_large (hr : r = m) : Sharp g n m ↔ ∀ a b x y, a < b → b < x → x < y → y < n →
    (((a + x + t) % n = 0 ∧ (b + y + t) % n = r + 1) ∨ ((a + x + t) % n = r + 1 ∧ (b + y + t) % n = 0)) → g a x = 0 ∨ g b y = 0 := by
  subst hr
  have h0 : 0 < n := by omega
  have part : ∀ j a b, g a b * one n t j a b ≤ one n t j a b := fun j a b => Nat.le_trans (Nat.mul_le_mul_right _ (hg a b)) (by rw [Nat.one_mul])
  rw [Sharp.diagonals (page_parts h1 h2), sharp_add (C := one n t 0) (C' := one n t (r + 1)) hm hn (one_cross n t 0) (one_cross n t (r + 1))
    (fun a b => by unfold inner one; split <;> split <;> omega) (fun a b => by unfold inner one; split <;> split <;> omega) (part 0) (part (r + 1))
    (by rw [inner_cls h0 (by omega)]; exact cls_sharp hm hn (Or.inl rfl) _) (by rw [inner_zero]; exact cls_sharp hm hn (Or.inr rfl) _)
    (by rw [inner_last, inner_cls h0 (by omega)]; exact cls_sharp hm hn (Or.inr rfl) _)]
  exact no_crossings g n t 0 (r + 1)
/-- A page with `m - 1` complete classes satisfies the one-page inequality with equality if and only if the missing edges in the two divided classes do not cross. -/
theorem page_small (hr : r + 1 = m) : Sharp g n m ↔ ∀ a b x y, a < b → b < x → x < y → y < n →
    (((a + x + t) % n = 0 ∧ (b + y + t) % n = r + 1) ∨ ((a + x + t) % n = r + 1 ∧ (b + y + t) % n = 0)) → 1 - g a x = 0 ∨ 1 - g b y = 0 := by
  subst hr
  have h0 : 0 < n := by omega
  have part : ∀ j a b, g a b * one n t j a b + (1 - g a b) * one n t j a b = one n t j a b := fun j a b => by
    rw [← Nat.add_mul, show g a b + (1 - g a b) = 1 by have := hg a b; omega, Nat.one_mul]
  rw [Sharp.diagonals (page_parts h1 h2), sharp_delete (C := one n t 0) (C' := one n t (r + 1)) (F' := fun a b => (1 - g a b) * one n t 0 a b) (E' := fun a b => (1 - g a b) * one n t (r + 1) a b)
    hm hn (one_cross n t 0) (one_cross n t (r + 1)) (fun a b => by unfold inner one; split <;> split <;> split <;> omega) (part 0) (part (r + 1))
    (by rw [inner_zero]; exact cls_sharp hm hn (Or.inl rfl) _) (by rw [inner_last, inner_cls h0 (by omega)]; exact cls_sharp hm hn (Or.inl rfl) _)
    (by rw [show (fun a b => inner n t r a b + one n t 0 a b + one n t (r + 1) a b) = cls n (r + 1 + 1) t from funext fun a => funext fun b => by
          unfold inner one cls; generalize (a + b + t) % n = x; split <;> split <;> split <;> split <;> omega]
        exact cls_sharp hm hn (Or.inr rfl) _)]
  exact no_crossings (fun a b => 1 - g a b) n t 0 (r + 1)
end

/-! ## All pages -/
theorem size_values {n k m : Nat} (hk : 2 ≤ k) (hn : k < n) (hm : m = (n - 1) / k) : ∀ p, p < k → size k n p = m ∨ size k n p = m + 1 := by
  subst hm
  have h1 := Nat.div_add_mod (n - 1) k
  have h2 := Nat.mod_lt (n - 1) (show 0 < k by omega)
  have h3 := Nat.div_add_mod n k
  have h4 := Nat.mod_lt n (show 0 < k by omega)
  have h5 : n / k = (n - 1) / k ∨ (n / k = (n - 1) / k + 1 ∧ n % k = 0) := by
    rcases (by omega : (n - 1) % k + 1 < k ∨ (n - 1) % k + 1 = k) with h6 | h6
    · left
      rw [show n = k * ((n - 1) / k) + ((n - 1) % k + 1) by omega, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h6, Nat.add_zero]
      congr 1; omega
    · right
      have h7 : n = k * ((n - 1) / k + 1) := by rw [Nat.mul_succ]; omega
      have h8 : n / k = (n - 1) / k + 1 := by
        rw [Nat.div_eq_iff (by omega)]
        have e : k * ((n - 1) / k + 1) = ((n - 1) / k + 1) * k := Nat.mul_comm _ _
        omega
      refine ⟨h8, ?_⟩
      rw [h7, Nat.mul_mod_right]
  intro p _
  unfold size
  split <;> omega
end KPageCrossing

/-! ### Flip -/

/-! Two pages and `n = 2 m + 1` vertices: all drawings of the shape in `Form` have the least possible number of crossings. -/
namespace KPageCrossing

/-! ## Moving an edge that cuts off one vertex -/
/-- the edge between `0` and `2` -/
def tip (a b : Nat) : Nat := if a = 0 ∧ b = 2 then 1 else 0
theorem tip_zero {a b : Nat} (h : ¬ (a = 0 ∧ b = 2)) : tip a b = 0 := if_neg h
theorem sumN_all_zero {n : Nat} {F : Nat → Nat} (h : ∀ i, i < n → F i = 0) : sumN n F = 0 := sumN_eq_zero.2 h
theorem between_tip (f : Nat → Nat → Nat) (k : Nat) : between f tip (k + 3) = nb f 1 3 (k + 3) := by
  have e1 : between f tip (k + 3) = t4 (k + 2 + 1) fun a b c d => tip a c * f b d := t4_congr fun a b c d h1 _ _ _ => by rw [tip_zero (a := b) (by omega), Nat.mul_zero, Nat.zero_add]
  have z1 : t4 (k + 2) (fun a b c d => tip (a + 1) (c + 1) * f (b + 1) (d + 1)) = 0 := t4_eq_zero.2 fun a b c d _ _ _ _ => by rw [tip_zero (by omega), Nat.zero_mul]
  have z2 : t3 (k + 1) (fun b c d => tip 0 (c + 1 + 1) * f (b + 1 + 1) (d + 1 + 1)) = 0 := by
    unfold t3 t2
    exact sumN_all_zero fun d _ => sumN_all_zero fun c hc => sumN_all_zero fun b hb => Nat.mul_eq_zero.2 (Or.inl (tip_zero (by omega)))
  have z3 : t2 k (fun c d => tip 0 (c + 1 + 1 + 1) * f (0 + 1) (d + 1 + 1 + 1)) = 0 := by
    unfold t2
    exact sumN_all_zero fun d _ => sumN_all_zero fun c hc => Nat.mul_eq_zero.2 (Or.inl (tip_zero (by omega)))
  rw [e1, t4_first, z1, Nat.zero_add, t3_first (fun b c d => tip 0 (c + 1) * f (b + 1) (d + 1)) (k + 1), z2, Nat.zero_add, t2_first (fun c d => tip 0 (c + 1 + 1) * f (0 + 1) (d + 1 + 1)) k, z3, Nat.zero_add]
  unfold nb cnt
  rw [show k + 3 - 3 = k by omega]
  refine sumN_congr fun d _ => ?_
  rw [show tip 0 (0 + 1 + 1) = 1 from if_pos ⟨rfl, rfl⟩, Nat.one_mul, show d + 1 + 1 + 1 = 3 + d by omega]
theorem weight_tip (k : Nat) : ∀ m, sumN (m + 1) (Y tip (k + 4)) = m
  | 0 => by
    show 0 + Y tip (k + 4) 0 = 0
    rw [Nat.zero_add]
    unfold Y t2
    exact sumN_all_zero fun b _ => sumN_all_zero fun a _ => Nat.mul_eq_zero.2 (Or.inr (by unfold lev; omega))
  | m + 1 => by
    show sumN (m + 1) (Y tip (k + 4)) + Y tip (k + 4) (m + 1) = m + 1
    rw [weight_tip k m]
    congr 1
    have z1 : t2 (k + 3) (fun a b => tip (a + 1) (b + 1) * lev (k + 4) (m + 1) (a + 1) (b + 1)) = 0 := by
      unfold t2
      exact sumN_all_zero fun b _ => sumN_all_zero fun a _ => Nat.mul_eq_zero.2 (Or.inl (tip_zero (by omega)))
    have e : Y tip (k + 4) (m + 1) = t2 (k + 3 + 1) fun a b => tip a b * lev (k + 4) (m + 1) a b := rfl
    rw [e, t2_first, z1, Nat.zero_add, sumN_first, sumN_first, sumN_all_zero fun i _ => by rw [tip_zero (by omega), Nat.zero_mul]]
    rw [show tip 0 (0 + 1) = 0 from tip_zero (by omega), show tip 0 (0 + 1 + 1) = 1 from if_pos ⟨rfl, rfl⟩]
    unfold lev out; omega
/-- An edge that cuts off one vertex can be added to a page or deleted if this vertex has `m - 1` other neighbours on this page. -/
theorem flip_sharp {f g : Nat → Nat → Nat} {n m : Nat} (hn : 4 ≤ n) (H : ∀ a b, a < b → b < n → g a b = f a b + tip a b) (hd : nb f 1 3 n + 1 = m) : Sharp f n m ↔ Sharp g n m := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  have h1 : Sharp g (k + 4) m ↔ Sharp (fun a b => f a b + tip a b) (k + 4) m := ⟨Sharp.congr H, Sharp.congr fun a b h1 h2 => (H a b h1 h2).symm⟩
  have h2 := between_tip f (k + 1)
  have h3 := weight_tip k (nb f 1 3 (k + 4))
  rw [hd] at h3
  have h4 : X tip (k + 4) = 0 := t4_eq_zero.2 fun a b c d h _ _ _ => by rw [tip_zero (a := b) (by omega), Nat.mul_zero]
  rw [h1, sharp_iff, sharp_iff, X_add, sumY_add, h4, show between f tip (k + 4) = nb f 1 3 (k + 4) from h2]
  omega

theorem Sharp.shift {h : Nat → Nat → Nat} {n m : Nat} (H : Cyc h n) (s : Nat) : Sharp (fun x y => h (x + s) (y + s)) n m ↔ Sharp h n m := by
  have e : Y (fun x y => h (x + s) (y + s)) n = Y h n := funext fun i => Y_shift H i s
  rw [sharp_iff, sharp_iff, X_shift H, e]
/-- edges from `v` in the same class -/
theorem Cyc.same {h : Nat → Nat → Nat} {n : Nat} (H : Cyc h n) {v u z t : Nat} (e : (v + u + t) % n = (v + z + t) % n) : h v u = h v z := by
  have main : ∀ {x y : Nat}, x ≤ y → (v + x + t) % n = (v + y + t) % n → h v x = h v y := by
    intro x y h1 h2
    have h3 : (y - x) % n = 0 := by
      have h4 := Nat.sub_mod_eq_zero_of_mod_eq h2.symm
      rwa [show v + y + t - (v + x + t) = y - x by omega] at h4
    have h4 := H.mul ((y - x) / n) x v
    have h5 := Nat.div_add_mod (y - x) n
    rw [h3, Nat.mul_comm] at h5
    rw [show x + (y - x) / n * n = y by omega] at h4
    rw [H.symm v x, H.symm v y]; exact h4.symm
  rcases Nat.le_total u z with h1 | h1
  · exact main h1 e
  · exact (main h1 e.symm).symm

/-! ## Drawings without exceptions -/
section
variable {h h' : Nat → Nat → Nat} {n m t : Nat} (hm : 1 ≤ m) (hn : n = 2 * m + 1) (hh : ∀ a b, h a b ≤ 1) (hh' : ∀ a b, h' a b ≤ 1)
  (hs : ∀ a b, a + 2 ≤ b → b + 2 ≤ a + n → b < n → h a b + h' a b = 1)
  (b1 : ∀ a b, a + 2 ≤ b → b + 2 ≤ a + n → b < n → m + 2 ≤ (a + b + t) % n → h' a b = 1)
  (b2 : ∀ a b, a + 2 ≤ b → b + 2 ≤ a + n → b < n → 1 ≤ (a + b + t) % n → (a + b + t) % n ≤ m → h a b = 1)
  (b3 : ∀ a a' b b', a < a' → a' < b → b < b' → b' < n → (((a + b + t) % n = 0 ∧ (a' + b' + t) % n = m + 1) ∨ ((a + b + t) % n = m + 1 ∧ (a' + b' + t) % n = 0)) → h a b = 0 ∨ h a' b' = 0)
include hm hn hh hh' hs b1 b2 b3
theorem sharp_of_classes : Sharp h n m ∧ Sharp h' n m := by
  constructor
  · refine (page_large (r := m) (t := t) b2 (fun a b h1 h2 h3 h4 => ?_) hh hm (by omega) rfl).2 fun a b x y h1 h2 h3 h4 h5 => b3 a b x y h1 h2 h3 h4 h5
    have := hs a b h1 h2 h3
    have := b1 a b h1 h2 h3 (by omega)
    omega
  · have cl : ∀ x, x % n < n ∧ ((m + 2 ≤ x % n ∧ (x + m) % n = x % n - m - 1) ∨ (x % n = m + 1 ∧ (x + m) % n = 0) ∨ (x % n ≤ m ∧ (x + m) % n = x % n + m)) := by
      intro x
      have h1 := Nat.mod_lt x (show 0 < n by omega)
      have h2 : (x + m) % n = (x % n + m) % n := by rw [Nat.mod_add_mod]
      refine ⟨h1, ?_⟩
      rcases (by omega : m + 2 ≤ x % n ∨ x % n = m + 1 ∨ x % n ≤ m) with h3 | h3 | h3
      · left; exact ⟨h3, by rw [h2, mod_sub (by omega) (by omega)]; omega⟩
      · right; left; exact ⟨h3, by rw [h2, mod_sub (by omega) (by omega)]; omega⟩
      · right; right; exact ⟨h3, by rw [h2, Nat.mod_eq_of_lt (by omega)]⟩
    have e : ∀ a b, a + b + (t + m) = a + b + t + m := fun a b => by omega
    refine (page_small (r := m - 1) (t := t + m) (fun a b h1 h2 h3 h4 h5 => ?_) (fun a b h1 h2 h3 h4 => ?_) hh' hm (by omega) (by omega)).2 fun a b x y h1 h2 h3 h4 h5 => ?_
    · rw [e] at h4 h5
      have := cl (a + b + t)
      exact b1 a b h1 h2 h3 (by omega)
    · rw [e] at h4
      have := cl (a + b + t)
      have := hs a b h1 h2 h3
      have := b2 a b h1 h2 h3 (by omega) (by omega)
      omega
    · rw [e, e] at h5
      have h6 := cl (a + x + t)
      have h7 := cl (b + y + t)
      have h8 := hs a x (by omega) (by omega) (by omega)
      have h9 := hs b y (by omega) (by omega) (by omega)
      have h10 := b3 a b x y h1 h2 h3 h4 (by omega)
      omega
end

/-! ## The exception -/
section
variable {h h' : Nat → Nat → Nat} {n m t : Nat} (hm : 3 ≤ m) (hn : n = 2 * m + 1) (H : Cyc h n) (H' : Cyc h' n) (hs : ∀ a b, a + 2 ≤ b → b + 2 ≤ a + n → h a b + h' a b = 1) (F : Form h h' n m t)
include hm hn H H' hs F
/-- The edge between `0` and `2` is an exception. Then there are no others, and the vertex `1` has `m - 1` neighbours on both pages. -/
theorem sharp_of_tip (h1 : 1 ≤ (0 + 2 + t) % n) (h2 : (0 + 2 + t) % n ≤ m) (h3 : h 0 2 ≠ 1) : Sharp h n m ∧ Sharp h' n m := by
  rcases F.red 0 2 (by omega) (by omega) h1 h2 with h4 | ⟨h4, h5, v, u, w, h6, h7, h8, h9, h10⟩
  · exact absurd h4 h3
  obtain rfl : v = 1 := by omega
  -- the class of the edge between `x` and `y` is `x + y + d - 2`
  have hq := Nat.div_add_mod (0 + 2 + t) n
  generalize hd : (0 + 2 + t) % n = d at *
  generalize (0 + 2 + t) / n = q at *
  have cl : ∀ X c k, c < n → X + d = c + 2 + n * k → (X + t) % n = c := by
    intro X c k h11 h12
    rw [show X + t = c + n * (k + q) by rw [Nat.mul_add]; omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h11]
  have hu : h 1 (n + 1 - d) = 1 := by rw [← H.same (h7.trans (cl (1 + (n + 1 - d)) 0 1 (by omega) (by omega)).symm)]; exact h9
  have hw : h 1 (m + 2 - d) = 1 := by rw [← H.same (h8.trans (cl (1 + (m + 2 - d)) (m + 1) 0 (by omega) (by omega)).symm)]; exact h10
  -- the neighbours of `1`
  have c1 : ∀ z, 3 ≤ z → z < m + 3 - d → h 1 z = 1 := by
    intro z z1 z2
    rcases Nat.eq_or_lt_of_le (show z ≤ m + 2 - d by omega) with z3 | z3
    · rw [z3]; exact hw
    have z4 := cl (1 + z) (z + d - 1) 0 (by omega) (by omega)
    rcases F.red 1 z (by omega) (by omega) (by omega) (by omega) with z5 | ⟨_, _, v, u', w', z6, z7, z8, z9, z10⟩
    · exact z5
    · exfalso
      obtain rfl : v = 2 := by omega
      have z11 : h 2 (n - d) = 1 := by rw [← H.same (z7.trans (cl (2 + (n - d)) 0 1 (by omega) (by omega)).symm)]; exact z9
      have z12 := F.cross 1 2 (m + 2 - d) (n - d) (by omega) (by omega) (by omega) (by omega) (Or.inr ⟨cl (1 + (m + 2 - d)) (m + 1) 0 (by omega) (by omega), cl (2 + (n - d)) 0 1 (by omega) (by omega)⟩)
      omega
  have c2 : ∀ z, m + 3 - d ≤ z → z < n + 1 - d → h 1 z = 0 := by
    intro z z1 z2
    have z3 := cl (1 + z) (z + d - 1) 0 (by omega) (by omega)
    have z4 := F.blue 1 z (by omega) (by omega) (by omega)
    have z5 := hs 1 z (by omega) (by omega)
    omega
  have c3 : ∀ z, n + 1 - d ≤ z → z < n → h 1 z = 1 := by
    intro z z1 z2
    rcases Nat.eq_or_lt_of_le z1 with z3 | z3
    · rw [← z3]; exact hu
    have z4 := cl (1 + z) (z + d - 1 - n) 1 (by omega) (by omega)
    rcases F.red 1 z (by omega) (by omega) (by omega) (by omega) with z5 | ⟨_, _, v, u', w', z6, z7, z8, z9, z10⟩
    · exact z5
    · exfalso
      obtain rfl : v = n := by omega
      have z11 : h 0 (m + 3 - d) = 1 := by
        have := H.same (z8.trans (cl (v + (m + 3 - d)) (m + 1) 1 (by omega) (by omega)).symm)
        have e := H.per 0 (m + 3 - d)
        rw [Nat.zero_add] at e
        rw [← e, ← this]; exact z10
      have z12 := F.cross 0 1 (m + 3 - d) (v + 1 - d) (by omega) (by omega) (by omega) (by omega) (Or.inr ⟨cl (0 + (m + 3 - d)) (m + 1) 0 (by omega) (by omega), cl (1 + (v + 1 - d)) 0 1 (by omega) (by omega)⟩)
      omega
  have deg : nb h 1 3 n + 1 = m := by
    rw [nb_add (r := m + 3 - d) (by omega) (by omega), nb_add (p := m + 3 - d) (r := n + 1 - d) (by omega) (by omega), nb_full c1, nb_zero c2, nb_full c3]; omega
  have deg' : nb h' 1 3 n + 1 = m := by
    have e : nb h 1 3 n + nb h' 1 3 n = n - 3 := by
      unfold nb cnt
      rw [← sumN_add, sumN_congr (G := fun _ => 1) fun x hx => hs _ _ (by omega) (by omega), sumN_const, Nat.mul_one]
    omega
  -- there is no other exception
  have only : ∀ a b, a + 2 ≤ b → b + 2 ≤ a + n → b < n → ¬ (a = 0 ∧ b = 2) → 1 ≤ (a + b + t) % n → (a + b + t) % n ≤ m → h a b = 1 := by
    intro a b y1 y2 y3 y4 y5 y6
    rcases F.red a b y1 y2 y5 y6 with y7 | ⟨y7, y8, v, u', w', y9, y10, y11, y12, y13⟩
    · exact y7
    exfalso
    have hv : 2 ≤ v ∧ v ≤ n := by omega
    -- the class of the exception
    have y14 : ∃ j, j ≤ 2 ∧ 2 * v + d = (a + b + t) % n + 2 + n * j := by
      have x1 := Nat.div_add_mod (a + b + t) n
      generalize (a + b + t) % n = c at *
      generalize (a + b + t) / n = q' at *
      have x2 : ∃ i, i ≤ 1 ∧ 2 * v + d + n * q = c + 2 + n * (q' + i) := by
        rcases y9 with y9 | y9
        · exact ⟨0, by omega, by rw [Nat.add_zero q']; omega⟩
        · exact ⟨1, by omega, by rw [Nat.mul_add]; omega⟩
      obtain ⟨i, _, x3⟩ := x2
      rcases Nat.lt_or_ge (q' + i) q with x4 | x4
      · have := Nat.mul_le_mul_left n x4
        rw [Nat.mul_succ] at this
        omega
      · refine ⟨q' + i - q, ?_, ?_⟩
        · refine Classical.byContradiction fun x5 => ?_
          have := Nat.mul_le_mul_left n (show q + 3 ≤ q' + i by omega)
          rw [Nat.mul_add] at this
          omega
        · rw [Nat.mul_sub]
          have := Nat.mul_le_mul_left n x4
          omega
    generalize (a + b + t) % n = c at *
    have w1 : ∀ z k, v + z + d = 2 + n * k → h v z = 1 := fun z k x1 => by rw [← H.same (y10.trans (cl (v + z) 0 k (by omega) (by omega)).symm)]; exact y12
    have w2 : ∀ z k, v + z + d = m + 1 + 2 + n * k → h v z = 1 := fun z k x1 => by rw [← H.same (y11.trans (cl (v + z) (m + 1) k (by omega) (by omega)).symm)]; exact y13
    obtain ⟨j, x1, x2⟩ := y14
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · have x3 := F.cross 1 v (m + 2 - d) (n + 2 - d - v) (by omega) (by omega) (by omega) (by omega)
        (Or.inr ⟨cl (1 + (m + 2 - d)) (m + 1) 0 (by omega) (by omega), cl (v + (n + 2 - d - v)) 0 1 (by omega) (by omega)⟩)
      have := w1 (n + 2 - d - v) 1 (by omega)
      omega
    · rcases Nat.lt_or_ge (m + 1) v with x3 | x3
      · have x4 := F.cross 1 (n + 2 - d - v) (m + 2 - d) v (by omega) (by omega) (by omega) (by omega)
          (Or.inr ⟨cl (1 + (m + 2 - d)) (m + 1) 0 (by omega) (by omega), cl (n + 2 - d - v + v) 0 1 (by omega) (by omega)⟩)
        have := w1 (n + 2 - d - v) 1 (by omega)
        rw [H.symm (n + 2 - d - v) v] at x4
        omega
      · have x4 := F.cross 1 v (n + 1 - d) (m + 3 + n - d - v) (by omega) (by omega) (by omega) (by omega)
          (Or.inl ⟨cl (1 + (n + 1 - d)) 0 1 (by omega) (by omega), cl (v + (m + 3 + n - d - v)) (m + 1) 1 (by omega) (by omega)⟩)
        have := w2 (m + 3 + n - d - v) 1 (by omega)
        omega
    · have x4 := F.cross v (n + 1) (m + 3 + 2 * n - d - v) (2 * n + 1 - d) (by omega) (by omega) (by omega) (by omega)
        (Or.inr ⟨cl (v + (m + 3 + 2 * n - d - v)) (m + 1) 2 (by omega) (by omega), cl (n + 1 + (2 * n + 1 - d)) 0 3 (by omega) (by omega)⟩)
      have x5 := w2 (m + 3 + 2 * n - d - v) 2 (by omega)
      have x6 : h (n + 1) (2 * n + 1 - d) = 1 := (H.move (a := 1) (b := n + 1 - d) (Or.inr (by omega)) (Or.inr (by omega))).trans hu
      omega
  -- move the edge back
  have z0 : h 0 2 = 0 := by have := H.le 0 2; omega
  have z0' : h' 0 2 = 1 := by have := hs 0 2 (by omega) (by omega); omega
  have key := sharp_of_classes (h := fun a b => if a = 0 ∧ b = 2 then 1 else h a b) (h' := fun a b => if a = 0 ∧ b = 2 then 0 else h' a b) (t := t) (by omega) hn
    (fun a b => by split; exact Nat.le_refl 1; exact H.le _ _) (fun a b => by split; exact Nat.zero_le 1; exact H'.le _ _)
    (fun a b y1 y2 _ => by split; rfl; exact hs a b y1 y2)
    (fun a b y1 y2 y3 y4 => by
      split
      · next y5 => rw [y5.1, y5.2] at y4; omega
      · exact F.blue a b y1 y2 y4)
    (fun a b y1 y2 y3 y4 y5 => by
      split
      · rfl
      · next y6 => exact only a b y1 y2 y3 y6 y4 y5)
    (fun a a' b b' y1 y2 y3 y4 y5 => by
      have y6 := F.cross a a' b b' y1 y2 y3 (by omega) y5
      rw [if_neg (c := a = 0 ∧ b = 2) fun y7 => by rw [y7.1, y7.2] at y5; omega, if_neg (c := a' = 0 ∧ b' = 2) fun y7 => by omega]
      exact y6)
  constructor
  · refine (flip_sharp (by omega) (fun a b y1 y2 => ?_) deg).2 key.1
    unfold tip
    split
    · next y5 => rw [y5.1, y5.2, z0]
    · rfl
  · refine (flip_sharp (f := fun a b => if a = 0 ∧ b = 2 then 0 else h' a b) (by omega) (fun a b y1 y2 => ?_) ?_).1 key.2
    · unfold tip
      split
      · next y5 => rw [y5.1, y5.2, z0']
      · rfl
    · rw [← deg']
      congr 1

/-- All drawings of this shape satisfy the one-page inequality with equality on both pages. -/
theorem Form.sharp : Sharp h n m ∧ Sharp h' n m := by
  rcases Classical.em (∀ a, 1 ≤ (a + (a + 2) + t) % n → (a + (a + 2) + t) % n ≤ m → h a (a + 2) = 1) with h1 | h1
  · refine sharp_of_classes (t := t) (by omega) hn H.le H'.le (fun a b h2 h3 _ => hs a b h2 h3) (fun a b h2 h3 _ => F.blue a b h2 h3) (fun a b h2 h3 h4 h5 h6 => ?_)
      fun a a' b b' h2 h3 h4 h5 => F.cross a a' b b' h2 h3 h4 (by omega)
    rcases F.red a b h2 h3 h5 h6 with h7 | ⟨_, _, v, u, w, h7 | h7, _⟩
    · exact h7
    · rw [← h7.1] at h5 h6 ⊢
      exact h1 a h5 h6
    · have e : (b + (b + 2) + t) % n = (a + b + t) % n := by rw [show b + (b + 2) + t = a + b + t + n by omega, Nat.add_mod_right]
      have h8 := h1 b (by rw [e]; exact h5) (by rw [e]; exact h6)
      rw [h7.1, H.per', H.symm] at h8
      exact h8
  · obtain ⟨a, h2⟩ := Classical.not_forall.1 h1
    have h3 : 1 ≤ (a + (a + 2) + t) % n ∧ (a + (a + 2) + t) % n ≤ m ∧ h a (a + 2) ≠ 1 := by
      refine ⟨Classical.byContradiction fun h3 => h2 fun h4 => absurd h4 h3, Classical.byContradiction fun h3 => h2 fun _ h4 => absurd h4 h3, fun h3 => h2 fun _ _ => h3⟩
    have e : ∀ x y, x + y + (t + 2 * a) = x + a + (y + a) + t := fun x y => by omega
    have F' : Form (fun x y => h (x + a) (y + a)) (fun x y => h' (x + a) (y + a)) n m (t + 2 * a) := by
      refine ⟨fun x y h4 h5 h6 => F.blue _ _ (by omega) (by omega) (by rw [← e]; exact h6), fun x y h4 h5 h6 h7 => ?_, fun x x' y y' h4 h5 h6 h7 h8 => F.cross _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by rw [← e, ← e]; exact h8)⟩
      rw [e] at h6 h7 ⊢
      rcases F.red _ _ (by omega) (by omega) h6 h7 with h8 | ⟨h8, h9, v, u, w, h10, h11, h12, h13, h14⟩
      · exact Or.inl h8
      · have e2 : ∀ f, a + (f + a * (n - 1)) = f + a * n := fun f => by
          obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
          rw [Nat.add_sub_cancel, Nat.mul_succ]; omega
        have e3 : ∀ f, h v (f + a * n) = h v f := fun f => by rw [H.symm, H.mul, H.symm]
        have e4 : ∀ f, f + a * (n - 1) + a = f + a * n := fun f => by rw [Nat.add_comm, e2]
        refine Or.inr ⟨h8, h9, v - a, u + a * (n - 1), w + a * (n - 1), by omega, ?_, ?_, ?_, ?_⟩
        · rw [e, e4, show v - a + a + (u + a * n) + t = v + u + t + a * n by omega, Nat.add_mul_mod_self_right]; exact h11
        · rw [e, e4, show v - a + a + (w + a * n) + t = v + w + t + a * n by omega, Nat.add_mul_mod_self_right]; exact h12
        · show h (v - a + a) _ = 1
          rw [e4, show v - a + a = v by omega, e3]; exact h13
        · show h (v - a + a) _ = 1
          rw [e4, show v - a + a = v by omega, e3]; exact h14
    have h4 := sharp_of_tip hm hn (H.shift a) (H'.shift a) (fun x y h4 h5 => hs _ _ (by omega) (by omega)) F'
      (by rw [e, show 0 + a + (2 + a) + t = a + (a + 2) + t by omega]; exact h3.1) (by rw [e, show 0 + a + (2 + a) + t = a + (a + 2) + t by omega]; exact h3.2.1)
      (by show h (0 + a) (2 + a) ≠ 1; rw [Nat.zero_add, Nat.add_comm]; exact h3.2.2)
    exact ⟨(Sharp.shift H a).1 h4.1, (Sharp.shift H' a).1 h4.2⟩
end
end KPageCrossing

/-! ### TwoPages -/

/-! All drawings of `K_n` on two pages with the least possible number of crossings, for odd `n ≥ 7`. -/
namespace KPageCrossing

theorem onCircle_sharp {g : Nat → Nat → Nat} {n m : Nat} : Sharp (onCircle g n) n m ↔ Sharp g n m := by
  have e : Y (onCircle g n) n = Y g n := funext fun i => onCircle_Y g n i
  rw [sharp_iff, sharp_iff, onCircle_X, e]
/-- an edge on the circle as an edge on the line -/
theorem onCircle_line {n : Nat} (a b : Nat) (h1 : a + 2 ≤ b) (h2 : b + 2 ≤ a + n) : ∃ x y, x + 2 ≤ y ∧ y + 2 ≤ x + n ∧ y < n ∧ ∀ g : Nat → Nat → Nat, onCircle g n a b = g x y := by
  have h0 : 0 < n := by omega
  have h3 := Nat.mod_lt a h0
  have key : ∀ f : Nat → Nat → Nat, Cyc f n → f a b = f (a % n) (a % n + (b - a)) := fun f C => by rw [C.mod, show a + (b - a) = b by omega]
  rcases Nat.lt_or_ge (a % n + (b - a)) n with h4 | h4
  · refine ⟨a % n, a % n + (b - a), by omega, by omega, h4, fun g => ?_⟩
    unfold onCircle
    have e : b % n = a % n + (b - a) := by
      have h5 := Nat.mod_add_mod a n (b - a)
      rw [Nat.mod_eq_of_lt h4, show a + (b - a) = b by omega] at h5
      exact h5.symm
    rw [e, Nat.min_eq_left (by omega), Nat.max_eq_right (by omega), if_pos ⟨by omega, by omega⟩]
  · refine ⟨a % n + (b - a) - n, a % n, by omega, by omega, h3, fun g => ?_⟩
    unfold onCircle
    have e : b % n = a % n + (b - a) - n := by
      have h5 := Nat.mod_add_mod a n (b - a)
      rw [mod_sub h4 (by omega), show a + (b - a) = b by omega] at h5
      exact h5.symm
    rw [e, Nat.min_eq_right (by omega), Nat.max_eq_left (by omega), if_pos ⟨by omega, by omega⟩]

/-- Two pages and an odd number `n = 2 m + 1 ≥ 7` of vertices. A drawing of `K_n` has the least possible number of crossings if and only if it has the following shape for one of the two pages `p` and a rotation `t`,
where `(i + j + t) mod n` is the number of the class of parallel edges that contains the edge between `i` and `j`, and edges between consecutive vertices on the circle are not considered.
* The classes `m + 2, …, 2 m` lie on the other page.
* The classes `1, …, m` lie on `p`, with one possible exception: an edge that cuts off only one vertex `v` can lie on the other page if the edges from `v` in the classes `0` and `m + 1` lie on `p`.
  This is only possible for the classes `2, …, m - 1`.
* An edge of the class `0` and an edge of the class `m + 1` that cross do not both lie on `p`. -/
theorem optimal_drawings_two_pages {n m : Nat} (hm : 3 ≤ m) (hn : n = 2 * m + 1) (D : BookDrawing n 2) (hpos : ∀ i, D.pos i = i.val) :
    IsCrossingNumber n 2 (crossings D) ↔ ∃ (t : Nat) (p : Fin 2),
      (∀ i j, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → m + 2 ≤ (i.val + j.val + t) % n → D.page i j ≠ p) ∧
      (∀ i j, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → 1 ≤ (i.val + j.val + t) % n → (i.val + j.val + t) % n ≤ m → D.page i j = p ∨
        (2 ≤ (i.val + j.val + t) % n ∧ (i.val + j.val + t) % n + 1 ≤ m ∧ ∃ v u w : Fin n,
          (((i.val + 1) % n = v.val ∧ (v.val + 1) % n = j.val) ∨ ((j.val + 1) % n = v.val ∧ (v.val + 1) % n = i.val)) ∧
          (v.val + u.val + t) % n = 0 ∧ (v.val + w.val + t) % n = m + 1 ∧ D.page v u = p ∧ D.page v w = p)) ∧
      (∀ i i' j j', i < i' → i' < j → j < j' →
        (((i.val + j.val + t) % n = 0 ∧ (i'.val + j'.val + t) % n = m + 1) ∨ ((i.val + j.val + t) % n = m + 1 ∧ (i'.val + j'.val + t) % n = 0)) → D.page i j ≠ p ∨ D.page i' j' ≠ p) := by
  have h0 : 0 < n := by omega
  rw [isCrossingNumber_iff (by omega), natural_order h0 D hpos]
  generalize hcol : (fun a b => (D.page ⟨a % n, Nat.mod_lt _ h0⟩ ⟨b % n, Nat.mod_lt _ h0⟩).val) = col
  have hc : ∀ i j : Fin n, col i.val j.val = (D.page i j).val := fun i j => by
    rw [← hcol]
    show (D.page ⟨i.val % n, _⟩ ⟨j.val % n, _⟩).val = _
    congr 2
    · exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
    · exact Fin.ext (Nat.mod_eq_of_lt j.isLt)
  have hlt : ∀ a b, col a b < 2 := fun a b => by rw [← hcol]; exact (D.page _ _).isLt
  rw [optimal_iff (k := 2) (m := m) (by omega) (by omega) (by omega) (size_values (by omega) (by omega) (by omega)) col hlt]
  -- the pages on the circle
  let h : Fin 2 → Nat → Nat → Nat := fun p => onCircle (pg col p.val) n
  have H : ∀ p, Cyc (h p) n := fun p => onCircle_cyc (pg_le col p.val) n
  have two : ∀ p q : Fin 2, p ≠ q → ∀ r : Fin 2, r = p ∨ r = q := by decide
  have other : ∀ p : Fin 2, ∃ q : Fin 2, p ≠ q := by decide
  have sum : ∀ p q : Fin 2, p ≠ q → ∀ x y, pg col p.val x y + pg col q.val x y = 1 := fun p q hpq x y => by
    unfold pg
    have h1 := hlt x y
    rcases two p q hpq ⟨col x y, h1⟩ with h2 | h2
    · have h3 : col x y = p.val := congrArg Fin.val h2
      rw [if_pos h3, if_neg fun h4 => hpq (Fin.ext (h3.symm.trans h4))]
    · have h3 : col x y = q.val := congrArg Fin.val h2
      rw [if_pos h3, if_neg fun h4 => hpq (Fin.ext (h4.symm.trans h3))]
  have hs : ∀ p q : Fin 2, p ≠ q → ∀ a b, a + 2 ≤ b → b + 2 ≤ a + n → h p a b + h q a b = 1 := fun p q hpq a b h1 h2 => by
    obtain ⟨x, y, _, _, _, h3⟩ := onCircle_line a b h1 h2
    show onCircle _ n a b + onCircle _ n a b = 1
    rw [h3, h3]; exact sum p q hpq x y
  have hs' : ∀ p q : Fin 2, p ≠ q → ∀ a b, h p a b + h q a b ≤ 1 := fun p q hpq a b => by
    show onCircle _ n a b + onCircle _ n a b ≤ 1
    unfold onCircle
    split
    · exact Nat.le_of_eq (sum p q hpq _ _)
    · omega
  -- values of the pages
  have val : ∀ (p : Fin 2) (i j : Fin n), i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → (h p i.val j.val = 1 ↔ D.page i j = p) := fun p i j h1 h2 => by
    show onCircle _ n _ _ = 1 ↔ _
    rw [onCircle_eq _ h1 h2 j.isLt]
    unfold pg
    rw [hc]
    by_cases h3 : D.page i j = p
    · rw [if_pos (congrArg Fin.val h3)]; exact ⟨fun _ => h3, fun _ => rfl⟩
    · rw [if_neg fun h4 => h3 (Fin.ext h4)]; exact ⟨fun h4 => by omega, fun h4 => absurd h4 h3⟩
  have val' : ∀ (p : Fin 2) (v u : Fin n), v.val + 2 ≤ u.val ∧ u.val + 2 ≤ v.val + n ∨ u.val + 2 ≤ v.val ∧ v.val + 2 ≤ u.val + n → (h p v.val u.val = 1 ↔ D.page v u = p) := fun p v u h1 => by
    rcases h1 with h1 | h1
    · exact val p v u h1.1 h1.2
    · rw [(H p).symm, D.page_symm]; exact val p u v h1.1 h1.2
  constructor
  · intro hopt
    have S : ∀ p : Fin 2, Sharp (h p) n m := fun p => onCircle_sharp.2 (hopt p.val p.isLt)
    have P := pair_of_sharp (by omega) hn (H 0) (H 1) (hs 0 1 (by decide)) (hs' 0 1 (by decide)) (S 0)
    obtain ⟨t, p, q, hpq, F⟩ : ∃ (t : Nat) (p q : Fin 2), p ≠ q ∧ Form (h p) (h q) n m t := by
      obtain ⟨t, F | F⟩ := P.exists_form hm hn
      · exact ⟨t, 0, 1, by decide, F⟩
      · exact ⟨t, 1, 0, by decide, F⟩
    refine ⟨t, p, ?_, ?_, ?_⟩
    · intro i j h1 h2 h3 h4
      have h5 := F.blue i.val j.val h1 h2 h3
      exact hpq (h4.symm.trans ((val q i j h1 h2).1 h5))
    · intro i j h1 h2 h3 h4
      rcases F.red i.val j.val h1 h2 h3 h4 with h5 | ⟨h5, h6, v, u, w, h7, h8, h9, h10, h11⟩
      · exact Or.inl ((val p i j h1 h2).1 h5)
      · have md : ∀ x, (v % n + x % n + t) % n = (v + x + t) % n := fun x => by rw [Nat.add_assoc, Nat.mod_add_mod, Nat.add_left_comm, Nat.mod_add_mod, show x + (v + t) = v + x + t by omega]
        have one : ∀ x, h p v x = 1 → D.page ⟨v % n, Nat.mod_lt _ h0⟩ ⟨x % n, Nat.mod_lt _ h0⟩ = p := fun x hx => by
          have hx' : onCircle (pg col p.val) n v x = 1 := hx
          unfold onCircle at hx'
          split at hx'
          · unfold pg at hx'
            split at hx'
            · next h12 =>
              rcases Nat.le_total (v % n) (x % n) with h13 | h13
              · rw [Nat.min_eq_left h13, Nat.max_eq_right h13] at h12
                exact Fin.ext ((hc ⟨v % n, Nat.mod_lt _ h0⟩ ⟨x % n, Nat.mod_lt _ h0⟩).symm.trans h12)
              · rw [Nat.min_eq_right h13, Nat.max_eq_left h13] at h12
                rw [D.page_symm]
                exact Fin.ext ((hc ⟨x % n, Nat.mod_lt _ h0⟩ ⟨v % n, Nat.mod_lt _ h0⟩).symm.trans h12)
            · omega
          · omega
        refine Or.inr ⟨h5, h6, ⟨v % n, Nat.mod_lt _ h0⟩, ⟨u % n, Nat.mod_lt _ h0⟩, ⟨w % n, Nat.mod_lt _ h0⟩, ?_, (md u).trans h8, (md w).trans h9, one u h10, one w h11⟩
        have hj := j.isLt
        have hi := i.isLt
        rcases h7 with h7 | h7
        · left
          constructor
          · show (i.val + 1) % n = v % n
            rw [h7.2]
          · show (v % n + 1) % n = j.val
            rw [Nat.mod_add_mod, show v + 1 = j.val by omega, Nat.mod_eq_of_lt hj]
        · right
          constructor
          · show (j.val + 1) % n = v % n
            rw [h7.2]
          · show (v % n + 1) % n = i.val
            rw [Nat.mod_add_mod, show v + 1 = i.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · intro i i' j j' h1 h2 h3 h4
      have h1' : i.val < i'.val := h1
      have h2' : i'.val < j.val := h2
      have h3' : j.val < j'.val := h3
      have hj' := j'.isLt
      rcases F.cross i.val i'.val j.val j'.val h1 h2 h3 (by omega) h4 with h5 | h5
      · exact Or.inl fun h6 => by rw [(val p i j (by omega) (by omega)).2 h6] at h5; omega
      · exact Or.inr fun h6 => by rw [(val p i' j' (by omega) (by omega)).2 h6] at h5; omega
  · rintro ⟨t, p, b1, b2, b3⟩
    obtain ⟨q, hpq⟩ := other p
    have F : Form (h p) (h q) n m t := by
      refine Form.of_lt (H p) (H q) (fun a b h1 h2 h3 h4 => ?_) (fun a b h1 h2 h3 h4 h5 => ?_) fun a a' b b' h1 h2 h3 h4 h5 => ?_
      · refine (val q ⟨a, by omega⟩ ⟨b, h1⟩ h2 h3).2 ?_
        rcases two p q hpq (D.page ⟨a, by omega⟩ ⟨b, h1⟩) with h5 | h5
        · exact absurd h5 (b1 _ _ h2 h3 h4)
        · exact h5
      · rcases b2 ⟨a, by omega⟩ ⟨b, h1⟩ h2 h3 h4 h5 with h6 | ⟨h6, h7, v, u, w, h8, h9, h10, h11, h12⟩
        · exact Or.inl ((val p ⟨a, by omega⟩ ⟨b, h1⟩ h2 h3).2 h6)
        · have h6 : 2 ≤ (a + b + t) % n := h6
          have h7 : (a + b + t) % n + 1 ≤ m := h7
          have h8 : ((a + 1) % n = v.val ∧ (v.val + 1) % n = b) ∨ ((b + 1) % n = v.val ∧ (v.val + 1) % n = a) := h8
          have hv := v.isLt
          -- the vertex `v` as a natural number between `1` and `n`
          have h13 : ∃ z, ((a + 2 = b ∧ z = a + 1) ∨ (b + 2 = a + n ∧ z = b + 1)) ∧ (z = v.val ∨ z = v.val + n) := by
            rcases h8 with h8 | h8
            · have e1 := h8.1
              have e2 := h8.2
              rw [Nat.mod_eq_of_lt (by omega)] at e1
              rw [← e1] at e2
              rcases (by omega : a + 1 + 1 < n ∨ a + 1 + 1 = n) with h14 | h14
              · rw [Nat.mod_eq_of_lt h14] at e2; exact ⟨a + 1, Or.inl ⟨by omega, rfl⟩, Or.inl e1⟩
              · omega
            · have e1 := h8.1
              have e2 := h8.2
              rcases (by omega : b + 1 < n ∨ b + 1 = n) with h14 | h14
              · rw [Nat.mod_eq_of_lt h14] at e1
                rw [← e1] at e2
                rcases (by omega : b + 1 + 1 < n ∨ b + 1 + 1 = n) with h15 | h15
                · rw [Nat.mod_eq_of_lt h15] at e2; omega
                · rw [h15, Nat.mod_self] at e2; exact ⟨b + 1, Or.inr ⟨by omega, rfl⟩, Or.inl e1⟩
              · rw [h14, Nat.mod_self] at e1
                rw [← e1, Nat.mod_eq_of_lt (by omega)] at e2
                exact ⟨b + 1, Or.inr ⟨by omega, rfl⟩, Or.inr (by omega)⟩
          obtain ⟨z, h14, h15⟩ := h13
          have e3 : ∀ x, (z + x + t) % n = (v.val + x + t) % n := fun x => by
            rcases h15 with h15 | h15
            · rw [h15]
            · rw [h15, show v.val + n + x + t = v.val + x + t + n by omega, Nat.add_mod_right]
          have e4 : (v.val + v.val + t) % n = (a + b + t) % n := by
            rcases (by omega : v.val + v.val + t = a + b + t ∨ v.val + v.val + t = a + b + t + n ∨ v.val + v.val + t + n = a + b + t) with h16 | h16 | h16
            · rw [h16]
            · rw [h16, Nat.add_mod_right]
            · rw [← h16, Nat.add_mod_right]
          -- the edges from `v` in the two divided classes are diagonals
          have dia : ∀ x : Fin n, (v.val + x.val + t) % n = 0 ∨ (v.val + x.val + t) % n = m + 1 → D.page v x = p → h p z x.val = 1 := by
            intro x h16 h17
            have hx := x.isLt
            have e5 : h p z x.val = h p v.val x.val := by
              rcases h15 with h15 | h15
              · rw [h15]
              · rw [h15, (H p).per]
            rw [e5]
            refine (val' p v x ?_).2 h17
            refine Classical.byContradiction fun h18 => ?_
            have e6 : ∀ y r, y % n = r → (y + 1) % n = (r + 1) % n := fun y r hy => by rw [← hy, Nat.mod_add_mod]
            rcases (by omega : x.val = v.val ∨ (x.val = v.val + 1 ∨ x.val + n = v.val + 1) ∨ (x.val + 1 = v.val ∨ x.val + 1 = v.val + n)) with h19 | h19 | h19
            · rw [h19, e4] at h16; omega
            · have h20 := e6 _ _ e4
              rw [Nat.mod_eq_of_lt (show (a + b + t) % n + 1 < n by omega)] at h20
              have h21 : (v.val + x.val + t) % n = (v.val + v.val + t + 1) % n := by
                rcases h19 with h19 | h19
                · rw [h19]; congr 1; omega
                · rw [show v.val + v.val + t + 1 = v.val + x.val + t + n by omega, Nat.add_mod_right]
              omega
            · have h21 : (v.val + x.val + t + 1) % n = (a + b + t) % n := by
                rw [← e4]
                rcases h19 with h19 | h19
                · congr 1; omega
                · rw [show v.val + x.val + t + 1 = v.val + v.val + t + n by omega, Nat.add_mod_right]
              rcases h16 with h16 | h16
              · have h20 := e6 _ _ h16
                rw [Nat.mod_eq_of_lt (show 0 + 1 < n by omega)] at h20; omega
              · have h20 := e6 _ _ h16
                rw [Nat.mod_eq_of_lt (show m + 1 + 1 < n by omega)] at h20; omega
          exact Or.inr ⟨h6, h7, z, u.val, w.val, h14, (e3 _).trans h9, (e3 _).trans h10, dia u (Or.inl h9) h11, dia w (Or.inr h10) h12⟩
      · have le : ∀ x y, h p x y ≤ 1 := (H p).le
        rcases b3 ⟨a, by omega⟩ ⟨a', by omega⟩ ⟨b, by omega⟩ ⟨b', h1⟩ h2 h3 h4 h5 with h6 | h6
        · left
          have h7 := le a b
          refine Classical.byContradiction fun h8 => h6 ((val p ⟨a, by omega⟩ ⟨b, by omega⟩ (by show a + 2 ≤ b; omega) (by show b + 2 ≤ a + n; omega)).1 (by show h p a b = 1; omega))
        · right
          have h7 := le a' b'
          refine Classical.byContradiction fun h8 => h6 ((val p ⟨a', by omega⟩ ⟨b', h1⟩ (by show a' + 2 ≤ b'; omega) (by show b' + 2 ≤ a' + n; omega)).1 (by show h p a' b' = 1; omega))
    have S := F.sharp hm hn (H p) (H q) (hs p q hpq)
    intro r hr
    rcases two p q hpq ⟨r, hr⟩ with h1 | h1
    · have := onCircle_sharp.1 S.1
      rw [← h1] at this
      exact this
    · have := onCircle_sharp.1 S.2
      rw [← h1] at this
      exact this
end KPageCrossing

/-! ### Level -/

/-! Two pages and `n = 2 m + 1` vertices: every edge is determined by its class and its level, that is, the number of vertices that it cuts off. -/
namespace KPageCrossing

/-- the number of vertices on the smaller side of the edge between `i` and `j` -/
def level (n i j : Nat) : Nat := min (max i j - min i j) (n - (max i j - min i j)) - 1
theorem level_symm (n i j : Nat) : level n i j = level n j i := by unfold level; rw [Nat.max_comm, Nat.min_comm i j]
theorem level_cases (n : Nat) {i j : Nat} (h : i < j) : (2 * (j - i) ≤ n ∧ level n i j = j - i - 1) ∨ (n < 2 * (j - i) ∧ level n i j = n - (j - i) - 1) := by
  unfold level
  rw [Nat.max_eq_right (Nat.le_of_lt h), Nat.min_eq_left (Nat.le_of_lt h)]
  rcases Nat.le_total (j - i) (n - (j - i)) with h1 | h1
  · rw [Nat.min_eq_left h1]; omega
  · rw [Nat.min_eq_right h1]; omega
theorem level_cases' (n v u : Nat) : (v < u ∧ ((2 * (u - v) ≤ n ∧ level n v u = u - v - 1) ∨ (n < 2 * (u - v) ∧ level n v u = n - (u - v) - 1))) ∨ v = u ∨
    (u < v ∧ ((2 * (v - u) ≤ n ∧ level n v u = v - u - 1) ∨ (n < 2 * (v - u) ∧ level n v u = n - (v - u) - 1))) := by
  rcases (by omega : v < u ∨ v = u ∨ u < v) with h | h | h
  · exact Or.inl ⟨h, level_cases n h⟩
  · exact Or.inr (Or.inl h)
  · rw [level_symm]; exact Or.inr (Or.inr ⟨h, level_cases n h⟩)

/-- two numbers with given remainders -/
theorem diff_cases {X Y a b n : Nat} (h0 : 0 < n) (ha : X % n = a) (hb : Y % n = b) (h1 : X < Y + 2 * n) (h2 : Y < X + 2 * n) :
    X + b = Y + a ∨ X + b + n = Y + a ∨ X + b = Y + a + n ∨ X + b + 2 * n = Y + a ∨ X + b = Y + a + 2 * n := by
  have x1 := Nat.div_add_mod X n
  have x2 := Nat.div_add_mod Y n
  have x3 := Nat.mod_lt X h0
  have x4 := Nat.mod_lt Y h0
  rw [ha] at x1 x3
  rw [hb] at x2 x4
  generalize X / n = q at *
  generalize Y / n = q' at *
  have big : ∀ k, 3 ≤ k → 3 * n ≤ n * k := fun k hk => by rw [Nat.mul_comm 3 n]; exact Nat.mul_le_mul_left n hk
  rcases Nat.le_total q q' with h3 | h3
  · obtain ⟨k, rfl⟩ : ∃ k, q' = q + k := ⟨q' - q, by omega⟩
    rw [Nat.mul_add] at x2
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | rfl | h4
    · omega
    · omega
    · omega
    · have := big k h4; omega
  · obtain ⟨k, rfl⟩ : ∃ k, q = q' + k := ⟨q - q', by omega⟩
    rw [Nat.mul_add] at x1
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | rfl | h4
    · omega
    · omega
    · omega
    · have := big k h4; omega

section
variable {n m t : Nat} (hn : n = 2 * m + 1)
include hn
/-- An edge is determined by its class and its level. -/
theorem edge_unique {i j i' j' : Nat} (h1 : i + 2 ≤ j) (h2 : j + 2 ≤ i + n) (h3 : j < n) (h1' : i' + 2 ≤ j') (h2' : j' + 2 ≤ i' + n) (h3' : j' < n)
    (h4 : (i + j + t) % n = (i' + j' + t) % n) (h5 : level n i j = level n i' j') : i = i' ∧ j = j' := by
  have h6 := diff_cases (X := i + j + t) (Y := i' + j' + t) (by omega) h4 rfl (by omega) (by omega)
  have h7 := level_cases n (show i < j by omega)
  have h8 := level_cases n (show i' < j' by omega)
  omega
/-- There is an edge for every class and every level. -/
theorem edge_exists (t : Nat) {r l : Nat} (hr : r < n) (h1 : 1 ≤ l) (h2 : l + 1 ≤ m) : ∃ i j, i + 2 ≤ j ∧ j + 2 ≤ i + n ∧ j < n ∧ (i + j + t) % n = r ∧ level n i j = l := by
  have h0 : 0 < n := by omega
  -- the first vertex
  let N := r + (l + 1 + t) * (n - 1)
  let x := (N * (m + 1)) % n
  have hx : x < n := Nat.mod_lt _ h0
  have e1 : (x + (x + (l + 1)) + t) % n = r := by
    have x1 := Nat.div_add_mod (N * (m + 1)) n
    generalize hq : N * (m + 1) / n = q at x1
    have x1 : n * q + x = N * (m + 1) := x1
    have x2 : (l + 1 + t) * (n - 1) + (l + 1 + t) = n * (l + 1 + t) := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.succ_mul, Nat.mul_comm]
    have x3 : ∀ N : Nat, 2 * (N * (m + 1)) = n * N + N := fun N => by rw [hn]; grind
    have x3 := x3 N
    have x4 : x + (x + (l + 1)) + t + n * (2 * q) = r + n * (N + (l + 1 + t)) := by
      rw [Nat.mul_add, ← x2, Nat.mul_left_comm]
      have : N = r + (l + 1 + t) * (n - 1) := rfl
      omega
    rw [← Nat.add_mul_mod_self_left _ n (2 * q), x4, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  rcases Nat.lt_or_ge (x + (l + 1)) n with h3 | h3
  · refine ⟨x, x + (l + 1), by omega, by omega, h3, e1, ?_⟩
    have h4 := level_cases n (show x < x + (l + 1) by omega)
    omega
  · refine ⟨x + (l + 1) - n, x, by omega, by omega, hx, ?_, ?_⟩
    · rw [← Nat.add_mod_right, show x + (l + 1) - n + x + t + n = x + (x + (l + 1)) + t by omega]; exact e1
    · have h4 := level_cases n (show x + (l + 1) - n < x by omega)
      omega
theorem level_bounds {i j : Nat} (h1 : i + 2 ≤ j) (h2 : j + 2 ≤ i + n) : 1 ≤ level n i j ∧ level n i j + 1 ≤ m := by
  have h4 := level_cases n (show i < j by omega)
  omega

/-- Crossing edges in the classes `0` and `m + 1` -/
theorem cross_level {a a' b b' : Nat} (h1 : a < a') (h2 : a' < b) (h3 : b < b') (h4 : b' < n)
    (h5 : ((a + b + t) % n = 0 ∧ (a' + b' + t) % n = m + 1) ∨ ((a + b + t) % n = m + 1 ∧ (a' + b' + t) % n = 0)) : m ≤ level n a b + level n a' b' := by
  have x1 := level_cases n (show a < b by omega)
  have x2 := level_cases n (show a' < b' by omega)
  rcases h5 with h5 | h5
  · have h6 := diff_cases (by omega) h5.1 h5.2 (by omega) (by omega)
    omega
  · have h6 := diff_cases (by omega) h5.1 h5.2 (by omega) (by omega)
    omega
/-- Two edges in the classes `0` and `m + 1` cross if the sum of their levels is at least `m`. -/
theorem level_cross {x y x' y' : Nat} (h1 : x + 2 ≤ y) (h2 : y + 2 ≤ x + n) (h3 : y < n) (h1' : x' + 2 ≤ y') (h2' : y' + 2 ≤ x' + n) (h3' : y' < n)
    (h5 : (x + y + t) % n = 0) (h5' : (x' + y' + t) % n = m + 1) (h6 : m ≤ level n x y + level n x' y') : (x < x' ∧ x' < y ∧ y < y') ∨ (x' < x ∧ x < y' ∧ y' < y) := by
  have x1 := level_cases n (show x < y by omega)
  have x2 := level_cases n (show x' < y' by omega)
  have h7 := diff_cases (by omega) h5 h5' (by omega) (by omega)
  omega
/-- the levels of the two edges at an exception -/
theorem level_exception {v u r : Nat} (hv : v < n) (hu : u < n) (h1 : 2 ≤ r) (h2 : r + 1 ≤ m) (h3 : (v + v + t) % n = r) :
    ((v + u + t) % n = 0 → level n v u = r - 1) ∧ ((v + u + t) % n = m + 1 → level n v u = m - r) := by
  have x1 := level_cases' n v u
  constructor
  · intro h4
    have h7 := diff_cases (by omega) h3 h4 (by omega) (by omega)
    omega
  · intro h4
    have h7 := diff_cases (by omega) h3 h4 (by omega) (by omega)
    omega
end
end KPageCrossing

/-! ### Codes -/

/-! Two pages and `n = 2 m + 1` vertices: a list of drawings with the least possible number of crossings. No two of them agree, not even after an exchange of the pages. -/
namespace KPageCrossing

/-- A code for a drawing, for a given rotation. On the first page lie the edges of the class `0` whose levels are given by the binary digits of `A`, all classes `1, …, m`, except possibly the edge of the class `E`
that cuts off one vertex, and the edges of the class `m + 1` whose levels are given by the binary digits of `B`. -/
structure Code where
  A : Nat
  B : Nat
  E : Nat

/-- the edge with the class `r` and the level `l` lies on the first page -/
def Code.first (m : Nat) (k : Code) (r l : Nat) : Bool :=
  if r = 0 then k.A.testBit (l - 1) else if r ≤ m then !decide (l = 1 ∧ r = k.E) else if r = m + 1 then k.B.testBit (l - 1) else false

section
variable {m : Nat} (k : Code) (l : Nat)
theorem Code.first_zero : k.first m 0 l = k.A.testBit (l - 1) := if_pos rfl
theorem Code.first_mid {r : Nat} (h1 : 1 ≤ r) (h2 : r ≤ m) : k.first m r l = !decide (l = 1 ∧ r = k.E) := (if_neg (by omega)).trans (if_pos h2)
theorem Code.first_last : k.first m (m + 1) l = k.B.testBit (l - 1) := (if_neg (by omega)).trans ((if_neg (by omega)).trans (if_pos rfl))
theorem Code.first_big {r : Nat} (h1 : m + 2 ≤ r) : k.first m r l = false := (if_neg (by omega)).trans ((if_neg (by omega)).trans (if_neg (by omega)))
theorem Code.first_true {r : Nat} (h1 : 1 ≤ r) (h2 : r ≤ m) (h3 : ¬ (l = 1 ∧ r = k.E)) : k.first m r l = true := by rw [k.first_mid l h1 h2, decide_eq_false h3]; rfl
end

/-- the drawing with a given code and rotation -/
def draw (n m t : Nat) (k : Code) : BookDrawing n 2 where
  pos i := i.val
  pos_inj _ _ h := Fin.ext h
  page i j := if k.first m ((i.val + j.val + t) % n) (level n i.val j.val) = true then 0 else 1
  page_symm i j := by rw [Nat.add_comm i.val j.val, level_symm]

theorem draw_page {n m t : Nat} {k : Code} (i j : Fin n) : (draw n m t k).page i j = 0 ↔ k.first m ((i.val + j.val + t) % n) (level n i.val j.val) = true := by
  show (if _ then (0 : Fin 2) else 1) = 0 ↔ _
  split
  · next h => exact ⟨fun _ => h, fun _ => rfl⟩
  · next h => exact ⟨fun h' => absurd h' (by decide), fun h' => absurd h' h⟩

/-! ## Binary digits -/
theorem bit_lt {x k j : Nat} (h1 : x < 2 ^ k) (h2 : x.testBit j = true) : j < k := by
  refine Classical.byContradiction fun h3 => ?_
  have h4 := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (show k ≤ j by omega)))
  rw [h4] at h2; exact absurd h2 (by decide)
theorem top_bit {x k : Nat} (h1 : 2 ^ k ≤ x) (h2 : x < 2 ^ (k + 1)) : x.testBit k = true := by
  obtain ⟨i, h3, h4⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow h1
  have h5 := bit_lt h2 h4
  rw [show k = i by omega]; exact h4

/-- the codes that we use -/
def Good (m : Nat) (k : Code) : Prop :=
  (k.A = 0 ∧ k.E = 0 ∧ k.B + 1 < 2 ^ (m - 1)) ∨
  ∃ L, 1 ≤ L ∧ L + 2 ≤ m ∧ 2 ^ (L - 1) ≤ k.B ∧ k.B < 2 ^ L ∧ ((1 ≤ k.A ∧ k.A < 2 ^ (m - 1 - L) ∧ k.E = 0) ∨ (2 ^ (m - 2 - L) ≤ k.A ∧ k.A < 2 ^ (m - 1 - L) ∧ k.E = m - L))

namespace Good
variable {m : Nat} {k : Code} (G : Good m k)
include G
theorem levels {i j : Nat} (h1 : k.A.testBit i = true) (h2 : k.B.testBit j = true) : i + j + 3 ≤ m := by
  rcases G with ⟨h3, _⟩ | ⟨L, h3, h4, _, h5, h6⟩
  · rw [h3, Nat.zero_testBit] at h1; exact absurd h1 (by decide)
  · have h7 := bit_lt h5 h2
    have h8 : k.A < 2 ^ (m - 1 - L) := by rcases h6 with h6 | h6; exact h6.2.1; exact h6.2.1
    have h9 := bit_lt h8 h1
    omega
theorem exception (h : k.E ≠ 0) : 2 ≤ k.E ∧ k.E + 1 ≤ m ∧ k.A.testBit (k.E - 2) = true ∧ k.B.testBit (m - k.E - 1) = true := by
  rcases G with ⟨_, h1, _⟩ | ⟨L, h1, h2, h3, h4, ⟨_, _, h5⟩ | ⟨h5, h6, h7⟩⟩
  · exact absurd h1 h
  · exact absurd h5 h
  · rw [h7]
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [show m - L - 2 = m - 2 - L by omega]
      exact top_bit h5 (by rw [show m - 2 - L + 1 = m - 1 - L by omega]; exact h6)
    · rw [show m - (m - L) - 1 = L - 1 by omega]
      exact top_bit h3 (by rw [show L - 1 + 1 = L by omega]; exact h4)
theorem A_top (hm : 3 ≤ m) : k.A.testBit (m - 2) = false := by
  rcases Bool.eq_false_or_eq_true (k.A.testBit (m - 2)) with h1 | h1
  · rcases G with ⟨h2, _⟩ | ⟨L, h2, h3, _, _, h4⟩
    · rw [h2, Nat.zero_testBit] at h1; exact absurd h1 (by decide)
    · have h5 : k.A < 2 ^ (m - 1 - L) := by rcases h4 with h4 | h4; exact h4.2.1; exact h4.2.1
      have := bit_lt h5 h1
      omega
  · exact h1
theorem B_not_full : ¬ ∀ i, i + 2 ≤ m → k.B.testBit i = true := by
  intro h1
  rcases G with ⟨_, _, h2⟩ | ⟨L, h2, h3, _, h4, _⟩
  · have h3 : 2 ^ (m - 1) - 1 ≤ k.B := Nat.le_of_testBit fun i hi => by
      rw [Nat.testBit_two_pow_sub_one] at hi
      exact h1 i (by have := of_decide_eq_true hi; omega)
    omega
  · have := bit_lt h4 (h1 L h3); omega
theorem B_zero (h : k.B = 0) : k.A = 0 ∧ k.E = 0 := by
  rcases G with ⟨h1, h2, _⟩ | ⟨L, _, _, h1, _⟩
  · exact ⟨h1, h2⟩
  · have := Nat.two_pow_pos (L - 1); omega
theorem A_zero (h : k.A = 0) : k.E = 0 := by
  rcases G with ⟨_, h2, _⟩ | ⟨L, _, _, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩
  · exact h2
  · omega
  · have := Nat.two_pow_pos (m - 2 - L); omega
theorem bounds : k.A < 2 ^ (m - 1) ∧ k.B < 2 ^ (m - 1) := by
  rcases G with ⟨h1, _, h2⟩ | ⟨L, h1, h2, _, h3, h4⟩
  · have := Nat.two_pow_pos (m - 1); omega
  · have h5 : k.A < 2 ^ (m - 1 - L) := by rcases h4 with h4 | h4; exact h4.2.1; exact h4.2.1
    exact ⟨Nat.lt_of_lt_of_le h5 (Nat.pow_le_pow_right (by omega) (by omega)), Nat.lt_of_lt_of_le h3 (Nat.pow_le_pow_right (by omega) (by omega))⟩
end Good

section
variable {n m : Nat} (hm : 3 ≤ m) (hn : n = 2 * m + 1)
include hm hn
/-- All these drawings have the least possible number of crossings. -/
theorem draw_optimal (t : Nat) {k : Code} (G : Good m k) : IsCrossingNumber n 2 (crossings (draw n m t k)) := by
  have h0 : 0 < n := by omega
  refine (optimal_drawings_two_pages hm hn (draw n m t k) fun _ => rfl).2 ⟨t, 0, fun i j h1 h2 h3 h4 => ?_, fun i j h1 h2 h3 h4 => ?_, fun i i' j j' h1 h2 h3 h4 => ?_⟩
  · rw [draw_page, k.first_big _ h3] at h4; exact absurd h4 (by decide)
  · rcases Classical.em (level n i.val j.val = 1 ∧ (i.val + j.val + t) % n = k.E) with h5 | h5
    · right
      obtain ⟨x1, x2, x3, x4⟩ := G.exception (by omega)
      rw [← h5.2] at x1 x2 x3 x4
      have x5 := level_cases n (show i.val < j.val by omega)
      have hj := j.isLt
      -- the vertex between `i` and `j`
      obtain ⟨v, hv, x6, x7⟩ : ∃ v, v < n ∧ (((i.val + 1) % n = v ∧ (v + 1) % n = j.val) ∨ ((j.val + 1) % n = v ∧ (v + 1) % n = i.val)) ∧ (v + v + t) % n = (i.val + j.val + t) % n := by
        rcases (by omega : i.val + 2 = j.val ∨ (j.val + 2 = i.val + n ∧ i.val = 0) ∨ (j.val + 2 = i.val + n ∧ i.val = 1)) with x6 | x6 | x6
        · refine ⟨i.val + 1, by omega, Or.inl ⟨Nat.mod_eq_of_lt (by omega), ?_⟩, by rw [show i.val + 1 + (i.val + 1) + t = i.val + j.val + t by omega]⟩
          rw [show i.val + 1 + 1 = j.val by omega]; exact Nat.mod_eq_of_lt hj
        · refine ⟨j.val + 1, by omega, Or.inr ⟨Nat.mod_eq_of_lt (by omega), ?_⟩, by rw [show j.val + 1 + (j.val + 1) + t = i.val + j.val + t + n by omega, Nat.add_mod_right]⟩
          rw [show j.val + 1 + 1 = n by omega, Nat.mod_self]; exact x6.2.symm
        · refine ⟨0, h0, Or.inr ⟨by rw [show j.val + 1 = n by omega]; exact Nat.mod_self n, ?_⟩, by rw [show i.val + j.val + t = 0 + 0 + t + n by omega, Nat.add_mod_right]⟩
          rw [Nat.mod_eq_of_lt (by omega)]; exact x6.2.symm
      generalize hr : (i.val + j.val + t) % n = r at *
      have x8 := Nat.div_add_mod (v + v + t) n
      rw [x7] at x8
      have x9 : ∀ c, c < n → c + n - r < 2 * n → (v + (v + (c + n - r)) % n + t) % n = c := by
        intro c hc _
        rw [Nat.add_right_comm, Nat.add_mod_mod, show v + t + (v + (c + n - r)) = c + n * ((v + v + t) / n + 1) by rw [Nat.mul_succ]; omega, Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt hc
      have y1 := x9 0 h0 (by omega)
      have y2 := x9 (m + 1) (by omega) (by omega)
      refine ⟨x1, x2, ⟨v, hv⟩, ⟨_, Nat.mod_lt (v + (0 + n - r)) h0⟩, ⟨_, Nat.mod_lt (v + (m + 1 + n - r)) h0⟩, x6, y1, y2, ?_, ?_⟩
      · rw [draw_page]
        show k.first m ((v + (v + (0 + n - r)) % n + t) % n) (level n v ((v + (0 + n - r)) % n)) = true
        rw [(level_exception hn hv (Nat.mod_lt _ h0) x1 x2 x7).1 y1, y1, k.first_zero, show r - 1 - 1 = r - 2 by omega]; exact x3
      · rw [draw_page]
        show k.first m ((v + (v + (m + 1 + n - r)) % n + t) % n) (level n v ((v + (m + 1 + n - r)) % n)) = true
        rw [(level_exception hn hv (Nat.mod_lt _ h0) x1 x2 x7).2 y2, y2, k.first_last]; exact x4
    · left
      rw [draw_page]
      exact k.first_true _ h3 h4 h5
  · refine Classical.byContradiction fun h5 => ?_
    have h6 : (draw n m t k).page i j = 0 := Classical.byContradiction fun h7 => h5 (Or.inl h7)
    have h7 : (draw n m t k).page i' j' = 0 := Classical.byContradiction fun h7 => h5 (Or.inr h7)
    rw [draw_page] at h6 h7
    have h8 := cross_level hn h1 h2 h3 j'.isLt h4
    rcases h4 with h4 | h4
    · rw [h4.1, k.first_zero] at h6
      rw [h4.2, k.first_last] at h7
      have := G.levels h6 h7
      omega
    · rw [h4.1, k.first_last] at h6
      rw [h4.2, k.first_zero] at h7
      have := G.levels h7 h6
      omega

/-- Two different codes or rotations give two different drawings, even if the pages are exchanged. -/
theorem draw_inj {t t' : Nat} (ht : t < n) (ht' : t' < n) {k k' : Code} (G : Good m k) (G' : Good m k')
    (h : (∀ i j : Fin n, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → (draw n m t k).page i j = (draw n m t' k').page i j) ∨
      (∀ i j : Fin n, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → (draw n m t k).page i j ≠ (draw n m t' k').page i j)) : t = t' ∧ k = k' := by
  have h0 : 0 < n := by omega
  -- the difference of the rotations
  obtain ⟨d, hd, hd'⟩ : ∃ d, d < n ∧ ∀ x, (x + t') % n = ((x + t) % n + d) % n := by
    refine ⟨(t' + n - t) % n, Nat.mod_lt _ h0, fun x => ?_⟩
    rw [← Nat.add_mod, show x + t + (t' + n - t) = x + t' + n by omega, Nat.add_mod_right]
  have key : (∀ r l, r < n → 1 ≤ l → l + 1 ≤ m → k.first m r l = k'.first m ((r + d) % n) l) ∨ (∀ r l, r < n → 1 ≤ l → l + 1 ≤ m → k.first m r l = !k'.first m ((r + d) % n) l) := by
    rcases h with h | h
    · left
      intro r l h1 h2 h3
      obtain ⟨i, j, h4, h5, h6, h7, h8⟩ := edge_exists hn t h1 h2 h3
      have h9 := h ⟨i, by omega⟩ ⟨j, h6⟩ h4 h5
      have e1 := draw_page (m := m) (t := t) (k := k) ⟨i, by omega⟩ ⟨j, h6⟩
      have e2 := draw_page (m := m) (t := t') (k := k') ⟨i, by omega⟩ ⟨j, h6⟩
      rw [← h9] at e2
      have e3 : k.first m ((i + j + t) % n) (level n i j) = true ↔ k'.first m ((i + j + t') % n) (level n i j) = true := e1.symm.trans e2
      rw [hd' (i + j), h7, h8] at e3
      exact Bool.eq_iff_iff.2 e3
    · right
      intro r l h1 h2 h3
      obtain ⟨i, j, h4, h5, h6, h7, h8⟩ := edge_exists hn t h1 h2 h3
      have h9 := h ⟨i, by omega⟩ ⟨j, h6⟩ h4 h5
      have two : ∀ x y : Fin 2, x ≠ y → (x = 0 ↔ ¬ y = 0) := by decide
      have e1 := draw_page (m := m) (t := t) (k := k) ⟨i, by omega⟩ ⟨j, h6⟩
      have e2 := draw_page (m := m) (t := t') (k := k') ⟨i, by omega⟩ ⟨j, h6⟩
      rw [two _ _ h9, e2] at e1
      have e3 : ¬ k'.first m ((i + j + t') % n) (level n i j) = true ↔ k.first m ((i + j + t) % n) (level n i j) = true := e1
      rw [hd' (i + j), h7, h8] at e3
      rcases Bool.eq_false_or_eq_true (k'.first m ((r + d) % n) l) with h10 | h10
      · rw [h10] at e3 ⊢
        exact Bool.eq_false_iff.2 fun h11 => e3.2 h11 rfl
      · rw [h10] at e3 ⊢
        exact e3.1 (by decide)
  have md : ∀ r c, r + d = c ∨ r + d = c + n → c < n → (r + d) % n = c := by
    intro r c h1 h2
    rcases h1 with h1 | h1
    · rw [h1]; exact Nat.mod_eq_of_lt h2
    · rw [h1, Nat.add_mod_right]; exact Nat.mod_eq_of_lt h2
  -- the edges between opposite vertices
  have a0 : k.first m 0 (m - 1) = false := by rw [k.first_zero]; exact G.A_top hm
  have a1 : k.first m 1 (m - 1) = true := k.first_true _ (by omega) (by omega) (by omega)
  have a0' : k'.first m 0 (m - 1) = false := by rw [k'.first_zero]; exact G'.A_top hm
  have a1' : ∀ r, 1 ≤ r → r ≤ m → k'.first m r (m - 1) = true := fun r h1 h2 => k'.first_true _ h1 h2 (by omega)
  have a2' : ∀ r, m + 2 ≤ r → k'.first m r (m - 1) = false := fun r h1 => k'.first_big _ h1
  have E1 : ∀ {k : Code}, Good m k → k.E ≠ 1 ∧ k.E ≠ m := fun {k} G => by
    rcases Nat.eq_zero_or_pos k.E with h1 | h1
    · omega
    · have := G.exception (by omega); omega
  have ext : ∀ {x y : Nat}, x < 2 ^ (m - 1) → y < 2 ^ (m - 1) → (∀ l, 1 ≤ l → l + 1 ≤ m → x.testBit (l - 1) = y.testBit (l - 1)) → x = y := by
    intro x y h1 h2 h3
    refine Nat.eq_of_testBit_eq fun i => ?_
    rcases Nat.lt_or_ge i (m - 1) with h4 | h4
    · exact h3 (i + 1) (by omega) (by omega)
    · have h5 : 2 ^ (m - 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) h4
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h1 h5), Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h2 h5)]
  rcases key with key | key
  · have b0 := key 0 (m - 1) h0 (by omega) (by omega)
    have b1 := key 1 (m - 1) (by omega) (by omega) (by omega)
    rw [a0, md 0 d (by omega) hd] at b0
    rw [a1] at b1
    have h1 : d = 0 := by
      refine Classical.byContradiction fun h1 => ?_
      rcases (by omega : d ≤ m ∨ d = m + 1 ∨ (m + 2 ≤ d ∧ d + 1 < n) ∨ d + 1 = n) with h2 | h2 | h2 | h2
      · rw [a1' d (by omega) h2] at b0; exact absurd b0 (by decide)
      · rw [md 1 (m + 2) (by omega) (by omega), a2' _ (by omega)] at b1; exact absurd b1 (by decide)
      · rw [md 1 (d + 1) (by omega) (by omega), a2' _ (by omega)] at b1; exact absurd b1 (by decide)
      · rw [md 1 0 (by omega) (by omega), a0'] at b1; exact absurd b1 (by decide)
    subst h1
    have key' : ∀ r l, r < n → 1 ≤ l → l + 1 ≤ m → k.first m r l = k'.first m r l := fun r l h1 h2 h3 => by
      have := key r l h1 h2 h3
      rwa [md r r (by omega) h1] at this
    refine ⟨?_, ?_⟩
    · have h2 := hd' 0
      rw [Nat.zero_add, Nat.zero_add, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt ht'] at h2
      exact h2.symm
    · have hA : k.A = k'.A := ext G.bounds.1 G'.bounds.1 fun l h2 h3 => by
        have := key' 0 l h0 h2 h3
        rwa [k.first_zero, k'.first_zero] at this
      have hB : k.B = k'.B := ext G.bounds.2 G'.bounds.2 fun l h2 h3 => by
        have := key' (m + 1) l (by omega) h2 h3
        rwa [k.first_last, k'.first_last] at this
      have hE : ∀ {k k' : Code}, Good m k → (∀ r l, r < n → 1 ≤ l → l + 1 ≤ m → k.first m r l = k'.first m r l) → k.E ≠ 0 → k.E = k'.E := by
        intro k k' G key h2
        have h3 := G.exception h2
        have h4 := key k.E 1 (by omega) (by omega) (by omega)
        rw [k.first_mid _ (by omega) (by omega), k'.first_mid _ (by omega) (by omega), decide_eq_true ⟨rfl, rfl⟩] at h4
        refine Classical.byContradiction fun h5 => ?_
        rw [decide_eq_false fun h6 => h5 h6.2] at h4
        exact absurd h4 (by decide)
      have hE' : k.E = k'.E := by
        rcases Nat.eq_zero_or_pos k.E with h2 | h2
        · rcases Nat.eq_zero_or_pos k'.E with h3 | h3
          · rw [h2, h3]
          · exact (hE G' (fun r l h4 h5 h6 => (key' r l h4 h5 h6).symm) (by omega)).symm
        · exact hE G key' (by omega)
      cases k; cases k'
      simp only at hA hB hE'
      rw [hA, hB, hE']
  · exfalso
    have b0 := key 0 (m - 1) h0 (by omega) (by omega)
    have b1 := key 1 (m - 1) (by omega) (by omega) (by omega)
    rw [a0, md 0 d (by omega) hd] at b0
    rw [a1] at b1
    have c0 : k'.first m d (m - 1) = true := by revert b0; cases k'.first m d (m - 1) <;> decide
    have c1 : k'.first m ((1 + d) % n) (m - 1) = false := by revert b1; cases k'.first m ((1 + d) % n) (m - 1) <;> decide
    have h1 : d = m ∨ d = m + 1 := by
      refine Classical.byContradiction fun h1 => ?_
      rcases (by omega : d = 0 ∨ (1 ≤ d ∧ d + 1 ≤ m) ∨ m + 2 ≤ d) with h2 | h2 | h2
      · rw [h2, a0'] at c0; exact absurd c0 (by decide)
      · rw [md 1 (d + 1) (by omega) (by omega), a1' _ (by omega) (by omega)] at c1; exact absurd c1 (by decide)
      · rw [a2' d h2] at c0; exact absurd c0 (by decide)
    have all : ∀ {x y : Bool}, x = !y → (x = true ↔ y = false) := by decide
    have zero : ∀ {x : Nat}, x < 2 ^ (m - 1) → (∀ l, 1 ≤ l → l + 1 ≤ m → x.testBit (l - 1) = false) → x = 0 := fun h1 h2 =>
      ext h1 (Nat.two_pow_pos _) fun l h3 h4 => by rw [h2 l h3 h4, Nat.zero_testBit]
    rcases h1 with h1 | h1
    · have hB : k'.B = 0 := zero G'.bounds.2 fun l h2 h3 => by
        have h4 := key 1 l (by omega) h2 h3
        rw [md 1 (m + 1) (by omega) (by omega), k'.first_last] at h4
        exact (all h4).1 (k.first_true _ (by omega) (by omega) (by have := (E1 G).1; omega))
      have hA := (G'.B_zero hB).1
      refine G.B_not_full fun i hi => ?_
      have h4 := key (m + 1) (i + 1) (by omega) (by omega) (by omega)
      rw [md (m + 1) 0 (by omega) h0, k'.first_zero, hA, Nat.zero_testBit, k.first_last] at h4
      exact h4
    · have hB : k.B = 0 := zero G.bounds.2 fun l h2 h3 => by
        have h4 := key (m + 1) l (by omega) h2 h3
        rw [md (m + 1) 1 (by omega) (by omega), k'.first_true l (by omega) (by omega) (by have := (E1 G').1; omega), k.first_last] at h4
        exact h4
      have hA := (G.B_zero hB).1
      refine G'.B_not_full fun i hi => ?_
      have h4 := key 0 (i + 1) h0 (by omega) (by omega)
      rw [md 0 (m + 1) (by omega) (by omega), k'.first_last, k.first_zero, hA, Nat.zero_testBit] at h4
      revert h4
      show false = !k'.B.testBit i → _
      cases k'.B.testBit i <;> decide
end
end KPageCrossing

/-! ### Complete -/

/-! Two pages and `n = 2 m + 1` vertices: every drawing with the least possible number of crossings has a code. -/
namespace KPageCrossing

/-- a number with given binary digits -/
theorem exists_digits (k : Nat) : ∀ P : Nat → Prop, ∃ x, x < 2 ^ k ∧ ∀ i, i < k → (x.testBit i = true ↔ P i) := by
  induction k with
  | zero => exact fun _ => ⟨0, by decide, fun i h => absurd h (Nat.not_lt_zero i)⟩
  | succ k ih =>
    intro P
    obtain ⟨x, h1, h2⟩ := ih fun i => P (i + 1)
    rcases Classical.em (P 0) with h | h
    · refine ⟨2 * x + 1, by rw [Nat.pow_succ]; omega, fun i hi => ?_⟩
      cases i with
      | zero => exact ⟨fun _ => h, fun _ => by rw [Nat.testBit_zero, show (2 * x + 1) % 2 = 1 by omega]; decide⟩
      | succ i => rw [Nat.testBit_succ, show (2 * x + 1) / 2 = x by omega]; exact h2 i (by omega)
    · refine ⟨2 * x, by rw [Nat.pow_succ]; omega, fun i hi => ?_⟩
      cases i with
      | zero => exact ⟨fun h3 => by rw [Nat.testBit_zero, show 2 * x % 2 = 0 by omega] at h3; exact absurd h3 (by decide), fun h3 => absurd h3 h⟩
      | succ i => rw [Nat.testBit_succ, show 2 * x / 2 = x by omega]; exact h2 i (by omega)

/-- the largest digit -/
theorem exists_top {x : Nat} (h : x ≠ 0) : ∃ i, 2 ^ i ≤ x ∧ x < 2 ^ (i + 1) := ⟨x.log2, Nat.log2_self_le h, Nat.lt_log2_self⟩

section
variable {n m : Nat} (hm : 3 ≤ m) (hn : n = 2 * m + 1)
include hm hn
theorem draw_complete (D : BookDrawing n 2) (hpos : ∀ i, D.pos i = i.val) (h : IsCrossingNumber n 2 (crossings D)) :
    ∃ t k, t < n ∧ Good m k ∧ ∃ p : Fin 2, ∀ i j : Fin n, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → (D.page i j = p ↔ (draw n m t k).page i j = 0) := by
  have h0 : 0 < n := by omega
  obtain ⟨t, p, H1, H2, H3⟩ := (optimal_drawings_two_pages hm hn D hpos).1 h
  -- the edge of the class `r` and the level `l` lies on the page `p`
  let On : Nat → Nat → Prop := fun r l => ∃ i j : Fin n, i.val + 2 ≤ j.val ∧ j.val + 2 ≤ i.val + n ∧ (i.val + j.val + t) % n = r ∧ level n i.val j.val = l ∧ D.page i j = p
  have on_iff : ∀ i j : Fin n, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → (On ((i.val + j.val + t) % n) (level n i.val j.val) ↔ D.page i j = p) := by
    intro i j h1 h2
    refine ⟨fun ⟨i', j', h3, h4, h5, h6, h7⟩ => ?_, fun h3 => ⟨i, j, h1, h2, rfl, rfl, h3⟩⟩
    have h8 := edge_unique hn h1 h2 j.isLt h3 h4 j'.isLt h5.symm h6.symm
    rw [Fin.ext h8.1, Fin.ext h8.2]; exact h7
  have on_of : ∀ (v u : Fin n) (r l : Nat), (v.val + u.val + t) % n = r → level n v.val u.val = l → 1 ≤ l → D.page v u = p → On r l := by
    intro v u r l h1 h2 h3 h4
    have x1 := level_cases' n v.val u.val
    have x2 := v.isLt
    have x3 := u.isLt
    have x5 : v.val ≠ u.val := fun h5 => by
      rw [h5, level, Nat.max_self, Nat.min_self, Nat.sub_self, Nat.zero_min] at h2; omega
    rcases (by omega : (v.val + 2 ≤ u.val ∧ u.val + 2 ≤ v.val + n) ∨ (u.val + 2 ≤ v.val ∧ v.val + 2 ≤ u.val + n)) with x4 | x4
    · exact ⟨v, u, x4.1, x4.2, h1, h2, h4⟩
    · exact ⟨u, v, x4.1, x4.2, by rw [Nat.add_comm u.val]; exact h1, by rw [level_symm]; exact h2, by rw [D.page_symm]; exact h4⟩
  have F1 : ∀ r l, m + 2 ≤ r → ¬ On r l := by
    intro r l h1 ⟨i, j, h2, h3, h4, _, h5⟩
    exact H1 i j h2 h3 (by omega) h5
  have F2 : ∀ r l, 1 ≤ r → r ≤ m → 1 ≤ l → l + 1 ≤ m → On r l ∨ (l = 1 ∧ 2 ≤ r ∧ r + 1 ≤ m ∧ On 0 (r - 1) ∧ On (m + 1) (m - r)) := by
    intro r l h1 h2 h3 h4
    obtain ⟨i, j, h5, h6, h7, h8, h9⟩ := edge_exists hn t (show r < n by omega) h3 h4
    rcases H2 ⟨i, by omega⟩ ⟨j, h7⟩ h5 h6 (by show 1 ≤ (i + j + t) % n; omega) (by show (i + j + t) % n ≤ m; omega) with h10 | ⟨h10, h11, v, u, w, h12, h13, h14, h15, h16⟩
    · exact Or.inl ⟨_, _, h5, h6, h8, h9, h10⟩
    · right
      have h10 : 2 ≤ (i + j + t) % n := h10
      have h11 : (i + j + t) % n + 1 ≤ m := h11
      have h12 : ((i + 1) % n = v.val ∧ (v.val + 1) % n = j) ∨ ((j + 1) % n = v.val ∧ (v.val + 1) % n = i) := h12
      rw [h8] at h10 h11
      have hv := v.isLt
      have x1 := level_cases n (show i < j by omega)
      have succ_mod : ∀ x y, x < n → (x + 1) % n = y → (x + 1 < n ∧ y = x + 1) ∨ (x + 1 = n ∧ y = 0) := by
        intro x y y1 y2
        rcases (by omega : x + 1 < n ∨ x + 1 = n) with y3 | y3
        · rw [Nat.mod_eq_of_lt y3] at y2; exact Or.inl ⟨y3, y2.symm⟩
        · rw [y3, Nat.mod_self] at y2; exact Or.inr ⟨y3, y2.symm⟩
      have x2 : l = 1 ∧ (v.val + v.val + t) % n = r := by
        rcases h12 with ⟨x2, x3⟩ | ⟨x2, x3⟩
        · have y1 := succ_mod _ _ (by omega) x2
          have y2 := succ_mod _ _ hv x3
          refine ⟨by omega, ?_⟩
          rw [show v.val + v.val + t = i + j + t by omega]; exact h8
        · have y1 := succ_mod _ _ (by omega) x2
          have y2 := succ_mod _ _ hv x3
          refine ⟨by omega, ?_⟩
          rcases (by omega : v.val + v.val + t = i + j + t + n ∨ v.val + v.val + t + n = i + j + t) with y3 | y3
          · rw [y3, Nat.add_mod_right]; exact h8
          · rw [← Nat.add_mod_right, y3]; exact h8
      have x3 := level_exception hn hv u.isLt h10 h11 x2.2
      have x4 := level_exception hn hv w.isLt h10 h11 x2.2
      exact ⟨x2.1, h10, h11, on_of v u _ _ h13 (x3.1 h13) (by omega) h15, on_of v w _ _ h14 (x4.2 h14) (by omega) h16⟩
  have F3 : ∀ l l', On 0 l → On (m + 1) l' → l + l' + 1 ≤ m := by
    intro l l' ⟨i, j, h1, h2, h3, h4, h5⟩ ⟨i', j', h1', h2', h3', h4', h5'⟩
    refine Classical.byContradiction fun h6 => ?_
    rcases level_cross hn h1 h2 j.isLt h1' h2' j'.isLt h3 h3' (by omega) with ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩
    · rcases H3 i i' j j' h7 h8 h9 (Or.inl ⟨h3, h3'⟩) with h10 | h10
      · exact h10 h5
      · exact h10 h5'
    · rcases H3 i' i j' j h7 h8 h9 (Or.inr ⟨h3', h3⟩) with h10 | h10
      · exact h10 h5'
      · exact h10 h5
  obtain ⟨A, hA, hA'⟩ := exists_digits (m - 1) fun i => On 0 (i + 1)
  obtain ⟨B, hB, hB'⟩ := exists_digits (m - 1) fun i => On (m + 1) (i + 1)
  have bitA : ∀ l, 1 ≤ l → l + 1 ≤ m → (A.testBit (l - 1) = true ↔ On 0 l) := fun l h1 h2 => by
    have := hA' (l - 1) (by omega)
    rwa [Nat.sub_add_cancel h1] at this
  have bitB : ∀ l, 1 ≤ l → l + 1 ≤ m → (B.testBit (l - 1) = true ↔ On (m + 1) l) := fun l h1 h2 => by
    have := hB' (l - 1) (by omega)
    rwa [Nat.sub_add_cancel h1] at this
  -- it is enough to describe the pages by classes and levels
  have fin : ∀ (d : Nat) (k : Code) (q : Fin 2), Good m k → (∀ r l, r < n → 1 ≤ l → l + 1 ≤ m → ((On r l ↔ p = q) ↔ k.first m ((r + d) % n) l = true)) →
      ∃ t k, t < n ∧ Good m k ∧ ∃ p : Fin 2, ∀ i j : Fin n, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → (D.page i j = p ↔ (draw n m t k).page i j = 0) := by
    intro d k q G h1
    refine ⟨(t + d) % n, k, Nat.mod_lt _ h0, G, q, fun i j h2 h3 => ?_⟩
    have h4 := level_bounds hn h2 h3
    rw [draw_page, Nat.add_mod_mod, ← Nat.add_assoc, ← Nat.mod_add_mod, ← h1 _ _ (Nat.mod_lt _ h0) h4.1 h4.2, on_iff i j h2 h3]
    exact (by decide : ∀ x p q : Fin 2, x = q ↔ (x = p ↔ p = q)) _ _ _
  have other : ∃ q : Fin 2, p ≠ q := (by decide : ∀ p : Fin 2, ∃ q : Fin 2, p ≠ q) p
  have md : ∀ r d c, r + d = c ∨ r + d = c + n → c < n → (r + d) % n = c := by
    intro r d c h1 h2
    rcases h1 with h1 | h1
    · rw [h1]; exact Nat.mod_eq_of_lt h2
    · rw [h1, Nat.add_mod_right]; exact Nat.mod_eq_of_lt h2
  have neg : ∀ {P : Prop} {q : Fin 2}, p ≠ q → ((P ↔ p = q) ↔ ¬ P) := fun hq => ⟨fun h1 h2 => hq (h1.1 h2), fun h1 => ⟨fun h2 => absurd h2 h1, fun h2 => absurd h2 hq⟩⟩
  rcases Classical.em (A = 0) with a0 | a0
  · -- no edge of the class `0`
    have nA : ∀ l, 1 ≤ l → l + 1 ≤ m → ¬ On 0 l := fun l h1 h2 h3 => by
      have := (bitA l h1 h2).2 h3
      rw [a0, Nat.zero_testBit] at this; exact absurd this (by decide)
    have full : ∀ r l, 1 ≤ r → r ≤ m → 1 ≤ l → l + 1 ≤ m → On r l := fun r l h1 h2 h3 h4 => by
      rcases F2 r l h1 h2 h3 h4 with h5 | ⟨_, h5, h6, h7, _⟩
      · exact h5
      · exact absurd h7 (nA _ (by omega) (by omega))
    rcases Nat.lt_or_ge (B + 1) (2 ^ (m - 1)) with b0 | b0
    · refine fin 0 ⟨0, B, 0⟩ p (Or.inl ⟨rfl, rfl, b0⟩) fun r l h1 h2 h3 => ?_
      rw [md r 0 r (by omega) h1]
      refine Iff.trans ⟨fun h4 => h4.2 rfl, fun h4 => ⟨fun _ => rfl, fun _ => h4⟩⟩ ?_
      rcases (by omega : r = 0 ∨ (1 ≤ r ∧ r ≤ m) ∨ r = m + 1 ∨ m + 2 ≤ r) with h4 | h4 | h4 | h4
      · rw [h4, Code.first_zero, Nat.zero_testBit]
        exact ⟨fun h5 => absurd h5 (nA l h2 h3), fun h5 => absurd h5 (by decide)⟩
      · exact ⟨fun _ => Code.first_true _ _ h4.1 h4.2 (by show ¬ (l = 1 ∧ r = 0); omega), fun _ => full r l h4.1 h4.2 h2 h3⟩
      · rw [h4, Code.first_last]; exact (bitB l h2 h3).symm
      · rw [Code.first_big _ _ h4]
        exact ⟨fun h5 => absurd h5 (F1 r l h4), fun h5 => absurd h5 (by decide)⟩
    · -- all edges of the class `m + 1`: exchange the pages
      obtain ⟨q, hq⟩ := other
      have nB : ∀ l, 1 ≤ l → l + 1 ≤ m → On (m + 1) l := fun l h1 h2 => (bitB l h1 h2).1 (by
        rw [show B = 2 ^ (m - 1) - 1 by omega, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true (by omega))
      refine fin m ⟨0, 0, 0⟩ q (Or.inl ⟨rfl, rfl, by have : 2 ^ 1 ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega); show 0 + 1 < _; omega⟩) fun r l h1 h2 h3 => ?_
      rw [neg hq]
      rcases (by omega : r = 0 ∨ r = 1 ∨ (2 ≤ r ∧ r ≤ m) ∨ r = m + 1 ∨ m + 2 ≤ r) with h4 | h4 | h4 | h4 | h4
      · rw [h4, md 0 m m (by omega) (by omega)]
        exact ⟨fun _ => Code.first_true _ _ (by omega) (by omega) (by show ¬ (l = 1 ∧ m = 0); omega), fun _ => nA l h2 h3⟩
      · rw [h4, md 1 m (m + 1) (by omega) (by omega), Code.first_last, Nat.zero_testBit]
        exact ⟨fun h5 => absurd (full 1 l (by omega) (by omega) h2 h3) h5, fun h5 => absurd h5 (by decide)⟩
      · rw [md r m (r + m) (by omega) (by omega), Code.first_big _ _ (by omega)]
        exact ⟨fun h5 => absurd (full r l (by omega) h4.2 h2 h3) h5, fun h5 => absurd h5 (by decide)⟩
      · rw [h4, md (m + 1) m 0 (by omega) h0, Code.first_zero, Nat.zero_testBit]
        exact ⟨fun h5 => absurd (nB l h2 h3) h5, fun h5 => absurd h5 (by decide)⟩
      · rw [md r m (r - (m + 1)) (by omega) (by omega)]
        exact ⟨fun _ => Code.first_true _ _ (by omega) (by omega) (by show ¬ (l = 1 ∧ r - (m + 1) = 0); omega), fun _ => F1 r l h4⟩
  · rcases Classical.em (B = 0) with b0 | b0
    · -- no edge of the class `m + 1`: exchange the pages
      obtain ⟨q, hq⟩ := other
      have nB : ∀ l, 1 ≤ l → l + 1 ≤ m → ¬ On (m + 1) l := fun l h1 h2 h3 => by
        have := (bitB l h1 h2).2 h3
        rw [b0, Nat.zero_testBit] at this; exact absurd this (by decide)
      have full : ∀ r l, 1 ≤ r → r ≤ m → 1 ≤ l → l + 1 ≤ m → On r l := fun r l h1 h2 h3 h4 => by
        rcases F2 r l h1 h2 h3 h4 with h5 | ⟨_, h5, h6, _, h7⟩
        · exact h5
        · exact absurd h7 (nB _ (by omega) (by omega))
      obtain ⟨C, hC, hC'⟩ := exists_digits (m - 1) fun i => ¬ On 0 (i + 1)
      have bitC : ∀ l, 1 ≤ l → l + 1 ≤ m → (C.testBit (l - 1) = true ↔ ¬ On 0 l) := fun l h1 h2 => by
        have := hC' (l - 1) (by omega)
        rwa [Nat.sub_add_cancel h1] at this
      have c0 : C + 1 < 2 ^ (m - 1) := by
        refine Classical.byContradiction fun c0 => a0 (Nat.eq_of_testBit_eq fun i => ?_)
        rw [Nat.zero_testBit]
        rcases Nat.lt_or_ge i (m - 1) with h1 | h1
        · refine Bool.eq_false_iff.2 fun h2 => (hC' i h1).1 ?_ ((hA' i h1).1 h2)
          rw [show C = 2 ^ (m - 1) - 1 by omega, Nat.testBit_two_pow_sub_one]
          exact decide_eq_true h1
        · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hA (Nat.pow_le_pow_right (by omega) h1))
      refine fin (m + 1) ⟨0, C, 0⟩ q (Or.inl ⟨rfl, rfl, c0⟩) fun r l h1 h2 h3 => ?_
      rw [neg hq]
      rcases (by omega : r = 0 ∨ (1 ≤ r ∧ r + 1 ≤ m) ∨ r = m ∨ r = m + 1 ∨ m + 2 ≤ r) with h4 | h4 | h4 | h4 | h4
      · rw [h4, md 0 (m + 1) (m + 1) (by omega) (by omega), Code.first_last]
        exact (bitC l h2 h3).symm
      · rw [md r (m + 1) (r + (m + 1)) (by omega) (by omega), Code.first_big _ _ (by omega)]
        exact ⟨fun h5 => absurd (full r l (by omega) (by omega) h2 h3) h5, fun h5 => absurd h5 (by decide)⟩
      · rw [h4, md m (m + 1) 0 (by omega) h0, Code.first_zero, Nat.zero_testBit]
        exact ⟨fun h5 => absurd (full m l (by omega) (by omega) h2 h3) h5, fun h5 => absurd h5 (by decide)⟩
      · rw [h4, md (m + 1) (m + 1) 1 (by omega) (by omega)]
        exact ⟨fun _ => Code.first_true _ _ (by omega) (by omega) (by show ¬ (l = 1 ∧ 1 = 0); omega), fun _ => nB l h2 h3⟩
      · rw [md r (m + 1) (r - m) (by omega) (by omega)]
        exact ⟨fun _ => Code.first_true _ _ (by omega) (by omega) (by show ¬ (l = 1 ∧ r - m = 0); omega), fun _ => F1 r l h4⟩
    · -- both classes are divided
      obtain ⟨L, h1, h2⟩ := exists_top b0
      have h3 := top_bit h1 h2
      have h4 := bit_lt hB h3
      have h5 : On (m + 1) (L + 1) := (hB' L h4).1 h3
      have h6 : ∀ i, A.testBit i = true → i + L + 3 ≤ m := fun i h6 => by
        have := F3 _ _ ((hA' i (bit_lt hA h6)).1 h6) h5
        omega
      obtain ⟨a, h7⟩ := Nat.exists_testBit_of_ne_zero a0
      have h8 := h6 a h7
      have h9 : A < 2 ^ (m - 2 - L) := Nat.lt_pow_two_of_testBit _ fun i hi => Bool.eq_false_iff.2 fun h9 => by have := h6 i h9; omega
      -- the only possible exception
      have ex : ∀ r l, 1 ≤ r → r ≤ m → 1 ≤ l → l + 1 ≤ m → On r l ∨ (l = 1 ∧ r = m - (L + 1) ∧ 2 ^ (m - 3 - L) ≤ A) := by
        intro r l x1 x2 x3 x4
        rcases F2 r l x1 x2 x3 x4 with x5 | ⟨x5, x6, x7, x8, x9⟩
        · exact Or.inl x5
        · right
          have y1 := (bitA (r - 1) (by omega) (by omega)).2 x8
          have y2 := bit_lt h2 ((bitB (m - r) (by omega) (by omega)).2 x9)
          have y3 := h6 _ y1
          refine ⟨x5, by omega, ?_⟩
          rw [show r - 1 - 1 = m - 3 - L by omega] at y1
          exact Nat.ge_two_pow_of_testBit y1
      have main : ∀ E, (∀ r l, 1 ≤ r → r ≤ m → 1 ≤ l → l + 1 ≤ m → (On r l ↔ ¬ (l = 1 ∧ r = E))) → Good m ⟨A, B, E⟩ →
          ∃ t k, t < n ∧ Good m k ∧ ∃ p : Fin 2, ∀ i j : Fin n, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → (D.page i j = p ↔ (draw n m t k).page i j = 0) := by
        intro E hE G
        refine fin 0 ⟨A, B, E⟩ p G fun r l x1 x2 x3 => ?_
        rw [md r 0 r (by omega) x1]
        refine Iff.trans ⟨fun h4 => h4.2 rfl, fun h4 => ⟨fun _ => rfl, fun _ => h4⟩⟩ ?_
        rcases (by omega : r = 0 ∨ (1 ≤ r ∧ r ≤ m) ∨ r = m + 1 ∨ m + 2 ≤ r) with x4 | x4 | x4 | x4
        · rw [x4, Code.first_zero]; exact (bitA l x2 x3).symm
        · rw [Code.first_mid _ _ x4.1 x4.2, hE r l x4.1 x4.2 x2 x3]
          rcases Classical.em (l = 1 ∧ r = E) with x5 | x5
          · rw [decide_eq_true x5]; exact ⟨fun x6 => absurd x5 x6, fun x6 => absurd x6 (by decide)⟩
          · rw [decide_eq_false x5]; exact ⟨fun _ => rfl, fun _ => x5⟩
        · rw [x4, Code.first_last]; exact (bitB l x2 x3).symm
        · rw [Code.first_big _ _ x4]
          exact ⟨fun h5 => absurd h5 (F1 r l x4), fun h5 => absurd h5 (by decide)⟩
      have e1 : m - 1 - (L + 1) = m - 2 - L := by omega
      have e2 : m - 2 - (L + 1) = m - 3 - L := by omega
      rcases Classical.em (On (m - (L + 1)) 1) with h10 | h10
      · refine main 0 (fun r l x1 x2 x3 x4 => ⟨fun _ => by omega, fun _ => ?_⟩) (Or.inr ⟨L + 1, by omega, by omega, h1, h2, Or.inl ⟨by show 1 ≤ A; omega, by rw [e1]; exact h9, rfl⟩⟩)
        rcases ex r l x1 x2 x3 x4 with x5 | ⟨x5, x6, _⟩
        · exact x5
        · rw [x5, x6]; exact h10
      · refine main (m - (L + 1)) (fun r l x1 x2 x3 x4 => ⟨fun x5 x6 => h10 (by obtain ⟨rfl, rfl⟩ := x6; exact x5), fun x5 => ?_⟩) (Or.inr ⟨L + 1, by omega, by omega, h1, h2, Or.inr ⟨?_, by rw [e1]; exact h9, rfl⟩⟩)
        · rcases ex r l x1 x2 x3 x4 with x6 | ⟨x6, x7, _⟩
          · exact x6
          · exact absurd ⟨x6, x7⟩ x5
        · rcases ex (m - (L + 1)) 1 (by omega) (by omega) (by omega) (by omega) with x6 | ⟨_, _, x6⟩
          · exact absurd x6 h10
          · rw [e2]; exact x6
end
end KPageCrossing

/-! ### Count -/

/-! Two pages and `n = 2 m + 1` vertices: the number of drawings with the least possible number of crossings. -/
namespace KPageCrossing

/-- all codes for `m = u + 3` in which the largest level in the class `m + 1` is `i + 1` -/
def codesAt (u i : Nat) : List Code :=
  (List.range (2 ^ i)).flatMap fun b => (List.range (2 ^ (u + 1 - i) - 1)).map (fun a => ⟨a + 1, 2 ^ i + b, 0⟩) ++ (List.range (2 ^ (u - i))).map (fun a => ⟨2 ^ (u - i) + a, 2 ^ i + b, u + 2 - i⟩)
/-- all codes for `m = u + 3` -/
def codes (u : Nat) : List Code := (List.range (2 ^ (u + 2) - 1)).map (fun b => ⟨0, b, 0⟩) ++ (List.range (u + 1)).flatMap (codesAt u)

theorem mem_codesAt {u i : Nat} (hi : i ≤ u) {k : Code} : k ∈ codesAt u i ↔ (2 ^ i ≤ k.B ∧ k.B < 2 ^ (i + 1) ∧ ((1 ≤ k.A ∧ k.A < 2 ^ (u + 1 - i) ∧ k.E = 0) ∨ (2 ^ (u - i) ≤ k.A ∧ k.A < 2 ^ (u + 1 - i) ∧ k.E = u + 2 - i))) := by
  have e1 : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by rw [Nat.pow_succ]; omega
  have e2 : 2 ^ (u + 1 - i) = 2 ^ (u - i) + 2 ^ (u - i) := by rw [show u + 1 - i = u - i + 1 by omega, Nat.pow_succ]; omega
  unfold codesAt
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨b, h1, h2⟩
    rw [List.mem_range] at h1
    rcases List.mem_append.1 h2 with h2 | h2
    · obtain ⟨a, h3, rfl⟩ := List.mem_map.1 h2
      rw [List.mem_range] at h3
      exact ⟨Nat.le_add_right _ _, by show 2 ^ i + b < _; omega, Or.inl ⟨Nat.le_add_left _ _, by show a + 1 < _; omega, rfl⟩⟩
    · obtain ⟨a, h3, rfl⟩ := List.mem_map.1 h2
      rw [List.mem_range] at h3
      exact ⟨Nat.le_add_right _ _, by show 2 ^ i + b < _; omega, Or.inr ⟨Nat.le_add_right _ _, by show 2 ^ (u - i) + a < _; omega, rfl⟩⟩
  · rcases k with ⟨A, B, E⟩
    rintro ⟨h1, h2, h3⟩
    have h1 : 2 ^ i ≤ B := h1
    have h2 : B < 2 ^ (i + 1) := h2
    refine ⟨B - 2 ^ i, List.mem_range.2 (by omega), List.mem_append.2 ?_⟩
    rw [Nat.add_sub_cancel' h1]
    rcases h3 with ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩
    · have h3 : 1 ≤ A := h3
      have h4 : A < 2 ^ (u + 1 - i) := h4
      have h5 : E = 0 := h5
      exact Or.inl (List.mem_map.2 ⟨A - 1, List.mem_range.2 (by omega), by rw [Nat.sub_add_cancel h3, h5]⟩)
    · have h3 : 2 ^ (u - i) ≤ A := h3
      have h4 : A < 2 ^ (u + 1 - i) := h4
      have h5 : E = u + 2 - i := h5
      exact Or.inr (List.mem_map.2 ⟨A - 2 ^ (u - i), List.mem_range.2 (by omega), by rw [Nat.add_sub_cancel' h3, h5]⟩)

theorem mem_codes {u : Nat} {k : Code} : k ∈ codes u ↔ Good (u + 3) k := by
  unfold codes
  rw [List.mem_append, List.mem_flatMap]
  constructor
  · rintro (h1 | ⟨i, h1, h2⟩)
    · obtain ⟨b, h2, rfl⟩ := List.mem_map.1 h1
      rw [List.mem_range] at h2
      exact Or.inl ⟨rfl, rfl, by show b + 1 < 2 ^ (u + 2); omega⟩
    · rw [List.mem_range] at h1
      obtain ⟨h3, h4, h5⟩ := (mem_codesAt (by omega)).1 h2
      refine Or.inr ⟨i + 1, by omega, by omega, h3, h4, ?_⟩
      rw [show u + 3 - 1 - (i + 1) = u + 1 - i by omega, show u + 3 - 2 - (i + 1) = u - i by omega, show u + 3 - (i + 1) = u + 2 - i by omega]
      exact h5
  · rcases k with ⟨A, B, E⟩
    rintro (⟨h1, h2, h3⟩ | ⟨L, h1, h2, h3, h4, h5⟩)
    · have h1 : A = 0 := h1
      have h2 : E = 0 := h2
      have h3 : B + 1 < 2 ^ (u + 2) := h3
      exact Or.inl (List.mem_map.2 ⟨B, List.mem_range.2 (by omega), by rw [h1, h2]⟩)
    · refine Or.inr ⟨L - 1, List.mem_range.2 (by omega), (mem_codesAt (by omega)).2 ⟨h3, by rw [Nat.sub_add_cancel h1]; exact h4, ?_⟩⟩
      rw [show u + 1 - (L - 1) = u + 3 - 1 - L by omega, show u - (L - 1) = u + 3 - 2 - L by omega, show u + 2 - (L - 1) = u + 3 - L by omega]
      exact h5

theorem nodup_map_range {β : Type} (f : Nat → β) (h : ∀ a b, f a = f b → a = b) (k : Nat) : ((List.range k).map f).Nodup :=
  List.Pairwise.map f (fun _ _ h1 h2 => h1 (h _ _ h2)) List.nodup_range

theorem nodup_codesAt (u i : Nat) : (codesAt u i).Nodup := by
  refine List.pairwise_flatMap.2 ⟨fun b _ => List.nodup_append.2 ⟨nodup_map_range _ (fun x y h => ?_) _, nodup_map_range _ (fun x y h => ?_) _, fun k h1 k' h2 h3 => ?_⟩, ?_⟩
  · have := congrArg Code.A h
    have : x + 1 = y + 1 := this
    omega
  · have := congrArg Code.A h
    have : 2 ^ (u - i) + x = 2 ^ (u - i) + y := this
    omega
  · obtain ⟨x, _, rfl⟩ := List.mem_map.1 h1
    obtain ⟨y, h4, rfl⟩ := List.mem_map.1 h2
    have h5 : 0 = u + 2 - i := congrArg Code.E h3
    have h6 : x + 1 = 2 ^ (u - i) + y := congrArg Code.A h3
    have h7 : x < 2 ^ (u + 1 - i) - 1 := List.mem_range.1 (by obtain ⟨z, h8, h9⟩ := List.mem_map.1 h1; have h10 : z + 1 = x + 1 := congrArg Code.A h9; rw [show x = z by omega]; exact h8)
    rw [show u + 1 - i = 0 by omega] at h7
    omega
  · refine List.Pairwise.imp (fun {b b'} h k h1 k' h2 h3 => h ?_) List.nodup_range
    have key : ∀ {b : Nat} {k : Code}, k ∈ (List.range (2 ^ (u + 1 - i) - 1)).map (fun a => (⟨a + 1, 2 ^ i + b, 0⟩ : Code)) ++ (List.range (2 ^ (u - i))).map (fun a => ⟨2 ^ (u - i) + a, 2 ^ i + b, u + 2 - i⟩) → k.B = 2 ^ i + b := by
      intro b k h4
      rcases List.mem_append.1 h4 with h4 | h4
      · obtain ⟨x, _, rfl⟩ := List.mem_map.1 h4; rfl
      · obtain ⟨x, _, rfl⟩ := List.mem_map.1 h4; rfl
    have h4 := key h1
    have h5 := key h2
    rw [h3] at h4
    omega

theorem nodup_codes (u : Nat) : (codes u).Nodup := by
  refine List.nodup_append.2 ⟨nodup_map_range _ (fun x y h => congrArg Code.B h) _, List.pairwise_flatMap.2 ⟨fun i _ => nodup_codesAt u i, ?_⟩, fun k h1 k' h2 h3 => ?_⟩
  · refine List.Pairwise.imp_of_mem (fun {i i'} hi hi' h k h1 k' h2 h3 => h ?_) List.nodup_range
    rw [List.mem_range] at hi hi'
    obtain ⟨x1, x2, _⟩ := (mem_codesAt (by omega)).1 h1
    obtain ⟨y1, y2, _⟩ := (mem_codesAt (by omega)).1 h2
    rw [h3] at x1 x2
    have z1 := (Nat.pow_lt_pow_iff_right (by decide)).1 (Nat.lt_of_le_of_lt x1 y2)
    have z2 := (Nat.pow_lt_pow_iff_right (by decide)).1 (Nat.lt_of_le_of_lt y1 x2)
    omega
  · obtain ⟨b, _, rfl⟩ := List.mem_map.1 h1
    obtain ⟨i, h4, h5⟩ := List.mem_flatMap.1 h2
    rw [List.mem_range] at h4
    obtain ⟨_, _, x3⟩ := (mem_codesAt (by omega)).1 h5
    rw [← h3] at x3
    have := Nat.two_pow_pos (u - i)
    rcases x3 with ⟨x3, _⟩ | ⟨x3, _⟩
    · exact absurd x3 (by show ¬ 1 ≤ 0; omega)
    · have x3 : 2 ^ (u - i) ≤ 0 := x3
      omega

theorem length_flatMap_range {β : Type} (f : Nat → List β) (c : Nat) (h : ∀ a, (f a).length = c) (k : Nat) : ((List.range k).flatMap f).length = k * c := by
  induction k with
  | zero => rw [Nat.zero_mul]; rfl
  | succ k ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton, h, Nat.succ_mul]

theorem length_codes (u : Nat) : (codes u).length = (3 * u + 5) * 2 ^ u := by
  have h1 : ∀ i, i ≤ u → (codesAt u i).length + 2 ^ i = 3 * 2 ^ u := by
    intro i hi
    unfold codesAt
    rw [length_flatMap_range _ (2 ^ (u + 1 - i) - 1 + 2 ^ (u - i)) fun b => by rw [List.length_append, List.length_map, List.length_map, List.length_range, List.length_range]]
    have e2 : 2 ^ (u + 1 - i) = 2 * 2 ^ (u - i) := by rw [show u + 1 - i = u - i + 1 by omega, Nat.pow_succ]; omega
    have e3 := Nat.two_pow_pos (u - i)
    rw [show 2 ^ (u + 1 - i) - 1 + 2 ^ (u - i) = 3 * 2 ^ (u - i) - 1 by omega, Nat.mul_sub, Nat.mul_one, Nat.mul_left_comm, ← Nat.pow_add, show i + (u - i) = u by omega]
    have e4 : 2 ^ i ≤ 2 ^ u := Nat.pow_le_pow_right (by decide) hi
    omega
  have h2 : ∀ j, j ≤ u + 1 → ((List.range j).flatMap (codesAt u)).length + 2 ^ j = 1 + j * (3 * 2 ^ u) := by
    intro j
    induction j with
    | zero => intro _; rw [Nat.zero_mul]; rfl
    | succ j ih =>
      intro hj
      have h3 := ih (by omega)
      have h4 := h1 j (by omega)
      rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton, Nat.pow_succ, Nat.succ_mul]
      omega
  have h3 := h2 (u + 1) (Nat.le_refl _)
  unfold codes
  rw [List.length_append, List.length_map, List.length_range]
  have e1 : 2 ^ (u + 1) = 2 * 2 ^ u := by rw [Nat.pow_succ]; omega
  have e2 : 2 ^ (u + 2) = 4 * 2 ^ u := by rw [Nat.pow_add]; omega
  have e3 : (u + 1) * (3 * 2 ^ u) = 3 * (u * 2 ^ u) + 3 * 2 ^ u := by rw [Nat.succ_mul, Nat.mul_left_comm]
  have e4 : (3 * u + 5) * 2 ^ u = 3 * (u * 2 ^ u) + 5 * 2 ^ u := by rw [Nat.add_mul, Nat.mul_assoc]
  have e5 := Nat.two_pow_pos u
  rw [e3, e1] at h3
  rw [e4, e2]
  omega

end KPageCrossing

/-! ### Symmetry -/

/-! Two pages and `n = 2 m + 1` vertices: rotations and reflections of the drawings that are given by a code. -/
namespace KPageCrossing

/-! ## Rotations and reflections -/
section
variable {n m : Nat}
theorem level_rotate {i j s : Nat} (hi : i < n) (hj : j < n) : level n ((i + s) % n) ((j + s) % n) = level n i j := by
  have h0 : 0 < n := by omega
  have h1 : ∀ x, x < n → (x + s) % n = x + s % n ∨ (x + s) % n + n = x + s % n := by
    intro x hx
    have h2 := Nat.mod_lt s h0
    rw [← Nat.add_mod_mod]
    rcases Nat.lt_or_ge (x + s % n) n with h3 | h3
    · exact Or.inl (Nat.mod_eq_of_lt h3)
    · right
      rw [Nat.mod_eq_sub_mod h3, Nat.mod_eq_of_lt (by omega)]; omega
  have h2 := h1 i hi
  have h3 := h1 j hj
  have h4 := Nat.mod_lt s h0
  have h5 := Nat.mod_lt (i + s) h0
  have h6 := Nat.mod_lt (j + s) h0
  generalize (i + s) % n = i' at *
  generalize (j + s) % n = j' at *
  unfold level
  omega
theorem level_reflect {i j i' j' s : Nat} (hi : i < n) (hj : j < n) (hi' : i' < n) (hj' : j' < n) (h1 : (i' + i) % n = s) (h2 : (j' + j) % n = s) : level n i' j' = level n i j := by
  have h3 := diff_cases (by omega) h1 h2 (by omega) (by omega)
  unfold level
  omega

theorem level_le (hn : n = 2 * m + 1) (i j : Nat) : level n i j + 1 ≤ m ∨ level n i j = 0 := by unfold level; omega

theorem draw_rotate {t s : Nat} {k : Code} {i j i' j' : Fin n} (hi : i'.val = (i.val + s) % n) (hj : j'.val = (j.val + s) % n) :
    (draw n m t k).page i' j' = 0 ↔ (draw n m ((t + 2 * s) % n) k).page i j = 0 := by
  have h1 : ((i.val + s) % n + (j.val + s) % n + t) % n = (i.val + j.val + (t + 2 * s) % n) % n := by
    rw [← Nat.mod_add_mod ((i.val + s) % n + (j.val + s) % n) n t, ← Nat.add_mod, Nat.mod_add_mod, Nat.add_mod_mod, show i.val + s + (j.val + s) + t = i.val + j.val + (t + 2 * s) by omega]
  rw [draw_page, draw_page, hi, hj, level_rotate i.isLt j.isLt, h1]

/-- the code of the reflected drawing -/
def mirror (m : Nat) (k : Code) : Code := if k.B = 0 then k else if k.A = 0 then ⟨0, 2 ^ (m - 1) - (k.B + 1), 0⟩ else ⟨k.B, k.A, if k.E = 0 then 0 else m + 1 - k.E⟩
theorem mirror_zero {k : Code} (h : k.B = 0) : mirror m k = k := if_pos h
theorem mirror_one {k : Code} (h : k.B ≠ 0) (h' : k.A = 0) : mirror m k = ⟨0, 2 ^ (m - 1) - (k.B + 1), 0⟩ := (if_neg h).trans (if_pos h')
theorem mirror_two {k : Code} (h : k.B ≠ 0) (h' : k.A ≠ 0) : mirror m k = ⟨k.B, k.A, if k.E = 0 then 0 else m + 1 - k.E⟩ := (if_neg h).trans (if_neg h')

namespace Good
variable {k : Code} (G : Good m k)
include G
theorem B_lt (h : k.A = 0) : k.B + 1 < 2 ^ (m - 1) := by
  rcases G with ⟨_, _, h1⟩ | ⟨L, _, _, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩
  · exact h1
  · omega
  · have := Nat.two_pow_pos (m - 2 - L); omega
/-- the largest levels in the two divided classes -/
theorem tops (h : k.A ≠ 0) : ∃ a b, k.A.testBit a = true ∧ k.B.testBit b = true ∧ 2 ^ a ≤ k.A ∧ k.A < 2 ^ (a + 1) ∧ 2 ^ b ≤ k.B ∧ k.B < 2 ^ (b + 1) ∧ a + b + 3 ≤ m ∧
    (k.E = 0 ∨ (a + b + 3 = m ∧ k.E = a + 2)) := by
  have hB : k.B ≠ 0 := fun h1 => h (G.B_zero h1).1
  obtain ⟨a, h1, h2⟩ := exists_top h
  obtain ⟨b, h3, h4⟩ := exists_top hB
  have h5 := G.levels (top_bit h1 h2) (top_bit h3 h4)
  refine ⟨a, b, top_bit h1 h2, top_bit h3 h4, h1, h2, h3, h4, h5, ?_⟩
  rcases Nat.eq_zero_or_pos k.E with h6 | h6
  · exact Or.inl h6
  · obtain ⟨h7, h8, h9, h10⟩ := G.exception (by omega)
    have h11 := bit_lt h2 h9
    have h12 := bit_lt h4 h10
    exact Or.inr (by omega)
end Good
theorem good_of_tops {A B E a b : Nat} (h1 : 2 ^ a ≤ A) (h2 : A < 2 ^ (a + 1)) (h3 : 2 ^ b ≤ B) (h4 : B < 2 ^ (b + 1)) (h5 : a + b + 3 ≤ m) (h6 : E = 0 ∨ (a + b + 3 = m ∧ E = a + 2)) : Good m ⟨A, B, E⟩ := by
  refine Or.inr ⟨b + 1, by omega, by omega, h3, h4, ?_⟩
  have h7 : A < 2 ^ (m - 1 - (b + 1)) := Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (by omega))
  rcases h6 with h6 | ⟨h6, h8⟩
  · exact Or.inl ⟨by have := Nat.two_pow_pos a; show 1 ≤ A; omega, h7, h6⟩
  · exact Or.inr ⟨by rw [show m - 2 - (b + 1) = a by omega]; exact h1, h7, by show E = _; omega⟩

theorem mirror_good {k : Code} (G : Good m k) : Good m (mirror m k) := by
  rcases Classical.em (k.B = 0) with h1 | h1
  · rw [mirror_zero h1]; exact G
  · rcases Classical.em (k.A = 0) with h2 | h2
    · rw [mirror_one h1 h2]
      have := G.B_lt h2
      exact Or.inl ⟨rfl, rfl, by show 2 ^ (m - 1) - (k.B + 1) + 1 < _; omega⟩
    · rw [mirror_two h1 h2]
      obtain ⟨a, b, _, _, h3, h4, h5, h6, h7, h8⟩ := G.tops h2
      refine good_of_tops h5 h6 h3 h4 (by omega) ?_
      rcases h8 with h8 | h8
      · exact Or.inl (if_pos h8)
      · exact Or.inr ⟨by omega, by rw [if_neg (by omega : ¬ k.E = 0)]; omega⟩

theorem mirror_mirror {k : Code} (G : Good m k) : mirror m (mirror m k) = k := by
  rcases Classical.em (k.B = 0) with h1 | h1
  · rw [mirror_zero h1, mirror_zero h1]
  · rcases Classical.em (k.A = 0) with h2 | h2
    · have h3 := G.B_lt h2
      have h4 := G.A_zero h2
      rw [mirror_one h1 h2, mirror_one (by show 2 ^ (m - 1) - (k.B + 1) ≠ 0; omega) rfl]
      show (⟨0, 2 ^ (m - 1) - (2 ^ (m - 1) - (k.B + 1) + 1), 0⟩ : Code) = k
      rw [show 2 ^ (m - 1) - (2 ^ (m - 1) - (k.B + 1) + 1) = k.B by omega]
      cases k; simp only at h2 h4; rw [h2, h4]
    · rw [mirror_two h1 h2, mirror_two h2 h1]
      show (⟨k.A, k.B, if (if k.E = 0 then 0 else m + 1 - k.E) = 0 then 0 else m + 1 - (if k.E = 0 then 0 else m + 1 - k.E)⟩ : Code) = k
      have h3 : (if (if k.E = 0 then 0 else m + 1 - k.E) = 0 then 0 else m + 1 - (if k.E = 0 then 0 else m + 1 - k.E)) = k.E := by
        rcases Classical.em (k.E = 0) with h4 | h4
        · rw [if_pos h4, if_pos rfl, h4]
        · have := G.exception h4
          rw [if_neg h4, if_neg (by omega)]; omega
      rw [h3]
end

section
variable {n m : Nat} (hm : 3 ≤ m) (hn : n = 2 * m + 1)
include hm hn
theorem mirror_first {k : Code} (G : Good m k) : (∀ r l, r < n → 1 ≤ l → l + 1 ≤ m → k.first m ((m + 1 + n - r) % n) l = (mirror m k).first m r l) ∨
    (∀ r l, r < n → 1 ≤ l → l + 1 ≤ m → k.first m ((m + 1 + n - r) % n) l = !(mirror m k).first m ((r + (m + 1)) % n) l) := by
  have md : ∀ x c, x = c ∨ x = c + n → c < n → x % n = c := by
    intro x c h1 h2
    rcases h1 with h1 | h1
    · rw [h1]; exact Nat.mod_eq_of_lt h2
    · rw [h1, Nat.add_mod_right]; exact Nat.mod_eq_of_lt h2
  rcases Classical.em (k.B = 0) with h1 | h1
  · -- the code of the drawing in which the pages consist of complete classes
    left
    intro r l x1 x2 x3
    obtain ⟨h2, h3⟩ := G.B_zero h1
    rw [mirror_zero h1]
    rcases (by omega : r = 0 ∨ (1 ≤ r ∧ r ≤ m) ∨ r = m + 1 ∨ m + 2 ≤ r) with h4 | h4 | h4 | h4
    · rw [md _ (m + 1) (by omega) (by omega), h4, k.first_last, k.first_zero, h1, h2]
    · rw [md _ (m + 1 - r) (by omega) (by omega), k.first_true _ (by omega) (by omega) (by omega), k.first_true _ (by omega) (by omega) (by omega)]
    · rw [md _ 0 (by omega) (by omega), h4, k.first_last, k.first_zero, h1, h2]
    · rw [md _ (m + 1 + n - r) (by omega) (by omega), k.first_big _ (by omega), k.first_big _ (by omega)]
  · rcases Classical.em (k.A = 0) with h2 | h2
    · right
      intro r l x1 x2 x3
      have h3 := G.A_zero h2
      have h4 := G.B_lt h2
      have ext : ∀ {k k' : Code}, k = k' → ∀ r l, k.first m r l = k'.first m r l := fun h _ _ => by rw [h]
      rw [ext (mirror_one h1 h2)]
      rcases (by omega : r = 0 ∨ (1 ≤ r ∧ r + 1 ≤ m) ∨ r = m ∨ r = m + 1 ∨ m + 2 ≤ r) with h5 | h5 | h5 | h5 | h5
      · rw [md _ (m + 1) (by omega) (by omega), md _ (m + 1) (by omega) (by omega), k.first_last, Code.first_last, Nat.testBit_two_pow_sub_succ (by omega), decide_eq_true (by omega : l - 1 < m - 1), Bool.true_and, Bool.not_not]
      · rw [md _ (m + 1 - r) (by omega) (by omega), md _ (r + (m + 1)) (by omega) (by omega), k.first_true _ (by omega) (by omega) (by omega), Code.first_big _ _ (by omega)]; rfl
      · rw [md _ 1 (by omega) (by omega), md _ 0 (by omega) (by omega), k.first_true _ (by omega) (by omega) (by omega), Code.first_zero, Nat.zero_testBit]; rfl
      · rw [md _ 0 (by omega) (by omega), md _ 1 (by omega) (by omega), k.first_zero, h2, Nat.zero_testBit, Code.first_true _ _ (by omega) (by omega) (by show ¬ (l = 1 ∧ 1 = 0); omega)]; rfl
      · rw [md _ (m + 1 + n - r) (by omega) (by omega), md _ (r - m) (by omega) (by omega), k.first_big _ (by omega), Code.first_true _ _ (by omega) (by omega) (by show ¬ (l = 1 ∧ r - m = 0); omega)]; rfl
    · left
      intro r l x1 x2 x3
      rw [mirror_two h1 h2]
      rcases (by omega : r = 0 ∨ (1 ≤ r ∧ r ≤ m) ∨ r = m + 1 ∨ m + 2 ≤ r) with h4 | h4 | h4 | h4
      · rw [md _ (m + 1) (by omega) (by omega), h4, k.first_last, Code.first_zero]
      · rw [md _ (m + 1 - r) (by omega) (by omega), k.first_mid _ (by omega) (by omega), Code.first_mid _ _ (by omega) (by omega)]
        have h5 : (l = 1 ∧ m + 1 - r = k.E) ↔ (l = 1 ∧ r = if k.E = 0 then 0 else m + 1 - k.E) := by
          rcases Classical.em (k.E = 0) with h5 | h5
          · rw [if_pos h5]; omega
          · have := G.exception h5
            rw [if_neg h5]; omega
        rw [decide_eq_decide.2 h5]
      · rw [md _ 0 (by omega) (by omega), h4, k.first_zero, Code.first_last]
      · rw [md _ (m + 1 + n - r) (by omega) (by omega), k.first_big _ (by omega), Code.first_big _ _ (by omega)]

/-- the reflected drawing -/
theorem draw_mirror {t s : Nat} (ht : t < n) (hs : s < n) {k : Code} (G : Good m k) {σ : Fin n → Fin n} (hσ : ∀ i, ((σ i).val + i.val) % n = s) :
    ∃ t', t' < n ∧ ((∀ i j : Fin n, 1 ≤ level n i.val j.val → ((draw n m t k).page (σ i) (σ j) = 0 ↔ (draw n m t' (mirror m k)).page i j = 0)) ∨
      (∀ i j : Fin n, 1 ≤ level n i.val j.val → ((draw n m t k).page (σ i) (σ j) = 0 ↔ ¬ (draw n m t' (mirror m k)).page i j = 0))) := by
  have h0 : 0 < n := by omega
  let u := m + 1 + 3 * n - 2 * s - t
  have key : ∀ i j : Fin n, ((σ i).val + (σ j).val + t) % n = (m + 1 + n - (i.val + j.val + u) % n) % n := by
    intro i j
    have h1 : (((σ i).val + (σ j).val + t) % n + (i.val + j.val + u) % n) % n = m + 1 := by
      rw [← Nat.add_mod, show (σ i).val + (σ j).val + t + (i.val + j.val + u) = ((σ i).val + i.val) + ((σ j).val + j.val) + (t + u) by omega, ← Nat.mod_add_mod, Nat.add_mod ((σ i).val + i.val), hσ, hσ, Nat.mod_add_mod,
        show s + s + (t + u) = m + 1 + n * 3 by show s + s + (t + (m + 1 + 3 * n - 2 * s - t)) = _; omega, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)
    have h2 := Nat.mod_lt ((σ i).val + (σ j).val + t) h0
    have h3 := Nat.mod_lt (i.val + j.val + u) h0
    generalize ((σ i).val + (σ j).val + t) % n = x at *
    generalize (i.val + j.val + u) % n = y at *
    have h4 : x + y = m + 1 ∨ x + y = m + 1 + n := by
      rcases Nat.lt_or_ge (x + y) n with h4 | h4
      · rw [Nat.mod_eq_of_lt h4] at h1; exact Or.inl h1
      · rw [Nat.mod_eq_sub_mod h4, Nat.mod_eq_of_lt (by omega)] at h1; exact Or.inr (by omega)
    rcases h4 with h4 | h4
    · rw [show m + 1 + n - y = x + n by omega, Nat.add_mod_right]; exact (Nat.mod_eq_of_lt h2).symm
    · rw [show m + 1 + n - y = x by omega]; exact (Nat.mod_eq_of_lt h2).symm
  have lev : ∀ i j : Fin n, level n (σ i).val (σ j).val = level n i.val j.val := fun i j => level_reflect i.isLt j.isLt (σ i).isLt (σ j).isLt (hσ i) (hσ j)
  rcases mirror_first hm hn G with h1 | h1
  · refine ⟨u % n, Nat.mod_lt _ h0, Or.inl fun i j x1 => ?_⟩
    rw [draw_page, draw_page, key, lev, h1 _ _ (Nat.mod_lt _ h0) x1 (by have := level_le hn i.val j.val; omega), Nat.add_mod_mod]
  · refine ⟨(u + (m + 1)) % n, Nat.mod_lt _ h0, Or.inr fun i j x1 => ?_⟩
    rw [draw_page, draw_page, key, lev, h1 _ _ (Nat.mod_lt _ h0) x1 (by have := level_le hn i.val j.val; omega), Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc (i.val + j.val) u (m + 1)]
    exact (by decide : ∀ b : Bool, (!b) = true ↔ ¬ b = true) _
end
end KPageCrossing

/-! ### Orbits -/

/-! Two pages and `n = 2 m + 1` vertices: the number of drawings with the least possible number of crossings up to rotations, reflections and the exchange of the pages. -/
namespace KPageCrossing

/-! ## Fixed points of an involution -/
theorem length_eq_of_mem {β : Type} {l l' : List β} (h : l.Nodup) (h' : l'.Nodup) (h1 : ∀ x, x ∈ l ↔ x ∈ l') : l.length = l'.length := ((List.perm_ext_iff_of_nodup h h').2 h1).length_eq

/-- the codes in the order in which we choose one of two mirror images -/
def Code.before (k k' : Code) : Bool := decide (k.A < k'.A ∨ (k.A = k'.A ∧ k.B < k'.B))

section
variable {m : Nat}
theorem mirror_eq {k : Code} (G : Good m k) (h1 : (mirror m k).A = k.A) (h2 : (mirror m k).B = k.B) : mirror m k = k := by
  have h3 : (mirror m k).E = k.E := by
    have G' := mirror_good G
    rcases Classical.em (k.A = 0) with h3 | h3
    · rw [G.A_zero h3, G'.A_zero (h1.trans h3)]
    · have h4 : k.B ≠ 0 := fun h4 => h3 (G.B_zero h4).1
      have h5 : k.B = k.A := by rw [mirror_two h4 h3] at h1; exact h1
      rw [mirror_two h4 h3]
      show (if k.E = 0 then 0 else m + 1 - k.E) = k.E
      rcases Classical.em (k.E = 0) with h6 | h6
      · rw [if_pos h6, h6]
      · obtain ⟨a, b, x1, x2, x3, x4, x5, x6, x7, x8⟩ := G.tops h3
        rw [h5] at x2 x5 x6
        have x9 := bit_lt x4 x2
        have x10 := bit_lt x6 x1
        rw [if_neg h6]; omega
  generalize mirror m k = k' at *
  cases k; cases k'
  simp only at h1 h2 h3
  rw [h1, h2, h3]

theorem not_before (k k' : Code) : ¬ (k.before k' = true ∧ k'.before k = true) := by
  rintro ⟨h1, h2⟩
  have h1 := of_decide_eq_true h1
  have h2 := of_decide_eq_true h2
  omega
theorem eq_of_not_before {k : Code} (G : Good m k) (h1 : ¬ k.before (mirror m k) = true) (h2 : ¬ (mirror m k).before k = true) : mirror m k = k := by
  have h1 : ¬ (k.A < (mirror m k).A ∨ (k.A = (mirror m k).A ∧ k.B < (mirror m k).B)) := fun h => h1 (decide_eq_true h)
  have h2 : ¬ ((mirror m k).A < k.A ∨ ((mirror m k).A = k.A ∧ (mirror m k).B < k.B)) := fun h => h2 (decide_eq_true h)
  exact mirror_eq G (by omega) (by omega)

/-- the codes of the drawings that agree with their mirror image, for `m = u + 3` and `h = (u + 2) / 2` -/
def fixed (u : Nat) : List Code :=
  (List.range (2 ^ ((u + 2) / 2))).map (fun a => ⟨a, a, 0⟩) ++ (List.range (if u % 2 = 0 then 2 ^ (u / 2) else 0)).map (fun a => ⟨2 ^ (u / 2) + a, 2 ^ (u / 2) + a, u / 2 + 2⟩)

theorem mem_fixed {u : Nat} {k : Code} : k ∈ fixed u ↔ Good (u + 3) k ∧ mirror (u + 3) k = k := by
  unfold fixed
  rw [List.mem_append]
  constructor
  · rintro (h1 | h1)
    · obtain ⟨a, h2, rfl⟩ := List.mem_map.1 h1
      rw [List.mem_range] at h2
      rcases Classical.em (a = 0) with h3 | h3
      · refine ⟨Or.inl ⟨h3, rfl, ?_⟩, mirror_zero h3⟩
        show a + 1 < 2 ^ (u + 2)
        have := Nat.two_pow_pos u
        rw [Nat.pow_add]; omega
      · obtain ⟨i, h4, h5⟩ := exists_top h3
        have h6 := bit_lt h2 (top_bit h4 h5)
        refine ⟨good_of_tops h4 h5 h4 h5 (by omega) (Or.inl rfl), ?_⟩
        rw [mirror_two (show a ≠ 0 from h3) h3]; rfl
    · obtain ⟨a, h2, rfl⟩ := List.mem_map.1 h1
      rw [List.mem_range] at h2
      have h3 : u % 2 = 0 := Classical.byContradiction fun h3 => by rw [if_neg h3] at h2; omega
      rw [if_pos h3] at h2
      have h4 := Nat.two_pow_pos (u / 2)
      have h5 : 2 ^ (u / 2) + a < 2 ^ (u / 2 + 1) := by rw [Nat.pow_succ]; omega
      refine ⟨good_of_tops (Nat.le_add_right _ _) h5 (Nat.le_add_right _ _) h5 (by omega) (Or.inr ⟨by omega, rfl⟩), ?_⟩
      have h6 : 2 ^ (u / 2) + a ≠ 0 := by omega
      rw [mirror_two (show 2 ^ (u / 2) + a ≠ 0 from h6) h6]
      show (⟨_, _, if u / 2 + 2 = 0 then 0 else u + 3 + 1 - (u / 2 + 2)⟩ : Code) = _
      rw [if_neg (by omega), show u + 3 + 1 - (u / 2 + 2) = u / 2 + 2 by omega]
  · rintro ⟨G, h1⟩
    rcases Classical.em (k.B = 0) with h2 | h2
    · obtain ⟨h3, h4⟩ := G.B_zero h2
      refine Or.inl (List.mem_map.2 ⟨0, List.mem_range.2 (Nat.two_pow_pos _), ?_⟩)
      cases k; simp only at h2 h3 h4; rw [h2, h3, h4]
    · rcases Classical.em (k.A = 0) with h3 | h3
      · -- the mirror image is a different drawing
        have h4 := G.B_lt h3
        have h5 := congrArg Code.B h1
        rw [mirror_one h2 h3] at h5
        have h5 : 2 ^ (u + 2) - (k.B + 1) = k.B := h5
        have h4 : k.B + 1 < 2 ^ (u + 2) := h4
        rw [Nat.pow_succ] at h4 h5
        omega
      · have h4 := congrArg Code.B h1
        rw [mirror_two h2 h3] at h4
        have h4 : k.A = k.B := h4
        obtain ⟨a, b, x1, x2, x3, x4, x5, x6, x7, x8⟩ := G.tops h3
        rw [← h4] at x2 x5 x6
        have x9 := bit_lt x4 x2
        have x10 := bit_lt x6 x1
        have x11 : a = b := by omega
        subst x11
        rcases x8 with x8 | ⟨x8, x12⟩
        · refine Or.inl (List.mem_map.2 ⟨k.A, List.mem_range.2 (Nat.lt_of_lt_of_le x4 (Nat.pow_le_pow_right (by decide) (by omega))), ?_⟩)
          cases k; simp only at h4 x8 ⊢; rw [← h4, x8]
        · have x13 : u / 2 = a := by omega
          refine Or.inr (List.mem_map.2 ⟨k.A - 2 ^ a, List.mem_range.2 ?_, ?_⟩)
          · rw [if_pos (by omega), x13]
            rw [Nat.pow_succ] at x4; omega
          · rw [x13, Nat.add_sub_cancel' x3, ← x12]
            cases k; simp only at h4 ⊢; rw [← h4]

theorem nodup_fixed (u : Nat) : (fixed u).Nodup := by
  refine List.nodup_append.2 ⟨nodup_map_range _ (fun x y h => congrArg Code.A h) _, nodup_map_range _ (fun x y h => ?_) _, fun k h1 k' h2 h3 => ?_⟩
  · have : 2 ^ (u / 2) + x = 2 ^ (u / 2) + y := congrArg Code.A h
    omega
  · obtain ⟨x, _, rfl⟩ := List.mem_map.1 h1
    obtain ⟨y, _, rfl⟩ := List.mem_map.1 h2
    have : 0 = u / 2 + 2 := congrArg Code.E h3
    omega
theorem length_fixed (u : Nat) : (fixed u).length = if (u + 3) % 2 = 0 then 2 ^ ((u + 3 - 2) / 2) else 3 * 2 ^ ((u + 3 - 3) / 2) := by
  unfold fixed
  rw [List.length_append, List.length_map, List.length_map, List.length_range, List.length_range]
  rcases Classical.em (u % 2 = 0) with h | h
  · rw [if_pos h, if_neg (by omega), show (u + 3 - 3) / 2 = u / 2 by omega, show (u + 2) / 2 = u / 2 + 1 by omega, Nat.pow_succ]; omega
  · rw [if_neg h, if_pos (by omega), show (u + 3 - 2) / 2 = (u + 2) / 2 by omega, Nat.add_zero]

/-- one code for every pair of mirror images -/
def representatives (u : Nat) : List Code := (codes u).filter fun k => !(mirror (u + 3) k).before k

theorem mem_representatives {u : Nat} {k : Code} : k ∈ representatives u ↔ Good (u + 3) k ∧ ¬ (mirror (u + 3) k).before k = true := by
  unfold representatives
  rw [List.mem_filter, mem_codes, Bool.not_eq_true', Bool.not_eq_true]
theorem nodup_representatives (u : Nat) : (representatives u).Nodup := List.Pairwise.filter _ (nodup_codes u)
theorem length_representatives (u : Nat) : 2 * (representatives u).length = (codes u).length + (fixed u).length := by
  let μ := mirror (u + 3)
  -- three parts of the list
  have h1 : ∀ l : List Code, (∀ k ∈ l, Good (u + 3) k) →
      l.length = (l.filter fun k => (μ k).before k).length + (l.filter fun k => k.before (μ k)).length + (l.filter fun k => !((μ k).before k) && !(k.before (μ k))).length ∧
      (l.filter fun k => !((μ k).before k)).length = (l.filter fun k => k.before (μ k)).length + (l.filter fun k => !((μ k).before k) && !(k.before (μ k))).length := by
    intro l
    induction l with
    | nil => intro _; exact ⟨rfl, rfl⟩
    | cons k l ih =>
      intro h
      obtain ⟨x1, x2⟩ := ih fun k h1 => h k (List.mem_cons_of_mem _ h1)
      have x3 := not_before k (μ k)
      rw [List.filter_cons, List.filter_cons, List.filter_cons, List.filter_cons, List.length_cons]
      rcases Bool.eq_false_or_eq_true ((μ k).before k) with x4 | x4 <;> rcases Bool.eq_false_or_eq_true (k.before (μ k)) with x5 | x5
      · exact absurd ⟨x5, x4⟩ x3
      all_goals
        rw [x4, x5]
        simp only [Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, ite_true, ite_false, Bool.false_eq_true, List.length_cons]
        omega
  obtain ⟨h2, h3⟩ := h1 (codes u) fun k h => mem_codes.1 h
  have h4 : ((codes u).filter fun k => (μ k).before k).length = ((codes u).filter fun k => k.before (μ k)).length := by
    rw [← List.length_map μ]
    refine length_eq_of_mem ?_ (List.Pairwise.filter _ (nodup_codes u)) fun k => ?_
    · refine List.pairwise_map.2 (List.Pairwise.imp_of_mem (fun {k k'} x1 x2 x3 x4 => x3 ?_) (List.Pairwise.filter _ (nodup_codes u)))
      have y1 := mem_codes.1 (List.mem_filter.1 x1).1
      have y2 := mem_codes.1 (List.mem_filter.1 x2).1
      have x4 : mirror (u + 3) k = mirror (u + 3) k' := x4
      rw [← mirror_mirror y1, x4, mirror_mirror y2]
    · constructor
      · intro x1
        obtain ⟨k', x2, rfl⟩ := List.mem_map.1 x1
        obtain ⟨x3, x4⟩ := List.mem_filter.1 x2
        have x5 := mem_codes.1 x3
        refine List.mem_filter.2 ⟨mem_codes.2 (mirror_good x5), ?_⟩
        show (mirror (u + 3) k').before (mirror (u + 3) (mirror (u + 3) k')) = true
        rw [mirror_mirror x5]; exact x4
      · intro x1
        obtain ⟨x3, x4⟩ := List.mem_filter.1 x1
        have x5 := mem_codes.1 x3
        refine List.mem_map.2 ⟨mirror (u + 3) k, List.mem_filter.2 ⟨mem_codes.2 (mirror_good x5), ?_⟩, mirror_mirror x5⟩
        show (mirror (u + 3) (mirror (u + 3) k)).before (mirror (u + 3) k) = true
        rw [mirror_mirror x5]; exact x4
  have h5 : ((codes u).filter fun k => !((μ k).before k) && !(k.before (μ k))).length = (fixed u).length := by
    refine length_eq_of_mem (List.Pairwise.filter _ (nodup_codes u)) (nodup_fixed u) fun k => ?_
    rw [List.mem_filter, mem_codes, mem_fixed, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true']
    constructor
    · rintro ⟨x1, x2, x3⟩
      exact ⟨x1, eq_of_not_before x1 (by rw [show k.before (mirror (u + 3) k) = false from x3]; decide) (by rw [show (mirror (u + 3) k).before k = false from x2]; decide)⟩
    · rintro ⟨x1, x2⟩
      have x3 : k.before k = false := Bool.eq_false_iff.2 fun x3 => not_before k k ⟨x3, x3⟩
      have x4 : μ k = k := x2
      rw [x4]; exact ⟨x1, x3, x3⟩
  unfold representatives
  have h6 : ((codes u).filter fun k => !((mirror (u + 3) k).before k)).length = ((codes u).filter fun k => !((μ k).before k)).length := rfl
  omega
end

/-! ## The number of drawings -/
theorem two_cases (π : Fin 2 → Fin 2) (h : ∀ p q, π p = π q → p = q) : (∀ x, π x = 0 ↔ x = 0) ∨ (∀ x, π x = 0 ↔ ¬ x = 0) := by
  have two : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  have two' : ∀ x y : Fin 2, x ≠ y → ¬ x = 0 → y = 0 := by decide
  have h1 : π 0 ≠ π 1 := fun h2 => absurd (h _ _ h2) (by decide)
  rcases Classical.em (π 0 = 0) with h2 | h2
  · left
    intro x
    rcases two x with rfl | rfl
    · exact ⟨fun _ => rfl, fun _ => h2⟩
    · exact ⟨fun h3 => absurd (h2.trans h3.symm) h1, fun h3 => absurd h3 (by decide)⟩
  · right
    intro x
    rcases two x with rfl | rfl
    · exact ⟨fun h3 => absurd h3 h2, fun h3 => absurd rfl h3⟩
    · exact ⟨fun _ => by decide, fun _ => two' _ _ h1 h2⟩

/-- Two pages and an odd number `n = 2 m + 1` of vertices, `m ≥ 3`: the number `N` of drawings of `K_n` with the least possible number of crossings, up to symmetry. The vertices `0, …, n - 1` lie on the circle in this order.
`S D D'` means that some rotation or reflection `σ` of the circle, together with a permutation `π` of the pages, maps `D` to `D'`, up to edges between consecutive vertices. -/
theorem optimal_drawings_two_pages_count_symmetry {n m N : Nat} (hm : 3 ≤ m) (hn : n = 2 * m + 1)
    (hN : 2 * N = (3 * m - 4) * 2 ^ (m - 3) + if m % 2 = 0 then 2 ^ ((m - 2) / 2) else 3 * 2 ^ ((m - 3) / 2)) (S : BookDrawing n 2 → BookDrawing n 2 → Prop)
    (hS : ∀ D D', S D D' ↔ ∃ (σ : Fin n → Fin n) (π : Fin 2 → Fin 2), ((∃ s, ∀ i, (σ i).val = (i.val + s) % n) ∨ (∃ s, ∀ i, ((σ i).val + i.val) % n = s)) ∧
      (∀ p q, π p = π q → p = q) ∧ ∀ i j, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → D'.page (σ i) (σ j) = π (D.page i j)) :
    ∃ f : Fin N → BookDrawing n 2, (∀ a, (∀ i, (f a).pos i = i.val) ∧ IsCrossingNumber n 2 (crossings (f a))) ∧ (∀ a b, S (f a) (f b) → a = b) ∧
      ∀ D : BookDrawing n 2, (∀ i, D.pos i = i.val) → IsCrossingNumber n 2 (crossings D) → ∃ a, S (f a) D := by
  obtain ⟨u, rfl⟩ : ∃ u, m = u + 3 := ⟨m - 3, by omega⟩
  have h0 : 0 < n := by omega
  have hl : (representatives u).length = N := by
    have h1 := length_representatives u
    rw [length_codes, length_fixed] at h1
    have h2 : (3 * (u + 3) - 4) * 2 ^ (u + 3 - 3) = (3 * u + 5) * 2 ^ u := by rw [Nat.add_sub_cancel, show 3 * (u + 3) - 4 = 3 * u + 5 by omega]
    rw [h2] at hN
    omega
  have ha : ∀ a : Fin N, a.val < (representatives u).length := fun a => by rw [hl]; exact a.isLt
  have same : ∀ x y z : Fin 2, (z = 0 ↔ x = 0) → (z = 0 ↔ y = 0) → x = y := by decide
  have diff : ∀ x y z : Fin 2, (z = 0 ↔ x = 0) → (z = 0 ↔ ¬ y = 0) → x ≠ y := by decide
  have diff' : ∀ x y z : Fin 2, (z = 0 ↔ ¬ x = 0) → (z = 0 ↔ y = 0) → x ≠ y := by decide
  have same' : ∀ x y z : Fin 2, (z = 0 ↔ ¬ x = 0) → (z = 0 ↔ ¬ y = 0) → x = y := by decide
  refine ⟨fun a => draw n (u + 3) 0 ((representatives u)[a.val]'(ha a)), fun a => ⟨fun _ => rfl, ?_⟩, fun a b h => ?_, fun D h1 h2 => ?_⟩
  · exact draw_optimal hm hn _ (mem_representatives.1 (List.getElem_mem (ha a))).1
  · obtain ⟨G, r1⟩ := mem_representatives.1 (List.getElem_mem (ha a))
    obtain ⟨G', r2⟩ := mem_representatives.1 (List.getElem_mem (ha b))
    have inj : ∀ i j (hi : i < (representatives u).length) (hj : j < (representatives u).length),
        (representatives u)[i] = (representatives u)[j] → i = j := by
      intro i j hi hj eq
      have pw := List.pairwise_iff_getElem.1 (nodup_representatives u)
      rcases lt_trichotomy i j with h | h | h
      · exact (pw i j hi hj h eq).elim
      · exact h
      · exact (pw j i hj hi h eq.symm).elim
    refine Fin.ext (inj _ _ (ha a) (ha b) ?_)
    obtain ⟨σ, π, h1, h2, h3⟩ := (hS _ _).1 h
    have h3 : ∀ i j : Fin n, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → (draw n (u + 3) 0 ((representatives u)[b.val]'(ha b))).page (σ i) (σ j) = π ((draw n (u + 3) 0 ((representatives u)[a.val]'(ha a))).page i j) := h3
    generalize (representatives u)[a.val]'(ha a) = k at *
    generalize (representatives u)[b.val]'(ha b) = k' at *
    rcases h1 with ⟨s, h1⟩ | ⟨s, h1⟩
    · refine (draw_inj hm hn h0 (Nat.mod_lt (0 + 2 * s) h0) G G' ?_).2
      rcases two_cases π h2 with h4 | h4
      · exact Or.inl fun i j x1 x2 => same _ _ _ ((h3 i j x1 x2) ▸ h4 _) (draw_rotate (h1 i) (h1 j))
      · exact Or.inr fun i j x1 x2 => diff' _ _ _ ((h3 i j x1 x2) ▸ h4 _) (draw_rotate (h1 i) (h1 j))
    · have hs : s < n := by rw [← h1 ⟨0, h0⟩]; exact Nat.mod_lt _ h0
      obtain ⟨t', h5, h6⟩ := draw_mirror hm hn h0 hs G' h1
      have h7 : k = mirror (u + 3) k' := by
        refine (draw_inj hm hn h0 h5 G (mirror_good G') ?_).2
        rcases two_cases π h2 with h4 | h4 <;> rcases h6 with h6 | h6
        · exact Or.inl fun i j x1 x2 => same _ _ _ ((h3 i j x1 x2) ▸ h4 _) (h6 i j (level_bounds hn x1 x2).1)
        · exact Or.inr fun i j x1 x2 => diff _ _ _ ((h3 i j x1 x2) ▸ h4 _) (h6 i j (level_bounds hn x1 x2).1)
        · exact Or.inr fun i j x1 x2 => diff' _ _ _ ((h3 i j x1 x2) ▸ h4 _) (h6 i j (level_bounds hn x1 x2).1)
        · exact Or.inl fun i j x1 x2 => same' _ _ _ ((h3 i j x1 x2) ▸ h4 _) (h6 i j (level_bounds hn x1 x2).1)
      rw [h7] at r1 ⊢
      rw [mirror_mirror G'] at r1
      exact eq_of_not_before G' r1 r2
  · obtain ⟨t, k, h3, G, p, h4⟩ := draw_complete hm hn D h1 h2
    have h5 : ∀ x y : Fin n, 1 ≤ level n x.val y.val → (D.page x y = p ↔ (draw n (u + 3) t k).page x y = 0) := by
      intro x y x1
      have x2 := x.isLt
      have x3 := y.isLt
      rcases (by unfold level at x1; omega : (x.val + 2 ≤ y.val ∧ y.val + 2 ≤ x.val + n) ∨ (y.val + 2 ≤ x.val ∧ x.val + 2 ≤ y.val + n)) with x4 | x4
      · exact h4 x y x4.1 x4.2
      · rw [D.page_symm, (draw n (u + 3) t k).page_symm]; exact h4 y x x4.1 x4.2
    have back : ∀ t, t < n → ∃ s, (t + 2 * s) % n = 0 := by
      intro t ht
      refine ⟨(n - t) * (u + 4), ?_⟩
      have x1 : 2 * ((n - t) * (u + 4)) = n * (n - t) + (n - t) := by rw [Nat.mul_left_comm, show 2 * (u + 4) = n + 1 by omega, Nat.mul_succ, Nat.mul_comm]
      rw [x1, show t + (n * (n - t) + (n - t)) = n + n * (n - t) by omega, Nat.add_mul_mod_self_left, Nat.mod_self]
    -- the permutation of the pages
    have perm : ∀ (q : Fin 2), ∃ π : Fin 2 → Fin 2, (∀ p q, π p = π q → p = q) ∧ ∀ x y : Fin 2, (x = q ↔ y = 0) → x = π y := by
      intro q
      rcases (by decide : ∀ q : Fin 2, q = 0 ∨ q = 1) q with rfl | rfl
      · exact ⟨fun x => x, fun _ _ h => h, by decide⟩
      · exact ⟨fun x => if x = 0 then 1 else 0, by decide, by decide⟩
    have exch : ∀ p : Fin 2, ∃ q : Fin 2, ∀ x, x = p ↔ ¬ x = q := by decide
    rcases Classical.em ((mirror (u + 3) k).before k = true) with h6 | h6
    · -- the mirror image is the representative
      have G' := mirror_good G
      obtain ⟨a, h7, h8⟩ := List.getElem_of_mem (mem_representatives.2 ⟨G', fun h7 => by rw [mirror_mirror G] at h7; exact not_before _ _ ⟨h6, h7⟩⟩)
      obtain ⟨t', h9, h10⟩ := draw_mirror hm hn h3 h0 G (σ := fun i => ⟨(n - i.val) % n, Nat.mod_lt _ h0⟩) (s := 0) fun i => by
        show ((n - i.val) % n + i.val) % n = 0
        rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt i.isLt), Nat.mod_self]
      obtain ⟨s, h11⟩ := back t' h9
      let ρ : Fin n → Fin n := fun i => ⟨(i.val + s) % n, Nat.mod_lt _ h0⟩
      let σ : Fin n → Fin n := fun i => ⟨(n - (ρ i).val) % n, Nat.mod_lt _ h0⟩
      have h12 : ∀ i j : Fin n, 1 ≤ level n i.val j.val → 1 ≤ level n (ρ i).val (ρ j).val := fun i j h => by
        show 1 ≤ level n ((i.val + s) % n) ((j.val + s) % n)
        rw [level_rotate i.isLt j.isLt]; exact h
      have h13 : ∀ i : Fin n, ((σ i).val + (ρ i).val) % n = 0 := fun i => by
        show ((n - (ρ i).val) % n + (ρ i).val) % n = 0
        rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt (ρ i).isLt), Nat.mod_self]
      have h14 : ∀ i j : Fin n, 1 ≤ level n i.val j.val → 1 ≤ level n (σ i).val (σ j).val := fun i j h => by
        rw [level_reflect (ρ i).isLt (ρ j).isLt (σ i).isLt (σ j).isLt (h13 i) (h13 j)]; exact h12 i j h
      have h15 : ∀ i j : Fin n, (draw n (u + 3) t' (mirror (u + 3) k)).page (ρ i) (ρ j) = 0 ↔ (draw n (u + 3) 0 (mirror (u + 3) k)).page i j = 0 := fun i j => by
        have := draw_rotate (n := n) (m := u + 3) (t := t') (s := s) (k := mirror (u + 3) k) (i := i) (j := j) (i' := ρ i) (j' := ρ j) rfl rfl
        rwa [h11] at this
      have h16 : ∃ q : Fin 2, ∀ i j : Fin n, 1 ≤ level n i.val j.val → (D.page (σ i) (σ j) = q ↔ (draw n (u + 3) 0 (mirror (u + 3) k)).page i j = 0) := by
        rcases h10 with h10 | h10
        · exact ⟨p, fun i j x1 => (h5 _ _ (h14 i j x1)).trans ((h10 _ _ (h12 i j x1)).trans (h15 i j))⟩
        · obtain ⟨q, hq⟩ := exch p
          refine ⟨q, fun i j x1 => ?_⟩
          have x2 := (hq _).symm.trans ((h5 _ _ (h14 i j x1)).trans (h10 _ _ (h12 i j x1)))
          exact (Decidable.not_iff_not.1 x2).trans (h15 i j)
      obtain ⟨q, h17⟩ := h16
      obtain ⟨π, h18, h19⟩ := perm q
      refine ⟨⟨a, by rw [← hl]; exact h7⟩, (hS _ _).2 ⟨σ, π, Or.inr ⟨(n - s % n) % n, fun i => ?_⟩, h18, fun i j x1 x2 => h19 _ _ ?_⟩⟩
      · have x1 := h13 i
        have x2 : ((σ i).val + (i.val + s) % n) % n = 0 := x1
        rw [Nat.add_mod_mod, ← Nat.add_assoc, ← Nat.add_mod_mod] at x2
        have x3 := Nat.mod_lt s h0
        have x4 : ((σ i).val + i.val + s % n + (n - s % n)) % n = (n - s % n) % n := by rw [← Nat.mod_add_mod, x2, Nat.zero_add]
        rw [show (σ i).val + i.val + s % n + (n - s % n) = (σ i).val + i.val + n by omega, Nat.add_mod_right] at x4
        exact x4
      · show _ ↔ (draw n (u + 3) 0 ((representatives u)[a])).page i j = 0
        rw [h8]; exact h17 i j (level_bounds hn x1 x2).1
    · obtain ⟨a, h7, h8⟩ := List.getElem_of_mem (mem_representatives.2 ⟨G, h6⟩)
      obtain ⟨s, h11⟩ := back t h3
      let ρ : Fin n → Fin n := fun i => ⟨(i.val + s) % n, Nat.mod_lt _ h0⟩
      have h12 : ∀ i j : Fin n, 1 ≤ level n i.val j.val → 1 ≤ level n (ρ i).val (ρ j).val := fun i j h => by
        show 1 ≤ level n ((i.val + s) % n) ((j.val + s) % n)
        rw [level_rotate i.isLt j.isLt]; exact h
      have h15 : ∀ i j : Fin n, (draw n (u + 3) t k).page (ρ i) (ρ j) = 0 ↔ (draw n (u + 3) 0 k).page i j = 0 := fun i j => by
        have := draw_rotate (n := n) (m := u + 3) (t := t) (s := s) (k := k) (i := i) (j := j) (i' := ρ i) (j' := ρ j) rfl rfl
        rwa [h11] at this
      obtain ⟨π, h18, h19⟩ := perm p
      refine ⟨⟨a, by rw [← hl]; exact h7⟩, (hS _ _).2 ⟨ρ, π, Or.inl ⟨s, fun _ => rfl⟩, h18, fun i j x1 x2 => h19 _ _ ?_⟩⟩
      show _ ↔ (draw n (u + 3) 0 ((representatives u)[a])).page i j = 0
      rw [h8]; exact (h5 _ _ (h12 i j (level_bounds hn x1 x2).1)).trans (h15 i j)
end KPageCrossing

end OMA.S_oeis_a226917_c2

namespace OMA.S_oeis_a226917_c2

/-! ### 五个顶点

五条对角线按起点排列，首尾相接形成一个交叉图五环。只有同页的相邻对
贡献交叉。下面在全部 32 个分页方案上验证，恰有一次交叉的方案都可由
标准画法旋转、换页得到。 -/

open KPageCrossing

private def pentagon : BookDrawing 5 2 := blockDrawing 5 2 (by decide)

private def pentCost (a b c d e : Fin 2) : ℕ :=
  (if a.val = b.val then 1 else 0) +
    ((if a.val = e.val then 1 else 0) +
    ((if d.val = e.val then 1 else 0) +
    ((if d.val = c.val then 1 else 0) + (if b.val = c.val then 1 else 0))))

private theorem pentCrossings (D : BookDrawing 5 2) (h : ∀ i, D.pos i = i.val) :
    crossings D = pentCost (D.page 0 2) (D.page 1 3) (D.page 2 4) (D.page 3 0) (D.page 4 1) := by
  rw [natural_order (by decide) D h, D.page_symm 3 0, D.page_symm 4 1]
  simp only [T, t4, t3, t2, sumN, Nat.zero_add, Nat.add_zero]
  rfl

set_option maxHeartbeats 800000 in
private theorem pentPatterns :
    ∀ a b c d e : Fin 2, pentCost a b c d e = 1 →
      ∃ (s : Fin 5) (p : Fin 2), ∀ i : Fin 5,
        (![a, b, c, d, e] : Fin 5 → Fin 2) (i + s) = pentagon.page i (i + 2) + p := by
  decide +kernel

private theorem countFive : HasCount 5 1 := by
  refine ⟨fun _ => pentagon, fun _ => ⟨fun _ => rfl, ?_⟩,
    fun _ _ _ => Subsingleton.elim _ _, fun D hpos hopt => ⟨0, ?_⟩⟩
  · exact (isCrossingNumber_iff (by decide) pentagon).2 (upper_bound 5 2 (by decide))
  · have hc := (crossing_number_two 5 (crossings D)).1 hopt
    rw [pentCrossings D hpos] at hc
    obtain ⟨s, p, hs⟩ := pentPatterns (D.page 0 2) (D.page 1 3) (D.page 2 4)
      (D.page 3 0) (D.page 4 1) (by omega)
    have ht : (![D.page 0 2, D.page 1 3, D.page 2 4, D.page 3 0, D.page 4 1] :
        Fin 5 → Fin 2) = fun i => D.page i (i + 2) := by
      funext i
      fin_cases i <;> rfl
    rw [ht] at hs
    refine ⟨fun i => i + s, fun q => q + p, Or.inl ⟨s.val, fun _ => rfl⟩,
      fun _ _ h => add_right_cancel h, ?_⟩
    intro i j h₁ h₂
    have hdiag : ∀ x y : Fin 5, x.val + 2 ≤ y.val → y.val + 2 ≤ x.val + 5 →
        y = x + 2 ∨ x = y + 2 := by decide
    change D.page (i + s) (j + s) = pentagon.page i j + p
    rcases hdiag i j h₁ h₂ with rfl | rfl
    · rw [add_right_comm i 2 s]
      exact hs i
    · rw [D.page_symm, pentagon.page_symm, add_right_comm j 2 s]
      exact hs j

end OMA.S_oeis_a226917_c2

namespace OMA.S_oeis_a226917_c2

/-! ### 从代表系计数推出两个猜想

令 u = n - 3。反射在编码上是对合，故两倍的类数是编码总数与不动点数之和。
前者为 (3u + 5) 2^u，后者每隔两步翻倍。 -/

private def counts : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | u + 3 => (KPageCrossing.representatives u).length

private def mirrorCount (u : ℕ) : ℕ :=
  if (u + 3) % 2 = 0 then 2 ^ ((u + 1) / 2) else 3 * 2 ^ (u / 2)

private theorem twice_count (u : ℕ) :
    2 * counts (u + 3) = (3 * u + 5) * 2 ^ u + mirrorCount u := by
  rw [counts, KPageCrossing.length_representatives, KPageCrossing.length_codes,
    KPageCrossing.length_fixed]
  rfl

private theorem enumerates (n : ℕ) (hn : 2 ≤ n) : HasCount (2 * n + 1) (counts n) := by
  rcases eq_or_lt_of_le hn with h | h
  · subst n
    exact countFive
  obtain ⟨u, rfl⟩ : ∃ u, n = u + 3 := ⟨n - 3, by omega⟩
  refine KPageCrossing.optimal_drawings_two_pages_count_symmetry
    (m := u + 3) (by omega) rfl ?_ SameDrawing (fun _ _ => Iff.rfl)
  rw [twice_count, show 3 * (u + 3) - 4 = 3 * u + 5 by omega]
  rfl

private theorem mirror_step (u : ℕ) : mirrorCount (u + 2) = 2 * mirrorCount u := by
  unfold mirrorCount
  rw [show (u + 2 + 3) % 2 = (u + 3) % 2 by omega,
      show (u + 2 + 1) / 2 = (u + 1) / 2 + 1 by omega,
      show (u + 2) / 2 = u / 2 + 1 by omega]
  split <;> rw [pow_succ] <;> ring

private theorem small_counts :
    counts 0 = 0 ∧ counts 1 = 0 ∧ counts 2 = 1 ∧ counts 3 = 4 ∧
    counts 4 = 9 ∧ counts 5 = 25 ∧ counts 6 = 58 := by
  have h₀ := twice_count 0
  have h₁ := twice_count 1
  have h₂ := twice_count 2
  have h₃ := twice_count 3
  norm_num [mirrorCount] at h₀ h₁ h₂ h₃
  exact ⟨rfl, rfl, rfl, by omega, by omega, by omega, by omega⟩

private theorem recurrence (n : ℕ) :
    counts (n+6) + 2 * counts (n+4) + 8 * counts (n+3) =
      4 * counts (n+5) + 8 * counts (n+2) := by
  cases n with
  | zero =>
    obtain ⟨_, _, h₂, h₃, h₄, h₅, h₆⟩ := small_counts
    norm_num [h₂, h₃, h₄, h₅, h₆]
  | succ u =>
    have h₀ := twice_count u
    have h₁ := twice_count (u+1)
    have h₂ := twice_count (u+2)
    have h₃ := twice_count (u+3)
    have h₄ := twice_count (u+4)
    have h := mirror_step u
    have h' := mirror_step (u+1)
    have h'' := mirror_step (u+2)
    have linear : (3 * (u+4) + 5) * 2^(u+4) + 2 * ((3 * (u+2) + 5) * 2^(u+2)) +
        8 * ((3 * (u+1) + 5) * 2^(u+1)) =
        4 * ((3 * (u+3) + 5) * 2^(u+3)) + 8 * ((3 * u + 5) * 2^u) := by
      simp only [pow_add]
      ring
    change counts (u+4+3) + 2 * counts (u+2+3) + 8 * counts (u+1+3) =
      4 * counts (u+3+3) + 8 * counts (u+3)
    change mirrorCount (u+3) = 2 * mirrorCount (u+1) at h'
    change mirrorCount (u+4) = 2 * mirrorCount (u+2) at h''
    omega

open PowerSeries

private theorem generating :
    PowerSeries.mk (fun n => (counts n : ℤ)) * ((2 * X - 1) ^ 2 * (2 * X ^ 2 - 1)) =
      (-(X ^ 2 * (5 * X ^ 3 - 5 * X ^ 2 + 1)) : PowerSeries ℤ) := by
  let F := PowerSeries.mk (fun n => (counts n : ℤ))
  have expand : F * ((2 * X - 1) ^ 2 * (2 * X ^ 2 - 1)) =
      8 • (F * X ^ 4) - 8 • (F * X ^ 3) - 2 • (F * X ^ 2) + 4 • (F * X ^ 1) - F := by
    simp only [nsmul_eq_mul]
    ring
  have numer : (-(X ^ 2 * (5 * X ^ 3 - 5 * X ^ 2 + 1)) : PowerSeries ℤ) =
      5 • X ^ 4 - 5 • X ^ 5 - X ^ 2 := by
    simp only [nsmul_eq_mul]
    ring
  rw [expand, numer]
  apply PowerSeries.ext
  intro n
  simp only [map_add, map_sub, map_nsmul, coeff_mul_X_pow', coeff_X_pow, F, coeff_mk]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  by_cases hn : n < 6
  · obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, _⟩ := small_counts
    interval_cases n <;> norm_num [h₀, h₁, h₂, h₃, h₄, h₅]
  · obtain ⟨u, rfl⟩ : ∃ u, n = u + 6 := ⟨n - 6, by omega⟩
    have h := recurrence u
    simp only [if_pos (show 4 ≤ u + 6 by omega), if_pos (show 3 ≤ u + 6 by omega),
      if_pos (show 2 ≤ u + 6 by omega), if_pos (show 1 ≤ u + 6 by omega),
      if_neg (show u + 6 ≠ 4 by omega), if_neg (show u + 6 ≠ 5 by omega),
      if_neg (show u + 6 ≠ 2 by omega)]
    change 8 * (counts (u+2) : ℤ) - 8 * counts (u+3) - 2 * counts (u+4) +
      4 * counts (u+5) - counts (u+6) = 5 * 0 - 5 * 0 - 0
    omega

end OMA.S_oeis_a226917_c2

open OMA.S_oeis_a226917_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a226917_c2.main := by
  exact ⟨counts, rfl, rfl, enumerates, recurrence, generating⟩

/-

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
