import OMAStatements.S_oeis_a219211_c2

open OMA.S_oeis_a219211_c2

namespace Hardin

-- 按字典序将输入行分成五段，行最小值依次为 0、1、0、1、2。
abbrev R := Fin 5
abbrev D := Fin 3
abbrev Q := Fin 11
abbrev Word (n : ℕ) := Fin (n+1) → D
abbrev Input (n : ℕ) := Fin (n+1) → R

def digit (i : R) : D :=
  if i = 4 then 2 else if i = 1 ∨ i = 3 then 1 else 0

-- y 是当前行与上一行的共同最小值，首行只取自身的最小值。
def emit : (n : ℕ) → Input n → D → Word n
  | 0, _, y => fun _ => y
  | n+1, w, y => Fin.cons (min y (digit (w (Fin.succ 0))))
      (emit n (fun j => w j.succ) (min (digit (w 0)) (digit (w (Fin.succ 0)))))

-- 每个确定状态记录所有可能的配对（当前行所属段，y）。
def live (s : Q) (i : R) (y : D) : Bool :=
  match s.val with
  | 0 => decide (y = digit i)
  | 1 => decide (y = 0)
  | 2 => decide ((i = 1 ∨ i ≥ 3) ∧ y = 1)
  | 3 => decide (i = 4 ∧ y = 2)
  | 4 => decide (y ≤ digit i)
  | 5 => false
  | 6 => decide (i = 2 ∧ y = 0)
  | 7 => decide ((i = 1 ∨ i ≥ 3) ∧ 1 ≤ y ∧ y ≤ digit i)
  | 8 => decide (2 ≤ i ∧ y = 0)
  | 9 => decide (2 ≤ i ∧ y ≤ digit i)
  | _ => decide (3 ≤ i ∧ 1 ≤ y ∧ y ≤ digit i)

def step (s : Q) (x : D) : Q :=
  match s.val, x.val with
  | 0, 0 => 1
  | 0, 1 => 2
  | 0, _ => 3
  | 1, 0 => 4
  | 2, 0 => 6
  | 2, 1 => 7
  | 3, 2 => 3
  | 4, 0 => 4
  | 4, 1 => 7
  | 4, _ => 3
  | 6, 0 => 8
  | 7, 0 => 6
  | 7, 1 => 7
  | 7, _ => 3
  | 8, 0 => 9
  | 9, 0 => 9
  | 9, 1 => 10
  | 9, _ => 3
  | 10, 1 => 10
  | 10, 2 => 3
  | _, _ => 5

set_option maxHeartbeats 2000000 in
theorem step_spec : ∀ (s : Q) (x : D) (j : R) (z : D),
    live (step s x) j z = true ↔
    ∃ (i : R) (y : D), live s i y = true ∧ i ≤ j ∧
      min y (digit j) = x ∧ min (digit i) (digit j) = z := by
  decide +kernel

def lastDigits (s : Q) : Finset D :=
  Finset.univ.filter fun y => ∃ i, live s i y = true

def words : (n : ℕ) → Q → Finset (Word n)
  | 0, s => (lastDigits s).image (fun y _ => y)
  | n+1, s => Finset.univ.biUnion fun x : D =>
      (words n (step s x)).image (fun v => Fin.cons (α := fun _ => D) x v)

def count : ℕ → Q → ℤ
  | 0, s => (lastDigits s).card
  | n+1, s => count n (step s 0) + count n (step s 1) + count n (step s 2)

theorem card_words (n : ℕ) (s : Q) : ((words n s).card : ℤ) = count n s := by
  induction n generalizing s with
  | zero =>
    rw [words, Finset.card_image_of_injective, count]
    exact fun x y h => congrFun h 0
  | succ n ih =>
    rw [words, Finset.card_biUnion]
    · simp only [Finset.card_image_of_injective _ (Fin.cons_right_injective _),
        Nat.cast_sum, ih]
      rw [count, Fin.sum_univ_three, add_assoc]
    · intro x _ y _ hxy
      refine Finset.disjoint_left.mpr ?_
      intro u hu hv
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hv
      exact hxy (Fin.cons_inj.mp hw).1.symm

def delta (n : ℕ) (s : Q) : ℤ :=
  count (n+5) s - 5*count (n+4) s + 10*count (n+3) s -
    10*count (n+2) s + 5*count (n+1) s - count n s

-- 长度 1 至 9 的计数表，由初值和单步递推逐行验证。
def table (n : ℕ) (s : Q) : ℤ :=
  (match n with
   | 0 => [3, 1, 1, 1, 3, 0, 1, 2, 1, 3, 2]
   | 1 => [3, 3, 3, 1, 6, 0, 1, 4, 3, 6, 3]
   | 2 => [7, 6, 5, 1, 11, 0, 3, 6, 6, 10, 4]
   | 3 => [12, 11, 9, 1, 18, 0, 6, 10, 10, 15, 5]
   | 4 => [21, 18, 16, 1, 29, 0, 10, 17, 15, 21, 6]
   | 5 => [35, 29, 27, 1, 47, 0, 15, 28, 21, 28, 7]
   | 6 => [57, 47, 43, 1, 76, 0, 21, 44, 28, 36, 8]
   | 7 => [91, 76, 65, 1, 121, 0, 28, 66, 36, 45, 9]
   | 8 => [142, 121, 94, 1, 188, 0, 36, 95, 45, 55, 10]
   | _ => [] : List ℤ).getD s.val 0

theorem count_table (n : ℕ) (hn : n ≤ 8) (s : Q) : count n s = table n s := by
  induction n generalizing s with
  | zero =>
    have base : ∀ t, count 0 t = table 0 t := by decide +kernel
    exact base s
  | succ n ih =>
    have cert : ∀ (k : Fin 8) (t : Q),
        table k (step t 0) + table k (step t 1) + table k (step t 2) =
        table (k.val + 1) t := by decide +kernel
    rw [count, ih (by omega), ih (by omega), ih (by omega)]
    exact cert ⟨n, hn⟩ s

theorem delta_base : ∀ s, delta 3 s = 0 := by
  unfold delta
  simp only [count_table _ (by decide : 3+5 ≤ 8), count_table _ (by decide : 3+4 ≤ 8),
    count_table _ (by decide : 3+3 ≤ 8), count_table _ (by decide : 3+2 ≤ 8),
    count_table _ (by decide : 3+1 ≤ 8), count_table _ (by decide : 3 ≤ 8)]
  decide +kernel

theorem delta_zero (n : ℕ) (s : Q) : delta (n+3) s = 0 := by
  induction n generalizing s with
  | zero => exact delta_base s
  | succ n ih =>
    have h (m : ℕ) : delta (m+1) s =
        delta m (step s 0) + delta m (step s 1) + delta m (step s 2) := by
      unfold delta
      have e (k : ℕ) : count (k+1) s =
          count k (step s 0) + count k (step s 1) + count k (step s 2) := by rw [count]
      rw [e (m+5), e (m+4), e (m+3), e (m+2), e (m+1), e m]
      ring
    change delta (n+3+1) s = 0
    rw [h, ih, ih, ih, add_zero, add_zero]

theorem cons_mono {n : ℕ} (i : R) (w : Input n) (hi : i ≤ w 0) (hw : Monotone w) :
    Monotone (Fin.cons (α := fun _ => R) i w) := by
  intro j k hjk
  cases j using Fin.cases <;> cases k using Fin.cases
  · exact le_rfl
  · rename_i k
    simpa only [Fin.cons_zero, Fin.cons_succ] using
      hi.trans (hw (Fin.zero_le k))
  · exact False.elim (Fin.succ_ne_zero _ (le_antisymm hjk (Fin.zero_le _)))
  · rw [Fin.cons_succ, Fin.cons_succ]
    exact hw (Fin.succ_le_succ_iff.mp hjk)

theorem mem_words (n : ℕ) (s : Q) (u : Word n) :
    u ∈ words n s ↔ ∃ (w : Input n) (y : D),
      Monotone w ∧ live s (w 0) y = true ∧ emit n w y = u := by
  induction n generalizing s with
  | zero =>
    rw [words, Finset.mem_image]
    simp only [lastDigits, Finset.mem_filter, Finset.mem_univ, true_and, emit]
    constructor
    · rintro ⟨y, ⟨i, hi⟩, rfl⟩
      exact ⟨fun _ => i, y, monotone_const, hi, rfl⟩
    · rintro ⟨w, y, _, h, rfl⟩
      exact ⟨y, ⟨w 0, h⟩, rfl⟩
  | succ n ih =>
    simp only [words, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨x, v, hv, rfl⟩
      obtain ⟨w, z, hw, hl, rfl⟩ := (ih _ _).mp hv
      obtain ⟨i, y, h, hi, rfl, rfl⟩ := (step_spec _ _ _ _).mp hl
      refine ⟨Fin.cons i w, y, cons_mono i w hi hw, ?_, ?_⟩
      · simpa only [Fin.cons_zero] using h
      · simp only [emit, Fin.cons_zero, Fin.cons_succ]
    · rintro ⟨w, y, hw, hl, rfl⟩
      let t : Input n := fun j => w j.succ
      let z := min (digit (w 0)) (digit (t 0))
      refine ⟨min y (digit (t 0)), emit n t z, (ih _ _).mpr ?_, ?_⟩
      · refine ⟨t, z, ?_, (step_spec _ _ _ _).mpr ?_, rfl⟩
        · exact fun _ _ h => hw (Fin.succ_le_succ_iff.mpr h)
        · exact ⟨w 0, y, hl, hw (Fin.zero_le _), rfl, rfl⟩
      · simp only [emit, t, z]

theorem valMin : ∀ x y : D, (min x y).val = min x.val y.val := by decide +kernel

-- 输出值的下界等价于邻域内各行最小值的共同下界。
theorem emit_bound (n : ℕ) (w : Input n) (y : D) (hy : y ≤ digit (w 0))
    (i : Fin (n+1)) (d : ℕ) :
    d ≤ (emit n w y i).val ↔
    (i = 0 → d ≤ y.val) ∧
    ∀ r, Nat.dist r.val i.val ≤ 1 → d ≤ (digit (w r)).val := by
  induction n generalizing y with
  | zero =>
    rw [emit]
    constructor
    · intro h
      refine ⟨fun _ => h, fun r _ => ?_⟩
      rw [show r = 0 by apply Fin.ext; change r.val = 0; omega]
      exact le_trans h (show y.val ≤ (digit (w 0)).val from hy)
    · exact fun h => h.1 (by apply Fin.ext; change i.val = 0; omega)
  | succ n ih =>
    rw [emit]
    cases i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero, valMin, le_min_iff]
      constructor
      · rintro ⟨h, g⟩
        refine ⟨fun _ => h, fun r hr => ?_⟩
        rw [Fin.val_zero, Nat.dist_zero_right] at hr
        rcases show r.val = 0 ∨ r.val = 1 by omega with h0 | h1
        · rw [show r = 0 from Fin.ext h0]
          exact h.trans hy
        · rw [show r = Fin.succ (0 : Fin (n+1)) from Fin.ext h1]
          exact g
      · intro h
        exact ⟨h.1 rfl, h.2 _ (by simp [Nat.dist])⟩
    | succ i =>
      rw [Fin.cons_succ, ih _ _ (min_le_right _ _)]
      constructor
      · rintro ⟨h, g⟩
        refine ⟨fun he => False.elim (Fin.succ_ne_zero i he), fun r hr => ?_⟩
        cases r using Fin.cases with
        | zero =>
          rw [Fin.val_zero, Nat.dist_zero_left] at hr
          have hi : i = 0 := by
            apply Fin.ext
            rw [Fin.val_zero]
            rw [Fin.val_succ] at hr
            omega
          have hd := h hi
          rw [valMin] at hd
          exact (le_min_iff.mp hd).1
        | succ r =>
          exact g r (by simpa only [Fin.val_succ, Nat.dist_succ_succ] using hr)
      · rintro ⟨_, g⟩
        constructor
        · rintro rfl
          rw [valMin, le_min_iff]
          exact ⟨g _ (by simp [Nat.dist]), g _ (by simp)⟩
        · intro r hr
          exact g r.succ (by simpa only [Fin.val_succ, Nat.dist_succ_succ] using hr)

def expand {n : ℕ} (u : Word n) : Fin (n+1) → Fin 2 → ℕ :=
  fun i _ => (u i).val

theorem expand_inj (n : ℕ) : Function.Injective (@expand n) := by
  intro u v h
  funext i
  exact Fin.ext (congrFun (congrFun h i) 0)

theorem output_eq {n : ℕ} (m : OMA.S_oeis_a219211_c2.Matrix (n+1)) (w : Input n)
    (hm : ∀ r, min (m r 0) (m r 1) = digit (w r)) :
    output m = expand (emit n w (digit (w 0))) := by
  funext i j
  refine eq_of_forall_le_iff fun d => ?_
  unfold output expand
  rw [emit_bound _ _ _ le_rfl]
  refine (le_csInf_iff (OrderBot.bddBelow _) ?_).trans ?_
  · exact ⟨(m i j).val, i, j, ⟨by simp, by simp⟩, rfl⟩
  have hcol (c : Fin 2) : Nat.dist c.val j.val ≤ 1 := by unfold Nat.dist; omega
  constructor
  · intro h
    have g (r : Fin (n+1)) (hr : Nat.dist r.val i.val ≤ 1) :
        d ≤ (digit (w r)).val := by
      rw [← hm, valMin, le_min_iff]
      exact ⟨h _ ⟨r, 0, ⟨hr, hcol _⟩, rfl⟩, h _ ⟨r, 1, ⟨hr, hcol _⟩, rfl⟩⟩
    exact ⟨fun hi => g 0 (by simp [hi]), g⟩
  · rintro ⟨_, h⟩ _ ⟨r, c, ⟨hr, _⟩, rfl⟩
    have g := h r hr
    rw [← hm, valMin, le_min_iff] at g
    fin_cases c
    · exact g.1
    · exact g.2

-- 将九种输入行映射到五段。
def block (x y : D) : R :=
  if x = 0 then 0 else if x = 1 then (if y = 0 then 0 else 1)
  else if y = 0 then 2 else if y = 1 then 3 else 4

theorem block_digit : ∀ x y, min x y = digit (block x y) := by decide +kernel

theorem block_mono : ∀ a b c d : D,
    (a < c ∨ (a = c ∧ b ≤ d)) → block a b ≤ block c d := by decide +kernel

theorem lex_block {u v : Fin 2 → D} (h : lexLE u v) :
    block (u 0) (u 1) ≤ block (v 0) (v 1) := by
  rcases h with rfl | ⟨k, hk, he⟩
  · exact le_rfl
  apply block_mono
  fin_cases k
  · exact Or.inl hk
  · exact Or.inr ⟨he 0 (by decide), hk.le⟩

-- 各段的代表元依次为 01、12、20、21 和 22。首行若为 20 或 21，
-- 分别改用 01 或 12 即可满足列排序，且行最小值不变。
def rep (i : R) (j : Fin 2) : D :=
  if j = 0 then (if i = 0 then 0 else if i = 1 then 1 else 2)
  else if i = 2 then 0 else if i = 0 ∨ i = 3 then 1 else 2

def first (i : R) : R := if i = 2 then 0 else if i = 3 then 1 else i

theorem rep_mono : ∀ i k : R, i ≤ k →
    (rep i 0 < rep k 0 ∨ (rep i 0 = rep k 0 ∧ rep i 1 ≤ rep k 1)) := by
  decide +kernel

theorem lex_rep {i k : R} (h : i ≤ k) : lexLE (rep i) (rep k) := by
  rcases rep_mono i k h with h0 | ⟨h0, h1⟩
  · exact Or.inr ⟨0, h0, fun j hj => False.elim (by omega)⟩
  rcases h1.eq_or_lt with he | hl
  · left
    funext j
    fin_cases j
    · exact h0
    · exact he
  · refine Or.inr ⟨1, hl, fun j hj => ?_⟩
    rwa [show j = 0 by omega]

theorem rep_digit : ∀ i, min (rep i 0) (rep i 1) = digit i := by decide +kernel
theorem first_le : ∀ i, first i ≤ i := by decide +kernel
theorem first_digit : ∀ i, digit (first i) = digit i := by decide +kernel
theorem first_lt : ∀ i, i ≠ 4 → rep (first i) 0 < rep (first i) 1 := by decide +kernel

theorem realize {n : ℕ} (w : Input n) (hw : Monotone w) :
    ∃ m : OMA.S_oeis_a219211_c2.Matrix (n+1), sorted m ∧
      output m = expand (emit n w (digit (w 0))) := by
  let t : Input n := fun i => if i = 0 then first (w i) else w i
  have ht (i : Fin (n+1)) : t i ≤ w i := by
    unfold t
    split
    · exact first_le _
    · exact le_rfl
  refine ⟨fun i => rep (t i), ⟨?_, ?_⟩, output_eq _ w ?_⟩
  · intro i k hik
    apply lex_rep
    have hk : k ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hik)
    rw [show t k = w k from if_neg hk]
    exact (ht i).trans (hw hik.le)
  · intro j l hjl
    obtain rfl : j = 0 := by omega
    obtain rfl : l = 1 := by omega
    by_cases h : w 0 = 4
    · left
      funext i
      have hi : w i = 4 := by
        have htop : ∀ k : R, k ≤ 4 := by decide
        apply le_antisymm (htop _)
        rw [← h]
        exact hw (Fin.zero_le i)
      have ti : t i = 4 := by simp [t, hi, first]
      change rep (t i) 0 = rep (t i) 1
      rw [ti]
      rfl
    · refine Or.inr ⟨0, ?_, fun i hi => False.elim ((not_lt_of_ge (Fin.zero_le i)) hi)⟩
      simpa only [t, if_pos rfl] using first_lt _ h
  · intro r
    rw [rep_digit]
    unfold t
    split
    · exact first_digit _
    · rfl

theorem a_eq (n : ℕ) : a (n+1) = count n 0 := by
  classical
  have he : (Finset.univ.filter (@sorted (n+1))).image output =
      (words n 0).image expand := by
    ext f
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, mem_words]
    constructor
    · rintro ⟨m, hm, rfl⟩
      let w : Input n := fun i => block (m i 0) (m i 1)
      have hw : Monotone w := by
        intro i k hik
        rcases hik.eq_or_lt with rfl | h
        · exact le_rfl
        · exact lex_block (hm.1 i k h)
      exact ⟨emit n w (digit (w 0)), ⟨w, digit (w 0), hw, by simp [live], rfl⟩,
        (output_eq m w (fun _ => block_digit _ _)).symm⟩
    · rintro ⟨u, ⟨w, y, hw, hl, rfl⟩, rfl⟩
      have hy : y = digit (w 0) := by simpa [live] using hl
      subst y
      exact realize w hw
  unfold a
  rw [he, Finset.card_image_of_injective _ (expand_inj n)]
  exact card_words n 0

theorem recurrence (n : ℕ) (hn : 8 < n) : a n =
    5*a (n-1) - 10*a (n-2) + 10*a (n-3) - 5*a (n-4) + a (n-5) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k+9 := ⟨n-9, by omega⟩
  change a (k+9) = 5*a (k+8) - 10*a (k+7) + 10*a (k+6) - 5*a (k+5) + a (k+4)
  rw [a_eq, a_eq, a_eq, a_eq, a_eq, a_eq]
  have h := delta_zero k 0
  unfold delta at h
  linarith

def early (n d : ℕ) : ℤ := if d < n then table (n-d-1) 0 else 0

theorem early_lag {n : ℕ} (hn : n ≤ 8) (d : ℕ) : lag n d = early n d := by
  unfold lag early
  split
  · conv_lhs => rw [show n-d = (n-d-1)+1 by omega, a_eq]
    exact count_table _ (by omega) _
  · rfl

theorem early_cert : ∀ k : Fin 9,
    early k 0 - 5*early k 1 + 10*early k 2 - 10*early k 3 +
      5*early k 4 - early k 5 = numerator k := by decide +kernel

theorem coefficients (n : ℕ) :
    lag n 0 - 5*lag n 1 + 10*lag n 2 - 10*lag n 3 +
      5*lag n 4 - lag n 5 = numerator n := by
  by_cases hn : n ≤ 8
  · simp only [early_lag hn]
    exact early_cert ⟨n, by omega⟩
  · have hz : numerator n = 0 := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k+9 := ⟨n-9, by omega⟩
      rfl
    rw [hz]
    simp only [lag, if_pos (by omega : 0 < n), if_pos (by omega : 1 < n),
      if_pos (by omega : 2 < n), if_pos (by omega : 3 < n), if_pos (by omega : 4 < n),
      if_pos (by omega : 5 < n), Nat.sub_zero]
    linarith [recurrence n (by omega)]

end Hardin

theorem OMA.solution : type_of% @OMA.S_oeis_a219211_c2.main :=
  ⟨Hardin.coefficients, Hardin.recurrence⟩
