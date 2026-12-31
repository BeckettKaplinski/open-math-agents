import OMAStatements.S_oeis_a352329_c2

open OMA.S_oeis_a352329_c2

namespace PermutationSquares

/-!
长度 m 的升序排列的加权和乘以 81 是 10 · 10^m - 9m - 10。
以此为基准，拼接两个排列时，左段的增量按右段长度移位，右段的增量保持不变。
-/

private def Realizes (m e : ℕ) : Prop :=
  ∃ s : List ℕ, s.Perm (List.range' 1 m) ∧
    81 * weightedSum s + 9 * m + 10 = 10 * 10 ^ m + e

private lemma value_append (s t : List ℕ) :
    weightedSum (s ++ t) = weightedSum s * 10 ^ t.length + weightedSum t := by
  induction s with
  | nil => simp [weightedSum]
  | cons x s ih =>
    rw [List.cons_append, weightedSum, weightedSum, ih, List.length_append, pow_add]
    ring

private lemma value_shift (s : List ℕ) (m : ℕ) :
    81 * weightedSum (s.map (m + ·)) + 9 * m =
      81 * weightedSum s + 9 * m * 10 ^ s.length := by
  induction s with
  | nil => simp [weightedSum]
  | cons x s ih =>
    rw [List.map_cons, weightedSum, weightedSum, List.length_map, List.length_cons, pow_succ]
    linear_combination ih

private lemma join {m n a b : ℕ} (h₁ : Realizes m a) (h₂ : Realizes n b) :
    Realizes (m + n) (a * 10 ^ n + b) := by
  obtain ⟨s, hs, hx⟩ := h₁
  obtain ⟨t, ht, hy⟩ := h₂
  refine ⟨s ++ t.map (m + ·), ?_, ?_⟩
  · have hp := hs.append (ht.map (m + ·))
    rw [List.map_add_range', Nat.add_comm m 1, List.range'_append_1] at hp
    exact hp
  · have hl : t.length = n := ht.length_eq.trans List.length_range'
    have hz := value_shift t m
    rw [hl] at hz
    rw [value_append, List.length_map, hl, pow_add]
    linear_combination 10 ^ n * hx + hy + hz

private lemma ascending (m : ℕ) : Realizes m 0 := by
  induction m with
  | zero => exact ⟨[], List.Perm.refl [], by decide⟩
  | succ m ih =>
    have h : Realizes 1 0 := ⟨[1], List.Perm.refl [1], by decide⟩
    simpa using join ih h

/- 这个排列的增量恰为 106 · (10^81 - 1)。将末尾的 14 和 15
交换后，加权和多出 9，对应增量多出 729。 -/
private def initial : List ℕ :=
  [9, 47, 55, 64, 65, 45, 30, 71, 49, 62, 16, 68, 35, 54, 53, 56,
   11, 48, 70, 41, 19, 29, 13, 63, 50, 72, 43, 21, 25, 81, 8, 26,
   38, 7, 3, 33, 23, 12, 4, 74, 69, 6, 27, 2, 42, 28, 57, 58, 37,
   32, 77, 17, 1, 51, 40, 39, 34, 76, 44, 52, 66, 10, 60, 46, 80,
   24, 73, 79, 5, 31, 59, 67, 78, 61, 20, 18, 22, 75, 36]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private lemma block_perm :
    (initial ++ [14, 15]).Perm (List.range' 1 81) := by
  decide +kernel

private def delta : ℕ := 106 * (10 ^ 81 - 1)

set_option maxRecDepth 4096 in
private lemma ordinary : Realizes 81 delta := by
  exact ⟨initial ++ [14, 15], block_perm, by decide +kernel⟩

set_option maxRecDepth 4096 in
private lemma special : Realizes 81 (delta + 729) := by
  refine ⟨initial ++ [15, 14], ?_, by decide +kernel⟩
  exact (List.Perm.append_left initial (List.Perm.swap 14 15 [])).trans block_perm

/- 连续拼接时，106 · (10^m - 1) 这一部分会望远镜相消。
用额外参数 c 记录被交换的那一组对总增量的贡献。 -/
private def Series (m c : ℕ) : Prop :=
  ∃ e : ℕ, Realizes m e ∧ e + 106 = 106 * 10 ^ m + c

private lemma series_join {m n a b : ℕ} (h₁ : Series m a) (h₂ : Series n b) :
    Series (m + n) (a * 10 ^ n + b) := by
  obtain ⟨x, hx, h₁⟩ := h₁
  obtain ⟨y, hy, h₂⟩ := h₂
  refine ⟨_, join hx hy, ?_⟩
  rw [pow_add]
  linear_combination 10 ^ n * h₁ + h₂

private lemma repeated (j : ℕ) : Series (81 * j) 0 := by
  induction j with
  | zero =>
    rw [Nat.mul_zero]
    exact ⟨0, ascending 0, by decide⟩
  | succ j ih =>
    have h : Series 81 0 := ⟨delta, ordinary, by decide⟩
    rw [Nat.mul_succ]
    simpa only [zero_mul, zero_add] using series_join ih h

/- 取 t = b + 1，在特殊组的右侧放 t 组，得到额外贡献 729 · 10^(81t)。
选取左侧组数使总长度 k 满足 18k + 2916 = 729 · 10^(81t)。 -/
private lemma calibrated (b : ℕ) : ∃ k : ℕ, 9 * b < k ∧ Series k (18 * k + 2916) := by
  let p := 5 * 10 ^ (81 * b + 80) - (b + 1) - 3
  have hz : 81 * b + 80 < 10 ^ (81 * b + 80) := Nat.lt_pow_self (by decide)
  have hc : 729 * 10 ^ (81 * (b + 1)) =
      18 * (81 * p + 81 + 81 * (b + 1)) + 2916 := by
    rw [show 81 * (b + 1) = 81 * b + 80 + 1 by omega, pow_succ]
    unfold p
    omega
  have h : Series 81 729 := ⟨delta + 729, special, by decide⟩
  have hs := series_join (series_join (repeated p) h) (repeated (b + 1))
  simp only [zero_mul, zero_add, add_zero, hc] at hs
  exact ⟨81 * p + 81 + 81 * (b + 1), by omega, hs⟩

/- 在这 k 项前面补上升序的 k - 1 项。此时总增量中的 106 · 10^k
给出平方展开式的交叉项，而 2916 = (53 + 1)^2 恰好补足常数项。 -/
private lemma above (b : ℕ) :
    ∃ n : ℕ, IsPermutationNumber n ∧ IsSquare n ∧ b < n := by
  obtain ⟨k, hk, e, he, hc⟩ := calibrated b
  have h : Realizes (k - 1 + k) e := by
    simpa only [zero_mul, zero_add] using join (ascending (k - 1)) he
  obtain ⟨s, hs, hv⟩ := h
  have hpow : 10 * 10 ^ (k - 1 + k) = 10 ^ k * 10 ^ k := by
    rw [← pow_succ', show k - 1 + k + 1 = k + k by omega, pow_add]
  have hlin : 9 * (k - 1 + k) + 10 = 18 * k + 1 := by omega
  rw [hpow, add_assoc, hlin] at hv
  have hv' : 81 * weightedSum s = (10 ^ k + 53) ^ 2 := by
    linear_combination hv + hc
  have hd : 9 ∣ 10 ^ k + 53 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, Nat.pow_mod]
    norm_num
  obtain ⟨r, hr⟩ := hd
  rw [hr] at hv'
  have hw : weightedSum s = r * r := by nlinarith only [hv']
  refine ⟨r * r, ⟨k - 1 + k, s, by omega, hs, hw⟩, ⟨r, rfl⟩, ?_⟩
  have hlarge : k < 10 ^ k := Nat.lt_pow_self (by decide)
  have hrb : b < r := by omega
  exact hrb.trans_le (Nat.le_mul_of_pos_right r (by omega))

end PermutationSquares

theorem OMA.solution : type_of% @OMA.S_oeis_a352329_c2.main := by
  intro hf
  obtain ⟨b, hb⟩ := hf.bddAbove
  obtain ⟨n, hn, hs, hgt⟩ := PermutationSquares.above b
  exact hgt.not_ge (hb (show n ∈ {x : ℕ | IsPermutationNumber x ∧ IsSquare x} from ⟨hn, hs⟩))
