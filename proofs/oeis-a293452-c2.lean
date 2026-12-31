import OMAStatements.S_oeis_a293452_c2

open Finset OMA.S_oeis_a293452_c2

namespace SandpileColumn

-- 每一层是两端斜率为 ±1、中间高度为 k 的梯形。
private def layer (n k x : ℕ) := min k (min x (n - x))

private def quota (n x : ℕ) := ∑ j ∈ range (n / 2), layer n (j + 1) x

private theorem layer_sum (n k : ℕ) (hk : 2 * k ≤ n) :
    (∑ x ∈ range n, layer n k x) = k * (n - k) := by
  induction k generalizing n with
  | zero => simp [layer]
  | succ k ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have inner : (∑ x ∈ range m, layer (m + 2) (k + 1) (x + 1)) =
        ∑ x ∈ range m, (layer m k x + 1) := by
      refine sum_congr rfl fun x hx => ?_
      have := mem_range.mp hx
      unfold layer
      omega
    have edge : layer (m + 2) (k + 1) (m + 1) = 1 := by unfold layer; omega
    have sink : layer (m + 2) (k + 1) 0 = 0 := by simp [layer]
    rw [sum_range_succ', sum_range_succ, inner, edge, sink, sum_add_distrib,
      ih m (by omega), sum_const, card_range, smul_eq_mul, mul_one]
    rw [show m + 2 - (k + 1) = m - k + 1 by omega, Nat.succ_mul, mul_add]
    omega

private theorem quota_sum (n : ℕ) (hn : 1 ≤ n) :
    (∑ x ∈ range n, quota n x) = rectangleSum (n - 1) := by
  unfold quota rectangleSum
  rw [sum_comm, Nat.sub_add_cancel hn]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  rw [layer_sum n (j + 1) (by omega), show n - (j + 1) = n - 1 - j by omega]

-- 每一层的二阶差分只在两个折点有贡献，重合时两个贡献都保留。
private theorem curvature (n x : ℕ) (hx : 0 < x) (hxn : x < n) :
    2 * quota n x = quota n (x - 1) + quota n (x + 1) + 1 +
      (if 2 * x = n then 1 else 0) := by
  have h : 2 * quota n x = ∑ j ∈ range (n / 2),
      (layer n (j + 1) (x - 1) + layer n (j + 1) (x + 1) +
        (if j = x - 1 then 1 else 0) + (if j = n - x - 1 then 1 else 0)) := by
    unfold quota
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    unfold layer
    split_ifs <;> omega
  rw [h]
  simp only [sum_add_distrib, sum_ite_eq', mem_range, quota]
  split_ifs <;> omega


variable {n : ℕ}

-- 把汇点展开为区间的两个端点。r x 是位置 x 尚需倒塌的次数。
private def Fits (c : Heights n) (r : ℕ → ℕ) : Prop :=
  r 0 = 0 ∧ r n = 0 ∧ (∀ i : Fin n, i.val = 0 → c i = 0) ∧
    ∀ i : Fin n, i.val ≠ 0 →
      c i + r (i.val - 1) + r (i.val + 1) + (if 2 * i.val = n then 1 else 0) =
        3 + 2 * r i.val

private theorem startFits (n : ℕ) : Fits (initial n) (quota n) := by
  refine ⟨by simp [quota, layer], by simp [quota, layer], ?_, ?_⟩
  · intro i hi
    simp [initial, hi]
  · intro i hi
    have := curvature n i.val (by omega) i.isLt
    rw [initial, if_neg hi]
    omega

private def spend (r : ℕ → ℕ) (p x : ℕ) := if x = p then r x - 1 else r x

private theorem spend_eq {r : ℕ → ℕ} {p : ℕ} (hp : 0 < r p) (x : ℕ) :
    spend r p x + (if x = p then 1 else 0) = r x := by
  by_cases h : x = p
  · subst x
    simp [spend, Nat.sub_add_cancel hp]
  · simp [spend, h]

private theorem stepFits {c : Heights n} {r : ℕ → ℕ} (h : Fits c r)
    (i : Fin n) (hi : i.val ≠ 0) (hc : 4 ≤ c i) :
    Fits (topple c i) (spend r i.val) ∧
      (∑ x ∈ range n, spend r i.val x) + 1 = ∑ x ∈ range n, r x := by
  obtain ⟨h0, hn, _, heq⟩ := h
  have hp : 0 < r i.val := by
    have := heq i hi
    omega
  constructor
  · refine ⟨by simp [spend, Ne.symm hi, h0],
      by simp [spend, ne_of_gt i.isLt, hn], ?_, ?_⟩
    · intro j hj
      simp [topple, hj]
    · intro j hj
      have right : j.val = (i.val + 1) % n ↔ j.val - 1 = i.val := by
        by_cases hlt : i.val + 1 < n
        · rw [Nat.mod_eq_of_lt hlt]
          omega
        · rw [show i.val + 1 = n by omega, Nat.mod_self]
          omega
      have left : j.val = (i.val + n - 1) % n ↔ j.val + 1 = i.val := by
        rw [show i.val + n - 1 = i.val - 1 + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
        omega
      have hjc : (if j = i then c j - 2 else c j) +
          2 * (if j.val = i.val then 1 else 0) = c j := by
        by_cases hji : j = i
        · subst j
          simp only [if_true]
          omega
        · simp [hji, show j.val ≠ i.val from fun h => hji (Fin.ext h)]
      simp only [topple, if_neg hj, right, left]
      have base := heq j hj
      have hmid := spend_eq hp j.val
      have hl := spend_eq hp (j.val - 1)
      have hr := spend_eq hp (j.val + 1)
      omega
  · have hs : (∑ x ∈ range n, (spend r i.val x + (if x = i.val then 1 else 0))) =
        ∑ x ∈ range n, r x := sum_congr rfl fun x _ => spend_eq hp x
    rw [sum_add_distrib, sum_ite_eq', if_pos (mem_range.mpr i.isLt)] at hs
    exact hs

-- 在剩余次数最大的点中，选离汇点最近的点。若最大值为正，
-- 该点朝汇点的一侧严格下降，正中点则两侧都严格下降。
private theorem stable_zero {c : Heights n} {r : ℕ → ℕ} (h : Fits c r)
    (hs : ∀ j, c j < 4) : (∑ x ∈ range n, r x) = 0 := by
  obtain ⟨h0, hn, _, heq⟩ := h
  apply sum_eq_zero
  intro z hz
  by_contra hpos
  have hz' : z ∈ range (n + 1) := mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hz))
  obtain ⟨m, hm, hmax⟩ := exists_max_image (range (n + 1)) r ⟨z, hz'⟩
  obtain ⟨x, hx, hnear⟩ := exists_min_image
    ((range (n + 1)).filter fun y => r y = r m) (fun y => min y (n - y))
    ⟨m, mem_filter.mpr ⟨hm, rfl⟩⟩
  obtain ⟨hxmem, hxm⟩ := mem_filter.mp hx
  have hxn := mem_range.mp hxmem
  have hzm := hmax z hz'
  have hx0 : x ≠ 0 := by
    intro e
    rw [e] at hxm
    omega
  have hxlt : x < n := by
    by_contra hge
    rw [show x = n by omega] at hxm
    omega
  have lmem : x - 1 ∈ range (n + 1) := mem_range.mpr (by omega)
  have rmem : x + 1 ∈ range (n + 1) := mem_range.mpr (by omega)
  have hl := hmax _ lmem
  have hr := hmax _ rmem
  have hleft : 2 * x ≤ n → r (x - 1) < r x := by
    intro hle
    by_contra hbad
    have := hnear (x - 1) (mem_filter.mpr ⟨lmem, by omega⟩)
    omega
  have hright : n ≤ 2 * x → r (x + 1) < r x := by
    intro hle
    by_contra hbad
    have := hnear (x + 1) (mem_filter.mpr ⟨rmem, by omega⟩)
    omega
  have he := heq ⟨x, hxlt⟩ hx0
  have hc := hs ⟨x, hxlt⟩
  dsimp only at he
  split_ifs at he <;> omega

private theorem run_length {c : Heights n} {r : ℕ → ℕ} (h : Fits c r)
    (moves : List (Fin n)) (hm : completes c moves) :
    moves.length = ∑ x ∈ range n, r x := by
  induction moves generalizing c r with
  | nil =>
    rw [completes] at hm
    exact (stable_zero h hm).symm
  | cons i rest ih =>
    rw [completes] at hm
    obtain ⟨hi, hc, hr⟩ := hm
    obtain ⟨h', ht⟩ := stepFits h i hi hc
    rw [List.length_cons, ih h' hr, ht]

private theorem exists_run (k : ℕ) {c : Heights n} {r : ℕ → ℕ} (h : Fits c r)
    (hk : (∑ x ∈ range n, r x) = k) : ∃ moves, completes c moves := by
  induction k using Nat.strong_induction_on generalizing c r with
  | h k ih =>
    by_cases hs : ∀ j, c j < 4
    · exact ⟨[], by rw [completes]; exact hs⟩
    push Not at hs
    obtain ⟨i, hc⟩ := hs
    have hi : i.val ≠ 0 := by
      intro hi0
      have := h.2.2.1 i hi0
      omega
    obtain ⟨h', ht⟩ := stepFits h i hi hc
    obtain ⟨rest, hr⟩ := ih (∑ x ∈ range n, spend r i.val x) (by omega) h' rfl
    exact ⟨i :: rest, by rw [completes]; exact ⟨hi, hc, hr⟩⟩

end SandpileColumn

open SandpileColumn

theorem OMA.solution : type_of% @OMA.S_oeis_a293452_c2.main := by
  intro n hn m
  have h := startFits n
  constructor
  · rintro ⟨moves, hm, rfl⟩
    exact (run_length h moves hm).trans (quota_sum n hn)
  · intro he
    obtain ⟨moves, hm⟩ := exists_run _ h rfl
    exact ⟨moves, hm, (run_length h moves hm).trans ((quota_sum n hn).trans he.symm)⟩
