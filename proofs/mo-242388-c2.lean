import OMAStatements.S_mo_242388_c2

open OMA.S_mo_242388_c2 Filter Finset
open scoped BigOperators Topology

namespace StonePairs

variable {n : ℕ}

/-- 两个位置的异桶指示量。 -/
noncomputable def apart (x y : Fin n) : ℝ := if x = y then 0 else 1

lemma apart_sub (x y : Fin n) : apart x y = 1 - (if x = y then 1 else 0) := by
  by_cases h : x = y <;> simp [apart, h]

lemma row (y : Fin n) : ∑ x : Fin n, apart x y = (n : ℝ) - 1 := by
  simp [apart_sub, sum_sub_distrib]

/-- 单独抽出映射在 x 处的坐标。其余坐标固定时，x 的去向仍是均匀的。 -/
lemma oneStep (x y : Fin n) :
    (𝔼 f : Assignment n, apart (f x) (f y)) = (1 - 1 / (n : ℝ)) * apart x y := by
  by_cases h : y = x
  · simp [h, apart]
  let : Nonempty (Fin n) := ⟨x⟩
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt x.isLt))
  rw [Fintype.expect_equiv (Equiv.funSplitAt x (Fin n)) (fun f => apart (f x) (f y))
      (fun p => apart p.1 (p.2 ⟨y, h⟩)) (fun _ => rfl),
      ← univ_product_univ, expect_product, expect_comm]
  have aux (z : Fin n) : (𝔼 u : Fin n, apart u z) = 1 - 1 / (n : ℝ) := by
    rw [Fintype.expect_eq_sum_div_card, row, Fintype.card_fin, sub_div, div_self hn]
  simp only [aux, Fintype.expect_const]
  simp [apart, Ne.symm h]

lemma atTime (i : ℕ) (x y : Fin n) :
    (𝔼 s : Fin i → Assignment n, apart (destination i s x) (destination i s y)) =
      (1 - 1 / (n : ℝ)) ^ i * apart x y := by
  induction i with
  | zero => simp [destination]
  | succ i ih =>
    rw [Fintype.expect_equiv (Fin.consEquiv (fun _ : Fin (i+1) => Assignment n)).symm
        (fun s => apart (destination (i+1) s x) (destination (i+1) s y))
        (fun p => apart (p.1 (destination i p.2 x)) (p.1 (destination i p.2 y))) (fun _ => rfl),
        ← univ_product_univ, expect_product, expect_comm]
    simp only [oneStep, ← mul_expect, ih, pow_succ', mul_assoc]

/-- 有序异桶石子对数，按第一颗所在的桶求和。 -/
noncomputable def separated (g : Assignment n) : ℝ :=
  ∑ j, (load g j : ℝ) * ((n : ℝ) - load g j)

lemma byBucket (g : Assignment n) :
    separated g = ∑ y, ∑ x, apart (g x) (g y) := by
  have aux (y : Fin n) : ∑ x, apart (g x) (g y) = (n : ℝ) - load g (g y) := by
    simp only [apart_sub, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sum_boole, load]
  simp only [aux]
  rw [← sum_fiberwise' univ g (fun j => (n : ℝ) - load g j)]
  simp only [separated, load, sum_const, nsmul_eq_mul]

lemma meanSeparated (n i : ℕ) :
    (𝔼 s : Fin i → Assignment n, separated (destination i s)) =
      (n : ℝ) * (n - 1 : ℝ) * (1 - 1 / (n : ℝ)) ^ i := by
  simp only [byBucket, expect_sum_comm, atTime, ← mul_sum, row, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

lemma mass (g : Assignment n) : ∑ j, (load g j : ℝ) = (n : ℝ) := by
  simpa [load] using sum_fiberwise univ g (fun _ => (1 : ℝ))

lemma load_le (g : Assignment n) (j : Fin n) : load g j ≤ n := by
  simpa [load] using (card_filter_le univ (fun x => g x = j))

lemma sep_nonneg (g : Assignment n) : 0 ≤ separated g := by
  apply sum_nonneg
  intro j _
  apply mul_nonneg (Nat.cast_nonneg _)
  exact sub_nonneg.mpr (by exact_mod_cast load_le g j)

lemma mem_heavy {g : Assignment n} {k : ℕ} {j : Fin n} (hk : 0 < k) :
    j ∈ heavy g k ↔ k ≤ load g j := by
  have hk1 : 1 ≤ k := hk
  simp [heavy, max_eq_right hk1]

lemma capacity {g : Assignment n} {b k : ℕ} (hk : 0 < k)
    (h : b ≤ (heavy g k).card) : b * k ≤ n := by
  have ha : (b : ℝ) * k ≤ n := calc
    _ ≤ ((heavy g k).card : ℝ) * k := by gcongr
    _ = ∑ _j ∈ heavy g k, (k : ℝ) := by simp
    _ ≤ ∑ j ∈ heavy g k, (load g j : ℝ) :=
      sum_le_sum fun j hj => by exact_mod_cast (mem_heavy hk).mp hj
    _ ≤ ∑ j, (load g j : ℝ) := sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
    _ = _ := mass g
  exact_mod_cast ha

/-- 对每个达标桶，至少有 k(k-1) 个有序的不同石子对落在同一桶。 -/
lemma togetherBound (g : Assignment n) (b k : ℕ) (hk : 0 < k) :
    (b : ℝ) * k * (k - 1 : ℝ) * hit g b k ≤
      (n : ℝ) * (n - 1 : ℝ) - separated g := by
  let f (j : Fin n) := (load g j : ℝ) * (load g j - 1 : ℝ)
  have hf (j : Fin n) : 0 ≤ f j := by
    by_cases h : load g j = 0
    · simp [f, h]
    · have hj : (1 : ℝ) ≤ load g j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hj)
  have eq : (n : ℝ) * (n - 1 : ℝ) - separated g = ∑ j, f j := by
    rw [show (n : ℝ) * (n - 1 : ℝ) = ∑ j, (load g j : ℝ) * (n - 1 : ℝ) by
      rw [← sum_mul, mass], separated, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    dsimp [f]
    ring
  rw [eq, hit]
  split_ifs with h
  · rw [mul_one]
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from hk)
    calc
      _ ≤ ((heavy g k).card : ℝ) * k * (k - 1 : ℝ) := by
        have := sub_nonneg.mpr hk1
        gcongr
      _ = ∑ _j ∈ heavy g k, (k : ℝ) * (k - 1 : ℝ) := by simp [mul_assoc]
      _ ≤ ∑ j ∈ heavy g k, f j := by
        apply sum_le_sum
        intro j hj
        have hu : (k : ℝ) ≤ load g j := by exact_mod_cast (mem_heavy hk).mp hj
        exact mul_le_mul hu (sub_le_sub hu le_rfl) (sub_nonneg.mpr hk1) (Nat.cast_nonneg _)
      _ ≤ _ := sum_le_univ_sum_of_nonneg hf
  · rw [mul_zero]
    exact sum_nonneg fun j _ => hf j

/-- 最大桶也未达标时，每颗石子都与至少 n-k+1 颗石子分开。 -/
lemma missBound (g : Assignment n) (k : ℕ) (hk : 0 < k) :
    (n : ℝ) * ((n : ℝ) - k + 1) * (1 - hit g 1 k) ≤ separated g := by
  rw [hit]
  split_ifs with h
  · simpa using sep_nonneg g
  · rw [sub_zero, mul_one]
    conv_lhs => lhs; rw [← mass g]
    rw [sum_mul]
    apply sum_le_sum
    intro j _
    have hlt : load g j < k := by
      by_contra! he
      exact h (card_pos.mpr ⟨j, (mem_heavy hk).mpr he⟩)
    have ha : (load g j : ℝ) + 1 ≤ k := by exact_mod_cast hlt
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

/-- 每个达标桶预留 k 颗，余下的石子总共至多 n-bk 颗。
异桶对数的下界在一个桶容纳所有余量、另 b-1 个桶各装 k 颗时取到。 -/
lemma splitBound (g : Assignment n) (b k : ℕ) (hk : 0 < k) :
    ((b : ℝ) - 1) * k * (2 * n - (b : ℝ) * k) * hit g b k ≤ separated g := by
  rw [hit]
  split_ifs with h
  · rw [mul_one]
    let r (j : Fin n) : ℝ := if j ∈ heavy g k then k else 0
    have hr (j : Fin n) : r j ≤ load g j := by
      dsimp [r]
      split_ifs with hj
      · exact_mod_cast (mem_heavy hk).mp hj
      · exact Nat.cast_nonneg _
    have rk (j : Fin n) : r j ≤ k := by
      dsimp [r]
      split_ifs <;> simp
    have total : (b : ℝ) * k ≤ ∑ j, r j := by
      calc
        _ ≤ ((heavy g k).card : ℝ) * k := by gcongr
        _ = ∑ j, r j := by simp [r]
    have cap : (b : ℝ) * k ≤ n := by exact_mod_cast capacity hk h
    have hjmax (j : Fin n) : (load g j : ℝ) ≤ (n : ℝ) - (b : ℝ) * k + k := by
      have hs := single_le_sum (f := fun a => (load g a : ℝ) - r a)
        (fun a _ => sub_nonneg.mpr (hr a)) (mem_univ j)
      rw [sum_sub_distrib, mass] at hs
      linarith only [hs, total, rk j]
    calc
      _ = ((b : ℝ) * k - 2 * k) * n +
          ((n : ℝ) - (b : ℝ) * k + k) * ((b : ℝ) * k) := by ring
      _ ≤ ((b : ℝ) * k - 2 * k) * n +
          ((n : ℝ) - (b : ℝ) * k + k) * ∑ j, r j :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left total
          (add_nonneg (sub_nonneg.mpr cap) (Nat.cast_nonneg _)))
      _ = ∑ j, (((b : ℝ) * k - 2 * k) * load g j +
          ((n : ℝ) - (b : ℝ) * k + k) * r j) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, mass]
      _ ≤ separated g := by
        apply sum_le_sum
        intro j _
        linarith only [mul_nonneg (sub_nonneg.mpr (hr j)) (sub_nonneg.mpr (hjmax j)),
          mul_nonneg (sub_nonneg.mpr (rk j)) (Nat.cast_nonneg (α := ℝ) (load g j))]
  · simpa using sep_nonneg g

lemma impossible (i b k : ℕ) (hk : 0 < k) (h : n < b * k) :
    tailProb n i b k = 0 := by
  apply expect_eq_zero
  intro s _
  exact if_neg (fun he => (not_le.mpr h) (capacity hk he))

lemma historyConst (n i : ℕ) (a : ℝ) : (𝔼 _ : Fin i → Assignment n, a) = a := by
  let : Nonempty (Fin i → Assignment n) := ⟨fun _ => id⟩
  exact Fintype.expect_const _

lemma togetherTail (n i b k : ℕ) (hk : 0 < k) :
    (b : ℝ) * k * (k - 1 : ℝ) * tailProb n i b k ≤
      (n : ℝ) * (n - 1 : ℝ) * (1 - (1 - 1 / (n : ℝ)) ^ i) := by
  have he := expect_le_expect (s := univ) fun s (_ : s ∈ (univ : Finset (Fin i → Assignment n))) =>
    togetherBound (destination i s) b k hk
  rw [← mul_expect, expect_sub_distrib, historyConst, meanSeparated] at he
  rw [mul_sub _ (1 : ℝ) ((1 - 1 / (n : ℝ)) ^ i), mul_one]
  exact he

lemma splitTail (n i b k : ℕ) (hk : 0 < k) :
    ((b : ℝ) - 1) * k * (2 * n - (b : ℝ) * k) * tailProb n i b k ≤
      (n : ℝ) * (n - 1 : ℝ) * (1 - 1 / (n : ℝ)) ^ i := by
  rw [tailProb, mul_expect, ← meanSeparated]
  exact expect_le_expect fun s _ => splitBound (destination i s) b k hk

lemma missTail (i k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    ((n : ℝ) - k + 1) * (1 - tailProb n i 1 k) ≤
      ((n : ℝ) - 1) * (1 - 1 / (n : ℝ)) ^ i := by
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < n by exact_mod_cast hn)
  rw [← mul_assoc, ← mul_assoc (n : ℝ) ((n : ℝ) - 1), ← meanSeparated]
  have he := expect_le_expect (s := univ) fun s (_ : s ∈ (univ : Finset (Fin i → Assignment n))) =>
    missBound (destination i s) k hk
  rw [← mul_expect, expect_sub_distrib, historyConst] at he
  exact he

lemma base_nonneg (hn : 0 < n) : (0 : ℝ) ≤ 1 - 1 / (n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
  exact sub_nonneg.mpr (div_le_self zero_le_one hn1)

/-- 用一个独立均匀位置重抽 f x。交换新旧坐标保持均匀分布。 -/
lemma redraw (x : Fin n) (F : Assignment n → ℝ) :
    (𝔼 f, F f) = 𝔼 f, 𝔼 y, F (Function.update f x y) := by
  let : Nonempty (Fin n) := ⟨x⟩
  let swapCoord : Assignment n × Fin n → Assignment n × Fin n :=
    fun p => (Function.update p.1 x p.2, p.1 x)
  have inv : Function.Involutive swapCoord := by
    rintro ⟨f, y⟩
    simp [swapCoord]
  have he := Fintype.expect_bijective swapCoord inv.bijective
    (fun p => F (Function.update p.1 x p.2)) (fun p => F p.1) (fun _ => rfl)
  rw [← univ_product_univ, expect_product, expect_product] at he
  simpa only [Fintype.expect_const] using he.symm

lemma mapConst (n : ℕ) (a : ℝ) : (𝔼 _ : Assignment n, a) = a := by
  let : Nonempty (Assignment n) := ⟨id⟩
  exact Fintype.expect_const _

/-- 已占用 t 中各桶时，再放一组的期望增量为 1 - |t|/n。 -/
lemma insertMean (t : Finset (Fin n)) (hn : 0 < n) :
    (𝔼 y : Fin n, ((insert y t).card : ℝ)) =
      1 + (1 - 1 / (n : ℝ)) * t.card := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e (y : Fin n) : ((insert y t).card : ℝ) =
      (t.card : ℝ) + 1 - (if y ∈ t then 1 else 0) := by
    by_cases h : y ∈ t
    · simp [h, insert_eq_of_mem h]
    · simp [h, card_insert_of_notMem h]
  rw [Fintype.expect_eq_sum_div_card]
  simp only [e, sum_sub_distrib, sum_const, sum_boole, card_univ, Fintype.card_fin,
    nsmul_eq_mul, filter_mem_eq_inter, univ_inter]
  field_simp
  ring

noncomputable def meanImage (s : Finset (Fin n)) : ℝ :=
  𝔼 f : Assignment n, ((s.image f).card : ℝ)

lemma imageStep {s : Finset (Fin n)} {x : Fin n} (hx : x ∉ s) (hn : 0 < n) :
    meanImage (insert x s) = 1 + (1 - 1 / (n : ℝ)) * meanImage s := by
  have eq (f : Assignment n) (y : Fin n) :
      (insert x s).image (Function.update f x y) = insert y (s.image f) := by
    rw [image_insert, Function.update_self]
    congr 1
    apply image_congr
    intro j hj
    exact Function.update_of_ne (by rintro rfl; exact hx hj) _ _
  unfold meanImage
  rw [redraw x]
  simp only [eq, insertMean _ hn, expect_add_distrib, mapConst, ← mul_expect]

/-- m 个非空桶做一次转移，平均至少减少 m(m-1)/(3n) 个。 -/
lemma imageLoss (s : Finset (Fin n)) (hn : 0 < n) :
    meanImage s ≤ (s.card : ℝ) - (s.card : ℝ) * (s.card - 1 : ℝ) / (3 * n) := by
  induction s using Finset.induction_on with
  | empty => simp [meanImage]
  | @insert x s hx ih =>
    rw [imageStep hx hn, card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one]
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left ih (base_nonneg hn))).trans ?_
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hs : (s.card : ℝ) ≤ n := by exact_mod_cast (show s.card ≤ n by simpa using card_le_univ s)
    field_simp
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) s.card) (sub_nonneg.mpr hs)]

def occupied (g : Assignment n) : ℕ := (univ.image g).card

lemma occupied_pos (g : Assignment n) (hn : 0 < n) : 0 < occupied g := by
  exact card_pos.mpr ⟨g ⟨0, hn⟩, mem_image_of_mem _ (mem_univ _)⟩

noncomputable def potential (m : ℕ) : ℝ := 1 - 1 / (m : ℝ)

lemma tangent {m r : ℕ} (hm : 0 < m) (hr : 0 < r) :
    potential r ≤ potential m + ((r : ℝ) - m) / (m : ℝ) ^ 2 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  unfold potential
  field_simp
  nlinarith [sq_nonneg ((r : ℝ) - m)]

lemma drift (g : Assignment n) (hn : 0 < n) :
    (𝔼 f : Assignment n, potential (occupied (f ∘ g))) ≤
      (1 - 1 / (3 * (n : ℝ))) * potential (occupied g) := by
  have hm := occupied_pos g hn
  have hm' : (0 : ℝ) < occupied g := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := expect_le_expect (s := univ) fun f (_ : f ∈ (univ : Finset (Assignment n))) =>
    tangent hm (occupied_pos (f ∘ g) hn)
  rw [expect_add_distrib, mapConst, ← expect_div, expect_sub_distrib, mapConst] at h
  have hsize : (𝔼 f : Assignment n, (occupied (f ∘ g) : ℝ)) ≤
      (occupied g : ℝ) - (occupied g : ℝ) * (occupied g - 1 : ℝ) / (3 * n) := by
    simpa only [occupied, meanImage, image_image] using imageLoss (univ.image g) hn
  refine h.trans ((add_le_add le_rfl
    (div_le_div_of_nonneg_right (sub_le_sub hsize le_rfl) (sq_nonneg _))).trans ?_)
  unfold potential
  field_simp
  linarith

lemma meanPotential (i : ℕ) (hn : 0 < n) :
    (𝔼 s : Fin i → Assignment n, potential (occupied (destination i s))) ≤
      (1 - 1 / (3 * (n : ℝ))) ^ i := by
  induction i with
  | zero =>
    simp only [destination, historyConst, pow_zero, potential]
    exact sub_le_self _ (by positivity)
  | succ i ih =>
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
    have hq : (0 : ℝ) ≤ 1 - 1 / (3 * (n : ℝ)) :=
      sub_nonneg.mpr (div_le_self zero_le_one (by linarith))
    rw [Fintype.expect_equiv (Fin.consEquiv (fun _ : Fin (i+1) => Assignment n)).symm
        (fun s => potential (occupied (destination (i+1) s)))
        (fun p => potential (occupied (p.1 ∘ destination i p.2))) (fun _ => rfl),
        ← univ_product_univ, expect_product, expect_comm, pow_succ']
    apply le_trans _ (mul_le_mul_of_nonneg_left ih hq)
    rw [mul_expect]
    exact expect_le_expect fun s _ => drift (destination i s) hn

lemma nonemptyBuckets (g : Assignment n) : heavy g 1 = univ.image g := by
  ext j
  rw [mem_heavy (by decide : 0 < 1)]
  change 0 < (univ.filter fun x => g x = j).card ↔ _
  simp [card_pos, Finset.Nonempty]

lemma twoStones (i : ℕ) (hn : 2 ≤ n) :
    (1 - 1 / (n : ℝ)) ^ i ≤ tailProb n i 2 1 := by
  let x : Fin n := ⟨0, by omega⟩
  let y : Fin n := ⟨1, by omega⟩
  have hxy : x ≠ y := by simp [x, y]
  have aux (g : Assignment n) : apart (g x) (g y) ≤ hit g 2 1 := by
    rw [hit, nonemptyBuckets, apart]
    by_cases he : g x = g y
    · rw [if_pos he]
      split <;> norm_num
    · have hcard : 2 ≤ (univ.image g).card := one_lt_card.mpr
        ⟨g x, mem_image_of_mem g (mem_univ x), g y, mem_image_of_mem g (mem_univ y), he⟩
      rw [if_neg he, if_pos hcard]
  have he := expect_le_expect (s := univ) fun s (_ : s ∈ (univ : Finset (Fin i → Assignment n))) =>
    aux (destination i s)
  rw [atTime, apart, if_neg hxy, mul_one] at he
  exact he

lemma collapsed (g : Assignment n) (hn : 0 < n) (hm : occupied g = 1) (b k : ℕ) :
    hit g b k = if b = 0 ∨ (b = 1 ∧ k ≤ n) then 1 else 0 := by
  obtain ⟨y, hy⟩ := card_eq_one.mp hm
  have hall (x : Fin n) : g x = y := by
    have hx := mem_image_of_mem g (mem_univ x)
    rw [hy, mem_singleton] at hx
    exact hx
  have hl (j : Fin n) : load g j = if y = j then n else 0 := by
    by_cases hj : y = j <;> simp [load, hall, hj]
  have ht : heavy g k = if k ≤ n then {y} else ∅ := by
    ext j
    by_cases hj : y = j
    · subst j
      by_cases hk : k ≤ n <;> simp [heavy, hl, hk, show 1 ≤ n from hn]
    · by_cases hk : k ≤ n <;> simp [heavy, hl, hk, hj, Ne.symm hj]
  have iff_hit : b ≤ (heavy g k).card ↔ b = 0 ∨ (b = 1 ∧ k ≤ n) := by
    rw [ht]
    split <;> simp only [card_singleton, card_empty] <;> omega
  exact if_congr iff_hit rfl rfl

lemma pointError (g : Assignment n) (hn : 0 < n) (b k : ℕ) :
    |hit g b k - (if b = 0 ∨ (b = 1 ∧ k ≤ n) then 1 else 0)| ≤
      2 * potential (occupied g) := by
  by_cases hm : occupied g = 1
  · rw [collapsed g hn hm, hm]
    norm_num [potential]
  have hm2 : (2 : ℝ) ≤ occupied g := by
    have h := occupied_pos g hn
    exact_mod_cast (show 2 ≤ occupied g by omega)
  have hpos : (0 : ℝ) < occupied g := by linarith
  have hge : 1 ≤ 2 * potential (occupied g) := by
    unfold potential
    field_simp
    linarith
  apply le_trans _ hge
  unfold hit
  split_ifs <;> norm_num

lemma absMean {α : Type} [Fintype α] (f : α → ℝ) :
    |𝔼 x, f x| ≤ 𝔼 x, |f x| := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, abs_div,
    show |(Fintype.card α : ℝ)| = (Fintype.card α : ℝ) from abs_of_nonneg (Nat.cast_nonneg _)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs f _) (Nat.cast_nonneg _)

lemma uniformTail (i b k : ℕ) (hn : 0 < n) :
    |tailProb n i b k - (if b = 0 ∨ (b = 1 ∧ k ≤ n) then 1 else 0)| ≤
      2 * Real.exp (-((i : ℝ) / n / 3)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
  let z : ℝ := if b = 0 ∨ (b = 1 ∧ k ≤ n) then 1 else 0
  calc
    _ = |𝔼 s : Fin i → Assignment n, (hit (destination i s) b k - z)| := by
      rw [expect_sub_distrib, historyConst, tailProb]
    _ ≤ 𝔼 s : Fin i → Assignment n, |hit (destination i s) b k - z| :=
      absMean (fun s : Fin i → Assignment n => hit (destination i s) b k - z)
    _ ≤ 𝔼 s : Fin i → Assignment n, 2 * potential (occupied (destination i s)) :=
      expect_le_expect fun s _ => pointError (destination i s) hn b k
    _ ≤ 2 * (1 - 1 / (3 * (n : ℝ))) ^ i := by
      rw [← mul_expect]
      exact mul_le_mul_of_nonneg_left (meanPotential i hn) (by norm_num)
    _ ≤ 2 * (Real.exp (-(1 / (3 * (n : ℝ))))) ^ i := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply pow_le_pow_left₀ (sub_nonneg.mpr (div_le_self zero_le_one (by linarith)))
      linarith only [Real.add_one_le_exp (-(1 / (3 * (n : ℝ))))]
    _ = _ := by
      rw [← Real.exp_nat_mul]
      congr 2
      ring

end StonePairs

open StonePairs

theorem OMA.solution : type_of% @OMA.S_mo_242388_c2.main := by
  refine ⟨?_, fun _ i hn => twoStones i hn, fun _ i b k hn => uniformTail i b k hn, ?_⟩
  · intro n i b k hn _ hk
    exact ⟨impossible i b k hk, togetherTail n i b k hk, splitTail n i b k hk,
      fun h => by subst b; exact missTail i k hn hk⟩
  · intro i b k hi
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (hi.atTop_div_const (by norm_num : (0 : ℝ) < 3))).const_mul 2
    rw [mul_zero] at h
    apply squeeze_zero_norm' _ h
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [Real.norm_eq_abs]
    exact uniformTail (i n) (b n) (k n) hn
