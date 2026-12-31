import OMAStatements.S_oeis_a245094_c2

namespace OMA.Tree245094
open OMA.S_oeis_a245094_c2 Finset

/- 辅助模型把每个正方形看作蜂窝格的一条边，从 A(0,0) 开始沿非根边行走。
模型允许往返。下文通过逐代集合等式证明它与原始二叉构造的首次到达完全一致。 -/
/-- 当前颜色一侧与 s 相接的全部方格，用这一侧的坐标表示。 -/
def incident (s : Finset Coord) : Finset Square := s ×ˢ Finset.univ

/-- 跨过非根方格，收集对侧的三角形。 -/
def step (t : ℤ) (s : Finset Coord) : Finset Coord :=
  ((incident s).erase root).image fun e => (crossEdge t e).1

/-- 第 n 步能到达的三角形，偶数步用 A 坐标，奇数步用 B 坐标。 -/
def reach : ℕ → Finset Coord
  | 0 => {(0, 0)}
  | n + 1 => step (if n % 2 = 0 then 1 else -1) (reach n)

/-- 统一换到 A 端坐标后，截至第 n 代已出现的所有正方形。 -/
def covered : ℕ → Finset Square
  | 0 => {root}
  | n + 1 => insert root (if n % 2 = 0 then incident (reach n)
      else (incident (reach n)).image (crossEdge (-1)))

def layer : ℕ → Finset Square
  | 0 => {root}
  | n + 1 => covered (n + 1) \ covered n

lemma mem_incident (s : Finset Coord) (e : Square) : e ∈ incident s ↔ e.1 ∈ s := by
  simp [incident]

lemma cross_back (t : ℤ) (e : Square) : crossEdge (-t) (crossEdge t e) = e := by
  rcases e with ⟨⟨x, y⟩, d⟩
  fin_cases d <;> simp [crossEdge]

lemma cross_inv (t : ℤ) (e : Square) : crossEdge t (crossEdge (-t) e) = e := by
  simpa using cross_back (-t) e

lemma cross_root (t : ℤ) : crossEdge t root = root := by simp [crossEdge, root]

lemma cross_inj (t : ℤ) : Function.Injective (crossEdge t) :=
  Function.LeftInverse.injective (cross_back t)

lemma next_mem {e : Square} {t : ℤ} {s : Finset Coord}
    (h : e ∈ incident s) (hr : e ≠ root) : (crossEdge t e).1 ∈ step t s :=
  mem_image.mpr ⟨e, mem_erase.mpr ⟨hr, h⟩, rfl⟩

lemma mem_step (t : ℤ) (s : Finset Coord) (x y : ℤ) :
    (x, y) ∈ step t s ↔
    ((x, y) ∈ s ∧ (x ≠ 0 ∨ y ≠ 0)) ∨ (x - t, y) ∈ s ∨ (x, y - t) ∈ s := by
  constructor
  · intro h
    obtain ⟨⟨⟨u, v⟩, d⟩, hm, he⟩ := mem_image.mp h
    rw [mem_erase, mem_incident] at hm
    fin_cases d <;> simp [crossEdge, root] at he hm <;> rcases he with ⟨rfl, rfl⟩ <;>
      simp_all
    grind
  · rintro (⟨h, hd⟩ | h | h)
    · exact mem_image.mpr ⟨((x, y), 0), mem_erase.mpr ⟨by simp [root]; grind,
          (mem_incident ..).mpr h⟩, by simp [crossEdge]⟩
    · exact mem_image.mpr ⟨((x - t, y), 1), mem_erase.mpr ⟨by simp [root],
          (mem_incident ..).mpr h⟩, by simp [crossEdge]⟩
    · exact mem_image.mpr ⟨((x, y - t), 2), mem_erase.mpr ⟨by simp [root],
          (mem_incident ..).mpr h⟩, by simp [crossEdge]⟩

lemma reach_B (m : ℕ) : reach (2 * m + 1) = step 1 (reach (2 * m)) := by
  rw [reach, if_pos (by omega)]

lemma reach_A (m : ℕ) : reach (2 * (m + 1)) = step (-1) (reach (2 * m + 1)) := by
  rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, reach, if_neg (by omega)]

lemma cover_A (m : ℕ) : covered (2 * m + 1) = insert root (incident (reach (2 * m))) := by
  rw [covered, if_pos (by omega)]

lemma cover_B (m : ℕ) : covered (2 * m + 2) =
    insert root ((incident (reach (2 * m + 1))).image (crossEdge (-1))) := by
  rw [covered, if_neg (by omega)]

/- 换坐标仅改变边的表示。跨到对面之后，旧边仍与可达集相接。 -/
lemma growing (n : ℕ) : covered n ⊆ covered (n + 1) := by
  cases n with
  | zero => simp [covered]
  | succ n =>
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rw [cover_A, cover_B, reach_B]
      intro e h
      by_cases he : e = root
      · exact mem_insert.mpr (.inl he)
      have hi := (mem_insert.mp h).resolve_left he
      exact mem_insert.mpr (.inr (mem_image.mpr ⟨crossEdge 1 e,
        (mem_incident ..).mpr (next_mem hi he), cross_back 1 e⟩))
    · change covered (2 * m + 2) ⊆ covered (2 * (m + 1) + 1)
      rw [cover_B, cover_A, reach_A]
      intro e h
      rcases mem_insert.mp h with he | hi
      · exact mem_insert.mpr (.inl he)
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hi
      by_cases hr : b = root
      · exact mem_insert.mpr (.inl (by rw [hr, cross_root]))
      exact mem_insert.mpr (.inr ((mem_incident ..).mpr (next_mem hb hr)))

lemma mem_children (n : ℕ) (e f : Square) :
    f ∈ children n e ↔ front n e = front n f ∧ f ≠ e := by
  have aux (u v : Square) : (∃ d : Fin 3, d ≠ u.2 ∧ (u.1, d) = v) ↔
      u.1 = v.1 ∧ v ≠ u := by
    rcases u with ⟨p, d⟩
    rcases v with ⟨q, c⟩
    simp only [Prod.mk.injEq, ne_eq]
    constructor
    · rintro ⟨i, hi, hp, rfl⟩
      exact ⟨hp, fun h => hi h.2⟩
    · rintro ⟨rfl, hc⟩
      exact ⟨c, fun h => hc ⟨rfl,h⟩, rfl, rfl⟩
  by_cases h : n % 2 = 0
  · simpa [children, front, h, mem_image] using aux e f
  · have eq (p : Square) : crossEdge (-1) p = f ↔ p = crossEdge 1 f := by
      rw [← (cross_inj 1).eq_iff (a := crossEdge (-1) p) (b := f), cross_inv]
    have snd_eq : (crossEdge 1 e).2 = e.2 := rfl
    simpa [children, front, h, mem_image, eq, snd_eq, (cross_inj 1).eq_iff] using
      aux (crossEdge 1 e) (crossEdge 1 f)

lemma mem_covered (n : ℕ) (e : Square) :
    e ∈ covered (n + 1) ↔ e = root ∨ front n e ∈ reach n := by
  rw [covered, mem_insert]
  by_cases h : n % 2 = 0
  · simp only [h, ↓reduceIte, front, mem_incident]
  · simp only [h, ↓reduceIte, front]
    apply or_congr_right
    constructor
    · intro he
      obtain ⟨b, hb, rfl⟩ := mem_image.mp he
      rw [cross_inv]
      exact (mem_incident ..).mp hb
    · intro he
      exact mem_image.mpr ⟨crossEdge 1 e, (mem_incident ..).mpr he, cross_back 1 e⟩

lemma root_mem (n : ℕ) : root ∈ covered n := by
  cases n <;> simp [covered]

lemma predecessor {p : Coord} (n : ℕ) (h : p ∈ reach (n + 1)) :
    ∃ e ∈ covered (n + 1), e ≠ root ∧ front (n + 1) e = p := by
  rw [reach] at h
  obtain ⟨b, hb, rfl⟩ := mem_image.mp h
  rw [mem_erase, mem_incident] at hb
  by_cases hn : n % 2 = 0
  · refine ⟨b, (mem_covered ..).mpr (.inr ?_), hb.1, ?_⟩
    · simpa [front, hn] using hb.2
    · simp [front, hn, show (n+1) % 2 ≠ 0 by omega]
  · refine ⟨crossEdge (-1) b, (mem_covered ..).mpr (.inr ?_), ?_, ?_⟩
    · simpa [front, hn, cross_inv] using hb.2
    · intro he
      exact hb.1 (cross_inj (-1) (he.trans (cross_root (-1)).symm))
    · simp [front, hn, show (n+1) % 2 = 0 by omega]

lemma earlier {n : ℕ} {e f : Square} (he : e ∈ covered n) (hr : e ≠ root)
    (hf : front (n + 1) e = front (n + 1) f) : f ∈ covered n := by
  cases n with
  | zero => simp [covered, hr] at he
  | succ k =>
    have eq : front (k + 1 + 1) = front k := by
      funext z
      simp only [front, show (k + 1 + 1) % 2 = k % 2 by omega]
    rw [eq] at hf
    rw [mem_covered] at he ⊢
    exact Or.inr (hf ▸ he.resolve_left hr)

lemma layer_step (n : ℕ) :
    (layer n).biUnion (children n) \ covered n = layer (n + 1) := by
  ext f
  rw [layer, mem_sdiff, mem_sdiff, mem_biUnion, mem_covered]
  constructor
  · rintro ⟨⟨e, he, hc⟩, hf⟩
    have h : front n e ∈ reach n := by
      cases n with
      | zero => simp [layer] at he; simp [he, front, root, reach]
      | succ k =>
        rw [layer, mem_sdiff] at he
        have hr : e ≠ root := fun h => he.2 (h.symm ▸ root_mem k)
        exact ((mem_covered ..).mp (growing _ he.1)).resolve_left hr
    rw [(mem_children ..).mp hc |>.1] at h
    exact ⟨Or.inr h, hf⟩
  · rintro ⟨hc, hf⟩
    have hr : f ≠ root := fun h => hf (h.symm ▸ root_mem n)
    have h := hc.resolve_left hr
    refine ⟨?_, hf⟩
    cases n with
    | zero =>
      refine ⟨root, by simp [layer], (mem_children ..).mpr ⟨?_, hr⟩⟩
      simp [reach] at h
      rw [h]
      rfl
    | succ k =>
      obtain ⟨e, he, hne, hp⟩ := predecessor k h
      refine ⟨e, ?_, (mem_children ..).mpr ⟨hp, fun heq => hf (heq.symm ▸ he)⟩⟩
      rw [layer, mem_sdiff]
      exact ⟨he, fun h0 => hf (growing k (earlier h0 hne hp))⟩

lemma tree_eq (n : ℕ) : tree n = (covered n, layer n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tree, ih]
    change (covered n ∪ ((layer n).biUnion (children n) \ covered n),
      (layer n).biUnion (children n) \ covered n) = _
    rw [layer_step, layer, union_sdiff_of_subset (growing n)]

lemma new_count (n : ℕ) : a (n + 1) + (covered n).card = (covered (n + 1)).card := by
  rw [a, tree_eq]
  change (layer (n + 1)).card + _ = _
  rw [layer, card_sdiff_add_card_eq_card (growing n)]

/- 六个半平面确定每种颜色的可达区域。B 侧在第三步还缺原点。 -/
def region (m d x y : ℤ) : Prop :=
  -m ≤ x ∧ x ≤ m + d ∧ -m ≤ y ∧ y ≤ m + d ∧ 1 - m ≤ x + y ∧ x + y ≤ m + d

lemma first_A (x y : ℤ) : (x, y) ∈ reach 2 ↔ region 1 0 x y := by
  simp only [reach, Nat.zero_mod, Nat.mod_succ, ↓reduceIte, mem_step, mem_singleton,
    Prod.mk.injEq, region]
  norm_num
  omega

set_option maxHeartbeats 1200000 in
lemma A_to_B (m : ℕ) (hm : 1 ≤ m)
    (H : ∀ x y : ℤ, (x, y) ∈ reach (2 * m) ↔ region m 0 x y) (x y : ℤ) :
    (x, y) ∈ reach (2 * m + 1) ↔ region m 1 x y ∧ (x ≠ 0 ∨ y ≠ 0 ∨ 2 ≤ m) := by
  rw [reach_B, mem_step, H, H, H]
  unfold region
  constructor <;> intro h <;> omega

set_option maxHeartbeats 1200000 in
lemma B_to_A (m : ℕ) (hm : 1 ≤ m)
    (H : ∀ x y : ℤ, (x, y) ∈ reach (2 * m + 1) ↔
      region m 1 x y ∧ (x ≠ 0 ∨ y ≠ 0 ∨ 2 ≤ m)) (x y : ℤ) :
    (x, y) ∈ reach (2 * (m + 1)) ↔ region (↑(m + 1 : ℕ)) 0 x y := by
  rw [reach_A, mem_step, H, H, H]
  unfold region
  constructor <;> intro h <;> omega

lemma shape_A (m : ℕ) (hm : 1 ≤ m) :
    ∀ x y : ℤ, (x, y) ∈ reach (2 * m) ↔ region m 0 x y := by
  induction m, hm using Nat.le_induction with
  | base => simpa using first_A
  | succ m hm ih => exact B_to_A m hm (A_to_B m hm ih)

lemma shape_B (m : ℕ) (hm : 2 ≤ m) (x y : ℤ) :
    (x, y) ∈ reach (2 * m + 1) ↔ region m 1 x y := by
  rw [A_to_B m (by omega) (shape_A m (by omega))]
  simp [hm]

lemma fills (e : Square) : ∃ n : ℕ, e ∈ covered n := by
  rcases e with ⟨⟨x,y⟩, d⟩
  let m := x.natAbs + y.natAbs + 1
  refine ⟨2 * m + 1, ?_⟩
  rw [cover_A, mem_insert, mem_incident]
  right
  exact (shape_A m (by omega) x y).mpr (by unfold region m; omega)

/- 计数时只比较坐标集。两色的坐标原点不同，但每个端点都恰好贡献三条边。
从第 4 步起，根方格已包含在相应的关联边集中。 -/
lemma card_incident (s : Finset Coord) : (incident s).card = 3 * s.card := by
  simp [incident, Nat.mul_comm]

lemma total_A (m : ℕ) (hm : 1 ≤ m) :
    (covered (2 * m + 1)).card = 3 * (reach (2 * m)).card := by
  have hr : root ∈ incident (reach (2 * m)) :=
    (mem_incident ..).mpr ((shape_A m hm 0 0).mpr (by unfold region; omega))
  rw [cover_A, insert_eq_of_mem hr, card_incident]

lemma total_B (m : ℕ) (hm : 2 ≤ m) :
    (covered (2 * m + 2)).card = 3 * (reach (2 * m + 1)).card := by
  have hr : root ∈ incident (reach (2 * m + 1)) :=
    (mem_incident ..).mpr ((shape_B m hm 0 0).mpr (by unfold region; omega))
  rw [cover_B, insert_eq_of_mem (mem_image.mpr ⟨root, hr, cross_root (-1)⟩),
    card_image_of_injective _ (cross_inj (-1)), card_incident]

/- 由 A 到 B，三个上界各外移一格。依次枚举 x = m+1、y = m+1、
x+y = m+1 的新点，最后一段去掉已计过的两个端点。 -/
def upper (m i : ℤ) : Coord :=
  if i ≤ m then (m + 1, i - m)
  else if i ≤ 2 * m + 1 then (i - 2 * m - 1, m + 1)
  else (i - 2 * m - 1, 3 * m + 2 - i)

set_option maxHeartbeats 1000000 in
lemma upper_card (m : ℕ) (hm : 2 ≤ m) :
    (reach (2 * m + 1) \ reach (2 * m)).card = 3 * m + 2 := by
  apply card_eq_of_bijective (fun i _ => upper m i)
  · rintro ⟨x, y⟩ h
    rw [mem_sdiff, shape_B m hm, shape_A m (by omega)] at h
    unfold region at h
    by_cases hx : x = m + 1
    · refine ⟨(y + m).toNat, by omega, ?_⟩
      unfold upper
      split_ifs <;> simp only [Prod.mk.injEq] <;> omega
    · refine ⟨(x + 2 * m + 1).toNat, by omega, ?_⟩
      unfold upper
      split_ifs <;> simp only [Prod.mk.injEq] <;> omega
  · intro i hi
    unfold upper
    split_ifs <;> rw [mem_sdiff, shape_B m hm, shape_A m (by omega)] <;>
      unfold region <;> omega
  · intro i j hi hj h
    unfold upper at h
    split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

/- 由 B 到下一层 A，三个下界各外移一格。依次枚举 x = -m-1、y = -m-1、
x+y = -m 的新点。 -/
def lower (m i : ℤ) : Coord :=
  if i ≤ m then (-m - 1, i + 1)
  else if i ≤ 2 * m + 1 then (i - m, -m - 1)
  else (i - 3 * m - 2, 2 * m + 2 - i)

set_option maxHeartbeats 1000000 in
lemma lower_card (m : ℕ) (hm : 2 ≤ m) :
    (reach (2 * (m + 1)) \ reach (2 * m + 1)).card = 3 * m + 3 := by
  apply card_eq_of_bijective (fun i _ => lower m i)
  · rintro ⟨x, y⟩ h
    rw [mem_sdiff, shape_A (m + 1) (by omega), shape_B m hm] at h
    unfold region at h
    by_cases hx : x = -(m : ℤ) - 1
    · refine ⟨(y - 1).toNat, by omega, ?_⟩
      unfold lower
      split_ifs <;> simp only [Prod.mk.injEq] <;> omega
    by_cases hy : y = -(m : ℤ) - 1
    · refine ⟨(x + m).toNat, by omega, ?_⟩
      unfold lower
      split_ifs <;> simp only [Prod.mk.injEq] <;> omega
    · refine ⟨(x + 3 * m + 2).toNat, by omega, ?_⟩
      unfold lower
      split_ifs <;> simp only [Prod.mk.injEq] <;> omega
  · intro i hi
    unfold lower
    split_ifs <;> rw [mem_sdiff, shape_A (m + 1) (by omega), shape_B m hm] <;>
      unfold region <;> omega
  · intro i j hi hj h
    unfold lower at h
    split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

lemma growth_even (m : ℕ) (hm : 2 ≤ m) : a (2 * m + 2) = 9 * m + 6 := by
  have hs : reach (2 * m) ⊆ reach (2 * m + 1) := by
    rintro ⟨x,y⟩ h
    rw [shape_A m (by omega)] at h
    rw [shape_B m hm]
    unfold region at *
    omega
  have h := card_sdiff_add_card_eq_card hs
  rw [upper_card m hm] at h
  have hc := new_count (2 * m + 1)
  rw [total_A m (by omega), total_B m hm] at hc
  change a (2 * m + 2) + 3 * (reach (2 * m)).card = _ at hc
  omega

lemma growth_odd (m : ℕ) (hm : 2 ≤ m) : a (2 * m + 3) = 9 * m + 9 := by
  have hs : reach (2 * m + 1) ⊆ reach (2 * (m + 1)) := by
    rintro ⟨x,y⟩ h
    rw [shape_B m hm] at h
    rw [shape_A (m + 1) (by omega)]
    unfold region at *
    omega
  have h := card_sdiff_add_card_eq_card hs
  rw [lower_card m hm] at h
  have hc := new_count (2 * m + 2)
  rw [total_B m hm, show 2 * m + 2 + 1 = 2 * (m + 1) + 1 by omega,
    total_A (m + 1) (by omega)] at hc
  change a (2 * m + 3) + 3 * (reach (2 * m + 1)).card = _ at hc
  omega

/- 从几何定义直接计算前六代。 -/
set_option maxHeartbeats 1500000 in
lemma initial : a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 4 ∧ a 3 = 8 ∧ a 4 = 13 ∧ a 5 = 20 := by
  have h : (covered 0).card = 1 ∧ (covered 1).card = 3 ∧ (covered 2).card = 7 ∧
      (covered 3).card = 15 ∧ (covered 4).card = 28 ∧ (covered 5).card = 48 := by
    decide +kernel
  have h1 := new_count 0
  have h2 := new_count 1
  have h3 := new_count 2
  have h4 := new_count 3
  have h5 := new_count 4
  norm_num at h1 h2 h3 h4 h5
  exact ⟨by rfl, by omega⟩

lemma first_time (e : Square) : ∃! n : ℕ, e ∈ (tree n).2 := by
  have mono : Monotone covered := monotone_nat_of_le_succ growing
  have hex := fills e
  let n := Nat.find hex
  have hn : e ∈ covered n := Nat.find_spec hex
  have hmin : ∀ k, k < n → e ∉ covered k :=
    fun k hk => Nat.find_min hex hk
  refine ⟨n, ?_, ?_⟩
  · change e ∈ (tree n).2
    rw [tree_eq]
    change e ∈ layer n
    generalize n = t at hn hmin ⊢
    cases t with
    | zero => exact hn
    | succ k => exact mem_sdiff.mpr ⟨hn, hmin k (by omega)⟩
  · intro k hk
    rw [tree_eq] at hk
    change e ∈ layer k at hk
    cases k with
    | zero =>
      have h0 : e ∈ covered 0 := hk
      exact le_antisymm (Nat.zero_le _) (Nat.find_min' hex h0)
    | succ k =>
      rw [layer, mem_sdiff] at hk
      exact le_antisymm (Nat.lt_of_not_ge (fun h => hk.2 (mono h hn)))
        (Nat.find_min' hex hk.1)

lemma even_odd (k : ℕ) (hk : 3 ≤ k) :
    a (2 * k) + 3 = 9 * k ∧ a (2 * k + 1) = 9 * k := by
  have he := growth_even (k - 1) (by omega)
  have ho := growth_odd (k - 1) (by omega)
  rw [show 2 * (k - 1) + 2 = 2 * k by omega] at he
  rw [show 2 * (k - 1) + 3 = 2 * k + 1 by omega] at ho
  omega

lemma linear (n : ℕ) (hn : 5 < n) : a n + 3 * ((n + 1) % 2) = 9 * (n / 2) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩ <;>
    have := even_odd k (by omega) <;> omega

lemma recurrence (n : ℕ) (hn : 8 < n) :
    (a n : ℤ) = a (n - 1) + a (n - 2) - a (n - 3) := by
  have h0 := linear n (by omega)
  have h1 := linear (n - 1) (by omega)
  have h2 := linear (n - 2) (by omega)
  have h3 := linear (n - 3) (by omega)
  omega

lemma barker (n : ℕ) (hn : 5 < n) :
    (a n : ℚ) = 3 * ((-1) ^ n + 6 * n - 5) / 4 := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have he : (a (2 * k) : ℚ) + 3 = 9 * k := by
      exact_mod_cast (even_odd k (by omega)).1
    rw [pow_mul]
    push_cast
    norm_num
    linarith
  · rw [(even_odd k (by omega)).2, pow_succ, pow_mul]
    push_cast
    norm_num
    ring

open PowerSeries

/- 母函数部分沿用原版证明（@oceancheol）的逐系数展开方法。这里的初值和
递推式均已从方格构造推出。分母的常数项为 1，故可在整数形式幂级数中清分母。 -/
set_option maxHeartbeats 1000000 in
lemma generating :
    mk (fun n => (a n : ℤ)) * ((X - 1) ^ 2 * (X + 1)) =
      2 * X ^ 8 - 4 * X ^ 7 - X ^ 6 + 3 * X ^ 5 + 3 * X ^ 4 + 3 * X ^ 3 + X ^ 2 + X + 1 := by
  let F := mk (fun n => (a n : ℤ))
  have expand : F * ((X - 1) ^ 2 * (X + 1)) =
      X ^ 3 * F - X ^ 2 * F - X ^ 1 * F + F := by ring
  have num : (2 * X ^ 8 - 4 * X ^ 7 - X ^ 6 + 3 * X ^ 5 + 3 * X ^ 4 + 3 * X ^ 3 +
      X ^ 2 + X + 1 : PowerSeries ℤ) =
      C 2 * X ^ 8 - C 4 * X ^ 7 - X ^ 6 + C 3 * X ^ 5 + C 3 * X ^ 4 + C 3 * X ^ 3 +
      X ^ 2 + X ^ 1 + X ^ 0 := by
    simp only [map_ofNat]
    ring
  rw [expand, num]
  ext n
  simp only [F, map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_mk, coeff_X_pow]
  by_cases h : n ≤ 8
  · obtain ⟨h0,h1,h2,h3,h4,h5⟩ := initial
    have h6 : a 6 = 24 := growth_even 2 (by decide)
    have h7 : a 7 = 27 := growth_odd 2 (by decide)
    have h8 : a 8 = 33 := growth_even 3 (by decide)
    interval_cases n <;> norm_num [h0,h1,h2,h3,h4,h5,h6,h7,h8]
  · have hr := recurrence n (by omega)
    simp [show 3 ≤ n by omega, show 2 ≤ n by omega, show 1 ≤ n by omega,
      show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega,
      show n ≠ 3 by omega, show n ≠ 4 by omega, show n ≠ 5 by omega,
      show n ≠ 6 by omega, show n ≠ 7 by omega, show n ≠ 8 by omega]
    omega

end OMA.Tree245094

open OMA.S_oeis_a245094_c2 OMA.Tree245094 in
theorem OMA.solution : type_of% @OMA.S_oeis_a245094_c2.main := by
  refine ⟨barker, recurrence, generating, ?_, first_time⟩
  intro m hm
  have h := even_odd m hm
  omega
