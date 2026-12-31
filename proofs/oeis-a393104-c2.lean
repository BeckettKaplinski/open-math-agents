import OMAStatements.S_oeis_a393104_c2

open OMA.S_oeis_a393104_c2
open Finset

/-!
以下按总表面积的一半计数。若没有一块跨满两个方向，外表面计数给出
下界 5n²。否则旋转坐标，使一块的 yz 投影为整个正方形。若存在被
多块分割的 x 层，设该层经过 m 块。所有块的 yz 投影面积之和至少为
2n² + 4 - m，另外两种投影面积之和至少为 2n² + n + m - 2。
相加即得 4n² + n + 2。下界不需要用到形状互异，构造时逐一验证。
-/

namespace CuboidBound

variable {n : ℕ} {X Y Z : Axis} {I : Span}

private lemma bounds (h : I.valid n) : 1 ≤ I.len ∧ I.len ≤ n := by
  unfold Span.valid at h
  unfold Span.len
  omega

private lemma full (h : I.valid n) (e : I.len = n) {p : ℕ} (hp : p < n) :
    I.contains p := by
  unfold Span.valid at h
  unfold Span.len at e
  unfold Span.contains
  omega

private def delta (F : ℕ → ℤ) (I : Span) := F I.hi - F I.lo

private def wt (F : ℕ → ℤ) (I : Span) (p : ℕ) : ℤ :=
  if I.lo ≤ p ∧ p < I.hi then F (p+1) - F p else 0

private lemma telescope (F : ℕ → ℤ) (h : I.valid n) :
    delta F I = ∑ p ∈ range n, wt F I p := by
  unfold wt delta
  rw [← sum_filter]
  have eq : (range n).filter (fun p => I.lo ≤ p ∧ p < I.hi) = Ico I.lo I.hi := by
    ext p
    simp only [mem_filter, mem_range, mem_Ico]
    have := h.2
    omega
  rw [eq]
  have hs := sum_range_add_sum_Ico (fun p => F (p+1) - F p) h.1.le
  rw [sum_range_sub, sum_range_sub] at hs
  linarith

/-- 用三个一维差分的乘积给单位格赋权，按所属长方体求和。
    坐标函数给出长度，阶跃函数选取指定层。 -/
private lemma mass (T : Tiling n X Y Z) (F G H : ℕ → ℤ) :
    ∑ i, delta F (X i) * delta G (Y i) * delta H (Z i) =
      (F n - F 0) * (G n - G 0) * (H n - H 0) := by
  have cell (p q r : ℕ) (hp : p < n) (hq : q < n) (hr : r < n) :
      ∑ i, wt F (X i) p * wt G (Y i) q * wt H (Z i) r =
        (F (p+1) - F p) * (G (q+1) - G q) * (H (r+1) - H r) := by
    obtain ⟨i, ⟨a, b, c⟩, hu⟩ := T.fill p hp q hq r hr
    unfold Span.contains at a b c hu
    rw [sum_eq_single i]
    · simp [wt, a, b, c]
    · intro j _ hji
      unfold wt
      split_ifs with u v w
      · exact (hji (hu j ⟨u, v, w⟩)).elim
      all_goals simp
    · simp
  conv_rhs =>
    rw [← sum_range_sub F, ← sum_range_sub G, ← sum_range_sub H]
  have dx (i) := telescope F (T.x i)
  have dy (i) := telescope G (T.y i)
  have dz (i) := telescope H (T.z i)
  simp only [dx, dy, dz, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_comm]
  refine sum_congr rfl fun q hq => ?_
  rw [sum_comm]
  exact sum_congr rfl fun r hr => cell r q p (mem_range.mp hr) (mem_range.mp hq) (mem_range.mp hp)

private def coord (t : ℕ) : ℤ := t

private lemma coord_len (J : Span) : delta coord J = J.len := rfl

private def ends (n t : ℕ) : ℤ := if t = 0 then 0 else if t = n then 2 else 1

private lemma ends_bound (h : I.valid n) : delta (ends n) I ≤ 2 ∧
    (I.len ≠ n → delta (ends n) I ≤ 1) := by
  unfold delta ends Span.len
  unfold Span.valid at h
  split_ifs <;> omega

private lemma volume (T : Tiling n X Y Z) :
    ∑ i, (X i).len * (Y i).len * (Z i).len = (n : ℤ)^3 := by
  have h := mass T coord coord coord
  simp only [coord_len] at h
  simpa [coord, pow_succ] using h

/- 若每块至多跨满一个方向，六个外表面被各块覆盖。
   一块在同一方向上多覆盖的第二个面，面积至多为该块体积除以 n。 -/
private lemma box_charge (a b c : ℤ) (x y z N : ℤ)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (hn : 0 ≤ N)
    (ha : a ≤ 2 ∧ (x ≠ N → a ≤ 1))
    (hb : b ≤ 2 ∧ (y ≠ N → b ≤ 1))
    (hc : c ≤ 2 ∧ (z ≠ N → c ≤ 1))
    (hxy : ¬(x = N ∧ y = N)) (hyz : ¬(y = N ∧ z = N))
    (hxz : ¬(x = N ∧ z = N)) :
    N * (a*y*z + x*b*z + x*y*c) ≤ N * (y*z + x*(y+z)) + x*y*z := by
  have aux (A B C : ℤ) (u : a ≤ A) (v : b ≤ B) (w : c ≤ C) :
      N * (a*y*z + x*b*z + x*y*c) ≤ N * (A*y*z + x*B*z + x*y*C) := by
    apply mul_le_mul_of_nonneg_left _ hn
    have h₁ := mul_le_mul_of_nonneg_right u (show 0 ≤ y*z by positivity)
    have h₂ := mul_le_mul_of_nonneg_right v (show 0 ≤ x*z by positivity)
    have h₃ := mul_le_mul_of_nonneg_right w (show 0 ≤ x*y by positivity)
    linarith only [h₁,h₂,h₃]
  by_cases e : x = N
  · refine (aux 2 1 1 ha.1 (hb.2 (fun f => hxy ⟨e,f⟩))
        (hc.2 (fun f => hxz ⟨e,f⟩))).trans ?_
    rw [e]
    exact le_of_eq (by ring)
  by_cases f : y = N
  · refine (aux 1 2 1 (ha.2 e) hb.1 (hc.2 (fun g => hyz ⟨f,g⟩))).trans ?_
    rw [f]
    exact le_of_eq (by ring)
  by_cases g : z = N
  · refine (aux 1 1 2 (ha.2 e) (hb.2 f) hc.1).trans ?_
    rw [g]
    exact le_of_eq (by ring)
  refine (aux 1 1 1 (ha.2 e) (hb.2 f) (hc.2 g)).trans ?_
  linarith only [show 0 ≤ x*y*z by positivity]

private lemma no_slab (T : Tiling n X Y Z) (hn : 6 ≤ n)
    (hxy : ¬ ∃ i, (X i).len = n ∧ (Y i).len = n)
    (hyz : ¬ ∃ i, (Y i).len = n ∧ (Z i).len = n)
    (hxz : ¬ ∃ i, (X i).len = n ∧ (Z i).len = n) :
    4 * (n : ℤ)^2 + n + 2 ≤ halfArea X Y Z := by
  have a := mass T (ends n) coord coord
  have b := mass T coord (ends n) coord
  have c := mass T coord coord (ends n)
  have en : ends n n = 2 := by simp [ends, show n ≠ 0 by omega]
  have ez : ends n 0 = 0 := by simp [ends]
  simp only [coord_len, en, ez, coord, Nat.cast_zero, sub_zero] at a b c
  have h := sum_le_sum (s := (univ : Finset (Fin 5))) fun i _ =>
    box_charge _ _ _ _ _ _ (n : ℤ) (bounds (T.x i)).1 (bounds (T.y i)).1
      (bounds (T.z i)).1 (by positivity) (ends_bound (T.x i)) (ends_bound (T.y i))
      (ends_bound (T.z i)) (fun h => hxy ⟨i,h⟩) (fun h => hyz ⟨i,h⟩)
      (fun h => hxz ⟨i,h⟩)
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, a, b, c,
    sum_add_distrib, ← mul_sum, volume T] at h
  have hn' : (6 : ℤ) ≤ n := by omega
  have h₅ : 5 * (n : ℤ)^2 ≤ halfArea X Y Z := by
    apply le_of_mul_le_mul_left _ (show (0 : ℤ) < n by omega)
    unfold halfArea
    linarith only [h]
  nlinarith

private def stepAt (p t : ℕ) : ℤ := if p < t then 1 else 0

private lemma step_in (h : I.contains p) : delta (stepAt p) I = 1 := by
  simp [delta, stepAt, h.2, not_lt.mpr h.1]

private lemma step_out (h : I.valid n) (hp : ¬ I.contains p) :
    delta (stepAt p) I = 0 := by
  unfold Span.valid at h
  unfold Span.contains at hp
  unfold delta stepAt
  split_ifs <;> omega

private def omitOne (p t : ℕ) : ℤ := (t : ℤ) - stepAt p t
private def omitTwo (p q t : ℕ) : ℤ := (t : ℤ) - stepAt p t - stepAt q t

private lemma one_lb (I : Span) : I.len - 1 ≤ delta (omitOne 0) I := by
  unfold Span.len delta omitOne stepAt
  split_ifs <;> omega

private lemma two_lb {p q : ℕ}
    (hpq : ¬ (I.contains p ∧ I.contains q)) : I.len - 1 ≤ delta (omitTwo p q) I := by
  unfold Span.contains at hpq
  unfold Span.len delta omitTwo stepAt
  split_ifs <;> omega

private structure Square (n : ℕ) (S : Finset (Fin 5)) (Y Z : Axis) : Prop where
  y : ∀ i, (Y i).valid n
  z : ∀ i, (Z i).valid n
  proper : ∀ i ∈ S, ¬ ((Y i).len = n ∧ (Z i).len = n)
  unique : ∀ i ∈ S, ∀ j ∈ S, ∀ q r, (Y i).contains q → (Z i).contains r →
    (Y j).contains q → (Z j).contains r → i = j
  mass : ∀ G H : ℕ → ℤ, ∑ i ∈ S, delta G (Y i) * delta H (Z i) =
    (G n - G 0) * (H n - H 0)

variable {S : Finset (Fin 5)}

private lemma Square.swap (Q : Square n S Y Z) : Square n S Z Y := by
  refine ⟨Q.z, Q.y, fun i hi e => Q.proper i hi e.symm,
    fun i hi j hj q r a b c d => Q.unique i hi j hj r q b a d c, ?_⟩
  intro G H
  simpa only [mul_comm] using Q.mass H G

private lemma Square.area (Q : Square n S Y Z) :
    ∑ i ∈ S, (Y i).len * (Z i).len = (n : ℤ)^2 := by
  have h := Q.mass coord coord
  simp only [coord_len] at h
  simpa [coord, sq] using h

/- 若有一块跨满横向，取它纵向内外各一行。任一矩形都不可能同时
   包含这两行。删去这两行和一列，计数剩下的单位格。 -/
private lemma strip (Q : Square n S Y Z) (hn : 6 ≤ n)
    (h : ∃ i ∈ S, (Y i).len = n) :
    ∑ i ∈ S, ((Y i).len - 1) * ((Z i).len - 1) ≤ ((n : ℤ)-1) * (n-2) := by
  obtain ⟨i, hi, wide⟩ := h
  have hz := Q.z i
  have small : (Z i).len ≠ n := fun e => Q.proper i hi ⟨wide,e⟩
  let p := (Z i).lo
  have pin : (Z i).contains p := ⟨le_rfl, hz.1⟩
  have hp : p < n := lt_of_lt_of_le pin.2 hz.2
  obtain ⟨q, hq, qout⟩ : ∃ q < n, ¬ (Z i).contains q := by
    unfold Span.valid at hz
    unfold Span.len at small
    unfold Span.contains
    by_cases e : (Z i).lo = 0
    · exact ⟨n-1, by omega, by omega⟩
    · exact ⟨0, by omega, by omega⟩
  have cut (j) (hj : j ∈ S) : ¬ ((Z j).contains p ∧ (Z j).contains q) := by
    rintro ⟨jp,jq⟩
    have yj := Q.y j
    have u := Q.unique i hi j hj (Y j).lo p
      (full (Q.y i) wide (lt_of_lt_of_le yj.1 yj.2)) pin ⟨le_rfl, yj.1⟩ jp
    subst j
    exact qout jq
  calc
    _ ≤ ∑ j ∈ S, delta (omitOne 0) (Y j) * delta (omitTwo p q) (Z j) := by
      refine sum_le_sum fun j hj => ?_
      have y := (bounds (Q.y j)).1
      have z := (bounds (Q.z j)).1
      exact mul_le_mul (one_lb _) (two_lb (cut j hj)) (by omega)
        (le_trans (by omega : 0 ≤ (Y j).len - 1) (one_lb _))
    _ = _ := by
      rw [Q.mass]
      simp only [omitOne, omitTwo, stepAt, if_pos hp, if_pos hq, if_pos (show 0 < n by omega),
        Nat.not_lt_zero, if_false, Nat.cast_zero]
      ring

private lemma Square.edge (Q : Square n S Y Z) (hn : 6 ≤ n)
    (h : ¬ ∃ i ∈ S, (Y i).len = n) :
    2 * (n : ℤ) ≤ ∑ i ∈ S, (Z i).len := by
  have e := Q.mass (ends n) coord
  have en : ends n n = 2 := by simp [ends, show n ≠ 0 by omega]
  have ez : ends n 0 = 0 := by simp [ends]
  simp only [coord_len, en, ez, coord, Nat.cast_zero, sub_zero] at e
  rw [← e]
  refine sum_le_sum fun i hi => ?_
  have d := (ends_bound (Q.y i)).2 (fun he => h ⟨i, hi, he⟩)
  exact mul_le_of_le_one_left (by have := (bounds (Q.z i)).1; omega) d

private lemma Square.wall (Q : Square n S Y Z) (hn : 6 ≤ n) :
    3 * (n : ℤ) + S.card - 2 ≤ ∑ i ∈ S, ((Y i).len + (Z i).len) := by
  suffices h : ∑ i ∈ S, ((Y i).len - 1) * ((Z i).len - 1) ≤ ((n : ℤ)-1) * (n-2) by
    have eq (u v : ℤ) : (u-1)*(v-1) = u*v - (u+v) + 1 := by ring
    simp only [eq, sum_add_distrib, sum_sub_distrib, Q.area, sum_const, nsmul_eq_mul,
      mul_one] at h
    rw [sum_add_distrib]
    linarith only [h]
  by_cases hy : ∃ i ∈ S, (Y i).len = n
  · exact strip Q hn hy
  by_cases hz : ∃ i ∈ S, (Z i).len = n
  · simpa only [mul_comm] using strip Q.swap hn hz
  have e₁ := Q.edge hn hy
  have e₂ := Q.swap.edge hn hz
  have hS : S.card ≤ 5 := by simpa using card_le_univ S
  have hN : (S.card : ℤ) ≤ n := by omega
  have eq (u v : ℤ) : (u-1)*(v-1) = u*v - (u+v) + 1 := by ring
  simp only [eq, sum_add_distrib, sum_sub_distrib, Q.area, sum_const, nsmul_eq_mul,
    mul_one]
  linarith only [hN,e₁,e₂]

private def layer (X : Axis) (p : ℕ) : Finset (Fin 5) :=
  univ.filter (fun i => (X i).lo ≤ p ∧ p < (X i).hi)

private lemma mem_layer {i : Fin 5} {p : ℕ} :
    i ∈ layer X p ↔ (X i).contains p := by
  simp [layer, Span.contains]

private lemma slice (T : Tiling n X Y Z) {p : ℕ} (hp : p < n)
    (j : Fin 5) (hj : (X j).contains p) (small : ¬ ((Y j).len = n ∧ (Z j).len = n)) :
    Square n (layer X p) Y Z := by
  have hu : ∀ i ∈ layer X p, ∀ k ∈ layer X p, ∀ q r, (Y i).contains q → (Z i).contains r →
      (Y k).contains q → (Z k).contains r → i = k := by
    intro i hi k hk q r yi zi yk zk
    have hq := lt_of_lt_of_le yi.2 (T.y i).2
    have hr := lt_of_lt_of_le zi.2 (T.z i).2
    exact (T.fill p hp q hq r hr).unique ⟨mem_layer.mp hi, yi, zi⟩ ⟨mem_layer.mp hk, yk, zk⟩
  refine ⟨T.y, T.z, ?_, hu, ?_⟩
  · rintro i hi ⟨a,b⟩
    have y := T.y j
    have z := T.z j
    have e := hu i hi j (mem_layer.mpr hj) (Y j).lo (Z j).lo
      (full (T.y i) a (lt_of_lt_of_le y.1 y.2)) (full (T.z i) b (lt_of_lt_of_le z.1 z.2))
      ⟨le_rfl, y.1⟩ ⟨le_rfl, z.1⟩
    subst i
    exact small ⟨a,b⟩
  · intro G H
    have e := mass T (stepAt p) G H
    have ep : stepAt p n - stepAt p 0 = 1 := by simp [stepAt, hp]
    rw [ep, one_mul] at e
    rw [← e]
    unfold layer
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split
    · next h => rw [step_in (I := X i) (p := p) h, one_mul]
    · next h => rw [step_out (T.x i) (p := p) h, zero_mul, zero_mul]

/- 一个完整的截面和选定的非平凡截面分别贡献 n²。
   其余每块投影面积至少为 1。 -/
private lemma projections (T : Tiling n X Y Z) (Q : Square n S Y Z)
    (i : Fin 5) (yi : (Y i).len = n) (zi : (Z i).len = n) :
    2 * (n : ℤ)^2 + 4 - S.card ≤ ∑ k, (Y k).len * (Z k).len := by
  have ni : i ∉ S := fun h => Q.proper i h ⟨yi,zi⟩
  have h : ∑ k ∈ insert i S, ((Y k).len * (Z k).len - 1) ≤
      ∑ k, ((Y k).len * (Z k).len - 1) := by
    refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => ?_
    have y := (bounds (T.y k)).1
    have z := (bounds (T.z k)).1
    nlinarith
  rw [sum_insert ni, yi, zi, sum_sub_distrib, Q.area, sum_sub_distrib] at h
  simp only [sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_fin] at h
  norm_num at h
  linarith only [h]

/- 每块在每一层都有 n(y+z) ≥ 2yz。对经过选定层的块单独保留
   这一层的差值，以便使用正方形截面的周长下界。 -/
private lemma lateral_box (x y z N : ℤ) (hx : 1 ≤ x) (hy : 1 ≤ y ∧ y ≤ N)
    (hz : 1 ≤ z ∧ z ≤ N) (P : Prop) [Decidable P] :
    2 * (x*y*z) + (if P then N*(y+z) - 2*(y*z) else 0) ≤ N * (x*(y+z)) := by
  have b : 2*(y*z) ≤ N*(y+z) := by
    have a := mul_le_mul_of_nonneg_right hy.2 (show 0 ≤ z by omega)
    have c := mul_le_mul_of_nonneg_right hz.2 (show 0 ≤ y by omega)
    linarith only [a,c]
  split
  · linarith only [mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hx)]
  · linarith only [mul_le_mul_of_nonneg_left b (show 0 ≤ x by omega)]

private lemma lateral (T : Tiling n X Y Z) (Q : Square n S Y Z) (hn : 6 ≤ n) :
    2 * (n : ℤ)^2 + n + S.card - 2 ≤ ∑ k, (X k).len * ((Y k).len + (Z k).len) := by
  have h := sum_le_sum (s := (univ : Finset (Fin 5))) fun i _ =>
    lateral_box _ _ _ _ (bounds (T.x i)).1 (bounds (T.y i)) (bounds (T.z i)) (i ∈ S)
  rw [sum_add_distrib, ← mul_sum, volume T, ← sum_filter, filter_mem_eq_inter, univ_inter,
    sum_sub_distrib, ← mul_sum, ← mul_sum, Q.area, ← mul_sum] at h
  apply le_of_mul_le_mul_left _ (show (0 : ℤ) < n by omega)
  linarith only [h, mul_le_mul_of_nonneg_left (Q.wall hn) (show (0 : ℤ) ≤ n by omega)]

private lemma slab (T : Tiling n X Y Z) (hn : 6 ≤ n)
    (h : ∃ i, (Y i).len = n ∧ (Z i).len = n) :
    4 * (n : ℤ)^2 + n + 2 ≤ halfArea X Y Z := by
  obtain ⟨i, yi, zi⟩ := h
  by_cases hs : ∃ j, ¬ ((Y j).len = n ∧ (Z j).len = n)
  · obtain ⟨j, hj⟩ := hs
    have x := T.x j
    have Q := slice T (p := (X j).lo) (lt_of_lt_of_le x.1 x.2) j ⟨le_rfl,x.1⟩ hj
    unfold halfArea
    rw [sum_add_distrib]
    linarith only [projections T Q i yi zi, lateral T Q hn]
  push Not at hs
  have hb : (∑ _k : Fin 5, (n : ℤ)^2) ≤ halfArea X Y Z := by
    refine sum_le_sum fun k _ => ?_
    rw [(hs k).1, (hs k).2, sq]
    have := (bounds (T.x k)).1
    exact le_add_of_nonneg_right (by positivity)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hb
  norm_num at hb
  have hn' : (6 : ℤ) ≤ n := by omega
  nlinarith

private lemma rotate (T : Tiling n X Y Z) : Tiling n Y Z X := by
  refine ⟨T.y, T.z, T.x, ?_⟩
  intro q hq r hr p hp
  obtain ⟨i, ⟨a,b,c⟩, hu⟩ := T.fill p hp q hq r hr
  exact ⟨i, ⟨b,c,a⟩, fun j h => hu j ⟨h.2.2,h.1,h.2.1⟩⟩

private lemma area_rotate (X Y Z : Axis) : halfArea X Y Z = halfArea Y Z X := by
  refine sum_congr rfl fun i _ => ?_
  ring

private lemma lower (T : Tiling n X Y Z) (hn : 6 ≤ n) :
    4 * (n : ℤ)^2 + n + 2 ≤ halfArea X Y Z := by
  by_cases hyz : ∃ i, (Y i).len = n ∧ (Z i).len = n
  · exact slab T hn hyz
  by_cases hxz : ∃ i, (X i).len = n ∧ (Z i).len = n
  · obtain ⟨i, x, z⟩ := hxz
    rw [area_rotate]
    exact slab (rotate T) hn ⟨i,z,x⟩
  by_cases hxy : ∃ i, (X i).len = n ∧ (Y i).len = n
  · rw [area_rotate X Y Z, area_rotate Y Z X]
    exact slab (rotate (rotate T)) hn hxy
  exact no_slab T hn hxy hyz hxz

/- 取厚度为 n-1 的整块，在剩下一层中再留出一根 1 × 1 × n 的长条，
   按 1、2、n-3 切开。构造与列计数的思路参见 Diego Lago Gómez，
   arXiv:2607.15894，Lemmas 5–7。 -/
private def piecesX (n : ℕ) : Axis :=
  ![⟨1,n⟩, ⟨0,1⟩, ⟨0,1⟩, ⟨0,1⟩, ⟨0,1⟩]

private def piecesY (n : ℕ) : Axis :=
  ![⟨0,n⟩, ⟨1,n⟩, ⟨0,1⟩, ⟨0,1⟩, ⟨0,1⟩]

private def piecesZ (n : ℕ) : Axis :=
  ![⟨0,n⟩, ⟨0,n⟩, ⟨0,1⟩, ⟨1,3⟩, ⟨3,n⟩]

private lemma construction (hn : 6 ≤ n) : Tiling n (piecesX n) (piecesY n) (piecesZ n) := by
  constructor
  · intro i
    fin_cases i <;> simp [piecesX, Span.valid] <;> omega
  · intro i
    fin_cases i <;> simp [piecesY, Span.valid] <;> omega
  · intro i
    fin_cases i <;> simp [piecesZ, Span.valid] <;> omega
  intro p hp q hq r hr
  refine ⟨if 0 < p then 0 else if 0 < q then 1 else if r < 1 then 2 else
    if r < 3 then 3 else 4, ?_, ?_⟩
  · split_ifs <;> simp [piecesX, piecesY, piecesZ, Span.contains] <;> omega
  · intro i hi
    fin_cases i <;> simp [piecesX, piecesY, piecesZ, Span.contains] at hi ⊢ <;>
      split_ifs <;> first | rfl | omega

private lemma different (hn : 6 ≤ n) :
    Function.Injective (shape (piecesX n) (piecesY n) (piecesZ n)) := by
  intro i j e
  have h := congrArg Multiset.sum e
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | simp [shape, piecesX, piecesY, piecesZ, Span.len] at h <;> omega

private lemma cost (n : ℕ) :
    halfArea (piecesX n) (piecesY n) (piecesZ n) = 4 * (n : ℤ)^2 + n + 2 := by
  simp [halfArea, Fin.sum_univ_succ, piecesX, piecesY, piecesZ, Span.len]
  ring

private lemma optimum (hn : 6 ≤ n) :
    IsLeast {s : ℤ | attainable n s} (2 * (spiral ((n : ℤ) + 1) + 1)) := by
  have eq : spiral ((n : ℤ) + 1) + 1 = 4 * (n : ℤ)^2 + n + 2 := by
    unfold spiral
    ring
  rw [eq]
  constructor
  · exact ⟨_, _, _, construction hn, different hn, by rw [cost]⟩
  · rintro s ⟨X, Y, Z, T, _, rfl⟩
    exact mul_le_mul_of_nonneg_left (lower T hn) (by decide)

end CuboidBound

theorem OMA.solution : type_of% @OMA.S_oeis_a393104_c2.main := by
  intro n hn
  exact CuboidBound.optimum hn
