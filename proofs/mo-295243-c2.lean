import OMAStatements.S_mo_295243_c2

/-!
# 同构类计数的抽样证明和数值记录

Gordon Royle 的问题见 https://mathoverflow.net/questions/295243 。
Brendan McKay 在回答中建议用自同构群的阶校正标号抽样。
这里直接均匀抽取带一个保色自同构标记的矩阵。对每个保色同构类，
标记总数都是 (20!)²。按遗忘颜色的纤维大小加权即可估计普通图的类数。
命中时，两种着色恰好来自原矩阵和转置，二者可能保色同构。

下文证明各类的标记数、Burnside 公式、逐样本评分规则以及覆盖率。
若保色同构类总数为 m，单次评分为 w，则 m w 的期望是目标类数，
方差至多为 m²/4。n 次独立抽样的均值误差达到 10¹⁰ 的概率至多
m²/(4 n 10²⁰)。取 n = ⌊m²/(2·10¹⁹)⌋ + 1 即得所述保证。

## 实验输入及计算方法

以下动态规划和伪随机抽样在 Lean 外运行。定理对实验汇总值核算点估计和
整数区间。核验的覆盖率适用于独立均匀抽样，不把一次运行作为确定性上下界。

对 20 的每对整数分拆，分别作为行、列置换的循环型。每型的置换数是
20! / ∏ᵢ (i^mᵢ mᵢ!)，其中 mᵢ 是长度 i 的循环数。固定这对置换后，
依次处理行循环，状态记录剩余行循环和各列循环的长度、剩余度数。
行循环长度为 a，列循环长度为 b，令 g = gcd(a,b)。该块有 g 条格点轨道，
取 t 条有 binom(g,t) 种方式，每行占 t b/g，每列占 t a/g。枚举各列
循环的 t，要求每行合计 3 且列余量非负。分支权是各块选择数之积乘
后继状态的完成数。行耗尽时仅列余量全零贡献 1。等长等余量的列循环
合并时要计入多项式系数。

将固定矩阵数乘两种置换数并求和，得
88111908404224373668111788499618629471436800000000。
除以 (20!)² 得 m = 14886252250208。按上述总和的各项权重选循环型，
按完成数抽取固定矩阵。共轭只重标行列，故每对循环型可使用固定代表。
用模 65537 消元判定是否命中，Hadamard 界 3¹⁰ = 59049 排除模混淆。
对命中项用完整回溯搜索交换两侧的自同构。

使用 mt19937_64，种子 13393835564353065505，整数抽样使用拒绝法。
11080026 次中命中 975718 次，其中 20 次与转置保色同构，故总权重为
(975718 + 20)/2。估计约 655462450996，95% 置信区间为
[645462450996, 665462450995]。
-/

open OMA.S_mo_295243_c2 Finset

namespace GraphEstimate

/- 每个非空纤维恰好贡献 1。这里不需要假设连通性或自同构群平凡。 -/
private lemma fibre_sum {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
    (s : Finset α) (f : α → β) :
    (∑ a : α, if a ∈ s then 1 / ((s.filter fun b => f b = f a).card : ℚ) else 0)
      = ((s.image f).card : ℚ) := by
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  have maps : ∀ a ∈ s, f a ∈ s.image f := fun a ha => mem_image_of_mem f ha
  rw [← sum_fiberwise_of_maps_to maps]
  calc
    _ = ∑ _y ∈ s.image f, (1 : ℚ) := by
      refine sum_congr rfl ?_
      intro y hy
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
      have hp : 0 < (s.filter fun b => f b = f a).card :=
        card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, rfl⟩⟩
      have hn : ((s.filter fun b => f b = f a).card : ℚ) ≠ 0 := by positivity
      calc
        _ = ∑ _b ∈ s.filter (fun b => f b = f a),
            1 / ((s.filter fun b => f b = f a).card : ℚ) := by
          refine sum_congr rfl ?_
          intro b hb
          rw [(mem_filter.mp hb).2]
        _ = 1 := by rw [sum_const, nsmul_eq_mul, mul_one_div, div_self hn]
    _ = _ := by simp

open Classical in
private lemma total_weight : (∑ c : Coloured, weight c) = (graphCount : ℚ) := by
  classical
  unfold weight
  rw [fibre_sum hits forgetColour]
  unfold hits graphCount
  rw [image_image]
  rfl

private lemma fibre_bound {α β : Type} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (f : α → β) (a : α) :
    (if a ∈ s then 1 / ((s.filter fun b => f b = f a).card : ℚ) else 0)
      ∈ Set.Icc (0 : ℚ) 1 := by
  split
  · rename_i ha
    have hp : 0 < (s.filter fun b => f b = f a).card :=
      card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, rfl⟩⟩
    have h1 : (1 : ℚ) ≤ (s.filter fun b => f b = f a).card := by
      exact_mod_cast Nat.succ_le_of_lt hp
    exact ⟨by positivity, (one_div_le_one_div_of_le zero_lt_one h1).trans (by norm_num)⟩
  · exact ⟨le_rfl, zero_le_one⟩

private lemma weight_bounds (c : Coloured) : weight c ∈ Set.Icc (0 : ℚ) 1 := by
  classical
  exact fibre_bound hits forgetColour c

open Classical in
private lemma samples_exist : 0 < Fintype.card Sample := by
  let s : Finset Side := {0, 1, 2}
  let f : Side → ℤ := fun j => if j ∈ s then 1 else 0
  have h : ∑ j, f j = 3 := by
    unfold f
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    simp [s]
  let A : Matrix Side Side Bool := Matrix.of fun i j => decide (i + j ∈ s)
  have regular : (∀ i, ∑ j, biadj A i j = 3) ∧ (∀ j, ∑ i, biadj A i j = 3) := by
    constructor
    · intro i
      simpa [A, biadj, f] using (Equiv.sum_comp (Equiv.addLeft i) f).trans h
    · intro j
      simpa [A, biadj, f] using (Equiv.sum_comp (Equiv.addRight j) f).trans h
  exact Fintype.card_pos_iff.mpr ⟨fun _ => Quotient.mk colourIso ⟨A, regular⟩⟩

/- 直接在有限笛卡尔积上求和。拆出第一个坐标后交叉项为零。 -/
private lemma second_moment {α : Type} [Fintype α] (g : α → ℚ)
    (hg : ∑ a, g a = 0) (V : ℚ)
    (hv : ∑ a, (g a)^2 ≤ (Fintype.card α : ℚ) * V) (n : ℕ) :
    (∑ x : Fin n → α, (∑ i, g (x i)) ^ 2) ≤
      (Fintype.card (Fin n → α) : ℚ) * n * V := by
  have shift (z : ℚ) :
      (∑ a, (g a + z)^2) ≤ (Fintype.card α : ℚ) * (V + z^2) := by
    simp_rw [add_sq]
    rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, hg,
        sum_const, card_univ, nsmul_eq_mul]
    linarith
  induction n with
  | zero => simp
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => α)
    rw [← e.sum_comp, Fintype.sum_prod_type_right]
    calc
      _ ≤ ∑ x : Fin n → α, (Fintype.card α : ℚ) * (V + (∑ i, g (x i))^2) := by
        refine sum_le_sum fun x _ => ?_
        simp only [Fin.sum_univ_succ, e, Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero,
          Fin.cons_succ]
        exact shift _
      _ ≤ (Fintype.card α : ℚ) *
          (Fintype.card (Fin n → α) * V + Fintype.card (Fin n → α) * (n : ℚ) * V) := by
        rw [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_left (add_le_add_right ih _) (by positivity)
      _ = _ := by
        rw [← Fintype.card_congr e, Fintype.card_prod]
        push_cast
        ring

private lemma variance_bound {α : Type} [Fintype α] (f : α → ℚ)
    (hf : ∀ a, f a ∈ Set.Icc (0 : ℚ) 1) (t : ℚ) (ht : ∑ a, f a = t) :
    (∑ a, ((Fintype.card α : ℚ) * f a - t)^2) ≤
      (Fintype.card α : ℚ) * ((Fintype.card α : ℚ)^2 / 4) := by
  let m : ℚ := Fintype.card α
  calc
    _ ≤ ∑ a, ((m^2 - 2*m*t) * f a + t^2) := by
      refine sum_le_sum fun a _ => ?_
      have h := mul_nonneg (sq_nonneg m) (mul_nonneg (hf a).1 (sub_nonneg.mpr (hf a).2))
      change (m * f a - t)^2 ≤ _
      nlinarith only [h]
    _ = (m^2 - 2*m*t) * t + m * t^2 := by
      rw [sum_add_distrib, ← mul_sum, ht, sum_const, card_univ, nsmul_eq_mul]
    _ ≤ m * (m^2 / 4) := by
      have hm : 0 ≤ m := by unfold m; positivity
      nlinarith only [mul_nonneg hm (sq_nonneg (m/2 - t))]

/- 失败集合上的误差平方至少为阈值平方，结合二阶矩即得计数界。 -/
private lemma confidence {α : Type} [Fintype α] (f : α → ℚ)
    (hf : ∀ a, f a ∈ Set.Icc (0 : ℚ) 1) (t : ℚ) (ht : ∑ a, f a = t)
    (bad : Finset (Fin (draws (Fintype.card α)) → α))
    (hb : ∀ x ∈ bad, 10000000000 ≤ |estimate (Fintype.card α) (∑ i, f (x i)) - t|) :
    20 * bad.card ≤ Fintype.card (Fin (draws (Fintype.card α)) → α) := by
  let m := Fintype.card α
  let n := draws m
  let g (a : α) := (m : ℚ) * f a - t
  have hg : ∑ a, g a = 0 := by
    unfold g
    rw [sum_sub_distrib, ← mul_sum, ht, sum_const, nsmul_eq_mul, card_univ]
    exact sub_self _
  have hv := second_moment g hg ((m : ℚ)^2/4) (variance_bound f hf t ht) n
  have hn : (0 : ℚ) < n := by
    exact_mod_cast (Nat.succ_pos _ : 0 < n)
  have hm : (m : ℚ)^2 ≤ 20000000000000000000 * (n : ℚ) := by
    exact_mod_cast (Nat.lt_mul_div_succ (m^2) (by decide : 0 < 20000000000000000000)).le
  let R := ((n : ℚ) * 10000000000)^2
  have hl : (bad.card : ℚ) * R ≤ ∑ x : Fin n → α, (∑ i, g (x i))^2 := by
    calc
      _ = ∑ _x ∈ bad, R := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ bad, (∑ i, g (x i))^2 := by
        refine sum_le_sum fun x hx => ?_
        have hid : (∑ i, g (x i)) =
            (n : ℚ) * (estimate m (∑ i, f (x i)) - t) := by
          unfold g
          rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          change (m : ℚ) * (∑ i, f (x i)) - n * t =
            (n : ℚ) * (m * (∑ i, f (x i)) / (n : ℚ) - t)
          field_simp
        rw [hid, mul_pow]
        unfold R
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        exact (pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 10000000000) (hb x hx) 2).trans_eq
          (sq_abs _)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  let k := Fintype.card (Fin n → α)
  have hu : 20 * ((k : ℚ) * n * ((m : ℚ)^2 / 4)) ≤ (k : ℚ) * R := by
    unfold R
    have hx := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (k : ℚ) * n)
    linarith only [hx]
  have hr : 0 < R := by unfold R; positivity
  have h : (20 : ℚ) * bad.card ≤ (k : ℚ) := by
    apply le_of_mul_le_mul_right _ hr
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hl.trans hv) (by norm_num : (0 : ℚ) ≤ 20)).trans hu
  exact_mod_cast h

private lemma risk {α : Type} [Fintype α] (f : α → ℚ)
    (hf : ∀ a, f a ∈ Set.Icc (0 : ℚ) 1) (t : ℕ) (ht : ∑ a, f a = (t : ℚ)) :
    coverage f t := by
  classical
  unfold coverage
  dsimp only
  apply confidence f hf t ht
  exact fun _ hx => le_of_not_gt ((mem_filter.mp hx).2)

/- 给定源矩阵和一对行列置换，目标矩阵存在且唯一。 -/
private lemma unique_target (g : Labels) (A : Cubic) : ∃! B, carries g A B := by
  let B : Matrix Side Side Bool := Matrix.of fun i j => A.val (g.1.symm i) (g.2.symm j)
  have hB : (∀ i, ∑ j, biadj B i j = 3) ∧ (∀ j, ∑ i, biadj B i j = 3) := by
    constructor
    · intro i
      exact (Equiv.sum_comp g.2.symm (fun j => biadj A.val (g.1.symm i) j)).trans
        (A.property.1 _)
    · intro j
      exact (Equiv.sum_comp g.1.symm (fun i => biadj A.val i (g.2.symm j))).trans
        (A.property.2 _)
  refine ⟨⟨B, hB⟩, ?_, ?_⟩
  · intro i j
    simp [B]
  · intro C hC
    apply Subtype.ext
    ext i j
    simpa [B] using (hC (g.1.symm i) (g.2.symm j)).symm

/- 固定一个从 A 到 B 的同构，与它复合把 B 的自同构变成所有从 A 到 B 的同构。 -/
private lemma translates (A B : Cubic) (p : Labels) (hp : carries p A B) (g : Labels) :
    carries g B B ↔ carries (g * p) A B := by
  constructor
  · intro h i j
    exact (hp i j).trans (h _ _)
  · intro h i j
    obtain ⟨u, rfl⟩ := p.1.surjective i
    obtain ⟨v, rfl⟩ := p.2.surjective j
    exact (hp u v).symm.trans (h u v)

open Classical in
private lemma uniform_marks (c : Coloured) : marks c = (Nat.factorial 20)^2 := by
  obtain ⟨A, rfl⟩ := Quotient.exists_rep c
  unfold marks countMarks fixes
  simp only [card_filter]
  rw [sum_comm]
  calc
    _ = ∑ B : Cubic, ∑ g : Labels, if carries g A B then 1 else 0 := by
      refine sum_congr rfl fun B _ => ?_
      by_cases h : Quotient.mk colourIso B = Quotient.mk colourIso A
      · obtain ⟨p, q, hp⟩ := Quotient.exact h.symm
        refine Fintype.sum_equiv (Equiv.mulRight (p, q) : Equiv.Perm Labels) _ _ ?_
        intro g
        have he := translates A B (p, q) hp g
        change (if _ ∧ carries g B B then 1 else 0) =
          if carries (g * (p, q)) A B then 1 else 0
        simp only [h, true_and, he]
      · have hnot : ∀ g : Labels, ¬ carries g A B :=
          fun g hg => by
            apply h
            symm
            exact Quotient.sound ⟨g.1, g.2, hg⟩
        simp only [h, false_and, hnot, if_false]
    _ = ∑ _g : Labels, 1 := by
      rw [sum_comm]
      refine sum_congr rfl fun g _ => ?_
      obtain ⟨B, hB, huniq⟩ := unique_target g A
      rw [sum_eq_single_of_mem B (mem_univ _), if_pos hB]
      exact fun C _ hne => if_neg fun hC => hne (huniq C hC)
    _ = _ := by simp [Labels, Side, Fintype.card_perm, pow_two]

open Classical in
private lemma total_fixed {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq β]
    (f : α → β) (P : γ → α → Prop) (k : ℕ)
    (hu : ∀ b, countMarks f P b = k) :
    fixedPointFormula β P k := by
  unfold fixedPointFormula
  calc
    _ = ∑ b : β, countMarks f P b := by
      unfold countFixed countMarks
      rw [sum_comm (s := (univ : Finset β))]
      refine sum_congr rfl fun g _ => ?_
      simp only [card_filter]
      rw [sum_comm (s := (univ : Finset β))]
      refine sum_congr rfl fun a _ => ?_
      by_cases h : P g a <;> simp [h]
    _ = _ := by simp [hu]

private lemma det_invariant (A B : Cubic) (h : Quotient.mk colourIso A = Quotient.mk colourIso B) :
    |(biadj A.val).det| = |(biadj B.val).det| := by
  obtain ⟨p, q, h⟩ := Quotient.exact h
  have hmat : biadj A.val = Matrix.reindex p.symm q.symm (biadj B.val) := by
    ext i j
    simp [biadj, Matrix.reindex_apply, h]
  rw [hmat, Matrix.det_reindex, abs_mul]
  have hu (u : ℤˣ) : |(u : ℤ)| = 1 := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  rw [Int.cast_id, hu, one_mul]

private lemma class_test {α β : Type} [Fintype α] [DecidableEq β]
    (f : α → β) (D : α → ℤ) (h : ∀ a b, f a = f b → D a = D b) (a : α) :
    f a ∈ (univ.filter fun b => D b = 3).image f ↔ D a = 3 := by
  constructor
  · intro ha
    obtain ⟨b, hb, he⟩ := mem_image.mp ha
    rw [← h b a he]
    exact (mem_filter.mp hb).2
  · intro ha
    exact mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩, rfl⟩

open Classical in
private lemma hit_test (A : Cubic) :
    Quotient.mk colourIso A ∈ hits ↔ |(biadj A.val).det| = 3 :=
  class_test (Quotient.mk colourIso) (fun B => |(biadj B.val).det|) det_invariant A

/- 若一个沿边不变化的二值函数在黑点上取到两个值，分别将这两组行求和，
就能从行列式中提出两个因子 3。这排除了行列式为 ±3 的不连通图。 -/
private lemma row_groups (A : Cubic) (r c : Side → Bool)
    (he : ∀ i j, A.val i j = true → r i = c j) (b : Bool) :
    (∑ i, (if r i = b then (1 : ℤ) else 0) • biadj A.val i) =
      (3 : ℤ) • (fun j => if c j = b then (1 : ℤ) else 0) := by
  funext j
  rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Eq.trans ?_ (congrArg (fun z : ℤ => z * (if c j = b then (1 : ℤ) else 0))
    (A.property.2 j))
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul]
  cases hx : A.val i j with
  | false => simp [biadj, hx]
  | true => simp [biadj, hx, he i j hx]

private lemma take_three (M : Matrix Side Side ℤ) (u v : Side → ℤ) (i : Side)
    (hi : u i = 1) (hs : ∑ k, u k • M k = (3 : ℤ) • v) :
    M.det = 3 * (M.updateRow i v).det := by
  have h := M.det_updateRow_sum i u
  rw [hs, Matrix.det_updateRow_smul, hi, one_smul] at h
  exact h.symm

private lemma same_side (A : Cubic) (hd : |(biadj A.val).det| = 3) (r c : Side → Bool)
    (he : ∀ i j, A.val i j = true → r i = c j) :
    (∀ i, r i = r 0) ∧ (∀ j, c j = r 0) := by
  let M := biadj A.val
  let u (b : Bool) (i : Side) : ℤ := if r i = b then 1 else 0
  let v (b : Bool) (j : Side) : ℤ := if c j = b then 1 else 0
  have h (b : Bool) : ∑ i, u b i • M i = (3 : ℤ) • v b := row_groups A r c he b
  have hr (i : Side) : r i = r 0 := by
    by_contra hne
    let N := M.updateRow i (v (r i))
    have h1 : M.det = 3 * N.det :=
      take_three M (u (r i)) (v (r i)) i (by simp [u]) (h _)
    have h2 : ∑ k, u (r 0) k • N k = (3 : ℤ) • v (r 0) := by
      rw [← h]
      refine sum_congr rfl fun k _ => ?_
      by_cases hk : k = i
      · simp [hk, u, hne]
      · rw [show N k = M k from Matrix.updateRow_ne hk]
    have h3 := take_three N (u (r 0)) (v (r 0)) 0 (by simp [u]) h2
    change |M.det| = 3 at hd
    rw [h1, h3, abs_mul, abs_mul] at hd
    norm_num at hd
    omega
  refine ⟨hr, fun j => ?_⟩
  by_contra hne
  have hz (i : Side) : A.val i j = false := by
    by_contra h'
    have ht : A.val i j = true := by simpa using h'
    exact hne ((he i j ht).symm.trans (hr i))
  have hj := A.property.2 j
  simp [biadj, hz] at hj

private def leftSide : Vertex → Bool
  | .inl _ => true
  | .inr _ => false

private lemma left_iff (x : Vertex) :
    leftSide x = true ↔ ∃ j : Side, x = Sum.inl j := by cases x <;> simp [leftSide]

private lemma right_iff (x : Vertex) :
    leftSide x = false ↔ ∃ j : Side, x = Sum.inr j := by cases x <;> simp [leftSide]

private lemma lift_perm (e : Side → Vertex) (he : Function.Injective e)
    (p : Equiv.Perm Vertex) (h : ∀ i, ∃ j, p (e i) = e j) :
    ∃ q : Equiv.Perm Side, ∀ i, p (e i) = e (q i) := by
  choose q hq using h
  have hi : Function.Injective q := by
    intro i j hij
    apply he
    apply p.injective
    rw [hq, hq, hij]
  exact ⟨Equiv.ofBijective q ⟨hi, Finite.injective_iff_surjective.mp hi⟩, hq⟩

private lemma preserves (A B : Cubic) (p : Equiv.Perm Vertex)
    (h : ∀ u v, adj A u v ↔ adj B (p u) (p v))
    (hl : ∀ i, leftSide (p (.inl i)) = true) (hr : ∀ j, leftSide (p (.inr j)) = false) :
    Quotient.mk colourIso A = Quotient.mk colourIso B := by
  obtain ⟨f, hf⟩ := lift_perm Sum.inl Sum.inl_injective p (fun i => (left_iff _).mp (hl i))
  obtain ⟨g, hg⟩ := lift_perm Sum.inr Sum.inr_injective p (fun j => (right_iff _).mp (hr j))
  refine Quotient.sound ⟨f, g, ?_⟩
  intro i j
  have hh := h (.inl i) (.inr j)
  rw [hf, hg] at hh
  exact Bool.eq_iff_iff.mpr hh

private lemma dual_adj (A : Cubic) (u v : Vertex) :
    adj (dual A) u v ↔ adj A ((Equiv.sumComm Side Side) u) ((Equiv.sumComm Side Side) v) := by
  cases u <;> cases v <;> rfl

private lemma two_colours (A : Cubic) (hd : |(biadj A.val).det| = 3)
    (b : Coloured) (hb : forgetColour b = Quotient.mk graphIso A) :
    b = Quotient.mk colourIso A ∨ b = Quotient.mk colourIso (dual A) := by
  obtain ⟨B, rfl⟩ := Quotient.exists_rep b
  change Quotient.mk graphIso B = Quotient.mk graphIso A at hb
  obtain ⟨p, hp⟩ := Quotient.exact hb.symm
  let r := fun i : Side => leftSide (p (.inl i))
  let c := fun j : Side => !(leftSide (p (.inr j)))
  have opposite (u v : Vertex) (h : adj B u v) : leftSide u = !(leftSide v) := by
    cases u <;> cases v <;> simp_all only [leftSide, adj, Bool.not_true, Bool.not_false]
  have he : ∀ i j, A.val i j = true → r i = c j :=
    fun i j hij => opposite _ _ ((hp (.inl i) (.inr j)).mp hij)
  obtain ⟨hr, hc⟩ := same_side A hd r c he
  cases h0 : r 0 with
  | true =>
    left
    symm
    apply preserves A B p hp
    · exact fun i => (hr i).trans h0
    · intro j
      simpa [c] using (hc j).trans h0
  | false =>
    right
    symm
    apply preserves (dual A) B ((Equiv.sumComm Side Side).trans p)
    · exact fun u v => (dual_adj A u v).trans (hp _ _)
    · intro i
      change leftSide (p (.inr i)) = true
      simpa [c] using (hc i).trans h0
    · exact fun j => (hr j).trans h0

private lemma pair_score {α β : Type} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (f : α → β) (a d : α) (ha : a ∈ s) (hd : d ∈ s) (he : f d = f a)
    (h : ∀ b, f b = f a → b = a ∨ b = d) :
    1 / ((s.filter fun b => f b = f a).card : ℚ) = if a = d then 1 else 1/2 := by
  have hs : (s.filter fun b => f b = f a) = {a, d} := by
    ext b
    simp only [mem_filter, mem_insert, mem_singleton]
    exact ⟨fun hb => h b hb.2, by rintro (rfl | rfl) <;> simp_all⟩
  rw [hs]
  by_cases had : a = d <;> simp [had]

private lemma by_cases_score {α β : Type} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (f : α → β) (a d : α) (P : Prop) [Decidable P]
    (ha : a ∈ s ↔ P) (hd : d ∈ s ↔ P) (he : f d = f a)
    (h : P → ∀ b, f b = f a → b = a ∨ b = d) :
    (if a ∈ s then 1 / ((s.filter fun b => f b = f a).card : ℚ) else 0) =
     if P then (if a = d then 1 else 1/2) else 0 := by
  by_cases hp : P
  · rw [if_pos (ha.mpr hp), if_pos hp]
    exact pair_score s f a d (ha.mpr hp) (hd.mpr hp) he (h hp)
  · rw [if_neg (mt ha.mp hp), if_neg hp]

open Classical in
private lemma score_eq (A : Cubic) : weight (Quotient.mk colourIso A) = score A := by
  have he : Quotient.mk graphIso (dual A) = Quotient.mk graphIso A :=
    Quotient.sound ⟨Equiv.sumComm Side Side, dual_adj A⟩
  have ht : |(biadj (dual A).val).det| = |(biadj A.val).det| :=
    congrArg abs (Matrix.det_transpose (biadj A.val))
  exact by_cases_score hits forgetColour (Quotient.mk colourIso A)
    (Quotient.mk colourIso (dual A)) (|(biadj A.val).det| = 3)
    (hit_test A) ((hit_test (dual A)).trans (by rw [ht])) he (two_colours A)

private lemma numerical :
    countInterval 14886252250208 ((975718 + 20) / 2) = Set.Icc 645462450996 665462450995 := by
  ext k
  change |estimate 14886252250208 ((975718 + 20) / 2) - (k : ℚ)| < 10000000000 ↔
    645462450996 ≤ k ∧ k ≤ 665462450995
  norm_num [estimate, draws, abs_lt]
  constructor
  · intro h
    have h1 : (645462450995 : ℚ) < k := by linarith
    have h2 : (k : ℚ) < 665462450996 := by linarith
    have h3 : 645462450995 < k := by exact_mod_cast h1
    have h4 : k < 665462450996 := by exact_mod_cast h2
    omega
  · rintro ⟨h1, h2⟩
    have h3 : (645462450996 : ℚ) ≤ k := by exact_mod_cast h1
    have h4 : (k : ℚ) ≤ 665462450995 := by exact_mod_cast h2
    constructor <;> linarith

end GraphEstimate

open GraphEstimate

theorem OMA.solution : type_of% @OMA.S_mo_295243_c2.main := by
  classical
  refine ⟨samples_exist, uniform_marks,
    total_fixed (Quotient.mk colourIso) fixes _ uniform_marks, hit_test, score_eq, total_weight,
    risk weight weight_bounds graphCount total_weight, ?_, ?_, numerical⟩
  · norm_num [draws]
  · norm_num [estimate, draws, abs_lt]
