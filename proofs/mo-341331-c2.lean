import OMAStatements.S_mo_341331_c2

open Finset MvPolynomial Filter
open OMA.S_mo_341331_c2

namespace GridCount

variable {d n Δ : ℕ}

private abbrev Pt (d : ℕ) := Fin d → ℝ
private abbrev Poly (d : ℕ) := MvPolynomial (Fin d) ℝ

/- 在有限点集上用多项式插值。每一对不同的点都能由某个坐标分开。 -/
private lemma interpolate (T : Finset (Pt d)) (g : T → ℝ) :
    ∃ r : Poly d, (fun x : T => eval x.val r) = g := by
  classical
  have sep (x y : T) : ∃ r : Poly d, eval x.val r = 1 ∧ (y ≠ x → eval y.val r = 0) := by
    by_cases h : y = x
    · exact ⟨1, map_one _, fun h' => (h' h).elim⟩
    have hne : x.val ≠ y.val := fun e => h (Subtype.ext e.symm)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    refine ⟨(X i - C (y.val i)) * C ((x.val i - y.val i)⁻¹), ?_, ?_⟩
    · simp [sub_ne_zero.mpr hi]
    · simp
  choose r hr hz using sep
  refine ⟨∑ x : T, C (g x) * ∏ y : T, r x y, ?_⟩
  funext z
  simp only [map_sum, map_mul, eval_C, map_prod]
  rw [sum_eq_single z]
  · simp [hr]
  · intro x _ hx
    rw [prod_eq_zero (mem_univ z) (hz x z (Ne.symm hx)), mul_zero]
  · simp

/- 若每个坐标的 M 次幂都可用总次数小于 M 的多项式代替，
   逐次降次可知所有函数都由各坐标指数小于 M 的单项式张成。 -/
private lemma count_solutions (T : Finset (Pt d)) (M : ℕ) (q : Fin d → Poly d)
    (hdeg : ∀ i, (q i).totalDegree < M)
    (heq : ∀ x ∈ T, ∀ i, x i ^ M = eval x (q i)) :
    T.card ≤ M ^ d := by
  classical
  let b : (Fin d → Fin M) → (T → ℝ) := fun e x => ∏ i, x.val i ^ (e i).val
  let V := Submodule.span ℝ (Set.range b)
  have red (k : ℕ) (r : Poly d) (hr : r.totalDegree ≤ k) :
      (fun x : T => eval x.val r) ∈ V := by
    induction k using Nat.strong_induction_on generalizing r with
    | h k ih =>
      have exp : (fun x : T => eval x.val r) =
          ∑ m ∈ r.support, (fun x : T => eval x.val (monomial m (coeff m r))) := by
        funext x
        rw [Finset.sum_apply, ← map_sum, support_sum_monomial_coeff]
      rw [exp]
      apply V.sum_mem
      intro m hm
      by_cases small : ∀ i, m i < M
      · let e : Fin d → Fin M := fun i => ⟨m i, small i⟩
        have hb : b e ∈ V := Submodule.subset_span (Set.mem_range_self e)
        convert V.smul_mem (coeff m r) hb using 1
        funext x
        simp only [eval_monomial, Pi.smul_apply, smul_eq_mul]
        rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
      push Not at small
      obtain ⟨i, hi⟩ := small
      let u := m - Finsupp.single i M
      have hu : u + Finsupp.single i M = m :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)
      have hk := (le_totalDegree hm).trans hr
      rw [← hu, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index (by rfl)] at hk
      let a := monomial u (coeff m r)
      have hlt : (a * q i).totalDegree < k :=
        (totalDegree_mul _ _).trans_lt
          ((Nat.add_lt_add_of_le_of_lt (totalDegree_monomial_le u (coeff m r))
            (hdeg i)).trans_le hk)
      have factor : monomial m (coeff m r) = a * X i ^ M := by
        simp only [a, X_pow_eq_monomial, monomial_mul, mul_one, hu]
      have same : (fun x : T => eval x.val (monomial m (coeff m r))) =
          (fun x : T => eval x.val (a * q i)) := by
        funext x
        rw [factor, map_mul, map_pow, eval_X, heq _ x.property i, map_mul]
      rw [same]
      exact ih _ hlt _ le_rfl
  have htop : Submodule.span ℝ (Set.range b) = ⊤ := by
    apply top_unique
    intro g _
    obtain ⟨r, hr⟩ := interpolate T g
    rw [← hr]
    exact red _ r le_rfl
  simpa [Module.finrank_pi, Fintype.card_fun] using finrank_le_of_span_eq_top htop

/- 在方程中逐个加入可选的端点 a，即将左边与右边之差乘以 Xᵢ - a。 -/
private lemma add_grid (i : Fin d) (q : Poly d) {m : ℕ} (hq : q.totalDegree < m)
    (S : Finset ℝ) : ∃ r : Poly d, r.totalDegree < S.card + m ∧
      ∀ x : Pt d, x i ∈ S ∨ x i ^ m = eval x q → x i ^ (S.card + m) = eval x r := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨q, by simpa, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨r, hr, he⟩ := ih
    rw [card_insert_of_notMem ha, Nat.add_right_comm]
    let k := S.card + m
    refine ⟨X i * r + C a * (X i ^ k - r), ?_, ?_⟩
    · apply (totalDegree_add _ _).trans_lt
      apply max_lt
      · apply (totalDegree_mul _ _).trans_lt
        rw [totalDegree_X]
        omega
      · apply (totalDegree_mul _ _).trans_lt
        rw [totalDegree_C, zero_add]
        apply (totalDegree_sub _ _).trans_lt
        rw [totalDegree_X_pow]
        change max k r.totalDegree < k + 1
        omega
    · intro x hx
      change x i ^ (k + 1) = _
      rw [map_add, map_mul, map_mul, map_sub, map_pow, eval_C, eval_X, pow_succ]
      by_cases h : x i = a
      · rw [h]
        ring
      · have hh : x i ^ k = eval x r := he x (by simpa [h] using hx)
        rw [hh]
        ring

/- 偏导数的形式计算与沿坐标直线的实导数一致。 -/
private lemma coord_deriv (p : Poly d) (x : Pt d) (i : Fin d) :
    HasDerivAt (fun t : ℝ => eval (Function.update x i t) p)
      (eval x (pderiv i p)) (x i) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa [pderiv_C] using (hasDerivAt_const (x i) a)
  | add p q hp hq =>
    simpa only [map_add] using! hp.add hq
  | mul_X p j hp =>
    have hj : HasDerivAt (fun t : ℝ => Function.update x i t j)
        (eval x (pderiv i (X j : Poly d))) (x i) := by
      by_cases h : j = i
      · subst j
        simpa using hasDerivAt_id' (x i)
      · simpa [Function.update_of_ne h, pderiv_X_of_ne h] using
          (hasDerivAt_const (x i) (x j))
    simpa only [pderiv_mul, map_mul, map_add, eval_X, Function.update_eq_self, Pi.mul_apply]
      using! hp.mul hj

private lemma deriv_degree {p : Poly d} {m : ℕ} (hm : 0 < m) (hp : p.totalDegree ≤ m)
    (i : Fin d) : (pderiv i p).totalDegree < m := by
  apply lt_of_le_of_lt _ (Nat.sub_lt hm (by decide : 0 < 1))
  refine Finset.sup_le ?_
  intro u hu
  rw [mem_support_iff, coeff_pderiv] at hu
  have hu' : u + Finsupp.single i 1 ∈ p.support :=
    mem_support_iff.mpr (left_ne_zero_of_mul hu)
  have h := (le_totalDegree hu').trans hp
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index (by rfl)] at h
  exact Nat.le_sub_of_add_le h

private noncomputable def perturb (d m : ℕ) : Poly d :=
  C (((m + 1 : ℕ) : ℝ)⁻¹) * ∑ j : Fin d, X j ^ (m + 1)

private lemma perturb_deriv (m : ℕ) (x : Pt d) (i : Fin d) :
    eval x (pderiv i (perturb d m)) = x i ^ m := by
  rw [perturb, pderiv_C_mul, map_sum, Finset.sum_eq_single i]
  · rw [pderiv_pow, pderiv_X_self, mul_one, Nat.add_sub_cancel, map_mul, map_mul,
      map_pow, eval_C, eval_X, map_natCast, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  · intro j _ hj
    rw [pderiv_pow, pderiv_X_of_ne hj, mul_zero]
  · simp

private lemma interior_min {f : Fin d → Fin n} {x : Pt d} (hx : x ∈ cube f)
    (p : Poly d) (hmin : IsMinOn (fun y => eval y p) (cube f) x) (i : Fin d)
    (hl : x i ≠ corner f i) (hu : x i ≠ corner f i + 1) :
    eval x (pderiv i p) = 0 := by
  have hl' : corner f i < x i := lt_of_le_of_ne (hx.1 i) (Ne.symm hl)
  have hu' : x i < corner f i + 1 := lt_of_le_of_ne (hx.2 i) hu
  have hlocal : IsLocalMin (fun t : ℝ => eval (Function.update x i t) p) (x i) := by
    filter_upwards [Ioo_mem_nhds hl' hu'] with t ht
    simp only [Function.update_eq_self]
    apply hmin
    constructor
    · intro j
      by_cases hj : j = i
      · subst j
        rw [Function.update_self]
        exact ht.1.le
      · rw [Function.update_of_ne hj]
        exact hx.1 j
    · intro j
      by_cases hj : j = i
      · subst j
        rw [Function.update_self]
        exact ht.2.le
      · rw [Function.update_of_ne hj]
        exact hx.2 j
  exact hlocal.hasDerivAt_eq_zero (coord_deriv p x i)

private noncomputable def levels (n : ℕ) : Finset ℝ :=
  (range (n + 1)).image (fun k : ℕ => (k : ℝ) + 1)

private lemma levels_card (n : ℕ) : (levels n).card = n + 1 := by
  rw [levels, card_image_of_injective, card_range]
  intro a b h
  exact Nat.cast_injective (add_right_cancel h : (a : ℝ) = b)

private lemma critical {m : ℕ} {f : Fin d → Fin n} {x : Pt d} (hx : x ∈ cube f)
    (r : Poly d) (hmin : IsMinOn (fun y => eval y (r + perturb d m)) (cube f) x)
    (i : Fin d) : x i ∈ levels n ∨ x i ^ m = eval x (-(pderiv i r)) := by
  by_cases hl : x i = corner f i
  · exact Or.inl (mem_image.mpr ⟨(f i).val, mem_range.mpr
      ((f i).isLt.trans (Nat.lt_succ_self n)), hl.symm⟩)
  by_cases hu : x i = corner f i + 1
  · left
    refine mem_image.mpr ⟨(f i).val + 1, mem_range.mpr (Nat.succ_lt_succ (f i).isLt), ?_⟩
    simp [hu, corner]
  right
  have h := interior_min hx _ hmin i hl hu
  rw [map_add, map_add, perturb_deriv] at h
  rw [map_neg]
  exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans h)

/- 网格中使 p 非零的顶点可以全部排除在极小点之外。
   命中的立方体和顶点都只有有限个，因此同一个 A 足够。 -/
private lemma choose_scale (p : Poly d) (n : ℕ) (b : Poly d)
    (W : Finset (Pt d)) (hw : ∀ v ∈ W, eval v p ≠ 0) :
    ∃ A : ℝ, ∀ f ∈ hits p n, ∀ v ∈ W,
      ∃ y ∈ cube f, eval y (C A * p ^ 2 + b) < eval v (C A * p ^ 2 + b) := by
  classical
  suffices ∀ᶠ A : ℝ in atTop, ∀ f ∈ hits p n, ∀ v ∈ W,
      ∃ y ∈ cube f, eval y (C A * p ^ 2 + b) < eval v (C A * p ^ 2 + b) from this.exists
  rw [eventually_all_finset]
  intro f hf
  obtain ⟨y, hy, hz⟩ := (mem_filter.mp hf).2
  rw [eventually_all_finset]
  intro v hv
  have hpos := sq_pos_of_ne_zero (hw v hv)
  filter_upwards [eventually_gt_atTop ((eval y b - eval v b) / eval v p ^ 2)] with A hA
  refine ⟨y, hy, ?_⟩
  simp only [map_add, map_mul, map_pow, eval_C, hz, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, zero_add]
  exact sub_lt_iff_lt_add.mp ((div_lt_iff₀ hpos).mp hA)

/- 闭立方体的相交重数至多为 2^d。固定各坐标的奇偶性后，
   两个不同的立方体不能包含同一点。 -/
private lemma multiplicity (H : Finset (Fin d → Fin n)) (y : H → Pt d)
    (hy : ∀ f, y f ∈ cube f.val) :
    H.card ≤ 2 ^ d * (univ.image y).card := by
  classical
  let T := univ.image y
  let enc : H → (Fin d → Fin 2) × T := fun f =>
    (fun i => ⟨(f.val i).val % 2, Nat.mod_lt _ (by decide)⟩,
      ⟨y f, mem_image_of_mem y (mem_univ f)⟩)
  have hi : Function.Injective enc := by
    intro f g e
    have he : y f = y g := congrArg (fun z : (Fin d → Fin 2) × T => z.2.val) e
    apply Subtype.ext
    funext i
    apply Fin.ext
    have hmod : (f.val i).val % 2 = (g.val i).val % 2 :=
      congrArg (fun z : (Fin d → Fin 2) × T => (z.1 i).val) e
    have hf := hy f
    rw [he] at hf
    have hfg := (hf.1 i).trans ((hy g).2 i)
    have hgf := ((hy g).1 i).trans (hf.2 i)
    simp only [corner] at hfg hgf
    norm_cast at hfg hgf
    omega
  have hc := Fintype.card_le_of_injective enc hi
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_coe, Fintype.card_coe] at hc
  exact hc

private lemma grid_zeros (hd : 0 < d) {p : Poly d} (hp : p ≠ 0)
    (hdeg : p.totalDegree ≤ Δ) (n : ℕ) :
    ((Fintype.piFinset fun _ : Fin d => levels n).filter (fun v => eval v p = 0)).card ≤
      Δ * (n + 1) ^ (d - 1) := by
  classical
  let S := levels n
  have hs : 0 < S.card := by simp [S, levels_card]
  have z := schwartz_zippel_totalDegree hp S
  have hs' : (0 : ℚ≥0) < S.card := by exact_mod_cast hs
  rw [div_le_div_iff₀ (pow_pos hs' _) hs'] at z
  have hz : ((Fintype.piFinset fun _ : Fin d => S).filter
      (fun v => eval v p = 0)).card * S.card ≤ p.totalDegree * S.card ^ d := by
    exact_mod_cast z
  have hpow : S.card ^ d = S.card ^ (d - 1) * S.card := by
    rw [← pow_succ, Nat.sub_add_cancel hd]
  rw [hpow, ← mul_assoc] at hz
  have hh := (Nat.le_of_mul_le_mul_right hz hs).trans
    (Nat.mul_le_mul_right (S.card ^ (d - 1)) hdeg)
  simpa only [S, levels_card] using hh


private lemma count_with_vertices (S : Finset ℝ) (T W : Finset (Pt d))
    (hdis : Disjoint T W) (hw : ∀ x ∈ W, ∀ i, x i ∈ S)
    {m : ℕ} (hm : 0 < m) (r : Poly d) (hr : r.totalDegree ≤ m)
    (ht : ∀ x ∈ T, ∀ i, x i ∈ S ∨ x i ^ m = eval x (-(pderiv i r))) :
    T.card + W.card ≤ (S.card + m) ^ d := by
  classical
  have hq (i : Fin d) : (-(pderiv i r)).totalDegree < m := by
    rw [totalDegree_neg]
    exact deriv_degree hm hr i
  choose q hdeg heq using fun i => add_grid i _ (hq i) S
  rw [← card_union_of_disjoint hdis]
  apply count_solutions _ _ q hdeg
  intro x hx i
  apply heq i
  rcases mem_union.mp hx with h|h
  · exact ht x h i
  · exact Or.inl (hw x h i)

/- 对每个命中的立方体选取同一微扰多项式的极小点。加入非零顶点一起计数后，
   减去它们的数目，消去上界中次数为 d 的 n 项。 -/
private lemma upper (hd : 0 < d) {p : Poly d} (hp : p ≠ 0)
    (hdeg : p.totalDegree ≤ Δ) (n : ℕ) :
    (hits p n).card ≤ min (n ^ d)
      (2 ^ d * (((n + 1 + 2 * Δ) ^ d - (n + 1) ^ d) + Δ * (n + 1) ^ (d - 1))) := by
  classical
  apply le_min
  · simpa [Fintype.card_fun] using card_le_univ (hits p n)
  by_cases hΔ : Δ = 0
  · have hc := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero (hΔ ▸ hdeg))
    have hn : coeff 0 p ≠ 0 := by
      intro e
      apply hp
      rw [hc, e, map_zero]
    have hempty : hits p n = ∅ := by
      apply eq_empty_of_forall_notMem
      intro f hf
      obtain ⟨x, _, hx⟩ := (mem_filter.mp hf).2
      rw [hc, eval_C] at hx
      exact hn hx
    simp [hempty]
  let m := 2 * Δ
  have hm : 0 < m := Nat.mul_pos (by decide) (Nat.pos_of_ne_zero hΔ)
  let V := Fintype.piFinset fun _ : Fin d => levels n
  let W := V.filter (fun v => ¬eval v p = 0)
  have hw : ∀ v ∈ W, eval v p ≠ 0 := fun _ hv => (mem_filter.mp hv).2
  obtain ⟨A, ha⟩ := choose_scale p n (perturb d m) W hw
  let r := C A * p ^ 2
  have hr : r.totalDegree ≤ m := by
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, zero_add]
    exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 hdeg)
  let P := r + perturb d m
  have mins (f : hits p n) : ∃ x ∈ cube f.val, IsMinOn (fun y => eval y P) (cube f.val) x := by
    have hne : (cube f.val).Nonempty := by
      obtain ⟨z, hz, _⟩ := (mem_filter.mp f.property).2
      exact ⟨z, hz⟩
    exact isCompact_Icc.exists_isMinOn hne P.continuous_eval.continuousOn
  choose y hy hmin using mins
  let T := univ.image y
  have hdis : Disjoint T W := by
    rw [Finset.disjoint_left]
    intro x hx hw'
    obtain ⟨f, _, rfl⟩ := mem_image.mp hx
    obtain ⟨z, hz, hlt⟩ := ha f.val f.property _ hw'
    exact (not_lt_of_ge (hmin f hz)) hlt
  have count : T.card + W.card ≤ ((levels n).card + m) ^ d := by
    apply count_with_vertices _ _ _ hdis _ hm r hr
    · intro x hx i
      obtain ⟨f, _, rfl⟩ := mem_image.mp hx
      exact critical (hy f) r (hmin f) i
    · intro v hv
      exact Fintype.mem_piFinset.mp (mem_filter.mp hv).1
  rw [levels_card] at count
  have hV : V.card = (n + 1) ^ d := by simp [V, Fintype.card_piFinset, levels_card]
  have split : (V.filter (fun v => eval v p = 0)).card + W.card = V.card :=
    card_filter_add_card_filter_not _
  have hz : (V.filter (fun v => eval v p = 0)).card ≤ Δ * (n + 1) ^ (d - 1) :=
    grid_zeros hd hp hdeg n
  refine (multiplicity (hits p n) y hy).trans (Nat.mul_le_mul_left _ ?_)
  change T.card ≤ ((n + 1 + m) ^ d - (n + 1) ^ d) + Δ * (n + 1) ^ (d - 1)
  omega


/- 平行超平面 Xᵢ = 2, 4, …, 2Δ。每个内部网格面两侧都算命中。 -/
private lemma lower (hd : 0 < d) (n Δ : ℕ) :
    ∃ p : Poly d, p ≠ 0 ∧ p.totalDegree ≤ Δ ∧
      min n (2 * Δ) * n ^ (d - 1) ≤ (hits p n).card := by
  classical
  let i : Fin d := ⟨0, hd⟩
  let a : ℕ → ℝ := fun k => ((2 * k + 2 : ℕ) : ℝ)
  let q : ℕ → Poly d := fun k => X i - C (a k)
  let p := ∏ k ∈ range Δ, q k
  refine ⟨p, ?_, ?_, ?_⟩
  · apply prod_ne_zero_iff.mpr
    intro k _ hk
    have e : (X i : Poly d) = C (a k) := sub_eq_zero.mp hk
    have := congrArg totalDegree e
    simp at this
  · apply (totalDegree_finsetProd _ _).trans
    calc
      _ ≤ ∑ _k ∈ range Δ, 1 := by
        apply Finset.sum_le_sum
        intro k _
        exact (totalDegree_sub _ _).trans (by simp)
      _ = Δ := by simp
  let s := (univ : Finset (Fin n)).filter fun j => j.val < 2 * Δ
  have hs : s.card = min n (2 * Δ) := by
    have he : s.image Fin.val = range (min n (2 * Δ)) := by
      ext k
      rw [mem_image, mem_range, lt_min_iff]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j.isLt, (mem_filter.mp hj).2⟩
      · rintro ⟨hk, hk'⟩
        exact ⟨⟨k, hk⟩, mem_filter.mpr ⟨mem_univ _, hk'⟩, rfl⟩
    rw [← card_image_of_injective s Fin.val_injective, he, card_range]
  let w : Fin d → Finset (Fin n) := fun j => if j = i then s else univ
  have hcard : (Fintype.piFinset w).card = min n (2 * Δ) * n ^ (d - 1) := by
    rw [Fintype.card_piFinset, ← prod_erase_mul _ _ (mem_univ i)]
    have he : (∏ j ∈ univ.erase i, (w j).card) = ∏ _j ∈ univ.erase i, n := by
      apply prod_congr rfl
      intro j hj
      simp [w, (mem_erase.mp hj).1]
    rw [he, prod_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
      mul_comm]
    simp [w, hs]
  rw [← hcard]
  apply card_le_card
  intro f hf
  have hfi : f i ∈ s := by simpa [w] using Fintype.mem_piFinset.mp hf i
  have hlt : (f i).val < 2 * Δ := (mem_filter.mp hfi).2
  let k := (f i).val / 2
  have hk : k < Δ := by omega
  let x := Function.update (corner f) i (a k)
  have hx : x ∈ cube f := by
    constructor
    · intro j
      by_cases hj : j = i
      · subst j
        simp only [x, Function.update_self, corner, a]
        norm_cast
        omega
      · simp [x, Function.update_of_ne hj]
    · intro j
      by_cases hj : j = i
      · subst j
        simp only [x, Function.update_self, corner, a]
        norm_cast
        omega
      · simp [x, Function.update_of_ne hj]
  refine mem_filter.mpr ⟨mem_univ _, x, hx, ?_⟩
  rw [show p = ∏ j ∈ range Δ, q j from rfl, map_prod]
  apply prod_eq_zero (mem_range.mpr hk)
  simp [q, x]

private lemma zero_hits (d n : ℕ) :
    (hits (0 : Poly d) n).card = n ^ d := by
  classical
  have all : hits (0 : Poly d) n = univ := by
    apply eq_univ_of_forall
    intro f
    refine mem_filter.mpr ⟨mem_univ _, corner f, ⟨le_rfl, ?_⟩, map_zero _⟩
    intro i
    simp
  rw [all, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

end GridCount

theorem OMA.solution : type_of% @OMA.S_mo_341331_c2.main := by
  intro d n Δ hd
  exact ⟨GridCount.zero_hits d n, fun _ hp hdeg => GridCount.upper hd hp hdeg n,
    GridCount.lower hd n Δ⟩
