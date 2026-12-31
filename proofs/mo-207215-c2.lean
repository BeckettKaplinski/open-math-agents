import OMAStatements.S_mo_207215_c2

open Finset OMA.S_mo_207215_c2

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : Law ι}

private lemma mean_const (hn : (∑ x, p x) = 1) (a : ℝ) :
    mean p (fun _ => a) = a := by
  rw [mean, ← sum_mul, hn, one_mul]

private lemma mean_add (p : Law ι) (u v : (ι → Bool) → ℝ) :
    mean p (fun x => u x + v x) = mean p u + mean p v := by
  simp only [mean, mul_add, sum_add_distrib]

private lemma mean_sub (p : Law ι) (u v : (ι → Bool) → ℝ) :
    mean p (fun x => u x - v x) = mean p u - mean p v := by
  simp only [mean, mul_sub, sum_sub_distrib]

private lemma mean_sum (p : Law ι) {α : Type} (s : Finset α)
    (v : α → (ι → Bool) → ℝ) :
    mean p (fun x => ∑ i ∈ s, v i x) = ∑ i ∈ s, mean p (v i) := by
  simp only [mean, mul_sum]
  exact sum_comm

private lemma mean_scale (p : Law ι) (a : ℝ) (u : (ι → Bool) → ℝ) :
    mean p (fun x => a * u x) = a * mean p u := by
  simp only [mean, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

private lemma mean_mono (hp : ∀ x, 0 ≤ p x) {u v : (ι → Bool) → ℝ}
    (h : ∀ x, u x ≤ v x) : mean p u ≤ mean p v :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hp x)

private lemma mean_nonneg (hp : ∀ x, 0 ≤ p x) {u : (ι → Bool) → ℝ}
    (h : ∀ x, 0 ≤ u x) : 0 ≤ mean p u :=
  sum_nonneg fun x _ => mul_nonneg (hp x) (h x)

omit [Fintype ι] [DecidableEq ι] in
private lemma hit_range (f : ι → ℝ) (x : ι → Bool) (i : ι) :
    0 ≤ hit f x i ∧ hit f x i ≤ 1 := by
  unfold hit bit
  split_ifs <;> norm_num

private lemma marginal_range (hp : ∀ x, 0 ≤ p x) (hn : (∑ x, p x) = 1)
    (f : ι → ℝ) (i : ι) : 0 ≤ marginal p f i ∧ marginal p f i ≤ 1 := by
  constructor
  · exact mean_nonneg hp fun x => (hit_range f x i).1
  · calc
      _ ≤ mean p (fun _ => 1) := mean_mono hp fun x => (hit_range f x i).2
      _ = 1 := mean_const hn 1

/- 两个事件取交集的概率至少为零，也至少为边缘概率之和减一。 -/
private lemma deficit_le_frechet (hp : ∀ x, 0 ≤ p x) (hn : (∑ x, p x) = 1)
    (f : ι → ℝ) (i j : ι) :
    marginal p f i * marginal p f j - mean p (fun x => hit f x i * hit f x j) ≤
      frechet (marginal p f) i j := by
  refine le_min (sub_le_self _ (mean_nonneg hp fun x =>
    mul_nonneg (hit_range f x i).1 (hit_range f x j).1)) ?_
  have h : mean p (fun x => hit f x i - (1 - hit f x j)) ≤
      mean p (fun x => hit f x i * hit f x j) := by
    apply mean_mono hp
    intro x
    linarith [mul_nonneg (sub_nonneg.mpr (hit_range f x i).2)
      (sub_nonneg.mpr (hit_range f x j).2)]
  rw [mean_sub, mean_sub, mean_const hn] at h
  unfold marginal
  linarith

/- 仅将一个指示函数换成补事件时，协方差变号。 -/
private lemma deficit_eq (hn : (∑ x, p x) = 1) (f : ι → ℝ) (i j : ι) :
    marginal p f i * marginal p f j - mean p (fun x => hit f x i * hit f x j) =
    if (0 ≤ f i ↔ 0 ≤ f j) then -cov p i j else cov p i j := by
  by_cases hi : 0 ≤ f i <;> by_cases hj : 0 ≤ f j <;>
    simp [hit, marginal, cov, hi, hj, mul_sub, sub_mul, mean_sub, mean_const hn]

private lemma deficit_le_cost (hp : ∀ x, 0 ≤ p x) (hn : (∑ x, p x) = 1)
    (f : ι → ℝ) (c C : ℝ) (r : ι → ι → ℝ)
    (hcov : ∀ i j, cov p i j ≤ c * Real.exp (-C * r i j)) (i j : ι) :
    marginal p f i * marginal p f j - mean p (fun x => hit f x i * hit f x j) ≤
      pairCost f (marginal p f) c C r (fun k l => max 0 (-cov p k l)) i j := by
  refine le_min (deficit_le_frechet hp hn f i j) ?_
  rw [deficit_eq hn]
  split
  · exact le_max_right _ _
  · exact hcov i j

/- 有限并集界的乘积形式，同时用于边缘概率和逐点的事件指示函数。 -/
omit [Fintype ι] in
private lemma product_union_bound (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1)
    (s : Finset ι) : 1 - ∏ i ∈ s, u i ≤ ∑ i ∈ s, (1 - u i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    have hs : (∏ j ∈ s, u j) ≤ 1 :=
      prod_le_one (fun j _ => (hu j).1) (fun j _ => (hu j).2)
    linarith [mul_nonneg (sub_nonneg.mpr (hu i).2) (sub_nonneg.mpr hs)]

private lemma anchor_bound (hp : ∀ x, 0 ≤ p x) (f : ι → ℝ)
    (A : Finset ι) (i : ι) (hi : i ∈ A) :
    marginal p f i - mean p (fun x => ∏ j ∈ A, hit f x j) ≤
      ∑ j ∈ A.erase i, (marginal p f i - mean p (fun x => hit f x i * hit f x j)) := by
  unfold marginal
  simp_rw [← mean_sub]
  rw [← mean_sum p (A.erase i) (fun j x => hit f x i - hit f x i * hit f x j)]
  apply mean_mono hp
  intro x
  rw [← mul_prod_erase A (hit f x) hi]
  have h := mul_le_mul_of_nonneg_left
    (product_union_bound (hit f x) (hit_range f x) (A.erase i)) (hit_range f x i).1
  simpa only [mul_sum, mul_sub, mul_one] using h

private lemma joint_deficit (hp : ∀ x, 0 ≤ p x) (hn : (∑ x, p x) = 1)
    (f : ι → ℝ) (B : ι → ι → ℝ)
    (hB : ∀ i j, marginal p f i * marginal p f j -
      mean p (fun x => hit f x i * hit f x j) ≤ B i j) (A : Finset ι) :
    (∏ i ∈ A, marginal p f i) - mean p (fun x => ∏ i ∈ A, hit f x i) ≤
      loss (marginal p f) B A := by
  unfold loss
  split
  next h =>
    refine le_min (sub_le_self _ (mean_nonneg hp fun x =>
      prod_nonneg fun i _ => (hit_range f x i).1)) (le_inf' h _ ?_)
    intro i hi
    have he : marginal p f i - mean p (fun x => ∏ j ∈ A, hit f x j) ≤
        ∑ j ∈ A.erase i, (marginal p f i * (1 - marginal p f j) + B i j) := by
      refine (anchor_bound hp f A i hi).trans (sum_le_sum ?_)
      intro j _
      linarith [hB i j]
    rw [sum_add_distrib, ← mul_sum] at he
    rw [← mul_prod_erase A (marginal p f) hi]
    linarith
  next h =>
    rw [not_nonempty_iff_eq_empty.mp h]
    simp [mean_const hn]

private lemma weight_nonneg (f : ι → ℝ) (A : Finset ι) : 0 ≤ weight f A :=
  mul_nonneg (prod_nonneg fun _ _ => abs_nonneg _)
    (prod_nonneg fun _ _ => (Real.exp_pos _).le)

private lemma error_nonneg (f q : ι → ℝ) (B : ι → ι → ℝ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (hB : ∀ i j, 0 ≤ B i j) :
    0 ≤ errorTerm f q B := by
  refine sum_nonneg fun A _ => mul_nonneg (weight_nonneg f A) ?_
  unfold loss
  split
  next h =>
    refine le_min (prod_nonneg fun i _ => (hq i).1) (le_inf' h _ ?_)
    intro i _
    refine add_nonneg (mul_nonneg (hq i).1 ?_) (sum_nonneg fun j _ => hB i j)
    linarith [product_union_bound q hq (A.erase i)]
  next => exact le_rfl

private lemma error_mono (f q : ι → ℝ) {B D : ι → ι → ℝ} (hBD : ∀ i j, B i j ≤ D i j) :
    errorTerm f q B ≤ errorTerm f q D := by
  refine sum_le_sum fun A _ => mul_le_mul_of_nonneg_left ?_ (weight_nonneg f A)
  unfold loss
  split
  next h =>
    refine min_le_min le_rfl (le_inf' h _ ?_)
    intro i hi
    refine (inf'_le _ hi).trans ?_
    exact add_le_add le_rfl (sum_le_sum fun j _ => hBD i j)
  next => exact le_rfl

/- 每个指数因子只有两个可能取值。这一分解使展开式的全部系数非负。 -/
omit [Fintype ι] [DecidableEq ι] in
private lemma exp_factor (f : ι → ℝ) (x : ι → Bool) (i : ι) :
    Real.exp (f i * bit x i) =
      |Real.exp (f i) - 1| * hit f x i + Real.exp (min 0 (f i)) := by
  by_cases h : 0 ≤ f i
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr h)), min_eq_left h]
    cases hx : x i <;> simp [hit, bit, h, hx]
  · have h' := le_of_not_ge h
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr h')), min_eq_right h']
    cases hx : x i <;> simp [hit, bit, h, hx]

private lemma expand_product (f u : ι → ℝ) :
    (∏ i, (|Real.exp (f i) - 1| * u i + Real.exp (min 0 (f i)))) =
      ∑ A ∈ (univ : Finset ι).powerset, weight f A * ∏ i ∈ A, u i := by
  rw [Finset.prod_add]
  refine sum_congr rfl fun A _ => ?_
  rw [prod_mul_distrib, weight]
  ring

private lemma independent_expansion (hn : (∑ x, p x) = 1) (f : ι → ℝ) :
    (∏ i, mean p (fun x => Real.exp (f i * bit x i))) =
      ∑ A ∈ (univ : Finset ι).powerset, weight f A * ∏ i ∈ A, marginal p f i := by
  rw [← expand_product]
  refine prod_congr rfl fun i _ => ?_
  simp_rw [exp_factor, mean_add, mean_scale, mean_const hn]
  rfl

private lemma joint_expansion (p : Law ι) (f : ι → ℝ) :
    mean p (fun x => Real.exp (∑ i, f i * bit x i)) =
      ∑ A ∈ (univ : Finset ι).powerset,
        weight f A * mean p (fun x => ∏ i ∈ A, hit f x i) := by
  simp_rw [Real.exp_sum, exp_factor, expand_product]
  rw [mean_sum p _ (fun A x => weight f A * ∏ i ∈ A, hit f x i)]
  exact sum_congr rfl fun _ _ => mean_scale p _ _

private lemma compare_products (hp : ∀ x, 0 ≤ p x) (hn : (∑ x, p x) = 1)
    (f : ι → ℝ) (B : ι → ι → ℝ)
    (hB : ∀ i j, marginal p f i * marginal p f j -
      mean p (fun x => hit f x i * hit f x j) ≤ B i j) :
    (∏ i, mean p (fun x => Real.exp (f i * bit x i))) - errorTerm f (marginal p f) B ≤
      mean p (fun x => Real.exp (∑ i, f i * bit x i)) := by
  rw [independent_expansion hn, joint_expansion, errorTerm, ← sum_sub_distrib]
  refine sum_le_sum fun A _ => ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (sub_le_comm.mp (joint_deficit hp hn f B hB A))
    (weight_nonneg f A)

theorem OMA.solution : type_of% @OMA.S_mo_207215_c2.main := by
  intro d Λ p c C hp hn hc hC hcov f
  refine ⟨error_nonneg _ _ _ (marginal_range hp hn f) ?_,
    compare_products hp hn f _ (deficit_le_cost hp hn f c C _ hcov), ?_⟩
  · intro i j
    have hi := marginal_range hp hn f i
    have hj := marginal_range hp hn f j
    refine le_min (le_min (mul_nonneg hi.1 hj.1)
      (mul_nonneg (sub_nonneg.mpr hi.2) (sub_nonneg.mpr hj.2))) ?_
    split
    · exact le_max_left _ _
    · exact mul_nonneg hc.le (Real.exp_pos _).le
  · intro r hr
    apply error_mono
    intro i j
    unfold pairCost
    split
    · exact le_min (min_le_left _ _) (min_le_left _ _)
    · exact min_le_min le_rfl (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (hr i j) (neg_nonpos.mpr hC.le))) hc.le)
