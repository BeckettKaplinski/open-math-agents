import OMAStatements.S_mo_492531_c2

open Finset Polynomial Real Filter
open scoped Topology
namespace OMA.S_mo_492531_c2
noncomputable section

def F (p : ℕ) : ℕ → ℤ → ℝ
  | 0, k => if 0 ≤ k then 1 else 0
  | a+1, k => ∑ j ∈ range p, F p a (k - j)

variable {p : ℕ}

lemma negF (a : ℕ) {k : ℤ} (hk : k < 0) : F p a k = 0 := by
  induction a generalizing k with
  | zero => simp [F, not_le.mpr hk]
  | succ a ih =>
    rw [F]
    exact sum_eq_zero fun j _ => ih (by omega)

lemma monoF (p a : ℕ) : Monotone (F p a) := by
  induction a with
  | zero =>
    intro i j h
    simp only [F]
    split_ifs <;> norm_num
    all_goals omega
  | succ a ih =>
    intro i j h
    rw [F, F]
    exact sum_le_sum fun t _ => ih (by omega)

lemma nnF (p a : ℕ) (k : ℤ) : 0 ≤ F p a k := by
  have h := monoF p a (show min k (-1) ≤ k from min_le_left _ _)
  rwa [negF a (by omega)] at h

lemma posF (hp : 0 < p) (a : ℕ) {k : ℤ} (hk : 0 ≤ k) : 0 < F p a k := by
  induction a with
  | zero => simp [F, hk]
  | succ a ih =>
    rw [F]
    exact sum_pos' (fun _ _ => nnF _ _ _) ⟨0, mem_range.mpr hp, by simpa using ih⟩

lemma diffF (p a : ℕ) (k : ℤ) :
    F p (a+1) k - F p (a+1) (k-1) = F p a k - F p a (k-p) := by
  rw [F, F, ← sum_sub_distrib]
  convert sum_range_sub' (fun j : ℕ => F p a (k-j)) p using 1
  · apply sum_congr rfl
    intro i _
    push_cast
    rw [show k - 1 - i = k - (i + 1) by omega]
  · simp

/-- 滑动求和保持对数凹性。先证相邻不等式，再比较任意两个位置的比值。 -/
lemma cross (hp : 0 < p) (a : ℕ) (i j : ℤ) (h : i ≤ j) :
    F p a i * F p a (j+1) ≤ F p a (i+1) * F p a j := by
  induction a generalizing i j with
  | zero =>
    simp only [F]
    split_ifs <;> norm_num <;> omega
  | succ a ih =>
    let g := F p (a+1)
    let f := F p a
    have adj (k : ℤ) : g (k-1) * g (k+1) ≤ g k * g k := by
      have H : g (k-1) * (f (k+1) - f (k+1-p)) ≤ g k * (f k - f (k-p)) := by
        unfold g
        rw [F, F, sum_mul, sum_mul]
        apply sum_le_sum
        intro t ht
        have ht' := mem_range.mp ht
        have u := ih (k-1-t) k (by omega)
        have v := ih (k-p) (k-1-t) (by omega)
        rw [show k-1-t+1 = k-t by omega] at u v
        rw [show k-(p:ℤ)+1 = k+1-p by omega] at v
        unfold f
        linarith only [u,v]
      have u : g k - g (k-1) = f k - f (k-p) := diffF p a k
      have v : g (k+1) - g k = f (k+1) - f (k+1-p) := by
        simpa [g,f] using diffF p a (k+1)
      rw [← u, ← v] at H
      linarith only [H]
    by_cases hi : i < 0
    · rw [negF _ hi, zero_mul]
      exact mul_nonneg (nnF _ _ _) (nnF _ _ _)
    have m : Monotone (fun t : ℕ => g t / g (t+1)) := by
      apply monotone_nat_of_le_succ
      intro t
      push_cast
      apply (div_le_div_iff₀ (posF hp _ (by omega)) (posF hp _ (by omega))).mpr
      simpa [mul_comm] using adj ((t : ℤ)+1)
    have u := m (show i.toNat ≤ j.toNat by omega)
    simp only [Int.toNat_of_nonneg (show 0 ≤ i by omega),
      Int.toNat_of_nonneg (show 0 ≤ j by omega)] at u
    rw [div_le_div_iff₀ (posF hp _ (by omega)) (posF hp _ (by omega)), mul_comm (g j)] at u
    exact u

def P (p : ℕ) : ℝ[X] := ∑ j ∈ range p, X ^ j

lemma coeffF (p a i : ℕ) :
    (P p ^ a).coeff i = F p a i - F p a (i-1) := by
  induction a generalizing i with
  | zero =>
    cases i <;> simp [F, coeff_one]
    split <;> norm_num <;> omega
  | succ a ih =>
    rw [pow_succ, show P p ^ a * P p = ∑ j ∈ range p, P p ^ a * X ^ j from
      (Finset.mul_sum ..), finsetSum_coeff, F, F, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [coeff_mul_X_pow']
    split_ifs with h
    · rw [ih, Nat.cast_sub h, show (i : ℤ)-j-1 = i-1-j by omega]
    · rw [negF a (show (i : ℤ)-j < 0 by omega),
        negF a (show (i : ℤ)-1-j < 0 by omega), sub_zero]

lemma sumF (p a b : ℕ) : partialSum a p b = F p a b := by
  change (∑ i ∈ range (b+1), (P p ^ a).coeff i) = _
  induction b with
  | zero => simp [coeffF, negF (p:=p) a (show (-1:ℤ) < 0 by decide)]
  | succ b ih =>
    rw [sum_range_succ, ih, coeffF]
    push_cast
    simp

lemma coeffNN (p a i : ℕ) : 0 ≤ (P p ^ a).coeff i := by
  rw [coeffF]
  exact sub_nonneg.mpr (monoF _ _ (by omega))

lemma evalP (p a m : ℕ) (hm : a*p ≤ m) (x : ℝ) :
    (∑ j ∈ range p, x^j)^a = ∑ i ∈ range (m+1), (P p ^ a).coeff i * x^i := by
  have hd : (P p ^ a).natDegree < m+1 := by
    apply Nat.lt_succ_of_le
    refine natDegree_pow_le.trans ((Nat.mul_le_mul_left a ?_).trans hm)
    apply natDegree_sum_le_of_forall_le
    intro j hj
    rw [natDegree_X_pow]
    exact (mem_range.mp hj).le
  rw [← eval_eq_sum_range' hd]
  simp [P, eval_finsetSum]

lemma upper (a p b : ℕ) (x : ℝ) (hx : 0 < x) (h1 : x ≤ 1) :
    partialSum a p b * x ^ b ≤ (∑ j ∈ range p, x ^ j) ^ a := by
  rw [evalP p a (max (a*p) b) (le_max_left _ _), partialSum, sum_mul]
  calc
    _ ≤ ∑ i ∈ range (b+1), (P p ^ a).coeff i * x^i := by
      apply sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx.le h1
        (Nat.le_of_lt_succ (mem_range.mp hi))) (coeffNN p a i)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (range_mono (Nat.succ_le_succ (le_max_right _ _)))
      (fun i _ _ => mul_nonneg (coeffNN _ _ _) (pow_nonneg hx.le _))

/-- 取相邻前缀和之比为权重，使加权前缀和在 b 处达到最大值。 -/
lemma lower (hp : 0 < p) (a b : ℕ) :
    ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧
          (∑ j ∈ range p, x ^ j) ^ a ≤
            ((a : ℝ) * p + 1) * (partialSum a p b * x ^ b) := by
  let x := F p a b / F p a (b+1)
  have hb := posF hp a (show 0 ≤ (b:ℤ) by omega)
  have hc := posF hp a (show 0 ≤ (b:ℤ)+1 by omega)
  have hx : 0 < x := div_pos hb hc
  refine ⟨x,hx,(div_le_one hc).mpr (monoF p a (by omega)),?_⟩
  let w (i : ℕ) := F p a i * x^i
  have up (i : ℕ) (hi : i ≤ b) : w i ≤ w (i+1) := by
    unfold w
    rw [Nat.cast_add, Nat.cast_one, pow_succ', ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hx.le _)
    unfold x
    rw [← mul_div_assoc, le_div_iff₀ hc]
    exact cross hp a i b (by omega)
  have down (i : ℕ) (hi : b ≤ i) : w (i+1) ≤ w i := by
    unfold w
    rw [Nat.cast_add, Nat.cast_one, pow_succ', ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hx.le _)
    unfold x
    rw [← mul_div_assoc, div_le_iff₀ hc, mul_comm, mul_comm (F p a i)]
    exact cross hp a b i (by omega)
  have peak (i : ℕ) : w i ≤ w b := by
    rcases le_total i b with h|h
    · have h' : Monotone (fun t => w (min t b)) := by
        apply monotone_nat_of_le_succ
        intro t
        by_cases ht : t < b
        · simpa [min_eq_left ht.le, min_eq_left (Nat.succ_le_of_lt ht)] using up t ht.le
        · simp [min_eq_right (show b ≤ t by omega), min_eq_right (show b ≤ t+1 by omega)]
      simpa [min_eq_left h] using h' h
    · induction i, h using Nat.le_induction with
      | base => exact le_rfl
      | succ i h ih => exact (down i h).trans ih
  rw [evalP p a (a*p) le_rfl, sumF]
  calc
    _ ≤ ∑ _i ∈ range (a*p+1), w b := by
      apply sum_le_sum
      intro i _
      apply le_trans _ (peak i)
      rw [coeffF]
      exact mul_le_mul_of_nonneg_right (sub_le_self _ (nnF _ _ _)) (pow_nonneg hx.le _)
    _ = _ := by simp [w]

lemma errorLimit (hp : 0 < p) {d : ℕ} (hd : 0 < d) :
    Tendsto (fun n : ℕ => log ((↑(d*n) : ℝ)*p+1) / ↑(d*n)) atTop (𝓝 0) := by
  let A (n : ℕ) : ℝ := ↑(d*n)
  have ha : Tendsto A atTop atTop := by
    simpa [A] using (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
      (show 0 < (d:ℝ) by positivity)
  have hb : Tendsto (fun n => A n * p + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
      (ha.atTop_mul_const (show 0 < (p:ℝ) by positivity))
  have hc : Tendsto (fun n => (p:ℝ) + 1 / A n) atTop (𝓝 ((p:ℝ)+0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop ha)
  have H := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hb).mul hc
  rw [zero_mul] at H
  apply H.congr'
  filter_upwards [ha.eventually (eventually_gt_atTop 0)] with n hn
  change log (A n * p + 1) / (A n * p + 1) * (p + 1 / A n) =
    log (A n * p + 1) / A n
  have ht : 0 < A n * p + 1 := by positivity
  field_simp

lemma bounds (hp : 0 < p) {d : ℕ} (hd : 0 < d) (r n : ℕ) (hn : 0 < n) :
    let I := sInf (rate p d r '' Set.Ioc 0 1)
    let L := log (partialSum (d*n) p (r*n)) / (↑(d*n) : ℝ)
    I - log ((↑(d*n) : ℝ)*p+1) / ↑(d*n) ≤ L ∧ L ≤ I := by
  let S := partialSum (d*n) p (r*n)
  let A := (↑(d*n) : ℝ)
  have ha : 0 < A := by unfold A; positivity
  have hs : 0 < S := by
    unfold S
    rw [sumF]
    exact posF hp _ (by omega)
  have ht (x : ℝ) (hx : 0 < x) : 0 < ∑ j ∈ range p, x^j :=
    sum_pos' (fun _ _ => by positivity) ⟨0,mem_range.mpr hp, by simp⟩
  have eq (x : ℝ) (hx : 0 < x) :
      A * rate p d r x = log ((∑ j ∈ range p, x^j)^(d*n)) - log (x^(r*n)) := by
    rw [rate, log_pow, log_pow]
    unfold A
    push_cast
    field_simp
  have lb : ∀ y ∈ rate p d r '' Set.Ioc 0 1, log S / A ≤ y := by
    rintro _ ⟨x,⟨hx,h1⟩,rfl⟩
    rw [div_le_iff₀ ha, mul_comm, eq x hx, le_sub_iff_add_le, ← log_mul hs.ne'
      (pow_pos hx _).ne']
    exact log_le_log (mul_pos hs (pow_pos hx _)) (upper _ _ _ _ hx h1)
  refine ⟨?_, le_csInf ⟨_,1,⟨zero_lt_one,le_rfl⟩,rfl⟩ lb⟩
  obtain ⟨x,hx,h1,h⟩ := lower hp (d*n) (r*n)
  rw [sub_le_iff_le_add]
  refine (csInf_le ⟨_,lb⟩ (show rate p d r x ∈ rate p d r '' Set.Ioc 0 1 from
    ⟨x,⟨hx,h1⟩,rfl⟩)).trans ?_
  change rate p d r x ≤ log S / A + log (A * p + 1) / A
  rw [← add_div, le_div_iff₀ ha, mul_comm, eq x hx, sub_le_iff_le_add]
  have hv := log_le_log (pow_pos (ht x hx) (d*n)) h
  rw [log_mul (by positivity) (mul_pos hs (pow_pos hx _)).ne',
    log_mul hs.ne' (pow_pos hx _).ne'] at hv
  unfold S A
  linarith only [hv]

end
end OMA.S_mo_492531_c2

open OMA.S_mo_492531_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_492531_c2.main := by
  intro p hp
  refine ⟨fun a b => ⟨upper a p b, lower hp a b⟩, ?_⟩
  intro d r hd
  let I := sInf (rate p d r '' Set.Ioc 0 1)
  have h := (tendsto_const_nhds (x := I)).sub (errorLimit hp hd)
  rw [sub_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with n hn using (bounds hp hd r n hn).1
  · filter_upwards [eventually_gt_atTop 0] with n hn using (bounds hp hd r n hn).2
