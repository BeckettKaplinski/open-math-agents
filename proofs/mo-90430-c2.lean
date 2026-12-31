import OMAStatements.S_mo_90430_c2

open OMA.S_mo_90430_c2 Real Finset

namespace PerronRate

variable {n : ℕ} {L ε A : Matrix (Fin n) (Fin n) ℝ} {v w : Fin n → ℝ}
  {c k η ρ B : ℝ}

lemma gap_exists (hn : 0 < n) (h : Admissible L ε) : ∃ η, Gap L ε η := by
  let a : Fin n := ⟨0, hn⟩
  let g : Fin n × Fin n → ℝ := fun t => ε t.1 t.2 + L t.1 t.2
  obtain ⟨⟨i,j⟩, _, hmin⟩ := univ.exists_min_image g ⟨(a,a), mem_univ _⟩
  refine ⟨g (i,j), ?_, ?_⟩
  · change 0 < ε i j + L i j
    rcases h.1 i j with h0 | h1
    · have hne : ε i j ≠ 0 := fun he => by linarith [(h.2.2.2 i j).mp he]
      rw [h0, add_zero]
      exact lt_of_le_of_ne (h.2.2.1 i j) (Ne.symm hne)
    · linarith [h.2.2.1 i j]
  · intro x y hxy
    simpa [g, hxy] using hmin (x,y) (mem_univ _)

lemma off_bounds (h : Admissible L ε) (hg : Gap L ε η) (hk : 0 < k) :
    (∀ i j, 0 ≤ off L ε k i j) ∧
    (∀ i, ∑ j, off L ε k i j ≤ (n : ℝ) * exp (-k * η)) := by
  constructor
  · intro i j
    simp only [off, Matrix.of_apply]
    split
    · exact le_rfl
    · exact (exp_pos _).le
  · intro i
    calc
      _ ≤ ∑ _j : Fin n, exp (-k * η) := by
        apply sum_le_sum
        intro j _
        simp only [off, Matrix.of_apply]
        split
        · exact (exp_pos _).le
        · next hne =>
          exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hg.2 i j ((h.1 i j).resolve_right hne))
            (neg_nonpos.mpr hk.le))
      _ = _ := by simp

lemma row_choice (h : Admissible L ε) (i : Fin n) : ∃ j, L i j = 1 := by
  have hs : ∑ j, L i j ≠ 0 := by rw [h.2.1 i]; norm_num
  obtain ⟨j, _, hj⟩ := exists_ne_zero_of_sum_ne_zero hs
  exact ⟨j, (h.1 i j).resolve_left hj⟩

lemma row_eq (h : Admissible L ε) (hp : Perron (T L ε c k) ρ v)
    (i t : Fin n) (ht : L i t = 1) :
    ρ * v i = c * v t + ∑ j, off L ε k i j * v j := by
  have hrest : ∑ j ∈ univ.erase t, L i j = 0 := by
    have he := sum_erase_add univ (L i) (mem_univ t)
    rw [h.2.1 i, ht] at he
    linarith
  have hzero := (sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ univ.erase t) =>
    show 0 ≤ L i j by rcases h.1 i j with h0 | h1 <;> linarith)).mp hrest
  have hl : ∑ j, L i j * v j = v t := by
    rw [sum_eq_single_of_mem t (mem_univ _), ht, one_mul]
    intro j hj hne
    rw [hzero j (mem_erase.mpr ⟨hne,hj⟩), zero_mul]
  rw [← hp.2.2 i]
  calc
    _ = ∑ j, (c * (L i j * v j) + off L ε k i j * v j) := by
      apply sum_congr rfl
      intro j _
      simp only [T, off, Matrix.of_apply]
      rcases h.1 i j with h0 | h1
      · simp [h0]
      · rw [(h.2.2.2 i j).mpr h1, h1, if_pos rfl, mul_zero, exp_zero]
        ring
    _ = _ := by rw [sum_add_distrib, ← mul_sum, hl]

lemma row_upper (ha : ∀ i j, 0 ≤ A i j) (hs : ∀ i, ∑ j, A i j ≤ B)
    {M : ℝ} (hm : 0 ≤ M) (hv : ∀ j, v j ≤ M) (i : Fin n) :
    ∑ j, A i j * v j ≤ B * M := by
  calc
    _ ≤ ∑ j, A i j * M :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hv j) (ha i j)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hs i) hm

lemma rho_bounds (hn : 0 < n) (h : Admissible L ε) (hc : 1 ≤ c)
    (hp : Perron (T L ε c k) ρ v) (ha : ∀ i j, 0 ≤ off L ε k i j)
    (hs : ∀ i, ∑ j, off L ε k i j ≤ B) : 0 ≤ ρ - c ∧ ρ - c ≤ B := by
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
  have hc0 : 0 ≤ c := by linarith
  constructor
  · obtain ⟨i, _, hi⟩ := univ.exists_min_image v hne
    obtain ⟨t, ht⟩ := row_choice h i
    apply sub_nonneg.mpr
    apply le_of_mul_le_mul_right _ (hp.2.1 i)
    rw [row_eq h hp i t ht]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (hi t (mem_univ _)) hc0)
      (sum_nonneg fun j _ => mul_nonneg (ha i j) (hp.2.1 j).le)
  · obtain ⟨i, _, hi⟩ := univ.exists_max_image v hne
    obtain ⟨t, ht⟩ := row_choice h i
    apply le_of_mul_le_mul_right _ (hp.2.1 i)
    rw [sub_mul, row_eq h hp i t ht]
    linarith [mul_le_mul_of_nonneg_left (hi t (mem_univ _)) hc0,
      row_upper ha hs (hp.2.1 i).le (fun j => hi j (mem_univ _)) i]

/- 由 Bernoulli 不等式，开 k 次根在 [1/2,∞) 上的 Lipschitz 常数至多为 2/k。 -/
lemma root_upper {x y : ℝ} (hx : 1 / 2 ≤ x) (hy : 1 / 2 ≤ y) (hk : 1 ≤ k) :
    x ^ (1 / k) - y ^ (1 / k) ≤ 2 * |x - y| / k := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hk0 : 0 < k := by linarith
  have he0 : 0 ≤ 1 / k := by positivity
  have he1 : 1 / k ≤ 1 := (div_le_one hk0).mpr hk
  have hpow : y ^ (1 / k) ≤ 2 * y := by
    rcases le_total y 1 with h | h
    · linarith [Real.rpow_le_one hy0.le h he0]
    · linarith [Real.rpow_le_self_of_one_le h he1]
  have hr := rpow_one_add_le_one_add_mul_self
    (show -1 ≤ x / y - 1 by linarith [div_pos hx0 hy0]) he0 he1
  rw [add_sub_cancel, Real.div_rpow hx0.le hy0.le, div_le_iff₀ (rpow_pos_of_pos hy0 _)] at hr
  calc
    _ ≤ (x / y - 1) * (1 / k) * y ^ (1 / k) := by linarith
    _ ≤ (|x - y| / y) * (1 / k) * (2 * y) := by
      have hp : x / y - 1 ≤ |x - y| / y := by
        simpa [sub_div, hy0.ne'] using
          (div_le_div_of_nonneg_right (le_abs_self (x - y)) hy0.le)
      exact mul_le_mul (mul_le_mul_of_nonneg_right hp he0) hpow
        (rpow_pos_of_pos hy0 _).le (by positivity)
    _ = _ := by field_simp

lemma root_error {x y D : ℝ} (hx : 1 / 2 ≤ x) (hy : 1 / 2 ≤ y) (hk : 1 ≤ k)
    (hd : |x - y| ≤ D) : |x ^ (1 / k) - y ^ (1 / k)| ≤ 2 * D / k := by
  have hk0 : 0 < k := by linarith
  apply le_trans _ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 2)) hk0.le)
  rw [abs_sub_le_iff]
  exact ⟨root_upper hx hy hk, by rw [abs_sub_comm x y]; exact root_upper hy hx hk⟩

lemma series_error (hc : 1 ≤ c) (hc2 : c ≤ 2) (hk : 1 ≤ k)
    (hlo : 0 ≤ ρ - c) (hhi : ρ - c ≤ B) (s : ℕ) (hs : 0 < s) :
    |ρ ^ (1 / k) - ∑ j ∈ range s, (log c / k) ^ j / j.factorial| ≤
      2 * B / k + (log c / k) ^ s * ((s.succ : ℝ) / (s.factorial * (s : ℝ))) := by
  have hc0 : 0 < c := by linarith
  have hk0 : 0 < k := by linarith
  have hlog : 0 ≤ log c / k := div_nonneg (log_nonneg hc) hk0.le
  have hlog1 : |log c / k| ≤ 1 := by
    rw [abs_of_nonneg hlog, div_le_one hk0]
    linarith [log_le_sub_one_of_pos hc0]
  refine (abs_sub_le _ (c ^ (1 / k)) _).trans (add_le_add ?_ ?_)
  · exact root_error (by linarith) (by linarith) hk (by rwa [abs_of_nonneg hlo])
  · rw [rpow_def_of_pos hc0, ← mul_div_assoc, mul_one]
    simpa only [abs_of_nonneg hlog] using Real.exp_bound hlog1 hs

variable {f : Fin n → Fin n} {p : Fin n} {r N : ℕ} {d : Fin n → ℕ}

/- 沿有向路径对相邻分量之差求和。 -/
lemma along_tel {y : Fin n → ℝ} {a : ℝ}
    (hy : ∀ i, y i = c * (v i - v (f i)) + a) (i : Fin n) (l : ℕ) :
    along f y i l = c * (v i - v (f^[l] i)) + (l : ℝ) * a := by
  calc
    _ = ∑ t ∈ range l, (c * (v (f^[t] i) - v (f^[t+1] i)) + a) := by
      apply sum_congr rfl
      intro t _
      rw [hy, Function.iterate_succ_apply']
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, sum_range_sub' (fun t => v (f^[t] i)) l]
      simp

lemma along_bound {y z : Fin n → ℝ} {E : ℝ} (h : ∀ i, |y i - z i| ≤ E)
    (f : Fin n → Fin n) (i : Fin n) (l : ℕ) :
    |along f y i l - along f z i l| ≤ (l : ℝ) * E := by
  unfold along
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (s := range l)
    (fun t _ => h (f^[t] i))).trans_eq (by simp))

lemma row_error (ha : ∀ i j, 0 ≤ A i j) (hs : ∀ i, ∑ j, A i j ≤ B)
    {E : ℝ} (he : 0 ≤ E) (hv : ∀ j, |v j - w j| ≤ E) (i : Fin n) :
    |(∑ j, A i j * v j) - ∑ j, A i j * w j| ≤ B * E := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [← mul_sub, abs_mul, abs_of_nonneg (ha i _)]
  exact row_upper ha hs he hv i

/-- 任一路径的起点到 p 的偏差至多是路径长度乘以单步偏差。
先用全局最大分量估计单步偏差，再由 v p = 1 控制最大分量。 -/
lemma initial_error (hc : 1 ≤ c) (hb : 0 ≤ B) (hsmall : 8 * (N : ℝ) * B ≤ 1)
    (hv : ∀ i, 0 < v i) (hvp : v p = 1)
    (hd : ∀ i, d i ≤ N) (hend : ∀ i, f^[d i] i = p)
    (ha : ∀ i j, 0 ≤ A i j) (hs : ∀ i, ∑ j, A i j ≤ B)
    (hrow : ∀ i, ρ * v i = c * v (f i) + ∑ j, A i j * v j)
    (hlo : 0 ≤ ρ - c) (hhi : ρ - c ≤ B) :
    ∀ i, |v i - 1| ≤ 2 * (N : ℝ) * B := by
  obtain ⟨t, _, ht⟩ := univ.exists_max_image v ⟨p, mem_univ _⟩
  have ht0 := (hv t).le
  have hmax : ∀ i, v i ≤ v t := fun i => ht i (mem_univ _)
  let y := fun i => c * (v i - v (f i))
  have hy : ∀ i, |y i - (0 : ℝ)| ≤ B * v t := by
    intro i
    have h0 : 0 ≤ ∑ j, A i j * v j := sum_nonneg fun j _ => mul_nonneg (ha i j) (hv j).le
    have h1 := row_upper ha hs ht0 hmax i
    have h2 := mul_nonneg hlo (hv i).le
    have h3 := mul_le_mul hhi (hmax i) (hv i).le hb
    dsimp [y]
    rw [abs_le]
    constructor <;> linarith only [h0, h1, h2, h3, hrow i]
  have hpath : ∀ i, |v i - 1| ≤ (N : ℝ) * (B * v t) := by
    intro i
    have heq : ∀ j, y j = c * (v j - v (f j)) + 0 := by simp [y]
    have htelescope := along_tel heq i (d i)
    have h := along_bound (z := fun _ => 0) hy f i (d i)
    rw [htelescope, hend i, hvp, mul_zero, add_zero] at h
    have hz : along f (fun _ => 0) i (d i) = 0 := by simp [along]
    rw [hz, sub_zero, abs_mul, abs_of_nonneg (show 0 ≤ c by linarith)] at h
    exact (le_mul_of_one_le_left (abs_nonneg _) hc).trans
      (h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hd i)) (mul_nonneg hb ht0)))
  have ht2 : v t ≤ 2 := by
    have h := (le_abs_self _).trans (hpath t)
    linarith only [h, mul_le_mul_of_nonneg_right hsmall ht0, ht0]
  intro i
  apply (hpath i).trans
  linarith only [mul_le_mul_of_nonneg_left ht2 (show 0 ≤ (N : ℝ) * B by positivity)]

/-- 环上取平均恢复特征值修正项，再沿各点到 p 的路径恢复向量。 -/
lemma reconstruct {y z : Fin n → ℝ} {a E : ℝ}
    (hc : 1 ≤ c) (he : 0 ≤ E) (hvp : v p = 1)
    (hr : 0 < r) (hcycle : f^[r] p = p)
    (hd : ∀ i, d i ≤ N) (hend : ∀ i, f^[d i] i = p)
    (hy : ∀ i, y i = c * (v i - v (f i)) + a)
    (hz : ∀ i, |y i - z i| ≤ E) :
    let b := along f z p r / r
    |a - b| ≤ E ∧ ∀ i, |v i - (1 + (along f z i (d i) - (d i : ℝ) * b) / c)| ≤
      2 * (N : ℝ) * E := by
  intro b
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hc0 : 0 < c := by linarith
  have hb : |a - b| ≤ E := by
    apply le_of_mul_le_mul_left _ hr0
    have hb' : (r : ℝ) * b = along f z p r := mul_div_cancel₀ _ hr0.ne'
    have h := along_bound hz f p r
    rw [along_tel hy, hcycle, sub_self, mul_zero, zero_add, ← hb', ← mul_sub,
      abs_mul, abs_of_pos hr0] at h
    exact h
  refine ⟨hb, fun i => ?_⟩
  let w := 1 + (along f z i (d i) - (d i : ℝ) * b) / c
  have hw : c * (v i - w) =
      (along f y i (d i) - along f z i (d i)) - (d i : ℝ) * (a - b) := by
    rw [along_tel hy, hend i, hvp]
    dsimp [w]
    field_simp
    ring
  calc
    |v i - w| ≤ c * |v i - w| := le_mul_of_one_le_left (abs_nonneg _) hc
    _ = |(along f y i (d i) - along f z i (d i)) - (d i : ℝ) * (a - b)| := by
      rw [← hw, abs_mul, abs_of_pos hc0]
    _ ≤ |along f y i (d i) - along f z i (d i)| + |(d i : ℝ) * (a - b)| :=
      abs_sub _ _
    _ ≤ (d i : ℝ) * E + (d i : ℝ) * E := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (d i) : (0 : ℝ) ≤ d i)]
      exact add_le_add (along_bound hz f i (d i)) (mul_le_mul_of_nonneg_left hb (by positivity))
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hd i) :
        (d i : ℝ) ≤ N) he]

/-- 近似对的误差为 (E, 2 N E) 时，下一步所用的行数据误差至多为 8 N B E。 -/
lemma update_error {a b E : ℝ} (hb : 0 ≤ B) (he : 0 ≤ E) (heB : E ≤ B)
    (ha : ∀ i j, 0 ≤ A i j) (hs : ∀ i, ∑ j, A i j ≤ B)
    (haB : |a| ≤ B) (hab : |a - b| ≤ E)
    (hv : ∀ i, |v i - 1| ≤ 2 * (N : ℝ) * B)
    (hw : ∀ i, |v i - w i| ≤ 2 * (N : ℝ) * E) (i : Fin n) :
    |((∑ j, A i j * v j) - a * (v i - 1)) - ((∑ j, A i j * w j) - b * (w i - 1))| ≤
      8 * (N : ℝ) * B * E := by
  have hb' : |b| ≤ 2 * B := by
    have h := abs_sub_le b a 0
    rw [sub_zero, sub_zero, abs_sub_comm b a] at h
    linarith
  have hdiff : |a * (v i - 1) - b * (w i - 1)| ≤
      E * (2 * (N : ℝ) * B) + (2 * B) * (2 * (N : ℝ) * E) := by
    rw [show a * (v i - 1) - b * (w i - 1) =
      (a - b) * (v i - 1) + b * (v i - w i) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul hab (hv i) (abs_nonneg _) he)
      (mul_le_mul hb' (hw i) (abs_nonneg _) (by positivity))
  rw [sub_sub_sub_comm]
  apply (abs_sub _ _).trans
  exact (add_le_add (row_error ha hs (by positivity) hw i) hdiff).trans_eq (by ring)

/-- 每一次迭代至少多获得一阶指数精度，常数对所有分量一致。 -/
lemma approx_error (hc : 1 ≤ c) (hb : 0 ≤ B) (hsmall : 8 * (N : ℝ) * B ≤ 1)
    (hvp : v p = 1) (hr : 0 < r) (hcycle : f^[r] p = p)
    (hd : ∀ i, d i ≤ N) (hend : ∀ i, f^[d i] i = p)
    (ha : ∀ i j, 0 ≤ A i j) (hs : ∀ i, ∑ j, A i j ≤ B)
    (hrow : ∀ i, ρ * v i = c * v (f i) + ∑ j, A i j * v j)
    (haB : |ρ - c| ≤ B) (hv : ∀ i, |v i - 1| ≤ 2 * (N : ℝ) * B) (m : ℕ) :
    let q := 8 * (N : ℝ) * B
    let u := approx A c f p r d m
    |(ρ - c) - u.1| ≤ B * q ^ m ∧ ∀ i, |v i - u.2 i| ≤ 2 * (N : ℝ) * (B * q ^ m) := by
  intro q
  have hq : 0 ≤ q := by unfold q; positivity
  induction m with
  | zero => simpa [approx] using And.intro haB hv
  | succ m ih =>
    let u := approx A c f p r d m
    let E := B * q ^ m
    have he : 0 ≤ E := by unfold E; positivity
    have heB : E ≤ B := mul_le_of_le_one_right hb (pow_le_one₀ hq hsmall)
    let y := fun i => (∑ j, A i j * v j) - (ρ - c) * (v i - 1)
    let z := fun i => (∑ j, A i j * u.2 j) - u.1 * (u.2 i - 1)
    have hy : ∀ i, y i = c * (v i - v (f i)) + (ρ - c) := by
      intro i
      dsimp [y]
      linarith only [hrow i]
    have hz : ∀ i, |y i - z i| ≤ q * E :=
      update_error hb he heB ha hs haB ih.1 hv ih.2
    have hnext := reconstruct hc (mul_nonneg hq he) hvp hr hcycle hd hend hy hz
    have hscale : B * q ^ (m + 1) = q * E := by unfold E; ring
    rw [hscale, approx]
    exact hnext

lemma root_approx (hc : 1 ≤ c) (hk : 1 ≤ k) (hb : 0 ≤ B) (hn : 0 < N)
    (hsmall : 8 * (N : ℝ) * B ≤ 1)
    (hv : ∀ i, 0 < v i) (hvp : v p = 1) (hr : 0 < r) (hcycle : f^[r] p = p)
    (hd : ∀ i, d i ≤ N) (hend : ∀ i, f^[d i] i = p)
    (ha : ∀ i j, 0 ≤ A i j) (hs : ∀ i, ∑ j, A i j ≤ B)
    (hrow : ∀ i, ρ * v i = c * v (f i) + ∑ j, A i j * v j)
    (hlo : 0 ≤ ρ - c) (hhi : ρ - c ≤ B) (m : ℕ) :
    let q := 8 * (N : ℝ) * B
    let u := approx A c f p r d m
    |ρ ^ (1 / k) - (c + u.1) ^ (1 / k)| ≤ 2 * (B * q ^ m) / k ∧
      ∀ i, |(v i) ^ (1 / k) - (u.2 i) ^ (1 / k)| ≤ 4 * (N : ℝ) * (B * q ^ m) / k := by
  intro q u
  have hq : 0 ≤ q := by unfold q; positivity
  have heB : B * q ^ m ≤ B := mul_le_of_le_one_right hb (pow_le_one₀ hq hsmall)
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have hB : B ≤ 1 / 8 := by
    linarith only [hsmall, mul_le_mul_of_nonneg_right hn1 hb]
  have hinit := initial_error hc hb hsmall hv hvp hd hend ha hs hrow hlo hhi
  have hrho : |ρ - c| ≤ B := by rwa [abs_of_nonneg hlo]
  obtain ⟨h1, h2⟩ := approx_error hc hb hsmall hvp hr hcycle hd hend ha hs hrow hrho hinit m
  constructor
  · have he : |ρ - (c + u.1)| ≤ B * q ^ m := by rw [← sub_sub]; exact h1
    have hhalf : 1 / 2 ≤ c + u.1 := by linarith [(abs_le.mp (he.trans heB)).2]
    exact root_error (by linarith) hhalf hk he
  · intro i
    have hi : |v i - u.2 i| ≤ 2 * (N : ℝ) * (B * q ^ m) := h2 i
    have hh := hi.trans (mul_le_mul_of_nonneg_left heB (by positivity))
    have hv1 : 1 / 2 ≤ v i := by linarith only [hsmall, (abs_le.mp (hinit i)).1]
    have hu1 : 1 / 2 ≤ u.2 i := by
      linarith only [hsmall, (abs_le.mp (hinit i)).1, (abs_le.mp hh).2]
    exact (root_error hv1 hu1 hk hi).trans_eq (by ring)

/- 两个不相交的自环。代价 1 和 3 使得所有正特征向量的分量比都为 exp (-k)。 -/
lemma two_cycles :
    ∃ L ε : Matrix (Fin 2) (Fin 2) ℝ, Admissible L ε ∧
      ∀ c : ℝ, 1 ≤ c → c ≤ 2 → ∀ k : ℝ, 0 < k →
        (∃ ρ v, Perron (T L ε c k) ρ v ∧ v 0 = 1 ∧ v 1 ^ (1 / k) = exp (-1)) ∧
        (∀ ρ v, Perron (T L ε c k) ρ v → (v 1 / v 0) ^ (1 / k) = exp (-1)) ∧
        exp (-1) < 1 := by
  let L : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1]
  let ε : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 3, 0]
  refine ⟨L, ε, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [L]
    · intro i
      fin_cases i <;> norm_num [Fin.sum_univ_two, L]
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [ε]
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [L, ε]
  intro c hc _ k hk
  let t := exp (-k)
  have ht : 0 < t := exp_pos _
  have ht3 : exp (-k * 3) = t ^ 3 := by
    rw [show -k * 3 = -k + -k + -k by ring, exp_add, exp_add]
    unfold t
    ring
  have htroot : t ^ (1 / k) = exp (-1) := by
    unfold t
    rw [rpow_def_of_pos (exp_pos _), log_exp]
    congr 1
    field_simp
  have row0 (v : Fin 2 → ℝ) :
      ∑ j, T L ε c k 0 j * v j = c * v 0 + t * v 1 := by
    simp [Fin.sum_univ_two, T, L, ε, t]
  have row1 (v : Fin 2 → ℝ) :
      ∑ j, T L ε c k 1 j * v j = t ^ 3 * v 0 + c * v 1 := by
    simp [Fin.sum_univ_two, T, L, ε, ← ht3]
  refine ⟨?_, ?_, exp_lt_one_iff.mpr (by norm_num)⟩
  · let v : Fin 2 → ℝ := ![1, t]
    refine ⟨c + t ^ 2, v, ⟨by positivity, ?_, ?_⟩, rfl, htroot⟩
    · intro i
      fin_cases i
      · exact one_pos
      · exact ht
    · intro i
      fin_cases i
      · refine (row0 v).trans ?_
        change c * 1 + t * t = (c + t ^ 2) * 1
        ring
      · refine (row1 v).trans ?_
        change t ^ 3 * 1 + c * t = (c + t ^ 2) * t
        ring
  · intro ρ v hp
    have h0 := (row0 v).symm.trans (hp.2.2 0)
    have h1 := (row1 v).symm.trans (hp.2.2 1)
    have hprod : t * (v 1 - t * v 0) * (v 1 + t * v 0) = 0 := by
      linear_combination v 1 * h0 - v 0 * h1
    have hpos : 0 < v 1 + t * v 0 := add_pos (hp.2.1 _) (mul_pos ht (hp.2.1 _))
    have he := (mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hpos.ne')).resolve_left ht.ne'
    rw [show v 1 / v 0 = t from (div_eq_iff (hp.2.1 0).ne').mpr (sub_eq_zero.mp he)]
    exact htroot

end PerronRate

open PerronRate

theorem OMA.solution : type_of% @OMA.S_mo_90430_c2.main := by
  refine ⟨?_, two_cycles⟩
  intro n L ε hn h
  refine ⟨gap_exists hn h, ?_⟩
  intro η hg c hc hc2 k hk ρ v hp B
  obtain ⟨ha, hs⟩ := off_bounds h hg (show 0 < k by linarith)
  obtain ⟨hlo, hhi⟩ := rho_bounds hn h hc hp ha hs
  refine ⟨hlo, hhi, series_error hc hc2 hk hlo hhi, ?_⟩
  intro f p r N d hf hr hcycle hN hd hend hvp q hsmall m
  have hb : 0 ≤ B := hlo.trans hhi
  exact root_approx hc hk hb hN hsmall hp.2.1 hvp hr hcycle hd hend ha hs
    (fun i => row_eq h hp i (f i) (hf i)) hlo hhi m
