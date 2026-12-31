import OMAStatements.S_mo_330294_c2

open OMA.S_mo_330294_c2 Matrix Filter
open scoped Matrix.Norms.L2Operator Topology

namespace ConstrainedFit

variable {n : ℕ} {B C : Family n} {A : Mat}

private lemma det_unit {Y : Mat} (h : A * Y = 1) : IsUnit A.det := by
  apply isUnit_of_mul_isUnit_left (y := Y.det)
  rw [← Matrix.det_mul, h, Matrix.det_one]
  exact isUnit_one

private lemma energy_eq (x : EuclideanSpace ℂ (Fin 4)) :
    energy x.ofLp = ‖x‖ ^ 2 := by
  simp only [energy, EuclideanSpace.norm_sq_eq, Complex.normSq_eq_norm_sq]

private lemma op_bound (R : Mat) (t : ℝ) :
    ‖R‖ ≤ t ↔ 0 ≤ t ∧ ∀ x : Fin 4 → ℂ, energy (R *ᵥ x) ≤ t^2 * energy x := by
  rw [Matrix.cstar_norm_def]
  let T := Matrix.toEuclideanCLM (𝕜 := ℂ) R
  constructor
  · intro h
    refine ⟨(norm_nonneg _).trans h, fun v => ?_⟩
    let x : EuclideanSpace ℂ (Fin 4) := WithLp.toLp 2 v
    have hx : ‖T x‖ ≤ t * ‖x‖ :=
      (T.le_opNorm x).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
    change energy (T x).ofLp ≤ t^2 * energy x.ofLp
    rw [energy_eq, energy_eq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hx _
  · rintro ⟨ht, h⟩
    refine T.opNorm_le_bound ht fun x => ?_
    have hx : energy (T x).ofLp ≤ t^2 * energy x.ofLp := h x.ofLp
    rw [energy_eq, energy_eq, ← mul_pow] at hx
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg ht (norm_nonneg _))).mp hx

private lemma sublevel_iff {r : ℝ} :
    sublevel B C r A ↔ feasible A ∧ cost B C A ≤ r := by
  constructor
  · rintro ⟨hr, Y, t, hY, hsum, ht⟩
    refine ⟨⟨hr, det_unit hY⟩, ?_⟩
    unfold cost
    rw [Matrix.inv_eq_right_inv hY]
    exact (Finset.sum_le_sum fun i _ => (op_bound _ _).mpr (ht i)).trans hsum
  · rintro ⟨ha, h⟩
    exact ⟨ha.1, A⁻¹, fun i => ‖A * B i * A⁻¹ - C i‖,
      Matrix.mul_nonsing_inv A ha.2, h, fun i => (op_bound _ _).mp le_rfl⟩

private lemma minimum_iff :
    minimizes B C A ↔ ∃ r, sublevel B C r A ∧ ∀ s < r, ¬ ∃ X, sublevel B C s X := by
  constructor
  · rintro ⟨ha, h⟩
    refine ⟨cost B C A, sublevel_iff.mpr ⟨ha, le_rfl⟩, ?_⟩
    rintro s hs ⟨X, hX⟩
    obtain ⟨hx, hle⟩ := sublevel_iff.mp hX
    exact hs.not_ge ((h X hx).trans hle)
  · rintro ⟨r, hr, h⟩
    obtain ⟨ha, hle⟩ := sublevel_iff.mp hr
    refine ⟨ha, fun X hx => hle.trans (le_of_not_gt fun hlt => ?_)⟩
    exact h _ hlt ⟨X, sublevel_iff.mpr ⟨hx, le_rfl⟩⟩

private lemma unique_iff :
    (∃! A, minimizes B C A) ↔ ∃ r, ∃! A, sublevel B C r A := by
  constructor
  · rintro ⟨A, ha, hu⟩
    refine ⟨cost B C A, A, sublevel_iff.mpr ⟨ha.1, le_rfl⟩, ?_⟩
    intro X hx
    obtain ⟨hf, hle⟩ := sublevel_iff.mp hx
    exact hu X ⟨hf, fun Y hy => hle.trans (ha.2 Y hy)⟩
  · rintro ⟨r, A, ha, hu⟩
    obtain ⟨hf, hle⟩ := sublevel_iff.mp ha
    refine ⟨A, ⟨hf, ?_⟩, fun X hx => hu X (sublevel_iff.mpr ⟨hx.1, (hx.2 A hf).trans hle⟩)⟩
    intro X hx
    by_contra! h
    have he := hu X (sublevel_iff.mpr ⟨hx, h.le.trans hle⟩)
    exact h.ne (congrArg (cost B C) he)

private lemma cost_zero (ha : feasible A) :
    cost B C A = 0 ↔ ∀ i, A * B i = C i * A := by
  unfold cost
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => norm_nonneg _)]
  constructor
  · intro h i
    have hi := sub_eq_zero.mp (norm_eq_zero.mp (h i (Finset.mem_univ i)))
    rw [← hi, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ha.2, Matrix.mul_one]
  · intro h i _
    rw [h i, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ha.2, Matrix.mul_one, sub_self, norm_zero]

private lemma cost_nonneg (B C : Family n) (A : Mat) : 0 ≤ cost B C A :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

private lemma fit_min (ha : feasible A) (h : ∀ i, A * B i = C i * A) :
    minimizes B C A :=
  ⟨ha, fun X _ => ((cost_zero ha).mpr h).le.trans (cost_nonneg B C X)⟩

private lemma min_fit {X : Mat} (ha : feasible A) (h : ∀ i, A * B i = C i * A)
    (hX : minimizes B C X) : ∀ i, X * B i = C i * X :=
  (cost_zero hX.1).mp (le_antisymm ((hX.2 A ha).trans ((cost_zero ha).mpr h).le)
    (cost_nonneg B C X))

/- 齐次解给出一条可行直线。只需避开行列式的零点。 -/
private lemma perturb_rows {H : Mat} (ha : rows A 1) (hh : rows H 0) (t : ℂ) :
    rows (A + t • H) 1 := by
  rcases ha with ⟨a, b, c, d, e, f⟩
  rcases hh with ⟨g, h, i, j, k, l⟩
  simp only [rows, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, a, b, c, d, g, h, i, j,
    mul_zero, add_zero, true_and]
  constructor
  · rw [add_add_add_comm, ← mul_add, e, k, mul_zero, add_zero]
  · rw [add_add_add_comm, ← mul_add, f, l, mul_zero, add_zero]

private lemma diff_rows {X : Mat} (hx : rows X 1) (ha : rows A 1) : rows (X - A) 0 := by
  rcases hx with ⟨a, b, c, d, e, f⟩
  rcases ha with ⟨g, h, i, j, k, l⟩
  simp only [rows, Matrix.sub_apply, a, b, c, d, g, h, i, j, sub_self, true_and]
  constructor
  · rw [sub_add_sub_comm, e, k, sub_self]
  · rw [sub_add_sub_comm, f, l, sub_self]

private lemma exact_unique (ha : feasible A) (h : ∀ i, A * B i = C i * A) :
    (∃! X, minimizes B C X) ↔
      ∀ H : Mat, rows H 0 → (∀ i, H * B i = C i * H) → H = 0 := by
  constructor
  · intro hu H hr hH
    have hc : Continuous fun t : ℂ => (A + t • H).det :=
      (continuous_const.add (continuous_id.smul continuous_const)).matrix_det
    have h0 : (A + (0 : ℂ) • H).det ≠ 0 := by simpa using ha.2.ne_zero
    have he : ∀ᶠ t in 𝓝[≠] (0 : ℂ), (A + t • H).det ≠ 0 :=
      hc.continuousAt.continuousWithinAt.eventually (eventually_ne_nhds h0)
    obtain ⟨t, ht, ht'⟩ := (he.and self_mem_nhdsWithin).exists
    have hf : feasible (A + t • H) := ⟨perturb_rows ha.1 hr t, isUnit_iff_ne_zero.mpr ht⟩
    have heq : A + t • H = A := by
      apply hu.unique _ (fit_min ha h)
      apply fit_min hf
      intro i
      rw [add_mul, smul_mul_assoc, mul_add, mul_smul_comm, h, hH]
    have hz : t • H = 0 := add_left_cancel (heq.trans (add_zero A).symm)
    exact (smul_eq_zero.mp hz).resolve_left ht'
  · intro hk
    refine ⟨A, fit_min ha h, fun X hx => sub_eq_zero.mp (hk (X - A) (diff_rows hx.1.1 ha.1) ?_)⟩
    intro i
    rw [sub_mul, mul_sub, min_fit ha h hx, h]

/- 在不改动第 1 和第 4 行的前提下，缩放第 2 行。 -/
private def D (t : ℂ) : Mat :=
  Matrix.diagonal fun i => if i = 1 then t else 1

private lemma D_feasible {t : ℂ} (ht : t ≠ 0) : feasible (D t) := by
  constructor
  · simp [rows, D]
  · unfold D
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    split <;> simp_all only [ne_eq, not_false_eq_true, one_ne_zero]

private def E : Mat := Matrix.single 1 0 1

private lemma scale_E (t a : ℂ) (ht : t ≠ 0) :
    D t * (1 + a • E) * (D t)⁻¹ - 1 = t • (a • E) := by
  have h : D t * E = (t • E) * D t := by
    ext i j
    unfold D E
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, Matrix.single_apply]
    by_cases hij : (1 : Fin 4) = i ∧ (0 : Fin 4) = j
    · rcases hij with ⟨rfl, rfl⟩
      simp
    · simp [hij]
  rw [mul_add, mul_one, mul_smul_comm, h, add_mul, smul_mul_assoc, smul_mul_assoc,
    smul_mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (D_feasible ht).2, mul_one,
    add_sub_cancel_left, smul_comm a t]

private lemma small_scale {ε : ℝ} (he : 0 < ε) (b : ℝ) (hb : 0 ≤ b) :
    ∃ t : ℂ, t ≠ 0 ∧ ‖t‖ * b < ε := by
  have hp : 0 < ε / (b + 1) := by positivity
  refine ⟨((ε / (b + 1) : ℝ) : ℂ), Complex.ofReal_ne_zero.mpr hp.ne', ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  calc
    _ < ε / (b + 1) * (b + 1) := mul_lt_mul_of_pos_left (lt_add_one b) hp
    _ = ε := div_mul_cancel₀ _ (by positivity)

private lemma not_attained (hn : 0 < n) {δ : ℝ} (hd : 0 < δ) :
    ∃ B C : Family n, (∀ i, C i = 1 ∧ ‖B i - C i‖ < δ) ∧
      (∀ ε : ℝ, 0 < ε → ∃ A, feasible A ∧ cost B C A < ε) ∧
      ¬ ∃ A, minimizes B C A := by
  obtain ⟨a, ha, hsmall⟩ := small_scale hd ‖E‖ (norm_nonneg _)
  let U : Family n := fun _ => 1 + a • E
  let V : Family n := fun _ => 1
  have hinf : ∀ ε : ℝ, 0 < ε → ∃ A, feasible A ∧ cost U V A < ε := by
    intro ε he
    obtain ⟨t, ht, hl⟩ := small_scale he (∑ _i : Fin n, ‖a • E‖)
      (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    refine ⟨D t, D_feasible ht, ?_⟩
    unfold cost U V
    simp only [scale_E t a ht, norm_smul, ← Finset.mul_sum] at hl ⊢
    exact hl
  refine ⟨U, V, fun i => ⟨rfl, ?_⟩, hinf, ?_⟩
  · change ‖(1 : Mat) + a • E - 1‖ < δ
    rw [add_sub_cancel_left, norm_smul]
    exact hsmall
  · rintro ⟨A, hA⟩
    have hz : cost U V A = 0 := by
      refine le_antisymm (le_of_not_gt fun h => ?_) (cost_nonneg _ _ _)
      obtain ⟨X, hx, hlt⟩ := hinf _ h
      exact hlt.not_ge (hA.2 X hx)
    have h := (cost_zero hA.1).mp hz ⟨0, hn⟩
    change A * (1 + a • E) = 1 * A at h
    rw [one_mul] at h
    have h' := congrArg (fun X : Mat => A⁻¹ * X) h
    simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hA.1.2, one_mul] at h'
    have he := congrArg (fun X : Mat => X 1 0) h'
    simp [E, ha] at he

/- P 的第 i 行是第 σ(i) 个坐标向量。 -/
private def P (σ : Equiv.Perm (Fin 4)) : Mat :=
  Matrix.of fun i j => if σ i = j then 1 else 0

private lemma P_feasible {σ : Equiv.Perm (Fin 4)} (h0 : σ 0 = 0) (h3 : σ 3 = 3) :
    feasible (P σ) := by
  constructor
  · simp [rows, P, h0, h3]
  · apply det_unit (Y := P σ.symm)
    ext i j
    simp only [Matrix.mul_apply, P, Matrix.of_apply, ite_mul, zero_mul, one_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Equiv.symm_apply_apply, Matrix.one_apply]

private def stay : Equiv.Perm (Fin 4) := Equiv.refl _

/- S stay z 是超对角元均为 z 的移位矩阵。S σ z 同时置换行和列。 -/
private def S {α : Type} [Zero α] (σ : Equiv.Perm (Fin 4)) (z : α) :
    Matrix (Fin 4) (Fin 4) α :=
  Matrix.of fun i j => if (σ.symm i).val + 1 = (σ.symm j).val then z else 0

private lemma P_fit (σ : Equiv.Perm (Fin 4)) (z : ℂ) :
    P σ * S σ z = S stay z * P σ := by
  ext i j
  have hl : (P σ * S σ z) i j = S σ z (σ i) j := by
    simp only [Matrix.mul_apply, P, Matrix.of_apply, ite_mul, zero_mul, one_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hr : (S stay z * P σ) i j = S stay z i (σ.symm j) := by
    simp only [Matrix.mul_apply, P, Matrix.of_apply, ← Equiv.eq_symm_apply,
      mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hl, hr]
  change (if (σ.symm (σ i)).val + 1 = (σ.symm j).val then z else 0) =
    (if i.val + 1 = (σ.symm j).val then z else 0)
  rw [σ.symm_apply_apply]

/- 两个外侧行之和为零。用移位方程依次推出第 2、3、4 行为零，再回代。 -/
private lemma shift_kernel {H X : Mat} {z : ℂ} (hz : z ≠ 0) (hr : rows H 0)
    (he : H * X = S stay z * H) : H = 0 := by
  have h03 : ∀ j, H 0 j + H 3 j = 0 := by
    rcases hr with ⟨a, b, c, d, e, f⟩
    intro j
    fin_cases j <;> simp [a, b, c, d, e, f]
  have h1 (j : Fin 4) : H 1 j = 0 := by
    have h : (H * X) 0 j + (H * X) 3 j = 0 := by
      simp only [Matrix.mul_apply, ← Finset.sum_add_distrib, ← add_mul, h03, zero_mul,
        Finset.sum_const_zero]
    rw [he] at h
    norm_num [S, stay, Matrix.mul_apply, Fin.sum_univ_four, hz] at h
    exact h
  have h2 (j : Fin 4) : H 2 j = 0 := by
    have h := congrArg (fun M : Mat => M 1 j) he
    norm_num [S, stay, Matrix.mul_apply, Fin.sum_univ_four, hz, h1] at h
    exact h
  have h3 (j : Fin 4) : H 3 j = 0 := by
    have h := congrArg (fun M : Mat => M 2 j) he
    norm_num [S, stay, Matrix.mul_apply, Fin.sum_univ_four, hz, h2] at h
    exact h
  have h0 (j : Fin 4) : H 0 j = 0 := by simpa [h3] using h03 j
  ext i j
  fin_cases i <;> simp [h0, h1, h2, h3]

private lemma unique_data (hn : 0 < n) {σ : Equiv.Perm (Fin 4)}
    (h0 : σ 0 = 0) (h3 : σ 3 = 3) {z : ℂ} (hz : z ≠ 0) :
    let U : Family n := fun _ => S σ z
    let V : Family n := fun _ => S stay z
    minimizes U V (P σ) ∧ ∀ X, minimizes U V X → X = P σ := by
  intro U V
  have hf := P_feasible h0 h3
  have he : ∀ i, P σ * U i = V i * P σ := fun _ => P_fit σ z
  have hu := (exact_unique hf he).mpr (fun _ hr h => shift_kernel hz hr (h ⟨0, hn⟩))
  exact ⟨fit_min hf he, fun _ hx => hu.unique hx (fit_min hf he)⟩

private lemma small_entry (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) (z : ℂ) :
    ‖S σ z i j‖ ≤ ‖z‖ := by
  simp only [S, Matrix.of_apply]
  split
  · exact le_rfl
  · rw [norm_zero]
    exact norm_nonneg _

private lemma early {a : ℚ} {k : ℕ} (h : ‖(a : ℂ)‖ ≤ 1 / ((k : ℝ) + 1))
    (σ : Equiv.Perm (Fin 4)) : approx k 0 (S σ (a : ℂ)) := by
  intro i j
  simpa using (small_entry σ i j (a : ℂ)).trans h

private lemma late (a : ℚ) (k : ℕ) (σ : Equiv.Perm (Fin 4)) :
    approx k (S σ (a, 0)) (S σ (a : ℂ)) := by
  intro i j
  simp only [S, Matrix.of_apply]
  split <;> simp <;> positivity

private lemma small_rat (k : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ a : ℚ, (a : ℂ) ≠ 0 ∧ ‖(a : ℂ)‖ ≤ δ / 2 ∧ ‖(a : ℂ)‖ ≤ 1 / ((k : ℝ) + 1) := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min (half_pos hd)
    (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity))
  refine ⟨1 / ((m : ℚ) + 1), ?_, ?_⟩
  · push_cast
    exact div_ne_zero one_ne_zero (by exact_mod_cast (show (m : ℕ) + 1 ≠ 0 by omega))
  · have he : ‖((1 / ((m : ℚ) + 1) : ℚ) : ℂ)‖ = 1 / ((m : ℝ) + 1) := by
      rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
      push_cast
      rw [abs_of_pos (by positivity)]
    rw [he]
    exact le_min_iff.mp hm.le

/- 前 k+1 次回答全为零，随后返回精确有理数据。 -/
private lemma nearby (hn : 0 < n) {δ : ℝ} (hd : 0 < δ) (k : ℕ)
    {σ : Equiv.Perm (Fin 4)} (h0 : σ 0 = 0) (h3 : σ 3 = 3) :
    ∃ (p : Input n) (B C : Family n), instanceOf δ p B C ∧
      (∀ j ≤ k, (0 : Input n) j = p j) ∧
      minimizes B C (P σ) ∧ ∀ X, minimizes B C X → X = P σ := by
  obtain ⟨a, ha, hd', hk⟩ := small_rat k hd
  let U : Family n := fun _ => S σ (a : ℂ)
  let V : Family n := fun _ => S stay (a : ℂ)
  let p : Input n := fun j => if j ≤ k then 0 else fun _ => (S σ (a, 0), S stay (a, 0))
  have hu := unique_data hn h0 h3 ha
  refine ⟨p, U, V, ⟨?_, ?_, ⟨_, hu.1⟩⟩, ?_, hu⟩
  · intro j i
    by_cases hj : j ≤ k
    · have hb : ‖(a : ℂ)‖ ≤ 1 / ((j : ℝ) + 1) :=
        hk.trans (one_div_le_one_div_of_le (by positivity)
          (add_le_add_left (Nat.cast_le.mpr hj) 1))
      simp only [p, if_pos hj]
      exact ⟨early hb _, early hb _⟩
    · simp only [p, if_neg hj]
      exact ⟨late _ _ _, late _ _ _⟩
  · intro i u v
    have hu' : ‖U i u v‖ ≤ δ / 2 := (small_entry _ _ _ _).trans hd'
    have hv' : ‖V i u v‖ ≤ δ / 2 := (small_entry _ _ _ _).trans hd'
    exact (norm_sub_le _ _).trans ((add_le_add hu' hv').trans_eq (add_halves δ))
  · intro j hj
    simp [p, hj]

private def flip : Equiv.Perm (Fin 4) := Equiv.swap 1 2

private lemma zero_instance {δ : ℝ} (hd : 0 < δ) :
    instanceOf δ (0 : Input n) 0 0 := by
  refine ⟨?_, ?_, P stay, fit_min (P_feasible (σ := stay) rfl rfl) ?_⟩
  · intro k i
    simp [approx]
    positivity
  · intro i u v
    simpa using hd.le
  · simp

private lemma zero_not_unique (n : ℕ) :
    ¬ ∃! A, minimizes (0 : Family n) 0 A := by
  intro h
  have he : P stay = P flip :=
    h.unique (fit_min (P_feasible (σ := stay) rfl rfl) (by simp))
      (fit_min (P_feasible (σ := flip) (by decide) (by decide)) (by simp))
  have h11 := congrArg (fun A : Mat => A 1 1) he
  simp [P, stay, flip] at h11

private lemma no_solver (hn : 0 < n) {δ : ℝ} (hd : 0 < δ) : ¬ solver n δ := by
  rintro ⟨f, hf, hc⟩
  obtain ⟨k, hk⟩ := hf 3 0 0 0 (zero_instance hd)
  have both (σ : Equiv.Perm (Fin 4)) (h0 : σ 0 = 0) (h3 : σ 3 = 3) :
      approx 3 (f 3 0) (P σ) := by
    obtain ⟨p, B, C, hp, hpref, _, hu⟩ := nearby hn hd k h0 h3
    obtain ⟨A, ha, happrox⟩ := hc p B C hp
    rw [hk p B C hp hpref, ← hu A ha]
    exact happrox 3
  have h1 := both stay rfl rfl 1 1
  have h2 := both flip (by decide) (by decide) 1 1
  let z := ((f 3 0 1 1).1 : ℂ) + ((f 3 0 1 1).2 : ℂ) * Complex.I
  have ha : ‖z - 1‖ ≤ 1 / 4 := by
    norm_num [P, stay, z] at h1 ⊢
    exact h1
  have hb : ‖z‖ ≤ 1 / 4 := by
    norm_num [P, flip, z, show (2 : Fin 4) ≠ 1 by decide] at h2 ⊢
    exact h2
  have h := norm_sub_le z (z - 1)
  rw [sub_sub_cancel, norm_one] at h
  linarith

private lemma no_test (hn : 0 < n) {δ : ℝ} (hd : 0 < δ) : ¬ uniquenessTest n δ := by
  rintro ⟨f, hf, hc⟩
  obtain ⟨k, hk⟩ := hf 0 0 0 (zero_instance hd)
  obtain ⟨p, B, C, hp, hpref, ha, hu⟩ := nearby hn hd k (σ := stay) rfl rfl
  apply zero_not_unique n
  apply (hc 0 0 0 (zero_instance hd)).mp
  rw [hk p B C hp hpref]
  exact (hc p B C hp).mpr ⟨P stay, ha, hu⟩

end ConstrainedFit

open ConstrainedFit

theorem OMA.solution : type_of% @OMA.S_mo_330294_c2.main := by
  exact ⟨fun _ _ _ _ => minimum_iff, fun _ _ _ => unique_iff,
    fun _ _ _ _ => exact_unique, fun _ hn _ hd => not_attained hn hd,
    fun _ hn _ hd => no_solver hn hd,
    fun _ hn _ hd => no_test hn hd⟩
