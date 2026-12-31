import OMAStatements.S_oeis_a330607_c2

/-!
正交矩阵计数部分改编自 open-math-agents 的 proofs/oeis-a330607.lean
（@ivillar）和 proofs/oeis-a071304.lean（@Dugongue）。
通过反射把任意单位向量变换为首个基向量，固定首行后的矩阵数等于低一阶
正交矩阵数。全列公式另用两个新增坐标的计数及二步归纳证明。
-/

namespace OMA.P_oeis_a330607_c2

open Matrix

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- Orthogonal `n x n` matrices. -/
def oG (K : Type) [Field K] [Fintype K] [DecidableEq K] (n : ℕ) : Finset (Matrix (Fin n) (Fin n) K) :=
  Finset.univ.filter (fun M => M * Mᵀ = 1)

/-- Unit vectors. -/
def sph (K : Type) [Field K] [Fintype K] [DecidableEq K] (n : ℕ) : Finset (Fin n → K) :=
  Finset.univ.filter (fun x => x ⬝ᵥ x = 1)

/-- The reflection along `w`. -/
def o_refl {m : ℕ} (w : Fin m → K) : Matrix (Fin m) (Fin m) K :=
  1 - (2 / (w ⬝ᵥ w)) • vecMulVec w w

omit [Fintype K] [DecidableEq K] in
theorem o_refl_transpose {m : ℕ} (w : Fin m → K) : (o_refl w)ᵀ = o_refl w := by
  simp [o_refl, transpose_sub, transpose_smul]

omit [Fintype K] [DecidableEq K] in
theorem o_refl_orth {m : ℕ} (w : Fin m → K) (hw : w ⬝ᵥ w ≠ 0) : o_refl w * (o_refl w)ᵀ = 1 := by
  rw [o_refl_transpose]
  have hV : vecMulVec w w * vecMulVec w w = (w ⬝ᵥ w) • vecMulVec w w := by
    rw [vecMulVec_mul_vecMulVec, vecMulVec_smul]
  set c : K := 2 / (w ⬝ᵥ w) with hc
  have hcc : c * c * (w ⬝ᵥ w) = 2 * c := by rw [hc]; field_simp
  unfold o_refl
  rw [← hc, sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, smul_mul_smul_comm, hV, smul_smul,
    hcc]
  rw [two_mul, add_smul]
  abel

omit [Fintype K] [DecidableEq K] in
theorem o_refl_row0 {n : ℕ} (h2 : (2 : K) ≠ 0) (v : Fin (n + 1) → K) (hv : v ⬝ᵥ v = 1)
    (hw : (Pi.single 0 1 - v) ⬝ᵥ (Pi.single 0 1 - v) ≠ 0) :
    o_refl (Pi.single 0 1 - v) 0 = v := by
  set e : Fin (n + 1) → K := Pi.single 0 1 with he
  have hee : e ⬝ᵥ e = 1 := by simp [he]
  have hev : e ⬝ᵥ v = v 0 := by simp [he]
  have hve : v ⬝ᵥ e = v 0 := by simp [he]
  have hww : (e - v) ⬝ᵥ (e - v) = 2 * (1 - v 0) := by
    simp only [sub_dotProduct, dotProduct_sub, hee, hev, hve, hv]; ring
  have h1 : (1 : K) - v 0 ≠ 0 := by
    intro h; apply hw; rw [hww, h, mul_zero]
  have hw0 : (e - v) 0 = 1 - v 0 := by simp [he]
  funext j
  simp only [o_refl, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, hww, hw0]
  have key : 2 / (2 * (1 - v 0)) * ((1 - v 0) * (e - v) j) = (e - v) j := by
    field_simp
  rw [key]
  by_cases hj : j = 0
  · subst hj; simp [he]
  · simp [he, hj, Ne.symm hj]

omit [Fintype K] [DecidableEq K] in
theorem o_refl_row0' {n : ℕ} (h2 : (2 : K) ≠ 0) (v : Fin (n + 1) → K) (hv : v ⬝ᵥ v = 1)
    (hw : (Pi.single 0 1 + v) ⬝ᵥ (Pi.single 0 1 + v) ≠ 0) :
    o_refl (Pi.single 0 1 + v) 0 = -v := by
  set e : Fin (n + 1) → K := Pi.single 0 1 with he
  have hee : e ⬝ᵥ e = 1 := by simp [he]
  have hev : e ⬝ᵥ v = v 0 := by simp [he]
  have hve : v ⬝ᵥ e = v 0 := by simp [he]
  have hww : (e + v) ⬝ᵥ (e + v) = 2 * (1 + v 0) := by
    simp only [add_dotProduct, dotProduct_add, hee, hev, hve, hv]; ring
  have h1 : (1 : K) + v 0 ≠ 0 := by
    intro h; apply hw; rw [hww, h, mul_zero]
  have hw0 : (e + v) 0 = 1 + v 0 := by simp [he]
  funext j
  simp only [o_refl, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, hww, hw0]
  have key : 2 / (2 * (1 + v 0)) * ((1 + v 0) * (e + v) j) = (e + v) j := by
    field_simp
  rw [key]
  by_cases hj : j = 0
  · subst hj; simp [he]
  · simp [he, hj, Ne.symm hj]

omit [Fintype K] [DecidableEq K] in
theorem o_row_mul {m : ℕ} (A B : Matrix (Fin m) (Fin m) K) (i : Fin m) : (A * B) i = A i ᵥ* B := by
  funext j; simp [Matrix.mul_apply, vecMul, dotProduct]

omit [Fintype K] [DecidableEq K] in
theorem o_one_row {m : ℕ} (i : Fin m) : (1 : Matrix (Fin m) (Fin m) K) i = Pi.single i 1 := by
  funext j; simp [Matrix.one_apply, Pi.single_apply, eq_comm]

theorem o_trans_exists {n : ℕ} (h2 : (2 : K) ≠ 0) (v : Fin (n + 1) → K) (hv : v ⬝ᵥ v = 1) :
    ∃ R : Matrix (Fin (n + 1)) (Fin (n + 1)) K, R * Rᵀ = 1 ∧ R 0 = v := by
  set e : Fin (n + 1) → K := Pi.single 0 1 with he
  have hee : e ⬝ᵥ e = 1 := by simp [he]
  have hev : e ⬝ᵥ v = v 0 := by simp [he]
  have hve : v ⬝ᵥ e = v 0 := by simp [he]
  have hsum : (e - v) ⬝ᵥ (e - v) + (e + v) ⬝ᵥ (e + v) = 4 := by
    simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add, hee, hev, hve, hv]
    ring
  by_cases hw : (e - v) ⬝ᵥ (e - v) = 0
  · have hu : (e + v) ⬝ᵥ (e + v) ≠ 0 := by
      rw [hw, zero_add] at hsum; rw [hsum]
      intro h4; apply h2
      have : (4 : K) = 2 * 2 := by norm_num
      rw [this] at h4
      exact (mul_self_eq_zero.1 h4)
    refine ⟨-o_refl (e + v), ?_, ?_⟩
    · rw [transpose_neg, neg_mul_neg]; exact o_refl_orth _ hu
    · rw [show (-o_refl (e + v)) 0 = -(o_refl (e + v) 0) from rfl, o_refl_row0' h2 v hv hu, neg_neg]
  · exact ⟨o_refl (e - v), o_refl_orth _ hw, o_refl_row0 h2 v hv hw⟩


theorem o_fiber_eq {n : ℕ} (h2 : (2 : K) ≠ 0) (v : Fin (n + 1) → K) (hv : v ⬝ᵥ v = 1) :
    ((oG K (n + 1)).filter (fun M => M 0 = v)).card =
      ((oG K (n + 1)).filter (fun M => M 0 = Pi.single 0 1)).card := by
  obtain ⟨R, hR, hR0⟩ := o_trans_exists h2 v hv
  have hR' : Rᵀ * R = 1 := mul_eq_one_comm.1 hR
  apply Finset.card_nbij' (fun M => M * Rᵀ) (fun M => M * R)
  · intro M hM
    simp only [Finset.mem_coe, oG, Finset.mem_filter, Finset.mem_univ, true_and] at hM ⊢
    obtain ⟨hM1, hM2⟩ := hM
    refine ⟨?_, ?_⟩
    · rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Rᵀ, hR',
        Matrix.one_mul, hM1]
    · rw [o_row_mul, hM2, ← hR0, ← o_row_mul, hR, o_one_row]
  · intro M hM
    simp only [Finset.mem_coe, oG, Finset.mem_filter, Finset.mem_univ, true_and] at hM ⊢
    obtain ⟨hM1, hM2⟩ := hM
    refine ⟨?_, ?_⟩
    · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc R, hR, Matrix.one_mul, hM1]
    · rw [o_row_mul, hM2, single_vecMul, one_smul, ← hR0]; rfl
  · intro M _
    simp only
    rw [Matrix.mul_assoc, hR', Matrix.mul_one]
  · intro M _
    simp only
    rw [Matrix.mul_assoc, hR, Matrix.mul_one]


/-- The block matrix `diag(1, A)`. -/
def bext {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of (Fin.cons (Fin.cons (1 : K) (0 : Fin n → K)) (fun i => Fin.cons (0 : K) (A i)))

omit [Fintype K] [DecidableEq K] in
theorem bext_00 {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : bext A 0 0 = 1 := by simp [bext]
omit [Fintype K] [DecidableEq K] in
theorem bext_0s {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (j : Fin n) : bext A 0 j.succ = 0 := by
  simp [bext]
omit [Fintype K] [DecidableEq K] in
theorem bext_s0 {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (i : Fin n) : bext A i.succ 0 = 0 := by
  simp [bext]
omit [Fintype K] [DecidableEq K] in
theorem bext_ss {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) : bext A i.succ j.succ = A i j := by
  simp [bext]

theorem o_block_card {n : ℕ} :
    ((oG K (n + 1)).filter (fun M => M 0 = Pi.single 0 1)).card = (oG K n).card := by
  have col0 : ∀ M : Matrix (Fin (n + 1)) (Fin (n + 1)) K, M * Mᵀ = 1 → M 0 = Pi.single 0 1 →
      ∀ i : Fin n, M i.succ 0 = 0 := by
    intro M h1 h2 i
    have := congrFun (congrFun h1 i.succ) 0
    rw [Matrix.mul_apply] at this
    simp only [transpose_apply, h2, Matrix.one_apply, Fin.succ_ne_zero, if_false] at this
    simpa [Pi.single_apply] using this
  apply Finset.card_nbij' (fun M => M.submatrix Fin.succ Fin.succ) bext
  · intro M hM
    simp only [Finset.mem_coe, oG, Finset.mem_filter, Finset.mem_univ, true_and] at hM ⊢
    obtain ⟨h1, h2⟩ := hM
    ext i j
    have := congrFun (congrFun h1 i.succ) j.succ
    rw [Matrix.mul_apply, Fin.sum_univ_succ] at this
    simp only [transpose_apply, col0 M h1 h2, zero_mul, zero_add, Matrix.one_apply,
      Fin.succ_inj] at this
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa using this
  · intro A hA
    simp only [Finset.mem_coe, oG, Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
    refine ⟨?_, ?_⟩
    · ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [bext_00, bext_0s]
      · simp [bext_00, bext_0s, bext_s0, (Fin.succ_ne_zero j').symm]
      · simp [bext_00, bext_0s, bext_s0, Fin.succ_ne_zero i']
      · have := congrFun (congrFun hA i') j'
        rw [Matrix.mul_apply] at this
        simp only [transpose_apply] at this
        simp [bext_s0, bext_ss, this, Matrix.one_apply]
    · funext j
      refine Fin.cases ?_ (fun j' => ?_) j
      · simp [bext_00]
      · simp [bext_0s, Fin.succ_ne_zero j']
  · intro M hM
    simp only [Finset.mem_coe, oG, Finset.mem_filter, Finset.mem_univ, true_and] at hM
    obtain ⟨h1, h2⟩ := hM
    ext i j
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · rw [bext_00, h2]; simp
    · rw [bext_0s, h2]; simp [Fin.succ_ne_zero j']
    · rw [bext_s0, col0 M h1 h2 i']
    · rw [bext_ss]; rfl
  · intro A _
    ext i j
    simp [bext_ss]

theorem oG_succ {n : ℕ} (h2 : (2 : K) ≠ 0) :
    (oG K (n + 1)).card = (sph K (n + 1)).card * (oG K n).card := by
  have H : ∀ M ∈ oG K (n + 1), M 0 ∈ sph K (n + 1) := by
    intro M hM
    simp only [oG, sph, Finset.mem_filter, Finset.mem_univ, true_and] at hM ⊢
    have := congrFun (congrFun hM 0) 0
    rw [Matrix.mul_apply] at this
    simpa [dotProduct] using this
  rw [Finset.card_eq_sum_card_fiberwise H]
  have : ∀ v ∈ sph K (n + 1), ((oG K (n + 1)).filter (fun M => M 0 = v)).card = (oG K n).card := by
    intro v hv
    simp only [sph, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rw [o_fiber_eq h2 v hv, o_block_card]
  rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]


local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

theorem ncard_oG (n : ℕ) : {M : Matrix (Fin n) (Fin n) (ZMod 5) | M * M.transpose = 1}.ncard =
    (oG (ZMod 5) n).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext M
  simp [oG]
theorem oG_ne (n : ℕ) : (oG (ZMod 5) n).card ≠ 0 := by
  apply Finset.card_ne_zero.mpr
  exact ⟨1, by simp [oG]⟩

open OMA.S_oeis_a330607_c2

theorem ratio (n : ℕ) (hn : 2 ≤ n) :
    (T n 1 : ℚ) = A071304 n / A071304 (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have ht : T (m + 1) 1 = (sph (ZMod 5) (m + 1)).card := by
    simp only [T, sph, sq, dotProduct]
    rfl
  have hpos : ((oG (ZMod 5) m).card : ℚ) ≠ 0 := by exact_mod_cast oG_ne m
  unfold A071304
  rw [Nat.add_sub_cancel, ncard_oG, ncard_oG, oG_succ (by decide : (2 : ZMod 5) ≠ 0), ht]
  push_cast
  field_simp

-- 两个新增坐标的平方和在零处有九个原像，在其余各处有四个。
set_option maxHeartbeats 800000 in
theorem pairs (t : ZMod 5) :
    (∑ a : ZMod 5, ∑ b : ZMod 5, if a ^ 2 + b ^ 2 = t then 1 else 0 : ℕ) =
      5 * (if t = 0 then 1 else 0) + 4 := by
  revert t
  decide +kernel

theorem splitSum (n : ℕ) (f : ZMod 5 → ℕ) :
    (∑ x : Fin (n + 1) → ZMod 5, f (∑ i, x i ^ 2)) =
    ∑ a : ZMod 5, ∑ x : Fin n → ZMod 5, f (a ^ 2 + ∑ i, x i ^ 2) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ZMod 5)).sum_comp, Fintype.sum_prod_type]
  simp [Fin.sum_univ_succ]

theorem step (n : ℕ) (k : ZMod 5) : T (n + 2) k = 5 * T n k + 4 * 5 ^ n := by
  simp only [T, Finset.card_filter]
  rw [splitSum (n + 1) (fun s => if s = k then 1 else 0)]
  simp_rw [show ∀ a : ZMod 5, (∑ x : Fin (n + 1) → ZMod 5,
      if a ^ 2 + (∑ i, x i ^ 2) = k then 1 else 0 : ℕ) =
      ∑ b : ZMod 5, ∑ x : Fin n → ZMod 5,
        if a ^ 2 + (b ^ 2 + ∑ i, x i ^ 2) = k then 1 else 0 from
      fun a => splitSum n (fun s => if a ^ 2 + s = k then 1 else 0)]
  have h (s : ZMod 5) :
      (∑ a : ZMod 5, ∑ b : ZMod 5, if a ^ 2 + (b ^ 2 + s) = k then 1 else 0 : ℕ) =
      5 * (if s = k then 1 else 0) + 4 := by
    simpa only [eq_sub_iff_add_eq, add_assoc, sub_eq_zero, eq_comm (a := k)] using pairs (k - s)
  have swap (f : ZMod 5 → ZMod 5 → (Fin n → ZMod 5) → ℕ) :
      (∑ a, ∑ b, ∑ x, f a b x) = ∑ x, ∑ a, ∑ b, f a b x := by
    simp_rw [show ∀ a, (∑ b, ∑ x, f a b x) = ∑ x, ∑ b, f a b x from
      fun a => Finset.sum_comm]
    exact Finset.sum_comm
  rw [swap (fun a b x => if a ^ 2 + (b ^ 2 + ∑ i, x i ^ 2) = k then 1 else 0)]
  simp_rw [h]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp [ZMod.card, mul_comm]

theorem diff (n : ℕ) (k : ZMod 5) :
    (T n k : ℚ) - T n 1 = 5 ^ (n / 2) * ((T (n % 2) k : ℚ) - T (n % 2) 1) := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num
  | one => norm_num
  | more n ih _ =>
    rw [step, step, show (n + 2) / 2 = n / 2 + 1 by omega,
      show (n + 2) % 2 = n % 2 by omega, pow_succ]
    push_cast
    linear_combination 5 * ih

end OMA.P_oeis_a330607_c2

open OMA.P_oeis_a330607_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a330607_c2.main := by
  refine ⟨step, fun n hn => ⟨ratio n hn, fun k => ?_⟩⟩
  rw [← ratio n hn, ← diff n k]
  ring
