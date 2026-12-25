import OMAStatements.S_mo_231371
import Mathlib

-- Problem: mo-231371
-- Upstream: https://mathoverflow.net/questions/231371
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)
-- C splits a sum at a cutoff, G is the divisor-sum identity for a row of F d l, O is orthogonality of characters.
open Finset OMA.S_mo_231371

lemma C (f : ℕ → ℂ) {n : ℕ} (k : ℕ) (h : ∀ i, n < i → f i = 0) :
    ∑ i ∈ Icc 1 k, f i + ∑ i ∈ Icc (k+1) n, f i = ∑ i ∈ Icc 1 n, f i := by
  induction k with
  | zero => simp
  | succ k j =>
    rw [← j, sum_Icc_succ_top (by simp), add_assoc]
    by_cases l : k+1 ≤ n
    · rw [← add_sum_Ioc_eq_sum_Icc l, Icc_add_one_left_eq_Ioc]
    · simp [h (k+1) (by omega), Icc_eq_empty l, Icc_eq_empty (show ¬ k+1+1 ≤ n by omega)]

lemma G {f g : ℕ → ℂ} (h : ∀ m, 1 ≤ m → (∑ d ∈ Icc 1 m, if d ∣ m then f d else 0) = g m) {n : ℕ} (p : 0 < n) (c : ℂ) (d : ℕ) :
    ∑ l ∈ Icc 1 n, (if d*l ∣ n then c * f l else 0) = if d ∣ n then c * g (n/d) else 0 := by
  split_ifs with k
  · have q := Nat.div_pos (Nat.le_of_dvd p k) (Nat.pos_of_dvd_of_pos k p)
    rw [← h _ q, sum_subset (Icc_subset_Icc_right (n.div_le_self d)) fun x a b => if_neg fun c => b (mem_Icc.2 ⟨(mem_Icc.1 a).1, Nat.le_of_dvd q c⟩)]
    simp [mul_sum, Nat.dvd_div_iff_mul_dvd k]
  · exact sum_eq_zero fun l _ => if_neg fun c => k (dvd_of_mul_right_dvd c)

lemma O (a b : ℕ → ℂ) (X w : ℕ) :
    ∫ β in (0 : ℝ)..1, (∑ n ∈ Icc 1 X, a n * eChar (n*β)) *
      starRingEnd ℂ (∑ m ∈ Icc 1 (X+w), b m * eChar (m*β)) * eChar (w*β) =
      ∑ n ∈ Icc 1 X, a n * starRingEnd ℂ (b (n+w)) := by
  have k (n m : ℕ) : ∫ β in (0 : ℝ)..1, a n * eChar (n*β) * starRingEnd ℂ (b m * eChar (m*β)) * eChar (w*β)
      = if n+w = m then a n * starRingEnd ℂ (b m) else 0 := by
    have (β : ℝ) : a n * eChar (n*β) * starRingEnd ℂ (b m * eChar (m*β)) * eChar (w*β)
      = a n * starRingEnd ℂ (b m) * Complex.exp (((n+w-m : ℤ) : ℂ)*(2*Real.pi*Complex.I)*β) := by
      simp only [eChar, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
      rw [show ∀ x y z u v : ℂ, x*y*(z*u)*v=x*z*(y*u*v) by intros; ring, ← Complex.exp_add, ← Complex.exp_add]
      push_cast
      ring_nf
    simp_rw [this, intervalIntegral.integral_const_mul]
    split_ifs with h
    · simp [← h]
    · have : (n+w-m : ℤ) ≠ 0 := by omega
      generalize (n+w-m : ℤ) = z at *
      rw [integral_exp_mul_complex (by simp [*, Real.pi_ne_zero])]
      simp [Complex.exp_int_mul_two_pi_mul_I]
  simp_rw [map_sum, sum_mul_sum, sum_mul]
  have c : Continuous eChar := by unfold eChar; fun_prop
  rw [intervalIntegral.integral_finsetSum fun _ _ => Continuous.intervalIntegrable (by fun_prop) ..]
  refine sum_congr rfl fun n h => ?_
  rw [intervalIntegral.integral_finsetSum fun _ _ => Continuous.intervalIntegrable (by fun_prop) ..]
  simp only [k, sum_ite_eq]
  exact if_pos (by simp_all; omega)

theorem OMA.solution : type_of% @OMA.S_mo_231371.main := by
  have u (x : ℝ) : ‖eChar x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  refine ⟨fun Λ μ L U V n h k _ _ v => ?_, fun Λ w X α => ?_, fun N α h => le_min ((norm_sum_le _ _).trans (by simp [u])) ?_, fun Λ w X α => ⟨?_, ?_⟩⟩
  · have p : 0 < n := by omega
    have z i (h : n < i) (l) : ¬ i*l ∣ n := fun c => h.not_ge (Nat.le_of_dvd p (dvd_of_mul_right_dvd c))
    simp_rw [← G k p]
    have e d := C (fun l => if d*l ∣ n then μ d * Λ l else 0) V fun i h => if_neg (d.mul_comm i ▸ z i h d)
    simp_rw [← e, sum_add_distrib, add_sub_cancel_left]
    rw [C _ U fun i h => by simp [z i h], sum_comm]
    simp_rw [mul_comm (μ _), mul_comm _ (_ : ℕ)]
    simp_rw [G h p]
    rw [sum_eq_single n (by grind [Nat.eq_of_dvd_of_div_eq_one]) (by simp; omega)]
    simp [p]
  · have := O (fun n => Λ n * eChar (n*α)) (fun n => Λ n) X w
    have e (n : ℕ) (β : ℝ) : Λ n * eChar (n*α) * eChar (n*β) = Λ n * eChar (n*(α+β)) := by
      simp [eChar, mul_add, add_mul, Complex.exp_add, mul_assoc]
    simp_rw [e] at this
    simp_rw [expSumS, this, expSumT]
    simp [mul_right_comm]
  · rw [le_div_iff₀ (by positivity)]
    have e (n : ℕ) : eChar (n*α) = eChar α^n := by
      simp only [eChar, ← Complex.exp_nat_mul]
      push_cast
      ring_nf
    have := congrArg norm (geom_sum_Ico_mul (eChar α) (show 1 ≤ N+1 by simp))
    have k := norm_sub_le (eChar α^(N+1)) (eChar α^1)
    have : ‖eChar α - 1‖ = 2*|Real.sin (Real.pi*α)| := by
      rw [eChar, mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one]
      simp [mul_assoc]
    simp_all
    change ‖∑ n ∈ Ico 1 (N+1), _‖ * _ ≤ _
    linarith
  · refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    simpa [u] using sum_mul_sq_le_sq_mul_sq (Icc 1 X) (|Λ ·|) fun n => |Λ (n+w)|
  · have := O (fun n => Λ n * Λ (n+w)) (fun n => Λ n * Λ (n+w)) X 0
    apply Complex.ofReal_injective
    rw [← intervalIntegral.integral_ofReal]
    simpa [← Complex.mul_conj', expSumT, show eChar 0 = 1 by simp [eChar], ← sq] using this
