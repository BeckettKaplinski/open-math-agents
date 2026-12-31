import OMAStatements.S_oeis_a065713_c2

-- Reduction oeis-a065713-c2.R1 of A065713: Sum of digits of 4^n.
-- Credit: @Rahpaka
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a065713_c2_R1

open OMA.S_oeis_a065713_c2 Filter Asymptotics
open scoped Topology

/-- The incoming carry is at most one, so it never changes the outgoing carry. -/
lemma twice (x c : ℕ) (hc : c ≤ 1) :
    (Nat.digits 10 (2*x+c)).sum +
      9 * ((Nat.digits 10 x).filter (fun d => decide (5 ≤ d))).length =
        2 * (Nat.digits 10 x).sum + c := by
  induction x using Nat.strong_induction_on generalizing c with
  | h x ih =>
    by_cases hx : x = 0
    · subst x
      interval_cases c <;> decide
    have h1 : 0 < x := by omega
    have h2 : 0 < 2*x+c := by omega
    rw [Nat.digits_def' (by decide : 1 < 10) h2, Nat.digits_def' (by decide : 1 < 10) h1]
    simp only [List.sum_cons,List.filter_cons,decide_eq_true_eq]
    by_cases h : 5 ≤ x%10
    · rw [if_pos h, List.length_cons, show (2*x+c)/10 = 2*(x/10)+1 by omega]
      have := ih (x/10) (by omega) 1 (by decide)
      omega
    · rw [if_neg h, show (2*x+c)/10 = 2*(x/10)+0 by omega]
      have := ih (x/10) (by omega) 0 (by decide)
      omega

lemma recurrence (n : ℕ) :
    a (n+1) + 9 * (2 * ((Nat.digits 10 (4^n)).filter (fun d => decide (5 ≤ d))).length
      + ((Nat.digits 10 (2*4^n)).filter (fun d => decide (5 ≤ d))).length) = 4 * a n := by
  have h := twice (4^n) 0 (by decide)
  have k := twice (2*4^n) 0 (by decide)
  simp only [Nat.add_zero] at h k
  unfold a
  rw [show (4:ℕ)^(n+1) = 2*(2*4^n) by ring]
  omega

lemma linear_bound (n : ℕ) (hn : 0 < n) : a n ≤ 9*n := by
  have hb (l : List ℕ) (h : ∀ d ∈ l, d < 10) : l.sum ≤ 9*l.length := by
    induction l with
    | nil => simp
    | cons d l ih =>
      have hd := h d (by simp)
      have ht := ih (fun e he => h e (List.mem_cons_of_mem _ he))
      rw [List.sum_cons,List.length_cons]
      omega
  refine (hb _ (fun _ hd => Nat.digits_lt_base (by decide : 1 < 10) hd)).trans ?_
  apply Nat.mul_le_mul_left
  exact (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr
    (Nat.pow_lt_pow_left (by decide : 4 < 10) hn.ne')

/-- Boundedness rules out any growing deviation from the equilibrium. -/
lemma backwards {u : ℕ → ℝ} {b c : ℝ}
    (hu : ∀ n : ℕ, 0 < n → |u n - c| ≤ b)
    (h : Tendsto (fun n : ℕ => 4*u n - u (n+1)) atTop (𝓝 (3*c))) :
    Tendsto u atTop (𝓝 c) := by
  rw [Metric.tendsto_nhds] at h ⊢
  intro ε he
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h ε he)
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n hn hn0
  rw [Real.dist_eq]
  by_contra! ha
  have grow (k : ℕ) : ((k:ℝ)+1)*ε ≤ |u (n+k)-c| := by
    induction k with
    | zero => simpa using ha
    | succ k ih =>
      have hr := hN (n+k) (by omega)
      rw [Real.dist_eq] at hr
      have ht : 4*|u (n+k)-c| ≤ |4*u (n+k) - u (n+k+1) - 3*c| + |u (n+k+1)-c| := by
        calc
          _ = |4 * (u (n+k)-c)| := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
          _ = |(4*u (n+k) - u (n+k+1) - 3*c) + (u (n+k+1)-c)| := by congr 1; ring
          _ ≤ _ := abs_add_le _ _
      rw [← Nat.add_assoc, Nat.cast_succ]
      have hke : 0 ≤ (k:ℝ)*ε := by positivity
      nlinarith
  obtain ⟨k,hk⟩ := exists_nat_gt (b/ε)
  have hh := (grow k).trans (hu (n+k) (by omega))
  have hk' := (div_lt_iff₀ he).mp hk
  linarith

lemma small_shift :
    Tendsto (fun n : ℕ => ((a (n+1) : ℝ) / ((n:ℝ)+1)) / n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (9 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall (fun n => by positivity)) ?_
  filter_upwards with n
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr
  exact_mod_cast linear_bound (n+1) (by omega)

/-- Carry count in the first doubling, from 4^n to twice 4^n. -/
def H1 : Prop :=
  Tendsto (fun n : ℕ =>
    (((Nat.digits 10 (4^n)).filter (fun d => decide (5 ≤ d))).length : ℝ) / n)
    atTop (𝓝 (Real.logb 10 2))

/-- Carry count in the second doubling, from twice 4^n to 4^(n+1). -/
def H2 : Prop :=
  Tendsto (fun n : ℕ =>
    (((Nat.digits 10 (2*4^n)).filter (fun d => decide (5 ≤ d))).length : ℝ) / n)
    atTop (𝓝 (Real.logb 10 2))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a065713_c2.main := by
  intro h₁ h₂
  unfold H1 at h₁
  unfold H2 at h₂
  let c := 9 * Real.logb 10 2
  let u := fun n : ℕ => (a n : ℝ) / n
  have hc : 0 < c := mul_pos (by norm_num) (Real.logb_pos (by norm_num) (by norm_num))
  have hu : ∀ n : ℕ, 0 < n → |u n - c| ≤ 9+c := by
    intro n hn
    have hb : u n ≤ 9 :=
      (div_le_iff₀ (show (0:ℝ)<n by exact_mod_cast hn)).mpr (by exact_mod_cast linear_bound n hn)
    have ha : 0 ≤ u n := by unfold u; positivity
    rw [abs_le]
    constructor <;> linarith
  have hv : Tendsto (fun n => 4*u n - u (n+1)) atTop (𝓝 (3*c)) := by
    have hz := (((h₁.const_mul 2).add h₂).const_mul 9).add small_shift
    rw [show 9 * (2 * Real.logb 10 2 + Real.logb 10 2) + 0 = 3*c by unfold c; ring] at hz
    apply hz.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hr := recurrence n
    have hr' := congrArg (Nat.cast : ℕ → ℝ) hr
    push_cast at hr'
    unfold u
    rw [Nat.cast_succ]
    field_simp
    linear_combination ((n:ℝ)+1)*hr'
  have ht := (backwards hu hv).div_const c
  rw [div_self hc.ne'] at ht
  apply isEquivalent_of_tendsto_one
  convert ht using 1
  funext n
  change (a n : ℝ)/(c*n) = ((a n : ℝ)/n)/c
  rw [div_div, mul_comm c]

end OMA.R_oeis_a065713_c2_R1
