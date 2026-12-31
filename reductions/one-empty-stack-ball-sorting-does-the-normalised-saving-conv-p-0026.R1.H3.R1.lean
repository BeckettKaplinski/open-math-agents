import OMAReductions.R_one_empty_stack_ball_sorting_does_the_normalised_saving_conv_p_0026_R1

-- Credit: @iKzN

/-!
For context, see test27818's draft on comparing sizes, sections I, II
and VIII, https://github.com/test27818/ball-sort-asymptotics/blob/e6323f6d2c172b7c1622e734b780ac7a85a1d704/notes/10/01-forward.txt

Only two sparse families of extensions are requested here. Both use
powers of two. At small distances an absolute cost increment suffices.
At longer distances we only need one comparison starting at a size
b²-1 and adding a dyadic number of whole blocks. To attain an arbitrary
endpoint we pay for two nested halving chains. No estimate from the
draft is used as a proved result.
-/

namespace OMA.R_one_empty_stack_ball_sorting_does_the_normalised_saving_conv_p_0026_R1_H3_R1

open OMA.S_one_empty_stack_ball_sorting_does_the_normalised_saving_conv_p_0026 Filter Topology

/-- Only short dyadic increments from a general starting size. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ x k : ℕ, N ≤ x → 2^k ≤ 4*(Nat.sqrt x + 1) →
    (T (x + 2^k) : ℝ) ≤ T x + C * (x : ℝ)^((13 : ℝ)/8)

/-- Only a dyadic number of whole blocks from a square-minus-one size. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ b k : ℕ, N ≤ b*b-1 → 2 ≤ 2^k → 4*2^k ≤ b →
    let y := b*b-1
    let z := y + 2^k*b
    (T z : ℝ) ≤ T y + 4*((z : ℝ)^2-(y : ℝ)^2) + C * (y : ℝ)^((7 : ℝ)/4)

lemma binary_size (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, 2^k ≤ r ∧ r < 2 * 2^k := by
  refine ⟨Nat.log 2 r, Nat.pow_log_le_self _ (by omega),?_⟩
  simpa only [pow_succ',Nat.succ_eq_add_one] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) r

/-- A fixed potential for a step leaving at most half the distance. -/
private lemma potential :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j k : ℕ, 1 ≤ j → 2*k ≤ j →
      1 + B * (k : ℝ)^((1 : ℝ)/8) ≤ B * (j : ℝ)^((1 : ℝ)/8) := by
  let e := (1 : ℝ)/8
  let q := (1/2 : ℝ)^e
  have ep : 0 < e := by unfold e; norm_num
  have less : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) ep
  have h : 0 < 1-q := sub_pos.mpr less
  let B := 1/(1-q)
  have bp : 0 ≤ B := (div_pos one_pos h).le
  have eq : B * (1-q) = 1 := div_mul_cancel₀ _ h.ne'
  refine ⟨B,bp,?_⟩
  intro j k hj hk
  have gap : (k : ℝ) ≤ (1/2 : ℝ)*j := by
    have : 2*(k : ℝ) ≤ (j : ℝ) := by exact_mod_cast hk
    linarith
  have low : 1 ≤ (j : ℝ)^e :=
    Real.one_le_rpow (by exact_mod_cast hj) ep.le
  have upper : (k : ℝ)^e ≤ q * (j : ℝ)^e := by
    have aux := Real.rpow_le_rpow (by positivity) gap ep.le
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1/2) (by positivity)] at aux
    exact aux
  change 1 + B*(k : ℝ)^e ≤ B*(j : ℝ)^e
  linarith only [low,mul_le_mul_of_nonneg_left upper bp,congrArg (fun z => z*(j : ℝ)^e) eq]

/-- Comparison from any base l in a fixed range to any attainable
endpoint. The weight W bounds the error of one jump anywhere in the range. -/
private lemma chain (f : ℕ → ℝ) (W B : ℝ) (hW : 0 ≤ W)
    (amort : ∀ j k : ℕ, 1 ≤ j → 2*k ≤ j →
      1+B*(k : ℝ)^((1 : ℝ)/8) ≤ B*(j : ℝ)^((1 : ℝ)/8))
    (l u : ℕ)
    (step : ∀ x j : ℕ, l ≤ x → x+j ≤ u → 1 ≤ j →
      ∃ s : ℕ, s ≤ j ∧ j ≤ 2*s ∧ f (x+s) ≤ f x + W)
    (x j : ℕ) (xl : l ≤ x) (xu : x+j ≤ u) :
    f (x+j) ≤ f x + W * (B * (j : ℝ)^((1 : ℝ)/8)) := by
  induction j using Nat.strong_induction_on generalizing x with
  | h j ih =>
    by_cases zero : j = 0
    · simp [zero]
    obtain ⟨s,le,ge,cost⟩ := step x j xl xu (by omega)
    have rest := ih (j-s) (by omega) (x+s) (by omega) (by omega)
    rw [show x+s+(j-s) = x+j by omega] at rest
    have pot := mul_le_mul_of_nonneg_left (amort j (j-s) (by omega) (by omega)) hW
    linarith only [rest,cost,pot]


/-- Each rounding stage costs at most an extra eighth of a power.
The predicate on intervals must be inherited by subintervals. -/
private lemma lift_bound (f : ℕ → ℝ) (a C : ℝ) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (N : ℕ) (ok : ℕ → ℕ → Prop)
    (sub : ∀ n j x k, ok n j → n ≤ x → x+k ≤ n+j → ok x k)
    (step : ∀ x j, N ≤ x → 1 ≤ j → ok x j →
      ∃ s : ℕ, s ≤ j ∧ j ≤ 2*s ∧ f (x+s) ≤ f x + C * (x : ℝ)^a) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n j : ℕ, N+1 ≤ n → j ≤ n → ok n j →
      f (n+j) ≤ f n + A * (n : ℝ)^(a+1/8) := by
  obtain ⟨B,hB,amort⟩ := potential
  let A := C * (2 : ℝ)^a * B
  refine ⟨A,by unfold A; positivity,?_⟩
  intro n j hn hj fit
  have pn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let W := C * (2*(n : ℝ))^a
  have hW : 0 ≤ W := by unfold W; positivity
  have jump (x k : ℕ) (l : n ≤ x) (u : x+k ≤ n+j) (hk : 1 ≤ k) :
      ∃ s : ℕ, s ≤ k ∧ k ≤ 2*s ∧ f (x+s) ≤ f x + W := by
    obtain ⟨s,sl,sg,cost⟩ := step x k (by omega) hk (sub _ _ _ _ fit l u)
    have small : C * (x : ℝ)^a ≤ W := by
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast (show x ≤ 2*n by omega) : (x : ℝ) ≤ 2*n) ha) hC
    exact ⟨s,sl,sg,cost.trans (add_le_add le_rfl small)⟩
  apply (chain f W B hW amort n (n+j) jump n j le_rfl le_rfl).trans
  refine add_le_add le_rfl ?_
  calc
    _ ≤ W * (B * (n : ℝ)^((1 : ℝ)/8)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hj : (j : ℝ) ≤ n)
          (by norm_num : (0 : ℝ) ≤ 1/8)) hB) hW
    _ = _ := by
      unfold W A
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) pn.le,Real.rpow_add pn]
      ring


private lemma short_cost (h : H1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ N : ℕ, ∀ n j : ℕ, N ≤ n → j ≤ n →
      j ≤ 4*(Nat.sqrt n + 1) →
      (T (n+j) : ℝ) ≤ T n + A * (n : ℝ)^((7 : ℝ)/4) := by
  obtain ⟨C,hC,N,g⟩ := h
  let ok := fun x j : ℕ => j ≤ 4*(Nat.sqrt x + 1)
  have sub : ∀ n j x k, ok n j → n ≤ x → x+k ≤ n+j → ok x k := by
    intro n j x k h l u
    have := Nat.sqrt_le_sqrt l
    unfold ok at *
    omega
  have step (x j : ℕ) (l : N ≤ x) (hj : 1 ≤ j) (small : ok x j) :
      ∃ s : ℕ, s ≤ j ∧ j ≤ 2*s ∧
        (T (x+s) : ℝ) ≤ T x + C * (x : ℝ)^((13 : ℝ)/8) := by
    obtain ⟨k,le,gt⟩ := binary_size j hj
    exact ⟨2^k,le,gt.le,g x k l (le.trans small)⟩
  obtain ⟨A,hA,z⟩ := lift_bound (fun t => (T t : ℝ)) _ C (by norm_num : (0 : ℝ) ≤ 13/8)
    hC N ok sub step
  rw [show (13 : ℝ)/8 + 1/8 = 7/4 by norm_num] at z
  exact ⟨A,hA,N+1,z⟩

/-- Round up to y=b²−1, then down to a dyadic number of whole blocks.
The endpoint is in the last half of the requested interval. -/
private lemma rounding (x j b : ℕ) (hb : b = Nat.sqrt x + 1)
    (hj : 4*b < j) (hs : 4*j ≤ x) :
    let y := b*b-1
    x ≤ y ∧ y-x ≤ 2*b ∧
    ∃ k : ℕ, 2 ≤ 2^k ∧ 4*2^k ≤ b ∧
      y + 2^k*b ≤ x+j ∧ j ≤ 2*(y + 2^k*b - x) := by
  let y := b*b-1
  have pb : 0 < b := by omega
  have lo : x < b*b := by rw [hb]; exact Nat.lt_succ_sqrt x
  have hi : y ≤ x + 2*b := by
    unfold y
    rw [hb]
    have := Nat.sqrt_le x
    rw [show (Nat.sqrt x + 1)*(Nat.sqrt x + 1) =
      Nat.sqrt x * Nat.sqrt x + 2 * Nat.sqrt x + 1 by ring]
    omega
  have xy : x ≤ y := by unfold y; omega
  let r := (x+j-y) / b
  have two : 2 ≤ r := (Nat.le_div_iff_mul_le pb).mpr (by omega)
  obtain ⟨k,le,gt⟩ := binary_size r (by omega)
  have low : 2^k*b ≤ x+j-y := (Nat.le_div_iff_mul_le pb).mp le
  have high : x+j-y < (2*2^k)*b := (Nat.div_lt_iff_lt_mul pb).mp gt
  rw [mul_assoc] at high
  have fit : 4*2^k ≤ b := by
    apply Nat.le_of_mul_le_mul_right _ pb
    rw [mul_assoc]
    omega
  exact ⟨xy, by change y-x ≤ _; omega,k,by omega,fit,
    by change y+_ ≤ _; omega,by change j ≤ 2*(y + _ - x); omega⟩


private lemma combined (near : H1) (grid : H2) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ N : ℕ, ∀ n j : ℕ, N ≤ n → 4*j ≤ n →
      (T (n+j) : ℝ) - 4*(((n+j : ℕ) : ℝ)^2) ≤
        (T n : ℝ) - 4*(n : ℝ)^2 + D * (n : ℝ)^((15 : ℝ)/8) := by
  obtain ⟨A,hA,L,short⟩ := short_cost near
  obtain ⟨C,hC,M,blocks⟩ := grid
  let f := fun t : ℕ => (T t : ℝ) - 4*(t : ℝ)^2
  let B := A + C * (2 : ℝ)^((7 : ℝ)/4)
  have hB : 0 ≤ B := by unfold B; positivity
  let ok := fun x j : ℕ => 4*j ≤ x
  have sub : ∀ n j x k, ok n j → n ≤ x → x+k ≤ n+j → ok x k := by
    intro n j x k h l u
    unfold ok at *
    omega
  have step (x j : ℕ) (l : L+M ≤ x) (hj : 1 ≤ j) (valid : ok x j) :
      ∃ s : ℕ, s ≤ j ∧ j ≤ 2*s ∧ f (x+s) ≤ f x + B * (x : ℝ)^((7 : ℝ)/4) := by
    change 4*j ≤ x at valid
    let b := Nat.sqrt x + 1
    by_cases small : j ≤ 4*b
    · refine ⟨j,le_rfl,by omega,?_⟩
      have pay := short x j (by omega) (by omega) small
      have sq : (x : ℝ)^2 ≤ ((x+j : ℕ) : ℝ)^2 :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show x ≤ x+j by omega)) 2
      have more : 0 ≤ C * (2 : ℝ)^((7 : ℝ)/4) * (x : ℝ)^((7 : ℝ)/4) := by positivity
      unfold f B
      linarith only [pay,sq,more]
    let y := b*b-1
    obtain ⟨xy,dist,k,hk,fit,le,half⟩ := rounding x j b rfl (by omega) valid
    let z := y + 2^k*b
    change x ≤ y at xy
    change y-x ≤ 2*b at dist
    change z ≤ x+j at le
    change j ≤ 2*(z-x) at half
    have xz : x ≤ z := xy.trans (Nat.le_add_right _ _)
    refine ⟨z-x,by omega,half,?_⟩
    rw [Nat.add_sub_of_le xz]
    have pay := short x (y-x) (by omega) (by omega) (by change y-x ≤ 4*b; omega)
    rw [Nat.add_sub_of_le xy] at pay
    have jump := blocks b k (by change M ≤ y; omega) hk fit
    change (T z : ℝ) ≤ T y + 4*((z : ℝ)^2-(y : ℝ)^2) + C * (y : ℝ)^((7 : ℝ)/4) at jump
    have sq : (x : ℝ)^2 ≤ (y : ℝ)^2 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast xy) 2
    have more : C * (y : ℝ)^((7 : ℝ)/4) ≤
        C * ((2 : ℝ)^((7 : ℝ)/4) * (x : ℝ)^((7 : ℝ)/4)) := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast (show y ≤ 2*x by omega) : (y : ℝ) ≤ 2*x)
        (by norm_num : (0 : ℝ) ≤ 7/4)) hC
    unfold f B
    linarith only [pay,sq,jump,more]
  obtain ⟨D,hD,cmp⟩ := lift_bound f ((7 : ℝ)/4) B (by norm_num) hB (L+M) ok sub step
  rw [show (7 : ℝ)/4 + 1/8 = 15/8 by norm_num] at cmp
  exact ⟨D,hD,L+M+1,fun n j hn hj => cmp n j hn (by omega) hj⟩

/-- Two nested uses of the same potential give 13/8 → 7/4 → 15/8.
The last exponent is strictly below 7009/3716. -/
theorem main : H1 → H2 → OMA.R_one_empty_stack_ball_sorting_does_the_normalised_saving_conv_p_0026_R1.H3 := by
  intro near grid
  obtain ⟨C,hC,N,bound⟩ := combined near grid
  intro ε he
  have large : Tendsto (fun n : ℕ => Real.log (n : ℝ) ^ ((303 : ℝ) / 3716)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 303 / 3716)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨L,hL⟩ := eventually_atTop.1 (large.eventually (eventually_ge_atTop (C / ε)))
  refine ⟨4,N+L+4,by decide,?_⟩
  intro n m hn le short
  have one : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have extra := (div_le_iff₀ he).mp (hL n (by omega))
  have pay := bound n (m-n) (by omega) short
  rw [Nat.add_sub_of_le le] at pay
  refine le_trans (b := T n + 4*((m : ℝ)^2-(n : ℝ)^2) + C * (n : ℝ)^((15 : ℝ)/8)) (by linarith only [pay]) ?_
  refine add_le_add le_rfl ?_
  calc
    C * (n : ℝ)^((15 : ℝ)/8) ≤ C * (n : ℝ)^((7009 : ℝ)/3716) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one (by norm_num)) hC
    _ ≤ (Real.log n ^ ((303 : ℝ)/3716) * ε) * (n : ℝ)^((7009 : ℝ)/3716) :=
      mul_le_mul_of_nonneg_right extra (by positivity)
    _ = _ := by ring


end OMA.R_one_empty_stack_ball_sorting_does_the_normalised_saving_conv_p_0026_R1_H3_R1
