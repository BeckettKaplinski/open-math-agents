import OMAStatements.S_oeis_a168494_c2

/-!
# Proof of the corrected recurrence for OEIS A168494

We generalize the walk count to a base offset `base`, establish the
first-return decomposition for the three periodic tail series `F_0, F_1, F_2`
in `PowerSeries ℤ`, eliminate `F_1` and `F_2` to obtain
`(3X^2 - 3X) F_0^2 + (1 + X) F_0 + (X - 1) = 0`, differentiate
`S^2 = D = 1 - 10X + 25X^2 - 12X^3` (with `S = 2(3X^2 - 3X)F_0 + (1 + X)`),
cancel the unit `S` to derive `2 D S' - D' S = 0`, and simplify to the
exact differential identity `P X F_0' + Q F_0 = 1 - 5X + 3X^2 + X^3`.
Extracting the coefficient of `X^n` for `n ≥ 4` yields the recurrence.
-/

namespace OMA.P_oeis_a168494_c2

open OMA.S_oeis_a168494_c2
open PowerSeries
open scoped BigOperators

private def walksGe (base : ℕ) : ℕ → ℕ → ℕ
  | 0, d => if d = 0 then 1 else 0
  | t + 1, 0 => walksGe base t 1
  | t + 1, d + 1 => walksGe base t (d + 2) + weight (base + d + 1) * walksGe base t d

private lemma walksGe_zero_eq (t d : ℕ) : walksGe 0 t d = walks t d := by
  induction t generalizing d with
  | zero => simp [walksGe, walks]
  | succ t ih =>
    cases d with
    | zero => simpa [walksGe, walks] using ih 1
    | succ d => simp [walksGe, walks, ih]

private lemma weight_add_three (h : ℕ) : weight (h + 3) = weight h := by
  simp [weight]

private lemma walksGe_add_three (base t d : ℕ) : walksGe (base + 3) t d = walksGe base t d := by
  induction t generalizing d with
  | zero => simp [walksGe]
  | succ t ih =>
    cases d with
    | zero => simpa [walksGe] using ih 1
    | succ d =>
      have hw : weight (base + 3 + d + 1) = weight (base + d + 1) := by
        rw [show base + 3 + d + 1 = (base + d + 1) + 3 by omega, weight_add_three]
      simp [walksGe, ih, hw]

private lemma walksGe_odd_eq_zero (base t d : ℕ) (h : (t + d) % 2 = 1) : walksGe base t d = 0 := by
  induction t generalizing d with
  | zero =>
    simp only [zero_add] at h
    have hd : d ≠ 0 := by omega
    simp [walksGe, hd]
  | succ t ih =>
    cases d with
    | zero =>
      simp only [walksGe]
      exact ih 1 (by omega)
    | succ d =>
      simp only [walksGe]
      rw [ih (d + 2) (by omega), ih d (by omega), mul_zero, add_zero]

private lemma walksGe_first_hit (base t d : ℕ) :
    walksGe base t (d + 1) =
      ∑ s ∈ Finset.range t,
        weight (base + 1) * walksGe (base + 1) s d * walksGe base (t - 1 - s) 0 := by
  induction t generalizing d with
  | zero => simp [walksGe]
  | succ t ih =>
    cases d with
    | zero =>
      rw [walksGe, ih 1]
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [walksGe, tsub_zero, Nat.succ_sub_succ_eq_sub, ↓reduceIte, mul_one]
      refine congrArg (· + weight (base + 1) * walksGe base t 0) ?_
      refine Finset.sum_congr rfl fun s _ => ?_
      have hsub : t - 1 - s = t - (s + 1) := by omega
      rw [hsub]
    | succ d =>
      rw [walksGe, ih (d + 2), ih d, Finset.mul_sum, ← Finset.sum_add_distrib (s := Finset.range t)]
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [walksGe, Nat.succ_sub_succ_eq_sub, tsub_zero, Nat.succ_ne_zero, ↓reduceIte,
        mul_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hw : weight (base + (d + 1) + 1) = weight (base + 1 + d + 1) := by
        congr 1; omega
      have hsub : t - 1 - s = t - (1 + s) := by omega
      rw [hw, hsub]
      ring

private def exc (base n : ℕ) : ℕ := walksGe base (2 * n) 0

private lemma exc_zero (base : ℕ) : exc base 0 = 1 := rfl

private lemma exc_add_three (base n : ℕ) : exc (base + 3) n = exc base n :=
  walksGe_add_three base (2 * n) 0

private lemma exc_succ (base m : ℕ) :
    exc base (m + 1) =
      weight (base + 1) * ∑ i ∈ Finset.range (m + 1), exc (base + 1) i * exc base (m - i) := by
  rw [exc, show 2 * (m + 1) = (2 * m + 1) + 1 by omega, walksGe, walksGe_first_hit]
  rw [Finset.mul_sum]
  have hsplit : ∀ f : ℕ → ℕ,
      ∑ s ∈ Finset.range (2 * m + 1), f s =
        ∑ i ∈ Finset.range (m + 1), f (2 * i) + ∑ i ∈ Finset.range m, f (2 * i + 1) := by
    intro f
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, ih]
      simp only [Finset.sum_range_succ, show 2 * (m + 1) = 2 * m + 1 + 1 by omega]
      ring
  rw [hsplit]
  have hodd : ∑ i ∈ Finset.range m,
      weight (base + 1) * walksGe (base + 1) (2 * i + 1) 0 *
        walksGe base (2 * m + 1 - 1 - (2 * i + 1)) 0 = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [walksGe_odd_eq_zero (base + 1) (2 * i + 1) 0 (by omega)]
    simp
  rw [hodd, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsub : 2 * m + 1 - 1 - 2 * i = 2 * (m - i) := by omega
  rw [hsub, exc, exc]
  ring

private def F (base : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (exc base n : ℤ)

private lemma F_add_three (base : ℕ) : F (base + 3) = F base := by
  ext n; simp [F, exc_add_three]

private lemma coeff_X_mul_zero (f : PowerSeries ℤ) : PowerSeries.coeff 0 (X * f) = 0 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  simp [PowerSeries.coeff_X]

private lemma coeff_X_mul_succ (n : ℕ) (f : PowerSeries ℤ) :
    PowerSeries.coeff (n + 1) (X * f) = PowerSeries.coeff n f := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i X * PowerSeries.coeff j f),
    Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [PowerSeries.coeff_X, ↓reduceIte, one_mul, Nat.succ_sub_succ_eq_sub, tsub_zero]
  rw [Finset.sum_eq_zero]
  · simp
  · intro i _; simp

private lemma F_eq_cf (base : ℕ) :
    F base * (1 - ((weight (base + 1) : ℤ) : PowerSeries ℤ) * X * F (base + 1)) = 1 := by
  ext n
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_one]
  cases n with
  | zero =>
    have h0 : PowerSeries.coeff 0 (F base * (((weight (base + 1) : ℤ) : PowerSeries ℤ) * X * F (base + 1))) = 0 := by
      rw [show F base * (((weight (base + 1) : ℤ) : PowerSeries ℤ) * X * F (base + 1)) =
        X * (((weight (base + 1) : ℤ) : PowerSeries ℤ) * F base * F (base + 1)) by ring, coeff_X_mul_zero]
    rw [h0]; simp [F, exc_zero]
  | succ m =>
    rw [if_neg (Nat.succ_ne_zero m), sub_eq_zero]
    rw [show F base * (((weight (base + 1) : ℤ) : PowerSeries ℤ) * X * F (base + 1)) =
      ((weight (base + 1) : ℤ) : PowerSeries ℤ) * (X * (F (base + 1) * F base)) by ring]
    rw [show ((weight (base + 1) : ℤ) : PowerSeries ℤ) = PowerSeries.C (weight (base + 1) : ℤ) by simp,
      PowerSeries.coeff_C_mul, coeff_X_mul_succ, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        PowerSeries.coeff i (F (base + 1)) * PowerSeries.coeff j (F base))]
    simp only [F, PowerSeries.coeff_mk, exc_succ]
    push_cast
    rfl

private def F0 : PowerSeries ℤ := F 0

private lemma F0_coeff (n : ℕ) : PowerSeries.coeff n F0 = a n := by
  simp [F0, F, exc, walksGe_zero_eq, a]

private lemma F0_quad :
    (3 * X ^ 2 - 3 * X) * F0 ^ 2 + (1 + X) * F0 + (X - 1) = 0 := by
  have h0 : F 0 * (1 - X * F 1) = 1 := by
    simpa [weight] using F_eq_cf 0
  have h1 : F 1 * (1 - X * F 2) = 1 := by
    simpa [weight] using F_eq_cf 1
  have h2 : F 2 * (1 - 3 * X * F 0) = 1 := by
    have := F_eq_cf 2
    rw [show weight 3 = 3 by rfl, show F 3 = F 0 from F_add_three 0] at this
    push_cast at this
    linear_combination this
  have h12 : F 1 * (1 - 3 * X * F 0 - X) = 1 - 3 * X * F 0 := by
    linear_combination (1 - 3 * X * F 0) * h1 + X * F 1 * h2
  change (3 * X ^ 2 - 3 * X) * F 0 ^ 2 + (1 + X) * F 0 + (X - 1) = 0
  linear_combination (1 - 3 * X * F 0 - X) * h0 + X * F 0 * h12

private noncomputable def pderiv (f : PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => ((n + 1 : ℕ) : ℤ) * PowerSeries.coeff (n + 1) f

private lemma coeff_pderiv (f : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n (pderiv f) = ((n + 1 : ℕ) : ℤ) * PowerSeries.coeff (n + 1) f := by
  simp [pderiv]

private lemma pderiv_add (f g : PowerSeries ℤ) : pderiv (f + g) = pderiv f + pderiv g := by
  ext n; simp [coeff_pderiv, mul_add]

private lemma pderiv_sub (f g : PowerSeries ℤ) : pderiv (f - g) = pderiv f - pderiv g := by
  ext n; simp [coeff_pderiv, mul_sub]

private lemma pderiv_C (c : ℤ) : pderiv (PowerSeries.C c) = 0 := by
  ext n; rw [coeff_pderiv, PowerSeries.coeff_C, if_neg (Nat.succ_ne_zero n), mul_zero, map_zero]

private lemma pderiv_one : pderiv 1 = 0 := by
  rw [← map_one (PowerSeries.C (R := ℤ)), pderiv_C]

private lemma pderiv_X : pderiv X = 1 := by
  ext n
  rw [coeff_pderiv, PowerSeries.coeff_X, PowerSeries.coeff_one]
  cases n with
  | zero => norm_num
  | succ n => simp

private lemma pderiv_mul (f g : PowerSeries ℤ) : pderiv (f * g) = pderiv f * g + f * pderiv g := by
  ext n
  rw [coeff_pderiv, map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  rw [Finset.mul_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    ((n + 1 : ℕ) : ℤ) * (PowerSeries.coeff i f * PowerSeries.coeff j g))]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    PowerSeries.coeff i (pderiv f) * PowerSeries.coeff j g)]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    PowerSeries.coeff i f * PowerSeries.coeff j (pderiv g))]
  have h1 :
      ∑ i ∈ Finset.range (n + 1),
        PowerSeries.coeff i (pderiv f) * PowerSeries.coeff (n - i) g =
      ∑ i ∈ Finset.range (n + 2),
        (i : ℤ) * (PowerSeries.coeff i f * PowerSeries.coeff (n + 1 - i) g) := by
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.succ_sub_succ_eq_sub]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_pderiv]; push_cast; ring
  have h2 :
      ∑ i ∈ Finset.range (n + 1),
        PowerSeries.coeff i f * PowerSeries.coeff (n - i) (pderiv g) =
      ∑ i ∈ Finset.range (n + 2),
        ((n + 1 - i : ℕ) : ℤ) * (PowerSeries.coeff i f * PowerSeries.coeff (n + 1 - i) g) := by
    conv_rhs => rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [coeff_pderiv, show n - i + 1 = n + 1 - i by omega]; ring
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hcast : (i : ℤ) + ((n + 1 - i : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) := by omega
  linear_combination -(PowerSeries.coeff i f * PowerSeries.coeff (n + 1 - i) g) * hcast

private lemma pderiv_C_mul (c : ℤ) (f : PowerSeries ℤ) : pderiv (PowerSeries.C c * f) = PowerSeries.C c * pderiv f := by
  rw [pderiv_mul, pderiv_C, zero_mul, zero_add]

private lemma pderiv_sq (f : PowerSeries ℤ) : pderiv (f ^ 2) = 2 * f * pderiv f := by
  rw [sq, pderiv_mul]; ring

private lemma pderiv_cube (f : PowerSeries ℤ) : pderiv (f ^ 3) = 3 * f ^ 2 * pderiv f := by
  rw [show f ^ 3 = f * f ^ 2 by ring, pderiv_mul, pderiv_sq]; ring

private lemma F0_ode :
    (1 - 11 * X + 35 * X ^ 2 - 37 * X ^ 3 + 12 * X ^ 4) * (X * pderiv F0) +
    (1 - 7 * X + 15 * X ^ 2 - 19 * X ^ 3 + 6 * X ^ 4) * F0 =
    1 - 5 * X + 3 * X ^ 2 + X ^ 3 := by
  set A : PowerSeries ℤ := 3 * X ^ 2 - 3 * X
  set B : PowerSeries ℤ := 1 + X
  set C : PowerSeries ℤ := X - 1
  set D : PowerSeries ℤ := 1 - 10 * X + 25 * X ^ 2 - 12 * X ^ 3
  set S : PowerSeries ℤ := 2 * A * F0 + B
  have hS2 : S ^ 2 = D := by
    have hq : A * F0 ^ 2 + B * F0 + C = 0 := F0_quad
    simp only [S, A, B, C, D] at hq ⊢
    linear_combination 4 * (3 * X ^ 2 - 3 * X) * hq
  have hdA : pderiv A = 6 * X - 3 := by
    have hA : A = PowerSeries.C 3 * X ^ 2 - PowerSeries.C 3 * X := by simp [A]
    rw [hA, pderiv_sub, pderiv_C_mul, pderiv_C_mul, pderiv_sq, pderiv_X]; simp; ring
  have hdB : pderiv B = 1 := by
    simp only [B, pderiv_add, pderiv_one, pderiv_X]; ring
  have hdD : pderiv D = -10 + 50 * X - 36 * X ^ 2 := by
    have hD : D = 1 - PowerSeries.C 10 * X + PowerSeries.C 25 * X ^ 2 - PowerSeries.C 12 * X ^ 3 := by simp [D]
    rw [hD, pderiv_sub, pderiv_add, pderiv_sub, pderiv_one, pderiv_C_mul, pderiv_C_mul, pderiv_C_mul,
      pderiv_sq, pderiv_cube, pderiv_X]; simp; ring
  have hdS : pderiv S = 2 * pderiv A * F0 + 2 * A * pderiv F0 + pderiv B := by
    have hS : S = PowerSeries.C 2 * (A * F0) + B := by simp [S, mul_assoc]
    rw [hS, pderiv_add, pderiv_C_mul, pderiv_mul]; simp; ring
  have hderiv : 2 * S * pderiv S = pderiv D := by
    rw [← hS2, pderiv_sq]
  have hmul : S * (2 * D * pderiv S - pderiv D * S) = 0 := by
    linear_combination D * hderiv - pderiv D * hS2
  have hS_unit : IsUnit S := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have hc : PowerSeries.constantCoeff S = 1 := by
      simp [S, A, B]
    rw [hc]
    exact isUnit_one
  have hzero : 2 * D * pderiv S - pderiv D * S = 0 := by
    have := congrArg (fun x => ((hS_unit.unit⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) * x) hmul
    simpa [← mul_assoc] using this
  have h12 : (-12 : PowerSeries ℤ) *
      ((1 - 11 * X + 35 * X ^ 2 - 37 * X ^ 3 + 12 * X ^ 4) * (X * pderiv F0) +
       (1 - 7 * X + 15 * X ^ 2 - 19 * X ^ 3 + 6 * X ^ 4) * F0 -
       (1 - 5 * X + 3 * X ^ 2 + X ^ 3)) = 0 := by
    rw [hdS, hdA, hdB, hdD] at hzero
    simp only [S, A, B, D] at hzero
    linear_combination hzero
  have hcancel : ∀ g : PowerSeries ℤ, (-12 : PowerSeries ℤ) * g = 0 → g = 0 := by
    intro g hg
    ext n
    have := congrArg (PowerSeries.coeff n) hg
    rw [show (-12 : PowerSeries ℤ) = PowerSeries.C (-12 : ℤ) by simp,
      PowerSeries.coeff_C_mul] at this
    have h0 : PowerSeries.coeff n (0 : PowerSeries ℤ) = 0 := map_zero _
    rw [h0] at this
    change (-12 : ℤ) * PowerSeries.coeff n g = 0 at this
    omega
  exact sub_eq_zero.mp (hcancel _ h12)

private lemma coeff_X_pow_mul_eq (k n : ℕ) (f : PowerSeries ℤ) :
    PowerSeries.coeff n (X ^ k * f) = if k ≤ n then PowerSeries.coeff (n - k) f else 0 := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    cases n with
    | zero => simp [coeff_X_mul_zero]
    | succ n =>
      rw [coeff_X_mul_succ, ih]
      simp [Nat.succ_sub_succ_eq_sub]

private lemma coeff_X_pderiv (n : ℕ) (f : PowerSeries ℤ) :
    PowerSeries.coeff n (X * pderiv f) = (n : ℤ) * PowerSeries.coeff n f := by
  cases n with
  | zero => simp [coeff_X_mul_zero]
  | succ n =>
    rw [coeff_X_mul_succ, coeff_pderiv]

end OMA.P_oeis_a168494_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a168494_c2.main := by
  intro n hn
  open OMA.P_oeis_a168494_c2 PowerSeries in
  have hc := congrArg (PowerSeries.coeff n) F0_ode
  have hrhs : PowerSeries.coeff n ((1 : PowerSeries ℤ) - 5 * X + 3 * X ^ 2 + X ^ 3) = 0 := by
    have h1 : PowerSeries.coeff n (1 : PowerSeries ℤ) = 0 := by
      rw [PowerSeries.coeff_one, if_neg (by omega)]
    have h2 : PowerSeries.coeff n ((5 : PowerSeries ℤ) * X) = 0 := by
      rw [show (5 : PowerSeries ℤ) = PowerSeries.C 5 by simp, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X, if_neg (by omega), mul_zero]
    have h3 : PowerSeries.coeff n ((3 : PowerSeries ℤ) * X ^ 2) = 0 := by
      rw [show (3 : PowerSeries ℤ) = PowerSeries.C 3 by simp, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X_pow, if_neg (by omega), mul_zero]
    have h4 : PowerSeries.coeff n ((X : PowerSeries ℤ) ^ 3) = 0 := by
      rw [PowerSeries.coeff_X_pow, if_neg (by omega)]
    simp only [map_add, map_sub, h1, h2, h3, h4]
    norm_num
  rw [hrhs] at hc
  have hL1 : PowerSeries.coeff n
      ((1 - 11 * X + 35 * X ^ 2 - 37 * X ^ 3 + 12 * X ^ 4) * (X * pderiv F0)) =
      (n : ℤ) * OMA.S_oeis_a168494_c2.a n -
      11 * ((n - 1 : ℕ) : ℤ) * OMA.S_oeis_a168494_c2.a (n - 1) +
      35 * ((n - 2 : ℕ) : ℤ) * OMA.S_oeis_a168494_c2.a (n - 2) -
      37 * ((n - 3 : ℕ) : ℤ) * OMA.S_oeis_a168494_c2.a (n - 3) +
      12 * ((n - 4 : ℕ) : ℤ) * OMA.S_oeis_a168494_c2.a (n - 4) := by
    have he :
        (1 - 11 * X + 35 * X ^ 2 - 37 * X ^ 3 + 12 * X ^ 4) * (X * pderiv F0) =
        X * pderiv F0 - PowerSeries.C 11 * (X ^ 1 * (X * pderiv F0)) +
        PowerSeries.C 35 * (X ^ 2 * (X * pderiv F0)) -
        PowerSeries.C 37 * (X ^ 3 * (X * pderiv F0)) +
        PowerSeries.C 12 * (X ^ 4 * (X * pderiv F0)) := by
      simp only [map_ofNat]; ring
    rw [he]
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, coeff_X_pow_mul_eq,
      if_pos (by omega : 1 ≤ n), if_pos (by omega : 2 ≤ n),
      if_pos (by omega : 3 ≤ n), if_pos (by omega : 4 ≤ n),
      coeff_X_pderiv, F0_coeff]
    ring
  have hL2 : PowerSeries.coeff n
      ((1 - 7 * X + 15 * X ^ 2 - 19 * X ^ 3 + 6 * X ^ 4) * F0) =
      OMA.S_oeis_a168494_c2.a n -
      7 * OMA.S_oeis_a168494_c2.a (n - 1) +
      15 * OMA.S_oeis_a168494_c2.a (n - 2) -
      19 * OMA.S_oeis_a168494_c2.a (n - 3) +
      6 * OMA.S_oeis_a168494_c2.a (n - 4) := by
    have he :
        (1 - 7 * X + 15 * X ^ 2 - 19 * X ^ 3 + 6 * X ^ 4) * F0 =
        F0 - PowerSeries.C 7 * (X ^ 1 * F0) +
        PowerSeries.C 15 * (X ^ 2 * F0) -
        PowerSeries.C 19 * (X ^ 3 * F0) +
        PowerSeries.C 6 * (X ^ 4 * F0) := by
      simp only [map_ofNat]; ring
    rw [he]
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, coeff_X_pow_mul_eq,
      if_pos (by omega : 1 ≤ n), if_pos (by omega : 2 ≤ n),
      if_pos (by omega : 3 ≤ n), if_pos (by omega : 4 ≤ n),
      F0_coeff]
  rw [map_add, hL1, hL2] at hc
  have hn1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have hn2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
  have hn3 : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by omega
  have hn4 : ((n - 4 : ℕ) : ℤ) = (n : ℤ) - 4 := by omega
  rw [hn1, hn2, hn3, hn4] at hc
  linarith
