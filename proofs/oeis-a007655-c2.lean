import OMAStatements.S_oeis_a007655_c2


namespace OMA007655
open OMA.S_oeis_a007655_c2

/-- The solutions of `x ^ 2 = 3 * y ^ 2 + 1` in order. -/
def P : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | n + 1 => (2 * (P n).1 + 3 * (P n).2, (P n).1 + 2 * (P n).2)

def x (n : ℕ) : ℕ := (P n).1
def y (n : ℕ) : ℕ := (P n).2

lemma x0 : x 0 = 1 := rfl
lemma y0 : y 0 = 0 := rfl
lemma xs (n : ℕ) : x (n + 1) = 2 * x n + 3 * y n := rfl
lemma ys (n : ℕ) : y (n + 1) = x n + 2 * y n := rfl

lemma pell (n : ℕ) : x n ^ 2 = 3 * y n ^ 2 + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [xs, ys]; nlinarith

lemma x_pos (n : ℕ) : 1 ≤ x n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [xs]; omega

lemma y_mono : StrictMono y := strictMono_nat_of_lt_succ fun n => by
  have := x_pos n; rw [ys]; omega

lemma x_mono : StrictMono x := strictMono_nat_of_lt_succ fun n => by
  have := x_pos n; rw [xs]; omega

lemma all (Y : ℕ) : ∀ X, X ^ 2 = 3 * Y ^ 2 + 1 → ∃ n, X = x n ∧ Y = y n := by
  induction Y using Nat.strong_induction_on with
  | _ Y ih =>
    intro X h
    rcases Nat.eq_zero_or_pos Y with rfl | hY
    · exact ⟨0, by rw [x0]; nlinarith, rfl⟩
    have h1 : 3 * Y < 2 * X := by nlinarith
    have h2 : X ≤ 2 * Y := by nlinarith
    have h3 : Y < X := by nlinarith
    obtain ⟨n, h4, h5⟩ := ih (2 * Y - X) (by omega) (2 * X - 3 * Y) (by
      zify [h1.le, h2] at h ⊢
      nlinarith)
    exact ⟨n + 1, by rw [xs]; omega, by rw [ys]; omega⟩

lemma double (n : ℕ) : x (2 * n) = x n ^ 2 + 3 * y n ^ 2 ∧ y (2 * n) = 2 * x n * y n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
    simp only [xs, ys, ih.1, ih.2]
    constructor <;> ring

lemma parity (n : ℕ) : (x (2 * n) % 2 = 1 ∧ y (2 * n) % 2 = 0) ∧
    x (2 * n + 1) % 2 = 0 ∧ y (2 * n + 1) % 2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, xs (2 * n + 1 + 1), ys (2 * n + 1 + 1),
      xs (2 * n + 1), ys (2 * n + 1)]
    omega

lemma mod3 (n : ℕ) : x (2 * n) % 3 = 1 ∧ x (2 * n + 1) % 3 = 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, xs (2 * n + 1 + 1), xs (2 * n + 1)]
    omega

lemma nth_eq {p : ℕ → Prop} {f : ℕ → ℕ} (hf : StrictMono f) (h : ∀ n, p n ↔ ∃ m, f m = n) (m : ℕ) :
    Nat.nth p m = f m := by
  classical
  have hc : Nat.count p (f m) = m := by
    rw [Nat.count_eq_card_filter_range]
    have : (Finset.range (f m)).filter p = (Finset.range m).image f := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, h]
      constructor
      · rintro ⟨h1, k, rfl⟩
        exact ⟨k, hf.lt_iff_lt.1 h1, rfl⟩
      · rintro ⟨k, h1, rfl⟩
        exact ⟨hf h1, k, rfl⟩
    rw [this, Finset.card_image_of_injective _ hf.injective, Finset.card_range]
  have := Nat.nth_count ((h (f m)).2 ⟨m, rfl⟩)
  rwa [hc] at this

/-- `x n * y n` is even. -/
lemma half (n : ℕ) : ∃ z, x n * y n = 2 * z := by
  have h : x n * y n % 2 = 0 := by
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [Nat.mul_mod, (parity k).1.2]; simp
    · rw [Nat.mul_mod, (parity k).2.1]; simp
  exact ⟨x n * y n / 2, by omega⟩

lemma prod54 (j z : ℕ) (hz : x j * y j = 2 * z) :
    3 * y j ^ 2 * (3 * y j ^ 2 + 1) = 12 * (z * z) := by
  rw [← pell]
  calc 3 * y j ^ 2 * x j ^ 2 = 3 * (x j * y j) ^ 2 := by ring
    _ = _ := by rw [hz]; ring

lemma is54 (k : ℕ) : IsA007654 k ↔ ∃ j, 3 * y j ^ 2 = k := by
  constructor
  · rintro ⟨h1, m, hm⟩
    have h2 : k * (k + 1) = 12 * (m * m) := by rw [← hm, Nat.mul_div_cancel' h1]
    obtain ⟨i, h3, h4⟩ := all (4 * m) (2 * k + 1) (by nlinarith)
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
    · refine ⟨j, ?_⟩
      have := (double j).1
      have := pell j
      omega
    · have := (parity j).2.1
      omega
  · rintro ⟨j, rfl⟩
    obtain ⟨z, hz⟩ := half j
    have := prod54 j z hz
    exact ⟨⟨_, this⟩, z, by rw [this, Nat.mul_div_cancel_left _ (by norm_num)]⟩

lemma val55 (n : ℕ) : 4 * A007655 (n + 1) = 2 * (x n * y n) := by
  have h1 : A007654 (n + 1) = 3 * y n ^ 2 := by
    refine nth_eq (f := fun j => 3 * y j ^ 2) (fun i j h => ?_) is54 n
    have := y_mono h
    show 3 * y i ^ 2 < 3 * y j ^ 2
    nlinarith
  obtain ⟨z, hz⟩ := half n
  rw [A007655, h1, prod54 n z hz, Nat.mul_div_cancel_left _ (by norm_num), Nat.sqrt_eq, hz]
  ring

lemma is84 (m : ℕ) : IsA046184 m ↔ ∃ j, (x j + y j) ^ 2 = m := by
  have key : ∀ j, x (2 * j + 1) + 1 = 3 * (x j + y j) ^ 2 := by
    intro j
    rw [xs, (double j).1, (double j).2]
    have := pell j
    nlinarith
  constructor
  · rintro ⟨h1, q, hq⟩
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h1
    rw [show 3 * (r + 1) - 2 = 3 * r + 1 by omega] at hq
    obtain ⟨i, h3, h4⟩ := all q (3 * r + 2) (by nlinarith)
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
    · have := (mod3 j).1
      omega
    · have := key j
      exact ⟨j, by omega⟩
  · rintro ⟨j, rfl⟩
    have hp := x_pos j
    refine ⟨Nat.pos_of_ne_zero (by positivity), (x j + y j) * (x j + 3 * y j), ?_⟩
    have : 3 * (x j + y j) ^ 2 - 2 = (x j + 3 * y j) ^ 2 := by
      have := pell j
      have e : 3 * (x j + y j) ^ 2 = (x j + 3 * y j) ^ 2 + 2 := by nlinarith
      omega
    rw [this]; ring

lemma val84 (n : ℕ) : A046184 (n + 1) = (x n + y n) ^ 2 := by
  refine nth_eq (f := fun j => (x j + y j) ^ 2) (fun i j h => ?_) is84 n
  exact Nat.pow_lt_pow_left (add_lt_add (x_mono h) (y_mono h)) (by norm_num)

def g : ℕ → ℕ
  | 0 => 0
  | n + 1 => x n ^ 2

lemma is93 (k : ℕ) : IsA055793 k ↔ ∃ j, g j = k := by
  constructor
  · rintro ⟨⟨s, rfl⟩, t, ht⟩
    have h1 : s * s % 3 = 0 ∨ s * s % 3 = 1 := by
      have : s % 3 < 3 := Nat.mod_lt _ (by norm_num)
      rw [Nat.mul_mod]
      interval_cases s % 3 <;> simp
    rcases h1 with h1 | h1
    · have h2 : s * s = 3 * (t * t) := by omega
      refine ⟨0, ?_⟩
      have h3 : t = 0 := by
        by_contra h
        have h4 : (s / t : ℚ) ^ 2 = 3 := by
          have : (t : ℚ) ≠ 0 := by exact_mod_cast h
          field_simp
          have : (s : ℚ) * s = 3 * (t * t) := by exact_mod_cast h2
          linarith
        have h5 := (by norm_num : Nat.Prime 3).irrational_sqrt
        apply h5
        refine ⟨|(s / t : ℚ)|, ?_⟩
        have : ((s / t : ℚ) : ℝ) ^ 2 = 3 := by exact_mod_cast h4
        rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs, this]
        norm_num
      subst h3
      simpa [g] using h2.symm
    · obtain ⟨n, h3, -⟩ := all t s (by rw [sq, sq]; omega)
      exact ⟨n + 1, by rw [h3, g, sq]⟩
  · rintro ⟨j, rfl⟩
    cases j with
    | zero => exact ⟨⟨0, rfl⟩, 0, rfl⟩
    | succ n => exact ⟨⟨x n, sq _⟩, y n, by rw [g, pell]; rw [← sq]; omega⟩

lemma val93 (n : ℕ) : A055793 (n + 2) = x n ^ 2 := by
  refine nth_eq (f := g) (strictMono_nat_of_lt_succ fun m => ?_) is93 (n + 1)
  cases m with
  | zero => exact Nat.zero_lt_one
  | succ m => exact Nat.pow_lt_pow_left (x_mono (Nat.lt_succ_self m)) (by norm_num)

lemma cheb (n : ℕ) : (Polynomial.Chebyshev.T ℤ (n : ℤ)).eval 7 = 1 + 6 * (y n : ℤ) ^ 2 ∧
    (Polynomial.Chebyshev.T ℤ ((n + 1 : ℕ) : ℤ)).eval 7 = 1 + 6 * (y (n + 1) : ℤ) ^ 2 := by
  induction n with
  | zero => simp [ys, x0, y0]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have h : (Polynomial.Chebyshev.T ℤ ((n + 1 + 1 : ℕ) : ℤ)) =
        2 * Polynomial.X * Polynomial.Chebyshev.T ℤ ((n + 1 : ℕ) : ℤ)
          - Polynomial.Chebyshev.T ℤ (n : ℤ) := by
      have := Polynomial.Chebyshev.T_add_two ℤ (n : ℤ)
      push_cast
      rw [← this]; congr 1
    rw [h]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    rw [ih.1, ih.2, ys (n + 1), xs, ys]
    have : (x n : ℤ) ^ 2 = 3 * (y n : ℤ) ^ 2 + 1 := by exact_mod_cast pell n
    push_cast
    linear_combination (-12 : ℤ) * this

lemma val_a (n : ℕ) : A098301 n = (y n : ℤ) ^ 2 := by
  rw [A098301, (cheb n).1]; omega

end OMA007655

open OMA.S_oeis_a007655_c2 OMA007655 in
theorem OMA.solution : type_of% @OMA.S_oeis_a007655_c2.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 : 4 * (A007655 (k + 1 + 1) : ℤ) = 2 * (x (k + 1) * y (k + 1)) := by
    exact_mod_cast val55 (k + 1)
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, val84, val93, val_a, xs, ys]
    push_cast
    ring
  · rw [h1, val84, val93, val_a]
    push_cast
    ring
  · rw [h1, val_a, (double (k + 1)).2]
    push_cast
    ring
