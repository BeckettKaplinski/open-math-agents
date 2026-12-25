import OMAStatements.S_oeis_a308482

/-!
# Disproof of oeis-a308482

A308482 asks whether any composite other than 189 satisfies `T_{c-1} ≡ (c/3)·3^(c-1) (mod c^2)`.
`c = 413343 = 3^10 · 7` does: `3 ∣ c`, so `(c/3) = 0`, and `c^2 ∣ T_{c-1}`.

Certificate: exact binary splitting. With `t n j = C(n,2j)·C(2j,j)` one has
`t n (j+1)·(j+1)^2 = t n j·(n-2j)(n-2j-1)`. `F n d a = (P, Q, S)` satisfies
`t n (a+2^d)·Q = t n a·P` and `(∑_{a ≤ j < a+2^d} t n j)·Q = t n a·S`, so for `n = 413342`
the kernel computes `T n = S/Q` exactly with a balanced product tree of depth 18.
-/

open Finset Nat OMA.S_oeis_a308482

def t (n j : ℕ) := n.choose (2 * j) * (2 * j).choose j

def F (n d : ℕ) : ℕ → ℕ × ℕ × ℕ :=
  d.rec (fun a => ((n.sub (a.add a)).mul (n.sub (a.add a.succ)), a.succ.mul a.succ, a.succ.mul a.succ)) fun d f a =>
    let x := f a
    let y := f (a.add (2 ^ d))
    (x.1.mul y.1, x.2.1.mul y.2.1, (x.2.2.mul y.2.1).add (x.1.mul y.2.2))

theorem H (n d) : ∀ a, t n a * (F n d a).1 = t n (a + 2 ^ d) * (F n d a).2.1 ∧
    t n a * (F n d a).2.2 = (∑ j ∈ range (2 ^ d), t n (a + j)) * (F n d a).2.1 := by
  induction d with
  | zero =>
    have e j : t n j * (j ! * j !) = n.descFactorial (2 * j) := by
      rw [descFactorial_eq_factorial_mul_choose, t, two_mul, ← add_choose_mul_factorial_mul_factorial j]
      ring
    refine fun a => ⟨mul_right_cancel₀ (mul_self_ne_zero.2 a.factorial_ne_zero) ?_, by simp [F]⟩
    have := e (a + 1)
    rw [mul_add_one, descFactorial_succ, descFactorial_succ, ← e, factorial_succ] at this
    change _ * ((n - (a + a)) * (n - (a + a + 1))) * _ = t n (a + 1) * ((a + 1) * (a + 1)) * _
    rw [← two_mul]
    linarith
  | succ d h =>
    intro a
    have := h a
    have := h (a + 2 ^ d)
    simp only [F, sub_eq, add_eq, mul_eq, pow_succ, mul_two, sum_range_add, ← add_assoc] at *
    grind

/-- 189 is not the only composite: `c = 413343 = 3^10·7` also satisfies
`T_{c-1} ≡ (c/3)·3^(c-1) (mod c^2)`, since `3 ∣ c` makes `(c/3) = 0` and `c^2 ∣ T_{c-1}`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a308482.main) := by
  intro h
  obtain ⟨n, m⟩ : ∃ n, n = 413342 := ⟨_, rfl⟩
  have ⟨p, q⟩ : 0 < (F n 18 0).2.1 ∧ 413343 ^ 2 * (F n 18 0).2.1 ∣ (F n 18 0).2.2 := by
    subst m
    decide +kernel
  have e := (H n 18 0).2
  have : 413343 ^ 2 ∣ T n := by
    refine Nat.dvd_of_mul_dvd_mul_right p (q.trans (dvd_of_eq ?_))
    rw [T, eventually_constant_sum (N := 2 ^ 18) (fun j _ => by rw [choose_eq_zero_of_lt (by omega), zero_mul]) (by omega)]
    simpa [t] using e
  subst m
  exact absurd ((h 413343 (by norm_num) (by norm_num)).1 (by
    rw [show jacobiSym ((413343 : ℕ) : ℤ) 3 = 0 by norm_num, zero_mul]
    exact Int.modEq_zero_iff_dvd.2 (mod_cast this))) (by norm_num)
