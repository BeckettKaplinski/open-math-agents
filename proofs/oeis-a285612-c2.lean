import OMAStatements.S_oeis_a285612_c2
import Mathlib

-- Problem: A285612 (corrected edition): diagonal of Rule 62 from the corner to the origin, base 10
-- Upstream: open-math-agents statements/oeis-a285612-c2.lean (declaration OMA.S_oeis_a285612_c2.main)
-- Credit: @raghad-dev1 (shorter proof; the first proof on main keeps its credit)

/-!
Rule 62 turns a cell ON iff at most two neighbours are ON and the cell or a neighbour is ON.
Off the axes, `(x, y)` with `e = |x| + |y|` is ON at stage `n` iff `e ≤ n` and (`e` is even or
`n ≤ e + 1`). This is an invariant once the four outermost axis cells are known to be ON, ON, OFF,
OFF. By symmetry the origin has 0 or 4 ON neighbours, so it stays OFF from stage 2 on.
-/

namespace OMA.A285612
open OMA.S_oeis_a285612_c2 PowerSeries

theorem rule : ∀ c l r d u : Bool,
    Nat.testBit 62 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat)) =
      ((c || l || r || d || u) && !(l && r && (d || u)) && !(d && u && (l || r))) := by decide

theorem symm (n : ℕ) : ∀ x y, state n x y = state n y x ∧ state n (-x) y = state n x y := by
  induction n with
  | zero => intro x y; simp [state, and_comm]
  | succ n ih =>
    intro x y
    have h1 := (ih (x + 1) y).2
    have h2 := (ih (x - 1) y).2
    rw [show -(x + 1) = -x - 1 by ring] at h1
    rw [show -(x - 1) = -x + 1 by ring] at h2
    simp only [state, rule, h1, h2, (ih x _).2, (ih x y).1, (ih (x - 1) y).1, (ih (x + 1) y).1,
      (ih x (y - 1)).1, (ih x (y + 1)).1]
    grind

theorem inv (n : ℕ) : ∀ x y : ℤ, 0 ≤ x → 0 ≤ y → 1 ≤ x + y →
    (x + y ≤ n ∧ (n ≤ x + y + 1 ∨ 1 ≤ x ∧ 1 ≤ y ∧ (x + y) % 2 = 0) → state n x y = true) ∧
    (n < x + y ∨ x + y + 2 ≤ n ∧ (1 ≤ x ∧ 1 ≤ y ∧ (x + y) % 2 = 1 ∨
      n ≤ x + y + 3 ∧ (x = 0 ∨ y = 0)) → state n x y = false) := by
  induction n with
  | zero => intro x y _ _ _; constructor <;> intro <;> simp [state] <;> omega
  | succ n ih =>
    have T := fun x y a b c => (ih x y a b c).1
    have F := fun x y a b c => (ih x y a b c).2
    intro x y hx hy hxy
    wlog h : 1 ≤ y generalizing x y
    · have := this y x hy hx (by omega) (by omega)
      rw [(symm _ x y).1]
      grind
    push_cast
    obtain rfl | hx := hx.eq_or_lt
    · simp only [state, rule, zero_sub, zero_add, (symm n 1 y).2]
      constructor
      · intro h
        rcases (by omega : n = 0 ∧ y = 1 ∨ 1 < y ∧ y = n + 1 ∨ y = n) with ⟨rfl, rfl⟩ | h | h
        · decide
        all_goals simp (disch := omega) [T, F]
      · intro h
        rcases (by omega : n + 1 < y ∨ y + 1 = n ∨ y + 2 = n) with h | h | h <;>
          simp (disch := omega) [T, F]
    · simp only [state, rule]
      constructor
      · intro h
        rcases (by omega : x + y = n + 1 ∨ x + y = n ∨ x + y + 1 = n ∨ x + y + 2 = n ∨
          x + y + 3 ≤ n) with h | h | h | h | h <;> simp (disch := omega) [T, F]
      · intro h
        rcases (by omega : n + 1 < x + y ∨ x + y < n ∧ 2 ≤ x ∨ x + y < n ∧ 2 ≤ y) with h | h | h <;>
          simp (disch := omega) [T, F]

theorem origin (n : ℕ) : state (n + 2) 0 0 = false := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h := symm (n + 2) 1 0
    have h' := symm (n + 2) 0 (-1)
    rw [state, rule, ih]
    simp only [zero_sub, zero_add]
    grind

theorem diag (n j : ℕ) (hn : 2 ≤ n) : state n j j = decide (1 ≤ j ∧ 2 * j ≤ n) := by
  obtain rfl | h := Nat.eq_zero_or_pos j
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simpa using origin m
  · have := inv n j j (by omega) (by omega) (by omega)
    grind

theorem closed (n : ℕ) (hn : 2 ≤ n) : 9 * a n = 10 ^ (n / 2 + 1) - 10 := by
  have : ∀ k, 9 * ∑ i ∈ Finset.range (k + 1), ((state n i i).toNat : ℤ) * 10 ^ i =
      10 ^ (min k (n / 2) + 1) - 10 := by
    intro k
    induction k with
    | zero => simp [show state n 0 0 = false by simpa using diag n 0 hn]
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih, diag n _ hn]
      by_cases h : 2 * (k + 1) ≤ n
      · rw [min_eq_left (by omega), min_eq_left (by omega)]
        simp [h]
        ring
      · rw [min_eq_right (by omega), min_eq_right (by omega)]
        simp [h]
  rw [← min_eq_right (Nat.div_le_self n 2), ← this n, ← Finset.sum_range_reflect, a]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [show (j : ℤ) - n = -((n + 1 - 1 - j : ℕ) : ℤ) by omega, (symm n _ _).2, (symm n _ _).1,
    (symm n _ _).2, Nat.add_sub_cancel]

theorem rec3 (n : ℕ) (hn : 4 < n) : a n = a (n - 1) + 10 * a (n - 2) - 10 * a (n - 3) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h0 := closed (m + 5) (by omega)
  have h1 := closed (m + 4) (by omega)
  have h2 := closed (m + 3) (by omega)
  have h3 := closed (m + 2) (by omega)
  rw [show (m + 5) / 2 = (m + 1) / 2 + 2 by omega] at h0
  rw [show (m + 4) / 2 = m / 2 + 2 by omega] at h1
  rw [show (m + 3) / 2 = (m + 1) / 2 + 1 by omega] at h2
  rw [show (m + 2) / 2 = m / 2 + 1 by omega] at h3
  simp only [Nat.succ_eq_add_one, show m + (4 + 1) = m + 5 by rfl,
    show m + 5 - 1 = m + 4 by rfl, show m + 5 - 2 = m + 3 by rfl, show m + 5 - 3 = m + 2 by rfl]
  ring_nf at *
  linarith

end OMA.A285612

theorem OMA.solution : type_of% @OMA.S_oeis_a285612_c2.main := by
  have c := OMA.A285612.closed
  have q : ∀ n : ℕ, 1 < n → (OMA.S_oeis_a285612_c2.a n : ℚ) = (10 ^ (n / 2 + 1) - 10) / 9 :=
    fun n hn => by rw [eq_div_iff (by norm_num), mul_comm]; exact_mod_cast c n hn
  refine ⟨?_, fun n hn _ => by rw [q n hn]; ring, fun n hn h => ?_, OMA.A285612.rec3⟩
  · open PowerSeries OMA.S_oeis_a285612_c2 in
    rw [show ((1 - X) * (1 - 10 * X ^ 2) : ℤ⟦X⟧) =
        1 - X ^ 1 - C 10 * X ^ 2 + C 10 * X ^ 3 by simp only [map_ofNat]; ring,
      show (1 - X ^ 2 + 10 * X ^ 4 : ℤ⟦X⟧) = 1 - X ^ 2 + X ^ 4 * C 10 by
        simp only [map_ofNat]; ring]
    ext n
    simp only [mul_add, mul_sub, mul_one, mul_left_comm _ (PowerSeries.C _), map_add, map_sub,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_X_pow',
      PowerSeries.coeff_X_pow, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    by_cases h : 4 < n
    · have := OMA.A285612.rec3 n h
      simp only [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega, if_true, this]
      repeat rw [if_neg (by omega)]
      ring
    · have v0 : a 0 = 1 := by decide
      have v1 : a 1 = 1 := by decide
      have v2 := c 2 le_rfl
      have v3 := c 3 (by omega)
      have v4 := c 4 (by omega)
      interval_cases n <;> norm_num at * <;> omega
  · rw [q n hn, show (n + 1) / 2 = n / 2 + 1 by omega]
