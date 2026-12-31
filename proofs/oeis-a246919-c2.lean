import OMAStatements.S_oeis_a246919_c2

/-!
Proof for oeis-a246919-c2.

Known result: @mariebks published a written proof (https://github.com/lefttosolve2/open-math-agents/issues/183677) and
@PythonProgrammer77 a Lean proof of the generating function (https://github.com/lefttosolve2/open-math-agents/pull/299395). A corrected
edition was also proposed by @pankajarm in pull request #404108 (closed). This proof was written independently.

Idea: with z = |2x - n| the condition is (2y - z)(2y + z) = 3 n^2. The two factors have the parity of n, and for 4 | n both are
divisible by 4, so the smaller one is at least 1, 2 or 4 and y is largest when it equals that. This gives a(2k+1) = 3k^2+3k+1,
a(4k+2) = 6k^2+6k+2 and a(4k) = 3k^2+1, except that n = 1, 2, 4 have no cevian other than y = n.
-/

open OMA.S_oeis_a246919_c2

namespace OMA.P_oeis_a246919_c2

/-- The two factors. -/
lemma fac {n y : ℕ} (hn : 0 < n) (h : y ∈ cevians n) : ∃ A B : ℤ, 0 < A ∧ 0 < B ∧ A * B = 3 * n ^ 2 ∧ A + B = 4 * y ∧ ∃ x : ℤ, B = 2 * y + 2 * x - n ∧ A = 2 * y - 2 * x + n := by
  obtain ⟨_, x, hx⟩ := h
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hy : (0 : ℤ) ≤ y := by positivity
  have p : (2 * (y : ℤ) - 2 * x + n) * (2 * y + 2 * x - n) = 3 * n ^ 2 := by linear_combination (-4) * hx
  have q : 0 < (2 * (y : ℤ) - 2 * x + n) * (2 * y + 2 * x - n) := by rw [p]; positivity
  rcases (mul_pos_iff.mp q) with ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨_, _, a, b, p, by ring, x, rfl, rfl⟩
  · linarith

lemma low {n y : ℕ} (hn : 0 < n) (h : y ∈ cevians n) : 3 * n ^ 2 ≤ 4 * y ^ 2 := by
  obtain ⟨A, B, _, _, h1, h2, _⟩ := fac hn h
  have : (3 * n ^ 2 : ℤ) ≤ 4 * y ^ 2 := by nlinarith [sq_nonneg (A - B)]
  exact_mod_cast this

lemma up_odd {n y : ℕ} (hn : 0 < n) (h : y ∈ cevians n) : 4 * y ≤ 3 * n ^ 2 + 1 := by
  obtain ⟨A, B, a, b, h1, h2, _⟩ := fac hn h
  have : (4 * y : ℤ) ≤ 3 * n ^ 2 + 1 := by nlinarith [mul_nonneg (show 0 ≤ A - 1 by omega) (show 0 ≤ B - 1 by omega)]
  exact_mod_cast this

lemma up_two {n y k : ℕ} (hn : 0 < n) (e : n = 2 * k) (h : y ∈ cevians n) : 8 * y ≤ 3 * n ^ 2 + 4 := by
  obtain ⟨A, B, a, b, h1, h2, x, h3, h4⟩ := fac hn h
  have : (8 * y : ℤ) ≤ 3 * n ^ 2 + 4 := by nlinarith [mul_nonneg (show 0 ≤ A - 2 by omega) (show 0 ≤ B - 2 by omega)]
  exact_mod_cast this

lemma up_four {n y k : ℕ} (hn : 0 < n) (e : n = 4 * k) (h : y ∈ cevians n) : 16 * y ≤ 3 * n ^ 2 + 16 := by
  obtain ⟨A, B, a, b, h1, h2, x, h3, h4⟩ := fac hn h
  -- with A = 2 a', B = 2 b' the sum a' + b' = 2 y is even and the product 12 k ^ 2 is even
  obtain ⟨a', ha⟩ : ∃ a', A = 2 * a' := ⟨y - x + 2 * k, by omega⟩
  obtain ⟨b', hb⟩ : ∃ b', B = 2 * b' := ⟨y + x - 2 * k, by omega⟩
  have s : a' + b' = 2 * y := by omega
  have p : a' * b' = 2 * (6 * k ^ 2) := by
    rw [ha, hb, e] at h1; push_cast at h1; linarith
  have ea : Even a' := by
    rcases Int.even_mul.mp (⟨6 * (k : ℤ) ^ 2, by rw [p]; ring⟩ : Even (a' * b')) with h | ⟨c, hc⟩
    · exact h
    · exact ⟨y - c, by omega⟩
  obtain ⟨c, hc⟩ := ea
  have : (16 * y : ℤ) ≤ 3 * n ^ 2 + 16 := by nlinarith [mul_nonneg (show 0 ≤ A - 4 by omega) (show 0 ≤ B - 4 by omega)]
  exact_mod_cast this

lemma a_odd (k : ℕ) (hk : 1 ≤ k) : a (2 * k + 1) = 3 * k ^ 2 + 3 * k + 1 := by
  refine IsGreatest.csSup_eq ⟨⟨by nlinarith, 3 * k ^ 2 + 4 * k + 1, by push_cast; ring⟩, fun y hy => ?_⟩
  have := up_odd (by omega) hy
  nlinarith

lemma a_two (k : ℕ) (hk : 1 ≤ k) : a (4 * k + 2) = 6 * k ^ 2 + 6 * k + 2 := by
  refine IsGreatest.csSup_eq ⟨⟨by nlinarith, 6 * k ^ 2 + 8 * k + 2, by push_cast; ring⟩, fun y hy => ?_⟩
  have := up_two (k := 2 * k + 1) (by omega) (by ring) hy
  nlinarith

lemma a_four (k : ℕ) (hk : 2 ≤ k) : a (4 * k) = 3 * k ^ 2 + 1 := by
  refine IsGreatest.csSup_eq ⟨⟨by nlinarith, 3 * k ^ 2 + 2 * k - 1, by push_cast; ring⟩, fun y hy => ?_⟩
  have := up_four (k := k) (by omega) rfl hy
  nlinarith

lemma a_none (n : ℕ) (h : ∀ y, y ∉ cevians n) : a n = 0 := by
  rw [a, Set.eq_empty_of_forall_notMem h]; simp

lemma a1 : a 1 = 0 := a_none 1 fun y hy => by
  have := low (by norm_num) hy
  have := up_odd (by norm_num) hy
  exact hy.1 (by nlinarith)

lemma a2 : a 2 = 0 := a_none 2 fun y hy => by
  have h1 := low (by norm_num) hy
  have h2 := up_two (k := 1) (by norm_num) rfl hy
  have h3 : y ≤ 2 := by omega
  have := hy.1
  interval_cases y <;> omega

lemma a4 : a 4 = 0 := a_none 4 fun y hy => by
  have h1 := low (by norm_num) hy
  have h2 := up_four (k := 1) (by norm_num) rfl hy
  have h3 : y ≤ 4 := by omega
  have := hy.1
  interval_cases y <;> omega

lemma R (n : ℕ) (hn : 16 < n) : (a n : ℤ) = 3 * a (n - 4) - 3 * a (n - 8) + a (n - 12) := by
  rcases Nat.even_or_odd' n with ⟨m, h | h⟩
  · rcases Nat.even_or_odd' m with ⟨k, h' | h'⟩
    · obtain ⟨t, rfl⟩ : ∃ t, k = t + 5 := ⟨k - 5, by omega⟩
      rw [show n = 4 * (t + 5) by omega, show 4 * (t + 5) - 4 = 4 * (t + 4) by omega, show 4 * (t + 5) - 8 = 4 * (t + 3) by omega,
        show 4 * (t + 5) - 12 = 4 * (t + 2) by omega, a_four _ (by omega), a_four _ (by omega), a_four _ (by omega), a_four _ (by omega)]
      push_cast; ring
    · obtain ⟨t, rfl⟩ : ∃ t, k = t + 4 := ⟨k - 4, by omega⟩
      rw [show n = 4 * (t + 4) + 2 by omega, show 4 * (t + 4) + 2 - 4 = 4 * (t + 3) + 2 by omega,
        show 4 * (t + 4) + 2 - 8 = 4 * (t + 2) + 2 by omega, show 4 * (t + 4) + 2 - 12 = 4 * (t + 1) + 2 by omega,
        a_two _ (by omega), a_two _ (by omega), a_two _ (by omega), a_two _ (by omega)]
      push_cast; ring
  · obtain ⟨t, rfl⟩ : ∃ t, m = t + 8 := ⟨m - 8, by omega⟩
    rw [show n = 2 * (t + 8) + 1 by omega, show 2 * (t + 8) + 1 - 4 = 2 * (t + 6) + 1 by omega,
      show 2 * (t + 8) + 1 - 8 = 2 * (t + 4) + 1 by omega, show 2 * (t + 8) + 1 - 12 = 2 * (t + 2) + 1 by omega,
      a_odd _ (by omega), a_odd _ (by omega), a_odd _ (by omega), a_odd _ (by omega)]
    push_cast; ring

lemma vals : a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 7 ∧ a 4 = 0 ∧ a 5 = 19 ∧ a 6 = 14 ∧ a 7 = 37 ∧ a 8 = 13 ∧ a 9 = 61 ∧ a 10 = 38 ∧ a 11 = 91 ∧ a 12 = 28 ∧ a 13 = 127 ∧ a 14 = 74 ∧ a 15 = 169 ∧ a 16 = 49 :=
  ⟨a1, a2, a_odd 1 (by norm_num), a4, a_odd 2 (by norm_num), a_two 1 (by norm_num), a_odd 3 (by norm_num), a_four 2 (by norm_num), a_odd 4 (by norm_num), a_two 2 (by norm_num), a_odd 5 (by norm_num), a_four 3 (by norm_num), a_odd 6 (by norm_num), a_two 3 (by norm_num), a_odd 7 (by norm_num), a_four 4 (by norm_num)⟩

open PowerSeries in
theorem result :
    (∀ n : ℕ, 16 < n → (a n : ℤ) = 3 * a (n - 4) - 3 * a (n - 8) + a (n - 12)) ∧
    mk (fun n => if n = 0 then 0 else (a n : ℤ)) * ((1 - X) ^ 3 * (1 + X) ^ 3 * (1 + X ^ 2) ^ 3) =
      (X ^ 3 * (7 + 19 * X ^ 2 + 14 * X ^ 3 + 16 * X ^ 4 + 13 * X ^ 5 + 4 * X ^ 6 - 4 * X ^ 7 +
        X ^ 8 - 11 * X ^ 9 + X ^ 10 + 2 * X ^ 11 + 4 * X ^ 13) : PowerSeries ℤ) := by
  refine ⟨R, ?_⟩
  set f : ℕ → ℤ := fun n => if n = 0 then 0 else (a n : ℤ) with hf
  have e : mk f * ((1 - X) ^ 3 * (1 + X) ^ 3 * (1 + X ^ 2) ^ 3) =
    mk f - C 3 * (X ^ 4 * mk f) + C 3 * (X ^ 8 * mk f) - X ^ 12 * mk f := by
    rw [show (C 3 : ℤ⟦X⟧) = 3 from map_ofNat C 3]; ring
  have e' : (X ^ 3 * (7 + 19 * X ^ 2 + 14 * X ^ 3 + 16 * X ^ 4 + 13 * X ^ 5 + 4 * X ^ 6 - 4 * X ^ 7 +
      X ^ 8 - 11 * X ^ 9 + X ^ 10 + 2 * X ^ 11 + 4 * X ^ 13) : ℤ⟦X⟧) =
      C 7 * X ^ 3 + C 19 * X ^ 5 + C 14 * X ^ 6 + C 16 * X ^ 7 + C 13 * X ^ 8 + C 4 * X ^ 9 - C 4 * X ^ 10 + X ^ 11 - C 11 * X ^ 12 +
      X ^ 13 + C 2 * X ^ 14 + C 4 * X ^ 16 := by
    simp only [map_ofNat]; ring
  rw [e, e']
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_mk]
  by_cases hn : n < 17
  · obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16⟩ := vals
    interval_cases n <;> norm_num [hf, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]
  · have h := R n (by omega)
    have g : ∀ t, t < n → f (n - t) = a (n - t) := fun t ht => if_neg (by omega)
    have z : ∀ t < 17, ¬ (n = t) := fun t ht => by omega
    have g0 : f n = a n := if_neg (by omega)
    rw [if_pos (show 4 ≤ n by omega), if_pos (show 8 ≤ n by omega), if_pos (show 12 ≤ n by omega), g0, g 4 (by omega), g 8 (by omega), g 12 (by omega)]
    simp only [z 3 (by norm_num), z 5 (by norm_num), z 6 (by norm_num), z 7 (by norm_num), z 8 (by norm_num), z 9 (by norm_num), z 10 (by norm_num), z 11 (by norm_num), z 12 (by norm_num), z 13 (by norm_num), z 14 (by norm_num), z 16 (by norm_num), if_false]
    linarith

end OMA.P_oeis_a246919_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a246919_c2.main :=
  OMA.P_oeis_a246919_c2.result
