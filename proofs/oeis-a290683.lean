import OMAStatements.S_oeis_a290683

namespace OMA.S_oeis_a290683

lemma far (n : ℕ) (x y : ℤ) (h : x < -n ∨ n < x ∨ y < -n ∨ n < y) :
    state n (x,y) = decide (0 < n) := by
  induction n generalizing x y with
  | zero =>
    simp only [state,decide_eq_decide,Prod.mk.injEq]
    omega
  | succ n ih =>
    simp only [state,nbrs,ih x y (by omega),ih (x+1) y (by omega),ih (x-1) y (by omega),
      ih x (y+1) (by omega),ih x (y-1) (by omega),List.countP_cons,List.countP_nil]
    cases n <;> simp only [Nat.zero_lt_succ,decide_true] <;> rfl

lemma full (n : ℕ) (h : 4 ≤ n) : ∀ p, state n p = true := by
  induction n,h using Nat.le_induction with
  | base =>
    rintro ⟨x,y⟩
    by_cases b : x < -4 ∨ 4 < x ∨ y < -4 ∨ 4 < y
    · rw [far 4 x y (by omega)]
      rfl
    have e : ∀ i j : Fin 9, state 4 ((i.val : ℤ)-4, (j.val : ℤ)-4) =
        true := by decide +kernel
    have h := e ⟨(x+4).toNat,by omega⟩ ⟨(y+4).toNat,by omega⟩
    dsimp only at h
    rwa [show ((x+4).toNat : ℤ)-4=x by omega,show ((y+4).toNat : ℤ)-4=y by omega] at h
  | succ n h ih =>
    intro p
    simp only [state,nbrs,List.countP_cons,List.countP_nil,ih]
    rfl

lemma vals : a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 7 ∧ a 3 = 7 ∧ a 4 = 31 ∧ a 5 = 63 := by decide +kernel

lemma closed (n : ℕ) (h : 4 ≤ n) : (a n : ℚ) = 2 ^ (1 + n) - 1 := by
  simp only [a,full n h,↓reduceIte,Nat.cast_sum,Nat.cast_pow,Nat.cast_ofNat]
  have e := Finset.sum_range_reflect (fun i => (2 : ℚ)^i) (n+1)
  simp only [Nat.add_sub_cancel] at e
  rw [e,
    geom_sum_eq (by norm_num : (2:ℚ) ≠ 1), add_comm n 1]
  norm_num

lemma recQ (n : ℕ) (h : 6 ≤ n) : (a n : ℚ) = 3 * a (n - 1) - 2 * a (n - 2) := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
  simp (disch := omega) [closed,pow_add]
  ring

end OMA.S_oeis_a290683

open OMA.S_oeis_a290683 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a290683.main := by
  refine ⟨?_, closed, ?_⟩
  · rw [A,eq_mul_inv_iff_mul_eq (by simp),
      show (((1 - X) * (1 - 2 * X)) : ℚ⟦X⟧) = 1-3*X+2*X^2 by ring]
    ext (_|_|_|_|_|_|m) <;>
      simp [vals,mul_add,mul_sub,← mul_assoc,coeff_mul_X_pow',coeff_one,← map_ofNat C] <;> norm_num
    have h := recQ (m+6) (by omega)
    simp [Nat.add_assoc] at h ⊢
    linarith only [h]
  · intro n h
    qify
    exact recQ n h
