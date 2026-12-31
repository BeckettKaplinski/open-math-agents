import OMAReductions.R_oeis_a307812_R2_H2_R1_H1_R1

/-!
After stripping the units digit, a residue determines nine digits, since none of the digits
can be zero. The factorization by induction uses the argument from
oeis-a307812.R2. The exponent reduction is adapted from the period
lemma of oeis-a305931.R1.H2.R1.
-/

namespace StripFive307812

private lemma smooth (xs : List ℕ) (digits : ∀ d ∈ xs, d = 1 ∨ d = 3 ∨ d = 7 ∨ d = 9) :
    ∃ a b : ℕ, xs.prod = 3^a * 7^b := by
  induction xs with
  | nil => exact ⟨0, 0, by simp⟩
  | cons d xs ih =>
    obtain ⟨a, b, h⟩ := ih fun y hy => digits y (List.mem_cons_of_mem _ hy)
    rw [List.prod_cons, h]
    rcases digits d List.mem_cons_self with rfl | rfl | rfl | rfl
    · exact ⟨a, b, by simp⟩
    · exact ⟨a+1, b, by rw [pow_succ]; ring⟩
    · exact ⟨a, b+1, by rw [pow_succ]; ring⟩
    · exact ⟨a+2, b, by rw [pow_add]; ring⟩

private lemma reduceExponent {x m : ℕ} (h : x.Coprime m) (a : ℕ) :
    x^a ≡ x^(a % m.totient) [MOD m] := by
  have key := ((Nat.ModEq.pow_totient h).pow (a / m.totient)).mul_left (x^(a % m.totient))
  rw [one_pow, mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] at key
  exact key

private lemma residue {n z M : ℕ} (h : n ≡ z [MOD 4*M]) :
    n*(5*n+1)/4 % M = z*(5*z+1)/4 % M := by
  have e : n*(5*n+1) % (4*M) = z*(5*z+1) % (4*M) := h.mul ((h.mul_left 5).add_right 1)
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, e]

private lemma blocks (t : ℕ) (ht : 10^8 ≤ t) (nz : 0 ∉ Nat.digits 10 t) :
    (Nat.digits 10 (t % 10^9)).length = 9 ∧
    (Nat.digits 10 (t % 10^9)).prod * (Nat.digits 10 (t / 10^9)).prod =
      (Nat.digits 10 t).prod := by
  let xs := Nat.digits 10 t
  have lt (d : ℕ) (h : d ∈ xs) : d < 10 := Nat.digits_lt_base (by decide) h
  have long : 9 ≤ xs.length := by
    by_contra! short
    exact ht.not_gt ((Nat.digits_length_le_iff (by decide : 1 < 10) t).mp
      (show xs.length ≤ 8 by omega))
  have repr := Nat.ofDigits_mod_pow_eq_ofDigits_take 9 (by decide : 0 < 10) xs lt
  rw [show Nat.ofDigits 10 xs = t from Nat.ofDigits_digits _ _] at repr
  have low : Nat.digits 10 (t % 10^9) = xs.take 9 := by
    rw [repr]
    apply Nat.digits_ofDigits 10 (by decide)
    · exact fun d hd => lt d (List.mem_of_mem_take hd)
    · intro h e
      have mem := List.getLast_mem (l := xs.take 9) h
      rw [e] at mem
      exact nz (List.mem_of_mem_take mem)
  have len : (Nat.digits 10 (t % 10^9)).length = 9 := by
    rw [low, List.length_take, min_eq_left long]
  refine ⟨len, ?_⟩
  rw [← List.prod_append, Nat.digits_append_digits (by decide : 0 < 10), len,
    Nat.mod_add_div]

end StripFive307812

open StripFive307812

theorem OMA.solution : OMA.R_oeis_a307812_R2_H2_R1_H1_R1.H1 := by
  intro n ho hf ht eq
  let t := n*(5*n+1)/4
  have allowed (d : ℕ) (h : d ∈ Nat.digits 10 t) : d = 1 ∨ d = 3 ∨ d = 7 ∨ d = 9 := by
    have lt : d < 10 := Nat.digits_lt_base (by decide) h
    have dvd : d ∣ n := eq ▸ List.dvd_prod h
    interval_cases d <;> omega
  obtain ⟨a, b, fact⟩ := smooth _ allowed
  have hn : n = 3^a * 7^b := eq.symm.trans fact
  refine ⟨a, b, hn, ?_⟩
  let m : ℕ := 4 * 10^9
  let z := (3^(a % m.totient) * 7^(b % m.totient)) % m
  have hmod : n ≡ z [MOD m] := by
    unfold Nat.ModEq z
    rw [Nat.mod_mod, hn]
    exact (reduceExponent (by decide : Nat.Coprime 3 m) a).mul
      (reduceExponent (by decide : Nat.Coprime 7 m) b)
  have hz : t % 10^9 = z*(5*z+1)/4 % 10^9 := residue hmod
  have nz : 0 ∉ Nat.digits 10 t := by
    intro h
    have := allowed 0 h
    omega
  obtain ⟨len, mul⟩ := blocks t ht nz
  have res := mul.trans eq
  rw [hz] at len res
  exact ⟨len, ⟨_, res.symm⟩, res⟩
