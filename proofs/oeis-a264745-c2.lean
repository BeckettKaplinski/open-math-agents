import OMAStatements.S_oeis_a264745_c2

open OMA.S_oeis_a264745_c2

private def f : ℤ → ℚ
  | .ofNat k => Nat.fib k
  | .negSucc k => (-1 : ℚ)^k * Nat.fib (k + 1)

private theorem step (t : ℤ) : f (t + 2) = f (t + 1) + f t := by
  cases t with
  | ofNat k =>
    change (Nat.fib (k + 2) : ℚ) = Nat.fib (k + 1) + Nat.fib k
    rw [Nat.fib_add_two, Nat.cast_add, add_comm]
  | negSucc k =>
    rcases k with _ | _ | k
    · change (1 : ℚ) = 0 + (-1)^0 * 1
      norm_num
    · change (Nat.fib 0 : ℚ) = (-1)^0 * (Nat.fib 1 : ℚ) + (-1)^1 * (Nat.fib 2 : ℚ)
      norm_num [Nat.fib]
    · change (-1 : ℚ)^k * Nat.fib (k+1) =
        (-1 : ℚ)^(k+1) * Nat.fib (k+2) + (-1 : ℚ)^(k+2) * Nat.fib (k+3)
      have hk : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) :=
        Nat.fib_add_two (n := k + 1)
      rw [hk, Nat.cast_add]
      simp only [pow_succ]
      ring

private theorem stride (m : ℕ) (t : ℤ) :
    f (t + 2 * (2 : ℤ)^(m+1)) =
      (A001566 m : ℚ) * f (t + (2 : ℤ)^(m+1)) - f t := by
  induction m generalizing t with
  | zero =>
    norm_num [A001566]
    have h₀ := step t
    have h₁ := step (t+1)
    have h₂ := step (t+2)
    rw [show t+1+2 = t+3 by omega, show t+1+1 = t+2 by omega] at h₁
    rw [show t+2+2 = t+4 by omega, show t+2+1 = t+3 by omega] at h₂
    linarith
  | succ m ih =>
    let d : ℤ := (2 : ℤ)^(m+1)
    have hd : (2 : ℤ)^(m+1+1) = 2*d := by rw [pow_succ]; ring
    rw [hd, A001566, Int.cast_sub, Int.cast_pow]
    norm_num only [Int.cast_ofNat]
    have h₀ := ih t
    have h₁ := ih (t+d)
    have h₂ := ih (t+2*d)
    change f (t+2*d) = (A001566 m : ℚ)*f (t+d)-f t at h₀
    change f (t+d+2*d) = (A001566 m : ℚ)*f (t+d+d)-f (t+d) at h₁
    change f (t+2*d+2*d) = (A001566 m : ℚ)*f (t+2*d+d)-f (t+2*d) at h₂
    rw [show t+d+d = t+2*d by ring] at h₁
    rw [show t+2*d+d = t+d+2*d by ring] at h₂
    rw [show t+2*(2*d) = t+2*d+2*d by ring, h₂, h₁]
    linear_combination h₀

private theorem reflected (m : ℕ) :
    f (1 - (2 : ℤ)^m) = (Nat.fib (2^m-1) : ℚ) := by
  cases m with
  | zero => norm_num [f, Nat.fib]
  | succ m =>
    let u : ℕ := 2^m
    have hu : 1 ≤ u := by dsimp [u]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hn : (2 : ℕ)^(m+1)-1 = 2*(u-1)+1 := by
      rw [pow_succ]
      change u*2-1 = _
      omega
    have hz : 1 - (2 : ℤ)^(m+1) = .negSucc (2*(u-1)) := by
      rw [pow_succ]
      have hc : (u : ℤ) = (2 : ℤ)^m := by simp [u]
      rw [← hc]
      omega
    rw [hz, hn]
    simp [f, pow_mul]

theorem OMA.solution : type_of% @OMA.S_oeis_a264745_c2.main := by
  intro n _
  let m := n-1
  let s : ℕ := 2^m
  let a : ℚ := A001566 m
  let b (j : ℕ) : ℚ := A n (j+1)
  have hb (j : ℕ) : b j = f ((s : ℤ)*(2*(j : ℤ)+1)+1) := by
    have hj : 2*(j+1)-1 = 2*j+1 := by omega
    have hc : ((s*(2*j+1)+1 : ℕ) : ℤ) = (s : ℤ)*(2*(j : ℤ)+1)+1 := by push_cast; ring
    rw [← hc]
    change (Nat.fib (s*(2*(j+1)-1)+1) : ℚ) = _
    rw [hj]
    rfl
  have hd : (2 : ℤ)^(m+1) = 2*(s : ℤ) := by simp [s, pow_succ, mul_comm]
  have hrec (j : ℕ) : b (j+2) = a*b (j+1)-b j := by
    simp only [hb, Nat.cast_add, Nat.cast_ofNat]
    have h := stride m ((s : ℤ)*(2*(j : ℤ)+1)+1)
    rw [hd] at h
    change _ = a * _ - _ at h
    convert h using 2 <;> ring
  have hzero : b 0 = (Nat.fib (s+1) : ℚ) := by
    change (Nat.fib (s*1+1) : ℚ) = _
    rw [mul_one]
  have hone : b 1 - a*b 0 = -(Nat.fib (s-1) : ℚ) := by
    have h := stride m (1-(s : ℤ))
    rw [hd, show 1-(s : ℤ)+2*(2*(s : ℤ)) = (s : ℤ)*(2*1+1)+1 by ring,
      show 1-(s : ℤ)+2*(s : ℤ) = (s : ℤ)*(2*0+1)+1 by ring] at h
    rw [hb, hb]
    norm_num only [Nat.cast_one, Nat.cast_zero]
    have hr : f (1-(s : ℤ)) = (Nat.fib (s-1) : ℚ) := by simpa [s] using reflected m
    change _ = a * _ - _ at h
    rw [hr] at h
    norm_num only [mul_zero, zero_add] at h
    linarith
  let X : PowerSeries ℚ := PowerSeries.X
  let C : ℚ →+* PowerSeries ℚ := PowerSeries.C
  let P := PowerSeries.mk b
  rw [show (Nat.fib (2^(n-1)+1) : ℚ) = b 0 from hzero.symm, mul_assoc]
  change X*(P*(1-C a*X+X^2)) = X*(C (b 0)-C (Nat.fib (s-1) : ℚ)*X)
  congr 1
  calc
    P*(1-C a*X+X^2) = P - X*(C a*P) + X*(X*P) := by dsimp [X,C,P]; ring
    _ = C (b 0)-X*C (Nat.fib (s-1) : ℚ) := by
      apply PowerSeries.ext
      intro k
      rcases k with _ | _ | k
      · simp [X,C,P, PowerSeries.coeff_C]
      · simpa [X,C,P, PowerSeries.coeff_C] using hone
      · simp only [X, C, P, map_sub, map_add, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
          Nat.succ_ne_zero, if_false, hrec]
        ring
    _ = C (b 0)-C (Nat.fib (s-1) : ℚ)*X := by ring
