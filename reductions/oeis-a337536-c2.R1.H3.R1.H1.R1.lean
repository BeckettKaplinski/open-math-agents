import OMAReductions.R_oeis_a337536_c2_R1_H3_R1

-- Reduction oeis-a337536-c2.R1.H3.R1.H1.R1 of step oeis-a337536-c2.R1.H3.R1.H1
-- Credit: @PythonProgrammer77

namespace OMA.R_oeis_a337536_c2_R1_H3_R1_H1_R1

open OMA.S_oeis_a337536_c2

/-- A positive gap of at most one place value below a multiple of the
next place value gives a digit b−1. This also supplies the size bound. -/
theorem from_below {b n m q e : ℕ} (hb : 4 ≤ b) (hm : 1 ≤ m) (he : 0 < e)
    (he' : e ≤ b^m) (eq : n + e = q * b ^ (m+1)) :
    b*(b-1) ≤ n ∧ hasMaxDigit n b := by
  cases q with
  | zero => simp at eq; omega
  | succ q =>
    have bp : 0 < b := by omega
    have decomp : ((b-1) + q*b + 1) * b^m = n + e := by
      rw [eq, show b-1+q*b+1 = (q+1)*b by rw [Nat.succ_mul]; omega, pow_succ]
      ring
    rw [add_mul, one_mul] at decomp
    have low : (b-1+q*b) * b^m ≤ n := by omega
    have div : n / b^m = b-1+q*b :=
      Nat.div_eq_of_lt_le low (by rw [add_mul, one_mul]; omega)
    constructor
    · rw [mul_comm]
      exact (Nat.mul_le_mul (Nat.le_add_right _ _)
        (show b ≤ b^m by simpa using Nat.pow_le_pow_right bp hm)).trans low
    · have lift_digit (k x d : ℕ) (h : d ∈ Nat.digits b (x / b^k)) :
          d ∈ Nat.digits b x := by
        induction k generalizing x with
        | zero => simpa using h
        | succ k ih =>
          have hx : 0 < x := by
            by_contra! h'
            simp [show x = 0 by omega] at h
          rw [Nat.digits_def' (by omega : 1 < b) hx]
          apply List.mem_cons_of_mem
          apply ih
          rwa [Nat.div_div_eq_div_mul, ← pow_succ']
      refine ⟨b-1, lift_digit m n _ ?_, rfl⟩
      rw [div, Nat.digits_def' (by omega : 1 < b) (by omega),
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : b-1 < b)]
      exact List.mem_cons_self

/-- The first two terms of the binomial expansion underestimate the
power by at most the quadratic Taylor bound. Doubling avoids fractions. -/
theorem error_bound (x q : ℕ) :
    ∃ e : ℕ, 0 < e ∧ 2*e ≤ (q+2)*(q+1)*(x+1)^q ∧
      x^(q+1)*(x+(q+2)) + e = (x+1)^(q+2) := by
  induction q with
  | zero => exact ⟨1, by decide, by simp, by ring⟩
  | succ q ih =>
    obtain ⟨e, he, hbound, heq⟩ := ih
    refine ⟨e*(x+1)+(q+2)*x^(q+1), by positivity, ?_, ?_⟩
    · calc
        2*(e*(x+1)+(q+2)*x^(q+1)) = 2*e*(x+1) + (2*(q+2))*x^(q+1) := by ring
        _ ≤ (q+2)*(q+1)*(x+1)^q*(x+1) + (2*(q+2))*(x+1)^(q+1) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hbound)
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
        _ = _ := by ring
    · calc
        _ = (x^(q+1)*(x+(q+2))+e)*(x+1) := by ring
        _ = _ := by rw [heq]; ring

/-- At every scale s ≥ 1 there is a band of exponents in which the
base 3^w*(3^t+1) works. Neither primality nor a bound on the exponents is needed. -/
theorem band (i j s t w r : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hi : i = 3^s*t+(w*3^s+r)) (hj : j = (3^s-1)*t+(w*3^s+r)+s)
    (small : 3^(r+w) * (3^s * (3^s-1)) ≤ 2*(3^t+1)) :
    let n := 3^i + 3^j
    ∃ b : ℕ, 4 ≤ b ∧ b*(b-1) ≤ n ∧ hasMaxDigit n b := by
  have h3 : 3 ≤ 3^s := Nat.pow_le_pow_right (by decide : 0 < 3) hs
  have ht3 : 3 ≤ 3^t := Nat.pow_le_pow_right (by decide : 0 < 3) ht
  obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le (show 2 ≤ 3^s by omega)
  have hq' : 3^s = q+2 := by omega
  have hm : 3^s-1 = q+1 := by omega
  rw [hm, hq'] at small
  let x := 3^t
  let A := 3^r
  let c := 3^w
  have hc : 0 < c := by unfold c; positivity
  have hb : 4 ≤ c*(x+1) := le_trans (by unfold x; omega : 4 ≤ x+1) (Nat.le_mul_of_pos_left _ hc)
  rw [pow_add (3:ℕ) r w] at small
  obtain ⟨e, he, hbound, heq⟩ := error_bound x q
  have hp : 0 < A := by unfold A; positivity
  refine ⟨c*(x+1), hb, from_below (q := A) (e := A*c^(q+2)*e) (m := q+1) hb
    (by omega) (by positivity) ?_ ?_⟩
  · have h : 2*(A*c^(q+2)*e) ≤ 2*(c*(x+1))^(q+1) := by
      calc
        _ = A*c^(q+2)*(2*e) := by ring
        _ ≤ A*c^(q+2)*((q+2)*(q+1)*(x+1)^q) := Nat.mul_le_mul_left _ hbound
        _ = (A*c*((q+2)*(q+1)))*(c^(q+1)*(x+1)^q) := by ring
        _ ≤ 2*(x+1)*(c^(q+1)*(x+1)^q) := Nat.mul_le_mul_right _ small
        _ = _ := by rw [mul_pow]; ring
    omega
  · rw [hi, hj, hm, hq', pow_add (3:ℕ) ((q+2)*t),
      pow_add (3:ℕ) ((q+1)*t+(w*(q+2)+r)), pow_add (3:ℕ) ((q+1)*t), hq',
      pow_add (3:ℕ) (w*(q+2)), mul_comm (q+2) t, mul_comm (q+1) t, pow_mul, pow_mul, pow_mul]
    change x^(q+2)*(c^(q+2)*A) + x^(q+1)*(c^(q+2)*A)*(q+2) +
      A*c^(q+2)*e = A*(c*(x+1))^(q+1+1)
    calc
      _ = A*c^(q+2)*(x^(q+1)*(x+(q+2))+e) := by ring
      _ = _ := by rw [heq, mul_pow]; ring

private theorem reduce_exp (i : ℕ) : 3^i ≡ 3^(i%16) [MOD 64] := by
  have h := Nat.ModEq.pow (i/16) (by decide : 3^16 ≡ 1 [MOD 64])
  have h' := (Nat.ModEq.refl (3^(i%16))).mul h
  rwa [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at h'

/-- A base-four test for the 136 ordered residue pairs mod 16 with a
maximal digit in position one or two. -/
private theorem sieve (i j : ℕ)
    (miss : ¬ ∃ b : ℕ, 4 ≤ b ∧ b*(b-1) ≤ 3^i + 3^j ∧ hasMaxDigit (3^i + 3^j) b) :
    let w := (3^(i%16) + 3^(j%16)) % 64
    w % 16 < 12 ∧ w < 48 := by
  have h : (3^i+3^j)%64 = (3^(i%16)+3^(j%16))%64 := (reduce_exp i).add (reduce_exp j)
  dsimp only
  rw [← h, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 64)]
  set n := 3^i+3^j
  constructor
  · by_contra! high
    apply miss
    exact ⟨4, by decide, from_below (q := n/16+1) (m := 1) (e := 16-n%16)
      (by decide) (by decide) (by omega) (by norm_num; omega) (by norm_num; omega)⟩
  · by_contra! high
    apply miss
    exact ⟨4, by decide, from_below (q := n/64+1) (m := 2) (e := 64-n%64)
      (by decide) (by decide) (by omega) (by norm_num; omega) (by norm_num; omega)⟩

/-- Below the first band. The base-four conditions are periodic in both
exponents with period 16. Here the smaller exponent may be zero. -/
def H1 : Prop :=
  ∀ i j : ℕ, j < i → i < 3*(i-j+1) →
    let k := 3^i + 3^j
    let v := (3^(i%16)+3^(j%16)) % 64
    256 < k → (k+1).Prime → v%16 < 12 → v < 48 →
    ∃ b : ℕ, 4 ≤ b ∧ b*(b-1) ≤ k ∧ hasMaxDigit k b

/-- In the gaps above the first band. For each s the equation fixes the
offset w*3^s+r. Only the minimal r is needed, by Euclidean division. -/
def H2 : Prop :=
  ∀ i j : ℕ, j < i → 3*(i-j+1) ≤ i →
    let k := 3^i + 3^j
    let v := (3^(i%16)+3^(j%16)) % 64
    256 < k → (k+1).Prime → v%16 < 12 → v < 48 →
    (∀ s w r : ℕ, 1 ≤ s → r < 3^s →
      i = 3^s*(i-j+s)+(w*3^s+r) →
      2*(3^(i-j+s)+1) < 3^(r+w)*(3^s*(3^s-1))) →
    ∃ b : ℕ, 4 ≤ b ∧ b*(b-1) ≤ k ∧ hasMaxDigit k b

theorem main : H1 → H2 → OMA.R_oeis_a337536_c2_R1_H3_R1.H1 := by
  intro h₁ h₂
  have ordered (i j : ℕ) (hji : j < i)
      (hk : 256 < 3^i+3^j) (hp : (3^i+3^j+1).Prime) :
      ∃ b : ℕ, 4 ≤ b ∧ b*(b-1) ≤ 3^i+3^j ∧ hasMaxDigit (3^i+3^j) b := by
    by_contra miss
    obtain ⟨u,v⟩ := sieve i j miss
    rcases lt_or_ge i (3*(i-j+1)) with lo | hi
    · exact miss (h₁ i j hji lo hk hp u v)
    apply miss
    apply h₂ i j hji hi hk hp u v
    intro s w r hs _ eq
    by_contra! small
    apply miss
    refine band i j s (i-j+s) w r hs (by omega) eq ?_ small
    have hpos : 1 ≤ 3^s := Nat.one_le_pow _ _ (by decide)
    have hmul : i-j+s ≤ 3^s*(i-j+s) := Nat.le_mul_of_pos_left _ hpos
    rw [Nat.sub_mul, one_mul]
    omega
  intro i j ne
  dsimp only
  rcases ne.lt_or_gt with hij | hji
  · rw [add_comm (3^i) (3^j)]
    exact ordered j i hij
  · exact ordered i j hji

end OMA.R_oeis_a337536_c2_R1_H3_R1_H1_R1
