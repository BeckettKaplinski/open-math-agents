import OMAReductions.R_oeis_a065764_R1
import Mathlib

-- Reduction oeis-a065764.R1.H2.R1 of step oeis-a065764.R1.H2
-- Credit: @JJYYY-JJY

/-!
Write x = q^e, y = r^f, A = q(r-1), B = r(q-1) with q < r.
A collision forces A x² - B y² = A - B. Since B < A < 2B, y/x is
a lower continued fraction convergent to √(A/B) by Legendre's theorem.
The first two digits of each repunit also determine a congruence for
the other base modulo the square of the first. The two open problems
below ask for exclusions along these convergents, with a separate
parity restriction in the Mersenne case. Both allow composite sums.
-/

namespace OMA.R_oeis_a065764_R1_H2_R1

open Finset

/-- The smaller base is two. The shorter length must be 3 modulo 4. -/
def H1 : Prop :=
  ∀ r e f n : ℕ, r.Prime → r % 4 = 1 → Odd f → 2 ≤ f → f < e →
    2 ^ (2 * e + 1) + r ≡ 2 + 2 * r [MOD r ^ 2] →
    let α := Real.sqrt (2 * ((r : ℝ) - 1) / r)
    (r : ℝ) ^ f / 2 ^ e < α →
    (r : ℚ) ^ f / 2 ^ e ≠ α.convergent n

/-- Two odd prime bases. Screen both prime powers before testing convergents. -/
def H2 : Prop :=
  ∀ q r e f n : ℕ, q.Prime → r.Prime → 2 < q → q < r → 2 ≤ f → f < e →
    q ^ (2 * e + 1) + r ≡ q + q * r [MOD r ^ 2] →
    r ^ (2 * f + 1) + q ≡ r + r * q [MOD q ^ 2] →
    let α := Real.sqrt ((q : ℝ) * (r - 1 : ℝ) / (r * (q - 1 : ℝ)))
    (r : ℝ) ^ f / q ^ e < α →
    (r : ℚ) ^ f / q ^ e ≠ α.convergent n

lemma first_digits {q r e f : ℕ} (hf : 2 ≤ f)
    (h : (∑ i ∈ range (2*e+1), q^i) = ∑ i ∈ range (2*f+1), r^i) :
    q^(2*e+1) + r ≡ q + q*r [MOD r^2] := by
  have eq : (∑ i ∈ range (2*e+1), (q : ℤ)^i) =
      ∑ i ∈ range (2*f+1), (r : ℤ)^i := by exact_mod_cast h
  have g := geom_sum_mul (q : ℤ) (2*e+1)
  rw [eq, show 2*f+1 = (2*f-1+1)+1 by omega, geom_sum_succ, geom_sum_succ] at g
  rw [Nat.modEq_iff_dvd]
  push_cast
  refine ⟨(1 - (q : ℤ)) * (∑ i ∈ range (2*f-1), (r : ℤ)^i), ?_⟩
  linear_combination g

lemma odd_digits {r : ℕ} (hr : Odd r) (f : ℕ) :
    (∑ i ∈ range (2*f+1), r^i) ≡ f*(r+1)+1 [MOD 4] := by
  have hsq : r^2 ≡ 1 [MOD 4] := by
    rw [Nat.ModEq, Nat.pow_mod]
    obtain ⟨k,hk⟩ := hr
    rcases show r % 4 = 1 ∨ r % 4 = 3 by omega with t | t <;> rw [t]
  induction f with
  | zero => simp [Nat.ModEq]
  | succ f ih =>
    rw [show 2*(f+1)+1 = (2*f+1+1)+1 by omega, geom_sum_succ, geom_sum_succ]
    rw [show r * (r * (∑ i ∈ range (2*f+1), r^i) + 1) + 1 =
        r^2 * (∑ i ∈ range (2*f+1), r^i) + (r+1) by ring]
    simpa only [one_mul, Nat.succ_eq_add_one, add_mul, add_assoc, add_comm, add_left_comm]
      using (hsq.mul ih).add_right (r+1)

lemma mersenne {r e f : ℕ} (hr : Odd r) (he : 2 ≤ e)
    (h : (∑ i ∈ range (2*e+1), (2:ℕ)^i) = ∑ i ∈ range (2*f+1), r^i) :
    r % 4 = 1 ∧ Odd f := by
  have g := odd_digits hr f
  rw [← h, show 2*e+1 = (2*e-1+1)+1 by omega, geom_sum_succ, geom_sum_succ] at g
  rw [Nat.ModEq, Nat.add_mod (f * (r+1)), Nat.mul_mod f, Nat.add_mod r] at g
  obtain ⟨k,hk⟩ := hr
  rcases show r % 4 = 1 ∨ r % 4 = 3 by omega with t | t <;>
    rw [t] at g <;> norm_num at g <;> rw [Nat.odd_iff] <;> omega

lemma lower_approx {A B x y : ℝ} (hb : 0 < B) (h₁ : B < A) (h₂ : A < 2*B)
    (hx : 1 < x) (hy : 0 < y) (h : A*x^2 - B*y^2 = A-B) :
    y/x < Real.sqrt (A/B) ∧ Real.sqrt (A/B) - y/x < 1/(2*x^2) := by
  have hx0 : 0 < x := by linarith
  have ha : 0 < A := hb.trans h₁
  have hxy : x < y := by
    have p : 0 < B * (y^2 - x^2) := by
      have hpos := mul_pos (sub_pos.mpr h₁) (show 0 < x^2 - 1 by nlinarith)
      linarith only [h, hpos]
    have := pos_of_mul_pos_right p hb.le
    nlinarith
  let a := Real.sqrt (A/B)
  have ha2 : a^2 * B = A := by
    rw [show a^2 = A/B from Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hb.ne']
  have identity : (a - y/x) * (a + y/x) * x^2 * B = A-B := by
    field_simp
    linear_combination h + x^2 * ha2
  have one : 1 < y/x := (one_lt_div hx0).mpr hxy
  have pa : 0 < a := by unfold a; positivity
  have gap : 0 < a - y/x := by
    apply pos_of_mul_pos_left (b := (a + y/x) * x^2 * B) _ (by positivity)
    rw [← mul_assoc, ← mul_assoc, identity]
    exact sub_pos.mpr h₁
  refine ⟨sub_pos.mp gap, (lt_div_iff₀ (by positivity : 0 < 2*x^2)).mpr ?_⟩
  apply lt_of_mul_lt_mul_right _ hb.le
  have extra := mul_pos (mul_pos (mul_pos gap (show 0 < (a+y/x)-2 by linarith)) (sq_pos_of_pos hx0)) hb
  change (a-y/x) * (2*x^2) * B < 1*B
  linarith only [identity, h₂, extra]

lemma norm_identity {q r e f : ℕ}
    (h : (∑ i ∈ range (2*e+1), q^i) = ∑ i ∈ range (2*f+1), r^i) :
    (q : ℝ) * (r-1 : ℝ) * ((q : ℝ)^e)^2 - r * (q-1 : ℝ) * ((r : ℝ)^f)^2 =
      (q : ℝ) * (r-1 : ℝ) - r * (q-1 : ℝ) := by
  have eq : (∑ i ∈ range (2*e+1), (q : ℝ)^i) =
      ∑ i ∈ range (2*f+1), (r : ℝ)^i := by exact_mod_cast h
  have gq := geom_sum_mul (q : ℝ) (2*e+1)
  have gr := geom_sum_mul (r : ℝ) (2*f+1)
  rw [eq, pow_succ, mul_comm 2 e, pow_mul] at gq
  rw [pow_succ, mul_comm 2 f, pow_mul, mul_comm f 2] at gr
  linear_combination ((q:ℝ)-1) * gr - ((r:ℝ)-1) * gq

lemma lower_convergent {q r e f : ℕ} (hq : q.Prime) (hr : r.Prime) (hlt : q < r)
    (he : 2 ≤ e)
    (h : (∑ i ∈ range (2*e+1), q^i) = ∑ i ∈ range (2*f+1), r^i) :
    let α := Real.sqrt ((q : ℝ) * (r - 1 : ℝ) / (r * (q - 1 : ℝ)))
    (r : ℝ)^f / q^e < α ∧ ∃ n, (r : ℚ)^f / q^e = α.convergent n := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hqr : (q : ℝ) < r := by exact_mod_cast hlt
  have hq1 : (1 : ℝ) < q := by linarith
  have hr0 : (0 : ℝ) < r := by linarith
  have hb : 0 < (r : ℝ) * (q-1 : ℝ) := by positivity
  obtain ⟨lo, err⟩ := lower_approx hb (A := (q : ℝ) * (r-1 : ℝ))
    (by linarith) (by nlinarith [mul_nonneg hr0.le (sub_nonneg.mpr hq2)])
    (one_lt_pow₀ hq1 (show e ≠ 0 by omega)) (pow_pos hr0 f) (norm_identity h)
  refine ⟨lo, Real.exists_rat_eq_convergent ?_⟩
  have cop : (r^f).Coprime (q^e) := ((Nat.coprime_primes hr hq).mpr hlt.ne').pow f e
  have qpos := hq.pos
  have den : ((r : ℚ)^f / q^e).den = q^e := by
    have hd := Rat.den_div_eq_of_coprime (a := (↑(r^f) : ℤ)) (b := (↑(q^e) : ℤ))
      (by positivity) (by simpa using cop)
    rw [Int.natCast_inj] at hd
    push_cast at hd
    exact hd
  rw [den]
  push_cast
  rw [abs_of_pos (sub_pos.mpr lo)]
  exact err

lemma ordered (h₁ : H1) (h₂ : H2) {q r e f : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hlt : q < r) (he : 2 ≤ e) (hf : 2 ≤ f)
    (h : (∑ i ∈ range (2*e+1), q^i) = ∑ i ∈ range (2*f+1), r^i) : False := by
  have hfe : f < e := by
    by_contra! hef
    have lt : (∑ i ∈ range (2*e+1), q^i) < ∑ i ∈ range (2*e+1), r^i := by
      apply sum_lt_sum (fun i _ => Nat.pow_le_pow_left hlt.le i)
      exact ⟨1, mem_range.mpr (by omega), by simpa using hlt⟩
    have le : (∑ i ∈ range (2*e+1), r^i) ≤ ∑ i ∈ range (2*f+1), r^i :=
      sum_le_sum_of_subset (range_mono (by omega))
    exact (lt.trans_le le).ne h
  obtain ⟨lo,n,conv⟩ := lower_convergent hq hr hlt he h
  have lift := first_digits hf h
  rcases eq_or_lt_of_le hq.two_le with t | t
  · subst q
    obtain ⟨rr,fo⟩ := mersenne (Nat.odd_iff.mpr (hr.eq_two_or_odd.resolve_left (by omega))) he h
    simp only [Nat.cast_ofNat, show (2:ℝ) - 1 = 1 by norm_num, mul_one] at lo conv
    exact h₁ r e f n hr rr fo hf hfe lift lo conv
  · exact h₂ q r e f n hq hr t hlt hf hfe lift (first_digits he h.symm) lo conv

theorem main : H1 → H2 → OMA.R_oeis_a065764_R1.H2 := by
  intro h₁ h₂ q r e f hq hr hne he hf h
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact ordered h₁ h₂ hq hr hlt he hf h
  · exact ordered h₁ h₂ hr hq hlt hf he h.symm

end OMA.R_oeis_a065764_R1_H2_R1
