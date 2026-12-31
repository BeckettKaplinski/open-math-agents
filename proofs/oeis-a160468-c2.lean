import OMAStatements.S_oeis_a160468_c2
open PowerSeries OMA.S_oeis_a160468_c2
namespace ResProof
noncomputable section
abbrev S := PowerSeries ℚ
abbrev D := PowerSeries.derivative ℚ

/-- Formal expansion of cosh²(x). Its inverse powers encode the ECGP recurrence. -/
def H : S := mk fun n => if n = 0 then 1 else
  if Even n then (2 : ℚ)^n / (2 * n.factorial) else 0

@[simp] lemma hc : constantCoeff H = 1 := by
  rw [← coeff_zero_eq_constantCoeff, H, coeff_mk, if_pos rfl]

lemma hd : D (D H) = 4 * H - 2 := by
  ext n
  rw [coeff_derivative, coeff_derivative, map_sub, show (4 : S) = C 4 by rw [map_ofNat],
    show (2 : S) = C 2 by rw [map_ofNat], coeff_C_mul, coeff_C, H, coeff_mk, coeff_mk]
  cases n with
  | zero => norm_num [Nat.factorial, Nat.even_iff]
  | succ n =>
    simp only [Nat.succ_ne_zero, if_false, Nat.even_add_one, not_not]
    split <;> simp [Nat.factorial_succ, pow_succ]
    field_simp
    ring


lemma energy : (D H)^2 = 4 * H^2 - 4 * H := by
  apply PowerSeries.derivative.ext
  · simp only [derivative_pow, hd, map_sub, Derivation.leibniz, show D 4 = 0 by rw [show (4 : S) = C 4 by rw [map_ofNat], derivative_C], smul_eq_mul]
    norm_num
    ring
  · have h : constantCoeff (D H) = 0 := by
      rw [← coeff_zero_eq_constantCoeff, coeff_derivative, H, coeff_mk]
      norm_num [Nat.even_iff]
    simp [h]

abbrev F := H⁻¹
lemma fh : F * H = 1 := PowerSeries.inv_mul_cancel _ (by simp)
lemma df (j : ℕ) : D (F^j) = -(j : S) * F^(j+1) * D H := by
  cases j with
  | zero => simp
  | succ j =>
    rw [derivative_pow, Nat.add_sub_cancel, show D F = -F^2 * D H from derivative_inv' _]
    ring

lemma ddf (j : ℕ) : D (D (F^j)) =
    4 * (j : S)^2 * F^j - 2 * j * (2*j+1) * F^(j+1) := by
  rw [df, Derivation.leibniz, Derivation.leibniz, map_neg, show D (j : S) = 0 by rw [← map_natCast (C (R := ℚ)) j, derivative_C], df, hd]
  simp only [smul_eq_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  linear_combination
    (j : S) * (j+1) * F^j * F^2 * energy +
    (4*(j : S)*(j+1)*F^j*(F*H+1) - 4*j*(j+1)*F^j*F - 4*j*F^j) * fh

@[simp] lemma fc : constantCoeff F = 1 := by simp [F, constantCoeff_inv]

lemma formula (k j : ℕ) :
    ((2*k).factorial : ℚ) * coeff (2*k) (F^j) = (-2 : ℚ)^k * ecgp k j := by
  induction k generalizing j with
  | zero => simp [ecgp, coeff_zero_eq_constantCoeff]
  | succ k ih =>
    have h := congrArg (coeff (2*k)) (ddf j)
    rw [coeff_derivative, coeff_derivative, map_sub,
      show (4 * (j : S)^2) = C (4 * (j : ℚ)^2) by simp [map_ofNat],
      show (2 * (j : S) * (2*j+1)) = C (2 * (j : ℚ) * (2*j+1)) by simp [map_ofNat],
      coeff_C_mul, coeff_C_mul] at h
    rw [Nat.mul_succ, Nat.factorial_succ, Nat.factorial_succ, ecgp, pow_succ]
    push_cast at *
    linear_combination
      ((2*k).factorial : ℚ) * h + 4 * (j : ℚ)^2 * ih j -
        2 * (j : ℚ) * (2*j+1) * ih (j+1)

/-- Rationals with odd denominator. -/
def R : Subring ℚ where
  carrier := {q | ∃ b : ℤ, Odd b ∧ ∃ a : ℤ, q * b = a}
  one_mem' := ⟨1, odd_one, 1, by simp⟩
  zero_mem' := ⟨1, odd_one, 0, by simp⟩
  add_mem' := by
    rintro x y ⟨b, hb, a, ha⟩ ⟨d, hd', c, hc'⟩
    refine ⟨b*d, hb.mul hd', a*d+c*b, ?_⟩
    push_cast
    rw [← ha, ← hc']
    ring
  mul_mem' := by
    rintro x y ⟨b, hb, a, ha⟩ ⟨d, hd', c, hc'⟩
    refine ⟨b*d, hb.mul hd', a*c, ?_⟩
    push_cast
    rw [← ha, ← hc']
    ring
  neg_mem' := by
    rintro x ⟨b, hb, a, ha⟩
    exact ⟨b, hb, -a, by simp [ha]⟩

abbrev v (n : ℕ) := padicValNat 2 n.factorial

lemma factor (n : ℕ) : ∃ b : ℕ, Odd b ∧ n.factorial = 2^v n * b := by
  obtain ⟨b, hb⟩ := (pow_padicValNat_dvd (p := 2) (n := n.factorial))
  refine ⟨b, Nat.not_even_iff_odd.mp ?_, hb⟩
  intro h
  apply pow_succ_padicValNat_not_dvd (p := 2) (Nat.factorial_ne_zero n)
  rw [pow_succ]
  exact dvd_trans (mul_dvd_mul_left (2^v n) (even_iff_two_dvd.mp h)) (dvd_of_eq hb.symm)

lemma hmem (n : ℕ) : coeff n H ∈ R := by
  rw [H, coeff_mk]
  split
  · exact R.one_mem
  rename_i hn
  split
  · obtain ⟨b, hb, he⟩ := factor n
    have lt : v n < n := padicValNat_factorial_lt_of_ne_zero 2 hn
    refine ⟨b, by exact_mod_cast hb, (2:ℤ)^(n-(v n+1)), ?_⟩
    have hp : (2:ℚ)^n = 2^(n-(v n+1)) * 2^(v n+1) := by
      rw [← pow_add, Nat.sub_add_cancel lt]
    push_cast
    field_simp
    rw [he, hp]
    push_cast
    ring
  · exact R.zero_mem

lemma fmem (n : ℕ) : coeff n F ∈ R := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [F, coeff_inv, hc, inv_one]
    split
    · exact R.one_mem
    apply R.mul_mem (R.neg_mem R.one_mem)
    apply R.sum_mem
    intro x _
    split
    · exact R.mul_mem (hmem _) (ih _ ‹_›)
    · exact R.zero_mem

lemma fpmem (j n : ℕ) : coeff n (F^j) ∈ R := by
  induction j generalizing n with
  | zero =>
    rw [pow_zero, coeff_one]
    split
    · exact R.one_mem
    · exact R.zero_mem
  | succ j ih =>
    rw [pow_succ, coeff_mul]
    exact R.sum_mem fun _ _ => R.mul_mem (ih _) (fmem _)

def B (k j : ℕ) : ℚ := ecgp k j / (2 : ℚ)^v k

lemma scale (k : ℕ) : ∃ b : ℤ, Odd b ∧
    (2 : ℚ)^(v k+k) * ((-1:ℚ)^k * b) = (2*k).factorial ∧
    ∀ j, B k j = b * coeff (2*k) (F^j) := by
  obtain ⟨b, hb, he⟩ := factor (2*k)
  rw [show v (2*k) = v k + k from padicValNat_factorial_mul k] at he
  refine ⟨(-1 : ℤ)^k * b, (odd_one.neg.pow).mul (by exact_mod_cast hb), ?_, fun j => ?_⟩
  · rw [he]
    push_cast
    rw [← mul_assoc ((-1:ℚ)^k), ← mul_pow]
    norm_num
  have h := formula k j
  rw [he, neg_pow] at h
  unfold B
  push_cast at *
  rw [pow_add] at h
  apply (mul_left_cancel₀ (show (-2:ℚ)^k ≠ 0 by positivity))
  rw [← mul_div_assoc, ← neg_pow] at *
  rw [← h, show (-2:ℚ)^k = (-1:ℚ)^k * 2^k by rw [← mul_pow]; norm_num]
  field_simp
  ring_nf
  rw [mul_comm k 2, pow_mul]
  norm_num

lemma integral (k j : ℕ) : ∃ a : ℤ, B k j = a := by
  obtain ⟨b, _, _, he⟩ := scale k
  have h : B k j ∈ R := he j ▸ R.mul_mem (show (b : ℚ) ∈ R from ⟨1, odd_one, b, by simp⟩) (fpmem j (2*k))
  obtain ⟨d, hd, a, ha⟩ := h
  have dvd : (2:ℤ)^v k ∣ ecgp k j * d := by
    refine ⟨a, ?_⟩
    unfold B at ha
    rw [div_mul_eq_mul_div, div_eq_iff (by positivity)] at ha
    rw [mul_comm _ a]
    exact_mod_cast ha
  obtain ⟨u, hu⟩ := hd
  have cp : IsCoprime (2:ℤ) d := ⟨-u, 1, by rw [hu]; ring⟩
  obtain ⟨z, hz⟩ := cp.pow_left.dvd_of_dvd_mul_right dvd
  refine ⟨z, ?_⟩
  rw [B, hz]
  push_cast
  field_simp

lemma gv (k : ℕ) : gould k * 2^v k = 2^k := by
  have l := Nat.sum_le_ofDigits (Nat.digits 2 k) (by decide : 1 ≤ 2)
  rw [Nat.ofDigits_digits] at l
  have h := sub_one_mul_padicValNat_factorial (p := 2) k
  rw [gould, ← pow_add, show (Nat.digits 2 k).sum + v k = k by unfold v; omega]

/-- Padded row generating series after r backward differences. -/
def A (k r : ℕ) : S := (1-X)^r * mk (B k)

lemma step (k r : ℕ) : A k (r+1) = A k r - X * A k r := by
  unfold A
  rw [pow_succ]
  ring

lemma shift (n : ℕ) (f : S) : coeff (n+1) (X*f) = coeff n f := by
  simp

lemma link (k : ℕ) (hk : 0 < k) : A k (k+1) = X * reSeries k := by
  have e : mk (B k) = X * (C ((-1:ℚ)^k * 2 * gould k) * gf k) := by
    ext n
    cases n with
    | zero =>
      obtain _ | k := k
      · omega
      simp [coeff_zero_eq_constantCoeff, B, ecgp]
    | succ n =>
      rw [coeff_mk, shift, coeff_C_mul, gf, coeff_mk, B, res1]
      have h : (gould k : ℚ) * 2^v k = 2^k := by exact_mod_cast gv k
      rw [pow_succ]
      field_simp
      have s : (-1:ℚ)^k * (-1)^k = 1 := by rw [← mul_pow]; norm_num
      grind
  rw [A, e, reSeries, show X - (1:S) = -(1-X) by ring, neg_pow (1-X : S), pow_succ (-1:S)]
  simp only [map_mul, map_pow, map_neg, map_one, map_ofNat]
  ring

lemma lead : ∃ U : S, F - 1 = X^2 * U ∧ constantCoeff U = -1 := by
  have h : (X:S)^2 ∣ H - 1 := by
    rw [X_pow_dvd_iff]
    intro n hn
    interval_cases n <;> norm_num [map_sub, H, coeff_mk, coeff_one, Nat.even_iff]
  obtain ⟨u, hu⟩ := h
  have e := congrArg (coeff 2) hu
  rw [map_sub, H, coeff_mk, coeff_one, show (2 : ℕ) = 0 + 2 by rfl,
    coeff_X_pow_mul, coeff_zero_eq_constantCoeff] at e
  norm_num [Nat.factorial, Nat.even_iff] at e
  refine ⟨-(F*u), ?_, by simp [← e]⟩
  linear_combination fh - F * hu

lemma diff (k b₀ : ℕ) (b : ℤ) (hb : ∀ j, B k j = b * coeff (2*k) (F^j))
    (j : ℕ) : coeff (j+b₀) (A k b₀) = b * coeff (2*k) (F^j*(F-1)^b₀) := by
  induction b₀ generalizing j with
  | zero => simp [A, coeff_mk, hb]
  | succ r ih =>
    rw [step, map_sub, ← Nat.add_assoc, shift, show j+r+1 = j+1+r by omega, ih, ih,
      show F^j*(F-1)^(r+1) = F^(j+1)*(F-1)^r - F^j*(F-1)^r by ring, map_sub, mul_sub]

/-- The kth difference is constant and odd since F - 1 starts with -X². -/
lemma plateau (k : ℕ) : ∃ c : ℤ, Odd c ∧ ∀ n ≥ k, coeff n (A k k) = c := by
  obtain ⟨b, hb, _, h⟩ := scale k
  obtain ⟨u, hu, hc'⟩ := lead
  refine ⟨b * (-1)^k, hb.mul (odd_one.neg.pow), ?_⟩
  intro n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm k j, diff k k b h, hu, mul_pow, ← pow_mul,
    mul_left_comm, show coeff (2*k) (X^(2*k)*(F^j*u^k)) = coeff 0 (F^j*u^k) by
      simpa using coeff_X_pow_mul (F^j*u^k) (2*k) 0, coeff_zero_eq_constantCoeff]
  simp [hc']

lemma intA (k r n : ℕ) : ∃ a : ℤ, coeff n (A k r) = a := by
  induction r generalizing n with
  | zero => simpa [A, coeff_mk] using integral k n
  | succ r ih =>
    rw [step, map_sub]
    obtain ⟨a, ha⟩ := ih n
    rw [ha]
    cases n with
    | zero => exact ⟨a, by simp [coeff_zero_eq_constantCoeff]⟩
    | succ n =>
      obtain ⟨b, hb⟩ := ih n
      exact ⟨a-b, by rw [shift, hb, Int.cast_sub]⟩

lemma atZero (k : ℕ) (hk : 0 < k) (r : ℕ) : coeff 0 (A k r) = 0 := by
  obtain _ | k := k
  · omega
  simp [A, coeff_zero_eq_constantCoeff, B, ecgp]

lemma firstOdd (k : ℕ) (hk : 0 < k) (n : ℕ) (a : ℤ)
    (ha : coeff n (A k k) = a) (ho : Odd a) :
    ∃ i, i < n ∧ ∃ z : ℤ, Odd z ∧ triangle k i = z := by
  induction n generalizing a with
  | zero =>
    rw [atZero k hk] at ha
    have : a = 0 := by exact_mod_cast ha.symm
    simp [this, Int.odd_iff] at ho
  | succ n ih =>
    obtain ⟨b, hb⟩ := intA k k n
    by_cases h : Odd b
    · obtain ⟨i, hi, hz⟩ := ih b hb h
      exact ⟨i, by omega, hz⟩
    refine ⟨n, by omega, a-b, by simp only [Int.odd_iff] at ho h ⊢; omega, ?_⟩
    rw [triangle, ← shift, ← link k hk, step, map_sub, shift, ha, hb, Int.cast_sub]

/-- At the left boundary the missing term at j = -1 contributes H. -/
lemma boundary (k r : ℕ) (b : ℤ) (hb : ∀ j, B k j = b * coeff (2*k) (F^j)) :
    coeff r (A k (r+1)) = b * (coeff (2*k) (H*(F-1)^(r+1)) -
      (-1:ℚ)^(r+1) * coeff (2*k) H) := by
  have h (n : ℕ) : H*(F-1)^(n+1) = (F-1)^n - H*(F-1)^n := by
    rw [pow_succ]
    linear_combination (F-1)^n * fh
  induction r with
  | zero =>
    rw [step, map_sub, h, map_sub]
    have e : coeff 0 (A k 0) = b * coeff (2*k) 1 := by simp [A, coeff_mk, hb]
    rw [e, show coeff 0 (X * A k 0) = 0 by simp [coeff_zero_eq_constantCoeff]]
    ring
  | succ r ih =>
    have d := diff k (r+1) b hb 0
    rw [zero_add, pow_zero, one_mul] at d
    rw [step k (r+1), map_sub, shift, ih, d, h (r+1), map_sub, pow_succ (-1:ℚ) (r+1)]
    ring

lemma edge (k : ℕ) (hk : 0 < k) : 2 * triangle k (k-1) = gould k := by
  obtain ⟨b, _, he, hb⟩ := scale k
  obtain ⟨u, hu, _⟩ := lead
  have hz : coeff (2*k) (H*(F-1)^(k+1)) = 0 := by
    refine (X_pow_dvd_iff (n := 2*(k+1))).mp ?_ (2*k) (by omega)
    rw [hu, mul_pow, ← pow_mul]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  rw [triangle, ← shift, Nat.sub_add_cancel hk, ← link k hk, boundary k k b hb, hz,
    H, coeff_mk, if_neg (by omega), if_pos (even_two_mul k), pow_succ (-1:ℚ)]
  have hg : (gould k : ℚ) * 2^v k = 2^k := by exact_mod_cast gv k
  field_simp
  rw [← he, pow_add, Nat.mul_comm 2 k, pow_mul]
  linear_combination -((2:ℚ)^k * ((-1:ℚ)^k * b)) * hg

lemma initial : reSeries 0 = 1 := by
  have h : reSeries 0 = (1-X) * (C 2 * gf 0) := by
    rw [reSeries, show gould 0 = 1 by simp [gould], Nat.cast_one, mul_one, pow_one]
    ring
  rw [h, sub_mul, one_mul]
  ext n
  rw [map_sub]
  cases n with
  | zero => norm_num [coeff_zero_eq_constantCoeff, gf, res1, ecgp]
  | succ n =>
    rw [shift, coeff_C_mul, coeff_C_mul, gf, coeff_mk, coeff_mk, coeff_one]
    simp [res1, ecgp]

end
end ResProof

open ResProof in
theorem OMA.solution : type_of% @OMA.S_oeis_a160468_c2.main := by
  intro k
  by_cases hk : k = 0
  · subst k
    simp only [triangle, initial, coeff_one, max_eq_left (show 0 ≤ 1 by decide)]
    refine ⟨fun i => ?_, fun i hi => if_neg (by omega), ⟨0, by decide, 1, odd_one, by simp⟩, by omega⟩
    split
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  have pos : 0 < k := Nat.pos_of_ne_zero hk
  rw [max_eq_right pos]
  obtain ⟨c, hc', e⟩ := plateau k
  refine ⟨fun i => ?_, fun i hi => ?_, firstOdd k pos k c (e k le_rfl) hc', edge k⟩
  · rw [triangle, ← shift, ← link k pos]
    exact intA _ _ _
  · rw [triangle, ← shift, ← link k pos, step, map_sub, shift, e i hi, e (i+1) (by omega), sub_self]
