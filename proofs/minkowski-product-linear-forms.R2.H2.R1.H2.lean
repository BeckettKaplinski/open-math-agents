import OMAReductions.R_minkowski_product_linear_forms_R2_H2_R1

/-!
The binary inhomogeneous product bound. Dirichlet approximation gives a
primitive direction (a,b) of small product. After rounding transverse to
that direction, round along it using the difference of two squares.
-/

namespace BinaryProduct

private lemma roundStep (u d : ℝ) (hd : d ≠ 0) :
    ∃ n : ℤ, |u + d * n| ≤ |d| / 2 := by
  refine ⟨-round (u / d), ?_⟩
  push_cast
  rw [show u + d * -↑(round (u / d)) = d * (u / d - ↑(round (u / d))) by
    field_simp
    ring, abs_mul]
  simpa only [mul_one_div] using
    mul_le_mul_of_nonneg_left (abs_sub_round (u / d)) (abs_nonneg d)

/-- With mesh 2s, round to √(t²-s²), taking zero if the radicand
is negative. This shift makes the two endpoint errors opposite. -/
private lemma squareBound (s t D z : ℝ) (hs : 0 ≤ s) (hsD : s ≤ D)
    (ht : 2 * |t| ≤ D) (hz : |z - Real.sqrt (t^2 - s^2)| ≤ s) :
    |z^2 - t^2| ≤ s * D := by
  let r := Real.sqrt (t^2 - s^2)
  change |z - r| ≤ s at hz
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hD := mul_le_mul_of_nonneg_left hsD hs
  rw [abs_le] at hz ⊢
  by_cases h : t^2 - s^2 ≤ 0
  · have hr0 : r = 0 := Real.sqrt_eq_zero_of_nonpos h
    rw [hr0, sub_zero] at hz
    constructor
    · nlinarith [sq_nonneg z]
    · nlinarith [sq_nonneg t, mul_nonneg (sub_nonneg.mpr hz.2)
        (show 0 ≤ s + z by linarith)]
  have hr2 : r^2 = t^2 - s^2 := Real.sq_sqrt (by linarith)
  have hrt : r ≤ |t| := by nlinarith [sq_abs t, sq_nonneg s, abs_nonneg t]
  have hrd : 2 * r ≤ D := by linarith
  have hmul := mul_le_mul_of_nonneg_left hrd hs
  constructor
  · by_cases hsr : s ≤ r
    · nlinarith [mul_self_le_mul_self (sub_nonneg.mpr hsr)
        (show r - s ≤ z by linarith)]
    · have hst : s ≤ |t| := by nlinarith [sq_abs t, abs_nonneg t]
      have h2 := mul_le_mul_of_nonneg_left (show 2*s ≤ D by linarith) hs
      nlinarith [mul_self_le_mul_self hr (le_of_not_ge hsr), sq_nonneg z]
  · have h1 : z^2 ≤ (r + s)^2 := by
      rw [← sq_abs z]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩) 2
    nlinarith

/-- Along the direction (a,b), the transverse expression aY-bX is fixed
and the complementary expression aY+bX changes in steps of 2ab. -/
private lemma along (a b X Y D : ℝ) (h : |a * b| ≤ D)
    (ht : 2 * |a * Y - b * X| ≤ D) (hne : a ≠ 0 ∨ b ≠ 0) :
    ∃ n : ℤ, |(X + a * n) * (Y + b * n)| ≤ D / 2^2 := by
  by_cases hab : a * b = 0
  · rcases mul_eq_zero.mp hab with ha | hb
    · obtain ⟨n, hn⟩ := roundStep Y b (hne.resolve_left (not_not.mpr ha))
      refine ⟨n, ?_⟩
      simp only [ha, zero_mul, zero_sub, abs_neg, abs_mul, add_zero] at ht ⊢
      linarith [mul_le_mul_of_nonneg_left hn (abs_nonneg X)]
    · obtain ⟨n, hn⟩ := roundStep X a (hne.resolve_right (not_not.mpr hb))
      refine ⟨n, ?_⟩
      simp only [hb, zero_mul, sub_zero, abs_mul, add_zero] at ht ⊢
      linarith [mul_le_mul_of_nonneg_right hn (abs_nonneg Y)]
  let r := Real.sqrt ((a * Y - b * X)^2 - |a * b|^2)
  obtain ⟨n, hn⟩ := roundStep (a * Y + b * X - r) (2 * (a * b))
    (mul_ne_zero (by norm_num) hab)
  refine ⟨n, ?_⟩
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hn
  have hz : |(a * Y + b * X + 2 * (a * b) * n) - r| ≤ |a * b| := by
    rw [show a * Y + b * X + 2 * (a * b) * n - r =
      a * Y + b * X - r + 2 * (a * b) * n by ring]
    linarith
  have hb := squareBound _ _ _ _ (abs_nonneg _) h ht hz
  rw [show (a * Y + b * X + 2 * (a * b) * n)^2 - (a * Y - b * X)^2 =
    4 * (a * b) * ((X + a * n) * (Y + b * n)) by ring,
    abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hb
  apply le_of_mul_le_mul_left _ (abs_pos.mpr hab)
  linarith

/-- A reduced Dirichlet approximant gives a primitive vector whose
coordinate product costs at most one determinant. -/
private lemma direction (A B C E : ℝ) (hd : A*E-B*C ≠ 0) :
    ∃ i j k l : ℤ, i*l - j*k = 1 ∧
      |(A*i + B*j) * (C*i + E*j)| ≤ |A*E-B*C| := by
  by_cases hA : A = 0
  · exact ⟨1, 0, 0, 1, by norm_num, by simp [hA]; positivity⟩
  let D := A*E-B*C
  have hp : 0 < |D| := abs_pos.mpr hd
  obtain ⟨N, hN⟩ := exists_nat_gt (|A*C| / |D|)
  have hn : 0 < N := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hN)
  obtain ⟨q, he, hq⟩ := Real.exists_rat_abs_sub_le_and_den_le (B/A) hn
  obtain ⟨u,v,hu⟩ := q.isCoprime_num_den
  refine ⟨-q.num, q.den, -v, -u, by convert hu using 1; ring, ?_⟩
  let e : ℝ := (q.den : ℝ) * (B/A - q)
  have hden : 0 < (q.den : ℝ) := Nat.cast_pos.mpr q.pos
  have hN1 : 0 < (N : ℝ) + 1 := by positivity
  have he1 : |e| ≤ 1 / ((N : ℝ)+1) := by
    rw [show e = (B/A - q) * q.den by unfold e; ring,
      abs_mul, abs_of_pos hden]
    rw [← div_div, le_div_iff₀ hden] at he
    exact he
  have hAC : |A*C| * |e| ≤ |D| := by
    have h' : |A*C| ≤ |D| * ((N : ℝ)+1) := by
      linarith [(div_lt_iff₀ hp).mp hN]
    calc
      _ ≤ (|D| * ((N : ℝ)+1)) * (1 / ((N : ℝ)+1)) :=
        mul_le_mul h' he1 (abs_nonneg _) (by positivity)
      _ = |D| := by field_simp
  have hE : A * e = A * -↑q.num + B * ↑q.den := by
    unfold e
    rw [Rat.cast_def]
    field_simp
    ring
  push_cast
  rw [show (A * -↑q.num + B * ↑q.den) * (C * -↑q.num + E * ↑q.den) =
    e * ((A*C) * e + D * q.den) by
      unfold D
      linear_combination -(C * -↑q.num + E * ↑q.den + C * e) * hE,
    abs_mul]
  have hc : |(A*C) * e + D * q.den| ≤ ((N : ℝ)+1) * |D| := by
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul D, abs_of_pos hden]
    linarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hq : (q.den : ℝ) ≤ N) hp.le]
  calc
    _ ≤ (1 / ((N : ℝ)+1)) * (((N : ℝ)+1) * |D|) :=
      mul_le_mul he1 hc (abs_nonneg _) (by positivity)
    _ = |D| := by field_simp

private lemma productBound (A B C E u v : ℝ) (hd : A*E-B*C ≠ 0) :
    ∃ i j : ℤ, |(A*i+B*j-u) * (C*i+E*j-v)| ≤ |A*E-B*C| / 2^2 := by
  obtain ⟨i,j,k,l,hu,hs⟩ := direction A B C E hd
  let a := A*i + B*j
  let b := C*i + E*j
  let f := A*k + B*l
  let g := C*k + E*l
  have hdet : a*g - b*f = A*E-B*C := by
    have hz : (i : ℝ)*l - (j : ℝ)*k = 1 := by exact_mod_cast hu
    unfold a b f g
    linear_combination (A*E-B*C) * hz
  have hn : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h
    apply hd
    rw [← hdet, h.1, h.2]
    ring
  obtain ⟨m, hm⟩ := roundStep (b*u-a*v) (A*E-B*C) hd
  -- First take m steps in the companion direction, then n in the short direction.
  have ht : 2 * |a * (g*m-v) - b * (f*m-u)| ≤ |A*E-B*C| := by
    rw [show a * (g*m-v) - b * (f*m-u) = b*u-a*v + (A*E-B*C)*m by
      rw [← hdet]
      ring]
    linarith
  obtain ⟨n, h⟩ := along a b _ _ _ hs ht hn
  refine ⟨k*m+i*n, l*m+j*n, ?_⟩
  push_cast
  unfold a b f g at h
  convert h using 2
  ring

end BinaryProduct

theorem OMA.solution : OMA.R_minkowski_product_linear_forms_R2_H2_R1.H2 := by
  intro A ha c
  rw [Matrix.det_fin_two] at ha ⊢
  obtain ⟨i,j,h⟩ := BinaryProduct.productBound _ _ _ _ (c 0) (c 1) ha
  refine ⟨![i,j], ?_⟩
  simpa only [Fin.prod_univ_two, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, abs_mul] using h
