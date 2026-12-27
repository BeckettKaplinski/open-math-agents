import OMAStatements.S_oeis_a159772

open PowerSeries

private noncomputable def eulerD (f : ℚ⟦X⟧) := X * derivative ℚ f

private theorem coeffEulerD (j : ℕ) (f : ℚ⟦X⟧) :
    coeff j (eulerD f) = j * coeff j f := by
  cases j <;> simp [eulerD, coeff_derivative, mul_comm]

-- Eliminating T gives a cubic for H = G/X with constant term one.
-- Its partial derivative D in H is a unit. Differentiate twice and clear D³.
private theorem differential (H : ℚ⟦X⟧) (h0 : constantCoeff H = 1)
    (root : H^3-H^2 = X*(4*H^3-6*H^2+4*H-1)) :
    (4-43*X+176*X^2-344*X^3+288*X^4-128*X^5+512*X^6)*eulerD (eulerD H) +
    (-2-8*X^2+112*X^3+96*X^4-256*X^5+512*X^6)*eulerD H +
    (-5*X+36*X^2+24*X^3-96*X^4)*H = -3*X+12*X^2+24*X^3-32*X^4 := by
  let M := H^3-H^2
  let D := 3*H^2-2*H-X*(12*H^2-12*H+4)
  let L := 3*H^2-2*H+X*(12*H^2-12*H+4)
  let R := 6*H-2-X*(24*H-12)
  have first : D*eulerD H = M := by
    have d := congrArg (derivative ℚ) root
    simp [← map_ofNat C] at d
    simp only [map_ofNat] at d
    unfold M D eulerD
    linear_combination X*d - root
  have second : D*eulerD (eulerD H) = L*eulerD H - R*(eulerD H)^2 := by
    have d := congrArg (derivative ℚ) first
    simp [D, M, eulerD, ← map_ofNat C] at d
    simp only [map_ofNat] at d
    simp [D, L, R, eulerD]
    linear_combination X*d
  have clearD : D^3*eulerD (eulerD H) = L*D*M - R*M^2 := by
    linear_combination D^2*second + (L*D - R*(D*eulerD H+M))*first
  let A : ℚ⟦X⟧ := 4-43*X+176*X^2-344*X^3+288*X^4-128*X^5+512*X^6
  let B : ℚ⟦X⟧ := -2-8*X^2+112*X^3+96*X^4-256*X^5+512*X^6
  let U := (-5*X+36*X^2+24*X^3-96*X^4)*H
  let V : ℚ⟦X⟧ := -3*X+12*X^2+24*X^3-32*X^4
  have cert : A*(L*D*M - R*M^2) + B*D^2*M + (U-V)*D^3 = 0 := by
    unfold A B U V L D M R
    linear_combination (8*H^3-6*H^4 + X*(-48*H^2+48*H^3-48*H^4)
      + X^2*(-288*H+1184*H^2-1472*H^3+960*H^4)
      + X^3*(-192+2432*H-6144*H^2+5376*H^3-2688*H^4)
      + X^4*(768-3840*H+1536*H^2+9216*H^3-6912*H^4)
      + X^5*(1536-12288*H+44032*H^2-65536*H^3+35328*H^4)
      + X^6*(-2048+16384*H-49152*H^2+61440*H^3-30720*H^4))*root
  have hn : D ≠ 0 := by
    intro h
    have z := congrArg constantCoeff h
    simp only [D, ← map_ofNat (C (R := ℚ)), map_sub, map_mul, map_pow,
      constantCoeff_X, constantCoeff_C, h0, map_zero] at z
    norm_num at z
  change A*eulerD (eulerD H)+B*eulerD H+U = V
  apply mul_left_cancel₀ (pow_ne_zero 3 hn)
  linear_combination A*clearD + B*D^2*first + cert

theorem OMA.solution : type_of% @OMA.S_oeis_a159772.main := by
  intro T G ht hg n hn
  let H := (1-X*T)⁻¹
  have h0 : constantCoeff H = 1 := by simp [H, constantCoeff_inv]
  have hi : (1-X*T)*H = 1 := PowerSeries.mul_inv_cancel _ (by simp)
  have eq : G = X*H := by linear_combination H*hg - G*hi
  have root : H^3-H^2 = X*(4*H^3-6*H^2+4*H-1) := by
    have e : X*T*H = H-1 := by linear_combination -hi
    have q : H^2*(X*T*H) = X*(H^3+H^2*(X*T*H)+H*(X*T*H)^2+(X*T*H)^3) := by
      linear_combination X*H^3*ht
    rw [e] at q
    linear_combination q
  have ode :
      (4-43*X+176*X^2-344*X^3+288*X^4-128*X^5+512*X^6)*eulerD (eulerD G) +
      (-10+86*X-360*X^2+800*X^3-480*X^4-512*X^6)*eulerD G +
      (6-48*X+220*X^2-432*X^3+96*X^4+128*X^5)*G =
        -3*X^2+12*X^3+24*X^4-32*X^5 := by
    have h := differential H h0 root
    rw [eq]
    simp [eulerD] at h ⊢
    linear_combination X*h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have c := congrArg (coeff (k+6)) ode
  simp [add_mul, sub_mul, neg_mul, mul_assoc, ← map_ofNat C,
    coeff_X_pow_mul', coeff_X_pow, coeffEulerD] at c ⊢
  linarith only [c]
