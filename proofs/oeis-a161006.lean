import OMAStatements.S_oeis_a161006

open OMA.S_oeis_a161006 PowerSeries

-- A square root of a cubic satisfies a recurrence of order at most three.
private theorem squareStep (F : ℚ⟦X⟧) (u v w : ℚ)
    (h : F^2 = 1 + C u*X + C v*X^2 + C w*X^3) (j : ℕ) :
    2*(j+4 : ℚ)*coeff (j+4) F + u*(2*j+5)*coeff (j+3) F
      + v*(2*j+2)*coeff (j+2) F + w*(2*j-1)*coeff (j+1) F = 0 := by
  let P : ℚ⟦X⟧ := 1 + C u*X + C v*X^2 + C w*X^3
  have eq : F^2 = P := h
  have d : 2*P*d⁄dX ℚ F = d⁄dX ℚ P * F := by rw [← eq]; simp; ring
  have e := congrArg (coeff (j+3)) d
  simp [P, add_mul, mul_assoc, ← map_ofNat C, coeff_X_pow_mul', coeff_derivative] at e
  linear_combination e

-- The same order-seven recurrence annihilates each of the three radicals.
private noncomputable def L (k : ℕ) (F : ℚ⟦X⟧) : ℚ :=
  let n : ℚ := k+7;
  -(47*n-42)*(n+3)*(n+2)*(n+1)*coeff (k+10) F
  + 2*(n+2)*(n+1)*(270*n^2-523*n+126)*coeff (k+9) F
  - 8*(n+1)*(211*n^3-1022*n^2+946*n+63)*coeff (k+8) F
  + 8*(-212*n^4-326*n^3+2489*n^2-1636*n+126)*coeff (k+7) F
  + 16*(985*n^4-8154*n^3+23771*n^2-28164*n+11151)*coeff (k+6) F
  + 32*(-386*n^4+5771*n^3-29314*n^2+60721*n-43533)*coeff (k+5) F
  - 64*(n-4)*(2*n-9)*(258*n^2-1193*n+1267)*coeff (k+4) F
  + 128*(n-5)*(2*n-9)*(2*n-11)*(82*n-203)*coeff (k+3) F

private theorem onLine (k : ℕ) (F : ℚ⟦X⟧) (h : F^2 = 1-4*X) : L k F = 0 := by
  have r := squareStep F (-4) 0 0 (by simp [h, sub_eq_add_neg, map_ofNat])
  have h0 := r (k+6)
  have h1 := r (k+5)
  have h2 := r (k+4)
  have h3 := r (k+3)
  have h4 := r (k+2)
  have h5 := r (k+1)
  have h6 := r k
  push_cast at h0 h1 h2 h3 h4 h5 h6
  apply mul_left_cancel₀ (by norm_num : (2 : ℚ) ≠ 0)
  unfold L
  dsimp only
  linear_combination (-20664-8263*(k : ℚ)-1086*k^2-47*k^3)*h0
    + (77056+39776*(k : ℚ)+6584*k^2+352*k^3)*h1
    + (57120+10328*(k : ℚ)-1640*k^2-280*k^3)*h2
    + (-370920-225240*(k : ℚ)-44224*k^2-2816*k^3)*h3
    + (98480+130192*(k : ℚ)+44992*k^2+4496*k^3)*h4
    + (340416+281440*(k : ℚ)+71552*k^2+5632*k^3)*h5
    + (-142464-197696*(k : ℚ)-84224*k^2-10496*k^3)*h6

private theorem onEven (k : ℕ) (F : ℚ⟦X⟧) (h : F^2 = 1-4*X^2) : L k F = 0 := by
  have r := squareStep F 0 (-4) 0 (by simp [h, sub_eq_add_neg, map_ofNat])
  have h0 := r (k+6)
  have h1 := r (k+5)
  have h2 := r (k+4)
  have h3 := r (k+3)
  have h4 := r (k+2)
  have h5 := r (k+1)
  push_cast at h0 h1 h2 h3 h4 h5
  apply mul_left_cancel₀ (by norm_num : (2 : ℚ) ≠ 0)
  unfold L
  dsimp only
  linear_combination (-20664-8263*(k : ℚ)-1086*k^2-47*k^3)*h0
    + (155120+71502*(k : ℚ)+10834*k^2+540*k^3)*h1
    + (-304164-171452*(k : ℚ)-31428*k^2-1876*k^3)*h2
    + (-51240-8120*(k : ℚ)+2952*k^2+464*k^3)*h3
    + (444640+371376*(k : ℚ)+98048*k^2+8256*k^3)*h4
    + (-178080-229312*(k : ℚ)-89472*k^2-10496*k^3)*h5

private theorem onProduct (k : ℕ) (F : ℚ⟦X⟧) (h : F^2 = (1-4*X)*(1-4*X^2)) : L k F = 0 := by
  have r := squareStep F (-4) (-4) 16 (by simp [h, map_ofNat]; ring)
  have h0 := r (k+6)
  have h1 := r (k+5)
  have h2 := r (k+4)
  have h3 := r (k+3)
  have h4 := r (k+2)
  push_cast at h0 h1 h2 h3 h4
  apply mul_left_cancel₀ (by norm_num : (2 : ℚ) ≠ 0)
  unfold L
  dsimp only
  linear_combination (-20664-8263*(k : ℚ)-1086*k^2-47*k^3)*h0
    + (77056+39776*(k : ℚ)+6584*k^2+352*k^3)*h1
    + (-15204-19884*(k : ℚ)-5796*k^2-468*k^3)*h2
    + (-115584-83744*(k : ℚ)-19296*k^2-1408*k^3)*h3
    + (59360+66544*(k : ℚ)+23680*k^2+2624*k^3)*h4

theorem OMA.solution : type_of% @OMA.S_oeis_a161006.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let D := c.subst ((X : ℚ⟦X⟧)^2)
  have hc : c^2*X+1 = c := by
    simpa [c] using congrArg (map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
  have hd : D^2*X^2+1 = D := by
    have hs := HasSubst.of_constantCoeff_zero' (show constantCoeff (X^2 : ℚ⟦X⟧) = 0 by simp)
    simpa only [map_add, map_mul, map_one, map_pow, substAlgHom_X, coe_substAlgHom]
      using congrArg (substAlgHom hs) hc
  let S := 1-2*X*c
  let T := 1-2*X^2*D
  have hs : S^2 = 1-4*X := by unfold S; linear_combination 4*X*hc
  have ht : T^2 = 1-4*X^2 := by unfold T; linear_combination 4*X^2*hd
  have h := onLine k S hs
  have g := onEven k T ht
  have p := onProduct k (S*T) (by rw [mul_pow, hs, ht])
  have e : L k (4*(X^3*A)) = 0 := by
    rw [show 4*(X^3*A) = 1-S-T+S*T by unfold S T D A; ring]
    simp only [L, map_add, map_sub, coeff_one, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero,
      and_false, if_false] at h g p ⊢
    linear_combination p-h-g
  simp [L, ← map_ofNat C, coeff_X_pow_mul'] at e ⊢
  linarith only [e]
