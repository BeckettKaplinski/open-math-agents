import OMAStatements.S_oeis_a099553
import Mathlib

/-!
Parametrize the quartic by Z = X(1+Z+2Z²)², so G = X Z²(1-2Z).
The Euler derivative of Z satisfies (1-Z-6Z²) E Z = Z (1+Z+2Z²).
We differentiate in this parameter, then clear the denominators once.
-/
open PowerSeries
namespace P099553

noncomputable section
abbrev PS := PowerSeries ℚ
def P (Z : PS) := 1+Z+2*Z^2
def J (Z : PS) := 1-Z-6*Z^2
def E (G : PS) := X * d⁄dX ℚ G
def B0 (Z : PS) := Z^2 - 2*Z^3
def B1 (Z : PS) := 3*Z^2 - 7*Z^3 - 6*Z^4
def B2 (Z : PS) := 9*Z^2 - 31*Z^3 - 47*Z^4 + 127*Z^5 + 202*Z^6 - 132*Z^7 - 72*Z^8
def B3 (Z : PS) := 27*Z^2 - 115*Z^3 - 104*Z^4 + 654*Z^5 + 991*Z^6 - 3739*Z^7 - 2226*Z^8 + 8160*Z^9 + 8400*Z^10 - 2448*Z^11 - 864*Z^12
def B4 (Z : PS) := 81*Z^2 - 379*Z^3 + 323*Z^4 + 909*Z^5 + 2257*Z^6 - 26973*Z^7 + 8769*Z^8 + 100359*Z^9 + 71746*Z^10 - 240012*Z^11 - 36936*Z^12 + 408336*Z^13 + 322272*Z^14 - 46656*Z^15 - 10368*Z^16

private lemma parameter (G : PS) (g : coeff 0 G = 0)
    (h : 8 * G ^ 4 + (32 * X + 12) * G ^ 3 + (48 * X ^ 2 + 23 * X + 6) * G ^ 2 +
      (32 * X ^ 3 + 10 * X ^ 2 - 10 * X + 1) * G + X ^ 3 * (8 * X - 1) = 0) :
    ∃ Z : PS, Z = X * P Z ^ 2 ∧ G = X * B0 Z := by
  let Y := G + X
  let D := 1 + Y - 2*Y^2 - 8*X
  let N := 8*X - 7*Y - 5*Y^2
  let Z := N * D⁻¹
  rw [coeff_zero_eq_constantCoeff_apply] at g
  have hd : constantCoeff D = 1 := by simp [D,Y,g]
  have hz : constantCoeff Z = 0 := by simp [Z,N,Y,g]
  have hd' : D ≠ 0 := fun q => by simp [q] at hd
  have hD : Z*D = N := by
    rw [show Z = N*D⁻¹ by rfl, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [hd]), mul_one]
  have hy : Y * P Z = Z*(1-Z) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hd')
    linear_combination (norm := (dsimp only [D,N,Y,P]; ring))
      ((1+2*Y)*(Z*D+N)+(Y-1)*D)*hD + 8*(Y+1)*h
  have eq : Z = X * P Z ^ 2 := by
    apply mul_left_cancel₀ (show 8*(Z+1) ≠ 0 from
      fun q => by simpa [hz, ← map_ofNat C] using congrArg constantCoeff q)
    linear_combination (norm := (dsimp only [D,N,P]; ring))
      P Z ^ 2 * hD - ((Z+7)*P Z + (5-2*Z)*(Y*P Z+Z*(1-Z)))*hy
  refine ⟨Z,eq,?_⟩
  apply mul_left_cancel₀ (show P Z ≠ 0 from
    fun q => by simpa [P,hz] using congrArg constantCoeff q)
  linear_combination (norm := (dsimp only [Y,B0,P]; ring)) hy + (1-Z)*eq

private lemma velocity (Z : PS) (h : Z = X * P Z ^ 2) : J Z * E Z = Z * P Z := by
  have d := congrArg (d⁄dX ℚ) h
  simp [P, Derivation.leibniz, ← map_ofNat C] at d
  simp only [map_ofNat] at d
  linear_combination (norm := (dsimp only [P,J,E]; ring))
    X*P Z*d - (2*(1+4*Z)*E Z+P Z)*h

private lemma step1 (Z G : PS) (v : J Z * E Z = Z * P Z)
    (h : G = X * B0 Z) : J Z ^ 1 * E G = X * B1 Z := by
  have d := congrArg (d⁄dX ℚ) h
  simp [B0, Derivation.leibniz, ← map_ofNat C] at d
  simp only [map_ofNat] at d
  linear_combination (norm := (dsimp only [E, P, J, B0, B1]; ring))
    X*J Z*d + X*(2*Z-6*Z^2)*v

private lemma step2 (Z G : PS) (v : J Z * E Z = Z * P Z)
    (h : J Z ^ 1 * G = X * B1 Z) : J Z ^ 3 * E G = X * B2 Z := by
  have d := congrArg (d⁄dX ℚ) h
  simp [B1, J, Derivation.leibniz, ← map_ofNat C] at d
  simp only [map_ofNat] at d
  linear_combination (norm := (dsimp only [E, P, J, B1, B2]; ring))
    X*J Z^2*d - 1*E Z*(-1-12*Z)*J Z*h +
    X*(J Z*(6*Z - 21*Z^2 - 24*Z^3) - 1*(-1-12*Z)*B1 Z)*v

private lemma step3 (Z G : PS) (v : J Z * E Z = Z * P Z)
    (h : J Z ^ 3 * G = X * B2 Z) : J Z ^ 5 * E G = X * B3 Z := by
  have d := congrArg (d⁄dX ℚ) h
  simp [B2, J, Derivation.leibniz, ← map_ofNat C] at d
  simp only [map_ofNat] at d
  linear_combination (norm := (dsimp only [E, P, J, B2, B3]; ring))
    X*J Z^2*d - 3*E Z*(-1-12*Z)*J Z*h +
    X*(J Z*(18*Z - 93*Z^2 - 188*Z^3 + 635*Z^4 + 1212*Z^5 - 924*Z^6 - 576*Z^7) - 3*(-1-12*Z)*B2 Z)*v

private lemma step4 (Z G : PS) (v : J Z * E Z = Z * P Z)
    (h : J Z ^ 5 * G = X * B3 Z) : J Z ^ 7 * E G = X * B4 Z := by
  have d := congrArg (d⁄dX ℚ) h
  simp [B3, J, Derivation.leibniz, ← map_ofNat C] at d
  simp only [map_ofNat] at d
  linear_combination (norm := (dsimp only [E, P, J, B3, B4]; ring))
    X*J Z^2*d - 5*E Z*(-1-12*Z)*J Z*h +
    X*(J Z*(54*Z - 345*Z^2 - 416*Z^3 + 3270*Z^4 + 5946*Z^5 - 26173*Z^6 - 17808*Z^7 + 73440*Z^8 + 84000*Z^9 - 26928*Z^10 - 10368*Z^11) - 5*(-1-12*Z)*B3 Z)*v


-- Collect coefficients of 1, X, X² after removing X and clearing J⁷.
def U (Z : PS) := -48*B1 Z*J Z^6 + 246*B2 Z*J Z^4 - 351*B3 Z*J Z^2 + 135*B4 Z
def V (Z : PS) := 48*B0 Z*J Z^7 - 151*B1 Z*J Z^6 - 238*B2 Z*J Z^4 +
  1051*B3 Z*J Z^2 - 710*B4 Z
def W (Z : PS) := 686*B1 Z*J Z^6 + 490*B2 Z*J Z^4 - 2744*B3 Z*J Z^2 -
  1960*B4 Z - 3528*J Z^7

set_option maxHeartbeats 800000 in
private lemma cancel (Z : PS) : P Z^4 * U Z + Z * P Z^2 * V Z + Z^2 * W Z = 0 := by
  unfold U V W B0 B1 B2 B3 B4 J P
  ring

private lemma ode (Z G : PS) (hz : Z = X * P Z ^ 2) (h : G = X * B0 Z) :
    48*X*G + (686*X^2 - 151*X - 48)*E G +
      (490*X^2 - 238*X + 246)*E (E G) + (-2744*X^2 + 1051*X - 351)*E (E (E G)) +
      (-1960*X^2 - 710*X + 135)*E (E (E (E G))) = 3528*X^3 := by
  have z : constantCoeff Z = 0 := by simpa using congrArg constantCoeff hz
  have p : P Z ≠ 0 := fun q => by simpa [P,z] using congrArg constantCoeff q
  have j : J Z ≠ 0 := fun q => by simpa [J,z] using congrArg constantCoeff q
  have c : U Z + X * V Z + X^2 * W Z = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 4 p)
    linear_combination cancel Z - (P Z^2 * V Z + (X*P Z^2 + Z)*W Z)*hz
  have v := velocity Z hz
  have e1 := step1 Z G v h
  have e2 := step2 Z _ v e1
  have e3 := step3 Z _ v e2
  have e4 := step4 Z _ v e3
  apply mul_left_cancel₀ (pow_ne_zero 7 j)
  linear_combination (norm := (unfold U V W; ring))
    48*X*J Z^7*h + (686*X^2 - 151*X - 48)*J Z^6*e1 +
    (490*X^2 - 238*X + 246)*J Z^4*e2 + (-2744*X^2 + 1051*X - 351)*J Z^2*e3 +
    (-1960*X^2 - 710*X + 135)*e4 + X*c

private lemma coeff_E (k : ℕ) (H : PS) : coeff k (E H) = coeff k H * k := by
  cases k <;> simp [E, coeff_derivative]

end
end P099553

open P099553 in
theorem OMA.solution : type_of% @OMA.S_oeis_a099553.main := by
  intro G hG hP n hn
  obtain ⟨Z,hz,eq⟩ := parameter G hG hP
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e := congrArg (coeff (k+4)) (ode Z G hz eq)
  simp [sub_mul, add_mul, neg_mul, mul_assoc, ← map_ofNat C, coeff_X_pow_mul', coeff_E] at e ⊢
  linear_combination e
