import OMAReductions.R_mo_330240_R1_H2_R2_H1_R2
import Mathlib

/-!
For Monsky's Example 2, use the coordinates of @PythonProgrammer77's
reduction. In fact the translation identity holds for every exponent.
We build polynomials fixed by translation, with prescribed last coordinate,
by alternating squaring and multiplication by U after squaring.
-/

open Polynomial
open OMA.R_mo_330240_R1_H2_R2 (vanish)

namespace MonskyTranslation

private abbrev FPoly := (ZMod 2)[X]

private noncomputable def value (U V A B D : FPoly) : FPoly :=
  A.comp V + U * B.comp V + U^2 * D.comp V

-- The bounds on the first two coordinates keep the correction in range.
private def Fits (U T Z : FPoly) (N : ℕ) (D : FPoly) : Prop :=
  ∃ A B : FPoly, A.natDegree ≤ N + 1 ∧ B.natDegree ≤ N ∧
    value U T A B D = value U Z A B D

variable {U T Z V : FPoly} {N : ℕ}

-- U⁴ = U V² + U² V sends the square of the last coordinate
-- to both the middle and last coordinates.
private lemma squareValue (h : U^3 = V^2 + U*V) (A B D : FPoly) :
    value U V (A^2) (X^2 * D^2) (B^2 + X * D^2) = (value U V A B D)^2 := by
  have h4 : U^4 = U*V^2 + U^2*V := by linear_combination U * h
  simp only [value, add_comp, mul_comp, pow_comp, X_comp, add_pow_char, mul_pow]
  linear_combination -(D.comp V)^2 * h4

private lemma timesSquareValue (h : U^3 = V^2 + U*V) (A B D : FPoly) :
    value U V (X^2 * (B^2 + X * D^2)) (A^2 + X * (B^2 + X * D^2)) (X^2 * D^2) =
      U * (value U V A B D)^2 := by
  rw [← squareValue h A B D]
  simp only [value, add_comp, mul_comp, pow_comp, X_comp]
  linear_combination -((B.comp V)^2 + V*(D.comp V)^2) * h

private lemma fitsZero : Fits U T Z N 0 :=
  ⟨0, 0, by simp, by simp, by simp [value]⟩

private lemma fitsOne : Fits U T Z N 1 :=
  ⟨0, 0, by simp, by simp, by simp [value]⟩

private lemma fitsAdd {D E : FPoly} (hd : Fits U T Z N D) (he : Fits U T Z N E) :
    Fits U T Z N (D + E) := by
  obtain ⟨A, B, ha, hb, h⟩ := hd
  obtain ⟨P, Q, hp, hq, k⟩ := he
  refine ⟨A + P, B + Q, (natDegree_add_le ..).trans (max_le ha hp),
    (natDegree_add_le ..).trans (max_le hb hq), ?_⟩
  simp only [value, add_comp] at h k ⊢
  linear_combination h + k

private lemma fitsSum (s : Finset ℕ) (f : ℕ → FPoly)
    (hf : ∀ i ∈ s, Fits U T Z N (f i)) : Fits U T Z N (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact fitsZero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact fitsAdd (hf i (Finset.mem_insert_self ..))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

-- An even correction is a sum of the even monomials already constructed.
private lemma fitsSquare {L : ℕ} (he : ∀ i ≤ L, Fits U T Z N ((X^i)^2))
    (B : FPoly) (hb : B.natDegree ≤ L) : Fits U T Z N (B^2) := by
  change Fits U T Z N (frobenius FPoly 2 B)
  rw [B.as_sum_range_C_mul_X_pow, map_sum]
  apply fitsSum
  intro i hi
  have bit : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases bit (B.coeff i) with h | h
  · rw [h, C_0, zero_mul, map_zero]
    exact fitsZero
  · rw [h, C_1, one_mul]
    exact he i (by have := Finset.mem_range.mp hi; omega)

private lemma degreeStep {B D : FPoly} (hb : B.natDegree ≤ N) (hd : D.natDegree ≤ N) :
    (B^2 + X * D^2).natDegree ≤ 2*N + 1 := by
  refine (natDegree_add_le ..).trans (max_le ?_ ((natDegree_mul_le ..).trans ?_))
  · rw [natDegree_pow]; omega
  · rw [natDegree_X, natDegree_pow]; omega

private lemma fitsEven (ht : U^3 = T^2 + U*T) (hz : U^3 = Z^2 + U*Z)
    {D : FPoly} (hd : D.natDegree ≤ N) (hf : Fits U T Z N D) :
    Fits U T Z (2*N + 2) (X^2 * D^2) := by
  obtain ⟨A, B, ha, hb, h⟩ := hf
  refine ⟨X^2 * (B^2 + X * D^2), A^2 + X * (B^2 + X * D^2), ?_, ?_, ?_⟩
  · apply (natDegree_mul_le ..).trans
    rw [natDegree_X_pow]
    have := degreeStep hb hd
    omega
  · refine (natDegree_add_le ..).trans (max_le ?_ ((natDegree_mul_le ..).trans ?_))
    · rw [natDegree_pow]; omega
    · rw [natDegree_X]
      have := degreeStep hb hd
      omega
  · rw [timesSquareValue ht, timesSquareValue hz, h]

private lemma fitsOdd (ht : U^3 = T^2 + U*T) (hz : U^3 = Z^2 + U*Z)
    (he : ∀ i ≤ N+1, Fits U T Z (2*N + 2) ((X^i)^2))
    {D : FPoly} (hd : D.natDegree ≤ N) (hf : Fits U T Z N D) :
    Fits U T Z (2*N + 2) (X * D^2) := by
  obtain ⟨A, B, ha, hb, h⟩ := hf
  have hs : Fits U T Z (2*N + 2) (B^2 + X * D^2) := by
    refine ⟨A^2, X^2 * D^2, ?_, (natDegree_mul_le ..).trans ?_, ?_⟩
    · rw [natDegree_pow]; omega
    · rw [natDegree_X_pow, natDegree_pow]; omega
    · rw [squareValue ht, squareValue hz, h]
  have k := fitsAdd (fitsSquare he B (by omega)) hs
  rw [← add_assoc, vanish, zero_add] at k
  exact k

-- At the new bound we first lift every even monomial by U times a square.
-- A plain square then gives each odd monomial up to an even correction.
private lemma grow (ht : U^3 = T^2 + U*T) (hz : U^3 = Z^2 + U*Z)
    (ih : ∀ i ≤ N, Fits U T Z N (X^i)) :
    ∀ i ≤ 2*N + 2, Fits U T Z (2*N + 2) (X^i) := by
  have he : ∀ i ≤ N+1, Fits U T Z (2*N + 2) ((X^i)^2) := by
    intro i hi
    cases i with
    | zero => rw [pow_zero, one_pow]; exact fitsOne
    | succ i =>
      rw [pow_succ' X i, mul_pow]
      exact fitsEven ht hz (by rw [natDegree_X_pow]; omega) (ih i (by omega))
  intro i hi
  obtain ⟨r, hr⟩ : ∃ r : ℕ, i = 2*r ∨ i = 2*r + 1 := ⟨i/2, by omega⟩
  rcases hr with h | h
  · rw [h, mul_comm 2 r, pow_mul]
    exact he r (by omega)
  · rw [h, pow_succ', mul_comm 2 r, pow_mul]
    exact fitsOdd ht hz he (by rw [natDegree_X_pow]; omega) (ih r (by omega))

private lemma translate (ht : U^3 = T^2 + U*T) (hz : U^3 = Z^2 + U*Z) (n : ℕ) :
    ∃ P Q : FPoly, U^2 * (T^n + Z^n) =
      P.comp T + P.comp Z + U * (Q.comp T + Q.comp Z) := by
  have cover : ∃ N : ℕ, n ≤ N ∧ ∀ i ≤ N, Fits U T Z N (X^i) := by
    induction n with
    | zero =>
      refine ⟨0, le_rfl, ?_⟩
      intro i hi
      rw [show i = 0 by omega, pow_zero]
      exact fitsOne
    | succ n ih =>
      obtain ⟨N, hn, hf⟩ := ih
      exact ⟨2*N + 2, by omega, grow ht hz hf⟩
  obtain ⟨N, hn, hf⟩ := cover
  obtain ⟨P, Q, _, _, h⟩ := hf n hn
  refine ⟨P, Q, ?_⟩
  simp only [value, pow_comp, X_comp] at h
  linear_combination h + U^2 * vanish (Z^n) - vanish (P.comp T) - U * vanish (Q.comp T)

end MonskyTranslation

theorem OMA.solution : OMA.R_mo_330240_R1_H2_R2_H1_R2.H1 := by
  let U : (ZMod 2)[X] := X * (X+1)
  let T := X * U
  let Z := (X+1) * U
  have hc : U^3 = T*Z := by unfold T Z U; ring
  have h : Z = T + U := by unfold T Z; ring
  have k : T = Z + U := by rw [h, add_assoc, vanish, add_zero]
  have ht : U^3 = T^2 + U*T := by rw [hc, h]; ring
  have hz : U^3 = Z^2 + U*Z := by rw [hc, k]; ring
  exact fun j => MonskyTranslation.translate ht hz (16*j+12)
