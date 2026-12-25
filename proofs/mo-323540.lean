import OMAStatements.S_mo_323540
import Mathlib.Tactic
open OMA.S_mo_323540 Fin

-- Both 4-forms are expanded over all index tuples. The Chern-Weil subspace is pinned down by evaluating
-- on the curvature tensors u_i u_j (d_ik d_jl - d_il d_jk) with u = (1,1,0,0) and u = (1,1,1,0).
lemma e {K : Type} [Field K] (h : (2 : K) ≠ 0) (T : AlgCurv4 K) :
    eulerForm4 T = 4 * (normCurvSq4 T - 4 * normRicciSq4 T + scalar4 T ^ 2) := by
  have l := T.skew_left
  have r := T.skew_right
  have p := T.pair_symm
  have z i k l : T.R i i k l = 0 := by grind
  have y i j k : T.R i j k k = 0 := by grind
  have b := eq_neg_of_add_eq_zero_right (T.bianchi 0 1 2 3)
  simp [eulerForm4, normCurvSq4, normRicciSq4, scalar4, ricci4, sum_univ_four, leviCivita4, z, y,
    l 0, l 1 2, l 1 3, l 2 3, r _ _ 0, r _ _ 1 2, r _ _ 1 3, r _ _ 2 3,
    p 0 1, p 0 2 0 3, p 0 2 1, p 0 2 2, p 0 3 1, p 0 3 2, p 1 2 1 3, p 1 2 2, p 1 3 2] at b ⊢
  rw [b]
  ring

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_323540.main := by
  have C (K) [Field K] (h : (2 : K) ≠ 0) (i : (3 : K) ≠ 0) (a b c d p q : K) (k : ∀ T,
      a * normCurvSq4 T + b * normRicciSq4 T + c * scalar4 T ^ 2 + d * pontForm4 T =
        p * eulerForm4 T + q * pontForm4 T) : b = -4 * a ∧ c = a := by
    have k (u : Fin 4 → K) := k {
      R i j k l := u i * u j * ((if i = k ∧ j = l then 1 else 0) - if i = l ∧ j = k then 1 else 0)
      skew_left := by grind
      skew_right := by grind
      pair_symm := by grind
      bianchi := by grind }
    have x := k ![1, 1, 0, 0]
    have y := k ![1, 1, 1, 0]
    simp [e h, normCurvSq4, normRicciSq4, ricci4, scalar4, pontForm4, sum_univ_four, leviCivita4] at x y
    constructor <;> apply mul_left_cancel₀ (mul_ne_zero h (mul_ne_zero h i)) <;> grind
  refine ⟨fun K _ ↦ e, fun K _ T ↦ ⟨{
      R i j k l := reflectSign i * reflectSign j * reflectSign k * reflectSign l * T.R i j k l
      skew_left := by grind [T.skew_left]
      skew_right := by grind [T.skew_right]
      pair_symm := by grind [T.pair_symm]
      bianchi i j k l := by grind [T.bianchi i j k l] }, fun _ _ _ _ ↦ rfl, ?_⟩,
    fun K _ h i a b c d ↦ ⟨fun ⟨p, q, k⟩ ↦ C K h i a b c d p q k, fun ⟨p, q⟩ ↦ ⟨a / 2 / 2, d, fun T ↦ by rw [p, q, e h]; field_simp; ring⟩⟩,
    fun K _ h i ↦ ⟨?_, ?_, ?_⟩⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [normCurvSq4, normRicciSq4, ricci4, scalar4, eulerForm4, pontForm4, reflectSign, sum_univ_four, leviCivita4] <;> ring
  all_goals rintro ⟨p, q, k⟩
  · simpa using C K h i 1 0 0 0 p q (by simpa using k)
  · simpa using C K h i 0 1 0 0 p q (by simpa using k)
  · simpa using C K h i 0 0 1 0 p q (by simpa using k)
