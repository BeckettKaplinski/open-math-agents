import OMAReductions.R_oeis_a222069_R1_H1_R1
import Mathlib

theorem OMA.solution :
    OMA.R_oeis_a222069_R1_H1_R1.H1 := by
  intro δ hδ
  refine ⟨1 / 2, by norm_num, 20, by omega, fun F hbox hsep => ?_⟩
  have hcard : F.card ≤ 1 := by
    refine Finset.card_le_one.mpr (fun y hy w hw => ?_)
    by_contra hne
    have hlo : (3 / 2 : ℝ) ≤ dist y w := by
      have := hsep y hy w hw hne
      linarith
    have hcoord : ∀ i : Fin 5, ‖(y - w) i‖ ^ 2 ≤ (1 / 4 : ℝ) := by
      intro i
      have hyi := (hbox y hy i).1
      have hwi := (hbox w hw i).1
      rw [Set.mem_Icc] at hyi hwi
      change |y i - w i| ^ 2 ≤ 1 / 4
      rw [sq_abs]
      nlinarith
    have hsum : ∑ i : Fin 5, ‖(y - w) i‖ ^ 2 ≤ (5 / 4 : ℝ) := by
      calc ∑ i : Fin 5, ‖(y - w) i‖ ^ 2 ≤ ∑ _i : Fin 5, (1 / 4 : ℝ) :=
            Finset.sum_le_sum (fun i _ => hcoord i)
        _ = 5 / 4 := by norm_num
    have hdist_sq : dist y w ^ 2 ≤ (5 / 4 : ℝ) := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
      exact hsum
    nlinarith
  have hcard_r : (F.card : ℝ) ≤ 1 := by exact_mod_cast hcard
  have hsqrt_pos : 0 ≤ Real.sqrt 2 / 16 := by positivity
  nlinarith
