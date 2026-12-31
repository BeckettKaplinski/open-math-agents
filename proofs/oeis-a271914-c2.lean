import OMAStatements.S_oeis_a271914_c2

open OMA.S_oeis_a271914_c2

namespace GridWitness

/-- Azmi C. Özgen's configuration for T(6,17) from
https://oeis.org/A271914/a271914_2.txt -/
private def points : List (Fin 6 × Fin 17) :=
  [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7),
   (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15),
   (1,0), (1,16), (2,0), (2,16), (4,0), (4,16), (5,0), (5,16)]

private theorem size : points.toFinset.card = 22 := by
  rw [List.toFinset_card_of_nodup (by decide : points.Nodup)]
  rfl

local instance (p q r : Fin 6 × Fin 17) : Decidable (collinear p q r) := by
  unfold collinear
  infer_instance

set_option maxHeartbeats 2000000 in
private theorem valid : Good points.toFinset := by
  have check : (points.all fun p => points.all fun q => points.all fun r =>
      decide (d2 p q = d2 p r → collinear p q r)) = true := by
    decide +kernel
  simpa only [Good, List.mem_toFinset, List.all_eq_true, decide_eq_true_eq] using check

theorem lower : 22 ≤ T 6 17 := by
  classical
  rw [← size]
  unfold T
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, valid⟩)

end GridWitness

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a271914_c2.main) := by
  intro h
  have upper := h.2.2 6 17 (by decide) ⟨3, rfl⟩ (by decide)
  have lower := GridWitness.lower
  omega
