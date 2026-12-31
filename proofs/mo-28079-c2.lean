import OMAStatements.S_mo_28079_c2

open MeasureTheory OMA.S_mo_28079_c2
open scoped Pointwise

private theorem measurableH {n : ℕ} (s : SignVec n) : MeasurableSet (hemisphere s) := by
  unfold hemisphere
  apply (isClosed_le continuous_const _).measurableSet
  fun_prop

private theorem angle_eq {n : ℕ} (hn : 1 ≤ n) (t : Finset (SignVec n)) :
    (volume : Measure (Space n)).toSphere.real (⋂ s ∈ t, hemisphere s) /
    (volume : Measure (Space n)).toSphere.real Set.univ = solidAngle t := by
  have hm : MeasurableSet (⋂ s ∈ t, hemisphere s) :=
    MeasurableSet.iInter fun s => MeasurableSet.iInter fun _ => measurableH s
  unfold solidAngle
  simp only [measureReal_def, Measure.toSphere_apply' _ hm, Measure.toSphere_apply_univ,
    ENNReal.toReal_mul, ENNReal.toReal_natCast]
  apply mul_div_mul_left
  simp [Space, Nat.ne_of_gt hn]

theorem OMA.solution : type_of% @OMA.S_mo_28079_c2.main := by
  intro n p hn
  let A := fun s : SignVec n => {x : Fin p → Sphere n | ∀ j, x j ∈ hemisphere s}
  have hm : ∀ s ∈ Finset.univ, MeasurableSet (A s) := by
    intro s _
    simp only [A, Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => (continuous_apply j).measurable (measurableH s)
  have hu : {x : Fin p → Sphere n | ∃ s : SignVec n, ∀ j, x j ∈ hemisphere s} =
      ⋃ s ∈ Finset.univ, A s := by
    ext x
    simp [A]
  unfold sphereProb
  dsimp only
  rw [hu, measureReal_biUnion_eq_sum_powerset hm, Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro t _
  have hi : (⋂ s ∈ t, A s) =
      Set.pi Set.univ (fun _ : Fin p => ⋂ s ∈ t, hemisphere s) := by
    ext x
    simp only [A, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
    exact ⟨fun h j s hs => h s hs j, fun h s hs j => h j s hs⟩
  rw [mul_div_assoc, hi, ← angle_eq hn t, div_pow]
  simp only [measureReal_def, Measure.pi_pi, Measure.pi_univ, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
