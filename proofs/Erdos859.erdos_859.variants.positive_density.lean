import FormalConjectures.ErdosProblems.«859»

/-! Membership in the divisor-sum set is periodic at positive indices. Counting from one
lets Nat.count_add' give the gain over each period directly. The centered counting
error is periodic and bounded. -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d8814bb31c2cae743ba6c8ef017815908d8094db/proofs/Erdos859.erdos_859.variants.positive_density.lean (via LTS Wiki)
-- Credit: @GMoney4362 for the original formalization. This shortens the existing periodicity proof.
open Nat Set Filter

theorem OMA.solution : type_of% @Erdos859.erdos_859.variants.positive_density := by
  classical
  intro t
  let S := Erdos859.DivisorSumSet t
  let N n : ℝ := count (· ∈ S) (n + 1)
  let c := (N (t !) - N 0) / (t !)
  let g n := ‖N n - (n + 1 : ℕ) * c‖
  have d := t.factorial_pos
  have p n : n + (t ! + 1) ∈ S ↔ n + 1 ∈ S :=
    exists_congr fun s => and_congr_left fun h => forall₂_congr fun i m => by
      obtain _ | i := i
      · simp
      · simp [← add_assoc, add_right_comm n (t !) 1,
          Nat.dvd_add_left (dvd_factorial i.succ_pos (h ▸ Finset.single_le_sum (f := id) (by simp) m))]
  have h n : N (n + t !) = N n + t ! * c := by
    simp [N, c, add_assoc, count_add' _ n, p, mul_div_cancel₀, d.ne']
  have b : g.Periodic (t !) := fun n => by
    simp [g, h]
    ring_nf
  have m : t ! ∈ S := by
    obtain _ | t := t
    exacts [⟨∅, by simp⟩, ⟨{t + 1}, by simp [dvd_factorial, d.ne']⟩]
  have ⟨M, k⟩ := ((finite_Iio (t !)).image g).bddAbove
  refine ⟨c, div_pos (sub_pos.2 (Nat.cast_lt.2
    ((count_monotone _ d).trans_lt (by simpa using m)))) (by positivity),
    tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm'
    (eventually_atTop.2 ⟨1, ?_⟩) (tendsto_const_div_atTop_nhds_zero_nat M))⟩
  rintro (_ | n) e
  · omega
  rw [partialDensity, univ_inter, ncard_Iio_nat, div_sub' (by positivity), norm_div, Real.norm_natCast]
  gcongr
  simpa [g, N, count_eq_card_filter_range, ← ncard_coe_finset, inter_def, and_comm] using
    k ⟨_, n.mod_lt d, b.map_mod_nat n⟩
