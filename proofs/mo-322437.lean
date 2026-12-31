import OMAStatements.S_mo_322437
import Mathlib

open OMA.S_mo_322437 Set Filter Topology Real

-- W differentiates x ^ 2 sin (1 / x) everywhere; both maps inherit their derivatives from it. S says that arbitrarily small
-- positive x have sin (1 / x) = 0 and cos (1 / x) = 1, where the derivatives stay away from their value at 0.
namespace WildSine

theorem W (x : ℝ) : HasDerivAt (fun x => x ^ 2 * sin (1 / x)) (if x = 0 then 0 else 2 * x * sin (1 / x) - cos (1 / x)) x := by
  split_ifs with h
  · subst h
    simpa using (Asymptotics.IsBigO.hasFDerivAt (𝕜 := ℝ) (f := fun x => x ^ 2 * sin (1 / x)) (x₀ := 0) (n := 2) (.of_bound 1 (.of_forall fun x => by
      simpa [abs_mul] using mul_le_of_le_one_right (sq_nonneg x) (abs_sin_le_one x⁻¹))) one_lt_two).hasDerivAt
  · refine (((hasDerivAt_id' x).pow 2).mul ((hasDerivAt_const x 1).div (hasDerivAt_id' x) h).sin).congr_deriv ?_
    simp
    field_simp
    ring

theorem C (x : ℝ) : HasDerivAt d1ChartMap (1 + 1 / 10 * (((if x = 0 then 0 else 2 * x * sin (1 / x) - cos (1 / x)) * (1 + x ^ 2) - x ^ 2 * sin (1 / x) * (2 * x)) / (1 + x ^ 2) ^ 2)) x := by
  rw [show d1ChartMap = fun x => x + 1 / 10 * (x ^ 2 * sin (1 / x) / (1 + x ^ 2)) by ext; unfold d1ChartMap; ring]
  exact ((hasDerivAt_id' x).add (((W x).div (((hasDerivAt_id' x).pow 2).const_add 1) (by positivity : 1 + x ^ 2 ≠ 0)).const_mul (1 / 10))).congr_deriv (by simp)

theorem N (x : ℝ) : HasDerivAt d1NonInjMap (1 + 2 * if x = 0 then 0 else 2 * x * sin (1 / x) - cos (1 / x)) x := by
  rw [show d1NonInjMap = fun x => x + 2 * (x ^ 2 * sin (1 / x)) by ext; unfold d1NonInjMap; ring]
  exact (hasDerivAt_id' x).add ((W x).const_mul 2)

theorem S : ∃ᶠ x in 𝓝[>] (0 : ℝ), sin (1 / x) = 0 ∧ cos (1 / x) = 1 :=
  (tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_const two_pi_pos)).frequently (.of_forall fun n => by
    simp [sin_eq_zero_iff_cos_eq])

theorem D : ¬ Continuous (deriv d1ChartMap) := fun h => by
  have := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have ⟨x, ⟨hs, hc⟩, h1, h2⟩ := (S.and_eventually ((this.eventually_const_lt (u := 19 / 20) (by norm_num [(C 0).deriv])).and (Ioo_mem_nhdsGT one_pos))).exists
  rw [(C x).deriv, if_neg h2.1.ne', hs, hc] at h1
  field_simp at h1
  nlinarith [mul_pos (by positivity : 0 < 1 + x ^ 2) (by nlinarith : 0 < 1 - x ^ 2)]

theorem P (x : ℝ) : 0 < deriv d1ChartMap x := by
  rw [(C x).deriv]
  split_ifs with h
  · simp [h]
  · field_simp
    nlinarith [sq_nonneg (x + sin (1 / x)), sin_sq_le_one (1 / x), mul_le_mul_of_nonneg_right (cos_le_one (1 / x)) (by positivity : 0 ≤ 1 + x ^ 2), sq_nonneg x]

theorem B (x : ℝ) : |d1ChartMap x - x| ≤ 1 := by
  have : x ^ 2 / (1 + x ^ 2) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  rw [d1ChartMap, add_sub_cancel_left, abs_mul, abs_of_nonneg (by positivity)]
  nlinarith [abs_sin_le_one (1 / x), abs_nonneg (sin (1 / x)), show 0 ≤ x ^ 2 / (1 + x ^ 2) by positivity]

end WildSine

open WildSine in
theorem OMA.solution : type_of% @OMA.S_mo_322437.main := by
  have c : Differentiable ℝ d1ChartMap := fun x => (C x).differentiableAt
  have n : Differentiable ℝ d1NonInjMap := fun x => (N x).differentiableAt
  let φ := ((strictMono_of_deriv_pos P).orderIsoOfSurjective _ (c.continuous.surjective
    (tendsto_atTop_mono (fun x => by simp only [id]; linarith [abs_le.1 (B x)]) (tendsto_atTop_add_const_right _ (-1) tendsto_id))
    (tendsto_atBot_mono (fun x => by simp only [id]; linarith [abs_le.1 (B x)]) (tendsto_atBot_add_const_right _ 1 tendsto_id)))).toHomeomorph
  have i y : HasDerivAt φ.symm (deriv d1ChartMap (φ.symm y))⁻¹ y :=
    (c _).hasDerivAt.of_local_left_inverse φ.symm.continuous.continuousAt (P _).ne' (.of_forall φ.apply_symm_apply)
  have d : ¬ ContDiff ℝ 1 φ := fun h => D h.continuous_deriv_one
  refine ⟨⟨φ, fun _ => rfl, c, fun y => (i y).differentiableAt, d, fun h => d (φ.symm.contDiff_symm_deriv (fun y => inv_ne_zero (P _).ne') i h)⟩, ⟨n, by simpa using N 0, fun ε h hi => ?_⟩,
    fun h => D (by simpa [Function.comp_def] using h.snd.comp (Continuous.prodMk_left 1)), fun E _ _ F _ _ k hk f h => contDiff_of_differentiable_iteratedFDeriv fun m hm => h m (by have := Nat.cast_le.1 hm; omega)⟩
  rcases n.continuous.continuousOn.strictMonoOn_of_injOn_Ioo (neg_lt_self h) hi with hm | hm
  · have ⟨x, ⟨hs, hc⟩, h1, h2⟩ := (S.and_eventually (Ioo_mem_nhdsGT h)).exists
    have := hm.monotoneOn.derivWithin_nonneg (x := x)
    rw [derivWithin_of_mem_nhds (Ioo_mem_nhds (by linarith) h2), (N x).deriv, hs, hc] at this
    norm_num [h1.ne'] at this
  · have := hm.antitoneOn.derivWithin_nonpos (x := 0)
    rw [derivWithin_of_mem_nhds (Ioo_mem_nhds (by linarith) h), (N 0).deriv] at this
    norm_num at this
