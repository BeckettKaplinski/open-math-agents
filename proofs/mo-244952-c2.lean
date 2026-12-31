import OMAStatements.S_mo_244952_c2

open Filter Topology

namespace OMA.Pf_mo_244952_c2

theorem part1 (X Y Z : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (ι : X →L[ℝ] Z) (L : X →L[ℝ] Y) (C : ℝ)
    (hι : IsCompactOperator ι) (hest : ∀ u : X, ‖u‖ ≤ C * (‖ι u‖ + ‖L u‖))
    (W : Submodule ℝ X) (hW : IsClosed (W : Set X)) (hWL : W ⊓ LinearMap.ker (L : X →ₗ[ℝ] Y) = ⊥) :
    ∃ C' : ℝ, ∀ u ∈ W, ‖u‖ ≤ C' * ‖L u‖ := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨C₀, hC₀pos, hest'⟩ : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ u : X, ‖u‖ ≤ C₀ * (‖ι u‖ + ‖L u‖) :=
    ⟨|C| + 1, by positivity, fun u =>
      le_trans (hest u)
        (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (by positivity))⟩
  choose u huW hu using fun n : ℕ => hcon ((n : ℝ) + 1)
  have hu0 : ∀ n, u n ≠ 0 := by
    intro n h
    have h' := hu n
    rw [h] at h'
    simp at h'
  have hupos : ∀ n, 0 < ‖u n‖ := fun n => norm_pos_iff.2 (hu0 n)
  obtain ⟨v, hvW, hvnorm, hLv⟩ : ∃ v : ℕ → X, (∀ n, v n ∈ W) ∧ (∀ n, ‖v n‖ = 1) ∧
      ∀ n, ‖L (v n)‖ ≤ 1 / ((n : ℝ) + 1) := by
    refine ⟨fun n => ‖u n‖⁻¹ • u n, fun n => W.smul_mem _ (huW n), fun n => ?_, fun n => ?_⟩
    · have hne : ‖u n‖ ≠ 0 := (hupos n).ne'
      simp only [norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ hne
    · have hne : ‖u n‖ ≠ 0 := (hupos n).ne'
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      simp only [map_smul, norm_smul, norm_inv, norm_norm]
      have h1 : ‖L (u n)‖ ≤ ‖u n‖ / ((n : ℝ) + 1) := by
        rw [le_div_iff₀ hn1]
        linarith [hu n]
      calc ‖u n‖⁻¹ * ‖L (u n)‖ ≤ ‖u n‖⁻¹ * (‖u n‖ / ((n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (norm_nonneg _))
        _ = 1 / ((n : ℝ) + 1) := by field_simp
  obtain ⟨K, hK, hιK⟩ :=
    IsCompactOperator.image_closedBall_subset_compact (f := (ι : X →ₗ[ℝ] Z)) hι (1 : ℝ)
  have hvK : ∀ n, ι (v n) ∈ K := by
    intro n
    apply hιK
    refine ⟨v n, ?_, rfl⟩
    simp [Metric.mem_closedBall, hvnorm n]
  obtain ⟨z, -, φ, hφ, hz⟩ := hK.tendsto_subseq (x := fun n => ι (v n)) hvK
  have hL0 : Tendsto (fun k => L (v (φ k))) atTop (𝓝 0) := by
    have hb : Tendsto (fun k => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    exact squeeze_zero_norm (fun k => hLv (φ k)) hb
  have hcauchy : CauchySeq (fun k => v (φ k)) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    have hδ : 0 < ε / (4 * C₀) := by positivity
    obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 hz _ hδ
    obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.1 hL0 _ hδ
    refine ⟨max N1 N2, fun n hn => ?_⟩
    show dist (v (φ n)) (v (φ (max N1 N2))) < ε
    have a1 := hN1 n (le_trans (le_max_left _ _) hn)
    have a2 := hN1 (max N1 N2) (le_max_left _ _)
    have b1 := hN2 n (le_trans (le_max_right _ _) hn)
    have b2 := hN2 (max N1 N2) (le_max_right _ _)
    simp only [Function.comp_apply] at a1 a2
    rw [dist_zero_right] at b1 b2
    rw [dist_eq_norm]
    have e := hest' (v (φ n) - v (φ (max N1 N2)))
    rw [map_sub, map_sub] at e
    have t1 : ‖ι (v (φ n)) - ι (v (φ (max N1 N2)))‖ ≤
        dist (ι (v (φ n))) z + dist (ι (v (φ (max N1 N2)))) z := by
      rw [← dist_eq_norm]
      exact dist_triangle_right _ _ _
    have t2 : ‖L (v (φ n)) - L (v (φ (max N1 N2)))‖ ≤
        ‖L (v (φ n))‖ + ‖L (v (φ (max N1 N2)))‖ := norm_sub_le _ _
    have hsum : ‖ι (v (φ n)) - ι (v (φ (max N1 N2)))‖ +
        ‖L (v (φ n)) - L (v (φ (max N1 N2)))‖ < 4 * (ε / (4 * C₀)) := by linarith
    have hm := mul_lt_mul_of_pos_left hsum hC₀pos
    have hC₀ne : C₀ ≠ 0 := hC₀pos.ne'
    have e4 : C₀ * (4 * (ε / (4 * C₀))) = ε := by field_simp
    linarith
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hxW : x ∈ W := hW.mem_of_tendsto hx (Eventually.of_forall fun k => hvW (φ k))
  have hxnorm : ‖x‖ = 1 := by
    have h1 : Tendsto (fun k => ‖v (φ k)‖) atTop (𝓝 ‖x‖) := hx.norm
    have h2 : Tendsto (fun k => ‖v (φ k)‖) atTop (𝓝 1) := by
      simp only [hvnorm]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2
  have hLx : L x = 0 := by
    have h1 : Tendsto (fun k => L (v (φ k))) atTop (𝓝 (L x)) :=
      (L.continuous.tendsto x).comp hx
    exact tendsto_nhds_unique h1 hL0
  have hmem : x ∈ W ⊓ LinearMap.ker (L : X →ₗ[ℝ] Y) := Submodule.mem_inf.2 ⟨hxW, LinearMap.mem_ker.2 hLx⟩
  rw [hWL] at hmem
  have hx0 : x = 0 := (Submodule.mem_bot ℝ).1 hmem
  rw [hx0, norm_zero] at hxnorm
  exact zero_ne_one hxnorm

theorem part2 (X Y Z : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (ι : X →L[ℝ] Z) (L : X →L[ℝ] Y) (C : ℝ) (hC : 0 ≤ C)
    (hest : ∀ u : X, ‖u‖ ≤ C * (‖ι u‖ + ‖L u‖)) (W : Submodule ℝ X) :
    (∀ κ : ℝ, (∀ u ∈ W, ‖ι u‖ ≤ κ * ‖L u‖) → ∀ u ∈ W, ‖u‖ ≤ C * (κ + 1) * ‖L u‖) ∧
    (∀ C' : ℝ, (∀ u ∈ W, ‖u‖ ≤ C' * ‖L u‖) → ∀ u ∈ W, ‖ι u‖ ≤ ‖ι‖ * C' * ‖L u‖) := by
  refine ⟨fun κ hκ u hu => ?_, fun C' hC' u hu => ?_⟩
  · calc ‖u‖ ≤ C * (‖ι u‖ + ‖L u‖) := hest u
      _ ≤ C * (κ * ‖L u‖ + ‖L u‖) :=
          mul_le_mul_of_nonneg_left (by linarith [hκ u hu]) hC
      _ = C * (κ + 1) * ‖L u‖ := by ring
  · calc ‖ι u‖ ≤ ‖ι‖ * ‖u‖ := ι.le_opNorm u
      _ ≤ ‖ι‖ * (C' * ‖L u‖) := mul_le_mul_of_nonneg_left (hC' u hu) (norm_nonneg ι)
      _ = ‖ι‖ * C' * ‖L u‖ := by ring

theorem idCompact : IsCompactOperator (ContinuousLinearMap.id ℝ ℝ) := by
  refine ⟨Metric.closedBall 0 1, isCompact_closedBall 0 1, ?_⟩
  have h : (ContinuousLinearMap.id ℝ ℝ : ℝ → ℝ) ⁻¹' Metric.closedBall 0 1 =
      Metric.closedBall 0 1 := by
    ext y
    simp
  rw [h]
  exact Metric.closedBall_mem_nhds (0 : ℝ) one_pos

theorem part3 :
    ¬ ∃ Φ : ℝ → ℝ → ℝ,
      ∀ (X Y Z : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
        [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
        (ι : X →L[ℝ] Z) (L : X →L[ℝ] Y) (C : ℝ),
        0 ≤ C → IsCompactOperator ι → Function.Injective ι →
        (∀ u : X, ‖u‖ ≤ C * (‖ι u‖ + ‖L u‖)) →
        LinearMap.ker (L : X →ₗ[ℝ] Y) = ⊥ →
          ∀ u : X, ‖u‖ ≤ Φ C ‖ι‖ * ‖L u‖ := by
  rintro ⟨Φ, hΦ⟩
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = Φ 1 ‖ContinuousLinearMap.id ℝ ℝ‖ := ⟨_, rfl⟩
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = 1 / (|K| + 1) := ⟨_, rfl⟩
  have ht : 0 < t := by rw [htdef]; positivity
  have htne : t ≠ 0 := ht.ne'
  have hinj : Function.Injective (ContinuousLinearMap.id ℝ ℝ) := fun a b h => by
    simpa using h
  have hest : ∀ u : ℝ, ‖u‖ ≤ 1 * (‖ContinuousLinearMap.id ℝ ℝ u‖ +
      ‖(t • ContinuousLinearMap.id ℝ ℝ) u‖) := by
    intro u
    rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, one_mul]
    linarith [norm_nonneg (t • u)]
  have hker : LinearMap.ker ((t • ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro u hu0
    have hu : (t • ContinuousLinearMap.id ℝ ℝ) u = 0 := hu0
    rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply] at hu
    exact (smul_eq_zero.1 hu).resolve_left htne
  have h := hΦ ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ) (t • ContinuousLinearMap.id ℝ ℝ) 1
    zero_le_one idCompact hinj hest hker 1
  rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one,
    norm_one, Real.norm_eq_abs, abs_of_pos ht, ← hKdef] at h
  have hlt : K * t < 1 := by
    rw [htdef, mul_one_div, div_lt_one (by positivity : (0 : ℝ) < |K| + 1)]
    linarith [le_abs_self K]
  linarith

end OMA.Pf_mo_244952_c2

theorem OMA.solution : type_of% @OMA.S_mo_244952_c2.main := by
  refine ⟨?_, ?_, OMA.Pf_mo_244952_c2.part3⟩
  · intro X Y Z _ _ _ _ _ _ _ ι L C hι hest W hW hWL
    exact OMA.Pf_mo_244952_c2.part1 X Y Z ι L C hι hest W hW hWL
  · intro X Y Z _ _ _ _ _ _ ι L C hC hest W
    exact OMA.Pf_mo_244952_c2.part2 X Y Z ι L C hC hest W
