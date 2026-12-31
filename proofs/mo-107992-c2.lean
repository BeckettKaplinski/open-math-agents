import OMAStatements.S_mo_107992_c2

theorem OMA.solution : type_of% @OMA.S_mo_107992_c2.main := by
  intro n m x c j₁ _hvertex hmax δ ε hδ hε candidates
  -- 逐对比较对任意原最优点都成立，因此也适用于原题指定的最优顶点。
  have hj₁ : j₁ ∈ candidates := by
    intro i
    rw [inner_sub_right]
    exact (sub_nonpos.mpr (hmax i)).trans_lt (by positivity)
  obtain ⟨k, hk, hfar⟩ := Set.exists_max_image candidates (fun j => ‖x j₁ - x j‖)
    (Set.toFinite _) ⟨j₁, hj₁⟩
  refine ⟨‖x j₁ - x k‖, ⟨⟨k, hk, rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨j, hj, rfl⟩
    exact hfar j hj
  intro d y j₂ hcd hxy hopt
  have hd : ‖d‖ < ‖c‖ + δ := by
    have h := norm_sub_norm_le d c
    rw [norm_sub_rev] at h
    linarith only [h, hcd]
  have shift (u v : EuclideanSpace ℝ (Fin n)) (huv : ‖u - v‖ < ε) :
      inner ℝ d (u - v) < (‖c‖ + δ) * ε := by
    calc
      _ ≤ ‖d‖ * ‖u - v‖ := real_inner_le_norm _ _
      _ ≤ ‖d‖ * ε := mul_le_mul_of_nonneg_left huv.le (norm_nonneg d)
      _ < _ := mul_lt_mul_of_pos_right hd hε
  have hj₂ : j₂ ∈ candidates := by
    intro i
    -- 目标变化贡献一项，两个端点的移动各贡献一项。
    have hc : inner ℝ (c - d) (x i - x j₂) ≤ δ * ‖x i - x j₂‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hcd.le (norm_nonneg _))
    have hi := shift (x i) (y i) (hxy i)
    have hj := shift (y j₂) (x j₂) (by rw [norm_sub_rev]; exact hxy j₂)
    rw [inner_sub_left, inner_sub_right, inner_sub_right] at hc
    rw [inner_sub_right] at hi hj ⊢
    linarith only [hc, hi, hj, hopt i]
  refine ⟨hj₂, ?_⟩
  calc
    ‖x j₁ - y j₂‖ = ‖(x j₁ - x j₂) + (x j₂ - y j₂)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖x j₁ - x j₂‖ + ‖x j₂ - y j₂‖ := norm_add_le _ _
    _ < _ := add_lt_add_of_le_of_lt (hfar j₂ hj₂) (hxy j₂)
