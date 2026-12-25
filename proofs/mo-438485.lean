import OMAStatements.S_mo_438485
open OMA.S_mo_438485 Filter Topology Projectivization
open scoped ContDiff

-- A height function G is constant on rays (the coordinates may be rescaled), hence equal to G 0
-- on all norm vectors by continuity, so (1, ..., 1) is a critical point: no function is height-like.
theorem N {n : ℕ} (h : CP n → ℝ) : ¬ HeightLike h := by
  rintro ⟨G, d, c, e⟩
  have k (z : Fin (n+1) → ℂ) (l : z ≠ 0) : G (fun j => ‖z j‖) = G 0 := by
    have : (fun t : ℂ => G fun j => ‖t * z j‖) = fun _ => G fun j => ‖z j‖ :=
      Continuous.ext_on (dense_compl_singleton 0) (d.continuous.comp (by fun_prop)) continuous_const fun t m =>
        (e _ (smul_ne_zero m l)).symm.trans (.trans (congrArg h ((mk_eq_mk_iff' ..).2 ⟨t, rfl⟩)) (e z l))
    simpa [Pi.zero_def] using (congrFun this 0).symm
  have : G =ᶠ[𝓝 1] fun _ => G 0 := by
    filter_upwards [eventually_all.2 fun i => (continuous_apply i).continuousAt.eventually (lt_mem_nhds (one_pos : (0:ℝ) < 1))] with y l
    convert k (fun j => y j) fun h => (l 0).ne' (by simpa using congrFun h 0)
    simp [abs_of_pos (l _)]
  simpa using (c 1).1 (by simp [this.fderiv_eq])

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- The expression of the height of the sphere in both charts, up to the sign a.
noncomputable def g (a : ℝ) (x : E) := a * (2 * (1 + ‖x‖^2)⁻¹ - 1)

theorem D (a : ℝ) : fderiv ℝ (g a) = fun x : E => (-4 * a * ((1 + ‖x‖^2)⁻¹)^2) • innerSL ℝ x :=
  funext fun x => ((((((hasDerivAt_inv (by positivity : 1 + ‖x‖^2 ≠ 0)).comp_hasFDerivAt x ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1)).const_mul 2).sub_const 1).const_mul a).congr_fderiv (by ext; simp; ring)).fderiv

theorem Z : ContDiff ℝ ∞ (fun x : E => (1 + ‖x‖^2)⁻¹) :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).inv fun x => by positivity

noncomputable def f : CP 1 → ℝ :=
  Projectivization.lift (fun z => (‖z.1 0‖^2 - ‖z.1 1‖^2) / (‖z.1 0‖^2 + ‖z.1 1‖^2)) (by
    rintro ⟨a, h⟩ b t rfl
    have : t ≠ 0 := by rintro rfl; simp at h
    simp [mul_pow]
    field_simp)

theorem F (i : Fin 2) : f ∘ affinePoint i = g ((-1)^i.1) := by
  ext x
  have : 1 + ‖x‖^2 ≠ 0 := by positivity
  rw [g, EuclideanSpace.norm_sq_eq] at *
  have q (k : {j // j ≠ i}) : ¬ k.1 = i := k.2
  have := Fintype.sum_eq_add_sum_subtype_ne (fun j => ‖if h : j = i then 1 else x.ofLp ⟨j, h⟩‖^2) i
  simp [q] at this
  fin_cases i <;> simp [f, affinePoint] at * <;> rw [← this] at * <;> field_simp <;> ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_438485.main) := by
  intro h
  let _ (i : Fin 2) := InnerProductSpace.rclikeToReal ℂ (Affine i)
  have c (i : Fin 2) (x : Affine i) : fderiv ℝ (f ∘ affinePoint i) x = 0 ↔ x = 0 := by
    have : 1 + ‖x‖^2 ≠ 0 := by positivity
    rw [F, D]
    simp [this, ← innerSL_inj (𝕜 := ℝ) (y := (0 : Affine i))]
  have ⟨_, _, h⟩ := h 1 f (fun i => ⟨by rw [F]; exact contDiff_const.mul ((contDiff_const.mul Z).sub contDiff_const), fun x h => by
    rw [(c i x).1 h, F, D, HasFDerivAt.fderiv ((((Z.differentiable (by simp) 0).fun_pow 2).const_mul (-4*_)).hasFDerivAt.fun_smul (innerSL ℝ : Affine i →L[ℝ] Affine i →L[ℝ] ℝ).hasFDerivAt)]
    exact fun v w h => by simp at h; exact (innerSL_inj (𝕜 := ℝ)).1 h⟩) (by
      have : criticalPoints f = Set.range fun i : Fin 2 => affinePoint i 0 := by
        ext
        simp [criticalPoints, c]
      rw [this, Nat.card_range_of_injective, Nat.card_fin]
      intro i j h
      have := congrArg f h
      have k i : f (affinePoint i 0) = _ := congrFun (F i) 0
      fin_cases i <;> fin_cases j <;> first | rfl | norm_num [k, g] at this)
  exact N _ h
