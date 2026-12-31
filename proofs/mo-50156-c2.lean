import OMAStatements.S_mo_50156_c2

open OMA.S_mo_50156_c2 Submodule Module
open scoped ENNReal Matrix
noncomputable section

private abbrev V := Vec 4

private def A : Mat 4 :=
  !![1,1,1,4; 1,-1,-1,4; -1,1,-1,4; -1,-1,1,4]

private def B : Mat 4 :=
  !![4,4,4,1; 4,-4,-4,1; -4,4,-4,1; -4,-4,4,1]

private def mass (x : V) := |x 0| + |x 1| + |x 2| + |x 3|

private lemma lp_one (x : V) : OMA.S_mo_50156_c2.lp 1 x = mass x := by
  simp [OMA.S_mo_50156_c2.lp, mass, Fin.sum_univ_succ, add_assoc]

private lemma mass_pos (x : V) (hx : x ≠ 0) : 0 < mass x := by
  rw [← lp_one, OMA.S_mo_50156_c2.lp]
  simp only [ENNReal.one_ne_top, ↓reduceIte, ENNReal.toReal_one, Real.rpow_one, div_one]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun j _ => abs_nonneg _) ⟨i, Finset.mem_univ _, abs_pos.mpr hi⟩


private def total : V →ₗ[ℝ] ℝ where
  toFun x := x 0 + x 1 + x 2 + x 3
  map_add' x y := by simp; ring
  map_smul' c x := by simp; ring

private lemma dim_ker (f : V →ₗ[ℝ] ℝ) (h : Function.Surjective f) :
    finrank ℝ (LinearMap.ker f) = 3 := by
  have d := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr h] at d
  simp [V, Vec] at d
  change 1 + finrank ℝ (LinearMap.ker f) = 4 at d
  omega

private lemma small (x : V) (hx : total x = 0) :
    mass (Aᵀ.mulVec x) ≤ 2 * mass x := by
  change x 0 + x 1 + x 2 + x 3 = 0 at hx
  simp [mass, A, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have h : 4*x 0 + (4*x 1 + (4*x 2 + 4*x 3)) = 0 := by linarith
  rw [h, abs_zero]
  have h0 := le_abs_self (x 0)
  have h1 := le_abs_self (x 1)
  have h2 := le_abs_self (x 2)
  have h3 := le_abs_self (x 3)
  have g0 := neg_le_abs (x 0)
  have g1 := neg_le_abs (x 1)
  have g2 := neg_le_abs (x 2)
  have g3 := neg_le_abs (x 3)
  generalize |x 0| = a at *
  generalize |x 1| = b at *
  generalize |x 2| = c at *
  generalize |x 3| = d at *
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

private lemma invAB (x : V) : A.mulVec (Bᵀ.mulVec x) = (16 : ℝ) • x := by
  ext i
  fin_cases i <;> simp [A, B, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

private lemma invBA (x : V) : Aᵀ.mulVec (B.mulVec x) = (16 : ℝ) • x := by
  ext i
  fin_cases i <;> simp [A, B, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

private lemma vertex (a b c t : ℝ) (ha : |a| = 1) (hb : |b| = 1) (hc : |c| = 1)
    (ht : 0 ≤ t) (i : Fin 4) (hi : (A.mulVec ![a,b,c,t]) i = 3 + 4*t) :
    ![a,b,c,t] ≠ (0 : V) ∧ 3 * ‖(![a,b,c,t] : V)‖ ≤ ‖A.mulVec ![a,b,c,t]‖ := by
  constructor
  · intro h
    have := congrFun h 0
    simp at this
    simp [this] at ha
  have h : ‖(![a,b,c,t] : V)‖ ≤ 1 + t := by
    apply (pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ 1 + t)).mpr
    intro j
    fin_cases j <;> simp [Real.norm_eq_abs, ha, hb, hc, abs_of_nonneg ht, ht]
  have g := norm_le_pi_norm (A.mulVec ![a,b,c,t]) i
  rw [hi, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at g
  linarith

/- 若 F 不含第四坐标轴，则前三个坐标唯一决定第四个坐标。
   正四面体的四个顶点之和为零，故至少一个顶点提升后的第四坐标非负。
   A 的对应行在这个向量上的值为 3 + 4t。 -/
private lemma large (F : Submodule ℝ V) (d : finrank ℝ F = 3) :
    ∃ x ∈ F, x ≠ 0 ∧ 3 * ‖x‖ ≤ ‖A.mulVec x‖ := by
  let e : V := ![0,0,0,1]
  by_cases he : e ∈ F
  · refine ⟨e, he, ?_, ?_⟩
    · intro h
      have := congrFun h 3
      exact one_ne_zero (show (1 : ℝ) = 0 from this)
    have h : ‖e‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro j
      fin_cases j <;> norm_num [e]
    have g := norm_le_pi_norm (A.mulVec e) 0
    have eq : (A.mulVec e) 0 = 4 := by norm_num [A, e, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    rw [eq, Real.norm_eq_abs, abs_of_pos (by norm_num)] at g
    linarith
  have ht : F ⊔ ℝ ∙ e = ⊤ := by
    apply eq_top_of_finrank_eq
    have h := finrank_sup_add_finrank_inf_eq F (ℝ ∙ e)
    rw [(disjoint_span_singleton_of_notMem he).eq_bot, finrank_bot, add_zero, d,
      finrank_span_singleton (show e ≠ 0 from fun h => he (h ▸ F.zero_mem))] at h
    rw [h]
    simp [V, Vec]
  have lift (a b c : ℝ) : ∃ t : ℝ, (![a,b,c,t] : V) ∈ F := by
    have m : (![a,b,c,0] : V) ∈ F ⊔ ℝ ∙ e := by rw [ht]; exact mem_top
    obtain ⟨u, hu, v, hv, huv⟩ := mem_sup.mp m
    obtain ⟨t, rfl⟩ := mem_span_singleton.mp hv
    refine ⟨-t, ?_⟩
    rw [show (![a,b,c,-t] : V) = u from by
      rw [eq_sub_of_add_eq huv]
      ext j
      fin_cases j <;> simp [e]]
    exact hu
  obtain ⟨r, hr⟩ := lift 1 1 1
  obtain ⟨s, hs⟩ := lift 1 (-1) (-1)
  obtain ⟨t, ht'⟩ := lift (-1) 1 (-1)
  by_cases h : 0 ≤ r
  · exact ⟨_, hr, vertex 1 1 1 r (by norm_num) (by norm_num) (by norm_num) h 0
      (by rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]; change 1*1+1*1+1*1+4*r = _; ring)⟩
  by_cases g : 0 ≤ s
  · exact ⟨_, hs, vertex 1 (-1) (-1) s (by norm_num) (by norm_num) (by norm_num) g 1
      (by rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]; change 1*1+(-1)*(-1)+(-1)*(-1)+4*s = _; ring)⟩
  by_cases f : 0 ≤ t
  · exact ⟨_, ht', vertex (-1) 1 (-1) t (by norm_num) (by norm_num) (by norm_num) f 2
      (by rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]; change (-1)*(-1)+1*1+(-1)*(-1)+4*t = _; ring)⟩
  have hu : (![-1,-1,1,-(r+s+t)] : V) ∈ F := by
    convert F.neg_mem (F.add_mem (F.add_mem hr hs) ht') using 1
    ext j
    fin_cases j <;> norm_num
  exact ⟨_, hu, vertex (-1) (-1) 1 _ (by norm_num) (by norm_num) (by norm_num) (by linarith) 3
    (by rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]; change (-1)*(-1)+(-1)*(-1)+1*1+4*(-(r+s+t)) = _; ring)⟩

private lemma first : failsTranspose (@minMax) := by
  refine ⟨4, 2, ∞, 1, A, by decide, by decide, le_top, le_rfl, by simp, ?_⟩
  apply ne_of_gt
  calc
    minMax 1 Aᵀ 2 ≤ ENNReal.ofReal 2 := by
      refine iInf_le_of_le (LinearMap.ker total) (iInf_le_of_le
        (dim_ker total (fun r => ⟨![r,0,0,0], by simp [total]⟩)) ?_)
      refine iSup_le fun x => iSup_le fun hx => iSup_le fun hn => ?_
      unfold ratio
      rw [lp_one, lp_one]
      exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (mass_pos x hn)).mpr (small x hx))
    _ < ENNReal.ofReal 3 := by exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    _ ≤ minMax ∞ A 2 := by
      refine le_iInf fun F => le_iInf fun d => ?_
      obtain ⟨x, hx, hn, h⟩ := large F d
      refine le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le hn ?_))
      simp only [ratio, OMA.S_mo_50156_c2.lp, ↓reduceIte]
      exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ (norm_pos_iff.mpr hn)).mpr h)

/- A Bᵀ = Aᵀ B = 16 I。将三维子空间经 Bᵀ 映射后应用 large，
   再在第四坐标为零的超平面上对 B 的像应用 small。 -/
private lemma second : failsTranspose (@maxMin) := by
  refine ⟨4, 3, 1, ∞, B, by decide, by decide, le_rfl, le_top, by simp, ?_⟩
  apply ne_of_gt
  calc
    maxMin ∞ Bᵀ 3 ≤ ENNReal.ofReal 6 := by
      refine iSup_le fun F => iSup_le fun d => ?_
      let L := Bᵀ.mulVecLin
      have inj : Function.Injective L := by
        intro x y h
        change Bᵀ.mulVec x = Bᵀ.mulVec y at h
        have hh := congrArg A.mulVec h
        rw [invAB, invAB] at hh
        exact smul_right_injective V (by norm_num : (16 : ℝ) ≠ 0) hh
      have dm : finrank ℝ (F.map L) = 3 :=
        (Submodule.equivMapOfInjective L inj F).finrank_eq.symm.trans d
      obtain ⟨y, hy, hn, h⟩ := large (F.map L) dm
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
      have nx : x ≠ 0 := fun he => hn (by rw [he, map_zero])
      refine iInf_le_of_le x (iInf_le_of_le hx (iInf_le_of_le nx ?_))
      change 3 * ‖Bᵀ.mulVec x‖ ≤ ‖A.mulVec (Bᵀ.mulVec x)‖ at h
      rw [invAB, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)] at h
      simp only [ratio, OMA.S_mo_50156_c2.lp, ↓reduceIte]
      apply ENNReal.ofReal_le_ofReal
      apply (div_le_iff₀ (norm_pos_iff.mpr nx)).mpr
      linarith [norm_nonneg x]
    _ < ENNReal.ofReal 8 := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    _ ≤ maxMin 1 B 3 := by
      let f : V →ₗ[ℝ] ℝ := LinearMap.proj 3
      have surj : Function.Surjective f := fun r => ⟨![0,0,0,r], rfl⟩
      refine le_iSup_of_le (LinearMap.ker f) (le_iSup_of_le (dim_ker f surj) ?_)
      refine le_iInf fun x => le_iInf fun hx => le_iInf fun hn => ?_
      change x 3 = 0 at hx
      have h := small (B.mulVec x) (by
        simp [total, B, dotProduct, Fin.sum_univ_succ, hx]
        ring)
      rw [invBA] at h
      have scale : mass ((16 : ℝ) • x) = 16 * mass x := by
        simp [mass, abs_mul]
        ring
      rw [scale] at h
      unfold ratio
      rw [lp_one, lp_one]
      apply ENNReal.ofReal_le_ofReal
      apply (le_div_iff₀ (mass_pos x hn)).mpr
      linarith

theorem OMA.solution : type_of% @OMA.S_mo_50156_c2.main := ⟨first, second⟩

end
