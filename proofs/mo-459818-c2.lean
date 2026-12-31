import OMAStatements.S_mo_459818_c2

open OMA.S_mo_459818_c2 Matrix Filter Topology
open scoped Matrix.Norms.Elementwise ContDiff

namespace MO459818

noncomputable section

variable {n : ℕ} {g : E n → Mat n}

private def act : Mat n →L[ℝ] E n →L[ℝ] E n :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (Matrix.toLin').toLinearMap)

private def dual : E n →L[ℝ] E n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (dotProductBilin ℝ ℝ))

private def frame (A : Mat n) (hA : A.PosDef) : E n ≃L[ℝ] E n :=
  ContinuousLinearEquiv.equivOfInverse (act A) (act A⁻¹)
    (by
      intro v
      change A⁻¹ *ᵥ (A *ᵥ v) = v
      rw [mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hA.isUnit),
        one_mulVec])
    (by
      intro v
      change A *ᵥ (A⁻¹ *ᵥ v) = v
      rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hA.isUnit),
        one_mulVec])

private lemma basis_sum (v : E n) :
    ∑ i, v i • (Pi.single i 1 : E n) = v := by
  funext i
  simp [Finset.sum_apply, Pi.single_apply]

private lemma agree_on_basis {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A B : E n →L[ℝ] F) (h : ∀ i, A (Pi.single i 1) = B (Pi.single i 1)) :
    ∀ v, A v = B v := by
  intro v
  rw [← basis_sum v, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, h]

/- 分量展开只用于识别一个双线性映射的对称性。 -/
private lemma in_coordinates :
    Compatibility g ↔ ∀ x a b,
      fderiv ℝ g x (g x *ᵥ a) *ᵥ b = fderiv ℝ g x (g x *ᵥ b) *ᵥ a := by
  let D (x : E n) := (act.comp (fderiv ℝ g x)).comp (act (g x))
  have entry (x : E n) (i j k : Fin n) :
      D x (Pi.single i 1) (Pi.single k 1) j =
        ∑ s, g x s i * (fderiv ℝ g x (Pi.single s 1)) j k := by
    change (fderiv ℝ g x (g x *ᵥ Pi.single i 1) *ᵥ Pi.single k 1) j = _
    rw [mulVec_single_one, mulVec_single_one, col_apply, ← basis_sum ((g x).col i), map_sum]
    simp only [Matrix.sum_apply, map_smul, Matrix.smul_apply, smul_eq_mul, col_apply]
  constructor
  · intro h x a b
    change D x a b = D x b a
    refine congrArg (fun L : E n →L[ℝ] E n => L b)
      (agree_on_basis (D x) (D x).flip ?_ a)
    intro i
    apply ContinuousLinearMap.ext
    refine agree_on_basis (D x (Pi.single i 1)) ((D x).flip (Pi.single i 1)) ?_
    intro k
    funext j
    change D x (Pi.single i 1) (Pi.single k 1) j = D x (Pi.single k 1) (Pi.single i 1) j
    rw [entry, entry]
    simpa only [Finset.sum_sub_distrib, sub_eq_zero] using h x i j k
  · intro h x i j k
    rw [Finset.sum_sub_distrib, sub_eq_zero, ← entry, ← entry]
    exact congrFun (h x (Pi.single i 1) (Pi.single k 1)) j

private def invField (g : E n → Mat n) (x : E n) : E n →L[ℝ] E n := act (g x)⁻¹

private lemma smooth_inverse (hg : ContDiff ℝ ∞ g) (hp : ∀ x, (g x).PosDef) :
    ContDiff ℝ ∞ (invField g) := by
  have heq : invField g = ContinuousLinearMap.inverse ∘ (act ∘ g) := by
    funext x
    exact (ContinuousLinearMap.inverse_equiv (frame (g x) (hp x))).symm
  rw [heq]
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have hinv : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse ((act ∘ g) x) :=
    contDiffAt_map_inverse (frame (g x) (hp x))
  exact hinv.comp x (act.contDiff.comp hg).contDiffAt

/- 对 B(y) (g(y) b) = b 求导，其中 B = g⁻¹，再利用两列方向之间的对称性。 -/
private lemma closed_inverse (hg : ContDiff ℝ ∞ g) (hp : ∀ x, (g x).PosDef)
    (hc : Compatibility g) (x u v : E n) :
    fderiv ℝ (invField g) x u v = fderiv ℝ (invField g) x v u := by
  have hB := (contDiff_infty_iff_fderiv.mp (smooth_inverse hg hp)).1 x
  have hA := act.hasFDerivAt.comp x ((contDiff_infty_iff_fderiv.mp hg).1 x).hasFDerivAt
  have product (a b : E n) :
      invField g x (fderiv ℝ g x a *ᵥ b) + fderiv ℝ (invField g) x a (g x *ᵥ b) = 0 := by
    have hcol := (ContinuousLinearMap.apply ℝ (E n) b).hasFDerivAt.comp x hA
    have hd := hB.hasFDerivAt.clm_apply hcol
    have hz := hd.unique ((hasFDerivAt_const (𝕜 := ℝ) b x).congr_of_eventuallyEq
      (Eventually.of_forall fun y => (frame (g y) (hp y)).symm_apply_apply b))
    exact DFunLike.congr_fun hz a
  obtain ⟨a, rfl⟩ := (frame (g x) (hp x)).surjective u
  obtain ⟨b, rfl⟩ := (frame (g x) (hp x)).surjective v
  have hab := product (g x *ᵥ a) b
  rw [in_coordinates.mp hc x a b] at hab
  exact add_left_cancel (hab.trans (product (g x *ᵥ b) a).symm)

/- 在整个实向量空间上积分闭 1-形式。第一次取向量值，第二次取实值。 -/
private lemma primitive {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (form : E n → E n →L[ℝ] F) (hw : ContDiff ℝ ∞ form)
    (hs : ∀ x u v, fderiv ℝ form x u v = fderiv ℝ form x v u) :
    ∃ f : E n → F, ContDiff ℝ ∞ f ∧ ∀ x, HasFDerivAt f (form x) x := by
  obtain ⟨f, h⟩ := (convex_univ : Convex ℝ (Set.univ : Set (E n))).exists_forall_hasFDerivAt_of_fderiv_symmetric
    isOpen_univ (contDiff_infty_iff_fderiv.mp hw).1.differentiableOn (fun x _ => hs x)
  have hf (x : E n) := h x (Set.mem_univ x)
  refine ⟨f, contDiff_infty_iff_fderiv.mpr ⟨fun x => (hf x).differentiableAt, ?_⟩, hf⟩
  rwa [show fderiv ℝ f = form from funext fun x => (hf x).fderiv]

private lemma closed_dual (hp : ∀ x, (g x).PosDef) {H : E n → E n}
    (hH : ∀ x, HasFDerivAt H (invField g x) x) (x u v : E n) :
    fderiv ℝ (dual ∘ H) x u v = fderiv ℝ (dual ∘ H) x v u := by
  rw [(dual.hasFDerivAt.comp x (hH x)).fderiv]
  change ((g x)⁻¹ *ᵥ u) ⬝ᵥ v = ((g x)⁻¹ *ᵥ v) ⬝ᵥ u
  have ht : ((g x)⁻¹)ᵀ = (g x)⁻¹ := isHermitian_iff_isSymm.mp (hp x).inv.isHermitian
  rw [dotProduct_comm, dotProduct_comm _ u]
  simpa only [ht] using dotProduct_transpose_mulVec (g x)⁻¹ v u

/- 沿过两点的直线，势函数的二阶导数就是逆矩阵的正定二次型。 -/
private lemma strict_potential (hp : ∀ x, (g x).PosDef) {H : E n → E n} {φ : E n → ℝ}
    (hH : ∀ x, HasFDerivAt H (invField g x) x)
    (hφ : ∀ x, HasFDerivAt φ ((dual ∘ H) x) x) :
    StrictConvexOn ℝ Set.univ φ := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hxy a b ha hb hab
  let d := y - x
  have hd : d ≠ 0 := sub_ne_zero.mpr hxy.symm
  let line : ℝ → E n := fun t => x + t • d
  have dl (t : ℝ) : HasDerivAt line d t := by
    simpa only [one_smul] using (((hasDerivAt_id' t).smul_const d).const_add x)
  have df (t : ℝ) := (hφ (line t)).comp_hasDerivAt t (dl t)
  have dfun : deriv (φ ∘ line) = ((ContinuousLinearMap.apply ℝ ℝ d) ∘ dual ∘ H) ∘ line :=
    funext fun t => (df t).deriv
  have hconv : StrictConvexOn ℝ Set.univ (φ ∘ line) := by
    apply strictConvexOn_univ_of_deriv2_pos (continuous_iff_continuousAt.mpr fun t =>
      (df t).continuousAt)
    intro t
    have der := ((ContinuousLinearMap.apply ℝ ℝ d).hasFDerivAt.comp (line t)
      (dual.hasFDerivAt.comp (line t) (hH (line t)))).comp_hasDerivAt t (dl t)
    change 0 < deriv (deriv (φ ∘ line)) t
    rw [dfun, der.deriv]
    change 0 < ((g (line t))⁻¹ *ᵥ d) ⬝ᵥ d
    rw [dotProduct_comm]
    simpa only [star_trivial] using (hp (line t)).inv.dotProduct_mulVec_pos hd
  have hi := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ 1) zero_ne_one ha hb hab
  have hline : line b = a • x + b • y := by
    dsimp [line, d]
    rw [show a = 1 - b by linarith]
    module
  have hl0 : line 0 = x := by simp [line]
  have hl1 : line 1 = y := by simp [line, d]
  simpa only [mul_zero, smul_eq_mul, mul_one, zero_add, Function.comp_apply,
    hline, hl0, hl1] using hi

private lemma build_potential (hg : ContDiff ℝ ∞ g) (hp : ∀ x, (g x).PosDef)
    (hc : Compatibility g) : InverseHessian g := by
  obtain ⟨H, hH, DH⟩ := primitive (invField g) (smooth_inverse hg hp) (closed_inverse hg hp hc)
  obtain ⟨φ, hφ, Dφ⟩ := primitive (dual ∘ H) (dual.contDiff.comp hH) (closed_dual hp DH)
  exact ⟨φ, H, hφ, strict_potential hp DH Dφ, hH,
    fun x v => DFunLike.congr_fun (Dφ x).fderiv v,
    fun x v => DFunLike.congr_fun (DH x).fderiv v⟩

/- 在 p 附近局部反演 H，取 F(y) = H⁻¹(H(p) + M y)。
   只需反演 H 的导数，因此 M 可以是任意常矩阵。 -/
private lemma solve_local (hp : ∀ x, (g x).PosDef) (h : InverseHessian g) :
    LocallySolvable g := by
  obtain ⟨_, H, _, _, hH, _, hJ⟩ := h
  intro p M
  have DH (x : E n) :
      HasFDerivAt H ((frame (g x) (hp x)).symm : E n →L[ℝ] E n) x := by
    have he : fderiv ℝ H x = ((frame (g x) (hp x)).symm : E n →L[ℝ] E n) :=
      ContinuousLinearMap.ext (hJ x)
    rw [← he]
    exact ((contDiff_infty_iff_fderiv.mp hH).1 x).hasFDerivAt
  have hH0 : ContDiffAt ℝ ∞ H p := hH.contDiffAt
  let e := hH0.toOpenPartialHomeomorph H (DH p) (by simp)
  have hsrc : p ∈ e.source := hH0.mem_toOpenPartialHomeomorph_source (DH p) (by simp)
  let T : E n → E n := fun y => H p + act M y
  have hT : ContDiff ℝ ∞ T := contDiff_const.add (act M).contDiff
  have hT0 : T 0 = e p := by
    change H p + act M 0 = H p
    rw [map_zero, add_zero]
  refine ⟨T ⁻¹' e.target, e.symm ∘ T, e.open_target.preimage hT.continuous, ?_, ?_, ?_, ?_⟩
  · show T 0 ∈ e.target
    rw [hT0]
    exact e.map_source hsrc
  · rw [Function.comp_apply, hT0, e.left_inv hsrc]
  · intro y hy
    have hsym : ContDiffAt ℝ ∞ e.symm (T y) :=
      e.contDiffAt_symm hy (DH (e.symm (T y))) hH.contDiffAt
    exact (hsym.comp y hT.contDiffAt).contDiffWithinAt
  · intro y hy v
    have dt : HasFDerivAt T (act M) y := (act M).hasFDerivAt.const_add (H p)
    have de := e.hasFDerivAt_symm (a := T y) hy (DH (e.symm (T y)))
    exact DFunLike.congr_fun (de.comp y dt).fderiv v

/- 必要性只需取 M = I。方程在邻域内成立，故可对等式两边再求一次导数。 -/
private lemma necessary (hg : ContDiff ℝ ∞ g) (h : LocallySolvable g) :
    Compatibility g := by
  apply in_coordinates.mpr
  intro p a b
  obtain ⟨U, F, ho, h0, hp, hF, hJ⟩ := h p 1
  have hf := hF.contDiffAt (ho.mem_nhds h0)
  have eqn : fderiv ℝ F =ᶠ[𝓝 0] act ∘ (g ∘ F) := by
    filter_upwards [ho.mem_nhds h0] with y hy
    apply ContinuousLinearMap.ext
    intro v
    rw [hJ y hy, one_mulVec]
    rfl
  have dF : HasFDerivAt F (act (g (F 0))) 0 := by
    rw [show act (g (F 0)) = fderiv ℝ F 0 from eqn.eq_of_nhds.symm]
    exact (hf.differentiableAt (by simp)).hasFDerivAt
  have dG := ((contDiff_infty_iff_fderiv.mp hg).1 (F 0)).hasFDerivAt.comp 0 dF
  have dJ := (act.hasFDerivAt.comp 0 dG).congr_of_eventuallyEq eqn
  have hs := hf.isSymmSndFDerivAt (by
    simp
    exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2) a b
  rw [dJ.fderiv] at hs
  rw [← hp]
  exact hs

end

end MO459818

theorem OMA.solution : type_of% @OMA.S_mo_459818_c2.main := by
  intro n g hg hp
  have forward := MO459818.build_potential hg hp
  have localSol := MO459818.solve_local hp
  have back := MO459818.necessary hg
  exact ⟨⟨forward, back ∘ localSol⟩, ⟨localSol ∘ forward, back⟩⟩
