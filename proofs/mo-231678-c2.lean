import OMAStatements.S_mo_231678_c2

-- Credit: @scottypotty62-sketch
-- Source: https://mathoverflow.net/questions/231678
-- AI-assisted alternative proof. We treat both coordinate orders in the corrected statement.

open Matrix OMA.S_mo_231678_c2
open scoped Kronecker ComplexOrder ENNReal NNReal Matrix.Norms.Operator ComplexInnerProductSpace
namespace Stoch

variable {N m : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma rad {D : Matrix ι ι ℂ} {v : ι → ℂ} {z : ℂ} (hv : v ≠ 0)
    (h : D *ᵥ v = z • v) : (‖z‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ D := by
  have hs : z ∈ spectrum ℂ D := by
    rw [← spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
    exact Module.End.hasEigenvalue_of_hasEigenvector (x := v)
      ⟨Module.End.mem_eigenspace_iff.mpr h, hv⟩
  exact le_iSup₂ (f := fun z (_ : z ∈ spectrum ℂ D) => (‖z‖₊ : ℝ≥0∞)) z hs

variable (e : (Fin N × Fin m) ⊕ Fin N ≃ Fin N × Fin (m+1))
  (G : Matrix (Fin N) (Fin N) ℝ) (R : Fin N → Matrix (Fin (m+1)) (Fin (m+1)) ℂ)
  (μ : ℝ) (x : Fin N × Fin (m+1) → ℂ)

lemma mix (k : Fin N) (j : Fin m) :
    (reindex e e (matA m G) *ᵥ x) (e (.inl (k,j))) =
    ∑ l, (G k l : ℂ) * x (e (.inl (l,j))) := by
  unfold mulVec dotProduct
  rw [← e.sum_comp]
  simp [reindex, matA, Fintype.sum_sum_type, Fintype.sum_prod_type, one_apply,
    mul_ite, ite_mul]

lemma keep (k : Fin N) :
    (reindex e e (matA m G) *ᵥ x) (e (.inr k)) = x (e (.inr k)) := by
  unfold mulVec dotProduct
  rw [← e.sum_comp]
  simp [reindex, matA, Fintype.sum_sum_type, one_apply, ite_mul]

lemma block (k : Fin N) (i : Fin (m+1)) :
    (matB R μ *ᵥ x) (k,i) =
    ((1 - (μ : ℂ) • R k) *ᵥ (fun j => x (k,j))) i := by
  simp [mulVec, dotProduct, matB, Fintype.sum_prod_type, ite_mul, Finset.sum_ite_irrel]

-- In printed order, positions 0 and m lie in the first B-block but in
-- different rows of the same mixed column. A rank-one perturbation suffices.
lemma printed (hN : 2 ≤ N) (hm : 1 ≤ m) :
    ∃ G : Matrix (Fin N) (Fin N) ℝ, IsRightStochastic G ∧ (∀ k l, 0 < G k l) ∧
      ∃ R : Fin N → Matrix (Fin (m+1)) (Fin (m+1)) ℂ, (∀ k, (R k).PosDef) ∧
        ∀ μ : ℝ, 0 < μ → 1 < spectralRadius ℂ (matC (printedOrder N m) G R μ) := by
  have : NeZero N := ⟨by omega⟩
  have : NeZero m := ⟨by omega⟩
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  let b : Fin N := ⟨1,hN⟩
  have hb : b ≠ 0 := by simp [b, Fin.ext_iff]
  let G : Matrix (Fin N) (Fin N) ℝ := of fun _ l =>
    (if l = 0 then 3/4 else 0) + 1/(4*N)
  have gp : ∀ k l, 0 < G k l := by
    intro k l
    simp only [G, of_apply]
    split <;> positivity
  have gs (k) : ∑ l, G k l = 1 := by
    simp [G, Finset.sum_add_distrib]
    field_simp
    ring
  let v : Fin (m+1) → ℂ := Pi.single 0 2 - Pi.single (Fin.last m) 4
  let R : Fin N → Matrix (Fin (m+1)) (Fin (m+1)) ℂ :=
    fun k => if k = 0 then 1 + vecMulVec v (star v) else 1
  refine ⟨G, ⟨fun k l => (gp k l).le, gs⟩, gp, R, ?_, ?_⟩
  · intro k
    dsimp [R]
    split
    · exact PosDef.one.add_posSemidef (posSemidef_vecMulVec_self_star v)
    · exact PosDef.one
  intro μ hμ
  let E := printedOrder N m
  let w : (Fin N × Fin m) ⊕ Fin N → ℂ :=
    Sum.elim (fun p => if p.2 = 0 then 1 else 0) (fun _ => 0)
  let x := w ∘ E.symm
  have xe (p) : x (E p) = w p := by simp [x]
  have e0 : E (.inl (0,0)) = (0,0) := by
    apply finProdFinEquiv.injective
    simp [E, printedOrder, finProdFinEquiv]
  have eb : E (.inl (b,0)) = (0,Fin.last m) := by
    apply finProdFinEquiv.injective
    simp [E, printedOrder, Fin.ext_iff, finProdFinEquiv, b]
  have x0 : x (0,0) = 1 := by rw [← e0, xe]; rfl
  have xb : x (0,Fin.last m) = 1 := by rw [← eb, xe]; rfl
  -- The perturbation contributes -4 and 8 on the two selected coordinates.
  have y (p) : (matB R μ *ᵥ x) (E p) =
      w p - (μ : ℂ) * (w p - (if p = .inl (0,0) then 4 else 0)
        + (if p = .inl (b,0) then 8 else 0)) := by
    simp only [← xe p, ← E.injective.eq_iff (a := p) (b := .inl (0,0)),
      ← E.injective.eq_iff (a := p) (b := .inl (b,0)), e0, eb]
    generalize E p = q
    rcases q with ⟨k,i⟩
    rw [block, sub_mulVec, one_mulVec, smul_mulVec]
    by_cases hk : k = 0
    · subst k
      have dot : star v ⬝ᵥ (fun j => x (0,j)) = -2 := by
        have sv : star v = v := by
          ext j
          simp [v, Pi.single_apply, apply_ite (star : ℂ → ℂ)]
        rw [sv]
        simp [v, sub_dotProduct, single_dotProduct, x0, xb]
        norm_num
      simp only [R, if_true, add_mulVec, one_mulVec, vecMulVec_mulVec, dot,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, op_smul_eq_mul,
        Prod.mk.injEq, true_and]
      simp only [v, Pi.sub_apply, Pi.single_apply]
      split_ifs <;> ring
    · simp [R, hk]
  have big : 1 < 1 + μ * (2 - 1 / (N:ℝ)) := by
    have h := one_div_le_one_div_of_le (by norm_num) hn
    apply lt_add_of_pos_right
    exact mul_pos hμ (by linarith)
  let z : ℂ := 1 + (μ:ℂ) * (2 - 1 / (N:ℂ))
  have hz : 1 < ‖z‖ := by
    have h : z = ((1 + μ * (2 - 1 / (N:ℝ)) : ℝ) : ℂ) := by push_cast; rfl
    rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    exact big
  have hx : x ≠ 0 := fun h => by simp [h] at x0
  refine lt_of_lt_of_le (b := (‖z‖₊ : ℝ≥0∞)) ?_ (rad hx ?_)
  · exact_mod_cast hz
  rw [matC, ← mulVec_mulVec]
  funext i
  obtain ⟨p,rfl⟩ := E.surjective i
  rw [Pi.smul_apply, xe]
  rcases p with ⟨k,j⟩|k
  · rw [mix E]
    by_cases hj : j = 0
    · subst j
      have gsc : ∑ l, (G k l : ℂ) = 1 := by exact_mod_cast gs k
      simp only [y, w, Sum.elim_inl, if_true, Sum.inl.injEq, Prod.mk.injEq, and_true,
        smul_eq_mul, mul_one, mul_add, mul_sub, mul_ite, mul_zero,
        Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
      simp only [← Finset.sum_mul, gsc]
      simp [z, G, hb]
      ring
    · simp [y, w, hj]
  · rw [keep E, y]
    simp [w]

open WithLp

lemma eigeneq {D : Matrix ι ι ℂ} (hd : D.IsHermitian) (j : ι) :
    (1 - (μ:ℂ) • D) *ᵥ ⇑(hd.eigenvectorBasis j) =
      ((1 - μ * hd.eigenvalues j : ℝ) : ℂ) • ⇑(hd.eigenvectorBasis j) := by
  rw [sub_mulVec, one_mulVec, smul_mulVec, hd.mulVec_eigenvectorBasis,
      RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
  push_cast
  rw [sub_smul, one_smul]
  rfl

-- Parseval applied to the eigenbasis gives strict contraction at each node.
lemma contract {D : Matrix ι ι ℂ} (hd : D.PosDef)
    (hμ : 0 < μ) (hl : ∀ i, μ * hd.isHermitian.eigenvalues i < 2)
    (v : ι → ℂ) (hv : v ≠ 0) :
    ∑ i, ‖((1 - (μ:ℂ) • D) *ᵥ v) i‖^2 < ∑ i, ‖v i‖^2 := by
  let D' := 1 - (μ:ℂ) • D
  let T := D'.toEuclideanLin
  let b := hd.isHermitian.eigenvectorBasis
  let u : EuclideanSpace ℂ ι := toLp 2 v
  have hs : T.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr (by
    unfold D'
    rw [IsHermitian, conjTranspose_sub, conjTranspose_one, conjTranspose_smul,
      hd.isHermitian.eq, Complex.star_def, Complex.conj_ofReal])
  have h (i) : ‖⟪b i, T u⟫‖ = |1 - μ * hd.isHermitian.eigenvalues i| * ‖⟪b i,u⟫‖ := by
    have ht : T (b i) = ((1 - μ * hd.isHermitian.eigenvalues i : ℝ) : ℂ) • b i :=
      congrArg (toLp 2) (eigeneq μ hd.isHermitian i)
    rw [← hs, ht, inner_smul_left, norm_mul, RCLike.norm_conj, Complex.norm_real,
      Real.norm_eq_abs]
  have hlt (i) : |1 - μ * hd.isHermitian.eigenvalues i| < 1 := by
    rw [abs_lt]
    constructor <;> linarith [hl i, mul_pos hμ (hd.eigenvalues_pos i)]
  have hu : u ≠ 0 := fun hu => hv (congrArg ofLp hu)
  have hu' := sq_pos_of_pos (norm_pos_iff.mpr hu)
  rw [← b.sum_sq_norm_inner_right] at hu'
  obtain ⟨j,hj,hp⟩ := (Finset.sum_pos_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hu'
  have hj' : 0 < ‖⟪b j,u⟫‖ := by
    by_contra! hh
    rw [le_antisymm hh (norm_nonneg _)] at hp
    norm_num at hp
  suffices ‖T u‖^2 < ‖u‖^2 by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at this
    exact this
  rw [← b.sum_sq_norm_inner_right, ← b.sum_sq_norm_inner_right]
  apply Finset.sum_lt_sum
  · intro i _
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [h]
    exact mul_le_of_le_one_left (norm_nonneg _) (hlt i).le
  · refine ⟨j,hj,?_⟩
    apply pow_lt_pow_left₀ _ (norm_nonneg _) (by decide)
    rw [h]
    exact mul_lt_of_lt_one_left hj' (hlt j)

lemma bound (k : Fin N) (v : Fin N → EuclideanSpace ℂ (Fin m))
    (hg : IsRightStochastic G) {d : ℝ} (h : ∀ j, ‖v j‖ ≤ d) :
    ‖∑ j, (G k j : ℂ) • v j‖ ≤ d := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j, G k j * d := Finset.sum_le_sum fun j _ => by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hg.1 k j)]
      exact mul_le_mul_of_nonneg_left (h j) (hg.1 k j)
    _ = _ := by rw [← Finset.sum_mul, hg.2, one_mul]

noncomputable def front (k : Fin N) : EuclideanSpace ℂ (Fin m) :=
  toLp 2 fun j => x (k,j.castSucc)

lemma suff [NeZero N] (hg : IsRightStochastic G) (hr : ∀ k, (R k).PosDef)
    (hμ : 0 < μ) (hl : ∀ k i, μ * (hr k).isHermitian.eigenvalues i < 2) :
    spectralRadius ℂ (matC (nodeOrder N m) G R μ) < 1 := by
  suffices ∀ z ∈ spectrum ℂ (matC (nodeOrder N m) G R μ), ‖z‖₊ < 1 by
    simpa using spectrum.spectralRadius_lt_of_forall_lt _ this
  intro z hz
  by_contra! hn
  have h1 : 1 ≤ ‖z‖ := by exact_mod_cast hn
  rw [← spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hz
  obtain ⟨x,hx⟩ := hz.exists_hasEigenvector
  have hx0 := hx.2
  have H := hx.apply_eq_smul
  rw [toLin'_apply, matC, ← mulVec_mulVec] at H
  let y := matB R μ *ᵥ x
  have eq (k) : ∑ l, (G k l : ℂ) • front y l = z • front x k := by
    ext j
    have he := mix (nodeOrder N m) G y k j
    rw [show reindex (nodeOrder N m) (nodeOrder N m) (matA m G) *ᵥ y = _ from H] at he
    simpa [front, nodeOrder] using he.symm
  have ek (k) : y (k,Fin.last m) = z * x (k,Fin.last m) := by
    have he := keep (nodeOrder N m) G y k
    rw [show reindex (nodeOrder N m) (nodeOrder N m) (matA m G) *ᵥ y = _ from H] at he
    exact he.symm
  -- For an eigenvalue of modulus at least one, the last coordinate
  -- cannot shrink. Strict contraction must occur in the first m entries.
  have strict (k) (hk : (fun i => x (k,i)) ≠ 0) : ‖front y k‖ < ‖front x k‖ := by
    have ht : ∑ i, ‖y (k,i)‖^2 < ∑ i, ‖x (k,i)‖^2 := by
      simp only [y, block]
      exact contract μ (hr k) hμ (hl k) _ hk
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, ek, norm_mul] at ht
    have hlast := pow_le_pow_left₀ (norm_nonneg (x (k,Fin.last m)))
      (le_mul_of_one_le_left (norm_nonneg (x (k,Fin.last m))) h1) 2
    apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact lt_of_add_lt_add_right ((add_le_add_right hlast _).trans_lt ht)
  -- Stochastic averaging cannot increase the maximum front norm.
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ (fun k => ‖front y k‖)
    Finset.univ_nonempty
  have upper (i) : ‖front x i‖ ≤ ‖front y k‖ := by
    have hi := bound G i (front y) hg (fun j => hk j (Finset.mem_univ j))
    rw [eq, norm_smul] at hi
    exact (le_mul_of_one_le_left (norm_nonneg _) h1).trans hi
  have xk : (fun i => x (k,i)) = 0 := by
    by_contra h
    exact (upper k).not_gt (strict k h)
  have yk : front y k = 0 := by
    ext j
    simp [front, y, block, xk]
  apply hx0
  funext p
  rcases p with ⟨i,j⟩
  have xi : (fun r => x (i,r)) = 0 := by
    by_contra h
    have h' := (strict i h).trans_le (upper i)
    rw [yk, norm_zero] at h'
    exact (norm_nonneg _).not_gt h'
  exact congrFun xi j

-- Identity mixing tests all block eigenvalues individually.
lemma nec [NeZero N] (hr : ∀ k, (R k).PosDef)
    (H : ∀ G, IsRightStochastic G → spectralRadius ℂ (matC (nodeOrder N m) G R μ) < 1) :
    0 < μ ∧ ∀ k i, μ * (hr k).isHermitian.eigenvalues i < 2 := by
  have high := H 1 ⟨fun k l => by simp [one_apply]; split <;> norm_num,
    fun k => by simp [one_apply]⟩
  have test (k i) : 0 < μ * (hr k).isHermitian.eigenvalues i ∧
      μ * (hr k).isHermitian.eigenvalues i < 2 := by
    let v := (hr k).isHermitian.eigenvectorBasis i
    let x : Fin N × Fin (m+1) → ℂ := fun p => if p.1 = k then v p.2 else 0
    let z := ((1 - μ * (hr k).isHermitian.eigenvalues i : ℝ) : ℂ)
    have hx : x ≠ 0 := by
      intro h
      apply (hr k).isHermitian.eigenvectorBasis.orthonormal.ne_zero i
      ext j
      simpa [x, v] using congrFun h (k,j)
    have hB : matB R μ *ᵥ x = z • x := by
      funext p
      rcases p with ⟨l,j⟩
      rw [block]
      by_cases h : l = k
      · subst l
        simpa [z, x, v] using congrFun (eigeneq μ (hr k).isHermitian i) j
      · simp [x,h,mulVec,dotProduct]
    have hC : matC (nodeOrder N m) 1 R μ *ᵥ x = z • x := by
      rw [matC, ← mulVec_mulVec, hB]
      funext p
      obtain ⟨q,rfl⟩ := (nodeOrder N m).surjective p
      rcases q with ⟨l,j⟩|l
      · rw [mix]
        simp [one_apply, apply_ite Complex.ofReal, ite_mul]
      · exact keep _ _ _ _
    have hh : (‖z‖₊ : ℝ≥0∞) < 1 := (rad hx hC).trans_lt high
    have hh' : ‖z‖ < 1 := by exact_mod_cast hh
    dsimp only [z] at hh'
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt] at hh'
    constructor <;> linarith
  exact ⟨pos_of_mul_pos_left (test 0 0).1 ((hr 0).eigenvalues_pos 0).le, fun k i => (test k i).2⟩

end Stoch

theorem OMA.solution : type_of% @OMA.S_mo_231678_c2.main := by
  refine ⟨fun _ _ hn hm => Stoch.printed hn hm, ?_⟩
  intro N m hn R hr μ
  have : NeZero N := ⟨by omega⟩
  exact ⟨Stoch.nec R μ hr, fun h G hg => Stoch.suff G R μ hg hr h.1 h.2⟩
